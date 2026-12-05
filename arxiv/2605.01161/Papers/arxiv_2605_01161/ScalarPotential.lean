module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hemanta Ban, Seddik M. Djouadi, Kevin
   Tomsovic, "Distributed Attraction-Repulsion Potential for Multi-Agent Formation Control",
   arXiv:2605.01161 (v1), https://arxiv.org/abs/2605.01161v1, DOI:
   https://doi.org/10.1109/ACC62118.2026.11615769. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Scalar Lennard-Jones 12-6 Pair Potential

This module formalizes the scalar Lennard-Jones 12-6 pair potential and its analytic,
monotonicity, asymptotic, convexity, and derivative-bound properties from Section II ("Model and
Basic Properties") of Hemanta Ban, Seddik M. Djouadi, and Kevin Tomsovic, *"Distributed
Attraction-Repulsion Potential for Multi-Agent Formation Control"* (`arXiv:2605.01161v1`), under
standard Lean axioms:

- **Scalar Lennard-Jones 12-6 pair potential**: the pair potential
  $\phi(\sigma, r) = 4a((\sigma/r)^{12} - (\sigma/r)^6)$, its first derivative
  $\phi'(\sigma, r) = 24a(-2\sigma^{12}/r^{13} + \sigma^6/r^7)$, the pair force magnitude
  $f(\sigma, r) = -\phi'(\sigma, r)$, the second derivative $\phi''(\sigma, r)$, and the
  zero-force equilibrium distance $r^* = 2^{1/6}\sigma$.
- **Regularity and asymptotics**: real-analyticity and $C^\infty$ smoothness on $(0, \infty)$,
  sign structure ($\phi(\sigma, \sigma) = 0$, $\phi > 0$ on $(0, \sigma)$, $\phi < 0$ on
  $(\sigma, \infty)$), asymptotic limits $\phi(\sigma, r) \to +\infty$ as $r \to 0^+$ and
  $\phi(\sigma, r) \to 0^-$ as $r \to +\infty$, and the explicit derivative bound on
  $[r_{\min}, \infty)$.
- **Force trichotomy, convexity, and coercive lower bounds**: short-range repulsion / long-range
  attraction sign trichotomy, strict decrease of $f$ on $(0, 2^{1/6}\sigma]$, strict convexity at
  equilibrium $\phi''(\sigma, 2^{1/6}\sigma) = 72a / (2^{1/3}\sigma^2) > 0$, the unique global
  minimum $\phi(\sigma, 2^{1/6}\sigma) = -a$, and the completing-the-square coercive lower bound
  $\phi(\sigma, r) \ge 2a(\sigma/r)^{12} - 2a$.

## Main declarations

- `Papers.arxiv_2605_01161.ljPairPotential`, `Papers.arxiv_2605_01161.ljPairDeriv`,
  `Papers.arxiv_2605_01161.ljPairForce`, `Papers.arxiv_2605_01161.ljPairSecondDeriv`,
  `Papers.arxiv_2605_01161.ljEquilibriumDist`: scalar 12-6 Lennard-Jones potential, derivatives,
  pair force magnitude, and equilibrium distance $2^{1/6}\sigma$.
- `Papers.arxiv_2605_01161.ljPairPotential_eq_zero_of_eq`,
  `Papers.arxiv_2605_01161.ljPairPotential_pos_of_lt`,
  `Papers.arxiv_2605_01161.ljPairPotential_neg_of_gt`,
  `Papers.arxiv_2605_01161.tendsto_ljPairPotential_nhdsGT_zero`,
  `Papers.arxiv_2605_01161.tendsto_ljPairPotential_atTop`,
  `Papers.arxiv_2605_01161.tendsto_ljPairPotential_atTop_nhdsLT`,
  `Papers.arxiv_2605_01161.abs_ljPairDeriv_le_of_ge`: sign structure, one-sided asymptotic
  limits, and uniform derivative bound away from zero.
- `Papers.arxiv_2605_01161.hasDerivAt_ljPairPotential`,
  `Papers.arxiv_2605_01161.hasDerivAt_ljPairDeriv`,
  `Papers.arxiv_2605_01161.analyticAt_ljPairPotential`,
  `Papers.arxiv_2605_01161.contDiffOn_ljPairPotential`: scalar calculus and regularity of the
  Lennard-Jones pair potential.
- `Papers.arxiv_2605_01161.ljPairForce_eq_zero_iff`,
  `Papers.arxiv_2605_01161.ljPairForce_pos_iff`,
  `Papers.arxiv_2605_01161.ljPairForce_neg_iff`,
  `Papers.arxiv_2605_01161.strictAntiOn_ljPairForce_Ioc`,
  `Papers.arxiv_2605_01161.ljPairSecondDeriv_equilibrium`,
  `Papers.arxiv_2605_01161.ljPairPotential_equilibrium`,
  `Papers.arxiv_2605_01161.neg_le_ljPairPotential`,
  `Papers.arxiv_2605_01161.ljPairPotential_eq_neg_iff`: force sign trichotomy, strict convexity
  at equilibrium, and unique global minimizer.

## Source correspondence

From `ACC2026_arxiv2.tex`:
- `\label{eq8}` and lines 206–223: `ljPairPotential`, `ljPairPotential_self`,
  `ljPairPotential_eq_zero_of_eq`, `ljPairPotential_pos_of_lt`, `ljPairPotential_neg_of_gt`,
  `contDiffOn_ljPairPotential`, `tendsto_ljPairPotential_nhdsGT_zero`,
  `tendsto_ljPairPotential_atTop`, `tendsto_ljPairPotential_atTop_nhdsLT`.
- `\label{eq9}`, `\label{eq:N}` (lines 227–251,
  341–346): `ljPairDeriv`, `ljPairForce`, `ljPairSecondDeriv`, `ljEquilibriumDist`,
  `hasDerivAt_ljPairPotential`, `ljPairForce_eq_zero_iff`, `strictAntiOn_ljPairForce_Ioc`,
  `ljPairSecondDeriv_equilibrium`, `ljPairPotential_equilibrium`, `neg_le_ljPairPotential`,
  `ljPairPotential_eq_neg_iff`, `abs_ljPairDeriv_le_of_ge`.

## Formalization notes

- In `ACC2026_arxiv2.tex` (`arXiv:2605.01161v1`), equation (6)
  (`\label{eq9}`, line 230) displays the attractive term of
  $f_{ij} = -d\phi(\sigma_{ij}, r_{ij})/dr_{ij}$ with numerator $6\sigma_{ij}^{12}$ instead of
  $6\sigma_{ij}^6$. Differentiating $\phi(\sigma_{ij}, r_{ij}) =
  4a((\sigma_{ij}/r_{ij})^{12} - (\sigma_{ij}/r_{ij})^6)$ yields $6\sigma_{ij}^6 / r_{ij}^7$, which
  matches equations (15) (`\label{eq18a}`, line 309) and (16) (`\label{eq:N}`, line 343) in the same
  section. `ljPairDeriv` and `ljPairForce` formalize the mathematically consistent derivative with
  exponent $6$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_01161

open Filter Topology

/-! ### 1. Scalar Lennard-Jones 12-6 Pair Potential -/

section ScalarLennardJones

/-- Scalar Lennard-Jones 12-6 pair potential
$\phi(\sigma, r) = 4a((\sigma / r)^{12} - (\sigma / r)^6)$ with potential well depth $a$ and
contact distance $\sigma$. -/
def ljPairPotential (a σ r : ℝ) : ℝ := 4 * a * ((σ / r) ^ 12 - (σ / r) ^ 6)

/-- Definitional equality for `ljPairPotential`. -/
lemma ljPairPotential_def (a σ r : ℝ) :
    ljPairPotential a σ r = 4 * a * ((σ / r) ^ 12 - (σ / r) ^ 6) := rfl

/-- At the contact distance $r = \sigma \ne 0$, the Lennard-Jones pair potential vanishes. -/
@[simp, grind =]
lemma ljPairPotential_self (a : ℝ) {σ : ℝ} (hσ : σ ≠ 0) : ljPairPotential a σ σ = 0 := by
  simp [ljPairPotential, div_self hσ]

/-- Vanishing of the Lennard-Jones pair potential at the contact distance $r = \sigma \ne 0$. -/
theorem ljPairPotential_eq_zero_of_eq (a : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    ljPairPotential a σ σ = 0 :=
  ljPairPotential_self a hσ

/-- Short-range positive potential wall: for $a > 0$ and $0 < r < \sigma$,
$\phi(\sigma, r) > 0$. -/
theorem ljPairPotential_pos_of_lt {a σ r : ℝ} (ha : 0 < a) (hr : r ∈ Set.Ioo 0 σ) :
    0 < ljPairPotential a σ r := by
  rcases hr with ⟨hr0, hrσ⟩
  have hdiv : 1 < σ / r := (one_lt_div hr0).mpr hrσ
  have hpow6 : 1 < (σ / r) ^ 6 := one_lt_pow₀ hdiv (by norm_num)
  have hfac : ljPairPotential a σ r = 4 * a * (σ / r) ^ 6 * ((σ / r) ^ 6 - 1) := by
    unfold ljPairPotential; ring
  rw [hfac]
  exact mul_pos (mul_pos (by linarith) (zero_lt_one.trans hpow6)) (sub_pos.mpr hpow6)

/-- Long-range negative potential well: for $a > 0$ and $0 < \sigma < r$,
$\phi(\sigma, r) < 0$. -/
theorem ljPairPotential_neg_of_gt {a σ r : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hr : σ < r) :
    ljPairPotential a σ r < 0 := by
  have hr0 : 0 < r := hσ.trans hr
  have hdiv0 : 0 < σ / r := div_pos hσ hr0
  have hdiv1 : σ / r < 1 := (div_lt_one hr0).mpr hr
  have hpow6_pos : 0 < (σ / r) ^ 6 := pow_pos hdiv0 6
  have hpow6_lt : (σ / r) ^ 6 < 1 := pow_lt_one₀ hdiv0.le hdiv1 (by norm_num)
  have hfac : ljPairPotential a σ r = 4 * a * (σ / r) ^ 6 * ((σ / r) ^ 6 - 1) := by
    unfold ljPairPotential; ring
  rw [hfac]
  exact mul_neg_of_pos_of_neg (mul_pos (by linarith) hpow6_pos) (sub_neg.mpr hpow6_lt)

/-- Radial derivative $\frac{d\phi}{dr}(\sigma, r) = 24a(-2\sigma^{12}/r^{13} + \sigma^6/r^7)$ of
the Lennard-Jones 12-6 pair potential. -/
def ljPairDeriv (a σ r : ℝ) : ℝ := 24 * a * (-2 * (σ ^ 12 / r ^ 13) + σ ^ 6 / r ^ 7)

/-- Definitional equality for `ljPairDeriv`. -/
lemma ljPairDeriv_def (a σ r : ℝ) :
    ljPairDeriv a σ r = 24 * a * (-2 * (σ ^ 12 / r ^ 13) + σ ^ 6 / r ^ 7) := rfl

/-- Scalar Lennard-Jones pair force magnitude $f(\sigma, r) = -\frac{d\phi}{dr}(\sigma, r)$ along
the unit relative direction vector $\mathbf{r}_{ij}$. Positive values correspond to repulsion and
negative values to attraction. -/
def ljPairForce (a σ r : ℝ) : ℝ := -ljPairDeriv a σ r

/-- Definitional equality for `ljPairForce`. -/
lemma ljPairForce_def (a σ r : ℝ) : ljPairForce a σ r = -ljPairDeriv a σ r := rfl

/-- Representation of `ljPairForce` in the $4a(12\sigma^{12}/r^{13} - 6\sigma^6/r^7)$ form. -/
lemma ljPairForce_eq_four_mul (a σ r : ℝ) :
    ljPairForce a σ r = 4 * a * (12 * σ ^ 12 / r ^ 13 - 6 * σ ^ 6 / r ^ 7) := by
  unfold ljPairForce ljPairDeriv; ring

/-- Representation of `ljPairForce` in the factored ratio form
$\frac{24a}{r}(2(\sigma/r)^{12} - (\sigma/r)^6)$. -/
lemma ljPairForce_eq_twenty_four_div (a σ r : ℝ) :
    ljPairForce a σ r = 24 * a / r * (2 * (σ / r) ^ 12 - (σ / r) ^ 6) := by
  unfold ljPairForce ljPairDeriv; ring

/-- Second radial derivative
$\frac{d^2\phi}{dr^2}(\sigma, r) = 24a(26\sigma^{12}/r^{14} - 7\sigma^6/r^8)$ of the
Lennard-Jones 12-6 pair potential. -/
def ljPairSecondDeriv (a σ r : ℝ) : ℝ := 24 * a * (26 * (σ ^ 12 / r ^ 14) - 7 * (σ ^ 6 / r ^ 8))

/-- Definitional equality for `ljPairSecondDeriv`. -/
lemma ljPairSecondDeriv_def (a σ r : ℝ) :
    ljPairSecondDeriv a σ r = 24 * a * (26 * (σ ^ 12 / r ^ 14) - 7 * (σ ^ 6 / r ^ 8)) := rfl

/-- Zero-force equilibrium distance $\sigma_0 = 2^{1/6}\sigma$ of the Lennard-Jones 12-6 pair
potential. -/
def ljEquilibriumDist (σ : ℝ) : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 6) * σ

/-- Definitional equality for `ljEquilibriumDist`. -/
lemma ljEquilibriumDist_def (σ : ℝ) : ljEquilibriumDist σ = (2 : ℝ) ^ ((1 : ℝ) / 6) * σ := rfl

/-- The equilibrium distance $2^{1/6}\sigma$ is strictly positive when $\sigma > 0$. -/
lemma ljEquilibriumDist_pos {σ : ℝ} (hσ : 0 < σ) : 0 < ljEquilibriumDist σ :=
  mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hσ

/-- The sixth power of the equilibrium distance satisfies $(2^{1/6}\sigma)^6 = 2\sigma^6$. -/
@[simp, grind =]
lemma ljEquilibriumDist_pow_six (σ : ℝ) : (ljEquilibriumDist σ) ^ 6 = 2 * σ ^ 6 := by
  rw [ljEquilibriumDist, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 6)) 6,
    ← Real.rpow_mul zero_le_two]
  norm_num

/-- The twelfth power of the equilibrium distance satisfies
$(2^{1/6}\sigma)^{12} = 4\sigma^{12}$. -/
@[simp, grind =]
lemma ljEquilibriumDist_pow_twelve (σ : ℝ) : (ljEquilibriumDist σ) ^ 12 = 4 * σ ^ 12 := by
  have h12 : (ljEquilibriumDist σ) ^ 12 = ((ljEquilibriumDist σ) ^ 6) ^ 2 := by ring
  rw [h12, ljEquilibriumDist_pow_six]; ring

/-- The equilibrium distance $2^{1/6}\sigma$ strictly exceeds the contact distance $\sigma > 0$. -/
lemma lt_ljEquilibriumDist {σ : ℝ} (hσ : 0 < σ) : σ < ljEquilibriumDist σ := by
  have htwo : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 6) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  calc σ = 1 * σ := (one_mul σ).symm
    _ < (2 : ℝ) ^ ((1 : ℝ) / 6) * σ := mul_lt_mul_of_pos_right htwo hσ

/-- Radial derivative of `ljPairPotential` at any $r \ne 0$. -/
theorem hasDerivAt_ljPairPotential (a σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (ljPairPotential a σ) (ljPairDeriv a σ r) r := by
  have h12 : HasDerivAt (fun x : ℝ ↦ σ ^ 12 / x ^ 12)
      (σ ^ 12 * -((12 : ℝ) * r ^ 11 / (r ^ 12) ^ 2)) r := by
    simpa [div_eq_mul_inv] using
      ((hasDerivAt_pow 12 r).inv (pow_ne_zero 12 hr)).const_mul (σ ^ 12)
  have h6 : HasDerivAt (fun x : ℝ ↦ σ ^ 6 / x ^ 6)
      (σ ^ 6 * -((6 : ℝ) * r ^ 5 / (r ^ 6) ^ 2)) r := by
    simpa [div_eq_mul_inv] using
      ((hasDerivAt_pow 6 r).inv (pow_ne_zero 6 hr)).const_mul (σ ^ 6)
  refine (((h12.sub h6).const_mul (4 * a)).congr_of_eventuallyEq
    (.of_forall fun x ↦ by simp [ljPairPotential, div_pow])).congr_deriv ?_
  unfold ljPairDeriv
  field_simp [hr]
  ring

/-- Pointwise `deriv` formula for `ljPairPotential` at $r \ne 0$. -/
@[simp, grind =]
theorem deriv_ljPairPotential (a σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (ljPairPotential a σ) r = ljPairDeriv a σ r :=
  (hasDerivAt_ljPairPotential a σ hr).deriv

/-- Radial derivative of `ljPairDeriv` at any $r \ne 0$. -/
theorem hasDerivAt_ljPairDeriv (a σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (ljPairDeriv a σ) (ljPairSecondDeriv a σ r) r := by
  have h13 : HasDerivAt (fun x : ℝ ↦ σ ^ 12 / x ^ 13)
      (σ ^ 12 * -((13 : ℝ) * r ^ 12 / (r ^ 13) ^ 2)) r := by
    simpa [div_eq_mul_inv] using
      ((hasDerivAt_pow 13 r).inv (pow_ne_zero 13 hr)).const_mul (σ ^ 12)
  have h7 : HasDerivAt (fun x : ℝ ↦ σ ^ 6 / x ^ 7)
      (σ ^ 6 * -((7 : ℝ) * r ^ 6 / (r ^ 7) ^ 2)) r := by
    simpa [div_eq_mul_inv] using
      ((hasDerivAt_pow 7 r).inv (pow_ne_zero 7 hr)).const_mul (σ ^ 6)
  refine (((h13.const_mul (-2)).add h7).const_mul (24 * a)).congr_deriv ?_
  unfold ljPairSecondDeriv
  field_simp [hr]
  ring

/-- Pointwise `deriv` formula for `ljPairDeriv` at $r \ne 0$. -/
@[simp, grind =]
theorem deriv_ljPairDeriv (a σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (ljPairDeriv a σ) r = ljPairSecondDeriv a σ r :=
  (hasDerivAt_ljPairDeriv a σ hr).deriv

/-- Radial derivative of `ljPairForce` at any $r \ne 0$. -/
theorem hasDerivAt_ljPairForce (a σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (ljPairForce a σ) (-ljPairSecondDeriv a σ r) r :=
  (hasDerivAt_ljPairDeriv a σ hr).neg

/-- The Lennard-Jones pair potential is real-analytic at every $r \ne 0$. -/
theorem analyticAt_ljPairPotential (a σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    AnalyticAt ℝ (ljPairPotential a σ) r := by
  have hq : AnalyticAt ℝ (fun x : ℝ ↦ σ * x⁻¹) r :=
    analyticAt_const.mul (analyticAt_id.inv hr)
  have heq : ljPairPotential a σ =
      fun x : ℝ ↦ 4 * a * ((σ * x⁻¹) ^ 12 - (σ * x⁻¹) ^ 6) := by
    ext x; simp [ljPairPotential, div_eq_mul_inv]
  rw [heq]
  exact analyticAt_const.mul ((hq.pow 12).sub (hq.pow 6))

/-- The Lennard-Jones pair potential is $C^\infty$ on $(0, \infty)$. -/
theorem contDiffOn_ljPairPotential (a σ : ℝ) :
    ContDiffOn ℝ ⊤ (ljPairPotential a σ) (Set.Ioi 0) :=
  fun _ hr ↦ (analyticAt_ljPairPotential a σ (ne_of_gt hr)).contDiffAt.contDiffWithinAt

/-- Completing-the-square identity for the coercive lower bound on `ljPairPotential`. -/
theorem ljPairPotential_sub_two_mul_pow_twelve (a σ r : ℝ) :
    ljPairPotential a σ r - (2 * a * (σ / r) ^ 12 - 2 * a) =
      2 * a * ((σ / r) ^ 6 - 1) ^ 2 := by
  unfold ljPairPotential; ring

/-- Coercive completing-the-square lower bound
$\phi(\sigma, r) \ge 2a(\sigma / r)^{12} - 2a$ for $a \ge 0$. -/
theorem ljPairPotential_ge_two_mul_pow_twelve_sub {a : ℝ} (ha : 0 ≤ a) (σ r : ℝ) :
    2 * a * (σ / r) ^ 12 - 2 * a ≤ ljPairPotential a σ r := by
  have hsq : 0 ≤ 2 * a * ((σ / r) ^ 6 - 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith [ljPairPotential_sub_two_mul_pow_twelve a σ r]

/-- As $r \to 0^+$, the Lennard-Jones pair potential tends to $+\infty$ for $a > 0$ and
$\sigma > 0$. -/
theorem tendsto_ljPairPotential_nhdsGT_zero {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    Tendsto (ljPairPotential a σ) (𝓝[>] 0) atTop := by
  have hdiv : Tendsto (fun r : ℝ ↦ σ / r) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hσ tendsto_inv_nhdsGT_zero
  have hpow : Tendsto (fun r : ℝ ↦ (σ / r) ^ 12) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop (by norm_num : (12 : ℕ) ≠ 0)).comp hdiv
  have hlin : Tendsto (fun r : ℝ ↦ 2 * a * (σ / r) ^ 12 - 2 * a) (𝓝[>] 0) atTop :=
    (Tendsto.const_mul_atTop (by linarith) hpow).atTop_add (tendsto_const_nhds (x := -(2 * a)))
  exact tendsto_atTop_mono (ljPairPotential_ge_two_mul_pow_twelve_sub ha.le σ) hlin

/-- As $r \to +\infty$, the Lennard-Jones pair potential tends to $0$. -/
theorem tendsto_ljPairPotential_atTop (a σ : ℝ) :
    Tendsto (ljPairPotential a σ) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun r : ℝ ↦ σ / r) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := σ)).mul tendsto_inv_atTop_zero
  have h12 : Tendsto (fun r : ℝ ↦ (σ / r) ^ 12) atTop (𝓝 0) := by simpa using hdiv.pow 12
  have h6 : Tendsto (fun r : ℝ ↦ (σ / r) ^ 6) atTop (𝓝 0) := by simpa using hdiv.pow 6
  have hpot : Tendsto (ljPairPotential a σ) atTop (𝓝 (4 * a * (0 - 0))) :=
    (tendsto_const_nhds (x := 4 * a)).mul (h12.sub h6)
  simpa using hpot

/-- As $r \to +\infty$, the Lennard-Jones pair potential approaches $0$ from below ($0^-$) for
$a > 0$ and $\sigma > 0$. -/
theorem tendsto_ljPairPotential_atTop_nhdsLT {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    Tendsto (ljPairPotential a σ) atTop (𝓝[<] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_ljPairPotential_atTop a σ) ?_
  filter_upwards [eventually_gt_atTop σ] with r hr
  exact ljPairPotential_neg_of_gt ha hσ hr

/-- Uniform bound on $|\phi'(\sigma, r)|$ for $r \ge r_{\min} > 0$, $a > 0$, and $\sigma > 0$. -/
theorem abs_ljPairDeriv_le_of_ge {a σ r_min r : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hr_min : 0 < r_min) (hr : r_min ≤ r) :
    |ljPairDeriv a σ r| ≤ 24 * a * (2 * σ ^ 12 / r_min ^ 13 + σ ^ 6 / r_min ^ 7) := by
  have hr_pos : 0 < r := hr_min.trans_le hr
  have hterm1 : 0 ≤ σ ^ 12 / r ^ 13 := div_nonneg (pow_nonneg hσ.le 12) (pow_nonneg hr_pos.le 13)
  have hterm2 : 0 ≤ σ ^ 6 / r ^ 7 := div_nonneg (pow_nonneg hσ.le 6) (pow_nonneg hr_pos.le 7)
  have hpow13 : r_min ^ 13 ≤ r ^ 13 := pow_le_pow_left₀ hr_min.le hr 13
  have hpow7 : r_min ^ 7 ≤ r ^ 7 := pow_le_pow_left₀ hr_min.le hr 7
  have h1 : 2 * (σ ^ 12 / r ^ 13) ≤ 2 * σ ^ 12 / r_min ^ 13 := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hr_min 13) hpow13
  have h2 : σ ^ 6 / r ^ 7 ≤ σ ^ 6 / r_min ^ 7 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hr_min 7) hpow7
  rw [ljPairDeriv_def, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 24 * a)]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith : (0 : ℝ) ≤ 24 * a)
  calc |-2 * (σ ^ 12 / r ^ 13) + σ ^ 6 / r ^ 7|
      ≤ |-2 * (σ ^ 12 / r ^ 13)| + |σ ^ 6 / r ^ 7| := abs_add_le _ _
    _ = 2 * (σ ^ 12 / r ^ 13) + σ ^ 6 / r ^ 7 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg hterm1, abs_of_nonneg hterm2]
    _ ≤ 2 * σ ^ 12 / r_min ^ 13 + σ ^ 6 / r_min ^ 7 := add_le_add h1 h2

/-- Factored representation of `ljPairForce` in terms of $(2^{1/6}\sigma)^6 - r^6$ for $r \ne 0$. -/
lemma ljPairForce_eq_mul_equilibrium_pow_six_sub (a σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ljPairForce a σ r =
      (24 * a * σ ^ 6 / r ^ 13) * ((ljEquilibriumDist σ) ^ 6 - r ^ 6) := by
  rw [ljEquilibriumDist_pow_six]
  unfold ljPairForce ljPairDeriv
  field_simp [hr]
  ring

/-- For $a > 0$, $\sigma > 0$, and $r > 0$, the Lennard-Jones pair force vanishes if and only if
$r = 2^{1/6}\sigma$. -/
theorem ljPairForce_eq_zero_iff {a σ r : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hr : 0 < r) :
    ljPairForce a σ r = 0 ↔ r = ljEquilibriumDist σ := by
  rw [ljPairForce_eq_mul_equilibrium_pow_six_sub a σ hr.ne']
  have hcoef : 0 < 24 * a * σ ^ 6 / r ^ 13 :=
    div_pos (mul_pos (by linarith) (pow_pos hσ 6)) (pow_pos hr 13)
  rw [mul_eq_zero, or_iff_right hcoef.ne', sub_eq_zero, eq_comm,
    pow_left_inj₀ hr.le (ljEquilibriumDist_pos hσ).le (by norm_num)]

/-- For $a > 0$, $\sigma > 0$, and $r > 0$, the radial derivative $\phi'(\sigma, r)$ vanishes if
and only if $r = 2^{1/6}\sigma$. -/
theorem ljPairDeriv_eq_zero_iff {a σ r : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hr : 0 < r) :
    ljPairDeriv a σ r = 0 ↔ r = ljEquilibriumDist σ := by
  rw [← neg_eq_zero, ← ljPairForce_def, ljPairForce_eq_zero_iff ha hσ hr]

/-- Short-range repulsion: for $a > 0$, $\sigma > 0$, and $r > 0$, the pair force is strictly
positive if and only if $r < 2^{1/6}\sigma$. -/
theorem ljPairForce_pos_iff {a σ r : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hr : 0 < r) :
    0 < ljPairForce a σ r ↔ r < ljEquilibriumDist σ := by
  rw [ljPairForce_eq_mul_equilibrium_pow_six_sub a σ hr.ne']
  have hcoef : 0 < 24 * a * σ ^ 6 / r ^ 13 :=
    div_pos (mul_pos (by linarith) (pow_pos hσ 6)) (pow_pos hr 13)
  rw [mul_pos_iff_of_pos_left hcoef, sub_pos,
    pow_lt_pow_iff_left₀ hr.le (ljEquilibriumDist_pos hσ).le (by norm_num)]

/-- Long-range attraction: for $a > 0$, $\sigma > 0$, and $r > 0$, the pair force is strictly
negative if and only if $2^{1/6}\sigma < r$. -/
theorem ljPairForce_neg_iff {a σ r : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hr : 0 < r) :
    ljPairForce a σ r < 0 ↔ ljEquilibriumDist σ < r := by
  rw [← neg_pos, ljPairForce_def, neg_neg,
    show ljPairDeriv a σ r = (24 * a * σ ^ 6 / r ^ 13) * (r ^ 6 - (ljEquilibriumDist σ) ^ 6) by
      linarith [ljPairForce_eq_mul_equilibrium_pow_six_sub a σ hr.ne', ljPairForce_def a σ r]]
  have hcoef : 0 < 24 * a * σ ^ 6 / r ^ 13 :=
    div_pos (mul_pos (by linarith) (pow_pos hσ 6)) (pow_pos hr 13)
  rw [mul_pos_iff_of_pos_left hcoef, sub_pos,
    pow_lt_pow_iff_left₀ (ljEquilibriumDist_pos hσ).le hr.le (by norm_num)]

/-- On $(0, 2^{1/6}\sigma]$, the second derivative $\phi''(\sigma, r)$ is strictly positive. -/
theorem ljPairSecondDeriv_pos_of_mem_Ioc {a σ r : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hr : r ∈ Set.Ioc 0 (ljEquilibriumDist σ)) :
    0 < ljPairSecondDeriv a σ r := by
  rcases hr with ⟨hr0, hrle⟩
  have hpow6 : r ^ 6 ≤ 2 * σ ^ 6 := by
    rw [← ljEquilibriumDist_pow_six]
    exact pow_le_pow_left₀ hr0.le hrle 6
  have hfac : ljPairSecondDeriv a σ r =
      (24 * a * σ ^ 6 / r ^ 14) * (26 * σ ^ 6 - 7 * r ^ 6) := by
    unfold ljPairSecondDeriv
    field_simp [hr0.ne']
  rw [hfac]
  have hcoef : 0 < 24 * a * σ ^ 6 / r ^ 14 :=
    div_pos (mul_pos (by linarith) (pow_pos hσ 6)) (pow_pos hr0 14)
  have hσ6 : 0 < σ ^ 6 := pow_pos hσ 6
  exact mul_pos hcoef (by linarith)

/-- As $r$ increases across $(0, 2^{1/6}\sigma]$, the repulsive force $f(\sigma, r)$ strictly
decreases towards zero. -/
theorem strictAntiOn_ljPairForce_Ioc {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    StrictAntiOn (ljPairForce a σ) (Set.Ioc 0 (ljEquilibriumDist σ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (ljEquilibriumDist σ)) ?_ ?_
  · intro r hr
    exact (hasDerivAt_ljPairForce a σ hr.1.ne').continuousAt.continuousWithinAt
  · intro r hr
    have hr' : r ∈ Set.Ioc 0 (ljEquilibriumDist σ) := interior_subset hr
    rw [(hasDerivAt_ljPairForce a σ hr'.1.ne').deriv, neg_lt_zero]
    exact ljPairSecondDeriv_pos_of_mem_Ioc ha hσ hr'

/-- Exact value of the second derivative of the Lennard-Jones pair potential at the equilibrium
distance $2^{1/6}\sigma$:
$\phi''(\sigma, 2^{1/6}\sigma) = 72a / (2^{1/3}\sigma^2)$. -/
theorem ljPairSecondDeriv_equilibrium (a : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ljPairSecondDeriv a σ (ljEquilibriumDist σ) =
      72 * a / ((2 : ℝ) ^ ((1 : ℝ) / 3) * σ ^ 2) := by
  have hsq : (ljEquilibriumDist σ) ^ 2 = (2 : ℝ) ^ ((1 : ℝ) / 3) * σ ^ 2 := by
    rw [ljEquilibriumDist, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 6)) 2,
      ← Real.rpow_mul zero_le_two]
    norm_num
  have h14 : (ljEquilibriumDist σ) ^ 14 =
      4 * σ ^ 12 * ((2 : ℝ) ^ ((1 : ℝ) / 3) * σ ^ 2) := by
    calc (ljEquilibriumDist σ) ^ 14 = (ljEquilibriumDist σ) ^ 12 * (ljEquilibriumDist σ) ^ 2 := by
          ring
      _ = 4 * σ ^ 12 * ((2 : ℝ) ^ ((1 : ℝ) / 3) * σ ^ 2) := by
          rw [ljEquilibriumDist_pow_twelve, hsq]
  have h8 : (ljEquilibriumDist σ) ^ 8 =
      2 * σ ^ 6 * ((2 : ℝ) ^ ((1 : ℝ) / 3) * σ ^ 2) := by
    calc (ljEquilibriumDist σ) ^ 8 = (ljEquilibriumDist σ) ^ 6 * (ljEquilibriumDist σ) ^ 2 := by
          ring
      _ = 2 * σ ^ 6 * ((2 : ℝ) ^ ((1 : ℝ) / 3) * σ ^ 2) := by
          rw [ljEquilibriumDist_pow_six, hsq]
  have h2pos : (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hσne : σ ≠ 0 := hσ.ne'
  unfold ljPairSecondDeriv
  rw [h14, h8]
  field_simp [h2pos, hσne]
  ring

/-- Strict positivity of the second derivative of the Lennard-Jones pair potential at equilibrium
for $a > 0$ and $\sigma > 0$. -/
theorem ljPairSecondDeriv_equilibrium_pos {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    0 < ljPairSecondDeriv a σ (ljEquilibriumDist σ) := by
  rw [ljPairSecondDeriv_equilibrium a hσ]
  positivity

/-- Minimum value of the Lennard-Jones pair potential at the equilibrium distance:
$\phi(\sigma, 2^{1/6}\sigma) = -a$ for $\sigma > 0$. -/
theorem ljPairPotential_equilibrium (a : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ljPairPotential a σ (ljEquilibriumDist σ) = -a := by
  have hσne : σ ≠ 0 := hσ.ne'
  unfold ljPairPotential
  rw [div_pow, div_pow, ljEquilibriumDist_pow_twelve, ljEquilibriumDist_pow_six]
  field_simp [hσne]
  ring

/-- Completing-the-square identity around the global minimum value $-a$:
$\phi(\sigma, r) - (-a) = a(2(\sigma/r)^6 - 1)^2$. -/
theorem ljPairPotential_sub_neg_eq_sq (a σ r : ℝ) :
    ljPairPotential a σ r - (-a) = a * (2 * (σ / r) ^ 6 - 1) ^ 2 := by
  unfold ljPairPotential; ring

/-- Global lower bound $\phi(\sigma, r) \ge -a$ for $a \ge 0$. -/
theorem neg_le_ljPairPotential {a : ℝ} (ha : 0 ≤ a) (σ r : ℝ) :
    -a ≤ ljPairPotential a σ r := by
  have hsq : 0 ≤ a * (2 * (σ / r) ^ 6 - 1) ^ 2 := mul_nonneg ha (sq_nonneg _)
  linarith [ljPairPotential_sub_neg_eq_sq a σ r]

/-- Unique global minimizer of the Lennard-Jones pair potential on $(0, \infty)$: for $a > 0$,
$\sigma > 0$, and $r > 0$, $\phi(\sigma, r) = -a$ if and only if $r = 2^{1/6}\sigma$. -/
theorem ljPairPotential_eq_neg_iff {a σ r : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hr : 0 < r) :
    ljPairPotential a σ r = -a ↔ r = ljEquilibriumDist σ := by
  have hsub : ljPairPotential a σ r = -a ↔ ljPairPotential a σ r - (-a) = 0 := sub_eq_zero.symm
  rw [hsub, ljPairPotential_sub_neg_eq_sq, mul_eq_zero, or_iff_right ha.ne', sq_eq_zero_iff,
    sub_eq_zero, div_pow]
  have hr6 : r ^ 6 ≠ 0 := pow_ne_zero 6 hr.ne'
  rw [← mul_div_assoc, div_eq_iff hr6, one_mul, eq_comm, ← ljEquilibriumDist_pow_six,
    pow_left_inj₀ hr.le (ljEquilibriumDist_pos hσ).le (by norm_num)]

end ScalarLennardJones

end Papers.arxiv_2605_01161

end
