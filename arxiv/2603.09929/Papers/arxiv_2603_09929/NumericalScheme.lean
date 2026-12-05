module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abreu, Geng Chen, Faris El-Katri,
   Erivaldo Lima, "Complex Dynamics of Wave-Character Transitions in Radially Symmetric
   Isentropic Euler Flows: Theory and Numerics", arXiv:2603.09929 (v1),
   https://arxiv.org/abs/2603.09929. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2603_09929.Basic

/-!
# Section 4: Semi-Discrete Lagrangian-Eulerian (SDLE) Numerical Scheme

Formalizes the mathematical definitions and algebraic/conservation properties of the Semi-Discrete
Lagrangian-Eulerian (SDLE) finite-volume scheme from Section 4 of Abreu, Chen, El-Katri, and Lima
(`arXiv:2603.09929v1`), built directly on `NumericalAnalysis.FiniteVolume.minmod`:

- Exact equivalence between `NumericalAnalysis.FiniteVolume.minmod` and the paper's sign formula
  `\label{MM_mod}`: $\mathrm{MM}(a, b) = \frac{1}{2}(\mathrm{sign}(a) + \mathrm{sign}(b))
  \min(|a|, |b|)$.
- Three-argument `minmod3`, SDLE limited slope `sdleSlope` (`\eqref{midmod}`), linear interface
  reconstructions `sdleLeftInterface` / `sdleRightInterface`, SDLE numerical flux `sdleNumFlux`
  (`\eqref{eq:fluxle1}`–`\eqref{eq:fluxle2}`), flux consistency on constant states, affine slope
  exactness, telescoping semi-discrete mass conservation (`\eqref{eq:sdle-semidiscrete}`), and
  the CFL stability condition `sdleCflCondition`.

## Main declarations

* `minmod_eq_sign_formula`, `minmod3`, `minmod3_self`, `minmod3_neg`, `minmod3_mul_of_nonneg`,
  `abs_minmod3_le`: minmod slope limiters (`\label{MM_mod}`).
* `sdleSlope`, `sdleSlope_const`, `sdleSlope_affine`: SDLE limited slopes (`\eqref{midmod}`).
* `sdleLeftInterface`, `sdleRightInterface`, `sdleRightInterface_add_sdleLeftInterface_div_two`:
  linear interface reconstructions.
* `sdleNumFlux`, `sdleNumFlux_const`: SDLE numerical fluxes
  (`\eqref{eq:fluxle1}`–`\eqref{eq:fluxle2}`).
* `sdleSemiDiscreteMassRHS`, `sum_sdleSemiDiscreteMassRHS`,
  `sum_sdleSemiDiscreteMassRHS_eq_zero_of_periodic`, `sdleCflCondition`: semi-discrete mass
  conservation and CFL stability condition.

## Source correspondence

Source: `msVersion02Mar26.tex` (`arXiv:2603.09929v1`).
- Section 4 (`\eqref{eq:sdle-semidiscrete}`–`\eqref{midmod}`, `\label{MM_mod}`, lines 774–843).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_09929

open NumericalAnalysis.FiniteVolume

/-- Exact agreement between `NumericalAnalysis.FiniteVolume.minmod` and the sign formula
$\mathrm{MM}(a, b) = \frac{1}{2}(\mathrm{sign}(a) + \mathrm{sign}(b))\min(|a|, |b|)$. -/
theorem minmod_eq_sign_formula (a b : ℝ) :
    minmod a b = (1 / 2 : ℝ) * (Real.sign a + Real.sign b) * min |a| |b| := by
  rw [minmod_def]
  rcases lt_trichotomy a 0 with ha | rfl | ha <;>
    rcases lt_trichotomy b 0 with hb | rfl | hb
  · have hnot : ¬ (0 < a ∧ 0 < b) := fun h ↦ by linarith
    simp only [hnot, ↓reduceIte, ha, hb, and_self, Real.sign_of_neg, abs_of_neg]
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]; ring
    · rw [max_eq_left h, min_eq_left (by linarith)]; ring
  · simp [ha, Real.sign_zero, abs_zero]
  · have h1 : ¬ (0 < a ∧ 0 < b) := fun h ↦ by linarith
    have h2 : ¬ (a < 0 ∧ b < 0) := fun h ↦ by linarith
    simp [h1, h2, Real.sign_of_neg ha, Real.sign_of_pos hb]
  · simp [hb, Real.sign_zero, abs_zero]
  · simp [Real.sign_zero]
  · simp [hb, Real.sign_zero, abs_zero]
  · have h1 : ¬ (0 < a ∧ 0 < b) := fun h ↦ by linarith
    have h2 : ¬ (a < 0 ∧ b < 0) := fun h ↦ by linarith
    simp [h1, h2, Real.sign_of_pos ha, Real.sign_of_neg hb]
  · simp [ha, Real.sign_zero, abs_zero]
  · simp only [ha, hb, and_self, ↓reduceIte, Real.sign_of_pos, abs_of_pos]; ring

/-- Three-argument `minmod` limiter:
$\mathrm{minmod}(a, b, c) = \mathrm{MM}(\mathrm{MM}(a, b), c)$. -/
def minmod3 (a b c : ℝ) : ℝ := minmod (minmod a b) c

/-- Explicit defining formula for `minmod3`. -/
theorem minmod3_def (a b c : ℝ) : minmod3 a b c = minmod (minmod a b) c := rfl

/-- Idempotence of `minmod3` on equal arguments. -/
@[simp, grind =]
theorem minmod3_self (a : ℝ) : minmod3 a a a = a := by
  simp [minmod3]

/-- Vanishing of `minmod3` when the first argument is zero. -/
@[simp, grind =]
theorem minmod3_zero_left (b c : ℝ) : minmod3 0 b c = 0 := by simp [minmod3]

/-- Vanishing of `minmod3` when the middle argument is zero. -/
@[simp, grind =]
theorem minmod3_zero_mid (a c : ℝ) : minmod3 a 0 c = 0 := by simp [minmod3]

/-- Vanishing of `minmod3` when the third argument is zero. -/
@[simp, grind =]
theorem minmod3_zero_right (a b : ℝ) : minmod3 a b 0 = 0 := by simp [minmod3]

/-- Oddness of `minmod3`. -/
theorem minmod3_neg (a b c : ℝ) : minmod3 (-a) (-b) (-c) = -minmod3 a b c := by
  simp only [minmod3_def, minmod_neg]

/-- Positive homogeneity of `minmod3`. -/
theorem minmod3_mul_of_nonneg {k : ℝ} (hk : 0 ≤ k) (a b c : ℝ) :
    minmod3 (k * a) (k * b) (k * c) = k * minmod3 a b c := by
  simp only [minmod3_def, minmod_mul_of_nonneg hk]

/-- Contraction bound `|minmod3 a b c| ≤ min (min |a| |b|) |c|`. -/
theorem abs_minmod3_le (a b c : ℝ) : |minmod3 a b c| ≤ min (min |a| |b|) |c| := by
  rw [minmod3_def]
  exact (abs_minmod_le_min (minmod a b) c).trans
    (min_le_min_right |c| (abs_minmod_le_min a b))

/-- SDLE minmod-limited slope:
$$(u_r)_j = \mathrm{minmod}\!\left(\varrho\theta\frac{u_j - u_{j-1}}{\Delta r},
  \varrho\frac{u_{j+1} - u_{j-1}}{2\Delta r},
  \varrho\theta\frac{u_{j+1} - u_j}{\Delta r}\right).$$ -/
def sdleSlope (varrho θ dr uL uC uR : ℝ) : ℝ :=
  minmod3 (varrho * θ * ((uC - uL) / dr))
    (varrho * ((uR - uL) / (2 * dr)))
    (varrho * θ * ((uR - uC) / dr))

/-- Explicit defining formula for `sdleSlope`. -/
theorem sdleSlope_def (varrho θ dr uL uC uR : ℝ) :
    sdleSlope varrho θ dr uL uC uR =
      minmod3 (varrho * θ * ((uC - uL) / dr))
        (varrho * ((uR - uL) / (2 * dr)))
        (varrho * θ * ((uR - uC) / dr)) := rfl

/-- `sdleSlope` vanishes on constant states. -/
@[simp, grind =]
theorem sdleSlope_const (varrho θ dr u : ℝ) : sdleSlope varrho θ dr u u u = 0 := by
  simp [sdleSlope]

/-- Exactness of `sdleSlope` on affine states `(u - s * Δr, u, u + s * Δr)` when `Δr > 0`,
`0 ≤ ϱ`, and `1 ≤ θ`: returns `ϱ * s` (in particular, exact slope `s` for `ϱ = 1`). -/
theorem sdleSlope_affine {varrho θ dr : ℝ} (hdr : 0 < dr) (hϱ : 0 ≤ varrho) (hθ : 1 ≤ θ)
    (u s : ℝ) :
    sdleSlope varrho θ dr (u - s * dr) u (u + s * dr) = varrho * s := by
  have h1 : (u - (u - s * dr)) / dr = s := by field_simp [hdr.ne']; ring
  have h2 : (u + s * dr - (u - s * dr)) / (2 * dr) = s := by field_simp [hdr.ne']; ring
  have h3 : (u + s * dr - u) / dr = s := by field_simp [hdr.ne']; ring
  rw [sdleSlope_def, h1, h2, h3, minmod3_def]
  have hinner : minmod (varrho * θ * s) (varrho * s) = varrho * s := by
    have hmul : varrho * θ * s = varrho * (θ * s) := by ring
    rw [hmul, minmod_mul_of_nonneg hϱ]
    congr 1
    rw [minmod_def]
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · have hθs : θ * s < 0 := mul_neg_of_pos_of_neg (by linarith) hs
      have hnot : ¬ (0 < θ * s ∧ 0 < s) := fun h ↦ by linarith
      simp only [hnot, ↓reduceIte, hθs, hs, and_self]
      exact max_eq_right (by nlinarith)
    · simp
    · have hθs : 0 < θ * s := mul_pos (by linarith) hs
      simp only [hθs, hs, and_self, ↓reduceIte]
      exact min_eq_right (by nlinarith)
  rw [hinner, minmod_comm]
  exact hinner

/-- Left-side linear interface reconstruction
$u_{j + 1/2}^- = u_j + \frac{\Delta r}{4}(u_r)_j$. -/
def sdleLeftInterface (dr uC slopeC : ℝ) : ℝ := uC + (dr / 4) * slopeC

/-- Right-side linear interface reconstruction
$u_{j + 1/2}^+ = u_{j+1} - \frac{\Delta r}{4}(u_r)_{j+1}$. -/
def sdleRightInterface (dr uR slopeR : ℝ) : ℝ := uR - (dr / 4) * slopeR

/-- Explicit defining formula for `sdleLeftInterface`. -/
theorem sdleLeftInterface_def (dr uC slopeC : ℝ) :
    sdleLeftInterface dr uC slopeC = uC + (dr / 4) * slopeC := rfl

/-- Explicit defining formula for `sdleRightInterface`. -/
theorem sdleRightInterface_def (dr uR slopeR : ℝ) :
    sdleRightInterface dr uR slopeR = uR - (dr / 4) * slopeR := rfl

/-- Midpoint cell-average identity for symmetric SDLE interface reconstructions of a single cell. -/
theorem sdleRightInterface_add_sdleLeftInterface_div_two (dr uC slopeC : ℝ) :
    (sdleRightInterface dr uC slopeC + sdleLeftInterface dr uC slopeC) / 2 = uC := by
  rw [sdleRightInterface_def, sdleLeftInterface_def]; ring

/-- SDLE numerical flux:
$$\mathcal{H} = \frac{1}{4}\big[b (u^- - u^+) + (f_L + f_R)(u^- + u^+)\big].$$ -/
def sdleNumFlux (b fL fR uMinus uPlus : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (b * (uMinus - uPlus) + (fL + fR) * (uMinus + uPlus))

/-- Explicit defining formula for `sdleNumFlux`. -/
theorem sdleNumFlux_def (b fL fR uMinus uPlus : ℝ) :
    sdleNumFlux b fL fR uMinus uPlus =
      (1 / 4 : ℝ) * (b * (uMinus - uPlus) + (fL + fR) * (uMinus + uPlus)) := rfl

/-- Flux consistency on constant states: `sdleNumFlux b v v u u = u * v` for any transport bound
`b`, matching the physical convective flux $H_1(s) = s u$ or $H_2(w) = w u$. -/
@[simp, grind =]
theorem sdleNumFlux_const (b v u : ℝ) : sdleNumFlux b v v u u = u * v := by
  rw [sdleNumFlux_def]; ring

/-- Semi-discrete conservative cell update rate
$-\frac{1}{\Delta r}(\mathcal{H}_{j+1/2} - \mathcal{H}_{j-1/2})$. -/
def sdleSemiDiscreteMassRHS (dr : ℝ) (F : ℕ → ℝ) (j : ℕ) : ℝ :=
  -(1 / dr) * (F (j + 1) - F j)

/-- Telescoping discrete conservation identity: summing `sdleSemiDiscreteMassRHS` over `0 ≤ j < N`
equals the boundary flux difference `-(1 / dr) * (F N - F 0)`. -/
theorem sum_sdleSemiDiscreteMassRHS (dr : ℝ) (F : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, sdleSemiDiscreteMassRHS dr F j = -(1 / dr) * (F N - F 0) := by
  simp only [sdleSemiDiscreteMassRHS, ← Finset.mul_sum, Finset.sum_range_sub]

/-- Exact discrete mass conservation under periodic or matching-boundary fluxes (`F N = F 0`). -/
theorem sum_sdleSemiDiscreteMassRHS_eq_zero_of_periodic (dr : ℝ) {F : ℕ → ℝ} {N : ℕ}
    (hper : F N = F 0) :
    ∑ j ∈ Finset.range N, sdleSemiDiscreteMassRHS dr F j = 0 := by
  rw [sum_sdleSemiDiscreteMassRHS, hper, sub_self, mul_zero]

/-- SDLE CFL stability condition: $\frac{\Delta t}{\Delta r} M < \frac{1}{2}$. -/
def sdleCflCondition (dt dr maxSpeed : ℝ) : Prop :=
  (dt / dr) * maxSpeed < 1 / 2

/-- Characterization of `sdleCflCondition`. -/
theorem sdleCflCondition_iff (dt dr maxSpeed : ℝ) :
    sdleCflCondition dt dr maxSpeed ↔ (dt / dr) * maxSpeed < 1 / 2 := Iff.rfl

end Papers.arxiv_2603_09929
