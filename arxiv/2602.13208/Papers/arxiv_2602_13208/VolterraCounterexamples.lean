module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Yurtoğlu, Dilara Yapışkan, Ebenezer
   Bonyah, Beyza Billur İskender Eroğlu, Derya Avcı, Delfim F. M. Torres, "Dynamic Analysis and
   Optimal Prevention Strategies for Monkeypox Spread Modeled via the Mittag--Leffler Kernel",
   arXiv:2602.13208 (v1), https://arxiv.org/abs/2602.13208, DOI:
   https://doi.org/10.3390/fractalfract10010044. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13208.ExistenceUniqueness

/-!
# Diagonal-Lipschitz Nonuniqueness Counterexample for the Monkeypox Volterra System

Constructs an explicit positive-rate counterexample demonstrating that bounding only the diagonal
partial Lipschitz constants $L_1, \dots, L_8$ (omitting cross-compartment couplings) fails to
guarantee uniqueness for the Atangana–Baleanu Volterra monkeypox integral equation on $[0, M_0]$
even at $t = 0$, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.13208».diagonalCounterexampleRates`,
  `Papers.«arxiv-2602.13208».diagonalCounterexampleRates_def`,
  `Papers.«arxiv-2602.13208».diagonalCounterexampleRates_isPositive`: explicit strictly positive
  15-parameter rate structure whose square roots are exact rationals.
- `Papers.«arxiv-2602.13208».nonunique_volterra_at_zero_of_diagonal_lipschitz_only`:
  existence of two genuinely distinct `CylinderSet`-valued `IsControlledABVolterraSolution`
  trajectories $X_1, X_2$ starting from the same initial condition $x_0$ with $X_1(0) \ne X_2(0)$
  while every diagonal partial Lipschitz condition
  $\bigl(\frac{1-\alpha}{B} + \frac{M_0^\alpha}{B\Gamma(\alpha)}\bigr) L_i < 1$ holds.

## Source correspondence

* `Monkeypox-Spread-Control-preprint.tex`, Section 4.2
  (`\label{sec:4}`, `\label{thm:5}`, lines 661–718, 982–1133).

## Formalization notes

- Bounding only the uncoupled diagonal partial Lipschitz constants $L_1, \dots, L_8$ ignores the
  off-diagonal incidence couplings in `controlledDrift` and admits multiple `CylinderSet`
  solutions with $X_1(0) \ne X_2(0)$; see
  `nonunique_volterra_at_zero_of_diagonal_lipschitz_only`.
-/

public section

namespace Papers.arxiv_2602_13208

open Filter MeasureTheory Set
open scoped Topology NNReal

/-! ### Part 1: Explicit Positive Counterexample Parameters and Helpers -/

/-- Explicit strictly positive rate constants whose square roots are exact rationals tailored so
that at $\alpha = 1 / 2$ and $B = 1$, $y - \frac{1}{2} G(y) = x_0$ has two distinct positive
solutions even while every diagonal partial Lipschitz condition holds. -/
noncomputable def diagonalCounterexampleRates : MonkeypoxRates :=
  { θh := (396439 / 1584000) ^ 2, θr := (1801 / 7200) ^ 2,
    β1 := (26369 / 52800) ^ 2, β2 := (1 / 8) ^ 2, β3 := (1375 / 97) ^ 2,
    α1 := (1 / 8) ^ 2, α2 := (1 / 8) ^ 2, α3 := (1 / 2) ^ 2,
    φ := (1 / 8) ^ 2, τ := (1 / 8) ^ 2, γ := (1 / 4) ^ 2,
    μh := (1 / 4) ^ 2, μr := (1 / 4) ^ 2, δh := (1 / 4) ^ 2, δr := (1 / 4) ^ 2 }

/-- Definitional unfolding of `diagonalCounterexampleRates`. -/
theorem diagonalCounterexampleRates_def :
    diagonalCounterexampleRates =
      { θh := (396439 / 1584000) ^ 2, θr := (1801 / 7200) ^ 2,
        β1 := (26369 / 52800) ^ 2, β2 := (1 / 8) ^ 2, β3 := (1375 / 97) ^ 2,
        α1 := (1 / 8) ^ 2, α2 := (1 / 8) ^ 2, α3 := (1 / 2) ^ 2,
        φ := (1 / 8) ^ 2, τ := (1 / 8) ^ 2, γ := (1 / 4) ^ 2,
        μh := (1 / 4) ^ 2, μr := (1 / 4) ^ 2, δh := (1 / 4) ^ 2, δr := (1 / 4) ^ 2 } := by
  rfl

/-- All 15 rate constants of `diagonalCounterexampleRates` are strictly positive. -/
theorem diagonalCounterexampleRates_isPositive : diagonalCounterexampleRates.IsPositive := by
  rw [MonkeypoxRates.isPositive_iff]; norm_num [diagonalCounterexampleRates_def]

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i; fin_cases i; exacts [h0, h1, h2]

private lemma fin5_forall {P : Fin 5 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) : ∀ i : Fin 5, P i := by
  intro i; fin_cases i; exacts [h0, h1, h2, h3, h4]

private lemma fin8_forall {P : Fin 8 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ i : Fin 8, P i := by
  intro i; fin_cases i; exacts [h0, h1, h2, h3, h4, h5, h6, h7]

private lemma fin3_pi_norm_le {x : Fin 3 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h0 : |x 0| ≤ r) (h1 : |x 1| ≤ r) (h2 : |x 2| ≤ r) : ‖x‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).mpr (fin3_forall ?_ ?_ ?_) <;>
    simpa only [Real.norm_eq_abs]

private lemma fin5_pi_norm_le {x : Fin 5 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h0 : |x 0| ≤ r) (h1 : |x 1| ≤ r) (h2 : |x 2| ≤ r) (h3 : |x 3| ≤ r) (h4 : |x 4| ≤ r) :
    ‖x‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).mpr (fin5_forall ?_ ?_ ?_ ?_ ?_) <;>
    simpa only [Real.norm_eq_abs]

private lemma fin3_sub_abs_le {u v : Fin 3 → ℝ} {r : ℝ} (h : ‖u - v‖ ≤ r) (i : Fin 3) :
    |u i - v i| ≤ r := (norm_le_pi_norm (u - v) i).trans h

private lemma fin5_sub_abs_le {u v : Fin 5 → ℝ} {r : ℝ} (h : ‖u - v‖ ≤ r) (i : Fin 5) :
    |u i - v i| ≤ r := (norm_le_pi_norm (u - v) i).trans h

private lemma sq_rpow_half {r : ℝ} (hr : 0 ≤ r) : (r ^ 2) ^ (1 / 2 : ℝ) = r := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; norm_num

private lemma ceRates_rpow_half :
    diagonalCounterexampleRates.θh ^ (1 / 2 : ℝ) = 396439 / 1584000 ∧
    diagonalCounterexampleRates.θr ^ (1 / 2 : ℝ) = 1801 / 7200 ∧
    diagonalCounterexampleRates.β1 ^ (1 / 2 : ℝ) = 26369 / 52800 ∧
    diagonalCounterexampleRates.β2 ^ (1 / 2 : ℝ) = 1 / 8 ∧
    diagonalCounterexampleRates.β3 ^ (1 / 2 : ℝ) = 1375 / 97 ∧
    diagonalCounterexampleRates.α1 ^ (1 / 2 : ℝ) = 1 / 8 ∧
    diagonalCounterexampleRates.α2 ^ (1 / 2 : ℝ) = 1 / 8 ∧
    diagonalCounterexampleRates.α3 ^ (1 / 2 : ℝ) = 1 / 2 ∧
    diagonalCounterexampleRates.φ ^ (1 / 2 : ℝ) = 1 / 8 ∧
    diagonalCounterexampleRates.τ ^ (1 / 2 : ℝ) = 1 / 8 ∧
    diagonalCounterexampleRates.γ ^ (1 / 2 : ℝ) = 1 / 4 ∧
    diagonalCounterexampleRates.μh ^ (1 / 2 : ℝ) = 1 / 4 ∧
    diagonalCounterexampleRates.μr ^ (1 / 2 : ℝ) = 1 / 4 ∧
    diagonalCounterexampleRates.δh ^ (1 / 2 : ℝ) = 1 / 4 ∧
    diagonalCounterexampleRates.δr ^ (1 / 2 : ℝ) = 1 / 4 := by
  rw [diagonalCounterexampleRates_def]
  refine ⟨sq_rpow_half (by norm_num), sq_rpow_half (by norm_num), sq_rpow_half (by norm_num),
    sq_rpow_half (by norm_num), sq_rpow_half (by norm_num), sq_rpow_half (by norm_num),
    sq_rpow_half (by norm_num), sq_rpow_half (by norm_num), sq_rpow_half (by norm_num),
    sq_rpow_half (by norm_num), sq_rpow_half (by norm_num), sq_rpow_half (by norm_num),
    sq_rpow_half (by norm_num), sq_rpow_half (by norm_num), sq_rpow_half (by norm_num)⟩

private noncomputable def ceX0 : EuclideanSpace ℝ (Fin 8) :=
  mkCompartments (396439 / 396000) 0 0 0 0 (1801 / 1800) 0 0

private lemma ceX0_eq :
    mkCompartments
      (diagonalCounterexampleRates.θh ^ (1 / 2 : ℝ) /
        diagonalCounterexampleRates.μh ^ (1 / 2 : ℝ))
      0 0 0 0
      (diagonalCounterexampleRates.θr ^ (1 / 2 : ℝ) /
        diagonalCounterexampleRates.μr ^ (1 / 2 : ℝ))
      0 0 = ceX0 := by
  rcases ceRates_rpow_half with ⟨hθh, hθr, -, -, -, -, -, -, -, -, -, hμh, hμr, -, -⟩
  rw [hθh, hθr, hμh, hμr]; dsimp only [ceX0]; norm_num

private noncomputable def ceM0 : ℝ := 1 / (2 : ℝ) ^ 60

private lemma ceM0_pos : 0 < ceM0 := by dsimp only [ceM0]; positivity

private lemma ceM0_rpow_half : ceM0 ^ (1 / 2 : ℝ) = 1 / (2 : ℝ) ^ 30 := by
  have h : ceM0 = ((1 / (2 : ℝ) ^ 30) : ℝ) ^ 2 := by dsimp only [ceM0]; norm_num
  rw [h, sq_rpow_half (by positivity)]

private lemma one_le_gamma_half : (1 : ℝ) ≤ Real.Gamma (1 / 2) := by
  rw [Real.Gamma_one_half_eq]
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith [Real.two_le_pi] : 1 ≤ Real.pi)

private lemma half_rl_norm_le {M₀ t M : ℝ} (g : ℝ → ℝ) (ht0 : 0 ≤ t) (htM : t ≤ M₀)
    (hM0 : 0 ≤ M) (hg : ∀ s ∈ Ioo 0 t, |g s| ≤ M) :
    |(1 / 2 : ℝ) * MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 g t| ≤
      M₀ ^ (1 / 2 : ℝ) * M := by
  have hrl := MeasureTheory.norm_riemannLiouvilleIntegral_le (α := 1 / 2) (a := 0) (by norm_num)
    ht0 (fun s hs ↦ (Real.norm_eq_abs (g s)).trans_le (hg s hs))
  rw [Real.norm_eq_abs, sub_zero] at hrl
  have hG32 : Real.Gamma ((1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) :=
    Real.Gamma_add_one (by norm_num)
  have hG_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have ht_pow : t ^ (1 / 2 : ℝ) ≤ M₀ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow ht0 htM (by norm_num)
  rw [abs_mul, abs_of_nonneg (by norm_num)]
  calc (1 / 2 : ℝ) * |MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 g t|
      ≤ (1 / 2 : ℝ) * (M * t ^ (1 / 2 : ℝ) / Real.Gamma ((1 / 2 : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hrl (by norm_num)
    _ = t ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) * M := by rw [hG32]; field_simp [hG_pos.ne']
    _ ≤ M₀ ^ (1 / 2 : ℝ) / 1 * M :=
        mul_le_mul_of_nonneg_right
          (div_le_div₀ (Real.rpow_nonneg (ht0.trans htM) _) ht_pow zero_lt_one one_le_gamma_half)
          hM0
    _ = M₀ ^ (1 / 2 : ℝ) * M := by rw [div_one]

private lemma abs_incidence_sub_le' {Bx By Bmax sx sy Ax Ay Nmin : ℝ}
    (hsx : 0 ≤ sx) (hsy : 0 ≤ sy) (hAx : 0 ≤ Ax) (hAy : 0 ≤ Ay)
    (hBy0 : 0 ≤ By) (hBy : By ≤ Bmax) (hN : 0 < Nmin)
    (h1 : Nmin ≤ sx + Ax) (h2 : Nmin ≤ sy + Ay) :
    |Bx * sx / (sx + Ax) - By * sy / (sy + Ay)| ≤
      |Bx - By| + (Bmax / Nmin) * (|sx - sy| + |Ax - Ay|) := by
  have hNx : 0 < sx + Ax := hN.trans_le h1
  have hNy : 0 < sy + Ay := hN.trans_le h2
  have hprod : 0 < (sx + Ax) * (sy + Ay) := mul_pos hNx hNy
  have hq : |sx / (sx + Ax) - sy / (sy + Ay)| ≤ (|sx - sy| + |Ax - Ay|) / Nmin := by
    have heq : sx / (sx + Ax) - sy / (sy + Ay) =
        (Ay * (sx - sy) - sy * (Ax - Ay)) / ((sx + Ax) * (sy + Ay)) := by
      field_simp [hNx.ne', hNy.ne']; ring
    rw [heq, abs_div, abs_of_pos hprod]
    have hnum : |Ay * (sx - sy) - sy * (Ax - Ay)| ≤ (sy + Ay) * (|sx - sy| + |Ax - Ay|) := by
      have hsub := abs_sub (Ay * (sx - sy)) (sy * (Ax - Ay))
      rw [abs_mul, abs_mul, abs_of_nonneg hAy, abs_of_nonneg hsy] at hsub
      linarith [mul_le_mul_of_nonneg_right (show Ay ≤ sy + Ay by linarith) (abs_nonneg (sx - sy)),
        mul_le_mul_of_nonneg_right (show sy ≤ sy + Ay by linarith) (abs_nonneg (Ax - Ay))]
    calc |Ay * (sx - sy) - sy * (Ax - Ay)| / ((sx + Ax) * (sy + Ay))
        ≤ (sy + Ay) * (|sx - sy| + |Ax - Ay|) / ((sx + Ax) * (sy + Ay)) :=
          div_le_div_of_nonneg_right hnum hprod.le
      _ = (|sx - sy| + |Ax - Ay|) / (sx + Ax) := by
          rw [mul_comm (sx + Ax) (sy + Ay)]; exact mul_div_mul_left _ _ hNy.ne'
      _ ≤ (|sx - sy| + |Ax - Ay|) / Nmin :=
          div_le_div_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _)) hN h1
  have hsplit : Bx * sx / (sx + Ax) - By * sy / (sy + Ay) =
      (Bx - By) * (sx / (sx + Ax)) + By * (sx / (sx + Ax) - sy / (sy + Ay)) := by ring
  have hfrac : |sx / (sx + Ax)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hsx hNx.le)]; exact (div_le_one hNx).mpr (by linarith)
  have hp1 : |(Bx - By) * (sx / (sx + Ax))| ≤ |Bx - By| := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)).trans_eq (mul_one _)
  have hp2 : |By * (sx / (sx + Ax) - sy / (sy + Ay))| ≤
      (Bmax / Nmin) * (|sx - sy| + |Ax - Ay|) := by
    rw [abs_mul, abs_of_nonneg hBy0]
    exact (mul_le_mul hBy hq (abs_nonneg _) (hBy0.trans hBy)).trans_eq (by ring)
  rw [hsplit]
  linarith [abs_add_le ((Bx - By) * (sx / (sx + Ax))) (By * (sx / (sx + Ax) - sy / (sy + Ay)))]

/-! ### Part 2: Closed-Form Rodent Quadratic Inversion and Contraction -/

private noncomputable def rodDrift (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let nr := z 0 + z 1 + z 2
  fun
  | 0 => 1801 / 7200 - (1375 / 97) * z 0 * z 2 / nr - (1 / 4) * z 0
  | 1 => (1375 / 97) * z 0 * z 2 / nr - (3 / 4) * z 1
  | 2 => (1 / 2) * z 1 - (1 / 2) * z 2

private noncomputable def rodW0 : Fin 3 → ℝ := ![1801 / 1800, 0, 0]
private noncomputable def rodZ2 : Fin 3 → ℝ := ![97 / 100, 1 / 40, 1 / 200]
private noncomputable def rodA : ℝ := 297165 / 99328

private noncomputable def rodB (w : Fin 3 → ℝ) : ℝ :=
  let W := w 0 + w 1 + (1801 / 14400)
  (1375 / 776) * ((1 / 4) * W + (11 / 8) * w 2) -
    (55 / 32) * ((1 / 4) * W + (1 / 4) * w 2) - (1 / 32) * ((11 / 8) * w 2 + (1 / 4) * w 1)

private noncomputable def rodC (w : Fin 3 → ℝ) : ℝ :=
  let W := w 0 + w 1 + (1801 / 14400)
  ((11 / 8) * w 2 + (1 / 4) * w 1) * ((1 / 4) * W + (1 / 4) * w 2)

private noncomputable def rodDisc (w : Fin 3 → ℝ) : ℝ :=
  (rodB w) ^ 2 + 4 * rodA * rodC w

private noncomputable def rodQuadSol (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let irVal := (rodB w + Real.sqrt (rodDisc w)) / (2 * rodA)
  let erVal := ((5 / 4) * irVal - w 2) / (1 / 4)
  let srVal := (w 0 + w 1 + (1801 / 14400) - (11 / 8) * erVal) / (9 / 8)
  ![srVal, erVal, irVal]

private lemma rod_quad_identity (w : Fin 3 → ℝ) (irVal : ℝ) :
    let erVal := ((5 / 4) * irVal - w 2) / (1 / 4)
    let srVal := (w 0 + w 1 + (1801 / 14400) - (11 / 8) * erVal) / (9 / 8)
    let nr := srVal + erVal + irVal
    (((11 / 8) * erVal - w 1) * nr - (1375 / 194) * srVal * irVal) * (9 / 128) =
      rodA * irVal ^ 2 - rodB w * irVal - rodC w := by
  dsimp only [rodA, rodB, rodC]; ring

private lemma rodB_w0 : rodB rodW0 = 59433 / 3973120 := by dsimp only [rodB, rodW0]; norm_num
private lemma rodC_w0 : rodC rodW0 = 0 := by dsimp only [rodC, rodW0]; norm_num

private lemma rodQuadSol_w0 : rodQuadSol rodW0 = rodZ2 := by
  have hsqrt : Real.sqrt (rodDisc rodW0) = 59433 / 3973120 := by
    have hdisc : rodDisc rodW0 = (59433 / 3973120 : ℝ) ^ 2 := by
      dsimp only [rodDisc]; rw [rodB_w0, rodC_w0]; ring
    rw [hdisc, Real.sqrt_sq (by norm_num)]
  ext i
  fin_cases i
  · change (rodW0 0 + rodW0 1 + 1801 / 14400 -
      11 / 8 * ((5 / 4 * ((rodB rodW0 + Real.sqrt (rodDisc rodW0)) / (2 * rodA)) -
        rodW0 2) / (1 / 4))) / (9 / 8) = rodZ2 0
    rw [hsqrt, rodB_w0]; dsimp only [rodW0, rodZ2, rodA]; norm_num
  · change (5 / 4 * ((rodB rodW0 + Real.sqrt (rodDisc rodW0)) / (2 * rodA)) -
      rodW0 2) / (1 / 4) = rodZ2 1
    rw [hsqrt, rodB_w0]; dsimp only [rodW0, rodZ2, rodA]; norm_num
  · change (rodB rodW0 + Real.sqrt (rodDisc rodW0)) / (2 * rodA) = rodZ2 2
    rw [hsqrt, rodB_w0]; dsimp only [rodZ2, rodA]; norm_num

private lemma rodB_sub (w w' : Fin 3 → ℝ) :
    rodB w - rodB w' =
      (165 / 12416) * (w 0 - w' 0) + (17 / 3104) * (w 1 - w' 1) +
        (48763 / 24832) * (w 2 - w' 2) := by
  dsimp only [rodB]; ring

private lemma rodB_bounds {w : Fin 3 → ℝ} (hw : ‖w - rodW0‖ ≤ 1 / (2 : ℝ) ^ 24) :
    (1 / 100 : ℝ) ≤ rodB w ∧ |rodB w| ≤ 1 / 50 ∧
    (1 / 16384 : ℝ) ≤ rodDisc w := by
  have hc0 := abs_le.mp (fin3_sub_abs_le hw 0)
  have hc1 := abs_le.mp (fin3_sub_abs_le hw 1)
  have hc2 := abs_le.mp (fin3_sub_abs_le hw 2)
  have hw0 : rodW0 0 = 1801 / 1800 := rfl
  have hw1 : rodW0 1 = 0 := rfl
  have hw2 : rodW0 2 = 0 := rfl
  rw [hw0] at hc0; rw [hw1] at hc1; rw [hw2] at hc2
  have hBdiff := rodB_sub w rodW0
  rw [rodB_w0, hw0, hw1, hw2] at hBdiff
  have hBlo : (1 : ℝ) / 100 ≤ rodB w := by linarith
  have hBhi : rodB w ≤ 1 / 50 := by linarith
  have hp : |(11 / 8 : ℝ) * w 2 + (1 / 4) * w 1| ≤ 2 * (1 / (2 : ℝ) ^ 24) := by
    rw [abs_le]; constructor <;> linarith
  have hq : |(1 / 4 : ℝ) * (w 0 + w 1 + 1801 / 14400) + (1 / 4) * w 2| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith
  have hC_le : |rodC w| ≤ 1 / (2 : ℝ) ^ 21 := by
    dsimp only [rodC]; rw [abs_mul]
    calc |(11 / 8 : ℝ) * w 2 + (1 / 4) * w 1| *
          |(1 / 4 : ℝ) * (w 0 + w 1 + 1801 / 14400) + (1 / 4) * w 2|
        ≤ (2 * (1 / (2 : ℝ) ^ 24)) * (1 / 2) := mul_le_mul hp hq (abs_nonneg _) (by positivity)
      _ ≤ 1 / (2 : ℝ) ^ 21 := by norm_num
  have hC1 : -(1 / (2 : ℝ) ^ 21) ≤ rodC w := (abs_le.mp hC_le).1
  have hBsq : (1 / 100 : ℝ) ^ 2 ≤ (rodB w) ^ 2 := by nlinarith
  refine ⟨hBlo, abs_le.mpr ⟨by linarith, hBhi⟩, ?_⟩
  dsimp only [rodDisc, rodA]; linarith

private lemma rodQuadSol_lip {w w' : Fin 3 → ℝ}
    (hw : ‖w - rodW0‖ ≤ 1 / (2 : ℝ) ^ 24) (hw' : ‖w' - rodW0‖ ≤ 1 / (2 : ℝ) ^ 24) :
    ‖rodQuadSol w - rodQuadSol w'‖ ≤ 2000 * ‖w - w'‖ := by
  let d := ‖w - w'‖
  have hd_nn : 0 ≤ d := norm_nonneg _
  have hd0 := abs_le.mp (fin3_sub_abs_le (le_refl d) 0)
  have hd1 := abs_le.mp (fin3_sub_abs_le (le_refl d) 1)
  have hd2 := abs_le.mp (fin3_sub_abs_le (le_refl d) 2)
  have hBdiff : |rodB w - rodB w'| ≤ 4 * d := by
    rw [rodB_sub, abs_le]; constructor <;> linarith
  have ⟨_, hBw, hDw⟩ := rodB_bounds hw
  have ⟨_, hBw', hDw'⟩ := rodB_bounds hw'
  have hCdiff : |rodC w - rodC w'| ≤ 2 * d := by
    let p_f : (Fin 3 → ℝ) → ℝ := fun u ↦ (11 / 8) * u 2 + (1 / 4) * u 1
    let q_f : (Fin 3 → ℝ) → ℝ := fun u ↦ (1 / 4) * (u 0 + u 1 + 1801 / 14400) + (1 / 4) * u 2
    have hc1 := abs_le.mp (fin3_sub_abs_le hw 1)
    have hc2 := abs_le.mp (fin3_sub_abs_le hw 2)
    have hc0' := abs_le.mp (fin3_sub_abs_le hw' 0)
    have hc1' := abs_le.mp (fin3_sub_abs_le hw' 1)
    have hc2' := abs_le.mp (fin3_sub_abs_le hw' 2)
    have hpw : |p_f w| ≤ 1 / 100 := by
      have hw1 : rodW0 1 = 0 := rfl; have hw2 : rodW0 2 = 0 := rfl
      rw [hw1] at hc1; rw [hw2] at hc2; dsimp only [p_f]; rw [abs_le]; constructor <;> linarith
    have hqw' : |q_f w'| ≤ 1 / 2 := by
      have hw0 : rodW0 0 = 1801 / 1800 := rfl
      have hw1 : rodW0 1 = 0 := rfl; have hw2 : rodW0 2 = 0 := rfl
      rw [hw0] at hc0'; rw [hw1] at hc1'; rw [hw2] at hc2'
      dsimp only [q_f]; rw [abs_le]; constructor <;> linarith
    have hpdiff : |p_f w - p_f w'| ≤ 2 * d := by
      rw [show p_f w - p_f w' = (11 / 8) * (w 2 - w' 2) + (1 / 4) * (w 1 - w' 1) by
        dsimp only [p_f]; ring, abs_le]; constructor <;> linarith
    have hqdiff : |q_f w - q_f w'| ≤ d := by
      rw [show q_f w - q_f w' = (1 / 4) * (w 0 - w' 0) + (1 / 4) * (w 1 - w' 1) +
        (1 / 4) * (w 2 - w' 2) by dsimp only [q_f]; ring, abs_le]; constructor <;> linarith
    have hsplit : rodC w - rodC w' = p_f w * (q_f w - q_f w') + (p_f w - p_f w') * q_f w' := by
      dsimp only [rodC, p_f, q_f]; ring
    rw [hsplit]
    calc |p_f w * (q_f w - q_f w') + (p_f w - p_f w') * q_f w'|
        ≤ |p_f w| * |q_f w - q_f w'| + |p_f w - p_f w'| * |q_f w'| := by
          simpa only [abs_mul] using abs_add_le (p_f w * (q_f w - q_f w'))
            ((p_f w - p_f w') * q_f w')
      _ ≤ (1 / 100) * d + (2 * d) * (1 / 2) :=
          add_le_add (mul_le_mul hpw hqdiff (abs_nonneg _) (by positivity))
            (mul_le_mul hpdiff hqw' (abs_nonneg _) (by positivity))
      _ ≤ 2 * d := by linarith
  have hdisc_diff : |rodDisc w - rodDisc w'| ≤ 25 * d := by
    have hBsum : |rodB w + rodB w'| ≤ 1 / 25 := by
      linarith [abs_add_le (rodB w) (rodB w')]
    have h4A : 0 < 4 * rodA := by dsimp only [rodA]; norm_num
    rw [show rodDisc w - rodDisc w' =
        (rodB w + rodB w') * (rodB w - rodB w') + 4 * rodA * (rodC w - rodC w') by
      dsimp only [rodDisc]; ring]
    calc |(rodB w + rodB w') * (rodB w - rodB w') + 4 * rodA * (rodC w - rodC w')|
        ≤ |rodB w + rodB w'| * |rodB w - rodB w'| + (4 * rodA) * |rodC w - rodC w'| := by
          simpa only [abs_mul, abs_of_pos h4A] using
            abs_add_le ((rodB w + rodB w') * (rodB w - rodB w')) (4 * rodA * (rodC w - rodC w'))
      _ ≤ (1 / 25) * (4 * d) + (4 * rodA) * (2 * d) :=
          add_le_add (mul_le_mul hBsum hBdiff (abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left hCdiff h4A.le)
      _ ≤ 25 * d := by dsimp only [rodA]; linarith
  have hsq_sum : (1 : ℝ) / 64 ≤ Real.sqrt (rodDisc w) + Real.sqrt (rodDisc w') := by
    have h128 : (1 / 128 : ℝ) = Real.sqrt (1 / 16384) := by
      rw [show (1 / 16384 : ℝ) = (1 / 128) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [h128 ▸ Real.sqrt_le_sqrt hDw, h128 ▸ Real.sqrt_le_sqrt hDw']
  have hsqrt_diff : |Real.sqrt (rodDisc w) - Real.sqrt (rodDisc w')| ≤ 1600 * d := by
    have hmul : (Real.sqrt (rodDisc w) - Real.sqrt (rodDisc w')) *
        (Real.sqrt (rodDisc w) + Real.sqrt (rodDisc w')) = rodDisc w - rodDisc w' := by
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ rodDisc w),
        Real.sq_sqrt (by linarith : 0 ≤ rodDisc w')]
    have hsum_pos : 0 < Real.sqrt (rodDisc w) + Real.sqrt (rodDisc w') := by linarith
    rw [eq_div_of_mul_eq hsum_pos.ne' hmul, abs_div, abs_of_pos hsum_pos]
    calc |rodDisc w - rodDisc w'| / (Real.sqrt (rodDisc w) + Real.sqrt (rodDisc w'))
        ≤ (25 * d) / (1 / 64) :=
          div_le_div₀ (by positivity) hdisc_diff (by norm_num) hsq_sum
      _ = 1600 * d := by ring
  have hir_diff : |rodQuadSol w 2 - rodQuadSol w' 2| ≤ 270 * d := by
    have hs : rodQuadSol w 2 - rodQuadSol w' 2 =
        ((rodB w - rodB w') + (Real.sqrt (rodDisc w) - Real.sqrt (rodDisc w'))) / (2 * rodA) := by
      change (rodB w + Real.sqrt (rodDisc w)) / (2 * rodA) -
        (rodB w' + Real.sqrt (rodDisc w')) / (2 * rodA) = _; ring
    have h2A : 0 < 2 * rodA := by dsimp only [rodA]; norm_num
    have habs := abs_add_le (rodB w - rodB w') (Real.sqrt (rodDisc w) - Real.sqrt (rodDisc w'))
    rw [hs, abs_div, abs_of_pos h2A]
    calc |(rodB w - rodB w') + (Real.sqrt (rodDisc w) - Real.sqrt (rodDisc w'))| / (2 * rodA)
        ≤ (4 * d + 1600 * d) / (2 * rodA) := div_le_div_of_nonneg_right (by linarith [habs]) h2A.le
      _ ≤ 270 * d := by dsimp only [rodA]; rw [div_le_iff₀ (by norm_num)]; linarith
  have her_diff : |rodQuadSol w 1 - rodQuadSol w' 1| ≤ 1400 * d := by
    have hs : rodQuadSol w 1 - rodQuadSol w' 1 =
        5 * (rodQuadSol w 2 - rodQuadSol w' 2) - 4 * (w 2 - w' 2) := by
      change ((5 / 4) * ((rodB w + Real.sqrt (rodDisc w)) / (2 * rodA)) - w 2) / (1 / 4) -
        ((5 / 4) * ((rodB w' + Real.sqrt (rodDisc w')) / (2 * rodA)) - w' 2) / (1 / 4) =
        5 * ((rodB w + Real.sqrt (rodDisc w)) / (2 * rodA) -
          (rodB w' + Real.sqrt (rodDisc w')) / (2 * rodA)) - 4 * (w 2 - w' 2)
      ring
    have h5 := abs_le.mp hir_diff
    rw [hs, abs_le]; constructor <;> linarith
  have hsr_diff : |rodQuadSol w 0 - rodQuadSol w' 0| ≤ 2000 * d := by
    have hs : rodQuadSol w 0 - rodQuadSol w' 0 =
        (8 / 9) * ((w 0 - w' 0) + (w 1 - w' 1)) -
          (11 / 9) * (rodQuadSol w 1 - rodQuadSol w' 1) := by
      change (w 0 + w 1 + (1801 / 14400) -
          (11 / 8) * (((5 / 4) * ((rodB w + Real.sqrt (rodDisc w)) / (2 * rodA)) -
            w 2) / (1 / 4))) / (9 / 8) -
        (w' 0 + w' 1 + (1801 / 14400) -
          (11 / 8) * (((5 / 4) * ((rodB w' + Real.sqrt (rodDisc w')) / (2 * rodA)) -
            w' 2) / (1 / 4))) / (9 / 8) =
        (8 / 9) * ((w 0 - w' 0) + (w 1 - w' 1)) -
          (11 / 9) * ((((5 / 4) * ((rodB w + Real.sqrt (rodDisc w)) / (2 * rodA)) - w 2) /
            (1 / 4)) - (((5 / 4) * ((rodB w' + Real.sqrt (rodDisc w')) / (2 * rodA)) -
              w' 2) / (1 / 4)))
      ring
    have h_er := abs_le.mp her_diff
    rw [hs, abs_le]; constructor <;> linarith
  exact fin3_pi_norm_le (mul_nonneg (by norm_num) hd_nn) hsr_diff (her_diff.trans (by linarith))
    (hir_diff.trans (by linarith))

private lemma rodQuadSol_eq_fixed {w : Fin 3 → ℝ} (hw : ‖w - rodW0‖ ≤ 1 / (2 : ℝ) ^ 24) :
    (∀ i : Fin 3, |rodQuadSol w i - rodZ2 i| ≤ 2000 * ‖w - rodW0‖) ∧
    (∀ i : Fin 3, rodQuadSol w i - (1 / 2) * rodDrift (rodQuadSol w) i = w i) := by
  have hlip := rodQuadSol_lip hw (show ‖rodW0 - rodW0‖ ≤ 1 / (2 : ℝ) ^ 24 by simp)
  rw [rodQuadSol_w0] at hlip
  have hbox : ∀ i : Fin 3, |rodQuadSol w i - rodZ2 i| ≤ 2000 * ‖w - rodW0‖ := fun i ↦
    (norm_le_pi_norm (rodQuadSol w - rodZ2) i).trans hlip
  have hb_small : ∀ i : Fin 3, |rodQuadSol w i - rodZ2 i| ≤ 1 / 500 := fun i ↦
    (hbox i).trans ((mul_le_mul_of_nonneg_left hw (by norm_num)).trans (by norm_num))
  have hb0 := abs_le.mp (hb_small 0)
  have hb1 := abs_le.mp (hb_small 1)
  have hb2 := abs_le.mp (hb_small 2)
  have hz0 : rodZ2 0 = 97 / 100 := rfl
  have hz1 : rodZ2 1 = 1 / 40 := rfl
  have hz2 : rodZ2 2 = 1 / 200 := rfl
  rw [hz0] at hb0; rw [hz1] at hb1; rw [hz2] at hb2
  have hnr_ne : rodQuadSol w 0 + rodQuadSol w 1 + rodQuadSol w 2 ≠ 0 := by linarith
  refine ⟨hbox, fun i ↦ ?_⟩
  have hdisc_nn : 0 ≤ rodDisc w := by linarith [(rodB_bounds hw).2.2]
  set irVal := (rodB w + Real.sqrt (rodDisc w)) / (2 * rodA)
  have hquad0 : rodA * irVal ^ 2 - rodB w * irVal - rodC w = 0 := by
    have hA_ne : (rodA : ℝ) ≠ 0 := by dsimp only [rodA]; norm_num
    have hexp : rodA * irVal ^ 2 - rodB w * irVal - rodC w =
        (Real.sqrt (rodDisc w) ^ 2 - rodDisc w) / (4 * rodA) := by
      dsimp only [irVal, rodDisc]; field_simp [hA_ne]; ring
    rw [hexp, Real.sq_sqrt hdisc_nn, sub_self, zero_div]
  have h0_eq : rodQuadSol w 0 = (w 0 + w 1 + (1801 / 14400) -
      (11 / 8) * (((5 / 4) * irVal - w 2) / (1 / 4))) / (9 / 8) := rfl
  have h1_eq : rodQuadSol w 1 = ((5 / 4) * irVal - w 2) / (1 / 4) := rfl
  have h2_eq : rodQuadSol w 2 = irVal := rfl
  have hid := rod_quad_identity w irVal
  dsimp only at hid
  have hq_scaled : (((11 / 8) * rodQuadSol w 1 - w 1) *
        (rodQuadSol w 0 + rodQuadSol w 1 + rodQuadSol w 2) -
      (1375 / 194) * rodQuadSol w 0 * rodQuadSol w 2) * (9 / 128) = 0 := by
    rw [h0_eq, h1_eq, h2_eq]; exact hid.trans hquad0
  have hq : ((11 / 8) * rodQuadSol w 1 - w 1) *
      (rodQuadSol w 0 + rodQuadSol w 1 + rodQuadSol w 2) -
      (1375 / 194) * rodQuadSol w 0 * rodQuadSol w 2 = 0 := by linarith
  have h_er : rodQuadSol w 1 - (1 / 2) * rodDrift (rodQuadSol w) 1 = w 1 := by
    dsimp only [rodDrift]; field_simp [hnr_ne]; linarith
  have h_sr : rodQuadSol w 0 - (1 / 2) * rodDrift (rodQuadSol w) 0 = w 0 := by
    have h12 : (rodQuadSol w 0 - (1 / 2) * rodDrift (rodQuadSol w) 0) +
        (rodQuadSol w 1 - (1 / 2) * rodDrift (rodQuadSol w) 1) = w 0 + w 1 := by
      dsimp only [rodDrift]; rw [h0_eq, h1_eq]; field_simp [hnr_ne]; ring
    linarith
  have h_ir : rodQuadSol w 2 - (1 / 2) * rodDrift (rodQuadSol w) 2 = w 2 := by
    dsimp only [rodDrift]; rw [h1_eq, h2_eq]; ring
  revert i; exact fin3_forall h_sr h_er h_ir

private lemma continuousOn_rodQuadSol :
    ContinuousOn rodQuadSol (Metric.closedBall rodW0 (1 / (2 : ℝ) ^ 24)) := by
  have hW : Continuous (fun w : Fin 3 → ℝ ↦ w 0 + w 1 + (1801 / 14400)) :=
    ((continuous_apply 0).add (continuous_apply 1)).add continuous_const
  have hB : Continuous (rodB : (Fin 3 → ℝ) → ℝ) :=
    ((continuous_const.mul ((continuous_const.mul hW).add
      (continuous_const.mul (continuous_apply 2)))).sub
      (continuous_const.mul ((continuous_const.mul hW).add
        (continuous_const.mul (continuous_apply 2))))).sub
      (continuous_const.mul ((continuous_const.mul (continuous_apply 2)).add
        (continuous_const.mul (continuous_apply 1))))
  have hC : Continuous (rodC : (Fin 3 → ℝ) → ℝ) :=
    ((continuous_const.mul (continuous_apply 2)).add
      (continuous_const.mul (continuous_apply 1))).mul
      ((continuous_const.mul hW).add (continuous_const.mul (continuous_apply 2)))
  have hir : ContinuousOn (fun w : Fin 3 → ℝ ↦ (rodB w + Real.sqrt (rodDisc w)) / (2 * rodA))
      (Metric.closedBall rodW0 (1 / (2 : ℝ) ^ 24)) :=
    ((hB.add ((hB.pow 2).add (continuous_const.mul hC)).sqrt).div_const _).continuousOn
  have her : ContinuousOn (fun w : Fin 3 → ℝ ↦
      ((5 / 4) * ((rodB w + Real.sqrt (rodDisc w)) / (2 * rodA)) - w 2) / (1 / 4))
      (Metric.closedBall rodW0 (1 / (2 : ℝ) ^ 24)) :=
    ((continuousOn_const.mul hir).sub (continuous_apply 2).continuousOn).div_const _
  have hsr : ContinuousOn (fun w : Fin 3 → ℝ ↦
      (w 0 + w 1 + 1801 / 14400 -
        (11 / 8) * (((5 / 4) * ((rodB w + Real.sqrt (rodDisc w)) / (2 * rodA)) - w 2) /
          (1 / 4))) / (9 / 8))
      (Metric.closedBall rodW0 (1 / (2 : ℝ) ^ 24)) :=
    ((hW.continuousOn).sub (continuousOn_const.mul her)).div_const _
  rw [continuousOn_pi]; exact fin3_forall hsr her hir

private noncomputable def rodBox : Set C(Icc (0 : ℝ) ceM0, Fin 3 → ℝ) :=
  {Z | ∀ t : Icc (0 : ℝ) ceM0, ∀ i : Fin 3, |Z t i - rodZ2 i| ≤ 1 / 500000}

private lemma isClosed_rodBox : IsClosed rodBox := by
  have heq : rodBox = ⋂ t : Icc (0 : ℝ) ceM0, ⋂ i : Fin 3,
      {Z : C(Icc (0 : ℝ) ceM0, Fin 3 → ℝ) | |Z t i - rodZ2 i| ≤ 1 / 500000} := by
    ext Z; simp [rodBox]
  rw [heq]
  refine isClosed_iInter fun t ↦ isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  exact ((continuous_apply i).comp
    (ContinuousMap.evalCLM ℝ (M := Fin 3 → ℝ) t).continuous).sub continuous_const |>.abs

private lemma rodBox_bounds {z : Fin 3 → ℝ}
    (hz : ∀ i : Fin 3, |z i - rodZ2 i| ≤ 1 / 500000) :
    (96 / 100 ≤ z 0 ∧ z 0 ≤ 1) ∧ (0 ≤ z 1 ∧ z 1 ≤ 1 / 20) ∧ (3 / 1000 ≤ z 2 ∧ z 2 ≤ 1 / 100) ∧
    1 / 2 ≤ z 0 + z 1 + z 2 ∧ ∀ i : Fin 3, |rodDrift z i| ≤ 1 := by
  have h0 := abs_le.mp (hz 0); have h1 := abs_le.mp (hz 1); have h2 := abs_le.mp (hz 2)
  have e0 : rodZ2 0 = 97 / 100 := rfl
  have e1 : rodZ2 1 = 1 / 40 := rfl
  have e2 : rodZ2 2 = 1 / 200 := rfl
  rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
  have hinc_nn : 0 ≤ (1375 / 97 : ℝ) * z 0 * z 2 / (z 0 + z 1 + z 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (by linarith)
  have hinc_le : (1375 / 97 : ℝ) * z 0 * z 2 / (z 0 + z 1 + z 2) ≤ 1 / 3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    by linarith, fin3_forall ?_ ?_ ?_⟩ <;> dsimp only [rodDrift] <;> rw [abs_le] <;>
    constructor <;> linarith

private lemma rodDrift_lip {z z' : Fin 3 → ℝ}
    (hz : ∀ i : Fin 3, |z i - rodZ2 i| ≤ 1 / 500000)
    (hz' : ∀ i : Fin 3, |z' i - rodZ2 i| ≤ 1 / 500000) :
    ∀ i : Fin 3, |rodDrift z i - rodDrift z' i| ≤ 17 * ‖z - z'‖ := by
  obtain ⟨⟨hz0_lo, hz0_hi⟩, ⟨hz1_lo, _⟩, ⟨hz2_lo, hz2_hi⟩, hnr, _⟩ := rodBox_bounds hz
  obtain ⟨⟨hz0'_lo, _⟩, ⟨hz1'_lo, _⟩, ⟨hz2'_lo, hz2'_hi⟩, hnr', _⟩ := rodBox_bounds hz'
  let d := ‖z - z'‖
  have hd0 := abs_le.mp (fin3_sub_abs_le (le_refl d) 0)
  have hd1 := abs_le.mp (fin3_sub_abs_le (le_refl d) 1)
  have hd2 := abs_le.mp (fin3_sub_abs_le (le_refl d) 2)
  have hinc0 := abs_incidence_sub_le'
    (Bx := (1375 / 97 : ℝ) * z 2) (By := (1375 / 97 : ℝ) * z' 2) (Bmax := 1375 / 9700)
    (sx := z 0) (sy := z' 0) (Ax := z 1 + z 2) (Ay := z' 1 + z' 2) (Nmin := 1 / 2)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by nlinarith) (by norm_num) (by linarith) (by linarith)
  have hBdiff : |(1375 / 97 : ℝ) * z 2 - (1375 / 97 : ℝ) * z' 2| ≤ (1375 / 97) * d := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr hd2) (by norm_num)
  have hAdiff : |z 1 + z 2 - (z' 1 + z' 2)| ≤ 2 * d := by
    rw [show z 1 + z 2 - (z' 1 + z' 2) = (z 1 - z' 1) + (z 2 - z' 2) by ring, abs_le]
    constructor <;> linarith
  have hinc : |(1375 / 97 : ℝ) * z 0 * z 2 / (z 0 + z 1 + z 2) -
      (1375 / 97) * z' 0 * z' 2 / (z' 0 + z' 1 + z' 2)| ≤ 16 * d := by
    have hrew : (1375 / 97 : ℝ) * z 0 * z 2 / (z 0 + z 1 + z 2) -
        (1375 / 97) * z' 0 * z' 2 / (z' 0 + z' 1 + z' 2) =
        (1375 / 97 * z 2) * z 0 / (z 0 + (z 1 + z 2)) -
          (1375 / 97 * z' 2) * z' 0 / (z' 0 + (z' 1 + z' 2)) := by ring
    have h0' : |z 0 - z' 0| ≤ d := abs_le.mpr hd0
    rw [hrew]; linarith
  refine fin3_forall ?_ ?_ ?_
  · dsimp only [rodDrift]
    rw [show 1801 / 7200 - 1375 / 97 * z 0 * z 2 / (z 0 + z 1 + z 2) - 1 / 4 * z 0 -
          (1801 / 7200 - 1375 / 97 * z' 0 * z' 2 / (z' 0 + z' 1 + z' 2) - 1 / 4 * z' 0) =
        -((1375 / 97 * z 0 * z 2 / (z 0 + z 1 + z 2) -
            1375 / 97 * z' 0 * z' 2 / (z' 0 + z' 1 + z' 2)) + (1 / 4) * (z 0 - z' 0)) by ring,
      abs_neg]
    have hm : |(1 / 4 : ℝ) * (z 0 - z' 0)| ≤ (1 / 4) * d := by
      rw [abs_mul, abs_of_pos (by norm_num)]; linarith [abs_le.mpr hd0]
    linarith [abs_add_le (1375 / 97 * z 0 * z 2 / (z 0 + z 1 + z 2) -
      1375 / 97 * z' 0 * z' 2 / (z' 0 + z' 1 + z' 2)) ((1 / 4) * (z 0 - z' 0))]
  · dsimp only [rodDrift]
    rw [show 1375 / 97 * z 0 * z 2 / (z 0 + z 1 + z 2) - 3 / 4 * z 1 -
          (1375 / 97 * z' 0 * z' 2 / (z' 0 + z' 1 + z' 2) - 3 / 4 * z' 1) =
        (1375 / 97 * z 0 * z 2 / (z 0 + z 1 + z 2) -
          1375 / 97 * z' 0 * z' 2 / (z' 0 + z' 1 + z' 2)) - (3 / 4) * (z 1 - z' 1) by ring]
    have hm : |(3 / 4 : ℝ) * (z 1 - z' 1)| ≤ (3 / 4) * d := by
      rw [abs_mul, abs_of_pos (by norm_num)]; linarith [abs_le.mpr hd1]
    linarith [abs_sub (1375 / 97 * z 0 * z 2 / (z 0 + z 1 + z 2) -
      1375 / 97 * z' 0 * z' 2 / (z' 0 + z' 1 + z' 2)) ((3 / 4) * (z 1 - z' 1))]
  · dsimp only [rodDrift]
    rw [show 1 / 2 * z 1 - 1 / 2 * z 2 - (1 / 2 * z' 1 - 1 / 2 * z' 2) =
        (1 / 2) * (z 1 - z' 1) - (1 / 2) * (z 2 - z' 2) by ring, abs_le]
    constructor <;> linarith

private noncomputable def rodExtend (Z : C(Icc (0 : ℝ) ceM0, Fin 3 → ℝ)) (t : ℝ) : Fin 3 → ℝ :=
  if ht : t ∈ Icc (0 : ℝ) ceM0 then Z ⟨t, ht⟩ else rodZ2

private lemma rodExtend_apply (Z : C(Icc (0 : ℝ) ceM0, Fin 3 → ℝ)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) ceM0) : rodExtend Z t = Z ⟨t, ht⟩ := by
  dsimp only [rodExtend]; split_ifs; rfl

private lemma rodExtend_continuousOn (Z : C(Icc (0 : ℝ) ceM0, Fin 3 → ℝ)) :
    ContinuousOn (rodExtend Z) (Icc 0 ceM0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Icc (0 : ℝ) ceM0).domRestrict (rodExtend Z) = Z := by
    ext ⟨t, ht⟩ i; dsimp only [Set.domRestrict_apply]; rw [rodExtend_apply _ ht]
  rw [heq]; exact Z.continuous

private lemma continuousOn_rodDrift_comp (Z : C(Icc (0 : ℝ) ceM0, Fin 3 → ℝ))
    (hZ : Z ∈ rodBox) : ContinuousOn (fun t ↦ rodDrift (rodExtend Z t)) (Icc 0 ceM0) := by
  have hz_cont := rodExtend_continuousOn Z
  have hc0 := (continuous_apply 0).comp_continuousOn hz_cont
  have hc1 := (continuous_apply 1).comp_continuousOn hz_cont
  have hc2 := (continuous_apply 2).comp_continuousOn hz_cont
  have hnr_ne : ∀ t ∈ Icc (0 : ℝ) ceM0,
      rodExtend Z t 0 + rodExtend Z t 1 + rodExtend Z t 2 ≠ 0 := fun t ht ↦ by
    have h := (rodBox_bounds (hZ ⟨t, ht⟩)).2.2.2.1
    rw [rodExtend_apply _ ht]; linarith
  have hinc : ContinuousOn (fun t ↦ (1375 / 97 : ℝ) * rodExtend Z t 0 * rodExtend Z t 2 /
      (rodExtend Z t 0 + rodExtend Z t 1 + rodExtend Z t 2)) (Icc 0 ceM0) :=
    ((continuousOn_const.mul hc0).mul hc2).div ((hc0.add hc1).add hc2) hnr_ne
  rw [continuousOn_pi]
  intro i; fin_cases i
  · exact (continuousOn_const.sub hinc).sub (continuousOn_const.mul hc0)
  · exact hinc.sub (continuousOn_const.mul hc1)
  · exact (continuousOn_const.mul hc1).sub (continuousOn_const.mul hc2)

private noncomputable def rodWMap (Z : C(Icc (0 : ℝ) ceM0, Fin 3 → ℝ)) (t : Icc (0 : ℝ) ceM0) :
    Fin 3 → ℝ :=
  fun i ↦ rodW0 i + (1 / 2) * MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
    (fun s ↦ rodDrift (rodExtend Z s) i) t.1

private lemma rodWMap_mem_ball (Z : C(Icc (0 : ℝ) ceM0, Fin 3 → ℝ)) (hZ : Z ∈ rodBox)
    (t : Icc (0 : ℝ) ceM0) : ‖rodWMap Z t - rodW0‖ ≤ 1 / (2 : ℝ) ^ 30 := by
  have hcoord : ∀ i : Fin 3, |(rodWMap Z t - rodW0) i| ≤ 1 / (2 : ℝ) ^ 30 := fun i ↦ by
    have hsub : (rodWMap Z t - rodW0) i =
        (1 / 2) * MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
          (fun s ↦ rodDrift (rodExtend Z s) i) t.1 := by
      change rodWMap Z t i - rodW0 i = _; dsimp only [rodWMap]; ring
    rw [hsub]
    have h1 := half_rl_norm_le (fun s ↦ rodDrift (rodExtend Z s) i) t.2.1 t.2.2 zero_le_one
      fun s hs ↦ by
        have hs_mem : s ∈ Icc (0 : ℝ) ceM0 := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
        have hb := (rodBox_bounds (hZ ⟨s, hs_mem⟩)).2.2.2.2 i
        rw [rodExtend_apply _ hs_mem]; exact hb
    rwa [mul_one, ceM0_rpow_half] at h1
  exact fin3_pi_norm_le (by positivity) (hcoord 0) (hcoord 1) (hcoord 2)

private lemma exists_rodent_volterra_solution :
    ∃ Zstar : C(Icc (0 : ℝ) ceM0, Fin 3 → ℝ),
      Zstar ∈ rodBox ∧
      (∀ t : Icc (0 : ℝ) ceM0,
        Zstar t = fun i ↦ rodW0 i + (1 / 2) *
          MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
            (fun s ↦ rodDrift (rodExtend Zstar s) i) t.1 +
          (1 / 2) * rodDrift (Zstar t) i) := by
  let _ : Nonempty rodBox := ⟨⟨ContinuousMap.const _ rodZ2, fun _ i ↦ by simp⟩⟩
  have _ : CompleteSpace rodBox := isClosed_rodBox.completeSpace_coe
  have h24 : ∀ w : Fin 3 → ℝ, ‖w - rodW0‖ ≤ 1 / (2 : ℝ) ^ 30 → ‖w - rodW0‖ ≤ 1 / (2 : ℝ) ^ 24 :=
    fun w hw ↦ hw.trans (by norm_num)
  have hcont_w : ∀ Z : rodBox, Continuous (rodWMap Z.1) := fun Z ↦ continuous_pi fun i ↦
    continuous_const.add (continuous_const.mul (continuousOn_iff_continuous_domRestrict.mp
      (MeasureTheory.continuousOn_riemannLiouvilleIntegral (by norm_num) ceM0_pos.le
        ((continuous_apply i).comp_continuousOn (continuousOn_rodDrift_comp Z.1 Z.2)))))
  let Fval : rodBox → C(Icc (0 : ℝ) ceM0, Fin 3 → ℝ) := fun Z ↦
    ⟨fun t ↦ rodQuadSol (rodWMap Z.1 t),
      continuousOn_rodQuadSol.comp_continuous (hcont_w Z)
        (fun t ↦ h24 _ (rodWMap_mem_ball Z.1 Z.2 t))⟩
  have hF_mem : ∀ Z : rodBox, Fval Z ∈ rodBox := fun Z t i ↦ by
    have h30 := rodWMap_mem_ball Z.1 Z.2 t
    exact ((rodQuadSol_eq_fixed (h24 _ h30)).1 i).trans
      ((mul_le_mul_of_nonneg_left h30 (by norm_num)).trans (by norm_num))
  let F : rodBox → rodBox := fun Z ↦ ⟨Fval Z, hF_mem Z⟩
  have hF_lip : LipschitzWith (Real.toNNReal (1 / 2)) F := by
    refine LipschitzWith.of_dist_le' fun Z W ↦ ?_
    change dist (Fval Z) (Fval W) ≤ (1 / 2) * dist Z.1 W.1
    rw [dist_eq_norm, dist_eq_norm,
      ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg _))]
    intro t
    have hq := rodQuadSol_lip (h24 _ (rodWMap_mem_ball Z.1 Z.2 t))
      (h24 _ (rodWMap_mem_ball W.1 W.2 t))
    have hw : ‖rodWMap Z.1 t - rodWMap W.1 t‖ ≤ (1 / (2 : ℝ) ^ 30) * (17 * ‖Z.1 - W.1‖) := by
      have hnn : 0 ≤ (1 / (2 : ℝ) ^ 30) * (17 * ‖Z.1 - W.1‖) := by positivity
      have hcoord : ∀ i : Fin 3,
          |(rodWMap Z.1 t - rodWMap W.1 t) i| ≤ (1 / (2 : ℝ) ^ 30) * (17 * ‖Z.1 - W.1‖) :=
        fun i ↦ by
          have hgi : ContinuousOn (fun s ↦ rodDrift (rodExtend Z.1 s) i) (Icc 0 t.1) :=
            ((continuous_apply i).comp_continuousOn (continuousOn_rodDrift_comp Z.1 Z.2)).mono
              (Icc_subset_Icc_right t.2.2)
          have hhi : ContinuousOn (fun s ↦ rodDrift (rodExtend W.1 s) i) (Icc 0 t.1) :=
            ((continuous_apply i).comp_continuousOn (continuousOn_rodDrift_comp W.1 W.2)).mono
              (Icc_subset_Icc_right t.2.2)
          have hrl_sub := MeasureTheory.riemannLiouvilleIntegral_sub
            (hgi.riemannLiouvilleIntegrable (α := 1 / 2) (by norm_num))
            (hhi.riemannLiouvilleIntegrable (α := 1 / 2) (by norm_num))
          have hsub : (rodWMap Z.1 t - rodWMap W.1 t) i =
              (1 / 2) * MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
                (fun s ↦ rodDrift (rodExtend Z.1 s) i - rodDrift (rodExtend W.1 s) i) t.1 := by
            change rodWMap Z.1 t i - rodWMap W.1 t i = _
            dsimp only [rodWMap]
            rw [add_sub_add_left_eq_sub, ← mul_sub, ← hrl_sub]; rfl
          rw [hsub]
          have h1 := half_rl_norm_le (M := 17 * ‖Z.1 - W.1‖)
            (fun s ↦ rodDrift (rodExtend Z.1 s) i - rodDrift (rodExtend W.1 s) i)
            t.2.1 t.2.2 (mul_nonneg (by norm_num) (norm_nonneg _)) fun s hs ↦ by
              have hs_mem : s ∈ Icc (0 : ℝ) ceM0 := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
              have hl := rodDrift_lip (Z.2 ⟨s, hs_mem⟩) (W.2 ⟨s, hs_mem⟩) i
              have hZW : ‖Z.1 ⟨s, hs_mem⟩ - W.1 ⟨s, hs_mem⟩‖ ≤ ‖Z.1 - W.1‖ :=
                ContinuousMap.norm_coe_le_norm (Z.1 - W.1) ⟨s, hs_mem⟩
              rw [rodExtend_apply _ hs_mem, rodExtend_apply _ hs_mem]
              exact hl.trans (mul_le_mul_of_nonneg_left hZW (by norm_num))
          rwa [ceM0_rpow_half] at h1
      exact fin3_pi_norm_le hnn (hcoord 0) (hcoord 1) (hcoord 2)
    calc ‖Fval Z t - Fval W t‖
        = ‖rodQuadSol (rodWMap Z.1 t) - rodQuadSol (rodWMap W.1 t)‖ := rfl
      _ ≤ 2000 * ‖rodWMap Z.1 t - rodWMap W.1 t‖ := hq
      _ ≤ 2000 * ((1 / (2 : ℝ) ^ 30) * (17 * ‖Z.1 - W.1‖)) := by gcongr
      _ ≤ (1 / 2) * ‖Z.1 - W.1‖ := by have := norm_nonneg (Z.1 - W.1); linarith
  have hF_contr : ContractingWith (Real.toNNReal (1 / 2)) F :=
    ⟨Real.toNNReal_lt_one.mpr (by norm_num), hF_lip⟩
  let Zstar : rodBox := hF_contr.fixedPoint F
  refine ⟨Zstar.1, Zstar.2, fun t ↦ ?_⟩
  have hpt : Zstar.1 t = rodQuadSol (rodWMap Zstar.1 t) :=
    (congrArg (fun Y : rodBox ↦ Y.1 t) hF_contr.fixedPoint_isFixedPt).symm
  ext i
  have heq := (rodQuadSol_eq_fixed (h24 _ (rodWMap_mem_ball Zstar.1 Zstar.2 t))).2 i
  rw [← hpt] at heq; dsimp only [rodWMap] at heq; linarith

/-! ### Part 3: Five-Dimensional Human Contraction and Main Counterexample -/

private noncomputable def humY2 : Fin 5 → ℝ :=
  ![1, 1 / 1000, 1 / 22000, 1 / 22000, 1 / 132000]

private noncomputable def humX0 : Fin 5 → ℝ :=
  ![396439 / 396000, 0, 0, 0, 0]

private noncomputable def humDrift (irVal : ℝ) (h : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let nh := h 0 + h 1 + h 2 + h 3 + h 4
  let inc := ((26369 / 52800) * irVal + (1 / 8) * h 2) * h 0 / nh
  fun
  | 0 => (396439 / 1584000) - inc - (1 / 4) * h 0 + (1 / 8) * h 3
  | 1 => inc - (1 / 2) * h 1
  | 2 => (1 / 8) * h 1 - (3 / 4) * h 2
  | 3 => (1 / 8) * h 1 - (3 / 4) * h 3
  | 4 => (1 / 4) * h 2 + (1 / 8) * h 3 - (1 / 4) * h 4

private lemma humY2_eq_add_half_drift :
    ∀ i : Fin 5, humY2 i = humX0 i + (1 / 2) * humDrift (1 / 200) humY2 i := by
  refine fin5_forall ?_ ?_ ?_ ?_ ?_ <;>
    dsimp only [humY2, humX0, humDrift] <;> norm_num

private lemma combine_matches_controlledDrift (h : Fin 5 → ℝ) (z : Fin 3 → ℝ) :
    let x := mkCompartments (h 0) (h 1) (h 2) (h 3) (h 4) (z 0) (z 1) (z 2)
    (∀ i : Fin 5, controlledDrift diagonalCounterexampleRates (1 / 2) 0 x (Fin.castAdd 3 i) =
        humDrift (z 2) h i) ∧
    (controlledDrift diagonalCounterexampleRates (1 / 2) 0 x 5 = rodDrift z 0) ∧
    (controlledDrift diagonalCounterexampleRates (1 / 2) 0 x 6 = rodDrift z 1) ∧
    (controlledDrift diagonalCounterexampleRates (1 / 2) 0 x 7 = rodDrift z 2) := by
  rcases ceRates_rpow_half with
    ⟨hθh, hθr, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh, hδr⟩
  intro x
  have hNh : totalHuman x = h 0 + h 1 + h 2 + h 3 + h 4 := by
    dsimp only [x]; rw [totalHuman_mkCompartments]
  have hNr : totalRodent x = z 0 + z 1 + z 2 := by
    dsimp only [x]; rw [totalRodent_mkCompartments]
  refine ⟨fin5_forall ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_⟩
  · change controlledDrift diagonalCounterexampleRates (1 / 2) 0 x 0 = humDrift (z 2) h 0
    rw [← sh_apply, sh_controlledDrift, hθh, hβ1, hβ2, hμh, hφ, hNh]
    dsimp only [x, humDrift]; simp
  · change controlledDrift diagonalCounterexampleRates (1 / 2) 0 x 1 = humDrift (z 2) h 1
    rw [← eh_apply, eh_controlledDrift, hβ1, hβ2, hα1, hα2, hμh, hNh]
    dsimp only [x, humDrift]; simp; norm_num
  · change controlledDrift diagonalCounterexampleRates (1 / 2) 0 x 2 = humDrift (z 2) h 2
    rw [← ih_apply, ih_controlledDrift, hα1, hμh, hδh, hγ]
    dsimp only [x, humDrift]; simp; norm_num
  · change controlledDrift diagonalCounterexampleRates (1 / 2) 0 x 3 = humDrift (z 2) h 3
    rw [← qh_apply, qh_controlledDrift, hα2, hφ, hτ, hμh, hδh]
    dsimp only [x, humDrift]; simp; norm_num
  · change controlledDrift diagonalCounterexampleRates (1 / 2) 0 x 4 = humDrift (z 2) h 4
    rw [← rh_apply, rh_controlledDrift, hγ, hτ, hμh]
    dsimp only [x, humDrift]; simp
  · rw [← sr_apply, sr_controlledDrift, hθr, hβ3, hμr, hNr]; dsimp only [x, rodDrift]; simp
  · rw [← er_apply, er_controlledDrift, hβ3, hμr, hα3, hNr]
    dsimp only [x, rodDrift]; simp; norm_num
  · rw [← ir_apply, ir_controlledDrift, hα3, hμr, hδr]
    dsimp only [x, rodDrift]; simp; norm_num

private lemma humBall_bounds {h : Fin 5 → ℝ} (hh : ‖h - humY2‖ ≤ 1 / 320000)
    {irVal : ℝ} (hir0 : 0 ≤ irVal) (hir_le : irVal ≤ 1 / 100) :
    (1 / 2 ≤ h 0 ∧ h 0 ≤ 3 / 2) ∧ (0 < h 1 ∧ h 1 ≤ 1 / 100) ∧ (0 < h 2 ∧ h 2 ≤ 1 / 100) ∧
    (0 < h 3 ∧ h 3 ≤ 1 / 100) ∧ (0 < h 4 ∧ h 4 ≤ 1 / 100) ∧
    1 / 2 ≤ h 0 + h 1 + h 2 + h 3 + h 4 ∧
    ∀ i : Fin 5, |humDrift irVal h i| ≤ 1 := by
  have h0 := abs_le.mp (fin5_sub_abs_le hh 0)
  have h1 := abs_le.mp (fin5_sub_abs_le hh 1)
  have h2 := abs_le.mp (fin5_sub_abs_le hh 2)
  have h3 := abs_le.mp (fin5_sub_abs_le hh 3)
  have h4 := abs_le.mp (fin5_sub_abs_le hh 4)
  have e0 : humY2 0 = 1 := rfl; have e1 : humY2 1 = 1 / 1000 := rfl
  have e2 : humY2 2 = 1 / 22000 := rfl; have e3 : humY2 3 = 1 / 22000 := rfl
  have e4 : humY2 4 = 1 / 132000 := rfl
  rw [e0] at h0; rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
  have hq : h 0 / (h 0 + h 1 + h 2 + h 3 + h 4) ≤ 1 :=
    (div_le_one (by linarith)).mpr (by linarith)
  have hq0 : 0 ≤ h 0 / (h 0 + h 1 + h 2 + h 3 + h 4) := div_nonneg (by linarith) (by linarith)
  have hB_le : (26369 / 52800 : ℝ) * irVal + (1 / 8) * h 2 ≤ 1 / 100 := by linarith
  have hB_nn : 0 ≤ (26369 / 52800 : ℝ) * irVal + (1 / 8) * h 2 := by linarith
  have hinc_nn : 0 ≤ ((26369 / 52800 : ℝ) * irVal + (1 / 8) * h 2) * h 0 /
      (h 0 + h 1 + h 2 + h 3 + h 4) := div_nonneg (mul_nonneg hB_nn (by linarith)) (by linarith)
  have hinc_le : ((26369 / 52800 : ℝ) * irVal + (1 / 8) * h 2) * h 0 /
      (h 0 + h 1 + h 2 + h 3 + h 4) ≤ 1 / 100 := by
    rw [mul_div_assoc]; exact (mul_le_mul hB_le hq hq0 (by norm_num)).trans_eq (mul_one _)
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith,
    fin5_forall ?_ ?_ ?_ ?_ ?_⟩ <;>
    dsimp only [humDrift] <;> rw [abs_le] <;> constructor <;> linarith

private lemma humDrift_lip {h h' : Fin 5 → ℝ}
    (hh : ‖h - humY2‖ ≤ 1 / 320000) (hh' : ‖h' - humY2‖ ≤ 1 / 320000)
    {irVal : ℝ} (hir0 : 0 ≤ irVal) (hir_le : irVal ≤ 1 / 100) :
    ∀ i : Fin 5, |humDrift irVal h i - humDrift irVal h' i| ≤ (15 / 16) * ‖h - h'‖ := by
  obtain ⟨⟨hs0, _⟩, ⟨hs1, _⟩, ⟨hs2, hs2'⟩, ⟨hs3, _⟩, ⟨hs4, _⟩, hnh, _⟩ :=
    humBall_bounds hh hir0 hir_le
  obtain ⟨⟨hs0_2, _⟩, ⟨hs1_2, _⟩, ⟨hs2_2, hs2'_2⟩, ⟨hs3_2, _⟩, ⟨hs4_2, _⟩, hnh', _⟩ :=
    humBall_bounds hh' hir0 hir_le
  let d := ‖h - h'‖
  have hd0 := abs_le.mp (fin5_sub_abs_le (le_refl d) 0)
  have hd1 := abs_le.mp (fin5_sub_abs_le (le_refl d) 1)
  have hd2 := abs_le.mp (fin5_sub_abs_le (le_refl d) 2)
  have hd3 := abs_le.mp (fin5_sub_abs_le (le_refl d) 3)
  have hd4 := abs_le.mp (fin5_sub_abs_le (le_refl d) 4)
  have hinc0 := abs_incidence_sub_le'
    (Bx := (26369 / 52800 : ℝ) * irVal + (1 / 8) * h 2)
    (By := (26369 / 52800 : ℝ) * irVal + (1 / 8) * h' 2) (Bmax := 1 / 100)
    (sx := h 0) (sy := h' 0) (Ax := h 1 + h 2 + h 3 + h 4) (Ay := h' 1 + h' 2 + h' 3 + h' 4)
    (Nmin := 1 / 2)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by linarith) (by linarith)
  have hBdiff : |(26369 / 52800 : ℝ) * irVal + (1 / 8) * h 2 -
      ((26369 / 52800 : ℝ) * irVal + (1 / 8) * h' 2)| ≤ (1 / 8) * d := by
    rw [show (26369 / 52800 : ℝ) * irVal + (1 / 8) * h 2 -
        ((26369 / 52800 : ℝ) * irVal + (1 / 8) * h' 2) = (1 / 8) * (h 2 - h' 2) by ring,
      abs_mul, abs_of_pos (by norm_num)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr hd2) (by norm_num)
  have hAdiff : |h 1 + h 2 + h 3 + h 4 - (h' 1 + h' 2 + h' 3 + h' 4)| ≤ 4 * d := by
    rw [show h 1 + h 2 + h 3 + h 4 - (h' 1 + h' 2 + h' 3 + h' 4) =
      (h 1 - h' 1) + (h 2 - h' 2) + (h 3 - h' 3) + (h 4 - h' 4) by ring, abs_le]
    constructor <;> linarith
  have h0' : |h 0 - h' 0| ≤ d := abs_le.mpr hd0
  have hinc : |((26369 / 52800 : ℝ) * irVal + (1 / 8) * h 2) * h 0 /
        (h 0 + h 1 + h 2 + h 3 + h 4) -
      ((26369 / 52800) * irVal + (1 / 8) * h' 2) * h' 0 / (h' 0 + h' 1 + h' 2 + h' 3 + h' 4)| ≤
      (1 / 4) * d := by
    have hrew : ((26369 / 52800 : ℝ) * irVal + (1 / 8) * h 2) * h 0 /
          (h 0 + h 1 + h 2 + h 3 + h 4) -
        ((26369 / 52800) * irVal + (1 / 8) * h' 2) * h' 0 /
          (h' 0 + h' 1 + h' 2 + h' 3 + h' 4) =
        ((26369 / 52800 * irVal + 1 / 8 * h 2) * h 0 / (h 0 + (h 1 + h 2 + h 3 + h 4)) -
          (26369 / 52800 * irVal + 1 / 8 * h' 2) * h' 0 /
            (h' 0 + (h' 1 + h' 2 + h' 3 + h' 4))) := by ring
    rw [hrew]; linarith
  have hinc' := abs_le.mp hinc
  refine fin5_forall ?_ ?_ ?_ ?_ ?_ <;> dsimp only [humDrift] <;> rw [abs_le] <;>
    constructor <;> linarith

private noncomputable def humExtend (H : C(Icc (0 : ℝ) ceM0, Fin 5 → ℝ)) (t : ℝ) : Fin 5 → ℝ :=
  if ht : t ∈ Icc (0 : ℝ) ceM0 then H ⟨t, ht⟩ else humY2

private lemma humExtend_apply (H : C(Icc (0 : ℝ) ceM0, Fin 5 → ℝ)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) ceM0) : humExtend H t = H ⟨t, ht⟩ := by
  dsimp only [humExtend]; split_ifs; rfl

private noncomputable def humBall : Set C(Icc (0 : ℝ) ceM0, Fin 5 → ℝ) :=
  Metric.closedBall (ContinuousMap.const (Icc (0 : ℝ) ceM0) humY2) (1 / 320000)

private lemma humBall_pt {H : C(Icc (0 : ℝ) ceM0, Fin 5 → ℝ)} (hH : H ∈ humBall)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) ceM0) : ‖H ⟨s, hs⟩ - humY2‖ ≤ 1 / 320000 := by
  have hdist : dist H (ContinuousMap.const (Icc (0 : ℝ) ceM0) humY2) ≤ 1 / 320000 := hH
  rw [dist_eq_norm] at hdist
  exact (ContinuousMap.norm_coe_le_norm (H - ContinuousMap.const _ humY2) ⟨s, hs⟩).trans hdist

private lemma humDrift_comp_continuousOn {Zstar : C(Icc (0 : ℝ) ceM0, Fin 3 → ℝ)}
    (hZ_box : Zstar ∈ rodBox) {H : C(Icc (0 : ℝ) ceM0, Fin 5 → ℝ)} (hH : H ∈ humBall) :
    ContinuousOn (fun s ↦ humDrift (rodExtend Zstar s 2) (humExtend H s)) (Icc 0 ceM0) := by
  have hh : ContinuousOn (humExtend H) (Icc 0 ceM0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Icc (0 : ℝ) ceM0).domRestrict (humExtend H) = H := by
      ext ⟨t, ht⟩ i; dsimp only [Set.domRestrict_apply]; rw [humExtend_apply _ ht]
    rw [heq]; exact H.continuous
  have hc0 := (continuous_apply 0).comp_continuousOn hh
  have hc1 := (continuous_apply 1).comp_continuousOn hh
  have hc2 := (continuous_apply 2).comp_continuousOn hh
  have hc3 := (continuous_apply 3).comp_continuousOn hh
  have hc4 := (continuous_apply 4).comp_continuousOn hh
  have hir_c := (continuous_apply 2).comp_continuousOn (rodExtend_continuousOn Zstar)
  have hnh_ne : ∀ s ∈ Icc (0 : ℝ) ceM0,
      humExtend H s 0 + humExtend H s 1 + humExtend H s 2 +
        humExtend H s 3 + humExtend H s 4 ≠ 0 := fun s hs ↦ by
    have hZs := rodBox_bounds (hZ_box ⟨s, hs⟩)
    have hb := humBall_bounds (humBall_pt hH hs) (by linarith [hZs.2.2.1.1]) hZs.2.2.1.2
    rw [humExtend_apply _ hs]; linarith [hb.2.2.2.2.2.1]
  have hinc_c : ContinuousOn (fun s ↦
      ((26369 / 52800 : ℝ) * rodExtend Zstar s 2 + (1 / 8) * humExtend H s 2) *
        humExtend H s 0 / (humExtend H s 0 + humExtend H s 1 + humExtend H s 2 +
          humExtend H s 3 + humExtend H s 4)) (Icc 0 ceM0) :=
    (((continuousOn_const.mul hir_c).add (continuousOn_const.mul hc2)).mul hc0).div
      ((((hc0.add hc1).add hc2).add hc3).add hc4) hnh_ne
  rw [continuousOn_pi]; intro i; fin_cases i
  · exact ((continuousOn_const.sub hinc_c).sub (continuousOn_const.mul hc0)).add
      (continuousOn_const.mul hc3)
  · exact hinc_c.sub (continuousOn_const.mul hc1)
  · exact (continuousOn_const.mul hc1).sub (continuousOn_const.mul hc2)
  · exact (continuousOn_const.mul hc1).sub (continuousOn_const.mul hc3)
  · exact ((continuousOn_const.mul hc2).add (continuousOn_const.mul hc3)).sub
      (continuousOn_const.mul hc4)

private noncomputable def humGVal (Zstar : C(Icc (0 : ℝ) ceM0, Fin 3 → ℝ))
    (hZ_box : Zstar ∈ rodBox) (H : humBall) : C(Icc (0 : ℝ) ceM0, Fin 5 → ℝ) :=
  ⟨fun t i ↦ humX0 i + (1 / 2) * humDrift (Zstar t 2) (H.1 t) i +
      (1 / 2) * MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
        (fun s ↦ humDrift (rodExtend Zstar s 2) (humExtend H.1 s) i) t.1, by
    refine continuous_pi fun i ↦ ?_
    have hgi := (continuous_apply i).comp_continuousOn (humDrift_comp_continuousOn hZ_box H.2)
    have hcomp_t : Continuous (fun t : Icc (0 : ℝ) ceM0 ↦ humDrift (Zstar t 2) (H.1 t) i) := by
      have heq : (fun t : Icc (0 : ℝ) ceM0 ↦ humDrift (Zstar t 2) (H.1 t) i) =
          fun t : Icc (0 : ℝ) ceM0 ↦ humDrift (rodExtend Zstar t.1 2) (humExtend H.1 t.1) i := by
        ext t; rw [rodExtend_apply _ t.2, humExtend_apply _ t.2]
      rw [heq]; exact continuousOn_iff_continuous_domRestrict.mp hgi
    have hrl := continuousOn_iff_continuous_domRestrict.mp
      (MeasureTheory.continuousOn_riemannLiouvilleIntegral (α := 1 / 2) (by norm_num)
        ceM0_pos.le hgi)
    exact (continuous_const.add (continuous_const.mul hcomp_t)).add (continuous_const.mul hrl)⟩

private lemma humGVal_lip (Zstar : C(Icc (0 : ℝ) ceM0, Fin 3 → ℝ)) (hZ_box : Zstar ∈ rodBox)
    (H W : humBall) :
    ‖humGVal Zstar hZ_box H - humGVal Zstar hZ_box W‖ ≤ (1 / 2) * ‖H.1 - W.1‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg _))]
  intro ⟨t, ht⟩
  have hcoord : ∀ i : Fin 5,
      |(humGVal Zstar hZ_box H ⟨t, ht⟩ - humGVal Zstar hZ_box W ⟨t, ht⟩) i| ≤
        (1 / 2) * ‖H.1 - W.1‖ := fun i ↦ by
    have hZ_t := rodBox_bounds (hZ_box ⟨t, ht⟩)
    have hpt1 := humDrift_lip (humBall_pt H.2 ht) (humBall_pt W.2 ht)
      (by linarith [hZ_t.2.2.1.1]) hZ_t.2.2.1.2 i
    have hHW_t : ‖H.1 ⟨t, ht⟩ - W.1 ⟨t, ht⟩‖ ≤ ‖H.1 - W.1‖ :=
      ContinuousMap.norm_coe_le_norm (H.1 - W.1) ⟨t, ht⟩
    have hterm1 : |(1 / 2 : ℝ) * (humDrift (Zstar ⟨t, ht⟩ 2) (H.1 ⟨t, ht⟩) i -
        humDrift (Zstar ⟨t, ht⟩ 2) (W.1 ⟨t, ht⟩) i)| ≤ (1 / 2) * ((15 / 16) * ‖H.1 - W.1‖) := by
      rw [abs_mul, abs_of_pos (by norm_num)]
      exact mul_le_mul_of_nonneg_left
        (hpt1.trans (mul_le_mul_of_nonneg_left hHW_t (by norm_num))) (by norm_num)
    have hgi : ContinuousOn
        (fun s ↦ humDrift (rodExtend Zstar s 2) (humExtend H.1 s) i) (Icc 0 t) :=
      ((continuous_apply i).comp_continuousOn
        (humDrift_comp_continuousOn hZ_box H.2)).mono (Icc_subset_Icc_right ht.2)
    have hhi : ContinuousOn
        (fun s ↦ humDrift (rodExtend Zstar s 2) (humExtend W.1 s) i) (Icc 0 t) :=
      ((continuous_apply i).comp_continuousOn
        (humDrift_comp_continuousOn hZ_box W.2)).mono (Icc_subset_Icc_right ht.2)
    have hrl_sub := MeasureTheory.riemannLiouvilleIntegral_sub
      (hgi.riemannLiouvilleIntegrable (α := 1 / 2) (by norm_num))
      (hhi.riemannLiouvilleIntegrable (α := 1 / 2) (by norm_num))
    have hterm2 := half_rl_norm_le (M := (15 / 16) * ‖H.1 - W.1‖)
      (fun s ↦ humDrift (rodExtend Zstar s 2) (humExtend H.1 s) i -
        humDrift (rodExtend Zstar s 2) (humExtend W.1 s) i)
      ht.1 ht.2 (mul_nonneg (by norm_num) (norm_nonneg _)) fun s hs ↦ by
        have hs_mem : s ∈ Icc (0 : ℝ) ceM0 := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hZs := rodBox_bounds (hZ_box ⟨s, hs_mem⟩)
        have hl := humDrift_lip (humBall_pt H.2 hs_mem) (humBall_pt W.2 hs_mem)
          (by linarith [hZs.2.2.1.1]) hZs.2.2.1.2 i
        have hHW_s : ‖H.1 ⟨s, hs_mem⟩ - W.1 ⟨s, hs_mem⟩‖ ≤ ‖H.1 - W.1‖ :=
          ContinuousMap.norm_coe_le_norm (H.1 - W.1) ⟨s, hs_mem⟩
        rw [rodExtend_apply _ hs_mem, humExtend_apply _ hs_mem, humExtend_apply _ hs_mem]
        exact hl.trans (mul_le_mul_of_nonneg_left hHW_s (by norm_num))
    rw [ceM0_rpow_half] at hterm2
    have hdiff : (humGVal Zstar hZ_box H ⟨t, ht⟩ - humGVal Zstar hZ_box W ⟨t, ht⟩) i =
        (1 / 2) * (humDrift (Zstar ⟨t, ht⟩ 2) (H.1 ⟨t, ht⟩) i -
          humDrift (Zstar ⟨t, ht⟩ 2) (W.1 ⟨t, ht⟩) i) +
        (1 / 2) * MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
          (fun s ↦ humDrift (rodExtend Zstar s 2) (humExtend H.1 s) i -
            humDrift (rodExtend Zstar s 2) (humExtend W.1 s) i) t := by
      have hs1 : (humGVal Zstar hZ_box H ⟨t, ht⟩ - humGVal Zstar hZ_box W ⟨t, ht⟩) i =
          (1 / 2) * (humDrift (Zstar ⟨t, ht⟩ 2) (H.1 ⟨t, ht⟩) i -
            humDrift (Zstar ⟨t, ht⟩ 2) (W.1 ⟨t, ht⟩) i) +
          (1 / 2) * (MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
              (fun s ↦ humDrift (rodExtend Zstar s 2) (humExtend H.1 s) i) t -
            MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
              (fun s ↦ humDrift (rodExtend Zstar s 2) (humExtend W.1 s) i) t) := by
        have hH_val : humGVal Zstar hZ_box H ⟨t, ht⟩ i =
            humX0 i + (1 / 2) * humDrift (Zstar ⟨t, ht⟩ 2) (H.1 ⟨t, ht⟩) i +
              (1 / 2) * MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
                (fun s ↦ humDrift (rodExtend Zstar s 2) (humExtend H.1 s) i) t := rfl
        have hW_val : humGVal Zstar hZ_box W ⟨t, ht⟩ i =
            humX0 i + (1 / 2) * humDrift (Zstar ⟨t, ht⟩ 2) (W.1 ⟨t, ht⟩) i +
              (1 / 2) * MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
                (fun s ↦ humDrift (rodExtend Zstar s 2) (humExtend W.1 s) i) t := rfl
        change humGVal Zstar hZ_box H ⟨t, ht⟩ i - humGVal Zstar hZ_box W ⟨t, ht⟩ i = _
        rw [hH_val, hW_val]; ring
      rw [hs1, ← hrl_sub]; rfl
    rw [hdiff]
    have hnn := norm_nonneg (H.1 - W.1)
    linarith [abs_add_le
      ((1 / 2 : ℝ) * (humDrift (Zstar ⟨t, ht⟩ 2) (H.1 ⟨t, ht⟩) i -
        humDrift (Zstar ⟨t, ht⟩ 2) (W.1 ⟨t, ht⟩) i))
      ((1 / 2) * MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
        (fun s ↦ humDrift (rodExtend Zstar s 2) (humExtend H.1 s) i -
          humDrift (rodExtend Zstar s 2) (humExtend W.1 s) i) t)]
  exact fin5_pi_norm_le (mul_nonneg (by norm_num) (norm_nonneg _))
    (hcoord 0) (hcoord 1) (hcoord 2) (hcoord 3) (hcoord 4)

private lemma humGVal_h0_bound (Zstar : C(Icc (0 : ℝ) ceM0, Fin 3 → ℝ)) (hZ_box : Zstar ∈ rodBox)
    (hH0 : ContinuousMap.const (Icc (0 : ℝ) ceM0) humY2 ∈ humBall) :
    ‖humGVal Zstar hZ_box ⟨ContinuousMap.const (Icc (0 : ℝ) ceM0) humY2, hH0⟩ -
      ContinuousMap.const (Icc (0 : ℝ) ceM0) humY2‖ ≤ (1 / 1000000 : ℝ) := by
  let H₀ : humBall := ⟨ContinuousMap.const (Icc (0 : ℝ) ceM0) humY2, hH0⟩
  rw [ContinuousMap.norm_le _ (by norm_num)]
  intro ⟨t, ht⟩
  have hcoord : ∀ i : Fin 5, |(humGVal Zstar hZ_box H₀ ⟨t, ht⟩ - H₀.1 ⟨t, ht⟩) i| ≤
      (1 / 1000000 : ℝ) := fun i ↦ by
    have hir_diff : |Zstar ⟨t, ht⟩ 2 - 1 / 200| ≤ 1 / 500000 := hZ_box ⟨t, ht⟩ 2
    have hrl_b := half_rl_norm_le
      (fun s ↦ humDrift (rodExtend Zstar s 2) (humExtend H₀.1 s) i)
      ht.1 ht.2 zero_le_one fun s hs ↦ by
        have hs_mem : s ∈ Icc (0 : ℝ) ceM0 := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hZs := rodBox_bounds (hZ_box ⟨s, hs_mem⟩)
        have hb := (humBall_bounds (by simp : ‖humY2 - humY2‖ ≤ 1 / 320000)
          (by linarith [hZs.2.2.1.1]) hZs.2.2.1.2).2.2.2.2.2.2 i
        rw [rodExtend_apply _ hs_mem, humExtend_apply _ hs_mem]; exact hb
    rw [mul_one, ceM0_rpow_half] at hrl_b
    have hdrift_diff : |humDrift (Zstar ⟨t, ht⟩ 2) humY2 i - humDrift (1 / 200) humY2 i| ≤
        (1 / 2) * (1 / 500000) := by
      have hnh_y : humY2 0 + humY2 1 + humY2 2 + humY2 3 + humY2 4 = 132145 / 132000 := by
        dsimp only [humY2]; norm_num
      have hy0 : humY2 0 = 1 := rfl
      have hhd := abs_le.mp hir_diff
      fin_cases i
      · dsimp only [humDrift]; rw [hnh_y, hy0]
        rw [show 396439 / 1584000 - ((26369 / 52800) * Zstar ⟨t, ht⟩ 2 + 1 / 8 * humY2 2) * 1 /
              (132145 / 132000) - 1 / 4 * 1 + 1 / 8 * humY2 3 -
            (396439 / 1584000 - ((26369 / 52800) * (1 / 200) + 1 / 8 * humY2 2) * 1 /
              (132145 / 132000) - 1 / 4 * 1 + 1 / 8 * humY2 3) =
            -((26369 / 52800) / (132145 / 132000)) * (Zstar ⟨t, ht⟩ 2 - 1 / 200) by ring,
          abs_mul, abs_neg, abs_of_pos (by norm_num)]
        nlinarith [hhd.1, hhd.2]
      · dsimp only [humDrift]; rw [hnh_y, hy0]
        rw [show ((26369 / 52800) * Zstar ⟨t, ht⟩ 2 + 1 / 8 * humY2 2) * 1 /
              (132145 / 132000) - 1 / 2 * humY2 1 -
            (((26369 / 52800) * (1 / 200) + 1 / 8 * humY2 2) * 1 / (132145 / 132000) -
              1 / 2 * humY2 1) =
            ((26369 / 52800) / (132145 / 132000)) * (Zstar ⟨t, ht⟩ 2 - 1 / 200) by ring,
          abs_mul, abs_of_pos (by norm_num)]
        nlinarith [hhd.1, hhd.2]
      · dsimp only [humDrift]; simp
      · dsimp only [humDrift]; simp
      · dsimp only [humDrift]; simp
    have heq_y2 := humY2_eq_add_half_drift i
    have hdiff_i : (humGVal Zstar hZ_box H₀ ⟨t, ht⟩ - H₀.1 ⟨t, ht⟩) i =
        (1 / 2) * (humDrift (Zstar ⟨t, ht⟩ 2) humY2 i - humDrift (1 / 200) humY2 i) +
        (1 / 2) * MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
          (fun s ↦ humDrift (rodExtend Zstar s 2) (humExtend H₀.1 s) i) t := by
      change humGVal Zstar hZ_box H₀ ⟨t, ht⟩ i - H₀.1 ⟨t, ht⟩ i = _
      have h0_eq : H₀.1 ⟨t, ht⟩ i = humY2 i := rfl
      have hG0 : humGVal Zstar hZ_box H₀ ⟨t, ht⟩ i =
          humX0 i + (1 / 2) * humDrift (Zstar ⟨t, ht⟩ 2) humY2 i +
            (1 / 2) * MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
              (fun s ↦ humDrift (rodExtend Zstar s 2) (humExtend H₀.1 s) i) t := rfl
      rw [hG0, h0_eq]; linarith
    have hm : |(1 / 2 : ℝ) * (humDrift (Zstar ⟨t, ht⟩ 2) humY2 i -
        humDrift (1 / 200) humY2 i)| ≤ (1 / 4) * (1 / 500000) := by
      rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    rw [hdiff_i]
    linarith [abs_add_le
      ((1 / 2 : ℝ) * (humDrift (Zstar ⟨t, ht⟩ 2) humY2 i - humDrift (1 / 200) humY2 i))
      ((1 / 2) * MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
        (fun s ↦ humDrift (rodExtend Zstar s 2) (humExtend H₀.1 s) i) t)]
  exact fin5_pi_norm_le (by norm_num) (hcoord 0) (hcoord 1) (hcoord 2) (hcoord 3) (hcoord 4)

private lemma exists_human_volterra_solution (Zstar : C(Icc (0 : ℝ) ceM0, Fin 3 → ℝ))
    (hZ_box : Zstar ∈ rodBox) :
    ∃ Hstar : C(Icc (0 : ℝ) ceM0, Fin 5 → ℝ),
      (∀ t : Icc (0 : ℝ) ceM0, ‖Hstar t - humY2‖ ≤ 1 / 320000) ∧
      (∀ t : Icc (0 : ℝ) ceM0, ∀ i : Fin 5,
        Hstar t i = humX0 i + (1 / 2) * humDrift (Zstar t 2) (Hstar t) i +
          (1 / 2) * MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
            (fun s ↦ humDrift (rodExtend Zstar s 2) (humExtend Hstar s) i) t.1) := by
  have hH0_mem : ContinuousMap.const (Icc (0 : ℝ) ceM0) humY2 ∈ humBall := by
    change ContinuousMap.const (Icc (0 : ℝ) ceM0) humY2 ∈ Metric.closedBall _ _
    exact Metric.mem_closedBall_self (by norm_num)
  let _ : Nonempty humBall := ⟨⟨_, hH0_mem⟩⟩
  have _ : CompleteSpace humBall :=
    (Metric.isClosed_closedBall (x := ContinuousMap.const (Icc (0 : ℝ) ceM0) humY2)
      (ε := (1 / 320000 : ℝ))).completeSpace_coe
  have h0_bound := humGVal_h0_bound Zstar hZ_box hH0_mem
  have hG_mem : ∀ H : humBall, humGVal Zstar hZ_box H ∈ humBall := fun H ↦ by
    let H₀ : humBall := ⟨ContinuousMap.const (Icc (0 : ℝ) ceM0) humY2, hH0_mem⟩
    have hlip0 := humGVal_lip Zstar hZ_box H H₀
    have htri := norm_sub_le_norm_sub_add_norm_sub (humGVal Zstar hZ_box H)
      (humGVal Zstar hZ_box H₀) H₀.1
    have hH_dist : ‖H.1 - H₀.1‖ ≤ 1 / 320000 := by
      have hd : dist H.1 H₀.1 ≤ 1 / 320000 := H.2
      rwa [dist_eq_norm] at hd
    change dist (humGVal Zstar hZ_box H) H₀.1 ≤ 1 / 320000
    rw [dist_eq_norm]; linarith
  let G : humBall → humBall := fun H ↦ ⟨humGVal Zstar hZ_box H, hG_mem H⟩
  have hG_contr : ContractingWith (Real.toNNReal (1 / 2)) G :=
    ⟨Real.toNNReal_lt_one.mpr (by norm_num), LipschitzWith.of_dist_le' fun H W ↦ by
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      exact humGVal_lip Zstar hZ_box H W⟩
  let Hstar : humBall := hG_contr.fixedPoint G
  refine ⟨Hstar.1, fun t ↦ humBall_pt Hstar.2 t.2, fun t i ↦ ?_⟩
  exact (congrArg (fun Y : humBall ↦ Y.1 t i) hG_contr.fixedPoint_isFixedPt).symm

private noncomputable def combineTrajectory (H : C(Icc (0 : ℝ) ceM0, Fin 5 → ℝ))
    (Z : C(Icc (0 : ℝ) ceM0, Fin 3 → ℝ)) (t : ℝ) : EuclideanSpace ℝ (Fin 8) :=
  let hv := humExtend H t
  let zv := rodExtend Z t
  mkCompartments (hv 0) (hv 1) (hv 2) (hv 3) (hv 4) (zv 0) (zv 1) (zv 2)

private lemma ce_diag_lipschitz_lt_one :
    let m : Fin 8 → ℝ := ![3 / 2, 1 / 100, 1 / 100, 1 / 100, 1 / 100, 3 / 2, 1 / 10, 1 / 100]
    ∀ i : Fin 8,
      ((1 - (1 / 2 : ℝ)) / 1 + ceM0 ^ (1 / 2 : ℝ) / (1 * Real.Gamma (1 / 2))) *
        partialLipschitzConst diagonalCounterexampleRates (1 / 2) m (1 / 2) (1 / 2) 0 i < 1 := by
  intro m
  rcases ceRates_rpow_half with
    ⟨_, _, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh, hδr⟩
  have hK : (1 - (1 / 2 : ℝ)) / 1 + ceM0 ^ (1 / 2 : ℝ) / (1 * Real.Gamma (1 / 2)) ≤
      1 / 2 + 1 / (2 : ℝ) ^ 30 := by
    have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hd : ceM0 ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2) ≤ ceM0 ^ (1 / 2 : ℝ) :=
      div_le_self (Real.rpow_nonneg ceM0_pos.le (1 / 2 : ℝ)) one_le_gamma_half
    rw [ceM0_rpow_half] at hd ⊢; rw [one_mul]; linarith
  have hi_le : ∀ i : Fin 8,
      partialLipschitzConst diagonalCounterexampleRates (1 / 2) m (1 / 2) (1 / 2) 0 i ≤ 1 := by
    have hm2 : m 2 = 1 / 100 := rfl
    have hm7 : m 7 = 1 / 100 := rfl
    have hu0 : (0 : Fin 3 → ℝ) 0 = 0 := rfl
    have hu1 : (0 : Fin 3 → ℝ) 1 = 0 := rfl
    have hu2 : (0 : Fin 3 → ℝ) 2 = 0 := rfl
    refine fin8_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [partialLipschitzConst_zero, hm2, hm7, hβ1, hβ2, hμh, hu0]; norm_num
    · rw [partialLipschitzConst_one, k1_apply, hα1, hα2, hμh]; norm_num
    · rw [partialLipschitzConst_two, hμh, hδh, hγ, hu1, hu2]; norm_num
    · rw [partialLipschitzConst_three, k3_apply, hφ, hτ, hμh, hδh]; norm_num
    · rw [partialLipschitzConst_four, hμh]; norm_num
    · rw [partialLipschitzConst_five, hm7, hβ3, hμr]; norm_num
    · rw [partialLipschitzConst_six, k4_apply, hμr, hα3]; norm_num
    · rw [partialLipschitzConst_seven, k5_apply, hμr, hδr]; norm_num
  have hm_nn : ∀ j : Fin 8, 0 ≤ m j :=
    fin8_forall (by change (0 : ℝ) ≤ 3 / 2; norm_num) (by change (0 : ℝ) ≤ 1 / 100; norm_num)
      (by change (0 : ℝ) ≤ 1 / 100; norm_num) (by change (0 : ℝ) ≤ 1 / 100; norm_num)
      (by change (0 : ℝ) ≤ 1 / 100; norm_num) (by change (0 : ℝ) ≤ 3 / 2; norm_num)
      (by change (0 : ℝ) ≤ 1 / 10; norm_num) (by change (0 : ℝ) ≤ 1 / 100; norm_num)
  intro i
  have hi_nn : 0 ≤ partialLipschitzConst diagonalCounterexampleRates
      (1 / 2) m (1 / 2) (1 / 2) 0 i :=
    partialLipschitzConst_nonneg diagonalCounterexampleRates_isPositive.isNonneg
      hm_nn (by norm_num) (by norm_num) (fun _ ↦ le_rfl) i
  calc ((1 - (1 / 2 : ℝ)) / 1 + ceM0 ^ (1 / 2 : ℝ) / (1 * Real.Gamma (1 / 2))) *
        partialLipschitzConst diagonalCounterexampleRates (1 / 2) m (1 / 2) (1 / 2) 0 i
      ≤ (1 / 2 + 1 / (2 : ℝ) ^ 30) * 1 := mul_le_mul hK (hi_le i) hi_nn (by norm_num)
    _ < 1 := by norm_num

private lemma ceX0_drift_and_cyl :
    let m : Fin 8 → ℝ := ![3 / 2, 1 / 100, 1 / 100, 1 / 100, 1 / 100, 3 / 2, 1 / 10, 1 / 100]
    controlledDrift diagonalCounterexampleRates (1 / 2) 0 ceX0 = 0 ∧
      ceX0 ∈ CylinderSet m (1 / 2) (1 / 2) := by
  rcases ceRates_rpow_half with
    ⟨hθh, hθr, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh, hδr⟩
  have hNh : totalHuman ceX0 = 396439 / 396000 := by
    dsimp only [ceX0]; rw [totalHuman_mkCompartments]; norm_num
  have hNr : totalRodent ceX0 = 1801 / 1800 := by
    dsimp only [ceX0]; rw [totalRodent_mkCompartments]; norm_num
  refine ⟨?_, ?_⟩
  · apply compartments_ext
    · rw [sh_zero, sh_controlledDrift, hθh, hμh, hNh]; dsimp only [ceX0]; norm_num
    · rw [eh_zero, eh_controlledDrift, hβ1, hβ2, hα1, hα2, hμh, hNh]; dsimp only [ceX0]; norm_num
    · rw [ih_zero, ih_controlledDrift, hα1, hμh, hδh, hγ]; dsimp only [ceX0]; norm_num
    · rw [qh_zero, qh_controlledDrift, hα2, hφ, hτ, hμh, hδh]; dsimp only [ceX0]; norm_num
    · rw [rh_zero, rh_controlledDrift, hγ, hτ, hμh]; dsimp only [ceX0]; norm_num
    · rw [sr_zero, sr_controlledDrift, hθr, hβ3, hμr, hNr]; dsimp only [ceX0]; norm_num
    · rw [er_zero, er_controlledDrift, hβ3, hμr, hα3, hNr]; dsimp only [ceX0]; norm_num
    · rw [ir_zero, ir_controlledDrift, hα3, hμr, hδr]; dsimp only [ceX0]; norm_num
  · rw [mem_cylinderSet_iff, mem_nonnegRegion_iff_forall]
    refine ⟨fin8_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_, fin8_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · rw [← sh_apply]; dsimp only [ceX0]; rw [sh_mkCompartments]; norm_num
    · rw [← eh_apply]; dsimp only [ceX0]; rw [eh_mkCompartments]
    · rw [← ih_apply]; dsimp only [ceX0]; rw [ih_mkCompartments]
    · rw [← qh_apply]; dsimp only [ceX0]; rw [qh_mkCompartments]
    · rw [← rh_apply]; dsimp only [ceX0]; rw [rh_mkCompartments]
    · rw [← sr_apply]; dsimp only [ceX0]; rw [sr_mkCompartments]; norm_num
    · rw [← er_apply]; dsimp only [ceX0]; rw [er_mkCompartments]
    · rw [← ir_apply]; dsimp only [ceX0]; rw [ir_mkCompartments]
    · rw [hNh]; norm_num
    · rw [hNr]; norm_num
    · rw [← sh_apply]; dsimp only [ceX0]; rw [sh_mkCompartments]; change _ ≤ (3 / 2 : ℝ); norm_num
    · rw [← eh_apply]; dsimp only [ceX0]; rw [eh_mkCompartments]; change _ ≤ (1 / 100 : ℝ); norm_num
    · rw [← ih_apply]; dsimp only [ceX0]; rw [ih_mkCompartments]; change _ ≤ (1 / 100 : ℝ); norm_num
    · rw [← qh_apply]; dsimp only [ceX0]; rw [qh_mkCompartments]; change _ ≤ (1 / 100 : ℝ); norm_num
    · rw [← rh_apply]; dsimp only [ceX0]; rw [rh_mkCompartments]; change _ ≤ (1 / 100 : ℝ); norm_num
    · rw [← sr_apply]; dsimp only [ceX0]; rw [sr_mkCompartments]; change _ ≤ (3 / 2 : ℝ); norm_num
    · rw [← er_apply]; dsimp only [ceX0]; rw [er_mkCompartments]; change _ ≤ (1 / 10 : ℝ); norm_num
    · rw [← ir_apply]; dsimp only [ceX0]; rw [ir_mkCompartments]; change _ ≤ (1 / 100 : ℝ); norm_num

private lemma ceX0_castAdd_eq (j : Fin 5) : ceX0 (Fin.castAdd 3 j) = humX0 j := by
  fin_cases j
  · change ceX0 0 = humX0 0; rw [← sh_apply]; dsimp only [ceX0, humX0]; rw [sh_mkCompartments]; rfl
  · change ceX0 1 = humX0 1; rw [← eh_apply]; dsimp only [ceX0, humX0]; rw [eh_mkCompartments]; rfl
  · change ceX0 2 = humX0 2; rw [← ih_apply]; dsimp only [ceX0, humX0]; rw [ih_mkCompartments]; rfl
  · change ceX0 3 = humX0 3; rw [← qh_apply]; dsimp only [ceX0, humX0]; rw [qh_mkCompartments]; rfl
  · change ceX0 4 = humX0 4; rw [← rh_apply]; dsimp only [ceX0, humX0]; rw [rh_mkCompartments]; rfl

private lemma mkCompartments_castAdd_eq (a b c d e f g h : ℝ) (j : Fin 5) :
    (mkCompartments a b c d e f g h) (Fin.castAdd 3 j) = ![a, b, c, d, e] j := by
  fin_cases j
  · change (mkCompartments a b c d e f g h) 0 = a; rw [← sh_apply, sh_mkCompartments]
  · change (mkCompartments a b c d e f g h) 1 = b; rw [← eh_apply, eh_mkCompartments]
  · change (mkCompartments a b c d e f g h) 2 = c; rw [← ih_apply, ih_mkCompartments]
  · change (mkCompartments a b c d e f g h) 3 = d; rw [← qh_apply, qh_mkCompartments]
  · change (mkCompartments a b c d e f g h) 4 = e; rw [← rh_apply, rh_mkCompartments]

private lemma ce_counterexample_core :
    let m : Fin 8 → ℝ := ![3 / 2, 1 / 100, 1 / 100, 1 / 100, 1 / 100, 3 / 2, 1 / 10, 1 / 100]
    ∃ X₁ X₂ : ℝ → EuclideanSpace ℝ (Fin 8),
      IsControlledABVolterraSolution diagonalCounterexampleRates (1 / 2) 1 ceM0 0 ceX0 X₁ ∧
      IsControlledABVolterraSolution diagonalCounterexampleRates (1 / 2) 1 ceM0 0 ceX0 X₂ ∧
      X₁ 0 ≠ X₂ 0 ∧
      (∀ t ∈ Icc 0 ceM0, X₁ t ∈ CylinderSet m (1 / 2) (1 / 2) ∧
        X₂ t ∈ CylinderSet m (1 / 2) (1 / 2)) ∧
      (∀ t ∈ Icc 0 ceM0, eh (X₁ t) = 0 ∧ ih (X₁ t) = 0) ∧
      (∀ t ∈ Icc 0 ceM0, 0 < eh (X₂ t) ∧ 0 < ih (X₂ t)) := by
  intro m
  obtain ⟨hdrift0, hx₀_cyl⟩ := ceX0_drift_and_cyl
  let X₁ : ℝ → EuclideanSpace ℝ (Fin 8) := fun _ ↦ ceX0
  have hX₁_sol : IsControlledABVolterraSolution
      diagonalCounterexampleRates (1 / 2) 1 ceM0 0 ceX0 X₁ := by
    rw [isControlledABVolterraSolution_iff]
    refine ⟨continuousOn_const, fun t _ ↦ ?_⟩
    change ceX0 = ceX0 + MeasureTheory.abIntegral (1 / 2) 1 0
      (fun _ ↦ controlledDrift diagonalCounterexampleRates (1 / 2) 0 ceX0) t
    rw [hdrift0, show (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 8))) = 0 from rfl,
      MeasureTheory.abIntegral_zero, add_zero]
  obtain ⟨Zstar, hZ_box, hZ_eq⟩ := exists_rodent_volterra_solution
  obtain ⟨Hstar, hH_pt, hH_eq⟩ := exists_human_volterra_solution Zstar hZ_box
  let X₂ : ℝ → EuclideanSpace ℝ (Fin 8) := combineTrajectory Hstar Zstar
  have hX₂_cont : ContinuousOn X₂ (Icc 0 ceM0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Icc (0 : ℝ) ceM0).domRestrict X₂ =
        fun t : Icc (0 : ℝ) ceM0 ↦
          WithLp.toLp 2 ![Hstar t 0, Hstar t 1, Hstar t 2, Hstar t 3, Hstar t 4,
            Zstar t 0, Zstar t 1, Zstar t 2] := by
      ext ⟨t, ht⟩ i
      dsimp only [Set.domRestrict_apply, X₂, combineTrajectory]
      rw [humExtend_apply _ ht, rodExtend_apply _ ht, mkCompartments_def]
    rw [heq]
    refine (EuclideanSpace.equiv (Fin 8) ℝ).symm.continuous.comp ?_
    rw [continuous_pi_iff]
    intro i; fin_cases i <;> dsimp
    · exact (continuous_apply 0).comp Hstar.continuous
    · exact (continuous_apply 1).comp Hstar.continuous
    · exact (continuous_apply 2).comp Hstar.continuous
    · exact (continuous_apply 3).comp Hstar.continuous
    · exact (continuous_apply 4).comp Hstar.continuous
    · exact (continuous_apply 0).comp Zstar.continuous
    · exact (continuous_apply 1).comp Zstar.continuous
    · exact (continuous_apply 2).comp Zstar.continuous
  have hX₂_cyl : ∀ t ∈ Icc 0 ceM0, X₂ t ∈ CylinderSet m (1 / 2) (1 / 2) := fun t ht ↦ by
    have hZs := rodBox_bounds (hZ_box ⟨t, ht⟩)
    have hHs := humBall_bounds (hH_pt ⟨t, ht⟩) (by linarith [hZs.2.2.1.1]) hZs.2.2.1.2
    have hX2t : X₂ t = mkCompartments (Hstar ⟨t, ht⟩ 0) (Hstar ⟨t, ht⟩ 1) (Hstar ⟨t, ht⟩ 2)
        (Hstar ⟨t, ht⟩ 3) (Hstar ⟨t, ht⟩ 4) (Zstar ⟨t, ht⟩ 0) (Zstar ⟨t, ht⟩ 1)
        (Zstar ⟨t, ht⟩ 2) := by
      dsimp only [X₂, combineTrajectory]; rw [humExtend_apply _ ht, rodExtend_apply _ ht]
    rw [mem_cylinderSet_iff, mem_nonnegRegion_iff_forall, hX2t]
    refine ⟨fin8_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_, fin8_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · rw [← sh_apply, sh_mkCompartments]; linarith [hHs.1.1]
    · rw [← eh_apply, eh_mkCompartments]; linarith [hHs.2.1.1]
    · rw [← ih_apply, ih_mkCompartments]; linarith [hHs.2.2.1.1]
    · rw [← qh_apply, qh_mkCompartments]; linarith [hHs.2.2.2.1.1]
    · rw [← rh_apply, rh_mkCompartments]; linarith [hHs.2.2.2.2.1.1]
    · rw [← sr_apply, sr_mkCompartments]; linarith [hZs.1.1]
    · rw [← er_apply, er_mkCompartments]; linarith [hZs.2.1.1]
    · rw [← ir_apply, ir_mkCompartments]; linarith [hZs.2.2.1.1]
    · rw [totalHuman_mkCompartments]; exact hHs.2.2.2.2.2.1
    · rw [totalRodent_mkCompartments]; exact hZs.2.2.2.1
    · rw [← sh_apply, sh_mkCompartments]; change _ ≤ (3 / 2 : ℝ); exact hHs.1.2
    · rw [← eh_apply, eh_mkCompartments]; change _ ≤ (1 / 100 : ℝ); exact hHs.2.1.2
    · rw [← ih_apply, ih_mkCompartments]; change _ ≤ (1 / 100 : ℝ); exact hHs.2.2.1.2
    · rw [← qh_apply, qh_mkCompartments]; change _ ≤ (1 / 100 : ℝ); exact hHs.2.2.2.1.2
    · rw [← rh_apply, rh_mkCompartments]; change _ ≤ (1 / 100 : ℝ); exact hHs.2.2.2.2.1.2
    · rw [← sr_apply, sr_mkCompartments]; change _ ≤ (3 / 2 : ℝ); exact hZs.1.2.trans (by norm_num)
    · rw [← er_apply, er_mkCompartments]; change _ ≤ (1 / 10 : ℝ)
      exact hZs.2.1.2.trans (by norm_num)
    · rw [← ir_apply, ir_mkCompartments]; change _ ≤ (1 / 100 : ℝ); exact hZs.2.2.1.2
  have hX₂_inf : ∀ t ∈ Icc 0 ceM0, 0 < eh (X₂ t) ∧ 0 < ih (X₂ t) := fun t ht ↦ by
    have hZs := rodBox_bounds (hZ_box ⟨t, ht⟩)
    have hHs := humBall_bounds (hH_pt ⟨t, ht⟩) (by linarith [hZs.2.2.1.1]) hZs.2.2.1.2
    have hX2t : X₂ t = mkCompartments (Hstar ⟨t, ht⟩ 0) (Hstar ⟨t, ht⟩ 1) (Hstar ⟨t, ht⟩ 2)
        (Hstar ⟨t, ht⟩ 3) (Hstar ⟨t, ht⟩ 4) (Zstar ⟨t, ht⟩ 0) (Zstar ⟨t, ht⟩ 1)
        (Zstar ⟨t, ht⟩ 2) := by
      dsimp only [X₂, combineTrajectory]; rw [humExtend_apply _ ht, rodExtend_apply _ ht]
    rw [hX2t, eh_mkCompartments, ih_mkCompartments]
    exact ⟨hHs.2.1.1, hHs.2.2.1.1⟩
  refine ⟨X₁, X₂, hX₁_sol, ?_, ?_, fun t ht ↦ ⟨hx₀_cyl, hX₂_cyl t ht⟩,
      fun _ _ ↦ by simp [X₁, ceX0], hX₂_inf⟩
  · have hNh_ne : ∀ s ∈ Icc 0 ceM0, totalHuman (X₂ s) ≠ 0 := fun s hs ↦
      (by norm_num : (0 : ℝ) < 1 / 2).trans_le (mem_cylinderSet_iff.mp (hX₂_cyl s hs)).2.1 |>.ne'
    have hNr_ne : ∀ s ∈ Icc 0 ceM0, totalRodent (X₂ s) ≠ 0 := fun s hs ↦
      (by norm_num : (0 : ℝ) < 1 / 2).trans_le (mem_cylinderSet_iff.mp (hX₂_cyl s hs)).2.2.1 |>.ne'
    have hg_cont := continuousOn_controlledDrift_comp (p := diagonalCounterexampleRates)
      (α := 1 / 2) (u := 0) continuousOn_const hX₂_cont hNh_ne hNr_ne
    rw [isControlledABVolterraSolution_iff]
    refine ⟨hX₂_cont, fun t ht ↦ ?_⟩
    have hg_sub := hg_cont.mono (Icc_subset_Icc_right ht.2)
    have hm_eq : ∀ s ∈ Icc 0 t,
        (∀ j : Fin 5, controlledDrift diagonalCounterexampleRates (1 / 2) 0 (X₂ s)
            (Fin.castAdd 3 j) = humDrift (rodExtend Zstar s 2) (humExtend Hstar s) j) ∧
        (controlledDrift diagonalCounterexampleRates (1 / 2) 0 (X₂ s) 5 =
          rodDrift (rodExtend Zstar s) 0) ∧
        (controlledDrift diagonalCounterexampleRates (1 / 2) 0 (X₂ s) 6 =
          rodDrift (rodExtend Zstar s) 1) ∧
        (controlledDrift diagonalCounterexampleRates (1 / 2) 0 (X₂ s) 7 =
          rodDrift (rodExtend Zstar s) 2) := fun s _ ↦
      combine_matches_controlledDrift (humExtend Hstar s) (rodExtend Zstar s)
    have hX2t : X₂ t = mkCompartments (Hstar ⟨t, ht⟩ 0) (Hstar ⟨t, ht⟩ 1) (Hstar ⟨t, ht⟩ 2)
        (Hstar ⟨t, ht⟩ 3) (Hstar ⟨t, ht⟩ 4) (Zstar ⟨t, ht⟩ 0) (Zstar ⟨t, ht⟩ 1)
        (Zstar ⟨t, ht⟩ 2) := by
      dsimp only [X₂, combineTrajectory]; rw [humExtend_apply _ ht, rodExtend_apply _ ht]
    have hc_ab : ∀ i : Fin 8,
        MeasureTheory.abIntegral (1 / 2) 1 0
          (fun s ↦ controlledDrift diagonalCounterexampleRates (1 / 2) 0 (X₂ s)) t i =
          (1 / 2) * controlledDrift diagonalCounterexampleRates (1 / 2) 0 (X₂ t) i +
            (1 / 2) * MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
              (fun s ↦ controlledDrift diagonalCounterexampleRates (1 / 2) 0 (X₂ s) i) t :=
      fun i ↦ by
      have hclm := clm_comp_abIntegral_of_continuousOn (EuclideanSpace.proj i) (α := 1 / 2)
        (B := 1) (by norm_num) hg_sub
      change MeasureTheory.abIntegral (1 / 2) 1 0
          (fun s ↦ controlledDrift diagonalCounterexampleRates (1 / 2) 0 (X₂ s) i) t =
        MeasureTheory.abIntegral (1 / 2) 1 0
          (fun s ↦ controlledDrift diagonalCounterexampleRates (1 / 2) 0 (X₂ s)) t i at hclm
      rw [← hclm, MeasureTheory.abIntegral_def]
      rw [show (1 - (1 / 2 : ℝ)) / 1 = 1 / 2 by norm_num,
        show (1 / 2 : ℝ) / 1 = 1 / 2 by norm_num, smul_eq_mul, smul_eq_mul]
    have hhum_case : ∀ j : Fin 5,
        (ceX0 + MeasureTheory.abIntegral (1 / 2) 1 0
            (fun s ↦ controlledDrift diagonalCounterexampleRates (1 / 2) 0 (X₂ s)) t)
          (Fin.castAdd 3 j) = X₂ t (Fin.castAdd 3 j) := fun j ↦ by
      change ceX0 (Fin.castAdd 3 j) +
          MeasureTheory.abIntegral (1 / 2) 1 0
            (fun s ↦ controlledDrift diagonalCounterexampleRates (1 / 2) 0 (X₂ s)) t
            (Fin.castAdd 3 j) = X₂ t (Fin.castAdd 3 j)
      have hrl := MeasureTheory.riemannLiouvilleIntegral_congr (α := 1 / 2) (a := 0) (x := t)
        fun s hs ↦ (hm_eq s ⟨hs.1.le, hs.2.le⟩).1 j
      have hjd := (hm_eq t ⟨ht.1, le_rfl⟩).1 j
      have hx0_j : ceX0 (Fin.castAdd 3 j) = humX0 j := ceX0_castAdd_eq j
      have hX2_j : X₂ t (Fin.castAdd 3 j) = Hstar ⟨t, ht⟩ j := by
        rw [hX2t, mkCompartments_castAdd_eq]; fin_cases j <;> rfl
      rw [hc_ab, hrl, hjd, hx0_j, hX2_j, hH_eq ⟨t, ht⟩ j, humExtend_apply _ ht,
        rodExtend_apply _ ht]
      ring
    have hrod_case : ∀ (k : Fin 3) (i : Fin 8),
        (∀ s ∈ Icc 0 t, controlledDrift diagonalCounterexampleRates (1 / 2) 0 (X₂ s) i =
          rodDrift (rodExtend Zstar s) k) →
        ceX0 i = rodW0 k → X₂ t i = Zstar ⟨t, ht⟩ k →
        (ceX0 + MeasureTheory.abIntegral (1 / 2) 1 0
            (fun s ↦ controlledDrift diagonalCounterexampleRates (1 / 2) 0 (X₂ s)) t) i =
          X₂ t i := fun k i hmatch hx0_i hX2_i ↦ by
      change ceX0 i + MeasureTheory.abIntegral (1 / 2) 1 0
          (fun s ↦ controlledDrift diagonalCounterexampleRates (1 / 2) 0 (X₂ s)) t i = X₂ t i
      have hrl := MeasureTheory.riemannLiouvilleIntegral_congr (α := 1 / 2) (a := 0) (x := t)
        fun s hs ↦ hmatch s ⟨hs.1.le, hs.2.le⟩
      have hZk := congrArg (fun v : Fin 3 → ℝ ↦ v k) (hZ_eq ⟨t, ht⟩)
      rw [hc_ab, hrl, hmatch t ⟨ht.1, le_rfl⟩, hx0_i, hX2_i, hZk, rodExtend_apply _ ht]; ring
    ext i
    have h0 := hhum_case 0; have h1 := hhum_case 1; have h2 := hhum_case 2
    have h3 := hhum_case 3; have h4 := hhum_case 4
    have h5 := hrod_case 0 5 (fun s hs ↦ (hm_eq s hs).2.1)
      (by rw [← sr_apply]; dsimp only [ceX0, rodW0]; rw [sr_mkCompartments]; rfl)
      (by rw [hX2t, ← sr_apply, sr_mkCompartments])
    have h6 := hrod_case 1 6 (fun s hs ↦ (hm_eq s hs).2.2.1)
      (by rw [← er_apply]; dsimp only [ceX0, rodW0]; rw [er_mkCompartments]; rfl)
      (by rw [hX2t, ← er_apply, er_mkCompartments])
    have h7 := hrod_case 2 7 (fun s hs ↦ (hm_eq s hs).2.2.2)
      (by rw [← ir_apply]; dsimp only [ceX0, rodW0]; rw [ir_mkCompartments]; rfl)
      (by rw [hX2t, ← ir_apply, ir_mkCompartments])
    symm; revert i; exact fin8_forall h0 h1 h2 h3 h4 h5 h6 h7
  · intro heq
    have hir_eq := congrArg ir heq
    have h0_mem : (0 : ℝ) ∈ Icc 0 ceM0 := ⟨le_rfl, ceM0_pos.le⟩
    have h1 : ir (X₁ 0) = 0 := by change ir ceX0 = 0; dsimp only [ceX0]; rw [ir_mkCompartments]
    have h2 : ir (X₂ 0) = Zstar ⟨0, h0_mem⟩ 2 := by
      dsimp only [X₂, combineTrajectory]; rw [rodExtend_apply _ h0_mem, ir_mkCompartments]
    have h3 := (rodBox_bounds (hZ_box ⟨0, h0_mem⟩)).2.2.1.1
    linarith

/-- Existence of two genuinely distinct `CylinderSet`-valued `IsControlledABVolterraSolution`
trajectories $X_1, X_2$ starting from the same initial state $x_0$ with $X_1(0) \ne X_2(0)$ under
diagonal-only partial Lipschitz contraction conditions. -/
theorem nonunique_volterra_at_zero_of_diagonal_lipschitz_only :
    let p := diagonalCounterexampleRates
    let α : ℝ := 1 / 2
    let B : ℝ := 1
    let M₀ : ℝ := 1 / (2 : ℝ) ^ 60
    let x₀ := mkCompartments (p.θh ^ α / p.μh ^ α) 0 0 0 0 (p.θr ^ α / p.μr ^ α) 0 0
    let m : Fin 8 → ℝ := ![3 / 2, 1 / 100, 1 / 100, 1 / 100, 1 / 100, 3 / 2, 1 / 10, 1 / 100]
    let NhMin : ℝ := 1 / 2
    let NrMin : ℝ := 1 / 2
    p.IsPositive ∧ 0 < α ∧ α < 1 ∧ 0 < B ∧ 0 < M₀ ∧
      (∀ i : Fin 8,
        ((1 - α) / B + M₀ ^ α / (B * Real.Gamma α)) *
          partialLipschitzConst p α m NhMin NrMin 0 i < 1) ∧
      ∃ X₁ X₂ : ℝ → EuclideanSpace ℝ (Fin 8),
        IsControlledABVolterraSolution p α B M₀ 0 x₀ X₁ ∧
        IsControlledABVolterraSolution p α B M₀ 0 x₀ X₂ ∧
        X₁ 0 ≠ X₂ 0 ∧
        ∀ t ∈ Icc 0 M₀, X₁ t ∈ CylinderSet m NhMin NrMin ∧ X₂ t ∈ CylinderSet m NhMin NrMin := by
  intro p α B M₀ x₀ m NhMin NrMin
  have hM₀_eq : M₀ = ceM0 := rfl
  have hx₀_eq : x₀ = ceX0 := ceX0_eq
  obtain ⟨X₁, X₂, h1, h2, hne, hcyl, -, -⟩ := ce_counterexample_core
  refine ⟨diagonalCounterexampleRates_isPositive, by norm_num, by norm_num, by norm_num,
    ceM0_pos, ce_diag_lipschitz_lt_one, X₁, X₂, ?_, ?_, hne, ?_⟩
  · simpa only [hM₀_eq, hx₀_eq] using h1
  · simpa only [hM₀_eq, hx₀_eq] using h2
  · simpa only [hM₀_eq] using hcyl

/-- Companion to `nonunique_volterra_at_zero_of_diagonal_lipschitz_only` exposing the equilibrium
vs. strictly positive infection properties (`X₁ ≡ x₀` has zero exposed/infected humans whereas
`X₂` has `0 < eh (X₂ t)` and `0 < ih (X₂ t)` on `[0, M₀]`) used in optimal control. -/
theorem nonunique_volterra_positive_infected_companion :
    let p := diagonalCounterexampleRates
    let α : ℝ := 1 / 2
    let B : ℝ := 1
    let M₀ : ℝ := 1 / (2 : ℝ) ^ 60
    let x₀ := mkCompartments (p.θh ^ α / p.μh ^ α) 0 0 0 0 (p.θr ^ α / p.μr ^ α) 0 0
    let m : Fin 8 → ℝ := ![3 / 2, 1 / 100, 1 / 100, 1 / 100, 1 / 100, 3 / 2, 1 / 10, 1 / 100]
    p.IsPositive ∧ 0 < α ∧ α < 1 ∧ 0 < B ∧ 0 < M₀ ∧
      (∀ i : Fin 8,
        ((1 - α) / B + M₀ ^ α / (B * Real.Gamma α)) *
          partialLipschitzConst p α m (1 / 2) (1 / 2) 0 i < 1) ∧
      ∃ X₁ X₂ : ℝ → EuclideanSpace ℝ (Fin 8),
        IsControlledABVolterraSolution p α B M₀ 0 x₀ X₁ ∧
        IsControlledABVolterraSolution p α B M₀ 0 x₀ X₂ ∧
        X₁ 0 ≠ X₂ 0 ∧
        (∀ t ∈ Icc 0 M₀,
          X₁ t ∈ CylinderSet m (1 / 2) (1 / 2) ∧ X₂ t ∈ CylinderSet m (1 / 2) (1 / 2)) ∧
        (∀ t ∈ Icc 0 M₀, eh (X₁ t) = 0 ∧ ih (X₁ t) = 0) ∧
        (∀ t ∈ Icc 0 M₀, 0 < eh (X₂ t) ∧ 0 < ih (X₂ t)) := by
  intro p α B M₀ x₀ m
  have hM₀_eq : M₀ = ceM0 := rfl
  have hx₀_eq : x₀ = ceX0 := ceX0_eq
  obtain ⟨X₁, X₂, h1, h2, hne, hcyl, h1_inf, h2_inf⟩ := ce_counterexample_core
  refine ⟨diagonalCounterexampleRates_isPositive, by norm_num, by norm_num, by norm_num,
    ceM0_pos, ce_diag_lipschitz_lt_one, X₁, X₂, ?_, ?_, hne, ?_, ?_, ?_⟩
  · simpa only [hM₀_eq, hx₀_eq] using h1
  · simpa only [hM₀_eq, hx₀_eq] using h2
  · simpa only [hM₀_eq] using hcyl
  · simpa only [hM₀_eq] using h1_inf
  · simpa only [hM₀_eq] using h2_inf

end Papers.arxiv_2602_13208
