module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Hamblin, Victor Calo, Klaus
   Regenauer-Lieb, "Thermodynamic Invariants of Coupled Channels: A Many-Channel
   Tolman-Ehrenfest Effect", arXiv:2605.15653 (v1), https://arxiv.org/abs/2605.15653v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Papers.arxiv_2605_15653.DecoupledAndFlatRefutations
public import TauCeti.Analysis.Matrix.PosSemidef.FinTwo
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Biktashev--Tsyganov Algebra, Sylvester Criteria, and Prediction 3 Work Balance

Formalizes the Biktashev--Tsyganov fluctuation-dissipation algebra (`main.tex:210-212`,
SM S7 Eqs. (S6)--(S9)), the sharp $2 \times 2$ Sylvester criteria repairing Prediction 2
(`eq:Ruppeiner-stability`, SM S5) via canonical `TauCeti` and `PaperLib` matrix results, the
MCTE-weighted work balance and decoupled-limit refutation for Prediction 3 (`eq:MCTE-Rowe`, SM S6),
and shared quadratic-entropy / trigonometric level-set infrastructure for Predictions 1--2.
All results hold under standard Lean axioms only.

## Main declarations
### Biktashev--Tsyganov fluctuation-dissipation algebra
- `Papers.arxiv_2605_15653.btEffectiveDiffusivity`,
  `Papers.arxiv_2605_15653.btEffectiveDiffusivity_eq_zero_iff`: Effective diffusivity
  $D'_w = D_w(1 - k^2 D_w)$ and sign-change threshold $k^2 = D_w^{-1}$ (SM Eq. (S6)).
- `Papers.arxiv_2605_15653.btCrossDiffusivity`: Cross-diffusivity $c_1 c_2 D'_w$.
- `Papers.arxiv_2605_15653.ruppeiner_eq_inv_mobility_mul_diffusivity`,
  `Papers.arxiv_2605_15653.ruppeiner_offDiag_eq_inv_mobility`,
  `Papers.arxiv_2605_15653.ruppeiner_offDiag_diagonal_mobility`,
  `Papers.arxiv_2605_15653.ruppeiner_coupling_ratio_diagonal_mobility`: Exact inversion
  $g = L^{-1} D$ and diagonal-mobility specialization (SM Eqs. (S7)--(S9)).

### Prediction 2 sharp Sylvester criteria
- `Papers.arxiv_2605_15653.posSemidef_twoByTwo_iff`,
  `Papers.arxiv_2605_15653.posDef_twoByTwo_iff`: Sharp $2 \times 2$ Sylvester criteria.

### Prediction 3 (MCTE-corrected Rowe balance)
- `Papers.arxiv_2605_15653.mcte_weighted_work_balance`: Exact consequence of
  $\zeta_V \chi\, dV + A\, d\sigma = \zeta_V\, dW$.
- `Papers.arxiv_2605_15653.mcte_weighted_work_balance_eq_classical_of_ne_zero`: Comparison
  with classical work balance.
- `Papers.arxiv_2605_15653.refute_decoupled_zeta_eq_one`: Decoupled $g_{V\sigma} = 0$ does not
  force $\zeta_V = 1$ along level-set arcs.

## Source correspondence
- `main.tex:210-212`, SM S7 Eqs. (S6)--(S9): Biktashev--Tsyganov fluctuation-dissipation algebra.
- `main.tex:225-231`, SM S5: sharp Sylvester repair.
- `main.tex:233-239`, SM S6: Prediction 3 work balance and decoupled limit.
-/

namespace Papers.arxiv_2605_15653

public section

noncomputable section

open Matrix
open scoped RealInnerProductSpace

/-! ### 1. Biktashev--Tsyganov Fluctuation-Dissipation Algebra (`main.tex:210-212`, SM S7) -/

/-- Effective Biktashev--Tsyganov diffusivity $D'_w = D_w (1 - k^2 D_w)$ of the adiabatically
eliminated fast species `w` at dominant spatial wavenumber `k` (SM Eq. (S6)). -/
def btEffectiveDiffusivity (Dw k : ℝ) : ℝ :=
  Dw * (1 - k ^ 2 * Dw)

theorem btEffectiveDiffusivity_def :
    btEffectiveDiffusivity = fun Dw k ↦ Dw * (1 - k ^ 2 * Dw) := by
  ext Dw k; rw [btEffectiveDiffusivity]

@[simp]
theorem btEffectiveDiffusivity_apply (Dw k : ℝ) :
    btEffectiveDiffusivity Dw k = Dw * (1 - k ^ 2 * Dw) := by
  rw [btEffectiveDiffusivity]

/-- Sign-reversal threshold for the effective diffusivity: when $D_w > 0$, $D'_w = 0$ if and
only if $k^2 = D_w^{-1}$ (the quasi-soliton critical wavenumber coincidence of SM S7). -/
theorem btEffectiveDiffusivity_eq_zero_iff {Dw k : ℝ} (hDw : 0 < Dw) :
    btEffectiveDiffusivity Dw k = 0 ↔ k ^ 2 = Dw⁻¹ := by
  rw [btEffectiveDiffusivity_apply, mul_eq_zero]
  constructor
  · rintro (h0 | h1)
    · linarith
    · exact eq_inv_of_mul_eq_one_left (by linarith)
  · intro hk; right; rw [hk, inv_mul_cancel₀ hDw.ne', sub_self]

/-- Positivity regime of the effective diffusivity: for $D_w > 0$, $D'_w > 0$ if and only if
$k^2 < D_w^{-1}$ (SM S7). -/
theorem btEffectiveDiffusivity_pos_iff {Dw k : ℝ} (hDw : 0 < Dw) :
    0 < btEffectiveDiffusivity Dw k ↔ k ^ 2 < Dw⁻¹ := by
  rw [btEffectiveDiffusivity_apply, mul_pos_iff_of_pos_left hDw, sub_pos,
    ← lt_div_iff₀ hDw, one_div]

/-- Reduced Biktashev--Tsyganov cross-diffusivity $D_{uv} = \alpha \delta D'_w$ or
$D_{vu} = \beta \gamma D'_w$ (SM Eq. (S6)). -/
def btCrossDiffusivity (c₁ c₂ Dw k : ℝ) : ℝ :=
  c₁ * c₂ * btEffectiveDiffusivity Dw k

theorem btCrossDiffusivity_def :
    btCrossDiffusivity = fun c₁ c₂ Dw k ↦ c₁ * c₂ * btEffectiveDiffusivity Dw k := by
  ext c₁ c₂ Dw k; rw [btCrossDiffusivity]

@[simp]
theorem btCrossDiffusivity_apply (c₁ c₂ Dw k : ℝ) :
    btCrossDiffusivity c₁ c₂ Dw k = c₁ * c₂ * btEffectiveDiffusivity Dw k := by
  rw [btCrossDiffusivity]

/-- Generic asymmetry of the reduced Biktashev--Tsyganov diffusivity matrix (SM S7):
when $\alpha \delta \neq \beta \gamma$, $D_w > 0$, and $k^2 \neq D_w^{-1}$, we have
$D_{uv} \neq D_{vu}$. -/
theorem btCrossDiffusivity_ne_of_asym {α β γ δ Dw k : ℝ}
    (hasym : α * δ ≠ β * γ) (hDw : 0 < Dw) (hk : k ^ 2 ≠ Dw⁻¹) :
    btCrossDiffusivity α δ Dw k ≠ btCrossDiffusivity β γ Dw k := by
  rw [btCrossDiffusivity_apply, btCrossDiffusivity_apply]
  have hne : btEffectiveDiffusivity Dw k ≠ 0 :=
    mt (btEffectiveDiffusivity_eq_zero_iff hDw).mp hk
  exact fun heq ↦ hasym (mul_right_cancel₀ hne heq)

/-- Exact fluctuation-dissipation inversion: if $D = L g$ with invertible Onsager mobility $L$
(`IsUnit L.det`), then $g = L^{-1} D$. -/
theorem ruppeiner_eq_inv_mobility_mul_diffusivity {L D g : Matrix (Fin 2) (Fin 2) ℝ}
    (hL : IsUnit L.det) (hFD : D = L * g) :
    g = L⁻¹ * D := by
  rw [hFD, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul L hL, Matrix.one_mul]

/-- Exact off-diagonal Ruppeiner curvature component identity from $D = L g$ (SM Eq. (S7)):
$g_{01} = (L^{-1})_{00} D_{01} + (L^{-1})_{01} D_{11}$. -/
theorem ruppeiner_offDiag_eq_inv_mobility {L D g : Matrix (Fin 2) (Fin 2) ℝ}
    (hL : IsUnit L.det) (hFD : D = L * g) :
    g 0 1 = L⁻¹ 0 0 * D 0 1 + L⁻¹ 0 1 * D 1 1 := by
  rw [ruppeiner_eq_inv_mobility_mul_diffusivity hL hFD, Matrix.mul_apply, Fin.sum_univ_two]

/-- Diagonal-mobility specialization of the Biktashev--Tsyganov fluctuation-dissipation map
(SM Eq. (S8)): when $L_{01} = 0$, $L_{00} \neq 0$, and $D_{01} = \alpha \delta D'_w$, we have
$g_{01} = \alpha \delta D'_w / L_{00}$. -/
theorem ruppeiner_offDiag_diagonal_mobility {L D g : Matrix (Fin 2) (Fin 2) ℝ}
    {α δ Dw k : ℝ} (hFD : D = L * g) (hL01 : L 0 1 = 0) (hL00 : L 0 0 ≠ 0)
    (hD01 : D 0 1 = btCrossDiffusivity α δ Dw k) :
    g 0 1 = α * δ * btEffectiveDiffusivity Dw k / L 0 0 := by
  have hmul : D 0 1 = L 0 0 * g 0 1 := by
    rw [hFD, Matrix.mul_apply, Fin.sum_univ_two, hL01, zero_mul, add_zero]
  rw [hD01, btCrossDiffusivity_apply] at hmul
  exact (eq_div_iff_mul_eq hL00).mpr (by linarith)

/-- Scaling ratio for the MCTE coupling estimate under diagonal mobility (SM Eq. (S9)):
$|g_{01} / g_{00}| = |\alpha \delta|\,|D'_w| / (L_{00} g_{00})$ for $L_{00} > 0$, $g_{00} > 0$. -/
theorem ruppeiner_coupling_ratio_diagonal_mobility {L D g : Matrix (Fin 2) (Fin 2) ℝ}
    {α δ Dw k : ℝ} (hFD : D = L * g) (hL01 : L 0 1 = 0) (hL00 : 0 < L 0 0)
    (hg00 : 0 < g 0 0) (hD01 : D 0 1 = btCrossDiffusivity α δ Dw k) :
    |g 0 1 / g 0 0| = |α * δ| * |btEffectiveDiffusivity Dw k| / (L 0 0 * g 0 0) := by
  rw [ruppeiner_offDiag_diagonal_mobility hFD hL01 hL00.ne' hD01, abs_div, abs_div,
    abs_mul, abs_mul, abs_of_pos hL00, abs_of_pos hg00]
  ring

/-- Sub-critical regime of the MCTE scaling ratio (SM Eq. (S9)): when $D_w > 0$ and
$k^2 D_w \le 1$, $|g_{01} / g_{00}| = |\alpha \delta|\, D_w (1 - k^2 D_w) / (L_{00} g_{00})$. -/
theorem ruppeiner_coupling_ratio_diagonal_mobility_subcritical {L D g : Matrix (Fin 2) (Fin 2) ℝ}
    {α δ Dw k : ℝ} (hFD : D = L * g) (hL01 : L 0 1 = 0) (hL00 : 0 < L 0 0)
    (hg00 : 0 < g 0 0) (hD01 : D 0 1 = btCrossDiffusivity α δ Dw k)
    (hDw : 0 < Dw) (hk : k ^ 2 * Dw ≤ 1) :
    |g 0 1 / g 0 0| = |α * δ| * (Dw * (1 - k ^ 2 * Dw)) / (L 0 0 * g 0 0) := by
  rw [ruppeiner_coupling_ratio_diagonal_mobility hFD hL01 hL00 hg00 hD01,
    btEffectiveDiffusivity_apply, abs_of_nonneg (mul_nonneg hDw.le (sub_nonneg.mpr hk))]

/-- Quasi-soliton wavenumber suppression (SM S7): when $k^2 = D_w^{-1}$ ($D_w > 0$) under diagonal
mobility, the induced off-diagonal Ruppeiner entry $g_{01}$ vanishes identically. -/
theorem ruppeiner_offDiag_eq_zero_at_critical_wavenumber {L D g : Matrix (Fin 2) (Fin 2) ℝ}
    {α δ Dw k : ℝ} (hFD : D = L * g) (hL01 : L 0 1 = 0) (hL00 : L 0 0 ≠ 0)
    (hD01 : D 0 1 = btCrossDiffusivity α δ Dw k) (hDw : 0 < Dw) (hk : k ^ 2 = Dw⁻¹) :
    g 0 1 = 0 := by
  rw [ruppeiner_offDiag_diagonal_mobility hFD hL01 hL00 hD01,
    (btEffectiveDiffusivity_eq_zero_iff hDw).mpr hk, mul_zero, zero_div]

/-! ### 2. Prediction 2 Sharp Sylvester Criteria (`main.tex:225-231`, SM S5) -/

/-- Sharp Sylvester criterion for positive semidefiniteness of a real symmetric $2 \times 2$
matrix: `M.PosSemidef ↔ 0 ≤ M 0 0 ∧ 0 ≤ M 1 1 ∧ 0 ≤ M.det` (repairing the incomplete
`det M ≥ 0` claim in `eq:Ruppeiner-stability`). -/
theorem posSemidef_twoByTwo_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) :
    M.PosSemidef ↔ 0 ≤ M 0 0 ∧ 0 ≤ M 1 1 ∧ 0 ≤ M.det := by
  have h10 : M 1 0 = M 0 1 := by simpa using (hM.apply 1 0).symm
  have hMeq : M = !![M 0 0, M 0 1; M 0 1, M 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h10]
  have hdet : M.det = M 0 0 * M 1 1 - (M 0 1) ^ 2 := by
    rw [Matrix.det_fin_two, h10]; ring
  have hpsd : M.PosSemidef ↔ 0 ≤ M 0 0 ∧ 0 ≤ M 1 1 ∧ (M 0 1) ^ 2 ≤ M 0 0 * M 1 1 := by
    have h := Matrix.posSemidef_fin_two_ofReal_iff (𝕜 := ℝ) (M 0 0) (M 0 1) (M 1 1)
    simpa [← hMeq] using h
  rw [hpsd, hdet]
  constructor
  · rintro ⟨h00, h11, hsq⟩; exact ⟨h00, h11, sub_nonneg.mpr hsq⟩
  · rintro ⟨h00, h11, hd⟩; exact ⟨h00, h11, sub_nonneg.mp hd⟩

/-- Sharp Sylvester criterion for positive definiteness of a real symmetric $2 \times 2$ matrix:
`M.PosDef ↔ 0 < M 0 0 ∧ 0 < M.det`. -/
theorem posDef_twoByTwo_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm) :
    M.PosDef ↔ 0 < M 0 0 ∧ 0 < M.det := by
  have h10 : M 1 0 = M 0 1 := by simpa using (hM.apply 1 0).symm
  have hdet : M.det = M 0 0 * M 1 1 - (M 0 1) ^ 2 := by
    rw [Matrix.det_fin_two, h10]; ring
  have htr : M.trace = M 0 0 + M 1 1 := Matrix.trace_fin_two M
  rw [Matrix.IsHermitian.posDef_fin_two_iff_trace_pos_and_det_pos
    (Matrix.isHermitian_iff_isSymm.mpr hM), htr]
  constructor
  · rintro ⟨htr_pos, hdet_pos⟩
    have hprod : 0 < M 0 0 * M 1 1 := by
      have hsq : 0 ≤ (M 0 1) ^ 2 := sq_nonneg _
      linarith
    rcases mul_pos_iff.mp hprod with ⟨h0, _⟩ | ⟨h0, h1⟩
    · exact ⟨h0, hdet_pos⟩
    · linarith
  · rintro ⟨h00, hdet_pos⟩
    have hprod : 0 < M 0 0 * M 1 1 := by
      have hsq : 0 ≤ (M 0 1) ^ 2 := sq_nonneg _
      linarith
    have h11 : 0 < M 1 1 := pos_of_mul_pos_right hprod h00.le
    exact ⟨add_pos h00 h11, hdet_pos⟩

/-! ### 3. Prediction 3: MCTE-Weighted Work Balance & Decoupled Limit (`main.tex:233-239`, SM S6) -/

/-- Exact algebraic consequence of the MCTE-weighted work balance
$\zeta_V \chi\, dV + A\, d\sigma = \zeta_V\, dW$ (SM S6 line 156) for $\zeta_V \neq 0$:
$\chi\, dV + (A / \zeta_V)\, d\sigma = dW$ and $\zeta_V (dW - \chi\, dV) = A\, d\sigma$. -/
theorem mcte_weighted_work_balance {ζV χ dV A dσ dW : ℝ} (hζ : ζV ≠ 0)
    (hbal : ζV * χ * dV + A * dσ = ζV * dW) :
    χ * dV + (A / ζV) * dσ = dW ∧ ζV * (dW - χ * dV) = A * dσ := by
  refine ⟨?_, by linarith⟩
  have hdiv : (ζV * χ * dV + A * dσ) / ζV = (ζV * dW) / ζV := congr_arg (· / ζV) hbal
  field_simp [hζ] at hdiv ⊢
  linarith

/-- Comparison between the MCTE-weighted work balance and the classical single-channel work
balance: both hold simultaneously with $A\, d\sigma \neq 0$ only if $\zeta_V = 1$. -/
theorem mcte_weighted_work_balance_eq_classical_of_ne_zero {ζV χ dV A dσ dW : ℝ}
    (hbal : ζV * χ * dV + A * dσ = ζV * dW) (hcls : χ * dV + A * dσ = dW)
    (hAdσ : A * dσ ≠ 0) :
    ζV = 1 := by
  have hmul : ζV * (χ * dV + A * dσ) = ζV * dW := congr_arg (ζV * ·) hcls
  have hprod : (1 - ζV) * (A * dσ) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h1 | h2
  · linarith
  · exact absurd h2 hAdσ

/-- Case-2 refutation of `main.tex:238` and SM S6 line 157: vanishing off-diagonal curvature
$g_{V\sigma} = 0$ on `IsConcaveEntropyOn S Ω` does NOT force $\zeta_V = 1$ along non-trivial
level-set arcs. -/
theorem refute_decoupled_zeta_eq_one :
    ¬ (∀ (S : EuclideanSpace ℝ (Fin 2) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
        (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a t : ℝ),
        IsConcaveEntropyOn S Ω →
        (∀ q ∈ Ω, ruppeinerMetric S q 0 1 = 0) →
        a ≠ t →
        (∀ s ∈ Set.uIcc a t, γ s ∈ Ω) →
        (∀ s ∈ Set.uIcc a t, DifferentiableAt ℝ γ s) →
        ContinuousOn (deriv γ) (Set.uIcc a t) →
        (∀ s ∈ Set.uIcc a t, HasDerivAt (fun u ↦ S (γ u)) 0 s) →
        zetaAlongPath S 0 1 γ a t = 1) := by
  intro h
  obtain ⟨S, Ω, γ, a, t, hS, hdiag, hγΩ, hγd, hγc, hlev, hζ, _⟩ :=
    decoupled_constDiag_levelSet_witness
  have hne : a ≠ t := by
    rintro rfl; apply hζ
    rw [zetaAlongPath_def, intervalIntegral.integral_same, Real.exp_zero, mul_one]
  apply hζ
  refine h S Ω γ a t hS (fun q hq ↦ ?_) hne hγΩ hγd hγc hlev
  rw [hdiag q hq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]

/-! ### 4. Shared Quadratic-Surface and Trigonometric-Curve Infrastructure -/

theorem ball_coord_abs_lt {R : ℝ} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) (i : Fin 2) :
    |q i| < R := by
  have h := PiLp.norm_apply_le (p := (2 : ENNReal)) q i
  rw [Real.norm_eq_abs] at h
  exact lt_of_le_of_lt h (by simpa [Metric.mem_ball, dist_zero_right] using hq)

private lemma norm_sq_euclid_two (q : EuclideanSpace ℝ (Fin 2)) :
    ‖q‖ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

theorem norm_sq_lt_of_abs_le {q : EuclideanSpace ℝ (Fin 2)} {a b R : ℝ}
    (ha : |q 0| ≤ a) (hb : |q 1| ≤ b) (hsq : a ^ 2 + b ^ 2 < R ^ 2) (hR : 0 ≤ R) :
    q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
  have h0 := abs_le.mp ha
  have h1 := abs_le.mp hb
  have h0sq : (q 0) ^ 2 ≤ a ^ 2 := by nlinarith
  have h1sq : (q 1) ^ 2 ≤ b ^ 2 := by nlinarith
  rw [Metric.mem_ball, dist_zero_right]
  have hq : ‖q‖ ^ 2 < R ^ 2 := by rw [norm_sq_euclid_two]; linarith
  nlinarith [norm_nonneg q]

theorem one_sub_cos_le_half_sq (s : ℝ) : 1 - Real.cos s ≤ s ^ 2 / 2 := by
  have h2 : Real.cos (2 * (s / 2)) = Real.cos s := by ring_nf
  have hhalf : 1 - Real.cos s = 2 * (Real.sin (s / 2)) ^ 2 := by
    have hmul := Real.cos_two_mul (s / 2)
    rw [h2] at hmul
    nlinarith [Real.cos_sq_add_sin_sq (s / 2), hmul]
  have hsin_le : |Real.sin (s / 2)| ≤ |s / 2| := Real.abs_sin_le_abs
  have hsq_le : (Real.sin (s / 2)) ^ 2 ≤ (s / 2) ^ 2 := by
    nlinarith [sq_abs (Real.sin (s / 2)), sq_abs (s / 2), hsin_le,
      abs_nonneg (Real.sin (s / 2)), abs_nonneg (s / 2)]
  linarith

theorem abs_lin_comb_le {a b x y A B X Y : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |a * x + b * y| ≤ A * X + B * Y := by
  have h1 : |a| * |x| ≤ A * X := mul_le_mul ha hx (abs_nonneg x) ((abs_nonneg a).trans ha)
  have h2 : |b| * |y| ≤ B * Y := mul_le_mul hb hy (abs_nonneg y) ((abs_nonneg b).trans hb)
  calc |a * x + b * y| ≤ |a| * |x| + |b| * |y| := by
        simpa [abs_mul] using abs_add_le (a * x) (b * y)
    _ ≤ A * X + B * Y := add_le_add h1 h2

/-- General two-channel quadratic entropy surface
$Q(q_0, q_1) = a_0 q_0 + a_1 q_1 - c_0 q_0^2 - c_1 q_1^2 + c_{12} q_0 q_1$. -/
def quadEntropy (a₀ a₁ c₀ c₁ c₁₂ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  a₀ * q 0 + a₁ * q 1 - c₀ * (q 0) ^ 2 - c₁ * (q 1) ^ 2 + c₁₂ * q 0 * q 1

theorem quadEntropy_def (a₀ a₁ c₀ c₁ c₁₂ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    quadEntropy a₀ a₁ c₀ c₁ c₁₂ q =
      a₀ * q 0 + a₁ * q 1 - c₀ * (q 0) ^ 2 - c₁ * (q 1) ^ 2 + c₁₂ * q 0 * q 1 := by
  rw [quadEntropy]

theorem quadEntropy_hasFDerivAt (a₀ a₁ c₀ c₁ c₁₂ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (quadEntropy a₀ a₁ c₀ c₁ c₁₂)
      ((a₀ - 2 * c₀ * q 0 + c₁₂ * q 1) •
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (a₁ - 2 * c₁ * q 1 + c₁₂ * q 0) •
          (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) q := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p0 q := by
    simpa [p0] using p0.hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p1 q := by
    simpa [p1] using p1.hasFDerivAt
  have hS := ((((h0.const_mul a₀).add (h1.const_mul a₁)).sub ((h0.pow 2).const_mul c₀)).sub
    ((h1.pow 2).const_mul c₁)).add ((h0.const_mul c₁₂).mul h1)
  have hS' : HasFDerivAt (quadEntropy a₀ a₁ c₀ c₁ c₁₂) _ q :=
    hS.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
      simp [quadEntropy_def, mul_assoc])
  convert hS' using 1
  ext v; simp [p0, p1]; ring

theorem quadEntropy_contDiff (a₀ a₁ c₀ c₁ c₁₂ : ℝ) :
    ContDiff ℝ 2 (quadEntropy a₀ a₁ c₀ c₁ c₁₂) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hc0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) := by
    simpa [p0] using p0.contDiff (𝕜 := ℝ) (n := 2)
  have hc1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) := by
    simpa [p1] using p1.contDiff (𝕜 := ℝ) (n := 2)
  have hfun : quadEntropy a₀ a₁ c₀ c₁ c₁₂ = fun x : EuclideanSpace ℝ (Fin 2) ↦
      a₀ * x 0 + a₁ * x 1 - c₀ * (x 0) ^ 2 - c₁ * (x 1) ^ 2 + (c₁₂ * x 0) * x 1 := by
    ext x; simp [quadEntropy_def, mul_assoc]
  rw [hfun]
  exact ((((contDiff_const.mul hc0).add (contDiff_const.mul hc1)).sub
    (contDiff_const.mul (hc0.pow 2))).sub (contDiff_const.mul (hc1.pow 2))).add
    ((contDiff_const.mul hc0).mul hc1)

@[simp]
theorem quadEntropy_beta_zero (a₀ a₁ c₀ c₁ c₁₂ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    beta (quadEntropy a₀ a₁ c₀ c₁ c₁₂) 0 q = a₀ - 2 * c₀ * q 0 + c₁₂ * q 1 := by
  rw [beta_def, (quadEntropy_hasFDerivAt a₀ a₁ c₀ c₁ c₁₂ q).fderiv]; simp

@[simp]
theorem quadEntropy_beta_one (a₀ a₁ c₀ c₁ c₁₂ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    beta (quadEntropy a₀ a₁ c₀ c₁ c₁₂) 1 q = a₁ - 2 * c₁ * q 1 + c₁₂ * q 0 := by
  rw [beta_def, (quadEntropy_hasFDerivAt a₀ a₁ c₀ c₁ c₁₂ q).fderiv]; simp

theorem quadEntropy_ruppeinerMetric (a₀ a₁ c₀ c₁ c₁₂ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    ruppeinerMetric (quadEntropy a₀ a₁ c₀ c₁ c₁₂) q =
      Matrix.of ![![2 * c₀, -c₁₂], ![-c₁₂, 2 * c₁]] := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hfd : fderiv ℝ (quadEntropy a₀ a₁ c₀ c₁ c₁₂) = fun x ↦
      (a₀ - 2 * c₀ * x 0 + c₁₂ * x 1) • p0 + (a₁ - 2 * c₁ * x 1 + c₁₂ * x 0) • p1 := by
    ext x v; rw [(quadEntropy_hasFDerivAt a₀ a₁ c₀ c₁ c₁₂ x).fderiv]
  have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p0 q := by
    simpa [p0] using p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) p1 q := by
    simpa [p1] using p1.hasFDerivAt
  have hf0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ a₀ - 2 * c₀ * x 0 + c₁₂ * x 1)
      ((-2 * c₀) • p0 + c₁₂ • p1) q := by
    have hs := ((hp0.const_mul (2 * c₀)).const_sub a₀).add (hp1.const_mul c₁₂)
    have hs' : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ a₀ - 2 * c₀ * x 0 + c₁₂ * x 1)
        (-((2 * c₀) • p0) + c₁₂ • p1) q :=
      hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp [mul_assoc])
    convert hs' using 1; ext v; simp
  have hf1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ a₁ - 2 * c₁ * x 1 + c₁₂ * x 0)
      ((-2 * c₁) • p1 + c₁₂ • p0) q := by
    have hs := ((hp1.const_mul (2 * c₁)).const_sub a₁).add (hp0.const_mul c₁₂)
    have hs' : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ a₁ - 2 * c₁ * x 1 + c₁₂ * x 0)
        (-((2 * c₁) • p1) + c₁₂ • p0) q :=
      hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp [mul_assoc])
    convert hs' using 1; ext v; simp
  have hfd2 : HasFDerivAt (fderiv ℝ (quadEntropy a₀ a₁ c₀ c₁ c₁₂))
      (((-2 * c₀) • p0 + c₁₂ • p1).smulRight p0 + ((-2 * c₁) • p1 + c₁₂ • p0).smulRight p1) q := by
    rw [hfd]; exact (hf0.smul_const p0).add (hf1.smul_const p1)
  ext i j
  rw [ruppeinerMetric_apply, hfd2.fderiv]
  fin_cases i <;> fin_cases j <;> simp [p0, p1, ContinuousLinearMap.smulRight_apply]

/-- Planar trigonometric ellipse/circle parameterization. -/
def trigCurve (a₀ b₀ c₀ a₁ b₁ c₁ s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (a₀ + b₀ * Real.cos s + c₀ * Real.sin s) •
      (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
    (a₁ + b₁ * Real.cos s + c₁ * Real.sin s) •
      (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))

theorem trigCurve_def (a₀ b₀ c₀ a₁ b₁ c₁ s : ℝ) :
    trigCurve a₀ b₀ c₀ a₁ b₁ c₁ s =
      (a₀ + b₀ * Real.cos s + c₀ * Real.sin s) •
          (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        (a₁ + b₁ * Real.cos s + c₁ * Real.sin s) •
          (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
  rw [trigCurve]

@[simp]
theorem trigCurve_apply_zero (a₀ b₀ c₀ a₁ b₁ c₁ s : ℝ) :
    trigCurve a₀ b₀ c₀ a₁ b₁ c₁ s 0 = a₀ + b₀ * Real.cos s + c₀ * Real.sin s := by
  simp [trigCurve_def]

@[simp]
theorem trigCurve_apply_one (a₀ b₀ c₀ a₁ b₁ c₁ s : ℝ) :
    trigCurve a₀ b₀ c₀ a₁ b₁ c₁ s 1 = a₁ + b₁ * Real.cos s + c₁ * Real.sin s := by
  simp [trigCurve_def]

theorem trigCurve_hasDerivAt (a₀ b₀ c₀ a₁ b₁ c₁ s : ℝ) :
    HasDerivAt (trigCurve a₀ b₀ c₀ a₁ b₁ c₁)
      ((-b₀ * Real.sin s + c₀ * Real.cos s) •
          (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        (-b₁ * Real.sin s + c₁ * Real.cos s) •
          (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))) s := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have h0 : HasDerivAt (fun u : ℝ ↦ a₀ + b₀ * Real.cos u + c₀ * Real.sin u)
      (-b₀ * Real.sin s + c₀ * Real.cos s) s := by
    convert (((hasDerivAt_const s a₀).add ((Real.hasDerivAt_cos s).const_mul b₀)).add
      ((Real.hasDerivAt_sin s).const_mul c₀)) using 1; ring
  have h1 : HasDerivAt (fun u : ℝ ↦ a₁ + b₁ * Real.cos u + c₁ * Real.sin u)
      (-b₁ * Real.sin s + c₁ * Real.cos s) s := by
    convert (((hasDerivAt_const s a₁).add ((Real.hasDerivAt_cos s).const_mul b₁)).add
      ((Real.hasDerivAt_sin s).const_mul c₁)) using 1; ring
  have heq : (fun u : ℝ ↦ (a₀ + b₀ * Real.cos u + c₀ * Real.sin u) • e0 +
      (a₁ + b₁ * Real.cos u + c₁ * Real.sin u) • e1) = trigCurve a₀ b₀ c₀ a₁ b₁ c₁ := by
    ext u i; rw [trigCurve_def]
  rw [← heq]
  exact (h0.smul_const e0).add (h1.smul_const e1)

theorem trigCurve_contDeriv (a₀ b₀ c₀ a₁ b₁ c₁ : ℝ) :
    Continuous (deriv (trigCurve a₀ b₀ c₀ a₁ b₁ c₁)) := by
  have hd : deriv (trigCurve a₀ b₀ c₀ a₁ b₁ c₁) = fun s : ℝ ↦
      (-b₀ * Real.sin s + c₀ * Real.cos s) •
          (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) +
        (-b₁ * Real.sin s + c₁ * Real.cos s) •
          (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
    funext s; exact (trigCurve_hasDerivAt a₀ b₀ c₀ a₁ b₁ c₁ s).deriv
  rw [hd]; continuity

end

end

end Papers.arxiv_2605_15653
