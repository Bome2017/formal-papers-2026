module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Ichida, "Minimal speed of unbounded
   traveling wave solutions for a 1D reaction-diffusion equation and their relationship with the
   dynamics at infinity", arXiv:2605.07198v1, https://arxiv.org/abs/2605.07198v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_07198/README.md.
-/

public import PaperLib.Analysis.ODE.Bendixson
public import PaperLib.Dynamics.PlanarPolynomial.PoincareCompactification
public import Papers.arxiv_2605_07198.CompactificationGeometry
public import Papers.arxiv_2605_07198.PlanarODE
public import Papers.arxiv_2605_07198.PoincareChartU1

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Poincaré Chart $\overline{U}_2$ and Directional Blow-Up of $E_6$ (`arXiv:2605.07198v1`)

Formalizes the Poincaré-type compactification dynamics on the local chart $\overline{U}_2$
(and $\overline{V}_2$ by central symmetry), equilibrium classifications ($E_4, E_5, E_6, E_7$) at
infinity, the chart-overlap transition `v1ToU2` ($\overline{V}_1 \to \overline{U}_2$), the
double-zero linearization and directional blow-ups ($\{\bar{\lambda}_1 = 1\}$ and
$\{\bar{\lambda}_2 = \pm 1\}$) around $E_6$, and the non-sinking property of $E_6$ from
Subsections 3.4–3.5 of Yu Ichida's preprint `arXiv:2605.07198v1` under standard Lean axioms.

## Main declarations

* `poincareU2RawField`, `poincareU2Field`, `poincareU2Field_eq_sq_smul_raw`,
  `poincareU2Field_contDiff`, `eval_poincareChartU2_desing`, `hasDerivAt_u2ChartRaw_of_desing`,
  `hasDerivAt_u2Chart_of_desing`, `hasDerivAt_desing_of_u2Chart`: chart $\overline{U}_2$ vector
  fields and orbit pullbacks.
* `u2Equilibrium4`, `u2Equilibrium5`, `u2Equilibrium6`, `u2Equilibrium7`,
  `mul_asympSlopeMinus_eq_inv_asympSlopePlus`, `mul_asympSlopePlus_eq_inv_asympSlopeMinus`,
  `poincareU2Field_eq_zero_at_inf_iff`, `poincareU2Field_inf_equilibria_cases`: equilibria at
  infinity on $\{\lambda_1 = 0\}$ in $\overline{U}_2$ across the three wave-speed regimes.
* `v1ToU2`, `v1ToU2_preserves_plane_coords`, `v1ToU2_equilibria`, `hasDerivAt_v1ToU2`: chart
  overlap between $\overline{V}_1$ and $\overline{U}_2$ identifying $E_{2,1,3}$ with $E_{4,5,7}$.
* `hasFDerivAt_poincareU2Field_E6`, `blowupU2Lambda1Field`, `blowupU2Lambda2PosField`,
  `blowupU2Lambda2NegField`, `eval_zBlowupSubst_poincareChartU2`,
  `eval_wBlowupSubst_poincareChartU2`, `blowupU2Lambda2Pos_origin_localManifolds`,
  `blowupU2Lambda2Neg_origin_localManifolds`: double-zero linearization at $E_6$ and directional
  blow-up charts (`\label{eq:UBTW-dyn17}`–`\label{eq:UBTW-dyn20}`).
* `poincareU2Field_snd_on_lambda2_zero`, `poincareU2Field_snd_pos_on_lambda2_zero`,
  `poincareU2Field_fst_pos_of_pos_ge`, `poincareU2Field_fst_pos_of_pos_nonneg`,
  `not_tendsto_E6_of_u2_orbit_nonneg`, `not_tendsto_E6_of_u2_orbit`: non-sinking theorems at
  $E_6$.
* `sourceBlowupLambda1DerivErratum_witness`, `sourceBlowupLambda2NegEqErratum_witness`: witnesses
  for source discrepancies in Subsections 3.4.1–3.4.2.

## Source correspondence

Corresponds to `arXiv-ichidayu.tex`, Subsection 3.4
(`\label{sub:UBTW-dyn4}`, `\label{eq:UBTW-dyn15}`–`\label{eq:UBTW-dyn20}`) and the non-sinking
property of $E_6$ in Subsection 3.5.

## Formalization Notes

1. In Subsection 3.4.1, "$d\lambda_2/d\tau > 0$ on $\{r = 0\}$" is a slip for
   "$d\bar{\lambda}_2/d\eta > 0$ on $\{r = 0\}$" (`sourceBlowupLambda1DerivErratum_witness`).
2. In Subsection 3.4.2, $\lambda_2 = r$ before the $\{\bar{\lambda}_2 = -1\}$ blow-up system is a
   typo for $\lambda_2 = -r$, and the origin is the unique equilibrium only on $\{r = 0\}$ (or
   $\{r \ge 0\}$ when $c < 2/\sqrt{s}$); for $c \ge 2/\sqrt{s}$, additional equilibria occur in
   $\{r > 0\}$ (`sourceBlowupLambda2NegEqErratum_witness`).
-/

public section

open Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2605_07198

private lemma fderiv_fst_at (p : ℝ × ℝ) :
    HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst

private lemma fderiv_snd_at (p : ℝ × ℝ) :
    HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd

private lemma continuous_mvEval_fin2 (P : MvPolynomial (Fin 2) ℝ) (w : ℝ) :
    Continuous (fun z : ℝ ↦ MvPolynomial.eval ![w, z] P) := by
  have heq : (fun z : ℝ ↦ MvPolynomial.eval ![w, z] P) =
      fun z ↦ ∑ m ∈ P.support, P.coeff m * (w ^ m 0 * z ^ m 1) := by
    ext z; simp [MvPolynomial.eval_eq', Fin.prod_univ_two]
  rw [heq]; fun_prop

private lemma eq_of_eq_nonzero_real {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z : ℝ, z ≠ 0 → f z = g z) (z : ℝ) : f z = g z := by
  by_cases hz : z = 0
  · subst hz; let u : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
    have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hfu : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f 0)) := hf.continuousAt.tendsto.comp hu
    have hgu : Tendsto (fun n ↦ g (u n)) atTop (𝓝 (g 0)) := hg.continuousAt.tendsto.comp hu
    have heq : (fun n ↦ f (u n)) = (fun n ↦ g (u n)) := funext fun n ↦ h (u n) (by positivity)
    rw [heq] at hfu; exact tendsto_nhds_unique hfu hgu
  · exact h z hz

/-! ### 1. Vector Fields, Pullbacks, and Equilibria at Infinity in Chart $\overline{U}_2$ -/

section ChartU2FieldsAndEquilibria

/-- Unrescaled `U_2` vector field in `(λ₁, λ₂)` coordinates under parameter `s̃`. -/
noncomputable def poincareU2RawField (c s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (c * p.1 + c * s * p.1⁻¹ * p.2 ^ 2 + p.1⁻¹ * p.2 ^ 3,
    1 + s * p.1 ^ (-2 : ℤ) * p.2 ^ 2 + c * p.2 + c * s * p.1 ^ (-2 : ℤ) * p.2 ^ 3 +
      p.1 ^ (-2 : ℤ) * p.2 ^ 4)

theorem poincareU2RawField_def (c s : ℝ) (p : ℝ × ℝ) : poincareU2RawField c s p =
    (c * p.1 + c * s * p.1⁻¹ * p.2 ^ 2 + p.1⁻¹ * p.2 ^ 3, 1 + s * p.1 ^ (-2 : ℤ) * p.2 ^ 2 +
      c * p.2 + c * s * p.1 ^ (-2 : ℤ) * p.2 ^ 3 + p.1 ^ (-2 : ℤ) * p.2 ^ 4) := (rfl)

@[simp, grind =] theorem poincareU2RawField_fst (c s : ℝ) (p : ℝ × ℝ) :
    (poincareU2RawField c s p).1 = c * p.1 + c * s * p.1⁻¹ * p.2 ^ 2 + p.1⁻¹ * p.2 ^ 3 := (rfl)

@[simp, grind =] theorem poincareU2RawField_snd (c s : ℝ) (p : ℝ × ℝ) :
    (poincareU2RawField c s p).2 = 1 + s * p.1 ^ (-2 : ℤ) * p.2 ^ 2 + c * p.2 +
      c * s * p.1 ^ (-2 : ℤ) * p.2 ^ 3 + p.1 ^ (-2 : ℤ) * p.2 ^ 4 := (rfl)

/-- Desingularized `\overline{U}_2` vector field in `(λ₁, λ₂)` coordinates under
`dτ / ds̃ = λ₁⁻²`. -/
def poincareU2Field (c s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (c * p.1 ^ 3 + c * s * p.1 * p.2 ^ 2 + p.1 * p.2 ^ 3,
    p.1 ^ 2 + s * p.2 ^ 2 + c * p.1 ^ 2 * p.2 + c * s * p.2 ^ 3 + p.2 ^ 4)

theorem poincareU2Field_def (c s : ℝ) (p : ℝ × ℝ) : poincareU2Field c s p =
    (c * p.1 ^ 3 + c * s * p.1 * p.2 ^ 2 + p.1 * p.2 ^ 3,
      p.1 ^ 2 + s * p.2 ^ 2 + c * p.1 ^ 2 * p.2 + c * s * p.2 ^ 3 + p.2 ^ 4) := (rfl)

@[simp, grind =] theorem poincareU2Field_fst (c s : ℝ) (p : ℝ × ℝ) :
    (poincareU2Field c s p).1 = c * p.1 ^ 3 + c * s * p.1 * p.2 ^ 2 + p.1 * p.2 ^ 3 := (rfl)

@[simp, grind =] theorem poincareU2Field_snd (c s : ℝ) (p : ℝ × ℝ) :
    (poincareU2Field c s p).2 =
      p.1 ^ 2 + s * p.2 ^ 2 + c * p.1 ^ 2 * p.2 + c * s * p.2 ^ 3 + p.2 ^ 4 := (rfl)

/-- Time-rescaling relation `poincareU2Field c s p = p.1 ^ 2 • poincareU2RawField c s p` off
`{λ₁ = 0}`. -/
theorem poincareU2Field_eq_sq_smul_raw (c s : ℝ) {p : ℝ × ℝ} (hp : p.1 ≠ 0) :
    poincareU2Field c s p = p.1 ^ 2 • poincareU2RawField c s p := by
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, poincareU2Field_fst,
    poincareU2Field_snd, poincareU2RawField_fst, poincareU2RawField_snd, _root_.zpow_neg] <;>
    field_simp [hp]

/-- Smoothness (`C^∞`) of the desingularized `\overline{U}_2` vector field `poincareU2Field`. -/
theorem poincareU2Field_contDiff (c s : ℝ) : ContDiff ℝ ⊤ (poincareU2Field c s) := by
  refine ContDiff.prodMk ?_ ?_
  · exact ((contDiff_const.mul (contDiff_fst.pow 3)).add
      ((contDiff_const.mul contDiff_fst).mul (contDiff_snd.pow 2))).add
      (contDiff_fst.mul (contDiff_snd.pow 3))
  · exact ((((contDiff_fst.pow 2).add (contDiff_const.mul (contDiff_snd.pow 2))).add
      ((contDiff_const.mul (contDiff_fst.pow 2)).mul contDiff_snd)).add
      (contDiff_const.mul (contDiff_snd.pow 3))).add (contDiff_snd.pow 4)

/-- Polynomial connection to `MvPolynomial.poincareChartU2` (in `(w, z) = (λ₂, λ₁)` order). -/
theorem eval_poincareChartU2_desing (c s : ℝ) (p : ℝ × ℝ) :
    (MvPolynomial.eval ![p.2, p.1]
        (MvPolynomial.poincareChartU2 3 (desingPolyP s) (desingPolyQ c s)).2,
      MvPolynomial.eval ![p.2, p.1]
        (MvPolynomial.poincareChartU2 3 (desingPolyP s) (desingPolyQ c s)).1) =
      poincareU2Field c s p := by
  let w := p.2
  have h1 : ∀ z : ℝ, MvPolynomial.eval ![w, z]
      (MvPolynomial.poincareChartU2 3 (desingPolyP s) (desingPolyQ c s)).2 =
      (poincareU2Field c s (z, w)).1 :=
    eq_of_eq_nonzero_real (continuous_mvEval_fin2 _ w)
      (by simp only [poincareU2Field_fst]; fun_prop) fun z hz ↦ by
        simp only [MvPolynomial.poincareChartU2_snd, map_neg, map_mul, MvPolynomial.eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.eval_homogU2_of_totalDegree_le
            (totalDegree_desingPolyQ_le c s) w hz, eval_desingPolyQ, poincareU2Field_fst]
        field_simp [hz]; ring
  have h2 : ∀ z : ℝ, MvPolynomial.eval ![w, z]
      (MvPolynomial.poincareChartU2 3 (desingPolyP s) (desingPolyQ c s)).1 =
      (poincareU2Field c s (z, w)).2 :=
    eq_of_eq_nonzero_real (continuous_mvEval_fin2 _ w)
      (by simp only [poincareU2Field_snd]; fun_prop) fun z hz ↦ by
        simp only [MvPolynomial.poincareChartU2_fst, map_sub, map_mul, MvPolynomial.eval_X,
          Matrix.cons_val_zero,
          MvPolynomial.eval_homogU2_of_totalDegree_le (totalDegree_desingPolyP_le s) w hz,
          MvPolynomial.eval_homogU2_of_totalDegree_le (totalDegree_desingPolyQ_le c s) w hz,
          eval_desingPolyP, eval_desingPolyQ, poincareU2Field_snd]
        field_simp [hz]; ring
  exact Prod.ext (h1 p.1) (h2 p.1)

/-- Forward `U_2` pullback in parameter `s̃`. -/
theorem hasDerivAt_u2ChartRaw_of_desing {c s : ℝ} {φ ψ : ℝ → ℝ} {t : ℝ}
    (hφ : HasDerivAt φ (desingField c s (φ t, ψ t)).1 t)
    (hψ : HasDerivAt ψ (desingField c s (φ t, ψ t)).2 t) (hψ_ne : ψ t ≠ 0) :
    HasDerivAt (fun u ↦ (1 / ψ u, φ u / ψ u))
      (poincareU2RawField c s (1 / ψ t, φ t / ψ t)) t :=
  (((hasDerivAt_const t (1 : ℝ)).div hψ hψ_ne).congr_deriv (by
    simp only [desingField_snd, poincareU2RawField_fst]; field_simp [hψ_ne]; ring)).prodMk
    ((hφ.div hψ hψ_ne).congr_deriv (by
      simp only [desingField_fst, desingField_snd, poincareU2RawField_snd, _root_.zpow_neg]
      field_simp [hψ_ne]; ring))

/-- Forward `U_2` pullback under time reparametrization `ds̃ / dτ = λ₁²`. -/
theorem hasDerivAt_u2Chart_of_desing {c s : ℝ} {φ ψ sMap : ℝ → ℝ} {τ : ℝ}
    (hφ : HasDerivAt φ (desingField c s (φ (sMap τ), ψ (sMap τ))).1 (sMap τ))
    (hψ : HasDerivAt ψ (desingField c s (φ (sMap τ), ψ (sMap τ))).2 (sMap τ))
    (hsMap : HasDerivAt sMap ((1 / ψ (sMap τ)) ^ 2) τ) (hψ_ne : ψ (sMap τ) ≠ 0) :
    HasDerivAt (fun u ↦ (1 / ψ (sMap u), φ (sMap u) / ψ (sMap u)))
      (poincareU2Field c s (1 / ψ (sMap τ), φ (sMap τ) / ψ (sMap τ))) τ :=
  (((hasDerivAt_const τ (1 : ℝ)).div (hψ.comp τ hsMap) hψ_ne).congr_deriv (by
    simp only [Function.comp_apply, desingField_snd, poincareU2Field_fst]
    field_simp [hψ_ne]; ring)).prodMk
    (((hφ.comp τ hsMap).div (hψ.comp τ hsMap) hψ_ne).congr_deriv (by
      simp only [Function.comp_apply, desingField_fst, desingField_snd, poincareU2Field_snd]
      field_simp [hψ_ne]; ring))

/-- Backward `U_2` pullback from `poincareU2Field` to `desingField`. -/
theorem hasDerivAt_desing_of_u2Chart {c s : ℝ} {lam1 lam2 : ℝ → ℝ} {τ : ℝ}
    (h1 : HasDerivAt lam1 (poincareU2Field c s (lam1 τ, lam2 τ)).1 τ)
    (h2 : HasDerivAt lam2 (poincareU2Field c s (lam1 τ, lam2 τ)).2 τ) (h1_ne : lam1 τ ≠ 0) :
    HasDerivAt (fun u ↦ (lam2 u / lam1 u, 1 / lam1 u))
      (lam1 τ ^ 2 • desingField c s (lam2 τ / lam1 τ, 1 / lam1 τ)) τ :=
  ((h2.div h1 h1_ne).congr_deriv (by
    simp only [Prod.smul_fst, smul_eq_mul, poincareU2Field_fst, poincareU2Field_snd,
      desingField_fst]; field_simp [h1_ne]; ring)).prodMk
    (((hasDerivAt_const τ (1 : ℝ)).div h1 h1_ne).congr_deriv (by
      simp only [Prod.smul_snd, smul_eq_mul, poincareU2Field_fst, desingField_snd]
      field_simp [h1_ne]; ring))

/-- Equilibrium `E_4 = (0, s M_-)` on `{λ₁ = 0}` in chart `\overline{U}_2`. -/
noncomputable def u2Equilibrium4 (c s : ℝ) : ℝ × ℝ := (0, s * asympSlopeMinus c s)

/-- Equilibrium `E_5 = (0, s M_+)` on `{λ₁ = 0}` in chart `\overline{U}_2`. -/
noncomputable def u2Equilibrium5 (c s : ℝ) : ℝ × ℝ := (0, s * asympSlopePlus c s)

/-- Origin equilibrium `E_6 = (0, 0)` on `{λ₁ = 0}` in chart `\overline{U}_2`. -/
def u2Equilibrium6 : ℝ × ℝ := (0, 0)

/-- Degenerate equilibrium `E_7 = (0, -√s)` on `{λ₁ = 0}` in chart `\overline{U}_2` at
critical speed `c = c_*`. -/
noncomputable def u2Equilibrium7 (s : ℝ) : ℝ × ℝ := (0, -Real.sqrt s)

theorem u2Equilibrium4_def (c s : ℝ) : u2Equilibrium4 c s = (0, s * asympSlopeMinus c s) := (rfl)

theorem u2Equilibrium5_def (c s : ℝ) : u2Equilibrium5 c s = (0, s * asympSlopePlus c s) := (rfl)

theorem u2Equilibrium6_def : u2Equilibrium6 = (0, 0) := (rfl)

theorem u2Equilibrium7_def (s : ℝ) : u2Equilibrium7 s = (0, -Real.sqrt s) := (rfl)

/-- Reciprocal slope identity `s M_- = 1 / M_+` for `0 < s` and `criticalSpeed s ≤ c`. -/
theorem mul_asympSlopeMinus_eq_inv_asympSlopePlus {c s : ℝ} (hs : 0 < s)
    (hc : criticalSpeed s ≤ c) : s * asympSlopeMinus c s = 1 / asympSlopePlus c s := by
  have hsmul : s * (asympSlopePlus c s * asympSlopeMinus c s) = 1 := by
    rw [asympSlopePlus_mul_asympSlopeMinus hs hc]; field_simp [hs.ne']
  field_simp [(asympSlopePlus_neg hs hc).ne]; linear_combination hsmul

/-- Reciprocal slope identity `s M_+ = 1 / M_-` for `0 < s` and `criticalSpeed s ≤ c`. -/
theorem mul_asympSlopePlus_eq_inv_asympSlopeMinus {c s : ℝ} (hs : 0 < s)
    (hc : criticalSpeed s ≤ c) : s * asympSlopePlus c s = 1 / asympSlopeMinus c s := by
  have hsmul : s * (asympSlopePlus c s * asympSlopeMinus c s) = 1 := by
    rw [asympSlopePlus_mul_asympSlopeMinus hs hc]; field_simp [hs.ne']
  field_simp [(asympSlopeMinus_neg hs hc).ne]; linear_combination hsmul

/-- Equilibrium condition on `{λ₁ = 0}` in chart `\overline{U}_2`. -/
theorem poincareU2Field_eq_zero_at_inf_iff {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (lam2 : ℝ) :
    poincareU2Field c s (0, lam2) = (0, 0) ↔ lam2 = 0 ∨ (criticalSpeed s ≤ c ∧
      (lam2 = s * asympSlopeMinus c s ∨ lam2 = s * asympSlopePlus c s)) := by
  have heq : (poincareU2Field c s (0, lam2) = (0, 0)) ↔
      lam2 ^ 2 * (s + c * s * lam2 + lam2 ^ 2) = 0 := by
    rw [Prod.ext_iff, poincareU2Field_fst, poincareU2Field_snd]
    exact ⟨fun ⟨_, h2⟩ ↦ by linear_combination h2, fun h2 ↦ ⟨by ring, by linear_combination h2⟩⟩
  rw [heq, mul_eq_zero, sq_eq_zero_iff]
  constructor
  · rintro (rfl | hq)
    · exact Or.inl rfl
    · right
      have hcomp : (lam2 + c * s / 2) ^ 2 = (c ^ 2 * s ^ 2 - 4 * s) / 4 := by
        linear_combination hq
      have hdisc_nn : 0 ≤ c ^ 2 * s ^ 2 - 4 * s := by linarith [sq_nonneg (lam2 + c * s / 2)]
      have hcrit : criticalSpeed s ≤ c := by
        by_contra hlt; rw [not_le] at hlt; linarith [(discriminant_neg_iff hc hs).mpr hlt]
      have hsmul : s ^ 2 * (asympSlopePlus c s * asympSlopeMinus c s) = s := by
        rw [asympSlopePlus_mul_asympSlopeMinus hs hcrit]; field_simp [hs.ne']
      rcases mul_eq_zero.mp (by
        linear_combination hq - (s * lam2) * asympSlopePlus_add_asympSlopeMinus (c := c) hs +
          hsmul : (lam2 - s * asympSlopeMinus c s) * (lam2 - s * asympSlopePlus c s) = 0) with
        h1 | h2
      · exact ⟨hcrit, Or.inl (sub_eq_zero.mp h1)⟩
      · exact ⟨hcrit, Or.inr (sub_eq_zero.mp h2)⟩
  · rintro (rfl | ⟨hcrit, rfl | rfl⟩)
    · exact Or.inl rfl
    · right; linear_combination s * asympSlopeMinus_sq_eq hs hcrit
    · right; linear_combination s * asympSlopePlus_sq_eq hs hcrit

/-- Three-regime equilibrium classification at infinity in `\overline{U}_2`. -/
theorem poincareU2Field_inf_equilibria_cases {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    (criticalSpeed s < c →
      u2Equilibrium4 c s ≠ u2Equilibrium5 c s ∧ u2Equilibrium4 c s ≠ u2Equilibrium6 ∧
      u2Equilibrium5 c s ≠ u2Equilibrium6 ∧ ∀ p : ℝ × ℝ, p.1 = 0 →
        (poincareU2Field c s p = (0, 0) ↔
          p = u2Equilibrium4 c s ∨ p = u2Equilibrium5 c s ∨ p = u2Equilibrium6)) ∧
    (c = criticalSpeed s → u2Equilibrium7 s ≠ u2Equilibrium6 ∧ ∀ p : ℝ × ℝ, p.1 = 0 →
      (poincareU2Field c s p = (0, 0) ↔ p = u2Equilibrium7 s ∨ p = u2Equilibrium6)) ∧
    (c < criticalSpeed s →
      ∀ p : ℝ × ℝ, p.1 = 0 → (poincareU2Field c s p = (0, 0) ↔ p = u2Equilibrium6)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hgt
    refine ⟨fun heq ↦ (mul_lt_mul_of_pos_left (asympSlopeMinus_lt_asympSlopePlus hs hgt) hs).ne
        (congrArg Prod.snd heq),
      fun heq ↦ (mul_neg_of_pos_of_neg hs (asympSlopeMinus_neg hs hgt.le)).ne
        (congrArg Prod.snd heq),
      fun heq ↦ (mul_neg_of_pos_of_neg hs (asympSlopePlus_neg hs hgt.le)).ne
        (congrArg Prod.snd heq), fun ⟨p1, p2⟩ hp1 ↦ ?_⟩
    dsimp only at hp1; subst hp1; rw [poincareU2Field_eq_zero_at_inf_iff hc hs p2]
    simp only [u2Equilibrium4_def, u2Equilibrium5_def, u2Equilibrium6_def, Prod.ext_iff,
      true_and, hgt.le]; tauto
  · rintro rfl
    refine ⟨fun heq ↦ (neg_lt_zero.mpr (Real.sqrt_pos.mpr hs)).ne (congrArg Prod.snd heq),
      fun ⟨p1, p2⟩ hp1 ↦ ?_⟩
    dsimp only at hp1; subst hp1
    rw [poincareU2Field_eq_zero_at_inf_iff (criticalSpeed_pos hs) hs p2,
      asympSlopeMinus_eq_at_critical hs, asympSlopePlus_eq_at_critical hs]
    have hmul : s * (-1 / Real.sqrt s) = -Real.sqrt s := by
      field_simp [(Real.sqrt_pos.mpr hs).ne']; linear_combination Real.sq_sqrt hs.le
    simp only [le_refl, true_and, or_self, hmul, u2Equilibrium7_def, u2Equilibrium6_def,
      Prod.ext_iff]; tauto
  · intro hlt ⟨p1, p2⟩ hp1; dsimp only at hp1; subst hp1
    rw [poincareU2Field_eq_zero_at_inf_iff hc hs p2]
    simp only [u2Equilibrium6_def, Prod.ext_iff, true_and]
    exact ⟨fun h ↦ by rcases h with rfl | ⟨hcrit, _⟩ <;> [exact rfl; linarith],
      fun h ↦ Or.inl h⟩

end ChartU2FieldsAndEquilibria

/-! ### 2. Chart Overlap $\overline{V}_1 \to \overline{U}_2$ and Linearization at $E_6$ -/

section ChartOverlapAndE6

/-- Chart-overlap transition `v1ToU2 (λ₁, λ₂) = (-λ₁ / λ₂, 1 / λ₂)` between `\overline{V}_1`
and `\overline{U}_2`. -/
noncomputable def v1ToU2 (p : ℝ × ℝ) : ℝ × ℝ := (-p.1 / p.2, 1 / p.2)

theorem v1ToU2_def (p : ℝ × ℝ) : v1ToU2 p = (-p.1 / p.2, 1 / p.2) := (rfl)

@[simp, grind =] theorem v1ToU2_fst (p : ℝ × ℝ) : (v1ToU2 p).1 = -p.1 / p.2 := (rfl)

@[simp, grind =] theorem v1ToU2_snd (p : ℝ × ℝ) : (v1ToU2 p).2 = 1 / p.2 := (rfl)

/-- `v1ToU2` preserves the underlying `(φ, ψ)` plane coordinates on the overlap
`{λ₁ ≠ 0, λ₂ ≠ 0}`. -/
theorem v1ToU2_preserves_plane_coords {p : ℝ × ℝ} (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) :
    ((v1ToU2 p).2 / (v1ToU2 p).1, 1 / (v1ToU2 p).1) = (-1 / p.1, -p.2 / p.1) := by
  ext <;> simp only [v1ToU2_fst, v1ToU2_snd] <;> field_simp [h1, h2]

/-- Equilibrium identification `E_2 ↦ E_4`, `E_1 ↦ E_5`, and `E_3 ↦ E_7` under `v1ToU2`. -/
theorem v1ToU2_equilibria {c s : ℝ} (hs : 0 < s) (hc : criticalSpeed s ≤ c) :
    v1ToU2 (u1Equilibrium2 c s) = u2Equilibrium4 c s ∧
    v1ToU2 (u1Equilibrium1 c s) = u2Equilibrium5 c s ∧
    v1ToU2 (u1Equilibrium3 s) = u2Equilibrium7 s := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [v1ToU2_fst, v1ToU2_snd, u1Equilibrium2_def, u2Equilibrium4_def,
      mul_asympSlopeMinus_eq_inv_asympSlopePlus hs hc]
  · ext <;> simp [v1ToU2_fst, v1ToU2_snd, u1Equilibrium1_def, u2Equilibrium5_def,
      mul_asympSlopePlus_eq_inv_asympSlopeMinus hs hc]
  · ext <;> [simp [v1ToU2_fst, u1Equilibrium3_def, u2Equilibrium7_def];
      (simp only [v1ToU2_snd, u1Equilibrium3_def, u2Equilibrium7_def]
       field_simp [(Real.sqrt_pos.mpr hs).ne'])]

/-- Orbit transport along the chart overlap `v1ToU2` from `poincareU1Field` to
`poincareU2Field`. -/
theorem hasDerivAt_v1ToU2 {c s : ℝ} {lam1 lam2 : ℝ → ℝ} {τ : ℝ}
    (h1 : HasDerivAt lam1 (poincareU1Field c s (lam1 τ, lam2 τ)).1 τ)
    (h2 : HasDerivAt lam2 (poincareU1Field c s (lam1 τ, lam2 τ)).2 τ) (h2_ne : lam2 τ ≠ 0) :
    HasDerivAt (fun u ↦ v1ToU2 (lam1 u, lam2 u))
      (lam2 τ ^ 2 • poincareU2Field c s (v1ToU2 (lam1 τ, lam2 τ))) τ :=
  ((h1.neg.div h2 h2_ne).congr_deriv (by
    simp only [Pi.neg_apply, Prod.smul_fst, smul_eq_mul, poincareU1Field_fst,
      poincareU1Field_snd, v1ToU2_fst, v1ToU2_snd, poincareU2Field_fst]
    field_simp [h2_ne]; ring)).prodMk
    (((hasDerivAt_const τ (1 : ℝ)).div h2 h2_ne).congr_deriv (by
      simp only [Prod.smul_snd, smul_eq_mul, poincareU1Field_snd, v1ToU2_fst, v1ToU2_snd,
        poincareU2Field_snd]; field_simp [h2_ne]; ring))

/-- Double-zero linearization of `poincareU2Field` at `E_6 = (0, 0)`. -/
theorem hasFDerivAt_poincareU2Field_E6 (c s : ℝ) :
    HasFDerivAt (poincareU2Field c s) (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) u2Equilibrium6 := by
  rw [u2Equilibrium6_def]
  let fx := fderiv_fst_at (0, 0); let fy := fderiv_snd_at (0, 0)
  have h1 : HasFDerivAt
      (fun p : ℝ × ℝ ↦ c * p.1 ^ 3 + c * s * p.1 * p.2 ^ 2 + p.1 * p.2 ^ 3)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) :=
    ((((fx.pow 3).const_mul c).add ((fx.const_mul (c * s)).mul (fy.pow 2))).add
      (fx.mul (fy.pow 3))).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
  have h2 : HasFDerivAt
      (fun p : ℝ × ℝ ↦ p.1 ^ 2 + s * p.2 ^ 2 + c * p.1 ^ 2 * p.2 + c * s * p.2 ^ 3 + p.2 ^ 4)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) :=
    ((((((fx.pow 2).add ((fy.pow 2).const_mul s)).add
      (((fx.pow 2).const_mul c).mul fy)).add ((fy.pow 3).const_mul (c * s))).add
      (fy.pow 4))).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
  exact h1.prodMk h2

end ChartOverlapAndE6

/-! ### 3. Directional Blow-Up of $E_6$ and Non-Sinking Property -/

section BlowupAndNonSinking

/-- Directional blow-up vector field on chart `{λ̄₁ = 1}` (`λ₁ = r, λ₂ = r b₂, dη / dτ = r`). -/
def blowupU2Lambda1Field (c s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (c * p.1 ^ 2 + c * s * p.1 ^ 2 * p.2 ^ 2 + p.1 ^ 3 * p.2 ^ 3, 1 + s * p.2 ^ 2)

theorem blowupU2Lambda1Field_def (c s : ℝ) (p : ℝ × ℝ) : blowupU2Lambda1Field c s p =
    (c * p.1 ^ 2 + c * s * p.1 ^ 2 * p.2 ^ 2 + p.1 ^ 3 * p.2 ^ 3, 1 + s * p.2 ^ 2) := (rfl)

@[simp, grind =] theorem blowupU2Lambda1Field_fst (c s : ℝ) (p : ℝ × ℝ) :
    (blowupU2Lambda1Field c s p).1 =
      c * p.1 ^ 2 + c * s * p.1 ^ 2 * p.2 ^ 2 + p.1 ^ 3 * p.2 ^ 3 := (rfl)

@[simp, grind =] theorem blowupU2Lambda1Field_snd (c s : ℝ) (p : ℝ × ℝ) :
    (blowupU2Lambda1Field c s p).2 = 1 + s * p.2 ^ 2 := (rfl)

/-- Polynomial connection to `MvPolynomial.zBlowupSubst` for the `{λ̄₁ = 1}` blow-up chart. -/
theorem eval_zBlowupSubst_poincareChartU2 (c s r b2 : ℝ) :
    let U2 := MvPolynomial.poincareChartU2 3 (desingPolyP s) (desingPolyQ c s)
    MvPolynomial.eval ![b2, r] (MvPolynomial.zBlowupSubst U2.2) =
      r * (blowupU2Lambda1Field c s (r, b2)).1 := by
  dsimp only; rw [MvPolynomial.eval_zBlowupSubst]
  have hev := congrArg Prod.fst (eval_poincareChartU2_desing c s (r, b2 * r))
  dsimp only at hev; rw [hev]; simp only [poincareU2Field_fst, blowupU2Lambda1Field_fst]; ring

/-- Forward pullback from `poincareU2Field` to `blowupU2Lambda1Field`. -/
theorem hasDerivAt_blowupU2Lambda1_of_u2Chart {c s : ℝ} {lam1 lam2 τmap : ℝ → ℝ} {η : ℝ}
    (h1 : HasDerivAt lam1 (poincareU2Field c s (lam1 (τmap η), lam2 (τmap η))).1 (τmap η))
    (h2 : HasDerivAt lam2 (poincareU2Field c s (lam1 (τmap η), lam2 (τmap η))).2 (τmap η))
    (hτ : HasDerivAt τmap (1 / lam1 (τmap η)) η) (h1_ne : lam1 (τmap η) ≠ 0) :
    HasDerivAt (fun u ↦ (lam1 (τmap u), lam2 (τmap u) / lam1 (τmap u)))
      (blowupU2Lambda1Field c s (lam1 (τmap η), lam2 (τmap η) / lam1 (τmap η))) η :=
  ((h1.comp η hτ).congr_deriv (by
    simp only [poincareU2Field_fst, blowupU2Lambda1Field_fst]; field_simp [h1_ne])).prodMk
    (((h2.div h1 h1_ne).comp η hτ).congr_deriv (by
      simp only [poincareU2Field_fst, poincareU2Field_snd, blowupU2Lambda1Field_snd]
      field_simp [h1_ne]; ring))

/-- Backward pullback from `blowupU2Lambda1Field` to `poincareU2Field`. -/
theorem hasDerivAt_u2Chart_of_blowupU2Lambda1 {c s : ℝ} {r b2 ηmap : ℝ → ℝ} {τ : ℝ}
    (hr : HasDerivAt r (blowupU2Lambda1Field c s (r (ηmap τ), b2 (ηmap τ))).1 (ηmap τ))
    (hb : HasDerivAt b2 (blowupU2Lambda1Field c s (r (ηmap τ), b2 (ηmap τ))).2 (ηmap τ))
    (hη : HasDerivAt ηmap (r (ηmap τ)) τ) :
    HasDerivAt (fun u ↦ (r (ηmap u), r (ηmap u) * b2 (ηmap u)))
      (poincareU2Field c s (r (ηmap τ), r (ηmap τ) * b2 (ηmap τ))) τ :=
  ((hr.comp τ hη).congr_deriv (by
    simp only [blowupU2Lambda1Field_fst, poincareU2Field_fst]; ring)).prodMk
    (((hr.mul hb).comp τ hη).congr_deriv (by
      simp only [blowupU2Lambda1Field_fst, blowupU2Lambda1Field_snd, poincareU2Field_snd]; ring))

/-- Absence of equilibria in the `{λ̄₁ = 1}` blow-up chart for `0 ≤ s`. -/
theorem blowupU2Lambda1Field_no_equilibria {c s : ℝ} (hs : 0 ≤ s) (p : ℝ × ℝ) :
    blowupU2Lambda1Field c s p ≠ (0, 0) := by
  intro heq; have h2 : 1 + s * p.2 ^ 2 = 0 := congrArg Prod.snd heq; nlinarith [sq_nonneg p.2]

/-- Positivity of `db̄₂ / dη = 1 + s b₂² ≥ 1 > 0` along `{r = 0}` in chart `{λ̄₁ = 1}`. -/
theorem blowupU2Lambda1Field_snd_pos_at_r_zero {c s : ℝ} (hs : 0 ≤ s) (b2 : ℝ) :
    1 ≤ (blowupU2Lambda1Field c s (0, b2)).2 ∧ 0 < (blowupU2Lambda1Field c s (0, b2)).2 := by
  rw [blowupU2Lambda1Field_snd]; have hnn := mul_nonneg hs (sq_nonneg b2)
  exact ⟨by linarith, by linarith⟩

/-- Witness that on `{r = 0}`, the unrescaled `Ū_2` component `(poincareU2Field c s (0, 0)).2`
vanishes whereas the blown-up coordinate derivative `(blowupU2Lambda1Field c s (0, b2)).2` is
strictly positive. -/
theorem sourceBlowupLambda1DerivErratum_witness (c : ℝ) {s : ℝ} (hs : 0 < s) (b2 : ℝ) :
    (poincareU2Field c s (0, 0)).2 = 0 ∧ 0 < (blowupU2Lambda1Field c s (0, b2)).2 :=
  ⟨by simp, (blowupU2Lambda1Field_snd_pos_at_r_zero hs.le b2).2⟩

/-- Directional blow-up vector field on chart `{λ̄₂ = 1}` (`λ₁ = r b₁, λ₂ = r, dη / dτ = r`). -/
def blowupU2Lambda2PosField (c s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * p.2 ^ 2 + s * p.1 + c * p.1 ^ 2 * p.2 ^ 2 + c * s * p.1 ^ 2 + p.1 ^ 3,
    -p.2 ^ 3 - s * p.2)

theorem blowupU2Lambda2PosField_def (c s : ℝ) (p : ℝ × ℝ) : blowupU2Lambda2PosField c s p =
    (p.1 * p.2 ^ 2 + s * p.1 + c * p.1 ^ 2 * p.2 ^ 2 + c * s * p.1 ^ 2 + p.1 ^ 3,
      -p.2 ^ 3 - s * p.2) := (rfl)

@[simp, grind =] theorem blowupU2Lambda2PosField_fst (c s : ℝ) (p : ℝ × ℝ) :
    (blowupU2Lambda2PosField c s p).1 =
      p.1 * p.2 ^ 2 + s * p.1 + c * p.1 ^ 2 * p.2 ^ 2 + c * s * p.1 ^ 2 + p.1 ^ 3 := (rfl)

@[simp, grind =] theorem blowupU2Lambda2PosField_snd (c s : ℝ) (p : ℝ × ℝ) :
    (blowupU2Lambda2PosField c s p).2 = -p.2 ^ 3 - s * p.2 := (rfl)

/-- Smoothness (`C^∞`) of the `{λ̄₂ = 1}` blow-up vector field `blowupU2Lambda2PosField`. -/
theorem blowupU2Lambda2PosField_contDiff (c s : ℝ) :
    ContDiff ℝ ⊤ (blowupU2Lambda2PosField c s) := by
  refine ContDiff.prodMk ?_ (((contDiff_snd.pow 3).neg).sub (contDiff_const.mul contDiff_snd))
  exact ((((contDiff_fst.mul (contDiff_snd.pow 2)).add (contDiff_const.mul contDiff_fst)).add
    ((contDiff_const.mul (contDiff_fst.pow 2)).mul (contDiff_snd.pow 2))).add
    (contDiff_const.mul (contDiff_fst.pow 2))).add (contDiff_fst.pow 3)

/-- Polynomial connection to `MvPolynomial.wBlowupSubst` for the `{λ̄₂ = 1}` blow-up chart. -/
theorem eval_wBlowupSubst_poincareChartU2 (c s r b1 : ℝ) :
    let U2 := MvPolynomial.poincareChartU2 3 (desingPolyP s) (desingPolyQ c s)
    MvPolynomial.eval ![r, b1] (MvPolynomial.wBlowupSubst U2.1) =
      r * (blowupU2Lambda2PosField c s (r, b1)).1 := by
  dsimp only; rw [MvPolynomial.eval_wBlowupSubst]
  have hev := congrArg Prod.snd (eval_poincareChartU2_desing c s (r * b1, r))
  dsimp only at hev; rw [hev]; simp only [poincareU2Field_snd, blowupU2Lambda2PosField_fst]; ring

/-- Forward pullback from `poincareU2Field` to `blowupU2Lambda2PosField`. -/
theorem hasDerivAt_blowupU2Lambda2Pos_of_u2Chart {c s : ℝ} {lam1 lam2 τmap : ℝ → ℝ} {η : ℝ}
    (h1 : HasDerivAt lam1 (poincareU2Field c s (lam1 (τmap η), lam2 (τmap η))).1 (τmap η))
    (h2 : HasDerivAt lam2 (poincareU2Field c s (lam1 (τmap η), lam2 (τmap η))).2 (τmap η))
    (hτ : HasDerivAt τmap (1 / lam2 (τmap η)) η) (h2_ne : lam2 (τmap η) ≠ 0) :
    HasDerivAt (fun u ↦ (lam2 (τmap u), lam1 (τmap u) / lam2 (τmap u)))
      (blowupU2Lambda2PosField c s (lam2 (τmap η), lam1 (τmap η) / lam2 (τmap η))) η :=
  ((h2.comp η hτ).congr_deriv (by
    simp only [poincareU2Field_snd, blowupU2Lambda2PosField_fst]; field_simp [h2_ne])).prodMk
    (((h1.div h2 h2_ne).comp η hτ).congr_deriv (by
      simp only [poincareU2Field_fst, poincareU2Field_snd, blowupU2Lambda2PosField_snd]
      field_simp [h2_ne]; ring))

/-- Backward pullback from `blowupU2Lambda2PosField` to `poincareU2Field`. -/
theorem hasDerivAt_u2Chart_of_blowupU2Lambda2Pos {c s : ℝ} {r b1 ηmap : ℝ → ℝ} {τ : ℝ}
    (hr : HasDerivAt r (blowupU2Lambda2PosField c s (r (ηmap τ), b1 (ηmap τ))).1 (ηmap τ))
    (hb : HasDerivAt b1 (blowupU2Lambda2PosField c s (r (ηmap τ), b1 (ηmap τ))).2 (ηmap τ))
    (hη : HasDerivAt ηmap (r (ηmap τ)) τ) :
    HasDerivAt (fun u ↦ (r (ηmap u) * b1 (ηmap u), r (ηmap u)))
      (poincareU2Field c s (r (ηmap τ) * b1 (ηmap τ), r (ηmap τ))) τ :=
  (((hr.mul hb).comp τ hη).congr_deriv (by
    simp only [blowupU2Lambda2PosField_fst, blowupU2Lambda2PosField_snd, poincareU2Field_fst]
    ring)).prodMk
    ((hr.comp τ hη).congr_deriv (by
      simp only [blowupU2Lambda2PosField_fst, poincareU2Field_snd]; ring))

/-- The origin `(0, 0)` is an equilibrium of `blowupU2Lambda2PosField`. -/
@[simp, grind =] theorem blowupU2Lambda2PosField_eq_zero_at_origin (c s : ℝ) :
    blowupU2Lambda2PosField c s (0, 0) = (0, 0) := by ext <;> simp

/-- Uniqueness of the origin equilibrium on `{0 ≤ r}` for `blowupU2Lambda2PosField`. -/
theorem blowupU2Lambda2PosField_eq_zero_of_nonneg_iff {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    {p : ℝ × ℝ} (hp : 0 ≤ p.1) : blowupU2Lambda2PosField c s p = (0, 0) ↔ p = (0, 0) := by
  constructor
  · intro heq
    rw [Prod.ext_iff, blowupU2Lambda2PosField_fst, blowupU2Lambda2PosField_snd] at heq
    have hb1 : p.2 * (p.2 ^ 2 + s) = 0 := by linear_combination -heq.2
    have hp2 : p.2 = 0 := (mul_eq_zero.mp hb1).resolve_right (by nlinarith [sq_nonneg p.2])
    have h1 := heq.1; rw [hp2] at h1
    have hp1_eq : p.1 * (s + c * s * p.1 + p.1 ^ 2) = 0 := by linear_combination h1
    have hpos_r : 0 < s + c * s * p.1 + p.1 ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg hc.le hs.le) hp, sq_nonneg p.1]
    exact Prod.ext ((mul_eq_zero.mp hp1_eq).resolve_right hpos_r.ne') hp2
  · rintro rfl; exact blowupU2Lambda2PosField_eq_zero_at_origin c s

/-- Fréchet derivative `diag(s, -s)` of `blowupU2Lambda2PosField c s` at `(0, 0)`. -/
theorem hasFDerivAt_blowupU2Lambda2Pos_origin (c s : ℝ) :
    HasFDerivAt (blowupU2Lambda2PosField c s)
      ((s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((-s) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (0, 0) := by
  let fx := fderiv_fst_at (0, 0); let fy := fderiv_snd_at (0, 0)
  have h1 : HasFDerivAt
      (fun p : ℝ × ℝ ↦
        p.1 * p.2 ^ 2 + s * p.1 + c * p.1 ^ 2 * p.2 ^ 2 + c * s * p.1 ^ 2 + p.1 ^ 3)
      (s • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
    (((((fx.mul (fy.pow 2)).add (fx.const_mul s)).add
      (((fx.pow 2).const_mul c).mul (fy.pow 2))).add
      ((fx.pow 2).const_mul (c * s))).add (fx.pow 3)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ -p.2 ^ 3 - s * p.2)
      ((-s) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
    (((fy.pow 3).neg).sub (fy.const_mul s)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
  exact h1.prodMk h2

private lemma diag_saddle_localManifolds {F : ℝ × ℝ → ℝ × ℝ} {a b : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hF : ContDiff ℝ ⊤ F) (h0 : F (0, 0) = (0, 0))
    (hA : HasFDerivAt F
      ((a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0))
    (hab : a * b < 0) :
    let A := (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b • ContinuousLinearMap.snd ℝ ℝ ℝ)
    ∃ P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      IsIdempotentElem P ∧ Commute A P ∧ P ≠ 0 ∧ ContinuousLinearMap.id ℝ (ℝ × ℝ) - P ≠ 0 ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ F w) (Ici 0) ∧
        y 0 ≠ (0, 0) ∧ Tendsto y atTop (𝓝 (0, 0))) ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ F w) (Iic 0) ∧
        y 0 ≠ (0, 0) ∧ Tendsto y atBot (𝓝 (0, 0))) := by
  intro A
  have hdet : (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2 < 0 := by
    simp only [A, ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, sub_zero]; exact hab
  obtain ⟨P, hP, hAP, hP_ne, hQ_ne, _, _, hfwd, _, hbwd⟩ :=
    ODE.exists_planar_saddle_localManifolds_of_det_neg hn (hF.contDiffAt.of_le le_top) h0 hA hdet
  exact ⟨P, hP, hAP, hP_ne, hQ_ne, hfwd, hbwd⟩

/-- Hyperbolic saddle splitting and non-trivial stable/unstable orbits at the origin of
`blowupU2Lambda2PosField`. -/
theorem blowupU2Lambda2Pos_origin_localManifolds (c : ℝ) {s : ℝ} (hs : 0 < s)
    {n : ℕ} (hn : 1 ≤ n) :
    let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((-s) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    ∃ P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      IsIdempotentElem P ∧ Commute A P ∧ P ≠ 0 ∧ ContinuousLinearMap.id ℝ (ℝ × ℝ) - P ≠ 0 ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ blowupU2Lambda2PosField c s w) (Ici 0) ∧
        y 0 ≠ (0, 0) ∧ Tendsto y atTop (𝓝 (0, 0))) ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ blowupU2Lambda2PosField c s w) (Iic 0) ∧
        y 0 ≠ (0, 0) ∧ Tendsto y atBot (𝓝 (0, 0))) :=
  diag_saddle_localManifolds hn (blowupU2Lambda2PosField_contDiff c s)
    (blowupU2Lambda2PosField_eq_zero_at_origin c s)
    (hasFDerivAt_blowupU2Lambda2Pos_origin c s) (by nlinarith)

/-- Behavior of `blowupU2Lambda2PosField` along the invariant blow-up divisor `{r = 0}`. -/
theorem blowupU2Lambda2PosField_on_r_zero {c s : ℝ} (hs : 0 < s) (b1 : ℝ) :
    (blowupU2Lambda2PosField c s (0, b1)).1 = 0 ∧
    (blowupU2Lambda2PosField c s (0, b1)).2 = -b1 ^ 3 - s * b1 ∧
    (0 < b1 → (blowupU2Lambda2PosField c s (0, b1)).2 < 0) ∧
    (b1 < 0 → 0 < (blowupU2Lambda2PosField c s (0, b1)).2) := by
  refine ⟨by simp, by simp, fun hb ↦ ?_, fun hb ↦ ?_⟩ <;>
    (simp only [blowupU2Lambda2PosField_snd]; nlinarith [sq_nonneg b1])

/-- Directional blow-up vector field on chart `{λ̄₂ = -1}` (`λ₁ = r b₁, λ₂ = -r, dη / dτ = r`). -/
def blowupU2Lambda2NegField (c s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.1 * p.2 ^ 2 - s * p.1 + c * p.1 ^ 2 * p.2 ^ 2 + c * s * p.1 ^ 2 - p.1 ^ 3,
    p.2 ^ 3 + s * p.2)

theorem blowupU2Lambda2NegField_def (c s : ℝ) (p : ℝ × ℝ) : blowupU2Lambda2NegField c s p =
    (-p.1 * p.2 ^ 2 - s * p.1 + c * p.1 ^ 2 * p.2 ^ 2 + c * s * p.1 ^ 2 - p.1 ^ 3,
      p.2 ^ 3 + s * p.2) := (rfl)

@[simp, grind =] theorem blowupU2Lambda2NegField_fst (c s : ℝ) (p : ℝ × ℝ) :
    (blowupU2Lambda2NegField c s p).1 =
      -p.1 * p.2 ^ 2 - s * p.1 + c * p.1 ^ 2 * p.2 ^ 2 + c * s * p.1 ^ 2 - p.1 ^ 3 := (rfl)

@[simp, grind =] theorem blowupU2Lambda2NegField_snd (c s : ℝ) (p : ℝ × ℝ) :
    (blowupU2Lambda2NegField c s p).2 = p.2 ^ 3 + s * p.2 := (rfl)

/-- Smoothness (`C^∞`) of the `{λ̄₂ = -1}` blow-up vector field `blowupU2Lambda2NegField`. -/
theorem blowupU2Lambda2NegField_contDiff (c s : ℝ) :
    ContDiff ℝ ⊤ (blowupU2Lambda2NegField c s) := by
  refine ContDiff.prodMk ?_ ((contDiff_snd.pow 3).add (contDiff_const.mul contDiff_snd))
  exact (((((contDiff_fst.neg).mul (contDiff_snd.pow 2)).sub
    (contDiff_const.mul contDiff_fst)).add
    ((contDiff_const.mul (contDiff_fst.pow 2)).mul (contDiff_snd.pow 2))).add
    (contDiff_const.mul (contDiff_fst.pow 2))).sub (contDiff_fst.pow 3)

/-- Forward pullback from `poincareU2Field` to `blowupU2Lambda2NegField`. -/
theorem hasDerivAt_blowupU2Lambda2Neg_of_u2Chart {c s : ℝ} {lam1 lam2 τmap : ℝ → ℝ} {η : ℝ}
    (h1 : HasDerivAt lam1 (poincareU2Field c s (lam1 (τmap η), lam2 (τmap η))).1 (τmap η))
    (h2 : HasDerivAt lam2 (poincareU2Field c s (lam1 (τmap η), lam2 (τmap η))).2 (τmap η))
    (hτ : HasDerivAt τmap (1 / (-lam2 (τmap η))) η) (h2_ne : lam2 (τmap η) ≠ 0) :
    HasDerivAt (fun u ↦ (-lam2 (τmap u), -(lam1 (τmap u) / lam2 (τmap u))))
      (blowupU2Lambda2NegField c s (-lam2 (τmap η), -(lam1 (τmap η) / lam2 (τmap η)))) η :=
  ((h2.neg.comp η hτ).congr_deriv (by
    simp only [poincareU2Field_snd, blowupU2Lambda2NegField_fst]
    field_simp [h2_ne]; ring)).prodMk
    ((((h1.div h2 h2_ne).neg).comp η hτ).congr_deriv (by
      simp only [poincareU2Field_fst, poincareU2Field_snd, blowupU2Lambda2NegField_snd]
      field_simp [h2_ne]; ring))

/-- Backward pullback from `blowupU2Lambda2NegField` to `poincareU2Field`. -/
theorem hasDerivAt_u2Chart_of_blowupU2Lambda2Neg {c s : ℝ} {r b1 ηmap : ℝ → ℝ} {τ : ℝ}
    (hr : HasDerivAt r (blowupU2Lambda2NegField c s (r (ηmap τ), b1 (ηmap τ))).1 (ηmap τ))
    (hb : HasDerivAt b1 (blowupU2Lambda2NegField c s (r (ηmap τ), b1 (ηmap τ))).2 (ηmap τ))
    (hη : HasDerivAt ηmap (r (ηmap τ)) τ) :
    HasDerivAt (fun u ↦ (r (ηmap u) * b1 (ηmap u), -r (ηmap u)))
      (poincareU2Field c s (r (ηmap τ) * b1 (ηmap τ), -r (ηmap τ))) τ :=
  (((hr.mul hb).comp τ hη).congr_deriv (by
    simp only [blowupU2Lambda2NegField_fst, blowupU2Lambda2NegField_snd, poincareU2Field_fst]
    ring)).prodMk
    ((hr.neg.comp τ hη).congr_deriv (by
      simp only [blowupU2Lambda2NegField_fst, poincareU2Field_snd]; ring))

/-- The origin `(0, 0)` is an equilibrium of `blowupU2Lambda2NegField`. -/
@[simp, grind =] theorem blowupU2Lambda2NegField_eq_zero_at_origin (c s : ℝ) :
    blowupU2Lambda2NegField c s (0, 0) = (0, 0) := by ext <;> simp

/-- Uniqueness of the origin equilibrium along `{r = 0}` for `blowupU2Lambda2NegField`. -/
theorem blowupU2Lambda2NegField_eq_zero_at_r_zero_iff (c : ℝ) {s : ℝ} (hs : 0 < s) (b1 : ℝ) :
    blowupU2Lambda2NegField c s (0, b1) = (0, 0) ↔ b1 = 0 := by
  rw [Prod.ext_iff, blowupU2Lambda2NegField_fst, blowupU2Lambda2NegField_snd]
  constructor
  · rintro ⟨_, h2⟩; exact (mul_eq_zero.mp (by linear_combination h2 :
      b1 * (b1 ^ 2 + s) = 0)).resolve_right (by nlinarith [sq_nonneg b1])
  · rintro rfl; exact ⟨by ring, by ring⟩

/-- Global uniqueness of the origin equilibrium for `blowupU2Lambda2NegField` in the subcritical
regime `c < criticalSpeed s`. -/
theorem blowupU2Lambda2NegField_eq_zero_of_subcritical {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hlt : c < criticalSpeed s) {p : ℝ × ℝ} :
    blowupU2Lambda2NegField c s p = (0, 0) ↔ p = (0, 0) := by
  constructor
  · intro heq
    rw [Prod.ext_iff, blowupU2Lambda2NegField_fst, blowupU2Lambda2NegField_snd] at heq
    have hb1 : p.2 * (p.2 ^ 2 + s) = 0 := by linear_combination heq.2
    have hp2 : p.2 = 0 := (mul_eq_zero.mp hb1).resolve_right (by nlinarith [sq_nonneg p.2])
    have h1 := heq.1; rw [hp2] at h1
    have hdisc : c ^ 2 * s ^ 2 - 4 * s < 0 := (discriminant_neg_iff hc hs).mpr hlt
    have hquad : 0 < s - c * s * p.1 + p.1 ^ 2 := by
      have h4 : 4 * (s - c * s * p.1 + p.1 ^ 2) =
          (2 * p.1 - c * s) ^ 2 + (4 * s - c ^ 2 * s ^ 2) := by ring
      linarith [sq_nonneg (2 * p.1 - c * s)]
    rcases mul_eq_zero.mp (by linear_combination h1 : -p.1 * (s - c * s * p.1 + p.1 ^ 2) = 0) with
      hn | hq
    · exact Prod.ext (by linarith) hp2
    · exact absurd hq hquad.ne'
  · rintro rfl; exact blowupU2Lambda2NegField_eq_zero_at_origin c s

/-- Fréchet derivative `diag(-s, s)` of `blowupU2Lambda2NegField c s` at `(0, 0)`. -/
theorem hasFDerivAt_blowupU2Lambda2Neg_origin (c s : ℝ) :
    HasFDerivAt (blowupU2Lambda2NegField c s)
      (((-s) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (s • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (0, 0) := by
  let fx := fderiv_fst_at (0, 0); let fy := fderiv_snd_at (0, 0)
  have h1 : HasFDerivAt
      (fun p : ℝ × ℝ ↦ -p.1 * p.2 ^ 2 - s * p.1 + c * p.1 ^ 2 * p.2 ^ 2 + c * s * p.1 ^ 2 -
        p.1 ^ 3)
      ((-s) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
    ((((((fx.neg).mul (fy.pow 2)).sub (fx.const_mul s)).add
      (((fx.pow 2).const_mul c).mul (fy.pow 2))).add
      ((fx.pow 2).const_mul (c * s))).sub (fx.pow 3)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 3 + s * p.2)
      (s • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) :=
    ((fy.pow 3).add (fy.const_mul s)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
  exact h1.prodMk h2

/-- Hyperbolic saddle splitting and non-trivial stable/unstable orbits at the origin of
`blowupU2Lambda2NegField`. -/
theorem blowupU2Lambda2Neg_origin_localManifolds (c : ℝ) {s : ℝ} (hs : 0 < s)
    {n : ℕ} (hn : 1 ≤ n) :
    let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      ((-s) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (s • ContinuousLinearMap.snd ℝ ℝ ℝ)
    ∃ P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      IsIdempotentElem P ∧ Commute A P ∧ P ≠ 0 ∧ ContinuousLinearMap.id ℝ (ℝ × ℝ) - P ≠ 0 ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ blowupU2Lambda2NegField c s w) (Ici 0) ∧
        y 0 ≠ (0, 0) ∧ Tendsto y atTop (𝓝 (0, 0))) ∧
      (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ blowupU2Lambda2NegField c s w) (Iic 0) ∧
        y 0 ≠ (0, 0) ∧ Tendsto y atBot (𝓝 (0, 0))) :=
  diag_saddle_localManifolds hn (blowupU2Lambda2NegField_contDiff c s)
    (blowupU2Lambda2NegField_eq_zero_at_origin c s)
    (hasFDerivAt_blowupU2Lambda2Neg_origin c s) (by nlinarith)

/-- Behavior of `blowupU2Lambda2NegField` along the invariant blow-up divisor `{r = 0}`. -/
theorem blowupU2Lambda2NegField_on_r_zero {c s : ℝ} (hs : 0 < s) (b1 : ℝ) :
    (blowupU2Lambda2NegField c s (0, b1)).1 = 0 ∧
    (blowupU2Lambda2NegField c s (0, b1)).2 = b1 ^ 3 + s * b1 ∧
    (0 < b1 → 0 < (blowupU2Lambda2NegField c s (0, b1)).2) ∧
    (b1 < 0 → (blowupU2Lambda2NegField c s (0, b1)).2 < 0) := by
  refine ⟨by simp, by simp, fun hb ↦ ?_, fun hb ↦ ?_⟩ <;>
    (simp only [blowupU2Lambda2NegField_snd]; nlinarith [sq_nonneg b1])

/-- Witness that for `c ≥ criticalSpeed s`, `blowupU2Lambda2NegField` admits an additional
equilibrium `(1, 0) ≠ (0, 0)` in `{0 < r}`. -/
theorem sourceBlowupLambda2NegEqErratum_witness :
    let s : ℝ := 1; let c : ℝ := 2
    0 < s ∧ criticalSpeed s ≤ c ∧ (1 : ℝ) > 0 ∧
    ((1 : ℝ), (0 : ℝ)) ≠ (0, 0) ∧ blowupU2Lambda2NegField c s (1, 0) = (0, 0) := by
  refine ⟨by norm_num, ?_, by norm_num, by simp, ?_⟩
  · rw [criticalSpeed_def]; norm_num
  · ext <;> [simp only [blowupU2Lambda2NegField_fst]; simp only [blowupU2Lambda2NegField_snd]] <;>
      norm_num

/-- Second component of `poincareU2Field c s` along `{λ₂ = 0}` equals `λ₁²`. -/
@[grind =] theorem poincareU2Field_snd_on_lambda2_zero (c s lam1 : ℝ) :
    (poincareU2Field c s (lam1, 0)).2 = lam1 ^ 2 := by simp

/-- Strict positivity of `(poincareU2Field c s (λ₁, 0)).2` for `λ₁ ≠ 0`. -/
theorem poincareU2Field_snd_pos_on_lambda2_zero (c s : ℝ) {lam1 : ℝ} (h1 : lam1 ≠ 0) :
    0 < (poincareU2Field c s (lam1, 0)).2 := by
  rw [poincareU2Field_snd_on_lambda2_zero]; exact sq_pos_iff.mpr h1

/-- Strict positivity of `(poincareU2Field c s p).1` when `0 < c`, `0 < p.1`, and
`-(c * s) ≤ p.2`. -/
theorem poincareU2Field_fst_pos_of_pos_ge {c s : ℝ} (hc : 0 < c) {p : ℝ × ℝ}
    (h1 : 0 < p.1) (h2 : -(c * s) ≤ p.2) : 0 < (poincareU2Field c s p).1 := by
  rw [poincareU2Field_fst]
  have hfac : c * p.1 ^ 3 + c * s * p.1 * p.2 ^ 2 + p.1 * p.2 ^ 3 =
      p.1 * (c * p.1 ^ 2 + p.2 ^ 2 * (c * s + p.2)) := by ring
  rw [hfac]; have hc1 := mul_pos hc (sq_pos_iff.mpr h1.ne')
  have h2nn := mul_nonneg (sq_nonneg p.2) (by linarith : 0 ≤ c * s + p.2)
  exact mul_pos h1 (by linarith)

/-- Strict positivity of `(poincareU2Field c s p).1` in the quadrant `{λ₁ > 0, λ₂ ≥ 0}` for
`0 < c` and `0 ≤ s`. -/
theorem poincareU2Field_fst_pos_of_pos_nonneg {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) {p : ℝ × ℝ}
    (h1 : 0 < p.1) (h2 : 0 ≤ p.2) : 0 < (poincareU2Field c s p).1 :=
  poincareU2Field_fst_pos_of_pos_ge hc h1 (by nlinarith)

private lemma not_tendsto_E6_of_tail {c s : ℝ} (hc : 0 < c) {lam1 lam2 : ℝ → ℝ} {τ₀ : ℝ}
    (h1 : ∀ τ ≥ τ₀, HasDerivAt lam1 (poincareU2Field c s (lam1 τ, lam2 τ)).1 τ)
    (h1_pos : ∀ τ ≥ τ₀, 0 < lam1 τ) (h2_ge : ∀ τ ≥ τ₀, -(c * s) ≤ lam2 τ) :
    ¬ Tendsto (fun τ ↦ (lam1 τ, lam2 τ)) atTop (𝓝 u2Equilibrium6) := by
  intro htend
  have hmono : StrictMonoOn lam1 (Ici τ₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici τ₀)
      (fun τ hτ ↦ (h1 τ hτ).continuousAt.continuousWithinAt) fun τ hτ ↦ ?_
    have hτ' : τ₀ ≤ τ := interior_subset hτ; rw [(h1 τ hτ').deriv]
    exact poincareU2Field_fst_pos_of_pos_ge hc (h1_pos τ hτ') (h2_ge τ hτ')
  have h1_tend : Tendsto lam1 atTop (𝓝 0) := (continuous_fst.tendsto u2Equilibrium6).comp htend
  have hlim_ge : lam1 τ₀ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds h1_tend
    (eventually_atTop.mpr ⟨τ₀, fun τ hτ ↦ hmono.monotoneOn self_mem_Ici hτ hτ⟩)
  linarith [h1_pos τ₀ le_rfl]

/-- Non-sinking property of `E_6` in `U_2` (`{λ₁ > 0, λ₂ ≥ 0}`). -/
theorem not_tendsto_E6_of_u2_orbit_nonneg {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    {lam1 lam2 : ℝ → ℝ} {τ₀ : ℝ}
    (h1 : ∀ τ ≥ τ₀, HasDerivAt lam1 (poincareU2Field c s (lam1 τ, lam2 τ)).1 τ)
    (h1_pos : ∀ τ ≥ τ₀, 0 < lam1 τ) (h2_nonneg : ∀ τ ≥ τ₀, 0 ≤ lam2 τ) :
    ¬ Tendsto (fun τ ↦ (lam1 τ, lam2 τ)) atTop (𝓝 u2Equilibrium6) :=
  not_tendsto_E6_of_tail hc h1 h1_pos fun τ hτ ↦ by nlinarith [h2_nonneg τ hτ]

/-- General non-sinking property of `E_6` in `U_2` (`{λ₁ > 0}`). -/
theorem not_tendsto_E6_of_u2_orbit {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    {lam1 lam2 : ℝ → ℝ} {τ₀ : ℝ}
    (h1 : ∀ τ ≥ τ₀, HasDerivAt lam1 (poincareU2Field c s (lam1 τ, lam2 τ)).1 τ)
    (h1_pos : ∀ τ ≥ τ₀, 0 < lam1 τ) :
    ¬ Tendsto (fun τ ↦ (lam1 τ, lam2 τ)) atTop (𝓝 u2Equilibrium6) := by
  intro htend
  have h2_tend : Tendsto lam2 atTop (𝓝 0) := (continuous_snd.tendsto u2Equilibrium6).comp htend
  obtain ⟨τ₁, hτ₁⟩ := (Metric.tendsto_atTop.mp h2_tend) (c * s) (mul_pos hc hs)
  exact not_tendsto_E6_of_tail hc (fun τ hτ ↦ h1 τ ((le_max_left τ₀ τ₁).trans hτ))
    (fun τ hτ ↦ h1_pos τ ((le_max_left τ₀ τ₁).trans hτ)) (fun τ hτ ↦ by
      have hdist : |lam2 τ| < c * s := by
        simpa [Real.dist_eq] using hτ₁ τ ((le_max_right τ₀ τ₁).trans hτ)
      linarith [(abs_lt.mp hdist).1]) htend

end BlowupAndNonSinking

end Papers.arxiv_2605_07198
