module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Burcu Gürbüz, Aytül Gökçe, Joseph Páez Chávez, Thomas Götz, "Modeling and analysis of a novel
   two-strain dengue epidemics model considering secondary infections with increased mortality",
   arXiv:2601.07403, https://arxiv.org/abs/2601.07403. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Bifurcation.Basic
public import Papers.arxiv_2601_07403.BifurcationCoefficients
public import Papers.arxiv_2601_07403.DFEAsymptoticStability
public import Papers.arxiv_2601_07403.SymmetricTwoStrainExistence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonlinear Backward Bifurcation, Subthreshold Bistability, and Branching at $\alpha^*$
(`arXiv:2601.07403`, Section 3.5)

This module proves the nonlinear backward-bifurcation and branching theorems for the 14-compartment
dengue host–vector ODE at the critical transmission threshold $\alpha = \alpha^*$:

1. **Exact connection between `symmResidual` and `exactBifA`**: at $\alpha = \alpha^*$,
   `symmResidual (bifParams p) 0 = 0` and its derivative at $x = 0$ equals
   $\frac{\kappa (S^*)^2}{4 \bar{\gamma}^2} a_{\mathrm{exact}}(1, 1, 1, 1)$
   (`hasDerivAt_symmResidual_bifParams_zero`).
2. **Nonlinear backward bifurcation and subthreshold bistability**: whenever
   `0 < exactBifA p 1 1 1 1`, there exists $\alpha_0 \in (0, \alpha^*)$ such that for every
   $\alpha \in (\alpha_0, \alpha^*)$, `q := p.withAlpha α hα` satisfies `q.R0 < 1`, has a locally
   asymptotically stable DFE (`ODE.IsAsympStableOn` and explicit trajectory form), and
   simultaneously admits two distinct strictly positive $\mathbb{Z}_2$-symmetric two-strain endemic
   equilibria (`backward_bifurcation_of_exactBifA_pos`).
3. **Canonical `Bifurcation.IsBifurcationPointAlong` branching at $\alpha^*$**: for every parameter
   bundle `p : ModelParams`, $\alpha^* = \mathrm{alphaStar}\,p$ is unconditionally a canonical
   bifurcation point (`Bifurcation.IsBifurcationPointAlong`) along the trivial DFE branch
   $\alpha \mapsto E_0$ of the $\alpha$-parameterized vector field `parametricVectorField p`,
   proved by constructing the continuous nontrivial symmetric equilibrium curve $x \mapsto
   (\alpha(x), E(x))$ bifurcating from $(\alpha^*, E_0)$ as $x \to 0^+$
   (`isBifurcationPointAlong_dfe_alphaStar`).

## Main declarations

- `Papers.arxiv_2601_07403.symmResidual_bifParams_zero`,
  `Papers.arxiv_2601_07403.hasDerivAt_symmResidual_bifParams_zero`.
- `Papers.arxiv_2601_07403.two_equilibria_of_symmResidual_sign_change`,
  `Papers.arxiv_2601_07403.backward_bifurcation_of_exactBifA_pos`.
- `Papers.arxiv_2601_07403.parametricVectorField`,
  `Papers.arxiv_2601_07403.isBifurcationPointAlong_dfe_alphaStar`.

## Source correspondence

Corresponds to `twostrainbg.tex`, Section 3.5 (lines 674–745) and
the bifurcation point `BP` at $\alpha = \alpha^*$ in Section 4 (lines 845–852).

## Formalization Notes

Uses the exact repaired bifurcation coefficient `exactBifA p 1 1 1 1` from
`BifurcationCoefficients.lean` (see `README.md#formalization-notes` Item 3).
-/

public section

namespace Papers.arxiv_2601_07403

open Filter Set Topology

/-- At `α = alphaStar p`, `symmResidual (bifParams p) 0 = 0`. -/
lemma symmResidual_bifParams_zero (p : ModelParams) :
    symmResidual (bifParams p) 0 = 0 := by
  rw [symmResidual_zero]
  simp only [bifParams_α, bifParams_β, bifParams_κ, bifParams_γbar, alphaStar_def]
  rw [div_mul_cancel₀ _ p.β_pos.ne', sub_self, mul_zero]

private lemma hasDerivAt_symmI12_zero (p : ModelParams) :
    HasDerivAt (symmI12 p) 0 0 := by
  have hden1 : HasDerivAt (fun x : ℝ ↦ p.μ + 2 * x) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add p.μ
  have hden2 : HasDerivAt (fun x : ℝ ↦ p.μ + symmP p * x) (symmP p) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (symmP p)).const_add p.μ
  have hden : HasDerivAt (fun x : ℝ ↦
      p.νbar * p.γbar * p.δbar * (p.μ + 2 * x) * (p.μ + symmP p * x))
      ((p.νbar * p.γbar * p.δbar * 2) * p.μ + (p.νbar * p.γbar * p.δbar * p.μ) * symmP p) 0 := by
    have h1 := (hden1.const_mul (p.νbar * p.γbar * p.δbar)).fun_mul hden2
    convert h1 using 1
    simp only [mul_zero, add_zero]
  have hnum : HasDerivAt (fun x : ℝ ↦ symmP p * p.ν * p.γ * p.ΛN * x ^ 2) 0 0 := by
    have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℝ) * 0) 0 := by
      simpa using hasDerivAt_pow (𝕜 := ℝ) 2 (0 : ℝ)
    simpa using hp2.const_mul (symmP p * p.ν * p.γ * p.ΛN)
  have hden0 : p.νbar * p.γbar * p.δbar * (p.μ + 2 * 0) * (p.μ + symmP p * 0) ≠ 0 := by
    have h1 := p.νbar_pos; have h2 := p.γbar_pos; have h3 := p.δbar_pos; have h4 := p.μ_pos
    simp only [mul_zero, add_zero]
    positivity
  have hfun : symmI12 p = fun x ↦
      (symmP p * p.ν * p.γ * p.ΛN * x ^ 2) /
        (p.νbar * p.γbar * p.δbar * (p.μ + 2 * x) * (p.μ + symmP p * x)) :=
    funext (symmI12_def p)
  rw [hfun]
  have hdiv := hnum.fun_div hden hden0
  convert hdiv using 1
  ring

/-- Exact derivative of `symmResidual (bifParams p)` at `x = 0`, proportional with positive
factor $\frac{\kappa (S^*)^2}{4 \bar{\gamma}^2}$ to `exactBifA p 1 1 1 1`. -/
theorem hasDerivAt_symmResidual_bifParams_zero (p : ModelParams) :
    HasDerivAt (symmResidual (bifParams p))
      ((p.κ * p.dfeS ^ 2 / (4 * p.γbar ^ 2)) * exactBifA p 1 1 1 1) 0 := by
  let q := bifParams p
  have hμ := p.μ_pos; have hγb := p.γbar_pos; have hκ := p.κ_pos; have hβ := p.β_pos
  have hνb := p.νbar_pos; have hδb := p.δbar_pos
  have hqμ : 0 < q.μ := by rw [bifParams_μ]; exact hμ
  have hqγb : 0 < q.γbar := by rw [bifParams_γbar]; exact hγb
  have hd1 : HasDerivAt (fun x : ℝ ↦ q.μ + 2 * x) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add q.μ
  have hd2 : HasDerivAt (fun x : ℝ ↦ q.μ + symmP q * x) (symmP q) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (symmP q)).const_add q.μ
  have hf1 : HasDerivAt (fun x : ℝ ↦ q.ΛN / (q.γbar * (q.μ + 2 * x)))
      (-(q.ΛN * (2 * q.γbar)) / (q.γbar * q.μ) ^ 2) 0 := by
    have hden := hd1.const_mul q.γbar
    have hconst := hasDerivAt_const (0 : ℝ) q.ΛN
    have hne : q.γbar * (q.μ + 2 * 0) ≠ 0 := by positivity
    have hdiv := hconst.fun_div hden hne
    convert hdiv using 1
    simp only [mul_zero, add_zero]; ring
  have hf2 : HasDerivAt (fun x : ℝ ↦ 1 + symmP q * symmQ q * x / (q.μ + symmP q * x))
      ((symmP q * symmQ q * q.μ) / q.μ ^ 2) 0 := by
    have hnum : HasDerivAt (fun x : ℝ ↦ symmP q * symmQ q * x) (symmP q * symmQ q) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (symmP q * symmQ q)
    have hne : q.μ + symmP q * 0 ≠ 0 := by
      simp only [mul_zero, add_zero]
      exact hqμ.ne'
    have hdiv := (hnum.fun_div hd2 hne).const_add 1
    convert hdiv using 1
    simp only [mul_zero, add_zero, zero_mul, sub_zero]
  have hG : HasDerivAt (symmReducedG q)
      (-(q.ΛN * (2 * q.γbar)) / (q.γbar * q.μ) ^ 2 * 1 +
        (q.ΛN / (q.γbar * q.μ)) * ((symmP q * symmQ q * q.μ) / q.μ ^ 2)) 0 := by
    have hfun : symmReducedG q = fun x ↦
        (q.ΛN / (q.γbar * (q.μ + 2 * x))) * (1 + symmP q * symmQ q * x / (q.μ + symmP q * x)) :=
      funext (symmReducedG_def q)
    rw [hfun]
    have hmul := hf1.fun_mul hf2
    convert hmul using 1
    simp only [mul_zero, add_zero, zero_div]
  have ha : HasDerivAt (fun x : ℝ ↦ (q.α - x) * q.β) (-q.β) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_sub q.α).mul_const q.β
    simpa using h1
  have hN : HasDerivAt (symmHumanPop q) 0 0 := by
    have hfun : symmHumanPop q = fun x ↦ (q.ΛN - 2 * q.δ * symmI12 q x) / q.μ :=
      funext (symmHumanPop_def q)
    rw [hfun]
    have hsub := (hasDerivAt_const (0 : ℝ) q.ΛN).fun_sub
      ((hasDerivAt_symmI12_zero q).const_mul (2 * q.δ))
    simpa using hsub.div_const q.μ
  have hR : HasDerivAt (symmResidual q)
      ((-q.β) * (q.ΛN / (q.γbar * q.μ)) +
        (q.α * q.β) * (-(q.ΛN * (2 * q.γbar)) / (q.γbar * q.μ) ^ 2 * 1 +
          (q.ΛN / (q.γbar * q.μ)) * ((symmP q * symmQ q * q.μ) / q.μ ^ 2)) -
        q.κ * 0) 0 := by
    have hfun : symmResidual q =
        fun x ↦ (q.α - x) * q.β * symmReducedG q x - q.κ * symmHumanPop q x :=
      funext (symmResidual_def q)
    rw [hfun]
    have hG0 : symmReducedG q 0 = q.ΛN / (q.γbar * q.μ) := by
      rw [symmReducedG_def]; simp
    have hmul := ha.fun_mul hG
    simp only [sub_zero, hG0] at hmul
    exact hmul.fun_sub (hN.const_mul q.κ)
  convert hR using 1
  rw [exactBifA_def, bifA2_def, symmP_def, symmQ_def, ModelParams.dfeS_def]
  simp only [q, bifParams_α, bifParams_β, bifParams_κ, bifParams_μ, bifParams_ΛN, bifParams_γbar,
    bifParams_ν, bifParams_γ, bifParams_σ, bifParams_νbar, bifParams_δbar]
  rw [alphaStar_def]
  field_simp [hμ.ne', hγb.ne', hκ.ne', hβ.ne', hνb.ne', hδb.ne']
  ring

private noncomputable def symmResidualAtAlpha (p : ModelParams) (α x : ℝ) : ℝ :=
  let sp := p.σ / α
  let sq := symmQ p
  let sg := (p.ΛN / (p.γbar * (p.μ + 2 * x))) * (1 + sp * sq * x / (p.μ + sp * x))
  let si12 := (sp * p.ν * p.γ * p.ΛN * x ^ 2) /
    (p.νbar * p.γbar * p.δbar * (p.μ + 2 * x) * (p.μ + sp * x))
  let sn := (p.ΛN - 2 * p.δ * si12) / p.μ
  (α - x) * p.β * sg - p.κ * sn

private lemma symmResidual_withAlpha_eq (p : ModelParams) {α : ℝ} (hα : 0 < α) (x : ℝ) :
    symmResidual (p.withAlpha α hα) x = symmResidualAtAlpha p α x := by
  rw [symmResidual_def, symmReducedG_def, symmHumanPop_def, symmI12_def, symmP_def, symmQ_def,
    symmResidualAtAlpha, symmQ_def]
  simp only [ModelParams.withAlpha_α, ModelParams.withAlpha_β, ModelParams.withAlpha_κ,
    ModelParams.withAlpha_γ, ModelParams.withAlpha_μ, ModelParams.withAlpha_ν,
    ModelParams.withAlpha_δ, ModelParams.withAlpha_σ, ModelParams.withAlpha_ΛN,
    ModelParams.withAlpha_γbar, ModelParams.withAlpha_νbar, ModelParams.withAlpha_δbar]

private lemma continuousAt_symmResidualAtAlpha (p : ModelParams) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousAt (fun α : ℝ ↦ symmResidualAtAlpha p α x) (alphaStar p) := by
  have ha := alphaStar_pos p
  have hμ := p.μ_pos; have hγb := p.γbar_pos; have hνb := p.νbar_pos; have hδb := p.δbar_pos
  have hsp : ContinuousAt (fun α : ℝ ↦ p.σ / α) (alphaStar p) :=
    continuousAt_const.div continuousAt_id ha.ne'
  have hmp0 : p.μ + (p.σ / alphaStar p) * x ≠ 0 := by
    have : 0 ≤ (p.σ / alphaStar p) * x := mul_nonneg (div_nonneg p.σ_pos.le ha.le) hx
    linarith
  have hden2 : ContinuousAt (fun α : ℝ ↦ p.μ + (p.σ / α) * x) (alphaStar p) :=
    continuousAt_const.add (hsp.mul continuousAt_const)
  have hsg : ContinuousAt (fun α : ℝ ↦
      (p.ΛN / (p.γbar * (p.μ + 2 * x))) *
        (1 + (p.σ / α) * symmQ p * x / (p.μ + (p.σ / α) * x))) (alphaStar p) :=
    continuousAt_const.mul (continuousAt_const.add
      (((hsp.mul continuousAt_const).mul continuousAt_const).div hden2 hmp0))
  have hden_i12_ne : p.νbar * p.γbar * p.δbar * (p.μ + 2 * x) *
      (p.μ + (p.σ / alphaStar p) * x) ≠ 0 := by
    have : 0 < p.μ + 2 * x := by linarith
    have : 0 < p.μ + (p.σ / alphaStar p) * x := by
      have : 0 ≤ (p.σ / alphaStar p) * x := mul_nonneg (div_nonneg p.σ_pos.le ha.le) hx
      linarith
    positivity
  have hden_i12 : ContinuousAt (fun α : ℝ ↦
      p.νbar * p.γbar * p.δbar * (p.μ + 2 * x) * (p.μ + (p.σ / α) * x)) (alphaStar p) :=
    continuousAt_const.mul hden2
  have hi12 : ContinuousAt (fun α : ℝ ↦
      ((p.σ / α) * p.ν * p.γ * p.ΛN * x ^ 2) /
        (p.νbar * p.γbar * p.δbar * (p.μ + 2 * x) * (p.μ + (p.σ / α) * x))) (alphaStar p) :=
    ((((hsp.mul continuousAt_const).mul continuousAt_const).mul
      continuousAt_const).mul continuousAt_const).div hden_i12 hden_i12_ne
  have hsn : ContinuousAt (fun α : ℝ ↦
      (p.ΛN - 2 * p.δ * (((p.σ / α) * p.ν * p.γ * p.ΛN * x ^ 2) /
        (p.νbar * p.γbar * p.δbar * (p.μ + 2 * x) * (p.μ + (p.σ / α) * x)))) / p.μ)
      (alphaStar p) :=
    (continuousAt_const.sub (continuousAt_const.mul hi12)).div_const p.μ
  exact (((continuousAt_id.sub continuousAt_const).mul continuousAt_const).mul hsg).sub
    (continuousAt_const.mul hsn)

private lemma symmResidual_lt_of_R0_lt_one (p : ModelParams) (hR0 : p.R0 < 1) :
    symmResidual p 0 < 0 := by
  rw [symmResidual_zero]
  have hab : p.α * p.β < p.κ * p.γbar := p.R0_lt_one_iff.1 hR0
  have hpref : 0 < p.dfeS / p.γbar := div_pos p.dfeS_pos p.γbar_pos
  nlinarith

/-- Whenever `p.R0 < 1` and `symmResidual p x₁ > 0` at some interior point `x₁ ∈ (0, p.α)`,
intermediate-value sign changes on `(0, x₁)` and `(x₁, p.α)` yield two distinct strictly positive
admissible $\mathbb{Z}_2$-symmetric two-strain equilibria. -/
lemma two_equilibria_of_symmResidual_sign_change (p : ModelParams) {x₁ : ℝ}
    (hx₁_pos : 0 < x₁) (hx₁_lt : x₁ < p.α) (hR0 : p.R0 < 1) (hx₁ : 0 < symmResidual p x₁) :
    ∃ (E₁ E₂ : DengueState), E₁ ≠ E₂ ∧
      IsAdmissibleState E₁ ∧ IsAdmissibleState E₂ ∧
      z2Swap E₁ = E₁ ∧ z2Swap E₂ = E₂ ∧
      (∀ i : Fin 14, 0 < E₁ i) ∧ (∀ i : Fin 14, 0 < E₂ i) ∧
      vectorField p E₁ = 0 ∧ vectorField p E₂ = 0 := by
  have h0_neg : symmResidual p 0 < 0 := symmResidual_lt_of_R0_lt_one p hR0
  have hα_neg : symmResidual p p.α < 0 := symmResidual_alpha_neg p
  have hcont1 : ContinuousOn (symmResidual p) (uIcc 0 x₁) := by
    rw [uIcc_of_le hx₁_pos.le]
    exact (continuousOn_symmResidual p).mono fun _ hx ↦ hx.1
  have hmem1 : (0 : ℝ) ∈ uIcc (symmResidual p 0) (symmResidual p x₁) :=
    uIcc_of_le (h0_neg.le.trans hx₁.le) ▸ ⟨h0_neg.le, hx₁.le⟩
  obtain ⟨r₁, hr₁_uIcc, hr₁_eq⟩ := intermediate_value_uIcc hcont1 hmem1
  have hr₁_Icc : r₁ ∈ Icc 0 x₁ := by rwa [uIcc_of_le hx₁_pos.le] at hr₁_uIcc
  have hr₁_ne0 : r₁ ≠ 0 := by intro heq; rw [heq] at hr₁_eq; linarith
  have hr₁_nex : r₁ ≠ x₁ := by intro heq; rw [heq] at hr₁_eq; linarith
  have hr₁_pos : 0 < r₁ := lt_of_le_of_ne hr₁_Icc.1 (Ne.symm hr₁_ne0)
  have hr₁_lt : r₁ < x₁ := lt_of_le_of_ne hr₁_Icc.2 hr₁_nex
  have hcont2 : ContinuousOn (symmResidual p) (uIcc x₁ p.α) := by
    rw [uIcc_of_le hx₁_lt.le]
    exact (continuousOn_symmResidual p).mono fun _ hx ↦ hx₁_pos.le.trans hx.1
  have hmem2 : (0 : ℝ) ∈ uIcc (symmResidual p x₁) (symmResidual p p.α) :=
    uIcc_of_ge (hα_neg.le.trans hx₁.le) ▸ ⟨hα_neg.le, hx₁.le⟩
  obtain ⟨r₂, hr₂_uIcc, hr₂_eq⟩ := intermediate_value_uIcc hcont2 hmem2
  have hr₂_Icc : r₂ ∈ Icc x₁ p.α := by rwa [uIcc_of_le hx₁_lt.le] at hr₂_uIcc
  have hr₂_nex : r₂ ≠ x₁ := by intro heq; rw [heq] at hr₂_eq; linarith
  have hr₂_gt : x₁ < r₂ := lt_of_le_of_ne hr₂_Icc.1 (Ne.symm hr₂_nex)
  have hr₂_pos : 0 < r₂ := hx₁_pos.trans hr₂_gt
  obtain ⟨hadm1, hpos1, hvF1, _, _⟩ := vectorField_symmTwoStrainState_eq_zero p hr₁_pos hr₁_eq
  obtain ⟨hadm2, hpos2, hvF2, _, _⟩ := vectorField_symmTwoStrainState_eq_zero p hr₂_pos hr₂_eq
  have hne : symmTwoStrainState p r₁ ≠ symmTwoStrainState p r₂ := by
    intro heq
    have h0 := congrArg (fun E : DengueState ↦ E 0) heq
    simp only [symmTwoStrainState_0] at h0
    have hd1 : 0 < p.μ + 2 * r₁ := by linarith [p.μ_pos]
    have hlt0 : p.ΛN / (p.μ + 2 * r₂) < p.ΛN / (p.μ + 2 * r₁) :=
      div_lt_div_of_pos_left p.ΛN_pos hd1 (by linarith)
    linarith
  exact ⟨symmTwoStrainState p r₁, symmTwoStrainState p r₂, hne, hadm1, hadm2,
    z2Swap_symmTwoStrainState p r₁, z2Swap_symmTwoStrainState p r₂, hpos1, hpos2, hvF1, hvF2⟩

/-- **Backward bifurcation and subthreshold bistability theorem (`Section 3.5`)**:
whenever `0 < exactBifA p 1 1 1 1`, there exists $\alpha_0 \in (0, \alpha^*)$ such that for every
$\alpha \in (\alpha_0, \alpha^*)$:
1. The updated model `q := p.withAlpha α hα` satisfies `q.R0 < 1` and its disease-free equilibrium
   `q.dfe` is locally asymptotically stable on `admissibleSet` (`ODE.IsAsympStableOn` and explicit
   trajectory form).
2. Simultaneously, `vectorField q` admits two distinct strictly positive, admissible,
   $\mathbb{Z}_2$-symmetric two-strain endemic equilibria $E_1 \neq E_2$. -/
theorem backward_bifurcation_of_exactBifA_pos (p : ModelParams) (hA : 0 < exactBifA p 1 1 1 1) :
    ∃ α₀ ∈ Ioo 0 (alphaStar p), ∀ α ∈ Ioo α₀ (alphaStar p), ∀ hα : 0 < α,
      let q := p.withAlpha α hα
      q.R0 < 1 ∧
      ODE.IsAsympStableOn (vectorField q) admissibleSet q.dfe ∧
      ((∀ ε > 0, ∃ δ > 0, ∀ γ : ℝ → DengueState,
          (∀ t ≥ 0, HasDerivAt γ (vectorField q (γ t)) t) →
          (∀ t ≥ 0, IsAdmissibleState (γ t)) →
          ‖γ 0 - q.dfe‖ < δ → ∀ t ≥ 0, ‖γ t - q.dfe‖ < ε) ∧
        (∃ δ₀ > 0, ∀ γ : ℝ → DengueState,
          (∀ t ≥ 0, HasDerivAt γ (vectorField q (γ t)) t) →
          (∀ t ≥ 0, IsAdmissibleState (γ t)) →
          ‖γ 0 - q.dfe‖ < δ₀ → Tendsto γ atTop (𝓝 q.dfe))) ∧
      ∃ (E₁ E₂ : DengueState), E₁ ≠ E₂ ∧
        IsAdmissibleState E₁ ∧ IsAdmissibleState E₂ ∧
        z2Swap E₁ = E₁ ∧ z2Swap E₂ = E₂ ∧
        (∀ i : Fin 14, 0 < E₁ i) ∧ (∀ i : Fin 14, 0 < E₂ i) ∧
        vectorField q E₁ = 0 ∧ vectorField q E₂ = 0 := by
  have hd := hasDerivAt_symmResidual_bifParams_zero p
  have hD_pos : 0 < (p.κ * p.dfeS ^ 2 / (4 * p.γbar ^ 2)) * exactBifA p 1 1 1 1 := by
    have h1 := p.κ_pos; have h2 := p.dfeS_pos; have h3 := p.γbar_pos
    positivity
  have hslope := hd.tendsto_slope_zero_right
  rw [symmResidual_bifParams_zero] at hslope
  have hev_slope : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < (x⁻¹ • (symmResidual (bifParams p) (0 + x) - 0)) :=
    hslope.eventually (Ioi_mem_nhds hD_pos)
  have hev_lt : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < alphaStar p / 2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith [alphaStar_pos p]))
  obtain ⟨x₁, ⟨hx₁_lt_half, hx₁_slope⟩, hx₁_mem⟩ :=
    ((hev_lt.and hev_slope).and self_mem_nhdsWithin).exists
  have hx₁_pos : 0 < x₁ := hx₁_mem
  have hx₁_res : 0 < symmResidual (bifParams p) x₁ := by
    have h1 : 0 < symmResidual (bifParams p) x₁ / x₁ := by
      simpa [smul_eq_mul, inv_mul_eq_div] using hx₁_slope
    exact (div_pos_iff_of_pos_right hx₁_pos).1 h1
  have hcont_α := continuousAt_symmResidualAtAlpha p hx₁_pos.le
  have hval_α : 0 < symmResidualAtAlpha p (alphaStar p) x₁ := by
    rw [← symmResidual_withAlpha_eq p (alphaStar_pos p) x₁, ← bifParams_def]
    exact hx₁_res
  have hev_α : ∀ᶠ α in 𝓝 (alphaStar p), 0 < symmResidualAtAlpha p α x₁ :=
    hcont_α.eventually (Ioi_mem_nhds hval_α)
  have hev_gt : ∀ᶠ α in 𝓝 (alphaStar p), alphaStar p / 2 < α :=
    Ioi_mem_nhds (by linarith [alphaStar_pos p])
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 (hev_gt.and hev_α)
  let α₀ := max (alphaStar p / 2) (alphaStar p - δ / 2)
  have hα₀_lt : α₀ < alphaStar p := max_lt (by linarith [alphaStar_pos p]) (by linarith)
  have hα₀_ge : alphaStar p / 2 ≤ α₀ := le_max_left _ _
  have hα₀_pos : 0 < α₀ := lt_of_lt_of_le (by linarith [alphaStar_pos p]) hα₀_ge
  refine ⟨α₀, ⟨hα₀_pos, hα₀_lt⟩, fun α hα_Ioo hα_pos ↦ ?_⟩
  have hdist : dist α (alphaStar p) < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.2 hα_Ioo.2)]
    have hge : alphaStar p - δ / 2 ≤ α := (le_max_right _ _).trans hα_Ioo.1.le
    linarith
  have hmem := hδ hdist
  let q := p.withAlpha α hα_pos
  have hR0 : q.R0 < 1 := by
    rw [ModelParams.R0_lt_one_iff]
    simp only [q, ModelParams.withAlpha_α, ModelParams.withAlpha_β, ModelParams.withAlpha_κ,
      ModelParams.withAlpha_γbar]
    have hlt_mul := mul_lt_mul_of_pos_right hα_Ioo.2 p.β_pos
    rwa [alphaStar_def, div_mul_cancel₀ _ p.β_pos.ne'] at hlt_mul
  have hx₁_lt_α : x₁ < q.α := by
    change x₁ < α
    linarith [hα₀_ge, hα_Ioo.1]
  have hx₁_q : 0 < symmResidual q x₁ := by
    rw [show q = p.withAlpha α hα_pos from rfl, symmResidual_withAlpha_eq]
    exact hmem.2
  exact ⟨hR0, isAsympStableOn_dfe_of_R0_lt_one q hR0,
    dfe_locally_asymptotically_stable_of_R0_lt_one q hR0,
    two_equilibria_of_symmResidual_sign_change q hx₁_pos hx₁_lt_α hR0 hx₁_q⟩

/-- $\alpha$-parameterized vector field $F(\alpha, x)$ of the two-strain dengue ODE, equal to
`vectorField (p.withAlpha α hα) x` for $\alpha > 0$ (and `0` outside the physical parameter ray
$\alpha > 0$). -/
noncomputable def parametricVectorField (p : ModelParams) : ℝ × DengueState → DengueState :=
  fun q ↦ if hα : 0 < q.1 then vectorField (p.withAlpha q.1 hα) q.2 else 0

/-- Definitional unfolding of `parametricVectorField`. -/
lemma parametricVectorField_def (p : ModelParams) (q : ℝ × DengueState) :
    parametricVectorField p q =
      if hα : 0 < q.1 then vectorField (p.withAlpha q.1 hα) q.2 else 0 := by rfl

/-- Evaluation of `parametricVectorField p` for `α > 0`. -/
lemma parametricVectorField_of_pos (p : ModelParams) {α : ℝ} (hα : 0 < α) (x : DengueState) :
    parametricVectorField p (α, x) = vectorField (p.withAlpha α hα) x := by
  simp [parametricVectorField_def, hα]

private lemma exists_alpha_symmResidual_eq_zero (p : ModelParams) (n : ℕ) :
    let ε := alphaStar p / (2 * ((n : ℝ) + 1))
    ∃ x ∈ Ioo 0 ε, ∃ α ∈ Ioo (alphaStar p - ε) (alphaStar p + ε), ∃ hα : 0 < α,
      symmResidual (p.withAlpha α hα) x = 0 := by
  intro ε
  have ha := alphaStar_pos p
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le : ε ≤ alphaStar p / 2 := by
    dsimp [ε]
    exact div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
  let αL := alphaStar p - ε / 2
  let αR := alphaStar p + ε / 2
  have hαL_pos : 0 < αL := by dsimp [αL]; linarith
  have hαR_pos : 0 < αR := by dsimp [αR]; linarith
  have hL0 : symmResidual (p.withAlpha αL hαL_pos) 0 < 0 := by
    apply symmResidual_lt_of_R0_lt_one
    rw [ModelParams.R0_lt_one_iff]
    simp only [ModelParams.withAlpha_α, ModelParams.withAlpha_β, ModelParams.withAlpha_κ,
      ModelParams.withAlpha_γbar]
    have hlt : αL < alphaStar p := by dsimp [αL]; linarith
    have hmul := mul_lt_mul_of_pos_right hlt p.β_pos
    rwa [alphaStar_def, div_mul_cancel₀ _ p.β_pos.ne'] at hmul
  have hR0 : 0 < symmResidual (p.withAlpha αR hαR_pos) 0 := by
    rw [symmResidual_zero]
    simp only [ModelParams.withAlpha_dfeS, ModelParams.withAlpha_γbar, ModelParams.withAlpha_α,
      ModelParams.withAlpha_β, ModelParams.withAlpha_κ]
    have hgt : alphaStar p < αR := by dsimp [αR]; linarith
    have hmul := mul_lt_mul_of_pos_right hgt p.β_pos
    rw [alphaStar_def, div_mul_cancel₀ _ p.β_pos.ne'] at hmul
    exact mul_pos (div_pos p.dfeS_pos p.γbar_pos) (sub_pos.2 hmul)
  have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
  have hcL := (continuousOn_symmResidual (p.withAlpha αL hαL_pos)).continuousWithinAt h0_mem
  have hcR := (continuousOn_symmResidual (p.withAlpha αR hαR_pos)).continuousWithinAt h0_mem
  have hevL : ∀ᶠ x in 𝓝[≥] (0 : ℝ), symmResidual (p.withAlpha αL hαL_pos) x < 0 :=
    hcL.eventually (Iio_mem_nhds hL0)
  have hevR : ∀ᶠ x in 𝓝[≥] (0 : ℝ), 0 < symmResidual (p.withAlpha αR hαR_pos) x :=
    hcR.eventually (Ioi_mem_nhds hR0)
  have hev_lt : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < ε :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε_pos)
  have hevL' : ∀ᶠ x in 𝓝[>] (0 : ℝ), symmResidual (p.withAlpha αL hαL_pos) x < 0 :=
    hevL.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hevR' : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < symmResidual (p.withAlpha αR hαR_pos) x :=
    hevR.filter_mono (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  obtain ⟨x, ⟨⟨hx_lt, hxL⟩, hxR⟩, hx_pos_mem⟩ :=
    (((hev_lt.and hevL').and hevR').and self_mem_nhdsWithin).exists
  have hx_pos : 0 < x := hx_pos_mem
  have hcont_α : ContinuousOn (fun α : ℝ ↦ symmResidualAtAlpha p α x) (uIcc αL αR) := by
    have hle_LR : αL ≤ αR := by dsimp [αL, αR]; linarith
    rw [uIcc_of_le hle_LR]
    intro α hα_mem
    have hα_pos : 0 < α := lt_of_lt_of_le hαL_pos hα_mem.1
    have hsp : ContinuousAt (fun r : ℝ ↦ p.σ / r) α :=
      continuousAt_const.div continuousAt_id hα_pos.ne'
    have hmp0 : p.μ + (p.σ / α) * x ≠ 0 := by
      have : 0 ≤ (p.σ / α) * x := mul_nonneg (div_nonneg p.σ_pos.le hα_pos.le) hx_pos.le
      linarith [p.μ_pos]
    have hden2 : ContinuousAt (fun r : ℝ ↦ p.μ + (p.σ / r) * x) α :=
      continuousAt_const.add (hsp.mul continuousAt_const)
    have hsg : ContinuousAt (fun r : ℝ ↦
        (p.ΛN / (p.γbar * (p.μ + 2 * x))) *
          (1 + (p.σ / r) * symmQ p * x / (p.μ + (p.σ / r) * x))) α :=
      continuousAt_const.mul (continuousAt_const.add
        (((hsp.mul continuousAt_const).mul continuousAt_const).div hden2 hmp0))
    have hden_i12_ne : p.νbar * p.γbar * p.δbar * (p.μ + 2 * x) *
        (p.μ + (p.σ / α) * x) ≠ 0 := by
      have h1 : 0 < p.μ + 2 * x := by linarith [p.μ_pos]
      have h2 : 0 < p.μ + (p.σ / α) * x := by
        have : 0 ≤ (p.σ / α) * x := mul_nonneg (div_nonneg p.σ_pos.le hα_pos.le) hx_pos.le
        linarith [p.μ_pos]
      have := p.νbar_pos; have := p.γbar_pos; have := p.δbar_pos
      positivity
    have hi12 : ContinuousAt (fun r : ℝ ↦
        ((p.σ / r) * p.ν * p.γ * p.ΛN * x ^ 2) /
          (p.νbar * p.γbar * p.δbar * (p.μ + 2 * x) * (p.μ + (p.σ / r) * x))) α :=
      ((((hsp.mul continuousAt_const).mul continuousAt_const).mul
        continuousAt_const).mul continuousAt_const).div
          (continuousAt_const.mul hden2) hden_i12_ne
    have hsn : ContinuousAt (fun r : ℝ ↦
        (p.ΛN - 2 * p.δ * (((p.σ / r) * p.ν * p.γ * p.ΛN * x ^ 2) /
          (p.νbar * p.γbar * p.δbar * (p.μ + 2 * x) * (p.μ + (p.σ / r) * x)))) / p.μ) α :=
      (continuousAt_const.sub (continuousAt_const.mul hi12)).div_const p.μ
    exact ((((continuousAt_id.sub continuousAt_const).mul continuousAt_const).mul hsg).sub
      (continuousAt_const.mul hsn)).continuousWithinAt
  rw [symmResidual_withAlpha_eq p hαL_pos x] at hxL
  rw [symmResidual_withAlpha_eq p hαR_pos x] at hxR
  have hmem0 : (0 : ℝ) ∈ uIcc (symmResidualAtAlpha p αL x) (symmResidualAtAlpha p αR x) :=
    uIcc_of_le (hxL.le.trans hxR.le) ▸ ⟨hxL.le, hxR.le⟩
  obtain ⟨α, hα_uIcc, hα_eq⟩ := intermediate_value_uIcc hcont_α hmem0
  have hle_LR : αL ≤ αR := by dsimp [αL, αR]; linarith
  have hα_Icc : α ∈ Icc αL αR := by rwa [uIcc_of_le hle_LR] at hα_uIcc
  rcases hα_Icc with ⟨hα_ge, hα_le⟩
  have hα_pos : 0 < α := lt_of_lt_of_le hαL_pos hα_ge
  refine ⟨x, ⟨hx_pos, hx_lt⟩, α, ⟨by dsimp [αL] at hα_ge; linarith,
    by dsimp [αR] at hα_le; linarith⟩, hα_pos, ?_⟩
  rwa [symmResidual_withAlpha_eq p hα_pos x]

private lemma tendsto_symmTwoStrainState_dfe (p : ModelParams)
    {αs xs : ℕ → ℝ} (hα_pos : ∀ n, 0 < αs n) (hx_pos : ∀ n, 0 < xs n)
    (hα_tend : Tendsto αs atTop (𝓝 (alphaStar p)))
    (hx_tend : Tendsto xs atTop (𝓝 0)) :
    Tendsto (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n))
      atTop (𝓝 p.dfe) := by
  have hcoord : Tendsto
      (fun n (i : Fin 14) ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) i)
      atTop (𝓝 (fun i : Fin 14 ↦ p.dfe i)) := by
    rw [tendsto_pi_nhds]
    intro i
    have ha := alphaStar_pos p
    have hμ := p.μ_pos; have hκ := p.κ_pos; have hγb := p.γbar_pos
    have hνb := p.νbar_pos; have hδb := p.δbar_pos
    have hsp : Tendsto (fun n ↦ p.σ / αs n) atTop (𝓝 (p.σ / alphaStar p)) :=
      tendsto_const_nhds.div hα_tend ha.ne'
    have hm2 : Tendsto (fun n ↦ p.μ + 2 * xs n) atTop (𝓝 p.μ) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hx_tend)
    have hmp : Tendsto (fun n ↦ p.μ + (p.σ / αs n) * xs n) atTop (𝓝 p.μ) := by
      simpa using tendsto_const_nhds.add (hsp.mul hx_tend)
    have hI1 : Tendsto (fun n ↦ symmI1 (p.withAlpha (αs n) (hα_pos n)) (xs n))
        atTop (𝓝 0) := by
      have hfun : (fun n ↦ symmI1 (p.withAlpha (αs n) (hα_pos n)) (xs n)) =
          fun n ↦ (p.ΛN * xs n) / (p.γbar * (p.μ + 2 * xs n)) := by
        ext n; rw [symmI1_def]; rfl
      rw [hfun]
      have hnum : Tendsto (fun n ↦ p.ΛN * xs n) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hx_tend
      have hden : Tendsto (fun n ↦ p.γbar * (p.μ + 2 * xs n)) atTop (𝓝 (p.γbar * p.μ)) :=
        tendsto_const_nhds.mul hm2
      simpa [Pi.div_def] using hnum.div hden (mul_pos hγb hμ).ne'
    have hR1 : Tendsto (fun n ↦ symmR1 (p.withAlpha (αs n) (hα_pos n)) (xs n))
        atTop (𝓝 0) := by
      have hfun : (fun n ↦ symmR1 (p.withAlpha (αs n) (hα_pos n)) (xs n)) =
          fun n ↦ (p.γ * p.ΛN * xs n) / (p.νbar * p.γbar * (p.μ + 2 * xs n)) := by
        ext n; rw [symmR1_def]; rfl
      rw [hfun]
      have hnum : Tendsto (fun n ↦ p.γ * p.ΛN * xs n) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hx_tend
      have hden : Tendsto (fun n ↦ p.νbar * p.γbar * (p.μ + 2 * xs n))
          atTop (𝓝 (p.νbar * p.γbar * p.μ)) :=
        tendsto_const_nhds.mul hm2
      simpa [Pi.div_def] using hnum.div hden (mul_pos (mul_pos hνb hγb) hμ).ne'
    have hS1 : Tendsto (fun n ↦ symmS1 (p.withAlpha (αs n) (hα_pos n)) (xs n))
        atTop (𝓝 0) := by
      have hfun : (fun n ↦ symmS1 (p.withAlpha (αs n) (hα_pos n)) (xs n)) =
          fun n ↦ (p.ν * p.γ * p.ΛN * xs n) /
            (p.νbar * p.γbar * (p.μ + 2 * xs n) * (p.μ + (p.σ / αs n) * xs n)) := by
        ext n; rw [symmS1_def, symmP_def]; rfl
      rw [hfun]
      have hnum : Tendsto (fun n ↦ p.ν * p.γ * p.ΛN * xs n) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hx_tend
      have hden : Tendsto (fun n ↦ p.νbar * p.γbar * (p.μ + 2 * xs n) *
          (p.μ + (p.σ / αs n) * xs n)) atTop (𝓝 ((p.νbar * p.γbar * p.μ) * p.μ)) :=
        (tendsto_const_nhds.mul hm2).mul hmp
      simpa [Pi.div_def] using hnum.div hden (mul_pos (mul_pos (mul_pos hνb hγb) hμ) hμ).ne'
    have hI12 : Tendsto (fun n ↦ symmI12 (p.withAlpha (αs n) (hα_pos n)) (xs n))
        atTop (𝓝 0) := by
      have hfun : (fun n ↦ symmI12 (p.withAlpha (αs n) (hα_pos n)) (xs n)) =
          fun n ↦ ((p.σ / αs n) * p.ν * p.γ * p.ΛN * xs n ^ 2) /
            (p.νbar * p.γbar * p.δbar * (p.μ + 2 * xs n) * (p.μ + (p.σ / αs n) * xs n)) := by
        ext n; rw [symmI12_def, symmP_def]; rfl
      rw [hfun]
      have hnum : Tendsto (fun n ↦ (p.σ / αs n) * p.ν * p.γ * p.ΛN * xs n ^ 2)
          atTop (𝓝 0) := by
        simpa using ((((hsp.mul tendsto_const_nhds).mul tendsto_const_nhds).mul
          tendsto_const_nhds).mul (hx_tend.pow 2))
      have hden : Tendsto (fun n ↦ p.νbar * p.γbar * p.δbar * (p.μ + 2 * xs n) *
          (p.μ + (p.σ / αs n) * xs n)) atTop (𝓝 ((p.νbar * p.γbar * p.δbar * p.μ) * p.μ)) :=
        (tendsto_const_nhds.mul hm2).mul hmp
      simpa [Pi.div_def] using
        hnum.div hden (mul_pos (mul_pos (mul_pos (mul_pos hνb hγb) hδb) hμ) hμ).ne'
    have hR : Tendsto (fun n ↦ symmR (p.withAlpha (αs n) (hα_pos n)) (xs n))
        atTop (𝓝 0) := by
      have hfun : (fun n ↦ symmR (p.withAlpha (αs n) (hα_pos n)) (xs n)) =
          fun n ↦ (2 * p.γ / p.μ) * symmI12 (p.withAlpha (αs n) (hα_pos n)) (xs n) := by
        ext n
        rw [symmR_def, symmI12_def]
        simp only [ModelParams.withAlpha_γ, ModelParams.withAlpha_μ, ModelParams.withAlpha_ν,
          ModelParams.withAlpha_ΛN, ModelParams.withAlpha_νbar, ModelParams.withAlpha_γbar,
          ModelParams.withAlpha_δbar]
        rw [div_mul_div_comm]
        exact congrArg₂ (· / ·) (by ring) (by ring)
      rw [hfun]
      simpa using tendsto_const_nhds.mul hI12
    have hF : Tendsto (fun n ↦ symmF (p.withAlpha (αs n) (hα_pos n)) (xs n))
        atTop (𝓝 0) := by
      have hfun : (fun n ↦ symmF (p.withAlpha (αs n) (hα_pos n)) (xs n)) =
          fun n ↦ symmI1 (p.withAlpha (αs n) (hα_pos n)) (xs n) +
            symmI12 (p.withAlpha (αs n) (hα_pos n)) (xs n) := by
        ext n; exact symmF_eq_add _ (hx_pos n).le
      rw [hfun]; simpa using hI1.add hI12
    have hN : Tendsto (fun n ↦ symmHumanPop (p.withAlpha (αs n) (hα_pos n)) (xs n))
        atTop (𝓝 p.dfeS) := by
      have hfun : (fun n ↦ symmHumanPop (p.withAlpha (αs n) (hα_pos n)) (xs n)) =
          fun n ↦ (p.ΛN - 2 * p.δ * symmI12 (p.withAlpha (αs n) (hα_pos n)) (xs n)) / p.μ := by
        ext n; simp [symmHumanPop_def]
      rw [hfun, ModelParams.dfeS_def]
      simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul hI12)).div_const p.μ
    have hb : Tendsto (fun n ↦
        (p.β / symmHumanPop (p.withAlpha (αs n) (hα_pos n)) (xs n)) *
          symmF (p.withAlpha (αs n) (hα_pos n)) (xs n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div hN p.dfeS_pos.ne').mul hF
    have hU : Tendsto (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 10)
        atTop (𝓝 p.dfeU) := by
      have hfun : (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 10) =
          fun n ↦ p.ΛM / (p.κ + 2 * ((p.β / symmHumanPop (p.withAlpha (αs n) (hα_pos n)) (xs n)) *
            symmF (p.withAlpha (αs n) (hα_pos n)) (xs n))) := by
        ext n
        rw [symmTwoStrainState_10, ModelParams.withAlpha_ΛM, ModelParams.withAlpha_κ,
          ModelParams.withAlpha_β, mul_assoc]
      rw [hfun, ModelParams.dfeU_def]
      have hden : Tendsto (fun n ↦ p.κ + 2 *
          ((p.β / symmHumanPop (p.withAlpha (αs n) (hα_pos n)) (xs n)) *
            symmF (p.withAlpha (αs n) (hα_pos n)) (xs n))) atTop (𝓝 p.κ) := by
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hb)
      exact tendsto_const_nhds.div hden hκ.ne'
    have hV1 : Tendsto (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 11)
        atTop (𝓝 0) := by
      have hfun : (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 11) =
          fun n ↦ (((p.β / symmHumanPop (p.withAlpha (αs n) (hα_pos n)) (xs n)) *
            symmF (p.withAlpha (αs n) (hα_pos n)) (xs n)) *
            symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 10) /
            (p.κ + (p.β / symmHumanPop (p.withAlpha (αs n) (hα_pos n)) (xs n)) *
              symmF (p.withAlpha (αs n) (hα_pos n)) (xs n)) := by
        ext n
        rw [symmTwoStrainState_11, symmTwoStrainState_10, ModelParams.withAlpha_β,
          ModelParams.withAlpha_κ, ModelParams.withAlpha_ΛM]
        exact congrArg₂ (· / ·) (by ring) rfl
      rw [hfun]
      have hden : Tendsto (fun n ↦ p.κ +
          (p.β / symmHumanPop (p.withAlpha (αs n) (hα_pos n)) (xs n)) *
            symmF (p.withAlpha (αs n) (hα_pos n)) (xs n)) atTop (𝓝 p.κ) := by
        simpa using tendsto_const_nhds.add hb
      simpa [Pi.div_def] using (hb.mul hU).div hden hκ.ne'
    have hV12 : Tendsto (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 13)
        atTop (𝓝 0) := by
      have hfun : (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 13) =
          fun n ↦ (2 / p.κ) * (((p.β / symmHumanPop (p.withAlpha (αs n) (hα_pos n)) (xs n)) *
            symmF (p.withAlpha (αs n) (hα_pos n)) (xs n)) *
            symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 11) := by
        ext n
        rw [symmTwoStrainState_13, ModelParams.withAlpha_β, ModelParams.withAlpha_κ]
        ring
      rw [hfun]
      simpa using tendsto_const_nhds.mul (hb.mul hV1)
    fin_cases i
    · change Tendsto (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 0)
        atTop (𝓝 (p.dfe 0))
      have hfun : (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 0) =
          fun n ↦ p.ΛN / (p.μ + 2 * xs n) := by ext n; simp
      rw [hfun, ModelParams.dfe_0, ModelParams.dfeS_def]
      exact tendsto_const_nhds.div hm2 hμ.ne'
    · change Tendsto (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 1)
        atTop (𝓝 (p.dfe 1))
      simp only [symmTwoStrainState_1, ModelParams.dfe_1]; exact hI1
    · change Tendsto (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 2)
        atTop (𝓝 (p.dfe 2))
      simp only [symmTwoStrainState_2, ModelParams.dfe_2]; exact hI1
    · change Tendsto (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 3)
        atTop (𝓝 (p.dfe 3))
      simp only [symmTwoStrainState_3, ModelParams.dfe_3]; exact hR1
    · change Tendsto (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 4)
        atTop (𝓝 (p.dfe 4))
      simp only [symmTwoStrainState_4, ModelParams.dfe_4]; exact hR1
    · change Tendsto (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 5)
        atTop (𝓝 (p.dfe 5))
      simp only [symmTwoStrainState_5, ModelParams.dfe_5]; exact hS1
    · change Tendsto (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 6)
        atTop (𝓝 (p.dfe 6))
      simp only [symmTwoStrainState_6, ModelParams.dfe_6]; exact hS1
    · change Tendsto (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 7)
        atTop (𝓝 (p.dfe 7))
      simp only [symmTwoStrainState_7, ModelParams.dfe_7]; exact hI12
    · change Tendsto (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 8)
        atTop (𝓝 (p.dfe 8))
      simp only [symmTwoStrainState_8, ModelParams.dfe_8]; exact hI12
    · change Tendsto (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 9)
        atTop (𝓝 (p.dfe 9))
      simp only [symmTwoStrainState_9, ModelParams.dfe_9]; exact hR
    · change Tendsto (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 10)
        atTop (𝓝 (p.dfe 10))
      rw [ModelParams.dfe_10]; exact hU
    · change Tendsto (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 11)
        atTop (𝓝 (p.dfe 11))
      rw [ModelParams.dfe_11]; exact hV1
    · change Tendsto (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 12)
        atTop (𝓝 (p.dfe 12))
      have hfun : (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 12) =
          fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 11 := by
        ext n; simp
      rw [hfun, ModelParams.dfe_12]; exact hV1
    · change Tendsto (fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) 13)
        atTop (𝓝 (p.dfe 13))
      rw [ModelParams.dfe_13]; exact hV12
  have hcomp := (EuclideanSpace.equiv (Fin 14) ℝ).symm.continuous.continuousAt.tendsto.comp hcoord
  have hfun_eq : (⇑(EuclideanSpace.equiv (Fin 14) ℝ).symm ∘
      fun n (i : Fin 14) ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) i) =
      fun n ↦ symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n) := by
    ext n i; rfl
  have hdfe_eq : (EuclideanSpace.equiv (Fin 14) ℝ).symm (fun i : Fin 14 ↦ p.dfe i) = p.dfe := by
    ext i; rfl
  rwa [hfun_eq, hdfe_eq] at hcomp

/-- **Canonical `Bifurcation.IsBifurcationPointAlong` branching at $\alpha^*$ (`Section 3.5`)**:
for every admissible parameter bundle `p : ModelParams` (regardless of whether the bifurcation is
forward or backward), the critical transmission rate `alphaStar p` is a canonical bifurcation
point of `parametricVectorField p` along the trivial disease-free equilibrium branch
`fun _ ↦ p.dfe`. -/
theorem isBifurcationPointAlong_dfe_alphaStar (p : ModelParams) :
    Bifurcation.IsBifurcationPointAlong (parametricVectorField p) (fun _ ↦ p.dfe)
      (alphaStar p) := by
  rw [Bifurcation.isBifurcationPointAlong_iff_exists_seq]
  refine ⟨?_, ?_⟩
  · rw [parametricVectorField_of_pos p (alphaStar_pos p)]
    simpa only [ModelParams.withAlpha_dfe] using
      vectorField_dfe_eq_zero (p.withAlpha (alphaStar p) (alphaStar_pos p))
  · choose xs hxs αs hαs hα_pos hres using exists_alpha_symmResidual_eq_zero p
    let Es : ℕ → DengueState := fun n ↦
      symmTwoStrainState (p.withAlpha (αs n) (hα_pos n)) (xs n)
    have hε_tend : Tendsto (fun n : ℕ ↦ alphaStar p / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) * ((n : ℝ) + 1)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop zero_lt_two
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)
    have hα_tend : Tendsto αs atTop (𝓝 (alphaStar p)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub hε_tend)
        (by simpa using tendsto_const_nhds.add hε_tend)
        (fun n ↦ (hαs n).1.le) (fun n ↦ (hαs n).2.le)
    have hx_tend : Tendsto xs atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε_tend
        (fun n ↦ (hxs n).1.le) (fun n ↦ (hxs n).2.le)
    refine ⟨αs, Es, hα_tend,
      tendsto_symmTwoStrainState_dfe p hα_pos (fun n ↦ (hxs n).1) hα_tend hx_tend, fun n ↦ ?_⟩
    obtain ⟨_, hpos_n, hvF_n, _, _⟩ :=
      vectorField_symmTwoStrainState_eq_zero (p.withAlpha (αs n) (hα_pos n)) (hxs n).1 (hres n)
    refine ⟨?_, ?_⟩
    · rw [parametricVectorField_of_pos p (hα_pos n)]
      exact hvF_n
    · intro heq
      have h1 := congrArg (fun z : DengueState ↦ z 1) heq
      simp only [ModelParams.dfe_1] at h1
      exact (hpos_n 1).ne' h1

end Papers.arxiv_2601_07403
