module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Burcu Gürbüz, Aytül Gökçe, Joseph Páez Chávez, Thomas Götz, "Modeling and analysis of a novel
   two-strain dengue epidemics model considering secondary infections with increased mortality",
   arXiv:2601.07403, https://arxiv.org/abs/2601.07403. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_07403.JacobianAppendix
public import Papers.arxiv_2601_07403.PopulationBounds

/-!
# One-Strain Endemic Equilibria and Appendix 1 Counterexample (`arXiv:2601.07403`, Section 3.3)

This module formalizes Section 3.3 of `arXiv:2601.07403` together with the Appendix 1 Jacobian
counterexample at a strictly positive one-strain endemic equilibrium:

1. **One-strain endemic equilibria (`Section 3.3`, lines 556–609)**:
   - Closed-form formulas for the strain-1-only endemic equilibrium
     `oneStrainEquilibrium1 p` ($E_1$, strain 2 absent) and the $\mathbb{Z}_2$-conjugate
     strain-2-only equilibrium `oneStrainEquilibrium2 p = z2Swap (oneStrainEquilibrium1 p)` ($E_2$,
     strain 1 absent), matching `\eqref{Eq:I1s}`–`\eqref{Eq:U0s}` and lines 595–600 (with
     $\Lambda_M$ on line 591 and $I_1^*, R_1^*, S_1^*$ on line 599).
   - Forward steady-state theorems `vectorField_oneStrainEquilibrium1` and
     `vectorField_oneStrainEquilibrium2`, plus exact positivity equivalences
     `oneStrainEquilibrium1_pos_iff` and `oneStrainEquilibrium2_pos_iff` (`↔ 1 < p.R0`).
   - Converse uniqueness theorems `eq_oneStrainEquilibrium1_of_equilibrium` and
     `eq_oneStrainEquilibrium2_of_equilibrium`: every admissible equilibrium with $I_1 > 0, I_2 = 0$
     (resp. $I_2 > 0, I_1 = 0$) coincides with `oneStrainEquilibrium1 p` (resp.
     `oneStrainEquilibrium2 p`).
2. **Appendix 1 Jacobian counterexample at a genuine positive equilibrium**:
   - Concrete admissible parameter bundle `appendixCounterexampleParams` ($\mathcal{R}_0^2 = 3 > 1$)
     for which all five discrepant entries `(12, 1)`, `(12, 9)`, `(13, 7)`, `(13, 8)`, `(13, 9)`
     (0-indexed; 1-indexed `(13, 2)`, `(13, 10)`, `(14, 8)`, `(14, 9)`, `(14, 10)`) of
     `printedAppendixJacobian` simultaneously disagree with the exact Fréchet derivative
     `genericJacobian` at `oneStrainEquilibrium2 appendixCounterexampleParams`.

## Main declarations

- `Papers.arxiv_2601_07403.oneStrainPhi`, `Papers.arxiv_2601_07403.oneStrainDenom`,
  `Papers.arxiv_2601_07403.oneStrainEquilibrium1`,
  `Papers.arxiv_2601_07403.oneStrainEquilibrium2`.
- `Papers.arxiv_2601_07403.oneStrainEquilibrium1_human_formulas`,
  `Papers.arxiv_2601_07403.vectorField_oneStrainEquilibrium1`,
  `Papers.arxiv_2601_07403.vectorField_oneStrainEquilibrium2`.
- `Papers.arxiv_2601_07403.oneStrainEquilibrium1_pos_iff`,
  `Papers.arxiv_2601_07403.oneStrainEquilibrium2_pos_iff`,
  `Papers.arxiv_2601_07403.eq_oneStrainEquilibrium1_of_equilibrium`,
  `Papers.arxiv_2601_07403.eq_oneStrainEquilibrium2_of_equilibrium`.
- `Papers.arxiv_2601_07403.appendixCounterexampleParams`,
  `Papers.arxiv_2601_07403.printedAppendixJacobian_ne_genericJacobian_all_five`.

## Source correspondence

Corresponds to `twostrainbg.tex`:
- Section 3.3 (lines 556–609, `\eqref{Eq:I1s}`–`\eqref{Eq:U0s}`).
- Appendix 1 (`\label{Sec:Appendix1}`, lines 921, 958, 960).

## Formalization Notes

1. In Section 3.3 (`twostrainbg.tex`, lines 591, 599, 608), minor typographical slips write
   $\lambda_M$ for $\Lambda_M$ in `\eqref{Eq:U0s}`, subscripts $I_2^*, R_2^*, S_2^*$ for
   $I_1^*, R_1^*, S_1^*$ on line 599, and "the second dengue strain is absent ($E_2$)" on line 608.
2. In Appendix 1 (`twostrainbg.tex`, lines 921, 958, 960), all five discrepant entries of
   `printedAppendixJacobian` simultaneously disagree with `genericJacobian` at the strictly positive
   equilibrium `oneStrainEquilibrium2 appendixCounterexampleParams`.
-/

public section

namespace Papers.arxiv_2601_07403

/-! ### Section 3.3: One-Strain Endemic Equilibria $E_1$ and $E_2$ -/

/-- Auxiliary vector force-of-infection rate
$\varphi = \frac{\alpha \beta \mu}{\bar{\gamma} \bar{\alpha}}
  \left(1 - \frac{1}{\mathcal{R}_0^2}\right)
  = \frac{\mu (\alpha \beta - \kappa \bar{\gamma})}{\bar{\gamma} \bar{\alpha}}$
at the one-strain equilibrium (`\eqref{Eq:U0s}`). -/
noncomputable def oneStrainPhi (p : ModelParams) : ℝ :=
  (p.α * p.β * p.μ / (p.γbar * p.αbar)) * (1 - 1 / p.R0Sq)

/-- Definitional unfolding of `oneStrainPhi`. -/
lemma oneStrainPhi_def (p : ModelParams) :
    oneStrainPhi p = (p.α * p.β * p.μ / (p.γbar * p.αbar)) * (1 - 1 / p.R0Sq) := by rfl

lemma oneStrainPhi_eq (p : ModelParams) :
    oneStrainPhi p = p.μ * (p.α * p.β - p.κ * p.γbar) / (p.γbar * p.αbar) := by
  have hα := p.α_pos.ne'
  have hβ := p.β_pos.ne'
  have hγ := p.γbar_pos.ne'
  have hαb := p.αbar_pos.ne'
  have hκ := p.κ_pos.ne'
  rw [oneStrainPhi, ModelParams.R0Sq_def]
  field_simp [hα, hβ, hγ, hαb, hκ]

lemma oneStrainPhi_pos_iff (p : ModelParams) : 0 < oneStrainPhi p ↔ 1 < p.R0 := by
  rw [oneStrainPhi_eq, p.one_lt_R0_iff]
  have hden : 0 < p.γbar * p.αbar := mul_pos p.γbar_pos p.αbar_pos
  rw [div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left p.μ_pos, sub_pos]

lemma kappa_add_oneStrainPhi_eq (p : ModelParams) :
    p.κ + oneStrainPhi p =
      p.α * (p.κ * p.γbar + p.β * p.μ) / (p.γbar * p.αbar) := by
  have hγ := p.γbar_pos.ne'
  have hαb : p.α + p.μ ≠ 0 := by rw [← p.αbar_def]; exact p.αbar_pos.ne'
  rw [oneStrainPhi_eq, p.αbar_def]
  field_simp [hγ, hαb]
  ring

lemma kappa_add_oneStrainPhi_pos (p : ModelParams) : 0 < p.κ + oneStrainPhi p := by
  rw [kappa_add_oneStrainPhi_eq]
  have h1 := p.α_pos; have h2 := p.κ_pos; have h3 := p.γbar_pos
  have h4 := p.β_pos; have h5 := p.μ_pos; have h6 := p.αbar_pos
  positivity

/-- Denominator $\mu (\kappa + \varphi) + \alpha \varphi$ appearing in the closed-form human
components of $E_1$ (`twostrainbg.tex`, line 599). -/
noncomputable def oneStrainDenom (p : ModelParams) : ℝ :=
  p.μ * (p.κ + oneStrainPhi p) + p.α * oneStrainPhi p

/-- Definitional unfolding of `oneStrainDenom`. -/
lemma oneStrainDenom_def (p : ModelParams) :
    oneStrainDenom p = p.μ * (p.κ + oneStrainPhi p) + p.α * oneStrainPhi p := by rfl

lemma oneStrainDenom_eq (p : ModelParams) :
    oneStrainDenom p = p.α * p.β * p.μ / p.γbar := by
  have hγ := p.γbar_pos.ne'
  have hαb := p.αbar_pos.ne'
  rw [oneStrainDenom, kappa_add_oneStrainPhi_eq, oneStrainPhi_eq]
  have hexp : p.μ * (p.α * (p.κ * p.γbar + p.β * p.μ) / (p.γbar * p.αbar)) +
      p.α * (p.μ * (p.α * p.β - p.κ * p.γbar) / (p.γbar * p.αbar)) =
      (p.α * p.β * p.μ * (p.α + p.μ)) / (p.γbar * p.αbar) := by
    field_simp [hγ, hαb]; ring
  rw [hexp, ← p.αbar_def]
  field_simp [hγ, hαb]

lemma oneStrainDenom_pos (p : ModelParams) : 0 < oneStrainDenom p := by
  rw [oneStrainDenom_eq]
  have h1 := p.α_pos; have h2 := p.β_pos; have h3 := p.μ_pos; have h4 := p.γbar_pos
  positivity

/-- Strain-1 endemic equilibrium
$E_1 = (S_{01}^*, I_1^*, 0, R_1^*, 0, S_1^*, 0, 0, 0, 0, U_0^*, V_1^*, 0, 0)$
with strain 2 absent (`twostrainbg.tex`, lines 560, 591–600). -/
noncomputable def oneStrainEquilibrium1 (p : ModelParams) : DengueState :=
  let φ := oneStrainPhi p
  let d := oneStrainDenom p
  let s01 := p.ΛN * (p.κ + φ) / d
  let i1 := p.ΛN * p.α * φ / (p.γbar * d)
  let r1 := (p.γ / p.νbar) * i1
  let s1 := (p.ν * p.γ / (p.νbar * p.μ)) * i1
  let u0 := p.ΛM / (p.κ + φ)
  let v1 := p.ΛM * φ / (p.κ * (p.κ + φ))
  stateVec s01 i1 0 r1 0 s1 0 0 0 0 u0 v1 0 0

@[simp] lemma oneStrainEquilibrium1_0 (p : ModelParams) :
    oneStrainEquilibrium1 p 0 = p.ΛN * (p.κ + oneStrainPhi p) / oneStrainDenom p := by rfl
@[simp] lemma oneStrainEquilibrium1_1 (p : ModelParams) :
    oneStrainEquilibrium1 p 1 = p.ΛN * p.α * oneStrainPhi p / (p.γbar * oneStrainDenom p) := by rfl
@[simp] lemma oneStrainEquilibrium1_2 (p : ModelParams) : oneStrainEquilibrium1 p 2 = 0 := by rfl
@[simp] lemma oneStrainEquilibrium1_3 (p : ModelParams) :
    oneStrainEquilibrium1 p 3 = (p.γ / p.νbar) * oneStrainEquilibrium1 p 1 := by rfl
@[simp] lemma oneStrainEquilibrium1_4 (p : ModelParams) : oneStrainEquilibrium1 p 4 = 0 := by rfl
@[simp] lemma oneStrainEquilibrium1_5 (p : ModelParams) :
    oneStrainEquilibrium1 p 5 = (p.ν * p.γ / (p.νbar * p.μ)) * oneStrainEquilibrium1 p 1 := by rfl
@[simp] lemma oneStrainEquilibrium1_6 (p : ModelParams) : oneStrainEquilibrium1 p 6 = 0 := by rfl
@[simp] lemma oneStrainEquilibrium1_7 (p : ModelParams) : oneStrainEquilibrium1 p 7 = 0 := by rfl
@[simp] lemma oneStrainEquilibrium1_8 (p : ModelParams) : oneStrainEquilibrium1 p 8 = 0 := by rfl
@[simp] lemma oneStrainEquilibrium1_9 (p : ModelParams) : oneStrainEquilibrium1 p 9 = 0 := by rfl
@[simp] lemma oneStrainEquilibrium1_10 (p : ModelParams) :
    oneStrainEquilibrium1 p 10 = p.ΛM / (p.κ + oneStrainPhi p) := by rfl
@[simp] lemma oneStrainEquilibrium1_11 (p : ModelParams) :
    oneStrainEquilibrium1 p 11 = p.ΛM * oneStrainPhi p / (p.κ * (p.κ + oneStrainPhi p)) := by rfl
@[simp] lemma oneStrainEquilibrium1_12 (p : ModelParams) : oneStrainEquilibrium1 p 12 = 0 := by rfl
@[simp] lemma oneStrainEquilibrium1_13 (p : ModelParams) : oneStrainEquilibrium1 p 13 = 0 := by rfl

/-- Strain-2 endemic equilibrium $E_2 = \mathcal{S}(E_1)$ obtained from `oneStrainEquilibrium1`
via the $\mathbb{Z}_2$ strain-exchange symmetry `z2Swap` (`twostrainbg.tex`, line 608). -/
noncomputable def oneStrainEquilibrium2 (p : ModelParams) : DengueState :=
  z2Swap (oneStrainEquilibrium1 p)

/-- Definitional unfolding of `oneStrainEquilibrium2`. -/
lemma oneStrainEquilibrium2_def (p : ModelParams) :
    oneStrainEquilibrium2 p = z2Swap (oneStrainEquilibrium1 p) := by rfl

@[simp] lemma oneStrainEquilibrium2_0 (p : ModelParams) :
    oneStrainEquilibrium2 p 0 = oneStrainEquilibrium1 p 0 := by
  rw [oneStrainEquilibrium2_def, z2Swap_0]
@[simp] lemma oneStrainEquilibrium2_1 (p : ModelParams) : oneStrainEquilibrium2 p 1 = 0 := by
  rw [oneStrainEquilibrium2_def, z2Swap_1, oneStrainEquilibrium1_2]
@[simp] lemma oneStrainEquilibrium2_2 (p : ModelParams) :
    oneStrainEquilibrium2 p 2 = oneStrainEquilibrium1 p 1 := by
  rw [oneStrainEquilibrium2_def, z2Swap_2]
@[simp] lemma oneStrainEquilibrium2_3 (p : ModelParams) : oneStrainEquilibrium2 p 3 = 0 := by
  rw [oneStrainEquilibrium2_def, z2Swap_3, oneStrainEquilibrium1_4]
@[simp] lemma oneStrainEquilibrium2_4 (p : ModelParams) :
    oneStrainEquilibrium2 p 4 = oneStrainEquilibrium1 p 3 := by
  rw [oneStrainEquilibrium2_def, z2Swap_4]
@[simp] lemma oneStrainEquilibrium2_5 (p : ModelParams) : oneStrainEquilibrium2 p 5 = 0 := by
  rw [oneStrainEquilibrium2_def, z2Swap_5, oneStrainEquilibrium1_6]
@[simp] lemma oneStrainEquilibrium2_6 (p : ModelParams) :
    oneStrainEquilibrium2 p 6 = oneStrainEquilibrium1 p 5 := by
  rw [oneStrainEquilibrium2_def, z2Swap_6]
@[simp] lemma oneStrainEquilibrium2_7 (p : ModelParams) : oneStrainEquilibrium2 p 7 = 0 := by
  rw [oneStrainEquilibrium2_def, z2Swap_7, oneStrainEquilibrium1_8]
@[simp] lemma oneStrainEquilibrium2_8 (p : ModelParams) : oneStrainEquilibrium2 p 8 = 0 := by
  rw [oneStrainEquilibrium2_def, z2Swap_8, oneStrainEquilibrium1_7]
@[simp] lemma oneStrainEquilibrium2_9 (p : ModelParams) : oneStrainEquilibrium2 p 9 = 0 := by
  rw [oneStrainEquilibrium2_def, z2Swap_9, oneStrainEquilibrium1_9]
@[simp] lemma oneStrainEquilibrium2_10 (p : ModelParams) :
    oneStrainEquilibrium2 p 10 = oneStrainEquilibrium1 p 10 := by
  rw [oneStrainEquilibrium2_def, z2Swap_10]
@[simp] lemma oneStrainEquilibrium2_11 (p : ModelParams) : oneStrainEquilibrium2 p 11 = 0 := by
  rw [oneStrainEquilibrium2_def, z2Swap_11, oneStrainEquilibrium1_12]
@[simp] lemma oneStrainEquilibrium2_12 (p : ModelParams) :
    oneStrainEquilibrium2 p 12 = oneStrainEquilibrium1 p 11 := by
  rw [oneStrainEquilibrium2_def, z2Swap_12]
@[simp] lemma oneStrainEquilibrium2_13 (p : ModelParams) : oneStrainEquilibrium2 p 13 = 0 := by
  rw [oneStrainEquilibrium2_def, z2Swap_13, oneStrainEquilibrium1_13]

@[simp]
lemma humanPop_oneStrainEquilibrium1 (p : ModelParams) :
    humanPop (oneStrainEquilibrium1 p) = p.dfeS := by
  have hd : oneStrainDenom p ≠ 0 := (oneStrainDenom_pos p).ne'
  have hν : p.ν + p.μ ≠ 0 := by rw [← p.νbar_def]; exact p.νbar_pos.ne'
  have hμ : p.μ ≠ 0 := p.μ_pos.ne'
  simp only [humanPop_def, oneStrainEquilibrium1_0, oneStrainEquilibrium1_1,
    oneStrainEquilibrium1_2, oneStrainEquilibrium1_3, oneStrainEquilibrium1_4,
    oneStrainEquilibrium1_5, oneStrainEquilibrium1_6, oneStrainEquilibrium1_7,
    oneStrainEquilibrium1_8, oneStrainEquilibrium1_9, ModelParams.dfeS_def]
  have hsum : 1 + p.γ / p.νbar + p.ν * p.γ / (p.νbar * p.μ) = p.γbar / p.μ := by
    rw [p.γbar_def, p.νbar_def]
    field_simp [hν, hμ]; ring
  have hprod : (p.γbar / p.μ) * (p.ΛN * p.α * oneStrainPhi p / (p.γbar * oneStrainDenom p)) =
      (p.ΛN * p.α * oneStrainPhi p) / (p.μ * oneStrainDenom p) := by
    have hγ := p.γbar_pos.ne'
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hμ (mul_ne_zero hγ hd)) (mul_ne_zero hμ hd)]
    ring
  calc p.ΛN * (p.κ + oneStrainPhi p) / oneStrainDenom p +
        p.ΛN * p.α * oneStrainPhi p / (p.γbar * oneStrainDenom p) + 0 +
        p.γ / p.νbar * (p.ΛN * p.α * oneStrainPhi p / (p.γbar * oneStrainDenom p)) + 0 +
        p.ν * p.γ / (p.νbar * p.μ) *
          (p.ΛN * p.α * oneStrainPhi p / (p.γbar * oneStrainDenom p)) +
        0 + 0 + 0 + 0
      = p.ΛN * (p.κ + oneStrainPhi p) / oneStrainDenom p +
          (1 + p.γ / p.νbar + p.ν * p.γ / (p.νbar * p.μ)) *
            (p.ΛN * p.α * oneStrainPhi p / (p.γbar * oneStrainDenom p)) := by ring
    _ = p.ΛN * (p.κ + oneStrainPhi p) / oneStrainDenom p +
          (p.γbar / p.μ) * (p.ΛN * p.α * oneStrainPhi p / (p.γbar * oneStrainDenom p)) := by
          rw [hsum]
    _ = p.ΛN * (p.κ + oneStrainPhi p) / oneStrainDenom p +
          (p.ΛN * p.α * oneStrainPhi p) / (p.μ * oneStrainDenom p) := by
          rw [hprod]
    _ = p.ΛN * (p.μ * (p.κ + oneStrainPhi p) + p.α * oneStrainPhi p) /
          (p.μ * oneStrainDenom p) := by
          field_simp [hd, hμ]
    _ = p.ΛN / p.μ := by
          rw [← oneStrainDenom_def]
          field_simp [hd, hμ]

@[simp]
lemma vectorPop_oneStrainEquilibrium1 (p : ModelParams) :
    vectorPop (oneStrainEquilibrium1 p) = p.dfeU := by
  have hkφ : p.κ + oneStrainPhi p ≠ 0 := (kappa_add_oneStrainPhi_pos p).ne'
  have hκ : p.κ ≠ 0 := p.κ_pos.ne'
  simp only [vectorPop_def, oneStrainEquilibrium1_10, oneStrainEquilibrium1_11,
    oneStrainEquilibrium1_12, oneStrainEquilibrium1_13, ModelParams.dfeU_def]
  field_simp [hkφ, hκ]
  ring

@[simp]
lemma humanPop_oneStrainEquilibrium2 (p : ModelParams) :
    humanPop (oneStrainEquilibrium2 p) = p.dfeS := by
  rw [oneStrainEquilibrium2_def, humanPop_z2Swap, humanPop_oneStrainEquilibrium1]

@[simp]
lemma vectorPop_oneStrainEquilibrium2 (p : ModelParams) :
    vectorPop (oneStrainEquilibrium2 p) = p.dfeU := by
  rw [oneStrainEquilibrium2_def, vectorPop_z2Swap, vectorPop_oneStrainEquilibrium1]

/-- Verification of equations `\eqref{Eq:S01}`–`\eqref{Eq:I1ss}` relating the closed-form
components of `oneStrainEquilibrium1 p` to $N_* = S^*$ and $\mathcal{R}_0^2$. -/
theorem oneStrainEquilibrium1_human_formulas (p : ModelParams) :
    oneStrainEquilibrium1 p 0 =
      (p.α * p.dfeS / p.αbar) * (p.μ / p.α + 1 / p.R0Sq) ∧
    oneStrainEquilibrium1 p 1 =
      (p.α * p.μ * p.dfeS / (p.γbar * p.αbar)) * (1 - 1 / p.R0Sq) ∧
    oneStrainEquilibrium1 p 3 =
      (p.α * p.μ * p.γ * p.dfeS / (p.νbar * p.γbar * p.αbar)) * (1 - 1 / p.R0Sq) ∧
    oneStrainEquilibrium1 p 5 =
      (p.α * p.γ * p.ν * p.dfeS / (p.νbar * p.γbar * p.αbar)) * (1 - 1 / p.R0Sq) := by
  have hα := p.α_pos.ne'; have hβ := p.β_pos.ne'; have hμ := p.μ_pos.ne'
  have hκ := p.κ_pos.ne'; have hγ := p.γbar_pos.ne'; have hν := p.νbar_pos.ne'
  have hαb := p.αbar_pos.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [oneStrainEquilibrium1_0, kappa_add_oneStrainPhi_eq,
      oneStrainDenom_eq, ModelParams.dfeS_def, ModelParams.R0Sq_def]
    field_simp [hα, hβ, hμ, hκ, hγ, hαb]
    ring
  · simp only [oneStrainEquilibrium1_1, oneStrainPhi, oneStrainDenom_eq,
      ModelParams.dfeS_def]
    field_simp [hα, hβ, hμ, hγ, hαb]
  · simp only [oneStrainEquilibrium1_3, oneStrainEquilibrium1_1, oneStrainPhi, oneStrainDenom_eq,
      ModelParams.dfeS_def]
    field_simp [hα, hβ, hμ, hγ, hν, hαb]
  · simp only [oneStrainEquilibrium1_5, oneStrainEquilibrium1_1, oneStrainPhi, oneStrainDenom_eq,
      ModelParams.dfeS_def]
    field_simp [hα, hβ, hμ, hγ, hν, hαb]

/-- **Steady-state theorem for $E_1$ (`Section 3.3`)**: `oneStrainEquilibrium1 p` is an exact
equilibrium of `vectorField p`. -/
theorem vectorField_oneStrainEquilibrium1 (p : ModelParams) :
    vectorField p (oneStrainEquilibrium1 p) = 0 := by
  have hα := p.α_pos.ne'; have hβ := p.β_pos.ne'; have hμ := p.μ_pos.ne'
  have hκ := p.κ_pos.ne'; have hγ := p.γbar_pos.ne'; have hν := p.νbar_pos.ne'
  have hkφ := (kappa_add_oneStrainPhi_pos p).ne'
  have hd := (oneStrainDenom_pos p).ne'
  have hd' : p.μ * (p.κ + oneStrainPhi p) + p.α * oneStrainPhi p ≠ 0 := by
    rw [← oneStrainDenom_def]; exact hd
  have hN : humanPop (oneStrainEquilibrium1 p) = p.ΛN / p.μ :=
    humanPop_oneStrainEquilibrium1 p
  have hM : vectorPop (oneStrainEquilibrium1 p) = p.ΛM / p.κ :=
    vectorPop_oneStrainEquilibrium1 p
  have hΛN : p.ΛN ≠ 0 := p.ΛN_pos.ne'
  have hΛM : p.ΛM ≠ 0 := p.ΛM_pos.ne'
  ext idx
  fin_cases idx
  · change vectorField p (oneStrainEquilibrium1 p) 0 = 0
    simp only [vectorField_0, hM, oneStrainEquilibrium1_0, oneStrainEquilibrium1_11,
      oneStrainEquilibrium1_12, oneStrainEquilibrium1_13]
    field_simp [hΛM, hκ, hkφ, hd]
    rw [oneStrainDenom_def]
    ring
  · change vectorField p (oneStrainEquilibrium1 p) 1 = 0
    simp only [vectorField_1, hM, oneStrainEquilibrium1_0, oneStrainEquilibrium1_1,
      oneStrainEquilibrium1_11, oneStrainEquilibrium1_13]
    field_simp [hΛM, hκ, hkφ, hd, hγ]
    ring
  · change vectorField p (oneStrainEquilibrium1 p) 2 = 0; simp
  · change vectorField p (oneStrainEquilibrium1 p) 3 = 0
    simp only [vectorField_3, oneStrainEquilibrium1_1, oneStrainEquilibrium1_3]
    field_simp [hν]; ring
  · change vectorField p (oneStrainEquilibrium1 p) 4 = 0; simp
  · change vectorField p (oneStrainEquilibrium1 p) 5 = 0
    simp only [vectorField_5, oneStrainEquilibrium1_3, oneStrainEquilibrium1_5,
      oneStrainEquilibrium1_12, oneStrainEquilibrium1_13]
    field_simp [hν, hμ]
    ring
  · change vectorField p (oneStrainEquilibrium1 p) 6 = 0; simp
  · change vectorField p (oneStrainEquilibrium1 p) 7 = 0; simp
  · change vectorField p (oneStrainEquilibrium1 p) 8 = 0; simp
  · change vectorField p (oneStrainEquilibrium1 p) 9 = 0; simp
  · change vectorField p (oneStrainEquilibrium1 p) 10 = 0
    simp only [vectorField_10, hN, oneStrainEquilibrium1_1, oneStrainEquilibrium1_2,
      oneStrainEquilibrium1_7, oneStrainEquilibrium1_8, oneStrainEquilibrium1_10]
    rw [oneStrainDenom_eq]
    field_simp [hΛN, hμ, hkφ, hγ, hα, hβ]
    ring
  · change vectorField p (oneStrainEquilibrium1 p) 11 = 0
    simp only [vectorField_11, hN, oneStrainEquilibrium1_1, oneStrainEquilibrium1_2,
      oneStrainEquilibrium1_7, oneStrainEquilibrium1_8, oneStrainEquilibrium1_10,
      oneStrainEquilibrium1_11]
    rw [oneStrainDenom_eq]
    field_simp [hΛN, hμ, hkφ, hκ, hγ, hα, hβ]
    ring
  · change vectorField p (oneStrainEquilibrium1 p) 12 = 0; simp
  · change vectorField p (oneStrainEquilibrium1 p) 13 = 0; simp

/-- **Steady-state theorem for $E_2$ (`Section 3.3`, line 608)**: by $\mathbb{Z}_2$ equivariance,
`oneStrainEquilibrium2 p` is an exact equilibrium of `vectorField p`. -/
theorem vectorField_oneStrainEquilibrium2 (p : ModelParams) :
    vectorField p (oneStrainEquilibrium2 p) = 0 := by
  rw [oneStrainEquilibrium2, vectorField_z2Swap, vectorField_oneStrainEquilibrium1]
  ext i; fin_cases i <;> rfl

/-- **Positivity criterion for $E_1$ (`Section 3.3`, line 608)**: all six active strain-1
compartments $(S_{01}^*, I_1^*, R_1^*, S_1^*, U_0^*, V_1^*)$ of `oneStrainEquilibrium1 p` are
strictly positive if and only if `1 < p.R0`. -/
theorem oneStrainEquilibrium1_pos_iff (p : ModelParams) :
    (0 < oneStrainEquilibrium1 p 0 ∧ 0 < oneStrainEquilibrium1 p 1 ∧
      0 < oneStrainEquilibrium1 p 3 ∧ 0 < oneStrainEquilibrium1 p 5 ∧
      0 < oneStrainEquilibrium1 p 10 ∧ 0 < oneStrainEquilibrium1 p 11) ↔ 1 < p.R0 := by
  rw [← oneStrainPhi_pos_iff]
  have hkφ := kappa_add_oneStrainPhi_pos p
  have hd := oneStrainDenom_pos p
  have hΛN := p.ΛN_pos; have hΛM := p.ΛM_pos; have hα := p.α_pos
  have hγ := p.γ_pos; have hν := p.ν_pos; have hμ := p.μ_pos; have hκ := p.κ_pos
  have hγb := p.γbar_pos; have hνb := p.νbar_pos
  constructor
  · rintro ⟨_, hI1, _, _, _, _⟩
    rw [oneStrainEquilibrium1_1] at hI1
    have hnum : 0 < p.ΛN * p.α * oneStrainPhi p :=
      (div_pos_iff_of_pos_right (mul_pos hγb hd)).1 hI1
    exact (mul_pos_iff_of_pos_left (mul_pos hΛN hα)).1 hnum
  · intro hφ
    rw [oneStrainEquilibrium1_0, oneStrainEquilibrium1_3, oneStrainEquilibrium1_5,
      oneStrainEquilibrium1_1, oneStrainEquilibrium1_10, oneStrainEquilibrium1_11]
    refine ⟨by positivity, by positivity, by positivity, by positivity,
      by positivity, by positivity⟩

/-- Admissibility of `oneStrainEquilibrium1 p` when `1 < p.R0`. -/
lemma isAdmissibleState_oneStrainEquilibrium1 {p : ModelParams} (hR0 : 1 < p.R0) :
    IsAdmissibleState (oneStrainEquilibrium1 p) := by
  obtain ⟨h0, h1, h3, h5, h10, h11⟩ := (oneStrainEquilibrium1_pos_iff p).2 hR0
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;>
      first | exact h0.le | exact h1.le | exact h3.le | exact h5.le | exact h10.le | exact h11.le |
        simp
  · simp [p.dfeS_pos]
  · simp [p.dfeU_pos]

/-- **Positivity criterion for $E_2$ (`Section 3.3`, line 608)**: all six active strain-2
compartments $(S_{02}^*, I_2^*, R_2^*, S_2^*, U_0^*, V_2^*)$ of `oneStrainEquilibrium2 p` are
strictly positive if and only if `1 < p.R0`. -/
theorem oneStrainEquilibrium2_pos_iff (p : ModelParams) :
    (0 < oneStrainEquilibrium2 p 0 ∧ 0 < oneStrainEquilibrium2 p 2 ∧
      0 < oneStrainEquilibrium2 p 4 ∧ 0 < oneStrainEquilibrium2 p 6 ∧
      0 < oneStrainEquilibrium2 p 10 ∧ 0 < oneStrainEquilibrium2 p 12) ↔ 1 < p.R0 := by
  simp only [oneStrainEquilibrium2_0, oneStrainEquilibrium2_2, oneStrainEquilibrium2_4,
    oneStrainEquilibrium2_6, oneStrainEquilibrium2_10, oneStrainEquilibrium2_12]
  exact oneStrainEquilibrium1_pos_iff p

/-- Admissibility of `oneStrainEquilibrium2 p` when `1 < p.R0`. -/
lemma isAdmissibleState_oneStrainEquilibrium2 {p : ModelParams} (hR0 : 1 < p.R0) :
    IsAdmissibleState (oneStrainEquilibrium2 p) := by
  obtain ⟨h0, h2, h4, h6, h10, h12⟩ := (oneStrainEquilibrium2_pos_iff p).2 hR0
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i <;>
      first | exact h0.le | exact h2.le | exact h4.le | exact h6.le | exact h10.le | exact h12.le |
        simp
  · simp [p.dfeS_pos]
  · simp [p.dfeU_pos]

/-- **Uniqueness of the strain-1 equilibrium (`Section 3.3`)**: every admissible steady state `E`
of `vectorField p` with strain 1 active (`0 < E 1`) and strain 2 absent (`E 2 = 0`) forces
`1 < p.R0` and equals `oneStrainEquilibrium1 p`. -/
theorem eq_oneStrainEquilibrium1_of_equilibrium (p : ModelParams) {E : DengueState}
    (hAdm : IsAdmissibleState E) (hvF : vectorField p E = 0)
    (hI1 : 0 < E 1) (hI2 : E 2 = 0) :
    1 < p.R0 ∧ E = oneStrainEquilibrium1 p := by
  have hnn := hAdm.1
  have hN_pos := hAdm.2.1
  have hM_pos := hAdm.2.2
  have hfv : ∀ i : Fin 14, vectorField p E i = 0 := fun i ↦ by rw [hvF]; rfl
  have hE0_pos : 0 < E 0 := by
    have hf0 := hfv 0
    rw [vectorField_0] at hf0
    have hE0_ne : E 0 ≠ 0 := by
      intro hz; rw [hz] at hf0; linarith [p.ΛN_pos]
    exact lt_of_le_of_ne (hnn 0) hE0_ne.symm
  have hV2_V12 : E 12 = 0 ∧ E 13 = 0 := by
    have hf2 := hfv 2
    rw [vectorField_2, hI2, mul_zero, sub_zero] at hf2
    have hcoeff : 0 < (p.α / vectorPop E) * E 0 :=
      mul_pos (div_pos p.α_pos hM_pos) hE0_pos
    have hsum : E 12 + E 13 = 0 := (mul_eq_zero.1 hf2).resolve_left hcoeff.ne'
    exact ⟨by linarith [hnn 12, hnn 13], by linarith [hnn 12, hnn 13]⟩
  rcases hV2_V12 with ⟨hE12, hE13⟩
  have hE4 : E 4 = 0 := by
    have hf4 := hfv 4
    rw [vectorField_4, hI2, mul_zero, zero_sub, neg_eq_zero] at hf4
    exact (mul_eq_zero.1 hf4).resolve_left p.νbar_pos.ne'
  have hE6 : E 6 = 0 := by
    have hf6 := hfv 6
    rw [vectorField_6, hE4, mul_zero, zero_sub, hE13, add_zero] at hf6
    have hfac : (p.σ / vectorPop E) * E 11 + p.μ ≠ 0 := by
      have h1 : 0 ≤ (p.σ / vectorPop E) * E 11 := mul_nonneg (div_nonneg p.σ_pos.le hM_pos.le)
        (hnn 11)
      linarith [p.μ_pos]
    have hmul : ((p.σ / vectorPop E) * E 11 + p.μ) * E 6 = 0 := by linarith
    exact (mul_eq_zero.1 hmul).resolve_left hfac
  have hE8 : E 8 = 0 := by
    have hf8 := hfv 8
    rw [vectorField_8, hE6, mul_zero, zero_mul, zero_sub, neg_eq_zero] at hf8
    exact (mul_eq_zero.1 hf8).resolve_left p.δbar_pos.ne'
  have hE10_pos : 0 < E 10 := by
    have hf10 := hfv 10
    rw [vectorField_10] at hf10
    have hne : E 10 ≠ 0 := by
      intro hz; rw [hz] at hf10; linarith [p.ΛM_pos]
    exact lt_of_le_of_ne (hnn 10) hne.symm
  have hE7 : E 7 = 0 := by
    have hf12 := hfv 12
    rw [vectorField_12, hI2, hE12] at hf12
    have hmul : ((p.β / humanPop E) * E 10) * E 7 = 0 := by linarith
    have hcoeff : 0 < (p.β / humanPop E) * E 10 := mul_pos (div_pos p.β_pos hN_pos) hE10_pos
    exact (mul_eq_zero.1 hmul).resolve_left hcoeff.ne'
  have hE9 : E 9 = 0 := by
    have hf9 := hfv 9
    rw [vectorField_9, hE7, hE8, add_zero, mul_zero, zero_sub, neg_eq_zero] at hf9
    exact (mul_eq_zero.1 hf9).resolve_left p.μ_pos.ne'
  have hN_eq : humanPop E = p.dfeS := by
    have hsumV : vectorField p E 0 + vectorField p E 1 + vectorField p E 2 + vectorField p E 3 +
        vectorField p E 4 + vectorField p E 5 + vectorField p E 6 + vectorField p E 7 +
        vectorField p E 8 + vectorField p E 9 = 0 := by simp only [hfv]; ring
    have hpop := humanPop_vectorField p E
    rw [humanPop_def (vectorField p E), hsumV, hE7, hE8, add_zero, mul_zero, sub_zero] at hpop
    rw [ModelParams.dfeS_def, eq_div_iff p.μ_pos.ne']
    linarith
  have hM_eq : vectorPop E = p.dfeU := by
    have hsumV : vectorField p E 10 + vectorField p E 11 + vectorField p E 12 +
        vectorField p E 13 = 0 := by simp only [hfv]; ring
    have hpop := vectorPop_vectorField p E
    rw [vectorPop_def (vectorField p E), hsumV] at hpop
    rw [ModelParams.dfeU_def, eq_div_iff p.κ_pos.ne']
    linarith
  let φ : ℝ := (p.β / p.dfeS) * E 1
  have hφ_pos : 0 < φ := mul_pos (div_pos p.β_pos p.dfeS_pos) hI1
  have hkφ_pos : 0 < p.κ + φ := add_pos p.κ_pos hφ_pos
  have hE10_φ : E 10 = p.ΛM / (p.κ + φ) := by
    have hf10 := hfv 10
    rw [vectorField_10, hN_eq, hI2, hE7, hE8] at hf10
    have hmul : (p.κ + φ) * E 10 = p.ΛM := by dsimp [φ]; linarith
    rw [eq_div_iff hkφ_pos.ne']; linarith
  have hE11_φ : E 11 = p.ΛM * φ / (p.κ * (p.κ + φ)) := by
    have hf11 := hfv 11
    rw [vectorField_11, hN_eq, hI2, hE7, hE8, hE10_φ] at hf11
    have hmul : p.κ * E 11 = φ * (p.ΛM / (p.κ + φ)) := by dsimp [φ]; linarith
    rw [eq_div_iff (mul_pos p.κ_pos hkφ_pos).ne']
    have hmul2 : φ * (p.ΛM / (p.κ + φ)) * (p.κ + φ) = p.ΛM * φ := by
      field_simp [hkφ_pos.ne']
    nlinarith [hmul, hmul2]
  have hrate : (p.α / vectorPop E) * (E 11 + E 13) = p.α * φ / (p.κ + φ) := by
    rw [hM_eq, hE13, add_zero, hE11_φ, ModelParams.dfeU_def]
    field_simp [p.ΛM_pos.ne', p.κ_pos.ne', hkφ_pos.ne']
  have hdenφ_pos : 0 < p.μ * (p.κ + φ) + p.α * φ := by
    have hμ := p.μ_pos; have hα := p.α_pos; positivity
  have hE0_φ : E 0 = p.ΛN * (p.κ + φ) / (p.μ * (p.κ + φ) + p.α * φ) := by
    have hf0 := hfv 0
    rw [vectorField_0, hE12, hE13, add_zero, mul_zero, add_zero] at hf0
    have htot : (p.α / vectorPop E) * E 0 * E 11 =
        ((p.α / vectorPop E) * (E 11 + E 13)) * E 0 := by
      rw [hE13, add_zero]; ring
    rw [htot, hrate] at hf0
    rw [eq_div_iff hdenφ_pos.ne']
    have hf0' : p.ΛN * (p.κ + φ) - E 0 * (p.μ * (p.κ + φ) + p.α * φ) = 0 := by
      have hsub : (p.ΛN - p.α * φ / (p.κ + φ) * E 0 - p.μ * E 0) * (p.κ + φ) =
          p.ΛN * (p.κ + φ) - E 0 * (p.μ * (p.κ + φ) + p.α * φ) := by
        field_simp [hkφ_pos.ne']; ring
      linarith [congrArg (· * (p.κ + φ)) hf0, hsub]
    linarith
  have hE1_φ : E 1 = p.ΛN * p.α * φ / (p.γbar * (p.μ * (p.κ + φ) + p.α * φ)) := by
    have hf1 := hfv 1
    rw [vectorField_1] at hf1
    have hmul : (p.α / vectorPop E) * E 0 * (E 11 + E 13) =
        ((p.α / vectorPop E) * (E 11 + E 13)) * E 0 := by ring
    rw [hmul, hrate, hE0_φ] at hf1
    rw [eq_div_iff (mul_pos p.γbar_pos hdenφ_pos).ne']
    have h1 : p.γbar * E 1 = (p.α * φ / (p.κ + φ)) *
        (p.ΛN * (p.κ + φ) / (p.μ * (p.κ + φ) + p.α * φ)) := by linarith
    have h2 : (p.α * φ / (p.κ + φ)) * (p.ΛN * (p.κ + φ) / (p.μ * (p.κ + φ) + p.α * φ)) *
        (p.μ * (p.κ + φ) + p.α * φ) = p.ΛN * p.α * φ := by
      rw [div_mul_div_comm, div_mul_eq_mul_div,
        div_eq_iff (mul_ne_zero hkφ_pos.ne' hdenφ_pos.ne')]
      ring
    nlinarith [h1, h2]
  have hφ_eq : φ = oneStrainPhi p := by
    have hE1_alt : E 1 = φ * p.dfeS / p.β := by
      dsimp [φ]; field_simp [p.β_pos.ne', p.dfeS_pos.ne']
    have heq := hE1_alt.symm.trans hE1_φ
    rw [ModelParams.dfeS_def] at heq
    have hcancel : p.ΛN * φ * (p.γbar * (p.μ * (p.κ + φ) + p.α * φ)) =
        p.ΛN * φ * (p.α * p.β * p.μ) := by
      have h1 : φ * (p.ΛN / p.μ) / p.β * (p.β * p.μ * (p.γbar * (p.μ * (p.κ + φ) + p.α * φ))) =
          p.ΛN * φ * (p.γbar * (p.μ * (p.κ + φ) + p.α * φ)) := by
        field_simp [p.μ_pos.ne', p.β_pos.ne']
      have h2 : p.ΛN * p.α * φ / (p.γbar * (p.μ * (p.κ + φ) + p.α * φ)) *
          (p.β * p.μ * (p.γbar * (p.μ * (p.κ + φ) + p.α * φ))) =
          p.ΛN * φ * (p.α * p.β * p.μ) := by
        rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero p.γbar_pos.ne' hdenφ_pos.ne')]
        ring
      linarith [congrArg (· * (p.β * p.μ * (p.γbar * (p.μ * (p.κ + φ) + p.α * φ)))) heq, h1, h2]
    have hcore : p.γbar * (p.μ * (p.κ + φ) + p.α * φ) = p.α * p.β * p.μ :=
      mul_left_cancel₀ (mul_pos p.ΛN_pos hφ_pos).ne' hcancel
    rw [oneStrainPhi_eq]
    have hexp : p.γbar * p.αbar * φ = p.μ * (p.α * p.β - p.κ * p.γbar) := by
      rw [p.αbar_def]; linarith
    rw [eq_div_iff (mul_pos p.γbar_pos p.αbar_pos).ne']; linarith
  have hR0 : 1 < p.R0 := (oneStrainPhi_pos_iff p).1 (hφ_eq ▸ hφ_pos)
  have hE0_eq : E 0 = oneStrainEquilibrium1 p 0 := by
    rw [oneStrainEquilibrium1_0, oneStrainDenom_def, ← hφ_eq]; exact hE0_φ
  have hE1_eq : E 1 = oneStrainEquilibrium1 p 1 := by
    rw [oneStrainEquilibrium1_1, oneStrainDenom_def, ← hφ_eq]; exact hE1_φ
  have hE3_eq : E 3 = oneStrainEquilibrium1 p 3 := by
    have hf3 := hfv 3; rw [vectorField_3, hE1_eq] at hf3; rw [oneStrainEquilibrium1_3]
    have h1 : p.νbar * E 3 = p.γ * oneStrainEquilibrium1 p 1 := by linarith
    have h2 : p.νbar * ((p.γ / p.νbar) * oneStrainEquilibrium1 p 1) =
        p.γ * oneStrainEquilibrium1 p 1 := by
      rw [← mul_assoc, mul_div_cancel₀ _ p.νbar_pos.ne']
    exact mul_left_cancel₀ p.νbar_pos.ne' (h1.trans h2.symm)
  have hE5_eq : E 5 = oneStrainEquilibrium1 p 5 := by
    have hf5 := hfv 5; rw [vectorField_5, hE12, hE13, add_zero, mul_zero, sub_zero, hE3_eq] at hf5
    have h1 : p.μ * E 5 = p.ν * oneStrainEquilibrium1 p 3 := by linarith
    rw [oneStrainEquilibrium1_3] at h1; rw [oneStrainEquilibrium1_5]
    have h2 : p.μ * ((p.ν * p.γ / (p.νbar * p.μ)) * oneStrainEquilibrium1 p 1) =
        p.ν * ((p.γ / p.νbar) * oneStrainEquilibrium1 p 1) := by
      field_simp [p.μ_pos.ne', p.νbar_pos.ne']
    exact mul_left_cancel₀ p.μ_pos.ne' (h1.trans h2.symm)
  have hE10_eq : E 10 = oneStrainEquilibrium1 p 10 := by
    rw [oneStrainEquilibrium1_10, ← hφ_eq]; exact hE10_φ
  have hE11_eq : E 11 = oneStrainEquilibrium1 p 11 := by
    rw [oneStrainEquilibrium1_11, ← hφ_eq]; exact hE11_φ
  refine ⟨hR0, ?_⟩
  ext i; fin_cases i
  · exact hE0_eq
  · exact hE1_eq
  · change E 2 = oneStrainEquilibrium1 p 2; rw [oneStrainEquilibrium1_2]; exact hI2
  · exact hE3_eq
  · change E 4 = oneStrainEquilibrium1 p 4; rw [oneStrainEquilibrium1_4]; exact hE4
  · exact hE5_eq
  · change E 6 = oneStrainEquilibrium1 p 6; rw [oneStrainEquilibrium1_6]; exact hE6
  · change E 7 = oneStrainEquilibrium1 p 7; rw [oneStrainEquilibrium1_7]; exact hE7
  · change E 8 = oneStrainEquilibrium1 p 8; rw [oneStrainEquilibrium1_8]; exact hE8
  · change E 9 = oneStrainEquilibrium1 p 9; rw [oneStrainEquilibrium1_9]; exact hE9
  · exact hE10_eq
  · exact hE11_eq
  · change E 12 = oneStrainEquilibrium1 p 12; rw [oneStrainEquilibrium1_12]; exact hE12
  · change E 13 = oneStrainEquilibrium1 p 13; rw [oneStrainEquilibrium1_13]; exact hE13

/-- **Uniqueness of the strain-2 equilibrium (`Section 3.3`, line 608)**: every admissible steady
state `E` of `vectorField p` with strain 2 active (`0 < E 2`) and strain 1 absent (`E 1 = 0`)
forces `1 < p.R0` and equals `oneStrainEquilibrium2 p`. -/
theorem eq_oneStrainEquilibrium2_of_equilibrium (p : ModelParams) {E : DengueState}
    (hAdm : IsAdmissibleState E) (hvF : vectorField p E = 0)
    (hI2 : 0 < E 2) (hI1 : E 1 = 0) :
    1 < p.R0 ∧ E = oneStrainEquilibrium2 p := by
  have hAdm' : IsAdmissibleState (z2Swap E) := by
    refine ⟨fun i ↦ ?_, by simpa [humanPop_z2Swap] using hAdm.2.1,
      by simpa [vectorPop_z2Swap] using hAdm.2.2⟩
    fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        z2Swap_0, z2Swap_1, z2Swap_2, z2Swap_3, z2Swap_4, z2Swap_5, z2Swap_6,
        z2Swap_7, z2Swap_8, z2Swap_9, z2Swap_10, z2Swap_11, z2Swap_12, z2Swap_13] <;>
      exact hAdm.1 _
  have hvF' : vectorField p (z2Swap E) = 0 := by
    rw [vectorField_z2Swap, hvF]; ext i; fin_cases i <;> rfl
  obtain ⟨hR0, heq⟩ := eq_oneStrainEquilibrium1_of_equilibrium p hAdm' hvF'
    (by simpa [z2Swap_1] using hI2) (by simpa [z2Swap_2] using hI1)
  exact ⟨hR0, by simpa only [z2Swap_z2Swap, oneStrainEquilibrium2_def] using congrArg z2Swap heq⟩

/-! ### Appendix 1 Counterexample at a Genuine Positive Endemic Equilibrium -/

/-- Concrete admissible parameter bundle ($\mathcal{R}_0 = \sqrt{3} > 1$) used to witness
simultaneous disagreement of all five discrepant entries in `printedAppendixJacobian` at the
strictly positive equilibrium $E_2$. -/
def appendixCounterexampleParams : ModelParams :=
  { ΛN := 1, ΛM := 1, μ := 1, κ := 1, α := 2, σ := 1, γ := 1, ν := 1, δ := 0, β := 3
    ΛN_pos := by norm_num, ΛM_pos := by norm_num, μ_pos := by norm_num, κ_pos := by norm_num
    α_pos := by norm_num, σ_pos := by norm_num, γ_pos := by norm_num, ν_pos := by norm_num
    δ_nonneg := by norm_num, β_pos := by norm_num }

/-- Explicit coordinate values of `appendixCounterexampleParams`. -/
lemma appendixCounterexampleParams_eq :
    appendixCounterexampleParams.ΛN = 1 ∧ appendixCounterexampleParams.ΛM = 1 ∧
      appendixCounterexampleParams.μ = 1 ∧ appendixCounterexampleParams.κ = 1 ∧
      appendixCounterexampleParams.α = 2 ∧ appendixCounterexampleParams.σ = 1 ∧
      appendixCounterexampleParams.γ = 1 ∧ appendixCounterexampleParams.ν = 1 ∧
      appendixCounterexampleParams.δ = 0 ∧ appendixCounterexampleParams.β = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma appendixCounterexample_coords :
    let p := appendixCounterexampleParams
    let e2 := oneStrainEquilibrium2 p
    e2 1 = 0 ∧ e2 2 = 2 / 9 ∧ e2 7 = 0 ∧ e2 8 = 0 ∧
    e2 10 = 3 / 5 ∧ e2 11 = 0 ∧ e2 12 = 2 / 5 ∧ humanPop e2 = 1 := by
  rcases appendixCounterexampleParams_eq with
    ⟨hΛN, hΛM, hμ, hκ, hα, _, hγ, _, _, hβ⟩
  have hpγb : appendixCounterexampleParams.γbar = 2 := by
    rw [ModelParams.γbar_def, hγ, hμ]; norm_num
  have hpαb : appendixCounterexampleParams.αbar = 3 := by
    rw [ModelParams.αbar_def, hα, hμ]; norm_num
  have hpR0Sq : appendixCounterexampleParams.R0Sq = 3 := by
    rw [ModelParams.R0Sq_def, hpγb, hα, hβ, hκ]; norm_num
  have hphi : oneStrainPhi appendixCounterexampleParams = 2 / 3 := by
    rw [oneStrainPhi, hpγb, hpαb, hpR0Sq, hα, hβ, hμ]; norm_num
  have hden : oneStrainDenom appendixCounterexampleParams = 3 := by
    rw [oneStrainDenom_eq, hpγb, hα, hβ, hμ]; norm_num
  have he2_2 : oneStrainEquilibrium2 appendixCounterexampleParams 2 = 2 / 9 := by
    rw [oneStrainEquilibrium2_2, oneStrainEquilibrium1_1, hphi, hden, hpγb, hΛN, hα]
    norm_num
  have he2_10 : oneStrainEquilibrium2 appendixCounterexampleParams 10 = 3 / 5 := by
    rw [oneStrainEquilibrium2_10, oneStrainEquilibrium1_10, hphi, hΛM, hκ]
    norm_num
  have he2_12 : oneStrainEquilibrium2 appendixCounterexampleParams 12 = 2 / 5 := by
    rw [oneStrainEquilibrium2_12, oneStrainEquilibrium1_11, hphi, hΛM, hκ]
    norm_num
  have hN : humanPop (oneStrainEquilibrium2 appendixCounterexampleParams) = 1 := by
    rw [humanPop_oneStrainEquilibrium2, ModelParams.dfeS_def, hΛN, hμ]
    norm_num
  exact ⟨oneStrainEquilibrium2_1 _, he2_2, oneStrainEquilibrium2_7 _, oneStrainEquilibrium2_8 _,
    he2_10, oneStrainEquilibrium2_11 _, he2_12, hN⟩

/-- **Counterexample to the five discrepant entries in Appendix 1 (`Sec:Appendix1`, lines 921,
958, 960)**: for `p = appendixCounterexampleParams`, $1 < \mathcal{R}_0$, the strain-2 endemic
equilibrium $E_2 = \mathrm{oneStrainEquilibrium2}\,p$ is an admissible zero of `vectorField p`
with strictly positive active compartments, and `printedAppendixJacobian p E_2` disagrees with the
exact Fréchet derivative `genericJacobian p E_2` at all five 0-indexed positions
`(12, 1)`, `(12, 9)`, `(13, 7)`, `(13, 8)`, and `(13, 9)` (1-indexed `(13, 2)`, `(13, 10)`,
`(14, 8)`, `(14, 9)`, `(14, 10)`). -/
theorem printedAppendixJacobian_ne_genericJacobian_all_five :
    let p := appendixCounterexampleParams
    let e2 := oneStrainEquilibrium2 p
    1 < p.R0 ∧
    IsAdmissibleState e2 ∧
    vectorField p e2 = 0 ∧
    printedAppendixJacobian p e2 12 1 ≠ genericJacobian p e2 12 1 ∧
    printedAppendixJacobian p e2 12 9 ≠ genericJacobian p e2 12 9 ∧
    printedAppendixJacobian p e2 13 7 ≠ genericJacobian p e2 13 7 ∧
    printedAppendixJacobian p e2 13 8 ≠ genericJacobian p e2 13 8 ∧
    printedAppendixJacobian p e2 13 9 ≠ genericJacobian p e2 13 9 := by
  dsimp only
  rcases appendixCounterexampleParams_eq with
    ⟨_, _, hμ, hκ, hα, _, hγ, _, _, hβ⟩
  have hR0 : 1 < appendixCounterexampleParams.R0 := by
    rw [appendixCounterexampleParams.one_lt_R0_iff, ModelParams.γbar_def, hκ, hγ, hμ, hα, hβ]
    norm_num
  refine ⟨hR0, isAdmissibleState_oneStrainEquilibrium2 hR0,
    vectorField_oneStrainEquilibrium2 appendixCounterexampleParams, ?_⟩
  rcases appendixCounterexample_coords with ⟨h1, h2, h7, h8, h10, h11, h12, hN⟩
  have hI1 : jacAI1 appendixCounterexampleParams
      (oneStrainEquilibrium2 appendixCounterexampleParams) = 0 := by
    rw [jacAI1_def, h1, h8]; simp
  have hI2 : jacAI2 appendixCounterexampleParams
      (oneStrainEquilibrium2 appendixCounterexampleParams) = 2 / 3 := by
    rw [jacAI2_def, h2, h7, hN, hβ]; norm_num
  have hUV2 : jacAUV2 appendixCounterexampleParams
      (oneStrainEquilibrium2 appendixCounterexampleParams) = -2 / 5 := by
    rw [jacAUV2_def, h10, h12, hI2, hI1]; norm_num
  have hVV : jacAVV appendixCounterexampleParams
      (oneStrainEquilibrium2 appendixCounterexampleParams) = 0 := by
    rw [jacAVV_def, h11, h12, hI2, hI1]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [printedAppendixJacobian_apply, genericJacobian_apply,
      printedAppendixJacobianRow_12, genericJacobianRow_12]
    change -appendixCounterexampleParams.β *
        oneStrainEquilibrium2 appendixCounterexampleParams 11 /
          humanPop (oneStrainEquilibrium2 appendixCounterexampleParams) +
        jacAUV2 appendixCounterexampleParams
          (oneStrainEquilibrium2 appendixCounterexampleParams) ≠
      -appendixCounterexampleParams.β *
        oneStrainEquilibrium2 appendixCounterexampleParams 12 /
          humanPop (oneStrainEquilibrium2 appendixCounterexampleParams) +
        jacAUV2 appendixCounterexampleParams
          (oneStrainEquilibrium2 appendixCounterexampleParams)
    rw [h11, h12, hN, hUV2, hβ]; norm_num
  · rw [printedAppendixJacobian_apply, genericJacobian_apply,
      printedAppendixJacobianRow_12, genericJacobianRow_12]
    change (0 : ℝ) ≠ jacAUV2 appendixCounterexampleParams
        (oneStrainEquilibrium2 appendixCounterexampleParams)
    rw [hUV2]; norm_num
  · rw [printedAppendixJacobian_apply, genericJacobian_apply,
      printedAppendixJacobianRow_13, genericJacobianRow_13]
    change appendixCounterexampleParams.β *
        oneStrainEquilibrium2 appendixCounterexampleParams 11 /
          humanPop (oneStrainEquilibrium2 appendixCounterexampleParams) +
        jacAUV2 appendixCounterexampleParams
          (oneStrainEquilibrium2 appendixCounterexampleParams) ≠
      appendixCounterexampleParams.β *
        oneStrainEquilibrium2 appendixCounterexampleParams 11 /
          humanPop (oneStrainEquilibrium2 appendixCounterexampleParams) +
        jacAVV appendixCounterexampleParams
          (oneStrainEquilibrium2 appendixCounterexampleParams)
    rw [h11, hN, hUV2, hVV, hβ]; norm_num
  · rw [printedAppendixJacobian_apply, genericJacobian_apply,
      printedAppendixJacobianRow_13, genericJacobianRow_13]
    change appendixCounterexampleParams.β *
        oneStrainEquilibrium2 appendixCounterexampleParams 12 /
          humanPop (oneStrainEquilibrium2 appendixCounterexampleParams) +
        jacAUV2 appendixCounterexampleParams
          (oneStrainEquilibrium2 appendixCounterexampleParams) ≠
      appendixCounterexampleParams.β *
        oneStrainEquilibrium2 appendixCounterexampleParams 12 /
          humanPop (oneStrainEquilibrium2 appendixCounterexampleParams) +
        jacAVV appendixCounterexampleParams
          (oneStrainEquilibrium2 appendixCounterexampleParams)
    rw [h12, hN, hUV2, hVV, hβ]; norm_num
  · rw [printedAppendixJacobian_apply, genericJacobian_apply,
      printedAppendixJacobianRow_13, genericJacobianRow_13]
    change jacAUV2 appendixCounterexampleParams
        (oneStrainEquilibrium2 appendixCounterexampleParams) ≠
      jacAVV appendixCounterexampleParams
        (oneStrainEquilibrium2 appendixCounterexampleParams)
    rw [hUV2, hVV]; norm_num

end Papers.arxiv_2601_07403
