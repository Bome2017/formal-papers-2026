module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Burcu Gürbüz, Aytül Gökçe, Joseph Páez Chávez, Thomas Götz, "Modeling and analysis of a novel
   two-strain dengue epidemics model considering secondary infections with increased mortality",
   arXiv:2601.07403, https://arxiv.org/abs/2601.07403. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_07403.PopulationBounds

/-!
# Symmetric Two-Strain Endemic Parameterization (`arXiv:2601.07403`, Section 3.4)

This module formalizes the repaired $\mathbb{Z}_2$-symmetric two-strain endemic equilibrium
parameterization from Section 3.4 (`twostrainbg.tex`, lines 645–671):

1. **Repaired compartment formulas**: `symmI1`, `symmR1`, `symmS1`, `symmI12`, `symmR`, `symmF`,
   `symmHumanPop`, `symmY`, `symmTwoStrainState`, `symmReducedG`, and `symmResidual` (with the
   corrected factor $1$ in $I_1^{**}, R_1^{**}$ and $[1 + \frac{p q x}{\mu + p x}]$ in $f(x)$).
2. **Factor-of-2 disproofs (`printedSymmI1_not_equilibrium`, `printedSymmF_ne_symmF`)**: proof
   for every `p : ModelParams` and $x > 0$ that a state using the printed factor-2 primary
   infection formula violates $\dot{I}_1 = 0$, and that `printedSymmF p x ≠ symmF p x`.
3. **Forward steady-state theorem (`vectorField_symmTwoStrainState_eq_zero`)**: every root $x > 0$
   of `symmResidual p x = 0` produces a strictly positive, admissible, $\mathbb{Z}_2$-symmetric
   equilibrium solving `vectorField p` and both coupled equations `\eqref{Eq:D1}`–`\eqref{Eq:D2}`.

## Main declarations

- `Papers.arxiv_2601_07403.symmP`, `Papers.arxiv_2601_07403.symmQ`,
  `Papers.arxiv_2601_07403.symmI1`, `Papers.arxiv_2601_07403.symmR1`,
  `Papers.arxiv_2601_07403.symmS1`, `Papers.arxiv_2601_07403.symmI12`,
  `Papers.arxiv_2601_07403.symmR`, `Papers.arxiv_2601_07403.symmF`,
  `Papers.arxiv_2601_07403.symmHumanPop`, `Papers.arxiv_2601_07403.symmY`,
  `Papers.arxiv_2601_07403.symmTwoStrainState`, `Papers.arxiv_2601_07403.symmReducedG`,
  `Papers.arxiv_2601_07403.symmResidual`.
- `Papers.arxiv_2601_07403.printedSymmI1`, `Papers.arxiv_2601_07403.printedSymmF`,
  `Papers.arxiv_2601_07403.printedSymmI1_not_equilibrium`,
  `Papers.arxiv_2601_07403.printedSymmF_ne_symmF`.
- `Papers.arxiv_2601_07403.vectorField_symmTwoStrainState_eq_zero`.

## Source correspondence

Corresponds to `twostrainbg.tex`, Section 3.4 (lines 645–671,
`\eqref{Eq:D1}`–`\eqref{Eq:D2}`).

## Formalization Notes

In Section 3.4 (`twostrainbg.tex`, lines 654–655 and 662), the displayed formulas carry an
extraneous factor of $2$ in $I_1^{**} = I_2^{**}$, $R_1^{**} = R_2^{**}$, and the leading
constant of $f(x)$ ($[2 + \frac{p q x}{\mu + p x}]$ instead of $[1 + \frac{p q x}{\mu + p x}]$),
and line 651 writes $S^{**} = \Lambda_N / (\mu + y_1 + y_2 + y_{12})$ whereas `\eqref{Eq:S}` has
depletion rate $\frac{\alpha}{M}(V_1 + V_2 + 2 V_{12}) = 2 x$ (used on lines 654–658).
-/

public section

namespace Papers.arxiv_2601_07403

/-- Secondary-to-primary transmission ratio $p_{\mathrm{ratio}} = \sigma / \alpha$
(`twostrainbg.tex`, line 663). -/
noncomputable def symmP (p : ModelParams) : ℝ := p.σ / p.α

/-- Secondary progression factor $q = \frac{\nu \gamma}{\bar{\nu} \bar{\delta}}$
(`twostrainbg.tex`, line 663). -/
noncomputable def symmQ (p : ModelParams) : ℝ := (p.ν * p.γ) / (p.νbar * p.δbar)

/-- Definitional unfolding of `symmP`. -/
lemma symmP_def (p : ModelParams) : symmP p = p.σ / p.α := by rfl

/-- Definitional unfolding of `symmQ`. -/
lemma symmQ_def (p : ModelParams) : symmQ p = (p.ν * p.γ) / (p.νbar * p.δbar) := by rfl

lemma symmP_pos (p : ModelParams) : 0 < symmP p := div_pos p.σ_pos p.α_pos

lemma symmQ_pos (p : ModelParams) : 0 < symmQ p :=
  div_pos (mul_pos p.ν_pos p.γ_pos) (mul_pos p.νbar_pos p.δbar_pos)

/-- Printed factor-$2$ primary infection expression
$I_{1,\mathrm{printed}}^{**}(x) = \frac{2 \Lambda_N x}{\bar{\gamma} (\mu + 2 x)}$ from
`twostrainbg.tex`, line 654. -/
noncomputable def printedSymmI1 (p : ModelParams) (x : ℝ) : ℝ :=
  (2 * p.ΛN * x) / (p.γbar * (p.μ + 2 * x))

/-- Definitional unfolding of `printedSymmI1`. -/
lemma printedSymmI1_def (p : ModelParams) (x : ℝ) :
    printedSymmI1 p x = (2 * p.ΛN * x) / (p.γbar * (p.μ + 2 * x)) := by rfl

/-- Printed factor-$2$ function
$f_{\mathrm{printed}}(x) = \frac{\Lambda_N x}{\bar{\gamma} (\mu + 2 x)}
\left(2 + \frac{p q x}{\mu + p x}\right)$ from `twostrainbg.tex`, line 662. -/
noncomputable def printedSymmF (p : ModelParams) (x : ℝ) : ℝ :=
  (p.ΛN * x / (p.γbar * (p.μ + 2 * x))) *
    (2 + symmP p * symmQ p * x / (p.μ + symmP p * x))

/-- Definitional unfolding of `printedSymmF`. -/
lemma printedSymmF_def (p : ModelParams) (x : ℝ) :
    printedSymmF p x = (p.ΛN * x / (p.γbar * (p.μ + 2 * x))) *
      (2 + symmP p * symmQ p * x / (p.μ + symmP p * x)) := by rfl

/-- Repaired primary infection component
$I_1^{**}(x) = I_2^{**}(x) = \frac{\Lambda_N x}{\bar{\gamma} (\mu + 2 x)}$ for a symmetric
two-strain equilibrium with $x = y + y_{12} = \frac{\alpha}{M^{**}}(V_1^{**} + V_{12}^{**})$. -/
noncomputable def symmI1 (p : ModelParams) (x : ℝ) : ℝ :=
  (p.ΛN * x) / (p.γbar * (p.μ + 2 * x))

/-- Definitional unfolding of `symmI1`. -/
lemma symmI1_def (p : ModelParams) (x : ℝ) :
    symmI1 p x = (p.ΛN * x) / (p.γbar * (p.μ + 2 * x)) := by rfl

/-- Repaired temporary-immunity component
$R_1^{**}(x) = R_2^{**}(x) = \frac{\gamma \Lambda_N x}{\bar{\nu} \bar{\gamma} (\mu + 2 x)}$. -/
noncomputable def symmR1 (p : ModelParams) (x : ℝ) : ℝ :=
  (p.γ * p.ΛN * x) / (p.νbar * p.γbar * (p.μ + 2 * x))

/-- Definitional unfolding of `symmR1`. -/
lemma symmR1_def (p : ModelParams) (x : ℝ) :
    symmR1 p x = (p.γ * p.ΛN * x) / (p.νbar * p.γbar * (p.μ + 2 * x)) := by rfl

/-- Partially susceptible component
$S_1^{**}(x) = S_2^{**}(x) = \frac{\nu \gamma \Lambda_N x}{\bar{\nu} \bar{\gamma} (\mu + 2 x)
(\mu + p x)}$ (`twostrainbg.tex`, line 656). -/
noncomputable def symmS1 (p : ModelParams) (x : ℝ) : ℝ :=
  (p.ν * p.γ * p.ΛN * x) /
    (p.νbar * p.γbar * (p.μ + 2 * x) * (p.μ + symmP p * x))

/-- Definitional unfolding of `symmS1`. -/
lemma symmS1_def (p : ModelParams) (x : ℝ) :
    symmS1 p x = (p.ν * p.γ * p.ΛN * x) /
      (p.νbar * p.γbar * (p.μ + 2 * x) * (p.μ + symmP p * x)) := by rfl

/-- Secondary infection component
$I_{12}^{**}(x) = I_{21}^{**}(x) = \frac{p \nu \gamma \Lambda_N x^2}{\bar{\nu} \bar{\gamma}
\bar{\delta} (\mu + 2 x) (\mu + p x)}$ (`twostrainbg.tex`, line 657). -/
noncomputable def symmI12 (p : ModelParams) (x : ℝ) : ℝ :=
  (symmP p * p.ν * p.γ * p.ΛN * x ^ 2) /
    (p.νbar * p.γbar * p.δbar * (p.μ + 2 * x) * (p.μ + symmP p * x))

/-- Definitional unfolding of `symmI12`. -/
lemma symmI12_def (p : ModelParams) (x : ℝ) :
    symmI12 p x = (symmP p * p.ν * p.γ * p.ΛN * x ^ 2) /
      (p.νbar * p.γbar * p.δbar * (p.μ + 2 * x) * (p.μ + symmP p * x)) := by rfl

/-- Fully recovered component
$R^{**}(x) = \frac{2 p \nu \gamma^2 \Lambda_N x^2}{\mu \bar{\nu} \bar{\gamma} \bar{\delta}
(\mu + 2 x) (\mu + p x)}$ (`twostrainbg.tex`, line 658). -/
noncomputable def symmR (p : ModelParams) (x : ℝ) : ℝ :=
  (2 * symmP p * p.ν * p.γ ^ 2 * p.ΛN * x ^ 2) /
    (p.μ * p.νbar * p.γbar * p.δbar * (p.μ + 2 * x) * (p.μ + symmP p * x))

/-- Definitional unfolding of `symmR`. -/
lemma symmR_def (p : ModelParams) (x : ℝ) :
    symmR p x = (2 * symmP p * p.ν * p.γ ^ 2 * p.ΛN * x ^ 2) /
      (p.μ * p.νbar * p.γbar * p.δbar * (p.μ + 2 * x) * (p.μ + symmP p * x)) := by rfl

/-- Repaired per-strain infectious human sum
$f(x) = I_1^{**}(x) + I_{21}^{**}(x) = \frac{\Lambda_N x}{\bar{\gamma} (\mu + 2 x)}
\left(1 + \frac{p q x}{\mu + p x}\right)$. -/
noncomputable def symmF (p : ModelParams) (x : ℝ) : ℝ :=
  (p.ΛN * x / (p.γbar * (p.μ + 2 * x))) *
    (1 + symmP p * symmQ p * x / (p.μ + symmP p * x))

/-- Definitional unfolding of `symmF`. -/
lemma symmF_def (p : ModelParams) (x : ℝ) :
    symmF p x = (p.ΛN * x / (p.γbar * (p.μ + 2 * x))) *
      (1 + symmP p * symmQ p * x / (p.μ + symmP p * x)) := by rfl

/-- Total human population $N^{**}(x) = \frac{\Lambda_N - 2 \delta I_{12}^{**}(x)}{\mu}$ at a
symmetric two-strain equilibrium with parameter $x \ge 0$. -/
noncomputable def symmHumanPop (p : ModelParams) (x : ℝ) : ℝ :=
  (p.ΛN - 2 * p.δ * symmI12 p x) / p.μ

/-- Definitional unfolding of `symmHumanPop`. -/
lemma symmHumanPop_def (p : ModelParams) (x : ℝ) :
    symmHumanPop p x = (p.ΛN - 2 * p.δ * symmI12 p x) / p.μ := by rfl

/-- Single-strain scaled vector variable
$y(x) = \frac{\kappa x}{\kappa + 2 \beta f(x) / N^{**}(x)}$ solving `\eqref{Eq:D2}`
($\frac{2 \beta}{N^{**}} y f(x) - \kappa (x - y) = 0$). -/
noncomputable def symmY (p : ModelParams) (x : ℝ) : ℝ :=
  (p.κ * x) / (p.κ + 2 * p.β * symmF p x / symmHumanPop p x)

/-- Definitional unfolding of `symmY`. -/
lemma symmY_def (p : ModelParams) (x : ℝ) :
    symmY p x = (p.κ * x) / (p.κ + 2 * p.β * symmF p x / symmHumanPop p x) := by rfl

/-- Repaired symmetric two-strain state vector parameterized by $x \ge 0$ (using `symmY p x`
and $M^{**} = U^* = \Lambda_M / \kappa$). -/
noncomputable def symmTwoStrainState (p : ModelParams) (x : ℝ) : DengueState :=
  let s := p.ΛN / (p.μ + 2 * x)
  let i1 := symmI1 p x
  let r1 := symmR1 p x
  let s1 := symmS1 p x
  let i12 := symmI12 p x
  let r := symmR p x
  let n := symmHumanPop p x
  let fx := symmF p x
  let u := p.ΛM / (p.κ + 2 * (p.β / n) * fx)
  let v1 := ((p.β / n) * u * fx) / (p.κ + (p.β / n) * fx)
  let v12 := (2 * p.β / (p.κ * n)) * v1 * fx
  stateVec s i1 i1 r1 r1 s1 s1 i12 i12 r u v1 v1 v12

@[simp] lemma symmTwoStrainState_0 (p : ModelParams) (x : ℝ) :
    symmTwoStrainState p x 0 = p.ΛN / (p.μ + 2 * x) := by rfl
@[simp] lemma symmTwoStrainState_1 (p : ModelParams) (x : ℝ) :
    symmTwoStrainState p x 1 = symmI1 p x := by rfl
@[simp] lemma symmTwoStrainState_2 (p : ModelParams) (x : ℝ) :
    symmTwoStrainState p x 2 = symmI1 p x := by rfl
@[simp] lemma symmTwoStrainState_3 (p : ModelParams) (x : ℝ) :
    symmTwoStrainState p x 3 = symmR1 p x := by rfl
@[simp] lemma symmTwoStrainState_4 (p : ModelParams) (x : ℝ) :
    symmTwoStrainState p x 4 = symmR1 p x := by rfl
@[simp] lemma symmTwoStrainState_5 (p : ModelParams) (x : ℝ) :
    symmTwoStrainState p x 5 = symmS1 p x := by rfl
@[simp] lemma symmTwoStrainState_6 (p : ModelParams) (x : ℝ) :
    symmTwoStrainState p x 6 = symmS1 p x := by rfl
@[simp] lemma symmTwoStrainState_7 (p : ModelParams) (x : ℝ) :
    symmTwoStrainState p x 7 = symmI12 p x := by rfl
@[simp] lemma symmTwoStrainState_8 (p : ModelParams) (x : ℝ) :
    symmTwoStrainState p x 8 = symmI12 p x := by rfl
@[simp] lemma symmTwoStrainState_9 (p : ModelParams) (x : ℝ) :
    symmTwoStrainState p x 9 = symmR p x := by rfl
@[simp] lemma symmTwoStrainState_10 (p : ModelParams) (x : ℝ) :
    symmTwoStrainState p x 10 =
      p.ΛM / (p.κ + 2 * (p.β / symmHumanPop p x) * symmF p x) := by rfl
@[simp] lemma symmTwoStrainState_11 (p : ModelParams) (x : ℝ) :
    symmTwoStrainState p x 11 =
      ((p.β / symmHumanPop p x) * (p.ΛM / (p.κ + 2 * (p.β / symmHumanPop p x) * symmF p x)) *
        symmF p x) / (p.κ + (p.β / symmHumanPop p x) * symmF p x) := by rfl
@[simp] lemma symmTwoStrainState_12 (p : ModelParams) (x : ℝ) :
    symmTwoStrainState p x 12 = symmTwoStrainState p x 11 := by rfl
@[simp] lemma symmTwoStrainState_13 (p : ModelParams) (x : ℝ) :
    symmTwoStrainState p x 13 =
      (2 * p.β / (p.κ * symmHumanPop p x)) * symmTwoStrainState p x 11 * symmF p x := by rfl

lemma symmF_eq_add (p : ModelParams) {x : ℝ} (hx : 0 ≤ x) :
    symmF p x = symmI1 p x + symmI12 p x := by
  have hγ := p.γbar_pos.ne'; have hν := p.νbar_pos.ne'; have hδ := p.δbar_pos.ne'
  have hm2 : p.μ + 2 * x ≠ 0 := (by linarith [p.μ_pos] : 0 < p.μ + 2 * x).ne'
  have hmp : p.μ + symmP p * x ≠ 0 :=
    (by nlinarith [p.μ_pos, symmP_pos p] : 0 < p.μ + symmP p * x).ne'
  rw [symmF, symmI1, symmI12, symmQ]
  field_simp [hγ, hν, hδ, hm2, hmp]

lemma symmHumanPop_pos (p : ModelParams) {x : ℝ} (hx : 0 ≤ x) :
    0 < symmHumanPop p x := by
  have hμ := p.μ_pos; have hγ := p.γ_pos; have hν := p.ν_pos
  have hγb := p.γbar_pos; have hνb := p.νbar_pos; have hδb := p.δbar_pos
  have hp := symmP_pos p
  have hm2 : 0 < p.μ + 2 * x := by linarith
  have hmp : 0 < p.μ + symmP p * x := by nlinarith
  rw [symmHumanPop, div_pos_iff_of_pos_right hμ, sub_pos, symmI12]
  have hden_pos : 0 < p.νbar * p.γbar * p.δbar * (p.μ + 2 * x) * (p.μ + symmP p * x) := by
    positivity
  have hmul : 2 * p.δ * ((symmP p * p.ν * p.γ * p.ΛN * x ^ 2) /
      (p.νbar * p.γbar * p.δbar * (p.μ + 2 * x) * (p.μ + symmP p * x))) =
      (2 * p.δ * (symmP p * p.ν * p.γ * p.ΛN * x ^ 2)) /
        (p.νbar * p.γbar * p.δbar * (p.μ + 2 * x) * (p.μ + symmP p * x)) := by ring
  rw [hmul, div_lt_iff₀ hden_pos]
  have h1 : p.δ ≤ p.δbar := by rw [p.δbar_def]; linarith
  have h2 : p.ν < p.νbar := by rw [p.νbar_def]; linarith
  have h3 : p.γ < p.γbar := by rw [p.γbar_def]; linarith
  have h4 : 2 * p.δ * (symmP p * p.ν * p.γ * x ^ 2) <
      p.νbar * p.γbar * p.δbar * (p.μ + 2 * x) * (p.μ + symmP p * x) := by
    have hprod1 : (2 * x) * (symmP p * x) < (p.μ + 2 * x) * (p.μ + symmP p * x) := by
      have hx2 : 0 ≤ 2 * x := by linarith
      have hx_lt1 : 2 * x < p.μ + 2 * x := by linarith
      have hx_lt2 : symmP p * x < p.μ + symmP p * x := by linarith
      have ha : (2 * x) * (symmP p * x) ≤ (p.μ + 2 * x) * (symmP p * x) :=
        mul_le_mul_of_nonneg_right hx_lt1.le (mul_nonneg hp.le hx)
      have hb : (p.μ + 2 * x) * (symmP p * x) < (p.μ + 2 * x) * (p.μ + symmP p * x) :=
        mul_lt_mul_of_pos_left hx_lt2 hm2
      exact ha.trans_lt hb
    have hprod2 : p.ν * p.γ * p.δ ≤ p.νbar * p.γbar * p.δbar := by
      have ha : p.ν * p.γ ≤ p.νbar * p.γbar := mul_le_mul h2.le h3.le hγ.le hνb.le
      exact mul_le_mul ha h1 p.δ_nonneg (mul_pos hνb hγb).le
    have hxy_nn : 0 ≤ (2 * x) * (symmP p * x) := mul_nonneg (by linarith) (mul_nonneg hp.le hx)
    calc 2 * p.δ * (symmP p * p.ν * p.γ * x ^ 2)
        = (p.ν * p.γ * p.δ) * ((2 * x) * (symmP p * x)) := by ring
      _ ≤ (p.νbar * p.γbar * p.δbar) * ((2 * x) * (symmP p * x)) :=
          mul_le_mul_of_nonneg_right hprod2 hxy_nn
      _ < (p.νbar * p.γbar * p.δbar) * ((p.μ + 2 * x) * (p.μ + symmP p * x)) :=
          mul_lt_mul_of_pos_left hprod1 (mul_pos (mul_pos hνb hγb) hδb)
      _ = p.νbar * p.γbar * p.δbar * (p.μ + 2 * x) * (p.μ + symmP p * x) := by ring
  nlinarith [p.ΛN_pos]

lemma symmF_pos (p : ModelParams) {x : ℝ} (hx : 0 < x) : 0 < symmF p x := by
  rw [symmF_eq_add p hx.le]
  have hm2 : 0 < p.μ + 2 * x := by linarith [p.μ_pos]
  have hmp : 0 < p.μ + symmP p * x := by nlinarith [p.μ_pos, symmP_pos p]
  have h1 : 0 < symmI1 p x := by rw [symmI1]; have := p.ΛN_pos; have := p.γbar_pos; positivity
  have h2 : 0 ≤ symmI12 p x := by
    rw [symmI12]
    have := symmP_pos p; have := p.ν_pos; have := p.γ_pos; have := p.ΛN_pos
    have := p.νbar_pos; have := p.γbar_pos; have := p.δbar_pos
    positivity
  linarith

/-- **Disproof of the printed factor-$2$ primary infection formula (`Section 3.4`, line 654)**:
For every `p : ModelParams`, every $x > 0$, and every state `E : DengueState` whose susceptible
and primary strain-1 compartments take the form $S^{**} = \frac{\Lambda_N}{\mu + 2 x - y_{12}}$
(including both $y_{12} = 0$, i.e., $S^{**} = \frac{\Lambda_N}{\mu + 2 x}$ as in lines 654–658,
and $S^{**} = \frac{\Lambda_N}{\mu + y_1 + y_2 + y_{12}}$ from line 651) and
$I_1^{**} = \mathrm{printedSymmI1}\,p\,x = \frac{2 \Lambda_N x}{\bar{\gamma} (\mu + 2 x)}$ with
$\frac{\alpha}{M^{**}}(V_1^{**} + V_{12}^{**}) = x$ and $y_{12} < x$, `E` cannot be an equilibrium
of `vectorField p` (`vectorField p E 1 ≠ 0`). -/
theorem printedSymmI1_not_equilibrium (p : ModelParams) {x y12 : ℝ} (hx : 0 < x)
    (hy12_lt : y12 < x) (E : DengueState)
    (hS : E 0 = p.ΛN / (p.μ + 2 * x - y12))
    (hI1 : E 1 = printedSymmI1 p x)
    (hV : (p.α / vectorPop E) * (E 11 + E 13) = x) :
    vectorField p E 1 ≠ 0 := by
  rw [vectorField_1]
  have hrew : (p.α / vectorPop E) * E 0 * (E 11 + E 13) = E 0 * x := by
    rw [← hV]; ring
  rw [hrew, hS, hI1, printedSymmI1]
  have hγ := p.γbar_pos.ne'
  have hd1_pos : 0 < p.μ + 2 * x - y12 := by linarith [p.μ_pos]
  have hd2_pos : 0 < p.μ + 2 * x := by linarith [p.μ_pos]
  intro heq
  have hmul : p.ΛN * x * (p.μ + 2 * x) = 2 * p.ΛN * x * (p.μ + 2 * x - y12) := by
    have h1 : p.ΛN / (p.μ + 2 * x - y12) * x -
        p.γbar * (2 * p.ΛN * x / (p.γbar * (p.μ + 2 * x))) =
        (p.ΛN * x * (p.μ + 2 * x) - 2 * p.ΛN * x * (p.μ + 2 * x - y12)) /
          ((p.μ + 2 * x - y12) * (p.μ + 2 * x)) := by
      field_simp [hd1_pos.ne', hd2_pos.ne', hγ]
    rw [h1, div_eq_zero_iff] at heq
    rcases heq with hnum | hden
    · linarith
    · exfalso; exact (mul_pos hd1_pos hd2_pos).ne' hden
  have hLx_pos : 0 < p.ΛN * x := mul_pos p.ΛN_pos hx
  nlinarith [p.μ_pos]

/-- Likewise, the printed function `printedSymmF p x` strictly exceeds the repaired infectious
human sum `symmF p x = symmI1 p x + symmI12 p x` for every $x > 0$. -/
theorem printedSymmF_ne_symmF (p : ModelParams) {x : ℝ} (hx : 0 < x) :
    printedSymmF p x ≠ symmF p x := by
  have hdiff : printedSymmF p x - symmF p x = p.ΛN * x / (p.γbar * (p.μ + 2 * x)) := by
    rw [printedSymmF, symmF]; ring
  have hpos : 0 < p.ΛN * x / (p.γbar * (p.μ + 2 * x)) :=
    div_pos (mul_pos p.ΛN_pos hx) (mul_pos p.γbar_pos (by linarith [p.μ_pos]))
  linarith

@[simp]
lemma z2Swap_symmTwoStrainState (p : ModelParams) (x : ℝ) :
    z2Swap (symmTwoStrainState p x) = symmTwoStrainState p x := by
  ext i
  fin_cases i <;> rfl

@[simp]
lemma humanPop_symmTwoStrainState (p : ModelParams) {x : ℝ} (hx : 0 ≤ x) :
    humanPop (symmTwoStrainState p x) = symmHumanPop p x := by
  have hμ := p.μ_pos.ne'
  have hγ : p.γ + p.μ ≠ 0 := by rw [← p.γbar_def]; exact p.γbar_pos.ne'
  have hν : p.ν + p.μ ≠ 0 := by rw [← p.νbar_def]; exact p.νbar_pos.ne'
  have hδ : p.γ + p.μ + p.δ ≠ 0 := by rw [← p.δbar_def]; exact p.δbar_pos.ne'
  have hm2 : p.μ + 2 * x ≠ 0 := (by linarith [p.μ_pos] : 0 < p.μ + 2 * x).ne'
  have hmp : p.μ + symmP p * x ≠ 0 :=
    (by nlinarith [p.μ_pos, symmP_pos p] : 0 < p.μ + symmP p * x).ne'
  have hmp' : p.μ + x * symmP p ≠ 0 := by rw [mul_comm]; exact hmp
  simp only [humanPop_def, symmTwoStrainState_0, symmTwoStrainState_1, symmTwoStrainState_2,
    symmTwoStrainState_3, symmTwoStrainState_4, symmTwoStrainState_5, symmTwoStrainState_6,
    symmTwoStrainState_7, symmTwoStrainState_8, symmTwoStrainState_9,
    symmHumanPop, symmI1, symmR1, symmS1, symmI12, symmR]
  rw [p.γbar_def, p.νbar_def, p.δbar_def]
  field_simp [hμ, hγ, hν, hδ, hm2, hmp, hmp']
  ring

@[simp]
lemma vectorPop_symmTwoStrainState (p : ModelParams) {x : ℝ} (hx : 0 ≤ x) :
    vectorPop (symmTwoStrainState p x) = p.dfeU := by
  have hN_pos := symmHumanPop_pos p hx
  have hF_nonneg : 0 ≤ symmF p x := by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · simp [symmF]
    · exact (symmF_pos p hpos).le
  have hκ := p.κ_pos
  set b := (p.β / symmHumanPop p x) * symmF p x
  have hb_nonneg : 0 ≤ b := mul_nonneg (div_nonneg p.β_pos.le hN_pos.le) hF_nonneg
  have hd1 : p.κ + 2 * b ≠ 0 := (by linarith : 0 < p.κ + 2 * b).ne'
  have hd2 : p.κ + b ≠ 0 := (by linarith : 0 < p.κ + b).ne'
  simp only [vectorPop_def, symmTwoStrainState_10, symmTwoStrainState_11, symmTwoStrainState_12,
    symmTwoStrainState_13, ModelParams.dfeU_def]
  have hbv : p.β / symmHumanPop p x * symmF p x = b := rfl
  have hdiv : (p.β / symmHumanPop p x) * (p.ΛM / (p.κ + 2 * b)) * symmF p x =
      b * (p.ΛM / (p.κ + 2 * b)) := by dsimp [b]; ring
  have hb2 : (2 * p.β / (p.κ * symmHumanPop p x)) *
      (b * (p.ΛM / (p.κ + 2 * b)) / (p.κ + b)) * symmF p x =
      (2 * b ^ 2 * p.ΛM) / (p.κ * (p.κ + 2 * b) * (p.κ + b)) := by
    dsimp [b]
    field_simp [hκ.ne', hN_pos.ne', hd1, hd2]
  have hrew : 2 * (p.β / symmHumanPop p x) * symmF p x = 2 * b := by dsimp [b]; ring
  rw [hrew, hbv, hdiv, hb2]
  field_simp [hκ.ne', hd1, hd2]
  ring

/-- Scaled per-strain human infectious sum $g(x) = f(x) / x = \frac{\Lambda_N}{\bar{\gamma}
(\mu + 2 x)} \left(1 + \frac{p q x}{\mu + p x}\right)$, well-defined and continuous on
$[0, \infty)$ with $g(0) = S^* / \bar{\gamma}$. -/
noncomputable def symmReducedG (p : ModelParams) (x : ℝ) : ℝ :=
  (p.ΛN / (p.γbar * (p.μ + 2 * x))) *
    (1 + symmP p * symmQ p * x / (p.μ + symmP p * x))

/-- Definitional unfolding of `symmReducedG`. -/
lemma symmReducedG_def (p : ModelParams) (x : ℝ) :
    symmReducedG p x = (p.ΛN / (p.γbar * (p.μ + 2 * x))) *
      (1 + symmP p * symmQ p * x / (p.μ + symmP p * x)) := by rfl

/-- Reduced scalar equilibrium function
$H(p, x) = (\alpha - x) \beta g(x) - \kappa N^{**}(x)$ whose positive roots $x > 0$ are in
bijection with positive $\mathbb{Z}_2$-symmetric two-strain equilibria of `vectorField p`. -/
noncomputable def symmResidual (p : ModelParams) (x : ℝ) : ℝ :=
  (p.α - x) * p.β * symmReducedG p x - p.κ * symmHumanPop p x

/-- Definitional unfolding of `symmResidual`. -/
lemma symmResidual_def (p : ModelParams) (x : ℝ) :
    symmResidual p x = (p.α - x) * p.β * symmReducedG p x - p.κ * symmHumanPop p x := by rfl

lemma symmF_eq_mul_symmReducedG (p : ModelParams) (x : ℝ) :
    symmF p x = x * symmReducedG p x := by
  rw [symmF, symmReducedG]
  ring

/-- **Exact steady-state theorem for repaired symmetric two-strain states (`Section 3.4`)**:
For any $x > 0$ satisfying `symmResidual p x = 0`, `symmTwoStrainState p x` is an admissible,
strictly positive, $\mathbb{Z}_2$-symmetric equilibrium of `vectorField p` satisfying both
`\eqref{Eq:D1}` and `\eqref{Eq:D2}` with $y = \mathrm{symmY}\,p\,x$. -/
theorem vectorField_symmTwoStrainState_eq_zero (p : ModelParams) {x : ℝ} (hx : 0 < x)
    (hres : symmResidual p x = 0) :
    IsAdmissibleState (symmTwoStrainState p x) ∧
    (∀ i : Fin 14, 0 < symmTwoStrainState p x i) ∧
    vectorField p (symmTwoStrainState p x) = 0 ∧
    (p.β / symmHumanPop p x) * symmF p x *
        (p.ΛM / (p.κ + 2 * p.β * symmF p x / symmHumanPop p x) -
          p.dfeU / p.α * symmY p x) -
      p.κ * p.dfeU / p.α * symmY p x = 0 ∧
    (2 * p.β / symmHumanPop p x) * symmY p x * symmF p x -
      p.κ * (x - symmY p x) = 0 := by
  have hN_pos := symmHumanPop_pos p hx.le
  have hF_pos := symmF_pos p hx
  have hα := p.α_pos; have hβ := p.β_pos; have hμ := p.μ_pos; have hκ := p.κ_pos
  have hγ := p.γ_pos; have hν := p.ν_pos; have hΛN := p.ΛN_pos; have hΛM := p.ΛM_pos
  have hγb := p.γbar_pos; have hνb := p.νbar_pos; have hδb := p.δbar_pos
  have hp := symmP_pos p
  have hm2 : 0 < p.μ + 2 * x := by linarith
  have hmp : 0 < p.μ + symmP p * x := by nlinarith
  set n := symmHumanPop p x
  set fx := symmF p x
  set b := (p.β / n) * fx
  have hb_pos : 0 < b := mul_pos (div_pos hβ hN_pos) hF_pos
  have hd1_pos : 0 < p.κ + 2 * b := by linarith
  have hd2_pos : 0 < p.κ + b := by linarith
  have hab_eq : p.α * b / (p.κ + b) = x := by
    have h1 : (p.α - x) * p.β * symmReducedG p x = p.κ * n := sub_eq_zero.1 hres
    have hfx : fx = x * symmReducedG p x := symmF_eq_mul_symmReducedG p x
    rw [div_eq_iff hd2_pos.ne']
    dsimp [b]
    rw [hfx]
    have h2 : p.α * (p.β / n * (x * symmReducedG p x)) =
        x * ((p.α * p.β * symmReducedG p x) / n) := by ring
    have h3 : x * (p.κ + p.β / n * (x * symmReducedG p x)) =
        x * ((p.κ * n + x * p.β * symmReducedG p x) / n) := by
      field_simp [hN_pos.ne']
    rw [h2, h3]
    congr 1
    field_simp [hN_pos.ne']
    linarith
  have hi1_pos : 0 < symmI1 p x := by rw [symmI1]; positivity
  have hr1_pos : 0 < symmR1 p x := by rw [symmR1]; positivity
  have hs1_pos : 0 < symmS1 p x := by rw [symmS1]; positivity
  have hi12_pos : 0 < symmI12 p x := by rw [symmI12]; positivity
  have hr_pos : 0 < symmR p x := by rw [symmR]; positivity
  have hu_pos : 0 < p.ΛM / (p.κ + 2 * (p.β / n) * fx) := by
    have heq : p.κ + 2 * (p.β / n) * fx = p.κ + 2 * b := by dsimp [b]; ring
    rw [heq]; exact div_pos hΛM hd1_pos
  have hv1_pos : 0 < (p.β / n * (p.ΛM / (p.κ + 2 * (p.β / n) * fx)) * fx) /
      (p.κ + p.β / n * fx) := by
    have h1 : 0 < p.β / n := div_pos hβ hN_pos
    positivity
  have hv12_pos : 0 < 2 * p.β / (p.κ * n) *
      ((p.β / n * (p.ΛM / (p.κ + 2 * (p.β / n) * fx)) * fx) / (p.κ + p.β / n * fx)) * fx := by
    have h1 : 0 < 2 * p.β / (p.κ * n) := div_pos (by positivity) (mul_pos hκ hN_pos)
    positivity
  have hpos_all : ∀ i : Fin 14, 0 < symmTwoStrainState p x i := by
    intro i
    fin_cases i
    · change 0 < p.ΛN / (p.μ + 2 * x); exact div_pos hΛN hm2
    · exact hi1_pos
    · exact hi1_pos
    · exact hr1_pos
    · exact hr1_pos
    · exact hs1_pos
    · exact hs1_pos
    · exact hi12_pos
    · exact hi12_pos
    · exact hr_pos
    · exact hu_pos
    · exact hv1_pos
    · exact hv1_pos
    · exact hv12_pos
  have hadm : IsAdmissibleState (symmTwoStrainState p x) := by
    refine ⟨fun i ↦ (hpos_all i).le, ?_, ?_⟩
    · rw [humanPop_symmTwoStrainState p hx.le]; exact hN_pos
    · rw [vectorPop_symmTwoStrainState p hx.le]; exact p.dfeU_pos
  set E := symmTwoStrainState p x
  have hM_eq : vectorPop E = p.dfeU := vectorPop_symmTwoStrainState p hx.le
  have hN_eq : humanPop E = n := humanPop_symmTwoStrainState p hx.le
  have hE0 : E 0 = p.ΛN / (p.μ + 2 * x) := symmTwoStrainState_0 p x
  have hE1 : E 1 = symmI1 p x := symmTwoStrainState_1 p x
  have hE2 : E 2 = symmI1 p x := symmTwoStrainState_2 p x
  have hE3 : E 3 = symmR1 p x := symmTwoStrainState_3 p x
  have hE4 : E 4 = symmR1 p x := symmTwoStrainState_4 p x
  have hE5 : E 5 = symmS1 p x := symmTwoStrainState_5 p x
  have hE6 : E 6 = symmS1 p x := symmTwoStrainState_6 p x
  have hE7 : E 7 = symmI12 p x := symmTwoStrainState_7 p x
  have hE8 : E 8 = symmI12 p x := symmTwoStrainState_8 p x
  have hE9 : E 9 = symmR p x := symmTwoStrainState_9 p x
  have hE10 : E 10 = p.ΛM / (p.κ + 2 * b) := by
    rw [show E = symmTwoStrainState p x from rfl, symmTwoStrainState_10]
    have heq : 2 * (p.β / n) * fx = 2 * b := by dsimp [b]; ring
    rw [heq]
  have hE11 : E 11 = b * (p.ΛM / (p.κ + 2 * b)) / (p.κ + b) := by
    rw [show E = symmTwoStrainState p x from rfl, symmTwoStrainState_11]
    have h1 : 2 * (p.β / n) * fx = 2 * b := by dsimp [b]; ring
    have h2 : p.β / n * (p.ΛM / (p.κ + 2 * b)) * fx = b * (p.ΛM / (p.κ + 2 * b)) := by
      dsimp [b]; ring
    have h3 : p.β / n * fx = b := rfl
    rw [h1, h2, h3]
  have hE12 : E 12 = E 11 := symmTwoStrainState_12 p x
  have hE13 : E 13 = (2 * b / p.κ) * E 11 := by
    dsimp only [E, n, fx, b]
    rw [symmTwoStrainState_13]
    field_simp [hκ.ne', hN_pos.ne']
  have hv_sum : E 11 + E 13 = p.dfeU * (b / (p.κ + b)) := by
    rw [hE13, hE11, ModelParams.dfeU_def]
    field_simp [hκ.ne', hd1_pos.ne', hd2_pos.ne']
  have hrate_α : (p.α / vectorPop E) * (E 11 + E 13) = x := by
    rw [hM_eq, hv_sum]
    have hU := p.dfeU_pos.ne'
    calc (p.α / p.dfeU) * (p.dfeU * (b / (p.κ + b)))
        = p.α * b / (p.κ + b) := by field_simp [hU]
      _ = x := hab_eq
  have hrate_2 : (p.α / vectorPop E) * (E 12 + E 13) = x := by rwa [hE12]
  have hrate_σ : (p.σ / vectorPop E) * (E 12 + E 13) = symmP p * x := by
    have hσ : p.σ = symmP p * p.α := by rw [symmP, div_mul_cancel₀ _ hα.ne']
    calc (p.σ / vectorPop E) * (E 12 + E 13)
        = symmP p * ((p.α / vectorPop E) * (E 12 + E 13)) := by rw [hσ]; ring
      _ = symmP p * x := by rw [hrate_2]
  have hrate_σ1 : (p.σ / vectorPop E) * (E 11 + E 13) = symmP p * x := by rwa [← hE12]
  have hI_sum : E 1 + E 8 = fx := by rw [hE1, hE8]; exact (symmF_eq_add p hx.le).symm
  have hI_sum2 : E 2 + E 7 = fx := by rw [hE2, hE7]; exact (symmF_eq_add p hx.le).symm
  have hvF : vectorField p E = 0 := by
    ext idx
    fin_cases idx
    · change vectorField p E 0 = 0
      rw [vectorField_0]
      have htot : (p.α / vectorPop E) * E 0 * (E 11 + E 12 + 2 * E 13) =
          E 0 * (((p.α / vectorPop E) * (E 11 + E 13)) +
            ((p.α / vectorPop E) * (E 12 + E 13))) := by ring
      rw [htot, hrate_α, hrate_2, hE0]
      field_simp [hm2.ne']; ring
    · change vectorField p E 1 = 0
      rw [vectorField_1]
      have h1 : (p.α / vectorPop E) * E 0 * (E 11 + E 13) = E 0 * x := by
        rw [← hrate_α]; ring
      rw [h1, hE0, hE1, symmI1]
      field_simp [hm2.ne', hγb.ne']; ring
    · change vectorField p E 2 = 0
      rw [vectorField_2]
      have h1 : (p.α / vectorPop E) * E 0 * (E 12 + E 13) = E 0 * x := by
        rw [← hrate_2]; ring
      rw [h1, hE0, hE2, symmI1]
      field_simp [hm2.ne', hγb.ne']; ring
    · change vectorField p E 3 = 0
      rw [vectorField_3, hE1, hE3, symmI1, symmR1]
      field_simp [hm2.ne', hγb.ne', hνb.ne']; ring
    · change vectorField p E 4 = 0
      rw [vectorField_4, hE2, hE4, symmI1, symmR1]
      field_simp [hm2.ne', hγb.ne', hνb.ne']; ring
    · change vectorField p E 5 = 0
      rw [vectorField_5]
      have h1 : (p.σ / vectorPop E) * E 5 * (E 12 + E 13) = E 5 * (symmP p * x) := by
        rw [← hrate_σ]; ring
      rw [h1, hE3, hE5, symmR1, symmS1]
      field_simp [hm2.ne', hmp.ne', hγb.ne', hνb.ne']; ring
    · change vectorField p E 6 = 0
      rw [vectorField_6]
      have h1 : (p.σ / vectorPop E) * E 6 * (E 11 + E 13) = E 6 * (symmP p * x) := by
        rw [← hrate_σ1]; ring
      rw [h1, hE4, hE6, symmR1, symmS1]
      field_simp [hm2.ne', hmp.ne', hγb.ne', hνb.ne']; ring
    · change vectorField p E 7 = 0
      rw [vectorField_7]
      have h1 : (p.σ / vectorPop E) * E 5 * (E 12 + E 13) = E 5 * (symmP p * x) := by
        rw [← hrate_σ]; ring
      rw [h1, hE5, hE7, symmS1, symmI12]
      field_simp [hm2.ne', hmp.ne', hγb.ne', hνb.ne', hδb.ne']; ring
    · change vectorField p E 8 = 0
      rw [vectorField_8]
      have h1 : (p.σ / vectorPop E) * E 6 * (E 11 + E 13) = E 6 * (symmP p * x) := by
        rw [← hrate_σ1]; ring
      rw [h1, hE6, hE8, symmS1, symmI12]
      field_simp [hm2.ne', hmp.ne', hγb.ne', hνb.ne', hδb.ne']; ring
    · change vectorField p E 9 = 0
      rw [vectorField_9, hE7, hE8, hE9, symmI12, symmR]
      field_simp [hμ.ne', hm2.ne', hmp.ne', hγb.ne', hνb.ne', hδb.ne']; ring
    · change vectorField p E 10 = 0
      rw [vectorField_10, hN_eq]
      have hsum4 : E 1 + E 2 + E 7 + E 8 = 2 * fx := by linarith [hI_sum, hI_sum2]
      rw [hsum4, hE10]
      have hbf : (p.β / n) * (p.ΛM / (p.κ + 2 * b)) * (2 * fx) =
          2 * b * (p.ΛM / (p.κ + 2 * b)) := by dsimp [b]; ring
      rw [hbf]
      field_simp [hd1_pos.ne']; ring
    · change vectorField p E 11 = 0
      rw [vectorField_11, hN_eq, hI_sum, hI_sum2, hE10, hE11]
      have hb1 : (p.β / n) * (p.ΛM / (p.κ + 2 * b)) * fx = b * (p.ΛM / (p.κ + 2 * b)) := by
        dsimp [b]; ring
      have hb2 : (p.β / n) * ((b * (p.ΛM / (p.κ + 2 * b))) / (p.κ + b)) * fx =
          b * ((b * (p.ΛM / (p.κ + 2 * b))) / (p.κ + b)) := by
        dsimp [b]; ring
      rw [hb1, hb2]
      field_simp [hd1_pos.ne', hd2_pos.ne']; ring
    · change vectorField p E 12 = 0
      rw [vectorField_12, hN_eq, hI_sum, hI_sum2, hE10, hE12, hE11]
      have hb1 : (p.β / n) * (p.ΛM / (p.κ + 2 * b)) * fx = b * (p.ΛM / (p.κ + 2 * b)) := by
        dsimp [b]; ring
      have hb2 : (p.β / n) * ((b * (p.ΛM / (p.κ + 2 * b))) / (p.κ + b)) * fx =
          b * ((b * (p.ΛM / (p.κ + 2 * b))) / (p.κ + b)) := by
        dsimp [b]; ring
      rw [hb1, hb2]
      field_simp [hd1_pos.ne', hd2_pos.ne']; ring
    · change vectorField p E 13 = 0
      rw [vectorField_13, hN_eq, hI_sum, hI_sum2, hE12, hE13]
      have hbf : (p.β / n) * E 11 * fx = b * E 11 := by dsimp [b]; ring
      rw [hbf]
      field_simp [hκ.ne']
      ring
  have hy_eq : symmY p x = (p.κ * x) / (p.κ + 2 * b) := by
    rw [symmY]
    have hd_eq : p.κ + 2 * p.β * fx / n = p.κ + 2 * b := by dsimp [b]; ring
    rw [hd_eq]
  have hD2 : (2 * p.β / n) * symmY p x * fx - p.κ * (x - symmY p x) = 0 := by
    rw [hy_eq]
    have h2bf : (2 * p.β / n) * ((p.κ * x) / (p.κ + 2 * b)) * fx =
        2 * b * ((p.κ * x) / (p.κ + 2 * b)) := by dsimp [b]; ring
    rw [h2bf]
    field_simp [hd1_pos.ne']; ring
  have hD1 : (p.β / n) * fx * (p.ΛM / (p.κ + 2 * p.β * fx / n) - p.dfeU / p.α * symmY p x) -
      p.κ * p.dfeU / p.α * symmY p x = 0 := by
    rw [hy_eq, ModelParams.dfeU_def]
    have hd_eq : p.κ + 2 * p.β * fx / n = p.κ + 2 * b := by dsimp [b]; ring
    have hpb_eq : (p.β / n) * fx = b := rfl
    rw [hd_eq, hpb_eq, ← hab_eq]
    field_simp [hκ.ne', hα.ne', hd1_pos.ne', hd2_pos.ne']
    ring
  exact ⟨hadm, hpos_all, hvF, hD1, hD2⟩

end Papers.arxiv_2601_07403
