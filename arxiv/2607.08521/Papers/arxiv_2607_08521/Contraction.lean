module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuilong Yang, Zengfu Wang, Hua Lan, and
   Jing Fu, "On the Convergence of Belief Propagation for Multipath Data Association in Target
   Tracking", arXiv:2607.08521 (v1), https://arxiv.org/abs/2607.08521. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08521.BeliefPropagation

/-!
# Contraction Properties of MPDA Message Updates (`arXiv:2607.08521v1`)

Formalization of Section III.C (Proposition 1) of Kuilong Yang,
Zengfu Wang, Hua Lan, and Jing Fu, *"On the Convergence of Belief Propagation for Multipath Data
Association in Target Tracking"* (`arXiv:2607.08521v1`,
`autosam_MPDA_V4.tex`):

1. The Williams--Lau logarithmic contraction factor $\alpha(L, c) = \frac{\log((1 + cL)/(1 + c))}
   {\log L}$, its nonnegativity, strict positivity, sub-unit bound $\alpha(L, c) < 1$, and strict
   monotonicity in both arguments.
2. Canonical fractional reformulation of the synchronous MPDA belief propagation updates
   $\boldsymbol{g}(\boldsymbol{\mu}^{\mathcal{M}})$ and
   $\boldsymbol{h}(\boldsymbol{\mu}^{\mathcal{T}})$ via the fractional coefficients
   $c_{i,j,\tau}^{\mathcal{M}}(\boldsymbol{\mu}^{\mathcal{M}})$ and
   $c_{i,j,\tau}^{\mathcal{T}}(\boldsymbol{\mu}^{\mathcal{T}})$.
3. Compact coordinate boxes $\Omega_{\mathcal{M}} = [L_{\mathcal{M}}, U_{\mathcal{M}}]^t$ and
   $\Omega_{\mathcal{T}} = [L_{\mathcal{T}}, U_{\mathcal{T}}]^t$, logarithmic diameter bounds
   $d(\boldsymbol{\mu}, \tilde{\boldsymbol{\mu}}) \le \log(U / L)$, and supremal coefficients
   $C_{\mathcal{M}}^*$ (`\eqref{Eq:CM}`) and $C_{\mathcal{T}}^*$ (`\eqref{Eq:CT}`).
4. **Proposition 1** (`\label{prop:contraction}`, `\eqref{Eq:g_contraction}`,
   `\eqref{Eq:h_contraction}`): contraction of $\boldsymbol{g}$ on $\Omega_{\mathcal{M}}$ with
   factor $\alpha(U_{\mathcal{M}} / L_{\mathcal{M}}, C_{\mathcal{M}}^*) \in [0, 1)$ and of
   $\boldsymbol{h}$ on $\Omega_{\mathcal{T}}$ with factor
   $\alpha(U_{\mathcal{T}} / L_{\mathcal{T}}, C_{\mathcal{T}}^*) \in [0, 1)$ under standard Lean
   axioms.

## Main declarations

- **Williams--Lau contraction factor**:
  `Papers.arxiv_2607_08521.mpdaContractionFactor`,
  `Papers.arxiv_2607_08521.mpdaContractionFactor_def`,
  `Papers.arxiv_2607_08521.mpdaContractionFactor_nonneg`,
  `Papers.arxiv_2607_08521.mpdaContractionFactor_pos`,
  `Papers.arxiv_2607_08521.mpdaContractionFactor_lt_one`,
  `Papers.arxiv_2607_08521.strictMonoOn_mpdaContractionFactor_left`,
  `Papers.arxiv_2607_08521.strictMonoOn_mpdaContractionFactor_right`.
- **Canonical fractional coefficients and reformulation**:
  `Papers.arxiv_2607_08521.mpdaTargetFracCoeff`,
  `Papers.arxiv_2607_08521.mpdaTargetFracCoeff_def`,
  `Papers.arxiv_2607_08521.mpdaTargetFracCoeff_nonneg`,
  `Papers.arxiv_2607_08521.mpdaTargetUpdate_eq_canonical_frac`,
  `Papers.arxiv_2607_08521.mpdaMeasFracCoeff`,
  `Papers.arxiv_2607_08521.mpdaMeasFracCoeff_def`,
  `Papers.arxiv_2607_08521.mpdaMeasFracCoeff_nonneg`,
  `Papers.arxiv_2607_08521.mpdaMeasUpdate_eq_canonical_frac`.
- **Compact boxes and supremal coefficients (`\eqref{Eq:CM}`, `\eqref{Eq:CT}`)**:
  `Papers.arxiv_2607_08521.mpdaMessageBox`,
  `Papers.arxiv_2607_08521.mpdaLogDist_le_log_div_of_mem_box`,
  `Papers.arxiv_2607_08521.mpdaSupCoeffM`,
  `Papers.arxiv_2607_08521.mpdaSupCoeffT`,
  `Papers.arxiv_2607_08521.mpdaSupCoeffM_nonneg`,
  `Papers.arxiv_2607_08521.mpdaSupCoeffT_nonneg`,
  `Papers.arxiv_2607_08521.mpdaTargetFracCoeff_le_mpdaSupCoeffM`,
  `Papers.arxiv_2607_08521.mpdaMeasFracCoeff_le_mpdaSupCoeffT`,
  `Papers.arxiv_2607_08521.exists_mpdaTargetFracCoeff_eq_mpdaSupCoeffM`,
  `Papers.arxiv_2607_08521.exists_mpdaMeasFracCoeff_eq_mpdaSupCoeffT`.
- **Proposition 1**:
  `Papers.arxiv_2607_08521.mpdaTargetUpdate_contraction`,
  `Papers.arxiv_2607_08521.mpdaMeasUpdate_contraction`,
  `Papers.arxiv_2607_08521.mpda_message_contraction`.

## Source correspondence

`autosam_MPDA_V4.tex` (Section III.C, lines 654--764):
- Contraction factor $\alpha(L, c) = \frac{\log((1 + cL)/(1 + c))}{\log L}$ (lines 667--672,
  line 762): `Papers.arxiv_2607_08521.mpdaContractionFactor` and monotonicity/bound lemmas.
- Canonical fractional form coefficients
  $c_{i,j,\tau}^{\mathcal{M}}(\boldsymbol{\mu}^{\mathcal{M}})$ and
  $c_{i,j,\tau}^{\mathcal{T}}(\boldsymbol{\mu}^{\mathcal{T}})$ (lines 717--727) and fractional
  identities (lines 740--755): `Papers.arxiv_2607_08521.mpdaTargetFracCoeff`,
  `Papers.arxiv_2607_08521.mpdaMeasFracCoeff`,
  `Papers.arxiv_2607_08521.mpdaTargetUpdate_eq_canonical_frac`,
  `Papers.arxiv_2607_08521.mpdaMeasUpdate_eq_canonical_frac`.
- Compact boxes $\Omega_{\mathcal{M}} = [L_{\mathcal{M}}, U_{\mathcal{M}}]^t$,
  $\Omega_{\mathcal{T}} = [L_{\mathcal{T}}, U_{\mathcal{T}}]^t$, diameter bounds (lines 672--680,
  lines 758--759), and supremal coefficients $C_{\mathcal{M}}^*$ (`\eqref{Eq:CM}`) and
  $C_{\mathcal{T}}^*$ (`\eqref{Eq:CT}`): `Papers.arxiv_2607_08521.mpdaMessageBox`,
  `Papers.arxiv_2607_08521.mpdaLogDist_le_log_div_of_mem_box`,
  `Papers.arxiv_2607_08521.mpdaSupCoeffM`, `Papers.arxiv_2607_08521.mpdaSupCoeffT`.
- Proposition 1 (`\label{prop:contraction}`, `\eqref{Eq:g_contraction}`,
  `\eqref{Eq:h_contraction}`, lines 664--728):
  `Papers.arxiv_2607_08521.mpdaTargetUpdate_contraction`,
  `Papers.arxiv_2607_08521.mpdaMeasUpdate_contraction`,
  `Papers.arxiv_2607_08521.mpda_message_contraction`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2607_08521

section ContractionFactor

/-- The Williams--Lau logarithmic contraction factor
$$\alpha(L, c) = \frac{\log\frac{1 + cL}{1 + c}}{\log L}$$
from Section III.C (line 667). -/
noncomputable def mpdaContractionFactor (L c : ℝ) : ℝ :=
  Real.mobiusLogFactor L c

/-- Unfolding formula for `mpdaContractionFactor`. -/
lemma mpdaContractionFactor_def (L c : ℝ) :
    mpdaContractionFactor L c = Real.log ((1 + c * L) / (1 + c)) / Real.log L :=
  rfl

/-- At $c = 0$, `mpdaContractionFactor L 0 = 0`. -/
@[simp]
lemma mpdaContractionFactor_zero_right (L : ℝ) : mpdaContractionFactor L 0 = 0 :=
  Real.mobiusLogFactor_zero_right L

/-- At $L = 1$, `mpdaContractionFactor 1 c = 0`. -/
@[simp]
lemma mpdaContractionFactor_one_left (c : ℝ) : mpdaContractionFactor 1 c = 0 :=
  Real.mobiusLogFactor_one_left c

/-- Nonnegativity of `mpdaContractionFactor L c` for $L \ge 1$ and $c \ge 0$. -/
theorem mpdaContractionFactor_nonneg {L c : ℝ} (hL : 1 ≤ L) (hc : 0 ≤ c) :
    0 ≤ mpdaContractionFactor L c :=
  Real.mobiusLogFactor_nonneg hL hc

/-- Strict positivity of `mpdaContractionFactor L c` for $L > 1$ and $c > 0$. -/
theorem mpdaContractionFactor_pos {L c : ℝ} (hL : 1 < L) (hc : 0 < c) :
    0 < mpdaContractionFactor L c :=
  Real.mobiusLogFactor_pos hL hc

/-- Sub-unit bound `mpdaContractionFactor L c < 1` for $L > 1$ and $c \ge 0$
(Proposition 1, lines 670--671, line 762). -/
theorem mpdaContractionFactor_lt_one {L c : ℝ} (hL : 1 < L) (hc : 0 ≤ c) :
    mpdaContractionFactor L c < 1 :=
  Real.mobiusLogFactor_lt_one hL hc

/-- For fixed $c > 0$, $L \mapsto \alpha(L, c)$ is strictly increasing on $(1, \infty)$
(Proposition 1, lines 671--672). -/
theorem strictMonoOn_mpdaContractionFactor_left {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (fun L ↦ mpdaContractionFactor L c) (Set.Ioi 1) :=
  Real.strictMonoOn_mobiusLogFactor_left hc

/-- For fixed $L > 1$, $c \mapsto \alpha(L, c)$ is strictly increasing on $[0, \infty)$
(line 762). -/
theorem strictMonoOn_mpdaContractionFactor_right {L : ℝ} (hL : 1 < L) :
    StrictMonoOn (mpdaContractionFactor L) (Set.Ici 0) :=
  Real.strictMonoOn_mobiusLogFactor_right hL

end ContractionFactor

section CanonicalFractionalForm

/-- Canonical fractional form coefficient
$c_{i,j,\tau}^{\mathcal{M}}(\boldsymbol{\mu}^{\mathcal{M}})$ from lines 717--721:
$$c_{i,j,\tau}^{\mathcal{M}}(\boldsymbol{\mu}^{\mathcal{M}}) =
\frac{1}{\overline{\mu}_{\mathcal{E}}^{i,0,\tau}}
\sum_{j_1 \neq j} \overline{\mu}_{\mathcal{E}}^{i,j_1,\tau}\,
\overline{\mu}_{\mathcal{M}}^{i,j_1,\tau}.$$ -/
noncomputable def mpdaTargetFracCoeff {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μM : MPDAMessageVec X Y M) (idx : MPDAIndex X Y M) : ℝ :=
  (1 / μE.missed idx.1 idx.2.2) *
    ∑ j₁ ∈ Finset.univ.erase idx.2.1, μE.target idx.1 j₁ idx.2.2 * μM (idx.1, j₁, idx.2.2)

/-- Unfolding formula for `mpdaTargetFracCoeff`. -/
lemma mpdaTargetFracCoeff_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μM : MPDAMessageVec X Y M) (idx : MPDAIndex X Y M) :
    mpdaTargetFracCoeff μE μM idx =
      (1 / μE.missed idx.1 idx.2.2) *
        ∑ j₁ ∈ Finset.univ.erase idx.2.1, μE.target idx.1 j₁ idx.2.2 * μM (idx.1, j₁, idx.2.2) :=
  rfl

/-- Coordinate evaluation of `mpdaTargetFracCoeff`. -/
@[simp]
lemma mpdaTargetFracCoeff_apply {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μM : MPDAMessageVec X Y M) (i : Fin X) (j : Fin Y) (τ : Fin M) :
    mpdaTargetFracCoeff μE μM (i, j, τ) =
      (1 / μE.missed i τ) *
        ∑ j₁ ∈ Finset.univ.erase j, μE.target i j₁ τ * μM (i, j₁, τ) :=
  rfl

/-- Nonnegativity of `mpdaTargetFracCoeff` on nonnegative message vectors. -/
theorem mpdaTargetFracCoeff_nonneg {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    {μM : MPDAMessageVec X Y M} (hμM : ∀ k, 0 ≤ μM k) (idx : MPDAIndex X Y M) :
    0 ≤ mpdaTargetFracCoeff μE μM idx := by
  rw [mpdaTargetFracCoeff_def]
  refine mul_nonneg (one_div_nonneg.mpr (μE.missedPos idx.1 idx.2.2).le) ?_
  exact Finset.sum_nonneg fun j₁ _ ↦
    mul_nonneg (μE.targetPos idx.1 j₁ idx.2.2).le (hμM (idx.1, j₁, idx.2.2))

/-- Coordinatewise monotonicity of `mpdaTargetFracCoeff` in $\boldsymbol{\mu}^{\mathcal{M}}$. -/
theorem mpdaTargetFracCoeff_mono {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    {μM₁ μM₂ : MPDAMessageVec X Y M} (hμ : ∀ k, μM₁ k ≤ μM₂ k) (idx : MPDAIndex X Y M) :
    mpdaTargetFracCoeff μE μM₁ idx ≤ mpdaTargetFracCoeff μE μM₂ idx := by
  rw [mpdaTargetFracCoeff_def, mpdaTargetFracCoeff_def]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (μE.missedPos idx.1 idx.2.2).le)
  exact Finset.sum_le_sum fun j₁ _ ↦
    mul_le_mul_of_nonneg_left (hμ (idx.1, j₁, idx.2.2)) (μE.targetPos idx.1 j₁ idx.2.2).le

/-- Canonical fractional form identity for $g_{i,j,\tau}(\boldsymbol{\mu}^{\mathcal{M}})$
(lines 745--749):
$$g_{i,j,\tau}(\boldsymbol{\mu}^{\mathcal{M}}) =
\frac{1 / \overline{\mu}_{\mathcal{E}}^{i,0,\tau}}
{1 + c_{i,j,\tau}^{\mathcal{M}}(\boldsymbol{\mu}^{\mathcal{M}})}.$$ -/
theorem mpdaTargetUpdate_eq_canonical_frac {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μM : MPDAMessageVec X Y M) (i : Fin X) (j : Fin Y) (τ : Fin M) :
    mpdaTargetUpdate μE μM (i, j, τ) =
      (1 / μE.missed i τ) / (1 + mpdaTargetFracCoeff μE μM (i, j, τ)) := by
  rw [mpdaTargetUpdate_apply, mpdaTargetFracCoeff_apply]
  have hm : μE.missed i τ ≠ 0 := (μE.missedPos i τ).ne'
  rw [one_div_mul_eq_div, one_add_div hm, div_div_div_cancel_right₀ hm]

/-- Canonical fractional form coefficient
$c_{i,j,\tau}^{\mathcal{T}}(\boldsymbol{\mu}^{\mathcal{T}})$ from lines 723--727:
$$c_{i,j,\tau}^{\mathcal{T}}(\boldsymbol{\mu}^{\mathcal{T}}) =
\frac{1}{\overline{\mu}_{\mathcal{E}}^{0,j}}
\sum_{(i_1, \tau_1) \neq (i, \tau)} \overline{\mu}_{\mathcal{E}}^{i_1,j,\tau_1}\,
\overline{\mu}_{\mathcal{T}}^{i_1,j,\tau_1}.$$ -/
noncomputable def mpdaMeasFracCoeff {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μT : MPDAMessageVec X Y M) (idx : MPDAIndex X Y M) : ℝ :=
  (1 / μE.clutter idx.2.1) *
    ∑ p ∈ Finset.univ.erase (idx.1, idx.2.2),
      μE.target p.1 idx.2.1 p.2 * μT (p.1, idx.2.1, p.2)

/-- Unfolding formula for `mpdaMeasFracCoeff`. -/
lemma mpdaMeasFracCoeff_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μT : MPDAMessageVec X Y M) (idx : MPDAIndex X Y M) :
    mpdaMeasFracCoeff μE μT idx =
      (1 / μE.clutter idx.2.1) *
        ∑ p ∈ Finset.univ.erase (idx.1, idx.2.2),
          μE.target p.1 idx.2.1 p.2 * μT (p.1, idx.2.1, p.2) :=
  rfl

/-- Coordinate evaluation of `mpdaMeasFracCoeff`. -/
@[simp]
lemma mpdaMeasFracCoeff_apply {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μT : MPDAMessageVec X Y M) (i : Fin X) (j : Fin Y) (τ : Fin M) :
    mpdaMeasFracCoeff μE μT (i, j, τ) =
      (1 / μE.clutter j) *
        ∑ p ∈ Finset.univ.erase (i, τ), μE.target p.1 j p.2 * μT (p.1, j, p.2) :=
  rfl

/-- Nonnegativity of `mpdaMeasFracCoeff` on nonnegative message vectors. -/
theorem mpdaMeasFracCoeff_nonneg {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    {μT : MPDAMessageVec X Y M} (hμT : ∀ k, 0 ≤ μT k) (idx : MPDAIndex X Y M) :
    0 ≤ mpdaMeasFracCoeff μE μT idx := by
  rw [mpdaMeasFracCoeff_def]
  refine mul_nonneg (one_div_nonneg.mpr (μE.clutterPos idx.2.1).le) ?_
  exact Finset.sum_nonneg fun p _ ↦
    mul_nonneg (μE.targetPos p.1 idx.2.1 p.2).le (hμT (p.1, idx.2.1, p.2))

/-- Coordinatewise monotonicity of `mpdaMeasFracCoeff` in $\boldsymbol{\mu}^{\mathcal{T}}$. -/
theorem mpdaMeasFracCoeff_mono {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    {μT₁ μT₂ : MPDAMessageVec X Y M} (hμ : ∀ k, μT₁ k ≤ μT₂ k) (idx : MPDAIndex X Y M) :
    mpdaMeasFracCoeff μE μT₁ idx ≤ mpdaMeasFracCoeff μE μT₂ idx := by
  rw [mpdaMeasFracCoeff_def, mpdaMeasFracCoeff_def]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (μE.clutterPos idx.2.1).le)
  exact Finset.sum_le_sum fun p _ ↦
    mul_le_mul_of_nonneg_left (hμ (p.1, idx.2.1, p.2)) (μE.targetPos p.1 idx.2.1 p.2).le

/-- Canonical fractional form identity for $h_{i,j,\tau}(\boldsymbol{\mu}^{\mathcal{T}})$
(lines 750--754):
$$h_{i,j,\tau}(\boldsymbol{\mu}^{\mathcal{T}}) =
\frac{1 / \overline{\mu}_{\mathcal{E}}^{0,j}}
{1 + c_{i,j,\tau}^{\mathcal{T}}(\boldsymbol{\mu}^{\mathcal{T}})}.$$ -/
theorem mpdaMeasUpdate_eq_canonical_frac {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μT : MPDAMessageVec X Y M) (i : Fin X) (j : Fin Y) (τ : Fin M) :
    mpdaMeasUpdate μE μT (i, j, τ) =
      (1 / μE.clutter j) / (1 + mpdaMeasFracCoeff μE μT (i, j, τ)) := by
  rw [mpdaMeasUpdate_apply, mpdaMeasFracCoeff_apply]
  have hc : μE.clutter j ≠ 0 := (μE.clutterPos j).ne'
  rw [one_div_mul_eq_div, one_add_div hc, div_div_div_cancel_right₀ hc]

end CanonicalFractionalForm

section CompactBoxesAndSupCoeffs

/-- Closed coordinate box $[L, U]^{\mathfrak{X}_k \mathfrak{Y}_k \mathfrak{M}_k}$
representing $\Omega_{\mathcal{M}}$ and $\Omega_{\mathcal{T}}$ in Proposition 1
(lines 672--676). -/
abbrev mpdaMessageBox (X Y M : ℕ) (L U : ℝ) : Set (MPDAMessageVec X Y M) :=
  Metric.piIccBox (MPDAIndex X Y M) L U

/-- Logarithmic diameter bound $d(\boldsymbol{\mu}, \tilde{\boldsymbol{\mu}}) \le \log(U / L)$
for any two vectors in `mpdaMessageBox X Y M L U` with $0 < L \le U$ (lines 758--759). -/
theorem mpdaLogDist_le_log_div_of_mem_box {X Y M : ℕ} {L U : ℝ} (hL : 0 < L) (hLU : L ≤ U)
    {μ μ' : MPDAMessageVec X Y M}
    (hμ : μ ∈ mpdaMessageBox X Y M L U) (hμ' : μ' ∈ mpdaMessageBox X Y M L U) :
    mpdaLogDist μ μ' ≤ Real.log (U / L) :=
  Metric.thompsonDist_le_log_div_of_mem_piIccBox hL hLU hμ hμ'

/-- Supremal target-update fractional coefficient $C_{\mathcal{M}}^*$ over the box
$\Omega_{\mathcal{M}} = [L_{\mathcal{M}}, U_{\mathcal{M}}]^t$ (`\eqref{Eq:CM}`), evaluated at the
upper corner $\boldsymbol{\mu}^{\mathcal{M}} \equiv U_{\mathcal{M}}$ by coordinatewise
monotonicity. -/
noncomputable def mpdaSupCoeffM {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) (U : ℝ) : ℝ :=
  ⨆ idx : MPDAIndex X Y M, mpdaTargetFracCoeff μE (fun _ ↦ U) idx

/-- Unfolding formula for `mpdaSupCoeffM`. -/
lemma mpdaSupCoeffM_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) (U : ℝ) :
    mpdaSupCoeffM μE U = ⨆ idx : MPDAIndex X Y M, mpdaTargetFracCoeff μE (fun _ ↦ U) idx :=
  rfl

/-- Supremal measurement-update fractional coefficient $C_{\mathcal{T}}^*$ over the box
$\Omega_{\mathcal{T}} = [L_{\mathcal{T}}, U_{\mathcal{T}}]^t$ (`\eqref{Eq:CT}`), evaluated at the
upper corner $\boldsymbol{\mu}^{\mathcal{T}} \equiv U_{\mathcal{T}}$ by coordinatewise
monotonicity. -/
noncomputable def mpdaSupCoeffT {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) (U : ℝ) : ℝ :=
  ⨆ idx : MPDAIndex X Y M, mpdaMeasFracCoeff μE (fun _ ↦ U) idx

/-- Unfolding formula for `mpdaSupCoeffT`. -/
lemma mpdaSupCoeffT_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) (U : ℝ) :
    mpdaSupCoeffT μE U = ⨆ idx : MPDAIndex X Y M, mpdaMeasFracCoeff μE (fun _ ↦ U) idx :=
  rfl

/-- Nonnegativity of `mpdaSupCoeffM μE U` for $0 \le U$. -/
theorem mpdaSupCoeffM_nonneg {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    {U : ℝ} (hU : 0 ≤ U) : 0 ≤ mpdaSupCoeffM μE U := by
  rw [mpdaSupCoeffM_def]
  cases isEmpty_or_nonempty (MPDAIndex X Y M) with
  | inl h =>
    simp
  | inr h =>
    obtain ⟨idx₀⟩ := h
    exact le_trans (mpdaTargetFracCoeff_nonneg μE (fun _ ↦ hU) idx₀)
      (le_ciSup (Finite.bddAbove_range _) idx₀)

/-- Nonnegativity of `mpdaSupCoeffT μE U` for $0 \le U$. -/
theorem mpdaSupCoeffT_nonneg {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    {U : ℝ} (hU : 0 ≤ U) : 0 ≤ mpdaSupCoeffT μE U := by
  rw [mpdaSupCoeffT_def]
  cases isEmpty_or_nonempty (MPDAIndex X Y M) with
  | inl h =>
    simp
  | inr h =>
    obtain ⟨idx₀⟩ := h
    exact le_trans (mpdaMeasFracCoeff_nonneg μE (fun _ ↦ hU) idx₀)
      (le_ciSup (Finite.bddAbove_range _) idx₀)

/-- Every target-update fractional coefficient on `mpdaMessageBox X Y M L U` is bounded above by
`mpdaSupCoeffM μE U`. -/
theorem mpdaTargetFracCoeff_le_mpdaSupCoeffM {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    {L U : ℝ} {μM : MPDAMessageVec X Y M}
    (hμM : μM ∈ mpdaMessageBox X Y M L U) (idx : MPDAIndex X Y M) :
    mpdaTargetFracCoeff μE μM idx ≤ mpdaSupCoeffM μE U := by
  have hle : mpdaTargetFracCoeff μE μM idx ≤ mpdaTargetFracCoeff μE (fun _ ↦ U) idx :=
    mpdaTargetFracCoeff_mono μE (fun k ↦ ((Metric.mem_piIccBox_iff.mp hμM) k).2) idx
  exact hle.trans (le_ciSup (Finite.bddAbove_range _) idx)

/-- Every measurement-update fractional coefficient on `mpdaMessageBox X Y M L U` is bounded above
by `mpdaSupCoeffT μE U`. -/
theorem mpdaMeasFracCoeff_le_mpdaSupCoeffT {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    {L U : ℝ} {μT : MPDAMessageVec X Y M}
    (hμT : μT ∈ mpdaMessageBox X Y M L U) (idx : MPDAIndex X Y M) :
    mpdaMeasFracCoeff μE μT idx ≤ mpdaSupCoeffT μE U := by
  have hle : mpdaMeasFracCoeff μE μT idx ≤ mpdaMeasFracCoeff μE (fun _ ↦ U) idx :=
    mpdaMeasFracCoeff_mono μE (fun k ↦ ((Metric.mem_piIccBox_iff.mp hμT) k).2) idx
  exact hle.trans (le_ciSup (Finite.bddAbove_range _) idx)

/-- Attainment of the double maximum $C_{\mathcal{M}}^*$ (`\eqref{Eq:CM}`) at the upper corner
$\boldsymbol{\mu}^{\mathcal{M}} \equiv U \in \Omega_{\mathcal{M}}$ when $0 < X, Y, M$ and
$L \le U$ (lines 760--761). -/
theorem exists_mpdaTargetFracCoeff_eq_mpdaSupCoeffM {X Y M : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hM : 0 < M) {L U : ℝ} (hLU : L ≤ U)
    (μE : MPDAEvidenceMessages X Y M) :
    ∃ μM ∈ mpdaMessageBox X Y M L U, ∃ idx : MPDAIndex X Y M,
      mpdaTargetFracCoeff μE μM idx = mpdaSupCoeffM μE U := by
  have _ : Nonempty (MPDAIndex X Y M) := ⟨⟨⟨0, hX⟩, ⟨0, hY⟩, ⟨0, hM⟩⟩⟩
  obtain ⟨idx_max, hmax⟩ :=
    Finite.exists_max (fun idx : MPDAIndex X Y M ↦ mpdaTargetFracCoeff μE (fun _ ↦ U) idx)
  refine ⟨fun _ ↦ U, Metric.mem_piIccBox_iff.mpr fun _ ↦ ⟨hLU, le_rfl⟩, idx_max, ?_⟩
  rw [mpdaSupCoeffM_def]
  exact le_antisymm (le_ciSup (Finite.bddAbove_range _) idx_max) (ciSup_le hmax)

/-- Attainment of the double maximum $C_{\mathcal{T}}^*$ (`\eqref{Eq:CT}`) at the upper corner
$\boldsymbol{\mu}^{\mathcal{T}} \equiv U \in \Omega_{\mathcal{T}}$ when $0 < X, Y, M$ and
$L \le U$ (lines 760--761). -/
theorem exists_mpdaMeasFracCoeff_eq_mpdaSupCoeffT {X Y M : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hM : 0 < M) {L U : ℝ} (hLU : L ≤ U)
    (μE : MPDAEvidenceMessages X Y M) :
    ∃ μT ∈ mpdaMessageBox X Y M L U, ∃ idx : MPDAIndex X Y M,
      mpdaMeasFracCoeff μE μT idx = mpdaSupCoeffT μE U := by
  have _ : Nonempty (MPDAIndex X Y M) := ⟨⟨⟨0, hX⟩, ⟨0, hY⟩, ⟨0, hM⟩⟩⟩
  obtain ⟨idx_max, hmax⟩ :=
    Finite.exists_max (fun idx : MPDAIndex X Y M ↦ mpdaMeasFracCoeff μE (fun _ ↦ U) idx)
  refine ⟨fun _ ↦ U, Metric.mem_piIccBox_iff.mpr fun _ ↦ ⟨hLU, le_rfl⟩, idx_max, ?_⟩
  rw [mpdaSupCoeffT_def]
  exact le_antisymm (le_ciSup (Finite.bddAbove_range _) idx_max) (ciSup_le hmax)

end CompactBoxesAndSupCoeffs

section Proposition1Contraction

private lemma targetLinearRatio_eq_mpdaTargetFracCoeff {X Y M : ℕ}
    (μE : MPDAEvidenceMessages X Y M) (μM : MPDAMessageVec X Y M) (idx : MPDAIndex X Y M) :
    (∑ k : MPDAIndex X Y M,
      (if k.1 = idx.1 ∧ k.2.2 = idx.2.2 ∧ k.2.1 ≠ idx.2.1 then
        μE.target idx.1 k.2.1 idx.2.2
      else 0) * μM k) / μE.missed idx.1 idx.2.2 =
      mpdaTargetFracCoeff μE μM idx := by
  rcases idx with ⟨i, j, τ⟩
  have heq := congrFun (congrFun (mpdaTargetUpdate_eq_reciprocalLinearMap μE) μM) (i, j, τ)
  rw [mpdaTargetUpdate_apply, Metric.reciprocalLinearMap_apply] at heq
  have hden_eq :
      μE.missed i τ + ∑ j₁ ∈ Finset.univ.erase j, μE.target i j₁ τ * μM (i, j₁, τ) =
        μE.missed i τ +
          ∑ k : MPDAIndex X Y M,
            (if k.1 = i ∧ k.2.2 = τ ∧ k.2.1 ≠ j then μE.target i k.2.1 τ else 0) * μM k :=
    inv_inj.mp (by simpa only [one_div] using heq)
  have hsum_eq :
      (∑ k : MPDAIndex X Y M,
        (if k.1 = i ∧ k.2.2 = τ ∧ k.2.1 ≠ j then μE.target i k.2.1 τ else 0) * μM k) =
        ∑ j₁ ∈ Finset.univ.erase j, μE.target i j₁ τ * μM (i, j₁, τ) := by
    linarith
  rw [hsum_eq, mpdaTargetFracCoeff_apply, one_div, inv_mul_eq_div]

private lemma measLinearRatio_eq_mpdaMeasFracCoeff {X Y M : ℕ}
    (μE : MPDAEvidenceMessages X Y M) (μT : MPDAMessageVec X Y M) (idx : MPDAIndex X Y M) :
    (∑ k : MPDAIndex X Y M,
      (if k.2.1 = idx.2.1 ∧ (k.1, k.2.2) ≠ (idx.1, idx.2.2) then
        μE.target k.1 idx.2.1 k.2.2
      else 0) * μT k) / μE.clutter idx.2.1 =
      mpdaMeasFracCoeff μE μT idx := by
  rcases idx with ⟨i, j, τ⟩
  have heq := congrFun (congrFun (mpdaMeasUpdate_eq_reciprocalLinearMap μE) μT) (i, j, τ)
  rw [mpdaMeasUpdate_apply, Metric.reciprocalLinearMap_apply] at heq
  have hden_eq :
      μE.clutter j + ∑ p ∈ Finset.univ.erase (i, τ), μE.target p.1 j p.2 * μT (p.1, j, p.2) =
        μE.clutter j +
          ∑ k : MPDAIndex X Y M,
            (if k.2.1 = j ∧ (k.1, k.2.2) ≠ (i, τ) then μE.target k.1 j k.2.2 else 0) * μT k :=
    inv_inj.mp (by simpa only [one_div] using heq)
  have hsum_eq :
      (∑ k : MPDAIndex X Y M,
        (if k.2.1 = j ∧ (k.1, k.2.2) ≠ (i, τ) then μE.target k.1 j k.2.2 else 0) * μT k) =
        ∑ p ∈ Finset.univ.erase (i, τ), μE.target p.1 j p.2 * μT (p.1, j, p.2) := by
    linarith
  rw [hsum_eq, mpdaMeasFracCoeff_apply, one_div, inv_mul_eq_div]

/-- **Proposition 1, Part 1** (`\label{prop:contraction}`, `\eqref{Eq:g_contraction}`):
on any compact coordinate box $\Omega_{\mathcal{M}} = [L_{\mathcal{M}}, U_{\mathcal{M}}]^t
\subset (0, +\infty)^t$ with $0 < L_{\mathcal{M}} < U_{\mathcal{M}}$, the target-to-measurement
message update $\boldsymbol{g}$ is a contraction in the logarithmic metric with factor
$\alpha(U_{\mathcal{M}} / L_{\mathcal{M}}, C_{\mathcal{M}}^*) \in [0, 1)$. -/
theorem mpdaTargetUpdate_contraction {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    {L_M U_M : ℝ} (hL_M : 0 < L_M) (hLU_M : L_M < U_M) :
    mpdaContractionFactor (U_M / L_M) (mpdaSupCoeffM μE U_M) ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ μM ∈ mpdaMessageBox X Y M L_M U_M, ∀ μM' ∈ mpdaMessageBox X Y M L_M U_M,
        mpdaLogDist (mpdaTargetUpdate μE μM) (mpdaTargetUpdate μE μM') ≤
          mpdaContractionFactor (U_M / L_M) (mpdaSupCoeffM μE U_M) * mpdaLogDist μM μM' := by
  have hU_M : 0 < U_M := hL_M.trans hLU_M
  have hUL : 1 < U_M / L_M := (one_lt_div hL_M).mpr hLU_M
  have hCM : 0 ≤ mpdaSupCoeffM μE U_M := mpdaSupCoeffM_nonneg μE hU_M.le
  refine ⟨⟨mpdaContractionFactor_nonneg hUL.le hCM, mpdaContractionFactor_lt_one hUL hCM⟩, ?_⟩
  intro μM hμM μM' hμM'
  rw [mpdaTargetUpdate_eq_reciprocalLinearMap, mpdaContractionFactor]
  refine Metric.thompsonDist_reciprocalLinearMap_le hL_M hLU_M
    (fun idx : MPDAIndex X Y M ↦ μE.missedPos idx.1 idx.2.2)
    (fun idx idx₁ ↦ ?_) hCM (fun idx x hx ↦ ?_) hμM hμM'
  · split_ifs
    · exact (μE.targetPos _ _ _).le
    · exact le_rfl
  · rw [targetLinearRatio_eq_mpdaTargetFracCoeff μE x idx]
    exact mpdaTargetFracCoeff_le_mpdaSupCoeffM μE hx idx

/-- **Proposition 1, Part 2** (`\label{prop:contraction}`, `\eqref{Eq:h_contraction}`):
on any compact coordinate box $\Omega_{\mathcal{T}} = [L_{\mathcal{T}}, U_{\mathcal{T}}]^t
\subset (0, +\infty)^t$ with $0 < L_{\mathcal{T}} < U_{\mathcal{T}}$, the measurement-to-target
message update $\boldsymbol{h}$ is a contraction in the logarithmic metric with factor
$\alpha(U_{\mathcal{T}} / L_{\mathcal{T}}, C_{\mathcal{T}}^*) \in [0, 1)$. -/
theorem mpdaMeasUpdate_contraction {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    {L_T U_T : ℝ} (hL_T : 0 < L_T) (hLU_T : L_T < U_T) :
    mpdaContractionFactor (U_T / L_T) (mpdaSupCoeffT μE U_T) ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ μT ∈ mpdaMessageBox X Y M L_T U_T, ∀ μT' ∈ mpdaMessageBox X Y M L_T U_T,
        mpdaLogDist (mpdaMeasUpdate μE μT) (mpdaMeasUpdate μE μT') ≤
          mpdaContractionFactor (U_T / L_T) (mpdaSupCoeffT μE U_T) * mpdaLogDist μT μT' := by
  have hU_T : 0 < U_T := hL_T.trans hLU_T
  have hUL : 1 < U_T / L_T := (one_lt_div hL_T).mpr hLU_T
  have hCT : 0 ≤ mpdaSupCoeffT μE U_T := mpdaSupCoeffT_nonneg μE hU_T.le
  refine ⟨⟨mpdaContractionFactor_nonneg hUL.le hCT, mpdaContractionFactor_lt_one hUL hCT⟩, ?_⟩
  intro μT hμT μT' hμT'
  rw [mpdaMeasUpdate_eq_reciprocalLinearMap, mpdaContractionFactor]
  refine Metric.thompsonDist_reciprocalLinearMap_le hL_T hLU_T
    (fun idx : MPDAIndex X Y M ↦ μE.clutterPos idx.2.1)
    (fun idx idx₁ ↦ ?_) hCT (fun idx x hx ↦ ?_) hμT hμT'
  · split_ifs
    · exact (μE.targetPos _ _ _).le
    · exact le_rfl
  · rw [measLinearRatio_eq_mpdaMeasFracCoeff μE x idx]
    exact mpdaMeasFracCoeff_le_mpdaSupCoeffT μE hx idx

/-- **Proposition 1**: combined contraction properties of the MPDA
message update operators $\boldsymbol{g}$ and $\boldsymbol{h}$ on compact boxes
$\Omega_{\mathcal{M}} = [L_{\mathcal{M}}, U_{\mathcal{M}}]^t$ and
$\Omega_{\mathcal{T}} = [L_{\mathcal{T}}, U_{\mathcal{T}}]^t$ with sub-unit contraction factors
$\alpha(\bar{L}_{\mathcal{M}}, C_{\mathcal{M}}^*),
\alpha(\bar{L}_{\mathcal{T}}, C_{\mathcal{T}}^*) \in [0, 1)$. -/
theorem mpda_message_contraction {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    {L_M U_M L_T U_T : ℝ}
    (hL_M : 0 < L_M) (hLU_M : L_M < U_M) (hL_T : 0 < L_T) (hLU_T : L_T < U_T) :
    mpdaContractionFactor (U_M / L_M) (mpdaSupCoeffM μE U_M) ∈ Set.Ico (0 : ℝ) 1 ∧
      mpdaContractionFactor (U_T / L_T) (mpdaSupCoeffT μE U_T) ∈ Set.Ico (0 : ℝ) 1 ∧
      (∀ μM ∈ mpdaMessageBox X Y M L_M U_M, ∀ μM' ∈ mpdaMessageBox X Y M L_M U_M,
        mpdaLogDist (mpdaTargetUpdate μE μM) (mpdaTargetUpdate μE μM') ≤
          mpdaContractionFactor (U_M / L_M) (mpdaSupCoeffM μE U_M) * mpdaLogDist μM μM') ∧
      (∀ μT ∈ mpdaMessageBox X Y M L_T U_T, ∀ μT' ∈ mpdaMessageBox X Y M L_T U_T,
        mpdaLogDist (mpdaMeasUpdate μE μT) (mpdaMeasUpdate μE μT') ≤
          mpdaContractionFactor (U_T / L_T) (mpdaSupCoeffT μE U_T) * mpdaLogDist μT μT') := by
  obtain ⟨hαM, hg⟩ := mpdaTargetUpdate_contraction μE hL_M hLU_M
  obtain ⟨hαT, hh⟩ := mpdaMeasUpdate_contraction μE hL_T hLU_T
  exact ⟨hαM, hαT, hg, hh⟩

end Proposition1Contraction

end Papers.arxiv_2607_08521

end
