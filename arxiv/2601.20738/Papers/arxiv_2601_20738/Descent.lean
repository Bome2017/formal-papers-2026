module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawit Kiros Redie, Reza Arablouei, Stefan
   Werner, "SA-PEF: Step-Ahead Partial Error Feedback for Efficient Federated Learning",
   arXiv:2601.20738 (v1), https://arxiv.org/abs/2601.20738. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20738.MomentsAndResiduals

/-!
# One-Round Virtual-Iterate Descent, Telescoping Inequality, and Descent Conditions

Formalization of the full-participation one-round virtual-iterate descent decomposition
($T_1 + T_2 + T_3$), the combined one-round and $R$-round telescoped expected descent inequalities,
and the sufficient stepsize conditions guaranteeing negative gradient-norm coefficient $A_r \le
-\frac{1}{16}\eta\eta_r T$ for Step-Ahead Partial Error Feedback (SA-PEF) from `arXiv:2601.20738v1`.

## Main declarations

* `Papers.arxiv_2601_20738.descentGradCoeff`, `Papers.arxiv_2601_20738.descentResidCoeff`,
  `Papers.arxiv_2601_20738.descentVarCoeff`, `Papers.arxiv_2601_20738.descentHetCoeff`,
  `Papers.arxiv_2601_20738.descentResidCoeff_nonneg`,
  `Papers.arxiv_2601_20738.descentVarCoeff_nonneg`,
  `Papers.arxiv_2601_20738.descentHetCoeff_nonneg`: per-round descent coefficients $A_r$, $E_r$,
  $V_r$, and $H_r$ and their nonnegativity.
* `Papers.arxiv_2601_20738.first_inner_product_term_le`,
  `Papers.arxiv_2601_20738.grad_mismatch_term_le`,
  `Papers.arxiv_2601_20738.one_round_virtualIterate_descent_le`,
  `Papers.arxiv_2601_20738.one_round_virtualIterate_descent_const_le`,
  `Papers.arxiv_2601_20738.telescoped_sapef_descent_le`: bounds on the inner-product term $T_1$,
  gradient-mismatch term $T_3$, one-round expected virtual-iterate progress, and $R$-round
  telescoped objective progress.
* `Papers.arxiv_2601_20738.descentGradCoeff_le_of_mul`,
  `Papers.arxiv_2601_20738.descentGradCoeff_le`: sufficient inner/outer stepsize conditions
  ensuring $A_r \le -\frac{1}{16}\eta\eta_r T$.

## Source correspondence

From `iclr2026_conference.tex` (`arXiv:2601.20738v1`):
* `\label{eq:descent_raw}`, `\label{eq:T3}` (Appendix A.1, lines 651–877):
  `first_inner_product_term_le`, `grad_mismatch_term_le`, `one_round_virtualIterate_descent_le`,
  `one_round_virtualIterate_descent_const_le`.
* `\label{eq:telescoped-raw}` (Appendix A.1, lines 880–911): `descentGradCoeff`,
  `descentResidCoeff`, `descentVarCoeff`, `descentHetCoeff`, `telescoped_sapef_descent_le`.
* `\label{lem:descent_conditions}`, `\label{eq:cond2}` (Appendix A.1.1, lines
  915–962): `descentGradCoeff_le_of_mul`, `descentGradCoeff_le`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for paper-wide errata notes).
-/

public section
noncomputable section
open Filter Finset MeasureTheory Metric Set Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2601_20738

/-! ### Section 1: Per-Round Descent Coefficients -/

section DescentCoefficients

/-- Per-round squared-gradient coefficient
$A_r := \eta\eta_r\left(-\frac{T}{4} + 18\eta_r^2 L^2 \beta^2 T^3\right) +
L\eta^2\left(8\eta_r^2 T^2 + 288 L^2 \eta_r^4 T^4 \beta^2\right)$
in the one-round virtual-iterate descent inequality. -/
noncomputable def descentGradCoeff (L β η η_r : ℝ) (T : ℕ) : ℝ :=
  η * η_r * (-(T : ℝ) / 4 + 18 * η_r ^ 2 * L ^ 2 * β ^ 2 * (T : ℝ) ^ 3) +
    L * η ^ 2 * (8 * η_r ^ 2 * (T : ℝ) ^ 2 + 288 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 4 * β ^ 2)

/-- Defining equation for `descentGradCoeff`. -/
theorem descentGradCoeff_def (L β η η_r : ℝ) (T : ℕ) :
    descentGradCoeff L β η η_r T =
      η * η_r * (-(T : ℝ) / 4 + 18 * η_r ^ 2 * L ^ 2 * β ^ 2 * (T : ℝ) ^ 3) +
        L * η ^ 2 *
          (8 * η_r ^ 2 * (T : ℝ) ^ 2 + 288 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 4 * β ^ 2) := by rfl
@[simp, grind =] theorem descentGradCoeff_eta_zero (L β η_r : ℝ) (T : ℕ) :
    descentGradCoeff L β 0 η_r T = 0 := by simp [descentGradCoeff]
@[simp, grind =] theorem descentGradCoeff_steps_zero (L β η η_r : ℝ) :
    descentGradCoeff L β η η_r 0 = 0 := by simp [descentGradCoeff]

/-- Per-round average-residual energy coefficient
$E_r := \eta\alpha_r^2\left(\frac{1}{\eta_r T} + \frac{3}{2}\eta_r L^2 T\right) +
L\eta^2\left(2\alpha_r^2 + 24\alpha_r^2 \eta_r^2 L^2 T^2\right) + \frac{L\eta^2}{2}$
in the one-round virtual-iterate descent inequality. -/
noncomputable def descentResidCoeff (L η α_r η_r : ℝ) (T : ℕ) : ℝ :=
  η * α_r ^ 2 * (1 / (η_r * (T : ℝ)) + (3 / 2) * η_r * L ^ 2 * (T : ℝ)) +
    L * η ^ 2 * (2 * α_r ^ 2 + 24 * α_r ^ 2 * η_r ^ 2 * L ^ 2 * (T : ℝ) ^ 2) + L * η ^ 2 / 2
/-- Defining equation for `descentResidCoeff`. -/
theorem descentResidCoeff_def (L η α_r η_r : ℝ) (T : ℕ) :
    descentResidCoeff L η α_r η_r T =
      η * α_r ^ 2 * (1 / (η_r * (T : ℝ)) + (3 / 2) * η_r * L ^ 2 * (T : ℝ)) +
        L * η ^ 2 * (2 * α_r ^ 2 + 24 * α_r ^ 2 * η_r ^ 2 * L ^ 2 * (T : ℝ) ^ 2) +
        L * η ^ 2 / 2 := by rfl
@[simp, grind =] theorem descentResidCoeff_eta_zero (L α_r η_r : ℝ) (T : ℕ) :
    descentResidCoeff L 0 α_r η_r T = 0 := by simp [descentResidCoeff]
/-- Nonnegativity of the residual energy coefficient $E_r$ for $L \ge 0$, $\eta \ge 0$,
$\eta_r > 0$, and $T \ge 1$. -/
theorem descentResidCoeff_nonneg {L η : ℝ} (α_r : ℝ) {η_r : ℝ} {T : ℕ}
    (hL : 0 ≤ L) (hη : 0 ≤ η) (hη_r : 0 < η_r) (hT : 1 ≤ T) :
    0 ≤ descentResidCoeff L η α_r η_r T := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hden : 0 ≤ 1 / (η_r * (T : ℝ)) := div_nonneg zero_le_one (mul_pos hη_r hTpos).le
  rw [descentResidCoeff_def]; positivity

/-- Per-round stochastic-variance coefficient
$V_r := 6\eta\eta_r^3 L^2 T^2 + \frac{4 L \eta^2 \eta_r^2 T}{K} + 96 L^3 \eta^2 \eta_r^4 T^3$
in the one-round virtual-iterate descent inequality. -/
noncomputable def descentVarCoeff (K : ℕ) (L η η_r : ℝ) (T : ℕ) : ℝ :=
  6 * η * η_r ^ 3 * L ^ 2 * (T : ℝ) ^ 2 + 4 * L * η ^ 2 * η_r ^ 2 * (T : ℝ) / (K : ℝ) +
    96 * L ^ 3 * η ^ 2 * η_r ^ 4 * (T : ℝ) ^ 3
/-- Defining equation for `descentVarCoeff`. -/
theorem descentVarCoeff_def (K : ℕ) (L η η_r : ℝ) (T : ℕ) :
    descentVarCoeff K L η η_r T =
      6 * η * η_r ^ 3 * L ^ 2 * (T : ℝ) ^ 2 + 4 * L * η ^ 2 * η_r ^ 2 * (T : ℝ) / (K : ℝ) +
        96 * L ^ 3 * η ^ 2 * η_r ^ 4 * (T : ℝ) ^ 3 := by rfl
@[simp, grind =] theorem descentVarCoeff_eta_zero (K : ℕ) (L η_r : ℝ) (T : ℕ) :
    descentVarCoeff K L 0 η_r T = 0 := by simp [descentVarCoeff]
@[simp, grind =] theorem descentVarCoeff_steps_zero (K : ℕ) (L η η_r : ℝ) :
    descentVarCoeff K L η η_r 0 = 0 := by simp [descentVarCoeff]
/-- Nonnegativity of the stochastic-variance coefficient $V_r$ for $K > 0$, $L \ge 0$, $\eta \ge 0$,
and $\eta_r \ge 0$. -/
theorem descentVarCoeff_nonneg {K : ℕ} (hK : 0 < K) {L η η_r : ℝ} (T : ℕ)
    (hL : 0 ≤ L) (hη : 0 ≤ η) (hη_r : 0 ≤ η_r) : 0 ≤ descentVarCoeff K L η η_r T := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [descentVarCoeff_def]; positivity

/-- Per-round gradient-heterogeneity coefficient
$H_r := 84\eta\eta_r^3 L^2 T^3 + 1344 L^3 \eta^2 \eta_r^4 T^4$
in the one-round virtual-iterate descent inequality. -/
noncomputable def descentHetCoeff (L η η_r : ℝ) (T : ℕ) : ℝ :=
  84 * η * η_r ^ 3 * L ^ 2 * (T : ℝ) ^ 3 + 1344 * L ^ 3 * η ^ 2 * η_r ^ 4 * (T : ℝ) ^ 4
/-- Defining equation for `descentHetCoeff`. -/
theorem descentHetCoeff_def (L η η_r : ℝ) (T : ℕ) :
    descentHetCoeff L η η_r T =
      84 * η * η_r ^ 3 * L ^ 2 * (T : ℝ) ^ 3 +
        1344 * L ^ 3 * η ^ 2 * η_r ^ 4 * (T : ℝ) ^ 4 := by rfl
@[simp, grind =] theorem descentHetCoeff_eta_zero (L η_r : ℝ) (T : ℕ) :
    descentHetCoeff L 0 η_r T = 0 := by simp [descentHetCoeff]
@[simp, grind =] theorem descentHetCoeff_steps_zero (L η η_r : ℝ) :
    descentHetCoeff L η η_r 0 = 0 := by simp [descentHetCoeff]
/-- Nonnegativity of the gradient-heterogeneity coefficient $H_r$ for $L \ge 0$, $\eta \ge 0$, and
$\eta_r \ge 0$. -/
theorem descentHetCoeff_nonneg {L η η_r : ℝ} (T : ℕ)
    (hL : 0 ≤ L) (hη : 0 ≤ η) (hη_r : 0 ≤ η_r) : 0 ≤ descentHetCoeff L η η_r T := by
  rw [descentHetCoeff_def]; positivity

end DescentCoefficients

/-! ### Section 2: One-Round Descent Decomposition and Telescoping Bound -/

section OneRoundAndTelescoping

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}

private lemma integrable_inner_of_memLp_two [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫) μ := by
  have hpol : (fun ω ↦ ⟪u ω, v ω⟫) =
      fun ω ↦ (1 / 2 : ℝ) * ((‖u ω + v ω‖ ^ 2 - ‖u ω‖ ^ 2) - ‖v ω‖ ^ 2) := by
    ext ω; rw [norm_add_sq_real]; ring
  rw [hpol]
  exact ((((hu.add hv).integrable_norm_pow (by norm_num)).sub
    (hu.integrable_norm_pow (by norm_num))).sub
    (hv.integrable_norm_pow (by norm_num))).const_mul (1 / 2)

private lemma integrable_finset_sum_real [MeasurableSpace Ω] {ι : Type*} {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    ext ω; exact Finset.sum_insert ha

private lemma integral_finset_sum_real [MeasurableSpace Ω] {ι : Type*} {μ : Measure Ω}
    (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ ω, (∑ i ∈ s, g i ω) ∂μ = ∑ i ∈ s, ∫ ω, g i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 : ∀ i ∈ s, Integrable (g i) μ := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 (integrable_finset_sum_real s h2), ih h2]

private lemma avgLocalUpdate_eq_smul_add_noise (gradF : Fin K → E → E) (ξ : Fin K → ℕ → Ω → E)
    (w : Ω → E) (e : Fin K → Ω → E) (α_r η_r : ℝ) (T : ℕ) (ω : Ω) :
    avgLocalUpdate gradF ξ w e α_r η_r T ω =
      η_r • (∑ t ∈ Finset.range T, (K : ℝ)⁻¹ • ∑ k : Fin K,
          gradF k (localIter gradF ξ w e α_r η_r k t ω)) +
        η_r • (∑ t ∈ Finset.range T, (K : ℝ)⁻¹ • ∑ k : Fin K, ξ k t ω) := by
  rw [avgLocalUpdate_def]
  simp_rw [localAccUpdate_eq_sum, Finset.sum_add_distrib, smul_add]
  rw [Finset.sum_add_distrib, smul_add]
  congr 1
  · simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range T)]
    exact Finset.sum_congr rfl fun t _ ↦
      Finset.sum_congr rfl fun k _ ↦ smul_comm (K : ℝ)⁻¹ η_r _
  · simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range T)]
    exact Finset.sum_congr rfl fun t _ ↦
      Finset.sum_congr rfl fun k _ ↦ smul_comm (K : ℝ)⁻¹ η_r _

private lemma step_ahead_inner_le {q : ℝ} (hq : 0 < q) (α_r : ℝ) (g : E) (e_ω : Fin K → E) :
    α_r * ⟪g, (K : ℝ)⁻¹ • ∑ k : Fin K, e_ω k⟫ ≤
      (q / 4) * ‖g‖ ^ 2 + (α_r ^ 2 / q) * ((K : ℝ)⁻¹ * ∑ k : Fin K, ‖e_ω k‖ ^ 2) := by
  set ebar : E := (K : ℝ)⁻¹ • ∑ k : Fin K, e_ω k
  have hcs : α_r * ⟪g, ebar⟫ ≤ |α_r| * (‖g‖ * ‖ebar‖) := by
    calc
      α_r * ⟪g, ebar⟫ ≤ |α_r * ⟪g, ebar⟫| := le_abs_self _
      _ = |α_r| * |⟪g, ebar⟫| := abs_mul α_r ⟪g, ebar⟫
      _ ≤ |α_r| * (‖g‖ * ‖ebar‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm g ebar) (abs_nonneg α_r)
  have hyoung : |α_r| * (‖g‖ * ‖ebar‖) ≤
      (q / 4) * ‖g‖ ^ 2 + (α_r ^ 2 / q) * ‖ebar‖ ^ 2 := by
    have hdiff : (q / 4) * ‖g‖ ^ 2 + (α_r ^ 2 / q) * ‖ebar‖ ^ 2 -
        |α_r| * (‖g‖ * ‖ebar‖) =
        (1 / (4 * q)) * (q * ‖g‖ - 2 * |α_r| * ‖ebar‖) ^ 2 := by
      have hsq : |α_r| ^ 2 = α_r ^ 2 := sq_abs α_r
      field_simp [hq.ne']
      nlinarith [hsq]
    have hnonneg : 0 ≤ (1 / (4 * q)) * (q * ‖g‖ - 2 * |α_r| * ‖ebar‖) ^ 2 := by positivity
    linarith
  have hjensen : ‖ebar‖ ^ 2 ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, ‖e_ω k‖ ^ 2 := by
    simpa only [avgVec_def, ebar] using norm_avgVec_sq_le e_ω
  have hcoeff : 0 ≤ α_r ^ 2 / q := div_nonneg (sq_nonneg α_r) hq.le
  nlinarith

private lemma neg_inner_avg_local_grad_le {L : ℝ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (w_ω : E) (wt : Fin K → E) :
    -⟪globalGrad gradF w_ω, (K : ℝ)⁻¹ • ∑ k : Fin K, gradF k (wt k)⟫ ≤
      -(1 / 2) * ‖globalGrad gradF w_ω‖ ^ 2 +
        (L ^ 2 / 2) * ((K : ℝ)⁻¹ * ∑ k : Fin K, ‖wt k - w_ω‖ ^ 2) := by
  set G : E := globalGrad gradF w_ω
  set Δ : E := (K : ℝ)⁻¹ • ∑ k : Fin K, (gradF k (wt k) - gradF k w_ω)
  have hdecomp : ((K : ℝ)⁻¹ • ∑ k : Fin K, gradF k (wt k)) = G + Δ := by
    dsimp only [G, Δ]
    rw [globalGrad_apply, ← smul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ (add_sub_cancel (gradF k w_ω) (gradF k (wt k))).symm
  have hinner : -⟪G, (K : ℝ)⁻¹ • ∑ k : Fin K, gradF k (wt k)⟫ = -‖G‖ ^ 2 - ⟪G, Δ⟫ := by
    rw [hdecomp, inner_add_right, real_inner_self_eq_norm_sq]
    ring
  have hcs : -⟪G, Δ⟫ ≤ ‖G‖ * ‖Δ‖ := by
    calc
      -⟪G, Δ⟫ = ⟪-G, Δ⟫ := (inner_neg_left G Δ).symm
      _ ≤ ‖-G‖ * ‖Δ‖ := real_inner_le_norm (-G) Δ
      _ = ‖G‖ * ‖Δ‖ := by rw [norm_neg]
  have hyoung : ‖G‖ * ‖Δ‖ ≤ (1 / 2) * ‖G‖ ^ 2 + (1 / 2) * ‖Δ‖ ^ 2 := by
    nlinarith [sq_nonneg (‖G‖ - ‖Δ‖)]
  have hΔ_sq : ‖Δ‖ ^ 2 ≤ L ^ 2 * ((K : ℝ)⁻¹ * ∑ k : Fin K, ‖wt k - w_ω‖ ^ 2) := by
    have havg := norm_avgVec_sq_le (fun k : Fin K ↦ gradF k (wt k) - gradF k w_ω)
    rw [avgVec_def] at havg
    refine havg.trans ?_
    calc
      (K : ℝ)⁻¹ * ∑ k : Fin K, ‖gradF k (wt k) - gradF k w_ω‖ ^ 2
        ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, (L ^ 2 * ‖wt k - w_ω‖ ^ 2) := by
          gcongr with k
          have hlip := (hf k).lipschitz (wt k) w_ω
          have hL0 : 0 ≤ L * ‖wt k - w_ω‖ := mul_nonneg (hf k).nonneg (norm_nonneg _)
          nlinarith [norm_nonneg (gradF k (wt k) - gradF k w_ω)]
      _ = L ^ 2 * ((K : ℝ)⁻¹ * ∑ k : Fin K, ‖wt k - w_ω‖ ^ 2) := by
          rw [← Finset.mul_sum, ← mul_assoc, mul_comm (K : ℝ)⁻¹, mul_assoc]
  linarith

/-- **Bound on the first inner-product descent term $T_1$**: for $K > 0$, $T \ge 1$, $\eta \ge 0$,
$0 < \eta_r$, and $\eta_r L T \le 1/8$, the inner product of $\nabla f(w)$ with the shifted
client-averaged update $\alpha_r \bar{e}_r - \bar{g}_r$ satisfies
$\eta \int \langle \nabla f(w), \alpha_r \bar{e}_r - \bar{g}_r \rangle \, d\mu \le
\eta\eta_r\left(-\frac{T}{4} + 18\eta_r^2 L^2 \beta^2 T^3\right)\int \|\nabla f(w)\|^2 \, d\mu +
\eta\alpha_r^2\left(\frac{1}{\eta_r T} + \frac{3}{2}\eta_r L^2 T\right)\int \bar{E}_r \, d\mu +
6\eta\eta_r^3 L^2 T^2 \sigma^2 + 84\eta\eta_r^3 L^2 T^3 \nu^2$. -/
theorem first_inner_product_term_le [CompleteSpace E] [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ β ν : ℝ} {T : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hK : 0 < K) (hT : 1 ≤ T) {η : ℝ} (hη : 0 ≤ η)
    {η_r : ℝ} (hη_r : 0 < η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    (hHet : IsGradientDissimilar gradF β ν)
    {w : Ω → E} {e : Fin K → Ω → E}
    (hw_meas : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_meas : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ) (α_r : ℝ) :
    η * (∫ ω, ⟪globalGrad gradF (w ω),
        α_r • avgResidual e ω - avgLocalUpdate gradF ξ w e α_r η_r T ω⟫ ∂μ) ≤
      η * η_r * (-(T : ℝ) / 4 + 18 * η_r ^ 2 * L ^ 2 * β ^ 2 * (T : ℝ) ^ 3) *
        (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) +
      η * α_r ^ 2 * (1 / (η_r * (T : ℝ)) + (3 / 2) * η_r * L ^ 2 * (T : ℝ)) *
        (∫ ω, avgResidualEnergy e ω ∂μ) +
      6 * η * η_r ^ 3 * L ^ 2 * (T : ℝ) ^ 2 * σ ^ 2 +
      84 * η * η_r ^ 3 * L ^ 2 * (T : ℝ) ^ 3 * ν ^ 2 := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hq : 0 < η_r * (T : ℝ) := mul_pos hη_r hTpos
  let G : Ω → E := fun ω ↦ globalGrad gradF (w ω)
  let gDet : Ω → E := fun ω ↦ ∑ t ∈ Finset.range T, (K : ℝ)⁻¹ • ∑ k : Fin K,
    gradF k (localIter gradF ξ w e α_r η_r k t ω)
  let ξAvgSum : Ω → E := fun ω ↦ ∑ t ∈ Finset.range T, (K : ℝ)⁻¹ • ∑ k : Fin K, ξ k t ω
  have hG_meas0 : StronglyMeasurable[ℱ 0] G := stronglyMeasurable_globalGrad hf hw_meas
  have hG_L2 : MemLp G 2 μ := memLp_globalGrad (ℱ.le 0) hf hw_meas hw_L2
  have hebar_L2 : MemLp (fun ω ↦ α_r • avgResidual e ω) 2 μ :=
    (memLp_avgResidual he_L2).const_smul α_r
  have hg_L2 : MemLp (avgLocalUpdate gradF ξ w e α_r η_r T) 2 μ :=
    memLp_avgLocalUpdate hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r T
  have hgDet_L2 : MemLp gDet 2 μ := by
    simpa [gDet] using memLp_finsetSum (Finset.range T) fun t _ ↦
      (by
        have hsum : MemLp (fun ω ↦ ∑ k : Fin K,
            gradF k (localIter gradF ξ w e α_r η_r k t ω)) 2 μ := by
          simpa using memLp_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦
            memLp_gradF_localIter hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r k t
        exact hsum.const_smul (K : ℝ)⁻¹)
  have hξAvgSum_L2 : MemLp ξAvgSum 2 μ := by
    simpa [ξAvgSum] using memLp_finsetSum (Finset.range T) fun t _ ↦ hξ.memLp_avg t
  have hnoise_zero : ∫ ω, ⟪G ω, η_r • ξAvgSum ω⟫ ∂μ = 0 := by
    have hpt : (fun ω ↦ ⟪G ω, η_r • ξAvgSum ω⟫) =
        fun ω ↦ η_r * ∑ t ∈ Finset.range T, ⟪G ω, (K : ℝ)⁻¹ • ∑ k : Fin K, ξ k t ω⟫ := by
      ext ω
      rw [real_inner_smul_right]
      congr 1
      exact inner_sum (Finset.range T) (fun t ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, ξ k t ω) (G ω)
    rw [hpt, integral_const_mul, integral_finset_sum_real (Finset.range T) fun t _ ↦
      integrable_inner_of_memLp_two hG_L2 (hξ.memLp_avg t)]
    have hterm_zero : ∀ t ∈ Finset.range T,
        ∫ ω, ⟪G ω, (K : ℝ)⁻¹ • ∑ k : Fin K, ξ k t ω⟫ ∂μ = 0 := fun t _ ↦
      hξ.isMartingaleDifference_avg.integral_inner_left_eq_zero
        (hG_meas0.mono (ℱ.mono (Nat.zero_le t))) hG_L2 (hξ.memLp_avg t)
    rw [Finset.sum_eq_zero hterm_zero, mul_zero]
  have hint_decomp :
      ∫ ω, ⟪G ω, α_r • avgResidual e ω - avgLocalUpdate gradF ξ w e α_r η_r T ω⟫ ∂μ =
        ∫ ω, (⟪G ω, α_r • avgResidual e ω⟫ - η_r * ⟪G ω, gDet ω⟫) ∂μ := by
    have hpt : (fun ω ↦ ⟪G ω, α_r • avgResidual e ω -
        avgLocalUpdate gradF ξ w e α_r η_r T ω⟫) =
        fun ω ↦ (⟪G ω, α_r • avgResidual e ω⟫ - η_r * ⟪G ω, gDet ω⟫) -
          ⟪G ω, η_r • ξAvgSum ω⟫ := by
      ext ω
      rw [avgLocalUpdate_eq_smul_add_noise, inner_sub_right, inner_add_right,
        real_inner_smul_right (r := η_r) (x := G ω) (y := gDet ω)]
      dsimp only [gDet, ξAvgSum]
      ring
    have hint1 : Integrable (fun ω ↦ ⟪G ω, α_r • avgResidual e ω⟫ - η_r * ⟪G ω, gDet ω⟫) μ :=
      (integrable_inner_of_memLp_two hG_L2 hebar_L2).sub
        ((integrable_inner_of_memLp_two hG_L2 hgDet_L2).const_mul η_r)
    have hint2 : Integrable (fun ω ↦ ⟪G ω, η_r • ξAvgSum ω⟫) μ :=
      integrable_inner_of_memLp_two hG_L2 (hξAvgSum_L2.const_smul η_r)
    rw [hpt, integral_sub hint1 hint2, hnoise_zero, sub_zero]
  have hpt_bound : ∀ ω : Ω,
      ⟪G ω, α_r • avgResidual e ω⟫ - η_r * ⟪G ω, gDet ω⟫ ≤
        (-(η_r * (T : ℝ) / 4) * ‖G ω‖ ^ 2 +
          (α_r ^ 2 / (η_r * (T : ℝ))) * avgResidualEnergy e ω) +
        (η_r * L ^ 2 / 2) * ((K : ℝ)⁻¹ * ∑ k : Fin K, ∑ t ∈ Finset.range T,
          ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2) := fun ω ↦ by
    have hsa : ⟪G ω, α_r • avgResidual e ω⟫ ≤
        (η_r * (T : ℝ) / 4) * ‖G ω‖ ^ 2 +
        (α_r ^ 2 / (η_r * (T : ℝ))) * avgResidualEnergy e ω := by
      rw [real_inner_smul_right, avgResidual_def, avgResidualEnergy_def]
      exact step_ahead_inner_le hq α_r (G ω) (fun k ↦ e k ω)
    have hgdet_sum : -η_r * ⟪G ω, gDet ω⟫ ≤
        -(η_r * (T : ℝ) / 2) * ‖G ω‖ ^ 2 +
        (η_r * L ^ 2 / 2) * ((K : ℝ)⁻¹ * ∑ k : Fin K, ∑ t ∈ Finset.range T,
          ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2) := by
      have hinner_eq : ⟪G ω, gDet ω⟫ = ∑ t ∈ Finset.range T,
          ⟪G ω, (K : ℝ)⁻¹ • ∑ k : Fin K, gradF k (localIter gradF ξ w e α_r η_r k t ω)⟫ :=
        inner_sum (Finset.range T) _ (G ω)
      have hsum_neg : ∑ t ∈ Finset.range T,
          (-⟪G ω, (K : ℝ)⁻¹ • ∑ k : Fin K, gradF k (localIter gradF ξ w e α_r η_r k t ω)⟫) ≤
          ∑ t ∈ Finset.range T, (-(1 / 2) * ‖G ω‖ ^ 2 +
            (L ^ 2 / 2) * ((K : ℝ)⁻¹ * ∑ k : Fin K,
              ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2)) :=
        Finset.sum_le_sum fun t _ ↦
          neg_inner_avg_local_grad_le hf (w ω) (fun k ↦ localIter gradF ξ w e α_r η_r k t ω)
      rw [Finset.sum_neg_distrib] at hsum_neg
      have hrhs_eq : (∑ t ∈ Finset.range T, (-(1 / 2) * ‖G ω‖ ^ 2 +
            (L ^ 2 / 2) * ((K : ℝ)⁻¹ * ∑ k : Fin K,
              ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2))) =
          -((T : ℝ) / 2) * ‖G ω‖ ^ 2 +
            (L ^ 2 / 2) * ((K : ℝ)⁻¹ * ∑ k : Fin K, ∑ t ∈ Finset.range T,
              ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
        ring
      rw [hrhs_eq] at hsum_neg
      have hmul := mul_le_mul_of_nonneg_left hsum_neg hη_r.le
      rw [hinner_eq]
      linarith
    linarith
  have hint_lhs : Integrable (fun ω ↦ ⟪G ω, α_r • avgResidual e ω⟫ - η_r * ⟪G ω, gDet ω⟫) μ :=
    (integrable_inner_of_memLp_two hG_L2 hebar_L2).sub
      ((integrable_inner_of_memLp_two hG_L2 hgDet_L2).const_mul η_r)
  have hint_G : Integrable (fun ω ↦ ‖G ω‖ ^ 2) μ := hG_L2.integrable_norm_pow (by norm_num)
  have hint_E : Integrable (avgResidualEnergy e) μ := integrable_avgResidualEnergy he_L2
  have hint_drift : ∀ k : Fin K, ∀ t : ℕ,
      Integrable (fun ω ↦ ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2) μ := fun k t ↦
    ((memLp_localIter hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r k t).sub
      hw_L2).integrable_norm_pow (by norm_num)
  have hint_drift_sum : Integrable (fun ω ↦ ∑ k : Fin K, ∑ t ∈ Finset.range T,
      ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2) μ :=
    integrable_finset_sum_real Finset.univ fun k _ ↦
      integrable_finset_sum_real (Finset.range T) fun t _ ↦ hint_drift k t
  have hint_a := hint_G.const_mul (-(η_r * (T : ℝ) / 4))
  have hint_b := hint_E.const_mul (α_r ^ 2 / (η_r * (T : ℝ)))
  have hint_ab : Integrable (fun ω ↦ -(η_r * (T : ℝ) / 4) * ‖G ω‖ ^ 2 +
      (α_r ^ 2 / (η_r * (T : ℝ))) * avgResidualEnergy e ω) μ := hint_a.add hint_b
  have hint_c := (hint_drift_sum.const_mul (K : ℝ)⁻¹).const_mul (η_r * L ^ 2 / 2)
  have hint_bound :
      ∫ ω, ⟪G ω, α_r • avgResidual e ω - avgLocalUpdate gradF ξ w e α_r η_r T ω⟫ ∂μ ≤
        -(η_r * (T : ℝ) / 4) * (∫ ω, ‖G ω‖ ^ 2 ∂μ) +
        (α_r ^ 2 / (η_r * (T : ℝ))) * (∫ ω, avgResidualEnergy e ω ∂μ) +
        (η_r * L ^ 2 / 2) * ((K : ℝ)⁻¹ * ∑ k : Fin K, ∑ t ∈ Finset.range T,
          ∫ ω, ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2 ∂μ) := by
    rw [hint_decomp]
    calc
      ∫ ω, (⟪G ω, α_r • avgResidual e ω⟫ - η_r * ⟪G ω, gDet ω⟫) ∂μ
        ≤ ∫ ω, ((-(η_r * (T : ℝ) / 4) * ‖G ω‖ ^ 2 +
            (α_r ^ 2 / (η_r * (T : ℝ))) * avgResidualEnergy e ω) +
            (η_r * L ^ 2 / 2) * ((K : ℝ)⁻¹ * ∑ k : Fin K, ∑ t ∈ Finset.range T,
              ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2)) ∂μ :=
          integral_mono hint_lhs (hint_ab.add hint_c) hpt_bound
      _ = -(η_r * (T : ℝ) / 4) * (∫ ω, ‖G ω‖ ^ 2 ∂μ) +
          (α_r ^ 2 / (η_r * (T : ℝ))) * (∫ ω, avgResidualEnergy e ω ∂μ) +
          (η_r * L ^ 2 / 2) * ((K : ℝ)⁻¹ * ∑ k : Fin K, ∑ t ∈ Finset.range T,
            ∫ ω, ‖localIter gradF ξ w e α_r η_r k t ω - w ω‖ ^ 2 ∂μ) := by
          rw [integral_add hint_ab hint_c, integral_add hint_a hint_b,
            integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
            integral_finset_sum_real Finset.univ fun k _ ↦
              integrable_finset_sum_real (Finset.range T) fun t _ ↦ hint_drift k t]
          congr 3
          exact Finset.sum_congr rfl fun k _ ↦
            integral_finset_sum_real (Finset.range T) fun t _ ↦ hint_drift k t
  have hdrift := sum_local_model_drift_le hK hT hf hξ hHet hw_meas hw_L2 he_meas he_L2
    α_r hη_r.le hηLT
  have hmul_drift := mul_le_mul_of_nonneg_left hdrift (by positivity : 0 ≤ η_r * L ^ 2 / 2)
  have hstep2 :
      ∫ ω, ⟪G ω, α_r • avgResidual e ω - avgLocalUpdate gradF ξ w e α_r η_r T ω⟫ ∂μ ≤
        -(η_r * (T : ℝ) / 4) * (∫ ω, ‖G ω‖ ^ 2 ∂μ) +
        (α_r ^ 2 / (η_r * (T : ℝ))) * (∫ ω, avgResidualEnergy e ω ∂μ) +
        (η_r * L ^ 2 / 2) *
          (12 * η_r ^ 2 * (T : ℝ) ^ 2 * σ ^ 2 +
            168 * η_r ^ 2 * (T : ℝ) ^ 3 * ν ^ 2 +
            36 * η_r ^ 2 * (T : ℝ) ^ 3 * β ^ 2 * (∫ ω, ‖G ω‖ ^ 2 ∂μ) +
            3 * (T : ℝ) * α_r ^ 2 * (∫ ω, avgResidualEnergy e ω ∂μ)) := by
    dsimp only [G] at hint_bound ⊢
    linarith
  exact (mul_le_mul_of_nonneg_left hstep2 hη).trans_eq (by dsimp only [G]; ring)

/-- **Bound on the gradient-mismatch descent term $T_3$**: for $K > 0$ and $\eta \ge 0$, smoothness
of `globalObj f` yields
$\eta \int \langle \nabla f(x_r) - \nabla f(w_r), \alpha_r \bar{e}_r - \bar{g}_r \rangle \, d\mu \le
\frac{L\eta^2}{2}\int \bar{E}_r \, d\mu +
\frac{L\eta^2}{2}\int \|\alpha_r \bar{e}_r - \bar{g}_r\|^2 \, d\mu$. -/
theorem grad_mismatch_term_le [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ : ℝ} {T : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (hK : 0 < K) {η : ℝ} (hη : 0 ≤ η)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    {w : Ω → E} {e : Fin K → Ω → E}
    (hw_meas : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_meas : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ) (α_r η_r : ℝ) :
    η * (∫ ω, ⟪globalGrad gradF (virtualIterate w e η ω) - globalGrad gradF (w ω),
        α_r • avgResidual e ω - avgLocalUpdate gradF ξ w e α_r η_r T ω⟫ ∂μ) ≤
      (L * η ^ 2 / 2) * (∫ ω, avgResidualEnergy e ω ∂μ) +
      (L * η ^ 2 / 2) *
        (∫ ω, ‖α_r • avgResidual e ω - avgLocalUpdate gradF ξ w e α_r η_r T ω‖ ^ 2 ∂μ) := by
  have hL : 0 ≤ L := (hf ⟨0, hK⟩).nonneg
  let diffG : Ω → E := fun ω ↦ globalGrad gradF (virtualIterate w e η ω) - globalGrad gradF (w ω)
  let d : Ω → E := fun ω ↦ α_r • avgResidual e ω - avgLocalUpdate gradF ξ w e α_r η_r T ω
  have hdiffG_L2 : MemLp diffG 2 μ :=
    (memLp_globalGrad (ℱ.le 0) hf (stronglyMeasurable_virtualIterate hw_meas he_meas η)
      (memLp_virtualIterate hw_L2 he_L2 η)).sub (memLp_globalGrad (ℱ.le 0) hf hw_meas hw_L2)
  have hd_L2 : MemLp d 2 μ :=
    ((memLp_avgResidual he_L2).const_smul α_r).sub
      (memLp_avgLocalUpdate hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r T)
  have hint_lhs : Integrable (fun ω ↦ η * ⟪diffG ω, d ω⟫) μ :=
    (integrable_inner_of_memLp_two hdiffG_L2 hd_L2).const_mul η
  have hint_E : Integrable (avgResidualEnergy e) μ := integrable_avgResidualEnergy he_L2
  have hint_d : Integrable (fun ω ↦ ‖d ω‖ ^ 2) μ := hd_L2.integrable_norm_pow (by norm_num)
  have hpt : ∀ ω : Ω,
      η * ⟪diffG ω, d ω⟫ ≤
        (L * η ^ 2 / 2) * avgResidualEnergy e ω + (L * η ^ 2 / 2) * ‖d ω‖ ^ 2 := fun ω ↦ by
    have hcs : ⟪diffG ω, d ω⟫ ≤ ‖diffG ω‖ * ‖d ω‖ := real_inner_le_norm (diffG ω) (d ω)
    have hlip : ‖diffG ω‖ ≤ L * η * ‖avgResidual e ω‖ := by
      have h1 := norm_globalGrad_sub_le hK hf (virtualIterate w e η ω) (w ω)
      have hsub : virtualIterate w e η ω - w ω = -(η • avgResidual e ω) := by
        rw [virtualIterate_def, sub_sub_cancel_left]
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hη, ← mul_assoc] at h1
      exact h1
    have hmul1 : η * ⟪diffG ω, d ω⟫ ≤ L * η ^ 2 * (‖avgResidual e ω‖ * ‖d ω‖) := by
      have hprod : ‖diffG ω‖ * ‖d ω‖ ≤ (L * η * ‖avgResidual e ω‖) * ‖d ω‖ :=
        mul_le_mul_of_nonneg_right hlip (norm_nonneg (d ω))
      have hprod2 : η * (‖diffG ω‖ * ‖d ω‖) ≤ η * ((L * η * ‖avgResidual e ω‖) * ‖d ω‖) :=
        mul_le_mul_of_nonneg_left hprod hη
      have hηcs : η * ⟪diffG ω, d ω⟫ ≤ η * (‖diffG ω‖ * ‖d ω‖) :=
        mul_le_mul_of_nonneg_left hcs hη
      linarith
    have hyoung : ‖avgResidual e ω‖ * ‖d ω‖ ≤
        (1 / 2) * ‖avgResidual e ω‖ ^ 2 + (1 / 2) * ‖d ω‖ ^ 2 := by
      nlinarith [sq_nonneg (‖avgResidual e ω‖ - ‖d ω‖)]
    have hjensen : ‖avgResidual e ω‖ ^ 2 ≤ avgResidualEnergy e ω :=
      norm_avgResidual_sq_le_avgResidualEnergy e ω
    have hLη2 : 0 ≤ L * η ^ 2 := by positivity
    nlinarith
  rw [← integral_const_mul]
  calc
    ∫ ω, η * ⟪diffG ω, d ω⟫ ∂μ
      ≤ ∫ ω, ((L * η ^ 2 / 2) * avgResidualEnergy e ω + (L * η ^ 2 / 2) * ‖d ω‖ ^ 2) ∂μ :=
        integral_mono hint_lhs
          ((hint_E.const_mul (L * η ^ 2 / 2)).add (hint_d.const_mul (L * η ^ 2 / 2))) hpt
    _ = (L * η ^ 2 / 2) * (∫ ω, avgResidualEnergy e ω ∂μ) +
        (L * η ^ 2 / 2) * (∫ ω, ‖d ω‖ ^ 2 ∂μ) := by
        rw [integral_add (hint_E.const_mul (L * η ^ 2 / 2)) (hint_d.const_mul (L * η ^ 2 / 2)),
          integral_const_mul, integral_const_mul]

/-- **Combined one-round expected virtual-iterate descent inequality**: for $K > 0$, $T \ge 1$,
$\eta \ge 0$, $0 < \eta_r$, and $\eta_r L T \le 1/8$, the expected objective change across one
communication round satisfies
$\int f(x_{r+1}) \, d\mu - \int f(x_r) \, d\mu \le A_r \int \|\nabla f(w_r)\|^2 \, d\mu +
E_r \int \bar{E}_r \, d\mu + V_r \sigma^2 + H_r \nu^2$. -/
theorem one_round_virtualIterate_descent_le [CompleteSpace E] [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ β ν : ℝ} {T : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (C : Fin K → Ω → E → E)
    (hK : 0 < K) (hT : 1 ≤ T) {η : ℝ} (hη : 0 ≤ η)
    {η_r : ℝ} (hη_r : 0 < η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    (hHet : IsGradientDissimilar gradF β ν)
    {w : Ω → E} {e : Fin K → Ω → E}
    (hw_meas : StronglyMeasurable[ℱ 0] w) (hw_L2 : MemLp w 2 μ)
    (he_meas : ∀ k : Fin K, StronglyMeasurable[ℱ 0] (e k))
    (he_L2 : ∀ k : Fin K, MemLp (e k) 2 μ) (α_r : ℝ) :
    (∫ ω, globalObj f
        (virtualIterate (nextGlobalModel gradF ξ w e α_r η_r T C η)
          (nextResidual gradF ξ w e α_r η_r T C) η ω) ∂μ) -
      (∫ ω, globalObj f (virtualIterate w e η ω) ∂μ) ≤
      descentGradCoeff L β η η_r T * (∫ ω, ‖globalGrad gradF (w ω)‖ ^ 2 ∂μ) +
      descentResidCoeff L η α_r η_r T * (∫ ω, avgResidualEnergy e ω ∂μ) +
      descentVarCoeff K L η η_r T * σ ^ 2 +
      descentHetCoeff L η η_r T * ν ^ 2 := by
  have hL : 0 ≤ L := (hf ⟨0, hK⟩).nonneg
  have hglob := hasLipschitzGrad_globalObj hK hf
  let x₀ : Ω → E := virtualIterate w e η
  let x₁ : Ω → E := virtualIterate (nextGlobalModel gradF ξ w e α_r η_r T C η)
    (nextResidual gradF ξ w e α_r η_r T C) η
  let d : Ω → E := fun ω ↦ α_r • avgResidual e ω - avgLocalUpdate gradF ξ w e α_r η_r T ω
  have hx₀_L2 : MemLp x₀ 2 μ := memLp_virtualIterate hw_L2 he_L2 η
  have hd_L2 : MemLp d 2 μ :=
    ((memLp_avgResidual he_L2).const_smul α_r).sub
      (memLp_avgLocalUpdate hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r T)
  have hx₁_eq : x₁ = fun ω ↦ x₀ ω + η • d ω := by
    ext ω; exact virtualIterate_nextGlobalModel_eq gradF ξ w e α_r η_r T C η ω
  have hx₁_L2 : MemLp x₁ 2 μ := by
    rw [hx₁_eq]; exact hx₀_L2.add (hd_L2.const_smul η)
  have hint_fx₀ : Integrable (fun ω ↦ globalObj f (x₀ ω)) μ :=
    integrable_globalObj_comp hK hf hx₀_L2
  have hint_fx₁ : Integrable (fun ω ↦ globalObj f (x₁ ω)) μ :=
    integrable_globalObj_comp hK hf hx₁_L2
  have hGw_L2 : MemLp (fun ω ↦ globalGrad gradF (w ω)) 2 μ :=
    memLp_globalGrad (ℱ.le 0) hf hw_meas hw_L2
  have hGx₀_L2 : MemLp (fun ω ↦ globalGrad gradF (x₀ ω)) 2 μ :=
    memLp_globalGrad (ℱ.le 0) hf (stronglyMeasurable_virtualIterate hw_meas he_meas η) hx₀_L2
  have hint_T1 : Integrable (fun ω ↦ η * ⟪globalGrad gradF (w ω), d ω⟫) μ :=
    (integrable_inner_of_memLp_two hGw_L2 hd_L2).const_mul η
  have hint_T2 : Integrable (fun ω ↦ (L * η ^ 2 / 2) * ‖d ω‖ ^ 2) μ :=
    (hd_L2.integrable_norm_pow (by norm_num)).const_mul (L * η ^ 2 / 2)
  have hint_T12 : Integrable
      (fun ω ↦ η * ⟪globalGrad gradF (w ω), d ω⟫ + (L * η ^ 2 / 2) * ‖d ω‖ ^ 2) μ :=
    hint_T1.add hint_T2
  have hint_T3 : Integrable
      (fun ω ↦ η * ⟪globalGrad gradF (x₀ ω) - globalGrad gradF (w ω), d ω⟫) μ :=
    (integrable_inner_of_memLp_two (hGx₀_L2.sub hGw_L2) hd_L2).const_mul η
  have hpt_smooth : ∀ ω : Ω,
      globalObj f (x₁ ω) - globalObj f (x₀ ω) ≤
        (η * ⟪globalGrad gradF (w ω), d ω⟫ + (L * η ^ 2 / 2) * ‖d ω‖ ^ 2) +
        η * ⟪globalGrad gradF (x₀ ω) - globalGrad gradF (w ω), d ω⟫ := fun ω ↦ by
    have hsm := hglob.apply_le_add_inner_add_div_norm_sq (x₀ ω) (x₁ ω)
    have hdiff : x₁ ω - x₀ ω = η • d ω :=
      virtualIterate_nextGlobalModel_sub_eq gradF ξ w e α_r η_r T C η ω
    rw [hdiff, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hη, mul_pow] at hsm
    have hsplit : ⟪globalGrad gradF (x₀ ω), d ω⟫ =
        ⟪globalGrad gradF (w ω), d ω⟫ +
        ⟪globalGrad gradF (x₀ ω) - globalGrad gradF (w ω), d ω⟫ := by
      rw [← inner_add_left, add_sub_cancel]
    rw [hsplit] at hsm
    linarith
  have hdecomp :
      (∫ ω, globalObj f (x₁ ω) ∂μ) - (∫ ω, globalObj f (x₀ ω) ∂μ) ≤
        η * (∫ ω, ⟪globalGrad gradF (w ω), d ω⟫ ∂μ) +
        (L * η ^ 2 / 2) * (∫ ω, ‖d ω‖ ^ 2 ∂μ) +
        η * (∫ ω, ⟪globalGrad gradF (x₀ ω) - globalGrad gradF (w ω), d ω⟫ ∂μ) := by
    rw [← integral_sub hint_fx₁ hint_fx₀]
    calc
      ∫ ω, (globalObj f (x₁ ω) - globalObj f (x₀ ω)) ∂μ
        ≤ ∫ ω, ((η * ⟪globalGrad gradF (w ω), d ω⟫ + (L * η ^ 2 / 2) * ‖d ω‖ ^ 2) +
            η * ⟪globalGrad gradF (x₀ ω) - globalGrad gradF (w ω), d ω⟫) ∂μ :=
          integral_mono (hint_fx₁.sub hint_fx₀) (hint_T12.add hint_T3) hpt_smooth
      _ = η * (∫ ω, ⟪globalGrad gradF (w ω), d ω⟫ ∂μ) +
          (L * η ^ 2 / 2) * (∫ ω, ‖d ω‖ ^ 2 ∂μ) +
          η * (∫ ω, ⟪globalGrad gradF (x₀ ω) - globalGrad gradF (w ω), d ω⟫ ∂μ) := by
          rw [integral_add hint_T12 hint_T3, integral_add hint_T1 hint_T2,
            integral_const_mul, integral_const_mul, integral_const_mul]
  have hT1 := first_inner_product_term_le hK hT hη hη_r hηLT hf hξ hHet
    hw_meas hw_L2 he_meas he_L2 α_r
  have hT3 := grad_mismatch_term_le (T := T) hK hη hf hξ hw_meas hw_L2 he_meas he_L2 α_r η_r
  have hmom := shifted_avg_update_second_moment_le hK hT hf hξ hHet
    hw_meas hw_L2 he_meas he_L2 α_r hη_r.le hηLT
  have hmom_mul := mul_le_mul_of_nonneg_left hmom (by positivity : 0 ≤ L * η ^ 2)
  have hdec2 :
      (∫ ω, globalObj f (x₁ ω) ∂μ) - (∫ ω, globalObj f (x₀ ω) ∂μ) ≤
        (η * (∫ ω, ⟪globalGrad gradF (w ω), d ω⟫ ∂μ) +
          (L * η ^ 2 / 2) * (∫ ω, avgResidualEnergy e ω ∂μ)) +
        L * η ^ 2 * (∫ ω, ‖d ω‖ ^ 2 ∂μ) := by
    dsimp only [x₀, d] at hdecomp ⊢
    linarith
  dsimp only [x₀, x₁, d] at hdec2
  exact (hdec2.trans (add_le_add (add_le_add hT1 (le_refl _)) hmom_mul)).trans_eq (by
    rw [descentGradCoeff_def, descentResidCoeff_def, descentVarCoeff_def, descentHetCoeff_def]
    ring)

/-- Deterministic round-start specialization of `one_round_virtualIterate_descent_le`. -/
theorem one_round_virtualIterate_descent_const_le [CompleteSpace E] [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ β ν : ℝ} {T : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E} {ξ : Fin K → ℕ → Ω → E}
    (C : Fin K → Ω → E → E)
    (hK : 0 < K) (hT : 1 ≤ T) {η : ℝ} (hη : 0 ≤ η)
    {η_r : ℝ} (hη_r : 0 < η_r) (hηLT : η_r * L * (T : ℝ) ≤ 1 / 8)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hξ : IsLocalStochasticNoise ℱ μ σ ξ)
    (hHet : IsGradientDissimilar gradF β ν)
    (w_r : E) (e_r : Fin K → E) (α_r : ℝ) :
    (∫ ω, globalObj f
        (virtualIterate (nextGlobalModel gradF ξ (fun _ ↦ w_r) (fun k _ ↦ e_r k) α_r η_r T C η)
          (nextResidual gradF ξ (fun _ ↦ w_r) (fun k _ ↦ e_r k) α_r η_r T C) η ω) ∂μ) -
      globalObj f (w_r - η • ((K : ℝ)⁻¹ • ∑ k : Fin K, e_r k)) ≤
      descentGradCoeff L β η η_r T * ‖globalGrad gradF w_r‖ ^ 2 +
      descentResidCoeff L η α_r η_r T * ((K : ℝ)⁻¹ * ∑ k : Fin K, ‖e_r k‖ ^ 2) +
      descentVarCoeff K L η η_r T * σ ^ 2 +
      descentHetCoeff L η η_r T * ν ^ 2 := by
  have h := one_round_virtualIterate_descent_le C hK hT hη hη_r hηLT hf hξ hHet
    (w := fun _ ↦ w_r) (e := fun k _ ↦ e_r k)
    stronglyMeasurable_const (memLp_const w_r)
    (fun _ ↦ stronglyMeasurable_const) (fun k ↦ memLp_const (e_r k)) α_r
  simpa [virtualIterate_def, avgResidual_def, avgResidualEnergy_def,
    integral_const, probReal_univ] using h

/-- **Telescoped $R$-round expected descent bound for SA-PEF**: across $R$ communication rounds
initialized at $w_0 \in E$ and $e_0^{(k)} \equiv 0$,
$\int f(x_R) \, d\mu - f(w_0) \le \sum_{r=0}^{R-1}\left(A_r \int \|\nabla f(w_r)\|^2 \, d\mu +
E_r \int \bar{E}_r \, d\mu + V_r \sigma^2 + H_r \nu^2\right)$. -/
theorem telescoped_sapef_descent_le [CompleteSpace E] [mΩ : MeasurableSpace Ω]
    {ℱ : ℕ → Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L σ β ν δ : ℝ} {T R : ℕ} {f : Fin K → E → ℝ} {gradF : Fin K → E → E}
    {ξ : ℕ → Fin K → ℕ → Ω → E} {C : ℕ → Fin K → Ω → E → E}
    {α ηLoc : ℕ → ℝ} {η : ℝ} {w₀ : E}
    (hK : 0 < K) (hT : 1 ≤ T) (hη : 0 ≤ η)
    (hη_pos : ∀ r ∈ Finset.range R, 0 < ηLoc r)
    (hηLT : ∀ r ∈ Finset.range R, ηLoc r * L * (T : ℝ) ≤ 1 / 8)
    (hf : ∀ k : Fin K, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hℱ : ∀ r : ℕ, (ℱ r) T ≤ (ℱ (r + 1)) 0)
    (hξ : ∀ r : ℕ, IsLocalStochasticNoise (ℱ r) μ σ (ξ r))
    (hHet : IsGradientDissimilar gradF β ν)
    (hC : ∀ r : ℕ, ∀ k : Fin K,
      IsRandomContractiveCompressor δ ((ℱ r) T) ((ℱ (r + 1)) 0) μ (C r k)) :
    (∫ ω, globalObj f (sapefVirtualIterate gradF ξ C α ηLoc η T w₀ R ω) ∂μ) -
        globalObj f w₀ ≤
      ∑ r ∈ Finset.range R,
        (descentGradCoeff L β η (ηLoc r) T *
          (∫ ω, ‖globalGrad gradF (sapefModel gradF ξ C α ηLoc η T w₀ r ω)‖ ^ 2 ∂μ) +
        descentResidCoeff L η (α r) (ηLoc r) T *
          (∫ ω, avgResidualEnergy (sapefResidual gradF ξ C α ηLoc η T w₀ r) ω ∂μ) +
        descentVarCoeff K L η (ηLoc r) T * σ ^ 2 +
        descentHetCoeff L η (ηLoc r) T * ν ^ 2) := by
  let F : ℕ → ℝ := fun r ↦
    ∫ ω, globalObj f (sapefVirtualIterate gradF ξ C α ηLoc η T w₀ r ω) ∂μ
  have hF0 : F 0 = globalObj f w₀ := by
    dsimp only [F]
    simp [sapefVirtualIterate_zero, integral_const, probReal_univ]
  have htele : F R - F 0 = ∑ r ∈ Finset.range R, (F (r + 1) - F r) :=
    (Finset.sum_range_sub F R).symm
  rw [← hF0, htele]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  dsimp only [F]
  rw [sapefVirtualIterate_def, sapefVirtualIterate_def, sapefModel_succ, sapefResidual_succ]
  exact one_round_virtualIterate_descent_le (C r) hK hT hη (hη_pos r hr) (hηLT r hr)
    hf (hξ r) hHet
    (stronglyMeasurable_sapefModel hf hℱ hξ hC r)
    (memLp_sapefModel hf hℱ hξ hC r)
    (stronglyMeasurable_sapefResidual hf hℱ hξ hC r)
    (memLp_sapefResidual hf hℱ hξ hC r) (α r)

end OneRoundAndTelescoping

/-! ### Section 3: Sufficient Conditions for Negative Gradient Coefficient -/

section DescentConditions

/-- Product-form sufficient conditions for descent: if $L \ge 0$, $\eta \ge 0$, $\eta_r \ge 0$,
$\beta^2 \ge 1$, $18\beta^2 (\eta_r L T)^2 \le 1/8$, and $256\beta^2 L \eta \eta_r T \le 1$, then
$A_r \le -\frac{1}{16}\eta\eta_r T$. -/
theorem descentGradCoeff_le_of_mul {L β η η_r : ℝ} {T : ℕ}
    (hL : 0 ≤ L) (hη : 0 ≤ η) (hη_r : 0 ≤ η_r) (hβ : 1 ≤ β ^ 2)
    (hcond1 : 18 * β ^ 2 * (η_r * L * (T : ℝ)) ^ 2 ≤ 1 / 8)
    (hcond2 : 256 * β ^ 2 * L * η * η_r * (T : ℝ) ≤ 1) :
    descentGradCoeff L β η η_r T ≤ -(1 / 16) * η * η_r * (T : ℝ) := by
  set p : ℝ := η * η_r * (T : ℝ)
  set s : ℝ := η_r * L * (T : ℝ)
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hterm1 : 18 * η * η_r ^ 3 * L ^ 2 * β ^ 2 * (T : ℝ) ^ 3 ≤ (1 / 8) * p := by
    have heq : 18 * η * η_r ^ 3 * L ^ 2 * β ^ 2 * (T : ℝ) ^ 3 =
        p * (18 * β ^ 2 * s ^ 2) := by dsimp only [p, s]; ring
    rw [heq]
    nlinarith
  have hinner_paren :
      8 * η_r ^ 2 * (T : ℝ) ^ 2 + 288 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 4 * β ^ 2 ≤
        10 * η_r ^ 2 * (T : ℝ) ^ 2 := by
    have heq : 8 * η_r ^ 2 * (T : ℝ) ^ 2 + 288 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 4 * β ^ 2 =
        8 * η_r ^ 2 * (T : ℝ) ^ 2 * (1 + 2 * (18 * β ^ 2 * s ^ 2)) := by
      dsimp only [s]; ring
    have hnonneg : 0 ≤ 8 * η_r ^ 2 * (T : ℝ) ^ 2 := by positivity
    rw [heq]
    nlinarith
  have h160 : 160 * L * η * η_r * (T : ℝ) ≤ 1 := by
    have hnonneg : 0 ≤ L * η * η_r * (T : ℝ) := by positivity
    nlinarith
  have hterm2 :
      L * η ^ 2 * (8 * η_r ^ 2 * (T : ℝ) ^ 2 + 288 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 4 * β ^ 2) ≤
        (1 / 16) * p := by
    have hstep :
        L * η ^ 2 * (8 * η_r ^ 2 * (T : ℝ) ^ 2 + 288 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 4 * β ^ 2) ≤
          L * η ^ 2 * (10 * η_r ^ 2 * (T : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hinner_paren (by positivity)
    have hfac : L * η ^ 2 * (10 * η_r ^ 2 * (T : ℝ) ^ 2) =
        (1 / 16) * p * (160 * L * η * η_r * (T : ℝ)) := by
      dsimp only [p]; ring
    rw [hfac] at hstep
    nlinarith
  have hexp : descentGradCoeff L β η η_r T =
      -(1 / 4) * p + 18 * η * η_r ^ 3 * L ^ 2 * β ^ 2 * (T : ℝ) ^ 3 +
        L * η ^ 2 *
          (8 * η_r ^ 2 * (T : ℝ) ^ 2 + 288 * L ^ 2 * η_r ^ 4 * (T : ℝ) ^ 4 * β ^ 2) := by
    rw [descentGradCoeff_def]; dsimp only [p]; ring
  rw [hexp]
  have hrhs : -(1 / 16) * η * η_r * (T : ℝ) = -(1 / 16) * p := by dsimp only [p]; ring
  linarith

/-- **Sufficient stepsize conditions for per-round descent**: if $L > 0$, $\eta \ge 0$,
$\eta_r > 0$, $T \ge 1$, $\beta^2 \ge 1$, $18\beta^2 (\eta_r L T)^2 \le 1/8$, and
$\eta \le \frac{1}{256 \beta^2 L \eta_r T}$ (noting that $18\beta^2(\eta_r L T)^2 \le 1/8$ with
$\beta^2 \ge 1$ automatically entails $\eta_r L T \le 1/12 \le 1/8$), then
$A_r \le -\frac{1}{16}\eta\eta_r T$. -/
theorem descentGradCoeff_le {L β η η_r : ℝ} {T : ℕ}
    (hL : 0 < L) (hη0 : 0 ≤ η) (hη_r : 0 < η_r) (hT : 1 ≤ T) (hβ : 1 ≤ β ^ 2)
    (hcond1 : 18 * β ^ 2 * (η_r * L * (T : ℝ)) ^ 2 ≤ 1 / 8)
    (hη_le : η ≤ 1 / (256 * β ^ 2 * L * η_r * (T : ℝ))) :
    descentGradCoeff L β η η_r T ≤ -(1 / 16) * η * η_r * (T : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hden : 0 < 256 * β ^ 2 * L * η_r * (T : ℝ) := by positivity
  have hmul : η * (256 * β ^ 2 * L * η_r * (T : ℝ)) ≤ 1 := (le_div_iff₀ hden).mp hη_le
  exact descentGradCoeff_le_of_mul hL.le hη0 hη_r.le hβ hcond1 (by linarith)

/-- Under $\beta^2 \ge 1$ and $18\beta^2 s_r^2 \le 1/8$, the effective inner stepsize satisfies
$s_r \le 1/12$ (and in particular $s_r \le 1/8$). -/
theorem inner_stepsize_le_one_eighth_of_cond1 {β s_r : ℝ}
    (hβ : 1 ≤ β ^ 2) (hcond1 : 18 * β ^ 2 * s_r ^ 2 ≤ 1 / 8) :
    s_r ≤ 1 / 8 := by
  have hsq : 18 * s_r ^ 2 ≤ 1 / 8 := by
    have : 18 * s_r ^ 2 ≤ 18 * β ^ 2 * s_r ^ 2 := by nlinarith [sq_nonneg s_r]
    linarith
  by_contra! hgt
  have hpos : 0 < s_r := by linarith
  nlinarith

end DescentConditions

end Papers.arxiv_2601_20738
end
