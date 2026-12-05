module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daran Xu, Amirhossein Taghvaei, "Causal
   Optimal Coupling for Gaussian Input-Output Distributional Data", arXiv:2604.01406 (v1),
   https://arxiv.org/abs/2604.01406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01406.PrimalOddIteration

/-!
# Compiling Counterexamples and Sharp Repairs for `arXiv:2604.01406v1`

This module formalizes concrete counterexamples on non-degenerate Gaussian distributions (with
strictly positive-definite covariance matrices) illustrating two minor typographical/boundary
discrepancies in `arXiv:2604.01406v1` (`main.tex`), paired with
the corresponding sharp repaired statements proved in `GaussianDisintegration`, `OddSinkhornStep`,
and `PrimalOddIteration`:

1. **Theorem 2 (`theorem: primal even`, `main.tex` lines 719–720)**: the printed $Y$-marginal
   parameters $m^\pi_y = m^\gamma$, $\Sigma^\pi_y = \Sigma^\gamma$ violate the marginal constraint
   $\pi \in \Pi(*, \nu)$ whenever $\nu \ne \gamma_Y$; the sharp repair replaces $(m^\gamma,
   \Sigma^\gamma)$ by the target marginal parameters $(m^\nu, \Sigma^\nu)$.
2. **Theorem 1 (`theorem: primal odd`, `main.tex` lines 534 and 541)**: when $\delta_t =
   K^\pi_{z_{t+1:T}\mid y_t} - K^\gamma_{z_{t+1:T}\mid y_t} = 0$ (in particular at the terminal
   step $t = T$, where $z_{t+1:T}$ is empty), the precision scalar $\delta_t^\top
   (\Sigma^\gamma_{z_{t+1:T}\mid z_{1:t}})^{-1} \delta_t$ vanishes so its reciprocal
   $\Sigma^\psi_{y_t\mid \tilde{z}_{1:t-1}}$ is undefined; the precision-form shrinkage factor
   $\alpha_t = (1 + \Sigma^\gamma_{y_t\mid \tilde{z}_{1:t-1}} \delta_t^\top
   (\Sigma^\gamma_{z_{t+1:T}\mid z_{1:t}})^{-1} \delta_t)^{-1}$ avoids division by zero and
   specializes to $\alpha_t = 1$ at $t = T$.

All results are proved under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2604_01406

/-- Distinct means yield distinct non-degenerate Gaussian measures on `EuclideanSpace ℝ (Fin 1)`. -/
private lemma multivariateGaussian_finOne_ne_of_mean_ne
    {m₁ m₂ : EuclideanSpace ℝ (Fin 1)} {S : Matrix (Fin 1) (Fin 1) ℝ}
    (hne : m₁ ≠ m₂) :
    multivariateGaussian m₁ S ≠ multivariateGaussian m₂ S := by
  intro heq
  have hmean₁ : ∫ x, x ∂multivariateGaussian m₁ S = m₁ := integral_id_multivariateGaussian
  have hmean₂ : ∫ x, x ∂multivariateGaussian m₂ S = m₂ := integral_id_multivariateGaussian
  rw [heq] at hmean₁
  exact hne (hmean₁.symm.trans hmean₂)

/-- **Erratum 1 counterexample (`Theorem 2`, `theorem: primal even`, `main.tex` lines 719–720)**:
For $T = 1$, target output marginal $\nu = \mathcal{N}(0, I_1)$, and non-degenerate prior
$\gamma = \mathcal{N}((0, 2), I_2)$, a joint Gaussian coupling with $Y$-marginal
$\mathcal{N}(m^\gamma_y, \Sigma^\gamma_y) = \mathcal{N}(2, I_1)$ does **not** belong to
$\Pi(*, \nu)$, whereas the sharp repaired projection `evenSinkhornMeasure` belongs to
$\Pi(*, \nu)$ and attains the minimum KL divergence. -/
theorem erratum_even_marginal_counterexample :
    let mν : EuclideanSpace ℝ (Fin 1) := 0
    let Sν : Matrix (Fin 1) (Fin 1) ℝ := 1
    let mγ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      EuclideanSpace.sumEquivProd.symm (0, WithLp.toLp 2 fun _ : Fin 1 ↦ 2)
    let Sγ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    let mγY : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.sumEquivProd mγ).2
    let SγY : Matrix (Fin 1) (Fin 1) ℝ := Sγ.submatrix Sum.inr Sum.inr
    Sν.PosDef ∧ Sγ.PosDef ∧
      jointGaussianMeasure mγ Sγ ∉ rightCouplings (multivariateGaussian mν Sν) ∧
      multivariateGaussian mγY SγY ≠ multivariateGaussian mν Sν ∧
      evenSinkhornMeasure mν Matrix.PosDef.one mγ Matrix.PosDef.one ∈
        rightCouplings (multivariateGaussian mν Sν) := by
  intro mν Sν mγ Sγ mγY SγY
  have hSν : Sν.PosDef := Matrix.PosDef.one
  have hSγ : Sγ.PosDef := Matrix.PosDef.one
  have hSγY : SγY = Sν := by ext i j; simp [SγY, Sγ, Sν, Matrix.one_apply]
  have hmγY_ne : mγY ≠ mν := by
    intro heq
    have h0 := congrFun (congrArg WithLp.ofLp heq) 0
    change (2 : ℝ) = 0 at h0
    norm_num at h0
  have hdist : multivariateGaussian mγY SγY ≠ multivariateGaussian mν Sν := by
    rw [hSγY]; exact multivariateGaussian_finOne_ne_of_mean_ne hmγY_ne
  refine ⟨hSν, hSγ, ?_, hdist, ?_⟩
  · intro hmem
    have hsnd := hmem.2
    rw [snd_jointGaussianMeasure mγ hSγ.posSemidef] at hsnd
    exact hdist hsnd
  · exact ⟨inferInstance, primal_even_iteration_snd mν hSν mγ hSγ⟩

/-- **Erratum 2 counterexample (`Theorem 1`, `theorem: primal odd`, `main.tex` line 534)**:
For $T = 1$, non-degenerate input marginal $\mu = \mathcal{N}(0, I_1)$, and non-degenerate prior
$\gamma = \mathcal{N}(0, I_2)$, at the terminal time step $t = T$ ($t = 0$ in 0-based indexing)
the future index type `FutureIdx 1 1` is empty, so `oddPrecIncrement fcγ fcπ = 0` and
the naive formula $(\delta_t^\top (\Sigma^\gamma_{z_{t+1:T}\mid z_{1:t}})^{-1} \delta_t)^{-1}$
divides by zero. By contrast, the precision-form shrinkage `oddShrinkage` equals `1` and yields
the exact conditional variance $\Sigma^{\pi^*}_{y_1\mid u_1} = 1$. -/
theorem erratum_odd_terminal_zero_precision_counterexample :
    let mμ : EuclideanSpace ℝ (Fin 1) := 0
    let Sμ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let mγ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := 0
    let Sγ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    let t : Fin 1 := ⟨0, Nat.one_pos⟩
    let pγ := temporalJointOfGaussian mγ Matrix.PosDef.one
    let pStar := oddSinkhornParams mμ Matrix.PosDef.one mγ Matrix.PosDef.one
    let gStar := gaussianOfTemporalJoint pStar
    let fcγ := futureCondOfGaussian mγ Matrix.PosDef.one (t.val + 1) t.isLt
    let fcπ := futureCondOfGaussian gStar.1 gStar.2.2 (t.val + 1) t.isLt
    Sμ.PosDef ∧ Sγ.PosDef ∧
      oddPrecIncrement fcγ fcπ = 0 ∧
      oddShrinkage pγ fcγ fcπ = 1 ∧
      oddStepVarY pγ fcγ fcπ = pγ.varY t ∧
      pStar.varY t = pγ.varY t := by
  intro mμ Sμ mγ Sγ t pγ pStar gStar fcγ fcπ
  have hprec : oddPrecIncrement fcγ fcπ = 0 := by
    simp [oddPrecIncrement_def, Matrix.mul_apply]
  have hshrink : oddShrinkage pγ fcγ fcπ = 1 := by
    simp only [oddShrinkage_def, hprec, mul_zero, add_zero, inv_one]
  have hstepVar : oddStepVarY pγ fcγ fcπ = pγ.varY t := by
    simp only [oddStepVarY_def, hshrink, one_mul]
  have hvarStar : pStar.varY t = pγ.varY t :=
    (oddSinkhornParams_step_eq mμ Matrix.PosDef.one mγ Matrix.PosDef.one t).2.2.2.trans
      hstepVar
  exact ⟨Matrix.PosDef.one, Matrix.PosDef.one, hprec, hshrink, hstepVar, hvarStar⟩

end Papers.arxiv_2604_01406

end

end
