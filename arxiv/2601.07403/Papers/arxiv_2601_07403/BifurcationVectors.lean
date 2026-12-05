module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Burcu Gürbüz, Aytül Gökçe, Joseph Páez Chávez, Thomas Götz, "Modeling and analysis of a novel
   two-strain dengue epidemics model considering secondary infections with increased mortality",
   arXiv:2601.07403, https://arxiv.org/abs/2601.07403. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_07403.DFEAndR0

/-!
# Critical Bifurcation Threshold and Nullvectors at $\mathcal{R}_0 = 1$
(`arXiv:2601.07403`, Section 3.5)

This module formalizes the critical primary transmission rate $\alpha^*$ and the two-dimensional
right and left nullvector families of $\mathcal{J}|_{E_0}$ at $\mathcal{R}_0 = 1$ from Section 3.5
(`twostrainbg.tex`, lines 679–701):

1. Critical transmission rate `alphaStar p = p.κ * p.γbar / p.β` and critical parameter bundle
   `bifParams p` with `(bifParams p).R0 = 1` (`R0_bifParams`).
2. Right nullvector `bifRightVec p ω₂ ω₃` (`\eqref{E:rvec}`) and left nullvector
   `bifLeftVec p v₂ v₃` (`\eqref{E:lvec}`), population-neutrality along `bifRightVec`, exact
   action of `dfeJacobian (p.withAlpha α hα)` on `bifRightVec`, right/left kernel identities at
   `bifParams p`, and pairing `inner ℝ (bifLeftVec p v₂ v₃) (bifRightVec p ω₂ ω₃) =
   (1 + p.γbar / p.κ) * (v₂ * ω₂ + v₃ * ω₃)` (line 700).

## Main declarations

- `Papers.arxiv_2601_07403.alphaStar`, `Papers.arxiv_2601_07403.bifParams`,
  `Papers.arxiv_2601_07403.R0_bifParams`.
- `Papers.arxiv_2601_07403.bifRightVec`, `Papers.arxiv_2601_07403.bifLeftVec`,
  `Papers.arxiv_2601_07403.humanPop_bifRightVec`,
  `Papers.arxiv_2601_07403.vectorPop_bifRightVec`.
- `Papers.arxiv_2601_07403.dfeJacobian_withAlpha_mulVec_bifRightVec`,
  `Papers.arxiv_2601_07403.dfeJacobian_mulVec_bifRightVec`,
  `Papers.arxiv_2601_07403.genericJacobianCLM_dfe_bifRightVec`,
  `Papers.arxiv_2601_07403.dfeJacobian_transpose_mulVec_bifLeftVec`,
  `Papers.arxiv_2601_07403.inner_bifLeftVec_bifRightVec`,
  `Papers.arxiv_2601_07403.inner_bifLeftVec_bifRightVec_pos`.

## Source correspondence

Corresponds to `twostrainbg.tex`, Section 3.5 (lines 679–701,
`\eqref{E:rvec}`–`\eqref{E:lvec}`).

## Formalization Notes

None in the critical threshold or nullvector formulas `\eqref{E:rvec}`–`\eqref{E:lvec}`.
-/

public section

namespace Papers.arxiv_2601_07403

open scoped Matrix

/-- Critical primary infection rate $\alpha^* = \frac{\kappa (\gamma + \mu)}{\beta}$ at which
$\mathcal{R}_0 = 1$ (`twostrainbg.tex`, line 681). -/
noncomputable def alphaStar (p : ModelParams) : ℝ :=
  p.κ * p.γbar / p.β

/-- Definitional unfolding of `alphaStar`. -/
lemma alphaStar_def (p : ModelParams) : alphaStar p = p.κ * p.γbar / p.β := by rfl

/-- Strict positivity of `alphaStar p`. -/
lemma alphaStar_pos (p : ModelParams) : 0 < alphaStar p :=
  div_pos (mul_pos p.κ_pos p.γbar_pos) p.β_pos

/-- Parameter bundle obtained by setting `α` to the critical value `alphaStar p`. -/
noncomputable def bifParams (p : ModelParams) : ModelParams :=
  p.withAlpha (alphaStar p) (alphaStar_pos p)

/-- Definitional unfolding of `bifParams`. -/
lemma bifParams_def (p : ModelParams) :
    bifParams p = p.withAlpha (alphaStar p) (alphaStar_pos p) := by rfl

@[simp] lemma bifParams_α (p : ModelParams) : (bifParams p).α = alphaStar p := by rfl
@[simp] lemma bifParams_β (p : ModelParams) : (bifParams p).β = p.β := by rfl
@[simp] lemma bifParams_κ (p : ModelParams) : (bifParams p).κ = p.κ := by rfl
@[simp] lemma bifParams_γ (p : ModelParams) : (bifParams p).γ = p.γ := by rfl
@[simp] lemma bifParams_μ (p : ModelParams) : (bifParams p).μ = p.μ := by rfl
@[simp] lemma bifParams_ν (p : ModelParams) : (bifParams p).ν = p.ν := by rfl
@[simp] lemma bifParams_δ (p : ModelParams) : (bifParams p).δ = p.δ := by rfl
@[simp] lemma bifParams_σ (p : ModelParams) : (bifParams p).σ = p.σ := by rfl
@[simp] lemma bifParams_ΛN (p : ModelParams) : (bifParams p).ΛN = p.ΛN := by rfl
@[simp] lemma bifParams_ΛM (p : ModelParams) : (bifParams p).ΛM = p.ΛM := by rfl
lemma bifParams_γbar (p : ModelParams) : (bifParams p).γbar = p.γbar := by rfl
lemma bifParams_νbar (p : ModelParams) : (bifParams p).νbar = p.νbar := by rfl
lemma bifParams_δbar (p : ModelParams) : (bifParams p).δbar = p.δbar := by rfl
@[simp] lemma bifParams_dfeS (p : ModelParams) : (bifParams p).dfeS = p.dfeS := by rfl
@[simp] lemma bifParams_dfeU (p : ModelParams) : (bifParams p).dfeU = p.dfeU := by rfl
@[simp] lemma bifParams_dfe (p : ModelParams) : (bifParams p).dfe = p.dfe := by rfl
@[simp] lemma alphaStar_bifParams (p : ModelParams) :
    alphaStar (bifParams p) = alphaStar p := by rfl

/-- At `α = alphaStar p`, the basic reproduction number equals `1`. -/
theorem R0_bifParams (p : ModelParams) : (bifParams p).R0 = 1 := by
  rw [(bifParams p).R0_eq_one_iff]
  simp only [bifParams_α, bifParams_β, bifParams_κ, bifParams_γbar, alphaStar_def]
  exact div_mul_cancel₀ _ p.β_pos.ne'

/-- Right nullvector $\mathbf{w} = (\omega_1, \dots, \omega_{14})$ of $\mathcal{J}|_{E_0}$
at $\alpha = \alpha^*$, parameterized by $\omega_2, \omega_3$ (`\eqref{E:rvec}`). -/
noncomputable def bifRightVec (p : ModelParams) (ω₂ ω₃ : ℝ) : DengueState :=
  let astar := alphaStar p
  let w1 := -(p.γbar / p.μ) * (ω₂ + ω₃)
  let w4 := (p.γ / p.νbar) * ω₂
  let w5 := (p.γ / p.νbar) * ω₃
  let w6 := (p.ν * p.γ / (p.μ * p.νbar)) * ω₂
  let w7 := (p.ν * p.γ / (p.μ * p.νbar)) * ω₃
  let w11 := -(p.γbar * p.dfeU / (astar * p.dfeS)) * (ω₂ + ω₃)
  let w12 := (p.γbar * p.dfeU / (astar * p.dfeS)) * ω₂
  let w13 := (p.γbar * p.dfeU / (astar * p.dfeS)) * ω₃
  stateVec w1 ω₂ ω₃ w4 w5 w6 w7 0 0 0 w11 w12 w13 0

@[simp] lemma bifRightVec_0 (p : ModelParams) (ω₂ ω₃ : ℝ) :
    bifRightVec p ω₂ ω₃ 0 = -(p.γbar / p.μ) * (ω₂ + ω₃) := by rfl
@[simp] lemma bifRightVec_1 (p : ModelParams) (ω₂ ω₃ : ℝ) :
    bifRightVec p ω₂ ω₃ 1 = ω₂ := by rfl
@[simp] lemma bifRightVec_2 (p : ModelParams) (ω₂ ω₃ : ℝ) :
    bifRightVec p ω₂ ω₃ 2 = ω₃ := by rfl
@[simp] lemma bifRightVec_3 (p : ModelParams) (ω₂ ω₃ : ℝ) :
    bifRightVec p ω₂ ω₃ 3 = (p.γ / p.νbar) * ω₂ := by rfl
@[simp] lemma bifRightVec_4 (p : ModelParams) (ω₂ ω₃ : ℝ) :
    bifRightVec p ω₂ ω₃ 4 = (p.γ / p.νbar) * ω₃ := by rfl
@[simp] lemma bifRightVec_5 (p : ModelParams) (ω₂ ω₃ : ℝ) :
    bifRightVec p ω₂ ω₃ 5 = (p.ν * p.γ / (p.μ * p.νbar)) * ω₂ := by rfl
@[simp] lemma bifRightVec_6 (p : ModelParams) (ω₂ ω₃ : ℝ) :
    bifRightVec p ω₂ ω₃ 6 = (p.ν * p.γ / (p.μ * p.νbar)) * ω₃ := by rfl
@[simp] lemma bifRightVec_7 (p : ModelParams) (ω₂ ω₃ : ℝ) :
    bifRightVec p ω₂ ω₃ 7 = 0 := by rfl
@[simp] lemma bifRightVec_8 (p : ModelParams) (ω₂ ω₃ : ℝ) :
    bifRightVec p ω₂ ω₃ 8 = 0 := by rfl
@[simp] lemma bifRightVec_9 (p : ModelParams) (ω₂ ω₃ : ℝ) :
    bifRightVec p ω₂ ω₃ 9 = 0 := by rfl
@[simp] lemma bifRightVec_10 (p : ModelParams) (ω₂ ω₃ : ℝ) :
    bifRightVec p ω₂ ω₃ 10 =
      -(p.γbar * p.dfeU / (alphaStar p * p.dfeS)) * (ω₂ + ω₃) := by rfl
@[simp] lemma bifRightVec_11 (p : ModelParams) (ω₂ ω₃ : ℝ) :
    bifRightVec p ω₂ ω₃ 11 =
      (p.γbar * p.dfeU / (alphaStar p * p.dfeS)) * ω₂ := by rfl
@[simp] lemma bifRightVec_12 (p : ModelParams) (ω₂ ω₃ : ℝ) :
    bifRightVec p ω₂ ω₃ 12 =
      (p.γbar * p.dfeU / (alphaStar p * p.dfeS)) * ω₃ := by rfl
@[simp] lemma bifRightVec_13 (p : ModelParams) (ω₂ ω₃ : ℝ) :
    bifRightVec p ω₂ ω₃ 13 = 0 := by rfl

/-- Left nullvector $\mathbf{v} = (v_1, \dots, v_{14})$ of $\mathcal{J}|_{E_0}$
at $\alpha = \alpha^*$, parameterized by $v_2, v_3$ (`\eqref{E:lvec}`). -/
noncomputable def bifLeftVec (p : ModelParams) (v₂ v₃ : ℝ) : DengueState :=
  let astar := alphaStar p
  let v8 := (p.γbar / p.δbar) * v₃
  let v9 := (p.γbar / p.δbar) * v₂
  let v12 := (astar * p.dfeS / (p.κ * p.dfeU)) * v₂
  let v13 := (astar * p.dfeS / (p.κ * p.dfeU)) * v₃
  let v14 := (astar * p.dfeS / (p.κ * p.dfeU)) * (v₂ + v₃)
  stateVec 0 v₂ v₃ 0 0 0 0 v8 v9 0 0 v12 v13 v14

@[simp] lemma bifLeftVec_0 (p : ModelParams) (v₂ v₃ : ℝ) :
    bifLeftVec p v₂ v₃ 0 = 0 := by rfl
@[simp] lemma bifLeftVec_1 (p : ModelParams) (v₂ v₃ : ℝ) :
    bifLeftVec p v₂ v₃ 1 = v₂ := by rfl
@[simp] lemma bifLeftVec_2 (p : ModelParams) (v₂ v₃ : ℝ) :
    bifLeftVec p v₂ v₃ 2 = v₃ := by rfl
@[simp] lemma bifLeftVec_3 (p : ModelParams) (v₂ v₃ : ℝ) :
    bifLeftVec p v₂ v₃ 3 = 0 := by rfl
@[simp] lemma bifLeftVec_4 (p : ModelParams) (v₂ v₃ : ℝ) :
    bifLeftVec p v₂ v₃ 4 = 0 := by rfl
@[simp] lemma bifLeftVec_5 (p : ModelParams) (v₂ v₃ : ℝ) :
    bifLeftVec p v₂ v₃ 5 = 0 := by rfl
@[simp] lemma bifLeftVec_6 (p : ModelParams) (v₂ v₃ : ℝ) :
    bifLeftVec p v₂ v₃ 6 = 0 := by rfl
@[simp] lemma bifLeftVec_7 (p : ModelParams) (v₂ v₃ : ℝ) :
    bifLeftVec p v₂ v₃ 7 = (p.γbar / p.δbar) * v₃ := by rfl
@[simp] lemma bifLeftVec_8 (p : ModelParams) (v₂ v₃ : ℝ) :
    bifLeftVec p v₂ v₃ 8 = (p.γbar / p.δbar) * v₂ := by rfl
@[simp] lemma bifLeftVec_9 (p : ModelParams) (v₂ v₃ : ℝ) :
    bifLeftVec p v₂ v₃ 9 = 0 := by rfl
@[simp] lemma bifLeftVec_10 (p : ModelParams) (v₂ v₃ : ℝ) :
    bifLeftVec p v₂ v₃ 10 = 0 := by rfl
@[simp] lemma bifLeftVec_11 (p : ModelParams) (v₂ v₃ : ℝ) :
    bifLeftVec p v₂ v₃ 11 = (alphaStar p * p.dfeS / (p.κ * p.dfeU)) * v₂ := by rfl
@[simp] lemma bifLeftVec_12 (p : ModelParams) (v₂ v₃ : ℝ) :
    bifLeftVec p v₂ v₃ 12 = (alphaStar p * p.dfeS / (p.κ * p.dfeU)) * v₃ := by rfl
@[simp] lemma bifLeftVec_13 (p : ModelParams) (v₂ v₃ : ℝ) :
    bifLeftVec p v₂ v₃ 13 = (alphaStar p * p.dfeS / (p.κ * p.dfeU)) * (v₂ + v₃) := by rfl

/-- Explicit 14-term expansion of `∑ j : Fin 14, f j`. -/
lemma sum_fin_fourteen (f : Fin 14 → ℝ) :
    (∑ j : Fin 14, f j) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 +
      f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  rw [Finset.sum_eq_multiset_sum]
  have hu : (Finset.univ : Finset (Fin 14)).val =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} := rfl
  rw [hu]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton]
  ring

/-- Coordinate expansion of the Euclidean inner product on `DengueState`. -/
lemma inner_dengueState (x y : DengueState) :
    inner ℝ x y = ∑ i : Fin 14, x i * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact mul_comm _ _

/-- `bifRightVec p ω₂ ω₃` preserves total human population (`humanPop w = 0`). -/
@[simp]
lemma humanPop_bifRightVec (p : ModelParams) (ω₂ ω₃ : ℝ) :
    humanPop (bifRightVec p ω₂ ω₃) = 0 := by
  have hμ := p.μ_pos.ne'
  have hνb : p.ν + p.μ ≠ 0 := by rw [← p.νbar_def]; exact p.νbar_pos.ne'
  simp only [humanPop_def, bifRightVec_0, bifRightVec_1, bifRightVec_2, bifRightVec_3,
    bifRightVec_4, bifRightVec_5, bifRightVec_6, bifRightVec_7, bifRightVec_8, bifRightVec_9]
  rw [p.γbar_def, p.νbar_def]
  field_simp [hμ, hνb]
  ring

/-- `bifRightVec p ω₂ ω₃` preserves total vector population (`vectorPop w = 0`). -/
@[simp]
lemma vectorPop_bifRightVec (p : ModelParams) (ω₂ ω₃ : ℝ) :
    vectorPop (bifRightVec p ω₂ ω₃) = 0 := by
  simp only [vectorPop_def, bifRightVec_10, bifRightVec_11, bifRightVec_12, bifRightVec_13]
  ring

/-- Action of `dfeJacobian (p.withAlpha α hα)` on `bifRightVec p ω₂ ω₃` for any `α > 0`. -/
lemma dfeJacobian_withAlpha_mulVec_bifRightVec (p : ModelParams) {α : ℝ} (hα : 0 < α)
    (ω₂ ω₃ : ℝ) :
    (dfeJacobian (p.withAlpha α hα)).mulVec (bifRightVec p ω₂ ω₃).ofLp =
      (stateVec (-(α - alphaStar p) * (p.γbar / alphaStar p) * (ω₂ + ω₃))
        ((α - alphaStar p) * (p.γbar / alphaStar p) * ω₂)
        ((α - alphaStar p) * (p.γbar / alphaStar p) * ω₃)
        0 0 0 0 0 0 0 0 0 0 0).ofLp := by
  have hμ := p.μ_pos.ne'
  have hκ := p.κ_pos.ne'
  have hβ := p.β_pos.ne'
  have hγb : p.γ + p.μ ≠ 0 := by rw [← p.γbar_def]; exact p.γbar_pos.ne'
  have hνb : p.ν + p.μ ≠ 0 := by rw [← p.νbar_def]; exact p.νbar_pos.ne'
  have hS := p.dfeS_pos.ne'
  have hU := p.dfeU_pos.ne'
  ext i
  change (∑ j : Fin 14, dfeJacobian (p.withAlpha α hα) i j * bifRightVec p ω₂ ω₃ j) =
    stateVec (-(α - alphaStar p) * (p.γbar / alphaStar p) * (ω₂ + ω₃))
      ((α - alphaStar p) * (p.γbar / alphaStar p) * ω₂)
      ((α - alphaStar p) * (p.γbar / alphaStar p) * ω₃)
      0 0 0 0 0 0 0 0 0 0 0 i
  rw [sum_fin_fourteen]
  fin_cases i <;>
    (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      stateVec_0, stateVec_1, stateVec_2, stateVec_3, stateVec_4, stateVec_5, stateVec_6,
      stateVec_7, stateVec_8, stateVec_9, stateVec_10, stateVec_11, stateVec_12, stateVec_13,
      dfeJacobian_apply, dfeJacobianRow_0, dfeJacobianRow_1, dfeJacobianRow_2,
      dfeJacobianRow_3, dfeJacobianRow_4, dfeJacobianRow_5, dfeJacobianRow_6,
      dfeJacobianRow_7, dfeJacobianRow_8, dfeJacobianRow_9, dfeJacobianRow_10,
      dfeJacobianRow_11, dfeJacobianRow_12, dfeJacobianRow_13,
      Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ModelParams.withAlpha_μ, ModelParams.withAlpha_α,
      ModelParams.withAlpha_γ, ModelParams.withAlpha_ν, ModelParams.withAlpha_δ,
      ModelParams.withAlpha_β, ModelParams.withAlpha_κ, ModelParams.withAlpha_dfeS,
      ModelParams.withAlpha_dfeU, bifRightVec_0, bifRightVec_1,
      bifRightVec_2, bifRightVec_3, bifRightVec_4, bifRightVec_5, bifRightVec_6,
      bifRightVec_7, bifRightVec_8, bifRightVec_9, bifRightVec_10, bifRightVec_11,
      bifRightVec_12, bifRightVec_13, ModelParams.γbar_def, ModelParams.νbar_def,
      ModelParams.δbar_def, alphaStar_def];
     field_simp [hμ, hκ, hβ, hγb, hνb, hS, hU]; ring)

/-- `bifRightVec p ω₂ ω₃` lies in the right kernel of `dfeJacobian (bifParams p)`. -/
theorem dfeJacobian_mulVec_bifRightVec (p : ModelParams) (ω₂ ω₃ : ℝ) :
    (dfeJacobian (bifParams p)).mulVec (bifRightVec p ω₂ ω₃).ofLp = 0 := by
  rw [bifParams_def, dfeJacobian_withAlpha_mulVec_bifRightVec]
  ext i
  fin_cases i <;> simp

/-- `bifRightVec p ω₂ ω₃` lies in the kernel of `genericJacobianCLM (bifParams p) p.dfe`. -/
theorem genericJacobianCLM_dfe_bifRightVec (p : ModelParams) (ω₂ ω₃ : ℝ) :
    genericJacobianCLM (bifParams p) p.dfe (bifRightVec p ω₂ ω₃) = 0 := by
  have hmul := dfeJacobian_mulVec_bifRightVec p ω₂ ω₃
  ext i
  have hcoord : (∑ j : Fin 14, dfeJacobian (bifParams p) i j * bifRightVec p ω₂ ω₃ j) = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hmul i
  rw [genericJacobianCLM_def, matrixToCLM_apply_coord]
  have hJ : genericJacobian (bifParams p) p.dfe = dfeJacobian (bifParams p) := by
    simpa using genericJacobian_dfe (bifParams p)
  rw [hJ, hcoord]
  rfl

/-- `bifLeftVec p v₂ v₃` lies in the left kernel of `dfeJacobian (bifParams p)`. -/
theorem dfeJacobian_transpose_mulVec_bifLeftVec (p : ModelParams) (v₂ v₃ : ℝ) :
    ((dfeJacobian (bifParams p))ᵀ).mulVec (bifLeftVec p v₂ v₃).ofLp = 0 := by
  have hκ := p.κ_pos.ne'
  have hβ := p.β_pos.ne'
  have hγb : p.γ + p.μ ≠ 0 := by rw [← p.γbar_def]; exact p.γbar_pos.ne'
  have hδb : p.γ + p.μ + p.δ ≠ 0 := by rw [← p.δbar_def]; exact p.δbar_pos.ne'
  have hS := p.dfeS_pos.ne'
  have hU := p.dfeU_pos.ne'
  ext i
  change (∑ j : Fin 14, dfeJacobian (bifParams p) j i * bifLeftVec p v₂ v₃ j) = 0
  rw [sum_fin_fourteen]
  fin_cases i <;>
    (simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      dfeJacobian_apply, dfeJacobianRow_0, dfeJacobianRow_1, dfeJacobianRow_2,
      dfeJacobianRow_3, dfeJacobianRow_4, dfeJacobianRow_5, dfeJacobianRow_6,
      dfeJacobianRow_7, dfeJacobianRow_8, dfeJacobianRow_9, dfeJacobianRow_10,
      dfeJacobianRow_11, dfeJacobianRow_12, dfeJacobianRow_13,
      Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, bifParams_μ, bifParams_α, bifParams_γ, bifParams_ν, bifParams_δ,
      bifParams_β, bifParams_κ, bifParams_dfeS, bifParams_dfeU, bifLeftVec_0, bifLeftVec_1,
      bifLeftVec_2, bifLeftVec_3, bifLeftVec_4, bifLeftVec_5, bifLeftVec_6,
      bifLeftVec_7, bifLeftVec_8, bifLeftVec_9, bifLeftVec_10, bifLeftVec_11,
      bifLeftVec_12, bifLeftVec_13, ModelParams.γbar_def, ModelParams.νbar_def,
      ModelParams.δbar_def, alphaStar_def];
     field_simp [hκ, hβ, hγb, hδb, hS, hU]; ring)

/-- Inner-product pairing $\mathbf{w} \cdot \mathbf{v} = \left(1 + \frac{\bar{\gamma}}{\kappa}
\right) (v_2 \omega_2 + v_3 \omega_3)$ (`twostrainbg.tex`, line 700). -/
theorem inner_bifLeftVec_bifRightVec (p : ModelParams) (ω₂ ω₃ v₂ v₃ : ℝ) :
    inner ℝ (bifLeftVec p v₂ v₃) (bifRightVec p ω₂ ω₃) =
      (1 + p.γbar / p.κ) * (v₂ * ω₂ + v₃ * ω₃) := by
  have hκ := p.κ_pos.ne'
  have hS := p.dfeS_pos.ne'
  have hU := p.dfeU_pos.ne'
  have ha := (alphaStar_pos p).ne'
  rw [inner_dengueState, sum_fin_fourteen]
  simp only [bifLeftVec_0, bifLeftVec_1, bifLeftVec_2, bifLeftVec_3, bifLeftVec_4,
    bifLeftVec_5, bifLeftVec_6, bifLeftVec_7, bifLeftVec_8, bifLeftVec_9,
    bifLeftVec_10, bifLeftVec_11, bifLeftVec_12, bifLeftVec_13,
    bifRightVec_0, bifRightVec_1, bifRightVec_2, bifRightVec_3, bifRightVec_4,
    bifRightVec_5, bifRightVec_6, bifRightVec_7, bifRightVec_8, bifRightVec_9,
    bifRightVec_10, bifRightVec_11, bifRightVec_12, bifRightVec_13]
  field_simp [hκ, hS, hU, ha]
  ring

/-- Positivity of $\mathbf{w} \cdot \mathbf{v}$ when $\omega_2, \omega_3, v_2, v_3 > 0$. -/
lemma inner_bifLeftVec_bifRightVec_pos (p : ModelParams) {ω₂ ω₃ v₂ v₃ : ℝ}
    (hω₂ : 0 < ω₂) (hω₃ : 0 < ω₃) (hv₂ : 0 < v₂) (hv₃ : 0 < v₃) :
    0 < inner ℝ (bifLeftVec p v₂ v₃) (bifRightVec p ω₂ ω₃) := by
  rw [inner_bifLeftVec_bifRightVec]
  have h1 := p.γbar_pos; have h2 := p.κ_pos
  positivity

end Papers.arxiv_2601_07403
