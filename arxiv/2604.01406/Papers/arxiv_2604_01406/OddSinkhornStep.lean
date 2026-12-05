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

public import Papers.arxiv_2604_01406.FutureConditional

/-!
# Backward-Recursive Odd Sinkhorn Step and Variance-Form Equivalence

This module formalizes the backward-recursive parameter updates (`eqn: odd sinkhorn` in
Theorem 1), the variance-form equivalence (`oddSinkhorn_eq_variance_form`), and the causal
left-coupling feasibility (`oddSinkhornMeasure_mem_causalLeftCouplings`) from Section 3 of
Daran Xu and Amirhossein Taghvaei, *"Causal Optimal Coupling for Gaussian Input-Output
Distributional Data"* (`arXiv:2604.01406v1`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2604_01406

/-! ### 3. Theorem 1 (`theorem: primal odd`) — Explicit odd Sinkhorn iteration -/

section OddSinkhorn

/-- Precision increment $\lambda^\psi_t := \delta_t^\top
(\Sigma^\gamma_{z_{t+1:T}\mid z_{1:t}})^{-1} \delta_t$ at step `t` of the odd Sinkhorn
iteration. -/
@[expose] noncomputable def oddPrecIncrement {T : ℕ} {t : Fin T}
    (fcγ fcπ : FutureCondGaussian T (t.val + 1) t.isLt) : ℝ :=
  let δ := fcπ.gainYLast - fcγ.gainYLast
  (δᵀ * fcγ.cov⁻¹ * δ) () ()

/-- Definitional unfolding of `oddPrecIncrement`. -/
theorem oddPrecIncrement_def {T : ℕ} {t : Fin T}
    (fcγ fcπ : FutureCondGaussian T (t.val + 1) t.isLt) :
    oddPrecIncrement fcγ fcπ =
      let δ := fcπ.gainYLast - fcγ.gainYLast
      (δᵀ * fcγ.cov⁻¹ * δ) () () := rfl

private lemma oddPrecIncrement_nonneg {T : ℕ} {t : Fin T}
    (fcγ fcπ : FutureCondGaussian T (t.val + 1) t.isLt) :
    0 ≤ oddPrecIncrement fcγ fcπ := by
  let δ := fcπ.gainYLast - fcγ.gainYLast
  let v : FutureIdx T (t.val + 1) → ℝ := fun r ↦ δ r ()
  have hquad : oddPrecIncrement fcγ fcπ = star v ⬝ᵥ fcγ.cov⁻¹.mulVec v := by
    simp only [oddPrecIncrement, δ, v, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, star_trivial, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hquad]; exact fcγ.cov_posDef.inv.posSemidef.dotProduct_mulVec_nonneg v

private lemma oddPrecIncrement_pos_of_ne {T : ℕ} {t : Fin T}
    (fcγ fcπ : FutureCondGaussian T (t.val + 1) t.isLt)
    (hne : fcπ.gainYLast - fcγ.gainYLast ≠ 0) :
    0 < oddPrecIncrement fcγ fcπ := by
  let δ := fcπ.gainYLast - fcγ.gainYLast
  let v : FutureIdx T (t.val + 1) → ℝ := fun r ↦ δ r ()
  have hv : v ≠ 0 := by intro h0; apply hne; ext r u; exact congrFun h0 r
  have hquad : oddPrecIncrement fcγ fcπ = star v ⬝ᵥ fcγ.cov⁻¹.mulVec v := by
    simp only [oddPrecIncrement, δ, v, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, star_trivial, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hquad]; exact fcγ.cov_posDef.inv.dotProduct_mulVec_pos hv

/-- Shrinkage weight $\alpha_t := (1 + \Sigma^\gamma_{y_t\mid \tilde{z}_{1:t-1}}
\lambda^\psi_t)^{-1} \in (0, 1]$ at step `t` of the odd Sinkhorn iteration. -/
@[expose] noncomputable def oddShrinkage {T : ℕ} (pγ : TemporalJointGaussian T) {t : Fin T}
    (fcγ fcπ : FutureCondGaussian T (t.val + 1) t.isLt) : ℝ :=
  (1 + pγ.varY t * oddPrecIncrement fcγ fcπ)⁻¹

/-- Definitional unfolding of `oddShrinkage`. -/
theorem oddShrinkage_def {T : ℕ} (pγ : TemporalJointGaussian T) {t : Fin T}
    (fcγ fcπ : FutureCondGaussian T (t.val + 1) t.isLt) :
    oddShrinkage pγ fcγ fcπ = (1 + pγ.varY t * oddPrecIncrement fcγ fcπ)⁻¹ := rfl

lemma oddShrinkage_pos {T : ℕ} (pγ : TemporalJointGaussian T) {t : Fin T}
    (fcγ fcπ : FutureCondGaussian T (t.val + 1) t.isLt) :
    0 < oddShrinkage pγ fcγ fcπ :=
  inv_pos.mpr (by have := mul_nonneg (pγ.varY_pos t).le (oddPrecIncrement_nonneg fcγ fcπ); linarith)

/-- Updated conditional variance $\Sigma^{\gamma^\star}_{y_t \mid z_{1:t-1}, u_t}$ at step $t$. -/
@[expose] noncomputable def oddStepVarY {T : ℕ} (pγ : TemporalJointGaussian T) {t : Fin T}
    (fcγ fcπ : FutureCondGaussian T (t.val + 1) t.isLt) : ℝ :=
  oddShrinkage pγ fcγ fcπ * pγ.varY t

/-- Definitional unfolding of `oddStepVarY`. -/
theorem oddStepVarY_def {T : ℕ} (pγ : TemporalJointGaussian T) {t : Fin T}
    (fcγ fcπ : FutureCondGaussian T (t.val + 1) t.isLt) :
    oddStepVarY pγ fcγ fcπ = oddShrinkage pγ fcγ fcπ * pγ.varY t := rfl

lemma oddStepVarY_pos {T : ℕ} (pγ : TemporalJointGaussian T) {t : Fin T}
    (fcγ fcπ : FutureCondGaussian T (t.val + 1) t.isLt) :
    0 < oddStepVarY pγ fcγ fcπ :=
  mul_pos (oddShrinkage_pos pγ fcγ fcπ) (pγ.varY_pos t)

/-- Updated output feedback gain $K^{\gamma^\star}_{y_t \mid y_{1:t-1}}$ at step $t$. -/
@[expose] noncomputable def oddStepGainYY {T : ℕ} (pγ : TemporalJointGaussian T) {t : Fin T}
    (fcγ fcπ : FutureCondGaussian T (t.val + 1) t.isLt) : Fin t.val → ℝ :=
  let α := oddShrinkage pγ fcγ fcπ; let vNew := oddStepVarY pγ fcγ fcπ
  let δ := fcπ.gainYLast - fcγ.gainYLast; let Δy := fcπ.gainYPrev - fcγ.gainYPrev
  fun j ↦ α * pγ.gainYY t j - vNew * (δᵀ * fcγ.cov⁻¹ * Δy) () j

/-- Definitional unfolding of `oddStepGainYY`. -/
theorem oddStepGainYY_def {T : ℕ} (pγ : TemporalJointGaussian T) {t : Fin T}
    (fcγ fcπ : FutureCondGaussian T (t.val + 1) t.isLt) :
    oddStepGainYY pγ fcγ fcπ =
      let α := oddShrinkage pγ fcγ fcπ; let vNew := oddStepVarY pγ fcγ fcπ
      let δ := fcπ.gainYLast - fcγ.gainYLast; let Δy := fcπ.gainYPrev - fcγ.gainYPrev
      fun j ↦ α * pγ.gainYY t j - vNew * (δᵀ * fcγ.cov⁻¹ * Δy) () j := rfl

/-- Updated input gain $K^{\gamma^\star}_{y_t \mid u_{1:t}}$ at step $t$. -/
@[expose] noncomputable def oddStepGainYU {T : ℕ} (pγ : TemporalJointGaussian T) {t : Fin T}
    (fcγ fcπ : FutureCondGaussian T (t.val + 1) t.isLt) : Fin (t.val + 1) → ℝ :=
  let α := oddShrinkage pγ fcγ fcπ; let vNew := oddStepVarY pγ fcγ fcπ
  let δ := fcπ.gainYLast - fcγ.gainYLast; let Δu := fcπ.gainU - fcγ.gainU
  fun i ↦ α * pγ.gainYU t i - vNew * (δᵀ * fcγ.cov⁻¹ * Δu) () i

/-- Definitional unfolding of `oddStepGainYU`. -/
theorem oddStepGainYU_def {T : ℕ} (pγ : TemporalJointGaussian T) {t : Fin T}
    (fcγ fcπ : FutureCondGaussian T (t.val + 1) t.isLt) :
    oddStepGainYU pγ fcγ fcπ =
      let α := oddShrinkage pγ fcγ fcπ; let vNew := oddStepVarY pγ fcγ fcπ
      let δ := fcπ.gainYLast - fcγ.gainYLast; let Δu := fcπ.gainU - fcγ.gainU
      fun i ↦ α * pγ.gainYU t i - vNew * (δᵀ * fcγ.cov⁻¹ * Δu) () i := rfl

/-- Updated conditional offset $m^{\gamma^\star}_{y_t \mid z_{1:t-1}, u_t}$ at step $t$. -/
@[expose] noncomputable def oddStepOffsetY {T : ℕ} (pγ : TemporalJointGaussian T) {t : Fin T}
    (fcγ fcπ : FutureCondGaussian T (t.val + 1) t.isLt) : ℝ :=
  let α := oddShrinkage pγ fcγ fcπ; let vNew := oddStepVarY pγ fcγ fcπ
  let δ := fcπ.gainYLast - fcγ.gainYLast; let Δm := fcπ.offset - fcγ.offset
  α * pγ.offsetY t - vNew * ((δᵀ * fcγ.cov⁻¹).toEuclideanLin Δm) ()

/-- Definitional unfolding of `oddStepOffsetY`. -/
theorem oddStepOffsetY_def {T : ℕ} (pγ : TemporalJointGaussian T) {t : Fin T}
    (fcγ fcπ : FutureCondGaussian T (t.val + 1) t.isLt) :
    oddStepOffsetY pγ fcγ fcπ =
      let α := oddShrinkage pγ fcγ fcπ; let vNew := oddStepVarY pγ fcγ fcπ
      let δ := fcπ.gainYLast - fcγ.gainYLast; let Δm := fcπ.offset - fcγ.offset
      α * pγ.offsetY t - vNew * ((δᵀ * fcγ.cov⁻¹).toEuclideanLin Δm) () := rfl

/-- **Variance-form equivalence for the odd Sinkhorn step**: whenever
$\delta_t = K^\pi_{z_{t+1:T}\mid y_t} - K^\gamma_{z_{t+1:T}\mid y_t} \ne 0$, setting
$\Sigma^\psi_{y_t\mid \tilde{z}_{1:t-1}} =
(\delta_t^\top (\Sigma^\gamma_{z_{t+1:T}\mid z_{1:t}})^{-1}
\delta_t)^{-1} > 0$ expresses the odd Sinkhorn update in the convex-combination variance form. -/
theorem oddSinkhorn_eq_variance_form {T : ℕ} (pγ : TemporalJointGaussian T) {t : Fin T}
    (fcγ fcπ : FutureCondGaussian T (t.val + 1) t.isLt)
    (hne : fcπ.gainYLast - fcγ.gainYLast ≠ 0) :
    let δ := fcπ.gainYLast - fcγ.gainYLast
    let Δy := fcπ.gainYPrev - fcγ.gainYPrev
    let Δu := fcπ.gainU - fcγ.gainU
    let Δm := fcπ.offset - fcγ.offset
    let varψ := (oddPrecIncrement fcγ fcπ)⁻¹
    let α := varψ / (pγ.varY t + varψ)
    let Kψ_yy : Fin t.val → ℝ := fun j ↦ -varψ * (δᵀ * fcγ.cov⁻¹ * Δy) () j
    let Kψ_yu : Fin (t.val + 1) → ℝ := fun i ↦ -varψ * (δᵀ * fcγ.cov⁻¹ * Δu) () i
    let mψ_y : ℝ := -varψ * ((δᵀ * fcγ.cov⁻¹).toEuclideanLin Δm) ()
    oddShrinkage pγ fcγ fcπ = α ∧
      oddStepVarY pγ fcγ fcπ = α * pγ.varY t ∧
      oddStepGainYY pγ fcγ fcπ = (fun j ↦ α * pγ.gainYY t j + (1 - α) * Kψ_yy j) ∧
      oddStepGainYU pγ fcγ fcπ = (fun i ↦ α * pγ.gainYU t i + (1 - α) * Kψ_yu i) ∧
      oddStepOffsetY pγ fcγ fcπ = α * pγ.offsetY t + (1 - α) * mψ_y := by
  intro δ Δy Δu Δm varψ α Kψ_yy Kψ_yu mψ_y
  have hlam := oddPrecIncrement_pos_of_ne fcγ fcπ hne
  have hvar := pγ.varY_pos t
  have hden : pγ.varY t + varψ ≠ 0 := by have : 0 < varψ := inv_pos.mpr hlam; linarith
  have hden' : varψ + pγ.varY t ≠ 0 := by rw [add_comm]; exact hden
  have hα : oddShrinkage pγ fcγ fcπ = α := by
    dsimp only [oddShrinkage, α, varψ]; field_simp [hlam.ne', hden]; ring
  refine ⟨hα, by simp [oddStepVarY, hα], ?_, ?_, ?_⟩
  · ext j; dsimp only [oddStepGainYY, oddStepVarY, oddShrinkage, α, varψ, Kψ_yy]
    field_simp [hlam.ne', hden, hden']; ring
  · ext i; dsimp only [oddStepGainYU, oddStepVarY, oddShrinkage, α, varψ, Kψ_yu]
    field_simp [hlam.ne', hden, hden']; ring
  · dsimp only [oddStepOffsetY, oddStepVarY, oddShrinkage, α, varψ, mψ_y]
    field_simp [hlam.ne', hden, hden']; ring

/-- Backward recursion constructing the intermediate `TemporalJointGaussian T` parameters after
updating steps $T-r+1, \dots, T$ in the odd Sinkhorn projection. -/
@[expose] noncomputable def oddSinkhornRec {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (r : ℕ) (hr : r ≤ T) : TemporalJointGaussian T :=
  match r with
  | 0 =>
    let pμ := marginalCondOfGaussian mμ hSμ
    let pγ := temporalJointOfGaussian mγ hSγ
    { gainUU := pμ.gain, gainUY := 0, offsetU := pμ.offset, varU := pμ.condVar,
      varU_pos := pμ.condVar_pos, gainYU := pγ.gainYU, gainYY := pγ.gainYY,
      offsetY := pγ.offsetY, varY := pγ.varY, varY_pos := pγ.varY_pos }
  | r + 1 =>
    let prev := oddSinkhornRec mμ hSμ mγ hSγ r (Nat.le_of_succ_le hr)
    let t : Fin T := ⟨T - (r + 1), by omega⟩
    let gPrev := gaussianOfTemporalJoint prev
    let fcπ := futureCondOfGaussian gPrev.1 gPrev.2.2 (t.val + 1) t.isLt
    let fcγ := futureCondOfGaussian mγ hSγ (t.val + 1) t.isLt
    let pγ := temporalJointOfGaussian mγ hSγ
    { gainUU := prev.gainUU, gainUY := prev.gainUY, offsetU := prev.offsetU, varU := prev.varU,
      varU_pos := prev.varU_pos,
      gainYU := fun s ↦ if hs : s = t then hs ▸ oddStepGainYU pγ fcγ fcπ else prev.gainYU s,
      gainYY := fun s ↦ if hs : s = t then hs ▸ oddStepGainYY pγ fcγ fcπ else prev.gainYY s,
      offsetY := fun s ↦ if s = t then oddStepOffsetY pγ fcγ fcπ else prev.offsetY s,
      varY := fun s ↦ if s = t then oddStepVarY pγ fcγ fcπ else prev.varY s,
      varY_pos := fun s ↦ by
        split_ifs
        · exact oddStepVarY_pos _ _ _
        · exact prev.varY_pos s }
termination_by r

/-- Step unfolding of `oddSinkhornRec` at `r + 1`. -/
theorem oddSinkhornRec_succ {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (r : ℕ) (hr : r + 1 ≤ T) :
    oddSinkhornRec mμ hSμ mγ hSγ (r + 1) hr =
      let prev := oddSinkhornRec mμ hSμ mγ hSγ r (Nat.le_of_succ_le hr)
      let t : Fin T := ⟨T - (r + 1), by omega⟩
      let gPrev := gaussianOfTemporalJoint prev
      let fcπ := futureCondOfGaussian gPrev.1 gPrev.2.2 (t.val + 1) t.isLt
      let fcγ := futureCondOfGaussian mγ hSγ (t.val + 1) t.isLt
      let pγ := temporalJointOfGaussian mγ hSγ
      { gainUU := prev.gainUU, gainUY := prev.gainUY, offsetU := prev.offsetU, varU := prev.varU,
        varU_pos := prev.varU_pos,
        gainYU := fun s ↦ if hs : s = t then hs ▸ oddStepGainYU pγ fcγ fcπ else prev.gainYU s,
        gainYY := fun s ↦ if hs : s = t then hs ▸ oddStepGainYY pγ fcγ fcπ else prev.gainYY s,
        offsetY := fun s ↦ if s = t then oddStepOffsetY pγ fcγ fcπ else prev.offsetY s,
        varY := fun s ↦ if s = t then oddStepVarY pγ fcγ fcπ else prev.varY s,
        varY_pos := fun s ↦ by
          split_ifs
          · exact oddStepVarY_pos _ _ _
          · exact prev.varY_pos s } := by
  simp only [oddSinkhornRec]

/-- Backward-recursive `TemporalJointGaussian T` parameters of the odd Sinkhorn projection of
`γ = N(mγ, Sγ)` onto $\Pi_c(\mu, *)$ with $\mu = \mathcal{N}(m^\mu, \Sigma^\mu)$. -/
noncomputable def oddSinkhornParams {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) : TemporalJointGaussian T :=
  oddSinkhornRec mμ hSμ mγ hSγ T le_rfl

/-- The explicit joint Gaussian measure solving the odd Sinkhorn projection step
$\argmin_{\pi' \in \Pi_c(\mu, *)} D_{\mathrm{KL}}(\pi', \gamma)$. -/
@[expose] noncomputable def oddSinkhornMeasure {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) : Measure (JointPathSpace T) :=
  let gStar := gaussianOfTemporalJoint (oddSinkhornParams mμ hSμ mγ hSγ)
  jointGaussianMeasure gStar.1 gStar.2.1

/-- Definitional unfolding of `oddSinkhornMeasure`. -/
theorem oddSinkhornMeasure_def {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) :
    oddSinkhornMeasure mμ hSμ mγ hSγ =
      let gStar := gaussianOfTemporalJoint (oddSinkhornParams mμ hSμ mγ hSγ)
      jointGaussianMeasure gStar.1 gStar.2.1 := rfl

/-- Every `oddSinkhornMeasure` is a Borel probability measure. -/
instance instIsProbabilityMeasureOddSinkhornMeasure {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) :
    IsProbabilityMeasure (oddSinkhornMeasure mμ hSμ mγ hSγ) := by
  rw [oddSinkhornMeasure_def]; infer_instance

lemma oddSinkhornRec_U_fields {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (r : ℕ) (hr : r ≤ T) :
    let p := oddSinkhornRec mμ hSμ mγ hSγ r hr
    let pμ := marginalCondOfGaussian mμ hSμ
    p.gainUU = pμ.gain ∧ p.gainUY = 0 ∧ p.offsetU = pμ.offset ∧ p.varU = pμ.condVar := by
  induction r with
  | zero => simp only [oddSinkhornRec, and_self]
  | succ r ih => simp only [oddSinkhornRec]; exact ih (Nat.le_of_succ_le hr)

lemma oddSinkhornRec_Y_stable {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (r₁ r₂ : ℕ) (hr₁ : r₁ ≤ r₂) (hr₂ : r₂ ≤ T) (s : Fin T)
    (hs : T - r₁ ≤ s.val) :
    let p₁ := oddSinkhornRec mμ hSμ mγ hSγ r₁ (hr₁.trans hr₂)
    let p₂ := oddSinkhornRec mμ hSμ mγ hSγ r₂ hr₂
    p₁.gainYU s = p₂.gainYU s ∧ p₁.gainYY s = p₂.gainYY s ∧
      p₁.offsetY s = p₂.offsetY s ∧ p₁.varY s = p₂.varY s := by
  induction r₂, hr₁ using Nat.le_induction with
  | base => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ r hr ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (Nat.le_of_succ_le hr₂)
    have hne : s ≠ ⟨T - (r + 1), by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [oddSinkhornRec, dite_eq_right hne, ite_eq_right hne]
    exact ⟨h1, h2, h3, h4⟩

lemma oddSinkhornParams_U_fields {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) :
    let p := oddSinkhornParams mμ hSμ mγ hSγ
    let pμ := marginalCondOfGaussian mμ hSμ
    p.gainUU = pμ.gain ∧ p.gainUY = 0 ∧ p.offsetU = pμ.offset ∧ p.varU = pμ.condVar :=
  oddSinkhornRec_U_fields mμ hSμ mγ hSγ T le_rfl

private lemma oddStep_congr {T : ℕ} (pγ : TemporalJointGaussian T)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (mπ : EuclideanSpace ℝ (Fin T ⊕ Fin T))
    {Sπ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ} (hSπ : Sπ.PosDef)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) (hk₁ : k₁ + 1 ≤ T) (hk₂ : k₂ + 1 ≤ T)
    (hidx : (⟨k₁, by omega⟩ : Fin T) = ⟨k₂, by omega⟩) :
    (hidx ▸ oddStepGainYU pγ (t := ⟨k₁, by omega⟩) (futureCondOfGaussian mγ hSγ (k₁ + 1) hk₁)
      (futureCondOfGaussian mπ hSπ (k₁ + 1) hk₁)) =
      oddStepGainYU pγ (t := ⟨k₂, by omega⟩) (futureCondOfGaussian mγ hSγ (k₂ + 1) hk₂)
        (futureCondOfGaussian mπ hSπ (k₂ + 1) hk₂) ∧
    (hidx ▸ oddStepGainYY pγ (t := ⟨k₁, by omega⟩) (futureCondOfGaussian mγ hSγ (k₁ + 1) hk₁)
      (futureCondOfGaussian mπ hSπ (k₁ + 1) hk₁)) =
      oddStepGainYY pγ (t := ⟨k₂, by omega⟩) (futureCondOfGaussian mγ hSγ (k₂ + 1) hk₂)
        (futureCondOfGaussian mπ hSπ (k₂ + 1) hk₂) ∧
    oddStepOffsetY pγ (t := ⟨k₁, by omega⟩) (futureCondOfGaussian mγ hSγ (k₁ + 1) hk₁)
      (futureCondOfGaussian mπ hSπ (k₁ + 1) hk₁) =
      oddStepOffsetY pγ (t := ⟨k₂, by omega⟩) (futureCondOfGaussian mγ hSγ (k₂ + 1) hk₂)
        (futureCondOfGaussian mπ hSπ (k₂ + 1) hk₂) ∧
    oddStepVarY pγ (t := ⟨k₁, by omega⟩) (futureCondOfGaussian mγ hSγ (k₁ + 1) hk₁)
      (futureCondOfGaussian mπ hSπ (k₁ + 1) hk₁) =
      oddStepVarY pγ (t := ⟨k₂, by omega⟩) (futureCondOfGaussian mγ hSγ (k₂ + 1) hk₂)
        (futureCondOfGaussian mπ hSπ (k₂ + 1) hk₂) := by
  subst hk; exact ⟨rfl, rfl, rfl, rfl⟩

lemma oddSinkhornParams_step_eq {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) (t : Fin T) :
    let pStar := oddSinkhornParams mμ hSμ mγ hSγ
    let gStar := gaussianOfTemporalJoint pStar
    let fcπ := futureCondOfGaussian gStar.1 gStar.2.2 (t.val + 1) t.isLt
    let fcγ := futureCondOfGaussian mγ hSγ (t.val + 1) t.isLt
    let pγ := temporalJointOfGaussian mγ hSγ
    pStar.gainYU t = oddStepGainYU pγ fcγ fcπ ∧
      pStar.gainYY t = oddStepGainYY pγ fcγ fcπ ∧
      pStar.offsetY t = oddStepOffsetY pγ fcγ fcπ ∧
      pStar.varY t = oddStepVarY pγ fcγ fcπ := by
  intro pStar gStar fcπ fcγ pγ
  rcases t with ⟨tv, htv⟩
  let r₀ := T - (tv + 1); let r₁ := r₀ + 1
  have hr₁ : r₁ ≤ T := by omega
  have hval : T - (r₀ + 1) = tv := by dsimp [r₀]; omega
  have ht_eq : (⟨T - (r₀ + 1), by omega⟩ : Fin T) = ⟨tv, htv⟩ := Fin.ext hval
  have hstab := oddSinkhornRec_Y_stable mμ hSμ mγ hSγ r₁ T hr₁ le_rfl ⟨tv, htv⟩
    (by dsimp [r₁, r₀]; omega)
  let prev := oddSinkhornRec mμ hSμ mγ hSγ r₀ (Nat.le_of_succ_le hr₁)
  let gPrev := gaussianOfTemporalJoint prev
  have hfc_eq : futureCondOfGaussian gPrev.1 gPrev.2.2 (tv + 1) htv = fcπ := by
    refine futureCondOfGaussian_eq_of_suffix_eq gPrev.1 gStar.1 gPrev.2.2 gStar.2.2
      (tv + 1) htv fun s hs ↦ ?_
    rw [temporalJointOfGaussian_gaussianOfTemporalJoint prev,
      temporalJointOfGaussian_gaussianOfTemporalJoint pStar]
    have hU0 := oddSinkhornRec_U_fields mμ hSμ mγ hSγ r₀ (Nat.le_of_succ_le hr₁)
    have hUT := oddSinkhornRec_U_fields mμ hSμ mγ hSγ T le_rfl
    have hYs := oddSinkhornRec_Y_stable mμ hSμ mγ hSγ r₀ T (Nat.le_of_succ_le hr₁) le_rfl s
      (by dsimp [r₀]; omega)
    dsimp only [pStar, oddSinkhornParams, prev]
    exact ⟨by rw [hU0.1, hUT.1], by rw [hU0.2.1, hUT.2.1], by rw [hU0.2.2.1, hUT.2.2.1],
      by rw [hU0.2.2.2, hUT.2.2.2], hYs.1, hYs.2.1, hYs.2.2.1, hYs.2.2.2⟩
  obtain ⟨hy1, hy2, hy3, hy4⟩ := hstab
  obtain ⟨hc1, hc2, hc3, hc4⟩ :=
    oddStep_congr pγ mγ hSγ gPrev.1 gPrev.2.2 hval (by omega) htv ht_eq
  have hstep1 :
      (oddSinkhornRec mμ hSμ mγ hSγ r₁ hr₁).gainYU ⟨tv, htv⟩ = oddStepGainYU pγ fcγ fcπ := by
    simp only [r₁, oddSinkhornRec, dite_eq_left ht_eq.symm]; rw [hc1, hfc_eq]
  have hstep2 :
      (oddSinkhornRec mμ hSμ mγ hSγ r₁ hr₁).gainYY ⟨tv, htv⟩ = oddStepGainYY pγ fcγ fcπ := by
    simp only [r₁, oddSinkhornRec, dite_eq_left ht_eq.symm]; rw [hc2, hfc_eq]
  have hstep3 :
      (oddSinkhornRec mμ hSμ mγ hSγ r₁ hr₁).offsetY ⟨tv, htv⟩ = oddStepOffsetY pγ fcγ fcπ := by
    simp only [r₁, oddSinkhornRec, ite_eq_left ht_eq.symm]; rw [hc3, hfc_eq]
  have hstep4 :
      (oddSinkhornRec mμ hSμ mγ hSγ r₁ hr₁).varY ⟨tv, htv⟩ = oddStepVarY pγ fcγ fcπ := by
    simp only [r₁, oddSinkhornRec, ite_eq_left ht_eq.symm]; rw [hc4, hfc_eq]
  exact ⟨hy1.symm.trans hstep1, hy2.symm.trans hstep2, hy3.symm.trans hstep3, hy4.symm.trans hstep4⟩

/-- **Feasibility of the odd Sinkhorn projection**: `oddSinkhornMeasure` has first marginal
`multivariateGaussian mμ Sμ` and satisfies `IsCausalCoupling`, so it belongs to
$\Pi_c(\mu, *)$. -/
theorem oddSinkhornMeasure_mem_causalLeftCouplings {T : ℕ}
    (mμ : EuclideanSpace ℝ (Fin T)) {Sμ : Matrix (Fin T) (Fin T) ℝ} (hSμ : Sμ.PosDef)
    (mγ : EuclideanSpace ℝ (Fin T ⊕ Fin T)) {Sγ : Matrix (Fin T ⊕ Fin T) (Fin T ⊕ Fin T) ℝ}
    (hSγ : Sγ.PosDef) :
    oddSinkhornMeasure mμ hSμ mγ hSγ ∈ causalLeftCouplings (multivariateGaussian mμ Sμ) := by
  let pStar := oddSinkhornParams mμ hSμ mγ hSγ
  let gStar := gaussianOfTemporalJoint pStar
  have hU := oddSinkhornRec_U_fields mμ hSμ mγ hSγ T le_rfl
  have htp := temporalJointOfGaussian_gaussianOfTemporalJoint pStar
  have hgainUY : (temporalJointOfGaussian gStar.1 gStar.2.2).gainUY = 0 := by rw [htp]; exact hU.2.1
  refine ⟨⟨inferInstance, ?_⟩, ?_⟩
  · rw [oddSinkhornMeasure_def, fst_jointGaussianMeasure gStar.1 gStar.2.2.posSemidef]
    have hSStarU := posDef_submatrix_inl gStar.2.2
    suffices h_eq :
        (EuclideanSpace.sumEquivProd gStar.1).1 = mμ ∧ gStar.2.1.submatrix Sum.inl Sum.inl = Sμ by
      rw [h_eq.1, h_eq.2]
    refine marginalCondOfGaussian_injective hSStarU hSμ ?_
    ext t s
    · obtain ⟨_, hgain_t, _, _⟩ := stepU_cond_eq_marginal_of_gainUY_zero gStar.1 gStar.2.2 hgainUY t
      rw [hgain_t s, htp]; exact congrFun (congrFun hU.1 t) s
    · obtain ⟨_, _, hoff_t, _⟩ := stepU_cond_eq_marginal_of_gainUY_zero gStar.1 gStar.2.2 hgainUY t
      rw [hoff_t, htp]; exact congrFun hU.2.2.1 t
    · obtain ⟨_, _, _, hvar_t⟩ := stepU_cond_eq_marginal_of_gainUY_zero gStar.1 gStar.2.2 hgainUY t
      rw [hvar_t, htp]; exact congrFun hU.2.2.2 t
  · rw [oddSinkhornMeasure_def]
    exact isCausalCoupling_jointGaussian_of_gainUY_eq_zero gStar.1 gStar.2.2 hgainUY

end OddSinkhorn

end Papers.arxiv_2604_01406

end

end
