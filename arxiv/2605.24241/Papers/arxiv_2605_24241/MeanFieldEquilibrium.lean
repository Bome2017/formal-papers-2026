module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Federico Pontiroli, Ivan
   Romanò, "The petrol station game: the regional average price. A mean field analysis",
   arXiv:2605.24241, https://arxiv.org/abs/2605.24241. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24241.GaussianExpectation
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Discrete-Time Best-Reply Transition Map and Mean-Field Equilibrium

This module formalizes Subsection 2.2 (`subsec:equilibrium`) of Bagagiolo, Pontiroli, and
Romanò (`arXiv:2605.24241`), defining the discrete-time best-reply transition map
`G : ℝ^m → ℝ^m` (`eq:transition2`) and mean-field equilibria as its fixed points. It establishes
the degeneracy of the unregularized case `γ = δ = 0` (`rem:gammadeltazero`), computes the exact
Jacobian matrix `JG` via the inverse function theorem (`eq:jnoi`), proves that `G` is a strict
contraction on `(Fin m → ℝ, ‖·‖_∞)` whenever `δ > 0` (`prop:contraction`), and deduces
existence, uniqueness, and global convergence of discrete-time iterates to the mean-field
equilibrium.

## Main declarations

* `Papers.«arxiv-2605.24241».meanPrice`: empirical average price `p̄ = (1 / m) ∑_{i=1}^m p_i`.
* `Papers.«arxiv-2605.24241».transitionMap`: discrete-time best-reply map `G : ℝ^m → ℝ^m`
  (`eq:transition2`).
* `Papers.«arxiv-2605.24241».IsMeanFieldEquilibrium`: fixed-point characterization of a
  mean-field equilibrium.
* `Papers.«arxiv-2605.24241».eq_meanPrice_of_isMeanFieldEquilibrium_zero`,
  `Papers.«arxiv-2605.24241».not_exists_isMeanFieldEquilibrium_zero_of_ne`,
  `Papers.«arxiv-2605.24241».isMeanFieldEquilibrium_zero_iff`: unregularized equilibrium
  classification for `γ = δ = 0` (`rem:gammadeltazero`).
* `Papers.«arxiv-2605.24241».hasFDerivAt_bestReply`,
  `Papers.«arxiv-2605.24241».transitionFDeriv`,
  `Papers.«arxiv-2605.24241».hasFDerivAt_transitionMap`,
  `Papers.«arxiv-2605.24241».transitionFDeriv_single`: exact partial derivatives and Jacobian
  entries (`eq:jnoi`).
* `Papers.«arxiv-2605.24241».contractionRate`,
  `Papers.«arxiv-2605.24241».contractingWith_transitionMap`,
  `Papers.«arxiv-2605.24241».existsUnique_isMeanFieldEquilibrium`,
  `Papers.«arxiv-2605.24241».tendsto_iterate_transitionMap`: uniform contraction bound, unique
  mean-field equilibrium, and global convergence of iterates (`prop:contraction`).

## Source correspondence

* `1main.tex` lines 350–412 (`subsec:equilibrium`, `eq:transition2`, `rem:gammadeltazero`,
  `prop:contraction`, `eq:jnoi`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology NNReal

namespace Papers.arxiv_2605_24241

/-! ### Transition map and mean-field equilibrium -/

/-- Empirical average price `p̄ = (1 / m) ∑_{i=1}^m p_i` across `m` stations (`eq:transition2`). -/
noncomputable def meanPrice {m : ℕ} (p : Fin m → ℝ) : ℝ :=
  (∑ i, p i) / m

theorem meanPrice_def {m : ℕ} (p : Fin m → ℝ) :
    meanPrice p = (∑ i, p i) / m := by
  unfold meanPrice; rfl

@[simp]
lemma meanPrice_const {m : ℕ} (hm : 0 < m) (c : ℝ) :
    meanPrice (fun _ : Fin m ↦ c) = c := by
  rw [meanPrice_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp [hm']

/-- Single-step discrete-time best-reply transition map `G : ℝ^m → ℝ^m` (`eq:transition2`),
mapping `(p_i^-)_i` to `(p_i^+)_i` where `p_i^+ = bestReply α β γ δ (σ i) (p i) (meanPrice p)`. -/
noncomputable def transitionMap {m : ℕ} (α β γ δ : ℝ) (σ : Fin m → ℝ) (p : Fin m → ℝ) :
    Fin m → ℝ :=
  fun i ↦ bestReply α β γ δ (σ i) (p i) (meanPrice p)

theorem transitionMap_def {m : ℕ} (α β γ δ : ℝ) (σ : Fin m → ℝ) (p : Fin m → ℝ) :
    transitionMap α β γ δ σ p = fun i ↦ bestReply α β γ δ (σ i) (p i) (meanPrice p) := by
  unfold transitionMap; rfl

@[simp]
theorem transitionMap_apply {m : ℕ} (α β γ δ : ℝ) (σ : Fin m → ℝ) (p : Fin m → ℝ) (i : Fin m) :
    transitionMap α β γ δ σ p i = bestReply α β γ δ (σ i) (p i) (meanPrice p) := by
  rw [transitionMap_def]

/-- A price profile `p : Fin m → ℝ` is a mean-field equilibrium if it is a fixed point of the
best-reply transition map `G` (`subsec:equilibrium`). -/
def IsMeanFieldEquilibrium {m : ℕ} (α β γ δ : ℝ) (σ : Fin m → ℝ) (p : Fin m → ℝ) : Prop :=
  Function.IsFixedPt (transitionMap α β γ δ σ) p

theorem isMeanFieldEquilibrium_def {m : ℕ} (α β γ δ : ℝ) (σ : Fin m → ℝ) (p : Fin m → ℝ) :
    IsMeanFieldEquilibrium α β γ δ σ p = Function.IsFixedPt (transitionMap α β γ δ σ) p := by
  unfold IsMeanFieldEquilibrium; rfl

@[simp]
theorem isMeanFieldEquilibrium_iff {m : ℕ} (α β γ δ : ℝ) (σ : Fin m → ℝ) (p : Fin m → ℝ) :
    IsMeanFieldEquilibrium α β γ δ σ p ↔ ∀ i, transitionMap α β γ δ σ p i = p i := by
  rw [isMeanFieldEquilibrium_def, Function.IsFixedPt, funext_iff]

/-! ### Unregularized equilibrium degeneracy (`γ = δ = 0`, Remark `rem:gammadeltazero`) -/

/-- Remark `rem:gammadeltazero` (necessary condition): when `γ = δ = 0` and `α, β, σ_i > 0`, any
mean-field equilibrium has equal prices `p_i = p̄` for all `i` and forces `α = β`. -/
theorem eq_meanPrice_of_isMeanFieldEquilibrium_zero {m : ℕ} (hm : 0 < m) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) {p : Fin m → ℝ}
    (hp : IsMeanFieldEquilibrium α β 0 0 σ p) :
    (∀ i, p i = meanPrice p) ∧ α = β := by
  rw [isMeanFieldEquilibrium_iff] at hp
  have hcdf : ∀ i : Fin m, stdNormalCdf ((p i - meanPrice p) / σ i) = α / (α + β) := by
    intro i
    have hbr : bestReply α β 0 0 (σ i) (p i) (meanPrice p) = p i := by
      simpa [transitionMap_apply] using hp i
    rw [bestReply_eq_iff hα hβ le_rfl le_rfl (hσ i), expectedCostDeriv_def] at hbr
    have hαβ : α + β ≠ 0 := by linarith
    have hlin : stdNormalCdf ((p i - meanPrice p) / σ i) * (α + β) = α := by linarith
    exact eq_div_of_mul_eq hαβ hlin
  let q : Fin m → ℝ := fun i ↦ (p i - meanPrice p) / σ i
  let i₀ : Fin m := ⟨0, hm⟩
  have hq_const : ∀ i : Fin m, q i = q i₀ := by
    intro i
    apply strictMono_stdNormalCdf.injective
    exact (hcdf i).trans (hcdf i₀).symm
  have hdiff : ∀ i : Fin m, p i - meanPrice p = q i₀ * σ i := by
    intro i
    have hqi : (p i - meanPrice p) / σ i = q i₀ := hq_const i
    calc
      p i - meanPrice p = ((p i - meanPrice p) / σ i) * σ i :=
        (div_mul_cancel₀ _ (hσ i).ne').symm
      _ = q i₀ * σ i := by rw [hqi]
  have hsum_zero : (∑ i : Fin m, (p i - meanPrice p)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, meanPrice_def]
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hm']
    ring
  have hsum_σ : (∑ i : Fin m, (p i - meanPrice p)) = q i₀ * ∑ i : Fin m, σ i := by
    simp_rw [hdiff, ← Finset.mul_sum]
  have hσ_sum_pos : 0 < ∑ i : Fin m, σ i := by
    have : Nonempty (Fin m) := ⟨i₀⟩
    exact Finset.sum_pos (fun i _ ↦ hσ i) Finset.univ_nonempty
  have hq₀ : q i₀ = 0 := by
    have hmul : q i₀ * ∑ i : Fin m, σ i = 0 := hsum_σ.symm.trans hsum_zero
    exact (mul_eq_zero.mp hmul).resolve_right hσ_sum_pos.ne'
  have hp_eq : ∀ i : Fin m, p i = meanPrice p := by
    intro i
    have := hdiff i
    rw [hq₀, zero_mul, sub_eq_zero] at this
    exact this
  refine ⟨hp_eq, ?_⟩
  have hhalf : α / (α + β) = 1 / 2 := by
    have h0 := hcdf i₀
    change stdNormalCdf (q i₀) = α / (α + β) at h0
    rw [hq₀, stdNormalCdf_zero] at h0
    exact h0.symm
  have hαβ : α + β ≠ 0 := by linarith
  field_simp [hαβ] at hhalf
  linarith

/-- Remark `rem:gammadeltazero` (non-existence): when `γ = δ = 0` and `α ≠ β` (`α, β, σ_i > 0`),
no mean-field equilibrium exists. -/
theorem not_exists_isMeanFieldEquilibrium_zero_of_ne {m : ℕ} (hm : 0 < m) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) (hne : α ≠ β) :
    ¬ ∃ p : Fin m → ℝ, IsMeanFieldEquilibrium α β 0 0 σ p := by
  rintro ⟨p, hp⟩
  exact hne (eq_meanPrice_of_isMeanFieldEquilibrium_zero hm hα hβ hσ hp).2

/-- Remark `rem:gammadeltazero` (symmetric equilibrium characterization): when `γ = δ = 0` and
`α = β > 0`, a price profile is a mean-field equilibrium if and only if all agents play the
same price. -/
theorem isMeanFieldEquilibrium_zero_iff {m : ℕ} (hm : 0 < m) {α : ℝ} (hα : 0 < α)
    {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) (p : Fin m → ℝ) :
    IsMeanFieldEquilibrium α α 0 0 σ p ↔ ∀ i j, p i = p j := by
  constructor
  · intro hp i j
    have hmean := (eq_meanPrice_of_isMeanFieldEquilibrium_zero hm hα hα hσ hp).1
    exact (hmean i).trans (hmean j).symm
  · intro hconst
    let i₀ : Fin m := ⟨0, hm⟩
    let c : ℝ := p i₀
    have hp_const : p = fun _ : Fin m ↦ c := funext fun i ↦ hconst i i₀
    have hmean : meanPrice p = c := by
      rw [hp_const, meanPrice_const hm c]
    rw [isMeanFieldEquilibrium_iff]
    intro i
    rw [transitionMap_apply, bestReply_eq_iff hα hα le_rfl le_rfl (hσ i), expectedCostDeriv_def]
    have hpi : p i = c := congr_fun hp_const i
    rw [hpi, hmean, sub_self, zero_div, stdNormalCdf_zero]
    ring

/-! ### Implicit-function differentiation of `bestReply` (`eq:jnoi`) -/

private lemma expectedCostSecondDeriv_eq_add (α β γ δ σ pBar p : ℝ) :
    expectedCostSecondDeriv α β γ δ σ pBar p =
      ((α + β) / σ) * stdNormalPdf ((p - pBar) / σ) + γ + δ := by
  simp only [expectedCostSecondDeriv_def]
  ring

private noncomputable def costDerivTripleLin (α β γ δ σᵢ pBar q : ℝ) :
    (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (-γ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    (-(((α + β) / σᵢ) * stdNormalPdf ((q - pBar) / σᵢ))) •
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
    (expectedCostSecondDeriv α β γ δ σᵢ pBar q) •
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

private lemma hasFDerivAt_costDerivTriple {α β γ δ σᵢ : ℝ} (hσᵢ : 0 < σᵢ)
    (x : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ expectedCostDeriv α β γ δ σᵢ y.1 y.2.1 y.2.2)
      (costDerivTripleLin α β γ δ σᵢ x.2.1 x.2.2) x := by
  let p₁ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let p₂ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let p₃ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hz : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ (y.2.2 - y.2.1) / σᵢ)
      ((1 / σᵢ) • (p₃ - p₂)) x := by
    convert (p₃.hasFDerivAt.sub p₂.hasFDerivAt).const_mul (1 / σᵢ) using 1
    ext y
    change (y.2.2 - y.2.1) / σᵢ = (1 / σᵢ) * (y.2.2 - y.2.1)
    ring
  have hN : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ stdNormalCdf ((y.2.2 - y.2.1) / σᵢ))
      (stdNormalPdf ((x.2.2 - x.2.1) / σᵢ) • ((1 / σᵢ) • (p₃ - p₂))) x :=
    (hasDerivAt_stdNormalCdf ((x.2.2 - x.2.1) / σᵢ)).comp_hasFDerivAt x hz
  have h1 : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ -α * (1 - stdNormalCdf ((y.2.2 - y.2.1) / σᵢ)))
      ((-α) • (-(stdNormalPdf ((x.2.2 - x.2.1) / σᵢ) • ((1 / σᵢ) • (p₃ - p₂))))) x := by
    convert ((hasFDerivAt_const (1 : ℝ) x).sub hN).const_mul (-α) using 1
    rw [zero_sub]
  have h2 : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ β * stdNormalCdf ((y.2.2 - y.2.1) / σᵢ))
      (β • (stdNormalPdf ((x.2.2 - x.2.1) / σᵢ) • ((1 / σᵢ) • (p₃ - p₂)))) x :=
    hN.const_mul β
  have h3 : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ γ * (y.2.2 - y.1))
      (γ • (p₃ - p₁)) x :=
    (p₃.hasFDerivAt.sub p₁.hasFDerivAt).const_mul γ
  have h4 : HasFDerivAt (fun y : ℝ × ℝ × ℝ ↦ δ * y.2.2)
      (δ • p₃) x :=
    p₃.hasFDerivAt.const_mul δ
  have hsum := ((h1.add h2).add h3).add h4
  convert hsum using 1
  · ext y
    exact expectedCostDeriv_def α β γ δ σᵢ y.1 y.2.1 y.2.2
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [costDerivTripleLin, expectedCostSecondDeriv_eq_add, add_apply, sub_apply,
      smul_apply, neg_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, p₁, p₂, p₃]
    change (-γ) * v.1 + (-(((α + β) / σᵢ) * stdNormalPdf ((x.2.2 - x.2.1) / σᵢ))) * v.2.1 +
        (((α + β) / σᵢ) * stdNormalPdf ((x.2.2 - x.2.1) / σᵢ) + γ + δ) * v.2.2 =
      (-α) * -(stdNormalPdf ((x.2.2 - x.2.1) / σᵢ) * ((1 / σᵢ) * (v.2.2 - v.2.1))) +
        β * (stdNormalPdf ((x.2.2 - x.2.1) / σᵢ) * ((1 / σᵢ) * (v.2.2 - v.2.1))) +
        γ * (v.2.2 - v.1) + δ * v.2.2
    field_simp [hσᵢ.ne']
    ring

private lemma hasStrictFDerivAt_costDerivTriple {α β γ δ σᵢ : ℝ} (hσᵢ : 0 < σᵢ)
    (x : ℝ × ℝ × ℝ) :
    HasStrictFDerivAt (fun y : ℝ × ℝ × ℝ ↦ expectedCostDeriv α β γ δ σᵢ y.1 y.2.1 y.2.2)
      (costDerivTripleLin α β γ δ σᵢ x.2.1 x.2.2) x := by
  refine hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Filter.Eventually.of_forall (hasFDerivAt_costDerivTriple hσᵢ)) ?_
  have hpdf_cont : Continuous stdNormalPdf :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_stdNormalPdf t).continuousAt
  have hcont : Continuous (fun y : ℝ × ℝ × ℝ ↦ costDerivTripleLin α β γ δ σᵢ y.2.1 y.2.2) := by
    unfold costDerivTripleLin
    simp_rw [expectedCostSecondDeriv_eq_add]
    fun_prop
  exact hcont.continuousAt

private noncomputable def costDerivStepEquiv (d₁ d₂ d₃ : ℝ) (hd₃ : d₃ ≠ 0) :
    (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) where
  toFun v := (v.1, v.2.1, d₁ * v.1 + d₂ * v.2.1 + d₃ * v.2.2)
  invFun w := (w.1, w.2.1, (w.2.2 - d₁ * w.1 - d₂ * w.2.1) / d₃)
  map_add' u v := by
    ext
    · rfl
    · rfl
    · dsimp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' c v := by
    ext
    · rfl
    · rfl
    · dsimp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; ring
  left_inv v := by
    ext
    · rfl
    · rfl
    · dsimp only
      field_simp [hd₃]
      ring
  right_inv w := by
    ext
    · rfl
    · rfl
    · dsimp only
      field_simp [hd₃]
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Exact strict Fréchet derivative of `bestReply α β γ δ σᵢ` with respect to `(pMinus, pBar)`
(`eq:jnoi`), proved via `HasStrictFDerivAt.toOpenPartialHomeomorph`. -/
theorem hasStrictFDerivAt_bestReply {α β γ δ σᵢ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hσᵢ : 0 < σᵢ) (pMinus pBar : ℝ) :
    let q := bestReply α β γ δ σᵢ pMinus pBar
    let A := ((α + β) / σᵢ) * stdNormalPdf ((q - pBar) / σᵢ)
    let D := expectedCostSecondDeriv α β γ δ σᵢ pBar q
    HasStrictFDerivAt (fun z : ℝ × ℝ ↦ bestReply α β γ δ σᵢ z.1 z.2)
      ((γ / D) • ContinuousLinearMap.fst ℝ ℝ ℝ + (A / D) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (pMinus, pBar) := by
  intro q A D
  have hD_pos : 0 < D := expectedCostSecondDeriv_pos hα hβ hγ hδ hσᵢ pBar q
  let Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun y ↦ (y.1, y.2.1, expectedCostDeriv α β γ δ σᵢ y.1 y.2.1 y.2.2)
  let d₁ : ℝ := -γ
  let d₂ : ℝ := -A
  let eΦ : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) := costDerivStepEquiv d₁ d₂ D hD_pos.ne'
  have hΦ_deriv : HasStrictFDerivAt Φ (eΦ : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) (pMinus, pBar, q) := by
    have h1 : HasStrictFDerivAt (fun y : ℝ × ℝ × ℝ ↦ y.1)
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (pMinus, pBar, q) :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (fun y : ℝ × ℝ × ℝ ↦ y.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
        (pMinus, pBar, q) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasStrictFDerivAt
    have h3 : HasStrictFDerivAt
        (fun y : ℝ × ℝ × ℝ ↦ expectedCostDeriv α β γ δ σᵢ y.1 y.2.1 y.2.2)
        (costDerivTripleLin α β γ δ σᵢ pBar q) (pMinus, pBar, q) :=
      hasStrictFDerivAt_costDerivTriple hσᵢ (pMinus, pBar, q)
    convert h1.prodMk (h2.prodMk h3) using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rfl
  let φ : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) :=
    hΦ_deriv.toOpenPartialHomeomorph Φ
  have hΦ_at : Φ (pMinus, pBar, q) = (pMinus, pBar, 0) := by
    simp only [Φ, q, expectedCostDeriv_bestReply hα hβ hγ hδ hσᵢ pMinus pBar]
  have htarget : (pMinus, pBar, (0 : ℝ)) ∈ φ.target := by
    rw [← hΦ_at]
    exact hΦ_deriv.image_mem_toOpenPartialHomeomorph_target
  have hsymm_deriv : HasStrictFDerivAt φ.symm (eΦ.symm : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ))
      (pMinus, pBar, 0) := by
    have hd := hΦ_deriv.to_localInverse
    rw [hΦ_at, hΦ_deriv.localInverse_def] at hd
    exact hd
  let embed : ℝ × ℝ → ℝ × ℝ × ℝ := fun z ↦ (z.1, z.2, 0)
  have hembed : HasStrictFDerivAt embed
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)))
      (pMinus, pBar) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt.prodMk
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt.prodMk (hasStrictFDerivAt_const 0 _))
  have hproj3 : HasStrictFDerivAt (fun y : ℝ × ℝ × ℝ ↦ y.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
      (φ.symm (pMinus, pBar, 0)) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasStrictFDerivAt
  have hcomp : HasStrictFDerivAt (fun z : ℝ × ℝ ↦ (φ.symm (embed z)).2.2)
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp
        ((eΦ.symm : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)))))
      (pMinus, pBar) :=
    hproj3.comp (pMinus, pBar) (hsymm_deriv.comp (pMinus, pBar) hembed)
  have hev_mem : ∀ᶠ z : ℝ × ℝ in 𝓝 (pMinus, pBar), embed z ∈ φ.target :=
    hembed.continuousAt.eventually (φ.open_target.mem_nhds htarget)
  have hev_eq : (fun z : ℝ × ℝ ↦ (φ.symm (embed z)).2.2) =ᶠ[𝓝 (pMinus, pBar)]
      fun z : ℝ × ℝ ↦ bestReply α β γ δ σᵢ z.1 z.2 := by
    filter_upwards [hev_mem] with z hz
    have hright : Φ (φ.symm (embed z)) = embed z := φ.right_inv hz
    have h1' : (φ.symm (embed z)).1 = z.1 := congr_arg Prod.fst hright
    have h2' : (φ.symm (embed z)).2.1 = z.2 := congr_arg (fun w ↦ w.2.1) hright
    have h3' : expectedCostDeriv α β γ δ σᵢ
        (φ.symm (embed z)).1 (φ.symm (embed z)).2.1 (φ.symm (embed z)).2.2 = 0 :=
      congr_arg (fun w ↦ w.2.2) hright
    rw [h1', h2'] at h3'
    exact ((bestReply_eq_iff hα hβ hγ hδ hσᵢ z.1 z.2 _).mpr h3').symm
  refine (hcomp.congr_of_eventuallyEq hev_eq).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ ?_
  simp only [eΦ, costDerivStepEquiv, d₁, d₂, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, zero_apply, add_apply, smul_apply,
    ContinuousLinearEquiv.coe_coe, smul_eq_mul]
  change (0 - -γ * u - -A * v) / D = γ / D * u + A / D * v
  ring

/-- Fréchet derivative version of `hasStrictFDerivAt_bestReply`. -/
theorem hasFDerivAt_bestReply {α β γ δ σᵢ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hσᵢ : 0 < σᵢ) (pMinus pBar : ℝ) :
    let q := bestReply α β γ δ σᵢ pMinus pBar
    let A := ((α + β) / σᵢ) * stdNormalPdf ((q - pBar) / σᵢ)
    let D := expectedCostSecondDeriv α β γ δ σᵢ pBar q
    HasFDerivAt (fun z : ℝ × ℝ ↦ bestReply α β γ δ σᵢ z.1 z.2)
      ((γ / D) • ContinuousLinearMap.fst ℝ ℝ ℝ + (A / D) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (pMinus, pBar) :=
  (hasStrictFDerivAt_bestReply hα hβ hγ hδ hσᵢ pMinus pBar).hasFDerivAt

/-! ### Jacobian of `transitionMap` and strict contraction (`prop:contraction`) -/

/-- Continuous linear functional computing the empirical average `h ↦ (1 / m) ∑ i, h i`. -/
noncomputable def meanPriceCLM (m : ℕ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  (1 / (m : ℝ)) • ∑ i : Fin m, ContinuousLinearMap.proj i

theorem meanPriceCLM_def (m : ℕ) :
    meanPriceCLM m = (1 / (m : ℝ)) • ∑ i : Fin m, ContinuousLinearMap.proj i := by
  unfold meanPriceCLM; rfl

@[simp]
theorem meanPriceCLM_apply {m : ℕ} (h : Fin m → ℝ) :
    meanPriceCLM m h = meanPrice h := by
  rw [meanPriceCLM_def]
  simp only [meanPrice_def, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_meanPrice {m : ℕ} (p : Fin m → ℝ) :
    HasFDerivAt (meanPrice (m := m)) (meanPriceCLM m) p := by
  have hfn : meanPrice (m := m) = meanPriceCLM m :=
    funext fun h ↦ (meanPriceCLM_apply h).symm
  rw [hfn]
  exact (meanPriceCLM m).hasFDerivAt

/-- Exact Fréchet derivative `JG(p) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)` of `transitionMap` at `p`
(`eq:jnoi`). -/
noncomputable def transitionFDeriv {m : ℕ} (α β γ δ : ℝ) (σ : Fin m → ℝ) (p : Fin m → ℝ) :
    (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun i' ↦
    let q := bestReply α β γ δ (σ i') (p i') (meanPrice p)
    let A := ((α + β) / σ i') * stdNormalPdf ((q - meanPrice p) / σ i')
    let D := expectedCostSecondDeriv α β γ δ (σ i') (meanPrice p) q
    (γ / D) • ContinuousLinearMap.proj i' + (A / D) • meanPriceCLM m

theorem transitionFDeriv_def {m : ℕ} (α β γ δ : ℝ) (σ : Fin m → ℝ) (p : Fin m → ℝ) :
    transitionFDeriv α β γ δ σ p =
      ContinuousLinearMap.pi fun i' ↦
        let q := bestReply α β γ δ (σ i') (p i') (meanPrice p)
        let A := ((α + β) / σ i') * stdNormalPdf ((q - meanPrice p) / σ i')
        let D := expectedCostSecondDeriv α β γ δ (σ i') (meanPrice p) q
        (γ / D) • ContinuousLinearMap.proj i' + (A / D) • meanPriceCLM m := by
  unfold transitionFDeriv; rfl

@[simp]
theorem transitionFDeriv_apply {m : ℕ} (α β γ δ : ℝ) (σ : Fin m → ℝ) (p h : Fin m → ℝ)
    (i' : Fin m) :
    transitionFDeriv α β γ δ σ p h i' =
      let q := bestReply α β γ δ (σ i') (p i') (meanPrice p)
      let A := ((α + β) / σ i') * stdNormalPdf ((q - meanPrice p) / σ i')
      let D := expectedCostSecondDeriv α β γ δ (σ i') (meanPrice p) q
      (γ / D) * h i' + (A / D) * meanPrice h := by
  rw [transitionFDeriv_def]
  simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    meanPriceCLM_apply, smul_eq_mul]

/-- Proposition `prop:contraction` (Fréchet differentiability): `transitionMap α β γ δ σ` is
differentiable everywhere on `Fin m → ℝ` with derivative `transitionFDeriv α β γ δ σ p`. -/
theorem hasFDerivAt_transitionMap {m : ℕ} {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) (p : Fin m → ℝ) :
    HasFDerivAt (transitionMap α β γ δ σ) (transitionFDeriv α β γ δ σ p) p := by
  have hfn : transitionMap α β γ δ σ =
      fun x i' ↦ bestReply α β γ δ (σ i') (x i') (meanPrice x) :=
    funext fun x ↦ transitionMap_def α β γ δ σ x
  rw [hfn, transitionFDeriv_def, hasFDerivAt_pi]
  intro i'
  have hbr := hasFDerivAt_bestReply hα hβ hγ hδ (hσ i') (p i') (meanPrice p)
  dsimp only at hbr
  have hpair : HasFDerivAt (fun x : Fin m → ℝ ↦ (x i', meanPrice x))
      ((ContinuousLinearMap.proj i').prod (meanPriceCLM m)) p :=
    (ContinuousLinearMap.proj i').hasFDerivAt.prodMk (hasFDerivAt_meanPrice p)
  refine (hbr.comp p hpair).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun h ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rfl

/-- Exact Jacobian matrix entries `(JG(p))_{i', i} = ∂p_{i'}^+ / ∂p_i^-` (`eq:jnoi`):
`A_{i'} / (m * (A_{i'} + γ + δ))` for `i ≠ i'` and
`(γ + A_{i'} / m) / (A_{i'} + γ + δ)` for `i = i'`. -/
theorem transitionFDeriv_single {m : ℕ} (hm : 0 < m) (α β γ δ : ℝ) (σ : Fin m → ℝ)
    (p : Fin m → ℝ) (i' i : Fin m) :
    let q := bestReply α β γ δ (σ i') (p i') (meanPrice p)
    let A := ((α + β) / σ i') * stdNormalPdf ((q - meanPrice p) / σ i')
    transitionFDeriv α β γ δ σ p (Pi.single i 1) i' =
      if i = i' then (γ + A / m) / (A + γ + δ)
      else A / (m * (A + γ + δ)) := by
  intro q A
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmean : meanPrice (Pi.single i (1 : ℝ)) = 1 / (m : ℝ) := by
    rw [meanPrice_def]
    simp [Finset.sum_pi_single']
  rw [transitionFDeriv_apply]
  dsimp only [q, A]
  rw [expectedCostSecondDeriv_eq_add, hmean]
  by_cases h : i = i'
  · subst h
    simp only [Pi.single_eq_same, ↓reduceIte]
    field_simp [hm']
  · simp only [Pi.single_eq_of_ne (Ne.symm h), h, ↓reduceIte, mul_zero, zero_add]
    rw [div_mul_div_comm, mul_one, mul_comm (A + γ + δ)]

/-- Exact row-sum identity for `JG(p)` (`prop:contraction`): every row of `JG(p)` has non-negative
entries summing to `(γ + A_{i'}) / (A_{i'} + γ + δ) < 1`. -/
theorem transitionFDeriv_row_sum {m : ℕ} (hm : 0 < m) {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (hδ : 0 < δ) {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) (p : Fin m → ℝ)
    (i' : Fin m) :
    let q := bestReply α β γ δ (σ i') (p i') (meanPrice p)
    let A := ((α + β) / σ i') * stdNormalPdf ((q - meanPrice p) / σ i')
    (∑ i : Fin m, |transitionFDeriv α β γ δ σ p (Pi.single i 1) i'|) =
      (γ + A) / (A + γ + δ) ∧ (γ + A) / (A + γ + δ) < 1 := by
  intro q A
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hA_pos : 0 < A := mul_pos (div_pos (by linarith) (hσ i')) (stdNormalPdf_pos _)
  have hD_pos : 0 < A + γ + δ := by linarith
  have hsum : (∑ i : Fin m, |transitionFDeriv α β γ δ σ p (Pi.single i 1) i'|) =
      (γ + A) / (A + γ + δ) := by
    have hentry : ∀ i : Fin m,
        |transitionFDeriv α β γ δ σ p (Pi.single i 1) i'| =
          if i = i' then (γ + A / m) / (A + γ + δ)
          else A / (m * (A + γ + δ)) := by
      intro i
      rw [transitionFDeriv_single hm α β γ δ σ p i' i]
      split_ifs
      · exact abs_of_nonneg (by positivity)
      · exact abs_of_nonneg (by positivity)
    simp_rw [hentry]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i')]
    simp only [↓reduceIte]
    have herase : (∑ i ∈ Finset.univ.erase i',
        if i = i' then (γ + A / m) / (A + γ + δ) else A / (m * (A + γ + δ))) =
        ∑ _ ∈ Finset.univ.erase i', A / (m * (A + γ + δ)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)]
    rw [herase]
    have hcard : ((Finset.univ.erase i').card : ℝ) = (m : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i'), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hm]
      simp
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp [hm', hD_pos.ne']
    ring
  refine ⟨hsum, ?_⟩
  rw [div_lt_one hD_pos]
  linarith

/-- Explicit uniform contraction factor `L ∈ [0, 1)` on `(Fin m → ℝ, ‖·‖_∞)`
(`prop:contraction`). -/
noncomputable def contractionRate {m : ℕ} (α β γ δ : ℝ) (σ : Fin m → ℝ) : ℝ≥0 :=
  Finset.univ.sup fun i ↦
    Real.toNNReal ((γ + ((α + β) / (σ i * √(2 * π)))) /
      (((α + β) / (σ i * √(2 * π))) + γ + δ))

theorem contractionRate_def {m : ℕ} (α β γ δ : ℝ) (σ : Fin m → ℝ) :
    contractionRate α β γ δ σ =
      Finset.univ.sup fun i ↦
        Real.toNNReal ((γ + ((α + β) / (σ i * √(2 * π)))) /
          (((α + β) / (σ i * √(2 * π))) + γ + δ)) := by
  unfold contractionRate; rfl

/-- The explicit uniform contraction constant `contractionRate α β γ δ σ` is strictly less than
`1` whenever `0 < m`, `0 < α`, `0 < β`, `0 ≤ γ`, `0 < δ`, and `∀ i, 0 < σ i`. -/
theorem contractionRate_lt_one {m : ℕ} (hm : 0 < m) {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (hδ : 0 < δ) {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) :
    contractionRate α β γ δ σ < 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [contractionRate_def, Finset.sup_lt_iff zero_lt_one]
  intro i _
  set Amax : ℝ := (α + β) / (σ i * √(2 * π))
  have hAmax : 0 ≤ Amax := div_nonneg (by linarith) (mul_nonneg (hσ i).le (Real.sqrt_nonneg _))
  have hD : 0 < Amax + γ + δ := by linarith
  rw [← NNReal.coe_lt_coe,
    Real.coe_toNNReal ((γ + Amax) / (Amax + γ + δ)) (div_nonneg (add_nonneg hγ hAmax) hD.le),
    NNReal.coe_one, div_lt_one hD]
  linarith

private lemma opNorm_transitionFDeriv_le {m : ℕ} (hm : 0 < m) {α β γ δ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i)
    (p : Fin m → ℝ) :
    ‖transitionFDeriv α β γ δ σ p‖₊ ≤ contractionRate α β γ δ σ := by
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _) fun h ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg h))]
  intro i'
  rw [transitionFDeriv_apply]
  dsimp only
  rw [expectedCostSecondDeriv_eq_add]
  set q := bestReply α β γ δ (σ i') (p i') (meanPrice p)
  set A := ((α + β) / σ i') * stdNormalPdf ((q - meanPrice p) / σ i')
  set Amax := (α + β) / (σ i' * √(2 * π))
  have hA_nonneg : 0 ≤ A :=
    mul_nonneg (div_nonneg (by linarith) (hσ i').le) (stdNormalPdf_nonneg _)
  have hA_le : A ≤ Amax := by
    have hpdf := stdNormalPdf_le_inv_sqrt_two_pi ((q - meanPrice p) / σ i')
    have hpre : 0 ≤ (α + β) / σ i' := div_nonneg (by linarith) (hσ i').le
    calc
      ((α + β) / σ i') * stdNormalPdf ((q - meanPrice p) / σ i') ≤
          ((α + β) / σ i') * (√(2 * π))⁻¹ := mul_le_mul_of_nonneg_left hpdf hpre
      _ = (α + β) / (σ i' * √(2 * π)) := by
        rw [div_mul_eq_div_div, div_eq_mul_inv, ← div_eq_mul_inv]
  have hD_pos : 0 < A + γ + δ := by linarith
  have hDmax_pos : 0 < Amax + γ + δ := by linarith
  have hmean_norm : |meanPrice h| ≤ ‖h‖ := by
    rw [meanPrice_def, abs_div, Nat.abs_cast]
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [div_le_iff₀ hm']
    calc
      |∑ i : Fin m, h i| ≤ ∑ i : Fin m, |h i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin m, ‖h‖ := Finset.sum_le_sum fun i _ ↦ norm_le_pi_norm h i
      _ = ‖h‖ * m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hhi'_norm : |h i'| ≤ ‖h‖ := norm_le_pi_norm h i'
  have hrow_le : (γ + A) / (A + γ + δ) ≤ (γ + Amax) / (Amax + γ + δ) := by
    have h1 : (γ + A) / (A + γ + δ) = 1 - δ / (A + γ + δ) := by
      field_simp [hD_pos.ne']
      ring
    have h2 : (γ + Amax) / (Amax + γ + δ) = 1 - δ / (Amax + γ + δ) := by
      field_simp [hDmax_pos.ne']
      ring
    rw [h1, h2]
    gcongr
  have hrate_i' : (γ + Amax) / (Amax + γ + δ) ≤ (contractionRate α β γ δ σ : ℝ) := by
    have hle : Real.toNNReal ((γ + Amax) / (Amax + γ + δ)) ≤ contractionRate α β γ δ σ := by
      rw [contractionRate_def]
      exact Finset.le_sup
        (f := fun i ↦ Real.toNNReal ((γ + ((α + β) / (σ i * √(2 * π)))) /
          (((α + β) / (σ i * √(2 * π))) + γ + δ)))
        (Finset.mem_univ i')
    have hcoe : ((Real.toNNReal ((γ + Amax) / (Amax + γ + δ)) : ℝ≥0) : ℝ) ≤
        contractionRate α β γ δ σ := by
      exact_mod_cast hle
    rwa [Real.coe_toNNReal ((γ + Amax) / (Amax + γ + δ))
      (div_nonneg (add_nonneg hγ (hA_nonneg.trans hA_le)) hDmax_pos.le)] at hcoe
  calc
    ‖(γ / (A + γ + δ)) * h i' + (A / (A + γ + δ)) * meanPrice h‖
      = |(γ / (A + γ + δ)) * h i' + (A / (A + γ + δ)) * meanPrice h| := Real.norm_eq_abs _
    _ ≤ |(γ / (A + γ + δ)) * h i'| + |(A / (A + γ + δ)) * meanPrice h| := abs_add_le _ _
    _ = (γ / (A + γ + δ)) * |h i'| + (A / (A + γ + δ)) * |meanPrice h| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hγ hD_pos.le),
        abs_of_nonneg (div_nonneg hA_nonneg hD_pos.le)]
    _ ≤ (γ / (A + γ + δ)) * ‖h‖ + (A / (A + γ + δ)) * ‖h‖ := by gcongr
    _ = ((γ + A) / (A + γ + δ)) * ‖h‖ := by ring
    _ ≤ ((γ + Amax) / (Amax + γ + δ)) * ‖h‖ := by gcongr
    _ ≤ (contractionRate α β γ δ σ : ℝ) * ‖h‖ := by gcongr

/-- Proposition `prop:contraction`: the best-reply transition map `transitionMap α β γ δ σ` is a
strict contraction on `(Fin m → ℝ, ‖·‖_∞)` with contraction factor `contractionRate α β γ δ σ`. -/
theorem contractingWith_transitionMap {m : ℕ} (hm : 0 < m) {α β γ δ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) :
    ContractingWith (contractionRate α β γ δ σ) (transitionMap α β γ δ σ) := by
  refine ⟨contractionRate_lt_one hm hα hβ hγ hδ hσ, ?_⟩
  rw [← lipschitzOnWith_univ]
  exact convex_univ.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun p _ ↦ (hasFDerivAt_transitionMap hα hβ hγ hδ.le hσ p).hasFDerivWithinAt)
    (fun p _ ↦ opNorm_transitionFDeriv_le hm hα hβ hγ hδ hσ p)

/-- Proposition `prop:contraction` (existence and uniqueness of equilibrium): for `0 < m`,
`α, β, δ, σ_i > 0`, and `γ ≥ 0`, there exists a unique mean-field equilibrium in `Fin m → ℝ`. -/
theorem existsUnique_isMeanFieldEquilibrium {m : ℕ} (hm : 0 < m) {α β γ δ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i) :
    ∃! p : Fin m → ℝ, IsMeanFieldEquilibrium α β γ δ σ p := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hc := contractingWith_transitionMap hm hα hβ hγ hδ hσ
  refine ⟨hc.fixedPoint _, hc.fixedPoint_isFixedPt, fun p hp ↦ ?_⟩
  exact hc.fixedPoint_unique hp

/-- Global geometric convergence of discrete-time best-reply iterations `(G^[n] p₀)` to the
unique mean-field equilibrium (`prop:contraction` / `rmrk:calculation`). -/
theorem tendsto_iterate_transitionMap {m : ℕ} (hm : 0 < m) {α β γ δ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) {σ : Fin m → ℝ} (hσ : ∀ i, 0 < σ i)
    (p₀ : Fin m → ℝ) :
    Tendsto (fun n ↦ (transitionMap α β γ δ σ)^[n] p₀) atTop
      (𝓝 (ContractingWith.fixedPoint _ (contractingWith_transitionMap hm hα hβ hγ hδ hσ))) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact (contractingWith_transitionMap hm hα hβ hγ hδ hσ).tendsto_iterate_fixedPoint p₀

end Papers.arxiv_2605_24241
