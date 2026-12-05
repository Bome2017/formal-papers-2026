module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Farzin, Yuen-Man Pun, Philipp
   Braun, Tyler Summers, Iman Shames, "Solving the Offline and Online Min-Max Problem of
   Non-smooth Submodular-Concave Functions: A Zeroth-Order Approach", arXiv:2601.21243 (v5),
   https://arxiv.org/abs/2601.21243. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_21243.GeneralizedZOEG

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Appendix C.1 Time-Varying Switching Oracle Remarks

Formalizes the three-query online variants from Appendix C.1 of
`arXiv:2601.21243v5` (`mm_subm_conc.tex`, `\label{eq:gon}`–`\label{eq:eqonrem}`) under standard
Lean axioms:

* **Switched-query oracle**: `switchedGradOracle`, `switchedZoegOracle`,
  `switchedZoegStates`, unbiasedness `integral_switchedGradOracle_eq_gradient` /
  `integral_switchedZoegOracle_eq_zoegSmoothField`, second-moment bound
  `integral_norm_switchedZoegOracle_sq_le`, online gap
  `th_on_switched_dualityGap` and $O((N+1)^{3/4})$ rate `th_on_switched_rate_three_quarters`,
  tight double AM–GM lower bound `switched_rate_lower_bound_three_quarters` /
  `switched_bound_not_sqrt_rate` refuting Remark `\ref{rem:4to3}`'s claim of an $O(\sqrt{N+1})$
  rate when `A, V, m, L_{0y} > 0`, and concrete non-vacuity witness
  `exists_switchedZoeg_rem4to3_witness`.
* **Shifted-query oracle**: `shiftedGradOracle`, `shiftedZoegOracle`,
  `shiftedSmoothField`, `shiftedZoegStates`, unbiasedness `integral_shiftedGradOracle_eq_gradient`
  (`∇_y f_{k^+,\mu}^L`), biased saddle inequality `lovaszKernel_sub_le_inner_shiftedSmoothField`
  (`+ μ L_{0y} √m + 2 V`), `th_on_shifted_dualityGap`, and $O((N+1)^{3/4}) + 2 (N + 1) V$ rate
  `th_on_shifted_rate`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open NonsmoothOptimization (gaussianSmoothedFun gaussianOnePointEst integrable_pow_norm_stdGaussian)
open Optimization (prodSetLp mem_prodSetLp_iff)
open scoped BigOperators InnerProductSpace NNReal Papers.arxiv_2601_21243

namespace Papers.arxiv_2601_21243

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev ZSp (n m : ℕ) := WithLp 2 (Vec n × Vec m)
private abbrev ProdZ {n m : ℕ} (Y : Set (Vec m)) := prodSetLp (unitHypercube n) Y
private abbrev SFun (n m : ℕ) := Finset (Fin n) → Vec m → ℝ
private noncomputable abbrev gaussPi (m t : ℕ) := Measure.pi fun _ : Fin t ↦ stdGaussian (Vec m)

private lemma integrable_integral_of_map_o {Ω Ω' F : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Measure Ω} {Q : Measure Ω'} {φ : Ω → Ω'}
    (hmφ : Measurable φ) (hmap : P.map φ = Q) {g : Ω' → F} (hg : Integrable g Q) :
    Integrable (fun ω ↦ g (φ ω)) P ∧ ∫ ω, g (φ ω) ∂P = ∫ q, g q ∂Q :=
  have hsm : AEStronglyMeasurable g (P.map φ) := hmap ▸ hg.aestronglyMeasurable
  ⟨(integrable_map_measure hsm hmφ.aemeasurable).mp (hmap ▸ hg),
    by rw [← hmap]; exact (integral_map hmφ.aemeasurable hsm).symm⟩

private lemma integrable_integral_eval_pi_o {t : ℕ} {E F : Type*} [MeasurableSpace E]
    {γ : Measure E} [IsProbabilityMeasure γ] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : Integrable g γ) (i : Fin t) :
    Integrable (fun u : Fin t → E ↦ g (u i)) (Measure.pi fun _ : Fin t ↦ γ) ∧
      ∫ u : Fin t → E, g (u i) ∂(Measure.pi fun _ : Fin t ↦ γ) = ∫ v, g v ∂γ :=
  integrable_integral_of_map_o (measurable_pi_apply i)
    (measurePreserving_eval (fun _ : Fin t ↦ γ) i).map_eq hg

private noncomputable def sndProdCLM_o (n m : ℕ) : Vec m →L[ℝ] ZSp n m :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Vec n) (Vec m)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (Vec n) (Vec m))

private lemma exists_lipschitzWith_lovaszKernel_snd_o {n m : ℕ} {f : SFun n m} {L0y : ℝ≥0}
    (hlip : IsLipschitzInSecond f L0y) (x : Vec n) :
    ∃ L : ℝ≥0, LipschitzWith L (fun y ↦ lovaszKernel f x y) := by
  let σ := Tuple.sortDesc (WithLp.ofLp x)
  have hxσ : Antitone (fun i ↦ x (σ i)) := Tuple.antitone_sortDesc (WithLp.ofLp x)
  refine ⟨L0y + ∑ i : Fin n, ‖x i‖₊ * (2 * L0y), LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, lovaszKernel_def, lovaszKernel_def, setFnLovasz_eq_on_permCone
    (fun S ↦ f S y₁) hxσ, setFnLovasz_eq_on_permCone (fun S ↦ f S y₂) hxσ]
  have h0 : |f ∅ y₁ - f ∅ y₂| ≤ (L0y : ℝ) * ‖y₁ - y₂‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using (isLipschitzInSecond_iff.mp hlip ∅).dist_le_mul y₁ y₂
  have hi (i : Fin n) : |x i * (WithLp.toLp 2 (greedyVec (fun S ↦ f S y₁) σ) i -
      WithLp.toLp 2 (greedyVec (fun S ↦ f S y₂) σ) i)| ≤ ‖x i‖ * (2 * (L0y : ℝ)) * ‖y₁ - y₂‖ := by
    rw [abs_mul, Real.norm_eq_abs, mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    change |greedyVec (fun S ↦ f S y₁) σ i - greedyVec (fun S ↦ f S y₂) σ i| ≤ _
    simp_rw [greedyVec_apply, marginalReturn_def]; let P := chainPrefix σ (σ.symm i).castSucc
    have ha := (isLipschitzInSecond_iff.mp hlip (insert i P)).dist_le_mul y₁ y₂
    have hb := (isLipschitzInSecond_iff.mp hlip P).dist_le_mul y₁ y₂
    rw [Real.dist_eq, dist_eq_norm] at ha hb
    rw [show ∀ a₁ b₁ a₂ b₂ : ℝ, (a₁ - b₁) - (a₂ - b₂) = (a₁ - a₂) - (b₁ - b₂) by intros; ring]
    exact (abs_sub _ _).trans (by linarith)
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun i _ ↦ (mul_sub (x i) _ _).symm]; push_cast
  calc |f ∅ y₁ - f ∅ y₂ + ∑ i : Fin n, x i * (WithLp.toLp 2 (greedyVec (fun S ↦ f S y₁) σ) i -
          WithLp.toLp 2 (greedyVec (fun S ↦ f S y₂) σ) i)|
      ≤ |f ∅ y₁ - f ∅ y₂| + ∑ i : Fin n, |x i * (WithLp.toLp 2 (greedyVec (fun S ↦ f S y₁) σ) i -
          WithLp.toLp 2 (greedyVec (fun S ↦ f S y₂) σ) i)| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ (L0y : ℝ) * ‖y₁ - y₂‖ + ∑ i : Fin n, ‖x i‖ * (2 * (L0y : ℝ)) * ‖y₁ - y₂‖ :=
        add_le_add h0 (Finset.sum_le_sum fun i _ ↦ hi i)
    _ = ((L0y : ℝ) + ∑ i : Fin n, (‖x i‖₊ : ℝ) * (2 * (L0y : ℝ))) * ‖y₁ - y₂‖ := by
        rw [← Finset.sum_mul, add_mul]; rfl

/-! ### 1. Switched-Query and Shifted-Query Oracles -/

/-- Switched-function Gaussian gradient estimator
`\mu^{-1} (g₁(y + \mu u) - g₂(y)) u` (`\label{eq:gon}`, `mm_subm_conc.tex:1324`). -/
noncomputable def switchedGradOracle {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g₁ g₂ : E → ℝ) (μ : ℝ) (y u : E) : E :=
  μ⁻¹ • (g₁ (y + μ • u) - g₂ y) • u

theorem switchedGradOracle_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g₁ g₂ : E → ℝ) (μ : ℝ) (y u : E) :
    switchedGradOracle g₁ g₂ μ y u = μ⁻¹ • (g₁ (y + μ • u) - g₂ y) • u := (rfl)

theorem switchedGradOracle_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g₁ g₂ : E → ℝ) (μ : ℝ) (y u : E) :
    switchedGradOracle g₁ g₂ μ y u = μ⁻¹ • (g₁ (y + μ • u) - g₂ y) • u := (rfl)

/-- Shifted-function Gaussian gradient estimator
`\mu^{-1} (g₂(y + \mu u) - g₁(y)) u` (`\label{rem:fun_change}`, `mm_subm_conc.tex:1366`). -/
noncomputable def shiftedGradOracle {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g₁ g₂ : E → ℝ) (μ : ℝ) (y u : E) : E :=
  switchedGradOracle g₂ g₁ μ y u

theorem shiftedGradOracle_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g₁ g₂ : E → ℝ) (μ : ℝ) (y u : E) :
    shiftedGradOracle g₁ g₂ μ y u = switchedGradOracle g₂ g₁ μ y u := (rfl)

theorem shiftedGradOracle_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g₁ g₂ : E → ℝ) (μ : ℝ) (y u : E) :
    shiftedGradOracle g₁ g₂ μ y u = μ⁻¹ • (g₂ (y + μ • u) - g₁ y) • u := (rfl)

/-- Batch switched-function `ZO-EG` saddle oracle `G_{k^+}(z)`. -/
noncomputable def switchedZoegOracle {n m : ℕ}
    (f₁ f₂ : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ) {t : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (u : Fin t → EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  WithLp.toLp 2
    (canonicalGreedySubgrad (fun S ↦ f₁ S z.snd) z.fst,
      -((t : ℝ)⁻¹ • ∑ i : Fin t, switchedGradOracle (fun y ↦ lovaszKernel f₁ z.fst y)
        (fun y ↦ lovaszKernel f₂ z.fst y) μ z.snd (u i)))

theorem switchedZoegOracle_def {n m : ℕ}
    (f₁ f₂ : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ) {t : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (u : Fin t → EuclideanSpace ℝ (Fin m)) :
    switchedZoegOracle f₁ f₂ μ z u = WithLp.toLp 2 (canonicalGreedySubgrad (fun S ↦ f₁ S z.snd)
      z.fst, -((t : ℝ)⁻¹ • ∑ i : Fin t, switchedGradOracle (fun y ↦ lovaszKernel f₁ z.fst y)
        (fun y ↦ lovaszKernel f₂ z.fst y) μ z.snd (u i))) := (rfl)

@[simp]
theorem switchedZoegOracle_fst {n m : ℕ}
    (f₁ f₂ : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ) {t : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (u : Fin t → EuclideanSpace ℝ (Fin m)) :
    (switchedZoegOracle f₁ f₂ μ z u).fst = canonicalGreedySubgrad (fun S ↦ f₁ S z.snd) z.fst :=
  (rfl)

@[simp]
theorem switchedZoegOracle_snd {n m : ℕ}
    (f₁ f₂ : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ) {t : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (u : Fin t → EuclideanSpace ℝ (Fin m)) :
    (switchedZoegOracle f₁ f₂ μ z u).snd = -((t : ℝ)⁻¹ • ∑ i : Fin t,
      switchedGradOracle (fun y ↦ lovaszKernel f₁ z.fst y) (fun y ↦ lovaszKernel f₂ z.fst y)
        μ z.snd (u i)) := (rfl)

/-- Batch shifted-function `ZO-EG` saddle oracle (`\label{rem:fun_change}`,
`mm_subm_conc.tex:1366`). -/
noncomputable def shiftedZoegOracle {n m : ℕ}
    (f₁ f₂ : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ) {t : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (u : Fin t → EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  WithLp.toLp 2
    (canonicalGreedySubgrad (fun S ↦ f₁ S z.snd) z.fst,
      -((t : ℝ)⁻¹ • ∑ i : Fin t, shiftedGradOracle (fun y ↦ lovaszKernel f₁ z.fst y)
        (fun y ↦ lovaszKernel f₂ z.fst y) μ z.snd (u i)))

theorem shiftedZoegOracle_def {n m : ℕ}
    (f₁ f₂ : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ) {t : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (u : Fin t → EuclideanSpace ℝ (Fin m)) :
    shiftedZoegOracle f₁ f₂ μ z u = WithLp.toLp 2 (canonicalGreedySubgrad (fun S ↦ f₁ S z.snd)
      z.fst, -((t : ℝ)⁻¹ • ∑ i : Fin t, shiftedGradOracle (fun y ↦ lovaszKernel f₁ z.fst y)
        (fun y ↦ lovaszKernel f₂ z.fst y) μ z.snd (u i))) := (rfl)

@[simp]
theorem shiftedZoegOracle_fst {n m : ℕ}
    (f₁ f₂ : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ) {t : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (u : Fin t → EuclideanSpace ℝ (Fin m)) :
    (shiftedZoegOracle f₁ f₂ μ z u).fst = canonicalGreedySubgrad (fun S ↦ f₁ S z.snd) z.fst :=
  (rfl)

@[simp]
theorem shiftedZoegOracle_snd {n m : ℕ}
    (f₁ f₂ : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ) {t : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (u : Fin t → EuclideanSpace ℝ (Fin m)) :
    (shiftedZoegOracle f₁ f₂ μ z u).snd = -((t : ℝ)⁻¹ • ∑ i : Fin t,
      shiftedGradOracle (fun y ↦ lovaszKernel f₁ z.fst y) (fun y ↦ lovaszKernel f₂ z.fst y)
        μ z.snd (u i)) := (rfl)

/-- Expected smoothed field `[g_{x, k}(z), -\nabla_y f_{\mu, k^+}^L(z)]` for the shifted-query
algorithm. -/
noncomputable def shiftedSmoothField {n m : ℕ}
    (f₁ f₂ : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  WithLp.toLp 2
    (canonicalGreedySubgrad (fun S ↦ f₁ S z.snd) z.fst,
      -(gradient (gaussianSmoothedFun μ (fun y ↦ lovaszKernel f₂ z.fst y)) z.snd))

theorem shiftedSmoothField_def {n m : ℕ}
    (f₁ f₂ : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    shiftedSmoothField f₁ f₂ μ z = WithLp.toLp 2 (canonicalGreedySubgrad (fun S ↦ f₁ S z.snd)
      z.fst, -(gradient (gaussianSmoothedFun μ (fun y ↦ lovaszKernel f₂ z.fst y)) z.snd)) :=
  (rfl)

@[simp]
theorem shiftedSmoothField_fst {n m : ℕ}
    (f₁ f₂ : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    (shiftedSmoothField f₁ f₂ μ z).fst = canonicalGreedySubgrad (fun S ↦ f₁ S z.snd) z.fst :=
  (rfl)

@[simp]
theorem shiftedSmoothField_snd {n m : ℕ}
    (f₁ f₂ : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (μ : ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    (shiftedSmoothField f₁ f₂ μ z).snd =
      -(gradient (gaussianSmoothedFun μ (fun y ↦ lovaszKernel f₂ z.fst y)) z.snd) := (rfl)

/-- Three-query online `ZO-EG` trajectory using proposal `zoegOracle (f k)` and update
`switchedZoegOracle (f k) (fPlus k)` (`\label{rem:4to3}`, `mm_subm_conc.tex:1327–1336`). -/
noncomputable def switchedZoegStates {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (f fPlus : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (h1 h2 μ : ℝ) (t : ℕ)
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ∀ _k : ℕ, ZoegStepSample m t) (k : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  genZoegStates Y hne hcomp hconv (fun _ ↦ t) (fun j ↦ zoegOracle (f j) μ)
    (fun j ↦ switchedZoegOracle (f j) (fPlus j) μ) (fun _ ↦ h1) (fun _ ↦ h2) z0 ω k

/-- Three-query online `ZO-EG` trajectory using proposal `zoegOracle (f k)` and update
`shiftedZoegOracle (f k) (fPlus k)` (`\label{rem:fun_change}`, `mm_subm_conc.tex:1364–1372`). -/
noncomputable def shiftedZoegStates {n m : ℕ} (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y)
    (f fPlus : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (h1 h2 μ : ℝ) (t : ℕ)
    (z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (ω : ∀ _k : ℕ, ZoegStepSample m t) (k : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ×
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  genZoegStates Y hne hcomp hconv (fun _ ↦ t) (fun j ↦ zoegOracle (f j) μ)
    (fun j ↦ shiftedZoegOracle (f j) (fPlus j) μ) (fun _ ↦ h1) (fun _ ↦ h2) z0 ω k

/-! ### 2. Unbiasedness, Bounded Variation, Second Moments -/

/-- Algebraically splitting `switchedGradOracle` at `g₁ y`. -/
theorem switchedGradOracle_eq_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g₁ g₂ : E → ℝ) (μ : ℝ) (y u : E) :
    switchedGradOracle g₁ g₂ μ y u =
      gaussianOnePointEst g₁ μ y u + (μ⁻¹ * (g₁ y - g₂ y)) • u := by
  simp only [switchedGradOracle_apply, NonsmoothOptimization.gaussianOnePointEst_apply]
  rw [show g₁ (y + μ • u) - g₂ y = (g₁ (y + μ • u) - g₁ y) + (g₁ y - g₂ y) by ring,
    add_smul, smul_add, mul_smul]

private lemma continuous_gaussianOnePointEst_o {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} (hg : Continuous g) (μ : ℝ) (y : E) :
    Continuous (fun u : E ↦ gaussianOnePointEst g μ y u) := by
  simp_rw [NonsmoothOptimization.gaussianOnePointEst_def]
  exact (((hg.comp (continuous_const.add (continuous_id.const_smul μ))).sub
    continuous_const).smul continuous_id).const_smul μ⁻¹

private lemma norm_gaussianOnePointEst_le_o {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) {μ : ℝ} (hμ : 0 < μ) (y u : E) :
    ‖gaussianOnePointEst g μ y u‖ ≤ (L : ℝ) * ‖u‖ ^ 2 := by
  have hd := hg.dist_le_mul (y + μ • u) y
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
    at hd
  rw [NonsmoothOptimization.gaussianOnePointEst_apply, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_inv, abs_of_pos hμ]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
    (by positivity)).trans_eq (by field_simp [hμ.ne'])

private lemma integrable_gaussianOnePointEst_o {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) {μ : ℝ} (hμ : 0 < μ) (y : E) :
    Integrable (fun u : E ↦ gaussianOnePointEst g μ y u) (stdGaussian E) :=
  ((integrable_pow_norm_stdGaussian (E := E) 2).const_mul (L : ℝ)).mono'
    (continuous_gaussianOnePointEst_o hg.continuous μ y).aestronglyMeasurable
    (Eventually.of_forall fun u ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg L.coe_nonneg (sq_nonneg _))] using
        norm_gaussianOnePointEst_le_o hg hμ y u)

/-- Unbiasedness of `switchedGradOracle` under `stdGaussian E`. -/
theorem integral_switchedGradOracle_eq_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g₁ : E → ℝ} {L : ℝ≥0} (hg₁ : LipschitzWith L g₁) (g₂ : E → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (y : E) :
    ∫ u : E, switchedGradOracle g₁ g₂ μ y u ∂stdGaussian E =
      gradient (gaussianSmoothedFun μ g₁) y := by
  have h1 := integrable_gaussianOnePointEst_o hg₁ hμ y
  have hid : Integrable (id : E → E) (stdGaussian E) := (integrable_pow_norm_stdGaussian 1).mono'
    measurable_id.aestronglyMeasurable (Eventually.of_forall fun u ↦ by simp)
  have h2 : Integrable (fun u : E ↦ (μ⁻¹ * (g₁ y - g₂ y)) • u) (stdGaussian E) := hid.smul _
  simp_rw [switchedGradOracle_eq_add]
  rw [integral_add h1 h2, integral_smul, integral_id_stdGaussian, smul_zero, add_zero,
    ← NonsmoothOptimization.gradient_gaussianSmoothedFun hg₁ hμ y]

/-- Unbiasedness of `shiftedGradOracle`: `E_u[\tilde{g}_{\mu_y,k^+}] = \nabla_y f_{\mu,k^+}^L`. -/
theorem integral_shiftedGradOracle_eq_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g₁ : E → ℝ) {g₂ : E → ℝ} {L : ℝ≥0} (hg₂ : LipschitzWith L g₂) {μ : ℝ} (hμ : 0 < μ)
    (y : E) :
    ∫ u : E, shiftedGradOracle g₁ g₂ μ y u ∂stdGaussian E =
      gradient (gaussianSmoothedFun μ g₂) y :=
  integral_switchedGradOracle_eq_gradient hg₂ g₁ hμ y

private lemma norm_switchedGradOracle_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g₁ g₂ : E → ℝ) {L : ℝ≥0} (hg₁ : LipschitzWith L g₁) {μ : ℝ} (hμ : 0 < μ) (y u : E)
    {V : ℝ} (hV : |g₁ y - g₂ y| ≤ V) :
    ‖switchedGradOracle g₁ g₂ μ y u‖ ≤ (L : ℝ) * ‖u‖ ^ 2 + (V / μ) * ‖u‖ := by
  rw [switchedGradOracle_apply, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
    abs_of_pos hμ]
  have hd := hg₁.dist_le_mul (y + μ • u) y
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hμ]
    at hd
  have hdiff : |g₁ (y + μ • u) - g₂ y| ≤ (L : ℝ) * (μ * ‖u‖) + V := by
    rw [show g₁ (y + μ • u) - g₂ y = (g₁ (y + μ • u) - g₁ y) + (g₁ y - g₂ y) by ring]
    exact (abs_add_le _ _).trans (add_le_add hd hV)
  calc μ⁻¹ * (|g₁ (y + μ • u) - g₂ y| * ‖u‖)
      ≤ μ⁻¹ * (((L : ℝ) * (μ * ‖u‖) + V) * ‖u‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)) (by positivity)
    _ = (L : ℝ) * ‖u‖ ^ 2 + (V / μ) * ‖u‖ := by field_simp [hμ.ne']

private lemma integrable_switchedGradOracle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g₁ : E → ℝ} {L : ℝ≥0} (hg₁ : LipschitzWith L g₁) (g₂ : E → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (y : E) :
    Integrable (fun u : E ↦ switchedGradOracle g₁ g₂ μ y u) (stdGaussian E) := by
  have h1 := integrable_gaussianOnePointEst_o hg₁ hμ y
  have hid : Integrable (id : E → E) (stdGaussian E) := (integrable_pow_norm_stdGaussian 1).mono'
    measurable_id.aestronglyMeasurable (Eventually.of_forall fun u ↦ by simp)
  exact (h1.add (hid.smul (μ⁻¹ * (g₁ y - g₂ y)))).congr (Eventually.of_forall fun u ↦ by
    dsimp only [Pi.add_apply, Pi.smul_apply, id_eq]
    exact (switchedGradOracle_eq_add g₁ g₂ μ y u).symm)

private lemma continuous_switchedGradOracle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g₁ : E → ℝ} (hg₁ : Continuous g₁) (g₂ : E → ℝ) (μ : ℝ) (y : E) :
    Continuous (fun u : E ↦ switchedGradOracle g₁ g₂ μ y u) := by
  simp_rw [switchedGradOracle_def]
  exact (((hg₁.comp (continuous_const.add (continuous_id.const_smul μ))).sub
    continuous_const).smul continuous_id).const_smul μ⁻¹

/-- Bounded discrete variation implies bounded Lovász-kernel variation on `unitHypercube n`. -/
theorem abs_lovaszKernel_sub_le_of_discrete {n m : ℕ}
    {f₁ f₂ : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ unitHypercube n) (y : EuclideanSpace ℝ (Fin m))
    {V : ℝ} (hV : ∀ S : Finset (Fin n), |f₁ S y - f₂ S y| ≤ V) :
    |lovaszKernel f₁ x y - lovaszKernel f₂ x y| ≤ V := by
  obtain ⟨k, w, A, _, hw0, hw1, _, hval⟩ := exists_chain_convexComb_unitHypercube hx
  rw [lovaszKernel_def, lovaszKernel_def, hval (fun S ↦ f₁ S y), hval (fun S ↦ f₂ S y),
    ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ (mul_sub (w i) _ _).symm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, hw1, one_mul]))
  rw [abs_mul, abs_of_nonneg (hw0 i)]
  exact mul_le_mul_of_nonneg_left (hV (A i)) (hw0 i)

/-- Second-moment bound for `switchedGradOracle` (`\label{rem:4to3}` in `mm_subm_conc.tex:1346`). -/
theorem integral_norm_switchedGradOracle_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g₁ : E → ℝ} {L : ℝ≥0} (hg₁ : LipschitzWith L g₁) (g₂ : E → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (y : E) {V : ℝ} (hV : |g₁ y - g₂ y| ≤ V) :
    ∫ u : E, ‖switchedGradOracle g₁ g₂ μ y u‖ ^ 2 ∂stdGaussian E ≤
      2 * (L : ℝ) ^ 2 * ((Module.finrank ℝ E : ℝ) + 4) ^ 2 +
        2 * (Module.finrank ℝ E : ℝ) * V ^ 2 / μ ^ 2 := by
  have hint_sq : Integrable (fun u : E ↦ ‖switchedGradOracle g₁ g₂ μ y u‖ ^ 2) (stdGaussian E) := by
    refine (((integrable_pow_norm_stdGaussian (E := E) 4).const_mul (2 * (L : ℝ) ^ 2)).add
      ((integrable_pow_norm_stdGaussian (E := E) 2).const_mul (2 * (V / μ) ^ 2))).mono'
      ((continuous_switchedGradOracle hg₁.continuous g₂ μ y).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    have hpt := norm_switchedGradOracle_le g₁ g₂ hg₁ hμ y u hV
    have hsq : ‖switchedGradOracle g₁ g₂ μ y u‖ ^ 2 ≤
        ((L : ℝ) * ‖u‖ ^ 2 + (V / μ) * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpt 2
    have htwo : ((L : ℝ) * ‖u‖ ^ 2 + (V / μ) * ‖u‖) ^ 2 ≤
        2 * (L : ℝ) ^ 2 * ‖u‖ ^ 4 + 2 * (V / μ) ^ 2 * ‖u‖ ^ 2 := by
      nlinarith [sq_nonneg ((L : ℝ) * ‖u‖ ^ 2 - (V / μ) * ‖u‖)]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    exact hsq.trans htwo
  have hint1 : Integrable (fun u : E ↦ ‖gaussianOnePointEst g₁ μ y u‖ ^ 2) (stdGaussian E) :=
    ((integrable_pow_norm_stdGaussian (E := E) 4).const_mul ((L : ℝ) ^ 2)).mono'
      ((continuous_gaussianOnePointEst_o hg₁.continuous μ y).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_gaussianOnePointEst_le_o hg₁ hμ y u) 2
          ).trans_eq (by ring))
  have hint2 : Integrable (fun u : E ↦ (V / μ) ^ 2 * ‖u‖ ^ 2) (stdGaussian E) :=
    (integrable_pow_norm_stdGaussian 2).const_mul _
  have hpt : ∀ u : E, ‖switchedGradOracle g₁ g₂ μ y u‖ ^ 2 ≤
      2 * ‖gaussianOnePointEst g₁ μ y u‖ ^ 2 + 2 * ((V / μ) ^ 2 * ‖u‖ ^ 2) := fun u ↦ by
    rw [switchedGradOracle_eq_add]
    have ha := norm_add_le (gaussianOnePointEst g₁ μ y u) ((μ⁻¹ * (g₁ y - g₂ y)) • u)
    have hb : ‖(μ⁻¹ * (g₁ y - g₂ y)) • u‖ ≤ (V / μ) * ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hμ]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV (by positivity))
        (norm_nonneg _)).trans_eq (by ring)
    nlinarith [norm_nonneg (gaussianOnePointEst g₁ μ y u),
      norm_nonneg ((μ⁻¹ * (g₁ y - g₂ y)) • u),
      norm_nonneg (gaussianOnePointEst g₁ μ y u + (μ⁻¹ * (g₁ y - g₂ y)) • u),
      sq_nonneg (‖gaussianOnePointEst g₁ μ y u‖ - ‖(μ⁻¹ * (g₁ y - g₂ y)) • u‖),
      sq_nonneg ((V / μ) * ‖u‖ - ‖(μ⁻¹ * (g₁ y - g₂ y)) • u‖)]
  have hmono := integral_mono hint_sq ((hint1.const_mul 2).add (hint2.const_mul 2)) hpt
  change _ ≤ ∫ u : E, (2 * ‖gaussianOnePointEst g₁ μ y u‖ ^ 2 + 2 * ((V / μ) ^ 2 * ‖u‖ ^ 2))
    ∂stdGaussian E at hmono
  rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2), integral_const_mul, integral_const_mul,
    integral_const_mul, NonsmoothOptimization.integral_norm_sq_stdGaussian] at hmono
  have h1p := NonsmoothOptimization.integral_norm_gaussianOnePointEst_sq_le hg₁ hμ y
  have hm_nn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  have h1p' : ∫ u : E, ‖gaussianOnePointEst g₁ μ y u‖ ^ 2 ∂stdGaussian E ≤
      (L : ℝ) ^ 2 * ((Module.finrank ℝ E : ℝ) + 4) ^ 2 := by
    have hfin : ((Module.finrank ℝ E : ℝ) ^ 2 + 2 * (Module.finrank ℝ E : ℝ)) * (L : ℝ) ^ 2 ≤
        (L : ℝ) ^ 2 * ((Module.finrank ℝ E : ℝ) + 4) ^ 2 := by
      nlinarith [sq_nonneg (L : ℝ), hm_nn]
    exact h1p.trans hfin
  have hlin : 2 * ((V / μ) ^ 2 * (Module.finrank ℝ E : ℝ)) =
      2 * (Module.finrank ℝ E : ℝ) * V ^ 2 / μ ^ 2 := by ring
  nlinarith

/-- Unbiasedness of `switchedZoegOracle` (`E_u[G_{k^+}(z)] = \hat{F}_k(z)`). -/
theorem integral_switchedZoegOracle_eq_zoegSmoothField {n m t : ℕ}
    (f₁ f₂ : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) {L0y : ℝ≥0}
    (hlip₁ : IsLipschitzInSecond f₁ L0y) {μ : ℝ} (hμ : 0 < μ) (ht : 1 ≤ t)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz : z.fst ∈ unitHypercube n) :
    ∫ u : Fin t → EuclideanSpace ℝ (Fin m), switchedZoegOracle f₁ f₂ μ z u
        ∂(Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) =
      zoegSmoothField f₁ μ z := by
  have h1 := integrable_switchedGradOracle (lipschitzWith_lovaszKernel_snd hlip₁ hz)
    (fun y ↦ lovaszKernel f₂ z.fst y) hμ z.snd
  have hint_i (i : Fin t) := (integrable_integral_eval_pi_o (t := t) h1 i).1
  have hint_sum : Integrable (fun u : Fin t → Vec m ↦ -((t : ℝ)⁻¹ • ∑ i : Fin t,
      switchedGradOracle (fun y ↦ lovaszKernel f₁ z.fst y) (fun y ↦ lovaszKernel f₂ z.fst y)
        μ z.snd (u i))) (gaussPi m t) :=
    ((integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).smul (t : ℝ)⁻¹).neg
  have hsum_eq : ∫ u, -((t : ℝ)⁻¹ • ∑ i : Fin t, switchedGradOracle
      (fun y ↦ lovaszKernel f₁ z.fst y) (fun y ↦ lovaszKernel f₂ z.fst y) μ z.snd (u i))
      ∂(gaussPi m t) = -(gradient (gaussianSmoothedFun μ (fun y ↦ lovaszKernel f₁ z.fst y))
      z.snd) := by
    rw [integral_neg, integral_smul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    have hev (i : Fin t) : ∫ u, switchedGradOracle (fun y ↦ lovaszKernel f₁ z.fst y)
        (fun y ↦ lovaszKernel f₂ z.fst y) μ z.snd (u i) ∂(gaussPi m t) =
        gradient (gaussianSmoothedFun μ (fun y ↦ lovaszKernel f₁ z.fst y)) z.snd := by
      rw [(integrable_integral_eval_pi_o h1 i).2,
        integral_switchedGradOracle_eq_gradient (lipschitzWith_lovaszKernel_snd hlip₁ hz) _ hμ]
    rw [Finset.sum_congr rfl fun i _ ↦ hev i, Finset.sum_const, Finset.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
      one_smul]
  have hadd : ∀ u : Fin t → Vec m, switchedZoegOracle f₁ f₂ μ z u =
      WithLp.toLp 2 (canonicalGreedySubgrad (fun S ↦ f₁ S z.snd) z.fst, 0) +
        sndProdCLM_o n m (-((t : ℝ)⁻¹ • ∑ i : Fin t, switchedGradOracle
          (fun y ↦ lovaszKernel f₁ z.fst y) (fun y ↦ lovaszKernel f₂ z.fst y) μ z.snd
          (u i))) := fun u ↦ by
    apply WithLp.ofLp_injective 2; ext <;> simp [switchedZoegOracle_def, sndProdCLM_o]
  simp_rw [hadd]
  rw [integral_add (integrable_const _) ((sndProdCLM_o n m).integrable_comp hint_sum),
    integral_const, probReal_univ, one_smul, (sndProdCLM_o n m).integral_comp_comm hint_sum,
    hsum_eq]
  apply WithLp.ofLp_injective 2; ext <;> simp [zoegSmoothField_def, sndProdCLM_o]

/-- Unbiasedness of `shiftedZoegOracle` (`E_u[\tilde{G}_{k^+}(z)] = shiftedSmoothField f₁ f₂ μ z`).
-/
theorem integral_shiftedZoegOracle_eq {n m t : ℕ}
    (f₁ f₂ : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) {L0y : ℝ≥0}
    (hlip₂ : IsLipschitzInSecond f₂ L0y) {μ : ℝ} (hμ : 0 < μ) (ht : 1 ≤ t)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz : z.fst ∈ unitHypercube n) :
    ∫ u : Fin t → EuclideanSpace ℝ (Fin m), shiftedZoegOracle f₁ f₂ μ z u
        ∂(Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) =
      shiftedSmoothField f₁ f₂ μ z := by
  have heq_f1 : ∫ u : Fin t → Vec m, shiftedZoegOracle f₁ f₂ μ z u ∂gaussPi m t =
      (∫ u : Fin t → Vec m, switchedZoegOracle f₂ f₁ μ z u ∂gaussPi m t) +
        WithLp.toLp 2 (canonicalGreedySubgrad (fun S ↦ f₁ S z.snd) z.fst -
          canonicalGreedySubgrad (fun S ↦ f₂ S z.snd) z.fst, 0) := by
    have hdiff (u : Fin t → Vec m) : shiftedZoegOracle f₁ f₂ μ z u =
        switchedZoegOracle f₂ f₁ μ z u + WithLp.toLp 2 (canonicalGreedySubgrad
          (fun S ↦ f₁ S z.snd) z.fst - canonicalGreedySubgrad (fun S ↦ f₂ S z.snd) z.fst, 0) := by
      apply WithLp.ofLp_injective 2
      ext <;> simp [shiftedZoegOracle_def, switchedZoegOracle_def,
        shiftedGradOracle_apply, switchedGradOracle_apply]
    have h1 := integrable_switchedGradOracle (lipschitzWith_lovaszKernel_snd hlip₂ hz)
      (fun y ↦ lovaszKernel f₁ z.fst y) hμ z.snd
    have hint_i (i : Fin t) := (integrable_integral_eval_pi_o (t := t) h1 i).1
    have hint_sw : Integrable (fun u : Fin t → Vec m ↦ switchedZoegOracle f₂ f₁ μ z u)
        (gaussPi m t) := by
      have hadd (u : Fin t → Vec m) : switchedZoegOracle f₂ f₁ μ z u =
          WithLp.toLp 2 (canonicalGreedySubgrad (fun S ↦ f₂ S z.snd) z.fst, 0) +
            sndProdCLM_o n m (-((t : ℝ)⁻¹ • ∑ i : Fin t, switchedGradOracle
              (fun y ↦ lovaszKernel f₂ z.fst y) (fun y ↦ lovaszKernel f₁ z.fst y) μ z.snd
              (u i))) := by
        apply WithLp.ofLp_injective 2; ext <;> simp [switchedZoegOracle_def, sndProdCLM_o]
      simp_rw [hadd]
      exact (integrable_const _).add ((sndProdCLM_o n m).integrable_comp
        (((integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).smul (t : ℝ)⁻¹).neg))
    simp_rw [hdiff]
    rw [integral_add hint_sw (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [heq_f1, integral_switchedZoegOracle_eq_zoegSmoothField f₂ f₁ hlip₂ hμ ht hz]
  apply WithLp.ofLp_injective 2; ext <;> simp [zoegSmoothField_def, shiftedSmoothField_def]

private lemma switchedGrad_batch_integrable_M (m t : ℕ) (L0y : ℝ≥0) (L0 V μ : ℝ) :
    Integrable (fun u : Fin t → Vec m ↦ L0 ^ 2 + (t : ℝ)⁻¹ * ∑ i : Fin t,
      (2 * (L0y : ℝ) ^ 2 * ‖u i‖ ^ 4 + 2 * (V / μ) ^ 2 * ‖u i‖ ^ 2)) (gaussPi m t) := by
  have hu4 (i : Fin t) := (integrable_integral_eval_pi_o (t := t)
    (integrable_pow_norm_stdGaussian (E := Vec m) 4) i).1
  have hu2 (i : Fin t) := (integrable_integral_eval_pi_o (t := t)
    (integrable_pow_norm_stdGaussian (E := Vec m) 2) i).1
  exact (integrable_const (L0 ^ 2)).add ((integrable_finsetSum Finset.univ fun i _ ↦
    ((hu4 i).const_mul (2 * (L0y : ℝ) ^ 2)).add ((hu2 i).const_mul (2 * (V / μ) ^ 2))).const_mul
    _)

private lemma switchedGrad_batch_sq_aux {n m t : ℕ} (gfst : Vec n) (f_a f_b : SFun n m)
    {L0y : ℝ≥0} {L0 V μ : ℝ} (hlip_a : IsLipschitzInSecond f_a L0y) (hμ : 0 < μ)
    {z : ZSp n m} (hz : z.fst ∈ unitHypercube n) (hgx : ‖gfst‖ ≤ L0)
    (hV : ∀ S : Finset (Fin n), |f_a S z.snd - f_b S z.snd| ≤ V) :
    (∀ u : Fin t → Vec m, ‖WithLp.toLp 2 (gfst, -((t : ℝ)⁻¹ • ∑ i : Fin t,
        switchedGradOracle (fun y ↦ lovaszKernel f_a z.fst y)
          (fun y ↦ lovaszKernel f_b z.fst y) μ z.snd (u i)))‖ ^ 2 ≤
      L0 ^ 2 + (t : ℝ)⁻¹ * ∑ i : Fin t,
        (2 * (L0y : ℝ) ^ 2 * ‖u i‖ ^ 4 + 2 * (V / μ) ^ 2 * ‖u i‖ ^ 2)) ∧
      (1 ≤ t → ∫ u : Fin t → Vec m, ‖WithLp.toLp 2 (gfst, -((t : ℝ)⁻¹ • ∑ i : Fin t,
        switchedGradOracle (fun y ↦ lovaszKernel f_a z.fst y)
          (fun y ↦ lovaszKernel f_b z.fst y) μ z.snd (u i)))‖ ^ 2 ∂gaussPi m t ≤
        L0 ^ 2 + 2 * (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2 + 2 * (m : ℝ) * V ^ 2 / μ ^ 2) := by
  let gSw := switchedGradOracle (fun y ↦ lovaszKernel f_a z.fst y)
    (fun y ↦ lovaszKernel f_b z.fst y) μ z.snd
  have hVlov := abs_lovaszKernel_sub_le_of_discrete hz z.snd hV
  have hg_pt (u : Vec m) :
      ‖gSw u‖ ^ 2 ≤ 2 * (L0y : ℝ) ^ 2 * ‖u‖ ^ 4 + 2 * (V / μ) ^ 2 * ‖u‖ ^ 2 := by
    have hpt := norm_switchedGradOracle_le _ _ (lipschitzWith_lovaszKernel_snd hlip_a hz) hμ z.snd
      u hVlov
    exact (pow_le_pow_left₀ (norm_nonneg _) hpt 2).trans (by
      nlinarith [sq_nonneg ((L0y : ℝ) * ‖u‖ ^ 2 - (V / μ) * ‖u‖)])
  have hpt1 (u : Fin t → Vec m) :
      ‖WithLp.toLp 2 (gfst, -((t : ℝ)⁻¹ • ∑ i : Fin t, gSw (u i)))‖ ^ 2 ≤
        L0 ^ 2 + (t : ℝ)⁻¹ * ∑ i : Fin t, ‖gSw (u i)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖gfst‖ ^ 2 + ‖-((t : ℝ)⁻¹ • ∑ i : Fin t, gSw (u i))‖ ^ 2 ≤ _
    rw [norm_neg]
    refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) hgx 2) ?_
    simpa only [Finset.card_univ, Fintype.card_fin] using
      norm_finset_avg_sq_le Finset.univ (fun i : Fin t ↦ gSw (u i))
  refine ⟨fun u ↦ (hpt1 u).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ hg_pt (u i)) (by positivity))), fun ht ↦ ?_⟩
  have hint_v : Integrable (fun v : Vec m ↦ ‖gSw v‖ ^ 2) (stdGaussian (Vec m)) :=
    (((integrable_pow_norm_stdGaussian (E := Vec m) 4).const_mul (2 * (L0y : ℝ) ^ 2)).add
      ((integrable_pow_norm_stdGaussian (E := Vec m) 2).const_mul (2 * (V / μ) ^ 2))).mono'
      ((continuous_switchedGradOracle (lipschitzWith_lovaszKernel_snd hlip_a hz).continuous _ μ
        z.snd).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
        exact hg_pt v)
  have hint_i (i : Fin t) := (integrable_integral_eval_pi_o (t := t) hint_v i).1
  have hcont_sw : Continuous (fun u : Fin t → Vec m ↦
      WithLp.toLp 2 (gfst, -((t : ℝ)⁻¹ • ∑ i : Fin t, gSw (u i)))) :=
    (WithLp.prod_continuous_toLp 2 (Vec n) (Vec m)).comp
      (continuous_const.prodMk (((continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_switchedGradOracle (lipschitzWith_lovaszKernel_snd hlip_a hz).continuous
          (fun y ↦ lovaszKernel f_b z.fst y) μ z.snd).comp (continuous_apply i)).const_smul
        (t : ℝ)⁻¹).neg))
  have hint_sw : Integrable (fun u : Fin t → Vec m ↦
      ‖WithLp.toLp 2 (gfst, -((t : ℝ)⁻¹ • ∑ i : Fin t, gSw (u i)))‖ ^ 2) (gaussPi m t) :=
    ((integrable_const (L0 ^ 2)).add ((integrable_finsetSum Finset.univ fun i _ ↦
      hint_i i).const_mul (t : ℝ)⁻¹)).mono'
      (hcont_sw.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
        exact hpt1 u)
  have hsq1 := integral_norm_switchedGradOracle_sq_le (lipschitzWith_lovaszKernel_snd hlip_a hz)
    (fun y ↦ lovaszKernel f_b z.fst y) hμ z.snd hVlov
  rw [finrank_euclideanSpace_fin] at hsq1
  calc ∫ u, ‖WithLp.toLp 2 (gfst, -((t : ℝ)⁻¹ • ∑ i : Fin t, gSw (u i)))‖ ^ 2 ∂(gaussPi m t)
      ≤ ∫ u, (L0 ^ 2 + (t : ℝ)⁻¹ * ∑ i : Fin t, ‖gSw (u i)‖ ^ 2) ∂(gaussPi m t) :=
        integral_mono hint_sw ((integrable_const _).add ((integrable_finsetSum Finset.univ
          fun i _ ↦ hint_i i).const_mul _)) hpt1
    _ = L0 ^ 2 + (t : ℝ)⁻¹ * ∑ i : Fin t, ∫ u, ‖gSw (u i)‖ ^ 2 ∂(gaussPi m t) := by
        rw [integral_add (integrable_const _) ((integrable_finsetSum Finset.univ fun i _ ↦
          hint_i i).const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    _ ≤ L0 ^ 2 + (t : ℝ)⁻¹ * ∑ _i : Fin t, (2 * (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2 +
          2 * (m : ℝ) * V ^ 2 / μ ^ 2) := by
        gcongr with i _; rw [(integrable_integral_eval_pi_o hint_v i).2]; exact hsq1
    _ = L0 ^ 2 + 2 * (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2 + 2 * (m : ℝ) * V ^ 2 / μ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul, add_assoc]

/-- Second-moment bound `\label{eq:Gnew}` (`L_0^2 + 2 L_{0y}^2 (m + 4)^2 + 2 m V^2 / μ^2`) for
`switchedZoegOracle` (`\label{rem:4to3}`, `mm_subm_conc.tex:1353`). -/
theorem integral_norm_switchedZoegOracle_sq_le {n m t : ℕ}
    (f₁ f₂ : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) {L0y : ℝ≥0} {L0 V : ℝ}
    (hlip₁ : IsLipschitzInSecond f₁ L0y) {μ : ℝ} (hμ : 0 < μ) (ht : 1 ≤ t)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz : z.fst ∈ unitHypercube n)
    (hgx : ‖canonicalGreedySubgrad (fun S ↦ f₁ S z.snd) z.fst‖ ≤ L0)
    (hV : ∀ S : Finset (Fin n), |f₁ S z.snd - f₂ S z.snd| ≤ V) :
    ∫ u : Fin t → EuclideanSpace ℝ (Fin m), ‖switchedZoegOracle f₁ f₂ μ z u‖ ^ 2
        ∂(Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) ≤
      L0 ^ 2 + 2 * (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2 + 2 * (m : ℝ) * V ^ 2 / μ ^ 2 :=
  (switchedGrad_batch_sq_aux (canonicalGreedySubgrad (fun S ↦ f₁ S z.snd) z.fst) f₁ f₂ hlip₁ hμ
    hz hgx hV).2 ht

/-- Second-moment bound for `shiftedZoegOracle`. -/
theorem integral_norm_shiftedZoegOracle_sq_le {n m t : ℕ}
    (f₁ f₂ : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) {L0y : ℝ≥0} {L0 V : ℝ}
    (hlip₂ : IsLipschitzInSecond f₂ L0y) {μ : ℝ} (hμ : 0 < μ) (ht : 1 ≤ t)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz : z.fst ∈ unitHypercube n)
    (hgx : ‖canonicalGreedySubgrad (fun S ↦ f₁ S z.snd) z.fst‖ ≤ L0)
    (hV : ∀ S : Finset (Fin n), |f₁ S z.snd - f₂ S z.snd| ≤ V) :
    ∫ u : Fin t → EuclideanSpace ℝ (Fin m), ‖shiftedZoegOracle f₁ f₂ μ z u‖ ^ 2
        ∂(Measure.pi fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin m))) ≤
      L0 ^ 2 + 2 * (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2 + 2 * (m : ℝ) * V ^ 2 / μ ^ 2 :=
  (switchedGrad_batch_sq_aux (canonicalGreedySubgrad (fun S ↦ f₁ S z.snd) z.fst) f₂ f₁ hlip₂ hμ
    hz hgx fun S ↦ abs_sub_comm (f₁ S z.snd) (f₂ S z.snd) ▸ hV S).2 ht

/-! ### 3. Switched-Query Convergence, $O((N+1)^{3/4})$ Upper Rate, and Tight Lower Bound -/

private lemma measurable_switchedZoegOracle_p {n m t : ℕ} {f₁ f₂ : SFun n m}
    (hcont₁ : ∀ S, Continuous (fun y ↦ f₁ S y)) (hcont₂ : ∀ S, Continuous (fun y ↦ f₂ S y))
    (μ : ℝ) :
    Measurable (fun p : ZSp n m × (Fin t → Vec m) ↦ switchedZoegOracle f₁ f₂ μ p.1 p.2) := by
  let D := ZSp n m × (Fin t → Vec m)
  have hf : Continuous (fun p : ZSp n m × Vec m ↦ p.1.fst) :=
    continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_fst)
  have hs : Continuous (fun p : ZSp n m × Vec m ↦ p.1.snd) :=
    continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_fst)
  have hcont_g : Continuous (fun p : ZSp n m × Vec m ↦
      switchedGradOracle (fun y ↦ lovaszKernel f₁ p.1.fst y)
        (fun y ↦ lovaszKernel f₂ p.1.fst y) μ p.1.snd p.2) := by
    simp_rw [switchedGradOracle_def]
    exact (((continuous_lovaszKernel hcont₁).comp (hf.prodMk (hs.add (continuous_snd.const_smul
      μ)))).sub ((continuous_lovaszKernel hcont₂).comp (hf.prodMk hs))).smul
      continuous_snd |>.const_smul μ⁻¹
  have hm1 := (measurable_canonicalGreedySubgrad_uncurry hcont₁).comp
    (measurable_fst : Measurable (Prod.fst : D → _))
  have hm2 := ((Finset.measurable_sum Finset.univ fun i _ ↦ hcont_g.measurable.comp
    ((measurable_fst : Measurable (Prod.fst : D → _)).prodMk
      ((measurable_pi_apply i).comp (measurable_snd : Measurable (Prod.snd : D → _))))).const_smul
    (t : ℝ)⁻¹).neg
  rw [show (fun p : D ↦ switchedZoegOracle f₁ f₂ μ p.1 p.2) = fun p ↦ WithLp.toLp 2
      (canonicalGreedySubgrad (fun S ↦ f₁ S p.1.snd) p.1.fst,
        -((t : ℝ)⁻¹ • ∑ i : Fin t, switchedGradOracle (fun y ↦ lovaszKernel f₁ p.1.fst y)
          (fun y ↦ lovaszKernel f₂ p.1.fst y) μ p.1.snd (p.2 i)))
    from funext fun p ↦ switchedZoegOracle_def f₁ f₂ μ p.1 p.2]
  exact (WithLp.prod_continuous_toLp 2 _ _).measurable.comp (hm1.prodMk hm2)

private lemma prop_moments_p {n m t : ℕ} {Y : Set (Vec m)} {f : SFun n m} {L0y : ℝ≥0} {L0 : ℝ}
    (hlip : IsLipschitzInSecond f L0y)
    (hgreedy : ∀ z ∈ ProdZ (n := n) Y, ‖canonicalGreedySubgrad (fun S ↦ f S z.snd) z.fst‖ ≤ L0)
    {μ : ℝ} (hμ : 0 < μ) (ht : 1 ≤ t) :
    let MProp : (Fin t → Vec m) → ℝ := fun u ↦
      1 + (L0 ^ 2 + (L0y : ℝ) ^ 2 * (t : ℝ)⁻¹ * ∑ i : Fin t, ‖u i‖ ^ 4)
    Integrable MProp (gaussPi m t) ∧
      (∀ z ∈ ProdZ (n := n) Y, ∀ u : Fin t → Vec m, ‖zoegOracle f μ z u‖ ≤ MProp u) ∧
      (∀ z ∈ ProdZ (n := n) Y, ∫ u : Fin t → Vec m, ‖zoegOracle f μ z u‖ ∂gaussPi m t ≤
        Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2)) := by
  have hu4 (i : Fin t) := (integrable_integral_eval_pi_o (t := t)
    (integrable_pow_norm_stdGaussian (E := Vec m) 4) i).1
  refine ⟨(integrable_const (1 + L0 ^ 2)).add ((integrable_finsetSum Finset.univ fun i _ ↦
      hu4 i).const_mul ((L0y : ℝ) ^ 2 * (t : ℝ)⁻¹)) |>.congr (Eventually.of_forall fun u ↦ by
      dsimp only [Pi.add_apply]; ring), fun z hz u ↦ ?_, fun z hz ↦
    integral_norm_zoegOracle_le hlip hμ ht hz.1 (hgreedy z hz)⟩
  have h1 : ‖zoegOracle f μ z u‖ ≤ 1 + ‖zoegOracle f μ z u‖ ^ 2 := by
    nlinarith [sq_nonneg (‖zoegOracle f μ z u‖ - 1)]
  refine h1.trans (add_le_add le_rfl ?_)
  rw [WithLp.prod_norm_sq_eq_of_L2, zoegOracle_fst, zoegOracle_snd, norm_neg]
  refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hgreedy z hz) 2) ?_
  have havg := norm_finset_avg_sq_le Finset.univ (fun i : Fin t ↦
    gaussianOnePointEst (fun y ↦ lovaszKernel f z.fst y) μ z.snd (u i))
  simp only [Finset.card_univ, Fintype.card_fin] at havg
  have hsum : ∑ i : Fin t, ‖gaussianOnePointEst (fun y ↦ lovaszKernel f z.fst y) μ z.snd
      (u i)‖ ^ 2 ≤ (L0y : ℝ) ^ 2 * ∑ i : Fin t, ‖u i‖ ^ 4 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hn : ‖gaussianOnePointEst (fun y ↦ lovaszKernel f z.fst y) μ z.snd (u i)‖ ≤
        (L0y : ℝ) * ‖u i‖ ^ 2 := by
      have hd := (lipschitzWith_lovaszKernel_snd hlip hz.1).dist_le_mul (z.snd + μ • u i) z.snd
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hμ] at hd
      rw [NonsmoothOptimization.gaussianOnePointEst_apply, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_inv, abs_of_pos hμ]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
        (by positivity)).trans_eq (by field_simp [hμ.ne'])
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (by ring)
  exact havg.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring))

private lemma upd_envelope_p {n m t : ℕ} {Y : Set (Vec m)} {f₁ f₂ : SFun n m} {L0y : ℝ≥0}
    {L0 V μ : ℝ} (hlip : IsLipschitzInSecond f₁ L0y)
    (hgreedy : ∀ z ∈ ProdZ (n := n) Y, ‖canonicalGreedySubgrad (fun S ↦ f₁ S z.snd) z.fst‖ ≤ L0)
    (hμ : 0 < μ) (hV : ∀ z ∈ ProdZ (n := n) Y, ∀ S, |f₁ S z.snd - f₂ S z.snd| ≤ V) :
    let MSq : (Fin t → Vec m) → ℝ := fun u ↦ L0 ^ 2 + (t : ℝ)⁻¹ * ∑ i : Fin t,
      (2 * (L0y : ℝ) ^ 2 * ‖u i‖ ^ 4 + 2 * (V / μ) ^ 2 * ‖u i‖ ^ 2)
    Integrable MSq (gaussPi m t) ∧ ∀ z ∈ ProdZ (n := n) Y, ∀ u : Fin t → Vec m,
      ‖switchedZoegOracle f₁ f₂ μ z u‖ ^ 2 ≤ MSq u :=
  ⟨switchedGrad_batch_integrable_M m t L0y L0 V μ, fun z hz u ↦
    (switchedGrad_batch_sq_aux (canonicalGreedySubgrad (fun S ↦ f₁ S z.snd) z.fst) f₁ f₂ hlip hμ
      hz.1 (hgreedy z hz) (hV z hz)).1 u⟩

/-- Remark `\ref{rem:4to3}`: expected online duality-gap bound for `switchedZoegStates`
under `\label{ass:V}` (`|f_k(S, y) - f_{k^+}(S, y)| ≤ V`) and `\label{eq:Gnew}`. -/
theorem th_on_switched_dualityGap {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (N : ℕ) {f fPlus : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (hcontPlus : ∀ j S, Continuous (fun y ↦ fPlus j S y))
    (hf : ∀ k ≤ N, IsSubmodularConcave (f k)) {L0y : ℝ≥0} {L0 V : ℝ}
    (hlip : ∀ k ≤ N, IsLipschitzInSecond (f k) L0y)
    (hgreedy : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ‖canonicalGreedySubgrad (fun S ↦ f k S z.snd) z.fst‖ ≤ L0)
    (hV : ∀ k ≤ N, ∀ S : Finset (Fin n), ∀ y, |f k S y - fPlus k S y| ≤ V)
    {h1 h2 μ : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hμ : 0 < μ) {t : ℕ} (ht : 1 ≤ t)
    {Dy : ℝ} (hDy : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, dist y₁ y₂ ≤ Dy)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zHat := fun ω k ↦ (switchedZoegStates Y hne hcomp hconv f fPlus h1 h2 μ t z0 ω k).2
    let barZ := fun k ω ↦ genOnlineBestResponse Y hne hcomp hconv hY_comp (fun _ ↦ t)
      (fun j ↦ zoegOracle (f j) μ) (fun j ↦ switchedZoegOracle (f j) (fPlus j) μ) f hcont
      (fun _ ↦ h1) (fun _ ↦ h2) z0 k ω
    let Dz := Real.sqrt ((n : ℝ) + Dy ^ 2)
    let B := ((∫ ω, ‖z0 - barZ 0 ω‖ ^ 2 ∂P) +
        3 * Dz * ∫ ω, pathLength (fun k ↦ barZ k ω) N ∂P) / (2 * h2 * (N + 1 : ℝ)) +
      (h2 / 2 * (L0 ^ 2 + 2 * (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2 + 2 * (m : ℝ) * V ^ 2 / μ ^ 2) +
        h1 * (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) + μ * (L0y : ℝ) * Real.sqrt m)
    0 ≤ ((N + 1 : ℝ)⁻¹) * ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P ∧
      ((N + 1 : ℝ)⁻¹) * ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P ≤ B ∧
      0 ≤ ((N + 1 : ℝ)⁻¹) * ∫ ω, tauOnlineDualityGap Y f (fun k ↦ levelSet (zHat ω k).fst)
        (fun k ↦ (zHat ω k).snd) N ∂P ∧
      ((N + 1 : ℝ)⁻¹) * ∫ ω, tauOnlineDualityGap Y f (fun k ↦ levelSet (zHat ω k).fst)
        (fun k ↦ (zHat ω k).snd) N ∂P ≤ B := by
  let Q₁ : ℝ := L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2
  let S : ℝ := Real.sqrt Q₁
  have hSS : S * S = Q₁ := Real.mul_self_sqrt (by positivity)
  have hgen := gen_online_dualityGap_le hne hcomp hconv hY_comp N (fun _ ↦ t)
    (GProp := fun j ↦ zoegOracle (f j) μ)
    (GUpd := fun j ↦ switchedZoegOracle (f j) (fPlus j) μ)
    (fun j ↦ measurable_zoegOracle_uncurry (hcont j) μ)
    (fun j ↦ measurable_switchedZoegOracle_p (hcont j) (hcontPlus j) μ)
    hcont hh1 hh2 hDy hz0 (fun k ↦ zoegSmoothField (f k) μ)
    (fun k hk ↦ measurable_zoegSmoothField (hlip k hk) hμ)
    (QUpd := L0 ^ 2 + 2 * (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2 + 2 * (m : ℝ) * V ^ 2 / μ ^ 2)
    (SProp := S) (SUpd := S) (bias := μ * (L0y : ℝ) * Real.sqrt m) (Real.sqrt_nonneg _)
    (fun k hk z hz ↦ integral_switchedZoegOracle_eq_zoegSmoothField (f k) (fPlus k) (hlip k hk)
      hμ ht hz.1)
    (fun k hk z hz ↦ norm_zoegSmoothField_le (hlip k hk) μ hz.1 (hgreedy k hk z hz))
    (fun k u ↦ L0 ^ 2 + (t : ℝ)⁻¹ * ∑ i : Fin t,
      (2 * (L0y : ℝ) ^ 2 * ‖u i‖ ^ 4 + 2 * (V / μ) ^ 2 * ‖u i‖ ^ 2))
    (fun k hk ↦ (upd_envelope_p (Y := Y) (hlip k hk) (hgreedy k hk) hμ
      (fun z _ S ↦ hV k hk S z.snd)).1)
    (fun k hk z hz u ↦ (upd_envelope_p (Y := Y) (hlip k hk) (hgreedy k hk) hμ
      (fun z' _ S ↦ hV k hk S z'.snd)).2 z hz u)
    (fun k hk z hz ↦ integral_norm_switchedZoegOracle_sq_le (f k) (fPlus k) (hlip k hk) hμ ht hz.1
      (hgreedy k hk z hz) fun S ↦ hV k hk S z.snd)
    (fun _ u ↦ 1 + (L0 ^ 2 + (L0y : ℝ) ^ 2 * (t : ℝ)⁻¹ * ∑ i : Fin t, ‖u i‖ ^ 4))
    (fun k hk ↦ (prop_moments_p (Y := Y) (hlip k hk) (hgreedy k hk) hμ ht).1)
    (fun k hk z hz u ↦ (prop_moments_p (Y := Y) (hlip k hk) (hgreedy k hk) hμ ht).2.1 z hz u)
    (fun k hk z hz ↦ (prop_moments_p (Y := Y) (hlip k hk) (hgreedy k hk) hμ ht).2.2 z hz)
    (fun k hk z hz w ↦ lovaszKernel_sub_le_inner_zoegSmoothField (hf k hk) (hlip k hk) hμ hz.1 w)
  rw [hSS] at hgen
  dsimp only [S, Q₁] at hgen ⊢
  simpa only [switchedZoegStates] using hgen

/-- Three-quarter rate algebra for `μ = (N+1)^{-1/4}`, `h2 = (N+1)^{-3/4}`, `0 < h1 ≤ h2`. -/
private lemma rpow_three_quarters_bound {A Q0 Q1 mV2 L0m N1 h1 h2 μ : ℝ}
    (hQ0 : 0 ≤ Q0) (hQ1 : 0 ≤ Q1) (hN1 : 1 ≤ N1) (hh1 : h1 ≤ N1 ^ (-(3 / 4 : ℝ)))
    (hh2 : h2 = N1 ^ (-(3 / 4 : ℝ))) (hμ : μ = N1 ^ (-(1 / 4 : ℝ))) :
    N1 * (A / (2 * h2 * N1) + (h2 / 2 * (Q0 + 2 * mV2 / μ ^ 2) + h1 * Q1 + μ * L0m)) ≤
      (A / 2 + Q0 / 2 + mV2 + Q1 + L0m) * N1 ^ (3 / 4 : ℝ) := by
  have hNp : 0 < N1 := by linarith
  have h14_le : N1 ^ (1 / 4 : ℝ) ≤ N1 ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hprod1 : N1 * N1 ^ (-(3 / 4 : ℝ)) = N1 ^ (1 / 4 : ℝ) := by
    nth_rw 1 [← Real.rpow_one N1]; rw [← Real.rpow_add hNp]; norm_num
  have hprod2 : N1 * (N1 ^ (-(3 / 4 : ℝ)) / (N1 ^ (-(1 / 4 : ℝ))) ^ 2) = N1 ^ (3 / 4 : ℝ) := by
    have hsq : (N1 ^ (-(1 / 4 : ℝ))) ^ 2 = N1 ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNp.le]; norm_num
    rw [hsq, ← Real.rpow_sub hNp]; nth_rw 1 [← Real.rpow_one N1]
    rw [← Real.rpow_add hNp]; norm_num
  have hprod3 : N1 * N1 ^ (-(1 / 4 : ℝ)) = N1 ^ (3 / 4 : ℝ) := by
    nth_rw 1 [← Real.rpow_one N1]; rw [← Real.rpow_add hNp]; norm_num
  have ht1 : N1 * (A / (2 * h2 * N1)) = (A / 2) * N1 ^ (3 / 4 : ℝ) := by
    rw [hh2, Real.rpow_neg hNp.le, div_eq_mul_inv, mul_inv, mul_inv, inv_inv]
    calc N1 * (A * (2⁻¹ * N1 ^ (3 / 4 : ℝ) * N1⁻¹)) = (A / 2) * N1 ^ (3 / 4 : ℝ) * (N1 * N1⁻¹) :=
          by ring
      _ = (A / 2) * N1 ^ (3 / 4 : ℝ) := by rw [mul_inv_cancel₀ hNp.ne', mul_one]
  have ht2 : N1 * (h2 / 2 * Q0) ≤ (Q0 / 2) * N1 ^ (3 / 4 : ℝ) := by
    rw [hh2, show N1 * (N1 ^ (-(3 / 4 : ℝ)) / 2 * Q0) = (Q0 / 2) * (N1 * N1 ^ (-(3 / 4 : ℝ)))
      by ring, hprod1]
    exact mul_le_mul_of_nonneg_left h14_le (by positivity)
  have ht3 : N1 * (h2 / 2 * (2 * mV2 / μ ^ 2)) = mV2 * N1 ^ (3 / 4 : ℝ) := by
    rw [hh2, hμ, show N1 * (N1 ^ (-(3 / 4 : ℝ)) / 2 * (2 * mV2 / (N1 ^ (-(1 / 4 : ℝ))) ^ 2)) =
      mV2 * (N1 * (N1 ^ (-(3 / 4 : ℝ)) / (N1 ^ (-(1 / 4 : ℝ))) ^ 2)) by ring, hprod2]
  have ht4 : N1 * (h1 * Q1) ≤ Q1 * N1 ^ (3 / 4 : ℝ) := by
    calc N1 * (h1 * Q1) ≤ N1 * (N1 ^ (-(3 / 4 : ℝ)) * Q1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh1 hQ1) hNp.le
      _ = Q1 * (N1 * N1 ^ (-(3 / 4 : ℝ))) := by ring
      _ = Q1 * N1 ^ (1 / 4 : ℝ) := by rw [hprod1]
      _ ≤ Q1 * N1 ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_left h14_le hQ1
  have ht5 : N1 * (μ * L0m) = L0m * N1 ^ (3 / 4 : ℝ) := by
    rw [hμ, show N1 * (N1 ^ (-(1 / 4 : ℝ)) * L0m) = L0m * (N1 * N1 ^ (-(1 / 4 : ℝ))) by ring,
      hprod3]
  linarith [show N1 * (A / (2 * h2 * N1) + (h2 / 2 * (Q0 + 2 * mV2 / μ ^ 2) + h1 * Q1 + μ * L0m))
    = N1 * (A / (2 * h2 * N1)) + N1 * (h2 / 2 * Q0) + N1 * (h2 / 2 * (2 * mV2 / μ ^ 2)) +
      N1 * (h1 * Q1) + N1 * (μ * L0m) by ring]

/-- Correct $O((N+1)^{3/4})$ expected online duality-gap rate for `switchedZoegStates` at
`μ = (N+1)^{-1/4}`, `h_2 = (N+1)^{-3/4}`, `0 < h_1 ≤ (N+1)^{-3/4}`. -/
theorem th_on_switched_rate_three_quarters {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (N : ℕ) {f fPlus : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (hcontPlus : ∀ j S, Continuous (fun y ↦ fPlus j S y))
    (hf : ∀ k ≤ N, IsSubmodularConcave (f k)) {L0y : ℝ≥0} {L0 V : ℝ}
    (hlip : ∀ k ≤ N, IsLipschitzInSecond (f k) L0y)
    (hgreedy : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ‖canonicalGreedySubgrad (fun S ↦ f k S z.snd) z.fst‖ ≤ L0)
    (hV : ∀ k ≤ N, ∀ S : Finset (Fin n), ∀ y, |f k S y - fPlus k S y| ≤ V)
    {Dy : ℝ} (hDy : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, dist y₁ y₂ ≤ Dy)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y) {t : ℕ} (ht : 1 ≤ t)
    {h1 h2 μ : ℝ} (hh1_pos : 0 < h1) (hh1_le : h1 ≤ ((N : ℝ) + 1) ^ (-(3 / 4 : ℝ)))
    (hh2_eq : h2 = ((N : ℝ) + 1) ^ (-(3 / 4 : ℝ)))
    (hμ_eq : μ = ((N : ℝ) + 1) ^ (-(1 / 4 : ℝ))) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zHat := fun ω k ↦ (switchedZoegStates Y hne hcomp hconv f fPlus h1 h2 μ t z0 ω k).2
    let barZ := fun k ω ↦ genOnlineBestResponse Y hne hcomp hconv hY_comp (fun _ ↦ t)
      (fun j ↦ zoegOracle (f j) μ) (fun j ↦ switchedZoegOracle (f j) (fPlus j) μ) f hcont
      (fun _ ↦ h1) (fun _ ↦ h2) z0 k ω
    let Dz := Real.sqrt ((n : ℝ) + Dy ^ 2)
    let A := (∫ ω, ‖z0 - barZ 0 ω‖ ^ 2 ∂P) + 3 * Dz * ∫ ω, pathLength (fun k ↦ barZ k ω) N ∂P
    let Q0 := L0 ^ 2 + 2 * (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2
    let Q1 := L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2
    let U := (A / 2 + Q0 / 2 + (m : ℝ) * V ^ 2 + Q1 + (L0y : ℝ) * Real.sqrt m) *
      ((N : ℝ) + 1) ^ (3 / 4 : ℝ)
    0 ≤ ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P ∧
      ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P ≤ U ∧
      0 ≤ ∫ ω, tauOnlineDualityGap Y f (fun k ↦ levelSet (zHat ω k).fst)
        (fun k ↦ (zHat ω k).snd) N ∂P ∧
      ∫ ω, tauOnlineDualityGap Y f (fun k ↦ levelSet (zHat ω k).fst)
        (fun k ↦ (zHat ω k).snd) N ∂P ≤ U := by
  dsimp only
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hh2_pos : 0 < h2 := by rw [hh2_eq]; exact Real.rpow_pos_of_pos (by linarith) _
  have hμ_pos : 0 < μ := by rw [hμ_eq]; exact Real.rpow_pos_of_pos (by linarith) _
  have hgap := th_on_switched_dualityGap hne hcomp hconv hY_comp N hcont hcontPlus hf hlip hgreedy
    hV hh1_pos hh2_pos hμ_pos ht hDy hz0
  dsimp only at hgap
  let barZ := fun k ω ↦ genOnlineBestResponse Y hne hcomp hconv hY_comp (fun _ ↦ t)
    (fun j ↦ zoegOracle (f j) μ) (fun j ↦ switchedZoegOracle (f j) (fPlus j) μ) f hcont
    (fun _ ↦ h1) (fun _ ↦ h2) z0 k ω
  let Aval : ℝ := (∫ ω, ‖z0 - barZ 0 ω‖ ^ 2 ∂zoegMeasure m (fun _ ↦ t)) +
    3 * Real.sqrt ((n : ℝ) + Dy ^ 2) *
      ∫ ω, pathLength (fun k ↦ barZ k ω) N ∂zoegMeasure m (fun _ ↦ t)
  have halg := rpow_three_quarters_bound (A := Aval)
    (Q0 := L0 ^ 2 + 2 * (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2)
    (Q1 := L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2)
    (mV2 := (m : ℝ) * V ^ 2) (L0m := (L0y : ℝ) * Real.sqrt m)
    (by positivity) (by positivity) hN1 hh1_le hh2_eq hμ_eq
  rw [show (2 : ℝ) * ((m : ℝ) * V ^ 2) = 2 * (m : ℝ) * V ^ 2 by ring,
    ← mul_assoc μ (L0y : ℝ) (Real.sqrt m)] at halg
  have hmul : ∀ X : ℝ, 0 ≤ ((N : ℝ) + 1)⁻¹ * X → ((N : ℝ) + 1)⁻¹ * X ≤ _ →
      0 ≤ X ∧ X ≤ _ := fun X hX0 hX1 ↦
    ⟨(mul_nonneg_iff_of_pos_left (by positivity)).mp hX0,
      ((mul_le_mul_of_nonneg_left hX1 (by positivity)).trans_eq'
        (by field_simp [(by linarith : (N : ℝ) + 1 ≠ 0)])).trans halg⟩
  exact ⟨(hmul _ hgap.1 hgap.2.1).1, (hmul _ hgap.1 hgap.2.1).2,
    (hmul _ hgap.2.2.1 hgap.2.2.2).1, (hmul _ hgap.2.2.1 hgap.2.2.2).2⟩

/-- Tight `Ω((N+1)^{3/4})` lower bound on the switched-oracle bound over ALL `h_1, h_2, μ > 0`,
via double AM–GM. -/
theorem switched_rate_lower_bound_three_quarters {A Q0 Q1 V L0y : ℝ}
    (hA : 0 ≤ A) (hQ0 : 0 ≤ Q0) (hQ1 : 0 ≤ Q1) (hL0y : 0 ≤ L0y) (m N : ℕ)
    {h1 h2 μ : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hμ : 0 < μ) :
    2 * Real.sqrt (Real.sqrt (2 * A * (m : ℝ) ^ 2 * V ^ 2 * L0y ^ 2 * ((N : ℝ) + 1) ^ 3)) ≤
      ((N : ℝ) + 1) * (A / (2 * h2 * ((N : ℝ) + 1)) +
        (h2 / 2 * (Q0 + 2 * (m : ℝ) * V ^ 2 / μ ^ 2) + h1 * Q1 + μ * L0y * Real.sqrt m)) := by
  let N1 : ℝ := (N : ℝ) + 1
  have hN1 : 0 < N1 := by positivity
  let t1 : ℝ := A / (2 * h2); let t2 : ℝ := N1 * h2 * (m : ℝ) * V ^ 2 / μ ^ 2
  let t3 : ℝ := N1 * μ * L0y * Real.sqrt m
  have ht1 : 0 ≤ t1 := by positivity
  have ht2 : 0 ≤ t2 := by positivity
  have ht3 : 0 ≤ t3 := by positivity
  have ham1 : 2 * Real.sqrt (t1 * t2) ≤ t1 + t2 := by
    rw [Real.sqrt_mul ht1]
    nlinarith [sq_nonneg (Real.sqrt t1 - Real.sqrt t2), Real.mul_self_sqrt ht1,
      Real.mul_self_sqrt ht2]
  have ham2 : 2 * Real.sqrt ((2 * Real.sqrt (t1 * t2)) * t3) ≤ (2 * Real.sqrt (t1 * t2)) + t3 := by
    rw [Real.sqrt_mul (by positivity)]
    nlinarith [sq_nonneg (Real.sqrt (2 * Real.sqrt (t1 * t2)) - Real.sqrt t3),
      Real.mul_self_sqrt (by positivity : 0 ≤ 2 * Real.sqrt (t1 * t2)), Real.mul_self_sqrt ht3]
  have hprod : (2 * Real.sqrt (t1 * t2)) * t3 =
      Real.sqrt (2 * A * (m : ℝ) ^ 2 * V ^ 2 * L0y ^ 2 * N1 ^ 3) := by
    symm; rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 * Real.sqrt (t1 * t2)) * t3)]
    congr 1; symm
    calc ((2 * Real.sqrt (t1 * t2)) * t3) ^ 2 = 4 * (Real.sqrt (t1 * t2)) ^ 2 * t3 ^ 2 := by ring
      _ = 4 * (t1 * t2) * t3 ^ 2 := by rw [Real.sq_sqrt (mul_nonneg ht1 ht2)]
      _ = 2 * A * (m : ℝ) ^ 2 * V ^ 2 * L0y ^ 2 * N1 ^ 3 := by
          dsimp only [t1, t2, t3]
          have hm_sq : (Real.sqrt m) ^ 2 = m := Real.sq_sqrt (Nat.cast_nonneg m)
          field_simp [hh2.ne', hμ.ne']; rw [hm_sq]; ring
  have hrhs : t1 + t2 + t3 ≤ N1 * (A / (2 * h2 * N1) +
      (h2 / 2 * (Q0 + 2 * (m : ℝ) * V ^ 2 / μ ^ 2) + h1 * Q1 + μ * L0y * Real.sqrt m)) := by
    have ht1_eq : t1 = N1 * (A / (2 * h2 * N1)) := by dsimp [t1]; field_simp [hh2.ne', hN1.ne']
    have ht2_eq : t2 = N1 * (h2 / 2 * (2 * (m : ℝ) * V ^ 2 / μ ^ 2)) := by dsimp [t2]; ring
    have ht3_eq : t3 = N1 * (μ * L0y * Real.sqrt m) := by dsimp [t3]; ring
    have hnn1 : 0 ≤ N1 * (h2 / 2 * Q0) := by positivity
    have hnn2 : 0 ≤ N1 * (h1 * Q1) := by positivity
    linarith [show N1 * (A / (2 * h2 * N1) + (h2 / 2 * (Q0 + 2 * (m : ℝ) * V ^ 2 / μ ^ 2) +
      h1 * Q1 + μ * L0y * Real.sqrt m)) = N1 * (A / (2 * h2 * N1)) + N1 * (h2 / 2 * Q0) +
      N1 * (h2 / 2 * (2 * (m : ℝ) * V ^ 2 / μ ^ 2)) + N1 * (h1 * Q1) +
      N1 * (μ * L0y * Real.sqrt m) by ring]
  rw [← hprod]; exact (ham2.trans (add_le_add ham1 le_rfl)).trans hrhs

/-- Refutation of Remark `\ref{rem:4to3}`'s `O(\sqrt{N+1})` claim (`mm_subm_conc.tex:1354–1356`):
from `\label{eq:Gnew}`, when `A, V, L_{0y}, m > 0`, no constant `C` bounds the switched-oracle rate
bound by `C √(N + 1)` for large `N` under ANY positive hyperparameters `(h_1, h_2, μ)`. -/
theorem switched_bound_not_sqrt_rate {A Q0 Q1 V L0y : ℝ}
    (hA : 0 < A) (hQ0 : 0 ≤ Q0) (hQ1 : 0 ≤ Q1) (hV : 0 < V) (hL0y : 0 < L0y)
    {m : ℕ} (hm : 0 < m) (C : ℝ) :
    ∃ N : ℕ, ∀ {h1 h2 μ : ℝ}, 0 < h1 → 0 < h2 → 0 < μ →
      C * Real.sqrt ((N : ℝ) + 1) < ((N : ℝ) + 1) * (A / (2 * h2 * ((N : ℝ) + 1)) +
        (h2 / 2 * (Q0 + 2 * (m : ℝ) * V ^ 2 / μ ^ 2) + h1 * Q1 + μ * L0y * Real.sqrt m)) := by
  let c : ℝ := 2 * A * (m : ℝ) ^ 2 * V ^ 2 * L0y ^ 2
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((max C 0) ^ 4 / (16 * c))
  refine ⟨N, fun hh1 hh2 hμ ↦ ?_⟩
  have hlb :=
    switched_rate_lower_bound_three_quarters (V := V) hA.le hQ0 hQ1 hL0y.le m N hh1 hh2 hμ
  have hN1 : 0 < (N : ℝ) + 1 := by positivity
  have hlt1 : (max C 0 * Real.sqrt ((N : ℝ) + 1)) ^ 4 <
      (2 * Real.sqrt (Real.sqrt (c * ((N : ℝ) + 1) ^ 3))) ^ 4 := by
    have h1 : (max C 0 * Real.sqrt ((N : ℝ) + 1)) ^ 4 = (max C 0) ^ 4 * ((N : ℝ) + 1) ^ 2 := by
      calc (max C 0 * Real.sqrt ((N : ℝ) + 1)) ^ 4
          = (max C 0) ^ 4 * ((Real.sqrt ((N : ℝ) + 1)) ^ 2) ^ 2 := by ring
        _ = (max C 0) ^ 4 * ((N : ℝ) + 1) ^ 2 := by rw [Real.sq_sqrt hN1.le]
    have h2 : (2 * Real.sqrt (Real.sqrt (c * ((N : ℝ) + 1) ^ 3))) ^ 4 =
        16 * c * ((N : ℝ) + 1) ^ 3 := by
      calc (2 * Real.sqrt (Real.sqrt (c * ((N : ℝ) + 1) ^ 3))) ^ 4
          = 16 * ((Real.sqrt (Real.sqrt (c * ((N : ℝ) + 1) ^ 3))) ^ 2) ^ 2 := by ring
        _ = 16 * (Real.sqrt (c * ((N : ℝ) + 1) ^ 3)) ^ 2 := by
            rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = 16 * c * ((N : ℝ) + 1) ^ 3 := by
            rw [Real.sq_sqrt (by positivity)]; ring
    rw [h1, h2]
    have hN_gt : (max C 0) ^ 4 < 16 * c * ((N : ℝ) + 1) :=
      ((div_lt_iff₀ (by positivity : 0 < 16 * c)).mp (hN.trans (lt_add_one (N : ℝ)))).trans_eq
        (mul_comm _ _)
    nlinarith [sq_pos_of_pos hN1]
  have hlt2 : max C 0 * Real.sqrt ((N : ℝ) + 1) <
      2 * Real.sqrt (Real.sqrt (c * ((N : ℝ) + 1) ^ 3)) :=
    lt_of_pow_lt_pow_left₀ 4 (by positivity) hlt1
  have hC : C * Real.sqrt ((N : ℝ) + 1) ≤ max C 0 * Real.sqrt ((N : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _)
  exact (hC.trans_lt hlt2).trans_le hlb

/-! ### 4. Shifted-Query Saddle Inequality and Convergence -/

private lemma norm_shiftedSmoothField_le {n m : ℕ} {f₁ f₂ : SFun n m} {L0y : ℝ≥0} {L0 : ℝ}
    (hlip₂ : IsLipschitzInSecond f₂ L0y) (μ : ℝ) {z : ZSp n m} (hz : z.fst ∈ unitHypercube n)
    (hgx : ‖canonicalGreedySubgrad (fun S ↦ f₁ S z.snd) z.fst‖ ≤ L0) :
    ‖shiftedSmoothField f₁ f₂ μ z‖ ≤ Real.sqrt (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, shiftedSmoothField_fst, shiftedSmoothField_snd, norm_neg]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hgx 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _)
    (NonsmoothOptimization.norm_gradient_gaussianSmoothedFun_le
      (lipschitzWith_lovaszKernel_snd hlip₂ hz) μ z.snd) 2
  exact (add_le_add h1 h2).trans (add_le_add le_rfl
    (le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [Nat.cast_nonneg (α := ℝ) m])))

private lemma measurable_shiftedSmoothField {n m : ℕ} {f₁ f₂ : SFun n m} {L0y : ℝ≥0}
    (hcont₁ : ∀ S, Continuous (fun y ↦ f₁ S y)) (hlip₂ : IsLipschitzInSecond f₂ L0y)
    {μ : ℝ} (hμ : 0 < μ) : Measurable (shiftedSmoothField f₁ f₂ μ) := by
  have hcont₂ : ∀ S, Continuous (fun y ↦ f₂ S y) :=
    fun S ↦ (isLipschitzInSecond_iff.mp hlip₂ S).continuous
  have hf : Continuous (fun p : ZSp n m × Vec m ↦ p.1.fst) :=
    continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_fst)
  have hs : Continuous (fun p : ZSp n m × Vec m ↦ p.1.snd) :=
    continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_fst)
  have hcont_1p : Continuous (fun p : ZSp n m × Vec m ↦
      gaussianOnePointEst (fun y ↦ lovaszKernel f₂ p.1.fst y) μ p.1.snd p.2) := by
    simp_rw [NonsmoothOptimization.gaussianOnePointEst_def]
    exact (((continuous_lovaszKernel hcont₂).comp (hf.prodMk (hs.add (continuous_snd.const_smul
      μ)))).sub ((continuous_lovaszKernel hcont₂).comp (hf.prodMk hs))).smul
      continuous_snd |>.const_smul μ⁻¹
  have hm2 : Measurable (fun z : ZSp n m ↦
      -(gradient (gaussianSmoothedFun μ (fun y ↦ lovaszKernel f₂ z.fst y)) z.snd)) := by
    rw [show (fun z : ZSp n m ↦
        -(gradient (gaussianSmoothedFun μ (fun y ↦ lovaszKernel f₂ z.fst y)) z.snd)) = fun z ↦
        -(∫ u : Vec m, gaussianOnePointEst (fun y ↦ lovaszKernel f₂ z.fst y) μ z.snd u
          ∂stdGaussian (Vec m)) from funext fun z ↦ by
        obtain ⟨L, hL⟩ := exists_lipschitzWith_lovaszKernel_snd_o hlip₂ z.fst
        rw [NonsmoothOptimization.gradient_gaussianSmoothedFun hL hμ z.snd]]
    exact hcont_1p.stronglyMeasurable.integral_prod_right'.measurable.neg
  rw [show shiftedSmoothField f₁ f₂ μ = fun z ↦ WithLp.toLp 2 (canonicalGreedySubgrad
      (fun S ↦ f₁ S z.snd) z.fst,
      -(gradient (gaussianSmoothedFun μ (fun y ↦ lovaszKernel f₂ z.fst y)) z.snd))
    from funext fun z ↦ shiftedSmoothField_def f₁ f₂ μ z]
  exact (WithLp.prod_continuous_toLp 2 _ _).measurable.comp
    ((measurable_canonicalGreedySubgrad_uncurry hcont₁).prodMk hm2)

/-- Biased saddle-gap inequality for `shiftedSmoothField`, adding the non-vanishing drift error
`2 V`. -/
theorem lovaszKernel_sub_le_inner_shiftedSmoothField {n m : ℕ}
    {f₁ f₂ : Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ} {L0y : ℝ≥0} {V : ℝ}
    (hf₁ : IsSubmodularConcave f₁) (hf₂ : IsSubmodularConcave f₂)
    (hlip₂ : IsLipschitzInSecond f₂ L0y)
    (hV : ∀ S : Finset (Fin n), ∀ y : EuclideanSpace ℝ (Fin m), |f₁ S y - f₂ S y| ≤ V)
    {μ : ℝ} (hμ : 0 < μ)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz : z.fst ∈ unitHypercube n)
    (w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    lovaszKernel f₁ z.fst w.snd - lovaszKernel f₁ w.fst z.snd ≤
      ⟪shiftedSmoothField f₁ f₂ μ z, z - w⟫_ℝ + (μ * (L0y : ℝ) * Real.sqrt m + 2 * V) := by
  have hx := Optimization.mem_hilbertSubdiff_iff.mp (canonicalGreedySubgrad_mem_hilbertSubdiff
    ((isSubmodularConcave_iff.mp hf₁).1 z.snd) z.fst) w.fst
  rw [← lovaszKernel_def f₁ z.fst z.snd, ← lovaszKernel_def f₁ w.fst z.snd,
    show w.fst - z.fst = -(z.fst - w.fst) by abel, inner_neg_right,
    ← shiftedSmoothField_fst (f₂ := f₂) (μ := μ)] at hx
  have hy := concave_sub_le_neg_gradient_smoothed_add (concaveOn_lovaszKernel hf₂ hz)
    (lipschitzWith_lovaszKernel_snd hlip₂ hz) hμ z.snd w.snd
  rw [finrank_euclideanSpace_fin, ← shiftedSmoothField_snd (f₁ := f₁)] at hy
  have hv1 : lovaszKernel f₁ z.fst w.snd - lovaszKernel f₂ z.fst w.snd ≤ V :=
    (le_abs_self _).trans (abs_lovaszKernel_sub_le_of_discrete hz w.snd (fun S ↦ hV S w.snd))
  have hv2 : lovaszKernel f₂ z.fst z.snd - lovaszKernel f₁ z.fst z.snd ≤ V :=
    (le_abs_self _).trans (by
      rw [abs_sub_comm]
      exact abs_lovaszKernel_sub_le_of_discrete hz z.snd (fun S ↦ hV S z.snd))
  rw [WithLp.prod_inner_apply]
  change lovaszKernel f₁ z.fst w.snd - lovaszKernel f₁ w.fst z.snd ≤
    ⟪(shiftedSmoothField f₁ f₂ μ z).fst, (z - w).fst⟫_ℝ +
      ⟪(shiftedSmoothField f₁ f₂ μ z).snd, (z - w).snd⟫_ℝ +
      (μ * (L0y : ℝ) * Real.sqrt m + 2 * V)
  rw [WithLp.sub_fst, WithLp.sub_snd]; linarith

private lemma measurable_shiftedZoegOracle_p {n m t : ℕ} {f₁ f₂ : SFun n m}
    (hcont₁ : ∀ S, Continuous (fun y ↦ f₁ S y)) (hcont₂ : ∀ S, Continuous (fun y ↦ f₂ S y))
    (μ : ℝ) :
    Measurable (fun p : ZSp n m × (Fin t → Vec m) ↦ shiftedZoegOracle f₁ f₂ μ p.1 p.2) := by
  have heq : (fun p : ZSp n m × (Fin t → Vec m) ↦ shiftedZoegOracle f₁ f₂ μ p.1 p.2) =
      fun p ↦ switchedZoegOracle f₂ f₁ μ p.1 p.2 + WithLp.toLp 2 (canonicalGreedySubgrad
        (fun S ↦ f₁ S p.1.snd) p.1.fst - canonicalGreedySubgrad (fun S ↦ f₂ S p.1.snd) p.1.fst,
        0) := funext fun p ↦ by
    apply WithLp.ofLp_injective 2
    ext <;> simp [shiftedZoegOracle_def, switchedZoegOracle_def,
      shiftedGradOracle_apply, switchedGradOracle_apply]
  rw [heq]
  have hm_sw := measurable_switchedZoegOracle_p (t := t) hcont₂ hcont₁ μ
  have hm_fst : Measurable (fun p : ZSp n m × (Fin t → Vec m) ↦
      canonicalGreedySubgrad (fun S ↦ f₁ S p.1.snd) p.1.fst -
        canonicalGreedySubgrad (fun S ↦ f₂ S p.1.snd) p.1.fst) :=
    ((measurable_canonicalGreedySubgrad_uncurry hcont₁).comp measurable_fst).sub
      ((measurable_canonicalGreedySubgrad_uncurry hcont₂).comp measurable_fst)
  exact hm_sw.add ((WithLp.prod_continuous_toLp 2 _ _).measurable.comp
    (hm_fst.prodMk measurable_const))

private lemma shifted_upd_envelope_p {n m t : ℕ} {Y : Set (Vec m)} {f₁ f₂ : SFun n m} {L0y : ℝ≥0}
    {L0 V μ : ℝ} (hlip₂ : IsLipschitzInSecond f₂ L0y)
    (hgreedy : ∀ z ∈ ProdZ (n := n) Y, ‖canonicalGreedySubgrad (fun S ↦ f₁ S z.snd) z.fst‖ ≤ L0)
    (hμ : 0 < μ) (hV : ∀ z ∈ ProdZ (n := n) Y, ∀ S, |f₁ S z.snd - f₂ S z.snd| ≤ V) :
    let MSq : (Fin t → Vec m) → ℝ := fun u ↦ L0 ^ 2 + (t : ℝ)⁻¹ * ∑ i : Fin t,
      (2 * (L0y : ℝ) ^ 2 * ‖u i‖ ^ 4 + 2 * (V / μ) ^ 2 * ‖u i‖ ^ 2)
    Integrable MSq (gaussPi m t) ∧ ∀ z ∈ ProdZ (n := n) Y, ∀ u : Fin t → Vec m,
      ‖shiftedZoegOracle f₁ f₂ μ z u‖ ^ 2 ≤ MSq u :=
  ⟨switchedGrad_batch_integrable_M m t L0y L0 V μ, fun z hz u ↦
    (switchedGrad_batch_sq_aux (canonicalGreedySubgrad (fun S ↦ f₁ S z.snd) z.fst) f₂ f₁ hlip₂ hμ
      hz.1 (hgreedy z hz) fun S ↦ abs_sub_comm (f₁ S z.snd) (f₂ S z.snd) ▸ hV z hz S).1 u⟩

/-- Remark `\ref{rem:fun_change}`: expected online duality-gap bound for `shiftedZoegStates`
with extra drift error `2 V` per step. -/
theorem th_on_shifted_dualityGap {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (N : ℕ) {f fPlus : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (hcontPlus : ∀ j S, Continuous (fun y ↦ fPlus j S y))
    (hf : ∀ k ≤ N, IsSubmodularConcave (f k))
    (hfPlus : ∀ k ≤ N, IsSubmodularConcave (fPlus k)) {L0y : ℝ≥0} {L0 V : ℝ}
    (hlip : ∀ k ≤ N, IsLipschitzInSecond (f k) L0y)
    (hlipPlus : ∀ k ≤ N, IsLipschitzInSecond (fPlus k) L0y)
    (hgreedy : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ‖canonicalGreedySubgrad (fun S ↦ f k S z.snd) z.fst‖ ≤ L0)
    (hV : ∀ k ≤ N, ∀ S : Finset (Fin n), ∀ y, |f k S y - fPlus k S y| ≤ V)
    {h1 h2 μ : ℝ} (hh1 : 0 < h1) (hh2 : 0 < h2) (hμ : 0 < μ) {t : ℕ} (ht : 1 ≤ t)
    {Dy : ℝ} (hDy : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, dist y₁ y₂ ≤ Dy)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zHat := fun ω k ↦ (shiftedZoegStates Y hne hcomp hconv f fPlus h1 h2 μ t z0 ω k).2
    let barZ := fun k ω ↦ genOnlineBestResponse Y hne hcomp hconv hY_comp (fun _ ↦ t)
      (fun j ↦ zoegOracle (f j) μ) (fun j ↦ shiftedZoegOracle (f j) (fPlus j) μ) f hcont
      (fun _ ↦ h1) (fun _ ↦ h2) z0 k ω
    let Dz := Real.sqrt ((n : ℝ) + Dy ^ 2)
    let B := ((∫ ω, ‖z0 - barZ 0 ω‖ ^ 2 ∂P) +
        3 * Dz * ∫ ω, pathLength (fun k ↦ barZ k ω) N ∂P) / (2 * h2 * (N + 1 : ℝ)) +
      (h2 / 2 * (L0 ^ 2 + 2 * (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2 + 2 * (m : ℝ) * V ^ 2 / μ ^ 2) +
        h1 * (L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2) +
        (μ * (L0y : ℝ) * Real.sqrt m + 2 * V))
    0 ≤ ((N + 1 : ℝ)⁻¹) * ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P ∧
      ((N + 1 : ℝ)⁻¹) * ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P ≤ B ∧
      0 ≤ ((N + 1 : ℝ)⁻¹) * ∫ ω, tauOnlineDualityGap Y f (fun k ↦ levelSet (zHat ω k).fst)
        (fun k ↦ (zHat ω k).snd) N ∂P ∧
      ((N + 1 : ℝ)⁻¹) * ∫ ω, tauOnlineDualityGap Y f (fun k ↦ levelSet (zHat ω k).fst)
        (fun k ↦ (zHat ω k).snd) N ∂P ≤ B := by
  let Q₁ : ℝ := L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2
  let S : ℝ := Real.sqrt Q₁
  have hSS : S * S = Q₁ := Real.mul_self_sqrt (by positivity)
  have hgen := gen_online_dualityGap_le hne hcomp hconv hY_comp N (fun _ ↦ t)
    (GProp := fun j ↦ zoegOracle (f j) μ)
    (GUpd := fun j ↦ shiftedZoegOracle (f j) (fPlus j) μ)
    (fun j ↦ measurable_zoegOracle_uncurry (hcont j) μ)
    (fun j ↦ measurable_shiftedZoegOracle_p (hcont j) (hcontPlus j) μ)
    hcont hh1 hh2 hDy hz0 (fun k ↦ shiftedSmoothField (f k) (fPlus k) μ)
    (fun k hk ↦ measurable_shiftedSmoothField (hcont k) (hlipPlus k hk) hμ)
    (QUpd := L0 ^ 2 + 2 * (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2 + 2 * (m : ℝ) * V ^ 2 / μ ^ 2)
    (SProp := S) (SUpd := S) (bias := μ * (L0y : ℝ) * Real.sqrt m + 2 * V) (Real.sqrt_nonneg _)
    (fun k hk z hz ↦ integral_shiftedZoegOracle_eq (f k) (fPlus k) (hlipPlus k hk) hμ ht hz.1)
    (fun k hk z hz ↦ norm_shiftedSmoothField_le (hlipPlus k hk) μ hz.1 (hgreedy k hk z hz))
    (fun k u ↦ L0 ^ 2 + (t : ℝ)⁻¹ * ∑ i : Fin t,
      (2 * (L0y : ℝ) ^ 2 * ‖u i‖ ^ 4 + 2 * (V / μ) ^ 2 * ‖u i‖ ^ 2))
    (fun k hk ↦ (shifted_upd_envelope_p (Y := Y) (hlipPlus k hk) (hgreedy k hk) hμ
      (fun z _ S ↦ hV k hk S z.snd)).1)
    (fun k hk z hz u ↦ (shifted_upd_envelope_p (Y := Y) (hlipPlus k hk) (hgreedy k hk) hμ
      (fun z' _ S ↦ hV k hk S z'.snd)).2 z hz u)
    (fun k hk z hz ↦ integral_norm_shiftedZoegOracle_sq_le (f k) (fPlus k) (hlipPlus k hk) hμ ht
      hz.1 (hgreedy k hk z hz) fun S ↦ hV k hk S z.snd)
    (fun _ u ↦ 1 + (L0 ^ 2 + (L0y : ℝ) ^ 2 * (t : ℝ)⁻¹ * ∑ i : Fin t, ‖u i‖ ^ 4))
    (fun k hk ↦ (prop_moments_p (Y := Y) (hlip k hk) (hgreedy k hk) hμ ht).1)
    (fun k hk z hz u ↦ (prop_moments_p (Y := Y) (hlip k hk) (hgreedy k hk) hμ ht).2.1 z hz u)
    (fun k hk z hz ↦ (prop_moments_p (Y := Y) (hlip k hk) (hgreedy k hk) hμ ht).2.2 z hz)
    (fun k hk z hz w ↦ lovaszKernel_sub_le_inner_shiftedSmoothField (hf k hk) (hfPlus k hk)
      (hlipPlus k hk) (hV k hk) hμ hz.1 w)
  rw [hSS] at hgen
  dsimp only [S, Q₁] at hgen ⊢
  simpa only [shiftedZoegStates] using hgen

/-- Remark `\ref{rem:fun_change}`: $O((N+1)^{3/4}) + 2 (N + 1) V$ rate
for `shiftedZoegStates`, showing the non-vanishing `2 (N + 1) V` linear drift error. -/
theorem th_on_shifted_rate {n m : ℕ} {Y : Set (EuclideanSpace ℝ (Fin m))}
    (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
    (N : ℕ) {f fPlus : ℕ → Finset (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    (hcont : ∀ j S, Continuous (fun y ↦ f j S y))
    (hcontPlus : ∀ j S, Continuous (fun y ↦ fPlus j S y))
    (hf : ∀ k ≤ N, IsSubmodularConcave (f k))
    (hfPlus : ∀ k ≤ N, IsSubmodularConcave (fPlus k)) {L0y : ℝ≥0} {L0 V : ℝ}
    (hlip : ∀ k ≤ N, IsLipschitzInSecond (f k) L0y)
    (hlipPlus : ∀ k ≤ N, IsLipschitzInSecond (fPlus k) L0y)
    (hgreedy : ∀ k ≤ N, ∀ z ∈ Optimization.prodSetLp (unitHypercube n) Y,
      ‖canonicalGreedySubgrad (fun S ↦ f k S z.snd) z.fst‖ ≤ L0)
    (hV : ∀ k ≤ N, ∀ S : Finset (Fin n), ∀ y, |f k S y - fPlus k S y| ≤ V)
    {Dy : ℝ} (hDy : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, dist y₁ y₂ ≤ Dy)
    {z0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube n) Y) {t : ℕ} (ht : 1 ≤ t)
    {h1 h2 μ : ℝ} (hh1_pos : 0 < h1) (hh1_le : h1 ≤ ((N : ℝ) + 1) ^ (-(3 / 4 : ℝ)))
    (hh2_eq : h2 = ((N : ℝ) + 1) ^ (-(3 / 4 : ℝ)))
    (hμ_eq : μ = ((N : ℝ) + 1) ^ (-(1 / 4 : ℝ))) :
    let P := zoegMeasure m (fun _ ↦ t)
    let zHat := fun ω k ↦ (shiftedZoegStates Y hne hcomp hconv f fPlus h1 h2 μ t z0 ω k).2
    let barZ := fun k ω ↦ genOnlineBestResponse Y hne hcomp hconv hY_comp (fun _ ↦ t)
      (fun j ↦ zoegOracle (f j) μ) (fun j ↦ shiftedZoegOracle (f j) (fPlus j) μ) f hcont
      (fun _ ↦ h1) (fun _ ↦ h2) z0 k ω
    let Dz := Real.sqrt ((n : ℝ) + Dy ^ 2)
    let A := (∫ ω, ‖z0 - barZ 0 ω‖ ^ 2 ∂P) + 3 * Dz * ∫ ω, pathLength (fun k ↦ barZ k ω) N ∂P
    let Q0 := L0 ^ 2 + 2 * (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2
    let Q1 := L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2
    let U := (A / 2 + Q0 / 2 + (m : ℝ) * V ^ 2 + Q1 + (L0y : ℝ) * Real.sqrt m) *
      ((N : ℝ) + 1) ^ (3 / 4 : ℝ) + 2 * ((N : ℝ) + 1) * V
    0 ≤ ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P ∧
      ∫ ω, lovaszOnlineDualityGap Y f (zHat ω) N ∂P ≤ U ∧
      0 ≤ ∫ ω, tauOnlineDualityGap Y f (fun k ↦ levelSet (zHat ω k).fst)
        (fun k ↦ (zHat ω k).snd) N ∂P ∧
      ∫ ω, tauOnlineDualityGap Y f (fun k ↦ levelSet (zHat ω k).fst)
        (fun k ↦ (zHat ω k).snd) N ∂P ≤ U := by
  dsimp only
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hh2_pos : 0 < h2 := by rw [hh2_eq]; exact Real.rpow_pos_of_pos (by linarith) _
  have hμ_pos : 0 < μ := by rw [hμ_eq]; exact Real.rpow_pos_of_pos (by linarith) _
  have hgap := th_on_shifted_dualityGap hne hcomp hconv hY_comp N hcont hcontPlus hf hfPlus hlip
    hlipPlus hgreedy hV hh1_pos hh2_pos hμ_pos ht hDy hz0
  dsimp only at hgap
  let barZ := fun k ω ↦ genOnlineBestResponse Y hne hcomp hconv hY_comp (fun _ ↦ t)
    (fun j ↦ zoegOracle (f j) μ) (fun j ↦ shiftedZoegOracle (f j) (fPlus j) μ) f hcont
    (fun _ ↦ h1) (fun _ ↦ h2) z0 k ω
  let Aval : ℝ := (∫ ω, ‖z0 - barZ 0 ω‖ ^ 2 ∂zoegMeasure m (fun _ ↦ t)) +
    3 * Real.sqrt ((n : ℝ) + Dy ^ 2) *
      ∫ ω, pathLength (fun k ↦ barZ k ω) N ∂zoegMeasure m (fun _ ↦ t)
  have halg := rpow_three_quarters_bound (A := Aval)
    (Q0 := L0 ^ 2 + 2 * (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2)
    (Q1 := L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2)
    (mV2 := (m : ℝ) * V ^ 2) (L0m := (L0y : ℝ) * Real.sqrt m)
    (by positivity) (by positivity) hN1 hh1_le hh2_eq hμ_eq
  rw [show (2 : ℝ) * ((m : ℝ) * V ^ 2) = 2 * (m : ℝ) * V ^ 2 by ring,
    ← mul_assoc μ (L0y : ℝ) (Real.sqrt m)] at halg
  have hsplit : ∀ a b c d : ℝ,
      ((N : ℝ) + 1) * (a + (b + c + (d + 2 * V))) =
        ((N : ℝ) + 1) * (a + (b + c + d)) + 2 * ((N : ℝ) + 1) * V := fun a b c d ↦ by ring
  have halg' := (hsplit _ _ _ _).trans_le (add_le_add halg (le_refl _))
  have hmul : ∀ X : ℝ, 0 ≤ ((N : ℝ) + 1)⁻¹ * X → ((N : ℝ) + 1)⁻¹ * X ≤ _ →
      0 ≤ X ∧ X ≤ _ := fun X hX0 hX1 ↦
    ⟨(mul_nonneg_iff_of_pos_left (by positivity)).mp hX0,
      ((mul_le_mul_of_nonneg_left hX1 (by positivity)).trans_eq'
        (by field_simp [(by linarith : (N : ℝ) + 1 ≠ 0)])).trans halg'⟩
  exact ⟨(hmul _ hgap.1 hgap.2.1).1, (hmul _ hgap.1 hgap.2.1).2,
    (hmul _ hgap.2.2.1 hgap.2.2.2).1, (hmul _ hgap.2.2.1 hgap.2.2.2).2⟩

/-! ### 5. Concrete Non-Vacuity Witness for Appendix C.1 Oracle Remarks -/

private lemma rem4to3_lovaszKernel (x y : Vec 2) :
    lovaszKernel (fun (S : Finset (Fin 2)) (y' : Vec 2) ↦
      (if (0 : Fin 2) ∈ S then 1 else 0) + (if (1 : Fin 2) ∈ S then 2 else 0) + y' 0) x y =
      x 0 + 2 * x 1 + y 0 := by
  rw [lovaszKernel_def, setFnLovasz_eq_on_permCone _ (Tuple.antitone_sortDesc (WithLp.ofLp x)),
    Fin.sum_univ_two]
  have hgre (e : Fin 2) : greedyVec (fun S ↦ (if (0 : Fin 2) ∈ S then 1 else 0) +
      (if (1 : Fin 2) ∈ S then 2 else 0) + y 0) (Tuple.sortDesc (WithLp.ofLp x)) e =
      if e = 0 then 1 else 2 := by
    rw [greedyVec_apply, marginalReturn_def]; fin_cases e <;> simp [Finset.mem_insert]
  dsimp only; rw [hgre 0, hgre 1]; simp; ring

private lemma rem4to3_submodConcave (c : ℝ) :
    IsSubmodularConcave (fun (S : Finset (Fin 2)) (y : Vec 2) ↦
      (if (0 : Fin 2) ∈ S then 1 else 0) + (if (1 : Fin 2) ∈ S then 2 else 0) + y 0 + c) := by
  refine isSubmodularConcave_iff.mpr ⟨fun y ↦ ?_, fun S ↦ ⟨convex_univ,
    fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩⟩
  · rw [TauCeti.isSubmodular_def]; intro S T
    have hif (e : Fin 2) (w : ℝ) : (if e ∈ S ∪ T then w else 0) + (if e ∈ S ∩ T then w else 0) =
        (if e ∈ S then w else 0) + (if e ∈ T then w else 0) := by
      by_cases ha : e ∈ S <;> by_cases hb : e ∈ T <;> simp [ha, hb]
    linarith [hif 0 1, hif 1 2]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    let K := (if (0 : Fin 2) ∈ S then (1 : ℝ) else 0) + (if (1 : Fin 2) ∈ S then 2 else 0) + c
    have hK : a * K + b * K = K := by rw [← add_mul, hab, one_mul]
    linarith

private lemma rem4to3_lip (c : ℝ) :
    IsLipschitzInSecond (fun (S : Finset (Fin 2)) (y : Vec 2) ↦
      (if (0 : Fin 2) ∈ S then 1 else 0) + (if (1 : Fin 2) ∈ S then 2 else 0) + y 0 + c) 1 := by
  refine isLipschitzInSecond_iff.mpr fun S ↦ LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  simpa only [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, Real.norm_eq_abs,
    PiLp.sub_apply] using PiLp.norm_apply_le (y₁ - y₂) 0

private lemma switchedZoeg_rem4to3_A_ge_one
    (hne : (Metric.closedBall (0 : Vec 2) 1).Nonempty)
    (hcomp : IsComplete (Metric.closedBall (0 : Vec 2) 1))
    (hconv : Convex ℝ (Metric.closedBall (0 : Vec 2) 1))
    (hY_comp : IsCompact (Metric.closedBall (0 : Vec 2) 1))
    (hcont : ∀ (_j : ℕ) (S : Finset (Fin 2)), Continuous (fun y : Vec 2 ↦
      (if (0 : Fin 2) ∈ S then 1 else 0) + (if (1 : Fin 2) ∈ S then 2 else 0) + y 0))
    (N : ℕ) {h1 h2 μ : ℝ} :
    let Y : Set (Vec 2) := Metric.closedBall 0 1
    let f : ℕ → SFun 2 2 := fun _ S y ↦
      (if (0 : Fin 2) ∈ S then 1 else 0) + (if (1 : Fin 2) ∈ S then 2 else 0) + y 0
    let fPlus : ℕ → SFun 2 2 := fun k S y ↦ f k S y + 1
    let z0 : ZSp 2 2 := 0
    let P := zoegMeasure 2 (fun _ ↦ 2)
    let barZ := fun k ω ↦ genOnlineBestResponse Y hne hcomp hconv hY_comp (fun _ ↦ 2)
      (fun j ↦ zoegOracle (f j) μ) (fun j ↦ switchedZoegOracle (f j) (fPlus j) μ) f hcont
      (fun _ ↦ h1) (fun _ ↦ h2) z0 k ω
    1 ≤ (∫ ω, ‖z0 - barZ 0 ω‖ ^ 2 ∂P) +
      3 * Real.sqrt ((2 : ℝ) + (2 : ℝ) ^ 2) * ∫ ω, pathLength (fun k ↦ barZ k ω) N ∂P := by
  intro Y f fPlus z0 P barZ
  have hDy : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, dist y₁ y₂ ≤ (2 : ℝ) := fun y₁ hy₁ y₂ hy₂ ↦
    (dist_triangle y₁ 0 y₂).trans (by
      linarith [Metric.mem_closedBall.mp hy₁, dist_comm y₂ 0 ▸ Metric.mem_closedBall.mp hy₂])
  have hz0 : z0 ∈ ProdZ (n := 2) Y :=
    mem_prodSetLp_iff.mpr ⟨zero_mem_unitHypercube 2, Metric.mem_closedBall_self zero_le_one⟩
  have hlov : ∀ x y, lovaszKernel (f 0) x y = x 0 + 2 * x 1 + y 0 := rem4to3_lovaszKernel
  have hyMax : (WithLp.toLp 2 ![1, 0] : Vec 2) ∈ Y := by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  have hy_le : ∀ y ∈ Y, y 0 ≤ 1 := fun y hy ↦ (le_abs_self (y 0)).trans
    ((PiLp.norm_apply_le y 0).trans
      (by simpa [Real.norm_eq_abs, dist_zero_right] using Metric.mem_closedBall.mp hy))
  have h1_le_pt : ∀ ω, 1 ≤ ‖z0 - barZ 0 ω‖ ^ 2 := fun ω ↦ by
    let zHat := (genZoegStates Y hne hcomp hconv (fun _ ↦ 2) (fun j ↦ zoegOracle (f j) μ)
      (fun j ↦ switchedZoegOracle (f j) (fPlus j) μ) (fun _ ↦ h1) (fun _ ↦ h2) z0 ω 0).2
    have hsup_ge : zHat.fst 0 + 2 * zHat.fst 1 + 1 ≤
        sSup ((fun y ↦ lovaszKernel (f 0) zHat.fst y) '' Y) := le_csSup
      ⟨zHat.fst 0 + 2 * zHat.fst 1 + 1,
        by rintro _ ⟨y, hy, rfl⟩; dsimp only; rw [hlov]; linarith [hy_le y hy]⟩
      ⟨_, hyMax, by dsimp only; rw [hlov]; simp⟩
    have hinf_le : sInf ((fun x ↦ lovaszKernel (f 0) x zHat.snd) '' unitHypercube 2) ≤
        zHat.snd 0 := csInf_le
      ⟨zHat.snd 0, by rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [hlov]
                      linarith [(mem_unitHypercube_iff.mp hx 0).1,
                        (mem_unitHypercube_iff.mp hx 1).1]⟩
      ⟨0, zero_mem_unitHypercube 2, by dsimp only; rw [hlov]; simp⟩
    have hgap_eq := lovaszDualityGap_eq_genOnlineBestResponse Y hne hcomp hconv hY_comp
      (fun _ ↦ 2) (fun j ↦ zoegOracle (f j) μ) (fun j ↦ switchedZoegOracle (f j) (fPlus j) μ)
      f hcont (fun _ ↦ h1) (fun _ ↦ h2) z0 0 ω
    dsimp only at hgap_eq; rw [lovaszDualityGap_def, hlov, hlov] at hgap_eq
    have hb_mem := (mem_prodSetLp_iff.mp (genOnlineBestResponse_mem Y hne hcomp hconv hY_comp
      (fun _ ↦ 2) (fun j ↦ zoegOracle (f j) μ) (fun j ↦ switchedZoegOracle (f j) (fPlus j) μ)
      f hcont (fun _ ↦ h1) (fun _ ↦ h2) z0 0 ω)).1
    have hny : 1 ≤ ‖(barZ 0 ω).snd‖ := by
      have ha := PiLp.norm_apply_le (barZ 0 ω).snd 0; rw [Real.norm_eq_abs] at ha
      linarith [le_abs_self ((barZ 0 ω).snd 0), (mem_unitHypercube_iff.mp hb_mem 0).1,
        (mem_unitHypercube_iff.mp hb_mem 1).1]
    rw [show z0 - barZ 0 ω = -(barZ 0 ω) from zero_sub _, norm_neg, WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [sq_nonneg ‖(barZ 0 ω).fst‖]
  obtain ⟨g, hm_g, hgeq⟩ := genOnlineBestResponse_factors_through_zoegPreMap Y hne hcomp hconv
    hY_comp (fun _ ↦ 2) (fun j ↦ measurable_zoegOracle_uncurry (hcont j) μ)
    (fun j ↦ measurable_switchedZoegOracle_p (hcont j) (fun S ↦ (hcont j S).add continuous_const)
      μ) f hcont (fun _ ↦ h1) (fun _ ↦ h2) z0 0
  have hm_barZ0 : Measurable (barZ 0) :=
    (show barZ 0 = g ∘ zoegPreMap 2 (fun _ ↦ 2) 0 from funext hgeq) ▸
      hm_g.comp (measurable_zoegPreMap 2 (fun _ ↦ 2) 0)
  have hint0 : Integrable (fun ω ↦ ‖z0 - barZ 0 ω‖ ^ 2) P :=
    (integrable_const ((2 : ℝ) + (2 : ℝ) ^ 2)).mono'
      ((measurable_const.sub hm_barZ0).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hbd := norm_sub_le_sqrt_add_sq_of_mem_prodSetLp hDy hz0
          (genOnlineBestResponse_mem Y hne hcomp hconv hY_comp (fun _ ↦ 2)
            (fun j ↦ zoegOracle (f j) μ) (fun j ↦ switchedZoegOracle (f j) (fPlus j) μ) f hcont
            (fun _ ↦ h1) (fun _ ↦ h2) z0 0 ω)
        exact (pow_le_pow_left₀ (norm_nonneg _) hbd 2).trans_eq
          (by rw [Real.sq_sqrt (by positivity)]; norm_num))
  have hI0 : 1 ≤ ∫ ω, ‖z0 - barZ 0 ω‖ ^ 2 ∂P :=
    (show (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂P by rw [integral_const, probReal_univ, one_smul]).trans_le
      (integral_mono (integrable_const 1) hint0 h1_le_pt)
  exact le_add_of_le_of_nonneg hI0 (mul_nonneg (by positivity) (integral_nonneg fun ω ↦ by
    rw [pathLength_def]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))

/-- Unconditional non-vacuity witness (`n = 2 ≥ 2`, `m = 2 ≥ 2`, `t = 2 ≥ 1`, `Y = closedBall 0 1`,
`f k S y = (if 0 ∈ S then 1 else 0) + (if 1 ∈ S then 2 else 0) + y 0`, `fPlus k S y = f k S y + 1`,
`z0 = 0`, `L0y = 1`, `L0 = 3`, `V = 1`, `Dy = 2`) instantiating all standing hypotheses and
concluding `th_on_switched_dualityGap`, `th_on_switched_rate_three_quarters`, `th_on_shifted_rate`,
`1 ≤ A`, and `switched_bound_not_sqrt_rate` (`\label{rem:4to3}`, `A, V, L0y, m > 0`). -/
theorem exists_switchedZoeg_rem4to3_witness :
    let n : ℕ := 2; let m : ℕ := 2; let t : ℕ := 2
    let Y : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let f : ℕ → Finset (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ S y ↦
      (if (0 : Fin 2) ∈ S then 1 else 0) + (if (1 : Fin 2) ∈ S then 2 else 0) + y 0
    let fPlus : ℕ → Finset (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun k S y ↦ f k S y + 1
    let z0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) := 0
    let L0y : ℝ≥0 := 1; let L0 : ℝ := 3; let V : ℝ := 1; let Dy : ℝ := 2
    let P := zoegMeasure m (fun _ ↦ t)
    2 ≤ n ∧ 2 ≤ m ∧ 1 ≤ t ∧ (0 : ℝ) < L0y ∧ 0 < L0 ∧ 0 < V ∧
      f 0 {0} 0 = 1 ∧ f 0 ∅ 0 = 0 ∧ f 0 {0} 0 ≠ f 0 ∅ 0 ∧
      (∀ k x y, lovaszKernel (f k) x y = x 0 + 2 * x 1 + y 0) ∧
      Y.Nonempty ∧ IsComplete Y ∧ Convex ℝ Y ∧ IsCompact Y ∧
      (∀ j S, Continuous (fun y ↦ f j S y)) ∧ (∀ j S, Continuous (fun y ↦ fPlus j S y)) ∧
      (∀ k, IsSubmodularConcave (f k)) ∧ (∀ k, IsSubmodularConcave (fPlus k)) ∧
      (∀ k, IsLipschitzInSecond (f k) L0y) ∧ (∀ k, IsLipschitzInSecond (fPlus k) L0y) ∧
      (∀ k z, z ∈ Optimization.prodSetLp (unitHypercube 2) Y →
        ‖canonicalGreedySubgrad (fun S ↦ f k S z.snd) z.fst‖ ≤ L0) ∧
      (∀ k S y, |f k S y - fPlus k S y| ≤ V) ∧ (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, dist y₁ y₂ ≤ Dy) ∧
      z0 ∈ Optimization.prodSetLp (unitHypercube 2) Y ∧
      (∀ (hne : Y.Nonempty) (hcomp : IsComplete Y) (hconv : Convex ℝ Y) (hY_comp : IsCompact Y)
        (hcont : ∀ j S, Continuous (fun y ↦ f j S y)),
        let zHatSw := fun h1 h2 μ ω k ↦
          (switchedZoegStates Y hne hcomp hconv f fPlus h1 h2 μ t z0 ω k).2
        let barZSw := fun h1 h2 μ k ω ↦ genOnlineBestResponse Y hne hcomp hconv hY_comp
          (fun _ ↦ t) (fun j ↦ zoegOracle (f j) μ) (fun j ↦ switchedZoegOracle (f j) (fPlus j) μ)
          f hcont (fun _ ↦ h1) (fun _ ↦ h2) z0 k ω
        let zHatSh := fun h1 h2 μ ω k ↦
          (shiftedZoegStates Y hne hcomp hconv f fPlus h1 h2 μ t z0 ω k).2
        let barZSh := fun h1 h2 μ k ω ↦ genOnlineBestResponse Y hne hcomp hconv hY_comp
          (fun _ ↦ t) (fun j ↦ zoegOracle (f j) μ) (fun j ↦ shiftedZoegOracle (f j) (fPlus j) μ)
          f hcont (fun _ ↦ h1) (fun _ ↦ h2) z0 k ω
        let Dz := Real.sqrt ((n : ℝ) + Dy ^ 2)
        let ASw := fun N h1 h2 μ ↦ (∫ ω, ‖z0 - barZSw h1 h2 μ 0 ω‖ ^ 2 ∂P) +
          3 * Dz * ∫ ω, pathLength (fun k ↦ barZSw h1 h2 μ k ω) N ∂P
        let ASh := fun N h1 h2 μ ↦ (∫ ω, ‖z0 - barZSh h1 h2 μ 0 ω‖ ^ 2 ∂P) +
          3 * Dz * ∫ ω, pathLength (fun k ↦ barZSh h1 h2 μ k ω) N ∂P
        let Q0 := L0 ^ 2 + 2 * (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2
        let Q1 := L0 ^ 2 + (L0y : ℝ) ^ 2 * ((m : ℝ) + 4) ^ 2
        (∀ (N : ℕ) {h1 h2 μ : ℝ}, 0 < h1 → 0 < h2 → 0 < μ →
          let B := ASw N h1 h2 μ / (2 * h2 * (N + 1 : ℝ)) +
            (h2 / 2 * (Q0 + 2 * (m : ℝ) * V ^ 2 / μ ^ 2) + h1 * Q1 + μ * (L0y : ℝ) * Real.sqrt m)
          1 ≤ ASw N h1 h2 μ ∧
            0 ≤ ((N + 1 : ℝ)⁻¹) * ∫ ω, lovaszOnlineDualityGap Y f (zHatSw h1 h2 μ ω) N ∂P ∧
            ((N + 1 : ℝ)⁻¹) * ∫ ω, lovaszOnlineDualityGap Y f (zHatSw h1 h2 μ ω) N ∂P ≤ B ∧
            0 ≤ ((N + 1 : ℝ)⁻¹) * ∫ ω, tauOnlineDualityGap Y f
              (fun k ↦ levelSet (zHatSw h1 h2 μ ω k).fst)
              (fun k ↦ (zHatSw h1 h2 μ ω k).snd) N ∂P ∧
            ((N + 1 : ℝ)⁻¹) * ∫ ω, tauOnlineDualityGap Y f
              (fun k ↦ levelSet (zHatSw h1 h2 μ ω k).fst)
              (fun k ↦ (zHatSw h1 h2 μ ω k).snd) N ∂P ≤ B) ∧
        (∀ (N : ℕ),
          let h1 : ℝ := ((N : ℝ) + 1) ^ (-(3 / 4 : ℝ))
          let h2 : ℝ := ((N : ℝ) + 1) ^ (-(3 / 4 : ℝ))
          let μ : ℝ := ((N : ℝ) + 1) ^ (-(1 / 4 : ℝ))
          let USw := (ASw N h1 h2 μ / 2 + Q0 / 2 + (m : ℝ) * V ^ 2 + Q1 +
            (L0y : ℝ) * Real.sqrt m) * ((N : ℝ) + 1) ^ (3 / 4 : ℝ)
          let USh := (ASh N h1 h2 μ / 2 + Q0 / 2 + (m : ℝ) * V ^ 2 + Q1 +
            (L0y : ℝ) * Real.sqrt m) * ((N : ℝ) + 1) ^ (3 / 4 : ℝ) + 2 * ((N : ℝ) + 1) * V
          0 < h1 ∧ 0 < h2 ∧ 0 < μ ∧
            0 ≤ ∫ ω, lovaszOnlineDualityGap Y f (zHatSw h1 h2 μ ω) N ∂P ∧
            ∫ ω, lovaszOnlineDualityGap Y f (zHatSw h1 h2 μ ω) N ∂P ≤ USw ∧
            0 ≤ ∫ ω, tauOnlineDualityGap Y f (fun k ↦ levelSet (zHatSw h1 h2 μ ω k).fst)
              (fun k ↦ (zHatSw h1 h2 μ ω k).snd) N ∂P ∧
            ∫ ω, tauOnlineDualityGap Y f (fun k ↦ levelSet (zHatSw h1 h2 μ ω k).fst)
              (fun k ↦ (zHatSw h1 h2 μ ω k).snd) N ∂P ≤ USw ∧
            0 ≤ ∫ ω, lovaszOnlineDualityGap Y f (zHatSh h1 h2 μ ω) N ∂P ∧
            ∫ ω, lovaszOnlineDualityGap Y f (zHatSh h1 h2 μ ω) N ∂P ≤ USh ∧
            0 ≤ ∫ ω, tauOnlineDualityGap Y f (fun k ↦ levelSet (zHatSh h1 h2 μ ω k).fst)
              (fun k ↦ (zHatSh h1 h2 μ ω k).snd) N ∂P ∧
            ∫ ω, tauOnlineDualityGap Y f (fun k ↦ levelSet (zHatSh h1 h2 μ ω k).fst)
              (fun k ↦ (zHatSh h1 h2 μ ω k).snd) N ∂P ≤ USh) ∧
        (∀ C : ℝ, ∃ N : ℕ, ∀ {h1 h2 μ : ℝ}, 0 < h1 → 0 < h2 → 0 < μ →
          C * Real.sqrt ((N : ℝ) + 1) < ((N : ℝ) + 1) * (ASw N h1 h2 μ / (2 * h2 * ((N : ℝ) + 1)) +
            (h2 / 2 * (Q0 + 2 * (m : ℝ) * V ^ 2 / μ ^ 2) + h1 * Q1 +
              μ * (L0y : ℝ) * Real.sqrt m)))) := by
  intro n m t Y f fPlus z0 L0y L0 V Dy P
  have hY_comp : IsCompact Y := isCompact_closedBall (0 : Vec 2) 1
  have hcont : ∀ j S, Continuous (fun y : Vec 2 ↦ f j S y) :=
    fun _ _ ↦ continuous_const.add (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have hcontPlus : ∀ j S, Continuous (fun y : Vec 2 ↦ fPlus j S y) :=
    fun j S ↦ (hcont j S).add continuous_const
  have hf : ∀ k, IsSubmodularConcave (f k) := fun _ ↦ by simpa using rem4to3_submodConcave 0
  have hfPlus : ∀ k, IsSubmodularConcave (fPlus k) := fun _ ↦ rem4to3_submodConcave 1
  have hlip : ∀ k, IsLipschitzInSecond (f k) L0y := fun _ ↦ by simpa using rem4to3_lip 0
  have hlipPlus : ∀ k, IsLipschitzInSecond (fPlus k) L0y := fun _ ↦ rem4to3_lip 1
  have hgreedy : ∀ k z, z ∈ Optimization.prodSetLp (unitHypercube 2) Y →
      ‖canonicalGreedySubgrad (fun S ↦ f k S z.snd) z.fst‖ ≤ L0 := fun k z _ ↦ by
    have hval (e : Fin 2) :
        canonicalGreedySubgrad (fun S ↦ f k S z.snd) z.fst e = if e = 0 then 1 else 2 := by
      rw [canonicalGreedySubgrad_apply, greedyVec_apply, marginalReturn_def]
      fin_cases e <;> dsimp only [f] <;> simp [Finset.mem_insert]
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hval 0, hval 1]; norm_num
  have hV : ∀ k S y, |f k S y - fPlus k S y| ≤ V := fun _ _ _ ↦ by
    dsimp only [f, fPlus, V]; norm_num
  have hDy : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, dist y₁ y₂ ≤ Dy := fun y₁ hy₁ y₂ hy₂ ↦
    (dist_triangle y₁ 0 y₂).trans (by
      linarith [Metric.mem_closedBall.mp hy₁, dist_comm y₂ 0 ▸ Metric.mem_closedBall.mp hy₂])
  have hz0 : z0 ∈ Optimization.prodSetLp (unitHypercube 2) Y :=
    mem_prodSetLp_iff.mpr ⟨zero_mem_unitHypercube 2, Metric.mem_closedBall_self zero_le_one⟩
  refine ⟨le_rfl, le_rfl, by decide, by norm_num, by norm_num, by norm_num,
    by dsimp [f]; simp, by dsimp [f]; simp, by dsimp [f]; simp, fun _ ↦ rem4to3_lovaszKernel,
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩, hY_comp.isComplete, convex_closedBall 0 1,
    hY_comp, hcont, hcontPlus, hf, hfPlus, hlip, hlipPlus, hgreedy, hV, hDy, hz0,
    fun hne' hcomp' hconv' hY_comp' hcont' ↦ ⟨fun N {h1 h2 μ} hh1 hh2 hμ ↦ ?_, fun N ↦ ?_,
      fun C ↦ ?_⟩⟩
  · exact ⟨switchedZoeg_rem4to3_A_ge_one hne' hcomp' hconv' hY_comp' hcont' N,
      th_on_switched_dualityGap hne' hcomp' hconv' hY_comp' N hcont' hcontPlus (fun k _ ↦ hf k)
        (fun k _ ↦ hlip k) (fun k _ z hz ↦ hgreedy k z hz) (fun k _ ↦ hV k) hh1 hh2 hμ (t := 2)
        (by decide) hDy hz0⟩
  · have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hh1p : 0 < ((N : ℝ) + 1) ^ (-(3 / 4 : ℝ)) := Real.rpow_pos_of_pos hN1 _
    have hμp : 0 < ((N : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hN1 _
    have hsw := th_on_switched_rate_three_quarters hne' hcomp' hconv' hY_comp' N hcont' hcontPlus
      (fun k _ ↦ hf k) (fun k _ ↦ hlip k) (fun k _ z hz ↦ hgreedy k z hz) (fun k _ ↦ hV k)
      hDy hz0 (t := 2) (by decide) hh1p le_rfl rfl rfl
    have hsh := th_on_shifted_rate hne' hcomp' hconv' hY_comp' N hcont' hcontPlus (fun k _ ↦ hf k)
      (fun k _ ↦ hfPlus k) (fun k _ ↦ hlip k) (fun k _ ↦ hlipPlus k)
      (fun k _ z hz ↦ hgreedy k z hz) (fun k _ ↦ hV k) hDy hz0 (t := 2) (by decide) hh1p
      le_rfl rfl rfl
    exact ⟨hh1p, hh1p, hμp, hsw.1, hsw.2.1, hsw.2.2.1, hsw.2.2.2,
      hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2⟩
  · obtain ⟨N, hN⟩ := switched_bound_not_sqrt_rate (A := 1) (Q0 := 81) (Q1 := 45)
      (V := 1) (L0y := 1) (m := 2) one_pos (by norm_num) (by norm_num) one_pos one_pos
      (by decide) C
    refine ⟨N, fun {h1 h2 μ} hh1 hh2 hμ ↦ ?_⟩
    have hA := switchedZoeg_rem4to3_A_ge_one hne' hcomp' hconv' hY_comp' hcont' N (h1 := h1)
      (h2 := h2) (μ := μ)
    have hmono := div_le_div_of_nonneg_right hA (by positivity : 0 ≤ 2 * h2 * ((N : ℝ) + 1))
    have htail : h2 / 2 * (81 + 2 * ((2 : ℕ) : ℝ) * 1 ^ 2 / μ ^ 2) + h1 * 45 +
          μ * 1 * Real.sqrt ((2 : ℕ) : ℝ) =
        h2 / 2 * ((3 ^ 2 + 2 * ((1 : ℝ≥0) : ℝ) ^ 2 * ((2 : ℝ) + 4) ^ 2) +
          2 * (2 : ℝ) * 1 ^ 2 / μ ^ 2) + h1 * (3 ^ 2 + ((1 : ℝ≥0) : ℝ) ^ 2 * ((2 : ℝ) + 4) ^ 2) +
          μ * ((1 : ℝ≥0) : ℝ) * Real.sqrt 2 := by norm_num
    exact (hN hh1 hh2 hμ).trans_le
      (mul_le_mul_of_nonneg_left (add_le_add hmono htail.le) (by positivity))

end Papers.arxiv_2601_21243
