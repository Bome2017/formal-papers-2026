module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Berman, Tobias Blickhan, Benjamin
   Peherstorfer, "Stochastic Lifting for Generating Trajectories of Stochastic Physical
   Systems", arXiv:2605.29194 (v1), https://arxiv.org/abs/2605.29194. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_29194.Defs
public import Papers.arxiv_2605_29194.StructuredTransitions
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.Concentration.SphereInnerProduct
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Support
import Papers.arxiv_2605_29194.EmpiricalW2Rate
import Papers.arxiv_2605_29194.ExplicitConstruction
import Papers.arxiv_2605_29194.LipschitzConcentration
import Papers.arxiv_2605_29194.WassersteinBound
import Papers.arxiv_2605_29194.WassersteinGluing
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Joint Stochastic Intended-Domain Non-Vacuity Witnesses (`arXiv:2605.29194v1`)

Concrete higher-dimensional (`n = 2, d = 5120, M = 2, tildeM = 2`) non-vacuity witnesses on a
genuinely stochastic four-atom Markov transition coupling `π = transitionCoupling ρ κ` (`ρ`
non-Dirac, `∀ x y, κ x ≠ Measure.dirac y`, colliding current states with distinct next states in
`π.support`) and uniform spherical labels `uniformSphereMeasure (LabelSpace 5120)`.

## Main declarations

* `Papers.arxiv_2605_29194.nonvacuity_repaired_wasserstein_bounds`: joint genuinely stochastic
  witness for all expectation, `[0, 1]ⁿ`, and high-probability tail bounds in `WassersteinBound`.
* `Papers.arxiv_2605_29194.nonvacuity_kirszbraun_wasserstein2Sq_stochastic`: joint genuinely
  stochastic witness for `measureReal_exists_kirszbraun_wasserstein2Sq_le` at `d = 5120`.

## Source correspondence

* `main.tex` (`arXiv:2605.29194v1`):
  lines 259–314 (`prop:Main`, `corr:DTPlusL`, `prop:LipschitzC`) and lines 674–804 (Appendix A.2
  and Appendix B).
-/

public section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_29194

/-! ### Clamping, radial unit-ball projection, and `2 × 2` Gram inverse algebra -/

private lemma abs_max_sub_max_le (c u v : ℝ) : |max c u - max c v| ≤ |u - v| := by
  have h1 : ∀ x y : ℝ, max c x - max c y ≤ |x - y| := fun x y ↦ by
    have : max c x ≤ max c y + |x - y| :=
      max_le (le_add_of_le_of_nonneg (le_max_left c y) (abs_nonneg _))
        (by linarith [le_max_right c y, le_abs_self (x - y)])
    linarith
  exact abs_le.mpr ⟨by have := h1 v u; rw [abs_sub_comm] at this; linarith, h1 u v⟩

private lemma abs_min_sub_min_le (c u v : ℝ) : |min c u - min c v| ≤ |u - v| := by
  have h1 : ∀ x y : ℝ, min c x - min c y ≤ |x - y| := fun x y ↦ by
    have : min c x - |x - y| ≤ min c y :=
      le_min (by linarith [min_le_left c x, abs_nonneg (x - y)])
        (by linarith [min_le_right c x, le_abs_self (x - y)])
    linarith
  exact abs_le.mpr ⟨by have := h1 v u; rw [abs_sub_comm] at this; linarith, h1 u v⟩

private noncomputable def clampBox (a b : ℝ) (x : StateSpace 2) : StateSpace 2 :=
  WithLp.toLp 2 (fun k ↦ max a (min b (x k)))

private lemma clampBox_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : StateSpace 2) (k : Fin 2) :
    clampBox a b x k ∈ Set.Icc a b := by
  simp only [clampBox, PiLp.toLp_apply, Set.mem_Icc]
  exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampBox_eq_self {a b : ℝ} {x : StateSpace 2} (hx : ∀ k, x k ∈ Set.Icc a b) :
    clampBox a b x = x := by
  ext k
  have hk := hx k
  simp [clampBox, min_eq_right hk.2, max_eq_right hk.1]

private lemma clampBox_norm_le_nine_eighths {x : StateSpace 2} :
    ‖clampBox 0 (3 / 4) x‖ ≤ 9 / 8 := by
  have hsq : ‖clampBox 0 (3 / 4) x‖ ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ k : Fin 2, ‖clampBox 0 (3 / 4) x k‖ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := fun k ↦ by
      have hk := clampBox_mem_Icc (by norm_num : (0 : ℝ) ≤ 3 / 4) x k
      rw [Real.norm_eq_abs, abs_of_nonneg hk.1]
      exact pow_le_pow_left₀ hk.1 hk.2 2
    calc ∑ k : Fin 2, ‖clampBox 0 (3 / 4) x k‖ ^ 2
        ≤ ∑ _k : Fin 2, (3 / 4 : ℝ) ^ 2 := Finset.sum_le_sum fun k _ ↦ hterm k
      _ ≤ (9 / 8 : ℝ) ^ 2 := by simp; norm_num
  exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by norm_num))

private lemma lipschitzWith_clampBox (a b : ℝ) : LipschitzWith 1 (clampBox a b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (x - y))]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [PiLp.sub_apply, clampBox, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_max_sub_max_le a _ _).trans
    (abs_min_sub_min_le b _ _)) 2

private noncomputable def projUnitBall {d : ℕ} (ξ : LabelSpace d) : LabelSpace d :=
  (1 / max 1 ‖ξ‖) • ξ

private lemma projUnitBall_eq_self {d : ℕ} {ξ : LabelSpace d} (hξ : ‖ξ‖ ≤ 1) :
    projUnitBall ξ = ξ := by
  simp [projUnitBall, max_eq_left hξ]

private lemma lipschitzWith_projUnitBall {d : ℕ} : LipschitzWith 2 (@projUnitBall d) := by
  refine LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ ?_
  simp only [NNReal.coe_ofNat, dist_eq_norm]
  let m₁ : ℝ := max 1 ‖ξ₁‖
  let m₂ : ℝ := max 1 ‖ξ₂‖
  have hm₁_ge1 : 1 ≤ m₁ := le_max_left _ _
  have hm₂_ge1 : 1 ≤ m₂ := le_max_left _ _
  have hm₁_pos : 0 < m₁ := by linarith
  have hm₂_pos : 0 < m₂ := by linarith
  have hsplit : projUnitBall ξ₁ - projUnitBall ξ₂ =
      (1 / m₁) • (ξ₁ - ξ₂) + (1 / m₁ - 1 / m₂) • ξ₂ := by
    dsimp [projUnitBall, m₁, m₂]; rw [smul_sub, sub_smul]; abel
  have hterm1 : ‖(1 / m₁) • (ξ₁ - ξ₂)‖ ≤ ‖ξ₁ - ξ₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hm₁_pos)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hm₁_pos).mpr hm₁_ge1)
  have hterm2 : ‖(1 / m₁ - 1 / m₂) • ξ₂‖ ≤ ‖ξ₁ - ξ₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hdiff : 1 / m₁ - 1 / m₂ = (m₂ - m₁) / (m₁ * m₂) := by
      field_simp [hm₁_pos.ne', hm₂_pos.ne']
    rw [hdiff, abs_div, abs_of_pos (mul_pos hm₁_pos hm₂_pos),
      show (|m₂ - m₁| / (m₁ * m₂)) * ‖ξ₂‖ = (|m₂ - m₁| / m₁) * (‖ξ₂‖ / m₂) by ring]
    have h1 : |m₂ - m₁| / m₁ ≤ |m₂ - m₁| := div_le_self (abs_nonneg _) hm₁_ge1
    have h2 : ‖ξ₂‖ / m₂ ≤ 1 := (div_le_one hm₂_pos).mpr (le_max_right _ _)
    have h3 : |m₂ - m₁| ≤ ‖ξ₁ - ξ₂‖ :=
      (abs_max_sub_max_le 1 ‖ξ₂‖ ‖ξ₁‖).trans
        ((abs_norm_sub_norm_le ξ₂ ξ₁).trans_eq (norm_sub_rev ξ₂ ξ₁))
    calc (|m₂ - m₁| / m₁) * (‖ξ₂‖ / m₂)
        ≤ |m₂ - m₁| * 1 := mul_le_mul h1 h2 (div_nonneg (norm_nonneg _) hm₂_pos.le) (abs_nonneg _)
      _ ≤ ‖ξ₁ - ξ₂‖ := by linarith
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith)

private noncomputable def gramInv2 (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (1 - α ^ 2)⁻¹ else -α * (1 - α ^ 2)⁻¹

private lemma gram_fin2_inv_eq {d : ℕ} {u : Fin 2 → LabelSpace d}
    (hu : ∀ i, ‖u i‖ = 1) (hα : |⟪u 0, u 1⟫_ℝ| ≤ 1 / 2) :
    (Matrix.gram ℝ u)⁻¹ = gramInv2 ⟪u 0, u 1⟫_ℝ := by
  set α : ℝ := ⟪u 0, u 1⟫_ℝ
  have hα_sq : α ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg α, sq_abs α]
  have hdet_pos : 0 < 1 - α ^ 2 := by linarith
  have hsym : ⟪u 1, u 0⟫_ℝ = α := real_inner_comm (u 0) (u 1)
  have hu0 : ‖u 0‖ ^ 2 = 1 := by rw [hu 0, one_pow]
  have hu1 : ‖u 1‖ ^ 2 = 1 := by rw [hu 1, one_pow]
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.gram_apply, gramInv2, hu0, hu1, hsym] <;>
    field_simp [hdet_pos.ne'] <;> ring

private lemma gram_fin2_isUnit_det {d : ℕ} {u : Fin 2 → LabelSpace d}
    (hu : ∀ i, ‖u i‖ = 1) (hα : |⟪u 0, u 1⟫_ℝ| ≤ 1 / 2) :
    IsUnit (Matrix.gram ℝ u).det := by
  set α : ℝ := ⟪u 0, u 1⟫_ℝ
  have hα_sq : α ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg α, sq_abs α]
  have hsym : ⟪u 1, u 0⟫_ℝ = α := real_inner_comm (u 0) (u 1)
  have hdet : (Matrix.gram ℝ u).det = 1 - α ^ 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.gram_apply, real_inner_self_eq_norm_sq, hu 0, hu 1, one_pow, hsym]
    change 1 * 1 - α * α = 1 - α ^ 2
    ring
  rw [hdet]
  exact isUnit_iff_ne_zero.mpr (by linarith)

private lemma abs_gramInv2_le {α : ℝ} (hα : |α| ≤ 1 / 2) (i k : Fin 2) :
    |gramInv2 α i k| ≤ 4 / 3 := by
  have hα_sq : α ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg α, sq_abs α]
  have h1a : 0 ≤ 1 - α ^ 2 := by linarith
  have hinv_le : (1 - α ^ 2)⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  by_cases hik : i = k
  · simp only [gramInv2, Matrix.of_apply, hik, ↓reduceIte, abs_of_nonneg (inv_nonneg.mpr h1a)]
    exact hinv_le
  · simp only [gramInv2, Matrix.of_apply, hik, ↓reduceIte, abs_mul, abs_neg,
      abs_of_nonneg (inv_nonneg.mpr h1a)]
    nlinarith [abs_nonneg α]

/-! ### Four-atom genuinely stochastic transition model in `ℝ² × ℝ⁵¹²⁰` -/

private noncomputable def stochX (a : Fin 2) : StateSpace 2 :=
  if a = 0 then 0 else (1 / 2 : ℝ) • EuclideanSpace.single 1 1

private noncomputable def stochY (a b : Fin 2) : StateSpace 2 :=
  (if b = 0 then (1 / 4 : ℝ) else (3 / 4 : ℝ)) • EuclideanSpace.single 0 1 +
    (if a = 0 then (1 / 4 : ℝ) else (1 / 2 : ℝ)) • EuclideanSpace.single 1 1

private noncomputable def stochAtom (p : Fin 2 × Fin 2) : StateSpace 2 × StateSpace 2 :=
  (stochX p.1, stochY p.1 p.2)

private lemma stochX_ne : stochX 0 ≠ stochX 1 := by
  intro h
  have h1 := congrArg (fun v : StateSpace 2 ↦ v 1) h
  simp [stochX, EuclideanSpace.single] at h1

private lemma stochY_ne (a : Fin 2) : stochY a 0 ≠ stochY a 1 := by
  intro h
  have h0 := congrArg (fun v : StateSpace 2 ↦ v 0) h
  simp [stochY, EuclideanSpace.single] at h0
  norm_num at h0

private lemma stochX_mem_unitCube (a : Fin 2) : stochX a ∈ unitCube 2 := by
  rw [mem_unitCube_iff]
  intro k
  fin_cases a <;> fin_cases k <;> simp [stochX, EuclideanSpace.single]; norm_num

private lemma stochY_mem_Icc (a b k : Fin 2) :
    stochY a b k ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  fin_cases a <;> fin_cases b <;> fin_cases k <;>
    simp [stochY, EuclideanSpace.single, Set.mem_Icc] <;> norm_num

private lemma stochY_mem_unitCube (a b : Fin 2) : stochY a b ∈ unitCube 2 := by
  rw [mem_unitCube_iff]
  intro k
  have hk := stochY_mem_Icc a b k
  exact ⟨by linarith [hk.1], by linarith [hk.2]⟩

private noncomputable def stochRho : Measure (StateSpace 2) :=
  discreteMeasure stochX (fun _ ↦ 1 / 2)

private noncomputable def stochOut (a : Fin 2) : Measure (StateSpace 2) :=
  discreteMeasure (stochY a) (fun _ ↦ 1 / 2)

private noncomputable def stochKappa : Kernel (StateSpace 2) (StateSpace 2) :=
  ⟨fun x ↦ if x = stochX 0 then stochOut 0 else stochOut 1,
   Measurable.ite (measurableSet_singleton _) measurable_const measurable_const⟩

private lemma stochRho_hw_nn : ∀ _ : Fin 2, (0 : ℝ) ≤ 1 / 2 := fun _ ↦ by norm_num

private lemma stochRho_hw_sum : ∑ _ : Fin 2, (1 / 2 : ℝ) = 1 := by simp

private instance isProbabilityMeasure_stochRho : IsProbabilityMeasure stochRho :=
  isProbabilityMeasure_discreteMeasure stochRho_hw_nn stochRho_hw_sum

private instance isProbabilityMeasure_stochOut (a : Fin 2) :
    IsProbabilityMeasure (stochOut a) :=
  isProbabilityMeasure_discreteMeasure stochRho_hw_nn stochRho_hw_sum

private instance isMarkovKernel_stochKappa : IsMarkovKernel stochKappa :=
  ⟨fun x ↦ by dsimp [stochKappa]; split_ifs <;> exact isProbabilityMeasure_stochOut _⟩

private noncomputable def stochPi : Measure (StateSpace 2 × StateSpace 2) :=
  transitionCoupling stochRho stochKappa

private lemma stochPi_hw_nn : ∀ _ : Fin 2 × Fin 2, (0 : ℝ) ≤ 1 / 4 := fun _ ↦ by norm_num

private lemma stochPi_hw_sum : ∑ _ : Fin 2 × Fin 2, (1 / 4 : ℝ) = 1 := by simp

private lemma stochPi_eq_discreteMeasure :
    stochPi = discreteMeasure stochAtom (fun _ ↦ 1 / 4) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [stochPi, transitionCoupling_def, Measure.compProd_apply hs]
  have hint : ∫⁻ x, stochKappa x (Prod.mk x ⁻¹' s) ∂stochRho =
      ∑ a : Fin 2, ENNReal.ofReal (1 / 2) * stochKappa (stochX a) (Prod.mk (stochX a) ⁻¹' s) := by
    rw [stochRho, discreteMeasure_def, MeasureTheory.lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [hint, discreteMeasure_def, sum_apply]
  simp only [smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hka : stochKappa (stochX a) = stochOut a := by
    fin_cases a
    · simp [stochKappa]
    · simp [stochKappa, stochX_ne.symm]
  rw [hka, stochOut, discreteMeasure_def, sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [smul_apply, smul_eq_mul, stochAtom]
  have h14 : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 4) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hdir : Measure.dirac (stochY a b) (Prod.mk (stochX a) ⁻¹' s) =
      Measure.dirac (stochX a, stochY a b) s := by
    by_cases h : (stochX a, stochY a b) ∈ s <;>
      simp [Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left),
        h]
  rw [← mul_assoc, h14, hdir]

private instance isProbabilityMeasure_stochPi : IsProbabilityMeasure stochPi := by
  rw [stochPi_eq_discreteMeasure]
  exact isProbabilityMeasure_discreteMeasure stochPi_hw_nn stochPi_hw_sum

private lemma stochRho_ne_dirac (y : StateSpace 2) : stochRho ≠ Measure.dirac y := by
  intro heq
  have hval := congrArg (fun μ : Measure (StateSpace 2) ↦ μ {stochX 0}) heq
  have hlhs : stochRho {stochX 0} = ENNReal.ofReal (1 / 2) := by
    rw [stochRho, discreteMeasure_def, sum_apply, Fin.sum_univ_two]
    simp [stochX_ne, Measure.dirac_apply' _ (measurableSet_singleton _)]
  rw [hlhs, Measure.dirac_apply' _ (measurableSet_singleton _)] at hval
  by_cases hy : y = stochX 0
  · subst hy
    simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply] at hval
    have : (1 / 2 : ℝ) = 1 := by simpa using congrArg ENNReal.toReal hval
    norm_num at this
  · simp only [Set.mem_singleton_iff, hy, not_false_eq_true, Set.indicator_of_notMem] at hval
    have : (1 / 2 : ℝ) = 0 := by simpa using congrArg ENNReal.toReal hval
    norm_num at this

private lemma stochKappa_ne_dirac (x y : StateSpace 2) : stochKappa x ≠ Measure.dirac y := by
  intro heq
  have ha : ∃ a : Fin 2, stochKappa x = stochOut a := by
    dsimp [stochKappa]; split_ifs <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  obtain ⟨a, ha_eq⟩ := ha
  rw [ha_eq] at heq
  have hval := congrArg (fun μ : Measure (StateSpace 2) ↦ μ {stochY a 0}) heq
  have hlhs : stochOut a {stochY a 0} = ENNReal.ofReal (1 / 2) := by
    rw [stochOut, discreteMeasure_def, sum_apply, Fin.sum_univ_two]
    simp [stochY_ne a, Measure.dirac_apply' _ (measurableSet_singleton _)]
  rw [hlhs, Measure.dirac_apply' _ (measurableSet_singleton _)] at hval
  by_cases hy : y = stochY a 0
  · subst hy
    simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply] at hval
    have : (1 / 2 : ℝ) = 1 := by simpa using congrArg ENNReal.toReal hval
    norm_num at this
  · simp only [Set.mem_singleton_iff, hy, not_false_eq_true, Set.indicator_of_notMem] at hval
    have : (1 / 2 : ℝ) = 0 := by simpa using congrArg ENNReal.toReal hval
    norm_num at this

private lemma mem_support_discreteMeasure {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : ι → X} {w : ι → ℝ} {i : ι}
    (hwi : 0 < w i) : f i ∈ (discreteMeasure f w).support := by
  have hpos_of_mem : ∀ U : Set X, IsOpen U → f i ∈ U → 0 < discreteMeasure f w U := by
    intro U hU hmem
    rw [discreteMeasure_def, sum_apply]
    have hterm : 0 < ENNReal.ofReal (w i) * Measure.dirac (f i) U := by
      rw [Measure.dirac_apply' (f i) hU.measurableSet, Set.indicator_of_mem hmem, Pi.one_apply,
        mul_one]
      exact ENNReal.ofReal_pos.mpr hwi
    exact hterm.trans_le (Finset.single_le_sum (f := fun j : ι ↦
      (ENNReal.ofReal (w j) • Measure.dirac (f j)) U) (fun _ _ ↦ by positivity) (Finset.mem_univ i))
  rw [Measure.mem_support_iff]
  intro hev
  rw [Filter.eventually_smallSets] at hev
  obtain ⟨U, hU_nhds, hU_neg⟩ := hev
  obtain ⟨V, hV_sub, hV_open, hpV⟩ := _root_.mem_nhds_iff.mp hU_nhds
  exact hU_neg V hV_sub (hpos_of_mem V hV_open hpV)

private lemma stochPi_fst : stochPi.map Prod.fst = stochRho :=
  (isCoupling_transitionCoupling stochRho stochKappa).fst_eq

private lemma stochPi_snd :
    stochPi.map Prod.snd = discreteMeasure (fun p : Fin 2 × Fin 2 ↦ stochY p.1 p.2)
      (fun _ ↦ 1 / 4) := by
  rw [stochPi_eq_discreteMeasure, map_discreteMeasure measurable_snd]; rfl

private lemma stochRho_ae_unitCube : ∀ᵐ x ∂stochRho, x ∈ unitCube 2 := by
  rw [ae_iff, stochRho, discreteMeasure_def]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have ha : stochX a ∉ (unitCube 2)ᶜ := fun h ↦ h (stochX_mem_unitCube a)
  change ENNReal.ofReal (1 / 2) * Measure.dirac (stochX a) (unitCube 2)ᶜ = 0
  rw [Measure.dirac_apply' (stochX a) (isClosed_unitCube 2).measurableSet.compl,
    Set.indicator_of_notMem ha, mul_zero]

private lemma continuous_state2_coord (k : Fin 2) :
    Continuous (fun x : StateSpace 2 ↦ x k) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) k

private lemma stochPi_ae_goodPair :
    ∀ᵐ p ∂stochPi, p.1 ∈ unitCube 2 ∧ ∀ k : Fin 2, p.2 k ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  rw [ae_iff, stochPi_eq_discreteMeasure, discreteMeasure_def]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  let G : Set (StateSpace 2 × StateSpace 2) :=
    {p | p.1 ∈ unitCube 2 ∧ ∀ k : Fin 2, p.2 k ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)}
  have hG_eq : G = (Prod.fst ⁻¹' unitCube 2) ∩
      ⋂ k : Fin 2, ((fun x : StateSpace 2 ↦ x k) ∘ Prod.snd) ⁻¹'
        Set.Icc (1 / 4 : ℝ) (3 / 4) := by
    ext p; simp [G]
  have hG_closed : IsClosed G := by
    rw [hG_eq]
    exact ((isClosed_unitCube 2).preimage continuous_fst).inter
      (isClosed_iInter fun k ↦ (isClosed_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)).preimage
        ((continuous_state2_coord k).comp continuous_snd))
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  have hq : stochAtom q ∉ Gᶜ := fun h ↦ h ⟨stochX_mem_unitCube q.1, stochY_mem_Icc q.1 q.2⟩
  change ENNReal.ofReal (1 / 4) * Measure.dirac (stochAtom q) Gᶜ = 0
  rw [Measure.dirac_apply' (stochAtom q) hG_closed.measurableSet.compl,
    Set.indicator_of_notMem hq, mul_zero]

private lemma stochPi_ae_unitCube : ∀ᵐ p ∂stochPi, p.2 ∈ unitCube 2 := by
  filter_upwards [stochPi_ae_goodPair] with p hp
  rw [mem_unitCube_iff]
  intro k
  exact ⟨by linarith [(hp.2 k).1], by linarith [(hp.2 k).2]⟩

/-! ### Product probability space (`M = tildeM = 2`, `d = 5120`), independence, and good event -/

section StochModel5120

local instance instNontrivialLabel5120 : Nontrivial (LabelSpace 5120) :=
  ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
    simpa using congrArg (fun v : LabelSpace 5120 ↦ v 0) h⟩⟩

private noncomputable def stochNu : Measure (LabelSpace 5120) :=
  (TauCeti.Probability.uniformSphereMeasure (LabelSpace 5120)).map Subtype.val

private instance isProbabilityMeasure_stochNu : IsProbabilityMeasure stochNu :=
  (Measure.isProbabilityMeasure_map_iff continuous_subtype_val.measurable.aemeasurable).mpr
    inferInstance

private abbrev StochHalf : Type :=
  (Fin 2 → StateSpace 2 × StateSpace 2) × (Fin 2 → Metric.sphere (0 : LabelSpace 5120) 1)

private noncomputable def stochHalfP : Measure StochHalf :=
  (Measure.pi fun _ : Fin 2 ↦ stochPi).prod
    (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformSphereMeasure (LabelSpace 5120))

private instance isProbabilityMeasure_stochHalfP : IsProbabilityMeasure stochHalfP := by
  dsimp only [stochHalfP]; infer_instance

private abbrev StochOmega : Type := StochHalf × StochHalf

private noncomputable def stochP : Measure StochOmega := stochHalfP.prod stochHalfP

private instance isProbabilityMeasure_stochP : IsProbabilityMeasure stochP := by
  dsimp only [stochP]; infer_instance

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) Prod.snd (μ.prod ν) := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have hinter : ((Prod.fst : α × β → α) ⁻¹' s) ∩ (Prod.snd ⁻¹' t) = s ×ˢ t := by ext p; simp
  have h1 : (Prod.fst : α × β → α) ⁻¹' s = s ×ˢ Set.univ := by ext p; simp
  have h2 : (Prod.snd : α × β → β) ⁻¹' t = Set.univ ×ˢ t := by ext p; simp
  rw [hinter, h1, h2, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  simp

private lemma indepFun_comp_measurePreserving {Ω Ω' α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {Q : Measure Ω'} {e : Ω → Ω'} {f : Ω' → α} {g : Ω' → β}
    (hmp : MeasurePreserving e P Q) (hind : IndepFun f g Q)
    (hf : Measurable f) (hg : Measurable g) :
    IndepFun (f ∘ e) (g ∘ e) P := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro s t hs ht
  have h1 : (f ∘ e) ⁻¹' s = e ⁻¹' (f ⁻¹' s) := rfl
  have h2 : (g ∘ e) ⁻¹' t = e ⁻¹' (g ⁻¹' t) := rfl
  rw [h1, h2, ← Set.preimage_inter,
    hmp.measure_preimage ((hf hs).inter (hg ht)).nullMeasurableSet,
    hmp.measure_preimage (hf hs).nullMeasurableSet,
    hmp.measure_preimage (hg ht).nullMeasurableSet]
  exact hind s t hs ht

private def stochHatXCurr (i : Fin 2) (ω : StochOmega) : StateSpace 2 := (ω.1.1 i).1
private def stochHatXNext (i : Fin 2) (ω : StochOmega) : StateSpace 2 := (ω.1.1 i).2
private def stochHatXiSph (i : Fin 2) (ω : StochOmega) : Metric.sphere (0 : LabelSpace 5120) 1 :=
  ω.1.2 i
private def stochHatXi (i : Fin 2) (ω : StochOmega) : LabelSpace 5120 :=
  (stochHatXiSph i ω : LabelSpace 5120)
private def stochTildeXCurr (i : Fin 2) (ω : StochOmega) : StateSpace 2 := (ω.2.1 i).1
private def stochTildeXNext (i : Fin 2) (ω : StochOmega) : StateSpace 2 := (ω.2.1 i).2
private def stochTildeXiSph (i : Fin 2) (ω : StochOmega) : Metric.sphere (0 : LabelSpace 5120) 1 :=
  ω.2.2 i
private def stochTildeXi (i : Fin 2) (ω : StochOmega) : LabelSpace 5120 :=
  (stochTildeXiSph i ω : LabelSpace 5120)

private lemma stochHatPair_hasLaw_pi :
    HasLaw (fun ω : StochOmega ↦ fun i ↦ (stochHatXCurr i ω, stochHatXNext i ω))
      (Measure.pi fun _ : Fin 2 ↦ stochPi) stochP :=
  (MeasureTheory.measurePreserving_fst.comp MeasureTheory.measurePreserving_fst).hasLaw

private lemma stochHatPair_law :
    ∀ i, HasLaw (fun ω ↦ (stochHatXCurr i ω, stochHatXNext i ω)) stochPi stochP := fun i ↦
  (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ stochPi) i).hasLaw.comp
    stochHatPair_hasLaw_pi

private lemma stochHatPair_indep :
    iIndepFun (fun i ω ↦ (stochHatXCurr i ω, stochHatXNext i ω)) stochP :=
  (iIndepFun_iff_hasLaw_pi_pi stochHatPair_law).mpr stochHatPair_hasLaw_pi

private lemma stochTildePair_hasLaw_pi :
    HasLaw (fun ω : StochOmega ↦ fun i ↦ (stochTildeXCurr i ω, stochTildeXNext i ω))
      (Measure.pi fun _ : Fin 2 ↦ stochPi) stochP :=
  (MeasureTheory.measurePreserving_fst.comp MeasureTheory.measurePreserving_snd).hasLaw

private lemma stochTildePair_law :
    ∀ i, HasLaw (fun ω ↦ (stochTildeXCurr i ω, stochTildeXNext i ω)) stochPi stochP := fun i ↦
  (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ stochPi) i).hasLaw.comp
    stochTildePair_hasLaw_pi

private lemma stochTildePair_indep :
    iIndepFun (fun i ω ↦ (stochTildeXCurr i ω, stochTildeXNext i ω)) stochP :=
  (iIndepFun_iff_hasLaw_pi_pi stochTildePair_law).mpr stochTildePair_hasLaw_pi

private lemma stochHatXiSph_hasLaw_pi :
    HasLaw (fun ω : StochOmega ↦ fun i ↦ stochHatXiSph i ω)
      (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformSphereMeasure (LabelSpace 5120))
      stochP :=
  (MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_fst).hasLaw

private lemma stochHatXiSph_law :
    ∀ i, HasLaw (stochHatXiSph i)
      (TauCeti.Probability.uniformSphereMeasure (LabelSpace 5120)) stochP := fun i ↦
  (MeasureTheory.measurePreserving_eval _ i).hasLaw.comp stochHatXiSph_hasLaw_pi

private lemma stochHatXiSph_indep : iIndepFun stochHatXiSph stochP :=
  (iIndepFun_iff_hasLaw_pi_pi stochHatXiSph_law).mpr stochHatXiSph_hasLaw_pi

private lemma stochHatXi_law : ∀ i, HasLaw (stochHatXi i) stochNu stochP := fun i ↦
  (⟨continuous_subtype_val.measurable, rfl⟩ :
    MeasurePreserving (Subtype.val : Metric.sphere (0 : LabelSpace 5120) 1 → LabelSpace 5120)
      (TauCeti.Probability.uniformSphereMeasure (LabelSpace 5120)) stochNu).comp_hasLaw
    (stochHatXiSph_law i)

private lemma stochHatXi_indep : iIndepFun stochHatXi stochP :=
  stochHatXiSph_indep.comp (fun _ u ↦ (u : LabelSpace 5120))
    (fun _ ↦ continuous_subtype_val.measurable)

private lemma stochTildeXiSph_hasLaw_pi :
    HasLaw (fun ω : StochOmega ↦ fun i ↦ stochTildeXiSph i ω)
      (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformSphereMeasure (LabelSpace 5120))
      stochP :=
  (MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_snd).hasLaw

private lemma stochTildeXiSph_law :
    ∀ i, HasLaw (stochTildeXiSph i)
      (TauCeti.Probability.uniformSphereMeasure (LabelSpace 5120)) stochP := fun i ↦
  (MeasureTheory.measurePreserving_eval _ i).hasLaw.comp stochTildeXiSph_hasLaw_pi

private lemma stochTildeXi_law : ∀ i, HasLaw (stochTildeXi i) stochNu stochP := fun i ↦
  (⟨continuous_subtype_val.measurable, rfl⟩ :
    MeasurePreserving (Subtype.val : Metric.sphere (0 : LabelSpace 5120) 1 → LabelSpace 5120)
      (TauCeti.Probability.uniformSphereMeasure (LabelSpace 5120)) stochNu).comp_hasLaw
    (stochTildeXiSph_law i)

private lemma stochTildeXi_indep : iIndepFun stochTildeXi stochP :=
  ((iIndepFun_iff_hasLaw_pi_pi stochTildeXiSph_law).mpr stochTildeXiSph_hasLaw_pi).comp
    (fun _ u ↦ (u : LabelSpace 5120)) (fun _ ↦ continuous_subtype_val.measurable)

private lemma stochTrain_indep :
    IndepFun (fun ω i ↦ (stochHatXCurr i ω, stochHatXNext i ω))
      (fun ω i ↦ stochHatXi i ω) stochP :=
  (indepFun_comp_measurePreserving MeasureTheory.measurePreserving_fst
    (indepFun_fst_snd_prod _ _) measurable_fst measurable_snd).comp measurable_id
    (Measurable.of_eval fun i ↦ continuous_subtype_val.measurable.comp (measurable_pi_apply i))

private lemma stochTest_indep :
    IndepFun (fun ω i ↦ (stochTildeXCurr i ω, stochTildeXNext i ω))
      (fun ω i ↦ stochTildeXi i ω) stochP :=
  (indepFun_comp_measurePreserving MeasureTheory.measurePreserving_snd
    (indepFun_fst_snd_prod _ _) measurable_fst measurable_snd).comp measurable_id
    (Measurable.of_eval fun i ↦ continuous_subtype_val.measurable.comp (measurable_pi_apply i))

private lemma stochSplit_indep :
    IndepFun
      (fun ω : StochOmega ↦ ((fun i ↦ (stochHatXCurr i ω, stochHatXNext i ω)),
        (fun i ↦ stochHatXi i ω)))
      (fun ω : StochOmega ↦ ((fun i ↦ (stochTildeXCurr i ω, stochTildeXNext i ω)),
        (fun i ↦ stochTildeXi i ω))) stochP := by
  have hm : Measurable (fun q : StochHalf ↦ (q.1, fun i ↦ (q.2 i : LabelSpace 5120))) :=
    measurable_fst.prodMk ((Measurable.of_eval fun i ↦
      continuous_subtype_val.measurable.comp (measurable_pi_apply i)).comp measurable_snd)
  exact (indepFun_fst_snd_prod stochHalfP stochHalfP).comp hm hm

private lemma measurable_stochHatXi (k : Fin 2) : Measurable (stochHatXi k) :=
  continuous_subtype_val.measurable.comp
    ((measurable_pi_apply k).comp
      ((measurable_snd : Measurable (Prod.snd : StochHalf → _)).comp measurable_fst))

private lemma measurable_stochHatXCurr (i : Fin 2) : Measurable (stochHatXCurr i) :=
  measurable_fst.comp ((measurable_pi_apply i).comp
    ((measurable_fst : Measurable (Prod.fst : StochHalf → _)).comp measurable_fst))

private lemma measurable_stochHatXNext (i : Fin 2) : Measurable (stochHatXNext i) :=
  measurable_snd.comp ((measurable_pi_apply i).comp
    ((measurable_fst : Measurable (Prod.fst : StochHalf → _)).comp measurable_fst))

private lemma measurable_inner_stoch {f g : StochOmega → LabelSpace 5120}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) := by
  have heq : (fun ω ↦ ⟪f ω, g ω⟫_ℝ) = fun ω ↦ ∑ j : Fin 5120, (g ω j) * (f ω j) := by
    ext ω
    rw [PiLp.inner_apply]
    rfl
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 5120 ↦ ℝ) j).measurable.comp hg).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 5120 ↦ ℝ) j).measurable.comp hf)

private def stochGoodEvent : Set StochOmega :=
  {ω | |⟪stochHatXi 0 ω, stochHatXi 1 ω⟫_ℝ| ≤ 1 / 2 ∧
    ∀ i : Fin 2, stochHatXCurr i ω ∈ unitCube 2 ∧
      ∀ k : Fin 2, stochHatXNext i ω k ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)}

private lemma measurableSet_stochGoodEvent : MeasurableSet stochGoodEvent := by
  have h1 : MeasurableSet {ω : StochOmega | |⟪stochHatXi 0 ω, stochHatXi 1 ω⟫_ℝ| ≤ 1 / 2} :=
    measurableSet_le (continuous_abs.measurable.comp
      (measurable_inner_stoch (measurable_stochHatXi 0) (measurable_stochHatXi 1))) measurable_const
  have h2_eq : {ω : StochOmega | ∀ i : Fin 2, stochHatXCurr i ω ∈ unitCube 2 ∧
      ∀ k : Fin 2, stochHatXNext i ω k ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)} =
      ⋂ i : Fin 2, (stochHatXCurr i ⁻¹' unitCube 2) ∩
        ⋂ k : Fin 2, ((fun x ↦ x k) ∘ stochHatXNext i) ⁻¹' Set.Icc (1 / 4 : ℝ) (3 / 4) := by
    ext ω; simp
  have h2 : MeasurableSet {ω : StochOmega | ∀ i : Fin 2, stochHatXCurr i ω ∈ unitCube 2 ∧
      ∀ k : Fin 2, stochHatXNext i ω k ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)} := by
    rw [h2_eq]
    exact MeasurableSet.iInter fun i ↦
      ((isClosed_unitCube 2).measurableSet.preimage (measurable_stochHatXCurr i)).inter
        (MeasurableSet.iInter fun k ↦ (measurableSet_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)).preimage
          ((continuous_state2_coord k).measurable.comp (measurable_stochHatXNext i)))
  exact h1.inter h2

private lemma one_half_le_stochGoodEvent_prob : (1 / 2 : ℝ) ≤ stochP.real stochGoodEvent := by
  let E_sep : Set StochOmega := {ω | |⟪stochHatXi 0 ω, stochHatXi 1 ω⟫_ℝ| ≤ 1 / 2}
  let E_supp : Set StochOmega := {ω | ∀ i : Fin 2, stochHatXCurr i ω ∈ unitCube 2 ∧
    ∀ k : Fin 2, stochHatXNext i ω k ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)}
  have hind : IndepFun (stochHatXiSph 0) (stochHatXiSph 1) stochP :=
    stochHatXiSph_indep.indepFun (by decide : (0 : Fin 2) ≠ 1)
  have htail := ProbabilityTheory.IndepFun.measureReal_abs_inner_ge_uniformSphereMeasure_le
    hind (stochHatXiSph_law 0) (stochHatXiSph_law 1) (ε := 1 / 2) (by norm_num)
  have hdim : Module.finrank ℝ (LabelSpace 5120) = 5120 := finrank_euclideanSpace_fin
  rw [hdim] at htail
  have hexp : 2 * Real.exp (-(1 / 32 : ℝ) * (5120 : ℝ) * (1 / 2 : ℝ) ^ 2) ≤ 1 / 2 := by
    have hpow : -(1 / 32 : ℝ) * (5120 : ℝ) * (1 / 2 : ℝ) ^ 2 = -(40 : ℝ) := by norm_num
    rw [hpow, Real.exp_neg]
    have h1 : (41 : ℝ) ≤ Real.exp 40 := by linarith [Real.add_one_le_exp (40 : ℝ)]
    have h2 : (Real.exp 40)⁻¹ ≤ (41 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
    linarith
  have hsep_meas : MeasurableSet E_sep :=
    measurableSet_le (continuous_abs.measurable.comp
      (measurable_inner_stoch (measurable_stochHatXi 0) (measurable_stochHatXi 1))) measurable_const
  have hcomp : E_sepᶜ ⊆ {ω : StochOmega | (1 / 2 : ℝ) ≤
      |⟪(stochHatXiSph 0 ω : LabelSpace 5120), (stochHatXiSph 1 ω : LabelSpace 5120)⟫_ℝ|} := by
    intro ω hω
    simp only [E_sep, stochHatXi, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    exact hω.le
  have hsep_prob : (1 / 2 : ℝ) ≤ stochP.real E_sep := by
    have hcompl_le : stochP.real E_sepᶜ ≤ 1 / 2 := (measureReal_mono hcomp).trans (htail.trans hexp)
    rw [probReal_compl_eq_one_sub hsep_meas] at hcompl_le
    linarith
  have hsupp_ae : ∀ᵐ ω ∂stochP, ω ∈ E_supp := by
    rw [eventually_iff]
    change ∀ᵐ ω ∂stochP, ∀ i : Fin 2, _
    rw [ae_all_iff]
    intro i
    let G : Set (StateSpace 2 × StateSpace 2) :=
      {p | p.1 ∈ unitCube 2 ∧ ∀ k : Fin 2, p.2 k ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)}
    have hG_eq : G = (Prod.fst ⁻¹' unitCube 2) ∩
        ⋂ k : Fin 2, ((fun x : StateSpace 2 ↦ x k) ∘ Prod.snd) ⁻¹'
          Set.Icc (1 / 4 : ℝ) (3 / 4) := by
      ext p; simp [G]
    have hG_closed : IsClosed G := by
      rw [hG_eq]
      exact ((isClosed_unitCube 2).preimage continuous_fst).inter
        (isClosed_iInter fun k ↦ (isClosed_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)).preimage
          ((continuous_state2_coord k).comp continuous_snd))
    exact ((stochHatPair_law i).ae_iff hG_closed.measurableSet.mem).mpr stochPi_ae_goodPair
  have hdiff_null : stochP.real (E_sep \ E_supp) = 0 := by
    rw [measureReal_def]
    have h0 : stochP E_suppᶜ = 0 := ae_iff.mp hsupp_ae
    rw [measure_mono_null (Set.sdiff_subset_compl E_sep E_supp) h0, ENNReal.toReal_zero]
  have heq_diff : stochGoodEvent = E_sep \ (E_sep \ E_supp) := by
    ext ω; simp [stochGoodEvent, E_sep, E_supp]
  rw [heq_diff, measureReal_sdiff_null hdiff_null]
  exact hsep_prob

/-! ### Explicit smooth interpolators `b₀, σ, R, F` on `ℝ² × ℝ⁵¹²⁰` -/

private noncomputable def stochBaseDrift (x : StateSpace 2) : StateSpace 2 :=
  (1 / 4 : ℝ) • clampBox 0 1 x

private noncomputable def stochDrift (x : StateSpace 2) : StateSpace 2 :=
  -x + stochBaseDrift x

private lemma lipschitzWith_stochBaseDrift : LipschitzWith (1 / 4) stochBaseDrift := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [stochBaseDrift, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have h1 := (lipschitzWith_clampBox 0 1).dist_le_mul x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1
  have habs : |(1 / 4 : ℝ)| = 1 / 4 := by norm_num
  rw [habs]
  exact mul_le_mul_of_nonneg_left h1 (by norm_num)

private lemma lipschitzWith_stochDrift : LipschitzWith (5 / 4) stochDrift := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hsub : stochDrift x - stochDrift y =
      -(x - y) + (stochBaseDrift x - stochBaseDrift y) := by dsimp [stochDrift]; abel
  rw [dist_eq_norm, dist_eq_norm, hsub]
  have hbd := lipschitzWith_stochBaseDrift.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at hbd
  norm_num at hbd
  change ‖-(x - y) + (stochBaseDrift x - stochBaseDrift y)‖ ≤ (5 / 4 : ℝ) * ‖x - y‖
  calc ‖-(x - y) + (stochBaseDrift x - stochBaseDrift y)‖
      ≤ ‖-(x - y)‖ + ‖stochBaseDrift x - stochBaseDrift y‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + (1 / 4 : ℝ) * ‖x - y‖ := by rw [norm_neg]; linarith
    _ = (5 / 4 : ℝ) * ‖x - y‖ := by ring

private noncomputable def stochTarget (ω : StochOmega) (i : Fin 2) : StateSpace 2 :=
  clampBox 0 (3 / 4) (stochHatXNext i ω - stochBaseDrift (stochHatXCurr i ω))

private lemma stochTarget_omega_mem_Icc (ω : StochOmega) (i k : Fin 2) :
    stochTarget ω i k ∈ Set.Icc (0 : ℝ) (3 / 4) :=
  clampBox_mem_Icc (by norm_num) _ k

private lemma stochTarget_omega_norm_le (ω : StochOmega) (i : Fin 2) :
    ‖stochTarget ω i‖ ≤ 9 / 8 :=
  clampBox_norm_le_nine_eighths

private noncomputable def stochRawSigma (ω : StochOmega) (ξ : LabelSpace 5120) : StateSpace 2 :=
  if |⟪stochHatXi 0 ω, stochHatXi 1 ω⟫_ℝ| ≤ 1 / 2 then
    ∑ i : Fin 2, ∑ k : Fin 2,
      (gramInv2 ⟪stochHatXi 0 ω, stochHatXi 1 ω⟫_ℝ i k *
        ⟪stochHatXi k ω, projUnitBall ξ⟫_ℝ) • stochTarget ω i
  else 0

private noncomputable def stochSigma (ω : StochOmega) (ξ : LabelSpace 5120) : StateSpace 2 :=
  clampBox 0 (3 / 4) (stochRawSigma ω ξ)

private noncomputable def stochResidual (ω : StochOmega) (z : LiftedSpace 2 5120) :
    StateSpace 2 :=
  stochDrift (fstLifted z) + stochSigma ω (sndLifted z)

private noncomputable def stochInterp (ω : StochOmega) (z : LiftedSpace 2 5120) :
    StateSpace 2 :=
  stochBaseDrift (fstLifted z) + stochSigma ω (sndLifted z)

private lemma stochRawSigma_eq_gramAffineInterpolant_on {ω : StochOmega}
    (hω : ω ∈ stochGoodEvent) (ξ : LabelSpace 5120) :
    stochRawSigma ω ξ =
      gramAffineInterpolant (fun _ ↦ 0) (stochTarget ω) (fun i ↦ stochHatXi i ω)
        (mkLifted 0 (projUnitBall ξ)) := by
  have hα : |⟪stochHatXi 0 ω, stochHatXi 1 ω⟫_ℝ| ≤ 1 / 2 := hω.1
  have hu : ∀ i : Fin 2, ‖stochHatXi i ω‖ = 1 := fun i ↦
    norm_eq_of_mem_sphere (stochHatXiSph i ω)
  have hinv := gram_fin2_inv_eq hu hα
  simp only [stochRawSigma, hα, ↓reduceIte, gramAffineInterpolant_apply,
    sndLifted_mkLifted, sub_zero, zero_add]
  rw [hinv]

private lemma measurable_stochSigma (ξ : LabelSpace 5120) :
    Measurable (fun ω : StochOmega ↦ stochSigma ω ξ) := by
  have hα : Measurable (fun ω : StochOmega ↦ ⟪stochHatXi 0 ω, stochHatXi 1 ω⟫_ℝ) :=
    measurable_inner_stoch (measurable_stochHatXi 0) (measurable_stochHatXi 1)
  have hsep_meas : MeasurableSet
      {ω : StochOmega | |⟪stochHatXi 0 ω, stochHatXi 1 ω⟫_ℝ| ≤ 1 / 2} :=
    measurableSet_le (continuous_abs.measurable.comp hα) measurable_const
  have htarget : ∀ i : Fin 2, Measurable (fun ω : StochOmega ↦ stochTarget ω i) := fun i ↦
    (lipschitzWith_clampBox 0 (3 / 4)).continuous.measurable.comp
      ((measurable_stochHatXNext i).sub
        (lipschitzWith_stochBaseDrift.continuous.measurable.comp (measurable_stochHatXCurr i)))
  have hgram : ∀ i k : Fin 2,
      Measurable (fun ω : StochOmega ↦ gramInv2 ⟪stochHatXi 0 ω, stochHatXi 1 ω⟫_ℝ i k) :=
    fun i k ↦ by
      by_cases hik : i = k
      · simp only [gramInv2, Matrix.of_apply, hik, ↓reduceIte]
        exact (measurable_const.sub (hα.pow_const 2)).inv
      · simp only [gramInv2, Matrix.of_apply, hik, ↓reduceIte]
        exact hα.neg.mul (measurable_const.sub (hα.pow_const 2)).inv
  have hsum : Measurable (fun ω : StochOmega ↦
      ∑ i : Fin 2, ∑ k : Fin 2,
        (gramInv2 ⟪stochHatXi 0 ω, stochHatXi 1 ω⟫_ℝ i k *
          ⟪stochHatXi k ω, projUnitBall ξ⟫_ℝ) • stochTarget ω i) :=
    Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun k _ ↦
      ((hgram i k).mul (measurable_inner_stoch (measurable_stochHatXi k)
        measurable_const)).smul (htarget i)
  exact (lipschitzWith_clampBox 0 (3 / 4)).continuous.measurable.comp
    (Measurable.ite hsep_meas hsum measurable_const)

private lemma continuous_stochSigma (ω : StochOmega) : Continuous (stochSigma ω) := by
  refine (lipschitzWith_clampBox 0 (3 / 4)).continuous.comp ?_
  change Continuous (fun ξ : LabelSpace 5120 ↦ stochRawSigma ω ξ)
  simp only [stochRawSigma]
  split_ifs
  · simp only [Fin.sum_univ_two]
    have hterm : ∀ i k : Fin 2, Continuous (fun ξ : LabelSpace 5120 ↦
        (gramInv2 ⟪stochHatXi 0 ω, stochHatXi 1 ω⟫_ℝ i k *
          ⟪stochHatXi k ω, projUnitBall ξ⟫_ℝ) • stochTarget ω i) := fun i k ↦
      ((continuous_const : Continuous fun _ : LabelSpace 5120 ↦
        gramInv2 ⟪stochHatXi 0 ω, stochHatXi 1 ω⟫_ℝ i k).mul
        ((continuous_const : Continuous fun _ : LabelSpace 5120 ↦
          stochHatXi k ω).inner lipschitzWith_projUnitBall.continuous)).smul
        (continuous_const : Continuous fun _ : LabelSpace 5120 ↦ stochTarget ω i)
    exact ((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))
  · exact continuous_const

private lemma lipschitzWith_stochSigma_on {ω : StochOmega} (hω : ω ∈ stochGoodEvent) :
    LipschitzWith 12 (stochSigma ω) := by
  have h12 : LipschitzWith ((1 : ℝ≥0) * 12) (fun ξ ↦ stochSigma ω ξ) := by
    change LipschitzWith ((1 : ℝ≥0) * 12) (clampBox 0 (3 / 4) ∘ stochRawSigma ω)
    refine (lipschitzWith_clampBox 0 (3 / 4)).comp ?_
    refine LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ ?_
    have hα : |⟪stochHatXi 0 ω, stochHatXi 1 ω⟫_ℝ| ≤ 1 / 2 := hω.1
    have hdiff : stochRawSigma ω ξ₁ - stochRawSigma ω ξ₂ =
        ∑ i : Fin 2, ∑ k : Fin 2,
          (gramInv2 ⟪stochHatXi 0 ω, stochHatXi 1 ω⟫_ℝ i k *
            ⟪stochHatXi k ω, projUnitBall ξ₁ - projUnitBall ξ₂⟫_ℝ) • stochTarget ω i := by
      simp only [stochRawSigma, hα, ↓reduceIte, ← Finset.sum_sub_distrib, ← sub_smul, ← mul_sub,
        ← inner_sub_right]
    rw [dist_eq_norm, dist_eq_norm, hdiff]
    have hproj : ‖projUnitBall ξ₁ - projUnitBall ξ₂‖ ≤ 2 * ‖ξ₁ - ξ₂‖ := by
      simpa [dist_eq_norm] using lipschitzWith_projUnitBall.dist_le_mul ξ₁ ξ₂
    have hterm : ∀ i k : Fin 2,
        ‖(gramInv2 ⟪stochHatXi 0 ω, stochHatXi 1 ω⟫_ℝ i k *
            ⟪stochHatXi k ω, projUnitBall ξ₁ - projUnitBall ξ₂⟫_ℝ) • stochTarget ω i‖ ≤
          (3 : ℝ) * ‖ξ₁ - ξ₂‖ := fun i k ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have hg := abs_gramInv2_le hα i k
      have hu : ‖stochHatXi k ω‖ = 1 := norm_eq_of_mem_sphere (stochHatXiSph k ω)
      have hin : |⟪stochHatXi k ω, projUnitBall ξ₁ - projUnitBall ξ₂⟫_ℝ| ≤ 2 * ‖ξ₁ - ξ₂‖ :=
        (abs_real_inner_le_norm _ _).trans (by rw [hu, one_mul]; exact hproj)
      have ht := stochTarget_omega_norm_le ω i
      calc |gramInv2 _ i k| * |⟪stochHatXi k ω, _⟫_ℝ| * ‖stochTarget ω i‖
          ≤ (4 / 3 : ℝ) * (2 * ‖ξ₁ - ξ₂‖) * (9 / 8 : ℝ) := by gcongr
        _ = (3 : ℝ) * ‖ξ₁ - ξ₂‖ := by ring
    calc ‖∑ i : Fin 2, ∑ k : Fin 2,
          (gramInv2 ⟪stochHatXi 0 ω, stochHatXi 1 ω⟫_ℝ i k *
            ⟪stochHatXi k ω, projUnitBall ξ₁ - projUnitBall ξ₂⟫_ℝ) • stochTarget ω i‖
        ≤ ∑ i : Fin 2, ‖∑ k : Fin 2,
            (gramInv2 ⟪stochHatXi 0 ω, stochHatXi 1 ω⟫_ℝ i k *
              ⟪stochHatXi k ω, projUnitBall ξ₁ - projUnitBall ξ₂⟫_ℝ) • stochTarget ω i‖ :=
            norm_sum_le _ _
      _ ≤ ∑ i : Fin 2, ∑ k : Fin 2,
            ‖(gramInv2 ⟪stochHatXi 0 ω, stochHatXi 1 ω⟫_ℝ i k *
              ⟪stochHatXi k ω, projUnitBall ξ₁ - projUnitBall ξ₂⟫_ℝ) • stochTarget ω i‖ :=
            Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
      _ ≤ ∑ _i : Fin 2, ∑ _k : Fin 2, (3 : ℝ) * ‖ξ₁ - ξ₂‖ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hterm i k
      _ = ((12 : ℝ≥0) : ℝ) * ‖ξ₁ - ξ₂‖ := by simp; ring
  simpa only [one_mul] using h12

private lemma stochInterp_mem_unitCube (ω : StochOmega) (z : LiftedSpace 2 5120) :
    stochInterp ω z ∈ unitCube 2 := by
  rw [mem_unitCube_iff]
  intro k
  have h1 := clampBox_mem_Icc (by norm_num : (0 : ℝ) ≤ 1) (fstLifted z) k
  have h2 := clampBox_mem_Icc (by norm_num : (0 : ℝ) ≤ 3 / 4) (stochRawSigma ω (sndLifted z)) k
  simp only [stochInterp, stochBaseDrift, stochSigma, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

private lemma residualTransition_stochResidual_eq (ω : StochOmega) :
    residualTransition 1 (stochResidual ω) = stochInterp ω := by
  ext z k
  simp only [residualTransition_apply, stochResidual, stochDrift, stochInterp, one_smul,
    PiLp.add_apply, PiLp.neg_apply]
  ring

private lemma sdeTransition_stochDrift_stochSigma_eq (ω : StochOmega) :
    sdeTransition 1 stochDrift 1 (stochSigma ω) = stochInterp ω := by
  ext z k
  simp only [sdeTransition_apply, stochDrift, stochInterp, one_smul, PiLp.add_apply,
    PiLp.neg_apply]
  ring

private lemma interpolatesStep_stochInterp_on {ω : StochOmega} (hω : ω ∈ stochGoodEvent) :
    InterpolatesStep (stochInterp ω) (fun i ↦ stochHatXCurr i ω) (fun i ↦ stochHatXNext i ω)
      (fun i ↦ stochHatXi i ω) := by
  rw [interpolatesStep_iff]
  intro i
  have hunit : IsUnit (Matrix.gram ℝ (fun j ↦ stochHatXi j ω)).det :=
    gram_fin2_isUnit_det (fun j ↦ norm_eq_of_mem_sphere (stochHatXiSph j ω)) hω.1
  have hint := (interpolatesStep_iff.mp (interpolatesStep_gramAffineInterpolant_of_isUnit_det
    (fun _ ↦ 0) (fun _ ↦ (0 : StateSpace 2)) (stochTarget ω) hunit)) i
  have hnorm : ‖stochHatXi i ω‖ ≤ 1 := (norm_eq_of_mem_sphere (stochHatXiSph i ω)).le
  have hraw : stochRawSigma ω (stochHatXi i ω) = stochTarget ω i := by
    rw [stochRawSigma_eq_gramAffineInterpolant_on hω, projUnitBall_eq_self hnorm]
    exact hint
  have hsig : stochSigma ω (stochHatXi i ω) = stochTarget ω i := by
    rw [stochSigma, hraw]
    exact clampBox_eq_self (stochTarget_omega_mem_Icc ω i)
  have hcurr := (hω.2 i).1
  have hnext := (hω.2 i).2
  have hdiff_mem : ∀ k : Fin 2,
      (stochHatXNext i ω - stochBaseDrift (stochHatXCurr i ω)) k ∈ Set.Icc (0 : ℝ) (3 / 4) := by
    intro k
    have hc := (mem_unitCube_iff.mp hcurr) k
    have hn := hnext k
    have hcb : clampBox 0 1 (stochHatXCurr i ω) = stochHatXCurr i ω :=
      clampBox_eq_self fun j ↦ mem_unitCube_iff.mp hcurr j
    simp only [stochBaseDrift, hcb, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
    exact ⟨by linarith [hc.2, hn.1], by linarith [hc.1, hn.2]⟩
  have htar : stochTarget ω i = stochHatXNext i ω - stochBaseDrift (stochHatXCurr i ω) :=
    clampBox_eq_self hdiff_mem
  simp [stochInterp, hsig, htar]

private lemma lipschitzWith_stochInterp_on {ω : StochOmega} (hω : ω ∈ stochGoodEvent) :
    LipschitzWith (49 / 4) (stochInterp ω) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  have h1 := lipschitzWith_stochBaseDrift.dist_le_mul (fstLifted z₁) (fstLifted z₂)
  have h2 := (lipschitzWith_stochSigma_on hω).dist_le_mul (sndLifted z₁) (sndLifted z₂)
  have hf : dist (fstLifted z₁) (fstLifted z₂) ≤ dist z₁ z₂ := by
    simpa [dist_eq_norm, ← fstLifted_sub] using norm_fstLifted_le (z₁ - z₂)
  have hs : dist (sndLifted z₁) (sndLifted z₂) ≤ dist z₁ z₂ := by
    simpa [dist_eq_norm, ← sndLifted_sub] using norm_sndLifted_le (z₁ - z₂)
  have htri : dist (stochInterp ω z₁) (stochInterp ω z₂) ≤
      dist (stochBaseDrift (fstLifted z₁)) (stochBaseDrift (fstLifted z₂)) +
        dist (stochSigma ω (sndLifted z₁)) (stochSigma ω (sndLifted z₂)) := by
    simpa [stochInterp, dist_eq_norm, add_sub_add_comm] using
      norm_add_le (stochBaseDrift (fstLifted z₁) - stochBaseDrift (fstLifted z₂))
        (stochSigma ω (sndLifted z₁) - stochSigma ω (sndLifted z₂))
  norm_num at h1 h2 ⊢
  linarith [h1, h2, hf, hs]

private lemma lipschitzWith_stochResidual_on {ω : StochOmega} (hω : ω ∈ stochGoodEvent) :
    LipschitzWith (53 / 4) (stochResidual ω) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  have h1 := lipschitzWith_stochDrift.dist_le_mul (fstLifted z₁) (fstLifted z₂)
  have h2 := (lipschitzWith_stochSigma_on hω).dist_le_mul (sndLifted z₁) (sndLifted z₂)
  have hf : dist (fstLifted z₁) (fstLifted z₂) ≤ dist z₁ z₂ := by
    simpa [dist_eq_norm, ← fstLifted_sub] using norm_fstLifted_le (z₁ - z₂)
  have hs : dist (sndLifted z₁) (sndLifted z₂) ≤ dist z₁ z₂ := by
    simpa [dist_eq_norm, ← sndLifted_sub] using norm_sndLifted_le (z₁ - z₂)
  have htri : dist (stochResidual ω z₁) (stochResidual ω z₂) ≤
      dist (stochDrift (fstLifted z₁)) (stochDrift (fstLifted z₂)) +
        dist (stochSigma ω (sndLifted z₁)) (stochSigma ω (sndLifted z₂)) := by
    simpa [stochResidual, dist_eq_norm, add_sub_add_comm] using
      norm_add_le (stochDrift (fstLifted z₁) - stochDrift (fstLifted z₂))
        (stochSigma ω (sndLifted z₁) - stochSigma ω (sndLifted z₂))
  norm_num at h1 h2 ⊢
  linarith [h1, h2, hf, hs]

/-! ### Tail probability estimates from `(A4)` rates via Markov's inequality -/

private lemma hasLaw_pi_mkLifted {K : ℕ} {X Y : Fin K → StochOmega → StateSpace 2}
    {Xi : Fin K → StochOmega → LabelSpace 5120}
    (hPair_pi : HasLaw (fun ω i ↦ (X i ω, Y i ω)) (Measure.pi fun _ : Fin K ↦ stochPi) stochP)
    (hXi_pi : HasLaw (fun ω i ↦ Xi i ω) (Measure.pi fun _ : Fin K ↦ stochNu) stochP)
    (hIndep : IndepFun (fun ω i ↦ (X i ω, Y i ω)) (fun ω i ↦ Xi i ω) stochP) :
    HasLaw (fun ω i ↦ mkLifted (X i ω) (Xi i ω))
      (Measure.pi fun _ : Fin K ↦ pairedInputLaw (stochPi.map Prod.fst) stochNu) stochP := by
  let ρ := stochPi.map Prod.fst
  have hJoint : HasLaw (fun ω ↦ ((fun i ↦ (X i ω, Y i ω)), (fun i ↦ Xi i ω)))
      ((Measure.pi fun _ : Fin K ↦ stochPi).prod (Measure.pi fun _ : Fin K ↦ stochNu))
      stochP :=
    (indepFun_iff_hasLaw_prodMk_prod hPair_pi hXi_pi).mp hIndep
  have hmp1 : MeasurePreserving (fun q : (Fin K → StateSpace 2 × StateSpace 2) ×
      (Fin K → LabelSpace 5120) ↦ (fun i ↦ (q.1 i).1, q.2))
      ((Measure.pi fun _ : Fin K ↦ stochPi).prod (Measure.pi fun _ : Fin K ↦ stochNu))
      ((Measure.pi fun _ : Fin K ↦ ρ).prod (Measure.pi fun _ : Fin K ↦ stochNu)) := by
    have hfst_pi : MeasurePreserving
        (fun x : Fin K → StateSpace 2 × StateSpace 2 ↦ fun i : Fin K ↦ (x i).1)
        (Measure.pi fun _ : Fin K ↦ stochPi) (Measure.pi fun _ : Fin K ↦ ρ) :=
      ⟨Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i), by
        rw [Measure.pi_map_pi fun _ ↦ measurable_fst.aemeasurable]⟩
    exact hfst_pi.prod (MeasurePreserving.id (Measure.pi fun _ : Fin K ↦ stochNu))
  have hmp2 : MeasurePreserving
      (fun q : (Fin K → StateSpace 2) × (Fin K → LabelSpace 5120) ↦
        fun i ↦ mkLifted (q.1 i) (q.2 i))
      ((Measure.pi fun _ : Fin K ↦ ρ).prod (Measure.pi fun _ : Fin K ↦ stochNu))
      (Measure.pi fun _ : Fin K ↦ pairedInputLaw ρ stochNu) := by
    have hmp_e1 :=
      (MeasureTheory.measurePreserving_arrowProdEquivProdArrow (StateSpace 2) (LabelSpace 5120)
        (Fin K) (fun _ ↦ ρ) (fun _ ↦ stochNu)).symm
    have hmp_pi : MeasurePreserving
        (fun z : Fin K → StateSpace 2 × LabelSpace 5120 ↦ fun i ↦ mkLifted (z i).1 (z i).2)
        (Measure.pi fun _ : Fin K ↦ ρ.prod stochNu)
        (Measure.pi fun _ : Fin K ↦ pairedInputLaw ρ stochNu) :=
      ⟨Measurable.of_eval fun i ↦ measurable_uncurry_mkLifted.comp (measurable_pi_apply i), by
        rw [Measure.pi_map_pi fun _ ↦ measurable_uncurry_mkLifted.aemeasurable,
          pairedInputLaw_def]⟩
    exact hmp_pi.comp hmp_e1
  simpa [Function.comp_def] using (hmp2.comp hmp1).comp_hasLaw hJoint

private lemma stochNext_hasLaw_pi {X Y : Fin 2 → StochOmega → StateSpace 2}
    (hPair_pi : HasLaw (fun ω i ↦ (X i ω, Y i ω)) (Measure.pi fun _ : Fin 2 ↦ stochPi) stochP) :
    HasLaw (fun ω i ↦ Y i ω) (Measure.pi fun _ : Fin 2 ↦ stochPi.map Prod.snd) stochP := by
  have hmp : MeasurePreserving
      (fun u : Fin 2 → StateSpace 2 × StateSpace 2 ↦ fun i : Fin 2 ↦ (u i).2)
      (Measure.pi fun _ : Fin 2 ↦ stochPi)
      (Measure.pi fun _ : Fin 2 ↦ stochPi.map Prod.snd) :=
    ⟨Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i), by
      rw [Measure.pi_map_pi fun _ ↦ measurable_snd.aemeasurable]⟩
  exact hmp.comp_hasLaw hPair_pi

private lemma measureReal_emp_tail_le_one_sixteenth {X : Type*} [PseudoMetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) {C α : ℝ}
    (hRate : HasEmpiricalW2Rate μ C α) {Z : StochOmega → Fin 2 → X}
    (hpi : HasLaw Z (Measure.pi fun _ : Fin 2 ↦ μ) stochP) :
    let B : ℝ := 16 * (C * (2 : ℝ) ^ (-2 / α) + 1)
    stochP.real {ω | B < wasserstein2Sq μ (sampleEmpiricalMeasure (Z ω))} ≤ (1 / 4 : ℝ) / 4 := by
  intro B
  have hint : Integrable
      (fun ω ↦ wasserstein2Sq μ (sampleEmpiricalMeasure (Z ω))) stochP :=
    hpi.integrable_comp (integrable_wasserstein2Sq_sampleEmpiricalMeasure_pi hμ 2)
  have heq : ∫ ω, wasserstein2Sq μ (sampleEmpiricalMeasure (Z ω)) ∂stochP =
      ∫ z : Fin 2 → X, wasserstein2Sq μ (sampleEmpiricalMeasure z)
        ∂(Measure.pi fun _ : Fin 2 ↦ μ) :=
    hpi.integral_comp
      (continuous_wasserstein2Sq_sampleEmpiricalMeasure_right μ hμ 2).aestronglyMeasurable
  have hbd : ∫ ω, wasserstein2Sq μ (sampleEmpiricalMeasure (Z ω)) ∂stochP ≤
      C * (2 : ℝ) ^ (-2 / α) := heq ▸ hRate.bound 2
  have hpow_nn : 0 ≤ (2 : ℝ) ^ (-2 / α) := Real.rpow_nonneg (by norm_num) _
  have hC_nn : 0 ≤ C * (2 : ℝ) ^ (-2 / α) := mul_nonneg hRate.pos_const.le hpow_nn
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hmk := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun ω ↦ wasserstein2Sq_nonneg μ _) hint B
  have hsub : {ω | B < wasserstein2Sq μ (sampleEmpiricalMeasure (Z ω))} ⊆
      {ω | B ≤ wasserstein2Sq μ (sampleEmpiricalMeasure (Z ω))} := fun ω hω ↦
    le_of_lt (by simpa using hω)
  have hm1 : stochP.real {ω | B < wasserstein2Sq μ (sampleEmpiricalMeasure (Z ω))} ≤
      stochP.real {ω | B ≤ wasserstein2Sq μ (sampleEmpiricalMeasure (Z ω))} :=
    measureReal_mono hsub
  have hm2 : stochP.real {ω | B ≤ wasserstein2Sq μ (sampleEmpiricalMeasure (Z ω))} ≤
      (C * (2 : ℝ) ^ (-2 / α)) / B := by
    rw [le_div_iff₀ hB_pos, mul_comm]
    exact hmk.trans hbd
  have h16 : (C * (2 : ℝ) ^ (-2 / α)) / B ≤ (1 / 4 : ℝ) / 4 := by
    rw [div_le_iff₀ hB_pos]; dsimp [B]; linarith
  exact hm1.trans (hm2.trans h16)

private lemma stochNu_mom2 : TauCeti.HasFiniteMoment 2 stochNu := by
  have hν_ae : ∀ᵐ ξ ∂stochNu, ‖ξ‖ ≤ 1 := by
    rw [eventually_iff, MeasureTheory.mem_ae_iff]
    change (TauCeti.Probability.uniformSphereMeasure (LabelSpace 5120)).map Subtype.val
      {ξ : LabelSpace 5120 | ‖ξ‖ ≤ 1}ᶜ = 0
    rw [Measure.map_apply continuous_subtype_val.measurable
      (isClosed_le continuous_norm continuous_const).measurableSet.compl]
    have hemp : (Subtype.val : Metric.sphere (0 : LabelSpace 5120) 1 → LabelSpace 5120) ⁻¹'
        {ξ : LabelSpace 5120 | ‖ξ‖ ≤ 1}ᶜ = ∅ := by ext u; simp
    simp [hemp]
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : LabelSpace 5120)
    (Metric.isBounded_closedBall (x := (0 : LabelSpace 5120)) (r := 1))
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hν_ae)

private lemma stochPi_fst_mom2 : TauCeti.HasFiniteMoment 2 (stochPi.map Prod.fst) := by
  rw [stochPi_fst, stochRho]; exact hasFiniteMoment_discreteMeasure

private lemma stochPi_snd_mom2 : TauCeti.HasFiniteMoment 2 (stochPi.map Prod.snd) := by
  rw [stochPi_snd]; exact hasFiniteMoment_discreteMeasure

private lemma stochEta_mom2 :
    TauCeti.HasFiniteMoment 2 (pairedInputLaw (stochPi.map Prod.fst) stochNu) :=
  hasFiniteMoment_pairedInputLaw stochPi_fst_mom2 stochNu_mom2

private lemma stochAtom_mem_support (p : Fin 2 × Fin 2) : stochAtom p ∈ stochPi.support := by
  rw [stochPi_eq_discreteMeasure]; exact mem_support_discreteMeasure (by norm_num)

private lemma stochRateIn_ex :
    ∃ cIn αIn, HasEmpiricalW2Rate (pairedInputLaw (stochPi.map Prod.fst) stochNu) cIn αIn := by
  rw [stochPi_fst]
  exact exists_hasEmpiricalW2Rate_pairedInputLaw_unitCube_uniformSphere stochRho_ae_unitCube

private lemma stochRateOut_ex :
    ∃ cOut αOut, HasEmpiricalW2Rate (stochPi.map Prod.snd) cOut αOut := by
  rw [stochPi_snd]
  refine ⟨_, _, hasEmpiricalW2Rate_discreteMeasure stochPi_hw_nn stochPi_hw_sum (D := 2)
    fun s t ↦ ?_⟩
  exact (norm_sub_le_sqrt_of_mem_unitCube (stochY_mem_unitCube s.1 s.2)
    (stochY_mem_unitCube t.1 t.2)).trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)

/-! ### Joint stochastic non-vacuity theorems -/

private lemma stochInterp_meas (z : LiftedSpace 2 5120) :
    Measurable fun ω : StochOmega ↦ stochInterp ω z :=
  measurable_const.add (measurable_stochSigma (sndLifted z))

private lemma stochResidual_meas (z : LiftedSpace 2 5120) :
    Measurable fun ω : StochOmega ↦ stochResidual ω z :=
  measurable_const.add (measurable_stochSigma (sndLifted z))

private lemma stochInterp_cont (ω : StochOmega) : Continuous (stochInterp ω) :=
  (lipschitzWith_stochBaseDrift.continuous.comp continuous_fstLifted).add
    ((continuous_stochSigma ω).comp continuous_sndLifted)

private lemma stochResidual_cont (ω : StochOmega) : Continuous (stochResidual ω) :=
  (lipschitzWith_stochDrift.continuous.comp continuous_fstLifted).add
    ((continuous_stochSigma ω).comp continuous_sndLifted)

private lemma stochF_prop (ω : StochOmega) (hω : ω ∈ stochGoodEvent) :
    LipschitzWith (49 / 4) (stochInterp ω) ∧
      InterpolatesStep (stochInterp ω) (fun i ↦ stochHatXCurr i ω) (fun i ↦ stochHatXNext i ω)
        (fun i ↦ stochHatXi i ω) :=
  ⟨lipschitzWith_stochInterp_on hω, interpolatesStep_stochInterp_on hω⟩

private lemma stochR_prop (ω : StochOmega) (hω : ω ∈ stochGoodEvent) :
    LipschitzWith (53 / 4) (stochResidual ω) ∧
      InterpolatesStep (residualTransition 1 (stochResidual ω))
        (fun i ↦ stochHatXCurr i ω) (fun i ↦ stochHatXNext i ω) (fun i ↦ stochHatXi i ω) := by
  refine ⟨lipschitzWith_stochResidual_on hω, ?_⟩
  rw [residualTransition_stochResidual_eq]
  exact interpolatesStep_stochInterp_on hω

private lemma stochS_prop (ω : StochOmega) (hω : ω ∈ stochGoodEvent) :
    LipschitzWith (5 / 4) stochDrift ∧ LipschitzWith 12 (stochSigma ω) ∧
      InterpolatesStep (sdeTransition 1 stochDrift 1 (stochSigma ω))
        (fun i ↦ stochHatXCurr i ω) (fun i ↦ stochHatXNext i ω) (fun i ↦ stochHatXi i ω) := by
  refine ⟨lipschitzWith_stochDrift, lipschitzWith_stochSigma_on hω, ?_⟩
  rw [sdeTransition_stochDrift_stochSigma_eq]
  exact interpolatesStep_stochInterp_on hω

private lemma stochCube_all (ω : StochOmega) (z : LiftedSpace 2 5120) :
    stochInterp ω z ∈ unitCube 2 ∧ residualTransition 1 (stochResidual ω) z ∈ unitCube 2 ∧
      sdeTransition 1 stochDrift 1 (stochSigma ω) z ∈ unitCube 2 := by
  rw [residualTransition_stochResidual_eq, sdeTransition_stochDrift_stochSigma_eq]
  exact ⟨stochInterp_mem_unitCube ω z, stochInterp_mem_unitCube ω z,
    stochInterp_mem_unitCube ω z⟩

private lemma stochModel_exp_F {cIn αIn cOut αOut : ℝ}
    (hRateIn : HasEmpiricalW2Rate (pairedInputLaw (stochPi.map Prod.fst) stochNu) cIn αIn)
    (hRateOut : HasEmpiricalW2Rate (stochPi.map Prod.snd) cOut αOut) :
    (∫ ω in stochGoodEvent, wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ stochInterp ω (mkLifted (stochTildeXCurr i ω)
          (stochTildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ stochTildeXNext i ω)) ∂stochP ≤
      mainWassersteinConst cIn cOut * (1 + ((49 / 4 : ℝ≥0) : ℝ) ^ 2) *
        (2 : ℝ) ^ (-2 / mainWassersteinExp αIn αOut)) ∧
    (∫ ω, wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ stochInterp ω (mkLifted (stochTildeXCurr i ω)
          (stochTildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ stochTildeXNext i ω)) ∂stochP ≤
      mainWassersteinConst cIn cOut * (1 + ((49 / 4 : ℝ≥0) : ℝ) ^ 2) *
        (2 : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) + (2 : ℝ) * stochP.real stochGoodEventᶜ) := by
  have h1 := expectedOn_wasserstein2Sq_interpolator_le stochPi_fst_mom2 stochPi_snd_mom2
    stochNu_mom2 stochHatPair_law stochHatPair_indep stochHatXi_law stochHatXi_indep
    stochTildePair_law stochTildePair_indep stochTildeXi_law stochTildeXi_indep stochTrain_indep
    stochTest_indep stochSplit_indep hRateIn hRateOut measurableSet_stochGoodEvent
    (F := stochInterp) (L_F := 49 / 4) stochInterp_meas
    (fun ω hω ↦ (stochF_prop ω hω).1) (fun ω hω ↦ (stochF_prop ω hω).2)
  have h2 := expected_wasserstein2Sq_interpolator_unitCube_le stochPi_fst_mom2 stochPi_snd_mom2
    stochNu_mom2 stochHatPair_law stochHatPair_indep stochHatXi_law stochHatXi_indep
    stochTildePair_law stochTildePair_indep stochTildeXi_law stochTildeXi_indep stochTrain_indep
    stochTest_indep stochSplit_indep hRateIn hRateOut measurableSet_stochGoodEvent
    (F := stochInterp) (L_F := 49 / 4) stochInterp_meas stochInterp_cont
    (fun ω hω ↦ (stochF_prop ω hω).1) (fun ω hω ↦ (stochF_prop ω hω).2)
    (fun ω z ↦ (stochCube_all ω z).1) stochPi_ae_unitCube
  have htwo : ((2 : ℕ) : ℝ) = 2 := Nat.cast_ofNat
  simp only [htwo, min_self] at h1 h2
  exact ⟨h1, h2⟩

private lemma stochModel_exp_R {cIn αIn cOut αOut : ℝ}
    (hRateIn : HasEmpiricalW2Rate (pairedInputLaw (stochPi.map Prod.fst) stochNu) cIn αIn)
    (hRateOut : HasEmpiricalW2Rate (stochPi.map Prod.snd) cOut αOut) :
    (∫ ω in stochGoodEvent, wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ residualTransition 1 (stochResidual ω)
          (mkLifted (stochTildeXCurr i ω) (stochTildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ stochTildeXNext i ω)) ∂stochP ≤
      (8 * cIn * (1 + ((53 / 4 : ℝ≥0) : ℝ) ^ 2) + 4 * cOut) *
        (2 : ℝ) ^ (-2 / mainWassersteinExp αIn αOut)) ∧
    (∫ ω, wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ residualTransition 1 (stochResidual ω)
          (mkLifted (stochTildeXCurr i ω) (stochTildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ stochTildeXNext i ω)) ∂stochP ≤
      12 * max cIn cOut * (1 + ((53 / 4 : ℝ≥0) : ℝ) ^ 2) *
        (2 : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) + (2 : ℝ) * stochP.real stochGoodEventᶜ) := by
  have h1 := expectedOn_wasserstein2Sq_residualTransition_le_weighted stochPi_fst_mom2
    stochPi_snd_mom2 stochNu_mom2 stochHatPair_law stochHatPair_indep stochHatXi_law
    stochHatXi_indep stochTildePair_law stochTildePair_indep stochTildeXi_law stochTildeXi_indep
    stochTrain_indep stochTest_indep stochSplit_indep hRateIn hRateOut measurableSet_stochGoodEvent
    (dt := 1) (R := stochResidual) (L_R := 53 / 4) stochResidual_meas
    (fun ω hω ↦ (stochR_prop ω hω).1) (fun ω hω ↦ (stochR_prop ω hω).2)
  have h2 := expected_wasserstein2Sq_residualTransition_unitCube_le stochPi_fst_mom2
    stochPi_snd_mom2 stochNu_mom2 stochHatPair_law stochHatPair_indep stochHatXi_law
    stochHatXi_indep stochTildePair_law stochTildePair_indep stochTildeXi_law stochTildeXi_indep
    stochTrain_indep stochTest_indep stochSplit_indep hRateIn hRateOut measurableSet_stochGoodEvent
    (dt := 1) (R := stochResidual) (L_R := 53 / 4) stochResidual_meas stochResidual_cont
    (fun ω hω ↦ (stochR_prop ω hω).1) (fun ω hω ↦ (stochR_prop ω hω).2)
    (fun ω z ↦ (stochCube_all ω z).2.1) stochPi_ae_unitCube
  have htwo : ((2 : ℕ) : ℝ) = 2 := Nat.cast_ofNat
  simp only [htwo, min_self, one_pow, one_mul] at h1 h2
  exact ⟨h1, h2⟩

private lemma stochModel_exp_S {cIn αIn cOut αOut : ℝ}
    (hRateIn : HasEmpiricalW2Rate (pairedInputLaw (stochPi.map Prod.fst) stochNu) cIn αIn)
    (hRateOut : HasEmpiricalW2Rate (stochPi.map Prod.snd) cOut αOut) :
    (∫ ω in stochGoodEvent, wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ sdeTransition 1 stochDrift 1 (stochSigma ω)
          (mkLifted (stochTildeXCurr i ω) (stochTildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ stochTildeXNext i ω)) ∂stochP ≤
      (8 * cIn * (1 + ((5 / 4 : ℝ≥0) : ℝ) ^ 2 + ((12 : ℝ≥0) : ℝ) ^ 2) + 4 * cOut) *
        (2 : ℝ) ^ (-2 / mainWassersteinExp αIn αOut)) ∧
    (∫ ω, wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ sdeTransition 1 stochDrift 1 (stochSigma ω)
          (mkLifted (stochTildeXCurr i ω) (stochTildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ stochTildeXNext i ω)) ∂stochP ≤
      12 * max cIn cOut * (1 + ((5 / 4 : ℝ≥0) : ℝ) ^ 2 + ((12 : ℝ≥0) : ℝ) ^ 2) *
        (2 : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) + (2 : ℝ) * stochP.real stochGoodEventᶜ) := by
  have h1 := expectedOn_wasserstein2Sq_sdeTransition_le_weighted stochPi_fst_mom2
    stochPi_snd_mom2 stochNu_mom2 stochHatPair_law stochHatPair_indep stochHatXi_law
    stochHatXi_indep stochTildePair_law stochTildePair_indep stochTildeXi_law stochTildeXi_indep
    stochTrain_indep stochTest_indep stochSplit_indep hRateIn hRateOut measurableSet_stochGoodEvent
    (dt := 1) (ε := 1) (b := fun _ ↦ stochDrift) (L_b := 5 / 4) (σ := stochSigma) (L_σ := 12)
    (fun _ ↦ measurable_const) (fun ξ ↦ measurable_stochSigma ξ)
    (fun ω hω ↦ (stochS_prop ω hω).1) (fun ω hω ↦ (stochS_prop ω hω).2.1)
    (fun ω hω ↦ (stochS_prop ω hω).2.2)
  have h2 := expected_wasserstein2Sq_sdeTransition_unitCube_le stochPi_fst_mom2
    stochPi_snd_mom2 stochNu_mom2 stochHatPair_law stochHatPair_indep stochHatXi_law
    stochHatXi_indep stochTildePair_law stochTildePair_indep stochTildeXi_law stochTildeXi_indep
    stochTrain_indep stochTest_indep stochSplit_indep hRateIn hRateOut measurableSet_stochGoodEvent
    (dt := 1) (ε := 1) (b := fun _ ↦ stochDrift) (L_b := 5 / 4) (σ := stochSigma) (L_σ := 12)
    (fun _ ↦ measurable_const) (fun ξ ↦ measurable_stochSigma ξ)
    (fun _ ↦ lipschitzWith_stochDrift.continuous) continuous_stochSigma
    (fun ω hω ↦ (stochS_prop ω hω).1) (fun ω hω ↦ (stochS_prop ω hω).2.1)
    (fun ω hω ↦ (stochS_prop ω hω).2.2) (fun ω z ↦ (stochCube_all ω z).2.2) stochPi_ae_unitCube
  have htwo : ((2 : ℕ) : ℝ) = 2 := Nat.cast_ofNat
  simp only [htwo, min_self, one_pow, one_mul] at h1 h2
  exact ⟨h1, h2⟩

private lemma stochModel_tails {cIn αIn cOut αOut : ℝ}
    (hRateIn : HasEmpiricalW2Rate (pairedInputLaw (stochPi.map Prod.fst) stochNu) cIn αIn)
    (hRateOut : HasEmpiricalW2Rate (stochPi.map Prod.snd) cOut αOut) :
    let B_in : ℝ := 16 * (cIn * (2 : ℝ) ^ (-2 / αIn) + 1)
    let B_out : ℝ := 16 * (cOut * (2 : ℝ) ^ (-2 / αOut) + 1)
    ((1 / 4 : ℝ) ≤ stochP.real {ω | wasserstein2Sq
      (sampleEmpiricalMeasure (fun i ↦ stochInterp ω (mkLifted (stochTildeXCurr i ω)
        (stochTildeXi i ω))))
      (sampleEmpiricalMeasure (fun i ↦ stochTildeXNext i ω)) ≤
      8 * ((49 / 4 : ℝ≥0) : ℝ) ^ 2 * B_in + 8 * B_out}) ∧
    ((1 / 4 : ℝ) ≤ stochP.real {ω | wasserstein2Sq
      (sampleEmpiricalMeasure (fun i ↦ residualTransition 1 (stochResidual ω)
        (mkLifted (stochTildeXCurr i ω) (stochTildeXi i ω))))
      (sampleEmpiricalMeasure (fun i ↦ stochTildeXNext i ω)) ≤
      16 * (1 + ((53 / 4 : ℝ≥0) : ℝ) ^ 2) * B_in + 8 * B_out}) ∧
    ((1 / 4 : ℝ) ≤ stochP.real {ω | wasserstein2Sq
      (sampleEmpiricalMeasure (fun i ↦ sdeTransition 1 stochDrift 1 (stochSigma ω)
        (mkLifted (stochTildeXCurr i ω) (stochTildeXi i ω))))
      (sampleEmpiricalMeasure (fun i ↦ stochTildeXNext i ω)) ≤
      16 * (1 + ((5 / 4 : ℝ≥0) : ℝ) ^ 2 + ((12 : ℝ≥0) : ℝ) ^ 2) * B_in + 8 * B_out}) := by
  have hHatZ_pi := hasLaw_pi_mkLifted stochHatPair_hasLaw_pi
    (stochHatXi_indep.hasLaw_pi stochHatXi_law) stochTrain_indep
  have hTildeZ_pi := hasLaw_pi_mkLifted stochTildePair_hasLaw_pi
    (stochTildeXi_indep.hasLaw_pi stochTildeXi_law) stochTest_indep
  have h1 := measureReal_emp_tail_le_one_sixteenth stochEta_mom2 hRateIn hHatZ_pi
  have h2 := measureReal_emp_tail_le_one_sixteenth stochEta_mom2 hRateIn hTildeZ_pi
  have h3 := measureReal_emp_tail_le_one_sixteenth stochPi_snd_mom2 hRateOut
    (stochNext_hasLaw_pi stochHatPair_hasLaw_pi)
  have h4 := measureReal_emp_tail_le_one_sixteenth stochPi_snd_mom2 hRateOut
    (stochNext_hasLaw_pi stochTildePair_hasLaw_pi)
  have hE_prob : (1 : ℝ) - 1 / 2 ≤ stochP.real stochGoodEvent := by
    linarith [one_half_le_stochGoodEvent_prob]
  have hTail_F := measureReal_wasserstein2Sq_interpolator_le_of_tail_on stochEta_mom2
    stochPi_snd_mom2 measurableSet_stochGoodEvent.nullMeasurableSet hE_prob
    (F := stochInterp) (L_F := 49 / 4)
    (fun ω hω ↦ (stochF_prop ω hω).1) (fun ω hω ↦ (stochF_prop ω hω).2) h1 h2 h3 h4
  have hTail_R := measureReal_wasserstein2Sq_residualTransition_le_of_tail_on stochEta_mom2
    stochPi_snd_mom2 measurableSet_stochGoodEvent.nullMeasurableSet hE_prob
    (dt := 1) (R := stochResidual) (L_R := 53 / 4)
    (fun ω hω ↦ (stochR_prop ω hω).1) (fun ω hω ↦ (stochR_prop ω hω).2) h1 h2 h3 h4
  have hTail_S := measureReal_wasserstein2Sq_sdeTransition_le_of_tail_on stochEta_mom2
    stochPi_snd_mom2 measurableSet_stochGoodEvent.nullMeasurableSet hE_prob
    (dt := 1) (ε := 1) (b := fun _ ↦ stochDrift) (L_b := 5 / 4) (σ := stochSigma) (L_σ := 12)
    (fun ω hω ↦ (stochS_prop ω hω).1) (fun ω hω ↦ (stochS_prop ω hω).2.1)
    (fun ω hω ↦ (stochS_prop ω hω).2.2) h1 h2 h3 h4
  have h14 : (1 : ℝ) - (1 / 4 + 1 / 2) = 1 / 4 := by norm_num
  rw [h14] at hTail_F hTail_R hTail_S
  simp only [one_pow, one_mul] at hTail_R hTail_S
  exact ⟨hTail_F, hTail_R, hTail_S⟩

/-- Joint stochastic non-vacuity witness for the repaired 2-Wasserstein generalization bounds:
in `ℝ² × ℝ⁵¹²⁰` (`M = 2`, `tildeM = 2`, `ν = (uniformSphereMeasure (LabelSpace 5120)).map (↑)`),
a genuinely stochastic four-atom Markov coupling `π = transitionCoupling ρ κ` satisfies finite
second moments, empirical `W₂²` rates, and good-event Lipschitz interpolation (`1 / 2 ≤ P.real E`),
jointly inhabiting every event-restricted, `[0, 1]ⁿ` expectation, and high-probability tail bound
(`1 / 4 ≤ P.real {...}`) for general, residual, and discretized-SDE interpolators. -/
theorem nonvacuity_repaired_wasserstein_bounds :
    ∃ (ρ : Measure (StateSpace 2)) (κ : Kernel (StateSpace 2) (StateSpace 2))
      (ν : Measure (LabelSpace 5120)) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (hatXCurr hatXNext : Fin 2 → Ω → StateSpace 2) (hatXi : Fin 2 → Ω → LabelSpace 5120)
      (tildeXCurr tildeXNext : Fin 2 → Ω → StateSpace 2)
      (tildeXi : Fin 2 → Ω → LabelSpace 5120)
      (x₀ x₁ y₀₀ y₀₁ y₁₀ y₁₁ : StateSpace 2) (E : Set Ω)
      (cIn αIn cOut αOut B_in B_out : ℝ) (L_F L_R L_b L_σ : ℝ≥0)
      (F R : Ω → LiftedSpace 2 5120 → StateSpace 2)
      (b : StateSpace 2 → StateSpace 2) (σ : Ω → LabelSpace 5120 → StateSpace 2),
      let π := transitionCoupling ρ κ
      let ρ₁ := π.map Prod.fst
      let ρ₂ := π.map Prod.snd
      let η := pairedInputLaw ρ₁ ν
      IsProbabilityMeasure ρ ∧ IsMarkovKernel κ ∧
      IsProbabilityMeasure π ∧ IsProbabilityMeasure ν ∧ IsProbabilityMeasure P ∧
      (∀ y, ρ ≠ Measure.dirac y) ∧ (∀ x y, κ x ≠ Measure.dirac y) ∧
      x₀ ≠ x₁ ∧ y₀₀ ≠ y₀₁ ∧ y₁₀ ≠ y₁₁ ∧
      ((x₀, y₀₀) ∈ π.support) ∧ ((x₀, y₀₁) ∈ π.support) ∧
      ((x₁, y₁₀) ∈ π.support) ∧ ((x₁, y₁₁) ∈ π.support) ∧
      TauCeti.HasFiniteMoment 2 ρ₁ ∧ TauCeti.HasFiniteMoment 2 ρ₂ ∧
      TauCeti.HasFiniteMoment 2 ν ∧ TauCeti.HasFiniteMoment 2 η ∧
      (∀ i, HasLaw (fun ω ↦ (hatXCurr i ω, hatXNext i ω)) π P) ∧
      iIndepFun (fun i ω ↦ (hatXCurr i ω, hatXNext i ω)) P ∧
      (∀ i, HasLaw (hatXi i) ν P) ∧ iIndepFun hatXi P ∧
      (∀ i, HasLaw (fun ω ↦ (tildeXCurr i ω, tildeXNext i ω)) π P) ∧
      iIndepFun (fun i ω ↦ (tildeXCurr i ω, tildeXNext i ω)) P ∧
      (∀ i, HasLaw (tildeXi i) ν P) ∧ iIndepFun tildeXi P ∧
      IndepFun (fun ω i ↦ (hatXCurr i ω, hatXNext i ω)) (fun ω i ↦ hatXi i ω) P ∧
      IndepFun (fun ω i ↦ (tildeXCurr i ω, tildeXNext i ω)) (fun ω i ↦ tildeXi i ω) P ∧
      IndepFun
        (fun ω ↦ ((fun i ↦ (hatXCurr i ω, hatXNext i ω)), (fun i ↦ hatXi i ω)))
        (fun ω ↦ ((fun i ↦ (tildeXCurr i ω, tildeXNext i ω)), (fun i ↦ tildeXi i ω))) P ∧
      MeasurableSet E ∧ (1 / 2 : ℝ) ≤ P.real E ∧
      HasEmpiricalW2Rate η cIn αIn ∧ HasEmpiricalW2Rate ρ₂ cOut αOut ∧
      0 < B_in ∧ 0 < B_out ∧
      (∀ ω ∈ E, LipschitzWith L_F (F ω) ∧
        InterpolatesStep (F ω) (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω)
          (fun i ↦ hatXi i ω)) ∧
      (∀ ω ∈ E, LipschitzWith L_R (R ω) ∧
        InterpolatesStep (residualTransition 1 (R ω))
          (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω) (fun i ↦ hatXi i ω)) ∧
      (∀ ω ∈ E, LipschitzWith L_b b ∧ LipschitzWith L_σ (σ ω) ∧
        InterpolatesStep (sdeTransition 1 b 1 (σ ω))
          (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω) (fun i ↦ hatXi i ω)) ∧
      (∀ ω z, F ω z ∈ unitCube 2 ∧ residualTransition 1 (R ω) z ∈ unitCube 2 ∧
        sdeTransition 1 b 1 (σ ω) z ∈ unitCube 2) ∧
      (∫ ω in E, wasserstein2Sq
          (sampleEmpiricalMeasure (fun i ↦ F ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
          (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P ≤
        mainWassersteinConst cIn cOut * (1 + (L_F : ℝ) ^ 2) *
          (2 : ℝ) ^ (-2 / mainWassersteinExp αIn αOut)) ∧
      (∫ ω, wasserstein2Sq
          (sampleEmpiricalMeasure (fun i ↦ F ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
          (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P ≤
        mainWassersteinConst cIn cOut * (1 + (L_F : ℝ) ^ 2) *
          (2 : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) + (2 : ℝ) * P.real Eᶜ) ∧
      (∫ ω in E, wasserstein2Sq
          (sampleEmpiricalMeasure
            (fun i ↦ residualTransition 1 (R ω) (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
          (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P ≤
        (8 * cIn * (1 + (L_R : ℝ) ^ 2) + 4 * cOut) *
          (2 : ℝ) ^ (-2 / mainWassersteinExp αIn αOut)) ∧
      (∫ ω, wasserstein2Sq
          (sampleEmpiricalMeasure
            (fun i ↦ residualTransition 1 (R ω) (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
          (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P ≤
        12 * max cIn cOut * (1 + (L_R : ℝ) ^ 2) *
          (2 : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) + (2 : ℝ) * P.real Eᶜ) ∧
      (∫ ω in E, wasserstein2Sq
          (sampleEmpiricalMeasure
            (fun i ↦ sdeTransition 1 b 1 (σ ω) (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
          (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P ≤
        (8 * cIn * (1 + (L_b : ℝ) ^ 2 + (L_σ : ℝ) ^ 2) + 4 * cOut) *
          (2 : ℝ) ^ (-2 / mainWassersteinExp αIn αOut)) ∧
      (∫ ω, wasserstein2Sq
          (sampleEmpiricalMeasure
            (fun i ↦ sdeTransition 1 b 1 (σ ω) (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
          (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ∂P ≤
        12 * max cIn cOut * (1 + (L_b : ℝ) ^ 2 + (L_σ : ℝ) ^ 2) *
          (2 : ℝ) ^ (-2 / mainWassersteinExp αIn αOut) + (2 : ℝ) * P.real Eᶜ) ∧
      ((1 / 4 : ℝ) ≤ P.real {ω | wasserstein2Sq
        (sampleEmpiricalMeasure (fun i ↦ F ω (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ≤
        8 * (L_F : ℝ) ^ 2 * B_in + 8 * B_out}) ∧
      ((1 / 4 : ℝ) ≤ P.real {ω | wasserstein2Sq
        (sampleEmpiricalMeasure
          (fun i ↦ residualTransition 1 (R ω) (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ≤
        16 * (1 + (L_R : ℝ) ^ 2) * B_in + 8 * B_out}) ∧
      ((1 / 4 : ℝ) ≤ P.real {ω | wasserstein2Sq
        (sampleEmpiricalMeasure
          (fun i ↦ sdeTransition 1 b 1 (σ ω) (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
        (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ≤
        16 * (1 + (L_b : ℝ) ^ 2 + (L_σ : ℝ) ^ 2) * B_in + 8 * B_out}) := by
  obtain ⟨cIn, αIn, hRateIn⟩ := stochRateIn_ex
  obtain ⟨cOut, αOut, hRateOut⟩ := stochRateOut_ex
  let B_in : ℝ := 16 * (cIn * (2 : ℝ) ^ (-2 / αIn) + 1)
  let B_out : ℝ := 16 * (cOut * (2 : ℝ) ^ (-2 / αOut) + 1)
  have hBin_pos : 0 < B_in := by
    have : 0 ≤ cIn * (2 : ℝ) ^ (-2 / αIn) :=
      mul_nonneg hRateIn.pos_const.le (Real.rpow_nonneg (by norm_num) _)
    dsimp [B_in]; linarith
  have hBout_pos : 0 < B_out := by
    have : 0 ≤ cOut * (2 : ℝ) ^ (-2 / αOut) :=
      mul_nonneg hRateOut.pos_const.le (Real.rpow_nonneg (by norm_num) _)
    dsimp [B_out]; linarith
  have ⟨hExpOn_F, hExp_F⟩ := stochModel_exp_F hRateIn hRateOut
  have ⟨hExpOn_R, hExp_R⟩ := stochModel_exp_R hRateIn hRateOut
  have ⟨hExpOn_S, hExp_S⟩ := stochModel_exp_S hRateIn hRateOut
  have ⟨hTail_F, hTail_R, hTail_S⟩ := stochModel_tails hRateIn hRateOut
  refine ⟨stochRho, stochKappa, stochNu, StochOmega, inferInstance, stochP, stochHatXCurr,
    stochHatXNext, stochHatXi, stochTildeXCurr, stochTildeXNext, stochTildeXi, stochX 0, stochX 1,
    stochY 0 0, stochY 0 1, stochY 1 0, stochY 1 1, stochGoodEvent, cIn, αIn, cOut, αOut, B_in,
    B_out, 49 / 4, 53 / 4, 5 / 4, 12, stochInterp, stochResidual, stochDrift, stochSigma, ?_⟩
  refine ⟨isProbabilityMeasure_stochRho, isMarkovKernel_stochKappa, isProbabilityMeasure_stochPi,
    isProbabilityMeasure_stochNu, isProbabilityMeasure_stochP, stochRho_ne_dirac,
    stochKappa_ne_dirac, stochX_ne, stochY_ne 0, stochY_ne 1, stochAtom_mem_support (0, 0),
    stochAtom_mem_support (0, 1), stochAtom_mem_support (1, 0), stochAtom_mem_support (1, 1), ?_⟩
  refine ⟨stochPi_fst_mom2, stochPi_snd_mom2, stochNu_mom2, stochEta_mom2, stochHatPair_law,
    stochHatPair_indep, stochHatXi_law, stochHatXi_indep, stochTildePair_law,
    stochTildePair_indep, stochTildeXi_law, stochTildeXi_indep, stochTrain_indep,
    stochTest_indep, stochSplit_indep, measurableSet_stochGoodEvent,
    one_half_le_stochGoodEvent_prob, hRateIn, hRateOut, hBin_pos, hBout_pos, ?_⟩
  exact ⟨stochF_prop, stochR_prop, stochS_prop, stochCube_all, hExpOn_F, hExp_F, hExpOn_R,
    hExp_R, hExpOn_S, hExp_S, hTail_F, hTail_R, hTail_S⟩

/-- **Joint stochastic non-vacuity witness (spherical concentration + Kirszbraun)**:
on the same genuinely stochastic four-atom Markov system (`n = 2, d = 5120, M = 2, tildeM = 2`),
every hypothesis of `measureReal_exists_kirszbraun_wasserstein2Sq_le` holds with `δ = 1 / 4`,
`δ₀ = 1 / 2`, yielding positive probability `1 / 4 ≤ P.real {...}` that a Kirszbraun interpolant
into `[0, 1]²` exists with Lipschitz constant `1 + 32 √(ln 4 / 5120)` and `W₂²` test error at most
`8 (1 + 32 √(ln 4 / 5120))² B_in + 8 B_out`. -/
theorem nonvacuity_kirszbraun_wasserstein2Sq_stochastic :
    ∃ (ρ : Measure (StateSpace 2)) (κ : Kernel (StateSpace 2) (StateSpace 2))
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (hatXCurr hatXNext : Fin 2 → Ω → StateSpace 2)
      (hatXiSph : Fin 2 → Ω → Metric.sphere (0 : LabelSpace 5120) 1)
      (tildeXCurr tildeXNext : Fin 2 → Ω → StateSpace 2)
      (tildeXi : Fin 2 → Ω → LabelSpace 5120)
      (x₀ y₀₀ y₀₁ : StateSpace 2) (B_in B_out : ℝ),
      let π := transitionCoupling ρ κ
      let B : ℝ := 1 + 32 * √(Real.log 4 / 5120)
      IsProbabilityMeasure ρ ∧ IsMarkovKernel κ ∧ IsProbabilityMeasure π ∧
      IsProbabilityMeasure P ∧ (∀ y, ρ ≠ Measure.dirac y) ∧
      (∀ x y, κ x ≠ Measure.dirac y) ∧ y₀₀ ≠ y₀₁ ∧
      ((x₀, y₀₀) ∈ π.support) ∧ ((x₀, y₀₁) ∈ π.support) ∧
      0 < B_in ∧ 0 < B_out ∧
      (1 / 4 : ℝ) ≤ P.real {ω | ∃ F : LiftedSpace 2 5120 → StateSpace 2,
        InterpolatesStep F (fun i ↦ hatXCurr i ω) (fun i ↦ hatXNext i ω)
          (fun i ↦ (hatXiSph i ω : LabelSpace 5120)) ∧
        Set.range F ⊆ unitCube 2 ∧
        LipschitzWith (Real.toNNReal B) F ∧
        wasserstein2Sq
          (sampleEmpiricalMeasure (fun i ↦ F (mkLifted (tildeXCurr i ω) (tildeXi i ω))))
          (sampleEmpiricalMeasure (fun i ↦ tildeXNext i ω)) ≤
          8 * B ^ 2 * B_in + 8 * B_out} := by
  obtain ⟨cIn, αIn, hRateIn⟩ := stochRateIn_ex
  obtain ⟨cOut, αOut, hRateOut⟩ := stochRateOut_ex
  let B_in : ℝ := 16 * (cIn * (2 : ℝ) ^ (-2 / αIn) + 1)
  let B_out : ℝ := 16 * (cOut * (2 : ℝ) ^ (-2 / αOut) + 1)
  have hBin_pos : 0 < B_in := by
    have : 0 ≤ cIn * (2 : ℝ) ^ (-2 / αIn) :=
      mul_nonneg hRateIn.pos_const.le (Real.rpow_nonneg (by norm_num) _)
    dsimp [B_in]; linarith
  have hBout_pos : 0 < B_out := by
    have : 0 ≤ cOut * (2 : ℝ) ^ (-2 / αOut) :=
      mul_nonneg hRateOut.pos_const.le (Real.rpow_nonneg (by norm_num) _)
    dsimp [B_out]; linarith
  have hHatZ_pi := hasLaw_pi_mkLifted stochHatPair_hasLaw_pi
    (stochHatXi_indep.hasLaw_pi stochHatXi_law) stochTrain_indep
  have hTildeZ_pi := hasLaw_pi_mkLifted stochTildePair_hasLaw_pi
    (stochTildeXi_indep.hasLaw_pi stochTildeXi_law) stochTest_indep
  have h1 := measureReal_emp_tail_le_one_sixteenth stochEta_mom2 hRateIn hHatZ_pi
  have h2 := measureReal_emp_tail_le_one_sixteenth stochEta_mom2 hRateIn hTildeZ_pi
  have h3 := measureReal_emp_tail_le_one_sixteenth stochPi_snd_mom2 hRateOut
    (stochNext_hasLaw_pi stochHatPair_hasLaw_pi)
  have h4 := measureReal_emp_tail_le_one_sixteenth stochPi_snd_mom2 hRateOut
    (stochNext_hasLaw_pi stochTildePair_hasLaw_pi)
  have hHatNext_cube : ∀ᵐ ω ∂stochP, ∀ i : Fin 2, stochHatXNext i ω ∈ unitCube 2 := by
    rw [ae_all_iff]
    intro i
    exact ((stochHatPair_law i).ae_iff
      ((isClosed_unitCube 2).preimage continuous_snd).measurableSet.mem).mpr stochPi_ae_unitCube
  have hd : max (lipschitzSlackConst (1 / 32) (1 / 2) ^ 2 *
      Real.log (((1 + 1) * 2 : ℕ) : ℝ)) 2 ≤ (5120 : ℝ) := by
    rw [lipschitzSlackConst_one_div_32_half]
    have hlog4 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    norm_num; linarith
  have hK := measureReal_exists_kirszbraun_wasserstein2Sq_le stochEta_mom2 stochPi_snd_mom2
    stochHatXiSph_indep stochHatXiSph_law hHatNext_cube (δ := 1 / 4) (δ₀ := 1 / 2)
    (by decide) (by norm_num) (by norm_num) hd h1 h2 h3 h4
  have hB_eq : (√((2 : ℕ) : ℝ) / √2) *
      (1 + lipschitzSlackConst (1 / 32) (1 / 2) *
        √(Real.log (((1 + 1) * 2 : ℕ) : ℝ) / ((5120 : ℕ) : ℝ))) =
      1 + 32 * √(Real.log 4 / 5120) := by
    norm_num [lipschitzSlackConst_one_div_32_half]
  have h14 : (1 : ℝ) - (1 / 4 + 1 / 2) = 1 / 4 := by norm_num
  rw [hB_eq, h14] at hK
  exact ⟨stochRho, stochKappa, StochOmega, inferInstance, stochP, stochHatXCurr, stochHatXNext,
    stochHatXiSph, stochTildeXCurr, stochTildeXNext, stochTildeXi, stochX 0, stochY 0 0, stochY 0 1,
    B_in, B_out, isProbabilityMeasure_stochRho, isMarkovKernel_stochKappa,
    isProbabilityMeasure_stochPi, isProbabilityMeasure_stochP, stochRho_ne_dirac,
    stochKappa_ne_dirac, stochY_ne 0, stochAtom_mem_support (0, 0), stochAtom_mem_support (0, 1),
    hBin_pos, hBout_pos, hK⟩

end StochModel5120

end Papers.arxiv_2605_29194
