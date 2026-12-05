module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Maziane, Ammar Mahran, Artavazd
   Maranjyan, Peter Richtárik, "LOSCAR-SGD: Local SGD with Communication-Computation Overlap and
   Delay-Corrected Sparse Model Averaging", arXiv:2605.20866 (v1),
   https://arxiv.org/abs/2605.20866. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Compression.RandK
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_20866.Timing

import PaperLib.Optimization.Compression.Contractive

/-!
# Sparsification, Merge Operators, and Standing Assumptions for LOSCAR-SGD

Formalizes the Rand-$K$ coordinate projection compressor, overwrite and delay-corrected merge
operators, and standing optimization and stochastic-gradient assumptions for LOSCAR-SGD
(`arXiv:2605.20866v1`, Sections 2–3).

## Main declarations

- **Coordinate sparsification & merge rules**: `sparsityFraction`, `complementFraction`,
  `maskProj`, `workerAvg`, `serverMessage`, `overwriteMerge`, `delayCorrectedMerge`,
  `IsRandKMaskSeq`, `integral_maskProj`, `integral_norm_sub_maskProj_add_sq`,
  `delayCorrectedMerge_serverMessage_eq`.
- **Problem & stochastic assumptions**: `IsLowerBoundedBy`, `IsLSmooth`,
  `IsLSmooth.hasLipschitzGrad`, `AreSamplesAndMasksIndep`, `IsUnbiasedGrad`,
  `HasBoundedVariance`, `HasBoundedSecondMoment`.

## Source correspondence

Anchored to `draft.tex` (`arXiv:2605.20866v1`):
- `\label{alg:general}`, `\label{eq:corrected_merge}`: `sparsityFraction`,
  `complementFraction`, `maskProj`, `workerAvg`, `serverMessage`, `overwriteMerge`,
  `delayCorrectedMerge`.
- `\label{ass:lower_bounded}`, `\label{ass:bounded_second_moment}`:
  `IsLowerBoundedBy`, `IsLSmooth`, `AreSamplesAndMasksIndep`, `IsUnbiasedGrad`,
  `HasBoundedVariance`, `HasBoundedSecondMoment`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_20866

/-! ### Rand-K coordinate projection and merge operators -/

/-- Sparsification fraction $p = K / d$ via `Optimization.randKRatio`. -/
def sparsityFraction (d K : ℕ) : ℝ :=
  Optimization.randKRatio (Fin d) K

theorem sparsityFraction_def (d K : ℕ) :
    sparsityFraction d K = (K : ℝ) / (d : ℝ) := by
  simp [sparsityFraction, Optimization.randKRatio_def]

/-- Complementary non-communicated fraction $q = 1 - p = 1 - K / d$. -/
def complementFraction (d K : ℕ) : ℝ :=
  1 - sparsityFraction d K

theorem complementFraction_def (d K : ℕ) :
    complementFraction d K = 1 - sparsityFraction d K := by
  rw [complementFraction]

theorem sparsityFraction_add_complementFraction (d K : ℕ) :
    sparsityFraction d K + complementFraction d K = 1 := by
  rw [complementFraction_def]
  ring

theorem complementFraction_nonneg {d K : ℕ} (hK_pos : 1 ≤ K) (hKd : K ≤ d) :
    0 ≤ complementFraction d K := by
  have hmem := Optimization.randKRatio_mem_Ioc (ι := Fin d) hK_pos (by simpa using hKd)
  rw [complementFraction_def, sparsityFraction]
  linarith [hmem.2]

theorem sparsityFraction_pos {d K : ℕ} (hK_pos : 1 ≤ K) (hKd : K ≤ d) :
    0 < sparsityFraction d K := by
  rw [sparsityFraction]
  exact (Optimization.randKRatio_mem_Ioc (ι := Fin d) hK_pos (by simpa using hKd)).1

/-- Unscaled coordinate projection $\mathcal{C}_S(x) = \mathrm{Proj}_S(x)$ onto coordinates in
`S ⊆ Fin d`. -/
def maskProj {d : ℕ} (S : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ if j ∈ S then x j else 0

theorem maskProj_def {d : ℕ} (S : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    maskProj S x = WithLp.toLp 2 fun j ↦ if j ∈ S then x j else 0 := by
  rw [maskProj]

@[simp, grind =]
theorem maskProj_apply {d : ℕ} (S : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    maskProj S x j = if j ∈ S then x j else 0 := by
  rw [maskProj]

@[simp, grind =]
theorem maskProj_zero {d : ℕ} (S : Finset (Fin d)) :
    maskProj S (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext j
  simp

theorem maskProj_add {d : ℕ} (S : Finset (Fin d)) (x y : EuclideanSpace ℝ (Fin d)) :
    maskProj S (x + y) = maskProj S x + maskProj S y := by
  ext j
  by_cases hj : j ∈ S <;> simp [hj]

theorem maskProj_sub {d : ℕ} (S : Finset (Fin d)) (x y : EuclideanSpace ℝ (Fin d)) :
    maskProj S (x - y) = maskProj S x - maskProj S y := by
  ext j
  by_cases hj : j ∈ S <;> simp [hj]

theorem maskProj_smul {d : ℕ} (S : Finset (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    maskProj S (c • x) = c • maskProj S x := by
  ext j
  by_cases hj : j ∈ S <;> simp [hj]

theorem maskProj_sum {α : Type*} {d : ℕ} (S : Finset (Fin d)) (s : Finset α)
    (v : α → EuclideanSpace ℝ (Fin d)) :
    maskProj S (∑ a ∈ s, v a) = ∑ a ∈ s, maskProj S (v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, maskProj_add, ih, Finset.sum_insert ha]

theorem norm_maskProj_le {d : ℕ} (S : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖maskProj S x‖ ≤ ‖x‖ := by
  have hsq : ‖maskProj S x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j ∈ S <;> simp [hj, sq_nonneg]
  nlinarith [norm_nonneg (maskProj S x), norm_nonneg x]

theorem measurable_uncurry_maskProj (d : ℕ) :
    Measurable (Function.uncurry (maskProj (d := d))) := by
  refine (stronglyMeasurable_uncurry_of_countable fun S ↦ ?_).measurable
  refine ((PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).comp
    (continuous_pi fun j ↦ ?_)).stronglyMeasurable
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceIte]
    exact PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j
  · simp only [hj, ↓reduceIte]
    exact continuous_const

/-- Relation between unscaled `maskProj` and unbiased `Optimization.randKApply`:
$\mathrm{Proj}_S(x) = p \cdot \mathrm{randKApply}(S, x)$ for $1 \le K \le d$. -/
theorem maskProj_eq_smul_randKApply {d K : ℕ} (hK_pos : 1 ≤ K) (hKd : K ≤ d)
    (S : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    maskProj S x = sparsityFraction d K • Optimization.randKApply (Fin d) K S x := by
  have h := Optimization.unscaled_randKApply_eq (ι := Fin d) hK_pos (by simpa using hKd) S x
  simpa [maskProj_def, sparsityFraction_def] using h.symm

/-- Expectation of unscaled Rand-$K$ coordinate projection:
$\mathbb{E}[\mathrm{Proj}_S(x)] = \frac{K}{d} x$. -/
theorem integral_maskProj {d K : ℕ} (hK_pos : 1 ≤ K) (hKd : K ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ S, maskProj S x ∂(Optimization.randKMeasure (Fin d) (k := K) (by simpa using hKd)) =
      sparsityFraction d K • x := by
  simp_rw [maskProj_eq_smul_randKApply hK_pos hKd _ x]
  rw [integral_smul, Optimization.integral_randKApply hK_pos (by simpa using hKd) x]

/-- Exact Rand-$K$ residual second-moment identity:
$\mathbb{E}[\|(I - \mathrm{Proj}_S) a + b\|^2] = q \|a\|^2 + 2 q \langle a, b \rangle + \|b\|^2$. -/
theorem integral_norm_sub_maskProj_add_sq {d K : ℕ} (hK_pos : 1 ≤ K) (hKd : K ≤ d)
    (a b : EuclideanSpace ℝ (Fin d)) :
    ∫ S, ‖(a - maskProj S a) + b‖ ^ 2
        ∂(Optimization.randKMeasure (Fin d) (k := K) (by simpa using hKd)) =
      complementFraction d K * ‖a‖ ^ 2 + 2 * complementFraction d K * ⟪a, b⟫ + ‖b‖ ^ 2 := by
  set μ := Optimization.randKMeasure (Fin d) (k := K) (by simpa using hKd)
  have horth : ∀ S : Finset (Fin d), ‖a - maskProj S a‖ ^ 2 = ⟪a - maskProj S a, a⟫ := by
    intro S
    rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ S <;> simp [hj, sq]
  have hexp : ∀ S : Finset (Fin d),
      ‖(a - maskProj S a) + b‖ ^ 2 =
        ⟪a - maskProj S a, a⟫ + 2 * ⟪a - maskProj S a, b⟫ + ‖b‖ ^ 2 := by
    intro S
    rw [norm_add_sq_real, horth S]
  simp_rw [hexp]
  have hint_diff : Integrable (fun S ↦ a - maskProj S a) μ := Integrable.of_finite
  have hint1 : Integrable (fun S ↦ ⟪a - maskProj S a, a⟫) μ := Integrable.of_finite
  have hint2 : Integrable (fun S ↦ 2 * ⟪a - maskProj S a, b⟫) μ := Integrable.of_finite
  have hint3 : Integrable (fun _ : Finset (Fin d) ↦ ‖b‖ ^ 2) μ := Integrable.of_finite
  rw [integral_add (f := fun S ↦ ⟪a - maskProj S a, a⟫ + 2 * ⟪a - maskProj S a, b⟫)
      (g := fun _ ↦ ‖b‖ ^ 2) (hint1.add hint2) hint3,
    integral_add (f := fun S ↦ ⟪a - maskProj S a, a⟫)
      (g := fun S ↦ 2 * ⟪a - maskProj S a, b⟫) hint1 hint2,
    integral_const_mul, integral_const]
  have hmean_diff : ∫ S, (a - maskProj S a) ∂μ = complementFraction d K • a := by
    rw [integral_sub (integrable_const a) Integrable.of_finite, integral_const, probReal_univ,
      one_smul, integral_maskProj hK_pos hKd a, complementFraction_def, sub_smul, one_smul]
  have hinner : ∀ u : EuclideanSpace ℝ (Fin d),
      ∫ S, ⟪a - maskProj S a, u⟫ ∂μ = complementFraction d K * ⟪a, u⟫ := by
    intro u
    have hclm := (innerSL ℝ u).integral_comp_comm hint_diff
    simp only [innerSL_apply_apply] at hclm
    rw [show (fun S ↦ ⟪a - maskProj S a, u⟫) = fun S ↦ ⟪u, a - maskProj S a⟫ from
        funext fun S ↦ real_inner_comm u (a - maskProj S a),
      hclm, hmean_diff, real_inner_smul_right, real_inner_comm a u]
  rw [hinner a, hinner b, real_inner_self_eq_norm_sq, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- Worker average $\bar v = \frac{1}{n} \sum_{i=1}^n v_i$ in `EuclideanSpace ℝ (Fin d)`. -/
def workerAvg {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((n : ℝ))⁻¹ • ∑ i : Fin n, v i

theorem workerAvg_def {n d : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    workerAvg v = ((n : ℝ))⁻¹ • ∑ i : Fin n, v i := by
  rw [workerAvg]

@[simp]
theorem workerAvg_const {n d : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin d)) :
    workerAvg (fun _ : Fin n ↦ x) = x := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [workerAvg_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_ne, one_smul]

theorem workerAvg_add {n d : ℕ} (u v : Fin n → EuclideanSpace ℝ (Fin d)) :
    workerAvg (fun i ↦ u i + v i) = workerAvg u + workerAvg v := by
  rw [workerAvg_def, workerAvg_def, workerAvg_def, Finset.sum_add_distrib, smul_add]

theorem workerAvg_sub {n d : ℕ} (u v : Fin n → EuclideanSpace ℝ (Fin d)) :
    workerAvg (fun i ↦ u i - v i) = workerAvg u - workerAvg v := by
  rw [workerAvg_def, workerAvg_def, workerAvg_def, Finset.sum_sub_distrib, smul_sub]

/-- Aggregated server sparse message $m^r = \frac{1}{n} \sum_{i=1}^n \mathcal{C}_{S_r}(y_i^r)$. -/
def serverMessage {n d : ℕ} (S : Finset (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  workerAvg fun i ↦ maskProj S (y i)

theorem serverMessage_def {n d : ℕ} (S : Finset (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    serverMessage S y = workerAvg fun i ↦ maskProj S (y i) := by
  rw [serverMessage]

/-- Because all workers share the mask `S`, averaging compressed messages equals compressing
the average model: $m^r = \mathrm{Proj}_{S_r}(\bar y^r)$. -/
theorem serverMessage_eq_maskProj_workerAvg {n d : ℕ} (S : Finset (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    serverMessage S y = maskProj S (workerAvg y) := by
  rw [serverMessage_def, workerAvg_def, workerAvg_def, maskProj_smul, maskProj_sum]

/-- Naive overwrite merge rule replacing coordinates in `S` with the delayed server message
and keeping `z` elsewhere. -/
def overwriteMerge {d : ℕ} (S : Finset (Fin d))
    (m z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ if j ∈ S then m j else z j

theorem overwriteMerge_def {d : ℕ} (S : Finset (Fin d))
    (m z : EuclideanSpace ℝ (Fin d)) :
    overwriteMerge S m z = WithLp.toLp 2 fun j ↦ if j ∈ S then m j else z j := by
  rw [overwriteMerge]

@[simp, grind =]
theorem overwriteMerge_apply {d : ℕ} (S : Finset (Fin d))
    (m z : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    overwriteMerge S m z j = if j ∈ S then m j else z j := by
  rw [overwriteMerge]

/-- Delay-corrected merge rule (`\label{alg:general}`, line 20): adds the overlap progress
$z_{i,j}^r - y_{i,j}^r$ to $m_j^r$ on coordinates $j \in S$, and retains $z_{i,j}^r$ for
$j \notin S$. -/
def delayCorrectedMerge {d : ℕ} (S : Finset (Fin d))
    (m y z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ if j ∈ S then m j + (z j - y j) else z j

theorem delayCorrectedMerge_def {d : ℕ} (S : Finset (Fin d))
    (m y z : EuclideanSpace ℝ (Fin d)) :
    delayCorrectedMerge S m y z =
      WithLp.toLp 2 fun j ↦ if j ∈ S then m j + (z j - y j) else z j := by
  rw [delayCorrectedMerge]

@[simp, grind =]
theorem delayCorrectedMerge_apply {d : ℕ} (S : Finset (Fin d))
    (m y z : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    delayCorrectedMerge S m y z j = if j ∈ S then m j + (z j - y j) else z j := by
  rw [delayCorrectedMerge]

/-- Vector decomposition of the delay-corrected merge:
when $m = \mathrm{serverMessage}(S, y)$,
$x_i^{r+1} = z_i^r + \mathrm{Proj}_S(\bar y^r - y_i^r)$. -/
theorem delayCorrectedMerge_serverMessage_eq {n d : ℕ} (S : Finset (Fin d))
    (y z : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    delayCorrectedMerge S (serverMessage S y) (y i) (z i) =
      z i + maskProj S (workerAvg y - y i) := by
  rw [serverMessage_eq_maskProj_workerAvg]
  ext j
  by_cases hj : j ∈ S <;> simp [hj]; ring

/-- When $z = y$ (zero overlap steps), delay-corrected merge agrees identically with the naive
overwrite merge. -/
theorem delayCorrectedMerge_eq_overwriteMerge_of_eq {d : ℕ} (S : Finset (Fin d))
    (m y : EuclideanSpace ℝ (Fin d)) :
    delayCorrectedMerge S m y y = overwriteMerge S m y := by
  ext j
  by_cases hj : j ∈ S <;> simp [hj]

/-! ### Standing objective and stochastic-gradient assumptions -/

/-- Assumption 2.2:
$f(x) \ge f^\star$ for all $x \in \mathbb{R}^d$. -/
def IsLowerBoundedBy {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ f x

theorem isLowerBoundedBy_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar : ℝ) :
    IsLowerBoundedBy f fStar = ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ f x := by
  rw [IsLowerBoundedBy]

@[simp, grind =]
theorem isLowerBoundedBy_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar : ℝ} :
    IsLowerBoundedBy f fStar ↔ ∀ x : EuclideanSpace ℝ (Fin d), fStar ≤ f x := by
  rw [IsLowerBoundedBy]

/-- Assumption 2.3: $f : \mathbb{R}^d \to \mathbb{R}$ is differentiable
and $L$-smooth with $L > 0$, i.e., $\|\nabla f(x) - \nabla f(y)\| \le L \|x - y\|$ globally. -/
def IsLSmooth {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) : Prop :=
  0 < L ∧ Differentiable ℝ f ∧
    ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖

theorem isLSmooth_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    IsLSmooth f L = (0 < L ∧ Differentiable ℝ f ∧
      ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) := by
  rw [IsLSmooth]

@[simp, grind =]
theorem isLSmooth_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} :
    IsLSmooth f L ↔ 0 < L ∧ Differentiable ℝ f ∧
      ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := by
  rw [IsLSmooth]

/-- Bridge from `IsLSmooth` to `TauCeti.HasLipschitzGrad`, providing the quadratic upper bound
$f(y) \le f(x) + \langle \nabla f(x), y - x \rangle + \frac{L}{2} \|y - x\|^2$ and sandwich. -/
theorem IsLSmooth.hasLipschitzGrad {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hf : IsLSmooth f L) : TauCeti.HasLipschitzGrad L f (gradient f) := by
  refine ⟨hf.1.le, fun x ↦ ?_, hf.2.2⟩
  exact hasGradientAt_iff_hasFDerivAt.mp (hf.2.1 x).hasGradientAt

/-- Assumption 2.4: all stochastic data samples $\{\xi_{i,t}^r\}$ and
all sparsification masks $\{S_r\}$ across rounds, workers, and local steps are mutually
independent random variables. -/
def AreSamplesAndMasksIndep {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d : ℕ} (P : Measure Ω) (ξ : ℕ → Fin n → ℕ → Ω → Ξ)
    (S : ℕ → Ω → Finset (Fin d)) : Prop :=
  (∀ r i t, Measurable (ξ r i t)) ∧
    (∀ r, Measurable (S r)) ∧
    ProbabilityTheory.iIndep
      (Sum.elim
        (fun p : ℕ × Fin n × ℕ ↦ MeasurableSpace.comap (ξ p.1 p.2.1 p.2.2) inferInstance)
        (fun r : ℕ ↦ MeasurableSpace.comap (S r) inferInstance)) P

theorem areSamplesAndMasksIndep_def {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d : ℕ} (P : Measure Ω) (ξ : ℕ → Fin n → ℕ → Ω → Ξ)
    (S : ℕ → Ω → Finset (Fin d)) :
    AreSamplesAndMasksIndep P ξ S =
      ((∀ r i t, Measurable (ξ r i t)) ∧
        (∀ r, Measurable (S r)) ∧
        ProbabilityTheory.iIndep
          (Sum.elim
            (fun p : ℕ × Fin n × ℕ ↦
              MeasurableSpace.comap (ξ p.1 p.2.1 p.2.2) inferInstance)
            (fun r : ℕ ↦ MeasurableSpace.comap (S r) inferInstance)) P) := by
  rw [AreSamplesAndMasksIndep]

@[simp, grind =]
theorem areSamplesAndMasksIndep_iff {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d : ℕ} {P : Measure Ω} {ξ : ℕ → Fin n → ℕ → Ω → Ξ}
    {S : ℕ → Ω → Finset (Fin d)} :
    AreSamplesAndMasksIndep P ξ S ↔
      (∀ r i t, Measurable (ξ r i t)) ∧
        (∀ r, Measurable (S r)) ∧
        ProbabilityTheory.iIndep
          (Sum.elim
            (fun p : ℕ × Fin n × ℕ ↦
              MeasurableSpace.comap (ξ p.1 p.2.1 p.2.2) inferInstance)
            (fun r : ℕ ↦ MeasurableSpace.comap (S r) inferInstance)) P := by
  rw [AreSamplesAndMasksIndep]

/-- Uniform Rand-$K$ mask sampling across rounds (`Section 3`): each mask $S_r$ has marginal
law `Optimization.randKMeasure (Fin d) _`. -/
def IsRandKMaskSeq {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ}
    (P : Measure Ω) (hKd : K ≤ d) (S : ℕ → Ω → Finset (Fin d)) : Prop :=
  (∀ r, Measurable (S r)) ∧
    ∀ r, Measure.map (S r) P = Optimization.randKMeasure (Fin d) (k := K) (by simpa using hKd)

theorem isRandKMaskSeq_def {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ}
    (P : Measure Ω) (hKd : K ≤ d) (S : ℕ → Ω → Finset (Fin d)) :
    IsRandKMaskSeq P hKd S =
      ((∀ r, Measurable (S r)) ∧
        ∀ r, Measure.map (S r) P =
          Optimization.randKMeasure (Fin d) (k := K) (by simpa using hKd)) := by
  rw [IsRandKMaskSeq]

@[simp, grind =]
theorem isRandKMaskSeq_iff {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ}
    {P : Measure Ω} {hKd : K ≤ d} {S : ℕ → Ω → Finset (Fin d)} :
    IsRandKMaskSeq P hKd S ↔
      (∀ r, Measurable (S r)) ∧
        ∀ r, Measure.map (S r) P =
          Optimization.randKMeasure (Fin d) (k := K) (by simpa using hKd) := by
  rw [IsRandKMaskSeq]

/-- Assumption 2.5: for every worker $i$ and evaluation point
$x \in \mathbb{R}^d$, $g_i(x, \xi_{i,t}^r)$ is integrable with expectation $\nabla f(x)$. -/
def IsUnbiasedGrad {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {n d : ℕ}
    (P : Measure Ω) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) : Prop :=
  (∀ i, Measurable (Function.uncurry (g i))) ∧
    (∀ r i t x, Integrable (fun z ↦ g i x z) (P.map (ξ r i t))) ∧
    ∀ r i t x, ∫ z, g i x z ∂(P.map (ξ r i t)) = gradient f x

theorem isUnbiasedGrad_def {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {n d : ℕ}
    (P : Measure Ω) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) :
    IsUnbiasedGrad P f g ξ =
      ((∀ i, Measurable (Function.uncurry (g i))) ∧
        (∀ r i t x, Integrable (fun z ↦ g i x z) (P.map (ξ r i t))) ∧
        ∀ r i t x, ∫ z, g i x z ∂(P.map (ξ r i t)) = gradient f x) := by
  rw [IsUnbiasedGrad]

@[simp, grind =]
theorem isUnbiasedGrad_iff {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {n d : ℕ}
    {P : Measure Ω} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} :
    IsUnbiasedGrad P f g ξ ↔
      (∀ i, Measurable (Function.uncurry (g i))) ∧
        (∀ r i t x, Integrable (fun z ↦ g i x z) (P.map (ξ r i t))) ∧
        ∀ r i t x, ∫ z, g i x z ∂(P.map (ξ r i t)) = gradient f x := by
  rw [IsUnbiasedGrad]

/-- Assumption 2.6: for every worker $i$ and point
$x \in \mathbb{R}^d$, $\mathbb{E}[\|g_i(x, \xi_{i,t}^r) - \nabla f(x)\|^2] \le \sigma^2$. -/
def HasBoundedVariance {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {n d : ℕ}
    (P : Measure Ω) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (σ : ℝ) : Prop :=
  (∀ i, Measurable (Function.uncurry (g i))) ∧
    (∀ r i t x, Integrable (fun z ↦ ‖g i x z - gradient f x‖ ^ 2) (P.map (ξ r i t))) ∧
    ∀ r i t x, ∫ z, ‖g i x z - gradient f x‖ ^ 2 ∂(P.map (ξ r i t)) ≤ σ ^ 2

theorem hasBoundedVariance_def {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {n d : ℕ}
    (P : Measure Ω) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (σ : ℝ) :
    HasBoundedVariance P f g ξ σ =
      ((∀ i, Measurable (Function.uncurry (g i))) ∧
        (∀ r i t x, Integrable (fun z ↦ ‖g i x z - gradient f x‖ ^ 2) (P.map (ξ r i t))) ∧
        ∀ r i t x, ∫ z, ‖g i x z - gradient f x‖ ^ 2 ∂(P.map (ξ r i t)) ≤ σ ^ 2) := by
  rw [HasBoundedVariance]

@[simp, grind =]
theorem hasBoundedVariance_iff {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {n d : ℕ}
    {P : Measure Ω} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {σ : ℝ} :
    HasBoundedVariance P f g ξ σ ↔
      (∀ i, Measurable (Function.uncurry (g i))) ∧
        (∀ r i t x, Integrable (fun z ↦ ‖g i x z - gradient f x‖ ^ 2) (P.map (ξ r i t))) ∧
        ∀ r i t x, ∫ z, ‖g i x z - gradient f x‖ ^ 2 ∂(P.map (ξ r i t)) ≤ σ ^ 2 := by
  rw [HasBoundedVariance]

/-- Assumption 2.7: there exists $G > 0$ such that for
every worker $i$ and point $x \in \mathbb{R}^d$,
$\mathbb{E}[\|g_i(x, \xi_{i,t}^r)\|^2] \le G^2$. -/
def HasBoundedSecondMoment {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {n d : ℕ}
    (P : Measure Ω) (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (G : ℝ) : Prop :=
  0 < G ∧ (∀ i, Measurable (Function.uncurry (g i))) ∧
    (∀ r i t x, Integrable (fun z ↦ ‖g i x z‖ ^ 2) (P.map (ξ r i t))) ∧
    ∀ r i t x, ∫ z, ‖g i x z‖ ^ 2 ∂(P.map (ξ r i t)) ≤ G ^ 2

theorem hasBoundedSecondMoment_def {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d : ℕ} (P : Measure Ω)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (G : ℝ) :
    HasBoundedSecondMoment P g ξ G =
      (0 < G ∧ (∀ i, Measurable (Function.uncurry (g i))) ∧
        (∀ r i t x, Integrable (fun z ↦ ‖g i x z‖ ^ 2) (P.map (ξ r i t))) ∧
        ∀ r i t x, ∫ z, ‖g i x z‖ ^ 2 ∂(P.map (ξ r i t)) ≤ G ^ 2) := by
  rw [HasBoundedSecondMoment]

@[simp, grind =]
theorem hasBoundedSecondMoment_iff {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d : ℕ} {P : Measure Ω}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {G : ℝ} :
    HasBoundedSecondMoment P g ξ G ↔
      0 < G ∧ (∀ i, Measurable (Function.uncurry (g i))) ∧
        (∀ r i t x, Integrable (fun z ↦ ‖g i x z‖ ^ 2) (P.map (ξ r i t))) ∧
        ∀ r i t x, ∫ z, ‖g i x z‖ ^ 2 ∂(P.map (ξ r i t)) ≤ G ^ 2 := by
  rw [HasBoundedSecondMoment]

end Papers.arxiv_2605_20866
