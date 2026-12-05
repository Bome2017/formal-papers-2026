module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Peregudin, Ngoc Tuan Dinh, "Exact
   Noise Limits for Bounded Scalar Stabilization Experiments", arXiv:2609.39895 (v1),
   https://arxiv.org/abs/2609.39895. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Core Definitions for Bounded Scalar Stabilization Experiments

Formalizes the scalar discrete-time linear system, disturbance-energy consistency set,
three stabilization certificates (individual stabilizability, common stabilizing gain,
and common quadratic Lyapunov certificate), finite-horizon noise thresholds, global ceilings,
and scale/sign normalization symmetries from Section II (`\label{sec:problem}`) and
Section III (`\label{sec:converse}`) of Peregudin and Dinh (`arXiv:2609.39895v1`).

## Main declarations

* `Papers.«arxiv-2609.39895».scalarTrajectory`: state evolution `x_{k+1} = a x_k + b u_k + w_k`
  with `x_0 = 0`.
* `Papers.«arxiv-2609.39895».l2NormSq`, `Papers.«arxiv-2609.39895».l2Norm`,
  `Papers.«arxiv-2609.39895».innerProd`: finite-horizon `ℓ²` energy, Euclidean norm, and inner
  product on `T`-sample sequences.
* `Papers.«arxiv-2609.39895».consistentModels`: set `Σ_ε` of real parameter pairs `(α, β)`
  consistent with a realized record `(u, x)` under energy budget `ε² T`.
* `Papers.«arxiv-2609.39895».CertLevel`, `Papers.«arxiv-2609.39895».levelProp`: individual
  stabilizability (`i = 1`), common stabilizing gain (`i = 2`), and common quadratic Lyapunov
  certificate (`i = 3`).
* `Papers.«arxiv-2609.39895».IsSuccessfulInput`, `Papers.«arxiv-2609.39895».noiseThreshold`,
  `Papers.«arxiv-2609.39895».globalNoiseCeiling`: worst-case successful inputs, horizon thresholds
  `ε_i(T)`, and global ceilings `ε_i^⋆`.
* `Papers.«arxiv-2609.39895».individualCeilingFormula`,
  `Papers.«arxiv-2609.39895».commonCeilingFormula`: closed-form ceiling expressions.

## Source correspondence

* `\eqref{eq:system}`: `scalarTrajectory`.
* `\eqref{eq:consistency}`: `consistentModels`.
* `\label{sec:problem}` items 1–3: `IsIndividuallyStabilizable`, `HasCommonGain`,
  `HasCommonQuadraticCert`, `CertLevel`, `levelProp`.
* `\eqref{eq:ceiling}`: `noiseThreshold`, `globalNoiseCeiling`.
* `\eqref{eq:individual-ceiling}`, `\eqref{eq:common-ceiling}`: `individualCeilingFormula`,
  `commonCeilingFormula`.
* `\eqref{eq:normalized}` and Section IV-D sign-reversal symmetry: `isSuccessfulInput_norm_iff`,
  `isSuccessfulInput_neg_drift_iff`.
-/

public section

namespace Papers.arxiv_2609_39895

/-- State trajectory `x_0, x_1, ...` of the scalar discrete-time system
`x_{k+1} = a * x_k + b * u_k + w_k` initialized at `x_0 = 0`. -/
def scalarTrajectory (a b : ℝ) (u w : ℕ → ℝ) : ℕ → ℝ :=
  Nat.rec 0 (fun k xk ↦ a * xk + b * u k + w k)

@[simp]
theorem scalarTrajectory_zero (a b : ℝ) (u w : ℕ → ℝ) :
    scalarTrajectory a b u w 0 = 0 := by
  unfold scalarTrajectory; rfl

@[simp]
theorem scalarTrajectory_succ (a b : ℝ) (u w : ℕ → ℝ) (k : ℕ) :
    scalarTrajectory a b u w (k + 1) =
      a * scalarTrajectory a b u w k + b * u k + w k := by
  unfold scalarTrajectory; rfl

/-- Squared Euclidean `ℓ²` energy `∑_{k=0}^{T-1} v_k^2` of a `T`-sample sequence. -/
def l2NormSq (T : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range T, (v k) ^ 2

theorem l2NormSq_def (T : ℕ) (v : ℕ → ℝ) :
    l2NormSq T v = ∑ k ∈ Finset.range T, (v k) ^ 2 := by
  unfold l2NormSq; rfl

@[simp]
theorem l2NormSq_zero (v : ℕ → ℝ) : l2NormSq 0 v = 0 := by
  simp [l2NormSq]

theorem l2NormSq_succ (T : ℕ) (v : ℕ → ℝ) :
    l2NormSq (T + 1) v = l2NormSq T v + (v T) ^ 2 := by
  simp [l2NormSq, Finset.sum_range_succ]

theorem l2NormSq_nonneg (T : ℕ) (v : ℕ → ℝ) : 0 ≤ l2NormSq T v := by
  unfold l2NormSq
  exact Finset.sum_nonneg fun k _ ↦ sq_nonneg (v k)

@[simp]
theorem l2NormSq_const_zero (T : ℕ) : l2NormSq T (fun _ ↦ 0) = 0 := by
  simp [l2NormSq]

theorem l2NormSq_smul (T : ℕ) (c : ℝ) (v : ℕ → ℝ) :
    l2NormSq T (fun k ↦ c * v k) = c ^ 2 * l2NormSq T v := by
  simp only [l2NormSq, mul_pow, Finset.mul_sum]

theorem l2NormSq_neg (T : ℕ) (v : ℕ → ℝ) :
    l2NormSq T (fun k ↦ -v k) = l2NormSq T v := by
  simp [l2NormSq]

theorem l2NormSq_eq_zero_iff (T : ℕ) (v : ℕ → ℝ) :
    l2NormSq T v = 0 ↔ ∀ k ∈ Finset.range T, v k = 0 := by
  rw [l2NormSq, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (v k)]
  simp

/-- Euclidean `ℓ²` norm `√(∑_{k=0}^{T-1} v_k^2)` of a `T`-sample sequence. -/
noncomputable def l2Norm (T : ℕ) (v : ℕ → ℝ) : ℝ :=
  Real.sqrt (l2NormSq T v)

theorem l2Norm_def (T : ℕ) (v : ℕ → ℝ) :
    l2Norm T v = Real.sqrt (l2NormSq T v) := by
  unfold l2Norm; rfl

theorem l2Norm_nonneg (T : ℕ) (v : ℕ → ℝ) : 0 ≤ l2Norm T v :=
  Real.sqrt_nonneg _

@[simp]
theorem l2Norm_sq (T : ℕ) (v : ℕ → ℝ) : (l2Norm T v) ^ 2 = l2NormSq T v :=
  Real.sq_sqrt (l2NormSq_nonneg T v)

@[simp]
theorem l2Norm_const_zero (T : ℕ) : l2Norm T (fun _ ↦ 0) = 0 := by
  simp [l2Norm]

theorem l2Norm_smul (T : ℕ) (c : ℝ) (v : ℕ → ℝ) :
    l2Norm T (fun k ↦ c * v k) = |c| * l2Norm T v := by
  rw [l2Norm, l2NormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, l2Norm]

theorem l2Norm_neg (T : ℕ) (v : ℕ → ℝ) :
    l2Norm T (fun k ↦ -v k) = l2Norm T v := by
  simp [l2Norm, l2NormSq_neg]

theorem l2Norm_eq_euclideanNorm (T : ℕ) (v : ℕ → ℝ) :
    l2Norm T v = ‖(WithLp.equiv 2 (Fin T → ℝ)).symm (fun k : Fin T ↦ v k)‖ := by
  rw [l2Norm, l2NormSq, EuclideanSpace.norm_eq]
  congr 1
  dsimp [WithLp.equiv]
  simp only [sq_abs]
  exact (Fin.sum_univ_eq_sum_range (fun k ↦ v k ^ 2) T).symm

/-- Finite-horizon Euclidean inner product `∑_{k=0}^{T-1} u_k v_k`. -/
def innerProd (T : ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range T, u k * v k

theorem innerProd_def (T : ℕ) (u v : ℕ → ℝ) :
    innerProd T u v = ∑ k ∈ Finset.range T, u k * v k := by
  unfold innerProd; rfl

theorem innerProd_comm (T : ℕ) (u v : ℕ → ℝ) :
    innerProd T u v = innerProd T v u := by
  simp only [innerProd, mul_comm]

theorem innerProd_self (T : ℕ) (u : ℕ → ℝ) :
    innerProd T u u = l2NormSq T u := by
  simp [innerProd, l2NormSq, sq]

theorem innerProd_add_left (T : ℕ) (u₁ u₂ v : ℕ → ℝ) :
    innerProd T (fun k ↦ u₁ k + u₂ k) v = innerProd T u₁ v + innerProd T u₂ v := by
  simp [innerProd, add_mul, Finset.sum_add_distrib]

theorem innerProd_sub_left (T : ℕ) (u₁ u₂ v : ℕ → ℝ) :
    innerProd T (fun k ↦ u₁ k - u₂ k) v = innerProd T u₁ v - innerProd T u₂ v := by
  simp [innerProd, sub_mul, Finset.sum_sub_distrib]

theorem innerProd_add_right (T : ℕ) (u v₁ v₂ : ℕ → ℝ) :
    innerProd T u (fun k ↦ v₁ k + v₂ k) = innerProd T u v₁ + innerProd T u v₂ := by
  simp [innerProd, mul_add, Finset.sum_add_distrib]

theorem innerProd_sub_right (T : ℕ) (u v₁ v₂ : ℕ → ℝ) :
    innerProd T u (fun k ↦ v₁ k - v₂ k) = innerProd T u v₁ - innerProd T u v₂ := by
  simp [innerProd, mul_sub, Finset.sum_sub_distrib]

theorem innerProd_smul_left (T : ℕ) (c : ℝ) (u v : ℕ → ℝ) :
    innerProd T (fun k ↦ c * u k) v = c * innerProd T u v := by
  simp [innerProd, mul_assoc, Finset.mul_sum]

theorem innerProd_smul_right (T : ℕ) (c : ℝ) (u v : ℕ → ℝ) :
    innerProd T u (fun k ↦ c * v k) = c * innerProd T u v := by
  simp [innerProd, mul_left_comm, Finset.mul_sum]

theorem l2NormSq_add (T : ℕ) (u v : ℕ → ℝ) :
    l2NormSq T (fun k ↦ u k + v k) =
      l2NormSq T u + 2 * innerProd T u v + l2NormSq T v := by
  simp only [l2NormSq, innerProd, add_sq, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem l2NormSq_sub (T : ℕ) (u v : ℕ → ℝ) :
    l2NormSq T (fun k ↦ u k - v k) =
      l2NormSq T u - 2 * innerProd T u v + l2NormSq T v := by
  simp only [l2NormSq, innerProd, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc]

theorem abs_innerProd_le (T : ℕ) (u v : ℕ → ℝ) :
    |innerProd T u v| ≤ l2Norm T u * l2Norm T v := by
  let eu : EuclideanSpace ℝ (Fin T) := (WithLp.equiv 2 (Fin T → ℝ)).symm (fun k : Fin T ↦ u k)
  let ev : EuclideanSpace ℝ (Fin T) := (WithLp.equiv 2 (Fin T → ℝ)).symm (fun k : Fin T ↦ v k)
  have hinner : innerProd T u v = @inner ℝ _ _ eu ev := by
    rw [innerProd, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    dsimp [eu, ev, WithLp.equiv]
    simp only [starRingEnd_apply, star_trivial, mul_comm]
    exact (Fin.sum_univ_eq_sum_range (fun k ↦ u k * v k) T).symm
  rw [hinner, l2Norm_eq_euclideanNorm, l2Norm_eq_euclideanNorm]
  exact abs_real_inner_le_norm eu ev

theorem l2Norm_add_le (T : ℕ) (u v : ℕ → ℝ) :
    l2Norm T (fun k ↦ u k + v k) ≤ l2Norm T u + l2Norm T v := by
  have h1 : (l2Norm T (fun k ↦ u k + v k)) ^ 2 ≤ (l2Norm T u + l2Norm T v) ^ 2 := by
    rw [l2Norm_sq, l2NormSq_add]
    have hcs := le_trans (le_abs_self _) (abs_innerProd_le T u v)
    nlinarith [l2Norm_sq T u, l2Norm_sq T v]
  nlinarith [l2Norm_nonneg T (fun k ↦ u k + v k), l2Norm_nonneg T u, l2Norm_nonneg T v]

theorem l2Norm_sub_le (T : ℕ) (u v : ℕ → ℝ) :
    l2Norm T (fun k ↦ u k - v k) ≤ l2Norm T u + l2Norm T v := by
  have h : (fun k ↦ u k - v k) = (fun k ↦ u k + -v k) := by
    ext k; ring
  rw [h]
  simpa [l2Norm_neg] using l2Norm_add_le T u (fun k ↦ -v k)

/-- Input amplitude constraint `|u_k| ≤ uBar` for all `0 ≤ k < T`. -/
def isBoundedInput (uBar : ℝ) (T : ℕ) (u : ℕ → ℝ) : Prop :=
  ∀ k ∈ Finset.range T, |u k| ≤ uBar

theorem isBoundedInput_def (uBar : ℝ) (T : ℕ) (u : ℕ → ℝ) :
    isBoundedInput uBar T u = ∀ k ∈ Finset.range T, |u k| ≤ uBar := by
  unfold isBoundedInput; rfl

theorem l2NormSq_le_of_isBoundedInput {uBar : ℝ} {T : ℕ} {u : ℕ → ℝ}
    (hu : isBoundedInput uBar T u) :
    l2NormSq T u ≤ uBar ^ 2 * (T : ℝ) := by
  calc
    l2NormSq T u = ∑ k ∈ Finset.range T, |u k| ^ 2 := by
      simp [l2NormSq, sq_abs]
    _ ≤ ∑ _k ∈ Finset.range T, uBar ^ 2 := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      exact pow_le_pow_left₀ (abs_nonneg _) (hu k hk) 2
    _ = uBar ^ 2 * (T : ℝ) := by
      simp [mul_comm]

theorem l2Norm_le_of_isBoundedInput {uBar : ℝ} (huBar : 0 ≤ uBar) {T : ℕ} {u : ℕ → ℝ}
    (hu : isBoundedInput uBar T u) :
    l2Norm T u ≤ uBar * Real.sqrt T := by
  rw [l2Norm]
  calc
    Real.sqrt (l2NormSq T u) ≤ Real.sqrt (uBar ^ 2 * (T : ℝ)) :=
      Real.sqrt_le_sqrt (l2NormSq_le_of_isBoundedInput hu)
    _ = uBar * Real.sqrt T := by
      rw [Real.sqrt_mul (sq_nonneg uBar), Real.sqrt_sq huBar]

/-- Admissible disturbance energy condition `0 ≤ eps` and `‖w‖₂ ≤ eps * √T`. -/
noncomputable def isAdmissibleDisturbance (eps : ℝ) (T : ℕ) (w : ℕ → ℝ) : Prop :=
  0 ≤ eps ∧ l2Norm T w ≤ eps * Real.sqrt T

theorem isAdmissibleDisturbance_def (eps : ℝ) (T : ℕ) (w : ℕ → ℝ) :
    isAdmissibleDisturbance eps T w = (0 ≤ eps ∧ l2Norm T w ≤ eps * Real.sqrt T) := by
  unfold isAdmissibleDisturbance; rfl

theorem isAdmissibleDisturbance_iff_sq {eps : ℝ} (heps : 0 ≤ eps) (T : ℕ) (w : ℕ → ℝ) :
    isAdmissibleDisturbance eps T w ↔ l2NormSq T w ≤ eps ^ 2 * (T : ℝ) := by
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨heps, ?_⟩⟩
  · have hsq : (l2Norm T w) ^ 2 ≤ (eps * Real.sqrt T) ^ 2 :=
      pow_le_pow_left₀ (l2Norm_nonneg T w) h 2
    rw [l2Norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)] at hsq
    exact hsq
  · rw [l2Norm]
    calc
      Real.sqrt (l2NormSq T w) ≤ Real.sqrt (eps ^ 2 * (T : ℝ)) := Real.sqrt_le_sqrt h
      _ = eps * Real.sqrt T := by
        rw [Real.sqrt_mul (sq_nonneg eps), Real.sqrt_sq heps]

theorem isAdmissibleDisturbance_zero {eps : ℝ} (heps : 0 ≤ eps) (T : ℕ) :
    isAdmissibleDisturbance eps T (fun _ ↦ 0) := by
  refine ⟨heps, ?_⟩
  rw [l2Norm_const_zero]
  exact mul_nonneg heps (Real.sqrt_nonneg T)

/-- Set `Σ_ε` of real parameter pairs `(α, β)` consistent with input `u`, state trajectory `x`,
and noise budget `ε² T`. -/
def consistentModels (T : ℕ) (u x : ℕ → ℝ) (eps : ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | l2NormSq T (fun k ↦ x (k + 1) - p.1 * x k - p.2 * u k) ≤ eps ^ 2 * (T : ℝ) }

@[simp]
theorem mem_consistentModels_iff (T : ℕ) (u x : ℕ → ℝ) (eps : ℝ) (p : ℝ × ℝ) :
    p ∈ consistentModels T u x eps ↔
      l2NormSq T (fun k ↦ x (k + 1) - p.1 * x k - p.2 * u k) ≤ eps ^ 2 * (T : ℝ) := by
  unfold consistentModels; rfl

theorem mem_consistentModels_iff_l2Norm {eps : ℝ} (heps : 0 ≤ eps) (T : ℕ)
    (u x : ℕ → ℝ) (p : ℝ × ℝ) :
    p ∈ consistentModels T u x eps ↔
      l2Norm T (fun k ↦ x (k + 1) - p.1 * x k - p.2 * u k) ≤ eps * Real.sqrt T := by
  rw [mem_consistentModels_iff, ← isAdmissibleDisturbance_iff_sq heps, isAdmissibleDisturbance_def]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨heps, h⟩⟩

theorem true_plant_mem_consistentModels {a b eps : ℝ} {T : ℕ} {u w : ℕ → ℝ}
    (hw : isAdmissibleDisturbance eps T w) :
    (a, b) ∈ consistentModels T u (scalarTrajectory a b u w) eps := by
  rw [mem_consistentModels_iff]
  have hres : (fun k ↦ scalarTrajectory a b u w (k + 1) - a * scalarTrajectory a b u w k -
      b * u k) = w := by
    ext k
    simp only [scalarTrajectory_succ]
    ring
  rw [hres]
  exact (isAdmissibleDisturbance_iff_sq hw.1 T w).mp hw

/-- Requirement 1 (individual stabilizability): every consistent pair `(α, β) ∈ S` admits a
stabilizing scalar feedback gain `K` with `|α + β K| < 1`. -/
def IsIndividuallyStabilizable (S : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, ∃ K : ℝ, |p.1 + p.2 * K| < 1

theorem isIndividuallyStabilizable_def (S : Set (ℝ × ℝ)) :
    IsIndividuallyStabilizable S = ∀ p ∈ S, ∃ K : ℝ, |p.1 + p.2 * K| < 1 := by
  unfold IsIndividuallyStabilizable; rfl

theorem exists_gain_iff (p : ℝ × ℝ) :
    (∃ K : ℝ, |p.1 + p.2 * K| < 1) ↔ ¬(p.2 = 0 ∧ 1 ≤ |p.1|) := by
  by_cases hb : p.2 = 0
  · simp [hb]
  · refine ⟨fun _ ↦ by simp [hb], fun _ ↦ ⟨-p.1 / p.2, ?_⟩⟩
    have hmul : p.1 + p.2 * (-p.1 / p.2) = 0 := by
      field_simp [hb]
      ring
    simp [hmul]

theorem isIndividuallyStabilizable_iff (S : Set (ℝ × ℝ)) :
    IsIndividuallyStabilizable S ↔ ∀ p ∈ S, ¬(p.2 = 0 ∧ 1 ≤ |p.1|) := by
  simp only [IsIndividuallyStabilizable, exists_gain_iff]

/-- Requirement 2 (common gain): a single scalar feedback gain `K` satisfies `|α + β K| < 1`
for every `(α, β) ∈ S`. -/
def HasCommonGain (S : Set (ℝ × ℝ)) : Prop :=
  ∃ K : ℝ, ∀ p ∈ S, |p.1 + p.2 * K| < 1

theorem hasCommonGain_def (S : Set (ℝ × ℝ)) :
    HasCommonGain S = ∃ K : ℝ, ∀ p ∈ S, |p.1 + p.2 * K| < 1 := by
  unfold HasCommonGain; rfl

/-- Requirement 3 (common quadratic certificate): there exist `K ∈ ℝ` and `P > 0` such that
`P (α + β K)^2 - P < 0` for every `(α, β) ∈ S`. -/
def HasCommonQuadraticCert (S : Set (ℝ × ℝ)) : Prop :=
  ∃ (K P : ℝ), 0 < P ∧ ∀ p ∈ S, P * (p.1 + p.2 * K) ^ 2 - P < 0

theorem hasCommonQuadraticCert_def (S : Set (ℝ × ℝ)) :
    HasCommonQuadraticCert S =
      ∃ (K P : ℝ), 0 < P ∧ ∀ p ∈ S, P * (p.1 + p.2 * K) ^ 2 - P < 0 := by
  unfold HasCommonQuadraticCert; rfl

theorem hasCommonQuadraticCert_iff_hasCommonGain (S : Set (ℝ × ℝ)) :
    HasCommonQuadraticCert S ↔ HasCommonGain S := by
  refine ⟨fun ⟨K, P, hP, hcert⟩ ↦ ⟨K, fun p hp ↦ ?_⟩,
    fun ⟨K, hgain⟩ ↦ ⟨K, 1, zero_lt_one, fun p hp ↦ ?_⟩⟩
  · have h1 : P * (p.1 + p.2 * K) ^ 2 < P * 1 := by linarith [hcert p hp]
    have h2 : (p.1 + p.2 * K) ^ 2 < 1 := lt_of_mul_lt_mul_left h1 hP.le
    rw [← sq_abs] at h2
    nlinarith [abs_nonneg (p.1 + p.2 * K)]
  · have h1 := hgain p hp
    have h2 : |p.1 + p.2 * K| ^ 2 < 1 ^ 2 := by nlinarith [abs_nonneg (p.1 + p.2 * K)]
    rw [sq_abs] at h2
    linarith

theorem hasCommonGain_imp_isIndividuallyStabilizable {S : Set (ℝ × ℝ)} (h : HasCommonGain S) :
    IsIndividuallyStabilizable S := by
  rcases h with ⟨K, hK⟩
  exact fun p hp ↦ ⟨K, hK p hp⟩

/-- The three stabilization certification levels considered in the paper. -/
inductive CertLevel : Type
  | individual
  | commonGain
  | commonQuadratic
  deriving DecidableEq

/-- Certification requirement associated with `lvl : CertLevel`. -/
def levelProp : CertLevel → Set (ℝ × ℝ) → Prop
  | .individual => IsIndividuallyStabilizable
  | .commonGain => HasCommonGain
  | .commonQuadratic => HasCommonQuadraticCert

@[simp]
theorem levelProp_individual (S : Set (ℝ × ℝ)) :
    levelProp .individual S = IsIndividuallyStabilizable S := by
  unfold levelProp; rfl

@[simp]
theorem levelProp_commonGain (S : Set (ℝ × ℝ)) :
    levelProp .commonGain S = HasCommonGain S := by
  unfold levelProp; rfl

@[simp]
theorem levelProp_commonQuadratic (S : Set (ℝ × ℝ)) :
    levelProp .commonQuadratic S = HasCommonQuadraticCert S := by
  unfold levelProp; rfl

/-- An input sequence `u` is successful at level `lvl`, horizon `T`, and noise level `eps` if
`0 ≤ eps`, `|u_k| ≤ uBar` for `k < T`, and every admissible disturbance yields a record satisfying
`levelProp lvl`. -/
noncomputable def IsSuccessfulInput (lvl : CertLevel) (a b uBar : ℝ) (T : ℕ)
    (u : ℕ → ℝ) (eps : ℝ) : Prop :=
  0 ≤ eps ∧ isBoundedInput uBar T u ∧
    ∀ w : ℕ → ℝ, isAdmissibleDisturbance eps T w →
      levelProp lvl (consistentModels T u (scalarTrajectory a b u w) eps)

theorem isSuccessfulInput_def (lvl : CertLevel) (a b uBar : ℝ) (T : ℕ)
    (u : ℕ → ℝ) (eps : ℝ) :
    IsSuccessfulInput lvl a b uBar T u eps =
      (0 ≤ eps ∧ isBoundedInput uBar T u ∧
        ∀ w : ℕ → ℝ, isAdmissibleDisturbance eps T w →
          levelProp lvl (consistentModels T u (scalarTrajectory a b u w) eps)) := by
  unfold IsSuccessfulInput; rfl

theorem isSuccessfulInput_mono_eps {lvl : CertLevel} {a b uBar : ℝ} {T : ℕ} {u : ℕ → ℝ}
    {eps₁ eps₂ : ℝ} (h1 : 0 ≤ eps₁) (h12 : eps₁ ≤ eps₂)
    (hsucc : IsSuccessfulInput lvl a b uBar T u eps₂) :
    IsSuccessfulInput lvl a b uBar T u eps₁ := by
  refine ⟨h1, hsucc.2.1, fun w hw ↦ ?_⟩
  have hw2 : isAdmissibleDisturbance eps₂ T w :=
    ⟨le_trans h1 h12, le_trans hw.2 (mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg T))⟩
  have hcons : consistentModels T u (scalarTrajectory a b u w) eps₁ ⊆
      consistentModels T u (scalarTrajectory a b u w) eps₂ := by
    intro p hp
    rw [mem_consistentModels_iff] at hp ⊢
    exact le_trans hp (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ h1 h12 2) (Nat.cast_nonneg T))
  have h2 := hsucc.2.2 w hw2
  cases lvl with
  | individual => exact fun p hp ↦ h2 p (hcons hp)
  | commonGain => rcases h2 with ⟨K, hK⟩; exact ⟨K, fun p hp ↦ hK p (hcons hp)⟩
  | commonQuadratic =>
    rcases h2 with ⟨K, P, hP, hKP⟩
    exact ⟨K, P, hP, fun p hp ↦ hKP p (hcons hp)⟩

/-- Finite-horizon noise threshold `ε_i(T)` defined as the supremum of successful noise levels
(defaulting to `0` when no noise level is successful, via `Real.sSup_empty`). -/
noncomputable def noiseThreshold (lvl : CertLevel) (a b uBar : ℝ) (T : ℕ) : ℝ :=
  sSup { eps : ℝ | ∃ u : ℕ → ℝ, IsSuccessfulInput lvl a b uBar T u eps }

theorem noiseThreshold_def (lvl : CertLevel) (a b uBar : ℝ) (T : ℕ) :
    noiseThreshold lvl a b uBar T =
      sSup { eps : ℝ | ∃ u : ℕ → ℝ, IsSuccessfulInput lvl a b uBar T u eps } := by
  unfold noiseThreshold; rfl

/-- Global scalar noise ceiling `ε_i^⋆ = sup_{T ≥ 1} ε_i(T)`. -/
noncomputable def globalNoiseCeiling (lvl : CertLevel) (a b uBar : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ T : ℕ, 1 ≤ T ∧ r = noiseThreshold lvl a b uBar T }

theorem globalNoiseCeiling_def (lvl : CertLevel) (a b uBar : ℝ) :
    globalNoiseCeiling lvl a b uBar =
      sSup { r : ℝ | ∃ T : ℕ, 1 ≤ T ∧ r = noiseThreshold lvl a b uBar T } := by
  unfold globalNoiseCeiling; rfl

/-- Closed-form individual stabilizability noise ceiling `ε_1^⋆`. -/
noncomputable def individualCeilingFormula (a b uBar : ℝ) : ℝ :=
  if |a| < 1 then
    |b| * uBar / (1 + Real.sqrt ((1 + a ^ 2) / 2))
  else
    |b| * uBar / 2

theorem individualCeilingFormula_def (a b uBar : ℝ) :
    individualCeilingFormula a b uBar =
      if |a| < 1 then
        |b| * uBar / (1 + Real.sqrt ((1 + a ^ 2) / 2))
      else
        |b| * uBar / 2 := by
  unfold individualCeilingFormula; rfl

/-- Closed-form common-gain / common-quadratic noise ceiling `ε_2^⋆ = ε_3^⋆`. -/
noncomputable def commonCeilingFormula (a b uBar : ℝ) : ℝ :=
  |b| * uBar / (1 + max 1 |a|)

theorem commonCeilingFormula_def (a b uBar : ℝ) :
    commonCeilingFormula a b uBar = |b| * uBar / (1 + max 1 |a|) := by
  unfold commonCeilingFormula; rfl

/-! ### Scale Normalization and Drift-Sign Symmetries -/

/-- Rescaling `(b, uBar, eps)` to `(1, 1, eps / (|b| * uBar))` preserves `IsSuccessfulInput`. -/
theorem isSuccessfulInput_norm_iff {lvl : CertLevel} {a b uBar : ℝ}
    (hb : b ≠ 0) (huBar : 0 < uBar) {T : ℕ} {u : ℕ → ℝ} {eps : ℝ} :
    IsSuccessfulInput lvl a b uBar T u eps ↔
      IsSuccessfulInput lvl a 1 1 T (fun k ↦ (b / |b|) * (u k / uBar))
        (eps / (|b| * uBar)) := by
  have hbu : 0 < |b| * uBar := mul_pos (abs_pos.mpr hb) huBar
  have habs_ne : |b| ≠ 0 := abs_ne_zero.mpr hb
  have huBar_ne : uBar ≠ 0 := huBar.ne'
  have hsgn_eq : b / |b| = if 0 ≤ b then 1 else -1 := by
    split_ifs with h0
    · rw [abs_of_nonneg h0, div_self hb]
    · rw [abs_of_neg (not_le.mp h0), div_neg, div_self hb]
  have hsgn_abs : |b / (|b|)| = 1 := by
    rw [hsgn_eq]; split_ifs <;> norm_num
  have hq_eq : ∀ k, 1 * ((b / |b|) * (u k / uBar)) = (b * u k) / (|b| * uBar) := by
    intro k
    rw [hsgn_eq]
    split_ifs with h0
    · rw [abs_of_nonneg h0]; field_simp [hb, huBar_ne]
    · rw [abs_of_neg (not_le.mp h0)]; field_simp [hb, huBar_ne]
  have htraj : ∀ w : ℕ → ℝ, ∀ k,
      scalarTrajectory a 1 (fun n ↦ (b / |b|) * (u n / uBar))
        (fun n ↦ w n / (|b| * uBar)) k =
      scalarTrajectory a b u w k / (|b| * uBar) := by
    intro w k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [scalarTrajectory_succ, ih, hq_eq]
      ring
  have hcons_eq : ∀ (w : ℕ → ℝ) (α β : ℝ),
      l2NormSq T (fun k ↦
        scalarTrajectory a 1 (fun n ↦ (b / |b|) * (u n / uBar))
          (fun n ↦ w n / (|b| * uBar)) (k + 1) -
        α * scalarTrajectory a 1 (fun n ↦ (b / |b|) * (u n / uBar))
          (fun n ↦ w n / (|b| * uBar)) k -
        β * ((b / |b|) * (u k / uBar))) =
      (|b| * uBar)⁻¹ ^ 2 * l2NormSq T (fun k ↦
        scalarTrajectory a b u w (k + 1) - α * scalarTrajectory a b u w k -
        (β * b) * u k) := by
    intro w α β
    rw [← l2NormSq_smul]
    congr 1
    ext k
    rw [htraj w (k + 1), htraj w k]
    have h1 : 1 * ((b / |b|) * (u k / uBar)) = (b * u k) / (|b| * uBar) := hq_eq k
    have h2 : (b / |b|) * (u k / uBar) = (b * u k) / (|b| * uBar) := by linarith
    rw [h2]
    ring
  refine ⟨fun ⟨heps, hub, hsucc⟩ ↦ ?_, fun ⟨heps', hqb, hsucc'⟩ ↦ ?_⟩
  · refine ⟨div_nonneg heps hbu.le, fun k hk ↦ ?_, fun v hv ↦ ?_⟩
    · rw [abs_mul, hsgn_abs, one_mul, abs_div, abs_of_pos huBar]
      exact (div_le_one huBar).mpr (hub k hk)
    · let w : ℕ → ℝ := fun k ↦ (|b| * uBar) * v k
      have hw : isAdmissibleDisturbance eps T w := by
        refine ⟨heps, ?_⟩
        rw [l2Norm_smul, abs_of_pos hbu]
        have h1 := mul_le_mul_of_nonneg_left hv.2 hbu.le
        have h2 : |b| * uBar * (eps / (|b| * uBar) * Real.sqrt T) = eps * Real.sqrt T := by
          field_simp [hbu.ne']
        linarith
      have hv_eq : (fun k ↦ w k / (|b| * uBar)) = v := by
        ext k; simp [w, hbu.ne']
      have hlvl := hsucc w hw
      have hmap : ∀ p ∈ consistentModels T (fun n ↦ (b / |b|) * (u n / uBar))
          (scalarTrajectory a 1 (fun n ↦ (b / |b|) * (u n / uBar)) v)
          (eps / (|b| * uBar)),
          (p.1, p.2 * b) ∈ consistentModels T u (scalarTrajectory a b u w) eps := by
        intro p hp
        rw [mem_consistentModels_iff, ← hv_eq, hcons_eq] at hp
        rw [mem_consistentModels_iff]
        have hmul := mul_le_mul_of_nonneg_left hp (sq_nonneg (|b| * uBar))
        have hleft : (|b| * uBar) ^ 2 * ((|b| * uBar)⁻¹ ^ 2 *
            l2NormSq T (fun k ↦ scalarTrajectory a b u w (k + 1) -
              p.1 * scalarTrajectory a b u w k - (p.2 * b) * u k)) =
            l2NormSq T (fun k ↦ scalarTrajectory a b u w (k + 1) -
              p.1 * scalarTrajectory a b u w k - (p.2 * b) * u k) := by
          field_simp [hbu.ne']
        have hright : (|b| * uBar) ^ 2 * ((eps / (|b| * uBar)) ^ 2 * (T : ℝ)) =
            eps ^ 2 * (T : ℝ) := by
          field_simp [hbu.ne']
        linarith
      have hK_alg : ∀ (p : ℝ × ℝ) (K : ℝ),
          p.1 + p.2 * (K * b) = p.1 + (p.2 * b) * K := by
        intro p K; ring
      cases lvl with
      | individual =>
        intro p hp
        rcases hlvl _ (hmap p hp) with ⟨K, hK⟩
        refine ⟨K * b, ?_⟩
        rw [hK_alg]
        exact hK
      | commonGain =>
        rcases hlvl with ⟨K, hK⟩
        refine ⟨K * b, fun p hp ↦ ?_⟩
        rw [hK_alg]
        exact hK _ (hmap p hp)
      | commonQuadratic =>
        rcases hlvl with ⟨K, P, hP, hKP⟩
        refine ⟨K * b, P, hP, fun p hp ↦ ?_⟩
        rw [hK_alg]
        exact hKP _ (hmap p hp)
  · have heps : 0 ≤ eps := by
      have h1 := mul_nonneg heps' hbu.le
      rwa [div_mul_cancel₀ _ hbu.ne'] at h1
    refine ⟨heps, fun k hk ↦ ?_, fun w hw ↦ ?_⟩
    · have h1 := hqb k hk
      rw [abs_mul, hsgn_abs, one_mul, abs_div, abs_of_pos huBar, div_le_one huBar] at h1
      exact h1
    · let v : ℕ → ℝ := fun k ↦ w k / (|b| * uBar)
      have hv : isAdmissibleDisturbance (eps / (|b| * uBar)) T v := by
        refine ⟨heps', ?_⟩
        have hv_smul : v = fun k ↦ (|b| * uBar)⁻¹ * w k := by
          ext k; simp [v, div_eq_inv_mul]
        rw [hv_smul, l2Norm_smul, abs_of_pos (inv_pos.mpr hbu)]
        have h1 := mul_le_mul_of_nonneg_left hw.2 (inv_pos.mpr hbu).le
        have h2 : (|b| * uBar)⁻¹ * (eps * Real.sqrt T) = eps / (|b| * uBar) * Real.sqrt T := by
          ring
        linarith
      have hlvl := hsucc' v hv
      have hmap : ∀ p ∈ consistentModels T u (scalarTrajectory a b u w) eps,
          (p.1, p.2 / b) ∈
            consistentModels T (fun n ↦ (b / |b|) * (u n / uBar))
              (scalarTrajectory a 1 (fun n ↦ (b / |b|) * (u n / uBar)) v)
              (eps / (|b| * uBar)) := by
        intro p hp
        rw [mem_consistentModels_iff, hcons_eq, div_mul_cancel₀ _ hb]
        rw [mem_consistentModels_iff] at hp
        have hmul := mul_le_mul_of_nonneg_left hp (sq_nonneg (|b| * uBar)⁻¹)
        have hright : (|b| * uBar)⁻¹ ^ 2 * (eps ^ 2 * (T : ℝ)) =
            (eps / (|b| * uBar)) ^ 2 * (T : ℝ) := by
          field_simp [hbu.ne']
        linarith
      have hgain_equiv : ∀ (p : ℝ × ℝ) (K : ℝ),
          p.1 + (p.2 / b) * K = p.1 + p.2 * (K / b) := by
        intro p K; ring
      cases lvl with
      | individual =>
        intro p hp
        rcases hlvl _ (hmap p hp) with ⟨K, hK⟩
        refine ⟨K / b, ?_⟩
        rw [← hgain_equiv]
        exact hK
      | commonGain =>
        rcases hlvl with ⟨K, hK⟩
        refine ⟨K / b, fun p hp ↦ ?_⟩
        rw [← hgain_equiv]
        exact hK _ (hmap p hp)
      | commonQuadratic =>
        rcases hlvl with ⟨K, P, hP, hKP⟩
        refine ⟨K / b, P, hP, fun p hp ↦ ?_⟩
        rw [← hgain_equiv]
        exact hKP _ (hmap p hp)

/-- Sign-alternation symmetry `x_k ↦ (-1)^k x_k`, `(q_k, v_k) ↦ (-1)^{k+1} (q_k, v_k)` maps
drift `a` to `-a` while preserving input bounds, noise energy, and all certification levels. -/
theorem isSuccessfulInput_neg_drift_iff {lvl : CertLevel} {a : ℝ} {T : ℕ}
    {q : ℕ → ℝ} {delta : ℝ} :
    IsSuccessfulInput lvl a 1 1 T q delta ↔
      IsSuccessfulInput lvl (-a) 1 1 T (fun k ↦ (-1 : ℝ) ^ (k + 1) * q k) delta := by
  have hpow_abs : ∀ m : ℕ, |(-1 : ℝ) ^ m| = 1 := by
    intro m; simp
  have hpow_sq : ∀ m : ℕ, ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    intro m; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have htraj : ∀ (u w : ℕ → ℝ) (k : ℕ),
      scalarTrajectory (-a) 1 (fun n ↦ (-1 : ℝ) ^ (n + 1) * u n)
        (fun n ↦ (-1 : ℝ) ^ (n + 1) * w n) k =
      (-1 : ℝ) ^ k * scalarTrajectory a 1 u w k := by
    intro u w k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [scalarTrajectory_succ, scalarTrajectory_succ, ih, pow_succ']
      ring
  have hres : ∀ (u w : ℕ → ℝ) (α β : ℝ),
      l2NormSq T (fun k ↦
        scalarTrajectory (-a) 1 (fun n ↦ (-1 : ℝ) ^ (n + 1) * u n)
          (fun n ↦ (-1 : ℝ) ^ (n + 1) * w n) (k + 1) -
        α * scalarTrajectory (-a) 1 (fun n ↦ (-1 : ℝ) ^ (n + 1) * u n)
          (fun n ↦ (-1 : ℝ) ^ (n + 1) * w n) k -
        β * ((-1 : ℝ) ^ (k + 1) * u k)) =
      l2NormSq T (fun k ↦
        scalarTrajectory a 1 u w (k + 1) - (-α) * scalarTrajectory a 1 u w k - β * u k) := by
    intro u w α β
    simp only [l2NormSq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [htraj u w (k + 1), htraj u w k]
    have hfactor : (-1 : ℝ) ^ (k + 1) * scalarTrajectory a 1 u w (k + 1) -
        α * ((-1 : ℝ) ^ k * scalarTrajectory a 1 u w k) - β * ((-1 : ℝ) ^ (k + 1) * u k) =
        (-1 : ℝ) ^ (k + 1) * (scalarTrajectory a 1 u w (k + 1) -
          (-α) * scalarTrajectory a 1 u w k - β * u k) := by
      rw [pow_succ']; ring
    rw [hfactor, mul_pow, hpow_sq, one_mul]
  have hw_norm : ∀ w : ℕ → ℝ,
      l2Norm T (fun k ↦ (-1 : ℝ) ^ (k + 1) * w k) = l2Norm T w := by
    intro w
    simp only [l2Norm, l2NormSq, mul_pow, hpow_sq, one_mul]
  refine ⟨fun ⟨hdelta, hqb, hsucc⟩ ↦ ?_, fun ⟨hdelta, hqb', hsucc'⟩ ↦ ?_⟩
  · refine ⟨hdelta, fun k hk ↦ ?_, fun v hv ↦ ?_⟩
    · rw [abs_mul, hpow_abs, one_mul]
      exact hqb k hk
    · let w : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (k + 1) * v k
      have hw : isAdmissibleDisturbance delta T w := by
        refine ⟨hdelta, ?_⟩
        rw [hw_norm]
        exact hv.2
      have hv_eq : (fun k ↦ (-1 : ℝ) ^ (k + 1) * w k) = v := by
        ext k
        simp only [w, ← mul_assoc, ← sq, hpow_sq, one_mul]
      have hlvl := hsucc w hw
      have hmap : ∀ p ∈ consistentModels T (fun n ↦ (-1 : ℝ) ^ (n + 1) * q n)
          (scalarTrajectory (-a) 1 (fun n ↦ (-1 : ℝ) ^ (n + 1) * q n) v) delta,
          (-p.1, p.2) ∈ consistentModels T q (scalarTrajectory a 1 q w) delta := by
        intro p hp
        rw [mem_consistentModels_iff, ← hv_eq, hres] at hp
        exact hp
      cases lvl with
      | individual =>
        intro p hp
        rcases hlvl _ (hmap p hp) with ⟨K, hK⟩
        refine ⟨-K, ?_⟩
        have h1 : |p.1 + p.2 * (-K)| = |-p.1 + p.2 * K| := by
          rw [← abs_neg]
          congr 1; ring
        rw [h1]; exact hK
      | commonGain =>
        rcases hlvl with ⟨K, hK⟩
        refine ⟨-K, fun p hp ↦ ?_⟩
        have h1 : |p.1 + p.2 * (-K)| = |-p.1 + p.2 * K| := by
          rw [← abs_neg]
          congr 1; ring
        rw [h1]; exact hK _ (hmap p hp)
      | commonQuadratic =>
        rcases hlvl with ⟨K, P, hP, hKP⟩
        refine ⟨-K, P, hP, fun p hp ↦ ?_⟩
        have h1 : P * (p.1 + p.2 * (-K)) ^ 2 - P = P * (-p.1 + p.2 * K) ^ 2 - P := by ring
        rw [h1]; exact hKP _ (hmap p hp)
  · refine ⟨hdelta, fun k hk ↦ ?_, fun w hw ↦ ?_⟩
    · have h1 := hqb' k hk
      rw [abs_mul, hpow_abs, one_mul] at h1
      exact h1
    · let v : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (k + 1) * w k
      have hv : isAdmissibleDisturbance delta T v := by
        refine ⟨hdelta, ?_⟩
        rw [hw_norm]
        exact hw.2
      have hlvl := hsucc' v hv
      have hmap : ∀ p ∈ consistentModels T q (scalarTrajectory a 1 q w) delta,
          (-p.1, p.2) ∈ consistentModels T (fun n ↦ (-1 : ℝ) ^ (n + 1) * q n)
            (scalarTrajectory (-a) 1 (fun n ↦ (-1 : ℝ) ^ (n + 1) * q n) v) delta := by
        intro p hp
        rw [mem_consistentModels_iff, hres, neg_neg]
        exact hp
      cases lvl with
      | individual =>
        intro p hp
        rcases hlvl _ (hmap p hp) with ⟨K, hK⟩
        refine ⟨-K, ?_⟩
        have h1 : |p.1 + p.2 * (-K)| = |-p.1 + p.2 * K| := by
          rw [← abs_neg]
          congr 1; ring
        rw [h1]; exact hK
      | commonGain =>
        rcases hlvl with ⟨K, hK⟩
        refine ⟨-K, fun p hp ↦ ?_⟩
        have h1 : |p.1 + p.2 * (-K)| = |-p.1 + p.2 * K| := by
          rw [← abs_neg]
          congr 1; ring
        rw [h1]; exact hK _ (hmap p hp)
      | commonQuadratic =>
        rcases hlvl with ⟨K, P, hP, hKP⟩
        refine ⟨-K, P, hP, fun p hp ↦ ?_⟩
        have h1 : P * (p.1 + p.2 * (-K)) ^ 2 - P = P * (-p.1 + p.2 * K) ^ 2 - P := by ring
        rw [h1]; exact hKP _ (hmap p hp)

end Papers.arxiv_2609_39895
