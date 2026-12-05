module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishakh Bhattacharya, Arijit Chakrabarty,
   Rajat Subhra Hazra, "The Generalized Friendship Paradox for Eigenvectors", arXiv:2607.19549,
   https://arxiv.org/abs/2607.19549. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_19549/README.md.
-/

public import Papers.arxiv_2607_19549.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Spectral Approximation, Compactness, Davis–Kahan, and Lévy–Prokhorov Bridge

This module formalizes the functional-analytic and spectral approximation toolkit of *The
Generalized Friendship Paradox for Eigenvectors* (`arXiv:2607.19549v1`, Section 3):

1. **Grid partition and step-function operators (`S_n^1` and `S_n^2`)**:
   uniform partition `gridIdx` / `gridInterval` of `I = unitInterval`, isometric step-function
   embedding `stepEmbed : EuclideanSpace ℝ (Fin n) →L[ℝ] Lp ℝ 2 (volume : Measure I)`,
   adjoint projection `stepProj : Lp ℝ 2 (volume : Measure I) →L[ℝ] EuclideanSpace ℝ (Fin n)`,
   step-kernel representation `matrixKernel`, operator factorization
   `stepEmbed n ∘L (Matrix.toEuclideanLin M).toContinuousLinearMap ∘L stepProj n =
     (n : ℝ) • kernelOp (matrixKernel n M hM)` (Eq. (3.13)), and the nonzero spectrum bijection
   between `M` and `kernelOp (matrixKernel n M hM)`.
2. **Compactness of continuous symmetric kernel operators**:
   uniform approximation of continuous symmetric kernels `M : SymmKernel I (volume : Measure I)`
   by finite-rank step kernels `matrixKernel (m + 1) (gridMatrix M (m + 1)) _` yielding
   `IsCompactOperator (kernelOp M)`.
3. **Top-eigenvalue Rayleigh–Weyl perturbation and rank-1 Davis–Kahan bounds**:
   Rayleigh quotient supremum `topEigVal`, Weyl perturbation bound
   `|topEigVal T₁ - topEigVal T₂| ≤ ‖T₁ - T₂‖`, identification
   `topEigVal (kernelOp (matrixKernel n M hM)) = hM.maxEigenvalue / n`, and the
   infinite-dimensional rank-1 Davis–Kahan eigenvector perturbation inequality.
4. **Weak-convergence bridge from `L¹` distance**:
   Lévy–Prokhorov distance bound `levyProkhorovDist_map_le_sqrt_lintegral` via Markov's inequality
   and Lipschitz integral perturbation bound `abs_integral_sub_integral_le_lipschitz`.

## Source correspondence

- `EFP_Arxiv1.tex` (`arXiv:2607.19549v1`), Section 3:
  - Eq. (3.13) and lines 639–662: `gridIdx`, `gridInterval`,
    `stepEmbed`, `stepProj`, `matrixKernel`, `stepEmbed_comp_toEuclideanLin_comp_stepProj`,
    `kernelOp_matrixKernel_stepEmbed_of_mulVec_eq_smul`,
    `mulVec_stepProj_of_kernelOp_matrixKernel_eq_smul`.
  - Lemma 3.2: `isCompactOperator_kernelOp_of_continuous`,
    `topEigVal`, `abs_topEigVal_sub_le`, `topEigVal_kernelOp_matrixKernel`.
  - Lemma 3.4 and Avella-Medina et al. (2018), Lemma 7 / Eq. (3.15):
    `davis_kahan_rank_one`, `davis_kahan_rank_one_half_gap`.
  - Eq. (3.5)–(3.7):
    `levyProkhorovDist_map_le_sqrt_lintegral`, `abs_integral_sub_integral_le_lipschitz`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.DenseGraphLimits
open scoped BigOperators ENNReal Matrix NNReal Topology unitInterval

namespace Papers.arxiv_2607_19549

/-! ### 1. Grid Partition, Step Embedding `S_n^1`, and Projection `S_n^2` -/

section StepOperators

/-- Canonical bin index in `Fin n` assigned to `x ∈ I` under the uniform `n`-bin partition. -/
def gridIdx (n : ℕ) [NeZero n] (x : I) : Fin n :=
  ⟨min (n - 1) ⌊(x : ℝ) * n⌋₊,
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (NeZero.pos n) zero_lt_one)⟩

/-- Definitional unfolding of `gridIdx`. -/
theorem gridIdx_def (n : ℕ) [NeZero n] (x : I) :
    gridIdx n x =
      ⟨min (n - 1) ⌊(x : ℝ) * n⌋₊,
        Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (NeZero.pos n) zero_lt_one)⟩ :=
  rfl

/-- Interval characterization of `gridIdx n x = i`. -/
theorem gridIdx_eq_iff {n : ℕ} [NeZero n] {x : I} {i : Fin n} :
    gridIdx n x = i ↔
      (i : ℝ) / n ≤ (x : ℝ) ∧ (i.1 + 1 < n → (x : ℝ) < ((i : ℝ) + 1) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hxn_nn : 0 ≤ (x : ℝ) * n := mul_nonneg x.2.1 hn_pos.le
  simp only [gridIdx_def, Fin.ext_iff]
  by_cases hlt : i.1 + 1 < n
  · have hmin_iff : min (n - 1) ⌊(x : ℝ) * n⌋₊ = i.1 ↔ ⌊(x : ℝ) * n⌋₊ = i.1 := by
      omega
    rw [hmin_iff, Nat.floor_eq_iff hxn_nn]
    constructor
    · rintro ⟨hlo, hhi⟩
      refine ⟨(div_le_iff₀ hn_pos).mpr hlo, fun _ ↦ (lt_div_iff₀ hn_pos).mpr ?_⟩
      linarith
    · rintro ⟨hlo, hhi⟩
      refine ⟨(div_le_iff₀ hn_pos).mp hlo, ?_⟩
      have hhi' := (lt_div_iff₀ hn_pos).mp (hhi hlt)
      linarith
  · have hi_eq : i.1 = n - 1 := by omega
    have hmin_iff : min (n - 1) ⌊(x : ℝ) * n⌋₊ = i.1 ↔ n - 1 ≤ ⌊(x : ℝ) * n⌋₊ := by
      omega
    rw [hmin_iff, Nat.le_floor_iff hxn_nn, hi_eq]
    constructor
    · intro hlo
      exact ⟨(div_le_iff₀ hn_pos).mpr hlo, fun h ↦ by omega⟩
    · rintro ⟨hlo, _⟩
      exact (div_le_iff₀ hn_pos).mp hlo

/-- The `i`-th cell `{x : I | gridIdx n x = i}` of the uniform `n`-bin partition of `I`. -/
def gridInterval (n : ℕ) [NeZero n] (i : Fin n) : Set I :=
  {x : I | gridIdx n x = i}

/-- Definitional unfolding of `gridInterval`. -/
theorem gridInterval_def (n : ℕ) [NeZero n] (i : Fin n) :
    gridInterval n i = {x : I | gridIdx n x = i} :=
  rfl

@[simp]
theorem mem_gridInterval_iff {n : ℕ} [NeZero n] {i : Fin n} {x : I} :
    x ∈ gridInterval n i ↔ gridIdx n x = i :=
  Iff.rfl

@[fun_prop]
theorem measurable_gridIdx (n : ℕ) [NeZero n] : Measurable (gridIdx n) := by
  have hfl : Measurable (fun x : I ↦ ⌊(x : ℝ) * n⌋₊) :=
    Measurable.nat_floor (continuous_subtype_val.measurable.mul measurable_const)
  have hmin : Measurable (fun x : I ↦ min (n - 1) ⌊(x : ℝ) * n⌋₊) :=
    measurable_const.min hfl
  intro s _
  have hpre : gridIdx n ⁻¹' s = (fun x : I ↦ min (n - 1) ⌊(x : ℝ) * n⌋₊) ⁻¹' (Fin.val '' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun hx ↦ ⟨gridIdx n x, hx, rfl⟩, fun ⟨i, hi, hval⟩ ↦ by
      have : gridIdx n x = i := Fin.ext hval.symm
      rwa [this]⟩
  rw [hpre]
  exact hmin trivial

theorem measurableSet_gridInterval (n : ℕ) [NeZero n] (i : Fin n) :
    MeasurableSet (gridInterval n i) :=
  measurable_gridIdx n (measurableSet_singleton i)

theorem pairwise_disjoint_gridInterval (n : ℕ) [NeZero n] :
    Pairwise fun i j ↦ Disjoint (gridInterval n i) (gridInterval n j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  exact hij (hxi.symm.trans hxj)

theorem iUnion_gridInterval (n : ℕ) [NeZero n] :
    ⋃ i : Fin n, gridInterval n i = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, mem_gridInterval_iff, Set.mem_univ, iff_true]
  exact ⟨gridIdx n x, rfl⟩

/-- Distance bound `0 ≤ gridPoint n (gridIdx n x) - x ≤ n⁻¹` on `I`. -/
theorem sub_le_inv_of_gridIdx {n : ℕ} [NeZero n] (x : I) :
    0 ≤ (gridPoint n (gridIdx n x) : ℝ) - (x : ℝ) ∧
      (gridPoint n (gridIdx n x) : ℝ) - (x : ℝ) ≤ (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_one : 1 ≤ n := NeZero.one_le
  obtain ⟨hlo, hhi⟩ := gridIdx_eq_iff.mp (rfl : gridIdx n x = gridIdx n x)
  rw [coe_gridPoint]
  have hx_le : (x : ℝ) ≤ ((gridIdx n x : ℝ) + 1) / n := by
    by_cases hlt : (gridIdx n x).1 + 1 < n
    · exact (hhi hlt).le
    · have hi_eq : (gridIdx n x).1 = n - 1 := by omega
      have h1 : (((gridIdx n x : ℝ) + 1) / n) = 1 := by
        rw [hi_eq, Nat.cast_sub hn_one, Nat.cast_one]
        field_simp [hn_pos.ne']
        ring
      rw [h1]
      exact x.2.2
  refine ⟨sub_nonneg.mpr hx_le, ?_⟩
  have hdiff : ((gridIdx n x : ℝ) + 1) / n - (gridIdx n x : ℝ) / n = (n : ℝ)⁻¹ := by
    field_simp [hn_pos.ne']
    ring
  linarith

/-- Lebesgue measure of each cell `gridInterval n i` is `ENNReal.ofReal (n⁻¹)`. -/
@[simp]
theorem volume_gridInterval (n : ℕ) [NeZero n] (i : Fin n) :
    (volume : Measure I) (gridInterval n i) = ENNReal.ofReal ((n : ℝ)⁻¹) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_one : 1 ≤ n := NeZero.one_le
  have ha_mem : (i : ℝ) / n ∈ I := by
    refine ⟨by positivity, (div_le_one hn_pos).mpr ?_⟩
    exact_mod_cast i.isLt.le
  let a : I := ⟨(i : ℝ) / n, ha_mem⟩
  by_cases hlt : i.1 + 1 < n
  · have hb_mem : ((i : ℝ) + 1) / n ∈ I := by
      refine ⟨by positivity, (div_le_one hn_pos).mpr ?_⟩
      exact_mod_cast i.isLt
    let b : I := ⟨((i : ℝ) + 1) / n, hb_mem⟩
    have hset : gridInterval n i = Set.Ico a b := by
      ext x
      simp only [mem_gridInterval_iff, gridIdx_eq_iff, Set.mem_Ico, a, b]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 hlt⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩⟩
    rw [hset, unitInterval.volume_Ico]
    congr 1
    simp only [a, b]
    field_simp [hn_pos.ne']
    ring
  · have hi_eq : i.1 = n - 1 := by omega
    have hb1 : ((i : ℝ) + 1) / n = 1 := by
      rw [hi_eq, Nat.cast_sub hn_one, Nat.cast_one]
      field_simp [hn_pos.ne']
      ring
    have hset : gridInterval n i = Set.Icc a 1 := by
      ext x
      simp only [mem_gridInterval_iff, gridIdx_eq_iff, Set.mem_Icc, a]
      exact ⟨fun ⟨h1, _⟩ ↦ ⟨h1, x.2.2⟩, fun ⟨h1, _⟩ ↦ ⟨h1, fun h ↦ absurd h hlt⟩⟩
    rw [hset, unitInterval.volume_Icc]
    congr 1
    change (1 : ℝ) - (a : ℝ) = (n : ℝ)⁻¹
    rw [← hb1]
    simp only [a]
    field_simp [hn_pos.ne']
    ring

@[simp]
theorem volume_real_gridInterval (n : ℕ) [NeZero n] (i : Fin n) :
    (volume : Measure I).real (gridInterval n i) = (n : ℝ)⁻¹ := by
  simp only [Measure.real, volume_gridInterval]
  exact ENNReal.toReal_ofReal (by positivity)

/-- Pointwise piecewise-constant step function `x ↦ √n * v (gridIdx n x)` on `I`. -/
def stepRawFun (n : ℕ) [NeZero n] (v : EuclideanSpace ℝ (Fin n)) (x : I) : ℝ :=
  Real.sqrt n * v.ofLp (gridIdx n x)

lemma memLp_stepRawFun (n : ℕ) [NeZero n] (v : EuclideanSpace ℝ (Fin n)) :
    MemLp (stepRawFun n v) 2 (volume : Measure I) := by
  have hmeas : AEStronglyMeasurable (stepRawFun n v) volume :=
    (measurable_const.mul (measurable_from_top.comp (measurable_gridIdx n))).aestronglyMeasurable
  refine MemLp.of_bound hmeas (Real.sqrt n * ‖v‖) (ae_of_all _ fun x ↦ ?_)
  simp only [stepRawFun, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v (gridIdx n x)) (Real.sqrt_nonneg _)

/-- Underlying `Lp ℝ 2` element of `stepRawFun n v` before packaging as a bounded linear map. -/
def stepEmbedRaw (n : ℕ) [NeZero n] (v : EuclideanSpace ℝ (Fin n)) :
    Lp ℝ 2 (volume : Measure I) :=
  (memLp_stepRawFun n v).toLp (stepRawFun n v)

lemma coeFn_stepEmbedRaw (n : ℕ) [NeZero n] (v : EuclideanSpace ℝ (Fin n)) :
    stepEmbedRaw n v =ᵐ[volume] fun x : I ↦ Real.sqrt n * v.ofLp (gridIdx n x) :=
  (memLp_stepRawFun n v).coeFn_toLp

lemma inner_stepEmbedRaw (n : ℕ) [NeZero n] (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (stepEmbedRaw n u) (stepEmbedRaw n v) = inner ℝ u v := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [L2.inner_def]
  have hae : (fun x : I ↦ inner ℝ ((stepEmbedRaw n u) x) ((stepEmbedRaw n v) x)) =ᵐ[volume]
      fun x : I ↦ (n : ℝ) * (u.ofLp (gridIdx n x) * v.ofLp (gridIdx n x)) := by
    filter_upwards [coeFn_stepEmbedRaw n u, coeFn_stepEmbedRaw n v] with x hxu hxv
    rw [hxu, hxv, RCLike.inner_apply, conj_trivial]
    calc Real.sqrt n * v.ofLp (gridIdx n x) * (Real.sqrt n * u.ofLp (gridIdx n x))
        = (Real.sqrt n * Real.sqrt n) * (u.ofLp (gridIdx n x) * v.ofLp (gridIdx n x)) := by ring
      _ = (n : ℝ) * (u.ofLp (gridIdx n x) * v.ofLp (gridIdx n x)) := by
          rw [Real.mul_self_sqrt hn_pos.le]
  have hint_prod : Integrable
      (fun x : I ↦ (n : ℝ) * (u.ofLp (gridIdx n x) * v.ofLp (gridIdx n x))) volume := by
    refine Integrable.of_bound
      ((measurable_const.mul ((measurable_from_top.comp (measurable_gridIdx n)).mul
        (measurable_from_top.comp (measurable_gridIdx n)))).aestronglyMeasurable)
      ((n : ℝ) * (‖u‖ * ‖v‖)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn_pos.le, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (PiLp.norm_apply_le u _) (PiLp.norm_apply_le v _) (abs_nonneg _) (norm_nonneg _))
      hn_pos.le
  rw [integral_congr_ae hae, ← setIntegral_univ, ← iUnion_gridInterval n,
    integral_iUnion (fun i ↦ measurableSet_gridInterval n i) (pairwise_disjoint_gridInterval n)
      hint_prod.integrableOn, tsum_fintype]
  have hterm : ∀ i : Fin n,
      ∫ x in gridInterval n i, (n : ℝ) * (u.ofLp (gridIdx n x) * v.ofLp (gridIdx n x)) =
        v.ofLp i * u.ofLp i := by
    intro i
    have hcongr : Set.EqOn
        (fun x : I ↦ (n : ℝ) * (u.ofLp (gridIdx n x) * v.ofLp (gridIdx n x)))
        (fun _ : I ↦ (n : ℝ) * (u.ofLp i * v.ofLp i)) (gridInterval n i) := by
      intro x hx
      dsimp only
      rw [mem_gridInterval_iff.mp hx]
    rw [setIntegral_congr_fun (measurableSet_gridInterval n i) hcongr, setIntegral_const,
      smul_eq_mul, volume_real_gridInterval]
    calc (n : ℝ)⁻¹ * ((n : ℝ) * (u.ofLp i * v.ofLp i))
        = ((n : ℝ)⁻¹ * (n : ℝ)) * (u.ofLp i * v.ofLp i) := by ring
      _ = v.ofLp i * u.ofLp i := by rw [inv_mul_cancel₀ hn_pos.ne', one_mul, mul_comm]
  simp_rw [hterm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]

lemma norm_stepEmbedRaw (n : ℕ) [NeZero n] (v : EuclideanSpace ℝ (Fin n)) :
    ‖stepEmbedRaw n v‖ = ‖v‖ := by
  have hsq : ‖stepEmbedRaw n v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_stepEmbedRaw]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Isometric step-function embedding `S_n^1 : EuclideanSpace ℝ (Fin n) →L[ℝ] L²(I)` sending `v`
to the step function `x ↦ √n * v (gridIdx n x)`. -/
def stepEmbed (n : ℕ) [NeZero n] :
    EuclideanSpace ℝ (Fin n) →L[ℝ] Lp ℝ 2 (volume : Measure I) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := stepEmbedRaw n
      map_add' := fun u v ↦ Lp.ext (by
        filter_upwards [coeFn_stepEmbedRaw n (u + v),
          Lp.coeFn_add (stepEmbedRaw n u) (stepEmbedRaw n v),
          coeFn_stepEmbedRaw n u, coeFn_stepEmbedRaw n v] with x huv hadd hu hv
        rw [huv, hadd, Pi.add_apply, hu, hv, PiLp.add_apply, mul_add])
      map_smul' := fun c v ↦ Lp.ext (by
        simp only [RingHom.id_apply]
        filter_upwards [coeFn_stepEmbedRaw n (c • v),
          Lp.coeFn_smul c (stepEmbedRaw n v), coeFn_stepEmbedRaw n v] with x hcv hsmul hv
        rw [hcv, hsmul, Pi.smul_apply, smul_eq_mul, hv, PiLp.smul_apply, smul_eq_mul]
        ring) }
    ⟨1, fun v ↦ by rw [one_mul]; exact (norm_stepEmbedRaw n v).le⟩

/-- Pointwise a.e. representation of `stepEmbed n v`. -/
theorem coeFn_stepEmbed (n : ℕ) [NeZero n] (v : EuclideanSpace ℝ (Fin n)) :
    stepEmbed n v =ᵐ[volume] fun x : I ↦ Real.sqrt n * v.ofLp (gridIdx n x) :=
  coeFn_stepEmbedRaw n v

/-- `stepEmbed n` preserves inner products on `EuclideanSpace ℝ (Fin n)`. -/
@[simp]
theorem inner_stepEmbed (n : ℕ) [NeZero n] (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (stepEmbed n u) (stepEmbed n v) = inner ℝ u v :=
  inner_stepEmbedRaw n u v

/-- `stepEmbed n` is a linear isometry into `Lp ℝ 2 (volume : Measure I)`. -/
@[simp]
theorem norm_stepEmbed (n : ℕ) [NeZero n] (v : EuclideanSpace ℝ (Fin n)) :
    ‖stepEmbed n v‖ = ‖v‖ :=
  norm_stepEmbedRaw n v

theorem stepEmbed_injective (n : ℕ) [NeZero n] : Function.Injective (stepEmbed n) := by
  intro u v huv
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_stepEmbed n, map_sub, huv, sub_self, norm_zero]

/-- Scaled step embedding of `r : Fin n → ℝ` divided by `√n` agrees a.e. with `r ∘ gridIdx n`. -/
theorem coeFn_stepEmbed_inv_sqrt_smul (n : ℕ) [NeZero n] (r : Fin n → ℝ) :
    stepEmbed n (WithLp.toLp 2 ((Real.sqrt n)⁻¹ • r)) =ᵐ[volume] fun x : I ↦ r (gridIdx n x) := by
  have hsqrt_ne : Real.sqrt n ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  filter_upwards [coeFn_stepEmbed n (WithLp.toLp 2 ((Real.sqrt n)⁻¹ • r))] with x hx
  simp only [hx, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]

/-- A vector `r : Fin n → ℝ` with `n⁻¹ * ∑ i, (r i) ^ 2 = 1` maps under `stepEmbed n` (scaled by
`(√n)⁻¹`) to a unit element in `Lp ℝ 2 (volume : Measure I)`. -/
theorem stepEmbed_normalized_norm {n : ℕ} [NeZero n] {r : Fin n → ℝ}
    (hr : (n : ℝ)⁻¹ * ∑ i, (r i) ^ 2 = 1) :
    ‖stepEmbed n (WithLp.toLp 2 ((Real.sqrt n)⁻¹ • r))‖ = 1 := by
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [norm_stepEmbed]
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((Real.sqrt n)⁻¹ • r)
  have hsq : ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [u, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow,
      Real.sq_sqrt hn_nn, ← Finset.mul_sum]
    exact hr
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u])

/-- Underlying cell-average vector `i ↦ √n * ∫_{I_i} f(x) dx` before packaging as a bounded
linear map. -/
def stepProjRaw (n : ℕ) [NeZero n] (f : Lp ℝ 2 (volume : Measure I)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ Real.sqrt n * ∫ x in gridInterval n i, f x)

lemma stepProjRaw_stepEmbed (n : ℕ) [NeZero n] (v : EuclideanSpace ℝ (Fin n)) :
    stepProjRaw n (stepEmbed n v) = v := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  ext i
  simp only [stepProjRaw, WithLp.ofLp_toLp]
  have hcongr : (fun x : I ↦ (stepEmbed n v) x) =ᵐ[volume.restrict (gridInterval n i)]
      fun _ : I ↦ Real.sqrt n * v.ofLp i := by
    filter_upwards [ae_restrict_of_ae (coeFn_stepEmbed n v),
      ae_restrict_mem (measurableSet_gridInterval n i)] with x hx hxi
    rw [hx, mem_gridInterval_iff.mp hxi]
  rw [integral_congr_ae hcongr, setIntegral_const, smul_eq_mul, volume_real_gridInterval]
  calc Real.sqrt n * ((n : ℝ)⁻¹ * (Real.sqrt n * v.ofLp i))
      = (n : ℝ)⁻¹ * ((Real.sqrt n * Real.sqrt n) * v.ofLp i) := by ring
    _ = ((n : ℝ)⁻¹ * (n : ℝ)) * v.ofLp i := by rw [Real.mul_self_sqrt hn_pos.le]; ring
    _ = v.ofLp i := by rw [inv_mul_cancel₀ hn_pos.ne', one_mul]

lemma inner_stepEmbed_left_raw (n : ℕ) [NeZero n] (v : EuclideanSpace ℝ (Fin n))
    (f : Lp ℝ 2 (volume : Measure I)) :
    inner ℝ (stepEmbed n v) f = inner ℝ v (stepProjRaw n f) := by
  have hf_int : Integrable (fun x : I ↦ f x) volume := (Lp.memLp f).integrable one_le_two
  rw [L2.inner_def]
  have hae : (fun x : I ↦ inner ℝ ((stepEmbed n v) x) (f x)) =ᵐ[volume]
      fun x : I ↦ (Real.sqrt n * v.ofLp (gridIdx n x)) * f x := by
    filter_upwards [coeFn_stepEmbed n v] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have hint_prod : Integrable (fun x : I ↦ (Real.sqrt n * v.ofLp (gridIdx n x)) * f x) volume := by
    refine hf_int.bdd_mul
      ((measurable_const.mul
        (measurable_from_top.comp (measurable_gridIdx n))).aestronglyMeasurable)
      (c := Real.sqrt n * ‖v‖) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v _) (Real.sqrt_nonneg _)
  rw [integral_congr_ae hae, ← setIntegral_univ, ← iUnion_gridInterval n,
    integral_iUnion (fun i ↦ measurableSet_gridInterval n i) (pairwise_disjoint_gridInterval n)
      hint_prod.integrableOn, tsum_fintype]
  have hterm : ∀ i : Fin n,
      ∫ x in gridInterval n i, (Real.sqrt n * v.ofLp (gridIdx n x)) * f x =
        (stepProjRaw n f).ofLp i * v.ofLp i := by
    intro i
    have hcongr : Set.EqOn
        (fun x : I ↦ (Real.sqrt n * v.ofLp (gridIdx n x)) * f x)
        (fun x : I ↦ (Real.sqrt n * v.ofLp i) * f x) (gridInterval n i) := by
      intro x hx
      dsimp only
      rw [mem_gridInterval_iff.mp hx]
    rw [setIntegral_congr_fun (measurableSet_gridInterval n i) hcongr, integral_const_mul]
    simp only [stepProjRaw, WithLp.ofLp_toLp]
    ring
  simp_rw [hterm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]

/-- Orthogonal cell-average projection `S_n^2 : L²(I) →L[ℝ] EuclideanSpace ℝ (Fin n)` sending `f` to
`i ↦ √n * ∫_{I_i} f(x) dx`. -/
def stepProj (n : ℕ) [NeZero n] :
    Lp ℝ 2 (volume : Measure I) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := stepProjRaw n
      map_add' := fun f g ↦ by
        have hf : Integrable (fun x : I ↦ f x) volume := (Lp.memLp f).integrable one_le_two
        have hg : Integrable (fun x : I ↦ g x) volume := (Lp.memLp g).integrable one_le_two
        ext i
        simp only [stepProjRaw, WithLp.ofLp_toLp, PiLp.add_apply]
        have hcongr : (fun x : I ↦ (f + g) x) =ᵐ[volume.restrict (gridInterval n i)]
            fun x : I ↦ f x + g x :=
          ae_restrict_of_ae (Lp.coeFn_add f g)
        rw [integral_congr_ae hcongr, integral_add hf.integrableOn hg.integrableOn, mul_add]
      map_smul' := fun c f ↦ by
        ext i
        simp only [stepProjRaw, WithLp.ofLp_toLp, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
        have hcongr : (fun x : I ↦ (c • f) x) =ᵐ[volume.restrict (gridInterval n i)]
            fun x : I ↦ c * f x := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c f)] with x hx
          simpa only [Pi.smul_apply, smul_eq_mul] using hx
        rw [integral_congr_ae hcongr, integral_const_mul]
        ring }
    ⟨1, fun f ↦ by
      rw [one_mul]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hp : stepProjRaw n f = 0
      · simp [hp]
      · have hpos : 0 < ‖stepProjRaw n f‖ := norm_pos_iff.mpr hp
        have hsq : ‖stepProjRaw n f‖ ^ 2 ≤ ‖stepProjRaw n f‖ * ‖f‖ := by
          calc ‖stepProjRaw n f‖ ^ 2
              = inner ℝ (stepProjRaw n f) (stepProjRaw n f) :=
                (real_inner_self_eq_norm_sq _).symm
            _ = inner ℝ (stepEmbed n (stepProjRaw n f)) f :=
                (inner_stepEmbed_left_raw n (stepProjRaw n f) f).symm
            _ ≤ ‖stepEmbed n (stepProjRaw n f)‖ * ‖f‖ := real_inner_le_norm _ _
            _ = ‖stepProjRaw n f‖ * ‖f‖ := by rw [norm_stepEmbed]
        nlinarith⟩

/-- Coordinate evaluation of `stepProj n f`. -/
@[simp]
theorem stepProj_apply (n : ℕ) [NeZero n] (f : Lp ℝ 2 (volume : Measure I)) (i : Fin n) :
    (stepProj n f).ofLp i = Real.sqrt n * ∫ x in gridInterval n i, f x :=
  rfl

/-- `stepProj n` is a left inverse to `stepEmbed n`: `S_n^2 (S_n^1 v) = v`. -/
@[simp]
theorem stepProj_stepEmbed (n : ℕ) [NeZero n] (v : EuclideanSpace ℝ (Fin n)) :
    stepProj n (stepEmbed n v) = v :=
  stepProjRaw_stepEmbed n v

/-- Adjoint relation `⟪S_n^1 v, f⟫ = ⟪v, S_n^2 f⟫` between `stepEmbed n` and `stepProj n`. -/
theorem inner_stepEmbed_left (n : ℕ) [NeZero n] (v : EuclideanSpace ℝ (Fin n))
    (f : Lp ℝ 2 (volume : Measure I)) :
    inner ℝ (stepEmbed n v) f = inner ℝ v (stepProj n f) :=
  inner_stepEmbed_left_raw n v f

/-- Piecewise-constant symmetric kernel on `I × I` induced by a symmetric `n × n` matrix `M`. -/
def matrixKernel (n : ℕ) [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) :
    SymmKernel I (volume : Measure I) where
  toFun x y := M (gridIdx n x) (gridIdx n y)
  symm' x y := hM.apply (gridIdx n y) (gridIdx n x)
  meas' := by
    have hprod : Measurable (fun p : I × I ↦ (gridIdx n p.1, gridIdx n p.2)) :=
      ((measurable_gridIdx n).comp measurable_fst).prodMk
        ((measurable_gridIdx n).comp measurable_snd)
    have hmat : Measurable (fun p : Fin n × Fin n ↦ M p.1 p.2) :=
      measurable_of_finite (fun p : Fin n × Fin n ↦ M p.1 p.2)
    exact hmat.comp hprod
  bdd' :=
    ⟨Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n × Fin n ↦ |M p.1 p.2|), fun x y ↦
      Finset.le_sup' (fun p : Fin n × Fin n ↦ |M p.1 p.2|)
        (Finset.mem_univ (gridIdx n x, gridIdx n y))⟩

/-- Definitional unfolding of `matrixKernel`. -/
theorem matrixKernel_def (n : ℕ) [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) :
    (matrixKernel n M hM : I → I → ℝ) = fun x y ↦ M (gridIdx n x) (gridIdx n y) :=
  rfl

@[simp]
theorem matrixKernel_apply (n : ℕ) [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm)
    (x y : I) :
    matrixKernel n M hM x y = M (gridIdx n x) (gridIdx n y) :=
  rfl

/-- Operator factorization `S_n^1 ∘ M ∘ S_n^2 = n • T_{M_n}` on `L²(I)`. -/
theorem stepEmbed_comp_toEuclideanLin_comp_stepProj (n : ℕ) [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) :
    stepEmbed n ∘L (Matrix.toEuclideanLin M).toContinuousLinearMap ∘L stepProj n =
      (n : ℝ) • kernelOp (matrixKernel n M hM) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  have hf_int : Integrable (fun y : I ↦ f y) volume := (Lp.memLp f).integrable one_le_two
  let v := (Matrix.toEuclideanLin M).toContinuousLinearMap (stepProj n f)
  filter_upwards [coeFn_stepEmbed n v,
    Lp.coeFn_smul (n : ℝ) (kernelOp (matrixKernel n M hM) f),
    coeFn_kernelOp (matrixKernel n M hM) f] with x hxv hsmul hker
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hxv,
    smul_apply, hsmul, Pi.smul_apply, smul_eq_mul, hker]
  have hv_apply : v.ofLp (gridIdx n x) =
      ∑ j : Fin n, M (gridIdx n x) j * (Real.sqrt n * ∫ y in gridInterval n j, f y) := by
    simp only [v, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, stepProj_apply]
  rw [hv_apply, Finset.mul_sum]
  have hterm : ∀ j : Fin n,
      Real.sqrt n * (M (gridIdx n x) j * (Real.sqrt n * ∫ y in gridInterval n j, f y)) =
        (n : ℝ) * ∫ y in gridInterval n j, matrixKernel n M hM x y * f y := by
    intro j
    have hcongr : Set.EqOn (fun y : I ↦ matrixKernel n M hM x y * f y)
        (fun y : I ↦ M (gridIdx n x) j * f y) (gridInterval n j) := by
      intro y hy
      dsimp only
      rw [matrixKernel_apply, mem_gridInterval_iff.mp hy]
    rw [setIntegral_congr_fun (measurableSet_gridInterval n j) hcongr, integral_const_mul]
    calc Real.sqrt n * (M (gridIdx n x) j * (Real.sqrt n * ∫ y in gridInterval n j, f y))
        = (Real.sqrt n * Real.sqrt n) * (M (gridIdx n x) j * ∫ y in gridInterval n j, f y) := by
          ring
      _ = (n : ℝ) * (M (gridIdx n x) j * ∫ y in gridInterval n j, f y) := by
          rw [Real.mul_self_sqrt hn_pos.le]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hint_x : Integrable (fun y : I ↦ matrixKernel n M hM x y * f y) volume := by
    obtain ⟨B, hB⟩ := (matrixKernel n M hM).exists_bound
    refine hf_int.bdd_mul
      (((matrixKernel n M hM).measurable.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (c := B) (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hB x y)
  rw [← setIntegral_univ, ← iUnion_gridInterval n,
    integral_iUnion (fun j ↦ measurableSet_gridInterval n j) (pairwise_disjoint_gridInterval n)
      hint_x.integrableOn, tsum_fintype]

/-- Nonzero spectrum bijection (forward): any eigenvector `z ≠ 0` of `M` with eigenvalue `β` maps
via `stepEmbed n` to a nonzero eigenvector of `kernelOp (matrixKernel n M hM)` with eigenvalue
`β / n`. -/
theorem kernelOp_matrixKernel_stepEmbed_of_mulVec_eq_smul {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) {z : Fin n → ℝ} {β : ℝ}
    (hz : z ≠ 0) (heig : M *ᵥ z = β • z) :
    kernelOp (matrixKernel n M hM) (stepEmbed n (WithLp.toLp 2 z)) =
        (β / n) • stepEmbed n (WithLp.toLp 2 z) ∧
      stepEmbed n (WithLp.toLp 2 z) ≠ 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 z
  have hu_ne : u ≠ 0 := by
    intro h0
    apply hz
    exact congrArg WithLp.ofLp h0
  have hsu_ne : stepEmbed n u ≠ 0 := by
    intro h0
    apply hu_ne
    exact stepEmbed_injective n (h0.trans (map_zero _).symm)
  have hfact := congrArg (fun T ↦ T (stepEmbed n u))
    (stepEmbed_comp_toEuclideanLin_comp_stepProj n M hM)
  simp only [ContinuousLinearMap.comp_apply, smul_apply, stepProj_stepEmbed] at hfact
  have hlin : (Matrix.toEuclideanLin M).toContinuousLinearMap u = β • u := by
    ext i
    simp only [u, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, heig, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hlin, map_smul] at hfact
  refine ⟨?_, hsu_ne⟩
  calc kernelOp (matrixKernel n M hM) (stepEmbed n u)
      = (n : ℝ)⁻¹ • ((n : ℝ) • kernelOp (matrixKernel n M hM) (stepEmbed n u)) := by
        rw [smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
    _ = (n : ℝ)⁻¹ • (β • stepEmbed n u) := by rw [hfact]
    _ = (β / n) • stepEmbed n u := by rw [smul_smul, div_eq_inv_mul, mul_comm]

/-- Nonzero spectrum bijection (backward): any eigenvector `y ≠ 0` of
`kernelOp (matrixKernel n M hM)` with nonzero eigenvalue `α ≠ 0` projects via `stepProj n` to a
nonzero eigenvector of `M` with eigenvalue `n * α`. -/
theorem mulVec_stepProj_of_kernelOp_matrixKernel_eq_smul {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) {y : Lp ℝ 2 (volume : Measure I)} {α : ℝ}
    (hα : α ≠ 0) (hy : y ≠ 0) (heig : kernelOp (matrixKernel n M hM) y = α • y) :
    M *ᵥ (stepProj n y).ofLp = (n * α) • (stepProj n y).ofLp ∧ (stepProj n y).ofLp ≠ 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hfact := congrArg (fun T ↦ T y) (stepEmbed_comp_toEuclideanLin_comp_stepProj n M hM)
  simp only [ContinuousLinearMap.comp_apply, smul_apply, heig, smul_smul] at hfact
  have hproj := congrArg (stepProj n) hfact
  rw [stepProj_stepEmbed, map_smul] at hproj
  refine ⟨?_, ?_⟩
  · ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hproj
    simpa only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul] using hi
  · intro h0
    have hsp0 : stepProj n y = 0 := WithLp.ofLp_injective 2 h0
    rw [hsp0, map_zero, map_zero] at hfact
    have hna : (n : ℝ) * α ≠ 0 := mul_ne_zero hn_ne hα
    exact hy ((smul_eq_zero.mp hfact.symm).resolve_left hna)

end StepOperators

/-! ### 2. Compactness of `kernelOp M` for Continuous Symmetric Kernels -/

section KernelCompactness

/-- Grid sampling matrix `M (gridPoint n i) (gridPoint n j)` of a symmetric kernel `M`. -/
def gridMatrix (M : SymmKernel I (volume : Measure I)) (n : ℕ) [NeZero n] :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ M (gridPoint n i) (gridPoint n j)

/-- Definitional unfolding of `gridMatrix`. -/
theorem gridMatrix_def (M : SymmKernel I (volume : Measure I)) (n : ℕ) [NeZero n] (i j : Fin n) :
    gridMatrix M n i j = M (gridPoint n i) (gridPoint n j) :=
  rfl

theorem isSymm_gridMatrix (M : SymmKernel I (volume : Measure I)) (n : ℕ) [NeZero n] :
    (gridMatrix M n).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ M.symm (gridPoint n j) (gridPoint n i)

/-- Every finite-grid step kernel operator `kernelOp (matrixKernel n M hM)` is compact. -/
theorem isCompactOperator_kernelOp_matrixKernel (n : ℕ) [NeZero n]
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) :
    IsCompactOperator (kernelOp (matrixKernel n M hM)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let T : Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I) :=
    stepEmbed n ∘L (Matrix.toEuclideanLin M).toContinuousLinearMap ∘L stepProj n
  have hrange_le : LinearMap.range (T : Lp ℝ 2 (volume : Measure I) →ₗ[ℝ]
      Lp ℝ 2 (volume : Measure I)) ≤
      LinearMap.range (stepEmbed n : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        Lp ℝ 2 (volume : Measure I)) := by
    rintro _ ⟨f, rfl⟩
    exact ⟨(Matrix.toEuclideanLin M).toContinuousLinearMap (stepProj n f), rfl⟩
  have hfd_embed : FiniteDimensional ℝ (LinearMap.range
      (stepEmbed n : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Lp ℝ 2 (volume : Measure I))) :=
    LinearMap.finiteDimensional_range _
  have hfd_T : FiniteDimensional ℝ (LinearMap.range
      (T : Lp ℝ 2 (volume : Measure I) →ₗ[ℝ] Lp ℝ 2 (volume : Measure I))) :=
    Submodule.finiteDimensional_of_le hrange_le
  have hfin : (T : Lp ℝ 2 (volume : Measure I) →ₗ[ℝ]
      Lp ℝ 2 (volume : Measure I)).HasFiniteRange :=
    LinearMap.hasFiniteRange_iff_range.mpr (Module.Finite.iff_fg.mp inferInstance)
  have hT_comp : IsCompactOperator T := LinearMap.HasFiniteRange.isCompactOperator hfin
  have heq : kernelOp (matrixKernel n M hM) = (n : ℝ)⁻¹ • T := by
    rw [show T = (n : ℝ) • kernelOp (matrixKernel n M hM) from
      stepEmbed_comp_toEuclideanLin_comp_stepProj n M hM,
      smul_smul, inv_mul_cancel₀ hn_ne, one_smul]
  rw [heq]
  exact hT_comp.smul (n : ℝ)⁻¹

/-- The integral operator `kernelOp M` of any jointly continuous symmetric kernel `M` on `I × I`
is a compact operator on `Lp ℝ 2 (volume : Measure I)`. -/
theorem isCompactOperator_kernelOp_of_continuous {M : SymmKernel I (volume : Measure I)}
    (hM : Continuous (Function.uncurry (M : I → I → ℝ))) :
    IsCompactOperator (kernelOp M) := by
  let approx : ℕ → Lp ℝ 2 (volume : Measure I) →L[ℝ] Lp ℝ 2 (volume : Measure I) :=
    fun m ↦ kernelOp (matrixKernel (m + 1) (gridMatrix M (m + 1)) (isSymm_gridMatrix M (m + 1)))
  have hcomp_approx : ∀ m : ℕ, IsCompactOperator (approx m) := fun m ↦
    isCompactOperator_kernelOp_matrixKernel (m + 1) (gridMatrix M (m + 1))
      (isSymm_gridMatrix M (m + 1))
  have hunif : UniformContinuous (Function.uncurry (M : I → I → ℝ)) :=
    CompactSpace.uniformContinuous_of_continuous hM
  have htend : Tendsto approx atTop (𝓝 (kernelOp M)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hunif (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [dist_eq_norm]
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hinv_lt : (((m + 1 : ℕ) : ℝ))⁻¹ < δ := by
      have h1 : 1 / δ < ((m + 1 : ℕ) : ℝ) := by
        have hN_le : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
        push_cast
        linarith
      exact (inv_lt_comm₀ hm_pos hδ_pos).mpr (by simpa [one_div] using h1)
    refine lt_of_le_of_lt
      (norm_kernelOp_sub_le_of_abs_le (half_pos hε).le fun x y ↦ ?_) (half_lt_self hε)
    have hx_dist : dist (gridPoint (m + 1) (gridIdx (m + 1) x)) x < δ := by
      obtain ⟨h0, hle⟩ := sub_le_inv_of_gridIdx (n := m + 1) x
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg h0]
      exact lt_of_le_of_lt hle hinv_lt
    have hy_dist : dist (gridPoint (m + 1) (gridIdx (m + 1) y)) y < δ := by
      obtain ⟨h0, hle⟩ := sub_le_inv_of_gridIdx (n := m + 1) y
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg h0]
      exact lt_of_le_of_lt hle hinv_lt
    have hp_dist : dist
        (gridPoint (m + 1) (gridIdx (m + 1) x), gridPoint (m + 1) (gridIdx (m + 1) y))
        (x, y) < δ :=
      max_lt hx_dist hy_dist
    have hM_dist := hδ hp_dist
    simp only [matrixKernel_apply, gridMatrix_def, Function.uncurry_apply_pair,
      Real.dist_eq] at hM_dist ⊢
    exact hM_dist.le
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall hcomp_approx)

end KernelCompactness

/-! ### 3. Top-Eigenvalue Perturbation and Rank-1 Davis–Kahan Bound -/

section SpectralPerturbation

/-- Rayleigh-quotient supremum `sup_{‖x‖ = 1} ⟪T x, x⟫` of a bounded linear operator `T`. -/
def topEigVal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : H →L[ℝ] H) : ℝ :=
  sSup {inner ℝ (T x) x | (x : H) (_ : ‖x‖ = 1)}

/-- Definitional unfolding of `topEigVal`. -/
theorem topEigVal_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : H →L[ℝ] H) :
    topEigVal T = sSup {inner ℝ (T x) x | (x : H) (_ : ‖x‖ = 1)} :=
  rfl

private lemma bddAbove_rayleighSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) :
    BddAbove {inner ℝ (T x) x | (x : H) (_ : ‖x‖ = 1)} := by
  refine ⟨‖T‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  calc inner ℝ (T x) x ≤ ‖T x‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg x)
    _ = ‖T‖ := by rw [hx, mul_one, mul_one]

/-- Rayleigh upper bound `⟪T x, x⟫ ≤ topEigVal T * ‖x‖ ^ 2` for every vector `x`. -/
theorem inner_le_topEigVal_mul_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (x : H) :
    inner ℝ (T x) x ≤ topEigVal T * ‖x‖ ^ 2 := by
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    let u : H := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ hnx]
    have hle : inner ℝ (T u) u ≤ topEigVal T :=
      le_csSup (bddAbove_rayleighSet T) ⟨u, hu, rfl⟩
    have hid : inner ℝ (T x) x = ‖x‖ ^ 2 * inner ℝ (T u) u := by
      simp only [u, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      field_simp [hnx]
    rw [hid, mul_comm]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Every real eigenvalue of `T` is bounded above by `topEigVal T`. -/
theorem le_topEigVal_of_apply_eq_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {x : H} {μ : ℝ} (hx : x ≠ 0) (heig : T x = μ • x) :
    μ ≤ topEigVal T := by
  have hnx : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have h := inner_le_topEigVal_mul_norm_sq T x
  rw [heig, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at h
  exact le_of_mul_le_mul_right h hnx

/-- Weyl's perturbation bound `|topEigVal T₁ - topEigVal T₂| ≤ ‖T₁ - T₂‖` for symmetric operators.
-/
theorem abs_topEigVal_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T₁ T₂ : H →L[ℝ] H} (hT₁ : T₁.IsSymmetric) (hT₂ : T₂.IsSymmetric) :
    |topEigVal T₁ - topEigVal T₂| ≤ ‖T₁ - T₂‖ := by
  let _ := hT₁
  let _ := hT₂
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have hemp : ∀ T : H →L[ℝ] H,
        {inner ℝ (T x) x | (x : H) (_ : ‖x‖ = 1)} = ∅ := by
      intro T
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro x hx
      rw [Subsingleton.elim x 0, norm_zero] at hx
      norm_num at hx
    simp only [topEigVal_def, hemp, Real.sSup_empty, sub_self, abs_zero, norm_nonneg]
  · have hone_le : ∀ A B : H →L[ℝ] H, topEigVal A - topEigVal B ≤ ‖A - B‖ := by
      intro A B
      obtain ⟨v, hv_ne⟩ := exists_ne (0 : H)
      let u₀ : H := ‖v‖⁻¹ • v
      have hu₀ : ‖u₀‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
      have hne : {inner ℝ (A x) x | (x : H) (_ : ‖x‖ = 1)}.Nonempty :=
        ⟨inner ℝ (A u₀) u₀, u₀, hu₀, rfl⟩
      have hsup : topEigVal A ≤ topEigVal B + ‖A - B‖ := by
        refine csSup_le hne ?_
        rintro _ ⟨x, hx, rfl⟩
        have hB : inner ℝ (B x) x ≤ topEigVal B :=
          le_csSup (bddAbove_rayleighSet B) ⟨x, hx, rfl⟩
        have hdiff : inner ℝ ((A - B) x) x ≤ ‖A - B‖ := by
          calc inner ℝ ((A - B) x) x ≤ ‖(A - B) x‖ * ‖x‖ := real_inner_le_norm _ _
            _ ≤ (‖A - B‖ * ‖x‖) * ‖x‖ :=
              mul_le_mul_of_nonneg_right ((A - B).le_opNorm x) (norm_nonneg x)
            _ = ‖A - B‖ := by rw [hx, mul_one, mul_one]
        have hid : inner ℝ (A x) x = inner ℝ (B x) x + inner ℝ ((A - B) x) x := by
          rw [sub_apply, inner_sub_left]
          ring
        linarith
      linarith
    rw [abs_sub_le_iff]
    refine ⟨hone_le T₁ T₂, ?_⟩
    simpa only [norm_sub_rev] using hone_le T₂ T₁

private lemma exists_unit_stepProj_eq_zero (n : ℕ) [NeZero n] :
    ∃ g₀ : Lp ℝ 2 (volume : Measure I), ‖g₀‖ = 1 ∧ stepProj n g₀ = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr NeZero.one_le
  have ha0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have hb0 : (2 * (n : ℝ))⁻¹ ∈ I := ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  have hc0 : (n : ℝ)⁻¹ ∈ I := ⟨by positivity, inv_le_one_of_one_le₀ hn_ge_one⟩
  let a : I := ⟨0, ha0⟩
  let b : I := ⟨(2 * (n : ℝ))⁻¹, hb0⟩
  let c : I := ⟨(n : ℝ)⁻¹, hc0⟩
  let ψ : I → ℝ := fun x ↦
    if (x : ℝ) < (2 * (n : ℝ))⁻¹ then Real.sqrt n
    else if (x : ℝ) < (n : ℝ)⁻¹ then -Real.sqrt n
    else 0
  have hmeas_b : MeasurableSet {x : I | (x : ℝ) < (2 * (n : ℝ))⁻¹} :=
    measurableSet_lt continuous_subtype_val.measurable measurable_const
  have hmeas_c : MeasurableSet {x : I | (x : ℝ) < (n : ℝ)⁻¹} :=
    measurableSet_lt continuous_subtype_val.measurable measurable_const
  have hψ_meas : AEStronglyMeasurable ψ volume :=
    (measurable_const.ite hmeas_b
      (measurable_const.ite hmeas_c measurable_const)).aestronglyMeasurable
  have hψ_mem : MemLp ψ 2 (volume : Measure I) :=
    MemLp.of_bound hψ_meas (Real.sqrt n) (ae_of_all _ fun x ↦ by
      dsimp only [ψ]
      split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_nonneg])
  let g₀ : Lp ℝ 2 (volume : Measure I) := hψ_mem.toLp ψ
  have hset_ab : {x : I | (x : ℝ) < (2 * (n : ℝ))⁻¹} = Set.Ico a b := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, a, b]
    exact ⟨fun h ↦ ⟨x.2.1, h⟩, fun h ↦ h.2⟩
  have hset_bc : {x : I | (x : ℝ) < (n : ℝ)⁻¹} \ {x : I | (x : ℝ) < (2 * (n : ℝ))⁻¹} =
      Set.Ico b c := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt, Set.mem_Ico, b, c]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  have hset_ac : {x : I | (x : ℝ) < (n : ℝ)⁻¹} = Set.Ico a c := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, a, c]
    exact ⟨fun h ↦ ⟨x.2.1, h⟩, fun h ↦ h.2⟩
  refine ⟨g₀, ?_, ?_⟩
  · have hsq : ‖g₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun x : I ↦ inner ℝ (g₀ x) (g₀ x)) =ᵐ[volume]
          Set.indicator (Set.Ico a c) (fun _ : I ↦ (n : ℝ)) := by
        filter_upwards [hψ_mem.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial]
        dsimp only [ψ]
        split_ifs with h1 h2
        · have hx_ac : x ∈ Set.Ico a c := by
            rw [← hset_ac]
            exact lt_trans h1 (inv_strictAnti₀ hn_pos (by linarith))
          rw [Set.indicator_of_mem hx_ac, Real.mul_self_sqrt hn_pos.le]
        · have hx_ac : x ∈ Set.Ico a c := by
            rw [← hset_ac]
            exact h2
          rw [Set.indicator_of_mem hx_ac, neg_mul_neg, Real.mul_self_sqrt hn_pos.le]
        · have hx_nac : x ∉ Set.Ico a c := by
            rw [← hset_ac]
            exact h2
          rw [Set.indicator_of_notMem hx_nac, mul_zero]
      have hac_nn : (0 : ℝ) ≤ (c : ℝ) - (a : ℝ) := sub_nonneg.mpr c.2.1
      rw [integral_congr_ae hae, integral_indicator measurableSet_Ico, setIntegral_const,
        smul_eq_mul, Measure.real, unitInterval.volume_Ico,
        ENNReal.toReal_ofReal hac_nn]
      simp only [a, c, sub_zero]
      exact inv_mul_cancel₀ hn_pos.ne'
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg g₀])
  · ext i
    simp only [stepProj_apply, PiLp.zero_apply, mul_eq_zero]
    right
    have hcongr : (fun x : I ↦ g₀ x) =ᵐ[volume.restrict (gridInterval n i)] ψ :=
      ae_restrict_of_ae hψ_mem.coeFn_toLp
    rw [integral_congr_ae hcongr]
    by_cases hi0 : i.1 = 0
    · have hgrid0 : gridInterval n i =ᵐ[volume] Set.Ico a c := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun x hx ↦ ?_) (measure_singleton c),
          measure_mono_null (fun x hx ↦ ?_) measure_empty⟩
        · simp only [Set.mem_sdiff, mem_gridInterval_iff, gridIdx_eq_iff, hi0, Nat.cast_zero,
            zero_div, zero_add, Set.mem_Ico, not_and, not_lt] at hx
          obtain ⟨⟨_, h2⟩, hge⟩ := hx
          have hge' : (c : ℝ) ≤ (x : ℝ) := Subtype.coe_le_coe.mpr (hge x.2.1)
          have hn1 : ¬(1 < n) := fun hlt ↦ by
            have h2_lt : (x : ℝ) < (c : ℝ) := by
              dsimp only [c]
              simpa [one_div] using h2 hlt
            exact not_lt_of_ge hge' h2_lt
          have hn_eq : n = 1 := by have := NeZero.one_le (n := n); omega
          have hc1 : (c : ℝ) = 1 := by simp [c, hn_eq]
          rw [Set.mem_singleton_iff]
          ext
          exact le_antisymm (hc1 ▸ x.2.2) hge'
        · simp only [Set.mem_sdiff, mem_gridInterval_iff, gridIdx_eq_iff, hi0, Nat.cast_zero,
            zero_div, zero_add, Set.mem_Ico, not_and] at hx
          obtain ⟨⟨_, hx_lt⟩, hnot⟩ := hx
          have hx_lt' : (x : ℝ) < (n : ℝ)⁻¹ := Subtype.coe_lt_coe.mp hx_lt
          exact False.elim (hnot x.2.1 (fun _ ↦ by simpa [one_div] using hx_lt'))
      rw [setIntegral_congr_set hgrid0]
      have hsub_ab : Set.Ico a b ⊆ Set.Ico a c := by
        intro x hx
        simp only [Set.mem_Ico] at hx ⊢
        exact ⟨hx.1, lt_trans hx.2 (inv_strictAnti₀ hn_pos (by linarith))⟩
      have hdiff_ac : Set.Ico a c \ Set.Ico a b = Set.Ico b c := by
        rw [← hset_ac, ← hset_ab, hset_bc]
      rw [← integral_add_compl (measurableSet_Ico (a := a) (b := b))
        (μ := volume.restrict (Set.Ico a c)) (hψ_mem.integrable one_le_two).integrableOn]
      rw [Measure.restrict_restrict measurableSet_Ico,
        Measure.restrict_restrict measurableSet_Ico.compl,
        Set.inter_eq_left.mpr hsub_ab, ← Set.sdiff_eq_compl_inter, hdiff_ac]
      have h1 : ∫ x in Set.Ico a b, ψ x = ∫ _x in Set.Ico a b, Real.sqrt n := by
        refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
        have hx' : (x : ℝ) < (2 * (n : ℝ))⁻¹ := Subtype.coe_lt_coe.mp (Set.mem_Ico.mp hx).2
        dsimp only [ψ]
        split_ifs
        rfl
      have h2 : ∫ x in Set.Ico b c, ψ x = ∫ _x in Set.Ico b c, (-Real.sqrt n) := by
        refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
        obtain ⟨hx1, hx2⟩ := Set.mem_Ico.mp hx
        have hx1' : ¬(x : ℝ) < (2 * (n : ℝ))⁻¹ := not_lt.mpr (Subtype.coe_le_coe.mp hx1)
        have hx2' : (x : ℝ) < (n : ℝ)⁻¹ := Subtype.coe_lt_coe.mp hx2
        dsimp only [ψ]
        split_ifs
        rfl
      have hab_nn : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr b.2.1
      have hbc_nn : (0 : ℝ) ≤ (c : ℝ) - (b : ℝ) := by
        simp only [b, c, sub_nonneg]
        exact inv_anti₀ (by positivity) (by linarith)
      rw [h1, h2, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real,
        Measure.real, unitInterval.volume_Ico, unitInterval.volume_Ico,
        ENNReal.toReal_ofReal hab_nn, ENNReal.toReal_ofReal hbc_nn]
      simp only [a, b, c, sub_zero]
      ring
    · have hcongr0 : Set.EqOn ψ (fun _ : I ↦ (0 : ℝ)) (gridInterval n i) := by
        intro x hx
        have hlo := (gridIdx_eq_iff.mp (mem_gridInterval_iff.mp hx)).1
        have hi_ge : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hi0)
        have hge_c : (n : ℝ)⁻¹ ≤ (x : ℝ) := by
          calc (n : ℝ)⁻¹ = 1 / (n : ℝ) := (one_div _).symm
            _ ≤ (i : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hi_ge hn_pos.le
            _ ≤ (x : ℝ) := hlo
        have hge_b : (2 * (n : ℝ))⁻¹ ≤ (x : ℝ) :=
          le_trans (inv_anti₀ hn_pos (by linarith)) hge_c
        simp only [ψ, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hge_b)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hge_c))]
      rw [setIntegral_congr_fun (measurableSet_gridInterval n i) hcongr0, setIntegral_const,
        smul_eq_mul, mul_zero]

/-- Unconditional identification `topEigVal (kernelOp (matrixKernel n M hM)) =
max (hM.maxEigenvalue / n) 0`. -/
theorem topEigVal_kernelOp_matrixKernel_eq_max {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    topEigVal (kernelOp (matrixKernel n M hM)) = max (hM.maxEigenvalue / n) 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let T := kernelOp (matrixKernel n M hM)
  obtain ⟨v₀, hv₀_dot, hv₀_eig⟩ := hM.exists_unit_eigenvector_maxEigenvalue
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    simp [h0] at hv₀_dot
  obtain ⟨heig_T, _⟩ := kernelOp_matrixKernel_stepEmbed_of_mulVec_eq_smul hM hv₀_ne hv₀_eig
  let f₀ := stepEmbed n (WithLp.toLp 2 v₀)
  have hf₀_norm : ‖f₀‖ = 1 := by
    rw [norm_stepEmbed]
    have hsq : ‖WithLp.toLp 2 v₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa only [WithLp.ofLp_toLp, dotProduct, sq] using hv₀_dot
    exact (sq_eq_one_iff.mp hsq).resolve_right
      (by linarith [norm_nonneg (WithLp.toLp 2 v₀)])
  have hf₀_ne : f₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hf₀_norm]; exact one_ne_zero)
  have hle_left : hM.maxEigenvalue / n ≤ topEigVal T :=
    le_topEigVal_of_apply_eq_smul hf₀_ne heig_T
  refine le_antisymm ?_ (max_le hle_left ?_)
  · refine csSup_le ⟨inner ℝ (T f₀) f₀, f₀, hf₀_norm, rfl⟩ ?_
    rintro _ ⟨f, hf1, rfl⟩
    have hfact := congrArg (fun S ↦ inner ℝ (S f) f)
      (stepEmbed_comp_toEuclideanLin_comp_stepProj n M hM)
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      inner_smul_left, RCLike.conj_to_real] at hfact
    rw [inner_stepEmbed_left] at hfact
    have hquad : inner ℝ ((Matrix.toEuclideanLin M).toContinuousLinearMap (stepProj n f))
        (stepProj n f) =
        dotProduct (stepProj n f).ofLp (M *ᵥ (stepProj n f).ofLp) := by
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hquad] at hfact
    have hray := hM.dotProduct_mulVec_le_maxEigenvalue_mul (stepProj n f).ofLp
    have hproj_norm : ‖stepProj n f‖ ≤ 1 := by
      have hle_op : ‖stepProj n‖ ≤ 1 := by
        refine (stepProj n).opNorm_le_bound zero_le_one fun g ↦ ?_
        rw [one_mul]
        change ‖stepProjRaw n g‖ ≤ ‖g‖
        by_cases hp : stepProjRaw n g = 0
        · simp [hp]
        · have hpos : 0 < ‖stepProjRaw n g‖ := norm_pos_iff.mpr hp
          have hsq : ‖stepProjRaw n g‖ ^ 2 ≤ ‖stepProjRaw n g‖ * ‖g‖ := by
            calc ‖stepProjRaw n g‖ ^ 2
                = inner ℝ (stepProjRaw n g) (stepProjRaw n g) :=
                  (real_inner_self_eq_norm_sq _).symm
              _ = inner ℝ (stepEmbed n (stepProjRaw n g)) g :=
                  (inner_stepEmbed_left_raw n (stepProjRaw n g) g).symm
              _ ≤ ‖stepEmbed n (stepProjRaw n g)‖ * ‖g‖ := real_inner_le_norm _ _
              _ = ‖stepProjRaw n g‖ * ‖g‖ := by rw [norm_stepEmbed]
          nlinarith
      calc ‖stepProj n f‖ ≤ ‖stepProj n‖ * ‖f‖ := (stepProj n).le_opNorm f
        _ ≤ 1 * 1 := mul_le_mul hle_op (by rw [hf1]) (norm_nonneg f) zero_le_one
        _ = 1 := mul_one 1
    have hproj_sq : dotProduct (stepProj n f).ofLp (stepProj n f).ofLp ≤ 1 := by
      have h1 : dotProduct (stepProj n f).ofLp (stepProj n f).ofLp = ‖stepProj n f‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp only [dotProduct, sq]
      rw [h1]
      nlinarith [norm_nonneg (stepProj n f)]
    have hbound : (n : ℝ) * inner ℝ (T f) f ≤ max hM.maxEigenvalue 0 := by
      calc (n : ℝ) * inner ℝ (T f) f
          = dotProduct (stepProj n f).ofLp (M *ᵥ (stepProj n f).ofLp) := hfact.symm
        _ ≤ hM.maxEigenvalue * dotProduct (stepProj n f).ofLp (stepProj n f).ofLp := hray
        _ ≤ max hM.maxEigenvalue 0 * dotProduct (stepProj n f).ofLp (stepProj n f).ofLp :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by
            simp only [dotProduct]
            exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
        _ ≤ max hM.maxEigenvalue 0 * 1 :=
          mul_le_mul_of_nonneg_left hproj_sq (le_max_right _ _)
        _ = max hM.maxEigenvalue 0 := mul_one _
    have hmax_div : max hM.maxEigenvalue 0 / n = max (hM.maxEigenvalue / n) 0 := by
      rcases le_total hM.maxEigenvalue 0 with hle | hge
      · rw [max_eq_right hle, zero_div, max_eq_right (div_nonpos_of_nonpos_of_nonneg hle hn_pos.le)]
      · rw [max_eq_left hge, max_eq_left (div_nonneg hge hn_pos.le)]
    calc inner ℝ (T f) f ≤ max hM.maxEigenvalue 0 / n := (le_div_iff₀' hn_pos).mpr hbound
      _ = max (hM.maxEigenvalue / n) 0 := hmax_div
  · obtain ⟨g₀, hg₀_norm, hproj0⟩ := exists_unit_stepProj_eq_zero n
    have hTg₀ : T g₀ = 0 := by
      have hfact := congrArg (fun S ↦ S g₀) (stepEmbed_comp_toEuclideanLin_comp_stepProj n M hM)
      simp only [ContinuousLinearMap.comp_apply, smul_apply, hproj0, map_zero] at hfact
      exact (smul_eq_zero.mp hfact.symm).resolve_left hn_pos.ne'
    have h0_mem : (0 : ℝ) ∈ {inner ℝ (T x) x | (x : Lp ℝ 2 (volume : Measure I)) (_ : ‖x‖ = 1)} :=
      ⟨g₀, hg₀_norm, by rw [hTg₀, inner_zero_left]⟩
    exact le_csSup (bddAbove_rayleighSet T) h0_mem

/-- Identification `topEigVal (kernelOp (matrixKernel n M hM)) = hM.maxEigenvalue / n` whenever
`0 ≤ hM.maxEigenvalue`. -/
theorem topEigVal_kernelOp_matrixKernel {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (hmax : 0 ≤ hM.maxEigenvalue) :
    topEigVal (kernelOp (matrixKernel n M hM)) = hM.maxEigenvalue / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [topEigVal_kernelOp_matrixKernel_eq_max hM, max_eq_left (div_nonneg hmax hn_pos.le)]

/-- For any entrywise nonnegative symmetric matrix `M`,
`topEigVal (kernelOp (matrixKernel n M hM)) = hM.maxEigenvalue / n`. -/
theorem topEigVal_kernelOp_matrixKernel_of_nonneg {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (hnn : ∀ i j, 0 ≤ M i j) :
    topEigVal (kernelOp (matrixKernel n M hM)) = hM.maxEigenvalue / n := by
  refine topEigVal_kernelOp_matrixKernel hM ?_
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let c : Fin n → ℝ := fun _ ↦ 1
  have hcc : dotProduct c c = (n : ℝ) := by
    simp [c, dotProduct]
  have hnonneg : 0 ≤ dotProduct c (M *ᵥ c) := by
    simp only [c, dotProduct, Matrix.mulVec, one_mul, mul_one]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j
  have hray := hM.dotProduct_mulVec_le_maxEigenvalue_mul c
  rw [hcc] at hray
  exact nonneg_of_mul_nonneg_left (hnonneg.trans hray) hn_pos

/-- **Infinite-dimensional rank-1 Davis–Kahan inequality**: if `T` is a compact self-adjoint
operator on a real Hilbert space `H` with simple isolated eigenvalue `ρ` (unit eigenvector `φ` and
one-sided spectral gap `μ ≤ ρ - γ` for all eigenvalues `μ ≠ ρ` of `T`), and `T_hat` is self-adjoint
with unit eigenvector `u` (`0 ≤ ⟪u, φ⟫`) and eigenvalue `lamHat` satisfying `|lamHat - ρ| < γ`, then
`‖u - φ‖ ≤ √2 * ‖T_hat - T‖ / (γ - |lamHat - ρ|)`. -/
theorem davis_kahan_rank_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T T_hat : H →L[ℝ] H} (hT : IsCompactOperator T)
    (hT_symm : T.IsSymmetric) (hT_hat_symm : T_hat.IsSymmetric)
    {φ u : H} {ρ lamHat γ : ℝ} (hγ : 0 < γ)
    (hφ_norm : ‖φ‖ = 1) (hφ_eig : T φ = ρ • φ)
    (hsimple : ∀ ψ : H, T ψ = ρ • ψ → ψ ∈ Submodule.span ℝ {φ})
    (hgap : ∀ μ : ℝ, Module.End.HasEigenvalue (T : Module.End ℝ H) μ → μ ≠ ρ → μ ≤ ρ - γ)
    (hu_norm : ‖u‖ = 1) (hu_eig : T_hat u = lamHat • u)
    (huφ_nn : 0 ≤ inner ℝ u φ) (hclose : |lamHat - ρ| < γ) :
    ‖u - φ‖ ≤ Real.sqrt 2 * ‖T_hat - T‖ / (γ - |lamHat - ρ|) := by
  classical
  let _ := hγ
  let _ := hT_hat_symm
  let L : Submodule ℝ H := Submodule.span ℝ {φ}
  have hL_inv : ∀ x ∈ L, T x ∈ L := by
    intro x hx
    rw [Submodule.mem_span_singleton] at hx ⊢
    obtain ⟨a, rfl⟩ := hx
    exact ⟨a * ρ, by rw [map_smul, hφ_eig, smul_smul]⟩
  have hW_inv : ∀ w ∈ Lᗮ, T w ∈ Lᗮ := by
    intro w hw
    rw [Submodule.mem_orthogonal] at hw ⊢
    intro x hx
    have hsym := hT_symm x w
    dsimp only [ContinuousLinearMap.coe_coe] at hsym
    rw [← hsym]
    exact hw (T x) (hL_inv x hx)
  let S : Lᗮ →L[ℝ] Lᗮ := T.restrict hW_inv
  have hS_compact : IsCompactOperator S := hT.restrict' hW_inv
  have hS_symm : S.IsSymmetric := hT_symm.restrict_invariant hW_inv
  have hS_eig_le : ∀ μ : ℝ, Module.End.HasEigenvalue (S : Module.End ℝ Lᗮ) μ → μ ≤ ρ - γ := by
    intro μ hμ
    rw [Module.End.hasEigenvalue_iff] at hμ
    obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hμ
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have hv_coe_ne : (v : H) ≠ 0 := Subtype.coe_ne_coe.mpr hv_ne
    have hv_Teig : T (v : H) = μ • (v : H) := congrArg Subtype.val hv_mem
    have hμ_ne : μ ≠ ρ := by
      intro hEq
      rw [hEq] at hv_Teig
      have hv_L : (v : H) ∈ L := hsimple (v : H) hv_Teig
      have hv_zero : (v : H) = 0 := Submodule.disjoint_def.mp L.orthogonal_disjoint _ hv_L v.2
      exact hv_coe_ne hv_zero
    exact hgap μ (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hv_Teig, hv_coe_ne⟩) hμ_ne
  let E_eig : Submodule ℝ Lᗮ := ⨆ μ : ℝ, Module.End.eigenspace (S : Module.End ℝ Lᗮ) μ
  have hE_quad : ∀ z ∈ E_eig, inner ℝ (S z) z ≤ (ρ - γ) * ‖z‖ ^ 2 := by
    intro z hz
    obtain ⟨f, hf⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' _ z).mp hz
    rw [← hf]
    have hortho : Pairwise (fun μ ν ↦ inner ℝ (f μ : Lᗮ) (f ν : Lᗮ) = 0) := by
      intro μ ν hμν
      exact (hS_symm.orthogonalFamily_eigenspaces hμν) (f μ) (f ν)
    have hnorm_sum : ‖f.sum fun _ v ↦ (v : Lᗮ)‖ ^ 2 = ∑ μ ∈ f.support, ‖(f μ : Lᗮ)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, DFinsupp.sum]
      simp_rw [inner_sum, sum_inner]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.sum_eq_single μ]
      · exact real_inner_self_eq_norm_sq _
      · intro ν _ hνμ
        exact hortho hνμ
      · intro hnot
        simp [DFinsupp.notMem_support_iff.mp hnot]
    have hS_sum : inner ℝ (S (f.sum fun _ v ↦ (v : Lᗮ))) (f.sum fun _ v ↦ (v : Lᗮ)) =
        ∑ μ ∈ f.support, μ * ‖(f μ : Lᗮ)‖ ^ 2 := by
      rw [DFinsupp.sum, map_sum]
      simp_rw [sum_inner, inner_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have hSμ : S (f μ : Lᗮ) = μ • (f μ : Lᗮ) :=
        Module.End.mem_eigenspace_iff.mp (f μ).2
      rw [Finset.sum_eq_single μ]
      · rw [hSμ, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      · intro ν _ hνμ
        rw [hSμ, inner_smul_left, RCLike.conj_to_real, hortho hνμ.symm, mul_zero]
      · intro hnot
        simp [DFinsupp.notMem_support_iff.mp hnot]
    rw [hS_sum, hnorm_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    by_cases h0 : (f μ : Lᗮ) = 0
    · simp [h0]
    · refine mul_le_mul_of_nonneg_right (hS_eig_le μ ?_) (sq_nonneg _)
      exact Module.End.hasEigenvalue_of_hasEigenvector ⟨(f μ).2, h0⟩
  have hW_quad : ∀ w : Lᗮ, inner ℝ (S w) w ≤ (ρ - γ) * ‖w‖ ^ 2 := by
    have hclos_orth : E_eig.topologicalClosureᗮ = ⊥ :=
      le_bot_iff.mp ((Submodule.orthogonal_le E_eig.le_topologicalClosure).trans_eq
        (S.orthogonalComplement_iSup_eigenspaces_eq_bot hS_compact hS_symm))
    have hclos : E_eig.topologicalClosure = ⊤ :=
      Submodule.orthogonal_eq_bot_iff.mp hclos_orth
    have hclosed : IsClosed {w : Lᗮ | inner ℝ (S w) w ≤ (ρ - γ) * ‖w‖ ^ 2} :=
      isClosed_le ((continuous_inner.comp ((S.continuous).prodMk continuous_id)))
        (continuous_const.mul (continuous_norm.pow 2))
    have hsub : (E_eig : Set Lᗮ) ⊆ {w : Lᗮ | inner ℝ (S w) w ≤ (ρ - γ) * ‖w‖ ^ 2} :=
      fun z hz ↦ hE_quad z hz
    have hclosure_sub := hclosed.closure_subset_iff.mpr hsub
    intro w
    have hw_mem : w ∈ (E_eig.topologicalClosure : Set Lᗮ) := by
      rw [hclos]
      trivial
    exact hclosure_sub hw_mem
  let c : ℝ := inner ℝ u φ
  let w : H := u - c • φ
  have hw_orth_φ : inner ℝ w φ = 0 := by
    simp only [w, c, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hφ_norm, one_pow, mul_one, sub_self]
  have hw_mem : w ∈ Lᗮ := by
    rw [Submodule.mem_orthogonal]
    intro x hx
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨a, rfl⟩ := hx
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, hw_orth_φ, mul_zero]
  have hTw_bound : inner ℝ (T w) w ≤ (ρ - γ) * ‖w‖ ^ 2 :=
    hW_quad ⟨w, hw_mem⟩
  have hu_decomp : u = c • φ + w := by
    simp [w]
  have hpyth : 1 = c ^ 2 + ‖w‖ ^ 2 := by
    calc (1 : ℝ) = ‖u‖ ^ 2 := by rw [hu_norm, one_pow]
      _ = inner ℝ u u := (real_inner_self_eq_norm_sq u).symm
      _ = inner ℝ (c • φ + w) (c • φ + w) := by rw [← hu_decomp]
      _ = c ^ 2 + ‖w‖ ^ 2 := by
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, hφ_norm, one_pow, mul_one,
          hw_orth_φ, add_zero]
        rw [real_inner_comm w φ, hw_orth_φ]
        ring
  have hc_le_one : c ≤ 1 := by
    nlinarith [sq_nonneg ‖w‖, sq_nonneg (c - 1)]
  have hdiff_sq : ‖u - φ‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 := by
    have h1 : ‖u - φ‖ ^ 2 = 2 * (1 - c) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu_norm, hφ_norm,
        real_inner_comm u φ]
      simp only [one_pow]
      change 1 - c - (c - 1) = 2 * (1 - c)
      ring
    have h2 : 1 - c ≤ ‖w‖ ^ 2 := by
      have : ‖w‖ ^ 2 = (1 - c) * (1 + c) := by linarith
      nlinarith [show (0 : ℝ) ≤ c from huφ_nn]
    linarith
  have hinner_diff : inner ℝ ((T_hat - T) u) w = lamHat * ‖w‖ ^ 2 - inner ℝ (T w) w := by
    rw [sub_apply, inner_sub_left, hu_eig, inner_smul_left, RCLike.conj_to_real]
    have huw : inner ℝ u w = ‖w‖ ^ 2 := by
      calc inner ℝ u w = inner ℝ (c • φ + w) w := by rw [← hu_decomp]
        _ = c * inner ℝ φ w + inner ℝ w w := by
          rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
        _ = ‖w‖ ^ 2 := by
          rw [real_inner_comm w φ, hw_orth_φ, mul_zero, zero_add, real_inner_self_eq_norm_sq]
    have hTuw : inner ℝ (T u) w = inner ℝ (T w) w := by
      calc inner ℝ (T u) w = inner ℝ (T (c • φ + w)) w := by rw [← hu_decomp]
        _ = c * inner ℝ (T φ) w + inner ℝ (T w) w := by
          rw [map_add, map_smul, inner_add_left, inner_smul_left, RCLike.conj_to_real]
        _ = inner ℝ (T w) w := by
          rw [hφ_eig, inner_smul_left, RCLike.conj_to_real, real_inner_comm w φ, hw_orth_φ]
          ring
    rw [huw, hTuw]
  have hgap_pos : 0 < γ - |lamHat - ρ| := sub_pos.mpr hclose
  have hlow_bound : (γ - |lamHat - ρ|) * ‖w‖ ^ 2 ≤ ‖T_hat - T‖ * ‖w‖ := by
    have h1 : (γ - |lamHat - ρ|) * ‖w‖ ^ 2 ≤ inner ℝ ((T_hat - T) u) w := by
      rw [hinner_diff]
      have habs := neg_abs_le (lamHat - ρ)
      nlinarith [sq_nonneg ‖w‖]
    have h2 : inner ℝ ((T_hat - T) u) w ≤ ‖T_hat - T‖ * ‖w‖ := by
      calc inner ℝ ((T_hat - T) u) w ≤ ‖(T_hat - T) u‖ * ‖w‖ := real_inner_le_norm _ _
        _ ≤ (‖T_hat - T‖ * ‖u‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right ((T_hat - T).le_opNorm u) (norm_nonneg w)
        _ = ‖T_hat - T‖ * ‖w‖ := by rw [hu_norm, mul_one]
    exact h1.trans h2
  have hw_le : ‖w‖ ≤ ‖T_hat - T‖ / (γ - |lamHat - ρ|) := by
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0]
      exact div_nonneg (norm_nonneg _) hgap_pos.le
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      rw [le_div_iff₀ hgap_pos]
      nlinarith
  have hnorm_le_sqrt : ‖u - φ‖ ≤ Real.sqrt 2 * ‖w‖ := by
    have hsq : ‖u - φ‖ ^ 2 ≤ (Real.sqrt 2 * ‖w‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      exact hdiff_sq
    exact (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg w))).mp hsq
  calc ‖u - φ‖ ≤ Real.sqrt 2 * ‖w‖ := hnorm_le_sqrt
    _ ≤ Real.sqrt 2 * (‖T_hat - T‖ / (γ - |lamHat - ρ|)) :=
      mul_le_mul_of_nonneg_left hw_le (Real.sqrt_nonneg 2)
    _ = Real.sqrt 2 * ‖T_hat - T‖ / (γ - |lamHat - ρ|) := by ring

/-- Corollary of `davis_kahan_rank_one` when `|lamHat - ρ| ≤ γ / 2`:
`‖u - φ‖ ≤ 2 * √2 / γ * ‖T_hat - T‖`. -/
theorem davis_kahan_rank_one_half_gap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {T T_hat : H →L[ℝ] H} (hT : IsCompactOperator T)
    (hT_symm : T.IsSymmetric) (hT_hat_symm : T_hat.IsSymmetric)
    {φ u : H} {ρ lamHat γ : ℝ} (hγ : 0 < γ)
    (hφ_norm : ‖φ‖ = 1) (hφ_eig : T φ = ρ • φ)
    (hsimple : ∀ ψ : H, T ψ = ρ • ψ → ψ ∈ Submodule.span ℝ {φ})
    (hgap : ∀ μ : ℝ, Module.End.HasEigenvalue (T : Module.End ℝ H) μ → μ ≠ ρ → μ ≤ ρ - γ)
    (hu_norm : ‖u‖ = 1) (hu_eig : T_hat u = lamHat • u)
    (huφ_nn : 0 ≤ inner ℝ u φ) (hhalf : |lamHat - ρ| ≤ γ / 2) :
    ‖u - φ‖ ≤ 2 * Real.sqrt 2 / γ * ‖T_hat - T‖ := by
  have hclose : |lamHat - ρ| < γ := lt_of_le_of_lt hhalf (half_lt_self hγ)
  have hdk := davis_kahan_rank_one hT hT_symm hT_hat_symm hγ hφ_norm hφ_eig hsimple hgap
    hu_norm hu_eig huφ_nn hclose
  have hden : γ / 2 ≤ γ - |lamHat - ρ| := by linarith
  have hdiv : Real.sqrt 2 * ‖T_hat - T‖ / (γ - |lamHat - ρ|) ≤
      Real.sqrt 2 * ‖T_hat - T‖ / (γ / 2) :=
    div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _))
      (half_pos hγ) hden
  calc ‖u - φ‖ ≤ Real.sqrt 2 * ‖T_hat - T‖ / (γ - |lamHat - ρ|) := hdk
    _ ≤ Real.sqrt 2 * ‖T_hat - T‖ / (γ / 2) := hdiv
    _ = 2 * Real.sqrt 2 / γ * ‖T_hat - T‖ := by field_simp [hγ.ne']

end SpectralPerturbation

/-! ### 4. `L¹` to Lévy–Prokhorov and Bounded-Lipschitz Convergence Bridge -/

section WeakConvergenceBridge

/-- If `∫ x : I, |f x - g x| ∂volume ≤ δ ^ 2` (`0 ≤ δ`) for measurable `f, g : I → ℝ`, then the
Lévy–Prokhorov distance between the pushforward laws of `f` and `g` under `volume` is at most `δ`.
-/
theorem levyProkhorovDist_map_le_sqrt_lintegral {f g : I → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hint : Integrable (fun x : I ↦ |f x - g x|) volume)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∫ x : I, |f x - g x| ∂volume ≤ δ ^ 2) :
    levyProkhorovDist ((volume : Measure I).map f) ((volume : Measure I).map g) ≤ δ := by
  have hprob_f : IsProbabilityMeasure ((volume : Measure I).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hprob_g : IsProbabilityMeasure ((volume : Measure I).map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  refine levyProkhorovDist_le_of_forall_le ((volume : Measure I).map f)
    ((volume : Measure I).map g) hδ fun ε B hε hB ↦ ?_
  have hε_pos : 0 < ε := lt_of_le_of_lt hδ hε
  rw [Measure.map_apply hf hB, Measure.map_apply hg Metric.isOpen_thickening.measurableSet]
  let E : Set I := {x : I | ε ≤ |f x - g x|}
  have hsub : f ⁻¹' B ⊆ g ⁻¹' Metric.thickening ε B ∪ E := by
    intro x hx
    by_cases hxE : x ∈ E
    · exact Or.inr hxE
    · refine Or.inl ?_
      rw [Set.mem_preimage, Metric.mem_thickening_iff]
      refine ⟨f x, hx, ?_⟩
      rw [Real.dist_eq, abs_sub_comm]
      exact lt_of_not_ge hxE
  have hmarkov_real : (volume : Measure I).real E ≤ ε := by
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hint ε
    have hδ_le_ε : δ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hδ hε.le 2
    have hmul : ε * (volume : Measure I).real E ≤ ε * ε := by
      calc ε * (volume : Measure I).real E ≤ ∫ x : I, |f x - g x| ∂volume := hm
        _ ≤ δ ^ 2 := h
        _ ≤ ε ^ 2 := hδ_le_ε
        _ = ε * ε := sq ε
    exact le_of_mul_le_mul_left hmul hε_pos
  have hmarkov : (volume : Measure I) E ≤ ENNReal.ofReal ε := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hmarkov_real
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_right hmarkov _))

/-- Lipschitz integral perturbation bound on `I`:
`|∫ x : I, F (f x) - ∫ x : I, F (g x)| ≤ K * ∫ x : I, |f x - g x|`. -/
theorem abs_integral_sub_integral_le_lipschitz {F : ℝ → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F)
    {f g : I → ℝ} (hf_int : Integrable (F ∘ f) volume) (hg_int : Integrable (F ∘ g) volume)
    (hint : Integrable (fun x : I ↦ |f x - g x|) volume) :
    |∫ x : I, F (f x) ∂volume - ∫ x : I, F (g x) ∂volume| ≤
      (K : ℝ) * ∫ x : I, |f x - g x| ∂volume := by
  have hsub : ∫ x : I, F (f x) ∂volume - ∫ x : I, F (g x) ∂volume =
      ∫ x : I, (F (f x) - F (g x)) ∂volume :=
    (integral_sub hf_int hg_int).symm
  rw [hsub]
  calc |∫ x : I, (F (f x) - F (g x)) ∂volume|
      ≤ ∫ x : I, |F (f x) - F (g x)| ∂volume := abs_integral_le_integral_abs
    _ ≤ ∫ x : I, (K : ℝ) * |f x - g x| ∂volume := by
        refine integral_mono (hf_int.sub hg_int).abs (hint.const_mul (K : ℝ)) fun x ↦ ?_
        simpa only [Real.dist_eq] using hF.dist_le_mul (f x) (g x)
    _ = (K : ℝ) * ∫ x : I, |f x - g x| ∂volume := integral_const_mul _ _

end WeakConvergenceBridge

end Papers.arxiv_2607_19549
