module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Esteban-Casadevall, Jorge
   Carrasco-Pollo, Max Welling, Jan-Willem van de Meent, Erik J. Bekkers, Floor Eijkelboom,
   "Kernel-Gradient Drifting Models", arXiv:2605.10727 (v1), https://arxiv.org/abs/2605.10727.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Manifold Kernel-Gradient Drifting Models

This module formalizes Section 4.1–4.3 and Appendix D of *Kernel-Gradient Drifting Models*
(`arXiv:2605.10727v1`) on canonical `Mathlib` and `TauCeti` Riemannian geometry carriers under
standard Lean axioms:

* **Section 4.1 (`sec:valid_kernels`)**: exponential geodesic radial kernels
  `geodesicRadialKernel d τ x y = exp (-τ * d x y)`, non-positive-definiteness on curved/non-flat
  geometries (`geodesicRadialKernel_not_posSemidef`), and failure of positive semidefiniteness for
  the squared-geodesic radial kernel on equally spaced points of the unit circle `S¹`
  (`circleSquaredGeodesicKernel_not_posSemidef`).
* **Section 4.2 (`sec:spectral_matern_kernels`, Eqs. 7–9)**: Laplace–Beltrami spectral kernels
  `spectralKernel`, Matérn and heat spectral coefficients `maternSpectralCoeff` and
  `heatSpectralCoeff`, strict positivity, positive semidefiniteness `spectralKernel_posSemidef`,
  and finite-mode `L²(μ)` injectivity `spectralKernel_mode_injective`.
* **Section 4.3 (`sec:riemannian_drifting`, Eqs. 10–12)**: intrinsic Riemannian gradient drift
  components `riemannianGradPositiveDrift`, `riemannianGradNegativeDrift`, and
  `riemannianGradDriftField` via `TauCeti.Manifold.mgradient`, exponential-map transport
  `riemannianTransport` via `TauCeti.Manifold.riemannianExp`, and the normal-domain geodesic loss
  identity `riemannianDriftLoss_eq`.
* **Appendix D (`prop: gaussian_kernel smoothed`, `prop:identifiability2`)**: Riemannian
  score-ratio matching `riemannian_score_ratio_matching`, identifiability on preconnected
  Riemannian manifolds `riemannian_identifiability`, and specialization to inner-product spaces
  `riemannianGradDriftField_euclidean_eq`.
-/

@[expose] public section

open Bundle MeasureTheory Set Topology
open scoped BigOperators ContDiff Manifold

namespace Papers.arxiv_2605_10727

/-! ### Section 4.1: Geodesic radial kernels and positive-definiteness failure -/

/-- The exponential geodesic radial kernel `k_g(x, y) = exp (-τ * d(x, y))` (Section 4.1). -/
noncomputable def geodesicRadialKernel {α : Type*} (d : α → α → ℝ) (τ : ℝ) (x y : α) : ℝ :=
  Real.exp (-τ * d x y)

/-- Definitional unfolding of `geodesicRadialKernel`. -/
@[simp]
theorem geodesicRadialKernel_def {α : Type*} (d : α → α → ℝ) (τ : ℝ) (x y : α) :
    geodesicRadialKernel d τ x y = Real.exp (-τ * d x y) :=
  rfl

/-- Every exponential geodesic radial kernel is strictly positive. -/
theorem geodesicRadialKernel_pos {α : Type*} (d : α → α → ℝ) (τ : ℝ) (x y : α) :
    0 < geodesicRadialKernel d τ x y :=
  Real.exp_pos _

/-- Symmetry of `geodesicRadialKernel` when `d` is symmetric. -/
theorem geodesicRadialKernel_symm {α : Type*} {d : α → α → ℝ}
    (hd : ∀ x y, d x y = d y x) (τ : ℝ) (x y : α) :
    geodesicRadialKernel d τ x y = geodesicRadialKernel d τ y x := by
  simp [geodesicRadialKernel, hd x y]

/-- Diagonal normalization `k_g(x, x) = 1` when `d(x, x) = 0`. -/
theorem geodesicRadialKernel_self {α : Type*} {d : α → α → ℝ}
    (hd : ∀ x, d x x = 0) (τ : ℝ) (x : α) :
    geodesicRadialKernel d τ x x = 1 := by
  simp [geodesicRadialKernel, hd x]

/-- Geodesic graph distance on the complete bipartite graph `K_{2,3}` with parts `{0, 1}` and
`{2, 3, 4}`: distinct vertices in the same part are at distance `2`, vertices in opposite parts
are at distance `1`, and diagonal distances vanish. -/
def k23Dist (i j : Fin 5) : ℝ :=
  if i = j then 0
  else if (i.val < 2) = (j.val < 2) then 2
  else 1

lemma k23Dist_self (i : Fin 5) : k23Dist i i = 0 := by
  simp [k23Dist]

lemma k23Dist_symm (i j : Fin 5) : k23Dist i j = k23Dist j i := by
  unfold k23Dist
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, eq_comm]

lemma k23Dist_triangle (i j k : Fin 5) : k23Dist i k ≤ k23Dist i j + k23Dist j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [k23Dist]

/-- **Section 4.1 (`sec:valid_kernels`)**: on a non-flat metric space, the exponential geodesic
radial kernel `geodesicRadialKernel d τ` need not be positive semidefinite. On the 5-point
metric space `(Fin 5, k23Dist)` at temperature `τ = 1 / 4 > 0`, the quadratic form with weights
`c = ![-3 / 2, -3 / 2, 1, 1, 1]` evaluates to `(3 / 2) * (1 - r) * (5 - 7 * r) < 0` where
`r = exp (-1 / 4) > 3 / 4 > 5 / 7`. -/
theorem geodesicRadialKernel_not_posSemidef :
    let c : Fin 5 → ℝ := ![-3 / 2, -3 / 2, 1, 1, 1]
    ∑ i : Fin 5, ∑ j : Fin 5, c i * c j * geodesicRadialKernel k23Dist (1 / 4) i j < 0 := by
  intro c
  set r : ℝ := Real.exp (-(1 / 4 : ℝ))
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hr_gt : (3 / 4 : ℝ) < r := by
    have h1 : -(1 / 4 : ℝ) + 1 < Real.exp (-(1 / 4 : ℝ)) := Real.add_one_lt_exp (by norm_num)
    change -(1 / 4 : ℝ) + 1 < r at h1
    linarith
  have hr2 : Real.exp (-(1 / 2 : ℝ)) = r ^ 2 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hr1 : Real.exp (-(1 / 4 : ℝ)) = r := rfl
  have hsum :
      ∑ i : Fin 5, ∑ j : Fin 5, c i * c j * geodesicRadialKernel k23Dist (1 / 4) i j =
        (3 / 2 : ℝ) * (1 - r) * (5 - 7 * r) := by
    dsimp only [c]
    simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, geodesicRadialKernel_def, k23Dist]
    norm_num
    rw [hr1, hr2]
    ring
  rw [hsum]
  have hpos1 : 0 < (3 / 2 : ℝ) * (1 - r) := by linarith
  have hneg2 : 5 - 7 * r < 0 := by linarith
  nlinarith

/-- Combinatorial arc distance on 4 equally spaced points of the unit circle `S¹`. -/
def d4Nat (i j : Fin 4) : ℕ :=
  min ((i.val + 4 - j.val) % 4) ((j.val + 4 - i.val) % 4)

/-- Circle geodesic distance on 4 equally spaced points of the unit circle `S¹`. -/
noncomputable def circleGeodesicDist4 (i j : Fin 4) : ℝ :=
  (d4Nat i j : ℝ) * (Real.pi / 2)

/-- **Section 4.1 (`sec:valid_kernels`)**: on 4 equally spaced points of the unit circle `S¹`
with circle geodesic distance `circleGeodesicDist4`, the squared-geodesic radial kernel
`exp (-(1 / 10) * d(i, j)^2)` is not positive semidefinite (Feragen et al., 2015): for
`c = ![1, -1, 1, -1]`, the quadratic form is `4 * (1 - s) * (1 - s - s^2 - s^3) < 0` where
`s = exp (-π^2 / 40) > 3 / 4`. -/
theorem circleSquaredGeodesicKernel_not_posSemidef :
    let c : Fin 4 → ℝ := ![1, -1, 1, -1]
    ∑ i : Fin 4, ∑ j : Fin 4,
      c i * c j * Real.exp (-(1 / 10 : ℝ) * circleGeodesicDist4 i j ^ 2) < 0 := by
  intro c
  set u : ℝ := Real.pi ^ 2 / 40
  set s : ℝ := Real.exp (-u)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith
  have hu_eq : u = Real.pi ^ 2 / 40 := rfl
  have hu_pos : 0 < u := by
    rw [hu_eq]
    positivity
  have hu_lt : u < 1 / 4 := by
    have hdiv : Real.pi ^ 2 / 40 < 10 / 40 := div_lt_div_of_pos_right hpi_sq (by norm_num)
    rw [hu_eq]
    linarith
  have hs_lt : s < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs_gt : (3 / 4 : ℝ) < s := by
    have h1 : -u + 1 < Real.exp (-u) := Real.add_one_lt_exp (by linarith)
    change -u + 1 < s at h1
    linarith
  have hs4 : Real.exp (-(1 / 10 * (2 * (Real.pi / 2)) ^ 2)) = s ^ 4 := by
    have hexp4 : s ^ 4 = Real.exp (4 * (-u)) := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp4]
    congr 1
    rw [hu_eq]
    ring
  have hs1 : Real.exp (-(1 / 10 * (Real.pi / 2) ^ 2)) = s := by
    dsimp [s]
    rw [hu_eq]
    congr 1
    ring
  have hrow :
      ∀ i : Fin 4,
        ∑ j : Fin 4, c i * c j * Real.exp (-(1 / 10 : ℝ) * circleGeodesicDist4 i j ^ 2) =
          1 - 2 * s + s ^ 4 := by
    intro i
    fin_cases i <;>
    · simp only [Fin.sum_univ_four, circleGeodesicDist4]
      norm_num [c, d4Nat]
      rw [hs1, hs4]
      ring
  have hsum :
      ∑ i : Fin 4, ∑ j : Fin 4,
        c i * c j * Real.exp (-(1 / 10 : ℝ) * circleGeodesicDist4 i j ^ 2) =
        4 * (1 - s) * (1 - s - s ^ 2 - s ^ 3) := by
    simp_rw [hrow]
    simp only [Fin.sum_univ_four]
    ring
  rw [hsum]
  have h1s : 0 < 1 - s := by linarith
  have hs2 : (9 / 16 : ℝ) < s ^ 2 := by nlinarith
  have hs3 : (27 / 64 : ℝ) < s ^ 3 := by nlinarith
  have hneg : 1 - s - s ^ 2 - s ^ 3 < 0 := by linarith
  nlinarith

/-! ### Section 4.2: Spectral, Matérn, and heat kernels on manifolds -/

/-- Laplace–Beltrami spectral kernel `k(x, x') = ∑' n, f(λ_n) φ_n(x) φ_n(x')`
(Equation 7). -/
noncomputable def spectralKernel {α : Type*} (f : ℝ → ℝ) (eigenval : ℕ → ℝ)
    (eigenfun : ℕ → α → ℝ) (x x' : α) : ℝ :=
  ∑' n, f (eigenval n) * eigenfun n x * eigenfun n x'

/-- Definitional unfolding of `spectralKernel`. -/
@[simp]
theorem spectralKernel_def {α : Type*} (f : ℝ → ℝ) (eigenval : ℕ → ℝ)
    (eigenfun : ℕ → α → ℝ) (x x' : α) :
    spectralKernel f eigenval eigenfun x x' =
      ∑' n, f (eigenval n) * eigenfun n x * eigenfun n x' :=
  rfl

/-- Every spectral kernel is symmetric. -/
theorem spectralKernel_symm {α : Type*} (f : ℝ → ℝ) (eigenval : ℕ → ℝ)
    (eigenfun : ℕ → α → ℝ) (x x' : α) :
    spectralKernel f eigenval eigenfun x x' = spectralKernel f eigenval eigenfun x' x := by
  simp only [spectralKernel_def]
  refine tsum_congr fun n ↦ ?_
  ring

/-- Matérn spectral coefficient `σ² C_ν (2ν / τ² + λ)^{-(ν + d / 2)}` (Equation 8). -/
noncomputable def maternSpectralCoeff (σSq C_ν τ ν : ℝ) (d : ℕ) (lam : ℝ) : ℝ :=
  σSq * C_ν * ((2 * ν / τ ^ 2 + lam) ^ (-(ν + (d : ℝ) / 2)))

/-- Heat spectral coefficient `σ² C_∞ exp (-(τ² / 2) λ)` (Equation 9). -/
noncomputable def heatSpectralCoeff (σSq C_inf τ lam : ℝ) : ℝ :=
  σSq * C_inf * Real.exp (-(τ ^ 2 / 2) * lam)

/-- Every Matérn spectral coefficient is strictly positive for `σ² > 0`, `C_ν > 0`, `τ > 0`,
`ν > 0`, and `λ ≥ 0`. -/
theorem maternSpectralCoeff_pos {σSq C_ν τ ν lam : ℝ} (hσ : 0 < σSq) (hC : 0 < C_ν)
    (hτ : 0 < τ) (hν : 0 < ν) (hlam : 0 ≤ lam) (d : ℕ) :
    0 < maternSpectralCoeff σSq C_ν τ ν d lam := by
  unfold maternSpectralCoeff
  have hbase : 0 < 2 * ν / τ ^ 2 + lam := by positivity
  exact mul_pos (mul_pos hσ hC) (Real.rpow_pos_of_pos hbase _)

/-- Every heat spectral coefficient is strictly positive for `σ² > 0` and `C_∞ > 0`. -/
theorem heatSpectralCoeff_pos {σSq C_inf : ℝ} (hσ : 0 < σSq) (hC : 0 < C_inf)
    (τ lam : ℝ) :
    0 < heatSpectralCoeff σSq C_inf τ lam := by
  unfold heatSpectralCoeff
  exact mul_pos (mul_pos hσ hC) (Real.exp_pos _)

private lemma summable_finset_sum {ι : Type*} (s : Finset ι) {g : ι → ℕ → ℝ}
    (hg : ∀ i ∈ s, Summable (g i)) :
    Summable (fun n ↦ ∑ i ∈ s, g i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [summable_zero]
  | insert a t ha ih =>
    have h1 : (fun n ↦ ∑ i ∈ insert a t, g i n) = fun n ↦ g a n + ∑ i ∈ t, g i n := by
      funext n
      exact Finset.sum_insert ha
    rw [h1]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a t, g i x) = fun x ↦ g a x + ∑ i ∈ t, g i x := by
      funext x
      exact Finset.sum_insert ha
    rw [h1]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 : (fun x ↦ ∑ i ∈ insert a t, g i x) = fun x ↦ g a x + ∑ i ∈ t, g i x := by
      funext x
      exact Finset.sum_insert ha
    have hint_t : Integrable (fun x ↦ ∑ i ∈ t, g i x) μ :=
      integrable_finset_sum_real μ t fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [h1, integral_add (hg a (Finset.mem_insert_self a t)) hint_t, Finset.sum_insert ha,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- **Section 4.2 (`sec:spectral_matern_kernels`)**: any spectral kernel with nonnegative
spectral weights `f(λ_n) ≥ 0` and summable modes is positive semidefinite on every finite
collection of points. -/
theorem spectralKernel_posSemidef {α ι : Type*} (f : ℝ → ℝ) (eigenval : ℕ → ℝ)
    (eigenfun : ℕ → α → ℝ) (hf : ∀ n, 0 ≤ f (eigenval n))
    (s : Finset ι) (x : ι → α) (c : ι → ℝ)
    (hsum : ∀ i ∈ s, ∀ j ∈ s,
      Summable (fun n ↦ f (eigenval n) * eigenfun n (x i) * eigenfun n (x j))) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * spectralKernel f eigenval eigenfun (x i) (x j) := by
  have hterm_sum :
      ∀ i ∈ s, ∀ j ∈ s,
        Summable (fun n ↦ c i * c j * (f (eigenval n) * eigenfun n (x i) * eigenfun n (x j))) :=
    fun i hi j hj ↦ (hsum i hi j hj).mul_left (c i * c j)
  have hinner_sum :
      ∀ i ∈ s, Summable (fun n ↦ ∑ j ∈ s,
        c i * c j * (f (eigenval n) * eigenfun n (x i) * eigenfun n (x j))) :=
    fun i hi ↦ summable_finset_sum s fun j hj ↦ hterm_sum i hi j hj
  have hrew :
      ∑ i ∈ s, ∑ j ∈ s, c i * c j * spectralKernel f eigenval eigenfun (x i) (x j) =
        ∑' n, f (eigenval n) * (∑ i ∈ s, c i * eigenfun n (x i)) ^ 2 := by
    simp_rw [spectralKernel_def]
    have hmul :
        ∀ i ∈ s, ∀ j ∈ s,
          c i * c j * ∑' n, f (eigenval n) * eigenfun n (x i) * eigenfun n (x j) =
            ∑' n, c i * c j * (f (eigenval n) * eigenfun n (x i) * eigenfun n (x j)) :=
      fun i hi j hj ↦ ((hsum i hi j hj).tsum_mul_left (c i * c j)).symm
    calc
      ∑ i ∈ s, ∑ j ∈ s,
          c i * c j * ∑' n, f (eigenval n) * eigenfun n (x i) * eigenfun n (x j) =
          ∑ i ∈ s, ∑ j ∈ s,
            ∑' n, c i * c j * (f (eigenval n) * eigenfun n (x i) * eigenfun n (x j)) :=
            Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hmul i hi j hj
      _ = ∑ i ∈ s, ∑' n, ∑ j ∈ s,
            c i * c j * (f (eigenval n) * eigenfun n (x i) * eigenfun n (x j)) :=
            Finset.sum_congr rfl fun i hi ↦ (Summable.tsum_finsetSum (hterm_sum i hi)).symm
      _ = ∑' n, ∑ i ∈ s, ∑ j ∈ s,
            c i * c j * (f (eigenval n) * eigenfun n (x i) * eigenfun n (x j)) :=
            (Summable.tsum_finsetSum hinner_sum).symm
      _ = ∑' n, f (eigenval n) * (∑ i ∈ s, c i * eigenfun n (x i)) ^ 2 := by
            refine tsum_congr fun n ↦ ?_
            calc
              ∑ i ∈ s, ∑ j ∈ s,
                  c i * c j * (f (eigenval n) * eigenfun n (x i) * eigenfun n (x j)) =
                  f (eigenval n) *
                    ∑ i ∈ s, ∑ j ∈ s, (c i * eigenfun n (x i)) * (c j * eigenfun n (x j)) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    ring
              _ = f (eigenval n) * (∑ i ∈ s, c i * eigenfun n (x i)) ^ 2 := by
                    rw [sq, Finset.sum_mul_sum]
  rw [hrew]
  exact tsum_nonneg fun n ↦ mul_nonneg (hf n) (sq_nonneg _)

/-- Integral action of a spectral kernel against a finite linear combination of `L²(μ)`-orthonormal
eigenfunctions. -/
theorem spectralKernel_integral_mode {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℝ → ℝ) (eigenval : ℕ → ℝ) (eigenfun : ℕ → α → ℝ)
    (hint_prod : ∀ m n, Integrable (fun x' ↦ eigenfun m x' * eigenfun n x') μ)
    (horth : ∀ m n, ∫ x', eigenfun m x' * eigenfun n x' ∂μ = if m = n then 1 else 0)
    (s : Finset ℕ) (a : ℕ → ℝ) (x : α)
    (hsum_int :
      HasSum
        (fun n ↦ ∫ x',
          (f (eigenval n) * eigenfun n x * eigenfun n x') * (∑ m ∈ s, a m * eigenfun m x') ∂μ)
        (∫ x', spectralKernel f eigenval eigenfun x x' * (∑ m ∈ s, a m * eigenfun m x') ∂μ)) :
    ∫ x', spectralKernel f eigenval eigenfun x x' * (∑ m ∈ s, a m * eigenfun m x') ∂μ =
      ∑ n ∈ s, f (eigenval n) * a n * eigenfun n x := by
  have hmode :
      ∀ n : ℕ,
        ∫ x',
            (f (eigenval n) * eigenfun n x * eigenfun n x') * (∑ m ∈ s, a m * eigenfun m x') ∂μ =
          if n ∈ s then f (eigenval n) * a n * eigenfun n x else 0 := by
    intro n
    have hrew :
        (fun x' ↦
          (f (eigenval n) * eigenfun n x * eigenfun n x') * (∑ m ∈ s, a m * eigenfun m x')) =
          fun x' ↦ ∑ m ∈ s,
            (f (eigenval n) * eigenfun n x * a m) * (eigenfun n x' * eigenfun m x') := by
      funext x'
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hrew, integral_finset_sum_real μ s fun m _ ↦
      (hint_prod n m).const_mul (f (eigenval n) * eigenfun n x * a m)]
    simp_rw [integral_const_mul, horth n, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    by_cases hn : n ∈ s
    · simp [hn, mul_comm, mul_left_comm]
    · simp [hn]
  rw [← hsum_int.tsum_eq]
  simp_rw [hmode]
  rw [tsum_eq_sum (s := s) fun n hn ↦ ite_eq_right_iff.mpr fun hns ↦ absurd hns hn]
  refine Finset.sum_congr rfl fun n hn ↦ ite_eq_left_iff.mpr fun hns ↦ absurd hn hns

/-- **Section 4.2 (`sec:spectral_matern_kernels`)**: if `f(λ_n) > 0` for every mode `n` and
`{φ_n}` is orthonormal in `L²(μ)`, then the spectral integral operator is injective on finite
linear combinations of eigenmodes. -/
theorem spectralKernel_mode_injective {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℝ → ℝ) (eigenval : ℕ → ℝ) (eigenfun : ℕ → α → ℝ)
    (hf : ∀ n, 0 < f (eigenval n))
    (hint_prod : ∀ m n, Integrable (fun x' ↦ eigenfun m x' * eigenfun n x') μ)
    (horth : ∀ m n, ∫ x', eigenfun m x' * eigenfun n x' ∂μ = if m = n then 1 else 0)
    (s : Finset ℕ) (a : ℕ → ℝ)
    (hsum_int : ∀ x : α,
      HasSum
        (fun n ↦ ∫ x',
          (f (eigenval n) * eigenfun n x * eigenfun n x') * (∑ m ∈ s, a m * eigenfun m x') ∂μ)
        (∫ x', spectralKernel f eigenval eigenfun x x' * (∑ m ∈ s, a m * eigenfun m x') ∂μ))
    (hzero : ∀ x : α,
      ∫ x', spectralKernel f eigenval eigenfun x x' * (∑ m ∈ s, a m * eigenfun m x') ∂μ = 0) :
    ∀ n ∈ s, a n = 0 := by
  intro k hk
  have hlin : ∀ x : α, ∑ n ∈ s, f (eigenval n) * a n * eigenfun n x = 0 := fun x ↦
    (spectralKernel_integral_mode μ f eigenval eigenfun hint_prod horth s a x
      (hsum_int x)).symm.trans (hzero x)
  have hpair :
      ∫ x, eigenfun k x * (∑ n ∈ s, f (eigenval n) * a n * eigenfun n x) ∂μ = 0 := by
    simp [hlin]
  have hexp :
      ∫ x, eigenfun k x * (∑ n ∈ s, f (eigenval n) * a n * eigenfun n x) ∂μ =
        f (eigenval k) * a k := by
    have hrew :
        (fun x ↦ eigenfun k x * (∑ n ∈ s, f (eigenval n) * a n * eigenfun n x)) =
          fun x ↦ ∑ n ∈ s, (f (eigenval n) * a n) * (eigenfun k x * eigenfun n x) := by
      funext x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    rw [hrew, integral_finset_sum_real μ s fun n _ ↦
      (hint_prod k n).const_mul (f (eigenval n) * a n)]
    simp_rw [integral_const_mul, horth k]
    simp [hk]
  have hprod_zero : f (eigenval k) * a k = 0 := hexp.symm.trans hpair
  exact (mul_eq_zero.mp hprod_zero).resolve_left (hf k).ne'

/-! ### Section 4.3: Intrinsic kernel-gradient drifting on Riemannian manifolds -/

/-- Kernel-smoothed density `p̂_k(x) = ∫ y, k(x, y) p(y) dμ(y)` (Section 3.3 / Appendix D). -/
noncomputable def smoothedDensity {M : Type*} [MeasurableSpace M]
    (k : M → M → ℝ) (p : M → ℝ) (μ : Measure M) (x : M) : ℝ :=
  ∫ y, k x y * p y ∂μ

/-- Definitional unfolding of `smoothedDensity`. -/
@[simp]
theorem smoothedDensity_def {M : Type*} [MeasurableSpace M]
    (k : M → M → ℝ) (p : M → ℝ) (μ : Measure M) (x : M) :
    smoothedDensity k p μ x = ∫ y, k x y * p y ∂μ :=
  rfl

/-- Intrinsic Riemannian gradient attraction drift `G_p^+(x)` (Equation 10). -/
noncomputable def riemannianGradPositiveDrift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
    (k : M → M → ℝ) (p : M → ℝ) (μ : Measure M) (x : M) : TangentSpace I x :=
  (smoothedDensity k p μ x)⁻¹ •
    ∫ y, p y • TauCeti.Manifold.mgradient I (fun z ↦ k z y) x ∂μ

/-- Intrinsic Riemannian gradient repulsion drift `G_q^-(x)` (Equation 10). -/
noncomputable def riemannianGradNegativeDrift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
    (k : M → M → ℝ) (q : M → ℝ) (μ : Measure M) (x : M) : TangentSpace I x :=
  riemannianGradPositiveDrift I k q μ x

/-- Intrinsic Riemannian kernel-gradient drift field `V^∇_{p,q}(x) = G_p^+(x) - G_q^-(x)`
(Equation 11). -/
noncomputable def riemannianGradDriftField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
    (k : M → M → ℝ) (p q : M → ℝ) (μ : Measure M) (x : M) : TangentSpace I x :=
  riemannianGradPositiveDrift I k p μ x - riemannianGradNegativeDrift I k q μ x

/-- Antisymmetry `V^∇_{p,q}(x) = -V^∇_{q,p}(x)` of the Riemannian kernel-gradient drift
(Appendix D). -/
theorem riemannianGradDriftField_antisymm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
    (k : M → M → ℝ) (p q : M → ℝ) (μ : Measure M) (x : M) :
    riemannianGradDriftField I k p q μ x = -riemannianGradDriftField I k q p μ x := by
  simp [riemannianGradDriftField, riemannianGradNegativeDrift]

/-- Equilibrium property `p = q → V^∇_{p,q}(x) = 0` (Appendix D, Lemma D.1). -/
theorem riemannianGradDriftField_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
    (k : M → M → ℝ) (p : M → ℝ) (μ : Measure M) (x : M) :
    riemannianGradDriftField I k p p μ x = 0 := by
  simp [riemannianGradDriftField, riemannianGradNegativeDrift]

/-- Exponential-map sample transport `x̃ = Exp_x(η v)` on a Riemannian manifold
(Section 4.3). -/
noncomputable def riemannianTransport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (x : M) (η : ℝ) (v : TangentSpace I x) : M :=
  TauCeti.Manifold.riemannianExp I M x (η • v)

/-- **Section 4.3 (`sec:riemannian_drifting`, Equation 12)**: within a normal domain `U` at `x`
where `η • V x ∈ U` and radial geodesics minimize distance (`dist x (Exp_x w) = ‖w‖` for
`w ∈ U`), both the squared geodesic distance `dist x (Exp_x(η V(x)))²` and the squared
logarithmic tangent norm `‖Log_x(Exp_x(η V(x)))‖²` equal `η² ‖V(x)‖²`. -/
theorem riemannianDriftLoss_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {x : M} {U : Set (TangentSpace I x)}
    (hU : TauCeti.Manifold.IsNormalDomain I M x U)
    (V : ∀ z : M, TangentSpace I z) (η : ℝ) (hw : η • V x ∈ U)
    (hdist : ∀ w ∈ U, dist x (TauCeti.Manifold.riemannianExp I M x w) = ‖w‖) :
    dist x (riemannianTransport I M x η (V x)) ^ 2 = η ^ 2 * ‖V x‖ ^ 2 ∧
      ‖TauCeti.Manifold.riemannianLog I M x U (riemannianTransport I M x η (V x))‖ ^ 2 =
        η ^ 2 * ‖V x‖ ^ 2 := by
  have hnorm : ‖η • V x‖ ^ 2 = η ^ 2 * ‖V x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  refine ⟨?_, ?_⟩
  · dsimp only [riemannianTransport]
    rw [hdist _ hw, hnorm]
  · dsimp only [riemannianTransport]
    rw [hU.riemannianLog_riemannianExp hw, hnorm]

/-! ### Appendix D: Riemannian score-ratio matching and identifiability -/

/-- Differentiation under the integral sign on a boundaryless Riemannian manifold in the
preferred chart `extChartAt I x`:
`∇_x^M (∫ y, k(x, y) p(y) dμ(y)) = ∫ y, p(y) ∇_x^M k(x, y) dμ(y)`. -/
theorem mgradient_smoothedDensity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
    (k : M → M → ℝ) (p : M → ℝ) (μ : Measure M) (x : M)
    {s : Set E} (hs : s ∈ 𝓝 (extChartAt I x x))
    (hF_meas : ∀ᶠ u in 𝓝 (extChartAt I x x),
      AEStronglyMeasurable (fun y ↦ k ((extChartAt I x).symm u) y * p y) μ)
    (hF_int : Integrable (fun y ↦ k x y * p y) μ)
    (hF'_meas : AEStronglyMeasurable
      (fun y ↦ p y • fderiv ℝ (fun u ↦ k ((extChartAt I x).symm u) y) (extChartAt I x x)) μ)
    {bound : M → ℝ}
    (h_bound : ∀ᵐ y ∂μ, ∀ u ∈ s,
      ‖p y • fderiv ℝ (fun w ↦ k ((extChartAt I x).symm w) y) u‖ ≤ bound y)
    (bound_integrable : Integrable bound μ)
    (h_diff : ∀ᵐ y ∂μ, ∀ u ∈ s,
      DifferentiableAt ℝ (fun w ↦ k ((extChartAt I x).symm w) y) u)
    (hgrad_int : Integrable (fun y ↦ p y • TauCeti.Manifold.mgradient I (fun z ↦ k z y) x) μ) :
    MDifferentiableAt I 𝓘(ℝ) (smoothedDensity k p μ) x ∧
      TauCeti.Manifold.mgradient I (smoothedDensity k p μ) x =
        ∫ y, p y • TauCeti.Manifold.mgradient I (fun z ↦ k z y) x ∂μ := by
  let φ := extChartAt I x
  have hx_src : x ∈ φ.source := mem_extChartAt_source x
  have hsymm_x : φ.symm (φ x) = x := φ.left_inv hx_src
  have hF_int' : Integrable (fun y ↦ k (φ.symm (φ x)) y * p y) μ := by
    simpa only [hsymm_x] using hF_int
  have h_diff' :
      ∀ᵐ y ∂μ, ∀ u ∈ s,
        HasFDerivAt (fun w ↦ k (φ.symm w) y * p y)
          (p y • fderiv ℝ (fun w ↦ k (φ.symm w) y) u) u := by
    refine h_diff.mono fun y hy u hu ↦ ?_
    have hmul : HasFDerivAt (fun w ↦ p y * k (φ.symm w) y)
        (p y • fderiv ℝ (fun w ↦ k (φ.symm w) y) u) u :=
      (hy u hu).hasFDerivAt.const_smul (p y)
    simpa only [mul_comm] using hmul
  have hfderiv_int :
      HasFDerivAt (fun u ↦ ∫ y, k (φ.symm u) y * p y ∂μ)
        (∫ y, p y • fderiv ℝ (fun u ↦ k (φ.symm u) y) (φ x) ∂μ) (φ x) :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hF_int' hF'_meas
      h_bound bound_integrable h_diff'
  have hcomp_eq :
      (smoothedDensity k p μ ∘ φ.symm) = fun u ↦ ∫ y, k (φ.symm u) y * p y ∂μ := rfl
  have hmdiff : MDifferentiableAt I 𝓘(ℝ) (smoothedDensity k p μ) x :=
    TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm.mpr
      (hcomp_eq ▸ hfderiv_int.differentiableAt)
  have hmvf :
      mvfderiv I (smoothedDensity k p μ) x =
        ∫ y, p y • fderiv ℝ (fun u ↦ k (φ.symm u) y) (φ x) ∂μ := by
    rw [TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm, hcomp_eq, hfderiv_int.fderiv]
  have hF'_int :
      Integrable (fun y ↦ p y • fderiv ℝ (fun u ↦ k (φ.symm u) y) (φ x)) μ :=
    Integrable.mono' bound_integrable hF'_meas
      (h_bound.mono fun y hy ↦ hy (φ x) (mem_of_mem_nhds hs))
  refine ⟨hmdiff, ?_⟩
  symm
  rw [TauCeti.Manifold.eq_mgradient_iff]
  intro v
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
  have hinner_comm :
      inner ℝ (∫ y, p y • TauCeti.Manifold.mgradient I (fun z ↦ k z y) x ∂μ) v =
        ∫ y, inner ℝ (p y • TauCeti.Manifold.mgradient I (fun z ↦ k z y) x) v ∂μ := by
    have hdual :
        (InnerProductSpace.toDual ℝ (TangentSpace I x) v)
          (∫ y, p y • TauCeti.Manifold.mgradient I (fun z ↦ k z y) x ∂μ) =
        ∫ y, (InnerProductSpace.toDual ℝ (TangentSpace I x) v)
          (p y • TauCeti.Manifold.mgradient I (fun z ↦ k z y) x) ∂μ :=
      ((InnerProductSpace.toDual ℝ (TangentSpace I x) v).integral_comp_comm hgrad_int).symm
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm] using hdual
  have hmvf_apply :
      mvfderiv I (smoothedDensity k p μ) x v =
        (∫ y, p y • fderiv ℝ (fun u ↦ k (φ.symm u) y) (φ x) ∂μ)
          (tangentSpaceCastModel I x v) :=
    DFunLike.congr_fun hmvf v
  rw [hinner_comm, hmvf_apply,
    ContinuousLinearMap.integral_apply hF'_int (tangentSpaceCastModel I x v)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [real_inner_smul_left, TauCeti.Manifold.inner_mgradient,
    smul_apply, smul_eq_mul,
    TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm]
  rfl

/-- Attraction drift equals the Riemannian score `∇_x^M log p̂_k(x)` (Appendix D). -/
theorem riemannianGradPositiveDrift_eq_mgradient_log
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
    (k : M → M → ℝ) (p : M → ℝ) (μ : Measure M) (x : M)
    {s : Set E} (hs : s ∈ 𝓝 (extChartAt I x x))
    (hF_meas : ∀ᶠ u in 𝓝 (extChartAt I x x),
      AEStronglyMeasurable (fun y ↦ k ((extChartAt I x).symm u) y * p y) μ)
    (hF_int : Integrable (fun y ↦ k x y * p y) μ)
    (hF'_meas : AEStronglyMeasurable
      (fun y ↦ p y • fderiv ℝ (fun u ↦ k ((extChartAt I x).symm u) y) (extChartAt I x x)) μ)
    {bound : M → ℝ}
    (h_bound : ∀ᵐ y ∂μ, ∀ u ∈ s,
      ‖p y • fderiv ℝ (fun w ↦ k ((extChartAt I x).symm w) y) u‖ ≤ bound y)
    (bound_integrable : Integrable bound μ)
    (h_diff : ∀ᵐ y ∂μ, ∀ u ∈ s,
      DifferentiableAt ℝ (fun w ↦ k ((extChartAt I x).symm w) y) u)
    (hgrad_int : Integrable (fun y ↦ p y • TauCeti.Manifold.mgradient I (fun z ↦ k z y) x) μ) :
    riemannianGradPositiveDrift I k p μ x =
      TauCeti.Manifold.mgradient I (fun z ↦ Real.log (smoothedDensity k p μ z)) x := by
  obtain ⟨hmdiff, hgrad⟩ := mgradient_smoothedDensity I k p μ x hs hF_meas hF_int hF'_meas
    h_bound bound_integrable h_diff hgrad_int
  rw [TauCeti.Manifold.mgradient_log hmdiff, hgrad, riemannianGradPositiveDrift]

/-- **Proposition 3.1 (formal, Appendix D, `prop: gaussian_kernel smoothed`)**: under chartwise
differentiability and dominated gradient bounds for both `p` and `q`, the intrinsic Riemannian
kernel-gradient drift equals the difference of smoothed Riemannian scores:
`V^∇_{p,q}(x) = ∇_x^M log p̂_k(x) - ∇_x^M log q̂_k(x)`. -/
theorem riemannian_score_ratio_matching
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
    (k : M → M → ℝ) (p q : M → ℝ) (μ : Measure M) (x : M)
    {s : Set E} (hs : s ∈ 𝓝 (extChartAt I x x))
    (hp_meas : ∀ᶠ u in 𝓝 (extChartAt I x x),
      AEStronglyMeasurable (fun y ↦ k ((extChartAt I x).symm u) y * p y) μ)
    (hp_int : Integrable (fun y ↦ k x y * p y) μ)
    (hp'_meas : AEStronglyMeasurable
      (fun y ↦ p y • fderiv ℝ (fun u ↦ k ((extChartAt I x).symm u) y) (extChartAt I x x)) μ)
    {boundP : M → ℝ}
    (hp_bound : ∀ᵐ y ∂μ, ∀ u ∈ s,
      ‖p y • fderiv ℝ (fun w ↦ k ((extChartAt I x).symm w) y) u‖ ≤ boundP y)
    (hp_bound_int : Integrable boundP μ)
    (hq_meas : ∀ᶠ u in 𝓝 (extChartAt I x x),
      AEStronglyMeasurable (fun y ↦ k ((extChartAt I x).symm u) y * q y) μ)
    (hq_int : Integrable (fun y ↦ k x y * q y) μ)
    (hq'_meas : AEStronglyMeasurable
      (fun y ↦ q y • fderiv ℝ (fun u ↦ k ((extChartAt I x).symm u) y) (extChartAt I x x)) μ)
    {boundQ : M → ℝ}
    (hq_bound : ∀ᵐ y ∂μ, ∀ u ∈ s,
      ‖q y • fderiv ℝ (fun w ↦ k ((extChartAt I x).symm w) y) u‖ ≤ boundQ y)
    (hq_bound_int : Integrable boundQ μ)
    (h_diff : ∀ᵐ y ∂μ, ∀ u ∈ s,
      DifferentiableAt ℝ (fun w ↦ k ((extChartAt I x).symm w) y) u)
    (hp_grad_int : Integrable (fun y ↦ p y • TauCeti.Manifold.mgradient I (fun z ↦ k z y) x) μ)
    (hq_grad_int : Integrable (fun y ↦ q y • TauCeti.Manifold.mgradient I (fun z ↦ k z y) x) μ) :
    riemannianGradDriftField I k p q μ x =
      TauCeti.Manifold.mgradient I (fun z ↦ Real.log (smoothedDensity k p μ z)) x -
        TauCeti.Manifold.mgradient I (fun z ↦ Real.log (smoothedDensity k q μ z)) x := by
  dsimp only [riemannianGradDriftField, riemannianGradNegativeDrift]
  rw [riemannianGradPositiveDrift_eq_mgradient_log I k p μ x hs hp_meas hp_int hp'_meas
      hp_bound hp_bound_int h_diff hp_grad_int,
    riemannianGradPositiveDrift_eq_mgradient_log I k q μ x hs hq_meas hq_int hq'_meas
      hq_bound hq_bound_int h_diff hq_grad_int]

/-- A kernel `k` is characteristic on a class `P` of `μ`-densities when equality of the
kernel-smoothed densities everywhere implies equality of the original densities
(Definition 3.2). -/
def IsCharacteristicOn {M : Type*} [MeasurableSpace M]
    (k : M → M → ℝ) (μ : Measure M) (P : (M → ℝ) → Prop) : Prop :=
  ∀ p q, P p → P q → (∀ x, smoothedDensity k p μ x = smoothedDensity k q μ x) → p = q

/-- Fubini normalization: if `k` is normalized (`∀ y, ∫ x, k(x, y) dμ(x) = 1`) and `p` is a
probability density (`∫ y, p(y) dμ(y) = 1`), then `∫ x, p̂_k(x) dμ(x) = 1`. -/
theorem integral_smoothedDensity_eq_one {M : Type*} [MeasurableSpace M]
    (k : M → M → ℝ) (p : M → ℝ) (μ : Measure M) [SigmaFinite μ]
    (hprod : Integrable (Function.uncurry fun x y ↦ k x y * p y) (μ.prod μ))
    (hk_norm : ∀ y, ∫ x, k x y ∂μ = 1)
    (hp_norm : ∫ y, p y ∂μ = 1) :
    ∫ x, smoothedDensity k p μ x ∂μ = 1 := by
  dsimp only [smoothedDensity]
  rw [integral_integral_swap hprod]
  simp_rw [integral_mul_const, hk_norm, one_mul]
  exact hp_norm

/-- On a preconnected boundaryless Riemannian manifold, a differentiable function whose
Riemannian gradient vanishes everywhere is constant. -/
private theorem const_of_mgradient_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [PreconnectedSpace M]
    {h : M → ℝ} (hd : MDifferentiable I 𝓘(ℝ) h)
    (hgrad : ∀ x : M, TauCeti.Manifold.mgradient I h x = 0) (x₀ x : M) :
    h x = h x₀ := by
  let S : Set M := {z : M | h z = h x₀}
  have hclosed : IsClosed S := isClosed_eq hd.continuous continuous_const
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    let φ := extChartAt I z
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target z)
      (φ z) (mem_extChartAt_target z)
    have hf_diff : DifferentiableOn ℝ (h ∘ φ.symm) (Metric.ball (φ z) r) := by
      intro u hu
      have hut : u ∈ φ.target := hr_sub hu
      have hsymm_diff : MDifferentiableAt 𝓘(ℝ, E) I φ.symm u :=
        (mdifferentiableWithinAt_extChartAt_symm hut).mdifferentiableAt
          (I.range_eq_univ ▸ Filter.univ_mem)
      have hcomp_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (h ∘ φ.symm) u :=
        (hd (φ.symm u)).comp u hsymm_diff
      exact hcomp_mdiff.differentiableAt.differentiableWithinAt
    have hconst_ball : ∀ u ∈ Metric.ball (φ z) r, (h ∘ φ.symm) u = (h ∘ φ.symm) (φ z) := by
      intro u hu
      refine ((convex_ball (φ z) r).is_const_of_fderivWithin_eq_zero hf_diff
        (fun w hw ↦ ?_) (Metric.mem_ball_self hr_pos) hu).symm
      have hwt : w ∈ φ.target := hr_sub hw
      have hsymm_diff : MDifferentiableAt 𝓘(ℝ, E) I φ.symm w :=
        (mdifferentiableWithinAt_extChartAt_symm hwt).mdifferentiableAt
          (I.range_eq_univ ▸ Filter.univ_mem)
      have hf0 : mfderiv I 𝓘(ℝ) h (φ.symm w) = 0 :=
        TauCeti.Manifold.mgradient_eq_zero_iff.mp (hgrad (φ.symm w))
      have hcomp : fderiv ℝ (h ∘ φ.symm) w = 0 := by
        have hmf := ((hd (φ.symm w)).hasMFDerivAt.comp w hsymm_diff.hasMFDerivAt).mfderiv
        rw [hf0, ContinuousLinearMap.zero_comp] at hmf
        rwa [mfderiv_eq_fderiv] at hmf
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, hcomp]
    have hnhds : φ.source ∩ φ ⁻¹' Metric.ball (φ z) r ∈ 𝓝 z :=
      Filter.inter_mem (extChartAt_source_mem_nhds z)
        ((continuousAt_extChartAt z).preimage_mem_nhds (Metric.ball_mem_nhds (φ z) hr_pos))
    refine Filter.mem_of_superset hnhds fun w hw ↦ ?_
    change h w = h x₀
    have hw_eq : h w = (h ∘ φ.symm) (φ w) := by
      simp [φ.left_inv hw.1]
    have hz_eq : (h ∘ φ.symm) (φ z) = h z := by
      simp [φ.left_inv (mem_extChartAt_source z)]
    rw [hw_eq, hconst_ball (φ w) hw.2, hz_eq]
    exact hz
  have hclopen : IsClopen S := ⟨hclosed, hopen⟩
  exact Set.eq_univ_iff_forall.mp (hclopen.eq_univ ⟨x₀, rfl⟩) x

/-- **Proposition 3.3 (Appendix D, `prop:identifiability2`)**: on a preconnected boundaryless
Riemannian manifold `M`, for a positive normalized characteristic density kernel `k` satisfying
the score-ratio identity of Proposition 3.1, vanishing kernel-gradient drift everywhere implies
equality of the densities: `(∀ x, V^∇_{p,q}(x) = 0) → p = q`. -/
theorem riemannian_identifiability
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M]
    [PreconnectedSpace M]
    (k : M → M → ℝ) (μ : Measure M) (P : (M → ℝ) → Prop)
    (hchar : IsCharacteristicOn k μ P)
    {p q : M → ℝ} (hp : P p) (hq : P q)
    (hp_pos : ∀ x, 0 < smoothedDensity k p μ x)
    (hq_pos : ∀ x, 0 < smoothedDensity k q μ x)
    (hp_mdiff : MDifferentiable I 𝓘(ℝ) (smoothedDensity k p μ))
    (hq_mdiff : MDifferentiable I 𝓘(ℝ) (smoothedDensity k q μ))
    (hp_int_one : ∫ x, smoothedDensity k p μ x ∂μ = 1)
    (hq_int_one : ∫ x, smoothedDensity k q μ x ∂μ = 1)
    (hscore : ∀ x, riemannianGradDriftField I k p q μ x =
      TauCeti.Manifold.mgradient I (fun z ↦ Real.log (smoothedDensity k p μ z)) x -
        TauCeti.Manifold.mgradient I (fun z ↦ Real.log (smoothedDensity k q μ z)) x)
    (hvanish : ∀ x, riemannianGradDriftField I k p q μ x = 0) :
    p = q := by
  have hnonempty : Nonempty M := by
    by_contra hemp
    have h0 : ∫ x, smoothedDensity k p μ x ∂μ = 0 := by
      have : IsEmpty M := not_nonempty_iff.mp hemp
      exact integral_of_isEmpty
    linarith
  obtain ⟨x₀⟩ := hnonempty
  let h : M → ℝ := fun z ↦ Real.log (smoothedDensity k p μ z) - Real.log (smoothedDensity k q μ z)
  have hlogp : MDifferentiable I 𝓘(ℝ) (fun z ↦ Real.log (smoothedDensity k p μ z)) := fun z ↦
    ((Real.hasDerivAt_log (hp_pos z).ne').differentiableAt.mdifferentiableAt).comp z (hp_mdiff z)
  have hlogq : MDifferentiable I 𝓘(ℝ) (fun z ↦ Real.log (smoothedDensity k q μ z)) := fun z ↦
    ((Real.hasDerivAt_log (hq_pos z).ne').differentiableAt.mdifferentiableAt).comp z (hq_mdiff z)
  have hd : MDifferentiable I 𝓘(ℝ) h := hlogp.sub hlogq
  have hgrad : ∀ x : M, TauCeti.Manifold.mgradient I h x = 0 := by
    intro x
    have hsub :
        TauCeti.Manifold.mgradient I h x =
          TauCeti.Manifold.mgradient I (fun z ↦ Real.log (smoothedDensity k p μ z)) x -
            TauCeti.Manifold.mgradient I (fun z ↦ Real.log (smoothedDensity k q μ z)) x := by
      have hadd := TauCeti.Manifold.mgradient_add hlogp hlogq.neg
      have hsub_fn : h = (fun z ↦ Real.log (smoothedDensity k p μ z)) +
          -(fun z ↦ Real.log (smoothedDensity k q μ z)) := by
        funext z
        simp [h, sub_eq_add_neg]
      rw [hsub_fn, hadd, Pi.add_apply, TauCeti.Manifold.mgradient_neg, sub_eq_add_neg]
    rw [hsub, ← hscore x, hvanish x]
  have hconst : ∀ x : M, h x = h x₀ := const_of_mgradient_eq_zero I hd hgrad x₀
  have hratio : ∀ x : M, smoothedDensity k p μ x = Real.exp (h x₀) * smoothedDensity k q μ x := by
    intro x
    have hx := hconst x
    dsimp only [h] at hx
    have hexp := congrArg Real.exp hx
    rw [Real.exp_sub, Real.exp_log (hp_pos x), Real.exp_log (hq_pos x)] at hexp
    exact (div_eq_iff (hq_pos x).ne').mp hexp
  have hexp_eq : Real.exp (h x₀) = 1 := by
    have hint_eq :
        ∫ x, smoothedDensity k p μ x ∂μ = Real.exp (h x₀) * ∫ x, smoothedDensity k q μ x ∂μ := by
      simp_rw [hratio]
      exact integral_const_mul _ _
    rw [hp_int_one, hq_int_one, mul_one] at hint_eq
    exact hint_eq.symm
  refine hchar p q hp hq fun x ↦ ?_
  rw [hratio x, hexp_eq, one_mul]

/-- **Section 4.3 (`sec:riemannian_drifting`)**: on a finite-dimensional real inner product
space `F` equipped with its standard flat metric `riemannianMetricVectorSpace F`, the
Riemannian kernel-gradient drift field specializes to the Euclidean gradient drift field. -/
theorem riemannianGradDriftField_euclidean_eq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] (k : F → F → ℝ) (p q : F → ℝ) (μ : Measure F) (x : F) :
    let _ : RiemannianBundle (fun z : F ↦ TangentSpace 𝓘(ℝ, F) z) :=
      ⟨(riemannianMetricVectorSpace F).toRiemannianMetric⟩
    NormedSpace.fromTangentSpace x (riemannianGradDriftField 𝓘(ℝ, F) k p q μ x) =
      (smoothedDensity k p μ x)⁻¹ • ∫ y, p y • gradient (fun z ↦ k z y) x ∂μ -
        (smoothedDensity k q μ x)⁻¹ • ∫ y, q y • gradient (fun z ↦ k z y) x ∂μ := by
  let _ : RiemannianBundle (fun z : F ↦ TangentSpace 𝓘(ℝ, F) z) :=
    ⟨(riemannianMetricVectorSpace F).toRiemannianMetric⟩
  dsimp only [riemannianGradDriftField, riemannianGradNegativeDrift, riemannianGradPositiveDrift]
  have hgrad :
      ∀ y : F,
        NormedSpace.fromTangentSpace x (TauCeti.Manifold.mgradient 𝓘(ℝ, F) (fun z ↦ k z y) x) =
          gradient (fun z ↦ k z y) x := fun y ↦ by
    rw [TauCeti.Manifold.mgradient_eq_gradient (fun z ↦ k z y) x]
    rfl
  rw [map_sub, map_smul, map_smul,
    ← ContinuousLinearEquiv.integral_comp_comm,
    ← ContinuousLinearEquiv.integral_comp_comm]
  simp_rw [map_smul, hgrad]

/-- **Section 4.3 (`sec:riemannian_drifting`)**: on a finite-dimensional real inner product
space `F`, exponential-map transport specializes to Euclidean translation
`x + η • v`. -/
theorem riemannianTransport_euclidean_eq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (x : F) (η : ℝ) (v : TangentSpace 𝓘(ℝ, F) x) :
    riemannianTransport 𝓘(ℝ, F) F x η v = x + η • NormedSpace.fromTangentSpace x v := by
  dsimp only [riemannianTransport]
  rw [TauCeti.Manifold.riemannianExp_model_space, map_smul]

end Papers.arxiv_2605_10727
