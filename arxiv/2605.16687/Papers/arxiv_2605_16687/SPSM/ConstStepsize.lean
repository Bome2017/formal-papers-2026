module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Pan, Huilin Xie, Xianchao Xiu, Jiyuan
   Tao, "New Bounds for Exact Penalized Cardinality-Constrained Optimization with
   Pseudonormality Conditions", arXiv:2605.16687, https://arxiv.org/abs/2605.16687. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2605_16687.PSM.ConvergenceBounds
public import Papers.arxiv_2605_16687.PSM.SubgradientProperties

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Constant-Stepsize Convergence of the Stochastic Projected Subgradient Method (SPSM)

Formalizes the filtration, $L^2$ integrability, conditional-expectation unbiasedness helper,
Jensen suboptimality inequality, and constant-stepsize convergence bound (Theorem 4.4) of
`arXiv:2605.16687`, Section 4.2, for minimizing $F_\tau$ over $S(n, s)$.

## Main declarations

- `spsm_iterates_mem_sparseSet`: invariance of $S(n, s)$ along SPSM iterates.
- `condExp_inner_integrable_det`, `condExp_inner_expectation_eq`: conditional-expectation
  integrability and unbiasedness helpers under a sub-$\sigma$-algebra $m \le m_0$.
- `spsm_iterates_memLp_two`, `spsm_coord_prod_integrable`: $L^2$ boundedness and coordinate
  product integrability derived from `MemLp (dTilde k) 2 μ` and `StronglyMeasurable[m k] (x k)`.
- `jensen_subopt_expectation_le`: Jensen expectation inequality for convex combinations of iterates.
- `spsm_const_stepsize_expectation_bound`: Theorem 4.4 (`\label{grad2}`, `main.tex:1121-1133`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.16687`), Section 4.2:
- Algorithm 2 (`\label{SPSM}`, `main.tex:1100-1118`): SPSM update `IsSparseProj s (x k ω - beta k •
  dTilde k ω) (x (k + 1) ω)`.
- Theorem 4.4 (`\label{grad2}`, `main.tex:1121-1133`): `spsm_const_stepsize_expectation_bound`.
-/

public section

open Filter Set Finset MeasureTheory
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2605_16687

/-! ### 1. Sparsity Invariance, Expectation Helpers, and Conditional Unbiasedness -/

/-- Every SPSM iterate remains in `sparseSet n s`. -/
theorem spsm_iterates_mem_sparseSet {n s : ℕ} {Ω : Type*}
    {x dTilde : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {beta : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {eps : ℝ}
    (hx1 : ∀ ω, x 1 ω ∈ sparseSet n s ∧ ‖x 1 ω - xStar‖ ≤ eps)
    (hproj : ∀ k ≥ 1, ∀ ω, IsSparseProj s (x k ω - beta k • dTilde k ω) (x (k + 1) ω)) :
    ∀ k ≥ 1, ∀ ω, x k ω ∈ sparseSet n s := by
  intro k hk
  induction hk with
  | refl => intro ω; exact (hx1 ω).1
  | @step m hm ih => intro ω; exact (isSparseProj_iff.mp (hproj m hm ω)).1

/-- Finite sum of integrable real-valued random variables is integrable. -/
theorem integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Linearity of Bochner expectation over finite sums of real-valued random variables. -/
theorem integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Expectation linearity helper for four-term step upper bounds. -/
theorem integral_step_rhs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f1 f2 f3 f4 : Ω → ℝ} (c2 c3 c4 : ℝ)
    (h1 : Integrable f1 μ) (h2 : Integrable f2 μ)
    (h3 : Integrable f3 μ) (h4 : Integrable f4 μ) :
    ∫ ω, (f1 ω + c2 * f2 ω + c3 * f3 ω + c4 * f4 ω) ∂μ =
      ∫ ω, f1 ω ∂μ + c2 * ∫ ω, f2 ω ∂μ + c3 * ∫ ω, f3 ω ∂μ + c4 * ∫ ω, f4 ω ∂μ := by
  have h12 : Integrable (fun ω ↦ f1 ω + c2 * f2 ω) μ := h1.add (h2.const_mul c2)
  have h123 : Integrable (fun ω ↦ f1 ω + c2 * f2 ω + c3 * f3 ω) μ := h12.add (h3.const_mul c3)
  rw [integral_add h123 (h4.const_mul c4), integral_add h12 (h3.const_mul c3),
    integral_add h1 (h2.const_mul c2), integral_const_mul, integral_const_mul, integral_const_mul]

private lemma condExp_coord_mul_eq {n : ℕ} {Ω : Type*} {m m0 : MeasurableSpace Ω}
    {μ : Measure Ω}
    {dTilde dDet v : Ω → EuclideanSpace ℝ (Fin n)}
    (hdTilde_int : Integrable dTilde μ)
    (hv_meas : StronglyMeasurable[m] v)
    (hprod_int : ∀ i : Fin n, Integrable (fun ω ↦ dTilde ω i * v ω i) μ)
    (hcond : μ[dTilde | m] =ᵐ[μ] dDet) (i : Fin n) :
    μ[(fun ω ↦ dTilde ω i) * (fun ω ↦ v ω i) | m] =ᵐ[μ]
      fun ω ↦ dDet ω i * v ω i := by
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
  have hproj_comm : proj ∘ μ[dTilde | m] =ᵐ[μ] μ[proj ∘ dTilde | m] :=
    proj.comp_condExp_comm hdTilde_int
  have hcoord_tilde_int : Integrable (fun ω ↦ dTilde ω i) μ := proj.integrable_comp hdTilde_int
  have hv_coord_meas : StronglyMeasurable[m] (fun ω ↦ v ω i) :=
    proj.continuous.comp_stronglyMeasurable hv_meas
  have hpull : μ[(fun ω ↦ dTilde ω i) * (fun ω ↦ v ω i) | m] =ᵐ[μ]
      μ[fun ω ↦ dTilde ω i | m] * (fun ω ↦ v ω i) :=
    condExp_mul_of_stronglyMeasurable_right hv_coord_meas (hprod_int i) hcoord_tilde_int
  filter_upwards [hpull, hproj_comm, hcond] with ω h1 h2 h3
  have h1' : (μ[(fun ω ↦ dTilde ω i) * (fun ω ↦ v ω i) | m]) ω =
      (μ[fun ω ↦ dTilde ω i | m]) ω * v ω i := h1
  have h2' : (μ[dTilde | m]) ω i = (μ[fun ω ↦ dTilde ω i | m]) ω := h2
  have h3' : (μ[dTilde | m]) ω i = dDet ω i := congr_arg (fun u ↦ u i) h3
  rw [h1', ← h2', h3']

/-- Conditional expectation integrability helper: under $\mu[\tilde{d} \mid m] =^{\text{a.e.}} d$
with $v$ $m$-strongly measurable and coordinate products integrable, $\langle d, v \rangle$ is
integrable. -/
theorem condExp_inner_integrable_det {n : ℕ} {Ω : Type*} {m m0 : MeasurableSpace Ω}
    {μ : Measure Ω}
    {dTilde dDet v : Ω → EuclideanSpace ℝ (Fin n)}
    (hdTilde_int : Integrable dTilde μ)
    (hv_meas : StronglyMeasurable[m] v)
    (hprod_int : ∀ i : Fin n, Integrable (fun ω ↦ dTilde ω i * v ω i) μ)
    (hcond : μ[dTilde | m] =ᵐ[μ] dDet) :
    Integrable (fun ω ↦ ⟪dDet ω, v ω⟫_ℝ) μ := by
  have hprod_det_int : ∀ i : Fin n, Integrable (fun ω ↦ dDet ω i * v ω i) μ := fun i ↦
    (integrable_condExp (μ := μ) (m := m)
      (f := (fun ω ↦ dTilde ω i) * (fun ω ↦ v ω i))).congr
      (condExp_coord_mul_eq (m0 := m0) hdTilde_int hv_meas hprod_int hcond i)
  have heq : (fun ω ↦ ⟪dDet ω, v ω⟫_ℝ) = fun ω ↦ ∑ i : Fin n, dDet ω i * v ω i := by
    ext ω
    simp [PiLp.inner_apply, mul_comm]
  rw [heq]
  exact integrable_finset_sum_fun Finset.univ fun i _ ↦ hprod_det_int i

/-- Conditional expectation unbiasedness helper: if $\mu[\tilde{d} \mid m] =^{\text{a.e.}} d$ for a
sub-$\sigma$-algebra $m \le m_0$ and $v$ is $m$-strongly measurable with coordinate products
integrable, then $\mathbb{E}[\langle \tilde{d}, v \rangle] = \mathbb{E}[\langle d, v \rangle]$. -/
theorem condExp_inner_expectation_eq {n : ℕ} {Ω : Type*} {m m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm : m ≤ m0)
    {dTilde dDet v : Ω → EuclideanSpace ℝ (Fin n)}
    (hdTilde_int : Integrable dTilde μ)
    (hv_meas : StronglyMeasurable[m] v)
    (hprod_int : ∀ i : Fin n, Integrable (fun ω ↦ dTilde ω i * v ω i) μ)
    (hcond : μ[dTilde | m] =ᵐ[μ] dDet) :
    ∫ ω, ⟪dTilde ω, v ω⟫_ℝ ∂μ = ∫ ω, ⟪dDet ω, v ω⟫_ℝ ∂μ := by
  have hprod_det_int : ∀ i : Fin n, Integrable (fun ω ↦ dDet ω i * v ω i) μ := fun i ↦
    (integrable_condExp (μ := μ) (m := m)
      (f := (fun ω ↦ dTilde ω i) * (fun ω ↦ v ω i))).congr
      (condExp_coord_mul_eq (m0 := m0) hdTilde_int hv_meas hprod_int hcond i)
  have hcoord : ∀ i : Fin n, ∫ ω, dTilde ω i * v ω i ∂μ = ∫ ω, dDet ω i * v ω i ∂μ := fun i ↦ by
    calc ∫ ω, dTilde ω i * v ω i ∂μ
        = ∫ ω, (μ[(fun ω ↦ dTilde ω i) * (fun ω ↦ v ω i) | m]) ω ∂μ := (integral_condExp hm).symm
      _ = ∫ ω, dDet ω i * v ω i ∂μ :=
          integral_congr_ae (condExp_coord_mul_eq (m0 := m0) hdTilde_int hv_meas hprod_int hcond i)
  have hsum_tilde : ∫ ω, ⟪dTilde ω, v ω⟫_ℝ ∂μ = ∑ i : Fin n, ∫ ω, dTilde ω i * v ω i ∂μ := by
    have heq : (fun ω ↦ ⟪dTilde ω, v ω⟫_ℝ) = fun ω ↦ ∑ i : Fin n, dTilde ω i * v ω i := by
      ext ω
      simp [PiLp.inner_apply, mul_comm]
    rw [heq, integral_finset_sum_fun Finset.univ fun i _ ↦ hprod_int i]
  have hsum_det : ∫ ω, ⟪dDet ω, v ω⟫_ℝ ∂μ = ∑ i : Fin n, ∫ ω, dDet ω i * v ω i ∂μ := by
    have heq : (fun ω ↦ ⟪dDet ω, v ω⟫_ℝ) = fun ω ↦ ∑ i : Fin n, dDet ω i * v ω i := by
      ext ω
      simp [PiLp.inner_apply, mul_comm]
    rw [heq, integral_finset_sum_fun Finset.univ fun i _ ↦ hprod_det_int i]
  rw [hsum_tilde, hsum_det]
  exact Finset.sum_congr rfl fun i _ ↦ hcoord i

/-! ### 2. $L^2$ Iterate Bounds and Derived Integrability from Filtration Assumptions -/

/-- Inductively derive `MemLp (x k) 2 μ` for all $k \ge 1$ from $L^2$ stochastic subgradients,
measurability along the filtration, and the sparse metric projection property. -/
theorem spsm_iterates_memLp_two {n s : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (m : ℕ → MeasurableSpace Ω) (hm : ∀ k ≥ 1, m k ≤ m0)
    {x dTilde : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {beta : ℕ → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {eps : ℝ}
    (hx1 : ∀ ω, x 1 ω ∈ sparseSet n s ∧ ‖x 1 ω - xStar‖ ≤ eps)
    (hproj : ∀ k ≥ 1, ∀ ω, IsSparseProj s (x k ω - beta k • dTilde k ω) (x (k + 1) ω))
    (hx_meas : ∀ k ≥ 1, StronglyMeasurable[m k] (x k))
    (hd_memLp : ∀ k ≥ 1, MemLp (dTilde k) 2 μ) :
    ∀ k ≥ 1, MemLp (x k) 2 μ := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine MemLp.of_bound ((hx_meas 1 le_rfl).mono (hm 1 le_rfl)).aestronglyMeasurable
      (eps + ‖xStar‖) (Eventually.of_forall fun ω ↦ ?_)
    calc ‖x 1 ω‖ = ‖(x 1 ω - xStar) + xStar‖ := by rw [sub_add_cancel]
      _ ≤ ‖x 1 ω - xStar‖ + ‖xStar‖ := norm_add_le _ _
      _ ≤ eps + ‖xStar‖ := by linarith [(hx1 ω).2]
  | succ k hk ih =>
    have hstep_memLp : MemLp (fun ω ↦ x k ω - beta k • dTilde k ω) 2 μ :=
      ih.sub ((hd_memLp k hk).const_smul (beta k))
    refine hstep_memLp.of_le_mul (c := 2)
      ((hx_meas (k + 1) (by omega)).mono (hm (k + 1) (by omega))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    set z := x k ω - beta k • dTilde k ω
    have h0_le : ‖x (k + 1) ω - z‖ ≤ ‖0 - z‖ :=
      (isSparseProj_iff.mp (hproj k hk ω)).2 0 (zero_mem_sparseSet n s)
    rw [zero_sub, norm_neg] at h0_le
    calc ‖x (k + 1) ω‖ = ‖(x (k + 1) ω - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖x (k + 1) ω - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + ‖z‖ := by linarith
      _ = 2 * ‖z‖ := (two_mul _).symm

/-- Coordinate product integrability `dTilde k ω i * (xStar - x k ω) i` from $L^2$ bounds. -/
theorem spsm_coord_prod_integrable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {xk dTildek : Ω → EuclideanSpace ℝ (Fin n)} (xStar : EuclideanSpace ℝ (Fin n))
    (hxk : MemLp xk 2 μ) (hdk : MemLp dTildek 2 μ) (i : Fin n) :
    Integrable (fun ω ↦ dTildek ω i * (xStar - xk ω) i) μ := by
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
  have hd_coord : MemLp (fun ω ↦ dTildek ω i) 2 μ := proj.comp_memLp' hdk
  have hv_mem : MemLp (fun ω ↦ xStar - xk ω) 2 μ := (memLp_const xStar).sub hxk
  have hv_coord : MemLp (fun ω ↦ (xStar - xk ω) i) 2 μ := proj.comp_memLp' hv_mem
  have : ENNReal.HolderTriple 2 2 1 := ENNReal.HolderConjugate.instTwoTwo
  exact hd_coord.integrable_mul hv_coord

/-- Integrability of `‖x k ω - xStar‖ ^ 2` from `MemLp (x k) 2 μ`. -/
theorem spsm_norm_sq_integrable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {xk : Ω → EuclideanSpace ℝ (Fin n)} (xStar : EuclideanSpace ℝ (Fin n)) (hxk : MemLp xk 2 μ) :
    Integrable (fun ω ↦ ‖xk ω - xStar‖ ^ 2) μ := by
  have hmem : MemLp (fun ω ↦ xk ω - xStar) 2 μ := hxk.sub (memLp_const xStar)
  exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem

/-- Integrability of `⟪dTildek ω, xStar - xk ω⟫_ℝ` from $L^2$ bounds. -/
theorem spsm_inner_tilde_integrable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {xk dTildek : Ω → EuclideanSpace ℝ (Fin n)} (xStar : EuclideanSpace ℝ (Fin n))
    (hxk : MemLp xk 2 μ) (hdk : MemLp dTildek 2 μ) :
    Integrable (fun ω ↦ ⟪dTildek ω, xStar - xk ω⟫_ℝ) μ := by
  have heq : (fun ω ↦ ⟪dTildek ω, xStar - xk ω⟫_ℝ) =
      fun ω ↦ ∑ i : Fin n, dTildek ω i * (xStar - xk ω) i := by
    ext ω
    simp [PiLp.inner_apply, mul_comm]
  rw [heq]
  exact integrable_finset_sum_fun Finset.univ fun i _ ↦
    spsm_coord_prod_integrable xStar hxk hdk i

/-! ### 3. Jensen Suboptimality Inequality -/

private lemma integrable_F_of_convex_combination {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F_tau)
    (xStar : EuclideanSpace ℝ (Fin n))
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hx_meas : ∀ k ≥ 1, AEStronglyMeasurable (x k) μ)
    (hx_sq_int : ∀ k ≥ 1, Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ)
    (hF_x_int : ∀ k ≥ 1, Integrable (fun ω ↦ F_tau (x k ω)) μ)
    {k : ℕ} {w : ℕ → ℝ}
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 k, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Finset.Icc 1 k, w i = 1) :
    Integrable (fun ω ↦ F_tau (∑ i ∈ Finset.Icc 1 k, w i • x i ω)) μ := by
  obtain ⟨d0, hd0⟩ := exists_mem_erealSubdifferential_of_convexOn hF_conv xStar
  have hF_cont : Continuous F_tau := continuousOn_univ.mp (hF_conv.continuousOn isOpen_univ)
  have havg_meas : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ Finset.Icc 1 k, w i • x i ω) μ := by
    refine Finset.aestronglyMeasurable_fun_sum (Finset.Icc 1 k) fun i hi ↦ ?_
    exact (hx_meas i (Finset.mem_Icc.mp hi).1).const_smul (w i)
  have hcomp_meas : AEStronglyMeasurable
      (fun ω ↦ F_tau (∑ i ∈ Finset.Icc 1 k, w i • x i ω)) μ :=
    (hF_cont.measurable.comp_aemeasurable havg_meas.aemeasurable).aestronglyMeasurable
  have hx_norm_int : ∀ i ≥ 1, Integrable (fun ω ↦ ‖x i ω - xStar‖) μ := by
    intro i hi
    have hsub_meas : AEStronglyMeasurable (fun ω ↦ x i ω - xStar) μ :=
      (hx_meas i hi).sub aestronglyMeasurable_const
    exact ((memLp_two_iff_integrable_sq_norm hsub_meas).mpr (hx_sq_int i hi) |>.integrable
      one_le_two).norm
  let g1 : Ω → ℝ := fun ω ↦
    F_tau xStar - ‖d0‖ * ∑ i ∈ Finset.Icc 1 k, w i * ‖x i ω - xStar‖
  let g2 : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.Icc 1 k, w i * F_tau (x i ω)
  have hg1_int : Integrable g1 μ := by
    refine (integrable_const _).sub ((integrable_finset_sum_fun _ fun i hi ↦ ?_).const_mul _)
    exact (hx_norm_int i (Finset.mem_Icc.mp hi).1).const_mul (w i)
  have hg2_int : Integrable g2 μ :=
    integrable_finset_sum_fun _ fun i hi ↦ (hF_x_int i (Finset.mem_Icc.mp hi).1).const_mul (w i)
  refine integrable_of_le_of_le hcomp_meas (Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall fun ω ↦ ?_) hg1_int hg2_int
  · dsimp only [g1]
    have hsub := mem_erealSubdifferential_coe_iff.mp hd0 (∑ i ∈ Finset.Icc 1 k, w i • x i ω)
    have hdiff_eq : (∑ i ∈ Finset.Icc 1 k, w i • x i ω) - xStar =
        ∑ i ∈ Finset.Icc 1 k, w i • (x i ω - xStar) := by
      calc (∑ i ∈ Finset.Icc 1 k, w i • x i ω) - xStar
          = (∑ i ∈ Finset.Icc 1 k, w i • x i ω) - (∑ i ∈ Finset.Icc 1 k, w i) • xStar := by
            rw [hw_sum, one_smul]
        _ = ∑ i ∈ Finset.Icc 1 k, w i • (x i ω - xStar) := by
            rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ (smul_sub (w i) (x i ω) xStar).symm
    have hcs : -⟪d0, (∑ i ∈ Finset.Icc 1 k, w i • x i ω) - xStar⟫_ℝ ≤
        ‖d0‖ * ∑ i ∈ Finset.Icc 1 k, w i * ‖x i ω - xStar‖ := by
      have h1 : -⟪d0, (∑ i ∈ Finset.Icc 1 k, w i • x i ω) - xStar⟫_ℝ ≤
          ‖d0‖ * ‖(∑ i ∈ Finset.Icc 1 k, w i • x i ω) - xStar‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm d0 _)
      have h2 : ‖(∑ i ∈ Finset.Icc 1 k, w i • x i ω) - xStar‖ ≤
          ∑ i ∈ Finset.Icc 1 k, w i * ‖x i ω - xStar‖ := by
        rw [hdiff_eq]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg i hi)]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg d0))
    linarith
  · dsimp only [g2]
    simpa [smul_eq_mul] using
      hF_conv.map_sum_le hw_nonneg hw_sum fun i _ ↦ Set.mem_univ (x i ω)

/-- Jensen suboptimality expectation inequality for convex combinations of SPSM iterates. -/
theorem jensen_subopt_expectation_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F_tau)
    (xStar : EuclideanSpace ℝ (Fin n))
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hx_meas : ∀ k ≥ 1, AEStronglyMeasurable (x k) μ)
    (hx_sq_int : ∀ k ≥ 1, Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ)
    (hF_x_int : ∀ k ≥ 1, Integrable (fun ω ↦ F_tau (x k ω)) μ)
    {k : ℕ} {w : ℕ → ℝ}
    (hw_nonneg : ∀ i ∈ Finset.Icc 1 k, 0 ≤ w i)
    (hw_sum : ∑ i ∈ Finset.Icc 1 k, w i = 1) :
    ∫ ω, (F_tau (∑ i ∈ Finset.Icc 1 k, w i • x i ω) - F_tau xStar) ∂μ ≤
      ∑ i ∈ Finset.Icc 1 k, w i * (∫ ω, F_tau (x i ω) ∂μ - F_tau xStar) := by
  have hF_w_int := integrable_F_of_convex_combination hF_conv xStar hx_meas hx_sq_int
    hF_x_int hw_nonneg hw_sum
  have hpt_j : ∀ ω, F_tau (∑ i ∈ Finset.Icc 1 k, w i • x i ω) - F_tau xStar ≤
      ∑ i ∈ Finset.Icc 1 k, w i * (F_tau (x i ω) - F_tau xStar) := by
    intro ω
    have hj := hF_conv.map_sum_le hw_nonneg hw_sum fun i _ ↦ Set.mem_univ (x i ω)
    simp only [smul_eq_mul] at hj
    have hconst_sum : ∑ i ∈ Finset.Icc 1 k, w i * F_tau xStar = F_tau xStar := by
      rw [← Finset.sum_mul, hw_sum, one_mul]
    calc F_tau (∑ i ∈ Finset.Icc 1 k, w i • x i ω) - F_tau xStar
        ≤ (∑ i ∈ Finset.Icc 1 k, w i * F_tau (x i ω)) -
            ∑ i ∈ Finset.Icc 1 k, w i * F_tau xStar := by linarith
      _ = ∑ i ∈ Finset.Icc 1 k, w i * (F_tau (x i ω) - F_tau xStar) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hrhs_int : Integrable (fun ω ↦
      ∑ i ∈ Finset.Icc 1 k, w i * (F_tau (x i ω) - F_tau xStar)) μ :=
    integrable_finset_sum_fun _ fun i hi ↦
      ((hF_x_int i (Finset.mem_Icc.mp hi).1).sub (integrable_const _)).const_mul _
  calc ∫ ω, (F_tau (∑ i ∈ Finset.Icc 1 k, w i • x i ω) - F_tau xStar) ∂μ
      ≤ ∫ ω, ∑ i ∈ Finset.Icc 1 k, w i * (F_tau (x i ω) - F_tau xStar) ∂μ :=
        integral_mono (hF_w_int.sub (integrable_const _)) hrhs_int hpt_j
    _ = ∑ i ∈ Finset.Icc 1 k, w i * (∫ ω, F_tau (x i ω) ∂μ - F_tau xStar) := by
        rw [integral_finset_sum_fun (f := fun i ω ↦ w i * (F_tau (x i ω) - F_tau xStar)) _
          fun i hi ↦ ((hF_x_int i (Finset.mem_Icc.mp hi).1).sub (integrable_const _)).const_mul _]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [integral_const_mul,
          integral_sub (hF_x_int i (Finset.mem_Icc.mp hi).1) (integrable_const _),
          integral_const]
        simp

/-! ### 4. Theorem 4.4: Constant-Stepsize Convergence of SPSM -/

/-- **Theorem 4.4** (`\label{grad2}`, `main.tex:1121-1133`): Under convex $F_\tau$, an initial
point $x^1 \in S$ satisfying $\|x^1 - x^*\| \le \epsilon$, stochastic subgradients $\tilde{d}^k
\in L^2(\mu)$ unbiased given sub-$\sigma$-algebras $m_k \le m_0$ with $\mathbb{E}[\|\tilde{d}^k\|]
\le M_1$ and $\mathbb{E}[\|\tilde{d}^k\|^2] \le M_2$, and constant stepsize $\beta_k = \beta > 0$,
the ergodic iterate $\bar{x}^k = \frac{1}{k}\sum_{i=1}^k x^i$ satisfies
$\mathbb{E}[F_\tau(\bar{x}^k) - F_\tau(x^*)] \le \frac{\epsilon^2}{2\beta k} +
\frac{1}{2}\beta M_2 + M_1 \|x^*\|$. -/
theorem spsm_const_stepsize_expectation_bound {n s : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (m : ℕ → MeasurableSpace Ω) (hm : ∀ k ≥ 1, m k ≤ m0)
    {F_tau : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F_tau)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {x dTilde : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {dDet : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {beta : ℕ → ℝ} {beta0 eps M_1 M_2 : ℝ}
    (hbeta0 : 0 < beta0)
    (hbeta : ∀ k ≥ 1, beta k = beta0)
    (hdDet_subdiff : ∀ k y,
      dDet k y ∈ Optimization.erealSubdifferential (fun z ↦ (F_tau z : EReal)) y)
    (hx1 : ∀ ω, x 1 ω ∈ sparseSet n s ∧ ‖x 1 ω - xStar‖ ≤ eps)
    (hproj : ∀ k ≥ 1, ∀ ω, IsSparseProj s (x k ω - beta k • dTilde k ω) (x (k + 1) ω))
    (hx_meas : ∀ k ≥ 1, StronglyMeasurable[m k] (x k))
    (hd_memLp : ∀ k ≥ 1, MemLp (dTilde k) 2 μ)
    (hcond : ∀ k ≥ 1, μ[dTilde k | m k] =ᵐ[μ] fun ω ↦ dDet k (x k ω))
    (hM1 : ∀ k ≥ 1, ∫ ω, ‖dTilde k ω‖ ∂μ ≤ M_1)
    (hM2 : ∀ k ≥ 1, ∫ ω, ‖dTilde k ω‖ ^ 2 ∂μ ≤ M_2)
    (hF_x_int : ∀ k ≥ 1, Integrable (fun ω ↦ F_tau (x k ω)) μ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, (F_tau ((1 / (k : ℝ)) • ∑ i ∈ Finset.Icc 1 k, x i ω) - F_tau xStar) ∂μ ≤
      eps ^ 2 / (2 * beta0 * k) + (1 / 2) * beta0 * M_2 + M_1 * ‖xStar‖ := by
  have hx_mem : ∀ i ≥ 1, ∀ ω, x i ω ∈ sparseSet n s :=
    spsm_iterates_mem_sparseSet hx1 hproj
  have hx_aesm : ∀ i ≥ 1, AEStronglyMeasurable (x i) μ := fun i hi ↦
    ((hx_meas i hi).mono (hm i hi)).aestronglyMeasurable
  have hx_memLp : ∀ i ≥ 1, MemLp (x i) 2 μ :=
    spsm_iterates_memLp_two m hm hx1 hproj hx_meas hd_memLp
  have hx_sq_int : ∀ i ≥ 1, Integrable (fun ω ↦ ‖x i ω - xStar‖ ^ 2) μ := fun i hi ↦
    spsm_norm_sq_integrable xStar (hx_memLp i hi)
  have hd_norm_int : ∀ i ≥ 1, Integrable (fun ω ↦ ‖dTilde i ω‖) μ := fun i hi ↦
    ((hd_memLp i hi).integrable one_le_two).norm
  have hd_sq_int : ∀ i ≥ 1, Integrable (fun ω ↦ ‖dTilde i ω‖ ^ 2) μ := fun i hi ↦
    (memLp_two_iff_integrable_sq_norm (hd_memLp i hi).aestronglyMeasurable).mp (hd_memLp i hi)
  have hprod_int : ∀ i ≥ 1, ∀ j : Fin n,
      Integrable (fun ω ↦ dTilde i ω j * (xStar - x i ω) j) μ := fun i hi j ↦
    spsm_coord_prod_integrable xStar (hx_memLp i hi) (hd_memLp i hi) j
  have hinner_tilde_int : ∀ i ≥ 1, Integrable (fun ω ↦ ⟪dTilde i ω, xStar - x i ω⟫_ℝ) μ :=
    fun i hi ↦ spsm_inner_tilde_integrable xStar (hx_memLp i hi) (hd_memLp i hi)
  have hinner_det_int : ∀ i ≥ 1, Integrable (fun ω ↦ ⟪dDet i (x i ω), xStar - x i ω⟫_ℝ) μ :=
    fun i hi ↦ condExp_inner_integrable_det (m0 := m0)
      ((hd_memLp i hi).integrable one_le_two) (stronglyMeasurable_const.sub (hx_meas i hi))
      (hprod_int i hi) (hcond i hi)
  have hunbiased : ∀ i ≥ 1,
      ∫ ω, ⟪dTilde i ω, xStar - x i ω⟫_ℝ ∂μ = ∫ ω, ⟪dDet i (x i ω), xStar - x i ω⟫_ℝ ∂μ :=
    fun i hi ↦ condExp_inner_expectation_eq (hm i hi)
      ((hd_memLp i hi).integrable one_le_two) (stronglyMeasurable_const.sub (hx_meas i hi))
      (hprod_int i hi) (hcond i hi)
  have hstep_exp : ∀ i ≥ 1,
      2 * beta0 * (∫ ω, F_tau (x i ω) ∂μ - F_tau xStar) ≤
        ∫ ω, ‖x i ω - xStar‖ ^ 2 ∂μ - ∫ ω, ‖x (i + 1) ω - xStar‖ ^ 2 ∂μ
          + beta0 ^ 2 * M_2 + 2 * beta0 * ‖xStar‖ * M_1 := by
    intro i hi
    have hpt : ∀ ω, ‖x (i + 1) ω - xStar‖ ^ 2 ≤
        ‖x i ω - xStar‖ ^ 2 + beta0 ^ 2 * ‖dTilde i ω‖ ^ 2
          + 2 * beta0 * ‖xStar‖ * ‖dTilde i ω‖ + 2 * beta0 * ⟪dTilde i ω, xStar - x i ω⟫_ℝ := by
      intro ω
      have hp := hproj i hi ω
      rw [hbeta i hi] at hp
      have h1 := psm_step_le_inner xStar hbeta0.le (hx_mem i hi ω) hp
      linarith
    have hrhs_int : Integrable (fun ω ↦
        ‖x i ω - xStar‖ ^ 2 + beta0 ^ 2 * ‖dTilde i ω‖ ^ 2
          + 2 * beta0 * ‖xStar‖ * ‖dTilde i ω‖ + 2 * beta0 * ⟪dTilde i ω, xStar - x i ω⟫_ℝ) μ :=
      (((hx_sq_int i hi).add ((hd_sq_int i hi).const_mul _)).add
        ((hd_norm_int i hi).const_mul _)).add ((hinner_tilde_int i hi).const_mul _)
    have hint_le : ∫ ω, ‖x (i + 1) ω - xStar‖ ^ 2 ∂μ ≤
        ∫ ω, ‖x i ω - xStar‖ ^ 2 ∂μ + beta0 ^ 2 * ∫ ω, ‖dTilde i ω‖ ^ 2 ∂μ
          + 2 * beta0 * ‖xStar‖ * ∫ ω, ‖dTilde i ω‖ ∂μ
          + 2 * beta0 * ∫ ω, ⟪dTilde i ω, xStar - x i ω⟫_ℝ ∂μ :=
      (integral_mono (hx_sq_int (i + 1) (by omega)) hrhs_int hpt).trans_eq
        (integral_step_rhs (beta0 ^ 2) (2 * beta0 * ‖xStar‖) (2 * beta0)
          (hx_sq_int i hi) (hd_sq_int i hi) (hd_norm_int i hi) (hinner_tilde_int i hi))
    have hsub_exp : ∫ ω, ⟪dTilde i ω, xStar - x i ω⟫_ℝ ∂μ ≤
        F_tau xStar - ∫ ω, F_tau (x i ω) ∂μ := by
      rw [hunbiased i hi]
      have hsub_pt : ∀ ω, ⟪dDet i (x i ω), xStar - x i ω⟫_ℝ ≤ F_tau xStar - F_tau (x i ω) := by
        intro ω
        have hs := mem_erealSubdifferential_coe_iff.mp (hdDet_subdiff i (x i ω)) xStar
        linarith
      calc ∫ ω, ⟪dDet i (x i ω), xStar - x i ω⟫_ℝ ∂μ
          ≤ ∫ ω, (F_tau xStar - F_tau (x i ω)) ∂μ :=
            integral_mono (hinner_det_int i hi) ((integrable_const _).sub (hF_x_int i hi)) hsub_pt
        _ = F_tau xStar - ∫ ω, F_tau (x i ω) ∂μ := by
            rw [integral_sub (integrable_const _) (hF_x_int i hi), integral_const]
            simp
    have hM1_mul : 2 * beta0 * ‖xStar‖ * ∫ ω, ‖dTilde i ω‖ ∂μ ≤ 2 * beta0 * ‖xStar‖ * M_1 :=
      mul_le_mul_of_nonneg_left (hM1 i hi) (by positivity)
    have hM2_mul : beta0 ^ 2 * ∫ ω, ‖dTilde i ω‖ ^ 2 ∂μ ≤ beta0 ^ 2 * M_2 :=
      mul_le_mul_of_nonneg_left (hM2 i hi) (sq_nonneg beta0)
    have hsub_mul : 2 * beta0 * ∫ ω, ⟪dTilde i ω, xStar - x i ω⟫_ℝ ∂μ ≤
        2 * beta0 * (F_tau xStar - ∫ ω, F_tau (x i ω) ∂μ) :=
      mul_le_mul_of_nonneg_left hsub_exp (by positivity)
    linarith
  have hsum :
      2 * beta0 * ∑ i ∈ Finset.Icc 1 k, (∫ ω, F_tau (x i ω) ∂μ - F_tau xStar) ≤
        eps ^ 2 + (k : ℝ) * (beta0 ^ 2 * M_2 + 2 * beta0 * ‖xStar‖ * M_1) := by
    have hsum1 :
        ∑ i ∈ Finset.Icc 1 k, 2 * beta0 * (∫ ω, F_tau (x i ω) ∂μ - F_tau xStar) ≤
          ∑ i ∈ Finset.Icc 1 k,
            (∫ ω, ‖x i ω - xStar‖ ^ 2 ∂μ - ∫ ω, ‖x (i + 1) ω - xStar‖ ^ 2 ∂μ
              + (beta0 ^ 2 * M_2 + 2 * beta0 * ‖xStar‖ * M_1)) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      linarith [hstep_exp i (Finset.mem_Icc.mp hi).1]
    rw [← Finset.mul_sum] at hsum1
    rw [Finset.sum_add_distrib,
      sum_Icc_sub_succ (fun i ↦ ∫ ω, ‖x i ω - xStar‖ ^ 2 ∂μ) hk,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum1
    have hx1_sq : ∫ ω, ‖x 1 ω - xStar‖ ^ 2 ∂μ ≤ eps ^ 2 := by
      calc ∫ ω, ‖x 1 ω - xStar‖ ^ 2 ∂μ
          ≤ ∫ _ : Ω, eps ^ 2 ∂μ := by
            refine integral_mono (hx_sq_int 1 le_rfl) (integrable_const _) fun ω ↦ ?_
            exact pow_le_pow_left₀ (norm_nonneg _) (hx1 ω).2 2
        _ = eps ^ 2 := by rw [integral_const]; simp
    have hxk1_nonneg : 0 ≤ ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ :=
      integral_nonneg fun ω ↦ sq_nonneg _
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let w : ℕ → ℝ := fun _ ↦ 1 / (k : ℝ)
  have hw_nonneg : ∀ i ∈ Finset.Icc 1 k, 0 ≤ w i := fun _ _ ↦ by positivity
  have hw_sum : ∑ i ∈ Finset.Icc 1 k, w i = 1 := by
    simp only [w, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, one_div]
    exact mul_inv_cancel₀ hk_pos.ne'
  have havg_eq : ∀ ω, (1 / (k : ℝ)) • ∑ i ∈ Finset.Icc 1 k, x i ω =
      ∑ i ∈ Finset.Icc 1 k, w i • x i ω := fun ω ↦ Finset.smul_sum
  have hjensen :
      ∫ ω, (F_tau ((1 / (k : ℝ)) • ∑ i ∈ Finset.Icc 1 k, x i ω) - F_tau xStar) ∂μ ≤
        (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k, (∫ ω, F_tau (x i ω) ∂μ - F_tau xStar) := by
    simpa only [havg_eq, w, ← Finset.mul_sum] using
      jensen_subopt_expectation_le hF_conv xStar hx_aesm hx_sq_int hF_x_int hw_nonneg hw_sum
  have hdiv :
      (1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k, (∫ ω, F_tau (x i ω) ∂μ - F_tau xStar) ≤
        (eps ^ 2 + (k : ℝ) * (beta0 ^ 2 * M_2 + 2 * beta0 * ‖xStar‖ * M_1)) /
          (2 * beta0 * (k : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hcoeff : ((1 / (k : ℝ)) * ∑ i ∈ Finset.Icc 1 k, (∫ ω, F_tau (x i ω) ∂μ - F_tau xStar)) *
        (2 * beta0 * (k : ℝ)) =
        2 * beta0 * ∑ i ∈ Finset.Icc 1 k, (∫ ω, F_tau (x i ω) ∂μ - F_tau xStar) := by
      field_simp
    linarith
  have halg :
      (eps ^ 2 + (k : ℝ) * (beta0 ^ 2 * M_2 + 2 * beta0 * ‖xStar‖ * M_1)) /
          (2 * beta0 * (k : ℝ)) =
        eps ^ 2 / (2 * beta0 * k) + (1 / 2) * beta0 * M_2 + M_1 * ‖xStar‖ := by
    field_simp
    ring
  exact hjensen.trans (hdiv.trans_eq halg)

end Papers.arxiv_2605_16687
