module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Moujaes, Dmitri Kuzmin, and
   Christian Bäumer, "Realizability-preserving finite element discretizations of the M_1 model
   for dose calculation in proton therapy", arXiv:2603.10632,
   https://arxiv.org/abs/2603.10632. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2603_10632.IntervalHatBasis

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Multidimensional Tensor-Product `Q¹` Box Mesh and Benchmark Witnesses

Tensor-product multilinear (`Q¹`) finite element basis functions and gradients on `d`-dimensional
Cartesian box domains `∏ k, [a_k, b_k] ⊂ EuclideanSpace ℝ (Fin d)`, instantiation of
`IsConformingLagrangeBasis`, stencil adjacency characterization, strict positivity of off-diagonal
GLF graph viscosities, and concrete 1D, 2D, and 3D benchmark mesh witnesses.

## Main declarations

* `d`-dimensional `Q¹` box-mesh instantiation: `Q1MultiIndex`, `q1NumNodes`, `q1IndexEquiv`,
  `q1BoxDomain`, `q1Nodes`, `q1Basis`, `q1Grad`, `isConformingLagrangeBasis_q1`,
  `mem_nodeStencil_q1Basis_iff`, `puncturedStencil_q1Basis_nonempty`, `graphViscosity_q1Basis_pos`,
  `posDef_massMatrix_q1`.
* Concrete 1D/2D/3D benchmark witnesses: `exists_p1_benchmark_witness`,
  `exists_q1_2d_benchmark_witness`, `exists_q1_3d_benchmark_witness`.

## Source correspondence

* `M1Dose_MCL.tex` (`\label{sec:highorder}` and Section 4.1–4.3
  1D, 2D, and 3D Cartesian box-mesh discretizations, lines 372–446 and 775–914 of
  `arXiv:2603.10632`).

## Formalization Notes

None.
-/

public section

noncomputable section

open FiniteElement MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2603_10632

/-! ### 1. Multidimensional Box Integration & `Q¹` Definitions -/

section ConcreteQ1

/-- Multi-index type `(k : Fin d) → Fin (M k + 2)` of tensor-product `Q¹` vertices. -/
abbrev Q1MultiIndex {d : ℕ} (M : Fin d → ℕ) : Type := (k : Fin d) → Fin (M k + 2)

/-- Total number of nodes `∏ k, (M k + 2)` of a `d`-dimensional `Q¹` mesh. -/
@[expose] def q1NumNodes {d : ℕ} (M : Fin d → ℕ) : ℕ := Fintype.card (Q1MultiIndex M)

theorem q1NumNodes_def {d : ℕ} (M : Fin d → ℕ) :
    q1NumNodes M = Fintype.card (Q1MultiIndex M) := by rfl

theorem q1NumNodes_eq_prod {d : ℕ} (M : Fin d → ℕ) :
    q1NumNodes M = ∏ k : Fin d, (M k + 2) := by rw [q1NumNodes_def, Fintype.card_pi]; simp

/-- Canonical bijection between multi-indices `Q1MultiIndex M` and `Fin (q1NumNodes M)`. -/
def q1IndexEquiv {d : ℕ} (M : Fin d → ℕ) : Q1MultiIndex M ≃ Fin (q1NumNodes M) :=
  Fintype.equivFin (Q1MultiIndex M)

/-- `d`-dimensional Cartesian box domain `{x | ∀ k, a k ≤ x k ∧ x k ≤ b k}`. -/
def q1BoxDomain {d : ℕ} (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k, a k ≤ x k ∧ x k ≤ b k}

theorem q1BoxDomain_def {d : ℕ} (a b : Fin d → ℝ) :
    q1BoxDomain a b = {x | ∀ k, a k ≤ x k ∧ x k ≤ b k} := by rfl

@[simp, grind =]
theorem mem_q1BoxDomain_iff {d : ℕ} {a b : Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ q1BoxDomain a b ↔ ∀ k, a k ≤ x k ∧ x k ≤ b k := by rfl

/-- Vertex coordinates of node `i : Fin (q1NumNodes M)` in `EuclideanSpace ℝ (Fin d)`. -/
def q1Nodes {d : ℕ} {M : Fin d → ℕ} (y : (k : Fin d) → Fin (M k + 2) → ℝ)
    (i : Fin (q1NumNodes M)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ y k ((q1IndexEquiv M).symm i k)

theorem q1Nodes_def {d : ℕ} {M : Fin d → ℕ} (y : (k : Fin d) → Fin (M k + 2) → ℝ)
    (i : Fin (q1NumNodes M)) :
    q1Nodes y i = WithLp.toLp 2 fun k ↦ y k ((q1IndexEquiv M).symm i k) := by rfl

@[simp, grind =]
theorem q1Nodes_q1IndexEquiv {d : ℕ} {M : Fin d → ℕ}
    (y : (k : Fin d) → Fin (M k + 2) → ℝ) (α : Q1MultiIndex M) (k : Fin d) :
    q1Nodes y (q1IndexEquiv M α) k = y k (α k) := by simp [q1Nodes_def]

/-- Tensor-product `Q¹` multilinear basis function `∏ k, clampedHatBasis (y k) (α k) (x k)`. -/
def q1Basis {d : ℕ} {M : Fin d → ℕ} (y : (k : Fin d) → Fin (M k + 2) → ℝ)
    (i : Fin (q1NumNodes M)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ k : Fin d, clampedHatBasis (y k) ((q1IndexEquiv M).symm i k) (x k)

theorem q1Basis_def {d : ℕ} {M : Fin d → ℕ} (y : (k : Fin d) → Fin (M k + 2) → ℝ)
    (i : Fin (q1NumNodes M)) (x : EuclideanSpace ℝ (Fin d)) :
    q1Basis y i x = ∏ k : Fin d, clampedHatBasis (y k) ((q1IndexEquiv M).symm i k) (x k) := by
  rfl

@[simp, grind =]
theorem q1Basis_q1IndexEquiv {d : ℕ} {M : Fin d → ℕ}
    (y : (k : Fin d) → Fin (M k + 2) → ℝ) (α : Q1MultiIndex M)
    (x : EuclideanSpace ℝ (Fin d)) :
    q1Basis y (q1IndexEquiv M α) x = ∏ k : Fin d, clampedHatBasis (y k) (α k) (x k) := by
  simp [q1Basis_def]

/-- Weak/a.e. spatial gradient of `q1Basis y i` via the product rule across coordinates. -/
def q1Grad {d : ℕ} {M : Fin d → ℕ} (y : (k : Fin d) → Fin (M k + 2) → ℝ)
    (i : Fin (q1NumNodes M)) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k : Fin d ↦
    clampedHatDeriv (y k) ((q1IndexEquiv M).symm i k) (x k) *
      ∏ l ∈ Finset.univ.erase k, clampedHatBasis (y l) ((q1IndexEquiv M).symm i l) (x l)

theorem q1Grad_def {d : ℕ} {M : Fin d → ℕ} (y : (k : Fin d) → Fin (M k + 2) → ℝ)
    (i : Fin (q1NumNodes M)) (x : EuclideanSpace ℝ (Fin d)) :
    q1Grad y i x = WithLp.toLp 2 fun k : Fin d ↦
      clampedHatDeriv (y k) ((q1IndexEquiv M).symm i k) (x k) *
        ∏ l ∈ Finset.univ.erase k, clampedHatBasis (y l) ((q1IndexEquiv M).symm i l) (x l) := by
  rfl

@[simp, grind =]
theorem q1Grad_q1IndexEquiv {d : ℕ} {M : Fin d → ℕ}
    (y : (k : Fin d) → Fin (M k + 2) → ℝ) (α : Q1MultiIndex M)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    q1Grad y (q1IndexEquiv M α) x k =
      clampedHatDeriv (y k) (α k) (x k) *
        ∏ l ∈ Finset.univ.erase k, clampedHatBasis (y l) (α l) (x l) := by
  simp [q1Grad_def]

private lemma measurableSet_q1BoxDomain {d : ℕ} (a b : Fin d → ℝ) :
    MeasurableSet (q1BoxDomain a b) := by
  have heq : q1BoxDomain a b =
      ⋂ k : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) ⁻¹' Set.Icc (a k) (b k) := by
    ext x; simp [mem_q1BoxDomain_iff, Set.mem_Icc]
  rw [heq]
  exact MeasurableSet.iInter fun k ↦
    measurableSet_Icc.preimage (EuclideanSpace.proj k).continuous.measurable

private lemma isCompact_q1BoxDomain {d : ℕ} (a b : Fin d → ℝ) : IsCompact (q1BoxDomain a b) := by
  let e : (Fin d → ℝ) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toHomeomorph
  have heq : q1BoxDomain a b = e '' (Set.univ.pi fun k : Fin d ↦ Set.Icc (a k) (b k)) := by
    ext x
    simp only [mem_q1BoxDomain_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      true_implies]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨f, hf, hfx⟩ ↦ hfx ▸ hf⟩
  rw [heq]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.continuous

private lemma setIntegral_q1BoxDomain_prod {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ k, a k ≤ b k) (f : (k : Fin d) → ℝ → ℝ) :
    (∫ x in q1BoxDomain a b, ∏ k : Fin d, f k (x k)) = ∏ k : Fin d, ∫ t in a k..b k, f k t := by
  let e : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hpre : WithLp.toLp 2 ⁻¹' q1BoxDomain a b =
      Set.univ.pi fun k : Fin d ↦ Set.Icc (a k) (b k) := by
    ext y; simp [mem_q1BoxDomain_iff, Pi.le_def, forall_and]
  have heq := ((PiLp.volume_preserving_toLp (Fin d)).setIntegral_preimage_emb e.measurableEmbedding
    (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ k : Fin d, f k (x k)) (q1BoxDomain a b)).symm
  rw [hpre] at heq
  have hprod : (∫ y in Set.univ.pi fun k : Fin d ↦ Set.Icc (a k) (b k), ∏ k : Fin d, f k (y k)) =
      ∏ k : Fin d, ∫ t in a k..b k, f k t := by
    rw [← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
    have hind : (fun y : Fin d → ℝ ↦
        (Set.univ.pi fun k ↦ Set.Icc (a k) (b k)).indicator (fun y ↦ ∏ k, f k (y k)) y) =
        fun y : Fin d → ℝ ↦ ∏ k : Fin d, (Set.Icc (a k) (b k)).indicator (f k) (y k) := by
      ext y
      by_cases hy : y ∈ Set.univ.pi fun k ↦ Set.Icc (a k) (b k)
      · rw [Set.indicator_of_mem hy]
        exact Finset.prod_congr rfl fun k _ ↦
          (Set.indicator_of_mem (hy k (Set.mem_univ k)) (f k)).symm
      · rw [Set.indicator_of_notMem hy]
        simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hy
        obtain ⟨k₀, hk₀⟩ := hy
        exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (Set.indicator_of_notMem hk₀ (f k₀))).symm
    rw [hind, integral_fin_nat_prod_volume_eq_prod]
    exact Finset.prod_congr rfl fun k _ ↦ by
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (hab k)]
  calc (∫ x in q1BoxDomain a b, ∏ k : Fin d, f k (x k))
      = ∫ y in Set.univ.pi fun k : Fin d ↦ Set.Icc (a k) (b k), ∏ k : Fin d, f k (y k) := by
        simpa using heq
    _ = ∏ k : Fin d, ∫ t in a k..b k, f k t := hprod

private lemma continuous_q1Basis {d : ℕ} {M : Fin d → ℕ} {a b : Fin d → ℝ}
    {y : (k : Fin d) → Fin (M k + 2) → ℝ}
    (hy : ∀ k, Order.IsStrictIntervalSubdivision (y k) (a k) (b k)) (i : Fin (q1NumNodes M)) :
    Continuous (q1Basis y i) := by
  rw [show q1Basis y i = fun x ↦
      ∏ k : Fin d, clampedHatBasis (y k) ((q1IndexEquiv M).symm i k) (x k) from
    funext (q1Basis_def y i)]
  exact continuous_finsetProd _ fun k _ ↦
    (continuous_clampedHatBasis (hy k) _).comp (EuclideanSpace.proj k).continuous

/-- Every `d`-dimensional tensor-product `Q¹` mesh on strict coordinate subdivisions
forms a `IsConformingLagrangeBasis`. -/
theorem isConformingLagrangeBasis_q1 {d : ℕ} {M : Fin d → ℕ} {a b : Fin d → ℝ}
    {y : (k : Fin d) → Fin (M k + 2) → ℝ}
    (hy : ∀ k, Order.IsStrictIntervalSubdivision (y k) (a k) (b k)) :
    IsConformingLagrangeBasis (q1BoxDomain a b) (q1Nodes y) (q1Basis y) (q1Grad y) where
  measurableSet_domain := measurableSet_q1BoxDomain a b
  nodes_mem i k := by
    simpa [q1Nodes_def] using (hy k).isIntervalSubdivision.mem_Icc ((q1IndexEquiv M).symm i k)
  continuous_basis i := continuous_q1Basis hy i
  nodal_kronecker i j := by
    rw [q1Basis_def, q1Nodes_def]
    change (∏ k : Fin d, clampedHatBasis (y k) ((q1IndexEquiv M).symm i k)
      (y k ((q1IndexEquiv M).symm j k))) = if i = j then 1 else 0
    simp_rw [clampedHatBasis_knot (hy _).strictMono]
    by_cases hij : i = j
    · subst hij; simp
    · have hk : ∃ k : Fin d, (q1IndexEquiv M).symm i k ≠ (q1IndexEquiv M).symm j k := by
        by_contra hnot; push Not at hnot
        exact hij ((q1IndexEquiv M).symm.injective (funext hnot))
      obtain ⟨k₀, hk₀⟩ := hk
      rw [ite_eq_right hij]; exact Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right hk₀)
  basis_nonneg i x _ :=
    Finset.prod_nonneg fun k _ ↦ clampedHatBasis_nonneg (hy k).strictMono _ (x k)
  partition_of_unity x hx := by
    calc ∑ j : Fin (q1NumNodes M), q1Basis y j x
        = ∑ α : Q1MultiIndex M, ∏ k : Fin d, clampedHatBasis (y k) (α k) (x k) :=
          Fintype.sum_equiv (q1IndexEquiv M).symm _ _ fun j ↦ by simp [q1Basis_def]
      _ = ∏ k : Fin d, ∑ m : Fin (M k + 2), clampedHatBasis (y k) m (x k) :=
          (Fintype.prod_sum fun k m ↦ clampedHatBasis (y k) m (x k)).symm
      _ = 1 := by
          rw [Finset.prod_congr rfl fun k _ ↦ sum_clampedHatBasis_eq_one (hy k) (hx k),
            Finset.prod_const_one]
  integrableOn_basis i :=
    (continuous_q1Basis hy i).continuousOn.integrableOn_compact (isCompact_q1BoxDomain a b)
  integral_basis_pos i := by
    rw [show (fun x ↦ q1Basis y i x) = fun x ↦
        ∏ k : Fin d, clampedHatBasis (y k) ((q1IndexEquiv M).symm i k) (x k) from
      funext (q1Basis_def y i),
      setIntegral_q1BoxDomain_prod (fun k ↦ (hy k).isIntervalSubdivision.le)]
    exact Finset.prod_pos fun k _ ↦ integral_globalHatBasis_pos (hy k) _
  integrableOn_mul_grad i j := by
    let β := (q1IndexEquiv M).symm j
    let Ck : Fin d → ℝ := fun k ↦ ∑ e : Fin (M k + 1), |y k e.succ - y k e.castSucc|⁻¹
    have hmeas_coord : ∀ k : Fin d, Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
        q1Basis y i x * (q1Grad y j x k) := fun k ↦ by
      have hg : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
          clampedHatDeriv (y k) (β k) (x k) *
            ∏ l ∈ Finset.univ.erase k, clampedHatBasis (y l) (β l) (x l) :=
        ((measurable_clampedHatDeriv (y k) (β k)).comp
          (EuclideanSpace.proj k).continuous.measurable).mul
          (Finset.measurable_prod _ fun l _ ↦ ((continuous_clampedHatBasis (hy l) (β l)).comp
            (EuclideanSpace.proj l).continuous).measurable)
      exact (continuous_q1Basis hy i).measurable.mul (by simpa [q1Grad_def, β] using hg)
    have hmeas : AEStronglyMeasurable (fun x ↦ q1Basis y i x • q1Grad y j x)
        (volume.restrict (q1BoxDomain a b)) := by
      rw [show (fun x ↦ q1Basis y i x • q1Grad y j x) = fun x ↦
          WithLp.toLp 2 fun k : Fin d ↦ q1Basis y i x * (q1Grad y j x k) from by ext x k; simp]
      exact ((PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr hmeas_coord)).aestronglyMeasurable
    refine IntegrableOn.of_bound (isCompact_q1BoxDomain a b).measure_lt_top hmeas
      (Real.sqrt (∑ k : Fin d, (Ck k) ^ 2)) (ae_restrict_of_forall_mem
      (measurableSet_q1BoxDomain a b) fun x _ ↦ ?_)
    have hphi_nn : 0 ≤ q1Basis y i x :=
      Finset.prod_nonneg fun k _ ↦ clampedHatBasis_nonneg (hy k).strictMono _ (x k)
    have hphi_le : q1Basis y i x ≤ 1 := Finset.prod_le_one₀
      (fun k _ ↦ clampedHatBasis_nonneg (hy k).strictMono _ (x k))
      fun k _ ↦ clampedHatBasis_le_one (hy k).strictMono _ (x k)
    have hgrad_le : ‖q1Grad y j x‖ ≤ Real.sqrt (∑ k : Fin d, (Ck k) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [← sq_abs ((q1Grad y j x).ofLp k)]
      have hcoord_le : |q1Grad y j x k| ≤ Ck k := by
        rw [q1Grad_def]; dsimp only [PiLp.toLp_apply]; rw [abs_mul]
        have hprod_nn : 0 ≤ ∏ l ∈ Finset.univ.erase k, clampedHatBasis (y l) (β l) (x l) :=
          Finset.prod_nonneg fun l _ ↦ clampedHatBasis_nonneg (hy l).strictMono _ (x l)
        have hprod_le : ∏ l ∈ Finset.univ.erase k, clampedHatBasis (y l) (β l) (x l) ≤ 1 :=
          Finset.prod_le_one₀ (fun l _ ↦ clampedHatBasis_nonneg (hy l).strictMono _ (x l))
            fun l _ ↦ clampedHatBasis_le_one (hy l).strictMono _ (x l)
        rw [abs_of_nonneg hprod_nn]
        simpa only [mul_one] using mul_le_mul (abs_clampedHatDeriv_le (y k) (β k) (x k))
          hprod_le hprod_nn (Finset.sum_nonneg fun e _ ↦ inv_nonneg.mpr (abs_nonneg _))
      exact sq_le_sq' (by linarith [abs_nonneg (q1Grad y j x k), hcoord_le]) hcoord_le
    rw [norm_smul, Real.norm_of_nonneg hphi_nn]
    simpa only [one_mul] using mul_le_mul hphi_le hgrad_le (norm_nonneg _) zero_le_one
  sum_grad_ae_zero := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    ext k; rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply]
    let F : (l : Fin d) → Fin (M l + 2) → ℝ := fun l m ↦
      if l = k then clampedHatDeriv (y l) m (x l) else clampedHatBasis (y l) m (x l)
    have hprod_eq (α : Q1MultiIndex M) :
        q1Grad y (q1IndexEquiv M α) x k = ∏ l : Fin d, F l (α l) := by
      rw [q1Grad_q1IndexEquiv, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      exact congrArg₂ (· * ·) (by simp [F])
        (Finset.prod_congr rfl fun l hl ↦ by simp [F, Finset.ne_of_mem_erase hl])
    calc ∑ i : Fin (q1NumNodes M), q1Grad y i x k
        = ∑ α : Q1MultiIndex M, ∏ l : Fin d, F l (α l) :=
          Fintype.sum_equiv (q1IndexEquiv M).symm _ _ fun j ↦ by
            rw [← hprod_eq ((q1IndexEquiv M).symm j), (q1IndexEquiv M).apply_symm_apply]
      _ = ∏ l : Fin d, ∑ m : Fin (M l + 2), F l m := (Fintype.prod_sum F).symm
      _ = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (by simp [F, sum_clampedHatDeriv_eq_zero])
  grad_zero_ae_outside_support j := by
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [q1Basis_def, Finset.prod_eq_zero_iff] at hx
    obtain ⟨l₀, _, hl₀⟩ := hx
    ext k; rw [q1Grad_def, PiLp.toLp_apply, PiLp.zero_apply]
    by_cases hlk : l₀ = k
    · subst hlk; rw [clampedHatDeriv_eq_zero_of_basis_eq_zero (hy l₀).strictMono _ hl₀, zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ _⟩) hl₀, mul_zero]

/-- Characterization of the `Q¹` node stencil in multi-index coordinates:
`β ∈ \mathcal{N}_α ↔ ∀ k, |α k - β k| ≤ 1`. -/
theorem mem_nodeStencil_q1Basis_iff {d : ℕ} {M : Fin d → ℕ}
    {y : (k : Fin d) → Fin (M k + 2) → ℝ} (hy : ∀ k, StrictMono (y k))
    (α β : Q1MultiIndex M) :
    q1IndexEquiv M β ∈ nodeStencil (q1Basis y) (q1IndexEquiv M α) ↔
      ∀ k : Fin d, (α k).val ≤ (β k).val + 1 ∧ (β k).val ≤ (α k).val + 1 := by
  rw [mem_nodeStencil_iff]
  constructor
  · rintro ⟨x, hxβ, hxα⟩ k
    rw [Function.mem_support, q1Basis_q1IndexEquiv] at hxβ hxα
    exact (support_inter_clampedHatBasis_iff (hy k) (α k) (β k)).mp ⟨x k,
      fun hz ↦ hxβ (Finset.prod_eq_zero (Finset.mem_univ k) hz),
      fun hz ↦ hxα (Finset.prod_eq_zero (Finset.mem_univ k) hz)⟩
  · intro hadj
    choose t htb hta using fun k : Fin d ↦
      (support_inter_clampedHatBasis_iff (hy k) (α k) (β k)).mpr (hadj k)
    refine ⟨WithLp.toLp 2 t, ?_, ?_⟩
    · rw [Function.mem_support, q1Basis_q1IndexEquiv]
      exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ by simpa using htb k
    · rw [Function.mem_support, q1Basis_q1IndexEquiv]
      exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ by simpa using hta k

/-- In dimension `1 ≤ d`, every node in a `Q¹` mesh has a nonempty punctured stencil. -/
theorem puncturedStencil_q1Basis_nonempty {d : ℕ} (hd : 1 ≤ d) {M : Fin d → ℕ}
    {y : (k : Fin d) → Fin (M k + 2) → ℝ} (hy : ∀ k, StrictMono (y k))
    (i : Fin (q1NumNodes M)) : (puncturedStencil (q1Basis y) i).Nonempty := by
  classical
  let α : Q1MultiIndex M := (q1IndexEquiv M).symm i; let k₀ : Fin d := ⟨0, hd⟩
  have hi_eq : i = q1IndexEquiv M α := ((q1IndexEquiv M).apply_symm_apply i).symm
  have step (n₀ : Fin (M k₀ + 2)) (hne : n₀ ≠ α k₀)
      (hadj : (α k₀).val ≤ n₀.val + 1 ∧ n₀.val ≤ (α k₀).val + 1) :
      (puncturedStencil (q1Basis y) i).Nonempty := by
    let β : Q1MultiIndex M := Function.update α k₀ n₀
    have hβα : β ≠ α := fun h ↦ hne (by simpa [β] using congrFun h k₀)
    refine ⟨q1IndexEquiv M β, ?_⟩
    rw [mem_puncturedStencil_iff, hi_eq, mem_nodeStencil_q1Basis_iff hy]
    refine ⟨fun h ↦ hβα ((q1IndexEquiv M).injective h), fun k ↦ ?_⟩
    by_cases hk : k = k₀
    · subst hk; simpa [β] using hadj
    · simp [β, Function.update_of_ne hk]
  by_cases h0 : (α k₀).val = 0
  · exact step ⟨1, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
      ⟨by omega, by simp [h0]⟩
  · exact step ⟨(α k₀).val - 1, by omega⟩
      (fun h ↦ by have := congrArg Fin.val h; simp at this; omega) ⟨by simp; omega, by simp; omega⟩

/-- Strict off-diagonal GLF graph viscosity positivity on `d`-dimensional `Q¹` meshes: for every
`j ∈ \mathcal{N}_i^*`, `0 < graphViscosity 1 (q1BoxDomain a b) (q1Basis y) (q1Grad y) i j`. -/
theorem graphViscosity_q1Basis_pos {d : ℕ} {M : Fin d → ℕ} {a b : Fin d → ℝ}
    {y : (k : Fin d) → Fin (M k + 2) → ℝ}
    (hy : ∀ k, Order.IsStrictIntervalSubdivision (y k) (a k) (b k))
    (i : Fin (q1NumNodes M)) {j : Fin (q1NumNodes M)}
    (hj : j ∈ puncturedStencil (q1Basis y) i) :
    0 < graphViscosity 1 (q1BoxDomain a b) (q1Basis y) (q1Grad y) i j := by
  have hBasis := isConformingLagrangeBasis_q1 hy
  let α := (q1IndexEquiv M).symm i; let β := (q1IndexEquiv M).symm j
  have hi_eq : i = q1IndexEquiv M α := ((q1IndexEquiv M).apply_symm_apply i).symm
  have hj_eq : j = q1IndexEquiv M β := ((q1IndexEquiv M).apply_symm_apply j).symm
  have hmem_punc := hj
  rw [mem_puncturedStencil_iff, hi_eq, hj_eq,
    mem_nodeStencil_q1Basis_iff (fun k ↦ (hy k).strictMono)] at hj
  rcases hj with ⟨hji_ne, hadj⟩
  have hexk : ∃ k₀ : Fin d, α k₀ ≠ β k₀ := by
    by_contra hnot; push Not at hnot
    exact hji_ne (congrArg (q1IndexEquiv M) (funext fun k ↦ (hnot k).symm))
  obtain ⟨k₀, hk₀⟩ := hexk
  rw [graphViscosity_of_mem_puncturedStencil 1 (q1BoxDomain a b) (q1Basis y) (q1Grad y) hmem_punc,
    one_mul]
  have hcomp : (convectionMatrix (q1BoxDomain a b) (q1Basis y) (q1Grad y) i j) k₀ =
      (∫ t in a k₀..b k₀, globalHatBasis (y k₀) (α k₀) t * clampedHatDeriv (y k₀) (β k₀) t) *
        ∏ l ∈ Finset.univ.erase k₀,
          ∫ t in a l..b l, globalHatBasis (y l) (α l) t * globalHatBasis (y l) (β l) t := by
    rw [convectionMatrix_def]
    have hL := (EuclideanSpace.proj (𝕜 := ℝ) k₀).integral_comp_comm
      (hBasis.integrableOn_mul_grad i j)
    change (∫ x in q1BoxDomain a b, (q1Basis y i x • q1Grad y j x) k₀) = _ at hL
    let G : (l : Fin d) → ℝ → ℝ := fun l t ↦
      if l = k₀ then clampedHatBasis (y l) (α l) t * clampedHatDeriv (y l) (β l) t
      else clampedHatBasis (y l) (α l) t * clampedHatBasis (y l) (β l) t
    have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (q1Basis y i x • q1Grad y j x) k₀) =
        fun x ↦ ∏ l : Fin d, G l (x l) := by
      ext x
      rw [PiLp.smul_apply, smul_eq_mul, hi_eq, hj_eq, q1Basis_q1IndexEquiv, q1Grad_q1IndexEquiv,
        ← Finset.mul_prod_erase Finset.univ (fun l ↦ clampedHatBasis (y l) (α l) (x l))
          (Finset.mem_univ k₀),
        ← Finset.mul_prod_erase Finset.univ (fun l ↦ G l (x l)) (Finset.mem_univ k₀)]
      have hG_prod : ∏ l ∈ Finset.univ.erase k₀, G l (x l) =
          (∏ l ∈ Finset.univ.erase k₀, clampedHatBasis (y l) (α l) (x l)) *
          (∏ l ∈ Finset.univ.erase k₀, clampedHatBasis (y l) (β l) (x l)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun l hl ↦ by simp [G, Finset.ne_of_mem_erase hl]
      rw [show G k₀ (x k₀) = clampedHatBasis (y k₀) (α k₀) (x k₀) *
          clampedHatDeriv (y k₀) (β k₀) (x k₀) by simp [G], hG_prod]; ring
    rw [heq, setIntegral_q1BoxDomain_prod (fun k ↦ (hy k).isIntervalSubdivision.le)] at hL
    change ∏ k : Fin d, ∫ t in a k..b k, G k t =
      (∫ x in q1BoxDomain a b, q1Basis y i x • q1Grad y j x).ofLp k₀ at hL
    rw [← hL, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
    refine congrArg₂ (· * ·) (intervalIntegral.integral_congr fun t ht ↦ ?_)
      (Finset.prod_congr rfl fun l hl ↦ intervalIntegral.integral_congr fun t ht ↦ ?_)
    · rw [Set.uIcc_of_le (hy k₀).isIntervalSubdivision.le] at ht
      simp [G, clampedHatBasis_eq_of_mem_Icc (hy k₀) _ ht]
    · rw [Set.uIcc_of_le (hy l).isIntervalSubdivision.le] at ht
      simp [G, Finset.ne_of_mem_erase hl, clampedHatBasis_eq_of_mem_Icc (hy l) _ ht]
  have hk₀_ne : (∫ t in a k₀..b k₀,
      globalHatBasis (y k₀) (α k₀) t * clampedHatDeriv (y k₀) (β k₀) t) ≠ 0 := by
    rw [integral_globalHatBasis_mul_clampedHatDeriv_offdiag (hy k₀) hk₀
      (hadj k₀).1 (hadj k₀).2]
    split_ifs <;> norm_num
  have hprod_pos : 0 < ∏ l ∈ Finset.univ.erase k₀,
      ∫ t in a l..b l, globalHatBasis (y l) (α l) t * globalHatBasis (y l) (β l) t :=
    Finset.prod_pos fun l _ ↦
      integral_globalHatBasis_mul_pos_of_adj (hy l) (hadj l).1 (hadj l).2
  have hcoord_ne : (convectionMatrix (q1BoxDomain a b) (q1Basis y) (q1Grad y) i j) k₀ ≠ 0 := by
    rw [hcomp]; exact mul_ne_zero hk₀_ne hprod_pos.ne'
  exact lt_max_of_lt_left (lt_of_lt_of_le (abs_pos.mpr hcoord_ne) (by
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (convectionMatrix (q1BoxDomain a b) (q1Basis y) (q1Grad y) i j) k₀))

/-- Positive definiteness of the consistent mass matrix `massMatrix (q1BoxDomain a b) (q1Basis y)`
on any `d`-dimensional tensor-product `Q¹` box mesh. -/
theorem posDef_massMatrix_q1 {d : ℕ} {M : Fin d → ℕ} {a b : Fin d → ℝ}
    {y : (k : Fin d) → Fin (M k + 2) → ℝ}
    (hy : ∀ k, Order.IsStrictIntervalSubdivision (y k) (a k) (b k)) :
    (massMatrix (q1BoxDomain a b) (q1Basis y)).PosDef := by
  have := isConformingLagrangeBasis_q1 hy
  refine posDef_massMatrix (nodes := q1Nodes y) (gradφ := q1Grad y) fun i U hU hx₀ ↦ ?_
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU (q1Nodes y i) hx₀
  set x₀ := q1Nodes y i
  let δ : ℝ := r / ((d : ℝ) + 1)
  have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
  let c : Fin d → ℝ := fun k ↦ max (a k) (x₀ k - δ)
  let b' : Fin d → ℝ := fun k ↦ min (b k) (x₀ k + δ)
  have hcb : ∀ k : Fin d, c k < b' k := fun k ↦ by
    have hab : a k < b k := (hy k).lt_of_pos (Nat.succ_pos (M k))
    have hx_mem : a k ≤ x₀ k ∧ x₀ k ≤ b k := by
      simpa [x₀, q1Nodes_def] using
        (hy k).isIntervalSubdivision.mem_Icc ((q1IndexEquiv M).symm i k)
    exact max_lt (lt_min hab (by linarith)) (lt_min (by linarith) (by linarith))
  have hsub_D : q1BoxDomain c b' ⊆ q1BoxDomain a b := fun x hx k ↦
    ⟨(le_max_left _ _).trans (hx k).1, (hx k).2.trans (min_le_left _ _)⟩
  have hsub_U : q1BoxDomain c b' ⊆ U := fun x hx ↦ hball <| by
    rw [Metric.mem_ball, dist_eq_norm]
    have hcoord : ∀ k : Fin d, (x k - x₀ k) ^ 2 ≤ δ ^ 2 := fun k ↦ by
      have h1 : x₀ k - δ ≤ x k := (le_max_right _ _).trans (hx k).1
      have h2 : x k ≤ x₀ k + δ := (hx k).2.trans (min_le_right _ _)
      exact sq_le_sq.mpr (by rw [abs_le, abs_of_pos hδ_pos]; exact ⟨by linarith, by linarith⟩)
    have hsq : ‖x - x₀‖ ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ k : Fin d, (x - x₀).ofLp k ^ 2
          ≤ ∑ _k : Fin d, δ ^ 2 := Finset.sum_le_sum fun k _ ↦ hcoord k
        _ = (d : ℝ) * δ ^ 2 := by simp
    have hlt_r : (d : ℝ) * δ ^ 2 < r ^ 2 := by
      have hd1 : 0 < (d : ℝ) + 1 := by positivity
      have h1 : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
      dsimp [δ]
      rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (sq_pos_of_pos hd1)]
      nlinarith [sq_pos_of_pos hr_pos]
    nlinarith [norm_nonneg (x - x₀)]
  have hint_pos : 0 < ∫ _x in q1BoxDomain c b', (1 : ℝ) := by
    have heq := setIntegral_q1BoxDomain_prod (fun k ↦ (hcb k).le) (fun _ _ ↦ (1 : ℝ))
    simp only [Finset.prod_const_one] at heq
    rw [heq]
    refine Finset.prod_pos fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    exact sub_pos.mpr (hcb k)
  by_contra hnot
  have hz : (volume.restrict (q1BoxDomain a b)) U = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  have hvol0 : volume (q1BoxDomain c b') = 0 := by
    have hle : volume (q1BoxDomain c b') ≤ (volume.restrict (q1BoxDomain a b)) U := by
      rw [Measure.restrict_apply hU.measurableSet]
      exact measure_mono (Set.subset_inter hsub_U hsub_D)
    exact nonpos_iff_eq_zero.mp (hle.trans hz.le)
  have hint0 : (∫ _x in q1BoxDomain c b', (1 : ℝ)) = 0 := setIntegral_measure_zero _ hvol0
  linarith

end ConcreteQ1

/-! ### 2. Non-Degenerate 1D, 2D, and 3D Benchmark Witnesses -/

section BenchmarkWitnesses

private lemma q1_uniform_witness {d : ℕ} (hd : 1 ≤ d) (a b : Fin d → ℝ) (M : Fin d → ℕ)
    (hab : ∀ k, a k < b k) :
    let y : (k : Fin d) → Fin (M k + 2) → ℝ := fun k ↦ FreeKnotSpline.uniformKnots (a k) (b k) (M k)
    IsConformingLagrangeBasis (q1BoxDomain a b) (q1Nodes y) (q1Basis y) (q1Grad y) ∧
      (∀ i : Fin (q1NumNodes M), (puncturedStencil (q1Basis y) i).Nonempty) ∧
      (∀ i : Fin (q1NumNodes M), ∀ j ∈ puncturedStencil (q1Basis y) i,
        0 < graphViscosity 1 (q1BoxDomain a b) (q1Basis y) (q1Grad y) i j) := by
  intro y
  have hy : ∀ k : Fin d, Order.IsStrictIntervalSubdivision (y k) (a k) (b k) := fun k ↦ by
    dsimp [y]; exact FreeKnotSpline.isStrictIntervalSubdivision_uniformKnots (hab k) (M k)
  exact ⟨isConformingLagrangeBasis_q1 hy,
    fun i ↦ puncturedStencil_q1Basis_nonempty hd (fun k ↦ (hy k).strictMono) i,
    fun i _ hj ↦ graphViscosity_q1Basis_pos hy i hj⟩

/-- Non-degenerate 1D `P¹` benchmark witness on `[0, 4]` with 3 nodes (`M = 1`): conforming
Lagrange basis, nonempty punctured stencils, and strict positive GLF viscosities. -/
theorem exists_p1_benchmark_witness :
    let y := FreeKnotSpline.uniformKnots 0 4 1
    IsConformingLagrangeBasis (p1Domain 0 4) (p1Nodes y) (p1MeshBasis y) (p1Grad y) ∧
      (∀ i : Fin 3, (puncturedStencil (p1MeshBasis y) i).Nonempty) ∧
      (∀ i : Fin 3, ∀ j ∈ puncturedStencil (p1MeshBasis y) i,
        0 < graphViscosity 1 (p1Domain 0 4) (p1MeshBasis y) (p1Grad y) i j) := by
  intro y
  have hy : Order.IsStrictIntervalSubdivision y 0 4 := by
    dsimp [y]; exact FreeKnotSpline.isStrictIntervalSubdivision_uniformKnots (by norm_num) 1
  exact ⟨isConformingLagrangeBasis_p1 hy,
    fun i ↦ puncturedStencil_p1Basis_nonempty hy.strictMono i,
    fun i _ hj ↦ graphViscosity_p1Basis_pos hy i hj⟩

/-- Non-degenerate 2D `Q¹` benchmark witness on `[0, 4] × [0, 4]` (`3 × 3 = 9` nodes):
conforming Lagrange basis, nonempty punctured stencils, and strict positive GLF viscosities. -/
theorem exists_q1_2d_benchmark_witness :
    let a : Fin 2 → ℝ := ![0, 0]; let b : Fin 2 → ℝ := ![4, 4]; let M : Fin 2 → ℕ := ![1, 1]
    let y : (k : Fin 2) → Fin (M k + 2) → ℝ :=
      fun k ↦ FreeKnotSpline.uniformKnots (a k) (b k) (M k)
    q1NumNodes M = 9 ∧
      IsConformingLagrangeBasis (q1BoxDomain a b) (q1Nodes y) (q1Basis y) (q1Grad y) ∧
      (∀ i : Fin (q1NumNodes M), (puncturedStencil (q1Basis y) i).Nonempty) ∧
      (∀ i : Fin (q1NumNodes M), ∀ j ∈ puncturedStencil (q1Basis y) i,
        0 < graphViscosity 1 (q1BoxDomain a b) (q1Basis y) (q1Grad y) i j) := by
  intro a b M y
  exact ⟨by rw [q1NumNodes_eq_prod]; decide,
    q1_uniform_witness (by omega) a b M (fun k ↦ by fin_cases k <;> norm_num [a, b])⟩

/-- Non-degenerate 3D `Q¹` benchmark witness on `[0, 4] × [0, 1.5] × [0, 1.5]` (`3 × 3 × 3 = 27`
nodes): conforming Lagrange basis, nonempty punctured stencils, and strict positive GLF
viscosities. -/
theorem exists_q1_3d_benchmark_witness :
    let a : Fin 3 → ℝ := ![0, 0, 0]; let b : Fin 3 → ℝ := ![4, 3 / 2, 3 / 2]
    let M : Fin 3 → ℕ := ![1, 1, 1]
    let y : (k : Fin 3) → Fin (M k + 2) → ℝ :=
      fun k ↦ FreeKnotSpline.uniformKnots (a k) (b k) (M k)
    q1NumNodes M = 27 ∧
      IsConformingLagrangeBasis (q1BoxDomain a b) (q1Nodes y) (q1Basis y) (q1Grad y) ∧
      (∀ i : Fin (q1NumNodes M), (puncturedStencil (q1Basis y) i).Nonempty) ∧
      (∀ i : Fin (q1NumNodes M), ∀ j ∈ puncturedStencil (q1Basis y) i,
        0 < graphViscosity 1 (q1BoxDomain a b) (q1Basis y) (q1Grad y) i j) := by
  intro a b M y
  exact ⟨by rw [q1NumNodes_eq_prod]; decide,
    q1_uniform_witness (by omega) a b M (fun k ↦ by fin_cases k <;> norm_num [a, b])⟩

end BenchmarkWitnesses

end Papers.arxiv_2603_10632
