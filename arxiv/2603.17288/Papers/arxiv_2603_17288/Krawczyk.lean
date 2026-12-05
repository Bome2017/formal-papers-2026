module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Duff, Kisun Lee, "Certifying
   Galois/monodromy Actions via Homotopy Graphs", arXiv:2603.17288,
   https://arxiv.org/abs/2603.17288v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.UniformSpace.Matrix
public import Papers.arxiv_2603_17288.RectBox

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Krawczyk Certification and Newton Refinement

This module formalizes the Krawczyk operator and normalized Krawczyk test, the quantitative
Krawczyk existence-and-uniqueness theorem, and the iterative refinement procedure
from Section 2.1 and Section 2.3 of Duff and Lee (`arXiv:2603.17288`).

## Main declarations

- `krawczykOperator`, `normalizedKrawczykSet`, `krawczykTest`: the Krawczyk operator
  $K(F, x, r, A)$ and normalized Krawczyk test.
- `krawczyk_unique_root`: quantitative Krawczyk theorem proving
  that if $K(F, x, r, A) \subset r\rho B$ for $\rho < 1$, then $y \mapsto y - A F(y)$ is
  $\rho$-Lipschitz on $x + rB$ and $F(y) = 0$ has a unique solution $x^* \in x + rB$ with
  $\|x - x^*\| \le r\rho$.
- `RefineState`, `refineInnerStep`, `refineExpandStep`, `RefineRun`,
  `refineRun_postcondition`: formalization and soundness postcondition of the refinement
  algorithm.

## Source correspondence

- Section 2.1 (`certified-galois.tex`, lines 182–214):
  `krawczykOperator`, `normalizedKrawczykSet`, `krawczykTest`, `krawczykTest_iff_subset`, and
  `krawczyk_unique_root`.
- Section 2.3 (`certified-galois.tex`, lines 270–302):
  `RefineState`, `refineInnerStep`, `refineExpandStep`, `RefineRun`, and
  `refineRun_postcondition`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_17288

/-! ### Krawczyk operator and Krawczyk test -/

/-- The Krawczyk operator $K(F, x, r, A) := -A F(x) + (I_n - A \, \square JF(x + rB)) rB$
evaluated over a Jacobian enclosure set `JBox` and radius `r`. -/
def krawczykOperator {n : ℕ} (F : (Fin n → ℂ) → (Fin n → ℂ)) (x : Fin n → ℂ) (r : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) (JBox : Set (Matrix (Fin n) (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {v | ∃ M ∈ JBox, ∃ w ∈ closedRectBox 0 r,
    v = -(A.mulVec (F x)) + (1 - A * M).mulVec w}

/-- The radius-normalized Krawczyk set
$-\frac{1}{r} A F(x) + (I_n - A \, \square JF(x + rB)) B$ from `KrawczykTest`. -/
noncomputable def normalizedKrawczykSet {n : ℕ} (F : (Fin n → ℂ) → (Fin n → ℂ)) (x : Fin n → ℂ)
    (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (JBox : Set (Matrix (Fin n) (Fin n) ℂ)) :
    Set (Fin n → ℂ) :=
  {v | ∃ M ∈ JBox, ∃ u ∈ closedRectBox 0 1,
    v = -(r⁻¹ • A.mulVec (F x)) + (1 - A * M).mulVec u}

/-- The Krawczyk test holds with parameter $\rho$ when the
normalized Krawczyk set lies inside the closed box $\rho B$. -/
def krawczykTest {n : ℕ} (F : (Fin n → ℂ) → (Fin n → ℂ)) (x : Fin n → ℂ) (r : ℝ)
    (A : Matrix (Fin n) (Fin n) ℂ) (JBox : Set (Matrix (Fin n) (Fin n) ℂ)) (ρ : ℝ) : Prop :=
  0 < r ∧ 0 < ρ ∧ ρ < 1 ∧ normalizedKrawczykSet F x r A JBox ⊆ closedRectBox 0 ρ

lemma mulVec_smul_real {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (v : Fin n → ℂ) :
    M.mulVec (c • v) = c • M.mulVec v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Equivalence between the normalized Krawczyk test and the
unnormalized inclusion $K(F, x, r, A) \subset r\rho B$. -/
theorem krawczykTest_iff_subset {n : ℕ} {F : (Fin n → ℂ) → (Fin n → ℂ)} {x : Fin n → ℂ}
    {r ρ : ℝ} (hr : 0 < r) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {A : Matrix (Fin n) (Fin n) ℂ}
    {JBox : Set (Matrix (Fin n) (Fin n) ℂ)} :
    krawczykTest F x r A JBox ρ ↔
      krawczykOperator F x r A JBox ⊆ closedRectBox 0 (r * ρ) := by
  have hr_ne : r ≠ 0 := hr.ne'
  refine ⟨fun ⟨_, _, _, hsub⟩ v ⟨M, hM, w, hw, hv⟩ => ?_, fun hsub => ⟨hr, hρ0, hρ1, ?_⟩⟩
  · have hu : r⁻¹ • w ∈ closedRectBox 0 1 := by
      rw [mem_closedRectBox_iff, sub_zero, rectInfNorm_smul_real,
        abs_of_pos (inv_pos.mpr hr)]
      rw [mem_closedRectBox_iff, sub_zero] at hw
      calc
        r⁻¹ * rectInfNorm w ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hr.le)
        _ = 1 := inv_mul_cancel₀ hr_ne
    have hmem := hsub ⟨M, hM, r⁻¹ • w, hu, rfl⟩
    rw [mem_closedRectBox_iff, sub_zero] at hmem ⊢
    have hscale : v = r • (-(r⁻¹ • A.mulVec (F x)) + (1 - A * M).mulVec (r⁻¹ • w)) := by
      rw [hv, smul_add, smul_neg, smul_inv_smul₀ hr_ne, mulVec_smul_real, smul_inv_smul₀ hr_ne]
    rw [hscale, rectInfNorm_smul_real, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hmem hr.le
  · intro u ⟨M, hM, w, hw, hu⟩
    have hrw : r • w ∈ closedRectBox 0 r := by
      rw [mem_closedRectBox_iff, sub_zero, rectInfNorm_smul_real, abs_of_pos hr]
      rw [mem_closedRectBox_iff, sub_zero] at hw
      simpa using mul_le_mul_of_nonneg_left hw hr.le
    have hmem := hsub ⟨M, hM, r • w, hrw, rfl⟩
    rw [mem_closedRectBox_iff, sub_zero] at hmem ⊢
    have hscale : u = r⁻¹ • (-(A.mulVec (F x)) + (1 - A * M).mulVec (r • w)) := by
      rw [hu, smul_add, smul_neg, mulVec_smul_real, inv_smul_smul₀ hr_ne]
    rw [hscale, rectInfNorm_smul_real, abs_of_pos (inv_pos.mpr hr)]
    calc
      r⁻¹ * rectInfNorm (-(A.mulVec (F x)) + (1 - A * M).mulVec (r • w))
          ≤ r⁻¹ * (r * ρ) := mul_le_mul_of_nonneg_left hmem (inv_nonneg.mpr hr.le)
      _ = ρ := inv_mul_cancel_left₀ hr_ne ρ

/-! ### Quantitative Krawczyk Theorem -/

/-- Quasi-Newton map $N(y) := y - A F(y)$ associated to $F$ and preconditioning matrix $A$. -/
def quasiNewtonMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (F : (Fin n → ℂ) → (Fin n → ℂ)) (y : Fin n → ℂ) : Fin n → ℂ :=
  y - A.mulVec (F y)

theorem quasiNewtonMap_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (F : (Fin n → ℂ) → (Fin n → ℂ)) (y : Fin n → ℂ) :
    quasiNewtonMap A F y = y - A.mulVec (F y) :=
  rfl

/-- Continuous $\mathbb{R}$-linear operator induced by matrix multiplication $v \mapsto M v$ on
$\mathbb{C}^n$. -/
noncomputable def matrixRealCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  ((Matrix.toLin' M).restrictScalars ℝ).toContinuousLinearMap

@[simp]
lemma matrixRealCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    matrixRealCLM M v = M.mulVec v :=
  rfl

private lemma rectInfNorm_matrix_contraction {n : ℕ} {F : (Fin n → ℂ) → (Fin n → ℂ)}
    {x : Fin n → ℂ} {r ρ : ℝ} (hr : 0 < r) {A : Matrix (Fin n) (Fin n) ℂ}
    {JBox : Set (Matrix (Fin n) (Fin n) ℂ)}
    (hK : krawczykOperator F x r A JBox ⊆ closedRectBox 0 (r * ρ))
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M ∈ JBox) (v : Fin n → ℂ) :
    rectInfNorm ((1 - A * M).mulVec v) ≤ ρ * rectInfNorm v := by
  by_cases hv : v = 0
  · simp [hv]
  · have hnv_pos : 0 < rectInfNorm v := lt_of_le_of_ne (rectInfNorm_nonneg v)
      (Ne.symm (mt rectInfNorm_eq_zero.mp hv))
    let s : ℝ := r / rectInfNorm v
    have hs_pos : 0 < s := div_pos hr hnv_pos
    let w : Fin n → ℂ := s • v
    have hw_norm : rectInfNorm w = r := by
      simp only [w, rectInfNorm_smul_real, abs_of_pos hs_pos, s]
      exact div_mul_cancel₀ r hnv_pos.ne'
    have hw_box : w ∈ closedRectBox 0 r := by
      rw [mem_closedRectBox_iff, sub_zero]
      exact hw_norm.le
    have hnegw_box : -w ∈ closedRectBox 0 r := by
      rw [mem_closedRectBox_iff, sub_zero, rectInfNorm_neg]
      exact hw_norm.le
    have hplus := hK ⟨M, hM, w, hw_box, rfl⟩
    have hminus := hK ⟨M, hM, -w, hnegw_box, rfl⟩
    rw [mem_closedRectBox_iff, sub_zero] at hplus hminus
    have hdouble : (2 : ℝ) • (1 - A * M).mulVec w =
        (-(A.mulVec (F x)) + (1 - A * M).mulVec w) -
          (-(A.mulVec (F x)) + (1 - A * M).mulVec (-w)) := by
      ext i
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Matrix.mulVec_neg,
        Complex.real_smul, Complex.ofReal_ofNat]
      ring
    have h2w : 2 * rectInfNorm ((1 - A * M).mulVec w) ≤ 2 * (r * ρ) := by
      calc
        2 * rectInfNorm ((1 - A * M).mulVec w)
            = rectInfNorm ((2 : ℝ) • (1 - A * M).mulVec w) := by
              rw [rectInfNorm_smul_real, abs_of_pos zero_lt_two]
        _ ≤ rectInfNorm (-(A.mulVec (F x)) + (1 - A * M).mulVec w) +
              rectInfNorm (-(A.mulVec (F x)) + (1 - A * M).mulVec (-w)) := by
              rw [hdouble]
              exact rectInfNorm_sub_le _ _
        _ ≤ r * ρ + r * ρ := add_le_add hplus hminus
        _ = 2 * (r * ρ) := by ring
    have hw_bound : rectInfNorm ((1 - A * M).mulVec w) ≤ r * ρ := by linarith
    have hv_eq : v = (rectInfNorm v / r) • w := by
      simp only [w, smul_smul, s]
      have hmul : rectInfNorm v / r * (r / rectInfNorm v) = 1 := by
        field_simp [hr.ne', hnv_pos.ne']
      rw [hmul, one_smul]
    calc
      rectInfNorm ((1 - A * M).mulVec v)
          = rectInfNorm ((1 - A * M).mulVec ((rectInfNorm v / r) • w)) := by
              congr 1
              exact congrArg (1 - A * M).mulVec hv_eq
      _ = rectInfNorm v / r * rectInfNorm ((1 - A * M).mulVec w) := by
            rw [mulVec_smul_real, rectInfNorm_smul_real,
              abs_of_nonneg (div_nonneg (rectInfNorm_nonneg v) hr.le)]
      _ ≤ rectInfNorm v / r * (r * ρ) :=
            mul_le_mul_of_nonneg_left hw_bound (div_nonneg (rectInfNorm_nonneg v) hr.le)
      _ = ρ * rectInfNorm v := by
            rw [div_mul_eq_mul_div, mul_comm (rectInfNorm v) (r * ρ), mul_assoc r ρ,
              mul_div_cancel_left₀ _ hr.ne']

private lemma rectInfNorm_integral_segment_le {n : ℕ} {g : ℝ → Fin n → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hcont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, rectInfNorm (g t) ≤ B) :
    rectInfNorm (fun i : Fin n =>
      Complex.ofReal (∫ t in (0 : ℝ)..1, (g t i).re) +
        Complex.I * Complex.ofReal (∫ t in (0 : ℝ)..1, (g t i).im)) ≤ B := by
  rw [rectInfNorm_le_iff hB]
  intro i
  have hre_cont : ContinuousOn (fun t : ℝ => (g t i).re) (Set.Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn ((continuous_apply i).comp_continuousOn hcont)
  have him_cont : ContinuousOn (fun t : ℝ => (g t i).im) (Set.Icc 0 1) :=
    Complex.continuous_im.comp_continuousOn ((continuous_apply i).comp_continuousOn hcont)
  have hre_int : IntervalIntegrable (fun t : ℝ => (g t i).re) MeasureTheory.volume 0 1 :=
    hre_cont.intervalIntegrable_of_Icc zero_le_one
  have him_int : IntervalIntegrable (fun t : ℝ => (g t i).im) MeasureTheory.volume 0 1 :=
    him_cont.intervalIntegrable_of_Icc zero_le_one
  refine ⟨?_, ?_⟩
  · have hre_simp : (Complex.ofReal (∫ t in (0 : ℝ)..1, (g t i).re) +
        Complex.I * Complex.ofReal (∫ t in (0 : ℝ)..1, (g t i).im)).re =
        ∫ t in (0 : ℝ)..1, (g t i).re := by
      simp
    rw [hre_simp]
    calc
      |∫ t in (0 : ℝ)..1, (g t i).re|
          ≤ ∫ t in (0 : ℝ)..1, |(g t i).re| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _t in (0 : ℝ)..1, B := by
        refine intervalIntegral.integral_mono_on zero_le_one hre_int.abs intervalIntegrable_const ?_
        intro t ht
        exact (abs_re_le_rectInfNorm (g t) i).trans (hbound t ht)
      _ = B := by simp
  · have him_simp : (Complex.ofReal (∫ t in (0 : ℝ)..1, (g t i).re) +
        Complex.I * Complex.ofReal (∫ t in (0 : ℝ)..1, (g t i).im)).im =
        ∫ t in (0 : ℝ)..1, (g t i).im := by
      simp
    rw [him_simp]
    calc
      |∫ t in (0 : ℝ)..1, (g t i).im|
          ≤ ∫ t in (0 : ℝ)..1, |(g t i).im| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _t in (0 : ℝ)..1, B := by
        refine intervalIntegral.integral_mono_on zero_le_one him_int.abs intervalIntegrable_const ?_
        intro t ht
        exact (abs_im_le_rectInfNorm (g t) i).trans (hbound t ht)
      _ = B := by simp

private lemma continuousWithinAt_finset_sum {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℂ) (S : Set α) (t : α)
    (hf : ∀ i ∈ s, ContinuousWithinAt (f i) S t) :
    ContinuousWithinAt (fun a => ∑ i ∈ s, f i a) S t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousWithinAt_const
  | insert a s ha ih =>
    have hfn : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma quasiNewton_segment_ftc {n : ℕ} {F : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {A : Matrix (Fin n) (Fin n) ℂ}
    {S : Set (Fin n → ℂ)} (hS : Convex ℝ S) {y₁ y₂ : Fin n → ℂ} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S)
    (hF : ∀ z ∈ S, HasFDerivAt F (matrixRealCLM (JF z)) z)
    (hJF : ContinuousOn JF S) :
    quasiNewtonMap A F y₂ - quasiNewtonMap A F y₁ =
      fun i : Fin n =>
        let g : ℝ → Fin n → ℂ := fun t => (1 - A * JF ((1 - t) • y₁ + t • y₂)).mulVec (y₂ - y₁)
        Complex.ofReal (∫ t in (0 : ℝ)..1, (g t i).re) +
          Complex.I * Complex.ofReal (∫ t in (0 : ℝ)..1, (g t i).im) := by
  let γ : ℝ → Fin n → ℂ := fun t => (1 - t) • y₁ + t • y₂
  have hγ_maps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) S := fun t ht =>
    hS hy₁ hy₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y₂ - y₁) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) • y₁) ((-1 : ℝ) • y₁) t := by
      convert ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const y₁
      · simp
      · simp
    have h2 : HasDerivAt (fun s : ℝ => s • y₂) ((1 : ℝ) • y₂) t :=
      (hasDerivAt_id t).smul_const y₂
    convert h1.add h2 using 1
    ext s
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, neg_one_smul, one_smul]
    ring
  let g : ℝ → Fin n → ℂ := fun t => (1 - A * JF (γ t)).mulVec (y₂ - y₁)
  have hN_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => quasiNewtonMap A F (γ s)) (g t) t := by
    intro t ht
    have hFt := (hF (γ t) (hγ_maps ht)).comp_hasDerivAt t (hγ_deriv t)
    have hAFt := (matrixRealCLM A).hasFDerivAt.comp_hasDerivAt t hFt
    have hsub := (hγ_deriv t).sub hAFt
    have hfn_eq : (γ - (⇑(matrixRealCLM A) ∘ F ∘ γ)) = fun s => quasiNewtonMap A F (γ s) := by
      ext s i
      simp [quasiNewtonMap]
    have hval_eq : y₂ - y₁ - (matrixRealCLM A) ((matrixRealCLM (JF (γ t))) (y₂ - y₁)) = g t := by
      ext i
      simp only [g, matrixRealCLM_apply, Pi.sub_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_mulVec]
    rw [hfn_eq, hval_eq] at hsub
    exact hsub
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hJF_t : ContinuousWithinAt (fun s => JF (γ s)) (Set.Icc (0 : ℝ) 1) t :=
      ContinuousWithinAt.comp (hJF (γ t) (hγ_maps ht)) hγ_cont.continuousWithinAt hγ_maps
    have hmat : ContinuousWithinAt (fun s => 1 - A * JF (γ s)) (Set.Icc (0 : ℝ) 1) t :=
      continuousWithinAt_const.sub (continuousWithinAt_const.mul hJF_t)
    refine continuousWithinAt_pi.mpr fun i => ?_
    simp only [g, Matrix.mulVec, dotProduct]
    exact continuousWithinAt_finset_sum _ _ _ _ fun j _ =>
      (((continuous_apply j).comp (continuous_apply i)).continuousWithinAt.comp hmat
        (Set.mapsTo_univ _ _)).mul continuousWithinAt_const
  ext i
  have hcoord_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => quasiNewtonMap A F (γ s) i) (g t i) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hN_deriv t ht)
  have hre_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => (quasiNewtonMap A F (γ s) i).re) ((g t i).re) t := fun t ht =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hcoord_deriv t ht)
  have him_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s => (quasiNewtonMap A F (γ s) i).im) ((g t i).im) t := fun t ht =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hcoord_deriv t ht)
  have hre_int : IntervalIntegrable (fun t => (g t i).re) MeasureTheory.volume 0 1 :=
    (Complex.continuous_re.comp_continuousOn
      ((continuous_apply i).comp_continuousOn hg_cont)).intervalIntegrable_of_Icc zero_le_one
  have him_int : IntervalIntegrable (fun t => (g t i).im) MeasureTheory.volume 0 1 :=
    (Complex.continuous_im.comp_continuousOn
      ((continuous_apply i).comp_continuousOn hg_cont)).intervalIntegrable_of_Icc zero_le_one
  have hre_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hre_deriv hre_int
  have him_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt him_deriv him_int
  have hγ0 : γ 0 = y₁ := by simp [γ]
  have hγ1 : γ 1 = y₂ := by simp [γ]
  apply Complex.ext
  · have hre_rhs : (Complex.ofReal (∫ t in (0 : ℝ)..1, (g t i).re) +
        Complex.I * Complex.ofReal (∫ t in (0 : ℝ)..1, (g t i).im)).re =
        ∫ t in (0 : ℝ)..1, (g t i).re := by simp
    rw [Pi.sub_apply, Complex.sub_re, hre_rhs, hre_eq, hγ1, hγ0]
  · have him_rhs : (Complex.ofReal (∫ t in (0 : ℝ)..1, (g t i).re) +
        Complex.I * Complex.ofReal (∫ t in (0 : ℝ)..1, (g t i).im)).im =
        ∫ t in (0 : ℝ)..1, (g t i).im := by simp
    rw [Pi.sub_apply, Complex.sub_im, him_rhs, him_eq, hγ1, hγ0]

/-- **Theorem 2.1**: If $K(F, x, r, A) \subset r\rho B$ for some
$\rho < 1$ over a Jacobian enclosure `JBox` on the box $x + rB$, then:
1. $0 \le \rho$,
2. the quasi-Newton map $y \mapsto y - A F(y)$ is $\rho$-Lipschitz on $x + rB$ with respect to
   `rectInfNorm` and maps $x + rB$ into $x + r\rho B$, and
3. $F(y) = 0$ has a unique solution $x^*$ in the closed box $x + rB$, satisfying
   $\|x - x^*\| \le r\rho$. -/
theorem krawczyk_unique_root {n : ℕ} {F : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {x : Fin n → ℂ} {r ρ : ℝ}
    (hr : 0 < r) (hρ1 : ρ < 1) {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A)
    {JBox : Set (Matrix (Fin n) (Fin n) ℂ)}
    (hF : ∀ z ∈ closedRectBox x r, HasFDerivAt F (matrixRealCLM (JF z)) z)
    (hJF : ContinuousOn JF (closedRectBox x r))
    (hJBox : ∀ z ∈ closedRectBox x r, JF z ∈ JBox)
    (hK : krawczykOperator F x r A JBox ⊆ closedRectBox 0 (r * ρ)) :
    0 ≤ ρ ∧
    (∀ y₁ ∈ closedRectBox x r, ∀ y₂ ∈ closedRectBox x r,
      rectInfNorm (quasiNewtonMap A F y₂ - quasiNewtonMap A F y₁) ≤ ρ * rectInfNorm (y₂ - y₁)) ∧
    (∀ y ∈ closedRectBox x r, quasiNewtonMap A F y ∈ closedRectBox x (r * ρ)) ∧
    ∃! xStar ∈ closedRectBox x r, F xStar = 0 ∧ rectInfNorm (x - xStar) ≤ r * ρ := by
  have hx_box : x ∈ closedRectBox x r := self_mem_closedRectBox x hr.le
  have h0_mem : -(A.mulVec (F x)) ∈ krawczykOperator F x r A JBox :=
    ⟨JF x, hJBox x hx_box, 0, self_mem_closedRectBox 0 hr.le, by simp⟩
  have hrρ_nonneg : 0 ≤ r * ρ := (rectInfNorm_nonneg _).trans (hK h0_mem)
  have hρ0 : 0 ≤ ρ := nonneg_of_mul_nonneg_right hrρ_nonneg hr
  have hLip : ∀ y₁ ∈ closedRectBox x r, ∀ y₂ ∈ closedRectBox x r,
      rectInfNorm (quasiNewtonMap A F y₂ - quasiNewtonMap A F y₁) ≤ ρ * rectInfNorm (y₂ - y₁) := by
    intro y₁ hy₁ y₂ hy₂
    rw [quasiNewton_segment_ftc (convex_closedRectBox x r) hy₁ hy₂ hF hJF]
    refine rectInfNorm_integral_segment_le (mul_nonneg hρ0 (rectInfNorm_nonneg _)) ?_ ?_
    · intro t ht
      let γ : ℝ → Fin n → ℂ := fun s => (1 - s) • y₁ + s • y₂
      have hγ_cont : Continuous γ :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hγ_maps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (closedRectBox x r) := fun s hs =>
        convex_closedRectBox x r hy₁ hy₂ (sub_nonneg.mpr hs.2) hs.1 (by ring)
      have hJF_t : ContinuousWithinAt (fun s => JF (γ s)) (Set.Icc (0 : ℝ) 1) t :=
        ContinuousWithinAt.comp (hJF (γ t) (hγ_maps ht)) hγ_cont.continuousWithinAt hγ_maps
      have hmat : ContinuousWithinAt (fun s => 1 - A * JF (γ s)) (Set.Icc (0 : ℝ) 1) t :=
        continuousWithinAt_const.sub (continuousWithinAt_const.mul hJF_t)
      refine continuousWithinAt_pi.mpr fun i => ?_
      simp only [Matrix.mulVec, dotProduct]
      exact continuousWithinAt_finset_sum _ _ _ _ fun j _ =>
        (((continuous_apply j).comp (continuous_apply i)).continuousWithinAt.comp hmat
          (Set.mapsTo_univ _ _)).mul continuousWithinAt_const
    · intro t ht
      have hγ_mem : (1 - t) • y₁ + t • y₂ ∈ closedRectBox x r :=
        convex_closedRectBox x r hy₁ hy₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
      exact rectInfNorm_matrix_contraction hr hK (hJBox _ hγ_mem) (y₂ - y₁)
  have hMaps : ∀ y ∈ closedRectBox x r, quasiNewtonMap A F y ∈ closedRectBox x (r * ρ) := by
    intro y hy
    rw [mem_closedRectBox_iff]
    have hsplit : quasiNewtonMap A F y - x =
        -(A.mulVec (F x)) + (quasiNewtonMap A F y - quasiNewtonMap A F x) := by
      simp only [quasiNewtonMap]
      abel
    rw [hsplit, quasiNewton_segment_ftc (convex_closedRectBox x r) hx_box hy hF hJF]
    let γ : ℝ → Fin n → ℂ := fun s => (1 - s) • x + s • y
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ_maps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) (closedRectBox x r) := fun s hs =>
      convex_closedRectBox x r hx_box hy (sub_nonneg.mpr hs.2) hs.1 (by ring)
    let h : ℝ → Fin n → ℂ := fun t =>
      -(A.mulVec (F x)) + (1 - A * JF (γ t)).mulVec (y - x)
    have heq_int : (-(A.mulVec (F x)) +
        fun i : Fin n =>
          let g : ℝ → Fin n → ℂ := fun t => (1 - A * JF ((1 - t) • x + t • y)).mulVec (y - x)
          Complex.ofReal (∫ t in (0 : ℝ)..1, (g t i).re) +
            Complex.I * Complex.ofReal (∫ t in (0 : ℝ)..1, (g t i).im)) =
        fun i : Fin n =>
          Complex.ofReal (∫ t in (0 : ℝ)..1, (h t i).re) +
            Complex.I * Complex.ofReal (∫ t in (0 : ℝ)..1, (h t i).im) := by
      ext i
      have hre_int : IntervalIntegrable
          (fun t => ((1 - A * JF (γ t)).mulVec (y - x) i).re)
          MeasureTheory.volume 0 1 := by
        have hcont : ContinuousOn
            (fun t => ((1 - A * JF (γ t)).mulVec (y - x) i).re) (Set.Icc (0 : ℝ) 1) := by
          intro t ht
          have hJF_t : ContinuousWithinAt (fun s => JF (γ s)) (Set.Icc (0 : ℝ) 1) t :=
            ContinuousWithinAt.comp (hJF (γ t) (hγ_maps ht)) hγ_cont.continuousWithinAt hγ_maps
          have hmat : ContinuousWithinAt (fun s => 1 - A * JF (γ s)) (Set.Icc (0 : ℝ) 1) t :=
            continuousWithinAt_const.sub (continuousWithinAt_const.mul hJF_t)
          have hvec : ContinuousWithinAt
              (fun s => (1 - A * JF (γ s)).mulVec (y - x) i) (Set.Icc (0 : ℝ) 1) t := by
            simp only [Matrix.mulVec, dotProduct]
            exact continuousWithinAt_finset_sum _ _ _ _ fun j _ =>
              (((continuous_apply j).comp (continuous_apply i)).continuousWithinAt.comp hmat
                (Set.mapsTo_univ _ _)).mul continuousWithinAt_const
          exact Complex.continuous_re.continuousWithinAt.comp hvec (Set.mapsTo_univ _ _)
        exact hcont.intervalIntegrable_of_Icc zero_le_one
      have him_int : IntervalIntegrable
          (fun t => ((1 - A * JF (γ t)).mulVec (y - x) i).im)
          MeasureTheory.volume 0 1 := by
        have hcont : ContinuousOn
            (fun t => ((1 - A * JF (γ t)).mulVec (y - x) i).im) (Set.Icc (0 : ℝ) 1) := by
          intro t ht
          have hJF_t : ContinuousWithinAt (fun s => JF (γ s)) (Set.Icc (0 : ℝ) 1) t :=
            ContinuousWithinAt.comp (hJF (γ t) (hγ_maps ht)) hγ_cont.continuousWithinAt hγ_maps
          have hmat : ContinuousWithinAt (fun s => 1 - A * JF (γ s)) (Set.Icc (0 : ℝ) 1) t :=
            continuousWithinAt_const.sub (continuousWithinAt_const.mul hJF_t)
          have hvec : ContinuousWithinAt
              (fun s => (1 - A * JF (γ s)).mulVec (y - x) i) (Set.Icc (0 : ℝ) 1) t := by
            simp only [Matrix.mulVec, dotProduct]
            exact continuousWithinAt_finset_sum _ _ _ _ fun j _ =>
              (((continuous_apply j).comp (continuous_apply i)).continuousWithinAt.comp hmat
                (Set.mapsTo_univ _ _)).mul continuousWithinAt_const
          exact Complex.continuous_im.continuousWithinAt.comp hvec (Set.mapsTo_univ _ _)
        exact hcont.intervalIntegrable_of_Icc zero_le_one
      have hre_add : (∫ t in (0 : ℝ)..1, (h t i).re) =
          (-(A.mulVec (F x)) i).re +
            ∫ t in (0 : ℝ)..1, ((1 - A * JF (γ t)).mulVec (y - x) i).re := by
        have hfn : (fun t => (h t i).re) =
            fun t => (-(A.mulVec (F x)) i).re +
              ((1 - A * JF (γ t)).mulVec (y - x) i).re := by
          ext t; simp [h]
        rw [hfn, intervalIntegral.integral_add intervalIntegrable_const hre_int]
        simp
      have him_add : (∫ t in (0 : ℝ)..1, (h t i).im) =
          (-(A.mulVec (F x)) i).im +
            ∫ t in (0 : ℝ)..1, ((1 - A * JF (γ t)).mulVec (y - x) i).im := by
        have hfn : (fun t => (h t i).im) =
            fun t => (-(A.mulVec (F x)) i).im +
              ((1 - A * JF (γ t)).mulVec (y - x) i).im := by
          ext t; simp [h]
        rw [hfn, intervalIntegral.integral_add intervalIntegrable_const him_int]
        simp
      rw [hre_add, him_add]
      simp only [Pi.add_apply, Pi.neg_apply, Complex.ofReal_add, mul_add]
      have hreim : Complex.ofReal (-(A.mulVec (F x) i)).re +
          Complex.I * Complex.ofReal (-(A.mulVec (F x) i)).im = -(A.mulVec (F x) i) := by
        rw [mul_comm Complex.I]
        exact Complex.re_add_im _
      calc
        -(A.mulVec (F x) i) +
            (Complex.ofReal (∫ t in (0 : ℝ)..1, ((1 - A * JF (γ t)).mulVec (y - x) i).re) +
              Complex.I * Complex.ofReal (∫ t in (0 : ℝ)..1,
                ((1 - A * JF (γ t)).mulVec (y - x) i).im))
            = (Complex.ofReal (-(A.mulVec (F x) i)).re +
                Complex.I * Complex.ofReal (-(A.mulVec (F x) i)).im) +
              (Complex.ofReal (∫ t in (0 : ℝ)..1, ((1 - A * JF (γ t)).mulVec (y - x) i).re) +
                Complex.I * Complex.ofReal (∫ t in (0 : ℝ)..1,
                  ((1 - A * JF (γ t)).mulVec (y - x) i).im)) := by rw [hreim]
        _ = Complex.ofReal (-(A.mulVec (F x) i)).re +
              Complex.ofReal (∫ t in (0 : ℝ)..1, ((1 - A * JF (γ t)).mulVec (y - x) i).re) +
              (Complex.I * Complex.ofReal (-(A.mulVec (F x) i)).im +
                Complex.I * Complex.ofReal (∫ t in (0 : ℝ)..1,
                  ((1 - A * JF (γ t)).mulVec (y - x) i).im)) := by ring
    rw [heq_int]
    refine rectInfNorm_integral_segment_le hrρ_nonneg ?_ ?_
    · intro t ht
      have hJF_t : ContinuousWithinAt (fun s => JF (γ s)) (Set.Icc (0 : ℝ) 1) t :=
        ContinuousWithinAt.comp (hJF (γ t) (hγ_maps ht)) hγ_cont.continuousWithinAt hγ_maps
      have hmat : ContinuousWithinAt (fun s => 1 - A * JF (γ s)) (Set.Icc (0 : ℝ) 1) t :=
        continuousWithinAt_const.sub (continuousWithinAt_const.mul hJF_t)
      refine continuousWithinAt_const.add (continuousWithinAt_pi.mpr fun i => ?_)
      simp only [Matrix.mulVec, dotProduct]
      exact continuousWithinAt_finset_sum _ _ _ _ fun j _ =>
        (((continuous_apply j).comp (continuous_apply i)).continuousWithinAt.comp hmat
          (Set.mapsTo_univ _ _)).mul continuousWithinAt_const
    · intro t ht
      have hγ_mem : (1 - t) • x + t • y ∈ closedRectBox x r :=
        convex_closedRectBox x r hx_box hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hyx_box : y - x ∈ closedRectBox 0 r := by
        rw [mem_closedRectBox_iff, sub_zero]
        exact hy
      have hmem := hK ⟨JF ((1 - t) • x + t • y), hJBox _ hγ_mem, y - x, hyx_box, rfl⟩
      rw [mem_closedRectBox_iff, sub_zero] at hmem
      exact hmem
  have hFix : ∃! xStar ∈ closedRectBox x r, quasiNewtonMap A F xStar = xStar := by
    let u : ℕ → Fin n → ℂ := fun k => (quasiNewtonMap A F)^[k] x
    have hu_mem : ∀ k : ℕ, u k ∈ closedRectBox x r := by
      intro k
      induction k with
      | zero => exact hx_box
      | succ k ih =>
        dsimp only [u]
        rw [Function.iterate_succ_apply']
        exact closedRectBox_mono x (mul_le_of_le_one_right hr.le hρ1.le) (hMaps _ ih)
    have hu_step : ∀ k : ℕ, rectInfNorm (u (k + 1) - u k) ≤ ρ ^ k * rectInfNorm (u 1 - u 0) := by
      intro k
      induction k with
      | zero => simp [u]
      | succ k ih =>
        have hstep := hLip (u k) (hu_mem k) (u (k + 1)) (hu_mem (k + 1))
        have hu1 : quasiNewtonMap A F (u k) = u (k + 1) :=
          (Function.iterate_succ_apply' _ k x).symm
        have hu2 : quasiNewtonMap A F (u (k + 1)) = u (k + 2) :=
          (Function.iterate_succ_apply' _ (k + 1) x).symm
        rw [hu1, hu2] at hstep
        calc
          rectInfNorm (u (k + 2) - u (k + 1))
              ≤ ρ * rectInfNorm (u (k + 1) - u k) := hstep
          _ ≤ ρ * (ρ ^ k * rectInfNorm (u 1 - u 0)) := mul_le_mul_of_nonneg_left ih hρ0
          _ = ρ ^ (k + 1) * rectInfNorm (u 1 - u 0) := by ring
    have hu_cauchy : CauchySeq u := by
      refine cauchySeq_of_le_geometric ρ (2 * rectInfNorm (u 1 - u 0)) hρ1 fun k => ?_
      rw [dist_eq_norm]
      calc
        ‖u k - u (k + 1)‖ ≤ 2 * rectInfNorm (u k - u (k + 1)) := norm_le_two_mul_rectInfNorm _
        _ = 2 * rectInfNorm (u (k + 1) - u k) := by
          rw [← rectInfNorm_neg (u (k + 1) - u k), neg_sub]
        _ ≤ 2 * (ρ ^ k * rectInfNorm (u 1 - u 0)) :=
          mul_le_mul_of_nonneg_left (hu_step k) zero_le_two
        _ = 2 * rectInfNorm (u 1 - u 0) * ρ ^ k := by ring
    obtain ⟨xStar, hxStar_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
    have hxStar_box : xStar ∈ closedRectBox x r :=
      (isClosed_closedRectBox x r).mem_of_tendsto hxStar_lim (Filter.Eventually.of_forall hu_mem)
    have hxStar_fix : quasiNewtonMap A F xStar = xStar := by
      have hlim1 : Filter.Tendsto (fun k => quasiNewtonMap A F (u k)) Filter.atTop
          (nhds (quasiNewtonMap A F xStar)) := by
        rw [Metric.tendsto_atTop] at hxStar_lim ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hxStar_lim (ε / 2) (half_pos hε)
        refine ⟨N, fun k hk => ?_⟩
        have hdist_k := hN k hk
        rw [dist_eq_norm] at hdist_k ⊢
        calc
          ‖quasiNewtonMap A F (u k) - quasiNewtonMap A F xStar‖
              ≤ 2 * rectInfNorm (quasiNewtonMap A F (u k) - quasiNewtonMap A F xStar) :=
                norm_le_two_mul_rectInfNorm _
          _ ≤ 2 * (ρ * rectInfNorm (u k - xStar)) :=
                mul_le_mul_of_nonneg_left (hLip xStar hxStar_box (u k) (hu_mem k)) zero_le_two
          _ ≤ 2 * (1 * rectInfNorm (u k - xStar)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hρ1.le (rectInfNorm_nonneg _)) zero_le_two
          _ ≤ 2 * (1 * ‖u k - xStar‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (rectInfNorm_le_norm _) zero_le_one) zero_le_two
          _ < ε := by linarith
      have hlim2 : Filter.Tendsto (fun k => u (k + 1)) Filter.atTop (nhds xStar) :=
        hxStar_lim.comp (Filter.tendsto_add_atTop_nat 1)
      have heq_fn : (fun k => quasiNewtonMap A F (u k)) = (fun k => u (k + 1)) := by
        ext k i
        exact congrFun (Function.iterate_succ_apply' (quasiNewtonMap A F) k x).symm i
      rw [heq_fn] at hlim1
      exact tendsto_nhds_unique hlim1 hlim2
    refine ⟨xStar, ⟨hxStar_box, hxStar_fix⟩, fun y ⟨hy_box, hy_fix⟩ => ?_⟩
    have hd : rectInfNorm (y - xStar) ≤ ρ * rectInfNorm (y - xStar) := by
      simpa [hy_fix, hxStar_fix] using hLip xStar hxStar_box y hy_box
    have hzero : rectInfNorm (y - xStar) = 0 := by
      nlinarith [rectInfNorm_nonneg (y - xStar)]
    exact sub_eq_zero.mp (rectInfNorm_eq_zero.mp hzero)
  refine ⟨hρ0, hLip, hMaps, ?_⟩
  rcases hFix with ⟨xStar, ⟨hxStar_box, hxStar_fix⟩, huniq⟩
  have hFxStar : F xStar = 0 := by
    have hsub : xStar - A.mulVec (F xStar) = xStar := hxStar_fix
    have hmul0 : A.mulVec (F xStar) = 0 := sub_eq_self.mp hsub
    obtain ⟨uA, rfl⟩ := hA
    have hinv := congrArg (↑uA⁻¹ : Matrix (Fin n) (Fin n) ℂ).mulVec hmul0
    simpa [Matrix.mulVec_mulVec] using hinv
  have hdist : rectInfNorm (x - xStar) ≤ r * ρ := by
    rw [← rectInfNorm_neg (x - xStar), neg_sub, ← hxStar_fix]
    exact hMaps xStar hxStar_box
  refine ⟨xStar, ⟨hxStar_box, hFxStar, hdist⟩, fun y ⟨hy_box, hFy, _⟩ => ?_⟩
  apply huniq y ⟨hy_box, ?_⟩
  simp [quasiNewtonMap, hFy]

/-! ### Refinement algorithm -/

/-- State $(x, \tilde{r}, \tilde{A})$ tracked during `Refine`. -/
structure RefineState (n : ℕ) where
  /-- Current approximate root. -/
  x : Fin n → ℂ
  /-- Current certification radius. -/
  r : ℝ
  /-- Current preconditioner matrix $\tilde{A} \approx JF(x)^{-1}$. -/
  A : Matrix (Fin n) (Fin n) ℂ

/-- Single step of the first `while` loop of `Refine` (`\label{algo:meta_refine}`,
lines 289–296): when `KrawczykTest` fails, either halve $\tilde{r}$ (if
$\|\tilde{A} F(x)\| \le g \rho \tilde{r}$) or take a quasi-Newton step
$x \mapsto x - \tilde{A} F(x)$, and refresh $\tilde{A} = JF(x)^{-1}$. -/
noncomputable def refineInnerStep {n : ℕ} (F : (Fin n → ℂ) → (Fin n → ℂ))
    (JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ) (g ρ : ℝ) (st : RefineState n) :
    RefineState n :=
  if rectInfNorm (st.A.mulVec (F st.x)) ≤ g * ρ * st.r then
    { x := st.x, r := st.r / 2, A := (JF st.x)⁻¹ }
  else
    let x' := st.x - st.A.mulVec (F st.x)
    { x := x', r := st.r, A := (JF x')⁻¹ }

/-- Single step of the second radius-expansion `while` loop of `Refine`
(`\label{algo:meta_refine}`, lines 297–299): double $\tilde{r}$ whenever $2\tilde{r} \le 1$ and
the Krawczyk test passes at radius $2\tilde{r}$. -/
def refineExpandStep {n : ℕ} (st : RefineState n) : RefineState n :=
  { x := st.x, r := 2 * st.r, A := st.A }

/-- Valid terminating execution trace of `Refine` returning a
certified state $(x, \tilde{r}, \tilde{A})$ passing `krawczykTest` at tolerance $\rho$. -/
structure RefineRun {n : ℕ} (F : (Fin n → ℂ) → (Fin n → ℂ))
    (JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (enclosure : (Fin n → ℂ) → ℝ → Set (Matrix (Fin n) (Fin n) ℂ))
    (g ρ : ℝ) (init : RefineState n) where
  /-- Number of inner-loop steps (`line 289`). -/
  innerSteps : ℕ
  /-- Number of radius-expansion steps (`line 297`). -/
  expandSteps : ℕ
  /-- Non-singularity of the Jacobian at every evaluated inner iterate. -/
  nonsingular_inner : ∀ k < innerSteps,
    IsUnit (JF ((refineInnerStep F JF g ρ)^[k + 1] init).x)
  /-- Inner loop terminates at `innerSteps` with `krawczykTest` satisfied. -/
  inner_certified :
    let mid := (refineInnerStep F JF g ρ)^[innerSteps] init
    krawczykTest F mid.x mid.r mid.A (enclosure mid.x mid.r) ρ
  /-- Every expansion step keeps `2 * r ≤ 1` and passes `krawczykTest` at `2 * r`. -/
  expand_valid : ∀ k < expandSteps,
    let mid := (refineInnerStep F JF g ρ)^[innerSteps] init
    let st := refineExpandStep^[k] mid
    2 * st.r ≤ 1 ∧ krawczykTest F st.x (2 * st.r) st.A (enclosure st.x (2 * st.r)) ρ

/-- Final state output by a terminating `RefineRun`. -/
noncomputable def RefineRun.output {n : ℕ} {F : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {enclosure : (Fin n → ℂ) → ℝ → Set (Matrix (Fin n) (Fin n) ℂ)}
    {g ρ : ℝ} {init : RefineState n} (run : RefineRun F JF enclosure g ρ init) :
    RefineState n :=
  refineExpandStep^[run.expandSteps] ((refineInnerStep F JF g ρ)^[run.innerSteps] init)

private lemma isUnit_nonsing_inv_of_isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsUnit M) : IsUnit M⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  exact isUnit_iff_exists_inv.mpr ⟨M, Matrix.nonsing_inv_mul M hdet⟩

/-- Soundness postcondition of `Refine`: if `init` has positive
radius and invertible matrix $A$, and the inner loop maintains non-singular Jacobians, then the
output state $(x, \tilde{r}, \tilde{A})$ has $\tilde{r} > 0$, invertible $\tilde{A}$, and passes
`krawczykTest` at tolerance $\rho$. -/
theorem refineRun_postcondition {n : ℕ} {F : (Fin n → ℂ) → (Fin n → ℂ)}
    {JF : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {enclosure : (Fin n → ℂ) → ℝ → Set (Matrix (Fin n) (Fin n) ℂ)}
    {g ρ : ℝ} {init : RefineState n} (hr : 0 < init.r) (hA : IsUnit init.A)
    (run : RefineRun F JF enclosure g ρ init) :
    0 < run.output.r ∧ IsUnit run.output.A ∧
      krawczykTest F run.output.x run.output.r run.output.A
        (enclosure run.output.x run.output.r) ρ := by
  have hinner : ∀ k ≤ run.innerSteps,
      0 < ((refineInnerStep F JF g ρ)^[k] init).r ∧
      IsUnit ((refineInnerStep F JF g ρ)^[k] init).A := by
    intro k hk
    induction k with
    | zero => exact ⟨hr, hA⟩
    | succ k ih =>
      obtain ⟨hrk, _⟩ := ih (Nat.le_of_succ_le hk)
      have hns := run.nonsingular_inner k (Nat.lt_of_succ_le hk)
      rw [Function.iterate_succ_apply']
      set st := (refineInnerStep F JF g ρ)^[k] init
      have hst_next : (refineInnerStep F JF g ρ st).x =
          ((refineInnerStep F JF g ρ)^[k + 1] init).x := by
        rw [Function.iterate_succ_apply']
      have hns' : IsUnit (JF (refineInnerStep F JF g ρ st).x) := hst_next ▸ hns
      refine ⟨?_, ?_⟩
      · simp only [refineInnerStep]
        split_ifs
        · exact half_pos hrk
        · exact hrk
      · by_cases hcond : rectInfNorm (st.A.mulVec (F st.x)) ≤ g * ρ * st.r
        · have hx_eq : (refineInnerStep F JF g ρ st).x = st.x := by
            simp [refineInnerStep, hcond]
          have hA_eq : (refineInnerStep F JF g ρ st).A = (JF st.x)⁻¹ := by
            simp [refineInnerStep, hcond]
          rw [hA_eq]
          exact isUnit_nonsing_inv_of_isUnit (hx_eq ▸ hns')
        · have hx_eq : (refineInnerStep F JF g ρ st).x = st.x - st.A.mulVec (F st.x) := by
            simp [refineInnerStep, hcond]
          have hA_eq : (refineInnerStep F JF g ρ st).A =
              (JF (st.x - st.A.mulVec (F st.x)))⁻¹ := by
            simp [refineInnerStep, hcond]
          rw [hA_eq]
          exact isUnit_nonsing_inv_of_isUnit (hx_eq ▸ hns')
  let mid := (refineInnerStep F JF g ρ)^[run.innerSteps] init
  obtain ⟨hmid_r, hmid_A⟩ := hinner run.innerSteps le_rfl
  have hexp : ∀ k ≤ run.expandSteps,
      0 < (refineExpandStep^[k] mid).r ∧
      IsUnit (refineExpandStep^[k] mid).A ∧
      krawczykTest F (refineExpandStep^[k] mid).x (refineExpandStep^[k] mid).r
        (refineExpandStep^[k] mid).A
        (enclosure (refineExpandStep^[k] mid).x (refineExpandStep^[k] mid).r) ρ := by
    intro k hk
    induction k with
    | zero => exact ⟨hmid_r, hmid_A, run.inner_certified⟩
    | succ k ih =>
      obtain ⟨hrk, hAk, _⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨_, hcert⟩ := run.expand_valid k (Nat.lt_of_succ_le hk)
      rw [Function.iterate_succ_apply']
      exact ⟨mul_pos zero_lt_two hrk, hAk, hcert⟩
  exact hexp run.expandSteps le_rfl

end Papers.arxiv_2603_17288
