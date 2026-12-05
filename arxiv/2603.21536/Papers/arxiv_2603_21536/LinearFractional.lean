module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Singularity for
   graph-directed conjugate equations indexed by a two-vertex digraph", arXiv:2603.21536,
   https://arxiv.org/abs/2603.21536v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21536.Singularity
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.NumberTheory.Equidistribution.NormalNumber
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Linear Fractional Case (Section 4)

This module formalizes the linear fractional setting of Section 4 of Kazuki
Okamura, *Singularity for graph-directed conjugate equations indexed by a two-vertex digraph*
(`arXiv:2603.21536v1`), up through Theorem `\label{thm:LF}` and Remark (i). (Remark (ii) on the
admissible parameter domain in the $(c_{0,0}, c_{1,1})$-plane is formalized in
`Papers.arxiv-2603.21536.LinearFractionalDomain`.)

## Main declarations

* `mobiusMap`, `IsClassM`: linear fractional transformation $\Phi(A; x) = (ax + b)/(cx + d)$ and
  matrix class $\mathscr{M}$.
* `one_isClassM`, `not_isPhiContractionOn_mobiusMap_one`,
  `IsClassM.isPhiContractionOn_of_ne_smul_one`: boundary witness $I_2 \in \mathscr{M}$ (where
  $\Phi(I_2; x) = x$ is not a $\phi$-contraction) and complete proof that $\Phi(A; \cdot)$ is a
  strictly increasing $\phi$-contraction on $[0, 1]$ for every $A \in \mathscr{M}$ not a scalar
  multiple of $I_2$.
* `IsLFCompatibleSystem`, `lfDyadicSource`, `lfTargetMap`,
  `IsLFCompatibleSystem.exists_isCompatibleSystem`, `lfAlpha`: compatible LF target systems,
  joint comparison function existence with the dyadic source system `\eqref{eq:def-f-dyadic}`,
  and fixed-point parameters $\alpha_i$ (`\eqref{eq:def-alpha}`).
* `lf_conjSol_isSingular`, `lf_conjSol_eq_rational`, `lf_conjSol_eq_rational_normalized`,
  `lf_conjSol_singleIndexed`: singularity/smoothness dichotomy and
  single-indexed specialization (Remark (i)).

## Source correspondence

* `singu-gdR-arXiv-v1.tex`:
  * Class $\mathscr{M}$ and $\Phi(A; x)$ (lines 313–321) — `mobiusMap`, `IsClassM`,
    `IsClassM.isPhiContractionOn_of_ne_smul_one`
  * `\label{eq:def-f-dyadic}`, `\label{eq:compatible-LF}` —
    `lfDyadicSource`, `IsLFCompatibleSystem`
  * `\label{eq:def-alpha}` — `lfAlpha`
  * `\label{thm:LF}`, `\label{eq:solution-ac}` — `lf_conjSol_isSingular`,
    `lf_conjSol_eq_rational`, `lf_conjSol_eq_rational_normalized`
  * Remark (i) (line 498) — `lf_conjSol_singleIndexed`

## Formalization Notes

* Line 317: the statement "If $A \in \mathscr{M}$, then ... $\Phi(A; x)$ is a
  strictly increasing weak contraction with some comparison function on $[0, 1]$" omits the
  exclusion of scalar multiples of the identity matrix ($b = c = 0$, $a = d > 0$): $I_2 \in
  \mathscr{M}$ has $\Phi(I_2; x) = x$, which admits no comparison function (`one_isClassM`,
  `not_isPhiContractionOn_mobiusMap_one`). Under `IsLFCompatibleSystem`, $b_{i,1} > 0$ and
  $a_{i,0} < c_{i,0} + d_{i,0}$ exclude scalar multiples of $I_2$ automatically.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2603_21536

private lemma fin_two_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  omega

/-! ### Möbius transformations and matrix class $\mathscr{M}$ -/

section MobiusAndClassM

/-- Linear fractional (Möbius) transformation $\Phi(A; x) = (a x + b) / (c x + d)$ associated
with a real $2 \times 2$ matrix $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$. -/
noncomputable def mobiusMap (A : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) : ℝ :=
  (A 0 0 * x + A 0 1) / (A 1 0 * x + A 1 1)

/-- Unfolding identity for `mobiusMap`. -/
theorem mobiusMap_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    mobiusMap A = fun x : ℝ ↦ (A 0 0 * x + A 0 1) / (A 1 0 * x + A 1 1) :=
  rfl

/-- Evaluation formula for `mobiusMap`. -/
@[simp]
theorem mobiusMap_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    mobiusMap A x = (A 0 0 * x + A 0 1) / (A 1 0 * x + A 1 1) :=
  rfl

/-- Scaling a matrix by a nonzero constant preserves its Möbius transformation:
$\Phi(c A; x) = \Phi(A; x)$ for $c \ne 0$. -/
theorem mobiusMap_smul {c : ℝ} (hc : c ≠ 0) (A : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) :
    mobiusMap (c • A) x = mobiusMap A x := by
  simp only [mobiusMap_apply, Matrix.smul_apply, smul_eq_mul]
  have hnum : c * A 0 0 * x + c * A 0 1 = c * (A 0 0 * x + A 0 1) := by ring
  have hden : c * A 1 0 * x + c * A 1 1 = c * (A 1 0 * x + A 1 1) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hc]

/-- Difference identity $\Phi(A; x) - \Phi(A; y) = \det(A)(x - y) / ((cx + d)(cy + d))$. -/
theorem mobiusMap_sub_mobiusMap (A : Matrix (Fin 2) (Fin 2) ℝ) {x y : ℝ}
    (hx : A 1 0 * x + A 1 1 ≠ 0) (hy : A 1 0 * y + A 1 1 ≠ 0) :
    mobiusMap A x - mobiusMap A y =
      A.det * (x - y) / ((A 1 0 * x + A 1 1) * (A 1 0 * y + A 1 1)) := by
  simp only [mobiusMap_apply, Matrix.det_fin_two]
  rw [div_sub_div _ _ hx hy, div_eq_div_iff (mul_ne_zero hx hy) (mul_ne_zero hx hy)]
  ring

/-- Composition law $\Phi(A B; x) = \Phi(A; \Phi(B; x))$ whenever both denominators are nonzero. -/
theorem mobiusMap_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) {x : ℝ}
    (hB : B 1 0 * x + B 1 1 ≠ 0) (hAB : (A * B) 1 0 * x + (A * B) 1 1 ≠ 0) :
    mobiusMap (A * B) x = mobiusMap A (mobiusMap B x) := by
  simp only [mobiusMap_apply, Matrix.mul_apply, Fin.sum_univ_two] at hAB ⊢
  have hdenA : A 1 0 * ((B 0 0 * x + B 0 1) / (B 1 0 * x + B 1 1)) + A 1 1 ≠ 0 := by
    intro h0
    apply hAB
    have hmul := congrArg (· * (B 1 0 * x + B 1 1)) h0
    simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hB, zero_mul] at hmul
    linarith
  rw [div_eq_div_iff hAB hdenA]
  field_simp [hB]
  ring

/-- A $2 \times 2$ real matrix $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ belongs to
class $\mathscr{M}$ if $0 < a + b \le c + d$, $d > b \ge 0$, $ad - bc > 0$, and
$\sqrt{ad - bc} \le \min\{d, c + d\}$. -/
def IsClassM (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  0 < A 0 0 + A 0 1 ∧ A 0 0 + A 0 1 ≤ A 1 0 + A 1 1 ∧
    0 ≤ A 0 1 ∧ A 0 1 < A 1 1 ∧ 0 < A.det ∧
    Real.sqrt A.det ≤ min (A 1 1) (A 1 0 + A 1 1)

/-- Unfolding identity for `IsClassM`. -/
theorem isClassM_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsClassM A =
      (0 < A 0 0 + A 0 1 ∧ A 0 0 + A 0 1 ≤ A 1 0 + A 1 1 ∧
        0 ≤ A 0 1 ∧ A 0 1 < A 1 1 ∧ 0 < A.det ∧
        Real.sqrt A.det ≤ min (A 1 1) (A 1 0 + A 1 1)) :=
  rfl

/-- Unfolding characterization of `IsClassM`. -/
@[simp]
theorem isClassM_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    IsClassM A ↔
      0 < A 0 0 + A 0 1 ∧ A 0 0 + A 0 1 ≤ A 1 0 + A 1 1 ∧
        0 ≤ A 0 1 ∧ A 0 1 < A 1 1 ∧ 0 < A.det ∧
        Real.sqrt A.det ≤ min (A 1 1) (A 1 0 + A 1 1) :=
  Iff.rfl

/-- Positivity of $d$ for $A \in \mathscr{M}$. -/
theorem IsClassM.d_pos {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsClassM A) : 0 < A 1 1 :=
  lt_of_le_of_lt hA.2.2.1 hA.2.2.2.1

/-- Positivity of $c + d$ for $A \in \mathscr{M}$. -/
theorem IsClassM.c_add_d_pos {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsClassM A) :
    0 < A 1 0 + A 1 1 :=
  lt_of_lt_of_le hA.1 hA.2.1

/-- Positivity of the denominator $c x + d$ on $[0, 1]$ for $A \in \mathscr{M}$
(`\eqref{eq:cd-posi}`). -/
theorem IsClassM.denom_pos_of_mem_Icc {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsClassM A)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < A 1 0 * x + A 1 1 := by
  have hd : 0 < A 1 1 := hA.d_pos
  have hcd : 0 < A 1 0 + A 1 1 := hA.c_add_d_pos
  have hid : A 1 0 * x + A 1 1 = (1 - x) * A 1 1 + x * (A 1 0 + A 1 1) := by ring
  rw [hid]
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · linarith
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hx.2) hd.le) (mul_pos hxpos hcd)

/-- $\Phi(A; \cdot)$ maps $[0, 1]$ into $[0, 1]$ for $A \in \mathscr{M}$. -/
theorem IsClassM.mapsTo {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsClassM A) :
    Set.MapsTo (mobiusMap A) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
  intro x hx
  have hden : 0 < A 1 0 * x + A 1 1 := hA.denom_pos_of_mem_Icc hx
  have hnum_nn : 0 ≤ A 0 0 * x + A 0 1 := by
    have hb : 0 ≤ A 0 1 := hA.2.2.1
    have hab : 0 < A 0 0 + A 0 1 := hA.1
    have hid : A 0 0 * x + A 0 1 = (1 - x) * A 0 1 + x * (A 0 0 + A 0 1) := by ring
    rw [hid]
    nlinarith [hx.1, hx.2]
  have hnum_le : A 0 0 * x + A 0 1 ≤ A 1 0 * x + A 1 1 := by
    have hbd : A 0 1 < A 1 1 := hA.2.2.2.1
    have habcd : A 0 0 + A 0 1 ≤ A 1 0 + A 1 1 := hA.2.1
    have hid1 : A 0 0 * x + A 0 1 = (1 - x) * A 0 1 + x * (A 0 0 + A 0 1) := by ring
    have hid2 : A 1 0 * x + A 1 1 = (1 - x) * A 1 1 + x * (A 1 0 + A 1 1) := by ring
    rw [hid1, hid2]
    nlinarith [hx.1, hx.2]
  exact ⟨div_nonneg hnum_nn hden.le, (div_le_one hden).mpr hnum_le⟩

/-- $\Phi(A; \cdot)$ is strictly increasing on $[0, 1]$ for $A \in \mathscr{M}$. -/
theorem IsClassM.strictMonoOn {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsClassM A) :
    StrictMonoOn (mobiusMap A) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [← sub_pos, mobiusMap_sub_mobiusMap A
    (hA.denom_pos_of_mem_Icc hy).ne' (hA.denom_pos_of_mem_Icc hx).ne']
  exact div_pos (mul_pos hA.2.2.2.2.1 (sub_pos.mpr hxy))
    (mul_pos (hA.denom_pos_of_mem_Icc hy) (hA.denom_pos_of_mem_Icc hx))

/-- The $2 \times 2$ identity matrix $I_2$ belongs to $\mathscr{M}$. -/
theorem one_isClassM : IsClassM (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [isClassM_iff]
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.det_one, Real.sqrt_one]
  norm_num

/-- Erratum witness for `\label{sec:LF}` line 317: $\Phi(I_2; x) = x$ is not a $\phi$-contraction
on $[0, 1]$ for any comparison function $\phi$. -/
theorem not_isPhiContractionOn_mobiusMap_one :
    ¬ ∃ φ : ℝ → ℝ, IsPhiContractionOn φ (mobiusMap (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  rintro ⟨φ, hφ⟩
  have h1 := hφ.abs_sub_le ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  simp only [mobiusMap_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), one_mul, add_zero, zero_mul,
    sub_zero, abs_one] at h1
  norm_num at h1
  exact lt_irrefl (1 : ℝ) (lt_of_le_of_lt h1 (hφ.isComparisonFunction.apply_lt_self zero_lt_one))

private noncomputable def scaledRatComparison (α t : ℝ) : ℝ :=
  t / (α * t + 1)

private lemma isComparisonFunction_scaledRatComparison {α : ℝ} (hα : 0 < α) :
    IsComparisonFunction (scaledRatComparison α) := by
  have hiter : ∀ (n : ℕ) {t : ℝ}, 0 ≤ t →
      ((scaledRatComparison α)^[n]) t = t / ((n : ℝ) * α * t + 1) := by
    intro n
    induction n with
    | zero => intro t _; simp
    | succ k ih =>
      intro t ht
      rw [Function.iterate_succ_apply', ih ht]
      simp only [scaledRatComparison]
      have hden : (k : ℝ) * α * t + 1 ≠ 0 := by positivity
      field_simp [hden]
      push_cast
      ring
  refine ⟨fun t (ht : 0 ≤ t) ↦ by simp only [Set.mem_Ici, scaledRatComparison]; positivity,
    fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy ↦ ?_, fun t ht ↦ ?_⟩
  · simp only [scaledRatComparison]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [funext fun n ↦ hiter n ht.le]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul α⁻¹)
      (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    have hmul : α⁻¹ * (n : ℝ)⁻¹ * ((n : ℝ) * α * t + 1) = t + α⁻¹ * (n : ℝ)⁻¹ := by
      field_simp [hα.ne', hn_pos.ne']
    rw [hmul]
    linarith [show (0 : ℝ) ≤ α⁻¹ * (n : ℝ)⁻¹ by positivity]

private lemma denom_prod_ge_of_isClassM {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsClassM A)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    let m := min (A 1 1) (A 1 0 + A 1 1)
    m * (m + |A 1 0| * |x - y|) ≤ (A 1 0 * x + A 1 1) * (A 1 0 * y + A 1 1) := by
  intro m
  have hm_pos : 0 < m := lt_min hA.d_pos hA.c_add_d_pos
  have hdx : m ≤ A 1 0 * x + A 1 1 := by
    have hm1 : m ≤ A 1 1 := min_le_left _ _
    have hm2 : m ≤ A 1 0 + A 1 1 := min_le_right _ _
    have hid : A 1 0 * x + A 1 1 = (1 - x) * A 1 1 + x * (A 1 0 + A 1 1) := by ring
    rw [hid]
    nlinarith [hx.1, hx.2]
  have hdy : m ≤ A 1 0 * y + A 1 1 := by
    have hm1 : m ≤ A 1 1 := min_le_left _ _
    have hm2 : m ≤ A 1 0 + A 1 1 := min_le_right _ _
    have hid : A 1 0 * y + A 1 1 = (1 - y) * A 1 1 + y * (A 1 0 + A 1 1) := by ring
    rw [hid]
    nlinarith [hy.1, hy.2]
  have hdiff : |A 1 0| * |x - y| ≤
      max (A 1 0 * x + A 1 1) (A 1 0 * y + A 1 1) -
        min (A 1 0 * x + A 1 1) (A 1 0 * y + A 1 1) := by
    rw [← abs_mul]
    have heq : A 1 0 * (x - y) = (A 1 0 * x + A 1 1) - (A 1 0 * y + A 1 1) := by ring
    rw [heq]
    rcases le_total (A 1 0 * x + A 1 1) (A 1 0 * y + A 1 1) with hle | hge
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_right hle, min_eq_left hle]
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hge), max_eq_left hge, min_eq_right hge]
  have hmin : m ≤ min (A 1 0 * x + A 1 1) (A 1 0 * y + A 1 1) := le_min hdx hdy
  have hmax : m + |A 1 0| * |x - y| ≤ max (A 1 0 * x + A 1 1) (A 1 0 * y + A 1 1) := by
    linarith [hdiff, hmin]
  have hprod_eq : (A 1 0 * x + A 1 1) * (A 1 0 * y + A 1 1) =
      min (A 1 0 * x + A 1 1) (A 1 0 * y + A 1 1) *
        max (A 1 0 * x + A 1 1) (A 1 0 * y + A 1 1) := by
    rcases le_total (A 1 0 * x + A 1 1) (A 1 0 * y + A 1 1) with hle | hge
    · rw [min_eq_left hle, max_eq_right hle]
    · rw [min_eq_right hge, max_eq_left hge, mul_comm]
  rw [hprod_eq]
  exact mul_le_mul hmin hmax (by positivity) (hm_pos.le.trans hmin)

private lemma isPhiContractionOn_of_ne_smul_one_aux {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsClassM A)
    (hne : A ≠ A 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    ∃ φ : ℝ → ℝ, IsPhiContractionOn φ (mobiusMap A) ∧ ContinuousOn φ (Set.Ici 0) := by
  by_cases hc : A 1 0 = 0
  · have hd_pos : 0 < A 1 1 := hA.d_pos
    have ha_pos : 0 < A 0 0 := by
      have hdet := hA.2.2.2.2.1
      rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
      exact pos_of_mul_pos_left hdet hd_pos.le
    have ha_le_d : A 0 0 ≤ A 1 1 := by
      have habcd := hA.2.1
      rw [hc, zero_add] at habcd
      linarith [hA.2.2.1]
    have ha_lt_d : A 0 0 < A 1 1 := by
      refine lt_of_le_of_ne ha_le_d fun had ↦ hne ?_
      have hb0 : A 0 1 = 0 := by
        have habcd := hA.2.1
        rw [hc, zero_add, had] at habcd
        linarith [hA.2.2.1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hc, hb0, had]
    refine ⟨fun t ↦ (A 0 0 / A 1 1) * t,
      ⟨isComparisonFunction_const_mul (div_nonneg ha_pos.le hd_pos.le)
        ((div_lt_one hd_pos).mpr ha_lt_d), fun x hx y hy ↦ ?_⟩,
      continuousOn_const.mul continuousOn_id⟩
    rw [mobiusMap_sub_mobiusMap A
      (hA.denom_pos_of_mem_Icc hx).ne' (hA.denom_pos_of_mem_Icc hy).ne']
    simp only [Matrix.det_fin_two, hc, zero_mul, zero_add, mul_zero, sub_zero]
    rw [abs_div, abs_mul, abs_of_pos (mul_pos ha_pos hd_pos), abs_of_pos (mul_pos hd_pos hd_pos)]
    have hdiv_eq : A 0 0 * A 1 1 * |x - y| / (A 1 1 * A 1 1) = A 0 0 / A 1 1 * |x - y| := by
      field_simp [hd_pos.ne']
    exact hdiv_eq.le
  · set m : ℝ := min (A 1 1) (A 1 0 + A 1 1)
    have hm_pos : 0 < m := lt_min hA.d_pos hA.c_add_d_pos
    have hdet_pos : 0 < A.det := hA.2.2.2.2.1
    have hdet_le : A.det ≤ m ^ 2 := by
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hA.2.2.2.2.2
      rwa [Real.mul_self_sqrt hdet_pos.le, ← sq] at hsq
    have hα : 0 < |A 1 0| / m := div_pos (abs_pos.mpr hc) hm_pos
    refine ⟨scaledRatComparison (|A 1 0| / m),
      ⟨isComparisonFunction_scaledRatComparison hα, fun x hx y hy ↦ ?_⟩,
      continuousOn_id.div ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
        fun t (ht : 0 ≤ t) ↦ by positivity⟩
    rw [mobiusMap_sub_mobiusMap A
      (hA.denom_pos_of_mem_Icc hx).ne' (hA.denom_pos_of_mem_Icc hy).ne',
      abs_div, abs_mul, abs_of_pos hdet_pos,
      abs_of_pos (mul_pos (hA.denom_pos_of_mem_Icc hx) (hA.denom_pos_of_mem_Icc hy))]
    have hden_ge := denom_prod_ge_of_isClassM hA hx hy
    have hden_pos : 0 < m * (m + |A 1 0| * |x - y|) := by positivity
    calc
      A.det * |x - y| / ((A 1 0 * x + A 1 1) * (A 1 0 * y + A 1 1))
        ≤ m ^ 2 * |x - y| / (m * (m + |A 1 0| * |x - y|)) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right hdet_le (abs_nonneg _)) hden_pos hden_ge
      _ = scaledRatComparison (|A 1 0| / m) |x - y| := by
          simp only [scaledRatComparison]
          field_simp [hm_pos.ne']
          ring

/-- Corrected Lemma 2.9 of Okamura (2024): every matrix $A \in \mathscr{M}$ that is not a scalar
multiple of $I_2$ defines a $\phi$-contraction $\Phi(A; \cdot)$ on $[0, 1]$ for some comparison
function $\phi$. -/
theorem IsClassM.isPhiContractionOn_of_ne_smul_one {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsClassM A)
    (hne : A ≠ A 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    ∃ φ : ℝ → ℝ, IsPhiContractionOn φ (mobiusMap A) :=
  let ⟨φ, hφ, _⟩ := isPhiContractionOn_of_ne_smul_one_aux hA hne
  ⟨φ, hφ⟩

end MobiusAndClassM

/-! ### LF compatible systems and $\alpha_i$ invariants -/

section LFSystems

/-- A doubly-indexed family of matrices
$A : \mathrm{Fin}\, 2 \to \mathrm{Fin}\, 2 \to M_2(\mathbb{R})$ defines an
*LF compatible system* if each $A_{i,j} \in \mathscr{M}$ and `\eqref{eq:compatible-LF}` holds:
$0 = b_{i,0} < a_{i,0}/(c_{i,0} + d_{i,0}) = b_{i,1}/d_{i,1} <
(a_{i,1} + b_{i,1})/(c_{i,1} + d_{i,1}) = 1$. -/
def IsLFCompatibleSystem (A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∀ i j : Fin 2, IsClassM (A i j)) ∧
    ∀ i : Fin 2,
      A i 0 0 1 = 0 ∧
        A i 0 0 0 / (A i 0 1 0 + A i 0 1 1) = A i 1 0 1 / A i 1 1 1 ∧
        A i 1 0 0 + A i 1 0 1 = A i 1 1 0 + A i 1 1 1

/-- Unfolding identity for `IsLFCompatibleSystem`. -/
theorem isLFCompatibleSystem_def (A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    IsLFCompatibleSystem A =
      ((∀ i j : Fin 2, IsClassM (A i j)) ∧
        ∀ i : Fin 2,
          A i 0 0 1 = 0 ∧
            A i 0 0 0 / (A i 0 1 0 + A i 0 1 1) = A i 1 0 1 / A i 1 1 1 ∧
            A i 1 0 0 + A i 1 0 1 = A i 1 1 0 + A i 1 1 1) :=
  rfl

/-- Unfolding characterization of `IsLFCompatibleSystem`. -/
@[simp]
theorem isLFCompatibleSystem_iff {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} :
    IsLFCompatibleSystem A ↔
      (∀ i j : Fin 2, IsClassM (A i j)) ∧
        ∀ i : Fin 2,
          A i 0 0 1 = 0 ∧
            A i 0 0 0 / (A i 0 1 0 + A i 0 1 1) = A i 1 0 1 / A i 1 1 1 ∧
            A i 1 0 0 + A i 1 0 1 = A i 1 1 0 + A i 1 1 1 :=
  Iff.rfl

/-- Strict positivity $a_{i,0} > 0$ in an LF compatible system. -/
theorem IsLFCompatibleSystem.a0_pos {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsLFCompatibleSystem A) (i : Fin 2) : 0 < A i 0 0 0 := by
  have h1 := (hA.1 i 0).1
  rw [(hA.2 i).1, add_zero] at h1
  exact h1

/-- Strict positivity $b_{i,1} > 0$ in an LF compatible system. -/
theorem IsLFCompatibleSystem.b1_pos {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsLFCompatibleSystem A) (i : Fin 2) : 0 < A i 1 0 1 := by
  have hgl := (hA.2 i).2.1
  have hpos0 : 0 < A i 0 0 0 / (A i 0 1 0 + A i 0 1 1) :=
    div_pos (hA.a0_pos i) (hA.1 i 0).c_add_d_pos
  rw [hgl] at hpos0
  exact (div_pos_iff_of_pos_right (hA.1 i 1).d_pos).mp hpos0

/-- Strict inequality $a_{i,0} < c_{i,0} + d_{i,0}$ in an LF compatible system. -/
theorem IsLFCompatibleSystem.a0_lt_c0_add_d0 {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsLFCompatibleSystem A) (i : Fin 2) :
    A i 0 0 0 < A i 0 1 0 + A i 0 1 1 := by
  have hcd0 : 0 < A i 0 1 0 + A i 0 1 1 := (hA.1 i 0).c_add_d_pos
  have hlt1 : A i 1 0 1 / A i 1 1 1 < 1 :=
    (div_lt_one (hA.1 i 1).d_pos).mpr (hA.1 i 1).2.2.2.1
  rw [← (hA.2 i).2.1, div_lt_one hcd0] at hlt1
  exact hlt1

/-- None of the four matrices $A_{i,j}$ in an LF compatible system is a scalar multiple of $I_2$. -/
theorem IsLFCompatibleSystem.ne_smul_one {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsLFCompatibleSystem A) (i j : Fin 2) :
    A i j ≠ A i j 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rcases fin_two_cases j with rfl | rfl
  · intro heq
    have hc0 : A i 0 1 0 = 0 := by
      have h := congrFun (congrFun heq 1) 0
      simpa using h
    have hd0 : A i 0 1 1 = A i 0 0 0 := by
      have h := congrFun (congrFun heq 1) 1
      simpa using h
    linarith [hA.a0_lt_c0_add_d0 i]
  · intro heq
    have hb0 : A i 1 0 1 = 0 := by
      have h := congrFun (congrFun heq 0) 1
      simpa using h
    linarith [hA.b1_pos i]

/-- Dyadic source system `\eqref{eq:def-f-dyadic}`: $f_{i,0}(x) = x/2$ and
$f_{i,1}(x) = (x + 1)/2$. -/
noncomputable def lfDyadicSource (_i j : Fin 2) (x : ℝ) : ℝ :=
  if j = 0 then x / 2 else (x + 1) / 2

/-- Target system $g_{i,j}(x) = \Phi(A_{i,j}; x)$ induced by a $2 \times 2$ matrix family $A$. -/
noncomputable def lfTargetMap (A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2)
    (x : ℝ) : ℝ :=
  mobiusMap (A i j) x

/-- Evaluation formula for `lfTargetMap`. -/
@[simp]
theorem lfTargetMap_apply (A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) (x : ℝ) :
    lfTargetMap A i j x = mobiusMap (A i j) x :=
  rfl

/-- Joint compatibility: for any dyadic source system $f$ satisfying $f_{i,0}(x) = x/2$ and
$f_{i,1}(x) = (x + 1)/2$ and any LF compatible system $A$, there exists a common comparison
function $\phi$ making both $f$ and $g_{i,j} = \Phi(A_{i,j}; \cdot)$ compatible systems. -/
theorem IsLFCompatibleSystem.exists_isCompatibleSystem
    {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} (hA : IsLFCompatibleSystem A)
    {f : Fin 2 → Fin 2 → ℝ → ℝ}
    (hf0 : ∀ i : Fin 2, ∀ x : ℝ, f i 0 x = x / 2)
    (hf1 : ∀ i : Fin 2, ∀ x : ℝ, f i 1 x = (x + 1) / 2) :
    ∃ φ : ℝ → ℝ, IsCompatibleSystem φ f ∧ IsCompatibleSystem φ (lfTargetMap A) := by
  have hex : ∀ p : Fin 2 × Fin 2, ∃ φp : ℝ → ℝ,
      IsPhiContractionOn φp (mobiusMap (A p.1 p.2)) ∧ ContinuousOn φp (Set.Ici 0) :=
    fun p ↦ isPhiContractionOn_of_ne_smul_one_aux (hA.1 p.1 p.2) (hA.ne_smul_one p.1 p.2)
  choose ψ hψ hψ_cont using hex
  let φ : ℝ → ℝ := fun t ↦ max ((1 / 2 : ℝ) * t)
    (max (max (ψ (0, 0) t) (ψ (0, 1) t)) (max (ψ (1, 0) t) (ψ (1, 1) t)))
  have hhalf : IsComparisonFunction (fun t : ℝ ↦ (1 / 2 : ℝ) * t) :=
    isComparisonFunction_const_mul (by norm_num) (by norm_num)
  have hφ_zero : φ 0 = 0 := by
    simp [φ, (hψ _).isComparisonFunction.map_zero]
  have hhalf_cont : ContinuousOn (fun t : ℝ ↦ (1 / 2 : ℝ) * t) (Set.Ici 0) :=
    continuousOn_const.mul continuousOn_id
  have hφ_cont_Ici : ContinuousOn φ (Set.Ici 0) := fun t ht ↦
    (hhalf_cont t ht).max
      ((((hψ_cont (0, 0) t ht).max (hψ_cont (0, 1) t ht))).max
        (((hψ_cont (1, 0) t ht).max (hψ_cont (1, 1) t ht))))
  have hφ_comp : IsComparisonFunction φ := by
    refine ⟨fun t (ht : 0 ≤ t) ↦ ?_, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy ↦ ?_, fun t ht ↦ ?_⟩
    · exact le_max_of_le_left (hhalf.apply_nonneg ht)
    · refine max_le_max (hhalf.monotoneOn hx hy hxy) (max_le_max ?_ ?_)
      · exact max_le_max ((hψ (0, 0)).isComparisonFunction.monotoneOn hx hy hxy)
          ((hψ (0, 1)).isComparisonFunction.monotoneOn hx hy hxy)
      · exact max_le_max ((hψ (1, 0)).isComparisonFunction.monotoneOn hx hy hxy)
          ((hψ (1, 1)).isComparisonFunction.monotoneOn hx hy hxy)
    · have hφ_lt : ∀ s > 0, φ s < s := fun s hs ↦ by
        simp only [φ, max_lt_iff]
        exact ⟨hhalf.apply_lt_self hs,
          ⟨⟨(hψ (0, 0)).isComparisonFunction.apply_lt_self hs,
            (hψ (0, 1)).isComparisonFunction.apply_lt_self hs⟩,
          ⟨(hψ (1, 0)).isComparisonFunction.apply_lt_self hs,
            (hψ (1, 1)).isComparisonFunction.apply_lt_self hs⟩⟩⟩
      by_contra hnot
      have hnonneg : ∀ n : ℕ, 0 ≤ (φ^[n]) t := by
        intro n
        induction n with
        | zero => exact ht.le
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact le_max_of_le_left (hhalf.apply_nonneg ih)
      have hanti : Antitone (fun n : ℕ ↦ (φ^[n]) t) :=
        antitone_nat_of_succ_le fun n ↦ by
          rw [Function.iterate_succ_apply']
          rcases eq_or_lt_of_le (hnonneg n) with h0 | hpos
          · rw [← h0, hφ_zero]
          · exact (hφ_lt _ hpos).le
      let L : ℝ := ⨅ n : ℕ, (φ^[n]) t
      have hL : Tendsto (fun n : ℕ ↦ (φ^[n]) t) atTop (nhds L) :=
        tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact hnonneg n⟩
      have hL_nonneg : 0 ≤ L := le_ciInf fun n ↦ hnonneg n
      have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg fun h0 ↦ hnot (h0 ▸ hL)
      have hcont_at : ContinuousAt φ L := hφ_cont_Ici.continuousAt (Ici_mem_nhds hL_pos)
      have hL1 : Tendsto (fun n : ℕ ↦ (φ^[n + 1]) t) atTop (nhds L) :=
        (tendsto_add_atTop_iff_nat 1).mpr hL
      have hL2 : Tendsto (fun n : ℕ ↦ (φ^[n + 1]) t) atTop (nhds (φ L)) := by
        simp_rw [Function.iterate_succ_apply']
        exact hcont_at.tendsto.comp hL
      have hfix : φ L = L := tendsto_nhds_unique hL2 hL1
      linarith [hφ_lt L hL_pos]
  refine ⟨φ, ⟨hφ_comp, ?_, ?_, ?_, ?_⟩, ⟨hφ_comp, ?_, ?_, ?_, ?_⟩⟩
  · intro i j x hx
    rcases fin_two_cases j with rfl | rfl
    · rw [hf0]; constructor <;> linarith [hx.1, hx.2]
    · rw [hf1]; constructor <;> linarith [hx.1, hx.2]
  · intro i j x _ y _ hxy
    rcases fin_two_cases j with rfl | rfl
    · rw [hf0, hf0]; linarith
    · rw [hf1, hf1]; linarith
  · intro i j
    refine ⟨hφ_comp, fun x _ y _ ↦ ?_⟩
    rcases fin_two_cases j with rfl | rfl
    · rw [hf0, hf0]
      have habs : |x / 2 - y / 2| = (1 / 2 : ℝ) * |x - y| := by
        rw [show x / 2 - y / 2 = (1 / 2 : ℝ) * (x - y) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [habs]
      exact le_max_left _ _
    · rw [hf1, hf1]
      have habs : |(x + 1) / 2 - (y + 1) / 2| = (1 / 2 : ℝ) * |x - y| := by
        rw [show (x + 1) / 2 - (y + 1) / 2 = (1 / 2 : ℝ) * (x - y) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [habs]
      exact le_max_left _ _
  · intro i
    rw [hf0, hf0, hf1, hf1]
    norm_num
  · intro i j
    exact (hA.1 i j).mapsTo
  · intro i j
    exact (hA.1 i j).strictMonoOn
  · intro i j
    refine ⟨hφ_comp, fun x hx y hy ↦ ?_⟩
    have hle := (hψ (i, j)).abs_sub_le hx hy
    fin_cases i <;> fin_cases j
    · exact hle.trans (le_max_of_le_right (le_max_of_le_left (le_max_left _ _)))
    · exact hle.trans (le_max_of_le_right (le_max_of_le_left (le_max_right _ _)))
    · exact hle.trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    · exact hle.trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  · intro i
    have h00 : lfTargetMap A i 0 0 = 0 := by
      simp [lfTargetMap_apply, mobiusMap_apply, (hA.2 i).1]
    have h11 : lfTargetMap A i 1 1 = 1 := by
      simp only [lfTargetMap_apply, mobiusMap_apply, mul_one]
      rw [(hA.2 i).2.2]
      exact div_self (hA.1 i 1).c_add_d_pos.ne'
    have hgl : lfTargetMap A i 0 1 = lfTargetMap A i 1 0 := by
      simp only [lfTargetMap_apply, mobiusMap_apply, mul_one, mul_zero, zero_add, (hA.2 i).1,
        add_zero]
      exact (hA.2 i).2.1
    have hpos0 : 0 < lfTargetMap A i 0 1 := by
      simp only [lfTargetMap_apply, mobiusMap_apply, mul_one, (hA.2 i).1, add_zero]
      exact div_pos (hA.a0_pos i) (hA.1 i 0).c_add_d_pos
    have hlt1 : lfTargetMap A i 1 0 < 1 := by
      rw [← hgl]
      simp only [lfTargetMap_apply, mobiusMap_apply, mul_one, (hA.2 i).1, add_zero]
      exact (div_lt_one (hA.1 i 0).c_add_d_pos).mpr (hA.a0_lt_c0_add_d0 i)
    exact ⟨h00, hpos0, hgl, h11.symm ▸ hlt1, h11⟩

/-- Specialization of `IsLFCompatibleSystem.exists_isCompatibleSystem` to `lfDyadicSource`. -/
theorem IsLFCompatibleSystem.exists_isCompatibleSystem_lfDyadicSource
    {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} (hA : IsLFCompatibleSystem A) :
    ∃ φ : ℝ → ℝ, IsCompatibleSystem φ lfDyadicSource ∧ IsCompatibleSystem φ (lfTargetMap A) :=
  hA.exists_isCompatibleSystem (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Fixed-point parameter `\eqref{eq:def-alpha}`:
$\alpha_i \coloneqq \frac{c_{i,0} + d_{i,0}}{a_{i,0}} - 2 = \frac{d_{i,1}}{b_{i,1}} - 2$. -/
noncomputable def lfAlpha (A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) : ℝ :=
  (A i 0 1 0 + A i 0 1 1) / A i 0 0 0 - 2

/-- Unfolding identity for `lfAlpha`. -/
theorem lfAlpha_def (A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    lfAlpha A i = (A i 0 1 0 + A i 0 1 1) / A i 0 0 0 - 2 :=
  rfl

/-- Alternative expression $\alpha_i = d_{i,1} / b_{i,1} - 2$ (`\eqref{eq:def-alpha}`). -/
theorem IsLFCompatibleSystem.lfAlpha_eq_div_sub_two
    {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} (hA : IsLFCompatibleSystem A) (i : Fin 2) :
    lfAlpha A i = A i 1 1 1 / A i 1 0 1 - 2 := by
  have hgl := (hA.2 i).2.1
  have ha0 := (hA.a0_pos i).ne'
  have hb1 := (hA.b1_pos i).ne'
  have hcd0 := (hA.1 i 0).c_add_d_pos.ne'
  have hd1 := (hA.1 i 1).d_pos.ne'
  have hcross : A i 0 0 0 * A i 1 1 1 = A i 1 0 1 * (A i 0 1 0 + A i 0 1 1) := by
    rw [div_eq_div_iff hcd0 hd1] at hgl
    linarith
  simp only [lfAlpha_def]
  field_simp [ha0, hb1]
  linarith

/-- Strict lower bound $\alpha_i > -1$ for an LF compatible system. -/
theorem IsLFCompatibleSystem.lfAlpha_gt_neg_one
    {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} (hA : IsLFCompatibleSystem A) (i : Fin 2) :
    -1 < lfAlpha A i := by
  simp only [lfAlpha_def]
  have h1 : 1 < (A i 0 1 0 + A i 0 1 1) / A i 0 0 0 :=
    (one_lt_div (hA.a0_pos i)).mpr (hA.a0_lt_c0_add_d0 i)
  linarith

/-- Well-definedness of $\Phi(A_{i,j}^\top; \alpha_i)$: the denominator $b_{i,j} \alpha_i + d_{i,j}$
is strictly positive (`\label{sec:LF}`, lines 351–354). -/
theorem IsLFCompatibleSystem.transpose_denom_pos
    {A : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ} (hA : IsLFCompatibleSystem A) (i j : Fin 2) :
    0 < (Matrix.transpose (A i j)) 1 0 * lfAlpha A i + (Matrix.transpose (A i j)) 1 1 := by
  simp only [Matrix.transpose_apply]
  rcases fin_two_cases j with rfl | rfl
  · rw [(hA.2 i).1, zero_mul, zero_add]
    exact (hA.1 i 0).d_pos
  · have hα := hA.lfAlpha_eq_div_sub_two i
    have hb1 : 0 < A i 1 0 1 := hA.b1_pos i
    have hd1 : 0 < A i 1 1 1 := (hA.1 i 1).d_pos
    have hbd : A i 1 0 1 < A i 1 1 1 := (hA.1 i 1).2.2.2.1
    rw [hα]
    have heq : A i 1 0 1 * (A i 1 1 1 / A i 1 0 1 - 2) + A i 1 1 1 =
        2 * (A i 1 1 1 - A i 1 0 1) := by
      field_simp [hb1.ne']
      ring
    rw [heq]
    linarith

end LFSystems

end Papers.arxiv_2603_21536
