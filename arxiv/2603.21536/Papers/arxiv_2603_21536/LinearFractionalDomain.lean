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

public import Papers.arxiv_2603_21536.LinearFractional

/-!
# Admissible Parameter Domain and Symmetry in the Linear Fractional Case (Section 4, Remark (ii))

This module formalizes Remark (ii) of Section 4 (`\label{sec:LF}`, lines 499–532) of Kazuki
Okamura, *Singularity for graph-directed conjugate equations indexed by a two-vertex digraph*
(`arXiv:2603.21536v1`).

## Main declarations

* `lfNormalizedSystem`: normalized 2-parameter family
  $\{A_{i,j}(c_{0,0}, c_{1,1})\}_{i,j \in \{0,1\}}$ solving
  $\Phi(A_{i,j}^\top; \alpha_i) = \alpha_j$ with $a_{0,0} = a_{1,0} = b_{0,1} = b_{1,1} = 1$.
* `lfDomainCondition1`, `isLFCompatibleSystem_lfNormalizedSystem_iff`: exact characterization
  `\eqref{eq:complex-1}` of $(c_{0,0}, c_{1,1})$ for which `lfNormalizedSystem c₀₀ c₁₁` is an
  LF compatible system (`\eqref{eq:cd-posi}`).
* `lfDualParam`, `lfDualParam_involutive`, `one_sub_mobiusMap_lfNormalizedSystem_11`,
  `lfDomainCondition2`, `lfDomainCondition1_iff_lfDomainCondition2`, `lfDomainCondition2_symm`:
  conjugacy involution $c_{1,1}' = -c_{1,1}/(c_{1,1} + 1)$, transformed admissible region
  `\eqref{eq:complex-2}`, and $(x, z)$-symmetry.
* `lfNormalizedSystem_singleIndexed_of_eq`, `lfNormalizedSystem_conjSol_eq_of_eq`: specialization
  to the diagonal $c_{0,0} = c_{1,1}$, where $A_{0,0} = A_{1,0}$, $A_{0,1} = A_{1,1}$, and
  $\varphi_0 = \varphi_1$ on $[0, 1]$.

## Source correspondence

* `singu-gdR-arXiv-v1.tex` (`\label{sec:LF}`, Remark (ii)):
  * Lines 457–492 — `lfNormalizedSystem`
  * `\label{eq:complex-1}` — `lfDomainCondition1`, `isLFCompatibleSystem_lfNormalizedSystem_iff`
  * Lines 513–516 — `lfDualParam`, `lfDualParam_involutive`,
    `one_sub_mobiusMap_lfNormalizedSystem_11`
  * `\label{eq:complex-2}` and line 528 — `lfDomainCondition2`,
    `lfDomainCondition1_iff_lfDomainCondition2`, `lfDomainCondition2_symm`
  * Lines 530–531 — `lfNormalizedSystem_singleIndexed_of_eq`, `lfNormalizedSystem_conjSol_eq_of_eq`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_21536

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-! ### Normalized 2-parameter family and admissible domain `\eqref{eq:complex-1}` -/

section DomainCondition1

/-- Normalized matrix family $\{A_{i,j}(c_{0,0}, c_{1,1})\}_{i,j \in \{0,1\}}$ determined by
$\Phi(A_{i,j}^\top; \alpha_i) = \alpha_j$ under $a_{0,0} = a_{1,0} = b_{0,1} = b_{1,1} = 1$
(`\label{sec:LF}`, lines 457–492). -/
noncomputable def lfNormalizedSystem (c₀₀ c₁₁ : ℝ) (i j : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  match i, j with
  | 0, 0 => Matrix.of ![![1, 0], ![c₀₀, 2]]
  | 0, 1 => Matrix.of ![![2 * c₁₁ + 1, 1], ![2 * c₁₁ - c₀₀, c₀₀ + 2]]
  | 1, 0 => Matrix.of
      ![![1, 0], ![(c₀₀ * c₁₁ + 2 * c₀₀ - c₁₁) / (c₀₀ + 1), 2 * (c₁₁ + 1) / (c₀₀ + 1)]]
  | 1, 1 => Matrix.of ![![2 * c₁₁ + 1, 1], ![c₁₁, c₁₁ + 2]]

/-- Entry evaluation of `lfNormalizedSystem c₀₀ c₁₁ 0 0`. -/
@[simp]
theorem lfNormalizedSystem_zero_zero (c₀₀ c₁₁ : ℝ) :
    lfNormalizedSystem c₀₀ c₁₁ 0 0 = Matrix.of ![![1, 0], ![c₀₀, 2]] :=
  rfl

/-- Entry evaluation of `lfNormalizedSystem c₀₀ c₁₁ 0 1`. -/
@[simp]
theorem lfNormalizedSystem_zero_one (c₀₀ c₁₁ : ℝ) :
    lfNormalizedSystem c₀₀ c₁₁ 0 1 = Matrix.of ![![2 * c₁₁ + 1, 1], ![2 * c₁₁ - c₀₀, c₀₀ + 2]] :=
  rfl

/-- Entry evaluation of `lfNormalizedSystem c₀₀ c₁₁ 1 0`. -/
@[simp]
theorem lfNormalizedSystem_one_zero (c₀₀ c₁₁ : ℝ) :
    lfNormalizedSystem c₀₀ c₁₁ 1 0 = Matrix.of
      ![![1, 0], ![(c₀₀ * c₁₁ + 2 * c₀₀ - c₁₁) / (c₀₀ + 1), 2 * (c₁₁ + 1) / (c₀₀ + 1)]] :=
  rfl

/-- Entry evaluation of `lfNormalizedSystem c₀₀ c₁₁ 1 1`. -/
@[simp]
theorem lfNormalizedSystem_one_one (c₀₀ c₁₁ : ℝ) :
    lfNormalizedSystem c₀₀ c₁₁ 1 1 = Matrix.of ![![2 * c₁₁ + 1, 1], ![c₁₁, c₁₁ + 2]] :=
  rfl

/-- Admissible region `\eqref{eq:complex-1}` in the $(c_{0,0}, c_{1,1})$-plane. -/
def lfDomainCondition1 (c₀₀ c₁₁ : ℝ) : Prop :=
  Real.sqrt 2 - 2 ≤ c₀₀ ∧
    c₁₁ ≤ Real.sqrt 2 ∧
    c₀₀ ≤ 2 * c₁₁ + 1 ∧
    2 * (c₀₀ + 1) * (c₁₁ + 1) ≤ (c₀₀ + 2) ^ 2 ∧
    2 * (c₁₁ + 1) ≤ (c₀₀ + 1) * (c₁₁ + 2) ^ 2

/-- Unfolding identity for `lfDomainCondition1`. -/
theorem lfDomainCondition1_def (c₀₀ c₁₁ : ℝ) :
    lfDomainCondition1 c₀₀ c₁₁ =
      (Real.sqrt 2 - 2 ≤ c₀₀ ∧
        c₁₁ ≤ Real.sqrt 2 ∧
        c₀₀ ≤ 2 * c₁₁ + 1 ∧
        2 * (c₀₀ + 1) * (c₁₁ + 1) ≤ (c₀₀ + 2) ^ 2 ∧
        2 * (c₁₁ + 1) ≤ (c₀₀ + 1) * (c₁₁ + 2) ^ 2) :=
  rfl

/-- Unfolding characterization of `lfDomainCondition1`. -/
@[simp]
theorem lfDomainCondition1_iff {c₀₀ c₁₁ : ℝ} :
    lfDomainCondition1 c₀₀ c₁₁ ↔
      Real.sqrt 2 - 2 ≤ c₀₀ ∧
        c₁₁ ≤ Real.sqrt 2 ∧
        c₀₀ ≤ 2 * c₁₁ + 1 ∧
        2 * (c₀₀ + 1) * (c₁₁ + 1) ≤ (c₀₀ + 2) ^ 2 ∧
        2 * (c₁₁ + 1) ≤ (c₀₀ + 1) * (c₁₁ + 2) ^ 2 :=
  Iff.rfl

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one one_lt_two

/-- Every point in `lfDomainCondition1` satisfies $-1 < c_{0,0}$ and $-1 < c_{1,1}$. -/
theorem lfDomainCondition1.neg_one_lt {c₀₀ c₁₁ : ℝ} (h : lfDomainCondition1 c₀₀ c₁₁) :
    -1 < c₀₀ ∧ -1 < c₁₁ := by
  have hsqrt := one_lt_sqrt_two
  have hc0 : -1 < c₀₀ := by linarith [h.1]
  have hc1 : -1 < c₁₁ := by linarith [h.2.2.1]
  exact ⟨hc0, hc1⟩

/-- **Remark (ii) first equivalence**: `lfNormalizedSystem c₀₀ c₁₁` is an LF compatible system
if and only if `(c₀₀, c₁₁)` satisfies `\eqref{eq:complex-1}` (`lfDomainCondition1 c₀₀ c₁₁`). -/
theorem isLFCompatibleSystem_lfNormalizedSystem_iff (c₀₀ c₁₁ : ℝ) :
    IsLFCompatibleSystem (lfNormalizedSystem c₀₀ c₁₁) ↔ lfDomainCondition1 c₀₀ c₁₁ := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt 2 := one_lt_sqrt_two
  constructor
  · intro hA
    obtain ⟨hM, hgl⟩ := hA
    have hM00 := hM 0 0
    have hM01 := hM 0 1
    have hM10 := hM 1 0
    have hM11 := hM 1 1
    simp only [isClassM_iff, lfNormalizedSystem_zero_zero, lfNormalizedSystem_zero_one,
      lfNormalizedSystem_one_zero, lfNormalizedSystem_one_one, Matrix.det_fin_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hM00 hM01 hM10 hM11
    have hc0_pos : 0 < c₀₀ + 1 := by linarith [hM00.2.1]
    have hc1_pos : 0 < c₁₁ + 1 := by linarith [hM01.1]
    have h1 : Real.sqrt 2 - 2 ≤ c₀₀ := by
      have hmin := hM00.2.2.2.2.2
      have hdet00 : (1 : ℝ) * 2 - 0 * c₀₀ = 2 := by ring
      rw [hdet00, le_min_iff] at hmin
      linarith [hmin.2]
    have h2 : c₁₁ ≤ Real.sqrt 2 := by
      have hmin := hM11.2.2.2.2.2
      have hdet11 : (2 * c₁₁ + 1) * (c₁₁ + 2) - 1 * c₁₁ = (Real.sqrt 2 * (c₁₁ + 1)) ^ 2 := by
        calc
          (2 * c₁₁ + 1) * (c₁₁ + 2) - 1 * c₁₁ = 2 * (c₁₁ + 1) ^ 2 := by ring
          _ = (Real.sqrt 2) ^ 2 * (c₁₁ + 1) ^ 2 := by rw [Real.sq_sqrt zero_le_two]
          _ = (Real.sqrt 2 * (c₁₁ + 1)) ^ 2 := by ring
      rw [hdet11, Real.sqrt_sq (by positivity), le_min_iff] at hmin
      have hle := hmin.1
      have hmul : (Real.sqrt 2 - 1) * c₁₁ ≤ (Real.sqrt 2 - 1) * Real.sqrt 2 := by
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        nlinarith
      exact le_of_mul_le_mul_left hmul (sub_pos.mpr hsqrt_gt1)
    have hdet01_eq : (2 * c₁₁ + 1) * (c₀₀ + 2) - 1 * (2 * c₁₁ - c₀₀) =
        2 * (c₀₀ + 1) * (c₁₁ + 1) := by
      ring
    have hsq01 : 2 * (c₀₀ + 1) * (c₁₁ + 1) ≤ (min (c₀₀ + 2) (2 * c₁₁ - c₀₀ + (c₀₀ + 2))) ^ 2 := by
      have hmin := hM01.2.2.2.2.2
      rw [hdet01_eq] at hmin
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hmin
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at hsq
    have h3 : c₀₀ ≤ 2 * c₁₁ + 1 := by
      have hle2 : 2 * (c₀₀ + 1) * (c₁₁ + 1) ≤ (2 * c₁₁ + 2) ^ 2 := by
        have hmin_le : min (c₀₀ + 2) (2 * c₁₁ - c₀₀ + (c₀₀ + 2)) ≤ 2 * c₁₁ + 2 := by
          have heq : 2 * c₁₁ - c₀₀ + (c₀₀ + 2) = 2 * c₁₁ + 2 := by ring
          rw [← heq]
          exact min_le_right _ _
        exact hsq01.trans (pow_le_pow_left₀ (le_min (by linarith) (by linarith)) hmin_le 2)
      nlinarith
    have h4 : 2 * (c₀₀ + 1) * (c₁₁ + 1) ≤ (c₀₀ + 2) ^ 2 := by
      have hmin_le : min (c₀₀ + 2) (2 * c₁₁ - c₀₀ + (c₀₀ + 2)) ≤ c₀₀ + 2 := min_le_left _ _
      exact hsq01.trans (pow_le_pow_left₀ (le_min (by linarith) (by linarith)) hmin_le 2)
    have h5 : 2 * (c₁₁ + 1) ≤ (c₀₀ + 1) * (c₁₁ + 2) ^ 2 := by
      have hmin := hM10.2.2.2.2.2
      have hdet10 : 1 * (2 * (c₁₁ + 1) / (c₀₀ + 1)) -
          0 * ((c₀₀ * c₁₁ + 2 * c₀₀ - c₁₁) / (c₀₀ + 1)) =
          2 * (c₁₁ + 1) / (c₀₀ + 1) := by
        ring
      have hsum10 : (c₀₀ * c₁₁ + 2 * c₀₀ - c₁₁) / (c₀₀ + 1) + 2 * (c₁₁ + 1) / (c₀₀ + 1) =
          c₁₁ + 2 := by
        field_simp [hc0_pos.ne']
        ring
      rw [hdet10, hsum10, le_min_iff] at hmin
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hmin.2
      rw [Real.mul_self_sqrt (by positivity), ← sq, div_le_iff₀ hc0_pos] at hsq
      linarith
    exact ⟨h1, h2, h3, h4, h5⟩
  · intro hdom
    obtain ⟨hc0_gt, hc1_gt⟩ := hdom.neg_one_lt
    obtain ⟨h1, h2, h3, h4, h5⟩ := hdom
    have hc0_pos : 0 < c₀₀ + 1 := by linarith
    have hc1_pos : 0 < c₁₁ + 1 := by linarith
    have hc02_pos : 0 < c₀₀ + 2 := by linarith
    have hc12_pos : 0 < c₁₁ + 2 := by linarith
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
      · simp only [isClassM_iff, lfNormalizedSystem_zero_zero, Matrix.det_fin_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        refine ⟨by norm_num, by linarith, le_rfl, by norm_num, by norm_num, ?_⟩
        rw [le_min_iff]
        refine ⟨?_, ?_⟩
        · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by norm_num)
        · norm_num
          linarith [h1]
      · simp only [isClassM_iff, lfNormalizedSystem_zero_one, Matrix.det_fin_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hdet01_eq : (2 * c₁₁ + 1) * (c₀₀ + 2) - 1 * (2 * c₁₁ - c₀₀) =
            2 * (c₀₀ + 1) * (c₁₁ + 1) := by
          ring
        have hsum01 : 2 * c₁₁ - c₀₀ + (c₀₀ + 2) = 2 * (c₁₁ + 1) := by ring
        refine ⟨by linarith, by linarith, zero_le_one, by linarith,
          by rw [hdet01_eq]; positivity, ?_⟩
        rw [hdet01_eq, hsum01, le_min_iff]
        constructor
        · rw [← Real.sqrt_sq hc02_pos.le]
          exact Real.sqrt_le_sqrt h4
        · rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (c₁₁ + 1))]
          apply Real.sqrt_le_sqrt
          nlinarith
      · simp only [isClassM_iff, lfNormalizedSystem_one_zero, Matrix.det_fin_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hdet10 : 1 * (2 * (c₁₁ + 1) / (c₀₀ + 1)) -
            0 * ((c₀₀ * c₁₁ + 2 * c₀₀ - c₁₁) / (c₀₀ + 1)) =
            2 * (c₁₁ + 1) / (c₀₀ + 1) := by
          ring
        have hsum10 : (c₀₀ * c₁₁ + 2 * c₀₀ - c₁₁) / (c₀₀ + 1) + 2 * (c₁₁ + 1) / (c₀₀ + 1) =
            c₁₁ + 2 := by
          field_simp [hc0_pos.ne']
          ring
        refine ⟨by norm_num, by linarith, le_rfl, by positivity, by rw [hdet10]; positivity, ?_⟩
        rw [hdet10, hsum10, le_min_iff]
        constructor
        · have hge1 : 1 ≤ 2 * (c₁₁ + 1) / (c₀₀ + 1) := by
            rw [le_div_iff₀ hc0_pos]
            linarith
          calc
            Real.sqrt (2 * (c₁₁ + 1) / (c₀₀ + 1))
              ≤ Real.sqrt ((2 * (c₁₁ + 1) / (c₀₀ + 1)) ^ 2) :=
                Real.sqrt_le_sqrt (by nlinarith)
            _ = 2 * (c₁₁ + 1) / (c₀₀ + 1) := Real.sqrt_sq (by positivity)
        · rw [← Real.sqrt_sq hc12_pos.le]
          apply Real.sqrt_le_sqrt
          rw [div_le_iff₀ hc0_pos]
          linarith
      · simp only [isClassM_iff, lfNormalizedSystem_one_one, Matrix.det_fin_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hdet11 : (2 * c₁₁ + 1) * (c₁₁ + 2) - 1 * c₁₁ = (Real.sqrt 2 * (c₁₁ + 1)) ^ 2 := by
          calc
            (2 * c₁₁ + 1) * (c₁₁ + 2) - 1 * c₁₁ = 2 * (c₁₁ + 1) ^ 2 := by ring
            _ = (Real.sqrt 2) ^ 2 * (c₁₁ + 1) ^ 2 := by rw [Real.sq_sqrt zero_le_two]
            _ = (Real.sqrt 2 * (c₁₁ + 1)) ^ 2 := by ring
        refine ⟨by linarith, by linarith, zero_le_one, by linarith,
          by rw [hdet11]; positivity, ?_⟩
        rw [hdet11, Real.sqrt_sq (by positivity), le_min_iff]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        constructor
        · nlinarith
        · nlinarith
    · rcases fin_two_cases i with rfl | rfl
      · simp only [lfNormalizedSystem_zero_zero, lfNormalizedSystem_zero_one,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨trivial, trivial, by ring⟩
      · simp only [lfNormalizedSystem_one_zero, lfNormalizedSystem_one_one,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsum10 : (c₀₀ * c₁₁ + 2 * c₀₀ - c₁₁) / (c₀₀ + 1) + 2 * (c₁₁ + 1) / (c₀₀ + 1) =
            c₁₁ + 2 := by
          field_simp [hc0_pos.ne']
          ring
        rw [hsum10]
        exact ⟨trivial, rfl, by ring⟩

end DomainCondition1

/-! ### Involution $c_{1,1}' = -c_{1,1}/(c_{1,1} + 1)$, symmetric domain `\eqref{eq:complex-2}`,
and diagonal symmetry -/

section DomainCondition2AndSymmetry

/-- Involution $t \mapsto -t / (t + 1)$ relating $c_{1,1}$ to $c_{1,1}'$
(`\label{sec:LF}`, line 515). -/
noncomputable def lfDualParam (t : ℝ) : ℝ :=
  -t / (t + 1)

/-- Unfolding identity for `lfDualParam`. -/
theorem lfDualParam_def (t : ℝ) : lfDualParam t = -t / (t + 1) :=
  rfl

/-- Evaluation formula for `lfDualParam`. -/
@[simp]
theorem lfDualParam_apply (t : ℝ) : lfDualParam t = -t / (t + 1) :=
  rfl

/-- `lfDualParam` is an involution on $\mathbb{R} \setminus \{-1\}$ (`\label{sec:LF}`, line 516). -/
theorem lfDualParam_involutive {t : ℝ} (ht : t ≠ -1) :
    lfDualParam (lfDualParam t) = t := by
  have ht1 : t + 1 ≠ 0 := by intro h; apply ht; linarith
  simp only [lfDualParam_apply]
  field_simp [ht1]
  ring

/-- Conjugacy identity $1 - g_{1,1}(1 - x) = x / (c_{1,1}' x + 2)$ away from the pole for
$c_{1,1} \ne -1$ (`\label{sec:LF}`, line 514). -/
theorem one_sub_mobiusMap_lfNormalizedSystem_11 {c₀₀ c₁₁ : ℝ} (hc₁₁ : c₁₁ ≠ -1)
    {x : ℝ} (hden : lfDualParam c₁₁ * x + 2 ≠ 0) :
    1 - mobiusMap (lfNormalizedSystem c₀₀ c₁₁ 1 1) (1 - x) =
      x / (lfDualParam c₁₁ * x + 2) := by
  have hc1 : c₁₁ + 1 ≠ 0 := by intro h; apply hc₁₁; linarith
  simp only [lfDualParam_apply] at hden
  simp only [mobiusMap_apply, lfNormalizedSystem_one_one, lfDualParam_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hden1 : c₁₁ * (1 - x) + (c₁₁ + 2) = (c₁₁ + 1) * (-c₁₁ / (c₁₁ + 1) * x + 2) := by
    field_simp [hc1]
    ring
  rw [hden1]
  have hden3 : -(c₁₁ * x) + 2 * (c₁₁ + 1) ≠ 0 := by
    have hmul := mul_ne_zero hc1 hden
    intro h0
    apply hmul
    field_simp [hc1] at h0 ⊢
    linarith
  field_simp [hc1, hden3]
  ring

/-- Symmetric admissible region `\eqref{eq:complex-2}` in the $(c_{0,0}, c_{1,1}')$-plane. -/
def lfDomainCondition2 (x z : ℝ) : Prop :=
  Real.sqrt 2 - 2 ≤ x ∧
    Real.sqrt 2 - 2 ≤ z ∧
    (x + 1) * (z + 1) ≤ 2 ∧
    2 * (z + 1) / (z + 2) ^ 2 - 1 ≤ x ∧
    2 * (x + 1) / (x + 2) ^ 2 - 1 ≤ z

/-- Unfolding identity for `lfDomainCondition2`. -/
theorem lfDomainCondition2_def (x z : ℝ) :
    lfDomainCondition2 x z =
      (Real.sqrt 2 - 2 ≤ x ∧
        Real.sqrt 2 - 2 ≤ z ∧
        (x + 1) * (z + 1) ≤ 2 ∧
        2 * (z + 1) / (z + 2) ^ 2 - 1 ≤ x ∧
        2 * (x + 1) / (x + 2) ^ 2 - 1 ≤ z) :=
  rfl

/-- Unfolding characterization of `lfDomainCondition2`. -/
@[simp]
theorem lfDomainCondition2_iff {x z : ℝ} :
    lfDomainCondition2 x z ↔
      Real.sqrt 2 - 2 ≤ x ∧
        Real.sqrt 2 - 2 ≤ z ∧
        (x + 1) * (z + 1) ≤ 2 ∧
        2 * (z + 1) / (z + 2) ^ 2 - 1 ≤ x ∧
        2 * (x + 1) / (x + 2) ^ 2 - 1 ≤ z :=
  Iff.rfl

/-- Symmetry of `lfDomainCondition2` with respect to the diagonal $x = z$
(`\label{sec:LF}`, line 528). -/
theorem lfDomainCondition2_symm (x z : ℝ) :
    lfDomainCondition2 x z ↔ lfDomainCondition2 z x := by
  simp only [lfDomainCondition2_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h2, h1, by linarith, h5, h4⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h2, h1, by linarith, h5, h4⟩

/-- **Remark (ii) second equivalence**: under $c_{1,1}' = -c_{1,1}/(c_{1,1} + 1)$
($c_{1,1} \ne -1$), `\eqref{eq:complex-1}` (`lfDomainCondition1 c₀₀ c₁₁`) is equivalent to
`\eqref{eq:complex-2}` (`lfDomainCondition2 c₀₀ (lfDualParam c₁₁)`). -/
theorem lfDomainCondition1_iff_lfDomainCondition2 {c₀₀ c₁₁ : ℝ} (hc₁₁ : c₁₁ ≠ -1) :
    lfDomainCondition1 c₀₀ c₁₁ ↔ lfDomainCondition2 c₀₀ (lfDualParam c₁₁) := by
  have hc1_ne : c₁₁ + 1 ≠ 0 := by intro h; apply hc₁₁; linarith
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt 2 := one_lt_sqrt_two
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hz_add1 : lfDualParam c₁₁ + 1 = 1 / (c₁₁ + 1) := by
    simp only [lfDualParam_apply]
    field_simp [hc1_ne]
    ring
  have hz_add2 : lfDualParam c₁₁ + 2 = (c₁₁ + 2) / (c₁₁ + 1) := by
    simp only [lfDualParam_apply]
    field_simp [hc1_ne]
    ring
  simp only [lfDomainCondition1_iff, lfDomainCondition2_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hc0_pos : 0 < c₀₀ + 1 := by linarith
    have hc1_pos : 0 < c₁₁ + 1 := by linarith
    have hc02_pos : 0 < c₀₀ + 2 := by linarith
    have hc12_pos : 0 < c₁₁ + 2 := by linarith
    have h2' : Real.sqrt 2 - 2 ≤ lfDualParam c₁₁ := by
      simp only [lfDualParam_apply]
      rw [le_div_iff₀ hc1_pos]
      nlinarith
    have h3' : (c₀₀ + 1) * (lfDualParam c₁₁ + 1) ≤ 2 := by
      rw [hz_add1, mul_one_div, div_le_iff₀ hc1_pos]
      linarith
    have h4' : 2 * (lfDualParam c₁₁ + 1) / (lfDualParam c₁₁ + 2) ^ 2 - 1 ≤ c₀₀ := by
      rw [hz_add1, hz_add2]
      have hid : 2 * (1 / (c₁₁ + 1)) / ((c₁₁ + 2) / (c₁₁ + 1)) ^ 2 =
          2 * (c₁₁ + 1) / (c₁₁ + 2) ^ 2 := by
        field_simp [hc1_pos.ne', hc12_pos.ne']
      rw [hid, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      linarith
    have h5' : 2 * (c₀₀ + 1) / (c₀₀ + 2) ^ 2 - 1 ≤ lfDualParam c₁₁ := by
      rw [sub_le_iff_le_add, hz_add1, div_le_iff₀ (by positivity), one_div_mul_eq_div]
      have hmul := div_le_div_of_nonneg_right h4 hc1_pos.le
      have hid : 2 * (c₀₀ + 1) * (c₁₁ + 1) / (c₁₁ + 1) = 2 * (c₀₀ + 1) :=
        mul_div_cancel_right₀ _ hc1_pos.ne'
      rw [hid] at hmul
      linarith
    exact ⟨h1, h2', h3', h4', h5'⟩
  · rintro ⟨h1, h2', h3', h4', h5'⟩
    have hc0_pos : 0 < c₀₀ + 1 := by linarith
    have hc02_pos : 0 < c₀₀ + 2 := by linarith
    have hz_pos : 0 < lfDualParam c₁₁ + 1 := by linarith
    have hc1_pos : 0 < c₁₁ + 1 := by
      rw [hz_add1] at hz_pos
      exact one_div_pos.mp hz_pos
    have h2 : c₁₁ ≤ Real.sqrt 2 := by
      simp only [lfDualParam_apply] at h2'
      rw [le_div_iff₀ hc1_pos] at h2'
      nlinarith
    have hc12_pos : 0 < c₁₁ + 2 := by linarith
    have h3 : c₀₀ ≤ 2 * c₁₁ + 1 := by
      rw [hz_add1, mul_one_div, div_le_iff₀ hc1_pos] at h3'
      linarith
    have h4 : 2 * (c₀₀ + 1) * (c₁₁ + 1) ≤ (c₀₀ + 2) ^ 2 := by
      rw [sub_le_iff_le_add, hz_add1, div_le_iff₀ (by positivity)] at h5'
      have hmul := mul_le_mul_of_nonneg_right h5' hc1_pos.le
      have hid : 1 / (c₁₁ + 1) * (c₀₀ + 2) ^ 2 * (c₁₁ + 1) = (c₀₀ + 2) ^ 2 := by
        field_simp [hc1_pos.ne']
      rw [hid] at hmul
      linarith
    have h5 : 2 * (c₁₁ + 1) ≤ (c₀₀ + 1) * (c₁₁ + 2) ^ 2 := by
      rw [hz_add1, hz_add2] at h4'
      have hid : 2 * (1 / (c₁₁ + 1)) / ((c₁₁ + 2) / (c₁₁ + 1)) ^ 2 =
          2 * (c₁₁ + 1) / (c₁₁ + 2) ^ 2 := by
        field_simp [hc1_pos.ne', hc12_pos.ne']
      rw [hid, sub_le_iff_le_add, div_le_iff₀ (by positivity)] at h4'
      linarith
    exact ⟨h1, h2, h3, h4, h5⟩

/-- Diagonal specialization (`\label{sec:LF}`, line 530): when $c_{0,0} = c_{1,1} \ne -1$, the two
rows of `lfNormalizedSystem c c` agree: $A_{0,0} = A_{1,0}$ and $A_{0,1} = A_{1,1}$. -/
theorem lfNormalizedSystem_singleIndexed_of_eq {c : ℝ} (hc : c ≠ -1) :
    lfNormalizedSystem c c 0 0 = lfNormalizedSystem c c 1 0 ∧
      lfNormalizedSystem c c 0 1 = lfNormalizedSystem c c 1 1 := by
  have hc1 : c + 1 ≠ 0 := by intro h; apply hc; linarith
  constructor
  · ext i j
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
      simp only [lfNormalizedSystem_zero_zero, lfNormalizedSystem_one_zero,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · rw [eq_div_iff hc1]; ring
    · rw [eq_div_iff hc1]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring

/-- Along the diagonal $c_{0,0} = c_{1,1} \ne -1$, the two solution components satisfy
$\varphi_0(x) = \varphi_1(x)$ for every $x \in [0, 1]$ (`\label{sec:LF}`, line 531). -/
theorem lfNormalizedSystem_conjSol_eq_of_eq {φ : ℝ → ℝ} {f : Fin 2 → Fin 2 → ℝ → ℝ}
    {c : ℝ} (hc : c ≠ -1) (hf : IsCompatibleSystem φ f)
    (hg : IsCompatibleSystem φ (lfTargetMap (lfNormalizedSystem c c)))
    (hf_single : ∀ j : Fin 2, f 0 j = f 1 j)
    {x : ℝ} (_hx : x ∈ Set.Icc (0 : ℝ) 1) :
    conjSol φ f (lfTargetMap (lfNormalizedSystem c c)) 0 x =
      conjSol φ f (lfTargetMap (lfNormalizedSystem c c)) 1 x := by
  have hsingle := conjSol_eq_of_singleIndexed hf hg
    (f₀ := f 0) (g₀ := lfTargetMap (lfNormalizedSystem c c) 0)
    (fun i j ↦ by fin_cases i <;> simp [hf_single j])
    (fun i j ↦ by
      rcases fin_two_cases i with rfl | rfl
      · rfl
      · rcases fin_two_cases j with rfl | rfl
        · ext y; simp only [lfTargetMap_apply, (lfNormalizedSystem_singleIndexed_of_eq hc).1]
        · ext y; simp only [lfTargetMap_apply, (lfNormalizedSystem_singleIndexed_of_eq hc).2])
  exact congrFun hsingle.1 x

end DomainCondition2AndSymmetry

end Papers.arxiv_2603_21536
