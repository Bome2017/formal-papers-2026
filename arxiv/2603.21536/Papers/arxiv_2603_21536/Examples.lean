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

public import Papers.arxiv_2603_21536.Affine
public import Papers.arxiv_2603_21536.LinearFractionalDichotomy
public import Papers.arxiv_2603_21536.LinearFractionalDomain
public import Papers.arxiv_2603_21536.Nonlinear

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Concrete Examples and Non-Vacuity Witnesses (Section 6)

This module formalizes the four concrete examples of Section 6 of Kazuki
Okamura, *Singularity for graph-directed conjugate equations indexed by a two-vertex digraph*
(`arXiv:2603.21536v1`), simultaneously providing non-degenerate intended-domain instantiations of
the main theorems from Sections 3, 4, and 5.

## Main declarations

* `affineExP`, `affineExQ`, `affineExample_isSingular`: Example 6.1, an
  affine system with $(p_0, p_1) = (1/2, 1/3)$ and $(q_0, q_1) = (1/4, 1/5)$ whose solutions
  $\varphi_0, \varphi_1$ are both singular.
* `lfSingExMat`, `isLFCompatibleSystem_lfSingExMat`, `lfSingularExample_isSingular`: Example
  6.2, a dyadic-source linear fractional system violating the invariance
  condition $\Phi(A_{i,j}^\top; \alpha_i) = \alpha_j$ whose solutions are both singular.
* `lfSmoothExMat`, `isLFCompatibleSystem_lfSmoothExMat`, `lfSmoothExample_sol_eq`: Example 6.3,
  the admissible normalized system with $(c_{0,0}, c_{1,1}) = (-1/2, 1/2)$
  whose solutions are $\varphi_0(x) = 2x / (x + 1)$ and $\varphi_1(x) = 2x / (3 - x)$.
* `nlExG`, `isCompatibleSystem_nlExG`, `prod_unitLipschitzNorm_nlExG_le`,
  `nonlinearExample_isSingular`: Example 6.4, a non-linear dyadic-source
  system with $\prod_{i,j} \|g_{i,j}\|_{\mathrm{Lip}} = 63 / 1024 < 1 / 16$ whose solutions are
  both singular.

## Source correspondence

* `singu-gdR-arXiv-v1.tex`:
  * `\label{exa:affine}` — `affineExP`, `affineExQ`, `affineExample_isSingular`
  * `\label{exa:LF-sing}` — `lfSingExMat`, `isLFCompatibleSystem_lfSingExMat`,
    `lfSingularExample_isSingular`
  * `\label{exa:LF-ac}` — `lfSmoothExMat`, `isLFCompatibleSystem_lfSmoothExMat`,
    `lfSmoothExample_sol_eq`
  * `\label{exa:nl}` — `nlExG`, `isCompatibleSystem_nlExG`, `prod_unitLipschitzNorm_nlExG_le`,
    `nonlinearExample_isSingular`

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2603_21536

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-! ### Example 6.1: Affine singular pair -/

section ExampleAffine

/-- Source slopes $(p_0, p_1) = (1/2, 1/3)$ for Example 6.1 (`\label{exa:affine}`, line 581). -/
noncomputable def affineExP : Fin 2 → ℝ :=
  ![1 / 2, 1 / 3]

/-- Target slopes $(q_0, q_1) = (1/4, 1/5)$ for Example 6.1 (`\label{exa:affine}`, line 583). -/
noncomputable def affineExQ : Fin 2 → ℝ :=
  ![1 / 4, 1 / 5]

/-- Explicit branch formulas for `affineSystem affineExP` (`\label{exa:affine}`, line 581). -/
theorem affineSystem_affineExP_apply (x : ℝ) :
    affineSystem affineExP 0 0 x = x / 2 ∧
      affineSystem affineExP 0 1 x = (x + 1) / 2 ∧
      affineSystem affineExP 1 0 x = x / 3 ∧
      affineSystem affineExP 1 1 x = (2 * x + 1) / 3 := by
  simp only [affineSystem_zero, affineSystem_one, affineExP, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Explicit branch formulas for `affineSystem affineExQ` (`\label{exa:affine}`, line 583). -/
theorem affineSystem_affineExQ_apply (x : ℝ) :
    affineSystem affineExQ 0 0 x = x / 4 ∧
      affineSystem affineExQ 0 1 x = (3 * x + 1) / 4 ∧
      affineSystem affineExQ 1 0 x = x / 5 ∧
      affineSystem affineExQ 1 1 x = (4 * x + 1) / 5 := by
  simp only [affineSystem_zero, affineSystem_one, affineExQ, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Example 6.1 (`\label{exa:affine}`, line 584)**: both canonical solution components
$\varphi_0$ and $\varphi_1$ for `affineExP` and `affineExQ` are singular on $(0, 1)$. -/
theorem affineExample_isSingular :
    IsSingularOnUnitInterval
      (conjSol (affineComparison affineExP affineExQ)
        (affineSystem affineExP) (affineSystem affineExQ) 0) ∧
    IsSingularOnUnitInterval
      (conjSol (affineComparison affineExP affineExQ)
        (affineSystem affineExP) (affineSystem affineExQ) 1) := by
  have hp : ∀ i : Fin 2, affineExP i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i; fin_cases i <;> simp [affineExP] <;> norm_num
  have hq : ∀ i : Fin 2, affineExQ i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i; fin_cases i <;> simp [affineExQ] <;> norm_num
  have hpq : affineExP 0 ≠ affineExQ 0 ∨ affineExP 1 ≠ affineExQ 1 := by
    left; simp [affineExP, affineExQ]
  exact ⟨affine_conjSol_isSingular_canonical hp hq hpq 0,
    affine_conjSol_isSingular_canonical hp hq hpq 1⟩

end ExampleAffine

/-! ### Example 6.2: Singular linear fractional pair -/

section ExampleLFSingular

/-- Target matrix family for Example 6.2 (`\label{exa:LF-sing}`, line 604). -/
noncomputable def lfSingExMat (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  match i, j with
  | 0, 0 => Matrix.of ![![1, 0], ![1, 1]]
  | 0, 1 => Matrix.of ![![0, 1], ![-1, 2]]
  | 1, 0 => Matrix.of ![![1, 0], ![-1, 3]]
  | 1, 1 => Matrix.of ![![3, 1], ![2, 2]]

/-- Explicit branch formulas for `lfTargetMap lfSingExMat` (`\label{exa:LF-sing}`, line 604). -/
theorem lfTargetMap_lfSingExMat_apply (x : ℝ) :
    lfTargetMap lfSingExMat 0 0 x = x / (x + 1) ∧
      lfTargetMap lfSingExMat 0 1 x = 1 / (2 - x) ∧
      lfTargetMap lfSingExMat 1 0 x = x / (3 - x) ∧
      lfTargetMap lfSingExMat 1 1 x = (3 * x + 1) / (2 * x + 2) := by
  simp only [lfTargetMap_apply, mobiusMap_apply, lfSingExMat, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : x + 1 = 0
    · have h' : 1 * x + 1 = 0 := by linarith
      rw [h, h']; simp only [div_zero]
    · have h' : 1 * x + 1 ≠ 0 := by intro heq; apply h; linarith
      exact (div_eq_div_iff h' h).mpr (by ring)
  · by_cases h : 2 - x = 0
    · have h' : -1 * x + 2 = 0 := by linarith
      rw [h, h']; simp only [div_zero]
    · have h' : -1 * x + 2 ≠ 0 := by intro heq; apply h; linarith
      exact (div_eq_div_iff h' h).mpr (by ring)
  · by_cases h : 3 - x = 0
    · have h' : -1 * x + 3 = 0 := by linarith
      rw [h, h']; simp only [div_zero]
    · have h' : -1 * x + 3 ≠ 0 := by intro heq; apply h; linarith
      exact (div_eq_div_iff h' h).mpr (by ring)
  · trivial

/-- `lfSingExMat` defines an LF compatible system. -/
theorem isLFCompatibleSystem_lfSingExMat : IsLFCompatibleSystem lfSingExMat := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
      simp only [isClassM_iff, lfSingExMat, Matrix.det_fin_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · norm_num
    · norm_num
    · refine ⟨by norm_num, by norm_num, le_rfl, by norm_num, by norm_num, ?_⟩
      rw [le_min_iff]
      refine ⟨?_, ?_⟩
      · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
        exact Real.sqrt_le_sqrt (by norm_num)
      · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ -1 + 3)]
        exact Real.sqrt_le_sqrt (by norm_num)
    · norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  · rcases fin_two_cases i with rfl | rfl <;>
      simp only [lfSingExMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num

/-- **Example 6.2 (`\label{exa:LF-sing}`, line 605)**: for any common comparison function $\varphi$,
both solutions $\varphi_0$ and $\varphi_1$ associated with `dyadicSystem` and `lfSingExMat` are
singular on $(0, 1)$. -/
theorem lfSingularExample_isSingular {φ : ℝ → ℝ}
    (hf : IsCompatibleSystem φ dyadicSystem)
    (hg : IsCompatibleSystem φ (lfTargetMap lfSingExMat)) :
    IsSingularOnUnitInterval (conjSol φ dyadicSystem (lfTargetMap lfSingExMat) 0) ∧
      IsSingularOnUnitInterval (conjSol φ dyadicSystem (lfTargetMap lfSingExMat) 1) := by
  have hne : ∃ i j : Fin 2,
      mobiusMap (Matrix.transpose (lfSingExMat i j)) (lfAlpha lfSingExMat i) ≠
        lfAlpha lfSingExMat j := by
    refine ⟨0, 0, ?_⟩
    simp only [mobiusMap_apply, Matrix.transpose_apply, lfAlpha_def, lfSingExMat,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨lf_conjSol_isSingular hf hg isLFCompatibleSystem_lfSingExMat
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hne 0,
    lf_conjSol_isSingular hf hg isLFCompatibleSystem_lfSingExMat
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hne 1⟩

end ExampleLFSingular

/-! ### Example 6.3: Smooth rational linear fractional pair -/

section ExampleLFSmooth

/-- Normalized matrix family with $(c_{0,0}, c_{1,1}) = (-1/2, 1/2)$ for Example 6.3
(`\label{exa:LF-ac}`, line 625). -/
noncomputable def lfSmoothExMat : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  lfNormalizedSystem (-1 / 2) (1 / 2)

/-- `(-1/2, 1/2)` lies in the admissible domain `\eqref{eq:complex-1}`, so `lfSmoothExMat` is an
LF compatible system. -/
theorem isLFCompatibleSystem_lfSmoothExMat : IsLFCompatibleSystem lfSmoothExMat := by
  rw [lfSmoothExMat, isLFCompatibleSystem_lfNormalizedSystem_iff, lfDomainCondition1_iff]
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hsqrt_lt32 : Real.sqrt 2 < 3 / 2 := by
    calc Real.sqrt 2 < Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
      _ = 3 / 2 := Real.sqrt_sq (by norm_num)
  refine ⟨by linarith, by linarith, by norm_num, by norm_num, by norm_num⟩

/-- Explicit branch formulas for `lfTargetMap lfSmoothExMat` (`\label{exa:LF-ac}`, line 627). -/
theorem lfTargetMap_lfSmoothExMat_apply (x : ℝ) :
    lfTargetMap lfSmoothExMat 0 0 x = (2 * x) / (4 - x) ∧
      lfTargetMap lfSmoothExMat 0 1 x = (4 * x + 2) / (3 * x + 3) ∧
      lfTargetMap lfSmoothExMat 1 0 x = (2 * x) / (12 - 7 * x) ∧
      lfTargetMap lfSmoothExMat 1 1 x = (4 * x + 2) / (x + 5) := by
  simp only [lfTargetMap_apply, mobiusMap_apply, lfSmoothExMat, lfNormalizedSystem_zero_zero,
    lfNormalizedSystem_zero_one, lfNormalizedSystem_one_zero, lfNormalizedSystem_one_one,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h : 4 - x = 0
    · have h' : -1 / 2 * x + 2 = 0 := by linarith
      rw [h, h']; simp only [div_zero]
    · have h' : -1 / 2 * x + 2 ≠ 0 := by intro heq; apply h; linarith
      exact (div_eq_div_iff h' h).mpr (by ring)
  · by_cases h : 3 * x + 3 = 0
    · have h' : (2 * (1 / 2 : ℝ) - -1 / 2) * x + (-1 / 2 + 2) = 0 := by linarith
      rw [h, h']; simp only [div_zero]
    · have h' : (2 * (1 / 2 : ℝ) - -1 / 2) * x + (-1 / 2 + 2) ≠ 0 := by
        intro heq; apply h; linarith
      exact (div_eq_div_iff h' h).mpr (by ring)
  · by_cases h : 12 - 7 * x = 0
    · have h' : (-1 / 2 * (1 / 2 : ℝ) + 2 * (-1 / 2) - 1 / 2) / (-1 / 2 + 1) * x +
          2 * (1 / 2 + 1) / (-1 / 2 + 1) = 0 := by linarith
      rw [h, h']; simp only [div_zero]
    · have h' : (-1 / 2 * (1 / 2 : ℝ) + 2 * (-1 / 2) - 1 / 2) / (-1 / 2 + 1) * x +
          2 * (1 / 2 + 1) / (-1 / 2 + 1) ≠ 0 := by
        intro heq; apply h; linarith
      exact (div_eq_div_iff h' h).mpr (by ring)
  · by_cases h : x + 5 = 0
    · have h' : (1 / 2 : ℝ) * x + (1 / 2 + 2) = 0 := by linarith
      rw [h, h']; simp only [div_zero]
    · have h' : (1 / 2 : ℝ) * x + (1 / 2 + 2) ≠ 0 := by intro heq; apply h; linarith
      exact (div_eq_div_iff h' h).mpr (by ring)

/-- **Example 6.3 (`\label{exa:LF-ac}`, line 629)**: for $(c_{0,0}, c_{1,1}) = (-1/2, 1/2)$, the
solutions on $[0, 1]$ are $\varphi_0(x) = 2x / (x + 1)$ and $\varphi_1(x) = 2x / (3 - x)$, and
both are smooth (`ContDiffOn ℝ ⊤`) on $[0, 1]$. -/
theorem lfSmoothExample_sol_eq {φ : ℝ → ℝ}
    (hf : IsCompatibleSystem φ dyadicSystem)
    (hg : IsCompatibleSystem φ (lfTargetMap lfSmoothExMat)) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      conjSol φ dyadicSystem (lfTargetMap lfSmoothExMat) 0 x = (2 * x) / (x + 1)) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      conjSol φ dyadicSystem (lfTargetMap lfSmoothExMat) 1 x = (2 * x) / (3 - x)) ∧
    ContDiffOn ℝ ⊤ (conjSol φ dyadicSystem (lfTargetMap lfSmoothExMat) 0) (Set.Icc (0 : ℝ) 1) ∧
    ContDiffOn ℝ ⊤ (conjSol φ dyadicSystem (lfTargetMap lfSmoothExMat) 1) (Set.Icc (0 : ℝ) 1) := by
  have heq : ∀ i j : Fin 2,
      mobiusMap (Matrix.transpose (lfSmoothExMat i j)) (lfAlpha lfSmoothExMat i) =
        lfAlpha lfSmoothExMat j := by
    intro i j
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl <;>
      simp only [mobiusMap_apply, Matrix.transpose_apply, lfAlpha_def, lfSmoothExMat,
        lfNormalizedSystem_zero_zero, lfNormalizedSystem_zero_one,
        lfNormalizedSystem_one_zero, lfNormalizedSystem_one_one,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have ha00 : lfSmoothExMat 0 0 0 0 = 1 := by
    simp [lfSmoothExMat, lfNormalizedSystem_zero_zero]
  have hb11 : lfSmoothExMat 1 1 0 1 = 1 := by
    simp [lfSmoothExMat, lfNormalizedSystem_one_one]
  obtain ⟨h0, h1, hs0, hs1⟩ := lf_conjSol_eq_rational_normalized hf hg
    isLFCompatibleSystem_lfSmoothExMat (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) heq ha00 hb11
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, hs0, hs1⟩
  · rw [h0 x hx]
    simp only [lfSmoothExMat, lfNormalizedSystem_zero_zero, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hd : 0 < x + 1 := by linarith [hx.1]
    have hd' : 0 < -(-1 / 2 : ℝ) * x + 1 + (-1 / 2 : ℝ) := by linarith [hx.1]
    exact (div_eq_div_iff hd'.ne' hd.ne').mpr (by ring)
  · rw [h1 x hx]
    simp only [lfSmoothExMat, lfNormalizedSystem_one_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hd : 0 < 3 - x := by linarith [hx.2]
    have hd' : 0 < -(1 / 2 : ℝ) * x + 1 + (1 / 2 : ℝ) := by linarith [hx.2]
    exact (div_eq_div_iff hd'.ne' hd.ne').mpr (by ring)

end ExampleLFSmooth

/-! ### Example 6.4: Non-linear singular pair -/

section ExampleNonlinear

/-- Target function family $\{g_{i,j}\}_{i,j \in \{0,1\}}$ for Example 6.4
(`\label{exa:nl}`, line 648):
$g_{0,0}(x) = x^2 / (x + 1)$, $g_{0,1}(x) = (x + 1) / 2$,
$g_{1,0}(x) = x^{3/2} / 8$, $g_{1,1}(x) = (7x + 1) / 8$. -/
noncomputable def nlExG (i j : Fin 2) (x : ℝ) : ℝ :=
  match i, j with
  | 0, 0 => x ^ 2 / (x + 1)
  | 0, 1 => (x + 1) / 2
  | 1, 0 => Real.rpow x (3 / 2 : ℝ) / 8
  | 1, 1 => (7 * x + 1) / 8

private lemma nlExG_00_sub_eq {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    nlExG 0 0 x - nlExG 0 0 y =
      (x - y) * (x * y + x + y) / ((x + 1) * (y + 1)) := by
  have hx1 : x + 1 ≠ 0 := by linarith [hx.1]
  have hy1 : y + 1 ≠ 0 := by linarith [hy.1]
  simp only [nlExG]
  field_simp [hx1, hy1]
  ring

private lemma nlExG_00_lipschitzOnWith :
    LipschitzOnWith (3 / 4 : NNReal) (nlExG 0 0) (Set.Icc (0 : ℝ) 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq, nlExG_00_sub_eq hx hy]
  have hx1 : 0 < x + 1 := by linarith [hx.1]
  have hy1 : 0 < y + 1 := by linarith [hy.1]
  have hnum_nn : 0 ≤ x * y + x + y := by nlinarith [hx.1, hy.1]
  rw [abs_div, abs_mul, abs_of_nonneg hnum_nn, abs_of_pos (mul_pos hx1 hy1)]
  rw [div_le_iff₀ (mul_pos hx1 hy1)]
  have hcoe : ((3 / 4 : NNReal) : ℝ) = 3 / 4 := by norm_num
  rw [hcoe]
  have hpoly : 4 * (x * y + x + y) ≤ 3 * ((x + 1) * (y + 1)) := by
    nlinarith [hx.2, hy.2]
  nlinarith [abs_nonneg (x - y)]

private lemma nlExG_00_strictMonoOn : StrictMonoOn (nlExG 0 0) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [← sub_pos, nlExG_00_sub_eq hy hx]
  have hx1 : 0 < x + 1 := by linarith [hx.1]
  have hy1 : 0 < y + 1 := by linarith [hy.1]
  have hnum : 0 < y * x + y + x := by nlinarith [hx.1, hy.1, hxy]
  exact div_pos (mul_pos (sub_pos.mpr hxy) hnum) (mul_pos hy1 hx1)

private lemma rpow_three_halves_eq_sqrt_cube {x : ℝ} (hx : 0 ≤ x) :
    Real.rpow x (3 / 2 : ℝ) = Real.sqrt x ^ 3 := by
  have h32 : (3 / 2 : ℝ) = (1 / 2 : ℝ) * ((3 : ℕ) : ℝ) := by norm_num
  calc Real.rpow x (3 / 2 : ℝ) = x ^ ((1 / 2 : ℝ) * ((3 : ℕ) : ℝ)) := by rw [h32]; rfl
    _ = (x ^ (1 / 2 : ℝ)) ^ ((3 : ℕ) : ℝ) := Real.rpow_mul hx _ _
    _ = Real.sqrt x ^ 3 := by rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow]

private lemma nlExG_10_sub_eq {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    nlExG 1 0 x - nlExG 1 0 y =
      (Real.sqrt x - Real.sqrt y) *
        (Real.sqrt x ^ 2 + Real.sqrt x * Real.sqrt y + Real.sqrt y ^ 2) / 8 := by
  simp only [nlExG]
  rw [rpow_three_halves_eq_sqrt_cube hx.1, rpow_three_halves_eq_sqrt_cube hy.1]
  ring

private lemma nlExG_10_lipschitzOnWith :
    LipschitzOnWith (3 / 16 : NNReal) (nlExG 1 0) (Set.Icc (0 : ℝ) 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq, nlExG_10_sub_eq hx hy]
  set u : ℝ := Real.sqrt x
  set v : ℝ := Real.sqrt y
  have hu0 : 0 ≤ u := Real.sqrt_nonneg x
  have hv0 : 0 ≤ v := Real.sqrt_nonneg y
  have hu1 : u ≤ 1 := Real.sqrt_le_one.mpr hx.2
  have hv1 : v ≤ 1 := Real.sqrt_le_one.mpr hy.2
  have hxy_diff : |x - y| = |u - v| * (u + v) := by
    have hsq : x - y = (u - v) * (u + v) := by
      have hux : u ^ 2 = x := Real.sq_sqrt hx.1
      have hvy : v ^ 2 = y := Real.sq_sqrt hy.1
      nlinarith
    rw [hsq, abs_mul, abs_of_nonneg (add_nonneg hu0 hv0)]
  have hquad_nn : 0 ≤ u ^ 2 + u * v + v ^ 2 := by nlinarith
  have hquad_le : 2 * (u ^ 2 + u * v + v ^ 2) ≤ 3 * (u + v) := by
    nlinarith
  have hcoe : ((3 / 16 : NNReal) : ℝ) = 3 / 16 := by norm_num
  rw [hcoe, hxy_diff, abs_div, abs_mul, abs_of_nonneg hquad_nn,
    abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  nlinarith [abs_nonneg (u - v)]

private lemma nlExG_10_strictMonoOn : StrictMonoOn (nlExG 1 0) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [← sub_pos, nlExG_10_sub_eq hy hx]
  have hsqrt_lt : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx.1 hxy
  have hsqrt_pos : 0 < Real.sqrt y := lt_of_le_of_lt (Real.sqrt_nonneg x) hsqrt_lt
  have hquad : 0 < Real.sqrt y ^ 2 + Real.sqrt y * Real.sqrt x + Real.sqrt x ^ 2 := by
    nlinarith [Real.sqrt_nonneg x]
  exact div_pos (mul_pos (sub_pos.mpr hsqrt_lt) hquad) (by norm_num)

private lemma nlExG_01_lipschitzOnWith :
    LipschitzOnWith (1 / 2 : NNReal) (nlExG 0 1) (Set.Icc (0 : ℝ) 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x _ y _
  have hcoe : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
  rw [Real.dist_eq, Real.dist_eq, hcoe]
  simp only [nlExG]
  have hid : (x + 1) / 2 - (y + 1) / 2 = (1 / 2 : ℝ) * (x - y) := by ring
  rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

private lemma nlExG_11_lipschitzOnWith :
    LipschitzOnWith (7 / 8 : NNReal) (nlExG 1 1) (Set.Icc (0 : ℝ) 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x _ y _
  have hcoe : ((7 / 8 : NNReal) : ℝ) = 7 / 8 := by norm_num
  rw [Real.dist_eq, Real.dist_eq, hcoe]
  simp only [nlExG]
  have hid : (7 * x + 1) / 8 - (7 * y + 1) / 8 = (7 / 8 : ℝ) * (x - y) := by ring
  rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 8)]

/-- `nlExG` is a compatible system on $[0, 1]$ with comparison function $t \mapsto (7 / 8) t$. -/
theorem isCompatibleSystem_nlExG :
    IsCompatibleSystem (fun t : ℝ ↦ (7 / 8 : ℝ) * t) nlExG := by
  have hcomp : IsComparisonFunction (fun t : ℝ ↦ (7 / 8 : ℝ) * t) :=
    isComparisonFunction_const_mul (by norm_num) (by norm_num)
  have h00_0 : nlExG 0 0 0 = 0 := by simp [nlExG]
  have h00_1 : nlExG 0 0 1 = 1 / 2 := by simp [nlExG]; norm_num
  have h01_0 : nlExG 0 1 0 = 1 / 2 := by simp [nlExG]
  have h01_1 : nlExG 0 1 1 = 1 := by simp [nlExG]
  have h10_0 : nlExG 1 0 0 = 0 := by simp [nlExG]
  have h10_1 : nlExG 1 0 1 = 1 / 8 := by simp [nlExG]
  have h11_0 : nlExG 1 1 0 = 1 / 8 := by simp [nlExG]
  have h11_1 : nlExG 1 1 1 = 1 := by simp [nlExG]; norm_num
  refine ⟨hcomp, ?_, ?_, ?_, ?_⟩
  · intro i j x hx
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
    · refine ⟨?_, ?_⟩
      · simp only [nlExG]
        have hx1 : 0 < x + 1 := by linarith [hx.1]
        exact div_nonneg (sq_nonneg x) hx1.le
      · calc nlExG 0 0 x ≤ nlExG 0 0 1 :=
              nlExG_00_strictMonoOn.monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2
          _ ≤ 1 := by rw [h00_1]; norm_num
    · simp only [nlExG, Set.mem_Icc] at hx ⊢
      constructor <;> linarith [hx.1, hx.2]
    · refine ⟨?_, ?_⟩
      · simp only [nlExG]
        exact div_nonneg (Real.rpow_nonneg hx.1 _) (by norm_num)
      · calc nlExG 1 0 x ≤ nlExG 1 0 1 :=
              nlExG_10_strictMonoOn.monotoneOn hx ⟨zero_le_one, le_rfl⟩ hx.2
          _ ≤ 1 := by rw [h10_1]; norm_num
    · simp only [nlExG, Set.mem_Icc] at hx ⊢
      constructor <;> linarith [hx.1, hx.2]
  · intro i j x hx y hy hxy
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
    · exact nlExG_00_strictMonoOn hx hy hxy
    · simp only [nlExG]; linarith
    · exact nlExG_10_strictMonoOn hx hy hxy
    · simp only [nlExG]; linarith
  · intro i j
    refine ⟨hcomp, fun x hx y hy ↦ ?_⟩
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
    · have h := lipschitzOnWith_iff_dist_le_mul.mp nlExG_00_lipschitzOnWith x hx y hy
      have hcoe : ((3 / 4 : NNReal) : ℝ) = 3 / 4 := by norm_num
      rw [Real.dist_eq, Real.dist_eq, hcoe] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
    · have h := lipschitzOnWith_iff_dist_le_mul.mp nlExG_01_lipschitzOnWith x hx y hy
      have hcoe : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
      rw [Real.dist_eq, Real.dist_eq, hcoe] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
    · have h := lipschitzOnWith_iff_dist_le_mul.mp nlExG_10_lipschitzOnWith x hx y hy
      have hcoe : ((3 / 16 : NNReal) : ℝ) = 3 / 16 := by norm_num
      rw [Real.dist_eq, Real.dist_eq, hcoe] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
    · have h := lipschitzOnWith_iff_dist_le_mul.mp nlExG_11_lipschitzOnWith x hx y hy
      have hcoe : ((7 / 8 : NNReal) : ℝ) = 7 / 8 := by norm_num
      rw [Real.dist_eq, Real.dist_eq, hcoe] at h
      exact h
  · intro i
    rcases fin_two_cases i with rfl | rfl
    · rw [h00_0, h00_1, h01_0, h01_1]; norm_num
    · rw [h10_0, h10_1, h11_0, h11_1]; norm_num

/-- Upper bound $\prod_{i,j \in \{0,1\}} \|g_{i,j}\|_{\mathrm{Lip}} \le 63 / 1024 < 1 / 16$ for
Example 5.4 (`\label{exa:nl}`, line 649). -/
theorem prod_unitLipschitzNorm_nlExG_le :
    (∏ i : Fin 2, ∏ j : Fin 2, unitLipschitzNorm (nlExG i j)) ≤ 63 / 1024 := by
  have h00 : unitLipschitzNorm (nlExG 0 0) ≤ 3 / 4 := by
    simpa using unitLipschitzNorm_le_of_lipschitzOnWith nlExG_00_lipschitzOnWith
  have h01 : unitLipschitzNorm (nlExG 0 1) ≤ 1 / 2 := by
    simpa using unitLipschitzNorm_le_of_lipschitzOnWith nlExG_01_lipschitzOnWith
  have h10 : unitLipschitzNorm (nlExG 1 0) ≤ 3 / 16 := by
    simpa using unitLipschitzNorm_le_of_lipschitzOnWith nlExG_10_lipschitzOnWith
  have h11 : unitLipschitzNorm (nlExG 1 1) ≤ 7 / 8 := by
    simpa using unitLipschitzNorm_le_of_lipschitzOnWith nlExG_11_lipschitzOnWith
  have hnn00 := unitLipschitzNorm_nonneg (nlExG 0 0)
  have hnn01 := unitLipschitzNorm_nonneg (nlExG 0 1)
  have hnn10 := unitLipschitzNorm_nonneg (nlExG 1 0)
  have hnn11 := unitLipschitzNorm_nonneg (nlExG 1 1)
  simp only [Fin.prod_univ_two]
  have hprod0 : unitLipschitzNorm (nlExG 0 0) * unitLipschitzNorm (nlExG 0 1) ≤
      (3 / 4 : ℝ) * (1 / 2) :=
    mul_le_mul h00 h01 hnn01 (by norm_num)
  have hprod1 : unitLipschitzNorm (nlExG 1 0) * unitLipschitzNorm (nlExG 1 1) ≤
      (3 / 16 : ℝ) * (7 / 8) :=
    mul_le_mul h10 h11 hnn11 (by norm_num)
  have hprod :
      (unitLipschitzNorm (nlExG 0 0) * unitLipschitzNorm (nlExG 0 1)) *
        (unitLipschitzNorm (nlExG 1 0) * unitLipschitzNorm (nlExG 1 1)) ≤
      ((3 / 4 : ℝ) * (1 / 2)) * ((3 / 16 : ℝ) * (7 / 8)) :=
    mul_le_mul hprod0 hprod1 (mul_nonneg hnn10 hnn11) (by norm_num)
  linarith

/-- **Example 5.4 (`\label{exa:nl}`, line 650)**: both canonical solution components $\varphi_0$
and $\varphi_1$ (as well as any continuous boundary-normalized solutions) associated with
`dyadicSystem` and `nlExG` are singular on $(0, 1)$. -/
theorem nonlinearExample_isSingular :
    IsSingularOnUnitInterval
      (conjSol (maxHalfComparison (fun t : ℝ ↦ (7 / 8 : ℝ) * t)) dyadicSystem nlExG 0) ∧
    IsSingularOnUnitInterval
      (conjSol (maxHalfComparison (fun t : ℝ ↦ (7 / 8 : ℝ) * t)) dyadicSystem nlExG 1) := by
  have hprod_lt :
      (∏ i : Fin 2, ∏ j : Fin 2, unitLipschitzNorm (nlExG i j)) < 1 / 16 :=
    prod_unitLipschitzNorm_nlExG_le.trans_lt (by norm_num)
  exact ⟨conjSol_dyadic_isSingular_of_prod_unitLipschitzNorm_lt isCompatibleSystem_nlExG hprod_lt 0,
    conjSol_dyadic_isSingular_of_prod_unitLipschitzNorm_lt isCompatibleSystem_nlExG hprod_lt 1⟩

end ExampleNonlinear

end Papers.arxiv_2603_21536
