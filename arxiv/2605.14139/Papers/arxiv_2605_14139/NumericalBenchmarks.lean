module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abu Safyan Ali, Elisa Calzola, Giacomo
   Dimarco, Lorenzo Pareschi, Thomas Rey, "How opinions shape epidemics: a graphon-based kinetic
   approach", arXiv:2605.14139 (v1), https://arxiv.org/abs/2605.14139. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14139.ContactDynamics
public import Papers.arxiv_2605_14139.OpinionDynamics

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Graphon Benchmark Kernels and Initial Opinion--Epidemic Distributions

This module formalizes the separable benchmark graphon, strict degree positivity and normalization
bounds, `GraphonI`-coupled bounded-confidence and network-modulated interaction kernels, and the
piecewise initial opinion and four-compartment SEIR kinetic densities from the numerical benchmark
setups of `arXiv:2605.14139v1` under standard Lean axioms.

## Implementation notes

In the piecewise auxiliary functions `\bar g_{1,\mathcal J}(w, x)` and
`\bar g_{2,\mathcal J}(w, x)` of the contact-threshold benchmark configurations, the branch
condition compares the physical contact variable `z` against the contact threshold `\kappa_z` even
though `z` is suppressed from the left-hand display notation. Following standard formalization
practice for informal piecewise notation, `auxSetting1a` and `auxSetting2a` take `z` and `κz` as
explicit arguments.

## Main declarations

- `Papers.arxiv_2605_14139.separableGraphon`: the separable benchmark graphon
  `exp(-(x ^ (7 / 10) + y ^ (7 / 10)))` on `(I, volume)`, together with strict lower bounds
  `exp_neg_two_le_separableGraphon`, `exp_neg_two_le_inDegree_separableGraphon`,
  `inDegree_separableGraphon_pos`, `outDegree_separableGraphon_pos`,
  `integral_inDegree_separableGraphon_pos`, `normalizedInDegree_separableGraphon_pos`, and exact
  normalization `integral_normalizedInDegree_separableGraphon`.
- `Papers.arxiv_2605_14139.graphonInfluenceRatio`, `graphonKernelP1`, `graphonKernelP2`,
  `graphonKernelP3`: `GraphonI`-coupled connectivity influence ratio and interaction kernels, with
  `[0, 1]` range bounds (`graphonInfluenceRatio_mem_Icc`, `graphonKernelP1_mem_Icc`,
  `graphonKernelP2_mem_Icc`, `graphonKernelP3_mem_Icc`), diagonal evaluation
  `graphonInfluenceRatio_diag_eq_half`, and unconditional `[0, 1]` bounds on `separableGraphon` at
  `α = 6`.
- `Papers.arxiv_2605_14139.initOpinionSection4`, `auxSetting1a`, `initSetting1a`,
  `auxSetting2a`, `initSetting2a`, `auxSetting1b`, `initSetting1b`, `auxSetting2b`,
  `initSetting2b`: single-group and four-compartment SEIR initial distributions, nonnegativity,
  interior strict positivity, and `numericalBenchmarks_witness`.

## Source correspondence

- Section 4.1 (`arXiv:2605.14139v1`, `\eqref{eq:separableg}`, `\eqref{eq:kernels}`, lines
  1253--1286): `separableGraphon`, `exp_neg_two_le_separableGraphon`,
  `exp_neg_two_le_inDegree_separableGraphon`, `inDegree_separableGraphon_pos`,
  `outDegree_separableGraphon_pos`, `integral_inDegree_separableGraphon_pos`,
  `integral_normalizedInDegree_separableGraphon`, `initOpinionSection4`, `graphonInfluenceRatio`,
  `graphonKernelP1`, `graphonKernelP2`, and `graphonKernelP3`.
- Section 4.2 (`arXiv:2605.14139v1`, Setting 1a and Setting 2a, `\eqref{eq:aux_setting1a}`,
  `\eqref{eq:init_set1a}`, `\eqref{eq:aux_setting2a}`, `\eqref{eq:init_set2a}`, lines 1349--1400):
  `auxSetting1a`, `initSetting1a`, `auxSetting2a`, and `initSetting2a`.
- Section 4.3 (`arXiv:2605.14139v1`, Setting 1b and Setting 2b, `\eqref{eq:aux_setting1}`,
  `\eqref{eq:init_set1}`, `\eqref{eq:aux_setting2}`, `\eqref{eq:init_set2}`, lines 1421--1471):
  `auxSetting1b`, `initSetting1b`, `auxSetting2b`, `initSetting2b`, and
  `numericalBenchmarks_witness`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped unitInterval

namespace Papers.arxiv_2605_14139

/-! ### 1. Separable benchmark graphon and strict connectivity bounds -/

/-- Separable benchmark graphon `exp(-(x ^ (7 / 10) + y ^ (7 / 10)))` on the unit interval
`(I, volume)`. -/
noncomputable def separableGraphon : GraphonI where
  toFun x y := Real.exp (-((x : ℝ) ^ (7 / 10 : ℝ) + (y : ℝ) ^ (7 / 10 : ℝ)))
  symm' x y := by simp only [add_comm]
  meas' := by
    have h1 : Continuous (fun p : I × I ↦ (p.1 : ℝ) ^ (7 / 10 : ℝ)) :=
      (continuous_subtype_val.comp continuous_fst).rpow_const (fun _ ↦ Or.inr (by norm_num))
    have h2 : Continuous (fun p : I × I ↦ (p.2 : ℝ) ^ (7 / 10 : ℝ)) :=
      (continuous_subtype_val.comp continuous_snd).rpow_const (fun _ ↦ Or.inr (by norm_num))
    exact (Real.continuous_exp.comp (h1.add h2).neg).measurable
  bdd' := ⟨1, fun x y ↦ by
    have hpos : 0 ≤ Real.exp (-((x : ℝ) ^ (7 / 10 : ℝ) + (y : ℝ) ^ (7 / 10 : ℝ))) :=
      (Real.exp_pos _).le
    have hle : Real.exp (-((x : ℝ) ^ (7 / 10 : ℝ) + (y : ℝ) ^ (7 / 10 : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hx : 0 ≤ (x : ℝ) ^ (7 / 10 : ℝ) := Real.rpow_nonneg x.2.1 _
      have hy : 0 ≤ (y : ℝ) ^ (7 / 10 : ℝ) := Real.rpow_nonneg y.2.1 _
      linarith
    exact abs_le.2 ⟨by linarith, hle⟩⟩
  mem01' x y := by
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    have hx : 0 ≤ (x : ℝ) ^ (7 / 10 : ℝ) := Real.rpow_nonneg x.2.1 _
    have hy : 0 ≤ (y : ℝ) ^ (7 / 10 : ℝ) := Real.rpow_nonneg y.2.1 _
    linarith

/-- Pointwise evaluation of `separableGraphon`. -/
@[simp]
theorem separableGraphon_apply (x y : I) :
    separableGraphon x y = Real.exp (-((x : ℝ) ^ (7 / 10 : ℝ) + (y : ℝ) ^ (7 / 10 : ℝ))) := by
  rfl

/-- Symmetry of `separableGraphon`. -/
theorem separableGraphon_symm (x y : I) : separableGraphon x y = separableGraphon y x :=
  separableGraphon.symm x y

/-- Joint measurability of `separableGraphon` on `I × I`. -/
theorem separableGraphon_measurable :
    Measurable (Function.uncurry (separableGraphon : I → I → ℝ)) :=
  separableGraphon.measurable

/-- Pointwise `[0, 1]` range membership of `separableGraphon`. -/
theorem separableGraphon_mem_Icc (x y : I) :
    separableGraphon x y ∈ Set.Icc (0 : ℝ) 1 :=
  separableGraphon.mem_Icc x y

/-- Pointwise nonnegativity of `separableGraphon`. -/
theorem separableGraphon_nonneg (x y : I) : 0 ≤ separableGraphon x y :=
  separableGraphon.nonneg x y

/-- Pointwise upper bound `separableGraphon x y ≤ 1`. -/
theorem separableGraphon_le_one (x y : I) : separableGraphon x y ≤ 1 :=
  separableGraphon.le_one x y

/-- Uniform positive lower bound `exp(-2) ≤ separableGraphon x y` across `I × I`. -/
theorem exp_neg_two_le_separableGraphon (x y : I) :
    Real.exp (-2) ≤ separableGraphon x y := by
  rw [separableGraphon_apply, Real.exp_le_exp]
  have hx : (x : ℝ) ^ (7 / 10 : ℝ) ≤ 1 := Real.rpow_le_one x.2.1 x.2.2 (by norm_num)
  have hy : (y : ℝ) ^ (7 / 10 : ℝ) ≤ 1 := Real.rpow_le_one y.2.1 y.2.2 (by norm_num)
  linarith

private lemma continuous_exp_neg_rpow :
    Continuous (fun u : I ↦ Real.exp (-((u : ℝ) ^ (7 / 10 : ℝ)))) :=
  Real.continuous_exp.comp
    (continuous_subtype_val.rpow_const (fun _ ↦ Or.inr (by norm_num))).neg

private lemma integrable_separableSlice (x : I) :
    Integrable (fun y : I ↦ separableGraphon x y) volume := by
  have hcont : Continuous (fun y : I ↦ separableGraphon x y) := by
    have hfun : (fun y : I ↦ separableGraphon x y) =
        fun y : I ↦ Real.exp (-((x : ℝ) ^ (7 / 10 : ℝ))) *
          Real.exp (-((y : ℝ) ^ (7 / 10 : ℝ))) := by
      ext y
      rw [separableGraphon_apply, neg_add, Real.exp_add]
    rw [hfun]
    exact continuous_const.mul continuous_exp_neg_rpow
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_inDegree_separableGraphon :
    Integrable (inDegree separableGraphon) volume := by
  have hcont : Continuous (inDegree separableGraphon) := by
    have hfun : inDegree separableGraphon =
        fun x : I ↦ Real.exp (-((x : ℝ) ^ (7 / 10 : ℝ))) *
          ∫ y : I, Real.exp (-((y : ℝ) ^ (7 / 10 : ℝ))) := by
      ext x
      rw [inDegree_def]
      have hslice : (fun y : I ↦ separableGraphon x y) =
          fun y : I ↦ Real.exp (-((x : ℝ) ^ (7 / 10 : ℝ))) *
            Real.exp (-((y : ℝ) ^ (7 / 10 : ℝ))) := by
        ext y
        rw [separableGraphon_apply, neg_add, Real.exp_add]
      rw [hslice, integral_const_mul]
    rw [hfun]
    exact continuous_exp_neg_rpow.mul continuous_const
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Uniform lower bound `exp(-2) ≤ inDegree separableGraphon x` at every network position `x`. -/
theorem exp_neg_two_le_inDegree_separableGraphon (x : I) :
    Real.exp (-2) ≤ inDegree separableGraphon x := by
  rw [inDegree_def]
  calc
    Real.exp (-2) = ∫ _ : I, Real.exp (-2) := by
      rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ y : I, separableGraphon x y :=
      integral_mono (integrable_const _) (integrable_separableSlice x)
        (exp_neg_two_le_separableGraphon x)

/-- Strict positivity of the in-degree of `separableGraphon` at every network position `x`. -/
theorem inDegree_separableGraphon_pos (x : I) :
    0 < inDegree separableGraphon x :=
  lt_of_lt_of_le (Real.exp_pos (-2)) (exp_neg_two_le_inDegree_separableGraphon x)

/-- Strict positivity of the out-degree of `separableGraphon` at every network position `y`. -/
theorem outDegree_separableGraphon_pos (y : I) :
    0 < outDegree separableGraphon y := by
  rw [← inDegree_eq_outDegree]
  exact inDegree_separableGraphon_pos y

/-- Strict positivity of the integrated in-degree `∫ u, inDegree separableGraphon u`. -/
theorem integral_inDegree_separableGraphon_pos :
    0 < ∫ u : I, inDegree separableGraphon u := by
  have hle : Real.exp (-2) ≤ ∫ u : I, inDegree separableGraphon u := by
    calc
      Real.exp (-2) = ∫ _ : I, Real.exp (-2) := by
        rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ u : I, inDegree separableGraphon u :=
        integral_mono (integrable_const _) integrable_inDegree_separableGraphon
          exp_neg_two_le_inDegree_separableGraphon
  exact lt_of_lt_of_le (Real.exp_pos (-2)) hle

/-- Strict positivity of the normalized in-degree of `separableGraphon` at every `x ∈ I`. -/
theorem normalizedInDegree_separableGraphon_pos (x : I) :
    0 < normalizedInDegree separableGraphon x := by
  rw [normalizedInDegree_def]
  exact div_pos (inDegree_separableGraphon_pos x) integral_inDegree_separableGraphon_pos

/-- Exact probability normalization `∫ x, normalizedInDegree separableGraphon x = 1`. -/
theorem integral_normalizedInDegree_separableGraphon :
    ∫ x : I, normalizedInDegree separableGraphon x = 1 :=
  integral_normalizedInDegree_eq_one separableGraphon integral_inDegree_separableGraphon_pos

/-! ### 2. `GraphonI`-coupled connectivity influence ratio and interaction kernels -/

/-- Network connectivity influence ratio
`H(x, y) = (outDegree B y) ^ α / ((inDegree B x) ^ α + (outDegree B y) ^ α)` for a unit-interval
graphon `B : GraphonI`. -/
noncomputable def graphonInfluenceRatio (α : ℝ) (B : GraphonI) (x y : I) : ℝ :=
  (outDegree B y) ^ α / ((inDegree B x) ^ α + (outDegree B y) ^ α)

/-- Defining quotient of `graphonInfluenceRatio`. -/
@[simp]
theorem graphonInfluenceRatio_def (α : ℝ) (B : GraphonI) (x y : I) :
    graphonInfluenceRatio α B x y =
      (outDegree B y) ^ α / ((inDegree B x) ^ α + (outDegree B y) ^ α) := by
  rfl

/-- Whenever `0 < inDegree B x`, `graphonInfluenceRatio α B x y` has a strictly positive
denominator and lies in `[0, 1]`. -/
theorem graphonInfluenceRatio_mem_Icc (α : ℝ) (B : GraphonI) (x y : I)
    (hx : 0 < inDegree B x) :
    graphonInfluenceRatio α B x y ∈ Set.Icc (0 : ℝ) 1 := by
  have hy : 0 ≤ outDegree B y := by
    rw [← inDegree_eq_outDegree]
    exact inDegree_nonneg B y
  have hpos : 0 < (inDegree B x) ^ α + (outDegree B y) ^ α :=
    influenceRatio_denom_pos α (fun _ ↦ inDegree B x) (fun _ ↦ outDegree B y) 0 0 hx hy
  simpa only [influenceRatio_def, graphonInfluenceRatio_def] using
    influenceRatio_mem_Icc α (fun _ ↦ inDegree B x) (fun _ ↦ outDegree B y) 0 0 hx.le hy hpos

/-- Along the diagonal `y = x`, symmetry of `B` implies `inDegree B x = outDegree B x`, so
`graphonInfluenceRatio α B x x = 1 / 2` whenever `0 < inDegree B x`. -/
theorem graphonInfluenceRatio_diag_eq_half (α : ℝ) (B : GraphonI) (x : I)
    (hx : 0 < inDegree B x) :
    graphonInfluenceRatio α B x x = 1 / 2 := by
  rw [graphonInfluenceRatio_def, ← inDegree_eq_outDegree]
  have hpos : 0 < (inDegree B x) ^ α := Real.rpow_pos_of_pos hx α
  field_simp [hpos.ne']
  ring

/-- First graphon-coupled opinion interaction kernel
`P_1(w, w_*, x, y) = χ(|w - w_*| < 1) * H(x, y)`. -/
noncomputable def graphonKernelP1 (α : ℝ) (B : GraphonI) (w wStar : ℝ) (x y : I) : ℝ :=
  if |w - wStar| < 1 then graphonInfluenceRatio α B x y else 0

/-- Defining formula of `graphonKernelP1`. -/
@[simp]
theorem graphonKernelP1_def (α : ℝ) (B : GraphonI) (w wStar : ℝ) (x y : I) :
    graphonKernelP1 α B w wStar x y =
      if |w - wStar| < 1 then graphonInfluenceRatio α B x y else 0 := by
  rfl

/-- Second graphon-coupled opinion interaction kernel
`P_2(w, w_*, x, y) = χ(|w - w_*| < (3 / 2) * H(x, y))`. -/
noncomputable def graphonKernelP2 (α : ℝ) (B : GraphonI) (w wStar : ℝ) (x y : I) : ℝ :=
  if |w - wStar| < (3 / 2 : ℝ) * graphonInfluenceRatio α B x y then 1 else 0

/-- Defining formula of `graphonKernelP2`. -/
@[simp]
theorem graphonKernelP2_def (α : ℝ) (B : GraphonI) (w wStar : ℝ) (x y : I) :
    graphonKernelP2 α B w wStar x y =
      if |w - wStar| < (3 / 2 : ℝ) * graphonInfluenceRatio α B x y then 1 else 0 := by
  rfl

/-- Third graphon-coupled opinion interaction kernel
`P_3(w, w_*, x, y) = χ(|w - w_*| < (3 / 2) * H(x, y)) * H(x, y)`. -/
noncomputable def graphonKernelP3 (α : ℝ) (B : GraphonI) (w wStar : ℝ) (x y : I) : ℝ :=
  if |w - wStar| < (3 / 2 : ℝ) * graphonInfluenceRatio α B x y then
    graphonInfluenceRatio α B x y
  else 0

/-- Defining formula of `graphonKernelP3`. -/
@[simp]
theorem graphonKernelP3_def (α : ℝ) (B : GraphonI) (w wStar : ℝ) (x y : I) :
    graphonKernelP3 α B w wStar x y =
      if |w - wStar| < (3 / 2 : ℝ) * graphonInfluenceRatio α B x y then
        graphonInfluenceRatio α B x y
      else 0 := by
  rfl

/-- Multiplicative factorization `P_3 = P_2 * H` for `GraphonI`-coupled kernels. -/
theorem graphonKernelP3_eq_graphonKernelP2_mul (α : ℝ) (B : GraphonI) (w wStar : ℝ) (x y : I) :
    graphonKernelP3 α B w wStar x y =
      graphonKernelP2 α B w wStar x y * graphonInfluenceRatio α B x y := by
  rw [graphonKernelP3_def, graphonKernelP2_def]
  split_ifs <;> simp

/-- Range bound `graphonKernelP1 α B w wStar x y ∈ [0, 1]` whenever `0 < inDegree B x`. -/
theorem graphonKernelP1_mem_Icc (α : ℝ) (B : GraphonI) (w wStar : ℝ) (x y : I)
    (hx : 0 < inDegree B x) :
    graphonKernelP1 α B w wStar x y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [graphonKernelP1_def]
  split_ifs
  · exact graphonInfluenceRatio_mem_Icc α B x y hx
  · norm_num

/-- Unconditional `[0, 1]` range bound for `graphonKernelP2`. -/
theorem graphonKernelP2_mem_Icc (α : ℝ) (B : GraphonI) (w wStar : ℝ) (x y : I) :
    graphonKernelP2 α B w wStar x y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [graphonKernelP2_def]
  split_ifs <;> norm_num

/-- Range bound `graphonKernelP3 α B w wStar x y ∈ [0, 1]` whenever `0 < inDegree B x`. -/
theorem graphonKernelP3_mem_Icc (α : ℝ) (B : GraphonI) (w wStar : ℝ) (x y : I)
    (hx : 0 < inDegree B x) :
    graphonKernelP3 α B w wStar x y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [graphonKernelP3_def]
  split_ifs
  · exact graphonInfluenceRatio_mem_Icc α B x y hx
  · norm_num

/-- Unconditional `[0, 1]` range bound for `graphonKernelP1` on `separableGraphon` at `α = 6`. -/
theorem graphonKernelP1_separableGraphon_mem_Icc (w wStar : ℝ) (x y : I) :
    graphonKernelP1 6 separableGraphon w wStar x y ∈ Set.Icc (0 : ℝ) 1 :=
  graphonKernelP1_mem_Icc 6 separableGraphon w wStar x y (inDegree_separableGraphon_pos x)

/-- Unconditional `[0, 1]` range bound for `graphonKernelP2` on `separableGraphon` at `α = 6`. -/
theorem graphonKernelP2_separableGraphon_mem_Icc (w wStar : ℝ) (x y : I) :
    graphonKernelP2 6 separableGraphon w wStar x y ∈ Set.Icc (0 : ℝ) 1 :=
  graphonKernelP2_mem_Icc 6 separableGraphon w wStar x y

/-- Unconditional `[0, 1]` range bound for `graphonKernelP3` on `separableGraphon` at `α = 6`. -/
theorem graphonKernelP3_separableGraphon_mem_Icc (w wStar : ℝ) (x y : I) :
    graphonKernelP3 6 separableGraphon w wStar x y ∈ Set.Icc (0 : ℝ) 1 :=
  graphonKernelP3_mem_Icc 6 separableGraphon w wStar x y (inDegree_separableGraphon_pos x)

/-! ### 3. Initial opinion and four-compartment SEIR distributions -/

/-- Initial single-population opinion-degree density centered at `-1 / 2` for highly connected
agents (`κ * sSup (range di) ≤ di x`) and `+1 / 2` otherwise, with standard deviation `1 / 5`. -/
noncomputable def initOpinionSection4 (K κ : ℝ) (di : I → ℝ) (x : I) (w : ℝ) : ℝ :=
  K * if κ * sSup (Set.range di) ≤ di x then
    Real.exp (-((w - (-1 / 2 : ℝ)) ^ 2 / (2 * (1 / 5 : ℝ) ^ 2))) * di x
  else
    Real.exp (-((w - (1 / 2 : ℝ)) ^ 2 / (2 * (1 / 5 : ℝ) ^ 2))) * di x

/-- Defining formula for `initOpinionSection4`. -/
@[simp]
theorem initOpinionSection4_def (K κ : ℝ) (di : I → ℝ) (x : I) (w : ℝ) :
    initOpinionSection4 K κ di x w =
      K * if κ * sSup (Set.range di) ≤ di x then
        Real.exp (-((w - (-1 / 2 : ℝ)) ^ 2 / (2 * (1 / 5 : ℝ) ^ 2))) * di x
      else
        Real.exp (-((w - (1 / 2 : ℝ)) ^ 2 / (2 * (1 / 5 : ℝ) ^ 2))) * di x := by
  rfl

/-- Nonnegativity of `initOpinionSection4` when `0 ≤ K` and `0 ≤ di x`. -/
theorem initOpinionSection4_nonneg {K : ℝ} (κ : ℝ) {di : I → ℝ} {x : I} (w : ℝ)
    (hK : 0 ≤ K) (hdi : 0 ≤ di x) :
    0 ≤ initOpinionSection4 K κ di x w := by
  rw [initOpinionSection4_def]
  refine mul_nonneg hK ?_
  split_ifs
  · exact mul_nonneg (Real.exp_pos _).le hdi
  · exact mul_nonneg (Real.exp_pos _).le hdi

/-- Strict positivity of `initOpinionSection4` when `0 < K` and `0 < di x`. -/
theorem initOpinionSection4_pos {K : ℝ} (κ : ℝ) {di : I → ℝ} {x : I} (w : ℝ)
    (hK : 0 < K) (hdi : 0 < di x) :
    0 < initOpinionSection4 K κ di x w := by
  rw [initOpinionSection4_def]
  refine mul_pos hK ?_
  split_ifs
  · exact mul_pos (Real.exp_pos _) hdi
  · exact mul_pos (Real.exp_pos _) hdi

private lemma auxPiecewise_nonneg {K : ℝ} (cond : Prop) [Decidable cond] (center di_x : ℝ)
    (J : Compartment) (w : ℝ) (hK : 0 ≤ K) (hdi : 0 ≤ di_x) :
    0 ≤ K * if cond then
      (match J with
      | .S | .E => if w ≤ 0 then (1 : ℝ) else 0
      | .I | .R => if 0 ≤ w then (1 : ℝ) else 0) * di_x
    else
      Real.exp (-((w - center) ^ 2 / (5 / 1000 : ℝ))) * di_x := by
  refine mul_nonneg hK ?_
  cases J <;> dsimp only <;> split_ifs <;> positivity

private lemma auxPiecewise_pos {K : ℝ} (cond : Prop) [Decidable cond] (center di_x : ℝ)
    (J : Compartment) (w : ℝ) (hK : 0 < K) (hdi : 0 < di_x) :
    (¬ cond ∨ (((J = .S ∨ J = .E) ∧ w ≤ 0) ∨ ((J = .I ∨ J = .R) ∧ 0 ≤ w))) →
    0 < K * if cond then
      (match J with
      | .S | .E => if w ≤ 0 then (1 : ℝ) else 0
      | .I | .R => if 0 ≤ w then (1 : ℝ) else 0) * di_x
    else
      Real.exp (-((w - center) ^ 2 / (5 / 1000 : ℝ))) * di_x := by
  intro hw
  refine mul_pos hK ?_
  by_cases hc : cond
  · rw [ite_eq_left_iff.mpr fun hnc ↦ (hnc hc).elim]
    rcases hw.resolve_left (not_not.mpr hc) with ⟨rfl | rfl, hw0⟩ | ⟨rfl | rfl, hw0⟩ <;>
      dsimp only <;> rw [ite_eq_left_iff.mpr fun hnw ↦ (hnw hw0).elim, one_mul] <;> exact hdi
  · rw [ite_eq_right_iff.mpr fun hc' ↦ (hc hc').elim]
    exact mul_pos (Real.exp_pos _) hdi

/-- Auxiliary opinion-degree factor for the contact-threshold negative-leader benchmark
configuration, where high-contact individuals (`κz ≤ z`) hold opinions centered at `-7 / 10` and
lower-contact individuals (`z < κz`) hold piecewise constant opinions on `(-∞, 0]` for `S, E` and
`[0, ∞)` for `I, R`. -/
noncomputable def auxSetting1a (Kbar κz : ℝ) (di : I → ℝ) (J : Compartment)
    (z w : ℝ) (x : I) : ℝ :=
  Kbar * if z < κz then
    (match J with
    | .S | .E => if w ≤ 0 then (1 : ℝ) else 0
    | .I | .R => if 0 ≤ w then (1 : ℝ) else 0) * di x
  else
    Real.exp (-((w + (7 / 10 : ℝ)) ^ 2 / (5 / 1000 : ℝ))) * di x

/-- Defining formula for `auxSetting1a`. -/
@[simp]
theorem auxSetting1a_def (Kbar κz : ℝ) (di : I → ℝ) (J : Compartment) (z w : ℝ) (x : I) :
    auxSetting1a Kbar κz di J z w x =
      Kbar * if z < κz then
        (match J with
        | .S | .E => if w ≤ 0 then (1 : ℝ) else 0
        | .I | .R => if 0 ≤ w then (1 : ℝ) else 0) * di x
      else
        Real.exp (-((w + (7 / 10 : ℝ)) ^ 2 / (5 / 1000 : ℝ))) * di x := by
  rfl

/-- Nonnegativity of `auxSetting1a` when `0 ≤ Kbar` and `0 ≤ di x`. -/
theorem auxSetting1a_nonneg {Kbar : ℝ} (κz : ℝ) {di : I → ℝ} (J : Compartment)
    (z w : ℝ) {x : I} (hK : 0 ≤ Kbar) (hdi : 0 ≤ di x) :
    0 ≤ auxSetting1a Kbar κz di J z w x := by
  rw [auxSetting1a_def]
  have hrew : w + (7 / 10 : ℝ) = w - (-(7 / 10 : ℝ)) := by ring
  rw [hrew]
  exact auxPiecewise_nonneg (z < κz) (-(7 / 10 : ℝ)) (di x) J w hK hdi

/-- Initial four-compartment SEIR kinetic density for the contact-threshold negative-leader
benchmark configuration. -/
noncomputable def initSetting1a (ρ0 : Compartment → ℝ) (zBar μ lam δ Kbar κz : ℝ)
    (B : GraphonI) (J : Compartment) (z : ℝ) (x : I) (w : ℝ) : ℝ :=
  ρ0 J * contactEquilibriumPDF zBar μ lam δ z *
    auxSetting1a Kbar κz (inDegree B) J z w x * normalizedInDegree B x

/-- Defining formula for `initSetting1a`. -/
@[simp]
theorem initSetting1a_def (ρ0 : Compartment → ℝ) (zBar μ lam δ Kbar κz : ℝ)
    (B : GraphonI) (J : Compartment) (z : ℝ) (x : I) (w : ℝ) :
    initSetting1a ρ0 zBar μ lam δ Kbar κz B J z x w =
      ρ0 J * contactEquilibriumPDF zBar μ lam δ z *
        auxSetting1a Kbar κz (inDegree B) J z w x * normalizedInDegree B x := by
  rfl

/-- Nonnegativity of `initSetting1a` when `0 ≤ ρ0 J` and `0 ≤ Kbar`. -/
theorem initSetting1a_nonneg {ρ0 : Compartment → ℝ} (zBar μ lam δ : ℝ) {Kbar : ℝ} (κz : ℝ)
    (B : GraphonI) (J : Compartment) (z : ℝ) (x : I) (w : ℝ)
    (hρ : 0 ≤ ρ0 J) (hK : 0 ≤ Kbar) :
    0 ≤ initSetting1a ρ0 zBar μ lam δ Kbar κz B J z x w := by
  rw [initSetting1a_def]
  have hpdf : 0 ≤ contactEquilibriumPDF zBar μ lam δ z :=
    contactEquilibriumPDF_nonneg zBar μ lam δ z
  have haux : 0 ≤ auxSetting1a Kbar κz (inDegree B) J z w x :=
    auxSetting1a_nonneg κz J z w hK (inDegree_nonneg B x)
  have hnorm : 0 ≤ normalizedInDegree B x := by
    rw [normalizedInDegree_def]
    exact div_nonneg (inDegree_nonneg B x) (integral_nonneg (inDegree_nonneg B))
  exact mul_nonneg (mul_nonneg (mul_nonneg hρ hpdf) haux) hnorm

/-- Auxiliary opinion-degree factor for the contact-threshold positive-leader benchmark
configuration, where high-contact individuals (`κz ≤ z`) hold opinions centered at `+7 / 10`. -/
noncomputable def auxSetting2a (Kbar κz : ℝ) (di : I → ℝ) (J : Compartment)
    (z w : ℝ) (x : I) : ℝ :=
  Kbar * if z < κz then
    (match J with
    | .S | .E => if w ≤ 0 then (1 : ℝ) else 0
    | .I | .R => if 0 ≤ w then (1 : ℝ) else 0) * di x
  else
    Real.exp (-((w - (7 / 10 : ℝ)) ^ 2 / (5 / 1000 : ℝ))) * di x

/-- Defining formula for `auxSetting2a`. -/
@[simp]
theorem auxSetting2a_def (Kbar κz : ℝ) (di : I → ℝ) (J : Compartment) (z w : ℝ) (x : I) :
    auxSetting2a Kbar κz di J z w x =
      Kbar * if z < κz then
        (match J with
        | .S | .E => if w ≤ 0 then (1 : ℝ) else 0
        | .I | .R => if 0 ≤ w then (1 : ℝ) else 0) * di x
      else
        Real.exp (-((w - (7 / 10 : ℝ)) ^ 2 / (5 / 1000 : ℝ))) * di x := by
  rfl

/-- Nonnegativity of `auxSetting2a` when `0 ≤ Kbar` and `0 ≤ di x`. -/
theorem auxSetting2a_nonneg {Kbar : ℝ} (κz : ℝ) {di : I → ℝ} (J : Compartment)
    (z w : ℝ) {x : I} (hK : 0 ≤ Kbar) (hdi : 0 ≤ di x) :
    0 ≤ auxSetting2a Kbar κz di J z w x := by
  rw [auxSetting2a_def]
  exact auxPiecewise_nonneg (z < κz) (7 / 10 : ℝ) (di x) J w hK hdi

/-- Initial four-compartment SEIR kinetic density for the contact-threshold positive-leader
benchmark configuration. -/
noncomputable def initSetting2a (ρ0 : Compartment → ℝ) (zBar μ lam δ Kbar κz : ℝ)
    (B : GraphonI) (J : Compartment) (z : ℝ) (x : I) (w : ℝ) : ℝ :=
  ρ0 J * contactEquilibriumPDF zBar μ lam δ z *
    auxSetting2a Kbar κz (inDegree B) J z w x * normalizedInDegree B x

/-- Defining formula for `initSetting2a`. -/
@[simp]
theorem initSetting2a_def (ρ0 : Compartment → ℝ) (zBar μ lam δ Kbar κz : ℝ)
    (B : GraphonI) (J : Compartment) (z : ℝ) (x : I) (w : ℝ) :
    initSetting2a ρ0 zBar μ lam δ Kbar κz B J z x w =
      ρ0 J * contactEquilibriumPDF zBar μ lam δ z *
        auxSetting2a Kbar κz (inDegree B) J z w x * normalizedInDegree B x := by
  rfl

/-- Nonnegativity of `initSetting2a` when `0 ≤ ρ0 J` and `0 ≤ Kbar`. -/
theorem initSetting2a_nonneg {ρ0 : Compartment → ℝ} (zBar μ lam δ : ℝ) {Kbar : ℝ} (κz : ℝ)
    (B : GraphonI) (J : Compartment) (z : ℝ) (x : I) (w : ℝ)
    (hρ : 0 ≤ ρ0 J) (hK : 0 ≤ Kbar) :
    0 ≤ initSetting2a ρ0 zBar μ lam δ Kbar κz B J z x w := by
  rw [initSetting2a_def]
  have hpdf : 0 ≤ contactEquilibriumPDF zBar μ lam δ z :=
    contactEquilibriumPDF_nonneg zBar μ lam δ z
  have haux : 0 ≤ auxSetting2a Kbar κz (inDegree B) J z w x :=
    auxSetting2a_nonneg κz J z w hK (inDegree_nonneg B x)
  have hnorm : 0 ≤ normalizedInDegree B x := by
    rw [normalizedInDegree_def]
    exact div_nonneg (inDegree_nonneg B x) (integral_nonneg (inDegree_nonneg B))
  exact mul_nonneg (mul_nonneg (mul_nonneg hρ hpdf) haux) hnorm

/-- Auxiliary opinion-degree factor for the degree-threshold negative-leader benchmark
configuration, where highly connected influencers (`κx * sSup (range di) ≤ di x`) hold opinions
centered at `-7 / 10` and remaining agents (`di x < κx * sSup (range di)`) hold piecewise constant
opinions on `(-∞, 0]` for `S, E` and `[0, ∞)` for `I, R`. -/
noncomputable def auxSetting1b (Ktilde κx : ℝ) (di : I → ℝ) (J : Compartment)
    (w : ℝ) (x : I) : ℝ :=
  Ktilde * if di x < κx * sSup (Set.range di) then
    (match J with
    | .S | .E => if w ≤ 0 then (1 : ℝ) else 0
    | .I | .R => if 0 ≤ w then (1 : ℝ) else 0) * di x
  else
    Real.exp (-((w + (7 / 10 : ℝ)) ^ 2 / (5 / 1000 : ℝ))) * di x

/-- Defining formula for `auxSetting1b`. -/
@[simp]
theorem auxSetting1b_def (Ktilde κx : ℝ) (di : I → ℝ) (J : Compartment) (w : ℝ) (x : I) :
    auxSetting1b Ktilde κx di J w x =
      Ktilde * if di x < κx * sSup (Set.range di) then
        (match J with
        | .S | .E => if w ≤ 0 then (1 : ℝ) else 0
        | .I | .R => if 0 ≤ w then (1 : ℝ) else 0) * di x
      else
        Real.exp (-((w + (7 / 10 : ℝ)) ^ 2 / (5 / 1000 : ℝ))) * di x := by
  rfl

/-- Nonnegativity of `auxSetting1b` when `0 ≤ Ktilde` and `0 ≤ di x`. -/
theorem auxSetting1b_nonneg {Ktilde : ℝ} (κx : ℝ) {di : I → ℝ} (J : Compartment)
    (w : ℝ) {x : I} (hK : 0 ≤ Ktilde) (hdi : 0 ≤ di x) :
    0 ≤ auxSetting1b Ktilde κx di J w x := by
  rw [auxSetting1b_def]
  have hrew : w + (7 / 10 : ℝ) = w - (-(7 / 10 : ℝ)) := by ring
  rw [hrew]
  exact auxPiecewise_nonneg (di x < κx * sSup (Set.range di)) (-(7 / 10 : ℝ)) (di x) J w hK hdi

/-- Initial four-compartment SEIR kinetic density for the degree-threshold negative-leader
benchmark configuration. -/
noncomputable def initSetting1b (ρ0 : Compartment → ℝ) (zBar μ lam δ Ktilde κx : ℝ)
    (B : GraphonI) (J : Compartment) (z : ℝ) (x : I) (w : ℝ) : ℝ :=
  ρ0 J * contactEquilibriumPDF zBar μ lam δ z *
    auxSetting1b Ktilde κx (inDegree B) J w x * normalizedInDegree B x

/-- Defining formula for `initSetting1b`. -/
@[simp]
theorem initSetting1b_def (ρ0 : Compartment → ℝ) (zBar μ lam δ Ktilde κx : ℝ)
    (B : GraphonI) (J : Compartment) (z : ℝ) (x : I) (w : ℝ) :
    initSetting1b ρ0 zBar μ lam δ Ktilde κx B J z x w =
      ρ0 J * contactEquilibriumPDF zBar μ lam δ z *
        auxSetting1b Ktilde κx (inDegree B) J w x * normalizedInDegree B x := by
  rfl

/-- Nonnegativity of `initSetting1b` when `0 ≤ ρ0 J` and `0 ≤ Ktilde`. -/
theorem initSetting1b_nonneg {ρ0 : Compartment → ℝ} (zBar μ lam δ : ℝ) {Ktilde : ℝ} (κx : ℝ)
    (B : GraphonI) (J : Compartment) (z : ℝ) (x : I) (w : ℝ)
    (hρ : 0 ≤ ρ0 J) (hK : 0 ≤ Ktilde) :
    0 ≤ initSetting1b ρ0 zBar μ lam δ Ktilde κx B J z x w := by
  rw [initSetting1b_def]
  have hpdf : 0 ≤ contactEquilibriumPDF zBar μ lam δ z :=
    contactEquilibriumPDF_nonneg zBar μ lam δ z
  have haux : 0 ≤ auxSetting1b Ktilde κx (inDegree B) J w x :=
    auxSetting1b_nonneg κx J w hK (inDegree_nonneg B x)
  have hnorm : 0 ≤ normalizedInDegree B x := by
    rw [normalizedInDegree_def]
    exact div_nonneg (inDegree_nonneg B x) (integral_nonneg (inDegree_nonneg B))
  exact mul_nonneg (mul_nonneg (mul_nonneg hρ hpdf) haux) hnorm

/-- Auxiliary opinion-degree factor for the degree-threshold positive-leader benchmark
configuration, where highly connected influencers (`κx * sSup (range di) ≤ di x`) hold opinions
centered at `+7 / 10`. -/
noncomputable def auxSetting2b (Ktilde κx : ℝ) (di : I → ℝ) (J : Compartment)
    (w : ℝ) (x : I) : ℝ :=
  Ktilde * if di x < κx * sSup (Set.range di) then
    (match J with
    | .S | .E => if w ≤ 0 then (1 : ℝ) else 0
    | .I | .R => if 0 ≤ w then (1 : ℝ) else 0) * di x
  else
    Real.exp (-((w - (7 / 10 : ℝ)) ^ 2 / (5 / 1000 : ℝ))) * di x

/-- Defining formula for `auxSetting2b`. -/
@[simp]
theorem auxSetting2b_def (Ktilde κx : ℝ) (di : I → ℝ) (J : Compartment) (w : ℝ) (x : I) :
    auxSetting2b Ktilde κx di J w x =
      Ktilde * if di x < κx * sSup (Set.range di) then
        (match J with
        | .S | .E => if w ≤ 0 then (1 : ℝ) else 0
        | .I | .R => if 0 ≤ w then (1 : ℝ) else 0) * di x
      else
        Real.exp (-((w - (7 / 10 : ℝ)) ^ 2 / (5 / 1000 : ℝ))) * di x := by
  rfl

/-- Nonnegativity of `auxSetting2b` when `0 ≤ Ktilde` and `0 ≤ di x`. -/
theorem auxSetting2b_nonneg {Ktilde : ℝ} (κx : ℝ) {di : I → ℝ} (J : Compartment)
    (w : ℝ) {x : I} (hK : 0 ≤ Ktilde) (hdi : 0 ≤ di x) :
    0 ≤ auxSetting2b Ktilde κx di J w x := by
  rw [auxSetting2b_def]
  exact auxPiecewise_nonneg (di x < κx * sSup (Set.range di)) (7 / 10 : ℝ) (di x) J w hK hdi

/-- Initial four-compartment SEIR kinetic density for the degree-threshold positive-leader
benchmark configuration. -/
noncomputable def initSetting2b (ρ0 : Compartment → ℝ) (zBar μ lam δ Ktilde κx : ℝ)
    (B : GraphonI) (J : Compartment) (z : ℝ) (x : I) (w : ℝ) : ℝ :=
  ρ0 J * contactEquilibriumPDF zBar μ lam δ z *
    auxSetting2b Ktilde κx (inDegree B) J w x * normalizedInDegree B x

/-- Defining formula for `initSetting2b`. -/
@[simp]
theorem initSetting2b_def (ρ0 : Compartment → ℝ) (zBar μ lam δ Ktilde κx : ℝ)
    (B : GraphonI) (J : Compartment) (z : ℝ) (x : I) (w : ℝ) :
    initSetting2b ρ0 zBar μ lam δ Ktilde κx B J z x w =
      ρ0 J * contactEquilibriumPDF zBar μ lam δ z *
        auxSetting2b Ktilde κx (inDegree B) J w x * normalizedInDegree B x := by
  rfl

/-- Nonnegativity of `initSetting2b` when `0 ≤ ρ0 J` and `0 ≤ Ktilde`. -/
theorem initSetting2b_nonneg {ρ0 : Compartment → ℝ} (zBar μ lam δ : ℝ) {Ktilde : ℝ} (κx : ℝ)
    (B : GraphonI) (J : Compartment) (z : ℝ) (x : I) (w : ℝ)
    (hρ : 0 ≤ ρ0 J) (hK : 0 ≤ Ktilde) :
    0 ≤ initSetting2b ρ0 zBar μ lam δ Ktilde κx B J z x w := by
  rw [initSetting2b_def]
  have hpdf : 0 ≤ contactEquilibriumPDF zBar μ lam δ z :=
    contactEquilibriumPDF_nonneg zBar μ lam δ z
  have haux : 0 ≤ auxSetting2b Ktilde κx (inDegree B) J w x :=
    auxSetting2b_nonneg κx J w hK (inDegree_nonneg B x)
  have hnorm : 0 ≤ normalizedInDegree B x := by
    rw [normalizedInDegree_def]
    exact div_nonneg (inDegree_nonneg B x) (integral_nonneg (inDegree_nonneg B))
  exact mul_nonneg (mul_nonneg (mul_nonneg hρ hpdf) haux) hnorm

/-! ### 4. Interior positivity and benchmark non-vacuity witness -/

/-- Strict positivity of `initSetting1a` on `separableGraphon` at interior points (`0 < z`,
`0 < Kbar`, `0 < ρ0 J`) whenever `κz ≤ z` or `w` lies in the active compartment half-interval. -/
theorem initSetting1a_separableGraphon_pos {ρ0 : Compartment → ℝ}
    {zBar μ lam δ Kbar : ℝ} (κz : ℝ) (J : Compartment) {z : ℝ} (x : I) (w : ℝ)
    (hρ : 0 < ρ0 J) (hμ : 0 < μ) (hlam : 0 < lam) (hδ : 0 < δ) (hzBar : 0 < zBar)
    (hz : 0 < z) (hshape : 0 < contactShape (μ / lam) δ) (hK : 0 < Kbar)
    (hw : ¬ z < κz ∨ (((J = .S ∨ J = .E) ∧ w ≤ 0) ∨ ((J = .I ∨ J = .R) ∧ 0 ≤ w))) :
    0 < initSetting1a ρ0 zBar μ lam δ Kbar κz separableGraphon J z x w := by
  rw [initSetting1a_def]
  have hpdf := contactEquilibriumPDF_pos hμ hlam hδ hzBar hz hshape
  have haux : 0 < auxSetting1a Kbar κz (inDegree separableGraphon) J z w x := by
    rw [auxSetting1a_def]
    have hrew : w + (7 / 10 : ℝ) = w - (-(7 / 10 : ℝ)) := by ring
    rw [hrew]
    exact auxPiecewise_pos (z < κz) (-(7 / 10 : ℝ)) (inDegree separableGraphon x) J w
      hK (inDegree_separableGraphon_pos x) hw
  exact mul_pos (mul_pos (mul_pos hρ hpdf) haux) (normalizedInDegree_separableGraphon_pos x)

/-- Strict positivity of `initSetting2a` on `separableGraphon` at interior points (`0 < z`,
`0 < Kbar`, `0 < ρ0 J`) whenever `κz ≤ z` or `w` lies in the active compartment half-interval. -/
theorem initSetting2a_separableGraphon_pos {ρ0 : Compartment → ℝ}
    {zBar μ lam δ Kbar : ℝ} (κz : ℝ) (J : Compartment) {z : ℝ} (x : I) (w : ℝ)
    (hρ : 0 < ρ0 J) (hμ : 0 < μ) (hlam : 0 < lam) (hδ : 0 < δ) (hzBar : 0 < zBar)
    (hz : 0 < z) (hshape : 0 < contactShape (μ / lam) δ) (hK : 0 < Kbar)
    (hw : ¬ z < κz ∨ (((J = .S ∨ J = .E) ∧ w ≤ 0) ∨ ((J = .I ∨ J = .R) ∧ 0 ≤ w))) :
    0 < initSetting2a ρ0 zBar μ lam δ Kbar κz separableGraphon J z x w := by
  rw [initSetting2a_def]
  have hpdf := contactEquilibriumPDF_pos hμ hlam hδ hzBar hz hshape
  have haux : 0 < auxSetting2a Kbar κz (inDegree separableGraphon) J z w x := by
    rw [auxSetting2a_def]
    exact auxPiecewise_pos (z < κz) (7 / 10 : ℝ) (inDegree separableGraphon x) J w
      hK (inDegree_separableGraphon_pos x) hw
  exact mul_pos (mul_pos (mul_pos hρ hpdf) haux) (normalizedInDegree_separableGraphon_pos x)

/-- Strict positivity of `initSetting1b` on `separableGraphon` at interior points (`0 < z`,
`0 < Ktilde`, `0 < ρ0 J`) when `w` lies in the active compartment half-interval or `x` exceeds the
influencer threshold. -/
theorem initSetting1b_separableGraphon_pos {ρ0 : Compartment → ℝ}
    {zBar μ lam δ Ktilde : ℝ} (κx : ℝ) (J : Compartment) {z : ℝ} (x : I) (w : ℝ)
    (hρ : 0 < ρ0 J) (hμ : 0 < μ) (hlam : 0 < lam) (hδ : 0 < δ) (hzBar : 0 < zBar)
    (hz : 0 < z) (hshape : 0 < contactShape (μ / lam) δ) (hK : 0 < Ktilde)
    (hw : ¬ inDegree separableGraphon x < κx * sSup (Set.range (inDegree separableGraphon)) ∨
      (((J = .S ∨ J = .E) ∧ w ≤ 0) ∨ ((J = .I ∨ J = .R) ∧ 0 ≤ w))) :
    0 < initSetting1b ρ0 zBar μ lam δ Ktilde κx separableGraphon J z x w := by
  rw [initSetting1b_def]
  have hpdf := contactEquilibriumPDF_pos hμ hlam hδ hzBar hz hshape
  have haux : 0 < auxSetting1b Ktilde κx (inDegree separableGraphon) J w x := by
    rw [auxSetting1b_def]
    have hrew : w + (7 / 10 : ℝ) = w - (-(7 / 10 : ℝ)) := by ring
    rw [hrew]
    exact auxPiecewise_pos
      (inDegree separableGraphon x < κx * sSup (Set.range (inDegree separableGraphon)))
      (-(7 / 10 : ℝ)) (inDegree separableGraphon x) J w hK (inDegree_separableGraphon_pos x) hw
  exact mul_pos (mul_pos (mul_pos hρ hpdf) haux) (normalizedInDegree_separableGraphon_pos x)

/-- Strict positivity of `initSetting2b` on `separableGraphon` at interior points (`0 < z`,
`0 < Ktilde`, `0 < ρ0 J`) when `w` lies in the active compartment half-interval or `x` exceeds the
influencer threshold. -/
theorem initSetting2b_separableGraphon_pos {ρ0 : Compartment → ℝ}
    {zBar μ lam δ Ktilde : ℝ} (κx : ℝ) (J : Compartment) {z : ℝ} (x : I) (w : ℝ)
    (hρ : 0 < ρ0 J) (hμ : 0 < μ) (hlam : 0 < lam) (hδ : 0 < δ) (hzBar : 0 < zBar)
    (hz : 0 < z) (hshape : 0 < contactShape (μ / lam) δ) (hK : 0 < Ktilde)
    (hw : ¬ inDegree separableGraphon x < κx * sSup (Set.range (inDegree separableGraphon)) ∨
      (((J = .S ∨ J = .E) ∧ w ≤ 0) ∨ ((J = .I ∨ J = .R) ∧ 0 ≤ w))) :
    0 < initSetting2b ρ0 zBar μ lam δ Ktilde κx separableGraphon J z x w := by
  rw [initSetting2b_def]
  have hpdf := contactEquilibriumPDF_pos hμ hlam hδ hzBar hz hshape
  have haux : 0 < auxSetting2b Ktilde κx (inDegree separableGraphon) J w x := by
    rw [auxSetting2b_def]
    exact auxPiecewise_pos
      (inDegree separableGraphon x < κx * sSup (Set.range (inDegree separableGraphon)))
      (7 / 10 : ℝ) (inDegree separableGraphon x) J w hK (inDegree_separableGraphon_pos x) hw
  exact mul_pos (mul_pos (mul_pos hρ hpdf) haux) (normalizedInDegree_separableGraphon_pos x)

/-- Non-vacuity witness on `separableGraphon` verifying normalized in-degree integration to `1`,
unconditional `[0, 1]` range membership for `graphonKernelP1`, `graphonKernelP2`, and
`graphonKernelP3` at `α = 6`, diagonal influence ratio `1 / 2` at `(0, 0)`, and strict interior
positivity of `initOpinionSection4` and `initSetting1a`--`initSetting2b` whenever `0 < z`,
`0 < K`, and `0 < ρ0 J`. -/
theorem numericalBenchmarks_witness :
    (∫ x : I, normalizedInDegree separableGraphon x = 1) ∧
    (∀ w wStar : ℝ, ∀ x y : I,
      graphonKernelP1 6 separableGraphon w wStar x y ∈ Set.Icc (0 : ℝ) 1 ∧
      graphonKernelP2 6 separableGraphon w wStar x y ∈ Set.Icc (0 : ℝ) 1 ∧
      graphonKernelP3 6 separableGraphon w wStar x y ∈ Set.Icc (0 : ℝ) 1) ∧
    graphonInfluenceRatio 6 separableGraphon 0 0 = 1 / 2 ∧
    (∀ z K : ℝ, ∀ ρ0 : Compartment → ℝ, 0 < z → 0 < K → (∀ J : Compartment, 0 < ρ0 J) →
      ∀ x : I,
        0 < initOpinionSection4 K (7 / 10) (inDegree separableGraphon) x 0 ∧
        0 < initSetting1a ρ0 (1025 / 100) (165 / 100) 1 1 K 20 separableGraphon .S z x (-1 / 2) ∧
        0 < initSetting2a ρ0 (1025 / 100) (165 / 100) 1 1 K 15 separableGraphon .I z x (1 / 2) ∧
        0 < initSetting1b ρ0 (1025 / 100) (165 / 100) 1 1 K (8 / 10) separableGraphon .E
          z x (-1 / 2) ∧
        0 < initSetting2b ρ0 (1025 / 100) (165 / 100) 1 1 K (8 / 10) separableGraphon .R
          z x (1 / 2)) := by
  have hshape : 0 < contactShape ((165 / 100 : ℝ) / 1) 1 := by
    rw [contactShape_def]
    norm_num
  refine ⟨integral_normalizedInDegree_separableGraphon,
    fun w wStar x y ↦ ⟨graphonKernelP1_separableGraphon_mem_Icc w wStar x y,
      graphonKernelP2_separableGraphon_mem_Icc w wStar x y,
      graphonKernelP3_separableGraphon_mem_Icc w wStar x y⟩,
    graphonInfluenceRatio_diag_eq_half 6 separableGraphon 0 (inDegree_separableGraphon_pos 0),
    fun z K ρ0 hz hK hρ x ↦ ⟨
      initOpinionSection4_pos (7 / 10) 0 hK (inDegree_separableGraphon_pos x),
      initSetting1a_separableGraphon_pos 20 .S x (-1 / 2) (hρ .S) (by norm_num) one_pos one_pos
        (by norm_num) hz hshape hK (Or.inr (Or.inl ⟨Or.inl rfl, by norm_num⟩)),
      initSetting2a_separableGraphon_pos 15 .I x (1 / 2) (hρ .I) (by norm_num) one_pos one_pos
        (by norm_num) hz hshape hK (Or.inr (Or.inr ⟨Or.inl rfl, by norm_num⟩)),
      initSetting1b_separableGraphon_pos (8 / 10) .E x (-1 / 2) (hρ .E) (by norm_num) one_pos
        one_pos (by norm_num) hz hshape hK (Or.inr (Or.inl ⟨Or.inr rfl, by norm_num⟩)),
      initSetting2b_separableGraphon_pos (8 / 10) .R x (1 / 2) (hρ .R) (by norm_num) one_pos
        one_pos (by norm_num) hz hshape hK (Or.inr (Or.inr ⟨Or.inr rfl, by norm_num⟩))⟩⟩

end Papers.arxiv_2605_14139
