module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bowen Xie, Yijin Gao, "Joint Pricing and
   Innovation Control in Regulated Recycling-Rate Diffusion", arXiv:2604.01402,
   https://arxiv.org/abs/2604.01402. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.SkorokhodReflection
public import PaperLib.Probability.StochasticCalculus.StieltjesIntegral.ProcessIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pathwise Stieltjes Regulators, Smooth Extensions, and L² Limit Utilities

This module provides pathwise Lebesgue–Stieltjes regulator measures (`pathStieltjes`), the
smooth `C²([0, 1])` extension `exists_contDiff_two_extension_Icc`, dyadic grid approximations,
complementarity evaluation for Stieltjes process integrals, and `L²`-bounded convergence and
bounded-variation drift lemmas supporting `ReflectedIto.lean` for Bowen Xie and Yijin Gao,
*Joint Pricing and Innovation Control in Regulated Recycling-Rate Diffusion* (`arXiv:2604.01402v1`),
under standard Lean axioms.

## Main declarations

* `pathStieltjes`, `pathStieltjes_eq_stieltjesOfNonnegMono`, `pathStieltjes_apply`,
  `pathStieltjes_measure_Ioc_zero`.
* `dyadicGrid`, `dyadicGrid_mono`, `dyadicGrid_zero`, `dyadicGrid_last`, `dyadicGrid_le`,
  `dyadicGrid_mesh`, `dyadicGrid_tendsto`, `sum_intervalIntegral_dyadicGrid`.
* `exists_contDiff_two_extension_Icc`: smooth `C²(ℝ)` extension preserving values and first two
  derivatives on `[0, 1]`.
* `stieltjesProcessIntegral_eq_setIntegral_pathStieltjes`, `stieltjesProcessIntegral_exp_nonneg`,
  `stieltjesProcessIntegral_exp_mono`, `stieltjesProcessIntegral_eq_mul_of_compl`,
  `tendsto_stieltjes_boundary`.
* `ae_tendsto_L2_bdd_integral_eq`, `boundedVariationOn_sde_drift`.

## Source correspondence

* `main.tex` (`arXiv:2604.01402v1`), Section 3.2 (`rm: L and U`)
  and Section 4 (analytic helpers for Lemma 1 (`veriflemma`) and Theorem 3 (`An optimal control`)).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_01402

section StieltjesRegulator

/-- Canonical Stieltjes function associated to a monotone continuous path `f : ℝ≥0 → ℝ` with
`f 0 = 0`, extended by `0` on `(-∞, 0)`. Falls back to `0` if hypotheses fail. -/
def pathStieltjes (f : ℝ≥0 → ℝ) : StieltjesFunction ℝ := by
  classical
  exact if h : f 0 = 0 ∧ Monotone f ∧ Continuous f then
    stieltjesOfNonnegMono (fun s : ℝ ↦ f s.toNNReal) (by simp [h.1])
      (fun _ _ _ _ hab ↦ h.2.1 (Real.toNNReal_le_toNNReal hab))
      (fun _ _ ↦ (h.2.2.comp continuous_real_toNNReal).continuousWithinAt)
  else 0

/-- Equality between `pathStieltjes f` and `stieltjesOfNonnegMono` under regularity of `f`. -/
theorem pathStieltjes_eq_stieltjesOfNonnegMono {f : ℝ≥0 → ℝ} (h0 : f 0 = 0) (hm : Monotone f)
    (hc : Continuous f) (h0' : f (0 : ℝ).toNNReal = 0)
    (hm' : MonotoneOn (fun s : ℝ ↦ f s.toNNReal) (Ici 0))
    (hc' : ∀ s ≥ 0, ContinuousWithinAt (fun s : ℝ ↦ f s.toNNReal) (Ici s) s) :
    pathStieltjes f = stieltjesOfNonnegMono (fun s : ℝ ↦ f s.toNNReal) h0' hm' hc' := by
  classical
  rw [pathStieltjes, dite_eq_left ⟨h0, hm, hc⟩]

/-- Pointwise formula for `pathStieltjes f` when `f 0 = 0`, `Monotone f`, `Continuous f`. -/
theorem pathStieltjes_apply {f : ℝ≥0 → ℝ} (h0 : f 0 = 0) (hm : Monotone f) (hc : Continuous f)
    (t : ℝ) : pathStieltjes f t = if 0 ≤ t then f t.toNNReal else 0 := by
  rw [pathStieltjes_eq_stieltjesOfNonnegMono h0 hm hc (by simp [h0])
    (fun _ _ _ _ hab ↦ hm (Real.toNNReal_le_toNNReal hab))
    (fun _ _ ↦ (hc.comp continuous_real_toNNReal).continuousWithinAt)]
  exact stieltjesOfNonnegMono_apply _ _ _ _ t

/-- Measure of `Ioc 0 (T : ℝ)` under `(pathStieltjes f).measure`. -/
theorem pathStieltjes_measure_Ioc_zero {f : ℝ≥0 → ℝ} (h0 : f 0 = 0) (hm : Monotone f)
    (hc : Continuous f) (T : ℝ≥0) :
    (pathStieltjes f).measure (Ioc 0 (T : ℝ)) = ENNReal.ofReal (f T) := by
  rw [StieltjesFunction.measure_Ioc, pathStieltjes_apply h0 hm hc (T : ℝ),
    pathStieltjes_apply h0 hm hc 0, ite_eq_left T.coe_nonneg, ite_eq_left le_rfl,
    Real.toNNReal_coe, Real.toNNReal_zero, h0, sub_zero]

/-- Uniform dyadic time grid on `[0, T]` with `2^m` subintervals. -/
def dyadicGrid (T : ℝ≥0) (m : ℕ) (i : Fin (2 ^ m + 1)) : ℝ≥0 :=
  ⟨(min (i : ℕ) (2 ^ m) : ℕ) * (T : ℝ) / 2 ^ m, by positivity⟩

/-- Monotonicity of `dyadicGrid T m`. -/
theorem dyadicGrid_mono (T : ℝ≥0) (m : ℕ) : Monotone (dyadicGrid T m) := fun _ _ hij ↦
  NNReal.coe_le_coe.mp (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (min_le_min_right _ hij)) T.coe_nonneg) (by positivity))

/-- Left endpoint `dyadicGrid T m 0 = 0`. -/
theorem dyadicGrid_zero (T : ℝ≥0) (m : ℕ) : dyadicGrid T m 0 = 0 :=
  NNReal.eq (by change ((min (0 : ℕ) (2 ^ m) : ℕ) : ℝ) * (T : ℝ) / 2 ^ m = 0; simp)

/-- Right endpoint `dyadicGrid T m (Fin.last (2 ^ m)) = T`. -/
theorem dyadicGrid_last (T : ℝ≥0) (m : ℕ) : dyadicGrid T m (Fin.last (2 ^ m)) = T :=
  NNReal.eq (by
    change ((min (2 ^ m) (2 ^ m) : ℕ) : ℝ) * (T : ℝ) / 2 ^ m = (T : ℝ)
    rw [min_self, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)])

/-- Upper bound `dyadicGrid T m j ≤ T`. -/
theorem dyadicGrid_le (T : ℝ≥0) (m : ℕ) (j : Fin (2 ^ m + 1)) :
    (dyadicGrid T m j : ℝ) ≤ (T : ℝ) := by
  calc
    (dyadicGrid T m j : ℝ) ≤ (dyadicGrid T m (Fin.last (2 ^ m)) : ℝ) :=
      NNReal.coe_le_coe.mpr (dyadicGrid_mono T m (Fin.le_last j))
    _ = (T : ℝ) := by rw [dyadicGrid_last]

/-- Subinterval width bound for `dyadicGrid T m`. -/
theorem dyadicGrid_mesh (T : ℝ≥0) (m : ℕ) (i : Fin (2 ^ m)) :
    (dyadicGrid T m i.succ : ℝ) - dyadicGrid T m i.castSucc ≤ (T : ℝ) * (1 / 2 : ℝ) ^ m := by
  change ((min (i + 1) (2 ^ m) : ℕ) : ℝ) * (T : ℝ) / 2 ^ m -
      ((min (i : ℕ) (2 ^ m) : ℕ) : ℝ) * (T : ℝ) / 2 ^ m ≤ _
  rw [min_eq_left (Nat.succ_le_of_lt i.isLt), min_eq_left i.isLt.le]
  push_cast; rw [one_div_pow]; exact le_of_eq (by ring)

/-- Mesh convergence of `dyadicGrid T` to `0`. -/
theorem dyadicGrid_tendsto (T : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ (T : ℝ) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).const_mul (T : ℝ)

/-- Decomposition of an interval integral over `[0, T]` across `dyadicGrid T m`. -/
theorem sum_intervalIntegral_dyadicGrid {T : ℝ≥0} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 (T : ℝ)) (m : ℕ) :
    ∑ i : Fin (2 ^ m), ∫ s in (dyadicGrid T m i.castSucc : ℝ)..(dyadicGrid T m i.succ : ℝ),
      f s = ∫ s in (0 : ℝ)..(T : ℝ), f s := by
  let a' (j : ℕ) : ℝ := (min j (2 ^ m) : ℕ) * (T : ℝ) / 2 ^ m
  have ha0 : a' 0 = 0 := by simp [a']
  have hak : a' (2 ^ m) = (T : ℝ) := by
    simp [a', mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ m ≠ 0)]
  have hint (i : ℕ) (hi : i < 2 ^ m) : IntervalIntegrable f volume (a' i) (a' (i + 1)) := by
    refine hf.mono_set (uIcc_subset_Icc ?_ ?_ |>.trans (by rw [uIcc_of_le T.coe_nonneg]))
    · exact ⟨by dsimp [a']; positivity, dyadicGrid_le T m ⟨i, Nat.lt_succ_of_lt hi⟩⟩
    · exact ⟨by dsimp [a']; positivity, dyadicGrid_le T m ⟨i + 1, Nat.succ_lt_succ hi⟩⟩
  have h := intervalIntegral.sum_integral_adjacent_intervals (n := 2 ^ m) (a := a') hint
  rw [ha0, hak, ← Fin.sum_univ_eq_sum_range] at h
  exact h

private lemma hasDerivAt_piecewise_Icc {f f' g₀ g₀' g₁ g₁' : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Icc 0 1)) (hf' : ∀ x ∈ Icc 0 1, derivWithin f (Icc 0 1) x = f' x)
    (hg₀ : ∀ x, HasDerivAt g₀ (g₀' x) x) (hg₁ : ∀ x, HasDerivAt g₁ (g₁' x) x)
    (h0_val : g₀ 0 = f 0) (h0_der : g₀' 0 = f' 0)
    (h1_val : g₁ 1 = f 1) (h1_der : g₁' 1 = f' 1) :
    let F := fun x ↦ if x < 0 then g₀ x else if x ≤ 1 then f x else g₁ x
    let F' := fun x ↦ if x < 0 then g₀' x else if x ≤ 1 then f' x else g₁' x
    ∀ x : ℝ, HasDerivAt F (F' x) x := by
  intro F F' x
  have hIic0 : ∀ y ∈ Iic (0 : ℝ), F y = g₀ y := fun y hy ↦
    (eq_or_lt_of_le (hy : y ≤ 0)).elim (fun h ↦ by subst h; simp [F, h0_val])
      fun h ↦ by simp [F, h]
  have hIci1 : ∀ y ∈ Ici (1 : ℝ), F y = g₁ y := fun y hy ↦
    (eq_or_lt_of_le (hy : 1 ≤ y)).elim (fun h ↦ by subst h; simp [F, h1_val])
      fun h ↦ by simp [F, not_lt.mpr (zero_le_one.trans h.le), not_le.mpr h]
  have hIcc : ∀ y ∈ Icc (0 : ℝ) 1, F y = f y := fun y hy ↦ by simp [F, not_lt.mpr hy.1, hy.2]
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · rw [show F' x = g₀' x from by simp [F', hx0]]
    exact (hg₀ x).congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds hx0) fun y hy ↦ hIic0 y hy.le)
  · have hleft : HasDerivWithinAt F (g₀' 0) (Iic 0) 0 :=
      (hg₀ 0).hasDerivWithinAt.congr hIic0 (hIic0 0 le_rfl)
    have hright : HasDerivWithinAt F (f' 0) (Ici 0) 0 :=
      (((hf 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt.congr hIcc
        (hIcc 0 ⟨le_rfl, zero_le_one⟩)).congr_deriv
        (hf' 0 ⟨le_rfl, zero_le_one⟩)).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Ico_mem_nhdsGE zero_lt_one) Ico_subset_Icc_self)
    rw [← h0_der] at hright
    have hu := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ, ← show F' 0 = g₀' 0 from by simp [F', h0_der]] at hu
    exact hu
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · rw [show F' x = f' x from by simp [F', not_lt.mpr hx0.le, hx1.le]]
      exact ((((hf x ⟨hx0.le, hx1.le⟩).hasDerivWithinAt).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds hx0 hx1) Ioo_subset_Icc_self)).congr_deriv
        (hf' x ⟨hx0.le, hx1.le⟩)).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioo_mem_nhds hx0 hx1) fun y hy ↦ hIcc y ⟨hy.1.le, hy.2.le⟩)
    · have hleft : HasDerivWithinAt F (f' 1) (Iic 1) 1 :=
        (((hf 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt.congr hIcc
          (hIcc 1 ⟨zero_le_one, le_rfl⟩)).congr_deriv
          (hf' 1 ⟨zero_le_one, le_rfl⟩)).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Ioc_mem_nhdsLE zero_lt_one) Ioc_subset_Icc_self)
      have hright : HasDerivWithinAt F (g₁' 1) (Ici 1) 1 :=
        (hg₁ 1).hasDerivWithinAt.congr hIci1 (hIci1 1 le_rfl)
      rw [← h1_der] at hleft
      have hu := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ, h1_der,
        show f' 1 = F' 1 from by simp [F']] at hu
      exact hu
    · rw [show F' x = g₁' x from by
        simp [F', not_lt.mpr (zero_le_one.trans hx1.le), not_le.mpr hx1]]
      exact (hg₁ x).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioi_mem_nhds hx1) fun y hy ↦ hIci1 y hy.le)

/-- Any `C²` function `Q` on `Icc 0 1` extends to a globally `ContDiff ℝ 2` function `Qext : ℝ → ℝ`
preserving `Q`, `derivWithin Q (Icc 0 1)`, and `derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1)`
pointwise on `Icc 0 1`. -/
theorem exists_contDiff_two_extension_Icc {Q : ℝ → ℝ} (hQ : ContDiffOn ℝ 2 Q (Icc 0 1)) :
    ∃ Qext : ℝ → ℝ, ContDiff ℝ 2 Qext ∧ ∀ x ∈ Icc 0 1,
      Qext x = Q x ∧ deriv Qext x = derivWithin Q (Icc 0 1) x ∧
        deriv (deriv Qext) x = derivWithin (derivWithin Q (Icc 0 1)) (Icc 0 1) x := by
  have hchar := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv
    uniqueDiffOn_Icc_zero_one).mp hQ
  let Q' : ℝ → ℝ := derivWithin Q (Icc 0 1)
  let Q'' : ℝ → ℝ := derivWithin Q' (Icc 0 1)
  have hQ''_cont : ContinuousOn Q'' (Icc 0 1) :=
    (hchar.1 2 (by decide)).congr fun x _ ↦ by
      rw [iteratedDerivWithin_eq_iterate, Function.iterate_succ', Function.iterate_one,
        Function.comp_apply]
  have hQ_diff : DifferentiableOn ℝ Q (Icc 0 1) := by simpa using hchar.2 0 (by decide)
  have hQ'_diff : DifferentiableOn ℝ Q' (Icc 0 1) := by
    simpa [Q', iteratedDerivWithin_one] using hchar.2 1 (by decide)
  let q0 := Q 0; let q0' := Q' 0; let q0'' := Q'' 0
  let q1 := Q 1; let q1' := Q' 1; let q1'' := Q'' 1
  let g₀ (x : ℝ) := q0 + q0' * x + (1 / 2) * q0'' * x ^ 2
  let g₀' (x : ℝ) := q0' + q0'' * x
  let g₁ (x : ℝ) := q1 + q1' * (x - 1) + (1 / 2) * q1'' * (x - 1) ^ 2
  let g₁' (x : ℝ) := q1' + q1'' * (x - 1)
  have hg₀ : ∀ x, HasDerivAt g₀ (g₀' x) x := fun x ↦
    (((hasDerivAt_const x q0).add ((hasDerivAt_id x).const_mul q0')).add
      ((hasDerivAt_pow 2 x).const_mul ((1 / 2) * q0''))).congr_deriv (by dsimp [g₀']; ring)
  have hg₀' : ∀ x, HasDerivAt g₀' q0'' x := fun x ↦
    ((hasDerivAt_const x q0').add ((hasDerivAt_id x).const_mul q0'')).congr_deriv (by simp)
  have hg₁ : ∀ x, HasDerivAt g₁ (g₁' x) x := fun x ↦ by
    have hs : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := by simpa using (hasDerivAt_id x).sub_const 1
    exact (((hasDerivAt_const x q1).add (hs.const_mul q1')).add
      (((hasDerivAt_pow 2 (x - 1)).comp x hs).const_mul ((1 / 2) * q1''))).congr_deriv
      (by dsimp [g₁']; ring)
  have hg₁' : ∀ x, HasDerivAt g₁' q1'' x := fun x ↦ by
    have hs : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := by simpa using (hasDerivAt_id x).sub_const 1
    exact ((hasDerivAt_const x q1').add (hs.const_mul q1'')).congr_deriv (by simp)
  let Qfn (x : ℝ) := if x < 0 then g₀ x else if x ≤ 1 then Q x else g₁ x
  let Qfn' (x : ℝ) := if x < 0 then g₀' x else if x ≤ 1 then Q' x else g₁' x
  let Qfn'' (x : ℝ) := if x < 0 then q0'' else if x ≤ 1 then Q'' x else q1''
  have hd := hasDerivAt_piecewise_Icc hQ_diff (fun _ _ ↦ rfl) hg₀ hg₁
    (by dsimp [g₀, q0]; ring) (by dsimp [g₀', q0', Q']; ring)
    (by dsimp [g₁, q1]; ring) (by dsimp [g₁', q1', Q']; ring)
  have hd' := hasDerivAt_piecewise_Icc hQ'_diff (fun _ _ ↦ rfl) hg₀' hg₁'
    (by dsimp [g₀', q0']; ring) rfl (by dsimp [g₁', q1']; ring) rfl
  have hc_Qfn'' : Continuous Qfn'' := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ q0'') x).congr
        (Filter.mem_of_superset (Iio_mem_nhds hx0) fun y (hy : y < 0) ↦ by
          change q0'' = Qfn'' y; dsimp only [Qfn'']; rw [ite_eq_left hy])
    · have hl : ContinuousWithinAt Qfn'' (Iic 0) 0 :=
        (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ ↦ q0'') (Iic 0) 0).congr
          (fun y (hy : y ≤ 0) ↦ (eq_or_lt_of_le hy).elim
            (fun h ↦ by
              subst h; dsimp only [Qfn'']
              rw [ite_eq_right (lt_irrefl 0), ite_eq_left zero_le_one])
            fun h ↦ by dsimp only [Qfn'']; rw [ite_eq_left h])
          (by dsimp only [Qfn'']; rw [ite_eq_right (lt_irrefl 0), ite_eq_left zero_le_one])
      have hr : ContinuousWithinAt Qfn'' (Ici 0) 0 :=
        ((hQ''_cont 0 ⟨le_rfl, zero_le_one⟩).congr
          (fun y hy ↦ by
            dsimp only [Qfn'']; rw [ite_eq_right (not_lt.mpr hy.1), ite_eq_left hy.2])
          (by
            dsimp only [Qfn'']
            rw [ite_eq_right (lt_irrefl 0), ite_eq_left zero_le_one])).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Ico_mem_nhdsGE zero_lt_one) Ico_subset_Icc_self)
      have hu := hl.union hr; rwa [Iic_union_Ici, continuousWithinAt_univ] at hu
    · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
      · exact ((hQ''_cont x ⟨hx0.le, hx1.le⟩).continuousAt
          (Filter.mem_of_superset (Ioo_mem_nhds hx0 hx1) Ioo_subset_Icc_self)).congr
          (Filter.mem_of_superset (Ioo_mem_nhds hx0 hx1) fun y hy ↦ by
            change Q'' y = Qfn'' y
            dsimp only [Qfn'']; rw [ite_eq_right (not_lt.mpr hy.1.le), ite_eq_left hy.2.le])
      · have hl : ContinuousWithinAt Qfn'' (Iic 1) 1 :=
          ((hQ''_cont 1 ⟨zero_le_one, le_rfl⟩).congr
            (fun y hy ↦ by
              dsimp only [Qfn'']; rw [ite_eq_right (not_lt.mpr hy.1), ite_eq_left hy.2])
            (by
              dsimp only [Qfn'']
              rw [ite_eq_right (not_lt.mpr zero_le_one),
                ite_eq_left le_rfl])).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset (Ioc_mem_nhdsLE zero_lt_one) Ioc_subset_Icc_self)
        have hr : ContinuousWithinAt Qfn'' (Ici 1) 1 :=
          (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ ↦ q1'') (Ici 1) 1).congr
            (fun y (hy : 1 ≤ y) ↦ (eq_or_lt_of_le hy).elim
              (fun h ↦ by
                subst h; dsimp only [Qfn'']
                rw [ite_eq_right (not_lt.mpr zero_le_one), ite_eq_left le_rfl])
              fun h ↦ by
                dsimp only [Qfn'']
                rw [ite_eq_right (not_lt.mpr (zero_le_one.trans h.le)),
                  ite_eq_right (not_le.mpr h)])
            (by
              dsimp only [Qfn'']
              rw [ite_eq_right (not_lt.mpr zero_le_one), ite_eq_left le_rfl])
        have hu := hl.union hr; rwa [Iic_union_Ici, continuousWithinAt_univ] at hu
      · exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ q1'') x).congr
          (Filter.mem_of_superset (Ioi_mem_nhds hx1) fun y (hy : 1 < y) ↦ by
            change q1'' = Qfn'' y; dsimp only [Qfn'']
            rw [ite_eq_right (not_lt.mpr (zero_le_one.trans hy.le)),
              ite_eq_right (not_le.mpr hy)])
  have hc1 : ContDiff ℝ 1 Qfn' := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun x ↦ (hd' x).differentiableAt,
      by rwa [show deriv Qfn' = Qfn'' from funext fun x ↦ (hd' x).deriv]⟩
  have hc2 : ContDiff ℝ 2 Qfn := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨fun x ↦ (hd x).differentiableAt, by simp,
      by rwa [show deriv Qfn = Qfn' from funext fun x ↦ (hd x).deriv]⟩
  refine ⟨Qfn, hc2, fun x hx ↦ ⟨by simp [Qfn, not_lt.mpr hx.1, hx.2], ?_, ?_⟩⟩
  · rw [(hd x).deriv]; dsimp only
    rw [ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2]
  · rw [show deriv Qfn = Qfn' from funext fun y ↦ (hd y).deriv, (hd' x).deriv]; dsimp only
    rw [ite_eq_right (not_lt.mpr hx.1), ite_eq_left hx.2]

private def dyadicStep (T : ℝ≥0) (h : ℝ → ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  ∑ i : Fin (2 ^ m),
    (Ioc (dyadicGrid T m i.castSucc : ℝ) (dyadicGrid T m i.succ : ℝ)).indicator
      (fun _ ↦ h (dyadicGrid T m i.castSucc : ℝ)) s

private lemma measurable_dyadicStep (T : ℝ≥0) (h : ℝ → ℝ) (m : ℕ) :
    Measurable (dyadicStep T h m) :=
  Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc

private lemma dyadicStep_unique_interval (T : ℝ≥0) (m : ℕ) {s : ℝ}
    (hs : s ∈ Ioc 0 (T : ℝ)) :
    ∃! i₀ : Fin (2 ^ m),
      s ∈ Ioc (dyadicGrid T m i₀.castSucc : ℝ) (dyadicGrid T m i₀.succ : ℝ) := by
  have hs0 : (dyadicGrid T m 0 : ℝ) < s := by simpa [dyadicGrid_zero] using hs.1
  have hsT : s ≤ (dyadicGrid T m (Fin.last (2 ^ m)) : ℝ) := by
    simpa [dyadicGrid_last] using hs.2
  have hex : ∃ i : Fin (2 ^ m),
      s ∈ Ioc (dyadicGrid T m i.castSucc : ℝ) (dyadicGrid T m i.succ : ℝ) := by
    by_contra hnone; push Not at hnone
    have hlt_all : ∀ j : ℕ, (hj : j ≤ 2 ^ m) →
        (dyadicGrid T m ⟨j, Nat.lt_succ_of_le hj⟩ : ℝ) < s := fun j ↦ by
      induction j with
      | zero => intro _; exact hs0
      | succ j ih =>
        intro hj
        exact lt_of_not_ge fun hge ↦ hnone ⟨j, hj⟩ ⟨ih (Nat.le_of_succ_le hj), hge⟩
    exact not_lt_of_ge hsT (hlt_all (2 ^ m) le_rfl)
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := dyadicGrid_mono T m (show i.succ ≤ i₀.castSucc from hlt)
    linarith [NNReal.coe_le_coe.mpr h1, hi.2, hi₀.1]
  · have h1 := dyadicGrid_mono T m (show i₀.succ ≤ i.castSucc from hgt)
    linarith [NNReal.coe_le_coe.mpr h1, hi₀.2, hi.1]

private lemma dyadicStep_eq_of_mem {T : ℝ≥0} {h : ℝ → ℝ} {m : ℕ} {s : ℝ} {i₀ : Fin (2 ^ m)}
    (hi₀ : s ∈ Ioc (dyadicGrid T m i₀.castSucc : ℝ) (dyadicGrid T m i₀.succ : ℝ)) :
    dyadicStep T h m s = h (dyadicGrid T m i₀.castSucc : ℝ) := by
  have hs : s ∈ Ioc 0 (T : ℝ) :=
    ⟨(dyadicGrid T m i₀.castSucc).coe_nonneg.trans_lt hi₀.1,
      hi₀.2.trans (dyadicGrid_le T m i₀.succ)⟩
  have huniq : ∀ {i j : Fin (2 ^ m)},
      s ∈ Ioc (dyadicGrid T m i.castSucc : ℝ) (dyadicGrid T m i.succ : ℝ) →
      s ∈ Ioc (dyadicGrid T m j.castSucc : ℝ) (dyadicGrid T m j.succ : ℝ) → i = j :=
    fun hi hj ↦ (dyadicStep_unique_interval T m hs).unique hi hj
  dsimp only [dyadicStep]
  rw [Finset.sum_eq_single i₀
    (fun i _ hi_ne ↦ indicator_of_notMem (fun hi ↦ hi_ne (huniq hi hi₀)) _)
    (fun hc ↦ absurd (Finset.mem_univ i₀) hc), indicator_of_mem hi₀]

private lemma abs_dyadicStep_le {T : ℝ≥0} {h : ℝ → ℝ} {M : ℝ}
    (hM : ∀ t ∈ Icc 0 (T : ℝ), |h t| ≤ M) (m : ℕ) (s : ℝ) :
    |dyadicStep T h m s| ≤ max M 0 := by
  by_cases hs : s ∈ Ioc 0 (T : ℝ)
  · obtain ⟨i₀, hi₀, _⟩ := dyadicStep_unique_interval T m hs
    rw [dyadicStep_eq_of_mem hi₀]
    exact (hM _ ⟨(dyadicGrid T m i₀.castSucc).coe_nonneg, dyadicGrid_le T m i₀.castSucc⟩).trans
      (le_max_left _ _)
  · have hnot (i : Fin (2 ^ m)) :
        s ∉ Ioc (dyadicGrid T m i.castSucc : ℝ) (dyadicGrid T m i.succ : ℝ) := fun hi ↦
      hs ⟨(dyadicGrid T m i.castSucc).coe_nonneg.trans_lt hi.1,
        hi.2.trans (dyadicGrid_le T m i.succ)⟩
    have hzero : dyadicStep T h m s = 0 :=
      Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (hnot i) _
    rw [hzero, abs_zero]; exact le_max_right _ _

private lemma tendsto_dyadicStep {T : ℝ≥0} {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 (T : ℝ))) {s : ℝ} (hs : s ∈ Ioc 0 (T : ℝ)) :
    Tendsto (fun m ↦ dyadicStep T h m s) atTop (𝓝 (h s)) := by
  choose i₀ hi₀ using fun m ↦ (dyadicStep_unique_interval T m hs).exists
  have hpt : (fun m ↦ dyadicStep T h m s) = fun m ↦ h (dyadicGrid T m (i₀ m).castSucc : ℝ) :=
    funext fun m ↦ dyadicStep_eq_of_mem (hi₀ m)
  rw [hpt]
  have hdist : Tendsto (fun m ↦ (dyadicGrid T m (i₀ m).castSucc : ℝ)) atTop (𝓝 s) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) (dyadicGrid_tendsto T))
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hi₀ m).1.le)]
    exact (sub_le_sub_right (hi₀ m).2 _).trans (dyadicGrid_mesh T m (i₀ m))
  exact (hh s ⟨hs.1.le, hs.2⟩).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    _ hdist (.of_forall fun m ↦ ⟨(dyadicGrid T m (i₀ m).castSucc).coe_nonneg,
      dyadicGrid_le T m (i₀ m).castSucc⟩))

/-- Identification of `stieltjesProcessIntegral Y A T ω` with the Lebesgue–Stieltjes integral
`∫ s in Ioc 0 T, Y s.toNNReal ω ∂(pathStieltjes (A · ω)).measure` for continuous `Y` and
continuous monotone `A` with `A 0 ω = 0`. -/
theorem stieltjesProcessIntegral_eq_setIntegral_pathStieltjes {Ω : Type*}
    {Y A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ω : Ω}
    (hY : ContinuousOn (fun s ↦ Y s ω) (Icc 0 T))
    (hA0 : A 0 ω = 0) (hA_mono : Monotone (fun s ↦ A s ω))
    (hA_cont : Continuous (fun s ↦ A s ω)) :
    stieltjesProcessIntegral Y A T ω =
      ∫ s in Ioc 0 (T : ℝ), Y s.toNNReal ω ∂(pathStieltjes (fun s ↦ A s ω)).measure := by
  let FA := pathStieltjes (fun s ↦ A s ω)
  have hA_bv : BoundedVariationOn (fun s ↦ A s ω) (Icc 0 T) :=
    (hA_mono.monotoneOn _).boundedVariationOn (C := max |A 0 ω| |A T ω|) fun s hs ↦
      abs_le.mpr ⟨(neg_abs_le (A 0 ω)).trans (le_trans (by simp [hA0]) (hA_mono hs.1))
        |>.trans' (by linarith [le_max_left |A 0 ω| |A T ω|]),
        (hA_mono hs.2).trans ((le_abs_self (A T ω)).trans (le_max_right _ _))⟩
  have hYr_cont : ContinuousOn (fun s : ℝ ↦ Y s.toNNReal ω) (Icc 0 (T : ℝ)) :=
    hY.comp continuous_real_toNNReal.continuousOn fun _ hr ↦
      ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  have hlim_spi : Tendsto (fun m ↦ ∑ i : Fin (2 ^ m),
      Y (dyadicGrid T m i.castSucc) ω *
        (A (dyadicGrid T m i.succ) ω - A (dyadicGrid T m i.castSucc) ω)) atTop
      (𝓝 (stieltjesProcessIntegral Y A T ω)) :=
    (tendsto_leftItoSum_stieltjesProcessIntegral hY hA_cont.continuousOn hA_bv
      (dyadicGrid_mono T) (dyadicGrid_zero T) (dyadicGrid_last T) (dyadicGrid_mesh T)
      (dyadicGrid_tendsto T)).congr fun m ↦ by simp only [leftItoSum_def]
  let h : ℝ → ℝ := fun s ↦ Y s.toNNReal ω
  have hfin_T : FA.measure (Ioc 0 (T : ℝ)) ≠ ⊤ := by
    simp [FA, pathStieltjes_measure_Ioc_zero hA0 hA_mono hA_cont]
  have hfin : IsFiniteMeasure (FA.measure.restrict (Ioc 0 (T : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin_T.lt_top⟩
  have hφ_int (m : ℕ) : ∫ s in Ioc 0 (T : ℝ), dyadicStep T h m s ∂FA.measure =
      ∑ i : Fin (2 ^ m), Y (dyadicGrid T m i.castSucc) ω *
        (A (dyadicGrid T m i.succ) ω - A (dyadicGrid T m i.castSucc) ω) := by
    change ∫ s in Ioc 0 (T : ℝ), (∑ i : Fin (2 ^ m),
      (Ioc (dyadicGrid T m i.castSucc : ℝ) (dyadicGrid T m i.succ : ℝ)).indicator
        (fun _ ↦ h (dyadicGrid T m i.castSucc : ℝ)) s) ∂FA.measure = _
    rw [integral_finsetSum _ fun i _ ↦ ?_]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : Ioc (dyadicGrid T m i.castSucc : ℝ) (dyadicGrid T m i.succ : ℝ) ⊆
          Ioc 0 (T : ℝ) := fun s hs ↦
        ⟨(dyadicGrid T m i.castSucc).coe_nonneg.trans_lt hs.1,
          hs.2.trans (dyadicGrid_le T m i.succ)⟩
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_self_of_subset_left hsub, setIntegral_const, smul_eq_mul, mul_comm,
        Measure.real, StieltjesFunction.measure_Ioc,
        pathStieltjes_apply hA0 hA_mono hA_cont, pathStieltjes_apply hA0 hA_mono hA_cont,
        ite_eq_left (dyadicGrid T m i.succ).coe_nonneg,
        ite_eq_left (dyadicGrid T m i.castSucc).coe_nonneg,
        Real.toNNReal_coe, Real.toNNReal_coe,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (hA_mono (dyadicGrid_mono T m
          (Fin.castSucc_le_succ i))))]
      simp [h]
    · exact (integrableOn_const (C := h (dyadicGrid T m i.castSucc : ℝ))
        (μ := FA.measure) (s := Ioc 0 (T : ℝ)) hfin_T).integrable.indicator measurableSet_Ioc
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hYr_cont
  have hlim_meas : Tendsto (fun m ↦ ∫ s in Ioc 0 (T : ℝ), dyadicStep T h m s ∂FA.measure) atTop
      (𝓝 (∫ s in Ioc 0 (T : ℝ), h s ∂FA.measure)) :=
    tendsto_integral_of_dominated_convergence (μ := FA.measure.restrict (Ioc 0 (T : ℝ)))
      (fun _ ↦ max M 0) (fun m ↦ (measurable_dyadicStep T h m).aestronglyMeasurable)
      (integrable_const _)
      (fun m ↦ .of_forall fun s ↦ by
        rw [Real.norm_eq_abs]; exact abs_dyadicStep_le (fun t ht ↦ by
          simpa [Real.norm_eq_abs] using hM t ht) m s)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s hs ↦
        tendsto_dyadicStep hYr_cont hs))
  exact tendsto_nhds_unique hlim_spi (hlim_meas.congr fun m ↦ hφ_int m)

/-- Nonnegativity of `stieltjesProcessIntegral (fun s _ ↦ exp (-α * s)) A T ω` for monotone
continuous `A` with `A 0 ω = 0`. -/
theorem stieltjesProcessIntegral_exp_nonneg {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {α : ℝ} {T : ℝ≥0}
    {ω : Ω} (hA0 : A 0 ω = 0) (hA_mono : Monotone (fun s ↦ A s ω))
    (hA_cont : Continuous (fun s ↦ A s ω)) :
    0 ≤ stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) A T ω := by
  rw [stieltjesProcessIntegral_eq_setIntegral_pathStieltjes
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).continuousOn
    hA0 hA_mono hA_cont]
  exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ (Real.exp_pos _).le

/-- Monotonicity in horizon `T` of `stieltjesProcessIntegral (fun s _ ↦ exp (-α * s)) A T ω`. -/
theorem stieltjesProcessIntegral_exp_mono {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {α : ℝ} {T₁ T₂ : ℝ≥0}
    {ω : Ω} (hA0 : A 0 ω = 0) (hA_mono : Monotone (fun s ↦ A s ω))
    (hA_cont : Continuous (fun s ↦ A s ω)) (hT : T₁ ≤ T₂) :
    stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) A T₁ ω ≤
      stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) A T₂ ω := by
  have hY : ContinuousOn (fun s : ℝ≥0 ↦ Real.exp (-α * (s : ℝ))) (Icc 0 T₂) :=
    (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).continuousOn
  rw [stieltjesProcessIntegral_eq_setIntegral_pathStieltjes
      (hY.mono (Icc_subset_Icc_right hT)) hA0 hA_mono hA_cont,
    stieltjesProcessIntegral_eq_setIntegral_pathStieltjes hY hA0 hA_mono hA_cont]
  have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-α * (s.toNNReal : ℝ))) (Ioc 0 (T₂ : ℝ))
      (pathStieltjes (fun s ↦ A s ω)).measure := by
    have hfin : IsFiniteMeasure
        ((pathStieltjes (fun s ↦ A s ω)).measure.restrict (Ioc 0 (T₂ : ℝ))) :=
      ⟨by simp [pathStieltjes_measure_Ioc_zero hA0 hA_mono hA_cont]⟩
    exact ((Real.continuous_exp.comp (continuous_const.mul
      (NNReal.continuous_coe.comp continuous_real_toNNReal))).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)
  refine setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_
  exact (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hT) hx :
    ∀ᵐ t ∂(pathStieltjes (fun s ↦ A s ω)).measure,
      t ∈ Ioc 0 (T₁ : ℝ) → t ∈ Ioc 0 (T₂ : ℝ))

/-- Evaluation of `stieltjesProcessIntegral (s ↦ g s * f (r s ω)) L T ω` when
`(pathStieltjes L).measure` assigns zero measure to `{s ∈ Ioc 0 T | r s.toNNReal ω ≠ c}`. -/
theorem stieltjesProcessIntegral_eq_mul_of_compl {Ω : Type*}
    {g f : ℝ → ℝ} {r L : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ω : Ω} {c : ℝ}
    (hg : Continuous g) (hf : Continuous f) (hr : Continuous (fun s ↦ r s ω))
    (hL0 : L 0 ω = 0) (hL_mono : Monotone (fun s ↦ L s ω)) (hL_cont : Continuous (fun s ↦ L s ω))
    (hcompl :
      (pathStieltjes (fun s ↦ L s ω)).measure {s ∈ Ioc 0 (T : ℝ) | r s.toNNReal ω ≠ c} = 0) :
    stieltjesProcessIntegral (fun s ω' ↦ g (s : ℝ) * f (r s ω')) L T ω =
      f c * stieltjesProcessIntegral (fun s _ ↦ g (s : ℝ)) L T ω := by
  let FL := pathStieltjes (fun s ↦ L s ω)
  have hY1 : ContinuousOn (fun s : ℝ≥0 ↦ g (s : ℝ) * f (r s ω)) (Icc 0 T) :=
    ((hg.comp NNReal.continuous_coe).mul (hf.comp hr)).continuousOn
  have hY2 : ContinuousOn (fun s : ℝ≥0 ↦ g (s : ℝ)) (Icc 0 T) :=
    (hg.comp NNReal.continuous_coe).continuousOn
  rw [stieltjesProcessIntegral_eq_setIntegral_pathStieltjes hY1 hL0 hL_mono hL_cont,
    stieltjesProcessIntegral_eq_setIntegral_pathStieltjes hY2 hL0 hL_mono hL_cont]
  have hae : ∀ᵐ s ∂(FL.measure.restrict (Ioc 0 (T : ℝ))),
      g (s.toNNReal : ℝ) * f (r s.toNNReal ω) = f c * g (s.toNNReal : ℝ) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hzero : FL.measure {s | ¬(s ∈ Ioc 0 (T : ℝ) → r s.toNNReal ω = c)} = 0 := by
      simpa only [not_imp] using hcompl
    refine (ae_iff.mpr hzero).mono fun s hs hs_mem ↦ ?_
    rw [hs hs_mem, mul_comm]
  rw [setIntegral_congr_ae measurableSet_Ioc (by
    rw [ae_restrict_iff' measurableSet_Ioc] at hae; exact hae), integral_const_mul]

/-- If `P` is a finite measure, `S m` is uniformly bounded in `L²(P)`, `D` is
`AEStronglyMeasurable P`, and `S m → D` `P`-a.e., then `D ∈ L²(P)` (hence `Integrable D P`) and
`∫ S m dP → ∫ D dP`. -/
theorem ae_tendsto_L2_bdd_integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {S : ℕ → Ω → ℝ} {D : Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hS_lp : ∀ m, MemLp (S m) 2 P) (hS_l2 : ∀ m, ∫ ω, (S m ω) ^ 2 ∂P ≤ K)
    (hD_meas : AEStronglyMeasurable D P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun m ↦ S m ω) atTop (𝓝 (D ω))) :
    MemLp D 2 P ∧ Integrable D P ∧
      Tendsto (fun m ↦ ∫ ω, S m ω ∂P) atTop (𝓝 (∫ ω, D ω ∂P)) := by
  have hD_sq_lint : ∫⁻ ω, ENNReal.ofReal ((D ω) ^ 2) ∂P ≤ ENNReal.ofReal K := by
    have hlim_sq : ∀ᵐ ω ∂P,
        ENNReal.ofReal ((D ω) ^ 2) = liminf (fun m ↦ ENNReal.ofReal ((S m ω) ^ 2)) atTop := by
      filter_upwards [hlim] with ω hω
      exact (ENNReal.tendsto_ofReal (hω.pow 2)).liminf_eq.symm
    rw [lintegral_congr_ae hlim_sq]
    refine (lintegral_liminf_le' fun m ↦
      ((hS_lp m).aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun m ↦ ?_)
    have hint_m : ∫⁻ ω, ENNReal.ofReal (S m ω ^ 2) ∂P =
        ENNReal.ofReal (∫ ω, S m ω ^ 2 ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (hS_lp m).integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)).symm
    simpa [Pi.pow_apply, hint_m] using ENNReal.ofReal_le_ofReal (hS_l2 m)
  have hD_lp : MemLp D 2 P := by
    refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num)
      (by norm_num) hD_meas).mpr ?_
    have heq : ∫⁻ ω, ‖D ω‖ₑ ^ (ENNReal.toReal 2) ∂P =
        ∫⁻ ω, ENNReal.ofReal ((D ω) ^ 2) ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      rw [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [heq]; exact hD_sq_lint.trans_lt ENNReal.ofReal_lt_top
  have hD_int : Integrable D P := hD_lp.integrable one_le_two
  have hD_l2 : ∫ ω, (D ω) ^ 2 ∂P ≤ K := by
    rw [← ENNReal.ofReal_le_ofReal_iff hK,
      ofReal_integral_eq_lintegral_ofReal hD_lp.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    exact hD_sq_lint
  have hconv : Tendsto (fun m ↦ ∫ ω, S m ω ∂P) atTop (𝓝 (∫ ω, D ω ∂P)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let M : ℝ := 2 * K + 1; let t : ℝ := ε / (8 * M)
    let δ : ℝ := ε / (2 * (P.real univ + 1))
    have ht_pos : 0 < t := div_pos hε (by positivity)
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    have htm : TendstoInMeasure P S atTop D :=
      tendstoInMeasure_of_tendsto_ae (fun m ↦ (hS_lp m).aestronglyMeasurable) hlim
    have hbad := (tendstoInMeasure_iff_norm.mp htm δ hδ_pos).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr
        (mul_pos (div_pos hε (by norm_num : (0 : ℝ) < 4)) ht_pos)))
    filter_upwards [hbad] with m hm
    have hSm_int : Integrable (S m) P := (hS_lp m).integrable one_le_two
    have hdiff_int : Integrable (fun ω ↦ S m ω - D ω) P := hSm_int.sub hD_int
    have hdiff_sq : Integrable (fun ω ↦ (S m ω - D ω) ^ 2) P :=
      ((hS_lp m).sub hD_lp).integrable_sq
    let E : Set Ω := {ω | δ ≤ ‖S m ω - D ω‖}
    have hE_meas : NullMeasurableSet E P :=
      aestronglyMeasurable_const.nullMeasurableSet_le
        ((hS_lp m).aestronglyMeasurable.sub hD_meas).norm
    have hE_real : P.real E ≤ ε / 4 * t := by
      rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 4 * t)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hm.le
    have h_good : ∫ ω in Eᶜ, |S m ω - D ω| ∂P ≤ ε / 2 := by
      have hdiff_abs_int : IntegrableOn (fun ω ↦ |S m ω - D ω|) Eᶜ P := by
        simpa only [Real.norm_eq_abs] using hdiff_int.norm.integrableOn
      have hle : ∫ ω in Eᶜ, |S m ω - D ω| ∂P ≤ δ * P.real Eᶜ := by
        calc
          ∫ ω in Eᶜ, |S m ω - D ω| ∂P ≤ ∫ _ in Eᶜ, δ ∂P :=
            setIntegral_mono_on₀ hdiff_abs_int
              (integrableOn_const (measure_ne_top P Eᶜ)) hE_meas.compl fun ω hω ↦ by
                change ¬ δ ≤ ‖S m ω - D ω‖ at hω; rw [not_le, Real.norm_eq_abs] at hω
                exact hω.le
          _ = δ * P.real Eᶜ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      calc
        ∫ ω in Eᶜ, |S m ω - D ω| ∂P ≤ δ * P.real Eᶜ := hle
        _ ≤ δ * P.real univ :=
          mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hδ_pos.le
        _ ≤ ε / 2 := by
            dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [measureReal_nonneg (μ := P) (s := univ)]
    have h_bad : ∫ ω in E, |S m ω - D ω| ∂P ≤ ε / 4 := by
      have hpt : ∀ ω, |S m ω - D ω| ≤ (t / 2) * (S m ω - D ω) ^ 2 + 1 / (2 * t) := fun ω ↦ by
        have hsq : 0 ≤ (t * |S m ω - D ω| - 1) ^ 2 := sq_nonneg _
        have heq : (t * |S m ω - D ω| - 1) ^ 2 =
            2 * t * ((t / 2) * (S m ω - D ω) ^ 2 + 1 / (2 * t) - |S m ω - D ω|) := by
          rw [← sq_abs (S m ω - D ω)]; field_simp [ht_pos.ne']; ring
        nlinarith [heq]
      have hmono : ∫ ω in E, |S m ω - D ω| ∂P ≤
          ∫ ω in E, ((t / 2) * (S m ω - D ω) ^ 2 + 1 / (2 * t)) ∂P := by
        simpa only [Real.norm_eq_abs, Pi.add_apply] using setIntegral_mono
          hdiff_int.norm.integrableOn
          ((hdiff_sq.const_mul (t / 2)).add (integrable_const _)).integrableOn fun ω ↦ hpt ω
      have hsplit := integral_add ((hdiff_sq.const_mul (t / 2)).integrableOn (s := E))
        ((integrable_const (1 / (2 * t)) : Integrable _ P).integrableOn (s := E))
      have hsq_le : ∫ ω in E, (t / 2) * (S m ω - D ω) ^ 2 ∂P ≤
          ∫ ω, (t / 2) * (S m ω - D ω) ^ 2 ∂P :=
        setIntegral_le_integral (hdiff_sq.const_mul (t / 2)) (.of_forall fun _ ↦ by positivity)
      have hsq_bd : ∫ ω, (t / 2) * (S m ω - D ω) ^ 2 ∂P ≤ (t / 2) * (4 * K) := by
        rw [integral_const_mul]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hi := integral_mono hdiff_sq
          (((hS_lp m).integrable_sq.const_mul 2).add (hD_lp.integrable_sq.const_mul 2))
          fun ω ↦ by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (S m ω + D ω)]
        simp only [Pi.add_apply] at hi
        rw [integral_add ((hS_lp m).integrable_sq.const_mul 2) (hD_lp.integrable_sq.const_mul 2),
          integral_const_mul, integral_const_mul] at hi
        linarith [hS_l2 m]
      have hconst_le : ∫ ω in E, (1 / (2 * t) : ℝ) ∂P ≤ ε / 8 := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
        calc
          (1 / (2 * t)) * P.real E ≤ (1 / (2 * t)) * (ε / 4 * t) :=
            mul_le_mul_of_nonneg_left hE_real (by positivity)
          _ = ε / 8 := by field_simp [ht_pos.ne']; ring
      have htM : (t / 2) * (4 * K) ≤ ε / 8 := by
        dsimp only [t, M]
        rw [show ε / (8 * (2 * K + 1)) / 2 * (4 * K) = ε * (2 * K) / (8 * (2 * K + 1)) by ring,
          div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith [hmono, hsplit, hsq_le, hsq_bd, hconst_le, htM]
    have hadd := integral_add_compl₀ hE_meas hdiff_int.norm
    simp_rw [Real.norm_eq_abs] at hadd
    rw [Real.dist_eq, ← integral_sub hSm_int hD_int]
    have hnorm_bd : ∫ ω, ‖S m ω - D ω‖ ∂P ≤ 3 * ε / 4 := by
      simp_rw [Real.norm_eq_abs]; linarith
    exact ((norm_integral_le_integral_norm _).trans hnorm_bd).trans_lt (by linarith)
  exact ⟨hD_lp, hD_int, hconv⟩

/-- Finite variation on `[0, T]` of `c + ∫₀ᵗ b(s) ds + L(t) - U(t)` for integrable `b` and
nondecreasing nonnegative `L, U`. -/
theorem boundedVariationOn_sde_drift {b L U : ℝ → ℝ} {c T : ℝ} (hT : 0 ≤ T)
    (hb : IntervalIntegrable b volume 0 T)
    (hL : MonotoneOn L (Icc 0 T)) (hL0 : 0 ≤ L 0)
    (hU : MonotoneOn U (Icc 0 T)) (hU0 : 0 ≤ U 0) :
    BoundedVariationOn (fun t ↦ c + (∫ s in (0 : ℝ)..t, b s) + L t - U t) (Icc 0 T) := by
  let A (t : ℝ) := c + (∫ s in (0 : ℝ)..t, b s) + L t - U t
  change eVariationOn A (Icc 0 T) ≠ ⊤
  rw [eVariationOn]
  refine ne_of_lt (lt_of_le_of_lt
    (iSup_le (a := ENNReal.ofReal ((∫ s in (0 : ℝ)..T, |b s|) + L T + U T))
      fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_) ENNReal.ofReal_lt_top)
  have hb_i (i : ℕ) : IntervalIntegrable b volume (u i) (u (i + 1)) :=
    hb.mono_set (uIcc_subset_Icc (Set.mem_uIcc.mpr (Or.inl (hu_mem i)))
      (Set.mem_uIcc.mpr (Or.inl (hu_mem (i + 1)))))
  have hB_sub (i : ℕ) : (∫ s in (0 : ℝ)..(u (i + 1)), b s) - (∫ s in (0 : ℝ)..(u i), b s) =
      ∫ s in (u i)..(u (i + 1)), b s :=
    intervalIntegral.integral_interval_sub_left
      (hb.mono_set (uIcc_subset_Icc (Set.mem_uIcc.mpr (Or.inl ⟨le_rfl, hT⟩))
        (Set.mem_uIcc.mpr (Or.inl (hu_mem (i + 1))))))
      (hb.mono_set (uIcc_subset_Icc (Set.mem_uIcc.mpr (Or.inl ⟨le_rfl, hT⟩))
        (Set.mem_uIcc.mpr (Or.inl (hu_mem i)))))
  have hstep (i : ℕ) : edist (A (u (i + 1))) (A (u i)) ≤
      ENNReal.ofReal ((∫ s in (u i)..(u (i + 1)), |b s|) +
        (L (u (i + 1)) - L (u i)) + (U (u (i + 1)) - U (u i))) := by
    rw [edist_dist, Real.dist_eq]; refine ENNReal.ofReal_le_ofReal ?_
    have hL_nn : 0 ≤ L (u (i + 1)) - L (u i) :=
      sub_nonneg.mpr (hL (hu_mem i) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i)))
    have hU_nn : 0 ≤ U (u (i + 1)) - U (u i) :=
      sub_nonneg.mpr (hU (hu_mem i) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i)))
    have hB_abs : |(∫ s in (0 : ℝ)..(u (i + 1)), b s) - (∫ s in (0 : ℝ)..(u i), b s)| ≤
        ∫ s in (u i)..(u (i + 1)), |b s| := by
      rw [hB_sub]
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := b)
          (hu_mono (Nat.le_succ i))
    rw [show A (u (i + 1)) - A (u i) =
        ((∫ s in (0 : ℝ)..(u (i + 1)), b s) - (∫ s in (0 : ℝ)..(u i), b s)) +
          (L (u (i + 1)) - L (u i)) - (U (u (i + 1)) - U (u i)) by dsimp only [A]; ring]
    calc
      |((∫ s in (0 : ℝ)..(u (i + 1)), b s) - ∫ s in (0 : ℝ)..(u i), b s) +
            (L (u (i + 1)) - L (u i)) - (U (u (i + 1)) - U (u i))|
        ≤ |((∫ s in (0 : ℝ)..(u (i + 1)), b s) - ∫ s in (0 : ℝ)..(u i), b s) +
            (L (u (i + 1)) - L (u i))| + |U (u (i + 1)) - U (u i)| := abs_sub _ _
      _ ≤ |(∫ s in (0 : ℝ)..(u (i + 1)), b s) - ∫ s in (0 : ℝ)..(u i), b s| +
            |L (u (i + 1)) - L (u i)| + |U (u (i + 1)) - U (u i)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := by rw [abs_of_nonneg hL_nn, abs_of_nonneg hU_nn]; linarith
  calc
    ∑ i ∈ Finset.range n, edist (A (u (i + 1))) (A (u i))
        ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal ((∫ s in (u i)..(u (i + 1)), |b s|) +
            (L (u (i + 1)) - L (u i)) + (U (u (i + 1)) - U (u i))) :=
          Finset.sum_le_sum fun i _ ↦ hstep i
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, ((∫ s in (u i)..(u (i + 1)), |b s|) +
            (L (u (i + 1)) - L (u i)) + (U (u (i + 1)) - U (u i)))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]; intro i _
          have h1 : 0 ≤ ∫ s in (u i)..(u (i + 1)), |b s| :=
            intervalIntegral.integral_nonneg (hu_mono (Nat.le_succ i)) fun s _ ↦ abs_nonneg (b s)
          have h2 := sub_nonneg.mpr (hL (hu_mem i) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i)))
          have h3 := sub_nonneg.mpr (hU (hu_mem i) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i)))
          exact add_nonneg (add_nonneg h1 h2) h3
    _ ≤ ENNReal.ofReal ((∫ s in (0 : ℝ)..T, |b s|) + L T + U T) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hb_abs : IntervalIntegrable (fun s ↦ |b s|) volume 0 T := hb.abs
          have hb_i_abs (i : ℕ) : IntervalIntegrable (fun s ↦ |b s|) volume (u i) (u (i + 1)) :=
            (hb_i i).abs
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_range_sub (fun j ↦ L (u j)) n,
            Finset.sum_range_sub (fun j ↦ U (u j)) n,
            intervalIntegral.sum_integral_adjacent_intervals fun i _ ↦ hb_i_abs i]
          have h0u : 0 ≤ ∫ s in (0 : ℝ)..(u 0), |b s| :=
            intervalIntegral.integral_nonneg (hu_mem 0).1 fun s _ ↦ abs_nonneg (b s)
          have huT : 0 ≤ ∫ s in (u n)..T, |b s| :=
            intervalIntegral.integral_nonneg (hu_mem n).2 fun s _ ↦ abs_nonneg (b s)
          have hsplit := intervalIntegral.integral_add_adjacent_intervals
            (hb_abs.mono_set (uIcc_subset_Icc (Set.mem_uIcc.mpr (Or.inl ⟨le_rfl, hT⟩))
              (Set.mem_uIcc.mpr (Or.inl (hu_mem 0)))))
            (hb_abs.mono_set (uIcc_subset_Icc (Set.mem_uIcc.mpr (Or.inl (hu_mem 0)))
              (Set.mem_uIcc.mpr (Or.inl (hu_mem n)))))
          have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
            (hb_abs.mono_set (uIcc_subset_Icc (Set.mem_uIcc.mpr (Or.inl ⟨le_rfl, hT⟩))
              (Set.mem_uIcc.mpr (Or.inl (hu_mem n)))))
            (hb_abs.mono_set (uIcc_subset_Icc (Set.mem_uIcc.mpr (Or.inl (hu_mem n)))
              (Set.mem_uIcc.mpr (Or.inl ⟨hT, le_rfl⟩))))
          have hL_le := hL (hu_mem n) ⟨hT, le_rfl⟩ (hu_mem n).2
          have hL0_le := hL0.trans (hL ⟨le_rfl, hT⟩ (hu_mem 0) (hu_mem 0).1)
          have hU_le := hU (hu_mem n) ⟨hT, le_rfl⟩ (hu_mem n).2
          have hU0_le := hU0.trans (hU ⟨le_rfl, hT⟩ (hu_mem 0) (hu_mem 0).1)
          linarith [h0u, huT, hsplit, hsplit2, hL_le, hL0_le, hU_le, hU0_le]

/-- Boundary Riemann–Stieltjes sum limit along `dyadicGrid` when complementarity concentrates
`(pathStieltjes A).measure` at `c`. -/
theorem tendsto_stieltjes_boundary {Ω : Type*} {r A : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ}
    {α c : ℝ} {T : ℝ≥0} {ω : Ω} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hf' : Continuous (deriv f)) (hr_cont : Continuous (fun t ↦ r t ω))
    (hA_mono : Monotone (fun t ↦ A t ω)) (hA_cont : Continuous (fun t ↦ A t ω))
    (hA0 : A 0 ω = 0)
    (hcompl :
      (pathStieltjes (fun t ↦ A t ω)).measure {s ∈ Ioc 0 (T : ℝ) | r s.toNNReal ω ≠ c} = 0) :
    Tendsto (fun m ↦ ∑ i : Fin (2 ^ (φ m)),
      (Real.exp (-α * (dyadicGrid T (φ m) i.castSucc : ℝ)) *
        deriv f (r (dyadicGrid T (φ m) i.castSucc) ω)) *
        (A (dyadicGrid T (φ m) i.succ) ω - A (dyadicGrid T (φ m) i.castSucc) ω)) atTop
      (𝓝 (deriv f c * stieltjesProcessIntegral (fun s _ ↦ Real.exp (-α * (s : ℝ))) A T ω)) := by
  have hA_bv : BoundedVariationOn (fun t ↦ A t ω) (Icc 0 T) :=
    (hA_mono.monotoneOn _).boundedVariationOn (C := max |A 0 ω| |A T ω|) fun s hs ↦
      abs_le.mpr ⟨(neg_abs_le (A 0 ω)).trans (le_trans (by simp [hA0]) (hA_mono hs.1))
        |>.trans' (by linarith [le_max_left |A 0 ω| |A T ω|]),
        (hA_mono hs.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  let Y : ℝ≥0 → Ω → ℝ := fun s ω' ↦ Real.exp (-α * (s : ℝ)) * deriv f (r s ω')
  have hY_cont : ContinuousOn (fun s ↦ Y s ω) (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
      (hf'.comp hr_cont)).continuousOn
  have hlt := tendsto_leftItoSum_stieltjesProcessIntegral (Y := Y) hY_cont hA_cont.continuousOn
    hA_bv (fun m ↦ dyadicGrid_mono T (φ m)) (fun m ↦ dyadicGrid_zero T (φ m))
    (fun m ↦ dyadicGrid_last T (φ m)) (fun m i ↦ dyadicGrid_mesh T (φ m) i)
    ((dyadicGrid_tendsto T).comp hφ.tendsto_atTop)
  have heq := stieltjesProcessIntegral_eq_mul_of_compl (r := r) (L := A) (T := T) (ω := ω) (c := c)
    (g := fun s : ℝ ↦ Real.exp (-α * s)) (f := deriv f)
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)) hf' hr_cont
    hA0 hA_mono hA_cont hcompl
  dsimp only [Y] at hlt; rw [heq] at hlt
  exact hlt.congr fun m ↦ by simp only [leftItoSum_def]

end StieltjesRegulator

end Papers.arxiv_2604_01402
