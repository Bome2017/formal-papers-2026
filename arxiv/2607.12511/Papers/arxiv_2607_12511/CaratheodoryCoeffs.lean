module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabadwip Sarkar, Pradip Das, "Hankel,
   Toeplitz, Hermitian--Toeplitz Determinants and the Zalcman Functional for a Class of
   Biholomorphic Mappings on Complex Banach Spaces", arXiv:2607.12511,
   https://arxiv.org/abs/2607.12511. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.HasPrimitives
public import Papers.arxiv_2607_12511.Defs

import PaperLib.Analysis.UnivalentFunctions.CloseToConvex
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Carathéodory Coefficient Reductions, Parameterization, and Extremal Families

This module formalizes Lemma 2.1, the three-coefficient Carathéodory
parameterization, and the one-dimensional extremal families used to establish sharp Hankel,
Toeplitz, Hermitian--Toeplitz, and Zalcman bounds in Sarkar and Das (`arXiv:2607.12511`) under
standard Lean axioms.

## Main declarations

* `ozaki_coeff_two_three_four`: Lemma 2.1 expressing `taylorCoeff f 2`, `taylorCoeff f 3`, and
  `taylorCoeff f 4` for `f ∈ IsOzakiCloseToConvex lam` in terms of a normalized Carathéodory
  function `p`.
* `hankelDet_two_two_of_ozakiCoeffs`, `toeplitzDet_three_one_of_ozakiCoeffs`,
  `toeplitzDet_three_two_of_ozakiCoeffs`, `hermitianToeplitzDet_three_one_of_ozakiCoeffs`,
  `zalcmanFunctional_two_three_of_ozakiCoeffs` (and function-level `exists_caratheodory_func*`
  corollaries): exact algebraic reductions of `H_2(2)`, `T_3(1)`, `T_3(2)`, `T_{3,1}`, and
  `J_{2,3}`.
* `isNormalizedCaratheodory_rotate`, `exists_caratheodory_coeff_param`: rotational invariance and
  the Grenander--Szegő parameterization of `(p₁, p₂, p₃)` for `Complex.IsNormalizedCaratheodory`.
* `ozakiLinearExtremal`, `ozakiQuadExtremal`: one-dimensional extremal families in
  `IsOzakiCloseToConvex lam` and `Complex.IsSchlicht` with explicit Taylor coefficients at
  `n = 2, 3, 4`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2607_12511

/-! ### Private Taylor-coefficient differential helpers -/

section Helpers

private lemma taylorCoeff_one_eq_deriv (f : ℂ → ℂ) :
    taylorCoeff f 1 = deriv f 0 := by
  simp [taylorCoeff_def, iteratedDeriv_one]

private lemma taylorCoeff_two_eq (f : ℂ → ℂ) :
    taylorCoeff f 2 = iteratedDeriv 2 f 0 / 2 := by
  simp [taylorCoeff_def]

private lemma taylorCoeff_three_eq (f : ℂ → ℂ) :
    taylorCoeff f 3 = iteratedDeriv 3 f 0 / 6 := by
  simp [taylorCoeff_def]
  norm_num

private lemma taylorCoeff_four_eq (f : ℂ → ℂ) :
    taylorCoeff f 4 = iteratedDeriv 4 f 0 / 24 := by
  simp [taylorCoeff_def]
  norm_num

private lemma analyticAt_of_differentiableOn_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    AnalyticAt ℂ f z :=
  (hf.analyticOnNhd isOpen_ball) z hz

private lemma analyticAt_iteratedDeriv {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n generalizing f with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedDeriv_succ']
    exact ih (AnalyticAt.deriv hf)

private lemma deriv_add_fun {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    deriv (fun w ↦ f w + g w) z = deriv f z + deriv g z :=
  ((AnalyticAt.differentiableAt hf).hasDerivAt.add
    (AnalyticAt.differentiableAt hg).hasDerivAt).deriv

private lemma deriv_const_mul_fun (c : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    deriv (fun w ↦ c * f w) z = c * deriv f z :=
  (((AnalyticAt.differentiableAt hf).hasDerivAt).const_mul c).deriv

private lemma deriv_mul_fun {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    deriv (fun w ↦ f w * g w) z = deriv f z * g z + f z * deriv g z :=
  ((AnalyticAt.differentiableAt hf).hasDerivAt.mul
    (AnalyticAt.differentiableAt hg).hasDerivAt).deriv

private lemma deriv_id_mul_fun {h : ℂ → ℂ} {z : ℂ} (hh : AnalyticAt ℂ h z) :
    deriv (fun w ↦ w * h w) z = h z + z * deriv h z := by
  simpa using deriv_mul_fun (f := id) analyticAt_id hh

private lemma iteratedDeriv_add_fun {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hg : AnalyticAt ℂ g z) (n : ℕ) :
    iteratedDeriv n (fun w ↦ f w + g w) z = iteratedDeriv n f z + iteratedDeriv n g z :=
  iteratedDeriv_add (AnalyticAt.contDiffAt hf) (AnalyticAt.contDiffAt hg)

private lemma iteratedDeriv_const_mul_fun (c : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (n : ℕ) :
    iteratedDeriv n (fun w ↦ c * f w) z = c * iteratedDeriv n f z := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hev : deriv (fun w ↦ c * f w) =ᶠ[𝓝 z] fun w ↦ c * deriv f w := by
      filter_upwards [AnalyticAt.eventually_analyticAt hf] with w hfw
      exact deriv_const_mul_fun c hfw
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, ih (AnalyticAt.deriv hf),
      ← iteratedDeriv_succ']

private lemma hasDerivAt_iteratedDeriv_of_analyticAt {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f 0) 0 := by
  rw [iteratedDeriv_succ]
  exact (AnalyticAt.differentiableAt (analyticAt_iteratedDeriv hf n)).hasDerivAt

private lemma hasDerivAt_mul_iteratedDeriv_zero {g h : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hh : AnalyticAt ℂ h 0) (n : ℕ) :
    HasDerivAt (fun z ↦ iteratedDeriv n g z * h z)
      (iteratedDeriv (n + 1) g 0 * h 0 + iteratedDeriv n g 0 * iteratedDeriv 1 h 0) 0 := by
  have hd1 := hasDerivAt_iteratedDeriv_of_analyticAt hg n
  have hd2 : HasDerivAt h (iteratedDeriv 1 h 0) 0 := by
    rw [iteratedDeriv_one]; exact (AnalyticAt.differentiableAt hh).hasDerivAt
  exact (hd1.mul hd2).congr_deriv (by ring)

private lemma deriv_mul_three_at_zero {g h : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hh : AnalyticAt ℂ h 0) :
    iteratedDeriv 1 (fun z ↦ g z * h z) 0 =
      iteratedDeriv 1 g 0 * h 0 + g 0 * iteratedDeriv 1 h 0 ∧
    iteratedDeriv 2 (fun z ↦ g z * h z) 0 =
      iteratedDeriv 2 g 0 * h 0 + 2 * iteratedDeriv 1 g 0 * iteratedDeriv 1 h 0 +
        g 0 * iteratedDeriv 2 h 0 ∧
    iteratedDeriv 3 (fun z ↦ g z * h z) 0 =
      iteratedDeriv 3 g 0 * h 0 + 3 * iteratedDeriv 2 g 0 * iteratedDeriv 1 h 0 +
        3 * iteratedDeriv 1 g 0 * iteratedDeriv 2 h 0 + g 0 * iteratedDeriv 3 h 0 := by
  have h1_ev : deriv (fun z ↦ g z * h z) =ᶠ[𝓝 0]
      fun z ↦ iteratedDeriv 1 g z * h z + g z * iteratedDeriv 1 h z := by
    filter_upwards [AnalyticAt.eventually_analyticAt hg, AnalyticAt.eventually_analyticAt hh]
      with z hgz hhz
    rw [deriv_mul_fun hgz hhz, iteratedDeriv_one, iteratedDeriv_one]
  have hd1 : HasDerivAt (fun z ↦ iteratedDeriv 1 g z * h z + g z * iteratedDeriv 1 h z)
      (iteratedDeriv 2 g 0 * h 0 + 2 * iteratedDeriv 1 g 0 * iteratedDeriv 1 h 0 +
        g 0 * iteratedDeriv 2 h 0) 0 := by
    have ha := hasDerivAt_mul_iteratedDeriv_zero hg hh 1
    have hb := hasDerivAt_mul_iteratedDeriv_zero hh hg 1
    refine (ha.add
      (hb.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ mul_comm _ _))).congr_deriv ?_
    ring
  have h2_ev : iteratedDeriv 2 (fun z ↦ g z * h z) =ᶠ[𝓝 0]
      fun z ↦ iteratedDeriv 2 g z * h z + 2 * iteratedDeriv 1 g z * iteratedDeriv 1 h z +
        g z * iteratedDeriv 2 h z := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    filter_upwards [h1_ev.deriv, AnalyticAt.eventually_analyticAt hg,
      AnalyticAt.eventually_analyticAt hh] with z hz hgz hhz
    have hd_z := (((AnalyticAt.differentiableAt (analyticAt_iteratedDeriv hgz 1)).hasDerivAt.mul
        (AnalyticAt.differentiableAt hhz).hasDerivAt).add
      ((AnalyticAt.differentiableAt hgz).hasDerivAt.mul
        (AnalyticAt.differentiableAt (analyticAt_iteratedDeriv hhz 1)).hasDerivAt)).deriv
    rw [hz]
    refine hd_z.trans ?_
    rw [← iteratedDeriv_succ, ← iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_one]
    ring
  have hd2 : HasDerivAt
      (fun z ↦ iteratedDeriv 2 g z * h z + 2 * iteratedDeriv 1 g z * iteratedDeriv 1 h z +
        g z * iteratedDeriv 2 h z)
      (iteratedDeriv 3 g 0 * h 0 + 3 * iteratedDeriv 2 g 0 * iteratedDeriv 1 h 0 +
        3 * iteratedDeriv 1 g 0 * iteratedDeriv 2 h 0 + g 0 * iteratedDeriv 3 h 0) 0 := by
    have ha := hasDerivAt_mul_iteratedDeriv_zero hg hh 2
    have hb := (hasDerivAt_mul_iteratedDeriv_zero
      (analyticAt_iteratedDeriv hg 1) (analyticAt_iteratedDeriv hh 1) 0).const_mul 2
    have hc := hasDerivAt_mul_iteratedDeriv_zero hh hg 2
    have hb' : HasDerivAt (fun z ↦ 2 * iteratedDeriv 1 g z * iteratedDeriv 1 h z)
        (2 * (iteratedDeriv 2 g 0 * iteratedDeriv 1 h 0 +
          iteratedDeriv 1 g 0 * iteratedDeriv 2 h 0)) 0 := by
      refine (hb.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_deriv ?_
      · simp [iteratedDeriv_zero]; ring
      · simp [← iteratedDeriv_succ']
    refine ((ha.add hb').add
      (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ mul_comm _ _))).congr_deriv ?_
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [iteratedDeriv_one]; exact h1_ev.self_of_nhds
  · exact h2_ev.self_of_nhds
  · rw [iteratedDeriv_succ, h2_ev.deriv_eq, hd2.deriv]

private lemma iteratedDeriv_id_mul_zero {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (n : ℕ) :
    iteratedDeriv (n + 1) (fun z ↦ z * h z) 0 = (n + 1 : ℂ) * iteratedDeriv n h 0 := by
  induction n generalizing h with
  | zero =>
    rw [iteratedDeriv_one, iteratedDeriv_zero, deriv_id_mul_fun hh]
    simp
  | succ n ih =>
    have hev : deriv (fun z ↦ z * h z) =ᶠ[𝓝 0] fun z ↦ h z + z * deriv h z := by
      filter_upwards [AnalyticAt.eventually_analyticAt hh] with z hhz
      exact deriv_id_mul_fun hhz
    have hdh : AnalyticAt ℂ (deriv h) 0 := AnalyticAt.deriv hh
    have hid : AnalyticAt ℂ (fun z ↦ z * deriv h z) 0 := analyticAt_id.mul hdh
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, iteratedDeriv_add_fun hh hid (n + 1),
      ih hdh, ← iteratedDeriv_succ']
    push_cast; ring

private lemma iteratedDeriv_comp_const_mul_zero {p : ℂ → ℂ} (hp : AnalyticAt ℂ p 0) (u : ℂ)
    (k : ℕ) :
    iteratedDeriv k (fun z ↦ p (u * z)) 0 = u ^ k * iteratedDeriv k p 0 := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    have hev : deriv (fun z ↦ p (u * z)) =ᶠ[𝓝 0] fun z ↦ u * deriv p (u * z) := by
      have hcont : ContinuousAt (fun z : ℂ ↦ u * z) 0 :=
        (continuous_const.mul continuous_id).continuousAt
      have hp0 : AnalyticAt ℂ p (u * 0) := by simpa using hp
      have hev0 : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ p (u * z) :=
        hcont.eventually (AnalyticAt.eventually_analyticAt hp0)
      filter_upwards [hev0] with z hpz
      have hd := ((AnalyticAt.differentiableAt hpz).hasDerivAt).comp z
        ((hasDerivAt_id z).const_mul u)
      change deriv (p ∘ fun w ↦ u * w) z = _
      rw [hd.deriv]; simp [mul_comm]
    have hdp : AnalyticAt ℂ (deriv p) 0 := AnalyticAt.deriv hp
    have hcomp_an : AnalyticAt ℂ (fun z ↦ deriv p (u * z)) 0 := by
      have h0 : u * (0 : ℂ) = 0 := mul_zero u
      exact (h0 ▸ hdp).comp (analyticAt_const.mul analyticAt_id)
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, iteratedDeriv_const_mul_fun u hcomp_an k,
      ih hdp, ← iteratedDeriv_succ']
    ring

private lemma hasDerivAt_one_sub_mul (u z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ 1 - u * w) (-u) z :=
  ((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul u)).congr_deriv (by simp)

private lemma cayley_halfPlane_re_pos {w : ℂ} (hw : ‖w‖ < 1) :
    0 < ((1 + w) / (1 - w)).re := by
  rw [← Complex.cayleyCaratheodoryKernel_apply]
  exact Complex.IsNormalizedCaratheodory.re_pos
    Complex.isNormalizedCaratheodory_cayleyCaratheodoryKernel (mem_ball_zero_iff.mpr hw)

private lemma abs_log_im_lt_pi_div_two_of_re_pos {w : ℂ} (hw : 0 < w.re) :
    |(Complex.log w).im| < Real.pi / 2 := by
  rw [Complex.log_im, abs_lt]
  exact ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hw),
    Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hw)⟩

private lemma exp_re_pos_of_abs_im_lt_pi_div_two {w : ℂ} (hw : |w.im| < Real.pi / 2) :
    0 < (Complex.exp w).re := by
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hw))

private lemma one_sub_mul_mem_slitPlane {u z : ℂ} (hu : ‖u‖ ≤ 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - u * z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have h1 : ‖u * z‖ < 1 := by
    rw [norm_mul]
    calc ‖u‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg z)
      _ < 1 := by simpa using mem_ball_zero_iff.mp hz
  have hre : (u * z).re < 1 := (Complex.re_le_norm _).trans_lt h1
  simp only [Complex.sub_re, Complex.one_re]
  linarith

end Helpers

/-! ### Lemma 2.1: Taylor coefficients and determinant/Zalcman reductions -/

section Lemma21

/-- **Lemma 2.1.** For $f \in \mathcal{F}_O(\lambda)$ ($1/2 \le \lambda \le 1$),
there exists a normalized Carathéodory function $p \in \mathcal{P}$ such that the Taylor
coefficients $a_n = f^{(n)}(0)/n!$ and $p_n = p^{(n)}(0)/n!$ satisfy
$a_2 = \frac{1}{4} p_1 (1 + 2\lambda)$,
$a_3 = \frac{1}{12}\bigl((1 + 2\lambda) p_2 + \frac{1}{2}(1 + 2\lambda)^2 p_1^2\bigr)$, and
$a_4 = \frac{1}{24}\bigl((1 + 2\lambda) p_3 + \frac{3}{4}(1 + 2\lambda)^2 p_1 p_2 +
\frac{1}{8}(1 + 2\lambda)^3 p_1^3\bigr)$. -/
theorem ozaki_coeff_two_three_four {lam : ℝ} {f : ℂ → ℂ} (hf : IsOzakiCloseToConvex lam f) :
    ∃ p : ℂ → ℂ, Complex.IsNormalizedCaratheodory p ∧
      let a := taylorCoeff f
      let p_c := taylorCoeff p
      a 2 = 1 / 4 * p_c 1 * ((1 + 2 * lam : ℝ) : ℂ) ∧
      a 3 = 1 / 12 * (((1 + 2 * lam : ℝ) : ℂ) * p_c 2 +
        1 / 2 * ((1 + 2 * lam : ℝ) : ℂ) ^ 2 * p_c 1 ^ 2) ∧
      a 4 = 1 / 24 * (((1 + 2 * lam : ℝ) : ℂ) * p_c 3 +
        3 / 4 * ((1 + 2 * lam : ℝ) : ℂ) ^ 2 * p_c 1 * p_c 2 +
        1 / 8 * ((1 + 2 * lam : ℝ) : ℂ) ^ 3 * p_c 1 ^ 3) := by
  obtain ⟨_, _, hdiff, _, hdf0, hne, p, hp, heq⟩ :=
    isOzakiCloseToConvex_iff_exists_caratheodory.mp hf
  obtain ⟨hp_disc, hp0⟩ := Complex.isNormalizedCaratheodory_iff.mp hp
  have hp_diff := (Complex.isCaratheodoryOnDisc_iff.mp hp_disc).1
  refine ⟨p, hp, ?_⟩
  dsimp only
  set α : ℂ := ((1 / 2 + lam : ℝ) : ℂ)
  set β : ℂ := ((1 / 2 - lam : ℝ) : ℂ)
  set c : ℂ := ((1 + 2 * lam : ℝ) : ℂ)
  have hc_eq : c = 2 * α := by dsimp [c, α]; push_cast; ring
  have hab : α + β = 1 := by dsimp [α, β]; push_cast; ring
  have hf_an : AnalyticAt ℂ f 0 := analyticAt_of_differentiableOn_ball hdiff (mem_ball_self one_pos)
  have hp_an : AnalyticAt ℂ p 0 :=
    analyticAt_of_differentiableOn_ball hp_diff (mem_ball_self one_pos)
  let h : ℂ → ℂ := deriv f
  let g : ℂ → ℂ := fun z ↦ α * p z + β
  have hh_an : AnalyticAt ℂ h 0 := AnalyticAt.deriv hf_an
  have hg_an : AnalyticAt ℂ g 0 := (analyticAt_const.mul hp_an).add analyticAt_const
  have hg0 : g 0 = 1 := by simp only [g, hp0, mul_one]; exact hab
  have hh0 : h 0 = 1 := hdf0
  have h_id_ev : (fun z ↦ h z + z * deriv h z) =ᶠ[𝓝 0] fun z ↦ g z * h z := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    have hdz : deriv f z ≠ 0 := hne z hz
    have h2 : deriv h z = iteratedDeriv 2 f z := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hrel := congrArg (fun w ↦ w * deriv f z) (heq z hz)
    rw [add_mul, div_mul_cancel₀ _ hdz, one_mul] at hrel
    rw [h2]; exact hrel
  have hg_d1 : iteratedDeriv 1 g 0 = α * iteratedDeriv 1 p 0 := by
    rw [iteratedDeriv_one, iteratedDeriv_one]
    exact (((AnalyticAt.differentiableAt hp_an).hasDerivAt).const_mul α).add_const β |>.deriv
  have hg_d2 : iteratedDeriv 2 g 0 = α * iteratedDeriv 2 p 0 := by
    have hev : deriv g =ᶠ[𝓝 0] fun z ↦ α * deriv p z := by
      filter_upwards [AnalyticAt.eventually_analyticAt hp_an] with z hpz
      exact (((AnalyticAt.differentiableAt hpz).hasDerivAt).const_mul α).add_const β |>.deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
      iteratedDeriv_succ, iteratedDeriv_one]
    exact deriv_const_mul_fun α (AnalyticAt.deriv hp_an)
  have hg_d3 : iteratedDeriv 3 g 0 = α * iteratedDeriv 3 p 0 := by
    have hev : iteratedDeriv 2 g =ᶠ[𝓝 0] fun z ↦ α * iteratedDeriv 2 p z := by
      filter_upwards [AnalyticAt.eventually_analyticAt hp_an] with z hpz
      have hev1 : deriv g =ᶠ[𝓝 z] fun w ↦ α * deriv p w := by
        filter_upwards [AnalyticAt.eventually_analyticAt hpz] with w hpw
        exact (((AnalyticAt.differentiableAt hpw).hasDerivAt).const_mul α).add_const β |>.deriv
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev1.deriv_eq,
        iteratedDeriv_succ, iteratedDeriv_one]
      exact deriv_const_mul_fun α (AnalyticAt.deriv hpz)
    rw [iteratedDeriv_succ, hev.deriv_eq]
    exact (deriv_const_mul_fun α (analyticAt_iteratedDeriv hp_an 2)).trans
      (by rw [← iteratedDeriv_succ])
  have hh_dn : ∀ n : ℕ, iteratedDeriv n h 0 = iteratedDeriv (n + 1) f 0 := fun n ↦ by
    rw [iteratedDeriv_succ']
  obtain ⟨hr1, hr2, hr3⟩ := deriv_mul_three_at_zero hg_an hh_an
  have hid_dh : AnalyticAt ℂ (fun z ↦ z * deriv h z) 0 :=
    analyticAt_id.mul (AnalyticAt.deriv hh_an)
  have hl1 : iteratedDeriv 1 (fun z ↦ h z + z * deriv h z) 0 =
      2 * iteratedDeriv 2 f 0 := by
    rw [iteratedDeriv_add_fun hh_an hid_dh 1,
      iteratedDeriv_id_mul_zero (AnalyticAt.deriv hh_an) 0, iteratedDeriv_zero,
      ← iteratedDeriv_one, hh_dn 1]
    ring
  have hl2 : iteratedDeriv 2 (fun z ↦ h z + z * deriv h z) 0 =
      3 * iteratedDeriv 3 f 0 := by
    rw [iteratedDeriv_add_fun hh_an hid_dh 2,
      iteratedDeriv_id_mul_zero (AnalyticAt.deriv hh_an) 1,
      ← iteratedDeriv_succ' (f := h) (n := 1), hh_dn 2]
    ring
  have hl3 : iteratedDeriv 3 (fun z ↦ h z + z * deriv h z) 0 =
      4 * iteratedDeriv 4 f 0 := by
    rw [iteratedDeriv_add_fun hh_an hid_dh 3,
      iteratedDeriv_id_mul_zero (AnalyticAt.deriv hh_an) 2,
      ← iteratedDeriv_succ' (f := h) (n := 2), hh_dn 3]
    ring
  have heq1 : 2 * iteratedDeriv 2 f 0 = α * iteratedDeriv 1 p 0 + iteratedDeriv 2 f 0 := by
    rw [← hl1, h_id_ev.iteratedDeriv_eq, hr1, hg_d1, hh0, hg0, hh_dn 1]
    ring
  have hf2 : iteratedDeriv 2 f 0 = α * iteratedDeriv 1 p 0 := by linear_combination heq1
  have heq2 : 3 * iteratedDeriv 3 f 0 =
      α * iteratedDeriv 2 p 0 + 2 * (α * iteratedDeriv 1 p 0) * iteratedDeriv 2 f 0 +
        iteratedDeriv 3 f 0 := by
    rw [← hl2, h_id_ev.iteratedDeriv_eq, hr2, hg_d2, hg_d1, hh0, hg0, hh_dn 1, hh_dn 2]
    ring
  have hf3 : iteratedDeriv 3 f 0 =
      1 / 2 * α * iteratedDeriv 2 p 0 + α ^ 2 * iteratedDeriv 1 p 0 ^ 2 := by
    rw [hf2] at heq2; linear_combination (1 / 2 : ℂ) * heq2
  have heq3 : 4 * iteratedDeriv 4 f 0 =
      α * iteratedDeriv 3 p 0 + 3 * (α * iteratedDeriv 2 p 0) * iteratedDeriv 2 f 0 +
        3 * (α * iteratedDeriv 1 p 0) * iteratedDeriv 3 f 0 + iteratedDeriv 4 f 0 := by
    rw [← hl3, h_id_ev.iteratedDeriv_eq, hr3, hg_d3, hg_d2, hg_d1, hh0, hg0,
      hh_dn 1, hh_dn 2, hh_dn 3]
    ring
  have hf4 : iteratedDeriv 4 f 0 =
      1 / 3 * α * iteratedDeriv 3 p 0 + 3 / 2 * α ^ 2 * iteratedDeriv 1 p 0 * iteratedDeriv 2 p 0 +
        α ^ 3 * iteratedDeriv 1 p 0 ^ 3 := by
    rw [hf2, hf3] at heq3; linear_combination (1 / 3 : ℂ) * heq3
  refine ⟨?_, ?_, ?_⟩
  · rw [taylorCoeff_two_eq, taylorCoeff_one_eq_deriv, ← iteratedDeriv_one, hf2, hc_eq]
    ring
  · rw [taylorCoeff_three_eq, taylorCoeff_two_eq, taylorCoeff_one_eq_deriv, ← iteratedDeriv_one,
      hf3, hc_eq]
    ring
  · rw [taylorCoeff_four_eq, taylorCoeff_three_eq, taylorCoeff_two_eq, taylorCoeff_one_eq_deriv,
      ← iteratedDeriv_one, hf4, hc_eq]
    ring

/-- Algebraic expansion of `hankelDet a 2 2` in terms of `(p₁, p₂, p₃)` and `c = 1 + 2 * lam`. -/
theorem hankelDet_two_two_of_ozakiCoeffs {a : ℕ → ℂ} {p₁ p₂ p₃ : ℂ} {lam : ℝ}
    (ha2 : a 2 = 1 / 4 * p₁ * ((1 + 2 * lam : ℝ) : ℂ))
    (ha3 : a 3 = 1 / 12 * (((1 + 2 * lam : ℝ) : ℂ) * p₂ +
      1 / 2 * ((1 + 2 * lam : ℝ) : ℂ) ^ 2 * p₁ ^ 2))
    (ha4 : a 4 = 1 / 24 * (((1 + 2 * lam : ℝ) : ℂ) * p₃ +
      3 / 4 * ((1 + 2 * lam : ℝ) : ℂ) ^ 2 * p₁ * p₂ +
      1 / 8 * ((1 + 2 * lam : ℝ) : ℂ) ^ 3 * p₁ ^ 3)) :
    let c : ℂ := ((1 + 2 * lam : ℝ) : ℂ)
    hankelDet a 2 2 =
      -(c ^ 4 / 2304 * p₁ ^ 4) + c ^ 3 / 1152 * p₁ ^ 2 * p₂ -
        c ^ 2 / 144 * p₂ ^ 2 + c ^ 2 / 96 * p₁ * p₃ := by
  dsimp only
  rw [hankelDet_two_two_eq, ha2, ha3, ha4]
  ring

/-- Algebraic expansion of `toeplitzDet a 3 1` in terms of `(p₁, p₂)` and `c = 1 + 2 * lam`. -/
theorem toeplitzDet_three_one_of_ozakiCoeffs {a : ℕ → ℂ} {p₁ p₂ : ℂ} {lam : ℝ}
    (ha1 : a 1 = 1)
    (ha2 : a 2 = 1 / 4 * p₁ * ((1 + 2 * lam : ℝ) : ℂ))
    (ha3 : a 3 = 1 / 12 * (((1 + 2 * lam : ℝ) : ℂ) * p₂ +
      1 / 2 * ((1 + 2 * lam : ℝ) : ℂ) ^ 2 * p₁ ^ 2)) :
    let c : ℂ := ((1 + 2 * lam : ℝ) : ℂ)
    toeplitzDet a 3 1 =
      1 - c ^ 2 / 8 * p₁ ^ 2 - c ^ 2 / 144 * p₂ ^ 2 +
        c ^ 3 / 288 * p₁ ^ 2 * p₂ + c ^ 4 / 288 * p₁ ^ 4 := by
  dsimp only
  rw [toeplitzDet_three_one_eq ha1, ha2, ha3]
  ring

/-- Algebraic expansion of `toeplitzDet a 3 2` in terms of `(p₁, p₂, p₃)` and `c = 1 + 2 * lam`. -/
theorem toeplitzDet_three_two_of_ozakiCoeffs {a : ℕ → ℂ} {p₁ p₂ p₃ : ℂ} {lam : ℝ}
    (ha2 : a 2 = 1 / 4 * p₁ * ((1 + 2 * lam : ℝ) : ℂ))
    (ha3 : a 3 = 1 / 12 * (((1 + 2 * lam : ℝ) : ℂ) * p₂ +
      1 / 2 * ((1 + 2 * lam : ℝ) : ℂ) ^ 2 * p₁ ^ 2))
    (ha4 : a 4 = 1 / 24 * (((1 + 2 * lam : ℝ) : ℂ) * p₃ +
      3 / 4 * ((1 + 2 * lam : ℝ) : ℂ) ^ 2 * p₁ * p₂ +
      1 / 8 * ((1 + 2 * lam : ℝ) : ℂ) ^ 3 * p₁ ^ 3)) :
    let c : ℂ := ((1 + 2 * lam : ℝ) : ℂ)
    toeplitzDet a 3 2 =
      (c / 4 * p₁ - c / 24 * p₃ - c ^ 2 / 32 * p₁ * p₂ - c ^ 3 / 192 * p₁ ^ 3) *
        (c ^ 2 / 16 * p₁ ^ 2 - c ^ 2 / 72 * p₂ ^ 2 + c ^ 2 / 96 * p₁ * p₃ -
          7 * c ^ 3 / 1152 * p₁ ^ 2 * p₂ - 5 * c ^ 4 / 2304 * p₁ ^ 4) := by
  dsimp only
  rw [toeplitzDet_three_two_eq, ha2, ha3, ha4]
  ring

/-- Algebraic expansion of `hermitianToeplitzDet a 3 1` in terms of `(p₁, p₂)` and
`r = 1 + 2 * lam`. -/
theorem hermitianToeplitzDet_three_one_of_ozakiCoeffs {a : ℕ → ℂ} {p₁ p₂ : ℂ} {lam : ℝ}
    (ha1 : a 1 = 1)
    (ha2 : a 2 = 1 / 4 * p₁ * ((1 + 2 * lam : ℝ) : ℂ))
    (ha3 : a 3 = 1 / 12 * (((1 + 2 * lam : ℝ) : ℂ) * p₂ +
      1 / 2 * ((1 + 2 * lam : ℝ) : ℂ) ^ 2 * p₁ ^ 2)) :
    let r : ℝ := 1 + 2 * lam
    hermitianToeplitzDet a 3 1 =
      ((1 - r ^ 2 / 8 * ‖p₁‖ ^ 2 - r ^ 2 / 144 * ‖p₂‖ ^ 2 +
        r ^ 3 / 288 * (p₁ ^ 2 * starRingEnd ℂ p₂).re + r ^ 4 / 288 * ‖p₁‖ ^ 4 : ℝ) : ℂ) := by
  dsimp only
  set r : ℝ := 1 + 2 * lam
  set c : ℂ := (r : ℂ)
  have hc_conj : starRingEnd ℂ c = c := Complex.conj_ofReal r
  have h2 : a 2 * starRingEnd ℂ (a 2) = c ^ 2 / 16 * (p₁ * starRingEnd ℂ p₁) := by
    rw [ha2]; simp only [map_mul, map_div₀, map_one, map_ofNat, hc_conj]; ring
  have h3 : a 3 * starRingEnd ℂ (a 3) =
      c ^ 2 / 144 * (p₂ * starRingEnd ℂ p₂) +
        c ^ 3 / 288 * (p₁ ^ 2 * starRingEnd ℂ p₂ + starRingEnd ℂ p₁ ^ 2 * p₂) +
        c ^ 4 / 576 * (p₁ ^ 2 * starRingEnd ℂ p₁ ^ 2) := by
    rw [ha3]; simp only [map_mul, map_add, map_pow, map_div₀, map_one, map_ofNat, hc_conj]; ring
  have h23 : a 2 ^ 2 * starRingEnd ℂ (a 3) + starRingEnd ℂ (a 2) ^ 2 * a 3 =
      c ^ 3 / 192 * (p₁ ^ 2 * starRingEnd ℂ p₂ + starRingEnd ℂ p₁ ^ 2 * p₂) +
        c ^ 4 / 192 * (p₁ ^ 2 * starRingEnd ℂ p₁ ^ 2) := by
    rw [ha2, ha3]
    simp only [map_mul, map_add, map_pow, map_div₀, map_one, map_ofNat, hc_conj]
    ring
  have hn_a2 : ((‖a 2‖ : ℂ) ^ 2) = a 2 * starRingEnd ℂ (a 2) := by
    rw [mul_comm, Complex.conj_mul']
  have hn_a3 : ((‖a 3‖ : ℂ) ^ 2) = a 3 * starRingEnd ℂ (a 3) := by
    rw [mul_comm, Complex.conj_mul']
  have hn_p1 : ((‖p₁‖ : ℂ) ^ 2) = p₁ * starRingEnd ℂ p₁ := by
    rw [mul_comm, Complex.conj_mul']
  have hn_p1_4 : ((‖p₁‖ : ℂ) ^ 4) = p₁ ^ 2 * starRingEnd ℂ p₁ ^ 2 := by
    have h4 : ((‖p₁‖ : ℂ) ^ 4) = ((‖p₁‖ : ℂ) ^ 2) ^ 2 := by ring
    rw [h4, hn_p1]; ring
  have hn_p2 : ((‖p₂‖ : ℂ) ^ 2) = p₂ * starRingEnd ℂ p₂ := by
    rw [mul_comm, Complex.conj_mul']
  have hre_a : ((a 2 ^ 2 * starRingEnd ℂ (a 3)).re : ℂ) * 2 =
      a 2 ^ 2 * starRingEnd ℂ (a 3) + starRingEnd ℂ (a 2) ^ 2 * a 3 := by
    have hconj : starRingEnd ℂ (a 2 ^ 2 * starRingEnd ℂ (a 3)) =
        starRingEnd ℂ (a 2) ^ 2 * a 3 := by simp [map_mul, map_pow]
    have hsum := Complex.add_conj (a 2 ^ 2 * starRingEnd ℂ (a 3))
    rw [hconj] at hsum; push_cast at hsum; linear_combination -hsum
  have hre_p : ((p₁ ^ 2 * starRingEnd ℂ p₂).re : ℂ) * 2 =
      p₁ ^ 2 * starRingEnd ℂ p₂ + starRingEnd ℂ p₁ ^ 2 * p₂ := by
    have hconj : starRingEnd ℂ (p₁ ^ 2 * starRingEnd ℂ p₂) =
        starRingEnd ℂ p₁ ^ 2 * p₂ := by simp [map_mul, map_pow]
    have hsum := Complex.add_conj (p₁ ^ 2 * starRingEnd ℂ p₂)
    rw [hconj] at hsum; push_cast at hsum; linear_combination -hsum
  rw [hermitianToeplitzDet_three_one_eq ha1]
  push_cast
  rw [hn_a2, hn_a3, hn_p1, hn_p2, hn_p1_4, h2, h3]
  linear_combination hre_a + h23 - (c ^ 3 / 576) * hre_p

/-- Algebraic expansion of `zalcmanFunctional a 2 3` in terms of `(p₁, p₂, p₃)` and
`c = 1 + 2 * lam`. -/
theorem zalcmanFunctional_two_three_of_ozakiCoeffs {a : ℕ → ℂ} {p₁ p₂ p₃ : ℂ} {lam : ℝ}
    (ha2 : a 2 = 1 / 4 * p₁ * ((1 + 2 * lam : ℝ) : ℂ))
    (ha3 : a 3 = 1 / 12 * (((1 + 2 * lam : ℝ) : ℂ) * p₂ +
      1 / 2 * ((1 + 2 * lam : ℝ) : ℂ) ^ 2 * p₁ ^ 2))
    (ha4 : a 4 = 1 / 24 * (((1 + 2 * lam : ℝ) : ℂ) * p₃ +
      3 / 4 * ((1 + 2 * lam : ℝ) : ℂ) ^ 2 * p₁ * p₂ +
      1 / 8 * ((1 + 2 * lam : ℝ) : ℂ) ^ 3 * p₁ ^ 3)) :
    let c : ℂ := ((1 + 2 * lam : ℝ) : ℂ)
    zalcmanFunctional a 2 3 =
      c ^ 3 / 192 * p₁ ^ 3 - c ^ 2 / 96 * p₁ * p₂ - c / 24 * p₃ := by
  dsimp only
  rw [zalcmanFunctional_two_three_eq, ha2, ha3, ha4]
  ring

/-- Carathéodory representation of `funcHankelDet f 2 2` for `f ∈ IsOzakiCloseToConvex lam`. -/
theorem exists_caratheodory_funcHankelDet_two_two {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) :
    ∃ p : ℂ → ℂ, Complex.IsNormalizedCaratheodory p ∧
      let p_c := taylorCoeff p
      let c : ℂ := ((1 + 2 * lam : ℝ) : ℂ)
      funcHankelDet f 2 2 =
        -(c ^ 4 / 2304 * p_c 1 ^ 4) + c ^ 3 / 1152 * p_c 1 ^ 2 * p_c 2 -
          c ^ 2 / 144 * p_c 2 ^ 2 + c ^ 2 / 96 * p_c 1 * p_c 3 := by
  obtain ⟨p, hp, ha2, ha3, ha4⟩ := ozaki_coeff_two_three_four hf
  exact ⟨p, hp, hankelDet_two_two_of_ozakiCoeffs ha2 ha3 ha4⟩

/-- Carathéodory representation of `funcToeplitzDet f 3 1` for `f ∈ IsOzakiCloseToConvex lam`. -/
theorem exists_caratheodory_funcToeplitzDet_three_one {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) :
    ∃ p : ℂ → ℂ, Complex.IsNormalizedCaratheodory p ∧
      let p_c := taylorCoeff p
      let c : ℂ := ((1 + 2 * lam : ℝ) : ℂ)
      funcToeplitzDet f 3 1 =
        1 - c ^ 2 / 8 * p_c 1 ^ 2 - c ^ 2 / 144 * p_c 2 ^ 2 +
          c ^ 3 / 288 * p_c 1 ^ 2 * p_c 2 + c ^ 4 / 288 * p_c 1 ^ 4 := by
  obtain ⟨p, hp, ha2, ha3, _⟩ := ozaki_coeff_two_three_four hf
  have ha1 : taylorCoeff f 1 = 1 := by rw [taylorCoeff_one_eq_deriv, hf.2.2.2.2.1]
  exact ⟨p, hp, toeplitzDet_three_one_of_ozakiCoeffs ha1 ha2 ha3⟩

/-- Carathéodory representation of `funcToeplitzDet f 3 2` for `f ∈ IsOzakiCloseToConvex lam`. -/
theorem exists_caratheodory_funcToeplitzDet_three_two {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) :
    ∃ p : ℂ → ℂ, Complex.IsNormalizedCaratheodory p ∧
      let p_c := taylorCoeff p
      let c : ℂ := ((1 + 2 * lam : ℝ) : ℂ)
      funcToeplitzDet f 3 2 =
        (c / 4 * p_c 1 - c / 24 * p_c 3 - c ^ 2 / 32 * p_c 1 * p_c 2 -
            c ^ 3 / 192 * p_c 1 ^ 3) *
          (c ^ 2 / 16 * p_c 1 ^ 2 - c ^ 2 / 72 * p_c 2 ^ 2 + c ^ 2 / 96 * p_c 1 * p_c 3 -
            7 * c ^ 3 / 1152 * p_c 1 ^ 2 * p_c 2 - 5 * c ^ 4 / 2304 * p_c 1 ^ 4) := by
  obtain ⟨p, hp, ha2, ha3, ha4⟩ := ozaki_coeff_two_three_four hf
  exact ⟨p, hp, toeplitzDet_three_two_of_ozakiCoeffs ha2 ha3 ha4⟩

/-- Carathéodory representation of `funcHermitianToeplitzDet f 3 1` for
`f ∈ IsOzakiCloseToConvex lam`. -/
theorem exists_caratheodory_funcHermitianToeplitzDet_three_one {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) :
    ∃ p : ℂ → ℂ, Complex.IsNormalizedCaratheodory p ∧
      let p_c := taylorCoeff p
      let r : ℝ := 1 + 2 * lam
      funcHermitianToeplitzDet f 3 1 =
        ((1 - r ^ 2 / 8 * ‖p_c 1‖ ^ 2 - r ^ 2 / 144 * ‖p_c 2‖ ^ 2 +
          r ^ 3 / 288 * (p_c 1 ^ 2 * starRingEnd ℂ (p_c 2)).re +
          r ^ 4 / 288 * ‖p_c 1‖ ^ 4 : ℝ) : ℂ) := by
  obtain ⟨p, hp, ha2, ha3, _⟩ := ozaki_coeff_two_three_four hf
  have ha1 : taylorCoeff f 1 = 1 := by rw [taylorCoeff_one_eq_deriv, hf.2.2.2.2.1]
  exact ⟨p, hp, hermitianToeplitzDet_three_one_of_ozakiCoeffs ha1 ha2 ha3⟩

/-- Carathéodory representation of `funcZalcman f 2 3` for `f ∈ IsOzakiCloseToConvex lam`. -/
theorem exists_caratheodory_funcZalcman_two_three {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsOzakiCloseToConvex lam f) :
    ∃ p : ℂ → ℂ, Complex.IsNormalizedCaratheodory p ∧
      let p_c := taylorCoeff p
      let c : ℂ := ((1 + 2 * lam : ℝ) : ℂ)
      funcZalcman f 2 3 =
        c ^ 3 / 192 * p_c 1 ^ 3 - c ^ 2 / 96 * p_c 1 * p_c 2 - c / 24 * p_c 3 := by
  obtain ⟨p, hp, ha2, ha3, ha4⟩ := ozaki_coeff_two_three_four hf
  exact ⟨p, hp, zalcmanFunctional_two_three_of_ozakiCoeffs ha2 ha3 ha4⟩

end Lemma21

/-! ### Carathéodory rotational invariance and three-coefficient parameterization -/

section CaratheodoryParam

/-- Rotational invariance of `Complex.IsNormalizedCaratheodory`: $z \mapsto p(e^{i\theta} z)$
belongs to $\mathcal{P}$ and scales the $k$th Taylor coefficient by $e^{i k \theta}$. -/
theorem isNormalizedCaratheodory_rotate {p : ℂ → ℂ} (hp : Complex.IsNormalizedCaratheodory p)
    (θ : ℝ) :
    Complex.IsNormalizedCaratheodory (fun z ↦ p (Complex.exp (θ * Complex.I) * z)) ∧
      ∀ k : ℕ, taylorCoeff (fun z ↦ p (Complex.exp (θ * Complex.I) * z)) k =
        Complex.exp (k * θ * Complex.I) * taylorCoeff p k := by
  obtain ⟨hp_disc, hp0⟩ := Complex.isNormalizedCaratheodory_iff.mp hp
  have hp_diff := (Complex.isCaratheodoryOnDisc_iff.mp hp_disc).1
  have hp_an : AnalyticAt ℂ p 0 :=
    analyticAt_of_differentiableOn_ball hp_diff (mem_ball_self one_pos)
  set u : ℂ := Complex.exp (θ * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hmaps : MapsTo (fun z ↦ u * z) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, hu_norm, one_mul]
      exact mem_ball_zero_iff.mp hz
  refine ⟨Complex.isNormalizedCaratheodory_iff.mpr
      ⟨hp_disc.comp_mapsTo ((differentiableOn_const u).mul differentiableOn_id) hmaps, by
        simp [hp0]⟩, fun k ↦ ?_⟩
  rw [taylorCoeff_def, taylorCoeff_def, iteratedDeriv_comp_const_mul_zero hp_an u k,
    ← Complex.exp_nat_mul]
  have hexp : ((k : ℂ) * ((θ : ℂ) * Complex.I)) = (k : ℂ) * (θ : ℂ) * Complex.I := by ring
  rw [hexp, mul_div_assoc]

private lemma schwarz_dslope_props {ω : ℂ → ℂ}
    (hω_diff : DifferentiableOn ℂ ω (Metric.ball (0 : ℂ) 1)) (hω0 : ω 0 = 0)
    (hω_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ω z‖ ≤ ‖z‖) :
    let g := dslope ω 0
    DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1) ∧
      g 0 = taylorCoeff ω 1 ∧
      taylorCoeff g 1 = taylorCoeff ω 2 ∧
      taylorCoeff g 2 = taylorCoeff ω 3 := by
  intro g
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
    ((hω_diff.analyticOnNhd isOpen_ball).dslope 0).differentiableOn
  have hg_norm_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → ‖g z‖ ≤ 1 := fun z hz hz0 ↦ by
    have hgz : g z = ω z / z := by simp [g, dslope_of_ne _ hz0, slope_def_field, hω0]
    rw [hgz, norm_div]
    exact div_le_one_of_le₀ (hω_norm z hz) (norm_nonneg z)
  have hg_cont0 : ContinuousAt g 0 :=
    (hg_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
  have hg_norm0 : ‖g 0‖ ≤ 1 := by
    have h1 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht : Tendsto (fun t : ℝ ↦ ‖g (t : ℂ)‖) (𝓝[>] 0) (𝓝 ‖g 0‖) :=
      (continuous_norm.continuousAt.comp hg_cont0).tendsto.comp h1
    refine le_of_tendsto_of_tendsto ht tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have htc : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
    exact hg_norm_ne (t : ℂ) htc (Complex.ofReal_ne_zero.mpr ht.1.ne')
  have hg_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := fun z hz ↦ by
    by_cases hz0 : z = 0
    · simpa [hz0] using hg_norm0
    · exact hg_norm_ne z hz hz0
  have hg_an : AnalyticAt ℂ g 0 :=
    analyticAt_of_differentiableOn_ball hg_diff (mem_ball_self one_pos)
  have hω_eq : (fun z ↦ z * g z) = ω := by
    ext z
    by_cases hz0 : z = 0
    · simp [hz0, hω0]
    · simp [g, dslope_of_ne _ hz0, slope_def_field, hω0, mul_div_cancel₀ _ hz0]
  refine ⟨hg_diff, hg_norm, ?_, ?_, ?_⟩
  · simp [g, dslope_same, taylorCoeff_one_eq_deriv]
  · rw [taylorCoeff_two_eq, taylorCoeff_one_eq_deriv, ← iteratedDeriv_one, ← hω_eq,
      iteratedDeriv_id_mul_zero hg_an 1]
    ring
  · rw [taylorCoeff_three_eq, taylorCoeff_two_eq, ← hω_eq, iteratedDeriv_id_mul_zero hg_an 2]
    ring

private lemma schwarz_one_step {ω : ℂ → ℂ}
    (hω_diff : DifferentiableOn ℂ ω (Metric.ball (0 : ℂ) 1)) (hω0 : ω 0 = 0)
    (hω_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖ω z‖ ≤ ‖z‖) :
    let c₁ := taylorCoeff ω 1
    ‖c₁‖ ≤ 1 ∧ ∃ h : ℂ → ℂ,
      DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) ∧ h 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖h z‖ ≤ ‖z‖) ∧
      taylorCoeff ω 2 = ((1 - ‖c₁‖ ^ 2 : ℝ) : ℂ) * taylorCoeff h 1 ∧
      taylorCoeff ω 3 = ((1 - ‖c₁‖ ^ 2 : ℝ) : ℂ) *
        (taylorCoeff h 2 - starRingEnd ℂ c₁ * taylorCoeff h 1 ^ 2) := by
  intro c₁
  set g := dslope ω 0
  obtain ⟨hg_diff, hg_norm, hg0_eq, hg1_eq, hg2_eq⟩ := schwarz_dslope_props hω_diff hω0 hω_norm
  have hg0_c1 : g 0 = c₁ := hg0_eq
  have hc1_le : ‖c₁‖ ≤ 1 := by
    rw [← hg0_c1]; exact hg_norm 0 (mem_ball_self one_pos)
  refine ⟨hc1_le, ?_⟩
  rcases hc1_le.eq_or_lt with hc1_one | hc1_lt
  · have hg_max : IsMaxOn (norm ∘ g) (Metric.ball (0 : ℂ) 1) 0 := fun z hz ↦ by
      change ‖g z‖ ≤ ‖g 0‖
      rw [hg0_c1, hc1_one]
      exact hg_norm z hz
    have hg_const : EqOn g (Function.const ℂ (g 0)) (Metric.ball (0 : ℂ) 1) :=
      Complex.eq_const_of_exists_max hg_diff (mem_ball_self one_pos) hg_max
    have hev : g =ᶠ[𝓝 0] fun _ ↦ g 0 :=
      Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) hg_const
    have hd1 : taylorCoeff g 1 = 0 := by
      rw [taylorCoeff_one_eq_deriv, hev.deriv_eq, deriv_const]
    have hd2 : taylorCoeff g 2 = 0 := by
      rw [taylorCoeff_two_eq, hev.iteratedDeriv_eq, iteratedDeriv_succ, iteratedDeriv_one]
      simp
    refine ⟨fun _ ↦ 0, differentiableOn_const 0, rfl, fun _ _ ↦ by simp, ?_, ?_⟩
    · rw [← hg1_eq, hd1, hc1_one]; simp
    · rw [← hg2_eq, hd2, hc1_one]; simp
  · set h : ℂ → ℂ := fun z ↦ (g z - c₁) / (1 - starRingEnd ℂ c₁ * g z)
    have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - starRingEnd ℂ c₁ * g z ≠ 0 := fun z hz h0 ↦ by
      have h1 : starRingEnd ℂ c₁ * g z = 1 := by linear_combination -h0
      have hnorm : ‖starRingEnd ℂ c₁ * g z‖ < 1 := by
        rw [norm_mul, RCLike.norm_conj]
        calc ‖c₁‖ * ‖g z‖ ≤ ‖c₁‖ * 1 := mul_le_mul_of_nonneg_left (hg_norm z hz) (norm_nonneg c₁)
          _ < 1 := by simpa using hc1_lt
      rw [h1, norm_one] at hnorm
      exact lt_irrefl 1 hnorm
    have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) :=
      (hg_diff.sub (differentiableOn_const c₁)).div
        ((differentiableOn_const 1).sub ((differentiableOn_const _).mul hg_diff)) hden_ne
    have hh0 : h 0 = 0 := by simp [h, hg0_c1]
    have hh_le_one : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖h z‖ ≤ 1 := fun z hz ↦ by
      rw [norm_div, div_le_one (norm_pos_iff.mpr (hden_ne z hz)),
        ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq]
      have hdiff_sq : Complex.normSq (1 - starRingEnd ℂ c₁ * g z) - Complex.normSq (g z - c₁) =
          (1 - ‖c₁‖ ^ 2) * (1 - ‖g z‖ ^ 2) := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
          Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
          Complex.conj_re, Complex.conj_im]
        ring
      have h1 : 0 ≤ 1 - ‖c₁‖ ^ 2 := by nlinarith [norm_nonneg c₁]
      have h2 : 0 ≤ 1 - ‖g z‖ ^ 2 := by nlinarith [hg_norm z hz, norm_nonneg (g z)]
      nlinarith
    have hh_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖h z‖ ≤ ‖z‖ := fun z hz ↦
      Complex.norm_le_norm_of_mapsTo_ball hh_diff
        (fun w hw ↦ mem_closedBall_zero_iff.mpr (hh_le_one w hw)) hh0 (mem_ball_zero_iff.mp hz)
    have hg_an : AnalyticAt ℂ g 0 :=
      analyticAt_of_differentiableOn_ball hg_diff (mem_ball_self one_pos)
    have hh_an : AnalyticAt ℂ h 0 :=
      analyticAt_of_differentiableOn_ball hh_diff (mem_ball_self one_pos)
    let k : ℂ → ℂ := fun z ↦ 1 - starRingEnd ℂ c₁ * g z
    have hk_an : AnalyticAt ℂ k 0 :=
      analyticAt_const.sub (analyticAt_const.mul hg_an)
    have hrel : (fun z ↦ g z - c₁) =ᶠ[𝓝 0] fun z ↦ h z * k z := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
      simp only [h, k, div_mul_cancel₀ _ (hden_ne z hz)]
    have h1c1 : ((1 - ‖c₁‖ ^ 2 : ℝ) : ℂ) = 1 - starRingEnd ℂ c₁ * c₁ := by
      rw [Complex.conj_mul', Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    have hk0 : k 0 = ((1 - ‖c₁‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [k]; rw [hg0_c1]; exact h1c1.symm
    have hk1 : iteratedDeriv 1 k 0 = -starRingEnd ℂ c₁ * iteratedDeriv 1 g 0 := by
      rw [iteratedDeriv_one, iteratedDeriv_one]
      have hd := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub
        (((AnalyticAt.differentiableAt hg_an).hasDerivAt).const_mul (starRingEnd ℂ c₁))
      exact hd.deriv.trans (by ring)
    have hg_sub1 : iteratedDeriv 1 (fun z ↦ g z - c₁) 0 = iteratedDeriv 1 g 0 := by
      rw [iteratedDeriv_one, iteratedDeriv_one]
      exact (((AnalyticAt.differentiableAt hg_an).hasDerivAt).sub_const c₁).deriv
    have hg_sub2 : iteratedDeriv 2 (fun z ↦ g z - c₁) 0 = iteratedDeriv 2 g 0 := by
      have hev : deriv (fun z ↦ g z - c₁) =ᶠ[𝓝 0] deriv g := by
        filter_upwards [AnalyticAt.eventually_analyticAt hg_an] with z hgz
        exact (((AnalyticAt.differentiableAt hgz).hasDerivAt).sub_const c₁).deriv
      rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
        iteratedDeriv_succ, iteratedDeriv_one]
    obtain ⟨hm1, hm2, _⟩ := deriv_mul_three_at_zero hh_an hk_an
    have hc2_eq : iteratedDeriv 1 g 0 = ((1 - ‖c₁‖ ^ 2 : ℝ) : ℂ) * iteratedDeriv 1 h 0 := by
      rw [← hg_sub1, hrel.iteratedDeriv_eq, hm1, hh0, hk0]
      ring
    have hc3_eq : iteratedDeriv 2 g 0 =
        ((1 - ‖c₁‖ ^ 2 : ℝ) : ℂ) * iteratedDeriv 2 h 0 +
          2 * iteratedDeriv 1 h 0 * (-starRingEnd ℂ c₁ * iteratedDeriv 1 g 0) := by
      rw [← hg_sub2, hrel.iteratedDeriv_eq, hm2, hh0, hk0, hk1]
      ring
    refine ⟨h, hh_diff, hh0, hh_norm, ?_, ?_⟩
    · rw [← hg1_eq, taylorCoeff_one_eq_deriv, taylorCoeff_one_eq_deriv,
        ← iteratedDeriv_one, ← iteratedDeriv_one, hc2_eq]
    · rw [← hg2_eq, taylorCoeff_two_eq, taylorCoeff_two_eq, taylorCoeff_one_eq_deriv,
        ← iteratedDeriv_one, hc3_eq, hc2_eq]
      ring

/-- **Carathéodory three-coefficient parameterization.** For any $p \in \mathcal{P}$ with
$p(z) = 1 + p_1 z + p_2 z^2 + p_3 z^3 + \cdots$, we have $|p_1| \le 2$ and there exist
$x, y \in \overline{\mathbb{U}}$ ($|x| \le 1$, $|y| \le 1$) such that
$2 p_2 = p_1^2 + (4 - |p_1|^2) x$ and
$4 p_3 = p_1^3 + 2(4 - |p_1|^2) p_1 x - (4 - |p_1|^2) \overline{p_1} x^2 +
2(4 - |p_1|^2)(1 - |x|^2) y$. -/
theorem exists_caratheodory_coeff_param {p : ℂ → ℂ} (hp : Complex.IsNormalizedCaratheodory p) :
    let p₁ := taylorCoeff p 1
    let p₂ := taylorCoeff p 2
    let p₃ := taylorCoeff p 3
    ‖p₁‖ ≤ 2 ∧ ∃ x y : ℂ, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
      2 * p₂ = p₁ ^ 2 + ((4 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * x ∧
      4 * p₃ = p₁ ^ 3 + 2 * ((4 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * p₁ * x -
        ((4 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ p₁ * x ^ 2 +
        2 * ((4 - ‖p₁‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) * y := by
  intro p₁ p₂ p₃
  obtain ⟨hp_disc, hp0⟩ := Complex.isNormalizedCaratheodory_iff.mp hp
  have hp_diff := (Complex.isCaratheodoryOnDisc_iff.mp hp_disc).1
  set ω := Complex.cayleySchwarzMap p
  obtain ⟨hω_diff, hω0, hω_norm, hp_eq⟩ := hp.cayleySchwarzMap_spec
  obtain ⟨hc1_le, h₁, hh1_diff, hh1_0, hh1_norm, hc2_eq, hc3_eq⟩ :=
    schwarz_one_step hω_diff hω0 hω_norm
  obtain ⟨hx_le, h₂, hh2_diff, hh2_0, hh2_norm, hh1_2_eq, _⟩ :=
    schwarz_one_step hh1_diff hh1_0 hh1_norm
  obtain ⟨hy_le, _⟩ := schwarz_one_step hh2_diff hh2_0 hh2_norm
  set c₁ := taylorCoeff ω 1
  set c₂ := taylorCoeff ω 2
  set c₃ := taylorCoeff ω 3
  set x := taylorCoeff h₁ 1
  set y := taylorCoeff h₂ 1
  have hp_an : AnalyticAt ℂ p 0 :=
    analyticAt_of_differentiableOn_ball hp_diff (mem_ball_self one_pos)
  have hω_an : AnalyticAt ℂ ω 0 :=
    analyticAt_of_differentiableOn_ball hω_diff (mem_ball_self one_pos)
  let q : ℂ → ℂ := fun z ↦ p z + 1
  have hq_an : AnalyticAt ℂ q 0 := hp_an.add analyticAt_const
  have hrel : (fun z ↦ p z - 1) =ᶠ[𝓝 0] fun z ↦ ω z * q z := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    have hlt : ‖ω z‖ < 1 := (hω_norm z hz).trans_lt (mem_ball_zero_iff.mp hz)
    have h1ω : 1 - ω z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
    have hpz : p z = (1 + ω z) / (1 - ω z) := hp_eq z hz
    dsimp only [q]
    rw [hpz]; field_simp [h1ω]; ring
  have hq0 : q 0 = 2 := by dsimp only [q]; rw [hp0]; norm_num
  have hq_dn : ∀ n : ℕ, iteratedDeriv (n + 1) q 0 = iteratedDeriv (n + 1) p 0 := fun n ↦ by
    have hev : deriv q =ᶠ[𝓝 0] deriv p := by
      filter_upwards [AnalyticAt.eventually_analyticAt hp_an] with z hpz
      exact (((AnalyticAt.differentiableAt hpz).hasDerivAt).add_const 1).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, iteratedDeriv_succ']
  have hp_sub_dn : ∀ n : ℕ, iteratedDeriv (n + 1) (fun z ↦ p z - 1) 0 =
      iteratedDeriv (n + 1) p 0 := fun n ↦ by
    have hev : deriv (fun z ↦ p z - 1) =ᶠ[𝓝 0] deriv p := by
      filter_upwards [AnalyticAt.eventually_analyticAt hp_an] with z hpz
      exact (((AnalyticAt.differentiableAt hpz).hasDerivAt).sub_const 1).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, iteratedDeriv_succ']
  obtain ⟨hm1, hm2, hm3⟩ := deriv_mul_three_at_zero hω_an hq_an
  have hω0' : ω 0 = 0 := hω0
  have hp1_rel : p₁ = 2 * c₁ := by
    have hd := hp_sub_dn 0
    rw [hrel.iteratedDeriv_eq, hm1, hω0', hq0] at hd
    dsimp only [p₁, c₁]
    rw [taylorCoeff_one_eq_deriv, taylorCoeff_one_eq_deriv, ← iteratedDeriv_one,
      ← iteratedDeriv_one, ← hd]
    ring
  have hp2_rel : p₂ = 2 * c₂ + c₁ * p₁ := by
    have hd := hp_sub_dn 1
    rw [hrel.iteratedDeriv_eq, hm2, hω0', hq0, hq_dn 0] at hd
    dsimp only [p₁, p₂, c₁, c₂]
    rw [taylorCoeff_two_eq, taylorCoeff_two_eq, taylorCoeff_one_eq_deriv, taylorCoeff_one_eq_deriv,
      ← iteratedDeriv_one, ← iteratedDeriv_one, ← hd]
    ring
  have hp3_rel : p₃ = 2 * c₃ + c₂ * p₁ + c₁ * p₂ := by
    have hd := hp_sub_dn 2
    rw [hrel.iteratedDeriv_eq, hm3, hω0', hq0, hq_dn 0, hq_dn 1] at hd
    dsimp only [p₁, p₂, p₃, c₁, c₂, c₃]
    rw [taylorCoeff_three_eq, taylorCoeff_three_eq, taylorCoeff_two_eq, taylorCoeff_two_eq,
      taylorCoeff_one_eq_deriv, taylorCoeff_one_eq_deriv, ← iteratedDeriv_one,
      ← iteratedDeriv_one, ← hd]
    ring
  have hc1_eq : c₁ = p₁ / 2 := by linear_combination -(1 / 2 : ℂ) * hp1_rel
  have hnorm_c1 : ((1 - ‖c₁‖ ^ 2 : ℝ) : ℂ) = ((4 - ‖p₁‖ ^ 2 : ℝ) : ℂ) / 4 := by
    have hrc : ‖c₁‖ = ‖p₁‖ / 2 := by rw [hc1_eq, norm_div, Complex.norm_ofNat]
    rw [hrc]; push_cast; ring
  have hconj_c1 : starRingEnd ℂ c₁ = starRingEnd ℂ p₁ / 2 := by
    rw [hc1_eq, map_div₀, map_ofNat]
  refine ⟨?_, x, y, hx_le, hy_le, ?_, ?_⟩
  · rw [hp1_rel, norm_mul, Complex.norm_ofNat]; linarith
  · rw [hp2_rel, hc2_eq, hnorm_c1, hc1_eq]; ring
  · rw [hp3_rel, hp2_rel, hc3_eq, hh1_2_eq, hc2_eq, hnorm_c1, hconj_c1, hc1_eq]; ring

end CaratheodoryParam

/-! ### One-dimensional extremal families -/

section ExtremalFamilies

/-- Integrand $\exp\bigl(-(1 + 2\lambda)\log(1 - u z)\bigr)$ for `ozakiLinearExtremal`. -/
noncomputable def ozakiLinearIntegrand (lam : ℝ) (u z : ℂ) : ℂ :=
  Complex.exp (-((1 + 2 * lam : ℝ) : ℂ) * Complex.log (1 - u * z))

/-- Holomorphicity of the integrand for `ozakiLinearExtremal` on `Metric.ball 0 1`. -/
lemma differentiableOn_ozakiLinearIntegrand (lam : ℝ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    DifferentiableOn ℂ (ozakiLinearIntegrand lam u) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hd_log : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - u * w)) (-u / (1 - u * z)) z :=
    (hasDerivAt_one_sub_mul u z).clog (one_sub_mul_mem_slitPlane hu hz)
  exact ((hd_log.const_mul (-((1 + 2 * lam : ℝ) : ℂ))).cexp).differentiableAt.differentiableWithinAt

/-- One-dimensional linear extremal family for $\mathcal{F}_O(\lambda)$, defined for
$\|u\| \le 1$ as the primitive on $\mathbb{U}$ vanishing at $0$ of
$z \mapsto \exp\bigl(-(1 + 2\lambda)\log(1 - u z)\bigr)$ (and `id` for $\|u\| > 1$). -/
noncomputable def ozakiLinearExtremal (lam : ℝ) (u : ℂ) : ℂ → ℂ :=
  if hu : ‖u‖ ≤ 1 then
    let H := Classical.choose (DifferentiableOn.isExactOn_ball
      (differentiableOn_ozakiLinearIntegrand lam hu))
    fun z ↦ H z - H 0
  else id

/-- `ozakiLinearExtremal lam u` vanishes at the origin. -/
@[simp]
theorem ozakiLinearExtremal_zero (lam : ℝ) (u : ℂ) : ozakiLinearExtremal lam u 0 = 0 := by
  dsimp only [ozakiLinearExtremal]
  split_ifs with hu <;> simp

/-- Derivative of `ozakiLinearExtremal lam u` on `Metric.ball 0 1` for `‖u‖ ≤ 1`. -/
theorem hasDerivAt_ozakiLinearExtremal {lam : ℝ} {u : ℂ} (hu : ‖u‖ ≤ 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (ozakiLinearExtremal lam u)
      (Complex.exp (-((1 + 2 * lam : ℝ) : ℂ) * Complex.log (1 - u * z))) z := by
  have hdef : ozakiLinearExtremal lam u = fun w ↦
      Classical.choose (DifferentiableOn.isExactOn_ball
        (differentiableOn_ozakiLinearIntegrand lam hu)) w -
      Classical.choose (DifferentiableOn.isExactOn_ball
        (differentiableOn_ozakiLinearIntegrand lam hu)) 0 := by
    simp only [ozakiLinearExtremal, hu, ↓reduceDIte]
  rw [hdef]
  exact (Classical.choose_spec (DifferentiableOn.isExactOn_ball
    (differentiableOn_ozakiLinearIntegrand lam hu)) z hz).sub_const _

/-- For $1/2 \le \lambda \le 1$ and $\|u\| \le 1$, `ozakiLinearExtremal lam u` belongs to
`IsOzakiCloseToConvex lam`. -/
theorem ozakiLinearExtremal_isOzakiCloseToConvex {lam : ℝ} (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 1)
    {u : ℂ} (hu : ‖u‖ ≤ 1) :
    IsOzakiCloseToConvex lam (ozakiLinearExtremal lam u) := by
  set f := ozakiLinearExtremal lam u
  set c : ℂ := ((1 + 2 * lam : ℝ) : ℂ)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := fun z hz ↦
    (hasDerivAt_ozakiLinearExtremal hu hz).differentiableAt.differentiableWithinAt
  have hderiv_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv f z = Complex.exp (-c * Complex.log (1 - u * z)) := fun z hz ↦
    (hasDerivAt_ozakiLinearExtremal hu hz).deriv
  have hd2 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv 2 f z = deriv f z * (c * u / (1 - u * z)) := fun z hz ↦ by
    have hev : deriv f =ᶠ[𝓝 z] fun w ↦ Complex.exp (-c * Complex.log (1 - u * w)) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hderiv_eq
    have hd_log := (hasDerivAt_one_sub_mul u z).clog (one_sub_mul_mem_slitPlane hu hz)
    have hd_exp := (hd_log.const_mul (-c)).cexp
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd_exp.deriv, hderiv_eq z hz]
    ring
  refine ⟨hlam1, hlam2, hf_diff, ozakiLinearExtremal_zero lam u, ?_, ?_, ?_⟩
  · rw [hderiv_eq 0 (mem_ball_self one_pos)]; simp
  · intro z hz
    rw [hderiv_eq z hz]
    exact Complex.exp_ne_zero _
  · intro z hz
    have hdz : deriv f z ≠ 0 := by rw [hderiv_eq z hz]; exact Complex.exp_ne_zero _
    have huz_norm : ‖u * z‖ < 1 := by
      rw [norm_mul]
      calc ‖u‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg z)
        _ < 1 := by simpa using mem_ball_zero_iff.mp hz
    have h1uz : 1 - u * z ≠ 0 := (isUnit_one_sub_of_norm_lt_one huz_norm).ne_zero
    have h1uz' : 1 - z * u ≠ 0 := by simpa [mul_comm] using h1uz
    have hrel : 1 + z * iteratedDeriv 2 f z / deriv f z =
        ((1 / 2 + lam : ℝ) : ℂ) * ((1 + u * z) / (1 - u * z)) + ((1 / 2 - lam : ℝ) : ℂ) := by
      rw [hd2 z hz, show z * (deriv f z * (c * u / (1 - u * z))) / deriv f z =
          (z * (c * u / (1 - u * z))) * deriv f z / deriv f z by ring,
        mul_div_cancel_right₀ _ hdz]
      dsimp only [c]
      push_cast
      field_simp [h1uz, h1uz']
      ring
    rw [hrel]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hpos_re := cayley_halfPlane_re_pos huz_norm
    have hc_pos : (0 : ℝ) < 1 / 2 + lam := by linarith
    nlinarith

/-- For $1/2 \le \lambda \le 1$ and $\|u\| \le 1$, `ozakiLinearExtremal lam u` is univalent on
$\mathbb{U}$ (`Complex.IsSchlicht`). -/
theorem ozakiLinearExtremal_isSchlicht {lam : ℝ} (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 1)
    {u : ℂ} (hu : ‖u‖ ≤ 1) :
    Complex.IsSchlicht (ozakiLinearExtremal lam u) := by
  have hf := ozakiLinearExtremal_isOzakiCloseToConvex hlam1 hlam2 hu
  let g : ℂ → ℂ := fun z ↦ z / (1 - u * z)
  have h1uz_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - u * z ≠ 0 := fun z hz ↦ by
    have hlt : ‖u * z‖ < 1 := by
      rw [norm_mul]
      calc ‖u‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg z)
        _ < 1 := by simpa using mem_ball_zero_iff.mp hz
    exact (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
  have hg_hd : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt g (1 / (1 - u * z) ^ 2) z := fun z hz ↦ by
    refine ((hasDerivAt_id z).div (hasDerivAt_one_sub_mul u z) (h1uz_ne z hz)).congr_deriv ?_
    have hne := h1uz_ne z hz
    simp only [id_eq]; field_simp [hne]; ring
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := fun z hz ↦
    (hg_hd z hz).differentiableAt.differentiableWithinAt
  have hg_conv : Complex.IsConvexAnalytic g := by
    rw [Complex.isConvexAnalytic_iff]
    refine ⟨Complex.isNormalizedAnalytic_iff.mpr
        ⟨hg_diff, by simp [g], by rw [(hg_hd 0 (mem_ball_self one_pos)).deriv]; simp⟩,
      fun z hz ↦ by
        rw [(hg_hd z hz).deriv]; exact div_ne_zero one_ne_zero (pow_ne_zero 2 (h1uz_ne z hz)),
      fun z hz ↦ ?_⟩
    have hev : deriv g =ᶠ[𝓝 z] fun w ↦ 1 / (1 - u * w) ^ 2 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (hg_hd w hw).deriv
    have hd2 : HasDerivAt (deriv g) (2 * u / (1 - u * z) ^ 3) z := by
      refine (((hasDerivAt_const z (1 : ℂ)).div ((hasDerivAt_one_sub_mul u z).pow 2)
        (pow_ne_zero 2 (h1uz_ne z hz))).congr_deriv ?_).congr_of_eventuallyEq hev
      have hne := h1uz_ne z hz
      dsimp only [Pi.pow_apply]; field_simp [hne]; ring
    rw [hd2.deriv, (hg_hd z hz).deriv]
    have hne := h1uz_ne z hz
    have hne' : 1 - z * u ≠ 0 := by simpa [mul_comm] using hne
    have hsimp : 1 + z * (2 * u / (1 - u * z) ^ 3) / (1 / (1 - u * z) ^ 2) =
        (1 + u * z) / (1 - u * z) := by
      field_simp [hne, hne']; ring
    rw [hsimp]
    have huz_norm : ‖u * z‖ < 1 := by
      rw [norm_mul]
      calc ‖u‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg z)
        _ < 1 := by simpa using mem_ball_zero_iff.mp hz
    exact cayley_halfPlane_re_pos huz_norm
  refine (Complex.isCloseToConvex_iff.mpr
    ⟨Complex.isNormalizedAnalytic_iff.mpr ⟨hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1⟩, g, hg_conv,
      fun z hz ↦ ?_⟩).isSchlicht
  rw [(hasDerivAt_ozakiLinearExtremal hu hz).deriv, (hg_hd z hz).deriv]
  have h1uz := one_sub_mul_mem_slitPlane hu hz
  have hsq : (1 - u * z) ^ 2 = Complex.exp (2 * Complex.log (1 - u * z)) := by
    rw [show (2 : ℂ) * Complex.log (1 - u * z) =
        Complex.log (1 - u * z) + Complex.log (1 - u * z) by ring,
      Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero h1uz), sq]
  rw [one_div, div_inv_eq_mul, hsq, ← Complex.exp_add]
  have hexp_eq : -((1 + 2 * lam : ℝ) : ℂ) * Complex.log (1 - u * z) + 2 * Complex.log (1 - u * z) =
      ((1 - 2 * lam : ℝ) : ℂ) * Complex.log (1 - u * z) := by
    push_cast; ring
  rw [hexp_eq]
  apply exp_re_pos_of_abs_im_lt_pi_div_two
  have him_eq : (((1 - 2 * lam : ℝ) : ℂ) * Complex.log (1 - u * z)).im =
      (1 - 2 * lam) * (Complex.log (1 - u * z)).im := by
    simp
  have hre_pos : 0 < (1 - u * z).re := by
    have hlt : ‖u * z‖ < 1 := by
      rw [norm_mul]
      calc ‖u‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg z)
        _ < 1 := by simpa using mem_ball_zero_iff.mp hz
    have hre := (Complex.re_le_norm _).trans_lt hlt
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have hlog_lt := abs_log_im_lt_pi_div_two_of_re_pos hre_pos
  have habs_lam : |1 - 2 * lam| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  rw [him_eq, abs_mul]
  calc |1 - 2 * lam| * |(Complex.log (1 - u * z)).im|
      ≤ 1 * |(Complex.log (1 - u * z)).im| :=
        mul_le_mul_of_nonneg_right habs_lam (abs_nonneg _)
    _ < Real.pi / 2 := by simpa using hlog_lt

/-- Exact Taylor coefficients of `ozakiLinearExtremal lam u` at $n = 2, 3, 4$ for $\|u\| \le 1$. -/
theorem ozakiLinearExtremal_taylorCoeff (lam : ℝ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    let f := ozakiLinearExtremal lam u
    taylorCoeff f 2 = u * ((1 + 2 * lam : ℝ) : ℂ) / 2 ∧
    taylorCoeff f 3 = u ^ 2 * ((1 + lam : ℝ) : ℂ) * ((1 + 2 * lam : ℝ) : ℂ) / 3 ∧
    taylorCoeff f 4 = u ^ 3 * ((1 + lam : ℝ) : ℂ) * ((1 + 2 * lam : ℝ) : ℂ) *
      ((3 + 2 * lam : ℝ) : ℂ) / 12 := by
  intro f
  set c : ℂ := ((1 + 2 * lam : ℝ) : ℂ)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := fun z hz ↦
    (hasDerivAt_ozakiLinearExtremal hu hz).differentiableAt.differentiableWithinAt
  have hderiv_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv f z = Complex.exp (-c * Complex.log (1 - u * z)) := fun z hz ↦
    (hasDerivAt_ozakiLinearExtremal hu hz).deriv
  have hf1 : deriv f 0 = 1 := by rw [hderiv_eq 0 (mem_ball_self one_pos)]; simp
  have hode : (fun z ↦ (1 - u * z) * iteratedDeriv 1 (deriv f) z) =ᶠ[𝓝 0]
      fun z ↦ c * u * deriv f z := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    have hev : deriv f =ᶠ[𝓝 z] fun w ↦ Complex.exp (-c * Complex.log (1 - u * w)) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hderiv_eq
    have hd_exp := (((hasDerivAt_one_sub_mul u z).clog
      (one_sub_mul_mem_slitPlane hu hz)).const_mul (-c)).cexp
    rw [iteratedDeriv_one, hev.deriv_eq, hd_exp.deriv, hderiv_eq z hz]
    have h1uz : 1 - u * z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hu hz)
    field_simp [h1uz]
  have hf_an : AnalyticAt ℂ f 0 :=
    analyticAt_of_differentiableOn_ball hf_diff (mem_ball_self one_pos)
  have h1_an : AnalyticAt ℂ (deriv f) 0 := AnalyticAt.deriv hf_an
  have h2_an : AnalyticAt ℂ (iteratedDeriv 1 (deriv f)) 0 := analyticAt_iteratedDeriv h1_an 1
  let lin : ℂ → ℂ := fun z ↦ 1 - u * z
  have hlin_an : AnalyticAt ℂ lin 0 := analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hlin0 : lin 0 = 1 := by simp [lin]
  have hlin1 : iteratedDeriv 1 lin 0 = -u := by
    rw [iteratedDeriv_one]; exact (hasDerivAt_one_sub_mul u 0).deriv
  have hlin2 : iteratedDeriv 2 lin 0 = 0 := by
    have hev : deriv lin =ᶠ[𝓝 0] fun _ ↦ -u :=
      Eventually.of_forall fun z ↦ (hasDerivAt_one_sub_mul u z).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, deriv_const]
  obtain ⟨hm1, hm2, _⟩ := deriv_mul_three_at_zero hlin_an h2_an
  have hdn : ∀ n : ℕ, iteratedDeriv n (iteratedDeriv 1 (deriv f)) 0 = iteratedDeriv (n + 2) f 0 :=
    fun n ↦ by rw [iteratedDeriv_one, ← iteratedDeriv_succ', ← iteratedDeriv_succ']
  have h1_dn : iteratedDeriv 1 (deriv f) 0 = iteratedDeriv 2 f 0 := hdn 0
  have hr1 : iteratedDeriv 1 (fun z ↦ c * u * deriv f z) 0 = c * u * iteratedDeriv 2 f 0 := by
    rw [iteratedDeriv_one, deriv_const_mul_fun (c * u) h1_an, ← iteratedDeriv_one, h1_dn]
  have hr2 : iteratedDeriv 2 (fun z ↦ c * u * deriv f z) 0 = c * u * iteratedDeriv 3 f 0 := by
    rw [iteratedDeriv_const_mul_fun (c * u) h1_an 2, ← iteratedDeriv_succ']
  have heq0 : iteratedDeriv 2 f 0 = c * u := by
    have h := hode.self_of_nhds
    dsimp only at h
    rw [hf1, mul_one, h1_dn] at h
    simpa using h
  have heq1 : -u * iteratedDeriv 2 f 0 + iteratedDeriv 3 f 0 = c * u * iteratedDeriv 2 f 0 := by
    have h := hode.iteratedDeriv_eq (n := 1)
    rw [hm1, hr1, hlin0, hlin1, h1_dn, hdn 1] at h
    simpa using h
  have heq2 : -2 * u * iteratedDeriv 3 f 0 + iteratedDeriv 4 f 0 =
      c * u * iteratedDeriv 3 f 0 := by
    have h := hode.iteratedDeriv_eq (n := 2)
    rw [hm2, hr2, hlin0, hlin1, hlin2, h1_dn, hdn 1, hdn 2] at h
    linear_combination h
  have hf3 : iteratedDeriv 3 f 0 = u ^ 2 * (c + 1) * c := by
    rw [heq0] at heq1; linear_combination heq1
  have hf4 : iteratedDeriv 4 f 0 = u ^ 3 * (c + 2) * (c + 1) * c := by
    rw [hf3] at heq2; linear_combination heq2
  refine ⟨?_, ?_, ?_⟩
  · rw [taylorCoeff_two_eq, heq0]; ring
  · rw [taylorCoeff_three_eq, hf3]; dsimp only [c]; push_cast; ring
  · rw [taylorCoeff_four_eq, hf4]; dsimp only [c]; push_cast; ring

/-- First unit-modulus root $\alpha(a) = \frac{a}{2} + i \frac{\sqrt{4 - a^2}}{2}$ of
$z^2 - a z + 1 = 0$ for $|a| \le 2$. -/
noncomputable def ozakiQuadRootPlus (a : ℝ) : ℂ :=
  ((a / 2 : ℝ) : ℂ) + ((Real.sqrt (4 - a ^ 2) / 2 : ℝ) : ℂ) * Complex.I

/-- Second unit-modulus root $\beta(a) = \frac{a}{2} - i \frac{\sqrt{4 - a^2}}{2}$ of
$z^2 - a z + 1 = 0$ for $|a| \le 2$. -/
noncomputable def ozakiQuadRootMinus (a : ℝ) : ℂ :=
  ((a / 2 : ℝ) : ℂ) - ((Real.sqrt (4 - a ^ 2) / 2 : ℝ) : ℂ) * Complex.I

/-- Sum relation $\alpha(a) + \beta(a) = a$. -/
theorem ozakiQuadRootPlus_add_minus (a : ℝ) :
    ozakiQuadRootPlus a + ozakiQuadRootMinus a = (a : ℂ) := by
  simp only [ozakiQuadRootPlus, ozakiQuadRootMinus]
  push_cast
  ring

/-- Product relation $\alpha(a)\beta(a) = 1$ for $|a| \le 2$. -/
theorem ozakiQuadRootPlus_mul_minus {a : ℝ} (ha : |a| ≤ 2) :
    ozakiQuadRootPlus a * ozakiQuadRootMinus a = 1 := by
  have hnonneg : 0 ≤ 4 - a ^ 2 := by nlinarith [abs_le.mp ha]
  simp only [ozakiQuadRootPlus, ozakiQuadRootMinus]
  have hsq : (((Real.sqrt (4 - a ^ 2) / 2 : ℝ) : ℂ) * Complex.I) ^ 2 =
      -(((4 - a ^ 2) / 4 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, div_pow, Real.sq_sqrt hnonneg]
    push_cast; ring
  calc (((a / 2 : ℝ) : ℂ) + ((Real.sqrt (4 - a ^ 2) / 2 : ℝ) : ℂ) * Complex.I) *
        (((a / 2 : ℝ) : ℂ) - ((Real.sqrt (4 - a ^ 2) / 2 : ℝ) : ℂ) * Complex.I)
      = ((a / 2 : ℝ) : ℂ) ^ 2 - (((Real.sqrt (4 - a ^ 2) / 2 : ℝ) : ℂ) * Complex.I) ^ 2 := by ring
    _ = 1 := by rw [hsq]; push_cast; ring

/-- Unit-modulus property $\|\alpha(a)\| = 1$ for $|a| \le 2$. -/
theorem norm_ozakiQuadRootPlus {a : ℝ} (ha : |a| ≤ 2) :
    ‖ozakiQuadRootPlus a‖ = 1 := by
  have hnonneg : 0 ≤ 4 - a ^ 2 := by nlinarith [abs_le.mp ha]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp only [ozakiQuadRootPlus, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  nlinarith [Real.sq_sqrt hnonneg]

/-- Unit-modulus property $\|\beta(a)\| = 1$ for $|a| \le 2$. -/
theorem norm_ozakiQuadRootMinus {a : ℝ} (ha : |a| ≤ 2) :
    ‖ozakiQuadRootMinus a‖ = 1 := by
  have hnonneg : 0 ≤ 4 - a ^ 2 := by nlinarith [abs_le.mp ha]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp only [ozakiQuadRootMinus, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero, Complex.sub_im,
    Complex.mul_im, zero_sub]
  nlinarith [Real.sq_sqrt hnonneg]

/-- Integrand $(1 - \alpha(a) z)^{-(1/2 + \lambda)} (1 - \beta(a) z)^{-(1/2 + \lambda)}$ for
`ozakiQuadExtremal`. -/
noncomputable def ozakiQuadIntegrand (lam a : ℝ) (z : ℂ) : ℂ :=
  (1 - ozakiQuadRootPlus a * z) ^ (-((1 / 2 + lam : ℝ) : ℂ)) *
    (1 - ozakiQuadRootMinus a * z) ^ (-((1 / 2 + lam : ℝ) : ℂ))

private lemma ozakiQuadIntegrand_eq_exp {lam a : ℝ} (ha : |a| ≤ 2)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ozakiQuadIntegrand lam a z =
      Complex.exp (-((1 / 2 + lam : ℝ) : ℂ) * Complex.log (1 - ozakiQuadRootPlus a * z) -
        ((1 / 2 + lam : ℝ) : ℂ) * Complex.log (1 - ozakiQuadRootMinus a * z)) := by
  have h1 : 1 - ozakiQuadRootPlus a * z ≠ 0 :=
    Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane (norm_ozakiQuadRootPlus ha).le hz)
  have h2 : 1 - ozakiQuadRootMinus a * z ≠ 0 :=
    Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane (norm_ozakiQuadRootMinus ha).le hz)
  simp only [ozakiQuadIntegrand, Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2,
    ← Complex.exp_add]
  congr 1; ring

/-- Holomorphicity of the integrand for `ozakiQuadExtremal` on `Metric.ball 0 1`. -/
lemma differentiableOn_ozakiQuadIntegrand (lam : ℝ) {a : ℝ} (ha : |a| ≤ 2) :
    DifferentiableOn ℂ (ozakiQuadIntegrand lam a) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hα := one_sub_mul_mem_slitPlane (norm_ozakiQuadRootPlus ha).le hz
  have hβ := one_sub_mul_mem_slitPlane (norm_ozakiQuadRootMinus ha).le hz
  exact (((hasDerivAt_one_sub_mul (ozakiQuadRootPlus a) z).cpow_const hα).mul
    ((hasDerivAt_one_sub_mul (ozakiQuadRootMinus a) z).cpow_const
      hβ)).differentiableAt.differentiableWithinAt

/-- One-dimensional quadratic extremal family for $\mathcal{F}_O(\lambda)$, defined for
$|a| \le 2$ as the primitive on $\mathbb{U}$ vanishing at $0$ of
$z \mapsto (1 - \alpha(a) z)^{-(1/2 + \lambda)} (1 - \beta(a) z)^{-(1/2 + \lambda)}$
(and `id` for $|a| > 2$). -/
noncomputable def ozakiQuadExtremal (lam a : ℝ) : ℂ → ℂ :=
  if ha : |a| ≤ 2 then
    let H := Classical.choose (DifferentiableOn.isExactOn_ball
      (differentiableOn_ozakiQuadIntegrand lam ha))
    fun z ↦ H z - H 0
  else id

/-- `ozakiQuadExtremal lam a` vanishes at the origin. -/
@[simp]
theorem ozakiQuadExtremal_zero (lam a : ℝ) : ozakiQuadExtremal lam a 0 = 0 := by
  dsimp only [ozakiQuadExtremal]
  split_ifs with ha <;> simp

/-- Derivative of `ozakiQuadExtremal lam a` on `Metric.ball 0 1` for `|a| ≤ 2`. -/
theorem hasDerivAt_ozakiQuadExtremal {lam a : ℝ} (ha : |a| ≤ 2)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (ozakiQuadExtremal lam a)
      ((1 - ozakiQuadRootPlus a * z) ^ (-((1 / 2 + lam : ℝ) : ℂ)) *
        (1 - ozakiQuadRootMinus a * z) ^ (-((1 / 2 + lam : ℝ) : ℂ))) z := by
  have hdef : ozakiQuadExtremal lam a = fun w ↦
      Classical.choose (DifferentiableOn.isExactOn_ball
        (differentiableOn_ozakiQuadIntegrand lam ha)) w -
      Classical.choose (DifferentiableOn.isExactOn_ball
        (differentiableOn_ozakiQuadIntegrand lam ha)) 0 := by
    simp only [ozakiQuadExtremal, ha, ↓reduceDIte]
  rw [hdef]
  exact (Classical.choose_spec (DifferentiableOn.isExactOn_ball
    (differentiableOn_ozakiQuadIntegrand lam ha)) z hz).sub_const _

private lemma ozakiQuadExtremal_second_deriv {lam a : ℝ} (ha : |a| ≤ 2)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDeriv 2 (ozakiQuadExtremal lam a) z =
      deriv (ozakiQuadExtremal lam a) z * ((1 / 2 + lam : ℝ) : ℂ) *
        (ozakiQuadRootPlus a / (1 - ozakiQuadRootPlus a * z) +
          ozakiQuadRootMinus a / (1 - ozakiQuadRootMinus a * z)) := by
  set f := ozakiQuadExtremal lam a
  set s : ℂ := ((1 / 2 + lam : ℝ) : ℂ)
  have hderiv_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv f w =
      Complex.exp (-s * Complex.log (1 - ozakiQuadRootPlus a * w) -
        s * Complex.log (1 - ozakiQuadRootMinus a * w)) := fun w hw ↦ by
    rw [(hasDerivAt_ozakiQuadExtremal ha hw).deriv]
    exact ozakiQuadIntegrand_eq_exp ha hw
  have hev : deriv f =ᶠ[𝓝 z] fun w ↦
      Complex.exp (-s * Complex.log (1 - ozakiQuadRootPlus a * w) -
        s * Complex.log (1 - ozakiQuadRootMinus a * w)) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hderiv_eq
  have hα := one_sub_mul_mem_slitPlane (norm_ozakiQuadRootPlus ha).le hz
  have hβ := one_sub_mul_mem_slitPlane (norm_ozakiQuadRootMinus ha).le hz
  have hd_exp : HasDerivAt
      (fun w ↦ Complex.exp (-s * Complex.log (1 - ozakiQuadRootPlus a * w) -
        s * Complex.log (1 - ozakiQuadRootMinus a * w)))
      (Complex.exp (-s * Complex.log (1 - ozakiQuadRootPlus a * z) -
        s * Complex.log (1 - ozakiQuadRootMinus a * z)) *
        (-s * (-ozakiQuadRootPlus a / (1 - ozakiQuadRootPlus a * z)) -
          s * (-ozakiQuadRootMinus a / (1 - ozakiQuadRootMinus a * z)))) z :=
    ((((hasDerivAt_one_sub_mul (ozakiQuadRootPlus a) z).clog hα).const_mul (-s)).sub
      (((hasDerivAt_one_sub_mul (ozakiQuadRootMinus a) z).clog hβ).const_mul s)).cexp
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd_exp.deriv, hderiv_eq z hz]
  ring

/-- For $1/2 \le \lambda \le 1$ and $|a| \le 2$, `ozakiQuadExtremal lam a` belongs to
`IsOzakiCloseToConvex lam`. -/
theorem ozakiQuadExtremal_isOzakiCloseToConvex {lam a : ℝ} (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 1)
    (ha : |a| ≤ 2) :
    IsOzakiCloseToConvex lam (ozakiQuadExtremal lam a) := by
  set f := ozakiQuadExtremal lam a
  set s : ℂ := ((1 / 2 + lam : ℝ) : ℂ)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := fun z hz ↦
    (hasDerivAt_ozakiQuadExtremal ha hz).differentiableAt.differentiableWithinAt
  have hderiv_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z =
      Complex.exp (-s * Complex.log (1 - ozakiQuadRootPlus a * z) -
        s * Complex.log (1 - ozakiQuadRootMinus a * z)) := fun z hz ↦ by
    rw [(hasDerivAt_ozakiQuadExtremal ha hz).deriv]; exact ozakiQuadIntegrand_eq_exp ha hz
  refine ⟨hlam1, hlam2, hf_diff, ozakiQuadExtremal_zero lam a, ?_, ?_, ?_⟩
  · rw [hderiv_eq 0 (mem_ball_self one_pos)]; simp
  · intro z hz; rw [hderiv_eq z hz]; exact Complex.exp_ne_zero _
  · intro z hz
    have hdz : deriv f z ≠ 0 := by rw [hderiv_eq z hz]; exact Complex.exp_ne_zero _
    have hα_norm : ‖ozakiQuadRootPlus a * z‖ < 1 := by
      rw [norm_mul, norm_ozakiQuadRootPlus ha, one_mul]; exact mem_ball_zero_iff.mp hz
    have hβ_norm : ‖ozakiQuadRootMinus a * z‖ < 1 := by
      rw [norm_mul, norm_ozakiQuadRootMinus ha, one_mul]; exact mem_ball_zero_iff.mp hz
    have h1α : 1 - ozakiQuadRootPlus a * z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hα_norm).ne_zero
    have h1β : 1 - ozakiQuadRootMinus a * z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hβ_norm).ne_zero
    have h1α' : 1 - z * ozakiQuadRootPlus a ≠ 0 := by simpa [mul_comm] using h1α
    have h1β' : 1 - z * ozakiQuadRootMinus a ≠ 0 := by simpa [mul_comm] using h1β
    have hrel : 1 + z * iteratedDeriv 2 f z / deriv f z =
        ((1 / 4 + lam / 2 : ℝ) : ℂ) *
          ((1 + ozakiQuadRootPlus a * z) / (1 - ozakiQuadRootPlus a * z)) +
        ((1 / 4 + lam / 2 : ℝ) : ℂ) *
          ((1 + ozakiQuadRootMinus a * z) / (1 - ozakiQuadRootMinus a * z)) +
        ((1 / 2 - lam : ℝ) : ℂ) := by
      rw [ozakiQuadExtremal_second_deriv ha hz]
      have hdiv : z * (deriv f z * ((1 / 2 + lam : ℝ) : ℂ) *
          (ozakiQuadRootPlus a / (1 - ozakiQuadRootPlus a * z) +
            ozakiQuadRootMinus a / (1 - ozakiQuadRootMinus a * z))) / deriv f z =
          z * ((1 / 2 + lam : ℝ) : ℂ) *
            (ozakiQuadRootPlus a / (1 - ozakiQuadRootPlus a * z) +
              ozakiQuadRootMinus a / (1 - ozakiQuadRootMinus a * z)) := by
        rw [show z * (deriv f z * ((1 / 2 + lam : ℝ) : ℂ) *
            (ozakiQuadRootPlus a / (1 - ozakiQuadRootPlus a * z) +
              ozakiQuadRootMinus a / (1 - ozakiQuadRootMinus a * z))) =
          (z * ((1 / 2 + lam : ℝ) : ℂ) *
            (ozakiQuadRootPlus a / (1 - ozakiQuadRootPlus a * z) +
              ozakiQuadRootMinus a / (1 - ozakiQuadRootMinus a * z))) * deriv f z by ring,
          mul_div_cancel_right₀ _ hdz]
      rw [hdiv]
      push_cast
      field_simp [h1α, h1β, h1α', h1β']
      ring
    rw [hrel]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hpos1 := cayley_halfPlane_re_pos hα_norm
    have hpos2 := cayley_halfPlane_re_pos hβ_norm
    have hc_pos : (0 : ℝ) < 1 / 4 + lam / 2 := by linarith
    nlinarith

/-- For $1/2 \le \lambda \le 1$ and $|a| \le 2$, `ozakiQuadExtremal lam a` is univalent on
$\mathbb{U}$ (`Complex.IsSchlicht`). -/
theorem ozakiQuadExtremal_isSchlicht {lam a : ℝ} (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 1)
    (ha : |a| ≤ 2) :
    Complex.IsSchlicht (ozakiQuadExtremal lam a) := by
  have hf := ozakiQuadExtremal_isOzakiCloseToConvex hlam1 hlam2 ha
  set g := ozakiQuadExtremal (1 / 2) a
  have hg := ozakiQuadExtremal_isOzakiCloseToConvex le_rfl (by norm_num) ha
  have hg_conv : Complex.IsConvexAnalytic g := by
    rw [Complex.isConvexAnalytic_iff]
    refine ⟨Complex.isNormalizedAnalytic_iff.mpr ⟨hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1⟩,
      hg.2.2.2.2.2.1, fun z hz ↦ ?_⟩
    have hre := hg.2.2.2.2.2.2 z hz
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hre
    linarith
  refine (Complex.isCloseToConvex_iff.mpr
    ⟨Complex.isNormalizedAnalytic_iff.mpr ⟨hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1⟩, g, hg_conv,
      fun z hz ↦ ?_⟩).isSchlicht
  have h1 := ozakiQuadIntegrand_eq_exp (lam := lam) ha hz
  have h2 := ozakiQuadIntegrand_eq_exp (lam := 1 / 2) ha hz
  dsimp only [ozakiQuadIntegrand] at h1 h2
  rw [(hasDerivAt_ozakiQuadExtremal ha hz).deriv, (hasDerivAt_ozakiQuadExtremal ha hz).deriv,
    h1, h2, ← Complex.exp_sub]
  have hexp_eq :
      (-((1 / 2 + lam : ℝ) : ℂ) * Complex.log (1 - ozakiQuadRootPlus a * z) -
        ((1 / 2 + lam : ℝ) : ℂ) * Complex.log (1 - ozakiQuadRootMinus a * z)) -
      (-((1 / 2 + (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.log (1 - ozakiQuadRootPlus a * z) -
        ((1 / 2 + (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.log (1 - ozakiQuadRootMinus a * z)) =
      ((1 / 2 - lam : ℝ) : ℂ) *
        (Complex.log (1 - ozakiQuadRootPlus a * z) +
          Complex.log (1 - ozakiQuadRootMinus a * z)) := by
    push_cast; ring
  rw [hexp_eq]
  apply exp_re_pos_of_abs_im_lt_pi_div_two
  have him_eq : (((1 / 2 - lam : ℝ) : ℂ) *
      (Complex.log (1 - ozakiQuadRootPlus a * z) +
        Complex.log (1 - ozakiQuadRootMinus a * z))).im =
      (1 / 2 - lam) * ((Complex.log (1 - ozakiQuadRootPlus a * z)).im +
        (Complex.log (1 - ozakiQuadRootMinus a * z)).im) := by
    simp
  have hre1 : 0 < (1 - ozakiQuadRootPlus a * z).re := by
    have hlt : ‖ozakiQuadRootPlus a * z‖ < 1 := by
      rw [norm_mul, norm_ozakiQuadRootPlus ha, one_mul]; exact mem_ball_zero_iff.mp hz
    have hre := (Complex.re_le_norm _).trans_lt hlt
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have hre2 : 0 < (1 - ozakiQuadRootMinus a * z).re := by
    have hlt : ‖ozakiQuadRootMinus a * z‖ < 1 := by
      rw [norm_mul, norm_ozakiQuadRootMinus ha, one_mul]; exact mem_ball_zero_iff.mp hz
    have hre := (Complex.re_le_norm _).trans_lt hlt
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have hlog1 := abs_log_im_lt_pi_div_two_of_re_pos hre1
  have hlog2 := abs_log_im_lt_pi_div_two_of_re_pos hre2
  have habs_lam : |1 / 2 - lam| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  rw [him_eq, abs_mul]
  calc |1 / 2 - lam| * |(Complex.log (1 - ozakiQuadRootPlus a * z)).im +
          (Complex.log (1 - ozakiQuadRootMinus a * z)).im|
      ≤ (1 / 2) * (|(Complex.log (1 - ozakiQuadRootPlus a * z)).im| +
          |(Complex.log (1 - ozakiQuadRootMinus a * z)).im|) :=
        mul_le_mul habs_lam (abs_add_le _ _) (abs_nonneg _) (by norm_num)
    _ < (1 / 2) * (Real.pi / 2 + Real.pi / 2) := by linarith
    _ = Real.pi / 2 := by ring

/-- Exact Taylor coefficients of `ozakiQuadExtremal lam a` at $n = 2, 3, 4$ for $|a| \le 2$. -/
theorem ozakiQuadExtremal_taylorCoeff (lam : ℝ) {a : ℝ} (ha : |a| ≤ 2) :
    let f := ozakiQuadExtremal lam a
    taylorCoeff f 2 = ((1 + 2 * lam : ℝ) : ℂ) * (a : ℂ) / 4 ∧
    taylorCoeff f 3 = ((1 + 2 * lam : ℝ) : ℂ) *
      (((3 + 2 * lam : ℝ) : ℂ) * (a : ℂ) ^ 2 - 4) / 24 ∧
    taylorCoeff f 4 = ((1 + 2 * lam : ℝ) : ℂ) * (a : ℂ) *
      (((3 + 2 * lam : ℝ) : ℂ) * ((5 + 2 * lam : ℝ) : ℂ) * (a : ℂ) ^ 2 -
        12 * ((3 + 2 * lam : ℝ) : ℂ)) / 192 := by
  intro f
  set s : ℂ := ((1 / 2 + lam : ℝ) : ℂ)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := fun z hz ↦
    (hasDerivAt_ozakiQuadExtremal ha hz).differentiableAt.differentiableWithinAt
  have hf1 : deriv f 0 = 1 := by
    rw [(hasDerivAt_ozakiQuadExtremal ha (mem_ball_self one_pos)).deriv]; simp
  have hsum := ozakiQuadRootPlus_add_minus a
  have hprod := ozakiQuadRootPlus_mul_minus ha
  have hode : (fun z ↦ (1 - (a : ℂ) * z + z ^ 2) * iteratedDeriv 1 (deriv f) z) =ᶠ[𝓝 0]
      fun z ↦ s * ((a : ℂ) - 2 * z) * deriv f z := by
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    have hα_norm : ‖ozakiQuadRootPlus a * z‖ < 1 := by
      rw [norm_mul, norm_ozakiQuadRootPlus ha, one_mul]; exact mem_ball_zero_iff.mp hz
    have hβ_norm : ‖ozakiQuadRootMinus a * z‖ < 1 := by
      rw [norm_mul, norm_ozakiQuadRootMinus ha, one_mul]; exact mem_ball_zero_iff.mp hz
    have h1α : 1 - ozakiQuadRootPlus a * z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hα_norm).ne_zero
    have h1β : 1 - ozakiQuadRootMinus a * z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hβ_norm).ne_zero
    have h1α' : 1 - z * ozakiQuadRootPlus a ≠ 0 := by simpa [mul_comm] using h1α
    have h1β' : 1 - z * ozakiQuadRootMinus a ≠ 0 := by simpa [mul_comm] using h1β
    have hquad : 1 - (a : ℂ) * z + z ^ 2 =
        (1 - ozakiQuadRootPlus a * z) * (1 - ozakiQuadRootMinus a * z) := by
      calc 1 - (a : ℂ) * z + z ^ 2
          = 1 - (ozakiQuadRootPlus a + ozakiQuadRootMinus a) * z +
              (ozakiQuadRootPlus a * ozakiQuadRootMinus a) * z ^ 2 := by
            rw [hsum, hprod, one_mul]
        _ = (1 - ozakiQuadRootPlus a * z) * (1 - ozakiQuadRootMinus a * z) := by ring
    have hd2 := ozakiQuadExtremal_second_deriv (lam := lam) ha hz
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hd2
    dsimp only [f]
    rw [iteratedDeriv_one, hd2, hquad]
    dsimp only [s]
    field_simp [h1α, h1β, h1α', h1β']
    linear_combination
      (deriv (ozakiQuadExtremal lam a) z * (((1 + 2 * lam) / 2 : ℝ) : ℂ)) *
        (hsum - 2 * z * hprod)
  have hf_an : AnalyticAt ℂ f 0 :=
    analyticAt_of_differentiableOn_ball hf_diff (mem_ball_self one_pos)
  have h1_an : AnalyticAt ℂ (deriv f) 0 := AnalyticAt.deriv hf_an
  have h2_an : AnalyticAt ℂ (iteratedDeriv 1 (deriv f)) 0 := analyticAt_iteratedDeriv h1_an 1
  let q : ℂ → ℂ := fun z ↦ 1 - (a : ℂ) * z + z ^ 2
  let r : ℂ → ℂ := fun z ↦ s * ((a : ℂ) - 2 * z)
  have hq_an : AnalyticAt ℂ q 0 :=
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).add (analyticAt_id.pow 2)
  have hr_an : AnalyticAt ℂ r 0 :=
    analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
  have hq0 : q 0 = 1 := by simp [q]
  have hq_hd : ∀ z : ℂ, HasDerivAt q (-(a : ℂ) + 2 * z) z := fun z ↦
    ((hasDerivAt_one_sub_mul (a : ℂ) z).add ((hasDerivAt_id z).pow 2)).congr_deriv (by simp)
  have hq1 : iteratedDeriv 1 q 0 = -(a : ℂ) := by
    rw [iteratedDeriv_one, (hq_hd 0).deriv]; ring
  have hq2 : iteratedDeriv 2 q 0 = 2 := by
    have hev : deriv q =ᶠ[𝓝 0] fun z ↦ -(a : ℂ) + 2 * z :=
      Eventually.of_forall fun z ↦ (hq_hd z).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    exact (((hasDerivAt_const (0 : ℂ) (-(a : ℂ))).add
      ((hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ))).congr_deriv (by simp)).deriv
  have hr0 : r 0 = s * (a : ℂ) := by simp [r]
  have hr_hd : ∀ z : ℂ, HasDerivAt r (-2 * s) z := fun z ↦
    (((hasDerivAt_const z (a : ℂ)).sub
      ((hasDerivAt_id z).const_mul (2 : ℂ))).const_mul s).congr_deriv (by simp; ring)
  have hr1 : iteratedDeriv 1 r 0 = -2 * s := by
    rw [iteratedDeriv_one, (hr_hd 0).deriv]
  have hr2 : iteratedDeriv 2 r 0 = 0 := by
    have hev : deriv r =ᶠ[𝓝 0] fun _ ↦ -2 * s := Eventually.of_forall fun z ↦ (hr_hd z).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, deriv_const]
  obtain ⟨hl1, hl2, _⟩ := deriv_mul_three_at_zero hq_an h2_an
  obtain ⟨hr_d1, hr_d2, _⟩ := deriv_mul_three_at_zero hr_an h1_an
  have hdn : ∀ n : ℕ, iteratedDeriv n (iteratedDeriv 1 (deriv f)) 0 = iteratedDeriv (n + 2) f 0 :=
    fun n ↦ by rw [iteratedDeriv_one, ← iteratedDeriv_succ', ← iteratedDeriv_succ']
  have h1_dn : iteratedDeriv 1 (deriv f) 0 = iteratedDeriv 2 f 0 := hdn 0
  have h2_dn : iteratedDeriv 2 (deriv f) 0 = iteratedDeriv 3 f 0 :=
    congrFun (iteratedDeriv_succ' (f := f) (n := 2)).symm 0
  have heq0 : iteratedDeriv 2 f 0 = s * (a : ℂ) := by
    have h := hode.self_of_nhds
    dsimp only at h
    rw [hf1, mul_one, h1_dn] at h
    simpa using h
  have heq1 : -(a : ℂ) * iteratedDeriv 2 f 0 + iteratedDeriv 3 f 0 =
      -2 * s + s * (a : ℂ) * iteratedDeriv 2 f 0 := by
    have h := hode.iteratedDeriv_eq (n := 1)
    rw [hl1, hr_d1, hq0, hq1, hr0, hr1, hf1, h1_dn, hdn 1] at h
    linear_combination h
  have heq2 : 2 * iteratedDeriv 2 f 0 - 2 * (a : ℂ) * iteratedDeriv 3 f 0 + iteratedDeriv 4 f 0 =
      -4 * s * iteratedDeriv 2 f 0 + s * (a : ℂ) * iteratedDeriv 3 f 0 := by
    have h := hode.iteratedDeriv_eq (n := 2)
    rw [hl2, hr_d2, hq0, hq1, hq2, hr0, hr1, hr2, hf1, h1_dn, hdn 1, hdn 2, h2_dn] at h
    linear_combination h
  have hf3 : iteratedDeriv 3 f 0 = s * ((s + 1) * (a : ℂ) ^ 2 - 2) := by
    rw [heq0] at heq1; linear_combination heq1
  have hf4 : iteratedDeriv 4 f 0 =
      s * (a : ℂ) * ((s + 1) * (s + 2) * (a : ℂ) ^ 2 - 6 * (s + 1)) := by
    rw [heq0, hf3] at heq2; linear_combination heq2
  refine ⟨?_, ?_, ?_⟩
  · rw [taylorCoeff_two_eq, heq0]; dsimp only [s]; push_cast; ring
  · rw [taylorCoeff_three_eq, hf3]; dsimp only [s]; push_cast; ring
  · rw [taylorCoeff_four_eq, hf4]; dsimp only [s]; push_cast; ring

end ExtremalFamilies

end Papers.arxiv_2607_12511
