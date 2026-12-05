module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Reis, Zhao Song, "Three Standard
   Deviations Suffice While One Does Not", arXiv:2609.34471 (v1),
   https://arxiv.org/abs/2609.34471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Scalar Potential Functions and Inequalities

Formalization of the scalar potential functions $\phi$, $\psi$, the threshold constant
$c = \sqrt{3\mathrm{arsinh}(10)}$, and the scalar calculus estimates from Section 3.1 and
Appendix C of Victor Reis and Zhao Song, *Three Standard Deviations Suffice While One Does Not*
(`arXiv:2609.34471v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_34471.phi`, `Papers.arxiv_2609_34471.psi`,
  `Papers.arxiv_2609_34471.phiThreshold`, `Papers.arxiv_2609_34471.phiThreshold_pos`,
  `Papers.arxiv_2609_34471.phiThreshold_lt_three`.
- `Papers.arxiv_2609_34471.hasDerivAt_phi`, `Papers.arxiv_2609_34471.deriv_phi_eq`,
  `Papers.arxiv_2609_34471.hasDerivAt_deriv_phi`, `Papers.arxiv_2609_34471.deriv2_phi_eq`,
  `Papers.arxiv_2609_34471.psi_eq`, `Papers.arxiv_2609_34471.continuousOn_phi_Ioi`,
  `Papers.arxiv_2609_34471.continuousOn_deriv_phi_Ioi`,
  `Papers.arxiv_2609_34471.continuousOn_deriv2_phi_Ioi`,
  `Papers.arxiv_2609_34471.continuousOn_psi_Ioi`.
- `Papers.arxiv_2609_34471.phi_pos`, `Papers.arxiv_2609_34471.deriv_phi_neg`,
  `Papers.arxiv_2609_34471.deriv2_phi_pos`, `Papers.arxiv_2609_34471.phi_threshold_eq_half`,
  `Papers.arxiv_2609_34471.tendsto_phi_nhdsGT_zero`, `Papers.arxiv_2609_34471.psi_pos`,
  `Papers.arxiv_2609_34471.one_sub_phi_div_four_mul_deriv2_le`,
  `Papers.arxiv_2609_34471.min_deriv2_phi_le`,
  `Papers.arxiv_2609_34471.strictMonoOn_inv_mul_phi_div_sqrt`.

## Source correspondence

- `zhao_victor_spencer_single.tex` (`arXiv:2609.34471v1`):
  - Section 3.1, Eq. (`\label{eq:sinh_profiles}`, lines 315–323): `phi`, `phi_def`,
    `phiThreshold`, `phiThreshold_def`, `phiThreshold_lt_three`.
  - Section 3.1 (`\label{sec:sinh_scalar_input}`, lines 605–608): `psi`, `psi_def`.
  - Section 3.1 (`\label{lem:sinh_scalar}`, lines 613–622) and Appendix C
    (`\label{sec:sinh_scalar_reductions}`, lines 1154–1211):
    - Part (a): `phi_pos`, `deriv_phi_neg`, `deriv2_phi_pos`, `phi_threshold_eq_half`,
      `tendsto_phi_nhdsGT_zero`.
    - Part (b): `psi_pos`.
    - Part (c) & Eq. (`\label{eq:sinh_comparison}`, line 1182):
      `one_sub_phi_div_four_mul_deriv2_le`, `min_deriv2_phi_le`.
    - Part (d) & Eq. (`\label{eq:sinh_scale_monotonicity}`, line 1208):
      `strictMonoOn_inv_mul_phi_div_sqrt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_34471

/-! ### Definitions and threshold bounds -/

/-- The scalar barrier potential $\phi(t) = 5 / \sinh(t^2 / 3)$ for positive arguments. -/
noncomputable def phi (t : ℝ) : ℝ :=
  5 / Real.sinh (t ^ 2 / 3)

/-- Definitional unfolding of `phi`. -/
lemma phi_def (t : ℝ) : phi t = 5 / Real.sinh (t ^ 2 / 3) :=
  rfl

/-- The auxiliary scalar potential $\psi(t) = -t \phi'(t) - 2 \phi(t)$. -/
noncomputable def psi (t : ℝ) : ℝ :=
  -t * deriv phi t - 2 * phi t

/-- Definitional unfolding of `psi`. -/
lemma psi_def (t : ℝ) : psi t = -t * deriv phi t - 2 * phi t :=
  rfl

/-- The threshold argument $c = \sqrt{3 \mathrm{arsinh}(10)}$ where $\phi(c) = 1/2$. -/
noncomputable def phiThreshold : ℝ :=
  Real.sqrt (3 * Real.arsinh 10)

/-- Definitional unfolding of `phiThreshold`. -/
lemma phiThreshold_def : phiThreshold = Real.sqrt (3 * Real.arsinh 10) :=
  rfl

/-- Positivity of the threshold argument `phiThreshold`. -/
theorem phiThreshold_pos : 0 < phiThreshold := by
  rw [phiThreshold_def]
  have h10 : 0 < Real.arsinh 10 := Real.arsinh_pos_iff.mpr (by norm_num)
  exact Real.sqrt_pos.mpr (by positivity)

/-- The threshold argument `phiThreshold` is strictly less than `3`. -/
theorem phiThreshold_lt_three : phiThreshold < 3 := by
  rw [phiThreshold_def, Real.sqrt_lt' (by norm_num)]
  have hsqrt : Real.sqrt (1 + 10 ^ 2) < 10.05 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hexp_arsinh : Real.exp (Real.arsinh 10) < (2.7182818283 : ℝ) ^ 3 := by
    rw [Real.exp_arsinh 10]
    linarith [show (20.05 : ℝ) < (2.7182818283 : ℝ) ^ 3 by norm_num]
  have hexp3 : (2.7182818283 : ℝ) ^ 3 < Real.exp 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  have harsinh_lt : Real.arsinh 10 < 3 :=
    Real.exp_lt_exp.mp (hexp_arsinh.trans hexp3)
  linarith

/-! ### Derivatives and continuity on `(0, ∞)` -/

private noncomputable def phiDeriv (t : ℝ) : ℝ :=
  -(10 * t * Real.cosh (t ^ 2 / 3)) / (3 * Real.sinh (t ^ 2 / 3) ^ 2)

private noncomputable def phiDeriv2 (t : ℝ) : ℝ :=
  10 * (2 * (t ^ 2 / 3) * (Real.sinh (t ^ 2 / 3) ^ 2 + 2) -
    Real.sinh (t ^ 2 / 3) * Real.cosh (t ^ 2 / 3)) / (3 * Real.sinh (t ^ 2 / 3) ^ 3)

private lemma hasDerivAt_sq_div_three (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 / 3) (2 * t / 3) t := by
  convert (hasDerivAt_pow 2 t).div_const 3 using 1
  simp

/-- Closed-form derivative of `phi` at any positive real argument. -/
theorem hasDerivAt_phi {t : ℝ} (ht : 0 < t) :
    HasDerivAt phi (-(10 * t * Real.cosh (t ^ 2 / 3)) / (3 * Real.sinh (t ^ 2 / 3) ^ 2)) t := by
  have hu : 0 < t ^ 2 / 3 := by positivity
  have hsinh_ne : Real.sinh (t ^ 2 / 3) ≠ 0 := (Real.sinh_pos_iff.mpr hu).ne'
  have hs : HasDerivAt (fun x : ℝ ↦ Real.sinh (x ^ 2 / 3))
      (Real.cosh (t ^ 2 / 3) * (2 * t / 3)) t :=
    (hasDerivAt_sq_div_three t).sinh
  have hphi : HasDerivAt phi
      ((0 * Real.sinh (t ^ 2 / 3) - 5 * (Real.cosh (t ^ 2 / 3) * (2 * t / 3))) /
        Real.sinh (t ^ 2 / 3) ^ 2) t :=
    (hasDerivAt_const t 5).fun_div hs hsinh_ne
  convert hphi using 1
  field_simp
  ring

/-- Formula for `deriv phi t` at any positive real argument `t`. -/
theorem deriv_phi_eq {t : ℝ} (ht : 0 < t) :
    deriv phi t = -(10 * t * Real.cosh (t ^ 2 / 3)) / (3 * Real.sinh (t ^ 2 / 3) ^ 2) :=
  (hasDerivAt_phi ht).deriv

private lemma hasDerivAt_phiDeriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt phiDeriv
      (10 * (2 * (t ^ 2 / 3) * (Real.sinh (t ^ 2 / 3) ^ 2 + 2) -
        Real.sinh (t ^ 2 / 3) * Real.cosh (t ^ 2 / 3)) / (3 * Real.sinh (t ^ 2 / 3) ^ 3)) t := by
  have hu : 0 < t ^ 2 / 3 := by positivity
  have hsinh_pos : 0 < Real.sinh (t ^ 2 / 3) := Real.sinh_pos_iff.mpr hu
  have ht2 := hasDerivAt_sq_div_three t
  have hsinh : HasDerivAt (fun x : ℝ ↦ Real.sinh (x ^ 2 / 3))
      (Real.cosh (t ^ 2 / 3) * (2 * t / 3)) t :=
    ht2.sinh
  have hcosh : HasDerivAt (fun x : ℝ ↦ Real.cosh (x ^ 2 / 3))
      (Real.sinh (t ^ 2 / 3) * (2 * t / 3)) t :=
    ht2.cosh
  have hnum : HasDerivAt (fun x : ℝ ↦ -(10 * x * Real.cosh (x ^ 2 / 3)))
      (-(10 * 1 * Real.cosh (t ^ 2 / 3) +
        10 * t * (Real.sinh (t ^ 2 / 3) * (2 * t / 3)))) t :=
    (((hasDerivAt_id' t).const_mul 10).fun_mul hcosh).fun_neg
  have hden : HasDerivAt (fun x : ℝ ↦ 3 * Real.sinh (x ^ 2 / 3) ^ 2)
      (3 * ((2 : ℕ) * Real.sinh (t ^ 2 / 3) ^ (2 - 1) *
        (Real.cosh (t ^ 2 / 3) * (2 * t / 3)))) t :=
    (hsinh.pow 2).const_mul 3
  have hden_ne : 3 * Real.sinh (t ^ 2 / 3) ^ 2 ≠ 0 := by positivity
  have hdiv : HasDerivAt phiDeriv _ t := hnum.fun_div hden hden_ne
  convert hdiv using 1
  have hch : Real.cosh (t ^ 2 / 3) ^ 2 = Real.sinh (t ^ 2 / 3) ^ 2 + 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (t ^ 2 / 3)]
  field_simp
  rw [hch]
  ring

/-- Closed-form second derivative of `phi` at any positive real argument. -/
theorem hasDerivAt_deriv_phi {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv phi)
      (10 * (2 * (t ^ 2 / 3) * (Real.sinh (t ^ 2 / 3) ^ 2 + 2) -
        Real.sinh (t ^ 2 / 3) * Real.cosh (t ^ 2 / 3)) / (3 * Real.sinh (t ^ 2 / 3) ^ 3)) t := by
  refine (hasDerivAt_phiDeriv ht).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with x hx
  exact deriv_phi_eq hx

/-- Formula for `deriv (deriv phi) t` at any positive real argument `t`. -/
theorem deriv2_phi_eq {t : ℝ} (ht : 0 < t) :
    deriv (deriv phi) t =
      10 * (2 * (t ^ 2 / 3) * (Real.sinh (t ^ 2 / 3) ^ 2 + 2) -
        Real.sinh (t ^ 2 / 3) * Real.cosh (t ^ 2 / 3)) / (3 * Real.sinh (t ^ 2 / 3) ^ 3) :=
  (hasDerivAt_deriv_phi ht).deriv

/-- Closed-form expression for `psi t` at any positive real argument `t`. -/
theorem psi_eq {t : ℝ} (ht : 0 < t) :
    psi t = 10 * ((t ^ 2 / 3) * Real.cosh (t ^ 2 / 3) - Real.sinh (t ^ 2 / 3)) /
      Real.sinh (t ^ 2 / 3) ^ 2 := by
  rw [psi_def, deriv_phi_eq ht, phi_def]
  have hsinh_ne : Real.sinh (t ^ 2 / 3) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (by positivity)).ne'
  field_simp
  ring

/-- `phi` is continuous on `(0, ∞)`. -/
theorem continuousOn_phi_Ioi : ContinuousOn phi (Set.Ioi 0) :=
  fun _ ht ↦ (hasDerivAt_phi ht).continuousAt.continuousWithinAt

/-- `deriv phi` is continuous on `(0, ∞)`. -/
theorem continuousOn_deriv_phi_Ioi : ContinuousOn (deriv phi) (Set.Ioi 0) :=
  fun _ ht ↦ (hasDerivAt_deriv_phi ht).continuousAt.continuousWithinAt

/-- `deriv (deriv phi)` is continuous on `(0, ∞)`. -/
theorem continuousOn_deriv2_phi_Ioi : ContinuousOn (deriv (deriv phi)) (Set.Ioi 0) := by
  have hcont : ContinuousOn phiDeriv2 (Set.Ioi 0) := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    have hsinh_pos : 0 < Real.sinh (t ^ 2 / 3) :=
      Real.sinh_pos_iff.mpr (by positivity)
    have hden_ne : 3 * Real.sinh (t ^ 2 / 3) ^ 3 ≠ 0 := by positivity
    exact (by unfold phiDeriv2; fun_prop (disch := exact hden_ne) :
      ContinuousAt phiDeriv2 t).continuousWithinAt
  exact hcont.congr fun t ht ↦ deriv2_phi_eq ht

/-- `psi` is continuous on `(0, ∞)`. -/
theorem continuousOn_psi_Ioi : ContinuousOn psi (Set.Ioi 0) := by
  rw [show psi = fun t ↦ -t * deriv phi t - 2 * phi t from funext psi_def]
  exact (continuousOn_id.neg.mul continuousOn_deriv_phi_Ioi).sub
    (continuousOn_const.mul continuousOn_phi_Ioi)

/-! ### Scalar inequalities -/

private lemma mul_cosh_sub_sinh_pos {u : ℝ} (hu : 0 < u) :
    0 < u * Real.cosh u - Real.sinh u := by
  let g : ℝ → ℝ := fun x ↦ x * Real.cosh x - Real.sinh x
  have hg_cont : ContinuousOn g (Set.Ici 0) := by fun_prop
  have hg_deriv : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv g x := by
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hd : HasDerivAt g (x * Real.sinh x) x := by
      have h := ((hasDerivAt_id' x).fun_mul (Real.hasDerivAt_cosh x)).fun_sub
        (Real.hasDerivAt_sinh x)
      convert h using 1
      ring
    rw [hd.deriv]
    exact mul_pos hx (Real.sinh_pos_iff.mpr hx)
  have hmono := strictMonoOn_of_deriv_pos (convex_Ici 0) hg_cont hg_deriv
  have h0 : g 0 = 0 := by simp [g]
  simpa only [h0] using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu

private lemma two_mul_sq_add_two_sub_sinh_cosh_pos {u : ℝ} (hu : 0 < u) :
    0 < 2 * u * (Real.sinh u ^ 2 + 2) - Real.sinh u * Real.cosh u := by
  let f : ℝ → ℝ := fun x ↦ 2 * x * (Real.sinh x ^ 2 + 2) - Real.sinh x * Real.cosh x
  have hf_cont : ContinuousOn f (Set.Ici 0) := by fun_prop
  have hf_deriv : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 < deriv f x := by
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hd : HasDerivAt f (3 + 4 * x * Real.sinh x * Real.cosh x) x := by
      have hs2 : HasDerivAt (fun y : ℝ ↦ Real.sinh y ^ 2 + 2)
          ((2 : ℕ) * Real.sinh x ^ (2 - 1) * Real.cosh x) x :=
        ((Real.hasDerivAt_sinh x).pow 2).add_const 2
      have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y * (Real.sinh y ^ 2 + 2))
          (2 * (Real.sinh x ^ 2 + 2) +
            2 * x * ((2 : ℕ) * Real.sinh x ^ (2 - 1) * Real.cosh x)) x := by
        simpa only [mul_one] using ((hasDerivAt_id' x).const_mul 2).fun_mul hs2
      have h2 := (Real.hasDerivAt_sinh x).fun_mul (Real.hasDerivAt_cosh x)
      convert h1.fun_sub h2 using 1
      have hch : Real.cosh x ^ 2 = Real.sinh x ^ 2 + 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq x]
      rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one]
      push_cast
      simp only [← sq]
      rw [hch]
      ring
    rw [hd.deriv]
    have hs_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
    have hc_pos : 0 < Real.cosh x := Real.cosh_pos x
    positivity
  have hmono := strictMonoOn_of_deriv_pos (convex_Ici 0) hf_cont hf_deriv
  have h0 : f 0 = 0 := by simp [f]
  simpa only [h0] using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu

/-- Positivity of `phi` on `(0, ∞)`. -/
theorem phi_pos {t : ℝ} (ht : 0 < t) : 0 < phi t := by
  rw [phi_def]
  have hsinh : 0 < Real.sinh (t ^ 2 / 3) := Real.sinh_pos_iff.mpr (by positivity)
  positivity

/-- Negativity of `deriv phi` on `(0, ∞)`. -/
theorem deriv_phi_neg {t : ℝ} (ht : 0 < t) : deriv phi t < 0 := by
  rw [deriv_phi_eq ht]
  have hsinh : 0 < Real.sinh (t ^ 2 / 3) := Real.sinh_pos_iff.mpr (by positivity)
  have hcosh : 0 < Real.cosh (t ^ 2 / 3) := Real.cosh_pos _
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)

/-- Positivity of `deriv (deriv phi)` on `(0, ∞)`. -/
theorem deriv2_phi_pos {t : ℝ} (ht : 0 < t) : 0 < deriv (deriv phi) t := by
  rw [deriv2_phi_eq ht]
  have hu : 0 < t ^ 2 / 3 := by positivity
  have hsinh : 0 < Real.sinh (t ^ 2 / 3) := Real.sinh_pos_iff.mpr hu
  exact div_pos (mul_pos (by norm_num) (two_mul_sq_add_two_sub_sinh_cosh_pos hu))
    (by positivity)

/-- Exact threshold value `phi phiThreshold = 1 / 2`. -/
theorem phi_threshold_eq_half : phi phiThreshold = 1 / 2 := by
  rw [phi_def, phiThreshold_def]
  have hnn : 0 ≤ 3 * Real.arsinh 10 :=
    mul_nonneg (by norm_num) (Real.arsinh_nonneg_iff.mpr (by norm_num))
  rw [Real.sq_sqrt hnn, mul_div_cancel_left₀ _ (by norm_num), Real.sinh_arsinh]
  norm_num

/-- Divergence of `phi` to `+∞` as `t → 0⁺`. -/
theorem tendsto_phi_nhdsGT_zero :
    Filter.Tendsto phi (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hcont : Filter.Tendsto (fun t : ℝ ↦ Real.sinh (t ^ 2 / 3))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sinh (0 ^ 2 / 3))) :=
    ((Real.continuous_sinh.comp ((continuous_pow 2).div_const 3)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
  rw [show (0 : ℝ) ^ 2 / 3 = 0 by norm_num, Real.sinh_zero] at hcont
  have hwithin : Filter.Tendsto (fun t : ℝ ↦ Real.sinh (t ^ 2 / 3))
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hcont, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_Ioi] at ht ⊢
    exact Real.sinh_pos_iff.mpr (by positivity)
  have hinv := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 5)
    (tendsto_inv_nhdsGT_zero.comp hwithin)
  simpa only [Function.comp_def, ← div_eq_mul_inv, ← phi_def] using hinv

/-- Positivity of `psi` on `(0, ∞)`. -/
theorem psi_pos {t : ℝ} (ht : 0 < t) : 0 < psi t := by
  rw [psi_eq ht]
  have hu : 0 < t ^ 2 / 3 := by positivity
  have hsinh : 0 < Real.sinh (t ^ 2 / 3) := Real.sinh_pos_iff.mpr hu
  exact div_pos (mul_pos (by norm_num) (mul_cosh_sub_sinh_pos hu)) (by positivity)

/-! ### Padé logarithm bound and Eq. (17) comparison -/

private lemma log_ge_add_pade {a E : ℝ} (ha : 0 < a) (hE : a ≤ E) :
    Real.log a + 2 * (E - a) / (E + a) ≤ Real.log E := by
  let F : ℝ → ℝ := fun x ↦ Real.log x - Real.log a - 2 * (x - a) / (x + a)
  have hcont : ContinuousOn F (Set.Ici a) := by
    have hlog : ContinuousOn Real.log (Set.Ici a) :=
      Real.continuousOn_log.mono fun x hx ↦ (lt_of_lt_of_le ha hx).ne'
    have hlin : ContinuousOn (fun x : ℝ ↦ 2 * (x - a)) (Set.Ici a) := by fun_prop
    have hden : ContinuousOn (fun x : ℝ ↦ x + a) (Set.Ici a) := by fun_prop
    exact (hlog.sub continuousOn_const).sub
      (hlin.div hden fun x hx ↦ (lt_of_lt_of_le (by linarith) (add_le_add_left hx a)).ne')
  have hderiv : ∀ x ∈ interior (Set.Ici a), 0 < deriv F x := by
    intro x hx
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hx_pos : 0 < x := ha.trans hx
    have hxa_pos : 0 < x + a := by linarith
    have hd_rat : HasDerivAt (fun y : ℝ ↦ 2 * (y - a) / (y + a))
        ((2 * (x + a) - 2 * (x - a)) / (x + a) ^ 2) x := by
      have hnum : HasDerivAt (fun y : ℝ ↦ 2 * (y - a)) 2 x := by
        simpa using ((hasDerivAt_id' x).sub_const a).const_mul 2
      have hden : HasDerivAt (fun y : ℝ ↦ y + a) 1 x := (hasDerivAt_id' x).add_const a
      simpa only [one_mul, mul_one] using hnum.fun_div hden hxa_pos.ne'
    have hdF : HasDerivAt F (x⁻¹ - (2 * (x + a) - 2 * (x - a)) / (x + a) ^ 2) x :=
      ((Real.hasDerivAt_log hx_pos.ne').sub_const _).fun_sub hd_rat
    rw [hdF.deriv]
    have hdiff : x⁻¹ - (2 * (x + a) - 2 * (x - a)) / (x + a) ^ 2 =
        (x - a) ^ 2 / (x * (x + a) ^ 2) := by
      field_simp
      ring
    rw [hdiff]
    exact div_pos (sq_pos_of_pos (sub_pos.mpr hx)) (by positivity)
  have hmono := strictMonoOn_of_deriv_pos (convex_Ici a) hcont hderiv
  have hle : F a ≤ F E :=
    (hmono.le_iff_le (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hE)).mpr hE
  have hFa : F a = 0 := by simp [F]
  rw [hFa] at hle
  linarith

private def eq17A (E : ℝ) : ℝ :=
  E ^ 6 + 20 * E ^ 5 - 49 * E ^ 4 + 120 * E ^ 3 + 31 * E ^ 2 + 20 * E + 17

private def eq17B (E : ℝ) : ℝ :=
  5 * E ^ 6 + 10 * E ^ 5 - 23 * E ^ 4 + 31 * E ^ 2 - 10 * E - 13

private lemma eq17A_pos {E : ℝ} (hE : 5 / 2 < E) : 0 < eq17A E := by
  have hE0 : 0 < E := by linarith
  have hquad : 0 < E ^ 2 + 20 * E - 49 := by nlinarith
  have hid : eq17A E =
      E ^ 4 * (E ^ 2 + 20 * E - 49) + 120 * E ^ 3 + 31 * E ^ 2 + 20 * E + 17 := by
    unfold eq17A
    ring
  rw [hid]
  positivity

private lemma eq17_of_pade {u E a La : ℝ} (ha : 0 < a) (hE : a ≤ E)
    (hA : 0 ≤ eq17A E) (hLa : La + 2 * (E - a) / (E + a) ≤ u)
    (hpoly : 0 ≤ eq17A E * (La * (E + a) + 2 * (E - a)) - eq17B E * (E + a)) :
    0 ≤ u * eq17A E - eq17B E := by
  have hEa : 0 < E + a := by linarith
  have h1 : 0 ≤ (La + 2 * (E - a) / (E + a)) * eq17A E - eq17B E := by
    have h2 : (La + 2 * (E - a) / (E + a)) * eq17A E - eq17B E =
        (eq17A E * (La * (E + a) + 2 * (E - a)) - eq17B E * (E + a)) / (E + a) := by
      field_simp
    rw [h2]
    exact div_nonneg hpoly hEa.le
  nlinarith

private lemma eq17_poly_nonneg {u E : ℝ} (hu : u = Real.log E) (hE_lo : 5 / 2 < E) :
    0 ≤ u * eq17A E - eq17B E := by
  have hA := (eq17A_pos hE_lo).le
  by_cases h1 : E ≤ 4
  · have hlog : 0.91629 ≤ Real.log (5 / 2) := by
      rw [Real.log_div (by norm_num) (by norm_num)]
      linarith [Real.log_five_gt_d9, Real.log_two_lt_d9]
    have hLa : 0.91629 + 2 * (E - 5 / 2) / (E + 5 / 2) ≤ u := by
      linarith [log_ge_add_pade (by norm_num : (0 : ℝ) < 5 / 2) hE_lo.le]
    refine eq17_of_pade (by norm_num) hE_lo.le hA hLa ?_
    set δ : ℝ := E - 5 / 2 with hδ
    have hδ0 : 0 ≤ δ := sub_nonneg.mpr hE_lo.le
    have hδ1 : δ ≤ 3 / 2 := by linarith [hδ]
    have htail : 0 ≤ 9670891 / 400000 - 8371 / 2500 * δ - 208371 / 100000 * δ ^ 2 := by
      nlinarith
    have hid : eq17A E * (0.91629 * (E + 5 / 2) + 2 * (E - 5 / 2)) - eq17B E * (E + 5 / 2) =
        4876060377 / 1280000 + 33973031877 / 6400000 * δ + 351364287 / 160000 * δ ^ 2 +
          309991459 / 1600000 * δ ^ 3 + 1344657 / 80000 * δ ^ 4 +
          δ ^ 5 * (9670891 / 400000 - 8371 / 2500 * δ - 208371 / 100000 * δ ^ 2) := by
      unfold eq17A eq17B
      dsimp only [δ]
      ring
    rw [hid]
    positivity
  · have h4 : 4 ≤ E := by linarith
    by_cases h2 : E ≤ 10
    · have hlog : 1.38629 ≤ Real.log 4 := by
        rw [Real.log_four_eq]
        linarith [Real.log_two_gt_d9]
      have hLa : 1.38629 + 2 * (E - 4) / (E + 4) ≤ u := by
        linarith [log_ge_add_pade (by norm_num : (0 : ℝ) < 4) h4]
      refine eq17_of_pade (by norm_num) h4 hA hLa ?_
      set δ : ℝ := E - 4 with hδ
      have hδ0 : 0 ≤ δ := sub_nonneg.mpr h4
      have hδ1 : δ ≤ 6 := by linarith [hδ]
      have hδ2 : δ ^ 2 ≤ 36 := by nlinarith
      have hδ3 : δ ^ 3 ≤ 216 := by nlinarith
      have htail : 0 ≤ 2588943 / 3125 + 7227147 / 100000 * δ -
          247823 / 25000 * δ ^ 2 - 161371 / 100000 * δ ^ 3 := by
        linarith
      have hid : eq17A E * (1.38629 * (E + 4) + 2 * (E - 4)) - eq17B E * (E + 4) =
          57472369 / 2500 + 2031021141 / 100000 * δ + 221581109 / 25000 * δ ^ 2 +
            64833023 / 20000 * δ ^ 3 + δ ^ 4 * (2588943 / 3125 + 7227147 / 100000 * δ -
              247823 / 25000 * δ ^ 2 - 161371 / 100000 * δ ^ 3) := by
        unfold eq17A eq17B
        dsimp only [δ]
        ring
      rw [hid]
      positivity
    · have h10 : 10 ≤ E := by linarith
      by_cases h3 : E ≤ 25
      · have hlog : 2.30258 ≤ Real.log 10 := by
          rw [Real.log_ten_eq]
          linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
        have hLa : 2.30258 + 2 * (E - 10) / (E + 10) ≤ u := by
          linarith [log_ge_add_pade (by norm_num : (0 : ℝ) < 10) h10]
        refine eq17_of_pade (by norm_num) h10 hA hLa ?_
        set δ : ℝ := E - 10 with hδ
        have hδ0 : 0 ≤ δ := sub_nonneg.mpr h10
        have hδ1 : δ ≤ 15 := by linarith [hδ]
        have hδ2 : δ ^ 2 ≤ 225 := by nlinarith
        have hδ3 : δ ^ 3 ≤ 3375 := by nlinarith
        have htail : 0 ≤ 21097311 / 2500 + 2637579 / 50000 * δ -
            9871 / 500 * δ ^ 2 - 34871 / 50000 * δ ^ 3 := by
          linarith
        have hid : eq17A E * (2.30258 * (E + 10) + 2 * (E - 10)) - eq17B E * (E + 10) =
            14521802893 / 2500 + 186432354093 / 50000 * δ + 2491487927 / 2500 * δ ^ 2 +
              6726393599 / 50000 * δ ^ 3 + δ ^ 4 * (21097311 / 2500 + 2637579 / 50000 * δ -
                9871 / 500 * δ ^ 2 - 34871 / 50000 * δ ^ 3) := by
          unfold eq17A eq17B
          dsimp only [δ]
          ring
        rw [hid]
        positivity
      · have h25 : 25 ≤ E := by linarith
        by_cases h4' : E ≤ 65
        · have hlog : 3.21887 ≤ Real.log 25 := by
            rw [show (25 : ℝ) = (5 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
            norm_num
            linarith [Real.log_five_gt_d9]
          have hLa : 3.21887 + 2 * (E - 25) / (E + 25) ≤ u := by
            linarith [log_ge_add_pade (by norm_num : (0 : ℝ) < 25) h25]
          refine eq17_of_pade (by norm_num) h25 hA hLa ?_
          set δ : ℝ := E - 25
          have hδ0 : 0 ≤ δ := sub_nonneg.mpr h25
          have hid : eq17A E * (3.21887 * (E + 25) + 2 * (E - 25)) - eq17B E * (E + 25) =
              310228724294 / 125 + 1879886099397 / 3125 * δ +
                78737442343 / 1250 * δ ^ 2 + 46397059109 / 12500 * δ ^ 3 +
                669136287 / 5000 * δ ^ 4 + 148837581 / 50000 * δ ^ 5 +
                190757 / 5000 * δ ^ 6 + 21887 / 100000 * δ ^ 7 := by
            unfold eq17A eq17B
            dsimp only [δ]
            ring
          rw [hid]
          positivity
        · have h65 : 65 ≤ E := by linarith
          have hlog : 4.15888 ≤ Real.log 65 := by
            have h64 : Real.log 64 ≤ Real.log 65 :=
              Real.log_le_log (by norm_num) (by norm_num)
            rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow] at h64
            norm_num at h64
            linarith [Real.log_two_gt_d9]
          have hLa : 4.15888 + 2 * (E - 65) / (E + 65) ≤ u := by
            linarith [log_ge_add_pade (by norm_num : (0 : ℝ) < 65) h65]
          refine eq17_of_pade (by norm_num) h65 hA hLa ?_
          set δ : ℝ := E - 65
          have hδ0 : 0 ≤ δ := sub_nonneg.mpr h65
          have hid : eq17A E * (4.15888 * (E + 65) + 2 * (E - 65)) - eq17B E * (E + 65) =
              1493480165104928 / 625 + 864972757077728 / 3125 * δ +
                8835198929944 / 625 * δ ^ 2 + 1279667640304 / 3125 * δ ^ 3 +
                4508519418 / 625 * δ ^ 4 + 240050809 / 3125 * δ ^ 5 +
                284872 / 625 * δ ^ 6 + 7243 / 6250 * δ ^ 7 := by
            unfold eq17A eq17B
            dsimp only [δ]
            ring
          rw [hid]
          positivity

/-- Scalar comparison inequality $(1 - \phi(t)/4) \phi''(t) \le \frac{3}{4} \psi(t)$
for all $t > 0$. -/
theorem one_sub_phi_div_four_mul_deriv2_le {t : ℝ} (ht : 0 < t) :
    (1 - phi t / 4) * deriv (deriv phi) t ≤ (3 / 4) * psi t := by
  set u : ℝ := t ^ 2 / 3
  have hu : 0 < u := by positivity
  set s : ℝ := Real.sinh u
  set c : ℝ := Real.cosh u
  have hs_pos : 0 < s := Real.sinh_pos_iff.mpr hu
  have hdiff : (3 / 4) * psi t - (1 - phi t / 4) * deriv (deriv phi) t =
      5 / (6 * s ^ 4) * (9 * s ^ 2 * (u * c - s) -
        (4 * s - 5) * (2 * u * (s ^ 2 + 2) - s * c)) := by
    rw [psi_eq ht, deriv2_phi_eq ht, phi_def]
    dsimp only [u, s, c]
    field_simp
    ring
  rw [← sub_nonneg, hdiff]
  refine mul_nonneg (by positivity) ?_
  by_cases h4s : 4 * s ≤ 5
  · have huc : 0 < u * c - s := mul_cosh_sub_sinh_pos hu
    have hf : 0 < 2 * u * (s ^ 2 + 2) - s * c := two_mul_sq_add_two_sub_sinh_cosh_pos hu
    have h1 : 0 ≤ 9 * s ^ 2 * (u * c - s) := by positivity
    have h2 : 0 ≤ -(4 * s - 5) * (2 * u * (s ^ 2 + 2) - s * c) :=
      mul_nonneg (by linarith) hf.le
    linarith
  · push Not at h4s
    set E : ℝ := Real.exp u
    have hE_pos : 0 < E := Real.exp_pos u
    have hs_exp : s = (E - E⁻¹) / 2 := by
      dsimp only [s, E]
      rw [Real.sinh_eq, Real.exp_neg]
    have hc_exp : c = (E + E⁻¹) / 2 := by
      dsimp only [c, E]
      rw [Real.cosh_eq, Real.exp_neg]
    have hE_lo : 5 / 2 < E := by
      rw [hs_exp] at h4s
      have hmul : 5 * E < 2 * E ^ 2 - 2 := by
        have h := mul_lt_mul_of_pos_right h4s hE_pos
        field_simp at h
        linarith
      nlinarith
    have hexpr : 9 * s ^ 2 * (u * c - s) - (4 * s - 5) * (2 * u * (s ^ 2 + 2) - s * c) =
        (u * eq17A E - eq17B E) / (8 * E ^ 3) := by
      rw [hs_exp, hc_exp]
      unfold eq17A eq17B
      field_simp
      ring
    rw [hexpr]
    exact div_nonneg (eq17_poly_nonneg (Real.log_exp u).symm hE_lo) (by positivity)

/-- Capped second-derivative bound
$\min\{\phi''(t), \theta\} \le \frac{3}{4} \psi(t) + \frac{1}{4} \theta \phi(t)$
for all $t, \theta > 0$. -/
theorem min_deriv2_phi_le {t θ : ℝ} (ht : 0 < t) (hθ : 0 < θ) :
    min (deriv (deriv phi) t) θ ≤ (3 / 4) * psi t + (1 / 4) * θ * phi t := by
  by_cases hphi : 4 ≤ phi t
  · have hmin : min (deriv (deriv phi) t) θ ≤ θ := min_le_right _ _
    have hθ_le : θ ≤ (1 / 4) * θ * phi t := by nlinarith [hθ.le]
    have hpsi : 0 ≤ (3 / 4) * psi t := mul_nonneg (by norm_num) (psi_pos ht).le
    linarith
  · push Not at hphi
    have hpos : 0 < phi t := phi_pos ht
    have h1 : (1 - phi t / 4) * min (deriv (deriv phi) t) θ ≤
        (1 - phi t / 4) * deriv (deriv phi) t :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
    have h2 : (phi t / 4) * min (deriv (deriv phi) t) θ ≤ (phi t / 4) * θ :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    have hcmp := one_sub_phi_div_four_mul_deriv2_le ht
    linarith

/-- For fixed $\Delta > 0$, the map $s \mapsto s^{-1} \phi(\Delta / \sqrt{s})$
is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_inv_mul_phi_div_sqrt {Δ : ℝ} (hΔ : 0 < Δ) :
    StrictMonoOn (fun s : ℝ ↦ s⁻¹ * phi (Δ / Real.sqrt s)) (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun s ↦ s⁻¹ * phi (Δ / Real.sqrt s)
  have hf_deriv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f (psi (Δ / Real.sqrt s) / (2 * s ^ 2)) s := by
    intro s hs
    rw [Set.mem_Ioi] at hs
    have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have ht_pos : 0 < Δ / Real.sqrt s := div_pos hΔ hsqrt_pos
    have hs_ne : s ≠ 0 := hs.ne'
    have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs_ne
    have hsqrt : HasDerivAt (fun x : ℝ ↦ Δ / Real.sqrt x)
        (-(Δ * (1 / (2 * Real.sqrt s))) / Real.sqrt s ^ 2) s := by
      have hnum : HasDerivAt (fun _ : ℝ ↦ Δ) 0 s := hasDerivAt_const s Δ
      simpa only [zero_mul, zero_sub] using
        hnum.fun_div (Real.hasDerivAt_sqrt hs_ne) hsqrt_pos.ne'
    have hphi_deriv : HasDerivAt phi (deriv phi (Δ / Real.sqrt s)) (Δ / Real.sqrt s) :=
      (hasDerivAt_phi ht_pos).differentiableAt.hasDerivAt
    have hphi_comp : HasDerivAt (fun x : ℝ ↦ phi (Δ / Real.sqrt x))
        (deriv phi (Δ / Real.sqrt s) *
          (-(Δ * (1 / (2 * Real.sqrt s))) / Real.sqrt s ^ 2)) s := by
      simpa only [Function.comp_def] using hphi_deriv.comp s hsqrt
    have hprod := hinv.fun_mul hphi_comp
    convert hprod using 1
    rw [psi_def]
    have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    rw [hsq]
    field_simp
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun s hs ↦ (hf_deriv s hs).continuousAt.continuousWithinAt) ?_
  intro s hs
  rw [interior_Ioi, Set.mem_Ioi] at hs
  rw [(hf_deriv s hs).deriv]
  exact div_pos (psi_pos (div_pos hΔ (Real.sqrt_pos.mpr hs))) (by positivity)

end Papers.arxiv_2609_34471
