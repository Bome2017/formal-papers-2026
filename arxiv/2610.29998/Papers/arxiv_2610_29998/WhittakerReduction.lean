module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Generalized
   Coordinate Bethe Ansatz and Quantum Integrability of the Time-Dependent Massive Thirring
   Model", arXiv:2610.29998 (v1), https://arxiv.org/abs/2610.29998v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29998.MomentumDirac
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.WhittakerSlit

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Whittaker Reduction and Basis Span for Momentum Modes

Formalization of the Whittaker reduction and basis expansion in Section 4.3 of Parameshwar R.
Pasnoori, *Generalized Coordinate Bethe Ansatz and
Quantum Integrability of the Time-Dependent Massive Thirring Model* (`arXiv:2610.29998v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_29998.whittakerVar`, `Papers.arxiv_2610_29998.whittakerRay`,
  `Papers.arxiv_2610_29998.whittakerA`, `Papers.arxiv_2610_29998.whittakerBW`,
  `Papers.arxiv_2610_29998.whittakerPullback`: dimensionless Whittaker coordinate
  $y(t) = 2\mathrm{i} m_b(t) / \kappa$, parameters $a_\pm = \mp 1/2$ and
  $b_{\mathrm{W}} = \mathrm{i} k / \kappa$, and ray pullback $\mathcal W(s)$.
* `Papers.arxiv_2610_29998.chiPlus_iff_whittakerODE`,
  `Papers.arxiv_2610_29998.chiMinus_iff_whittakerODE`: equivalence between the second-order
  chiral partner ODEs and the ray-scaled Whittaker ODE on `Complex.slitPlane`.
* `Papers.arxiv_2610_29998.chiPlus_iff_existsUnique_whittaker`,
  `Papers.arxiv_2610_29998.chiPlus_eq_whittakerM_add_whittakerWSlit`: unique Whittaker basis
  span $\chi_+(t) = y(t)^{-1/2}[A_k M_{-1/2, b_{\mathrm{W}}}(y(t)) +
  B_k W_{-1/2, b_{\mathrm{W}}}(y(t))]$.

## Source correspondence

Formalizes lines 1187--1208 of
`NewversionMT_JHEP.tex` (`arXiv:2610.29998v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_29998

open Filter Set
open scoped Topology

/-- Dimensionless Whittaker variable $y(t) = 2\mathrm{i} m_b(t) / \kappa$. -/
noncomputable def whittakerVar (m₀ κ t : ℝ) : ℂ :=
  2 * Complex.I * (expMass m₀ κ t : ℂ) / (κ : ℂ)

theorem whittakerVar_def (m₀ κ t : ℝ) :
    whittakerVar m₀ κ t = 2 * Complex.I * (expMass m₀ κ t : ℂ) / (κ : ℂ) := by rfl

/-- Complex ray direction $2\mathrm{i} m_* / \kappa$ for the time-to-Whittaker map. -/
noncomputable def whittakerRay (m₀ κ : ℝ) : ℂ :=
  2 * Complex.I * (m₀ : ℂ) / (κ : ℂ)

theorem whittakerRay_def (m₀ κ : ℝ) :
    whittakerRay m₀ κ = 2 * Complex.I * (m₀ : ℂ) / (κ : ℂ) := by rfl

theorem whittakerVar_eq_whittakerRay_mul (m₀ κ t : ℝ) :
    whittakerVar m₀ κ t = whittakerRay m₀ κ * (Real.exp (κ * t) : ℂ) := by
  rw [whittakerVar_def, whittakerRay_def, expMass_def, Complex.ofReal_mul, Complex.ofReal_exp]
  ring

/-- Whittaker first parameter $a_\pm = \mp 1 / 2$ indexed by `s : ℤ` (`s ≥ 0` for $+$, `s < 0`
for $-$). -/
noncomputable def whittakerA (s : ℤ) : ℂ := if s < 0 then 1 / 2 else -(1 / 2 : ℂ)

theorem whittakerA_def (s : ℤ) :
    whittakerA s = if s < 0 then 1 / 2 else -(1 / 2 : ℂ) := by rfl

@[simp]
theorem whittakerA_nonneg {s : ℤ} (hs : 0 ≤ s) : whittakerA s = -(1 / 2 : ℂ) := by
  rw [whittakerA_def]
  exact ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge hs h).elim

@[simp]
theorem whittakerA_neg {s : ℤ} (hs : s < 0) : whittakerA s = 1 / 2 := by
  rw [whittakerA_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h hs).elim

/-- Whittaker second parameter $b_{\mathrm{W}} = \mathrm{i} k / \kappa$. -/
noncomputable def whittakerBW (k κ : ℝ) : ℂ := Complex.I * (k : ℂ) / (κ : ℂ)

theorem whittakerBW_def (k κ : ℝ) : whittakerBW k κ = Complex.I * (k : ℂ) / (κ : ℂ) := by rfl

theorem whittakerRay_mem_slitPlane {m₀ κ : ℝ} (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0) :
    whittakerRay m₀ κ ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
  rw [whittakerRay_def, show 2 * Complex.I * (m₀ : ℂ) / (κ : ℂ) =
    (((2 * m₀ / κ : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  simp [div_ne_zero (mul_ne_zero two_ne_zero hm₀) hκ]

theorem whittakerVar_mem_slitPlane {m₀ κ : ℝ} (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0) (t : ℝ) :
    whittakerVar m₀ κ t ∈ Complex.slitPlane := by
  rw [whittakerVar_eq_whittakerRay_mul]
  exact Complex.mul_ofReal_mem_slitPlane (whittakerRay_mem_slitPlane hm₀ hκ) (Real.exp_pos _)

theorem whittakerBW_re_eq_zero (k κ : ℝ) : (whittakerBW k κ).re = 0 := by
  rw [whittakerBW_def, show Complex.I * (k : ℂ) / (κ : ℂ) =
    (((k / κ : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  simp

theorem whittakerBW_sub_neg_half_add_half_re (k κ : ℝ) :
    0 < (whittakerBW k κ - -(1 / 2 : ℂ) + 1 / 2).re := by
  simp [whittakerBW_re_eq_zero]

theorem one_add_two_mul_whittakerBW_add_nat_ne_zero (k κ : ℝ) (n : ℕ) :
    1 + 2 * whittakerBW k κ + (n : ℂ) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp [whittakerBW_re_eq_zero] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Ray pullback $\mathcal W(s) = (c s)^{1/2} \chi(\log s / \kappa)$ for $s > 0$ along
$c = \mathrm{whittakerRay}\; m_* \kappa$. -/
noncomputable def whittakerPullback (m₀ κ : ℝ) (χ : ℝ → ℂ) (s : ℝ) : ℂ :=
  (whittakerRay m₀ κ * (s : ℂ)) ^ (1 / 2 : ℂ) * χ (Real.log s / κ)

theorem whittakerPullback_def (m₀ κ : ℝ) (χ : ℝ → ℂ) (s : ℝ) :
    whittakerPullback m₀ κ χ s =
      (whittakerRay m₀ κ * (s : ℂ)) ^ (1 / 2 : ℂ) * χ (Real.log s / κ) := by rfl

theorem chi_eq_whittakerVar_cpow_mul_whittakerPullback {m₀ κ : ℝ} (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0)
    (χ : ℝ → ℂ) (t : ℝ) :
    χ t = whittakerVar m₀ κ t ^ (-(1 / 2 : ℂ)) *
      whittakerPullback m₀ κ χ (Real.exp (κ * t)) := by
  have hne := Complex.slitPlane_ne_zero (whittakerVar_mem_slitPlane hm₀ hκ t)
  rw [whittakerPullback_def, ← whittakerVar_eq_whittakerRay_mul, Real.log_exp,
    mul_div_cancel_left₀ t hκ, ← mul_assoc, ← Complex.cpow_add _ _ hne]
  simp

private lemma hasDerivAt_expMass (m₀ κ t : ℝ) :
    HasDerivAt (expMass m₀ κ) (κ * expMass m₀ κ t) t := by
  have hd := (((hasDerivAt_id' t).const_mul κ).exp).const_mul m₀
  exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
    expMass_def m₀ κ s)).congr_deriv (by rw [expMass_def]; ring)

private lemma deriv_expMass (m₀ κ t : ℝ) : deriv (expMass m₀ κ) t = κ * expMass m₀ κ t :=
  (hasDerivAt_expMass m₀ κ t).deriv

private lemma hasDerivAt_ray_cpow {c : ℂ} (hc : c ∈ Complex.slitPlane) (r : ℂ) {s : ℝ}
    (hs : 0 < s) :
    HasDerivAt (fun x : ℝ ↦ (c * (x : ℂ)) ^ r) ((r / (s : ℂ)) * (c * (s : ℂ)) ^ r) s := by
  have hlin : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c s := by
    simpa using ((hasDerivAt_id' s).ofReal_comp).const_mul c
  have hmem : c * (s : ℂ) ∈ Complex.slitPlane := Complex.mul_ofReal_mem_slitPlane hc hs
  have hne : c * (s : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hmem
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hd : HasDerivAt (fun x : ℝ ↦ (c * (x : ℂ)) ^ r)
      (c * (r * (c * (s : ℂ)) ^ (r - 1))) s := by
    simpa [Function.comp_def, smul_eq_mul] using
      (Complex.hasStrictDerivAt_cpow_const (c := r) hmem).hasDerivAt.scomp s hlin
  refine hd.congr_deriv ?_
  have hpow : (c * (s : ℂ)) ^ r = (c * (s : ℂ)) * (c * (s : ℂ)) ^ (r - 1) := by
    calc (c * (s : ℂ)) ^ r = (c * (s : ℂ)) ^ (1 + (r - 1)) := by ring_nf
      _ = (c * (s : ℂ)) ^ (1 : ℂ) * (c * (s : ℂ)) ^ (r - 1) := Complex.cpow_add _ _ hne
      _ = (c * (s : ℂ)) * (c * (s : ℂ)) ^ (r - 1) := by rw [Complex.cpow_one]
  rw [hpow]; field_simp [hsC]

private lemma hasDerivAt_comp_log_div {f : ℝ → ℂ} {κ s : ℝ} (hs : 0 < s)
    (hf : HasDerivAt f (deriv f (Real.log s / κ)) (Real.log s / κ)) :
    HasDerivAt (fun x : ℝ ↦ f (Real.log x / κ))
      (((1 / (κ * s) : ℝ) : ℂ) * deriv f (Real.log s / κ)) s := by
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log x / κ) (1 / (κ * s)) s :=
    ((Real.hasDerivAt_log hs.ne').div_const κ).congr_deriv (by ring)
  simpa [Function.comp_def, Complex.real_smul] using hf.scomp s hlog

private lemma hasDerivAt_whittakerPullback {m₀ κ : ℝ} (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0) {χ : ℝ → ℂ}
    {s : ℝ} (hs : 0 < s) (hχ : DifferentiableAt ℝ χ (Real.log s / κ)) :
    HasDerivAt (whittakerPullback m₀ κ χ)
      (((1 / 2 : ℂ) / (s : ℂ)) * (whittakerRay m₀ κ * (s : ℂ)) ^ (1 / 2 : ℂ) *
          χ (Real.log s / κ) +
        (whittakerRay m₀ κ * (s : ℂ)) ^ (1 / 2 : ℂ) *
          (((1 / (κ * s) : ℝ) : ℂ) * deriv χ (Real.log s / κ))) s :=
  ((hasDerivAt_ray_cpow (whittakerRay_mem_slitPlane hm₀ hκ) (1 / 2 : ℂ) hs).mul
    (hasDerivAt_comp_log_div hs hχ.hasDerivAt)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ whittakerPullback_def m₀ κ χ x)

private lemma hasDerivAt_deriv_whittakerPullback {m₀ κ : ℝ} (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0)
    {χ : ℝ → ℂ} (hχ1 : Differentiable ℝ χ) (hχ2 : Differentiable ℝ (deriv χ)) {s : ℝ}
    (hs : 0 < s) :
    HasDerivAt (deriv (whittakerPullback m₀ κ χ))
      ((whittakerRay m₀ κ * (s : ℂ)) ^ (1 / 2 : ℂ) *
        ((1 / ((κ : ℂ) ^ 2 * (s : ℂ) ^ 2)) * deriv (deriv χ) (Real.log s / κ) -
          (1 / (4 * (s : ℂ) ^ 2)) * χ (Real.log s / κ))) s := by
  set c : ℂ := whittakerRay m₀ κ
  set W : ℝ → ℂ := whittakerPullback m₀ κ χ
  have hc : c ∈ Complex.slitPlane := whittakerRay_mem_slitPlane hm₀ hκ
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hdW_ev : deriv W =ᶠ[𝓝 s] fun x : ℝ ↦
      ((1 / 2 : ℂ) / (x : ℂ)) * (c * (x : ℂ)) ^ (1 / 2 : ℂ) * χ (Real.log x / κ) +
        (c * (x : ℂ)) ^ (1 / 2 : ℂ) *
          (((1 / (κ * x) : ℝ) : ℂ) * deriv χ (Real.log x / κ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
    exact (hasDerivAt_whittakerPullback hm₀ hκ hx (hχ1 (Real.log x / κ))).deriv
  have hinv_half : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℂ) / (x : ℂ))
      (-(1 / 2 : ℂ) / (s : ℂ) ^ 2) s := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 s := by simpa using (hasDerivAt_id' s).ofReal_comp
    simpa [div_eq_mul_inv] using (h1.inv hsC).const_mul (1 / 2 : ℂ)
  have hinv_κ : HasDerivAt (fun x : ℝ ↦ ((1 / (κ * x) : ℝ) : ℂ))
      (-(1 / ((κ : ℂ) * (s : ℂ) ^ 2))) s := by
    have hlin : HasDerivAt (fun x : ℝ ↦ (κ : ℂ) * (x : ℂ)) (κ : ℂ) s := by
      simpa using ((hasDerivAt_id' s).ofReal_comp).const_mul (κ : ℂ)
    refine ((hlin.inv (mul_ne_zero hκC hsC)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by
        change ((1 / (κ * x) : ℝ) : ℂ) = ((κ : ℂ) * (x : ℂ))⁻¹
        push_cast; rw [one_div])).congr_deriv ?_
    change -(κ : ℂ) / ((κ : ℂ) * (s : ℂ)) ^ 2 = -(1 / ((κ : ℂ) * (s : ℂ) ^ 2))
    field_simp [hκC, hsC]
  have hd1 := ((hinv_half.mul (hasDerivAt_ray_cpow hc (1 / 2 : ℂ) hs)).mul
    (hasDerivAt_comp_log_div (κ := κ) hs (hχ1 _).hasDerivAt))
  have hd2 := (hasDerivAt_ray_cpow hc (1 / 2 : ℂ) hs).mul
    (hinv_κ.mul (hasDerivAt_comp_log_div (κ := κ) hs (hχ2 _).hasDerivAt))
  refine ((hd1.add hd2).congr_of_eventuallyEq hdW_ev).congr_deriv ?_
  dsimp only [Pi.mul_apply, Pi.add_apply]; push_cast; field_simp [hsC, hκC]; ring

private lemma differentiable_chi_iff_whittakerPullback {m₀ κ : ℝ} (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0)
    (χ : ℝ → ℂ) :
    (Differentiable ℝ χ ∧ Differentiable ℝ (deriv χ)) ↔
      (DifferentiableOn ℝ (whittakerPullback m₀ κ χ) (Ioi 0) ∧
        DifferentiableOn ℝ (deriv (whittakerPullback m₀ κ χ)) (Ioi 0)) := by
  set c : ℂ := whittakerRay m₀ κ
  set W : ℝ → ℂ := whittakerPullback m₀ κ χ
  have hc : c ∈ Complex.slitPlane := whittakerRay_mem_slitPlane hm₀ hκ
  constructor
  · rintro ⟨hχ1, hχ2⟩
    exact ⟨fun s hs ↦ (hasDerivAt_whittakerPullback hm₀ hκ hs (hχ1 _)).differentiableAt
        |>.differentiableWithinAt,
      fun s hs ↦ (hasDerivAt_deriv_whittakerPullback hm₀ hκ hχ1 hχ2 hs).differentiableAt
        |>.differentiableWithinAt⟩
  · rintro ⟨hW1, hW2⟩
    have hexp_has : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ Real.exp (κ * y)) (κ * Real.exp (κ * t)) t :=
      fun t ↦ by simpa [mul_comm] using ((hasDerivAt_id' t).const_mul κ).exp
    have hm_has : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ (c * (Real.exp (κ * y) : ℂ)) ^ (-(1 / 2 : ℂ)))
        (-(1 / 2 : ℂ) * (κ : ℂ) * (c * (Real.exp (κ * t) : ℂ)) ^ (-(1 / 2 : ℂ))) t := fun t ↦ by
      have hcomp : HasDerivAt (fun y : ℝ ↦ (c * (Real.exp (κ * y) : ℂ)) ^ (-(1 / 2 : ℂ)))
          ((κ * Real.exp (κ * t)) • ((-(1 / 2 : ℂ) / (Real.exp (κ * t) : ℂ)) *
            (c * (Real.exp (κ * t) : ℂ)) ^ (-(1 / 2 : ℂ)))) t := by
        simpa [Function.comp_def] using
          (hasDerivAt_ray_cpow hc (-(1 / 2 : ℂ)) (Real.exp_pos (κ * t))).scomp t (hexp_has t)
      refine hcomp.congr_deriv ?_
      rw [Complex.real_smul]
      have hre : (Real.exp (κ * t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      push_cast; field_simp [hre]
    have hχ_eq : χ = fun t ↦ (c * (Real.exp (κ * t) : ℂ)) ^ (-(1 / 2 : ℂ)) *
        W (Real.exp (κ * t)) := funext fun t ↦ by
      rw [← whittakerVar_eq_whittakerRay_mul]
      exact chi_eq_whittakerVar_cpow_mul_whittakerPullback hm₀ hκ χ t
    have hW_comp : ∀ t : ℝ, HasDerivAt (fun r ↦ W (Real.exp (κ * r)))
        (((κ * Real.exp (κ * t) : ℝ) : ℂ) * deriv W (Real.exp (κ * t))) t := fun t ↦ by
      have hWt := (hW1 _ (Real.exp_pos (κ * t))).differentiableAt
        (isOpen_Ioi.mem_nhds (Real.exp_pos _))
      simpa [Function.comp_def, Complex.real_smul] using hWt.hasDerivAt.scomp t (hexp_has t)
    have hχ_has : ∀ t : ℝ, HasDerivAt χ
        ((-(1 / 2 : ℂ) * (κ : ℂ) * (c * (Real.exp (κ * t) : ℂ)) ^ (-(1 / 2 : ℂ))) *
            W (Real.exp (κ * t)) +
          (c * (Real.exp (κ * t) : ℂ)) ^ (-(1 / 2 : ℂ)) *
            (((κ * Real.exp (κ * t) : ℝ) : ℂ) * deriv W (Real.exp (κ * t)))) t := fun t ↦
      ((hm_has t).mul (hW_comp t)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ congrFun hχ_eq s)
    refine ⟨fun t ↦ (hχ_has t).differentiableAt, fun t ↦ ?_⟩
    rw [show deriv χ = fun y ↦
        (-(1 / 2 : ℂ) * (κ : ℂ) * (c * (Real.exp (κ * y) : ℂ)) ^ (-(1 / 2 : ℂ))) *
          W (Real.exp (κ * y)) +
        (c * (Real.exp (κ * y) : ℂ)) ^ (-(1 / 2 : ℂ)) *
          (((κ * Real.exp (κ * y) : ℝ) : ℂ) * deriv W (Real.exp (κ * y))) from
      funext fun y ↦ (hχ_has y).deriv]
    have hdWt := (hW2 _ (Real.exp_pos (κ * t))).differentiableAt
      (isOpen_Ioi.mem_nhds (Real.exp_pos _))
    have hdW_comp : DifferentiableAt ℝ (fun y ↦ deriv W (Real.exp (κ * y))) t := by
      simpa [Function.comp_def] using (hdWt.hasDerivAt.scomp t (hexp_has t)).differentiableAt
    have hke : DifferentiableAt ℝ (fun y ↦ ((κ * Real.exp (κ * y) : ℝ) : ℂ)) t :=
      ((hexp_has t).const_mul κ).ofReal_comp.differentiableAt
    exact (((hm_has t).differentiableAt.const_mul _).mul
      (hW_comp t).differentiableAt).add ((hm_has t).differentiableAt.mul (hke.mul hdW_comp))

private lemma chi_iff_whittakerODE_aux {m₀ κ : ℝ} (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0) (k : ℝ)
    (σ : ℤ) (χ : ℝ → ℂ) :
    (Differentiable ℝ χ ∧ Differentiable ℝ (deriv χ) ∧
      ∀ t : ℝ, deriv (deriv χ) t +
        ((k : ℂ) ^ 2 + (expMass m₀ κ t : ℂ) ^ 2 -
          (σ : ℂ) * Complex.I * ((deriv (expMass m₀ κ) t : ℝ) : ℂ)) * χ t = 0) ↔
      (DifferentiableOn ℝ (whittakerPullback m₀ κ χ) (Ioi 0) ∧
        DifferentiableOn ℝ (deriv (whittakerPullback m₀ κ χ)) (Ioi 0) ∧
        ∀ s ∈ Ioi (0 : ℝ), deriv (deriv (whittakerPullback m₀ κ χ)) s +
          whittakerRay m₀ κ ^ 2 * (-1 / 4 +
            (-(σ : ℂ) / 2) / (whittakerRay m₀ κ * (s : ℂ)) +
            (1 / 4 - whittakerBW k κ ^ 2) / (whittakerRay m₀ κ * (s : ℂ)) ^ 2) *
            whittakerPullback m₀ κ χ s = 0) := by
  set c : ℂ := whittakerRay m₀ κ
  set W : ℝ → ℂ := whittakerPullback m₀ κ χ
  have hc : c ∈ Complex.slitPlane := whittakerRay_mem_slitPlane hm₀ hκ
  have hm₀C : (m₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm₀
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hdiff := differentiable_chi_iff_whittakerPullback hm₀ hκ χ
  have hident : ∀ (hχ1 : Differentiable ℝ χ) (hχ2 : Differentiable ℝ (deriv χ))
      {s : ℝ} (hs : 0 < s),
      deriv (deriv W) s + c ^ 2 * (-1 / 4 + (-(σ : ℂ) / 2) / (c * (s : ℂ)) +
        (1 / 4 - whittakerBW k κ ^ 2) / (c * (s : ℂ)) ^ 2) * W s =
        ((c * (s : ℂ)) ^ (1 / 2 : ℂ) / ((κ : ℂ) ^ 2 * (s : ℂ) ^ 2)) *
          (deriv (deriv χ) (Real.log s / κ) +
            ((k : ℂ) ^ 2 + (expMass m₀ κ (Real.log s / κ) : ℂ) ^ 2 -
              (σ : ℂ) * Complex.I * ((deriv (expMass m₀ κ) (Real.log s / κ) : ℝ) : ℂ)) *
                χ (Real.log s / κ)) := fun hχ1 hχ2 s hs ↦ by
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    set P : ℂ := (whittakerRay m₀ κ * (s : ℂ)) ^ (1 / 2 : ℂ)
    dsimp only [W, c]
    rw [(hasDerivAt_deriv_whittakerPullback hm₀ hκ hχ1 hχ2 hs).deriv, whittakerPullback_def,
      deriv_expMass, expMass_def, mul_div_cancel₀ _ hκ, Real.exp_log hs, whittakerBW_def]
    change P * _ + whittakerRay m₀ κ ^ 2 * _ * (P * _) = P / _ * _
    rw [whittakerRay_def]
    push_cast; field_simp [hsC, hκC, hm₀C, Complex.I_ne_zero]
    ring_nf; simp only [Complex.I_sq]; ring
  constructor
  · rintro ⟨hχ1, hχ2, hode⟩
    obtain ⟨hW1, hW2⟩ := hdiff.mp ⟨hχ1, hχ2⟩
    exact ⟨hW1, hW2, fun s hs ↦ by rw [hident hχ1 hχ2 hs, hode (Real.log s / κ), mul_zero]⟩
  · rintro ⟨hW1, hW2, hode⟩
    obtain ⟨hχ1, hχ2⟩ := hdiff.mpr ⟨hW1, hW2⟩
    refine ⟨hχ1, hχ2, fun t ↦ ?_⟩
    set s : ℝ := Real.exp (κ * t)
    have hs : 0 < s := Real.exp_pos (κ * t)
    have hlog : Real.log s / κ = t := by rw [Real.log_exp, mul_div_cancel_left₀ t hκ]
    have hmul := hident hχ1 hχ2 hs
    rw [hode s hs, hlog] at hmul
    have hfac_ne : (c * (s : ℂ)) ^ (1 / 2 : ℂ) / ((κ : ℂ) ^ 2 * (s : ℂ) ^ 2) ≠ 0 :=
      div_ne_zero (Complex.cpow_ne_zero_iff.mpr
        (Or.inl (Complex.slitPlane_ne_zero (Complex.mul_ofReal_mem_slitPlane hc hs))))
        (mul_ne_zero (pow_ne_zero 2 hκC) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hs.ne')))
    exact mul_left_cancel₀ hfac_ne (by simpa [mul_zero] using hmul.symm)

/-- Reduction of the second-order ODE for $\chi_+$ (Eq. `eq:chipartners` with $-\mathrm{i}\dot m_b$)
to the ray-scaled Whittaker ODE with $a_+ = -1/2$ and $b_{\mathrm{W}} = \mathrm{i} k / \kappa$. -/
theorem chiPlus_iff_whittakerODE {m₀ κ : ℝ} (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0) (k : ℝ) (χp : ℝ → ℂ) :
    (Differentiable ℝ χp ∧ Differentiable ℝ (deriv χp) ∧
      ∀ t : ℝ, deriv (deriv χp) t +
        ((k : ℂ) ^ 2 + (expMass m₀ κ t : ℂ) ^ 2 -
          Complex.I * ((deriv (expMass m₀ κ) t : ℝ) : ℂ)) * χp t = 0) ↔
      (DifferentiableOn ℝ (whittakerPullback m₀ κ χp) (Ioi 0) ∧
        DifferentiableOn ℝ (deriv (whittakerPullback m₀ κ χp)) (Ioi 0) ∧
        ∀ s ∈ Ioi (0 : ℝ), deriv (deriv (whittakerPullback m₀ κ χp)) s +
          whittakerRay m₀ κ ^ 2 * (-1 / 4 +
            (-(1 / 2 : ℂ)) / (whittakerRay m₀ κ * (s : ℂ)) +
            (1 / 4 - whittakerBW k κ ^ 2) / (whittakerRay m₀ κ * (s : ℂ)) ^ 2) *
            whittakerPullback m₀ κ χp s = 0) := by
  simpa [neg_div] using chi_iff_whittakerODE_aux hm₀ hκ k 1 χp

/-- Reduction of the second-order ODE for $\chi_-$ (Eq. `eq:chipartners` with $+\mathrm{i}\dot m_b$)
to the ray-scaled Whittaker ODE with $a_- = +1/2$ and $b_{\mathrm{W}} = \mathrm{i} k / \kappa$. -/
theorem chiMinus_iff_whittakerODE {m₀ κ : ℝ} (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0) (k : ℝ) (χm : ℝ → ℂ) :
    (Differentiable ℝ χm ∧ Differentiable ℝ (deriv χm) ∧
      ∀ t : ℝ, deriv (deriv χm) t +
        ((k : ℂ) ^ 2 + (expMass m₀ κ t : ℂ) ^ 2 +
          Complex.I * ((deriv (expMass m₀ κ) t : ℝ) : ℂ)) * χm t = 0) ↔
      (DifferentiableOn ℝ (whittakerPullback m₀ κ χm) (Ioi 0) ∧
        DifferentiableOn ℝ (deriv (whittakerPullback m₀ κ χm)) (Ioi 0) ∧
        ∀ s ∈ Ioi (0 : ℝ), deriv (deriv (whittakerPullback m₀ κ χm)) s +
          whittakerRay m₀ κ ^ 2 * (-1 / 4 +
            (1 / 2 : ℂ) / (whittakerRay m₀ κ * (s : ℂ)) +
            (1 / 4 - whittakerBW k κ ^ 2) / (whittakerRay m₀ κ * (s : ℂ)) ^ 2) *
            whittakerPullback m₀ κ χm s = 0) := by
  simpa [sub_eq_add_neg, neg_mul] using chi_iff_whittakerODE_aux hm₀ hκ k (-1) χm

/-- Complete Whittaker basis characterization for $\chi_+$: a $C^2$ function $\chi_+$ solves
Eq. `eq:chipartners` for `expMass m₀ κ` iff there exists a unique `(A, B) : ℂ × ℂ` such that
$\chi_+(t) = y(t)^{-1/2}[A M_{-1/2, b_{\mathrm{W}}}(y(t)) + B W_{-1/2, b_{\mathrm{W}}}(y(t))]$. -/
theorem chiPlus_iff_existsUnique_whittaker {m₀ κ : ℝ} (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0) (k : ℝ)
    (χp : ℝ → ℂ) :
    (Differentiable ℝ χp ∧ Differentiable ℝ (deriv χp) ∧
      ∀ t : ℝ, deriv (deriv χp) t +
        ((k : ℂ) ^ 2 + (expMass m₀ κ t : ℂ) ^ 2 -
          Complex.I * ((deriv (expMass m₀ κ) t : ℝ) : ℂ)) * χp t = 0) ↔
      ∃! p : ℂ × ℂ, ∀ t : ℝ,
        χp t = whittakerVar m₀ κ t ^ (-(1 / 2 : ℂ)) *
          (p.1 * Complex.whittakerM (-(1 / 2 : ℂ)) (whittakerBW k κ) (whittakerVar m₀ κ t) +
            p.2 * Complex.whittakerWSlit (-(1 / 2 : ℂ)) (whittakerBW k κ)
              (whittakerVar m₀ κ t)) := by
  have ha := whittakerBW_sub_neg_half_add_half_re k κ
  have hμ := one_add_two_mul_whittakerBW_add_nat_ne_zero k κ
  have hc := whittakerRay_mem_slitPlane hm₀ hκ
  set c : ℂ := whittakerRay m₀ κ
  set W : ℝ → ℂ := whittakerPullback m₀ κ χp
  constructor
  · intro h
    obtain ⟨hW1, hW2, hode⟩ := (chiPlus_iff_whittakerODE hm₀ hκ k χp).mp h
    obtain ⟨p, hp, huniq⟩ := (Complex.whittakerODE_ray_Ioi_iff_existsUnique ha hμ hc hW1 hW2).mp
      hode
    refine ⟨p, fun t ↦ ?_, fun q hq ↦ huniq q fun s hs ↦ ?_⟩
    · rw [chi_eq_whittakerVar_cpow_mul_whittakerPullback hm₀ hκ χp t,
        hp (Real.exp (κ * t)) (Real.exp_pos _), whittakerVar_eq_whittakerRay_mul]
    · have hqt := hq (Real.log s / κ)
      rw [chi_eq_whittakerVar_cpow_mul_whittakerPullback hm₀ hκ χp (Real.log s / κ)] at hqt
      have hexp : Real.exp (κ * (Real.log s / κ)) = s := by
        rw [mul_div_cancel₀ _ hκ, Real.exp_log hs]
      rw [hexp, show whittakerVar m₀ κ (Real.log s / κ) = c * (s : ℂ) by
        rw [whittakerVar_eq_whittakerRay_mul, hexp]] at hqt
      exact mul_left_cancel₀ (Complex.cpow_ne_zero_iff.mpr
        (Or.inl (Complex.slitPlane_ne_zero (Complex.mul_ofReal_mem_slitPlane hc hs)))) hqt
  · rintro ⟨p, hp, _⟩
    have hW_eq : ∀ s ∈ Ioi (0 : ℝ), W s =
        p.1 * Complex.whittakerM (-(1 / 2 : ℂ)) (whittakerBW k κ) (c * (s : ℂ)) +
        p.2 * Complex.whittakerWSlit (-(1 / 2 : ℂ)) (whittakerBW k κ) (c * (s : ℂ)) :=
      fun s hs ↦ by
        have hexp : Real.exp (κ * (Real.log s / κ)) = s := by
          rw [mul_div_cancel₀ _ hκ, Real.exp_log hs]
        rw [show W s = whittakerPullback m₀ κ χp s from rfl, whittakerPullback_def,
          hp (Real.log s / κ), show whittakerVar m₀ κ (Real.log s / κ) = c * (s : ℂ) by
            rw [whittakerVar_eq_whittakerRay_mul, hexp],
          ← mul_assoc, ← Complex.cpow_add _ _ (Complex.slitPlane_ne_zero
            (Complex.mul_ofReal_mem_slitPlane hc hs))]
        simp
    let fM : ℝ → ℂ := fun r ↦ Complex.whittakerM (-(1 / 2 : ℂ)) (whittakerBW k κ) (c * (r : ℂ))
    let fW : ℝ → ℂ := fun r ↦ Complex.whittakerWSlit (-(1 / 2 : ℂ)) (whittakerBW k κ) (c * (r : ℂ))
    have hM_has : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt fM
        (c * deriv (Complex.whittakerM (-(1 / 2 : ℂ)) (whittakerBW k κ)) (c * (r : ℂ))) r :=
      fun r hr ↦ Complex.hasDerivAt_whittakerM_mul (-(1 / 2 : ℂ)) hμ hc hr
    have hW_has : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt fW
        (c * deriv (Complex.whittakerWSlit (-(1 / 2 : ℂ)) (whittakerBW k κ)) (c * (r : ℂ))) r :=
      fun r hr ↦ Complex.hasDerivAt_whittakerWSlit_mul (-(1 / 2 : ℂ)) (whittakerBW k κ) hc hr
    have hW1 : DifferentiableOn ℝ W (Ioi 0) := fun s hs ↦ by
      have hev : W =ᶠ[𝓝 s] fun r ↦ p.1 * fM r + p.2 * fW r := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr using hW_eq r hr
      exact (((hM_has s hs).const_mul p.1).add ((hW_has s hs).const_mul
        p.2)).congr_of_eventuallyEq hev |>.differentiableAt.differentiableWithinAt
    have hW2 : DifferentiableOn ℝ (deriv W) (Ioi 0) := fun s hs ↦ by
      have hev : deriv W =ᶠ[𝓝 s] fun r ↦ p.1 * deriv fM r + p.2 * deriv fW r := by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr
        have hev_r : W =ᶠ[𝓝 r] fun u ↦ p.1 * fM u + p.2 * fW u := by
          filter_upwards [isOpen_Ioi.mem_nhds hr] with u hu using hW_eq u hu
        rw [(hM_has r hr).deriv, (hW_has r hr).deriv]
        exact ((((hM_has r hr).const_mul p.1).add ((hW_has r hr).const_mul
          p.2)).congr_of_eventuallyEq hev_r).deriv
      have hlin : DifferentiableAt ℝ (fun r : ℝ ↦ c * (r : ℂ)) s :=
        ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul c).differentiableAt
      have hM_d : DifferentiableAt ℝ (deriv fM) s := by
        have hcomp : DifferentiableAt ℝ
            (deriv (Complex.whittakerM (-(1 / 2 : ℂ)) (whittakerBW k κ)) ∘
              fun r : ℝ ↦ c * (r : ℂ)) s :=
          (((Complex.analyticOnNhd_whittakerM (-(1 / 2 : ℂ)) hμ) (c * (s : ℂ))
            (Complex.mul_ofReal_mem_slitPlane hc hs)).deriv.differentiableAt.restrictScalars
              ℝ).comp s hlin
        have hholo : DifferentiableAt ℝ (fun r : ℝ ↦
            c * deriv (Complex.whittakerM (-(1 / 2 : ℂ)) (whittakerBW k κ)) (c * (r : ℂ))) s := by
          simpa [Function.comp_def] using hcomp.const_mul c
        exact hholo.congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr using (hM_has r hr).deriv)
      have hW_d : DifferentiableAt ℝ (deriv fW) s := by
        have hcomp : DifferentiableAt ℝ
            (deriv (Complex.whittakerWSlit (-(1 / 2 : ℂ)) (whittakerBW k κ)) ∘
              fun r : ℝ ↦ c * (r : ℂ)) s :=
          (((Complex.analyticOnNhd_whittakerWSlit (-(1 / 2 : ℂ)) (whittakerBW k κ))
            (c * (s : ℂ))
            (Complex.mul_ofReal_mem_slitPlane hc hs)).deriv.differentiableAt.restrictScalars
              ℝ).comp s hlin
        have hholo : DifferentiableAt ℝ (fun r : ℝ ↦
            c * deriv (Complex.whittakerWSlit (-(1 / 2 : ℂ)) (whittakerBW k κ))
              (c * (r : ℂ))) s := by
          simpa [Function.comp_def] using hcomp.const_mul c
        exact hholo.congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr using (hW_has r hr).deriv)
      exact (((hM_d.const_mul p.1).add (hW_d.const_mul p.2)).congr_of_eventuallyEq
        hev).differentiableWithinAt
    have hode := (Complex.whittakerODE_ray_Ioi_iff_existsUnique ha hμ hc hW1 hW2).mpr
      ⟨p, hW_eq, fun q hq ↦ by
        have h1 := Complex.eq_and_eq_of_eqOn_whittakerM_add_whittakerWSlit ha hμ hc
          (a := 1) (b := 2) zero_le_one one_lt_two fun r hr ↦
          (hq r (lt_trans zero_lt_one hr.1)).symm.trans (hW_eq r (lt_trans zero_lt_one hr.1))
        exact Prod.ext h1.1 h1.2⟩
    exact (chiPlus_iff_whittakerODE hm₀ hκ k χp).mpr ⟨hW1, hW2, hode⟩

/-- Exact Whittaker general-solution theorem (Eq. `eq:Whittakersolution`): every $C^2$ solution
$\chi_+(t)$ of Eq. `eq:chipartners` for `expMass m₀ κ` is uniquely spanned by
`Complex.whittakerM` and `Complex.whittakerWSlit` at `whittakerVar m₀ κ t`. -/
theorem chiPlus_eq_whittakerM_add_whittakerWSlit {m₀ κ : ℝ} (hm₀ : m₀ ≠ 0) (hκ : κ ≠ 0) (k : ℝ)
    {χp : ℝ → ℂ} (hp1 : Differentiable ℝ χp) (hp2 : Differentiable ℝ (deriv χp))
    (hode : ∀ t : ℝ, deriv (deriv χp) t +
      ((k : ℂ) ^ 2 + (expMass m₀ κ t : ℂ) ^ 2 -
        Complex.I * ((deriv (expMass m₀ κ) t : ℝ) : ℂ)) * χp t = 0) :
    ∃! p : ℂ × ℂ, ∀ t : ℝ,
      χp t = whittakerVar m₀ κ t ^ (-(1 / 2 : ℂ)) *
        (p.1 * Complex.whittakerM (-(1 / 2 : ℂ)) (whittakerBW k κ) (whittakerVar m₀ κ t) +
          p.2 * Complex.whittakerWSlit (-(1 / 2 : ℂ)) (whittakerBW k κ)
            (whittakerVar m₀ κ t)) :=
  (chiPlus_iff_existsUnique_whittaker hm₀ hκ k χp).mp ⟨hp1, hp2, hode⟩

end Papers.arxiv_2610_29998
