module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Meng, Yuzhou Tian, Bing Xie, Meirong
   Zhang, "Characterization of Maximizers for Sums of the First Two Eigenvalues of
   Sturm-Liouville Operators", arXiv:2603.06019, https://arxiv.org/abs/2603.06019v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_06019/README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.IntervalCases
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Hamiltonian Identity, Inhomogeneous ODE, and Periodic Ambrosetti Extension

Formalization of the Hamiltonian conservation law, the inhomogeneous second-order ODE satisfied
by `u_p = y_p^2 + z_p^2`, and the `1`-periodic Ambrosetti ODE extension for the critical systems
of `arXiv:2603.06019`.

## Main declarations

* `Papers.arxiv_2603_06019.hamiltonian_eq_const_of_criticalSystem`
* `Papers.arxiv_2603_06019.hamiltonian_eq_const_on_Ioo_of_criticalSystem`
* `Papers.arxiv_2603_06019.inhomogeneous_ode_of_criticalSystem`
* `Papers.arxiv_2603_06019.unitPeriodicExtend`
* `Papers.arxiv_2603_06019.periodic_unitPeriodicExtend`
* `Papers.arxiv_2603_06019.contDiff_unitPeriodicExtend`
* `Papers.arxiv_2603_06019.periodicExtension_ambrosetti`
* `Papers.arxiv_2603_06019.periodicExtension_ambrosetti_of_criticalSystem`
* `Papers.arxiv_2603_06019.not_continuous_unitPeriodicExtend_id`

## Source correspondence

* `sum-max-v1.tex`: `(H)` (`\label{H}`, line 515),
  `\label{inh1}` (`\label{ueq1}`–`\label{up1}`, lines 545–563), `\label{a-p}` (`\label{ueq}`,
  lines 568–575).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2603_06019

private lemma hasDerivAt_second_of_contDiffOn {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 2 f s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (deriv (deriv f) t) t :=
  ⟨((hf.differentiableOn (by norm_num) t ht).differentiableAt (hs.mem_nhds ht)).hasDerivAt,
    (((hf.deriv_of_isOpen hs (by norm_num)).differentiableOn one_ne_zero t ht).differentiableAt
      (hs.mem_nhds ht)).hasDerivAt⟩

private lemma eqOn_Icc_of_Ioo_continuousOn {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hg : ContinuousOn g (Icc (0 : ℝ) 1))
    (heq : EqOn f g (Ioo (0 : ℝ) 1)) : EqOn f g (Icc (0 : ℝ) 1) := fun t ht ↦ by
  have hcl : t ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ht
  have hne : (𝓝[Ioo (0 : ℝ) 1] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  exact tendsto_nhds_unique ((hf t ht).mono Ioo_subset_Icc_self)
    (((hg t ht).mono Ioo_subset_Icc_self).congr'
      (eventually_nhdsWithin_of_forall fun _ hs ↦ (heq hs).symm))

/-- **Hamiltonian conservation law on `[0, 1]`**: any `C^2` solution pair `(y, z)` of the
critical system on `[0, 1]` with Dirichlet data `y(0) = z(0) = 0` and `(y'(0), z'(0)) = (a, b)`
preserves `(y')^2 + (z')^2 + ξ y^2 + η z^2 - (1 / p^*) (y^2 + z^2)^{p^*} = a^2 + b^2`. -/
theorem hamiltonian_eq_const_of_criticalSystem {p_star ξ η a b : ℝ} (hp : 1 < p_star)
    {y z : ℝ → ℝ} (hy : ContDiffOn ℝ 2 y (Icc (0 : ℝ) 1)) (hz : ContDiffOn ℝ 2 z (Icc (0 : ℝ) 1))
    (hy0 : y 0 = 0) (hz0 : z 0 = 0)
    (hy0' : derivWithin y (Icc (0 : ℝ) 1) 0 = a) (hz0' : derivWithin z (Icc (0 : ℝ) 1) 0 = b)
    (hy_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (deriv y) t + ξ * y t - (y t ^ 2 + z t ^ 2) ^ (p_star - 1) * y t = 0)
    (hz_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (deriv z) t + η * z t - (y t ^ 2 + z t ^ 2) ^ (p_star - 1) * z t = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (derivWithin y (Icc (0 : ℝ) 1) t) ^ 2 + (derivWithin z (Icc (0 : ℝ) 1) t) ^ 2 +
      ξ * y t ^ 2 + η * z t ^ 2 - (1 / p_star) * (y t ^ 2 + z t ^ 2) ^ p_star = a ^ 2 + b ^ 2 := by
  let y' := derivWithin y (Icc (0 : ℝ) 1); let z' := derivWithin z (Icc (0 : ℝ) 1)
  let H : ℝ → ℝ := fun s ↦ y' s ^ 2 + z' s ^ 2 + ξ * y s ^ 2 + η * z s ^ 2 -
    (1 / p_star) * (y s ^ 2 + z s ^ 2) ^ p_star
  have hy'_c := hy.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  have hz'_c := hz.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  have hH_c : ContinuousOn H (Icc 0 1) := (((((hy'_c.pow 2).add (hz'_c.pow 2)).add
    (continuousOn_const.mul (hy.continuousOn.pow 2))).add (continuousOn_const.mul
    (hz.continuousOn.pow 2))).sub (continuousOn_const.mul (((hy.continuousOn.pow 2).add
    (hz.continuousOn.pow 2)).rpow_const fun _ _ ↦ Or.inr (by linarith))))
  have hH_d : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt H 0 s := fun s hs ↦ by
    obtain ⟨hy1, hy2⟩ := hasDerivAt_second_of_contDiffOn isOpen_Ioo (hy.mono Ioo_subset_Icc_self) hs
    obtain ⟨hz1, hz2⟩ := hasDerivAt_second_of_contDiffOn isOpen_Ioo (hz.mono Ioo_subset_Icc_self) hs
    have hy'_eq : y' =ᶠ[𝓝 s] deriv y := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with _ hr
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
    have hz'_eq : z' =ᶠ[𝓝 s] deriv z := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with _ hr
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)
    have hy1' : HasDerivAt y (y' s) s := by rwa [hy'_eq.eq_of_nhds]
    have hz1' : HasDerivAt z (z' s) s := by rwa [hz'_eq.eq_of_nhds]
    have hpow := (((Real.hasDerivAt_rpow_const (x := y s ^ 2 + z s ^ 2) (p := p_star)
      (Or.inr hp.le)).comp s ((hy1'.pow 2).add (hz1'.pow 2))).const_mul (1 / p_star))
    refine ((((((hy2.congr_of_eventuallyEq hy'_eq).pow 2).add
      ((hz2.congr_of_eventuallyEq hz'_eq).pow 2)).add ((hy1'.pow 2).const_mul ξ)).add
      ((hz1'.pow 2).const_mul η)).sub hpow).congr_deriv ?_
    have hp0 : p_star ≠ 0 := by linarith
    have hye := hy_eq s hs; have hze := hz_eq s hs
    calc 2 * y' s ^ (2 - 1) * deriv (deriv y) s + 2 * z' s ^ (2 - 1) * deriv (deriv z) s +
          ξ * (2 * y s ^ (2 - 1) * y' s) + η * (2 * z s ^ (2 - 1) * z' s) -
          1 / p_star * (p_star * (y s ^ 2 + z s ^ 2) ^ (p_star - 1) *
            (2 * y s ^ (2 - 1) * y' s + 2 * z s ^ (2 - 1) * z' s))
        = 2 * y' s * (deriv (deriv y) s + ξ * y s - (y s ^ 2 + z s ^ 2) ^ (p_star - 1) * y s) +
            2 * z' s * (deriv (deriv z) s + η * z s -
              (y s ^ 2 + z s ^ 2) ^ (p_star - 1) * z s) := by field_simp [hp0]; ring
      _ = 0 := by rw [hye, hze]; ring
  have hH_w : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H 0 (Icc 0 1) s :=
    fun s hs ↦ TauCeti.hasDerivWithinAt_Icc_of_continuousOn hH_c continuousOn_const hH_d hs
  exact (constant_of_has_deriv_right_zero hH_c (fun s hs ↦
    (hH_w s (mem_Icc_of_Ico hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)) t ht).trans
    (by simp [H, y', z', hy0', hz0', hy0, hz0, Real.zero_rpow (by linarith : p_star ≠ 0)])

/-- Interior `(0, 1)` form of `hamiltonian_eq_const_of_criticalSystem` using `deriv`. -/
theorem hamiltonian_eq_const_on_Ioo_of_criticalSystem {p_star ξ η a b : ℝ} (hp : 1 < p_star)
    {y z : ℝ → ℝ} (hy : ContDiffOn ℝ 2 y (Icc (0 : ℝ) 1)) (hz : ContDiffOn ℝ 2 z (Icc (0 : ℝ) 1))
    (hy0 : y 0 = 0) (hz0 : z 0 = 0)
    (hy0' : derivWithin y (Icc (0 : ℝ) 1) 0 = a) (hz0' : derivWithin z (Icc (0 : ℝ) 1) 0 = b)
    (hy_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (deriv y) t + ξ * y t - (y t ^ 2 + z t ^ 2) ^ (p_star - 1) * y t = 0)
    (hz_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (deriv z) t + η * z t - (y t ^ 2 + z t ^ 2) ^ (p_star - 1) * z t = 0)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (deriv y t) ^ 2 + (deriv z t) ^ 2 + ξ * y t ^ 2 + η * z t ^ 2 -
      (1 / p_star) * (y t ^ 2 + z t ^ 2) ^ p_star = a ^ 2 + b ^ 2 := by
  have h := hamiltonian_eq_const_of_criticalSystem hp hy hz hy0 hz0 hy0' hz0' hy_eq hz_eq
    (Ioo_subset_Icc_self ht)
  rwa [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
    derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at h

/-- Inhomogeneous linear and power ODE satisfied on `(0, 1)` by `u = y^2 + z^2` with
`q = -u^{p^* - 1}` and `h = 2 a^2 + 2 b^2 - 4 ξ y^2 - 4 η z^2`. -/
theorem inhomogeneous_ode_of_criticalSystem {p_star ξ η a b : ℝ} (hp : 1 < p_star)
    {y z : ℝ → ℝ} (hy : ContDiffOn ℝ 2 y (Icc (0 : ℝ) 1)) (hz : ContDiffOn ℝ 2 z (Icc (0 : ℝ) 1))
    (hy0 : y 0 = 0) (hz0 : z 0 = 0)
    (hy0' : derivWithin y (Icc (0 : ℝ) 1) 0 = a) (hz0' : derivWithin z (Icc (0 : ℝ) 1) 0 = b)
    (hy_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (deriv y) t + ξ * y t - (y t ^ 2 + z t ^ 2) ^ (p_star - 1) * y t = 0)
    (hz_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (deriv z) t + η * z t - (y t ^ 2 + z t ^ 2) ^ (p_star - 1) * z t = 0) :
    let u : ℝ → ℝ := fun t ↦ y t ^ 2 + z t ^ 2
    let q : ℝ → ℝ := fun t ↦ -(u t) ^ (p_star - 1)
    let h : ℝ → ℝ := fun t ↦ 2 * a ^ 2 + 2 * b ^ 2 - 4 * ξ * y t ^ 2 - 4 * η * z t ^ 2
    ∀ t ∈ Ioo (0 : ℝ) 1, deriv (deriv u) t + 2 * (1 + 1 / p_star) * q t * u t = h t ∧
      deriv (deriv u) t = 2 * (1 + 1 / p_star) * (u t) ^ p_star + h t := by
  intro u q h t ht
  have hham := hamiltonian_eq_const_on_Ioo_of_criticalSystem hp hy hz hy0 hz0 hy0' hz0'
    hy_eq hz_eq ht
  have hy_open := hy.mono Ioo_subset_Icc_self; have hz_open := hz.mono Ioo_subset_Icc_self
  have hdu_eq : deriv u =ᶠ[𝓝 t] fun s ↦ 2 * y s * deriv y s + 2 * z s * deriv z s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact ((((hasDerivAt_second_of_contDiffOn isOpen_Ioo hy_open hs).1.pow 2).add
      ((hasDerivAt_second_of_contDiffOn isOpen_Ioo hz_open hs).1.pow 2)).congr_deriv
      (by ring)).deriv
  obtain ⟨hy1, hy2⟩ := hasDerivAt_second_of_contDiffOn isOpen_Ioo hy_open ht
  obtain ⟨hz1, hz2⟩ := hasDerivAt_second_of_contDiffOn isOpen_Ioo hz_open ht
  have hdu2 : HasDerivAt (deriv u) (2 * (deriv y t ^ 2 + deriv z t ^ 2) +
      2 * y t * deriv (deriv y) t + 2 * z t * deriv (deriv z) t) t :=
    (((hy1.const_mul 2).mul hy2).add ((hz1.const_mul 2).mul hz2)).congr_of_eventuallyEq
      hdu_eq |>.congr_deriv (by ring)
  have hu_rpow : (u t) ^ (p_star - 1) * u t = (u t) ^ p_star := by
    rcases eq_or_lt_of_le (add_nonneg (sq_nonneg (y t)) (sq_nonneg (z t))) with hu0 | hupos
    · dsimp only [u]
      rw [← hu0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_mul]
    · conv_rhs => rw [show p_star = (p_star - 1) + 1 by ring, Real.rpow_add hupos, Real.rpow_one]
  have h2 : deriv (deriv u) t = 2 * (1 + 1 / p_star) * (u t) ^ p_star + h t := by
    rw [hdu2.deriv]
    have hvel : deriv y t ^ 2 + deriv z t ^ 2 =
        a ^ 2 + b ^ 2 - ξ * y t ^ 2 - η * z t ^ 2 + (1 / p_star) * (u t) ^ p_star := by
      dsimp only [u]; linarith
    have hy'' := hy_eq t ht; have hz'' := hz_eq t ht
    rw [hvel, show deriv (deriv y) t = (u t) ^ (p_star - 1) * y t - ξ * y t by dsimp [u]; linarith,
      show deriv (deriv z) t = (u t) ^ (p_star - 1) * z t - η * z t by dsimp [u]; linarith]
    dsimp only [u, h]; rw [← hu_rpow]; ring
  refine ⟨?_, h2⟩
  calc deriv (deriv u) t + 2 * (1 + 1 / p_star) * q t * u t
      = 2 * (1 + 1 / p_star) * u t ^ p_star + h t -
          2 * (1 + 1 / p_star) * (u t ^ (p_star - 1) * u t) := by rw [h2]; dsimp only [q]; ring
    _ = h t := by rw [hu_rpow]; ring

/-- The `1`-periodic extension of `f : ℝ → ℝ` defined by `t ↦ f (Int.fract t)`. -/
noncomputable def unitPeriodicExtend (f : ℝ → ℝ) (t : ℝ) : ℝ := f (Int.fract t)

/-- Definitional unfolding of `unitPeriodicExtend`. -/
theorem unitPeriodicExtend_def (f : ℝ → ℝ) (t : ℝ) :
    unitPeriodicExtend f t = f (Int.fract t) := (rfl)

/-- Pointwise evaluation of `unitPeriodicExtend`. -/
@[simp, grind =]
theorem unitPeriodicExtend_apply (f : ℝ → ℝ) (t : ℝ) :
    unitPeriodicExtend f t = f (Int.fract t) := (rfl)

/-- `unitPeriodicExtend f` is `1`-periodic on `ℝ`. -/
theorem periodic_unitPeriodicExtend (f : ℝ → ℝ) : Function.Periodic (unitPeriodicExtend f) 1 :=
  fun t ↦ by simp only [unitPeriodicExtend_apply, Int.fract_add_one]

/-- On `[0, 1)`, `unitPeriodicExtend f` agrees with `f`. -/
theorem eqOn_unitPeriodicExtend_Ico (f : ℝ → ℝ) : EqOn (unitPeriodicExtend f) f (Ico (0 : ℝ) 1) :=
  fun _ ht ↦ by simp only [unitPeriodicExtend_apply, Int.fract_eq_self.2 ht]

/-- On `[0, 1]`, `unitPeriodicExtend f` agrees with `f` when `f 0 = f 1`. -/
theorem eqOn_unitPeriodicExtend_Icc {f : ℝ → ℝ} (h01 : f 0 = f 1) :
    EqOn (unitPeriodicExtend f) f (Icc (0 : ℝ) 1) := fun t ht ↦ by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · exact eqOn_unitPeriodicExtend_Ico f ⟨ht.1, hlt⟩
  · simp [h01]

private lemma hasDerivAt_comp_add_one {f : ℝ → ℝ} {f' s : ℝ} (h : HasDerivAt f f' (s + 1)) :
    HasDerivAt (fun r ↦ f (r + 1)) f' s := by
  simpa [Function.comp_def] using h.comp s ((hasDerivAt_id s).add_const 1)

private lemma hasDerivWithinAt_comp_add_one {f : ℝ → ℝ} {f' : ℝ}
    (h : HasDerivWithinAt f f' (Icc 0 1) 1) :
    HasDerivWithinAt (fun r ↦ f (r + 1)) f' (Icc (-1 : ℝ) 0) 0 := by
  have h' : HasDerivWithinAt f f' (Icc 0 1) (0 + 1) := by simpa using h
  have hadd : HasDerivWithinAt (fun r : ℝ ↦ r + 1) 1 (Icc (-1 : ℝ) 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).add_const 1).hasDerivWithinAt
  simpa [Function.comp_def] using HasDerivWithinAt.comp (h₂ := f) (h := fun r : ℝ ↦ r + 1)
    0 h' hadd (fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩)

/-- On `[-1, 0)`, `unitPeriodicExtend f t` equals `f (t + 1)`. -/
theorem unitPeriodicExtend_eq_add_one {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ico (-1 : ℝ) 0) :
    unitPeriodicExtend f t = f (t + 1) := by
  rw [← periodic_unitPeriodicExtend f t]
  exact eqOn_unitPeriodicExtend_Ico f ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- If `f` is `C^n` on `[0, 1]` and its derivatives within `[0, 1]` up to order `n` match at `0`
and `1`, then `unitPeriodicExtend f` is globally `C^n` on `ℝ`. -/
theorem contDiff_unitPeriodicExtend {n : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ n f (Icc (0 : ℝ) 1))
    (hend : ∀ k ≤ n,
      iteratedDerivWithin k f (Icc (0 : ℝ) 1) 0 = iteratedDerivWithin k f (Icc (0 : ℝ) 1) 1) :
    ContDiff ℝ n (unitPeriodicExtend f) := by
  let g : ℝ → ℝ := fun s ↦ if s < 0 then f (s + 1) else f s
  let J : ℕ → ℝ → ℝ := fun k s ↦
    if s < 0 then iteratedDerivWithin k f (Icc 0 1) (s + 1) else iteratedDerivWithin k f (Icc 0 1) s
  have hcont : ∀ k ≤ n, ContinuousOn (J k) (Icc (-1 : ℝ) 1) := fun k hk ↦ by
    have hfk := hf.continuousOn_iteratedDerivWithin (mod_cast hk) (uniqueDiffOn_Icc zero_lt_one)
    have hL : ContinuousOn (J k) (Icc (-1 : ℝ) 0) :=
      (hfk.comp (Continuous.continuousOn (by fun_prop) : ContinuousOn (fun s : ℝ ↦ s + 1) _)
        fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩).congr fun s hs ↦ by
          rcases lt_or_eq_of_le hs.2 with hlt | rfl
          · simp [J, hlt]
          · simp [J, hend k hk]
    have hR : ContinuousOn (J k) (Icc (0 : ℝ) 1) :=
      hfk.congr fun s hs ↦ by simp [J, not_lt.2 hs.1]
    rw [← Icc_union_Icc_eq_Icc (b := (0 : ℝ)) (by norm_num) zero_le_one]
    exact hL.union_of_isClosed hR isClosed_Icc isClosed_Icc
  have hderiv : ∀ k < n, ∀ s ∈ Ioo (-1 : ℝ) 1, HasDerivAt (J k) (J (k + 1) s) s := by
    intro k hk s hs
    rcases lt_trichotomy s 0 with hs0 | rfl | hs0
    · have hd := hasDerivAt_comp_add_one (hf.hasDerivAt_iteratedDerivWithin (mod_cast hk)
        (Icc_mem_nhds (x := s + 1) (by linarith [hs.1]) (by linarith [hs0])))
      have hd' : HasDerivAt (fun r ↦ iteratedDerivWithin k f (Icc 0 1) (r + 1))
          (J (k + 1) s) s := by simpa [J, hs0] using hd
      refine hd'.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs.1 hs0] with r hr; simp [J, hr.2]
    · have hkc :=
        hf.continuousOn_iteratedDerivWithin (mod_cast hk.le) (uniqueDiffOn_Icc zero_lt_one)
      have hk1c := hf.continuousOn_iteratedDerivWithin (mod_cast hk) (uniqueDiffOn_Icc zero_lt_one)
      have hdk : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (iteratedDerivWithin k f (Icc 0 1))
          (iteratedDerivWithin (k + 1) f (Icc 0 1) r) r :=
        fun r hr ↦ hf.hasDerivAt_iteratedDerivWithin (mod_cast hk) (Icc_mem_nhds hr.1 hr.2)
      have hL0 := hasDerivWithinAt_comp_add_one
        (TauCeti.hasDerivWithinAt_Icc_of_continuousOn hkc hk1c hdk (right_mem_Icc.2 zero_le_one))
      have hL : HasDerivWithinAt (J k) (J (k + 1) 0) (Icc (-1 : ℝ) 0) 0 := by
        have hL1 : HasDerivWithinAt (fun r ↦ iteratedDerivWithin k f (Icc 0 1) (r + 1))
            (J (k + 1) 0) (Icc (-1 : ℝ) 0) 0 := by simpa [J, hend (k + 1) hk] using hL0
        refine hL1.congr (fun r hr ↦ ?_) (by simp [J, hend k hk.le])
        rcases lt_or_eq_of_le hr.2 with hlt | rfl
        · simp [J, hlt]
        · simp [J, hend k hk.le]
      have hR0 := TauCeti.hasDerivWithinAt_Icc_of_continuousOn hkc hk1c hdk
        (left_mem_Icc.2 zero_le_one)
      have hR1 : HasDerivWithinAt (iteratedDerivWithin k f (Icc 0 1))
          (J (k + 1) 0) (Icc 0 1) 0 := by simpa [J] using hR0
      have hR : HasDerivWithinAt (J k) (J (k + 1) 0) (Icc (0 : ℝ) 1) 0 :=
        hR1.congr (fun r hr ↦ by simp [J, not_lt.2 hr.1]) (by simp [J])
      have hU := hL.union hR
      rw [Icc_union_Icc_eq_Icc (by norm_num) zero_le_one] at hU
      exact hU.hasDerivAt (Icc_mem_nhds (by norm_num) zero_lt_one)
    · have hd := hf.hasDerivAt_iteratedDerivWithin (mod_cast hk) (Icc_mem_nhds hs0 hs.2)
      have hd' : HasDerivAt (iteratedDerivWithin k f (Icc 0 1)) (J (k + 1) s) s := by
        simpa [J, not_lt.2 hs0.le] using hd
      refine hd'.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs0 hs.2] with r hr; simp [J, not_lt.2 hr.1.le]
  have hg_on : ContDiffOn ℝ n g (Icc (-1 : ℝ) 1) :=
    TauCeti.contDiffOn_Icc_of_continuous_jet (J := J) (fun _ _ ↦ by simp [J, g]) hcont hderiv
  have hper_ext : ContDiffAt ℝ n (unitPeriodicExtend f) 0 := by
    refine ((hg_on.contDiffWithinAt (mem_Icc.2 ⟨by norm_num, zero_le_one⟩)).contDiffAt
      (Icc_mem_nhds (by norm_num) zero_lt_one)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with s hs
    by_cases hs0 : s < 0
    · rw [unitPeriodicExtend_eq_add_one ⟨hs.1.le, hs0⟩]; simp [g, hs0]
    · rw [eqOn_unitPeriodicExtend_Ico f ⟨not_lt.1 hs0, hs.2⟩]; simp [g, hs0]
  rw [contDiff_iff_contDiffAt]; intro t
  have hfract : 0 ≤ Int.fract t ∧ Int.fract t < 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  rcases eq_or_lt_of_le hfract.1 with h0 | hpos
  · have hcomp : unitPeriodicExtend f =ᶠ[𝓝 t] fun s ↦ unitPeriodicExtend f (s - ⌊t⌋) :=
      .of_forall fun s ↦ by
        have h := (periodic_unitPeriodicExtend f).int_mul (-⌊t⌋) s
        simpa [sub_eq_add_neg, mul_comm] using h.symm
    have ht_eq : t - (⌊t⌋ : ℝ) = 0 := by rw [← Int.fract, ← h0]
    have hsub : ContDiffAt ℝ n (fun s : ℝ ↦ s - (⌊t⌋ : ℝ)) t :=
      contDiffAt_id.sub contDiffAt_const
    have hshift : ContDiffAt ℝ n (fun s ↦ unitPeriodicExtend f (s - ⌊t⌋)) t :=
      (ht_eq ▸ hper_ext).comp (g := unitPeriodicExtend f) t hsub
    exact hshift.congr_of_eventuallyEq hcomp
  · have hopen : Ioo (⌊t⌋ : ℝ) (⌊t⌋ + 1 : ℝ) ∈ 𝓝 t := by
      rw [Int.fract] at hpos hfract; exact Ioo_mem_nhds (by linarith) (by linarith [hfract.2])
    have hf_at : ContDiffAt ℝ n f (t - (⌊t⌋ : ℝ)) := by
      rw [← Int.fract]
      exact (hf.contDiffWithinAt (Ico_subset_Icc_self hfract)).contDiffAt
        (Icc_mem_nhds hpos hfract.2)
    have hsub : ContDiffAt ℝ n (fun s : ℝ ↦ s - (⌊t⌋ : ℝ)) t :=
      contDiffAt_id.sub contDiffAt_const
    have hshift : ContDiffAt ℝ n (fun s ↦ f (s - ⌊t⌋)) t := hf_at.comp (g := f) t hsub
    refine hshift.congr_of_eventuallyEq ?_
    filter_upwards [hopen] with s hs
    have hper : unitPeriodicExtend f s = unitPeriodicExtend f (s - ⌊t⌋) := by
      have h := (periodic_unitPeriodicExtend f).int_mul (-⌊t⌋) s
      simpa [sub_eq_add_neg, mul_comm] using h.symm
    rw [hper, eqOn_unitPeriodicExtend_Ico f ⟨by linarith [hs.1], by linarith [hs.2]⟩]

/-- Periodic Ambrosetti-type ODE extension: any `C^2` solution `u` on `[0, 1]` satisfying
`u(0) = u(1) = 0`, `u'(0) = u'(1) = 0`, and `u'' = 2 (1 + 1 / p^*) |u|^{p^*} + h` with
`h(0) = h(1)` extends `1`-periodically to a global `C^2` solution on `ℝ`. -/
theorem periodicExtension_ambrosetti {p_star : ℝ} (hp : 1 < p_star) {u h : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1)) (hh : ContinuousOn h (Icc (0 : ℝ) 1))
    (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hu0' : derivWithin u (Icc (0 : ℝ) 1) 0 = 0) (hu1' : derivWithin u (Icc (0 : ℝ) 1) 1 = 0)
    (hh01 : h 0 = h 1)
    (hu_ode : ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (deriv u) t = 2 * (1 + 1 / p_star) * |u t| ^ p_star + h t) :
    Function.Periodic (unitPeriodicExtend u) 1 ∧ ContDiff ℝ 2 (unitPeriodicExtend u) ∧
    ∀ t : ℝ, deriv (deriv (unitPeriodicExtend u)) t -
      2 * (1 + 1 / p_star) * |unitPeriodicExtend u t| ^ p_star = unitPeriodicExtend h t := by
  have hu2_c : ContinuousOn (iteratedDerivWithin 2 u (Icc 0 1)) (Icc 0 1) :=
    hu.continuousOn_iteratedDerivWithin (m := 2) le_rfl (uniqueDiffOn_Icc zero_lt_one)
  have hrhs_c : ContinuousOn (fun t ↦ 2 * (1 + 1 / p_star) * |u t| ^ p_star + h t) (Icc 0 1) :=
    (continuousOn_const.mul (hu.continuousOn.abs.rpow_const fun _ _ ↦ Or.inr (by linarith))).add hh
  have heq_Icc := eqOn_Icc_of_Ioo_continuousOn hu2_c hrhs_c fun t ht ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hu.contDiffWithinAt (Ioo_subset_Icc_self ht)).contDiffAt (Icc_mem_nhds ht.1 ht.2))
      (Ioo_subset_Icc_self ht), iteratedDeriv_succ, iteratedDeriv_one]
    exact hu_ode t ht
  have hend : ∀ k ≤ 2,
      iteratedDerivWithin k u (Icc (0 : ℝ) 1) 0 = iteratedDerivWithin k u (Icc (0 : ℝ) 1) 1 := by
    intro k hk; interval_cases k
    · simp [hu0, hu1]
    · simp [iteratedDerivWithin_one, hu0', hu1']
    · rw [heq_Icc (left_mem_Icc.2 zero_le_one), heq_Icc (right_mem_Icc.2 zero_le_one)]
      simp [hu0, hu1, hh01, Real.zero_rpow (by linarith : p_star ≠ 0)]
  have hU_c2 := contDiff_unitPeriodicExtend hu hend
  have hH_c0 := contDiff_unitPeriodicExtend (contDiffOn_zero.2 hh) fun k hk ↦ by
    obtain rfl : k = 0 := Nat.le_zero.1 hk; simp [hh01]
  have hLHS_cont : Continuous fun t ↦ deriv (deriv (unitPeriodicExtend u)) t -
      2 * (1 + 1 / p_star) * |unitPeriodicExtend u t| ^ p_star := by
    have h2 : Continuous (deriv (deriv (unitPeriodicExtend u))) := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using
        hU_c2.continuous_iteratedDeriv (m := 2) (by norm_num)
    exact h2.sub (continuous_const.mul (hU_c2.continuous.abs.rpow_const fun _ ↦
      Or.inr (by linarith [hp])))
  refine ⟨periodic_unitPeriodicExtend u, hU_c2, fun t ↦ ?_⟩
  have h_Ioo : ∀ s ∈ Ioo (0 : ℝ) 1, deriv (deriv (unitPeriodicExtend u)) s -
      2 * (1 + 1 / p_star) * |unitPeriodicExtend u s| ^ p_star = unitPeriodicExtend h s :=
    fun s hs ↦ by
      have heq_nhds : unitPeriodicExtend u =ᶠ[𝓝 s] u := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
        exact eqOn_unitPeriodicExtend_Ico u (Ioo_subset_Ico_self hr)
      rw [heq_nhds.deriv.deriv.eq_of_nhds, eqOn_unitPeriodicExtend_Ico u (Ioo_subset_Ico_self hs),
        eqOn_unitPeriodicExtend_Ico h (Ioo_subset_Ico_self hs), hu_ode s hs]; ring
  have h_nonint : ∀ s : ℝ, Int.fract s ≠ 0 → deriv (deriv (unitPeriodicExtend u)) s -
      2 * (1 + 1 / p_star) * |unitPeriodicExtend u s| ^ p_star = unitPeriodicExtend h s :=
    fun s hs ↦ by
    have h1 := (((periodic_unitPeriodicExtend u).deriv.deriv).int_mul (-⌊s⌋) s).symm
    have h2 := ((periodic_unitPeriodicExtend u).int_mul (-⌊s⌋) s).symm
    have h3 := ((periodic_unitPeriodicExtend h).int_mul (-⌊s⌋) s).symm
    have harg : s + (-(⌊s⌋ : ℝ)) * 1 = Int.fract s := by rw [Int.fract]; ring
    simp only [Int.cast_neg, harg] at h1 h2 h3; rw [h1, h2, h3]
    exact h_Ioo _ ⟨lt_of_le_of_ne (Int.fract_nonneg s) hs.symm, Int.fract_lt_one s⟩
  by_cases ht_int : Int.fract t = 0
  · have hseq : Tendsto (fun k : ℕ ↦ t + ((k : ℝ) + 2)⁻¹) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).add (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    refine tendsto_nhds_unique (hLHS_cont.continuousAt.tendsto.comp hseq)
      ((hH_c0.continuous.continuousAt.tendsto.comp hseq).congr' (.of_forall fun k ↦ ?_))
    have hk_pos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
    have hk_lt : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by norm_cast; omega)
    have ht_eq : (⌊t⌋ : ℝ) = t := by linarith [Int.self_sub_fract t]
    refine (h_nonint _ ?_).symm; dsimp only
    rw [show t + ((k : ℝ) + 2)⁻¹ = ((k : ℝ) + 2)⁻¹ + (⌊t⌋ : ℝ) by linarith,
      Int.fract_add_intCast, Int.fract_eq_self.2 ⟨hk_pos.le, hk_lt⟩]; exact hk_pos.ne'
  · exact h_nonint t ht_int

/-- Direct periodic Ambrosetti extension from a critical system `(y, z)` vanishing at `0` and
`1`. -/
theorem periodicExtension_ambrosetti_of_criticalSystem {p_star ξ η a b : ℝ} (hp : 1 < p_star)
    {y z : ℝ → ℝ} (hy : ContDiffOn ℝ 2 y (Icc (0 : ℝ) 1)) (hz : ContDiffOn ℝ 2 z (Icc (0 : ℝ) 1))
    (hy0 : y 0 = 0) (hy1 : y 1 = 0) (hz0 : z 0 = 0) (hz1 : z 1 = 0)
    (hy0' : derivWithin y (Icc (0 : ℝ) 1) 0 = a) (hz0' : derivWithin z (Icc (0 : ℝ) 1) 0 = b)
    (hy_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (deriv y) t + ξ * y t - (y t ^ 2 + z t ^ 2) ^ (p_star - 1) * y t = 0)
    (hz_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (deriv z) t + η * z t - (y t ^ 2 + z t ^ 2) ^ (p_star - 1) * z t = 0) :
    let u : ℝ → ℝ := fun t ↦ y t ^ 2 + z t ^ 2
    let h : ℝ → ℝ := fun t ↦ 2 * a ^ 2 + 2 * b ^ 2 - 4 * ξ * y t ^ 2 - 4 * η * z t ^ 2
    Function.Periodic (unitPeriodicExtend u) 1 ∧ ContDiff ℝ 2 (unitPeriodicExtend u) ∧
    ∀ t : ℝ, deriv (deriv (unitPeriodicExtend u)) t -
      2 * (1 + 1 / p_star) * |unitPeriodicExtend u t| ^ p_star = unitPeriodicExtend h t := by
  intro u h
  have hu_der : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (2 * y t * derivWithin y (Icc 0 1) t +
      2 * z t * derivWithin z (Icc 0 1) t) (Icc 0 1) t := fun t ht ↦ by
    convert (((hy.differentiableOn (by norm_num)) t ht).hasDerivWithinAt.pow 2).add
      (((hz.differentiableOn (by norm_num)) t ht).hasDerivWithinAt.pow 2) using 1; ring
  have hu0' : derivWithin u (Icc 0 1) 0 = 0 := by
    rw [(hu_der 0 (left_mem_Icc.2 zero_le_one)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one _ (left_mem_Icc.2 zero_le_one))]; simp [hy0, hz0]
  have hu1' : derivWithin u (Icc 0 1) 1 = 0 := by
    rw [(hu_der 1 (right_mem_Icc.2 zero_le_one)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one _ (right_mem_Icc.2 zero_le_one))]; simp [hy1, hz1]
  refine periodicExtension_ambrosetti hp ((hy.pow 2).add (hz.pow 2))
    ((continuousOn_const.sub (continuousOn_const.mul (hy.continuousOn.pow 2))).sub
      (continuousOn_const.mul (hz.continuousOn.pow 2)))
    (by simp [u, hy0, hz0]) (by simp [u, hy1, hz1]) hu0' hu1'
    (by dsimp only [h]; simp [hy0, hy1, hz0, hz1])
    fun t ht ↦ ?_
  rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact (inhomogeneous_ode_of_criticalSystem hp hy hz hy0 hz0 hy0' hz0' hy_eq hz_eq t ht).2

/-- Sharpness witness for `contDiff_unitPeriodicExtend`: when endpoint values fail to match
(`0 ≠ 1`), `unitPeriodicExtend id` is discontinuous. -/
theorem not_continuous_unitPeriodicExtend_id : ¬ Continuous (unitPeriodicExtend id) := by
  intro hcont
  have hleft : Tendsto (fun n : ℕ ↦ unitPeriodicExtend id (-((n : ℝ) + 2)⁻¹)) atTop (𝓝 0) :=
    by simpa [Function.comp_def] using hcont.continuousAt.tendsto.comp (by
      simpa using (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).neg :
      Tendsto (fun n : ℕ ↦ -((n : ℝ) + 2)⁻¹) atTop (𝓝 0))
  have hval : Tendsto (fun n : ℕ ↦ unitPeriodicExtend id (-((n : ℝ) + 2)⁻¹)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    refine h1.congr' (.of_forall fun n ↦ ?_)
    have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    have hlt : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by norm_cast; omega)
    dsimp only; rw [unitPeriodicExtend_eq_add_one ⟨by linarith, by linarith⟩, id_eq]; ring
  exact zero_ne_one (tendsto_nhds_unique hleft hval)

end Papers.arxiv_2603_06019
