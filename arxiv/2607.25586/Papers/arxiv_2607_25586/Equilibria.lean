module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Wang, Leonardo Cianfanelli, Giacomo
   Como, Wenjun Mei, "A Minimal Dynamical Model for Incubation-Outbreak Transitions in Social
   Norm Diffusion", arXiv:2607.25586 (v1), https://arxiv.org/abs/2607.25586v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2607_25586.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Incubation-Outbreak Social Norm Diffusion Model: Equilibria and Stability

Formalization of the equilibrium classification and local stability analysis for the time-rescaled
two-dimensional social norm diffusion model (`arXiv:2607.25586v1`), proved under standard Lean
axioms:

1. **Equilibrium set characterization**: below or at threshold (`0 < β ≤ γ`), the equilibria in
   `stateSet` form the zero-advocacy segment `{(x, 0) ∈ stateSet}`; above threshold (`0 < γ < β`),
   a unique endemic equilibrium `(1, 1 - γ / β)` bifurcates into `stateSet`.
2. **Lyapunov stability and non-asymptotic stability of the zero-advocacy branch**: every
   `(xStar, 0)` with `xStar < γ / β` is Lyapunov stable in `ℝ × ℝ` and on `stateSet` via an
   explicit exponential barrier estimate; at threshold `β = γ`, `(1, 0)` is Lyapunov stable on
   `stateSet` by monotonicity; no zero-advocacy equilibrium in `stateSet` is asymptotically stable.
3. **Instability above threshold**: for `0 < γ < β`, every zero-advocacy equilibrium `(xStar, 0)`
   with `γ / β ≤ xStar ≤ 1` fails Lyapunov stability both on `stateSet` and in `ℝ × ℝ` (including
   the non-hyperbolic bifurcation point `(γ / β, 0)`).
4. **Local asymptotic stability of the endemic equilibrium**: for `0 < γ < β`, the Jacobian matrix
   at `(1, 1 - γ / β)` is Hurwitz (`trace < 0`, `det > 0`), yielding local asymptotic stability
   in `ℝ × ℝ` and on `stateSet`.

## Main declarations

* `equilibriumSet`, `equilibriumSet_eq_of_le`, `equilibriumSet_eq_of_gt`: equilibrium set in
  `stateSet` below/at and above the threshold `β = γ`.
* `isLyapunovStable_of_lt_div`, `isLyapunovStableOn_of_lt_div`,
  `isLyapunovStableOn_one_zero_of_eq`: Lyapunov stability of `(xStar, 0)` for `xStar < γ / β`
  and of `(1, 0)` at `β = γ`.
* `not_isLocallyAsymptoticallyStable_zero_snd`, `not_isAsympStableOn_zero_snd`: failure of
  asymptotic stability along the continuum of zero-advocacy equilibria.
* `not_isLyapunovStableOn_of_div_le`, `not_isLyapunovStable_of_div_le`: instability of
  `[(γ / β, 0), (1, 0)]` for `γ < β`.
* `jacobianMatrix`, `hasFDerivAt_normField`, `isLocallyAsymptoticallyStable_endemic`,
  `isAsympStableOn_endemic`: Jacobian linearization and asymptotic stability of `(1, 1 - γ / β)`.
* `equilibria_below_threshold`, `equilibria_above_threshold`: bundled stability classifications.

## Source correspondence

* Source: `draft_R2.tex` (`arXiv:2607.25586v1`).
* Section 3 (`\label{sec:basic}`, `\eqref{eq:stable_below}`,
  `\eqref{eq:J0}`, `\eqref{eq:stable}`, `\eqref{eq:unstable}`, `\eqref{eq:as_stable}`):
  `equilibriumSet`, `equilibriumSet_eq_of_le`, `equilibriumSet_eq_of_gt`,
  `isLyapunovStableOn_of_lt_div`, `isLyapunovStableOn_one_zero_of_eq`,
  `not_isAsympStableOn_zero_snd`, `not_isLyapunovStableOn_of_div_le`,
  `jacobianMatrix`, `hasFDerivAt_normField`, `isLocallyAsymptoticallyStable_endemic`,
  `isAsympStableOn_endemic`, `equilibria_below_threshold`, `equilibria_above_threshold`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped intervalIntegral Topology

namespace Papers.arxiv_2607_25586

private lemma hasDerivAt_fst_comp {p : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (hd : HasDerivAt p v t) : HasDerivAt (fun s ↦ (p s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd

private lemma hasDerivAt_snd_comp {p : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (hd : HasDerivAt p v t) : HasDerivAt (fun s ↦ (p s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd

private lemma isLyapunovStableOn_of_isLyapunovStable {v : ℝ × ℝ → ℝ × ℝ} {X : Set (ℝ × ℝ)}
    {xStar : ℝ × ℝ} (h : ODE.IsLyapunovStable v xStar) :
    ODE.IsLyapunovStableOn v X xStar := by
  intro ε hε
  obtain ⟨δ, hδ, hstab⟩ := h.norm_lt_of_global hε
  refine ⟨δ, hδ, fun x₀ _ hdist x hx t ht ↦ ?_⟩
  rw [dist_eq_norm]
  refine hstab x (hx.apply_zero ▸ hx.mono_domain (subset_univ X)) ?_ t ht
  simpa only [hx.apply_zero, dist_eq_norm] using hdist

private lemma isAsympStableOn_of_isLocallyAsymptoticallyStable {v : ℝ × ℝ → ℝ × ℝ}
    {X : Set (ℝ × ℝ)} {xStar : ℝ × ℝ} (h : ODE.IsLocallyAsymptoticallyStable v xStar) :
    ODE.IsAsympStableOn v X xStar := by
  refine ⟨isLyapunovStableOn_of_isLyapunovStable h.1, ?_⟩
  obtain ⟨δ, hδ, hattr⟩ := h.2
  refine ⟨δ, hδ, fun x₀ _ hdist x hx ↦ ?_⟩
  refine hattr x (hx.apply_zero ▸ hx.mono_domain (subset_univ X)) ?_
  simpa only [hx.apply_zero, dist_eq_norm] using hdist

private lemma exists_first_exit_Icc {φ : ℝ → ℝ} {t r : ℝ} (ht : 0 ≤ t)
    (hφ : ContinuousOn φ (Icc 0 t)) (h0 : φ 0 < r) (ht_ge : r ≤ φ t) :
    ∃ tstar ∈ Ioc 0 t, φ tstar = r ∧ ∀ s ∈ Icc 0 tstar, φ s ≤ r := by
  let A : Set ℝ := {s ∈ Icc 0 t | r ≤ φ s}
  let tstar := sInf A
  have hmem : tstar ∈ A :=
    (hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ⟨ht, le_rfl⟩, ht_ge⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hpos : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦ by linarith [h ▸ hmem.2]
  have hlt : ∀ s ∈ Ico 0 tstar, φ s < r := fun s hs ↦ by_contra fun hnot ↦
    not_le_of_gt hs.2 (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
      ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hnot⟩)
  have hle : φ tstar ≤ r := by
    have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hpos]
      infer_instance
    exact le_of_tendsto
      ((hφ tstar hmem.1).mono fun s (hs : s ∈ Ico 0 tstar) ↦ ⟨hs.1, hs.2.le.trans hmem.1.2⟩)
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt s hs).le)
  have heq : φ tstar = r := le_antisymm hle hmem.2
  refine ⟨tstar, ⟨hpos, hmem.1.2⟩, heq, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.2 with rfl | hlt_s
  · exact heq.le
  · exact (hlt s ⟨hs.1, hlt_s⟩).le

/-! ## 1. Equilibrium Set Characterization -/

section EquilibriumSet

/-- Equilibrium set of the normalized social norm diffusion vector field `normField β γ` inside
the physical state triangle `stateSet`. -/
def equilibriumSet (β γ : ℝ) : Set (ℝ × ℝ) := {p ∈ stateSet | normField β γ p = 0}

/-- Defining equality for `equilibriumSet`. -/
theorem equilibriumSet_def (β γ : ℝ) :
    equilibriumSet β γ = {p ∈ stateSet | normField β γ p = 0} := rfl

@[simp, grind =]
theorem mem_equilibriumSet_iff {β γ : ℝ} {p : ℝ × ℝ} :
    p ∈ equilibriumSet β γ ↔ p ∈ stateSet ∧ normField β γ p = 0 := Iff.rfl

/-- Below or at the threshold (`0 < β`, `0 < γ`, `β ≤ γ`), the equilibrium set in `stateSet`
consists precisely of the zero-advocacy segment `{(x, 0) ∈ stateSet}`. -/
theorem equilibriumSet_eq_of_le {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hle : β ≤ γ) :
    equilibriumSet β γ = {p ∈ stateSet | p.2 = 0} := by
  ext ⟨x, y⟩
  simp only [mem_equilibriumSet_iff, mem_ofPred_eq, normField_apply, Prod.mk_eq_zero]
  refine ⟨fun ⟨hp, h1, h2⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hy⟩ ↦ ⟨hp, by simp [hy], by simp [hy]⟩⟩
  by_contra hy0
  have hy_pos : 0 < y := lt_of_le_of_ne hp.1 (Ne.symm hy0)
  rcases mul_eq_zero.mp h1 with h1x | hy
  · have hx1 : x = 1 := by linarith
    rw [hx1] at h2
    rcases eq_or_lt_of_le hle with rfl | hlt_bg
    · have hneg : β * (1 - y) * y - β * y = -(β * y ^ 2) := by ring
      rw [hneg] at h2
      nlinarith [sq_pos_of_pos hy_pos, hγ]
    · have hle1 : β * (1 - y) ≤ β := mul_le_of_le_one_right hβ.le (by linarith)
      nlinarith
  · exact hy0 hy

/-- Above the threshold (`0 < γ`, `γ < β`), the equilibrium set in `stateSet` consists of the
zero-advocacy segment `{(x, 0) ∈ stateSet}` together with the unique endemic equilibrium
`(1, 1 - γ / β)`. -/
theorem equilibriumSet_eq_of_gt {β γ : ℝ} (hγ : 0 < γ) (hgt : γ < β) :
    equilibriumSet β γ = {p ∈ stateSet | p.2 = 0} ∪ {(1, 1 - γ / β)} := by
  have hβ : 0 < β := hγ.trans hgt
  ext ⟨x, y⟩
  simp only [mem_equilibriumSet_iff, mem_union, mem_ofPred_eq, mem_singleton_iff,
    normField_apply, Prod.mk_eq_zero, Prod.mk.injEq]
  constructor
  · rintro ⟨hp, h1, h2⟩
    rcases mul_eq_zero.mp h1 with h1x | hy
    · have hx1 : x = 1 := by linarith
      rw [hx1] at h2
      have hfac : (β * (1 - y) - γ) * y = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hby | hy0
      · right
        refine ⟨hx1, ?_⟩
        field_simp [hβ.ne']
        linarith
      · left
        exact ⟨hp, hy0⟩
    · left
      exact ⟨hp, hy⟩
  · rintro (⟨hp, hy⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hp, by simp [hy], by simp [hy]⟩
    · refine ⟨⟨sub_nonneg.mpr ((div_le_one hβ).mpr hgt.le), ?_, le_rfl⟩,
        by simp, ?_⟩
      · have hpos : 0 < γ / β := div_pos hγ hβ
        linarith
      · field_simp [hβ.ne']
        ring

end EquilibriumSet

/-! ## 2. Lyapunov Stability and Non-Asymptotic Stability of Zero-Advocacy Equilibria -/

section ZeroAdvocacyStability

/-- Every zero-advocacy equilibrium `(xStar, 0)` with `xStar < γ / β` (`0 < β`, `0 < γ`) is
Lyapunov stable in `ℝ × ℝ`. -/
theorem isLyapunovStable_of_lt_div {β γ xStar : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hlt : xStar < γ / β) :
    ODE.IsLyapunovStable (normField β γ) (xStar, 0) := by
  have hbx : β * xStar < γ := mul_comm β xStar ▸ (lt_div_iff₀ hβ).mp hlt
  have hγ_nonneg : 0 ≤ γ := hγ.le
  refine ⟨by ext <;> simp [normField_apply], fun ε hε ↦ ?_⟩
  let η : ℝ := (γ - β * xStar) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  let r : ℝ := min (ε / 2) (η / (2 * β))
  have hr : 0 < r := lt_min (half_pos hε) (div_pos hη (by positivity))
  have hr_eps : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hr_eta : 2 * β * r ≤ η := by
    have h1 : r ≤ η / (2 * β) := min_le_right _ _
    have h2 : 0 < 2 * β := by positivity
    calc
      2 * β * r ≤ 2 * β * (η / (2 * β)) := by gcongr
      _ = η := mul_div_cancel₀ η h2.ne'
  let M : ℝ := 1 + |xStar| + r
  have hM : 0 < M := by positivity
  let δ : ℝ := r * η / (2 * (M + η))
  have hδ : 0 < δ := by positivity
  have hδ_lt_r : δ < r := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * (M + η))]
    nlinarith [abs_nonneg xStar]
  refine ⟨δ, hδ, fun T hT p hp h0 t ht ↦ ?_⟩
  suffices hlt_r : ‖p t - (xStar, 0)‖ < r from hlt_r.trans hr_eps
  by_contra hnot
  obtain ⟨tstar, htstar, htstar_eq, hbefore⟩ :=
    exists_first_exit_Icc (φ := fun s ↦ ‖p s - (xStar, 0)‖) ht.1
      ((hp.continuousOn.mono (Icc_subset_Icc_right ht.2)).sub continuousOn_const).norm
      (h0.trans hδ_lt_r) (not_lt.mp hnot)
  have hp_sub : ODE.IsLocalForwardODESol (normField β γ) univ (p 0) tstar p :=
    hp.restrict_Icc htstar.1.le (htstar.2.trans ht.2)
  have hcomp_bound : ∀ s ∈ Icc 0 tstar,
      |(p s).1 - xStar| ≤ r ∧ |(p s).2| ≤ r := fun s hs ↦ by
    have hnorm := hbefore s hs
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
    simpa using hnorm
  have hrate : ∀ s ∈ Icc 0 tstar, β * ((p s).1 - (p s).2) - γ ≤ -η := fun s hs ↦ by
    obtain ⟨hx_b, hy_b⟩ := hcomp_bound s hs
    have h1 : (p s).1 - xStar ≤ r := (abs_le.mp hx_b).2
    have h2 : -r ≤ (p s).2 := (abs_le.mp hy_b).1
    have h3 : (p s).1 - (p s).2 - xStar ≤ 2 * r := by linarith
    have h4 : β * ((p s).1 - (p s).2 - xStar) ≤ β * (2 * r) :=
      mul_le_mul_of_nonneg_left h3 hβ.le
    rw [mul_sub] at h4
    dsimp [η] at hr_eta ⊢
    linarith [hr_eta, show β * (2 * r) = 2 * β * r by ring]
  have hsnd_bound : ∀ s ∈ Icc 0 tstar, |(p s).2| ≤ |(p 0).2| * Real.exp (-η * s) := by
    intro s hs
    rw [snd_eq_mul_exp_of_localSol hp_sub s hs, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    have hcont : ContinuousOn (fun τ ↦ β * ((p τ).1 - (p τ).2) - γ) (Icc 0 s) :=
      ((continuousOn_const.mul (hp_sub.continuousOn.fst.sub hp_sub.continuousOn.snd)).sub
        continuousOn_const).mono (Icc_subset_Icc_right hs.2)
    have hint := intervalIntegral.integral_mono_on hs.1
      (hcont.intervalIntegrable_of_Icc hs.1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ -η) volume 0 s)
      fun τ hτ ↦ hrate τ ⟨hτ.1, hτ.2.trans hs.2⟩
    simpa [mul_comm] using hint
  let B : ℝ → ℝ := fun s ↦ (M / η) * |(p 0).2| * Real.exp (-η * s)
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (-M * |(p 0).2| * Real.exp (-η * s)) s := fun s ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-η * u)) (Real.exp (-η * s) * (-η)) s := by
      simpa using ((hasDerivAt_id' s).const_mul (-η)).exp
    convert hexp.const_mul ((M / η) * |(p 0).2|) using 1
    field_simp [hη.ne']
  have hfst_bound_in : ∀ s ∈ Ioo 0 tstar,
      |(1 - (p s).1) * (p s).2| ≤ M * |(p 0).2| * Real.exp (-η * s) := fun s hs ↦ by
    have hs_icc := Ioo_subset_Icc_self hs
    obtain ⟨hx_b, _⟩ := hcomp_bound s hs_icc
    have h1x : |1 - (p s).1| ≤ M := by
      have hsub1 : |(1 : ℝ) - xStar| ≤ 1 + |xStar| := by
        simpa using abs_sub (1 : ℝ) xStar
      have hsub2 : |1 - (p s).1| ≤ |1 - xStar| + |(p s).1 - xStar| := by
        simpa [sub_sub_sub_cancel_right] using abs_sub (1 - xStar) ((p s).1 - xStar)
      dsimp [M]
      linarith
    rw [abs_mul]
    calc
      |1 - (p s).1| * |(p s).2| ≤ M * (|(p 0).2| * Real.exp (-η * s)) :=
        mul_le_mul h1x (hsnd_bound s hs_icc) (abs_nonneg _) hM.le
      _ = M * |(p 0).2| * Real.exp (-η * s) := by ring
  have hup_anti : AntitoneOn (fun s ↦ (p s).1 + B s) (Icc 0 tstar) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 tstar)
      (f' := fun s ↦ (normField β γ (p s)).1 + (-M * |(p 0).2| * Real.exp (-η * s)))
      (hp_sub.continuousOn.fst.add (fun s _ ↦ (hB_deriv s).continuousAt.continuousWithinAt))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hs' : s ∈ Ioo 0 tstar := by simpa only [interior_Icc] using hs
      have hd := (hasDerivAt_fst_comp (hp_sub.hasDerivAt hs')).add (hB_deriv s)
      exact hd.hasDerivWithinAt
    · have hs' : s ∈ Ioo 0 tstar := by simpa only [interior_Icc] using hs
      have hle := (abs_le.mp (hfst_bound_in s hs')).2
      simp only [normField_apply]
      linarith
  have hlow_mono : MonotoneOn (fun s ↦ (p s).1 - B s) (Icc 0 tstar) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 tstar)
      (f' := fun s ↦ (normField β γ (p s)).1 - (-M * |(p 0).2| * Real.exp (-η * s)))
      (hp_sub.continuousOn.fst.sub (fun s _ ↦ (hB_deriv s).continuousAt.continuousWithinAt))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hs' : s ∈ Ioo 0 tstar := by simpa only [interior_Icc] using hs
      have hd := (hasDerivAt_fst_comp (hp_sub.hasDerivAt hs')).sub (hB_deriv s)
      exact hd.hasDerivWithinAt
    · have hs' : s ∈ Ioo 0 tstar := by simpa only [interior_Icc] using hs
      have hle := (abs_le.mp (hfst_bound_in s hs')).1
      simp only [normField_apply]
      linarith
  have hB_tstar_nonneg : 0 ≤ B tstar := by positivity
  have h1 := hup_anti ⟨le_rfl, htstar.1.le⟩ ⟨htstar.1.le, le_rfl⟩ htstar.1.le
  have h2 := hlow_mono ⟨le_rfl, htstar.1.le⟩ ⟨htstar.1.le, le_rfl⟩ htstar.1.le
  have hfst_diff : |(p tstar).1 - (p 0).1| ≤ B 0 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have h0_comp : |(p 0).1 - xStar| < δ ∧ |(p 0).2| < δ := by
    have h0' := h0
    rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h0'
    simpa using h0'
  have hfst_tstar : |(p tstar).1 - xStar| < r := by
    calc
      |(p tstar).1 - xStar| = |((p tstar).1 - (p 0).1) + ((p 0).1 - xStar)| := by ring_nf
      _ ≤ |(p tstar).1 - (p 0).1| + |(p 0).1 - xStar| := abs_add_le _ _
      _ ≤ B 0 + |(p 0).1 - xStar| := by gcongr
      _ = (M / η) * |(p 0).2| + |(p 0).1 - xStar| := by simp [B]
      _ < (M / η) * δ + δ := by
        have hmul : (M / η) * |(p 0).2| < (M / η) * δ :=
          mul_lt_mul_of_pos_left h0_comp.2 (div_pos hM hη)
        linarith
      _ = r / 2 := by
        dsimp [δ]
        field_simp [hη.ne']
      _ < r := half_lt_self hr
  have hsnd_tstar : |(p tstar).2 - 0| < r := by
    rw [sub_zero]
    have hexp1 : Real.exp (-η * tstar) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [htstar.1.le])
    calc
      |(p tstar).2| ≤ |(p 0).2| * Real.exp (-η * tstar) :=
        hsnd_bound tstar ⟨htstar.1.le, le_rfl⟩
      _ ≤ |(p 0).2| * 1 := mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _)
      _ < δ := by simpa using h0_comp.2
      _ < r := hδ_lt_r
  have hnorm_lt : ‖p tstar - (xStar, 0)‖ < r := by
    rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨hfst_tstar, hsnd_tstar⟩
  linarith

/-- Every zero-advocacy equilibrium `(xStar, 0)` with `xStar < γ / β` (`0 < β`, `0 < γ`) is
Lyapunov stable on `stateSet`. -/
theorem isLyapunovStableOn_of_lt_div {β γ xStar : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hlt : xStar < γ / β) :
    ODE.IsLyapunovStableOn (normField β γ) stateSet (xStar, 0) :=
  isLyapunovStableOn_of_isLyapunovStable (isLyapunovStable_of_lt_div hβ hγ hlt)

/-- At the threshold `β = γ` (`0 < γ`), the boundary equilibrium `(1, 0)` is Lyapunov stable on
`stateSet`. -/
theorem isLyapunovStableOn_one_zero_of_eq {γ : ℝ} (hγ : 0 < γ) :
    ODE.IsLyapunovStableOn (normField γ γ) stateSet (1, 0) := by
  refine fun ε hε ↦ ⟨ε, hε, fun p₀ hp₀ hdist p hp t ht ↦ ?_⟩
  have heq : p t = sol γ γ p₀ t := eq_sol_of_isGlobalForwardODESol_stateSet hγ hp₀ hp ht
  have hmem : p t ∈ stateSet := heq ▸ sol_mem_stateSet hγ hp₀ ht
  have hdist' : |p₀.1 - 1| < ε ∧ |p₀.2 - 0| < ε := by
    rw [dist_eq_norm, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hdist
    exact hdist
  have hmono := monotoneOn_fst_of_mem_stateSet (β := γ) hγ hp₀ le_rfl ht ht
  dsimp only at hmono
  rw [sol_zero] at hmono
  have hfst_lt : |(p t).1 - 1| < ε := by
    rw [heq]
    have hlow : 1 - p₀.1 < ε := (abs_sub_lt_iff.mp hdist'.1).2
    have hup : (sol γ γ p₀ t).1 ≤ 1 := (heq ▸ hmem).2.2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hloc := ((isGlobalForwardODESol_sol (β := γ) hγ hp₀).mono_domain
    (subset_univ _)).restrict_Icc ht
  have hsnd_eq := snd_eq_mul_exp_of_localSol hloc t ⟨ht, le_rfl⟩
  have hint_nonpos : ∫ s in 0..t, (γ * ((sol γ γ p₀ s).1 - (sol γ γ p₀ s).2) - γ) ≤ 0 := by
    have hcont : ContinuousOn (fun s ↦ γ * ((sol γ γ p₀ s).1 - (sol γ γ p₀ s).2) - γ)
        (Icc 0 t) :=
      (continuousOn_const.mul ((contDiff_sol γ γ p₀).continuous.fst.continuousOn.sub
        (contDiff_sol γ γ p₀).continuous.snd.continuousOn)).sub continuousOn_const
    have hint := intervalIntegral.integral_mono_on ht
      (hcont.intervalIntegrable_of_Icc ht)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 t)
      fun s hs ↦ by
        have hs_mem := sol_mem_stateSet (β := γ) hγ hp₀ hs.1
        nlinarith [hs_mem.1, hs_mem.2.1, hs_mem.2.2]
    simpa using hint
  have hsnd_le : (p t).2 ≤ p₀.2 := by
    rw [heq, hsnd_eq]
    exact mul_le_of_le_one_right hp₀.1 (Real.exp_le_one_iff.mpr hint_nonpos)
  have hsnd_lt : |(p t).2 - 0| < ε := by
    rw [sub_zero, abs_of_nonneg hmem.1]
    have hp₀_lt : p₀.2 < ε := by simpa [abs_of_nonneg hp₀.1] using hdist'.2
    exact hsnd_le.trans_lt hp₀_lt
  rw [dist_eq_norm, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨hfst_lt, hsnd_lt⟩

/-- No zero-advocacy equilibrium `(xStar, 0) ∈ stateSet` (`0 < γ`) is asymptotically
stable on `stateSet`. -/
theorem not_isAsympStableOn_zero_snd {β γ xStar : ℝ} (hγ : 0 < γ)
    (hxStar : (xStar, 0) ∈ stateSet) :
    ¬ ODE.IsAsympStableOn (normField β γ) stateSet (xStar, 0) := by
  rintro ⟨_, δ₀, hδ₀, hattr⟩
  let η : ℝ := min (δ₀ / 2) (1 / 2)
  have hη : 0 < η := lt_min (half_pos hδ₀) (by norm_num)
  have hη_lt : η < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hη_half : η ≤ 1 / 2 := min_le_right _ _
  let x' : ℝ := if xStar ≤ 1 / 2 then xStar + η else xStar - η
  have hx'_mem : (x', (0 : ℝ)) ∈ stateSet := by
    refine ⟨le_rfl, ?_, ?_⟩
    · dsimp [x']
      split_ifs <;> linarith [hxStar.2.1, hxStar.2.2]
    · dsimp [x']
      split_ifs <;> linarith [hxStar.2.1, hxStar.2.2]
  have hx'_dist : dist (x', (0 : ℝ)) (xStar, 0) < δ₀ := by
    rw [dist_eq_norm, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    refine ⟨?_, by simpa using hδ₀⟩
    dsimp [x']
    split_ifs
    · simpa [abs_of_pos hη] using hη_lt
    · simpa [abs_of_neg (neg_lt_zero.mpr hη)] using hη_lt
  have hconst : ODE.IsGlobalForwardODESol (normField β γ) stateSet (x', 0) (fun _ ↦ (x', 0)) :=
    ⟨rfl, fun _ _ ↦ hx'_mem, fun t _ ↦ by
      rw [show normField β γ (x', 0) = 0 by ext <;> simp [normField_apply]]
      exact hasDerivWithinAt_const t (Ici 0) (x', 0)⟩
  have heq_sol : EqOn (fun _ : ℝ ↦ (x', (0 : ℝ))) (sol β γ (x', 0)) (Ici 0) :=
    eq_sol_of_isGlobalForwardODESol_stateSet hγ hx'_mem hconst
  have hlim_star : Tendsto (sol β γ (x', 0)) atTop (𝓝 (xStar, 0)) :=
    hattr (x', 0) hx'_mem hx'_dist (sol β γ (x', 0)) (isGlobalForwardODESol_sol hγ hx'_mem)
  have hlim_const : Tendsto (sol β γ (x', 0)) atTop (𝓝 (x', 0)) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact heq_sol ht)
  have heq : (x', (0 : ℝ)) = (xStar, 0) := tendsto_nhds_unique hlim_const hlim_star
  have hfst : x' = xStar := congrArg Prod.fst heq
  dsimp [x'] at hfst
  split_ifs at hfst <;> linarith

/-- No zero-advocacy equilibrium `(xStar, 0) ∈ stateSet` (`0 < γ`) is locally
asymptotically stable in `ℝ × ℝ`, since every neighborhood contains nearby equilibria `(x', 0)`. -/
theorem not_isLocallyAsymptoticallyStable_zero_snd {β γ xStar : ℝ} (hγ : 0 < γ)
    (hxStar : (xStar, 0) ∈ stateSet) :
    ¬ ODE.IsLocallyAsymptoticallyStable (normField β γ) (xStar, 0) :=
  fun h ↦ not_isAsympStableOn_zero_snd hγ hxStar
    (isAsympStableOn_of_isLocallyAsymptoticallyStable h)

end ZeroAdvocacyStability

/-! ## 3. Instability Above Threshold -/

section InstabilityAboveThreshold

private lemma tendsto_mul_exp_atTop {a μ : ℝ} (ha : 0 < a) (hμ : 0 < μ) :
    Tendsto (fun s : ℝ ↦ a * Real.exp (μ * s)) atTop atTop :=
  (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hμ)).const_mul_atTop ha

private lemma snd_exceeds_quarter_gap {β γ : ℝ} (hγ : 0 < γ) (hgt : γ < β)
    {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ stateSet) (hgap : γ / β < q₀.1 - q₀.2) (hy₀ : 0 < q₀.2) :
    ∃ s ≥ (0 : ℝ), (1 - γ / β) / 4 < (sol β γ q₀ s).2 := by
  have hβ : 0 < β := hγ.trans hgt
  let ε₀ : ℝ := (1 - γ / β) / 4
  have hε₀ : 0 < ε₀ := by
    have hlt1 : γ / β < 1 := (div_lt_one hβ).mpr hgt
    dsimp [ε₀]
    linarith
  by_contra hnot
  push Not at hnot
  let z : ℝ → ℝ := fun τ ↦ (sol β γ q₀ τ).1 - (sol β γ q₀ τ).2 - γ / β
  have hz_cont : Continuous z :=
    ((contDiff_sol β γ q₀).continuous.fst.sub (contDiff_sol β γ q₀).continuous.snd).sub
      continuous_const
  let c' : ℝ := min (z 0) (min ε₀ (ε₀ / β)) / 2
  have hc' : 0 < c' := by
    have hz0 : 0 < z 0 := by
      dsimp [z]
      rw [sol_zero]
      linarith
    have hdiv : 0 < ε₀ / β := div_pos hε₀ hβ
    dsimp [c']
    positivity
  have hc'_z0 : c' < z 0 :=
    (half_lt_self (lt_min (by dsimp [z]; rw [sol_zero]; linarith)
      (lt_min hε₀ (div_pos hε₀ hβ)))).trans_le (min_le_left _ _)
  have hc'_eps : c' < ε₀ :=
    (half_lt_self (lt_min (by dsimp [z]; rw [sol_zero]; linarith)
      (lt_min hε₀ (div_pos hε₀ hβ)))).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hc'_beta : β * c' < ε₀ := by
    have hlt_div : c' < ε₀ / β :=
      (half_lt_self (lt_min (by dsimp [z]; rw [sol_zero]; linarith)
        (lt_min hε₀ (div_pos hε₀ hβ)))).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact mul_comm β c' ▸ (lt_div_iff₀ hβ).mp hlt_div
  have hz_ge : ∀ s ≥ (0 : ℝ), c' ≤ z s := by
    intro s hs
    by_contra hlt_c'
    let A : Set ℝ := {τ ∈ Icc 0 s | z τ ≤ c'}
    let τstar := sInf A
    have hA_closed : IsClosed A :=
      isClosed_Icc.inter (isClosed_le hz_cont continuous_const)
    have hmem : τstar ∈ A := hA_closed.csInf_mem ⟨s, ⟨hs, le_rfl⟩, (not_le.mp hlt_c').le⟩
      ⟨0, fun _ hτ ↦ hτ.1.1⟩
    have hτ_pos : 0 < τstar := lt_of_le_of_ne hmem.1.1 fun h ↦ by
      linarith [h ▸ hmem.2, hc'_z0]
    have hbefore : ∀ τ ∈ Ico 0 τstar, c' < z τ := fun τ hτ ↦ by_contra fun hle ↦
      not_le_of_gt hτ.2 (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
        ⟨⟨hτ.1, hτ.2.le.trans hmem.1.2⟩, not_lt.mp hle⟩)
    have hτ_eq : z τstar = c' := by
      have hne : (𝓝[Ico 0 τstar] τstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT hτ_pos]
        infer_instance
      exact le_antisymm hmem.2 (ge_of_tendsto hz_cont.continuousAt.continuousWithinAt
        (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hbefore τ hτ).le))
    have hd_sol := hasDerivAt_sol_of_mem_stateSet (β := β) hγ hq₀ hmem.1.1
    let d : ℝ := (1 - (sol β γ q₀ τstar).1 - β * z τstar) * (sol β γ q₀ τstar).2
    have hd_z : HasDerivAt z d τstar := by
      refine (((hasDerivAt_fst_comp hd_sol).sub (hasDerivAt_snd_comp hd_sol)).sub_const
        (γ / β)).congr_deriv ?_
      dsimp [d, z]
      have hdiv : β * ((sol β γ q₀ τstar).1 - (sol β γ q₀ τstar).2 - γ / β) =
          β * ((sol β γ q₀ τstar).1 - (sol β γ q₀ τstar).2) - γ := by
        rw [mul_sub, mul_div_cancel₀ γ hβ.ne']
      rw [hdiv]
      ring
    have hd_pos : 0 < d := by
      have hloc_tau : ODE.IsLocalForwardODESol (normField β γ) univ q₀ τstar (sol β γ q₀) :=
        ((isGlobalForwardODESol_sol hγ hq₀).mono_domain (subset_univ _)).restrict_Icc
          hmem.1.1
      have hy_pos : 0 < (sol β γ q₀ τstar).2 :=
        snd_pos_of_pos hy₀ hloc_tau τstar ⟨hmem.1.1, le_rfl⟩
      have hx_le : (sol β γ q₀ τstar).1 ≤ γ / β + 2 * ε₀ := by
        have hy_le : (sol β γ q₀ τstar).2 ≤ ε₀ := hnot τstar hmem.1.1
        dsimp [z] at hτ_eq
        linarith
      have hfac : 0 < 1 - (sol β γ q₀ τstar).1 - β * z τstar := by
        rw [hτ_eq]
        dsimp [ε₀] at hx_le hc'_beta ⊢
        linarith
      exact mul_pos hfac hy_pos
    have hslope : Tendsto (slope z τstar) (𝓝[<] τstar) (𝓝 d) :=
      (hasDerivAt_iff_tendsto_slope.mp hd_z).mono_left
        (nhdsWithin_mono τstar fun _ hτ ↦ ne_of_lt hτ)
    have hev : ∀ᶠ τ in 𝓝[<] τstar, 0 < slope z τstar τ := hslope (isOpen_Ioi.mem_nhds hd_pos)
    obtain ⟨τ, hslope_pos, hτ_mem⟩ := (hev.and (Ioo_mem_nhdsLT hτ_pos)).exists
    have hlt_τ : z τ < z τstar := by
      by_contra hle
      have hnonpos : (z τ - z τstar) / (τ - τstar) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (not_lt.mp hle))
          (sub_neg.mpr hτ_mem.2).le
      rw [slope_def_field] at hslope_pos
      linarith
    linarith [hbefore τ ⟨hτ_mem.1.le, hτ_mem.2⟩, hτ_eq]
  let μ : ℝ := β * c'
  have hμ : 0 < μ := mul_pos hβ hc'
  have hgrow : ∀ s ≥ (0 : ℝ), q₀.2 * Real.exp (μ * s) ≤ (sol β γ q₀ s).2 := by
    intro s hs
    have hloc := ((isGlobalForwardODESol_sol (β := β) hγ hq₀).mono_domain
      (subset_univ _)).restrict_Icc hs
    rw [snd_eq_mul_exp_of_localSol hloc s ⟨hs, le_rfl⟩]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hy₀.le
    have hcont : ContinuousOn (fun τ ↦ β * ((sol β γ q₀ τ).1 - (sol β γ q₀ τ).2) - γ)
        (Icc 0 s) :=
      (continuousOn_const.mul ((contDiff_sol β γ q₀).continuous.fst.continuousOn.sub
        (contDiff_sol β γ q₀).continuous.snd.continuousOn)).sub continuousOn_const
    have hint := intervalIntegral.integral_mono_on hs
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ μ) volume 0 s)
      (hcont.intervalIntegrable_of_Icc hs) fun τ hτ ↦ by
        have hzs : μ ≤ β * z τ := mul_le_mul_of_nonneg_left (hz_ge τ hτ.1) hβ.le
        dsimp [μ, z] at hzs
        rw [mul_sub, mul_div_cancel₀ γ hβ.ne'] at hzs
        exact hzs
    simpa [mul_comm] using hint
  obtain ⟨s, hs_gt, hs_ge⟩ :=
    ((tendsto_mul_exp_atTop hy₀ hμ).eventually_gt_atTop ε₀).and
      (eventually_ge_atTop (0 : ℝ)) |>.exists
  dsimp [ε₀] at hs_gt
  linarith [hgrow s hs_ge, hnot s hs_ge]

/-- Above the threshold (`0 < γ`, `γ < β`), every zero-advocacy equilibrium `(xStar, 0)` with
`γ / β ≤ xStar ≤ 1` is unstable on `stateSet`. -/
theorem not_isLyapunovStableOn_of_div_le {β γ xStar : ℝ} (hγ : 0 < γ) (hgt : γ < β)
    (hle1 : γ / β ≤ xStar) (hle2 : xStar ≤ 1) :
    ¬ ODE.IsLyapunovStableOn (normField β γ) stateSet (xStar, 0) := by
  have hβ : 0 < β := hγ.trans hgt
  let ε₀ : ℝ := (1 - γ / β) / 4
  have hε₀ : 0 < ε₀ := by
    have hlt1 : γ / β < 1 := (div_lt_one hβ).mpr hgt
    dsimp [ε₀]
    linarith
  intro hstab
  obtain ⟨δ, hδ, htrap⟩ := hstab ε₀ hε₀
  have h_no_stay : ∀ p₀ ∈ stateSet, dist p₀ (xStar, 0) < δ →
      (∃ t ≥ (0 : ℝ), ε₀ < (sol β γ p₀ t).2) → False := by
    intro p₀ hp₀ hdist ⟨t, ht, hgt_eps⟩
    have hdist_t := htrap p₀ hp₀ hdist (sol β γ p₀) (isGlobalForwardODESol_sol hγ hp₀) t ht
    rw [dist_eq_norm, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hdist_t
    have hsnd_nonneg : 0 ≤ (sol β γ p₀ t).2 := (sol_mem_stateSet hγ hp₀ ht).1
    have hlt_eps : (sol β γ p₀ t).2 < ε₀ := by
      simpa [abs_of_nonneg hsnd_nonneg] using hdist_t.2
    linarith
  rcases eq_or_lt_of_le hle2 with rfl | hx_lt1
  · let η : ℝ := min (δ / 2) ε₀
    have hη : 0 < η := lt_min (half_pos hδ) hε₀
    have hη_lt_delta : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hη_le_eps : η ≤ ε₀ := min_le_right _ _
    let p₀ : ℝ × ℝ := (1, η)
    have hp₀ : p₀ ∈ stateSet :=
      ⟨hη.le, by dsimp [ε₀] at hη_le_eps; linarith [div_pos hγ hβ], le_rfl⟩
    have hdist : dist p₀ (1, 0) < δ := by
      rw [dist_eq_norm, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      simpa [p₀, abs_of_pos hη, hδ] using hη_lt_delta
    have hgap : γ / β < p₀.1 - p₀.2 := by
      dsimp [p₀, ε₀] at hη_le_eps ⊢
      linarith
    exact h_no_stay p₀ hp₀ hdist (snd_exceeds_quarter_gap hγ hgt hp₀ hgap hη)
  · rcases eq_or_lt_of_le hle1 with rfl | hdiv_lt
    · let η : ℝ := min (δ / 2) ε₀
      have hη : 0 < η := lt_min (half_pos hδ) hε₀
      have hη_lt_delta : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hη_le_eps : η ≤ ε₀ := min_le_right _ _
      let p₀ : ℝ × ℝ := (γ / β + η, η)
      have hp₀ : p₀ ∈ stateSet := by
        refine ⟨hη.le, ?_, ?_⟩
        · linarith [div_pos hγ hβ]
        · dsimp [ε₀] at hη_le_eps ⊢
          linarith
      have hdist : dist p₀ (γ / β, 0) < δ := by
        rw [dist_eq_norm, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
        simpa [p₀, abs_of_pos hη] using hη_lt_delta
      obtain ⟨δ_sol, hδ_sol, hderiv, _⟩ := exists_pos_hasDerivAt_sol_Ioi hγ hp₀
      let z : ℝ → ℝ := fun τ ↦ (sol β γ p₀ τ).1 - (sol β γ p₀ τ).2 - γ / β
      have hd_sol : HasDerivAt (sol β γ p₀) (normField β γ (sol β γ p₀ 0)) 0 :=
        hderiv 0 (by simpa using hδ_sol)
      rw [sol_zero] at hd_sol
      let d : ℝ := (1 - (γ / β + η)) * η
      have hd_z : HasDerivAt z d 0 := by
        refine (((hasDerivAt_fst_comp hd_sol).sub (hasDerivAt_snd_comp hd_sol)).sub_const
          (γ / β)).congr_deriv ?_
        dsimp [d, p₀]
        rw [show γ / β + η - η = γ / β by ring, mul_div_cancel₀ γ hβ.ne']
        ring
      have hd_pos : 0 < d := by
        have h1 : 0 < 1 - (γ / β + η) := by
          dsimp [ε₀] at hη_le_eps ⊢
          linarith
        exact mul_pos h1 hη
      have hslope : Tendsto (slope z 0) (𝓝[>] 0) (𝓝 d) :=
        (hasDerivAt_iff_tendsto_slope.mp hd_z).mono_left
          (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
      have hev : ∀ᶠ t₁ in 𝓝[>] (0 : ℝ), 0 < slope z 0 t₁ := hslope (isOpen_Ioi.mem_nhds hd_pos)
      obtain ⟨t₁, hslope_pos, ht₁_pos⟩ := (hev.and self_mem_nhdsWithin).exists
      have ht₁_mem : t₁ ∈ Ioi (0 : ℝ) := ht₁_pos
      have hz_t₁ : 0 < z t₁ := by
        have hz0 : z 0 = 0 := by dsimp [z]; rw [sol_zero]; ring
        rw [slope_def_field, hz0, sub_zero, sub_zero] at hslope_pos
        exact (div_pos_iff_of_pos_right ht₁_mem).mp hslope_pos
      let q₀ : ℝ × ℝ := sol β γ p₀ t₁
      have hq₀ : q₀ ∈ stateSet := sol_mem_stateSet hγ hp₀ ht₁_mem.le
      have hq₀_gap : γ / β < q₀.1 - q₀.2 := by
        dsimp [z, q₀] at hz_t₁ ⊢
        linarith
      have hloc_t1 : ODE.IsLocalForwardODESol (normField β γ) univ p₀ t₁ (sol β γ p₀) :=
        ((isGlobalForwardODESol_sol hγ hp₀).mono_domain (subset_univ _)).restrict_Icc
          ht₁_mem.le
      have hq₀_pos : 0 < q₀.2 :=
        snd_pos_of_pos hη hloc_t1 t₁ ⟨ht₁_mem.le, le_rfl⟩
      obtain ⟨s, hs, hs_gt⟩ := snd_exceeds_quarter_gap hγ hgt hq₀ hq₀_gap hq₀_pos
      refine h_no_stay p₀ hp₀ hdist ⟨t₁ + s, add_nonneg ht₁_mem.le hs, ?_⟩
      simpa [q₀, sol_add] using hs_gt
    · let η : ℝ := min (δ / 2) ((xStar - γ / β) / 2)
      have hη : 0 < η := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hdiv_lt))
      have hη_lt_delta : η < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hη_le_half : η ≤ (xStar - γ / β) / 2 := min_le_right _ _
      let p₀ : ℝ × ℝ := (xStar, η)
      have hp₀ : p₀ ∈ stateSet :=
        ⟨hη.le, by linarith [div_pos hγ hβ], hx_lt1.le⟩
      have hdist : dist p₀ (xStar, 0) < δ := by
        rw [dist_eq_norm, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
        simpa [p₀, abs_of_pos hη, hδ] using hη_lt_delta
      have hgap : γ / β < p₀.1 - p₀.2 := by
        dsimp [p₀]
        linarith
      exact h_no_stay p₀ hp₀ hdist (snd_exceeds_quarter_gap hγ hgt hp₀ hgap hη)

/-- Above the threshold (`0 < γ`, `γ < β`), every zero-advocacy equilibrium `(xStar, 0)` with
`γ / β ≤ xStar ≤ 1` fails Lyapunov stability in `ℝ × ℝ`. -/
theorem not_isLyapunovStable_of_div_le {β γ xStar : ℝ} (hγ : 0 < γ) (hgt : γ < β)
    (hle1 : γ / β ≤ xStar) (hle2 : xStar ≤ 1) :
    ¬ ODE.IsLyapunovStable (normField β γ) (xStar, 0) :=
  fun h ↦ not_isLyapunovStableOn_of_div_le hγ hgt hle1 hle2
    (isLyapunovStableOn_of_isLyapunovStable h)

end InstabilityAboveThreshold

/-! ## 4. Jacobian Linearization and Endemic Equilibrium Stability -/

section EndemicStability

/-- Jacobian matrix of the normalized vector field `normField β γ` at `(x, y)`. -/
def jacobianMatrix (β γ x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-y, 1 - x; β * y, β * (x - 2 * y) - γ]

/-- Defining equality for `jacobianMatrix`. -/
theorem jacobianMatrix_def (β γ x y : ℝ) :
    jacobianMatrix β γ x y = !![-y, 1 - x; β * y, β * (x - 2 * y) - γ] := rfl

@[simp, grind =]
theorem jacobianMatrix_apply_zero_zero (β γ x y : ℝ) :
    jacobianMatrix β γ x y 0 0 = -y := rfl

@[simp, grind =]
theorem jacobianMatrix_apply_zero_one (β γ x y : ℝ) :
    jacobianMatrix β γ x y 0 1 = 1 - x := rfl

@[simp, grind =]
theorem jacobianMatrix_apply_one_zero (β γ x y : ℝ) :
    jacobianMatrix β γ x y 1 0 = β * y := rfl

@[simp, grind =]
theorem jacobianMatrix_apply_one_one (β γ x y : ℝ) :
    jacobianMatrix β γ x y 1 1 = β * (x - 2 * y) - γ := rfl

/-- The normalized vector field `normField β γ` is Fréchet differentiable everywhere on `ℝ × ℝ`
with derivative `ODE.prodMatrixCLM (jacobianMatrix β γ p.1 p.2)`. -/
theorem hasFDerivAt_normField (β γ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (normField β γ) (ODE.prodMatrixCLM (jacobianMatrix β γ p.1 p.2)) p := by
  have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 - q.1) * q.2)
      ((-p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 - p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    convert (hfst.const_sub 1).mul hsnd using 1
    exact ContinuousLinearMap.ext fun q ↦ by simp; ring
  have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ β * (q.1 - q.2) * q.2 - γ * q.2)
      ((β * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (β * (p.1 - 2 * p.2) - γ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    convert (((hfst.sub hsnd).const_mul β).mul hsnd).sub (hsnd.const_mul γ) using 1
    exact ContinuousLinearMap.ext fun q ↦ by simp; ring
  have hprod : HasFDerivAt (normField β γ)
      (((-p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 - p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((β * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (β * (p.1 - 2 * p.2) - γ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    h1.prodMk h2
  convert hprod using 1
  exact ContinuousLinearMap.ext fun q ↦ by ext <;> simp

/-- Above the threshold (`0 < γ`, `γ < β`), the endemic equilibrium `(1, 1 - γ / β)` is locally
asymptotically stable in `ℝ × ℝ`. -/
theorem isLocallyAsymptoticallyStable_endemic {β γ : ℝ} (hγ : 0 < γ) (hgt : γ < β) :
    ODE.IsLocallyAsymptoticallyStable (normField β γ) (1, 1 - γ / β) := by
  have hβ : 0 < β := hγ.trans hgt
  let M : Matrix (Fin 2) (Fin 2) ℝ := jacobianMatrix β γ 1 (1 - γ / β)
  have hf0 : normField β γ (1, 1 - γ / β) = 0 := by
    ext
    · simp [normField_apply]
    · simp only [normField_apply, Prod.snd_zero]
      field_simp [hβ.ne']
      ring
  have htr : M.trace < 0 := by
    rw [Matrix.trace_fin_two]
    simp only [M, jacobianMatrix_apply_zero_zero, jacobianMatrix_apply_one_one]
    have hdiv : γ / β < 1 := (div_lt_one hβ).mpr hgt
    have hmul : β * (1 - 2 * (1 - γ / β)) - γ = γ - β := by
      field_simp [hβ.ne']
      ring
    linarith
  have hdet : 0 < M.det := by
    rw [Matrix.det_fin_two]
    simp only [M, jacobianMatrix_apply_zero_zero, jacobianMatrix_apply_zero_one,
      jacobianMatrix_apply_one_zero, jacobianMatrix_apply_one_one, sub_self, zero_mul, sub_zero]
    have hmul : β * (1 - 2 * (1 - γ / β)) - γ = γ - β := by
      field_simp [hβ.ne']
      ring
    rw [hmul]
    have h1 : 0 < 1 - γ / β := sub_pos.mpr ((div_lt_one hβ).mpr hgt)
    nlinarith
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hf0
    (hasFDerivAt_normField β γ (1, 1 - γ / β)) htr hdet

/-- Above the threshold (`0 < γ`, `γ < β`), the endemic equilibrium `(1, 1 - γ / β)` is
asymptotically stable on `stateSet`. -/
theorem isAsympStableOn_endemic {β γ : ℝ} (hγ : 0 < γ) (hgt : γ < β) :
    ODE.IsAsympStableOn (normField β γ) stateSet (1, 1 - γ / β) :=
  isAsympStableOn_of_isLocallyAsymptoticallyStable
    (isLocallyAsymptoticallyStable_endemic hγ hgt)

end EndemicStability

/-! ## 5. Bundled Equilibrium and Stability Classifications -/

section BundledClassifications

/-- Complete equilibrium and stability classification below or at the threshold (`0 < β`, `0 < γ`,
`β ≤ γ`): the equilibrium set in `stateSet` is `{(x, 0) ∈ stateSet}`, and every equilibrium is
Lyapunov stable on `stateSet` but not asymptotically stable on `stateSet`. -/
theorem equilibria_below_threshold {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hle : β ≤ γ) :
    equilibriumSet β γ = {p ∈ stateSet | p.2 = 0} ∧
    ∀ p ∈ equilibriumSet β γ,
      ODE.IsLyapunovStableOn (normField β γ) stateSet p ∧
      ¬ ODE.IsAsympStableOn (normField β γ) stateSet p := by
  have heq := equilibriumSet_eq_of_le hβ hγ hle
  refine ⟨heq, fun ⟨x, y⟩ hp ↦ ?_⟩
  rw [heq] at hp
  obtain ⟨hmem, rfl⟩ := hp
  refine ⟨?_, not_isAsympStableOn_zero_snd hγ hmem⟩
  rcases eq_or_lt_of_le hmem.2.2 with rfl | hx_lt
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact isLyapunovStableOn_one_zero_of_eq hγ
    · exact isLyapunovStableOn_of_lt_div hβ hγ ((one_lt_div hβ).mpr hlt)
  · exact isLyapunovStableOn_of_lt_div hβ hγ
      (lt_of_lt_of_le hx_lt ((one_le_div hβ).mpr hle))

/-- Complete equilibrium and stability classification above the threshold (`0 < γ`, `γ < β`):
the equilibrium set in `stateSet` is `{(x, 0) ∈ stateSet} ∪ {(1, 1 - γ / β)}`, zero-advocacy
equilibria with `0 ≤ xStar < γ / β` are Lyapunov stable on `stateSet` but not asymptotically
stable, zero-advocacy equilibria with `γ / β ≤ xStar ≤ 1` are unstable on `stateSet`, and the
endemic equilibrium `(1, 1 - γ / β)` is asymptotically stable on `stateSet` and in `ℝ × ℝ`. -/
theorem equilibria_above_threshold {β γ : ℝ} (hγ : 0 < γ) (hgt : γ < β) :
    equilibriumSet β γ = {p ∈ stateSet | p.2 = 0} ∪ {(1, 1 - γ / β)} ∧
    (∀ xStar : ℝ, 0 ≤ xStar → xStar < γ / β →
      ODE.IsLyapunovStableOn (normField β γ) stateSet (xStar, 0) ∧
      ¬ ODE.IsAsympStableOn (normField β γ) stateSet (xStar, 0)) ∧
    (∀ xStar : ℝ, γ / β ≤ xStar → xStar ≤ 1 →
      ¬ ODE.IsLyapunovStableOn (normField β γ) stateSet (xStar, 0)) ∧
    ODE.IsAsympStableOn (normField β γ) stateSet (1, 1 - γ / β) ∧
    ODE.IsLocallyAsymptoticallyStable (normField β γ) (1, 1 - γ / β) := by
  have hβ : 0 < β := hγ.trans hgt
  refine ⟨equilibriumSet_eq_of_gt hγ hgt, fun xStar hx0 hx_lt ↦ ?_,
    fun xStar hle1 hle2 ↦ not_isLyapunovStableOn_of_div_le hγ hgt hle1 hle2,
    isAsympStableOn_endemic hγ hgt, isLocallyAsymptoticallyStable_endemic hγ hgt⟩
  have hmem : (xStar, 0) ∈ stateSet :=
    ⟨le_rfl, hx0, hx_lt.le.trans ((div_le_one hβ).mpr hgt.le)⟩
  exact ⟨isLyapunovStableOn_of_lt_div hβ hγ hx_lt,
    not_isAsympStableOn_zero_snd hγ hmem⟩

end BundledClassifications

end Papers.arxiv_2607_25586
