module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pezzella Mario, "Stable Positive Integral
   Deferred Correction Methods for Positive Dynamical Systems", arXiv:2606.29523,
   https://arxiv.org/abs/2606.29523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29523.StabilityAnalysis

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sweep-Order Logarithmic Contractivity, Erratum, and Compact Repair

This module formalizes Section 5.2.5 of `arXiv:2606.29523v1` under
standard Lean axioms:

1. **Counterexample to the global uniform claim**: `cubicLogField` (`f(y)_0 = -y_0 (log y_0)^3`)
   satisfies `IsLogDissipative cubicLogField 0`, `IsPositiveInvariant cubicLogField T`, smooth
   regularity, and `HasGlobalCollocationSolvability` at right Gauss--Radau nodes `M = 0`, yet
   violates any global uniform-in-`y, z` bound `d(Φ^{h,0}(y), Φ^{h,0}(z)) ≤ d(y, z) + C h^2`
   (`not_spidecStep_nkContract_uniform`).
2. **Sharp compact / local-in-`h` repair (`spidecStep_nkContract_on_compact`,
   `spidecStep_nkContract`)**: on any compact subset `K ⊆ strictPosOrthant N` and for any `C^1`
   vector field `f` satisfying `IsSPIDeCNodes τ`, `HasGlobalCollocationSolvability f τ`,
   `IsLogDissipative f ν` (`ν ≤ 0`), and `(ButcherTableau.collocation τ).IsAlgebraicallyStable`,
   there exist `h₀ > 0` and `C > 0` such that for all `h ∈ (0, h₀]`, all `y, z ∈ K`, and every
   `Nk : ℕ` (generalizing `N_k ≤ M` without requiring `thm:Consistency`),
   `d(Φ^{h,Nk}(y), Φ^{h,Nk}(z)) ≤ d(y, z) + C h^{Nk + 2}`.
3. **Joint non-vacuity witness (`exists_joint_radau_collocation_witness`)**: a concrete 2D
   (`N = 2`), 2-stage Radau IIA (`M = 1`) system `coupledSkewLogField` with `ν = -1 < 0`
   satisfying every standing and theorem hypothesis jointly and witnessing strict contractivity
   for `y ≠ z`.

## Main declarations

* `Papers.arxiv_2606_29523.cubicLogField`,
  `Papers.arxiv_2606_29523.not_spidecStep_nkContract_uniform`: global uniform counterexample.
* `Papers.arxiv_2606_29523.logMetric_spidecStep_collocationMap_le_on_compact`,
  `Papers.arxiv_2606_29523.spidecStep_nkContract_on_compact`,
  `Papers.arxiv_2606_29523.spidecStep_nkContract`,
  `Papers.arxiv_2606_29523.spidecStep_radauRight_nkContract_on_compact`: sharp compact and
  pointwise repairs for all `Nk : ℕ`.
* `Papers.arxiv_2606_29523.coupledSkewLogField`,
  `Papers.arxiv_2606_29523.exists_joint_radau_collocation_witness`: joint non-vacuity witness.

## Source correspondence

* `Preprint.tex` (`arXiv:2606.29523v1`), Section 5.2.5:
  - `\label{thm:NkContract}`, `\label{eq:TriangleNk}`:
    `not_spidecStep_nkContract_uniform`, `spidecStep_nkContract_on_compact`,
    `spidecStep_nkContract`, `exists_joint_radau_collocation_witness`.

## Formalization Notes

* In `arXiv:2606.29523v1`, Theorem `\label{thm:NkContract}` (`Preprint.tex:1126-1142`) asserts
  the existence of a constant `C > 0` independent of `h` such that
  `d(Φ^{h,N_k}(y), Φ^{h,N_k}(z)) ≤ d(y, z) + C h^{N_k + 2}` holds globally for all
  `y, z ∈ ℝ₊^N` and all `h > 0`. This global uniform statement is false even under all standing
  assumptions, as shown by `cubicLogField` (`not_spidecStep_nkContract_uniform`): the proof in the
  preprint relies on local truncation error bounds valid only on a compact subset `Ω ⊂ ℝ₊^N` and
  for sufficiently small `h ∈ (0, h₀]`. Restricting `y, z` to a compact set `K ⊆ ℝ₊^N` and
  `h ∈ (0, h₀]` yields the sharp repaired estimate `spidecStep_nkContract_on_compact` for every
  `N_k : ℕ` without requiring `N_k ≤ M`.
-/

public section

namespace Papers.arxiv_2606_29523

open Finset
open scoped NNReal Topology

/-! ### Shared Positive Invariance Criterion via Log-Dissipativity -/

private lemma isPositiveInvariant_of_isLogDissipative_of_apply_one_eq_zero {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hdiss : IsLogDissipative f 0) (hf1 : f (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) = 0) (T : ℝ) :
    IsPositiveInvariant f T := by
  rw [isPositiveInvariant_def]
  intro y₀ hy₀ y hy0 hy_ode
  by_contra! hnot
  rcases hnot with ⟨tbad, htbad, hnotpos⟩
  let S : Set ℝ := {t ∈ Set.Icc 0 T | ∃ i : Fin N, y t i ≤ 0}
  have hS_ne : S.Nonempty := by
    refine ⟨tbad, htbad, ?_⟩
    rw [mem_strictPosOrthant_iff] at hnotpos
    push Not at hnotpos
    exact hnotpos
  have hy_cont := (isODESolutionOn_iff.mp hy_ode).1
  have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let S_sub : Set (Set.Icc (0 : ℝ) T) := ⋃ i : Fin N, {t : Set.Icc (0 : ℝ) T | y t.1 i ≤ 0}
  have hS_sub_closed : IsClosed S_sub := by
    refine isClosed_iUnion_of_finite fun i ↦ ?_
    exact isClosed_le ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp hy_cont.domRestrict)
      continuous_const
  have hS_eq : S = Subtype.val '' S_sub := by
    ext t
    simp only [S, S_sub, Set.mem_ofPred_eq, Set.mem_image, Set.mem_iUnion, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨ht, i, hi⟩ ↦ ⟨ht, i, hi⟩, fun ⟨ht, i, hi⟩ ↦ ⟨ht, i, hi⟩⟩
  have hS_compact : IsCompact S := by
    rw [hS_eq]
    exact hS_sub_closed.isCompact.image continuous_subtype_val
  let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_compact.sInf_mem hS_ne
  rcases ht₁_mem with ⟨ht₁_Icc, i_bad, hi_bad⟩
  have ht₁_pos : 0 < t₁ := by
    refine lt_of_le_of_ne ht₁_Icc.1 ?_
    intro h0
    have hy0_pos := mem_strictPosOrthant_iff.mp hy₀ i_bad
    rw [← h0, hy0] at hi_bad
    linarith
  have hy_pos_Ico : ∀ t ∈ Set.Ico 0 t₁, y t ∈ strictPosOrthant N := by
    intro t ht
    rw [mem_strictPosOrthant_iff]
    intro i
    by_contra! hle
    have ht_S : t ∈ S := ⟨⟨ht.1, ht.2.le.trans ht₁_Icc.2⟩, i, hle⟩
    exact absurd (csInf_le hS_compact.bddBelow ht_S) (not_le_of_gt ht.2)
  have hG0 : logVectorField f 0 = 0 := by
    ext i
    have h1 : vecExp (0 : EuclideanSpace ℝ (Fin N)) = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
      ext j; simp
    simp [logVectorField_apply, h1, hf1]
  have hinner_nonpos : ∀ u : EuclideanSpace ℝ (Fin N), inner ℝ (logVectorField f u) u ≤ 0 := by
    intro u
    have hd := isLogDissipative_iff.mp hdiss u 0
    simpa [hG0, sub_zero] using hd
  have hnorm_sq_le : ∀ t ∈ Set.Ioo 0 t₁, ‖vecLog (y t)‖ ^ 2 ≤ ‖vecLog y₀‖ ^ 2 := by
    intro t ht
    let g : ℝ → ℝ := fun s ↦ ‖vecLog (y s)‖ ^ 2
    have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
      have hy_sub : Set.Icc 0 t ⊆ Set.Icc 0 T :=
        Set.Icc_subset_Icc_right (ht.2.le.trans ht₁_Icc.2)
      have hpos_sub : ∀ s ∈ Set.Icc 0 t, y s ∈ strictPosOrthant N := fun s hs ↦
        hy_pos_Ico s ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hlog_cont : ContinuousOn (fun s ↦ vecLog (y s)) (Set.Icc 0 t) :=
        (continuousOn_vecLog N).comp (hy_cont.mono hy_sub) hpos_sub
      exact hlog_cont.norm.pow 2
    have hg_deriv : ∀ s ∈ Set.Ioo 0 t,
        HasDerivAt g (2 * inner ℝ (logVectorField f (vecLog (y s))) (vecLog (y s))) s := by
      intro s hs
      have hs0 : 0 < s := hs.1
      have hsT : s < T := hs.2.trans (ht.2.trans_le ht₁_Icc.2)
      have hs_Icc : s ∈ Set.Icc 0 T := ⟨hs0.le, hsT.le⟩
      have hs_pos : y s ∈ strictPosOrthant N := hy_pos_Ico s ⟨hs0.le, hs.2.trans ht.2⟩
      have hy_d : HasDerivAt y (f (y s)) s :=
        ((isODESolutionOn_iff.mp hy_ode).2 s hs_Icc).hasDerivAt (Icc_mem_nhds hs0 hsT)
      have hcomp_d : ∀ i : Fin N,
          HasDerivAt (fun τ ↦ (Real.log (y τ i)) ^ 2)
            (2 * Real.log (y s i) * logVectorField f (vecLog (y s)) i) s := fun i ↦ by
        have hyi_d : HasDerivAt (fun τ ↦ y τ i) (f (y s) i) s :=
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
            hy_d
        have hlog_d : HasDerivAt (fun τ ↦ Real.log (y τ i)) (growthRate f (y s) i) s := by
          rw [growthRate_apply]
          exact hyi_d.log (mem_strictPosOrthant_iff.mp hs_pos i).ne'
        have hpow_d := hlog_d.pow 2
        refine hpow_d.congr_deriv ?_
        rw [logVectorField_vecLog f hs_pos i]
        ring
      have hsum_eq : g = fun τ ↦ ∑ i : Fin N, (Real.log (y τ i)) ^ 2 := by
        ext τ
        simp only [g, EuclideanSpace.norm_sq_eq, vecLog_apply, Real.norm_eq_abs, sq_abs]
      have hsum_d := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hcomp_d i
      rw [← hsum_eq] at hsum_d
      refine hsum_d.congr_deriv ?_
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [vecLog_apply, RCLike.inner_apply, conj_trivial]
      ring
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope g
      (fun s ↦ 2 * inner ℝ (logVectorField f (vecLog (y s))) (vecLog (y s))) ht.1 hg_cont hg_deriv
    have hdiff_pos : 0 < t - 0 := sub_pos.mpr ht.1
    have hslope_le : (g t - g 0) / (t - 0) ≤ 0 := by
      rw [← hc_eq]
      exact mul_nonpos_of_nonneg_of_nonpos zero_le_two (hinner_nonpos _)
    have hgt0 : g t ≤ g 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hslope_le hdiff_pos.le
      rw [div_mul_cancel₀ _ hdiff_pos.ne'] at this
      linarith
    simpa [g, hy0] using hgt0
  have hlower : ∀ t ∈ Set.Ioo 0 t₁, Real.exp (-‖vecLog y₀‖) ≤ y t i_bad := by
    intro t ht
    have hsq : Real.log (y t i_bad) ^ 2 ≤ ‖vecLog y₀‖ ^ 2 := by
      have hterm : Real.log (y t i_bad) ^ 2 ≤ ∑ i : Fin N, Real.log (y t i) ^ 2 :=
        Finset.single_le_sum (fun i _ ↦ sq_nonneg (Real.log (y t i))) (Finset.mem_univ i_bad)
      have hnorm : ∑ i : Fin N, Real.log (y t i) ^ 2 = ‖vecLog (y t)‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      exact (hterm.trans hnorm.le).trans (hnorm_sq_le t ht)
    have hsq' : |Real.log (y t i_bad)| ^ 2 ≤ ‖vecLog y₀‖ ^ 2 := by
      simpa [sq_abs] using hsq
    have habs : |Real.log (y t i_bad)| ≤ ‖vecLog y₀‖ :=
      (abs_le_of_sq_le_sq' hsq' (norm_nonneg _)).2
    have hneg : -‖vecLog y₀‖ ≤ Real.log (y t i_bad) := (abs_le.mp habs).1
    have hypos : 0 < y t i_bad := mem_strictPosOrthant_iff.mp (hy_pos_Ico t ⟨ht.1.le, ht.2⟩) i_bad
    simpa [Real.exp_log hypos] using Real.exp_le_exp.mpr hneg
  have htend : Filter.Tendsto (fun t ↦ y t i_bad) (𝓝[Set.Ioo 0 t₁] t₁) (𝓝 (y t₁ i_bad)) := by
    have hsub : Set.Ioo 0 t₁ ⊆ Set.Icc 0 T := fun t ht ↦ ⟨ht.1.le, ht.2.le.trans ht₁_Icc.2⟩
    have hc := (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i_bad).continuousAt.comp_continuousWithinAt
      (hy_cont t₁ ht₁_Icc)
    exact hc.tendsto.mono_left (nhdsWithin_mono t₁ hsub)
  have : (𝓝[Set.Ioo 0 t₁] t₁).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo ht₁_pos.ne]
    exact ⟨ht₁_pos.le, le_rfl⟩
  have hle_lim : Real.exp (-‖vecLog y₀‖) ≤ y t₁ i_bad :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (eventually_nhdsWithin_of_forall (s := Set.Ioo 0 t₁) fun t ht ↦ hlower t ht)
  have hexp_pos : 0 < Real.exp (-‖vecLog y₀‖) := Real.exp_pos _
  linarith

/-! ### 1. Counterexample to the Global Uniform Formulation of `\label{thm:NkContract}` -/

/-- One-dimensional cubic logarithmic vector field `f(y)_0 = -y_0 (log y_0)^3` on `ℝ^1`. -/
noncomputable def cubicLogField (y : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ -(y 0 * Real.log (y 0) ^ 3))

theorem cubicLogField_def (y : EuclideanSpace ℝ (Fin 1)) :
    cubicLogField y = WithLp.toLp 2 (fun _ ↦ -(y 0 * Real.log (y 0) ^ 3)) := by rfl

@[simp, grind =]
theorem cubicLogField_apply (y : EuclideanSpace ℝ (Fin 1)) (i : Fin 1) :
    cubicLogField y i = -(y 0 * Real.log (y 0) ^ 3) := by rfl

/-- In log coordinates, `cubicLogField` transforms identically to `ODE.cubicDissipativeField`. -/
theorem logVectorField_cubicLogField :
    logVectorField cubicLogField = ODE.cubicDissipativeField := by
  ext u i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  have hexp_ne : Real.exp (u 0) ≠ 0 := Real.exp_ne_zero _
  have hnorm_sq : ‖u‖ ^ 2 = u 0 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [logVectorField_apply, cubicLogField_apply, vecExp_apply, Real.log_exp,
    neg_div, mul_div_cancel_left₀ _ hexp_ne, ODE.cubicDissipativeField_apply,
    PiLp.smul_apply, smul_eq_mul, hnorm_sq]
  ring

/-- `cubicLogField` is logarithmically dissipative with constant `ν = 0`. -/
theorem isLogDissipative_cubicLogField : IsLogDissipative cubicLogField 0 := by
  rw [isLogDissipative_def, logVectorField_cubicLogField]
  exact ODE.isOneSidedLipschitzOn_cubicDissipativeField

/-- `logVectorField cubicLogField` is smooth (`C^∞`) on `ℝ^1`. -/
theorem contDiff_logVectorField_cubicLogField :
    ContDiff ℝ ⊤ (logVectorField cubicLogField) := by
  rw [logVectorField_cubicLogField]
  have heq : (ODE.cubicDissipativeField : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) =
      fun u ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ -(u 0 ^ 3)) := by
    ext u i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have hnorm_sq : ‖u‖ ^ 2 = u 0 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rw [ODE.cubicDissipativeField_apply, PiLp.smul_apply, smul_eq_mul, hnorm_sq]
    change -u.ofLp 0 ^ 2 * u.ofLp 0 = ((EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦
      -(u.ofLp 0 ^ 3)).ofLp 0
    simp only [PiLp.continuousLinearEquiv_symm_apply]
    ring
  rw [heq]
  have h0 : ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun _ ↦ (h0.pow 3).neg)

/-- `cubicLogField` is smooth (`C^∞`) on `strictPosOrthant 1`. -/
theorem contDiffOn_cubicLogField : ContDiffOn ℝ ⊤ cubicLogField (strictPosOrthant 1) := by
  intro y hy
  have heq : cubicLogField = fun z : EuclideanSpace ℝ (Fin 1) ↦
      (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ -(z 0 * Real.log (z 0) ^ 3)) := by
    ext z i
    simp [cubicLogField_apply, PiLp.continuousLinearEquiv_symm_apply]
  rw [heq]
  have h0 : ContDiffAt ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) y :=
    contDiffAt_piLp_apply 2
  have hlog : ContDiffAt ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.log (z 0)) y :=
    h0.log (mem_strictPosOrthant_iff.mp hy 0).ne'
  have hcoord :
      ContDiffAt ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 1) ↦ -(z 0 * Real.log (z 0) ^ 3)) y :=
    (h0.mul (hlog.pow 3)).neg
  exact ((EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.contDiffAt.comp y
    (contDiffAt_pi.mpr fun _ ↦ hcoord)).contDiffWithinAt

/-- `strictPosOrthant 1` is forward invariant under `cubicLogField` for every horizon `T : ℝ`. -/
theorem isPositiveInvariant_cubicLogField (T : ℝ) : IsPositiveInvariant cubicLogField T :=
  isPositiveInvariant_of_isLogDissipative_of_apply_one_eq_zero isLogDissipative_cubicLogField
    (by ext i; simp [cubicLogField_apply]) T

/-- `cubicLogField` satisfies global collocation solvability at right Gauss--Radau nodes
`Quadrature.radauRightUnitNodes 0`. -/
theorem hasGlobalCollocationSolvability_cubicLogField :
    HasGlobalCollocationSolvability cubicLogField (Quadrature.radauRightUnitNodes 0) := by
  rw [hasGlobalCollocationSolvability_def]
  intro h hh y hy
  let τ := Quadrature.radauRightUnitNodes 0
  have hQ00 : quadMatrix τ 0 0 = 1 := by
    have hsum := sum_quadMatrix_eq_node (Quadrature.injective_radauRightUnitNodes 0) 0
    rw [Fin.sum_univ_one, Quadrature.radauRightUnitNodes_zero_eq] at hsum
    exact hsum
  let φ : ℝ → ℝ := fun v ↦ v + h * v ^ 3
  have hφ_mono : StrictMono φ :=
    strictMono_id.add ((Odd.strictMono_pow (by decide : Odd 3)).const_mul hh)
  have hφ_cont : Continuous φ :=
    continuous_id.add (continuous_const.mul (continuous_pow 3))
  let u₀ : ℝ := Real.log (y 0)
  let R : ℝ := |u₀| + 1
  have hR_pos : 0 < R := by positivity
  have hlow : φ (-R) ≤ u₀ := by
    have hpow : (-R) ^ 3 = -(R ^ 3) := by ring
    have hle : h * (-R) ^ 3 ≤ 0 := by
      rw [hpow]
      exact mul_nonpos_of_nonneg_of_nonpos hh.le (neg_nonpos.mpr (pow_nonneg hR_pos.le 3))
    have hneg : -R ≤ u₀ := by linarith [neg_abs_le u₀]
    dsimp [φ]
    linarith
  have hupp : u₀ ≤ φ R := by
    have hge : 0 ≤ h * R ^ 3 := mul_nonneg hh.le (pow_nonneg hR_pos.le 3)
    have hpos : u₀ ≤ R := by linarith [le_abs_self u₀]
    dsimp [φ]
    linarith
  obtain ⟨v, _, hv⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hφ_cont.continuousOn
    ⟨hlow, hupp⟩
  let Y₀ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ Real.exp v)
  have hY₀_pos : IsPositiveStageFamily Y₀ :=
    isPositiveStageFamily_iff.mpr fun _ ↦ mem_strictPosOrthant_iff.mpr fun _ ↦ Real.exp_pos v
  refine ⟨Y₀, ⟨hY₀_pos, ?_⟩, ?_⟩
  · rw [decHighOp_eq_zero_iff_log_collocation cubicLogField τ h hy hY₀_pos]
    intro m i
    have hm : m = 0 := Fin.eq_zero m
    have hi : i = 0 := Fin.eq_zero i
    subst hm hi
    have hgr : growthRate cubicLogField (Y₀ 0) 0 = -(v ^ 3) := by
      rw [growthRate_apply, cubicLogField_apply]
      change -(Real.exp v * Real.log (Real.exp v) ^ 3) / Real.exp v = -(v ^ 3)
      rw [Real.log_exp, neg_div, mul_div_cancel_left₀ _ (Real.exp_ne_zero v)]
    rw [Fin.sum_univ_one, hQ00, one_mul, hgr]
    change Real.log (Real.exp v) = u₀ + h * -(v ^ 3)
    rw [Real.log_exp]
    dsimp [φ] at hv
    linarith
  · rintro Y ⟨hY_pos, hY_eq⟩
    have hlog := (decHighOp_eq_zero_iff_log_collocation cubicLogField τ h hy hY_pos).mp hY_eq
    have h00 := hlog 0 0
    have hY0_pos : 0 < Y 0 0 :=
      mem_strictPosOrthant_iff.mp (isPositiveStageFamily_iff.mp hY_pos 0) 0
    have hgr : growthRate cubicLogField (Y 0) 0 = -(Real.log (Y 0 0) ^ 3) := by
      rw [growthRate_apply, cubicLogField_apply, neg_div, mul_div_cancel_left₀ _ hY0_pos.ne']
    rw [Fin.sum_univ_one, hQ00, one_mul, hgr] at h00
    have hv' : φ (Real.log (Y 0 0)) = φ v := by
      have hv_eq : v + h * v ^ 3 = u₀ := hv
      dsimp [φ]
      rw [hv_eq]
      change Real.log (Y 0 0) + h * Real.log (Y 0 0) ^ 3 = u₀
      linarith
    have hlog_eq : Real.log (Y 0 0) = v := hφ_mono.injective hv'
    ext m i
    have hm : m = 0 := Fin.eq_zero m
    have hi : i = 0 := Fin.eq_zero i
    subst hm hi
    have hexp : Y 0 0 = Real.exp v := by
      rw [← hlog_eq, Real.exp_log hY0_pos]
    exact hexp

/-- Closed-form one-step predictor on `cubicLogField` for `y = exp(u)`. -/
theorem spidecStep_cubicLogField_zero_exp (h u : ℝ) :
    spidecStep cubicLogField (Quadrature.radauRightUnitNodes 0) h 0
        (WithLp.toLp 2 (fun _ ↦ Real.exp u)) =
      WithLp.toLp 2 (fun _ ↦ Real.exp (u - h * u ^ 3)) := by
  ext i
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  rw [spidecStep_apply, spidecStage_zero, spidecPredictor_apply, Fin.last_zero,
    Quadrature.radauRightUnitNodes_zero_eq, mul_one, growthRate_apply, cubicLogField_apply]
  change Real.exp u * Real.exp (h * (-(Real.exp u * Real.log (Real.exp u) ^ 3) / Real.exp u)) =
    Real.exp (u - h * u ^ 3)
  rw [Real.log_exp, neg_div, mul_div_cancel_left₀ _ (Real.exp_ne_zero u), ← Real.exp_add]
  congr 1
  ring

/-- For every `C : ℝ` and every step size `h > 0`, `spidecStep cubicLogField ... h 0` violates
the bound `d(Φ(y), Φ(z)) ≤ d(y, z) + C h^2` at suitable `y, z ∈ strictPosOrthant 1`. -/
theorem cubicLogField_spidecStep_unbounded (C h : ℝ) (hh : 0 < h) :
    ∃ y ∈ strictPosOrthant 1, ∃ z ∈ strictPosOrthant 1,
      logMetric y z + C * h ^ (0 + 2) <
        logMetric (spidecStep cubicLogField (Quadrature.radauRightUnitNodes 0) h 0 y)
          (spidecStep cubicLogField (Quadrature.radauRightUnitNodes 0) h 0 z) := by
  let u : ℝ := max 1 (|C| * h + 2 / h + 1)
  have hu_ge1 : 1 ≤ u := le_max_left _ _
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge1
  have hu_gt : |C| * h + 2 / h < u := by
    linarith [le_max_right 1 (|C| * h + 2 / h + 1)]
  have hhu : |C| * h ^ 2 + 2 < h * u := by
    have hmul := mul_lt_mul_of_pos_left hu_gt hh
    have hsimp : h * (|C| * h + 2 / h) = |C| * h ^ 2 + 2 := by
      field_simp [hh.ne']
    linarith
  have hu2_ge_u : u ≤ u ^ 2 := by nlinarith
  have hhu2 : |C| * h ^ 2 + 2 < h * u ^ 2 :=
    lt_of_lt_of_le hhu (mul_le_mul_of_nonneg_left hu2_ge_u hh.le)
  have h2_lt : 2 < h * u ^ 2 := by linarith [mul_nonneg (abs_nonneg C) (sq_nonneg h)]
  have h2u_lt : 2 * u < h * u ^ 3 := by
    have := mul_lt_mul_of_pos_right h2_lt hu_pos
    linarith [show h * u ^ 2 * u = h * u ^ 3 by ring]
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ Real.exp u)
  let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hy : y ∈ strictPosOrthant 1 := mem_strictPosOrthant_iff.mpr fun _ ↦ Real.exp_pos u
  have hz : z ∈ strictPosOrthant 1 := mem_strictPosOrthant_iff.mpr fun _ ↦ zero_lt_one
  have hz_step : spidecStep cubicLogField (Quadrature.radauRightUnitNodes 0) h 0 z = z :=
    spidecStep_eq_of_mem_equilibriumSet cubicLogField _ h 0
      (mem_equilibriumSet_iff.mpr ⟨hz, by ext i; simp [z, cubicLogField_apply]⟩)
  have hy_step : spidecStep cubicLogField (Quadrature.radauRightUnitNodes 0) h 0 y =
      WithLp.toLp 2 (fun _ ↦ Real.exp (u - h * u ^ 3)) :=
    spidecStep_cubicLogField_zero_exp h u
  have hd_yz : logMetric y z = u := by
    rw [logMetric_def, EuclideanSpace.norm_eq]
    simp [y, z, Real.log_exp, Real.log_one, Real.sqrt_sq hu_pos.le]
  have hstep_neg : u - h * u ^ 3 < 0 := by linarith
  have hd_step : logMetric (spidecStep cubicLogField (Quadrature.radauRightUnitNodes 0) h 0 y)
      (spidecStep cubicLogField (Quadrature.radauRightUnitNodes 0) h 0 z) = h * u ^ 3 - u := by
    rw [hz_step, hy_step, logMetric_def, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, WithLp.ofLp_sub, Pi.sub_apply, vecLog_apply, Real.norm_eq_abs,
      sq_abs]
    have hz0 : (z : EuclideanSpace ℝ (Fin 1)) 0 = 1 := rfl
    change √((Real.log (Real.exp (u - h * u ^ 3)) - Real.log ((z : EuclideanSpace ℝ (Fin 1)) 0)) ^
      2) = h * u ^ 3 - u
    rw [hz0, Real.log_exp, Real.log_one, sub_zero, Real.sqrt_sq_eq_abs, abs_of_neg hstep_neg]
    ring
  refine ⟨y, hy, z, hz, ?_⟩
  rw [hd_yz, hd_step]
  have h1 : |C| * h ^ 2 < h * u ^ 2 - 2 := by linarith
  have hgap : |C| * h ^ 2 < u * (h * u ^ 2 - 2) := by nlinarith
  have hC : C * h ^ (0 + 2) ≤ |C| * h ^ 2 := by
    simpa using mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg h)
  linarith

/-- Disproof of the global uniform statement of `\label{thm:NkContract}`
(`Preprint.tex:1126-1142`): even for `N = 1`, `M = 0`, `N_k = 0 ≤ M`, and `cubicLogField`
(which satisfies `IsLogDissipative 0`, `IsPositiveInvariant`, `ContDiffOn ℝ ⊤`, and
`HasGlobalCollocationSolvability` at algebraically stable right Gauss--Radau nodes), no global
constant `C > 0` works uniformly over `y, z ∈ ℝ₊^1`. -/
theorem not_spidecStep_nkContract_uniform :
    ¬ ∃ C > 0, ∀ h > 0, ∀ y ∈ strictPosOrthant 1, ∀ z ∈ strictPosOrthant 1,
      logMetric (spidecStep cubicLogField (Quadrature.radauRightUnitNodes 0) h 0 y)
        (spidecStep cubicLogField (Quadrature.radauRightUnitNodes 0) h 0 z) ≤
        logMetric y z + C * h ^ (0 + 2) := by
  rintro ⟨C, _, hbound⟩
  obtain ⟨y, hy, z, hz, hviol⟩ := cubicLogField_spidecStep_unbounded C 1 zero_lt_one
  exact not_lt_of_ge (hbound 1 zero_lt_one y hy z hz) hviol

/-- Even when `h` is restricted to `(0, h₀]` for any `h₀ > 0`, no uniform `C > 0` works globally
over `y, z ∈ strictPosOrthant 1`. -/
theorem not_spidecStep_nkContract_uniform_Ioc {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ¬ ∃ C > 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ y ∈ strictPosOrthant 1, ∀ z ∈ strictPosOrthant 1,
      logMetric (spidecStep cubicLogField (Quadrature.radauRightUnitNodes 0) h 0 y)
        (spidecStep cubicLogField (Quadrature.radauRightUnitNodes 0) h 0 z) ≤
        logMetric y z + C * h ^ (0 + 2) := by
  rintro ⟨C, _, hbound⟩
  obtain ⟨y, hy, z, hz, hviol⟩ := cubicLogField_spidecStep_unbounded C h₀ hh₀
  exact not_lt_of_ge (hbound h₀ ⟨hh₀, le_rfl⟩ y hy z hz) hviol

/-! ### 2. Sharp Compact and Local-in-`h` Repair of `\label{thm:NkContract}` -/

private lemma contDiffAt_logVectorField_of_contDiffOn {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ContDiffOn ℝ 1 f (strictPosOrthant N)) (u : EuclideanSpace ℝ (Fin N)) :
    ContDiffAt ℝ 1 (logVectorField f) u := by
  have heq : logVectorField f = fun w : EuclideanSpace ℝ (Fin N) ↦
      (EuclideanSpace.equiv (Fin N) ℝ).symm
        (fun i ↦ f (vecExp w) i / Real.exp (w i)) := by
    ext w i
    simp [logVectorField_apply, PiLp.continuousLinearEquiv_symm_apply]
  rw [heq]
  have hf_at : ContDiffAt ℝ 1 f (vecExp u) :=
    hf.contDiffAt ((isOpen_strictPosOrthant N).mem_nhds (vecExp_mem_strictPosOrthant u))
  have hf_comp : ContDiffAt ℝ 1 (fun w ↦ f (vecExp w)) u :=
    hf_at.comp u (contDiff_vecExp 1).contDiffAt
  have hcoord : ∀ i : Fin N,
      ContDiffAt ℝ 1 (fun w : EuclideanSpace ℝ (Fin N) ↦ f (vecExp w) i / Real.exp (w i)) u :=
    fun i ↦ by
      have hnum : ContDiffAt ℝ 1 (fun w ↦ f (vecExp w) i) u :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.contDiffAt.comp u
          hf_comp
      have hwi : ContDiffAt ℝ 1 (fun w : EuclideanSpace ℝ (Fin N) ↦ w i) u :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.contDiffAt
      have hden : ContDiffAt ℝ 1 (fun w : EuclideanSpace ℝ (Fin N) ↦ Real.exp (w i)) u :=
        Real.contDiff_exp.contDiffAt.comp u hwi
      exact hnum.div hden (Real.exp_ne_zero _)
  exact (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.contDiffAt.comp u
    (contDiffAt_pi.mpr hcoord)

private lemma exists_compact_logTube_bounds {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ContDiffOn ℝ 1 f (strictPosOrthant N)) {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hK_sub : K ⊆ strictPosOrthant N) :
    ∃ S₁ : Set (EuclideanSpace ℝ (Fin N)),
      IsCompact S₁ ∧
      (∀ y ∈ K, Metric.closedBall (vecLog y) 1 ⊆ S₁) ∧
      ∃ L : ℝ≥0, ∃ M_G : ℝ,
        0 ≤ M_G ∧ LipschitzOnWith L (logVectorField f) S₁ ∧
          ∀ w ∈ S₁, ‖logVectorField f w‖ ≤ M_G := by
  let S₁ : Set (EuclideanSpace ℝ (Fin N)) :=
    (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦ p.1 + p.2) ''
      ((vecLog '' K) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hUK : IsCompact (vecLog '' K) :=
    hK.image_of_continuousOn ((continuousOn_vecLog N).mono hK_sub)
  have hS₁ : IsCompact S₁ :=
    (hUK.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)).image continuous_add
  have hsub : ∀ y ∈ K, Metric.closedBall (vecLog y) 1 ⊆ S₁ := by
    intro y hy w hw
    refine ⟨(vecLog y, w - vecLog y), ⟨⟨y, hy, rfl⟩, ?_⟩, add_sub_cancel _ _⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hG_at : ∀ w : EuclideanSpace ℝ (Fin N), ContDiffAt ℝ 1 (logVectorField f) w :=
    contDiffAt_logVectorField_of_contDiffOn hf
  have hloc : LocallyLipschitzOn S₁ (logVectorField f) := by
    intro w _
    rcases (hG_at w).exists_lipschitzOnWith with ⟨L, t, ht, hLt⟩
    exact ⟨L, S₁ ∩ t, inter_mem_nhdsWithin S₁ ht, hLt.mono Set.inter_subset_right⟩
  obtain ⟨L, hLip⟩ := hloc.exists_lipschitzOnWith_of_compact hS₁
  have hG_cont : Continuous (logVectorField f) :=
    continuous_iff_continuousAt.mpr fun w ↦ (hG_at w).continuousAt
  obtain ⟨M_G, hM_nonneg, hM_le⟩ : ∃ M_G : ℝ, 0 ≤ M_G ∧ ∀ w ∈ S₁, ‖logVectorField f w‖ ≤ M_G := by
    by_cases hne : S₁.Nonempty
    · obtain ⟨wmax, hwmax, hmax⟩ := hS₁.exists_isMaxOn hne hG_cont.norm.continuousOn
      exact ⟨‖logVectorField f wmax‖, norm_nonneg _, fun w hw ↦ hmax hw⟩
    · refine ⟨0, le_rfl, fun w hw ↦ absurd ⟨w, hw⟩ hne⟩
  exact ⟨S₁, hS₁, hsub, L, M_G, hM_nonneg, hLip, hM_le⟩

private lemma quadRowNorm_nonneg {M : ℕ} (τ : Fin (M + 1) → ℝ) : 0 ≤ quadRowNorm τ := by
  rw [quadRowNorm_def]
  exact (ButcherTableau.collocation τ).rowSumNorm_nonneg

private lemma norm_stageMap_sub_center_le {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    {S₁ : Set (EuclideanSpace ℝ (Fin N))} {M_G : ℝ}
    (hM_nonneg : 0 ≤ M_G) (hM_le : ∀ w ∈ S₁, ‖logVectorField f w‖ ≤ M_G)
    {h : ℝ} (hh : 0 ≤ h) (u₀ : EuclideanSpace ℝ (Fin N))
    {W : Fin (M + 1) → EuclideanSpace ℝ (Fin N)} (hW : ∀ j : Fin (M + 1), W j ∈ S₁) :
    ‖(ButcherTableau.collocation τ).stageMap (logVectorField f) h u₀ W - fun _ ↦ u₀‖ ≤
      h * quadRowNorm τ * M_G := by
  have hrhs : 0 ≤ h * quadRowNorm τ * M_G :=
    mul_nonneg (mul_nonneg hh (quadRowNorm_nonneg τ)) hM_nonneg
  refine (pi_norm_le_iff_of_nonneg hrhs).2 fun m ↦ ?_
  rw [Pi.sub_apply, ButcherTableau.stageMap_apply, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hh]
  calc
    h * ‖∑ j : Fin (M + 1), (ButcherTableau.collocation τ).matrix m j •
          logVectorField f (W j)‖
        ≤ h * ∑ j : Fin (M + 1), ‖(ButcherTableau.collocation τ).matrix m j •
              logVectorField f (W j)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hh
    _ = h * ∑ j : Fin (M + 1), |(ButcherTableau.collocation τ).matrix m j| *
          ‖logVectorField f (W j)‖ := by
          simp [norm_smul]
    _ ≤ h * ∑ j : Fin (M + 1), |(ButcherTableau.collocation τ).matrix m j| * M_G :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hM_le (W j) (hW j))
              (abs_nonneg _)) hh
    _ = h * (∑ j : Fin (M + 1), |quadMatrix τ m j|) * M_G := by
          rw [← Finset.sum_mul, quadMatrix_def]; ring
    _ ≤ h * quadRowNorm τ * M_G :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sum_abs_quadMatrix_le_quadRowNorm τ m) hh) hM_nonneg

private lemma norm_stageMap_sub_stageMap_le {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    {S₁ : Set (EuclideanSpace ℝ (Fin N))} {L : ℝ≥0}
    (hLip : LipschitzOnWith L (logVectorField f) S₁)
    {h : ℝ} (hh : 0 ≤ h) (u₀ : EuclideanSpace ℝ (Fin N))
    {W₁ W₂ : Fin (M + 1) → EuclideanSpace ℝ (Fin N)}
    (hW₁ : ∀ j : Fin (M + 1), W₁ j ∈ S₁) (hW₂ : ∀ j : Fin (M + 1), W₂ j ∈ S₁) :
    ‖(ButcherTableau.collocation τ).stageMap (logVectorField f) h u₀ W₁ -
        (ButcherTableau.collocation τ).stageMap (logVectorField f) h u₀ W₂‖ ≤
      (h * quadRowNorm τ * (L : ℝ)) * ‖W₁ - W₂‖ := by
  have hrhs : 0 ≤ (h * quadRowNorm τ * (L : ℝ)) * ‖W₁ - W₂‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hh (quadRowNorm_nonneg τ))
      L.coe_nonneg) (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg hrhs).2 fun m ↦ ?_
  have hdiff : (ButcherTableau.collocation τ).stageMap (logVectorField f) h u₀ W₁ m -
      (ButcherTableau.collocation τ).stageMap (logVectorField f) h u₀ W₂ m =
      h • ∑ j : Fin (M + 1), (ButcherTableau.collocation τ).matrix m j •
        (logVectorField f (W₁ j) - logVectorField f (W₂ j)) := by
    rw [ButcherTableau.stageMap_apply, ButcherTableau.stageMap_apply, add_sub_add_left_eq_sub,
      ← smul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← smul_sub]
  rw [Pi.sub_apply, hdiff, norm_smul, Real.norm_of_nonneg hh]
  calc
    h * ‖∑ j : Fin (M + 1), (ButcherTableau.collocation τ).matrix m j •
          (logVectorField f (W₁ j) - logVectorField f (W₂ j))‖
        ≤ h * ∑ j : Fin (M + 1), ‖(ButcherTableau.collocation τ).matrix m j •
              (logVectorField f (W₁ j) - logVectorField f (W₂ j))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hh
    _ = h * ∑ j : Fin (M + 1), |(ButcherTableau.collocation τ).matrix m j| *
          ‖logVectorField f (W₁ j) - logVectorField f (W₂ j)‖ := by
          simp [norm_smul]
    _ ≤ h * ∑ j : Fin (M + 1), |(ButcherTableau.collocation τ).matrix m j| *
          ((L : ℝ) * ‖W₁ - W₂‖) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hh
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hdist := hLip.dist_le_mul (W₁ j) (hW₁ j) (W₂ j) (hW₂ j)
          rw [dist_eq_norm, dist_eq_norm] at hdist
          exact hdist.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (W₁ - W₂) j) L.coe_nonneg)
    _ = h * (∑ j : Fin (M + 1), |quadMatrix τ m j|) * (L : ℝ) * ‖W₁ - W₂‖ := by
          rw [← Finset.sum_mul, quadMatrix_def]; ring
    _ ≤ (h * quadRowNorm τ * (L : ℝ)) * ‖W₁ - W₂‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sum_abs_quadMatrix_le_quadRowNorm τ m) hh) L.coe_nonneg

private lemma spidecStage_vecLog_eq_stageMap {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (h : ℝ) (k : ℕ) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N) :
    (fun m ↦ vecLog (spidecStage f τ h (k + 1) y m)) =
      (ButcherTableau.collocation τ).stageMap (logVectorField f) h (vecLog y)
        (fun m ↦ vecLog (spidecStage f τ h k y m)) := by
  ext m i
  have hpos_j : ∀ j : Fin (M + 1), spidecStage f τ h k y j ∈ strictPosOrthant N := fun j ↦
    spidecStage_mem_strictPosOrthant f τ h k hy j
  rw [vecLog_apply, spidecStage_succ, spidecSweepStep_apply,
    Real.log_mul (mem_strictPosOrthant_iff.mp hy i).ne' (Real.exp_ne_zero _), Real.log_exp,
    ButcherTableau.stageMap_apply, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, vecLog_apply]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, quadMatrix_def, logVectorField_vecLog f (hpos_j j) i]

private lemma spidecStage_zero_vecLog_apply {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (h : ℝ) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ strictPosOrthant N) (m : Fin (M + 1)) :
    vecLog (spidecStage f τ h 0 y m) = vecLog y + (h * τ m) • logVectorField f (vecLog y) := by
  ext i
  rw [vecLog_apply, spidecStage_zero, spidecPredictor_apply,
    Real.log_mul (mem_strictPosOrthant_iff.mp hy i).ne' (Real.exp_ne_zero _), Real.log_exp,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecLog_apply, logVectorField_vecLog f hy i]

/-- Quantitative stagewise log-metric convergence of SPIDeC sweeps to the collocation map on any
compact set `K ⊆ strictPosOrthant N`: for all `Nk : ℕ` (without requiring `Nk ≤ M`), there exist
`h₀ > 0` and `C > 0` such that `d(Φ^{h,Nk}(y), Ψ^h(y)) ≤ C h^{Nk + 2}` for all `h ∈ (0, h₀]`
and `y ∈ K`. -/
theorem logMetric_spidecStep_collocationMap_le_on_compact {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (hτ : IsSPIDeCNodes τ) (hSol : HasGlobalCollocationSolvability f τ)
    (hf : ContDiffOn ℝ 1 f (strictPosOrthant N)) {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hK_sub : K ⊆ strictPosOrthant N) (Nk : ℕ) :
    ∃ h₀ > 0, ∃ C > 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ y ∈ K,
      logMetric (spidecStep f τ h Nk y) (collocationMap hSol h y) ≤ C * h ^ (Nk + 2) := by
  obtain ⟨S₁, _, hS₁_sub, L, M_G, hM_nonneg, hLip, hM_le⟩ :=
    exists_compact_logTube_bounds hf hK hK_sub
  let C_Q : ℝ := quadRowNorm τ
  have hCQ_ge1 : 1 ≤ C_Q := one_le_quadRowNorm hτ
  have hCQ_pos : 0 < C_Q := lt_of_lt_of_le zero_lt_one hCQ_ge1
  let B : ℝ := max M_G (L : ℝ) + 1
  have hB_pos : 0 < B := by positivity
  have hMB : M_G ≤ B := (le_max_left _ _).trans (by linarith)
  have hLB : (L : ℝ) ≤ B := (le_max_right _ _).trans (by linarith)
  let h₀ : ℝ := (2 * C_Q * B)⁻¹
  have hh₀_pos : 0 < h₀ := inv_pos.mpr (by positivity)
  let C_err : ℝ := C_Q ^ (Nk + 2) * (L : ℝ) ^ (Nk + 1) * M_G
  have hCerr_nonneg : 0 ≤ C_err := by positivity
  refine ⟨h₀, hh₀_pos, C_err + 1, by positivity, fun h hh y hyK ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hy_pos : y ∈ strictPosOrthant N := hK_sub hyK
  have hh_bound : h * C_Q * B ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hh.2 (by positivity : 0 ≤ C_Q * B)
    have hid : h₀ * (C_Q * B) = 1 / 2 := by
      dsimp [h₀]
      field_simp [hCQ_pos.ne', hB_pos.ne']
    linarith [show h * C_Q * B = h * (C_Q * B) by ring]
  have hh_M : h * C_Q * M_G ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hMB (by positivity : 0 ≤ h * C_Q)).trans hh_bound
  have hh_L : h * C_Q * (L : ℝ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hLB (by positivity : 0 ≤ h * C_Q)).trans hh_bound
  let u₀ : EuclideanSpace ℝ (Fin N) := vecLog y
  let T_y := (ButcherTableau.collocation τ).stageMap (logVectorField f) h u₀
  let B_y : Set (Fin (M + 1) → EuclideanSpace ℝ (Fin N)) :=
    Metric.closedBall (fun _ ↦ u₀) 1
  have hB_mem_S₁ : ∀ W ∈ B_y, ∀ j : Fin (M + 1), W j ∈ S₁ := by
    intro W hW j
    apply hS₁_sub y hyK
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hW' : ‖W - fun _ ↦ u₀‖ ≤ 1 := by
      simpa [B_y, Metric.mem_closedBall, dist_eq_norm] using hW
    exact (norm_le_pi_norm (W - fun _ ↦ u₀) j).trans hW'
  have hmaps : Set.MapsTo T_y B_y B_y := by
    intro W hW
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_stageMap_sub_center_le hM_nonneg hM_le hh_pos.le u₀
      (hB_mem_S₁ W hW)).trans (hh_M.trans (by norm_num))
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict T_y B_y B_y) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun W₁ W₂ ↦ ?_⟩
    change dist (T_y W₁.1) (T_y W₂.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist W₁.1 W₂.1
    rw [dist_eq_norm, dist_eq_norm]
    have hstep := norm_stageMap_sub_stageMap_le (τ := τ) hLip hh_pos.le u₀
      (hB_mem_S₁ W₁.1 W₁.2) (hB_mem_S₁ W₂.1 W₂.2)
    exact hstep.trans (mul_le_mul_of_nonneg_right (by simpa using hh_L) (norm_nonneg _))
  have hB_complete : IsComplete B_y := Metric.isClosed_closedBall.isComplete
  have hcenter_mem : (fun _ : Fin (M + 1) ↦ u₀) ∈ B_y := Metric.mem_closedBall_self zero_le_one
  obtain ⟨Wstar, hWstar_mem, hWstar_fp, _⟩ :=
    hcontr.exists_fixedPoint' hB_complete hmaps hcenter_mem (edist_ne_top _ _)
  let Ystar : Fin (M + 1) → EuclideanSpace ℝ (Fin N) := fun m ↦ vecExp (Wstar m)
  have hYstar_pos : IsPositiveStageFamily Ystar :=
    isPositiveStageFamily_iff.mpr fun m ↦ vecExp_mem_strictPosOrthant (Wstar m)
  have hYstar_eq : decHighOp f τ h y Ystar = 0 := by
    rw [decHighOp_eq_zero_iff_log_collocation f τ h hy_pos hYstar_pos]
    intro m i
    have hm_fp := congrArg (fun W ↦ W m i) hWstar_fp.eq
    change ((ButcherTableau.collocation τ).stageMap (logVectorField f) h u₀ Wstar m) i =
      Wstar m i at hm_fp
    rw [ButcherTableau.stageMap_apply, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum,
      Finset.sum_apply] at hm_fp
    change Real.log (vecExp (Wstar m) i) =
      Real.log (y i) + h * ∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (Ystar j) i
    rw [← vecLog_apply (vecExp (Wstar m)) i, vecLog_vecExp, ← vecLog_apply y i]
    calc
      Wstar m i = u₀ i + h * ∑ j : Fin (M + 1), (ButcherTableau.collocation τ).matrix m j *
          logVectorField f (Wstar j) i := by
        simpa [PiLp.smul_apply, smul_eq_mul] using hm_fp.symm
      _ = u₀ i + h * ∑ j : Fin (M + 1), quadMatrix τ m j * growthRate f (Ystar j) i := by
        congr 2
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [quadMatrix_def,
          ← logVectorField_vecLog f (isPositiveStageFamily_iff.mp hYstar_pos j) i,
          vecLog_vecExp]
  have hYstar_colloc : Ystar = collocationStages hSol h y :=
    eq_collocationStages_of_sol hSol hh_pos hy_pos hYstar_pos hYstar_eq
  let Ustar : Fin (M + 1) → EuclideanSpace ℝ (Fin N) :=
    fun m ↦ vecLog (collocationStages hSol h y m)
  have hUstar_eq : Ustar = Wstar := by
    ext m i
    simp [Ustar, ← hYstar_colloc, Ystar]
  have hUstar_mem : Ustar ∈ B_y := hUstar_eq ▸ hWstar_mem
  have hUstar_fp : T_y Ustar = Ustar := by
    rw [hUstar_eq]
    exact hWstar_fp.eq
  let U : ℕ → Fin (M + 1) → EuclideanSpace ℝ (Fin N) :=
    fun k m ↦ vecLog (spidecStage f τ h k y m)
  have hu₀_S₁ : u₀ ∈ S₁ := by
    apply hS₁_sub y hyK
    exact Metric.mem_closedBall_self zero_le_one
  have hU0_mem : U 0 ∈ B_y := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun m ↦ ?_
    rw [Pi.sub_apply]
    change ‖vecLog (spidecStage f τ h 0 y m) - u₀‖ ≤ 1
    rw [spidecStage_zero_vecLog_apply h hy_pos m, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hh_pos.le (hτ.mem_Icc m).1)]
    have hτm_le1 : τ m ≤ 1 := (hτ.mem_Icc m).2
    calc
      h * τ m * ‖logVectorField f u₀‖ ≤ h * 1 * M_G :=
        mul_le_mul (mul_le_mul_of_nonneg_left hτm_le1 hh_pos.le) (hM_le u₀ hu₀_S₁)
          (norm_nonneg _) (mul_nonneg hh_pos.le zero_le_one)
      _ ≤ h * C_Q * M_G :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCQ_ge1 hh_pos.le) hM_nonneg
      _ ≤ 1 / 2 := hh_M
      _ ≤ 1 := by norm_num
  have hU_mem : ∀ k : ℕ, U k ∈ B_y := by
    intro k
    induction k with
    | zero => exact hU0_mem
    | succ k ih =>
      have hsucc : U (k + 1) = T_y (U k) := spidecStage_vecLog_eq_stageMap h k hy_pos
      rw [hsucc]
      exact hmaps ih
  have hUstar_stage_bound : ∀ j : Fin (M + 1), ‖Ustar j - u₀‖ ≤ h * C_Q * M_G := fun j ↦ by
    have hsub : ‖Ustar - fun _ ↦ u₀‖ ≤ h * C_Q * M_G := by
      rw [← hUstar_fp]
      exact norm_stageMap_sub_center_le hM_nonneg hM_le hh_pos.le u₀ (hB_mem_S₁ Ustar hUstar_mem)
    exact (norm_le_pi_norm (Ustar - fun _ ↦ u₀) j).trans hsub
  have hU0_err : ‖U 0 - Ustar‖ ≤ C_Q ^ 2 * (L : ℝ) * M_G * h ^ 2 := by
    have hrhs : 0 ≤ C_Q ^ 2 * (L : ℝ) * M_G * h ^ 2 := by positivity
    refine (pi_norm_le_iff_of_nonneg hrhs).2 fun m ↦ ?_
    rw [Pi.sub_apply]
    have hU0m : U 0 m = u₀ + h • ∑ j : Fin (M + 1), quadMatrix τ m j • logVectorField f u₀ := by
      change vecLog (spidecStage f τ h 0 y m) = _
      rw [spidecStage_zero_vecLog_apply h hy_pos m, ← Finset.sum_smul,
        sum_quadMatrix_eq_node hτ.injective m, smul_smul]
    have hUstarm : Ustar m =
        u₀ + h • ∑ j : Fin (M + 1), quadMatrix τ m j • logVectorField f (Ustar j) := by
      have hm := congrFun hUstar_fp m
      change (ButcherTableau.collocation τ).stageMap (logVectorField f) h u₀ Ustar m =
        Ustar m at hm
      rw [ButcherTableau.stageMap_apply] at hm
      simpa [quadMatrix_def] using hm.symm
    have hdiff : U 0 m - Ustar m =
        h • ∑ j : Fin (M + 1), quadMatrix τ m j •
          (logVectorField f u₀ - logVectorField f (Ustar j)) := by
      rw [hU0m, hUstarm, add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
      simp_rw [← smul_sub]
    rw [hdiff, norm_smul, Real.norm_of_nonneg hh_pos.le]
    calc
      h * ‖∑ j : Fin (M + 1), quadMatrix τ m j •
            (logVectorField f u₀ - logVectorField f (Ustar j))‖
          ≤ h * ∑ j : Fin (M + 1), ‖quadMatrix τ m j •
                (logVectorField f u₀ - logVectorField f (Ustar j))‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) hh_pos.le
      _ = h * ∑ j : Fin (M + 1), |quadMatrix τ m j| *
            ‖logVectorField f u₀ - logVectorField f (Ustar j)‖ := by
            simp [norm_smul]
      _ ≤ h * ∑ j : Fin (M + 1), |quadMatrix τ m j| * ((L : ℝ) * (h * C_Q * M_G)) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hh_pos.le
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hdist := hLip.dist_le_mul u₀ hu₀_S₁ (Ustar j) (hB_mem_S₁ Ustar hUstar_mem j)
            rw [dist_eq_norm, dist_eq_norm] at hdist
            exact hdist.trans (mul_le_mul_of_nonneg_left
              (norm_sub_rev u₀ (Ustar j) ▸ hUstar_stage_bound j) L.coe_nonneg)
      _ = h * (∑ j : Fin (M + 1), |quadMatrix τ m j|) * ((L : ℝ) * (h * C_Q * M_G)) := by
            rw [← Finset.sum_mul]
            ring
      _ ≤ h * C_Q * ((L : ℝ) * (h * C_Q * M_G)) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (sum_abs_quadMatrix_le_quadRowNorm τ m) hh_pos.le) ?_
            positivity
      _ = C_Q ^ 2 * (L : ℝ) * M_G * h ^ 2 := by ring
  have hUk_err : ∀ k : ℕ, ‖U k - Ustar‖ ≤ C_Q ^ (k + 2) * (L : ℝ) ^ (k + 1) * M_G * h ^ (k + 2) :=
    fun k ↦ by
      induction k with
      | zero => simpa using hU0_err
      | succ k ih =>
        have hsucc : U (k + 1) = T_y (U k) := spidecStage_vecLog_eq_stageMap h k hy_pos
        calc
          ‖U (k + 1) - Ustar‖ = ‖T_y (U k) - T_y Ustar‖ := by rw [hsucc, hUstar_fp]
          _ ≤ (h * C_Q * (L : ℝ)) * ‖U k - Ustar‖ :=
              norm_stageMap_sub_stageMap_le hLip hh_pos.le u₀ (hB_mem_S₁ (U k) (hU_mem k))
                (hB_mem_S₁ Ustar hUstar_mem)
          _ ≤ (h * C_Q * (L : ℝ)) * (C_Q ^ (k + 2) * (L : ℝ) ^ (k + 1) * M_G * h ^ (k + 2)) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
          _ = C_Q ^ (k + 1 + 2) * (L : ℝ) ^ (k + 1 + 1) * M_G * h ^ (k + 1 + 2) := by
              ring
  calc
    logMetric (spidecStep f τ h Nk y) (collocationMap hSol h y)
        = ‖U Nk (Fin.last M) - Ustar (Fin.last M)‖ := by
          rw [logMetric_def, spidecStep_def, collocationMap_def]
    _ ≤ ‖U Nk - Ustar‖ := norm_le_pi_norm (U Nk - Ustar) (Fin.last M)
    _ ≤ C_err * h ^ (Nk + 2) := hUk_err Nk
    _ ≤ (C_err + 1) * h ^ (Nk + 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hh_pos.le _)

/-- Sharp compact and local-in-`h` repair of `\label{thm:NkContract}`: on any compact subset
`K ⊆ strictPosOrthant N` and for any `Nk : ℕ` (generalizing `N_k ≤ M` without requiring
`\label{thm:Consistency}`), there exist `h₀ > 0` and `C > 0` such that
`d(Φ^{h,N_k}(y), Φ^{h,N_k}(z)) ≤ d(y, z) + C h^{N_k+2}` for all `h ∈ (0, h₀]` and `y, z ∈ K`. -/
theorem spidecStep_nkContract_on_compact {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (hτ : IsSPIDeCNodes τ) (hSol : HasGlobalCollocationSolvability f τ) {ν : ℝ}
    (hdiss : IsLogDissipative f ν) (hν : ν ≤ 0)
    (hStab : (ButcherTableau.collocation τ).IsAlgebraicallyStable)
    (hf : ContDiffOn ℝ 1 f (strictPosOrthant N)) {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hK_sub : K ⊆ strictPosOrthant N) (Nk : ℕ) :
    ∃ h₀ > 0, ∃ C > 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ y ∈ K, ∀ z ∈ K,
      logMetric (spidecStep f τ h Nk y) (spidecStep f τ h Nk z) ≤
        logMetric y z + C * h ^ (Nk + 2) := by
  obtain ⟨h₀, hh₀, C₁, hC₁, hstage⟩ :=
    logMetric_spidecStep_collocationMap_le_on_compact hτ hSol hf hK hK_sub Nk
  refine ⟨h₀, hh₀, 2 * C₁, by positivity, fun h hh y hy z hz ↦ ?_⟩
  have h1 := hstage h hh y hy
  have h2 := collocationMap_logMetric_le hτ hSol hdiss hν hStab hh.1 (hK_sub hy) (hK_sub hz)
  have h3 : logMetric (collocationMap hSol h z) (spidecStep f τ h Nk z) ≤ C₁ * h ^ (Nk + 2) := by
    rw [logMetric_comm]
    exact hstage h hh z hz
  calc
    logMetric (spidecStep f τ h Nk y) (spidecStep f τ h Nk z)
        ≤ logMetric (spidecStep f τ h Nk y) (collocationMap hSol h z) +
          logMetric (collocationMap hSol h z) (spidecStep f τ h Nk z) :=
          logMetric_triangle _ _ _
    _ ≤ (logMetric (spidecStep f τ h Nk y) (collocationMap hSol h y) +
          logMetric (collocationMap hSol h y) (collocationMap hSol h z)) +
          logMetric (collocationMap hSol h z) (spidecStep f τ h Nk z) :=
          add_le_add (logMetric_triangle _ _ _) le_rfl
    _ ≤ (C₁ * h ^ (Nk + 2) + logMetric y z) + C₁ * h ^ (Nk + 2) :=
          add_le_add (add_le_add h1 h2) h3
    _ = logMetric y z + 2 * C₁ * h ^ (Nk + 2) := by ring

/-- Pointwise local-in-`h` repair of `\label{thm:NkContract}`: for any fixed
`y, z ∈ strictPosOrthant N` and any `Nk : ℕ`, there exist `h₀ > 0` and `C > 0` such that
`d(Φ^{h,N_k}(y), Φ^{h,N_k}(z)) ≤ d(y, z) + C h^{N_k+2}` for all `h ∈ (0, h₀]`. -/
theorem spidecStep_nkContract {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {τ : Fin (M + 1) → ℝ}
    (hτ : IsSPIDeCNodes τ) (hSol : HasGlobalCollocationSolvability f τ) {ν : ℝ}
    (hdiss : IsLogDissipative f ν) (hν : ν ≤ 0)
    (hStab : (ButcherTableau.collocation τ).IsAlgebraicallyStable)
    (hf : ContDiffOn ℝ 1 f (strictPosOrthant N)) {y z : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ strictPosOrthant N) (hz : z ∈ strictPosOrthant N) (Nk : ℕ) :
    ∃ h₀ > 0, ∃ C > 0, ∀ h ∈ Set.Ioc 0 h₀,
      logMetric (spidecStep f τ h Nk y) (spidecStep f τ h Nk z) ≤
        logMetric y z + C * h ^ (Nk + 2) := by
  let K : Set (EuclideanSpace ℝ (Fin N)) := {y, z}
  have hK : IsCompact K := (Set.Finite.insert y (Set.finite_singleton z)).isCompact
  have hK_sub : K ⊆ strictPosOrthant N := by
    intro w hw
    rcases hw with rfl | rfl
    · exact hy
    · exact hz
  obtain ⟨h₀, hh₀, C, hC, hbound⟩ :=
    spidecStep_nkContract_on_compact hτ hSol hdiss hν hStab hf hK hK_sub Nk
  exact ⟨h₀, hh₀, C, hC, fun h hh ↦ hbound h hh y (Set.mem_insert _ _) z
    (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

/-- Specialization of `spidecStep_nkContract_on_compact` to right Legendre--Gauss--Radau nodes
`Quadrature.radauRightUnitNodes M`. -/
theorem spidecStep_radauRight_nkContract_on_compact {N M : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hSol : HasGlobalCollocationSolvability f (Quadrature.radauRightUnitNodes M)) {ν : ℝ}
    (hdiss : IsLogDissipative f ν) (hν : ν ≤ 0)
    (hf : ContDiffOn ℝ 1 f (strictPosOrthant N)) {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hK_sub : K ⊆ strictPosOrthant N) (Nk : ℕ) :
    ∃ h₀ > 0, ∃ C > 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ y ∈ K, ∀ z ∈ K,
      logMetric (spidecStep f (Quadrature.radauRightUnitNodes M) h Nk y)
        (spidecStep f (Quadrature.radauRightUnitNodes M) h Nk z) ≤
        logMetric y z + C * h ^ (Nk + 2) :=
  spidecStep_nkContract_on_compact (isSPIDeCNodes_radauRightUnitNodes M) hSol hdiss hν
    (by rw [← ButcherTableau.radauCollocation_def]
        exact ButcherTableau.radauCollocation_isAlgebraicallyStable M)
    hf hK hK_sub Nk

/-! ### 3. Joint Non-Vacuity Witness on 2D Two-Stage Radau IIA -/

/-- Non-diagonal 2D positive ODE vector field
`f(y) = (y_0 (-log y_0 + (1/2) log y_1), y_1 (-(1/2) log y_0 - log y_1))`,
corresponding in log coordinates to the strictly dissipative linear skew-coupled system
`G(u) = (-u_0 + (1/2) u_1, -(1/2) u_0 - u_1)`. -/
noncomputable def coupledSkewLogField (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![y 0 * (-Real.log (y 0) + (1 / 2 : ℝ) * Real.log (y 1)),
    y 1 * (-(1 / 2 : ℝ) * Real.log (y 0) - Real.log (y 1))]

theorem coupledSkewLogField_def (y : EuclideanSpace ℝ (Fin 2)) :
    coupledSkewLogField y =
      WithLp.toLp 2 ![y 0 * (-Real.log (y 0) + (1 / 2 : ℝ) * Real.log (y 1)),
        y 1 * (-(1 / 2 : ℝ) * Real.log (y 0) - Real.log (y 1))] := by rfl

@[simp, grind =]
theorem coupledSkewLogField_apply_zero (y : EuclideanSpace ℝ (Fin 2)) :
    coupledSkewLogField y 0 = y 0 * (-Real.log (y 0) + (1 / 2 : ℝ) * Real.log (y 1)) := by rfl

@[simp, grind =]
theorem coupledSkewLogField_apply_one (y : EuclideanSpace ℝ (Fin 2)) :
    coupledSkewLogField y 1 = y 1 * (-(1 / 2 : ℝ) * Real.log (y 0) - Real.log (y 1)) := by rfl

private noncomputable def coupledSkewLinearMap :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := WithLp.toLp 2 ![-u 0 + (1 / 2 : ℝ) * u 1, -(1 / 2 : ℝ) * u 0 - u 1]
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c u := by
    ext i
    fin_cases i <;> simp <;> ring

private lemma logVectorField_coupledSkewLogField_eq (u : EuclideanSpace ℝ (Fin 2)) :
    logVectorField coupledSkewLogField u = coupledSkewLinearMap u := by
  ext i
  fin_cases i
  · simp [logVectorField_apply, coupledSkewLinearMap, Real.log_exp,
      mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]
  · simp [logVectorField_apply, coupledSkewLinearMap, Real.log_exp,
      mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]

private lemma inner_coupledSkewLinearMap_self (u : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (coupledSkewLinearMap u) u = -(‖u‖ ^ 2) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [coupledSkewLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  change u.ofLp 0 * (-u.ofLp 0 + 1 / 2 * u.ofLp 1) +
      u.ofLp 1 * (-(1 / 2) * u.ofLp 0 - u.ofLp 1) =
    -(u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2)
  ring

/-- `coupledSkewLogField` is strictly logarithmically dissipative with constant `ν = -1 < 0`. -/
theorem isStrictlyLogDissipative_coupledSkewLogField :
    IsStrictlyLogDissipative coupledSkewLogField (-1) := by
  refine isStrictlyLogDissipative_iff.mpr ⟨by norm_num, isLogDissipative_iff.mpr fun u v ↦ ?_⟩
  rw [logVectorField_coupledSkewLogField_eq, logVectorField_coupledSkewLogField_eq,
    ← coupledSkewLinearMap.map_sub, inner_coupledSkewLinearMap_self]
  linarith

/-- `coupledSkewLogField` is logarithmically dissipative with constant `ν = -1`. -/
theorem isLogDissipative_coupledSkewLogField : IsLogDissipative coupledSkewLogField (-1) :=
  (isStrictlyLogDissipative_iff.mp isStrictlyLogDissipative_coupledSkewLogField).2

/-- `logVectorField coupledSkewLogField` is smooth (`C^∞`) on `ℝ^2`. -/
theorem contDiff_logVectorField_coupledSkewLogField :
    ContDiff ℝ ⊤ (logVectorField coupledSkewLogField) := by
  have heq : logVectorField coupledSkewLogField =
      coupledSkewLinearMap.toContinuousLinearMap := by
    ext u i
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
      (logVectorField_coupledSkewLogField_eq u)
  rw [heq]
  exact coupledSkewLinearMap.toContinuousLinearMap.contDiff

/-- `coupledSkewLogField` is `C^1` (in fact `C^∞`) on `strictPosOrthant 2`. -/
theorem contDiffOn_coupledSkewLogField :
    ContDiffOn ℝ 1 coupledSkewLogField (strictPosOrthant 2) := by
  intro y hy
  have hy0 : y 0 ≠ 0 := (mem_strictPosOrthant_iff.mp hy 0).ne'
  have hy1 : y 1 ≠ 0 := (mem_strictPosOrthant_iff.mp hy 1).ne'
  have hp0 : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) y :=
    contDiffAt_piLp_apply 2
  have hp1 : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) y :=
    contDiffAt_piLp_apply 2
  have hl0 : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.log (z 0)) y :=
    hp0.log hy0
  have hl1 : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.log (z 1)) y :=
    hp1.log hy1
  have hc0 : ContDiffAt ℝ 1
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        z 0 * (-Real.log (z 0) + (1 / 2 : ℝ) * Real.log (z 1))) y :=
    hp0.mul (hl0.neg.add (contDiffAt_const.mul hl1))
  have hc1 : ContDiffAt ℝ 1
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        z 1 * (-(1 / 2 : ℝ) * Real.log (z 0) - Real.log (z 1))) y :=
    hp1.mul ((contDiffAt_const.mul hl0).sub hl1)
  have heq : coupledSkewLogField = fun z : EuclideanSpace ℝ (Fin 2) ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i : Fin 2 ↦
        if i = 0 then z 0 * (-Real.log (z 0) + (1 / 2 : ℝ) * Real.log (z 1))
        else z 1 * (-(1 / 2 : ℝ) * Real.log (z 0) - Real.log (z 1)) := by
    ext z i
    fin_cases i <;> simp
  rw [heq]
  have hpi : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ fun i : Fin 2 ↦
      if i = 0 then z 0 * (-Real.log (z 0) + (1 / 2 : ℝ) * Real.log (z 1))
      else z 1 * (-(1 / 2 : ℝ) * Real.log (z 0) - Real.log (z 1))) y := by
    refine contDiffAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · simpa using hc0
    · simpa using hc1
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp y hpi).contDiffWithinAt

/-- `strictPosOrthant 2` is forward invariant under `coupledSkewLogField` for every `T : ℝ`. -/
theorem isPositiveInvariant_coupledSkewLogField (T : ℝ) :
    IsPositiveInvariant coupledSkewLogField T := by
  have hdiss0 : IsLogDissipative coupledSkewLogField 0 :=
    (isLogDissipative_def _ _).mpr
      (((isLogDissipative_def _ _).mp isLogDissipative_coupledSkewLogField).mono_const
        (by norm_num))
  exact isPositiveInvariant_of_isLogDissipative_of_apply_one_eq_zero hdiss0
    (by ext i; fin_cases i <;> simp) T

/-- `coupledSkewLogField` satisfies global collocation solvability at the 2-stage Radau IIA nodes
`Quadrature.radauRightUnitNodes 1`. -/
theorem hasGlobalCollocationSolvability_coupledSkewLogField :
    HasGlobalCollocationSolvability coupledSkewLogField (Quadrature.radauRightUnitNodes 1) := by
  rw [hasGlobalCollocationSolvability_def]
  intro h hh y hy
  let τ := Quadrature.radauRightUnitNodes 1
  let Lh : (Fin 2 → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun W m ↦ W m - h • ∑ j : Fin 2, quadMatrix τ m j • coupledSkewLinearMap (W j)
      map_add' := fun W₁ W₂ ↦ by
        ext m i
        simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
        abel
      map_smul' := fun c W ↦ by
        ext m i
        simp only [Pi.smul_apply, RingHom.id_apply, map_smul, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, Fin.sum_univ_two, PiLp.add_apply]
        ring }
  have hQ_eq : quadMatrix τ = Matrix.of ![![(5 / 12 : ℝ), -1 / 12], ![3 / 4, 1 / 4]] := by
    rw [quadMatrix_def, ← ButcherTableau.radauCollocation_def,
      ButcherTableau.radauCollocation_one_eq]
  have hLh_inj : Function.Injective Lh := by
    rw [injective_iff_map_eq_zero]
    intro W hW
    have hWm : ∀ m : Fin 2, W m =
        h • ∑ j : Fin 2, quadMatrix τ m j • coupledSkewLinearMap (W j) := fun m ↦
      sub_eq_zero.mp (congrFun hW m)
    let w₀ : EuclideanSpace ℝ (Fin 2) := W 0
    let w₁ : EuclideanSpace ℝ (Fin 2) := W 1
    let k₀ : EuclideanSpace ℝ (Fin 2) := coupledSkewLinearMap w₀
    let k₁ : EuclideanSpace ℝ (Fin 2) := coupledSkewLinearMap w₁
    have hw₀ : w₀ = h • ((5 / 12 : ℝ) • k₀ + (-1 / 12 : ℝ) • k₁) := by
      have h0 := hWm 0
      rw [Fin.sum_univ_two, hQ_eq] at h0
      exact h0
    have hw₁ : w₁ = h • ((3 / 4 : ℝ) • k₀ + (1 / 4 : ℝ) • k₁) := by
      have h1 := hWm 1
      rw [Fin.sum_univ_two, hQ_eq] at h1
      exact h1
    have hinner_lhs : 9 * inner ℝ w₀ k₀ + inner ℝ w₁ k₁ = -(9 * ‖w₀‖ ^ 2 + ‖w₁‖ ^ 2) := by
      have h0 : inner ℝ w₀ k₀ = -(‖w₀‖ ^ 2) := by
        rw [real_inner_comm]
        exact inner_coupledSkewLinearMap_self w₀
      have h1 : inner ℝ w₁ k₁ = -(‖w₁‖ ^ 2) := by
        rw [real_inner_comm]
        exact inner_coupledSkewLinearMap_self w₁
      rw [h0, h1]
      ring
    have hinner_rhs : 9 * inner ℝ w₀ k₀ + inner ℝ w₁ k₁ =
        h * ((15 / 4 : ℝ) * ‖k₀‖ ^ 2 + (1 / 4 : ℝ) * ‖k₁‖ ^ 2) := by
      rw [hw₀, hw₁, inner_smul_left, inner_smul_left, inner_add_left, inner_add_left,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm k₁ k₀]
      simp only [starRingEnd_apply, star_trivial]
      ring
    have hrhs_nonneg : 0 ≤ h * ((15 / 4 : ℝ) * ‖k₀‖ ^ 2 + (1 / 4 : ℝ) * ‖k₁‖ ^ 2) := by
      positivity
    have hnorms0 : 9 * ‖w₀‖ ^ 2 + ‖w₁‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖w₀‖, sq_nonneg ‖w₁‖]
    have hw₀_eq : w₀ = 0 := by
      have h0 : ‖w₀‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w₀‖, sq_nonneg ‖w₁‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hw₁_eq : w₁ = 0 := by
      have h1 : ‖w₁‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w₀‖, sq_nonneg ‖w₁‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
    ext m i
    fin_cases m
    · change W 0 i = (0 : Fin 2 → EuclideanSpace ℝ (Fin 2)) 0 i
      change W 0 = 0 at hw₀_eq
      rw [hw₀_eq]; rfl
    · change W 1 i = (0 : Fin 2 → EuclideanSpace ℝ (Fin 2)) 1 i
      change W 1 = 0 at hw₁_eq
      rw [hw₁_eq]; rfl
  have hLh_bij : Function.Bijective Lh :=
    ⟨hLh_inj, LinearMap.injective_iff_surjective.mp hLh_inj⟩
  obtain ⟨W, hW_eq, hW_uniq⟩ := hLh_bij.existsUnique (fun _ : Fin 2 ↦ vecLog y)
  let Y₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun m ↦ vecExp (W m)
  have hY₀_pos : IsPositiveStageFamily Y₀ :=
    isPositiveStageFamily_iff.mpr fun m ↦ vecExp_mem_strictPosOrthant (W m)
  refine ⟨Y₀, ⟨hY₀_pos, ?_⟩, ?_⟩
  · rw [decHighOp_eq_zero_iff_log_collocation coupledSkewLogField τ h hy hY₀_pos]
    intro m i
    have hm := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (congrFun hW_eq m)
    have hm' : W m i = vecLog y i +
        h * ∑ j : Fin 2, quadMatrix τ m j * growthRate coupledSkewLogField (Y₀ j) i := by
      dsimp [Lh] at hm
      have hWmi : W m i - (h • ∑ j : Fin 2,
          quadMatrix τ m j • coupledSkewLinearMap (W j)) i = vecLog y i := hm
      have hsum_eq : (h • ∑ j : Fin 2, quadMatrix τ m j • coupledSkewLinearMap (W j)) i =
          h * ∑ j : Fin 2, quadMatrix τ m j * growthRate coupledSkewLogField (Y₀ j) i := by
        simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← logVectorField_coupledSkewLogField_eq (W j),
          ← logVectorField_vecLog coupledSkewLogField (isPositiveStageFamily_iff.mp hY₀_pos j) i,
          vecLog_vecExp]
      linarith
    simpa [Y₀, vecLog_vecExp] using hm'
  · rintro Y ⟨hY_pos, hY_eq⟩
    have hlog :=
      (decHighOp_eq_zero_iff_log_collocation coupledSkewLogField τ h hy hY_pos).mp hY_eq
    let W' : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun m ↦ vecLog (Y m)
    have hW'_eq : Lh W' = fun _ ↦ vecLog y := by
      ext m i
      have hmi := hlog m i
      have hsum_eq : (h • ∑ j : Fin 2, quadMatrix τ m j • coupledSkewLinearMap (W' j)) i =
          h * ∑ j : Fin 2, quadMatrix τ m j * growthRate coupledSkewLogField (Y j) i := by
        simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← logVectorField_coupledSkewLogField_eq (W' j),
          logVectorField_vecLog coupledSkewLogField (isPositiveStageFamily_iff.mp hY_pos j) i]
      dsimp [Lh]
      change (W' m - h • ∑ j : Fin 2, quadMatrix τ m j • coupledSkewLinearMap (W' j)) i =
        vecLog y i
      rw [PiLp.sub_apply, hsum_eq]
      change vecLog (Y m) i -
          h * ∑ j : Fin 2, quadMatrix τ m j * growthRate coupledSkewLogField (Y j) i =
        vecLog y i
      rw [vecLog_apply, vecLog_apply, hmi]
      ring
    have hWW' : W' = W := hW_uniq W' hW'_eq
    ext m i
    have hm := congrArg (fun U : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ U m) hWW'
    have hexp := congrArg vecExp hm
    rw [vecExp_vecLog (isPositiveStageFamily_iff.mp hY_pos m)] at hexp
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hexp

/-- Joint non-vacuity witness on `N = 2`, 2-stage Radau IIA (`M = 1`,
`τ = Quadrature.radauRightUnitNodes 1`, `ν = -1 < 0`): all theorem hypotheses hold jointly on
`coupledSkewLogField` (`IsSPIDeCNodes`, algebraic stability, `IsStrictlyLogDissipative (-1)`,
`ContDiff` regularity, `IsPositiveInvariant` for all `T`, and `HasGlobalCollocationSolvability`),
together with explicit `y ≠ z` in a compact set `K ⊆ strictPosOrthant 2` witnessing strict
collocation contractivity and the repaired `N_k`-sweep estimate for all `N_k : ℕ`. -/
theorem exists_joint_radau_collocation_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (hSol : HasGlobalCollocationSolvability f (Quadrature.radauRightUnitNodes 1))
      (ν : ℝ) (K : Set (EuclideanSpace ℝ (Fin 2)))
      (y z : EuclideanSpace ℝ (Fin 2)),
      IsSPIDeCNodes (Quadrature.radauRightUnitNodes 1) ∧
      (ButcherTableau.collocation (Quadrature.radauRightUnitNodes 1)).IsAlgebraicallyStable ∧
      IsStrictlyLogDissipative f ν ∧
      ContDiff ℝ ⊤ (logVectorField f) ∧
      ContDiffOn ℝ 1 f (strictPosOrthant 2) ∧
      (∀ T : ℝ, IsPositiveInvariant f T) ∧
      IsCompact K ∧ K ⊆ strictPosOrthant 2 ∧
      y ∈ K ∧ z ∈ K ∧ y ≠ z ∧
      (∀ h > 0, logMetric (collocationMap hSol h y) (collocationMap hSol h z) < logMetric y z) ∧
      (∀ Nk : ℕ, ∃ h₀ > 0, ∃ C > 0, ∀ h ∈ Set.Ioc 0 h₀, ∀ a ∈ K, ∀ b ∈ K,
        logMetric (spidecStep f (Quadrature.radauRightUnitNodes 1) h Nk a)
          (spidecStep f (Quadrature.radauRightUnitNodes 1) h Nk b) ≤
          logMetric a b + C * h ^ (Nk + 2)) := by
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 1]
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {y, z}
  have hy : y ∈ strictPosOrthant 2 := mem_strictPosOrthant_iff.mpr fun i ↦ by
    fin_cases i <;> norm_num [y]
  have hz : z ∈ strictPosOrthant 2 := mem_strictPosOrthant_iff.mpr fun i ↦ by
    fin_cases i <;> norm_num [z]
  have hyz : y ≠ z := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [y, z] at h0
  have hK : IsCompact K := (Set.Finite.insert y (Set.finite_singleton z)).isCompact
  have hK_sub : K ⊆ strictPosOrthant 2 := by
    intro w hw
    rcases hw with rfl | rfl
    · exact hy
    · exact hz
  have hStab :
      (ButcherTableau.collocation (Quadrature.radauRightUnitNodes 1)).IsAlgebraicallyStable := by
    rw [← ButcherTableau.radauCollocation_def]
    exact ButcherTableau.radauCollocation_isAlgebraicallyStable 1
  refine ⟨coupledSkewLogField, hasGlobalCollocationSolvability_coupledSkewLogField, -1, K, y, z,
    isSPIDeCNodes_radauRightUnitNodes 1, hStab, isStrictlyLogDissipative_coupledSkewLogField,
    contDiff_logVectorField_coupledSkewLogField, contDiffOn_coupledSkewLogField,
    isPositiveInvariant_coupledSkewLogField, hK, hK_sub, Set.mem_insert _ _,
    Set.mem_insert_of_mem _ (Set.mem_singleton _), hyz, ?_, ?_⟩
  · intro h hh
    exact collocationMap_radauRight_logMetric_lt
      hasGlobalCollocationSolvability_coupledSkewLogField
      isLogDissipative_coupledSkewLogField (by norm_num) hh hy hz hyz
  · intro Nk
    exact spidecStep_radauRight_nkContract_on_compact
      hasGlobalCollocationSolvability_coupledSkewLogField isLogDissipative_coupledSkewLogField
      (by norm_num) contDiffOn_coupledSkewLogField hK hK_sub Nk

end Papers.arxiv_2606_29523
