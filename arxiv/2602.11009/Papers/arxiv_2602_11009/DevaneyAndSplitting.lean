module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Nafia, Aziz El Ghazouani, M'hamed
   El Omari, "Relative Chaos for $C_0$-Semigroups Beyond Topological Notions", arXiv:2602.11009,
   https://arxiv.org/abs/2602.11009v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2602_11009.Defs
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic

import PaperLib.Dynamics.LinearDynamics.Chaos.GodefroyShapiro
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Complex.WeaklyHolomorphic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness

/-!
# Desch--Schappacher--Webb Criterion, Devaney vs. Relative Chaos, and Dichotomy Strictness

This module formalizes the Desch--Schappacher--Webb spectral criterion for Devaney chaos of
$C_0$-semigroups (`thm:DSW`), the implication from Devaney chaos to norm-anchored relative chaos via
irregular vectors and Baire's category theorem (`DERE`), and the strictness of the hierarchy between
relative chaos and Devaney chaos (`ass:split`), together with counterexamples and repairs for the
false statements in Section 5 of `arXiv:2602.11009v1`.

## Main declarations

- `Papers.arxiv_2602_11009.desch_schappacher_webb`: the Desch--Schappacher--Webb criterion
  (`thm:DSW`).
- `Papers.arxiv_2602_11009.hypercyclicVector_liminf_eq_zero`,
  `Papers.arxiv_2602_11009.hypercyclicVector_limsup_eq_top`,
  `Papers.arxiv_2602_11009.isIrregularVector_of_hypercyclicVector`,
  `Papers.arxiv_2602_11009.exists_irregularVector_of_hypercyclic`,
  `Papers.arxiv_2602_11009.isRelativelyChaoticTrajectory_of_irregularVector`,
  `Papers.arxiv_2602_11009.isRelativelyChaoticTrajectory_of_sub_irregularVector`,
  `Papers.arxiv_2602_11009.dense_hypercyclicVectors_of_isHypercyclicSemigroup`,
  `Papers.arxiv_2602_11009.isRelativelyChaoticSemigroup_of_devaneyChaotic`: irregular vectors,
  Baire category density of hypercyclic vectors, and Devaney chaos implying relative chaos
  (`lem:hc_liminf`, `lem:hc_limsup`, `prop:irregular`, `lem:irregular_relative`,
  `thm:devaney_relative`).
- `Papers.arxiv_2602_11009.tendsto_norm_atTop_of_hasExponentialDichotomy`,
  `Papers.arxiv_2602_11009.not_isRelativelyChaoticTrajectory_of_hasExponentialDichotomy`,
  `Papers.arxiv_2602_11009.not_isRelativelyChaoticSemigroup_of_hasExponentialDichotomy`,
  `Papers.arxiv_2602_11009.not_isHypercyclicSemigroup_of_hasExponentialDichotomy`,
  `Papers.arxiv_2602_11009.periodicPoints_eq_zero_of_hasExponentialDichotomy`,
  `Papers.arxiv_2602_11009.not_isDevaneyChaoticSemigroup_of_hasExponentialDichotomy`,
  `Papers.arxiv_2602_11009.exists_relativelyChaotic_not_devaneyChaotic`: exponential dichotomy
  obstructions and strictness witness (`lem:no_hypercyclic`, `lem:no_periodic`, `thm:strictness`).
- `Papers.arxiv_2602_11009.erratum_irregular_relative_nonzero_ref_counterexample`,
  `Papers.arxiv_2602_11009.erratum_exponentialDichotomy_counterexample`,
  `Papers.arxiv_2602_11009.erratum_no_hypercyclic_formula_counterexample`: counterexamples to
  the unrepaired claims in Section 5 (`lem:irregular_relative`, `lem:rel_mixed`, `cor:rel_dense`,
  and the 2D orbit-span claim in `lem:no_hypercyclic`).

## Source correspondence

- `Chaos_relative_Beyond_topolo.tex` (`arXiv:2602.11009v1`):
  - Section 2: `thm:DSW`.
  - Section 5.1 (`DERE`): `lem:hc_liminf`, `lem:hc_limsup`, `prop:irregular`,
    `lem:irregular_relative`, `thm:devaney_relative`.
  - Section 5.2 (`ass:split`): `lem:rel_mixed`, `cor:rel_dense`, `lem:no_hypercyclic`,
    `lem:no_periodic`, `thm:strictness`.
  - See `SplittingCoexistence.lean` for Section 7 (`DRCSUC`).

## Formalization Notes

1. In `lem:irregular_relative` (`arXiv:2602.11009v1`, Section 5.1), an irregular vector `x` has
   trajectory chaotic relative to `0`, not relative to an arbitrary nonzero reference trajectory
   `uRef` (unless `x - uRef` is irregular). In `thm:devaney_relative`, hypercyclicity of a
   $C_0$-semigroup uses continuous-time orbits and Baire's category theorem together with
   translation by `-uRef`.
2. In Section 5.2 (`ass:split`), under `HasExponentialDichotomy`, every mixed state `xs + xu`
   with `xu ≠ 0` satisfies `‖T(t)(xs + xu)‖ ≥ ‖T(t) xu‖ - ‖T(t) xs‖ → +∞`, so
   `liminf_{t → ∞} ‖T(t)(xs + xu)‖ = +∞ ≠ 0`. Hence `lem:rel_mixed` and `cor:rel_dense` are
   false as stated (no trajectory under `HasExponentialDichotomy` is relatively chaotic). In the
   proof of `lem:no_hypercyclic`, the formula `T(t) x_s = e^{-ω_s t} x_s` confining orbits to a
   2D manifold is also false on `ℓ¹(ℕ, ℂ)` with `S_s(t) = e^{-2t} exp(t B)`. Nonetheless,
   `thm:strictness` holds via `S(t)(z, y) = (e^{-t} z, exp(2 t B) y)` on `ℂ × ℓ¹(ℕ, ℂ)`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2602_11009

open TauCeti.Semigroups

/-! ### Section 2: Desch--Schappacher--Webb Criterion (`thm:DSW`) -/

section DeschSchappacherWebb

private lemma realOperator_eq_exp_smul_of_eigenvec {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {x : X} (hx : x ∈ (S.complexGenerator hS).domain) {z : ℂ}
    (hAx : S.complexGenerator hS ⟨x, hx⟩ = z • x) :
    ∀ t : ℝ, 0 ≤ t → S.realOperator t x = Complex.exp (z * (t : ℂ)) • x := by
  let L : ℂ →L[ℂ] X := (ContinuousLinearMap.id ℂ ℂ).smulRight x
  let u : ℝ → X := fun t ↦ Complex.exp (z * (t : ℂ)) • x
  have hderiv : ∀ t : ℝ, HasDerivAt u ((Complex.exp (z * (t : ℂ)) * z) • x) t := by
    intro t
    have htℂ : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have hzt : HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) z t := by simpa using htℂ.const_mul z
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)))
        (Complex.exp (z * (t : ℂ)) * z) t := hzt.cexp
    have hL : HasFDerivAt (L.restrictScalars ℝ) (L.restrictScalars ℝ)
        (Complex.exp (z * (t : ℂ))) := (L.restrictScalars ℝ).hasFDerivAt
    exact hL.comp_hasDerivAt t hexp
  have hclass : IsClassicalSolution S.generator x u := by
    rw [isClassicalSolution_iff]
    refine ⟨by simp [u], fun t ↦ (Complex.exp (z * (t : ℂ)) * z) • x,
      (by fun_prop : Continuous fun t : ℝ ↦
        (Complex.exp (z * (t : ℂ)) * z) • x).continuousOn,
      fun t _ ↦ ?_⟩
    have hxℂ : x ∈ S.complexDomain hS := by rwa [← S.complexGenerator_domain hS]
    have hutℂ : u t ∈ (S.complexGenerator hS).domain := by
      rw [S.complexGenerator_domain hS]
      exact (S.complexDomain hS).smul_mem _ hxℂ
    have hut : u t ∈ S.generator.domain := by
      rw [S.generator_domain, ← S.mem_complexDomain_iff hS, ← S.complexGenerator_domain hS]
      exact hutℂ
    refine ⟨hut, (hderiv t).hasDerivWithinAt, ?_⟩
    rw [← S.complexGenerator_apply hS ⟨u t, hutℂ⟩]
    have hsub : (⟨u t, hutℂ⟩ : (S.complexGenerator hS).domain) =
        Complex.exp (z * (t : ℂ)) • ⟨x, hx⟩ := rfl
    rw [hsub, (S.complexGenerator hS).map_smul, hAx, smul_smul]
  intro t ht
  exact (hclass.eq_realOperator ht).symm

private lemma dense_span_image_of_frequently_mem {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {f : ℂ → X} (hf_holo : ∀ ℓ : StrongDual ℂ X, DifferentiableOn ℂ (fun z ↦ ℓ (f z)) U)
    (hf_total : Dense (Submodule.span ℂ (f '' U) : Set X))
    {V : Set ℂ} {w : ℂ} (hwU : w ∈ U) (hw_freq : ∃ᶠ z in nhdsWithin w {w}ᶜ, z ∈ V) :
    Dense (Submodule.span ℂ (f '' V) : Set X) := by
  let S : Submodule ℂ X := Submodule.span ℂ (f '' V)
  let Sc : Submodule ℂ X := S.topologicalClosure
  have hSc_closed : IsClosed (Sc : Set X) := S.isClosed_topologicalClosure
  rw [Dense]
  intro y
  by_contra hy
  have hmk_ne : Sc.mkQL y ≠ 0 := fun h0 ↦ hy ((Submodule.Quotient.mk_eq_zero Sc).mp h0)
  obtain ⟨ψ, _, hψ_eq⟩ := exists_dual_vector ℂ (Sc.mkQL y) (norm_ne_zero_iff.mpr hmk_ne)
  let ℓ : StrongDual ℂ X := ψ.comp Sc.mkQL
  have hℓ_y : ℓ y ≠ 0 := by
    change ψ (Sc.mkQL y) ≠ 0
    rw [hψ_eq]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hmk_ne)
  have hℓ_V : ∀ z ∈ V, ℓ (f z) = 0 := fun z hz ↦ by
    have hmem : f z ∈ Sc := S.le_topologicalClosure (Submodule.subset_span ⟨z, hz, rfl⟩)
    simp [ℓ, (Submodule.Quotient.mk_eq_zero Sc).mpr hmem]
  have h_ana : AnalyticOnNhd ℂ (fun z ↦ ℓ (f z)) U :=
    (hf_holo ℓ).analyticOnNhd hU_open
  have h_freq0 : ∃ᶠ z in nhdsWithin w {w}ᶜ, ℓ (f z) = 0 :=
    hw_freq.mono fun z hz ↦ hℓ_V z hz
  have h_eq0 : EqOn (fun z ↦ ℓ (f z)) 0 U :=
    h_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_conn hwU h_freq0
  have hℓ_spanU : ∀ u ∈ Submodule.span ℂ (f '' U), ℓ u = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨z, hzU, rfl⟩ := h
      exact h_eq0 hzU
    | zero => exact map_zero ℓ
    | add _ _ _ _ hx hz => rw [map_add, hx, hz, add_zero]
    | smul c _ _ hx => rw [map_smul, hx, smul_zero]
  have hℓ_zero : ℓ = 0 := by
    ext u
    have hcl := (isClosed_singleton.preimage ℓ.continuous).closure_subset_iff.mpr hℓ_spanU
    rw [hf_total.closure_eq] at hcl
    exact hcl (Set.mem_univ u)
  exact hℓ_y (by simp [hℓ_zero])

private lemma frequently_mem_of_isOpen {W : Set ℂ} (hW_open : IsOpen W) {w : ℂ} (hw : w ∈ W) :
    ∃ᶠ z in nhdsWithin w {w}ᶜ, z ∈ W := by
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.mp hU
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.mp hW_open w hw
  let r : ℝ := min ε δ / 2
  have hr_pos : 0 < r := half_pos (lt_min hε hδ)
  have hr_lt : r < min ε δ := half_lt_self (lt_min hε hδ)
  let z : ℂ := w + (r : ℂ)
  have hz_ne : z ≠ w := by
    intro h
    have : (r : ℂ) = 0 := by simpa [z] using sub_eq_zero.mpr h
    exact hr_pos.ne' (Complex.ofReal_eq_zero.mp this)
  have hz_dist : dist z w = r := by
    simp [z, dist_eq_norm, Real.norm_of_nonneg hr_pos.le]
  exact ⟨z, hεU ⟨by rw [Metric.mem_ball, hz_dist]; exact hr_lt.trans_le (min_le_left _ _), hz_ne⟩,
    hδW (by rw [Metric.mem_ball, hz_dist]; exact hr_lt.trans_le (min_le_right _ _))⟩

private lemma dense_periodicPoints_of_dsw {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {z₀ : ℂ} (hz₀U : z₀ ∈ U) (hz₀_re : z₀.re = 0) {f : ℂ → X}
    (hf_eig : ∀ z ∈ U, ∃ hz : f z ∈ (S.complexGenerator hS).domain,
      f z ≠ 0 ∧ S.complexGenerator hS ⟨f z, hz⟩ = z • f z)
    (hf_holo : ∀ ℓ : StrongDual ℂ X, DifferentiableOn ℂ (fun z ↦ ℓ (f z)) U)
    (hf_total : Dense (Submodule.span ℂ (f '' U) : Set X)) :
    Dense (periodicPoints S) := by
  classical
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀U
  let V : Set ℂ := {z : ℂ | z.re = 0 ∧ ∃ q : ℚ, z.im = (q : ℝ)} ∩ Metric.ball z₀ R
  have hz₀_freq : ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, z ∈ V := by
    rw [Filter.frequently_iff]
    intro W hW
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhdsWithin_iff.mp hW
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (show z₀.im < z₀.im + min ε R by
      linarith [lt_min hε hR_pos])
    let z : ℂ := ⟨0, (q : ℝ)⟩
    have hz_ne : z ≠ z₀ := by
      intro h
      have him : z.im = z₀.im := congrArg Complex.im h
      linarith
    have hz_dist : dist z z₀ < min ε R := by
      rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      have hre : (z - z₀).re = 0 := by simp [z, hz₀_re]
      have him : (z - z₀).im = (q : ℝ) - z₀.im := by simp [z]
      rw [hre, him, mul_zero, zero_add, Real.sqrt_mul_self (by linarith)]
      linarith
    exact ⟨z, hεW ⟨Metric.mem_ball.mpr (hz_dist.trans_le (min_le_left _ _)), hz_ne⟩,
      ⟨⟨rfl, q, rfl⟩, Metric.mem_ball.mpr (hz_dist.trans_le (min_le_right _ _))⟩⟩
  have hspan_dense : Dense (Submodule.span ℂ (f '' V) : Set X) :=
    dense_span_image_of_frequently_mem hU_open hU_conn hf_holo hf_total hz₀U hz₀_freq
  refine hspan_dense.mono ?_
  intro x hx
  rw [SetLike.mem_coe, Submodule.mem_span_set] at hx
  obtain ⟨c, hcV, rfl⟩ := hx
  have hper_basis : ∀ v ∈ c.support, ∃ b : ℕ, 0 < b ∧
      S.realOperator (2 * Real.pi * (b : ℝ)) v = v := by
    intro v hv
    obtain ⟨z, ⟨⟨hz_re, q, hz_im⟩, hzR⟩, rfl⟩ := hcV hv
    obtain ⟨hz_dom, _, hz_eig⟩ := hf_eig z (hR_sub hzR)
    refine ⟨q.den, q.pos, ?_⟩
    rw [realOperator_eq_exp_smul_of_eigenvec hS hz_dom hz_eig _ (by positivity)]
    have hz_eq : z = ((q : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp [hz_re, hz_im]
    have hmul : z * ((2 * Real.pi * (q.den : ℝ) : ℝ) : ℂ) =
        ((q.num : ℂ) * (2 * Real.pi * Complex.I)) := by
      rw [hz_eq]
      push_cast
      have hden : ((q : ℂ) * (q.den : ℂ)) = (q.num : ℂ) := by
        exact_mod_cast Rat.mul_den_eq_num q
      calc ((q : ℂ) * Complex.I) * (2 * Real.pi * (q.den : ℂ))
          = ((q : ℂ) * (q.den : ℂ)) * (2 * Real.pi * Complex.I) := by ring
        _ = (q.num : ℂ) * (2 * Real.pi * Complex.I) := by rw [hden]
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I, one_smul]
  choose b hb_pos hb_per using fun v (hv : v ∈ c.support) ↦ hper_basis v hv
  let B : ℕ := ∏ v ∈ c.support.attach, b v.1 v.2
  let t₀ : ℝ := 2 * Real.pi * (B : ℝ)
  have ht₀_pos : 0 < t₀ := by
    have hB_pos : 0 < B := Finset.prod_pos fun v _ ↦ hb_pos v.1 v.2
    positivity
  refine ⟨t₀, ht₀_pos, ?_⟩
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [hS.realOperator_map_smul]
  congr 1
  obtain ⟨k, hk⟩ : ∃ k : ℕ, B = k * b v hv := by
    refine ⟨∏ u ∈ c.support.attach.erase ⟨v, hv⟩, b u.1 u.2, ?_⟩
    dsimp only [B]
    rw [mul_comm, ← Finset.mul_prod_erase c.support.attach (fun u : c.support ↦ b u.1 u.2)
      (Finset.mem_attach c.support ⟨v, hv⟩)]
  have ht₀_eq : t₀ = (k : ℝ) * (2 * Real.pi * (b v hv : ℝ)) := by
    dsimp [t₀]; rw [hk]; push_cast; ring
  rw [ht₀_eq]
  clear hk ht₀_eq B t₀ ht₀_pos
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : 0 ≤ (k : ℝ) * (2 * Real.pi * (b v hv : ℝ)) := by positivity
    have hk2 : 0 ≤ 2 * Real.pi * (b v hv : ℝ) := by positivity
    rw [Nat.cast_succ, add_mul, one_mul, S.realOperator_add_apply _ _ hk1 hk2, hb_per v hv, ih]

private lemma isHypercyclicSemigroup_of_dsw {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {z₀ : ℂ} (hz₀U : z₀ ∈ U) (hz₀_re : z₀.re = 0) {f : ℂ → X}
    (hf_eig : ∀ z ∈ U, ∃ hz : f z ∈ (S.complexGenerator hS).domain,
      f z ≠ 0 ∧ S.complexGenerator hS ⟨f z, hz⟩ = z • f z)
    (hf_holo : ∀ ℓ : StrongDual ℂ X, DifferentiableOn ℂ (fun z ↦ ℓ (f z)) U)
    (hf_total : Dense (Submodule.span ℂ (f '' U) : Set X)) :
    IsHypercyclicSemigroup S := by
  let T : X →L[ℂ] X := S.complexLinearOperator hS 1
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀U
  let U_lt : Set ℂ := U ∩ {z : ℂ | z.re < 0}
  let U_gt : Set ℂ := U ∩ {z : ℂ | 0 < z.re}
  have hU_lt_open : IsOpen U_lt := hU_open.inter (isOpen_Iio.preimage Complex.continuous_re)
  have hU_gt_open : IsOpen U_gt := hU_open.inter (isOpen_Ioi.preimage Complex.continuous_re)
  let z_lt : ℂ := z₀ - ((R / 2 : ℝ) : ℂ)
  let z_gt : ℂ := z₀ + ((R / 2 : ℝ) : ℂ)
  have hz_lt_mem : z_lt ∈ U_lt := by
    refine ⟨hR_sub ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      simp only [z_lt, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hR_pos)]
      exact half_lt_self hR_pos
    · simp [z_lt, hz₀_re, half_pos hR_pos]
  have hz_gt_mem : z_gt ∈ U_gt := by
    refine ⟨hR_sub ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      simp only [z_gt, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hR_pos)]
      exact half_lt_self hR_pos
    · simp [z_gt, hz₀_re, half_pos hR_pos]
  have hD_lt : Dense (Submodule.span ℂ (f '' U_lt) : Set X) :=
    dense_span_image_of_frequently_mem hU_open hU_conn hf_holo hf_total hz_lt_mem.1
      ((frequently_mem_of_isOpen hU_lt_open hz_lt_mem).mono fun _ h ↦ h)
  have hD_gt : Dense (Submodule.span ℂ (f '' U_gt) : Set X) :=
    dense_span_image_of_frequently_mem hU_open hU_conn hf_holo hf_total hz_gt_mem.1
      ((frequently_mem_of_isOpen hU_gt_open hz_gt_mem).mono fun _ h ↦ h)
  have hT_eig : ∀ z ∈ U, T (f z) = Complex.exp z • f z := by
    intro z hzU
    obtain ⟨hz_dom, _, hz_eig⟩ := hf_eig z hzU
    dsimp only [T]
    rw [S.complexLinearOperator_apply, ← S.realOperator_coe 1, NNReal.coe_one,
      realOperator_eq_exp_smul_of_eigenvec hS hz_dom hz_eig 1 zero_le_one]
    simp
  have hT_lt : Dense (Submodule.span ℂ {v : X | ∃ μ : ℂ, ‖μ‖ < 1 ∧ T v = μ • v} : Set X) := by
    refine hD_lt.mono (SetLike.coe_subset_coe.mpr (Submodule.span_mono ?_))
    rintro _ ⟨z, ⟨hzU, hz_re⟩, rfl⟩
    exact ⟨Complex.exp z, by simpa [Complex.norm_exp] using Real.exp_lt_one_iff.mpr hz_re,
      hT_eig z hzU⟩
  have hT_gt : Dense (Submodule.span ℂ {v : X | ∃ μ : ℂ, 1 < ‖μ‖ ∧ T v = μ • v} : Set X) := by
    refine hD_gt.mono (SetLike.coe_subset_coe.mpr (Submodule.span_mono ?_))
    rintro _ ⟨z, ⟨hzU, hz_re⟩, rfl⟩
    exact ⟨Complex.exp z, by simpa [Complex.norm_exp] using Real.one_lt_exp_iff.mpr hz_re,
      hT_eig z hzU⟩
  obtain ⟨x, hx⟩ := Dynamics.isHypercyclic_iff.mp
    (Dynamics.isHypercyclic_of_dense_span_eigenvectors hT_lt hT_gt)
  refine ⟨x, (Dynamics.isHypercyclicVector_iff.mp hx).mono ?_⟩
  rintro _ ⟨n, rfl⟩
  refine ⟨(n : ℝ), Nat.cast_nonneg n, ?_⟩
  change S.realOperator (n : ℝ) x = (T ^ n) x
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ← ih]
    dsimp only [T]
    rw [S.complexLinearOperator_apply hS 1, ← S.realOperator_coe 1, NNReal.coe_one,
      ← S.realOperator_add_apply 1 (n : ℝ) zero_le_one (Nat.cast_nonneg n)]
    congr 1
    push_cast
    rw [add_comm]

/-- **Desch--Schappacher--Webb criterion (`thm:DSW`)**: a complex-linear $C_0$-semigroup on a
separable complex Banach space admitting a weakly holomorphic eigenvector family on a nonempty open
connected subset $U \subset \mathbb{C}$ meeting $i\mathbb{R}$ with total linear span in $X$ is
Devaney chaotic. -/
theorem desch_schappacher_webb {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {z₀ : ℂ} (hz₀U : z₀ ∈ U) (hz₀_re : z₀.re = 0) {f : ℂ → X}
    (hf_eig : ∀ z ∈ U, ∃ hz : f z ∈ (S.complexGenerator hS).domain,
      f z ≠ 0 ∧ S.complexGenerator hS ⟨f z, hz⟩ = z • f z)
    (hf_holo : ∀ ℓ : StrongDual ℂ X, DifferentiableOn ℂ (fun z ↦ ℓ (f z)) U)
    (hf_total : Dense (Submodule.span ℂ (f '' U) : Set X)) :
    IsDevaneyChaoticSemigroup S :=
  ⟨isHypercyclicSemigroup_of_dsw hS hU_open hU_conn hz₀U hz₀_re hf_eig hf_holo hf_total,
    dense_periodicPoints_of_dsw hS hU_open hU_conn hz₀U hz₀_re hf_eig hf_holo hf_total⟩

end DeschSchappacherWebb

/-! ### Section 5.1: From Devaney Chaos to Relative Chaos (`DERE`) -/

section FromDevaneyToRelative

/-- If `x` has a dense forward orbit under `S` (`lem:hc_liminf`), then
`liminf_{t → ∞} ‖S(t) x‖ = 0`. -/
theorem hypercyclicVector_liminf_eq_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {S : StronglyContinuousSemigroup X} {x : X}
    (hx : Dense {y : X | ∃ t : ℝ, 0 ≤ t ∧ S.realOperator t x = y}) :
    Filter.liminf (fun t : ℝ ↦ (‖S.realOperator t x‖ : EReal)) Filter.atTop = 0 := by
  rw [ereal_liminf_eq_zero_iff_forall_exists (fun t _ ↦ norm_nonneg _)]
  intro ε hε T
  by_cases hzero : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ S.realOperator t₀ x = 0
  · obtain ⟨t₀, ht₀, hx₀⟩ := hzero
    refine ⟨max T t₀, le_max_left T t₀, ?_⟩
    have hsub : 0 ≤ max T t₀ - t₀ := sub_nonneg.mpr (le_max_right T t₀)
    have heq : max T t₀ = (max T t₀ - t₀) + t₀ := (sub_add_cancel _ _).symm
    rw [heq, S.realOperator_add_apply _ t₀ hsub ht₀, hx₀, map_zero, norm_zero]
    exact hε
  · push Not at hzero
    let K : Set X := (fun t : ℝ ↦ S.realOperator t x) '' Set.Icc 0 (max T 0)
    have hK_compact : IsCompact K :=
      isCompact_Icc.image_of_continuousOn (S.continuous_realOperator_apply x).continuousOn
    have h0_notMem : (0 : X) ∉ K := by
      rintro ⟨t, ⟨ht0, _⟩, htx⟩
      exact hzero t ht0 htx
    have hU_open : IsOpen (Metric.ball (0 : X) ε \ K) :=
      Metric.isOpen_ball.sdiff hK_compact.isClosed
    have hU_ne : (Metric.ball (0 : X) ε \ K).Nonempty :=
      ⟨0, Metric.mem_ball_self hε, h0_notMem⟩
    obtain ⟨_, ⟨ht_ball, ht_notK⟩, ⟨t, ht0, rfl⟩⟩ := hx.inter_open_nonempty _ hU_open hU_ne
    have ht_gt : max T 0 < t := by
      by_contra! hle
      exact ht_notK ⟨t, ⟨ht0, hle⟩, rfl⟩
    exact ⟨t, (le_max_left T 0).trans ht_gt.le, by simpa using ht_ball⟩

/-- If `x` has a dense forward orbit under `S` on a nontrivial Banach space `X`
(`lem:hc_limsup`), then `limsup_{t → ∞} ‖S(t) x‖ = +∞`. -/
theorem hypercyclicVector_limsup_eq_top {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Nontrivial X] {S : StronglyContinuousSemigroup X} {x : X}
    (hx : Dense {y : X | ∃ t : ℝ, 0 ≤ t ∧ S.realOperator t x = y}) :
    Filter.limsup (fun t : ℝ ↦ (‖S.realOperator t x‖ : EReal)) Filter.atTop = ⊤ := by
  rw [ereal_limsup_eq_top_iff_forall_exists]
  intro R T
  let K : Set X := (fun t : ℝ ↦ S.realOperator t x) '' Set.Icc 0 (max T 0)
  have hK_compact : IsCompact K :=
    isCompact_Icc.image_of_continuousOn (S.continuous_realOperator_apply x).continuousOn
  obtain ⟨M, hM⟩ := hK_compact.isBounded.exists_norm_le
  let B : ℝ := max (max R M) 0
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : X)
  have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hy₀
  let y₁ : X := ((B + 1) / ‖y₀‖) • y₀
  have hy₁_norm : ‖y₁‖ = B + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy₀_pos.ne']
  have hU_open : IsOpen {y : X | B < ‖y‖} := isOpen_Ioi.preimage continuous_norm
  have hU_ne : ({y : X | B < ‖y‖}).Nonempty := ⟨y₁, by simp [hy₁_norm]⟩
  obtain ⟨_, ht_gtB, ⟨t, ht0, rfl⟩⟩ := hx.inter_open_nonempty _ hU_open hU_ne
  change B < ‖S.realOperator t x‖ at ht_gtB
  have hM_le_B : M ≤ B := (le_max_right R M).trans (le_max_left _ 0)
  have hR_le_B : R ≤ B := (le_max_left R M).trans (le_max_left _ 0)
  have ht_gt : max T 0 < t := by
    by_contra! hle
    have hleM : ‖S.realOperator t x‖ ≤ M := hM _ ⟨t, ⟨ht0, hle⟩, rfl⟩
    linarith
  exact ⟨t, (le_max_left T 0).trans ht_gt.le, hR_le_B.trans_lt ht_gtB⟩

/-- Every hypercyclic vector on a nontrivial Banach space is irregular. -/
theorem isIrregularVector_of_hypercyclicVector {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X] {S : StronglyContinuousSemigroup X} {x : X}
    (hx : Dense {y : X | ∃ t : ℝ, 0 ≤ t ∧ S.realOperator t x = y}) :
    IsIrregularVector S x :=
  ⟨hypercyclicVector_liminf_eq_zero hx, hypercyclicVector_limsup_eq_top hx⟩

/-- Every hypercyclic $C_0$-semigroup on a nontrivial Banach space admits an irregular vector
(`prop:irregular`). -/
theorem exists_irregularVector_of_hypercyclic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Nontrivial X] {S : StronglyContinuousSemigroup X}
    (hS : IsHypercyclicSemigroup S) :
    ∃ x : X, IsIrregularVector S x := by
  obtain ⟨x, hx⟩ := hS
  exact ⟨x, isIrregularVector_of_hypercyclicVector hx⟩

/-- An irregular vector generates a trajectory chaotic relative to `0`
(`lem:irregular_relative`). -/
theorem isRelativelyChaoticTrajectory_of_irregularVector {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {S : StronglyContinuousSemigroup X} {x : X}
    (hx : IsIrregularVector S x) :
    IsRelativelyChaoticTrajectory S x 0 :=
  (isIrregularVector_iff_isRelativelyChaoticTrajectory_zero S x).mp hx

/-- For any reference trajectory `uRef`, `x` generates a trajectory chaotic relative to `uRef`
whenever `x - uRef` is an irregular vector for `S`. -/
theorem isRelativelyChaoticTrajectory_of_sub_irregularVector {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {S : StronglyContinuousSemigroup X} {uRef x : X}
    (href : IsReferenceTrajectory S uRef) (hx : IsIrregularVector S (x - uRef)) :
    IsRelativelyChaoticTrajectory S x uRef := by
  rw [isRelativelyChaoticTrajectory_iff_forall_exists]
  rw [isIrregularVector_iff_forall_exists] at hx
  refine ⟨fun ε hε T ↦ ?_, fun R T ↦ ?_⟩
  · obtain ⟨t, htT, hlt⟩ := hx.1 ε hε (max T 0)
    have ht0 : 0 ≤ t := (le_max_right T 0).trans htT
    refine ⟨t, (le_max_left T 0).trans htT, ?_⟩
    rw [deviation_eq_norm_sub_of_isReferenceTrajectory href x ht0, ← href t ht0,
      ← (S.realOperator t).map_sub]
    exact hlt
  · obtain ⟨t, htT, hgt⟩ := hx.2 R (max T 0)
    have ht0 : 0 ≤ t := (le_max_right T 0).trans htT
    refine ⟨t, (le_max_left T 0).trans htT, ?_⟩
    rw [deviation_eq_norm_sub_of_isReferenceTrajectory href x ht0, ← href t ht0,
      ← (S.realOperator t).map_sub]
    exact hgt

private lemma dense_tail_orbit_of_hypercyclicVector {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {S : StronglyContinuousSemigroup X} {x : X}
    (hx : Dense {y : X | ∃ t : ℝ, 0 ≤ t ∧ S.realOperator t x = y}) {τ : ℝ} (hτ : 0 ≤ τ) :
    Dense {y : X | ∃ t : ℝ, τ ≤ t ∧ S.realOperator t x = y} := by
  let O_tail : Set X := {y : X | ∃ t : ℝ, τ ≤ t ∧ S.realOperator t x = y}
  let Z : Submodule ℝ X := (LinearMap.range (S.realOperator τ).toLinearMap).topologicalClosure
  have hZ_closed : IsClosed (Z : Set X) := Submodule.isClosed_topologicalClosure _
  have hZ_eq : (Z : Set X) = Set.univ := by
    by_contra hne
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : X, w₀ ∉ Z := by
      by_contra! hall
      exact hne (Set.eq_univ_iff_forall.mpr hall)
    have hmk_ne : Z.mkQL w₀ ≠ 0 := fun h0 ↦ hw₀ ((Submodule.Quotient.mk_eq_zero Z).mp h0)
    obtain ⟨φ, _, hφ_eq⟩ := exists_dual_vector ℝ (Z.mkQL w₀) (norm_ne_zero_iff.mpr hmk_ne)
    let ℓ : StrongDual ℝ X := φ.comp Z.mkQL
    have hℓ_w₀ : ℓ w₀ ≠ 0 := by
      change φ (Z.mkQL w₀) ≠ 0
      rw [hφ_eq]
      exact norm_ne_zero_iff.mpr hmk_ne
    have hℓ_tail : ∀ t : ℝ, τ ≤ t → ℓ (S.realOperator t x) = 0 := fun t ht ↦ by
      have hmem : S.realOperator t x ∈ Z := by
        refine Submodule.le_topologicalClosure _ ⟨S.realOperator (t - τ) x, ?_⟩
        change S.realOperator τ (S.realOperator (t - τ) x) = S.realOperator t x
        rw [← S.realOperator_add_apply τ (t - τ) hτ (sub_nonneg.mpr ht), add_sub_cancel]
      simp [ℓ, (Submodule.Quotient.mk_eq_zero Z).mpr hmem]
    let K : Set ℝ := (fun t : ℝ ↦ ‖ℓ (S.realOperator t x)‖) '' Set.Icc 0 τ
    have hK_compact : IsCompact K :=
      isCompact_Icc.image_of_continuousOn
        (ℓ.continuous.comp (S.continuous_realOperator_apply x)).norm.continuousOn
    obtain ⟨M, hM⟩ := hK_compact.isBounded.exists_norm_le
    let B : ℝ := max M 0
    have hbound : ∀ t : ℝ, 0 ≤ t → ‖ℓ (S.realOperator t x)‖ ≤ B := fun t ht0 ↦ by
      rcases le_total t τ with htτ | hτt
      · have hmem : ‖ℓ (S.realOperator t x)‖ ∈ K := ⟨t, ⟨ht0, htτ⟩, rfl⟩
        calc ‖ℓ (S.realOperator t x)‖
            = ‖‖ℓ (S.realOperator t x)‖‖ := (Real.norm_of_nonneg (norm_nonneg _)).symm
          _ ≤ M := hM _ hmem
          _ ≤ B := le_max_left M 0
      · rw [hℓ_tail t hτt, norm_zero]
        exact le_max_right M 0
    let w₁ : X := ((B + 1) / ℓ w₀) • w₀
    have hℓ_w₁ : ℓ w₁ = B + 1 := by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hℓ_w₀]
    have hU_open : IsOpen {y : X | B < ‖ℓ y‖} :=
      isOpen_Ioi.preimage (continuous_norm.comp ℓ.continuous)
    have hU_ne : ({y : X | B < ‖ℓ y‖}).Nonempty := by
      refine ⟨w₁, ?_⟩
      change B < ‖ℓ w₁‖
      rw [hℓ_w₁, Real.norm_of_nonneg (by positivity)]
      linarith
    obtain ⟨_, ht_gt, ⟨t, ht0, rfl⟩⟩ := hx.inter_open_nonempty _ hU_open hU_ne
    exact (not_lt_of_ge (hbound t ht0)) ht_gt
  have hrange_sub : Set.range (S.realOperator τ) ⊆ closure O_tail := by
    rintro _ ⟨w, rfl⟩
    rw [mem_closure_iff]
    intro U hU hwU
    have hpre_open : IsOpen ((S.realOperator τ) ⁻¹' U) := hU.preimage (S.realOperator τ).continuous
    obtain ⟨_, hsU, ⟨s, hs0, rfl⟩⟩ :=
      hx.inter_open_nonempty _ hpre_open ⟨w, hwU⟩
    exact ⟨S.realOperator (τ + s) x,
      by rwa [S.realOperator_add_apply τ s hτ hs0],
      ⟨τ + s, le_add_of_nonneg_right hs0, rfl⟩⟩
  rw [Dense]
  intro y
  have hyZ : y ∈ (Z : Set X) := hZ_eq.symm ▸ Set.mem_univ y
  rw [Submodule.topologicalClosure_coe] at hyZ
  exact closure_minimal hrange_sub isClosed_closure hyZ

/-- **Baire category density of continuous-time hypercyclic vectors**: if a $C_0$-semigroup `S`
on a Banach space `X` is hypercyclic, then its set of hypercyclic vectors is dense in `X`. -/
theorem dense_hypercyclicVectors_of_isHypercyclicSemigroup {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {S : StronglyContinuousSemigroup X}
    (hS : IsHypercyclicSemigroup S) :
    Dense {x : X | Dense {y : X | ∃ t : ℝ, 0 ≤ t ∧ S.realOperator t x = y}} := by
  classical
  obtain ⟨x₀, hx₀⟩ := hS
  have hsep : TopologicalSpace.SeparableSpace X := by
    refine ⟨⟨Set.range (fun q : ℚ ↦ S.realOperator (max (q : ℝ) 0) x₀),
      Set.countable_range _, ?_⟩⟩
    rw [Dense]
    intro y
    rw [mem_closure_iff]
    intro U hU hyU
    obtain ⟨_, htU, ⟨t, ht0, rfl⟩⟩ := hx₀.inter_open_nonempty U hU ⟨y, hyU⟩
    have hcont : ContinuousAt (fun s : ℝ ↦ S.realOperator (max s 0) x₀) t :=
      (S.continuous_realOperator_apply x₀).comp
        (continuous_id.max continuous_const) |>.continuousAt
    have hnhds : {s : ℝ | S.realOperator (max s 0) x₀ ∈ U} ∈ nhds t :=
      hcont.preimage_mem_nhds (by simpa [max_eq_left ht0] using hU.mem_nhds htU)
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hnhds
    obtain ⟨q, hqt1, hqt2⟩ := exists_rat_btwn (show t < t + ε by linarith)
    have hq_ball : (q : ℝ) ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    exact ⟨_, hεU hq_ball, ⟨q, rfl⟩⟩
  have h2nd : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  let B : Set (Set X) := {U : Set X | U ∈ TopologicalSpace.countableBasis X ∧ U.Nonempty}
  have hB_count : B.Countable := (TopologicalSpace.countable_countableBasis X).mono fun _ h ↦ h.1
  have : Countable B := hB_count.to_subtype
  let Qnn := {q : ℚ // (0 : ℚ) ≤ q}
  have heq : {x : X | Dense {y : X | ∃ t : ℝ, 0 ≤ t ∧ S.realOperator t x = y}} =
      ⋂ b : B, ⋃ q : Qnn, (S.realOperator (q.1 : ℝ)) ⁻¹' b.1 := by
    ext x
    rw [Set.mem_ofPred_eq, (TopologicalSpace.isBasis_countableBasis X).dense_iff, Set.mem_iInter]
    constructor
    · rintro hx ⟨U, hU, hUne⟩
      obtain ⟨_, htU, ⟨t, ht0, rfl⟩⟩ := hx U hU hUne
      have hcont : ContinuousAt (fun s : ℝ ↦ S.realOperator s x) t :=
        (S.continuous_realOperator_apply x).continuousAt
      obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp
        (hcont.preimage_mem_nhds
          (((TopologicalSpace.isBasis_countableBasis X).isOpen hU).mem_nhds htU))
      obtain ⟨q, hqt1, hqt2⟩ := exists_rat_btwn (show max t 0 < max t 0 + ε by linarith)
      have hq0 : (0 : ℚ) ≤ q := by
        exact_mod_cast (le_max_right t 0).trans hqt1.le
      have hq_ball : (q : ℝ) ∈ Metric.ball t ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [le_max_left t 0])]
        linarith [max_eq_left ht0]
      exact Set.mem_iUnion.mpr ⟨⟨q, hq0⟩, hεU hq_ball⟩
    · rintro hx U hU hUne
      obtain ⟨q, hqU⟩ := Set.mem_iUnion.mp (hx ⟨U, hU, hUne⟩)
      exact ⟨S.realOperator (q.1 : ℝ) x, hqU, ⟨(q.1 : ℝ), Rat.cast_nonneg.mpr q.2, rfl⟩⟩
  rw [heq]
  refine dense_of_mem_residual (countable_iInter_mem.mpr fun b ↦ ?_)
  refine residual_of_dense_open
    (isOpen_iUnion fun q ↦
      ((TopologicalSpace.isBasis_countableBasis X).isOpen b.2.1).preimage
        (S.realOperator (q.1 : ℝ)).continuous)
    ((TopologicalSpace.isBasis_countableBasis X).dense_iff.mpr fun W hW hWne ↦ ?_)
  obtain ⟨_, ht₁W, ⟨t₁, ht₁0, rfl⟩⟩ :=
    hx₀.inter_open_nonempty W ((TopologicalSpace.isBasis_countableBasis X).isOpen hW) hWne
  have htail := dense_tail_orbit_of_hypercyclicVector hx₀ ht₁0
  obtain ⟨_, ht₂B, ⟨t₂, ht₁₂, rfl⟩⟩ :=
    htail.inter_open_nonempty b.1 ((TopologicalSpace.isBasis_countableBasis X).isOpen b.2.1) b.2.2
  let s : ℝ := t₂ - t₁
  have hs0 : 0 ≤ s := sub_nonneg.mpr ht₁₂
  have hcont : ContinuousAt (fun r : ℝ ↦ S.realOperator r (S.realOperator t₁ x₀)) s :=
    (S.continuous_realOperator_apply (S.realOperator t₁ x₀)).continuousAt
  have hsB : S.realOperator s (S.realOperator t₁ x₀) ∈ b.1 := by
    rwa [← S.realOperator_add_apply s t₁ hs0 ht₁0, sub_add_cancel]
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.mp
    (hcont.preimage_mem_nhds
      (((TopologicalSpace.isBasis_countableBasis X).isOpen b.2.1).mem_nhds hsB))
  obtain ⟨q, hqs1, hqs2⟩ := exists_rat_btwn (show s < s + ε by linarith)
  have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hs0.trans hqs1.le
  have hq_ball : (q : ℝ) ∈ Metric.ball s ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    linarith
  exact ⟨S.realOperator t₁ x₀, ht₁W, Set.mem_iUnion.mpr ⟨⟨q, hq0⟩, hεB hq_ball⟩⟩

/-- **Devaney chaos implies relative chaos (`thm:devaney_relative`)**: on a nontrivial Banach
space `X`, every Devaney chaotic $C_0$-semigroup is chaotic relative to every reference
trajectory `uRef`. -/
theorem isRelativelyChaoticSemigroup_of_devaneyChaotic {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]
    {S : StronglyContinuousSemigroup X} (hS : IsDevaneyChaoticSemigroup S)
    {uRef : X} (href : IsReferenceTrajectory S uRef) :
    IsRelativelyChaoticSemigroup S uRef := by
  have hHC_dense : Dense {x : X | Dense {y : X | ∃ t : ℝ, 0 ≤ t ∧ S.realOperator t x = y}} :=
    dense_hypercyclicVectors_of_isHypercyclicSemigroup hS.1
  rw [isRelativelyChaoticSemigroup_iff, Dense]
  intro x
  rw [mem_closure_iff]
  intro U hU hxU
  let φ : X ≃ₜ X := Homeomorph.subRight uRef
  have hφ_open : IsOpen (φ '' U) := φ.isOpen_image.mpr hU
  obtain ⟨_, ⟨y, hyU, rfl⟩, hy_hc⟩ :=
    hHC_dense.inter_open_nonempty (φ '' U) hφ_open ⟨φ x, Set.mem_image_of_mem φ hxU⟩
  refine ⟨y, hyU, ?_⟩
  rw [mem_relativelyChaoticSet_iff]
  exact isRelativelyChaoticTrajectory_of_sub_irregularVector href
    (isIrregularVector_of_hypercyclicVector hy_hc)

end FromDevaneyToRelative

/-! ### Section 5.2: Exponential Dichotomy, Errata 3--4, and Strictness (`ass:split`) -/

section ExponentialDichotomyAndStrictness

private def prodCLM {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (f : X₁ →L[ℝ] X₁) (g : X₂ →L[ℝ] X₂) : X₁ × X₂ →L[ℝ] X₁ × X₂ :=
  (f.comp (ContinuousLinearMap.fst ℝ X₁ X₂)).prod (g.comp (ContinuousLinearMap.snd ℝ X₁ X₂))

@[simp]
private lemma prodCLM_apply {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (f : X₁ →L[ℝ] X₁) (g : X₂ →L[ℝ] X₂) (x : X₁ × X₂) :
    prodCLM f g x = (f x.1, g x.2) :=
  rfl

private def prodSemigroup {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (S₁ : StronglyContinuousSemigroup X₁) (S₂ : StronglyContinuousSemigroup X₂) :
    StronglyContinuousSemigroup (X₁ × X₂) where
  toFun t := prodCLM (S₁ t) (S₂ t)
  map_zero' := by ext x <;> simp
  map_add' s t := ContinuousLinearMap.ext fun x ↦ by
    ext
    · exact S₁.map_add_apply s t x.1
    · exact S₂.map_add_apply s t x.2
  continuousAt_zero' x := (S₁.continuousAt_zero x.1).prodMk (S₂.continuousAt_zero x.2)

@[simp]
private lemma prodSemigroup_realOperator_apply {X₁ X₂ : Type*} [NormedAddCommGroup X₁]
    [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    (S₁ : StronglyContinuousSemigroup X₁) (S₂ : StronglyContinuousSemigroup X₂)
    (t : ℝ) (x : X₁ × X₂) :
    (prodSemigroup S₁ S₂).realOperator t x = (S₁.realOperator t x.1, S₂.realOperator t x.2) := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.realOperator_def,
    StronglyContinuousSemigroup.realOperator_def]
  rfl

private def ofBoundedComplex {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] (A : Y →L[ℂ] Y) :
    StronglyContinuousSemigroup Y :=
  StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ)

private lemma exp_restrictScalars_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] (M : Y →L[ℂ] Y) (y : Y) :
    (NormedSpace.exp (M.restrictScalars ℝ)) y = (NormedSpace.exp M) y := by
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (M.restrictScalars ℝ)).map
    (ContinuousLinearMap.apply ℝ Y y) (ContinuousLinearMap.apply ℝ Y y).continuous
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M).map
    (ContinuousLinearMap.apply ℂ Y y) (ContinuousLinearMap.apply ℂ Y y).continuous
  have hpow : ∀ n : ℕ, ((M.restrictScalars ℝ) ^ n) y = (M ^ n) y := fun n ↦ by
    induction n with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih]
      rfl
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, smul_apply, hpow n]
  rw [← smul_one_smul ℂ ((n.factorial : ℝ)⁻¹) ((M ^ n) y), Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast, mul_one]

private lemma ofBoundedComplex_realOperator_apply {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y]
    (A : Y →L[ℂ] Y) {t : ℝ} (ht : 0 ≤ t) (y : Y) :
    (ofBoundedComplex A).realOperator t y = (NormedSpace.exp ((t : ℂ) • A)) y := by
  dsimp only [ofBoundedComplex]
  rw [StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg _ ht]
  have heq : t • (A.restrictScalars ℝ) = ((t : ℂ) • A).restrictScalars ℝ := by
    ext x
    simp [← Complex.coe_algebraMap, algebraMap_smul]
  rw [heq, exp_restrictScalars_apply]

/-- Under `HasExponentialDichotomy S Xs Xu`, every mixed state `xs + xu` with `xs ∈ Xs` and
`xu ∈ Xu \ {0}` satisfies `‖S(t)(xs + xu)‖ → +∞` as `t → +∞`, so its `liminf` is `⊤` (refuting
`lem:rel_mixed`). -/
theorem tendsto_norm_atTop_of_hasExponentialDichotomy {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {S : StronglyContinuousSemigroup X} {Xs Xu : Submodule ℝ X}
    (hED : HasExponentialDichotomy S Xs Xu) {xs xu : X} (hxs : xs ∈ Xs) (hxu : xu ∈ Xu)
    (hxu_ne : xu ≠ 0) :
    Filter.Tendsto (fun t : ℝ ↦ ‖S.realOperator t (xs + xu)‖) Filter.atTop Filter.atTop := by
  obtain ⟨_, _, _, _, _, _, _, ⟨Ms, _, ωs, hωs, hdecay⟩, ⟨Mu, hMu, ωu, hωu, hgrow⟩⟩ := hED
  have hxu_pos : 0 < ‖xu‖ := norm_pos_iff.mpr hxu_ne
  have hs_lim : Filter.Tendsto (fun t : ℝ ↦ Ms * Real.exp (-ωs * t) * ‖xs‖)
      Filter.atTop (nhds 0) := by
    have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-ωs * t)) Filter.atTop (nhds 0) := by
      simp_rw [neg_mul]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop hωs)
    simpa using (hexp.const_mul Ms).mul_const ‖xs‖
  have hu_lim : Filter.Tendsto (fun t : ℝ ↦ Mu * Real.exp (ωu * t) * ‖xu‖)
      Filter.atTop Filter.atTop := by
    have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (ωu * t)) Filter.atTop Filter.atTop :=
      Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop hωu)
    exact (hexp.const_mul_atTop (by positivity : 0 < Mu)).atTop_mul_const hxu_pos
  have hu_sub : Filter.Tendsto (fun t : ℝ ↦ Mu * Real.exp (ωu * t) * ‖xu‖ - 1)
      Filter.atTop Filter.atTop := by
    simpa only [sub_eq_add_neg] using hu_lim.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hu_sub
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ),
    hs_lim.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht0 hlt1
  have h1 : ‖S.realOperator t xs‖ ≤ 1 := (hdecay t ht0 xs hxs).trans hlt1.le
  have h2 : Mu * Real.exp (ωu * t) * ‖xu‖ ≤ ‖S.realOperator t xu‖ := hgrow t ht0 xu hxu
  have htri : ‖S.realOperator t xu‖ ≤ ‖S.realOperator t (xs + xu)‖ + ‖S.realOperator t xs‖ := by
    rw [(S.realOperator t).map_add, add_comm (S.realOperator t xs) (S.realOperator t xu)]
    exact norm_le_add_norm_add _ _
  linarith

/-- Under `HasExponentialDichotomy S Xs Xu`, no trajectory in `X` is chaotic relative to `0`
(refuting `lem:rel_mixed` and `cor:rel_dense`). -/
theorem not_isRelativelyChaoticTrajectory_of_hasExponentialDichotomy {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {S : StronglyContinuousSemigroup X}
    {Xs Xu : Submodule ℝ X} (hED : HasExponentialDichotomy S Xs Xu) (x : X) :
    ¬ IsRelativelyChaoticTrajectory S x 0 := by
  have hcomp : IsCompl Xs Xu := hED.2.2.2.2.1
  have hx_mem : x ∈ Xs ⊔ Xu := hcomp.codisjoint.eq_top ▸ Submodule.mem_top
  obtain ⟨xs, hxs, xu, hxu, rfl⟩ := Submodule.mem_sup.mp hx_mem
  by_cases hxu_ne : xu = 0
  · subst hxu_ne
    rw [add_zero]
    obtain ⟨_, _, _, _, _, _, _, ⟨Ms, _, ωs, hωs, hdecay⟩, _⟩ := hED
    intro hrc
    have hlim : Filter.Tendsto (fun t : ℝ ↦ ‖S.realOperator t xs‖) Filter.atTop (nhds 0) := by
      refine squeeze_zero' (g := fun t : ℝ ↦ Ms * Real.exp (-ωs * t) * ‖xs‖)
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht0
        exact hdecay t ht0 xs hxs
      · have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-ωs * t)) Filter.atTop (nhds 0) := by
          simp_rw [neg_mul]
          exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop hωs)
        simpa using (hexp.const_mul Ms).mul_const ‖xs‖
    obtain ⟨T, hT⟩ :=
      Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)))
    obtain ⟨_, hsup⟩ := (isRelativelyChaoticTrajectory_iff_forall_exists S xs 0).mp hrc
    obtain ⟨t', ht'T, hgt'⟩ := hsup 1 (max T 0)
    rw [deviation_zero_right] at hgt'
    linarith [hT t' ((le_max_left T 0).trans ht'T)]
  · intro hrc
    have htend := tendsto_norm_atTop_of_hasExponentialDichotomy hED hxs hxu hxu_ne
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (htend.eventually (Filter.eventually_gt_atTop 1))
    obtain ⟨hinf, _⟩ := (isRelativelyChaoticTrajectory_iff_forall_exists S (xs + xu) 0).mp hrc
    obtain ⟨t, htT, hlt⟩ := hinf 1 zero_lt_one T
    rw [deviation_zero_right] at hlt
    linarith [hT t htT]

/-- Under `HasExponentialDichotomy S Xs Xu`, `S` is not chaotic relative to `0`
(refuting `cor:rel_dense`). -/
theorem not_isRelativelyChaoticSemigroup_of_hasExponentialDichotomy {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {S : StronglyContinuousSemigroup X}
    {Xs Xu : Submodule ℝ X} (hED : HasExponentialDichotomy S Xs Xu) :
    ¬ IsRelativelyChaoticSemigroup S 0 := by
  intro hdense
  obtain ⟨x, _, hx⟩ := hdense.inter_open_nonempty Set.univ isOpen_univ ⟨0, Set.mem_univ 0⟩
  exact not_isRelativelyChaoticTrajectory_of_hasExponentialDichotomy hED x hx

/-- Under `HasExponentialDichotomy S Xs Xu` on a Banach space `X`, `S` is not hypercyclic
(`lem:no_hypercyclic`). -/
theorem not_isHypercyclicSemigroup_of_hasExponentialDichotomy {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {S : StronglyContinuousSemigroup X}
    {Xs Xu : Submodule ℝ X} (hED : HasExponentialDichotomy S Xs Xu) :
    ¬ IsHypercyclicSemigroup S := by
  obtain ⟨hXs_closed, hXu_closed, _, hXu_nt, hcomp, hXs_inv, hXu_inv, _,
    ⟨Mu, hMu, ωu, hωu, hgrow⟩⟩ := hED
  have hXs_comp : CompleteSpace Xs := hXs_closed.completeSpace_coe
  have hXu_comp : CompleteSpace Xu := hXu_closed.completeSpace_coe
  let Φ : Xs × Xu →L[ℝ] X :=
    (Xs.subtypeL.comp (ContinuousLinearMap.fst ℝ Xs Xu)) +
      (Xu.subtypeL.comp (ContinuousLinearMap.snd ℝ Xs Xu))
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · rintro ⟨xs₁, xu₁⟩ ⟨xs₂, xu₂⟩ h
      have hsub : ((xs₁ - xs₂ : Xs) : X) = ((xu₂ - xu₁ : Xu) : X) := by
        have h1 : (xs₁ : X) + (xu₁ : X) = (xs₂ : X) + (xu₂ : X) := h
        rw [Submodule.coe_sub, Submodule.coe_sub]
        calc (xs₁ : X) - xs₂ = ((xs₁ : X) + xu₁) - (xs₂ + xu₁) := by abel
          _ = ((xs₂ : X) + xu₂) - (xs₂ + xu₁) := by rw [h1]
          _ = xu₂ - xu₁ := by abel
      have hmem_s : ((xs₁ - xs₂ : Xs) : X) ∈ Xs := (xs₁ - xs₂).2
      have hmem_u : ((xs₁ - xs₂ : Xs) : X) ∈ Xu := hsub ▸ (xu₂ - xu₁).2
      have hbot : ((xs₁ - xs₂ : Xs) : X) = 0 :=
        Submodule.disjoint_def.mp hcomp.disjoint _ hmem_s hmem_u
      have hxs_eq : xs₁ = xs₂ := sub_eq_zero.mp (Subtype.ext hbot)
      have hxu_eq : xu₁ = xu₂ := (sub_eq_zero.mp (Subtype.ext (hsub.symm.trans hbot))).symm
      ext <;> simp [hxs_eq, hxu_eq]
    · intro x
      obtain ⟨xs, hxs, xu, hxu, rfl⟩ :=
        Submodule.mem_sup.mp (hcomp.codisjoint.eq_top ▸ Submodule.mem_top : x ∈ Xs ⊔ Xu)
      exact ⟨(⟨xs, hxs⟩, ⟨xu, hxu⟩), rfl⟩
  let e : (Xs × Xu) ≃L[ℝ] X := ContinuousLinearEquiv.ofBijective Φ
    (LinearMap.ker_eq_bot.mpr hΦ_bij.1) (LinearMap.range_eq_top.mpr hΦ_bij.2)
  let Pu : X →L[ℝ] Xu := (ContinuousLinearMap.snd ℝ Xs Xu).comp (e.symm : X →L[ℝ] Xs × Xu)
  have hPu_proj : ∀ (xs : Xs) (xu : Xu), Pu ((xs : X) + (xu : X)) = xu := fun xs xu ↦ by
    have he : (e (xs, xu) : X) = (xs : X) + (xu : X) := rfl
    rw [← he]
    simp [Pu]
  rintro ⟨x, hx⟩
  obtain ⟨xs, hxs, xu, hxu, rfl⟩ :=
    Submodule.mem_sup.mp (hcomp.codisjoint.eq_top ▸ Submodule.mem_top : x ∈ Xs ⊔ Xu)
  have hPu_orbit : ∀ t : ℝ, 0 ≤ t → (Pu (S.realOperator t (xs + xu)) : X) = S.realOperator t xu :=
    fun t ht ↦ by
      rw [(S.realOperator t).map_add]
      have h1 : S.realOperator t xs ∈ Xs := hXs_inv t ht xs hxs
      have h2 : S.realOperator t xu ∈ Xu := hXu_inv t ht xu hxu
      have hproj := hPu_proj ⟨S.realOperator t xs, h1⟩ ⟨S.realOperator t xu, h2⟩
      exact congrArg Subtype.val hproj
  by_cases hxu0 : xu = 0
  · subst hxu0
    obtain ⟨⟨yu, hyu⟩, hyu_ne⟩ := exists_ne (0 : Xu)
    have hU_open : IsOpen ((Pu ⁻¹' ({0}ᶜ : Set Xu)) : Set X) :=
      isOpen_compl_singleton.preimage Pu.continuous
    have hU_ne : (Pu ⁻¹' ({0}ᶜ : Set Xu)).Nonempty := by
      refine ⟨yu, ?_⟩
      rw [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
      have h0 : (yu : X) = ((0 : Xs) : X) + (⟨yu, hyu⟩ : Xu) := (zero_add yu).symm
      rw [h0, hPu_proj 0 ⟨yu, hyu⟩]
      exact hyu_ne
    obtain ⟨_, htU, ⟨t, ht0, rfl⟩⟩ := hx.inter_open_nonempty _ hU_open hU_ne
    have hzero : Pu (S.realOperator t (xs + 0)) = 0 := by
      apply Subtype.ext
      rw [hPu_orbit t ht0, map_zero, Submodule.coe_zero]
    exact htU hzero
  · have hxu_pos : ‖(0 : Xu)‖ < ‖xu‖ := by simp [norm_pos_iff.mpr hxu0]
    have hU_open : IsOpen (Pu ⁻¹' Metric.ball (0 : Xu) ‖xu‖) :=
      Metric.isOpen_ball.preimage Pu.continuous
    have hU_ne : (Pu ⁻¹' Metric.ball (0 : Xu) ‖xu‖).Nonempty := by
      refine ⟨xs, ?_⟩
      rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
      have h0 : (xs : X) = ((⟨xs, hxs⟩ : Xs) : X) + ((0 : Xu) : X) := (add_zero xs).symm
      rw [h0, hPu_proj ⟨xs, hxs⟩ 0]
      exact hxu_pos
    obtain ⟨_, htU, ⟨t, ht0, rfl⟩⟩ := hx.inter_open_nonempty _ hU_open hU_ne
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at htU
    have hnorm_eq : ‖Pu (S.realOperator t (xs + xu))‖ = ‖S.realOperator t xu‖ := by
      change ‖(Pu (S.realOperator t (xs + xu)) : X)‖ = ‖S.realOperator t xu‖
      rw [hPu_orbit t ht0]
    have hle : ‖xu‖ ≤ ‖S.realOperator t xu‖ := by
      calc ‖xu‖ = 1 * 1 * ‖xu‖ := by ring
        _ ≤ Mu * Real.exp (0 : ℝ) * ‖xu‖ := by
            gcongr
            rw [Real.exp_zero]
        _ ≤ Mu * Real.exp (ωu * t) * ‖xu‖ := by
            gcongr
            exact mul_nonneg hωu.le ht0
        _ ≤ ‖S.realOperator t xu‖ := hgrow t ht0 xu hxu
    linarith

/-- Under `HasExponentialDichotomy S Xs Xu`, the only periodic point of `S` is `0`
(`lem:no_periodic`). -/
theorem periodicPoints_eq_zero_of_hasExponentialDichotomy {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {S : StronglyContinuousSemigroup X} {Xs Xu : Submodule ℝ X}
    (hED : HasExponentialDichotomy S Xs Xu) :
    periodicPoints S = {0} := by
  ext x
  rw [Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨t₀, ht₀, hx⟩
    obtain ⟨_, _, _, _, hcomp, hXs_inv, hXu_inv,
      ⟨Ms, _, ωs, hωs, hdecay⟩, ⟨Mu, hMu, ωu, hωu, hgrow⟩⟩ := hED
    obtain ⟨xs, hxs, xu, hxu, rfl⟩ :=
      Submodule.mem_sup.mp (hcomp.codisjoint.eq_top ▸ Submodule.mem_top : x ∈ Xs ⊔ Xu)
    have hiter : ∀ n : ℕ, S.realOperator ((n : ℝ) * t₀) (xs + xu) = xs + xu := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hn0 : 0 ≤ (n : ℝ) * t₀ := by positivity
        rw [Nat.cast_succ, add_mul, one_mul, S.realOperator_add_apply _ t₀ hn0 ht₀.le, hx, ih]
    have hsplit : ∀ n : ℕ,
        S.realOperator ((n : ℝ) * t₀) xs = xs ∧ S.realOperator ((n : ℝ) * t₀) xu = xu := fun n ↦ by
      have hn0 : 0 ≤ (n : ℝ) * t₀ := by positivity
      have hadd := hiter n
      rw [(S.realOperator ((n : ℝ) * t₀)).map_add] at hadd
      have hsub : S.realOperator ((n : ℝ) * t₀) xs - xs =
          xu - S.realOperator ((n : ℝ) * t₀) xu := by
        calc S.realOperator ((n : ℝ) * t₀) xs - xs
            = (S.realOperator ((n : ℝ) * t₀) xs + S.realOperator ((n : ℝ) * t₀) xu) -
                (xs + S.realOperator ((n : ℝ) * t₀) xu) := by abel
          _ = (xs + xu) - (xs + S.realOperator ((n : ℝ) * t₀) xu) := by rw [hadd]
          _ = xu - S.realOperator ((n : ℝ) * t₀) xu := by abel
      have hms : S.realOperator ((n : ℝ) * t₀) xs - xs ∈ Xs :=
        Xs.sub_mem (hXs_inv _ hn0 xs hxs) hxs
      have hmu : S.realOperator ((n : ℝ) * t₀) xs - xs ∈ Xu :=
        hsub ▸ Xu.sub_mem hxu (hXu_inv _ hn0 xu hxu)
      have h0 : S.realOperator ((n : ℝ) * t₀) xs - xs = 0 :=
        Submodule.disjoint_def.mp hcomp.disjoint _ hms hmu
      exact ⟨sub_eq_zero.mp h0, (sub_eq_zero.mp (hsub.symm.trans h0)).symm⟩
    have hxs0 : xs = 0 := by
      by_contra hxs_ne
      have hlim : Filter.Tendsto (fun n : ℕ ↦ Ms * Real.exp (-ωs * ((n : ℝ) * t₀)) * ‖xs‖)
          Filter.atTop (nhds 0) := by
        have hexp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-ωs * ((n : ℝ) * t₀)))
            Filter.atTop (nhds 0) := by
          simp_rw [neg_mul]
          exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
            ((tendsto_natCast_atTop_atTop.atTop_mul_const ht₀).const_mul_atTop hωs)
        simpa using (hexp.const_mul Ms).mul_const ‖xs‖
      obtain ⟨N, hN⟩ :=
        Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds (norm_pos_iff.mpr hxs_ne)))
      have hle := hdecay ((N : ℝ) * t₀) (by positivity) xs hxs
      rw [(hsplit N).1] at hle
      linarith [hN N le_rfl]
    have hxu0 : xu = 0 := by
      by_contra hxu_ne
      have hlim : Filter.Tendsto (fun n : ℕ ↦ Mu * Real.exp (ωu * ((n : ℝ) * t₀)) * ‖xu‖)
          Filter.atTop Filter.atTop := by
        have hexp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (ωu * ((n : ℝ) * t₀)))
            Filter.atTop Filter.atTop :=
          Real.tendsto_exp_atTop.comp
            ((tendsto_natCast_atTop_atTop.atTop_mul_const ht₀).const_mul_atTop hωu)
        exact (hexp.const_mul_atTop (by positivity : 0 < Mu)).atTop_mul_const
          (norm_pos_iff.mpr hxu_ne)
      obtain ⟨N, hN⟩ :=
        Filter.eventually_atTop.mp (hlim.eventually (Filter.eventually_gt_atTop ‖xu‖))
      have hle := hgrow ((N : ℝ) * t₀) (by positivity) xu hxu
      rw [(hsplit N).2] at hle
      linarith [hN N le_rfl]
    simp [hxs0, hxu0]
  · rintro rfl
    exact zero_mem_periodicPoints S

/-- Under `HasExponentialDichotomy S Xs Xu`, `S` is not Devaney chaotic. -/
theorem not_isDevaneyChaoticSemigroup_of_hasExponentialDichotomy {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {S : StronglyContinuousSemigroup X}
    {Xs Xu : Submodule ℝ X} (hED : HasExponentialDichotomy S Xs Xu) :
    ¬ IsDevaneyChaoticSemigroup S := by
  have hXs_nt : Nontrivial Xs := hED.2.2.1
  intro ⟨_, hper⟩
  rw [periodicPoints_eq_zero_of_hasExponentialDichotomy hED] at hper
  obtain ⟨⟨xs, hxs⟩, hxs_ne⟩ := exists_ne (0 : Xs)
  have hxs0 : (xs : X) ≠ 0 := fun h ↦ hxs_ne (Subtype.ext h)
  obtain ⟨y, hyU, hy0⟩ :=
    hper.inter_open_nonempty ({0}ᶜ : Set X) isOpen_compl_singleton ⟨xs, hxs0⟩
  exact hyU hy0

private lemma exp_smul_one_add_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] (c : ℂ) (A : Y →L[ℂ] Y) (t : ℝ) (y : Y) :
    (NormedSpace.exp ((t : ℂ) • (c • (1 : Y →L[ℂ] Y) + A))) y =
      Complex.exp (c * (t : ℂ)) • (NormedSpace.exp ((t : ℂ) • A)) y := by
  let +nondep : NormedAlgebra ℚ (Y →L[ℂ] Y) := .restrictScalars ℚ ℂ _
  have hcomm : Commute ((c * (t : ℂ)) • (1 : Y →L[ℂ] Y)) ((t : ℂ) • A) :=
    (Commute.one_left ((t : ℂ) • A)).smul_left (c * (t : ℂ))
  have hsplit : (t : ℂ) • (c • (1 : Y →L[ℂ] Y) + A) =
      (c * (t : ℂ)) • (1 : Y →L[ℂ] Y) + (t : ℂ) • A := by
    rw [smul_add, smul_smul, mul_comm (t : ℂ) c]
  have hexp1 : NormedSpace.exp ((c * (t : ℂ)) • (1 : Y →L[ℂ] Y)) =
      Complex.exp (c * (t : ℂ)) • (1 : Y →L[ℂ] Y) := by
    rw [← Algebra.algebraMap_eq_smul_one,
      ← NormedSpace.algebraMap_exp_comm (𝔸 := Y →L[ℂ] Y) (c * (t : ℂ)),
      ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one]
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, hexp1]
  rfl

private lemma isHypercyclicSemigroup_ofBoundedComplex {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] {A : Y →L[ℂ] Y}
    (hA : Dynamics.IsHypercyclic (NormedSpace.exp A)) :
    IsHypercyclicSemigroup (ofBoundedComplex A) := by
  let +nondep : NormedAlgebra ℚ (Y →L[ℂ] Y) := .restrictScalars ℚ ℂ _
  have hexp_pow :
      ∀ (n : ℕ) (u : Y), (NormedSpace.exp ((n : ℂ) • A)) u = (NormedSpace.exp A ^ n) u :=
    fun n ↦ by
      induction n with
      | zero => intro u; simp [ContinuousLinearMap.one_def]
      | succ n ih =>
        intro u
        rw [pow_succ (NormedSpace.exp A) n, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply, ← ih ((NormedSpace.exp A) u)]
        have hcomm : Commute ((n : ℂ) • A) ((1 : ℂ) • A) :=
          (Commute.refl A).smul_left (n : ℂ) |>.smul_right (1 : ℂ)
        have hadd : ((n + 1 : ℕ) : ℂ) • A = (n : ℂ) • A + (1 : ℂ) • A := by
          push_cast; rw [add_smul, one_smul]
        rw [hadd, NormedSpace.exp_add_of_commute hcomm, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply, one_smul]
  obtain ⟨y, hy⟩ := Dynamics.isHypercyclic_iff.mp hA
  refine ⟨y, (Dynamics.isHypercyclicVector_iff.mp hy).mono ?_⟩
  rintro _ ⟨n, rfl⟩
  refine ⟨(n : ℝ), Nat.cast_nonneg n, ?_⟩
  rw [ofBoundedComplex_realOperator_apply A (Nat.cast_nonneg n) y]
  exact hexp_pow n y

/-- **Erratum 3 counterexample (`lem:irregular_relative`)**: on `ℓ¹(ℕ, ℂ) × ℝ` with
`S(t)(y, r) = (exp(2 t B) y, r)`, `uRef = (0, 1)` is a nonzero reference trajectory and there
exists an irregular vector `x` whose trajectory is not chaotic relative to `uRef`. -/
theorem erratum_irregular_relative_nonzero_ref_counterexample :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (S : StronglyContinuousSemigroup X) (uRef x : X),
      IsReferenceTrajectory S uRef ∧ uRef ≠ 0 ∧ IsIrregularVector S x ∧
        ¬ IsRelativelyChaoticTrajectory S x uRef := by
  let Y := lp (fun _ : ℕ ↦ ℂ) 1
  let B : Y →L[ℂ] Y := Dynamics.lpOneBackwardShift
  let S₁ : StronglyContinuousSemigroup Y := ofBoundedComplex ((2 : ℂ) • B)
  let S₂ : StronglyContinuousSemigroup ℝ :=
    StronglyContinuousSemigroup.ofBounded (0 : ℝ →L[ℝ] ℝ)
  let S : StronglyContinuousSemigroup (Y × ℝ) := prodSemigroup S₁ S₂
  have hY_nt : Nontrivial Y :=
    ⟨⟨lp.single 1 0 1, 0, fun h ↦ by simpa using congrArg (fun z : Y ↦ z 0) h⟩⟩
  have hS₁_hc : IsHypercyclicSemigroup S₁ :=
    isHypercyclicSemigroup_ofBoundedComplex
      (Dynamics.isHypercyclic_exp_lpOneBackwardShift (by norm_num : (2 : ℂ) ≠ 0))
  obtain ⟨y, hy⟩ := exists_irregularVector_of_hypercyclic hS₁_hc
  have hS₂_id : ∀ t : ℝ, 0 ≤ t → ∀ r : ℝ, S₂.realOperator t r = r := fun t ht r ↦ by
    dsimp [S₂]
    rw [StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg _ ht, smul_zero,
      NormedSpace.exp_zero]
    rfl
  refine ⟨Y × ℝ, inferInstance, inferInstance, inferInstance, S, (0, 1), (y, 0), ?_, ?_, ?_, ?_⟩
  · intro t ht
    ext <;> simp [S, hS₂_id t ht]
  · intro h
    have : (1 : ℝ) = 0 := congrArg Prod.snd h
    norm_num at this
  · have hnorm : (fun t : ℝ ↦ (‖S.realOperator t (y, (0 : ℝ))‖ : EReal)) =
        fun t : ℝ ↦ (‖S₁.realOperator t y‖ : EReal) := by
      ext t
      rcases le_total t 0 with ht | ht
      · rw [S.realOperator_of_nonpos_apply ht, S₁.realOperator_of_nonpos_apply ht]
        simp [Prod.norm_mk]
      · simp [S, hS₂_id t ht, Prod.norm_mk]
    rw [isIrregularVector_iff, hnorm]
    exact hy
  · intro hrc
    obtain ⟨hinf, _⟩ :=
      (isRelativelyChaoticTrajectory_iff_forall_exists S (y, (0 : ℝ)) (0, 1)).mp hrc
    obtain ⟨t, ht0, hlt⟩ := hinf 1 zero_lt_one 0
    have hge : (1 : ℝ) ≤ deviation S (y, (0 : ℝ)) (0, 1) t := by
      have hsub :
          (prodSemigroup S₁ S₂).realOperator t (y, (0 : ℝ)) -
            (prodSemigroup S₁ S₂).realOperator t ((0 : Y), (1 : ℝ)) =
          (S₁.realOperator t y, (-1 : ℝ)) := by
        rw [prodSemigroup_realOperator_apply, prodSemigroup_realOperator_apply, map_zero,
          hS₂_id t ht0 1]
        ext <;> simp
      rw [deviation_def, hsub, Prod.norm_mk]
      simp
    linarith

private abbrev Lp1C := lp (fun _ : ℕ ↦ ℂ) 1

private def dichotomyWitnessSemigroup : StronglyContinuousSemigroup (Lp1C × ℂ) :=
  prodSemigroup (ofBoundedComplex ((-2 : ℂ) • 1 + Dynamics.lpOneBackwardShift))
    (ofBoundedComplex (1 : ℂ →L[ℂ] ℂ))

private def dichotomyWitnessXs : Submodule ℝ (Lp1C × ℂ) :=
  LinearMap.ker (ContinuousLinearMap.snd ℝ Lp1C ℂ).toLinearMap

private def dichotomyWitnessXu : Submodule ℝ (Lp1C × ℂ) :=
  LinearMap.ker (ContinuousLinearMap.fst ℝ Lp1C ℂ).toLinearMap

private lemma lpOneBackwardShift_norm_le_one :
    ‖(Dynamics.lpOneBackwardShift : Lp1C →L[ℂ] Lp1C)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
  have hy_sum : Summable fun n : ℕ ↦ ‖y n‖ := by
    simpa using (memℓp_gen_iff (by norm_num)).mp y.2
  change (∑' n : ℕ, ‖y (n + 1)‖) ≤ ∑' n : ℕ, ‖y n‖
  rw [← hy_sum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  exact le_add_of_nonneg_left (norm_nonneg _)

private lemma dichotomyWitness_realOperator_apply {t : ℝ} (ht : 0 ≤ t) (x : Lp1C × ℂ) :
    dichotomyWitnessSemigroup.realOperator t x =
      (Complex.exp (-2 * (t : ℂ)) •
        (NormedSpace.exp ((t : ℂ) • (Dynamics.lpOneBackwardShift : Lp1C →L[ℂ] Lp1C))) x.1,
       Complex.exp (t : ℂ) * x.2) := by
  let +nondep : NormedAlgebra ℚ (ℂ →L[ℂ] ℂ) := .restrictScalars ℚ ℂ _
  dsimp only [dichotomyWitnessSemigroup]
  have hexp2 : NormedSpace.exp ((t : ℂ) • (1 : ℂ →L[ℂ] ℂ)) =
      Complex.exp (t : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one,
      ← NormedSpace.algebraMap_exp_comm (𝔸 := ℂ →L[ℂ] ℂ) (t : ℂ),
      ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one]
  rw [prodSemigroup_realOperator_apply, ofBoundedComplex_realOperator_apply _ ht x.1,
    exp_smul_one_add_apply, ofBoundedComplex_realOperator_apply _ ht x.2, hexp2]
  rfl

private lemma dichotomyWitness_hasExponentialDichotomy :
    HasExponentialDichotomy dichotomyWitnessSemigroup dichotomyWitnessXs dichotomyWitnessXu := by
  have hS₁_decay : ∀ t : ℝ, 0 ≤ t → ∀ y : Lp1C,
      ‖(ofBoundedComplex ((-2 : ℂ) • 1 + Dynamics.lpOneBackwardShift)).realOperator t y‖ ≤
        Real.exp (-t) * ‖y‖ := by
    intro t ht y
    rw [ofBoundedComplex_realOperator_apply _ ht y, exp_smul_one_add_apply, norm_smul]
    have hexp_norm : ‖Complex.exp (-2 * (t : ℂ))‖ = Real.exp (-2 * t) := by
      rw [show (-2 * (t : ℂ)) = ((-2 * t : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]
    have hB_exp :
        ‖NormedSpace.exp ((t : ℂ) • (Dynamics.lpOneBackwardShift : Lp1C →L[ℂ] Lp1C))‖ ≤
          Real.exp t := by
      have h1 := TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le
        (Dynamics.lpOneBackwardShift : Lp1C →L[ℂ] Lp1C) (t : ℂ)
      have h2 : ‖(Dynamics.lpOneBackwardShift : Lp1C →L[ℂ] Lp1C)‖ * ‖(t : ℂ)‖ ≤ t := by
        rw [Complex.norm_real, Real.norm_of_nonneg ht]
        exact mul_le_of_le_one_left ht lpOneBackwardShift_norm_le_one
      exact h1.trans (Real.exp_le_exp.mpr h2)
    rw [hexp_norm]
    calc Real.exp (-2 * t) *
          ‖(NormedSpace.exp ((t : ℂ) • (Dynamics.lpOneBackwardShift : Lp1C →L[ℂ] Lp1C))) y‖
        ≤ Real.exp (-2 * t) *
            (‖NormedSpace.exp ((t : ℂ) • (Dynamics.lpOneBackwardShift : Lp1C →L[ℂ] Lp1C))‖ *
              ‖y‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ Real.exp (-2 * t) * (Real.exp t * ‖y‖) := by gcongr
      _ = (Real.exp (-2 * t) * Real.exp t) * ‖y‖ := by ring
      _ = Real.exp (-t) * ‖y‖ := by rw [← Real.exp_add]; ring_nf
  have hcomp : IsCompl dichotomyWitnessXs dichotomyWitnessXu := by
    refine ⟨Submodule.disjoint_def.mpr fun z hz1 hz2 ↦ Prod.ext hz2 hz1, ?_⟩
    rw [codisjoint_iff]
    refine eq_top_iff.mpr fun z _ ↦ Submodule.mem_sup.mpr
      ⟨(z.1, 0), rfl, (0, z.2), rfl, by ext <;> simp⟩
  refine ⟨isClosed_singleton.preimage (ContinuousLinearMap.snd ℝ Lp1C ℂ).continuous,
    isClosed_singleton.preimage (ContinuousLinearMap.fst ℝ Lp1C ℂ).continuous,
    ⟨⟨⟨(lp.single 1 0 1, 0), rfl⟩, 0, fun h ↦ by
      simpa using congrArg (fun w : dichotomyWitnessXs ↦ w.1.1 0) h⟩⟩,
    ⟨⟨⟨(0, 1), rfl⟩, 0, fun h ↦ by
      simpa using congrArg (fun w : dichotomyWitnessXu ↦ w.1.2) h⟩⟩,
    hcomp,
    fun t ht x hx ↦ by
      change (dichotomyWitnessSemigroup.realOperator t x).2 = 0
      have hx2 : x.2 = 0 := hx
      rw [dichotomyWitness_realOperator_apply ht, hx2, mul_zero],
    fun t ht x hx ↦ by
      change (dichotomyWitnessSemigroup.realOperator t x).1 = 0
      have hx1 : x.1 = 0 := hx
      rw [dichotomyWitness_realOperator_apply ht, hx1, map_zero, smul_zero],
    ⟨1, le_rfl, 1, zero_lt_one, fun t ht x hx ↦ by
      rcases x with ⟨x1, x2⟩
      have hx2 : x2 = 0 := hx
      subst hx2
      have hnx : ‖(x1, (0 : ℂ))‖ = ‖x1‖ := by
        rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
      rw [one_mul, neg_one_mul, hnx]
      change ‖(prodSemigroup (ofBoundedComplex ((-2 : ℂ) • 1 + Dynamics.lpOneBackwardShift))
        (ofBoundedComplex (1 : ℂ →L[ℂ] ℂ))).realOperator t (x1, (0 : ℂ))‖ ≤ Real.exp (-t) * ‖x1‖
      rw [prodSemigroup_realOperator_apply, map_zero, Prod.norm_mk, norm_zero,
        max_eq_left (norm_nonneg _)]
      exact hS₁_decay t ht x1⟩,
    ⟨1, le_rfl, 1, zero_lt_one, fun t ht x hx ↦ by
      rcases x with ⟨x1, x2⟩
      have hx1 : x1 = 0 := hx
      subst hx1
      have hnx : ‖((0 : Lp1C), x2)‖ = ‖x2‖ := by
        rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
      rw [one_mul, one_mul, hnx, dichotomyWitness_realOperator_apply ht, map_zero, smul_zero,
        Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_mul, Complex.norm_exp_ofReal]⟩⟩

/-- **Erratum 4 counterexample (`lem:rel_mixed`, `cor:rel_dense`)**: on `ℓ¹(ℕ, ℂ) × ℂ` with
`S(t)(y, z) = (e^{-2t} exp(t B) y, e^t z)`, `HasExponentialDichotomy S Xs Xu` holds, yet
`‖S(t)(xs + xu)‖ → +∞` for every `xs ∈ Xs` and `xu ∈ Xu \ {0}`, and no trajectory in `X` is
relatively chaotic. -/
theorem erratum_exponentialDichotomy_counterexample :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (S : StronglyContinuousSemigroup X) (Xs Xu : Submodule ℝ X),
      HasExponentialDichotomy S Xs Xu ∧
      (∀ xs ∈ Xs, ∀ xu ∈ Xu, xu ≠ 0 →
        Filter.Tendsto (fun t : ℝ ↦ ‖S.realOperator t (xs + xu)‖) Filter.atTop Filter.atTop) ∧
      (∀ x : X, ¬ IsRelativelyChaoticTrajectory S x 0) ∧
      ¬ IsRelativelyChaoticSemigroup S 0 :=
  ⟨Lp1C × ℂ, inferInstance, inferInstance, inferInstance,
    dichotomyWitnessSemigroup, dichotomyWitnessXs, dichotomyWitnessXu,
    dichotomyWitness_hasExponentialDichotomy,
    fun _ hxs _ hxu hxu_ne ↦
      tendsto_norm_atTop_of_hasExponentialDichotomy dichotomyWitness_hasExponentialDichotomy
        hxs hxu hxu_ne,
    not_isRelativelyChaoticTrajectory_of_hasExponentialDichotomy
      dichotomyWitness_hasExponentialDichotomy,
    not_isRelativelyChaoticSemigroup_of_hasExponentialDichotomy
      dichotomyWitness_hasExponentialDichotomy⟩

/-- **Erratum 4 proof-formula counterexample (`lem:no_hypercyclic`)**: on `ℓ¹(ℕ, ℂ) × ℂ` with
`S(t)(y, z) = (e^{-2t} exp(t B) y, e^t z)`, `HasExponentialDichotomy S Xs Xu` holds, yet there
exists `xs ∈ Xs` whose forward orbit under `S` has dense linear span in `Xs` (refuting the
proof claim that `T(t) xs = e^{-ωs t} xs` confines orbits to a 1D line in `Xs`). -/
theorem erratum_no_hypercyclic_formula_counterexample :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (S : StronglyContinuousSemigroup X) (Xs Xu : Submodule ℝ X),
      HasExponentialDichotomy S Xs Xu ∧
      ∃ xs : Xs, Dense (Submodule.span ℝ
        {w : Xs | ∃ t : ℝ, 0 ≤ t ∧ S.realOperator t xs = (w : X)} : Set Xs) := by
  let +nondep : NormedAlgebra ℚ (Lp1C →L[ℂ] Lp1C) := .restrictScalars ℚ ℂ _
  let B : Lp1C →L[ℂ] Lp1C := Dynamics.lpOneBackwardShift
  obtain ⟨y₀, hy₀⟩ :=
    Dynamics.isHypercyclic_iff.mp (Dynamics.isHypercyclic_exp_lpOneBackwardShift one_ne_zero)
  rw [one_smul] at hy₀
  let xs : dichotomyWitnessXs := ⟨(y₀, 0), rfl⟩
  refine ⟨Lp1C × ℂ, inferInstance, inferInstance, inferInstance,
    dichotomyWitnessSemigroup, dichotomyWitnessXs, dichotomyWitnessXu,
    dichotomyWitness_hasExponentialDichotomy, xs, ?_⟩
  let ι : Lp1C →L[ℝ] dichotomyWitnessXs :=
    { toFun := fun y ↦ ⟨(y, 0), rfl⟩
      map_add' := fun a b ↦ Subtype.ext (by ext <;> simp)
      map_smul' := fun r a ↦ Subtype.ext (by ext <;> simp)
      cont := Continuous.subtype_mk (continuous_id.prodMk continuous_const) _ }
  have hι_surj : Function.Surjective ι := fun ⟨⟨y, z⟩, hz⟩ ↦ by
    have hz0 : z = 0 := hz
    subst hz0
    exact ⟨y, rfl⟩
  have hpow_mem : ∀ n : ℕ,
      ι ((NormedSpace.exp B ^ n) y₀) ∈
        Submodule.span ℝ {w : dichotomyWitnessXs |
          ∃ t : ℝ, 0 ≤ t ∧ dichotomyWitnessSemigroup.realOperator t xs = (w : Lp1C × ℂ)} := by
    intro n
    have hexp_pow : ∀ u : Lp1C, (NormedSpace.exp B ^ n) u = (NormedSpace.exp ((n : ℂ) • B)) u := by
      intro u
      induction n generalizing u with
      | zero => simp [ContinuousLinearMap.one_def]
      | succ n ih =>
        rw [pow_succ (NormedSpace.exp B) n, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply, ih ((NormedSpace.exp B) u)]
        have hcomm : Commute ((n : ℂ) • B) B := (Commute.refl B).smul_left (n : ℂ)
        have hadd : ((n + 1 : ℕ) : ℂ) • B = (n : ℂ) • B + B := by
          push_cast; rw [add_smul, one_smul]
        rw [hadd, NormedSpace.exp_add_of_commute hcomm, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply]
    let wₙ : dichotomyWitnessXs :=
      ⟨dichotomyWitnessSemigroup.realOperator (n : ℝ) xs, by
        change (dichotomyWitnessSemigroup.realOperator (n : ℝ) (y₀, 0)).2 = 0
        rw [dichotomyWitness_realOperator_apply (Nat.cast_nonneg n), mul_zero]⟩
    have hwₙ_span : wₙ ∈ Submodule.span ℝ {w : dichotomyWitnessXs |
        ∃ t : ℝ, 0 ≤ t ∧ dichotomyWitnessSemigroup.realOperator t xs = (w : Lp1C × ℂ)} :=
      Submodule.subset_span ⟨(n : ℝ), Nat.cast_nonneg n, rfl⟩
    have hsmul : ι ((NormedSpace.exp B ^ n) y₀) = Real.exp (2 * (n : ℝ)) • wₙ := by
      apply Subtype.ext
      rw [SetLike.val_smul, Prod.smul_mk]
      change ((NormedSpace.exp B ^ n) y₀, (0 : ℂ)) =
        (Real.exp (2 * (n : ℝ)) • (dichotomyWitnessSemigroup.realOperator (n : ℝ) (y₀, 0)).1,
         Real.exp (2 * (n : ℝ)) • (dichotomyWitnessSemigroup.realOperator (n : ℝ) (y₀, 0)).2)
      rw [dichotomyWitness_realOperator_apply (Nat.cast_nonneg n), mul_zero, smul_zero,
        hexp_pow y₀]
      refine Prod.ext ?_ rfl
      change (NormedSpace.exp ((n : ℂ) • B)) y₀ =
        Real.exp (2 * (n : ℝ)) •
          (Complex.exp (-2 * (n : ℂ)) • (NormedSpace.exp ((n : ℂ) • B)) y₀)
      rw [← smul_assoc, Complex.real_smul,
        show (Real.exp (2 * (n : ℝ)) : ℂ) * Complex.exp (-2 * (n : ℂ)) = 1 by
          rw [show (Real.exp (2 * (n : ℝ)) : ℂ) = Complex.exp ((2 * (n : ℝ) : ℝ) : ℂ) by
              rw [Complex.ofReal_exp],
            show (-2 * (n : ℂ)) = ((-2 * (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
            ← Complex.exp_add]
          simp,
        one_smul]
    rw [hsmul]
    exact Submodule.smul_mem _ _ hwₙ_span
  have hdense : Dense (Set.range (fun n : ℕ ↦ (NormedSpace.exp B ^ n) y₀)) :=
    Dynamics.isHypercyclicVector_iff.mp hy₀
  have hrange : Dense (Set.range fun n : ℕ ↦ ι ((NormedSpace.exp B ^ n) y₀)) :=
    hι_surj.denseRange.comp hdense ι.continuous
  refine hrange.mono ?_
  rintro _ ⟨n, rfl⟩
  exact hpow_mem n

/-- **Strictness of the chaos hierarchy (`thm:strictness`)**: there exists a $C_0$-semigroup on a
separable complex Banach space that is chaotic relative to `0`, yet is neither hypercyclic nor
has dense periodic points (and in particular is not Devaney chaotic). -/
theorem exists_relativelyChaotic_not_devaneyChaotic :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : TopologicalSpace.SeparableSpace X) (S : StronglyContinuousSemigroup X),
      IsRelativelyChaoticSemigroup S 0 ∧
      ¬ IsHypercyclicSemigroup S ∧
      ¬ Dense (periodicPoints S) ∧
      ¬ IsDevaneyChaoticSemigroup S := by
  let +nondep : NormedAlgebra ℚ (ℂ →L[ℂ] ℂ) := .restrictScalars ℚ ℂ _
  have : TopologicalSpace.SeparableSpace Lp1C := Dynamics.separableSpace_lpOne
  have : Nontrivial Lp1C :=
    ⟨⟨lp.single 1 0 1, 0, fun h ↦ by simpa using congrArg (fun z : Lp1C ↦ z 0) h⟩⟩
  let S₁ : StronglyContinuousSemigroup ℂ := ofBoundedComplex (-(1 : ℂ →L[ℂ] ℂ))
  let S₂ : StronglyContinuousSemigroup Lp1C :=
    ofBoundedComplex ((2 : ℂ) • (Dynamics.lpOneBackwardShift : Lp1C →L[ℂ] Lp1C))
  let S : StronglyContinuousSemigroup (ℂ × Lp1C) := prodSemigroup S₁ S₂
  have hS₁_eq : ∀ t : ℝ, 0 ≤ t → ∀ z : ℂ, S₁.realOperator t z = Complex.exp (-t : ℂ) * z := by
    intro t ht z
    have hexp1 : NormedSpace.exp ((-t : ℂ) • (1 : ℂ →L[ℂ] ℂ)) =
        Complex.exp (-t : ℂ) • (1 : ℂ →L[ℂ] ℂ) := by
      rw [← Algebra.algebraMap_eq_smul_one,
        ← NormedSpace.algebraMap_exp_comm (𝔸 := ℂ →L[ℂ] ℂ) (-t : ℂ),
        ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one]
    rw [ofBoundedComplex_realOperator_apply _ ht z, smul_neg, ← neg_smul, hexp1]
    rfl
  have hS₂_hc : IsHypercyclicSemigroup S₂ :=
    isHypercyclicSemigroup_ofBoundedComplex
      (Dynamics.isHypercyclic_exp_lpOneBackwardShift (by norm_num : (2 : ℂ) ≠ 0))
  have hHC₂_dense :
      Dense {y : Lp1C | Dense {w : Lp1C | ∃ t : ℝ, 0 ≤ t ∧ S₂.realOperator t y = w}} :=
    dense_hypercyclicVectors_of_isHypercyclicSemigroup hS₂_hc
  have hS_rc : IsRelativelyChaoticSemigroup S 0 := by
    rw [isRelativelyChaoticSemigroup_iff]
    have hprod_dense :
        Dense ((Set.univ : Set ℂ) ×ˢ
          {y : Lp1C | Dense {w : Lp1C | ∃ t : ℝ, 0 ≤ t ∧ S₂.realOperator t y = w}}) :=
      dense_univ.prod hHC₂_dense
    refine hprod_dense.mono ?_
    rintro ⟨z, y⟩ ⟨_, hy⟩
    have hy_irr : IsIrregularVector S₂ y := isIrregularVector_of_hypercyclicVector hy
    rw [mem_relativelyChaoticSet_iff, isRelativelyChaoticTrajectory_iff_forall_exists]
    rw [isIrregularVector_iff_forall_exists] at hy_irr
    refine ⟨fun ε hε T ↦ ?_, fun R T ↦ ?_⟩
    · have hz_lim : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t) * ‖z‖) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const ‖z‖
      obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp (hz_lim.eventually (gt_mem_nhds hε))
      obtain ⟨t, htT, hlt⟩ := hy_irr.1 ε hε (max (max T T₁) 0)
      have ht0 : 0 ≤ t := (le_max_right _ 0).trans htT
      have htT₁ : T₁ ≤ t := (le_max_right T T₁).trans ((le_max_left _ 0).trans htT)
      refine ⟨t, (le_max_left T T₁).trans ((le_max_left _ 0).trans htT), ?_⟩
      rw [deviation_zero_right, prodSemigroup_realOperator_apply, Prod.norm_mk, max_lt_iff]
      refine ⟨?_, hlt⟩
      rw [hS₁_eq t ht0 z, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      exact hT₁ t htT₁
    · obtain ⟨t, htT, hgt⟩ := hy_irr.2 R (max T 0)
      refine ⟨t, (le_max_left T 0).trans htT, ?_⟩
      rw [deviation_zero_right, prodSemigroup_realOperator_apply, Prod.norm_mk]
      exact hgt.trans_le (le_max_right _ _)
  have hS_not_hc : ¬ IsHypercyclicSemigroup S := by
    rintro ⟨⟨z, y⟩, hxy⟩
    have hU_open : IsOpen {w : ℂ × Lp1C | ‖z‖ < ‖w.1‖} :=
      isOpen_Ioi.preimage (continuous_norm.comp continuous_fst)
    have hU_ne : ({w : ℂ × Lp1C | ‖z‖ < ‖w.1‖}).Nonempty := by
      refine ⟨(((‖z‖ + 1 : ℝ) : ℂ), (0 : Lp1C)), ?_⟩
      change ‖z‖ < ‖((‖z‖ + 1 : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    obtain ⟨_, htU, ⟨t, ht0, rfl⟩⟩ := hxy.inter_open_nonempty _ hU_open hU_ne
    change ‖z‖ < ‖(S.realOperator t (z, y)).1‖ at htU
    rw [prodSemigroup_realOperator_apply, hS₁_eq t ht0 z, norm_mul, ← Complex.ofReal_neg,
      Complex.norm_exp_ofReal] at htU
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht0)
    have hle : Real.exp (-t) * ‖z‖ ≤ ‖z‖ := mul_le_of_le_one_left (norm_nonneg z) hexp_le
    linarith
  have hS_not_per : ¬ Dense (periodicPoints S) := by
    intro hper
    have hU_open : IsOpen {w : ℂ × Lp1C | w.1 ≠ 0} :=
      isOpen_ne.preimage continuous_fst
    have hU_ne : ({w : ℂ × Lp1C | w.1 ≠ 0}).Nonempty := ⟨(1, 0), one_ne_zero⟩
    obtain ⟨⟨z, y⟩, hz_ne, t₀, ht₀, hfix⟩ := hper.inter_open_nonempty _ hU_open hU_ne
    have hz_eq : Complex.exp (-t₀ : ℂ) * z = z := by
      have h1 := congrArg Prod.fst hfix
      simpa [S, hS₁_eq t₀ ht₀.le z] using h1
    have hnorm_eq : Real.exp (-t₀) * ‖z‖ = ‖z‖ := by
      have h1 := congrArg norm hz_eq
      rwa [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal] at h1
    have hexp_lt : Real.exp (-t₀) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht₀)
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hlt : Real.exp (-t₀) * ‖z‖ < ‖z‖ := mul_lt_of_lt_one_left hz_pos hexp_lt
    linarith
  exact ⟨ℂ × Lp1C, inferInstance, inferInstance, inferInstance, inferInstance, S,
    hS_rc, hS_not_hc, hS_not_per, fun hD ↦ hS_not_hc hD.1⟩

end ExponentialDichotomyAndStrictness

end Papers.arxiv_2602_11009

end
