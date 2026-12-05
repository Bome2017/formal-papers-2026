module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, Thi Kim Quy Ngo, Benjamin
   Wacker, "On a Generalized Compartment Model for Ethanol Metabolism in the Human Body",
   arXiv:2606.30439, https://arxiv.org/abs/2606.30439. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.Stability
public import Papers.arxiv_2606_30439.DiscretePositivity

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Discrete-Time LaSalle Invariance and Global Asymptotic Stability

Formalization of discrete-time LaSalle invariance and quadratic Lyapunov stability establishing
local and global asymptotic stability of `(0, 0, 0)` for the forward-Euler discrete ethanol model
of Manh Tuan Hoang, Thi Kim Quy Ngo, and Benjamin Wacker (`arXiv:2606.30439`) without requiring
`0 < f'(0)`.

## Main declarations

- `discrete_lasalle_tendsto_of_compact_invariant`: discrete-time LaSalle invariance principle on a
  compact positively invariant set.
- `discreteLyapunov`, `discreteLyapunovDiff`, `discreteLyapunovDiff_eq`,
  `discreteLyapunovDiff_nonpos`, `discreteLyapunov_step_le`, `discreteLyapunovDiff_eq_zero_iff`,
  `eq_zero_of_forall_discreteLyapunovDiff_eq_zero`: quadratic Lyapunov function `(A + B + C)^2`,
  exact one-step variation, nonpositivity, `ΔV = 0 ↔ C = 0`, and invariant-set triviality.
- `discreteEthanolStep_lyapunovStableIn_sublevel`, `discreteEthanolStep_tendsto_zero_lasalle`,
  `discreteEthanolStep_gas_lasalle`, `discreteEthanolStep_las_orthant`,
  `discreteEthanolStep_gas_orthant_lasalle`: sublevel and orthant Lyapunov stability, local
  asymptotic stability, and global asymptotic stability without `0 < f'`.
- `discreteEthanolStep_gas_orthant_michaelisMenten`, `quotientRateMin_tableRate4_eq_zero`,
  `discreteEthanolStep_gas_orthant_tableRate4`: orthant GAS specializations including `f'(0) = 0`.

## Source correspondence

- Source: `HoangMT_July2026_Updated.tex` (`arXiv:2606.30439`).
- Section 3, Theorem 3.5 (`\label{Theorem6new}`, lines 656–686):
  `\eqref{eq:GASnew}`, LaSalle invariance (lines 679–684), and sublevel/orthant LAS & GAS.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Real Set
open scoped Topology

namespace Papers.arxiv_2606_30439

/-! ## Discrete-Time LaSalle Invariance Principle on Compact Invariant Sets -/

section DiscreteLaSallePrinciple

/-- Continuity of all iterates `T^[m]` on a positively invariant set `K` whenever `T` is continuous
on `K`. -/
private lemma continuousOn_iterate_of_mapsTo {X : Type*} [TopologicalSpace X]
    {T : X → X} {K : Set X} (hK_inv : Set.MapsTo T K K) (hT_cont : ContinuousOn T K) :
    ∀ m : ℕ, ContinuousOn (T^[m]) K
  | 0 => continuousOn_id
  | m + 1 => by
    have heq : T^[m + 1] = T ∘ T^[m] := Function.iterate_succ' T m
    rw [heq]
    exact hT_cont.comp (continuousOn_iterate_of_mapsTo hK_inv hT_cont m) (hK_inv.iterate m)

/-- **Discrete-time LaSalle invariance principle** on a compact positively invariant set `K`: if
`T` and `V` are continuous on `K`, `V (T y) ≤ V y` for all `y ∈ K`, and `xstar` is the only point
of `K` whose forward orbit keeps `V` constant, then every trajectory starting in `K` converges to
`xstar`. -/
theorem discrete_lasalle_tendsto_of_compact_invariant {X : Type*} [PseudoMetricSpace X]
    {T : X → X} {K : Set X} {V : X → ℝ} {xstar : X}
    (hK_comp : IsCompact K) (hK_inv : Set.MapsTo T K K)
    (hT_cont : ContinuousOn T K) (hV_cont : ContinuousOn V K)
    (hV_dec : ∀ y ∈ K, V (T y) ≤ V y)
    (hinv : ∀ y ∈ K, (∀ k : ℕ, V (T (T^[k] y)) = V (T^[k] y)) → y = xstar) :
    ∀ x ∈ K, Tendsto (fun n : ℕ ↦ T^[n] x) atTop (𝓝 xstar) := by
  intro x hx
  have hV_anti : Antitone (fun n : ℕ ↦ V (T^[n] x)) :=
    antitone_nat_of_succ_le fun n ↦ by
      rw [Function.iterate_succ_apply']
      exact hV_dec _ (hK_inv.iterate n hx)
  obtain ⟨z, _, hz_min⟩ := hK_comp.exists_isMinOn ⟨x, hx⟩ hV_cont
  have hV_bdd : BddBelow (Set.range (fun n : ℕ ↦ V (T^[n] x))) :=
    ⟨V z, by rintro _ ⟨n, rfl⟩; exact hz_min (hK_inv.iterate n hx)⟩
  have hV_lim : Tendsto (fun n : ℕ ↦ V (T^[n] x)) atTop (𝓝 (⨅ n : ℕ, V (T^[n] x))) :=
    tendsto_atTop_ciInf hV_anti hV_bdd
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨φ, hφ_mono, hφ_ge⟩ :=
    extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hfreq)
  obtain ⟨y, hy, τ, hτ_mono, hτ_lim⟩ :=
    hK_comp.tendsto_subseq (fun k ↦ hK_inv.iterate (φ k) hx)
  let ψ : ℕ → ℕ := φ ∘ τ
  have hψ_mono : StrictMono ψ := hφ_mono.comp hτ_mono
  have hdist_lim : Tendsto (fun k ↦ dist (T^[ψ k] x) xstar) atTop (𝓝 (dist y xstar)) :=
    ((continuous_id.dist continuous_const).tendsto y).comp hτ_lim
  have hdist_ge : ε ≤ dist y xstar :=
    ge_of_tendsto hdist_lim (Eventually.of_forall fun k ↦ hφ_ge (τ k))
  have hy_ne : y ≠ xstar := fun hy_eq ↦ by
    rw [hy_eq, dist_self] at hdist_ge
    linarith
  have hVy_const : ∀ m : ℕ, V (T^[m] y) = ⨅ n : ℕ, V (T^[n] x) := by
    intro m
    have hψ_within : Tendsto (fun k ↦ T^[ψ k] x) atTop (𝓝[K] y) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hτ_lim
        (Eventually.of_forall fun k ↦ hK_inv.iterate (ψ k) hx)
    have hTm_lim : Tendsto (fun k ↦ T^[m] (T^[ψ k] x)) atTop (𝓝 (T^[m] y)) :=
      (continuousOn_iterate_of_mapsTo hK_inv hT_cont m y hy).tendsto.comp hψ_within
    have hTm_within : Tendsto (fun k ↦ T^[m] (T^[ψ k] x)) atTop (𝓝[K] (T^[m] y)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hTm_lim
        (Eventually.of_forall fun k ↦ hK_inv.iterate m (hK_inv.iterate (ψ k) hx))
    have hVTm_lim : Tendsto (fun k ↦ V (T^[m] (T^[ψ k] x))) atTop (𝓝 (V (T^[m] y))) :=
      (hV_cont (T^[m] y) (hK_inv.iterate m hy)).tendsto.comp hTm_within
    have hVTm_lim' : Tendsto (fun k ↦ V (T^[m] (T^[ψ k] x))) atTop
        (𝓝 (⨅ n : ℕ, V (T^[n] x))) := by
      have hcomp : Tendsto (fun k ↦ V (T^[ψ k + m] x)) atTop (𝓝 (⨅ n : ℕ, V (T^[n] x))) :=
        hV_lim.comp ((tendsto_add_atTop_nat m).comp hψ_mono.tendsto_atTop)
      exact hcomp.congr fun k ↦ by
        rw [add_comm, Function.iterate_add_apply]
    exact tendsto_nhds_unique hVTm_lim hVTm_lim'
  have hy_eq : y = xstar := hinv y hy fun k ↦ by
    rw [← Function.iterate_succ_apply' T k y, hVy_const (k + 1), hVy_const k]
  exact hy_ne hy_eq

end DiscreteLaSallePrinciple

/-! ## Discrete Quadratic Lyapunov Function and One-Step Variation -/

section DiscreteLyapunov

/-- Discrete quadratic Lyapunov function `V(A, B, C) = (A + B + C) ^ 2` on
`EuclideanSpace ℝ (Fin 3)`. -/
def discreteLyapunov (x : EuclideanSpace ℝ (Fin 3)) : ℝ := (totalEthanol x) ^ 2

/-- Defining equality for `discreteLyapunov`. -/
theorem discreteLyapunov_def (x : EuclideanSpace ℝ (Fin 3)) :
    discreteLyapunov x = (totalEthanol x) ^ 2 := rfl

@[simp, grind =]
theorem discreteLyapunov_zero : discreteLyapunov 0 = 0 := by
  rw [discreteLyapunov_def, totalEthanol_zero, zero_pow two_ne_zero]

/-- `discreteLyapunov x` is everywhere nonnegative. -/
theorem discreteLyapunov_nonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ discreteLyapunov x :=
  sq_nonneg (totalEthanol x)

/-- `discreteLyapunov` is continuous on `EuclideanSpace ℝ (Fin 3)`. -/
theorem continuous_discreteLyapunov : Continuous discreteLyapunov :=
  continuous_totalEthanol.pow 2

/-- On `ODE.nonnegOrthant (Fin 3)`, `discreteLyapunov x = 0` if and only if `x = 0`. -/
theorem discreteLyapunov_eq_zero_iff {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ ODE.nonnegOrthant (Fin 3)) : discreteLyapunov x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, discreteLyapunov_zero]⟩
  have hsum : totalEthanol x = 0 := sq_eq_zero_iff.mp h
  have hnorm : ‖x‖ ≤ 0 := (norm_le_totalEthanol hx).trans_eq hsum
  exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg x))

/-- One-step variation `ΔV(x) = V(x_{n+1}) - V(x_n)` of `discreteLyapunov` along
`discreteEthanolStep`. -/
noncomputable def discreteLyapunovDiff (a b Δt : ℝ) (f : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  discreteLyapunov (discreteEthanolStep a b Δt f x) - discreteLyapunov x

/-- Defining equality for `discreteLyapunovDiff`. -/
theorem discreteLyapunovDiff_def (a b Δt : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    discreteLyapunovDiff a b Δt f x =
      discreteLyapunov (discreteEthanolStep a b Δt f x) - discreteLyapunov x := rfl

/-- Exact one-step Lyapunov variation identity:
`ΔV(x) = -Δt * f (x 2) * (totalEthanol (x_{n+1}) + totalEthanol x)`. -/
theorem discreteLyapunovDiff_eq (a b Δt : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    discreteLyapunovDiff a b Δt f x =
      -Δt * f (x 2) * (totalEthanol (discreteEthanolStep a b Δt f x) + totalEthanol x) := by
  rw [discreteLyapunovDiff_def, discreteLyapunov_def, discreteLyapunov_def,
    totalEthanol_discreteEthanolStep]
  ring

/-- Nonpositivity of the one-step Lyapunov variation `ΔV(x) ≤ 0` on `ethanolSublevel S₀` for
`0 < a`, `0 < b`, `IsMetabolismRate f`, `HasDerivWithinAt f f' (Set.Ici 0) 0`, and
`IsAdmissibleStepSize a b f f' S₀ Δt`. -/
theorem discreteLyapunovDiff_nonpos {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0)
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) (hx : x ∈ ethanolSublevel S₀) :
    discreteLyapunovDiff a b Δt f x ≤ 0 := by
  rw [discreteLyapunovDiff_eq]
  have hf2 : 0 ≤ f (x 2) := hf.nonneg (ODE.mem_nonnegOrthant_iff.mp hx.1 2)
  have hsum : 0 ≤ totalEthanol (discreteEthanolStep a b Δt f x) + totalEthanol x :=
    add_nonneg (totalEthanol_nonneg (discreteEthanolStep_mem_nonnegOrthant ha hb hf hdf hΔt hx))
      (totalEthanol_nonneg hx.1)
  nlinarith [mul_nonneg hΔt.pos.le hf2]

/-- One-step monotonicity `discreteLyapunov (x_{n+1}) ≤ discreteLyapunov x` on `ethanolSublevel S₀`
for `0 < a`, `0 < b`, `IsMetabolismRate f`, `HasDerivWithinAt f f' (Set.Ici 0) 0`, and
`IsAdmissibleStepSize a b f f' S₀ Δt`. -/
theorem discreteLyapunov_step_le {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0)
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) (hx : x ∈ ethanolSublevel S₀) :
    discreteLyapunov (discreteEthanolStep a b Δt f x) ≤ discreteLyapunov x :=
  sub_nonpos.mp (discreteLyapunovDiff_nonpos ha hb hf hdf hΔt hx)

/-- Exact vanishing characterization of the one-step Lyapunov variation: on `ethanolSublevel S₀`,
for `0 < a`, `0 < b`, `IsMetabolismRate f`, `HasDerivWithinAt f f' (Set.Ici 0) 0`, and
`IsAdmissibleStepSize a b f f' S₀ Δt`, `ΔV(x) = 0 ↔ x 2 = 0`. -/
theorem discreteLyapunovDiff_eq_zero_iff {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0)
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) (hx : x ∈ ethanolSublevel S₀) :
    discreteLyapunovDiff a b Δt f x = 0 ↔ x 2 = 0 := by
  rw [discreteLyapunovDiff_eq]
  refine ⟨fun h ↦ ?_, fun hx2 ↦ by rw [hx2, hf.map_zero, mul_zero, zero_mul]⟩
  have hx2_nn : 0 ≤ x 2 := ODE.mem_nonnegOrthant_iff.mp hx.1 2
  rcases mul_eq_zero.mp h with hprod | hsum
  · rcases mul_eq_zero.mp hprod with hnegΔt | hf2
    · exact absurd (neg_eq_zero.mp hnegΔt) hΔt.pos.ne'
    · exact (hf.eq_zero_iff hx2_nn).mp hf2
  · have hstep_nn : 0 ≤ totalEthanol (discreteEthanolStep a b Δt f x) :=
      totalEthanol_nonneg (discreteEthanolStep_mem_nonnegOrthant ha hb hf hdf hΔt hx)
    have hx_tot0 : totalEthanol x = 0 := by linarith [totalEthanol_nonneg hx.1]
    exact le_antisymm ((coord_le_totalEthanol hx.1 2).trans_eq hx_tot0) hx2_nn

/-- Triviality of the largest positively invariant subset in `{x ∈ ethanolSublevel S₀ | ΔV(x) = 0}`:
if `ΔV(x_k) = 0` for all `k : ℕ` along an orbit starting at `y ∈ ethanolSublevel S₀`, then `y = 0`.
-/
theorem eq_zero_of_forall_discreteLyapunovDiff_eq_zero {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    {y : EuclideanSpace ℝ (Fin 3)} (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0)
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) (hy : y ∈ ethanolSublevel S₀)
    (hdiff : ∀ k : ℕ,
      discreteLyapunovDiff a b Δt f ((discreteEthanolStep a b Δt f)^[k] y) = 0) :
    y = 0 := by
  have hmem : ∀ k : ℕ, (discreteEthanolStep a b Δt f)^[k] y ∈ ethanolSublevel S₀ :=
    discrete_iterate_mem_ethanolSublevel ha hb hf hdf hΔt hy
  have hcoord2 : ∀ k : ℕ, ((discreteEthanolStep a b Δt f)^[k] y) 2 = 0 := fun k ↦
    (discreteLyapunovDiff_eq_zero_iff ha hb hf hdf hΔt (hmem k)).mp (hdiff k)
  have hy2 : y 2 = 0 := by simpa only [Function.iterate_zero_apply] using hcoord2 0
  have hT2 : discreteEthanolStep a b Δt f y 2 = 0 := by
    simpa only [Function.iterate_one] using hcoord2 1
  have hTT2 : discreteEthanolStep a b Δt f (discreteEthanolStep a b Δt f y) 2 = 0 := by
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using hcoord2 2
  have hy1 : y 1 = 0 := by
    rw [discreteEthanolStep_apply_two, hy2, hf.map_zero] at hT2
    have hmul : b * Δt * y 1 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_pos hb hΔt.pos).ne'
  have hT1 : discreteEthanolStep a b Δt f y 1 = 0 := by
    rw [discreteEthanolStep_apply_two, hT2, hf.map_zero] at hTT2
    have hmul : b * Δt * discreteEthanolStep a b Δt f y 1 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_pos hb hΔt.pos).ne'
  have hy0 : y 0 = 0 := by
    rw [discreteEthanolStep_apply_one, hy1, hy2] at hT1
    have hmul : a * Δt * y 0 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (mul_pos ha hΔt.pos).ne'
  ext i; fin_cases i
  · exact hy0
  · exact hy1
  · exact hy2

end DiscreteLyapunov

/-! ## Stability, Local Asymptotic Stability, and GAS Without Lower Quotient Positivity -/

section DiscreteLaSalleGAS

/-- **Lyapunov stability on `ethanolSublevel S₀`**: for `0 < a`, `0 < b`, `IsMetabolismRate f`,
`HasDerivWithinAt f f' (Set.Ici 0) 0`, and `IsAdmissibleStepSize a b f f' S₀ Δt` (without
requiring `0 < f'`), the origin `0` is discrete-time Lyapunov stable relative to
`ethanolSublevel S₀`, via `‖x_n‖ ≤ totalEthanol x_n ≤ totalEthanol x_0 ≤ 3 * ‖x_0‖`. -/
theorem discreteEthanolStep_lyapunovStableIn_sublevel {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0)
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) :
    Dynamics.IsDiscreteLyapunovStableIn (discreteEthanolStep a b Δt f)
      (ethanolSublevel S₀) 0 := by
  rw [Dynamics.isDiscreteLyapunovStableIn_iff_norm]
  intro ε hε
  refine ⟨ε / 3, by linarith, fun x hx hnorm n ↦ ?_⟩
  rw [sub_zero] at hnorm ⊢
  have hiter_nn := discrete_iterate_mem_nonnegOrthant ha hb hf hdf hΔt hx n
  have hmono : totalEthanol ((discreteEthanolStep a b Δt f)^[n] x) ≤ totalEthanol x := by
    simpa only [Function.iterate_zero_apply] using
      antitone_discrete_iterate_totalEthanol ha hb hf hdf hΔt hx (Nat.zero_le n)
  have hbound : totalEthanol x ≤ 3 * ‖x‖ := by
    simpa only [abs_of_nonneg (totalEthanol_nonneg hx.1)] using
      abs_totalEthanol_le_three_mul_norm x
  calc ‖(discreteEthanolStep a b Δt f)^[n] x‖
      ≤ totalEthanol ((discreteEthanolStep a b Δt f)^[n] x) := norm_le_totalEthanol hiter_nn
    _ ≤ totalEthanol x := hmono
    _ ≤ 3 * ‖x‖ := hbound
    _ < ε := by linarith

/-- **LaSalle attractivity on `ethanolSublevel S₀`**: for `0 < a`, `0 < b`, `IsMetabolismRate f`,
`HasDerivWithinAt f f' (Set.Ici 0) 0`, and `IsAdmissibleStepSize a b f f' S₀ Δt` (without
requiring `0 < quotientRateMin f f' S₀` or `0 < f'`), every discrete trajectory starting in
`ethanolSublevel S₀` converges to `0`. -/
theorem discreteEthanolStep_tendsto_zero_lasalle {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0)
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) (hx₀ : x₀ ∈ ethanolSublevel S₀) :
    Tendsto (fun n : ℕ ↦ (discreteEthanolStep a b Δt f)^[n] x₀) atTop (𝓝 0) :=
  discrete_lasalle_tendsto_of_compact_invariant
    (isCompact_ethanolSublevel S₀)
    (fun _ hx ↦ discreteEthanolStep_mem_ethanolSublevel ha hb hf hdf hΔt hx)
    ((continuousOn_discreteEthanolStep a b Δt hf.continuousOn).mono fun _ hx ↦ hx.1)
    continuous_discreteLyapunov.continuousOn
    (fun _ hy ↦ discreteLyapunov_step_le ha hb hf hdf hΔt hy)
    (fun _ hy hconst ↦
      eq_zero_of_forall_discreteLyapunovDiff_eq_zero ha hb hf hdf hΔt hy fun k ↦
        sub_eq_zero.mpr (hconst k))
    x₀ hx₀

/-- **Global asymptotic stability on `ethanolSublevel S₀` via discrete LaSalle invariance**: for
`0 < a`, `0 < b`, `IsMetabolismRate f`, `HasDerivWithinAt f f' (Set.Ici 0) 0`, and
`IsAdmissibleStepSize a b f f' S₀ Δt` (without requiring `0 < quotientRateMin f f' S₀` or
`0 < f'`), the trivial equilibrium `0` is discrete-time globally asymptotically stable in
`ethanolSublevel S₀`. -/
theorem discreteEthanolStep_gas_lasalle {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0)
    (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (discreteEthanolStep a b Δt f)
      (ethanolSublevel S₀) 0 :=
  ⟨discreteEthanolStep_lyapunovStableIn_sublevel ha hb hf hdf hΔt,
    fun _ hx₀ ↦ discreteEthanolStep_tendsto_zero_lasalle ha hb hf hdf hΔt hx₀⟩

/-- **Relative orthant local asymptotic stability without `0 < f'`**: for `0 < a`, `0 < b`,
`IsMetabolismRate f`, `HasDerivWithinAt f f' (Set.Ici 0) 0`, `0 < S₀`, and
`IsAdmissibleStepSize a b f f' S₀ Δt` (without requiring `0 < f'`), the origin `0` is discrete-time
locally asymptotically stable relative to `ODE.nonnegOrthant (Fin 3)`. -/
theorem discreteEthanolStep_las_orthant {a b : ℝ} {f : ℝ → ℝ} {f' S₀ Δt : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0)
    (hS₀ : 0 < S₀) (hΔt : IsAdmissibleStepSize a b f f' S₀ Δt) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStableIn (discreteEthanolStep a b Δt f)
      (ODE.nonnegOrthant (Fin 3)) 0 := by
  have hball_mem : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (S₀ / 3) ∈ 𝓝 0 :=
    Metric.ball_mem_nhds 0 (by linarith)
  refine ⟨fun U hU ↦ ?_, Metric.ball 0 (S₀ / 3), hball_mem, fun x hx hxball ↦ ?_⟩
  · obtain ⟨V, hV, hUV⟩ := discreteEthanolStep_lyapunovStableIn_sublevel ha hb hf hdf hΔt U hU
    refine ⟨V ∩ Metric.ball 0 (S₀ / 3), Filter.inter_mem hV hball_mem, fun x hx hxV n ↦ ?_⟩
    have hnorm : ‖x‖ < S₀ / 3 := by simpa only [Metric.mem_ball, dist_zero_right] using hxV.2
    exact hUV x (mem_ethanolSublevel_of_norm_lt hx hnorm) hxV.1 n
  · have hnorm : ‖x‖ < S₀ / 3 := by simpa only [Metric.mem_ball, dist_zero_right] using hxball
    exact discreteEthanolStep_tendsto_zero_lasalle ha hb hf hdf hΔt
      (mem_ethanolSublevel_of_norm_lt hx hnorm)

/-- **Global-bound orthant GAS via discrete LaSalle invariance**: for `0 < a`, `0 < b`,
`IsMetabolismRate f`, and `HasDerivWithinAt f f' (Set.Ici 0) 0`, if `quotientRate f f'` admits a
uniform upper bound `M` on `[0, ∞)` and `0 < Δt ≤ min (1 / a) (1 / (b + M))` (without requiring
`0 < f'`), then `0` is discrete-time globally asymptotically stable on `ODE.nonnegOrthant (Fin 3)`.
-/
theorem discreteEthanolStep_gas_orthant_lasalle {a b : ℝ} {f : ℝ → ℝ} {f' M Δt : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hf : IsMetabolismRate f)
    (hdf : HasDerivWithinAt f f' (Set.Ici 0) 0)
    (hM : ∀ C ≥ 0, quotientRate f f' C ≤ M)
    (hΔt_pos : 0 < Δt) (hΔt_le : Δt ≤ min (1 / a) (1 / (b + M))) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn (discreteEthanolStep a b Δt f)
      (ODE.nonnegOrthant (Fin 3)) 0 := by
  have hΔt₁ : IsAdmissibleStepSize a b f f' 1 Δt :=
    isAdmissibleStepSize_of_global_bound hb hf hdf zero_le_one hM hΔt_pos hΔt_le
  have hlyap := (discreteEthanolStep_las_orthant ha hb hf hdf zero_lt_one hΔt₁).1
  refine ⟨hlyap, fun x₀ hx₀ ↦ ?_⟩
  have hΔt_x : IsAdmissibleStepSize a b f f' (totalEthanol x₀) Δt :=
    isAdmissibleStepSize_of_global_bound hb hf hdf (totalEthanol_nonneg hx₀) hM hΔt_pos hΔt_le
  exact discreteEthanolStep_tendsto_zero_lasalle ha hb hf hdf hΔt_x ⟨hx₀, le_rfl⟩

end DiscreteLaSalleGAS

/-! ## Concrete Specializations Including Degenerate Derivative `f'(0) = 0` -/

section ConcreteSpecializations

/-- Global asymptotic stability of `0` on `ODE.nonnegOrthant (Fin 3)` for the forward-Euler
Michaelis–Menten ethanol model (`0 < a, b, c, d`) whenever
`0 < Δt ≤ min (1 / a) (1 / (b + c / d))`. -/
theorem discreteEthanolStep_gas_orthant_michaelisMenten {a b c d Δt : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hΔt_pos : 0 < Δt) (hΔt_le : Δt ≤ min (1 / a) (1 / (b + c / d))) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (discreteEthanolStep a b Δt (michaelisMentenRate c d)) (ODE.nonnegOrthant (Fin 3)) 0 :=
  discreteEthanolStep_gas_orthant_lasalle ha hb
    (isMetabolismRate_michaelisMentenRate hc hd)
    (hasDerivAt_michaelisMentenRate_zero hd.ne').hasDerivWithinAt
    (fun C hC ↦ by
      rw [quotientRate_michaelisMentenRate]
      exact div_le_div_of_nonneg_left hc.le hd (le_add_of_nonneg_right hC))
    hΔt_pos hΔt_le

/-- For `tableRate4 α β` (`C ↦ α * C ^ 2 / (1 + β * C ^ 3)` with `0 < α, β`), the compact-interval
quotient minimum vanishes identically: `quotientRateMin (tableRate4 α β) 0 S₀ = 0` for all
`0 ≤ S₀`. -/
theorem quotientRateMin_tableRate4_eq_zero {α β S₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hS₀ : 0 ≤ S₀) :
    quotientRateMin (tableRate4 α β) 0 S₀ = 0 := by
  have hf := isMetabolismRate_tableRate4 hα hβ
  have hdf : HasDerivWithinAt (tableRate4 α β) 0 (Set.Ici 0) 0 :=
    (hasDerivAt_tableRate4_zero α β).hasDerivWithinAt
  have hle : quotientRateMin (tableRate4 α β) 0 S₀ ≤ 0 :=
    (deriv_zero_mem_Icc_quotientRateMin_max hf hdf hS₀).1
  have hge : 0 ≤ quotientRateMin (tableRate4 α β) 0 S₀ := by
    rcases (isLeast_quotientRateMin hf hdf hS₀).1 with ⟨C, hC, hCe⟩
    rw [← hCe]; exact quotientRate_nonneg hf hdf hC.1
  exact le_antisymm hle hge

/-- Global asymptotic stability of `0` on `ODE.nonnegOrthant (Fin 3)` for `tableRate4 α β`
(`0 < a, b, α, β`, where `f'(0) = 0` and `quotientRateMin = 0`) whenever
`0 < Δt ≤ min (1 / a) (1 / (b + max α (α / β)))`. -/
theorem discreteEthanolStep_gas_orthant_tableRate4 {a b α β Δt : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β)
    (hΔt_pos : 0 < Δt) (hΔt_le : Δt ≤ min (1 / a) (1 / (b + max α (α / β)))) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn
      (discreteEthanolStep a b Δt (tableRate4 α β)) (ODE.nonnegOrthant (Fin 3)) 0 := by
  refine discreteEthanolStep_gas_orthant_lasalle ha hb
    (isMetabolismRate_tableRate4 hα hβ)
    (hasDerivAt_tableRate4_zero α β).hasDerivWithinAt (fun C hC ↦ ?_) hΔt_pos hΔt_le
  by_cases hC0 : C = 0
  · rw [hC0, quotientRate_zero]
    exact le_trans hα.le (le_max_left _ _)
  · have hden : 0 < 1 + β * C ^ 3 :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hβ.le (pow_nonneg hC 3))
    have hq : quotientRate (tableRate4 α β) 0 C = α * C / (1 + β * C ^ 3) := by
      rw [quotientRate_of_ne_zero _ _ hC0, tableRate4_def, sq, ← mul_assoc, div_right_comm,
        mul_div_cancel_right₀ (α * C) hC0]
    rw [hq]
    rcases le_or_gt C 1 with hC1 | hC1
    · refine le_trans ?_ (le_max_left _ _)
      rw [div_le_iff₀ hden]
      have hC3 : 0 ≤ β * C ^ 3 := mul_nonneg hβ.le (pow_nonneg hC 3)
      nlinarith
    · refine le_trans ?_ (le_max_right _ _)
      rw [div_le_div_iff₀ hden hβ]
      have hsq : 1 ≤ C ^ 2 := by nlinarith
      have hcube : C ≤ C ^ 3 := by nlinarith [show C ^ 3 = C * C ^ 2 by ring]
      have hmul : α * β * C ≤ α * β * C ^ 3 :=
        mul_le_mul_of_nonneg_left hcube (mul_pos hα hβ).le
      linarith

end ConcreteSpecializations

end Papers.arxiv_2606_30439
