module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Levin, "The Levin Method for the
   Summation of One-dimensional and Multidimensional Infinite Series", arXiv:2609.06152,
   https://arxiv.org/abs/2609.06152. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2609_06152.OscillatoryIntegrals
public import Papers.arxiv_2609_06152.SeriesFunctionalEq

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2609_06152.SmoothSeriesCalculus
import Papers.arxiv_2609_06152.SmoothSolution1D

/-!
# Multidimensional Smooth Non-Oscillatory Solutions in the Linear-Phase Case

This module formalizes the existence, uniqueness, boundary vanishing, and infinite-series
evaluation formulas for smooth solutions to the two-dimensional and $d$-dimensional Levin
functional equations in the linear-phase case, proved by iterated parameterized application of
the one-dimensional smooth solution theorem under standard Lean axioms.

## Main declarations

* `levinProdStep1`, `levinProdStep2`, `levinProdStep_comm`, `levin2DLHS_eq_levinProdStep`:
  the commuting two-dimensional coordinate difference operators on `ℝ × ℝ → ℂ` and their
  identification with `levin2DLHS` for linear phase `q(x, y) = x * θ₁ + y * θ₂`.
* `existsUnique_smooth_solution_2D`, `existsUnique_smooth_solution_2D_nonvacuous`:
  smooth existence, boundary vanishing on `s = 1` and `t = 1`, uniqueness among continuous
  solutions on `[0, 1]²`, and joint hypothesis non-vacuity witness in two dimensions.
* `tendsto_rect_sum_2D_of_functionalEq`, `tsum_eq_smooth_solution_2D`:
  convergence of rectangular partial sums to `u(0, 0) * exp(i q(0, 0))` for continuous 2D
  solutions vanishing at `(1, 1)`, `(1, 0)`, `(0, 1)`, and specialization to the distinguished
  linear-phase smooth solution.
* `unitCubeIco`, `convex_unitCube`, `uniqueDiffOn_unitCube`:
  the half-open cube `[0, 1)^d` and convexity and unique differentiability of `[0, 1]^d`.
* `existsUnique_smooth_levinLinearStep`, `levinMultiLHS_eq_foldr_levinLinearStep`:
  single-coordinate smooth inversion of `levinLinearStep` on `[0, 1]^d` with zero-face
  preservation, and linear-phase factorization of `levinMultiLHS`.
* `existsUnique_smooth_solution_multi`, `existsUnique_smooth_solution_multi_nonvacuous`:
  $d$-dimensional smooth existence, vanishing on all faces `s_j = 1`, uniqueness among
  continuous solutions on `[0, 1]^d`, and joint hypothesis non-vacuity witness.
* `eq_seriesTailMulti_of_functionalEq`, `tsum_eq_smooth_solution_multi`:
  identification of any continuous face-vanishing solution on `[0, 1]^d` at collocation lattice
  nodes with `seriesTailMulti`, yielding `S = (-1)^d u(0) exp(i q(0))` and `S = (-1)^d u(0)`
  for the distinguished smooth linear-phase solution.

## Source correspondence

Subsection 4.2 (`\label{S2value2}` and linear-phase existence and uniqueness, lines 952--1011)
and Subsection 4.4 (`\label{FEqud}` series recovery and $d$-dimensional linear-phase existence
and uniqueness, lines 1322--1336) of David Levin, `arXiv:2609.06152`.
-/

public section

namespace Papers.arxiv_2609_06152

open Set Filter Function
open Complex (exp I)
open scoped ContDiff Topology

/-! ### Unit-Cube Geometry and Interior Approximation -/

/-- The half-open unit cube `[0, 1)^d ⊂ ℝ^d`, domain of the transformed multidimensional
functional equation away from the singular faces `s_j = 1`. -/
def unitCubeIco (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ ↦ Ico (0 : ℝ) 1

/-- Unapplied definitional equation for `unitCubeIco`. -/
theorem unitCubeIco_def (d : ℕ) :
    unitCubeIco d = Set.pi Set.univ fun _ ↦ Ico (0 : ℝ) 1 := by
  rfl

/-- Coordinatewise membership characterization for `unitCubeIco`. -/
@[simp, grind =]
theorem mem_unitCubeIco {d : ℕ} {s : Fin d → ℝ} :
    s ∈ unitCubeIco d ↔ ∀ j : Fin d, 0 ≤ s j ∧ s j < 1 := by
  simp [unitCubeIco_def]

/-- Inclusion `[0, 1)^d ⊆ [0, 1]^d`. -/
theorem unitCubeIco_subset_unitCube (d : ℕ) : unitCubeIco d ⊆ unitCube d := by
  intro s hs
  rw [mem_unitCube]
  intro j
  have hj := mem_unitCubeIco.1 hs j
  exact ⟨hj.1, hj.2.le⟩

/-- Every collocation lattice vector `levinNodeVec n` lies in `[0, 1)^d`. -/
theorem levinNodeVec_mem_unitCubeIco {d : ℕ} (n : Fin d → ℕ) :
    levinNodeVec n ∈ unitCubeIco d := by
  rw [mem_unitCubeIco]
  intro j
  rw [levinNodeVec_apply]
  exact levinNode_mem_Ico (n j)

/-- Convexity of the closed unit cube `[0, 1]^d`. -/
theorem convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) := by
  rw [unitCube_def]
  exact convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1

/-- Unique differentiability of the closed unit cube `[0, 1]^d`. -/
theorem uniqueDiffOn_unitCube (d : ℕ) : UniqueDiffOn ℝ (unitCube d) := by
  rw [unitCube_def]
  exact UniqueDiffOn.pi fun _ _ ↦ uniqueDiffOn_Icc zero_lt_one

private noncomputable def cubeApprox (x : ℝ) (n : ℕ) : ℝ :=
  (1 - 1 / ((n : ℝ) + 2)) * x

private theorem cubeApprox_mem_Ico {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    cubeApprox x n ∈ Ico (0 : ℝ) 1 := by
  have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos_den : (0 : ℝ) < (n : ℝ) + 2 := zero_lt_one.trans hden
  have hinv_pos : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.2 hpos_den
  have hinv_lt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hpos_den).2 hden
  have hfac_nonneg : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by linarith
  refine ⟨mul_nonneg hfac_nonneg hx.1, ?_⟩
  calc (1 - 1 / ((n : ℝ) + 2)) * x
      ≤ (1 - 1 / ((n : ℝ) + 2)) * 1 := mul_le_mul_of_nonneg_left hx.2 hfac_nonneg
    _ < 1 := by linarith

private theorem tendsto_cubeApprox (x : ℝ) :
    Tendsto (cubeApprox x) atTop (𝓝 x) := by
  have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hfac : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * x)
      atTop (𝓝 ((1 - 0) * x)) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul tendsto_const_nhds
  rw [sub_zero, one_mul] at hfac
  exact hfac.congr fun _ ↦ rfl

private theorem eqOn_prod_Icc_of_eqOn_Ico {F₁ F₂ : ℝ × ℝ → ℂ}
    (hF₁ : ContinuousOn F₁ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hF₂ : ContinuousOn F₂ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (heq : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, F₁ (s, t) = F₂ (s, t)) :
    EqOn F₁ F₂ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  intro p hp
  let seq : ℕ → ℝ × ℝ := fun n ↦ (cubeApprox p.1 n, cubeApprox p.2 n)
  have hmem_Ico : ∀ n : ℕ, seq n ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 :=
    fun n ↦ ⟨cubeApprox_mem_Ico hp.1 n, cubeApprox_mem_Ico hp.2 n⟩
  have hmem_Icc : ∀ n : ℕ, seq n ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    fun n ↦ ⟨Ico_subset_Icc_self (hmem_Ico n).1, Ico_subset_Icc_self (hmem_Ico n).2⟩
  have hlim : Tendsto seq atTop (𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] p) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_cubeApprox p.1).prodMk_nhds (tendsto_cubeApprox p.2))
      (Filter.Eventually.of_forall hmem_Icc)
  exact tendsto_nhds_unique ((hF₁ p hp).tendsto.comp hlim)
    (((hF₂ p hp).tendsto.comp hlim).congr fun n ↦
      (heq _ (hmem_Ico n).1 _ (hmem_Ico n).2).symm)

private theorem eqOn_unitCube_of_eqOn_unitCubeIco {d : ℕ} {F₁ F₂ : (Fin d → ℝ) → ℂ}
    (hF₁ : ContinuousOn F₁ (unitCube d))
    (hF₂ : ContinuousOn F₂ (unitCube d))
    (heq : EqOn F₁ F₂ (unitCubeIco d)) :
    EqOn F₁ F₂ (unitCube d) := by
  intro s hs
  let seq : ℕ → Fin d → ℝ := fun n j ↦ cubeApprox (s j) n
  have hmem_Ico : ∀ n : ℕ, seq n ∈ unitCubeIco d := fun n ↦ by
    rw [mem_unitCubeIco]
    intro j
    exact cubeApprox_mem_Ico (mem_unitCube.1 hs j) n
  have hlim : Tendsto seq atTop (𝓝[unitCube d] s) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_pi_nhds.2 fun j ↦ tendsto_cubeApprox (s j))
      (Filter.Eventually.of_forall fun n ↦ unitCubeIco_subset_unitCube d (hmem_Ico n))
  exact tendsto_nhds_unique ((hF₁ s hs).tendsto.comp hlim)
    (((hF₂ s hs).tendsto.comp hlim).congr fun n ↦ (heq (hmem_Ico n)).symm)

private theorem contDiffOn_levinT_Icc : ContDiffOn ℝ ∞ levinT (Icc (0 : ℝ) 1) := by
  rw [levinT_eq_levinMapT]
  simpa only [Function.iterate_one] using contDiffOn_levinMapT_iterate 1

private theorem continuousOn_levinT_Icc : ContinuousOn levinT (Icc (0 : ℝ) 1) :=
  contDiffOn_levinT_Icc.continuousOn

private theorem exp_I_one_ne_one : exp (I * ((1 : ℝ) : ℂ)) ≠ 1 := by
  intro h1
  have him : 0 ≤ (I * ((1 : ℝ) : ℂ)).im := by simp
  obtain ⟨n, hn⟩ := (Complex.exp_eq_one_iff_of_im_nonneg him).1 h1
  have him_eq := congrArg Complex.im hn
  simp only [Complex.ofReal_one, mul_one, Complex.I_im, Complex.mul_im,
    Complex.I_re, mul_zero, add_zero] at him_eq
  have him_eq' : (1 : ℝ) = (n : ℝ) * (2 * Real.pi) := by simpa using him_eq
  rcases eq_or_ne n 0 with rfl | hn0
  · norm_num at him_eq'
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hpi : 2 ≤ Real.pi := Real.two_le_pi
    nlinarith

/-! ### Two-Dimensional Linear-Phase Operators and Smooth Solution Theorem -/

/-- First-coordinate linear-phase difference operator on `ℝ × ℝ → ℂ`:
`(L₁ u)(s, t) = z₁ * u(T(s), t) - u(s, t)`. -/
noncomputable def levinProdStep1 (z₁ : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  z₁ * u (levinT p.1, p.2) - u p

/-- Unapplied definitional equation for `levinProdStep1`. -/
theorem levinProdStep1_def (z₁ : ℂ) (u : ℝ × ℝ → ℂ) :
    levinProdStep1 z₁ u = fun p ↦ z₁ * u (levinT p.1, p.2) - u p := by
  rfl

/-- Pointwise evaluation of `levinProdStep1`. -/
@[simp, grind =]
theorem levinProdStep1_apply (z₁ : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    levinProdStep1 z₁ u p = z₁ * u (levinT p.1, p.2) - u p := by
  rfl

/-- Second-coordinate linear-phase difference operator on `ℝ × ℝ → ℂ`:
`(L₂ u)(s, t) = z₂ * u(s, T(t)) - u(s, t)`. -/
noncomputable def levinProdStep2 (z₂ : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  z₂ * u (p.1, levinT p.2) - u p

/-- Unapplied definitional equation for `levinProdStep2`. -/
theorem levinProdStep2_def (z₂ : ℂ) (u : ℝ × ℝ → ℂ) :
    levinProdStep2 z₂ u = fun p ↦ z₂ * u (p.1, levinT p.2) - u p := by
  rfl

/-- Pointwise evaluation of `levinProdStep2`. -/
@[simp, grind =]
theorem levinProdStep2_apply (z₂ : ℂ) (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    levinProdStep2 z₂ u p = z₂ * u (p.1, levinT p.2) - u p := by
  rfl

/-- Commutativity `L₁ (L₂ u) = L₂ (L₁ u)` of the two-dimensional coordinate step operators. -/
theorem levinProdStep_comm (z₁ z₂ : ℂ) (u : ℝ × ℝ → ℂ) :
    levinProdStep1 z₁ (levinProdStep2 z₂ u) = levinProdStep2 z₂ (levinProdStep1 z₁ u) := by
  ext ⟨s, t⟩
  simp only [levinProdStep1_apply, levinProdStep2_apply]
  ring

/-- Factorization of `levin2DLHS` for linear phase `q(x, y) = x * θ₁ + y * θ₂` into
`levinProdStep1 (exp(i θ₁)) (levinProdStep2 (exp(i θ₂)) u)` away from `s = 1` and `t = 1`. -/
theorem levin2DLHS_eq_levinProdStep (θ₁ θ₂ : ℝ) (u : ℝ × ℝ → ℂ) {s t : ℝ}
    (hs : s ≠ 1) (ht : t ≠ 1) :
    levin2DLHS (fun p ↦ p.1 * θ₁ + p.2 * θ₂) u s t =
      levinProdStep1 (exp (I * (θ₁ : ℂ))) (levinProdStep2 (exp (I * (θ₂ : ℂ))) u) (s, t) := by
  have hq : (fun p : ℝ × ℝ ↦ p.1 * θ₁ + p.2 * θ₂) = fun x : ℝ × ℝ ↦ θ₁ * x.1 + θ₂ * x.2 := by
    funext p
    ring
  rw [hq, ← levin2DLHS_linearPhase θ₁ θ₂ u hs ht]
  simp only [levinProdStep1_apply, levinProdStep2_apply]

private theorem tendsto_mul_cexp_zero {α : Type*} {l : Filter α} {w : α → ℂ} (r : α → ℝ)
    (hw : Tendsto w l (𝓝 0)) :
    Tendsto (fun a ↦ w a * exp (I * (r a : ℂ))) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hw ⊢
  exact hw.congr fun a ↦ by rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]

private theorem continuousOn_levinProdStep1 (z₁ : ℂ) {u : ℝ × ℝ → ℂ}
    (hu : ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (levinProdStep1 z₁ u) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  let Q : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hshift : ContinuousOn (fun p : ℝ × ℝ ↦ (levinT p.1, p.2)) Q :=
    (continuousOn_levinT_Icc.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ Q) ↦ hp.1).prodMk
      continuousOn_snd
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (levinT p.1, p.2)) Q Q :=
    fun p hp ↦ ⟨levinT_mapsTo_Icc hp.1, hp.2⟩
  exact (continuousOn_const.mul (hu.comp hshift hmaps)).sub hu

private theorem continuousOn_levinProdStep2 (z₂ : ℂ) {u : ℝ × ℝ → ℂ}
    (hu : ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (levinProdStep2 z₂ u) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  let Q : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hshift : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, levinT p.2)) Q :=
    continuousOn_fst.prodMk
      (continuousOn_levinT_Icc.comp continuousOn_snd fun (p : ℝ × ℝ) (hp : p ∈ Q) ↦ hp.2)
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (p.1, levinT p.2)) Q Q :=
    fun p hp ↦ ⟨hp.1, levinT_mapsTo_Icc hp.2⟩
  exact (continuousOn_const.mul (hu.comp hshift hmaps)).sub hu

/-- Existence and uniqueness of the distinguished smooth solution to the two-dimensional
linear-phase Levin functional equation: if `exp(i θ₁) ≠ 1`, `exp(i θ₂) ≠ 1`, and
`g ∈ C^∞([0, 1]², ℂ)` vanishes on the faces `s = 1` and `t = 1`, then there exists a smooth
solution `u ∈ C^∞([0, 1]², ℂ)` solving `levin2DLHS (fun p ↦ p.1 * θ₁ + p.2 * θ₂) u s t = g(s, t)`
on `[0, 1)²`, vanishing on `s = 1` and `t = 1`, and unique on `[0, 1]²` among all continuous
solutions. -/
theorem existsUnique_smooth_solution_2D
    (θ₁ θ₂ : ℝ) (hz₁ : exp (I * (θ₁ : ℂ)) ≠ 1) (hz₂ : exp (I * (θ₂ : ℂ)) ≠ 1)
    {g : ℝ × ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hg_s1 : ∀ t ∈ Icc (0 : ℝ) 1, g (1, t) = 0)
    (hg_t1 : ∀ s ∈ Icc (0 : ℝ) 1, g (s, 1) = 0) :
    ∃ u : ℝ × ℝ → ℂ,
      ContDiffOn ℝ ∞ u (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
        levin2DLHS (fun p ↦ p.1 * θ₁ + p.2 * θ₂) u s t = g (s, t)) ∧
      (∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
        levinProdStep1 (exp (I * (θ₁ : ℂ)))
          (levinProdStep2 (exp (I * (θ₂ : ℂ))) u) (s, t) = g (s, t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, u (1, t) = 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, u (s, 1) = 0) ∧
      (∀ u' : ℝ × ℝ → ℂ, ContinuousOn u' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) →
        (∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
          levin2DLHS (fun p ↦ p.1 * θ₁ + p.2 * θ₂) u' s t = g (s, t)) →
        EqOn u' u (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := by
  let Q : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hI_conv : Convex ℝ (Icc (0 : ℝ) 1) := convex_Icc (0 : ℝ) 1
  have hI_uniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  -- Step 1: solve `L₁ w = g` in `s` with parameter `t ∈ [0, 1]`.
  obtain ⟨w, hw_smooth, hw_eq, hw_s1, _, hw_uniq, hw_face⟩ :=
    existsUnique_smooth_solution_param_exp hI_conv isCompact_Icc hI_uniq hz₁ hg hg_s1
  have hw_t1 : ∀ s ∈ Icc (0 : ℝ) 1, w (s, 1) = 0 :=
    hw_face 1 (right_mem_Icc.2 zero_le_one) hg_t1
  -- Step 2: swap coordinates and solve `L₂ u = w` in `t` with parameter `s ∈ [0, 1]`.
  have hswap_smooth : ContDiffOn ℝ ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) Q :=
    contDiffOn_snd.prodMk contDiffOn_fst
  have hswap_maps : MapsTo (Prod.swap : ℝ × ℝ → ℝ × ℝ) Q Q :=
    fun p hp ↦ ⟨hp.2, hp.1⟩
  let wSwap : ℝ × ℝ → ℂ := fun p ↦ w (p.2, p.1)
  have hwSwap_smooth : ContDiffOn ℝ ∞ wSwap Q := hw_smooth.comp hswap_smooth hswap_maps
  obtain ⟨uSwap, huSwap_smooth, huSwap_eq, huSwap_1, _, huSwap_uniq, huSwap_face⟩ :=
    existsUnique_smooth_solution_param_exp hI_conv isCompact_Icc hI_uniq hz₂ hwSwap_smooth hw_t1
  let u : ℝ × ℝ → ℂ := fun p ↦ uSwap (p.2, p.1)
  have hu_smooth : ContDiffOn ℝ ∞ u Q := huSwap_smooth.comp hswap_smooth hswap_maps
  have hu_t1 : ∀ s ∈ Icc (0 : ℝ) 1, u (s, 1) = 0 := huSwap_1
  have hu_s1 : ∀ t ∈ Icc (0 : ℝ) 1, u (1, t) = 0 :=
    huSwap_face 1 (right_mem_Icc.2 zero_le_one) hw_s1
  have hu_step2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      levinProdStep2 (exp (I * (θ₂ : ℂ))) u (s, t) = w (s, t) := by
    intro s hs t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rw [levinProdStep2_apply, levinT_one]
      simp [u, huSwap_1 s hs, hw_t1 s hs]
    · exact huSwap_eq t ⟨ht.1, hlt⟩ s hs
  have hu_fact : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
      levinProdStep1 (exp (I * (θ₁ : ℂ)))
        (levinProdStep2 (exp (I * (θ₂ : ℂ))) u) (s, t) = g (s, t) := by
    intro s hs t ht
    have hs_Icc : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
    have hTs_Icc : levinT s ∈ Icc (0 : ℝ) 1 := levinT_mapsTo_Icc hs_Icc
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    rw [levinProdStep1_apply, hu_step2 (levinT s) hTs_Icc t ht_Icc,
      hu_step2 s hs_Icc t ht_Icc]
    exact hw_eq s hs t ht_Icc
  have hu_lhs : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
      levin2DLHS (fun p ↦ p.1 * θ₁ + p.2 * θ₂) u s t = g (s, t) := by
    intro s hs t ht
    rw [levin2DLHS_eq_levinProdStep θ₁ θ₂ u hs.2.ne ht.2.ne]
    exact hu_fact s hs t ht
  refine ⟨u, hu_smooth, hu_lhs, hu_fact, hu_s1, hu_t1, ?_⟩
  intro u' hu'_cont hu'_lhs
  let w' : ℝ × ℝ → ℂ := levinProdStep2 (exp (I * (θ₂ : ℂ))) u'
  have hw'_cont : ContinuousOn w' Q := continuousOn_levinProdStep2 _ hu'_cont
  have hL1w'_cont : ContinuousOn (levinProdStep1 (exp (I * (θ₁ : ℂ))) w') Q :=
    continuousOn_levinProdStep1 _ hw'_cont
  have hL1w'_Ico : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
      levinProdStep1 (exp (I * (θ₁ : ℂ))) w' (s, t) = g (s, t) := by
    intro s hs t ht
    rw [← levin2DLHS_eq_levinProdStep θ₁ θ₂ u' hs.2.ne ht.2.ne]
    exact hu'_lhs s hs t ht
  have hL1w'_Q : EqOn (levinProdStep1 (exp (I * (θ₁ : ℂ))) w') g Q :=
    eqOn_prod_Icc_of_eqOn_Ico hL1w'_cont hg.continuousOn hL1w'_Ico
  have hw'_eq_w : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, w' (s, t) = w (s, t) := by
    refine hw_uniq w' hw'_cont fun s hs t ht ↦ ?_
    have hpt : levinProdStep1 (exp (I * (θ₁ : ℂ))) w' (s, t) = g (s, t) :=
      hL1w'_Q (show (s, t) ∈ Q from ⟨Ico_subset_Icc_self hs, ht⟩)
    rwa [levinProdStep1_apply] at hpt
  let u'Swap : ℝ × ℝ → ℂ := fun p ↦ u' (p.2, p.1)
  have hu'Swap_cont : ContinuousOn u'Swap Q := hu'_cont.comp hswap_smooth.continuousOn hswap_maps
  have hu'Swap_eq : ∀ t ∈ Ico (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      exp (I * (θ₂ : ℂ)) * u'Swap (levinT t, s) - u'Swap (t, s) = wSwap (t, s) := by
    intro t ht s hs
    exact hw'_eq_w s hs t (Ico_subset_Icc_self ht)
  intro p hp
  exact huSwap_uniq u'Swap hu'Swap_cont hu'Swap_eq p.2 hp.2 p.1 hp.1

/-- Rectangular partial sums of `f(n₁, n₂) * exp(i q(n₁, n₂))` converge to
`u(0, 0) * exp(i q(0, 0))` for any solution `u` of `levin2DLHS q u s t = f(B(s), B(t))` on
`[0, 1)²` that is continuous within `[0, 1]²` and vanishes at `(1, 1)`, `(1, 0)`, `(0, 1)`. -/
theorem tendsto_rect_sum_2D_of_functionalEq
    {f : ℝ × ℝ → ℂ} {q : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℂ}
    (hu_eq : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
      levin2DLHS q u s t = f (levinB s, levinB t))
    (hc11 : ContinuousWithinAt u (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (1, 1))
    (hc10 : ContinuousWithinAt u (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (1, 0))
    (hc01 : ContinuousWithinAt u (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (0, 1))
    (hu11 : u (1, 1) = 0) (hu10 : u (1, 0) = 0) (hu01 : u (0, 1) = 0) :
    Tendsto (fun MN : ℕ × ℕ ↦ ∑ n₁ ∈ Finset.range MN.1, ∑ n₂ ∈ Finset.range MN.2,
      f (n₁, n₂) * exp (I * (q (n₁, n₂) : ℂ)))
      atTop (𝓝 (u (0, 0) * exp (I * (q (0, 0) : ℂ)))) := by
  let P : ℕ → ℕ → ℂ := fun m₁ m₂ ↦ u (levinNode m₁, levinNode m₂) * exp (I * (q (m₁, m₂) : ℂ))
  have hstep : ∀ n₁ n₂ : ℕ, f (n₁, n₂) * exp (I * (q (n₁, n₂) : ℂ)) =
      (P (n₁ + 1) (n₂ + 1) - P n₁ (n₂ + 1)) - (P (n₁ + 1) n₂ - P n₁ n₂) := by
    intro n₁ n₂
    have hn := hu_eq (levinNode n₁) (levinNode_mem_Ico n₁) (levinNode n₂) (levinNode_mem_Ico n₂)
    rw [levin2DLHS_apply, levinB_levinNode, levinB_levinNode, levinA_levinNode, levinA_levinNode,
      ← levinNode_succ, ← levinNode_succ] at hn
    have hm := congrArg (· * exp (I * (q (n₁, n₂) : ℂ))) hn
    have hexp : exp (I * (q (n₁, n₂) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    dsimp only [P]
    push_cast
    rw [← hm]
    field_simp [hexp]
    ring
  have hrect : ∀ M N : ℕ,
      (∑ n₁ ∈ Finset.range M, ∑ n₂ ∈ Finset.range N,
        f (n₁, n₂) * exp (I * (q (n₁, n₂) : ℂ))) =
        P M N - P M 0 - P 0 N + u (0, 0) * exp (I * (q (0, 0) : ℂ)) := by
    intro M N
    have hin : ∀ n₁ : ℕ, (∑ n₂ ∈ Finset.range N, f (n₁, n₂) * exp (I * (q (n₁, n₂) : ℂ))) =
        (P (n₁ + 1) N - P n₁ N) - (P (n₁ + 1) 0 - P n₁ 0) := fun n₁ ↦ by
      rw [Finset.sum_congr rfl fun (n₂ : ℕ) _ ↦ hstep n₁ n₂,
        Finset.sum_range_sub (fun m₂ ↦ P (n₁ + 1) m₂ - P n₁ m₂) N]
    rw [Finset.sum_congr rfl fun (n₁ : ℕ) _ ↦ hin n₁, Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun m₁ ↦ P m₁ N) M, Finset.sum_range_sub (fun m₁ ↦ P m₁ 0) M]
    dsimp only [P]
    simp only [Nat.cast_zero, levinNode_zero]
    ring
  have hIcc (n : ℕ) : levinNode n ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self (levinNode_mem_Ico n)
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← Filter.prod_atTop_atTop_eq]; exact Filter.tendsto_fst
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    rw [← Filter.prod_atTop_atTop_eq]; exact Filter.tendsto_snd
  have h11 : Tendsto (fun MN : ℕ × ℕ ↦ P MN.1 MN.2) atTop (𝓝 0) := by
    refine tendsto_mul_cexp_zero (fun MN : ℕ × ℕ ↦ q (MN.1, MN.2)) ?_
    have hnode : Tendsto (fun MN : ℕ × ℕ ↦ (levinNode MN.1, levinNode MN.2)) atTop
        (𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] (1, 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_levinNode.comp hfst).prodMk_nhds (tendsto_levinNode.comp hsnd))
        (Filter.Eventually.of_forall fun MN ↦ ⟨hIcc MN.1, hIcc MN.2⟩)
    have hc := hc11.tendsto.comp hnode
    rwa [hu11] at hc
  have h10 : Tendsto (fun MN : ℕ × ℕ ↦ P MN.1 0) atTop (𝓝 0) := by
    have hm : Tendsto (fun m : ℕ ↦ P m 0) atTop (𝓝 0) := by
      refine tendsto_mul_cexp_zero (fun m : ℕ ↦ q (m, (0 : ℕ))) ?_
      have hnode : Tendsto (fun m : ℕ ↦ (levinNode m, (0 : ℝ))) atTop
          (𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] (1, 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_levinNode.prodMk_nhds tendsto_const_nhds)
          (Filter.Eventually.of_forall fun m ↦ ⟨hIcc m, le_rfl, zero_le_one⟩)
      have hc := hc10.tendsto.comp hnode
      rw [hu10] at hc
      exact hc.congr fun m ↦ by dsimp only [Function.comp_def]; rw [levinNode_zero]
    exact hm.comp hfst
  have h01 : Tendsto (fun MN : ℕ × ℕ ↦ P 0 MN.2) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ ↦ P 0 n) atTop (𝓝 0) := by
      refine tendsto_mul_cexp_zero (fun n : ℕ ↦ q ((0 : ℕ), n)) ?_
      have hnode : Tendsto (fun n : ℕ ↦ ((0 : ℝ), levinNode n)) atTop
          (𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] (0, 1)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_const_nhds.prodMk_nhds tendsto_levinNode)
          (Filter.Eventually.of_forall fun n ↦ ⟨⟨le_rfl, zero_le_one⟩, hIcc n⟩)
      have hc := hc01.tendsto.comp hnode
      rw [hu01] at hc
      exact hc.congr fun n ↦ by dsimp only [Function.comp_def]; rw [levinNode_zero]
    exact hn.comp hsnd
  have hcomb := ((h11.sub h10).sub h01).add
    (tendsto_const_nhds (x := u (0, 0) * exp (I * (q (0, 0) : ℂ))))
  simp only [sub_zero, zero_add] at hcomb
  exact hcomb.congr fun MN ↦ (hrect MN.1 MN.2).symm

/-- When `∑_{n₁, n₂} f(n₁, n₂) * exp(i (n₁ θ₁ + n₂ θ₂))` is summable and `f(B(s), B(t))` extends
to `g ∈ C^∞([0, 1]², ℂ)` vanishing on `s = 1` and `t = 1`, the infinite double sum equals
`u(0, 0)` for any continuous solution `u` on `[0, 1]²` vanishing on `s = 1` and `t = 1`. -/
theorem tsum_eq_smooth_solution_2D
    {θ₁ θ₂ : ℝ} {f g u : ℝ × ℝ → ℂ}
    (hs : Summable fun k : ℕ × ℕ ↦
      f (k.1, k.2) * exp (I * (((k.1 : ℝ) * θ₁ + (k.2 : ℝ) * θ₂ : ℝ) : ℂ)))
    (hfg : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, g (s, t) = f (levinB s, levinB t))
    (hu_cont : ContinuousOn u (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hu_eq : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
      levin2DLHS (fun p ↦ p.1 * θ₁ + p.2 * θ₂) u s t = g (s, t))
    (hu_s1 : ∀ t ∈ Icc (0 : ℝ) 1, u (1, t) = 0)
    (hu_t1 : ∀ s ∈ Icc (0 : ℝ) 1, u (s, 1) = 0) :
    (∑' k : ℕ × ℕ,
        f (k.1, k.2) * exp (I * (((k.1 : ℝ) * θ₁ + (k.2 : ℝ) * θ₂ : ℝ) : ℂ))) = u (0, 0) := by
  let q : ℝ × ℝ → ℝ := fun p ↦ p.1 * θ₁ + p.2 * θ₂
  have hl1 : Tendsto (fun MN : ℕ × ℕ ↦ ∑ n₁ ∈ Finset.range MN.1, ∑ n₂ ∈ Finset.range MN.2,
      f (n₁, n₂) * exp (I * (q (n₁, n₂) : ℂ)))
      atTop (𝓝 (seriesTail2D f q 0 0 * exp (I * (q (0, 0) : ℂ)))) :=
    tendsto_rect_sum_2D hs
  have hl2 : Tendsto (fun MN : ℕ × ℕ ↦ ∑ n₁ ∈ Finset.range MN.1, ∑ n₂ ∈ Finset.range MN.2,
      f (n₁, n₂) * exp (I * (q (n₁, n₂) : ℂ)))
      atTop (𝓝 (u (0, 0) * exp (I * (q (0, 0) : ℂ)))) :=
    tendsto_rect_sum_2D_of_functionalEq
      (fun s hs' t ht' ↦ (hu_eq s hs' t ht').trans (hfg s hs' t ht'))
      (hu_cont (1, 1) ⟨right_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one⟩)
      (hu_cont (1, 0) ⟨right_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩)
      (hu_cont (0, 1) ⟨left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one⟩)
      (hu_s1 1 (right_mem_Icc.2 zero_le_one))
      (hu_s1 0 (left_mem_Icc.2 zero_le_one))
      (hu_t1 0 (left_mem_Icc.2 zero_le_one))
  rw [tsum_eq_seriesTail2D_zero (f := f) (q := q) hs, tendsto_nhds_unique hl1 hl2]
  simp [q]

/-- Joint non-vacuity witness for `existsUnique_smooth_solution_2D` at `θ₁ = θ₂ = 1` and
`g(s, t) = (1 - s)² (1 - t)²`, confirming nontriviality `u ≠ 0` on `[0, 1]²`. -/
theorem existsUnique_smooth_solution_2D_nonvacuous :
    let g : ℝ × ℝ → ℂ := fun p ↦ ((1 - p.1 : ℝ) : ℂ) ^ 2 * ((1 - p.2 : ℝ) : ℂ) ^ 2
    exp (I * ((1 : ℝ) : ℂ)) ≠ 1 ∧
      ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, g (1, t) = 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, g (s, 1) = 0) ∧
      ∃ u : ℝ × ℝ → ℂ,
        ContDiffOn ℝ ∞ u (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
        (∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1,
          levin2DLHS (fun p ↦ p.1 * 1 + p.2 * 1) u s t = g (s, t)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, u (1, t) = 0) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, u (s, 1) = 0) ∧
        ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, u p ≠ 0 := by
  dsimp only
  let g : ℝ × ℝ → ℂ := fun p ↦ ((1 - p.1 : ℝ) : ℂ) ^ 2 * ((1 - p.2 : ℝ) : ℂ) ^ 2
  have hg1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ ((1 - p.1 : ℝ) : ℂ) ^ 2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.sub contDiffOn_fst)).pow 2
  have hg2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ ((1 - p.2 : ℝ) : ℂ) ^ 2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.sub contDiffOn_snd)).pow 2
  have hg : ContDiffOn ℝ ∞ g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := hg1.mul hg2
  have hg_s1 : ∀ t ∈ Icc (0 : ℝ) 1, g (1, t) = 0 := fun _ _ ↦ by simp [g]
  have hg_t1 : ∀ s ∈ Icc (0 : ℝ) 1, g (s, 1) = 0 := fun _ _ ↦ by simp [g]
  obtain ⟨u, hu_smooth, hu_lhs, hu_fact, hu_s1, hu_t1, _⟩ :=
    existsUnique_smooth_solution_2D 1 1 exp_I_one_ne_one exp_I_one_ne_one hg hg_s1 hg_t1
  refine ⟨exp_I_one_ne_one, hg, hg_s1, hg_t1, u, hu_smooth, hu_lhs, hu_s1, hu_t1, ?_⟩
  by_contra hzero
  push Not at hzero
  have h0_Ico : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have h0_Icc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hT0_Icc : levinT 0 ∈ Icc (0 : ℝ) 1 := levinT_mapsTo_Icc h0_Icc
  have heval := hu_fact 0 h0_Ico 0 h0_Ico
  simp only [levinProdStep1_apply, levinProdStep2_apply,
    hzero (levinT 0, levinT 0) ⟨hT0_Icc, hT0_Icc⟩,
    hzero (levinT 0, 0) ⟨hT0_Icc, h0_Icc⟩,
    hzero (0, levinT 0) ⟨h0_Icc, hT0_Icc⟩,
    hzero (0, 0) ⟨h0_Icc, h0_Icc⟩, mul_zero, sub_self, g] at heval
  norm_num at heval

/-! ### $d$-Dimensional Coordinate Splitting and Linear-Phase Smooth Solution Theorem -/

private def coordSplit {d : ℕ} (j : Fin d) (s : Fin d → ℝ) :
    ℝ × ({i : Fin d // i ≠ j} → ℝ) :=
  (s j, fun i ↦ s i.1)

private def coordUnsplit {d : ℕ} (j : Fin d)
    (p : ℝ × ({i : Fin d // i ≠ j} → ℝ)) : Fin d → ℝ :=
  fun i ↦ if h : i = j then p.1 else p.2 ⟨i, h⟩

private theorem coordUnsplit_coordSplit {d : ℕ} (j : Fin d) (s : Fin d → ℝ) :
    coordUnsplit j (coordSplit j s) = s := by
  ext i
  dsimp [coordSplit, coordUnsplit]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private theorem coordSplit_coordUnsplit {d : ℕ} (j : Fin d)
    (p : ℝ × ({i : Fin d // i ≠ j} → ℝ)) :
    coordSplit j (coordUnsplit j p) = p := by
  ext
  · simp [coordSplit, coordUnsplit]
  · rename_i i
    simp [coordSplit, coordUnsplit, i.2]

private theorem coordUnsplit_update {d : ℕ} (j : Fin d) (s : Fin d → ℝ) (t : ℝ) :
    coordUnsplit j (t, (coordSplit j s).2) = Function.update s j t := by
  ext i
  by_cases h : i = j
  · subst h; simp [coordUnsplit]
  · simp [coordSplit, coordUnsplit, h]

private theorem contDiff_coordSplit {d : ℕ} (j : Fin d) :
    ContDiff ℝ ∞ (coordSplit j) :=
  (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j).prodMk
    (contDiff_pi.2 fun i : {k : Fin d // k ≠ j} ↦ contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i.1)

private theorem contDiff_coordUnsplit {d : ℕ} (j : Fin d) :
    ContDiff ℝ ∞ (coordUnsplit j) := by
  refine contDiff_pi.2 fun i ↦ ?_
  by_cases h : i = j
  · simpa [coordUnsplit, h] using contDiff_fst
  · have heq : (fun p : ℝ × ({k : Fin d // k ≠ j} → ℝ) ↦ coordUnsplit j p i) =
        (fun f : {k : Fin d // k ≠ j} → ℝ ↦ f ⟨i, h⟩) ∘ Prod.snd := by
      ext p; simp [coordUnsplit, h]
    rw [heq]
    exact (contDiff_apply ℝ (fun _ : {k : Fin d // k ≠ j} ↦ ℝ) ⟨i, h⟩).comp contDiff_snd

private def faceCube {d : ℕ} (j : Fin d) : Set ({i : Fin d // i ≠ j} → ℝ) :=
  Set.pi Set.univ fun _ ↦ Icc (0 : ℝ) 1

private theorem coordSplit_mapsTo {d : ℕ} (j : Fin d) :
    MapsTo (coordSplit j) (unitCube d) (Icc (0 : ℝ) 1 ×ˢ faceCube j) := by
  intro s hs
  refine ⟨mem_unitCube.1 hs j, ?_⟩
  intro i _
  exact mem_unitCube.1 hs i.1

private theorem coordUnsplit_mapsTo {d : ℕ} (j : Fin d) :
    MapsTo (coordUnsplit j) (Icc (0 : ℝ) 1 ×ˢ faceCube j) (unitCube d) := by
  intro p hp
  rw [mem_unitCube]
  intro i
  by_cases h : i = j
  · subst h; simpa [coordUnsplit] using hp.1
  · simpa [coordUnsplit, h] using hp.2 ⟨i, h⟩ (mem_univ _)

/-- Single-coordinate smooth inversion of `levinLinearStep` on `unitCube d`: given
`exp(i θ_j) ≠ 1` and `g ∈ C^∞([0, 1]^d, ℂ)` vanishing on the face `s_j = 1`, there exists
`u ∈ C^∞([0, 1]^d, ℂ)` solving `levinLinearStep d (fun i ↦ exp(i θ_i)) j u s = g s` for all
`s ∈ [0, 1]^d`, vanishing on `s_j = 1`, preserving vanishing on every face `s_i = 1` where `g`
vanishes, and unique on `[0, 1]^d` among continuous functions satisfying the `j`-th step
equation on `{s ∈ [0, 1]^d | s_j < 1}`. -/
theorem existsUnique_smooth_levinLinearStep
    (d : ℕ) (θ : Fin d → ℝ) (j : Fin d) (hj : exp (I * (θ j : ℂ)) ≠ 1)
    {g : (Fin d → ℝ) → ℂ} (hg : ContDiffOn ℝ ∞ g (unitCube d))
    (hgj : ∀ s ∈ unitCube d, s j = 1 → g s = 0) :
    ∃ u : (Fin d → ℝ) → ℂ,
      ContDiffOn ℝ ∞ u (unitCube d) ∧
      (∀ s ∈ unitCube d,
        levinLinearStep d (fun i ↦ exp (I * (θ i : ℂ))) j u s = g s) ∧
      (∀ s ∈ unitCube d, s j = 1 → u s = 0) ∧
      (∀ i : Fin d, (∀ s ∈ unitCube d, s i = 1 → g s = 0) →
        ∀ s ∈ unitCube d, s i = 1 → u s = 0) ∧
      (∀ u' : (Fin d → ℝ) → ℂ, ContinuousOn u' (unitCube d) →
        (∀ s ∈ unitCube d, s j < 1 →
          levinLinearStep d (fun i ↦ exp (I * (θ i : ℂ))) j u' s = g s) →
        EqOn u' u (unitCube d)) := by
  let K : Set ({i : Fin d // i ≠ j} → ℝ) := faceCube j
  have hK_conv : Convex ℝ K := convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_uniq : UniqueDiffOn ℝ K := UniqueDiffOn.pi fun _ _ ↦ uniqueDiffOn_Icc zero_lt_one
  let gParam : ℝ × ({i : Fin d // i ≠ j} → ℝ) → ℂ := g ∘ coordUnsplit j
  have hgParam : ContDiffOn ℝ ∞ gParam (Icc (0 : ℝ) 1 ×ˢ K) :=
    hg.comp (contDiff_coordUnsplit j).contDiffOn (coordUnsplit_mapsTo j)
  have hgParam1 : ∀ y ∈ K, gParam (1, y) = 0 := by
    intro y hy
    exact hgj (coordUnsplit j (1, y))
      (coordUnsplit_mapsTo j ⟨right_mem_Icc.2 zero_le_one, hy⟩) (by simp [coordUnsplit])
  obtain ⟨uParam, huP_smooth, huP_eq, huP_1, _, huP_uniq, huP_face⟩ :=
    existsUnique_smooth_solution_param_exp hK_conv hK_comp hK_uniq hj hgParam hgParam1
  let u : (Fin d → ℝ) → ℂ := uParam ∘ coordSplit j
  have hu_smooth : ContDiffOn ℝ ∞ u (unitCube d) :=
    huP_smooth.comp (contDiff_coordSplit j).contDiffOn (coordSplit_mapsTo j)
  have hu_j1 : ∀ s ∈ unitCube d, s j = 1 → u s = 0 := by
    intro s hs hsj
    have hy : (coordSplit j s).2 ∈ K := (coordSplit_mapsTo j hs).2
    change uParam (s j, (coordSplit j s).2) = 0
    rw [hsj]
    exact huP_1 _ hy
  have hu_eq : ∀ s ∈ unitCube d,
      levinLinearStep d (fun i ↦ exp (I * (θ i : ℂ))) j u s = g s := by
    intro s hs
    have hsj_Icc : s j ∈ Icc (0 : ℝ) 1 := mem_unitCube.1 hs j
    rcases eq_or_lt_of_le hsj_Icc.2 with hsj1 | hsj_lt
    · have hupd : Function.update s j (levinT (s j)) = s := by
        ext i
        by_cases h : i = j
        · subst h; rw [Function.update_self, hsj1, levinT_one]
        · simp [h]
      rw [levinLinearStep_apply, hupd, hu_j1 s hs hsj1, hgj s hs hsj1, mul_zero, sub_self]
    · have hy : (coordSplit j s).2 ∈ K := (coordSplit_mapsTo j hs).2
      have hcs : (s j, (coordSplit j s).2) = coordSplit j s := rfl
      have hshift : coordSplit j (Function.update s j (levinT (s j))) =
          (levinT (s j), (coordSplit j s).2) := by
        rw [← coordUnsplit_update j s (levinT (s j)), coordSplit_coordUnsplit]
      have heq := huP_eq (s j) ⟨hsj_Icc.1, hsj_lt⟩ (coordSplit j s).2 hy
      rw [levinLinearStep_apply]
      dsimp only [u, gParam, Function.comp_apply] at heq ⊢
      rw [hshift]
      rwa [hcs, coordUnsplit_coordSplit] at heq
  have hu_face : ∀ i : Fin d, (∀ s ∈ unitCube d, s i = 1 → g s = 0) →
      ∀ s ∈ unitCube d, s i = 1 → u s = 0 := by
    intro i hgi s hs hsi
    by_cases hij : i = j
    · subst hij; exact hu_j1 s hs hsi
    · have hy : (coordSplit j s).2 ∈ K := (coordSplit_mapsTo j hs).2
      have hg0 : ∀ t ∈ Icc (0 : ℝ) 1, gParam (t, (coordSplit j s).2) = 0 := by
        intro t ht
        refine hgi (coordUnsplit j (t, (coordSplit j s).2))
          (coordUnsplit_mapsTo j ⟨ht, hy⟩) ?_
        simp [coordSplit, coordUnsplit, hij, hsi]
      exact huP_face (coordSplit j s).2 hy hg0 (s j) (mem_unitCube.1 hs j)
  refine ⟨u, hu_smooth, hu_eq, hu_j1, hu_face, ?_⟩
  intro u' hu'_cont hu'_eq s hs
  let u'Param : ℝ × ({i : Fin d // i ≠ j} → ℝ) → ℂ := u' ∘ coordUnsplit j
  have hu'P_cont : ContinuousOn u'Param (Icc (0 : ℝ) 1 ×ˢ K) :=
    hu'_cont.comp (contDiff_coordUnsplit j).continuous.continuousOn (coordUnsplit_mapsTo j)
  have hu'P_eq : ∀ t ∈ Ico (0 : ℝ) 1, ∀ y ∈ K,
      exp (I * (θ j : ℂ)) * u'Param (levinT t, y) - u'Param (t, y) = gParam (t, y) := by
    intro t ht y hy
    let x : Fin d → ℝ := coordUnsplit j (t, y)
    have hx : x ∈ unitCube d := coordUnsplit_mapsTo j ⟨Ico_subset_Icc_self ht, hy⟩
    have hxj : x j = t := by simp [x, coordUnsplit]
    have hupd : Function.update x j (levinT t) = coordUnsplit j (levinT t, y) := by
      have hy_eq : (coordSplit j x).2 = y := by
        simpa [x] using congrArg Prod.snd (coordSplit_coordUnsplit j (t, y))
      rw [← hy_eq, coordUnsplit_update]
    have heq := hu'_eq x hx (by rw [hxj]; exact ht.2)
    simpa only [levinLinearStep_apply, hxj, hupd, u'Param, gParam, x, Function.comp_apply]
      using heq
  have hpt := huP_uniq u'Param hu'P_cont hu'P_eq (s j) (mem_unitCube.1 hs j)
    (coordSplit j s).2 (coordSplit_mapsTo j hs).2
  have hcs : (s j, (coordSplit j s).2) = coordSplit j s := rfl
  dsimp only [u'Param, u, Function.comp_apply] at hpt ⊢
  rwa [hcs, coordUnsplit_coordSplit] at hpt

private theorem update_levinT_mem_unitCube {d : ℕ} (j : Fin d) {s : Fin d → ℝ}
    (hs : s ∈ unitCube d) :
    Function.update s j (levinT (s j)) ∈ unitCube d := by
  rw [mem_unitCube]
  intro i
  by_cases h : i = j
  · subst h
    rw [Function.update_self]
    exact levinT_mapsTo_Icc (mem_unitCube.1 hs i)
  · simpa [h] using mem_unitCube.1 hs i

private theorem continuousOn_levinLinearStep {d : ℕ} (z : Fin d → ℂ) (j : Fin d)
    {u : (Fin d → ℝ) → ℂ} (hu : ContinuousOn u (unitCube d)) :
    ContinuousOn (levinLinearStep d z j u) (unitCube d) := by
  have hshift : ContinuousOn (fun s : Fin d → ℝ ↦ Function.update s j (levinT (s j)))
      (unitCube d) := by
    refine continuousOn_pi.2 fun i ↦ ?_
    by_cases h : i = j
    · subst h
      have hfun : (fun s : Fin d → ℝ ↦ Function.update s i (levinT (s i)) i) =
          fun s ↦ levinT (s i) := funext fun s ↦ Function.update_self i (levinT (s i)) s
      rw [hfun]
      exact continuousOn_levinT_Icc.comp (continuous_apply i).continuousOn
        fun s hs ↦ mem_unitCube.1 hs i
    · simpa [h] using (continuous_apply i).continuousOn
  rw [levinLinearStep_def]
  exact (continuousOn_const.mul (hu.comp hshift fun s hs ↦ update_levinT_mem_unitCube j hs)).sub
    hu

private theorem continuousOn_foldr_levinLinearStep {d : ℕ} (z : Fin d → ℂ)
    (l : List (Fin d)) {u : (Fin d → ℝ) → ℂ} (hu : ContinuousOn u (unitCube d)) :
    ContinuousOn (l.foldr (levinLinearStep d z) u) (unitCube d) := by
  induction l with
  | nil => exact hu
  | cons j js ih => exact continuousOn_levinLinearStep z j ih

private theorem existsUnique_smooth_foldr_levinLinearStep
    (d : ℕ) (θ : Fin d → ℝ) (l : List (Fin d))
    (hl : ∀ j ∈ l, exp (I * (θ j : ℂ)) ≠ 1)
    {g : (Fin d → ℝ) → ℂ} (hg : ContDiffOn ℝ ∞ g (unitCube d))
    (hg_faces : ∀ j ∈ l, ∀ s ∈ unitCube d, s j = 1 → g s = 0) :
    ∃ u : (Fin d → ℝ) → ℂ,
      ContDiffOn ℝ ∞ u (unitCube d) ∧
      (∀ s ∈ unitCube d,
        l.foldr (levinLinearStep d (fun i ↦ exp (I * (θ i : ℂ)))) u s = g s) ∧
      (∀ i : Fin d, (∀ s ∈ unitCube d, s i = 1 → g s = 0) →
        ∀ s ∈ unitCube d, s i = 1 → u s = 0) ∧
      (∀ u' : (Fin d → ℝ) → ℂ, ContinuousOn u' (unitCube d) →
        (∀ s ∈ unitCubeIco d,
          l.foldr (levinLinearStep d (fun i ↦ exp (I * (θ i : ℂ)))) u' s = g s) →
        EqOn u' u (unitCube d)) := by
  let z : Fin d → ℂ := fun i ↦ exp (I * (θ i : ℂ))
  induction l generalizing g with
  | nil =>
    exact ⟨g, hg, fun _ _ ↦ rfl, fun _ hgi ↦ hgi,
      fun u' hu' heq ↦ eqOn_unitCube_of_eqOn_unitCubeIco hu' hg.continuousOn heq⟩
  | cons j js ih =>
    have hj : exp (I * (θ j : ℂ)) ≠ 1 := hl j List.mem_cons_self
    have hgj : ∀ s ∈ unitCube d, s j = 1 → g s = 0 := hg_faces j List.mem_cons_self
    obtain ⟨w, hw_smooth, hw_eq, _, hw_face, hw_uniq⟩ :=
      existsUnique_smooth_levinLinearStep d θ j hj hg hgj
    have hw_faces_js : ∀ k ∈ js, ∀ s ∈ unitCube d, s k = 1 → w s = 0 :=
      fun k hk ↦ hw_face k (hg_faces k (List.mem_cons_of_mem j hk))
    obtain ⟨u, hu_smooth, hu_eq, hu_face, hu_uniq⟩ :=
      ih (fun k hk ↦ hl k (List.mem_cons_of_mem j hk)) hw_smooth hw_faces_js
    have hu_fold : ∀ s ∈ unitCube d,
        (j :: js).foldr (levinLinearStep d z) u s = g s := by
      intro s hs
      rw [List.foldr_cons, levinLinearStep_apply,
        hu_eq (Function.update s j (levinT (s j))) (update_levinT_mem_unitCube j hs),
        hu_eq s hs, ← levinLinearStep_apply d z j w s]
      exact hw_eq s hs
    refine ⟨u, hu_smooth, hu_fold, fun i hgi ↦ hu_face i (hw_face i hgi), ?_⟩
    intro u' hu'_cont hu'_eq
    let w' : (Fin d → ℝ) → ℂ := js.foldr (levinLinearStep d z) u'
    have hw'_cont : ContinuousOn w' (unitCube d) :=
      continuousOn_foldr_levinLinearStep z js hu'_cont
    have hLw'_eq_g : EqOn (levinLinearStep d z j w') g (unitCube d) :=
      eqOn_unitCube_of_eqOn_unitCubeIco (continuousOn_levinLinearStep z j hw'_cont)
        hg.continuousOn hu'_eq
    have hw'_eq_w : EqOn w' w (unitCube d) :=
      hw_uniq w' hw'_cont fun s hs _ ↦ hLw'_eq_g hs
    exact hu_uniq u' hu'_cont
      (fun s hs ↦ hw'_eq_w (unitCubeIco_subset_unitCube d hs))

/-- Linear-phase factorization of `levinMultiLHS` for `q(x) = ∑ j, x j * θ j` away from the
singular faces `s_j = 1`. -/
theorem levinMultiLHS_eq_foldr_levinLinearStep (d : ℕ) (θ : Fin d → ℝ) (u : (Fin d → ℝ) → ℂ)
    {s : Fin d → ℝ} (hs : ∀ j : Fin d, s j ≠ 1) :
    levinMultiLHS d (fun x ↦ ∑ j : Fin d, x j * θ j) u s =
      (List.finRange d).foldr (levinLinearStep d (fun j ↦ exp (I * (θ j : ℂ)))) u s := by
  have hq : (fun x : Fin d → ℝ ↦ ∑ j : Fin d, x j * θ j) =
      fun x ↦ ∑ j : Fin d, θ j * x j := by
    funext x
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (x j) (θ j)
  rw [hq]
  exact levinMultiLHS_linearPhase d θ u hs

/-- Existence and uniqueness of the distinguished smooth solution to the $d$-dimensional
linear-phase Levin functional equation: if `exp(i θ_j) ≠ 1` for every `j : Fin d` and
`g ∈ C^∞([0, 1]^d, ℂ)` vanishes on every face `s_j = 1`, then there exists a smooth solution
`u ∈ C^∞([0, 1]^d, ℂ)` solving `levinMultiLHS d (fun x ↦ ∑ j, x j * θ j) u s = g s` on
`[0, 1)^d`, vanishing on every face `s_j = 1`, and unique on `[0, 1]^d` among all continuous
solutions. -/
theorem existsUnique_smooth_solution_multi
    (d : ℕ) (θ : Fin d → ℝ) (hθ : ∀ j : Fin d, exp (I * (θ j : ℂ)) ≠ 1)
    {g : (Fin d → ℝ) → ℂ} (hg : ContDiffOn ℝ ∞ g (unitCube d))
    (hg_faces : ∀ j : Fin d, ∀ s ∈ unitCube d, s j = 1 → g s = 0) :
    ∃ u : (Fin d → ℝ) → ℂ,
      ContDiffOn ℝ ∞ u (unitCube d) ∧
      (∀ s ∈ unitCubeIco d,
        levinMultiLHS d (fun x ↦ ∑ j : Fin d, x j * θ j) u s = g s) ∧
      (∀ j : Fin d, ∀ s ∈ unitCube d, s j = 1 → u s = 0) ∧
      (∀ u' : (Fin d → ℝ) → ℂ, ContinuousOn u' (unitCube d) →
        (∀ s ∈ unitCubeIco d,
          levinMultiLHS d (fun x ↦ ∑ j : Fin d, x j * θ j) u' s = g s) →
        EqOn u' u (unitCube d)) := by
  obtain ⟨u, hu_smooth, hu_fold, hu_face, hu_uniq⟩ :=
    existsUnique_smooth_foldr_levinLinearStep d θ (List.finRange d)
      (fun j _ ↦ hθ j) hg (fun j _ ↦ hg_faces j)
  have hu_lhs : ∀ s ∈ unitCubeIco d,
      levinMultiLHS d (fun x ↦ ∑ j : Fin d, x j * θ j) u s = g s := by
    intro s hs
    rw [levinMultiLHS_eq_foldr_levinLinearStep d θ u fun j ↦ (mem_unitCubeIco.1 hs j).2.ne]
    exact hu_fold s (unitCubeIco_subset_unitCube d hs)
  refine ⟨u, hu_smooth, hu_lhs, fun j ↦ hu_face j (hg_faces j), ?_⟩
  intro u' hu'_cont hu'_lhs
  refine hu_uniq u' hu'_cont fun s hs ↦ ?_
  rw [← levinMultiLHS_eq_foldr_levinLinearStep d θ u' fun j ↦ (mem_unitCubeIco.1 hs j).2.ne]
  exact hu'_lhs s hs

/-! ### $d$-Dimensional Series Sum Recovery from Continuous Face-Vanishing Solutions -/

private theorem iteratedFwdDiffList_sub {d : ℕ} (l : List (Fin d))
    (F G : (Fin d → ℕ) → ℂ) (n : Fin d → ℕ) :
    iteratedFwdDiffList l (fun m ↦ F m - G m) n =
      iteratedFwdDiffList l F n - iteratedFwdDiffList l G n := by
  induction l generalizing n with
  | nil => simp only [iteratedFwdDiffList_nil]
  | cons j js ih =>
    simp only [iteratedFwdDiffList_cons, ih]
    ring

private theorem tendsto_iteratedFwdDiffList_update_zero {d : ℕ}
    {js : List (Fin d)} {j : Fin d} (hj : j ∉ js) {H : (Fin d → ℕ) → ℂ}
    (hlim : ∀ n : Fin d → ℕ, Tendsto (fun m : ℕ ↦ H (Function.update n j m)) atTop (𝓝 0))
    (n : Fin d → ℕ) :
    Tendsto (fun m : ℕ ↦ iteratedFwdDiffList js H (Function.update n j m)) atTop (𝓝 0) := by
  induction js generalizing n with
  | nil => simpa only [iteratedFwdDiffList_nil] using hlim n
  | cons k ks ih =>
    have hjk : j ≠ k := fun h ↦ hj (by simp [h])
    have hj_ks : j ∉ ks := fun h ↦ hj (List.mem_cons_of_mem k h)
    have h1 := ih hj_ks (Function.update n k (n k + 1))
    have h2 := ih hj_ks n
    simpa only [sub_self] using (h1.sub h2).congr fun m ↦ by
      rw [iteratedFwdDiffList_cons, Function.update_of_ne hjk.symm,
        Function.update_comm hjk]

private theorem eq_zero_of_iteratedFwdDiffList_eq_zero {d : ℕ}
    {l : List (Fin d)} (hl : l.Nodup) {H : (Fin d → ℕ) → ℂ}
    (hdiff : ∀ n : Fin d → ℕ, iteratedFwdDiffList l H n = 0)
    (hlim : ∀ j ∈ l, ∀ n : Fin d → ℕ,
      Tendsto (fun m : ℕ ↦ H (Function.update n j m)) atTop (𝓝 0)) :
    ∀ n : Fin d → ℕ, H n = 0 := by
  induction l with
  | nil => intro n; simpa only [iteratedFwdDiffList_nil] using hdiff n
  | cons j js ih =>
    rw [List.nodup_cons] at hl
    let G : (Fin d → ℕ) → ℂ := iteratedFwdDiffList js H
    have hG_zero : ∀ n : Fin d → ℕ, G n = 0 := by
      intro n
      have hconst : ∀ m : ℕ, G (Function.update n j m) = G (Function.update n j 0) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          have hstep := hdiff (Function.update n j m)
          rw [iteratedFwdDiffList_cons, Function.update_self, Function.update_idem] at hstep
          exact (sub_eq_zero.1 hstep).trans ihm
      have hG_lim : Tendsto (fun m : ℕ ↦ G (Function.update n j m)) atTop (𝓝 0) :=
        tendsto_iteratedFwdDiffList_update_zero hl.1 (hlim j List.mem_cons_self) n
      have h0 : G (Function.update n j 0) = 0 :=
        tendsto_nhds_unique (tendsto_const_nhds.congr fun m ↦ (hconst m).symm) hG_lim
      calc G n
          = G (Function.update n j (n j)) := by rw [Function.update_eq_self]
        _ = G (Function.update n j 0) := hconst (n j)
        _ = 0 := h0
    exact ih hl.2 hG_zero fun k hk ↦ hlim k (List.mem_cons_of_mem j hk)

/-- Any continuous function `u` on `[0, 1]^d` vanishing on all faces `s_j = 1` and solving
`levinMultiLHS d q u s = f(B(s))` on `[0, 1)^d` for an absolutely convergent series
`∑_{k ∈ ℕ^d} f(k) exp(i q(k))` agrees with `seriesTailMulti d f q` at every collocation lattice
point `levinNodeVec n`. -/
theorem eq_seriesTailMulti_of_functionalEq
    {d : ℕ} {f : (Fin d → ℝ) → ℂ} {q : (Fin d → ℝ) → ℝ} {u : (Fin d → ℝ) → ℂ}
    (hs : Summable fun k : Fin d → ℕ ↦
      f (fun j ↦ (k j : ℝ)) * exp (I * (q (fun j ↦ (k j : ℝ)) : ℂ)))
    (hu_cont : ContinuousOn u (unitCube d))
    (hu_eq : ∀ s ∈ unitCubeIco d, levinMultiLHS d q u s = f (levinBVec s))
    (hu_faces : ∀ j : Fin d, ∀ s ∈ unitCube d, s j = 1 → u s = 0)
    (n : Fin d → ℕ) :
    u (levinNodeVec n) = seriesTailMulti d f q n := by
  let F : (Fin d → ℕ) → ℂ :=
    fun m ↦ u (levinNodeVec m) * exp (I * (q (fun j ↦ (m j : ℝ)) : ℂ))
  let P : (Fin d → ℕ) → ℂ :=
    fun m ↦ seriesTailMulti d f q m * exp (I * (q (fun j ↦ (m j : ℝ)) : ℂ))
  have hF_diff : ∀ m : Fin d → ℕ,
      iteratedFwdDiff d F m =
        f (fun j ↦ (m j : ℝ)) * exp (I * (q (fun j ↦ (m j : ℝ)) : ℂ)) := by
    intro m
    have hnode := hu_eq (levinNodeVec m) (levinNodeVec_mem_unitCubeIco m)
    have hB : levinBVec (levinNodeVec m) = fun j ↦ (m j : ℝ) := by
      ext j; simp only [levinBVec_apply, levinNodeVec_apply, levinB_levinNode]
    have hH (ε : Fin d → Bool) :
        levinHadamardArg ε (levinNodeVec m) =
          levinNodeVec (fun j ↦ m j + if ε j then 1 else 0) := by
      ext j; simp only [levinHadamardArg_apply, levinNodeVec_apply]
      cases ε j
      · simp
      · simp only [ite_true]; rw [← levinNode_succ]
    have hPh (ε : Fin d → Bool) :
        levinPhaseArg ε (levinNodeVec m) =
          fun j ↦ ((m j + if ε j then 1 else 0 : ℕ) : ℝ) := by
      ext j
      simp only [levinPhaseArg_apply, levinNodeVec_apply, levinA_levinNode, levinB_levinNode]
      cases ε j <;> simp
    rw [levinMultiLHS_apply, hB] at hnode
    have hmul := congrArg (· * exp (I * (q (fun j ↦ (m j : ℝ)) : ℂ))) hnode
    rw [Finset.sum_mul] at hmul
    rw [iteratedFwdDiff_eq_sum, ← hmul]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [hH ε, hPh ε]
    have hexp : exp (I * (q (fun j ↦ (m j : ℝ)) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    dsimp only [F]
    field_simp [hexp]
  have hH_diff : ∀ m : Fin d → ℕ,
      iteratedFwdDiffList (List.finRange d) (fun k ↦ F k - P k) m = 0 := by
    intro m
    rw [iteratedFwdDiffList_sub, ← iteratedFwdDiff_apply, ← iteratedFwdDiff_apply,
      hF_diff m, iteratedFwdDiff_seriesTailMulti_mul_cexp hs m, sub_self]
  have hH_lim : ∀ j ∈ List.finRange d, ∀ m : Fin d → ℕ,
      Tendsto (fun r : ℕ ↦ (fun k ↦ F k - P k) (Function.update m j r)) atTop (𝓝 0) := by
    intro j _ m
    have hP_lim : Tendsto (fun r : ℕ ↦ P (Function.update m j r)) atTop (𝓝 0) :=
      tendsto_mul_cexp_zero (fun r ↦ q (fun i ↦ ((Function.update m j r i : ℕ) : ℝ)))
        (tendsto_seriesTailMulti_coord_zero hs m j)
    let target : Fin d → ℝ := Function.update (levinNodeVec m) j 1
    have htarget_mem : target ∈ unitCube d := by
      rw [mem_unitCube]
      intro i
      by_cases h : i = j
      · subst h; simp [target]
      · simpa [target, h] using
          mem_unitCube.1 (unitCubeIco_subset_unitCube d (levinNodeVec_mem_unitCubeIco m)) i
    have hnode_lim : Tendsto (fun r : ℕ ↦ levinNodeVec (Function.update m j r))
        atTop (𝓝[unitCube d] target) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_pi_nhds.2 fun i ↦ ?_)
        (Filter.Eventually.of_forall fun r ↦
          unitCubeIco_subset_unitCube d (levinNodeVec_mem_unitCubeIco _))
      by_cases h : i = j
      · subst h
        simp only [target, levinNodeVec_apply, Function.update_self]
        exact tendsto_levinNode
      · simp [target, h]
    have hu_lim : Tendsto (fun r : ℕ ↦ u (levinNodeVec (Function.update m j r)))
        atTop (𝓝 0) := by
      have hc := (hu_cont target htarget_mem).tendsto.comp hnode_lim
      rwa [hu_faces j target htarget_mem (by simp [target])] at hc
    have hF_lim : Tendsto (fun r : ℕ ↦ F (Function.update m j r)) atTop (𝓝 0) :=
      tendsto_mul_cexp_zero (fun r ↦ q (fun i ↦ ((Function.update m j r i : ℕ) : ℝ))) hu_lim
    simpa only [sub_self] using hF_lim.sub hP_lim
  have hFP_eq : F n - P n = 0 :=
    eq_zero_of_iteratedFwdDiffList_eq_zero (List.nodup_finRange d) hH_diff hH_lim n
  have hmul_eq : F n = P n := sub_eq_zero.1 hFP_eq
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) hmul_eq

/-- Evaluation of an absolutely convergent $d$-dimensional linear-phase series
`S = ∑_{k ∈ ℕ^d} f(k) exp(i ∑_j k_j θ_j)` via `(-1)^d * u(0)` for any continuous solution `u` on
`[0, 1]^d` vanishing on all faces `s_j = 1` (in particular, the unique smooth solution from
`existsUnique_smooth_solution_multi`). -/
theorem tsum_eq_smooth_solution_multi
    {d : ℕ} {θ : Fin d → ℝ} {f g u : (Fin d → ℝ) → ℂ}
    (hs : Summable fun k : Fin d → ℕ ↦
      f (fun j ↦ (k j : ℝ)) * exp (I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)))
    (hfg : ∀ s ∈ unitCubeIco d, g s = f (levinBVec s))
    (hu_cont : ContinuousOn u (unitCube d))
    (hu_eq : ∀ s ∈ unitCubeIco d,
      levinMultiLHS d (fun x ↦ ∑ j : Fin d, x j * θ j) u s = g s)
    (hu_faces : ∀ j : Fin d, ∀ s ∈ unitCube d, s j = 1 → u s = 0) :
    (∑' k : Fin d → ℕ,
        f (fun j ↦ (k j : ℝ)) * exp (I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ))) =
      (-1 : ℂ) ^ d * u 0 := by
  let q : (Fin d → ℝ) → ℝ := fun x ↦ ∑ j : Fin d, x j * θ j
  have hinterp : ∀ n : Fin d → ℕ, u (levinNodeVec n) = seriesTailMulti d f q n :=
    eq_seriesTailMulti_of_functionalEq hs hu_cont
      (fun s hs' ↦ (hu_eq s hs').trans (hfg s hs')) hu_faces
  rw [tsum_eq_u_zero_of_seriesTailMulti (f := f) (q := q) hs hinterp]
  simp [q]

/-! ### Joint Hypothesis Non-Vacuity Witness in Dimension $d$ -/

/-- Joint non-vacuity witness for `existsUnique_smooth_solution_multi` in arbitrary dimension `d`
at `θ_j = 1` and `g(s) = ∏ j, (1 - s_j)²`, confirming nontriviality `∃ s ∈ [0, 1]^d, u s ≠ 0`. -/
theorem existsUnique_smooth_solution_multi_nonvacuous (d : ℕ) :
    let θ : Fin d → ℝ := fun _ ↦ 1
    let g : (Fin d → ℝ) → ℂ := fun s ↦ ∏ j : Fin d, ((1 - s j : ℝ) : ℂ) ^ 2
    (∀ j : Fin d, exp (I * (θ j : ℂ)) ≠ 1) ∧
      ContDiffOn ℝ ∞ g (unitCube d) ∧
      (∀ j : Fin d, ∀ s ∈ unitCube d, s j = 1 → g s = 0) ∧
      ∃ u : (Fin d → ℝ) → ℂ,
        ContDiffOn ℝ ∞ u (unitCube d) ∧
        (∀ s ∈ unitCubeIco d,
          levinMultiLHS d (fun x ↦ ∑ j : Fin d, x j * θ j) u s = g s) ∧
        (∀ j : Fin d, ∀ s ∈ unitCube d, s j = 1 → u s = 0) ∧
        ∃ s ∈ unitCube d, u s ≠ 0 := by
  dsimp only
  let θ : Fin d → ℝ := fun _ ↦ 1
  let g : (Fin d → ℝ) → ℂ := fun s ↦ ∏ j : Fin d, ((1 - s j : ℝ) : ℂ) ^ 2
  have hθ : ∀ j : Fin d, exp (I * (θ j : ℂ)) ≠ 1 := fun _ ↦ exp_I_one_ne_one
  have hg_global : ContDiff ℝ ∞ g := by
    classical
    have hprod : ∀ A : Finset (Fin d),
        ContDiff ℝ ∞ (fun s : Fin d → ℝ ↦ ∏ j ∈ A, ((1 - s j : ℝ) : ℂ) ^ 2) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : Fin d → ℝ ↦ (1 : ℂ))
      | insert j A hj ih =>
        have hfac : ContDiff ℝ ∞ (fun s : Fin d → ℝ ↦ ((1 - s j : ℝ) : ℂ) ^ 2) :=
          (Complex.ofRealCLM.contDiff.comp
            (contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j))).pow 2
        have heq : (fun s : Fin d → ℝ ↦ ∏ i ∈ insert j A, ((1 - s i : ℝ) : ℂ) ^ 2) =
            fun s ↦ ((1 - s j : ℝ) : ℂ) ^ 2 * ∏ i ∈ A, ((1 - s i : ℝ) : ℂ) ^ 2 :=
          funext fun _ ↦ Finset.prod_insert hj
        rw [heq]
        exact hfac.mul ih
    exact hprod Finset.univ
  have hg : ContDiffOn ℝ ∞ g (unitCube d) := hg_global.contDiffOn
  have hg_faces : ∀ j : Fin d, ∀ s ∈ unitCube d, s j = 1 → g s = 0 := by
    intro j s _ hsj
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hsj])
  obtain ⟨u, hu_smooth, hu_lhs, hu_faces, _⟩ :=
    existsUnique_smooth_solution_multi d θ hθ hg hg_faces
  refine ⟨hθ, hg, hg_faces, u, hu_smooth, hu_lhs, hu_faces, ?_⟩
  by_contra hzero
  push Not at hzero
  have h0_Ico : (0 : Fin d → ℝ) ∈ unitCubeIco d := by
    rw [mem_unitCubeIco]; intro _; exact ⟨le_rfl, zero_lt_one⟩
  have hH_mem : ∀ ε : Fin d → Bool, levinHadamardArg ε (0 : Fin d → ℝ) ∈ unitCube d := by
    intro ε
    rw [mem_unitCube]
    intro j
    rw [levinHadamardArg_apply]
    cases ε j
    · exact ⟨le_rfl, zero_le_one⟩
    · simpa using levinT_mapsTo_Icc (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
  have heval := hu_lhs 0 h0_Ico
  rw [levinMultiLHS_apply] at heval
  have hlhs0 : (∑ ε : Fin d → Bool,
      (-1 : ℂ) ^ (d - (Finset.univ.filter fun j ↦ ε j).card) *
        u (levinHadamardArg ε 0) *
        (exp (I * ((∑ j : Fin d, levinPhaseArg ε 0 j * θ j : ℝ) : ℂ)) /
          exp (I * ((∑ j : Fin d, levinBVec (0 : Fin d → ℝ) j * θ j : ℝ) : ℂ)))) = 0 :=
    Finset.sum_eq_zero fun ε _ ↦ by rw [hzero _ (hH_mem ε)]; ring
  have hg0 : g 0 = 1 := by simp [g]
  rw [hlhs0, hg0] at heval
  exact zero_ne_one heval

end Papers.arxiv_2609_06152
