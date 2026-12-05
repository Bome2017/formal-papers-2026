module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Shapiro, "Frenet turns",
   arXiv:2606.10606, https://arxiv.org/abs/2606.10606v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2606_10606.ConstantControls
public import Papers.arxiv_2606_10606.ControlObstruction
public import Papers.arxiv_2606_10606.FrenetSystem

import PaperLib.Geometry.Sphere.GreatSubsphere
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Decorated Turn Vectors, Higher-Dimensional Openings, and Frame Length Bounds

Formalization of Sections 4, 5, and 6 of Boris Shapiro's *Frenet Turns* (`arXiv:2606.10606`):
decorated turn vectors `(p, q)` in `ℝ⁴`, strong accessibility of all nonresonant positive pairs
`p ≠ q` and of `(1, 2)`, non-accessibility of `(p, 0)`, resonance splitting for `p = q`,
higher-dimensional decorated turn vectors `(p_1, …, p_r)` in even dimensions `2r`, smooth
constant-control openings for distinct positive entries and `(1, 2, …, r)`, odd-dimensional
constant-control drift obstruction in `ℝ^{2r+1}`, and Frenet frame-length lower (`2π√2`) and
upper (`2π√5`, `2π√(r(r+1)(2r+1)/6)`) bounds.

## Main declarations

* `Papers.arxiv_2606_10606.decoratedBoundaryControl4D`,
  `Papers.arxiv_2606_10606.decoratedBoundaryFrame4D`,
  `Papers.arxiv_2606_10606.IsStronglyAccessible4D`,
  `Papers.arxiv_2606_10606.not_isStronglyAccessible4D_zero`,
  `Papers.arxiv_2606_10606.thm_constant_control_opening`,
  `Papers.arxiv_2606_10606.isStronglyAccessible4D_of_ne`,
  `Papers.arxiv_2606_10606.cor_first_one_turn`,
  `Papers.arxiv_2606_10606.rem_resonance_4d`: four-dimensional decorated turn vectors and
  nonresonant constant-control openings.
* `Papers.arxiv_2606_10606.decoratedBoundaryControlEven`,
  `Papers.arxiv_2606_10606.decoratedBoundaryFrameEven`,
  `Papers.arxiv_2606_10606.IsStronglyAccessibleEven`,
  `Papers.arxiv_2606_10606.thm_even_constant_openings`,
  `Papers.arxiv_2606_10606.isStronglyAccessibleEven_of_pairwise_ne`,
  `Papers.arxiv_2606_10606.cor_even_one_turn`,
  `Papers.arxiv_2606_10606.prop_odd_constant_obstruction`: even-dimensional constant-control
  openings and odd-dimensional constant-control obstruction.
* `Papers.arxiv_2606_10606.fenchel_tangent_indicatrix_bound`,
  `Papers.arxiv_2606_10606.universal_frameLength_lower_bound_4d`,
  `Papers.arxiv_2606_10606.const_frameLength_even`,
  `Papers.arxiv_2606_10606.openings4D`, `Papers.arxiv_2606_10606.openingsEven`,
  `Papers.arxiv_2606_10606.sInf_frameLength_openings4D_le`,
  `Papers.arxiv_2606_10606.sInf_frameLength_first_one_turn_le`,
  `Papers.arxiv_2606_10606.sInf_frameLength_openingsEven_le`,
  `Papers.arxiv_2606_10606.sInf_frameLength_even_one_turn_le`: universal frame-length lower
  bound `2π√2` in `ℝ⁴` and decorated opening infimum upper bounds in dimensions `4` and `2r`.

## Source correspondence

* `NumberOfTurnsFF_Checked.tex`:
  - Section 4, `\label{def:accessible-turn-vector}`:
    `decoratedBoundaryControl4D`, `decoratedBoundaryFrame4D`, `decoratedBoundaryFrame4D_eq_blocks`,
    `IsStronglyAccessible4D`, `not_isStronglyAccessible4D_zero`.
  - Section 1 `\label{thm:opening-intro}` and Section 4 `\label{thm:constant-control-opening}`:
    `thm_constant_control_opening`, `isStronglyAccessible4D_of_ne`.
  - Section 4, `\label{cor:first-one-turn}` and `\label{rem:resonance}`:
    `cor_first_one_turn`, `rem_resonance_4d`.
  - Section 5, `\label{prop:odd-constant-obstruction}`:
    `decoratedBoundaryControlEven`, `decoratedBoundaryFrameEven`, `IsStronglyAccessibleEven`,
    `thm_even_constant_openings`, `isStronglyAccessibleEven_of_pairwise_ne`,
    `cor_even_one_turn`, `prop_odd_constant_obstruction`.
  - Section 6, `\label{eq:universal-length-bound}` and decorated infimum bounds:
    `fenchel_tangent_indicatrix_bound`, `universal_frameLength_lower_bound_4d`,
    `const_frameLength_even`, `sInf_frameLength_openings4D_le`,
    `sInf_frameLength_first_one_turn_le`, `sInf_frameLength_openingsEven_le`,
    `sInf_frameLength_even_one_turn_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2606_10606

/-! ### Helper for Constant Closed Frenet Trajectories -/

private lemma isClosedFrenetTrajectory_proof_irrel {n : ℕ} {hn₁ hn₂ : 0 < n}
    {u : ℝ → Fin (n - 1) → ℝ} {T : ℝ}
    (h : IsClosedFrenetTrajectory n hn₁ u T) :
    IsClosedFrenetTrajectory n hn₂ u T := by
  obtain ⟨hT, hpos, hframe, hbase⟩ := h
  refine ⟨hT, hpos, hframe, ?_⟩
  have hfe : frameVec n u ⟨0, hn₁⟩ = frameVec n u ⟨0, hn₂⟩ := rfl
  rw [frenetBaseCurve_def, hfe] at hbase
  exact hbase

private lemma isClosedFrenetTrajectory_const {n : ℕ} (hn : 0 < n) (a : Fin (n - 1) → ℝ)
    {T : ℝ} (hT : 0 < T) (ha : ∀ i : Fin (n - 1), 0 < a i)
    (hexp : NormedSpace.exp (T • constFrenetMatrix n a) = 1)
    (hint : (∫ t in (0 : ℝ)..T,
      NormedSpace.exp (t • constFrenetMatrix n a) *ᵥ Pi.single ⟨0, hn⟩ 1) = 0) :
    IsClosedFrenetTrajectory n hn (fun _ ↦ a) T := by
  refine ⟨hT, ⟨continuous_const, fun _ _ i ↦ ha i⟩, ?_, ?_⟩
  · rw [frenetFrame_const_eq_exp, hexp]
  · rw [frenetBaseCurve_const_eq hn a T, hint]
    ext i
    simp

/-! ### 1. Decorated Turn Vectors in Dimension Four (Section 4) -/

section FourDimDecorated

/-- Degenerate boundary control `(p, 0, q)` in dimension four. -/
def decoratedBoundaryControl4D (p q : ℕ) : Fin 3 → ℝ :=
  ![(p : ℝ), 0, (q : ℝ)]

/-- Definitional unfolding of `decoratedBoundaryControl4D`. -/
theorem decoratedBoundaryControl4D_def (p q : ℕ) :
    decoratedBoundaryControl4D p q = ![(p : ℝ), 0, (q : ℝ)] :=
  rfl

/-- Degenerate boundary Frenet frame `E_{p,q}(t)` generated by constant controls `(p, 0, q)`. -/
noncomputable def decoratedBoundaryFrame4D (p q : ℕ) (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  frenetFrame 4 (fun _ ↦ decoratedBoundaryControl4D p q) t

/-- Definitional unfolding of `decoratedBoundaryFrame4D`. -/
theorem decoratedBoundaryFrame4D_def (p q : ℕ) (t : ℝ) :
    decoratedBoundaryFrame4D p q t = frenetFrame 4 (fun _ ↦ decoratedBoundaryControl4D p q) t :=
  rfl

private noncomputable def toMat4 : (Fin 4 → Fin 4 → ℝ) →L[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma toMat4_eq (M : Fin 4 → Fin 4 → ℝ) :
    toMat4 M = M := rfl

/-- Block-diagonal rotation matrix `R_{12}(p t) ⊕ R_{34}(q t)` coinciding with
`decoratedBoundaryFrame4D p q t`. -/
theorem decoratedBoundaryFrame4D_eq_blocks (p q : ℕ) (t : ℝ) :
    decoratedBoundaryFrame4D p q t =
      !![Real.cos (p * t), -Real.sin (p * t), 0, 0;
         Real.sin (p * t),  Real.cos (p * t), 0, 0;
         0, 0, Real.cos (q * t), -Real.sin (q * t);
         0, 0, Real.sin (q * t),  Real.cos (q * t)] := by
  let R₀ : ℝ → Fin 4 → Fin 4 → ℝ := fun s ↦
    !![Real.cos (p * s), -Real.sin (p * s), 0, 0;
       Real.sin (p * s),  Real.cos (p * s), 0, 0;
       0, 0, Real.cos (q * s), -Real.sin (q * s);
       0, 0, Real.sin (q * s),  Real.cos (q * s)]
  let R : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ toMat4 (R₀ s)
  have hB : frenetMatrix 4 (decoratedBoundaryControl4D p q) =
      !![0, -(p : ℝ), 0, 0;
         (p : ℝ), 0, 0, 0;
         0, 0, 0, -(q : ℝ);
         0, 0, (q : ℝ), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [frenetMatrix_apply, decoratedBoundaryControl4D]
  have hderiv₀ : ∀ s : ℝ, HasDerivAt R₀ (fun i j ↦
      (R s * frenetMatrix 4 (decoratedBoundaryControl4D p q)) i j) s := by
    intro s
    rw [hB, hasDerivAt_pi]
    intro i
    rw [hasDerivAt_pi]
    intro j
    have hcp : HasDerivAt (fun r : ℝ ↦ Real.cos (r * (p : ℝ)))
        (-(p : ℝ) * Real.sin (s * (p : ℝ))) s := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_cos ((p : ℝ) * s)).comp s ((hasDerivAt_id s).const_mul (p : ℝ))
    have hsp : HasDerivAt (fun r : ℝ ↦ Real.sin (r * (p : ℝ)))
        ((p : ℝ) * Real.cos (s * (p : ℝ))) s := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_sin ((p : ℝ) * s)).comp s ((hasDerivAt_id s).const_mul (p : ℝ))
    have hspn : HasDerivAt (fun r : ℝ ↦ -Real.sin (r * (p : ℝ)))
        (-(p : ℝ) * Real.cos (s * (p : ℝ))) s := by
      convert hsp.neg using 1
      ring
    have hcq : HasDerivAt (fun r : ℝ ↦ Real.cos (r * (q : ℝ)))
        (-(q : ℝ) * Real.sin (s * (q : ℝ))) s := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_cos ((q : ℝ) * s)).comp s ((hasDerivAt_id s).const_mul (q : ℝ))
    have hsq : HasDerivAt (fun r : ℝ ↦ Real.sin (r * (q : ℝ)))
        ((q : ℝ) * Real.cos (s * (q : ℝ))) s := by
      simpa [Function.comp_def, mul_comm] using
        (Real.hasDerivAt_sin ((q : ℝ) * s)).comp s ((hasDerivAt_id s).const_mul (q : ℝ))
    have hsqn : HasDerivAt (fun r : ℝ ↦ -Real.sin (r * (q : ℝ)))
        (-(q : ℝ) * Real.cos (s * (q : ℝ))) s := by
      convert hsq.neg using 1
      ring
    simp only [R]
    simp_rw [toMat4_eq]
    fin_cases i <;> fin_cases j <;>
      first
      | simpa [R₀] using hasDerivAt_const s 0
      | simpa [R₀, mul_comm] using hcp
      | simpa [R₀, mul_comm] using hspn
      | simpa [R₀, mul_comm] using hsp
      | simpa [R₀, mul_comm] using hcq
      | simpa [R₀, mul_comm] using hsqn
      | simpa [R₀, mul_comm] using hsq
  have hderiv : ∀ s : ℝ,
      HasDerivAt R (R s * frenetMatrix 4 (decoratedBoundaryControl4D p q)) s := by
    intro s
    exact (toMat4.hasFDerivAt.comp_hasDerivAt s (hderiv₀ s)).congr_deriv (by ext i j; rfl)
  have hsol := TauCeti.eq_mul_dysonSeries
    (continuous_frenetMatrix (n := 4) continuous_const) (f := R) hderiv t
  have h0 : R 0 = 1 := by
    ext i j
    change toMat4 (R₀ 0) i j = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j
    rw [toMat4_eq]
    fin_cases i <;> fin_cases j <;> simp [R₀]
  rw [h0, one_mul] at hsol
  dsimp only [R] at hsol
  rw [toMat4_eq] at hsol
  exact hsol.symm

/-- A four-dimensional decorated turn vector `(p, q)` is strongly accessible if for every `η > 0`
there exists a closed positive Frenet trajectory on `[0, 2π]` within `η` of `(p, 0, q)` in
uniform norm. -/
def IsStronglyAccessible4D (p q : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ u : ℝ → Fin 3 → ℝ,
      IsClosedFrenetTrajectory 4 (by omega) u (2 * Real.pi) ∧
      ∀ t ∈ Set.Icc 0 (2 * Real.pi),
        |u t 0 - (p : ℝ)| + |u t 1| + |u t 2 - (q : ℝ)| < η

/-- Definitional unfolding of `IsStronglyAccessible4D`. -/
theorem isStronglyAccessible4D_def (p q : ℕ) :
    IsStronglyAccessible4D p q ↔
      ∀ η : ℝ, 0 < η →
        ∃ u : ℝ → Fin 3 → ℝ,
          IsClosedFrenetTrajectory 4 (by omega) u (2 * Real.pi) ∧
          ∀ t ∈ Set.Icc 0 (2 * Real.pi),
            |u t 0 - (p : ℝ)| + |u t 1| + |u t 2 - (q : ℝ)| < η :=
  Iff.rfl

/-- Characterization of `IsStronglyAccessible4D`. -/
@[simp, grind =]
theorem isStronglyAccessible4D_iff (p q : ℕ) :
    IsStronglyAccessible4D p q ↔
      ∀ η : ℝ, 0 < η →
        ∃ u : ℝ → Fin 3 → ℝ,
          IsClosedFrenetTrajectory 4 (by omega) u (2 * Real.pi) ∧
          ∀ t ∈ Set.Icc 0 (2 * Real.pi),
            |u t 0 - (p : ℝ)| + |u t 1| + |u t 2 - (q : ℝ)| < η :=
  Iff.rfl

/-- Undecorated turn vectors `(p, 0)` are not strongly accessible in dimension four. -/
theorem not_isStronglyAccessible4D_zero (p : ℕ) : ¬ IsStronglyAccessible4D p 0 := by
  intro hacc
  obtain ⟨u, ⟨_, hpos, hframe, _⟩, hclose⟩ := hacc (1 / 2) (by norm_num)
  have hob := strong_control_obstruction_L1 (n := 4) (by omega) Real.two_pi_pos hpos hframe
  change 2 * Real.pi ≤ (∫ t in (0 : ℝ)..2 * Real.pi, |u t 1|) +
    (∫ t in (0 : ℝ)..2 * Real.pi, |u t 2|) at hob
  have h1 : IntervalIntegrable (fun t ↦ |u t 1|) volume 0 (2 * Real.pi) :=
    ((continuous_apply 1).comp hpos.1).abs.intervalIntegrable 0 (2 * Real.pi)
  have h2 : IntervalIntegrable (fun t ↦ |u t 2|) volume 0 (2 * Real.pi) :=
    ((continuous_apply 2).comp hpos.1).abs.intervalIntegrable 0 (2 * Real.pi)
  have hle : (∫ t in (0 : ℝ)..2 * Real.pi, |u t 1|) +
      (∫ t in (0 : ℝ)..2 * Real.pi, |u t 2|) ≤
      ∫ _ in (0 : ℝ)..2 * Real.pi, (1 / 2 : ℝ) := by
    rw [← intervalIntegral.integral_add h1 h2]
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le (h1.add h2)
      intervalIntegrable_const fun t ht ↦ ?_
    have ht_lt := hclose t ht
    simp only [Nat.cast_zero, sub_zero] at ht_lt
    linarith [abs_nonneg (u t 0 - (p : ℝ))]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith [Real.pi_pos]

/-- **Constant-control opening in dimension four**: for any distinct positive integers `p ≠ q`,
for all sufficiently small `ε > 0` there exist positive constants `a_ε → p` and `c_ε → q` such
that the constant control `(a_ε, ε, c_ε)` generates a closed positive Frenet trajectory on
`[0, 2π]`. -/
theorem thm_constant_control_opening (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) :
    ∃ ε₀ > 0, ∃ a c : ℝ → ℝ,
      Tendsto a (𝓝[>] 0) (𝓝 (p : ℝ)) ∧
      Tendsto c (𝓝[>] 0) (𝓝 (q : ℝ)) ∧
      ∀ ε ∈ Set.Ioo 0 ε₀,
        0 < a ε ∧ 0 < c ε ∧
        IsClosedFrenetTrajectory 4 (by omega) (fun _ ↦ ![a ε, ε, c ε]) (2 * Real.pi) := by
  obtain ⟨ε₀, hε₀, a, c, ha_lim, hc_lim, hopen⟩ :=
    exists_four_dim_constant_opening p q hp hq hpq
  refine ⟨ε₀, hε₀, a, c, ha_lim, hc_lim, fun ε hε ↦ ?_⟩
  obtain ⟨ha_pos, hc_pos, hexp, hint⟩ := hopen ε hε
  have hclosed_traj :
      IsClosedFrenetTrajectory 4 (by omega) (fun _ ↦ ![a ε, ε, c ε]) (2 * Real.pi) := by
    have h0eq : (⟨0, (by omega : 0 < 4)⟩ : Fin 4) = 0 := rfl
    have hint' : (∫ t in (0 : ℝ)..2 * Real.pi,
        NormedSpace.exp (t • constFrenetMatrix 4 ![a ε, ε, c ε]) *ᵥ
          Pi.single ⟨0, (by omega : 0 < 4)⟩ 1) = 0 := by
      simpa only [h0eq] using hint
    exact isClosedFrenetTrajectory_const (n := 4) (by omega) ![a ε, ε, c ε] Real.two_pi_pos
      (fun i ↦ by fin_cases i <;> [exact ha_pos; exact hε.1; exact hc_pos]) hexp hint'
  exact ⟨ha_pos, hc_pos, isClosedFrenetTrajectory_proof_irrel hclosed_traj⟩

/-- Every nonresonant four-dimensional turn vector `(p, q)` (`p, q > 0`, `p ≠ q`) is strongly
accessible. -/
theorem isStronglyAccessible4D_of_ne (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) :
    IsStronglyAccessible4D p q := by
  obtain ⟨ε₀, hε₀, a, c, ha_lim, hc_lim, hclosed⟩ :=
    thm_constant_control_opening p q hp hq hpq
  intro η hη
  have ha_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |a ε - (p : ℝ)| < η / 3 := by
    have h := (Metric.tendsto_nhds.1 ha_lim) (η / 3) (by positivity)
    simpa [Real.dist_eq] using h
  have hc_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |c ε - (q : ℝ)| < η / 3 := by
    have h := (Metric.tendsto_nhds.1 hc_lim) (η / 3) (by positivity)
    simpa [Real.dist_eq] using h
  have hε_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 (min ε₀ (η / 3)) :=
    eventually_nhdsWithin_iff.2 <|
      (eventually_lt_nhds (lt_min hε₀ (by positivity))).mono fun _ hlt hpos ↦ ⟨hpos, hlt⟩
  obtain ⟨ε, hε_mem, ha_lt, hc_lt⟩ := (hε_ev.and (ha_ev.and hc_ev)).exists
  have hε_ioo : ε ∈ Set.Ioo 0 ε₀ := ⟨hε_mem.1, hε_mem.2.trans_le (min_le_left _ _)⟩
  have hε_eta : |ε| < η / 3 := by
    rw [abs_of_pos hε_mem.1]
    exact hε_mem.2.trans_le (min_le_right _ _)
  obtain ⟨_, _, htraj⟩ := hclosed ε hε_ioo
  refine ⟨fun _ ↦ ![a ε, ε, c ε], isClosedFrenetTrajectory_proof_irrel htraj, fun t _ ↦ ?_⟩
  have h0 : (![a ε, ε, c ε] : Fin 3 → ℝ) 0 = a ε := rfl
  have h1 : (![a ε, ε, c ε] : Fin 3 → ℝ) 1 = ε := rfl
  have h2 : (![a ε, ε, c ε] : Fin 3 → ℝ) 2 = c ε := rfl
  dsimp only
  rw [h0, h1, h2]
  linarith

/-- The decorated turn vector `(1, 2)` is strongly accessible and is the lexicographically
smallest nonresonant decorated turn vector with at least one tangent and normal turn. -/
theorem cor_first_one_turn :
    IsStronglyAccessible4D 1 2 ∧
      ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → p ≠ q → (1 < p ∨ (p = 1 ∧ 2 ≤ q)) := by
  refine ⟨isStronglyAccessible4D_of_ne 1 2 Nat.one_pos Nat.two_pos (by decide), ?_⟩
  intro p q hp hq hpq
  omega

/-- Resonance splitting in dimension four: for `p ≥ 1` and nonzero middle control `ε ≠ 0`,
`constFrenetMatrix 4 ![a, ε, c]` never satisfies `B ^ 2 + p ^ 2 • 1 = 0` or has characteristic
polynomial `(X ^ 2 + p ^ 2) ^ 2`. -/
theorem rem_resonance_4d (p : ℕ) (hp : 0 < p) (a ε c : ℝ) (hε : ε ≠ 0) :
    let B := constFrenetMatrix 4 ![a, ε, c]
    B ^ 2 + ((p : ℝ) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) ≠ 0 ∧
      B.charpoly ≠ (Polynomial.X ^ 2 + Polynomial.C ((p : ℝ) ^ 2)) ^ 2 :=
  rem_resonance_four_dim p hp a ε c hε

end FourDimDecorated

/-! ### 2. Higher-Dimensional Decorated Turn Vectors (Section 5) -/

section EvenAndOddDecorated

/-- Degenerate boundary control in even dimension `2r`: odd controls `u_{2j} = p_j` and vanishing
even controls `u_{2j+1} = 0`. -/
def decoratedBoundaryControlEven (r : ℕ) (p : Fin r → ℕ) : Fin (2 * r - 1) → ℝ :=
  interlaceControls r (fun j ↦ (p j : ℝ)) (fun _ ↦ 0)

/-- Definitional unfolding of `decoratedBoundaryControlEven`. -/
theorem decoratedBoundaryControlEven_def (r : ℕ) (p : Fin r → ℕ) :
    decoratedBoundaryControlEven r p = interlaceControls r (fun j ↦ (p j : ℝ)) (fun _ ↦ 0) :=
  rfl

/-- Degenerate boundary Frenet frame `E_p(t)` in even dimension `2r`. -/
noncomputable def decoratedBoundaryFrameEven (r : ℕ) (p : Fin r → ℕ) (t : ℝ) :
    Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ :=
  frenetFrame (2 * r) (fun _ ↦ decoratedBoundaryControlEven r p) t

/-- Definitional unfolding of `decoratedBoundaryFrameEven`. -/
theorem decoratedBoundaryFrameEven_def (r : ℕ) (p : Fin r → ℕ) (t : ℝ) :
    decoratedBoundaryFrameEven r p t =
      frenetFrame (2 * r) (fun _ ↦ decoratedBoundaryControlEven r p) t :=
  rfl

/-- An even-dimensional decorated turn vector `p : Fin r → ℕ` (`r ≥ 1`) is strongly accessible
if for every `η > 0` there exists a closed positive Frenet trajectory on `[0, 2π]` within `η` of
`decoratedBoundaryControlEven r p` in `L^∞`. -/
def IsStronglyAccessibleEven (r : ℕ) (hr : 1 ≤ r) (p : Fin r → ℕ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ u : ℝ → Fin (2 * r - 1) → ℝ,
      IsClosedFrenetTrajectory (2 * r) (by omega) u (2 * Real.pi) ∧
      ∀ t ∈ Set.Icc 0 (2 * Real.pi),
        (∑ j : Fin r, |u t ⟨2 * j.val, by omega⟩ - (p j : ℝ)|) +
          (∑ j : Fin (r - 1), |u t ⟨2 * j.val + 1, by omega⟩|) < η

/-- Definitional unfolding of `IsStronglyAccessibleEven`. -/
theorem isStronglyAccessibleEven_def (r : ℕ) (hr : 1 ≤ r) (p : Fin r → ℕ) :
    IsStronglyAccessibleEven r hr p ↔
      ∀ η : ℝ, 0 < η →
        ∃ u : ℝ → Fin (2 * r - 1) → ℝ,
          IsClosedFrenetTrajectory (2 * r) (by omega) u (2 * Real.pi) ∧
          ∀ t ∈ Set.Icc 0 (2 * Real.pi),
            (∑ j : Fin r, |u t ⟨2 * j.val, by omega⟩ - (p j : ℝ)|) +
              (∑ j : Fin (r - 1), |u t ⟨2 * j.val + 1, by omega⟩|) < η :=
  Iff.rfl

/-- Characterization of `IsStronglyAccessibleEven`. -/
@[simp, grind =]
theorem isStronglyAccessibleEven_iff (r : ℕ) (hr : 1 ≤ r) (p : Fin r → ℕ) :
    IsStronglyAccessibleEven r hr p ↔
      ∀ η : ℝ, 0 < η →
        ∃ u : ℝ → Fin (2 * r - 1) → ℝ,
          IsClosedFrenetTrajectory (2 * r) (by omega) u (2 * Real.pi) ∧
          ∀ t ∈ Set.Icc 0 (2 * Real.pi),
            (∑ j : Fin r, |u t ⟨2 * j.val, by omega⟩ - (p j : ℝ)|) +
              (∑ j : Fin (r - 1), |u t ⟨2 * j.val + 1, by omega⟩|) < η :=
  Iff.rfl

/-- **Even-dimensional constant openings**: for `n = 2r` (`r ≥ 1`) and any decorated turn vector
`p : Fin r → ℕ` with pairwise distinct positive entries, there exists an open neighborhood `U` of
`0` in `ℝ^{r-1}` and a smooth map `a : ℝ^{r-1} → ℝ^r` with `a(0) = p` such that for all `b ∈ U`
with positive coordinates, the constant interlaced controls generate a closed positive Frenet
trajectory on `[0, 2π]`. -/
theorem thm_even_constant_openings (r : ℕ) (hr : 1 ≤ r) (p : Fin r → ℕ)
    (hp_pos : ∀ j, 0 < p j) (hp_inj : Pairwise (fun i j ↦ p i ≠ p j)) :
    ∃ U : Set (EuclideanSpace ℝ (Fin (r - 1))),
      IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin (r - 1))) ∈ U ∧
      ∃ a : EuclideanSpace ℝ (Fin (r - 1)) → EuclideanSpace ℝ (Fin r),
        ContDiffOn ℝ ⊤ a U ∧
        (∀ j : Fin r, a 0 j = (p j : ℝ)) ∧
        Tendsto a (𝓝 0)
          (𝓝 ((EuclideanSpace.equiv (Fin r) ℝ).symm fun j ↦ (p j : ℝ))) ∧
        ∀ b ∈ U, (∀ j : Fin (r - 1), 0 < b j) →
          (∀ j : Fin r, 0 < a b j) ∧
          IsClosedFrenetTrajectory (2 * r) (by omega)
            (fun _ ↦ interlaceControls r (a b) b) (2 * Real.pi) := by
  obtain ⟨U, hU_open, h0U, a, ha_cd, ha_zero, ha_tend, hopen⟩ :=
    even_constant_openings r hr p hp_pos hp_inj
  refine ⟨U, hU_open, h0U, a, ha_cd, ha_zero, ha_tend, fun b hb hb_pos ↦ ?_⟩
  obtain ⟨ha_pos, hexp, hint⟩ := hopen b hb
  have hclosed_traj : IsClosedFrenetTrajectory (2 * r) (by omega)
      (fun _ ↦ interlaceControls r (a b) b) (2 * Real.pi) := by
    refine isClosedFrenetTrajectory_const (n := 2 * r) (by omega) (interlaceControls r (a b) b)
      Real.two_pi_pos (fun i ↦ ?_) hexp ?_
    · have hi := i.isLt
      rcases Nat.even_or_odd i.val with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hk_lt : k < r := by omega
        have hi_eq : i = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi_eq, interlaceControls_even r (a b) b ⟨k, hk_lt⟩]
        exact ha_pos ⟨k, hk_lt⟩
      · have hk_lt : k < r - 1 := by omega
        have hi_eq : i = ⟨2 * k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi_eq, interlaceControls_odd r (a b) b ⟨k, hk_lt⟩]
        exact hb_pos ⟨k, hk_lt⟩
    · convert hint using 2
  exact ⟨ha_pos, isClosedFrenetTrajectory_proof_irrel hclosed_traj⟩

private lemma exists_constant_opening_even_close (r : ℕ) (hr : 1 ≤ r) (p : Fin r → ℕ)
    (hp_pos : ∀ j, 0 < p j) (hp_inj : Pairwise (fun i j ↦ p i ≠ p j))
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ a : EuclideanSpace ℝ (Fin r), ∃ b : EuclideanSpace ℝ (Fin (r - 1)),
      (∀ j : Fin r, 0 < a j) ∧
      (∀ j : Fin (r - 1), 0 < b j) ∧
      (∑ j : Fin r, |a j - (p j : ℝ)|) + (∑ j : Fin (r - 1), |b j|) < η ∧
      (∑ j : Fin r, |a j - (p j : ℝ)|) + (∑ j : Fin (r - 1), |b j|) < δ ∧
      IsClosedFrenetTrajectory (2 * r) (by omega)
        (fun _ ↦ interlaceControls r a b) (2 * Real.pi) := by
  obtain ⟨U, hU_open, h0U, a, _, _, ha_tend, hclosed⟩ :=
    thm_even_constant_openings r hr p hp_pos hp_inj
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.1 hU_open 0 h0U
  set m : ℝ := min η δ
  have hm_pos : 0 < m := lt_min hη hδ
  let pVec : EuclideanSpace ℝ (Fin r) :=
    (EuclideanSpace.equiv (Fin r) ℝ).symm fun j ↦ (p j : ℝ)
  obtain ⟨ε₂, hε₂, hball₂⟩ :=
    Metric.mem_nhds_iff.1 ((Metric.tendsto_nhds.1 ha_tend) (m / (2 * (r : ℝ))) (by positivity))
  set t₀ : ℝ := min (ε₁ / (2 * ((r : ℝ) + 1)))
    (min (ε₂ / (2 * ((r : ℝ) + 1))) (m / (4 * ((r : ℝ) + 1))))
  have ht₀_pos : 0 < t₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let b₀ : EuclideanSpace ℝ (Fin (r - 1)) :=
    (EuclideanSpace.equiv (Fin (r - 1)) ℝ).symm fun _ ↦ t₀
  have hb₀_apply : ∀ j : Fin (r - 1), b₀ j = t₀ := fun _ ↦ rfl
  have hb₀_norm : ‖b₀‖ ≤ ((r : ℝ) + 1) * t₀ := by
    have hsq : ‖b₀‖ ^ 2 ≤ (((r : ℝ) + 1) * t₀) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [hb₀_apply]
      simp only [Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hcard : ((r - 1 : ℕ) : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by
        have h1 : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) + 1 := by
          have : r - 1 ≤ r + 1 := by omega
          exact_mod_cast this
        nlinarith
      have ht_sq : 0 ≤ t₀ ^ 2 := sq_nonneg t₀
      calc ((r - 1 : ℕ) : ℝ) * t₀ ^ 2
          ≤ ((r : ℝ) + 1) ^ 2 * t₀ ^ 2 := mul_le_mul_of_nonneg_right hcard ht_sq
        _ = (((r : ℝ) + 1) * t₀) ^ 2 := by ring
    have hr_nn : 0 ≤ ((r : ℝ) + 1) * t₀ := mul_nonneg (by positivity) ht₀_pos.le
    nlinarith [norm_nonneg b₀]
  have hb₀_mem₁ : b₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (r - 1))) ε₁ := by
    rw [Metric.mem_ball, dist_zero_right]
    have ht_le : t₀ ≤ ε₁ / (2 * ((r : ℝ) + 1)) := min_le_left _ _
    have hlt : ((r : ℝ) + 1) * t₀ < ε₁ := by
      calc ((r : ℝ) + 1) * t₀
          ≤ ((r : ℝ) + 1) * (ε₁ / (2 * ((r : ℝ) + 1))) := by gcongr
        _ = ε₁ / 2 := by field_simp
        _ < ε₁ := half_lt_self hε₁
    exact hb₀_norm.trans_lt hlt
  have hb₀_mem₂ : b₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (r - 1))) ε₂ := by
    rw [Metric.mem_ball, dist_zero_right]
    have ht_le : t₀ ≤ ε₂ / (2 * ((r : ℝ) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have hlt : ((r : ℝ) + 1) * t₀ < ε₂ := by
      calc ((r : ℝ) + 1) * t₀
          ≤ ((r : ℝ) + 1) * (ε₂ / (2 * ((r : ℝ) + 1))) := by gcongr
        _ = ε₂ / 2 := by field_simp
        _ < ε₂ := half_lt_self hε₂
    exact hb₀_norm.trans_lt hlt
  have ha_dist : dist (a b₀) pVec < m / (2 * (r : ℝ)) := hball₂ hb₀_mem₂
  obtain ⟨ha_pos, htraj⟩ := hclosed b₀ (hball₁ hb₀_mem₁) fun _ ↦ ht₀_pos
  have hsum_a : ∑ j : Fin r, |a b₀ j - (p j : ℝ)| < m / 2 := by
    have hterm : ∀ j : Fin r, |a b₀ j - (p j : ℝ)| ≤ dist (a b₀) pVec := by
      intro j
      rw [dist_eq_norm]
      simpa [pVec] using PiLp.norm_apply_le (a b₀ - pVec) j
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    calc ∑ j : Fin r, |a b₀ j - (p j : ℝ)|
        ≤ ∑ _j : Fin r, dist (a b₀) pVec := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (r : ℝ) * dist (a b₀) pVec := by simp
      _ < (r : ℝ) * (m / (2 * (r : ℝ))) := mul_lt_mul_of_pos_left ha_dist hr_pos
      _ = m / 2 := by field_simp
  have hsum_b : ∑ j : Fin (r - 1), |b₀ j| < m / 2 := by
    simp_rw [hb₀_apply]
    simp only [abs_of_pos ht₀_pos, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have ht_le : t₀ ≤ m / (4 * ((r : ℝ) + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hcard : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) + 1 := by
      have : r - 1 ≤ r + 1 := by omega
      exact_mod_cast this
    calc ((r - 1 : ℕ) : ℝ) * t₀
        ≤ ((r : ℝ) + 1) * (m / (4 * ((r : ℝ) + 1))) := mul_le_mul hcard ht_le ht₀_pos.le
          (by positivity)
      _ = m / 4 := by field_simp
      _ < m / 2 := by linarith
  have hsum_lt : (∑ j : Fin r, |a b₀ j - (p j : ℝ)|) + (∑ j : Fin (r - 1), |b₀ j|) < m := by
    linarith
  exact ⟨a b₀, b₀, ha_pos, fun _ ↦ ht₀_pos, hsum_lt.trans_le (min_le_left _ _),
    hsum_lt.trans_le (min_le_right _ _), isClosedFrenetTrajectory_proof_irrel htraj⟩

/-- Every even-dimensional decorated turn vector `p : Fin r → ℕ` (`r ≥ 1`) with pairwise distinct
positive entries is strongly accessible. -/
theorem isStronglyAccessibleEven_of_pairwise_ne (r : ℕ) (hr : 1 ≤ r) (p : Fin r → ℕ)
    (hp_pos : ∀ j, 0 < p j) (hp_inj : Pairwise (fun i j ↦ p i ≠ p j)) :
    IsStronglyAccessibleEven r hr p := by
  intro η hη
  obtain ⟨a, b, _, _, hsum, _, htraj⟩ :=
    exists_constant_opening_even_close r hr p hp_pos hp_inj hη hη
  refine ⟨fun _ ↦ interlaceControls r a b, isClosedFrenetTrajectory_proof_irrel htraj, fun t _ ↦ ?_⟩
  simp_rw [interlaceControls_even, interlaceControls_odd]
  exact hsum

/-- In every even dimension `2r` (`r ≥ 1`), the one-tangent-turn decorated vector `(1, 2, …, r)`
is strongly accessible. -/
theorem cor_even_one_turn (r : ℕ) (hr : 1 ≤ r) :
    IsStronglyAccessibleEven r hr (fun j ↦ j.val + 1) :=
  isStronglyAccessibleEven_of_pairwise_ne r hr (fun j ↦ j.val + 1)
    (fun j ↦ Nat.succ_pos j.val) fun _ _ hij h ↦ hij (Fin.ext (Nat.succ.inj h))

/-- **Odd-dimensional constant-control obstruction**: in odd dimension `n = 2r + 1`, no positive
constant Frenet control `a : Fin (2r) → ℝ` (`a_i > 0`) can generate a closed Frenet trajectory
on `[0, T]` for any `T > 0`. -/
theorem prop_odd_constant_obstruction (r : ℕ) (a : Fin (2 * r) → ℝ)
    (ha : ∀ i : Fin (2 * r), 0 < a i) {T : ℝ} (hT : 0 < T) :
    ¬ IsClosedFrenetTrajectory (2 * r + 1) (by omega) (fun _ ↦ a) T := by
  rintro ⟨_, _, hframe, hbase⟩
  rw [frenetFrame_const_eq_exp] at hframe
  have hne := odd_constant_control_obstruction r a ha hT hframe
  have hbc := frenetBaseCurve_const_eq (by omega : 0 < 2 * r + 1) a T
  have hfe : frameVec (2 * r + 1) (fun _ ↦ a) ⟨0, by omega⟩ =
      frameVec (2 * r + 1) (fun _ ↦ a) ⟨0, Nat.succ_pos _⟩ := rfl
  rw [frenetBaseCurve_def, hfe, ← frenetBaseCurve_def, hbc] at hbase
  apply hne
  ext i
  exact congrArg (fun v : EuclideanSpace ℝ (Fin (2 * r + 1)) ↦ v i) hbase

end EvenAndOddDecorated

/-! ### 3. Frenet Frame Length Bounds (Section 6) -/

section FrameLengthBounds

/-- **Fenchel tangent-indicatrix bound**: for `n ≥ 2` and `0 < T`, any closed positive Frenet
trajectory `u` on `[0, T]` satisfies `∫₀ᵀ u_0(t) dt ≥ 2 * π`. -/
theorem fenchel_tangent_indicatrix_bound {n : ℕ} (hn : 2 ≤ n) {T : ℝ} (hT : 0 < T)
    {u : ℝ → Fin (n - 1) → ℝ}
    (hclosed : IsClosedFrenetTrajectory n (by omega) u T) :
    2 * Real.pi ≤ ∫ t in (0 : ℝ)..T, u t ⟨0, by omega⟩ := by
  obtain ⟨_, ⟨hu_cont, hu_pos⟩, hframe, hbase⟩ := hclosed
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  let c0 : Fin (n - 1) := ⟨0, by omega⟩
  let v : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun t ↦
    ⟨frameVec n u idx0 t, mem_sphere_zero_iff_norm.2 (norm_frameVec hu_cont idx0 t)⟩
  let v' : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    u t c0 • frameVec n u idx1 t
  have hv_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun s ↦ (v s : EuclideanSpace ℝ (Fin n))) (v' t) t := by
    intro t _
    have h := hasDerivAt_frameVec hu_cont idx0 t
    have hlt : idx0.val + 1 < n := by simp [idx0]; omega
    have hnot : ¬ (0 < idx0.val) := by simp [idx0]
    rw [dite_eq_left hlt, dite_eq_right hnot, sub_zero] at h
    convert h using 2
  have hv'_cont : ContinuousOn v' (Set.Icc 0 T) :=
    (((continuous_apply c0).comp hu_cont).smul (continuous_frameVec hu_cont idx1)).continuousOn
  have hnorm_v' : ∀ t ∈ Set.Icc 0 T, ‖v' t‖ = u t c0 := by
    intro t ht
    rw [norm_smul, Real.norm_of_nonneg (hu_pos t ht c0).le, norm_frameVec hu_cont idx1 t, mul_one]
  have hlen := sphericalLength_le_of_hasDerivAt hT.le hv_deriv hv'_cont
  have hint_eq : (∫ t in (0 : ℝ)..T, ‖v' t‖) = ∫ t in (0 : ℝ)..T, u t c0 :=
    intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦
      hnorm_v' t (Set.Ioc_subset_Icc_self (Set.uIoc_of_le hT.le ▸ ht)))
  rw [hint_eq] at hlen
  have hbv : BoundedVariationOn (fun t ↦ SphericalPoint.mk (v t)) (Set.Icc 0 T) :=
    lt_top_iff_ne_top.1 (hlen.trans_lt ENNReal.ofReal_lt_top)
  have hv_cont : ContinuousOn v (Set.Icc 0 T) :=
    ((continuous_frameVec hu_cont idx0).subtype_mk _).continuousOn
  have hv_closed : v T = v 0 := by
    ext r
    simp [v, frameVec_apply, hframe]
  have hint_zero : (∫ t in (0 : ℝ)..T, (1 : ℝ) • (v t : EuclideanSpace ℝ (Fin n))) = 0 := by
    have hfe : frameVec n u ⟨0, by omega⟩ = frameVec n u idx0 := rfl
    rw [frenetBaseCurve_def, hfe] at hbase
    simpa [v, one_smul] using hbase
  have hob := spherical_fenchel_obstruction hT hv_cont hv_closed hbv intervalIntegrable_const
    (fun _ _ ↦ zero_lt_one) hint_zero
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..T, u t c0 :=
    intervalIntegral.integral_nonneg hT.le fun t ht ↦ (hu_pos t ht c0).le
  exact (ENNReal.ofReal_le_ofReal_iff hint_nn).1 (hob.trans hlen)

/-- **Universal four-dimensional frame-length lower bound**: every closed positive Frenet
trajectory `u` in `ℝ⁴` on `[0, T]` (`0 < T`) satisfies `frameLength 4 u T ≥ 2 * π * √2`. -/
theorem universal_frameLength_lower_bound_4d {T : ℝ} (hT : 0 < T)
    {u : ℝ → Fin 3 → ℝ}
    (hclosed : IsClosedFrenetTrajectory 4 (by omega) u T) :
    2 * Real.pi * Real.sqrt 2 ≤ frameLength 4 u T := by
  have h1 : 2 * Real.pi ≤ ∫ t in (0 : ℝ)..T, u t 0 :=
    fenchel_tangent_indicatrix_bound (n := 4) (by omega) hT hclosed
  have h2 : 2 * Real.pi ≤ ∫ t in (0 : ℝ)..T, Real.sqrt (u t 1 ^ 2 + u t 2 ^ 2) :=
    strong_control_obstruction (n := 4) (by omega) hT hclosed.2.1 hclosed.2.2.1
  obtain ⟨hu_cont, _⟩ := hclosed.2.1
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![u t 0, Real.sqrt (u t 1 ^ 2 + u t 2 ^ 2)]
  have hu0 : Continuous (fun t ↦ u t 0) := (continuous_apply 0).comp hu_cont
  have hu1 : Continuous (fun t ↦ u t 1) := (continuous_apply 1).comp hu_cont
  have hu2 : Continuous (fun t ↦ u t 2) := (continuous_apply 2).comp hu_cont
  have hf_cont : Continuous f := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
    refine e.continuous.comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact hu0
    · exact (by fun_prop : Continuous fun x : ℝ × ℝ ↦ Real.sqrt (x.1 ^ 2 + x.2 ^ 2)).comp
        (hu1.prodMk hu2)
  have hnorm_f : ∀ t : ℝ, ‖f t‖ = Real.sqrt (∑ i : Fin 3, u t i ^ 2) := by
    intro t
    have hsq : ‖f t‖ ^ 2 = ∑ i : Fin 3, u t i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
      simp only [f, WithLp.equiv_symm_apply_ofLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      rw [Real.sq_sqrt (by positivity)]
      ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hm_int : ‖∫ t in (0 : ℝ)..T, f t‖ ≤ frameLength 4 u T := by
    have h := intervalIntegral.norm_integral_le_integral_norm hT.le
      (μ := MeasureTheory.volume) (f := f)
    simpa [frameLength_def, hnorm_f] using h
  have hcoord0 : (∫ t in (0 : ℝ)..T, f t) 0 = ∫ t in (0 : ℝ)..T, u t 0 := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    have h := p0.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
      (hf_cont.intervalIntegrable 0 T)
    simpa [f, p0] using h.symm
  have hcoord1 : (∫ t in (0 : ℝ)..T, f t) 1 =
      ∫ t in (0 : ℝ)..T, Real.sqrt (u t 1 ^ 2 + u t 2 ^ 2) := by
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
    have h := p1.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
      (hf_cont.intervalIntegrable 0 T)
    simpa [f, p1] using h.symm
  have hlb : 2 * Real.pi * Real.sqrt 2 ≤ ‖∫ t in (0 : ℝ)..T, f t‖ := by
    have hsq : (2 * Real.pi * Real.sqrt 2) ^ 2 ≤ ‖∫ t in (0 : ℝ)..T, f t‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hcoord0, hcoord1]
      simp only [Real.norm_eq_abs, sq_abs]
      have hsq1 : (2 * Real.pi) ^ 2 ≤ (∫ t in (0 : ℝ)..T, u t 0) ^ 2 := by
        nlinarith [Real.pi_pos]
      have hsq2 : (2 * Real.pi) ^ 2 ≤ (∫ t in (0 : ℝ)..T, Real.sqrt (u t 1 ^ 2 + u t 2 ^ 2)) ^ 2 :=
        by nlinarith [Real.pi_pos]
      have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      calc (2 * Real.pi * Real.sqrt 2) ^ 2
          = (2 * Real.pi) ^ 2 * Real.sqrt 2 ^ 2 := by ring
        _ = (2 * Real.pi) ^ 2 * 2 := by rw [h2sq]
        _ = (2 * Real.pi) ^ 2 + (2 * Real.pi) ^ 2 := by ring
        _ ≤ (∫ t in (0 : ℝ)..T, u t 0) ^ 2 +
              (∫ t in (0 : ℝ)..T, Real.sqrt (u t 1 ^ 2 + u t 2 ^ 2)) ^ 2 := add_le_add hsq1 hsq2
    nlinarith [norm_nonneg (∫ t in (0 : ℝ)..T, f t)]
  exact hlb.trans hm_int

private lemma sum_sq_interlaceControls (r : ℕ) (a : Fin r → ℝ) (b : Fin (r - 1) → ℝ) :
    (∑ i : Fin (2 * r - 1), interlaceControls r a b i ^ 2) =
      (∑ j : Fin r, a j ^ 2) + (∑ j : Fin (r - 1), b j ^ 2) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  let fEven : Fin r ↪ Fin (2 * r - 1) :=
    ⟨fun j ↦ ⟨2 * j.val, by have hj := j.isLt; omega⟩, fun j₁ j₂ h ↦ Fin.ext (by
      have hv : (2 * j₁.val : ℕ) = 2 * j₂.val := congrArg Fin.val h
      omega)⟩
  let fOdd : Fin (r - 1) ↪ Fin (2 * r - 1) :=
    ⟨fun j ↦ ⟨2 * j.val + 1, by have hj := j.isLt; omega⟩, fun j₁ j₂ h ↦ Fin.ext (by
      have hv : (2 * j₁.val + 1 : ℕ) = 2 * j₂.val + 1 := congrArg Fin.val h
      omega)⟩
  have hdisj : Disjoint (Finset.univ.map fEven) (Finset.univ.map fOdd) := by
    rw [Finset.disjoint_left]
    rintro x hx hy
    rw [Finset.mem_map] at hx hy
    obtain ⟨j₁, _, rfl⟩ := hx
    obtain ⟨j₂, _, h⟩ := hy
    have hv : (2 * j₂.val + 1 : ℕ) = 2 * j₁.val := congrArg Fin.val h
    omega
  have huniv : Finset.univ = Finset.univ.map fEven ∪ Finset.univ.map fOdd := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
    have hi := i.isLt
    rcases Nat.even_or_odd i.val with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine Or.inl ⟨⟨k, by omega⟩, Fin.ext ?_⟩
      change 2 * k = i.val
      omega
    · refine Or.inr ⟨⟨k, by omega⟩, Fin.ext ?_⟩
      change 2 * k + 1 = i.val
      omega
  rw [huniv, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfe : fEven j = ⟨2 * j.val, by have hj := j.isLt; omega⟩ := rfl
    rw [hfe, interlaceControls_even]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfo : fOdd j = ⟨2 * j.val + 1, by have hj := j.isLt; omega⟩ := rfl
    rw [hfo, interlaceControls_odd]

/-- Exact frame length of a constant interlaced trajectory in even dimension `2r` over `[0, 2π]`:
`L_F = 2 * π * √(∑ j, a_j² + ∑ j, b_j²)`. -/
theorem const_frameLength_even (r : ℕ) (a : Fin r → ℝ) (b : Fin (r - 1) → ℝ) :
    frameLength (2 * r) (fun _ ↦ interlaceControls r a b) (2 * Real.pi) =
      2 * Real.pi * Real.sqrt ((∑ j : Fin r, a j ^ 2) + (∑ j : Fin (r - 1), b j ^ 2)) := by
  rw [frameLength_def, sum_sq_interlaceControls, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero]

/-- Class `C_{(p, q), η}` of positive closed four-dimensional Frenet trajectories within `η` of
`(p, 0, q)`. -/
def openings4D (p q : ℕ) (η : ℝ) : Set (ℝ → Fin 3 → ℝ) :=
  {u | IsClosedFrenetTrajectory 4 (by omega) u (2 * Real.pi) ∧
    ∀ t ∈ Set.Icc 0 (2 * Real.pi), |u t 0 - (p : ℝ)| + |u t 1| + |u t 2 - (q : ℝ)| < η}

/-- Class `C_{p, η}` of positive closed `2r`-dimensional Frenet trajectories within `η` of the
degenerate boundary control `(p, 0)`. -/
def openingsEven (r : ℕ) (hr : 1 ≤ r) (p : Fin r → ℕ) (η : ℝ) :
    Set (ℝ → Fin (2 * r - 1) → ℝ) :=
  {u | IsClosedFrenetTrajectory (2 * r) (by omega) u (2 * Real.pi) ∧
    ∀ t ∈ Set.Icc 0 (2 * Real.pi),
      (∑ j : Fin r, |u t ⟨2 * j.val, by omega⟩ - (p j : ℝ)|) +
        (∑ j : Fin (r - 1), |u t ⟨2 * j.val + 1, by omega⟩|) < η}

/-- Frame-length infimum upper bound for nonresonant 4D decorated openings:
`inf_{u ∈ C_{(p,q), η}} L_F(u) ≤ 2 * π * √(p² + q²)` for every `η > 0`. -/
theorem sInf_frameLength_openings4D_le (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    {η : ℝ} (hη : 0 < η) :
    sInf ((fun u ↦ frameLength 4 u (2 * Real.pi)) '' openings4D p q η) ≤
      2 * Real.pi * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
  let S : Set ℝ := (fun u ↦ frameLength 4 u (2 * Real.pi)) '' openings4D p q η
  have hbdd : BddBelow S :=
    ⟨0, by rintro _ ⟨u, _, rfl⟩; exact frameLength_nonneg 4 u Real.two_pi_pos.le⟩
  obtain ⟨ε₀, hε₀, a, c, ha_lim, hc_lim, hclosed⟩ :=
    thm_constant_control_opening p q hp hq hpq
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  set δ' : ℝ := δ / (2 * Real.pi)
  have hδ' : 0 < δ' := by positivity
  have ha_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |a ε - (p : ℝ)| < min (η / 3) (δ' / 3) := by
    have h := (Metric.tendsto_nhds.1 ha_lim) (min (η / 3) (δ' / 3)) (by positivity)
    simpa [Real.dist_eq] using h
  have hc_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |c ε - (q : ℝ)| < min (η / 3) (δ' / 3) := by
    have h := (Metric.tendsto_nhds.1 hc_lim) (min (η / 3) (δ' / 3)) (by positivity)
    simpa [Real.dist_eq] using h
  have hε_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 (min ε₀ (min (η / 3) (δ' / 3))) :=
    eventually_nhdsWithin_iff.2 <|
      (eventually_lt_nhds (lt_min hε₀ (lt_min (by positivity) (by positivity)))).mono
        fun _ hlt hpos ↦ ⟨hpos, hlt⟩
  obtain ⟨ε, hε_mem, ha_lt, hc_lt⟩ := (hε_ev.and (ha_ev.and hc_ev)).exists
  have hε_ioo : ε ∈ Set.Ioo 0 ε₀ := ⟨hε_mem.1, hε_mem.2.trans_le (min_le_left _ _)⟩
  obtain ⟨_, _, htraj⟩ := hclosed ε hε_ioo
  let u : ℝ → Fin 3 → ℝ := fun _ ↦ ![a ε, ε, c ε]
  have hu0 : ∀ t, u t 0 = a ε := fun _ ↦ rfl
  have hu1 : ∀ t, u t 1 = ε := fun _ ↦ rfl
  have hu2 : ∀ t, u t 2 = c ε := fun _ ↦ rfl
  have hu_mem : u ∈ openings4D p q η := by
    refine ⟨isClosedFrenetTrajectory_proof_irrel htraj, fun t _ ↦ ?_⟩
    change |u t 0 - (p : ℝ)| + |u t 1| + |u t 2 - (q : ℝ)| < η
    rw [hu0 t, hu1 t, hu2 t, abs_of_pos hε_mem.1]
    have h1 : |a ε - (p : ℝ)| < η / 3 := ha_lt.trans_le (min_le_left _ _)
    have h2 : ε < η / 3 := hε_mem.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : |c ε - (q : ℝ)| < η / 3 := hc_lt.trans_le (min_le_left _ _)
    linarith
  have hcsinf : sInf S ≤ frameLength 4 u (2 * Real.pi) := csInf_le hbdd ⟨u, hu_mem, rfl⟩
  let v₁ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a ε, ε, c ε]
  let v₀ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![(p : ℝ), 0, (q : ℝ)]
  have hv₁0 : v₁ 0 = a ε := rfl
  have hv₁1 : v₁ 1 = ε := rfl
  have hv₁2 : v₁ 2 = c ε := rfl
  have hv₀0 : v₀ 0 = (p : ℝ) := rfl
  have hv₀1 : v₀ 1 = 0 := rfl
  have hv₀2 : v₀ 2 = (q : ℝ) := rfl
  have hv₁ : ‖v₁‖ = Real.sqrt (a ε ^ 2 + ε ^ 2 + c ε ^ 2) := by
    have hsq : ‖v₁‖ ^ 2 = a ε ^ 2 + ε ^ 2 + c ε ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hv₁0, hv₁1, hv₁2]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hv₀ : ‖v₀‖ = Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
    have hsq : ‖v₀‖ ^ 2 = (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hv₀0, hv₀1, hv₀2]
      simp
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hdiff_lt : ‖v₁ - v₀‖ < δ' := by
    have hsum_le : ‖v₁ - v₀‖ ≤ |a ε - (p : ℝ)| + ε + |c ε - (q : ℝ)| := by
      have ha_nn : 0 ≤ |a ε - (p : ℝ)| := abs_nonneg _
      have hc_nn : 0 ≤ |c ε - (q : ℝ)| := abs_nonneg _
      have hε_nn : 0 ≤ ε := hε_mem.1.le
      have hsq : ‖v₁ - v₀‖ ^ 2 ≤ (|a ε - (p : ℝ)| + ε + |c ε - (q : ℝ)|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [PiLp.sub_apply, hv₁0, hv₁1, hv₁2, hv₀0, hv₀1, hv₀2, sub_zero,
          Real.norm_eq_abs, abs_of_pos hε_mem.1]
        nlinarith [mul_nonneg ha_nn hε_nn, mul_nonneg ha_nn hc_nn, mul_nonneg hε_nn hc_nn]
      have hsum_nn : 0 ≤ |a ε - (p : ℝ)| + ε + |c ε - (q : ℝ)| := by linarith
      nlinarith [norm_nonneg (v₁ - v₀)]
    have h1 : |a ε - (p : ℝ)| < δ' / 3 := ha_lt.trans_le (min_le_right _ _)
    have h2 : ε < δ' / 3 := hε_mem.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h3 : |c ε - (q : ℝ)| < δ' / 3 := hc_lt.trans_le (min_le_right _ _)
    linarith
  have hnorm_lt : ‖v₁‖ < ‖v₀‖ + δ' := by
    have htri := norm_add_le (v₁ - v₀) v₀
    rw [sub_add_cancel] at htri
    linarith
  have hlen_eq : frameLength 4 u (2 * Real.pi) = 2 * Real.pi * ‖v₁‖ := by
    have hconst : (fun t : ℝ ↦ Real.sqrt (∑ i : Fin 3, u t i ^ 2)) = fun _ ↦ ‖v₁‖ := by
      ext t
      rw [hv₁]
      congr 1
      rw [Fin.sum_univ_three, hu0 t, hu1 t, hu2 t]
    rw [frameLength_def, hconst, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [hlen_eq] at hcsinf
  calc sInf S
      ≤ 2 * Real.pi * ‖v₁‖ := hcsinf
    _ < 2 * Real.pi * (‖v₀‖ + δ') := mul_lt_mul_of_pos_left hnorm_lt Real.two_pi_pos
    _ = 2 * Real.pi * Real.sqrt ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) + δ := by
        rw [hv₀]
        dsimp only [δ']
        field_simp

/-- Frame-length infimum upper bound for the minimal 4D one-tangent-turn model `(1, 2)`:
`inf_{u ∈ C_{(1,2), η}} L_F(u) ≤ 2 * π * √5` for every `η > 0`. -/
theorem sInf_frameLength_first_one_turn_le {η : ℝ} (hη : 0 < η) :
    sInf ((fun u ↦ frameLength 4 u (2 * Real.pi)) '' openings4D 1 2 η) ≤
      2 * Real.pi * Real.sqrt 5 := by
  have h := sInf_frameLength_openings4D_le 1 2 Nat.one_pos Nat.two_pos (by decide) hη
  norm_num at h
  exact h

/-- Frame-length infimum upper bound for nonresonant `2r`-dimensional decorated openings:
`inf_{u ∈ C_{p, η}} L_F(u) ≤ 2 * π * √(∑ j, p_j²)` for every `η > 0`. -/
theorem sInf_frameLength_openingsEven_le (r : ℕ) (hr : 1 ≤ r) (p : Fin r → ℕ)
    (hp_pos : ∀ j, 0 < p j) (hp_inj : Pairwise (fun i j ↦ p i ≠ p j))
    {η : ℝ} (hη : 0 < η) :
    sInf ((fun u ↦ frameLength (2 * r) u (2 * Real.pi)) '' openingsEven r hr p η) ≤
      2 * Real.pi * Real.sqrt (∑ j : Fin r, (p j : ℝ) ^ 2) := by
  let S : Set ℝ := (fun u ↦ frameLength (2 * r) u (2 * Real.pi)) '' openingsEven r hr p η
  have hbdd : BddBelow S :=
    ⟨0, by rintro _ ⟨u, _, rfl⟩; exact frameLength_nonneg (2 * r) u Real.two_pi_pos.le⟩
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  set δ' : ℝ := δ / (2 * Real.pi)
  have hδ' : 0 < δ' := by positivity
  obtain ⟨a, b, _, _, hsum_eta, hsum_delta, htraj⟩ :=
    exists_constant_opening_even_close r hr p hp_pos hp_inj hη hδ'
  let u : ℝ → Fin (2 * r - 1) → ℝ := fun _ ↦ interlaceControls r a b
  have hu_mem : u ∈ openingsEven r hr p η := by
    refine ⟨isClosedFrenetTrajectory_proof_irrel htraj, fun t _ ↦ ?_⟩
    dsimp only [u]
    simp_rw [interlaceControls_even, interlaceControls_odd]
    exact hsum_eta
  have hcsinf : sInf S ≤ frameLength (2 * r) u (2 * Real.pi) := csInf_le hbdd ⟨u, hu_mem, rfl⟩
  let uVec : EuclideanSpace ℝ (Fin (2 * r - 1)) :=
    (WithLp.equiv 2 (Fin (2 * r - 1) → ℝ)).symm (interlaceControls r a b)
  let pVec : EuclideanSpace ℝ (Fin (2 * r - 1)) :=
    (WithLp.equiv 2 (Fin (2 * r - 1) → ℝ)).symm (decoratedBoundaryControlEven r p)
  have huVec_norm : ‖uVec‖ =
      Real.sqrt ((∑ j : Fin r, a j ^ 2) + (∑ j : Fin (r - 1), b j ^ 2)) := by
    have hsq : ‖uVec‖ ^ 2 = (∑ j : Fin r, a j ^ 2) + (∑ j : Fin (r - 1), b j ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [uVec, WithLp.equiv_symm_apply_ofLp, Real.norm_eq_abs, sq_abs]
      exact sum_sq_interlaceControls r a b
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hpVec_norm : ‖pVec‖ = Real.sqrt (∑ j : Fin r, (p j : ℝ) ^ 2) := by
    have hsq : ‖pVec‖ ^ 2 = ∑ j : Fin r, (p j : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [pVec, decoratedBoundaryControlEven, WithLp.equiv_symm_apply_ofLp,
        Real.norm_eq_abs, sq_abs]
      rw [sum_sq_interlaceControls]
      simp
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hdiff_lt : ‖uVec - pVec‖ < δ' := by
    have hle_sum : ‖uVec - pVec‖ ≤ ∑ i : Fin (2 * r - 1), |uVec i - pVec i| := by
      have hsq : ‖uVec - pVec‖ ^ 2 ≤ (∑ i : Fin (2 * r - 1), |uVec i - pVec i|) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        have hsq_abs : (∑ i : Fin (2 * r - 1), (uVec i - pVec i) ^ 2) =
            ∑ i : Fin (2 * r - 1), |uVec i - pVec i| ^ 2 := by
          simp_rw [sq_abs]
        rw [hsq_abs]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
      have hsum_nn : 0 ≤ ∑ i : Fin (2 * r - 1), |uVec i - pVec i| :=
        Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      nlinarith [norm_nonneg (uVec - pVec)]
    have hsum_split : (∑ i : Fin (2 * r - 1), |uVec i - pVec i|) =
        (∑ j : Fin r, |a j - (p j : ℝ)|) + (∑ j : Fin (r - 1), |b j|) := by
      let fEven : Fin r ↪ Fin (2 * r - 1) :=
        ⟨fun j ↦ ⟨2 * j.val, by have hj := j.isLt; omega⟩, fun j₁ j₂ h ↦ Fin.ext (by
          have hv : (2 * j₁.val : ℕ) = 2 * j₂.val := congrArg Fin.val h
          omega)⟩
      let fOdd : Fin (r - 1) ↪ Fin (2 * r - 1) :=
        ⟨fun j ↦ ⟨2 * j.val + 1, by have hj := j.isLt; omega⟩, fun j₁ j₂ h ↦ Fin.ext (by
          have hv : (2 * j₁.val + 1 : ℕ) = 2 * j₂.val + 1 := congrArg Fin.val h
          omega)⟩
      have hdisj : Disjoint (Finset.univ.map fEven) (Finset.univ.map fOdd) := by
        rw [Finset.disjoint_left]
        rintro x hx hy
        rw [Finset.mem_map] at hx hy
        obtain ⟨j₁, _, rfl⟩ := hx
        obtain ⟨j₂, _, h⟩ := hy
        have hv : (2 * j₂.val + 1 : ℕ) = 2 * j₁.val := congrArg Fin.val h
        omega
      have huniv : Finset.univ = Finset.univ.map fEven ∪ Finset.univ.map fOdd := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
        have hi := i.isLt
        rcases Nat.even_or_odd i.val with ⟨k, hk⟩ | ⟨k, hk⟩
        · refine Or.inl ⟨⟨k, by omega⟩, Fin.ext ?_⟩
          change 2 * k = i.val
          omega
        · refine Or.inr ⟨⟨k, by omega⟩, Fin.ext ?_⟩
          change 2 * k + 1 = i.val
          omega
      rw [huniv, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hfe : fEven j = ⟨2 * j.val, by have hj := j.isLt; omega⟩ := rfl
        simp only [uVec, pVec, decoratedBoundaryControlEven, WithLp.equiv_symm_apply_ofLp,
          hfe, interlaceControls_even]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hfo : fOdd j = ⟨2 * j.val + 1, by have hj := j.isLt; omega⟩ := rfl
        simp only [uVec, pVec, decoratedBoundaryControlEven, WithLp.equiv_symm_apply_ofLp,
          hfo, interlaceControls_odd, sub_zero]
    linarith
  have hnorm_lt : ‖uVec‖ < ‖pVec‖ + δ' := by
    have htri := norm_add_le (uVec - pVec) pVec
    rw [sub_add_cancel] at htri
    linarith
  calc sInf S
      ≤ frameLength (2 * r) u (2 * Real.pi) := hcsinf
    _ = 2 * Real.pi * ‖uVec‖ := by rw [const_frameLength_even, huVec_norm]
    _ < 2 * Real.pi * (‖pVec‖ + δ') := mul_lt_mul_of_pos_left hnorm_lt Real.two_pi_pos
    _ = 2 * Real.pi * Real.sqrt (∑ j : Fin r, (p j : ℝ) ^ 2) + δ := by
        rw [hpVec_norm]
        dsimp only [δ']
        field_simp

private lemma sum_sq_succ_eq (r : ℕ) :
    (∑ j : Fin r, ((j.val + 1 : ℕ) : ℝ) ^ 2) =
      (r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) / 6 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

/-- Frame-length infimum upper bound for the even-dimensional one-tangent-turn model `(1, 2, …, r)`:
`inf_{u ∈ C_{(1,…,r), η}} L_F(u) ≤ 2 * π * √(r (r + 1) (2r + 1) / 6)` for every `η > 0`. -/
theorem sInf_frameLength_even_one_turn_le (r : ℕ) (hr : 1 ≤ r) {η : ℝ} (hη : 0 < η) :
    sInf ((fun u ↦ frameLength (2 * r) u (2 * Real.pi)) ''
        openingsEven r hr (fun j ↦ j.val + 1) η) ≤
      2 * Real.pi * Real.sqrt ((r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) / 6) := by
  have h := sInf_frameLength_openingsEven_le r hr (fun j ↦ j.val + 1)
    (fun j ↦ Nat.succ_pos j.val) (fun _ _ hij h' ↦ hij (Fin.ext (Nat.succ.inj h'))) hη
  rwa [sum_sq_succ_eq] at h

end FrameLengthBounds

end Papers.arxiv_2606_10606
