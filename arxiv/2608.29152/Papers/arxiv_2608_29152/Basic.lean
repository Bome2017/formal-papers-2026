module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Belomestny, "Uniform Statistical
   Convergence of Empirical Sinkhorn Potentials with Exponential and Polynomial Dependence on
   the Regularization Parameter", arXiv:2608.29152 (v1), https://arxiv.org/abs/2608.29152.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import PaperLib.Probability.EmpiricalProcess.Basic
public import PaperLib.Probability.Filtering.BoltzmannGibbs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Log.BirkhoffCrossRatio
import TauCeti.MeasureTheory.OptimalTransport.Entropic.SchroedingerSystem

/-!
# Quotient Supremum Metric, Sinkhorn Operators, and Birkhoff Contraction

Core definitions and deterministic contraction estimates for entropic optimal transport potentials
on compact metric spaces, formalized from Sections 1 and 3 of Denis Belomestny,
*Uniform Statistical Convergence of Empirical Sinkhorn Potentials with Exponential and Polynomial
Dependence on the Regularization Parameter* (`arXiv:2608.29152v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.29152».osc`, `Papers.«arxiv-2608.29152».osc_eq_sSup_sub_sInf`:
  alias for `ProbabilityTheory.osc` and its `sSup (range f) - sInf (range f)` characterization on
  bounded functions.
- `Papers.«arxiv-2608.29152».constSubmodule`, `Papers.«arxiv-2608.29152».PotentialQuotient`,
  `Papers.«arxiv-2608.29152».dist_mkQ_eq_half_osc`: the quotient Banach space `C(X, ℝ) ⧸ ℝ`
  with quotient supremum distance equal to half the oscillation of the difference.
- `Papers.«arxiv-2608.29152».anchorAt`,
  `Papers.«arxiv-2608.29152».abs_anchorAt_sub_le_two_mul_dist`:
  zero-anchored gauge normalization `f - f x₀` and its `2 d_∞` supremum bound.
- `Papers.«arxiv-2608.29152».sinkhornOpY`, `Papers.«arxiv-2608.29152».sinkhornOpX`,
  `Papers.«arxiv-2608.29152».sinkhornMap`, `Papers.«arxiv-2608.29152».IsSchrodingerPair`:
  Sinkhorn integral operators and the Schrödinger potential system, together with existence and
  uniqueness up to additive constants (`exists_isSchrodingerPair`, `unique_isSchrodingerPair`).
- `Papers.«arxiv-2608.29152».osc_sinkhornOpY_le`,
  `Papers.«arxiv-2608.29152».osc_sinkhornOpY_sub_le`,
  `Papers.«arxiv-2608.29152».osc_sinkhornOpX_le`,
  `Papers.«arxiv-2608.29152».osc_sinkhornOpX_sub_le`:
  oscillation bound and nonexpansiveness of the Sinkhorn operators.
- `Papers.«arxiv-2608.29152».osc_sinkhornOpY_sub_le_tanh`,
  `Papers.«arxiv-2608.29152».osc_sinkhornOpX_sub_le_tanh`: strict Birkhoff–Hopf contraction with
  factor `tanh (osc c / (2 * ε))`.

## Source correspondence

- Section 1 (`sec:introduction`): `osc`, `osc_eq_sSup_sub_sInf`, `PotentialQuotient`,
  `dist_mkQ_eq_half_osc`, `sinkhornOpY`, `sinkhornOpX`, `sinkhornMap`, `IsSchrodingerPair`,
  `empiricalMeasure`.
- Lemma 3.1 (`lem:soft-basic`): `osc_sinkhornOpY_le`, `osc_sinkhornOpY_sub_le`,
  `osc_sinkhornOpX_le`, `osc_sinkhornOpX_sub_le`.
- Lemma 3.2 (`lem:birkhoff`): `osc_sinkhornOpY_sub_le_tanh`, `osc_sinkhornOpX_sub_le_tanh`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2608_29152

/-! ### 1. Oscillation, Quotient Supremum Norm, and Zero-Anchored Gauge -/

section Oscillation

variable {X : Type*}

/-- Alias for `ProbabilityTheory.osc`, the oscillation seminorm `sup_{x, x'} |f x - f x'|`. -/
abbrev osc (f : X → ℝ) : ℝ :=
  ProbabilityTheory.osc f

/-- For a bounded function on a nonempty space, `osc f = sSup (range f) - sInf (range f)`. -/
theorem osc_eq_sSup_sub_sInf [Nonempty X] {f : X → ℝ} (hbd : BddBelow (Set.range f))
    (hbu : BddAbove (Set.range f)) :
    osc f = sSup (Set.range f) - sInf (Set.range f) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine le_antisymm ?_ ?_
  · refine ProbabilityTheory.osc_le_of_forall_abs_sub_le
      (sub_nonneg.mpr ((csInf_le hbd (mem_range_self x₀)).trans
        (le_csSup hbu (mem_range_self x₀)))) fun x y ↦ abs_le.mpr ?_
    exact ⟨by linarith [csInf_le hbd (mem_range_self x), le_csSup hbu (mem_range_self y)],
      by linarith [le_csSup hbu (mem_range_self x), csInf_le hbd (mem_range_self y)]⟩
  · obtain ⟨m, hm⟩ := hbd
    obtain ⟨M, hM⟩ := hbu
    have hbdd_abs : BddAbove (Set.range fun x : X ↦ |f x|) :=
      ⟨max |m| |M|, by
        rintro _ ⟨x, rfl⟩
        rw [abs_le]
        exact ⟨by linarith [hm (mem_range_self x), neg_abs_le m, le_max_left |m| |M|],
          by linarith [hM (mem_range_self x), le_abs_self M, le_max_right |m| |M|]⟩⟩
    rw [sub_le_iff_le_add]
    refine csSup_le (range_nonempty f) ?_
    rintro _ ⟨x, rfl⟩
    rw [← sub_le_iff_le_add']
    refine le_csInf (range_nonempty f) ?_
    rintro _ ⟨y, rfl⟩
    linarith [le_abs_self (f x - f y),
      ProbabilityTheory.abs_sub_le_osc_of_bddAbove_abs hbdd_abs x y]

/-- On a nonempty space, `osc f` equals the supremum of pairwise differences `f x - f x'`. -/
theorem osc_eq_iSup_sub [Nonempty X] {f : X → ℝ} (hbd : BddBelow (Set.range f))
    (hbu : BddAbove (Set.range f)) :
    osc f = ⨆ x : X, ⨆ x' : X, (f x - f x') := by
  rw [osc_eq_sSup_sub_sInf hbd hbu]
  obtain ⟨M, hM⟩ := hbu
  obtain ⟨m, hm⟩ := hbd
  have hbdd_inner : ∀ x : X, BddAbove (Set.range fun y : X ↦ f x - f y) := fun x ↦
    ⟨f x - m, by rintro _ ⟨y, rfl⟩; linarith [hm (mem_range_self y)]⟩
  have hbdd_outer : BddAbove (Set.range fun z : X ↦ ⨆ y : X, (f z - f y)) :=
    ⟨M - m, by
      rintro _ ⟨z, rfl⟩
      refine ciSup_le fun y ↦ ?_
      linarith [hM (mem_range_self z), hm (mem_range_self y)]⟩
  refine le_antisymm ?_ ?_
  · rw [sub_le_iff_le_add]
    refine csSup_le (range_nonempty f) ?_
    rintro _ ⟨x, rfl⟩
    rw [← sub_le_iff_le_add']
    refine le_csInf (range_nonempty f) ?_
    rintro _ ⟨x', rfl⟩
    have h1 : f x - f x' ≤ ⨆ y : X, (f x - f y) := le_ciSup (hbdd_inner x) x'
    have h2 : (⨆ y : X, (f x - f y)) ≤ ⨆ z : X, ⨆ y : X, (f z - f y) := le_ciSup hbdd_outer x
    linarith [h1.trans h2]
  · refine ciSup_le fun x ↦ ciSup_le fun x' ↦ ?_
    exact sub_le_sub (le_csSup ⟨M, hM⟩ (mem_range_self x)) (csInf_le ⟨m, hm⟩ (mem_range_self x'))

/-- Pointwise differences are bounded by `osc f`. -/
theorem sub_le_osc {f : X → ℝ} (hbd : BddBelow (Set.range f)) (hbu : BddAbove (Set.range f))
    (x x' : X) : f x - f x' ≤ osc f := by
  have : Nonempty X := ⟨x⟩
  rw [osc_eq_sSup_sub_sInf hbd hbu]
  exact sub_le_sub (le_csSup hbu (mem_range_self x)) (csInf_le hbd (mem_range_self x'))

/-- An upper bound on all differences `f x - f x'` bounds `osc f` on a nonempty space. -/
theorem osc_le_of_sub_le [Nonempty X] {f : X → ℝ} {C : ℝ}
    (h : ∀ x x' : X, f x - f x' ≤ C) : osc f ≤ C := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hC : 0 ≤ C := by simpa using h x₀ x₀
  exact ProbabilityTheory.osc_le_of_forall_abs_sub_le hC fun x x' ↦
    abs_le.mpr ⟨by linarith [h x' x], h x x'⟩

/-- Coordinate swap leaves the bivariate oscillation `osc c` invariant. -/
theorem osc_comp_swap {Y : Type*} (c : X × Y → ℝ) : osc (c ∘ Prod.swap) = osc c := by
  change ProbabilityTheory.osc (c ∘ Prod.swap) = ProbabilityTheory.osc c
  rw [ProbabilityTheory.osc_def, ProbabilityTheory.osc_def]
  congr 1
  ext r
  simp only [mem_range, Function.comp_apply, Prod.exists, Prod.swap_prod_mk]
  exact ⟨fun ⟨y₁, x₁, y₂, x₂, h⟩ ↦ ⟨x₁, y₁, x₂, y₂, h⟩,
    fun ⟨x₁, y₁, x₂, y₂, h⟩ ↦ ⟨y₁, x₁, y₂, x₂, h⟩⟩

/-- For a continuous function on a compact space, `osc f ≤ 2 * ‖f‖`. -/
theorem osc_le_two_mul_norm [TopologicalSpace X] [CompactSpace X] [Nonempty X] (f : C(X, ℝ)) :
    osc f ≤ 2 * ‖f‖ := by
  refine osc_le_of_sub_le fun x x' ↦ ?_
  have h1 : |f x| ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f x
  have h2 : |f x'| ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f x'
  linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]

/-- Zero-anchored gauge normalization `f - f x₀` of a function `f : X → ℝ` at `x₀ : X`. -/
def anchorAt (x₀ : X) (f : X → ℝ) (x : X) : ℝ :=
  f x - f x₀

/-- Definitional expansion of `anchorAt`. -/
theorem anchorAt_def (x₀ : X) (f : X → ℝ) (x : X) : anchorAt x₀ f x = f x - f x₀ := by rfl

/-- `anchorAt x₀ f` vanishes at `x₀`. -/
@[simp]
theorem anchorAt_self (x₀ : X) (f : X → ℝ) : anchorAt x₀ f x₀ = 0 := sub_self _

end Oscillation

section QuotientSpace

variable (X : Type*) [TopologicalSpace X]

/-- The submodule of constant real-valued continuous functions on `X`. -/
def constSubmodule : Submodule ℝ C(X, ℝ) where
  carrier := {f : C(X, ℝ) | ∃ a : ℝ, f = ContinuousMap.const X a}
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by ext x; simp⟩
  zero_mem' := ⟨0, by ext x; simp⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    exact ⟨c * a, by ext x; simp⟩

/-- Membership in `constSubmodule X` holds iff `f` equals a constant function. -/
@[simp]
theorem mem_constSubmodule_iff {f : C(X, ℝ)} :
    f ∈ constSubmodule X ↔ ∃ a : ℝ, f = ContinuousMap.const X a := by
  rfl

/-- `constSubmodule X` is closed in the supremum norm on `C(X, ℝ)` when `X` is compact. -/
theorem isClosed_constSubmodule [CompactSpace X] : IsClosed (constSubmodule X : Set C(X, ℝ)) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have : Subsingleton C(X, ℝ) := ⟨fun f g ↦ ContinuousMap.ext fun x ↦ isEmptyElim x⟩
    exact isClosed_discrete _
  · have heq : (constSubmodule X : Set C(X, ℝ)) =
        {f : C(X, ℝ) | f - ContinuousMap.const X (f x₀) = 0} := by
      ext f
      simp only [SetLike.mem_coe, mem_constSubmodule_iff, Set.mem_ofPred_eq, sub_eq_zero]
      refine ⟨?_, fun h ↦ ⟨f x₀, h⟩⟩
      rintro ⟨a, rfl⟩
      rfl
    rw [heq]
    refine isClosed_eq (continuous_id.sub ?_) continuous_const
    rw [Metric.continuous_iff]
    intro f ε hε
    refine ⟨ε, hε, fun g hg ↦ ?_⟩
    rw [dist_eq_norm] at hg ⊢
    have hnorm : ‖ContinuousMap.const X (g x₀) - ContinuousMap.const X (f x₀)‖ ≤ ‖g - f‖ := by
      refine (ContinuousMap.norm_le _ (norm_nonneg (g - f))).mpr fun x ↦ ?_
      calc ‖(ContinuousMap.const X (g x₀) - ContinuousMap.const X (f x₀)) x‖
          = |g x₀ - f x₀| := by simp [Real.norm_eq_abs]
        _ = |(g - f) x₀| := rfl
        _ ≤ ‖g - f‖ := ContinuousMap.norm_coe_le_norm (g - f) x₀
    exact hnorm.trans_lt hg

/-- Scoped closedness instance equipping `PotentialQuotient X` with its Banach quotient norm on
compact spaces. -/
scoped instance instIsClosedConstSubmodule [CompactSpace X] :
    IsClosed (constSubmodule X : Set C(X, ℝ)) :=
  isClosed_constSubmodule X

/-- The quotient Banach space `C(X, ℝ) ⧸ ℝ` of continuous potentials modulo additive constants. -/
abbrev PotentialQuotient := C(X, ℝ) ⧸ constSubmodule X

variable {X}

/-- The quotient norm of `[u] ∈ PotentialQuotient X` equals `osc u / 2` on a nonempty
compact space. -/
theorem norm_mkQ_eq_half_osc [CompactSpace X] [Nonempty X] (u : C(X, ℝ)) :
    ‖Submodule.Quotient.mk (p := constSubmodule X) u‖ = osc u / 2 := by
  have hbd : BddBelow (Set.range u) := (isCompact_range u.continuous).bddBelow
  have hbu : BddAbove (Set.range u) := (isCompact_range u.continuous).bddAbove
  refine le_antisymm ?_ ?_
  · let a₀ : ℝ := (sSup (Set.range u) + sInf (Set.range u)) / 2
    have hmem : ContinuousMap.const X a₀ ∈ constSubmodule X := ⟨a₀, rfl⟩
    have heq : Submodule.Quotient.mk (p := constSubmodule X) u =
        Submodule.Quotient.mk (p := constSubmodule X) (u - ContinuousMap.const X a₀) := by
      symm
      rw [Submodule.Quotient.eq]
      have hdiff : (u - ContinuousMap.const X a₀) - u = -ContinuousMap.const X a₀ := by
        ext x; simp
      rw [hdiff]
      exact (constSubmodule X).neg_mem hmem
    have hle := heq ▸
      Submodule.Quotient.norm_mk_le (constSubmodule X) (u - ContinuousMap.const X a₀)
    refine hle.trans ?_
    rw [ContinuousMap.norm_le _ (div_nonneg (ProbabilityTheory.osc_nonneg u : 0 ≤ osc u)
      zero_le_two)]
    intro x
    have hosc : ProbabilityTheory.osc ⇑u = sSup (Set.range u) - sInf (Set.range u) :=
      osc_eq_sSup_sub_sInf hbd hbu
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply]
    rw [Real.norm_eq_abs, abs_le, hosc]
    have h1 : sInf (Set.range u) ≤ u x := csInf_le hbd (mem_range_self x)
    have h2 : u x ≤ sSup (Set.range u) := le_csSup hbu (mem_range_self x)
    dsimp [a₀]
    constructor <;> linarith
  · rw [Submodule.Quotient.mk]
    change osc u / 2 ≤ ‖QuotientAddGroup.mk' (constSubmodule X).toAddSubgroup u‖
    rw [QuotientAddGroup.le_norm_iff]
    intro v hv
    have hv' : Submodule.Quotient.mk (p := constSubmodule X) v =
        Submodule.Quotient.mk (p := constSubmodule X) u := hv
    rw [Submodule.Quotient.eq, mem_constSubmodule_iff] at hv'
    obtain ⟨a, ha⟩ := hv'
    have hvu : (v : X → ℝ) = fun x ↦ u x + a := funext fun x ↦ by
      have hx := ContinuousMap.congr_fun ha x
      simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply] at hx
      linarith
    have hosc_eq : osc u = osc v := by
      rw [hvu]
      exact (ProbabilityTheory.osc_add_const u a).symm
    rw [hosc_eq]
    linarith [osc_le_two_mul_norm v]

/-- The quotient distance `d_∞([u], [v])` equals `osc (u - v) / 2` on a nonempty compact space. -/
theorem dist_mkQ_eq_half_osc [CompactSpace X] [Nonempty X] (u v : C(X, ℝ)) :
    dist (Submodule.Quotient.mk (p := constSubmodule X) u)
      (Submodule.Quotient.mk (p := constSubmodule X) v) = osc (u - v) / 2 := by
  have : IsClosed (constSubmodule X : Set C(X, ℝ)) := isClosed_constSubmodule X
  rw [dist_eq_norm, ← Submodule.Quotient.mk_sub, norm_mkQ_eq_half_osc]

/-- Quotient distance is bounded above by the supremum norm of the difference. -/
theorem dist_mkQ_le_norm [CompactSpace X] [Nonempty X] (u v : C(X, ℝ)) :
    dist (Submodule.Quotient.mk (p := constSubmodule X) u)
      (Submodule.Quotient.mk (p := constSubmodule X) v) ≤ ‖u - v‖ := by
  rw [dist_mkQ_eq_half_osc]
  linarith [osc_le_two_mul_norm (u - v)]

/-- The supremum norm of the zero-anchored difference is at most twice the quotient distance. -/
theorem abs_anchorAt_sub_le_two_mul_dist [CompactSpace X] [Nonempty X] (x₀ : X)
    (u v : C(X, ℝ)) (x : X) :
    |anchorAt x₀ u x - anchorAt x₀ v x| ≤
      2 * dist (Submodule.Quotient.mk (p := constSubmodule X) u)
        (Submodule.Quotient.mk (p := constSubmodule X) v) := by
  rw [dist_mkQ_eq_half_osc, mul_div_cancel₀ _ two_ne_zero]
  have hbd : BddBelow (Set.range (u - v)) := (isCompact_range (u - v).continuous).bddBelow
  have hbu : BddAbove (Set.range (u - v)) := (isCompact_range (u - v).continuous).bddAbove
  have heq : anchorAt x₀ u x - anchorAt x₀ v x = (u - v) x - (u - v) x₀ := by
    simp only [anchorAt_def, ContinuousMap.sub_apply]
    ring
  rw [heq, abs_le]
  refine ⟨?_, sub_le_osc hbd hbu x x₀⟩
  linarith [sub_le_osc hbd hbu x₀ x]

end QuotientSpace

/-! ### 2. Sinkhorn Integral Operators and the Schrödinger System -/

section SinkhornOperators

variable {X Y : Type*}

/-- Left-marginal soft-min Sinkhorn integral operator
`(T_ρ^Y h)(x) := -ε * log ∫ y, exp ((h y - c (x, y)) / ε) dρ(y)`. -/
def sinkhornOpY [MeasurableSpace Y] (c : X × Y → ℝ) (ε : ℝ) (ρ : Measure Y)
    (h : Y → ℝ) (x : X) : ℝ :=
  -ε * Real.log (∫ y, Real.exp ((h y - c (x, y)) / ε) ∂ρ)

/-- Definitional expansion of `sinkhornOpY`. -/
theorem sinkhornOpY_def [MeasurableSpace Y] (c : X × Y → ℝ) (ε : ℝ) (ρ : Measure Y)
    (h : Y → ℝ) (x : X) :
    sinkhornOpY c ε ρ h x = -ε * Real.log (∫ y, Real.exp ((h y - c (x, y)) / ε) ∂ρ) := by
  rfl

/-- Right-marginal soft-min Sinkhorn integral operator
`(T_σ^X u)(y) := -ε * log ∫ x, exp ((u x - c (x, y)) / ε) dσ(x)`. -/
def sinkhornOpX [MeasurableSpace X] (c : X × Y → ℝ) (ε : ℝ) (σ : Measure X)
    (u : X → ℝ) (y : Y) : ℝ :=
  -ε * Real.log (∫ x, Real.exp ((u x - c (x, y)) / ε) ∂σ)

/-- Definitional expansion of `sinkhornOpX`. -/
theorem sinkhornOpX_def [MeasurableSpace X] (c : X × Y → ℝ) (ε : ℝ) (σ : Measure X)
    (u : X → ℝ) (y : Y) :
    sinkhornOpX c ε σ u y = -ε * Real.log (∫ x, Real.exp ((u x - c (x, y)) / ε) ∂σ) := by
  rfl

/-- Full Sinkhorn sweep `Φ_ε := T_ν^Y ∘ T_μ^X`. -/
def sinkhornMap [MeasurableSpace X] [MeasurableSpace Y] (c : X × Y → ℝ) (ε : ℝ)
    (μ : Measure X) (ν : Measure Y) (u : X → ℝ) : X → ℝ :=
  sinkhornOpY c ε ν (sinkhornOpX c ε μ u)

/-- Definitional expansion of `sinkhornMap`. -/
theorem sinkhornMap_def [MeasurableSpace X] [MeasurableSpace Y] (c : X × Y → ℝ) (ε : ℝ)
    (μ : Measure X) (ν : Measure Y) (u : X → ℝ) (x : X) :
    sinkhornMap c ε μ ν u x = sinkhornOpY c ε ν (sinkhornOpX c ε μ u) x := by
  rfl

/-- Empirical probability measure `(1/n) ∑_{i=1}^n δ_{x_i}` for a sample `x : Fin n → X`,
reusing `TauCeti.Probability.empiricalFiniteMeasure`. -/
abbrev empiricalMeasure [MeasurableSpace X] {n : ℕ} (x : Fin n → X) : Measure X :=
  (TauCeti.Probability.empiricalFiniteMeasure x : Measure X)

/-- For `0 < n`, `empiricalMeasure x` is a probability measure. -/
theorem isProbabilityMeasure_empiricalMeasure [MeasurableSpace X] {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) : IsProbabilityMeasure (empiricalMeasure x) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  infer_instance

/-- Integration against `empiricalMeasure x` equals `ProbabilityTheory.empiricalExpectation x`. -/
theorem integral_empiricalMeasure [MeasurableSpace X] [MeasurableSingletonClass X] {n : ℕ}
    (x : Fin n → X) (f : X → ℝ) :
    ∫ z, f z ∂empiricalMeasure x = ProbabilityTheory.empiricalExpectation x f := by
  rw [TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    smul_eq_mul, ProbabilityTheory.empiricalExpectation_def]

/-- A pair `(f, g)` of continuous potentials solves the Schrödinger system for `(c, ε, μ, ν)`
if `f = T_ν^Y g` and `g = T_μ^X f` pointwise everywhere. -/
def IsSchrodingerPair [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    (c : X × Y → ℝ) (ε : ℝ) (μ : Measure X) (ν : Measure Y)
    (f : C(X, ℝ)) (g : C(Y, ℝ)) : Prop :=
  (∀ x : X, f x = sinkhornOpY c ε ν g x) ∧ (∀ y : Y, g y = sinkhornOpX c ε μ f y)

/-- Equivalence characterization of `IsSchrodingerPair`. -/
@[simp]
theorem isSchrodingerPair_iff [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ} {ε : ℝ} {μ : Measure X} {ν : Measure Y}
    {f : C(X, ℝ)} {g : C(Y, ℝ)} :
    IsSchrodingerPair c ε μ ν f g ↔
      (∀ x : X, f x = sinkhornOpY c ε ν g x) ∧ (∀ y : Y, g y = sinkhornOpX c ε μ f y) := by
  rfl

/-- Integrability of the Gibbs kernel section `y ↦ exp ((h y - c (x, y)) / ε)` for bounded
measurable `h` and continuous `c` on compact spaces. -/
theorem integrable_exp_sub_div [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure Y) [IsFiniteMeasure ρ] {c : X × Y → ℝ} (hc : Continuous c)
    {ε : ℝ} (hε : 0 < ε) {h : Y → ℝ} (hm : Measurable h) {B : ℝ} (hB : ∀ y, |h y| ≤ B)
    (x : X) :
    Integrable (fun y ↦ Real.exp ((h y - c (x, y)) / ε)) ρ := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z : X × Y, |c z| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image (continuous_norm.comp hc).continuousOn
    exact ⟨max M 0, fun z ↦ (hM ⟨z, mem_univ z, rfl⟩).trans (le_max_left M 0)⟩
  refine Integrable.of_bound ?_ (Real.exp ((B + M) / ε)) (ae_of_all _ fun y ↦ ?_)
  · exact ((hm.sub (hc.comp (continuous_const.prodMk continuous_id)).measurable).div_const
      ε).exp.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact div_le_div_of_nonneg_right
      (by linarith [(abs_le.mp (hB y)).2, (abs_le.mp (hM (x, y))).1]) hε.le

/-- Pointwise positivity of the Gibbs kernel integral for bounded measurable `h` and
continuous `c`. -/
theorem integral_exp_sub_div_pos [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] {c : X × Y → ℝ} (hc : Continuous c)
    {ε : ℝ} (hε : 0 < ε) {h : Y → ℝ} (hm : Measurable h) {B : ℝ} (hB : ∀ y, |h y| ≤ B)
    (x : X) :
    0 < ∫ y, Real.exp ((h y - c (x, y)) / ε) ∂ρ :=
  integral_exp_pos (integrable_exp_sub_div ρ hc hε hm hB x)

/-- Continuity of `sinkhornOpY c ε ρ h` for continuous `c` and bounded measurable `h`. -/
theorem continuous_sinkhornOpY [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] {c : X × Y → ℝ} (hc : Continuous c)
    {ε : ℝ} (hε : 0 < ε) {h : Y → ℝ} (hm : Measurable h) {B : ℝ} (hB : ∀ y, |h y| ≤ B) :
    Continuous (sinkhornOpY c ε ρ h) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z : X × Y, |c z| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image (continuous_norm.comp hc).continuousOn
    exact ⟨max M 0, fun z ↦ (hM ⟨z, mem_univ z, rfl⟩).trans (le_max_left M 0)⟩
  let K : ℝ := Real.exp ((B + M) / ε)
  have hK_pos : 0 < K := Real.exp_pos _
  have hexp_lip : ∀ {a b : ℝ}, a ≤ (B + M) / ε → b ≤ (B + M) / ε →
      |Real.exp a - Real.exp b| ≤ K * |a - b| := by
    intro a b ha hb
    wlog hba : b ≤ a generalizing a b
    · simpa only [abs_sub_comm] using this hb ha (le_of_not_ge hba)
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    have h1 : 1 - Real.exp (b - a) ≤ a - b := by
      linarith [Real.add_one_le_exp (b - a)]
    have hfactor : Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (b - a)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    rw [hfactor]
    calc Real.exp a * (1 - Real.exp (b - a))
        ≤ Real.exp a * (a - b) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ K * (a - b) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (sub_nonneg.mpr hba)
  have hcont_int : Continuous fun x : X ↦ ∫ y, Real.exp ((h y - c (x, y)) / ε) ∂ρ := by
    rw [Metric.continuous_iff']
    intro x₀ η hη
    set τ : ℝ := η * ε / (2 * K)
    have hτ : 0 < τ := by positivity
    have hnbhd : ∀ y : Y, ∃ U : Set X, ∃ V : Set Y,
        IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ y ∈ V ∧
        ∀ x ∈ U, ∀ y' ∈ V, |c (x, y') - c (x₀, y)| < τ / 2 := by
      intro y
      have hopen : IsOpen {p : X × Y | |c p - c (x₀, y)| < τ / 2} :=
        isOpen_lt ((hc.sub continuous_const).abs) continuous_const
      have hmem : (x₀, y) ∈ {p : X × Y | |c p - c (x₀, y)| < τ / 2} := by
        simp [hτ]
      obtain ⟨U, V, hUo, hVo, hx₀U, hyV, hsub⟩ := isOpen_prod_iff.mp hopen x₀ y hmem
      exact ⟨U, V, hUo, hVo, hx₀U, hyV, fun x hx y' hy' ↦ hsub ⟨hx, hy'⟩⟩
    choose U V hUo hVo hx₀U hyV hc_bound using hnbhd
    obtain ⟨s, hs⟩ :=
      isCompact_univ.elim_finite_subcover V hVo (fun y _ ↦ mem_iUnion.mpr ⟨y, hyV y⟩)
    let W : Set X := ⋂ y ∈ s, U y
    have hWo : IsOpen W := isOpen_biInter_finset fun y _ ↦ hUo y
    have hx₀W : x₀ ∈ W := mem_iInter₂.mpr fun y _ ↦ hx₀U y
    refine Filter.Eventually.mono (hWo.mem_nhds hx₀W) fun x hxW ↦ ?_
    have hint_x := integrable_exp_sub_div ρ hc hε hm hB x
    have hint_x₀ := integrable_exp_sub_div ρ hc hε hm hB x₀
    rw [Real.dist_eq, ← integral_sub hint_x hint_x₀, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    have hpt : ∀ y' : Y, ‖Real.exp ((h y' - c (x, y')) / ε) -
        Real.exp ((h y' - c (x₀, y')) / ε)‖ ≤ η / 2 := fun y' ↦ by
      obtain ⟨y, hys, hy'V⟩ := mem_iUnion₂.mp (hs (mem_univ y'))
      have hxU : x ∈ U y := mem_iInter₂.mp hxW y hys
      have hdiff_c : |c (x, y') - c (x₀, y')| < τ := by
        calc |c (x, y') - c (x₀, y')|
            ≤ |c (x, y') - c (x₀, y)| + |c (x₀, y) - c (x₀, y')| := abs_sub_le ..
          _ = |c (x, y') - c (x₀, y)| + |c (x₀, y') - c (x₀, y)| := by rw [abs_sub_comm (c (x₀, y))]
          _ < τ / 2 + τ / 2 := add_lt_add (hc_bound y x hxU y' hy'V)
              (hc_bound y x₀ (hx₀U y) y' hy'V)
          _ = τ := add_halves τ
      have ha_le : (h y' - c (x, y')) / ε ≤ (B + M) / ε :=
        div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hB y')).2, (abs_le.mp (hM (x, y'))).1])
          hε.le
      have hb_le : (h y' - c (x₀, y')) / ε ≤ (B + M) / ε :=
        div_le_div_of_nonneg_right
          (by linarith [(abs_le.mp (hB y')).2, (abs_le.mp (hM (x₀, y'))).1]) hε.le
      rw [Real.norm_eq_abs]
      calc |Real.exp ((h y' - c (x, y')) / ε) - Real.exp ((h y' - c (x₀, y')) / ε)|
          ≤ K * |(h y' - c (x, y')) / ε - (h y' - c (x₀, y')) / ε| := hexp_lip ha_le hb_le
        _ = K * (|c (x₀, y') - c (x, y')| / ε) := by
            congr 1
            rw [show (h y' - c (x, y')) / ε - (h y' - c (x₀, y')) / ε =
              (c (x₀, y') - c (x, y')) / ε by ring, abs_div, abs_of_pos hε]
        _ ≤ K * (τ / ε) := by
            gcongr
            rw [abs_sub_comm]
            exact hdiff_c.le
        _ = η / 2 := by
            dsimp [τ]
            field_simp [hε.ne', hK_pos.ne']
    have hmono : ∫ y', ‖Real.exp ((h y' - c (x, y')) / ε) -
        Real.exp ((h y' - c (x₀, y')) / ε)‖ ∂ρ ≤ ∫ _ : Y, η / 2 ∂ρ :=
      integral_mono (hint_x.sub hint_x₀).norm (integrable_const _) hpt
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
    linarith
  refine continuous_const.mul (Continuous.log hcont_int fun x ↦ ?_)
  exact (integral_exp_sub_div_pos ρ hc hε hm hB x).ne'

/-- Continuity of `sinkhornOpX c ε σ u` for continuous `c` and bounded measurable `u`. -/
theorem continuous_sinkhornOpX [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    (σ : Measure X) [IsProbabilityMeasure σ] {c : X × Y → ℝ} (hc : Continuous c)
    {ε : ℝ} (hε : 0 < ε) {u : X → ℝ} (hm : Measurable u) {B : ℝ} (hB : ∀ x, |u x| ≤ B) :
    Continuous (sinkhornOpX c ε σ u) := by
  have heq : sinkhornOpX c ε σ u = sinkhornOpY (c ∘ Prod.swap) ε σ u := rfl
  rw [heq]
  exact continuous_sinkhornOpY σ (hc.comp continuous_swap) hε hm hB

/-- Shifting `h` by a constant shifts `sinkhornOpY c ε ρ h` by `-a` when the Gibbs kernel is
integrable. -/
theorem sinkhornOpY_add_const [MeasurableSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (c : X × Y → ℝ) {ε : ℝ} (hε : 0 < ε) {h : Y → ℝ} (x : X)
    (hint : Integrable (fun y ↦ Real.exp ((h y - c (x, y)) / ε)) ρ) (a : ℝ) :
    sinkhornOpY c ε ρ (fun y ↦ h y + a) x = sinkhornOpY c ε ρ h x - a := by
  simp only [sinkhornOpY]
  have hsplit : (fun y ↦ Real.exp ((h y + a - c (x, y)) / ε)) =
      fun y ↦ Real.exp ((h y - c (x, y)) / ε) * Real.exp (a / ε) := by
    ext y
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit, integral_mul_const]
  have hpos : 0 < ∫ y, Real.exp ((h y - c (x, y)) / ε) ∂ρ := integral_exp_pos hint
  rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [hε.ne']
  ring

/-- Shifting `u` by a constant shifts `sinkhornOpX c ε σ u` by `-a` when the Gibbs kernel is
integrable. -/
theorem sinkhornOpX_add_const [MeasurableSpace X] (σ : Measure X) [IsProbabilityMeasure σ]
    (c : X × Y → ℝ) {ε : ℝ} (hε : 0 < ε) {u : X → ℝ} (y : Y)
    (hint : Integrable (fun x ↦ Real.exp ((u x - c (x, y)) / ε)) σ) (a : ℝ) :
    sinkhornOpX c ε σ (fun x ↦ u x + a) y = sinkhornOpX c ε σ u y - a :=
  sinkhornOpY_add_const σ (c ∘ Prod.swap) hε y hint a

/-- Adding separable functions `a(x) + b(y)` to the cost shifts `sinkhornOpY` when the Gibbs
kernel is integrable. -/
theorem sinkhornOpY_add_separable [MeasurableSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (c : X × Y → ℝ) (a : X → ℝ) (b : Y → ℝ) {ε : ℝ} (hε : 0 < ε) {h : Y → ℝ} (x : X)
    (hint : Integrable (fun y ↦ Real.exp ((h y - c (x, y)) / ε)) ρ) :
    sinkhornOpY (fun z : X × Y ↦ c z + a z.1 + b z.2) ε ρ (fun y ↦ h y + b y) x =
      sinkhornOpY c ε ρ h x + a x := by
  simp only [sinkhornOpY]
  have hsplit : (fun y ↦ Real.exp ((h y + b y - (c (x, y) + a x + b y)) / ε)) =
      fun y ↦ Real.exp ((h y - c (x, y)) / ε) * Real.exp (-a x / ε) := by
    ext y
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit, integral_mul_const]
  have hpos : 0 < ∫ y, Real.exp ((h y - c (x, y)) / ε) ∂ρ := integral_exp_pos hint
  rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [hε.ne']
  ring

/-- Separable-shift invariance of `IsSchrodingerPair`: `(f, g)` solves the Schrödinger system for
`c(x, y) + a(x) + b(y)` iff `(f - a, g - b)` solves it for `c(x, y)`. -/
theorem isSchrodingerPair_add_separable_iff [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ} (hc : Continuous c) (a : C(X, ℝ)) (b : C(Y, ℝ)) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (f : C(X, ℝ)) (g : C(Y, ℝ)) :
    IsSchrodingerPair (fun z : X × Y ↦ c z + a z.1 + b z.2) ε μ ν (f + a) (g + b) ↔
      IsSchrodingerPair c ε μ ν f g := by
  obtain ⟨Bf, hBf⟩ : ∃ B : ℝ, ∀ x, |f x| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image (continuous_norm.comp f.continuous).continuousOn
    exact ⟨max B 0, fun x ↦ (hB ⟨x, mem_univ x, rfl⟩).trans (le_max_left B 0)⟩
  obtain ⟨Bg, hBg⟩ : ∃ B : ℝ, ∀ y, |g y| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image (continuous_norm.comp g.continuous).continuousOn
    exact ⟨max B 0, fun y ↦ (hB ⟨y, mem_univ y, rfl⟩).trans (le_max_left B 0)⟩
  have hint_g (x : X) : Integrable (fun y ↦ Real.exp ((g y - c (x, y)) / ε)) ν :=
    integrable_exp_sub_div ν hc hε g.continuous.measurable hBg x
  have hint_f (y : Y) : Integrable (fun x ↦ Real.exp ((f x - c (x, y)) / ε)) μ :=
    integrable_exp_sub_div μ (hc.comp continuous_swap) hε f.continuous.measurable hBf y
  constructor
  · rintro ⟨hf, hg⟩
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · have hx := hf x
      simp only [ContinuousMap.add_apply] at hx
      have hgb : (⇑(g + b) : Y → ℝ) = fun y ↦ g y + b y := rfl
      rw [hgb, sinkhornOpY_add_separable ν c a b hε x (hint_g x)] at hx
      linarith
    · have hy := hg y
      simp only [ContinuousMap.add_apply] at hy
      have hfa : (⇑(f + a) : X → ℝ) = fun x ↦ f x + a x := rfl
      have hswap : sinkhornOpX (fun z : X × Y ↦ c z + a z.1 + b z.2) ε μ (fun x ↦ f x + a x) y =
          sinkhornOpY (fun z : Y × X ↦ (c ∘ Prod.swap) z + b z.1 + a z.2) ε μ
            (fun x ↦ f x + a x) y := by
        simp only [sinkhornOpX, sinkhornOpY]
        have heq : (fun x ↦ Real.exp ((f x + a x - (c (x, y) + a x + b y)) / ε)) =
            fun x ↦ Real.exp ((f x + a x - ((c ∘ Prod.swap) (y, x) + b y + a x)) / ε) := by
          ext x; simp only [Function.comp_apply, Prod.swap_prod_mk]; congr 1; ring
        rw [heq]
      rw [hfa, hswap, sinkhornOpY_add_separable μ (c ∘ Prod.swap) b a hε y (hint_f y)] at hy
      exact add_right_cancel hy
  · rintro ⟨hf, hg⟩
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · simp only [ContinuousMap.add_apply]
      have hgb : (⇑(g + b) : Y → ℝ) = fun y ↦ g y + b y := rfl
      rw [hgb, sinkhornOpY_add_separable ν c a b hε x (hint_g x), hf x]
    · simp only [ContinuousMap.add_apply]
      have hfa : (⇑(f + a) : X → ℝ) = fun x ↦ f x + a x := rfl
      have hswap : sinkhornOpX (fun z : X × Y ↦ c z + a z.1 + b z.2) ε μ (fun x ↦ f x + a x) y =
          sinkhornOpY (fun z : Y × X ↦ (c ∘ Prod.swap) z + b z.1 + a z.2) ε μ
            (fun x ↦ f x + a x) y := by
        simp only [sinkhornOpX, sinkhornOpY]
        have heq : (fun x ↦ Real.exp ((f x + a x - (c (x, y) + a x + b y)) / ε)) =
            fun x ↦ Real.exp ((f x + a x - ((c ∘ Prod.swap) (y, x) + b y + a x)) / ε) := by
          ext x; simp only [Function.comp_apply, Prod.swap_prod_mk]; congr 1; ring
        rw [heq]
      rw [hfa, hswap, sinkhornOpY_add_separable μ (c ∘ Prod.swap) b a hε y (hint_f y), hg y]
      rfl

end SinkhornOperators

/-! ### 3. Lemma 3.1 (`lem:soft-basic`) and Lemma 3.2 (`lem:birkhoff`) -/

section Contraction

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]

/-- For any probability measure `ρ` on `Y` and bounded measurable `h : Y → ℝ`,
`osc (T_ρ^Y h) ≤ osc c`. -/
theorem osc_sinkhornOpY_le [Nonempty X] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] {c : X × Y → ℝ} (hc : Continuous c)
    {ε : ℝ} (hε : 0 < ε) {h : Y → ℝ} (hm : Measurable h) {B : ℝ} (hB : ∀ y, |h y| ≤ B) :
    osc (sinkhornOpY c ε ρ h) ≤ osc c := by
  have hc_bd : BddBelow (Set.range c) := (isCompact_range hc).bddBelow
  have hc_bu : BddAbove (Set.range c) := (isCompact_range hc).bddAbove
  refine osc_le_of_sub_le fun x x' ↦ ?_
  have hint (z : X) : Integrable (fun y ↦ Real.exp ((h y - c (z, y)) / ε)) ρ :=
    integrable_exp_sub_div ρ hc hε hm hB z
  have hpos_x : 0 < ∫ y, Real.exp ((h y - c (x, y)) / ε) ∂ρ :=
    integral_exp_sub_div_pos ρ hc hε hm hB x
  have hpos_x' : 0 < ∫ y, Real.exp ((h y - c (x', y)) / ε) ∂ρ :=
    integral_exp_sub_div_pos ρ hc hε hm hB x'
  have hmono : ∫ y, Real.exp ((h y - c (x', y)) / ε) ∂ρ ≤
      Real.exp (osc c / ε) * ∫ y, Real.exp ((h y - c (x, y)) / ε) ∂ρ := by
    rw [← integral_const_mul]
    refine integral_mono (hint x') ((hint x).const_mul _) fun y ↦ ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have hdiff : c (x, y) - c (x', y) ≤ osc c := sub_le_osc hc_bd hc_bu (x, y) (x', y)
    have hdiv : (h y - c (x', y)) / ε ≤ osc c / ε + (h y - c (x, y)) / ε := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hε.le
    exact hdiv
  have hlog := Real.log_le_log hpos_x' hmono
  rw [Real.log_mul (Real.exp_pos _).ne' hpos_x.ne', Real.log_exp] at hlog
  simp only [sinkhornOpY]
  have hmul := mul_le_mul_of_nonneg_left hlog hε.le
  field_simp [hε.ne'] at hmul
  linarith

/-- Nonexpansiveness of `sinkhornOpY` in oscillation:
`osc (T_ρ^Y h - T_ρ^Y h') ≤ osc (h - h')`. -/
theorem osc_sinkhornOpY_sub_le [Nonempty X] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] {c : X × Y → ℝ} (hc : Continuous c)
    {ε : ℝ} (hε : 0 < ε) {h h' : Y → ℝ} (hm : Measurable h) (hm' : Measurable h')
    {B B' : ℝ} (hB : ∀ y, |h y| ≤ B) (hB' : ∀ y, |h' y| ≤ B') :
    osc (fun x ↦ sinkhornOpY c ε ρ h x - sinkhornOpY c ε ρ h' x) ≤ osc (fun y ↦ h y - h' y) := by
  have hd_bd : BddBelow (Set.range fun y ↦ h y - h' y) :=
    ⟨-(B + B'), by rintro _ ⟨y, rfl⟩; linarith [(abs_le.mp (hB y)).1, (abs_le.mp (hB' y)).2]⟩
  have hd_bu : BddAbove (Set.range fun y ↦ h y - h' y) :=
    ⟨B + B', by rintro _ ⟨y, rfl⟩; linarith [(abs_le.mp (hB y)).2, (abs_le.mp (hB' y)).1]⟩
  refine osc_le_of_sub_le fun x x' ↦ ?_
  have hint (z : X) {g : Y → ℝ} (hg : Measurable g) {Bg : ℝ} (hBg : ∀ y, |g y| ≤ Bg) :
      Integrable (fun y ↦ Real.exp ((g y - c (z, y)) / ε)) ρ :=
    integrable_exp_sub_div ρ hc hε hg hBg z
  set a := sInf (Set.range fun y ↦ h y - h' y)
  set b := sSup (Set.range fun y ↦ h y - h' y)
  have hbound (z : X) :
      -b ≤ sinkhornOpY c ε ρ h z - sinkhornOpY c ε ρ h' z ∧
        sinkhornOpY c ε ρ h z - sinkhornOpY c ε ρ h' z ≤ -a := by
    have hpos1 : 0 < ∫ y, Real.exp ((h y - c (z, y)) / ε) ∂ρ :=
      integral_exp_sub_div_pos ρ hc hε hm hB z
    have hpos2 : 0 < ∫ y, Real.exp ((h' y - c (z, y)) / ε) ∂ρ :=
      integral_exp_sub_div_pos ρ hc hε hm' hB' z
    have hlo : Real.exp (a / ε) * ∫ y, Real.exp ((h' y - c (z, y)) / ε) ∂ρ ≤
        ∫ y, Real.exp ((h y - c (z, y)) / ε) ∂ρ := by
      rw [← integral_const_mul]
      refine integral_mono ((hint z hm' hB').const_mul _) (hint z hm hB) fun y ↦ ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      have ha_le : a ≤ h y - h' y := csInf_le hd_bd (mem_range_self y)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hε.le
    have hhi : ∫ y, Real.exp ((h y - c (z, y)) / ε) ∂ρ ≤
        Real.exp (b / ε) * ∫ y, Real.exp ((h' y - c (z, y)) / ε) ∂ρ := by
      rw [← integral_const_mul]
      refine integral_mono (hint z hm hB) ((hint z hm' hB').const_mul _) fun y ↦ ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      have hle_b : h y - h' y ≤ b := le_csSup hd_bu (mem_range_self y)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hε.le
    have hlog1 := Real.log_le_log (by positivity) hlo
    have hlog2 := Real.log_le_log hpos1 hhi
    rw [Real.log_mul (Real.exp_pos _).ne' hpos2.ne', Real.log_exp] at hlog1 hlog2
    simp only [sinkhornOpY]
    have hm1 := mul_le_mul_of_nonneg_left hlog1 hε.le
    have hm2 := mul_le_mul_of_nonneg_left hlog2 hε.le
    field_simp [hε.ne'] at hm1 hm2
    constructor <;> linarith
  have : Nonempty Y := by
    obtain ⟨y₀, _⟩ := nonempty_of_measure_ne_zero (by simp : ρ univ ≠ 0)
    exact ⟨y₀⟩
  have hosc_eq : b - a = osc (fun y ↦ h y - h' y) := (osc_eq_sSup_sub_sInf hd_bd hd_bu).symm
  linarith [(hbound x).2, (hbound x').1]

private lemma tanh_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  exact div_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) zero_le_two)
    (by positivity)

private lemma birkhoff_cross_ratio_log_le {α β α' β' R l : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hα' : 0 ≤ α') (hβ' : 0 ≤ β')
    (hαβ : 0 < α + β) (hα'β' : 0 < α' + β')
    (hR : 1 ≤ R) (hl : 1 ≤ l) (hcross : α * β' ≤ l ^ 2 * (β * α')) :
    Real.log ((R * α + β) * (α' + β') / ((α + β) * (R * α' + β'))) ≤
      (l - 1) / (l + 1) * Real.log R := by
  let φ : ℝ → ℝ := fun t ↦
    Real.log (t * α + β) + Real.log (α' + β') - Real.log (α + β) -
      Real.log (t * α' + β') - (l - 1) / (l + 1) * Real.log t
  have hpos1 : ∀ t ∈ Set.Icc (1 : ℝ) R, 0 < t * α + β := fun t ht ↦ by nlinarith [ht.1]
  have hpos2 : ∀ t ∈ Set.Icc (1 : ℝ) R, 0 < t * α' + β' := fun t ht ↦ by nlinarith [ht.1]
  have hcont : ContinuousOn φ (Set.Icc 1 R) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ Real.log (t * α + β)) (Set.Icc 1 R) :=
      ContinuousOn.log ((continuous_id.mul continuous_const).add continuous_const).continuousOn
        fun t ht ↦ (hpos1 t ht).ne'
    have h2 : ContinuousOn (fun t : ℝ ↦ Real.log (t * α' + β')) (Set.Icc 1 R) :=
      ContinuousOn.log ((continuous_id.mul continuous_const).add continuous_const).continuousOn
        fun t ht ↦ (hpos2 t ht).ne'
    have h3 : ContinuousOn (fun t : ℝ ↦ (l - 1) / (l + 1) * Real.log t) (Set.Icc 1 R) :=
      continuousOn_const.mul (ContinuousOn.log continuousOn_id fun t ht ↦ by linarith [ht.1])
    exact (((h1.add continuousOn_const).sub continuousOn_const).sub h2).sub h3
  let φ' : ℝ → ℝ := fun t ↦
    α / (t * α + β) - α' / (t * α' + β') - (l - 1) / (l + 1) * t⁻¹
  have hderiv : ∀ t ∈ Set.Icc (1 : ℝ) R, HasDerivAt φ (φ' t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (x * α + β)) (α / (t * α + β)) t := by
      have hlin : HasDerivAt (fun x : ℝ ↦ x * α + β) α t := by
        simpa using ((hasDerivAt_id t).mul_const α).add_const β
      exact hlin.log (hpos1 t ht).ne'
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (x * α' + β')) (α' / (t * α' + β')) t := by
      have hlin : HasDerivAt (fun x : ℝ ↦ x * α' + β') α' t := by
        simpa using ((hasDerivAt_id t).mul_const α').add_const β'
      exact hlin.log (hpos2 t ht).ne'
    have hd3 : HasDerivAt (fun x : ℝ ↦ (l - 1) / (l + 1) * Real.log x)
        ((l - 1) / (l + 1) * t⁻¹) t :=
      (Real.hasDerivAt_log ht_pos.ne').const_mul ((l - 1) / (l + 1))
    exact (((hd1.add_const (Real.log (α' + β'))).sub_const (Real.log (α + β))).sub hd2).sub hd3
  have hnonpos : ∀ t ∈ Set.Icc (1 : ℝ) R, φ' t ≤ 0 := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hp1 : 0 < t * α + β := hpos1 t ht
    have hp2 : 0 < t * α' + β' := hpos2 t ht
    have hl_pos : 0 < l + 1 := by linarith
    have hdiff_eq : α / (t * α + β) - α' / (t * α' + β') =
        (α * β' - β * α') / ((t * α + β) * (t * α' + β')) := by
      rw [div_sub_div _ _ hp1.ne' hp2.ne']
      congr 1
      ring
    dsimp [φ']
    rw [hdiff_eq, sub_nonpos]
    rcases le_or_gt (α * β') (β * α') with hle | hlt
    · have h1 : (α * β' - β * α') / ((t * α + β) * (t * α' + β')) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (mul_pos hp1 hp2).le
      have h2 : 0 ≤ (l - 1) / (l + 1) * t⁻¹ :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hl) hl_pos.le) (inv_nonneg.mpr ht_pos.le)
      exact h1.trans h2
    · have hβα'_pos : 0 < β * α' := by
        by_contra hnot
        have h0 : β * α' = 0 := le_antisymm (not_lt.mp hnot) (mul_nonneg hβ hα')
        rw [h0, mul_zero] at hcross
        linarith [mul_nonneg hα hβ']
      set u : ℝ := t * α * β'
      set v : ℝ := t * β * α'
      have hαβ'_pos : 0 < α * β' := lt_of_le_of_lt (mul_nonneg hβ hα') hlt
      have hu_pos : 0 < u := by
        dsimp [u]
        rw [mul_assoc]
        exact mul_pos ht_pos hαβ'_pos
      have hv_pos : 0 < v := by
        dsimp [v]
        rw [mul_assoc]
        exact mul_pos ht_pos hβα'_pos
      have huv_le : u ≤ l ^ 2 * v := by
        dsimp [u, v]
        nlinarith [ht_pos]
      have hden_ge : (√u + √v) ^ 2 ≤ (t * α + β) * (t * α' + β') := by
        have hsqrt_prod : √u * √v ≤ (t ^ 2 * (α * α') + β * β') / 2 := by
          have hsq : 0 ≤ (t * √(α * α') - √(β * β')) ^ 2 := sq_nonneg _
          have h1 : (t * √(α * α')) ^ 2 = t ^ 2 * (α * α') := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hα hα')]
          have h2 : √(β * β') ^ 2 = β * β' := Real.sq_sqrt (mul_nonneg hβ hβ')
          have h3 : √u * √v = t * √(α * α') * √(β * β') := by
            rw [← Real.sqrt_mul hu_pos.le, mul_assoc t (√(α * α')) (√(β * β')),
              ← Real.sqrt_mul (mul_nonneg hα hα'), ← Real.sqrt_sq ht_pos.le,
              ← Real.sqrt_mul (sq_nonneg t)]
            congr 1
            dsimp [u, v]
            ring
          linarith
        have hsq_u : √u ^ 2 = u := Real.sq_sqrt hu_pos.le
        have hsq_v : √v ^ 2 = v := Real.sq_sqrt hv_pos.le
        have hexp : (t * α + β) * (t * α' + β') =
            t ^ 2 * (α * α') + β * β' + u + v := by
          dsimp [u, v]; ring
        nlinarith
      have hsqrt_uv_pos : 0 < √u + √v := by positivity
      have hratio1 : (u - v) / ((t * α + β) * (t * α' + β')) ≤ (√u - √v) / (√u + √v) := by
        have huv_nn : 0 ≤ u - v := by dsimp [u, v]; nlinarith [ht_pos]
        calc (u - v) / ((t * α + β) * (t * α' + β'))
            ≤ (u - v) / (√u + √v) ^ 2 :=
              div_le_div_of_nonneg_left huv_nn (sq_pos_of_pos hsqrt_uv_pos) hden_ge
          _ = (√u - √v) / (√u + √v) := by
              have hdiff : u - v = (√u - √v) * (√u + √v) := by
                rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt hu_pos.le, Real.sq_sqrt hv_pos.le]
              rw [hdiff, sq]
              field_simp [hsqrt_uv_pos.ne']
      have hratio2 : (√u - √v) / (√u + √v) ≤ (l - 1) / (l + 1) := by
        rw [div_le_div_iff₀ hsqrt_uv_pos hl_pos]
        have hsqrt_le : √u ≤ l * √v := by
          have h := Real.sqrt_le_sqrt huv_le
          rwa [Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq (by linarith)] at h
        nlinarith
      calc (α * β' - β * α') / ((t * α + β) * (t * α' + β'))
          = t⁻¹ * ((u - v) / ((t * α + β) * (t * α' + β'))) := by
            dsimp [u, v]; field_simp [ht_pos.ne']
        _ ≤ t⁻¹ * ((l - 1) / (l + 1)) :=
            mul_le_mul_of_nonneg_left (hratio1.trans hratio2) (inv_nonneg.mpr ht_pos.le)
        _ = (l - 1) / (l + 1) * t⁻¹ := by ring
  have hanti : AntitoneOn φ (Set.Icc 1 R) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 1 R) hcont
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hnonpos t (interior_subset ht))
  have hφ_le : φ R ≤ φ 1 := hanti ⟨le_rfl, hR⟩ ⟨hR, le_rfl⟩ hR
  have hφ1 : φ 1 = 0 := by
    dsimp [φ]
    simp only [one_mul, Real.log_one, mul_zero, sub_zero]
    ring
  have hφR : φ R =
      Real.log ((R * α + β) * (α' + β') / ((α + β) * (R * α' + β'))) -
        (l - 1) / (l + 1) * Real.log R := by
    have hpR1 : 0 < R * α + β := hpos1 R ⟨hR, le_rfl⟩
    have hpR2 : 0 < R * α' + β' := hpos2 R ⟨hR, le_rfl⟩
    dsimp [φ]
    rw [Real.log_div (mul_pos hpR1 hα'β').ne' (mul_pos hαβ hpR2).ne',
      Real.log_mul hpR1.ne' hα'β'.ne', Real.log_mul hαβ.ne' hpR2.ne']
    ring
  linarith

/-- Strict Birkhoff–Hopf contraction for `sinkhornOpY`:
`osc (T_ρ^Y h - T_ρ^Y h') ≤ tanh (osc c / (2 * ε)) * osc (h - h')`. -/
theorem osc_sinkhornOpY_sub_le_tanh [Nonempty X] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] {c : X × Y → ℝ} (hc : Continuous c)
    {ε : ℝ} (hε : 0 < ε) {h h' : Y → ℝ} (hm : Measurable h) (hm' : Measurable h')
    {B B' : ℝ} (hB : ∀ y, |h y| ≤ B) (hB' : ∀ y, |h' y| ≤ B') :
    osc (fun x ↦ sinkhornOpY c ε ρ h x - sinkhornOpY c ε ρ h' x) ≤
      Real.tanh (osc c / (2 * ε)) * osc (fun y ↦ h y - h' y) := by
  have hCc : 0 ≤ osc c := ProbabilityTheory.osc_nonneg c
  have hd_bd : BddBelow (Set.range fun y ↦ h y - h' y) :=
    ⟨-(B + B'), by rintro _ ⟨y, rfl⟩; linarith [(abs_le.mp (hB y)).1, (abs_le.mp (hB' y)).2]⟩
  have hd_bu : BddAbove (Set.range fun y ↦ h y - h' y) :=
    ⟨B + B', by rintro _ ⟨y, rfl⟩; linarith [(abs_le.mp (hB y)).2, (abs_le.mp (hB' y)).1]⟩
  set ω := osc (fun y ↦ h y - h' y)
  have hω : 0 ≤ ω := ProbabilityTheory.osc_nonneg _
  rcases hω.eq_or_lt with hω0 | hω_pos
  · have hle := osc_sinkhornOpY_sub_le ρ hc hε hm hm' hB hB'
    rw [← hω0, mul_zero]
    linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z : X × Y, |c z| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image (continuous_norm.comp hc).continuousOn
    exact ⟨max M 0, fun z ↦ (hM ⟨z, mem_univ z, rfl⟩).trans (le_max_left M 0)⟩
  refine osc_le_of_sub_le fun x x' ↦ ?_
  set m := sInf (Set.range fun y ↦ h y - h' y)
  set R := Real.exp (ω / ε)
  set l := Real.exp (osc c / ε)
  have hR_gt : 1 < R := Real.one_lt_exp_iff.mpr (div_pos hω_pos hε)
  have hl_ge : 1 ≤ l := Real.one_le_exp (div_nonneg hCc hε.le)
  have hR_sub_pos : 0 < R - 1 := sub_pos.mpr hR_gt
  let v : Y → ℝ := fun y ↦ Real.exp (h' y / ε)
  let u : Y → ℝ := fun y ↦ Real.exp ((h y - m) / ε)
  let θ : Y → ℝ := fun y ↦ (Real.exp ((h y - h' y - m) / ε) - 1) / (R - 1)
  have hθ_range : ∀ y : Y, 0 ≤ θ y ∧ θ y ≤ 1 := fun y ↦ by
    have h1 : 0 ≤ h y - h' y - m := sub_nonneg.mpr (csInf_le hd_bd (mem_range_self y))
    have h2 : h y - h' y - m ≤ ω := by
      have hsup : h y - h' y ≤ sSup (Set.range fun y ↦ h y - h' y) :=
        le_csSup hd_bu (mem_range_self y)
      dsimp [ω, m]
      rw [osc_eq_sSup_sub_sInf hd_bd hd_bu]
      linarith
    refine ⟨div_nonneg (sub_nonneg.mpr (Real.one_le_exp (div_nonneg h1 hε.le))) hR_sub_pos.le,
      (div_le_one hR_sub_pos).mpr ?_⟩
    exact sub_le_sub_right (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right h2 hε.le)) 1
  have hu_decomp : ∀ y : Y, u y = R * (θ y * v y) + (1 - θ y) * v y := fun y ↦ by
    dsimp [θ, u, v]
    have hdiv : (R * ((Real.exp ((h y - h' y - m) / ε) - 1) / (R - 1) * Real.exp (h' y / ε)) +
        (1 - (Real.exp ((h y - h' y - m) / ε) - 1) / (R - 1)) * Real.exp (h' y / ε)) =
        Real.exp ((h y - h' y - m) / ε) * Real.exp (h' y / ε) := by
      field_simp [hR_sub_pos.ne']
      ring
    rw [hdiv, ← Real.exp_add]
    congr 1
    ring
  have hv_decomp : ∀ y : Y, v y = θ y * v y + (1 - θ y) * v y := fun y ↦ by ring
  let K : X → Y → ℝ := fun z y ↦ Real.exp (-c (z, y) / ε)
  have hint_Kuv (z : X) (w : Y → ℝ) (hwm : Measurable w) {Bw : ℝ} (hBw : ∀ y, |w y| ≤ Bw) :
      Integrable (fun y ↦ K z y * w y) ρ := by
    refine Integrable.of_bound ?_ (Real.exp (M / ε) * Bw) (ae_of_all _ fun y ↦ ?_)
    · exact (((hc.comp (continuous_const.prodMk continuous_id)).measurable.neg.div_const
        ε).exp.mul hwm).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (by linarith [(abs_le.mp (hM (z, y))).1]) hε.le)) (hBw y) (abs_nonneg _)
        (Real.exp_pos _).le
  have hθ_meas : Measurable θ :=
    ((((hm.sub hm').sub_const m).div_const ε).exp.sub_const 1).div_const (R - 1)
  have hv_meas : Measurable v := (hm'.div_const ε).exp
  have hv_bdd : ∀ y, |v y| ≤ Real.exp (B' / ε) := fun y ↦ by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact div_le_div_of_nonneg_right (abs_le.mp (hB' y)).2 hε.le
  set α := ∫ y, K x' y * (θ y * v y) ∂ρ
  set β := ∫ y, K x' y * ((1 - θ y) * v y) ∂ρ
  set α' := ∫ y, K x y * (θ y * v y) ∂ρ
  set β' := ∫ y, K x y * ((1 - θ y) * v y) ∂ρ
  have hα_nn : 0 ≤ α := integral_nonneg fun y ↦ mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (hθ_range y).1 (Real.exp_pos _).le)
  have hβ_nn : 0 ≤ β := integral_nonneg fun y ↦ mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (sub_nonneg.mpr (hθ_range y).2) (Real.exp_pos _).le)
  have hα'_nn : 0 ≤ α' := integral_nonneg fun y ↦ mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (hθ_range y).1 (Real.exp_pos _).le)
  have hβ'_nn : 0 ≤ β' := integral_nonneg fun y ↦ mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (sub_nonneg.mpr (hθ_range y).2) (Real.exp_pos _).le)
  have hint_a (z : X) : Integrable (fun y ↦ K z y * (θ y * v y)) ρ :=
    hint_Kuv z _ (hθ_meas.mul hv_meas) fun y ↦ by
      rw [abs_mul, abs_of_nonneg (hθ_range y).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hθ_range y).2).trans (hv_bdd y)
  have hint_b (z : X) : Integrable (fun y ↦ K z y * ((1 - θ y) * v y)) ρ :=
    hint_Kuv z _ ((measurable_const.sub hθ_meas).mul hv_meas) fun y ↦ by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hθ_range y).2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hθ_range y).1])).trans (hv_bdd y)
  have hcross : α * β' ≤ l ^ 2 * (β * α') := by
    have hprod1 : α * β' = ∫ p : Y × Y,
        K x' p.1 * (θ p.1 * v p.1) * (K x p.2 * ((1 - θ p.2) * v p.2)) ∂ρ.prod ρ :=
      (integral_prod_mul (fun y ↦ K x' y * (θ y * v y))
        (fun y ↦ K x y * ((1 - θ y) * v y))).symm
    have hprod2 : β * α' = ∫ p : Y × Y,
        K x p.1 * (θ p.1 * v p.1) * (K x' p.2 * ((1 - θ p.2) * v p.2)) ∂ρ.prod ρ := by
      rw [mul_comm]
      exact (integral_prod_mul (fun y ↦ K x y * (θ y * v y))
        (fun y ↦ K x' y * ((1 - θ y) * v y))).symm
    rw [hprod1, hprod2, ← integral_const_mul]
    refine integral_mono ((hint_a x').mul_prod (hint_b x))
      (((hint_a x).mul_prod (hint_b x')).const_mul _) fun p ↦ ?_
    have hrect : c (x, p.1) + c (x', p.2) - c (x', p.1) - c (x, p.2) ≤ 2 * osc c := by
      linarith [sub_le_osc (isCompact_range hc).bddBelow (isCompact_range hc).bddAbove
          (x, p.1) (x', p.1),
        sub_le_osc (isCompact_range hc).bddBelow (isCompact_range hc).bddAbove
          (x', p.2) (x, p.2)]
    have hK_ineq : K x' p.1 * K x p.2 ≤ l ^ 2 * (K x p.1 * K x' p.2) := by
      dsimp [K, l]
      rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have h1 : (-c (x', p.1) + -c (x, p.2)) / ε ≤
          (2 * osc c + (-c (x, p.1) + -c (x', p.2))) / ε :=
        div_le_div_of_nonneg_right (by linarith) hε.le
      linarith [add_div (-c (x', p.1)) (-c (x, p.2)) ε,
        add_div (-c (x, p.1)) (-c (x', p.2)) ε,
        add_div (2 * osc c) (-c (x, p.1) + -c (x', p.2)) ε,
        mul_div_assoc (2 : ℝ) (osc c) ε]
    have hrest_nn : 0 ≤ θ p.1 * v p.1 * ((1 - θ p.2) * v p.2) :=
      mul_nonneg (mul_nonneg (hθ_range p.1).1 (Real.exp_pos _).le)
        (mul_nonneg (sub_nonneg.mpr (hθ_range p.2).2) (Real.exp_pos _).le)
    calc K x' p.1 * (θ p.1 * v p.1) * (K x p.2 * ((1 - θ p.2) * v p.2))
        = (K x' p.1 * K x p.2) * (θ p.1 * v p.1 * ((1 - θ p.2) * v p.2)) := by ring
      _ ≤ (l ^ 2 * (K x p.1 * K x' p.2)) * (θ p.1 * v p.1 * ((1 - θ p.2) * v p.2)) :=
          mul_le_mul_of_nonneg_right hK_ineq hrest_nn
      _ = l ^ 2 * (K x p.1 * (θ p.1 * v p.1) * (K x' p.2 * ((1 - θ p.2) * v p.2))) := by ring
  have hKu (z : X) : ∫ y, Real.exp ((h y - c (z, y)) / ε) ∂ρ =
      Real.exp (m / ε) * ∫ y, K z y * u y ∂ρ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp [K, u]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hKv (z : X) : ∫ y, Real.exp ((h' y - c (z, y)) / ε) ∂ρ =
      ∫ y, K z y * v y ∂ρ := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp [K, v]
    rw [← Real.exp_add]
    congr 1
    ring
  have hKu_x' : ∫ y, K x' y * u y ∂ρ = R * α + β := by
    have hcongr : (fun y ↦ K x' y * u y) =
        fun y ↦ R * (K x' y * (θ y * v y)) + K x' y * ((1 - θ y) * v y) := by
      ext y; rw [hu_decomp y]; ring
    rw [hcongr, integral_add ((hint_a x').const_mul R) (hint_b x'), integral_const_mul]
  have hKv_x' : ∫ y, K x' y * v y ∂ρ = α + β := by
    have hcongr : (fun y ↦ K x' y * v y) =
        fun y ↦ K x' y * (θ y * v y) + K x' y * ((1 - θ y) * v y) := by
      ext y; rw [hv_decomp y]; ring
    rw [hcongr, integral_add (hint_a x') (hint_b x')]
  have hKu_x : ∫ y, K x y * u y ∂ρ = R * α' + β' := by
    have hcongr : (fun y ↦ K x y * u y) =
        fun y ↦ R * (K x y * (θ y * v y)) + K x y * ((1 - θ y) * v y) := by
      ext y; rw [hu_decomp y]; ring
    rw [hcongr, integral_add ((hint_a x).const_mul R) (hint_b x), integral_const_mul]
  have hKv_x : ∫ y, K x y * v y ∂ρ = α' + β' := by
    have hcongr : (fun y ↦ K x y * v y) =
        fun y ↦ K x y * (θ y * v y) + K x y * ((1 - θ y) * v y) := by
      ext y; rw [hv_decomp y]; ring
    rw [hcongr, integral_add (hint_a x) (hint_b x)]
  have hpos_ux : 0 < ∫ y, Real.exp ((h y - c (x, y)) / ε) ∂ρ :=
    integral_exp_sub_div_pos ρ hc hε hm hB x
  have hpos_vx : 0 < ∫ y, Real.exp ((h' y - c (x, y)) / ε) ∂ρ :=
    integral_exp_sub_div_pos ρ hc hε hm' hB' x
  have hpos_ux' : 0 < ∫ y, Real.exp ((h y - c (x', y)) / ε) ∂ρ :=
    integral_exp_sub_div_pos ρ hc hε hm hB x'
  have hpos_vx' : 0 < ∫ y, Real.exp ((h' y - c (x', y)) / ε) ∂ρ :=
    integral_exp_sub_div_pos ρ hc hε hm' hB' x'
  have hpos_Kux : 0 < R * α' + β' := by
    rw [← hKu_x]
    exact pos_of_mul_pos_right (hKu x ▸ hpos_ux) (Real.exp_pos _).le
  have hpos_Kvx : 0 < α' + β' := by
    rw [← hKv_x, ← hKv x]
    exact hpos_vx
  have hpos_Kux' : 0 < R * α + β := by
    rw [← hKu_x']
    exact pos_of_mul_pos_right (hKu x' ▸ hpos_ux') (Real.exp_pos _).le
  have hpos_Kvx' : 0 < α + β := by
    rw [← hKv_x', ← hKv x']
    exact hpos_vx'
  have h2d := birkhoff_cross_ratio_log_le hα_nn hβ_nn hα'_nn hβ'_nn hpos_Kvx' hpos_Kvx
    hR_gt.le hl_ge hcross
  have hlog_eq :
      Real.log ((R * α + β) * (α' + β') / ((α + β) * (R * α' + β'))) =
        (Real.log (∫ y, Real.exp ((h' y - c (x, y)) / ε) ∂ρ) -
          Real.log (∫ y, Real.exp ((h y - c (x, y)) / ε) ∂ρ)) -
        (Real.log (∫ y, Real.exp ((h' y - c (x', y)) / ε) ∂ρ) -
          Real.log (∫ y, Real.exp ((h y - c (x', y)) / ε) ∂ρ)) := by
    rw [hKu x, hKv x, hKu x', hKv x', hKu_x, hKv_x, hKu_x', hKv_x',
      Real.log_mul (Real.exp_pos _).ne' hpos_Kux.ne',
      Real.log_mul (Real.exp_pos _).ne' hpos_Kux'.ne',
      Real.log_div (mul_pos hpos_Kux' hpos_Kvx).ne' (mul_pos hpos_Kvx' hpos_Kux).ne',
      Real.log_mul hpos_Kux'.ne' hpos_Kvx.ne',
      Real.log_mul hpos_Kvx'.ne' hpos_Kux.ne']
    ring
  have hslope : (l - 1) / (l + 1) = Real.tanh (osc c / (2 * ε)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp : l = Real.exp (osc c / (2 * ε)) * Real.exp (osc c / (2 * ε)) := by
      dsimp [l]; rw [← Real.exp_add]; congr 1; ring
    have hinv : Real.exp (-(osc c / (2 * ε))) = (Real.exp (osc c / (2 * ε)))⁻¹ :=
      Real.exp_neg _
    rw [hexp, hinv]
    have hp : 0 < Real.exp (osc c / (2 * ε)) := Real.exp_pos _
    field_simp [hp.ne']
  rw [hlog_eq, hslope] at h2d
  have hR_log : Real.log R = ω / ε := Real.log_exp _
  rw [hR_log] at h2d
  simp only [sinkhornOpY]
  have hbd_eq :
      -ε * Real.log (∫ y, Real.exp ((h y - c (x, y)) / ε) ∂ρ) -
          -ε * Real.log (∫ y, Real.exp ((h' y - c (x, y)) / ε) ∂ρ) -
        (-ε * Real.log (∫ y, Real.exp ((h y - c (x', y)) / ε) ∂ρ) -
          -ε * Real.log (∫ y, Real.exp ((h' y - c (x', y)) / ε) ∂ρ)) =
        ε * ((Real.log (∫ y, Real.exp ((h' y - c (x, y)) / ε) ∂ρ) -
            Real.log (∫ y, Real.exp ((h y - c (x, y)) / ε) ∂ρ)) -
          (Real.log (∫ y, Real.exp ((h' y - c (x', y)) / ε) ∂ρ) -
            Real.log (∫ y, Real.exp ((h y - c (x', y)) / ε) ∂ρ))) := by
    ring
  rw [hbd_eq]
  calc ε * ((Real.log (∫ y, Real.exp ((h' y - c (x, y)) / ε) ∂ρ) -
        Real.log (∫ y, Real.exp ((h y - c (x, y)) / ε) ∂ρ)) -
      (Real.log (∫ y, Real.exp ((h' y - c (x', y)) / ε) ∂ρ) -
        Real.log (∫ y, Real.exp ((h y - c (x', y)) / ε) ∂ρ)))
      ≤ ε * (Real.tanh (osc c / (2 * ε)) * (ω / ε)) := mul_le_mul_of_nonneg_left h2d hε.le
    _ = Real.tanh (osc c / (2 * ε)) * ω := by field_simp [hε.ne']

/-- For any probability measure `σ` on `X` and bounded measurable `u : X → ℝ`,
`osc (T_σ^X u) ≤ osc c`. -/
theorem osc_sinkhornOpX_le [Nonempty Y] [MeasurableSpace X] [BorelSpace X]
    (σ : Measure X) [IsProbabilityMeasure σ] {c : X × Y → ℝ} (hc : Continuous c)
    {ε : ℝ} (hε : 0 < ε) {u : X → ℝ} (hm : Measurable u) {B : ℝ} (hB : ∀ x, |u x| ≤ B) :
    osc (sinkhornOpX c ε σ u) ≤ osc c := by
  rw [← osc_comp_swap c]
  exact osc_sinkhornOpY_le σ (hc.comp continuous_swap) hε hm hB

/-- Nonexpansiveness of `sinkhornOpX` in oscillation:
`osc (T_σ^X u - T_σ^X u') ≤ osc (u - u')`. -/
theorem osc_sinkhornOpX_sub_le [Nonempty Y] [MeasurableSpace X] [BorelSpace X]
    (σ : Measure X) [IsProbabilityMeasure σ] {c : X × Y → ℝ} (hc : Continuous c)
    {ε : ℝ} (hε : 0 < ε) {u u' : X → ℝ} (hm : Measurable u) (hm' : Measurable u')
    {B B' : ℝ} (hB : ∀ x, |u x| ≤ B) (hB' : ∀ x, |u' x| ≤ B') :
    osc (fun y ↦ sinkhornOpX c ε σ u y - sinkhornOpX c ε σ u' y) ≤ osc (fun x ↦ u x - u' x) :=
  osc_sinkhornOpY_sub_le σ (hc.comp continuous_swap) hε hm hm' hB hB'

/-- Strict Birkhoff–Hopf contraction for `sinkhornOpX`:
`osc (T_σ^X u - T_σ^X u') ≤ tanh (osc c / (2 * ε)) * osc (u - u')`. -/
theorem osc_sinkhornOpX_sub_le_tanh [Nonempty X] [Nonempty Y] [MeasurableSpace X] [BorelSpace X]
    (σ : Measure X) [IsProbabilityMeasure σ] {c : X × Y → ℝ} (hc : Continuous c)
    {ε : ℝ} (hε : 0 < ε) {u u' : X → ℝ} (hm : Measurable u) (hm' : Measurable u')
    {B B' : ℝ} (hB : ∀ x, |u x| ≤ B) (hB' : ∀ x, |u' x| ≤ B') :
    osc (fun y ↦ sinkhornOpX c ε σ u y - sinkhornOpX c ε σ u' y) ≤
      Real.tanh (osc c / (2 * ε)) * osc (fun x ↦ u x - u' x) := by
  rw [← osc_comp_swap c]
  exact osc_sinkhornOpY_sub_le_tanh σ (hc.comp continuous_swap) hε hm hm' hB hB'

private lemma ae_lintegral_row_eq_one_of_isCoupling_withDensity
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X × Y → ℝ≥0∞} (hf : Measurable f)
    (hσ : TauCeti.IsCoupling ((μ.prod ν).withDensity f) μ ν) :
    ∀ᵐ x ∂μ, ∫⁻ y, f (x, y) ∂ν = 1 := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    hf.lintegral_prod_right' measurable_const fun s hs _ ↦ ?_
  calc ∫⁻ x in s, ∫⁻ y, f (x, y) ∂ν ∂μ
      = ∫⁻ z in s ×ˢ univ, f z ∂(μ.prod ν) := by
        rw [setLIntegral_prod _ hf.aemeasurable.restrict]
        simp_rw [Measure.restrict_univ]
    _ = ((μ.prod ν).withDensity f) (s ×ˢ univ) :=
        (withDensity_apply f (hs.prod MeasurableSet.univ)).symm
    _ = μ s := hσ.measure_prod_univ hs
    _ = ∫⁻ _ in s, 1 ∂μ := by simp

private lemma ae_lintegral_col_eq_one_of_isCoupling_withDensity
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X × Y → ℝ≥0∞} (hf : Measurable f)
    (hσ : TauCeti.IsCoupling ((μ.prod ν).withDensity f) μ ν) :
    ∀ᵐ y ∂ν, ∫⁻ x, f (x, y) ∂μ = 1 := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    hf.lintegral_prod_left' measurable_const fun t ht _ ↦ ?_
  calc ∫⁻ y in t, ∫⁻ x, f (x, y) ∂μ ∂ν
      = ∫⁻ z in univ ×ˢ t, f z ∂(μ.prod ν) := by
        rw [setLIntegral_prod_symm _ hf.aemeasurable.restrict]
        simp_rw [Measure.restrict_univ]
    _ = ((μ.prod ν).withDensity f) (univ ×ˢ t) :=
        (withDensity_apply f (MeasurableSet.univ.prod ht)).symm
    _ = ν t := hσ.measure_univ_prod ht
    _ = ∫⁻ _ in t, 1 ∂ν := by simp

/-- **Existence of continuous Schrödinger potentials**: for compact spaces `X, Y` (with `Y`
second-countable), probability measures `μ, ν`, continuous cost `c`, and `ε > 0`, there exist
continuous potentials `f : C(X, ℝ)` and `g : C(Y, ℝ)` solving the Schrödinger system everywhere. -/
theorem exists_isSchrodingerPair [SecondCountableTopology Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : C(X, ℝ)) (g : C(Y, ℝ)), IsSchrodingerPair c ε μ ν f g := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z : X × Y, |c z| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image (continuous_norm.comp hc).continuousOn
    exact ⟨max M 0, fun z ↦ (hM ⟨z, mem_univ z, rfl⟩).trans (le_max_left M 0)⟩
  obtain ⟨φ, ψ, C, hφm, hψm, hφC, hψC, hσ⟩ := TauCeti.exists_isCoupling_withDensity_exp_add
    (μ := μ) (ν := ν) (g := fun z ↦ -c z / ε) (M := M / ε) (by simp)
    (hc.measurable.neg.div_const ε) fun z ↦ by
      rw [abs_div, abs_neg, abs_of_pos hε]
      exact div_le_div_of_nonneg_right (hM z) hε.le
  let g₀ : Y → ℝ := fun y ↦ ε * ψ y
  have hg₀m : Measurable g₀ := hψm.const_mul ε
  have hg₀B : ∀ y, |g₀ y| ≤ ε * C := fun y ↦ by
    dsimp [g₀]; rw [abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (hψC y) hε.le
  let f : C(X, ℝ) := ⟨sinkhornOpY c ε ν g₀, continuous_sinkhornOpY ν hc hε hg₀m hg₀B⟩
  have hfB : ∃ Bf : ℝ, ∀ x, |f x| ≤ Bf := by
    obtain ⟨Bf, hBf⟩ :=
      isCompact_univ.bddAbove_image (continuous_norm.comp f.continuous).continuousOn
    exact ⟨max Bf 0, fun x ↦ (hBf ⟨x, mem_univ x, rfl⟩).trans (le_max_left Bf 0)⟩
  obtain ⟨Bf, hBf⟩ := hfB
  let g : C(Y, ℝ) :=
    ⟨sinkhornOpX c ε μ f, continuous_sinkhornOpX μ hc hε f.continuous.measurable hBf⟩
  have hdens_meas :
      Measurable fun z : X × Y ↦ ENNReal.ofReal (Real.exp (φ z.1 + ψ z.2 + -c z / ε)) := by
    fun_prop
  -- Compare `f` with `ε * φ` μ-a.e. and `g` with `g₀` ν-a.e.
  have hf_ae : ∀ᵐ x ∂μ, f x = ε * φ x := by
    have hrow := ae_lintegral_row_eq_one_of_isCoupling_withDensity hdens_meas hσ
    filter_upwards [hrow] with x hx
    have hint : Integrable (fun y ↦ Real.exp (φ x + ψ y + -c (x, y) / ε)) ν := by
      refine Integrable.of_bound ?_ (Real.exp (C + C + M / ε)) (ae_of_all _ fun y ↦ ?_)
      · exact ((measurable_const.add hψm).add ((hc.comp (continuous_const.prodMk
          continuous_id)).measurable.neg.div_const ε)).exp.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        have hM' : -c (x, y) / ε ≤ M / ε :=
          div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hM (x, y))).1]) hε.le
        linarith [(abs_le.mp (hφC x)).2, (abs_le.mp (hψC y)).2]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      ← ENNReal.ofReal_one, ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦
        (Real.exp_pos _).le) zero_le_one] at hx
    have hsplit : (fun y ↦ Real.exp (φ x + ψ y + -c (x, y) / ε)) =
        fun y ↦ Real.exp (φ x) * Real.exp ((g₀ y - c (x, y)) / ε) := by
      ext y; dsimp [g₀]; rw [← Real.exp_add]; congr 1; field_simp [hε.ne']; ring
    rw [hsplit, integral_const_mul] at hx
    have hpos_int : 0 < ∫ y, Real.exp ((g₀ y - c (x, y)) / ε) ∂ν :=
      integral_exp_sub_div_pos ν hc hε hg₀m hg₀B x
    have hlog := congrArg Real.log hx
    rw [Real.log_mul (Real.exp_pos _).ne' hpos_int.ne', Real.log_exp, Real.log_one] at hlog
    have hlog_eq : Real.log (∫ y, Real.exp ((g₀ y - c (x, y)) / ε) ∂ν) = -φ x :=
      eq_neg_of_add_eq_zero_right hlog
    change sinkhornOpY c ε ν g₀ x = ε * φ x
    simp only [sinkhornOpY]
    rw [hlog_eq]
    ring
  have hcol := ae_lintegral_col_eq_one_of_isCoupling_withDensity hdens_meas hσ
  have hg_ae : ∀ᵐ y ∂ν, g y = g₀ y := by
    filter_upwards [hcol] with y hy
    have hcongr : ∫ x, Real.exp ((f x - c (x, y)) / ε) ∂μ =
        ∫ x, Real.exp ((ε * φ x - c (x, y)) / ε) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hf_ae] with x hx
      rw [hx]
    have hint : Integrable (fun x ↦ Real.exp (φ x + ψ y + -c (x, y) / ε)) μ := by
      refine Integrable.of_bound ?_ (Real.exp (C + C + M / ε)) (ae_of_all _ fun x ↦ ?_)
      · exact ((hφm.add measurable_const).add ((hc.comp (continuous_id.prodMk
          continuous_const)).measurable.neg.div_const ε)).exp.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        have hM' : -c (x, y) / ε ≤ M / ε :=
          div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hM (x, y))).1]) hε.le
        linarith [(abs_le.mp (hφC x)).2, (abs_le.mp (hψC y)).2]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      ← ENNReal.ofReal_one, ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦
        (Real.exp_pos _).le) zero_le_one] at hy
    have hsplit : (fun x ↦ Real.exp (φ x + ψ y + -c (x, y) / ε)) =
        fun x ↦ Real.exp (ψ y) * Real.exp ((ε * φ x - c (x, y)) / ε) := by
      ext x; rw [← Real.exp_add]; congr 1; field_simp [hε.ne']; ring
    rw [hsplit, integral_const_mul] at hy
    have hpos_int : 0 < ∫ x, Real.exp ((ε * φ x - c (x, y)) / ε) ∂μ := by
      rw [← hcongr]
      exact integral_exp_sub_div_pos μ (hc.comp continuous_swap) hε f.continuous.measurable hBf y
    have hlog := congrArg Real.log hy
    rw [Real.log_mul (Real.exp_pos _).ne' hpos_int.ne', Real.log_exp, Real.log_one] at hlog
    have hlog_eq : Real.log (∫ x, Real.exp ((ε * φ x - c (x, y)) / ε) ∂μ) = -ψ y :=
      eq_neg_of_add_eq_zero_right hlog
    change sinkhornOpX c ε μ f y = g₀ y
    simp only [sinkhornOpX, hcongr]
    dsimp [g₀]
    rw [hlog_eq]
    ring
  refine ⟨f, g, fun x ↦ ?_, fun _ ↦ rfl⟩
  change sinkhornOpY c ε ν g₀ x = sinkhornOpY c ε ν g x
  simp only [sinkhornOpY]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [hg_ae] with y hy
  rw [hy]

/-- **Uniqueness of Schrödinger potentials up to additive constants**: any two solutions
`(f₁, g₁)` and `(f₂, g₂)` of `IsSchrodingerPair c ε μ ν` satisfy `[f₁] = [f₂]` and `[g₁] = [g₂]`. -/
theorem unique_isSchrodingerPair [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} (hc : Continuous c) {ε : ℝ} (hε : 0 < ε)
    {f₁ f₂ : C(X, ℝ)} {g₁ g₂ : C(Y, ℝ)}
    (h₁ : IsSchrodingerPair c ε μ ν f₁ g₁) (h₂ : IsSchrodingerPair c ε μ ν f₂ g₂) :
    Submodule.Quotient.mk (p := constSubmodule X) f₁ =
      Submodule.Quotient.mk (p := constSubmodule X) f₂ ∧
    Submodule.Quotient.mk (p := constSubmodule Y) g₁ =
      Submodule.Quotient.mk (p := constSubmodule Y) g₂ := by
  obtain ⟨x₀, _⟩ := nonempty_of_measure_ne_zero (by simp : μ univ ≠ 0)
  obtain ⟨y₀, _⟩ := nonempty_of_measure_ne_zero (by simp : ν univ ≠ 0)
  have : Nonempty X := ⟨x₀⟩
  have : Nonempty Y := ⟨y₀⟩
  obtain ⟨Bf₁, hBf₁⟩ :=
    isCompact_univ.bddAbove_image (continuous_norm.comp f₁.continuous).continuousOn
  obtain ⟨Bf₂, hBf₂⟩ :=
    isCompact_univ.bddAbove_image (continuous_norm.comp f₂.continuous).continuousOn
  obtain ⟨Bg₁, hBg₁⟩ :=
    isCompact_univ.bddAbove_image (continuous_norm.comp g₁.continuous).continuousOn
  obtain ⟨Bg₂, hBg₂⟩ :=
    isCompact_univ.bddAbove_image (continuous_norm.comp g₂.continuous).continuousOn
  have hf₁B : ∀ x, |f₁ x| ≤ max Bf₁ 0 := fun x ↦
    (hBf₁ ⟨x, mem_univ x, rfl⟩).trans (le_max_left Bf₁ 0)
  have hf₂B : ∀ x, |f₂ x| ≤ max Bf₂ 0 := fun x ↦
    (hBf₂ ⟨x, mem_univ x, rfl⟩).trans (le_max_left Bf₂ 0)
  have hg₁B : ∀ y, |g₁ y| ≤ max Bg₁ 0 := fun y ↦
    (hBg₁ ⟨y, mem_univ y, rfl⟩).trans (le_max_left Bg₁ 0)
  have hg₂B : ∀ y, |g₂ y| ≤ max Bg₂ 0 := fun y ↦
    (hBg₂ ⟨y, mem_univ y, rfl⟩).trans (le_max_left Bg₂ 0)
  have h1 : osc (fun x ↦ f₁ x - f₂ x) ≤
      Real.tanh (osc c / (2 * ε)) * osc (fun y ↦ g₁ y - g₂ y) := by
    have heq : (fun x ↦ f₁ x - f₂ x) =
        fun x ↦ sinkhornOpY c ε ν g₁ x - sinkhornOpY c ε ν g₂ x := funext fun x ↦ by
      rw [h₁.1 x, h₂.1 x]
    rw [heq]
    exact osc_sinkhornOpY_sub_le_tanh ν hc hε g₁.continuous.measurable g₂.continuous.measurable
      hg₁B hg₂B
  have h2 : osc (fun y ↦ g₁ y - g₂ y) ≤
      Real.tanh (osc c / (2 * ε)) * osc (fun x ↦ f₁ x - f₂ x) := by
    have heq : (fun y ↦ g₁ y - g₂ y) =
        fun y ↦ sinkhornOpX c ε μ f₁ y - sinkhornOpX c ε μ f₂ y := funext fun y ↦ by
      rw [h₁.2 y, h₂.2 y]
    rw [heq]
    exact osc_sinkhornOpX_sub_le_tanh μ hc hε f₁.continuous.measurable f₂.continuous.measurable
      hf₁B hf₂B
  have htau_nn : 0 ≤ Real.tanh (osc c / (2 * ε)) :=
    tanh_nonneg_of_nonneg (div_nonneg (ProbabilityTheory.osc_nonneg c) (by positivity))
  have htau_lt : Real.tanh (osc c / (2 * ε)) < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
    have hpos : 0 < Real.exp (-(osc c / (2 * ε))) := Real.exp_pos _
    linarith
  have hosc_f_nn : 0 ≤ osc (fun x ↦ f₁ x - f₂ x) :=
    ProbabilityTheory.osc_nonneg _
  have hosc_g_nn : 0 ≤ osc (fun y ↦ g₁ y - g₂ y) :=
    ProbabilityTheory.osc_nonneg _
  have hosc_f0 : osc (fun x ↦ f₁ x - f₂ x) = 0 := by
    have hsq : osc (fun x ↦ f₁ x - f₂ x) ≤
        Real.tanh (osc c / (2 * ε)) ^ 2 * osc (fun x ↦ f₁ x - f₂ x) := by
      calc osc (fun x ↦ f₁ x - f₂ x)
          ≤ Real.tanh (osc c / (2 * ε)) * osc (fun y ↦ g₁ y - g₂ y) := h1
        _ ≤ Real.tanh (osc c / (2 * ε)) *
            (Real.tanh (osc c / (2 * ε)) * osc (fun x ↦ f₁ x - f₂ x)) :=
            mul_le_mul_of_nonneg_left h2 htau_nn
        _ = Real.tanh (osc c / (2 * ε)) ^ 2 * osc (fun x ↦ f₁ x - f₂ x) := by ring
    have hsq_lt : Real.tanh (osc c / (2 * ε)) ^ 2 < 1 :=
      pow_lt_one₀ htau_nn htau_lt two_ne_zero
    nlinarith
  have hosc_g0 : osc (fun y ↦ g₁ y - g₂ y) = 0 := by
    rw [hosc_f0, mul_zero] at h2
    exact le_antisymm h2 hosc_g_nn
  refine ⟨?_, ?_⟩
  · rw [← dist_eq_zero, dist_mkQ_eq_half_osc]
    change osc (fun x ↦ f₁ x - f₂ x) / 2 = 0
    rw [hosc_f0, zero_div]
  · rw [← dist_eq_zero, dist_mkQ_eq_half_osc]
    change osc (fun y ↦ g₁ y - g₂ y) / 2 = 0
    rw [hosc_g0, zero_div]

end Contraction

end Papers.arxiv_2608_29152
