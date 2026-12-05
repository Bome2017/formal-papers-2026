module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo G. de Diego, Georg Stadler,
   "Well-posed by Design: Learning Constitutive Laws from Velocity Data using Convex Neural
   Network Potentials", arXiv:2610.07236 (v1), https://arxiv.org/abs/2610.07236v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07236.WellPosedness
public import Papers.arxiv_2610_07236.FrameIndifference

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Sobolev.W1p.InfiniteDimensional

/-!
# Sharpness Counterexamples for `arXiv:2610.07236v1`

Formal counterexamples demonstrating the necessity of three mild technical hypotheses omitted in
`main.tex` (`arXiv:2610.07236v1`), while satisfying all standing
hypotheses of the respective statements:

1. **Omitted lower semicontinuity in Theorem 2.1 (`thm:well-posed`, `L263-265`)**:
   On the smooth, connected, bounded open unit disk `Ω = B(0, 1) ⊂ ℝ²`, `W^{1,2}(Ω)` is
   infinite-dimensional (`TauCeti.W1p.not_finiteDimensional`), so a Hamel basis yields an unbounded
   linear functional `ℓ : W^{1,2}(Ω) →ₗ[ℝ] ℝ`. The functional
   `F_counter u = ‖u‖^2 + |ℓ u - 1|` is strictly convex and sequentially coercive on the closed
   subspace `V = ⊤`, yet has no minimizer (`inf F_counter = 0 < F_counter u` for every `u`).
2. **Non-surjectivity of principal invariants onto `ℝ²` (`L787-798`)**:
   Every symmetric `2 × 2` matrix satisfies `det A ≤ (1/4) (tr A)^2`, so no pair `(α, δ)` with
   `(1/4) α^2 < δ` lies in the range of `principalInvariants` on `SymmMat2`, nor admits a real
   deviatoric norm satisfying `b^2 = (1/4) α^2 - δ` (witnessed concretely by `(0, 1)`).
3. **Insufficiency of `lim_{α → 0} ψ₁(α, β) / α` without `ψ₁(0, β) = 0` (`L801-806`)**:
   The discontinuous rotationally invariant operator `C_jump A = if tr A = 0 then I else 0` has
   scalar coefficients `ψ₁(α, δ) = if α = 0 then 1 else 0`, `ψ₂ = 0` satisfying
   `lim_{α → 0} ψ₁(α, β) / α = 0 ∈ ℝ` for every `β`, yet admits no `viscosityStress ζ η`
   representation because `viscosityStress ζ η 0 = 0 ≠ I = C_jump 0`.

## Source correspondence

- `main.tex` (`arXiv:2610.07236v1`):
  `thm:well-posed` (`L263-265`), `subapp:frame_indifference` (`L787-798` and `L801-806`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_07236

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Omitted Lower Semicontinuity in Theorem 2.1 (`thm:well-posed`) -/

section CounterexampleWellPosed

/-- Smooth, connected, bounded open unit disk `B(0, 1) ⊂ ℝ²`. -/
abbrev counterDomain : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩

/-- The unit disk `counterDomain` is nonempty. -/
theorem counterDomain_nonempty : (counterDomain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨0, Metric.mem_ball_self zero_lt_one⟩

/-- The unit disk `counterDomain` is connected. -/
theorem counterDomain_isConnected :
    IsConnected (counterDomain : Set (EuclideanSpace ℝ (Fin 2))) :=
  ⟨counterDomain_nonempty, (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected⟩

/-- The unit disk `counterDomain` is bounded. -/
theorem counterDomain_isBounded :
    Bornology.IsBounded (counterDomain : Set (EuclideanSpace ℝ (Fin 2))) :=
  Metric.isBounded_ball

/-- The scalar Sobolev space `W^{1,2}(B(0, 1))` over `counterDomain`. -/
abbrev CounterSobolev := TauCeti.W1p volume counterDomain 2

/-- The closed subspace `V = ⊤` of `W^{1,2}(B(0, 1))`. -/
def counterSubspace : Submodule ℝ CounterSobolev := ⊤

theorem counterSubspace_def : counterSubspace = (⊤ : Submodule ℝ CounterSobolev) := by rfl

/-- The full subspace `counterSubspace = ⊤` is closed in `W^{1,2}(B(0, 1))`. -/
theorem isClosed_counterSubspace : IsClosed (counterSubspace : Set CounterSobolev) := by
  rw [counterSubspace_def]
  exact isClosed_univ

/-- `W^{1,2}(B(0, 1))` is infinite-dimensional. -/
theorem not_finiteDimensional_counterSobolev : ¬ FiniteDimensional ℝ CounterSobolev :=
  TauCeti.W1p.not_finiteDimensional counterDomain_nonempty

private lemma basisIndexInfinite :
    Infinite (Module.Basis.ofVectorSpaceIndex ℝ CounterSobolev) :=
  not_finite_iff_infinite.mp fun _ ↦
    not_finiteDimensional_counterSobolev
      (Module.Finite.of_basis (Module.Basis.ofVectorSpace ℝ CounterSobolev))

private def basisEmbedding : ℕ ↪ Module.Basis.ofVectorSpaceIndex ℝ CounterSobolev :=
  @Infinite.natEmbedding _ basisIndexInfinite

/-- Sequence of unit-norm basis vectors in `W^{1,2}(B(0, 1))`. -/
def counterUnitSeq (n : ℕ) : CounterSobolev :=
  let B := Module.Basis.ofVectorSpace ℝ CounterSobolev
  let i := basisEmbedding n
  (‖B i‖)⁻¹ • B i

/-- Unbounded linear functional on `W^{1,2}(B(0, 1))` constructed from a Hamel basis, mapping
`counterUnitSeq n` to `n + 1`. -/
def unboundedLinearFunctional : CounterSobolev →ₗ[ℝ] ℝ :=
  let B := Module.Basis.ofVectorSpace ℝ CounterSobolev
  B.constr ℝ
    (Function.extend basisEmbedding (fun n : ℕ ↦ ((n : ℝ) + 1) * ‖B (basisEmbedding n)‖)
      (fun _ ↦ 0))

theorem counterUnitSeq_norm (n : ℕ) : ‖counterUnitSeq n‖ = 1 := by
  dsimp only [counterUnitSeq]
  have hpos :
      0 < ‖(Module.Basis.ofVectorSpace ℝ CounterSobolev) (basisEmbedding n)‖ :=
    norm_pos_iff.mpr (Module.Basis.ne_zero _ _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

theorem unboundedLinearFunctional_counterUnitSeq (n : ℕ) :
    unboundedLinearFunctional (counterUnitSeq n) = (n : ℝ) + 1 := by
  dsimp only [unboundedLinearFunctional, counterUnitSeq]
  have hpos :
      0 < ‖(Module.Basis.ofVectorSpace ℝ CounterSobolev) (basisEmbedding n)‖ :=
    norm_pos_iff.mpr (Module.Basis.ne_zero _ _)
  rw [map_smul, smul_eq_mul, Module.Basis.constr_basis,
    basisEmbedding.injective.extend_apply, mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]

/-- Witness showing `unboundedLinearFunctional` is unbounded on the unit sphere of
`W^{1,2}(B(0, 1))`. -/
theorem unboundedLinearFunctional_unbounded (C : ℝ) :
    ∃ w : CounterSobolev, ‖w‖ = 1 ∧ C < unboundedLinearFunctional w := by
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ⟨counterUnitSeq n, counterUnitSeq_norm n, ?_⟩
  rw [unboundedLinearFunctional_counterUnitSeq]
  linarith

/-- Convex, strictly convex, sequentially coercive, non-lower-semicontinuous counterexample
functional `F_counter u = ‖u‖^2 + |ℓ u - 1|` on `W^{1,2}(B(0, 1))`. -/
def F_counter (u : CounterSobolev) : ℝ :=
  ‖u‖ ^ 2 + |unboundedLinearFunctional u - 1|

theorem F_counter_def (u : CounterSobolev) :
    F_counter u = ‖u‖ ^ 2 + |unboundedLinearFunctional u - 1| := by rfl

private lemma inner_norm_sq_convex_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) {a b : ℝ} (hab : a + b = 1) :
    a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  have ha : a ^ 2 = a - a * b := by linear_combination a * hab
  have hb : b ^ 2 = b - a * b := by linear_combination b * hab
  rw [ha, hb]; ring

private lemma inner_norm_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
  have h := inner_norm_sq_convex_eq x y hab
  have hnonneg : 0 ≤ a * b * ‖x - y‖ ^ 2 := by positivity
  linarith

private lemma inner_norm_sq_lt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y : H} (hxy : x ≠ y) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 < a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
  have h := inner_norm_sq_convex_eq x y hab
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hmul : 0 < a * b * ‖x - y‖ ^ 2 := by positivity
  linarith

private lemma w1p_value_smul_add (u v : CounterSobolev) (a b : ℝ) :
    TauCeti.W1p.value (a • u + b • v) = a • TauCeti.W1p.value u + b • TauCeti.W1p.value v := by
  rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, map_smul,
    TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]

private lemma w1p_gradient_smul_add (u v : CounterSobolev) (a b : ℝ) :
    TauCeti.W1p.gradient (a • u + b • v) =
      a • TauCeti.W1p.gradient u + b • TauCeti.W1p.gradient v := by
  rw [← TauCeti.W1p.gradientL_apply, map_add, map_smul, map_smul,
    TauCeti.W1p.gradientL_apply, TauCeti.W1p.gradientL_apply]

private lemma norm_sq_smul_add_lt {u v : CounterSobolev} (huv : u ≠ v) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ‖a • u + b • v‖ ^ 2 < a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq v,
    w1p_value_smul_add, w1p_gradient_smul_add]
  have hval_le := inner_norm_sq_le (TauCeti.W1p.value u) (TauCeti.W1p.value v) ha.le hb.le hab
  have hgrad_le :=
    inner_norm_sq_le (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v) ha.le hb.le hab
  by_cases hval : TauCeti.W1p.value u = TauCeti.W1p.value v
  · have hgrad : TauCeti.W1p.gradient u ≠ TauCeti.W1p.gradient v :=
      fun hg ↦ huv (TauCeti.W1p.ext hval hg)
    linarith [inner_norm_sq_lt hgrad ha hb hab]
  · linarith [inner_norm_sq_lt hval ha hb hab]

private lemma abs_ell_sub_one_smul_add_le {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ℓ : E →ₗ[ℝ] ℝ) (u v : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    |ℓ (a • u + b • v) - 1| ≤ a * |ℓ u - 1| + b * |ℓ v - 1| := by
  have hlin : ℓ (a • u + b • v) - 1 = a * (ℓ u - 1) + b * (ℓ v - 1) := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linear_combination hab
  have htri := abs_add_le (a * (ℓ u - 1)) (b * (ℓ v - 1))
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
  rwa [hlin]

/-- Strict convexity of `u ↦ ‖u‖^2` on `W^{1,2}(B(0, 1))`, deduced from the Hilbert structure of
the value and gradient `L^2` components. -/
theorem strictConvexOn_norm_sq_counterSobolev :
    StrictConvexOn ℝ Set.univ (fun u : CounterSobolev ↦ ‖u‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; exact norm_sq_smul_add_lt huv ha hb hab

/-- Convexity of `u ↦ |ℓ u - 1|` on `W^{1,2}(B(0, 1))`. -/
theorem convexOn_abs_unboundedLinearFunctional_sub_one :
    ConvexOn ℝ Set.univ (fun u : CounterSobolev ↦ |unboundedLinearFunctional u - 1|) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; exact abs_ell_sub_one_smul_add_le _ u v ha hb hab

/-- `F_counter` is strictly convex on `W^{1,2}(B(0, 1))`. -/
theorem strictConvexOn_F_counter : StrictConvexOn ℝ Set.univ F_counter := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  simp only [F_counter_def, smul_eq_mul]
  have h1 := norm_sq_smul_add_lt huv ha hb hab
  have h2 := abs_ell_sub_one_smul_add_le unboundedLinearFunctional u v ha.le hb.le hab
  linarith

/-- `F_counter` is sequentially coercive: `‖u_n‖ → ∞` implies `F_counter (u_n) → ∞`. -/
theorem isSeqCoercive_F_counter : IsSeqCoercive F_counter := by
  refine isSeqCoercive_iff.mpr fun u hu ↦ ?_
  have hpow : Tendsto (fun n : ℕ ↦ ‖u n‖ ^ 2) atTop atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hu
  refine tendsto_atTop_mono (fun n ↦ ?_) hpow
  dsimp only [Function.comp_def]; rw [F_counter_def]
  linarith [abs_nonneg (unboundedLinearFunctional (u n) - 1)]

/-- `F_counter` is strictly positive everywhere on `W^{1,2}(B(0, 1))`. -/
theorem F_counter_pos (u : CounterSobolev) : 0 < F_counter u := by
  rw [F_counter_def]
  refine lt_of_le_of_ne (by positivity) fun heq ↦ ?_
  have hnorm_sq : ‖u‖ ^ 2 = 0 := by
    linarith [abs_nonneg (unboundedLinearFunctional u - 1), sq_nonneg ‖u‖]
  have hu0 : u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
  rw [hu0, norm_zero, zero_pow (by norm_num), zero_add, map_zero, zero_sub, abs_neg,
    abs_one] at heq
  norm_num at heq

/-- Along `u_n = (n + 1)⁻¹ • counterUnitSeq n`, `unboundedLinearFunctional (u_n) = 1` and
`F_counter (u_n) = (n + 1)⁻² → 0`. -/
theorem tendsto_F_counter_minimizing_seq :
    Tendsto (fun n : ℕ ↦ F_counter ((1 / ((n : ℝ) + 1)) • counterUnitSeq n)) atTop (𝓝 0) := by
  have heval (n : ℕ) :
      F_counter ((1 / ((n : ℝ) + 1)) • counterUnitSeq n) = (1 / ((n : ℝ) + 1)) ^ 2 := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [F_counter_def, norm_smul, Real.norm_eq_abs, counterUnitSeq_norm, mul_one,
      abs_of_nonneg (by positivity), map_smul, smul_eq_mul,
      unboundedLinearFunctional_counterUnitSeq, one_div_mul_cancel hpos.ne', sub_self, abs_zero,
      add_zero]
  simpa only [heval, zero_pow (by norm_num : 2 ≠ 0)] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2

/-- `F_counter` attains no global minimizer on `W^{1,2}(B(0, 1))`. -/
theorem not_exists_isMinOn_F_counter :
    ¬ ∃ u₀ : CounterSobolev, IsMinOn F_counter Set.univ u₀ := by
  rintro ⟨u₀, hu₀⟩
  obtain ⟨n, hn⟩ :=
    (tendsto_F_counter_minimizing_seq.eventually_lt_const (F_counter_pos u₀)).exists
  have hmin : F_counter u₀ ≤ F_counter ((1 / ((n : ℝ) + 1)) • counterUnitSeq n) :=
    hu₀ (mem_univ _)
  linarith

/-- Full bundled counterexample to Theorem 2.1 (`thm:well-posed`) on the closed subspace
`counterSubspace = ⊤` of `W^{1,2}(B(0, 1))`. -/
theorem counterexample_wellPosed_without_lsc :
    IsClosed (counterSubspace : Set CounterSobolev) ∧
      StrictConvexOn ℝ Set.univ (fun u : counterSubspace ↦ F_counter u.1) ∧
      IsSeqCoercive (fun u : counterSubspace ↦ F_counter u.1) ∧
      ¬ ∃ u₀ : counterSubspace,
        IsMinOn (fun u : counterSubspace ↦ F_counter u.1) Set.univ u₀ := by
  refine ⟨isClosed_counterSubspace, ?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Submodule.coe_add, Submodule.coe_smul, F_counter_def]
    have h1 := norm_sq_smul_add_lt (fun h ↦ huv (Subtype.ext h)) ha hb hab
    have h2 := abs_ell_sub_one_smul_add_le unboundedLinearFunctional u.1 v.1 ha.le hb.le hab
    linarith
  · exact isSeqCoercive_iff.mpr fun u hu ↦
      isSeqCoercive_iff.mp isSeqCoercive_F_counter (fun n ↦ (u n).1) hu
  · rintro ⟨u₀, hu₀⟩
    refine not_exists_isMinOn_F_counter ⟨u₀.1, isMinOn_iff.mpr fun w _ ↦ ?_⟩
    have hw : w ∈ counterSubspace := by rw [counterSubspace_def]; exact Submodule.mem_top
    have hmin := hu₀ (mem_univ (⟨w, hw⟩ : counterSubspace))
    exact hmin

end CounterexampleWellPosed

/-! ### 2. Non-Surjectivity of `principalInvariants` onto `ℝ²` (`L787-798`) -/

section CounterexamplePrincipalInvariants

/-- No symmetric `2 × 2` matrix has principal invariants `(α, δ)` whenever `(1/4) α^2 < δ`. -/
theorem counterexample_principalInvariants_not_onto_R2 :
    ∀ α δ : ℝ, (1 / 4 : ℝ) * α ^ 2 < δ →
      ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ principalInvariants A = (α, δ) := by
  rintro α δ hlt ⟨A, hA, hEq⟩
  have hle := principalInvariants_mem_realizable hA
  rw [hEq] at hle; dsimp only at hle; linarith

/-- Whenever `(1/4) α^2 < δ`, `(1/4) α^2 - δ` is negative and has no real square root `b`
satisfying `b^2 = (1/4) α^2 - δ`. -/
theorem counterexample_principalInvariants_no_real_dev_norm :
    ∀ α δ : ℝ, (1 / 4 : ℝ) * α ^ 2 < δ →
      ¬ ∃ b : ℝ, b ^ 2 = (1 / 4 : ℝ) * α ^ 2 - δ := by
  rintro α δ hlt ⟨b, hb⟩; linarith [sq_nonneg b]

/-- Concrete witness `(0, 1) ∈ ℝ²` showing `principalInvariants` on `SymmMat2` does not surject
onto `ℝ²` (`L787-798`). -/
theorem counterexample_principalInvariants_witness_01 :
    (1 / 4 : ℝ) * (0 : ℝ) ^ 2 < 1 ∧
      (¬ ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm ∧ principalInvariants A = (0, 1)) ∧
      (¬ ∃ b : ℝ, b ^ 2 = (1 / 4 : ℝ) * (0 : ℝ) ^ 2 - 1) :=
  ⟨by norm_num, not_mem_range_principalInvariants,
    counterexample_principalInvariants_no_real_dev_norm 0 1 (by norm_num)⟩

end CounterexamplePrincipalInvariants

/-! ### 3. Missing Vanishing Condition `ψ₁(0, β) = 0` at `α = 0` (`L801-806`) -/

section CounterexampleViscosityRepr

/-- Discontinuous rotationally invariant operator `C_jump A = I` when `tr A = 0` and `0`
otherwise (`L801-806` counterexample). -/
def C_jump (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ := by
  classical
  exact if A.trace = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else 0

@[simp, grind =]
theorem C_jump_of_trace_eq_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A.trace = 0) :
    C_jump A = 1 := by dsimp only [C_jump]; exact ite_eq_left_iff.mpr fun hne ↦ absurd h hne

@[simp, grind =]
theorem C_jump_of_trace_ne_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A.trace ≠ 0) :
    C_jump A = 0 := by dsimp only [C_jump]; exact ite_eq_right_iff.mpr fun heq ↦ absurd heq h

theorem C_jump_zero : C_jump 0 = 1 := C_jump_of_trace_eq_zero (Matrix.trace_zero _ _)

/-- First scalar invariant coefficient for `C_jump`: `ψ₁(α, δ) = 1` at `α = 0` and `0`
otherwise. -/
def ψ₁_jump (p : ℝ × ℝ) : ℝ := by
  classical
  exact if p.1 = 0 then 1 else 0

@[simp, grind =]
theorem ψ₁_jump_of_eq_zero {p : ℝ × ℝ} (h : p.1 = 0) : ψ₁_jump p = 1 := by
  dsimp only [ψ₁_jump]; exact ite_eq_left_iff.mpr fun hne ↦ absurd h hne

@[simp, grind =]
theorem ψ₁_jump_of_ne_zero {p : ℝ × ℝ} (h : p.1 ≠ 0) : ψ₁_jump p = 0 := by
  dsimp only [ψ₁_jump]; exact ite_eq_right_iff.mpr fun heq ↦ absurd heq h

/-- Second scalar invariant coefficient for `C_jump`: identically `0`. -/
def ψ₂_jump (_ : ℝ × ℝ) : ℝ := 0

@[simp, grind =]
theorem ψ₂_jump_apply (p : ℝ × ℝ) : ψ₂_jump p = 0 := by rfl

/-- `C_jump` has the Rivlin–Ericksen scalar representation with `ψ₁_jump` and `ψ₂_jump`. -/
theorem C_jump_eq_scalar_repr (A : Matrix (Fin 2) (Fin 2) ℝ) :
    C_jump A =
      ψ₁_jump (principalInvariants A) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        ψ₂_jump (principalInvariants A) • A := by
  classical
  by_cases htr : A.trace = 0
  · have hp : (principalInvariants A).1 = 0 := by simpa [principalInvariants_def] using htr
    rw [C_jump_of_trace_eq_zero htr, ψ₁_jump_of_eq_zero hp, ψ₂_jump_apply]; simp
  · have hp : (principalInvariants A).1 ≠ 0 := by simpa [principalInvariants_def] using htr
    rw [C_jump_of_trace_ne_zero htr, ψ₁_jump_of_ne_zero hp, ψ₂_jump_apply]; simp

/-- `C_jump` is rotationally invariant on `SymmMat2`. -/
theorem isRotationallyInvariant_C_jump : IsRotationallyInvariant C_jump := by
  classical
  refine (isRotationallyInvariant_iff_exists_scalar_repr C_jump).mpr ⟨fun A _ ↦ ?_, ?_⟩
  · by_cases htr : A.trace = 0
    · rw [C_jump_of_trace_eq_zero htr]; exact Matrix.isSymm_one
    · rw [C_jump_of_trace_ne_zero htr]; exact Matrix.isSymm_zero
  · exact ⟨ψ₁_jump, ψ₂_jump, fun A _ ↦ C_jump_eq_scalar_repr A⟩

/-- For every `β : ℝ`, `lim_{α → 0} ψ₁_jump (α, β) / α = 0` exists in `ℝ`. -/
theorem tendsto_psi1_jump_div_zero (β : ℝ) :
    Tendsto (fun α : ℝ ↦ ψ₁_jump (α, β) / α) (𝓝[≠] 0) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : α ≠ 0)
  rw [ψ₁_jump_of_ne_zero hα, zero_div]

/-- Every scalar representation of `C_jump` must satisfy `ψ₁ (0, 0) = 1`. -/
theorem C_jump_psi1_at_zero_of_repr (ψ₁ ψ₂ : ℝ × ℝ → ℝ)
    (hrepr : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm →
      C_jump A = ψ₁ (principalInvariants A) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        ψ₂ (principalInvariants A) • A) :
    ψ₁ (0, 0) = 1 := by
  have h0 := hrepr 0 Matrix.isSymm_zero
  rw [C_jump_zero, principalInvariants_def] at h0
  simp only [Matrix.trace_zero, Matrix.det_zero, smul_zero, add_zero] at h0
  simpa using (congrFun (congrFun h0 0) 0).symm

/-- `C_jump` admits NO `viscosityStress ζ η` representation (`L801-806`), despite being
rotationally invariant and satisfying `lim_{α → 0} ψ₁(α, β) / α = 0` for every `β`. -/
theorem C_jump_not_exists_viscosity_repr :
    ¬ ∃ ζ η : ℝ × ℝ → ℝ, ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm →
      C_jump A = viscosityStress ζ η A := by
  rintro ⟨ζ, η, hrepr⟩
  have h0 := hrepr 0 Matrix.isSymm_zero
  rw [C_jump_zero, viscosityStress_def, Elasticity.deviatoric_zero, alphaInv_zero,
    smul_zero, mul_zero, zero_smul, add_zero] at h0
  exact zero_ne_one h0.symm

/-- Bundled counterexample for `L801-806`: `C_jump` is rotationally invariant with
`lim_{α → 0} ψ₁_jump (α, β) / α = 0` for all `β`, yet has no `viscosityStress ζ η`
representation. -/
theorem counterexample_viscosity_repr_without_vanishing :
    IsRotationallyInvariant C_jump ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℝ,
        C_jump A = ψ₁_jump (principalInvariants A) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          ψ₂_jump (principalInvariants A) • A) ∧
      (∀ β : ℝ, Tendsto (fun α : ℝ ↦ ψ₁_jump (α, β) / α) (𝓝[≠] 0) (𝓝 0)) ∧
      ¬ ∃ ζ η : ℝ × ℝ → ℝ, ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.IsSymm →
        C_jump A = viscosityStress ζ η A :=
  ⟨isRotationallyInvariant_C_jump, C_jump_eq_scalar_repr, tendsto_psi1_jump_div_zero,
    C_jump_not_exists_viscosity_repr⟩

end CounterexampleViscosityRepr

end Papers.arxiv_2610_07236
