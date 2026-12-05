module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trang H. Tran, Luis Nunes Vicente,
   "Stochastic block coordinate and function alternation for multi-objective optimization and
   learning", arXiv:2605.12432 (v1), https://arxiv.org/abs/2605.12432. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12432.AssumptionsAndBounds

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Oracle Conditional Expectations, Multi-Step Displacement Bounds, and Iterate Integrability

This module bridges Lemma A.1 (`AssumptionsAndBounds.lean`) with the non-convex, convex, and
Polyak–Łojasiewicz convergence proofs (Appendices B–C and Section 3) of Trang H. Tran and
Luis Nunes Vicente, *Stochastic block coordinate and function alternation for multi-objective
optimization and learning* (`arXiv:2605.12432v1`):

- **Elementary sum and Cauchy–Schwarz helpers**: `norm_sum_sq_le_card_mul_sum_norm_sq`,
  `sum_range_sq_le_cube_div_three`, `sum_range_mul_add_le`, and
  `neg_norm_sq_le_neg_half_norm_sq_add_norm_sub_sq`.
- **Conditional inner-product expectation along iterates**:
  `condExp_inner_blockStep_ae_eq_on` and `integral_inner_blockStep_eq_on`, proving that for any
  `ℱ_{t,i,j}`-measurable square-integrable vector field `V`,
  `𝔼[⟪V, x^{t,i,j+1} - x^{t,i,j}⟫ | ℱ_{t,i,j}] = -α_t ⟪U_b† V, U_b† ∇f_{π(j)}(x^{t,i,j})⟫`.
- **Multi-step displacement bounds**: `integrable_norm_inner_diff_and_le_on`,
  `integrable_norm_block_diff_sq_and_le_on`, and `integrable_norm_lex_diff_and_le_on`, bounding
  `𝔼[‖x^{t,i,j} - x^{t,i,0}‖]`, `𝔼[‖x^{t,i,0} - x^{t,0,0}‖^2]`, and `𝔼[‖x^{t,i,j} - x^{t,0,0}‖]`.

## Main declarations

- `Papers.arxiv_2605_12432.condExp_inner_blockStep_ae_eq_on`,
  `Papers.arxiv_2605_12432.integral_inner_blockStep_eq_on`.
- `Papers.arxiv_2605_12432.integrable_norm_inner_diff_and_le_on`,
  `Papers.arxiv_2605_12432.integrable_norm_block_diff_sq_and_le_on`,
  `Papers.arxiv_2605_12432.integrable_norm_lex_diff_and_le_on`.

## Source correspondence

- Appendix A, Appendix B (lines 809–861), and Appendix C (lines 921–971).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace BigOperators MeasureTheory ProbabilityTheory
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2605_12432

/-! ### Elementary sum and Cauchy–Schwarz inequalities -/

section ArithmeticHelpers

/-- Normed Cauchy–Schwarz sum inequality: `‖∑ i ∈ S, v i‖ ^ 2 ≤ S.card * ∑ i ∈ S, ‖v i‖ ^ 2`. -/
theorem norm_sum_sq_le_card_mul_sum_norm_sq {ι E : Type*} [NormedAddCommGroup E]
    (S : Finset ι) (v : ι → E) :
    ‖∑ i ∈ S, v i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖v i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ S, v i‖ ≤ ∑ i ∈ S, ‖v i‖ := norm_sum_le _ _
  have h2 : (‖∑ i ∈ S, v i‖) ^ 2 ≤ (∑ i ∈ S, ‖v i‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (∑ i ∈ S, v i)]) h1
  exact h2.trans (sq_sum_le_card_mul_sum_sq)

/-- Sum of squares bound `∑ i ∈ Finset.range s, (i : ℝ) ^ 2 ≤ (s : ℝ) ^ 3 / 3`
(Appendix B, line 859). -/
theorem sum_range_sq_le_cube_div_three (s : ℕ) :
    ∑ i ∈ Finset.range s, (i : ℝ) ^ 2 ≤ (s : ℝ) ^ 3 / 3 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    nlinarith [Nat.cast_nonneg (α := ℝ) s]

/-- Linear range sum bound `∑ j ∈ Finset.range p, (j : ℝ) ≤ (p : ℝ) ^ 2 / 2`. -/
theorem sum_range_le_sq_div_two (p : ℕ) :
    ∑ j ∈ Finset.range p, (j : ℝ) ≤ (p : ℝ) ^ 2 / 2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

/-- Lexicographic double-sum bound
`∑ i ∈ Finset.range s, ∑ j ∈ Finset.range p, ((i : ℝ) * p + j) ≤ s^2 * p^2 / 2`
(Appendix C, line 968). -/
theorem sum_range_mul_add_le (s p : ℕ) :
    ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range p, ((i : ℝ) * (p : ℝ) + (j : ℝ)) ≤
      (s : ℝ) ^ 2 * (p : ℝ) ^ 2 / 2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.cast_succ]
    have hp := sum_range_le_sq_div_two p
    nlinarith [sq_nonneg (p : ℝ)]

/-- Parallelogram/Young comparison `-‖u‖ ^ 2 ≤ -(1 / 2) * ‖v‖ ^ 2 + ‖u - v‖ ^ 2`
(Appendix B, line 848). -/
theorem neg_norm_sq_le_neg_half_norm_sq_add_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    (u v : E) :
    -‖u‖ ^ 2 ≤ -(1 / 2 : ℝ) * ‖v‖ ^ 2 + ‖u - v‖ ^ 2 := by
  have htri : ‖v‖ ≤ ‖u‖ + ‖u - v‖ := by
    calc ‖v‖ = ‖u - (u - v)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖u‖ + ‖u - v‖ := norm_sub_le _ _
  have hsq : ‖v‖ ^ 2 ≤ (‖u‖ + ‖u - v‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg u, norm_nonneg v, norm_nonneg (u - v)]) htri
  nlinarith [sq_nonneg (‖u‖ - ‖u - v‖)]

end ArithmeticHelpers

/-! ### Conditional expectation and inner products along Block-SMOO steps -/

section ConditionalExpectations

/-- Vector-valued `Integrable` property of `g k (x^{t,i,j}(ω)) (ξ t i j ω)` under
`HasUnbiasedBoundedStochGradOn S` whenever `x^{t,i,j} ∈ S` almost surely. -/
theorem integrable_stochGrad_iterate_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    {t i j : ℕ} (hi : i < s) (hj : j < p)
    (hx_in : ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S)
    (k : Fin q) :
    Integrable (fun ω ↦
      g k (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j)
        (ξ t ⟨i, hi⟩ ⟨j, hj⟩ ω)) P := by
  have hsq := (integrable_norm_sq_stochGrad_iterate_on hS BP hx₀ α σ_perm π hcond hi hj
    hx_in k).1
  obtain ⟨_, hg_meas, hstep⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
  have hX_meas : Measurable (fun ω ↦
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j) :=
    (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t i j (Or.inl ⟨hi, hj.le⟩)).measurable.mono
      (ℱ.le _) le_rfl
  have hξ_meas : Measurable (ξ t ⟨i, hi⟩ ⟨j, hj⟩) :=
    (hstep t ⟨i, hi⟩ ⟨j, hj⟩).1.mono (ℱ.le _) le_rfl
  have hsm : StronglyMeasurable (fun ω ↦
      g k (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j)
        (ξ t ⟨i, hi⟩ ⟨j, hj⟩ ω)) :=
    ((hg_meas k).comp (hX_meas.prodMk hξ_meas)).stronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable).mpr hsq |>.integrable
    one_le_two

/-- **Conditional inner-product expectation along a Block-SMOO step**:
for any `ℱ_{t,i,j}`-measurable vector field `V : Ω → ℝ^n` with `‖V‖^2 ∈ L¹(P)` and `x^{t,i,j} ∈ S`
a.s., `⟪V, x^{t,i,j+1} - x^{t,i,j}⟫` is integrable and
`𝔼[⟪V, x^{t,i,j+1} - x^{t,i,j}⟫ | ℱ_{t,i,j}] =ᵐ -α_t ⟪U_b† V, U_b† ∇f_{π(j)}(x^{t,i,j})⟫`. -/
theorem condExp_inner_blockStep_ae_eq_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p)
    (t : ℕ) {i j : ℕ} (hi : i < s) (hj : j < p)
    (hx_in : ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S)
    {V : Ω → EuclideanSpace ℝ (Fin n)}
    (hV_sm : StronglyMeasurable[ℱ (lexStepIndex s p t i j)] V)
    (hV_sq : Integrable (fun ω ↦ ‖V ω‖ ^ 2) P) :
    let iFin : Fin s := ⟨i, hi⟩
    let jFin : Fin p := ⟨j, hj⟩
    let b := σ_perm t iFin
    let k := π t iFin jFin
    let X := fun ω ↦
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j
    let X1 := fun ω ↦
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1)
    Integrable (fun ω ↦ ⟪V ω, X1 ω - X ω⟫_ℝ) P ∧
    Integrable (fun ω ↦ ⟪BP.blockProj b (V ω), BP.blockProj b (gradF k (X ω))⟫_ℝ) P ∧
    P[fun ω ↦ ⟪V ω, X1 ω - X ω⟫_ℝ | ℱ (lexStepIndex s p t i j)] =ᵐ[P]
      (fun ω ↦ -(α t) * ⟪BP.blockProj b (V ω), BP.blockProj b (gradF k (X ω))⟫_ℝ) := by
  intro iFin jFin b k X X1
  have hg_sq := (integrable_norm_sq_stochGrad_iterate_on hS BP hx₀ α σ_perm π hcond hi hj
    hx_in k).1
  obtain ⟨hσ, hg_meas, hstep⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
  obtain ⟨hξ_meas_step, hindep_step, horacle⟩ := hstep t iFin jFin
  have hX_sm : StronglyMeasurable[ℱ (lexStepIndex s p t i j)] X :=
    stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t i j (Or.inl ⟨hi, hj.le⟩)
  have hX1_sm : StronglyMeasurable[ℱ (lexStepIndex s p t i j + 1)] X1 := by
    rw [← lexStepIndex_succ_inner]
    exact stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t i (j + 1) (Or.inl ⟨hi, hj⟩)
  have hdiff_eq : ∀ ω, X1 ω - X ω =
      -(α t • BP.blockEmbed b (BP.blockProj b (g k (X ω) (ξ t iFin jFin ω)))) := by
    intro ω
    dsimp only [X1, X]
    rw [blockSmooIterate_succ_inner BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t hi hj,
      blockSmooStep_def, sub_sub_cancel_left]
  have hinner_eq : ∀ ω, ⟪V ω, X1 ω - X ω⟫_ℝ =
      -(α t) * ⟪V ω, BP.blockEmbed b (BP.blockProj b (g k (X ω) (ξ t iFin jFin ω)))⟫_ℝ := by
    intro ω
    rw [hdiff_eq ω, inner_neg_right, real_inner_smul_right, neg_mul]
  have hV_mΩ : StronglyMeasurable V := hV_sm.mono (ℱ.le _)
  have hX_mΩ : StronglyMeasurable X := hX_sm.mono (ℱ.le _)
  have hX1_mΩ : StronglyMeasurable X1 := hX1_sm.mono (ℱ.le _)
  have hinner_sm : StronglyMeasurable (fun ω ↦ ⟪V ω, X1 ω - X ω⟫_ℝ) :=
    hV_mΩ.inner (hX1_mΩ.sub hX_mΩ)
  have hbound_int : Integrable (fun ω ↦
      |α t| * ((‖V ω‖ ^ 2 + ‖g k (X ω) (ξ t iFin jFin ω)‖ ^ 2) / 2)) P :=
    ((hV_sq.add hg_sq).div_const 2).const_mul |α t|
  have hinner_int : Integrable (fun ω ↦ ⟪V ω, X1 ω - X ω⟫_ℝ) P := by
    refine hbound_int.mono' hinner_sm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [hinner_eq ω, norm_mul, Real.norm_eq_abs, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hcs : |⟪V ω, BP.blockEmbed b (BP.blockProj b (g k (X ω) (ξ t iFin jFin ω)))⟫_ℝ| ≤
        ‖V ω‖ * ‖BP.blockEmbed b (BP.blockProj b (g k (X ω) (ξ t iFin jFin ω)))‖ :=
      abs_real_inner_le_norm _ _
    have hnorm : ‖BP.blockEmbed b (BP.blockProj b (g k (X ω) (ξ t iFin jFin ω)))‖ ≤
        ‖g k (X ω) (ξ t iFin jFin ω)‖ := by
      rw [(BP.blockEmbed b).norm_map]
      exact BP.norm_blockProj_le b _
    have hmul : ‖V ω‖ * ‖BP.blockEmbed b (BP.blockProj b (g k (X ω) (ξ t iFin jFin ω)))‖ ≤
        ‖V ω‖ * ‖g k (X ω) (ξ t iFin jFin ω)‖ :=
      mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    have ham : ‖V ω‖ * ‖g k (X ω) (ξ t iFin jFin ω)‖ ≤
        (‖V ω‖ ^ 2 + ‖g k (X ω) (ξ t iFin jFin ω)‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖V ω‖ - ‖g k (X ω) (ξ t iFin jFin ω)‖)]
    exact hcs.trans (hmul.trans ham)
  let W : Ω → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun ω ↦ (V ω, X ω)
  have hW_sm : Measurable[ℱ (lexStepIndex s p t i j)] W := hV_sm.measurable.prodMk hX_sm.measurable
  let φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Ξ → ℝ :=
    fun p y ↦ -(α t) * ⟪p.1, BP.blockEmbed b (BP.blockProj b (g k p.2 y))⟫_ℝ
  have hφ_sm : StronglyMeasurable (Function.uncurry φ) := by
    have h1 : Measurable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × Ξ ↦
        q.1.1) :=
      measurable_fst.comp measurable_fst
    have h2 : Measurable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × Ξ ↦
        BP.blockEmbed b (BP.blockProj b (g k q.1.2 q.2))) :=
      ((BP.blockEmbed b).continuous.comp (BP.blockProj b).continuous).measurable.comp
        ((hg_meas k).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hpair : StronglyMeasurable
        (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × Ξ ↦
          ⟪q.1.1, BP.blockEmbed b (BP.blockProj b (g k q.1.2 q.2))⟫_ℝ) :=
      h1.stronglyMeasurable.inner h2.stronglyMeasurable
    exact (continuous_const.mul continuous_id).comp_stronglyMeasurable hpair
  have hξ_meas : Measurable (ξ t iFin jFin) := hξ_meas_step.mono (ℱ.le _) le_rfl
  have hcomp_eq : (fun ω ↦ φ (W ω) (ξ t iFin jFin ω)) = fun ω ↦ ⟪V ω, X1 ω - X ω⟫_ℝ := by
    ext ω
    exact (hinner_eq ω).symm
  have hce := condExp_comp_ae_eq_of_indep (ℱ.le (lexStepIndex s p t i j))
    hW_sm hξ_meas hindep_step hφ_sm (hcomp_eq.symm ▸ hinner_int)
  rw [hcomp_eq] at hce
  have hrhs_ae : (fun ω ↦ ∫ ω', φ (W ω) (ξ t iFin jFin ω') ∂P) =ᵐ[P]
      fun ω ↦ -(α t) * ⟪BP.blockProj b (V ω), BP.blockProj b (gradF k (X ω))⟫_ℝ := by
    filter_upwards [hx_in] with ω hω_in
    let Tlin : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      innerSL ℝ (BP.blockEmbed b (BP.blockProj b (V ω)))
    have hint_g : Integrable (fun ω' ↦ g k (X ω) (ξ t iFin jFin ω')) P :=
      (horacle k (X ω) hω_in).1
    have hT_eq : ∀ ω', ⟪V ω, BP.blockEmbed b (BP.blockProj b (g k (X ω) (ξ t iFin jFin ω')))⟫_ℝ =
        Tlin (g k (X ω) (ξ t iFin jFin ω')) := fun ω' ↦ by
      rw [← BP.inner_blockProj_left, BP.inner_blockProj_right]
      simp [Tlin, real_inner_comm]
    calc ∫ ω', φ (W ω) (ξ t iFin jFin ω') ∂P
        = ∫ ω', -(α t) * Tlin (g k (X ω) (ξ t iFin jFin ω')) ∂P := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω' ↦ ?_)
            dsimp only [φ, W]
            rw [hT_eq ω']
      _ = -(α t) * ∫ ω', Tlin (g k (X ω) (ξ t iFin jFin ω')) ∂P := integral_const_mul _ _
      _ = -(α t) * Tlin (∫ ω', g k (X ω) (ξ t iFin jFin ω') ∂P) := by
            congr 1
            exact Tlin.integral_comp_comm hint_g
      _ = -(α t) * ⟪BP.blockProj b (V ω), BP.blockProj b (gradF k (X ω))⟫_ℝ := by
            rw [(horacle k (X ω) hω_in).2.2.1]
            dsimp only [Tlin]
            rw [innerSL_apply_apply, real_inner_comm, ← BP.inner_blockProj_left, real_inner_comm]
  let gHat : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ ∫ ω', g k x (ξ t iFin jFin ω') ∂P
  have hgHat_sm : StronglyMeasurable gHat := by
    have hcomp : StronglyMeasurable (fun q : EuclideanSpace ℝ (Fin n) × Ω ↦
        g k q.1 (ξ t iFin jFin q.2)) :=
      ((hg_meas k).comp (measurable_fst.prodMk (hξ_meas.comp measurable_snd))).stronglyMeasurable
    exact hcomp.integral_prod_right'
  have hrhs_sm_aesm : AEStronglyMeasurable
      (fun ω ↦ ⟪BP.blockProj b (V ω), BP.blockProj b (gradF k (X ω))⟫_ℝ) P := by
    have hae_g : (fun ω ↦ ⟪BP.blockProj b (V ω), BP.blockProj b (gHat (X ω))⟫_ℝ) =ᵐ[P]
        fun ω ↦ ⟪BP.blockProj b (V ω), BP.blockProj b (gradF k (X ω))⟫_ℝ := by
      filter_upwards [hx_in] with ω hω_in
      rw [show gHat (X ω) = gradF k (X ω) from (horacle k (X ω) hω_in).2.2.1]
    have hsm_lhs : StronglyMeasurable
        (fun ω ↦ ⟪BP.blockProj b (V ω), BP.blockProj b (gHat (X ω))⟫_ℝ) :=
      ((BP.blockProj b).continuous.comp_stronglyMeasurable hV_mΩ).inner
        ((BP.blockProj b).continuous.comp_stronglyMeasurable (hgHat_sm.comp_measurable
          hX_mΩ.measurable))
    exact hsm_lhs.aestronglyMeasurable.congr hae_g
  have hgrad_bound_int : Integrable (fun ω ↦ (‖V ω‖ ^ 2 + σ ^ 2) / 2) P :=
    (hV_sq.add (integrable_const (σ ^ 2))).div_const 2
  have hrhs_int :
      Integrable (fun ω ↦ ⟪BP.blockProj b (V ω), BP.blockProj b (gradF k (X ω))⟫_ℝ) P := by
    refine hgrad_bound_int.mono' hrhs_sm_aesm ?_
    filter_upwards [hx_in] with ω hω_in
    have hcs : |⟪BP.blockProj b (V ω), BP.blockProj b (gradF k (X ω))⟫_ℝ| ≤
        ‖BP.blockProj b (V ω)‖ * ‖BP.blockProj b (gradF k (X ω))‖ :=
      abs_real_inner_le_norm _ _
    have h1 : ‖BP.blockProj b (V ω)‖ ≤ ‖V ω‖ := BP.norm_blockProj_le b _
    have h2 : ‖BP.blockProj b (gradF k (X ω))‖ ≤ σ :=
      (BP.norm_blockProj_le b _).trans
        (norm_grad_le_of_assump_on hs hp hcond k hω_in)
    have hmul : ‖BP.blockProj b (V ω)‖ * ‖BP.blockProj b (gradF k (X ω))‖ ≤ ‖V ω‖ * σ :=
      mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
    have ham : ‖V ω‖ * σ ≤ (‖V ω‖ ^ 2 + σ ^ 2) / 2 := by nlinarith [sq_nonneg (‖V ω‖ - σ)]
    exact (Real.norm_eq_abs _).le.trans (hcs.trans (hmul.trans ham))
  exact ⟨hinner_int, hrhs_int, hce.trans hrhs_ae⟩

/-- **Total inner-product expectation along a Block-SMOO step**:
`∫ ω, ⟪V ω, x^{t,i,j+1} - x^{t,i,j}⟫ ∂P = -α_t ∫ ω, ⟪U_b† V ω, U_b† ∇f_{π(j)}(x^{t,i,j})⟫ ∂P`.
-/
theorem integral_inner_blockStep_eq_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p)
    (t : ℕ) {i j : ℕ} (hi : i < s) (hj : j < p)
    (hx_in : ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S)
    {V : Ω → EuclideanSpace ℝ (Fin n)}
    (hV_sm : StronglyMeasurable[ℱ (lexStepIndex s p t i j)] V)
    (hV_sq : Integrable (fun ω ↦ ‖V ω‖ ^ 2) P) :
    let iFin : Fin s := ⟨i, hi⟩
    let jFin : Fin p := ⟨j, hj⟩
    let b := σ_perm t iFin
    let k := π t iFin jFin
    let X := fun ω ↦
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j
    let X1 := fun ω ↦
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (j + 1)
    ∫ ω, ⟪V ω, X1 ω - X ω⟫_ℝ ∂P =
      -(α t) * ∫ ω, ⟪BP.blockProj b (V ω), BP.blockProj b (gradF k (X ω))⟫_ℝ ∂P := by
  have h := condExp_inner_blockStep_ae_eq_on hS BP hx₀ α σ_perm π hcond hs hp t hi hj hx_in
    hV_sm hV_sq
  calc ∫ ω, ⟪V ω, blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω)
          t i (j + 1) -
          blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j⟫_ℝ ∂P
      = ∫ ω, P[fun ω' ↦ ⟪V ω',
          blockSmooIterate BP (x₀ ω') α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω') t i (j + 1) -
            blockSmooIterate BP (x₀ ω') α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω') t i j⟫_ℝ |
          ℱ (lexStepIndex s p t i j)] ω ∂P := (integral_condExp (ℱ.le _)).symm
    _ = ∫ ω, -(α t) * ⟪BP.blockProj (σ_perm t ⟨i, hi⟩) (V ω),
          BP.blockProj (σ_perm t ⟨i, hi⟩) (gradF (π t ⟨i, hi⟩ ⟨j, hj⟩)
            (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j))⟫_ℝ ∂P :=
          integral_congr_ae h.2.2
    _ = -(α t) * ∫ ω, ⟪BP.blockProj (σ_perm t ⟨i, hi⟩) (V ω),
          BP.blockProj (σ_perm t ⟨i, hi⟩) (gradF (π t ⟨i, hi⟩ ⟨j, hj⟩)
            (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j))⟫_ℝ ∂P :=
          integral_const_mul _ _

end ConditionalExpectations

/-! ### Multi-step displacement integrability and moment bounds -/

section MultiStepDisplacement

/-- Integrability and first-moment bound for inner-loop displacement `‖x^{t,i,j} - x^{t,i,0}‖`:
both `‖·‖` and `‖·‖^2` are integrable and `𝔼[‖x^{t,i,j} - x^{t,i,0}‖] ≤ j * |α_t| * σ`. -/
theorem integrable_norm_inner_diff_and_le_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (t : ℕ) {i j : ℕ} (hi : i < s) (hj : j ≤ p)
    (hx_in : ∀ r : ℕ, r < j → ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i r ∈ S) :
    Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0‖) P ∧
    Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0‖ ^ 2) P ∧
    (∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0‖ ∂P) ≤
      (j : ℝ) * |α t| * σ := by
  obtain ⟨hσ, hg_meas, hstep⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
  have hstep_sq : ∀ r : ℕ, (hr : r < j) →
      Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i (r + 1) -
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i r‖ ^ 2) P := by
    intro r hr
    have hrp : r < p := lt_of_lt_of_le hr hj
    have hg := (integrable_norm_sq_stochGrad_iterate_on hS BP hx₀ α σ_perm π hcond hi hrp
      (hx_in r hr) (π t ⟨i, hi⟩ ⟨r, hrp⟩)).1
    have hsm : StronglyMeasurable (fun ω ↦
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (r + 1) -
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i r) := by
      have h1 := (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
        (fun t' i' j' ↦ (hstep t' i' j').1) t i (r + 1) (Or.inl ⟨hi, hrp⟩)).mono (ℱ.le _)
      have h0 := (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
        (fun t' i' j' ↦ (hstep t' i' j').1) t i r (Or.inl ⟨hi, hrp.le⟩)).mono (ℱ.le _)
      exact h1.sub h0
    refine (hg.const_mul ((α t) ^ 2)).mono' (hsm.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_sq_blockSmooIterate_step_sub_le BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t hi hrp
  have hstep_norm : ∀ r : ℕ, (hr : r < j) →
      Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i (r + 1) -
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i r‖) P := by
    intro r hr
    have hrp : r < p := lt_of_lt_of_le hr hj
    have hsm : StronglyMeasurable (fun ω ↦
        ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (r + 1) -
          blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i r‖) := by
      have h1 := (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
        (fun t' i' j' ↦ (hstep t' i' j').1) t i (r + 1) (Or.inl ⟨hi, hrp⟩)).mono (ℱ.le _)
      have h0 := (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
        (fun t' i' j' ↦ (hstep t' i' j').1) t i r (Or.inl ⟨hi, hrp.le⟩)).mono (ℱ.le _)
      exact (h1.sub h0).norm
    exact (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr (hstep_sq r hr) |>.integrable
      one_le_two
  have hdiff_sm : StronglyMeasurable (fun ω ↦
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0) := by
    have h1 := (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t i j (Or.inl ⟨hi, hj⟩)).mono (ℱ.le _)
    have h0 := (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t i 0 (Or.inl ⟨hi, Nat.zero_le p⟩)).mono (ℱ.le _)
    exact h1.sub h0
  let sumNormSq : Ω → ℝ := fun ω ↦ (j : ℝ) * ∑ r ∈ Finset.range j,
    ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (r + 1) -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i r‖ ^ 2
  have hsum_sq_int : Integrable sumNormSq P := by
    refine (integrable_finsetSum _ fun r hr ↦ ?_).const_mul (j : ℝ)
    exact hstep_sq r (Finset.mem_range.mp hr)
  have hdiff_sq_int : Integrable (fun ω ↦
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0‖ ^ 2) P := by
    refine hsum_sq_int.mono' (hdiff_sm.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),
      blockSmooIterate_inner_sub_zero BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j]
    simpa [sumNormSq] using norm_sum_sq_le_card_mul_sum_norm_sq (Finset.range j)
      (fun r ↦ blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (r + 1) -
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i r)
  have hdiff_norm_int : Integrable (fun ω ↦
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0‖) P :=
    (memLp_two_iff_integrable_sq hdiff_sm.norm.aestronglyMeasurable).mpr hdiff_sq_int |>.integrable
      one_le_two
  let sumNorm : Ω → ℝ := fun ω ↦ ∑ r ∈ Finset.range j,
    ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i (r + 1) -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i r‖
  have hsum_norm_int : Integrable sumNorm P :=
    integrable_finsetSum _ fun r hr ↦ hstep_norm r (Finset.mem_range.mp hr)
  refine ⟨hdiff_norm_int, hdiff_sq_int, ?_⟩
  calc ∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
          blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0‖ ∂P
      ≤ ∫ ω, sumNorm ω ∂P := by
        refine integral_mono hdiff_norm_int hsum_norm_int fun ω ↦ ?_
        rw [blockSmooIterate_inner_sub_zero BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i j]
        exact norm_sum_le _ _
    _ = ∑ r ∈ Finset.range j, ∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i (r + 1) -
          blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i r‖ ∂P :=
        integral_finsetSum _ fun r hr ↦ hstep_norm r (Finset.mem_range.mp hr)
    _ ≤ ∑ _r ∈ Finset.range j, (|α t| * σ) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr_lt := Finset.mem_range.mp hr
        exact integral_norm_step_le_on hS BP hx₀ α σ_perm π hcond t hi
          (lt_of_lt_of_le hr_lt hj) (hx_in r hr_lt)
    _ = (j : ℝ) * |α t| * σ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

/-- Integrability and second-moment bound for block-loop displacement `‖x^{t,i,0} - x^{t,0,0}‖`:
for `i ≤ s`, `𝔼[‖x^{t,i,0} - x^{t,0,0}‖^2] ≤ i^2 * p^2 * α_t^2 * σ^2` (Appendix B, line 858). -/
theorem integrable_norm_block_diff_sq_and_le_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (t : ℕ) {i : ℕ} (hi : i ≤ s)
    (hx_in : ∀ k r : ℕ, k < i → r < p → ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t k r ∈ S) :
    Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖) P ∧
    Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ^ 2) P ∧
    (∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ^ 2 ∂P) ≤
      (i : ℝ) ^ 2 * (p : ℝ) ^ 2 * (α t) ^ 2 * σ ^ 2 := by
  obtain ⟨_, hg_meas, hstep⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
  have hstep_sq : ∀ k r : ℕ, (hk : k < i) → (hr : r < p) →
      Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t k (r + 1) -
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t k r‖ ^ 2) P := by
    intro k r hk hr
    have hks : k < s := lt_of_lt_of_le hk hi
    have hg := (integrable_norm_sq_stochGrad_iterate_on hS BP hx₀ α σ_perm π hcond hks hr
      (hx_in k r hk hr) (π t ⟨k, hks⟩ ⟨r, hr⟩)).1
    have hsm : StronglyMeasurable (fun ω ↦
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t k (r + 1) -
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t k r) := by
      have h1 := (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
        (fun t' i' j' ↦ (hstep t' i' j').1) t k (r + 1) (Or.inl ⟨hks, hr⟩)).mono (ℱ.le _)
      have h0 := (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
        (fun t' i' j' ↦ (hstep t' i' j').1) t k r (Or.inl ⟨hks, hr.le⟩)).mono (ℱ.le _)
      exact h1.sub h0
    refine (hg.const_mul ((α t) ^ 2)).mono' (hsm.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_sq_blockSmooIterate_step_sub_le BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t hks hr
  have hdiff_sm : StronglyMeasurable (fun ω ↦
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) := by
    have hvalid_i : (i < s ∧ 0 ≤ p) ∨ (i = s ∧ 0 = 0) := by
      rcases eq_or_lt_of_le hi with rfl | hi_lt
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨hi_lt, Nat.zero_le p⟩
    have hvalid_0 : (0 < s ∧ 0 ≤ p) ∨ (0 = s ∧ 0 = 0) := by
      rcases eq_or_lt_of_le (Nat.zero_le s) with hs0 | hs_pos
      · exact Or.inr ⟨hs0, rfl⟩
      · exact Or.inl ⟨hs_pos, Nat.zero_le p⟩
    have h1 := (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t i 0 hvalid_i).mono (ℱ.le _)
    have h0 := (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t 0 0 hvalid_0).mono (ℱ.le _)
    exact h1.sub h0
  let Sprod : Finset (ℕ × ℕ) := Finset.range i ×ˢ Finset.range p
  let sumNormSq : Ω → ℝ := fun ω ↦ (i : ℝ) * (p : ℝ) * ∑ kr ∈ Sprod,
    ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t kr.1 (kr.2 + 1) -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t kr.1 kr.2‖ ^ 2
  have hsum_sq_int : Integrable sumNormSq P := by
    refine (integrable_finsetSum _ fun kr hkr ↦ ?_).const_mul _
    obtain ⟨hk, hr⟩ := Finset.mem_product.mp hkr
    exact hstep_sq kr.1 kr.2 (Finset.mem_range.mp hk) (Finset.mem_range.mp hr)
  have hprod_le : ∀ ω,
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 -
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ^ 2 ≤
        sumNormSq ω := by
    intro ω
    rw [blockSmooIterate_block_sub_zero BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t hi, ← Finset.sum_product']
    have hcs := norm_sum_sq_le_card_mul_sum_norm_sq Sprod
      (fun kr : ℕ × ℕ ↦
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t kr.1 (kr.2 + 1) -
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t kr.1 kr.2)
    simpa [Sprod, sumNormSq, Finset.card_product, Finset.card_range, Nat.cast_mul, mul_assoc]
      using hcs
  have hdiff_sq_int : Integrable (fun ω ↦
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 -
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ^ 2) P := by
    refine hsum_sq_int.mono' (hdiff_sm.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hprod_le ω
  have hdiff_norm_int : Integrable (fun ω ↦
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 -
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖) P :=
    (memLp_two_iff_integrable_sq hdiff_sm.norm.aestronglyMeasurable).mpr hdiff_sq_int |>.integrable
      one_le_two
  refine ⟨hdiff_norm_int, hdiff_sq_int, ?_⟩
  calc ∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 -
          blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ^ 2 ∂P
      ≤ ∫ ω, sumNormSq ω ∂P := integral_mono hdiff_sq_int hsum_sq_int hprod_le
    _ = (i : ℝ) * (p : ℝ) * ∑ kr ∈ Sprod, ∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t kr.1 (kr.2 + 1) -
          blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω)
            t kr.1 kr.2‖ ^ 2 ∂P := by
        dsimp only [sumNormSq]
        rw [integral_const_mul, integral_finsetSum]
        intro kr hkr
        obtain ⟨hk, hr⟩ := Finset.mem_product.mp hkr
        exact hstep_sq kr.1 kr.2 (Finset.mem_range.mp hk) (Finset.mem_range.mp hr)
    _ ≤ (i : ℝ) * (p : ℝ) * ∑ _kr ∈ Sprod, ((α t) ^ 2 * σ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun kr hkr ↦ ?_)
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        obtain ⟨hk, hr⟩ := Finset.mem_product.mp hkr
        have hk_lt := Finset.mem_range.mp hk
        have hr_lt := Finset.mem_range.mp hr
        exact (condExp_and_integral_norm_step_sq_le_on hS BP hx₀ α σ_perm π hcond t
          (lt_of_lt_of_le hk_lt hi) hr_lt (hx_in kr.1 kr.2 hk_lt hr_lt)).2
    _ = (i : ℝ) ^ 2 * (p : ℝ) ^ 2 * (α t) ^ 2 * σ ^ 2 := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range,
          nsmul_eq_mul, Nat.cast_mul]
        ring

/-- Integrability and first-moment bound for lexicographic outer-to-inner displacement
`‖x^{t,i,j} - x^{t,0,0}‖`: for `i < s, j ≤ p`, `𝔼[‖x^{t,i,j} - x^{t,0,0}‖] ≤ (i*p + j) * |α_t| * σ`
(Appendix C, line 967). -/
theorem integrable_norm_lex_diff_and_le_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (t : ℕ) {i j : ℕ} (hi : i < s) (hj : j ≤ p)
    (hx_block : ∀ k r : ℕ, k < i → r < p → ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t k r ∈ S)
    (hx_inner : ∀ r : ℕ, r < j → ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i r ∈ S) :
    Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖) P ∧
    Integrable (fun ω ↦ ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ^ 2) P ∧
    (∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ∂P) ≤
      ((i : ℝ) * (p : ℝ) + (j : ℝ)) * |α t| * σ := by
  obtain ⟨hσ, hg_meas, hstep⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
  have hb := integrable_norm_block_diff_sq_and_le_on hS BP hx₀ α σ_perm π hcond t hi.le hx_block
  have hi_n := integrable_norm_inner_diff_and_le_on hS BP hx₀ α σ_perm π hcond t hi hj hx_inner
  have hdiff_sm : StronglyMeasurable (fun ω ↦
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) := by
    have h1 := (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t i j (Or.inl ⟨hi, hj⟩)).mono (ℱ.le _)
    have h0 := (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π hg_meas
      (fun t' i' j' ↦ (hstep t' i' j').1) t 0 0
      (Or.inl ⟨Nat.zero_lt_of_lt hi, Nat.zero_le p⟩)).mono (ℱ.le _)
    exact h1.sub h0
  have hsq_int : Integrable (fun ω ↦
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ^ 2) P := by
    refine ((hi_n.2.1.add hb.2.1).const_mul 2).mono' (hdiff_sm.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ‖_‖ ^ 2 ≤ 2 * (‖_‖ ^ 2 + ‖_‖ ^ 2)
    have htri : ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
          blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ≤
        ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
          blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0‖ +
        ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 -
          blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hsq := sq_le_sq' (by linarith [norm_nonneg (blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)]) htri
    nlinarith [sq_nonneg (‖blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0‖ -
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖)]
  have hnorm_int : Integrable (fun ω ↦
      ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖) P :=
    (memLp_two_iff_integrable_sq hdiff_sm.norm.aestronglyMeasurable).mpr hsq_int |>.integrable
      one_le_two
  have hb_1 : (∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 -
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ∂P) ≤
      (i : ℝ) * (p : ℝ) * |α t| * σ := by
    have hsq : (∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
          (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 -
          blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ∂P) ^ 2 ≤
        ((i : ℝ) * (p : ℝ) * |α t| * σ) ^ 2 := by
      calc (∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
              (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 -
              blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ∂P) ^ 2
          ≤ ∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
              (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 -
              blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ^ 2 ∂P :=
            integral_sq_le_integral_pow_two hb.1 hb.2.1
        _ ≤ (i : ℝ) ^ 2 * (p : ℝ) ^ 2 * (α t) ^ 2 * σ ^ 2 := hb.2.2
        _ = ((i : ℝ) * (p : ℝ) * |α t| * σ) ^ 2 := by rw [mul_pow, mul_pow, mul_pow, sq_abs]
    have hnn1 : 0 ≤ ∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 -
        blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ∂P :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have hnn2 : 0 ≤ (i : ℝ) * (p : ℝ) * |α t| * σ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (abs_nonneg _)) hσ
    nlinarith
  refine ⟨hnorm_int, hsq_int, ?_⟩
  calc ∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
          blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ∂P
      ≤ ∫ ω, (‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
            blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0‖ +
          ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 -
            blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖) ∂P :=
        integral_mono hnorm_int (hi_n.1.add hb.1) fun ω ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = (∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i j -
            blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0‖ ∂P) +
          (∫ ω, ‖blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t i 0 -
            blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0‖ ∂P) :=
        integral_add hi_n.1 hb.1
    _ ≤ (j : ℝ) * |α t| * σ + (i : ℝ) * (p : ℝ) * |α t| * σ := add_le_add hi_n.2.2 hb_1
    _ = ((i : ℝ) * (p : ℝ) + (j : ℝ)) * |α t| * σ := by ring

end MultiStepDisplacement

end Papers.arxiv_2605_12432
