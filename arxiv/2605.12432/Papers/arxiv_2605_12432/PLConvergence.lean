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

public import Papers.arxiv_2605_12432.NonConvexConvergence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polyak–Łojasiewicz Convergence Analysis (Theorem 3.3)

This module formalizes the Polyak–Łojasiewicz (PL) convergence analysis (Section 3.3, lines
517–591) of Trang H. Tran and
Luis Nunes Vicente, *Stochastic block coordinate and function alternation for multi-objective
optimization and learning* (`arXiv:2605.12432v1`), under standard Lean axioms:

- **One-cycle PL optimality-gap recursion** (`pl_outer_gap_recursion_on`): combining the
  non-convex outer descent bound (`outer_descent_bound_nonconvex_on`) with the `μ`-PL inequality
  `2 μ (F_m(x) - F^*) ≤ ‖∇F_m(x)‖^2` (`TauCeti.IsPolyakLojasiewicz`) to yield
  `𝔼[F_m(x^{t+1,0,0}) - F^*] ≤ (1 - α_t μ) 𝔼[F_m(x^{t,0,0}) - F^*] +`
  `α_t^2 L σ^2 p^2 (s + L α_t s^3 / 3)`.
- **Theorem 3.3 (`\label{thm:stronglyconvex}`, `thm_pl_on`, `thm_pl`, `thm_pl_of_isGLB`,
  `thm_pl_deterministic_init`)**: proving that for diminishing step sizes `α_t = 2 / (μ (t + 1))`
  and every horizon `0 < T` (handling `T = 1` directly and `2 ≤ T` via `t (t - 1)` telescoping),
  `𝔼[F_m(x^{T,0,0}) - F^*] ≤ 4 L σ^2 p^2 (3 μ s + 2 L s^3) / (3 T μ^3)`.

## Main declarations

- `Papers.arxiv_2605_12432.pl_outer_gap_recursion_on`
- `Papers.arxiv_2605_12432.thm_pl_on`
- `Papers.arxiv_2605_12432.thm_pl`
- `Papers.arxiv_2605_12432.thm_pl_of_isGLB`
- `Papers.arxiv_2605_12432.thm_pl_deterministic_init`

## Source correspondence

- Section 3.3 (`\label{assump:PL}`, lines 517–591).

## Formalization Notes

- In `main.tex:583-587`, the proof divides by `T(T - 1)`, which vanishes at `T = 1`; `thm_pl_on`
  proves the bound for all `0 < T` by treating `T = 1` directly (`1 - α_0 μ = -1 ≤ 0`) and
  telescoping `t (t - 1)` for `2 ≤ T`.
- Because global Assumptions 3.1, 3.2, and 3.4 on all of `ℝ^n` (`0 < s`, `0 < p`) force `F_m` to
  be identically constant (`weightedSumObj_eq_const_of_assump_pl`), `thm_pl_on` provides the
  trajectory-localized theorem supporting non-constant `μ`-PL objectives alongside the global
  statement `thm_pl`.
-/

public section

open scoped InnerProductSpace BigOperators MeasureTheory ProbabilityTheory
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2605_12432

section PLConvergence

/-- **Localized one-cycle PL optimality-gap recursion** (`main.tex:566-569`): combining
`outer_descent_bound_nonconvex_on` with `TauCeti.IsPolyakLojasiewicz` gives
`𝔼[F_m(x^{t+1,0,0}) - F^*] ≤ (1 - α_t μ) 𝔼[F_m(x^{t,0,0}) - F^*] +`
`α_t^2 L σ^2 p^2 (s + L α_t s^3 / 3)`. -/
theorem pl_outer_gap_recursion_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (α : ℕ → ℝ) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {L fStar μ : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : Fin q → ℕ}
    (hL : HasSmoothLowerBoundedObjectives L f gradF m fStar)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (weightedSumObj m f) (weightedSumGrad m gradF))
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p) (t : ℕ) (hα : 0 ≤ α t)
    (hπ : ∀ i : Fin s, HasStepBudget m (π t i))
    (hx₀_int : Integrable (fun ω ↦ weightedSumObj m f (x₀ ω)) P)
    (hx_in : ∀ t' i j : ℕ, t' ≤ t → i < s → j < p → ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun a b c ↦ ξ a b c ω) t' i j ∈ S) :
    (∫ ω, (weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) (t + 1) 0 0) - fStar) ∂P) ≤
      (1 - α t * μ) * (∫ ω, (weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) - fStar) ∂P) +
        (α t) ^ 2 * L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * α t * (s : ℝ) ^ 3 / 3) := by
  obtain ⟨hL_pos, hL_lip, _⟩ := hasSmoothLowerBoundedObjectives_iff.mp hL
  have hF_smooth :
      TauCeti.HasLipschitzGrad L (weightedSumObj m f) (weightedSumGrad m gradF) :=
    hasLipschitzGrad_weightedSumObj m hL_pos.le hL_lip
  have hobj_int := integrable_weightedSumObj_blockSmooIterate_on hS BP hx₀ α σ_perm π
    ⟨hL_pos, hL_lip⟩ hcond hs hp (t + 1) hx₀_int
    fun t' i j ht' hi hj ↦ hx_in t' i j (Nat.lt_succ_iff.mp ht') hi hj
  have hxt_int := hobj_int.1 t (Nat.le_succ t)
  have hxt1_int := hobj_int.1 (t + 1) le_rfl
  have hX_sm : StronglyMeasurable fun ω ↦
      blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0 :=
    (stronglyMeasurable_blockSmooIterate BP hx₀ α σ_perm π
      (hasUnbiasedBoundedStochGradOn_iff.mp hcond).2.1
      (fun t' i' j' ↦ ((hasUnbiasedBoundedStochGradOn_iff.mp hcond).2.2 t' i' j').1)
      t 0 0 (Or.inl ⟨hs, Nat.zero_le p⟩)).mono (ℱ.le _)
  have hgrad_sm : StronglyMeasurable fun ω ↦
      weightedSumGrad m gradF
        (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) :=
    hF_smooth.continuous_grad.comp_stronglyMeasurable hX_sm
  have hgrad_sq_int : Integrable (fun ω ↦
      ‖weightedSumGrad m gradF
        (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)‖ ^ 2) P := by
    refine (integrable_const (σ ^ 2)).mono' (hgrad_sm.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [hx_in t 0 0 le_rfl hs hp] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [norm_nonneg (weightedSumGrad m gradF
      (blockSmooIterate BP (x₀ ω) α σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)),
      (hasUnbiasedBoundedStochGradOn_iff.mp hcond).1])
      (norm_weightedSumGrad_le_of_assump_on hs hp hcond m hω)
  have hpl_int :
      2 * μ * (∫ ω, (weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) - fStar) ∂P) ≤
      (∫ ω, ‖weightedSumGrad m gradF (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0)‖ ^ 2 ∂P) := by
    have hmono := integral_mono ((hxt_int.sub (integrable_const fStar)).const_mul (2 * μ))
      hgrad_sq_int fun ω ↦ hpl.two_mul_sub_le_norm_sq _
    rwa [integral_const_mul] at hmono
  have hdesc := outer_descent_bound_nonconvex_on hS BP hx₀ α σ_perm π hL_lip hcond hs hp t
    hα hπ hx₀_int hx_in
  have hgap_t : (∫ ω, (weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) - fStar) ∂P) =
      (∫ ω, weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) ∂P) - fStar := by
    rw [integral_sub hxt_int (integrable_const fStar)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hgap_t1 : (∫ ω, (weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
      (fun t' i' j' ↦ ξ t' i' j' ω) (t + 1) 0 0) - fStar) ∂P) =
      (∫ ω, weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) (t + 1) 0 0) ∂P) - fStar := by
    rw [integral_sub hxt1_int (integrable_const fStar)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hscaled := mul_le_mul_of_nonneg_left hpl_int (by positivity : 0 ≤ (1 / 2 : ℝ) * α t)
  have hlin : (1 - α t * μ) *
      (∫ ω, weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) ∂P - fStar) =
      (∫ ω, weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) ∂P - fStar) -
      (1 / 2 : ℝ) * α t * (2 * μ * ∫ ω, (weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) - fStar) ∂P) := by
    rw [hgap_t]
    ring
  rw [hgap_t1, hgap_t]
  linarith

/-- **Localized Theorem 3.3 (`\label{thm:stronglyconvex}`, `main.tex:539-549`)**: under
Assumption 3.1, localized Assumption 3.2 on `S`, and the `μ`-Polyak–Łojasiewicz condition
(Assumption 3.4) with diminishing step size `α_t = 2 / (μ (t + 1))` and `0 < T`,
`𝔼[F_m(x^{T,0,0}) - F^*] ≤ 4 L σ^2 p^2 (3 μ s + 2 L s^3) / (3 T μ^3)`. -/
theorem thm_pl_on {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {L fStar μ : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : Fin q → ℕ}
    (hL : HasSmoothLowerBoundedObjectives L f gradF m fStar)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (weightedSumObj m f) (weightedSumGrad m gradF))
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGradOn P ℱ S gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p) (T : ℕ) (hT : 0 < T)
    (hπ : ∀ t < T, ∀ i : Fin s, HasStepBudget m (π t i))
    (hx₀_int : Integrable (fun ω ↦ weightedSumObj m f (x₀ ω)) P)
    (hx_in : ∀ t i j : ℕ, t < T → i < s → j < p → ∀ᵐ ω ∂P,
      blockSmooIterate BP (x₀ ω) (fun t' ↦ 2 / (μ * ((t' : ℝ) + 1))) σ_perm π g
        (fun t' i' j' ↦ ξ t' i' j' ω) t i j ∈ S) :
    (∫ ω, (weightedSumObj m f (blockSmooIterate BP (x₀ ω) (fun t' ↦ 2 / (μ * ((t' : ℝ) + 1)))
      σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) T 0 0) - fStar) ∂P) ≤
      4 * L * σ ^ 2 * (p : ℝ) ^ 2 * (3 * μ * (s : ℝ) + 2 * L * (s : ℝ) ^ 3) /
        (3 * (T : ℝ) * μ ^ 3) := by
  let α : ℕ → ℝ := fun t ↦ 2 / (μ * ((t : ℝ) + 1))
  obtain ⟨hL_pos, hL_lip, _⟩ := hasSmoothLowerBoundedObjectives_iff.mp hL
  obtain ⟨hσ, _, _⟩ := hasUnbiasedBoundedStochGradOn_iff.mp hcond
  have hμ_pos : 0 < μ := hpl.pos
  have hobj_int := integrable_weightedSumObj_blockSmooIterate_on hS BP hx₀ α σ_perm π
    ⟨hL_pos, hL_lip⟩ hcond hs hp T hx₀_int hx_in
  let E : ℕ → ℝ := fun t ↦ ∫ ω, (weightedSumObj m f (blockSmooIterate BP (x₀ ω) α σ_perm π g
    (fun t' i' j' ↦ ξ t' i' j' ω) t 0 0) - fStar) ∂P
  let Cpl : ℝ := L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + 2 * L * (s : ℝ) ^ 3 / (3 * μ))
  have hE_nn : ∀ t ≤ T, 0 ≤ E t := fun t ht ↦
    integral_nonneg fun ω ↦ hpl.sub_nonneg _
  have hα_pos : ∀ t : ℕ, 0 < α t := fun t ↦ by
    dsimp only [α]
    positivity
  have hα_le : ∀ t : ℕ, α t ≤ 2 / μ := fun t ↦ by
    dsimp only [α]
    have ht1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
    have hmul : μ * 1 ≤ μ * ((t : ℝ) + 1) := mul_le_mul_of_nonneg_left ht1 hμ_pos.le
    rw [mul_one] at hmul
    exact div_le_div_of_nonneg_left (by positivity) hμ_pos hmul
  have hstep_rec : ∀ t < T, E (t + 1) ≤ (1 - α t * μ) * E t + (α t) ^ 2 * Cpl := by
    intro t ht
    have hrec := pl_outer_gap_recursion_on hS BP hx₀ α σ_perm π hL hpl hcond hs hp t
      (hα_pos t).le (hπ t ht) hx₀_int
      (fun t' i j ht' hi hj ↦ hx_in t' i j (lt_of_le_of_lt ht' ht) hi hj)
    have hbr : (s : ℝ) + L * α t * (s : ℝ) ^ 3 / 3 ≤
        (s : ℝ) + 2 * L * (s : ℝ) ^ 3 / (3 * μ) := by
      have h1 : L * α t * (s : ℝ) ^ 3 / 3 ≤ 2 * L * (s : ℝ) ^ 3 / (3 * μ) := by
        have hmul1 : L * α t ≤ L * (2 / μ) := mul_le_mul_of_nonneg_left (hα_le t) hL_pos.le
        have hmul2 : L * α t * (s : ℝ) ^ 3 / 3 ≤ L * (2 / μ) * (s : ℝ) ^ 3 / 3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmul1 (by positivity))
            (by positivity)
        have heq : L * (2 / μ) * (s : ℝ) ^ 3 / 3 = 2 * L * (s : ℝ) ^ 3 / (3 * μ) := by
          have hμne : μ ≠ 0 := hμ_pos.ne'
          field_simp
        linarith
      linarith
    have htail : (α t) ^ 2 * L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * α t * (s : ℝ) ^ 3 / 3) ≤
        (α t) ^ 2 * Cpl := by
      have heq : (α t) ^ 2 * L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * α t * (s : ℝ) ^ 3 / 3) =
          ((α t) ^ 2 * L * σ ^ 2 * (p : ℝ) ^ 2) * ((s : ℝ) + L * α t * (s : ℝ) ^ 3 / 3) := by ring
      have heq2 : (α t) ^ 2 * Cpl =
          ((α t) ^ 2 * L * σ ^ 2 * (p : ℝ) ^ 2) * ((s : ℝ) + 2 * L * (s : ℝ) ^ 3 / (3 * μ)) := by
        dsimp only [Cpl]
        ring
      rw [heq, heq2]
      exact mul_le_mul_of_nonneg_left hbr (by positivity)
    change E (t + 1) ≤ (1 - α t * μ) * E t +
      (α t) ^ 2 * L * σ ^ 2 * (p : ℝ) ^ 2 * ((s : ℝ) + L * α t * (s : ℝ) ^ 3 / 3) at hrec
    linarith
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hT) with hT1 | hT2
  · subst hT1
    have h0 := hstep_rec 0 zero_lt_one
    have hα0 : α 0 = 2 / μ := by
      dsimp only [α]
      simp
    have hE0_nn : 0 ≤ E 0 := hE_nn 0 zero_le_one
    have hneg : (1 - (2 / μ) * μ) * E 0 ≤ 0 := by
      have h1 : 1 - (2 / μ) * μ = -1 := by
        have hμne : μ ≠ 0 := hμ_pos.ne'
        field_simp
        ring
      rw [h1]
      linarith
    change E 1 ≤ _
    have hid : (2 / μ) ^ 2 * Cpl =
        4 * L * σ ^ 2 * (p : ℝ) ^ 2 * (3 * μ * (s : ℝ) + 2 * L * (s : ℝ) ^ 3) /
          (3 * ((Nat.succ 0 : ℕ) : ℝ) * μ ^ 3) := by
      dsimp only [Cpl]
      have hμne : μ ≠ 0 := hμ_pos.ne'
      push_cast
      field_simp
      ring
    rw [hα0] at h0
    linarith
  · let Φ : ℕ → ℝ := fun t ↦ (t : ℝ) * ((t : ℝ) - 1) * E t
    have htele : ∀ t ∈ Finset.range T,
        Φ (t + 1) - Φ t ≤ (4 * (t : ℝ) / (μ ^ 2 * ((t : ℝ) + 1))) * Cpl := by
      intro t ht
      have ht_lt : t < T := Finset.mem_range.mp ht
      have hwt_nn : 0 ≤ (t : ℝ) * ((t : ℝ) + 1) := by positivity
      have hmul : (t : ℝ) * ((t : ℝ) + 1) * E (t + 1) ≤
          (t : ℝ) * ((t : ℝ) + 1) * ((1 - α t * μ) * E t + (α t) ^ 2 * Cpl) :=
        mul_le_mul_of_nonneg_left (hstep_rec t ht_lt) hwt_nn
      have hμne : μ ≠ 0 := hμ_pos.ne'
      have ht1_ne : (t : ℝ) + 1 ≠ 0 := by positivity
      have hlhs : (t : ℝ) * ((t : ℝ) + 1) * E (t + 1) = Φ (t + 1) := by
        dsimp only [Φ]
        push_cast
        ring
      have hrhs1 : (t : ℝ) * ((t : ℝ) + 1) * ((1 - α t * μ) * E t) = Φ t := by
        dsimp only [Φ, α]
        field_simp
        ring
      have hrhs2 : (t : ℝ) * ((t : ℝ) + 1) * ((α t) ^ 2 * Cpl) =
          (4 * (t : ℝ) / (μ ^ 2 * ((t : ℝ) + 1))) * Cpl := by
        dsimp only [α]
        field_simp
        ring
      calc Φ (t + 1) - Φ t
          = (t : ℝ) * ((t : ℝ) + 1) * E (t + 1) -
              (t : ℝ) * ((t : ℝ) + 1) * ((1 - α t * μ) * E t) := by
              rw [hlhs, hrhs1]
        _ ≤ (t : ℝ) * ((t : ℝ) + 1) * ((1 - α t * μ) * E t + (α t) ^ 2 * Cpl) -
              (t : ℝ) * ((t : ℝ) + 1) * ((1 - α t * μ) * E t) := by
              linarith
        _ = (t : ℝ) * ((t : ℝ) + 1) * ((α t) ^ 2 * Cpl) := by ring
        _ = (4 * (t : ℝ) / (μ ^ 2 * ((t : ℝ) + 1))) * Cpl := hrhs2
    have hsum := Finset.sum_le_sum htele
    rw [Finset.sum_range_sub Φ T, ← Finset.sum_mul] at hsum
    have hΦ0 : Φ 0 = 0 := by
      dsimp only [Φ]
      simp
    have hcoeff_sum :
        (∑ t ∈ Finset.range T, 4 * (t : ℝ) / (μ ^ 2 * ((t : ℝ) + 1))) ≤
          ((T : ℝ) - 1) * (4 / μ ^ 2) := by
      have hT_eq : T = (T - 1) + 1 := (Nat.sub_add_cancel hT).symm
      rw [hT_eq, Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
      have hterm : ∀ k ∈ Finset.range (T - 1),
          4 * (((k + 1 : ℕ) : ℝ)) / (μ ^ 2 * (((k + 1 : ℕ) : ℝ) + 1)) ≤ 4 / μ ^ 2 := by
        intro k _
        push_cast
        have hden1 : 0 < μ ^ 2 * ((k : ℝ) + 1 + 1) := by positivity
        have hden2 : 0 < μ ^ 2 := by positivity
        rw [div_le_div_iff₀ hden1 hden2]
        nlinarith [sq_pos_of_pos hμ_pos]
      calc (∑ k ∈ Finset.range (T - 1),
              4 * (((k + 1 : ℕ) : ℝ)) / (μ ^ 2 * (((k + 1 : ℕ) : ℝ) + 1)))
          ≤ ∑ _k ∈ Finset.range (T - 1), (4 / μ ^ 2) := Finset.sum_le_sum hterm
        _ = ((T - 1 : ℕ) : ℝ) * (4 / μ ^ 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (((T - 1 + 1 : ℕ) : ℝ) - 1) * (4 / μ ^ 2) := by
              push_cast
              ring
    have hCpl_nn : 0 ≤ Cpl := by
      dsimp only [Cpl]
      positivity
    have hT_ge2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
    have hden_pos : 0 < (T : ℝ) * ((T : ℝ) - 1) := by nlinarith
    have hΦT_bd : (T : ℝ) * ((T : ℝ) - 1) * E T ≤ ((T : ℝ) - 1) * (4 / μ ^ 2) * Cpl := by
      have h1 : Φ T ≤ ((T : ℝ) - 1) * (4 / μ ^ 2) * Cpl := by
        have hmul := mul_le_mul_of_nonneg_right hcoeff_sum hCpl_nn
        linarith
      simpa only [Φ] using h1
    change E T ≤ _
    rw [le_div_iff₀ (by positivity : 0 < 3 * (T : ℝ) * μ ^ 3)]
    have hdiv := (le_div_iff₀ hden_pos).mpr (by linarith : E T * ((T : ℝ) * ((T : ℝ) - 1)) ≤
      ((T : ℝ) - 1) * (4 / μ ^ 2) * Cpl)
    have hsimp_rhs : ((T : ℝ) - 1) * (4 / μ ^ 2) * Cpl / ((T : ℝ) * ((T : ℝ) - 1)) =
        (4 / ((T : ℝ) * μ ^ 2)) * Cpl := by
      have hTne : (T : ℝ) ≠ 0 := by linarith
      have hTm1 : (T : ℝ) - 1 ≠ 0 := by linarith
      have hμne : μ ≠ 0 := hμ_pos.ne'
      field_simp
    rw [hsimp_rhs] at hdiv
    have hfinal : (4 / ((T : ℝ) * μ ^ 2)) * Cpl * (3 * (T : ℝ) * μ ^ 3) =
        4 * L * σ ^ 2 * (p : ℝ) ^ 2 * (3 * μ * (s : ℝ) + 2 * L * (s : ℝ) ^ 3) := by
      dsimp only [Cpl]
      have hTne : (T : ℝ) ≠ 0 := by linarith
      have hμne : μ ≠ 0 := hμ_pos.ne'
      field_simp
    calc E T * (3 * (T : ℝ) * μ ^ 3)
        ≤ (4 / ((T : ℝ) * μ ^ 2)) * Cpl * (3 * (T : ℝ) * μ ^ 3) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = 4 * L * σ ^ 2 * (p : ℝ) ^ 2 * (3 * μ * (s : ℝ) + 2 * L * (s : ℝ) ^ 3) := hfinal

/-- **Theorem 3.3** under global Assumptions 3.1, 3.2, and 3.4. -/
theorem thm_pl {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {L fStar μ : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : Fin q → ℕ}
    (hL : HasSmoothLowerBoundedObjectives L f gradF m fStar)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (weightedSumObj m f) (weightedSumGrad m gradF))
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGrad P ℱ gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p) (T : ℕ) (hT : 0 < T)
    (hπ : ∀ t < T, ∀ i : Fin s, HasStepBudget m (π t i))
    (hx₀_int : Integrable (fun ω ↦ weightedSumObj m f (x₀ ω)) P) :
    (∫ ω, (weightedSumObj m f (blockSmooIterate BP (x₀ ω) (fun t' ↦ 2 / (μ * ((t' : ℝ) + 1)))
      σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) T 0 0) - fStar) ∂P) ≤
      4 * L * σ ^ 2 * (p : ℝ) ^ 2 * (3 * μ * (s : ℝ) + 2 * L * (s : ℝ) ^ 3) /
        (3 * (T : ℝ) * μ ^ 3) :=
  thm_pl_on MeasurableSet.univ BP hx₀ σ_perm π hL hpl (hcond.on Set.univ) hs hp T hT hπ
    hx₀_int fun _ _ _ _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _

/-- **Theorem 3.3 with explicit infimum `fStar` (`IsGLB`)**: deriving the lower bound
`∀ x, fStar ≤ weightedSumObj m f x` directly from `IsGLB (Set.range (weightedSumObj m f)) fStar`
(matching `F^* := \inf_{x \in \mathbb{R}^n} F_m(x)` in Assumption 3.1). -/
theorem thm_pl_of_isGLB {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (BP : BlockPartition n s) {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (σ_perm : ℕ → Equiv.Perm (Fin s))
    (π : ℕ → Fin s → Fin p → Fin q)
    {L fStar μ : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : Fin q → ℕ}
    (hL_pos : 0 < L)
    (hL_lip : ∀ k : Fin q, TauCeti.HasLipschitzGrad L (f k) (gradF k))
    (hglb : IsGLB (Set.range (weightedSumObj m f)) fStar)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (weightedSumObj m f) (weightedSumGrad m gradF))
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGrad P ℱ gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p) (T : ℕ) (hT : 0 < T)
    (hπ : ∀ t < T, ∀ i : Fin s, HasStepBudget m (π t i))
    (hx₀_int : Integrable (fun ω ↦ weightedSumObj m f (x₀ ω)) P) :
    (∫ ω, (weightedSumObj m f (blockSmooIterate BP (x₀ ω) (fun t' ↦ 2 / (μ * ((t' : ℝ) + 1)))
      σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) T 0 0) - fStar) ∂P) ≤
      4 * L * σ ^ 2 * (p : ℝ) ^ 2 * (3 * μ * (s : ℝ) + 2 * L * (s : ℝ) ^ 3) /
        (3 * (T : ℝ) * μ ^ 3) :=
  thm_pl BP hx₀ σ_perm π
    (hasSmoothLowerBoundedObjectives_iff.mpr ⟨hL_pos, hL_lip, fun x ↦ hglb.1 ⟨x, rfl⟩⟩)
    hpl hcond hs hp T hT hπ hx₀_int

/-- **Deterministic-initialization specialization of Theorem 3.3**: for constant initial vector
`x₀Val : EuclideanSpace ℝ (Fin n)`, measurability and integrability of `weightedSumObj m f x₀Val`
are discharged automatically. -/
theorem thm_pl_deterministic_init {n s q p : ℕ} {Ξ Ω : Type*}
    [MeasurableSpace Ξ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    (BP : BlockPartition n s) (x₀Val : EuclideanSpace ℝ (Fin n))
    (σ_perm : ℕ → Equiv.Perm (Fin s)) (π : ℕ → Fin s → Fin p → Fin q)
    {L fStar μ : ℝ} {f : Fin q → EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : Fin q → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m : Fin q → ℕ}
    (hL : HasSmoothLowerBoundedObjectives L f gradF m fStar)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar (weightedSumObj m f) (weightedSumGrad m gradF))
    {g : Fin q → EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
    {ξ : ℕ → Fin s → Fin p → Ω → Ξ} {σ : ℝ}
    (hcond : HasUnbiasedBoundedStochGrad P ℱ gradF g ξ σ)
    (hs : 0 < s) (hp : 0 < p) (T : ℕ) (hT : 0 < T)
    (hπ : ∀ t < T, ∀ i : Fin s, HasStepBudget m (π t i)) :
    (∫ ω, (weightedSumObj m f (blockSmooIterate BP x₀Val (fun t' ↦ 2 / (μ * ((t' : ℝ) + 1)))
      σ_perm π g (fun t' i' j' ↦ ξ t' i' j' ω) T 0 0) - fStar) ∂P) ≤
      4 * L * σ ^ 2 * (p : ℝ) ^ 2 * (3 * μ * (s : ℝ) + 2 * L * (s : ℝ) ^ 3) /
        (3 * (T : ℝ) * μ ^ 3) :=
  thm_pl BP (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] fun _ : Ω ↦ x₀Val)
    σ_perm π hL hpl hcond hs hp T hT hπ (integrable_const _)

end PLConvergence

end Papers.arxiv_2605_12432
