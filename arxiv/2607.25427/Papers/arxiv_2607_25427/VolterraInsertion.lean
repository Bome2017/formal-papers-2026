module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenning Cai, Quanhui Zhu, "A General
   First- and Second-Order Numerical Solver for Non-Markovian Quantum State Diffusion",
   arXiv:2607.25427 (v1), https://arxiv.org/abs/2607.25427. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25427.AnalyticalSeries
public import Papers.arxiv_2607_25427.AuxiliaryDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Insertion Initial Conditions and Volterra Functional Derivatives for Linear NMQSD

Formalization of base and insertion initial conditions (`\eqref{eq:solution}`,
`\eqref{eq:aux_states}`, `\eqref{eq:aux_insertion_initial}`), Volterra functional
differentiation (`\eqref{eq:variational_insertion}`, `\eqref{eq:auxiliary_state}`), iterated
Volterra functional derivatives, and integer-indexed Dyson components from Sections 2.1 and 3.1
of Zhenning Cai and Quanhui Zhu, *A General First- and Second-Order Numerical Solver for
Non-Markovian Quantum State Diffusion* (`arXiv:2607.25427v1`).

## Main declarations

* Initial conditions: `dysonInsertedComponent_zero_zero`, `dysonComponent_zero_zero`,
  `dysonInsertedSolution_zero`, `nmqsdSolution_zero`, `dysonKernel_snoc_self`,
  `dysonInsertedComponent_snoc_self`, `continuousAuxState_snoc_self`.
* Volterra insertion: `dysonKernel_snoc_eq`, `hasVolterraDerivAt_dysonInsertedComponent_zero`,
  `hasVolterraDerivAt_dysonInsertedComponent_succ`, `hasVolterraDerivAt_continuousAuxState`,
  `hasVolterraDerivAt_nmqsdSolution`, `IsIteratedVolterraDeriv`,
  `isIteratedVolterraDeriv_nmqsdSolution`.
* Integer-indexed components: `dysonInsertedComponentInt`, `dysonComponentInt`,
  `hasVolterraDerivAt_dysonInsertedComponentInt`.

## Source correspondence & errata

Sections 2.1, 3.1, and Appendix A of `arXiv:2607.25427v1`. Source discrepancies: None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology VolterraCalculus
open scoped BigOperators ComplexConjugate ENNReal Nat

namespace Papers.arxiv_2607_25427

/-! ### 1. Base Cases and Insertion Initial Conditions -/

section InitialConditions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Zeroth-order `(0, 0)` Dyson component with `k` coupling insertions evaluates to the
time-ordered product of the inserted operators applied to `ψ₀`. -/
@[simp]
theorem dysonInsertedComponent_zero_zero [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (r : Fin k → ℝ) (t : ℝ) :
    dysonInsertedComponent L α z ψ₀ k r 0 0 t = (timeOrder (stochOpList L r)) ψ₀ := by
  have : IsEmpty (Fin (2 * 0)) := ⟨Fin.elim0⟩
  rw [dysonInsertedComponent_def, Fintype.sum_unique, orderedSimplexIntegral_zero,
    orderedSimplexIntegral_zero]; simp [List.append_nil]

/-- Zeroth-order `(0, 0)` physical Dyson component equals the initial state `ψ₀`. -/
@[simp]
theorem dysonComponent_zero_zero [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (t : ℝ) : dysonComponent L α z ψ₀ 0 0 t = ψ₀ := by
  rw [dysonComponent_eq_inserted, dysonInsertedComponent_zero_zero, stochOpList_zero,
    timeOrder_nil, one_apply_eq_self]

private lemma orderedSimplexIntegral_eq_zero_of_nonpos {d : ℕ} {t : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hd : 0 < d) (ht : t ≤ 0) (f : (Fin d → ℝ) → E) :
    orderedSimplexIntegral d t f = 0 := by
  have he : orderedSimplex d t = ∅ := eq_empty_iff_forall_notMem.2 fun r ⟨hp, hl, _⟩ ↦
    not_lt_of_ge ht ((hp ⟨0, hd⟩).trans (hl ⟨0, hd⟩))
  rw [orderedSimplexIntegral_def, he, setIntegral_empty]

private lemma dysonInsertedComponent_zero_time_of_ne [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (r : Fin k → ℝ) {p : ℕ × ℕ}
    (hp : p ≠ (0, 0)) : dysonInsertedComponent L α z ψ₀ k r p.1 p.2 0 = 0 := by
  rw [dysonInsertedComponent_def]; refine Finset.sum_eq_zero fun _ _ ↦ ?_
  rcases Nat.eq_zero_or_pos p.1 with h | h
  · rw [h, orderedSimplexIntegral_zero]
    exact orderedSimplexIntegral_eq_zero_of_nonpos (E := H) (Nat.mul_pos two_pos
      (Nat.pos_of_ne_zero fun hm ↦ hp (Prod.ext h hm))) le_rfl _
  · exact orderedSimplexIntegral_eq_zero_of_nonpos (E := H) h le_rfl _

/-- At initial time `t = 0`, the `k`-inserted Dyson series evaluates to the time-ordered
product of the inserted operators applied to `ψ₀`. -/
@[simp]
theorem dysonInsertedSolution_zero [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (r : Fin k → ℝ) :
    dysonInsertedSolution L α z ψ₀ k r 0 = (timeOrder (stochOpList L r)) ψ₀ :=
  (dysonInsertedSolution_def _ _ _ _ _ _ _).trans <| tsum_eq_single (0, 0)
    (fun _ hp ↦ dysonInsertedComponent_zero_time_of_ne L α z ψ₀ k r hp) |>.trans
    (dysonInsertedComponent_zero_zero L α z ψ₀ k r 0)

/-- At initial time `t = 0`, the analytical Dyson solution equals the initial state `ψ₀`. -/
@[simp]
theorem nmqsdSolution_zero [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) : nmqsdSolution L α z ψ₀ 0 = ψ₀ := by
  rw [nmqsdSolution_eq_inserted, dysonInsertedSolution_zero, stochOpList_zero,
    timeOrder_nil, one_apply_eq_self]

/-- Commutation of a continuous `ℂ`-linear map with an ordered-simplex Bochner integral. -/
theorem clm_orderedSimplexIntegral_comp {d : ℕ} {t : ℝ} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] [CompleteSpace E₂] (T : E₁ →L[ℂ] E₂) {f : (Fin d → ℝ) → E₁}
    (hf : IntegrableOn f (orderedSimplex d t) volume) :
    T (orderedSimplexIntegral d t f) = orderedSimplexIntegral d t (fun x ↦ T (f x)) := by
  rw [orderedSimplexIntegral_def, orderedSimplexIntegral_def]
  exact ((T.restrictScalars ℝ).integral_comp_comm hf).symm

/-- Bochner integrability of the `dysonKernel` inner integrand on `orderedSimplex (2 * m) t`. -/
theorem integrableOn_dysonKernel_integrand [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (ψ₀ : H) {k n m : ℕ} (r : Fin k → ℝ) (P : Pairing m) {t : ℝ}
    (ht : 0 ≤ t) (hL : ContinuousOn L (Icc 0 t))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1}) (τ : Fin n → ℝ) :
    IntegrableOn (fun s' : Fin (2 * m) → ℝ ↦ ((-1 : ℂ) ^ m * pairingBathFactor α P s') •
      (timeOrder (stochOpList L r ++ stochOpList L τ ++ pairingOpList L P s')) ψ₀)
      (orderedSimplex (2 * m) t) volume := by
  have hfin : List.finRange (n + k) =
      (List.finRange n).map (Fin.castAdd k) ++ (List.finRange k).map (Fin.natAdd n) := by
    refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
    by_cases hi : i < n <;> [rw [List.getElem_append_left (by simp [hi])];
      rw [List.getElem_append_right (by simp [not_lt.1 hi])]] <;>
      [simp; (ext; simp [Nat.add_sub_of_le (not_lt.1 hi)])]
  have happ : stochOpList L (Fin.append τ r) = stochOpList L r ++ stochOpList L τ := by
    rw [stochOpList_def, stochOpList_def, stochOpList_def, hfin, List.reverse_append,
      List.map_append, ← List.map_reverse, ← List.map_reverse, List.map_map, List.map_map]
    congr 1 <;> refine List.map_congr_left fun _ _ ↦ ?_ <;> simp [Fin.append_left, Fin.append_right]
  have hint := integrableOn_dysonIntegrand L α (fun _ ↦ 0) ψ₀ (n + k) (Fin.append τ r) 0 m P ht
    hL hα continuousOn_const
  rw [IntegrableOn, ← Measure.prod_restrict, orderedSimplex_zero, Measure.restrict_univ,
    volume_pi, Measure.pi_of_empty (fun _ : Fin 0 ↦ volume) 0] at hint
  have h0 := hint.prod_right_ae; rw [ae_dirac_eq, eventually_pure] at h0
  simpa only [IntegrableOn, Finset.univ_eq_empty, Finset.prod_empty, mul_one, stochOpList_zero,
    List.append_nil, happ] using h0

/-- Appending the current time `s_k` to the insertion tuple factors `L s_k` out on the left of
`dysonKernel` when all existing stochastic and insertion times lie in `[0, s_k]`. -/
theorem dysonKernel_snoc_self [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (ψ₀ : H) (k : ℕ) (σ : Fin k → ℝ) (n m : ℕ) (P : Pairing m)
    {s_k : ℝ} (hs_k : 0 ≤ s_k) (hσ : ∀ i : Fin k, σ i ∈ Set.Icc 0 s_k)
    {τ : Fin n → ℝ} (hτ : ∀ j : Fin n, τ j ∈ Set.Icc 0 s_k) (hL : ContinuousOn L (Set.Icc 0 s_k))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1}) :
    dysonKernel L α ψ₀ (k + 1) (Fin.snoc σ s_k) n m P s_k τ =
      L s_k (dysonKernel L α ψ₀ k σ n m P s_k τ) := by
  rw [dysonKernel_def, dysonKernel_def, clm_orderedSimplexIntegral_comp (L s_k)
    (integrableOn_dysonKernel_integrand L α ψ₀ σ P hs_k hL hα τ), orderedSimplexIntegral_def]
  refine (setIntegral_congr_fun (measurableSet_orderedSimplex (2 * m) s_k) fun s' hs' ↦ ?_).symm
  rw [(L s_k).map_smul, stochOpList_snoc, List.cons_append, List.cons_append,
    timeOrder_cons_of_le s_k (L s_k) _ fun p hp ↦ ?_]
  · rfl
  · rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hpσ | hpτ
      · obtain ⟨i, rfl⟩ := mem_stochOpList L σ hpσ; exact (hσ i).2
      · obtain ⟨j, rfl⟩ := mem_stochOpList L τ hpτ; exact (hτ j).2
    · obtain ⟨i, rfl⟩ := mem_pairingOpList L P s' hp; exact (hs'.2.1 i).le

/-- Joint continuity of `τ ↦ (∏ j, z (τ j)^*) • dysonKernel ... v τ` on `[0, T]^n`. -/
theorem continuousOn_prod_dysonKernel [CompleteSpace H] {L : ℝ → H →L[ℂ] H}
    {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} (ψ₀ : H) {k n m : ℕ} (r : Fin k → ℝ) (P : Pairing m) {v T : ℝ}
    (hv : v ∈ Icc 0 T) (hr : ∀ a, r a ∈ Icc 0 T) (hL : ContinuousOn L (Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Icc 0 T)) : ContinuousOn (fun τ : Fin n → ℝ ↦
      (∏ j : Fin n, starRingEnd ℂ (z (τ j))) • dysonKernel L α ψ₀ k r n m P v τ)
      (pi univ fun _ : Fin n ↦ Icc 0 T) := by
  have hz_prod : ContinuousOn (fun τ : Fin n → ℝ ↦ ∏ j : Fin n, starRingEnd ℂ (z (τ j)))
      (pi univ fun _ : Fin n ↦ Icc 0 T) :=
    continuousOn_finsetProd Finset.univ fun j _ ↦ Complex.continuous_conj.continuousOn.comp
      (hz.comp (continuous_apply j).continuousOn fun _ hτ ↦ hτ j (mem_univ j))
      fun _ _ ↦ mem_univ _
  have hK : ContinuousOn (fun τ : Fin n → ℝ ↦ dysonKernel L α ψ₀ k r n m P v τ)
      (pi univ fun _ : Fin n ↦ Icc 0 T) :=
    (continuousOn_dysonKernel L α ψ₀ k n m P hv.1 hv.2 hL hα).comp
      (f := fun τ : Fin n → ℝ ↦ (r, τ)) (Continuous.prodMk_right r).continuousOn
      fun _ hτ ↦ ⟨fun a _ ↦ hr a, hτ⟩
  exact hz_prod.smul hK

/-- Appending the current time `s_k` to the insertion tuple factors `L s_k` out on the left of
`dysonInsertedComponent`. -/
theorem dysonInsertedComponent_snoc_self [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (σ : Fin k → ℝ) (n m : ℕ)
    {s_k : ℝ} (hs_k : 0 ≤ s_k) (hσ : ∀ i : Fin k, σ i ∈ Set.Icc 0 s_k)
    (hL : ContinuousOn L (Set.Icc 0 s_k))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 s_k)) :
    dysonInsertedComponent L α z ψ₀ (k + 1) (Fin.snoc σ s_k) n m s_k =
      L s_k (dysonInsertedComponent L α z ψ₀ k σ n m s_k) := by
  rw [dysonInsertedComponent_eq_kernel, dysonInsertedComponent_eq_kernel, map_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [clm_orderedSimplexIntegral_comp (L s_k) (((continuousOn_prod_dysonKernel ψ₀ σ P ⟨hs_k, le_rfl⟩
    hσ hL hα hz).integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
    (orderedSimplex_subset_Icc n s_k)), orderedSimplexIntegral_def]
  refine (setIntegral_congr_fun (measurableSet_orderedSimplex n s_k) fun τ hτ ↦ ?_).symm
  rw [(L s_k).map_smul, dysonKernel_snoc_self L α ψ₀ k σ n m P hs_k hσ
    (fun j ↦ orderedSimplex_subset_Icc n s_k hτ j (mem_univ j)) hL hα]

/-- Insertion initial condition for the continuous auxiliary hierarchy: initializing a new
auxiliary index at `t = s_k` inserts `L s_k` on the left of the lower-level auxiliary state. -/
theorem continuousAuxState_snoc_self [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (σ : Fin k → ℝ)
    {s_k : ℝ} (hs_k : 0 ≤ s_k) (hσ : ∀ i : Fin k, 0 ≤ σ i ∧ σ i ≤ s_k)
    (hL : ContinuousOn L (Set.Icc 0 s_k))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 s_k)) :
    continuousAuxState L α z ψ₀ (k + 1) (Fin.snoc σ s_k) s_k =
      L s_k (continuousAuxState L α z ψ₀ k σ s_k) := by
  rw [continuousAuxState_def, continuousAuxState_def, dysonInsertedSolution_def,
    dysonInsertedSolution_def, (L s_k).map_tsum
      (summable_dysonInsertedComponent L α z ψ₀ k σ hs_k hL hα hz)]
  exact tsum_congr fun p ↦ dysonInsertedComponent_snoc_self L α z ψ₀ k σ p.1 p.2 hs_k hσ hL hα hz

end InitialConditions

/-! ### 2. Volterra Functional Derivatives and Operator Insertion -/

section VolterraInsertion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Almost every coordinate tuple avoids a finite tuple `r : Fin k → ℝ` in all coordinates. -/
theorem ae_avoid_tuple {d k : ℕ} (r : Fin k → ℝ) :
    ∀ᵐ s' : Fin d → ℝ ∂volume, ∀ (i : Fin d) (a : Fin k), s' i ≠ r a := by
  rw [ae_iff, ← nonpos_iff_eq_zero]
  refine (measure_mono fun s' hs' ↦ ?_).trans (measure_iUnion_null fun i ↦
    measure_iUnion_null fun a ↦ volume_coord_eq_zero' i (r a)).le
  push Not at hs'; rcases hs' with ⟨i, a, h⟩; exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨a, h⟩⟩

/-- Almost every point in a measurable set `S` avoids a finite tuple `r : Fin k → ℝ`. -/
theorem ae_avoid_tuple_on {d k : ℕ} (r : Fin k → ℝ) (S : Set (Fin d → ℝ)) :
    ∀ᵐ s' : Fin d → ℝ ∂(volume.restrict S), ∀ (i : Fin d) (a : Fin k), s' i ≠ r a :=
  ae_mono Measure.restrict_le_self (ae_avoid_tuple r)

/-- Uniqueness of operators at coinciding timestamps in `stochOpList L r ++ stochOpList L τ ++
pairingOpList L Q s'` when `s'` is injective and disjoint from `r` and `τ`. -/
theorem eq_snd_stochOpList_pairing [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    {k n m : ℕ} (r : Fin k → ℝ) (τ : Fin n → ℝ) (Q : Pairing m) (s' : Fin (2 * m) → ℝ)
    (hs'_inj : Function.Injective s') (hr_disj : ∀ a i, r a ≠ s' i)
    (hτ_disj : ∀ j i, τ j ≠ s' i) :
    ∀ p ∈ stochOpList L r ++ stochOpList L τ ++ pairingOpList L Q s',
    ∀ q ∈ stochOpList L r ++ stochOpList L τ ++ pairingOpList L Q s', p.1 = q.1 → p.2 = q.2 := by
  have hL : ∀ p ∈ stochOpList L r ++ stochOpList L τ, p.2 = L p.1 := fun p hp ↦ by
    rcases List.mem_append.1 hp with hp | hp <;>
      [obtain ⟨_, rfl⟩ := mem_stochOpList L r hp; obtain ⟨_, rfl⟩ := mem_stochOpList L τ hp] <;> rfl
  have hdisj : ∀ p ∈ stochOpList L r ++ stochOpList L τ, ∀ q ∈ pairingOpList L Q s',
      p.1 ≠ q.1 := fun p hp q hq hpq ↦ by
    obtain ⟨i, rfl⟩ := mem_pairingOpList L Q s' hq
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨a, rfl⟩ := mem_stochOpList L r hp; exact hr_disj a i hpq
    · obtain ⟨j, rfl⟩ := mem_stochOpList L τ hp; exact hτ_disj j i hpq
  intro p hp q hq hpq
  rcases List.mem_append.1 hp with hp1 | hp2 <;> rcases List.mem_append.1 hq with hq1 | hq2
  · rw [hL p hp1, hL q hq1, hpq]
  · exact absurd hpq (hdisj p hp1 q hq2)
  · exact absurd hpq.symm (hdisj q hq1 p hp2)
  · obtain ⟨i₁, rfl⟩ := mem_pairingOpList L Q s' hp2
    obtain ⟨i₂, rfl⟩ := mem_pairingOpList L Q s' hq2; obtain rfl : i₁ = i₂ := hs'_inj hpq; rfl

/-- Moving one stochastic time `s` from `τ` to the insertion tuple `r` leaves `dysonKernel`
unchanged. -/
theorem dysonKernel_snoc_eq [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (ψ₀ : H) (k : ℕ) (r : Fin k → ℝ) (n m : ℕ) (P : Pairing m) (t s : ℝ) (τ : Fin n → ℝ) :
    dysonKernel L α ψ₀ k r (n + 1) m P t (Fin.snoc τ s) =
      dysonKernel L α ψ₀ (k + 1) (Fin.snoc r s) n m P t τ := by
  rw [dysonKernel_def, dysonKernel_def, orderedSimplexIntegral_def, orderedSimplexIntegral_def]
  refine setIntegral_congr_ae (measurableSet_orderedSimplex (2 * m) t) ?_
  filter_upwards [ae_avoid_tuple (d := 2 * m) r, ae_avoid_tuple (d := 2 * m) τ,
    ae_avoid_tuple (d := 2 * m) (fun _ : Fin 1 ↦ s)] with s' hne1 hne2 hne3 hs'
  have hperm1 : (stochOpList L r ++ stochOpList L (Fin.snoc τ s)).Perm
      (stochOpList L (Fin.snoc r s) ++ stochOpList L τ) := by
    rw [stochOpList_snoc, stochOpList_snoc, List.cons_append]; exact List.perm_middle
  congr 1; exact congrArg (fun T : H →L[ℂ] H ↦ T ψ₀) (timeOrder_perm_of_eq_snd
    (hperm1.append (List.Perm.refl (pairingOpList L P s')))
    (eq_snd_stochOpList_pairing L r (Fin.snoc τ s) P s' hs'.2.2.injective
      (fun a i h ↦ hne1 i a h.symm)
      (Fin.lastCases (fun i h ↦ hne3 i 0 (by simpa using h.symm))
        (fun j i h ↦ hne2 i j (by simpa using h.symm)))))

/-- For `n = 0`, `dysonInsertedComponent` is independent of `z` and therefore has zero Volterra
functional derivative. -/
theorem hasVolterraDerivAt_dysonInsertedComponent_zero [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (r : Fin k → ℝ) (m : ℕ) (t : ℝ) :
    HasVolterraDerivAt (fun z' ↦ dysonInsertedComponent L α z' ψ₀ k r 0 m t) z t (fun _ ↦ 0) := by
  have hconst : (fun z' : ℝ → ℂ ↦ dysonInsertedComponent L α z' ψ₀ k r 0 m t) =
      fun _ ↦ dysonInsertedComponent L α z ψ₀ k r 0 m t := funext fun _ ↦ by
    rw [dysonInsertedComponent_eq_kernel, dysonInsertedComponent_eq_kernel]; simp
  rw [hconst]; exact hasVolterraDerivAt_const _ z t

/-- Volterra functional differentiation of the `(n + 1, m)` Dyson component lowers the
stochastic order to `n` and inserts `L s` into the time-ordered product. -/
theorem hasVolterraDerivAt_dysonInsertedComponent_succ [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (r : Fin k → ℝ) (n m : ℕ)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hr : ∀ i : Fin k, r i ∈ Set.Icc 0 T) (hL : ContinuousOn L (Set.Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 T)) :
    HasVolterraDerivAt (fun z' ↦ dysonInsertedComponent L α z' ψ₀ k r (n + 1) m t) z t
      (fun s ↦ dysonInsertedComponent L α z ψ₀ (k + 1) (Fin.snoc r s) n m t) := by
  let zc : ℝ → ℂ := fun x ↦ z (max 0 (min t x))
  have hzc_cont : Continuous zc := (hz.mono (Icc_subset_Icc_right htT)).comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) fun x ↦
      ⟨le_max_left 0 _, max_le ht (min_le_left t x)⟩
  have hzc_eq : EqOn zc z (Icc 0 t) := fun x hx ↦ by
    dsimp only [zc]; rw [min_eq_right hx.2, max_eq_right hx.1]
  let K : (Fin (n + 1) → ℝ) → H :=
    fun τ ↦ ∑ P : Pairing m, dysonKernel L α ψ₀ k r (n + 1) m P t τ
  have hK_cont : ContinuousOn K (pi univ fun _ : Fin (n + 1) ↦ Icc 0 t) :=
    continuousOn_finsetSum Finset.univ fun P _ ↦
      (continuousOn_dysonKernel L α ψ₀ k (n + 1) m P ht htT hL hα).comp
        (f := fun τ : Fin (n + 1) → ℝ ↦ (r, τ)) (Continuous.prodMk_right r).continuousOn
        fun _ hτ ↦ ⟨fun i _ ↦ hr i, pi_mono (fun _ _ ↦ Icc_subset_Icc_right htT) hτ⟩
  let F_cube : (ℝ → ℂ) → H := fun z' ↦ (((n + 1)! : ℂ)⁻¹) •
    ∫ τ in pi univ (fun _ : Fin (n + 1) ↦ Icc 0 t),
      (∏ j : Fin (n + 1), starRingEnd ℂ (z' (τ j))) • K τ
  let g₁ : ℝ → H := fun s ↦ (((n + 1)! : ℂ)⁻¹) • (n + 1 : ℂ) •
    ∫ y in pi univ (fun _ : Fin n ↦ Icc 0 t), (∏ j : Fin n, starRingEnd ℂ (zc (y j))) •
      K (Fin.snoc y s)
  have hcube : HasVolterraDerivAt F_cube zc t g₁ :=
    (hasVolterraDerivAt_cubeMonomial_symm (K := K) ht hzc_cont hK_cont fun σ τ ↦
      Finset.sum_congr rfl fun P _ ↦ dysonKernel_symm L α ψ₀ k r (n + 1) m P t τ σ).const_smul
      (((n + 1)! : ℂ)⁻¹)
  let g₂ : ℝ → H := fun s ↦ dysonInsertedComponent L α z ψ₀ (k + 1) (Fin.snoc r s) n m t
  have hg_eq : EqOn g₁ g₂ (Icc 0 t) := fun s hs ↦ by
    have hrs : ∀ a : Fin (k + 1), (Fin.snoc r s : Fin (k + 1) → ℝ) a ∈ Icc 0 T :=
      Fin.lastCases (by simpa using ⟨hs.1, hs.2.trans htT⟩) (fun i ↦ by simpa using hr i)
    have hfac : (((n + 1)! : ℂ)⁻¹) * (n + 1 : ℂ) = (n ! : ℂ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm _ (n ! : ℂ)⁻¹, mul_assoc]; push_cast
      rw [inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n), mul_one]
    dsimp only [g₁, g₂]
    rw [smul_smul, hfac, dysonInsertedComponent_eq_cube L α z ψ₀ (k + 1) (Fin.snoc r s)
      n m ht htT hrs hL hα hz]
    refine congrArg (((n ! : ℂ)⁻¹) • ·) (setIntegral_congr_fun
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun y hy ↦ ?_)
    dsimp only [K]; rw [Finset.prod_congr rfl fun j _ ↦ by rw [hzc_eq (hy j (mem_univ j))],
      Finset.sum_congr rfl fun P _ ↦ dysonKernel_snoc_eq L α ψ₀ k r n m P t s y]
  have hg₂_cont : ContinuousOn g₂ (Icc 0 t) := hcube.continuousOn.congr hg_eq.symm
  refine ⟨hg₂_cont, fun η hη ↦
    ((hcube.congr_deriv ht hg₂_cont hg_eq).hasDerivAt hη).congr_of_eventuallyEq
      (Eventually.of_forall fun ε ↦ ?_)⟩
  have heq1 : dysonInsertedComponent L α (fun u ↦ z u + (ε : ℂ) * η u) ψ₀ k r (n + 1) m t =
      dysonInsertedComponent L α (fun u ↦ zc u + (ε : ℂ) * η u) ψ₀ k r (n + 1) m t := by
    rw [dysonInsertedComponent_eq_kernel, dysonInsertedComponent_eq_kernel]
    exact Finset.sum_congr rfl fun P _ ↦ setIntegral_congr_fun (measurableSet_orderedSimplex _ t)
      fun τ hτ ↦ congrArg (· • _) (Finset.prod_congr rfl fun j _ ↦ congrArg (starRingEnd ℂ)
        (congrArg (· + (ε : ℂ) * η (τ j))
          (hzc_eq (orderedSimplex_subset_Icc _ t hτ j (mem_univ j))).symm))
  exact heq1.trans (dysonInsertedComponent_eq_cube L α (fun u ↦ zc u + (ε : ℂ) * η u) ψ₀ k r
    (n + 1) m ht htT hr hL hα (hzc_cont.add (continuous_const.mul hη)).continuousOn)

/-- Summability of the double exponential Dyson majorant `c * (A^n / n!) * (B^m / m!)`. -/
theorem summable_dyson_majorant {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (c : ℝ) :
    Summable fun p : ℕ × ℕ ↦ c * (A ^ p.1 / (p.1 ! : ℝ)) * (B ^ p.2 / (p.2 ! : ℝ)) :=
  (((Real.summable_pow_div_factorial A).mul_of_nonneg (Real.summable_pow_div_factorial B)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left c).congr fun _ ↦ by ring

/-- Shifting summability by one index in the first coordinate when the `(0, m)` terms vanish. -/
theorem summable_shift_fst {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℕ × ℕ → E} (h0 : ∀ m, f (0, m) = 0)
    (hf : Summable fun q : ℕ × ℕ ↦ f (q.1 + 1, q.2)) : Summable f :=
  (Function.Injective.summable_iff (f := f) (fun _ _ h ↦ Prod.ext (Nat.succ.inj (Prod.mk.inj h).1)
    (Prod.mk.inj h).2) fun ⟨n, m⟩ hn ↦ match n with
      | 0 => h0 m | n' + 1 => absurd ⟨(n', m), rfl⟩ hn).1 hf

/-- Shifting `tsum` by one index in the first coordinate when the `(0, m)` terms vanish. -/
theorem tsum_shift_fst {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℕ × ℕ → E} (h0 : ∀ m, f (0, m) = 0) :
    (∑' q : ℕ × ℕ, f (q.1 + 1, q.2)) = ∑' p : ℕ × ℕ, f p :=
  Function.Injective.tsum_eq (fun _ _ h ↦ Prod.ext (Nat.succ.inj (Prod.mk.inj h).1)
    (Prod.mk.inj h).2) fun ⟨n, m⟩ hn ↦ match n with
      | 0 => absurd (h0 m) (Function.mem_support.1 hn) | n' + 1 => ⟨(n', m), rfl⟩

/-- Shifting summability by one index in the second coordinate when the `(n, 0)` terms vanish. -/
theorem summable_shift_snd {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℕ × ℕ → E} (h0 : ∀ n, f (n, 0) = 0)
    (hf : Summable fun q : ℕ × ℕ ↦ f (q.1, q.2 + 1)) : Summable f :=
  (Equiv.prodComm ℕ ℕ).summable_iff.1 <| summable_shift_fst h0 <|
    (Equiv.prodComm ℕ ℕ).summable_iff.2 hf

/-- Shifting `tsum` by one index in the second coordinate when the `(n, 0)` terms vanish. -/
theorem tsum_shift_snd {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℕ × ℕ → E} (h0 : ∀ n, f (n, 0) = 0) :
    (∑' q : ℕ × ℕ, f (q.1, q.2 + 1)) = ∑' p : ℕ × ℕ, f p :=
  ((Equiv.prodComm ℕ ℕ).tsum_eq (fun q : ℕ × ℕ ↦ f (q.1, q.2 + 1))).symm.trans <|
    (tsum_shift_fst (f := fun q : ℕ × ℕ ↦ f (q.2, q.1)) h0).trans ((Equiv.prodComm ℕ ℕ).tsum_eq f)

/-- Existence of uniform non-negative bounds `C_L, C_α, C_z` for continuous coefficients on
`[0, T]`. -/
theorem exists_dyson_bounds {L : ℝ → H →L[ℂ] H} {α : ℝ → ℝ → ℂ} {z : ℝ → ℂ} {T : ℝ}
    (hT : 0 ≤ T) (hL : ContinuousOn L (Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Icc 0 T)) :
    ∃ C_L C_α C_z : ℝ, 0 ≤ C_L ∧ 0 ≤ C_α ∧ 0 ≤ C_z ∧ (∀ x ∈ Icc 0 T, ‖L x‖ ≤ C_L) ∧
      (∀ u v : ℝ, 0 ≤ v → v ≤ u → u ≤ T → ‖α u v‖ ≤ C_α) ∧ (∀ x ∈ Icc 0 T, ‖z x‖ ≤ C_z) := by
  obtain ⟨C_L, hCL⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  obtain ⟨C_α, hCα_nn, hCα⟩ := exists_bound_triangle hT hα
  obtain ⟨C_z, hCz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  exact ⟨C_L, C_α, C_z, (norm_nonneg (L 0)).trans (hCL 0 ⟨le_rfl, hT⟩), hCα_nn,
    (norm_nonneg (z 0)).trans (hCz 0 ⟨le_rfl, hT⟩), hCL, hCα, hCz⟩

/-- Existence of an open neighborhood `(a₀, T)` containing `t` on which all insertion times `σ a`
remain strictly smaller than `u`. -/
theorem exists_strict_lower_bound {k : ℕ} (σ : Fin k → ℝ) {t T : ℝ}
    (ht : t ∈ Ioo 0 T) (hσ : ∀ a : Fin k, 0 ≤ σ a ∧ σ a < t) :
    ∃ a₀ : ℝ, 0 ≤ a₀ ∧ a₀ < t ∧ ∀ u ∈ Ioo a₀ T, ∀ a : Fin k, 0 ≤ σ a ∧ σ a < u := by
  let s_max : ℝ := if h : 0 < k then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ σ else 0
  refine ⟨max 0 s_max, le_max_left _ _, max_lt ht.1 ?_, fun u hu a ↦ ⟨(hσ a).1, ?_⟩⟩
  · dsimp only [s_max]; split_ifs with hk
    exacts [(Finset.sup'_lt_iff ⟨⟨0, hk⟩, Finset.mem_univ _⟩).2 fun a _ ↦ (hσ a).2, ht.1]
  · refine lt_of_le_of_lt ?_ ((le_max_right 0 s_max).trans_lt hu.1)
    dsimp only [s_max]; split_ifs with hk
    exacts [Finset.le_sup' σ (Finset.mem_univ a), Fin.elim0 ((Nat.eq_zero_of_not_pos hk) ▸ a)]

/-- Volterra functional differentiation of the level-`k` continuous auxiliary state
`continuousAuxState L α z ψ₀ k σ t` produces the level-`(k + 1)` auxiliary state
`s ↦ continuousAuxState L α z ψ₀ (k + 1) (Fin.snoc σ s) t`. -/
theorem hasVolterraDerivAt_continuousAuxState [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (σ : Fin k → ℝ)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hσ : ∀ i : Fin k, σ i ∈ Set.Icc 0 T) (hL : ContinuousOn L (Set.Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 T)) :
    HasVolterraDerivAt (fun z' ↦ continuousAuxState L α z' ψ₀ k σ t) z t
      (fun s ↦ continuousAuxState L α z ψ₀ (k + 1) (Fin.snoc σ s) t) := by
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ℕ × ℕ) := ⟨Nat.pairEquiv.symm⟩
  let F_p : ℕ × ℕ → (ℝ → ℂ) → H := fun p z' ↦ dysonInsertedComponent L α z' ψ₀ k σ p.1 p.2 t
  let g_p : ℕ × ℕ → (ℝ → ℂ) → ℝ → H
    | (0, _), _, _ => 0
    | (n + 1, m), z', s => dysonInsertedComponent L α z' ψ₀ (k + 1) (Fin.snoc σ s) n m t
  have hT : 0 ≤ T := ht.trans htT
  obtain ⟨C_L, C_α, C_z, hCL_nn, hCα_nn, hCz_nn, hCL, hCα, hCz⟩ := exists_dyson_bounds hT hL hα hz
  have hderiv : ∀ idx (η : ℝ → ℂ), Continuous η → ∀ ε : ℝ, |ε| ≤ 1 →
      HasVolterraDerivAt (F_p (e idx)) (fun r ↦ z r + (ε : ℂ) * η r) t
        (g_p (e idx) (fun r ↦ z r + (ε : ℂ) * η r)) := fun idx η hη _ _ ↦ by
    rcases hp : e idx with ⟨_ | n, m⟩
    · exact hasVolterraDerivAt_dysonInsertedComponent_zero L α _ ψ₀ k σ m t
    · exact hasVolterraDerivAt_dysonInsertedComponent_succ L α _ ψ₀ k σ n m ht htT hσ hL hα
        (hz.add (continuousOn_const.mul hη.continuousOn))
  have hF_sum : Summable (fun idx ↦ F_p (e idx) z) := (e.summable_iff (f := fun p ↦ F_p p z)).2
    (summable_dysonInsertedComponent L α z ψ₀ k σ ht
      (hL.mono (Icc_subset_Icc_right htT)) hα (hz.mono (Icc_subset_Icc_right htT)))
  have hg_bound : ∀ η : ℝ → ℂ, Continuous η → ∃ M : ℕ → ℝ, Summable M ∧ ∀ idx (ε : ℝ),
      |ε| ≤ 1 → ∀ s ∈ Icc 0 t, ‖g_p (e idx) (fun r ↦ z r + (ε : ℂ) * η r) s‖ ≤ M idx := by
    intro η hη; obtain ⟨C_η, hCη⟩ := isCompact_Icc.exists_bound_of_continuousOn hη.continuousOn
    have hCη_nn : 0 ≤ C_η := (norm_nonneg (η 0)).trans (hCη 0 ⟨le_rfl, hT⟩)
    let Mp : ℕ × ℕ → ℝ
      | (0, _) => 0
      | (n + 1, m) => ‖ψ₀‖ * C_L ^ (k + 1) * (((C_z + C_η) * C_L * T) ^ n / (n ! : ℝ)) *
          ((C_α * C_L ^ 2 * T ^ 2 / 2) ^ m / (m ! : ℝ))
    refine ⟨fun idx ↦ Mp (e idx), (e.summable_iff (f := Mp)).2 (summable_shift_fst (fun _ ↦ rfl)
      (summable_dyson_majorant (by positivity) (by positivity) _)), fun idx ε hε s hs ↦ ?_⟩
    rcases hp : e idx with ⟨_ | n, m⟩
    · simp [hp, g_p, Mp]
    · have hσs : ∀ a : Fin (k + 1), ‖L ((Fin.snoc σ s : Fin (k + 1) → ℝ) a)‖ ≤ C_L :=
        Fin.lastCases (by simpa using hCL s ⟨hs.1, hs.2.trans htT⟩)
          (fun i ↦ by simpa using hCL (σ i) (hσ i))
      have hzε : ∀ x ∈ Icc 0 T, ‖z x + (ε : ℂ) * η x‖ ≤ C_z + C_η := fun x hx ↦
        (norm_add_le _ _).trans <| by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact add_le_add (hCz x hx)
            ((mul_le_mul hε (hCη x hx) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      dsimp only; rw [hp]; exact norm_dysonInsertedComponent_le L α _ ψ₀ (k + 1) _ n m ht htT
        hCL_nn hCα_nn (add_nonneg hCz_nn hCη_nn) hσs hCL hCα hzε
  have htsum := hasVolterraDerivAt_tsum (F_n := fun idx ↦ F_p (e idx))
    (g_n := fun idx ↦ g_p (e idx)) ht hderiv hF_sum hg_bound
  have hF_eq : (fun z' ↦ ∑' idx, F_p (e idx) z') =
      fun z' ↦ continuousAuxState L α z' ψ₀ k σ t :=
    funext fun z' ↦ (e.tsum_eq fun p ↦ F_p p z').trans
      (by rw [continuousAuxState_def, dysonInsertedSolution_def])
  have hg_sum_eq : ∀ s, (∑' idx, g_p (e idx) z s) =
      continuousAuxState L α z ψ₀ (k + 1) (Fin.snoc σ s) t := fun s ↦ by
    rw [e.tsum_eq (fun p ↦ g_p p z s), continuousAuxState_def, dysonInsertedSolution_def]
    exact (tsum_shift_fst (f := fun p ↦ g_p p z s) (fun _ ↦ rfl)).symm
  rw [hF_eq] at htsum
  exact htsum.congr_deriv ht (htsum.continuousOn.congr fun s _ ↦ (hg_sum_eq s).symm)
    fun s _ ↦ hg_sum_eq s

/-- Volterra functional differentiation of the physical Dyson solution `nmqsdSolution` yields
the level-`1` continuous auxiliary state. -/
theorem hasVolterraDerivAt_nmqsdSolution [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hL : ContinuousOn L (Set.Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 T)) :
    HasVolterraDerivAt (fun z' ↦ nmqsdSolution L α z' ψ₀ t) z t
      (fun s ↦ continuousAuxState L α z ψ₀ 1 (Fin.snoc Fin.elim0 s) t) := by
  simpa only [continuousAuxState_empty] using hasVolterraDerivAt_continuousAuxState
    L α z ψ₀ 0 Fin.elim0 ht htT (fun i ↦ Fin.elim0 i) hL hα hz

/-- Inductive predicate asserting that `G : (Fin k → ℝ) → H` is the `k`-fold iterated Volterra
functional derivative of `F : (ℝ → ℂ) → H` at `z` on `[0, t]`. -/
def IsIteratedVolterraDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    (k : ℕ) → ((ℝ → ℂ) → E) → (ℝ → ℂ) → ℝ → ((Fin k → ℝ) → E) → Prop
  | 0, F, z, _, G => G Fin.elim0 = F z
  | k + 1, F, z, t, G =>
      ∃ G₀ : (ℝ → ℂ) → (Fin k → ℝ) → E,
        (∀ z', ContinuousOn z' (Set.Icc 0 t) → IsIteratedVolterraDeriv k F z' t (G₀ z')) ∧
        ∀ σ : Fin k → ℝ, (∀ i, σ i ∈ Set.Icc 0 t) →
          HasVolterraDerivAt (fun z' ↦ G₀ z' σ) z t (fun s ↦ G (Fin.snoc σ s))

/-- Zero-order unfolding of `IsIteratedVolterraDeriv`. -/
@[simp]
theorem isIteratedVolterraDeriv_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : (ℝ → ℂ) → E) (z : ℝ → ℂ) (t : ℝ) (G : (Fin 0 → ℝ) → E) :
    IsIteratedVolterraDeriv 0 F z t G ↔ G Fin.elim0 = F z := Iff.rfl

/-- Successor-order unfolding of `IsIteratedVolterraDeriv`. -/
theorem isIteratedVolterraDeriv_succ_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k : ℕ) (F : (ℝ → ℂ) → E) (z : ℝ → ℂ) (t : ℝ) (G : (Fin (k + 1) → ℝ) → E) :
    IsIteratedVolterraDeriv (k + 1) F z t G ↔
      ∃ G₀ : (ℝ → ℂ) → (Fin k → ℝ) → E,
        (∀ z', ContinuousOn z' (Set.Icc 0 t) → IsIteratedVolterraDeriv k F z' t (G₀ z')) ∧
        ∀ σ : Fin k → ℝ, (∀ i, σ i ∈ Set.Icc 0 t) →
          HasVolterraDerivAt (fun z' ↦ G₀ z' σ) z t (fun s ↦ G (Fin.snoc σ s)) := Iff.rfl

/-- Uniqueness of the `k`-fold iterated Volterra derivative on `[0, t]^k` for `t > 0`. -/
theorem IsIteratedVolterraDeriv.eqOn_pi_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {k : ℕ} {F : (ℝ → ℂ) → E} {z : ℝ → ℂ} {t : ℝ}
    {G₁ G₂ : (Fin k → ℝ) → E} (ht : 0 < t) (hz : ContinuousOn z (Set.Icc 0 t))
    (h₁ : IsIteratedVolterraDeriv k F z t G₁) (h₂ : IsIteratedVolterraDeriv k F z t G₂) :
    Set.EqOn G₁ G₂ (Set.pi Set.univ fun _ : Fin k ↦ Set.Icc 0 t) := by
  induction k generalizing z with
  | zero => intro σ _; rw [isIteratedVolterraDeriv_zero_iff] at h₁ h₂
            rw [Subsingleton.elim σ Fin.elim0, h₁, h₂]
  | succ k ih =>
    rcases (isIteratedVolterraDeriv_succ_iff ..).1 h₁ with ⟨G₀₁, hprev₁, hstep₁⟩
    rcases (isIteratedVolterraDeriv_succ_iff ..).1 h₂ with ⟨G₀₂, hprev₂, hstep₂⟩
    intro τ hτ; let σ : Fin k → ℝ := Fin.init τ
    have hσ : ∀ i : Fin k, σ i ∈ Icc 0 t := fun i ↦ hτ i.castSucc (mem_univ _)
    have hd₂ : HasVolterraDerivAt (fun z' ↦ G₀₁ z' σ) z t (fun u ↦ G₂ (Fin.snoc σ u)) :=
      ⟨(hstep₂ σ hσ).continuousOn, fun η hη ↦ ((hstep₂ σ hσ).hasDerivAt
        hη).congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ by
          have hzε : ContinuousOn (fun r ↦ z r + (ε : ℂ) * η r) (Icc 0 t) :=
            hz.add (continuousOn_const.mul hη.continuousOn)
          exact (ih hzε (hprev₂ _ hzε) (hprev₁ _ hzε) (fun i _ ↦ hσ i)).symm)⟩
    simpa only [σ, Fin.snoc_init_self] using
      (hstep₁ σ hσ).eqOn_Icc ht hd₂ (hτ (Fin.last k) (mem_univ _))

/-- The continuous auxiliary state `σ ↦ continuousAuxState L α z ψ₀ k σ t` is the `k`-fold
iterated Volterra functional derivative of `nmqsdSolution` on `[0, t]`. -/
theorem isIteratedVolterraDeriv_nmqsdSolution [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hL : ContinuousOn L (Set.Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 t)) :
    IsIteratedVolterraDeriv k (fun z' ↦ nmqsdSolution L α z' ψ₀ t) z t
      (fun σ ↦ continuousAuxState L α z ψ₀ k σ t) := by
  have hLt := hL.mono (Icc_subset_Icc_right htT)
  induction k generalizing z with
  | zero => rw [isIteratedVolterraDeriv_zero_iff, continuousAuxState_empty]
  | succ k ih => exact ⟨fun z' σ ↦ continuousAuxState L α z' ψ₀ k σ t, ih,
      fun σ hσ ↦ hasVolterraDerivAt_continuousAuxState L α z ψ₀ k σ ht le_rfl hσ hLt hα hz⟩

end VolterraInsertion

/-! ### 3. Integer-Indexed Dyson Components -/

section IntegerComponents

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Integer-indexed `k`-inserted Dyson component extending `dysonInsertedComponent` by `0`
whenever `n < 0` or `m < 0`. -/
def dysonInsertedComponentInt [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (r : Fin k → ℝ) (n m : ℤ) (t : ℝ) : H :=
  if n < 0 ∨ m < 0 then 0 else dysonInsertedComponent L α z ψ₀ k r n.toNat m.toNat t

/-- Definitional equation for `dysonInsertedComponentInt`. -/
theorem dysonInsertedComponentInt_def [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (r : Fin k → ℝ) (n m : ℤ) (t : ℝ) :
    dysonInsertedComponentInt L α z ψ₀ k r n m t = if n < 0 ∨ m < 0 then 0 else
      dysonInsertedComponent L α z ψ₀ k r n.toNat m.toNat t := by
  unfold dysonInsertedComponentInt; rfl

/-- Evaluation of `dysonInsertedComponentInt` at natural-number indices. -/
@[simp]
theorem dysonInsertedComponentInt_natCast [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (r : Fin k → ℝ) (n m : ℕ) (t : ℝ) :
    dysonInsertedComponentInt L α z ψ₀ k r (n : ℤ) (m : ℤ) t =
      dysonInsertedComponent L α z ψ₀ k r n m t :=
  (dysonInsertedComponentInt_def ..).trans <| ite_eq_right_iff.2 fun h ↦ by
    rcases h with h | h <;> exact absurd h (Int.natCast_nonneg _).not_gt

/-- Vanishing of `dysonInsertedComponentInt` when the first integer index is negative. -/
@[simp]
theorem dysonInsertedComponentInt_of_neg_left [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (r : Fin k → ℝ) {n : ℤ} (m : ℤ) (t : ℝ)
    (hn : n < 0) : dysonInsertedComponentInt L α z ψ₀ k r n m t = 0 :=
  dysonInsertedComponentInt_def L α z ψ₀ k r n m t ▸ ite_eq_left_iff.2 fun h ↦ absurd (.inl hn) h

/-- Vanishing of `dysonInsertedComponentInt` when the second integer index is negative. -/
@[simp]
theorem dysonInsertedComponentInt_of_neg_right [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (r : Fin k → ℝ) (n : ℤ) {m : ℤ} (t : ℝ)
    (hm : m < 0) : dysonInsertedComponentInt L α z ψ₀ k r n m t = 0 :=
  dysonInsertedComponentInt_def L α z ψ₀ k r n m t ▸ ite_eq_left_iff.2 fun h ↦ absurd (.inr hm) h

/-- Integer-indexed physical Dyson component extending `dysonComponent` by `0` whenever
`n < 0` or `m < 0`. -/
def dysonComponentInt [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (n m : ℤ) (t : ℝ) : H :=
  dysonInsertedComponentInt L α z ψ₀ 0 Fin.elim0 n m t

/-- Definitional equation for `dysonComponentInt`. -/
theorem dysonComponentInt_def [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (n m : ℤ) (t : ℝ) :
    dysonComponentInt L α z ψ₀ n m t =
      dysonInsertedComponentInt L α z ψ₀ 0 Fin.elim0 n m t := by unfold dysonComponentInt; rfl

/-- Evaluation of `dysonComponentInt` at natural-number indices. -/
@[simp]
theorem dysonComponentInt_natCast [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (n m : ℕ) (t : ℝ) :
    dysonComponentInt L α z ψ₀ (n : ℤ) (m : ℤ) t = dysonComponent L α z ψ₀ n m t := by
  rw [dysonComponentInt_def, dysonInsertedComponentInt_natCast, dysonComponent_eq_inserted]

/-- Vanishing of `dysonComponentInt` when the first integer index is negative. -/
@[simp]
theorem dysonComponentInt_of_neg_left [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) {n : ℤ} (m : ℤ) (t : ℝ) (hn : n < 0) :
    dysonComponentInt L α z ψ₀ n m t = 0 :=
  dysonComponentInt_def L α z ψ₀ n m t ▸ dysonInsertedComponentInt_of_neg_left _ _ _ _ _ _ _ _ hn

/-- Vanishing of `dysonComponentInt` when the second integer index is negative. -/
@[simp]
theorem dysonComponentInt_of_neg_right [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (n : ℤ) {m : ℤ} (t : ℝ) (hm : m < 0) :
    dysonComponentInt L α z ψ₀ n m t = 0 :=
  dysonComponentInt_def L α z ψ₀ n m t ▸ dysonInsertedComponentInt_of_neg_right _ _ _ _ _ _ _ _ hm

/-- Volterra functional derivative of the integer-indexed component
`z' ↦ dysonInsertedComponentInt L α z' ψ₀ k σ ((n : ℤ) + 1) ((m : ℤ) - 1) t`. -/
theorem hasVolterraDerivAt_dysonInsertedComponentInt [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (σ : Fin k → ℝ) (n m : ℕ)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hσ : ∀ i : Fin k, σ i ∈ Set.Icc 0 T) (hL : ContinuousOn L (Set.Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 T)) :
    HasVolterraDerivAt
      (fun z' ↦ dysonInsertedComponentInt L α z' ψ₀ k σ ((n : ℤ) + 1) ((m : ℤ) - 1) t) z t
      (fun s ↦ dysonInsertedComponentInt L α z ψ₀ (k + 1) (Fin.snoc σ s)
        (n : ℤ) ((m : ℤ) - 1) t) := by
  cases m with
  | zero =>
    simp only [dysonInsertedComponentInt_of_neg_right _ _ _ _ _ _ _ _
      (by omega : ((0 : ℕ) : ℤ) - 1 < 0)]
    exact hasVolterraDerivAt_zero z t
  | succ m' =>
    rw [show (((m' + 1 : ℕ) : ℤ) - 1) = (m' : ℤ) by omega,
      show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by omega]
    simp only [dysonInsertedComponentInt_natCast]
    exact hasVolterraDerivAt_dysonInsertedComponent_succ L α z ψ₀ k σ n m' ht htT hσ hL hα hz

end IntegerComponents

end Papers.arxiv_2607_25427
