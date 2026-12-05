module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Joye, Marco Merkli, "The contact
   temperature of arbitrary quantum states", arXiv:2606.31969 (v1),
   https://arxiv.org/abs/2606.31969. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31969.TruncatedThermometer

import PaperLib.InformationTheory.UnitaryDesign.HaarSecondMoment
import Mathlib.Algebra.Field.GeomSum
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Finite-Level Transition Matrix and Heat Flow Reduction

This module computes the exact finite-level transition matrix $[G_K(\beta)]_{jj'}$ of the
$K$-level truncated thermometer model from Joye and Merkli, *The contact temperature of arbitrary
quantum states* (`arXiv:2606.31969v1`), Appendix A.2, and proves that both uniform thermal
processes `(G)` and Haar-averaged random thermal processes `(R)` reduce to this transition matrix.

## Main declarations

- `truncatedTransitionMatrix`: finite-$K$ transition matrix $[G_K(\beta)]_{jj'}$.
- `truncatedHeatFlow_eq_of_uniform`, `haarExpectation_truncatedHeatFlow_eq`: reduction of the
  finite-level heat flow under `(G)` and `(R)` to `truncatedTransitionMatrix`.
- `lastIdx`, `val_lastIdx`, `last_lt_iff_energy_gap_lt`, `truncatedShellDegeneracy_ascending`,
  `truncatedShellDegeneracy_plateau`, `truncatedShellDegeneracy_descending`: shell degeneracy
  profile on the ascending, plateau, and descending regimes for $K > l_{d-1}$.
- `truncatedTransitionMatrix_eq_of_ne_zero`, `truncatedTransitionMatrix_zero`: closed-form
  formulas for $[G_K(\beta)]_{jj'}$ at $\beta \neq 0$ and $\beta = 0$.

## Source correspondence

Corresponds to Appendix A.2 of `arXiv:2606.31969v1` (shell degeneracies and finite-$K$ transition
matrix formulas for $\beta \neq 0$ and `\label{beta0}`).

## Formalization Notes

In Appendix A.2 of `arXiv:2606.31969v1`, the displayed $\beta = 0$ transition
matrix writes $K - (\varepsilon_d - \varepsilon_1) N$ for the plateau sum
$\sum_{\ell_d \le \ell \le K} 1$, omitting the $+ 1$ term. `truncatedTransitionMatrix_zero`
proves the exact formula with $K + 1 - (\varepsilon_{d-1} - \varepsilon_0) N$; see
`Papers.arxiv-2606.31969.Errata`.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix TensorProduct Topology
open Filter MeasureTheory

namespace Papers.arxiv_2606_31969

section TransitionMatrix

/-- Finite-$K$ transition matrix $[G_K(\beta)]_{jj'}$ of the truncated thermometer model. -/
def truncatedTransitionMatrix {d : ℕ} [NeZero d]
    (ε : Fin d → ℝ) (l : Fin d → ℕ) (N K : ℕ) (β : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j j' ↦
    (Real.exp (β * ε j') / truncatedPartition N K β) *
      ∑ ℓ ∈ Finset.Icc (l (max j j')) (l (min j j') + K),
        ((truncatedShellDegeneracy l K ℓ : ℝ)⁻¹) *
          Real.exp (-β * (ε 0 + (ℓ : ℝ) / (N : ℝ)))

/-- Definitional expansion of `truncatedTransitionMatrix`. -/
theorem truncatedTransitionMatrix_def {d : ℕ} [NeZero d]
    (ε : Fin d → ℝ) (l : Fin d → ℕ) (N K : ℕ) (β : ℝ) :
    truncatedTransitionMatrix ε l N K β =
      Matrix.of fun j j' ↦
        (Real.exp (β * ε j') / truncatedPartition N K β) *
          ∑ ℓ ∈ Finset.Icc (l (max j j')) (l (min j j') + K),
            ((truncatedShellDegeneracy l K ℓ : ℝ)⁻¹) *
              Real.exp (-β * (ε 0 + (ℓ : ℝ) / (N : ℝ))) := by
  rfl

/-- Entrywise evaluation of `truncatedTransitionMatrix`. -/
@[simp, grind =]
theorem truncatedTransitionMatrix_apply {d : ℕ} [NeZero d]
    (ε : Fin d → ℝ) (l : Fin d → ℕ) (N K : ℕ) (β : ℝ) (j j' : Fin d) :
    truncatedTransitionMatrix ε l N K β j j' =
      (Real.exp (β * ε j') / truncatedPartition N K β) *
        ∑ ℓ ∈ Finset.Icc (l (max j j')) (l (min j j') + K),
          ((truncatedShellDegeneracy l K ℓ : ℝ)⁻¹) *
            Real.exp (-β * (ε 0 + (ℓ : ℝ) / (N : ℝ))) := by
  rfl

private lemma sum_shell_terms_eq_truncatedTransitionMatrix {d : ℕ} [NeZero d]
    (ε : Fin d → ℝ) {l : Fin d → ℕ} (hl : StrictMono l) {N : ℕ} (hN : 0 < N)
    (hcomm : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / (N : ℝ))
    (K : ℕ) (β : ℝ) (j j' : Fin d) :
    (∑ k : Fin (K + 1), ∑ k' : Fin (K + 1),
      (Real.exp (-β * (k' : ℝ) / (N : ℝ)) / truncatedPartition N K β) *
        (if l j + k.1 = l j' + k'.1 then
          (truncatedShellDegeneracy l K (l j + k.1) : ℝ)⁻¹ else 0)) =
      truncatedTransitionMatrix ε l N K β j j' := by
  rw [truncatedTransitionMatrix_apply]
  have hmax : l (max j j') = max (l j) (l j') := hl.monotone.map_max
  have hmin : l (min j j') = min (l j) (l j') := hl.monotone.map_min
  rw [hmax, hmin, Finset.mul_sum]
  have hdouble : (∑ k : Fin (K + 1), ∑ k' : Fin (K + 1),
      (Real.exp (-β * (k' : ℝ) / (N : ℝ)) / truncatedPartition N K β) *
        (if l j + k.1 = l j' + k'.1 then
          (truncatedShellDegeneracy l K (l j + k.1) : ℝ)⁻¹ else 0)) =
      ∑ ℓ ∈ Finset.Icc (max (l j) (l j')) (min (l j) (l j') + K),
        (Real.exp (-β * (((ℓ - l j' : ℕ) : ℝ)) / (N : ℝ)) / truncatedPartition N K β) *
          (truncatedShellDegeneracy l K ℓ : ℝ)⁻¹ := by
    have h1 : ∀ k : Fin (K + 1), (∑ k' : Fin (K + 1),
        (Real.exp (-β * (k' : ℝ) / (N : ℝ)) / truncatedPartition N K β) *
          (if l j + k.1 = l j' + k'.1 then
            (truncatedShellDegeneracy l K (l j + k.1) : ℝ)⁻¹ else 0)) =
        if l j' ≤ l j + k.1 ∧ l j + k.1 ≤ l j' + K then
          (Real.exp (-β * (((l j + k.1 - l j' : ℕ) : ℝ)) / (N : ℝ)) /
            truncatedPartition N K β) *
            (truncatedShellDegeneracy l K (l j + k.1) : ℝ)⁻¹
        else 0 := fun k ↦ by
      by_cases hk : l j' ≤ l j + k.1 ∧ l j + k.1 ≤ l j' + K
      · rw [ite_eq_left hk]
        let k'₀ : Fin (K + 1) := ⟨l j + k.1 - l j', by omega⟩
        rw [Finset.sum_eq_single k'₀]
        · have heq : l j + k.1 = l j' + k'₀.1 := by dsimp [k'₀]; omega
          rw [ite_eq_left heq]
        · intro k' _ hk'
          have hne : l j + k.1 ≠ l j' + k'.1 := fun h ↦ hk' (Fin.ext (by dsimp [k'₀]; omega))
          rw [ite_eq_right hne, mul_zero]
        · intro hk'₀; exact (hk'₀ (Finset.mem_univ k'₀)).elim
      · rw [ite_eq_right hk]
        refine Finset.sum_eq_zero fun k' _ ↦ ?_
        have hne : l j + k.1 ≠ l j' + k'.1 := fun h ↦ hk ⟨by omega, by have := k'.isLt; omega⟩
        rw [ite_eq_right hne, mul_zero]
    simp_rw [h1, ← Finset.sum_filter]
    refine Finset.sum_bij'
      (fun k _ ↦ l j + k.1)
      (fun ℓ hℓ ↦ ⟨ℓ - l j, by have := Finset.mem_Icc.mp hℓ; omega⟩)
      (fun k hk ↦ by
        have hk' := (Finset.mem_filter.mp hk).2
        have hkl := k.isLt
        simp only [Finset.mem_Icc]; omega)
      (fun ℓ hℓ ↦ by
        have hmem := Finset.mem_Icc.mp hℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun k _ ↦ Fin.ext (by dsimp; omega))
      (fun ℓ hℓ ↦ by have := Finset.mem_Icc.mp hℓ; dsimp; omega)
      (fun _ _ ↦ rfl)
  rw [hdouble]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hmem : l j' ≤ ℓ := le_trans (le_max_right _ _) (Finset.mem_Icc.mp hℓ).1
  have hcast : ((ℓ - l j' : ℕ) : ℝ) = (ℓ : ℝ) - (l j' : ℝ) := Nat.cast_sub hmem
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hexp : Real.exp (β * ε j') * Real.exp (-β * (ε 0 + (ℓ : ℝ) / (N : ℝ))) =
      Real.exp (-β * (((ℓ - l j' : ℕ) : ℝ)) / (N : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    rw [hcomm j', hcast]
    field_simp [hN0]
    ring
  rw [← hexp]
  ring

/-- Heat flow reduction under assumption `(G)`: for any uniform thermal process `U`,
`truncatedHeatFlow` reduces to the finite-$K$ transition matrix formula. -/
theorem truncatedHeatFlow_eq_of_uniform {d : ℕ} [NeZero d]
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    {ε : Fin d → ℝ} (hε : StrictMono ε)
    {l : Fin d → ℕ} (hl : StrictMono l) {N : ℕ} (hN : 0 < N)
    (hcomm : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / (N : ℝ))
    (K : ℕ)
    (U : (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin (K + 1))))
    (hU : IsUniformTruncatedThermalProcess ψA ε l N K U)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) (β : ℝ) :
    truncatedHeatFlow ψA ε N K U ρ β =
      ∑ j : Fin d, ∑ j' : Fin d,
        ε j * truncatedTransitionMatrix ε l N K β j j' * RCLike.re (ρ j' j') -
        ∑ j : Fin d, ε j * RCLike.re (ρ j j) := by
  rw [isUniformTruncatedThermalProcess_iff] at hU
  rcases hU with ⟨hU_comm, hU_prob⟩
  rw [truncatedHeatFlow_eq_sum_of_commute ψA hε l hN hcomm K U hU_comm hρ β]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  have hprob : ∀ k k',
      ‖⟪truncatedJointBasis ψA K (j, k), U (truncatedJointBasis ψA K (j', k'))⟫_ℂ‖ ^ 2 =
        if l j + k.1 = l j' + k'.1 then
          (truncatedShellDegeneracy l K (l j + k.1) : ℝ)⁻¹
        else 0 := fun k k' ↦ by
    by_cases hjk : l j + k.1 = l j' + k'.1
    · rw [ite_eq_left hjk]
      exact hU_prob (l j + k.1) ⟨(j, k), rfl⟩ ⟨(j', k'), hjk.symm⟩
    · rw [ite_eq_right hjk,
        inner_truncatedJointBasis_U_eq_zero_of_ne ψA ε l hN hcomm K U hU_comm hjk]
      simp
  simp_rw [hprob, sum_shell_terms_eq_truncatedTransitionMatrix ε hl hN hcomm K β j j']

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hadd := (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    refine hadd.congr (Eventually.of_forall fun ω ↦ ?_)
    simp [Finset.sum_insert has]

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))]

private lemma integrable_blockShellMatrix_normSq {d : ℕ} (l : Fin d → ℕ) (K : ℕ)
    (p q : Fin d × Fin (K + 1)) :
    Integrable
      (fun V : ∀ ℓ : TruncatedActiveShell l K,
          Matrix.unitaryGroup (TruncatedShellIdx l K ℓ.1) ℂ ↦
        ‖blockShellMatrix l K V p q‖ ^ 2)
      (haarShellMeasure l K) := by
  by_cases hpq : l p.1 + p.2.1 = l q.1 + q.2.1
  · set ℓ : TruncatedActiveShell l K := ⟨l p.1 + p.2.1, mem_truncatedActiveShellFinset_self l K p⟩
    let p' : TruncatedShellIdx l K ℓ.1 := ⟨p, rfl⟩
    let q' : TruncatedShellIdx l K ℓ.1 := ⟨q, hpq.symm⟩
    let g : Matrix.unitaryGroup (TruncatedShellIdx l K ℓ.1) ℂ → ℝ := fun M ↦
      ‖(M : Matrix (TruncatedShellIdx l K ℓ.1) (TruncatedShellIdx l K ℓ.1) ℂ) p' q'‖ ^ 2
    have hg_cont : Continuous g := (continuous_subtype_val.matrix_elem p' q').norm.pow 2
    have hfun : (fun V : ∀ ℓ' : TruncatedActiveShell l K,
          Matrix.unitaryGroup (TruncatedShellIdx l K ℓ'.1) ℂ ↦
        ‖blockShellMatrix l K V p q‖ ^ 2) = fun V ↦ g (V ℓ) :=
      funext fun V ↦ by rw [blockShellMatrix_apply_eq l K V ℓ p' q']
    rw [hfun]
    have hmeas : Measurable (fun V : ∀ ℓ' : TruncatedActiveShell l K,
        Matrix.unitaryGroup (TruncatedShellIdx l K ℓ'.1) ℂ ↦ g (V ℓ)) :=
      hg_cont.measurable.comp (measurable_pi_apply ℓ)
    obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image hg_cont.norm.continuousOn
    exact Integrable.of_bound hmeas.aestronglyMeasurable C
      (Eventually.of_forall fun V ↦ hC ⟨V ℓ, Set.mem_univ _, rfl⟩)
  · simp [blockShellMatrix_apply_of_ne l K _ hpq]

/-- Heat flow expectation under assumption `(R)`: averaging over independent Haar-distributed
unitaries on each total-energy shell yields the exact same transition-matrix formula as `(G)`. -/
theorem haarExpectation_truncatedHeatFlow_eq {d : ℕ} [NeZero d]
    (ψA : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    {ε : Fin d → ℝ} (hε : StrictMono ε)
    {l : Fin d → ℕ} (hl : StrictMono l) {N : ℕ} (hN : 0 < N)
    (hcomm : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / (N : ℝ))
    (K : ℕ)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix) (β : ℝ) :
    (∫ V, truncatedHeatFlow ψA ε N K (blockShellUnitary ψA l K V) ρ β
      ∂haarShellMeasure l K) =
      ∑ j : Fin d, ∑ j' : Fin d,
        ε j * truncatedTransitionMatrix ε l N K β j j' * RCLike.re (ρ j' j') -
        ∑ j : Fin d, ε j * RCLike.re (ρ j j) := by
  have hpt : ∀ V, truncatedHeatFlow ψA ε N K (blockShellUnitary ψA l K V) ρ β =
      ∑ j : Fin d, ∑ j' : Fin d,
        ε j * (∑ k : Fin (K + 1), ∑ k' : Fin (K + 1),
          (Real.exp (-β * (k' : ℝ) / (N : ℝ)) / truncatedPartition N K β) *
            ‖blockShellMatrix l K V (j, k) (j', k')‖ ^ 2) *
          RCLike.re (ρ j' j') -
        ∑ j : Fin d, ε j * RCLike.re (ρ j j) := fun V ↦ by
    rw [truncatedHeatFlow_eq_sum_of_commute ψA hε l hN hcomm K (blockShellUnitary ψA l K V)
      (blockShellUnitary_commute_truncatedJointHamiltonian ψA ε l hcomm K V) hρ β]
    simp_rw [inner_truncatedJointBasis_blockShellUnitary]
  simp_rw [hpt]
  have hint_inner : ∀ (j j' : Fin d) (k k' : Fin (K + 1)), Integrable
      (fun V : ∀ ℓ : TruncatedActiveShell l K,
          Matrix.unitaryGroup (TruncatedShellIdx l K ℓ.1) ℂ ↦
        (Real.exp (-β * (k' : ℝ) / (N : ℝ)) / truncatedPartition N K β) *
          ‖blockShellMatrix l K V (j, k) (j', k')‖ ^ 2)
      (haarShellMeasure l K) := fun j j' k k' ↦
    (integrable_blockShellMatrix_normSq l K (j, k) (j', k')).const_mul _
  have hint_outer : ∀ j j', Integrable
      (fun V : ∀ ℓ : TruncatedActiveShell l K,
          Matrix.unitaryGroup (TruncatedShellIdx l K ℓ.1) ℂ ↦
        ε j * (∑ k : Fin (K + 1), ∑ k' : Fin (K + 1),
          (Real.exp (-β * (k' : ℝ) / (N : ℝ)) / truncatedPartition N K β) *
            ‖blockShellMatrix l K V (j, k) (j', k')‖ ^ 2) *
          RCLike.re (ρ j' j'))
      (haarShellMeasure l K) := fun j j' ↦
    ((integrable_finset_sum_fun _ fun k _ ↦
      integrable_finset_sum_fun _ fun k' _ ↦ hint_inner j j' k k').const_mul _).mul_const _
  rw [integral_sub (integrable_finset_sum_fun _ fun j _ ↦
    integrable_finset_sum_fun _ fun j' _ ↦ hint_outer j j') (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  congr 1
  rw [integral_finset_sum_fun _ fun j _ ↦ integrable_finset_sum_fun _ fun j' _ ↦ hint_outer j j']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finset_sum_fun _ fun j' _ ↦ hint_outer j j']
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [integral_mul_const, integral_const_mul,
    integral_finset_sum_fun _ fun k _ ↦ integrable_finset_sum_fun _ fun k' _ ↦ hint_inner j j' k k']
  congr 2
  rw [← sum_shell_terms_eq_truncatedTransitionMatrix ε hl hN hcomm K β j j']
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finset_sum_fun _ fun k' _ ↦ hint_inner j j' k k']
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  by_cases hjk : l j + k.1 = l j' + k'.1
  · rw [ite_eq_left hjk]
    let ℓ : TruncatedActiveShell l K :=
      ⟨l j + k.1, mem_truncatedActiveShellFinset_self l K (j, k)⟩
    let p' : TruncatedShellIdx l K ℓ.1 := ⟨(j, k), rfl⟩
    let q' : TruncatedShellIdx l K ℓ.1 := ⟨(j', k'), hjk.symm⟩
    let g : Matrix.unitaryGroup (TruncatedShellIdx l K ℓ.1) ℂ → ℝ := fun M ↦ ‖M.1 p' q'‖ ^ 2
    have hg : AEStronglyMeasurable g
        (TauCeti.haarProb (Matrix.unitaryGroup (TruncatedShellIdx l K ℓ.1) ℂ)) :=
      ((continuous_subtype_val.matrix_elem p' q').norm.pow 2).aestronglyMeasurable
    have hfun : (fun V : ∀ ℓ' : TruncatedActiveShell l K,
          Matrix.unitaryGroup (TruncatedShellIdx l K ℓ'.1) ℂ ↦
        ‖blockShellMatrix l K V (j, k) (j', k')‖ ^ 2) = fun V ↦ g (V ℓ) :=
      funext fun V ↦ by rw [blockShellMatrix_apply_eq l K V ℓ p' q']
    have : Nonempty (TruncatedShellIdx l K ℓ.1) := ⟨p'⟩
    rw [hfun, haarShellMeasure_def, MeasureTheory.integral_comp_eval hg]
    exact (Matrix.integral_haarProb_unitaryGroup_normSq p' q').trans
      (by rw [truncatedShellDegeneracy_def])
  · rw [ite_eq_right hjk]
    have hzero : ∀ V, ‖blockShellMatrix l K V (j, k) (j', k')‖ ^ 2 = 0 := fun V ↦ by
      rw [blockShellMatrix_apply_of_ne l K V hjk]; simp
    simp_rw [hzero]; simp

/-- Last index $d - 1$ of `Fin d` when `[NeZero d]`. -/
def lastIdx (d : ℕ) [NeZero d] : Fin d :=
  ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩

/-- Definitional expansion of `lastIdx`. -/
theorem lastIdx_def (d : ℕ) [NeZero d] :
    lastIdx d = ⟨d - 1, Nat.sub_lt (NeZero.pos d) Nat.one_pos⟩ := by
  rfl

/-- Underlying natural-number value of `lastIdx d`. -/
@[simp, grind =]
theorem val_lastIdx (d : ℕ) [NeZero d] : (lastIdx d).1 = d - 1 := by
  rw [lastIdx_def]

/-- Equivalence between the large-bath condition $K > l_{d-1}$ and $K / N > \varepsilon_{d-1} -
\varepsilon_0$. -/
theorem last_lt_iff_energy_gap_lt {d : ℕ} [NeZero d]
    (ε : Fin d → ℝ) (l : Fin d → ℕ) {N : ℕ} (hN : 0 < N)
    (hcomm : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / (N : ℝ)) (K : ℕ) :
    l (lastIdx d) < K ↔ ε (lastIdx d) - ε 0 < (K : ℝ) / (N : ℝ) := by
  rw [hcomm (lastIdx d), add_sub_cancel_left, div_lt_div_iff_of_pos_right (by positivity)]
  exact Nat.cast_lt.symm

private lemma truncatedShellDegeneracy_eq_card_filter {d : ℕ} (l : Fin d → ℕ) (K ℓ : ℕ) :
    truncatedShellDegeneracy l K ℓ =
      (Finset.univ.filter fun i : Fin d ↦ l i ≤ ℓ ∧ ℓ ≤ l i + K).card := by
  let S := Finset.univ.filter fun i : Fin d ↦ l i ≤ ℓ ∧ ℓ ≤ l i + K
  rw [truncatedShellDegeneracy_def, ← Fintype.card_coe S]
  refine Fintype.card_of_bijective
    (f := fun p : TruncatedShellIdx l K ℓ ↦ (⟨p.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨by have := p.2; omega, by have := p.2; have := p.1.2.isLt; omega⟩⟩⟩ : S)) ⟨?_, ?_⟩
  · intro p q hpq
    have hi : p.1.1 = q.1.1 := congrArg Subtype.val hpq
    have hk : p.1.2 = q.1.2 := Fin.ext (by
      have hp2 := p.2; have hq2 := q.2; rw [hi] at hp2; omega)
    exact Subtype.ext (Prod.ext hi hk)
  · intro i
    have hi := (Finset.mem_filter.mp i.2).2
    exact ⟨⟨(i.1, ⟨ℓ - l i.1, by omega⟩), by dsimp; omega⟩, Subtype.ext rfl⟩

/-- Ascending shell degeneracy: for $l_s \le \ell < l_{s+1}$ with $l_{d-1} < K$, $g_\ell = s + 1$.
-/
theorem truncatedShellDegeneracy_ascending {d : ℕ} [NeZero d]
    {l : Fin d → ℕ} (hl : StrictMono l) {K : ℕ} (hK : l (lastIdx d) < K)
    {s : Fin d} (hs : s.1 + 1 < d) {ℓ : ℕ} (hℓ1 : l s ≤ ℓ) (hℓ2 : ℓ < l ⟨s.1 + 1, hs⟩) :
    truncatedShellDegeneracy l K ℓ = s.1 + 1 := by
  rw [truncatedShellDegeneracy_eq_card_filter]
  have hfilter : (Finset.univ.filter fun i : Fin d ↦ l i ≤ ℓ ∧ ℓ ≤ l i + K) =
      Finset.univ.filter fun i : Fin d ↦ i.1 ≤ s.1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hi1, _⟩ ↦ ?_, fun his ↦ ?_⟩
    · by_contra hnot
      have hge : (⟨s.1 + 1, hs⟩ : Fin d) ≤ i := Fin.le_iff_val_le_val.mpr (by dsimp; omega)
      have hlge := hl.monotone hge
      omega
    · have hli : l i ≤ l s := hl.monotone (Fin.le_iff_val_le_val.mpr his)
      have hlast : l ⟨s.1 + 1, hs⟩ ≤ l (lastIdx d) :=
        hl.monotone (Fin.le_iff_val_le_val.mpr (by rw [val_lastIdx]; dsimp; omega))
      exact ⟨le_trans hli hℓ1, by omega⟩
  rw [hfilter, ← Finset.card_range (s.1 + 1)]
  exact Finset.card_bij (fun i _ ↦ i.1)
    (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩, rfl⟩)

/-- Plateau shell degeneracy: for $l_{d-1} \le \ell \le K$, $g_\ell = d$. -/
theorem truncatedShellDegeneracy_plateau {d : ℕ} [NeZero d]
    {l : Fin d → ℕ} (hl : StrictMono l) {K : ℕ}
    {ℓ : ℕ} (hℓ1 : l (lastIdx d) ≤ ℓ) (hℓ2 : ℓ ≤ K) :
    truncatedShellDegeneracy l K ℓ = d := by
  rw [truncatedShellDegeneracy_eq_card_filter]
  have hfilter : (Finset.univ.filter fun i : Fin d ↦ l i ≤ ℓ ∧ ℓ ≤ l i + K) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hli : l i ≤ l (lastIdx d) :=
      hl.monotone (Fin.le_iff_val_le_val.mpr (by have := i.isLt; rw [val_lastIdx]; omega))
    exact ⟨le_trans hli hℓ1, by omega⟩
  rw [hfilter, Finset.card_univ, Fintype.card_fin]

/-- Descending shell degeneracy: for $l_s + K < \ell \le l_{s+1} + K$ with $l_{d-1} < K$,
$g_\ell = d - 1 - s$. -/
theorem truncatedShellDegeneracy_descending {d : ℕ} [NeZero d]
    {l : Fin d → ℕ} (hl : StrictMono l) {K : ℕ} (hK : l (lastIdx d) < K)
    {s : Fin d} (hs : s.1 + 1 < d) {ℓ : ℕ}
    (hℓ1 : l s + K < ℓ) (hℓ2 : ℓ ≤ l ⟨s.1 + 1, hs⟩ + K) :
    truncatedShellDegeneracy l K ℓ = d - 1 - s.1 := by
  rw [truncatedShellDegeneracy_eq_card_filter]
  have hfilter : (Finset.univ.filter fun i : Fin d ↦ l i ≤ ℓ ∧ ℓ ≤ l i + K) =
      Finset.univ.filter fun i : Fin d ↦ s.1 + 1 ≤ i.1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hi2⟩ ↦ ?_, fun his ↦ ?_⟩
    · by_contra hnot
      have hlle := hl.monotone (Fin.le_iff_val_le_val.mpr (show i.1 ≤ s.1 by omega))
      omega
    · have hli : l i ≤ l (lastIdx d) :=
        hl.monotone (Fin.le_iff_val_le_val.mpr (by have := i.isLt; rw [val_lastIdx]; omega))
      have hge : l ⟨s.1 + 1, hs⟩ ≤ l i := hl.monotone (Fin.le_iff_val_le_val.mpr his)
      exact ⟨by omega, by omega⟩
  rw [hfilter, ← Finset.card_range (d - 1 - s.1)]
  exact Finset.card_bij (fun i _ ↦ i.1 - (s.1 + 1))
    (fun i hi ↦ Finset.mem_range.mpr (by
      have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega))
    (fun a ha b hb hab ↦ Fin.ext (by
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega))
    (fun k hk ↦ ⟨⟨k + (s.1 + 1), by have := Finset.mem_range.mp hk; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by simp⟩)

private lemma sum_Ico_disjoint_of_mono {a : ℕ → ℕ} (ha : Monotone a) (g : ℕ → ℝ)
    (m n : ℕ) (hmn : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, (∑ ℓ ∈ Finset.Ico (a k) (a (k + 1)), g ℓ) =
      ∑ ℓ ∈ Finset.Ico (a m) (a n), g ℓ := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [Finset.sum_Ico_succ_top hmk, ih,
      Finset.sum_Ico_consecutive g (ha hmk) (ha (Nat.le_succ k))]

private lemma finset_Ioc_eq_Ico_succ (a b : ℕ) :
    Finset.Ioc a b = Finset.Ico (a + 1) (b + 1) := by
  ext x; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega

private lemma sum_Ioc_disjoint_of_mono {a : ℕ → ℕ} (ha : Monotone a) (g : ℕ → ℝ)
    (m n : ℕ) (hmn : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, (∑ ℓ ∈ Finset.Ioc (a k) (a (k + 1)), g ℓ) =
      ∑ ℓ ∈ Finset.Ioc (a m) (a n), g ℓ := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [Finset.sum_Ico_succ_top hmk, ih, finset_Ioc_eq_Ico_succ, finset_Ioc_eq_Ico_succ,
      finset_Ioc_eq_Ico_succ]
    have h1 : a m ≤ a k := ha hmk
    have h2 : a k ≤ a (k + 1) := ha (Nat.le_succ k)
    exact Finset.sum_Ico_consecutive g (by omega) (by omega)

private lemma sum_Icc_shell_partition {d : ℕ} [NeZero d]
    {l : Fin d → ℕ} (hl : StrictMono l) (hl0 : l 0 = 0) {K : ℕ} (hK : l (lastIdx d) < K)
    (f : ℕ → ℝ) (j j' : Fin d) :
    (∑ ℓ ∈ Finset.Icc (l (max j j')) (l (min j j') + K),
      (truncatedShellDegeneracy l K ℓ : ℝ)⁻¹ * f ℓ) =
      (∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
        ((s.1 + 1 : ℝ)⁻¹) * ∑ ℓ ∈ Finset.Ico (l s) (l ⟨s.1 + 1, h.2⟩), f ℓ else 0) +
      ((d : ℝ)⁻¹) * ∑ ℓ ∈ Finset.Icc (l (lastIdx d)) K, f ℓ +
      (∑ s : Fin d, if h : s.1 < (min j j').1 then
        ((d - 1 - s.1 : ℝ)⁻¹) *
          ∑ ℓ ∈ Finset.Ioc (l s + K)
            (l ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩ + K),
            f ℓ else 0) := by
  set M := max j j'
  set m := min j j'
  have hM_le : l M ≤ l (lastIdx d) :=
    hl.monotone (Fin.le_iff_val_le_val.mpr (by have := M.isLt; rw [val_lastIdx]; omega))
  have hsplit1 : Finset.Icc (l M) (l m + K) =
      Finset.Icc (l M) K ∪ Finset.Ioc K (l m + K) := by
    ext ℓ; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj1 : Disjoint (Finset.Icc (l M) K) (Finset.Ioc K (l m + K)) := by
    rw [Finset.disjoint_left]; intro ℓ h1 h2
    rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
  have hsplit2 : Finset.Icc (l M) K =
      Finset.Ico (l M) (l (lastIdx d)) ∪ Finset.Icc (l (lastIdx d)) K := by
    ext ℓ; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj2 : Disjoint (Finset.Ico (l M) (l (lastIdx d))) (Finset.Icc (l (lastIdx d)) K) := by
    rw [Finset.disjoint_left]; intro ℓ h1 h2
    rw [Finset.mem_Ico] at h1; rw [Finset.mem_Icc] at h2; omega
  rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2]
  let lExt : ℕ → ℕ := fun k ↦ if hk : k < d then l ⟨k, hk⟩ else l (lastIdx d) + k
  have hlExt_mono : Monotone lExt := fun a b hab ↦ by
    by_cases ha : a < d <;> by_cases hb : b < d
    · simp only [lExt, ha, hb, ↓reduceDIte]; exact hl.monotone (Fin.le_iff_val_le_val.mpr hab)
    · simp only [lExt, ha, hb, ↓reduceDIte]
      have hla : l ⟨a, ha⟩ ≤ l (lastIdx d) :=
        hl.monotone (Fin.le_iff_val_le_val.mpr (by rw [val_lastIdx]; dsimp; omega))
      omega
    · omega
    · simp only [lExt, ha, hb, ↓reduceDIte]; omega
  have hpart1 : (∑ ℓ ∈ Finset.Ico (l M) (l (lastIdx d)),
      (truncatedShellDegeneracy l K ℓ : ℝ)⁻¹ * f ℓ) =
      ∑ s : Fin d, if h : M.1 ≤ s.1 ∧ s.1 + 1 < d then
        ((s.1 + 1 : ℝ)⁻¹) * ∑ ℓ ∈ Finset.Ico (l s) (l ⟨s.1 + 1, h.2⟩), f ℓ else 0 := by
    have hIco_nat : ∑ s ∈ Finset.Ico M.1 (d - 1),
        (∑ ℓ ∈ Finset.Ico (lExt s) (lExt (s + 1)), (truncatedShellDegeneracy l K ℓ : ℝ)⁻¹ * f ℓ) =
        ∑ ℓ ∈ Finset.Ico (l M) (l (lastIdx d)), (truncatedShellDegeneracy l K ℓ : ℝ)⁻¹ * f ℓ := by
      have h0 := sum_Ico_disjoint_of_mono hlExt_mono
        (fun ℓ ↦ (truncatedShellDegeneracy l K ℓ : ℝ)⁻¹ * f ℓ) M.1 (d - 1)
        (by have := M.isLt; omega)
      have haM : lExt M.1 = l M := by simp [lExt, M.isLt]
      have had : lExt (d - 1) = l (lastIdx d) := by
        simp [lExt, Nat.sub_lt (NeZero.pos d) Nat.one_pos, lastIdx_def]
      rwa [haM, had] at h0
    rw [← hIco_nat]
    have hdite1 : ∀ s : Fin d, (if h : M.1 ≤ s.1 ∧ s.1 + 1 < d then
        ((s.1 + 1 : ℝ)⁻¹) * ∑ ℓ ∈ Finset.Ico (l s) (l ⟨s.1 + 1, h.2⟩), f ℓ else 0) =
        if M.1 ≤ s.1 ∧ s.1 + 1 < d then
          ((s.1 + 1 : ℝ)⁻¹) * ∑ ℓ ∈ Finset.Ico (lExt s.1) (lExt (s.1 + 1)), f ℓ else 0 :=
      fun s ↦ by
        by_cases h : M.1 ≤ s.1 ∧ s.1 + 1 < d
        · rw [dite_eq_left h, ite_eq_left h]; simp [lExt, s.isLt, h.2]
        · rw [dite_eq_right h, ite_eq_right h]
    have hfin_sum : (∑ s : Fin d, if h : M.1 ≤ s.1 ∧ s.1 + 1 < d then
        ((s.1 + 1 : ℝ)⁻¹) * ∑ ℓ ∈ Finset.Ico (l s) (l ⟨s.1 + 1, h.2⟩), f ℓ else 0) =
        ∑ s ∈ Finset.Ico M.1 (d - 1),
          ((s + 1 : ℝ)⁻¹) * ∑ ℓ ∈ Finset.Ico (lExt s) (lExt (s + 1)), f ℓ := by
      simp_rw [hdite1, ← Finset.sum_filter]
      exact Finset.sum_bij'
        (fun s _ ↦ s.1)
        (fun s hs ↦ ⟨s, by have := (Finset.mem_Ico.mp hs).2; have := NeZero.pos d; omega⟩)
        (fun s hs ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hs).2.1,
          by have := (Finset.mem_filter.mp hs).2.2; omega⟩)
        (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨(Finset.mem_Ico.mp hs).1, by dsimp; have := (Finset.mem_Ico.mp hs).2; omega⟩⟩)
        (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    rw [hfin_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' := Finset.mem_Ico.mp hs
    have hd_pos := NeZero.pos d
    have hs1 : s < d := by omega
    have hs2 : s + 1 < d := by omega
    simp only [lExt, hs1, hs2, ↓reduceDIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ' := Finset.mem_Ico.mp hℓ
    rw [truncatedShellDegeneracy_ascending hl hK hs2 hℓ'.1 hℓ'.2]
    push_cast; rfl
  have hpart2 : (∑ ℓ ∈ Finset.Icc (l (lastIdx d)) K,
      (truncatedShellDegeneracy l K ℓ : ℝ)⁻¹ * f ℓ) =
      ((d : ℝ)⁻¹) * ∑ ℓ ∈ Finset.Icc (l (lastIdx d)) K, f ℓ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ hℓ ↦ by
      rw [truncatedShellDegeneracy_plateau hl (Finset.mem_Icc.mp hℓ).1 (Finset.mem_Icc.mp hℓ).2]
  have hpart3 : (∑ ℓ ∈ Finset.Ioc K (l m + K),
      (truncatedShellDegeneracy l K ℓ : ℝ)⁻¹ * f ℓ) =
      ∑ s : Fin d, if h : s.1 < m.1 then
        ((d - 1 - s.1 : ℝ)⁻¹) *
          ∑ ℓ ∈ Finset.Ioc (l s + K)
            (l ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) m.isLt⟩ + K),
            f ℓ else 0 := by
    let lExtK : ℕ → ℕ := fun k ↦ lExt k + K
    have hlExtK_mono : Monotone lExtK := fun a b hab ↦ Nat.add_le_add_right (hlExt_mono hab) K
    have hIoc_nat : ∑ s ∈ Finset.Ico 0 m.1,
        (∑ ℓ ∈ Finset.Ioc (lExtK s) (lExtK (s + 1)), (truncatedShellDegeneracy l K ℓ : ℝ)⁻¹ * f ℓ) =
        ∑ ℓ ∈ Finset.Ioc K (l m + K), (truncatedShellDegeneracy l K ℓ : ℝ)⁻¹ * f ℓ := by
      have h0 := sum_Ioc_disjoint_of_mono hlExtK_mono
        (fun ℓ ↦ (truncatedShellDegeneracy l K ℓ : ℝ)⁻¹ * f ℓ) 0 m.1 (Nat.zero_le _)
      have ha0 : lExtK 0 = K := by simp [lExtK, lExt, NeZero.pos d, hl0]
      have ham : lExtK m.1 = l m + K := by simp [lExtK, lExt, m.isLt]
      rwa [ha0, ham] at h0
    rw [← hIoc_nat]
    have hdite3 : ∀ s : Fin d, (if h : s.1 < m.1 then
        ((d - 1 - s.1 : ℝ)⁻¹) *
          ∑ ℓ ∈ Finset.Ioc (l s + K)
            (l ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) m.isLt⟩ + K), f ℓ else 0) =
        if s.1 < m.1 then
          ((d - 1 - s.1 : ℝ)⁻¹) * ∑ ℓ ∈ Finset.Ioc (lExtK s.1) (lExtK (s.1 + 1)), f ℓ else 0 :=
      fun s ↦ by
        by_cases h : s.1 < m.1
        · have hs2 : s.1 + 1 < d := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) m.isLt
          rw [dite_eq_left h, ite_eq_left h]; simp [lExtK, lExt, s.isLt, hs2]
        · rw [dite_eq_right h, ite_eq_right h]
    have hfin_sum : (∑ s : Fin d, if h : s.1 < m.1 then
        ((d - 1 - s.1 : ℝ)⁻¹) *
          ∑ ℓ ∈ Finset.Ioc (l s + K)
            (l ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) m.isLt⟩ + K),
            f ℓ else 0) =
        ∑ s ∈ Finset.Ico 0 m.1,
          ((d - 1 - s : ℝ)⁻¹) * ∑ ℓ ∈ Finset.Ioc (lExtK s) (lExtK (s + 1)), f ℓ := by
      simp_rw [hdite3, ← Finset.sum_filter]
      exact Finset.sum_bij'
        (fun s _ ↦ s.1)
        (fun s hs ↦ ⟨s, lt_trans (Finset.mem_Ico.mp hs).2 m.isLt⟩)
        (fun s hs ↦ Finset.mem_Ico.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hs).2⟩)
        (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hs).2⟩)
        (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    rw [hfin_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' := (Finset.mem_Ico.mp hs).2
    have hs1 : s < d := lt_trans hs' m.isLt
    have hs2 : s + 1 < d := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hs') m.isLt
    simp only [lExtK, lExt, hs1, hs2, ↓reduceDIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ' := Finset.mem_Ioc.mp hℓ
    rw [truncatedShellDegeneracy_descending hl hK hs2 hℓ'.1 hℓ'.2]
    have hcast : ((d - 1 - s : ℕ) : ℝ) = (d : ℝ) - 1 - (s : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (NeZero.pos d)]; simp
    rw [hcast]
  rw [hpart1, hpart2, hpart3]

private lemma sum_Ico_exp_sub {d : ℕ} [NeZero d] {ε : Fin d → ℝ} {N : ℕ} (hN : 0 < N)
    {β : ℝ} (hβ : β ≠ 0) (a b : ℕ) (hab : a ≤ b) :
    (∑ ℓ ∈ Finset.Ico a b, Real.exp (-β * (ε 0 + (ℓ : ℝ) / (N : ℝ)))) =
      (Real.exp (-β * (ε 0 + (a : ℝ) / (N : ℝ))) -
        Real.exp (-β * (ε 0 + (b : ℝ) / (N : ℝ)))) /
        (1 - Real.exp (-β / (N : ℝ))) := by
  set r : ℝ := Real.exp (-β / (N : ℝ))
  have hr_ne : r ≠ 1 := fun hr1 ↦ hβ (neg_eq_zero.mp
    ((div_eq_zero_iff.mp (Real.exp_injective (by simpa [r] using hr1))).resolve_right
      (Nat.cast_ne_zero.mpr hN.ne')))
  have hterm : ∀ ℓ : ℕ, Real.exp (-β * (ε 0 + (ℓ : ℝ) / (N : ℝ))) =
      Real.exp (-β * ε 0) * r ^ ℓ := fun ℓ ↦ by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum : ∑ ℓ ∈ Finset.Ico a b, r ^ ℓ = (r ^ a - r ^ b) / (1 - r) := by
    have hcons := Finset.sum_Ico_consecutive (fun ℓ ↦ r ^ ℓ) (Nat.zero_le a) hab
    simp only [Nat.Ico_zero_eq_range] at hcons
    have hIco : ∑ ℓ ∈ Finset.Ico a b, r ^ ℓ =
        ∑ ℓ ∈ Finset.range b, r ^ ℓ - ∑ ℓ ∈ Finset.range a, r ^ ℓ := by linarith
    rw [hIco, geom_sum_eq hr_ne b, geom_sum_eq hr_ne a]
    field_simp [sub_ne_zero.mpr hr_ne, sub_ne_zero.mpr hr_ne.symm]; ring
  rw [hsum, mul_div_assoc', mul_sub]

/-- Closed form of `truncatedTransitionMatrix` for $\beta \neq 0$ when $K > l_{d-1}$. -/
theorem truncatedTransitionMatrix_eq_of_ne_zero {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} {l : Fin d → ℕ} (hl : StrictMono l) (hl0 : l 0 = 0)
    {N : ℕ} (hN : 0 < N) (hcomm : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / (N : ℝ))
    {K : ℕ} (hK : l (lastIdx d) < K) {β : ℝ} (hβ : β ≠ 0) (j j' : Fin d) :
    truncatedTransitionMatrix ε l N K β j j' =
      (Real.exp (β * ε j') / (1 - Real.exp (-β * (K + 1 : ℝ) / (N : ℝ)))) *
        ((∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
          ((s.1 + 1 : ℝ)⁻¹) *
            (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩)) else 0) +
        ((d : ℝ)⁻¹) *
          (Real.exp (-β * ε (lastIdx d)) -
            Real.exp (-β * (K + 1 : ℝ) / (N : ℝ)) * Real.exp (-β * ε 0)) +
        Real.exp (-β * (K + 1 : ℝ) / (N : ℝ)) *
          ∑ s : Fin d, if h : s.1 < (min j j').1 then
            ((d - 1 - s.1 : ℝ)⁻¹) *
              (Real.exp (-β * ε s) -
                Real.exp (-β * ε
                  ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩))
          else 0) := by
  rw [truncatedTransitionMatrix_apply,
    sum_Icc_shell_partition hl hl0 hK (fun ℓ ↦ Real.exp (-β * (ε 0 + (ℓ : ℝ) / (N : ℝ)))) j j']
  have h1 : ∀ (s : Fin d) (h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d),
      (∑ ℓ ∈ Finset.Ico (l s) (l ⟨s.1 + 1, h.2⟩),
        Real.exp (-β * (ε 0 + (ℓ : ℝ) / (N : ℝ)))) =
      (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩)) /
        (1 - Real.exp (-β / (N : ℝ))) := fun s h ↦ by
    have hle : l s ≤ l ⟨s.1 + 1, h.2⟩ := hl.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_succ s.1))
    rw [sum_Ico_exp_sub (ε := ε) hN hβ (l s) (l ⟨s.1 + 1, h.2⟩) hle, ← hcomm s,
      ← hcomm ⟨s.1 + 1, h.2⟩]
  have h2 : (∑ ℓ ∈ Finset.Icc (l (lastIdx d)) K,
      Real.exp (-β * (ε 0 + (ℓ : ℝ) / (N : ℝ)))) =
      (Real.exp (-β * ε (lastIdx d)) -
        Real.exp (-β * (K + 1 : ℝ) / (N : ℝ)) * Real.exp (-β * ε 0)) /
        (1 - Real.exp (-β / (N : ℝ))) := by
    have hIcc : Finset.Icc (l (lastIdx d)) K = Finset.Ico (l (lastIdx d)) (K + 1) := by
      ext; simp
    rw [hIcc, sum_Ico_exp_sub (ε := ε) hN hβ (l (lastIdx d)) (K + 1) (Nat.le_succ_of_le hK.le),
      ← hcomm (lastIdx d)]
    have hexpK : Real.exp (-β * (ε 0 + ((K + 1 : ℕ) : ℝ) / (N : ℝ))) =
        Real.exp (-β * (K + 1 : ℝ) / (N : ℝ)) * Real.exp (-β * ε 0) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hexpK]
  have h3 : ∀ (s : Fin d) (h : s.1 < (min j j').1),
      (∑ ℓ ∈ Finset.Ioc (l s + K)
          (l ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩ + K),
        Real.exp (-β * (ε 0 + (ℓ : ℝ) / (N : ℝ)))) =
      Real.exp (-β * (K + 1 : ℝ) / (N : ℝ)) *
        (Real.exp (-β * ε s) -
          Real.exp (-β * ε ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩)) /
        (1 - Real.exp (-β / (N : ℝ))) := fun s h ↦ by
    set s' : Fin d := ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩
    have hle : l s + K + 1 ≤ l s' + K + 1 :=
      Nat.add_le_add_right
        (Nat.add_le_add_right (hl.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_succ s.1))) K) 1
    rw [finset_Ioc_eq_Ico_succ, sum_Ico_exp_sub (ε := ε) hN hβ _ _ hle]
    have ha : Real.exp (-β * (ε 0 + ((l s + K + 1 : ℕ) : ℝ) / (N : ℝ))) =
        Real.exp (-β * (K + 1 : ℝ) / (N : ℝ)) * Real.exp (-β * ε s) := by
      rw [← Real.exp_add, hcomm s]; congr 1; push_cast; ring
    have hb : Real.exp (-β * (ε 0 + ((l s' + K + 1 : ℕ) : ℝ) / (N : ℝ))) =
        Real.exp (-β * (K + 1 : ℝ) / (N : ℝ)) * Real.exp (-β * ε s') := by
      rw [← Real.exp_add, hcomm s']; congr 1; push_cast; ring
    rw [ha, hb, ← mul_sub, mul_div_assoc]
  rw [truncatedPartition_eq_of_ne_zero hN K hβ, h2]
  have hsum1 : (∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
      ((s.1 + 1 : ℝ)⁻¹) * ∑ ℓ ∈ Finset.Ico (l s) (l ⟨s.1 + 1, h.2⟩),
        Real.exp (-β * (ε 0 + (ℓ : ℝ) / (N : ℝ))) else 0) =
      (∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
        ((s.1 + 1 : ℝ)⁻¹) * (Real.exp (-β * ε s) - Real.exp (-β * ε ⟨s.1 + 1, h.2⟩)) else 0) /
        (1 - Real.exp (-β / (N : ℝ))) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d
    · rw [dite_eq_left h, dite_eq_left h, h1 s h, mul_div_assoc]
    · rw [dite_eq_right h, dite_eq_right h, zero_div]
  have hsum3 : (∑ s : Fin d, if h : s.1 < (min j j').1 then
      ((d - 1 - s.1 : ℝ)⁻¹) *
        ∑ ℓ ∈ Finset.Ioc (l s + K)
            (l ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩ + K),
          Real.exp (-β * (ε 0 + (ℓ : ℝ) / (N : ℝ))) else 0) =
      (Real.exp (-β * (K + 1 : ℝ) / (N : ℝ)) *
        ∑ s : Fin d, if h : s.1 < (min j j').1 then
          ((d - 1 - s.1 : ℝ)⁻¹) *
            (Real.exp (-β * ε s) -
              Real.exp (-β * ε
                ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩)) else 0) /
        (1 - Real.exp (-β / (N : ℝ))) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : s.1 < (min j j').1
    · rw [dite_eq_left h, dite_eq_left h, h3 s h]; ring
    · rw [dite_eq_right h, dite_eq_right h, mul_zero, zero_div]
  rw [hsum1, hsum3]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hdenom : 1 - Real.exp (-β / (N : ℝ)) ≠ 0 := fun h0 ↦ by
    have harg : -β / (N : ℝ) = 0 :=
      Real.exp_injective ((sub_eq_zero.mp h0).symm.trans Real.exp_zero.symm)
    exact hβ (neg_eq_zero.mp ((div_eq_zero_iff.mp harg).resolve_right hN0))
  rw [mul_div_assoc', ← add_div, ← add_div, div_div_eq_mul_div, div_mul_div_comm,
    mul_right_comm (Real.exp (β * ε j')) (1 - Real.exp (-β / (N : ℝ))) _,
    mul_div_mul_right _ _ hdenom, ← div_mul_eq_mul_div]

/-- Exact closed form of `truncatedTransitionMatrix` at $\beta = 0$ when $K > l_{d-1}$ (with the
exact plateau count $K + 1 - (\varepsilon_{d-1} - \varepsilon_0) N$). -/
theorem truncatedTransitionMatrix_zero {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} {l : Fin d → ℕ} (hl : StrictMono l) (hl0 : l 0 = 0)
    {N : ℕ} (hN : 0 < N) (hcomm : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / (N : ℝ))
    {K : ℕ} (hK : l (lastIdx d) < K) (j j' : Fin d) :
    truncatedTransitionMatrix ε l N K 0 j j' =
      ((K + 1 : ℝ)⁻¹) *
        ((∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
          ((ε ⟨s.1 + 1, h.2⟩ - ε s) * (N : ℝ)) / (s.1 + 1 : ℝ) else 0) +
        ((K + 1 : ℝ) - (ε (lastIdx d) - ε 0) * (N : ℝ)) / (d : ℝ) +
        ∑ s : Fin d, if h : s.1 < (min j j').1 then
          ((ε ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩ - ε s) *
            (N : ℝ)) / (d - 1 - s.1 : ℝ) else 0) := by
  rw [truncatedTransitionMatrix_apply]
  simp only [neg_zero, zero_mul, Real.exp_zero, truncatedPartition_zero, one_div]
  rw [sum_Icc_shell_partition hl hl0 hK (fun _ ↦ (1 : ℝ)) j j']
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hdiff : ∀ s t : Fin d, s ≤ t →
      ((l t - l s : ℕ) : ℝ) = (ε t - ε s) * (N : ℝ) := fun s t hst ↦ by
    rw [Nat.cast_sub (hl.monotone hst), hcomm t, hcomm s]
    field_simp [hN0]; ring
  refine congrArg ((K + 1 : ℝ)⁻¹ * ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d
    · rw [dite_eq_left h, dite_eq_left h, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
        hdiff s ⟨s.1 + 1, h.2⟩ (Fin.le_iff_val_le_val.mpr (Nat.le_succ s.1))]
      ring
    · rw [dite_eq_right h, dite_eq_right h]
  · rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have hle : l (lastIdx d) ≤ K := hK.le
    have hcast : ((K + 1 - l (lastIdx d) : ℕ) : ℝ) =
        (K + 1 : ℝ) - (ε (lastIdx d) - ε 0) * (N : ℝ) := by
      rw [Nat.cast_sub (by omega), hcomm (lastIdx d)]; push_cast; field_simp [hN0]; ring
    rw [hcast]; ring
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : s.1 < (min j j').1
    · set s' : Fin d := ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩
      rw [dite_eq_left h, dite_eq_left h, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
      have hsub : l s' + K - (l s + K) = l s' - l s := by omega
      rw [hsub, hdiff s s' (Fin.le_iff_val_le_val.mpr (Nat.le_succ s.1))]; ring
    · rw [dite_eq_right h, dite_eq_right h]

end TransitionMatrix

end Papers.arxiv_2606_31969

end
