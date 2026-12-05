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

public import PaperLib.Analysis.Calculus.VolterraCalculus
public import PaperLib.MeasureTheory.Integral.OrderedSimplex
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2607_25427.Pairings

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dyson Expansion Definitions and Kernel Regularity for Linear NMQSD

Formalization of the Dyson-type expansion components, memory-paired Dyson kernel, permutation
symmetry, parameter continuity, and cube representation (Eq. (2.5) and Appendix A) from
Section 2.1 and Appendix A of Zhenning Cai and Quanhui Zhu,
*A General First- and Second-Order Numerical Solver for Non-Markovian Quantum State Diffusion*
(`arXiv:2607.25427v1`).

## Main declarations

* `Papers.arxiv_2607_25427.stochOpList`, `Papers.arxiv_2607_25427.dysonInsertedComponent`,
  `Papers.arxiv_2607_25427.dysonComponent`, `Papers.arxiv_2607_25427.dysonInsertedSolution`,
  `Papers.arxiv_2607_25427.nmqsdSolution`.
* `Papers.arxiv_2607_25427.dysonKernel`,
  `Papers.arxiv_2607_25427.dysonInsertedComponent_eq_kernel`,
  `Papers.arxiv_2607_25427.dysonKernel_symm`,
  `Papers.arxiv_2607_25427.continuousOn_dysonKernel`,
  `Papers.arxiv_2607_25427.dysonInsertedComponent_eq_cube`.

## Source correspondence

* Section 2.1: Eq. (2.4), Eq. (2.5).
* Appendix A: cube representation of the Dyson-type expansion components.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology VolterraCalculus
open scoped ComplexConjugate ENNReal Nat

namespace Papers.arxiv_2607_25427

section DysonKernel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Time-tagged stochastic operator list `[(τ_{n-1}, L(τ_{n-1})), …, (τ_0, L(τ_0))]`. -/
def stochOpList (L : ℝ → H →L[ℂ] H) {n : ℕ} (τ : Fin n → ℝ) :
    List (ℝ × (H →L[ℂ] H)) :=
  (List.finRange n).reverse.map fun j ↦ (τ j, L (τ j))

theorem stochOpList_def (L : ℝ → H →L[ℂ] H) {n : ℕ} (τ : Fin n → ℝ) :
    stochOpList L τ = (List.finRange n).reverse.map fun j ↦ (τ j, L (τ j)) := rfl

@[simp] theorem stochOpList_zero (L : ℝ → H →L[ℂ] H) (τ : Fin 0 → ℝ) : stochOpList L τ = [] := rfl

@[simp] theorem stochOpList_map_fst (L : ℝ → H →L[ℂ] H) {n : ℕ} (τ : Fin n → ℝ) :
    (stochOpList L τ).map Prod.fst = (List.finRange n).reverse.map τ := by
  rw [stochOpList_def, List.map_map]; rfl

theorem mem_stochOpList (L : ℝ → H →L[ℂ] H) {n : ℕ} (τ : Fin n → ℝ)
    {q : ℝ × (H →L[ℂ] H)} (hq : q ∈ stochOpList L τ) :
    ∃ j : Fin n, q = (τ j, L (τ j)) := by
  rw [stochOpList_def, List.mem_map] at hq; rcases hq with ⟨j, _, rfl⟩; exact ⟨j, rfl⟩

theorem stochOpList_snoc (L : ℝ → H →L[ℂ] H) {n : ℕ} (τ : Fin n → ℝ) (t : ℝ) :
    stochOpList L (Fin.snoc (α := fun _ ↦ ℝ) τ t) = (t, L t) :: stochOpList L τ := by
  rw [stochOpList_def, List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons, Fin.snoc_last]
  congr 1; rw [List.map_reverse, List.map_map, stochOpList_def, List.map_reverse]
  congr 1; ext j; simp [Fin.snoc_castSucc]

theorem norm_stochOpList_prod_le (L : ℝ → H →L[ℂ] H) {n : ℕ} (τ : Fin n → ℝ)
    {C : ℝ} (hC : ∀ j : Fin n, ‖L (τ j)‖ ≤ C) :
    ((stochOpList L τ).map fun q ↦ ‖q.2‖).prod ≤ C ^ n := by
  rw [stochOpList_def, List.map_map]
  exact (list_map_prod_le_pow _ _ C (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hC j).trans_eq (by simp)

theorem stochOpList_perm_comp (L : ℝ → H →L[ℂ] H) {n : ℕ} (τ : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    (stochOpList L (τ ∘ σ)).Perm (stochOpList L τ) := by
  have hperm : ((List.finRange n).reverse.map σ).Perm (List.finRange n).reverse := by
    refine (List.perm_ext_iff_of_nodup
      (List.Nodup.map σ.injective (List.nodup_reverse.2 (List.nodup_finRange n)))
      (List.nodup_reverse.2 (List.nodup_finRange n))).2 fun j ↦ ?_
    simp only [List.mem_map, List.mem_reverse, List.mem_finRange, true_and, iff_true]
    exact ⟨σ.symm j, σ.apply_symm_apply j⟩
  simpa only [stochOpList_def, List.map_map, Function.comp_def] using
    hperm.map (fun j ↦ (τ j, L (τ j)))

/-- The `(n, m)`-th Dyson-type expansion component with `k` coupling insertions
`L(r_0), …, L(r_{k-1})` inside the time-ordered product (`\eqref{eq:variational_insertion}`). -/
def dysonInsertedComponent [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (r : Fin k → ℝ) (n m : ℕ) (t : ℝ) : H :=
  ∑ P : Pairing m,
    MeasureTheory.orderedSimplexIntegral n t fun τ ↦
      MeasureTheory.orderedSimplexIntegral (2 * m) t fun s' ↦
        ((-1 : ℂ) ^ m * (∏ j : Fin n, starRingEnd ℂ (z (τ j))) * pairingBathFactor α P s') •
          (timeOrder (stochOpList L r ++ stochOpList L τ ++ pairingOpList L P s')) ψ₀

theorem dysonInsertedComponent_def [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (r : Fin k → ℝ) (n m : ℕ) (t : ℝ) :
    dysonInsertedComponent L α z ψ₀ k r n m t =
      ∑ P : Pairing m,
        MeasureTheory.orderedSimplexIntegral n t fun τ ↦
          MeasureTheory.orderedSimplexIntegral (2 * m) t fun s' ↦
            ((-1 : ℂ) ^ m * (∏ j : Fin n, starRingEnd ℂ (z (τ j))) * pairingBathFactor α P s') •
              (timeOrder (stochOpList L r ++ stochOpList L τ ++ pairingOpList L P s')) ψ₀ := rfl

/-- The `(n, m)`-th Dyson-type expansion component `\psi_t^{(n,m)}` (`\eqref{eq:psi_nm}`). -/
def dysonComponent [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (n m : ℕ) (t : ℝ) : H :=
  dysonInsertedComponent L α z ψ₀ 0 Fin.elim0 n m t

/-- Unfolding `dysonComponent` to `dysonInsertedComponent` with zero insertions. -/
theorem dysonComponent_eq_inserted [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (n m : ℕ) (t : ℝ) :
    dysonComponent L α z ψ₀ n m t = dysonInsertedComponent L α z ψ₀ 0 Fin.elim0 n m t := rfl

theorem dysonComponent_def [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (n m : ℕ) (t : ℝ) :
    dysonComponent L α z ψ₀ n m t =
      ∑ P : Pairing m,
        MeasureTheory.orderedSimplexIntegral n t fun τ ↦
          MeasureTheory.orderedSimplexIntegral (2 * m) t fun s' ↦
            ((-1 : ℂ) ^ m * (∏ j : Fin n, starRingEnd ℂ (z (τ j))) * pairingBathFactor α P s') •
              (timeOrder (stochOpList L τ ++ pairingOpList L P s')) ψ₀ := rfl

/-- Analytical Dyson-type series with `k` coupling insertions at `r : Fin k → ℝ`
(`\eqref{eq:variational_insertion}`). -/
def dysonInsertedSolution [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (r : Fin k → ℝ) (t : ℝ) : H :=
  ∑' p : ℕ × ℕ, dysonInsertedComponent L α z ψ₀ k r p.1 p.2 t

theorem dysonInsertedSolution_def [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (r : Fin k → ℝ) (t : ℝ) :
    dysonInsertedSolution L α z ψ₀ k r t =
      ∑' p : ℕ × ℕ, dysonInsertedComponent L α z ψ₀ k r p.1 p.2 t := rfl

/-- Analytical Dyson-type solution `ψ_t = ∑_{n=0}^∞ ∑_{m=0}^∞ ψ_t^{(n,m)}` of the
interaction-picture linear NMQSD equation (`\eqref{eq:solution}`). -/
def nmqsdSolution [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (t : ℝ) : H :=
  dysonInsertedSolution L α z ψ₀ 0 Fin.elim0 t

/-- Unfolding `nmqsdSolution` to `dysonInsertedSolution` with zero insertions. -/
theorem nmqsdSolution_eq_inserted [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (t : ℝ) :
    nmqsdSolution L α z ψ₀ t = dysonInsertedSolution L α z ψ₀ 0 Fin.elim0 t := rfl

theorem nmqsdSolution_def [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (z : ℝ → ℂ) (ψ₀ : H) (t : ℝ) :
    nmqsdSolution L α z ψ₀ t = ∑' p : ℕ × ℕ, dysonComponent L α z ψ₀ p.1 p.2 t := rfl

/-- Operator norm bound for a time-ordered product of continuous linear operators. -/
theorem norm_timeOrder_clm_le (xs : List (ℝ × (H →L[ℂ] H))) :
    ‖timeOrder xs‖ ≤ (xs.map fun q ↦ ‖q.2‖).prod := by
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  simpa [max_eq_left h1] using norm_timeOrder_le xs

/-- Hyperplane `{y : Fin m → ℝ | y j = u₀}` has zero Lebesgue measure. -/
theorem volume_coord_eq_zero' {m : ℕ} (j : Fin m) (u₀ : ℝ) :
    volume {y : Fin m → ℝ | y j = u₀} = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos j).ne'
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) j
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) j
  have hpre : {y : Fin (k + 1) → ℝ | y j = u₀} = e ⁻¹' ({u₀} ×ˢ Set.univ) := by
    ext y
    simp [e, MeasurableEquiv.piFinSuccAbove_apply]
  have hmeas : MeasurableSet (({u₀} : Set ℝ) ×ˢ (Set.univ : Set (Fin k → ℝ))) :=
    (measurableSet_singleton u₀).prod MeasurableSet.univ
  rw [hpre, he.measure_preimage hmeas.nullMeasurableSet,
    Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- Memory-paired Dyson kernel integrated over the `2 * m`-simplex for pairing `P`
and stochastic times `τ : Fin n → ℝ` with fixed insertions `r : Fin k → ℝ`. -/
def dysonKernel [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (ψ₀ : H)
    (k : ℕ) (r : Fin k → ℝ) (n m : ℕ) (P : Pairing m) (t : ℝ) (τ : Fin n → ℝ) : H :=
  MeasureTheory.orderedSimplexIntegral (2 * m) t fun s' ↦
    ((-1 : ℂ) ^ m * pairingBathFactor α P s') •
      (timeOrder (stochOpList L r ++ stochOpList L τ ++ pairingOpList L P s')) ψ₀

theorem dysonKernel_def [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ) (ψ₀ : H)
    (k : ℕ) (r : Fin k → ℝ) (n m : ℕ) (P : Pairing m) (t : ℝ) (τ : Fin n → ℝ) :
    dysonKernel L α ψ₀ k r n m P t τ =
      MeasureTheory.orderedSimplexIntegral (2 * m) t fun s' ↦
        ((-1 : ℂ) ^ m * pairingBathFactor α P s') •
          (timeOrder (stochOpList L r ++ stochOpList L τ ++ pairingOpList L P s')) ψ₀ := rfl

/-- Expression of `dysonInsertedComponent` in terms of `dysonKernel`. -/
theorem dysonInsertedComponent_eq_kernel [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (r : Fin k → ℝ) (n m : ℕ) (t : ℝ) :
    dysonInsertedComponent L α z ψ₀ k r n m t =
      ∑ P : Pairing m, MeasureTheory.orderedSimplexIntegral n t fun τ ↦
        (∏ j : Fin n, starRingEnd ℂ (z (τ j))) • dysonKernel L α ψ₀ k r n m P t τ := by
  rw [dysonInsertedComponent_def]
  refine Finset.sum_congr rfl fun P _ ↦ MeasureTheory.integral_congr_ae (Eventually.of_forall
    fun τ ↦ ?_)
  dsimp only [dysonKernel]
  have hpt : (fun s' : Fin (2 * m) → ℝ ↦
      ((-1 : ℂ) ^ m * (∏ j : Fin n, starRingEnd ℂ (z (τ j))) * pairingBathFactor α P s') •
        (timeOrder (stochOpList L r ++ stochOpList L τ ++ pairingOpList L P s')) ψ₀) =
      fun s' : Fin (2 * m) → ℝ ↦ (∏ j : Fin n, starRingEnd ℂ (z (τ j))) •
        (((-1 : ℂ) ^ m * pairingBathFactor α P s') •
          (timeOrder (stochOpList L r ++ stochOpList L τ ++ pairingOpList L P s')) ψ₀) := by
    ext s'; rw [smul_smul]; congr 1; ring
  simp_rw [hpt]
  exact MeasureTheory.integral_smul _ _

/-- Permutation symmetry of `dysonKernel` in the stochastic time tuple `τ`. -/
theorem dysonKernel_symm [CompleteSpace H] (L : ℝ → H →L[ℂ] H) (α : ℝ → ℝ → ℂ)
    (ψ₀ : H) (k : ℕ) (r : Fin k → ℝ) (n m : ℕ) (P : Pairing m) (t : ℝ)
    (τ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    dysonKernel L α ψ₀ k r n m P t (τ ∘ σ) = dysonKernel L α ψ₀ k r n m P t τ := by
  dsimp only [dysonKernel]
  rw [MeasureTheory.orderedSimplexIntegral_def, MeasureTheory.orderedSimplexIntegral_def]
  refine MeasureTheory.setIntegral_congr_ae (measurableSet_orderedSimplex (2 * m) t) ?_
  have hnull1 : volume (⋃ (i : Fin (2 * m)) (a : Fin k),
      {s' : Fin (2 * m) → ℝ | s' i = r a}) = 0 :=
    measure_iUnion_null fun i ↦ measure_iUnion_null fun a ↦ volume_coord_eq_zero' i (r a)
  have hnull2 : volume (⋃ (i : Fin (2 * m)) (j : Fin n),
      {s' : Fin (2 * m) → ℝ | s' i = τ j}) = 0 :=
    measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ volume_coord_eq_zero' i (τ j)
  have hae1 : ∀ᵐ s' : Fin (2 * m) → ℝ ∂volume, ∀ (i : Fin (2 * m)) (a : Fin k), s' i ≠ r a := by
    rw [ae_iff, ← nonpos_iff_eq_zero]
    refine (measure_mono fun s' hs' ↦ ?_).trans hnull1.le
    push Not at hs'; rcases hs' with ⟨i, a, h⟩
    exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨a, h⟩⟩
  have hae2 : ∀ᵐ s' : Fin (2 * m) → ℝ ∂volume, ∀ (i : Fin (2 * m)) (j : Fin n), s' i ≠ τ j := by
    rw [ae_iff, ← nonpos_iff_eq_zero]
    refine (measure_mono fun s' hs' ↦ ?_).trans hnull2.le
    push Not at hs'; rcases hs' with ⟨i, j, h⟩
    exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, h⟩⟩
  filter_upwards [hae1, hae2] with s' hne1 hne2 hs'
  congr 1
  have hperm : (stochOpList L r ++ stochOpList L (τ ∘ σ) ++ pairingOpList L P s').Perm
      (stochOpList L r ++ stochOpList L τ ++ pairingOpList L P s') :=
    ((List.Perm.refl _).append (stochOpList_perm_comp L τ σ)).append (List.Perm.refl _)
  have heq : ∀ p ∈ stochOpList L r ++ stochOpList L (τ ∘ σ) ++ pairingOpList L P s',
      ∀ q ∈ stochOpList L r ++ stochOpList L (τ ∘ σ) ++ pairingOpList L P s',
      p.1 = q.1 → p.2 = q.2 := by
    have hL_entry : ∀ p ∈ stochOpList L r ++ stochOpList L (τ ∘ σ), p.2 = L p.1 := by
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨a, rfl⟩ := mem_stochOpList L r hp; rfl
      · obtain ⟨j, rfl⟩ := mem_stochOpList L (τ ∘ σ) hp; rfl
    have hdisj : ∀ p ∈ stochOpList L r ++ stochOpList L (τ ∘ σ),
        ∀ q ∈ pairingOpList L P s', p.1 ≠ q.1 := by
      intro p hp q hq hpq
      obtain ⟨i, rfl⟩ := mem_pairingOpList L P s' hq
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨a, rfl⟩ := mem_stochOpList L r hp
        exact hne1 i a hpq.symm
      · obtain ⟨j, rfl⟩ := mem_stochOpList L (τ ∘ σ) hp
        exact hne2 i (σ j) hpq.symm
    intro p hp q hq hpq
    rcases List.mem_append.1 hp with hp1 | hp2 <;> rcases List.mem_append.1 hq with hq1 | hq2
    · rw [hL_entry p hp1, hL_entry q hq1, hpq]
    · exact absurd hpq (hdisj p hp1 q hq2)
    · exact absurd hpq.symm (hdisj q hq1 p hp2)
    · obtain ⟨i₁, rfl⟩ := mem_pairingOpList L P s' hp2
      obtain ⟨i₂, rfl⟩ := mem_pairingOpList L P s' hq2
      obtain rfl : i₁ = i₂ := hs'.2.2.injective hpq
      rfl
  rw [timeOrder_perm_of_eq_snd hperm heq]

/-- Reversed `finRange` map expressed via `List.ofFn` and `Fin.rev`. -/
theorem list_ofFn_finRange_reverse {α : Type*} {N : ℕ} (f : Fin N → α) :
    (List.finRange N).reverse.map f = List.ofFn (fun j : Fin N ↦ f (Fin.rev j)) := by
  rw [List.finRange_reverse, List.map_map, ← List.ofFn_eq_map]
  rfl

/-- Continuity within a set of mixed time-ordered operator products away from cross-diagonals. -/
theorem continuousWithinAt_timeOrder_mixed {X : Type*} [TopologicalSpace X]
    (L : ℝ → H →L[ℂ] H) {N₁ N₂ : ℕ} (xs : X → List (ℝ × (H →L[ℂ] H)))
    (t₁ : Fin N₁ → X → ℝ) (t₂ : Fin N₂ → X → ℝ)
    (op₂ : Fin N₂ → ℝ → (H →L[ℂ] H)) (S : Set X) (T_set : Set ℝ) (x₀ : X) (hx₀ : x₀ ∈ S)
    (hperm : ∀ x, (xs x).Perm
      ((List.ofFn fun j : Fin N₁ ↦ (t₁ j x, L (t₁ j x))) ++
        (List.ofFn fun i : Fin N₂ ↦ (t₂ i x, op₂ i (t₂ i x)))))
    (ht₁ : ∀ j, ContinuousWithinAt (t₁ j) S x₀)
    (ht₂ : ∀ i, ContinuousWithinAt (t₂ i) S x₀)
    (hmaps₁ : ∀ x ∈ S, ∀ j, t₁ j x ∈ T_set)
    (hmaps₂ : ∀ x ∈ S, ∀ i, t₂ i x ∈ T_set)
    (hL : ContinuousOn L T_set)
    (hop₂ : ∀ i, ContinuousOn (op₂ i) T_set)
    (hinj₂ : Function.Injective fun i ↦ t₂ i x₀)
    (hdisj : ∀ j i, t₁ j x₀ ≠ t₂ i x₀) :
    ContinuousWithinAt (fun x ↦ timeOrder (xs x)) S x₀ := by
  let ι : Fin (N₁ + N₂) ≃ Fin N₁ ⊕ Fin N₂ := finSumFinEquiv.symm
  let u : Fin (N₁ + N₂) → X → ℝ := fun a x ↦
    Sum.elim (fun j ↦ t₁ j x) (fun i ↦ t₂ i x) (ι a)
  let op : Fin (N₁ + N₂) → X → (H →L[ℂ] H) := fun a x ↦
    Sum.elim (fun j ↦ L (t₁ j x)) (fun i ↦ op₂ i (t₂ i x)) (ι a)
  have hu_cont : ∀ a, ContinuousWithinAt (u a) S x₀ := by
    intro a
    rcases hia : ι a with j | i
    · simpa [u, hia] using ht₁ j
    · simpa [u, hia] using ht₂ i
  let σ₀ : Equiv.Perm (Fin (N₁ + N₂)) := Tuple.sortDesc (fun a ↦ u a x₀)
  have hanti₀ : Antitone (fun p : Fin (N₁ + N₂) ↦ u (σ₀ p) x₀) :=
    Tuple.antitone_sortDesc (fun a ↦ u a x₀)
  let U : Set X := S ∩ ⋂ p ∈ (Finset.univ.filter
      (fun p : Fin (N₁ + N₂) × Fin (N₁ + N₂) ↦ u p.1 x₀ < u p.2 x₀)),
      {x | u p.1 x < u p.2 x}
  have hU_nhds : U ∈ 𝓝[S] x₀ := by
    refine Filter.inter_mem self_mem_nhdsWithin
      ((Filter.biInter_mem (Finset.finite_toSet _)).2 fun p hp ↦ ?_)
    have hlt : 0 < u p.2 x₀ - u p.1 x₀ := sub_pos.2 (Finset.mem_filter.1 hp).2
    have hsub : ContinuousWithinAt (fun x ↦ u p.2 x - u p.1 x) S x₀ :=
      (hu_cont p.2).sub (hu_cont p.1)
    exact (hsub.eventually (Ioi_mem_nhds hlt)).mono fun x hx ↦ sub_pos.1 hx
  have hU_lt : ∀ x ∈ U, ∀ a b : Fin (N₁ + N₂), u a x₀ < u b x₀ → u a x < u b x := by
    intro x hx a b hab
    exact (Set.mem_iInter₂.1 hx.2) (a, b) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hab⟩)
  have hu_eq : ∀ x ∈ U, ∀ p : Fin (N₁ + N₂),
      u (Tuple.sortDesc (fun a ↦ u a x) p) x₀ = u (σ₀ p) x₀ := by
    intro x hx
    let σ_x := Tuple.sortDesc (fun a ↦ u a x)
    have hanti_x : Antitone (fun p : Fin (N₁ + N₂) ↦ u (σ_x p) x₀) := by
      intro p q hpq
      by_contra hlt
      push Not at hlt
      have h1 : u (σ_x q) x ≤ u (σ_x p) x := Tuple.antitone_sortDesc (fun a ↦ u a x) hpq
      have h2 : u (σ_x p) x < u (σ_x q) x := hU_lt x hx (σ_x p) (σ_x q) hlt
      exact not_lt_of_ge h1 h2
    exact fun p ↦ congrFun (Tuple.unique_antitone (f := fun a ↦ u a x₀) hanti_x hanti₀) p
  have htime_eq : ∀ x ∈ U, timeOrder (xs x) =
      (List.ofFn fun p : Fin (N₁ + N₂) ↦ op (Tuple.sortDesc (fun a ↦ u a x) p) x).prod := by
    intro x hx
    let f : Fin (N₁ + N₂) → ℝ × (H →L[ℂ] H) := fun a ↦ (u a x, op a x)
    have hperm_cat : ((List.ofFn fun j : Fin N₁ ↦ (t₁ j x, L (t₁ j x))) ++
        (List.ofFn fun i : Fin N₂ ↦ (t₂ i x, op₂ i (t₂ i x)))).Perm (List.ofFn f) := by
      have hcat : ((List.ofFn fun j : Fin N₁ ↦ (t₁ j x, L (t₁ j x))) ++
          (List.ofFn fun i : Fin N₂ ↦ (t₂ i x, op₂ i (t₂ i x)))) =
          List.ofFn (Fin.append (fun j : Fin N₁ ↦ (t₁ j x, L (t₁ j x)))
            (fun i : Fin N₂ ↦ (t₂ i x, op₂ i (t₂ i x)))) := by
        rw [List.ofFn_fin_append]
      rw [hcat]
      have hf_eq : Fin.append (fun j : Fin N₁ ↦ (t₁ j x, L (t₁ j x)))
          (fun i : Fin N₂ ↦ (t₂ i x, op₂ i (t₂ i x))) = f := by
        funext a
        refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) a
        · simp [f, u, op, ι]
        · simp [f, u, op, ι]
      rw [hf_eq]
    let σ_x := Tuple.sortDesc (fun a ↦ u a x)
    have hperm_sort : (List.ofFn f).Perm (List.ofFn (f ∘ σ_x)) :=
      (σ_x.ofFn_comp_perm f).symm
    have hperm_tot : (xs x).Perm (List.ofFn (f ∘ σ_x)) :=
      (hperm x).trans (hperm_cat.trans hperm_sort)
    have heq_snd : ∀ p ∈ xs x, ∀ q ∈ xs x, p.1 = q.1 → p.2 = q.2 := by
      have hmem_f : ∀ p ∈ xs x, ∃ a : Fin (N₁ + N₂), p = f a := by
        intro p hp
        obtain ⟨a, rfl⟩ := List.mem_ofFn.1 ((hperm_cat.mem_iff.1 ((hperm x).mem_iff.1 hp)))
        exact ⟨a, rfl⟩
      intro p hp q hq hpq
      obtain ⟨a, rfl⟩ := hmem_f p hp
      obtain ⟨b, rfl⟩ := hmem_f q hq
      have hab₀ : u a x₀ = u b x₀ := by
        rcases lt_trichotomy (u a x₀) (u b x₀) with hlt | heq0 | hgt
        · exact absurd hpq (ne_of_lt (hU_lt x hx a b hlt))
        · exact heq0
        · exact absurd hpq.symm (ne_of_lt (hU_lt x hx b a hgt))
      rcases ha : ι a with j₁ | i₁ <;> rcases hb : ι b with j₂ | i₂
      · simp only [f, op, u, ha, hb, Sum.elim_inl] at hpq ⊢
        rw [hpq]
      · simp only [u, ha, hb, Sum.elim_inl, Sum.elim_inr] at hab₀
        exact absurd hab₀ (hdisj j₁ i₂)
      · simp only [u, ha, hb, Sum.elim_inr, Sum.elim_inl] at hab₀
        exact absurd hab₀.symm (hdisj j₂ i₁)
      · simp only [u, ha, hb, Sum.elim_inr] at hab₀
        obtain rfl : i₁ = i₂ := hinj₂ hab₀
        simp only [f, op, ha, hb, Sum.elim_inr]
    rw [timeOrder_perm_of_eq_snd hperm_tot heq_snd]
    exact timeOrder_ofFn_of_antitone (fun p ↦ u (σ_x p) x) (fun p ↦ op (σ_x p) x)
      (fun p q hpq ↦ Tuple.antitone_sortDesc (fun a ↦ u a x) hpq.le)
  have hcont_prod : ContinuousWithinAt
      (fun x ↦ (List.ofFn fun p : Fin (N₁ + N₂) ↦
        op (Tuple.sortDesc (fun a ↦ u a x) p) x).prod) U x₀ := by
    have hterm : ∀ p : Fin (N₁ + N₂), ContinuousWithinAt
        (fun x ↦ op (Tuple.sortDesc (fun a ↦ u a x) p) x) U x₀ := by
      intro p
      rcases hσ₀ : ι (σ₀ p) with j₀ | i₀
      · have hval : ∀ x ∈ U, ∃ j : Fin N₁,
            ι (Tuple.sortDesc (fun a ↦ u a x) p) = Sum.inl j ∧ t₁ j x₀ = t₁ j₀ x₀ := by
          intro x hx
          have heq := hu_eq x hx p
          rw [show u (σ₀ p) x₀ = t₁ j₀ x₀ by simp [u, hσ₀]] at heq
          rcases hιx : ι (Tuple.sortDesc (fun a ↦ u a x) p) with j | i
          · refine ⟨j, rfl, ?_⟩
            simpa [u, hιx] using heq
          · simp only [u, hιx, Sum.elim_inr] at heq
            exact absurd heq.symm (hdisj j₀ i)
        have ht_lim : ContinuousWithinAt
            (fun x ↦ u (Tuple.sortDesc (fun a ↦ u a x) p) x) U x₀ := by
          rw [Metric.continuousWithinAt_iff']
          intro ε hε
          have hfin : ∀ j : Fin N₁, ∀ᶠ x in 𝓝[U] x₀, dist (t₁ j x) (t₁ j x₀) < ε :=
            fun j ↦ Metric.continuousWithinAt_iff'.1 ((ht₁ j).mono Set.inter_subset_left) ε hε
          filter_upwards [self_mem_nhdsWithin, eventually_all.2 hfin] with x hxU hdist
          obtain ⟨j, hj, hj₀⟩ := hval x hxU
          have hu_x : u (Tuple.sortDesc (fun a ↦ u a x) p) x = t₁ j x := by
            simp [u, hj]
          have hu_x₀ : u (Tuple.sortDesc (fun a ↦ u a x₀) p) x₀ = t₁ j x₀ := by
            change u (σ₀ p) x₀ = t₁ j x₀
            simp [u, hσ₀, hj₀]
          rw [hu_x, hu_x₀]
          exact hdist j
        have hcomp : ContinuousWithinAt
            (fun x ↦ L (u (Tuple.sortDesc (fun a ↦ u a x) p) x)) U x₀ := by
          let g : X → ℝ := fun x ↦ u (Tuple.sortDesc (fun a ↦ u a x) p) x
          have hg₀ : g x₀ = u (σ₀ p) x₀ := rfl
          have hg_lim : ContinuousWithinAt g U x₀ := ht_lim
          have hLpt : ContinuousWithinAt L T_set (g x₀) := by
            rw [hg₀]
            exact hL (u (σ₀ p) x₀) (by simpa [u, hσ₀] using hmaps₁ x₀ hx₀ j₀)
          refine hLpt.comp hg_lim fun x hxU ↦ ?_
          obtain ⟨j, hj, _⟩ := hval x hxU
          simpa [g, u, hj] using hmaps₁ x hxU.1 j
        refine hcomp.congr_of_eventuallyEq
          (Eventually.mono self_mem_nhdsWithin fun x hxU ↦ ?_) ?_
        · obtain ⟨j, hj, _⟩ := hval x hxU
          simp [op, u, hj]
        · obtain ⟨j, hj, hj₀⟩ := hval x₀ ⟨hx₀, by simp⟩
          simp [op, u, hj, hj₀]
      · have hconst : ∀ x ∈ U, ι (Tuple.sortDesc (fun a ↦ u a x) p) = Sum.inr i₀ := by
          intro x hx
          have heq := hu_eq x hx p
          rw [show u (σ₀ p) x₀ = t₂ i₀ x₀ by simp [u, hσ₀]] at heq
          rcases hιx : ι (Tuple.sortDesc (fun a ↦ u a x) p) with j | i
          · simp only [u, hιx, Sum.elim_inl] at heq
            exact absurd heq (hdisj j i₀)
          · simp only [u, hιx, Sum.elim_inr] at heq
            rw [hinj₂ heq]
        have hcomp : ContinuousWithinAt (fun x ↦ op₂ i₀ (t₂ i₀ x)) U x₀ :=
          (hop₂ i₀ (t₂ i₀ x₀) (hmaps₂ x₀ hx₀ i₀)).comp
            ((ht₂ i₀).mono Set.inter_subset_left) fun x hxU ↦ hmaps₂ x hxU.1 i₀
        refine hcomp.congr_of_eventuallyEq
          (Eventually.mono self_mem_nhdsWithin fun x hxU ↦ ?_) ?_
        · simp [op, u, hconst x hxU]
        · simp [op, u, hconst x₀ ⟨hx₀, by simp⟩]
    clear hU_nhds
    have hprod_cont : ∀ (M : ℕ) (f : Fin M → X → H →L[ℂ] H),
        (∀ p, ContinuousWithinAt (f p) U x₀) →
        ContinuousWithinAt (fun x ↦ (List.ofFn fun p : Fin M ↦ f p x).prod) U x₀ := by
      intro M
      induction M with
      | zero => intro _ _; simp [continuousWithinAt_const]
      | succ M ih =>
        intro f hf
        simp_rw [List.ofFn_succ, List.prod_cons]
        exact (hf 0).mul (ih (fun p ↦ f p.succ) (fun p ↦ hf p.succ))
    exact hprod_cont (N₁ + N₂) (fun p x ↦ op (Tuple.sortDesc (fun a ↦ u a x) p) x) hterm
  have hx₀U : x₀ ∈ U := ⟨hx₀, by simp⟩
  have hcont_S : ContinuousWithinAt
      (fun x ↦ (List.ofFn fun p : Fin (N₁ + N₂) ↦
        op (Tuple.sortDesc (fun a ↦ u a x) p) x).prod) S x₀ :=
    hcont_prod.mono_of_mem_nhdsWithin hU_nhds
  exact hcont_S.congr_of_eventuallyEq (Eventually.mono hU_nhds htime_eq) (htime_eq x₀ hx₀U)

/-- Uniform bound on a continuous memory kernel `α u v` over `{0 ≤ v ≤ u ≤ T}`. -/
theorem exists_bound_triangle {α : ℝ → ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1}) :
    ∃ C_α : ℝ, 0 ≤ C_α ∧ ∀ u v : ℝ, 0 ≤ v → v ≤ u → u ≤ T → ‖α u v‖ ≤ C_α := by
  let Δα : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T}
  have hΔα_compact : IsCompact Δα := by
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
        (isCompact_Icc (a := (0 : ℝ)) (b := T))).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_snd).inter
        ((isClosed_le continuous_snd continuous_fst).inter
          (isClosed_le continuous_fst continuous_const))
    · rintro ⟨u, v⟩ ⟨hv0, hvu, huT⟩
      exact ⟨⟨hv0.trans hvu, huT⟩, ⟨hv0, hvu.trans huT⟩⟩
  obtain ⟨C_α, hCα⟩ := hΔα_compact.exists_bound_of_continuousOn
    (hα.mono fun _ hp ↦ ⟨hp.1, hp.2.1⟩)
  exact ⟨C_α, (norm_nonneg (α 0 0)).trans (hCα (0, 0) ⟨le_rfl, le_rfl, hT⟩),
    fun u v hv0 hvu huT ↦ hCα (u, v) ⟨hv0, hvu, huT⟩⟩

/-- Joint continuity of `dysonKernel` in `(r, τ) ∈ [0, T]^k × [0, T]^n`. -/
theorem continuousOn_dysonKernel [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (ψ₀ : H) (k n m : ℕ) (P : Pairing m) {t T : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) (hL : ContinuousOn L (Set.Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1}) :
    ContinuousOn (fun p : (Fin k → ℝ) × (Fin n → ℝ) ↦ dysonKernel L α ψ₀ k p.1 n m P t p.2)
      ((Set.pi Set.univ fun _ : Fin k ↦ Set.Icc 0 T) ×ˢ
        (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc 0 T)) := by
  let K₁ : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k ↦ Set.Icc 0 T
  let K₂ : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc 0 T
  let K : Set ((Fin k → ℝ) × (Fin n → ℝ)) := K₁ ×ˢ K₂
  have hT : 0 ≤ T := ht.trans htT
  obtain ⟨C_L, hCL⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  have hCL_nonneg : 0 ≤ C_L := (norm_nonneg (L 0)).trans (hCL 0 ⟨le_rfl, hT⟩)
  obtain ⟨C_α, hCα_nonneg, hCα⟩ := exists_bound_triangle hT hα
  let F : ((Fin k → ℝ) × (Fin n → ℝ)) → (Fin (2 * m) → ℝ) → H := fun p s' ↦
    ((-1 : ℂ) ^ m * pairingBathFactor α P s') •
      (timeOrder (stochOpList L p.1 ++ stochOpList L p.2 ++ pairingOpList L P s')) ψ₀
  let X_tot := ((Fin k → ℝ) × (Fin n → ℝ)) × (Fin (2 * m) → ℝ)
  let S_tot : Set X_tot := K ×ˢ orderedSimplex (2 * m) t
  have hF_joint_cont : ∀ p₀ ∈ K, ∀ s'₀ ∈ orderedSimplex (2 * m) t,
      (∀ (i : Fin (2 * m)) (a : Fin k), s'₀ i ≠ p₀.1 a) →
      (∀ (i : Fin (2 * m)) (j : Fin n), s'₀ i ≠ p₀.2 j) →
      ContinuousWithinAt (fun q : X_tot ↦ F q.1 q.2) S_tot (p₀, s'₀) := by
    intro p₀ hp₀ s'₀ hs'₀ hne1 hne2
    have hbath : ContinuousWithinAt
        (fun q : X_tot ↦ (-1 : ℂ) ^ m * pairingBathFactor α P q.2) S_tot (p₀, s'₀) := by
      refine continuousWithinAt_const.mul ?_
      have heq_pb : (fun q : X_tot ↦ pairingBathFactor α P q.2) =
          fun q : X_tot ↦ ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ i < P i),
            α (q.2 (P i)) (q.2 i) := by
        ext q
        exact pairingBathFactor_def α P q.2
      rw [heq_pb]
      refine tendsto_finsetProd _ fun i hi ↦ ?_
      have hiP : i < P i := (Finset.mem_filter.1 hi).2
      let g : X_tot → ℝ × ℝ := fun q ↦ (q.2 (P i), q.2 i)
      have hsub : g (p₀, s'₀) ∈ {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} :=
        ⟨(hs'₀.1 i).le, (hs'₀.2.2 hiP).le⟩
      have hpair : ContinuousWithinAt g S_tot (p₀, s'₀) :=
        (((continuous_apply (P i)).comp continuous_snd).prodMk
          ((continuous_apply i).comp continuous_snd)).continuousWithinAt
      have hmap : Set.MapsTo g S_tot {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} :=
        fun q hq ↦ ⟨(hq.2.1 i).le, (hq.2.2.2 hiP).le⟩
      exact (hα (g (p₀, s'₀)) hsub).comp hpair hmap
    let t₁ : Fin (k + n) → X_tot → ℝ := fun u q ↦
      Fin.append q.1.1 q.1.2 u
    let t₂ : Fin (2 * m) → X_tot → ℝ := fun i q ↦ q.2 (Fin.rev i)
    let op₂ : Fin (2 * m) → ℝ → (H →L[ℂ] H) := fun i x ↦
      if Fin.rev i < P (Fin.rev i) then L x else ContinuousLinearMap.adjoint (L x)
    have hperm_q : ∀ q : X_tot,
        (stochOpList L q.1.1 ++ stochOpList L q.1.2 ++ pairingOpList L P q.2).Perm
          ((List.ofFn fun u : Fin (k + n) ↦ (t₁ u q, L (t₁ u q))) ++
            (List.ofFn fun i : Fin (2 * m) ↦ (t₂ i q, op₂ i (t₂ i q)))) := by
      intro q
      have h1 : stochOpList L q.1.1 ++ stochOpList L q.1.2 =
          List.ofFn (fun j : Fin k ↦ (q.1.1 (Fin.rev j), L (q.1.1 (Fin.rev j)))) ++
          List.ofFn (fun j : Fin n ↦ (q.1.2 (Fin.rev j), L (q.1.2 (Fin.rev j)))) := by
        rw [stochOpList_def, stochOpList_def, list_ofFn_finRange_reverse,
          list_ofFn_finRange_reverse]
      have h2 : pairingOpList L P q.2 =
          List.ofFn (fun i : Fin (2 * m) ↦ (t₂ i q, op₂ i (t₂ i q))) := by
        rw [pairingOpList_def, list_ofFn_finRange_reverse]
      have hperm1 : (List.ofFn (fun j : Fin k ↦ (q.1.1 (Fin.rev j), L (q.1.1 (Fin.rev j)))) ++
          List.ofFn (fun j : Fin n ↦ (q.1.2 (Fin.rev j), L (q.1.2 (Fin.rev j))))).Perm
          (List.ofFn fun u : Fin (k + n) ↦ (t₁ u q, L (t₁ u q))) := by
        have hp1 := (Fin.revPerm (n := k)).ofFn_comp_perm (fun j ↦ (q.1.1 j, L (q.1.1 j)))
        have hp2 := (Fin.revPerm (n := n)).ofFn_comp_perm (fun j ↦ (q.1.2 j, L (q.1.2 j)))
        refine (hp1.append hp2).trans (List.Perm.of_eq ?_)
        rw [← List.ofFn_fin_append]
        congr 1
        funext u
        refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) u <;>
          simp [t₁, Fin.append_left, Fin.append_right]
      rw [h1, h2]
      exact hperm1.append (List.Perm.refl _)
    have ht₁_cont : ∀ u : Fin (k + n), ContinuousWithinAt (t₁ u) S_tot (p₀, s'₀) := by
      intro u
      refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) u
      · have hfn : t₁ (Fin.castAdd n a) = fun q : X_tot ↦ q.1.1 a := by
          ext q; simp [t₁, Fin.append_left]
        rw [hfn]
        exact ((continuous_apply a).comp (continuous_fst.comp continuous_fst)).continuousWithinAt
      · have hfn : t₁ (Fin.natAdd k j) = fun q : X_tot ↦ q.1.2 j := by
          ext q; simp [t₁, Fin.append_right]
        rw [hfn]
        exact ((continuous_apply j).comp (continuous_snd.comp continuous_fst)).continuousWithinAt
    have ht₂_cont : ∀ i : Fin (2 * m), ContinuousWithinAt (t₂ i) S_tot (p₀, s'₀) :=
      fun i ↦ ((continuous_apply (Fin.rev i)).comp continuous_snd).continuousWithinAt
    have hmaps₁ : ∀ q ∈ S_tot, ∀ u : Fin (k + n), t₁ u q ∈ Set.Icc 0 T := by
      intro q hq u
      refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) u
      · simpa [t₁, Fin.append_left] using hq.1.1 a (Set.mem_univ a)
      · simpa [t₁, Fin.append_right] using hq.1.2 j (Set.mem_univ j)
    have hmaps₂ : ∀ q ∈ S_tot, ∀ i : Fin (2 * m), t₂ i q ∈ Set.Icc 0 T := by
      intro q hq i
      exact ⟨(hq.2.1 (Fin.rev i)).le, (hq.2.2.1 (Fin.rev i)).le.trans htT⟩
    have hop₂_cont : ∀ i : Fin (2 * m), ContinuousOn (op₂ i) (Set.Icc 0 T) := by
      intro i
      dsimp only [op₂]
      split_ifs
      · exact hL
      · exact ContinuousLinearMap.adjoint.continuous.comp_continuousOn hL
    have hinj₂ : Function.Injective fun i : Fin (2 * m) ↦ t₂ i (p₀, s'₀) :=
      hs'₀.2.2.injective.comp Fin.rev_injective
    have hdisj : ∀ (u : Fin (k + n)) (i : Fin (2 * m)),
        t₁ u (p₀, s'₀) ≠ t₂ i (p₀, s'₀) := by
      intro u i
      refine Fin.addCases (fun a h ↦ ?_) (fun j h ↦ ?_) u
      · simp only [t₁, t₂, Fin.append_left] at h
        exact hne1 (Fin.rev i) a h.symm
      · simp only [t₁, t₂, Fin.append_right] at h
        exact hne2 (Fin.rev i) j h.symm
    have htime_cont := continuousWithinAt_timeOrder_mixed L
      (fun q : X_tot ↦ stochOpList L q.1.1 ++ stochOpList L q.1.2 ++ pairingOpList L P q.2)
      t₁ t₂ op₂ S_tot (Set.Icc 0 T) (p₀, s'₀) ⟨hp₀, hs'₀⟩
      hperm_q ht₁_cont ht₂_cont hmaps₁ hmaps₂ hL hop₂_cont hinj₂ hdisj
    exact hbath.smul (htime_cont.clm_apply continuousWithinAt_const)
  have hF_meas : ∀ p ∈ K,
      AEStronglyMeasurable (F p) (volume.restrict (orderedSimplex (2 * m) t)) := by
    intro p hp
    let bad : Set (Fin (2 * m) → ℝ) :=
      (⋃ (i : Fin (2 * m)) (a : Fin k), {s' | s' i = p.1 a}) ∪
      (⋃ (i : Fin (2 * m)) (j : Fin n), {s' | s' i = p.2 j})
    let S_good : Set (Fin (2 * m) → ℝ) := orderedSimplex (2 * m) t \ bad
    have hS_meas : MeasurableSet S_good := by
      refine (measurableSet_orderedSimplex (2 * m) t).diff (MeasurableSet.union ?_ ?_)
      · exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun a ↦
          (isClosed_eq (continuous_apply i) continuous_const).measurableSet
      · exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
          (isClosed_eq (continuous_apply i) continuous_const).measurableSet
    have hS_ae : S_good =ᵐ[volume.restrict (orderedSimplex (2 * m) t)]
        orderedSimplex (2 * m) t := by
      rw [ae_eq_set]
      refine ⟨by rw [Set.sdiff_eq_empty.2 Set.sdiff_subset, measure_empty], ?_⟩
      · rw [Measure.restrict_apply' (measurableSet_orderedSimplex (2 * m) t)]
        have hsub : (orderedSimplex (2 * m) t \ S_good) ∩ orderedSimplex (2 * m) t ⊆ bad := by
          intro s' hs'; by_contra hnot; exact hs'.1.2 ⟨hs'.2, hnot⟩
        refine measure_mono_null hsub (measure_union_null ?_ ?_)
        · exact measure_iUnion_null fun i ↦ measure_iUnion_null fun a ↦
            volume_coord_eq_zero' i (p.1 a)
        · exact measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
            volume_coord_eq_zero' i (p.2 j)
    have hF_cont : ContinuousOn (F p) S_good := by
      intro s'₀ hs'₀
      have hne1 : ∀ (i : Fin (2 * m)) (a : Fin k), s'₀ i ≠ p.1 a := by
        intro i a h
        exact hs'₀.2 (Or.inl (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨a, h⟩⟩))
      have hne2 : ∀ (i : Fin (2 * m)) (j : Fin n), s'₀ i ≠ p.2 j := by
        intro i j h
        exact hs'₀.2 (Or.inr (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, h⟩⟩))
      have hpt : ContinuousWithinAt (fun s' ↦ (p, s')) S_good s'₀ :=
        (Continuous.prodMk_right p).continuousWithinAt
      have hsub : Set.MapsTo (fun s' ↦ (p, s')) S_good S_tot := fun _ hs' ↦ ⟨hp, hs'.1⟩
      exact (hF_joint_cont p hp s'₀ hs'₀.1 hne1 hne2).comp hpt hsub
    have hvol_eq : volume.restrict S_good =
        (volume.restrict (orderedSimplex (2 * m) t)).restrict S_good := by
      rw [Measure.restrict_restrict hS_meas, Set.inter_eq_left.2 Set.sdiff_subset]
    have hmeas_good : AEStronglyMeasurable (F p)
        ((volume.restrict (orderedSimplex (2 * m) t)).restrict S_good) :=
      hvol_eq ▸ hF_cont.aestronglyMeasurable hS_meas
    rw [Measure.restrict_congr_set hS_ae, Measure.restrict_restrict
      (measurableSet_orderedSimplex (2 * m) t), Set.inter_self] at hmeas_good
    exact hmeas_good
  let C_tot : ℝ := C_α ^ m * C_L ^ (k + n + 2 * m) * ‖ψ₀‖
  have hF_bound : ∀ p ∈ K, ∀ s' ∈ orderedSimplex (2 * m) t, ‖F p s'‖ ≤ C_tot := by
    intro p hp s' hs'
    rw [norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hbath_le : ‖pairingBathFactor α P s'‖ ≤ C_α ^ m := by
      refine norm_pairingBathFactor_le α P s' fun i hiP ↦ ?_
      exact hCα (s' (P i)) (s' i) (hs'.1 i).le (hs'.2.2 hiP).le ((hs'.2.1 (P i)).le.trans htT)
    have htime_le : ‖(timeOrder (stochOpList L p.1 ++ stochOpList L p.2 ++
        pairingOpList L P s')) ψ₀‖ ≤ C_L ^ (k + n + 2 * m) * ‖ψ₀‖ := by
      refine (ContinuousLinearMap.le_opNorm _ ψ₀).trans ?_
      refine mul_le_mul_of_nonneg_right ((norm_timeOrder_clm_le _).trans ?_) (norm_nonneg ψ₀)
      simp only [List.map_append, List.prod_append]
      have hL1 : ((stochOpList L p.1).map fun q ↦ ‖q.2‖).prod ≤ C_L ^ k :=
        norm_stochOpList_prod_le L p.1 fun a ↦ hCL (p.1 a) (hp.1 a (Set.mem_univ a))
      have hL2 : ((stochOpList L p.2).map fun q ↦ ‖q.2‖).prod ≤ C_L ^ n :=
        norm_stochOpList_prod_le L p.2 fun j ↦ hCL (p.2 j) (hp.2 j (Set.mem_univ j))
      have hL3 : ((pairingOpList L P s').map fun q ↦ ‖q.2‖).prod ≤ C_L ^ (2 * m) :=
        norm_pairingOpList_prod_le L P s' fun i ↦
          hCL (s' i) ⟨(hs'.1 i).le, (hs'.2.1 i).le.trans htT⟩
      have hnn1 : 0 ≤ ((stochOpList L p.1).map fun q ↦ ‖q.2‖).prod :=
        List.prod_nonneg fun _ h ↦ by rcases List.mem_map.1 h with ⟨_, _, rfl⟩; exact norm_nonneg _
      have hnn2 : 0 ≤ ((stochOpList L p.2).map fun q ↦ ‖q.2‖).prod :=
        List.prod_nonneg fun _ h ↦ by rcases List.mem_map.1 h with ⟨_, _, rfl⟩; exact norm_nonneg _
      have hnn3 : 0 ≤ ((pairingOpList L P s').map fun q ↦ ‖q.2‖).prod :=
        List.prod_nonneg fun _ h ↦ by rcases List.mem_map.1 h with ⟨_, _, rfl⟩; exact norm_nonneg _
      calc
        ((stochOpList L p.1).map fun q ↦ ‖q.2‖).prod *
            ((stochOpList L p.2).map fun q ↦ ‖q.2‖).prod *
            ((pairingOpList L P s').map fun q ↦ ‖q.2‖).prod
          ≤ C_L ^ k * C_L ^ n * C_L ^ (2 * m) := by
            refine mul_le_mul (mul_le_mul hL1 hL2 hnn2 (pow_nonneg hCL_nonneg k)) hL3 hnn3
              (mul_nonneg (pow_nonneg hCL_nonneg k) (pow_nonneg hCL_nonneg n))
        _ = C_L ^ (k + n + 2 * m) := by ring
    calc
      ‖pairingBathFactor α P s'‖ *
          ‖(timeOrder (stochOpList L p.1 ++ stochOpList L p.2 ++ pairingOpList L P s')) ψ₀‖
        ≤ C_α ^ m * (C_L ^ (k + n + 2 * m) * ‖ψ₀‖) :=
          mul_le_mul hbath_le htime_le (norm_nonneg _) (pow_nonneg hCα_nonneg m)
      _ = C_tot := by ring
  have hKcomp_s : IsCompact (Set.pi Set.univ fun _ : Fin (2 * m) ↦ Set.Icc 0 t) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have : IsFiniteMeasure (volume.restrict (orderedSimplex (2 * m) t)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono (orderedSimplex_subset_Icc (2 * m) t)).trans_lt hKcomp_s.measure_lt_top⟩
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro v ⟨p₀, hp₀⟩ hv_lim
  let p : ℕ → (Fin k → ℝ) × (Fin n → ℝ) := fun ν ↦ v ν
  have hp_mem : ∀ ν, p ν ∈ K := fun ν ↦ (v ν).2
  have hp_lim : Tendsto p atTop (𝓝 p₀) := tendsto_subtype_rng.1 hv_lim
  change Tendsto (fun ν ↦ ∫ s' in orderedSimplex (2 * m) t, F (p ν) s') atTop
    (𝓝 (∫ s' in orderedSimplex (2 * m) t, F p₀ s'))
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_tot)
    (fun ν ↦ hF_meas (p ν) (hp_mem ν)) (integrable_const C_tot) ?_ ?_
  · intro ν
    filter_upwards [ae_restrict_mem (measurableSet_orderedSimplex (2 * m) t)] with s' hs'
    exact hF_bound (p ν) (hp_mem ν) s' hs'
  · have hnull1 : volume (⋃ (i : Fin (2 * m)) (a : Fin k),
        {s' : Fin (2 * m) → ℝ | s' i = p₀.1 a}) = 0 :=
      measure_iUnion_null fun i ↦ measure_iUnion_null fun a ↦ volume_coord_eq_zero' i (p₀.1 a)
    have hnull2 : volume (⋃ (i : Fin (2 * m)) (j : Fin n),
        {s' : Fin (2 * m) → ℝ | s' i = p₀.2 j}) = 0 :=
      measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ volume_coord_eq_zero' i (p₀.2 j)
    have hae1 : ∀ᵐ s' ∂(volume.restrict (orderedSimplex (2 * m) t)),
        ∀ (i : Fin (2 * m)) (a : Fin k), s' i ≠ p₀.1 a := by
      rw [ae_iff, ← nonpos_iff_eq_zero]
      refine (Measure.restrict_le_self _).trans ((measure_mono fun s' hs' ↦ ?_).trans hnull1.le)
      push Not at hs'; rcases hs' with ⟨i, a, h⟩
      exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨a, h⟩⟩
    have hae2 : ∀ᵐ s' ∂(volume.restrict (orderedSimplex (2 * m) t)),
        ∀ (i : Fin (2 * m)) (j : Fin n), s' i ≠ p₀.2 j := by
      rw [ae_iff, ← nonpos_iff_eq_zero]
      refine (Measure.restrict_le_self _).trans ((measure_mono fun s' hs' ↦ ?_).trans hnull2.le)
      push Not at hs'; rcases hs' with ⟨i, j, h⟩
      exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, h⟩⟩
    filter_upwards [ae_restrict_mem (measurableSet_orderedSimplex (2 * m) t), hae1, hae2]
      with s' hs' hne1 hne2
    have hc := hF_joint_cont p₀ hp₀ s' hs' hne1 hne2
    have htend : Tendsto (fun ν ↦ (p ν, s')) atTop (𝓝[S_tot] (p₀, s')) :=
      tendsto_nhdsWithin_iff.2
        ⟨hp_lim.prodMk_nhds tendsto_const_nhds, Eventually.of_forall fun ν ↦ ⟨hp_mem ν, hs'⟩⟩
    exact hc.tendsto.comp htend

/-- Cube representation of the `k`-inserted Dyson component (`\eqref{eq:solution_cube}`). -/
theorem dysonInsertedComponent_eq_cube [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (r : Fin k → ℝ) (n m : ℕ)
    {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hr : ∀ i : Fin k, r i ∈ Set.Icc 0 T) (hL : ContinuousOn L (Set.Icc 0 T))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 T)) :
    dysonInsertedComponent L α z ψ₀ k r n m t =
      ((n ! : ℂ)⁻¹) • ∫ τ in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc 0 t),
        (∏ j : Fin n, starRingEnd ℂ (z (τ j))) •
          ∑ P : Pairing m, dysonKernel L α ψ₀ k r n m P t τ := by
  rw [dysonInsertedComponent_eq_kernel]
  let K_t : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc 0 t
  let K_T : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc 0 T
  have hsub : K_t ⊆ K_T := Set.pi_mono fun _ _ ↦ Set.Icc_subset_Icc_right htT
  have hdk_cont := continuousOn_dysonKernel L α ψ₀ k n m
  have hK_cont : ∀ P : Pairing m,
      ContinuousOn (fun τ : Fin n → ℝ ↦ dysonKernel L α ψ₀ k r n m P t τ) K_t := fun P ↦
    (hdk_cont P ht htT hL hα).comp (f := fun τ : Fin n → ℝ ↦ (r, τ))
      (Continuous.prodMk_right r).continuousOn (fun τ hτ ↦ ⟨fun i _ ↦ hr i, hsub hτ⟩)
  have hz_prod : ContinuousOn
      (fun τ : Fin n → ℝ ↦ ∏ j : Fin n, starRingEnd ℂ (z (τ j))) K_t := by
    refine continuousOn_finsetProd Finset.univ fun j _ ↦ ?_
    exact Complex.continuous_conj.continuousOn.comp
      ((hz.mono (Set.Icc_subset_Icc_right htT)).comp
        (continuous_apply j).continuousOn fun τ hτ ↦ hτ j (Set.mem_univ j))
      fun _ _ ↦ Set.mem_univ _
  have hterm_cube : ∀ P : Pairing m,
      MeasureTheory.orderedSimplexIntegral n t (fun τ ↦
        (∏ j : Fin n, starRingEnd ℂ (z (τ j))) • dysonKernel L α ψ₀ k r n m P t τ) =
      ((n ! : ℝ)⁻¹) • ∫ τ in K_t,
        (∏ j : Fin n, starRingEnd ℂ (z (τ j))) • dysonKernel L α ψ₀ k r n m P t τ := fun P ↦ by
    refine orderedSimplexIntegral_eq_inv_factorial_mul_cube (hz_prod.smul (hK_cont P)) fun σ τ ↦ ?_
    change (∏ j : Fin n, starRingEnd ℂ (z (τ (σ j)))) •
        dysonKernel L α ψ₀ k r n m P t (τ ∘ σ) =
      (∏ j : Fin n, starRingEnd ℂ (z (τ j))) • dysonKernel L α ψ₀ k r n m P t τ
    rw [dysonKernel_symm L α ψ₀ k r n m P t τ σ]
    congr 1; exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  simp_rw [hterm_cube, ← Finset.smul_sum]
  have hint_P : ∀ P ∈ (Finset.univ : Finset (Pairing m)),
      IntegrableOn (fun τ : Fin n → ℝ ↦
        (∏ j : Fin n, starRingEnd ℂ (z (τ j))) • dysonKernel L α ψ₀ k r n m P t τ)
        K_t volume := fun P _ ↦
    (hz_prod.smul (hK_cont P)).integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  rw [← MeasureTheory.integral_finsetSum Finset.univ hint_P]
  have h1 : ∀ v : H, ((n ! : ℝ)⁻¹ : ℝ) • v = ((n ! : ℂ)⁻¹) • v := fun v ↦ by
    rw [← Complex.coe_smul]; simp
  rw [h1]; congr 1
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
  dsimp only; rw [← Finset.smul_sum]


end DysonKernel

end Papers.arxiv_2607_25427
