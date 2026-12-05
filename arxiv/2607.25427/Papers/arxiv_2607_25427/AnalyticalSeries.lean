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

public import Papers.arxiv_2607_25427.AnalyticalKernel

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Dyson Series Convergence and Compact Memory-Kernel Form for Linear NMQSD

Formalization of factorial norm bounds, absolute summability, joint Bochner integrability, and the
compact memory-kernel representation (`\eqref{eq:solution_compact}`) from Section 2.1 of
Zhenning Cai and Quanhui Zhu, *A General First- and Second-Order Numerical Solver for
Non-Markovian Quantum State Diffusion* (`arXiv:2607.25427v1`).

## Main declarations

* `Papers.arxiv_2607_25427.norm_dysonInsertedComponent_le`,
  `Papers.arxiv_2607_25427.norm_dysonComponent_le`.
* `Papers.arxiv_2607_25427.summable_dysonInsertedComponent`,
  `Papers.arxiv_2607_25427.summable_dysonComponent`.
* `Papers.arxiv_2607_25427.integrableOn_dysonIntegrand`,
  `Papers.arxiv_2607_25427.summable_dysonCompactInner`,
  `Papers.arxiv_2607_25427.summable_dysonMemory_series`,
  `Papers.arxiv_2607_25427.summable_dyson_stochastic_branch`,
  `Papers.arxiv_2607_25427.dysonComponent_zero_right`,
  `Papers.arxiv_2607_25427.dyson_stochastic_branch_eq`,
  `Papers.arxiv_2607_25427.dyson_stochastic_branch_eq_cube`,
  `Papers.arxiv_2607_25427.nmqsdSolution_eq_compact`,
  `Papers.arxiv_2607_25427.nmqsdSolution_eq_compact_of_zero_noise`.

## Source correspondence

* Section 2.1: Series convergence (`\eqref{eq:solution}`),
  stochastic branch resummation (`doc_arxiv.tex:368-387`), and compact memory-kernel representation
  (`\eqref{eq:solution_compact}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology VolterraCalculus
open scoped ComplexConjugate ENNReal Nat

namespace Papers.arxiv_2607_25427

section DysonSeries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Norm bound on `dysonInsertedComponent` (`\eqref{eq:solution}`). -/
theorem norm_dysonInsertedComponent_le [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (r : Fin k → ℝ) (n m : ℕ)
    {t T C_L C_α C_z : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hCL_nonneg : 0 ≤ C_L) (hCα_nonneg : 0 ≤ C_α) (hCz_nonneg : 0 ≤ C_z)
    (hLr : ∀ i : Fin k, ‖L (r i)‖ ≤ C_L) (hL : ∀ x ∈ Set.Icc 0 T, ‖L x‖ ≤ C_L)
    (hα : ∀ u v : ℝ, 0 ≤ v → v ≤ u → u ≤ T → ‖α u v‖ ≤ C_α)
    (hz : ∀ x ∈ Set.Icc 0 T, ‖z x‖ ≤ C_z) :
    ‖dysonInsertedComponent L α z ψ₀ k r n m t‖ ≤
      ‖ψ₀‖ * C_L ^ k * ((C_z * C_L * T) ^ n / (n ! : ℝ)) *
        ((C_α * C_L ^ 2 * T ^ 2 / 2) ^ m / (m ! : ℝ)) := by
  have hT : 0 ≤ T := ht.trans htT
  let M_in : ℝ := ‖ψ₀‖ * C_L ^ (k + n + 2 * m) * C_z ^ n * C_α ^ m
  have hM_in_nonneg : 0 ≤ M_in := by positivity
  have hinner : ∀ P : Pairing m, ∀ τ ∈ orderedSimplex n t,
      ‖MeasureTheory.orderedSimplexIntegral (2 * m) t fun s' ↦
        ((-1 : ℂ) ^ m * (∏ j : Fin n, starRingEnd ℂ (z (τ j))) * pairingBathFactor α P s') •
          (timeOrder (stochOpList L r ++ stochOpList L τ ++ pairingOpList L P s')) ψ₀‖ ≤
      M_in * T ^ (2 * m) / ((2 * m)! : ℝ) := fun P τ hτ ↦ by
    have hpt : ∀ s' ∈ orderedSimplex (2 * m) t,
        ‖((-1 : ℂ) ^ m * (∏ j : Fin n, starRingEnd ℂ (z (τ j))) * pairingBathFactor α P s') •
          (timeOrder (stochOpList L r ++ stochOpList L τ ++ pairingOpList L P s')) ψ₀‖ ≤
        M_in := fun s' hs' ↦ by
      rw [norm_smul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hz_le : ‖∏ j : Fin n, starRingEnd ℂ (z (τ j))‖ ≤ C_z ^ n := by
        rw [norm_prod]
        calc ∏ j : Fin n, ‖starRingEnd ℂ (z (τ j))‖
            ≤ ∏ _j : Fin n, C_z := by
              gcongr with j _
              rw [Complex.norm_conj]
              exact hz (τ j) ⟨(hτ.1 j).le, (hτ.2.1 j).le.trans htT⟩
          _ = C_z ^ n := by simp
      have hbath_le : ‖pairingBathFactor α P s'‖ ≤ C_α ^ m :=
        norm_pairingBathFactor_le α P s' fun i hiP ↦
          hα (s' (P i)) (s' i) (hs'.1 i).le (hs'.2.2 hiP).le ((hs'.2.1 (P i)).le.trans htT)
      have htime_le : ‖(timeOrder (stochOpList L r ++ stochOpList L τ ++
          pairingOpList L P s')) ψ₀‖ ≤ C_L ^ (k + n + 2 * m) * ‖ψ₀‖ := by
        refine (ContinuousLinearMap.le_opNorm _ ψ₀).trans ?_
        refine mul_le_mul_of_nonneg_right ((norm_timeOrder_clm_le _).trans ?_) (norm_nonneg ψ₀)
        simp only [List.map_append, List.prod_append]
        have hL1 := norm_stochOpList_prod_le L r hLr
        have hL2 := norm_stochOpList_prod_le L τ fun j ↦
          hL (τ j) ⟨(hτ.1 j).le, (hτ.2.1 j).le.trans htT⟩
        have hL3 := norm_pairingOpList_prod_le L P s' fun i ↦
          hL (s' i) ⟨(hs'.1 i).le, (hs'.2.1 i).le.trans htT⟩
        have hnn1 : 0 ≤ ((stochOpList L r).map fun q ↦ ‖q.2‖).prod :=
          List.prod_nonneg fun _ h ↦ by rcases List.mem_map.1 h with ⟨_, _, rfl⟩; simp
        have hnn2 : 0 ≤ ((stochOpList L τ).map fun q ↦ ‖q.2‖).prod :=
          List.prod_nonneg fun _ h ↦ by rcases List.mem_map.1 h with ⟨_, _, rfl⟩; simp
        have hnn3 : 0 ≤ ((pairingOpList L P s').map fun q ↦ ‖q.2‖).prod :=
          List.prod_nonneg fun _ h ↦ by rcases List.mem_map.1 h with ⟨_, _, rfl⟩; simp
        calc
          ((stochOpList L r).map fun q ↦ ‖q.2‖).prod *
              ((stochOpList L τ).map fun q ↦ ‖q.2‖).prod *
              ((pairingOpList L P s').map fun q ↦ ‖q.2‖).prod
            ≤ C_L ^ k * C_L ^ n * C_L ^ (2 * m) :=
              mul_le_mul (mul_le_mul hL1 hL2 hnn2 (pow_nonneg hCL_nonneg k)) hL3 hnn3
                (mul_nonneg (pow_nonneg hCL_nonneg k) (pow_nonneg hCL_nonneg n))
          _ = C_L ^ (k + n + 2 * m) := by ring
      calc
        ‖∏ j : Fin n, starRingEnd ℂ (z (τ j))‖ * ‖pairingBathFactor α P s'‖ *
            ‖(timeOrder (stochOpList L r ++ stochOpList L τ ++ pairingOpList L P s')) ψ₀‖
          ≤ C_z ^ n * C_α ^ m * (C_L ^ (k + n + 2 * m) * ‖ψ₀‖) :=
            mul_le_mul (mul_le_mul hz_le hbath_le (norm_nonneg _) (pow_nonneg hCz_nonneg n))
              htime_le (norm_nonneg _) (mul_nonneg (pow_nonneg hCz_nonneg n)
                (pow_nonneg hCα_nonneg m))
        _ = M_in := by ring
    refine (norm_orderedSimplexIntegral_le ht hpt).trans ?_; gcongr
  have houter : ∀ P : Pairing m,
      ‖MeasureTheory.orderedSimplexIntegral n t fun τ ↦
        MeasureTheory.orderedSimplexIntegral (2 * m) t fun s' ↦
          ((-1 : ℂ) ^ m * (∏ j : Fin n, starRingEnd ℂ (z (τ j))) * pairingBathFactor α P s') •
            (timeOrder (stochOpList L r ++ stochOpList L τ ++ pairingOpList L P s')) ψ₀‖ ≤
      (M_in * T ^ (2 * m) / ((2 * m)! : ℝ)) * T ^ n / (n ! : ℝ) := fun P ↦ by
    refine (norm_orderedSimplexIntegral_le ht (hinner P)).trans ?_; gcongr
  rw [dysonInsertedComponent_def]
  refine (norm_sum_le Finset.univ _).trans ?_
  calc
    ∑ P : Pairing m,
        ‖MeasureTheory.orderedSimplexIntegral n t fun τ ↦
          MeasureTheory.orderedSimplexIntegral (2 * m) t fun s' ↦
            ((-1 : ℂ) ^ m * (∏ j : Fin n, starRingEnd ℂ (z (τ j))) * pairingBathFactor α P s') •
              (timeOrder (stochOpList L r ++ stochOpList L τ ++ pairingOpList L P s')) ψ₀‖
      ≤ ∑ _P : Pairing m, (M_in * T ^ (2 * m) / ((2 * m)! : ℝ)) * T ^ n / (n ! : ℝ) :=
        Finset.sum_le_sum fun P _ ↦ houter P
    _ = (Fintype.card (Pairing m) : ℝ) *
          ((M_in * T ^ (2 * m) / ((2 * m)! : ℝ)) * T ^ n / (n ! : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = M_in * (T ^ n / (n ! : ℝ)) * (T ^ (2 * m) *
          ((Fintype.card (Pairing m) : ℝ) / ((2 * m)! : ℝ))) := by ring
    _ = M_in * (T ^ n / (n ! : ℝ)) * (T ^ (2 * m) * ((2 : ℝ) ^ m * (m ! : ℝ))⁻¹) := by
        rw [card_pairing_div_factorial m]
    _ = ‖ψ₀‖ * C_L ^ k * ((C_z * C_L * T) ^ n / (n ! : ℝ)) *
          ((C_α * C_L ^ 2 * T ^ 2 / 2) ^ m / (m ! : ℝ)) := by
        dsimp only [M_in]
        have hpow1 : C_L ^ (k + n + 2 * m) = C_L ^ k * C_L ^ n * (C_L ^ 2) ^ m := by
          rw [pow_add, pow_add, pow_mul]
        have hmul_pow : (C_z * C_L * T) ^ n = C_z ^ n * C_L ^ n * T ^ n := by ring
        have hmul_pow2 : (C_α * C_L ^ 2 * T ^ 2 / 2) ^ m =
            C_α ^ m * (C_L ^ 2) ^ m * (T ^ (2 * m) * (2 : ℝ)⁻¹ ^ m) := by
          rw [div_eq_mul_inv, mul_pow, mul_pow, mul_pow, pow_mul]; ring
        rw [hpow1, hmul_pow, hmul_pow2, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv,
          ← inv_pow]; ring

/-- Norm bound on `dysonComponent` (`\eqref{eq:solution}`). -/
theorem norm_dysonComponent_le [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (n m : ℕ)
    {t T C_L C_α C_z : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hCL_nonneg : 0 ≤ C_L) (hCα_nonneg : 0 ≤ C_α) (hCz_nonneg : 0 ≤ C_z)
    (hL : ∀ x ∈ Set.Icc 0 T, ‖L x‖ ≤ C_L)
    (hα : ∀ u v : ℝ, 0 ≤ v → v ≤ u → u ≤ T → ‖α u v‖ ≤ C_α)
    (hz : ∀ x ∈ Set.Icc 0 T, ‖z x‖ ≤ C_z) :
    ‖dysonComponent L α z ψ₀ n m t‖ ≤
      ‖ψ₀‖ * ((C_z * C_L * T) ^ n / (n ! : ℝ)) *
        ((C_α * C_L ^ 2 * T ^ 2 / 2) ^ m / (m ! : ℝ)) := by
  rw [dysonComponent_eq_inserted]
  simpa using norm_dysonInsertedComponent_le L α z ψ₀ 0 Fin.elim0 n m ht htT
    hCL_nonneg hCα_nonneg hCz_nonneg (fun i ↦ Fin.elim0 i) hL hα hz

private lemma summable_prod_factorial {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Summable fun p : ℕ × ℕ ↦ (A ^ p.1 / (p.1 ! : ℝ)) * (B ^ p.2 / (p.2 ! : ℝ)) :=
  (Real.summable_pow_div_factorial A).mul_of_nonneg (Real.summable_pow_div_factorial B)
    (fun n ↦ by positivity) (fun m ↦ by positivity)

/-- Summability of `dysonInsertedComponent` over `(n, m) : ℕ × ℕ`. -/
theorem summable_dysonInsertedComponent [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (r : Fin k → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hL : ContinuousOn L (Set.Icc 0 t))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 t)) :
    Summable fun p : ℕ × ℕ ↦ dysonInsertedComponent L α z ψ₀ k r p.1 p.2 t := by
  obtain ⟨C_L0, hCL0⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  obtain ⟨C_α, hCα_nonneg, hCα⟩ := exists_bound_triangle ht hα
  obtain ⟨C_z, hCz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  let C_L : ℝ := max C_L0 (∑ i : Fin k, ‖L (r i)‖)
  have hCL_nonneg : 0 ≤ C_L := le_max_of_le_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hCz_nonneg : 0 ≤ C_z := (norm_nonneg (z 0)).trans (hCz 0 ⟨le_rfl, ht⟩)
  have hLr : ∀ i : Fin k, ‖L (r i)‖ ≤ C_L := fun i ↦
    (Finset.single_le_sum (fun x _ ↦ norm_nonneg (L (r x))) (Finset.mem_univ i)).trans
      (le_max_right C_L0 _)
  have hL' : ∀ x ∈ Set.Icc 0 t, ‖L x‖ ≤ C_L := fun x hx ↦
    (hCL0 x hx).trans (le_max_left _ _)
  have hsum_major : Summable fun p : ℕ × ℕ ↦
      ‖ψ₀‖ * C_L ^ k * ((C_z * C_L * t) ^ p.1 / (p.1 ! : ℝ)) *
        ((C_α * C_L ^ 2 * t ^ 2 / 2) ^ p.2 / (p.2 ! : ℝ)) := by
    have h1 := (summable_prod_factorial (by positivity : 0 ≤ C_z * C_L * t)
      (by positivity : 0 ≤ C_α * C_L ^ 2 * t ^ 2 / 2)).mul_left (‖ψ₀‖ * C_L ^ k)
    exact h1.congr fun p ↦ by ring
  refine Summable.of_norm_bounded hsum_major fun p ↦ ?_
  exact norm_dysonInsertedComponent_le L α z ψ₀ k r p.1 p.2 ht le_rfl
    hCL_nonneg hCα_nonneg hCz_nonneg hLr hL' hCα hCz

/-- Summability of `dysonComponent` over `(n, m) : ℕ × ℕ`. -/
theorem summable_dysonComponent [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) {t : ℝ} (ht : 0 ≤ t)
    (hL : ContinuousOn L (Set.Icc 0 t))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 t)) :
    Summable fun p : ℕ × ℕ ↦ dysonComponent L α z ψ₀ p.1 p.2 t :=
  summable_dysonInsertedComponent L α z ψ₀ 0 Fin.elim0 ht hL hα hz

/-- Equal-coordinate slice `{p : (Fin n → ℝ) × (Fin k → ℝ) | p.1 a = p.2 b}` has zero
product Lebesgue measure. -/
theorem volume_prod_coord_eq_coord_eq_zero {n k : ℕ} (a : Fin n) (b : Fin k) :
    (volume.prod volume) {p : (Fin n → ℝ) × (Fin k → ℝ) | p.1 a = p.2 b} = 0 := by
  have hmeas : MeasurableSet {p : (Fin n → ℝ) × (Fin k → ℝ) | p.1 a = p.2 b} :=
    isClosed_eq ((continuous_apply a).comp continuous_fst)
      ((continuous_apply b).comp continuous_snd) |>.measurableSet
  rw [Measure.measure_prod_null hmeas]
  refine Eventually.of_forall fun τ ↦ ?_
  have hfib : Prod.mk τ ⁻¹' {p : (Fin n → ℝ) × (Fin k → ℝ) | p.1 a = p.2 b} =
      {s : Fin k → ℝ | s b = τ a} := by
    ext s
    simp [eq_comm]
  change volume (Prod.mk τ ⁻¹' {p : (Fin n → ℝ) × (Fin k → ℝ) | p.1 a = p.2 b}) = 0
  rw [hfib]
  exact volume_coord_eq_zero' b (τ a)

/-- Bochner integrability of the `k`-inserted Dyson integrand over
`orderedSimplex n t ×ˢ orderedSimplex (2 * m) t`. -/
theorem integrableOn_dysonIntegrand [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (k : ℕ) (r : Fin k → ℝ) (n m : ℕ) (P : Pairing m)
    {t : ℝ} (ht : 0 ≤ t) (hL : ContinuousOn L (Set.Icc 0 t))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 t)) :
    IntegrableOn (fun q : (Fin n → ℝ) × (Fin (2 * m) → ℝ) ↦
      ((-1 : ℂ) ^ m * (∏ j : Fin n, starRingEnd ℂ (z (q.1 j))) * pairingBathFactor α P q.2) •
        (timeOrder (stochOpList L r ++ stochOpList L q.1 ++ pairingOpList L P q.2)) ψ₀)
      (orderedSimplex n t ×ˢ orderedSimplex (2 * m) t) (volume.prod volume) := by
  obtain ⟨C_L0, hCL0⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  obtain ⟨C_α, hCα_nonneg, hCα⟩ := exists_bound_triangle ht hα
  obtain ⟨C_z, hCz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  let C_L : ℝ := max C_L0 (∑ i : Fin k, ‖L (r i)‖)
  have hCL_nonneg : 0 ≤ C_L := le_max_of_le_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hCz_nonneg : 0 ≤ C_z := (norm_nonneg (z 0)).trans (hCz 0 ⟨le_rfl, ht⟩)
  let S_prod : Set ((Fin n → ℝ) × (Fin (2 * m) → ℝ)) :=
    orderedSimplex n t ×ˢ orderedSimplex (2 * m) t
  let bad : Set ((Fin n → ℝ) × (Fin (2 * m) → ℝ)) :=
    (⋃ (j : Fin n) (i : Fin (2 * m)), {q | q.1 j = q.2 i}) ∪
    (⋃ (a : Fin k) (i : Fin (2 * m)), {q | q.2 i = r a})
  let S_good : Set ((Fin n → ℝ) × (Fin (2 * m) → ℝ)) := S_prod \ bad
  have hS_prod_meas : MeasurableSet S_prod :=
    (measurableSet_orderedSimplex n t).prod (measurableSet_orderedSimplex (2 * m) t)
  have hS_good_meas : MeasurableSet S_good := by
    refine hS_prod_meas.diff (MeasurableSet.union ?_ ?_)
    · exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun i ↦
        (isClosed_eq ((continuous_apply j).comp continuous_fst)
          ((continuous_apply i).comp continuous_snd)).measurableSet
    · exact MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun i ↦
        (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const).measurableSet
  have hS_ae : S_good =ᵐ[(volume.prod volume).restrict S_prod] S_prod := by
    rw [ae_eq_set]
    refine ⟨by rw [Set.sdiff_eq_empty.2 Set.sdiff_subset, measure_empty], ?_⟩
    rw [Measure.restrict_apply' hS_prod_meas]
    have hsub : (S_prod \ S_good) ∩ S_prod ⊆ bad := by
      intro q hq; by_contra hnot; exact hq.1.2 ⟨hq.2, hnot⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · exact measure_iUnion_null fun j ↦ measure_iUnion_null fun i ↦
        volume_prod_coord_eq_coord_eq_zero j i
    · refine measure_iUnion_null fun a ↦ measure_iUnion_null fun i ↦ ?_
      have hmeas : MeasurableSet {q : (Fin n → ℝ) × (Fin (2 * m) → ℝ) | q.2 i = r a} :=
        (isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const).measurableSet
      rw [Measure.measure_prod_null hmeas]
      exact Eventually.of_forall fun _ ↦ volume_coord_eq_zero' i (r a)
  let F : (Fin n → ℝ) × (Fin (2 * m) → ℝ) → H := fun q ↦
    ((-1 : ℂ) ^ m * (∏ j : Fin n, starRingEnd ℂ (z (q.1 j))) * pairingBathFactor α P q.2) •
      (timeOrder (stochOpList L r ++ stochOpList L q.1 ++ pairingOpList L P q.2)) ψ₀
  let B : Finset ℝ := (Finset.univ.image r).filter (· ∉ Set.Icc 0 t)
  let T_tot : Set ℝ := Set.Icc 0 t ∪ (B : Set ℝ)
  have hL_tot : ContinuousOn L T_tot := by
    intro x hx
    rcases hx with hxIcc | hxB
    · have hx_not_B : x ∉ (B : Set ℝ) := fun h ↦ (Finset.mem_filter.1 h).2 hxIcc
      refine (hL x hxIcc).mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))
      rw [mem_nhdsWithin]
      refine ⟨(B : Set ℝ)ᶜ, B.finite_toSet.isClosed.isOpen_compl, hx_not_B, ?_⟩
      rintro y ⟨hyC, hyT⟩
      cases hyT with
      | inl hy1 => exact hy1
      | inr hy2 => exact absurd hy2 hyC
    · have hx_not_Icc : x ∉ Set.Icc 0 t := (Finset.mem_filter.1 hxB).2
      let C_set : Set ℝ := Set.Icc 0 t ∪ ((B.erase x : Finset ℝ) : Set ℝ)
      have hC_closed : IsClosed C_set := isClosed_Icc.union (B.erase x).finite_toSet.isClosed
      have hxC : x ∉ C_set := fun h ↦ by
        cases h with
        | inl h1 => exact hx_not_Icc h1
        | inr h2 => exact Finset.notMem_erase x B h2
      have hx_mem : ({x} : Set ℝ) ∈ 𝓝[T_tot] x := by
        rw [mem_nhdsWithin]
        refine ⟨C_setᶜ, hC_closed.isOpen_compl, hxC, ?_⟩
        rintro y ⟨hyC, hyT⟩
        by_contra hyx
        exact hyC (by
          cases hyT with
          | inl hy1 => exact Or.inl hy1
          | inr hy2 => exact Or.inr (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hyx, hy2⟩)))
      rw [ContinuousWithinAt, tendsto_nhds]
      intro U hU hxU
      filter_upwards [hx_mem] with y hy
      rw [Set.mem_singleton_iff.1 hy]
      exact hxU
  have hF_cont : ContinuousOn F S_good := by
    intro q₀ hq₀
    have hne_cross : ∀ (j : Fin n) (i : Fin (2 * m)), q₀.1 j ≠ q₀.2 i := fun j i h ↦
      hq₀.2 (Or.inl (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨i, h⟩⟩))
    have hne_r : ∀ (a : Fin k) (i : Fin (2 * m)), q₀.2 i ≠ r a := fun a i h ↦
      hq₀.2 (Or.inr (Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨i, h⟩⟩))
    have hcoeff : ContinuousWithinAt (fun q : (Fin n → ℝ) × (Fin (2 * m) → ℝ) ↦
        (-1 : ℂ) ^ m * (∏ j : Fin n, starRingEnd ℂ (z (q.1 j))) * pairingBathFactor α P q.2)
        S_good q₀ := by
      refine (continuousWithinAt_const.mul ?_).mul ?_
      · refine tendsto_finsetProd Finset.univ fun j _ ↦ ?_
        exact Complex.continuous_conj.continuousWithinAt.comp
          ((hz (q₀.1 j) ⟨(hq₀.1.1.1 j).le, (hq₀.1.1.2.1 j).le⟩).comp
            (f := fun q : (Fin n → ℝ) × (Fin (2 * m) → ℝ) ↦ q.1 j)
            ((continuous_apply j).comp continuous_fst).continuousWithinAt
            fun q hq ↦ ⟨(hq.1.1.1 j).le, (hq.1.1.2.1 j).le⟩)
          fun _ _ ↦ Set.mem_univ _
      · have heq_pb : (fun q : (Fin n → ℝ) × (Fin (2 * m) → ℝ) ↦ pairingBathFactor α P q.2) =
            fun q ↦ ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * m) ↦ i < P i),
              α (q.2 (P i)) (q.2 i) := by
          ext q; exact pairingBathFactor_def α P q.2
        rw [heq_pb]
        refine tendsto_finsetProd _ fun i hi ↦ ?_
        have hiP : i < P i := (Finset.mem_filter.1 hi).2
        have hsub : (q₀.2 (P i), q₀.2 i) ∈ {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1} :=
          ⟨(hq₀.1.2.1 i).le, (hq₀.1.2.2.2 hiP).le⟩
        have hpair : ContinuousWithinAt
            (fun q : (Fin n → ℝ) × (Fin (2 * m) → ℝ) ↦ (q.2 (P i), q.2 i)) S_good q₀ :=
          (((continuous_apply (P i)).comp continuous_snd).prodMk
            ((continuous_apply i).comp continuous_snd)).continuousWithinAt
        exact (hα (q₀.2 (P i), q₀.2 i) hsub).comp
          (f := fun q : (Fin n → ℝ) × (Fin (2 * m) → ℝ) ↦ (q.2 (P i), q.2 i)) hpair
          fun q hq ↦ ⟨(hq.1.2.1 i).le, (hq.1.2.2.2 hiP).le⟩
    let X_q := (Fin n → ℝ) × (Fin (2 * m) → ℝ)
    let t₁ : Fin (k + n) → X_q → ℝ := fun u q ↦ Fin.append r q.1 u
    let t₂ : Fin (2 * m) → X_q → ℝ := fun i q ↦ q.2 (Fin.rev i)
    let op₂ : Fin (2 * m) → ℝ → (H →L[ℂ] H) := fun i x ↦
      if Fin.rev i < P (Fin.rev i) then L x else ContinuousLinearMap.adjoint (L x)
    have hperm_q : ∀ q : X_q,
        (stochOpList L r ++ stochOpList L q.1 ++ pairingOpList L P q.2).Perm
          ((List.ofFn fun u : Fin (k + n) ↦ (t₁ u q, L (t₁ u q))) ++
            (List.ofFn fun i : Fin (2 * m) ↦ (t₂ i q, op₂ i (t₂ i q)))) := by
      intro q
      have h1 : stochOpList L r ++ stochOpList L q.1 =
          List.ofFn (fun a : Fin k ↦ (r (Fin.rev a), L (r (Fin.rev a)))) ++
          List.ofFn (fun j : Fin n ↦ (q.1 (Fin.rev j), L (q.1 (Fin.rev j)))) := by
        rw [stochOpList_def, stochOpList_def, list_ofFn_finRange_reverse,
          list_ofFn_finRange_reverse]
      have h2 : pairingOpList L P q.2 =
          List.ofFn (fun i : Fin (2 * m) ↦ (t₂ i q, op₂ i (t₂ i q))) := by
        rw [pairingOpList_def, list_ofFn_finRange_reverse]
      have hperm1 : (List.ofFn (fun a : Fin k ↦ (r (Fin.rev a), L (r (Fin.rev a)))) ++
          List.ofFn (fun j : Fin n ↦ (q.1 (Fin.rev j), L (q.1 (Fin.rev j))))).Perm
          (List.ofFn fun u : Fin (k + n) ↦ (t₁ u q, L (t₁ u q))) := by
        have hp1 := (Fin.revPerm (n := k)).ofFn_comp_perm (fun a ↦ (r a, L (r a)))
        have hp2 := (Fin.revPerm (n := n)).ofFn_comp_perm (fun j ↦ (q.1 j, L (q.1 j)))
        refine (hp1.append hp2).trans (List.Perm.of_eq ?_)
        rw [← List.ofFn_fin_append]
        congr 1
        funext u
        refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) u <;>
          simp [t₁, Fin.append_left, Fin.append_right]
      rw [h1, h2]
      exact hperm1.append (List.Perm.refl _)
    have ht₁_cont : ∀ u : Fin (k + n), ContinuousWithinAt (t₁ u) S_good q₀ := by
      intro u
      refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) u
      · have hfn : t₁ (Fin.castAdd n a) = fun _ : X_q ↦ r a := by
          ext q; simp [t₁, Fin.append_left]
        rw [hfn]
        exact continuousWithinAt_const
      · have hfn : t₁ (Fin.natAdd k j) = fun q : X_q ↦ q.1 j := by
          ext q; simp [t₁, Fin.append_right]
        rw [hfn]
        exact ((continuous_apply j).comp continuous_fst).continuousWithinAt
    have ht₂_cont : ∀ i : Fin (2 * m), ContinuousWithinAt (t₂ i) S_good q₀ :=
      fun i ↦ ((continuous_apply (Fin.rev i)).comp continuous_snd).continuousWithinAt
    have hmaps₁ : ∀ q ∈ S_good, ∀ u : Fin (k + n), t₁ u q ∈ T_tot := by
      intro q hq u
      refine Fin.addCases (fun a ↦ ?_) (fun j ↦ ?_) u
      · simp only [t₁, Fin.append_left]
        by_cases ha : r a ∈ Set.Icc 0 t
        · exact Or.inl ha
        · exact Or.inr (Finset.mem_coe.2
            (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem r (Finset.mem_univ a), ha⟩))
      · simp only [t₁, Fin.append_right]
        exact Or.inl ⟨(hq.1.1.1 j).le, (hq.1.1.2.1 j).le⟩
    have hmaps₂ : ∀ q ∈ S_good, ∀ i : Fin (2 * m), t₂ i q ∈ T_tot := fun q hq i ↦
      Or.inl ⟨(hq.1.2.1 (Fin.rev i)).le, (hq.1.2.2.1 (Fin.rev i)).le⟩
    have hop₂_cont : ∀ i : Fin (2 * m), ContinuousOn (op₂ i) T_tot := by
      intro i
      dsimp only [op₂]
      split_ifs
      · exact hL_tot
      · exact ContinuousLinearMap.adjoint.continuous.comp_continuousOn hL_tot
    have hinj₂ : Function.Injective fun i : Fin (2 * m) ↦ t₂ i q₀ :=
      hq₀.1.2.2.2.injective.comp Fin.rev_injective
    have hdisj : ∀ (u : Fin (k + n)) (i : Fin (2 * m)), t₁ u q₀ ≠ t₂ i q₀ := by
      intro u i
      refine Fin.addCases (fun a h ↦ ?_) (fun j h ↦ ?_) u
      · simp only [t₁, t₂, Fin.append_left] at h
        exact (hne_r a (Fin.rev i)).symm h
      · simp only [t₁, t₂, Fin.append_right] at h
        exact hne_cross j (Fin.rev i) h
    have htime_cont := continuousWithinAt_timeOrder_mixed L
      (fun q : X_q ↦ stochOpList L r ++ stochOpList L q.1 ++ pairingOpList L P q.2)
      t₁ t₂ op₂ S_good T_tot q₀ hq₀
      hperm_q ht₁_cont ht₂_cont hmaps₁ hmaps₂ hL_tot hop₂_cont hinj₂ hdisj
    exact hcoeff.smul (htime_cont.clm_apply continuousWithinAt_const)
  let C_tot : ℝ := C_z ^ n * C_α ^ m * C_L ^ (k + n + 2 * m) * ‖ψ₀‖
  have hLr : ∀ a : Fin k, ‖L (r a)‖ ≤ C_L := fun a ↦
    (Finset.single_le_sum (fun x _ ↦ norm_nonneg (L (r x))) (Finset.mem_univ a)).trans
      (le_max_right C_L0 _)
  have hL' : ∀ x ∈ Set.Icc 0 t, ‖L x‖ ≤ C_L := fun x hx ↦
    (hCL0 x hx).trans (le_max_left _ _)
  have hF_bound : ∀ q ∈ S_prod, ‖F q‖ ≤ C_tot := by
    intro q hq
    dsimp only [F]
    rw [norm_smul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hz_le : ‖∏ j : Fin n, starRingEnd ℂ (z (q.1 j))‖ ≤ C_z ^ n := by
      rw [norm_prod]
      calc
        ∏ j : Fin n, ‖starRingEnd ℂ (z (q.1 j))‖
          ≤ ∏ _j : Fin n, C_z := by
            gcongr with j _
            rw [Complex.norm_conj]
            exact hCz (q.1 j) ⟨(hq.1.1 j).le, (hq.1.2.1 j).le⟩
        _ = C_z ^ n := by simp
    have hbath_le : ‖pairingBathFactor α P q.2‖ ≤ C_α ^ m :=
      norm_pairingBathFactor_le α P q.2 fun i hiP ↦
        hCα (q.2 (P i)) (q.2 i) (hq.2.1 i).le (hq.2.2.2 hiP).le (hq.2.2.1 (P i)).le
    have htime_le : ‖(timeOrder (stochOpList L r ++ stochOpList L q.1 ++
        pairingOpList L P q.2)) ψ₀‖ ≤ C_L ^ (k + n + 2 * m) * ‖ψ₀‖ := by
      refine (ContinuousLinearMap.le_opNorm _ ψ₀).trans ?_
      refine mul_le_mul_of_nonneg_right ((norm_timeOrder_clm_le _).trans ?_) (norm_nonneg ψ₀)
      simp only [List.map_append, List.prod_append]
      have hL1 := norm_stochOpList_prod_le L r hLr
      have hL2 := norm_stochOpList_prod_le L q.1 fun j ↦
        hL' (q.1 j) ⟨(hq.1.1 j).le, (hq.1.2.1 j).le⟩
      have hL3 := norm_pairingOpList_prod_le L P q.2 fun i ↦
        hL' (q.2 i) ⟨(hq.2.1 i).le, (hq.2.2.1 i).le⟩
      have hnn1 : 0 ≤ ((stochOpList L r).map fun u ↦ ‖u.2‖).prod :=
        List.prod_nonneg fun _ h ↦ by rcases List.mem_map.1 h with ⟨_, _, rfl⟩; simp
      have hnn2 : 0 ≤ ((stochOpList L q.1).map fun u ↦ ‖u.2‖).prod :=
        List.prod_nonneg fun _ h ↦ by rcases List.mem_map.1 h with ⟨_, _, rfl⟩; simp
      have hnn3 : 0 ≤ ((pairingOpList L P q.2).map fun u ↦ ‖u.2‖).prod :=
        List.prod_nonneg fun _ h ↦ by rcases List.mem_map.1 h with ⟨_, _, rfl⟩; simp
      calc
        ((stochOpList L r).map fun u ↦ ‖u.2‖).prod *
            ((stochOpList L q.1).map fun u ↦ ‖u.2‖).prod *
            ((pairingOpList L P q.2).map fun u ↦ ‖u.2‖).prod
          ≤ C_L ^ k * C_L ^ n * C_L ^ (2 * m) :=
            mul_le_mul (mul_le_mul hL1 hL2 hnn2 (pow_nonneg hCL_nonneg k)) hL3 hnn3
              (mul_nonneg (pow_nonneg hCL_nonneg k) (pow_nonneg hCL_nonneg n))
        _ = C_L ^ (k + n + 2 * m) := by ring
    calc
      ‖∏ j : Fin n, starRingEnd ℂ (z (q.1 j))‖ * ‖pairingBathFactor α P q.2‖ *
          ‖(timeOrder (stochOpList L r ++ stochOpList L q.1 ++ pairingOpList L P q.2)) ψ₀‖
        ≤ C_z ^ n * C_α ^ m * (C_L ^ (k + n + 2 * m) * ‖ψ₀‖) :=
          mul_le_mul (mul_le_mul hz_le hbath_le (norm_nonneg _) (pow_nonneg hCz_nonneg n))
            htime_le (norm_nonneg _) (mul_nonneg (pow_nonneg hCz_nonneg n)
              (pow_nonneg hCα_nonneg m))
      _ = C_tot := by dsimp only [C_tot]; ring
  have hK_prod : IsCompact ((Set.pi Set.univ fun _ : Fin n ↦ Set.Icc 0 t) ×ˢ
      (Set.pi Set.univ fun _ : Fin (2 * m) ↦ Set.Icc 0 t)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hS_sub : S_prod ⊆ (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc 0 t) ×ˢ
      (Set.pi Set.univ fun _ : Fin (2 * m) ↦ Set.Icc 0 t) :=
    Set.prod_mono (orderedSimplex_subset_Icc n t) (orderedSimplex_subset_Icc (2 * m) t)
  have : IsFiniteMeasure ((volume.prod volume).restrict S_prod) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono hS_sub).trans_lt hK_prod.measure_lt_top⟩
  have hF_meas : AEStronglyMeasurable F ((volume.prod volume).restrict S_prod) := by
    have hvol_eq : (volume.prod volume).restrict S_good =
        ((volume.prod volume).restrict S_prod).restrict S_good := by
      rw [Measure.restrict_restrict hS_good_meas, Set.inter_eq_left.2 Set.sdiff_subset]
    have hmeas_good : AEStronglyMeasurable F
        (((volume.prod volume).restrict S_prod).restrict S_good) :=
      hvol_eq ▸ hF_cont.aestronglyMeasurable hS_good_meas
    rw [Measure.restrict_congr_set hS_ae, Measure.restrict_restrict hS_prod_meas,
      Set.inter_self] at hmeas_good
    exact hmeas_good
  refine Integrable.of_bound hF_meas C_tot ?_
  filter_upwards [ae_restrict_mem hS_prod_meas] with q hq
  exact hF_bound q hq

private lemma tsum_dysonComponent_fst_eq [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (m : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hL : ContinuousOn L (Set.Icc 0 t))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 t)) :
    (∑' n : ℕ, dysonComponent L α z ψ₀ n m t) =
      (-1 : ℂ) ^ m •
        MeasureTheory.orderedSimplexIntegral (2 * m) t fun s ↦
          ∑ P : Pairing m, pairingBathFactor α P s •
            ∑' n : ℕ, MeasureTheory.orderedSimplexIntegral n t fun τ ↦
              (∏ k : Fin n, starRingEnd ℂ (z (τ k))) •
                (timeOrder (stochOpList L τ ++ pairingOpList L P s)) ψ₀ := by
  obtain ⟨C_L, hCL⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  obtain ⟨C_α, hCα_nonneg, hCα⟩ := exists_bound_triangle ht hα
  obtain ⟨C_z, hCz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  have hCL_nonneg : 0 ≤ C_L := (norm_nonneg (L 0)).trans (hCL 0 ⟨le_rfl, ht⟩)
  have hCz_nonneg : 0 ≤ C_z := (norm_nonneg (z 0)).trans (hCz 0 ⟨le_rfl, ht⟩)
  let G : ℕ → Pairing m → (Fin (2 * m) → ℝ) → H := fun n P s ↦
    MeasureTheory.orderedSimplexIntegral n t fun τ ↦
      (∏ k : Fin n, starRingEnd ℂ (z (τ k))) •
        (timeOrder (stochOpList L τ ++ pairingOpList L P s)) ψ₀
  have hG_bound : ∀ n (P : Pairing m) s, s ∈ orderedSimplex (2 * m) t →
      ‖G n P s‖ ≤ ‖ψ₀‖ * C_L ^ (2 * m) * ((C_z * C_L * t) ^ n / (n ! : ℝ)) := by
    intro n P s hs
    have hpt : ∀ τ ∈ orderedSimplex n t,
        ‖(∏ k : Fin n, starRingEnd ℂ (z (τ k))) •
          (timeOrder (stochOpList L τ ++ pairingOpList L P s)) ψ₀‖ ≤
        ‖ψ₀‖ * C_L ^ (2 * m) * (C_z * C_L) ^ n := by
      intro τ hτ
      rw [norm_smul]
      have hz_le : ‖∏ k : Fin n, starRingEnd ℂ (z (τ k))‖ ≤ C_z ^ n := by
        rw [norm_prod]
        calc
          ∏ k : Fin n, ‖starRingEnd ℂ (z (τ k))‖
            ≤ ∏ _k : Fin n, C_z := by
              gcongr with k _
              rw [Complex.norm_conj]
              exact hCz (τ k) ⟨(hτ.1 k).le, (hτ.2.1 k).le⟩
          _ = C_z ^ n := by simp
      have htime_le : ‖(timeOrder (stochOpList L τ ++ pairingOpList L P s)) ψ₀‖ ≤
          C_L ^ (n + 2 * m) * ‖ψ₀‖ := by
        refine (ContinuousLinearMap.le_opNorm _ ψ₀).trans ?_
        refine mul_le_mul_of_nonneg_right ((norm_timeOrder_clm_le _).trans ?_) (norm_nonneg ψ₀)
        simp only [List.map_append, List.prod_append]
        have hL2 := norm_stochOpList_prod_le L τ fun k ↦ hCL (τ k) ⟨(hτ.1 k).le, (hτ.2.1 k).le⟩
        have hL3 := norm_pairingOpList_prod_le L P s fun i ↦ hCL (s i) ⟨(hs.1 i).le, (hs.2.1 i).le⟩
        have hnn3 : 0 ≤ ((pairingOpList L P s).map fun q ↦ ‖q.2‖).prod :=
          List.prod_nonneg fun _ h ↦ by rcases List.mem_map.1 h with ⟨_, _, rfl⟩; simp
        calc
          ((stochOpList L τ).map fun q ↦ ‖q.2‖).prod *
              ((pairingOpList L P s).map fun q ↦ ‖q.2‖).prod
            ≤ C_L ^ n * C_L ^ (2 * m) := mul_le_mul hL2 hL3 hnn3 (pow_nonneg hCL_nonneg n)
          _ = C_L ^ (n + 2 * m) := by ring
      calc
        ‖∏ k : Fin n, starRingEnd ℂ (z (τ k))‖ *
            ‖(timeOrder (stochOpList L τ ++ pairingOpList L P s)) ψ₀‖
          ≤ C_z ^ n * (C_L ^ (n + 2 * m) * ‖ψ₀‖) :=
            mul_le_mul hz_le htime_le (norm_nonneg _) (pow_nonneg hCz_nonneg n)
        _ = ‖ψ₀‖ * C_L ^ (2 * m) * (C_z * C_L) ^ n := by rw [pow_add, mul_pow]; ring
    refine (norm_orderedSimplexIntegral_le ht hpt).trans_eq ?_
    rw [mul_div_assoc, mul_pow]; ring
  have hcomp_eq : ∀ n, dysonComponent L α z ψ₀ n m t =
      (-1 : ℂ) ^ m • ∑ P : Pairing m,
        MeasureTheory.orderedSimplexIntegral (2 * m) t fun s ↦
          pairingBathFactor α P s • G n P s := by
    intro n
    rw [dysonComponent_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    let F_nm : (Fin n → ℝ) × (Fin (2 * m) → ℝ) → H := fun q ↦
      ((-1 : ℂ) ^ m * (∏ k : Fin n, starRingEnd ℂ (z (q.1 k))) * pairingBathFactor α P q.2) •
        (timeOrder (stochOpList L q.1 ++ pairingOpList L P q.2)) ψ₀
    have hint_F : IntegrableOn F_nm (orderedSimplex n t ×ˢ orderedSimplex (2 * m) t)
        (volume.prod volume) := by
      simpa [F_nm] using integrableOn_dysonIntegrand L α z ψ₀ 0 Fin.elim0 n m P ht hL hα hz
    rw [IntegrableOn, ← Measure.prod_restrict] at hint_F
    have hfubini := MeasureTheory.integral_prod_symm F_nm hint_F
    have hlhs : MeasureTheory.orderedSimplexIntegral n t (fun τ ↦
        MeasureTheory.orderedSimplexIntegral (2 * m) t (fun s ↦ F_nm (τ, s))) =
        ∫ q in orderedSimplex n t ×ˢ orderedSimplex (2 * m) t, F_nm q ∂(volume.prod volume) := by
      rw [orderedSimplexIntegral_def]; simp_rw [orderedSimplexIntegral_def]
      rw [← Measure.prod_restrict]
      exact (MeasureTheory.integral_prod F_nm hint_F).symm
    have hrhs : ∫ q in orderedSimplex n t ×ˢ orderedSimplex (2 * m) t,
          F_nm q ∂(volume.prod volume) =
        MeasureTheory.orderedSimplexIntegral (2 * m) t (fun s ↦
          MeasureTheory.orderedSimplexIntegral n t (fun τ ↦ F_nm (τ, s))) := by
      rw [orderedSimplexIntegral_def]; simp_rw [orderedSimplexIntegral_def]
      rw [← Measure.prod_restrict]; exact hfubini
    have hpt_F : ∀ s, MeasureTheory.orderedSimplexIntegral n t (fun τ ↦ F_nm (τ, s)) =
        ((-1 : ℂ) ^ m * pairingBathFactor α P s) • G n P s := fun s ↦ by
      dsimp only [G]
      have hsm : (fun τ ↦ F_nm (τ, s)) = fun τ ↦ ((-1 : ℂ) ^ m * pairingBathFactor α P s) •
          ((∏ k : Fin n, starRingEnd ℂ (z (τ k))) •
            (timeOrder (stochOpList L τ ++ pairingOpList L P s)) ψ₀) := by
        ext τ; dsimp only [F_nm]; rw [smul_smul]; congr 1; ring
      simp_rw [hsm]; exact MeasureTheory.integral_smul _ _
    have h1 : MeasureTheory.orderedSimplexIntegral n t (fun τ ↦
        MeasureTheory.orderedSimplexIntegral (2 * m) t (fun s ↦ F_nm (τ, s))) =
        (-1 : ℂ) ^ m • MeasureTheory.orderedSimplexIntegral (2 * m) t (fun s ↦
          pairingBathFactor α P s • G n P s) := by
      rw [hlhs, hrhs]
      have hsm2 : (fun s ↦ MeasureTheory.orderedSimplexIntegral n t (fun τ ↦ F_nm (τ, s))) =
          fun s ↦ (-1 : ℂ) ^ m • (pairingBathFactor α P s • G n P s) := by
        ext s; rw [hpt_F s, smul_smul]
      simp_rw [hsm2]; exact MeasureTheory.integral_smul _ _
    simpa [F_nm] using h1
  simp_rw [hcomp_eq]
  have hsum_P : ∀ P : Pairing m, Summable fun n ↦
      MeasureTheory.orderedSimplexIntegral (2 * m) t fun s ↦
        pairingBathFactor α P s • G n P s := fun P ↦ by
    refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (C_z * C_L * t)).mul_left
        (C_α ^ m * (‖ψ₀‖ * C_L ^ (2 * m)) * t ^ (2 * m) / ((2 * m)! : ℝ))) fun n ↦ ?_
    have hpt : ∀ s ∈ orderedSimplex (2 * m) t, ‖pairingBathFactor α P s • G n P s‖ ≤
        C_α ^ m * (‖ψ₀‖ * C_L ^ (2 * m) * ((C_z * C_L * t) ^ n / (n ! : ℝ))) := fun s hs ↦ by
      rw [norm_smul]
      exact mul_le_mul (norm_pairingBathFactor_le α P s fun i hiP ↦
          hCα (s (P i)) (s i) (hs.1 i).le (hs.2.2 hiP).le (hs.2.1 (P i)).le)
        (hG_bound n P s hs) (norm_nonneg _) (pow_nonneg hCα_nonneg m)
    refine (norm_orderedSimplexIntegral_le ht hpt).trans_eq ?_; ring
  have hcomm_smul : (∑' n : ℕ, (-1 : ℂ) ^ m • ∑ P : Pairing m,
      MeasureTheory.orderedSimplexIntegral (2 * m) t fun s ↦ pairingBathFactor α P s • G n P s) =
      (-1 : ℂ) ^ m • ∑' n : ℕ, ∑ P : Pairing m,
        MeasureTheory.orderedSimplexIntegral (2 * m) t fun s ↦ pairingBathFactor α P s • G n P s :=
    ((-1 : ℂ) ^ m • ContinuousLinearMap.id ℂ H).map_tsum
      (summable_sum fun P _ ↦ hsum_P P) |>.symm
  rw [hcomm_smul]; congr 1
  rw [Summable.tsum_finsetSum (fun P _ ↦ hsum_P P)]
  have hK_s : IsCompact (Set.pi Set.univ fun _ : Fin (2 * m) ↦ Set.Icc 0 t) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have : IsFiniteMeasure (volume.restrict (orderedSimplex (2 * m) t)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono (orderedSimplex_subset_Icc (2 * m) t)).trans_lt hK_s.measure_lt_top⟩
  have hvol_simplex_ne_top : volume (orderedSimplex (2 * m) t) ≠ ∞ := by
    rw [← Measure.restrict_apply_univ]; exact (measure_lt_top _ _).ne
  have hint_n_of : ∀ P : Pairing m, ∀ n, IntegrableOn
      (fun s ↦ pairingBathFactor α P s • G n P s) (orderedSimplex (2 * m) t) volume := fun P n ↦ by
    have hint_F : IntegrableOn (fun q : (Fin n → ℝ) × (Fin (2 * m) → ℝ) ↦
        ((-1 : ℂ) ^ m * (∏ k : Fin n, starRingEnd ℂ (z (q.1 k))) * pairingBathFactor α P q.2) •
          (timeOrder (stochOpList L q.1 ++ pairingOpList L P q.2)) ψ₀)
        (orderedSimplex n t ×ˢ orderedSimplex (2 * m) t) (volume.prod volume) := by
      simpa using integrableOn_dysonIntegrand L α z ψ₀ 0 Fin.elim0 n m P ht hL hα hz
    rw [IntegrableOn, ← Measure.prod_restrict] at hint_F
    have hint_s := hint_F.integral_prod_right
    have heq_int : (fun s ↦ ∫ τ in orderedSimplex n t,
        ((-1 : ℂ) ^ m * (∏ k : Fin n, starRingEnd ℂ (z (τ k))) * pairingBathFactor α P s) •
          (timeOrder (stochOpList L τ ++ pairingOpList L P s)) ψ₀) =
        fun s ↦ ((-1 : ℂ) ^ m * pairingBathFactor α P s) • G n P s := by
      ext s; dsimp only [G]
      have hsm : (fun τ ↦ ((-1 : ℂ) ^ m * (∏ k : Fin n, starRingEnd ℂ (z (τ k))) *
          pairingBathFactor α P s) • (timeOrder (stochOpList L τ ++ pairingOpList L P s)) ψ₀) =
          fun τ ↦ ((-1 : ℂ) ^ m * pairingBathFactor α P s) •
            ((∏ k : Fin n, starRingEnd ℂ (z (τ k))) •
              (timeOrder (stochOpList L τ ++ pairingOpList L P s)) ψ₀) := by
        ext τ; rw [smul_smul]; congr 1; ring
      rw [← orderedSimplexIntegral_def, hsm, orderedSimplexIntegral_def,
        MeasureTheory.integral_smul, ← orderedSimplexIntegral_def]
    have hint_smul : IntegrableOn (fun s ↦ ((-1 : ℂ) ^ m * pairingBathFactor α P s) • G n P s)
        (orderedSimplex (2 * m) t) volume := heq_int ▸ hint_s
    have hmul : ∀ s, (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m * pairingBathFactor α P s) =
        pairingBathFactor α P s := fun s ↦ by rw [← mul_assoc, ← mul_pow]; norm_num
    have hsm_fin : IntegrableOn
        (fun s ↦ (-1 : ℂ) ^ m • (((-1 : ℂ) ^ m * pairingBathFactor α P s) • G n P s))
        (orderedSimplex (2 * m) t) volume := hint_smul.smul ((-1 : ℂ) ^ m)
    exact hsm_fin.congr_fun (fun s _ ↦ by dsimp only; rw [smul_smul, hmul s])
      (measurableSet_orderedSimplex (2 * m) t)
  have hswap : ∀ P : Pairing m,
      (∑' n : ℕ, MeasureTheory.orderedSimplexIntegral (2 * m) t fun s ↦
        pairingBathFactor α P s • G n P s) =
      MeasureTheory.orderedSimplexIntegral (2 * m) t fun s ↦
        pairingBathFactor α P s • ∑' n : ℕ, G n P s := fun P ↦ by
    have hint_norm : Summable fun n ↦
        ∫ s in orderedSimplex (2 * m) t, ‖pairingBathFactor α P s • G n P s‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((Real.summable_pow_div_factorial (C_z * C_L * t)).mul_left
          (C_α ^ m * (‖ψ₀‖ * C_L ^ (2 * m)) * (t ^ (2 * m) / ((2 * m)! : ℝ))))
      refine (setIntegral_mono_on (hint_n_of P n).norm
          (integrableOn_const (C := C_α ^ m *
            (‖ψ₀‖ * C_L ^ (2 * m) * ((C_z * C_L * t) ^ n / (n ! : ℝ)))) (hs := hvol_simplex_ne_top))
          (measurableSet_orderedSimplex (2 * m) t) fun s hs ↦ ?_).trans_eq ?_
      · rw [norm_smul]
        exact mul_le_mul (norm_pairingBathFactor_le α P s fun i hiP ↦
            hCα (s (P i)) (s i) (hs.1 i).le (hs.2.2 hiP).le (hs.2.1 (P i)).le)
          (hG_bound n P s hs) (norm_nonneg _) (pow_nonneg hCα_nonneg m)
      · rw [setIntegral_const, smul_eq_mul, Measure.real_def,
          volume_orderedSimplex_toReal (2 * m) ht]; ring
    simp_rw [orderedSimplexIntegral_def]
    rw [MeasureTheory.integral_tsum_of_summable_integral_norm (hint_n_of P) hint_norm]
    refine setIntegral_congr_fun (measurableSet_orderedSimplex (2 * m) t) fun s hs ↦ ?_
    have hGs : Summable fun n ↦ G n P s :=
      Summable.of_norm_bounded ((Real.summable_pow_div_factorial (C_z * C_L * t)).mul_left
          (‖ψ₀‖ * C_L ^ (2 * m))) fun n ↦ (hG_bound n P s hs).trans_eq (by ring)
    exact ((pairingBathFactor α P s • ContinuousLinearMap.id ℂ H).map_tsum hGs).symm
  simp_rw [hswap]
  have hint_P_lim : ∀ P ∈ (Finset.univ : Finset (Pairing m)),
      IntegrableOn (fun s ↦ pairingBathFactor α P s • ∑' n : ℕ, G n P s)
        (orderedSimplex (2 * m) t) volume := fun P _ ↦ by
    have hmeas_sum : AEStronglyMeasurable (fun s ↦ pairingBathFactor α P s • ∑' n : ℕ, G n P s)
        (volume.restrict (orderedSimplex (2 * m) t)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun n _ ↦
          (hint_n_of P n).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_orderedSimplex (2 * m) t)] with s hs
      have hGs : Summable fun n ↦ G n P s :=
        Summable.of_norm_bounded ((Real.summable_pow_div_factorial (C_z * C_L * t)).mul_left
            (‖ψ₀‖ * C_L ^ (2 * m))) fun n ↦ (hG_bound n P s hs).trans_eq (by ring)
      simpa only [Finset.smul_sum] using
        hGs.hasSum.tendsto_sum_nat.const_smul (pairingBathFactor α P s)
    refine Integrable.of_bound hmeas_sum
        (C_α ^ m * (‖ψ₀‖ * C_L ^ (2 * m) * Real.exp (C_z * C_L * t))) ?_
    filter_upwards [ae_restrict_mem (measurableSet_orderedSimplex (2 * m) t)] with s hs
    rw [norm_smul]
    have hGs_norm : ‖∑' n : ℕ, G n P s‖ ≤ ‖ψ₀‖ * C_L ^ (2 * m) * Real.exp (C_z * C_L * t) := by
      have hsum_maj : Summable fun n : ℕ ↦
          ‖ψ₀‖ * C_L ^ (2 * m) * ((C_z * C_L * t) ^ n / (n ! : ℝ)) :=
        (Real.summable_pow_div_factorial (C_z * C_L * t)).mul_left (‖ψ₀‖ * C_L ^ (2 * m))
      have hsum_norm : Summable fun n : ℕ ↦ ‖G n P s‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hG_bound n P s hs) hsum_maj
      refine (norm_tsum_le_tsum_norm hsum_norm).trans
        ((hsum_norm.tsum_le_tsum (fun n ↦ hG_bound n P s hs) hsum_maj).trans_eq ?_)
      rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact mul_le_mul (norm_pairingBathFactor_le α P s fun i hiP ↦
        hCα (s (P i)) (s i) (hs.1 i).le (hs.2.2 hiP).le (hs.2.1 (P i)).le)
      hGs_norm (norm_nonneg _) (pow_nonneg hCα_nonneg m)
  simp_rw [orderedSimplexIntegral_def]
  rw [← MeasureTheory.integral_finsetSum Finset.univ hint_P_lim]
  rfl

/-- Compact memory-kernel representation of `nmqsdSolution` (`\eqref{eq:solution_compact}`). -/
theorem nmqsdSolution_eq_compact [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) {t : ℝ} (ht : 0 ≤ t)
    (hL : ContinuousOn L (Set.Icc 0 t))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 t)) :
    nmqsdSolution L α z ψ₀ t =
      ∑' m : ℕ, (-1 : ℂ) ^ m •
        MeasureTheory.orderedSimplexIntegral (2 * m) t fun s ↦
          ∑ P : Pairing m, pairingBathFactor α P s •
            ∑' n : ℕ, MeasureTheory.orderedSimplexIntegral n t fun τ ↦
              (∏ k : Fin n, starRingEnd ℂ (z (τ k))) •
                (timeOrder (stochOpList L τ ++ pairingOpList L P s)) ψ₀ := by
  have hsum_nm : Summable fun p : ℕ × ℕ ↦ dysonComponent L α z ψ₀ p.1 p.2 t :=
    summable_dysonComponent L α z ψ₀ ht hL hα hz
  have hsum_nm' : Summable (Function.uncurry fun n m : ℕ ↦ dysonComponent L α z ψ₀ n m t) :=
    hsum_nm
  have hsum_row : ∀ n, Summable fun m : ℕ ↦ dysonComponent L α z ψ₀ n m t :=
    fun n ↦ hsum_nm.prod_factor n
  have hsum_col : ∀ m, Summable fun n : ℕ ↦ dysonComponent L α z ψ₀ n m t :=
    fun m ↦ hsum_nm.prod_symm.prod_factor m
  rw [nmqsdSolution_def, hsum_nm.tsum_prod' hsum_row, ← hsum_nm'.tsum_comm' hsum_row hsum_col]
  exact tsum_congr fun m ↦ tsum_dysonComponent_fst_eq L α z ψ₀ m ht hL hα hz

/-- Inner stochastic series summability inside the compact Dyson representation
(`\eqref{eq:solution_compact}`, `doc_arxiv.tex:368-392`) for arbitrary pairing `P` and times `s`. -/
theorem summable_dysonCompactInner [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (z : ℝ → ℂ) (ψ₀ : H) {m : ℕ} (P : Pairing m) (s : Fin (2 * m) → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hL : ContinuousOn L (Set.Icc 0 t))
    (hz : ContinuousOn z (Set.Icc 0 t)) :
    Summable fun n : ℕ ↦ MeasureTheory.orderedSimplexIntegral n t fun τ ↦
      (∏ k : Fin n, starRingEnd ℂ (z (τ k))) •
        (timeOrder (stochOpList L τ ++ pairingOpList L P s)) ψ₀ := by
  obtain ⟨C_L, hCL⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  obtain ⟨C_z, hCz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  have hCL_nonneg : 0 ≤ C_L := (norm_nonneg (L 0)).trans (hCL 0 ⟨le_rfl, ht⟩)
  have hCz_nonneg : 0 ≤ C_z := (norm_nonneg (z 0)).trans (hCz 0 ⟨le_rfl, ht⟩)
  let C_P : ℝ := ((pairingOpList L P s).map fun q ↦ ‖q.2‖).prod
  have hCP_nonneg : 0 ≤ C_P :=
    List.prod_nonneg fun _ h ↦ by rcases List.mem_map.1 h with ⟨_, _, rfl⟩; simp
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (C_z * C_L * t)).mul_left
    (‖ψ₀‖ * C_P)) fun n ↦ ?_
  have hpt : ∀ τ ∈ orderedSimplex n t,
      ‖(∏ k : Fin n, starRingEnd ℂ (z (τ k))) •
        (timeOrder (stochOpList L τ ++ pairingOpList L P s)) ψ₀‖ ≤
      ‖ψ₀‖ * C_P * (C_z * C_L) ^ n := by
    intro τ hτ
    rw [norm_smul]
    have hz_le : ‖∏ k : Fin n, starRingEnd ℂ (z (τ k))‖ ≤ C_z ^ n := by
      rw [norm_prod]
      calc ∏ k : Fin n, ‖starRingEnd ℂ (z (τ k))‖
          ≤ ∏ _k : Fin n, C_z := by
            gcongr with k _
            rw [Complex.norm_conj]
            exact hCz (τ k) ⟨(hτ.1 k).le, (hτ.2.1 k).le⟩
        _ = C_z ^ n := by simp
    have htime_le : ‖(timeOrder (stochOpList L τ ++ pairingOpList L P s)) ψ₀‖ ≤
        C_L ^ n * C_P * ‖ψ₀‖ := by
      refine (ContinuousLinearMap.le_opNorm _ ψ₀).trans ?_
      refine mul_le_mul_of_nonneg_right ((norm_timeOrder_clm_le _).trans ?_) (norm_nonneg ψ₀)
      simp only [List.map_append, List.prod_append]
      exact mul_le_mul_of_nonneg_right
        (norm_stochOpList_prod_le L τ fun k ↦ hCL (τ k) ⟨(hτ.1 k).le, (hτ.2.1 k).le⟩)
        hCP_nonneg
    calc ‖∏ k : Fin n, starRingEnd ℂ (z (τ k))‖ *
          ‖(timeOrder (stochOpList L τ ++ pairingOpList L P s)) ψ₀‖
        ≤ C_z ^ n * (C_L ^ n * C_P * ‖ψ₀‖) :=
          mul_le_mul hz_le htime_le (norm_nonneg _) (pow_nonneg hCz_nonneg n)
      _ = ‖ψ₀‖ * C_P * (C_z * C_L) ^ n := by rw [mul_pow]; ring
  refine (norm_orderedSimplexIntegral_le ht hpt).trans_eq ?_
  rw [mul_div_assoc, mul_pow]; ring

/-- Summability of the outer memory-order `m`-series in `nmqsdSolution_eq_compact`
(`\eqref{eq:solution_compact}`). -/
theorem summable_dysonMemory_series [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) {t : ℝ} (ht : 0 ≤ t)
    (hL : ContinuousOn L (Set.Icc 0 t))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1})
    (hz : ContinuousOn z (Set.Icc 0 t)) :
    Summable fun m : ℕ ↦ (-1 : ℂ) ^ m •
      MeasureTheory.orderedSimplexIntegral (2 * m) t fun s ↦
        ∑ P : Pairing m, pairingBathFactor α P s •
          ∑' n : ℕ, MeasureTheory.orderedSimplexIntegral n t fun τ ↦
            (∏ k : Fin n, starRingEnd ℂ (z (τ k))) •
              (timeOrder (stochOpList L τ ++ pairingOpList L P s)) ψ₀ := by
  have heq : (fun m : ℕ ↦ (-1 : ℂ) ^ m •
      MeasureTheory.orderedSimplexIntegral (2 * m) t fun s ↦
        ∑ P : Pairing m, pairingBathFactor α P s •
          ∑' n : ℕ, MeasureTheory.orderedSimplexIntegral n t fun τ ↦
            (∏ k : Fin n, starRingEnd ℂ (z (τ k))) •
              (timeOrder (stochOpList L τ ++ pairingOpList L P s)) ψ₀) =
      fun m : ℕ ↦ ∑' n : ℕ, dysonComponent L α z ψ₀ n m t :=
    funext fun m ↦ (tsum_dysonComponent_fst_eq L α z ψ₀ m ht hL hα hz).symm
  rw [heq]
  obtain ⟨C_L, hCL⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  obtain ⟨C_α, hCα_nonneg, hCα⟩ := exists_bound_triangle ht hα
  obtain ⟨C_z, hCz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  have hCL_nonneg : 0 ≤ C_L := (norm_nonneg (L 0)).trans (hCL 0 ⟨le_rfl, ht⟩)
  have hCz_nonneg : 0 ≤ C_z := (norm_nonneg (z 0)).trans (hCz 0 ⟨le_rfl, ht⟩)
  let A := C_z * C_L * t
  let B := C_α * C_L ^ 2 * t ^ 2 / 2
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial B).mul_left (‖ψ₀‖ * Real.exp A)) fun m ↦ ?_
  have hle : ∀ n : ℕ, ‖dysonComponent L α z ψ₀ n m t‖ ≤
      (‖ψ₀‖ * (B ^ m / (m ! : ℝ))) * (A ^ n / (n ! : ℝ)) := fun n ↦
    (norm_dysonComponent_le L α z ψ₀ n m ht le_rfl hCL_nonneg hCα_nonneg hCz_nonneg
      hCL hCα hCz).trans_eq (by ring)
  have hmaj : Summable fun n : ℕ ↦ (‖ψ₀‖ * (B ^ m / (m ! : ℝ))) * (A ^ n / (n ! : ℝ)) :=
    (Real.summable_pow_div_factorial A).mul_left (‖ψ₀‖ * (B ^ m / (m ! : ℝ)))
  have hnorm : Summable fun n : ℕ ↦ ‖dysonComponent L α z ψ₀ n m t‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hmaj
  refine (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum hle hmaj).trans_eq ?_)
  rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]; ring

/-- For `m = 0`, the `(n, 0)` Dyson component reduces to the stochastic ordered-simplex integral
(`doc_arxiv.tex:368-374`). -/
theorem dysonComponent_zero_right [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (n : ℕ) (t : ℝ) :
    dysonComponent L α z ψ₀ n 0 t =
      MeasureTheory.orderedSimplexIntegral n t fun τ ↦
        (∏ k : Fin n, starRingEnd ℂ (z (τ k))) • (timeOrder (stochOpList L τ)) ψ₀ := by
  have : IsEmpty (Fin (2 * 0)) := ⟨Fin.elim0⟩
  rw [dysonComponent_def, Fintype.sum_unique]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
  dsimp only
  simp only [pow_zero, one_mul, pairingBathFactor_zero, mul_one, pairingOpList_zero,
    List.append_nil]
  exact orderedSimplexIntegral_zero t _

/-- Summability of the `m = 0` stochastic Dyson branch over `n : ℕ` (`doc_arxiv.tex:368-387`). -/
theorem summable_dyson_stochastic_branch [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (z : ℝ → ℂ) (ψ₀ : H) {t : ℝ} (ht : 0 ≤ t)
    (hL : ContinuousOn L (Set.Icc 0 t)) (hz : ContinuousOn z (Set.Icc 0 t)) :
    Summable fun n : ℕ ↦ MeasureTheory.orderedSimplexIntegral n t fun τ ↦
      (∏ k : Fin n, starRingEnd ℂ (z (τ k))) • (timeOrder (stochOpList L τ)) ψ₀ := by
  have : IsEmpty (Fin (2 * 0)) := ⟨Fin.elim0⟩
  have h := summable_dysonCompactInner L z ψ₀ (default : Pairing 0) 0 ht hL hz
  simpa only [pairingOpList_zero, List.append_nil] using h

/-- Resummation identity on the `m = 0` stochastic branch (`doc_arxiv.tex:368-374`). -/
theorem dyson_stochastic_branch_eq [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) (t : ℝ) :
    (∑' n : ℕ, dysonComponent L α z ψ₀ n 0 t) =
      ∑' n : ℕ, MeasureTheory.orderedSimplexIntegral n t fun τ ↦
        (∏ k : Fin n, starRingEnd ℂ (z (τ k))) • (timeOrder (stochOpList L τ)) ψ₀ :=
  tsum_congr fun n ↦ dysonComponent_zero_right L α z ψ₀ n t

/-- Cube resummation of the `m = 0` stochastic branch (`doc_arxiv.tex:368-386`): converting
ordered-simplex integrals into `(n!)⁻¹`-scaled `[0, t]^n` hypercube integrals. -/
theorem dyson_stochastic_branch_eq_cube [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (z : ℝ → ℂ) (ψ₀ : H) {t : ℝ} (ht : 0 ≤ t)
    (hL : ContinuousOn L (Set.Icc 0 t)) (hz : ContinuousOn z (Set.Icc 0 t)) :
    (∑' n : ℕ, dysonComponent L α z ψ₀ n 0 t) =
      ∑' n : ℕ, ((n ! : ℂ)⁻¹) •
        ∫ τ in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc 0 t),
          (∏ k : Fin n, starRingEnd ℂ (z (τ k))) • (timeOrder (stochOpList L τ)) ψ₀ := by
  refine tsum_congr fun n ↦ ?_
  have hcube := dysonInsertedComponent_eq_cube L (fun _ _ ↦ 0) z ψ₀ 0 Fin.elim0 n 0
    ht le_rfl (fun i ↦ Fin.elim0 i) hL continuousOn_const hz
  have h0 : dysonComponent L α z ψ₀ n 0 t =
      dysonInsertedComponent L (fun _ _ ↦ 0) z ψ₀ 0 Fin.elim0 n 0 t := by
    rw [← dysonComponent_eq_inserted, dysonComponent_zero_right, dysonComponent_zero_right]
  rw [h0, hcube]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    fun τ _ ↦ ?_
  have : IsEmpty (Fin (2 * 0)) := ⟨Fin.elim0⟩
  rw [Fintype.sum_unique, dysonKernel_def]
  simp only [pow_zero, one_mul, pairingBathFactor_zero, stochOpList_zero, List.nil_append,
    pairingOpList_zero, List.append_nil]
  rw [show (orderedSimplexIntegral (2 * 0) t fun _ : Fin (2 * 0) → ℝ ↦
      (1 : ℂ) • (timeOrder (stochOpList L τ)) ψ₀) = (timeOrder (stochOpList L τ)) ψ₀ from
    (orderedSimplexIntegral_zero t _).trans (one_smul ℂ _)]

/-- Zero-noise specialization `z = 0` of the compact representation, leaving purely the memory
series `\psi_t = \mathcal{M}(t)\psi_0` (`doc_arxiv.tex:388-401`). -/
theorem nmqsdSolution_eq_compact_of_zero_noise [CompleteSpace H] (L : ℝ → H →L[ℂ] H)
    (α : ℝ → ℝ → ℂ) (ψ₀ : H) {t : ℝ} (ht : 0 ≤ t)
    (hL : ContinuousOn L (Set.Icc 0 t))
    (hα : ContinuousOn (Function.uncurry α) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1}) :
    nmqsdSolution L α (fun _ ↦ 0) ψ₀ t =
      ∑' m : ℕ, (-1 : ℂ) ^ m •
        MeasureTheory.orderedSimplexIntegral (2 * m) t fun s ↦
          ∑ P : Pairing m, pairingBathFactor α P s •
            (timeOrder (pairingOpList L P s)) ψ₀ := by
  rw [nmqsdSolution_eq_compact L α (fun _ ↦ 0) ψ₀ ht hL hα continuousOn_const]
  refine tsum_congr fun m ↦ congrArg ((-1 : ℂ) ^ m • ·) (MeasureTheory.integral_congr_ae
    (Eventually.of_forall fun s ↦ Finset.sum_congr rfl fun P _ ↦ congrArg
      (pairingBathFactor α P s • ·) ?_))
  rw [tsum_eq_single 0]
  · simp [orderedSimplexIntegral_zero]
  · intro n hn
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [orderedSimplexIntegral_def]

end DysonSeries

end Papers.arxiv_2607_25427
