module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhang Huang, Wei Li, Jie Wang, "Complete
   Trajectory Tracking for Polynomial Differential Variational Inequalities: A Moment-SOS Based
   Structure-Aware Approach", arXiv:2606.09609v1, https://arxiv.org/abs/2606.09609v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09609.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

/-!
# Joint Non-Vacuity Witnesses and Static Counterexamples for PDVIs

Formalizes intended-domain joint non-vacuity witnesses, the Definition 2 semialgebraic omission,
and the Theorem 2 generic-finiteness refutations from Sections 2 and 3 of Huang, Li, and Wang
(`arXiv:2606.09609`, `PDVI.tex`), strictly inside
`Papers.«arxiv-2606.09609»`.

## Main declarations

- `intervalPDVI`, `annulusPDVI`: joint non-vacuity witnesses satisfying Assumption 1, nonempty
  interior, complex nonsingularity, and the Archimedean condition.
- `Ioo_isSemialgebraic_not_finite_iUnion_basicClosedSet`: Definition 2 counterexample showing an
  open interval is semialgebraic but not a finite union of basic closed sets.
- `boxPDVI`, `thm2_counterexample_zero`, `thm2_counterexample_nonconstant_F`: refutations of
  Theorem 2 (`\label{thm:generic_finiteness}`).
-/

public section

open Filter MeasureTheory MvPolynomial Set Topology
open scoped ENNReal

namespace Papers.arxiv_2606_09609

/-! ### 1. Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- One-dimensional interval PDVI system with constraint set `K = [a, b]` (`a < b`). -/
noncomputable def intervalPDVI (n : ℕ) (a b : ℝ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin 1) ℝ)
    (F : Fin 1 → MvPolynomial (Fin n ⊕ Fin 1) ℝ) : PDVISystem n 1 2 where
  f := f
  F := F
  g := ![X 0 - C a, C b - X 0]

theorem intervalPDVI_def (n : ℕ) (a b : ℝ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin 1) ℝ)
    (F : Fin 1 → MvPolynomial (Fin n ⊕ Fin 1) ℝ) :
    intervalPDVI n a b f F = ⟨f, F, ![X 0 - C a, C b - X 0]⟩ := by
  rfl

@[simp, grind =]
theorem intervalPDVI_g_zero (n : ℕ) (a b : ℝ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin 1) ℝ)
    (F : Fin 1 → MvPolynomial (Fin n ⊕ Fin 1) ℝ) :
    (intervalPDVI n a b f F).g 0 = X 0 - C a := by
  rfl

@[simp, grind =]
theorem intervalPDVI_g_one (n : ℕ) (a b : ℝ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin 1) ℝ)
    (F : Fin 1 → MvPolynomial (Fin n ⊕ Fin 1) ℝ) :
    (intervalPDVI n a b f F).g 1 = C b - X 0 := by
  rfl

@[simp, grind =]
theorem intervalPDVI_feasibleSet (n : ℕ) (a b : ℝ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin 1) ℝ)
    (F : Fin 1 → MvPolynomial (Fin n ⊕ Fin 1) ℝ) :
    (intervalPDVI n a b f F).feasibleSet = {u : Fin 1 → ℝ | a ≤ u 0 ∧ u 0 ≤ b} := by
  ext u
  rw [PDVISystem.mem_feasibleSet_iff]
  simp only [Fin.forall_fin_two, PDVISystem.evalg_apply, intervalPDVI_g_zero,
    intervalPDVI_g_one, map_sub, eval_X, eval_C, sub_nonneg, mem_ofPred_eq]

theorem intervalPDVI_interior_nonempty (n : ℕ) {a b : ℝ} (hab : a < b)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin 1) ℝ)
    (F : Fin 1 → MvPolynomial (Fin n ⊕ Fin 1) ℝ) :
    (interior (intervalPDVI n a b f F).feasibleSet).Nonempty := by
  rw [intervalPDVI_feasibleSet]
  refine ⟨fun _ ↦ (a + b) / 2, mem_interior.mpr ⟨{u : Fin 1 → ℝ | a < u 0 ∧ u 0 < b}, ?_, ?_, ?_⟩⟩
  · exact fun u hu ↦ ⟨hu.1.le, hu.2.le⟩
  · exact (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const)
  · constructor <;> linarith

theorem intervalPDVI_isNonsingular (n : ℕ) {a b : ℝ} (hab : a < b)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin 1) ℝ)
    (F : Fin 1 → MvPolynomial (Fin n ⊕ Fin 1) ℝ) :
    (intervalPDVI n a b f F).IsNonsingular := by
  rw [PDVISystem.isNonsingular_iff]
  intro z
  rw [Fintype.linearIndependent_iff]
  intro c hc idx
  have hdisj : ¬ (MvPolynomial.eval z (map (algebraMap ℝ ℂ) ((intervalPDVI n a b f F).g 0)) = 0 ∧
      MvPolynomial.eval z (map (algebraMap ℝ ℂ) ((intervalPDVI n a b f F).g 1)) = 0) := by
    rintro ⟨h0, h1⟩
    simp only [intervalPDVI_g_zero, intervalPDVI_g_one, map_sub, map_X, map_C,
      eval_X, eval_C, Complex.coe_algebraMap] at h0 h1
    have hdiff : ((b - a : ℝ) : ℂ) = 0 := by
      push_cast
      linear_combination h0 + h1
    exact sub_ne_zero.mpr hab.ne' (Complex.ofReal_eq_zero.mp hdiff)
  have hsingle : Subsingleton {k : Fin 2 //
      MvPolynomial.eval z (map (algebraMap ℝ ℂ) ((intervalPDVI n a b f F).g k)) = 0} := by
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
    fin_cases x <;> fin_cases y <;> try rfl
    · exact absurd ⟨hx, hy⟩ hdisj
    · exact absurd ⟨hy, hx⟩ hdisj
  have hc0 := congr_fun hc 0
  rw [Finset.sum_apply] at hc0
  have hcard : ∑ k : {k : Fin 2 //
      MvPolynomial.eval z (map (algebraMap ℝ ℂ) ((intervalPDVI n a b f F).g k)) = 0},
      c k * MvPolynomial.eval z
        (pderiv 0 (map (algebraMap ℝ ℂ) ((intervalPDVI n a b f F).g k.1))) =
      c idx * MvPolynomial.eval z
        (pderiv 0 (map (algebraMap ℝ ℂ) ((intervalPDVI n a b f F).g idx.1))) :=
    Finset.sum_eq_single idx (fun k _ hki ↦ (hki (Subsingleton.elim k idx)).elim)
      (fun hmem ↦ (hmem (Finset.mem_univ idx)).elim)
  have hsum_zero : c idx * MvPolynomial.eval z
      (pderiv 0 (map (algebraMap ℝ ℂ) ((intervalPDVI n a b f F).g idx.1))) = 0 := by
    simpa [hcard] using hc0
  have hp_ne : MvPolynomial.eval z
      (pderiv 0 (map (algebraMap ℝ ℂ) ((intervalPDVI n a b f F).g idx.1))) ≠ 0 := by
    rcases idx with ⟨i, _⟩
    rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi | hi
    · obtain rfl : i = 0 := Fin.ext hi
      simp
    · obtain rfl : i = 1 := Fin.ext hi
      simp
  exact (mul_eq_zero.mp hsum_zero).resolve_right hp_ne

theorem intervalPDVI_satisfiesAssCore (n : ℕ) {a b : ℝ} (hab : a < b)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin 1) ℝ)
    (F : Fin 1 → MvPolynomial (Fin n ⊕ Fin 1) ℝ) :
    (intervalPDVI n a b f F).SatisfiesAssCore where
  nonempty := by
    rw [intervalPDVI_feasibleSet]
    exact ⟨fun _ ↦ a, le_rfl, hab.le⟩
  compact := by
    rw [intervalPDVI_feasibleSet]
    have hcomp : IsCompact (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc a b) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    refine hcomp.of_isClosed_subset ?_ fun u hu i _ ↦ ?_
    · exact (isClosed_le continuous_const (continuous_apply 0)).inter
        (isClosed_le (continuous_apply 0) continuous_const)
    · fin_cases i
      exact hu
  licq u _ := PDVISystem.IsNonsingular.hasLICQAt _ (intervalPDVI_isNonsingular n hab f F) u

theorem intervalPDVI_satisfiesArchimedean (n : ℕ) {a b : ℝ} (hab : a < b)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin 1) ℝ)
    (F : Fin 1 → MvPolynomial (Fin n ⊕ Fin 1) ℝ) :
    (intervalPDVI n a b f F).SatisfiesArchimedean := by
  rw [PDVISystem.satisfiesArchimedean_iff_exists_sos_repr]
  have hba : 0 < 2 / (b - a) := div_pos two_pos (sub_pos.mpr hab)
  let σ₀ : MvPolynomial (Fin 1) ℝ := 1 + (X 0 - C (a + b)) ^ 2
  let σ₁ : MvPolynomial (Fin 1) ℝ := (C (Real.sqrt (2 / (b - a))) * (C b - X 0)) ^ 2
  let σ₂ : MvPolynomial (Fin 1) ℝ := (C (Real.sqrt (2 / (b - a))) * (X 0 - C a)) ^ 2
  refine ⟨a ^ 2 + b ^ 2 + 1, by positivity, σ₀, ![σ₁, σ₂], ?_, ?_, ?_⟩
  · exact IsSumSq.one.add (IsSquare.sq _).isSumSq
  · intro i
    fin_cases i
    · exact (IsSquare.sq _).isSumSq
    · exact (IsSquare.sq _).isSumSq
  · have hsqrt : (C (Real.sqrt (2 / (b - a))) : MvPolynomial (Fin 1) ℝ) ^ 2 = C (2 / (b - a)) := by
      rw [← map_pow, Real.sq_sqrt hba.le]
    have hcancel : (C (2 / (b - a)) : MvPolynomial (Fin 1) ℝ) * C (b - a) = 2 := by
      rw [← map_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne'), map_ofNat]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, intervalPDVI_g_zero, intervalPDVI_g_one,
      σ₀, σ₁, σ₂]
    calc (C (a ^ 2 + b ^ 2 + 1) : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2
        = 1 + (X 0 - C (a + b)) ^ 2 + 2 * (X 0 - C a) * (C b - X 0) := by
            simp only [map_add, map_pow, map_one]; ring
      _ = 1 + (X 0 - C (a + b)) ^ 2 +
            (C (2 / (b - a)) * C (b - a)) * ((X 0 - C a) * (C b - X 0)) := by
            rw [hcancel]; ring
      _ = (1 + (X 0 - C (a + b)) ^ 2) +
            ((C (Real.sqrt (2 / (b - a))) * (C b - X 0)) ^ 2 * (X 0 - C a) +
              (C (Real.sqrt (2 / (b - a))) * (X 0 - C a)) ^ 2 * (C b - X 0)) := by
            rw [mul_pow, mul_pow, hsqrt, map_sub]; ring

/-- Planar annulus PDVI system with `K = {u ∈ ℝ² | 1 ≤ u₀² + u₁² ≤ 4}` (`PDVI.tex`, Sec. 6). -/
noncomputable def annulusPDVI (n : ℕ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin 2) ℝ)
    (F : Fin 2 → MvPolynomial (Fin n ⊕ Fin 2) ℝ) : PDVISystem n 2 2 where
  f := f
  F := F
  g := ![X 0 ^ 2 + X 1 ^ 2 - 1, 4 - (X 0 ^ 2 + X 1 ^ 2)]

theorem annulusPDVI_def (n : ℕ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin 2) ℝ)
    (F : Fin 2 → MvPolynomial (Fin n ⊕ Fin 2) ℝ) :
    annulusPDVI n f F = ⟨f, F, ![X 0 ^ 2 + X 1 ^ 2 - 1, 4 - (X 0 ^ 2 + X 1 ^ 2)]⟩ := by
  rfl

@[simp, grind =]
theorem annulusPDVI_g_zero (n : ℕ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin 2) ℝ)
    (F : Fin 2 → MvPolynomial (Fin n ⊕ Fin 2) ℝ) :
    (annulusPDVI n f F).g 0 = X 0 ^ 2 + X 1 ^ 2 - 1 := by
  rfl

@[simp, grind =]
theorem annulusPDVI_g_one (n : ℕ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin 2) ℝ)
    (F : Fin 2 → MvPolynomial (Fin n ⊕ Fin 2) ℝ) :
    (annulusPDVI n f F).g 1 = 4 - (X 0 ^ 2 + X 1 ^ 2) := by
  rfl

@[simp, grind =]
theorem annulusPDVI_feasibleSet (n : ℕ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin 2) ℝ)
    (F : Fin 2 → MvPolynomial (Fin n ⊕ Fin 2) ℝ) :
    (annulusPDVI n f F).feasibleSet =
      {u : Fin 2 → ℝ | 1 ≤ u 0 ^ 2 + u 1 ^ 2 ∧ u 0 ^ 2 + u 1 ^ 2 ≤ 4} := by
  ext u
  rw [PDVISystem.mem_feasibleSet_iff]
  simp only [Fin.forall_fin_two, PDVISystem.evalg_apply, annulusPDVI_g_zero,
    annulusPDVI_g_one, map_sub, map_add, map_pow, map_one, map_ofNat, eval_X, sub_nonneg,
    mem_ofPred_eq]

theorem annulusPDVI_interior_nonempty (n : ℕ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin 2) ℝ)
    (F : Fin 2 → MvPolynomial (Fin n ⊕ Fin 2) ℝ) :
    (interior (annulusPDVI n f F).feasibleSet).Nonempty := by
  rw [annulusPDVI_feasibleSet]
  refine ⟨![3 / 2, 0], mem_interior.mpr
    ⟨{u : Fin 2 → ℝ | 1 < u 0 ^ 2 + u 1 ^ 2 ∧ u 0 ^ 2 + u 1 ^ 2 < 4}, ?_, ?_, ?_⟩⟩
  · exact fun u hu ↦ ⟨hu.1.le, hu.2.le⟩
  · have hcont : Continuous (fun u : Fin 2 → ℝ ↦ u 0 ^ 2 + u 1 ^ 2) := by fun_prop
    exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
  · norm_num

theorem annulusPDVI_isNonsingular (n : ℕ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin 2) ℝ)
    (F : Fin 2 → MvPolynomial (Fin n ⊕ Fin 2) ℝ) :
    (annulusPDVI n f F).IsNonsingular := by
  rw [PDVISystem.isNonsingular_iff]
  intro z
  rw [Fintype.linearIndependent_iff]
  intro c hc idx
  have hdisj : ¬ (MvPolynomial.eval z (map (algebraMap ℝ ℂ) ((annulusPDVI n f F).g 0)) = 0 ∧
      MvPolynomial.eval z (map (algebraMap ℝ ℂ) ((annulusPDVI n f F).g 1)) = 0) := by
    rintro ⟨h0, h1⟩
    simp only [annulusPDVI_g_zero, annulusPDVI_g_one, map_sub, map_add, map_pow, map_one,
      map_ofNat, map_X, eval_X] at h0 h1
    have hthree : (3 : ℂ) = 0 := by linear_combination h0 + h1
    norm_num at hthree
  have hsingle : Subsingleton {k : Fin 2 //
      MvPolynomial.eval z (map (algebraMap ℝ ℂ) ((annulusPDVI n f F).g k)) = 0} := by
    refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
    fin_cases x <;> fin_cases y <;> try rfl
    · exact absurd ⟨hx, hy⟩ hdisj
    · exact absurd ⟨hy, hx⟩ hdisj
  have hcoord (j : Fin 2) :
      c idx * MvPolynomial.eval z
        (pderiv j (map (algebraMap ℝ ℂ) ((annulusPDVI n f F).g idx.1))) = 0 := by
    have hcj := congr_fun hc j
    rw [Finset.sum_apply] at hcj
    have hcard : ∑ k : {k : Fin 2 //
        MvPolynomial.eval z (map (algebraMap ℝ ℂ) ((annulusPDVI n f F).g k)) = 0},
        c k * MvPolynomial.eval z
          (pderiv j (map (algebraMap ℝ ℂ) ((annulusPDVI n f F).g k.1))) =
        c idx * MvPolynomial.eval z
          (pderiv j (map (algebraMap ℝ ℂ) ((annulusPDVI n f F).g idx.1))) :=
      Finset.sum_eq_single idx (fun k _ hki ↦ (hki (Subsingleton.elim k idx)).elim)
        (fun hmem ↦ (hmem (Finset.mem_univ idx)).elim)
    simpa [hcard] using hcj
  rcases idx with ⟨i, hi⟩
  have hi01 : i = 0 ∨ i = 1 := by
    rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  have hsq_ne : z 0 ^ 2 + z 1 ^ 2 ≠ 0 := by
    rcases hi01 with rfl | rfl
    · simp only [annulusPDVI_g_zero, map_sub, map_add, map_pow, map_one, map_X,
        eval_X] at hi
      intro hz0
      rw [hz0, zero_sub] at hi
      norm_num at hi
    · simp only [annulusPDVI_g_one, map_sub, map_add, map_pow, map_ofNat, map_X,
        eval_X] at hi
      intro hz0
      rw [hz0, sub_zero] at hi
      norm_num at hi
  have hzj : ∃ j : Fin 2, z j ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hsq_ne (by simp [hnone 0, hnone 1])
  rcases hzj with ⟨j, hzj⟩
  have hcj := hcoord j
  have hj01 : j = 0 ∨ j = 1 := by
    rcases (by omega : j.1 = 0 ∨ j.1 = 1) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  rcases hi01 with rfl | rfl
  · have hp : MvPolynomial.eval z
        (pderiv j (map (algebraMap ℝ ℂ) ((annulusPDVI n f F).g 0))) = 2 * z j := by
      rcases hj01 with rfl | rfl <;>
        · simp only [annulusPDVI_g_zero, map_sub, map_add, map_pow, map_one, map_X]
          simp [Derivation.leibniz_pow]
    rw [hp] at hcj
    exact (mul_eq_zero.mp hcj).resolve_right (mul_ne_zero two_ne_zero hzj)
  · have hp : MvPolynomial.eval z
        (pderiv j (map (algebraMap ℝ ℂ) ((annulusPDVI n f F).g 1))) = -(2 * z j) := by
      rcases hj01 with rfl | rfl <;>
        · simp only [annulusPDVI_g_one, map_sub, map_add, map_pow, map_ofNat, map_X]
          rw [← map_ofNat (C : ℂ →+* MvPolynomial (Fin 2) ℂ) 4]
          simp [Derivation.leibniz_pow]
    rw [hp] at hcj
    exact (mul_eq_zero.mp hcj).resolve_right (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hzj))

theorem annulusPDVI_satisfiesAssCore (n : ℕ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin 2) ℝ)
    (F : Fin 2 → MvPolynomial (Fin n ⊕ Fin 2) ℝ) :
    (annulusPDVI n f F).SatisfiesAssCore where
  nonempty := by
    rw [annulusPDVI_feasibleSet]
    exact ⟨![1, 0], by norm_num, by norm_num⟩
  compact := by
    rw [annulusPDVI_feasibleSet]
    have hcomp : IsCompact (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-2 : ℝ) 2) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hcont : Continuous (fun u : Fin 2 → ℝ ↦ u 0 ^ 2 + u 1 ^ 2) := by fun_prop
    refine hcomp.of_isClosed_subset
      ((isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)) ?_
    intro u ⟨_, hu2⟩ i _
    have hu0 : u 0 ^ 2 ≤ 4 := le_trans (le_add_of_nonneg_right (sq_nonneg (u 1))) hu2
    have hu1 : u 1 ^ 2 ≤ 4 := le_trans (le_add_of_nonneg_left (sq_nonneg (u 0))) hu2
    fin_cases i
    · dsimp; exact abs_le_of_sq_le_sq' (by nlinarith) (by norm_num)
    · dsimp; exact abs_le_of_sq_le_sq' (by nlinarith) (by norm_num)
  licq u _ := PDVISystem.IsNonsingular.hasLICQAt _ (annulusPDVI_isNonsingular n f F) u

theorem annulusPDVI_satisfiesArchimedean (n : ℕ)
    (f : Fin n → MvPolynomial (Fin n ⊕ Fin 2) ℝ)
    (F : Fin 2 → MvPolynomial (Fin n ⊕ Fin 2) ℝ) :
    (annulusPDVI n f F).SatisfiesArchimedean := by
  rw [PDVISystem.satisfiesArchimedean_iff_exists_sos_repr]
  refine ⟨4, by norm_num, 0, ![0, 1], IsSumSq.zero, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact IsSumSq.zero
    · exact IsSumSq.one
  · simp [Fin.sum_univ_two, annulusPDVI_g_one, map_ofNat]

end NonVacuityWitnesses

/-! ### 2. Definition 2 Discrepancy (`PDVI.tex:139-146`) -/

section Definition2Discrepancy

/-- The open interval `(0, 1) ⊆ ℝ¹` is semialgebraic, yet cannot be written as a finite union of
basic closed semialgebraic sets `MvPolynomial.basicClosedSet (S i)` (`PDVI.tex:139-146`). -/
theorem Ioo_isSemialgebraic_not_finite_iUnion_basicClosedSet :
    TauCeti.IsSemialgebraic {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < 1} ∧
      ¬ ∃ (k : ℕ) (S : Fin k → Set (MvPolynomial (Fin 1) ℝ)),
        {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < 1} = ⋃ i : Fin k, MvPolynomial.basicClosedSet (S i) := by
  refine ⟨?_, ?_⟩
  · have heq : {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < 1} =
        {u : Fin 1 → ℝ | 0 < MvPolynomial.eval u (X 0)} ∩
          {u : Fin 1 → ℝ | MvPolynomial.eval u (X 0) < MvPolynomial.eval u 1} := by
      ext u
      simp
    rw [heq]
    exact (TauCeti.isSemialgebraic_eval_pos (X 0)).inter
      (TauCeti.isSemialgebraic_eval_lt (X 0) 1)
  · rintro ⟨k, S, hEq⟩
    have hclosed : IsClosed {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < 1} := by
      rw [hEq]
      exact isClosed_iUnion_of_finite fun i ↦ MvPolynomial.isClosed_basicClosedSet (S i)
    have hzero_cl : (0 : Fin 1 → ℝ) ∈ closure {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < 1} := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let r : ℝ := min (ε / 2) (1 / 2)
      have hr_pos : 0 < r := lt_min (half_pos hε) (by norm_num)
      have hr_lt1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hr_ltε : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      refine ⟨fun _ ↦ r, ⟨hr_pos, hr_lt1⟩, ?_⟩
      rw [dist_pi_lt_iff hε]
      intro i
      fin_cases i
      simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_ltε
    rw [hclosed.closure_eq] at hzero_cl
    exact (lt_irrefl (0 : ℝ)) hzero_cl.1

end Definition2Discrepancy

/-! ### 3. Theorem 2 Refutations (`PDVI.tex:257-294`, `\label{thm:generic_finiteness}`) -/

section Theorem2Refutations

private lemma volume_fin_one_univ : (volume : Measure (Fin 1 → ℝ)) Set.univ = ⊤ := by
  have hpi : (Set.univ : Set (Fin 1 → ℝ)) = Set.univ.pi fun _ : Fin 1 ↦ Set.univ := by
    ext x
    simp
  rw [hpi]
  change Measure.pi (fun _ : Fin 1 ↦ (volume : Measure ℝ)) (Set.univ.pi fun _ ↦ Set.univ) = ⊤
  rw [Measure.pi_pi]
  simp

/-- Primary counterexample to Theorem 2 (`\label{thm:generic_finiteness}`): `K = [-1, 1]` and
`F = 0` satisfy Assumption 1, nonempty interior, complex nonsingularity, and the Archimedean
condition with `𝒟 = ℝ`, yet `𝒮(x) = [-1, 1]` is infinite for every `x ∈ ℝ`. -/
theorem thm2_counterexample_zero :
    let P := intervalPDVI 1 (-1) 1 0 0
    P.SatisfiesAssCore ∧ (interior P.feasibleSet).Nonempty ∧ P.IsNonsingular ∧
      P.SatisfiesArchimedean ∧ P.paramFeasibleSet = Set.univ ∧
      ¬ ∃ N ⊆ P.paramFeasibleSet, volume N = 0 ∧
        ∀ x ∈ P.paramFeasibleSet \ N, (P.solSet x).Finite := by
  intro P
  have hcore : P.SatisfiesAssCore := intervalPDVI_satisfiesAssCore 1 (by norm_num) 0 0
  have hint : (interior P.feasibleSet).Nonempty :=
    intervalPDVI_interior_nonempty 1 (by norm_num) 0 0
  have hns : P.IsNonsingular := intervalPDVI_isNonsingular 1 (by norm_num) 0 0
  have harch : P.SatisfiesArchimedean := intervalPDVI_satisfiesArchimedean 1 (by norm_num) 0 0
  have hsol : ∀ x : Fin 1 → ℝ, P.solSet x = P.feasibleSet := by
    intro x
    ext u
    rw [PDVISystem.mem_solSet_iff]
    refine ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, fun z _ ↦ ?_⟩⟩
    simp [P, intervalPDVI]
  have hdom : P.paramFeasibleSet = Set.univ := by
    ext x
    rw [PDVISystem.mem_paramFeasibleSet_iff, hsol x]
    simpa using hcore.nonempty
  refine ⟨hcore, hint, hns, harch, hdom, ?_⟩
  rintro ⟨N, _, hNvol, hNfin⟩
  have hne_univ : N ≠ Set.univ := by
    intro hEq
    rw [hEq, volume_fin_one_univ] at hNvol
    exact ENNReal.top_ne_zero hNvol
  obtain ⟨x, hxN⟩ : (Set.univ \ N).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hne_univ (Set.univ_subset_iff.mp hemp)
  have hx_mem : x ∈ P.paramFeasibleSet \ N := by
    rw [hdom]
    exact hxN
  have hfin : (P.solSet x).Finite := hNfin x hx_mem
  rw [hsol x, intervalPDVI_feasibleSet] at hfin
  have himg : (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) '' Set.Icc (-1 : ℝ) 1 ⊆
      {u : Fin 1 → ℝ | -1 ≤ u 0 ∧ u 0 ≤ 1} := by
    rintro _ ⟨t, ht, rfl⟩
    exact ht
  have hinj : Set.InjOn (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) (Set.Icc (-1 : ℝ) 1) :=
    fun _ _ _ _ h ↦ congr_fun h 0
  have hfin_icc : (Set.Icc (-1 : ℝ) 1).Finite := (hfin.subset himg).of_finite_image hinj
  exact (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)) hfin_icc

/-- Planar box PDVI system `K = [-1, 1] × [-1, 1]` with `F(x, u) = (u₀ - x₀, 0)`. -/
noncomputable def boxPDVI : PDVISystem 1 2 4 where
  f := 0
  F := ![X (Sum.inr 0) - X (Sum.inl 0), 0]
  g := ![X 0 + 1, 1 - X 0, X 1 + 1, 1 - X 1]

theorem boxPDVI_def :
    boxPDVI = ⟨0, ![X (Sum.inr 0) - X (Sum.inl 0), 0],
      ![X 0 + 1, 1 - X 0, X 1 + 1, 1 - X 1]⟩ := by
  rfl

@[grind =]
theorem boxPDVI_evalF_zero (x : Fin 1 → ℝ) (u : Fin 2 → ℝ) :
    boxPDVI.evalF x u 0 = u 0 - x 0 := by
  simp [boxPDVI]

@[grind =]
theorem boxPDVI_evalF_one (x : Fin 1 → ℝ) (u : Fin 2 → ℝ) :
    boxPDVI.evalF x u 1 = 0 := by
  simp [boxPDVI]

@[simp, grind =]
theorem boxPDVI_feasibleSet :
    boxPDVI.feasibleSet =
      {u : Fin 2 → ℝ | -1 ≤ u 0 ∧ u 0 ≤ 1 ∧ -1 ≤ u 1 ∧ u 1 ≤ 1} := by
  ext u
  rw [PDVISystem.mem_feasibleSet_iff]
  simp only [Fin.forall_fin_succ, Fin.isValue, PDVISystem.evalg_apply, boxPDVI,
    Matrix.cons_val_zero, Matrix.cons_val_succ, map_add, map_sub, map_one, eval_X,
    Fin.forall_fin_zero, and_true, mem_ofPred_eq]
  constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;>
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem boxPDVI_interior_nonempty : (interior boxPDVI.feasibleSet).Nonempty := by
  rw [boxPDVI_feasibleSet]
  refine ⟨0, mem_interior.mpr ⟨{u : Fin 2 → ℝ | -1 < u 0 ∧ u 0 < 1 ∧ -1 < u 1 ∧ u 1 < 1},
    ?_, ?_, ?_⟩⟩
  · intro u ⟨h0, h1, h2, h3⟩
    exact ⟨h0.le, h1.le, h2.le, h3.le⟩
  · refine (isOpen_lt continuous_const (by fun_prop : Continuous fun u : Fin 2 → ℝ ↦ u 0)).inter
      ((isOpen_lt (by fun_prop : Continuous fun u : Fin 2 → ℝ ↦ u 0) continuous_const).inter
      ((isOpen_lt continuous_const (by fun_prop : Continuous fun u : Fin 2 → ℝ ↦ u 1)).inter
      (isOpen_lt (by fun_prop : Continuous fun u : Fin 2 → ℝ ↦ u 1) continuous_const)))
  · norm_num

private lemma boxPDVI_g_sum_01 (z : Fin 2 → ℂ) :
    MvPolynomial.eval z (map (algebraMap ℝ ℂ) (boxPDVI.g 0)) +
      MvPolynomial.eval z (map (algebraMap ℝ ℂ) (boxPDVI.g 1)) = 2 := by
  simp only [boxPDVI, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_one,
    map_X, eval_X]
  ring

private lemma boxPDVI_g_sum_23 (z : Fin 2 → ℂ) :
    MvPolynomial.eval z (map (algebraMap ℝ ℂ) (boxPDVI.g 2)) +
      MvPolynomial.eval z (map (algebraMap ℝ ℂ) (boxPDVI.g 3)) = 2 := by
  simp [boxPDVI]
  ring

theorem boxPDVI_isNonsingular : boxPDVI.IsNonsingular := by
  rw [PDVISystem.isNonsingular_iff]
  intro z
  rw [Fintype.linearIndependent_iff]
  intro c hc idx
  have hdisj01 : ¬ (MvPolynomial.eval z (map (algebraMap ℝ ℂ) (boxPDVI.g 0)) = 0 ∧
      MvPolynomial.eval z (map (algebraMap ℝ ℂ) (boxPDVI.g 1)) = 0) := by
    rintro ⟨h0, h1⟩
    have hsum := boxPDVI_g_sum_01 z
    rw [h0, h1, zero_add] at hsum
    norm_num at hsum
  have hdisj23 : ¬ (MvPolynomial.eval z (map (algebraMap ℝ ℂ) (boxPDVI.g 2)) = 0 ∧
      MvPolynomial.eval z (map (algebraMap ℝ ℂ) (boxPDVI.g 3)) = 0) := by
    rintro ⟨h2, h3⟩
    have hsum := boxPDVI_g_sum_23 z
    rw [h2, h3, zero_add] at hsum
    norm_num at hsum
  have hsum_single (j : Fin 2)
      (hkill : ∀ k : {k : Fin 4 //
        MvPolynomial.eval z (map (algebraMap ℝ ℂ) (boxPDVI.g k)) = 0},
        k ≠ idx → MvPolynomial.eval z (pderiv j (map (algebraMap ℝ ℂ) (boxPDVI.g k.1))) = 0) :
      c idx * MvPolynomial.eval z (pderiv j (map (algebraMap ℝ ℂ) (boxPDVI.g idx.1))) = 0 := by
    have hcj := congr_fun hc j
    rw [Finset.sum_apply] at hcj
    have hs : ∑ k : {k : Fin 4 //
        MvPolynomial.eval z (map (algebraMap ℝ ℂ) (boxPDVI.g k)) = 0},
        c k * MvPolynomial.eval z (pderiv j (map (algebraMap ℝ ℂ) (boxPDVI.g k.1))) =
        c idx * MvPolynomial.eval z (pderiv j (map (algebraMap ℝ ℂ) (boxPDVI.g idx.1))) :=
      Finset.sum_eq_single idx (fun k _ hne ↦ by simp [hkill k hne])
        (fun hmem ↦ (hmem (Finset.mem_univ idx)).elim)
    simpa [hs] using hcj
  rcases (by omega : idx.1.1 = 0 ∨ idx.1.1 = 1 ∨ idx.1.1 = 2 ∨ idx.1.1 = 3) with
    h0 | h1 | h2 | h3
  · have hi0 : idx.1 = 0 := Fin.ext h0
    have hterm := hsum_single 0 fun ⟨k, hk⟩ hne ↦ by
      rcases (by omega : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3) with
        hk0 | hk1 | hk2 | hk3
      · obtain rfl : k = 0 := Fin.ext hk0
        exact absurd (Subtype.ext hi0.symm) hne
      · obtain rfl : k = 1 := Fin.ext hk1
        exact absurd ⟨hi0 ▸ idx.2, hk⟩ hdisj01
      · obtain rfl : k = 2 := Fin.ext hk2; simp [boxPDVI]
      · obtain rfl : k = 3 := Fin.ext hk3; simp [boxPDVI]
    rw [hi0] at hterm
    simpa [boxPDVI] using hterm
  · have hi1 : idx.1 = 1 := Fin.ext h1
    have hterm := hsum_single 0 fun ⟨k, hk⟩ hne ↦ by
      rcases (by omega : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3) with
        hk0 | hk1 | hk2 | hk3
      · obtain rfl : k = 0 := Fin.ext hk0
        exact absurd ⟨hk, hi1 ▸ idx.2⟩ hdisj01
      · obtain rfl : k = 1 := Fin.ext hk1
        exact absurd (Subtype.ext hi1.symm) hne
      · obtain rfl : k = 2 := Fin.ext hk2; simp [boxPDVI]
      · obtain rfl : k = 3 := Fin.ext hk3; simp [boxPDVI]
    rw [hi1] at hterm
    simpa [boxPDVI] using hterm
  · have hi2 : idx.1 = 2 := Fin.ext h2
    have hterm := hsum_single 1 fun ⟨k, hk⟩ hne ↦ by
      rcases (by omega : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3) with
        hk0 | hk1 | hk2 | hk3
      · obtain rfl : k = 0 := Fin.ext hk0; simp [boxPDVI]
      · obtain rfl : k = 1 := Fin.ext hk1; simp [boxPDVI]
      · obtain rfl : k = 2 := Fin.ext hk2
        exact absurd (Subtype.ext hi2.symm) hne
      · obtain rfl : k = 3 := Fin.ext hk3
        exact absurd ⟨hi2 ▸ idx.2, hk⟩ hdisj23
    rw [hi2] at hterm
    simpa [boxPDVI] using hterm
  · have hi3 : idx.1 = 3 := Fin.ext h3
    have hterm := hsum_single 1 fun ⟨k, hk⟩ hne ↦ by
      rcases (by omega : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3) with
        hk0 | hk1 | hk2 | hk3
      · obtain rfl : k = 0 := Fin.ext hk0; simp [boxPDVI]
      · obtain rfl : k = 1 := Fin.ext hk1; simp [boxPDVI]
      · obtain rfl : k = 2 := Fin.ext hk2
        exact absurd ⟨hk, hi3 ▸ idx.2⟩ hdisj23
      · obtain rfl : k = 3 := Fin.ext hk3
        exact absurd (Subtype.ext hi3.symm) hne
    rw [hi3] at hterm
    simpa [boxPDVI] using hterm

theorem boxPDVI_satisfiesAssCore : boxPDVI.SatisfiesAssCore where
  nonempty := by
    rw [boxPDVI_feasibleSet]
    exact ⟨0, by norm_num⟩
  compact := by
    rw [boxPDVI_feasibleSet]
    have hcomp : IsCompact (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    refine hcomp.of_isClosed_subset ?_ fun u ⟨h0, h1, h2, h3⟩ i _ ↦ ?_
    · refine (isClosed_le continuous_const
          (by fun_prop : Continuous fun u : Fin 2 → ℝ ↦ u 0)).inter
        ((isClosed_le (by fun_prop : Continuous fun u : Fin 2 → ℝ ↦ u 0) continuous_const).inter
        ((isClosed_le continuous_const
          (by fun_prop : Continuous fun u : Fin 2 → ℝ ↦ u 1)).inter
        (isClosed_le (by fun_prop : Continuous fun u : Fin 2 → ℝ ↦ u 1) continuous_const)))
    · fin_cases i
      · exact ⟨h0, h1⟩
      · exact ⟨h2, h3⟩
  licq u _ := PDVISystem.IsNonsingular.hasLICQAt _ boxPDVI_isNonsingular u

theorem boxPDVI_satisfiesArchimedean : boxPDVI.SatisfiesArchimedean := by
  rw [PDVISystem.satisfiesArchimedean_iff_exists_sos_repr]
  refine ⟨4, by norm_num, X 0 ^ 2 + X 1 ^ 2,
    ![(1 - X 0) ^ 2, (1 + X 0) ^ 2, (1 - X 1) ^ 2, (1 + X 1) ^ 2], ?_, ?_, ?_⟩
  · exact (IsSquare.sq (X 0)).isSumSq.add (IsSquare.sq (X 1)).isSumSq
  · intro i
    fin_cases i <;> exact (IsSquare.sq _).isSumSq
  · simp [Fin.sum_univ_four, boxPDVI, Fin.sum_univ_two, map_ofNat]
    ring

/-- For every `x`, the vertical segment `{u | u₀ = clamp(x₀, -1, 1), u₁ ∈ [-1, 1]}` lies in
`boxPDVI.solSet x`. -/
theorem boxPDVI_branch_subset_solSet (x : Fin 1 → ℝ) :
    {u : Fin 2 → ℝ | u 0 = max (-1 : ℝ) (min 1 (x 0)) ∧ -1 ≤ u 1 ∧ u 1 ≤ 1} ⊆
      boxPDVI.solSet x := by
  intro u ⟨hu0, hu1a, hu1b⟩
  rw [PDVISystem.mem_solSet_iff, boxPDVI_feasibleSet]
  have hu0_ge : -1 ≤ u 0 := hu0 ▸ le_max_left _ _
  have hu0_le : u 0 ≤ 1 := hu0 ▸ max_le (by norm_num) (min_le_left _ _)
  refine ⟨⟨hu0_ge, hu0_le, hu1a, hu1b⟩, fun z ⟨hz0a, hz0b, _, _⟩ ↦ ?_⟩
  simp only [Fin.sum_univ_two, boxPDVI_evalF_zero, boxPDVI_evalF_one, zero_mul, add_zero]
  rcases le_total (x 0) (-1) with hx_le | hx_ge
  · have hux : u 0 = -1 := by
      rw [hu0]
      exact max_eq_left (le_trans (min_le_right _ _) hx_le)
    rw [hux]
    exact mul_nonneg (by linarith) (by linarith)
  · rcases le_total (x 0) 1 with hx_le1 | hx_ge1
    · have hux : u 0 = x 0 := by
        rw [hu0, min_eq_right hx_le1, max_eq_right hx_ge]
      rw [hux, sub_self, zero_mul]
    · have hux : u 0 = 1 := by
        rw [hu0, min_eq_left hx_ge1]
        norm_num
      rw [hux]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-- Nonconstant-`F` counterexample to Theorem 2 (`\label{thm:generic_finiteness}`): with
`K = [-1, 1]²` and `F(x, u) = (u₀ - x₀, 0)`, Assumption 1, nonempty interior, complex
nonsingularity, and the Archimedean condition hold with `𝒟 = ℝ`, yet `𝒮(x)` is infinite for every
`x ∈ ℝ`. -/
theorem thm2_counterexample_nonconstant_F :
    let P := boxPDVI
    P.SatisfiesAssCore ∧ (interior P.feasibleSet).Nonempty ∧ P.IsNonsingular ∧
      P.SatisfiesArchimedean ∧ P.paramFeasibleSet = Set.univ ∧
      ¬ ∃ N ⊆ P.paramFeasibleSet, volume N = 0 ∧
        ∀ x ∈ P.paramFeasibleSet \ N, (P.solSet x).Finite := by
  intro P
  have hdom : P.paramFeasibleSet = Set.univ := by
    ext x
    rw [PDVISystem.mem_paramFeasibleSet_iff]
    simp only [Set.mem_univ, iff_true]
    exact ⟨![max (-1 : ℝ) (min 1 (x 0)), 0],
      boxPDVI_branch_subset_solSet x ⟨rfl, by norm_num, by norm_num⟩⟩
  refine ⟨boxPDVI_satisfiesAssCore, boxPDVI_interior_nonempty, boxPDVI_isNonsingular,
    boxPDVI_satisfiesArchimedean, hdom, ?_⟩
  rintro ⟨N, _, hNvol, hNfin⟩
  have hne_univ : N ≠ Set.univ := by
    intro hEq
    rw [hEq, volume_fin_one_univ] at hNvol
    exact ENNReal.top_ne_zero hNvol
  obtain ⟨x, hxN⟩ : (Set.univ \ N).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hne_univ (Set.univ_subset_iff.mp hemp)
  have hfin : (P.solSet x).Finite := hNfin x (hdom ▸ hxN)
  have himg : (fun t : ℝ ↦ ![max (-1 : ℝ) (min 1 (x 0)), t]) '' Set.Icc (-1 : ℝ) 1 ⊆
      P.solSet x := by
    rintro _ ⟨t, ht, rfl⟩
    exact boxPDVI_branch_subset_solSet x ⟨rfl, ht.1, ht.2⟩
  have hinj : Set.InjOn (fun t : ℝ ↦ ![max (-1 : ℝ) (min 1 (x 0)), t]) (Set.Icc (-1 : ℝ) 1) :=
    fun a _ b _ hab ↦ by simpa using congr_fun hab 1
  exact (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1))
    ((hfin.subset himg).of_finite_image hinj)

end Theorem2Refutations

end Papers.arxiv_2606_09609
