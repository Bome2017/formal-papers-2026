module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lianna Hambardzumyan, Konstantin Myasnikov,
   Artur Riazanov, Morgan Shirley, and Adi Shraibman, "Spiky Rank and Its Applications to Rigidity
   and Circuits", lipics-icalp-2026-106, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.106.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.lipics_icalp_2026_106.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Calculus.Sard.LowDimension
import TauCeti.MeasureTheory.Measure.Haar.Differentiable

/-!
# Spiky Rank of Random Real Matrices (Section 3.2, Theorem 7, Theorem 25, Fact 26)

This module formalizes the measure-theoretic bounds for random real matrices from Section 3.2:

- **Fact 26**: Any polynomial map `ℝ^m → ℝ^n` with `m ≤ n` maps Lebesgue measure-zero sets to
  Lebesgue measure-zero sets (`volume_image_poly_eq_zero`).
- **Sharpness witness for `m > n`**: For `m = 2 > 1 = n`, the coordinate projection `(x, y) ↦ x`
  maps the measure-zero line `ℝ × {0}` onto all of `ℝ` (`exists_poly_image_measure_zero_ne_zero`).
- **Theorem 25 / Theorem 7**: Almost every `N × N` real matrix (with respect to Lebesgue measure,
  or any probability distribution absolutely continuous with respect to Lebesgue measure, such as
  i.i.d. Gaussian or uniform entries) has spiky rank at least `N / 2`
  (`volume_spikyRank_lt_half_eq_zero`, `measure_spikyRank_ge_half_eq_one`,
  `ae_spikyRank_ge_half`).
-/

public section

namespace Papers.lipics_icalp_2026_106

open Matrix MeasureTheory
open scoped BigOperators Matrix

section Fact26

/-- Evaluation of a multivariate real polynomial is everywhere differentiable. -/
private theorem differentiable_mvPolynomial_eval {m : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    Differentiable ℝ (fun x : Fin m → ℝ => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using differentiable_const a
  | add p q hp hq =>
    simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
    simpa only [map_mul, MvPolynomial.eval_X] using hp.fun_mul (differentiable_apply i)

/-- **Fact 26**: Any polynomial map `P : ℝ^m → ℝ^n` with `m ≤ n` maps Lebesgue measure-zero sets
to Lebesgue measure-zero sets. -/
theorem volume_image_poly_eq_zero {m n : ℕ} (hmn : m ≤ n)
    (P : Fin n → MvPolynomial (Fin m) ℝ) {s : Set (Fin m → ℝ)}
    (hs : (volume : Measure (Fin m → ℝ)) s = 0) :
    (volume : Measure (Fin n → ℝ))
      ((fun x : Fin m → ℝ => fun j : Fin n => MvPolynomial.eval x (P j)) '' s) = 0 := by
  have : (volume : Measure (Fin m → ℝ)).IsAddHaarMeasure :=
    MeasureTheory.isAddHaarMeasure_volume_pi (Fin m)
  have : (volume : Measure (Fin n → ℝ)).IsAddHaarMeasure :=
    MeasureTheory.isAddHaarMeasure_volume_pi (Fin n)
  have hf : Differentiable ℝ (fun x : Fin m → ℝ => fun j : Fin n => MvPolynomial.eval x (P j)) :=
    differentiable_pi.mpr fun j => differentiable_mvPolynomial_eval (P j)
  have hdim : Module.finrank ℝ (Fin m → ℝ) ≤ Module.finrank ℝ (Fin n → ℝ) := by
    simpa [Module.finrank_fin_fun] using hmn
  exact hf.differentiableOn.addHaar_image_eq_zero volume volume hdim hs

/-- Sharpness witness for Fact 26 when `m > n`: the polynomial projection `ℝ² → ℝ`, `(x, y) ↦ x`
maps the Lebesgue measure-zero set `ℝ × {0}` to all of `ℝ` (which has positive measure). -/
theorem exists_poly_image_measure_zero_ne_zero :
    ∃ (P : Fin 1 → MvPolynomial (Fin 2) ℝ) (s : Set (Fin 2 → ℝ)),
      (volume : Measure (Fin 2 → ℝ)) s = 0 ∧
      (volume : Measure (Fin 1 → ℝ))
        ((fun x : Fin 2 → ℝ => fun j : Fin 1 => MvPolynomial.eval x (P j)) '' s) ≠ 0 := by
  let P : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ => MvPolynomial.X 0
  let g : (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun t => ![t 0, 0]
  let s : Set (Fin 2 → ℝ) := Set.range g
  refine ⟨P, s, ?_, ?_⟩
  · have : (volume : Measure (Fin 2 → ℝ)).IsAddHaarMeasure :=
      MeasureTheory.isAddHaarMeasure_volume_pi (Fin 2)
    have hg : Differentiable ℝ g := by
      refine differentiable_pi.mpr fun i => ?_
      fin_cases i
      · simpa [g] using differentiable_apply (0 : Fin 1)
      · simp [g]
    have hdim : Module.finrank ℝ (Fin 1 → ℝ) < Module.finrank ℝ (Fin 2 → ℝ) := by
      simp
    exact hg.addHaar_range_eq_zero_of_finrank_lt_finrank volume hdim
  · have himg :
        (fun x : Fin 2 → ℝ => fun j : Fin 1 => MvPolynomial.eval x (P j)) '' s = Set.univ := by
      ext y
      simp only [Set.mem_image, Set.mem_univ, iff_true]
      refine ⟨g y, ⟨y, rfl⟩, ?_⟩
      ext j
      fin_cases j
      simp [P, g]
    rw [himg]
    have : (volume : Measure (Fin 1 → ℝ)).IsAddHaarMeasure :=
      MeasureTheory.isAddHaarMeasure_volume_pi (Fin 1)
    exact Measure.measure_univ_ne_zero.mpr (NeZero.ne _)

end Fact26

section Theorem25

/-- The set of blocky `N × N` real matrices is finite (every entry is `0` or `1`). -/
private theorem finite_isBlocky_real (N : ℕ) :
    Set.Finite {B : Matrix (Fin N) (Fin N) ℝ | IsBlocky B} := by
  let φ : Matrix (Fin N) (Fin N) ℝ → (Fin N → Fin N → Bool) :=
    fun B i j => decide (B i j = 1)
  refine Set.Finite.of_finite_image (f := φ) (Set.toFinite _) ?_
  intro A hA B hB hAB
  ext i j
  have hA01 : A i j = 1 ∨ A i j = 0 := by
    rcases hA with ⟨k, S, T, _, _, hAeq⟩
    rw [hAeq i j]
    split_ifs <;> simp
  have hB01 : B i j = 1 ∨ B i j = 0 := by
    rcases hB with ⟨k, S, T, _, _, hBeq⟩
    rw [hBeq i j]
    split_ifs <;> simp
  have heq : decide (A i j = 1) = decide (B i j = 1) := congrFun (congrFun hAB i) j
  have hiff : A i j = 1 ↔ B i j = 1 := by
    simpa [decide_eq_decide] using heq
  rcases hA01 with hA1 | hA0
  · rw [hA1, hiff.mp hA1]
  · rcases hB01 with hB1 | hB0
    · exfalso
      have := hiff.mpr hB1
      linarith
    · rw [hA0, hB0]

/-- **Theorem 25 / Theorem 7 (Lebesgue measure-zero form)**: The set of `N × N` real matrices with
spiky rank strictly less than `N / 2` has Lebesgue measure zero. -/
theorem volume_spikyRank_lt_half_eq_zero (N : ℕ) :
    (volume : Measure (Fin N × Fin N → ℝ))
      {v : Fin N × Fin N → ℝ |
        (spikyRank (Matrix.of (Function.curry v)) : ℝ) < (N : ℝ) / 2} = 0 := by
  have : (volume : Measure (Fin N × Fin N → ℝ)).IsAddHaarMeasure :=
    MeasureTheory.isAddHaarMeasure_volume_pi (Fin N × Fin N)
  let BlockySet : Type := {B : Matrix (Fin N) (Fin N) ℝ // IsBlocky B}
  have : Finite BlockySet := (finite_isBlocky_real N).to_subtype
  let Idx : Type := Σ r : {r : ℕ // 2 * r < N}, (Fin r.1 → BlockySet)
  have : Finite {r : ℕ // 2 * r < N} :=
    Finite.of_injective (fun r : {r : ℕ // 2 * r < N} => (⟨r.1, by omega⟩ : Fin N))
      (fun _ _ h => Subtype.ext (Fin.mk.inj h))
  have : Finite Idx := inferInstance
  let paramMap : Idx → Set (Fin N × Fin N → ℝ) := fun ⟨⟨r, _⟩, B⟩ =>
    Set.range fun z : (Fin r × Fin N ⊕ Fin r × Fin N) → ℝ =>
      fun p : Fin N × Fin N =>
        ∑ k : Fin r, (B k).1 p.1 p.2 * (z (Sum.inl (k, p.1)) * z (Sum.inr (k, p.2)))
  have hsub :
      {v : Fin N × Fin N → ℝ |
        (spikyRank (Matrix.of (Function.curry v)) : ℝ) < (N : ℝ) / 2} ⊆
      ⋃ idx : Idx, paramMap idx := by
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv
    set M : Matrix (Fin N) (Fin N) ℝ := Matrix.of (Function.curry v) with hM_def
    set r : ℕ := spikyRank M with hr_def
    have hr_lt : 2 * r < N := by
      have : (2 * r : ℝ) < (N : ℝ) := by linarith
      exact_mod_cast this
    rcases (spikyRank_le_iff (M := M) (r := r)).mp hr_def.le with ⟨S, hS, hMsum⟩
    choose B u w hB hSeq using hS
    refine Set.mem_iUnion.mpr ⟨⟨⟨r, hr_lt⟩, fun k => ⟨B k, hB k⟩⟩, ?_⟩
    let z : (Fin r × Fin N ⊕ Fin r × Fin N) → ℝ :=
      Sum.elim (fun p => u p.1 p.2) (fun p => w p.1 p.2)
    refine ⟨z, ?_⟩
    funext p
    change ∑ k : Fin r, (B k) p.1 p.2 * (u k p.1 * w k p.2) = M p.1 p.2
    rw [hMsum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hSeq k]
    simp [Matrix.hadamard_apply, Matrix.vecMulVec_apply]
  refine measure_mono_null hsub (measure_iUnion_null fun idx => ?_)
  rcases idx with ⟨⟨r, hr_lt⟩, B⟩
  let φ : ((Fin r × Fin N ⊕ Fin r × Fin N) → ℝ) → (Fin N × Fin N → ℝ) :=
    fun z p => ∑ k : Fin r, (B k).1 p.1 p.2 * (z (Sum.inl (k, p.1)) * z (Sum.inr (k, p.2)))
  have hφ : Differentiable ℝ φ := by
    refine differentiable_pi.mpr fun p => ?_
    refine Differentiable.fun_sum fun k _ => ?_
    exact (differentiable_const ((B k).1 p.1 p.2)).fun_mul
      ((differentiable_apply (Sum.inl (k, p.1))).fun_mul (differentiable_apply (Sum.inr (k, p.2))))
  have hdim :
      Module.finrank ℝ ((Fin r × Fin N ⊕ Fin r × Fin N) → ℝ) <
      Module.finrank ℝ (Fin N × Fin N → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hNpos : 0 < N := by omega
    nlinarith
  exact hφ.addHaar_range_eq_zero_of_finrank_lt_finrank volume hdim

/-- **Theorem 25 / Theorem 7 (almost-sure form)**: Under any probability measure `μ` on
`N × N` real matrices that is absolutely continuous with respect to Lebesgue measure, a random
matrix has spiky rank at least `N / 2` with probability `1`. -/
theorem measure_spikyRank_ge_half_eq_one (N : ℕ)
    (μ : Measure (Fin N × Fin N → ℝ)) [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) :
    μ {v : Fin N × Fin N → ℝ |
      (N : ℝ) / 2 ≤ (spikyRank (Matrix.of (Function.curry v)) : ℝ)} = 1 := by
  let S : Set (Fin N × Fin N → ℝ) :=
    {v | (N : ℝ) / 2 ≤ (spikyRank (Matrix.of (Function.curry v)) : ℝ)}
  have hSc : Sᶜ = {v | (spikyRank (Matrix.of (Function.curry v)) : ℝ) < (N : ℝ) / 2} := by
    ext v
    simp [S, not_le]
  have hμSc : μ Sᶜ = 0 := by
    rw [hSc]
    exact hμ (volume_spikyRank_lt_half_eq_zero N)
  have hle : μ S ≤ 1 := by
    calc μ S ≤ μ Set.univ := measure_mono (Set.subset_univ S)
      _ = 1 := measure_univ
  have hge : 1 ≤ μ S := by
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ = μ (S ∪ Sᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ S + μ Sᶜ := measure_union_le S Sᶜ
      _ = μ S := by rw [hμSc, add_zero]
  exact le_antisymm hle hge

/-- **Theorem 25 / Theorem 7 (`∀ᵐ` form)**: Under any measure `μ ≪ volume` on `N × N` real
matrices, almost every matrix has spiky rank at least `N / 2`. -/
theorem ae_spikyRank_ge_half (N : ℕ)
    (μ : Measure (Fin N × Fin N → ℝ)) (hμ : μ ≪ volume) :
    ∀ᵐ v ∂μ, (N : ℝ) / 2 ≤ (spikyRank (Matrix.of (Function.curry v)) : ℝ) := by
  rw [ae_iff]
  have hset :
      {v : Fin N × Fin N → ℝ | ¬ ((N : ℝ) / 2 ≤ (spikyRank (Matrix.of (Function.curry v)) : ℝ))} =
      {v : Fin N × Fin N → ℝ | (spikyRank (Matrix.of (Function.curry v)) : ℝ) < (N : ℝ) / 2} := by
    ext v
    simp [not_le]
  rw [hset]
  exact hμ (volume_spikyRank_lt_half_eq_zero N)

end Theorem25

end Papers.lipics_icalp_2026_106
