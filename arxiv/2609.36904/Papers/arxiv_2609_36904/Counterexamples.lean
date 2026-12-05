module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender Kumar, Sumandeep Kaur,
   "Irreducible $\mathbb Z_+$-modules over $\mathbb Z[\sqrt[m]{d_1},\sqrt[m]{d_2},\ldots,
   \sqrt[m]{d_r}]$", arXiv:2609.36904, https://arxiv.org/abs/2609.36904. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36904.Defs
public import Papers.arxiv_2609_36904.MatrixMethod
public import Papers.arxiv_2609_36904.RadicalRing
public import Papers.arxiv_2609_36904.SingleRadical

import Mathlib.Data.Fin.VecNotation
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum

/-!
# Source Discrepancy Counterexamples

This module provides explicit, compiling Lean counterexamples on genuine nonnegative integer
matrices and genuine radical subrings satisfying the stated assumptions of Section 2 and
Section 3 of Surender Kumar and Sumandeep Kaur (`arXiv:2609.36904`), demonstrating why the
strengthened hypotheses recorded in `README.md#formalization-notes` are necessary.

## Main declarations

* `Papers.arxiv_2609_36904.lemma_su_part1_counterexample`: counterexample to `Lemma 2.5(1)`
  when `B₁ ≠ B₂` are cyclic shifts (`m = 2, d₁ = 6, d₂ = 5`, `b₁ = ![2, 3]`, `b₂ = ![3, 2]`,
  `A = ![![0, 1], ![1, 0]] ≠ 0`).
* `Papers.arxiv_2609_36904.lemma_su_part2_counterexample`: counterexample to `Lemma 2.5(2)`
  when `b` is not all equal yet is periodic under cyclic shifts (`m = 4, d₁ = 36, d₂ = 5`,
  `b = ![2, 3, 2, 3]`, `A` permutation matrix for shift `2` — non-scalar!).
* `Papers.arxiv_2609_36904.theorem_susu_prime_power_counterexample`: counterexample to
  `Theorem 3.1` for composite `m = 4` and `4`-th power free `d = 4 = 2^2` with `n = 6 > 4`
  where `m = 4 ∤ 6`.
* `Papers.arxiv_2609_36904.theorem_suman_and_su_prime_power_counterexample`: counterexample to
  `Theorem 3.2` and `Theorem 3.4` for `m = 4, d = 4` (`ℤ[4^(1/4)] = ℤ[√2]`), constructing a
  genuine irreducible $\mathbb{Z}_+$-module of rank `2 ≠ 4`.

## Source correspondence

* `README.md#formalization-notes`: all compiling counterexamples establishing sharpness of the
  repaired hypotheses.

## Formalization Notes

* All four counterexample theorems satisfy every standing (`d ≥ 2`, `m`-th power free, coprime)
  and local hypothesis of the un-repaired compiled statements and falsify their un-repaired
  conclusions, confirming the sharpness of the repairs in `MatrixMethod.lean`, `SingleRadical.lean`,
  and `Classification.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2609_36904

section MatrixCounterexamples

/-- Counterexample to un-repaired `Lemma 2.5(1)`: for `m = 2, d₁ = 6, d₂ = 5`, `b₁ = ![2, 3]` and
`b₂ = ![3, 2]` are cyclic shifts of each other (so `B₁ ≠ B₂`), yet `A = ![![0, 1], ![1, 0]] ≠ 0`
satisfies `B₁ * A = A * B₂` and all nonzero entries divide `5`. -/
theorem lemma_su_part1_counterexample :
    ∃ (b₁ b₂ : Fin 2 → ℕ) (A : Matrix (Fin 2) (Fin 2) ℕ),
      Nat.Coprime 6 5 ∧
      (∏ i : Fin 2, b₁ i = 6) ∧ (∏ i : Fin 2, b₂ i = 6) ∧
      (∀ i : Fin 2, 0 < b₁ i) ∧ (∀ i : Fin 2, 0 < b₂ i) ∧
      (∃ i j, b₁ i ≠ b₁ j) ∧ (∃ i j, b₂ i ≠ b₂ j) ∧
      (∀ i j, A i j ≠ 0 → A i j ∣ 5) ∧
      cyclicMatrix b₁ ≠ cyclicMatrix b₂ ∧
      cyclicMatrix b₁ * A = A * cyclicMatrix b₂ ∧
      A ≠ 0 := by
  let b₁ : Fin 2 → ℕ := ![2, 3]
  let b₂ : Fin 2 → ℕ := ![3, 2]
  let A : Matrix (Fin 2) (Fin 2) ℕ := ![![0, 1], ![1, 0]]
  refine ⟨b₁, b₂, A, by decide, by decide, by decide, ?_, ?_, ⟨0, 1, by decide⟩,
    ⟨0, 1, by decide⟩, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i j hnz; fin_cases i <;> fin_cases j <;> simp_all [A]
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    revert h01
    decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    revert h01
    decide

/-- Counterexample to un-repaired `Lemma 2.5(2)`: for `m = 4, d₁ = 36, d₂ = 5`, `b = ![2, 3, 2, 3]`
has product `36` (which is `4`-th power free since `36 = 2^2 * 3^2`) and entries not all equal,
yet `b` has cyclic period `2` so the shift-by-`2` permutation matrix `A` commutes with
`cyclicMatrix b`, has all nonzero entries dividing `5`, and is not a scalar matrix. -/
theorem lemma_su_part2_counterexample :
    ∃ (b : Fin 4 → ℕ) (A : Matrix (Fin 4) (Fin 4) ℕ),
      Nat.Coprime 36 5 ∧
      (∏ i : Fin 4, b i = 36) ∧
      (∀ i : Fin 4, 0 < b i) ∧
      (∃ i j, b i ≠ b j) ∧
      (∀ i j, A i j ≠ 0 → A i j ∣ 5) ∧
      cyclicMatrix b * A = A * cyclicMatrix b ∧
      ¬ ∃ c : ℕ, A = c • (1 : Matrix (Fin 4) (Fin 4) ℕ) := by
  let b : Fin 4 → ℕ := ![2, 3, 2, 3]
  let A : Matrix (Fin 4) (Fin 4) ℕ := Matrix.of fun i j ↦ if j = i + (2 : Fin 4) then 1 else 0
  refine ⟨b, A, by decide, by decide, ?_, ⟨0, 1, by decide⟩,
    fun i j hnz ↦ ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · dsimp only [A, Matrix.of_apply] at hnz ⊢
    split_ifs at hnz ⊢ with h
    · exact one_dvd 5
    · exact absurd rfl hnz
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · rintro ⟨c, hc⟩
    have h02 := congrFun (congrFun hc 0) 2
    have hA02 : A 0 2 = 1 := by decide
    have hc02 : (c • (1 : Matrix (Fin 4) (Fin 4) ℕ)) 0 2 = 0 := by
      simp [Matrix.smul_apply]
    rw [hA02, hc02] at h02
    exact one_ne_zero h02

/-- Counterexample to un-repaired `Theorem 3.1` for composite `m = 4` and `d = 4 = 2^2`:
`d = 4 ≥ 2` is `4`-th power free (`¬ ∃ a ≥ 2, a^4 ∣ 4`), and the `6 × 6` block-diagonal matrix
`A = diag([[0, 2], [1, 0]], [[0, 2], [1, 0]], [[0, 2], [1, 0]])` satisfies `A ^ 4 = 4 • I_6`
with `6 > 4`, yet `4 ∤ 6`. -/
theorem theorem_susu_prime_power_counterexample :
    ∃ A : Matrix (Fin 6) (Fin 6) ℕ,
      (6 > 4) ∧
      (∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ 4) ∧
      A ^ 4 = 4 • (1 : Matrix (Fin 6) (Fin 6) ℕ) ∧
      ¬ ∃ t : ℕ, 6 = 4 * t := by
  let A : Matrix (Fin 6) (Fin 6) ℕ := Matrix.of fun i j ↦
    if i.1 / 2 = j.1 / 2 then
      if i.1 % 2 = 0 ∧ j.1 % 2 = 1 then 2
      else if i.1 % 2 = 1 ∧ j.1 % 2 = 0 then 1
      else 0
    else 0
  refine ⟨A, by omega, fun p hp hdvd ↦ ?_, ?_, by omega⟩
  · have hle : p ^ 4 ≤ 4 := Nat.le_of_dvd (by omega) hdvd
    have h16 : 2 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp.two_le 4
    omega
  · ext i j
    fin_cases i <;> fin_cases j <;> decide

end MatrixCounterexamples

section ModuleCounterexamples

private lemma pow_four_four_eq_sqrt_two :
    radicalRoot 4 4 = Real.sqrt 2 := by
  rw [radicalRoot_def, Real.sqrt_eq_rpow]
  have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma radicalSubring_4_4_le_span :
    ∀ x ∈ radicalSubring 4 (fun _ : Fin 1 ↦ 4),
      ∃ a b : ℤ, (x : ℝ) = a + b * Real.sqrt 2 := by
  let S : Subring ℝ :=
    { carrier := {y : ℝ | ∃ a b : ℤ, y = a + b * Real.sqrt 2}
      zero_mem' := ⟨0, 0, by simp⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
      neg_mem' := by
        rintro _ ⟨a, b, rfl⟩
        exact ⟨-a, -b, by push_cast; ring⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ * a₂ + 2 * b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
        push_cast
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc (↑a₁ + ↑b₁ * Real.sqrt 2) * (↑a₂ + ↑b₂ * Real.sqrt 2)
            = ↑a₁ * ↑a₂ + (↑a₁ * ↑b₂ + ↑b₁ * ↑a₂) * Real.sqrt 2 +
              ↑b₁ * ↑b₂ * (Real.sqrt 2 * Real.sqrt 2) := by ring
          _ = ↑a₁ * ↑a₂ + 2 * ↑b₁ * ↑b₂ + (↑a₁ * ↑b₂ + ↑b₁ * ↑a₂) * Real.sqrt 2 := by
              rw [hsq]; ring }
  have hle : radicalSubring 4 (fun _ : Fin 1 ↦ 4) ≤ S := by
    rw [radicalSubring_le_iff]
    intro _
    rw [pow_four_four_eq_sqrt_two]
    exact ⟨0, 1, by simp⟩
  intro x hx
  exact hle hx

private noncomputable def quadRootFourBasis :
    Module.Basis (Fin 2) ℤ (radicalSubring 4 (fun _ : Fin 1 ↦ 4)) :=
  let R := radicalSubring 4 (fun _ : Fin 1 ↦ 4)
  let α : R := ⟨Real.sqrt 2, pow_four_four_eq_sqrt_two ▸ radicalRoot_mem_subring 4 (fun _ ↦ 4) 0⟩
  let vec : Fin 2 → R := fun i ↦ if i = 0 then 1 else α
  have hli : LinearIndependent ℤ vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval := congrArg Subtype.val hc
    have hsum : (∑ i : Fin 2, c i • vec i : R).1 =
        (c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2 := by
      simp [Fin.sum_univ_two, vec, α, zsmul_eq_mul]
    rw [hsum] at hval
    have hrat : c 0 = 0 ∧ c 1 = 0 := by
      by_cases hc1 : c 1 = 0
      · have hc0r : (c 0 : ℝ) = (0 : ℤ) := by simpa [hc1] using hval
        exact ⟨Int.cast_injective hc0r, hc1⟩
      · exfalso
        have hsqrt : Real.sqrt 2 = (((-c 0 : ℚ) / (c 1 : ℚ) : ℚ) : ℝ) := by
          have hc1r : (c 1 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc1
          have hval0 : (c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2 = 0 := by simpa using hval
          push_cast
          field_simp [hc1r]
          linarith
        exact irrational_sqrt_two ⟨(-c 0 : ℚ) / (c 1 : ℚ), hsqrt.symm⟩
    intro i
    fin_cases i
    · exact hrat.1
    · exact hrat.2
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range vec) := by
    intro x _
    obtain ⟨a, b, hx_eq⟩ := radicalSubring_4_4_le_span x.1 x.2
    have hmem : a • vec 0 + b • vec 1 ∈ Submodule.span ℤ (Set.range vec) :=
      Submodule.add_mem _
        (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ b (Submodule.subset_span ⟨1, rfl⟩))
    have hx_sub : x = a • vec 0 + b • vec 1 := by
      apply Subtype.ext
      simp [vec, α, hx_eq, zsmul_eq_mul]
    rwa [hx_sub]
  Module.Basis.mk hli hsp

private lemma quadRootFourBasis_zero : quadRootFourBasis 0 = 1 := by
  simp [quadRootFourBasis]

private lemma quadRootFourBasis_one :
    (quadRootFourBasis 1 : ℝ) = Real.sqrt 2 := by
  simp [quadRootFourBasis]

private lemma quadRootFourBasis_isZPlusRingBasis : IsZPlusRingBasis quadRootFourBasis := by
  let b := quadRootFourBasis
  have h11 : b 1 * b 1 = (2 : ℤ) • b 0 := by
    apply Subtype.ext
    change (b 1 : ℝ) * (b 1 : ℝ) = ((2 : ℤ) • (b 0 : ℝ))
    rw [quadRootFourBasis_one]
    have h0 : (b 0 : ℝ) = 1 := congrArg Subtype.val quadRootFourBasis_zero
    rw [h0, Real.mul_self_sqrt (by norm_num), zsmul_eq_mul]
    norm_num
  refine ⟨⟨0, quadRootFourBasis_zero⟩, fun i j l ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · change 0 ≤ (b.repr (b 0 * b 0)) l
    rw [quadRootFourBasis_zero, one_mul, ← quadRootFourBasis_zero, b.repr_self_apply]
    split_ifs <;> norm_num
  · change 0 ≤ (b.repr (b 0 * b 1)) l
    rw [quadRootFourBasis_zero, one_mul, b.repr_self_apply]
    split_ifs <;> norm_num
  · change 0 ≤ (b.repr (b 1 * b 0)) l
    rw [quadRootFourBasis_zero, mul_one, b.repr_self_apply]
    split_ifs <;> norm_num
  · change 0 ≤ (b.repr (b 1 * b 1)) l
    rw [h11, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, b.repr_self_apply]
    split_ifs <;> norm_num

private lemma quadRootFourBasis_isZPlusModuleBasis :
    IsZPlusModuleBasis quadRootFourBasis quadRootFourBasis :=
  quadRootFourBasis_isZPlusRingBasis.2

private lemma quadRootFourBasis_isIrreducible :
    IsIrreducibleZPlusModule (radicalSubring 4 (fun _ : Fin 1 ↦ 4)) quadRootFourBasis := by
  let R := radicalSubring 4 (fun _ : Fin 1 ↦ 4)
  let b := quadRootFourBasis
  refine ⟨⟨⟨b 0, 0, fun h ↦ b.ne_zero 0 h⟩⟩, fun S hS ↦ ?_⟩
  by_cases hne : S = ∅
  · left; exact hne
  · right
    obtain ⟨j₀, hj₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hb1_mem : ∀ j ∈ S, ∀ k : Fin 2, j ≠ k → k ∈ S := by
      intro j hj k hjk
      have hact : b 1 • b j ∈ Submodule.span ℤ (b '' S) :=
        hS (b 1) (b j) (Submodule.subset_span ⟨j, hj, rfl⟩)
      rw [Finsupp.mem_span_image_iff_linearCombination] at hact
      rcases hact with ⟨c, hc_supp, hc_eq⟩
      have hrepr : c = b.repr (b 1 • b j) := by
        have hcoe : b.repr.symm c = Finsupp.linearCombination ℤ b c :=
          DFunLike.congr_fun b.coe_repr_symm c
        apply b.repr.symm.injective
        rw [b.repr.symm_apply_apply, hcoe, hc_eq]
      have hk_supp : k ∈ c.support := by
        rw [hrepr, Finsupp.mem_support_iff]
        fin_cases j <;> fin_cases k
        · exact absurd rfl hjk
        · change (b.repr (b 1 * b 0)) 1 ≠ 0
          rw [quadRootFourBasis_zero, mul_one, b.repr_self_apply]
          simp
        · have h11 : b 1 * b 1 = (2 : ℤ) • b 0 := by
            apply Subtype.ext
            change (b 1 : ℝ) * (b 1 : ℝ) = ((2 : ℤ) • (b 0 : ℝ))
            rw [quadRootFourBasis_one]
            have h0 : (b 0 : ℝ) = 1 := congrArg Subtype.val quadRootFourBasis_zero
            rw [h0, Real.mul_self_sqrt (by norm_num), zsmul_eq_mul]
            norm_num
          change (b.repr (b 1 * b 1)) 0 ≠ 0
          rw [h11, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, b.repr_self_apply]
          simp
        · exact absurd rfl hjk
      exact hc_supp hk_supp
    ext k
    simp only [Set.mem_univ, iff_true]
    by_cases hkj : j₀ = k
    · rwa [← hkj]
    · exact hb1_mem j₀ hj₀ k hkj

/-- Counterexample to un-repaired `Theorem 3.2` and `Theorem 3.4` (`m = 4, d = 4 = 2^2`):
`4 ≥ 2` is `4`-th power free, yet `ℤ[4^(1/4)] = ℤ[√2]` itself carries a rank-`2` irreducible
`ℤ_+`-module over `ℤ[4^(1/4)]`, whereas the un-repaired conclusion claims rank `4 ≠ 2`. -/
theorem theorem_suman_and_su_prime_power_counterexample :
    (∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ 4) ∧
    ∃ (bR : Module.Basis (Fin 2) ℤ (radicalSubring 4 (fun _ : Fin 1 ↦ 4))),
      IsZPlusRingBasis bR ∧
      IsZPlusModuleBasis bR bR ∧
      IsIrreducibleZPlusModule (radicalSubring 4 (fun _ : Fin 1 ↦ 4)) bR ∧
      Fintype.card (Fin 2) ≠ 4 := by
  refine ⟨fun p hp hdvd ↦ ?_, quadRootFourBasis, quadRootFourBasis_isZPlusRingBasis,
    quadRootFourBasis_isZPlusModuleBasis, quadRootFourBasis_isIrreducible, by decide⟩
  have hle : p ^ 4 ≤ 4 := Nat.le_of_dvd (by omega) hdvd
  have h16 : 2 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp.two_le 4
  omega

end ModuleCounterexamples

end Papers.arxiv_2609_36904
