module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Li, Andi Han, Jiaojiao Jiang, Junbin
   Gao, "The Exact Worst-Case Tail Probability under Bounded Kurtosis", arXiv:2607.05226,
   https://arxiv.org/abs/2607.05226. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Galois.TranscendentalBaseChange
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.IntermediateValue

/-!
# Algebraic Degree Impossibility for the Kurtosis Tail Central Regime

Formalization of the quadratic-tower impossibility result showing that the worst-case tail
probability `V₁(1/2, 2)` in the central regime (IIIb) cannot be expressed by nested square roots
over `ℚ`.

## Main declarations

- **Iterated quadratic extensions (`item:tower`)**:
  `natDegree_minpoly_dvd_two_pow_of_isQuadraticTower`,
  `not_mem_isQuadraticTower_of_natDegree_minpoly_eq_six`,
  `not_isQuadraticallySolvable_of_natDegree_minpoly_eq_six`,
  `isQuadraticTower_adjoin_sqrt_two`, `natDegree_minpoly_sqrt_two_dvd_two_pow`.
- **Minimal polynomials at `(t, κ) = (1/2, 2)` and irreducibility**:
  `endpointMinPolyHalfTwoInt`, `endpointMinPolyHalfTwoInt_def`,
  `endpointMinPolyHalfTwo`, `endpointMinPolyHalfTwo_def`,
  `minCHalfTwoInt`, `minCHalfTwoInt_def`, `minCHalfTwo`, `minCHalfTwo_def`,
  `irreducible_endpointMinPolyHalfTwo`, `irreducible_minCHalfTwo`.
- **Algebraic elimination for System `(S)` at `(t, κ) = (1/2, 2)`**:
  `endpointMinPolyHalfTwo_eval_eq_zero_of_systemS_half_two`,
  `natDegree_minpoly_eq_six_of_endpointMinPolyHalfTwo_eval_zero`,
  `not_isQuadraticallySolvable_of_endpointMinPolyHalfTwo_eval_zero`,
  `endpointMinPolyHalfTwo_eval_eq_zero_of_systemS`, `not_isQuadraticallySolvable_of_systemS`,
  `exists_systemS_half_two_solution`.

## Source correspondence

- `sections/9j_register.tex`:
  quadratic-tower degree obstruction theorems in Section 1.
- `sections/3_results.tex` (lines 204–246),
  `sections/9_appendix.tex` (lines 361–372), and
  `sections/9j_register.tex`:
  minimal polynomials, irreducibility, System `(S)` elimination, and non-vacuity in Sections 2–3.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_05226

/-! ### 1. Iterated quadratic extensions (`item:tower`) -/

section QuadraticTowerDegree

open IntermediateField

private lemma finrank_eq_finrank_extendScalars_bot {L : IntermediateField ℚ ℝ}
    (hL : (⊥ : IntermediateField ℚ ℝ) ≤ L) [FiniteDimensional ℚ ↥L] :
    Module.finrank ℚ ↥L = Module.finrank ↥(⊥ : IntermediateField ℚ ℝ) ↥(extendScalars hL) := by
  have hLeq : ↥(extendScalars hL) ≃ₐ[ℚ] ↥L := equivOfEq (extendScalars_restrictScalars hL)
  have : FiniteDimensional ℚ ↥(extendScalars hL) := hLeq.symm.toLinearEquiv.finiteDimensional
  have hmul := Module.finrank_mul_finrank ℚ ↥(⊥ : IntermediateField ℚ ℝ) ↥(extendScalars hL)
  rw [IntermediateField.finrank_bot, one_mul, hLeq.toLinearEquiv.finrank_eq] at hmul
  exact hmul.symm

/-- Any element `v` of an iterated quadratic extension `M` of `ℚ` inside `ℝ` has minimal
polynomial degree over `ℚ` dividing `2 ^ k` for some `k : ℕ`. -/
theorem natDegree_minpoly_dvd_two_pow_of_isQuadraticTower
    {M : IntermediateField ℚ ℝ} (hM : IsQuadraticTower ⊥ M) {v : ℝ} (hv : v ∈ M) :
    ∃ k : ℕ, (minpoly ℚ v).natDegree ∣ 2 ^ k := by
  obtain ⟨k, hk⟩ := hM.exists_finrank_dvd_two_pow
  have : FiniteDimensional ↥(⊥ : IntermediateField ℚ ℝ) ↥(extendScalars hM.le) :=
    hM.isRadicalTower.finiteDimensional
  have : FiniteDimensional ℚ ↥(extendScalars hM.le) :=
    FiniteDimensional.trans ℚ ↥(⊥ : IntermediateField ℚ ℝ) ↥(extendScalars hM.le)
  have hMeq : ↥(extendScalars hM.le) ≃ₐ[ℚ] ↥M := equivOfEq (extendScalars_restrictScalars hM.le)
  have : FiniteDimensional ℚ ↥M := hMeq.toLinearEquiv.finiteDimensional
  have hdvd := minpoly.degree_dvd (K := ℚ) (L := ↥M) (IsIntegral.of_finite ℚ (⟨v, hv⟩ : ↥M))
  rw [← minpoly.algHom_eq M.val M.val.injective ⟨v, hv⟩,
    finrank_eq_finrank_extendScalars_bot hM.le] at hdvd
  exact ⟨k, hdvd.trans hk⟩

/-- An element `v : ℝ` whose minimal polynomial over `ℚ` has degree `6` does not lie in any
quadratic tower `M` over `⊥ : IntermediateField ℚ ℝ`. -/
theorem not_mem_isQuadraticTower_of_natDegree_minpoly_eq_six
    {M : IntermediateField ℚ ℝ} (hM : IsQuadraticTower ⊥ M) {v : ℝ}
    (hv : (minpoly ℚ v).natDegree = 6) : v ∉ M := fun hmem ↦ by
  obtain ⟨k, hk⟩ := natDegree_minpoly_dvd_two_pow_of_isQuadraticTower hM hmem
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three ((by decide : 3 ∣ 6).trans (hv ▸ hk))
  omega

/-- An element `v : ℝ` whose minimal polynomial over `ℚ` has degree `6` does not generate a
quadratically solvable intermediate field over `⊥ : IntermediateField ℚ ℝ`. -/
theorem not_isQuadraticallySolvable_of_natDegree_minpoly_eq_six
    {v : ℝ} (hv : (minpoly ℚ v).natDegree = 6) :
    ¬ IsQuadraticallySolvable (⊥ : IntermediateField ℚ ℝ) ℚ⟮v⟯ := fun hsolv ↦ by
  obtain ⟨k, hk⟩ := hsolv.exists_finrank_dvd_two_pow bot_le
  have hint : IsIntegral ℚ v := by
    by_contra hni; rw [minpoly.eq_zero hni, Polynomial.natDegree_zero] at hv; omega
  have : FiniteDimensional ℚ ℚ⟮v⟯ := adjoin.finiteDimensional hint
  have hfin := finrank_eq_finrank_extendScalars_bot (bot_le : (⊥ : IntermediateField ℚ ℝ) ≤ ℚ⟮v⟯)
  rw [adjoin.finrank hint, hv] at hfin
  have h32 : 3 ∣ 2 :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_three ((by decide : 3 ∣ 6).trans (hfin ▸ hk))
  omega

/-- Positive witness: `ℚ⟮Real.sqrt 2⟯` is a quadratic tower over `⊥ : IntermediateField ℚ ℝ`. -/
theorem isQuadraticTower_adjoin_sqrt_two :
    IsQuadraticTower (⊥ : IntermediateField ℚ ℝ) ℚ⟮Real.sqrt 2⟯ := by
  have hsq : (Real.sqrt 2) ^ 2 ∈ (⊥ : IntermediateField ℚ ℝ) := by
    rw [Real.sq_sqrt (by norm_num)]; exact mem_bot.mpr ⟨2, by norm_num⟩
  simpa [bot_sup_eq] using IsQuadraticTower.step (Real.sqrt 2) hsq .refl

/-- Positive witness: the minimal polynomial of `Real.sqrt 2` over `ℚ` has degree dividing
`2 ^ 1`. -/
theorem natDegree_minpoly_sqrt_two_dvd_two_pow :
    (minpoly ℚ (Real.sqrt 2)).natDegree ∣ 2 ^ 1 := by
  have hsq : (Real.sqrt 2) ^ 2 = algebraMap ℚ ℝ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hdvd := finrank_adjoin_simple_dvd_two_of_sq_eq_algebraMap hsq
  rw [adjoin.finrank (isIntegral_of_pow_eq_algebraMap two_pos hsq)] at hdvd
  simpa only [pow_one] using hdvd

end QuadraticTowerDegree

/-! ### 2. Minimal polynomials at `(t, κ) = (1/2, 2)` and irreducibility over `ℚ` -/

section MinPolysAndIrreducibility

open Polynomial

/-- Integral defining polynomial of `V₁(1/2, 2)` over `ℚ`. -/
noncomputable def endpointMinPolyHalfTwoInt : ℤ[X] :=
  98875 * X ^ 6 - 73824030 * X ^ 5 + 345341355 * X ^ 4 - 642400008 * X ^ 3 +
    592968512 * X ^ 2 - 271538688 * X + 49352704

/-- Definitional unfolding of `endpointMinPolyHalfTwoInt`. -/
lemma endpointMinPolyHalfTwoInt_def : endpointMinPolyHalfTwoInt =
    98875 * X ^ 6 - 73824030 * X ^ 5 + 345341355 * X ^ 4 - 642400008 * X ^ 3 +
      592968512 * X ^ 2 - 271538688 * X + 49352704 := rfl

private lemma endpointMinPolyHalfTwoInt_eq_C : endpointMinPolyHalfTwoInt =
    C 98875 * X ^ 6 - C 73824030 * X ^ 5 + C 345341355 * X ^ 4 - C 642400008 * X ^ 3 +
      C 592968512 * X ^ 2 - C 271538688 * X + C 49352704 := by
  rw [endpointMinPolyHalfTwoInt_def]; simp only [map_ofNat]

/-- Minimal polynomial (up to leading coefficient) of `V₁(1/2, 2)` in `ℚ[X]`. -/
noncomputable def endpointMinPolyHalfTwo : ℚ[X] :=
  endpointMinPolyHalfTwoInt.map (Int.castRingHom ℚ)

/-- Definitional unfolding of `endpointMinPolyHalfTwo`. -/
lemma endpointMinPolyHalfTwo_def :
    endpointMinPolyHalfTwo = endpointMinPolyHalfTwoInt.map (Int.castRingHom ℚ) := rfl

/-- Integral defining polynomial of the negative-atom coordinate `c` in System `(S)` at
`(t, κ) = (1/2, 2)`. -/
noncomputable def minCHalfTwoInt : ℤ[X] :=
  8 * X ^ 6 + 40 * X ^ 5 - 121 * X ^ 4 - 151 * X ^ 3 + 300 * X ^ 2 + 88 * X - 49

/-- Definitional unfolding of `minCHalfTwoInt`. -/
lemma minCHalfTwoInt_def : minCHalfTwoInt =
    8 * X ^ 6 + 40 * X ^ 5 - 121 * X ^ 4 - 151 * X ^ 3 + 300 * X ^ 2 + 88 * X - 49 := rfl

private lemma minCHalfTwoInt_eq_C : minCHalfTwoInt = C 8 * X ^ 6 + C 40 * X ^ 5 - C 121 * X ^ 4 -
    C 151 * X ^ 3 + C 300 * X ^ 2 + C 88 * X - C 49 := by
  rw [minCHalfTwoInt_def]; simp only [map_ofNat]

/-- Minimal polynomial (up to leading coefficient) of `c` in `ℚ[X]`. -/
noncomputable def minCHalfTwo : ℚ[X] := minCHalfTwoInt.map (Int.castRingHom ℚ)

/-- Definitional unfolding of `minCHalfTwo`. -/
lemma minCHalfTwo_def : minCHalfTwo = minCHalfTwoInt.map (Int.castRingHom ℚ) := rfl

@[simp] lemma natDegree_endpointMinPolyHalfTwoInt : endpointMinPolyHalfTwoInt.natDegree = 6 := by
  rw [endpointMinPolyHalfTwoInt_def]; compute_degree!

@[simp] lemma natDegree_endpointMinPolyHalfTwo : endpointMinPolyHalfTwo.natDegree = 6 := by
  rw [endpointMinPolyHalfTwo_def, natDegree_map_eq_of_injective Int.cast_injective,
    natDegree_endpointMinPolyHalfTwoInt]

@[simp] lemma endpointMinPolyHalfTwo_ne_zero : endpointMinPolyHalfTwo ≠ 0 := fun h0 ↦ by
  have h := natDegree_endpointMinPolyHalfTwo; rw [h0, natDegree_zero] at h; omega

@[simp] lemma natDegree_minCHalfTwoInt : minCHalfTwoInt.natDegree = 6 := by
  rw [minCHalfTwoInt_def]; compute_degree!

@[simp] lemma natDegree_minCHalfTwo : minCHalfTwo.natDegree = 6 := by
  rw [minCHalfTwo_def, natDegree_map_eq_of_injective Int.cast_injective,
    natDegree_minCHalfTwoInt]

@[simp] lemma minCHalfTwo_ne_zero : minCHalfTwo ≠ 0 := fun h0 ↦ by
  have h := natDegree_minCHalfTwo; rw [h0, natDegree_zero] at h; omega

/-! #### Unified computable polynomial list engine (used over `ZMod 3` and `ℤ`) -/

private noncomputable def evalHigh {R : Type*} [CommRing R] : List R → R[X]
  | [] => 0
  | a :: rest => C a * X ^ rest.length + evalHigh rest

private lemma degree_evalHigh_lt {R : Type*} [CommRing R] (l : List R) :
    (evalHigh l).degree < (l.length : WithBot ℕ) := by
  induction l with | nil => simp [evalHigh] | cons a rest ih =>
    simp only [evalHigh, List.length_cons]
    exact (degree_add_le _ _).trans_lt (max_lt
      ((degree_C_mul_X_pow_le rest.length a).trans_lt (by norm_cast; omega))
      (ih.trans (by norm_cast; omega)))

private lemma evalHigh_eq_zero_of_all_zero {R : Type*} [CommRing R] [BEq R] [LawfulBEq R]
    (l : List R) (h : l.all (· == 0) = true) : evalHigh l = 0 := by
  induction l with | nil => simp [evalHigh] | cons a rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [evalHigh, h.1, map_zero, zero_mul, zero_add, ih h.2]

private lemma evalHigh_eq_zero_iff {R : Type*} [CommRing R] [BEq R] [LawfulBEq R]
    (l : List R) : evalHigh l = 0 ↔ l.all (· == 0) = true := by
  refine ⟨fun h ↦ ?_, evalHigh_eq_zero_of_all_zero l⟩
  induction l with | nil => simp | cons a rest ih =>
    simp only [evalHigh] at h
    have ha : a = 0 := by
      by_contra hne
      have hlt : (evalHigh rest).degree < (C a * X ^ rest.length).degree := by
        rw [degree_C_mul_X_pow rest.length hne]; exact degree_evalHigh_lt rest
      have hdeg : (C a * X ^ rest.length + evalHigh rest).degree = (rest.length : WithBot ℕ) := by
        rw [degree_add_eq_left_of_degree_lt hlt, degree_C_mul_X_pow rest.length hne]
      rw [h, degree_zero] at hdeg; exact absurd hdeg (by simp)
    subst ha; simp only [map_zero, zero_mul, zero_add] at h; simp [ih h]

private def subMulScaled {R : Type*} [Ring R] (lc a : R) : List R → List R → List R
  | [], ys => ys.map (lc * ·) | _ :: _, [] => []
  | t :: ts, y :: ys => (lc * y - a * t) :: subMulScaled lc a ts ys

private lemma length_subMulScaled {R : Type*} [Ring R] (lc a : R) (ts ys : List R)
    (hle : ts.length ≤ ys.length) : (subMulScaled lc a ts ys).length = ys.length := by
  induction ts generalizing ys with | nil => simp [subMulScaled] | cons t ts ih => cases ys with
    | nil => simp at hle | cons y ys =>
      simp only [subMulScaled, List.length_cons]
      exact congrArg Nat.succ (ih ys (Nat.le_of_succ_le_succ hle))

private lemma evalHigh_map_mul {R : Type*} [CommRing R] (lc : R) (ys : List R) :
    evalHigh (ys.map (lc * ·)) = C lc * evalHigh ys := by
  induction ys with | nil => simp [evalHigh] | cons y ys ih =>
    simp only [List.map_cons, evalHigh, List.length_map, ih, map_mul]; ring

private lemma evalHigh_subMulScaled {R : Type*} [CommRing R] (lc a : R) (ts ys : List R)
    (hle : ts.length ≤ ys.length) :
    evalHigh (subMulScaled lc a ts ys) =
      C lc * evalHigh ys - C a * X ^ (ys.length - ts.length) * evalHigh ts := by
  induction ts generalizing ys with
  | nil => simp only [subMulScaled, evalHigh_map_mul, evalHigh]; rw [mul_zero, sub_zero]
  | cons t ts ih => cases ys with | nil => simp at hle | cons y ys =>
      have hle' := Nat.le_of_succ_le_succ hle
      simp only [subMulScaled, evalHigh, List.length_cons, length_subMulScaled lc a ts ys hle',
        ih ys hle', Nat.succ_sub_succ_eq_sub, map_sub, map_mul]
      have hsplit : (X : R[X]) ^ ys.length = X ^ (ys.length - ts.length) * X ^ ts.length := by
        rw [← pow_add, Nat.sub_add_cancel hle']
      rw [hsplit]; ring

private def pseudoRemStep {R : Type*} [Ring R] (lc : R) (tail : List R) : List R → List R
  | [] => []
  | a :: rest => if rest.length < tail.length then a :: rest else subMulScaled lc a tail rest

private def pseudoRemFuel {R : Type*} [Ring R] (lc : R) (tail : List R) : ℕ → List R → List R
  | 0, xs => xs | fuel + 1, xs => pseudoRemFuel lc tail fuel (pseudoRemStep lc tail xs)

private lemma length_pseudoRemFuel_le {R : Type*} [Ring R] (lc : R) (tail : List R) (fuel : ℕ) :
    ∀ xs : List R, xs.length ≤ tail.length + fuel →
      (pseudoRemFuel lc tail fuel xs).length ≤ tail.length := by
  induction fuel with | zero => intro xs hle; exact hle | succ fuel ih =>
    intro xs hle; cases xs with
    | nil => simp only [pseudoRemFuel, pseudoRemStep]; exact ih [] (by simp)
    | cons a rest =>
      simp only [pseudoRemFuel, pseudoRemStep]; split_ifs with hlt
      · exact ih (a :: rest) (by simp only [List.length_cons]; omega)
      · refine ih (subMulScaled lc a tail rest) ?_
        rw [length_subMulScaled lc a tail rest (Nat.not_lt.mp hlt)]
        simp only [List.length_cons] at hle; omega

private lemma evalHigh_pseudoRemStep_decomp {R : Type*} [CommRing R] (lc : R) (tail : List R)
    (a : R) (rest : List R) (hle : tail.length ≤ rest.length) :
    C lc * evalHigh (a :: rest) =
      C a * X ^ (rest.length - tail.length) * (C lc * X ^ tail.length + evalHigh tail) +
        evalHigh (subMulScaled lc a tail rest) := by
  simp only [evalHigh, evalHigh_subMulScaled lc a tail rest hle]
  have hsplit : (X : R[X]) ^ rest.length = X ^ (rest.length - tail.length) * X ^ tail.length := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hsplit]; ring

private lemma dvd_evalHigh_iff_pseudoRemFuel {R : Type*} [Field R] [BEq R] [LawfulBEq R]
    (t xs : List R) (ht : 0 < t.length) :
    (X ^ t.length + evalHigh t) ∣ evalHigh xs ↔
      (pseudoRemFuel 1 t xs.length xs).all (· == 0) = true := by
  have hdeg_g : (X ^ t.length + evalHigh t).degree = (t.length : WithBot ℕ) := by
    rw [degree_add_eq_left_of_degree_lt (by simpa using degree_evalHigh_lt t)]; simp
  have hstep : ∀ ys : List R, (X ^ t.length + evalHigh t) ∣ evalHigh (pseudoRemStep 1 t ys) ↔
      (X ^ t.length + evalHigh t) ∣ evalHigh ys := fun ys ↦ by
    cases ys with | nil => rfl | cons a rest =>
      simp only [pseudoRemStep]; split_ifs with hlt
      · rfl
      · have hid := evalHigh_pseudoRemStep_decomp (1 : R) t a rest (Nat.not_lt.mp hlt)
        simp only [map_one, one_mul] at hid; rw [hid, dvd_add_right (dvd_mul_left _ _)]
  have hdvd_fuel : ∀ (fuel : ℕ) (ys : List R),
      (X ^ t.length + evalHigh t) ∣ evalHigh (pseudoRemFuel 1 t fuel ys) ↔
        (X ^ t.length + evalHigh t) ∣ evalHigh ys := fun fuel ↦ by
    induction fuel with | zero => intro _; rfl | succ fuel ih =>
      intro ys; rw [pseudoRemFuel, ih, hstep]
  rw [← hdvd_fuel xs.length xs, ← evalHigh_eq_zero_iff]
  refine ⟨fun hdvd ↦ ?_, fun h0 ↦ h0 ▸ dvd_zero _⟩; by_contra hne
  have hdeg_le := (degree_le_of_dvd hdvd hne).trans_lt (degree_evalHigh_lt _)
  have hlen_le := length_pseudoRemFuel_le (1 : R) t xs.length xs (by omega)
  rw [hdeg_g] at hdeg_le; norm_cast at hdeg_le; omega

private def allTailsZMod3 : List (List (ZMod 3)) :=
  let elems : List (ZMod 3) := [0, 1, 2]
  (elems.map fun a ↦ [a]) ++ (elems.flatMap fun a ↦ elems.map fun b ↦ [a, b]) ++
    (elems.flatMap fun a ↦ elems.flatMap fun b ↦ elems.map fun c ↦ [a, b, c])

private lemma mem_elems_zmod3 (x : ZMod 3) : x ∈ ([0, 1, 2] : List (ZMod 3)) := by
  have hx : x = 0 ∨ x = 1 ∨ x = 2 := by
    fin_cases x <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
  rcases hx with rfl | rfl | rfl <;> simp

private lemma exists_tail_of_monic_deg_one_to_three {g : (ZMod 3)[X]} (hg : g.Monic)
    (h1 : 1 ≤ g.natDegree) (h3 : g.natDegree ≤ 3) :
    ∃ t ∈ allTailsZMod3, 0 < t.length ∧ g = X ^ t.length + evalHigh t := by
  have hmem := mem_elems_zmod3
  interval_cases hd : g.natDegree
  · refine ⟨[g.coeff 0], ?_, by simp, ?_⟩
    · simp only [allTailsZMod3, List.mem_append, List.mem_map]; left; left; exact ⟨_, hmem _, rfl⟩
    · conv_lhs => rw [hg.eq_X_add_C hd]
      simp only [evalHigh, List.length_cons, List.length_nil, Nat.zero_add, pow_one, pow_zero,
        mul_one, add_zero]
  · refine ⟨[g.coeff 1, g.coeff 0], ?_, by simp, ?_⟩
    · simp only [allTailsZMod3, List.mem_append, List.mem_flatMap, List.mem_map]
      left; right; exact ⟨_, hmem _, _, hmem _, rfl⟩
    · have hsum := g.as_sum_range_C_mul_X_pow
      rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
      rw [show g.coeff 2 = 1 by simpa [hd] using hg.coeff_natDegree, C_1, one_mul] at hsum
      simp only [evalHigh, List.length_cons, List.length_nil, Nat.zero_add, pow_zero, pow_one,
        mul_one, add_zero]
      conv_lhs => rw [hsum]
      ring
  · refine ⟨[g.coeff 2, g.coeff 1, g.coeff 0], ?_, by simp, ?_⟩
    · simp only [allTailsZMod3, List.mem_append, List.mem_flatMap, List.mem_map]
      right; exact ⟨_, hmem _, _, hmem _, _, hmem _, rfl⟩
    · have hsum := g.as_sum_range_C_mul_X_pow
      rw [hd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at hsum
      rw [show g.coeff 3 = 1 by simpa [hd] using hg.coeff_natDegree, C_1, one_mul] at hsum
      simp only [evalHigh, List.length_cons, List.length_nil, Nat.zero_add, pow_zero, pow_one,
        mul_one, add_zero]
      conv_lhs => rw [hsum]
      ring

private lemma irreducible_of_evalHigh_deg_six {f : List (ZMod 3)}
    (hdeg : (evalHigh f).natDegree = 6)
    (htest : (allTailsZMod3.all fun t ↦ !(pseudoRemFuel 1 t f.length f).all (· == 0)) = true) :
    Irreducible (evalHigh f) := by
  have hf0 : evalHigh f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hf0 (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hf0 (by rw [hab, h, mul_zero])
  have hsum : a.natDegree + b.natDegree = 6 := by rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
  by_contra hnot; rw [not_or] at hnot
  have isUnit_of_deg0 : ∀ {q : (ZMod 3)[X]}, q ≠ 0 → q.natDegree = 0 → IsUnit q := fun hq0 hqd ↦ by
    rw [eq_C_of_natDegree_eq_zero hqd]
    exact isUnit_C.mpr (Ne.isUnit fun hc ↦ hq0 (by rw [eq_C_of_natDegree_eq_zero hqd, hc, C_0]))
  have ha_pos : 1 ≤ a.natDegree := Nat.pos_of_ne_zero fun h ↦ hnot.1 (isUnit_of_deg0 ha0 h)
  have hb_pos : 1 ≤ b.natDegree := Nat.pos_of_ne_zero fun h ↦ hnot.2 (isUnit_of_deg0 hb0 h)
  have hex : ∃ q : (ZMod 3)[X], q ∣ evalHigh f ∧ 1 ≤ q.natDegree ∧ q.natDegree ≤ 3 ∧ q ≠ 0 := by
    rcases show a.natDegree ≤ 3 ∨ b.natDegree ≤ 3 by omega with ha3 | hb3
    · exact ⟨a, ⟨b, hab⟩, ha_pos, ha3, ha0⟩
    · exact ⟨b, ⟨a, by rw [hab, mul_comm]⟩, hb_pos, hb3, hb0⟩
  rcases hex with ⟨q, hqdvd, hq1, hq3, hq0⟩
  let g : (ZMod 3)[X] := C q.leadingCoeff⁻¹ * q
  have hg_monic : g.Monic := by dsimp [g]; rw [mul_comm]; exact monic_mul_leadingCoeff_inv hq0
  have hg_deg : g.natDegree = q.natDegree := by
    dsimp [g]; rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hq0))]
  have hg_dvd : g ∣ evalHigh f := by
    refine dvd_trans ⟨C q.leadingCoeff, ?_⟩ hqdvd; dsimp [g]
    rw [mul_right_comm, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hq0), C_1, one_mul]
  obtain ⟨t, ht_mem, ht_pos, hgt⟩ :=
    exists_tail_of_monic_deg_one_to_three hg_monic (hg_deg ▸ hq1) (hg_deg ▸ hq3)
  rw [hgt] at hg_dvd
  have htest_t := (List.all_eq_true.mp htest) t ht_mem; simp only [Bool.not_eq_true'] at htest_t
  exact ((dvd_evalHigh_iff_pseudoRemFuel t f ht_pos).not.mpr (by simp [htest_t])) hg_dvd

private lemma irreducible_of_isPrimitive_of_irreducible_map_zmod3 {p : ℤ[X]}
    (hp_prim : p.IsPrimitive) (hlc : (p.leadingCoeff : ZMod 3) ≠ 0)
    (hirr : Irreducible (p.map (Int.castRingHom (ZMod 3)))) : Irreducible p := by
  let φ := Int.castRingHom (ZMod 3)
  have hp0 : p ≠ 0 := fun h0 ↦ hirr.ne_zero (by rw [h0, Polynomial.map_zero])
  have hdeg_map : (p.map φ).natDegree = p.natDegree :=
    natDegree_eq_of_degree_eq (degree_map_eq_of_leadingCoeff_ne_zero φ hlc)
  have hp_nu : ¬ IsUnit p := fun hu ↦ by
    have h0 := natDegree_eq_zero_of_isUnit hu
    have hpos := hirr.natDegree_pos; rw [hdeg_map, h0] at hpos; exact Nat.lt_irrefl 0 hpos
  refine ⟨hp_nu, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hp0 (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hp0 (by rw [hab, h, mul_zero])
  have hmap : p.map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
  have hsum : a.natDegree + b.natDegree = (a.map φ).natDegree + (b.map φ).natDegree := by
    rw [← natDegree_mul ha0 hb0, ← hab, ← hdeg_map, hmap,
      natDegree_mul (left_ne_zero_of_mul (hmap ▸ hirr.ne_zero))
        (right_ne_zero_of_mul (hmap ▸ hirr.ne_zero))]
  have ha_le : (a.map φ).natDegree ≤ a.natDegree := natDegree_map_le
  have hb_le : (b.map φ).natDegree ≤ b.natDegree := natDegree_map_le
  rcases hirr.isUnit_or_isUnit hmap with hua | hub
  · left; have hdeg_a : a.natDegree = 0 := by have := natDegree_eq_zero_of_isUnit hua; omega
    rw [eq_C_of_natDegree_eq_zero hdeg_a]
    exact isUnit_C.mpr (isPrimitive_iff_isUnit_of_C_dvd.mp hp_prim (a.coeff 0)
      ⟨b, by rwa [← eq_C_of_natDegree_eq_zero hdeg_a]⟩)
  · right; have hdeg_b : b.natDegree = 0 := by have := natDegree_eq_zero_of_isUnit hub; omega
    rw [eq_C_of_natDegree_eq_zero hdeg_b]
    exact isUnit_C.mpr (isPrimitive_iff_isUnit_of_C_dvd.mp hp_prim (b.coeff 0)
      ⟨a, by rw [← eq_C_of_natDegree_eq_zero hdeg_b, hab, mul_comm]⟩)

private lemma isPrimitive_of_coeff_linear_comb {p : ℤ[X]} {i j : ℕ} {a b : ℤ}
    (h : a * p.coeff i + b * p.coeff j = 1) : p.IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]; intro r hr; rw [C_dvd_iff_dvd_coeff] at hr
  exact isUnit_of_dvd_one (h ▸ dvd_add (dvd_mul_of_dvd_right (hr i) a)
    (dvd_mul_of_dvd_right (hr j) b))

private lemma zmod3_ofNat_eq_C (n : ℕ) [n.AtLeastTwo] (r : ZMod 3)
    (h : (OfNat.ofNat n : ZMod 3) = r) : (OfNat.ofNat n : (ZMod 3)[X]) = C r := by
  rw [← map_ofNat C n, h]

private lemma irreducible_of_zmod3_cert {p : ℤ[X]} (hprim : p.IsPrimitive) (f : List (ZMod 3))
    (hmap : p.map (Int.castRingHom (ZMod 3)) = evalHigh f) (hdeg : (evalHigh f).natDegree = 6)
    (htest : (allTailsZMod3.all fun t ↦ !(pseudoRemFuel 1 t f.length f).all (· == 0)) = true)
    (hlc : (p.leadingCoeff : ZMod 3) ≠ 0) : Irreducible p :=
  irreducible_of_isPrimitive_of_irreducible_map_zmod3 hprim hlc
    (hmap ▸ irreducible_of_evalHigh_deg_six hdeg htest)

/-- `endpointMinPolyHalfTwo` is irreducible over `ℚ` (certified via reduction modulo `3` and
Gauss's lemma). -/
theorem irreducible_endpointMinPolyHalfTwo : Irreducible endpointMinPolyHalfTwo := by
  have hprim : endpointMinPolyHalfTwoInt.IsPrimitive := by
    refine isPrimitive_of_coeff_linear_comb (i := 6) (j := 2) (a := -224581389) (b := 37448) ?_
    rw [endpointMinPolyHalfTwoInt_eq_C]
    simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; norm_num
  rw [endpointMinPolyHalfTwo_def, ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  refine irreducible_of_zmod3_cert hprim [1, 0, 0, 0, 2, 0, 1] ?_ ?_ (by decide) ?_
  · rw [endpointMinPolyHalfTwoInt_def]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, evalHigh, List.length_cons, List.length_nil]
    rw [zmod3_ofNat_eq_C 98875 1 (by decide), zmod3_ofNat_eq_C 73824030 0 (by decide),
      zmod3_ofNat_eq_C 345341355 0 (by decide), zmod3_ofNat_eq_C 642400008 0 (by decide),
      zmod3_ofNat_eq_C 592968512 2 (by decide), zmod3_ofNat_eq_C 271538688 0 (by decide),
      zmod3_ofNat_eq_C 49352704 1 (by decide)]
    simp only [map_zero, map_one, zero_mul, one_mul]; ring
  · simp only [evalHigh, List.length_cons, List.length_nil]; compute_degree!
  · have hlc : endpointMinPolyHalfTwoInt.leadingCoeff = 98875 := by
      rw [leadingCoeff, natDegree_endpointMinPolyHalfTwoInt, endpointMinPolyHalfTwoInt_eq_C]
      simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; norm_num
    rw [hlc]; decide

/-- `minCHalfTwo` is irreducible over `ℚ` (certified via reduction modulo `3` and Gauss's lemma). -/
theorem irreducible_minCHalfTwo : Irreducible minCHalfTwo := by
  have hprim : minCHalfTwoInt.IsPrimitive := by
    refine isPrimitive_of_coeff_linear_comb (i := 6) (j := 0) (a := -6) (b := -1) ?_
    rw [minCHalfTwoInt_eq_C]
    simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; norm_num
  rw [minCHalfTwo_def, ← IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  refine irreducible_of_zmod3_cert hprim [2, 1, 2, 2, 0, 1, 2] ?_ ?_ (by decide) ?_
  · rw [minCHalfTwoInt_def]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat, evalHigh, List.length_cons, List.length_nil]
    rw [zmod3_ofNat_eq_C 8 2 (by decide), zmod3_ofNat_eq_C 40 1 (by decide),
      zmod3_ofNat_eq_C 121 1 (by decide), zmod3_ofNat_eq_C 151 1 (by decide),
      zmod3_ofNat_eq_C 300 0 (by decide), zmod3_ofNat_eq_C 88 1 (by decide),
      zmod3_ofNat_eq_C 49 1 (by decide)]
    have hneg1 : -(C 1 : (ZMod 3)[X]) = C 2 := by rw [← map_neg]; congr 1
    simp only [map_zero, zero_mul]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    simp only [← neg_mul, hneg1]; rw [map_one]; ring
  · simp only [evalHigh, List.length_cons, List.length_nil]; compute_degree!
  · have hlc : minCHalfTwoInt.leadingCoeff = 8 := by
      rw [leadingCoeff, natDegree_minCHalfTwoInt, minCHalfTwoInt_eq_C]
      simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; norm_num
    rw [hlc]; decide

end MinPolysAndIrreducibility

/-! ### 3. Algebraic elimination for System `(S)` at `(t, κ) = (1/2, 2)` -/

section SystemSElimination

open Polynomial IntermediateField

private noncomputable def evalLowZ : List ℤ → ℤ[X]
  | [] => 0 | a :: rest => C a + X * evalLowZ rest

private def addLowZ : List ℤ → List ℤ → List ℤ
  | [], ys => ys | xs, [] => xs | x :: xs, y :: ys => (x + y) :: addLowZ xs ys

private def scaleLowZ (c : ℤ) : List ℤ → List ℤ
  | [] => [] | x :: xs => (c * x) :: scaleLowZ c xs

private def subLowZ (xs ys : List ℤ) : List ℤ := addLowZ xs (scaleLowZ (-1) ys)

private def mulLowZ : List ℤ → List ℤ → List ℤ
  | [], _ => [] | x :: xs, ys => addLowZ (scaleLowZ x ys) (0 :: mulLowZ xs ys)

private def powLowZ (p : List ℤ) : ℕ → List ℤ
  | 0 => [1] | n + 1 => mulLowZ (powLowZ p n) p

private lemma evalLowZ_addLowZ (xs ys : List ℤ) :
    evalLowZ (addLowZ xs ys) = evalLowZ xs + evalLowZ ys := by
  induction xs generalizing ys with | nil => simp [addLowZ, evalLowZ] | cons x xs ih =>
    cases ys with | nil => simp [addLowZ, evalLowZ] | cons y ys =>
      simp only [addLowZ, evalLowZ, ih ys, map_add]; ring

private lemma evalLowZ_scaleLowZ (c : ℤ) (xs : List ℤ) :
    evalLowZ (scaleLowZ c xs) = C c * evalLowZ xs := by
  induction xs with | nil => simp [scaleLowZ, evalLowZ] | cons x xs ih =>
    simp only [scaleLowZ, evalLowZ, ih, map_mul]; ring

private lemma evalLowZ_subLowZ (xs ys : List ℤ) :
    evalLowZ (subLowZ xs ys) = evalLowZ xs - evalLowZ ys := by
  simp only [subLowZ, evalLowZ_addLowZ, evalLowZ_scaleLowZ, map_neg, map_one]; ring

private lemma evalLowZ_mulLowZ (xs ys : List ℤ) :
    evalLowZ (mulLowZ xs ys) = evalLowZ xs * evalLowZ ys := by
  induction xs generalizing ys with | nil => simp [mulLowZ, evalLowZ] | cons x xs ih =>
    simp only [mulLowZ, evalLowZ_addLowZ, evalLowZ_scaleLowZ, evalLowZ, ih ys, map_zero, zero_add]
    ring

private lemma evalLowZ_powLowZ (p : List ℤ) (n : ℕ) :
    evalLowZ (powLowZ p n) = (evalLowZ p) ^ n := by
  induction n with | zero => simp [powLowZ, evalLowZ] | succ n ih =>
    simp only [powLowZ, evalLowZ_mulLowZ, ih, pow_succ]

private lemma evalLowZ_eq_of_subLowZ_all_zero {xs ys : List ℤ}
    (h : (subLowZ xs ys).all (· == 0) = true) : evalLowZ xs = evalLowZ ys := by
  have h0 : ∀ zs : List ℤ, zs.all (· == 0) = true → evalLowZ zs = 0 := fun zs ↦ by
    induction zs with | nil => intro _; simp [evalLowZ] | cons z zs ih =>
      intro hz; simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hz
      simp only [evalLowZ, hz.1, map_zero, ih hz.2, mul_zero, add_zero]
  have hs := h0 _ h; rw [evalLowZ_subLowZ, sub_eq_zero] at hs; exact hs

private lemma evalHigh_append_singleton {R : Type*} [CommRing R] (xs : List R) (a : R) :
    evalHigh (xs ++ [a]) = X * evalHigh xs + C a := by
  induction xs with | nil => simp [evalHigh] | cons x xs ih =>
    simp only [List.cons_append, evalHigh, List.length_append, List.length_cons, List.length_nil,
      ih]; ring

private lemma evalHigh_reverse_eq_evalLowZ (xs : List ℤ) : evalHigh xs.reverse = evalLowZ xs := by
  induction xs with | nil => simp [evalHigh, evalLowZ] | cons x xs ih =>
    simp only [List.reverse_cons, evalHigh_append_singleton, ih, evalLowZ]; ring

private lemma aeval_evalHigh_eq_zero_of_pseudoRemFuel {c : ℝ} (lc : ℤ) (hlc : (lc : ℝ) ≠ 0)
    (tail : List ℤ) (hmod : aeval c (C lc * X ^ tail.length + evalHigh tail) = 0)
    (fuel : ℕ) (xs : List ℤ) (hrem : (pseudoRemFuel lc tail fuel xs).all (· == 0) = true) :
    aeval c (evalHigh xs) = 0 := by
  have hstep : ∀ ys : List ℤ,
      aeval c (evalHigh (pseudoRemStep lc tail ys)) = 0 → aeval c (evalHigh ys) = 0 := by
    intro ys hys; cases ys with | nil => simp [evalHigh] | cons a rest =>
      simp only [pseudoRemStep] at hys; split_ifs at hys with hlt
      · exact hys
      · have hid := evalHigh_pseudoRemStep_decomp lc tail a rest (Nat.not_lt.mp hlt)
        have hmod' := hmod
        simp only [map_add, map_mul, map_pow, aeval_C, aeval_X] at hmod'
        simp only [eq_intCast] at hmod'
        have hev := congr_arg (aeval c) hid
        simp only [map_add, map_mul, map_pow, aeval_C, aeval_X] at hev
        simp only [eq_intCast] at hev
        exact (mul_eq_zero.mp (by rw [hev, hmod', hys]; ring :
          (lc : ℝ) * aeval c (evalHigh (a :: rest)) = 0)).resolve_left hlc
  induction fuel generalizing xs with
  | zero => rw [evalHigh_eq_zero_of_all_zero xs hrem, map_zero]
  | succ fuel ih => exact hstep xs (ih _ hrem)

private def bIntList : List ℤ := [-10547, -16722, 31554, 11694, -10096, -1648]
private def VIntList : List ℤ :=
  [20052326616, -73502743024, 16558873448, 30186693088, -7710963712, -1725243136]
private def minCList : List ℤ := [-49, 88, 300, -151, -121, 40, 8]

private lemma minCHalfTwoInt_eq_evalHigh :
    minCHalfTwoInt = C 8 * X ^ ([40, -121, -151, 300, 88, -49] : List ℤ).length +
      evalHigh [40, -121, -151, 300, 88, -49] := by
  rw [minCHalfTwoInt_eq_C]; simp only [evalHigh, List.length_cons, List.length_nil, map_neg]; ring

private lemma minCHalfTwoInt_eq_evalLowZ : minCHalfTwoInt = evalLowZ minCList := by
  rw [minCHalfTwoInt_eq_C]; simp only [minCList, evalLowZ, map_neg]; ring

private def homogEndList : List ℤ :=
  let d : ℤ := 79001125
  let s0 := scaleLowZ (49352704 * d ^ 6) [1]
  let s1 := addLowZ (scaleLowZ (-271538688 * d ^ 5) (powLowZ VIntList 1))
    (scaleLowZ (592968512 * d ^ 4) (powLowZ VIntList 2))
  let s2 := addLowZ (scaleLowZ (-642400008 * d ^ 3) (powLowZ VIntList 3))
    (scaleLowZ (345341355 * d ^ 2) (powLowZ VIntList 4))
  let s3 := addLowZ (scaleLowZ (-73824030 * d) (powLowZ VIntList 5))
    (scaleLowZ 98875 (powLowZ VIntList 6))
  addLowZ s0 (addLowZ s1 (addLowZ s2 s3))

private lemma aeval_ne_zero_of_aeval_minCHalfTwo_eq_zero {c : ℝ}
    (hc : aeval c minCHalfTwo = 0) {p : ℚ[X]} (hp0 : p ≠ 0) (hpdeg : p.natDegree < 6) :
    aeval c p ≠ 0 := by
  intro hp_eval
  have hint : IsIntegral ℚ c := IsAlgebraic.isIntegral ⟨minCHalfTwo, minCHalfTwo_ne_zero, hc⟩
  have hassoc : Associated (minpoly ℚ c) minCHalfTwo :=
    (minpoly.irreducible hint).associated_of_dvd irreducible_minCHalfTwo (minpoly.dvd ℚ c hc)
  have hdeg_min : (minpoly ℚ c).natDegree = 6 := by
    rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc), natDegree_minCHalfTwo]
  have hle := natDegree_le_of_dvd (minpoly.dvd ℚ c hp_eval) hp0
  omega

private lemma aeval_minCHalfTwo_eq_real (c : ℝ) :
    aeval c minCHalfTwo =
      8 * c ^ 6 + 40 * c ^ 5 - 121 * c ^ 4 - 151 * c ^ 3 + 300 * c ^ 2 + 88 * c - 49 := by
  rw [minCHalfTwo_def, show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl,
    aeval_map_algebraMap, minCHalfTwoInt_eq_C]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X]; norm_num

private lemma aeval_endpointMinPolyHalfTwo_eq_real (V : ℝ) :
    aeval V endpointMinPolyHalfTwo =
      98875 * V ^ 6 - 73824030 * V ^ 5 + 345341355 * V ^ 4 - 642400008 * V ^ 3 +
        592968512 * V ^ 2 - 271538688 * V + 49352704 := by
  rw [endpointMinPolyHalfTwo_def, show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl,
    aeval_map_algebraMap, endpointMinPolyHalfTwoInt_eq_C]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X]; norm_num

private lemma aeval_minCHalfTwoInt_eq_zero {c : ℝ} (hminC : aeval c minCHalfTwo = 0) :
    aeval c minCHalfTwoInt = 0 := by
  rw [minCHalfTwo_def, show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl,
    aeval_map_algebraMap] at hminC
  exact hminC

private noncomputable def lcReal (c : ℝ) : ℝ :=
  112 * c ^ 5 - 60 * c ^ 4 - 280 * c ^ 3 - 153 * c ^ 2 + 17 * c + 19

private noncomputable def rcReal (c : ℝ) : ℝ :=
  -80 * c ^ 6 + 80 * c ^ 5 + 182 * c ^ 4 + 10 * c ^ 3 - (53 / 2) * c ^ 2 + (9 / 2) * c + 5 / 2

private lemma lin_elim_identity (b c : ℝ) :
    16 * (c ^ 4 * (1 + b / 2) * (b - 1 / 2) + (1 / 16) * (b * c - 1) * (c + b) +
        b ^ 4 * (1 - c / 2) * (c + 1 / 2) - 2 * (b - 1 / 2) * (c + 1 / 2) * (c + b)) +
      (-8 * b ^ 2 * c ^ 2 + 12 * b ^ 2 * c + 8 * b ^ 2 + 16 * b * c ^ 3 - 16 * b * c ^ 2 -
        28 * b * c - 8 * b - 40 * c ^ 4 + 40 * c ^ 3 + 90 * c ^ 2 + 10 * c - 10) *
        (2 * c ^ 2 - 2 * b * c - (b + 1 / 2) ^ 2) =
      lcReal c * b + rcReal c := by
  dsimp [lcReal, rcReal]; ring

private lemma quad_elim_identity (c : ℝ) :
    4 * rcReal c ^ 2 - (8 * c + 4) * rcReal c * lcReal c + (1 - 8 * c ^ 2) * lcReal c ^ 2 =
      -4 * (2 * c + 1) ^ 4 * (c - 1) * (6 * c - 1) * aeval c minCHalfTwo := by
  rw [aeval_minCHalfTwo_eq_real]; dsimp [lcReal, rcReal]; ring

private lemma cert_qb_val (b c : ℝ) :
    (b ^ 2 - c ^ 2) ^ 2 + 2 * b * (c - b) * (b + c) ^ 2 = (c - b) * (b + c) ^ 3 := by ring

private lemma b_expr_and_cb_ne_zero {b c : ℝ} (hminC : aeval c minCHalfTwo = 0)
    (hlin : lcReal c * b + rcReal c = 0) :
    7990 * b = aeval c (evalLowZ bIntList) ∧ c + b ≠ 0 := by
  have hminC_int := aeval_minCHalfTwoInt_eq_zero hminC
  let LcPoly : ℚ[X] :=
    C 112 * X ^ 5 - C 60 * X ^ 4 - C 280 * X ^ 3 - C 153 * X ^ 2 + C 17 * X + C 19
  have hLc_ne0 : LcPoly ≠ 0 := fun h0 ↦ by
    have h5 := congr_arg (fun p : ℚ[X] ↦ p.coeff 5) h0; simp [LcPoly] at h5
  have hLc_eval_ne0 : lcReal c ≠ 0 := by
    have hev : aeval c LcPoly = lcReal c := by
      dsimp [LcPoly, lcReal]; simp only [map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X]
      norm_num
    rw [← hev]
    exact aeval_ne_zero_of_aeval_minCHalfTwo_eq_zero hminC hLc_ne0
      (by dsimp [LcPoly]; compute_degree!)
  let LcList : List ℤ := [19, 17, -153, -280, -60, 112]
  let twoRcList : List ℤ := [5, 9, -53, 20, 364, 160, -160]
  let QbList : List ℤ := [7364, 32044, 32544, -27248, -46144]
  have hb_id :
      2 * (112 * X ^ 5 - 60 * X ^ 4 - 280 * X ^ 3 - 153 * X ^ 2 + 17 * X + 19) *
          evalLowZ bIntList +
        7990 * (-160 * X ^ 6 + 160 * X ^ 5 + 364 * X ^ 4 + 20 * X ^ 3 - 53 * X ^ 2 + 9 * X + 5) =
        evalLowZ QbList * minCHalfTwoInt := by
    have heq_list := evalLowZ_eq_of_subLowZ_all_zero (by decide :
      (subLowZ (addLowZ (scaleLowZ 2 (mulLowZ LcList bIntList)) (scaleLowZ 7990 twoRcList))
        (mulLowZ QbList minCList)).all (· == 0) = true)
    simp only [evalLowZ_addLowZ, evalLowZ_scaleLowZ, evalLowZ_mulLowZ] at heq_list
    rw [← minCHalfTwoInt_eq_evalLowZ] at heq_list
    simp only [LcList, twoRcList, evalLowZ, map_neg, map_ofNat] at heq_list
    convert heq_list using 1; ring
  have hb_val : 7990 * b = aeval c (evalLowZ bIntList) := by
    have hev := congr_arg (aeval c) hb_id
    simp only [map_add, map_mul, map_sub, map_pow, map_neg, aeval_X, map_ofNat] at hev
    rw [hminC_int, mul_zero] at hev
    have hLc_eq : 112 * c ^ 5 - 60 * c ^ 4 - 280 * c ^ 3 - 153 * c ^ 2 + 17 * c + 19 =
        lcReal c := rfl
    have hRc_eq : -160 * c ^ 6 + 160 * c ^ 5 + 364 * c ^ 4 + 20 * c ^ 3 - 53 * c ^ 2 + 9 * c + 5 =
        2 * rcReal c := by dsimp [rcReal]; ring
    rw [hLc_eq, hRc_eq] at hev
    have hzero : 2 * lcReal c * (7990 * b - aeval c (evalLowZ bIntList)) = 0 := by
      linear_combination (2 * 7990) * hlin - hev
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left
      (mul_ne_zero two_ne_zero hLc_eval_ne0))
  refine ⟨hb_val, fun hcb ↦ ?_⟩
  have hcLR : c * lcReal c - rcReal c = 0 := by linear_combination lcReal c * hcb - hlin
  let remPoly : ℚ[X] := C (-1100) * X ^ 5 + C 2442 * X ^ 4 + C 3461 * X ^ 3 -
    C (14313 / 2) * X ^ 2 - C (4195 / 2) * X + C (2347 / 2)
  have hrem_ne0 : remPoly ≠ 0 := fun h0 ↦ by
    have hc0 := congr_arg (fun p : ℚ[X] ↦ p.coeff 0) h0; dsimp [remPoly] at hc0
    simp only [coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at hc0
    norm_num at hc0
  have hrem_ev : aeval c remPoly = 0 := by
    dsimp [remPoly]; simp only [map_add, map_sub, map_mul, map_pow, aeval_C, aeval_X]; norm_num
    have hminC_real : 8 * c ^ 6 + 40 * c ^ 5 - 121 * c ^ 4 - 151 * c ^ 3 +
        300 * c ^ 2 + 88 * c - 49 = 0 := by rw [← aeval_minCHalfTwo_eq_real]; exact hminC
    dsimp [lcReal, rcReal] at hcLR; linear_combination hcLR - 24 * hminC_real
  exact aeval_ne_zero_of_aeval_minCHalfTwo_eq_zero hminC hrem_ne0
    (Nat.lt_succ_of_le (by dsimp [remPoly]; compute_degree!)) hrem_ev

private lemma endpoint_eval_zero_of_minC_and_b {b c V : ℝ}
    (hminC : aeval c minCHalfTwo = 0) (hb_val : 7990 * b = aeval c (evalLowZ bIntList))
    (hcb_ne0 : c + b ≠ 0) (heqV : V * (c + 1 / 2) * (c + b) = c ^ 2 + (1 / 2 + b) * c - 1)
    (hc_half_ne : 2 * c + 1 ≠ 0) : aeval V endpointMinPolyHalfTwo = 0 := by
  have hminC_int := aeval_minCHalfTwoInt_eq_zero hminC
  let QVList : List ℤ :=
    [4290396955948, 4068713558288, -13395866386336, -5165775239296, 4332829950464, 710800172032]
  have hV_id :
      (2 * X + 1) * (7990 * X + evalLowZ bIntList) * evalLowZ VIntList -
          79001125 * (2 * 7990 * X ^ 2 + (7990 + 2 * evalLowZ bIntList) * X - 2 * 7990) =
        evalLowZ QVList * minCHalfTwoInt := by
    have heq_list := evalLowZ_eq_of_subLowZ_all_zero (by decide :
      (subLowZ (subLowZ (mulLowZ (mulLowZ [1, 2] (addLowZ [0, 7990] bIntList)) VIntList)
        (scaleLowZ 79001125 (addLowZ [-2 * 7990, 0, 2 * 7990]
          (mulLowZ (addLowZ [7990] (scaleLowZ 2 bIntList)) [0, 1]))))
        (mulLowZ QVList minCList)).all (· == 0) = true)
    simp only [evalLowZ_subLowZ, evalLowZ_mulLowZ, evalLowZ_addLowZ, evalLowZ_scaleLowZ] at heq_list
    rw [← minCHalfTwoInt_eq_evalLowZ] at heq_list
    simp only [evalLowZ, map_neg, map_mul, map_one, map_zero, map_ofNat] at heq_list
    convert heq_list using 1; ring
  have hV_val : 79001125 * V = aeval c (evalLowZ VIntList) := by
    have hev := congr_arg (aeval c) hV_id
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat, map_one] at hev
    rw [hminC_int, mul_zero] at hev
    have hden_ne : (2 * c + 1) * (7990 * c + 7990 * b) ≠ 0 := by
      rw [← mul_add]; exact mul_ne_zero hc_half_ne (mul_ne_zero (by norm_num) hcb_ne0)
    have heq_mul : (2 * c + 1) * (7990 * c + 7990 * b) *
        (79001125 * V - aeval c (evalLowZ VIntList)) = 0 := by
      rw [← hb_val] at hev; linear_combination (2 * 7990 * 79001125) * heqV - hev
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq_mul).resolve_left hden_ne)
  have hhom_eval : aeval c (evalHigh homogEndList.reverse) = 0 := by
    refine aeval_evalHigh_eq_zero_of_pseudoRemFuel 8 (by norm_num)
      [40, -121, -151, 300, 88, -49] ?_ homogEndList.reverse.length homogEndList.reverse
      (by decide)
    rw [← minCHalfTwoInt_eq_evalHigh]; exact hminC_int
  rw [evalHigh_reverse_eq_evalLowZ] at hhom_eval
  have hhom_eq : aeval c (evalLowZ homogEndList) =
      ((79001125 : ℝ) ^ 6) * aeval V endpointMinPolyHalfTwo := by
    dsimp [homogEndList]
    simp only [evalLowZ_addLowZ, evalLowZ_scaleLowZ, evalLowZ_powLowZ, map_add, map_mul,
      map_pow, aeval_C]
    have h1_ev : aeval c (evalLowZ [1]) = 1 := by simp [evalLowZ]
    rw [h1_ev, hV_val.symm, aeval_endpointMinPolyHalfTwo_eq_real]; simp only [eq_intCast]
    push_cast; ring
  rw [hhom_eq] at hhom_eval; exact (mul_eq_zero.mp hhom_eval).resolve_left (by norm_num)

/-- Exact algebraic elimination for System `(S)` at `(t, κ) = (1/2, 2)`:
for any `b c V : ℝ` with `1 < c` solving the reduced System `(S)` equations, both `c` is a root
of `minCHalfTwo` and `V` is a root of `endpointMinPolyHalfTwo`. -/
theorem endpointMinPolyHalfTwo_eval_eq_zero_of_systemS_half_two
    {b c V : ℝ} (hc1 : 1 < c)
    (heq1 : 2 * c ^ 2 - 2 * b * c - (b + 1 / 2) ^ 2 = 0)
    (heqV : V * (c + 1 / 2) * (c + b) = c ^ 2 + (1 / 2 + b) * c - 1)
    (heqM4 : c ^ 4 * (1 + b / 2) * (b - 1 / 2) + (1 / 16) * (b * c - 1) * (c + b) +
        b ^ 4 * (1 - c / 2) * (c + 1 / 2) - 2 * (b - 1 / 2) * (c + 1 / 2) * (c + b) = 0) :
    aeval c minCHalfTwo = 0 ∧ aeval V endpointMinPolyHalfTwo = 0 := by
  have hlin : lcReal c * b + rcReal c = 0 := by
    have hid := lin_elim_identity b c
    linear_combination -hid + 16 * heqM4 +
      (-8 * b ^ 2 * c ^ 2 + 12 * b ^ 2 * c + 8 * b ^ 2 + 16 * b * c ^ 3 - 16 * b * c ^ 2 -
        28 * b * c - 8 * b - 40 * c ^ 4 + 40 * c ^ 3 + 90 * c ^ 2 + 10 * c - 10) * heq1
  have hquad_elim : 4 * rcReal c ^ 2 - (8 * c + 4) * rcReal c * lcReal c +
      (1 - 8 * c ^ 2) * lcReal c ^ 2 = 0 := by
    linear_combination (-4 * lcReal c ^ 2) * heq1 +
      (-4 * lcReal c * b + 4 * rcReal c - (8 * c + 4) * lcReal c) * hlin
  have hminC : aeval c minCHalfTwo = 0 := by
    rw [quad_elim_identity] at hquad_elim
    have hpre_ne : -4 * (2 * c + 1) ^ 4 * (c - 1) * (6 * c - 1) ≠ 0 := by
      have : 0 < 2 * c + 1 := by linarith
      have : 0 < c - 1 := by linarith
      have : 0 < 6 * c - 1 := by linarith
      positivity
    exact (mul_eq_zero.mp hquad_elim).resolve_left hpre_ne
  obtain ⟨hb_val, hcb_ne0⟩ := b_expr_and_cb_ne_zero hminC hlin
  exact ⟨hminC, endpoint_eval_zero_of_minC_and_b hminC hb_val hcb_ne0 heqV (by linarith)⟩

/-- Any real root `V` of `endpointMinPolyHalfTwo` has minimal polynomial over `ℚ` of degree `6`. -/
theorem natDegree_minpoly_eq_six_of_endpointMinPolyHalfTwo_eval_zero
    {V : ℝ} (hV : aeval V endpointMinPolyHalfTwo = 0) : (minpoly ℚ V).natDegree = 6 := by
  have hint := IsAlgebraic.isIntegral ⟨endpointMinPolyHalfTwo, endpointMinPolyHalfTwo_ne_zero, hV⟩
  have hassoc := (minpoly.irreducible hint).associated_of_dvd irreducible_endpointMinPolyHalfTwo
    (minpoly.dvd ℚ V hV)
  rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc),
    natDegree_endpointMinPolyHalfTwo]

/-- No real root `V` of `endpointMinPolyHalfTwo` generates a quadratically solvable intermediate
field over `⊥ : IntermediateField ℚ ℝ`. -/
theorem not_isQuadraticallySolvable_of_endpointMinPolyHalfTwo_eval_zero
    {V : ℝ} (hV : aeval V endpointMinPolyHalfTwo = 0) :
    ¬ IsQuadraticallySolvable (⊥ : IntermediateField ℚ ℝ) ℚ⟮V⟯ :=
  not_isQuadraticallySolvable_of_natDegree_minpoly_eq_six
    (natDegree_minpoly_eq_six_of_endpointMinPolyHalfTwo_eval_zero hV)

/-- Full System `(S)` elimination at `(t, κ) = (1/2, 2)`: any solution `(w₀, w₁, w₂, k₂, λ₄, b, c)`
of System `(S)` has `V = w₁ + w₂` annihilated by `endpointMinPolyHalfTwo` and `c` annihilated by
`minCHalfTwo`. -/
theorem endpointMinPolyHalfTwo_eval_eq_zero_of_systemS
    {w₀ w₁ w₂ k₂ lam₄ b c : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hbt : (1 / 2 : ℝ) < b) (hbc : b < c) (hlam : 0 < lam₄)
    (hm0 : w₀ + w₁ + w₂ = 1) (hm1 : -c * w₀ + (1 / 2) * w₁ + b * w₂ = 0)
    (hm2 : c ^ 2 * w₀ + (1 / 2) ^ 2 * w₁ + b ^ 2 * w₂ = 1)
    (hm4 : c ^ 4 * w₀ + (1 / 2) ^ 4 * w₁ + b ^ 4 * w₂ = 2)
    (hqt : lam₄ * (((1 / 2 : ℝ) ^ 2 - c ^ 2) ^ 2 + k₂ * ((1 / 2 : ℝ) + c) ^ 2) = 1)
    (hqb : lam₄ * ((b ^ 2 - c ^ 2) ^ 2 + k₂ * (b + c) ^ 2) = 1)
    (hq'b : lam₄ * (4 * b * (b ^ 2 - c ^ 2) + 2 * k₂ * (b + c)) = 0) :
    aeval c minCHalfTwo = 0 ∧ aeval (w₁ + w₂) endpointMinPolyHalfTwo = 0 := by
  have hc1 : 1 < c := by
    by_contra hc_le; rw [not_lt] at hc_le
    nlinarith only [hw₀, hw₁, hw₂, pow_le_one₀ (n := 4) (by linarith) hc_le,
      pow_le_one₀ (n := 4) (by linarith) (by linarith : b ≤ 1),
      (by norm_num : (1 / 2 : ℝ) ^ 4 ≤ 1), hm0, hm4]
  have hk2 : k₂ = 2 * b * (c - b) := by
    have h2 : 2 * (b + c) * (k₂ - 2 * b * (c - b)) = 0 := by
      linear_combination (mul_eq_zero.mp hq'b).resolve_left hlam.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by linarith))
  have heq1 : 2 * c ^ 2 - 2 * b * c - (b + 1 / 2) ^ 2 = 0 := by
    have hqt_eq := mul_left_cancel₀ hlam.ne' (hqt.trans hqb.symm); rw [hk2] at hqt_eq
    have hzero : -(b - 1 / 2) ^ 2 * (2 * c ^ 2 - 2 * b * c - (b + 1 / 2) ^ 2) = 0 := by
      linear_combination hqt_eq
    exact (mul_eq_zero.mp hzero).resolve_left
      (neg_ne_zero.mpr (pow_ne_zero 2 (sub_ne_zero.mpr hbt.ne')))
  have heqV : (w₁ + w₂) * (c + 1 / 2) * (c + b) = c ^ 2 + (1 / 2 + b) * c - 1 := by
    linear_combination ((c + 1 / 2) * (c + b) - 1 / 2 * b) * hm0 + (1 / 2 + b) * hm1 - hm2
  have heqM4 : c ^ 4 * (1 + b / 2) * (b - 1 / 2) + (1 / 16) * (b * c - 1) * (c + b) +
      b ^ 4 * (1 - c / 2) * (c + 1 / 2) - 2 * (b - 1 / 2) * (c + 1 / 2) * (c + b) = 0 := by
    have hw0_eq : (c + 1 / 2) * (c + b) * w₀ = 1 + (1 / 2) * b := by
      linear_combination (1 / 2 * b) * hm0 - (1 / 2 + b) * hm1 + hm2
    have hw1_eq : (c + 1 / 2) * (b - 1 / 2) * w₁ = b * c - 1 := by
      linear_combination (b * c) * hm0 + (b - c) * hm1 - hm2
    have hw2_eq : (b + c) * (b - 1 / 2) * w₂ = 1 - (1 / 2) * c := by
      linear_combination (-(1 / 2) * c) * hm0 + (c - 1 / 2) * hm1 + hm2
    linear_combination (c + 1 / 2) * (c + b) * (b - 1 / 2) * hm4 -
      c ^ 4 * (b - 1 / 2) * hw0_eq - (1 / 16) * (c + b) * hw1_eq - b ^ 4 * (c + 1 / 2) * hw2_eq
  exact endpointMinPolyHalfTwo_eval_eq_zero_of_systemS_half_two hc1 heq1 heqV heqM4

/-- Any solution of System `(S)` at `(t, κ) = (1/2, 2)` yields a value `V = w₁ + w₂` lying outside
every quadratically solvable extension of `ℚ` inside `ℝ`. -/
theorem not_isQuadraticallySolvable_of_systemS
    {w₀ w₁ w₂ k₂ lam₄ b c : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hbt : (1 / 2 : ℝ) < b) (hbc : b < c) (hlam : 0 < lam₄)
    (hm0 : w₀ + w₁ + w₂ = 1) (hm1 : -c * w₀ + (1 / 2) * w₁ + b * w₂ = 0)
    (hm2 : c ^ 2 * w₀ + (1 / 2) ^ 2 * w₁ + b ^ 2 * w₂ = 1)
    (hm4 : c ^ 4 * w₀ + (1 / 2) ^ 4 * w₁ + b ^ 4 * w₂ = 2)
    (hqt : lam₄ * (((1 / 2 : ℝ) ^ 2 - c ^ 2) ^ 2 + k₂ * ((1 / 2 : ℝ) + c) ^ 2) = 1)
    (hqb : lam₄ * ((b ^ 2 - c ^ 2) ^ 2 + k₂ * (b + c) ^ 2) = 1)
    (hq'b : lam₄ * (4 * b * (b ^ 2 - c ^ 2) + 2 * k₂ * (b + c)) = 0) :
    ¬ IsQuadraticallySolvable (⊥ : IntermediateField ℚ ℝ) ℚ⟮w₁ + w₂⟯ :=
  not_isQuadraticallySolvable_of_endpointMinPolyHalfTwo_eval_zero
    (endpointMinPolyHalfTwo_eval_eq_zero_of_systemS hw₀ hw₁ hw₂ hbt hbc hlam hm0 hm1 hm2 hm4
      hqt hqb hq'b).2

private lemma heqM4_of_heq1_hlin {b c : ℝ}
    (heq1 : 2 * c ^ 2 - 2 * b * c - (b + 1 / 2) ^ 2 = 0)
    (hlin : lcReal c * b + rcReal c = 0) :
    c ^ 4 * (1 + b / 2) * (b - 1 / 2) + (1 / 16) * (b * c - 1) * (c + b) +
      b ^ 4 * (1 - c / 2) * (c + 1 / 2) - 2 * (b - 1 / 2) * (c + 1 / 2) * (c + b) = 0 := by
  have h16 : 16 * (c ^ 4 * (1 + b / 2) * (b - 1 / 2) + (1 / 16) * (b * c - 1) * (c + b) +
      b ^ 4 * (1 - c / 2) * (c + 1 / 2) - 2 * (b - 1 / 2) * (c + 1 / 2) * (c + b)) = 0 := by
    rw [← lin_elim_identity b c] at hlin
    linear_combination hlin - (-8 * b ^ 2 * c ^ 2 + 12 * b ^ 2 * c + 8 * b ^ 2 +
      16 * b * c ^ 3 - 16 * b * c ^ 2 - 28 * b * c - 8 * b - 40 * c ^ 4 + 40 * c ^ 3 +
      90 * c ^ 2 + 10 * c - 10) * heq1
  linarith only [h16]

private lemma exists_systemS_c_and_b :
    ∃ b c : ℝ, (8 / 5 : ℝ) ≤ c ∧ c ≤ 13 / 8 ∧ (4 / 5 : ℝ) < b ∧ b < 1 ∧
      2 * c ^ 2 - 2 * b * c - (b + 1 / 2) ^ 2 = 0 ∧ lcReal c * b + rcReal c = 0 := by
  let f : ℝ → ℝ := fun x ↦ 8 * x ^ 6 + 40 * x ^ 5 - 121 * x ^ 4 - 151 * x ^ 3 +
    300 * x ^ 2 + 88 * x - 49
  have hmem : (0 : ℝ) ∈ Set.Icc (f (13 / 8)) (f (8 / 5)) :=
    ⟨by dsimp [f]; norm_num, by dsimp [f]; norm_num⟩
  obtain ⟨c, ⟨hc_lo, hc_hi⟩, hfc⟩ := intermediate_value_Icc'
    (by norm_num : (8 / 5 : ℝ) ≤ 13 / 8) (by dsimp [f]; fun_prop : Continuous f).continuousOn hmem
  have hminC : aeval c minCHalfTwo = 0 := by rw [aeval_minCHalfTwo_eq_real]; exact hfc
  have hc2_lo : (8 / 5 : ℝ) ^ 2 ≤ c ^ 2 := by nlinarith only [hc_lo]
  have hc2_hi : c ^ 2 ≤ (13 / 8 : ℝ) ^ 2 := by nlinarith only [hc_lo, hc_hi]
  have hc3_lo : (8 / 5 : ℝ) ^ 3 ≤ c ^ 3 := by nlinarith only [hc_lo, hc2_lo]
  have hc4_lo : (8 / 5 : ℝ) ^ 4 ≤ c ^ 4 := by nlinarith only [hc2_lo]
  have hLc_neg : lcReal c < 0 := by
    have h1 : 112 * c ^ 5 - 280 * c ^ 3 = 56 * c ^ 3 * (2 * c ^ 2 - 5) := by ring
    have h2 : 56 * c ^ 3 * (2 * c ^ 2 - 5) ≤ 56 * (13 / 8) ^ 3 * (2 * (13 / 8) ^ 2 - 5) := by
      have hc3_hi : c ^ 3 ≤ (13 / 8) ^ 3 := by nlinarith only [hc_lo, hc_hi, hc2_hi]
      nlinarith only [hc_lo, hc2_lo, hc2_hi, hc3_lo, hc3_hi]
    dsimp [lcReal]; nlinarith only [hc_hi, hc2_lo, hc4_lo, h1, h2]
  have hRc_pos : 0 < rcReal c := by
    have h1 : -80 * c ^ 6 + 80 * c ^ 5 + 182 * c ^ 4 =
        c ^ 4 * (-80 * c ^ 2 + 80 * c + 182) := by ring
    have h2 : 0 < -80 * c ^ 2 + 80 * c + 182 := by nlinarith only [hc_lo, hc2_hi]
    have h3 : (8 / 5 : ℝ) ^ 4 * (80 * (8 / 5 : ℝ) + 182 - 80 * (13 / 8) ^ 2) ≤
        c ^ 4 * (-80 * c ^ 2 + 80 * c + 182) := by nlinarith only [hc_lo, hc2_hi, hc4_lo, h2]
    dsimp [rcReal]; nlinarith only [hc_lo, hc2_hi, hc3_lo, h1, h3]
  let b := -rcReal c / lcReal c
  have hb_pos : 0 < b := div_pos_of_neg_of_neg (by linarith only [hRc_pos]) hLc_neg
  have hlin : lcReal c * b + rcReal c = 0 := by dsimp [b]; field_simp [hLc_neg.ne]; ring
  have hquad_zero : 4 * rcReal c ^ 2 - (8 * c + 4) * rcReal c * lcReal c +
      (1 - 8 * c ^ 2) * lcReal c ^ 2 = 0 := by rw [quad_elim_identity, hminC, mul_zero]
  have heq1 : 2 * c ^ 2 - 2 * b * c - (b + 1 / 2) ^ 2 = 0 := by
    have hmul : lcReal c ^ 2 * (2 * c ^ 2 - 2 * b * c - (b + 1 / 2) ^ 2) = 0 := by
      linear_combination -(1 / 4) * hquad_zero +
        (-b * lcReal c + rcReal c - (2 * c + 1) * lcReal c) * hlin
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hLc_neg.ne)
  have hb_sq_id : (2 * b + 2 * c + 1) ^ 2 = 12 * c ^ 2 + 4 * c := by linear_combination -4 * heq1
  have hb_gt : (4 / 5 : ℝ) < b := by
    by_contra hle; rw [not_lt] at hle
    nlinarith only [hb_sq_id, hle, hb_pos, hc_lo]
  have hb_lt : b < 1 := by
    by_contra hle; rw [not_lt] at hle
    nlinarith only [hb_sq_id, hle, hc_lo, hc_hi]
  exact ⟨b, c, hc_lo, hc_hi, hb_gt, hb_lt, heq1, hlin⟩

/-- Non-vacuity witness: System `(S)` at `(t, κ) = (1/2, 2)` admits an actual solution
`(w₀, w₁, w₂, k₂, λ₄, b, c)` in `ℝ` satisfying all moment, tangency, positivity, and majorant
inequalities (`q(x) - 1 ≥ 0` on `[1/2, ∞)`). -/
theorem exists_systemS_half_two_solution :
    ∃ (w₀ w₁ w₂ k₂ lam₄ b c : ℝ),
      0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ (1 / 2 : ℝ) < b ∧ b < c ∧ 0 ≤ k₂ ∧ 0 < lam₄ ∧
      w₀ + w₁ + w₂ = 1 ∧ -c * w₀ + (1 / 2) * w₁ + b * w₂ = 0 ∧
      c ^ 2 * w₀ + (1 / 2) ^ 2 * w₁ + b ^ 2 * w₂ = 1 ∧
      c ^ 4 * w₀ + (1 / 2) ^ 4 * w₁ + b ^ 4 * w₂ = 2 ∧
      lam₄ * (((1 / 2 : ℝ) ^ 2 - c ^ 2) ^ 2 + k₂ * ((1 / 2 : ℝ) + c) ^ 2) = 1 ∧
      lam₄ * ((b ^ 2 - c ^ 2) ^ 2 + k₂ * (b + c) ^ 2) = 1 ∧
      lam₄ * (4 * b * (b ^ 2 - c ^ 2) + 2 * k₂ * (b + c)) = 0 ∧
      ∀ x : ℝ, (1 / 2 : ℝ) ≤ x → 1 ≤ lam₄ * ((x ^ 2 - c ^ 2) ^ 2 + k₂ * (x + c) ^ 2) := by
  obtain ⟨b, c, hc_lo, hc_hi, hb_gt, hb_lt, heq1, hlin⟩ := exists_systemS_c_and_b
  have hb_pos : 0 < b := by linarith only [hb_gt]
  have hbt : (1 / 2 : ℝ) < b := by linarith only [hb_gt]
  have hbc : b < c := by linarith only [hb_lt, hc_lo]
  let w₀ := (1 + (1 / 2) * b) / ((c + 1 / 2) * (c + b))
  let w₁ := (b * c - 1) / ((c + 1 / 2) * (b - 1 / 2))
  let w₂ := (1 - (1 / 2) * c) / ((b + c) * (b - 1 / 2))
  let k₂ := 2 * b * (c - b)
  let lam₄ := ((c - b) * (b + c) ^ 3)⁻¹
  have hw₀ : 0 ≤ w₀ := div_nonneg (by linarith only [hb_pos]) (by nlinarith only [hb_pos, hc_lo])
  have hw₁ : 0 ≤ w₁ := div_nonneg (by nlinarith only [hb_gt, hc_lo])
    (by nlinarith only [hbt, hc_lo])
  have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith only [hc_hi])
    (by nlinarith only [hb_pos, hbt, hc_lo])
  have hk₂ : 0 ≤ k₂ := by dsimp [k₂]; nlinarith only [hb_pos, hbc]
  have hlam : 0 < lam₄ := inv_pos.mpr (mul_pos (by linarith only [hbc])
    (pow_pos (by linarith only [hb_pos, hc_lo]) 3))
  have hw₀_mul : (c + 1 / 2) * (c + b) * w₀ = 1 + (1 / 2) * b :=
    mul_div_cancel₀ _ (mul_ne_zero (by linarith only [hc_lo]) (by linarith only [hb_pos, hc_lo]))
  have hw₁_mul : (c + 1 / 2) * (b - 1 / 2) * w₁ = b * c - 1 :=
    mul_div_cancel₀ _ (mul_ne_zero (by linarith only [hc_lo]) (by linarith only [hbt]))
  have hw₂_mul : (b + c) * (b - 1 / 2) * w₂ = 1 - (1 / 2) * c :=
    mul_div_cancel₀ _ (mul_ne_zero (by linarith only [hb_pos, hc_lo]) (by linarith only [hbt]))
  have hden_ne : (c + 1 / 2) * (c + b) * (b - 1 / 2) ≠ 0 := mul_ne_zero
    (mul_ne_zero (by linarith only [hc_lo]) (by linarith only [hb_pos, hc_lo]))
    (by linarith only [hbt])
  have hlam_mul : lam₄ * ((c - b) * (b + c) ^ 3) = 1 := inv_mul_cancel₀
    (mul_ne_zero (by linarith only [hbc]) (pow_ne_zero 3 (by linarith only [hb_pos, hc_lo])))
  refine ⟨w₀, w₁, w₂, k₂, lam₄, b, c, hw₀, hw₁, hw₂, hbt, hbc, hk₂, hlam, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · apply mul_left_cancel₀ hden_ne
    linear_combination (b - 1 / 2) * hw₀_mul + (c + b) * hw₁_mul + (c + 1 / 2) * hw₂_mul
  · apply mul_left_cancel₀ hden_ne
    linear_combination (-c * (b - 1 / 2)) * hw₀_mul + (1 / 2 * (c + b)) * hw₁_mul +
      (b * (c + 1 / 2)) * hw₂_mul
  · apply mul_left_cancel₀ hden_ne
    linear_combination (c ^ 2 * (b - 1 / 2)) * hw₀_mul + (1 / 4 * (c + b)) * hw₁_mul +
      (b ^ 2 * (c + 1 / 2)) * hw₂_mul
  · apply mul_left_cancel₀ hden_ne
    linear_combination (c ^ 4 * (b - 1 / 2)) * hw₀_mul + (1 / 16 * (c + b)) * hw₁_mul +
      (b ^ 4 * (c + 1 / 2)) * hw₂_mul + heqM4_of_heq1_hlin heq1 hlin
  · have hqt_id : ((1 / 2 : ℝ) ^ 2 - c ^ 2) ^ 2 + k₂ * ((1 / 2 : ℝ) + c) ^ 2 -
        (c - b) * (b + c) ^ 3 =
        -(b - 1 / 2) ^ 2 * (2 * c ^ 2 - 2 * b * c - (b + 1 / 2) ^ 2) := by dsimp [k₂]; ring
    linear_combination lam₄ * hqt_id + (-(lam₄ * (b - 1 / 2) ^ 2)) * heq1 + hlam_mul
  · rw [show k₂ = 2 * b * (c - b) from rfl, cert_qb_val, hlam_mul]
  · dsimp [k₂]; ring
  · intro x hx
    have hfac_q : ((x ^ 2 - c ^ 2) ^ 2 + k₂ * (x + c) ^ 2) - (c - b) * (b + c) ^ 3 =
        (x - b) ^ 2 * (x - 1 / 2) * (x + 2 * b + 1 / 2) -
          (x - b) ^ 2 * (2 * c ^ 2 - 2 * b * c - (b + 1 / 2) ^ 2) := by dsimp [k₂]; ring
    rw [heq1, mul_zero, sub_zero] at hfac_q
    have hpos_q : 0 ≤ (x ^ 2 - c ^ 2) ^ 2 + k₂ * (x + c) ^ 2 - (c - b) * (b + c) ^ 3 := by
      rw [hfac_q]
      have hx_half : 0 ≤ x - 1 / 2 := by linarith only [hx]
      have hx_pos : 0 ≤ x + 2 * b + 1 / 2 := by linarith only [hx, hb_pos]
      positivity
    exact le_of_sub_nonneg (by rw [← hlam_mul]; nlinarith only [hlam.le, hpos_q])

end SystemSElimination

end Papers.arxiv_2607_05226
