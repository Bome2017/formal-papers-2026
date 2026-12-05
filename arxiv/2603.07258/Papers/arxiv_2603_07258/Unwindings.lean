/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald R. Coifman, Jacques Peyrière,
   "Blaschke products and unwinding in higher dimensions", arXiv:2603.07258,
   https://arxiv.org/abs/2603.07258. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_07258.FirstUnwinding

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Adaptive and Less-Greedy Unwinding Algorithms

Formalization of Sections 6.2 ("Adaptative unwinding") and 6.3 ("A less greedy unwinding") of
Ronald R. Coifman and Jacques Peyrière, *Blaschke products and unwinding in higher dimensions*
(`arXiv:2603.07258`), under standard Lean axioms.

## Main declarations

* `exists_argmin_norm_starProjection`, `adaptiveStep`, `adaptiveUnwindingRem`,
  `adaptiveUnwindingPoly`, `adaptiveUnwindingPiece`, `adaptiveUnwindingTerm`,
  `adaptiveUnwinding_pairwise_orthogonal`, `adaptiveUnwinding_hasSum`: Section 6.2 repaired
  adaptive unwinding with division by `P_n* / P_n` on nonempty compact multidegree-stratified
  `K ⊆ 𝒫_d`.
* `norm_starProjection_blaschkeSubspace_constVec_one`,
  `counterexample_adaptiveUnwinding_literal_update`,
  `counterexample_adaptiveUnwinding_degree_drop`: compiling counterexamples to the literal update
  `f_{n+1} = f_n - U_n` (line 444) and degree-dropping compact sets in coefficientwise topology
  (line 441).
* `continuous_norm_inner_lessGreedy_stratified`, `exists_argmax_lessGreedy`, `lessGreedyState`,
  `lessGreedyPoly`, `lessGreedyCoeff`, `lessGreedyNormalizedTerm`, `lessGreedyLiteralTerm`,
  `lessGreedyNormalized_summable`, `lessGreedyLiteral_summable`,
  `lessGreedy_singleton_not_complete`, `lessGreedy_singleton_oneD_complete`,
  `counterexample_lessGreedy_literal_missing_nu`: Section 6.3 less-greedy unwinding, `H²_d`
  convergence, non-completeness for `d ≥ 2`, 1D completeness for `deg P = 1`, and counterexample
  to the missing `ν(P_n)` factor in line 472.

## Source correspondence

Corresponds to Sections 6.2 and 6.3 of `Blaschke-nD.tex` (`arXiv:2603.07258`, lines 431–488).

## Formalization Notes

Documents and disproves: (i) the missing division by `P_n* / P_n` in Section 6.2 line 444,
(ii) the need for locally constant multidegree in Section 6.2 line 441, and (iii) the missing
normalization factor `ν(P_n)` in Section 6.3 line 472 vs. lines 475–478. See
`README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2603_07258

/-! ### Section 1: Section 6.2 ("Adaptative unwinding") -/

/-- Existence of a minimizer `P ∈ K` of `‖proj(f, (P*/P) H²_d)‖` on any nonempty compact set
`K ⊆ 𝒫_d` (in the multidegree-stratified topology). -/
theorem exists_argmin_norm_starProjection {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) :
    ∃ P ∈ K, ∀ Q ∈ K,
      ‖(blaschkeSubspace P).starProjection f‖ ≤ ‖(blaschkeSubspace Q).starProjection f‖ := by
  let _ : TopologicalSpace (AdmissiblePoly d) := admissiblePolyStratifiedTopology d
  obtain ⟨P, hPK, hPmin⟩ := hK.exists_isMinOn hKne
    (continuous_norm_starProjection_blaschkeSubspace_stratified f).continuousOn
  exact ⟨P, hPK, fun Q hQK ↦ hPmin hQK⟩

/-- One step of the repaired adaptive unwinding algorithm (Section 6.2 with
`f_{n+1} = B_n* (f_n - U_n)`): picks `P_n ∈ K` minimizing `‖proj(f_n, (P*/P) H²_d)‖`, sets
`U_n = proj(f_n, (B_{P_n} H²_d)ᗮ)`, and advances `f_{n+1} = B_{P_n}* (f_n - U_n)`. -/
noncomputable def adaptiveStep {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (x : HardyPolydisk d) : AdmissiblePoly d × HardyPolydisk d × HardyPolydisk d :=
  let P : AdmissiblePoly d := (exists_argmin_norm_starProjection hK hKne x).choose
  let U : HardyPolydisk d := (blaschkeSubspace P)ᗮ.starProjection x
  let x' : HardyPolydisk d := ContinuousLinearMap.adjoint (blaschkeMulOp P) (x - U)
  (P, U, x')

/-- Recursive remainder sequence `f_n` of the repaired adaptive unwinding algorithm. -/
noncomputable def adaptiveUnwindingRem {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) : ℕ → HardyPolydisk d
  | 0 => f
  | n + 1 => (adaptiveStep hK hKne (adaptiveUnwindingRem hK hKne f n)).2.2

/-- Polynomial sequence `P_n ∈ K` selected by the repaired adaptive unwinding algorithm. -/
noncomputable def adaptiveUnwindingPoly {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) (n : ℕ) : AdmissiblePoly d :=
  (adaptiveStep hK hKne (adaptiveUnwindingRem hK hKne f n)).1

/-- Projected piece `U_n = proj(f_n, (B_{P_n} H²_d)ᗮ)` of the repaired adaptive unwinding
algorithm. -/
noncomputable def adaptiveUnwindingPiece {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) (n : ℕ) : HardyPolydisk d :=
  (adaptiveStep hK hKne (adaptiveUnwindingRem hK hKne f n)).2.1

/-- The `n`-th orthogonal summand `B_n U_n` of the repaired adaptive unwinding series. -/
noncomputable def adaptiveUnwindingTerm {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) (n : ℕ) : HardyPolydisk d :=
  partialBlaschkeOp (adaptiveUnwindingPoly hK hKne f) n (adaptiveUnwindingPiece hK hKne f n)

theorem adaptiveUnwindingPoly_mem {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) (n : ℕ) :
    adaptiveUnwindingPoly hK hKne f n ∈ K :=
  (exists_argmin_norm_starProjection hK hKne (adaptiveUnwindingRem hK hKne f n)).choose_spec.1

theorem adaptiveUnwindingPoly_isMin {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) (n : ℕ) {Q : AdmissiblePoly d} (hQ : Q ∈ K) :
    ‖(blaschkeSubspace (adaptiveUnwindingPoly hK hKne f n)).starProjection
        (adaptiveUnwindingRem hK hKne f n)‖ ≤
      ‖(blaschkeSubspace Q).starProjection (adaptiveUnwindingRem hK hKne f n)‖ :=
  (exists_argmin_norm_starProjection hK hKne (adaptiveUnwindingRem hK hKne f n)).choose_spec.2 Q hQ

private theorem adaptiveUnwindingRem_eq_firstUnwindingRem {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) (n : ℕ) :
    adaptiveUnwindingRem hK hKne f n =
      firstUnwindingRem (adaptiveUnwindingPoly hK hKne f) f n := by
  induction n with
  | zero => rw [adaptiveUnwindingRem, firstUnwindingRem_zero]
  | succ n ih =>
    rw [adaptiveUnwindingRem, firstUnwindingRem_succ, firstUnwindingPiece_def, ← ih]
    rfl

private theorem adaptiveUnwindingTerm_eq_firstUnwindingTerm {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) (n : ℕ) :
    adaptiveUnwindingTerm hK hKne f n =
      firstUnwindingTerm (adaptiveUnwindingPoly hK hKne f) f n := by
  rw [adaptiveUnwindingTerm, firstUnwindingTerm_def, firstUnwindingPiece_def,
    ← adaptiveUnwindingRem_eq_firstUnwindingRem hK hKne f n]
  rfl

/-- Pairwise orthogonality of the adaptive unwinding terms `U_n B_n`. -/
theorem adaptiveUnwinding_pairwise_orthogonal {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) :
    Pairwise fun m n ↦
      ⟪adaptiveUnwindingTerm hK hKne f m, adaptiveUnwindingTerm hK hKne f n⟫_ℂ = 0 := by
  intro m n hmn
  rw [adaptiveUnwindingTerm_eq_firstUnwindingTerm, adaptiveUnwindingTerm_eq_firstUnwindingTerm]
  exact firstUnwinding_pairwise_orthogonal (adaptiveUnwindingPoly hK hKne f) f hmn

/-- Section 6.2 convergence theorem (repaired with `f_{n+1} = (f_n - U_n) / (P_n*/P_n)`):
for every nonempty compact `K ⊆ 𝒫_d` (in the multidegree-stratified topology) and `f ∈ H²_d`,
the adaptive unwinding series `∑_{n ≥ 0} U_n B_n` converges unconditionally in `H²_d` to `f`. -/
theorem adaptiveUnwinding_hasSum {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) :
    HasSum (adaptiveUnwindingTerm hK hKne f) f := by
  have heq : adaptiveUnwindingTerm hK hKne f =
      firstUnwindingTerm (adaptiveUnwindingPoly hK hKne f) f :=
    funext fun n ↦ adaptiveUnwindingTerm_eq_firstUnwindingTerm hK hKne f n
  rw [heq]
  exact firstUnwinding_hasSum (adaptiveUnwindingPoly hK hKne f)
    (not_summable_of_range_subset_compact hK (adaptiveUnwindingPoly_mem hK hKne f)) f

/-! ### Section 2: Counterexamples to literal Section 6.2 displays -/

/-- Counterexample disproving the literal Section 6.2 update `f_{n+1} = f_n - U_n` (without
dividing by `P_n* / P_n`): for `d = 1`, `K = {1 - (1/2) z}`, `f = 1`, the literal recursion gives
`U_n = 0` for all `n ≥ 1`, so `∑_{n ≥ 0} B_n U_n = U_0 ≠ 1`. -/
theorem counterexample_adaptiveUnwinding_literal_update :
    let a : ℂ := 1 / 2
    let ha : ‖a‖ < 1 := by simp [a]; norm_num
    let hne : a ≠ 0 := by simp [a]
    let P : AdmissiblePoly 1 := mobiusPoly a ha hne
    let f : HardyPolydisk 1 := HardyMultidisk.constVec (Fin 1) 1
    let remLit : ℕ → HardyPolydisk 1 :=
      Nat.rec f (fun _ r ↦ r - (blaschkeSubspace P)ᗮ.starProjection r)
    let uLit : ℕ → HardyPolydisk 1 := fun n ↦ (blaschkeSubspace P)ᗮ.starProjection (remLit n)
    let termLit : ℕ → HardyPolydisk 1 := fun n ↦ partialBlaschkeOp (fun _ ↦ P) n (uLit n)
    (∀ n : ℕ, 1 ≤ n → uLit n = 0) ∧ HasSum termLit (uLit 0) ∧ uLit 0 ≠ f := by
  intro a ha hne P f remLit uLit termLit
  have hproj_zero_of_mem : ∀ x : HardyPolydisk 1, x ∈ blaschkeSubspace P →
      (blaschkeSubspace P)ᗮ.starProjection x = 0 := fun x hx ↦ by
    rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_eq_self_iff.mpr hx, sub_self]
  have hrem_mem : ∀ n : ℕ, 1 ≤ n → remLit n ∈ blaschkeSubspace P := by
    intro n hn
    cases n with
    | zero => omega
    | succ k =>
      induction k with
      | zero =>
        change f - (blaschkeSubspace P)ᗮ.starProjection f ∈ blaschkeSubspace P
        rw [Submodule.starProjection_orthogonal_val, sub_sub_cancel]
        exact Submodule.starProjection_apply_mem _ _
      | succ k ih =>
        have hmem : remLit (k + 1) ∈ blaschkeSubspace P := ih (Nat.succ_le_succ (Nat.zero_le k))
        have hproj0 : (blaschkeSubspace P)ᗮ.starProjection (remLit (k + 1)) = 0 :=
          hproj_zero_of_mem _ hmem
        change remLit (k + 1) - (blaschkeSubspace P)ᗮ.starProjection (remLit (k + 1)) ∈
          blaschkeSubspace P
        rw [hproj0, sub_zero]
        exact hmem
  have hu0 : ∀ n : ℕ, 1 ≤ n → uLit n = 0 := fun n hn ↦
    hproj_zero_of_mem _ (hrem_mem n hn)
  have hsum : HasSum termLit (uLit 0) := by
    have h0 : termLit 0 = uLit 0 := by simp [termLit, partialBlaschkeOp_zero]
    rw [← h0]
    refine hasSum_single 0 fun n hn ↦ ?_
    have hge : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    simp [termLit, hu0 n hge]
  have hne_f : uLit 0 ≠ f := by
    intro heq
    have h0 := congrArg (fun v ↦ evalPolydisk v 0) heq
    have hf0 : evalPolydisk f 0 = 1 := by
      rw [evalPolydisk_of_mem _ (zero_mem_polydiskSet 1)]
      exact HardyMultidisk.evalAt_constVec _ _ 1
    have hfa : evalPolydisk f (fun _ ↦ a) = 1 := by
      rw [evalPolydisk_of_mem _ (mem_polydiskSet_iff.mpr fun _ ↦ ha)]
      exact HardyMultidisk.evalAt_constVec _ _ 1
    change evalPolydisk ((blaschkeSubspace (mobiusPoly a ha hne))ᗮ.starProjection f) 0 =
      evalPolydisk f 0 at h0
    rw [evalPolydisk_orthProj_mobius a ha hne f (zero_mem_polydiskSet 1), hf0, hfa] at h0
    simp only [a, Pi.zero_apply] at h0
    norm_num at h0
  exact ⟨hu0, hsum, hne_f⟩

/-- For any `P ∈ 𝒫_d`, the norm of the orthogonal projection of the constant function `1 ∈ H²_d`
onto `(P*/P) H²_d` equals `‖α(P)‖`. -/
theorem norm_starProjection_blaschkeSubspace_constVec_one {d : ℕ} (P : AdmissiblePoly d) :
    ‖(blaschkeSubspace P).starProjection (HardyMultidisk.constVec (Fin d) 1)‖ = ‖alpha P‖ := by
  let c1 : HardyPolydisk d := HardyMultidisk.constVec (Fin d) 1
  have hsz : szegoVec (0 : Fin d → ℂ) (zero_mem_polydiskSet d) = c1 := by
    ext m; rw [szegoVec_apply, HardyMultidisk.constVec_apply]
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [hm, ↓reduceIte]
      have hex : ∃ i : Fin d, m i ≠ 0 := by
        by_contra hall; push Not at hall; exact hm (Finsupp.ext hall)
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])
  have hadj : ContinuousLinearMap.adjoint (blaschkeMulOp P) c1 = conj (alpha P) • c1 := by
    apply ext_inner_right ℂ; intro g
    rw [ContinuousLinearMap.adjoint_inner_left, inner_smul_left, Complex.conj_conj, ← hsz,
      inner_szegoVec_left, inner_szegoVec_left,
      evalPolydisk_blaschkeMulOp P g (zero_mem_polydiskSet d), blaschkeFun_zero]
  rw [starProjection_blaschkeSubspace_eq P, ContinuousLinearMap.comp_apply,
    (blaschkeMulOp_isometry P).norm_map_of_map_zero (map_zero _), hadj, norm_smul,
    Complex.norm_conj]
  have hc1_norm : ‖c1‖ = 1 := by
    have hsq : ‖c1‖ ^ 2 = 1 := by
      have h0 := norm_sq_szegoVec (0 : Fin d → ℂ) (zero_mem_polydiskSet d)
      rw [hsz] at h0
      simpa using h0
    nlinarith [norm_nonneg c1]
  rw [hc1_norm, mul_one]

/-- Degree-dropping sequence `P_n(z) = 1 + (1/2) z + (1/(n+5)) z²` in `ℂ[z]`. -/
noncomputable def degDropPoly (n : ℕ) : MvPolynomial (Fin 1) ℂ :=
  1 + MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 +
    MvPolynomial.C (1 / ((n : ℂ) + 5)) * MvPolynomial.X 0 ^ 2

private noncomputable def degDropLimitPoly : MvPolynomial (Fin 1) ℂ :=
  1 + MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0

private theorem eval_degDropPoly_ne_zero (n : ℕ) {z : Fin 1 → ℂ} (hz : z ∈ closedPolydiskSet 1) :
    MvPolynomial.eval z (degDropPoly n) ≠ 0 := by
  intro h0
  simp only [degDropPoly, map_add, map_one, map_mul, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X] at h0
  have h1 : 1 = -(1 / 2 : ℂ) * z 0 - (1 / ((n : ℂ) + 5)) * z 0 ^ 2 := by linear_combination h0
  have hn := congrArg norm h1
  have hz0 : ‖z 0‖ ≤ 1 := (mem_closedPolydiskSet_iff.mp hz) 0
  have hpos : (5 : ℝ) ≤ (n : ℝ) + 5 := by linarith
  have hinv : ‖(1 : ℂ) / ((n : ℂ) + 5)‖ ≤ 1 / 5 := by
    rw [norm_div, norm_one]
    have hnorm : ‖(n : ℂ) + 5‖ = (n : ℝ) + 5 := by
      have : ((n : ℂ) + 5) = (((n : ℝ) + 5 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm]
    exact one_div_le_one_div_of_le (by norm_num) hpos
  have hle : ‖-(1 / 2 : ℂ) * z 0 - (1 / ((n : ℂ) + 5)) * z 0 ^ 2‖ ≤ 1 / 2 + 1 / 5 := by
    calc ‖-(1 / 2 : ℂ) * z 0 - (1 / ((n : ℂ) + 5)) * z 0 ^ 2‖
        ≤ ‖-(1 / 2 : ℂ) * z 0‖ + ‖(1 / ((n : ℂ) + 5)) * z 0 ^ 2‖ := norm_sub_le _ _
      _ = (1 / 2 : ℝ) * ‖z 0‖ + ‖(1 : ℂ) / ((n : ℂ) + 5)‖ * ‖z 0‖ ^ 2 := by
        rw [norm_mul, norm_neg, norm_mul, norm_pow]; norm_num
      _ ≤ (1 / 2 : ℝ) * 1 + (1 / 5 : ℝ) * 1 ^ 2 := by
        have hsq : ‖z 0‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg (z 0)]
        gcongr
      _ = 1 / 2 + 1 / 5 := by ring
  rw [norm_one] at hn; linarith

private theorem degreeOf_degDropPoly (n : ℕ) : (degDropPoly n).degreeOf 0 = 2 := by
  have hcoeff : ∀ m : Fin 1 →₀ ℕ, (degDropPoly n).coeff m =
      (if m = 0 then (1 : ℂ) else 0) + (if m = Finsupp.single 0 1 then (1 / 2 : ℂ) else 0) +
        (if m = Finsupp.single 0 2 then (1 / ((n : ℂ) + 5)) else 0) := fun m ↦ by
    have h1 : (degDropPoly n).coeff m =
        (1 + MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ).coeff m +
          (MvPolynomial.C (1 / ((n : ℂ) + 5)) * MvPolynomial.X 0 ^ 2 :
            MvPolynomial (Fin 1) ℂ).coeff m := by
      change ((1 + MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 +
        MvPolynomial.C (1 / ((n : ℂ) + 5)) * MvPolynomial.X 0 ^ 2 :
          AddMonoidAlgebra ℂ (Fin 1 →₀ ℕ)).coeff m) = _
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have h2 : (1 + MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ).coeff m =
        (1 : MvPolynomial (Fin 1) ℂ).coeff m +
          (MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ).coeff m := by
      change ((1 + MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 :
        AddMonoidAlgebra ℂ (Fin 1 →₀ ℕ)).coeff m) = _
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [h1, h2, show (1 : MvPolynomial (Fin 1) ℂ) = MvPolynomial.C 1 from (map_one _).symm,
      MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow]
    by_cases h0 : m = 0 <;> by_cases h1' : m = Finsupp.single 0 1 <;>
      by_cases h2' : m = Finsupp.single 0 2 <;> simp [h0, h1', h2', eq_comm]
  refine le_antisymm (MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_) ?_
  · rw [MvPolynomial.mem_support_iff, hcoeff] at hm
    by_cases h0 : m = 0
    · subst h0; simp
    · by_cases h1 : m = Finsupp.single 0 1
      · subst h1; simp
      · by_cases h2 : m = Finsupp.single 0 2
        · subst h2; simp
        · simp [h0, h1, h2] at hm
  · have hmem : Finsupp.single (0 : Fin 1) 2 ∈ (degDropPoly n).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]
      have hne0 : Finsupp.single (0 : Fin 1) 2 ≠ 0 := by simp
      have hne1 : Finsupp.single (0 : Fin 1) 2 ≠ Finsupp.single (0 : Fin 1) 1 := fun h ↦ by
        have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h; simp at this
      have hpos : ((n : ℂ) + 5) ≠ 0 := by
        have : ((n : ℂ) + 5) = (((n : ℝ) + 5 : ℝ) : ℂ) := by push_cast; rfl
        rw [this]; exact_mod_cast (by positivity : (0 : ℝ) < (n : ℝ) + 5).ne'
      simp [hne0, hne1, hpos]
    simpa using MvPolynomial.le_degreeOf_of_mem_support 0 hmem

private theorem recipPoly_degDropPoly (n : ℕ) :
    recipPoly (degDropPoly n) =
      MvPolynomial.C (1 / ((n : ℂ) + 5)) + MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 +
        MvPolynomial.X 0 ^ 2 := by
  refine mvPolynomial_eq_of_eval_distinguishedBoundary fun z hz ↦ ?_
  rw [recipPoly_eval_on_distinguishedBoundary _ hz, Finset.univ_unique, Fin.default_eq_zero,
    Finset.prod_singleton, polyMultiDeg_apply, degreeOf_degDropPoly n]
  have hz0 : z 0 * conj (z 0) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, (mem_distinguishedBoundary_iff.mp hz) 0]
    norm_num
  have hcn : conj ((1 : ℂ) / ((n : ℂ) + 5)) = 1 / ((n : ℂ) + 5) := by
    simp only [map_div₀, map_one, map_add, map_natCast, map_ofNat]
  simp only [degDropPoly, map_add, map_one, map_mul, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, hcn]
  have hc2 : conj (1 / 2 : ℂ) = 1 / 2 := by
    simp only [map_div₀, map_one, map_ofNat]
  rw [hc2]
  linear_combination ((1 / 2 : ℂ) * z 0) * hz0 +
    ((1 / ((n : ℂ) + 5)) * (z 0 * conj (z 0) + 1)) * hz0

private theorem isRelPrime_degDropPoly (n : ℕ) :
    IsRelPrime (degDropPoly n) (recipPoly (degDropPoly n)) := by
  intro r hr1 hr2
  have h1ne : degDropPoly n ≠ 0 := fun h0 ↦ by
    have := eval_degDropPoly_ne_zero n
      (polydiskSet_subset_closedPolydiskSet 1 (zero_mem_polydiskSet 1))
    simp [h0] at this
  have hr_ne : r ≠ 0 := fun h0 ↦ h1ne (zero_dvd_iff.mp (h0 ▸ hr1))
  let toUni : MvPolynomial (Fin 1) ℂ →+* Polynomial ℂ :=
    (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℂ))).toRingHom
  let ofUni : Polynomial ℂ →+* MvPolynomial (Fin 1) ℂ :=
    (Polynomial.aeval (MvPolynomial.X (0 : Fin 1))).toRingHom
  have hof_to : ∀ p : MvPolynomial (Fin 1) ℂ, ofUni (toUni p) = p := fun p ↦ by
    have h : ofUni.comp toUni = RingHom.id _ :=
      MvPolynomial.ringHom_ext (fun _ ↦ by simp [ofUni, toUni])
        (fun i ↦ by rw [Subsingleton.elim i 0]; simp [ofUni, toUni])
    exact congrArg (fun φ ↦ φ p) h
  have hto_eval : ∀ (p : MvPolynomial (Fin 1) ℂ) (w : ℂ),
      (toUni p).eval w = MvPolynomial.eval (fun _ : Fin 1 ↦ w) p := fun p w ↦ by
    have h : (Polynomial.evalRingHom w).comp toUni = MvPolynomial.eval (fun _ ↦ w) :=
      MvPolynomial.ringHom_ext (fun _ ↦ by simp [toUni]) (fun _ ↦ by simp [toUni])
    exact congrArg (fun φ ↦ φ p) h
  have hsplits : (toUni r).Splits := IsAlgClosed.splits (toUni r)
  by_cases hdeg : (toUni r).natDegree = 0
  · have hC : toUni r = Polynomial.C ((toUni r).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hcoeff_ne : (toUni r).coeff 0 ≠ 0 := fun h0 ↦ hr_ne <| by
      rw [← hof_to r, hC, h0, map_zero, map_zero]
    rw [← hof_to r, hC]
    have hofC : ofUni (Polynomial.C ((toUni r).coeff 0)) = MvPolynomial.C ((toUni r).coeff 0) := by
      simp [ofUni]
    rw [hofC]
    exact (isUnit_iff_ne_zero.mpr hcoeff_ne).map MvPolynomial.C
  · exfalso
    have hpos : 0 < (toUni r).roots.card := by
      rw [← hsplits.natDegree_eq_card_roots]; omega
    obtain ⟨w, hw⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
    have hrw : (toUni r).eval w = 0 := Polynomial.isRoot_of_mem_roots hw
    rcases hr1 with ⟨q₁, hq₁⟩; rcases hr2 with ⟨q₂, hq₂⟩
    have hp1 : MvPolynomial.eval (fun _ : Fin 1 ↦ w) (degDropPoly n) = 0 := by
      rw [← hto_eval, hq₁, map_mul, Polynomial.eval_mul, hrw, zero_mul]
    have hp2 : MvPolynomial.eval (fun _ : Fin 1 ↦ w) (recipPoly (degDropPoly n)) = 0 := by
      rw [← hto_eval, hq₂, map_mul, Polynomial.eval_mul, hrw, zero_mul]
    have hw_gt : 1 < ‖w‖ := by
      by_contra hle; push Not at hle
      exact eval_degDropPoly_ne_zero n (mem_closedPolydiskSet_iff.mpr fun _ ↦ hle) hp1
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hinv_le : ‖(conj w)⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_conj]; exact inv_le_one_of_one_le₀ hw_gt.le
    have hrec := recipPoly_eval_of_ne_zero (degDropPoly n) (z := fun _ : Fin 1 ↦ w) (fun _ ↦ hw_ne)
    rw [hp2, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
      polyMultiDeg_apply, degreeOf_degDropPoly n] at hrec
    have hconj0 : MvPolynomial.eval (fun _ : Fin 1 ↦ w⁻¹) (conjPoly (degDropPoly n)) = 0 :=
      (mul_eq_zero.mp hrec.symm).resolve_left (pow_ne_zero 2 hw_ne)
    have hreal : conjPoly (degDropPoly n) = degDropPoly n := by
      ext m
      rw [conjPoly_coeff]
      have h1 : (degDropPoly n).coeff m =
          (1 + MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ).coeff m +
            (MvPolynomial.C (1 / ((n : ℂ) + 5)) * MvPolynomial.X 0 ^ 2 :
              MvPolynomial (Fin 1) ℂ).coeff m := by
        change ((1 + MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 +
          MvPolynomial.C (1 / ((n : ℂ) + 5)) * MvPolynomial.X 0 ^ 2 :
            AddMonoidAlgebra ℂ (Fin 1 →₀ ℕ)).coeff m) = _
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have h2 : (1 + MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 :
          MvPolynomial (Fin 1) ℂ).coeff m =
          (1 : MvPolynomial (Fin 1) ℂ).coeff m +
            (MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ).coeff m := by
        change ((1 + MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 :
          AddMonoidAlgebra ℂ (Fin 1 →₀ ℕ)).coeff m) = _
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      rw [h1, h2, show (1 : MvPolynomial (Fin 1) ℂ) = MvPolynomial.C 1 from (map_one _).symm,
        MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow]
      by_cases h0 : m = 0 <;> by_cases h1' : m = Finsupp.single 0 1 <;>
        by_cases h2' : m = Finsupp.single 0 2 <;>
        simp [h0, h1', h2', eq_comm, map_ofNat]
    have heval_conj : MvPolynomial.eval (fun _ : Fin 1 ↦ (conj w)⁻¹) (degDropPoly n) = 0 := by
      rw [hreal] at hconj0
      have hc := congrArg conj hconj0
      rw [map_zero] at hc
      have hev : conj (MvPolynomial.eval (fun _ : Fin 1 ↦ w⁻¹) (degDropPoly n)) =
          MvPolynomial.eval (fun _ : Fin 1 ↦ (conj w)⁻¹) (degDropPoly n) := by
        simp only [degDropPoly, map_add, map_one, map_mul, map_pow, MvPolynomial.eval_C,
          MvPolynomial.eval_X, map_div₀, map_natCast, map_ofNat, map_inv₀]
      rw [← hev]; exact hc
    exact eval_degDropPoly_ne_zero n (mem_closedPolydiskSet_iff.mpr fun _ ↦ hinv_le) heval_conj

/-- Admissible polynomial `P_n(z) = 1 + (1/2) z + (1/(n+5)) z² ∈ 𝒫_1`. -/
noncomputable def degDropAdmissible (n : ℕ) : AdmissiblePoly 1 where
  poly := degDropPoly n
  nonconst := fun h0 ↦ by
    have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h0
    rw [polyMultiDeg_apply, degreeOf_degDropPoly n] at this; simp at this
  no_zero_polydisk := fun z hz ↦
    eval_degDropPoly_ne_zero n (polydiskSet_subset_closedPolydiskSet 1 hz)
  no_zero_boundary := fun z hz ↦
    eval_degDropPoly_ne_zero n (distinguishedBoundary_subset_closedPolydiskSet 1 hz)
  relPrime_recip := isRelPrime_degDropPoly n

/-- Limit admissible polynomial `P_∞(z) = 1 + (1/2) z ∈ 𝒫_1`. -/
noncomputable def degDropLimitAdmissible : AdmissiblePoly 1 :=
  mobiusPoly (-1 / 2 : ℂ) (by simp; norm_num) (by norm_num)

private theorem degDropLimitAdmissible_poly :
    degDropLimitAdmissible.poly = degDropLimitPoly := by
  rw [degDropLimitAdmissible, mobiusPoly_poly, degDropLimitPoly]
  have hc : conj (-1 / 2 : ℂ) = -(1 / 2 : ℂ) := by
    simp only [map_div₀, map_neg, map_one, map_ofNat]; ring
  rw [hc, map_neg, neg_mul, sub_neg_eq_add]

/-- Counterexample showing that in the plain coefficientwise topology on `𝒫_1`, the compact set
`K = {1 + (1/2) z + (1/(n+5)) z² | n ∈ ℕ} ∪ {1 + (1/2) z}` admits NO `argmin` of
`P ↦ ‖proj(1, (P*/P) H²_1)‖`: the norm equals `‖α(P)‖`, which is `1 / (n + 5) > 0` on `P_n` and
`1 / 2 > 0` on `P_∞`, so `inf_{P ∈ K} ‖proj(1, (P*/P) H²_1)‖ = 0` is not attained on `K`. -/
theorem counterexample_adaptiveUnwinding_degree_drop :
    let K : Set (AdmissiblePoly 1) :=
      Set.range degDropAdmissible ∪ {degDropLimitAdmissible}
    let f : HardyPolydisk 1 := HardyMultidisk.constVec (Fin 1) 1
    @IsCompact _ (admissiblePolyCoeffTopology 1) K ∧ K.Nonempty ∧
      ¬ ∃ P ∈ K, ∀ Q ∈ K,
        ‖(blaschkeSubspace P).starProjection f‖ ≤ ‖(blaschkeSubspace Q).starProjection f‖ := by
  intro K f
  let _ : TopologicalSpace (MvPolynomial (Fin 1) ℂ) := mvPolyCoeffTopology 1
  let _ : TopologicalSpace (AdmissiblePoly 1) := admissiblePolyCoeffTopology 1
  have htend : Tendsto degDropAdmissible atTop (𝓝 degDropLimitAdmissible) := by
    rw [nhds_induced, tendsto_comap_iff, nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
    intro m
    have hlim : ∀ n : ℕ, (degDropPoly n).coeff m - degDropLimitPoly.coeff m =
        if m = Finsupp.single 0 2 then 1 / ((n : ℂ) + 5) else 0 := fun n ↦ by
      have hsub : degDropPoly n - degDropLimitPoly =
          MvPolynomial.C (1 / ((n : ℂ) + 5)) * MvPolynomial.X 0 ^ 2 := by
        simp [degDropPoly, degDropLimitPoly]
      have hc : (degDropPoly n).coeff m - degDropLimitPoly.coeff m =
          (degDropPoly n - degDropLimitPoly).coeff m := by
        rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
      rw [hc, hsub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
      by_cases hm : m = Finsupp.single 0 2 <;> simp [hm, eq_comm]
    change Tendsto (fun n ↦ (degDropPoly n).coeff m) atTop (𝓝 (degDropLimitAdmissible.poly.coeff m))
    rw [degDropLimitAdmissible_poly]
    by_cases hm : m = Finsupp.single 0 2
    · have h0 : degDropLimitPoly.coeff m = 0 := by
        subst hm
        have h1 : degDropLimitPoly.coeff (Finsupp.single 0 2) =
            (1 : MvPolynomial (Fin 1) ℂ).coeff (Finsupp.single 0 2) +
              (MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 :
                MvPolynomial (Fin 1) ℂ).coeff (Finsupp.single 0 2) := by
          change ((1 + MvPolynomial.C (1 / 2 : ℂ) * MvPolynomial.X 0 :
            AddMonoidAlgebra ℂ (Fin 1 →₀ ℕ)).coeff _) = _
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        rw [h1, show (1 : MvPolynomial (Fin 1) ℂ) = MvPolynomial.C 1 from (map_one _).symm,
          MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        have hne0 : Finsupp.single (0 : Fin 1) 2 ≠ 0 := by simp
        have hne1 : Finsupp.single (0 : Fin 1) 2 ≠ Finsupp.single (0 : Fin 1) 1 := fun h ↦ by
          have := congrArg (fun g : Fin 1 →₀ ℕ ↦ g 0) h; simp at this
        simp [hne0.symm, hne1.symm]
      have hfun : (fun n : ℕ ↦ (degDropPoly n).coeff m) = fun n : ℕ ↦ 1 / ((n : ℂ) + 5) :=
        funext fun n ↦ by
          have hln := hlim n
          rw [h0, sub_zero] at hln
          simpa [hm] using hln
      rw [h0, hfun]
      have hr : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 5)) atTop (𝓝 (0 : ℝ)) := by
        have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 4)
        exact hcomp.congr fun n ↦ by dsimp only [Function.comp_apply]; push_cast; ring_nf
      have hc : Tendsto (Complex.ofReal ∘ fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 5)) atTop (𝓝 (0 : ℂ)) :=
        by simpa only [Complex.ofReal_zero] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp hr
      exact hc.congr fun n ↦ by dsimp only [Function.comp_apply]; push_cast; rfl
    · have hfun : (fun n : ℕ ↦ (degDropPoly n).coeff m) = fun _ ↦ degDropLimitPoly.coeff m :=
        funext fun n ↦ sub_eq_zero.mp (by simpa [hm] using hlim n)
      rw [hfun]; exact tendsto_const_nhds
  have hKeq : K = insert degDropLimitAdmissible (Set.range degDropAdmissible) := by
    ext x; simp [K]
  have hcomp : IsCompact K := by
    rw [hKeq]; exact htend.isCompact_insert_range
  have hKne : K.Nonempty := ⟨degDropLimitAdmissible, Or.inr rfl⟩
  have halpha_n : ∀ n : ℕ, ‖alpha (degDropAdmissible n)‖ = 1 / ((n : ℝ) + 5) := fun n ↦ by
    rw [alpha_def, degDropAdmissible, recipPoly_degDropPoly n]
    simp only [degDropPoly, map_add, map_one, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Pi.zero_apply, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0),
      div_one, norm_div, norm_one]
    have hnorm : ‖(n : ℂ) + 5‖ = (n : ℝ) + 5 := by
      have : ((n : ℂ) + 5) = (((n : ℝ) + 5 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm]
  have halpha_lim : ‖alpha degDropLimitAdmissible‖ = 1 / 2 := by
    rw [← blaschkeFun_zero, degDropLimitAdmissible, blaschkeFun_mobiusPoly, mobiusFun_apply]
    simp
  refine ⟨hcomp, hKne, ?_⟩
  rintro ⟨P, hPK, hPmin⟩
  have hpos : 0 < ‖alpha P‖ := by
    rcases hPK with ⟨n, rfl⟩ | rfl
    · rw [halpha_n]; positivity
    · rw [halpha_lim]; norm_num
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖alpha P‖)
  have hle := hPmin (degDropAdmissible N) (Or.inl ⟨N, rfl⟩)
  rw [norm_starProjection_blaschkeSubspace_constVec_one P,
    norm_starProjection_blaschkeSubspace_constVec_one (degDropAdmissible N), halpha_n N] at hle
  have hNpos : (0 : ℝ) < (N : ℝ) + 5 := by positivity
  have h1 : 1 < ‖alpha P‖ * ((N : ℝ) + 5) := by
    have := (div_lt_iff₀ hpos).mp hN
    linarith
  have h2 : ‖alpha P‖ * ((N : ℝ) + 5) ≤ 1 := by
    rwa [le_div_iff₀ hNpos] at hle
  linarith

/-! ### Section 3: Section 6.3 ("A less greedy unwinding") -/

/-- Continuity of `P ↦ ‖⟪f, B ((ν(P)/P))⟫‖` on `(AdmissiblePoly d, stratified)`. -/
theorem continuous_norm_inner_lessGreedy_stratified {d : ℕ}
    (f : HardyPolydisk d) (B : HardyPolydisk d →L[ℂ] HardyPolydisk d) :
    @Continuous (AdmissiblePoly d) ℝ (admissiblePolyStratifiedTopology d) inferInstance
      (fun P ↦ ‖⟪f, B ((nu P : ℂ) • invPolyElem P)⟫_ℂ‖) := by
  let _ : TopologicalSpace (AdmissiblePoly d) := admissiblePolyStratifiedTopology d
  have hvec : Continuous (fun P : AdmissiblePoly d ↦ (nu P : ℂ) • invPolyElem P) :=
    (Complex.continuous_ofReal.comp (continuous_nu_stratified d)).smul
      (continuous_invPolyElem_stratified d)
  exact continuous_norm.comp (continuous_const.inner (B.continuous.comp hvec))

/-- Existence of a maximizer `P ∈ K` of `|⟪f, B ((ν(P)/P))⟫|` on any nonempty compact `K ⊆ 𝒫_d`
(in the multidegree-stratified topology). -/
theorem exists_argmax_lessGreedy {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) (B : HardyPolydisk d →L[ℂ] HardyPolydisk d) :
    ∃ P ∈ K, ∀ Q ∈ K,
      ‖⟪f, B ((nu Q : ℂ) • invPolyElem Q)⟫_ℂ‖ ≤ ‖⟪f, B ((nu P : ℂ) • invPolyElem P)⟫_ℂ‖ := by
  let _ : TopologicalSpace (AdmissiblePoly d) := admissiblePolyStratifiedTopology d
  obtain ⟨P, hPK, hPmax⟩ :=
    hK.exists_isMaxOn hKne (continuous_norm_inner_lessGreedy_stratified f B).continuousOn
  exact ⟨P, hPK, fun Q hQK ↦ hPmax hQK⟩

/-- Recursive state storing the cumulative Blaschke operator `B_n` at step `n` of Section 6.3. -/
noncomputable def lessGreedyState {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) : ℕ → HardyPolydisk d →L[ℂ] HardyPolydisk d
  | 0 => ContinuousLinearMap.id ℂ (HardyPolydisk d)
  | n + 1 =>
    let B := lessGreedyState hK hKne f n
    let P := (exists_argmax_lessGreedy hK hKne f B).choose
    B.comp (blaschkeMulOp P)

/-- Selected polynomial `P_n ∈ K` at step `n` of Section 6.3. -/
noncomputable def lessGreedyPoly {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) (n : ℕ) : AdmissiblePoly d :=
  (exists_argmax_lessGreedy hK hKne f (lessGreedyState hK hKne f n)).choose

theorem lessGreedyState_eq_partialBlaschkeOp {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) (n : ℕ) :
    lessGreedyState hK hKne f n = partialBlaschkeOp (lessGreedyPoly hK hKne f) n := by
  induction n with
  | zero => rw [lessGreedyState, partialBlaschkeOp_zero]
  | succ n ih =>
    rw [lessGreedyState, partialBlaschkeOp_succ, ← ih]
    rfl

theorem lessGreedyPoly_mem {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) (n : ℕ) :
    lessGreedyPoly hK hKne f n ∈ K :=
  (exists_argmax_lessGreedy hK hKne f (lessGreedyState hK hKne f n)).choose_spec.1

theorem lessGreedyPoly_isMax {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) (n : ℕ) {Q : AdmissiblePoly d} (hQ : Q ∈ K) :
    ‖⟪f, partialBlaschkeOp (lessGreedyPoly hK hKne f) n ((nu Q : ℂ) • invPolyElem Q)⟫_ℂ‖ ≤
      ‖⟪f, malmquistTakenakaSystem (lessGreedyPoly hK hKne f) n⟫_ℂ‖ := by
  rw [← lessGreedyState_eq_partialBlaschkeOp hK hKne f n, malmquistTakenakaSystem_apply,
    ← lessGreedyState_eq_partialBlaschkeOp hK hKne f n]
  exact (exists_argmax_lessGreedy hK hKne f (lessGreedyState hK hKne f n)).choose_spec.2 Q hQ

/-- Coefficient `a_n = ⟪(ν(P_n)/P_n) B_n, f⟫_ℂ` in Lean's conjugate-linear-first inner product
convention (matching the paper's linear-first `⟨f, (ν(P_n)/P_n) B_n⟩`). -/
noncomputable def lessGreedyCoeff {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) (n : ℕ) : ℂ :=
  ⟪malmquistTakenakaSystem (lessGreedyPoly hK hKne f) n, f⟫_ℂ

/-- The `n`-th term of the orthonormal Malmquist–Takenaka series `∑ a_n (ν(P_n)/P_n) B_n`. -/
noncomputable def lessGreedyNormalizedTerm {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) (n : ℕ) : HardyPolydisk d :=
  lessGreedyCoeff hK hKne f n • malmquistTakenakaSystem (lessGreedyPoly hK hKne f) n

/-- The `n`-th term of the literal Section 6.3 line 472 series `∑ a_n (B_n / P_n)` (without the
extra `ν(P_n)` factor). -/
noncomputable def lessGreedyLiteralTerm {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) (n : ℕ) : HardyPolydisk d :=
  lessGreedyCoeff hK hKne f n •
    partialBlaschkeOp (lessGreedyPoly hK hKne f) n (invPolyElem (lessGreedyPoly hK hKne f n))

private theorem summable_norm_inner_sq_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {φ : ℕ → E} (hφ : Orthonormal ℂ φ) (f : E) :
    Summable (fun n : ℕ ↦ ‖⟪φ n, f⟫_ℂ‖ ^ 2) := by
  refine summable_of_sum_range_le (c := ‖f‖ ^ 2) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
  let s : E := ∑ n ∈ Finset.range N, ⟪φ n, f⟫_ℂ • φ n
  have horth_s : Pairwise fun m n ↦ ⟪⟪φ m, f⟫_ℂ • φ m, ⟪φ n, f⟫_ℂ • φ n⟫_ℂ = 0 :=
    fun m n hmn ↦ by
      dsimp only
      rw [inner_smul_left, inner_smul_right, hφ.2 hmn, mul_zero, mul_zero]
  have hs_sq : ‖s‖ ^ 2 = ∑ n ∈ Finset.range N, ‖⟪φ n, f⟫_ℂ‖ ^ 2 := by
    rw [norm_sq_sum_of_pairwise_orthogonal horth_s]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [norm_smul, hφ.1 n, mul_one]
  have hinner_sf : ⟪s, f⟫_ℂ = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
    rw [hs_sq, sum_inner]
    push_cast
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [inner_smul_left, Complex.conj_mul']
  have hsub : ‖f - s‖ ^ 2 = ‖f‖ ^ 2 - ‖s‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), ← inner_conj_symm, hinner_sf]
    simp only [Complex.conj_ofReal, RCLike.re_to_complex, Complex.ofReal_re]
    ring
  nlinarith [sq_nonneg ‖f - s‖, hs_sq]

/-- Unconditional `H²_d` convergence of the orthonormal less-greedy series
`∑_{n ≥ 0} a_n (ν(P_n)/P_n) B_n`. -/
theorem lessGreedyNormalized_summable {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) :
    Summable (lessGreedyNormalizedTerm hK hKne f) := by
  let φ := malmquistTakenakaSystem (lessGreedyPoly hK hKne f)
  have hφ : Orthonormal ℂ φ := orthonormal_malmquistTakenakaSystem _
  have hsum_sq : Summable (fun n : ℕ ↦ ‖lessGreedyNormalizedTerm hK hKne f n‖ ^ 2) :=
    (summable_norm_inner_sq_of_orthonormal hφ f).congr fun n ↦ by
      change ‖⟪φ n, f⟫_ℂ‖ ^ 2 = ‖lessGreedyCoeff hK hKne f n • φ n‖ ^ 2
      rw [lessGreedyCoeff, norm_smul, hφ.1 n, mul_one]
  have horth : Pairwise fun m n ↦
      ⟪lessGreedyNormalizedTerm hK hKne f m, lessGreedyNormalizedTerm hK hKne f n⟫_ℂ = 0 :=
    fun m n hmn ↦ by
      change ⟪lessGreedyCoeff hK hKne f m • φ m, lessGreedyCoeff hK hKne f n • φ n⟫_ℂ = 0
      rw [inner_smul_left, inner_smul_right, hφ.2 hmn, mul_zero, mul_zero]
  exact summable_of_pairwise_orthogonal_of_norm_sq horth hsum_sq

/-- Unconditional `H²_d` convergence of the literal Section 6.3 series `∑_{n ≥ 0} a_n (B_n / P_n)`
on any compact set `K ⊆ 𝒫_d` (since `ν(P)⁻¹ = ‖1/P‖` is uniformly bounded on `K`). -/
theorem lessGreedyLiteral_summable {d : ℕ} {K : Set (AdmissiblePoly d)}
    (hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K) (hKne : K.Nonempty)
    (f : HardyPolydisk d) :
    Summable (lessGreedyLiteralTerm hK hKne f) := by
  let _ : TopologicalSpace (AdmissiblePoly d) := admissiblePolyStratifiedTopology d
  let Pseq := lessGreedyPoly hK hKne f
  have hφ : Orthonormal ℂ (malmquistTakenakaSystem Pseq) := orthonormal_malmquistTakenakaSystem Pseq
  obtain ⟨Q₀, _, hQ₀max⟩ := hK.exists_isMaxOn hKne
    (continuous_norm.comp (continuous_invPolyElem_stratified d)).continuousOn
  let M : ℝ := ‖invPolyElem Q₀‖
  have hM : ∀ n : ℕ, ‖invPolyElem (Pseq n)‖ ≤ M := fun n ↦
    hQ₀max (lessGreedyPoly_mem hK hKne f n)
  have hsum_sq : Summable (fun n : ℕ ↦ ‖lessGreedyLiteralTerm hK hKne f n‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      ((summable_norm_inner_sq_of_orthonormal hφ f).mul_left (M ^ 2))
    rw [lessGreedyLiteralTerm, lessGreedyCoeff, norm_smul,
      (partialBlaschkeOp_isometry Pseq n).norm_map_of_map_zero (map_zero _), mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [hM n, norm_nonneg (invPolyElem (Pseq n))])
      (sq_nonneg _)
  have horth : Pairwise fun m n ↦
      ⟪lessGreedyLiteralTerm hK hKne f m, lessGreedyLiteralTerm hK hKne f n⟫_ℂ = 0 :=
    fun m n hmn ↦ by
      have hrel : ∀ k : ℕ, lessGreedyLiteralTerm hK hKne f k =
          (lessGreedyCoeff hK hKne f k / (nu (Pseq k) : ℂ)) • malmquistTakenakaSystem Pseq k :=
        fun k ↦ by
          have hnu : (nu (Pseq k) : ℂ) ≠ 0 := by exact_mod_cast (nu_pos (Pseq k)).ne'
          rw [lessGreedyLiteralTerm, malmquistTakenakaSystem_apply, map_smul, smul_smul,
            div_mul_cancel₀ _ hnu]
      change ⟪lessGreedyLiteralTerm hK hKne f m, lessGreedyLiteralTerm hK hKne f n⟫_ℂ = 0
      rw [hrel m, hrel n, inner_smul_left, inner_smul_right, hφ.2 hmn, mul_zero, mul_zero]
  exact summable_of_pairwise_orthogonal_of_norm_sq horth hsum_sq

/-- Section 6.3 non-completeness remark for `d ≥ 2`: when `K = {P}` is a singleton, there exists
a nonzero `f ∈ H²_d` whose entire less-greedy series (both normalized and literal) vanishes
identically, so the series fails to represent `f`. -/
theorem lessGreedy_singleton_not_complete {d : ℕ} (hd : 2 ≤ d) (P : AdmissiblePoly d) :
    let K : Set (AdmissiblePoly d) := {P}
    let hK : @IsCompact _ (admissiblePolyStratifiedTopology d) K :=
      @isCompact_singleton _ (admissiblePolyStratifiedTopology d) P
    let hKne : K.Nonempty := Set.singleton_nonempty P
    ∃ f : HardyPolydisk d, f ≠ 0 ∧
      (∀ n : ℕ, lessGreedyCoeff hK hKne f n = 0) ∧
      HasSum (lessGreedyNormalizedTerm hK hKne f) 0 ∧
      HasSum (lessGreedyLiteralTerm hK hKne f) 0 := by
  intro K hK hKne
  obtain ⟨f, hf_ne, hforth⟩ := exists_nonzero_orthogonal_malmquistTakenakaSystem hd (fun _ ↦ P)
  have hPeq : lessGreedyPoly hK hKne f = fun _ ↦ P :=
    funext fun n ↦ Set.mem_singleton_iff.mp (lessGreedyPoly_mem hK hKne f n)
  have hcoeff : ∀ n : ℕ, lessGreedyCoeff hK hKne f n = 0 := fun n ↦ by
    rw [lessGreedyCoeff, hPeq]
    exact inner_eq_zero_symm.mp (hforth n)
  refine ⟨f, hf_ne, hcoeff, ?_, ?_⟩
  · have h0 : lessGreedyNormalizedTerm hK hKne f = 0 :=
      funext fun n ↦ by simp [lessGreedyNormalizedTerm, hcoeff n]
    rw [h0]; exact hasSum_zero
  · have h0 : lessGreedyLiteralTerm hK hKne f = 0 :=
      funext fun n ↦ by simp [lessGreedyLiteralTerm, hcoeff n]
    rw [h0]; exact hasSum_zero

private theorem blaschkeSubspace_orthogonal_eq_span_of_deg_one (P : AdmissiblePoly 1)
    (hdeg : polyMultiDeg P.poly 0 = 1) :
    (blaschkeSubspace P)ᗮ = ℂ ∙ ((nu P : ℂ) • invPolyElem P) := by
  obtain ⟨a, _, ha_bounds, hP_eq, _, hB⟩ := admissiblePoly_one_factorization P
  let a0 : ℂ := a ⟨0, by omega⟩
  have ha0_pos : 0 < ‖a0‖ := (ha_bounds ⟨0, by omega⟩).1
  have ha0_lt : ‖a0‖ < 1 := (ha_bounds ⟨0, by omega⟩).2
  have ha0_ne : a0 ≠ 0 := norm_pos_iff.mp ha0_pos
  let c : ℂ := MvPolynomial.eval 0 P.poly
  have hc_ne : c ≠ 0 := P.eval_zero_ne_zero
  let Q : AdmissiblePoly 1 := mobiusPoly a0 ha0_lt ha0_ne
  have huniv : (Finset.univ : Finset (Fin (polyMultiDeg P.poly 0))) = {⟨0, by omega⟩} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_singleton, Fin.ext_iff, true_iff]; omega
  have hPQ : P.poly = MvPolynomial.C c * Q.poly := by
    rw [hP_eq, mobiusPoly_poly, huniv, Finset.prod_singleton]
  have hB_eq : ∀ z ∈ polydiskSet 1, blaschkeFun P z = (conj c / c) * blaschkeFun Q z := by
    intro z hz
    have hden : ∀ j : Fin (polyMultiDeg P.poly 0), 1 - conj (a j) * z 0 ≠ 0 := fun j h0 ↦ by
      have hlt : ‖conj (a j) * z 0‖ < 1 := by
        rw [norm_mul, Complex.norm_conj]
        calc ‖a j‖ * ‖z 0‖ < 1 * 1 :=
              mul_lt_mul'' (ha_bounds j).2 ((mem_polydiskSet_iff.mp hz) 0)
                (norm_nonneg _) (norm_nonneg _)
          _ = 1 := one_mul 1
      rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
    have hBz := (hB z hden).2
    rw [huniv, Finset.prod_singleton] at hBz
    rw [hBz, blaschkeFun_mobiusPoly, mobiusFun_apply]
  have hu_ne : conj c / c ≠ 0 :=
    div_ne_zero ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hc_ne) hc_ne
  have hmul_eq : blaschkeMulOp P = (conj c / c) • blaschkeMulOp Q := by
    refine ContinuousLinearMap.ext fun g ↦
      sub_eq_zero.mp (eq_zero_of_forall_evalPolydisk_eq_zero fun z hz ↦ ?_)
    rw [evalPolydisk_sub, smul_apply, evalPolydisk_smul,
      evalPolydisk_blaschkeMulOp _ _ hz, evalPolydisk_blaschkeMulOp _ _ hz, hB_eq z hz]
    ring
  have hsub_eq : blaschkeSubspace P = blaschkeSubspace Q := by
    ext v; simp only [mem_blaschkeSubspace_iff, hmul_eq, smul_apply]
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨(conj c / c) • g, map_smul _ _ _⟩
    · rintro ⟨g, rfl⟩
      refine ⟨(conj c / c)⁻¹ • g, ?_⟩
      rw [map_smul, smul_smul, mul_inv_cancel₀ hu_ne, one_smul]
  have hinv_eq : invPolyElem P = c⁻¹ • invPolyElem Q := by
    refine sub_eq_zero.mp (eq_zero_of_forall_evalPolydisk_eq_zero fun z hz ↦ ?_)
    rw [evalPolydisk_sub, evalPolydisk_smul, evalPolydisk_invPolyElem P hz,
      evalPolydisk_invPolyElem Q hz, hPQ, map_mul, MvPolynomial.eval_C]
    have hQz : MvPolynomial.eval z Q.poly ≠ 0 := Q.no_zero_polydisk z hz
    field_simp [hc_ne, hQz]; ring
  have hspan_Q : (blaschkeSubspace Q)ᗮ = ℂ ∙ ((nu Q : ℂ) • invPolyElem Q) :=
    blaschkeSubspace_mobiusPoly_orthogonal_eq_span a0 ha0_lt ha0_ne
  rw [hsub_eq, hspan_Q, hinv_eq, smul_smul]
  have hnu_P_ne : (nu P : ℂ) ≠ 0 := by exact_mod_cast (nu_pos P).ne'
  have hnu_Q_ne : (nu Q : ℂ) ≠ 0 := by exact_mod_cast (nu_pos Q).ne'
  ext v; simp only [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t * (nu Q : ℂ) * ((nu P : ℂ) * c⁻¹)⁻¹, ?_⟩
    rw [smul_smul, smul_smul]; congr 1
    field_simp [hnu_P_ne, hc_ne]
  · rintro ⟨t, rfl⟩
    refine ⟨t * ((nu P : ℂ) * c⁻¹) * (nu Q : ℂ)⁻¹, ?_⟩
    rw [smul_smul, smul_smul]; congr 1
    field_simp [hnu_Q_ne]

/-- Section 6.3 1D completeness remark: for `d = 1` and any `P ∈ 𝒫_1` of degree `1`,
taking `K = {P}` yields a complete orthonormal Malmquist–Takenaka basis of `H²_1`, so the
normalized less-greedy series `∑_{n ≥ 0} a_n (ν(P)/P) B^n` converges unconditionally in `H²_1`
to `f` for every `f ∈ H²_1`. -/
theorem lessGreedy_singleton_oneD_complete (P : AdmissiblePoly 1)
    (hdeg : polyMultiDeg P.poly 0 = 1) (f : HardyPolydisk 1) :
    let K : Set (AdmissiblePoly 1) := {P}
    let hK : @IsCompact _ (admissiblePolyStratifiedTopology 1) K :=
      @isCompact_singleton _ (admissiblePolyStratifiedTopology 1) P
    let hKne : K.Nonempty := Set.singleton_nonempty P
    HasSum (lessGreedyNormalizedTerm hK hKne f) f := by
  intro K hK hKne
  have hPeq : lessGreedyPoly hK hKne f = fun _ ↦ P :=
    funext fun n ↦ Set.mem_singleton_iff.mp (lessGreedyPoly_mem hK hKne f n)
  have hdiv : ¬ Summable (fun _ : ℕ ↦ 1 - ‖alpha P‖) :=
    not_summable_of_range_subset_compact hK (fun _ ↦ Set.mem_singleton P)
  have hfirst := firstUnwinding_hasSum (fun _ ↦ P) hdiv f
  have hterm : lessGreedyNormalizedTerm hK hKne f = firstUnwindingTerm (fun _ ↦ P) f := by
    funext n
    let e : HardyPolydisk 1 := (nu P : ℂ) • invPolyElem P
    have he_norm : ‖e‖ = 1 := norm_coe_nu_smul_invPolyElem P
    have hspan : (blaschkeSubspace P)ᗮ = ℂ ∙ e :=
      blaschkeSubspace_orthogonal_eq_span_of_deg_one P hdeg
    have hpiece : firstUnwindingPiece (fun _ ↦ P) f n =
        ⟪e, firstUnwindingRem (fun _ ↦ P) f n⟫_ℂ • e := by
      have hmem : firstUnwindingPiece (fun _ ↦ P) f n ∈ ℂ ∙ e := by
        rw [← hspan, firstUnwindingPiece_def]; exact Submodule.starProjection_apply_mem _ _
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      have hc_eq : c = ⟪e, firstUnwindingRem (fun _ ↦ P) f n⟫_ℂ := by
        have h1 : ⟪e, firstUnwindingPiece (fun _ ↦ P) f n⟫_ℂ = c := by
          rw [← hc, inner_smul_right, inner_self_eq_norm_sq_to_K, he_norm]; simp
        have h2 : ⟪e, firstUnwindingRem (fun _ ↦ P) f n -
            firstUnwindingPiece (fun _ ↦ P) f n⟫_ℂ = 0 := by
          have he_orth : e ∈ (blaschkeSubspace P)ᗮ := by
            rw [hspan]; exact Submodule.mem_span_singleton_self e
          have hrem_B : firstUnwindingRem (fun _ ↦ P) f n -
              firstUnwindingPiece (fun _ ↦ P) f n ∈ blaschkeSubspace P := by
            rw [firstUnwindingPiece_def, Submodule.starProjection_orthogonal_val, sub_sub_cancel]
            exact Submodule.starProjection_apply_mem _ _
          exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp he_orth _ hrem_B)
        rw [inner_sub_right, sub_eq_zero] at h2
        rw [← h1, h2]
      rw [← hc, hc_eq]
    have hcoeff : lessGreedyCoeff hK hKne f n = ⟪e, firstUnwindingRem (fun _ ↦ P) f n⟫_ℂ := by
      rw [lessGreedyCoeff, hPeq, malmquistTakenakaSystem_apply]
      have htele := firstUnwinding_telescoping (fun _ ↦ P) f n
      conv_lhs => rw [htele]
      rw [inner_add_right, inner_sum]
      have hsum0 : ∑ j ∈ Finset.range n,
          ⟪partialBlaschkeOp (fun _ ↦ P) n e, firstUnwindingTerm (fun _ ↦ P) f j⟫_ℂ = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hlt : j < n := Finset.mem_range.mp hj
        exact (Submodule.mem_orthogonal _ _).mp
          (firstUnwindingTerm_mem_orthogonal_succ (fun _ ↦ P) f j) _
          (partialBlaschkeSubspace_antitone (fun _ ↦ P) (Nat.succ_le_of_lt hlt)
            ((mem_partialBlaschkeSubspace_iff (fun _ ↦ P) n _).mpr ⟨e, rfl⟩))
      rw [hsum0, zero_add, inner_partialBlaschkeOp]
    rw [lessGreedyNormalizedTerm, hcoeff, hPeq, malmquistTakenakaSystem_apply,
      firstUnwindingTerm_def, hpiece, map_smul]
    dsimp only [e]
    rw [map_smul, map_smul]
  rwa [hterm]

/-- Counterexample showing that the literal Section 6.3 line 472 series `S = ∑ a_n (B_n / P_n)`
omits the normalization factor `ν(P_n)`: for `d = 1`, `P(z) = 1 - (1/2) z`, `K = {P}`, `f = 1`,
the literal series converges to `(ν(P))⁻¹ • 1 = (2 / √3) • 1 ≠ 1`. -/
theorem counterexample_lessGreedy_literal_missing_nu :
    let a : ℂ := 1 / 2
    let ha : ‖a‖ < 1 := by simp [a]; norm_num
    let hne : a ≠ 0 := by simp [a]
    let P : AdmissiblePoly 1 := mobiusPoly a ha hne
    let K : Set (AdmissiblePoly 1) := {P}
    let hK : @IsCompact _ (admissiblePolyStratifiedTopology 1) K :=
      @isCompact_singleton _ (admissiblePolyStratifiedTopology 1) P
    let hKne : K.Nonempty := Set.singleton_nonempty P
    let f : HardyPolydisk 1 := HardyMultidisk.constVec (Fin 1) 1
    HasSum (lessGreedyLiteralTerm hK hKne f) ((((nu P)⁻¹ : ℝ) : ℂ) • f) ∧
      ((((nu P)⁻¹ : ℝ) : ℂ) • f) ≠ f := by
  intro a ha hne P K hK hKne f
  have hPeq : lessGreedyPoly hK hKne f = fun _ ↦ P :=
    funext fun n ↦ Set.mem_singleton_iff.mp (lessGreedyPoly_mem hK hKne f n)
  have hdegP : polyMultiDeg P.poly 0 = 1 := by
    rw [polyMultiDeg_apply, mobiusPoly_poly]
    have hconj : conj a ≠ 0 := by simp [a]
    have hle : (1 - MvPolynomial.C (conj a) * MvPolynomial.X (0 : Fin 1)).degreeOf 0 ≤ 1 := by
      have hrew : (1 - MvPolynomial.C (conj a) * MvPolynomial.X (0 : Fin 1) :
          MvPolynomial (Fin 1) ℂ) =
          1 + MvPolynomial.C (-conj a) * MvPolynomial.X (0 : Fin 1) := by
        simp [sub_eq_add_neg]
      rw [hrew]
      refine le_trans (MvPolynomial.degreeOf_add_le 0 _ _) (max_le ?_ ?_)
      · simp
      · exact le_trans (MvPolynomial.degreeOf_mul_le 0 _ _)
          (by rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; simp)
    have hge : 1 ≤ (1 - MvPolynomial.C (conj a) * MvPolynomial.X (0 : Fin 1)).degreeOf 0 := by
      have hmem : Finsupp.single (0 : Fin 1) 1 ∈
          (1 - MvPolynomial.C (conj a) * MvPolynomial.X (0 : Fin 1)).support := by
        rw [MvPolynomial.mem_support_iff]
        have hc : (1 - MvPolynomial.C (conj a) * MvPolynomial.X (0 : Fin 1)).coeff
            (Finsupp.single (0 : Fin 1) 1) = -conj a := by
          rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
            show (1 : MvPolynomial (Fin 1) ℂ) = MvPolynomial.C 1 from (map_one _).symm,
            MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          have hne0 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
            have := congrArg (fun g : Fin 1 →₀ ℕ ↦ g 0) h; simp at this
          simp [hne0]
        rw [hc]; exact neg_ne_zero.mpr hconj
      simpa using MvPolynomial.le_degreeOf_of_mem_support 0 hmem
    omega
  have hnorm_sum := lessGreedy_singleton_oneD_complete P hdegP f
  have hnu_pos : 0 < nu P := nu_pos P
  have hnu_ne : (nu P : ℂ) ≠ 0 := by exact_mod_cast hnu_pos.ne'
  have hrel : lessGreedyLiteralTerm hK hKne f =
      fun n ↦ (((nu P)⁻¹ : ℝ) : ℂ) • lessGreedyNormalizedTerm hK hKne f n := funext fun n ↦ by
    rw [lessGreedyLiteralTerm, lessGreedyNormalizedTerm, hPeq, malmquistTakenakaSystem_apply,
      map_smul, smul_smul, smul_smul]
    have hmul : (((nu P)⁻¹ : ℝ) : ℂ) * lessGreedyCoeff hK hKne f n * (nu P : ℂ) =
        lessGreedyCoeff hK hKne f n := by
      calc (((nu P)⁻¹ : ℝ) : ℂ) * lessGreedyCoeff hK hKne f n * (nu P : ℂ)
          = ((((nu P)⁻¹ : ℝ) : ℂ) * (nu P : ℂ)) * lessGreedyCoeff hK hKne f n := by ring
        _ = 1 * lessGreedyCoeff hK hKne f n := by
          congr 1; push_cast; exact inv_mul_cancel₀ hnu_ne
        _ = lessGreedyCoeff hK hKne f n := one_mul _
    rw [hmul]
  have hlit_sum : HasSum (lessGreedyLiteralTerm hK hKne f) ((((nu P)⁻¹ : ℝ) : ℂ) • f) := by
    rw [hrel]
    exact hnorm_sum.const_smul ((((nu P)⁻¹ : ℝ) : ℂ))
  have hne_f : ((((nu P)⁻¹ : ℝ) : ℂ) • f) ≠ f := by
    intro heq
    have h0 := congrArg (fun v ↦ evalPolydisk v 0) heq
    have hf0 : evalPolydisk f 0 = 1 := by
      rw [evalPolydisk_of_mem _ (zero_mem_polydiskSet 1)]
      exact HardyMultidisk.evalAt_constVec _ _ 1
    rw [evalPolydisk_smul, hf0, mul_one] at h0
    have hnu1 : (nu P)⁻¹ = 1 := by exact_mod_cast h0
    have hnu_eq : nu P = 1 := inv_eq_one.mp hnu1
    have hnu_val : nu P = Real.sqrt (3 / 4) := by
      rw [nu_mobiusPoly a ha hne]
      simp only [a]; norm_num
    rw [hnu_val] at hnu_eq
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hnu_eq
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact ⟨hlit_sum, hne_f⟩

end Papers.arxiv_2603_07258
