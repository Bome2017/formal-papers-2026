module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan A. Aledo, Concepción Domínguez, Juan
   de Dios Jaime-Alcántara, Mercedes Landete, "Uncovering latent consensus in heterogeneous
   populations: The Mixture Linear Ordering Problem", arXiv:2605.14596,
   https://arxiv.org/abs/2605.14596. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries and Problem Definition for the Mixture Linear Ordering Problem

Formalization of Section 2 of *Uncovering latent consensus in heterogeneous populations: The
Mixture Linear Ordering Problem* (Aledo, Domínguez, Jaime-Alcántara, Landete, `arXiv:2605.14596`).

## Main declarations

- **Normalized preference matrices**: `IsNormalizedPrefMatrix`, `uniformPrefMatrix`,
  `isNormalizedPrefMatrix_uniformPrefMatrix`, `IsNormalizedPrefMatrix.convex_combination`,
  `IsNormalizedPrefMatrix.of_sum_mul`.
- **Classical Linear Ordering Problem**: `lopScore`, `revPerm`, `permPrecedence`,
  `sum_offDiag_mul_permPrecedence_eq_lopScore`, `IsLOPBinaryOrder`,
  `IsLOPBinaryOrder.existsUnique_perm`, `IsLOPBinaryOrder.toPerm`, `IsUpperLOPBinaryOrder`,
  `upperToFullOrder`, `IsUpperLOPBinaryOrder.existsUnique_perm`, `lopBinaryObj`, `lopOptVal`,
  `exists_perm_lopScore_eq_lopOptVal`, `sSup_lopBinaryObj_eq_lopOptVal`.
- **Mixture Linear Ordering Problem ($\mathrm{MLOP}_g$)**: `IsSimplexWeight`, `MLOPSolution`,
  `IsMLOPFeasible`, `mlopObj`, `mlopOptVal`, `IsMLOPOptimal`, `exists_isMLOPFeasible`,
  `bddAbove_mlopObj`, `mlopOptVal_one_eq_lopOptVal`.
- **Monotonicity in the number of groups**: `mlopSolutionExtend`, `mlopOptVal_le_succ`,
  `mlopOptVal_mono`, `lopOptVal_le_mlopOptVal`.
- **Running examples**: `exampleLOPMatrix`, `lopOptVal_exampleLOPMatrix`,
  `example2Latent1`, `example2Latent2`, `example2MLOPSolution`,
  `lopOptVal_lt_mlopOptVal_two_exampleLOPMatrix`, `example3Latent1`, `example3Latent2`,
  `example3Latent3`, `example3MLOPSolution`, `isMLOPOptimal_example3MLOPSolution`,
  `mlopOptVal_ge_three_exampleLOPMatrix`.

## Source correspondence

- `\label{sec:prob_def}`: normalized preference matrices, LOP value `f(\sigma, C)`, and binary
  formulation `\label{model:LOP}`, together with upper-triangular
  transitivity `\eqref{cons:transitivity3_1}`–`\eqref{cons:binary3}` (`IsUpperLOPBinaryOrder`).
- `\label{ex:LOP}`: `exampleLOPMatrix`, `lopScore_id_exampleLOPMatrix`,
  `lopOptVal_exampleLOPMatrix`.
- Section 2.1 two-group example: `example2Latent1`, `example2Latent2`, `example2MLOPSolution`,
  `lopOptVal_lt_mlopOptVal_two_exampleLOPMatrix`.
- Section 2.2 ($\mathrm{MLOP}_g$) and `\label{lem:creciente}`: `IsSimplexWeight`,
  `MLOPSolution`, `IsMLOPFeasible`, `mlopObj`, `mlopOptVal`, `IsMLOPOptimal`,
  `mlopSolutionExtend`, `mlopOptVal_le_succ`.
- Section 2.2 three-group tournament example: `example3Latent1`, `example3Latent2`,
  `example3Latent3`, `example3MLOPSolution`, `isMLOPOptimal_example3MLOPSolution`,
  `mlopOptVal_ge_three_exampleLOPMatrix`.

## Formalization Notes

- Section 2.1 (motivating two-group decomposition, line 322 of `main.tex`): the displayed weighted
  sum $0.9 \cdot \tfrac{50}{9} + 0.1 \cdot 6$ is written as $5.4$ ($27 / 5$), whereas the exact
  value is $5.6$ ($28 / 5$; see `mlopObj_example2MLOPSolution` and
  `mlopObj_example2MLOPSolution_ne`). The strict improvement over the classical LOP optimum ($5$)
  holds unchanged (`lopOptVal_lt_mlopOptVal_two_exampleLOPMatrix`).
-/

@[expose] public section

namespace Papers.arxiv_2605_14596

open Finset

/-! ### Normalized preference matrices -/

section NormalizedPrefMatrix

/-- A square matrix `C` of size `n × n` is a normalized preference matrix if all off-diagonal
entries are nonnegative and complementary off-diagonal entries sum to `1`. -/
def IsNormalizedPrefMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ r s : Fin n, r ≠ s → 0 ≤ C r s) ∧ (∀ r s : Fin n, r ≠ s → C r s + C s r = 1)

/-- Definitional unfolding of `IsNormalizedPrefMatrix`. -/
theorem isNormalizedPrefMatrix_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    IsNormalizedPrefMatrix C =
      ((∀ r s : Fin n, r ≠ s → 0 ≤ C r s) ∧ (∀ r s : Fin n, r ≠ s → C r s + C s r = 1)) :=
  rfl

/-- Characterization of `IsNormalizedPrefMatrix`. -/
@[simp, grind =]
lemma isNormalizedPrefMatrix_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} :
    IsNormalizedPrefMatrix C ↔
      (∀ r s : Fin n, r ≠ s → 0 ≤ C r s) ∧ (∀ r s : Fin n, r ≠ s → C r s + C s r = 1) :=
  Iff.rfl

lemma IsNormalizedPrefMatrix.nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) {r s : Fin n} (hrs : r ≠ s) : 0 ≤ C r s :=
  hC.1 r s hrs

lemma IsNormalizedPrefMatrix.add_symm {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) {r s : Fin n} (hrs : r ≠ s) : C r s + C s r = 1 :=
  hC.2 r s hrs

lemma IsNormalizedPrefMatrix.le_one {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) {r s : Fin n} (hrs : r ≠ s) : C r s ≤ 1 := by
  have h1 : 0 ≤ C s r := hC.nonneg hrs.symm
  have h2 : C r s + C s r = 1 := hC.add_symm hrs
  linarith

lemma IsNormalizedPrefMatrix.symm_eq_one_sub {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) {r s : Fin n} (hrs : r ≠ s) : C s r = 1 - C r s := by
  linarith [hC.add_symm hrs]

/-- A convex combination of normalized preference matrices (matching off-diagonal entries) is a
normalized preference matrix. -/
theorem IsNormalizedPrefMatrix.of_sum_mul {n g : ℕ} {ω : Fin g → ℝ}
    {C : Fin g → Matrix (Fin n) (Fin n) ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hω_nonneg : ∀ i : Fin g, 0 ≤ ω i) (hω_sum : ∑ i : Fin g, ω i = 1)
    (hC : ∀ i : Fin g, IsNormalizedPrefMatrix (C i))
    (hM : ∀ r s : Fin n, r ≠ s → M r s = ∑ i : Fin g, ω i * C i r s) :
    IsNormalizedPrefMatrix M := by
  refine ⟨fun r s hrs ↦ ?_, fun r s hrs ↦ ?_⟩
  · rw [hM r s hrs]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω_nonneg i) ((hC i).nonneg hrs)
  · rw [hM r s hrs, hM s r hrs.symm, ← Finset.sum_add_distrib]
    calc
      ∑ i : Fin g, (ω i * C i r s + ω i * C i s r)
        = ∑ i : Fin g, ω i * (C i r s + C i s r) := by
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin g, ω i * 1 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [(hC i).add_symm hrs]
      _ = 1 := by simpa using hω_sum

/-- A convex combination `∑ i, ω i • C i` of normalized preference matrices is a normalized
preference matrix. -/
theorem IsNormalizedPrefMatrix.convex_combination {n g : ℕ} {ω : Fin g → ℝ}
    {C : Fin g → Matrix (Fin n) (Fin n) ℝ} (hω_nonneg : ∀ i : Fin g, 0 ≤ ω i)
    (hω_sum : ∑ i : Fin g, ω i = 1) (hC : ∀ i : Fin g, IsNormalizedPrefMatrix (C i)) :
    IsNormalizedPrefMatrix (∑ i : Fin g, ω i • C i) :=
  IsNormalizedPrefMatrix.of_sum_mul hω_nonneg hω_sum hC fun r s _ ↦ by
    simp [Matrix.sum_apply, smul_eq_mul]

/-- The uniform preference matrix of size `n × n`, with `0` on the diagonal and `1 / 2` off the
diagonal. -/
noncomputable def uniformPrefMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r s ↦ if r = s then 0 else (1 / 2 : ℝ)

/-- Definitional unfolding of `uniformPrefMatrix`. -/
theorem uniformPrefMatrix_def (n : ℕ) :
    uniformPrefMatrix n = Matrix.of fun r s ↦ if r = s then 0 else (1 / 2 : ℝ) := rfl

/-- Entrywise evaluation of `uniformPrefMatrix`. -/
@[simp, grind =]
lemma uniformPrefMatrix_apply (n : ℕ) (r s : Fin n) :
    uniformPrefMatrix n r s = if r = s then 0 else (1 / 2 : ℝ) := rfl

lemma uniformPrefMatrix_diag (n : ℕ) (r : Fin n) : uniformPrefMatrix n r r = 0 := by simp

lemma uniformPrefMatrix_offDiag {n : ℕ} {r s : Fin n} (hrs : r ≠ s) :
    uniformPrefMatrix n r s = 1 / 2 := by simp [hrs]

/-- `uniformPrefMatrix n` is a normalized preference matrix for every `n : ℕ`. -/
theorem isNormalizedPrefMatrix_uniformPrefMatrix (n : ℕ) :
    IsNormalizedPrefMatrix (uniformPrefMatrix n) := by
  refine ⟨fun r s hrs ↦ ?_, fun r s hrs ↦ ?_⟩
  · simp [hrs]
  · simp [hrs, hrs.symm]
    norm_num

end NormalizedPrefMatrix

/-! ### Classical Linear Ordering Problem (LOP) -/

section LOP

/-- The LOP objective value `f(σ, C)` of a permutation `σ` (where `σ k` is the item in position
`k`) with respect to preference matrix `C`. -/
def lopScore {n : ℕ} (σ : Equiv.Perm (Fin n)) (C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), C (σ r) (σ s)

/-- Definitional unfolding of `lopScore`. -/
theorem lopScore_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (C : Matrix (Fin n) (Fin n) ℝ) :
    lopScore σ C = ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), C (σ r) (σ s) := rfl

lemma lopScore_congr {n : ℕ} {C₁ C₂ : Matrix (Fin n) (Fin n) ℝ} (σ : Equiv.Perm (Fin n))
    (hC : ∀ r s : Fin n, r ≠ s → C₁ r s = C₂ r s) :
    lopScore σ C₁ = lopScore σ C₂ := by
  simp only [lopScore_def]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  have hrs : r < s := (Finset.mem_filter.mp hs).2
  exact hC (σ r) (σ s) (fun h ↦ hrs.ne (σ.injective h))

/-- The number of strictly upper-triangular pairs `(r, s)` with `r < s` in `Fin n` is
`n.choose 2`. -/
lemma sum_card_filter_lt_eq_choose_two (n : ℕ) :
    (∑ r : Fin n, (Finset.univ.filter (fun s : Fin n ↦ r < s)).card) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (Finset.univ.filter (fun s : Fin (n + 1) ↦ (0 : Fin (n + 1)) < s)).card = n := by
      have hsub : Finset.univ.filter (fun s : Fin (n + 1) ↦ (0 : Fin (n + 1)) < s) =
          Finset.univ.image Fin.succ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hs
          exact Fin.exists_succ_eq.mpr hs.ne'
        · rintro ⟨j, rfl⟩
          exact Fin.succ_pos j
      rw [hsub, Finset.card_image_of_injective _ (Fin.succ_injective n), Finset.card_fin]
    have hrest :
        (∑ i : Fin n, (Finset.univ.filter (fun s : Fin (n + 1) ↦ i.succ < s)).card) =
          ∑ i : Fin n, (Finset.univ.filter (fun s : Fin n ↦ i < s)).card := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : Finset.univ.filter (fun s : Fin (n + 1) ↦ i.succ < s) =
          (Finset.univ.filter (fun s : Fin n ↦ i < s)).image Fin.succ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hs
          have hsne : s ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i.succ) hs).ne'
          obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hsne
          refine ⟨j, ?_, hj⟩
          rw [← hj] at hs
          exact Fin.succ_lt_succ_iff.mp hs
        · rintro ⟨j, hj, rfl⟩
          exact Fin.succ_lt_succ_iff.mpr hj
      rw [hsub, Finset.card_image_of_injective _ (Fin.succ_injective n)]
    rw [h0, hrest, ih, Nat.choose_succ_succ, Nat.choose_one_right]

private lemma card_upperPairFinset_eq_choose_two (n : ℕ) :
    (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).card = n.choose 2 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [← Finset.card_filter]
  exact sum_card_filter_lt_eq_choose_two n

/-- The LOP score of any permutation on a normalized preference matrix is nonnegative. -/
theorem lopScore_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsNormalizedPrefMatrix C)
    (σ : Equiv.Perm (Fin n)) : 0 ≤ lopScore σ C := by
  rw [lopScore_def]
  refine Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s hs ↦ ?_
  have hrs : r < s := (Finset.mem_filter.mp hs).2
  exact hC.nonneg fun h ↦ hrs.ne (σ.injective h)

/-- The LOP score of any permutation on a normalized preference matrix is at most `n.choose 2`. -/
theorem lopScore_le_choose_two {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) (σ : Equiv.Perm (Fin n)) :
    lopScore σ C ≤ (n.choose 2 : ℝ) := by
  rw [lopScore_def]
  have hle :
      (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r < s), C (σ r) (σ s)) ≤
        ∑ r : Fin n, ∑ _s ∈ Finset.univ.filter (fun s ↦ r < s), (1 : ℝ) := by
    refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s hs ↦ ?_
    have hrs : r < s := (Finset.mem_filter.mp hs).2
    exact hC.le_one fun h ↦ hrs.ne (σ.injective h)
  refine hle.trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  norm_cast
  exact sum_card_filter_lt_eq_choose_two n

/-- Order-reversing permutation on `Fin n`. -/
def revPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

@[simp]
lemma revPerm_apply (n : ℕ) (k : Fin n) : revPerm n k = Fin.rev k := rfl

@[simp]
lemma revPerm_symm (n : ℕ) : (revPerm n).symm = revPerm n := rfl

private lemma lopScore_eq_sum_upperPairs {n : ℕ} (σ : Equiv.Perm (Fin n))
    (C : Matrix (Fin n) (Fin n) ℝ) :
    lopScore σ C =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), C (σ p.1) (σ p.2) := by
  rw [lopScore_def]
  simp_rw [Finset.sum_filter]
  rw [← Fintype.sum_prod_type' (fun r s ↦ if r < s then C (σ r) (σ s) else 0)]

/-- Reversing a permutation `σ` yields complementary LOP score summing to `n.choose 2`. -/
theorem lopScore_add_symm_perm {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) (σ : Equiv.Perm (Fin n)) :
    lopScore σ C + lopScore (σ * revPerm n) C = (n.choose 2 : ℝ) := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  have h1 : lopScore σ C = ∑ p ∈ S, C (σ p.1) (σ p.2) := lopScore_eq_sum_upperPairs σ C
  have h2 : lopScore (σ * revPerm n) C = ∑ p ∈ S, C (σ p.2) (σ p.1) := by
    rw [lopScore_eq_sum_upperPairs]
    refine Finset.sum_bij (fun p _ ↦ (Fin.rev p.2, Fin.rev p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact Fin.rev_lt_rev.mpr hp
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.rev_injective h.2) (Fin.rev_injective h.1)
    · intro q hq
      refine ⟨(Fin.rev q.2, Fin.rev q.1), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact Fin.rev_lt_rev.mpr hq
      · simp
    · intro p _
      simp [Equiv.Perm.mul_apply]
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hsum : ∑ p ∈ S, (C (σ p.1) (σ p.2) + C (σ p.2) (σ p.1)) = ∑ _p ∈ S, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    exact hC.add_symm fun h ↦ hlt.ne (σ.injective h)
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
  norm_cast
  exact card_upperPairFinset_eq_choose_two n

/-- Binary precedence matrix induced by a permutation `σ`: entry `(r, s)` is `1` if item `r`
precedes item `s` in `σ` (`σ.symm r < σ.symm s`) and `0` otherwise. -/
def permPrecedence {n : ℕ} (σ : Equiv.Perm (Fin n)) (r s : Fin n) : ℝ :=
  if σ.symm r < σ.symm s then 1 else 0

/-- Definitional unfolding of `permPrecedence`. -/
theorem permPrecedence_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (r s : Fin n) :
    permPrecedence σ r s = if σ.symm r < σ.symm s then 1 else 0 := rfl

@[simp, grind =]
lemma permPrecedence_self {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin n) :
    permPrecedence σ r r = 0 := by simp [permPrecedence_def]

lemma permPrecedence_apply_of_lt {n : ℕ} {σ : Equiv.Perm (Fin n)} {r s : Fin n}
    (h : σ.symm r < σ.symm s) : permPrecedence σ r s = 1 := by
  simp [permPrecedence_def, h]

lemma permPrecedence_apply_of_gt {n : ℕ} {σ : Equiv.Perm (Fin n)} {r s : Fin n}
    (h : σ.symm s ≤ σ.symm r) : permPrecedence σ r s = 0 := by
  simp [permPrecedence_def, not_lt_of_ge h]

lemma permPrecedence_add_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) {r s : Fin n} (hrs : r ≠ s) :
    permPrecedence σ r s + permPrecedence σ s r = 1 := by
  have hne : σ.symm r ≠ σ.symm s := fun h ↦ hrs (σ.symm.injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · simp [permPrecedence_def, h, not_lt_of_gt h]
  · simp [permPrecedence_def, h, not_lt_of_gt h]

lemma permPrecedence_eq_zero_or_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (r s : Fin n) :
    permPrecedence σ r s = 0 ∨ permPrecedence σ r s = 1 := by
  by_cases h : σ.symm r < σ.symm s
  · right; simp [permPrecedence_def, h]
  · left; simp [permPrecedence_def, h]

/-- Expressing `lopScore σ C` in terms of binary precedence variables. -/
theorem sum_offDiag_mul_permPrecedence_eq_lopScore {n : ℕ} (σ : Equiv.Perm (Fin n))
    (C : Matrix (Fin n) (Fin n) ℝ) :
    ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s), C r s * permPrecedence σ r s =
      lopScore σ C := by
  rw [lopScore_def]
  have houter :
      (∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s), C r s * permPrecedence σ r s) =
        ∑ r' : Fin n,
          ∑ s ∈ Finset.univ.filter (fun s ↦ σ r' ≠ s), C (σ r') s * permPrecedence σ (σ r') s :=
    (Equiv.sum_comp σ _).symm
  rw [houter]
  refine Finset.sum_congr rfl fun r' _ ↦ ?_
  have hinner :
      (∑ s ∈ Finset.univ.filter (fun s ↦ σ r' ≠ s),
          C (σ r') s * permPrecedence σ (σ r') s) =
        ∑ s' ∈ Finset.univ.filter (fun s' ↦ r' ≠ s'),
          C (σ r') (σ s') * permPrecedence σ (σ r') (σ s') := by
    refine Finset.sum_bij (fun s _ ↦ σ.symm s) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      intro h
      apply hs
      simpa using congrArg σ h
    · intro s₁ _ s₂ _ h
      exact σ.symm.injective h
    · intro s' hs'
      refine ⟨σ s', ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs' ⊢
      exact fun h ↦ hs' (σ.injective h)
    · intro s _
      simp
  rw [hinner]
  have hsplit :
      (∑ s' ∈ Finset.univ.filter (fun s' ↦ r' ≠ s'),
          C (σ r') (σ s') * permPrecedence σ (σ r') (σ s')) =
        ∑ s' ∈ Finset.univ.filter (fun s' ↦ r' ≠ s'),
          if r' < s' then C (σ r') (σ s') else 0 := by
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    by_cases hlt : r' < s'
    · simp [permPrecedence_def, hlt]
    · simp [permPrecedence_def, hlt]
  rw [hsplit, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

/-- Classical binary integer-programming constraints for a linear order on `Fin n`:
comparability (`x r s + x s r = 1` for `r < s`), 3-cycle elimination, and `{0, 1}` integrality. -/
def IsLOPBinaryOrder {n : ℕ} (x : Fin n → Fin n → ℝ) : Prop :=
  (∀ r s : Fin n, r < s → x r s + x s r = 1) ∧
  (∀ r s t : Fin n, r < s → r < t → s ≠ t → x r s + x s t + x t r ≤ 2) ∧
  (∀ r s : Fin n, r ≠ s → x r s = 0 ∨ x r s = 1)

/-- Definitional unfolding of `IsLOPBinaryOrder`. -/
theorem isLOPBinaryOrder_def {n : ℕ} (x : Fin n → Fin n → ℝ) :
    IsLOPBinaryOrder x =
      ((∀ r s : Fin n, r < s → x r s + x s r = 1) ∧
      (∀ r s t : Fin n, r < s → r < t → s ≠ t → x r s + x s t + x t r ≤ 2) ∧
      (∀ r s : Fin n, r ≠ s → x r s = 0 ∨ x r s = 1)) := rfl

/-- Characterization of `IsLOPBinaryOrder`. -/
@[simp, grind =]
lemma isLOPBinaryOrder_iff {n : ℕ} {x : Fin n → Fin n → ℝ} :
    IsLOPBinaryOrder x ↔
      (∀ r s : Fin n, r < s → x r s + x s r = 1) ∧
      (∀ r s t : Fin n, r < s → r < t → s ≠ t → x r s + x s t + x t r ≤ 2) ∧
      (∀ r s : Fin n, r ≠ s → x r s = 0 ∨ x r s = 1) := Iff.rfl

/-- Every permutation binary precedence matrix satisfies `IsLOPBinaryOrder`. -/
theorem isLOPBinaryOrder_permPrecedence {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsLOPBinaryOrder (permPrecedence σ) := by
  refine ⟨fun r s hrs ↦ permPrecedence_add_swap σ hrs.ne, ?_, fun r s _ ↦
    permPrecedence_eq_zero_or_one σ r s⟩
  intro r s t hrs hrt hst
  by_cases h1 : σ.symm r < σ.symm s <;>
    by_cases h2 : σ.symm s < σ.symm t <;>
    by_cases h3 : σ.symm t < σ.symm r
  · exact absurd (h1.trans (h2.trans h3)) (lt_irrefl _)
  all_goals simp [permPrecedence_def, h1, h2, h3]
  all_goals norm_num

lemma IsLOPBinaryOrder.add_symm {n : ℕ} {x : Fin n → Fin n → ℝ} (hx : IsLOPBinaryOrder x)
    {r s : Fin n} (hrs : r ≠ s) : x r s + x s r = 1 := by
  rcases lt_or_gt_of_ne hrs with h | h
  · exact hx.1 r s h
  · rw [add_comm]; exact hx.1 s r h

lemma IsLOPBinaryOrder.zero_or_one {n : ℕ} {x : Fin n → Fin n → ℝ} (hx : IsLOPBinaryOrder x)
    {r s : Fin n} (hrs : r ≠ s) : x r s = 0 ∨ x r s = 1 :=
  hx.2.2 r s hrs

lemma IsLOPBinaryOrder.three_cycle_le_two {n : ℕ} {x : Fin n → Fin n → ℝ}
    (hx : IsLOPBinaryOrder x) {r s t : Fin n} (hrs : r ≠ s) (hst : s ≠ t) (hrt : r ≠ t) :
    x r s + x s t + x t r ≤ 2 := by
  rcases lt_or_gt_of_ne hrs with h_rs | h_sr
  · rcases lt_or_gt_of_ne hrt with h_rt | h_tr
    · exact hx.2.1 r s t h_rs h_rt hst
    · have h1 := hx.2.1 t r s h_tr (h_tr.trans h_rs) hrs
      linarith
  · rcases lt_or_gt_of_ne hst with h_st | h_ts
    · have h1 := hx.2.1 s t r h_st h_sr hrt.symm
      linarith
    · have h1 := hx.2.1 t r s (h_ts.trans h_sr) h_ts hrs
      linarith

lemma IsLOPBinaryOrder.trans {n : ℕ} {x : Fin n → Fin n → ℝ} (hx : IsLOPBinaryOrder x)
    {r s t : Fin n} (hrs : r ≠ s) (hst : s ≠ t) (hrt : r ≠ t)
    (h1 : x r s = 1) (h2 : x s t = 1) : x r t = 1 := by
  have hcyc := hx.three_cycle_le_two hrs hst hrt
  have htr_le : x t r ≤ 0 := by linarith
  have htr_eq : x t r = 0 := by
    rcases hx.zero_or_one hrt.symm with h0 | h1'
    · exact h0
    · linarith
  linarith [hx.add_symm hrt]

private lemma card_filter_lt_perm_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin n) :
    (Finset.univ.filter (fun s : Fin n ↦ σ.symm s < σ.symm r)).card = (σ.symm r).val := by
  have himg : Finset.univ.filter (fun s : Fin n ↦ σ.symm s < σ.symm r) =
      (Finset.univ.filter (fun k : Fin n ↦ k < σ.symm r)).image σ := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h ↦ ⟨σ.symm s, h, by simp⟩, by rintro ⟨k, hk, rfl⟩; simpa using hk⟩
  rw [himg, Finset.card_image_of_injective _ σ.injective]
  have hsub : Finset.univ.filter (fun k : Fin n ↦ k < σ.symm r) = Finset.Iio (σ.symm r) := by
    ext k; simp
  rw [hsub, Fin.card_Iio]

/-- Every binary vector satisfying `IsLOPBinaryOrder` corresponds to a unique permutation `σ`
such that `x r s = permPrecedence σ r s` for all `r ≠ s`. -/
theorem IsLOPBinaryOrder.existsUnique_perm {n : ℕ} {x : Fin n → Fin n → ℝ}
    (hx : IsLOPBinaryOrder x) :
    ∃! σ : Equiv.Perm (Fin n), ∀ r s : Fin n, r ≠ s → x r s = permPrecedence σ r s := by
  classical
  let rank : Fin n → ℕ := fun r ↦ (Finset.univ.filter (fun s : Fin n ↦ s ≠ r ∧ x s r = 1)).card
  have hrank_lt : ∀ r : Fin n, rank r < n := by
    intro r
    have hsub : Finset.univ.filter (fun s : Fin n ↦ s ≠ r ∧ x s r = 1) ⊆ Finset.univ.erase r := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact Finset.mem_erase.mpr ⟨hs.1, Finset.mem_univ s⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin] at hcard
    have hn_pos : 0 < n := Fin.pos r
    dsimp only [rank]
    omega
  have hrank_mono : ∀ {r s : Fin n}, r ≠ s → x r s = 1 → rank r < rank s := by
    intro r s hrs hxrs
    have hsub : Finset.univ.filter (fun u : Fin n ↦ u ≠ r ∧ x u r = 1) ⊂
        Finset.univ.filter (fun u : Fin n ↦ u ≠ s ∧ x u s = 1) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨r, ?_, ?_⟩
        · simp [hrs, hxrs]
        · simp
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        have hus : u ≠ s := by
          intro hEq
          subst hEq
          have hadd := hx.add_symm hrs
          linarith
        exact ⟨hus, hx.trans hu.1 hrs hus hu.2 hxrs⟩
    exact Finset.card_lt_card hsub
  let τFun : Fin n → Fin n := fun r ↦ ⟨rank r, hrank_lt r⟩
  have hτ_inj : Function.Injective τFun := by
    intro r s hrs
    by_contra hne
    rcases hx.zero_or_one hne with h0 | h1
    · have hsr : x s r = 1 := by linarith [hx.add_symm hne]
      have hlt : rank s < rank r := hrank_mono (Ne.symm hne) hsr
      have hval : rank r = rank s := congrArg Fin.val hrs
      omega
    · have hlt : rank r < rank s := hrank_mono hne h1
      have hval : rank r = rank s := congrArg Fin.val hrs
      omega
  have hτ_bij : Function.Bijective τFun :=
    (Fintype.bijective_iff_injective_and_card τFun).mpr ⟨hτ_inj, rfl⟩
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective τFun hτ_bij
  let σ : Equiv.Perm (Fin n) := τ.symm
  have hσ_spec : ∀ r s : Fin n, r ≠ s → x r s = permPrecedence σ r s := by
    intro r s hrs
    have hsymm : ∀ a : Fin n, σ.symm a = τFun a := fun a ↦ by simp [σ, τ]
    rcases hx.zero_or_one hrs with h0 | h1
    · have hsr : x s r = 1 := by linarith [hx.add_symm hrs]
      have hlt : σ.symm s < σ.symm r := by
        rw [hsymm s, hsymm r]
        exact hrank_mono hrs.symm hsr
      rw [h0, permPrecedence_apply_of_gt (le_of_lt hlt)]
    · have hlt : σ.symm r < σ.symm s := by
        rw [hsymm r, hsymm s]
        exact hrank_mono hrs h1
      rw [h1, permPrecedence_apply_of_lt hlt]
  refine ⟨σ, hσ_spec, ?_⟩
  intro σ' hσ'
  have hsymm_eq : ∀ r : Fin n, (σ'.symm r).val = (σ.symm r).val := by
    intro r
    rw [← card_filter_lt_perm_eq σ' r, ← card_filter_lt_perm_eq σ r]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hsr : s = r
    · subst hsr; simp
    · have heq : permPrecedence σ' s r = permPrecedence σ s r := by
        linarith [hσ' s r hsr, hσ_spec s r hsr]
      simp only [permPrecedence_def] at heq
      constructor <;> intro hlt
      · by_contra hnot
        simp [hlt, hnot] at heq
      · by_contra hnot
        simp [hlt, hnot] at heq
  exact Equiv.symm_bijective.injective (by ext r; exact hsymm_eq r)

/-- The unique permutation extracted from a binary precedence matrix satisfying
`IsLOPBinaryOrder`. -/
noncomputable def IsLOPBinaryOrder.toPerm {n : ℕ} {x : Fin n → Fin n → ℝ}
    (hx : IsLOPBinaryOrder x) : Equiv.Perm (Fin n) :=
  Classical.choose hx.existsUnique_perm

@[simp]
lemma IsLOPBinaryOrder.permPrecedence_toPerm {n : ℕ} {x : Fin n → Fin n → ℝ}
    (hx : IsLOPBinaryOrder x) {r s : Fin n} (hrs : r ≠ s) :
    permPrecedence hx.toPerm r s = x r s :=
  ((Classical.choose_spec hx.existsUnique_perm).1 r s hrs).symm

@[simp]
lemma IsLOPBinaryOrder.toPerm_permPrecedence {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (isLOPBinaryOrder_permPrecedence σ).toPerm = σ := by
  symm
  exact (Classical.choose_spec (isLOPBinaryOrder_permPrecedence σ).existsUnique_perm).2 σ
    fun _ _ _ ↦ rfl

/-- Compact upper-triangular binary order constraints (`r < s < t` transitivity inequalities and
`{0, 1}` integrality on `r < s`). -/
def IsUpperLOPBinaryOrder {n : ℕ} (x : Fin n → Fin n → ℝ) : Prop :=
  (∀ r s t : Fin n, r < s → s < t → x r s + x s t - x r t ≤ 1) ∧
  (∀ r s t : Fin n, r < s → s < t → 0 ≤ x r s + x s t - x r t) ∧
  (∀ r s : Fin n, r < s → x r s = 0 ∨ x r s = 1)

/-- Definitional unfolding of `IsUpperLOPBinaryOrder`. -/
theorem isUpperLOPBinaryOrder_def {n : ℕ} (x : Fin n → Fin n → ℝ) :
    IsUpperLOPBinaryOrder x =
      ((∀ r s t : Fin n, r < s → s < t → x r s + x s t - x r t ≤ 1) ∧
      (∀ r s t : Fin n, r < s → s < t → 0 ≤ x r s + x s t - x r t) ∧
      (∀ r s : Fin n, r < s → x r s = 0 ∨ x r s = 1)) := rfl

/-- Characterization of `IsUpperLOPBinaryOrder`. -/
@[simp, grind =]
lemma isUpperLOPBinaryOrder_iff {n : ℕ} {x : Fin n → Fin n → ℝ} :
    IsUpperLOPBinaryOrder x ↔
      (∀ r s t : Fin n, r < s → s < t → x r s + x s t - x r t ≤ 1) ∧
      (∀ r s t : Fin n, r < s → s < t → 0 ≤ x r s + x s t - x r t) ∧
      (∀ r s : Fin n, r < s → x r s = 0 ∨ x r s = 1) := Iff.rfl

/-- Every full binary linear order restricts to an upper-triangular binary linear order. -/
theorem IsLOPBinaryOrder.toUpper {n : ℕ} {x : Fin n → Fin n → ℝ} (hx : IsLOPBinaryOrder x) :
    IsUpperLOPBinaryOrder x := by
  refine ⟨fun r s t hrs hst ↦ ?_, fun r s t hrs hst ↦ ?_, fun r s hrs ↦ hx.zero_or_one hrs.ne⟩
  · have h1 := hx.2.1 r s t hrs (hrs.trans hst) hst.ne
    have h2 := hx.1 r t (hrs.trans hst)
    linarith
  · have h1 := hx.2.1 r t s (hrs.trans hst) hrs hst.ne.symm
    have h2 := hx.1 r s hrs
    have h3 := hx.1 s t hst
    linarith

/-- Every permutation binary precedence matrix satisfies `IsUpperLOPBinaryOrder`. -/
theorem isUpperLOPBinaryOrder_permPrecedence {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsUpperLOPBinaryOrder (permPrecedence σ) :=
  (isLOPBinaryOrder_permPrecedence σ).toUpper

/-- Extending upper-triangular entries `x r s` (`r < s`) to a full matrix via `1 - x s r` for
`s < r` and `0` on the diagonal. -/
def upperToFullOrder {n : ℕ} (x : Fin n → Fin n → ℝ) (r s : Fin n) : ℝ :=
  if r < s then x r s else if s < r then 1 - x s r else 0

/-- Definitional unfolding of `upperToFullOrder`. -/
theorem upperToFullOrder_def {n : ℕ} (x : Fin n → Fin n → ℝ) (r s : Fin n) :
    upperToFullOrder x r s = if r < s then x r s else if s < r then 1 - x s r else 0 := rfl

@[simp]
lemma upperToFullOrder_self {n : ℕ} (x : Fin n → Fin n → ℝ) (r : Fin n) :
    upperToFullOrder x r r = 0 := by simp [upperToFullOrder_def]

lemma upperToFullOrder_of_lt {n : ℕ} (x : Fin n → Fin n → ℝ) {r s : Fin n} (hrs : r < s) :
    upperToFullOrder x r s = x r s := by simp [upperToFullOrder_def, hrs]

lemma upperToFullOrder_of_gt {n : ℕ} (x : Fin n → Fin n → ℝ) {r s : Fin n} (hsr : s < r) :
    upperToFullOrder x r s = 1 - x s r := by
  simp [upperToFullOrder_def, hsr, not_lt_of_gt hsr]

/-- Extending an upper-triangular binary order via `upperToFullOrder` yields a full
`IsLOPBinaryOrder`. -/
theorem isLOPBinaryOrder_upperToFullOrder {n : ℕ} {x : Fin n → Fin n → ℝ}
    (hx : IsUpperLOPBinaryOrder x) : IsLOPBinaryOrder (upperToFullOrder x) := by
  refine ⟨fun r s hrs ↦ ?_, fun r s t hrs hrt hst ↦ ?_, fun r s hrs ↦ ?_⟩
  · rw [upperToFullOrder_of_lt x hrs, upperToFullOrder_of_gt x hrs]
    ring
  · rcases lt_or_gt_of_ne hst with hst_lt | hts_lt
    · rw [upperToFullOrder_of_lt x hrs, upperToFullOrder_of_lt x hst_lt,
        upperToFullOrder_of_gt x hrt]
      linarith [hx.1 r s t hrs hst_lt]
    · rw [upperToFullOrder_of_lt x hrs, upperToFullOrder_of_gt x hts_lt,
        upperToFullOrder_of_gt x hrt]
      linarith [hx.2.1 r t s hrt hts_lt]
  · rcases lt_or_gt_of_ne hrs with hlt | hgt
    · rw [upperToFullOrder_of_lt x hlt]
      exact hx.2.2 r s hlt
    · rw [upperToFullOrder_of_gt x hgt]
      rcases hx.2.2 s r hgt with h0 | h1
      · right; linarith
      · left; linarith

/-- Every upper-triangular binary vector satisfying `IsUpperLOPBinaryOrder` agrees on `r < s`
with `permPrecedence σ` for a unique permutation `σ`. -/
theorem IsUpperLOPBinaryOrder.existsUnique_perm {n : ℕ} {x : Fin n → Fin n → ℝ}
    (hx : IsUpperLOPBinaryOrder x) :
    ∃! σ : Equiv.Perm (Fin n), ∀ r s : Fin n, r < s → x r s = permPrecedence σ r s := by
  obtain ⟨σ, hσ, huniq⟩ := (isLOPBinaryOrder_upperToFullOrder hx).existsUnique_perm
  refine ⟨σ, fun r s hrs ↦ ?_, fun σ' hσ' ↦ huniq σ' fun r s hrs ↦ ?_⟩
  · simpa [upperToFullOrder_of_lt x hrs] using hσ r s hrs.ne
  · rcases lt_or_gt_of_ne hrs with hlt | hgt
    · rw [upperToFullOrder_of_lt x hlt]
      exact hσ' r s hlt
    · rw [upperToFullOrder_of_gt x hgt, hσ' s r hgt]
      linarith [permPrecedence_add_swap σ' hgt.ne]

/-- The unique permutation extracted from an upper-triangular binary order satisfying
`IsUpperLOPBinaryOrder`. -/
noncomputable def IsUpperLOPBinaryOrder.toPerm {n : ℕ} {x : Fin n → Fin n → ℝ}
    (hx : IsUpperLOPBinaryOrder x) : Equiv.Perm (Fin n) :=
  Classical.choose hx.existsUnique_perm

@[simp]
lemma IsUpperLOPBinaryOrder.permPrecedence_toPerm {n : ℕ} {x : Fin n → Fin n → ℝ}
    (hx : IsUpperLOPBinaryOrder x) {r s : Fin n} (hrs : r < s) :
    permPrecedence hx.toPerm r s = x r s :=
  ((Classical.choose_spec hx.existsUnique_perm).1 r s hrs).symm

/-- The binary IP objective value of the classical LOP on preference matrix `C`. -/
def lopBinaryObj {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Fin n → ℝ) : ℝ :=
  ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s), C r s * x r s

/-- Definitional unfolding of `lopBinaryObj`. -/
theorem lopBinaryObj_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → Fin n → ℝ) :
    lopBinaryObj C x =
      ∑ r : Fin n, ∑ s ∈ Finset.univ.filter (fun s ↦ r ≠ s), C r s * x r s := rfl

lemma lopBinaryObj_permPrecedence {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) : lopBinaryObj C (permPrecedence σ) = lopScore σ C := by
  rw [lopBinaryObj_def]
  exact sum_offDiag_mul_permPrecedence_eq_lopScore σ C

/-- The optimal objective value of the classical Linear Ordering Problem on `C`. -/
noncomputable def lopOptVal {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (Set.range fun σ : Equiv.Perm (Fin n) ↦ lopScore σ C)

/-- Definitional unfolding of `lopOptVal`. -/
theorem lopOptVal_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    lopOptVal C = sSup (Set.range fun σ : Equiv.Perm (Fin n) ↦ lopScore σ C) := rfl

lemma bddAbove_range_lopScore {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove (Set.range fun σ : Equiv.Perm (Fin n) ↦ lopScore σ C) :=
  (Set.finite_range _).bddAbove

lemma lopScore_le_lopOptVal {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    lopScore σ C ≤ lopOptVal C := by
  rw [lopOptVal_def]
  exact le_csSup (bddAbove_range_lopScore C) ⟨σ, rfl⟩

/-- Since `Equiv.Perm (Fin n)` is finite and nonempty, the optimal LOP value `lopOptVal C` is
attained by some permutation `σ`. -/
theorem exists_perm_lopScore_eq_lopOptVal {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    ∃ σ : Equiv.Perm (Fin n), lopScore σ C = lopOptVal C := by
  classical
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty := ⟨Equiv.refl (Fin n), by simp⟩
  obtain ⟨σ, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun σ ↦ lopScore σ C) hne
  refine ⟨σ, le_antisymm (lopScore_le_lopOptVal C σ) ?_⟩
  rw [lopOptVal_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro y ⟨τ, rfl⟩
  exact hmax τ (Finset.mem_univ τ)

lemma lopOptVal_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : IsNormalizedPrefMatrix C) :
    0 ≤ lopOptVal C :=
  (lopScore_nonneg hC (Equiv.refl (Fin n))).trans (lopScore_le_lopOptVal C _)

lemma lopOptVal_le_choose_two {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) : lopOptVal C ≤ (n.choose 2 : ℝ) := by
  obtain ⟨σ, hσ⟩ := exists_perm_lopScore_eq_lopOptVal C
  rw [← hσ]
  exact lopScore_le_choose_two hC σ

lemma lopBinaryObj_le_lopOptVal {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    {x : Fin n → Fin n → ℝ} (hx : IsLOPBinaryOrder x) :
    lopBinaryObj C x ≤ lopOptVal C := by
  have heq : lopBinaryObj C x = lopScore hx.toPerm C := by
    rw [← lopBinaryObj_permPrecedence C hx.toPerm, lopBinaryObj_def, lopBinaryObj_def]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s hs ↦ ?_
    have hrs : r ≠ s := (Finset.mem_filter.mp hs).2
    rw [hx.permPrecedence_toPerm hrs]
  rw [heq]
  exact lopScore_le_lopOptVal C hx.toPerm

/-- Equivalence between the permutation formulation and the binary IP formulation of the LOP. -/
theorem sSup_lopBinaryObj_eq_lopOptVal {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    sSup (lopBinaryObj C '' {x : Fin n → Fin n → ℝ | IsLOPBinaryOrder x}) = lopOptVal C := by
  have hne : (lopBinaryObj C '' {x : Fin n → Fin n → ℝ | IsLOPBinaryOrder x}).Nonempty :=
    ⟨lopBinaryObj C (permPrecedence (Equiv.refl (Fin n))),
      ⟨permPrecedence (Equiv.refl (Fin n)), isLOPBinaryOrder_permPrecedence _, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro y ⟨x, hx, rfl⟩
    exact lopBinaryObj_le_lopOptVal C hx
  · rw [lopOptVal_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro y ⟨σ, rfl⟩
    refine le_csSup ?_ ⟨permPrecedence σ, isLOPBinaryOrder_permPrecedence σ,
      lopBinaryObj_permPrecedence C σ⟩
    exact ⟨lopOptVal C, fun z hz ↦ by
      rcases hz with ⟨x, hx, rfl⟩
      exact lopBinaryObj_le_lopOptVal C hx⟩

end LOP

/-! ### Simplex weights and Mixture Linear Ordering Problem (MLOP_g) -/

section MLOP

/-- Nonnegative weights on `Fin g` summing to `1`. -/
def IsSimplexWeight {g : ℕ} (ω : Fin g → ℝ) : Prop :=
  (∀ i : Fin g, 0 ≤ ω i) ∧ ∑ i : Fin g, ω i = 1

/-- Definitional unfolding of `IsSimplexWeight`. -/
theorem isSimplexWeight_def {g : ℕ} (ω : Fin g → ℝ) :
    IsSimplexWeight ω = ((∀ i : Fin g, 0 ≤ ω i) ∧ ∑ i : Fin g, ω i = 1) := rfl

/-- Characterization of `IsSimplexWeight`. -/
@[simp, grind =]
lemma isSimplexWeight_iff {g : ℕ} {ω : Fin g → ℝ} :
    IsSimplexWeight ω ↔ (∀ i : Fin g, 0 ≤ ω i) ∧ ∑ i : Fin g, ω i = 1 := Iff.rfl

lemma IsSimplexWeight.nonneg {g : ℕ} {ω : Fin g → ℝ} (hω : IsSimplexWeight ω) (i : Fin g) :
    0 ≤ ω i :=
  hω.1 i

lemma IsSimplexWeight.sum_eq_one {g : ℕ} {ω : Fin g → ℝ} (hω : IsSimplexWeight ω) :
    ∑ i : Fin g, ω i = 1 :=
  hω.2

lemma IsSimplexWeight.le_one {g : ℕ} {ω : Fin g → ℝ} (hω : IsSimplexWeight ω) (i : Fin g) :
    ω i ≤ 1 := by
  have hle : ω i ≤ ∑ j : Fin g, ω j :=
    Finset.single_le_sum (fun j _ ↦ hω.nonneg j) (Finset.mem_univ i)
  linarith [hω.sum_eq_one]

lemma IsSimplexWeight.pos_g {g : ℕ} {ω : Fin g → ℝ} (hω : IsSimplexWeight ω) : 0 < g := by
  by_contra h0
  have hg : g = 0 := by omega
  subst hg
  have hsum := hω.sum_eq_one
  simp at hsum

/-- A candidate solution to the Mixture Linear Ordering Problem $\mathrm{MLOP}_g$ on `n` items
with `g` latent groups, consisting of group permutations `σ`, group weights `ω`, and latent
preference matrices `latent`. -/
@[ext]
structure MLOPSolution (n g : ℕ) where
  /-- Linear order assigned to each latent group. -/
  σ : Fin g → Equiv.Perm (Fin n)
  /-- Relative weight assigned to each latent group. -/
  ω : Fin g → ℝ
  /-- Latent preference matrix associated with each group. -/
  latent : Fin g → Matrix (Fin n) (Fin n) ℝ

/-- Feasibility predicate for `sol : MLOPSolution n g` with respect to observed normalized
preference matrix `C`: `sol.ω` is a simplex weight, each `sol.latent i` is a normalized preference
matrix, and their `sol.ω`-weighted combination reproduces `C` off the diagonal. -/
def IsMLOPFeasible {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (sol : MLOPSolution n g) : Prop :=
  IsSimplexWeight sol.ω ∧
  (∀ i : Fin g, IsNormalizedPrefMatrix (sol.latent i)) ∧
  (∀ r s : Fin n, r ≠ s → C r s = ∑ i : Fin g, sol.ω i * sol.latent i r s)

/-- Definitional unfolding of `IsMLOPFeasible`. -/
theorem isMLOPFeasible_def {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (sol : MLOPSolution n g) :
    IsMLOPFeasible C sol =
      (IsSimplexWeight sol.ω ∧
      (∀ i : Fin g, IsNormalizedPrefMatrix (sol.latent i)) ∧
      (∀ r s : Fin n, r ≠ s → C r s = ∑ i : Fin g, sol.ω i * sol.latent i r s)) := rfl

/-- Characterization of `IsMLOPFeasible`. -/
@[simp, grind =]
lemma isMLOPFeasible_iff {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {sol : MLOPSolution n g} :
    IsMLOPFeasible C sol ↔
      IsSimplexWeight sol.ω ∧
      (∀ i : Fin g, IsNormalizedPrefMatrix (sol.latent i)) ∧
      (∀ r s : Fin n, r ≠ s → C r s = ∑ i : Fin g, sol.ω i * sol.latent i r s) := Iff.rfl

lemma IsMLOPFeasible.isSimplexWeight {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {sol : MLOPSolution n g} (h : IsMLOPFeasible C sol) : IsSimplexWeight sol.ω :=
  h.1

lemma IsMLOPFeasible.isNormalizedPrefMatrix_latent {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {sol : MLOPSolution n g} (h : IsMLOPFeasible C sol) (i : Fin g) :
    IsNormalizedPrefMatrix (sol.latent i) :=
  h.2.1 i

lemma IsMLOPFeasible.mixture_eq {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {sol : MLOPSolution n g} (h : IsMLOPFeasible C sol) {r s : Fin n} (hrs : r ≠ s) :
    C r s = ∑ i : Fin g, sol.ω i * sol.latent i r s :=
  h.2.2 r s hrs

lemma IsMLOPFeasible.pos_g {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {sol : MLOPSolution n g} (h : IsMLOPFeasible C sol) : 0 < g :=
  h.isSimplexWeight.pos_g

/-- The objective value `F(σ, C, ω) = ∑ i, ω i * f(σ i, C i)` of an $\mathrm{MLOP}_g$
solution. -/
def mlopObj {n g : ℕ} (sol : MLOPSolution n g) : ℝ :=
  ∑ i : Fin g, sol.ω i * lopScore (sol.σ i) (sol.latent i)

/-- Definitional unfolding of `mlopObj`. -/
theorem mlopObj_def {n g : ℕ} (sol : MLOPSolution n g) :
    mlopObj sol = ∑ i : Fin g, sol.ω i * lopScore (sol.σ i) (sol.latent i) := rfl

@[simp]
lemma mlopObj_mk {n g : ℕ} (σ : Fin g → Equiv.Perm (Fin n)) (ω : Fin g → ℝ)
    (latent : Fin g → Matrix (Fin n) (Fin n) ℝ) :
    mlopObj ⟨σ, ω, latent⟩ = ∑ i : Fin g, ω i * lopScore (σ i) (latent i) := rfl

lemma mlopObj_nonneg {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {sol : MLOPSolution n g}
    (h : IsMLOPFeasible C sol) : 0 ≤ mlopObj sol := by
  rw [mlopObj_def]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (h.isSimplexWeight.nonneg i) (lopScore_nonneg (h.isNormalizedPrefMatrix_latent i) _)

lemma mlopObj_le_choose_two {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {sol : MLOPSolution n g}
    (h : IsMLOPFeasible C sol) : mlopObj sol ≤ (n.choose 2 : ℝ) := by
  rw [mlopObj_def]
  calc
    ∑ i : Fin g, sol.ω i * lopScore (sol.σ i) (sol.latent i)
      ≤ ∑ i : Fin g, sol.ω i * (n.choose 2 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_
          (h.isSimplexWeight.nonneg i)
        exact lopScore_le_choose_two (h.isNormalizedPrefMatrix_latent i) (sol.σ i)
    _ = (∑ i : Fin g, sol.ω i) * (n.choose 2 : ℝ) := by rw [← Finset.sum_mul]
    _ = (n.choose 2 : ℝ) := by rw [h.isSimplexWeight.sum_eq_one, one_mul]

/-- Every normalized preference matrix `C` admits a feasible $\mathrm{MLOP}_g$ solution for any
`g ≥ 1` (by concentrating all weight on group `0`). -/
theorem exists_isMLOPFeasible {n g : ℕ} (hg : 1 ≤ g) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) : ∃ sol : MLOPSolution n g, IsMLOPFeasible C sol := by
  have hgpos : 0 < g := by omega
  let i0 : Fin g := ⟨0, hgpos⟩
  refine ⟨⟨fun _ ↦ Equiv.refl (Fin n), fun i ↦ if i = i0 then 1 else 0,
    fun i ↦ if i = i0 then C else uniformPrefMatrix n⟩, ?_⟩
  refine ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_, fun r s _ ↦ ?_⟩
  · dsimp; split_ifs <;> norm_num
  · dsimp; simp [Finset.sum_ite_eq']
  · dsimp; split_ifs
    · exact hC
    · exact isNormalizedPrefMatrix_uniformPrefMatrix n
  · dsimp; simp [Finset.sum_ite_eq']

/-- The set of feasible $\mathrm{MLOP}_g$ objective values is bounded above. -/
theorem bddAbove_mlopObj {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove (mlopObj '' {sol : MLOPSolution n g | IsMLOPFeasible C sol}) := by
  refine ⟨(n.choose 2 : ℝ), ?_⟩
  rintro y ⟨sol, hsol, rfl⟩
  exact mlopObj_le_choose_two hsol

/-- The optimal objective value of $\mathrm{MLOP}_g$ on `C`. -/
noncomputable def mlopOptVal {n : ℕ} (g : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (mlopObj '' {sol : MLOPSolution n g | IsMLOPFeasible C sol})

/-- Definitional unfolding of `mlopOptVal`. -/
theorem mlopOptVal_def {n : ℕ} (g : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) :
    mlopOptVal g C = sSup (mlopObj '' {sol : MLOPSolution n g | IsMLOPFeasible C sol}) := rfl

/-- Optimality predicate for an $\mathrm{MLOP}_g$ solution `sol` on `C`. -/
def IsMLOPOptimal {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (sol : MLOPSolution n g) : Prop :=
  IsMLOPFeasible C sol ∧
  ∀ sol' : MLOPSolution n g, IsMLOPFeasible C sol' → mlopObj sol' ≤ mlopObj sol

/-- Definitional unfolding of `IsMLOPOptimal`. -/
theorem isMLOPOptimal_def {n g : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (sol : MLOPSolution n g) :
    IsMLOPOptimal C sol =
      (IsMLOPFeasible C sol ∧
      ∀ sol' : MLOPSolution n g, IsMLOPFeasible C sol' → mlopObj sol' ≤ mlopObj sol) := rfl

/-- Characterization of `IsMLOPOptimal`. -/
@[simp, grind =]
lemma isMLOPOptimal_iff {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {sol : MLOPSolution n g} :
    IsMLOPOptimal C sol ↔
      IsMLOPFeasible C sol ∧
      ∀ sol' : MLOPSolution n g, IsMLOPFeasible C sol' → mlopObj sol' ≤ mlopObj sol := Iff.rfl

lemma mlopObj_le_mlopOptVal {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {sol : MLOPSolution n g}
    (h : IsMLOPFeasible C sol) : mlopObj sol ≤ mlopOptVal g C := by
  rw [mlopOptVal_def]
  exact le_csSup (bddAbove_mlopObj C) ⟨sol, h, rfl⟩

/-- Any optimal $\mathrm{MLOP}_g$ solution attains `mlopOptVal g C`. -/
theorem IsMLOPOptimal.mlopObj_eq_mlopOptVal {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {sol : MLOPSolution n g} (hopt : IsMLOPOptimal C sol) : mlopObj sol = mlopOptVal g C := by
  refine le_antisymm (mlopObj_le_mlopOptVal hopt.1) ?_
  rw [mlopOptVal_def]
  refine csSup_le ⟨mlopObj sol, sol, hopt.1, rfl⟩ ?_
  rintro y ⟨sol', hsol', rfl⟩
  exact hopt.2 sol' hsol'

lemma mlopOptVal_le_choose_two {n g : ℕ} (hg : 1 ≤ g) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) : mlopOptVal g C ≤ (n.choose 2 : ℝ) := by
  obtain ⟨sol, hsol⟩ := exists_isMLOPFeasible hg hC
  rw [mlopOptVal_def]
  refine csSup_le ⟨mlopObj sol, sol, hsol, rfl⟩ ?_
  rintro y ⟨sol', hsol', rfl⟩
  exact mlopObj_le_choose_two hsol'

/-- With a single group (`g = 1`), $\mathrm{MLOP}_1$ coincides with the classical LOP. -/
theorem mlopOptVal_one_eq_lopOptVal {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsNormalizedPrefMatrix C) : mlopOptVal 1 C = lopOptVal C := by
  obtain ⟨sol0, hsol0⟩ := exists_isMLOPFeasible (le_refl 1) hC
  refine le_antisymm ?_ ?_
  · rw [mlopOptVal_def]
    refine csSup_le ⟨mlopObj sol0, sol0, hsol0, rfl⟩ ?_
    rintro y ⟨sol, hsol, rfl⟩
    have hw0 : sol.ω 0 = 1 := by
      have hsum := hsol.isSimplexWeight.sum_eq_one
      simpa using hsum
    have hlat : ∀ r s : Fin n, r ≠ s → sol.latent 0 r s = C r s := by
      intro r s hrs
      have hmix := hsol.mixture_eq hrs
      simpa [hw0] using hmix.symm
    have hobj : mlopObj sol = lopScore (sol.σ 0) C := by
      rw [mlopObj_def]
      simp only [Fin.sum_univ_one, hw0, one_mul]
      exact lopScore_congr (sol.σ 0) hlat
    rw [hobj]
    exact lopScore_le_lopOptVal C (sol.σ 0)
  · rw [lopOptVal_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro y ⟨σ, rfl⟩
    let sol : MLOPSolution n 1 := ⟨fun _ ↦ σ, fun _ ↦ 1, fun _ ↦ C⟩
    have hfeas : IsMLOPFeasible C sol := by
      refine ⟨⟨fun _ ↦ by norm_num, ?_⟩, fun _ ↦ hC, fun r s _ ↦ ?_⟩
      · dsimp [sol]; simp
      · dsimp [sol]; simp
    have hobj : mlopObj sol = lopScore σ C := by simp [mlopObj_def, sol]
    dsimp only
    rw [← hobj]
    exact mlopObj_le_mlopOptVal hfeas

end MLOP

/-! ### Monotonicity of MLOP_g in the number of groups -/

section Monotonicity

/-- Extends an $\mathrm{MLOP}_g$ solution to $\mathrm{MLOP}_{g+1}$ by appending a new group with
weight `0`, identity order, and `uniformPrefMatrix n`. -/
noncomputable def mlopSolutionExtend {n g : ℕ} (sol : MLOPSolution n g) :
    MLOPSolution n (g + 1) where
  σ := Fin.snoc sol.σ (Equiv.refl (Fin n))
  ω := Fin.snoc sol.ω 0
  latent := Fin.snoc sol.latent (uniformPrefMatrix n)

/-- Definitional unfolding of `mlopSolutionExtend`. -/
theorem mlopSolutionExtend_def {n g : ℕ} (sol : MLOPSolution n g) :
    mlopSolutionExtend sol =
      ⟨Fin.snoc sol.σ (Equiv.refl (Fin n)), Fin.snoc sol.ω 0,
        Fin.snoc sol.latent (uniformPrefMatrix n)⟩ := rfl

/-- Extending a feasible $\mathrm{MLOP}_g$ solution preserves feasibility. -/
theorem isMLOPFeasible_mlopSolutionExtend {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {sol : MLOPSolution n g} (h : IsMLOPFeasible C sol) :
    IsMLOPFeasible C (mlopSolutionExtend sol) := by
  refine ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_, fun r s hrs ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [mlopSolutionExtend_def]
    · simpa [mlopSolutionExtend_def] using h.isSimplexWeight.nonneg j
  · rw [mlopSolutionExtend_def, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, add_zero]
    exact h.isSimplexWeight.sum_eq_one
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [mlopSolutionExtend_def] using isNormalizedPrefMatrix_uniformPrefMatrix n
    · simpa [mlopSolutionExtend_def] using h.isNormalizedPrefMatrix_latent j
  · rw [mlopSolutionExtend_def, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
    exact h.mixture_eq hrs

/-- Extending an $\mathrm{MLOP}_g$ solution preserves its objective value. -/
@[simp]
theorem mlopObj_mlopSolutionExtend {n g : ℕ} (sol : MLOPSolution n g) :
    mlopObj (mlopSolutionExtend sol) = mlopObj sol := by
  rw [mlopObj_def, mlopObj_def, mlopSolutionExtend_def, Fin.sum_univ_castSucc]
  simp

/-- For every `g ≥ 1`, the optimal value of $\mathrm{MLOP}_g$ is at most that of
$\mathrm{MLOP}_{g+1}$. -/
theorem mlopOptVal_le_succ {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hg : 1 ≤ g)
    (hC : IsNormalizedPrefMatrix C) : mlopOptVal g C ≤ mlopOptVal (g + 1) C := by
  obtain ⟨sol0, hsol0⟩ := exists_isMLOPFeasible hg hC
  rw [mlopOptVal_def]
  refine csSup_le ⟨mlopObj sol0, sol0, hsol0, rfl⟩ ?_
  rintro y ⟨sol, hsol, rfl⟩
  rw [← mlopObj_mlopSolutionExtend sol]
  exact mlopObj_le_mlopOptVal (isMLOPFeasible_mlopSolutionExtend hsol)

/-- Monotonicity of `mlopOptVal g C` for `1 ≤ g₁ ≤ g₂`. -/
theorem mlopOptVal_mono {n g₁ g₂ : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hg₁ : 1 ≤ g₁)
    (hg : g₁ ≤ g₂) (hC : IsNormalizedPrefMatrix C) : mlopOptVal g₁ C ≤ mlopOptVal g₂ C := by
  induction hg with
  | refl => exact le_rfl
  | @step m hm ih => exact ih.trans (mlopOptVal_le_succ (hg₁.trans hm) hC)

/-- For every `g ≥ 1`, the classical LOP optimum is bounded above by the $\mathrm{MLOP}_g$
optimum. -/
theorem lopOptVal_le_mlopOptVal {n g : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hg : 1 ≤ g)
    (hC : IsNormalizedPrefMatrix C) : lopOptVal C ≤ mlopOptVal g C := by
  rw [← mlopOptVal_one_eq_lopOptVal hC]
  exact mlopOptVal_mono (le_refl 1) hg hC

end Monotonicity

/-! ### Running examples -/

section Examples

/-- The `4 × 4` observed preference matrix from the running example. -/
noncomputable def exampleLOPMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r s ↦
    if r = s then 0
    else if (r = 1 ∧ s = 2) ∨ (r = 2 ∧ s = 1) then 1 / 2
    else if r < s then 9 / 10
    else 1 / 10

/-- Definitional unfolding of `exampleLOPMatrix`. -/
theorem exampleLOPMatrix_def :
    exampleLOPMatrix = Matrix.of fun r s ↦
      if r = s then 0
      else if (r = 1 ∧ s = 2) ∨ (r = 2 ∧ s = 1) then 1 / 2
      else if r < s then 9 / 10
      else 1 / 10 := rfl

lemma isNormalizedPrefMatrix_exampleLOPMatrix : IsNormalizedPrefMatrix exampleLOPMatrix := by
  refine ⟨fun r s hrs ↦ ?_, fun r s hrs ↦ ?_⟩
  · fin_cases r <;> fin_cases s <;> simp_all [exampleLOPMatrix_def] <;> norm_num
  · fin_cases r <;> fin_cases s <;> simp_all [exampleLOPMatrix_def] <;> norm_num

private lemma lopScore_fin4_eq (σ : Equiv.Perm (Fin 4)) (C : Matrix (Fin 4) (Fin 4) ℝ) :
    lopScore σ C =
      C (σ 0) (σ 1) + C (σ 0) (σ 2) + C (σ 0) (σ 3) +
      C (σ 1) (σ 2) + C (σ 1) (σ 3) + C (σ 2) (σ 3) := by
  rw [lopScore_def, Fin.sum_univ_four]
  have hf0 : Finset.univ.filter (fun s : Fin 4 ↦ (0 : Fin 4) < s) = {1, 2, 3} := by decide
  have hf1 : Finset.univ.filter (fun s : Fin 4 ↦ (1 : Fin 4) < s) = {2, 3} := by decide
  have hf2 : Finset.univ.filter (fun s : Fin 4 ↦ (2 : Fin 4) < s) = {3} := by decide
  have hf3 : Finset.univ.filter (fun s : Fin 4 ↦ (3 : Fin 4) < s) = ∅ := by decide
  rw [hf0, hf1, hf2, hf3]
  simp only [Finset.sum_singleton, Finset.sum_empty, add_zero]
  rw [Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.sum_singleton,
    Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
    Finset.sum_singleton]
  ring

/-- The identity ranking `1 ≻ 2 ≻ 3 ≻ 4` attains LOP value `5` on `exampleLOPMatrix`. -/
theorem lopScore_id_exampleLOPMatrix :
    lopScore (Equiv.refl (Fin 4)) exampleLOPMatrix = 5 := by
  rw [lopScore_fin4_eq]
  simp [exampleLOPMatrix_def]
  norm_num

private lemma exampleLOPMatrix_offDiag_le (a b : Fin 4) (hab : a ≠ b) :
    exampleLOPMatrix a b ≤ 9 / 10 := by
  fin_cases a <;> fin_cases b <;> simp_all [exampleLOPMatrix_def] <;> norm_num

private lemma lopScore_le_of_pair_one_two {C : Matrix (Fin 4) (Fin 4) ℝ} (M₁₂ M : ℝ)
    (hM : ∀ a b : Fin 4, a ≠ b → C a b ≤ M)
    (h12 : C 1 2 ≤ M₁₂ ∧ C 2 1 ≤ M₁₂)
    (σ : Equiv.Perm (Fin 4)) :
    lopScore σ C ≤ 5 * M + M₁₂ := by
  let S : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2)
  have hscore : lopScore σ C = ∑ p ∈ S, C (σ p.1) (σ p.2) := lopScore_eq_sum_upperPairs σ C
  have hne : σ.symm 1 ≠ σ.symm 2 := fun h ↦ by
    have := σ.symm.injective h
    exact absurd this (by decide)
  let q : Fin 4 × Fin 4 :=
    if σ.symm 1 < σ.symm 2 then (σ.symm 1, σ.symm 2) else (σ.symm 2, σ.symm 1)
  have hq_mem : q ∈ S := by
    dsimp [q, S]
    split_ifs with hlt
    · simpa using hlt
    · simpa using lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
  have hq_val : C (σ q.1) (σ q.2) ≤ M₁₂ := by
    dsimp [q]
    split_ifs
    · simpa using h12.1
    · simpa using h12.2
  have hsplit : (∑ p ∈ S, C (σ p.1) (σ p.2)) =
      C (σ q.1) (σ q.2) + ∑ p ∈ S.erase q, C (σ p.1) (σ p.2) :=
    (Finset.add_sum_erase S (fun p ↦ C (σ p.1) (σ p.2)) hq_mem).symm
  have herase_le : (∑ p ∈ S.erase q, C (σ p.1) (σ p.2)) ≤ ∑ _p ∈ S.erase q, M := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
    exact hM (σ p.1) (σ p.2) fun h ↦ hlt.ne (σ.injective h)
  have hcardS : S.card = 6 := by
    have hchoose : Nat.choose 4 2 = 6 := by decide
    simpa [S, hchoose] using card_upperPairFinset_eq_choose_two 4
  have hcard_erase : (S.erase q).card = 5 := by
    rw [Finset.card_erase_of_mem hq_mem, hcardS]
  rw [hscore, hsplit]
  have hconst : (∑ _p ∈ S.erase q, M) = 5 * M := by
    rw [Finset.sum_const, hcard_erase, nsmul_eq_mul]
    norm_num
  linarith [hq_val, herase_le, hconst]

/-- Every permutation attains LOP score at most `5` on `exampleLOPMatrix`. -/
theorem lopScore_le_five_exampleLOPMatrix (σ : Equiv.Perm (Fin 4)) :
    lopScore σ exampleLOPMatrix ≤ 5 := by
  have h := lopScore_le_of_pair_one_two (1 / 2) (9 / 10) exampleLOPMatrix_offDiag_le
    ⟨by simp [exampleLOPMatrix_def], by simp [exampleLOPMatrix_def]⟩ σ
  linarith

/-- The optimal classical LOP value of `exampleLOPMatrix` is `5`. -/
theorem lopOptVal_exampleLOPMatrix : lopOptVal exampleLOPMatrix = 5 := by
  refine le_antisymm ?_ ?_
  · rw [lopOptVal_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro y ⟨σ, rfl⟩
    exact lopScore_le_five_exampleLOPMatrix σ
  · rw [← lopScore_id_exampleLOPMatrix]
    exact lopScore_le_lopOptVal exampleLOPMatrix (Equiv.refl (Fin 4))

/-- First latent preference matrix in the two-group decomposition (weight `9/10`). -/
noncomputable def example2Latent1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r s ↦
    if r = s then 0
    else if r = 1 ∧ s = 2 then 5 / 9
    else if r = 2 ∧ s = 1 then 4 / 9
    else if r < s then 1
    else 0

/-- Second latent preference matrix in the two-group decomposition (weight `1/10`), realizing
`4 ≻ 3 ≻ 2 ≻ 1`. -/
def example2Latent2 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r s ↦ if s < r then 1 else 0

lemma isNormalizedPrefMatrix_example2Latent1 : IsNormalizedPrefMatrix example2Latent1 := by
  refine ⟨fun r s hrs ↦ ?_, fun r s hrs ↦ ?_⟩
  · fin_cases r <;> fin_cases s <;> simp_all [example2Latent1] <;> norm_num
  · fin_cases r <;> fin_cases s <;> simp_all [example2Latent1] <;> norm_num

lemma isNormalizedPrefMatrix_example2Latent2 : IsNormalizedPrefMatrix example2Latent2 := by
  refine ⟨fun r s hrs ↦ ?_, fun r s hrs ↦ ?_⟩
  · fin_cases r <;> fin_cases s <;> simp_all [example2Latent2]
  · fin_cases r <;> fin_cases s <;> simp_all [example2Latent2]

/-- On `example2Latent1`, the identity ranking `1 ≻ 2 ≻ 3 ≻ 4` achieves LOP score `50 / 9`. -/
theorem lopScore_id_example2Latent1 :
    lopScore (Equiv.refl (Fin 4)) example2Latent1 = 50 / 9 := by
  rw [lopScore_fin4_eq]
  simp [example2Latent1]
  norm_num

/-- The optimal classical LOP value of `example2Latent1` is `50 / 9`. -/
theorem lopOptVal_example2Latent1 : lopOptVal example2Latent1 = 50 / 9 := by
  refine le_antisymm ?_ ?_
  · rw [lopOptVal_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro y ⟨σ, rfl⟩
    have h := lopScore_le_of_pair_one_two (5 / 9) 1
      (fun a b hab ↦ isNormalizedPrefMatrix_example2Latent1.le_one hab)
      ⟨by simp [example2Latent1], by simp [example2Latent1]; norm_num⟩ σ
    linarith
  · rw [← lopScore_id_example2Latent1]
    exact lopScore_le_lopOptVal example2Latent1 (Equiv.refl (Fin 4))

/-- On `example2Latent2`, the reversed ranking `4 ≻ 3 ≻ 2 ≻ 1` achieves LOP score `6`. -/
theorem lopScore_rev_example2Latent2 :
    lopScore (revPerm 4) example2Latent2 = 6 := by
  rw [lopScore_fin4_eq]
  simp [example2Latent2]
  norm_num

/-- The optimal classical LOP value of `example2Latent2` is `6`. -/
theorem lopOptVal_example2Latent2 : lopOptVal example2Latent2 = 6 := by
  refine le_antisymm ?_ ?_
  · have h := lopOptVal_le_choose_two isNormalizedPrefMatrix_example2Latent2
    have hchoose : (Nat.choose 4 2 : ℝ) = 6 := by norm_num [Nat.choose_succ_succ]
    linarith
  · rw [← lopScore_rev_example2Latent2]
    exact lopScore_le_lopOptVal example2Latent2 (revPerm 4)

/-- Feasible 2-group mixture solution for `exampleLOPMatrix` achieving `28 / 5 = 5.6`. -/
noncomputable def example2MLOPSolution : MLOPSolution 4 2 where
  σ i := if i = 0 then Equiv.refl (Fin 4) else revPerm 4
  ω i := if i = 0 then 9 / 10 else 1 / 10
  latent i := if i = 0 then example2Latent1 else example2Latent2

/-- `example2MLOPSolution` is a feasible $\mathrm{MLOP}_2$ solution for `exampleLOPMatrix`. -/
theorem isMLOPFeasible_example2MLOPSolution :
    IsMLOPFeasible exampleLOPMatrix example2MLOPSolution := by
  refine ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_, fun r s hrs ↦ ?_⟩
  · fin_cases i <;> norm_num [example2MLOPSolution]
  · simp [example2MLOPSolution, Fin.sum_univ_two]; norm_num
  · fin_cases i
    · simpa [example2MLOPSolution] using isNormalizedPrefMatrix_example2Latent1
    · simpa [example2MLOPSolution] using isNormalizedPrefMatrix_example2Latent2
  · simp only [example2MLOPSolution, Fin.sum_univ_two]
    fin_cases r <;> fin_cases s <;>
      first | exact absurd rfl hrs |
        norm_num [exampleLOPMatrix_def, example2Latent1, example2Latent2]

/-- Exact mixture objective value `28 / 5` (`5.6`) of `example2MLOPSolution`. -/
theorem mlopObj_example2MLOPSolution : mlopObj example2MLOPSolution = 28 / 5 := by
  rw [mlopObj_def, Fin.sum_univ_two]
  simp only [example2MLOPSolution]
  norm_num [lopScore_id_example2Latent1, lopScore_rev_example2Latent2]

/-- The 2-group mixture objective in the motivating example equals `28 / 5` (`5.6`) rather than
`27 / 5` (`5.4`). -/
theorem mlopObj_example2MLOPSolution_ne : mlopObj example2MLOPSolution ≠ 27 / 5 := by
  rw [mlopObj_example2MLOPSolution]
  norm_num

/-- In `exampleLOPMatrix`, the 2-group MLOP optimum strictly exceeds the classical LOP optimum
(`5 < 28 / 5 ≤ mlopOptVal 2 exampleLOPMatrix`). -/
theorem lopOptVal_lt_mlopOptVal_two_exampleLOPMatrix :
    lopOptVal exampleLOPMatrix < mlopOptVal 2 exampleLOPMatrix := by
  have h1 : lopOptVal exampleLOPMatrix = 5 := lopOptVal_exampleLOPMatrix
  have h2 : (28 / 5 : ℝ) ≤ mlopOptVal 2 exampleLOPMatrix := by
    rw [← mlopObj_example2MLOPSolution]
    exact mlopObj_le_mlopOptVal isMLOPFeasible_example2MLOPSolution
  linarith

/-- First latent tournament matrix (`1 ≻ 2 ≻ 3 ≻ 4`, weight `1/2`) in the 3-group
decomposition. -/
def example3Latent1 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r s ↦ if r < s then 1 else 0

/-- Second latent tournament matrix (`1 ≻ 3 ≻ 2 ≻ 4`, weight `2/5`) in the 3-group
decomposition. -/
def example3Latent2 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r s ↦
    if r = 1 ∧ s = 2 then 0
    else if r = 2 ∧ s = 1 then 1
    else if r < s then 1
    else 0

/-- Third latent tournament matrix (`4 ≻ 3 ≻ 2 ≻ 1`, weight `1/10`) in the 3-group
decomposition. -/
def example3Latent3 : Matrix (Fin 4) (Fin 4) ℝ := example2Latent2

lemma isNormalizedPrefMatrix_example3Latent1 : IsNormalizedPrefMatrix example3Latent1 := by
  refine ⟨fun r s hrs ↦ ?_, fun r s hrs ↦ ?_⟩
  · fin_cases r <;> fin_cases s <;> simp_all [example3Latent1]
  · fin_cases r <;> fin_cases s <;> simp_all [example3Latent1]

lemma isNormalizedPrefMatrix_example3Latent2 : IsNormalizedPrefMatrix example3Latent2 := by
  refine ⟨fun r s hrs ↦ ?_, fun r s hrs ↦ ?_⟩
  · fin_cases r <;> fin_cases s <;> simp_all [example3Latent2]
  · fin_cases r <;> fin_cases s <;> simp_all [example3Latent2]

lemma isNormalizedPrefMatrix_example3Latent3 : IsNormalizedPrefMatrix example3Latent3 :=
  isNormalizedPrefMatrix_example2Latent2

lemma lopScore_id_example3Latent1 :
    lopScore (Equiv.refl (Fin 4)) example3Latent1 = 6 := by
  rw [lopScore_fin4_eq]
  simp [example3Latent1]
  norm_num

lemma lopScore_swap12_example3Latent2 :
    lopScore (Equiv.swap (1 : Fin 4) 2) example3Latent2 = 6 := by
  rw [lopScore_fin4_eq]
  have hs0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have hs1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
  have hs2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
  have hs3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  rw [hs0, hs1, hs2, hs3]
  simp [example3Latent2]
  norm_num

lemma lopScore_rev_example3Latent3 :
    lopScore (revPerm 4) example3Latent3 = 6 :=
  lopScore_rev_example2Latent2

/-- Globally optimal `g`-group mixture solution for `exampleLOPMatrix` for any `g ≥ 3`,
supported on the three tournament components with weights `1/2`, `2/5`, `1/10`. -/
noncomputable def example3MLOPSolution (g : ℕ) : MLOPSolution 4 g where
  σ i :=
    if i.val = 0 then Equiv.refl (Fin 4)
    else if i.val = 1 then Equiv.swap (1 : Fin 4) 2
    else if i.val = 2 then revPerm 4
    else Equiv.refl (Fin 4)
  ω i :=
    if i.val = 0 then 1 / 2
    else if i.val = 1 then 2 / 5
    else if i.val = 2 then 1 / 10
    else 0
  latent i :=
    if i.val = 0 then example3Latent1
    else if i.val = 1 then example3Latent2
    else if i.val = 2 then example3Latent3
    else uniformPrefMatrix 4

private lemma sum_fin_ge_three {g : ℕ} (hg : 3 ≤ g) (f : Fin g → ℝ)
    (hf : ∀ i : Fin g, 3 ≤ i.val → f i = 0) :
    ∑ i : Fin g, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  let S : Finset (Fin g) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  have hsum : ∑ i : Fin g, f i = ∑ i ∈ S, f i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    apply hf i
    by_contra hlt
    have hi' : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hi' with h0 | h1 | h2
    · have hEq : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hEq] at hi
      exact hi (Finset.mem_insert_self _ _)
    · have hEq : i = ⟨1, by omega⟩ := Fin.ext h1
      rw [hEq] at hi
      exact hi (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · have hEq : i = ⟨2, by omega⟩ := Fin.ext h2
      rw [hEq] at hi
      exact hi (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  rw [hsum, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]

/-- For every `g ≥ 3`, `example3MLOPSolution g` is feasible for `exampleLOPMatrix`. -/
theorem isMLOPFeasible_example3MLOPSolution {g : ℕ} (hg : 3 ≤ g) :
    IsMLOPFeasible exampleLOPMatrix (example3MLOPSolution g) := by
  refine ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_, fun r s hrs ↦ ?_⟩
  · dsimp [example3MLOPSolution]
    split_ifs <;> norm_num
  · rw [sum_fin_ge_three hg]
    · simp [example3MLOPSolution]; norm_num
    · intro i hi
      simp [example3MLOPSolution, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
        show i.val ≠ 2 by omega]
  · dsimp [example3MLOPSolution]
    split_ifs
    · exact isNormalizedPrefMatrix_example3Latent1
    · exact isNormalizedPrefMatrix_example3Latent2
    · exact isNormalizedPrefMatrix_example3Latent3
    · exact isNormalizedPrefMatrix_uniformPrefMatrix 4
  · rw [sum_fin_ge_three hg]
    · simp only [example3MLOPSolution]
      fin_cases r <;> fin_cases s <;>
        first | exact absurd rfl hrs |
          norm_num [exampleLOPMatrix_def, example3Latent1, example3Latent2, example3Latent3,
            example2Latent2]
    · intro i hi
      simp [example3MLOPSolution, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
        show i.val ≠ 2 by omega]

/-- For every `g ≥ 3`, `example3MLOPSolution g` achieves objective value `6`. -/
theorem mlopObj_example3MLOPSolution {g : ℕ} (hg : 3 ≤ g) :
    mlopObj (example3MLOPSolution g) = 6 := by
  rw [mlopObj_def, sum_fin_ge_three hg]
  · simp only [example3MLOPSolution]
    norm_num [lopScore_id_example3Latent1, lopScore_swap12_example3Latent2,
      lopScore_rev_example3Latent3]
  · intro i hi
    simp [example3MLOPSolution, show i.val ≠ 0 by omega, show i.val ≠ 1 by omega,
      show i.val ≠ 2 by omega]

/-- For every `g ≥ 3`, `example3MLOPSolution g` is globally optimal for `exampleLOPMatrix`. -/
theorem isMLOPOptimal_example3MLOPSolution {g : ℕ} (hg : 3 ≤ g) :
    IsMLOPOptimal exampleLOPMatrix (example3MLOPSolution g) := by
  refine ⟨isMLOPFeasible_example3MLOPSolution hg, fun sol' hsol' ↦ ?_⟩
  rw [mlopObj_example3MLOPSolution hg]
  have hle := mlopObj_le_choose_two hsol'
  have hchoose : (Nat.choose 4 2 : ℝ) = 6 := by norm_num [Nat.choose_succ_succ]
  linarith

/-- For every `g ≥ 3`, the optimal $\mathrm{MLOP}_g$ value of `exampleLOPMatrix` is `6`. -/
theorem mlopOptVal_ge_three_exampleLOPMatrix {g : ℕ} (hg : 3 ≤ g) :
    mlopOptVal g exampleLOPMatrix = 6 := by
  rw [← mlopObj_example3MLOPSolution hg]
  exact (isMLOPOptimal_example3MLOPSolution hg).mlopObj_eq_mlopOptVal.symm

end Examples

end Papers.arxiv_2605_14596
