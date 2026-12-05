module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roee Gross, Yitzchak Grunbaum, Matteo
   Bertuzzo, Eitan Yaakobi, Alberto Ravagnani, "Optimal Codes for the Coverage Depth Problem and
   the Performance of Random Codes", arXiv:2610.07370 (v1), https://arxiv.org/abs/2610.07370.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07370.CodeDefs
public import Papers.arxiv_2610_07370.GeneralFormula
public import PaperLib.InformationTheory.Coding.ProjectiveHamming
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.SetLike.Fintype
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimality of the $q$-ary Simplex Code for Coverage Depth

Formalizes the abstract simplex coverage depth lower bound (`simplex_lower_bound`) and equality
characterization (`coverageDepth_eq_simplex_lower_bound_iff`), the auxiliary chain-moment bound
(`chainMassMoment`, `chainMassMoment_ge_qBinom`), Gaussian binomial/projective cardinality helpers
(`div_q_sub_one_pos`, `card_projectivization_eq_div`), coding-theoretic optimality and monomial
uniqueness (`optCoverageDepth_simplex`, `codeCoverageDepth_eq_opt_iff_simplex`), and the closed
formula for `codeCoverageDepth (TauCeti.simplexCode F V)`
(`codeCoverageDepth_simplexCode_eq_bertuzzo`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_07370

open scoped BigOperators ENNReal LinearAlgebra.Projectivization
open Finset Matrix TauCeti

section GaussianBinomialHelpers

private lemma natCast_qBinom (q n k : ℕ) : ((qBinom q n k : ℕ) : ℝ) = qBinom (q : ℝ) n k :=
  (Nat.castRingHom ℝ).map_qBinom q n k

private lemma qBinom_real_pos (q : ℕ) {n k : ℕ} (h : k ≤ n) : (0 : ℝ) < (qBinom q n k : ℝ) := by
  rw [← natCast_qBinom]; exact_mod_cast Nat.qBinom_pos q h

private lemma one_le_qBinom_real (q : ℕ) {n k : ℕ} (h : k ≤ n) :
    (1 : ℝ) ≤ (qBinom q n k : ℝ) := by
  rw [← natCast_qBinom]; exact_mod_cast Nat.qBinom_pos q h

private lemma qBinom_real_ne_zero (q : ℕ) {n k : ℕ} (h : k ≤ n) : (qBinom q n k : ℝ) ≠ 0 :=
  (qBinom_real_pos q h).ne'

/-- Difference of first-order Gaussian binomial coefficients: for `j ≤ k`,
`qBinom q k 1 - qBinom q j 1 = q ^ j * qBinom q (k - j) 1` in `ℝ`. -/
theorem qBinom_one_right_sub (q : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    (qBinom q k 1 : ℝ) - (qBinom q j 1 : ℝ) = (q : ℝ) ^ j * (qBinom q (k - j) 1 : ℝ) := by
  rw [qBinom_one_right, qBinom_one_right, qBinom_one_right]
  have hk : ∑ i ∈ Finset.range k, (q : ℝ) ^ i = ∑ i ∈ Finset.range j, (q : ℝ) ^ i +
      (q : ℝ) ^ j * ∑ i ∈ Finset.range (k - j), (q : ℝ) ^ i := by
    conv_lhs => rw [← Nat.add_sub_of_le hjk, Finset.sum_range_add]
    congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]
  linarith

/-- Real closed form `(qBinom q k 1 : ℝ) = ((q : ℝ) ^ k - 1) / ((q : ℝ) - 1)` for `1 < q`. -/
theorem qBinom_one_right_eq_div {q : ℕ} (hq : 1 < q) (k : ℕ) :
    (qBinom q k 1 : ℝ) = ((q : ℝ) ^ k - 1) / ((q : ℝ) - 1) := by
  have hmul := congrArg (Nat.cast : ℕ → ℝ) (qBinom_one_right_mul_sub_one q k)
  rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (Nat.one_le_pow k q (by omega)),
    natCast_qBinom] at hmul
  push_cast at hmul
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  exact eq_div_of_mul_eq (by linarith) hmul

/-- Natural-number closed form `qBinom q k 1 = (q ^ k - 1) / (q - 1)` for `1 < q`. -/
theorem qBinom_one_right_eq_nat_div {q : ℕ} (hq : 1 < q) (k : ℕ) :
    qBinom q k 1 = (q ^ k - 1) / (q - 1) := by
  rw [← qBinom_one_right_mul_sub_one q k, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hq)]

/-- For `1 < q` and `1 ≤ k`, the simplex code blocklength `(q ^ k - 1) / (q - 1)` is positive. -/
theorem div_q_sub_one_pos {q k : ℕ} (hq : 1 < q) (hk : 1 ≤ k) :
    0 < (q ^ k - 1) / (q - 1) := by
  rw [← qBinom_one_right_eq_nat_div hq k]; exact Nat.qBinom_pos q hk

/-- For `1 < q`, `k ≤ (q ^ k - 1) / (q - 1)`. -/
theorem k_le_div_q_sub_one {q : ℕ} (hq : 1 < q) (k : ℕ) :
    k ≤ (q ^ k - 1) / (q - 1) := by
  rw [← qBinom_one_right_eq_nat_div hq k, qBinom_one_right]
  calc
    k = ∑ _i ∈ Finset.range k, 1 := by simp
    _ ≤ ∑ i ∈ Finset.range k, q ^ i :=
      Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow i q (by omega)

/-- Ratio identity `1 - qBinom q j 1 / qBinom q k 1 = (q ^ k - q ^ j) / (q ^ k - 1)`. -/
theorem one_sub_qBinom_div_qBinom {q j k : ℕ} (hq : 2 ≤ q) (hjk : j < k) :
    1 - (qBinom q j 1 : ℝ) / (qBinom q k 1 : ℝ) =
      ((q : ℝ) ^ k - (q : ℝ) ^ j) / ((q : ℝ) ^ k - 1) := by
  have hq1 : 1 < q := by omega
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq1
  have hqsub : (q : ℝ) - 1 ≠ 0 := by linarith
  have hqk_sub : (q : ℝ) ^ k - 1 ≠ 0 := by have := one_lt_pow₀ hqR (by omega : k ≠ 0); linarith
  rw [qBinom_one_right_eq_div hq1 j, qBinom_one_right_eq_div hq1 k]
  field_simp [hqsub, hqk_sub]; ring

/-- Reciprocal form of `one_sub_qBinom_div_qBinom`. -/
theorem inv_one_sub_qBinom_div_qBinom {q j k : ℕ} (hq : 2 ≤ q) (hjk : j < k) :
    (1 - (qBinom q j 1 : ℝ) / (qBinom q k 1 : ℝ))⁻¹ =
      ((q : ℝ) ^ k - 1) / ((q : ℝ) ^ k - (q : ℝ) ^ j) := by
  rw [one_sub_qBinom_div_qBinom hq hjk, inv_div]

end GaussianBinomialHelpers

section ChainMassMoment

/-- Expected subspace mass of the `j`-th subspace along a random flag chain. -/
def chainMassMoment (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V] [Finite V]
    (P : PMF V) (j : Fin (Module.finrank F V + 1)) : ℝ :=
  let _ := Classical.decEq (Submodule F V)
  let _ := Fintype.ofFinite (Submodule F V)
  ∑ W ∈ Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = j),
    chainMarginalProb F P j W * subspaceMass F P W

/-- Definitional unfolding of `chainMassMoment`. -/
theorem chainMassMoment_def (F : Type*) {V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Finite V] (P : PMF V) (j : Fin (Module.finrank F V + 1)) :
    chainMassMoment F P j =
      let _ := Classical.decEq (Submodule F V)
      let _ := Fintype.ofFinite (Submodule F V)
      ∑ W ∈ Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = j),
        chainMarginalProb F P j W * subspaceMass F P W := by
  unfold chainMassMoment; rfl

/-- Filtered-sum characterization of `chainMassMoment` for any `Fintype` and decidability
instances on `Submodule F V`. -/
theorem chainMassMoment_eq_sum {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Finite V]
    [Fintype (Submodule F V)] (P : PMF V) (j : Fin (Module.finrank F V + 1))
    [DecidablePred fun W : Submodule F V ↦ Module.finrank F W = j] :
    chainMassMoment F P j =
      ∑ W ∈ Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = j),
        chainMarginalProb F P j W * subspaceMass F P W := by
  rw [chainMassMoment_def]; convert rfl

/-- Every `chainMassMoment` is nonnegative. -/
theorem chainMassMoment_nonneg {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Finite V]
    (P : PMF V) (j : Fin (Module.finrank F V + 1)) :
    0 ≤ chainMassMoment F P j := by
  classical
  have : Finite (Submodule F V) := Finite.of_injective _ SetLike.coe_injective
  let _ := Fintype.ofFinite (Submodule F V)
  rw [chainMassMoment_eq_sum]
  exact Finset.sum_nonneg fun W _ ↦
    mul_nonneg (chainMarginalProb_nonneg P j W) (subspaceMass_nonneg P W)

/-- Under `SpanningSupport F P`, every proper-step `chainMassMoment` is strictly less than `1`. -/
theorem chainMassMoment_lt_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Finite V]
    {P : PMF V} (hP : SpanningSupport F P) (j : Fin (Module.finrank F V)) :
    chainMassMoment F P j.castSucc < 1 := by
  classical
  have : Finite (Submodule F V) := Finite.of_injective _ SetLike.coe_injective
  let _ := Fintype.ofFinite (Submodule F V)
  have : Module.Finite F V := .of_finite
  set s := Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = j.castSucc)
  have hsum1 : ∑ W ∈ s, chainMarginalProb F P j.castSucc W = 1 :=
    sum_chainMarginalProb_finrank_eq_one hP j.castSucc
  obtain ⟨W₀, hW₀s, hW₀nz⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum1]; exact one_ne_zero)
  have hW₀pos : 0 < chainMarginalProb F P j.castSucc W₀ :=
    lt_of_le_of_ne (chainMarginalProb_nonneg P j.castSucc W₀) hW₀nz.symm
  have hlt_mass : ∀ W ∈ s, subspaceMass F P W < 1 := fun W hW ↦ by
    have hdim : Module.finrank F W = j.1 := (Finset.mem_filter.mp hW).2
    have hWtop : W ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hdim; have := j.2; omega
    exact (spanningSupport_iff_forall_subspaceMass_lt_one P).mp hP W hWtop
  rw [chainMassMoment_eq_sum]
  calc
    ∑ W ∈ s, chainMarginalProb F P j.castSucc W * subspaceMass F P W
        < ∑ W ∈ s, chainMarginalProb F P j.castSucc W := Finset.sum_lt_sum
          (fun W _ ↦ mul_le_of_le_one_right (chainMarginalProb_nonneg P j.castSucc W)
            (subspaceMass_le_one P W))
          ⟨W₀, hW₀s, mul_lt_of_lt_one_right hW₀pos (hlt_mass W₀ hW₀s)⟩
    _ = 1 := hsum1

/-- At `j = 0`, `chainMassMoment F P 0` equals `(P 0).toReal`. -/
theorem chainMassMoment_zero {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Finite V]
    {P : PMF V} (hP : SpanningSupport F P) :
    chainMassMoment F P 0 = (P 0).toReal := by
  classical
  have : Finite (Submodule F V) := Finite.of_injective _ SetLike.coe_injective
  let _ := Fintype.ofFinite (Submodule F V)
  have : Module.Finite F V := .of_finite
  rw [chainMassMoment_eq_sum]
  have hfilt : Finset.univ.filter (fun W : Submodule F V ↦
      Module.finrank F W = ((0 : Fin (Module.finrank F V + 1)) : ℕ)) = {⊥} := by
    ext W; simp [Submodule.finrank_eq_zero]
  rw [hfilt, Finset.sum_singleton, chainMarginalProb_zero hP,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul, subspaceMass_bot]

/-- Auxiliary chain-moment inequality: for `0 ≤ j < finrank F V`,
`qBinom q j 1 / qBinom q k 1 ≤ chainMassMoment F P j.castSucc`. -/
theorem chainMassMoment_ge_qBinom {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [Finite V] {P : PMF V} (hP : SpanningSupport F P)
    (j : Fin (Module.finrank F V)) :
    (qBinom (Fintype.card F) j.1 1 : ℝ) /
      (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ) ≤
      chainMassMoment F P j.castSucc := by
  classical
  have : Module.Finite F V := .of_finite
  have : Finite (Submodule F V) := Finite.of_injective _ SetLike.coe_injective
  let _ := Fintype.ofFinite (Submodule F V)
  let _ := Fintype.ofFinite V
  let q := Fintype.card F
  suffices h : ∀ n : ℕ, ∀ hn : n < Module.finrank F V,
      (qBinom q n 1 : ℝ) / (qBinom q (Module.finrank F V) 1 : ℝ) ≤
        chainMassMoment F P ⟨n, by omega⟩ from
    h j.1 j.2
  intro n
  induction n with
  | zero =>
    intro hn
    rw [qBinom_zero_left_succ, zero_div]
    exact chainMassMoment_nonneg P ⟨0, by omega⟩
  | succ n ih =>
    intro hn1
    have hn : n < Module.finrank F V := by omega
    have hih := ih hn
    let Wset := Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = n)
    let Uset (W : Submodule F V) :=
      Finset.univ.filter (fun U : Submodule F V ↦ W ≤ U ∧ Module.finrank F U = n + 1)
    let qkn : ℝ := qBinom q (Module.finrank F V - n) 1
    let qk : ℝ := qBinom q (Module.finrank F V) 1
    let qn : ℝ := qBinom q n 1
    have hstep_W : ∀ W ∈ Wset,
        (1 - subspaceMass F P W) / qkn + subspaceMass F P W ≤
          ∑ U ∈ Uset W, subspaceMass F P U *
            ((subspaceMass F P U - subspaceMass F P W) / (1 - subspaceMass F P W)) := by
      intro W hW
      have hWdim : Module.finrank F W = n := (Finset.mem_filter.mp hW).2
      have hWtop : W ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hWdim; omega
      have hpW_pos : 0 < 1 - subspaceMass F P W :=
        sub_pos.mpr ((spanningSupport_iff_forall_subspaceMass_lt_one P).mp hP W hWtop)
      have hpW_ne : 1 - subspaceMass F P W ≠ 0 := hpW_pos.ne'
      have hUset_eq : Uset W = Finset.univ.filter (fun U : Submodule F V ↦
          W ≤ U ∧ Module.finrank F U = Module.finrank F W + 1) := by
        ext U; simp [Uset, hWdim]
      have hdiff_sum : ∑ U ∈ Uset W, (subspaceMass F P U - subspaceMass F P W) =
          1 - subspaceMass F P W := by
        rw [hUset_eq]; exact sum_subspaceMass_sub_eq_one_sub P W
      have hU_card : (Uset W).card = qBinom q (Module.finrank F V - n) 1 := by
        have htop_eq : Uset W = Finset.univ.filter (fun U : Submodule F V ↦
            W ≤ U ∧ U ≤ ⊤ ∧ Module.finrank F U = Module.finrank F W + 1) := by
          ext U; simp [Uset, hWdim]
        rw [htop_eq, ← hWdim, ← finrank_top F V]
        convert Submodule.card_le_and_le_and_finrank_eq (u := W) (a := ⊤) le_top 1
      have hcs := sq_sum_le_card_mul_sum_sq (s := Uset W)
        (f := fun U ↦ subspaceMass F P U - subspaceMass F P W)
      rw [hdiff_sum, hU_card, natCast_qBinom] at hcs
      have hquad : (1 - subspaceMass F P W) / qkn ≤
          (1 - subspaceMass F P W)⁻¹ *
            ∑ U ∈ Uset W, (subspaceMass F P U - subspaceMass F P W) ^ 2 := by
        rw [div_le_iff₀ (qBinom_real_pos q (by omega)), mul_assoc, mul_comm _ qkn,
          le_inv_mul_iff₀ hpW_pos]
        simpa [pow_two] using hcs
      have hexpand : ∑ U ∈ Uset W, subspaceMass F P U *
            ((subspaceMass F P U - subspaceMass F P W) / (1 - subspaceMass F P W)) =
          (1 - subspaceMass F P W)⁻¹ *
            ∑ U ∈ Uset W, (subspaceMass F P U - subspaceMass F P W) ^ 2 +
            subspaceMass F P W := by
        have hterm (U : Submodule F V) : subspaceMass F P U *
              ((subspaceMass F P U - subspaceMass F P W) / (1 - subspaceMass F P W)) =
            (1 - subspaceMass F P W)⁻¹ * (subspaceMass F P U - subspaceMass F P W) ^ 2 +
              (subspaceMass F P W / (1 - subspaceMass F P W)) *
                (subspaceMass F P U - subspaceMass F P W) := by
          field_simp [hpW_ne]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hdiff_sum,
          div_mul_cancel₀ _ hpW_ne]
      linarith
    have hsum_le :
        ∑ W ∈ Wset, chainMarginalProb F P ⟨n, by omega⟩ W *
            ((1 - subspaceMass F P W) / qkn + subspaceMass F P W) ≤
          ∑ W ∈ Wset, chainMarginalProb F P ⟨n, by omega⟩ W *
            ∑ U ∈ Uset W, subspaceMass F P U *
              ((subspaceMass F P U - subspaceMass F P W) / (1 - subspaceMass F P W)) :=
      Finset.sum_le_sum fun W hW ↦ mul_le_mul_of_nonneg_left (hstep_W W hW)
        (chainMarginalProb_nonneg P ⟨n, by omega⟩ W)
    have hrhs_id :
        (∑ W ∈ Wset, chainMarginalProb F P ⟨n, by omega⟩ W *
            ∑ U ∈ Uset W, subspaceMass F P U *
              ((subspaceMass F P U - subspaceMass F P W) / (1 - subspaceMass F P W))) =
          chainMassMoment F P ⟨n + 1, by omega⟩ := by
      let Uall := Finset.univ.filter (fun U : Submodule F V ↦ Module.finrank F U = n + 1)
      let term (W U : Submodule F V) : ℝ := chainMarginalProb F P ⟨n, by omega⟩ W *
        (subspaceMass F P U *
          ((subspaceMass F P U - subspaceMass F P W) / (1 - subspaceMass F P W)))
      have hL1 :
          (∑ W ∈ Wset, chainMarginalProb F P ⟨n, by omega⟩ W *
              ∑ U ∈ Uset W, subspaceMass F P U *
                ((subspaceMass F P U - subspaceMass F P W) / (1 - subspaceMass F P W))) =
            ∑ W : Submodule F V, ∑ U : Submodule F V,
              if Module.finrank F W = n ∧ W ≤ U ∧ Module.finrank F U = n + 1 then term W U
              else 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun W _ ↦ ?_
        by_cases hWn : Module.finrank F W = n
        · simp only [hWn, true_and, ↓reduceIte, Uset, Finset.sum_filter]; rfl
        · simp only [hWn, false_and, ↓reduceIte, Finset.sum_const_zero]
      have hL2 :
          (∑ W : Submodule F V, ∑ U : Submodule F V,
              if Module.finrank F W = n ∧ W ≤ U ∧ Module.finrank F U = n + 1 then term W U
              else 0) =
            ∑ U ∈ Uall, subspaceMass F P U *
              ∑ W ∈ Finset.univ.filter (fun W : Submodule F V ↦
                W ≤ U ∧ Module.finrank F W = n),
                chainMarginalProb F P ⟨n, by omega⟩ W *
                  ((subspaceMass F P U - subspaceMass F P W) /
                    (1 - subspaceMass F P W)) := by
        rw [Finset.sum_comm]
        simp_rw [Uall, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        by_cases hUn : Module.finrank F U = n + 1
        · simp only [hUn, ↓reduceIte, and_true]
          refine Finset.sum_congr rfl fun W _ ↦ ?_
          (by_cases hWU : W ≤ U <;> by_cases hWn : Module.finrank F W = n <;>
            simp [hWU, hWn, term]); ring
        · simp only [hUn, and_false, ↓reduceIte, Finset.sum_const_zero]
      rw [hL1, hL2, chainMassMoment_eq_sum]
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      have hsucc := chainMarginalProb_succ hP ⟨n, hn⟩ (U := U)
        (by simpa using (Finset.mem_filter.mp hU).2)
      rw [show (⟨n, hn⟩ : Fin (Module.finrank F V)).succ = ⟨n + 1, by omega⟩ from rfl,
        show (⟨n, hn⟩ : Fin (Module.finrank F V)).castSucc = ⟨n, by omega⟩ from rfl] at hsucc
      rw [← hsucc, mul_comm]
    have hlhs_id :
        (∑ W ∈ Wset, chainMarginalProb F P ⟨n, by omega⟩ W *
            ((1 - subspaceMass F P W) / qkn + subspaceMass F P W)) =
          qkn⁻¹ + (1 - qkn⁻¹) * chainMassMoment F P ⟨n, by omega⟩ := by
      have hterm (W : Submodule F V) : chainMarginalProb F P ⟨n, by omega⟩ W *
            ((1 - subspaceMass F P W) / qkn + subspaceMass F P W) =
          qkn⁻¹ * chainMarginalProb F P ⟨n, by omega⟩ W +
            (1 - qkn⁻¹) * (chainMarginalProb F P ⟨n, by omega⟩ W * subspaceMass F P W) := by
        ring
      have hprob1 : ∑ W ∈ Wset, chainMarginalProb F P ⟨n, by omega⟩ W = 1 :=
        sum_chainMarginalProb_finrank_eq_one hP ⟨n, by omega⟩
      have hm_eq : ∑ W ∈ Wset, chainMarginalProb F P ⟨n, by omega⟩ W * subspaceMass F P W =
          chainMassMoment F P ⟨n, by omega⟩ := (chainMassMoment_eq_sum P ⟨n, by omega⟩).symm
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hprob1, hm_eq, mul_one]
    have hcoeff_nn : 0 ≤ 1 - qkn⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_qBinom_real q (by omega)))
    have hstep_ih : qkn⁻¹ + (1 - qkn⁻¹) * (qn / qk) ≤
        qkn⁻¹ + (1 - qkn⁻¹) * chainMassMoment F P ⟨n, by omega⟩ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hih hcoeff_nn)
    have hqk_ne : qk ≠ 0 := qBinom_real_ne_zero q (by omega)
    have hqkn_ne : qkn ≠ 0 := qBinom_real_ne_zero q (by omega)
    have hnext : (qBinom q (n + 1) 1 : ℝ) = qn + (q : ℝ) ^ n := by
      dsimp only [qn]; rw [qBinom_one_right, qBinom_one_right, Finset.sum_range_succ]
    have hcalc : qkn⁻¹ + (1 - qkn⁻¹) * (qn / qk) =
        (qBinom q (n + 1) 1 : ℝ) / qk := by
      have h1 : qkn⁻¹ + (1 - qkn⁻¹) * (qn / qk) = (qk - qn) / (qkn * qk) + qn / qk := by
        field_simp [hqk_ne, hqkn_ne]; ring
      rw [hnext, h1, qBinom_one_right_sub q (le_of_lt hn)]
      field_simp [hqk_ne, hqkn_ne]; ring
    linarith [hsum_le, hrhs_id, hlhs_id, hstep_ih, hcalc]

end ChainMassMoment

section AbstractSimplexOptimality

private lemma inv_one_sub_expand {a y : ℝ} (ha : a ≠ 1) (hy : y ≠ 1) :
    (1 - y)⁻¹ =
      (1 - a)⁻¹ + (1 - a)⁻¹ ^ 2 * (y - a) + (y - a) ^ 2 / ((1 - y) * (1 - a) ^ 2) := by
  have ha0 : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  have hy0 : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  field_simp [ha0, hy0]
  ring

/-- Weighted average of values strictly below `1` under normalized nonnegative weights is `< 1`.
-/
theorem jensen_inv_one_sub_lt_one {α : Type*} (s : Finset α) (w f : α → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hsum : ∑ x ∈ s, w x = 1) (hf1 : ∀ x ∈ s, f x < 1) :
    ∑ x ∈ s, w x * f x < 1 := by
  obtain ⟨x₀, hx₀s, hx₀nz⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  have hx₀pos : 0 < w x₀ := lt_of_le_of_ne (hw x₀ hx₀s) hx₀nz.symm
  calc
    ∑ x ∈ s, w x * f x < ∑ x ∈ s, w x := Finset.sum_lt_sum
      (fun x hx ↦ mul_le_of_le_one_right (hw x hx) (hf1 x hx).le)
      ⟨x₀, hx₀s, mul_lt_of_lt_one_right hx₀pos (hf1 x₀ hx₀s)⟩
    _ = 1 := hsum

private lemma jensen_inv_one_sub_identity {α : Type*} (s : Finset α) (w f : α → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hsum : ∑ x ∈ s, w x = 1) (hf1 : ∀ x ∈ s, f x < 1) :
    let a := ∑ x ∈ s, w x * f x
    ∑ x ∈ s, w x * (1 - f x)⁻¹ =
      (1 - a)⁻¹ + ∑ x ∈ s, w x * ((f x - a) ^ 2 / ((1 - f x) * (1 - a) ^ 2)) := by
  intro a
  have ha1 : a < 1 := jensen_inv_one_sub_lt_one s w f hw hsum hf1
  have hterm : ∀ x ∈ s, w x * (1 - f x)⁻¹ = w x * (1 - a)⁻¹ +
      w x * ((1 - a)⁻¹ ^ 2 * (f x - a)) +
      w x * ((f x - a) ^ 2 / ((1 - f x) * (1 - a) ^ 2)) := fun x hx ↦ by
    rw [inv_one_sub_expand ha1.ne (hf1 x hx).ne]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hsum, one_mul]
  have hlin : ∑ x ∈ s, w x * ((1 - a)⁻¹ ^ 2 * (f x - a)) = 0 := by
    have hmul : ∀ x ∈ s, w x * ((1 - a)⁻¹ ^ 2 * (f x - a)) =
        (1 - a)⁻¹ ^ 2 * (w x * f x - w x * a) := fun x _ ↦ by ring
    rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hsum, one_mul]
    change (1 - a)⁻¹ ^ 2 * (a - a) = 0
    rw [sub_self, mul_zero]
  rw [hlin, add_zero]

/-- Jensen's inequality for `y ↦ (1 - y)⁻¹` on `[0, 1)`. -/
theorem jensen_inv_one_sub {α : Type*} (s : Finset α) (w f : α → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hsum : ∑ x ∈ s, w x = 1) (hf1 : ∀ x ∈ s, f x < 1) :
    (1 - ∑ x ∈ s, w x * f x)⁻¹ ≤ ∑ x ∈ s, w x * (1 - f x)⁻¹ := by
  have ha1 : ∑ x ∈ s, w x * f x < 1 := jensen_inv_one_sub_lt_one s w f hw hsum hf1
  rw [jensen_inv_one_sub_identity s w f hw hsum hf1]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun x hx ↦ mul_nonneg (hw x hx)
    (div_nonneg (sq_nonneg _) (mul_nonneg (sub_pos.mpr (hf1 x hx)).le (sq_nonneg _))))

/-- Equality characterization in `jensen_inv_one_sub`. -/
theorem jensen_inv_one_sub_eq_iff {α : Type*} (s : Finset α) (w f : α → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hsum : ∑ x ∈ s, w x = 1) (hf1 : ∀ x ∈ s, f x < 1) :
    ∑ x ∈ s, w x * (1 - f x)⁻¹ = (1 - ∑ x ∈ s, w x * f x)⁻¹ ↔
      ∀ x ∈ s, w x ≠ 0 → f x = ∑ x ∈ s, w x * f x := by
  set a := ∑ x ∈ s, w x * f x
  have ha1 : a < 1 := jensen_inv_one_sub_lt_one s w f hw hsum hf1
  rw [jensen_inv_one_sub_identity s w f hw hsum hf1, add_eq_left]
  have hnn : ∀ x ∈ s, 0 ≤ w x * ((f x - a) ^ 2 / ((1 - f x) * (1 - a) ^ 2)) := fun x hx ↦
    mul_nonneg (hw x hx)
      (div_nonneg (sq_nonneg _) (mul_nonneg (sub_pos.mpr (hf1 x hx)).le (sq_nonneg _)))
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine ⟨fun h x hx hwx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hzero := (mul_eq_zero.mp (h x hx)).resolve_left hwx
    have hden : 0 < (1 - f x) * (1 - a) ^ 2 :=
      mul_pos (sub_pos.mpr (hf1 x hx)) (sq_pos_of_pos (sub_pos.mpr ha1))
    rw [div_eq_zero_iff] at hzero
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hzero.resolve_right hden.ne'))
  · by_cases hwx : w x = 0 <;> simp [hwx, h x hx]

/-- Decomposition of `subspaceMass F P W` into 1-dimensional subspace masses when `P 0 = 0`. -/
theorem subspaceMass_eq_sum_finrank_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Finite V] [Fintype (Submodule F V)] {P : PMF V} (h0 : P 0 = 0) (W : Submodule F V)
    [DecidablePred fun L : Submodule F V ↦ L ≤ W ∧ Module.finrank F L = 1] :
    subspaceMass F P W =
      ∑ L ∈ Finset.univ.filter (fun L : Submodule F V ↦ L ≤ W ∧ Module.finrank F L = 1),
        subspaceMass F P L := by
  classical
  let _ := Fintype.ofFinite V
  have hP0 : (P 0).toReal = 0 := by simp [h0]
  have hmass_nz (U : Submodule F V) :
      subspaceMass F P U =
        ∑ x ∈ Finset.univ.filter (fun x : V ↦ x ∈ U ∧ x ≠ 0), (P x).toReal := by
    rw [subspaceMass_eq_sum_filter,
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (· ∈ U)) (fun x ↦ x ≠ 0),
      Finset.filter_filter, Finset.filter_filter]
    have hzero_sum : (∑ x ∈ Finset.univ.filter (fun x : V ↦ x ∈ U ∧ ¬ x ≠ 0), (P x).toReal) =
        0 := Finset.sum_eq_zero fun x hx ↦ by
      rw [not_not.mp (Finset.mem_filter.mp hx).2.2, hP0]
    rw [hzero_sum, add_zero]
  rw [hmass_nz W]
  have hmap := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun x : V ↦ x ∈ W ∧ x ≠ 0))
    (t := Finset.univ.filter (fun L : Submodule F V ↦ L ≤ W ∧ Module.finrank F L = 1))
    (g := fun x : V ↦ F ∙ x) (f := fun x : V ↦ (P x).toReal)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Submodule.span_singleton_le_iff_mem x W).mpr (Finset.mem_filter.mp hx).2.1,
      finrank_span_singleton (Finset.mem_filter.mp hx).2.2⟩)
  rw [← hmap]
  refine Finset.sum_congr rfl fun L hL ↦ ?_
  rcases (Finset.mem_filter.mp hL).2 with ⟨hLW, hLdim⟩
  have hfib : (Finset.univ.filter (fun x : V ↦ x ∈ W ∧ x ≠ 0)).filter (fun x ↦ F ∙ x = L) =
      Finset.univ.filter (fun x : V ↦ x ∈ L ∧ x ≠ 0) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨_, hx0⟩, hxL⟩ ↦ ⟨hxL ▸ Submodule.mem_span_singleton_self x, hx0⟩,
      fun ⟨hxL, hx0⟩ ↦ ⟨⟨hLW hxL, hx0⟩, Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem x L).mpr hxL)
        (by rw [finrank_span_singleton hx0, hLdim])⟩⟩
  rw [hfib, hmass_nz L]

/-- If `P 0 = 0` and every 1-dimensional subspace has mass `(qBinom q k 1 : ℝ)⁻¹`, then every
subspace `W` has mass `(qBinom q (finrank F W) 1 : ℝ) / (qBinom q k 1 : ℝ)`. -/
theorem subspaceMass_eq_qBinom_div_of_line_subspaceMass_eq {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] {P : PMF V} (h0 : P 0 = 0)
    (hL : ∀ L : Submodule F V, Module.finrank F L = 1 →
      subspaceMass F P L = (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ)⁻¹)
    (W : Submodule F V) :
    subspaceMass F P W =
      (qBinom (Fintype.card F) (Module.finrank F W) 1 : ℝ) /
        (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ) := by
  classical
  have : Finite (Submodule F V) := Finite.of_injective _ SetLike.coe_injective
  let _ := Fintype.ofFinite (Submodule F V)
  let _ := Fintype.ofFinite V
  rw [subspaceMass_eq_sum_finrank_one h0 W]
  have hsum :
      ∑ L ∈ Finset.univ.filter (fun L : Submodule F V ↦ L ≤ W ∧ Module.finrank F L = 1),
          subspaceMass F P L =
        ∑ _L ∈ Finset.univ.filter (fun L : Submodule F V ↦ L ≤ W ∧ Module.finrank F L = 1),
          (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun L hLmem ↦ hL L (Finset.mem_filter.mp hLmem).2.2
  have hcard :
      (Finset.univ.filter (fun L : Submodule F V ↦ L ≤ W ∧ Module.finrank F L = 1)).card =
        qBinom (Fintype.card F) (Module.finrank F W) 1 := by
    convert Submodule.card_le_and_finrank_eq W 1
  rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard, natCast_qBinom, div_eq_mul_inv]

/-- A distribution with `P 0 = 0` and uniform line masses `(qBinom q k 1 : ℝ)⁻¹` automatically has
`SpanningSupport F P` when `V` is nontrivial. -/
theorem spanningSupport_of_line_subspaceMass_eq {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] [Nontrivial V] {P : PMF V} (h0 : P 0 = 0)
    (hL : ∀ L : Submodule F V, Module.finrank F L = 1 →
      subspaceMass F P L = (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ)⁻¹) :
    SpanningSupport F P := by
  have : Module.Finite F V := .of_finite
  rw [spanningSupport_iff_forall_subspaceMass_lt_one]
  intro W hW
  rw [subspaceMass_eq_qBinom_div_of_line_subspaceMass_eq h0 hL W,
    div_lt_one (qBinom_real_pos (Fintype.card F) Module.finrank_pos)]
  have hdiff := qBinom_one_right_sub (Fintype.card F) (Submodule.finrank_lt hW).le
  have hpos1 : (0 : ℝ) < (Fintype.card F : ℝ) ^ Module.finrank F W :=
    pow_pos (by exact_mod_cast Fintype.card_pos (α := F)) _
  have hpos2 : (0 : ℝ) <
      (qBinom (Fintype.card F) (Module.finrank F V - Module.finrank F W) 1 : ℝ) :=
    qBinom_real_pos (Fintype.card F) (Nat.sub_pos_of_lt (Submodule.finrank_lt hW))
  linarith [mul_pos hpos1 hpos2]

private lemma simplex_term_le_marginal {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [Finite V] [Fintype (Submodule F V)] {P : PMF V}
    (hP : SpanningSupport F P) (j : Fin (Module.finrank F V))
    [DecidablePred fun W : Submodule F V ↦ Module.finrank F W = j.1] :
    (((Fintype.card F : ℝ) ^ Module.finrank F V - 1) /
        ((Fintype.card F : ℝ) ^ Module.finrank F V - (Fintype.card F : ℝ) ^ j.1)) ≤
      (1 - chainMassMoment F P j.castSucc)⁻¹ ∧
    (1 - chainMassMoment F P j.castSucc)⁻¹ ≤
      ∑ W ∈ Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = j.1),
        chainMarginalProb F P j.castSucc W * (1 - subspaceMass F P W)⁻¹ := by
  have : Module.Finite F V := .of_finite
  have hq2 : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
  set s := Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = j.1)
  have hf1 : ∀ W ∈ s, subspaceMass F P W < 1 := fun W hW ↦ by
    have hdim : Module.finrank F W = j.1 := (Finset.mem_filter.mp hW).2
    have hWtop : W ≠ ⊤ := fun htop ↦ by rw [htop, finrank_top] at hdim; have := j.2; omega
    exact (spanningSupport_iff_forall_subspaceMass_lt_one P).mp hP W hWtop
  have hjensen : (1 - chainMassMoment F P j.castSucc)⁻¹ ≤
      ∑ W ∈ s, chainMarginalProb F P j.castSucc W * (1 - subspaceMass F P W)⁻¹ := by
    rw [chainMassMoment_eq_sum]
    simp_rw [Fin.val_castSucc]
    exact jensen_inv_one_sub s (chainMarginalProb F P j.castSucc) (subspaceMass F P)
      (fun W _ ↦ chainMarginalProb_nonneg P j.castSucc W)
      (by simpa only [Fin.val_castSucc] using sum_chainMarginalProb_finrank_eq_one hP j.castSucc)
      hf1
  have hden_pos : 0 < 1 - chainMassMoment F P j.castSucc :=
    sub_pos.mpr (chainMassMoment_lt_one hP j)
  have hmono := inv_anti₀ hden_pos (sub_le_sub_left (chainMassMoment_ge_qBinom hP j) 1)
  rw [inv_one_sub_qBinom_div_qBinom hq2 j.2] at hmono
  exact ⟨hmono, hjensen⟩

/-- Abstract simplex lower bound on `coverageDepth F P` for any spanning distribution `P` on a
nontrivial finite vector space `V`. -/
theorem simplex_lower_bound {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    [Finite V] [Nontrivial V] {P : PMF V} (hP : SpanningSupport F P) :
    ∑ j ∈ Finset.range (Module.finrank F V),
        (((Fintype.card F : ℝ) ^ Module.finrank F V - 1) /
          ((Fintype.card F : ℝ) ^ Module.finrank F V - (Fintype.card F : ℝ) ^ j)) ≤
      coverageDepth F P := by
  classical
  have : Finite (Submodule F V) := Finite.of_injective _ SetLike.coe_injective
  let _ := Fintype.ofFinite (Submodule F V)
  rw [coverageDepth_eq_sum_fin_marginal hP, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum fun j _ ↦
    (simplex_term_le_marginal hP j).1.trans (simplex_term_le_marginal hP j).2

/-- Equality characterization for the abstract simplex lower bound: `coverageDepth F P` attains
the lower bound iff `P 0 = 0` and every 1-dim subspace has mass `(qBinom q k 1 : ℝ)⁻¹`. -/
theorem coverageDepth_eq_simplex_lower_bound_iff {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] [Nontrivial V] {P : PMF V}
    (hP : SpanningSupport F P) :
    coverageDepth F P =
      ∑ j ∈ Finset.range (Module.finrank F V),
        (((Fintype.card F : ℝ) ^ Module.finrank F V - 1) /
          ((Fintype.card F : ℝ) ^ Module.finrank F V - (Fintype.card F : ℝ) ^ j)) ↔
      P 0 = 0 ∧ ∀ L : Submodule F V, Module.finrank F L = 1 →
        subspaceMass F P L = (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ)⁻¹ := by
  classical
  have : Module.Finite F V := .of_finite
  have : Finite (Submodule F V) := Finite.of_injective _ SetLike.coe_injective
  let _ := Fintype.ofFinite (Submodule F V)
  let _ := Fintype.ofFinite V
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Nat.succ_le_of_lt Fintype.one_lt_card
  have hk_pos : 0 < Module.finrank F V := Module.finrank_pos
  constructor
  · intro heq
    let T (j : Fin (Module.finrank F V)) : ℝ :=
      ((q : ℝ) ^ Module.finrank F V - 1) / ((q : ℝ) ^ Module.finrank F V - (q : ℝ) ^ j.1)
    let B (j : Fin (Module.finrank F V)) : ℝ :=
      ∑ W ∈ Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = j.1),
        chainMarginalProb F P j.castSucc W * (1 - subspaceMass F P W)⁻¹
    have hTB : ∀ j : Fin (Module.finrank F V), T j ≤ B j := fun j ↦
      (simplex_term_le_marginal hP j).1.trans (simplex_term_le_marginal hP j).2
    have hsum_eq : ∑ j : Fin (Module.finrank F V), T j = ∑ j : Fin (Module.finrank F V), B j := by
      dsimp only [T]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ ((q : ℝ) ^ Module.finrank F V - 1) /
        ((q : ℝ) ^ Module.finrank F V - (q : ℝ) ^ j)), ← coverageDepth_eq_sum_fin_marginal hP]
      exact heq.symm
    have hterm_eq : ∀ j : Fin (Module.finrank F V), T j = B j := fun j ↦
      (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ ↦ hTB i)).mp hsum_eq j
        (Finset.mem_univ j)
    have hmom_eq : ∀ j : Fin (Module.finrank F V),
        chainMassMoment F P j.castSucc =
          (qBinom q j.1 1 : ℝ) / (qBinom q (Module.finrank F V) 1 : ℝ) := fun j ↦ by
      have ⟨hmono, hjensen⟩ := simplex_term_le_marginal hP j
      have hinv_eq : (1 - chainMassMoment F P j.castSucc)⁻¹ =
          (1 - (qBinom q j.1 1 : ℝ) / (qBinom q (Module.finrank F V) 1 : ℝ))⁻¹ := by
        rw [inv_one_sub_qBinom_div_qBinom hq2 j.2]
        exact (le_antisymm hmono (hjensen.trans_eq (hterm_eq j).symm)).symm
      linarith [inv_inj.mp hinv_eq]
    have hP0_toReal : (P 0).toReal = 0 := by
      have hm0 := hmom_eq ⟨0, hk_pos⟩
      rw [show (⟨0, hk_pos⟩ : Fin (Module.finrank F V)).castSucc = 0 from rfl,
        chainMassMoment_zero hP, Fin.val_mk, qBinom_zero_left_succ, zero_div] at hm0
      exact hm0
    have hP0 : P 0 = 0 :=
      ((ENNReal.toReal_eq_zero_iff (P 0)).mp hP0_toReal).resolve_right (PMF.apply_ne_top P 0)
    refine ⟨hP0, fun L hL ↦ ?_⟩
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_pos) with hk1 | hk2
    · have hLtop : L = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
      rw [hLtop, subspaceMass_top, ← hk1, qBinom_self, inv_one]
    · set j₁ : Fin (Module.finrank F V) := ⟨1, hk2⟩
      have hj1_cast : j₁.castSucc = (⟨0, hk_pos⟩ : Fin (Module.finrank F V)).succ := rfl
      let s₁ := Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = 1)
      have hprob_line (W : Submodule F V) (hW : W ∈ s₁) :
          chainMarginalProb F P j₁.castSucc W = subspaceMass F P W := by
        rw [hj1_cast, chainMarginalProb_one hP (Finset.mem_filter.mp hW).2,
          hP0_toReal, sub_zero, sub_zero, div_one]
      have hsum_L : ∑ W ∈ s₁, subspaceMass F P W = 1 := by
        have hprob1 := sum_chainMarginalProb_finrank_eq_one hP j₁.castSucc
        rw [show (j₁.castSucc : ℕ) = 1 from rfl] at hprob1
        rw [← hprob1]
        exact Finset.sum_congr rfl fun W hW ↦ (hprob_line W hW).symm
      set c : ℝ := (qBinom q (Module.finrank F V) 1 : ℝ)⁻¹
      have hsum_sq : ∑ W ∈ s₁, subspaceMass F P W ^ 2 = c := by
        have hA1 : chainMassMoment F P j₁.castSucc = ∑ W ∈ s₁, subspaceMass F P W ^ 2 := by
          rw [chainMassMoment_eq_sum]
          exact Finset.sum_congr rfl fun W hW ↦ by rw [hprob_line W hW, sq]
        rw [← hA1, hmom_eq j₁]
        simp [j₁, c, qBinom_self, div_eq_mul_inv]
      have hs1_card : (s₁.card : ℝ) = (qBinom q (Module.finrank F V) 1 : ℝ) := by
        have hs1_nat : s₁.card = qBinom q (Module.finrank F V) 1 := by
          dsimp only [s₁, q]; convert Submodule.card_finrank_eq (F := F) (V := V) 1
        rw [hs1_nat, natCast_qBinom]
      have hvar : ∑ W ∈ s₁, (subspaceMass F P W - c) ^ 2 = 0 := by
        have hexp : ∀ W ∈ s₁, (subspaceMass F P W - c) ^ 2 =
            subspaceMass F P W ^ 2 - 2 * c * subspaceMass F P W + c ^ 2 := fun W _ ↦ by ring
        rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hsum_sq, hsum_L, hs1_card]
        have hcc : (qBinom q (Module.finrank F V) 1 : ℝ) * c = 1 :=
          mul_inv_cancel₀ (qBinom_real_ne_zero q hk_pos)
        calc
          c - 2 * c * 1 + (qBinom q (Module.finrank F V) 1 : ℝ) * c ^ 2
              = c - 2 * c + ((qBinom q (Module.finrank F V) 1 : ℝ) * c) * c := by ring
          _ = 0 := by rw [hcc]; ring
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun W _ ↦ sq_nonneg _)).mp hvar
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hzero L
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩)))
  · rintro ⟨h0, hL⟩
    rw [coverageDepth_eq_sum_fin_marginal hP, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm :
        ∑ W ∈ Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = j.1),
            chainMarginalProb F P j.castSucc W * (1 - subspaceMass F P W)⁻¹ =
          ∑ W ∈ Finset.univ.filter (fun W : Submodule F V ↦ Module.finrank F W = j.1),
            chainMarginalProb F P j.castSucc W *
              (1 - (qBinom q j.1 1 : ℝ) / (qBinom q (Module.finrank F V) 1 : ℝ))⁻¹ :=
      Finset.sum_congr rfl fun W hW ↦ by
        rw [subspaceMass_eq_qBinom_div_of_line_subspaceMass_eq h0 hL W,
          (Finset.mem_filter.mp hW).2]
    have hprob1 := sum_chainMarginalProb_finrank_eq_one hP j.castSucc
    simp only [Fin.val_castSucc] at hprob1
    rw [hterm, ← Finset.sum_mul, hprob1, one_mul, inv_one_sub_qBinom_div_qBinom hq2 j.2]

/-- If `P 0 = 0` and every 1-dimensional subspace has mass `(qBinom q k 1 : ℝ)⁻¹`, then
`coverageDepth F P` equals the simplex lower bound. -/
theorem coverageDepth_eq_simplex_of_line_subspaceMass_eq {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] [Nontrivial V] {P : PMF V} (h0 : P 0 = 0)
    (hL : ∀ L : Submodule F V, Module.finrank F L = 1 →
      subspaceMass F P L = (qBinom (Fintype.card F) (Module.finrank F V) 1 : ℝ)⁻¹) :
    coverageDepth F P =
      ∑ j ∈ Finset.range (Module.finrank F V),
        (((Fintype.card F : ℝ) ^ Module.finrank F V - 1) /
          ((Fintype.card F : ℝ) ^ Module.finrank F V - (Fintype.card F : ℝ) ^ j)) :=
  (coverageDepth_eq_simplex_lower_bound_iff
    (spanningSupport_of_line_subspaceMass_eq h0 hL)).mpr ⟨h0, hL⟩

end AbstractSimplexOptimality

section CodingSimplexOptimality

/-- Cardinality of projective space `ℙ F V` equals `qBinom (Fintype.card F) (finrank F V) 1`. -/
theorem card_projectivization_eq_qBinom (F V : Type*) [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [Fintype (ℙ F V)] :
    Fintype.card (ℙ F V) = qBinom (Fintype.card F) (Module.finrank F V) 1 := by
  rw [qBinom_one_right, Fintype.card_eq_nat_card, Projectivization.card_of_finrank F V rfl,
    Nat.card_eq_fintype_card]

/-- Cardinality of projective space `ℙ F V` equals `(|F| ^ finrank F V - 1) / (|F| - 1)`. -/
theorem card_projectivization_eq_div (F V : Type*) [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [Fintype (ℙ F V)] :
    Fintype.card (ℙ F V) =
      (Fintype.card F ^ Module.finrank F V - 1) / (Fintype.card F - 1) := by
  rw [card_projectivization_eq_qBinom, qBinom_one_right_eq_nat_div Fintype.one_lt_card]

/-- Lower bound on `matrixCoverageDepth G` for any full-row-rank `k × ι` matrix (`1 ≤ k`). -/
theorem simplex_lower_bound_matrix {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [Nonempty ι]
    {k : ℕ} (hk : 1 ≤ k) (G : Matrix (Fin k) ι F) (hrank : G.rank = k) :
    ∑ j ∈ Finset.range k,
        (((Fintype.card F : ℝ) ^ k - 1) /
          ((Fintype.card F : ℝ) ^ k - (Fintype.card F : ℝ) ^ j)) ≤
      matrixCoverageDepth G := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hsp : SpanningSupport F (colProbDist G) :=
    (spanningSupport_colProbDist_iff G).mpr (by simpa [Fintype.card_fin] using hrank)
  have h := simplex_lower_bound hsp
  simpa [matrixCoverageDepth_def, Module.finrank_fin_fun] using h

private lemma exists_projectivization_eq_line {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {L : Submodule F V} (hL : Module.finrank F L = 1) :
    ∃ p : ℙ F V, p.submodule = L := by
  have : FiniteDimensional F L := Module.finite_of_finrank_pos (by omega)
  have hLne : L ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hL; exact zero_ne_one hL
  obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLne
  refine ⟨Projectivization.mk F v hv0, ?_⟩
  rw [Projectivization.submodule_mk]
  exact Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem v L).mpr hvL)
    (by rw [finrank_span_singleton hv0, hL])

private lemma finrank_projectivization_submodule {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (p : ℙ F V) :
    Module.finrank F p.submodule = 1 := by
  induction p using Projectivization.ind with | h v hv =>
  rw [Projectivization.submodule_mk, finrank_span_singleton hv]

/-- Equality characterization for `matrixCoverageDepth G` in terms of `zeroColCount G` and
`colDirCount G`. -/
theorem simplex_eq_colDirCount_iff_matrix {F ι : Type*} [Field F] [Fintype F] [Fintype ι]
    [Nonempty ι] {k : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card ι = (Fintype.card F ^ k - 1) / (Fintype.card F - 1))
    (G : Matrix (Fin k) ι F) (hrank : G.rank = k) :
    matrixCoverageDepth G =
      ∑ j ∈ Finset.range k,
        (((Fintype.card F : ℝ) ^ k - 1) /
          ((Fintype.card F : ℝ) ^ k - (Fintype.card F : ℝ) ^ j)) ↔
      zeroColCount G = 0 ∧ ∀ p : ℙ F (Fin k → F), colDirCount G p = 1 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hsp : SpanningSupport F (colProbDist G) :=
    (spanningSupport_colProbDist_iff G).mpr (by simpa [Fintype.card_fin] using hrank)
  rw [matrixCoverageDepth_def]
  have hiff := coverageDepth_eq_simplex_lower_bound_iff hsp
  simp only [Module.finrank_fin_fun] at hiff
  rw [hiff]
  have hN : (Fintype.card ι : ℝ) = (qBinom (Fintype.card F) k 1 : ℝ) := by
    rw [← natCast_qBinom, hcard, ← qBinom_one_right_eq_nat_div Fintype.one_lt_card]
  have hNpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hz_iff : colProbDist G 0 = 0 ↔ zeroColCount G = 0 := by
    constructor
    · intro h0
      have htr : (colProbDist G 0).toReal = 0 := by simp [h0]
      rw [colProbDist_zero_toReal, div_eq_zero_iff] at htr
      exact_mod_cast htr.resolve_right hNpos.ne'
    · intro hz
      have htr : (colProbDist G 0).toReal = 0 := by
        rw [colProbDist_zero_toReal, hz, Nat.cast_zero, zero_div]
      exact ((ENNReal.toReal_eq_zero_iff (colProbDist G 0)).mp htr).resolve_right
        (PMF.apply_ne_top _ _)
  constructor
  · rintro ⟨h0, hL⟩
    have hz : zeroColCount G = 0 := hz_iff.mp h0
    refine ⟨hz, fun p ↦ ?_⟩
    have hmass := hL p.submodule (finrank_projectivization_submodule p)
    rw [subspaceMass_colProbDist_submodule, hz, Nat.cast_zero, add_zero, ← hN,
      div_eq_mul_inv, ← one_mul (Fintype.card ι : ℝ)⁻¹] at hmass
    have hdir_real : (colDirCount G p : ℝ) = 1 :=
      mul_right_cancel₀ (inv_ne_zero hNpos.ne') (by simpa using hmass)
    exact_mod_cast hdir_real
  · rintro ⟨hz, hdir⟩
    refine ⟨hz_iff.mpr hz, fun L hL ↦ ?_⟩
    obtain ⟨p, rfl⟩ := exists_projectivization_eq_line hL
    rw [subspaceMass_colProbDist_submodule, hz, hdir p, Nat.cast_one, Nat.cast_zero, add_zero,
      one_div, hN]

private def simplexGenMatrix (F V : Type*) [Field F] [AddCommGroup V] [Module F V]
    [Finite V] :
    Matrix (Fin (Module.finrank F V)) (ℙ F V) F :=
  let _ : Module.Finite F V := .of_finite
  let e : V ≃ₗ[F] (Fin (Module.finrank F V) → F) := (Module.finBasis F V).equivFun
  Matrix.of fun i p ↦ e p.rep i

private lemma generatedBy_simplexGenMatrix (F V : Type*) [Field F] [AddCommGroup V]
    [Module F V] [Finite V] :
    (simplexGenMatrix F V).generatedBy = TauCeti.simplexCode F V := by
  have : Module.Finite F V := .of_finite
  let e : V ≃ₗ[F] (Fin (Module.finrank F V) → F) := (Module.finBasis F V).equivFun
  ext w
  rw [Matrix.mem_generatedBy_iff, TauCeti.mem_simplexCode]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨∑ i : Fin (Module.finrank F V), a i • ((LinearMap.proj i).comp e.toLinearMap), ?_⟩
    ext p
    simp only [TauCeti.projectiveEvalLinearMap_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul, Matrix.vecMul, dotProduct]
    rfl
  · rintro ⟨φ, rfl⟩
    refine ⟨fun i ↦ φ (e.symm (Pi.single i 1)), ?_⟩
    ext p
    simp only [TauCeti.projectiveEvalLinearMap_apply, Matrix.vecMul, dotProduct]
    change ∑ i : Fin (Module.finrank F V), φ (e.symm (Pi.single i 1)) * e p.rep i = φ p.rep
    have hrep : p.rep = ∑ i : Fin (Module.finrank F V), e p.rep i • e.symm (Pi.single i 1) := by
      apply e.injective; rw [map_sum]; simp_rw [map_smul, e.apply_symm_apply]
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hrep, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- Coverage depth of `TauCeti.simplexCode F V` for any nontrivial finite space `V`. -/
theorem codeCoverageDepth_simplexCode (F V : Type*) [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [Finite V] [Nontrivial V] [Fintype (ℙ F V)] :
    codeCoverageDepth (TauCeti.simplexCode F V) =
      ∑ j ∈ Finset.range (Module.finrank F V),
        (((Fintype.card F : ℝ) ^ Module.finrank F V - 1) /
          ((Fintype.card F : ℝ) ^ Module.finrank F V - (Fintype.card F : ℝ) ^ j)) := by
  have : Module.Finite F V := .of_finite
  let k := Module.finrank F V
  let e : V ≃ₗ[F] (Fin k → F) := (Module.finBasis F V).equivFun
  let G : Matrix (Fin k) (ℙ F V) F := simplexGenMatrix F V
  have hgen : G.generatedBy = TauCeti.simplexCode F V := generatedBy_simplexGenMatrix F V
  have hrank : G.rank = k := by
    rw [← Matrix.finrank_generatedBy, hgen, TauCeti.finrank_simplexCode]
  have hcode : codeCoverageDepth (TauCeti.simplexCode F V) = matrixCoverageDepth G :=
    codeCoverageDepth_eq_matrixCoverageDepth_of_generatedBy hgen.symm
      (by simpa [Fintype.card_fin] using hrank)
  have hcol_eq (p : ℙ F V) : G.col p = e p.rep := rfl
  have hz : zeroColCount G = 0 := by
    classical
    rw [zeroColCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ h0
    rw [hcol_eq] at h0
    exact p.rep_ne_zero (e.injective (by simpa using h0))
  have hdir : ∀ q : ℙ F (Fin k → F), colDirCount G q = 1 := fun q ↦ by
    classical
    let pmap : ℙ F V ≃ ℙ F (Fin k → F) :=
      { toFun := Projectivization.map e.toLinearMap e.injective
        invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
        left_inv p := by induction p using Projectivization.ind with | h v hv =>
          simp [Projectivization.map_mk]
        right_inv p := by induction p using Projectivization.ind with | h v hv =>
          simp [Projectivization.map_mk] }
    have hpmap_mk (p : ℙ F V) (hp : G.col p ≠ 0) :
        pmap p = Projectivization.mk F (G.col p) hp := by
      have hp' : e p.rep ≠ 0 := by rwa [← hcol_eq p]
      have h1 : pmap p = Projectivization.mk F (e p.rep) hp' := by
        conv_lhs => rw [← Projectivization.mk_rep p]
        exact Projectivization.map_mk e.toLinearMap e.injective p.rep p.rep_ne_zero
      exact h1.trans ((Projectivization.mk_eq_mk_iff' F (e p.rep) (G.col p) hp' hp).mpr
        ⟨1, by rw [one_smul, hcol_eq]⟩)
    rw [colDirCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
    have hq_nz : G.col (pmap.symm q) ≠ 0 := by
      rw [hcol_eq]; exact (map_ne_zero_iff e e.injective).mpr (pmap.symm q).rep_ne_zero
    refine ⟨⟨pmap.symm q, hq_nz, (hpmap_mk _ hq_nz).symm.trans (pmap.apply_symm_apply q)⟩,
      fun ⟨p, hp, hmkp⟩ ↦ Subtype.ext (pmap.injective ?_)⟩
    rw [hpmap_mk p hp, hmkp, pmap.apply_symm_apply]
  rw [hcode]
  exact (simplex_eq_colDirCount_iff_matrix Module.finrank_pos
    (card_projectivization_eq_div F V) G hrank).mpr ⟨hz, hdir⟩

/-- Closed-form algebraic identity equating the simplex coverage depth to Bertuzzo et al.'s
formula `k + ∑ i ∈ Icc 1 k, (q ^ (i - 1) - 1) / (q ^ k - q ^ (i - 1))`. -/
theorem simplex_coverageDepth_eq_bertuzzo {q : ℕ} (hq : 1 < q) (k : ℕ) :
    ∑ j ∈ Finset.range k,
        (((q : ℝ) ^ k - 1) / ((q : ℝ) ^ k - (q : ℝ) ^ j)) =
      (k : ℝ) + ∑ i ∈ Finset.Icc 1 k,
        (((q : ℝ) ^ (i - 1) - 1) / ((q : ℝ) ^ k - (q : ℝ) ^ (i - 1))) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hterm : ∀ j ∈ Finset.range k,
      ((q : ℝ) ^ k - 1) / ((q : ℝ) ^ k - (q : ℝ) ^ j) =
        1 + ((q : ℝ) ^ j - 1) / ((q : ℝ) ^ k - (q : ℝ) ^ j) := fun j hj ↦ by
    have hjlt : j < k := Finset.mem_range.mp hj
    have hpow : (q : ℝ) ^ j < (q : ℝ) ^ k := pow_lt_pow_right₀ hqR hjlt
    have hden : (q : ℝ) ^ k - (q : ℝ) ^ j ≠ 0 := by linarith
    field_simp [hden]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ by
      have := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun _ _ _ _ h ↦ by omega) (fun i hi ↦ by
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
      exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩)
    fun j _ ↦ by simp

/-- Bertuzzo et al. closed formula for `codeCoverageDepth (TauCeti.simplexCode F V)`. -/
theorem codeCoverageDepth_simplexCode_eq_bertuzzo (F V : Type*) [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Finite V] [Nontrivial V] [Fintype (ℙ F V)] :
    codeCoverageDepth (TauCeti.simplexCode F V) =
      (Module.finrank F V : ℝ) + ∑ i ∈ Finset.Icc 1 (Module.finrank F V),
        (((Fintype.card F : ℝ) ^ (i - 1) - 1) /
          ((Fintype.card F : ℝ) ^ Module.finrank F V - (Fintype.card F : ℝ) ^ (i - 1))) := by
  rw [codeCoverageDepth_simplexCode, simplex_coverageDepth_eq_bertuzzo Fintype.one_lt_card]

private lemma isMonomialEquivalent_simplexCode_of_colDirCount {F ι : Type*} [Field F] [Fintype ι]
    {k : ℕ} (G : Matrix (Fin k) ι F) (hz : zeroColCount G = 0)
    (hdir : ∀ p : ℙ F (Fin k → F), colDirCount G p = 1) :
    TauCeti.IsMonomialEquivalent G.generatedBy (TauCeti.simplexCode F (Fin k → F)) := by
  classical
  have hcol_ne : ∀ j : ι, G.col j ≠ 0 := fun j h0 ↦ by
    have hpos : 0 < (Finset.univ.filter fun j' : ι ↦ G.col j' = 0).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
    rw [← zeroColCount_eq_card_filter, hz] at hpos; exact Nat.lt_irrefl 0 hpos
  let f : ι → ℙ F (Fin k → F) := fun j ↦ Projectivization.mk F (G.col j) (hcol_ne j)
  have hf_bij : Function.Bijective f := (Function.bijective_iff_existsUnique f).mpr fun p ↦ by
    have hp1 : Fintype.card {j : ι // f j = p} = 1 := by
      rw [← hdir p, colDirCount_def, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun j ↦
        ⟨fun h ↦ ⟨hcol_ne j, h⟩, fun ⟨_, h⟩ ↦ h⟩)
    obtain ⟨⟨j, hj⟩, huniq⟩ := Fintype.card_eq_one_iff.mp hp1
    exact ⟨j, hj, fun j' hj' ↦ congrArg Subtype.val (huniq ⟨j', hj'⟩)⟩
  let e : ι ≃ ℙ F (Fin k → F) := Equiv.ofBijective f hf_bij
  have hu_ex : ∀ j : ι, ∃ a : Fˣ, (a : F) • G.col j = (e j).rep := fun j ↦ by
    have hmk : Projectivization.mk F (G.col j) (hcol_ne j) =
        Projectivization.mk F (e j).rep (e j).rep_ne_zero := by
      change f j = _; rw [Projectivization.mk_rep]; rfl
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F (G.col j) (e j).rep (hcol_ne j)
      (e j).rep_ne_zero).mp hmk
    exact ⟨a⁻¹, by
      have ha' : (a : F) • (e j).rep = G.col j := by simpa [Units.smul_def] using ha
      rw [← ha', Units.val_inv_eq_inv_val, smul_smul, inv_mul_cancel₀ a.ne_zero, one_smul]⟩
  choose u hu using hu_ex
  rw [TauCeti.isMonomialEquivalent_iff]
  refine ⟨u, e, ?_⟩
  ext w
  rw [Submodule.mem_map_equiv, TauCeti.mem_simplexCode, Matrix.mem_generatedBy_iff]
  have hdual_apply (a v : Fin k → F) :
      (∑ i : Fin k, a i * v i) =
        (∑ i : Fin k, a i • (LinearMap.proj i : Module.Dual F (Fin k → F))) v := by
    simp [LinearMap.sum_apply, smul_eq_mul]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨∑ i : Fin k, a i • (LinearMap.proj i : Module.Dual F (Fin k → F)), ?_⟩
    ext p
    rw [TauCeti.projectiveEvalLinearMap_apply, ← hdual_apply]
    have hsymm := congrFun ha (e.symm p)
    have hp := monomialEquiv_apply u e ((monomialEquiv u e).symm w) p
    rw [LinearEquiv.apply_symm_apply] at hp
    have hwp : w p = (u (e.symm p) : F) * ∑ i : Fin k, a i * G.col (e.symm p) i := by
      simp only [Matrix.vecMul, dotProduct] at hsymm
      rw [hp, ← hsymm]; rfl
    rw [hwp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrep_i := congrFun (hu (e.symm p)) i
    simp only [Pi.smul_apply, smul_eq_mul, e.apply_symm_apply] at hrep_i
    rw [← hrep_i]; ring
  · rintro ⟨φ, rfl⟩
    refine ⟨fun i ↦ φ (Pi.single i 1), ?_⟩
    rw [LinearEquiv.eq_symm_apply]
    ext p
    rw [monomialEquiv_apply, TauCeti.projectiveEvalLinearMap_apply]
    simp only [Matrix.vecMul, dotProduct]
    have hrep : p.rep = ∑ i : Fin k, p.rep i • Pi.single i (1 : F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [Finset.mul_sum]
    calc
      ∑ i : Fin k, (u (e.symm p) : F) * (φ (Pi.single i 1) * G i (e.symm p))
          = ∑ i : Fin k, φ (Pi.single i 1) * p.rep i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hrep_i := congrFun (hu (e.symm p)) i
            simp only [Pi.smul_apply, smul_eq_mul, e.apply_symm_apply] at hrep_i
            rw [← hrep_i, Matrix.col_apply]
            ring
      _ = φ p.rep := by
            conv_rhs => rw [hrep, map_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- A matrix of size `k × n` with `n = (q^k - 1)/(q - 1)` has no zero columns and every
projective direction represented once iff its row space is monomially equivalent to the `q`-ary
simplex code. -/
theorem simplex_colDirCount_iff_isMonomialEquivalent {F ι : Type*} [Field F] [Fintype F]
    [Fintype ι] [Nonempty ι] {k : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card ι = (Fintype.card F ^ k - 1) / (Fintype.card F - 1))
    (G : Matrix (Fin k) ι F) :
    (zeroColCount G = 0 ∧ ∀ p : ℙ F (Fin k → F), colDirCount G p = 1) ↔
      TauCeti.IsMonomialEquivalent G.generatedBy (TauCeti.simplexCode F (Fin k → F)) := by
  refine ⟨fun ⟨hz, hdir⟩ ↦ isMonomialEquivalent_simplexCode_of_colDirCount G hz hdir,
    fun hmono ↦ ?_⟩
  have hfin : Finite (ℙ F (Fin k → F)) :=
    (Projectivization.finite_iff_of_finite F (Fin k → F)).mpr inferInstance
  let _ := Fintype.ofFinite (ℙ F (Fin k → F))
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hrank : G.rank = k := by
    rw [← Matrix.finrank_generatedBy, hmono.finrank_eq, TauCeti.finrank_simplexCode,
      Module.finrank_fin_fun]
  have hcode : matrixCoverageDepth G = codeCoverageDepth (TauCeti.simplexCode F (Fin k → F)) := by
    rw [← codeCoverageDepth_eq_matrixCoverageDepth_of_generatedBy rfl
      (by simpa [Fintype.card_fin] using hrank)]
    exact IsMonomialEquivalent.codeCoverageDepth_eq hmono
  rw [codeCoverageDepth_simplexCode, Module.finrank_fin_fun] at hcode
  exact (simplex_eq_colDirCount_iff_matrix hk hcard G hrank).mp hcode

/-- A full-row-rank `k × n` matrix with `n = (q^k - 1)/(q - 1)` attains the simplex lower bound
iff its row space is monomially equivalent to the `q`-ary simplex code. -/
theorem simplex_eq_iff_matrix {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [Nonempty ι]
    {k : ℕ} (hk : 1 ≤ k)
    (hcard : Fintype.card ι = (Fintype.card F ^ k - 1) / (Fintype.card F - 1))
    (G : Matrix (Fin k) ι F) (hrank : G.rank = k) :
    matrixCoverageDepth G =
      ∑ j ∈ Finset.range k,
        (((Fintype.card F : ℝ) ^ k - 1) /
          ((Fintype.card F : ℝ) ^ k - (Fintype.card F : ℝ) ^ j)) ↔
      TauCeti.IsMonomialEquivalent G.generatedBy (TauCeti.simplexCode F (Fin k → F)) :=
  (simplex_eq_colDirCount_iff_matrix hk hcard G hrank).trans
    (simplex_colDirCount_iff_isMonomialEquivalent hk hcard G)

/-- Optimal coverage depth at simplex parameters `[n, k]_q` with `n = (q^k - 1)/(q - 1)`. -/
theorem optCoverageDepth_simplex {F : Type*} [Field F] [Fintype F] {k : ℕ} (hk : 1 ≤ k) :
    optCoverageDepth F ((Fintype.card F ^ k - 1) / (Fintype.card F - 1)) k =
      ∑ j ∈ Finset.range k,
        (((Fintype.card F : ℝ) ^ k - 1) /
          ((Fintype.card F : ℝ) ^ k - (Fintype.card F : ℝ) ^ j)) := by
  set n := (Fintype.card F ^ k - 1) / (Fintype.card F - 1)
  have hn : 0 < n := div_q_sub_one_pos Fintype.one_lt_card hk
  have hkn : k ≤ n := k_le_div_q_sub_one Fintype.one_lt_card k
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hge :
      ∑ j ∈ Finset.range k,
        (((Fintype.card F : ℝ) ^ k - 1) /
          ((Fintype.card F : ℝ) ^ k - (Fintype.card F : ℝ) ^ j)) ≤
        optCoverageDepth F n k :=
    (le_optCoverageDepth_iff_matrix hn hkn _).mpr fun G hrank ↦
      simplex_lower_bound_matrix hk G hrank
  have hfin : Finite (ℙ F (Fin k → F)) :=
    (Projectivization.finite_iff_of_finite F (Fin k → F)).mpr inferInstance
  let _ := Fintype.ofFinite (ℙ F (Fin k → F))
  have hcard : Fintype.card (Fin n) = Fintype.card (ℙ F (Fin k → F)) := by
    rw [Fintype.card_fin, card_projectivization_eq_div, Module.finrank_fin_fun]
  let e : Fin n ≃ ℙ F (Fin k → F) := Fintype.equivOfCardEq hcard
  let C : LinearCode F (Fin n) := TauCeti.reindex (TauCeti.simplexCode F (Fin k → F)) e
  have hCk : Module.finrank F C = k := by
    rw [TauCeti.finrank_reindex, TauCeti.finrank_simplexCode, Module.finrank_fin_fun]
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hC_depth : codeCoverageDepth C =
      ∑ j ∈ Finset.range k,
        (((Fintype.card F : ℝ) ^ k - 1) /
          ((Fintype.card F : ℝ) ^ k - (Fintype.card F : ℝ) ^ j)) := by
    rw [codeCoverageDepth_reindex, codeCoverageDepth_simplexCode, Module.finrank_fin_fun]
  exact le_antisymm ((optCoverageDepth_le hCk).trans_eq hC_depth) hge

/-- Every optimal `[(q^k - 1)/(q - 1), k]_q` code is monomially equivalent to the `q`-ary
simplex code. -/
theorem codeCoverageDepth_eq_opt_iff_simplex {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hk : 1 ≤ k)
    (C : LinearCode F (Fin ((Fintype.card F ^ k - 1) / (Fintype.card F - 1))))
    (hC : Module.finrank F C = k) :
    let n := (Fintype.card F ^ k - 1) / (Fintype.card F - 1)
    let _ : Nonempty (Fin n) := ⟨⟨0, div_q_sub_one_pos Fintype.one_lt_card hk⟩⟩
    codeCoverageDepth C = optCoverageDepth F n k ↔
      TauCeti.IsMonomialEquivalent C (TauCeti.simplexCode F (Fin k → F)) := by
  intro n _
  obtain ⟨G₀, hG₀, hli₀⟩ := C.exists_isGeneratorMatrix
  let G : Matrix (Fin k) (Fin n) F := G₀.submatrix (finCongr hC.symm) id
  have hli : LinearIndependent F G.row :=
    hli₀.comp (finCongr hC.symm) (finCongr hC.symm).injective
  have hgen : G.generatedBy = C :=
    (Matrix.generatedBy_submatrix_rows_eq_of_surjective G₀ (finCongr hC.symm)
      (finCongr hC.symm).surjective).trans ((LinearCode.isGeneratorMatrix_def C G₀).mp hG₀)
  have hrank : G.rank = k := by simpa [Fintype.card_fin] using hli.rank_matrix
  have hdepth : codeCoverageDepth C = matrixCoverageDepth G :=
    codeCoverageDepth_eq_matrixCoverageDepth_of_generatedBy hgen.symm
      (by simpa [Fintype.card_fin] using hrank)
  rw [hdepth, optCoverageDepth_simplex hk,
    simplex_eq_iff_matrix hk (Fintype.card_fin n) G hrank, hgen]

end CodingSimplexOptimality

end Papers.arxiv_2610_07370
