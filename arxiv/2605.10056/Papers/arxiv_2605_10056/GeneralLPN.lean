module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divesh Aggarwal, Rishav Gupta, Li Zeyong,
   "Hardness Amplification for (Sparse) LPN", arXiv:2605.10056,
   https://arxiv.org/abs/2605.10056. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10056.LPNDefs

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Hardness Self-Amplification for Dense LPN

This module formalizes Section 4 (`general_lpn.tex:1-73`) of
"Hardness Amplification for (Sparse) LPN" (`arXiv:2605.10056`), together with the reusable
$k$-fold LPN instance-combining reduction and unique-decodability direct-product amplification
wrapper also used for sparse LPN in Section 5.1.

## Main definitions

* `Papers.arxiv_2605_10056.combineMatrices`, `combineSecrets`, `splitSecret`,
  `combineInstances`: horizontal block concatenation of $k$ LPN instances and secret splitting.
* `Papers.arxiv_2605_10056.lpnProductProblem`: the $k$-fold independent product Search-LPN
  problem $(\mathrm{Search\text{-}LPN})^k$.
* `Papers.arxiv_2605_10056.lpnProductSolver`: the 1-query reduction from $(\mathrm{LPN})^k$
  to a single $(kn)$-dimensional LPN instance.
* `Papers.arxiv_2605_10056.lpnAmplifiedSolver`: explicit iterated direct-product solver built
  from `iteratedDirectProductProg` and a threshold Hamming-distance verifier.

## Main results

* `Papers.arxiv_2605_10056.lpn_product_reduction_of_iid`: unified $k$-fold LPN product reduction
  for any i.i.d. coordinate distribution and error convolution law.
* `Papers.arxiv_2605_10056.lpn_amplification_of_unique_decode`: unified direct-product hardness
  amplification theorem with explicit `OracleComp` query budgets for any uniquely decodable LPN
  family.
* `Papers.arxiv_2605_10056.gen_lpn_lemma`: Lemma `gen_lpn_lemma` (`general_lpn.tex:15-38`).
* `Papers.arxiv_2605_10056.main_gen_lpn`: Theorem `thm: main_gen_lpn` (`general_lpn.tex:7-9`).
* `Papers.arxiv_2605_10056.main_lpn`: Corollary `thm: main_lpn` (`general_lpn.tex:67-73`).
-/

public section

namespace Papers.arxiv_2605_10056

open Real Matrix Cslib Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal BigOperators Cslib.Probability.PMF

/-! ### Combining $k$ Independent LPN Instances -/

/-- Horizontally concatenate `k` matrices of size `m × n` into an `m × (k * n)` matrix via
`finProdFinEquiv`. -/
@[expose] def combineMatrices {F : Type} {m n k : ℕ}
    (As : Fin k → Matrix (Fin m) (Fin n) F) : Matrix (Fin m) (Fin (k * n)) F :=
  Matrix.of fun i c ↦ As (finProdFinEquiv.symm c).1 i (finProdFinEquiv.symm c).2

/-- Inverse of `combineMatrices`: split an `m × (k * n)` matrix into `k` blocks of size `m × n`. -/
@[expose] def splitMatrices {F : Type} {m n k : ℕ}
    (A : Matrix (Fin m) (Fin (k * n)) F) : Fin k → Matrix (Fin m) (Fin n) F :=
  fun j ↦ Matrix.of fun i t ↦ A i (finProdFinEquiv (j, t))

/-- Concatenate `k` secret vectors in `Fin n → F` into a single vector in `Fin (k * n) → F`. -/
@[expose] def combineSecrets {F : Type} {n k : ℕ}
    (ss : Fin k → Fin n → F) : Fin (k * n) → F :=
  fun c ↦ ss (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2

/-- Split a secret vector in `Fin (k * n) → F` into `k` blocks of length `n`. -/
@[expose] def splitSecret {F : Type} {n k : ℕ}
    (s : Fin (k * n) → F) : Fin k → Fin n → F :=
  fun j t ↦ s (finProdFinEquiv (j, t))

/-- Combine `k` observable LPN instances `(A_j, b_j)` into `(combineMatrices A, ∑ j, b_j)`. -/
@[expose] def combineInstances {F : Type} [AddCommMonoid F] {m n k : ℕ}
    (xs : Fin k → Matrix (Fin m) (Fin n) F × (Fin m → F)) :
    Matrix (Fin m) (Fin (k * n)) F × (Fin m → F) :=
  (combineMatrices (fun j ↦ (xs j).1), ∑ j : Fin k, (xs j).2)

/-- Splitting a combined secret recovers the original `k`-tuple of secrets. -/
@[simp]
theorem splitSecret_combineSecrets {F : Type} {n k : ℕ} (ss : Fin k → Fin n → F) :
    splitSecret (combineSecrets ss) = ss := by
  funext j t
  simp only [splitSecret, combineSecrets, Equiv.symm_apply_apply]

/-- Combining a split secret recovers the original `(k * n)`-dimensional secret. -/
@[simp]
theorem combineSecrets_splitSecret {F : Type} {n k : ℕ} (s : Fin (k * n) → F) :
    combineSecrets (splitSecret s) = s := by
  funext c
  simp only [splitSecret, combineSecrets, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Splitting a combined matrix recovers the original `k`-tuple of matrices. -/
@[simp]
theorem splitMatrices_combineMatrices {F : Type} {m n k : ℕ}
    (As : Fin k → Matrix (Fin m) (Fin n) F) :
    splitMatrices (combineMatrices As) = As := by
  funext j
  ext i t
  simp only [splitMatrices, combineMatrices, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Combining a split matrix recovers the original `m × (k * n)` matrix. -/
@[simp]
theorem combineMatrices_splitMatrices {F : Type} {m n k : ℕ}
    (A : Matrix (Fin m) (Fin (k * n)) F) :
    combineMatrices (splitMatrices A) = A := by
  ext i c
  simp only [splitMatrices, combineMatrices, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Block matrix-vector product identity:
`(combineMatrices As) *ᵥ (combineSecrets ss) = ∑ j, As j *ᵥ ss j`. -/
theorem combineMatrices_mulVec_combineSecrets {F : Type} [CommSemiring F] {m n k : ℕ}
    (As : Fin k → Matrix (Fin m) (Fin n) F) (ss : Fin k → Fin n → F) :
    combineMatrices As *ᵥ combineSecrets ss = ∑ j : Fin k, As j *ᵥ ss j := by
  funext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
  have h1 :
      (∑ c : Fin (k * n),
        combineMatrices As i c * combineSecrets ss c) =
      ∑ p : Fin k × Fin n, As p.1 i p.2 * ss p.1 p.2 :=
    Fintype.sum_equiv finProdFinEquiv.symm _ _ fun c ↦ by
      simp [combineMatrices, combineSecrets]
  rw [h1, Fintype.sum_prod_type]
  rfl

/-- The $k$-fold independent product Search-LPN problem $(\mathrm{Search\text{-}LPN})^k$
(`general_lpn.tex:17-20`, `sparse.tex:25-27`). -/
@[expose] noncomputable def lpnProductProblem {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    (m n k : ℕ) (rowDist : PMF (Fin n → F)) (errDist : PMF F) :
    DistributionalSearchProblem
      (Fin k → Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F))
      (Fin k → Matrix (Fin m) (Fin n) F × (Fin m → F))
      (Fin k → Fin n → F) where
  distribution := PMF.iid (lpnSampleDist m n rowDist errDist) k
  observe := fun ts j ↦ ((ts j).1, (ts j).1 *ᵥ (ts j).2.1 + (ts j).2.2)
  accepts := fun ts ss' ↦ ss' = fun j ↦ (ts j).2.1

/-- The 1-query reduction transforming a solver `alg` for a single $(kn)$-dimensional LPN instance
into a solver for the $k$-fold product LPN problem (`general_lpn.tex:28-37`). -/
@[expose] noncomputable def lpnProductSolver {F : Type} [CommRing F] {m n k : ℕ}
    (alg : (Matrix (Fin m) (Fin (k * n)) F × (Fin m → F)) → PMF (Fin (k * n) → F)) :
    (Fin k → Matrix (Fin m) (Fin n) F × (Fin m → F)) → PMF (Fin k → Fin n → F) :=
  fun xs ↦ (alg (combineInstances xs)).map splitSecret

/-- Pushforward of `k` i.i.d. LPN states under block concatenation and error summation. -/
private theorem lpnSampleDist_iid_combine {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    (m n k : ℕ) (coordDist : PMF F) (errDist errSumDist : PMF F)
    (herr : (PMF.iid errDist k).map (fun x ↦ ∑ j, x j) = errSumDist) :
    (PMF.iid (lpnSampleDist m n (PMF.iid coordDist n) errDist) k).map
        (fun ts ↦ (combineMatrices (fun j ↦ (ts j).1), combineSecrets (fun j ↦ (ts j).2.1),
          ∑ j : Fin k, (ts j).2.2)) =
      lpnSampleDist m (k * n) (PMF.iid coordDist (k * n)) errSumDist := by
  classical
  ext ⟨A₀, s₀, e₀⟩
  rw [PMF.map_apply, tsum_fintype, lpnSampleDist_apply]
  let As₀ : Fin k → Matrix (Fin m) (Fin n) F := splitMatrices A₀
  let ss₀ : Fin k → Fin n → F := splitSecret s₀
  -- Re-index states by `(As, ss, es)` via the tuple equivalence
  let stateEquiv :
      (Fin k → Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F)) ≃
        (Fin k → Matrix (Fin m) (Fin n) F) × (Fin k → Fin n → F) × (Fin k → Fin m → F) :=
    { toFun := fun ts ↦ (fun j ↦ (ts j).1, fun j ↦ (ts j).2.1, fun j ↦ (ts j).2.2)
      invFun := fun t j ↦ (t.1 j, t.2.1 j, t.2.2 j)
      left_inv := fun ts ↦ by funext j; rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hsum_eq :
      (∑ ts : Fin k → Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F),
        if (A₀, s₀, e₀) = (combineMatrices (fun j ↦ (ts j).1),
            combineSecrets (fun j ↦ (ts j).2.1), ∑ j, (ts j).2.2) then
          PMF.iid (lpnSampleDist m n (PMF.iid coordDist n) errDist) k ts
        else 0) =
      ∑ As : Fin k → Matrix (Fin m) (Fin n) F, ∑ ss : Fin k → Fin n → F, ∑ es : Fin k → Fin m → F,
        if (A₀, s₀, e₀) = (combineMatrices As, combineSecrets ss, ∑ j, es j) then
          (∏ j, lpnMatrixPMF (PMF.iid coordDist n) m (As j)) *
          (∏ j, PMF.uniformOfFintype (Fin n → F) (ss j)) *
          (∏ j, PMF.iid errDist m (es j))
        else 0 := by
    rw [Fintype.sum_equiv stateEquiv
        (fun ts ↦ if (A₀, s₀, e₀) = (combineMatrices (fun j ↦ (ts j).1),
            combineSecrets (fun j ↦ (ts j).2.1), ∑ j, (ts j).2.2) then
          PMF.iid (lpnSampleDist m n (PMF.iid coordDist n) errDist) k ts else 0)
        (fun t ↦ if (A₀, s₀, e₀) = (combineMatrices t.1, combineSecrets t.2.1, ∑ j, t.2.2 j) then
          (∏ j, lpnMatrixPMF (PMF.iid coordDist n) m (t.1 j)) *
          (∏ j, PMF.uniformOfFintype (Fin n → F) (t.2.1 j)) *
          (∏ j, PMF.iid errDist m (t.2.2 j)) else 0)]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun As _ ↦ ?_
      rw [Fintype.sum_prod_type]
    · intro ts
      dsimp only [stateEquiv, Equiv.coe_fn_mk]
      split_ifs with h
      · rw [PMF.iid_apply]
        have hst : ∀ j : Fin k,
            lpnSampleDist m n (PMF.iid coordDist n) errDist (ts j) =
              lpnMatrixPMF (PMF.iid coordDist n) m (ts j).1 *
                PMF.uniformOfFintype (Fin n → F) (ts j).2.1 *
                PMF.iid errDist m (ts j).2.2 := fun j ↦
          lpnSampleDist_apply m n (PMF.iid coordDist n) errDist (ts j).1 (ts j).2.1 (ts j).2.2
        simp_rw [hst, Finset.prod_mul_distrib]
      · rfl
  trans (∑ As : Fin k → Matrix (Fin m) (Fin n) F, ∑ ss : Fin k → Fin n → F,
      ∑ es : Fin k → Fin m → F,
        if (A₀, s₀, e₀) = (combineMatrices As, combineSecrets ss, ∑ j, es j) then
          (∏ j, lpnMatrixPMF (PMF.iid coordDist n) m (As j)) *
          (∏ j, PMF.uniformOfFintype (Fin n → F) (ss j)) *
          (∏ j, PMF.iid errDist m (es j))
        else 0)
  · refine (Finset.sum_congr rfl fun ts _ ↦ ?_).trans hsum_eq
    split_ifs <;> rfl
  rw [Finset.sum_eq_single As₀]
  · rw [Finset.sum_eq_single ss₀]
    · have hA_eq : ∏ j : Fin k, lpnMatrixPMF (PMF.iid coordDist n) m (As₀ j) =
          lpnMatrixPMF (PMF.iid coordDist (k * n)) m A₀ := by
        simp_rw [lpnMatrixPMF_apply, PMF.iid_apply]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Fintype.prod_prod_type']
        refine (Fintype.prod_equiv finProdFinEquiv.symm _ _ fun c ↦ ?_).symm
        simp only [As₀, splitMatrices, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
      have hs_eq : ∏ j : Fin k, PMF.uniformOfFintype (Fin n → F) (ss₀ j) =
          PMF.uniformOfFintype (Fin (k * n) → F) s₀ := by
        simp only [PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow, ← pow_mul, mul_comm]
      have he_eq :
          (∑ es : Fin k → Fin m → F,
            if (A₀, s₀, e₀) = (combineMatrices As₀, combineSecrets ss₀, ∑ j, es j) then
              (∏ j, lpnMatrixPMF (PMF.iid coordDist n) m (As₀ j)) *
              (∏ j, PMF.uniformOfFintype (Fin n → F) (ss₀ j)) *
              (∏ j, PMF.iid errDist m (es j))
            else 0) =
          lpnMatrixPMF (PMF.iid coordDist (k * n)) m A₀ *
            PMF.uniformOfFintype (Fin (k * n) → F) s₀ *
            ∑ es : Fin k → Fin m → F,
              if e₀ = ∑ j, es j then ∏ j, PMF.iid errDist m (es j) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun es _ ↦ ?_
        have hcond : ((A₀, s₀, e₀) = (combineMatrices As₀, combineSecrets ss₀, ∑ j, es j)) ↔
            e₀ = ∑ j, es j := by
          simp [As₀, ss₀]
        split_ifs with h1 h2 h3
        · rw [hA_eq, hs_eq]
        · exact absurd (hcond.mp h1) h2
        · exact absurd (hcond.mpr h3) h1
        · simp
      rw [he_eq]
      congr 1
      -- Factor the error sum over the `m` independent coordinates
      let transposeEquiv : (Fin k → Fin m → F) ≃ (Fin m → Fin k → F) :=
        { toFun := fun es i j ↦ es j i
          invFun := fun cols j i ↦ cols i j
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.sum_equiv transposeEquiv _
          (fun cols : Fin m → Fin k → F ↦
            if e₀ = fun i ↦ ∑ j, cols i j then ∏ i : Fin m, ∏ j : Fin k, errDist (cols i j)
            else 0)]
      · trans (∑ cols : Fin m → Fin k → F,
            ∏ i : Fin m, if e₀ i = ∑ j, cols i j then ∏ j : Fin k, errDist (cols i j) else 0)
        · refine Finset.sum_congr rfl fun cols _ ↦ ?_
          split_ifs with h
          · refine Finset.prod_congr rfl fun i _ ↦ ?_
            have hi : e₀ i = ∑ j, cols i j := congrFun h i
            simp [hi]
          · have hex : ∃ i : Fin m, e₀ i ≠ ∑ j, cols i j := by
              by_contra hall; push Not at hall; exact h (funext hall)
            obtain ⟨i₀, hi₀⟩ := hex
            symm
            exact Finset.prod_eq_zero (Finset.mem_univ i₀)
              (ite_eq_right_iff.mpr fun h' ↦ absurd h' hi₀)
        rw [← Fintype.prod_sum (fun (i : Fin m) (col : Fin k → F) ↦
              if e₀ i = ∑ j, col j then ∏ j, errDist (col j) else 0),
          PMF.iid_apply]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi := congrArg (fun p : PMF F ↦ p (e₀ i)) herr
        rw [PMF.map_apply, tsum_fintype] at hi
        refine (Finset.sum_congr rfl fun col _ ↦ ?_).trans hi
        split_ifs with h
        · rw [PMF.iid_apply]
        · rfl
      · intro es
        have hsum_f : (∑ j : Fin k, es j) = fun i ↦ ∑ j, transposeEquiv es i j := by
          funext i; rw [Finset.sum_apply]; rfl
        have hprod_f : (∏ j : Fin k, PMF.iid errDist m (es j)) =
            ∏ i : Fin m, ∏ j : Fin k, errDist (transposeEquiv es i j) := by
          simp_rw [PMF.iid_apply]
          exact Finset.prod_comm
        rw [hsum_f, hprod_f]
    · intro ss _ hss
      refine Finset.sum_eq_zero fun es _ ↦ ?_
      have hne : ¬((A₀, s₀, e₀) = (combineMatrices As₀, combineSecrets ss, ∑ j, es j)) := by
        intro h
        apply hss
        have hs : s₀ = combineSecrets ss := by injection h with _ h2; injection h2
        calc ss = splitSecret (combineSecrets ss) := (splitSecret_combineSecrets ss).symm
          _ = ss₀ := by rw [← hs]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro As _ hAs
    refine Finset.sum_eq_zero fun ss _ ↦ Finset.sum_eq_zero fun es _ ↦ ?_
    have hne : ¬((A₀, s₀, e₀) = (combineMatrices As, combineSecrets ss, ∑ j, es j)) := by
      intro h
      apply hAs
      have hA : A₀ = combineMatrices As := by injection h
      calc As = splitMatrices (combineMatrices As) := (splitMatrices_combineMatrices As).symm
        _ = As₀ := by rw [← hA]
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Unified $k$-fold LPN product reduction: any solver `alg` for a single $(kn)$-dimensional LPN
instance with coordinate distribution `coordDist` and convolved error distribution `errSumDist`
yields a 1-query solver `lpnProductSolver alg` for the $k$-fold product LPN problem with the
**exact same** success probability. -/
theorem lpn_product_reduction_of_iid {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    (m n k : ℕ) (coordDist errDist errSumDist : PMF F)
    (herr : (PMF.iid errDist k).map (fun x ↦ ∑ j, x j) = errSumDist)
    (alg : (Matrix (Fin m) (Fin (k * n)) F × (Fin m → F)) → PMF (Fin (k * n) → F)) :
    successProb (lpnProductProblem m n k (PMF.iid coordDist n) errDist) (lpnProductSolver alg) =
      successProb (lpnProblem m (k * n) (PMF.iid coordDist (k * n)) errSumDist) alg := by
  classical
  have hexp :
      (lpnProductProblem m n k (PMF.iid coordDist n) errDist).experiment (lpnProductSolver alg) =
      (lpnProblem m (k * n) (PMF.iid coordDist (k * n)) errSumDist).experiment alg := by
    let combineState :
        (Fin k → Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F)) →
          Matrix (Fin m) (Fin (k * n)) F × (Fin (k * n) → F) × (Fin m → F) :=
      fun ts ↦ (combineMatrices (fun j ↦ (ts j).1), combineSecrets (fun j ↦ (ts j).2.1),
        ∑ j : Fin k, (ts j).2.2)
    have hlaw := lpnSampleDist_iid_combine m n k coordDist errDist errSumDist herr
    rw [DistributionalSearchProblem.experiment, DistributionalSearchProblem.experiment]
    simp only [lpnProductProblem, lpnProblem_distribution, lpnProblem_observe, lpnProblem_accepts,
      lpnProductSolver]
    rw [← hlaw, PMF.bind_map]
    congr 1
    funext ts
    rw [PMF.map_comp]
    have hobs :
        combineInstances (fun j ↦ ((ts j).1, (ts j).1 *ᵥ (ts j).2.1 + (ts j).2.2)) =
        ((combineState ts).1,
          (combineState ts).1 *ᵥ (combineState ts).2.1 + (combineState ts).2.2) := by
      dsimp only [combineInstances, combineState]
      congr 1
      rw [Finset.sum_add_distrib, combineMatrices_mulVec_combineSecrets]
    rw [hobs]
    congr 1
    funext s'
    have hiff : splitSecret s' = (fun j ↦ (ts j).2.1) ↔ s' = (combineState ts).2.1 := by
      constructor
      · intro h
        calc s' = combineSecrets (splitSecret s') := (combineSecrets_splitSecret s').symm
          _ = combineSecrets (fun j ↦ (ts j).2.1) := by rw [h]
      · intro h
        rw [h]
        dsimp only [combineState]
        exact splitSecret_combineSecrets _
    exact decide_eq_decide.mpr hiff
  exact successProb_congr_experiment hexp

/-! ### Unified Direct-Product LPN Amplification Wrapper -/

/-- Threshold Hamming-distance decoder for an LPN instance `(A, b)`: returns `some s` when `s` is
the unique vector satisfying `‖b - A *ᵥ s‖₀ ≤ τ`, and `none` otherwise (`general_lpn.tex:48-52`,
`sparse.tex:53-56`). -/
noncomputable def lpnThresholdDecode {F : Type} [CommRing F] [DecidableEq F]
    {m n : ℕ} (τ : ℝ) (x : Matrix (Fin m) (Fin n) F × (Fin m → F)) : Option (Fin n → F) := by
  classical
  exact if h : ∃! s : Fin n → F, (hammingNorm (x.2 - x.1 *ᵥ s) : ℝ) ≤ τ then
    some (Classical.choose h)
  else none

/-- Simple threshold Hamming-distance verifier for LPN (`general_lpn.tex:56`, `sparse.tex:61`):
accepts `some s` iff `‖b - A *ᵥ s‖₀ ≤ τ`, and rejects `none`. -/
noncomputable def lpnThresholdVerify {F : Type} [CommRing F] [DecidableEq F]
    {m n : ℕ} (τ : ℝ) (x : Matrix (Fin m) (Fin n) F × (Fin m → F))
    (z : Option (Fin n → F)) : Bool := by
  classical
  exact match z with
  | none => false
  | some s => decide ((hammingNorm (x.2 - x.1 *ᵥ s) : ℝ) ≤ τ)

/-- Explicit amplified LPN solver obtained by running `iteratedDirectProductProg` for `ℓ`
iterations against the product solver `O_prod` and verifier `lpnThresholdVerify τ`, unwrapping
`Option` via default `0`. -/
noncomputable def lpnAmplifiedSolver {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    [DecidableEq F] {m n k : ℕ} (rowDist : PMF (Fin n → F)) (errDist : PMF F) (hk : 0 < k)
    (O_prod : (Fin k → Matrix (Fin m) (Fin n) F × (Fin m → F)) → PMF (Fin k → Fin n → F))
    (τ : ℝ) (ℓ : ℕ) :
    (Matrix (Fin m) (Fin n) F × (Fin m → F)) → PMF (Fin n → F) :=
  let μ_in := lpnInputDist m n rowDist errDist
  let O_opt := fun xs ↦ (O_prod xs).map (fun ss j ↦ some (ss j))
  fun x ↦
    (OracleComp.interpret
      (directProductHandler μ_in hk O_opt (lpnThresholdVerify τ))
      (iteratedDirectProductProg k (none : Option (Fin n → F)) x ℓ)).map
      (fun z ↦ z.getD 0)

/-- Generalized direct-product hardness amplification for any uniquely decodable LPN family:
given a solver `O_prod` for `lpnProductProblem m n k rowDist errDist` succeeding with probability
at least `ε`, a decoding failure bound `ϑ` with `k * ϑ ≤ ε - ε_eff` for some `ε_eff > 0` and
`6 * ϑ ≤ δ`, and `96 / δ * log (4 / ε_eff) ≤ k`, running `iteratedDirectProductProg` for
`ℓ = ⌈2 * log (3 / δ) / ε_eff⌉₊` iterations uses at most `ℓ` oracle queries, `ℓ` verifier calls,
and `ℓ * k` base samples, and solves `lpnProblem m n rowDist errDist` with probability at least
`1 - δ`. -/
theorem lpn_amplification_of_unique_decode_eff {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    [DecidableEq F] {m n k : ℕ} (hk : 0 < k)
    (rowDist : PMF (Fin n → F)) (errDist : PMF F)
    (O_prod : (Fin k → Matrix (Fin m) (Fin n) F × (Fin m → F)) → PMF (Fin k → Fin n → F))
    {τ ϑ ε ε_eff δ : ℝ} (hε_eff : 0 < ε_eff) (hδ : 0 < δ)
    (hdecode : 1 - ϑ ≤ ((lpnSampleDist m n rowDist errDist).toOuterMeasure
      {t | ∀ v : Fin n → F,
        (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ v) : ℝ) ≤ τ ↔ v = t.2.1}).toReal)
    (hk_lo : 96 / δ * Real.log (4 / ε_eff) ≤ k)
    (hk_hi : (k : ℝ) * ϑ ≤ ε - ε_eff)
    (hδ_hi : 6 * ϑ ≤ δ)
    (hO : ε ≤ successProb (lpnProductProblem m n k rowDist errDist) O_prod) :
    let X := Matrix (Fin m) (Fin n) F × (Fin m → F)
    let Z := Option (Fin n → F)
    let ℓ : ℕ := ⌈2 * Real.log (3 / δ) / ε_eff⌉₊
    DirectProductQueryBounds X Z k ℓ (none : Z) ∧
    1 - δ ≤ successProb (lpnProblem m n rowDist errDist)
      (lpnAmplifiedSolver rowDist errDist hk O_prod τ ℓ) := by
  classical
  intro X Z ℓ
  set μ_st := lpnSampleDist m n rowDist errDist
  set μ_in := lpnInputDist m n rowDist errDist
  set obs : Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F) → X :=
    fun t ↦ (t.1, t.1 *ᵥ t.2.1 + t.2.2)
  set f : X → Z := lpnThresholdDecode τ
  set B : X → Z → Bool := lpnThresholdVerify τ
  set O_opt : (Fin k → X) → PMF (Fin k → Z) := fun xs ↦ (O_prod xs).map (fun ss j ↦ some (ss j))
  set G_st : Set (Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F)) :=
    {t | ∀ v : Fin n → F,
      (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ v) : ℝ) ≤ τ ↔ v = t.2.1}
  have hGc_st : (μ_st.toOuterMeasure G_stᶜ).toReal ≤ ϑ := by
    have hadd := PMF.toOuterMeasure_toReal_add_compl μ_st G_st
    linarith
  -- On every uniquely decodable state `t ∈ G_st`, `f (obs t) = some t.2.1` and `B` is exact.
  have hf_on_G : ∀ t ∈ G_st, f (obs t) = some t.2.1 := by
    intro t ht
    have huniq : ∃! s : Fin n → F, (hammingNorm ((obs t).2 - (obs t).1 *ᵥ s) : ℝ) ≤ τ :=
      ⟨t.2.1, (ht t.2.1).mpr rfl, fun v hv ↦ (ht v).mp hv⟩
    simp only [f, lpnThresholdDecode, huniq, ↓reduceDIte]
    have hspec := Classical.choose_spec huniq
    exact congrArg some ((ht (Classical.choose huniq)).mp hspec.1)
  have hB_on_G : ∀ t ∈ G_st, ∀ z : Z, B (obs t) z = true ↔ z = f (obs t) := by
    intro t ht z
    rw [hf_on_G t ht]
    cases z with
    | none => simp [B, lpnThresholdVerify]
    | some v =>
      simp only [B, lpnThresholdVerify, decide_eq_true_eq]
      rw [Option.some.injEq]
      exact ht v
  -- Step 1: Bound verifier inaccuracy on `μ_in` by `ϑ`.
  have hB_bound : (μ_in.toOuterMeasure {x | ¬ ∀ z, B x z = true ↔ z = f x}).toReal ≤ ϑ := by
    have hsub : obs ⁻¹' {x | ¬ ∀ z, B x z = true ↔ z = f x} ⊆ G_stᶜ := by
      intro t ht hG
      exact ht (hB_on_G t hG)
    have hmeas : μ_in.toOuterMeasure {x | ¬ ∀ z, B x z = true ↔ z = f x} ≤
        μ_st.toOuterMeasure G_stᶜ := by
      rw [show μ_in = μ_st.map obs from lpnInputDist_eq m n rowDist errDist,
        PMF.toOuterMeasure_map_apply]
      exact MeasureTheory.measure_mono hsub
    exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) hmeas).trans hGc_st
  -- Step 2: Lower-bound `O_opt` on `directProductProblem f μ_in k` by `ε_eff`.
  have hO_opt : ε_eff ≤ successProb (directProductProblem f μ_in k) O_opt := by
    have hlaw_iid : PMF.iid μ_in k = (PMF.iid μ_st k).map (fun ts j ↦ obs (ts j)) := by
      rw [show μ_in = μ_st.map obs from lpnInputDist_eq m n rowDist errDist, PMF.iid_map]
    -- Compare success of `O_prod` and `O_opt` under `ts ~ PMF.iid μ_st k`
    have hprod_eq : successProb (lpnProductProblem m n k rowDist errDist) O_prod =
        ∑ ts : Fin k → Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F),
          (PMF.iid μ_st k ts).toReal *
            (O_prod (fun j ↦ obs (ts j)) (fun j ↦ (ts j).2.1)).toReal := by
      rw [successProb_eq_experiment_toReal, DistributionalSearchProblem.experiment, PMF.bind_apply,
        tsum_fintype,
        ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      refine Finset.sum_congr rfl fun ts _ ↦ ?_
      rw [ENNReal.toReal_mul]
      congr 2
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun j ↦ (ts j).2.1)]
      · simp [lpnProductProblem]
        rfl
      · intro ss _ hss; simp [lpnProductProblem, hss]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hopt_eq : successProb (directProductProblem f μ_in k) O_opt =
        ∑ ts : Fin k → Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F),
          (PMF.iid μ_st k ts).toReal *
            (O_opt (fun j ↦ obs (ts j)) (fun j ↦ f (obs (ts j)))).toReal := by
      rw [successProb_directProductProblem, hlaw_iid]
      have hre :
          (∑ xs : Fin k → X, ((PMF.iid μ_st k).map (fun ts j ↦ obs (ts j)) xs).toReal *
            (O_opt xs (directProductFun f k xs)).toReal) =
          ∑ ts : Fin k → Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F),
            (PMF.iid μ_st k ts).toReal *
              (O_opt (fun j ↦ obs (ts j)) (fun j ↦ f (obs (ts j)))).toReal := by
        have htoReal : ∀ xs : Fin k → X,
            ((PMF.iid μ_st k).map (fun ts j ↦ obs (ts j)) xs).toReal =
              ∑ ts : Fin k → Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F),
                if xs = (fun j ↦ obs (ts j)) then (PMF.iid μ_st k ts).toReal else 0 := fun xs ↦ by
          rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun ts _ ↦ by
            split_ifs
            · exact PMF.apply_ne_top _ _
            · exact ENNReal.zero_ne_top)]
          refine Finset.sum_congr rfl fun ts _ ↦ ?_
          split_ifs <;> simp
        simp_rw [htoReal, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ts _ ↦ ?_
        rw [Finset.sum_eq_single (fun j ↦ obs (ts j))]
        · simp only [↓reduceIte]; rfl
        · intro xs _ hxs; simp [hxs]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hre
    set Bad_k : Set (Fin k → Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F)) :=
      {ts | ∃ j : Fin k, ts j ∈ G_stᶜ}
    have hBad_k : ((PMF.iid μ_st k).toOuterMeasure Bad_k).toReal ≤ (k : ℝ) * ϑ := by
      have hunion : Bad_k = ⋃ j : Fin k, {ts | ts j ∈ G_stᶜ} := by
        ext ts; simp [Bad_k]
      rw [hunion]
      have hle := MeasureTheory.measure_biUnion_finset_le (μ := (PMF.iid μ_st k).toOuterMeasure)
        (Finset.univ : Finset (Fin k)) (fun j ↦ {ts | ts j ∈ G_stᶜ})
      have h1 : (PMF.iid μ_st k).toOuterMeasure (⋃ j : Fin k, {ts | ts j ∈ G_stᶜ}) ≤
          ∑ j : Fin k, (PMF.iid μ_st k).toOuterMeasure {ts | ts j ∈ G_stᶜ} := by
        simpa using hle
      have hto := ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _) h1
      rw [ENNReal.toReal_sum (fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _)] at hto
      have heach : ∀ j : Fin k,
          ((PMF.iid μ_st k).toOuterMeasure {ts | ts j ∈ G_stᶜ}).toReal ≤ ϑ := fun j ↦ by
        have hpre : {ts : Fin k → Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F) |
            ts j ∈ G_stᶜ} = (fun ts ↦ ts j) ⁻¹' G_stᶜ := rfl
        have hmarg : (PMF.iid μ_st k).map (fun ts ↦ ts j) = μ_st := by
          rw [← PMF.piFin_const]
          exact PMF.piFin_map_eval (fun _ : Fin k ↦ μ_st) j
        rw [hpre, ← PMF.toOuterMeasure_map_apply, hmarg]
        exact hGc_st
      calc ((PMF.iid μ_st k).toOuterMeasure (⋃ j : Fin k, {ts | ts j ∈ G_stᶜ})).toReal
          ≤ ∑ j : Fin k, ((PMF.iid μ_st k).toOuterMeasure {ts | ts j ∈ G_stᶜ}).toReal := hto
        _ ≤ ∑ _j : Fin k, ϑ := Finset.sum_le_sum fun j _ ↦ heach j
        _ = (k : ℝ) * ϑ := by simp
    have hdiff :
        successProb (lpnProductProblem m n k rowDist errDist) O_prod -
          successProb (directProductProblem f μ_in k) O_opt ≤
        ((PMF.iid μ_st k).toOuterMeasure Bad_k).toReal := by
      rw [hprod_eq, hopt_eq, ← Finset.sum_sub_distrib, PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_le_sum fun ts _ ↦ ?_
      by_cases hbad : ts ∈ Bad_k
      · simp only [hbad, ↓reduceIte]
        have hle1 : (O_prod (fun j ↦ obs (ts j)) (fun j ↦ (ts j).2.1)).toReal ≤ 1 :=
          ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
        have hnn1 : 0 ≤ (PMF.iid μ_st k ts).toReal := ENNReal.toReal_nonneg
        have hnn2 : 0 ≤ (O_opt (fun j ↦ obs (ts j)) (fun j ↦ f (obs (ts j)))).toReal :=
          ENNReal.toReal_nonneg
        nlinarith
      · simp only [hbad, ↓reduceIte]
        have hall : ∀ j : Fin k, ts j ∈ G_st := by
          intro j
          by_contra hnot
          exact hbad ⟨j, hnot⟩
        have hfeq : (fun j : Fin k ↦ f (obs (ts j))) = (fun j : Fin k ↦ some (ts j).2.1) := by
          funext j; exact hf_on_G (ts j) (hall j)
        have hopt_val : O_opt (fun j ↦ obs (ts j)) (fun j ↦ f (obs (ts j))) =
            O_prod (fun j ↦ obs (ts j)) (fun j ↦ (ts j).2.1) := by
          rw [hfeq]
          dsimp only [O_opt]
          rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun j ↦ (ts j).2.1)]
          · simp
          · intro ss _ hss
            have hne : ¬((fun j ↦ some (ts j).2.1) = (fun j ↦ some (ss j))) := fun h ↦
              hss (funext fun j ↦ Option.some.inj (congrFun h j).symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hopt_val]
        linarith
    linarith
  -- Step 3: Apply `direct_product_amplification` with `ε_eff`, `δ' = δ / 3`, `γ' = δ / 3`.
  have hℓ_eq : ⌈2 * Real.log (1 / (δ / 3)) / ε_eff⌉₊ = ℓ := by
    dsimp only [ℓ]
    congr 1
    have h1 : 1 / (δ / 3) = 3 / δ := by field_simp [hδ.ne']
    rw [h1]
  have hk_param : 32 / (δ / 3) * Real.log (4 / ε_eff) ≤ (k : ℝ) := by
    have h1 : 32 / (δ / 3) = 96 / δ := by field_simp [hδ.ne']; ring
    rw [h1]
    exact hk_lo
  have hamp := direct_product_amplification f μ_in (none : Z) hk O_opt B
    (show (0 : ℝ) < δ / 3 by positivity) hε_eff
    (show (0 : ℝ) < δ / 3 by positivity) hk_param hO_opt hB_bound
  rw [hℓ_eq] at hamp
  refine ⟨⟨hamp.1, hamp.2.1, hamp.2.2.1⟩, ?_⟩
  -- Step 4: Convert `(f, μ_in)` success to `lpnProblem` success losing at most `ϑ`.
  set R : X → PMF Z := fun x ↦
    OracleComp.interpret (directProductHandler μ_in hk O_opt B)
      (iteratedDirectProductProg k (none : Z) x ℓ)
  have hR_ge : 1 - δ / 3 - δ / 3 - ϑ ≤ successProb (funcProblem f μ_in) R := hamp.2.2.2
  have hR_eq : successProb (funcProblem f μ_in) R =
      ∑ t : Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F),
        (μ_st t).toReal * (R (obs t) (f (obs t))).toReal := by
    rw [successProb_funcProblem, show μ_in = μ_st.map obs from lpnInputDist_eq m n rowDist errDist]
    have htoReal : ∀ x : X,
        ((μ_st.map obs) x).toReal =
          ∑ t : Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F),
            if x = obs t then (μ_st t).toReal else 0 := fun x ↦ by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun t _ ↦ by
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs <;> simp
    simp_rw [htoReal, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_eq_single (obs t)]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfinal_eq : successProb (lpnProblem m n rowDist errDist)
        (lpnAmplifiedSolver rowDist errDist hk O_prod τ ℓ) =
      ∑ t : Matrix (Fin m) (Fin n) F × (Fin n → F) × (Fin m → F),
        (μ_st t).toReal * ((R (obs t)).map (fun z ↦ z.getD 0) t.2.1).toReal := by
    rw [successProb_eq_experiment_toReal, DistributionalSearchProblem.experiment, PMF.bind_apply,
      tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [ENNReal.toReal_mul]
    congr 2
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single t.2.1]
    · simp only [lpnProblem_observe, lpnProblem_accepts, decide_true, ↓reduceIte]
      rfl
    · intro s' _ hs'; simp [lpnProblem_accepts, hs']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hloss :
      successProb (funcProblem f μ_in) R -
        successProb (lpnProblem m n rowDist errDist)
          (lpnAmplifiedSolver rowDist errDist hk O_prod τ ℓ) ≤
      (μ_st.toOuterMeasure G_stᶜ).toReal := by
    rw [hR_eq, hfinal_eq, ← Finset.sum_sub_distrib, PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    by_cases ht : t ∈ G_st
    · have hnot : t ∉ G_stᶜ := fun hc ↦ hc ht
      simp only [hnot, ↓reduceIte]
      have hge : R (obs t) (f (obs t)) ≤ (R (obs t)).map (fun z ↦ z.getD 0) t.2.1 := by
        rw [hf_on_G t ht, PMF.map_apply, tsum_fintype]
        calc R (obs t) (some t.2.1)
            = if t.2.1 = (some t.2.1).getD 0 then R (obs t) (some t.2.1) else 0 := by simp
          _ ≤ ∑ z : Z, if t.2.1 = z.getD 0 then R (obs t) z else 0 :=
              Finset.single_le_sum (f := fun z : Z ↦ if t.2.1 = z.getD 0 then R (obs t) z else 0)
                (fun _ _ ↦ bot_le) (Finset.mem_univ (some t.2.1))
          _ = _ := Finset.sum_congr rfl fun b _ ↦ by by_cases hb : t.2.1 = b.getD 0 <;> simp [hb]
      have hge_r : (R (obs t) (f (obs t))).toReal ≤
          ((R (obs t)).map (fun z ↦ z.getD 0) t.2.1).toReal :=
        ENNReal.toReal_mono (PMF.apply_ne_top _ _) hge
      nlinarith [ENNReal.toReal_nonneg (a := μ_st t)]
    · have hmem : t ∈ G_stᶜ := ht
      simp only [hmem, ↓reduceIte]
      have hle1 : (R (obs t) (f (obs t))).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
      have hnn1 : 0 ≤ (μ_st t).toReal := ENNReal.toReal_nonneg
      have hnn2 : 0 ≤ ((R (obs t)).map (fun z ↦ z.getD 0) t.2.1).toReal := ENNReal.toReal_nonneg
      nlinarith
  linarith

/-- Unified direct-product hardness amplification for any uniquely decodable LPN family:
given a solver `O_prod` for `lpnProductProblem m n k rowDist errDist` succeeding with probability
at least `ε > 0`, a decoding failure bound `ϑ` with `k * ϑ ≤ ε / 2` and `6 * ϑ ≤ δ`, and
`96 / δ * log (8 / ε) ≤ k`, running `iteratedDirectProductProg` for
`ℓ = ⌈4 * log (3 / δ) / ε⌉₊` iterations uses at most `ℓ` oracle queries, `ℓ` verifier calls, and
`ℓ * k` base samples, and solves `lpnProblem m n rowDist errDist` with probability at least
`1 - δ`. -/
theorem lpn_amplification_of_unique_decode {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    [DecidableEq F] {m n k : ℕ} (hk : 0 < k)
    (rowDist : PMF (Fin n → F)) (errDist : PMF F)
    (O_prod : (Fin k → Matrix (Fin m) (Fin n) F × (Fin m → F)) → PMF (Fin k → Fin n → F))
    {τ ϑ ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hdecode : 1 - ϑ ≤ ((lpnSampleDist m n rowDist errDist).toOuterMeasure
      {t | ∀ v : Fin n → F,
        (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ v) : ℝ) ≤ τ ↔ v = t.2.1}).toReal)
    (hk_lo : 96 / δ * Real.log (8 / ε) ≤ k)
    (hk_hi : (k : ℝ) * ϑ ≤ ε / 2)
    (hδ_hi : 6 * ϑ ≤ δ)
    (hO : ε ≤ successProb (lpnProductProblem m n k rowDist errDist) O_prod) :
    let X := Matrix (Fin m) (Fin n) F × (Fin m → F)
    let Z := Option (Fin n → F)
    let ℓ : ℕ := ⌈4 * Real.log (3 / δ) / ε⌉₊
    DirectProductQueryBounds X Z k ℓ (none : Z) ∧
    1 - δ ≤ successProb (lpnProblem m n rowDist errDist)
      (lpnAmplifiedSolver rowDist errDist hk O_prod τ ℓ) := by
  have h4 : 4 / (ε / 2) = 8 / ε := by field_simp [hε.ne']; ring
  have hℓ : ⌈2 * Real.log (3 / δ) / (ε / 2)⌉₊ = ⌈4 * Real.log (3 / δ) / ε⌉₊ := by
    congr 1; ring
  have h := lpn_amplification_of_unique_decode_eff hk rowDist errDist O_prod
    (ε_eff := ε / 2) (by positivity) hδ hdecode (by rw [h4]; exact hk_lo) (by linarith) hδ_hi hO
  simpa only [hℓ] using h

/-! ### Section 4: Dense LPN Hardness Self-Amplification -/

/-- Lemma `gen_lpn_lemma` (`general_lpn.tex:15-38`): any solver `alg` for
$\mathrm{LPN}_{q, \phi_k(\eta), kn, m}$ yields a 1-query solver `lpnProductSolver alg` for the
$k$-fold product problem $(\mathrm{Search\text{-}LPN}_{q, \eta, n, m})^k$ with the exact same
success probability. -/
theorem gen_lpn_lemma {F : Type} [CommRing F] [Fintype F] [Nonempty F]
    (m n k : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (alg : (Matrix (Fin m) (Fin (k * n)) F × (Fin m → F)) → PMF (Fin (k * n) → F)) :
    successProb (lpnProductProblem m n k (PMF.uniformOfFintype (Fin n → F))
        (bernoulliField F η h0 h1)) (lpnProductSolver alg) =
      successProb (lpnField F m (k * n) (phi k η)
        (phi_mem_Icc k h0 h1).1 (phi_mem_Icc k h0 h1).2) alg := by
  have hunif_n : PMF.iid (PMF.uniformOfFintype F) n = PMF.uniformOfFintype (Fin n → F) :=
    PMF.iid_uniformOfFintype n
  have hunif_kn : PMF.iid (PMF.uniformOfFintype F) (k * n) =
      PMF.uniformOfFintype (Fin (k * n) → F) :=
    PMF.iid_uniformOfFintype (k * n)
  rw [← hunif_n, successProb_lpnField]
  simpa only [← hunif_kn] using
    lpn_product_reduction_of_iid m n k (PMF.uniformOfFintype F)
      (bernoulliField F η h0 h1)
      (bernoulliField F (phi k η) (phi_mem_Icc k h0 h1).1 (phi_mem_Icc k h0 h1).2)
      (sum_bernoulliField_eq k h0 h1) alg

/-- Binary counterpart of `gen_lpn_lemma` (`general_lpn.tex:15-38`, `67-73`): any solver `alg` for
$\mathrm{LPN}_{\theta_k(\eta), kn, m}$ yields a 1-query solver for
$(\mathrm{Search\text{-}LPN}_{\eta, n, m})^k$ with the exact same success probability. -/
theorem gen_lpn_lemma_binary (m n k : ℕ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (alg : (Matrix (Fin m) (Fin (k * n)) (ZMod 2) × (Fin m → ZMod 2)) →
      PMF (Fin (k * n) → ZMod 2)) :
    successProb (lpnProductProblem m n k (PMF.uniformOfFintype (Fin n → ZMod 2))
        (bernoulliZMod2 η h0 h1)) (lpnProductSolver alg) =
      successProb (lpnBinary m (k * n) (theta k η)
        (theta_mem_Icc k h0 h1).1 (theta_mem_Icc k h0 h1).2) alg := by
  have hunif_n : PMF.iid (PMF.uniformOfFintype (ZMod 2)) n =
      PMF.uniformOfFintype (Fin n → ZMod 2) :=
    PMF.iid_uniformOfFintype n
  have hunif_kn : PMF.iid (PMF.uniformOfFintype (ZMod 2)) (k * n) =
      PMF.uniformOfFintype (Fin (k * n) → ZMod 2) :=
    PMF.iid_uniformOfFintype (k * n)
  rw [← hunif_n, successProb_lpnBinary]
  simpa only [← hunif_kn] using
    lpn_product_reduction_of_iid m n k (PMF.uniformOfFintype (ZMod 2))
      (bernoulliZMod2 η h0 h1)
      (bernoulliZMod2 (theta k η) (theta_mem_Icc k h0 h1).1 (theta_mem_Icc k h0 h1).2)
      (sum_bernoulliZMod2_eq k h0 h1) alg

/-- Theorem `thm: main_gen_lpn` (`general_lpn.tex:7-9`):
for a finite field `F` ($q = |F|$), positive integers `m, n, k`, $\eta \in (0, 1/8)$,
$m > \frac{2}{1 - H_q(4\eta)} n$, $\varepsilon > 0$, $\delta > 0$, and
$\frac{192}{\delta} \ln(8 / \varepsilon) < k < \frac{\varepsilon}{8} \min(q^n, e^{\eta m / 3})$,
any solver `alg` for $\mathrm{LPN}_{q, 1 - (1 - \eta)^k, kn, m}$ with success probability at least
$\varepsilon$ can be converted via `iteratedDirectProductProg` (making at most
$\ell = \lceil 4 \ln(3 / \delta) / \varepsilon \rceil$ queries to `alg`, $\ell$ verifier calls,
and $\ell k$ base samples) into a solver for $\mathrm{LPN}_{q, \eta, n, m}$ with success
probability at least $1 - \delta$. -/
theorem main_gen_lpn {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {m n k : ℕ} (hk : 0 < k) {η ε δ : ℝ}
    (hη0 : 0 < η) (hη8 : η < 1 / 8)
    (hm : 2 / (1 - qaryEntropy (Fintype.card F) (4 * η)) * (n : ℝ) < m)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hk_lo : 192 / δ * Real.log (8 / ε) < k)
    (hk_hi : (k : ℝ) < ε / 8 * min ((Fintype.card F : ℝ) ^ n) (Real.exp (η * (m : ℝ) / 3)))
    (alg : (Matrix (Fin m) (Fin (k * n)) F × (Fin m → F)) → PMF (Fin (k * n) → F))
    (halg : ε ≤ successProb (lpnField F m (k * n) (phi k η)
      (phi_mem_Icc k hη0.le (by linarith)).1 (phi_mem_Icc k hη0.le (by linarith)).2) alg) :
    let X := Matrix (Fin m) (Fin n) F × (Fin m → F)
    let Z := Option (Fin n → F)
    let ℓ : ℕ := ⌈4 * Real.log (3 / δ) / ε⌉₊
    DirectProductQueryBounds X Z k ℓ (none : Z) ∧
    1 - δ ≤ successProb (lpnField F m n η hη0.le (by linarith))
      (lpnAmplifiedSolver (PMF.uniformOfFintype (Fin n → F))
        (bernoulliField F η hη0.le (by linarith)) hk (lpnProductSolver alg) (2 * η * m) ℓ) := by
  have hε1 : ε ≤ 1 := by
    have hle : successProb (lpnField F m (k * n) (phi k η)
        (phi_mem_Icc k hη0.le (by linarith)).1 (phi_mem_Icc k hη0.le (by linarith)).2) alg ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
    exact halg.trans hle
  have hlog_gt1 : 1 < Real.log (8 / ε) := by
    have h8 : Real.exp 1 < 8 / ε := by
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h38 : (3 : ℝ) < 8 / ε := by
        rw [lt_div_iff₀ hε]
        linarith
      exact he3.trans h38
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (8 / ε) := Real.log_lt_log (Real.exp_pos 1) h8
  set q := Fintype.card F
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Fintype.one_lt_card : 2 ≤ q)
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hexp_pos : 0 < Real.exp (η * (m : ℝ) / 3) := Real.exp_pos _
  set ϑ : ℝ := ((q : ℝ) ^ n)⁻¹ + Real.exp (-(η * (m : ℝ) / 3))
  have hk_qn : (k : ℝ) < ε / 8 * (q : ℝ) ^ n :=
    lt_of_lt_of_le hk_hi (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  have hk_exp : (k : ℝ) < ε / 8 * Real.exp (η * (m : ℝ) / 3) :=
    lt_of_lt_of_le hk_hi (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  have hk_hi' : (k : ℝ) * ϑ ≤ ε / 2 := by
    have h1 : (k : ℝ) * ((q : ℝ) ^ n)⁻¹ ≤ ε / 8 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hqn_pos]
      linarith
    have h2 : (k : ℝ) * Real.exp (-(η * (m : ℝ) / 3)) ≤ ε / 8 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
      linarith
    dsimp [ϑ]
    linarith
  have hδ_hi : 6 * ϑ ≤ δ := by
    have h192 : 192 / δ < (k : ℝ) := by
      have : 192 / δ * 1 < 192 / δ * Real.log (8 / ε) :=
        mul_lt_mul_of_pos_left hlog_gt1 (by positivity)
      linarith
    have h1 : 192 / δ < 1 / 8 * (q : ℝ) ^ n := by nlinarith
    have h2 : 192 / δ < 1 / 8 * Real.exp (η * (m : ℝ) / 3) := by nlinarith
    have hq_inv : ((q : ℝ) ^ n)⁻¹ < δ / 1536 := by
      rw [inv_lt_comm₀ hqn_pos (by positivity)]
      have hmul := mul_lt_mul_of_pos_right h1 hδ
      have hsimp : 192 / δ * δ = 192 := by field_simp [hδ.ne']
      rw [hsimp] at hmul
      rw [inv_div, div_lt_iff₀ hδ]
      linarith
    have he_inv : Real.exp (-(η * (m : ℝ) / 3)) < δ / 1536 := by
      rw [Real.exp_neg, inv_lt_comm₀ hexp_pos (by positivity)]
      have hmul := mul_lt_mul_of_pos_right h2 hδ
      have hsimp : 192 / δ * δ = 192 := by field_simp [hδ.ne']
      rw [hsimp] at hmul
      rw [inv_div, div_lt_iff₀ hδ]
      linarith
    dsimp [ϑ]
    linarith
  have hk_lo' : 96 / δ * Real.log (8 / ε) ≤ k := by
    have : 96 / δ * Real.log (8 / ε) ≤ 192 / δ * Real.log (8 / ε) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hδ.le) (by linarith)
    linarith
  have hη_lt : η < (1 - 1 / (q : ℝ)) / 4 := by
    have hinv : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
    linarith
  have hdecode : 1 - ϑ ≤
      ((lpnSampleDist m n (PMF.uniformOfFintype (Fin n → F))
          (bernoulliField F η hη0.le (by linarith))).toOuterMeasure
        {t | ∀ v : Fin n → F,
          (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ v) : ℝ) ≤ 2 * η * (m : ℝ) ↔
            v = t.2.1}).toReal := by
    have hd := lpn_unique_decode_field hη0.le (by linarith) hη_lt hm
    dsimp [ϑ]
    linarith
  have hO : ε ≤ successProb (lpnProductProblem m n k (PMF.uniformOfFintype (Fin n → F))
      (bernoulliField F η hη0.le (by linarith))) (lpnProductSolver alg) := by
    rw [gen_lpn_lemma]
    exact halg
  exact lpn_amplification_of_unique_decode hk (PMF.uniformOfFintype (Fin n → F))
    (bernoulliField F η hη0.le (by linarith)) (lpnProductSolver alg)
    hε hδ hdecode hk_lo' hk_hi' hδ_hi hO

/-- Corollary `thm: main_lpn` (`general_lpn.tex:67-73`): binary dense LPN hardness
self-amplification for all $\eta \in (0, 1/8)$ and $m > \frac{2}{1 - H_2(4\eta)} n$, reducing
$\mathrm{LPN}_{\eta, n, m}$ with success $1 - \delta$ to
$\mathrm{LPN}_{(1 - (1 - 2\eta)^k)/2, kn, m}$ with success $\varepsilon$. -/
theorem main_lpn {m n k : ℕ} (hk : 0 < k) {η ε δ : ℝ}
    (hη0 : 0 < η) (hη8 : η < 1 / 8)
    (hm : 2 / (1 - qaryEntropy 2 (4 * η)) * (n : ℝ) < m)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hk_lo : 192 / δ * Real.log (8 / ε) < k)
    (hk_hi : (k : ℝ) < ε / 8 * min ((2 : ℝ) ^ n) (Real.exp (η * (m : ℝ) / 3)))
    (alg : (Matrix (Fin m) (Fin (k * n)) (ZMod 2) × (Fin m → ZMod 2)) →
      PMF (Fin (k * n) → ZMod 2))
    (halg : ε ≤ successProb (lpnBinary m (k * n) (theta k η)
      (theta_mem_Icc k hη0.le (by linarith)).1 (theta_mem_Icc k hη0.le (by linarith)).2) alg) :
    let X := Matrix (Fin m) (Fin n) (ZMod 2) × (Fin m → ZMod 2)
    let Z := Option (Fin n → ZMod 2)
    let ℓ : ℕ := ⌈4 * Real.log (3 / δ) / ε⌉₊
    DirectProductQueryBounds X Z k ℓ (none : Z) ∧
    1 - δ ≤ successProb (lpnBinary m n η hη0.le (by linarith))
      (lpnAmplifiedSolver (PMF.uniformOfFintype (Fin n → ZMod 2))
        (bernoulliZMod2 η hη0.le (by linarith)) hk (lpnProductSolver alg) (2 * η * m) ℓ) := by
  have hε1 : ε ≤ 1 := by
    have hle : successProb (lpnBinary m (k * n) (theta k η)
        (theta_mem_Icc k hη0.le (by linarith)).1
        (theta_mem_Icc k hη0.le (by linarith)).2) alg ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
    exact halg.trans hle
  have hlog_gt1 : 1 < Real.log (8 / ε) := by
    have h8 : Real.exp 1 < 8 / ε := by
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h38 : (3 : ℝ) < 8 / ε := by rw [lt_div_iff₀ hε]; linarith
      exact he3.trans h38
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (8 / ε) := Real.log_lt_log (Real.exp_pos 1) h8
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hexp_pos : 0 < Real.exp (η * (m : ℝ) / 3) := Real.exp_pos _
  set ϑ : ℝ := ((2 : ℝ) ^ n)⁻¹ + Real.exp (-(η * (m : ℝ) / 3))
  have hk_2n : (k : ℝ) < ε / 8 * (2 : ℝ) ^ n :=
    lt_of_lt_of_le hk_hi (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  have hk_exp : (k : ℝ) < ε / 8 * Real.exp (η * (m : ℝ) / 3) :=
    lt_of_lt_of_le hk_hi (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  have hk_hi' : (k : ℝ) * ϑ ≤ ε / 2 := by
    have h1 : (k : ℝ) * ((2 : ℝ) ^ n)⁻¹ ≤ ε / 8 := by
      rw [← div_eq_mul_inv, div_le_iff₀ h2n_pos]; linarith
    have h2 : (k : ℝ) * Real.exp (-(η * (m : ℝ) / 3)) ≤ ε / 8 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]; linarith
    dsimp [ϑ]; linarith
  have hδ_hi : 6 * ϑ ≤ δ := by
    have h192 : 192 / δ < (k : ℝ) := by
      have : 192 / δ * 1 < 192 / δ * Real.log (8 / ε) :=
        mul_lt_mul_of_pos_left hlog_gt1 (by positivity)
      linarith
    have h1 : 192 / δ < 1 / 8 * (2 : ℝ) ^ n := by nlinarith
    have h2 : 192 / δ < 1 / 8 * Real.exp (η * (m : ℝ) / 3) := by nlinarith
    have h2_inv : ((2 : ℝ) ^ n)⁻¹ < δ / 1536 := by
      rw [inv_lt_comm₀ h2n_pos (by positivity)]
      have hmul := mul_lt_mul_of_pos_right h1 hδ
      have hsimp : 192 / δ * δ = 192 := by field_simp [hδ.ne']
      rw [hsimp] at hmul
      rw [inv_div, div_lt_iff₀ hδ]; linarith
    have he_inv : Real.exp (-(η * (m : ℝ) / 3)) < δ / 1536 := by
      rw [Real.exp_neg, inv_lt_comm₀ hexp_pos (by positivity)]
      have hmul := mul_lt_mul_of_pos_right h2 hδ
      have hsimp : 192 / δ * δ = 192 := by field_simp [hδ.ne']
      rw [hsimp] at hmul
      rw [inv_div, div_lt_iff₀ hδ]; linarith
    dsimp [ϑ]; linarith
  have hk_lo' : 96 / δ * Real.log (8 / ε) ≤ k := by
    have : 96 / δ * Real.log (8 / ε) ≤ 192 / δ * Real.log (8 / ε) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hδ.le) (by linarith)
    linarith
  have hdecode : 1 - ϑ ≤
      ((lpnSampleDist m n (PMF.uniformOfFintype (Fin n → ZMod 2))
          (bernoulliZMod2 η hη0.le (by linarith))).toOuterMeasure
        {t | ∀ v : Fin n → ZMod 2,
          (hammingNorm ((t.1 *ᵥ t.2.1 + t.2.2) - t.1 *ᵥ v) : ℝ) ≤ 2 * η * (m : ℝ) ↔
            v = t.2.1}).toReal := by
    have hd := lpn_unique_decode_binary hη0.le hη8 hm
    dsimp [ϑ]; linarith
  have hO : ε ≤ successProb (lpnProductProblem m n k (PMF.uniformOfFintype (Fin n → ZMod 2))
      (bernoulliZMod2 η hη0.le (by linarith))) (lpnProductSolver alg) := by
    rw [gen_lpn_lemma_binary]
    exact halg
  exact lpn_amplification_of_unique_decode hk (PMF.uniformOfFintype (Fin n → ZMod 2))
    (bernoulliZMod2 η hη0.le (by linarith)) (lpnProductSolver alg)
    hε hδ hdecode hk_lo' hk_hi' hδ_hi hO

end Papers.arxiv_2605_10056
