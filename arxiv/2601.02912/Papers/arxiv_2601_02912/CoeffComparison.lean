module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Cao, Houshan Fu, "Characteristic
   quasi-polynomials of truncated arrangements", arXiv:2601.02912,
   https://arxiv.org/abs/2601.02912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02912.DeletionRestriction

import Mathlib.Data.ZMod.Basic

/-!
# Coefficient Comparisons and Combinatorial Equivalence

Formalizes Section 3.1 (`\label{Sec3-1}`, `Manuscript.tex`, lines 581--873) of Ying Cao and
Houshan Fu, *Characteristic quasi-polynomials of truncated arrangements* (`arXiv:2601.02912v1`),
under standard Lean axioms inside `namespace Papers.arxiv_2601_02912`.

## Main declarations

* `betaCoeff`, `gammaCoeff`: unsigned coefficients $\beta_j(q)$ and
  $\gamma_j(a)$, together with `charQuasiPoly_eq_sum_betaCoeff`,
  `betaCoeff_eq_charQuasiPoly_of_rank_eq`,
  `constituentPoly_eq_sum_gammaCoeff`, `gammaCoeff_eq_betaCoeff`, and
  `betaCoeff_eq_gammaCoeff_of_gcd_eq`.
* `CombEquiv`: combinatorial equivalence `a ~ b`,
  with equivalence properties and divisibility-preserved column-space solvability.
* `betaCoeff_mono_of_rank_eq_central`, `betaCoeff_mono_of_rank_eq`: central and repaired
  non-central Key Lemma.
* `betaCoeff_mono_central`, `betaCoeff_mono`: central and repaired non-central Theorem 3.6.
* `gammaCoeff_mono_central`, `gammaCoeff_mono`: central and repaired non-central Theorem 3.7.

## Formalization Notes

Lemma 3.2, Theorem 3.6, and Theorem 3.7
require every central subset to remain solvable modulo the larger modulus (`CombEquiv B b A a 1 v`
or `CombEquiv B b A a 1 (Nat.gcd v (lcmPeriod B b A a))`) in the non-central case; genuine-carrier
counterexamples to the unguarded non-central claims appear in `CountingComparison.lean` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2601_02912

open Finset Matrix Polynomial

/-! ### 1. Unsigned Coefficients `betaCoeff` and `gammaCoeff` -/

section Coefficients

/-- Unsigned coefficient $\beta_j(q)$ (`\label{Beta}`, line 588) of the characteristic
quasi-polynomial $\chi^{\text{quasi}}(\mathcal{A}^{(B, \bm b)}, q)$ at subspace rank $j$. -/
noncomputable def betaCoeff {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (q j : ℕ) : ℤ := by
  classical
  exact (-1 : ℤ) ^ (j - intRank B) *
    ∑ J : Finset (Fin m) with IsCentralSubset B b A a J ∧ subRank B A J = j,
      (-1 : ℤ) ^ J.card * (tildeDJ q B b A a J : ℤ)

/-- Definitional equation for `betaCoeff`. -/
theorem betaCoeff_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (q j : ℕ)
    [DecidablePred fun J : Finset (Fin m) ↦ IsCentralSubset B b A a J ∧ subRank B A J = j] :
    betaCoeff B b A a q j =
      (-1 : ℤ) ^ (j - intRank B) *
        ∑ J : Finset (Fin m) with IsCentralSubset B b A a J ∧ subRank B A J = j,
          (-1 : ℤ) ^ J.card * (tildeDJ q B b A a J : ℤ) := by
  classical
  dsimp [betaCoeff]
  rw [Finset.filter_congr_decidable]

/-- Unsigned constituent coefficient $\gamma_j(k)$ (`\label{gamma}`, line 838). -/
noncomputable def gammaCoeff {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (k j : ℕ) : ℤ := by
  classical
  exact (-1 : ℤ) ^ (j - intRank B) *
    ∑ J : Finset (Fin m) with IsCentralSubset B b A a J ∧ subRank B A J = j,
      (-1 : ℤ) ^ J.card * (tildeDJ k B b A a J : ℤ)

/-- Definitional equation for `gammaCoeff`. -/
theorem gammaCoeff_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (k j : ℕ)
    [DecidablePred fun J : Finset (Fin m) ↦ IsCentralSubset B b A a J ∧ subRank B A J = j] :
    gammaCoeff B b A a k j =
      (-1 : ℤ) ^ (j - intRank B) *
        ∑ J : Finset (Fin m) with IsCentralSubset B b A a J ∧ subRank B A J = j,
          (-1 : ℤ) ^ J.card * (tildeDJ k B b A a J : ℤ) := by
  classical
  dsimp [gammaCoeff]
  rw [Finset.filter_congr_decidable]

/-- Pointwise identity `gammaCoeff B b A a k j = betaCoeff B b A a k j`. -/
theorem gammaCoeff_eq_betaCoeff {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (k j : ℕ) :
    gammaCoeff B b A a k j = betaCoeff B b A a k j := by
  rfl

/-- Outside `[intRank B, intRank (stackRows B A)]`, `betaCoeff` vanishes identically. -/
theorem betaCoeff_eq_zero_of_not_mem_Icc {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (q : ℕ) {j : ℕ}
    (hj : j ∉ Finset.Icc (intRank B) (intRank (stackRows B A))) :
    betaCoeff B b A a q j = 0 := by
  classical
  rw [betaCoeff_def]
  have hempty : (Finset.univ.filter fun J : Finset (Fin m) ↦
      IsCentralSubset B b A a J ∧ subRank B A J = j) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro J _ ⟨_, rfl⟩
    apply hj
    rw [Finset.mem_Icc, intRank_stackRows_eq_subRank_univ, ← subRank_empty_eq_intRank B A]
    exact ⟨subRank_mono B A (Finset.empty_subset J), subRank_mono B A (Finset.subset_univ J)⟩
  rw [hempty, Finset.sum_empty, mul_zero]

/-- **Eq. (3.1) (`\label{CQP1}`, line 584):** expansion of `charQuasiPoly` in terms of `betaCoeff`.
-/
theorem charQuasiPoly_eq_sum_betaCoeff {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (q : ℕ) :
    charQuasiPoly B b A a q =
      ∑ j ∈ Finset.Icc (intRank B) (intRank (stackRows B A)),
        (-1 : ℤ) ^ (j - intRank B) * betaCoeff B b A a q j * (q : ℤ) ^ (n - j) := by
  classical
  have hmaps : ∀ J ∈ Finset.univ.filter (IsCentralSubset B b A a),
      subRank B A J ∈ Finset.Icc (intRank B) (intRank (stackRows B A)) := by
    intro J _
    rw [Finset.mem_Icc, intRank_stackRows_eq_subRank_univ, ← subRank_empty_eq_intRank B A]
    exact ⟨subRank_mono B A (Finset.empty_subset J), subRank_mono B A (Finset.subset_univ J)⟩
  rw [charQuasiPoly_def, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjr : intRank B ≤ j := (Finset.mem_Icc.mp hj).1
  have hfib : (Finset.univ.filter (IsCentralSubset B b A a)).filter (fun J ↦ subRank B A J = j) =
      Finset.univ.filter (fun J ↦ IsCentralSubset B b A a J ∧ subRank B A J = j) := by
    ext J; simp [Finset.mem_filter]
  rw [hfib, betaCoeff_def]
  have hsign : (-1 : ℤ) ^ (j - intRank B) * ((-1 : ℤ) ^ (j - intRank B) *
      ∑ J ∈ Finset.univ.filter (fun J ↦ IsCentralSubset B b A a J ∧ subRank B A J = j),
        (-1 : ℤ) ^ J.card * (tildeDJ q B b A a J : ℤ)) =
      ∑ J ∈ Finset.univ.filter (fun J ↦ IsCentralSubset B b A a J ∧ subRank B A J = j),
        (-1 : ℤ) ^ J.card * (tildeDJ q B b A a J : ℤ) := by
    rw [← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _), one_mul]
  rw [hsign, Finset.sum_mul]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [(Finset.mem_filter.mp hJ).2.2]

/-- Constituent polynomial expansion in terms of `gammaCoeff` (`Manuscript.tex`, line 842). -/
theorem constituentPoly_eq_sum_gammaCoeff {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (k : ℕ) :
    constituentPoly B b A a k =
      ∑ j ∈ Finset.Icc (intRank B) (intRank (stackRows B A)),
        Polynomial.C ((-1 : ℤ) ^ (j - intRank B) * gammaCoeff B b A a k j) *
          Polynomial.X ^ (n - j) := by
  classical
  have hmaps : ∀ J ∈ Finset.univ.filter (IsCentralSubset B b A a),
      subRank B A J ∈ Finset.Icc (intRank B) (intRank (stackRows B A)) := by
    intro J _
    rw [Finset.mem_Icc, intRank_stackRows_eq_subRank_univ, ← subRank_empty_eq_intRank B A]
    exact ⟨subRank_mono B A (Finset.empty_subset J), subRank_mono B A (Finset.subset_univ J)⟩
  rw [constituentPoly_def, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfib : (Finset.univ.filter (IsCentralSubset B b A a)).filter (fun J ↦ subRank B A J = j) =
      Finset.univ.filter (fun J ↦ IsCentralSubset B b A a J ∧ subRank B A J = j) := by
    ext J; simp [Finset.mem_filter]
  rw [hfib, gammaCoeff_def]
  have hsign : (-1 : ℤ) ^ (j - intRank B) * ((-1 : ℤ) ^ (j - intRank B) *
      ∑ J ∈ Finset.univ.filter (fun J ↦ IsCentralSubset B b A a J ∧ subRank B A J = j),
        (-1 : ℤ) ^ J.card * (tildeDJ k B b A a J : ℤ)) =
      ∑ J ∈ Finset.univ.filter (fun J ↦ IsCentralSubset B b A a J ∧ subRank B A J = j),
        (-1 : ℤ) ^ J.card * (tildeDJ k B b A a J : ℤ) := by
    rw [← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _), one_mul]
  rw [hsign, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [(Finset.mem_filter.mp hJ).2.2]

/-- Extraction of `(-1)^(j - intRank B) * gammaCoeff` as the `(n - j)`-th coefficient of
`constituentPoly`. -/
theorem coeff_constituentPoly_eq_signed_gammaCoeff {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (k : ℕ) {j : ℕ}
    (hjr : intRank B ≤ j) (hjs : j ≤ intRank (stackRows B A)) :
    (constituentPoly B b A a k).coeff (n - j) =
      (-1 : ℤ) ^ (j - intRank B) * gammaCoeff B b A a k j := by
  rw [constituentPoly_eq_sum_gammaCoeff, ← Polynomial.lcoeff_apply, map_sum]
  have hsn : intRank (stackRows B A) ≤ n := intRank_le_right _
  have hj_mem : j ∈ Finset.Icc (intRank B) (intRank (stackRows B A)) :=
    Finset.mem_Icc.mpr ⟨hjr, hjs⟩
  rw [Finset.sum_eq_single j]
  · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro i hi hij
    rw [Finset.mem_Icc] at hi
    have hne : n - j ≠ n - i := by omega
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ite_eq_right hne]
  · intro hj_not; exact False.elim (hj_not hj_mem)

/-- Periodicity of `betaCoeff`: `betaCoeff` depends on `q` only via `Nat.gcd q (lcmPeriod B b A a)`.
-/
theorem betaCoeff_eq_gcd_lcmPeriod {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (q j : ℕ) :
    betaCoeff B b A a q j = betaCoeff B b A a (Nat.gcd q (lcmPeriod B b A a)) j := by
  classical
  rw [betaCoeff_def, betaCoeff_def]
  congr 1
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [tildeDJ_eq_tildeDJ_gcd_lcmPeriod q B b A a (Finset.mem_filter.mp hJ).2.1]

/-- **Eq. (3.6) (`\label{Beta-gamma}`, line 850):** when `gcd(q, ρ_C) = gcd(k, ρ_C)`,
`betaCoeff B b A a q j = gammaCoeff B b A a k j`. -/
theorem betaCoeff_eq_gammaCoeff_of_gcd_eq {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) {q k : ℕ}
    (hgcd : Nat.gcd q (lcmPeriod B b A a) = Nat.gcd k (lcmPeriod B b A a)) (j : ℕ) :
    betaCoeff B b A a q j = gammaCoeff B b A a k j := by
  rw [betaCoeff_eq_gcd_lcmPeriod, gammaCoeff_eq_betaCoeff,
    betaCoeff_eq_gcd_lcmPeriod B b A a k j, hgcd]

/-- Unimodular invariance of `betaCoeff`. -/
@[simp]
theorem betaCoeff_mul_unit {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (U : GL (Fin n) ℤ) (q j : ℕ) :
    betaCoeff (B * (U : Matrix (Fin n) (Fin n) ℤ)) b (A * (U : Matrix (Fin n) (Fin n) ℤ)) a q j =
      betaCoeff B b A a q j := by
  classical
  have hrank : intRank (B * (U : Matrix (Fin n) (Fin n) ℤ)) = intRank B := by
    simpa using intRank_unit_mul_unit (1 : GL (Fin l) ℤ) B U
  simp only [betaCoeff_def, hrank, isCentralSubset_mul_unit_iff, subRank_mul_unit, tildeDJ_mul_unit]

/-- **Eq. (3.2) (`\label{Coefficient}`, line 636):** when `intRank B = intRank (stackRows B A) = s`,
`charQuasiPoly B b A a q = betaCoeff B b A a q s * q^(n - s)` and `betaCoeff` equals the
column-reduced `charQuasiPoly`. -/
theorem betaCoeff_eq_charQuasiPoly_of_rank_eq {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hrank : intRank B = intRank (stackRows B A)) (q : ℕ) :
    let s := intRank (stackRows B A)
    charQuasiPoly B b A a q = betaCoeff B b A a q s * (q : ℤ) ^ (n - s) ∧
      ∃ (BStar : Matrix (Fin l) (Fin s) ℤ) (AStar : Matrix (Fin m) (Fin s) ℤ),
        intRank BStar = s ∧ intRank (stackRows BStar AStar) = s ∧
        thresholdQ0 BStar b AStar a = thresholdQ0 B b A a ∧
        lcmPeriod BStar b AStar a = lcmPeriod B b A a ∧
        (∀ J, IsCentralSubset BStar b AStar a J ↔ IsCentralSubset B b A a J) ∧
        (∀ k, betaCoeff BStar b AStar a k s = betaCoeff B b A a k s) ∧
        (∀ k, betaCoeff BStar b AStar a k s = charQuasiPoly BStar b AStar a k) := by
  intro s
  have hcqp : charQuasiPoly B b A a q = betaCoeff B b A a q s * (q : ℤ) ^ (n - s) := by
    rw [charQuasiPoly_eq_sum_betaCoeff, hrank]
    simp [s]
  obtain ⟨hs, BStar, AStar, hstackStar, hsubStar, hcentStar, _, htildeStar, hlcmStar, hq0Star,
    _, hcharStar, _⟩ := exists_colReduced_system B b A a
  have hBStar : intRank BStar = s := by
    rw [← subRank_empty_eq_intRank BStar AStar, hsubStar ∅, subRank_empty_eq_intRank, hrank]
  have hbetaStar : ∀ k, betaCoeff BStar b AStar a k s = betaCoeff B b A a k s := fun k ↦ by
    classical
    simp only [betaCoeff_def, hBStar, hrank, hcentStar, hsubStar, htildeStar]
    rfl
  have hcharStar_beta : ∀ k, betaCoeff BStar b AStar a k s = charQuasiPoly BStar b AStar a k :=
    fun k ↦ by
      rw [charQuasiPoly_eq_sum_betaCoeff, hBStar, hstackStar]
      simp [s]
  exact ⟨hcqp, BStar, AStar, hBStar, hstackStar, hq0Star, hlcmStar, hcentStar,
    hbetaStar, hcharStar_beta⟩

/-- Deletion–restriction recurrence for `betaCoeff`: when `intRank (snocRow B (A i₀)) = intRank B
+ 1`, `betaCoeff B b A a q j` equals the sum of the deleted and restricted `betaCoeff` values. -/
theorem betaCoeff_deletion_restriction {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin (m + 1)) (Fin n) ℤ) (a : Fin (m + 1) → ℤ)
    (i₀ : Fin (m + 1)) (hrank : intRank (snocRow B (A i₀)) = intRank B + 1) (q j : ℕ) :
    betaCoeff B b A a q j =
      betaCoeff B b (delRowMatrix A i₀) (delRowVec a i₀) q j +
        betaCoeff (snocRow B (A i₀)) (Fin.snoc b (a i₀))
          (delRowMatrix A i₀) (delRowVec a i₀) q j := by
  let B' := snocRow B (A i₀)
  let b' : Fin (l + 1) → ℤ := Fin.snoc (α := fun _ ↦ ℤ) b (a i₀)
  let A' := delRowMatrix A i₀
  let a' := delRowVec a i₀
  have hrank' : intRank B' = intRank B + 1 := hrank
  by_cases hj : j ∈ Finset.Icc (intRank B) (intRank (stackRows B A))
  · have hjr : intRank B ≤ j := (Finset.mem_Icc.mp hj).1
    have hjs : j ≤ intRank (stackRows B A) := (Finset.mem_Icc.mp hj).2
    have hdel_le_s : intRank (stackRows B A') ≤ intRank (stackRows B A) := by
      rw [intRank_stackRows_eq_subRank_univ, intRank_stackRows_eq_subRank_univ]
      let emb := i₀.succAboveEmb
      have hsub : Finset.univ.map emb ⊆ Finset.univ := Finset.subset_univ _
      have heq_rank : subRank B A' Finset.univ = subRank B A (Finset.univ.map emb) := by
        obtain ⟨e, hM, _⟩ := truncMatrix_delRow_eq B b A a i₀ Finset.univ
        rw [← intRank_truncMatrix_eq_subRank, ← intRank_truncMatrix_eq_subRank]
        exact (intRank_rowReindex hM).symm
      rw [heq_rank]
      exact subRank_mono B A hsub
    have hres_le_s : intRank (stackRows B' A') ≤ intRank (stackRows B A) := by
      rw [intRank_stackRows_eq_subRank_univ, intRank_stackRows_eq_subRank_univ]
      have hsub : insert i₀ (Finset.univ.map i₀.succAboveEmb) ⊆ Finset.univ :=
        Finset.subset_univ _
      have heq_rank : subRank B' A' Finset.univ =
          subRank B A (insert i₀ (Finset.univ.map i₀.succAboveEmb)) := by
        obtain ⟨e, hM, _⟩ := truncMatrix_resRow_eq B b A a i₀ Finset.univ
        rw [← intRank_truncMatrix_eq_subRank, ← intRank_truncMatrix_eq_subRank]
        exact (intRank_rowReindex hM).symm
      rw [heq_rank]
      exact subRank_mono B A hsub
    have hcoeff_main :
        (constituentPoly B b A a q).coeff (n - j) =
          (constituentPoly B b A' a' q).coeff (n - j) -
            (constituentPoly B' b' A' a' q).coeff (n - j) := by
      rw [constituentPoly_deletion_restriction B b A a i₀ q, Polynomial.coeff_sub]
    have hLHS : (constituentPoly B b A a q).coeff (n - j) =
        (-1 : ℤ) ^ (j - intRank B) * betaCoeff B b A a q j :=
      coeff_constituentPoly_eq_signed_gammaCoeff B b A a q hjr hjs
    have hDel : (constituentPoly B b A' a' q).coeff (n - j) =
        (-1 : ℤ) ^ (j - intRank B) * betaCoeff B b A' a' q j := by
      by_cases hj_del : j ≤ intRank (stackRows B A')
      · exact coeff_constituentPoly_eq_signed_gammaCoeff B b A' a' q hjr hj_del
      · have hj_not : j ∉ Finset.Icc (intRank B) (intRank (stackRows B A')) := by
          rw [Finset.mem_Icc]; omega
        rw [betaCoeff_eq_zero_of_not_mem_Icc B b A' a' q hj_not, mul_zero,
          constituentPoly_eq_sum_gammaCoeff, ← Polynomial.lcoeff_apply, map_sum]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        have hsn : intRank (stackRows B A') ≤ n := intRank_le_right _
        have hsn' : intRank (stackRows B A) ≤ n := intRank_le_right _
        have hne : n - j ≠ n - i := by omega
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ite_eq_right hne]
    have hRes : (constituentPoly B' b' A' a' q).coeff (n - j) =
        -((-1 : ℤ) ^ (j - intRank B) * betaCoeff B' b' A' a' q j) := by
      by_cases hj_res : j ∈ Finset.Icc (intRank B') (intRank (stackRows B' A'))
      · have hjr' : intRank B' ≤ j := (Finset.mem_Icc.mp hj_res).1
        have hjs' : j ≤ intRank (stackRows B' A') := (Finset.mem_Icc.mp hj_res).2
        rw [coeff_constituentPoly_eq_signed_gammaCoeff B' b' A' a' q hjr' hjs',
          gammaCoeff_eq_betaCoeff]
        have hsub : j - intRank B = (j - intRank B') + 1 := by omega
        rw [hsub, pow_succ]
        ring
      · have hj_not : j ∉ Finset.Icc (intRank B') (intRank (stackRows B' A')) := hj_res
        rw [betaCoeff_eq_zero_of_not_mem_Icc B' b' A' a' q hj_not, mul_zero, neg_zero,
          constituentPoly_eq_sum_gammaCoeff, ← Polynomial.lcoeff_apply, map_sum]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        have hsn' : intRank (stackRows B A) ≤ n := intRank_le_right _
        have hne : n - j ≠ n - i := by
          rw [Finset.mem_Icc] at hj_res
          push Not at hj_res
          by_cases h1 : intRank B' ≤ j
          · have := hj_res h1; omega
          · omega
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ite_eq_right hne]
    rw [hLHS, hDel, hRes, sub_neg_eq_add, ← mul_add] at hcoeff_main
    have hsq := congrArg ((-1 : ℤ) ^ (j - intRank B) * ·) hcoeff_main
    rwa [← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul,
      Even.neg_one_pow (even_two_mul _), one_mul, one_mul] at hsq
  · have hdel_not : j ∉ Finset.Icc (intRank B) (intRank (stackRows B A')) := by
      rw [Finset.mem_Icc] at hj ⊢
      intro ⟨h1, h2⟩
      apply hj
      refine ⟨h1, h2.trans ?_⟩
      rw [intRank_stackRows_eq_subRank_univ, intRank_stackRows_eq_subRank_univ]
      obtain ⟨e, hM, _⟩ := truncMatrix_delRow_eq B b A a i₀ Finset.univ
      have heq_rank : subRank B A' Finset.univ = subRank B A (Finset.univ.map i₀.succAboveEmb) := by
        rw [← intRank_truncMatrix_eq_subRank, ← intRank_truncMatrix_eq_subRank]
        exact (intRank_rowReindex hM).symm
      rw [heq_rank]
      exact subRank_mono B A (Finset.subset_univ _)
    have hres_not : j ∉ Finset.Icc (intRank B') (intRank (stackRows B' A')) := by
      rw [Finset.mem_Icc] at hj ⊢
      intro ⟨h1, h2⟩
      apply hj
      refine ⟨by omega, h2.trans ?_⟩
      rw [intRank_stackRows_eq_subRank_univ, intRank_stackRows_eq_subRank_univ]
      obtain ⟨e, hM, _⟩ := truncMatrix_resRow_eq B b A a i₀ Finset.univ
      have heq_rank : subRank B' A' Finset.univ =
          subRank B A (insert i₀ (Finset.univ.map i₀.succAboveEmb)) := by
        rw [← intRank_truncMatrix_eq_subRank, ← intRank_truncMatrix_eq_subRank]
        exact (intRank_rowReindex hM).symm
      rw [heq_rank]
      exact subRank_mono B A (Finset.subset_univ _)
    rw [betaCoeff_eq_zero_of_not_mem_Icc B b A a q hj,
      betaCoeff_eq_zero_of_not_mem_Icc B b A' a' q hdel_not,
      betaCoeff_eq_zero_of_not_mem_Icc B' b' A' a' q hres_not, add_zero]

end Coefficients

/-! ### 2. Combinatorial Equivalence: Lemma 3.4, Proposition 3.5, Eq. (3.5) -/

section CombinatorialEquivalence

/-- Two positive integers `u` and `v` are combinatorially equivalent with respect to
$\mathcal{A}^{(B, \bm b)}$ (`Manuscript.tex`, lines 701--704) when $0 < u, 0 < v$ and for every
central subset $J$, the modular intersection $\bigcap_{j \in J} H_{j, q}^{(B, \bm b)}$ is
nonempty for $q = u$ iff it is nonempty for $q = v$. -/
def CombEquiv {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (u v : ℕ) : Prop :=
  0 < u ∧ 0 < v ∧
    ∀ J : Finset (Fin m), IsCentralSubset B b A a J →
      ((modSolSet u (truncMatrix B A J) (truncRhs b a J)).Nonempty ↔
        (modSolSet v (truncMatrix B A J) (truncRhs b a J)).Nonempty)

/-- Definitional equation for `CombEquiv`. -/
theorem combEquiv_def {l m n : ℕ} (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) (u v : ℕ) :
    CombEquiv B b A a u v ↔
      0 < u ∧ 0 < v ∧
        ∀ J : Finset (Fin m), IsCentralSubset B b A a J →
          ((modSolSet u (truncMatrix B A J) (truncRhs b a J)).Nonempty ↔
            (modSolSet v (truncMatrix B A J) (truncRhs b a J)).Nonempty) := by
  rfl

/-- Characterization of `CombEquiv B b A a 1 q` (every central subset `J` is solvable mod `q`). -/
theorem combEquiv_one_iff {l m n q : ℕ} (hq : 0 < q) (B : Matrix (Fin l) (Fin n) ℤ)
    (b : Fin l → ℤ) (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) :
    CombEquiv B b A a 1 q ↔
      ∀ J : Finset (Fin m), IsCentralSubset B b A a J →
        Matrix.intCastVecHom (Fin (l + J.card)) q (truncRhs b a J) ∈
          Matrix.modSubgroup q (truncMatrix B A J) := by
  rw [combEquiv_def]
  simp only [zero_lt_one, hq, true_and]
  refine forall₂_congr fun J _ ↦ ?_
  have h1 : (modSolSet 1 (truncMatrix B A J) (truncRhs b a J)).Nonempty :=
    ⟨0, by
      rw [mem_modSolSet_iff]
      ext i; exact Subsingleton.elim _ _⟩
  rw [iff_true_left h1, modSolSet_nonempty_iff]

/-- Reflexivity of `CombEquiv` on positive integers. -/
theorem combEquiv_refl {l m n u : ℕ} (hu : 0 < u) (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) : CombEquiv B b A a u u :=
  ⟨hu, hu, fun _ _ ↦ Iff.rfl⟩

/-- Symmetry of `CombEquiv`. -/
theorem combEquiv_symm {l m n u v : ℕ} {B : Matrix (Fin l) (Fin n) ℤ} {b : Fin l → ℤ}
    {A : Matrix (Fin m) (Fin n) ℤ} {a : Fin m → ℤ} (h : CombEquiv B b A a u v) :
    CombEquiv B b A a v u :=
  ⟨h.2.1, h.1, fun J hJ ↦ (h.2.2 J hJ).symm⟩

/-- Transitivity of `CombEquiv`. -/
theorem combEquiv_trans {l m n u v w : ℕ} {B : Matrix (Fin l) (Fin n) ℤ} {b : Fin l → ℤ}
    {A : Matrix (Fin m) (Fin n) ℤ} {a : Fin m → ℤ}
    (h₁ : CombEquiv B b A a u v) (h₂ : CombEquiv B b A a v w) :
    CombEquiv B b A a u w :=
  ⟨h₁.1, h₂.2.1, fun J hJ ↦ (h₁.2.2 J hJ).trans (h₂.2.2 J hJ)⟩

/-- In the central case (`b = 0, a = 0`), every pair of positive integers is combinatorially
equivalent. -/
theorem combEquiv_zero {l m n u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (B : Matrix (Fin l) (Fin n) ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    CombEquiv B 0 A 0 u v := by
  refine ⟨hu, hv, fun J _ ↦ ?_⟩
  have hz : truncRhs (0 : Fin l → ℤ) (0 : Fin m → ℤ) J = 0 := by
    ext i; simp only [truncRhs_apply, Pi.zero_apply]
    cases finSumFinEquiv.symm i <;> rfl
  simp only [hz]
  exact ⟨fun _ ↦ ⟨0, zero_mem_modSolSet_zero v _⟩, fun _ ↦ ⟨0, zero_mem_modSolSet_zero u _⟩⟩

/-- **Lemma 3.4 (`\label{GCD1}`, lines 707--724):** if `gcd(u, ρ_C) = gcd(v, ρ_C)` for positive
`u, v`, then `CombEquiv B b A a u v`. -/
theorem combEquiv_of_gcd_lcmPeriod_eq {l m n u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hgcd : Nat.gcd u (lcmPeriod B b A a) = Nat.gcd v (lcmPeriod B b A a)) :
    CombEquiv B b A a u v := by
  refine ⟨hu, hv, fun J hJ ↦ ?_⟩
  rw [modSolSet_nonempty_iff, modSolSet_nonempty_iff,
    mem_modSubgroup_iff_gcd_invFactor_snocCol hu,
    mem_modSubgroup_iff_gcd_invFactor_snocCol hv]
  let ρ := lcmPeriod B b A a
  have hrank_eq : intRank (truncAugMatrix B b A a J) = intRank (truncMatrix B A J) :=
    (isCentralSubset_iff_intRank_truncAugMatrix_eq B b A a J).mp hJ
  rw [truncAugMatrix_def] at hrank_eq
  refine forall₂_congr fun j hj ↦ ?_
  have hdvd_num : (invFactor (snocCol (truncMatrix B A J) (truncRhs b a J)) j).natAbs ∣ ρ := by
    rw [← truncAugMatrix_def]
    exact invFactor_truncAugMatrix_dvd_lcmPeriod B b A a hJ (by simpa [truncAugMatrix_def] using hj)
  have hdvd_den : (invFactor (truncMatrix B A J) j).natAbs ∣ ρ :=
    invFactor_truncMatrix_dvd_lcmPeriod B b A a hJ (hrank_eq ▸ hj)
  have hgcd_eq : ∀ d : ℕ, d ∣ ρ → Nat.gcd u d = Nat.gcd v d := fun d hd ↦ by
    calc Nat.gcd u d
        = Nat.gcd u (Nat.gcd ρ d) := by rw [Nat.gcd_eq_right hd]
      _ = Nat.gcd (Nat.gcd u ρ) d := (Nat.gcd_assoc u ρ d).symm
      _ = Nat.gcd (Nat.gcd v ρ) d := by rw [hgcd]
      _ = Nat.gcd v (Nat.gcd ρ d) := Nat.gcd_assoc v ρ d
      _ = Nat.gcd v d := by rw [Nat.gcd_eq_right hd]
  rw [hgcd_eq _ hdvd_num, hgcd_eq _ hdvd_den]

/-- **Proposition 3.5 (`\label{GCD2}`, lines 725--734):** `CombEquiv B b A a u v` holds if and only
if `CombEquiv B b A a (gcd(u, ρ_C)) (gcd(v, ρ_C))`. -/
theorem combEquiv_iff_gcd_lcmPeriod {l m n u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ) :
    CombEquiv B b A a u v ↔
      CombEquiv B b A a (Nat.gcd u (lcmPeriod B b A a)) (Nat.gcd v (lcmPeriod B b A a)) := by
  let ρ := lcmPeriod B b A a
  have hρ : 0 < ρ := lcmPeriod_pos B b A a
  have hgu : 0 < Nat.gcd u ρ := Nat.gcd_pos_of_pos_right u hρ
  have hgv : 0 < Nat.gcd v ρ := Nat.gcd_pos_of_pos_right v hρ
  have h1 : CombEquiv B b A a u (Nat.gcd u ρ) :=
    combEquiv_of_gcd_lcmPeriod_eq hu hgu B b A a (by
      rw [Nat.gcd_eq_left (Nat.gcd_dvd_right u ρ)])
  have h2 : CombEquiv B b A a v (Nat.gcd v ρ) :=
    combEquiv_of_gcd_lcmPeriod_eq hv hgv B b A a (by
      rw [Nat.gcd_eq_left (Nat.gcd_dvd_right v ρ)])
  exact ⟨fun huv ↦ combEquiv_trans (combEquiv_symm h1) (combEquiv_trans huv h2),
    fun hg ↦ combEquiv_trans h1 (combEquiv_trans hg (combEquiv_symm h2))⟩

/-- **Eq. (3.5) (`\label{Equi}`, lines 794--803):** when `gcd(u, ρ_C) ∣ gcd(v, ρ_C)`,
`CombEquiv B b A a u v` is equivalent to: for every central `J`, `[c_J]_u ∈ Col_u(C_J)` implies
`[c_J]_v ∈ Col_v(C_J)`. -/
theorem combEquiv_iff_forall_mem_modSubgroup_of_dvd_gcd {l m n u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hdvd : Nat.gcd u (lcmPeriod B b A a) ∣ Nat.gcd v (lcmPeriod B b A a)) :
    CombEquiv B b A a u v ↔
      ∀ J : Finset (Fin m), IsCentralSubset B b A a J →
        Matrix.intCastVecHom (Fin (l + J.card)) u (truncRhs b a J) ∈
            Matrix.modSubgroup u (truncMatrix B A J) →
          Matrix.intCastVecHom (Fin (l + J.card)) v (truncRhs b a J) ∈
            Matrix.modSubgroup v (truncMatrix B A J) := by
  let ρ := lcmPeriod B b A a
  have hρ : 0 < ρ := lcmPeriod_pos B b A a
  have hgu : 0 < Nat.gcd u ρ := Nat.gcd_pos_of_pos_right u hρ
  have hgv : 0 < Nat.gcd v ρ := Nat.gcd_pos_of_pos_right v hρ
  obtain ⟨c, hc⟩ := hdvd
  have hcpos : 0 < c := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hc; exact hgv.ne' hc
  let u' := Nat.gcd u ρ + thresholdQ0 B b A a * ρ
  let v' := c * u'
  have hu'pos : 0 < u' := Nat.add_pos_left hgu _
  have hv'pos : 0 < v' := Nat.mul_pos hcpos hu'pos
  have hgcdu' : Nat.gcd u' ρ = Nat.gcd u ρ := by
    dsimp only [u']; rw [Nat.gcd_add_mul_right_left, Nat.gcd_eq_left (Nat.gcd_dvd_right u ρ)]
  have hgcdv' : Nat.gcd v' ρ = Nat.gcd v ρ := by
    have hmul : v' = Nat.gcd v ρ + c * thresholdQ0 B b A a * ρ := by
      dsimp only [v', u']
      rw [mul_add, ← mul_assoc, mul_comm c (Nat.gcd u ρ), ← hc, mul_assoc]
    rw [hmul, Nat.gcd_add_mul_right_left, Nat.gcd_eq_left (Nat.gcd_dvd_right v ρ)]
  have h1 : CombEquiv B b A a u u' := combEquiv_of_gcd_lcmPeriod_eq hu hu'pos B b A a hgcdu'.symm
  have h2 : CombEquiv B b A a v v' := combEquiv_of_gcd_lcmPeriod_eq hv hv'pos B b A a hgcdv'.symm
  constructor
  · intro huv J hJ hmem_u
    exact (modSolSet_nonempty_iff v _ _).mp ((huv.2.2 J hJ).mp
      ((modSolSet_nonempty_iff u _ _).mpr hmem_u))
  · intro himp
    refine ⟨hu, hv, fun J hJ ↦ ?_⟩
    rw [modSolSet_nonempty_iff, modSolSet_nonempty_iff]
    refine ⟨himp J hJ, fun hmem_v ↦ ?_⟩
    have hmem_v' : Matrix.intCastVecHom (Fin (l + J.card)) v' (truncRhs b a J) ∈
        Matrix.modSubgroup v' (truncMatrix B A J) :=
      (modSolSet_nonempty_iff v' _ _).mp ((h2.2.2 J hJ).mp
        ((modSolSet_nonempty_iff v _ _).mpr hmem_v))
    have hmem_u' : Matrix.intCastVecHom (Fin (l + J.card)) u' (truncRhs b a J) ∈
        Matrix.modSubgroup u' (truncMatrix B A J) := by
      rw [show v' = c * u' from rfl] at hmem_v'
      exact mem_modSubgroup_of_mem_mul hmem_v'
    exact (modSolSet_nonempty_iff u _ _).mp ((h1.2.2 J hJ).mpr
      ((modSolSet_nonempty_iff u' _ _).mpr hmem_u'))

/-- Combinatorial equivalence restricts to the deletion sub-arrangement
`(B, b, delRowMatrix A i₀, delRowVec a i₀)`. -/
theorem CombEquiv.delRow {l m n u v : ℕ} {B : Matrix (Fin l) (Fin n) ℤ} {b : Fin l → ℤ}
    {A : Matrix (Fin (m + 1)) (Fin n) ℤ} {a : Fin (m + 1) → ℤ} (i₀ : Fin (m + 1))
    (h : CombEquiv B b A a u v) :
    CombEquiv B b (delRowMatrix A i₀) (delRowVec a i₀) u v := by
  refine ⟨h.1, h.2.1, fun J hJ ↦ ?_⟩
  obtain ⟨e, hM, hc⟩ := truncMatrix_delRow_eq B b A a i₀ J
  have hKc : IsCentralSubset B b A a (J.map i₀.succAboveEmb) := by
    rw [isCentralSubset_iff_intRank_truncAugMatrix_eq, truncAugMatrix_def] at hJ ⊢
    rwa [intRank_snocCol_rowReindex hM hc, intRank_rowReindex hM]
  have heqv := h.2.2 (J.map i₀.succAboveEmb) hKc
  rwa [modSolSet_rowReindex u hM hc, modSolSet_rowReindex v hM hc] at heqv

/-- Combinatorial equivalence restricts to the restriction sub-arrangement
`(snocRow B (A i₀), Fin.snoc b (a i₀), delRowMatrix A i₀, delRowVec a i₀)`. -/
theorem CombEquiv.resRow {l m n u v : ℕ} {B : Matrix (Fin l) (Fin n) ℤ} {b : Fin l → ℤ}
    {A : Matrix (Fin (m + 1)) (Fin n) ℤ} {a : Fin (m + 1) → ℤ} (i₀ : Fin (m + 1))
    (h : CombEquiv B b A a u v) :
    CombEquiv (snocRow B (A i₀)) (Fin.snoc b (a i₀))
      (delRowMatrix A i₀) (delRowVec a i₀) u v := by
  refine ⟨h.1, h.2.1, fun J hJ ↦ ?_⟩
  obtain ⟨e, hM, hc⟩ := truncMatrix_resRow_eq B b A a i₀ J
  have hKc : IsCentralSubset B b A a (insert i₀ (J.map i₀.succAboveEmb)) := by
    rw [isCentralSubset_iff_intRank_truncAugMatrix_eq, truncAugMatrix_def] at hJ ⊢
    rwa [intRank_snocCol_rowReindex hM hc, intRank_rowReindex hM]
  have heqv := h.2.2 (insert i₀ (J.map i₀.succAboveEmb)) hKc
  rwa [modSolSet_rowReindex u hM hc, modSolSet_rowReindex v hM hc] at heqv

end CombinatorialEquivalence

/-! ### 3. Key Lemma and Main Comparison Theorems -/

section KeyLemmaAndMainComparison

private lemma truncComplementMod_central_scale_inj {l m n u c : ℕ} (hu : 0 < u) (hc : 0 < c)
    (B : Matrix (Fin l) (Fin n) ℤ) (A : Matrix (Fin m) (Fin n) ℤ) :
    truncComplementCard u B 0 A 0 ≤ truncComplementCard (u * c) B 0 A 0 := by
  have : NeZero u := ⟨hu.ne'⟩
  have huc : 0 < u * c := Nat.mul_pos hu hc
  have : NeZero (u * c) := ⟨huc.ne'⟩
  let φ : (Fin n → ZMod u) → (Fin n → ZMod (u * c)) :=
    fun x k ↦ ((c * (x k).val : ℕ) : ZMod (u * c))
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    ext k
    have hk := congrFun hxy k
    dsimp only [φ] at hk
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq] at hk
    have hx_lt : (x k).val < u := ZMod.val_lt (x k)
    have hy_lt : (y k).val < u := ZMod.val_lt (y k)
    have hmul : (c * (x k).val) % (c * u) = (c * (y k).val) % (c * u) := by
      simpa [mul_comm u c] using hk
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt hx_lt,
      Nat.mod_eq_of_lt hy_lt] at hmul
    exact ZMod.val_injective u (Nat.mul_left_cancel hc hmul)
  have hφ_int : ∀ (x : Fin n → ZMod u) (w : Fin n → ℤ),
      (∑ k : Fin n, (w k : ZMod (u * c)) * φ x k) = 0 →
        (∑ k : Fin n, (w k : ZMod u) * x k) = 0 := by
    intro x w hsum
    have hsumZ : ((u * c : ℕ) : ℤ) ∣ ∑ k : Fin n, w k * ((c : ℤ) * ((x k).val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [φ, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hsum
    have hmulZ : ((c : ℤ) * (u : ℤ)) ∣ (c : ℤ) * ∑ k : Fin n, w k * ((x k).val : ℤ) := by
      have h1 : (∑ k : Fin n, w k * ((c : ℤ) * ((x k).val : ℤ))) =
          (c : ℤ) * ∑ k : Fin n, w k * ((x k).val : ℤ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [← h1]; simpa [mul_comm u c, Nat.cast_mul] using hsumZ
    have huZ : (u : ℤ) ∣ ∑ k : Fin n, w k * ((x k).val : ℤ) :=
      (Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hc.ne')).mp hmulZ
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at huZ
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using huZ
  have hφ_maps : ∀ (x : Fin n → ZMod u) (w : Fin n → ℤ),
      (∑ k : Fin n, (w k : ZMod u) * x k) = 0 →
        (∑ k : Fin n, (w k : ZMod (u * c)) * φ x k) = 0 := by
    intro x w hsum
    have huZ : (u : ℤ) ∣ ∑ k : Fin n, w k * ((x k).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using hsum
    have hucZ : ((u * c : ℕ) : ℤ) ∣ ∑ k : Fin n, w k * ((c : ℤ) * ((x k).val : ℤ)) := by
      have h1 : (∑ k : Fin n, w k * ((c : ℤ) * ((x k).val : ℤ))) =
          (∑ k : Fin n, w k * ((x k).val : ℤ)) * (c : ℤ) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, Nat.cast_mul]
      exact Int.mul_dvd_mul_right (c : ℤ) huZ
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hucZ
    simpa [φ, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hucZ
  let f : truncComplementMod u B 0 A 0 → truncComplementMod (u * c) B 0 A 0 :=
    fun ⟨x, hx⟩ ↦ ⟨φ x, by
      rw [mem_truncComplementMod_iff] at hx ⊢
      refine ⟨funext fun i ↦ ?_, fun i hzero ↦ ?_⟩
      · have hxi := congrFun hx.1 i
        simp only [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Int.coe_castRingHom, Matrix.intCastVecHom_apply, Pi.zero_apply, Int.cast_zero] at hxi ⊢
        exact hφ_maps x (B i) hxi
      · simp only [Pi.zero_apply, Int.cast_zero] at hzero
        exact hx.2 i (by simpa using hφ_int x (A i) hzero)⟩
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (hφ_inj (congrArg Subtype.val hxy))
  rw [truncComplementCard_def, truncComplementCard_def]
  exact Nat.card_le_card_of_injective f hf_inj

/-- **Lemma 3.2 (`\label{Key-Lemma}`, central case):** when `intRank B = intRank (stackRows B A)
= s` and `b = 0, a = 0`, `0 < u`, `0 < v`, and `u ∣ v` imply
`0 ≤ betaCoeff B 0 A 0 u s ≤ betaCoeff B 0 A 0 v s`. -/
theorem betaCoeff_mono_of_rank_eq_central {l m n u v : ℕ} (hu : 0 < u) (hv : 0 < v) (huv : u ∣ v)
    (B : Matrix (Fin l) (Fin n) ℤ) (A : Matrix (Fin m) (Fin n) ℤ)
    (hrank : intRank B = intRank (stackRows B A)) :
    0 ≤ betaCoeff B 0 A 0 u (intRank (stackRows B A)) ∧
      betaCoeff B 0 A 0 u (intRank (stackRows B A)) ≤
        betaCoeff B 0 A 0 v (intRank (stackRows B A)) := by
  obtain ⟨c, rfl⟩ := huv
  have hcpos : 0 < c := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hv; omega
  obtain ⟨_, BStar, AStar, _, hstackStar, hq0Star, _, _, hbetaStar, hcharStar⟩ :=
    betaCoeff_eq_charQuasiPoly_of_rank_eq B 0 A 0 hrank u
  have hq0_zero : thresholdQ0 BStar 0 AStar 0 = 0 := thresholdQ0_zero BStar AStar
  have hu_gt : thresholdQ0 BStar 0 AStar 0 < u := by omega
  have huc_gt : thresholdQ0 BStar 0 AStar 0 < u * c := by omega
  have hu_eq : betaCoeff B 0 A 0 u (intRank (stackRows B A)) =
      (truncComplementCard u BStar 0 AStar 0 : ℤ) := by
    rw [← hbetaStar u, hcharStar u,
      ← truncComplementCard_eq_charQuasiPoly_of_gt BStar 0 AStar 0 hu_gt]
  have hv_eq : betaCoeff B 0 A 0 (u * c) (intRank (stackRows B A)) =
      (truncComplementCard (u * c) BStar 0 AStar 0 : ℤ) := by
    rw [← hbetaStar (u * c), hcharStar (u * c),
      ← truncComplementCard_eq_charQuasiPoly_of_gt BStar 0 AStar 0 huc_gt]
  rw [hu_eq, hv_eq]
  exact ⟨Nat.cast_nonneg _,
    Int.ofNat_le.mpr (truncComplementMod_central_scale_inj hu hcpos BStar AStar)⟩

private lemma isCentralSubset_iff_subset_centralSingletons_of_rank_eq {l m n : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hV : IsCentralSubset B b A a ∅)
    (hrank : intRank B = intRank (stackRows B A))
    [DecidablePred fun i : Fin m ↦ IsCentralSubset B b A a {i}] :
    let I₀ := Finset.univ.filter fun i : Fin m ↦ IsCentralSubset B b A a {i}
    ∀ J : Finset (Fin m), IsCentralSubset B b A a J ↔ J ⊆ I₀ := by
  intro I₀ J
  constructor
  · intro hJ i hiJ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hJ.subset (Finset.singleton_subset_iff.mpr hiJ)⟩
  · intro hJI₀
    rcases (isCentralSubset_iff B b A a ∅).mp hV with ⟨x₀, hx₀⟩
    rw [mem_truncSubspace_iff] at hx₀
    rw [isCentralSubset_iff]
    refine ⟨x₀, (mem_truncSubspace_iff B b A a J x₀).mpr ⟨hx₀.1, fun j hj ↦ ?_⟩⟩
    have hj_cent : IsCentralSubset B b A a {j} := (Finset.mem_filter.mp (hJI₀ hj)).2
    rcases (isCentralSubset_iff B b A a {j}).mp hj_cent with ⟨y, hy⟩
    rw [mem_truncSubspace_iff] at hy
    have hrow_mem : (A.map (Int.cast : ℤ → ℚ)).row j ∈ rowSpanSub B A ∅ := by
      have hmono := subRank_mono B A (Finset.empty_subset {j})
      have hle := subRank_mono B A (Finset.subset_univ {j})
      rw [← intRank_stackRows_eq_subRank_univ, ← hrank, ← subRank_empty_eq_intRank B A] at hle
      have heq : subRank B A {j} = subRank B A ∅ := by omega
      rw [subRank_def, subRank_def] at heq
      have heq_span : rowSpanSub B A ∅ = rowSpanSub B A {j} :=
        Submodule.eq_of_le_of_finrank_eq (rowSpanSub_mono B A (Finset.empty_subset _)) heq.symm
      rw [heq_span, rowSpanSub_def]
      exact Submodule.subset_span (Set.mem_union_right _ ⟨j, Finset.mem_singleton_self j, rfl⟩)
    have hpair : ∀ w ∈ rowSpanSub B A ∅,
        ∑ k : Fin n, (w k : ℝ) * x₀ k = ∑ k : Fin n, (w k : ℝ) * y k := by
      intro w hw
      rw [rowSpanSub_def] at hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro u (⟨i, rfl⟩ | ⟨_, hmem, _⟩)
        · have hx₀i := congrFun hx₀.1 i
          have hyi := congrFun hy.1 i
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hx₀i hyi
          simpa [Matrix.row_apply] using hx₀i.trans hyi.symm
        · simp at hmem
      · simp
      · intro u₁ u₂ _ _ hu₁ hu₂
        simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib, hu₁, hu₂]
      · intro c u _ hu
        simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_assoc, ← Finset.mul_sum, hu]
    have heq := hpair _ hrow_mem
    simpa [Matrix.row_apply] using heq.trans (hy.2 j (Finset.mem_singleton_self j))

private def subSubsetEmb {m : ℕ} (I₀ : Finset (Fin m)) : Fin I₀.card ↪ Fin m :=
  (I₀.orderEmbOfFin rfl).toEmbedding

private lemma subSubsetEmb_strictMono {m : ℕ} (I₀ : Finset (Fin m)) :
    StrictMono (subSubsetEmb I₀) :=
  (I₀.orderEmbOfFin rfl).strictMono

private lemma mem_map_subSubsetEmb_iff {m : ℕ} {I₀ J : Finset (Fin m)} :
    J ⊆ I₀ ↔ ∃ J' : Finset (Fin I₀.card), J'.map (subSubsetEmb I₀) = J := by
  constructor
  · intro hJ
    refine ⟨Finset.univ.filter fun k : Fin I₀.card ↦ subSubsetEmb I₀ k ∈ J, ?_⟩
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro hx
      have hxI : x ∈ I₀ := hJ hx
      have hx_range : x ∈ Set.range (I₀.orderEmbOfFin (rfl : I₀.card = I₀.card)) := by
        simpa [Finset.range_orderEmbOfFin] using hxI
      rcases hx_range with ⟨k, rfl⟩
      exact ⟨k, hx, rfl⟩
  · rintro ⟨J', rfl⟩ x hx
    rcases Finset.mem_map.mp hx with ⟨k, _, rfl⟩
    exact I₀.orderEmbOfFin_mem rfl k

/-- **Lemma 3.2 (`\label{Key-Lemma}`, repaired non-central form):** if
`intRank B = intRank (stackRows B A) = s`, `0 < u`, `0 < v`, `u ∣ v`, and every central subset is
solvable modulo `v` (`CombEquiv B b A a 1 v`), then
`0 ≤ betaCoeff B b A a u s ≤ betaCoeff B b A a v s`. -/
theorem betaCoeff_mono_of_rank_eq {l m n u v : ℕ} (hu : 0 < u) (hv : 0 < v) (huv : u ∣ v)
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hrank : intRank B = intRank (stackRows B A))
    (hsolv : CombEquiv B b A a 1 v) :
    0 ≤ betaCoeff B b A a u (intRank (stackRows B A)) ∧
      betaCoeff B b A a u (intRank (stackRows B A)) ≤
        betaCoeff B b A a v (intRank (stackRows B A)) := by
  classical
  by_cases hV : IsCentralSubset B b A a ∅
  · let I₀ := Finset.univ.filter fun i : Fin m ↦ IsCentralSubset B b A a {i}
    have hcent_iff := isCentralSubset_iff_subset_centralSingletons_of_rank_eq B b A a hV hrank
    have hI₀_cent : IsCentralSubset B b A a I₀ := (hcent_iff I₀).mpr Finset.Subset.rfl
    have hI₀_sol_v : Matrix.intCastVecHom (Fin (l + I₀.card)) v (truncRhs b a I₀) ∈
        Matrix.modSubgroup v (truncMatrix B A I₀) :=
      ((combEquiv_one_iff hv B b A a).mp hsolv) I₀ hI₀_cent
    obtain ⟨x₀, hx₀⟩ := (modSolSet_nonempty_iff v _ _).mpr hI₀_sol_v
    have hcent_sol_v : ∀ J : Finset (Fin m), IsCentralSubset B b A a J →
        Matrix.intCastVecHom (Fin (l + J.card)) v (truncRhs b a J) ∈
          Matrix.modSubgroup v (truncMatrix B A J) :=
      ((combEquiv_one_iff hv B b A a).mp hsolv)
    have hcent_sol_u : ∀ J : Finset (Fin m), IsCentralSubset B b A a J →
        Matrix.intCastVecHom (Fin (l + J.card)) u (truncRhs b a J) ∈
          Matrix.modSubgroup u (truncMatrix B A J) := by
      intro J hJ
      obtain ⟨c, hc⟩ := huv
      have hc' : v = c * u := hc.trans (mul_comm u c)
      exact mem_modSubgroup_of_mem_mul (p := c) (q := u) (hc' ▸ hcent_sol_v J hJ)
    let A₀ : Matrix (Fin I₀.card) (Fin n) ℤ := Matrix.of fun k ↦ A (subSubsetEmb I₀ k)
    have hrank₀ : intRank B = intRank (stackRows B A₀) := by
      rw [intRank_stackRows_eq_subRank_univ]
      have h1 : intRank B ≤ subRank B A₀ Finset.univ := by
        rw [← subRank_empty_eq_intRank B A₀]
        exact subRank_mono B A₀ (Finset.empty_subset _)
      have h2 : subRank B A₀ Finset.univ = subRank B A (Finset.univ.map (subSubsetEmb I₀)) := by
        obtain ⟨e, hM, _⟩ := truncMatrix_map_strictMono_eq B b A a (subSubsetEmb I₀)
          (subSubsetEmb_strictMono I₀) Finset.univ
        rw [← intRank_truncMatrix_eq_subRank, ← intRank_truncMatrix_eq_subRank]
        exact (intRank_rowReindex hM).symm
      have h3 : subRank B A (Finset.univ.map (subSubsetEmb I₀)) ≤ intRank (stackRows B A) := by
        rw [intRank_stackRows_eq_subRank_univ]
        exact subRank_mono B A (Finset.subset_univ _)
      omega
    have hbeta_eq : ∀ q : ℕ, 0 < q →
        (∀ J : Finset (Fin m), IsCentralSubset B b A a J →
          Matrix.intCastVecHom (Fin (l + J.card)) q (truncRhs b a J) ∈
            Matrix.modSubgroup q (truncMatrix B A J)) →
        betaCoeff B b A a q (intRank (stackRows B A)) =
          betaCoeff B 0 A₀ 0 q (intRank (stackRows B A₀)) := by
      intro q hq hsol_q
      rw [← hrank, ← hrank₀, betaCoeff_def, betaCoeff_def]
      congr 1
      symm
      refine Finset.sum_bij (fun J' _ ↦ J'.map (subSubsetEmb I₀)) ?_ ?_ ?_ ?_
      · intro J' hJ'
        have hJ_sub : J'.map (subSubsetEmb I₀) ⊆ I₀ :=
          (mem_map_subSubsetEmb_iff (I₀ := I₀)).mpr ⟨J', rfl⟩
        have hJc : IsCentralSubset B b A a (J'.map (subSubsetEmb I₀)) := (hcent_iff _).mpr hJ_sub
        have hJr : subRank B A (J'.map (subSubsetEmb I₀)) = intRank B := by
          have h1 := subRank_mono B A (Finset.empty_subset (J'.map (subSubsetEmb I₀)))
          have h2 := subRank_mono B A (Finset.subset_univ (J'.map (subSubsetEmb I₀)))
          rw [subRank_empty_eq_intRank] at h1
          rw [← intRank_stackRows_eq_subRank_univ, ← hrank] at h2
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJc, hJr⟩
      · intro J₁ _ J₂ _ heq
        exact Finset.map_injective (subSubsetEmb I₀) heq
      · intro J hJ
        have hJc := (Finset.mem_filter.mp hJ).2.1
        obtain ⟨J', rfl⟩ := (mem_map_subSubsetEmb_iff (I₀ := I₀)).mp ((hcent_iff J).mp hJc)
        have hJ'r : subRank B A₀ J' = intRank B := by
          have h1 := subRank_mono B A₀ (Finset.empty_subset J')
          have h2 := subRank_mono B A₀ (Finset.subset_univ J')
          rw [subRank_empty_eq_intRank] at h1
          rw [← intRank_stackRows_eq_subRank_univ, ← hrank₀] at h2
          omega
        exact ⟨J', Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCentralSubset_zero B A₀ J', hJ'r⟩,
          rfl⟩
      · intro J' hJ'
        have hJ_sub : J'.map (subSubsetEmb I₀) ⊆ I₀ :=
          (mem_map_subSubsetEmb_iff (I₀ := I₀)).mpr ⟨J', rfl⟩
        have hJc : IsCentralSubset B b A a (J'.map (subSubsetEmb I₀)) := (hcent_iff _).mpr hJ_sub
        rw [Finset.card_map, tildeDJ_zero, tildeDJ_eq_ite_mem_modSubgroup hq,
          ite_eq_left (hsol_q _ hJc)]
        obtain ⟨e, hM, _⟩ := truncMatrix_map_strictMono_eq B b A a (subSubsetEmb I₀)
          (subSubsetEmb_strictMono I₀) J'
        have hdJ : dJFactor q B A₀ J' = dJFactor q B A (J'.map (subSubsetEmb I₀)) := by
          simp only [dJFactor_def]
          rw [Fin.prod_univ_eq_prod_range
              (fun i ↦ q.gcd (invFactor (truncMatrix B A₀ J') i).natAbs),
            Fin.prod_univ_eq_prod_range (fun i ↦
              q.gcd (invFactor (truncMatrix B A (J'.map (subSubsetEmb I₀))) i).natAbs),
            intRank_rowReindex hM]
          exact Finset.prod_congr rfl fun i _ ↦ by rw [invFactor_rowReindex hM i]
        rw [hdJ]
    rw [hbeta_eq u hu hcent_sol_u, hbeta_eq v hv hcent_sol_v]
    exact betaCoeff_mono_of_rank_eq_central hu hv huv B A₀ hrank₀
  · have hzero : ∀ q : ℕ, betaCoeff B b A a q (intRank (stackRows B A)) = 0 := fun q ↦ by
      rw [betaCoeff_def]
      have hempty : (Finset.univ.filter fun J : Finset (Fin m) ↦
          IsCentralSubset B b A a J ∧ subRank B A J = intRank (stackRows B A)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro J _ ⟨hJ, _⟩
        exact hV (hJ.subset (Finset.empty_subset J))
      rw [hempty, Finset.sum_empty, mul_zero]
    rw [hzero u, hzero v]
    exact ⟨le_rfl, le_rfl⟩

private theorem betaCoeff_mono_of_dvd {l m n u v : ℕ} (hu : 0 < u) (hv : 0 < v) (huv : u ∣ v)
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hsolv : CombEquiv B b A a 1 v) (j : ℕ) :
    0 ≤ betaCoeff B b A a u j ∧ betaCoeff B b A a u j ≤ betaCoeff B b A a v j := by
  induction m generalizing l with
  | zero =>
    have hrank : intRank B = intRank (stackRows B A) := by
      rw [intRank_stackRows_eq_subRank_univ, ← subRank_empty_eq_intRank B A]
      exact congrArg (subRank B A) (Subsingleton.elim _ _)
    by_cases hj : j = intRank (stackRows B A)
    · subst hj; exact betaCoeff_mono_of_rank_eq hu hv huv B b A a hrank hsolv
    · have hjnot : j ∉ Finset.Icc (intRank B) (intRank (stackRows B A)) := by
        rw [Finset.mem_Icc]; omega
      rw [betaCoeff_eq_zero_of_not_mem_Icc B b A a u hjnot,
        betaCoeff_eq_zero_of_not_mem_Icc B b A a v hjnot]
      exact ⟨le_rfl, le_rfl⟩
  | succ m ih =>
    by_cases hrank : intRank B = intRank (stackRows B A)
    · by_cases hj : j = intRank (stackRows B A)
      · subst hj; exact betaCoeff_mono_of_rank_eq hu hv huv B b A a hrank hsolv
      · have hjnot : j ∉ Finset.Icc (intRank B) (intRank (stackRows B A)) := by
          rw [Finset.mem_Icc]; omega
        rw [betaCoeff_eq_zero_of_not_mem_Icc B b A a u hjnot,
          betaCoeff_eq_zero_of_not_mem_Icc B b A a v hjnot]
        exact ⟨le_rfl, le_rfl⟩
    · have hle : intRank B ≤ intRank (stackRows B A) := by
        rw [intRank_stackRows_eq_subRank_univ, ← subRank_empty_eq_intRank B A]
        exact subRank_mono B A (Finset.empty_subset _)
      have hlt : intRank B < intRank (stackRows B A) := lt_of_le_of_ne hle hrank
      obtain ⟨i₀, hi₀⟩ := exists_snocRow_rank_succ B A hlt
      have hdel := ih B b (delRowMatrix A i₀) (delRowVec a i₀) (hsolv.delRow i₀)
      have hres := ih (snocRow B (A i₀)) (Fin.snoc (α := fun _ ↦ ℤ) b (a i₀))
        (delRowMatrix A i₀) (delRowVec a i₀) (hsolv.resRow i₀)
      rw [betaCoeff_deletion_restriction B b A a i₀ hi₀ u j,
        betaCoeff_deletion_restriction B b A a i₀ hi₀ v j]
      exact ⟨add_nonneg hdel.1 hres.1, add_le_add hdel.2 hres.2⟩

/-- **Theorem 3.6 (`\label{Main3}`, repaired general form):** for `0 < u, 0 < v`,
if `gcd(u, ρ_C) ∣ gcd(v, ρ_C)` and `CombEquiv B b A a 1 v` (every central subset is solvable
modulo `v`, equivalently modulo `gcd(v, ρ_C)`), then
`0 ≤ betaCoeff B b A a u j ≤ betaCoeff B b A a v j` for all `j : ℕ`. -/
theorem betaCoeff_mono_of_pos {l m n u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hgcd : Nat.gcd u (lcmPeriod B b A a) ∣ Nat.gcd v (lcmPeriod B b A a))
    (hsolv : CombEquiv B b A a 1 v) (j : ℕ) :
    0 ≤ betaCoeff B b A a u j ∧ betaCoeff B b A a u j ≤ betaCoeff B b A a v j := by
  let ρ := lcmPeriod B b A a
  let q₀ := thresholdQ0 B b A a
  have hρ : 0 < ρ := lcmPeriod_pos B b A a
  have hgu : 0 < Nat.gcd u ρ := Nat.gcd_pos_of_pos_right u hρ
  have hgv : 0 < Nat.gcd v ρ := Nat.gcd_pos_of_pos_right v hρ
  obtain ⟨c, hc⟩ := hgcd
  have hcpos : 0 < c := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hc; exact hgv.ne' hc
  let u' := Nat.gcd u ρ + q₀ * ρ
  let v' := c * u'
  have hu'pos : 0 < u' := Nat.add_pos_left hgu _
  have hv'pos : 0 < v' := Nat.mul_pos hcpos hu'pos
  have hgcdu' : Nat.gcd u' ρ = Nat.gcd u ρ := by
    dsimp only [u']; rw [Nat.gcd_add_mul_right_left, Nat.gcd_eq_left (Nat.gcd_dvd_right u ρ)]
  have hgcdv' : Nat.gcd v' ρ = Nat.gcd v ρ := by
    have hmul : v' = Nat.gcd v ρ + c * q₀ * ρ := by
      dsimp only [v', u']
      rw [mul_add, ← mul_assoc, mul_comm c (Nat.gcd u ρ), ← hc, mul_assoc]
    rw [hmul, Nat.gcd_add_mul_right_left, Nat.gcd_eq_left (Nat.gcd_dvd_right v ρ)]
  have hu_equiv : CombEquiv B b A a u u' :=
    combEquiv_of_gcd_lcmPeriod_eq hu hu'pos B b A a hgcdu'.symm
  have hv_equiv : CombEquiv B b A a v v' :=
    combEquiv_of_gcd_lcmPeriod_eq hv hv'pos B b A a hgcdv'.symm
  have hsolv' : CombEquiv B b A a 1 v' := combEquiv_trans hsolv hv_equiv
  have hmono := betaCoeff_mono_of_dvd hu'pos hv'pos ⟨c, (mul_comm u' c).symm⟩ B b A a hsolv' j
  rw [betaCoeff_eq_gcd_lcmPeriod B b A a u j, betaCoeff_eq_gcd_lcmPeriod B b A a v j,
    ← hgcdu', ← hgcdv', ← betaCoeff_eq_gcd_lcmPeriod B b A a u' j,
    ← betaCoeff_eq_gcd_lcmPeriod B b A a v' j]
  exact hmono

/-- **Theorem 3.6 (`\label{Main3}`, threshold form):** for `thresholdQ0 B b A a < u, v`, if
`gcd(u, ρ_C) ∣ gcd(v, ρ_C)` and `CombEquiv B b A a 1 v`, then
`0 ≤ betaCoeff B b A a u j ≤ betaCoeff B b A a v j`. -/
theorem betaCoeff_mono {l m n u v : ℕ}
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hu : thresholdQ0 B b A a < u) (hv : thresholdQ0 B b A a < v)
    (hgcd : Nat.gcd u (lcmPeriod B b A a) ∣ Nat.gcd v (lcmPeriod B b A a))
    (hsolv : CombEquiv B b A a 1 v) (j : ℕ) :
    0 ≤ betaCoeff B b A a u j ∧ betaCoeff B b A a u j ≤ betaCoeff B b A a v j :=
  betaCoeff_mono_of_pos (lt_of_le_of_lt (Nat.zero_le _) hu)
    (lt_of_le_of_lt (Nat.zero_le _) hv) B b A a hgcd hsolv j

/-- **Theorem 3.6 (`\label{Main3}`, central case):** when `b = 0, a = 0`, for all `0 < u, 0 < v`,
if `gcd(u, ρ_C) ∣ gcd(v, ρ_C)`, then `0 ≤ betaCoeff B 0 A 0 u j ≤ betaCoeff B 0 A 0 v j`. -/
theorem betaCoeff_mono_central {l m n u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (B : Matrix (Fin l) (Fin n) ℤ) (A : Matrix (Fin m) (Fin n) ℤ)
    (hgcd : Nat.gcd u (lcmPeriod B 0 A 0) ∣ Nat.gcd v (lcmPeriod B 0 A 0)) (j : ℕ) :
    0 ≤ betaCoeff B 0 A 0 u j ∧ betaCoeff B 0 A 0 u j ≤ betaCoeff B 0 A 0 v j :=
  betaCoeff_mono_of_pos hu hv B 0 A 0 hgcd (combEquiv_zero zero_lt_one hv B A) j

/-- **Theorem 3.7 (`\label{Main4}`, repaired non-central form):** for `0 < u, 0 < v` (in
particular `1 ≤ u, v ≤ ρ_C`), if `gcd(u, ρ_C) ∣ gcd(v, ρ_C)` and
`CombEquiv B b A a 1 (gcd(v, ρ_C))`, then `0 ≤ gammaCoeff B b A a u j ≤ gammaCoeff B b A a v j`. -/
theorem gammaCoeff_mono {l m n u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (B : Matrix (Fin l) (Fin n) ℤ) (b : Fin l → ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (a : Fin m → ℤ)
    (hgcd : Nat.gcd u (lcmPeriod B b A a) ∣ Nat.gcd v (lcmPeriod B b A a))
    (hsolv : CombEquiv B b A a 1 (Nat.gcd v (lcmPeriod B b A a))) (j : ℕ) :
    0 ≤ gammaCoeff B b A a u j ∧ gammaCoeff B b A a u j ≤ gammaCoeff B b A a v j := by
  let ρ := lcmPeriod B b A a
  have hρ : 0 < ρ := lcmPeriod_pos B b A a
  have hgv : 0 < Nat.gcd v ρ := Nat.gcd_pos_of_pos_right v hρ
  have hv_equiv : CombEquiv B b A a (Nat.gcd v ρ) v :=
    combEquiv_of_gcd_lcmPeriod_eq hgv hv B b A a (by
      rw [Nat.gcd_eq_left (Nat.gcd_dvd_right v ρ)])
  have hsolv_v : CombEquiv B b A a 1 v := combEquiv_trans hsolv hv_equiv
  rw [gammaCoeff_eq_betaCoeff, gammaCoeff_eq_betaCoeff]
  exact betaCoeff_mono_of_pos hu hv B b A a hgcd hsolv_v j

/-- **Theorem 3.7 (`\label{Main4}`, central case):** when `b = 0, a = 0`, for all `0 < u, 0 < v`,
if `gcd(u, ρ_C) ∣ gcd(v, ρ_C)`, then `0 ≤ gammaCoeff B 0 A 0 u j ≤ gammaCoeff B 0 A 0 v j`. -/
theorem gammaCoeff_mono_central {l m n u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (B : Matrix (Fin l) (Fin n) ℤ) (A : Matrix (Fin m) (Fin n) ℤ)
    (hgcd : Nat.gcd u (lcmPeriod B 0 A 0) ∣ Nat.gcd v (lcmPeriod B 0 A 0)) (j : ℕ) :
    0 ≤ gammaCoeff B 0 A 0 u j ∧ gammaCoeff B 0 A 0 u j ≤ gammaCoeff B 0 A 0 v j :=
  betaCoeff_mono_central hu hv B A hgcd j

end KeyLemmaAndMainComparison

/-! ### 4. Paper Example (`Manuscript.tex`, lines 804--830) -/

section NonCentralExample

/-- The 1x2 truncation matrix `B = [[2, 0]]` from the paper's Section 3.1 example (line 806). -/
def exampleB : Matrix (Fin 1) (Fin 2) ℤ :=
  Matrix.of fun _ j ↦ if j = 0 then 2 else 0

/-- The right-hand side `b = ![0]` from line 809. -/
def exampleBVec : Fin 1 → ℤ := fun _ ↦ 0

/-- The 1x2 arrangement matrix `A = [[2, 2]]` from line 811. -/
def exampleA : Matrix (Fin 1) (Fin 2) ℤ :=
  Matrix.of fun _ _ ↦ 2

/-- The right-hand side `a = ![3]` from line 813. -/
def exampleAVec : Fin 1 → ℤ := fun _ ↦ 3

private lemma card_truncComplement_example_even (q : ℕ) (hq : 0 < q) (heven : 2 ∣ q) :
    truncComplementCard q exampleB exampleBVec exampleA exampleAVec = 2 * q := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [truncComplementCard_eq_card_filter]
  have hfilt : (Finset.univ.filter fun x : Fin 2 → ZMod q ↦
      Matrix.modMulVec q exampleB x = Matrix.intCastVecHom (Fin 1) q exampleBVec ∧
        ∀ i : Fin 1, ∑ k : Fin 2, (exampleA i k : ZMod q) * x k ≠ (exampleAVec i : ZMod q)) =
      Finset.univ.filter fun x : Fin 2 → ZMod q ↦ (2 : ZMod q) * x 0 = 0 := by
    ext x
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, exampleB, exampleBVec, exampleA,
      exampleAVec, funext_iff, Fin.forall_fin_one, Matrix.modMulVec_apply, Matrix.mulVec,
      dotProduct, Matrix.map_apply, Int.coe_castRingHom, Matrix.intCastVecHom_apply,
      Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte, h10,
      Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero]
    refine and_iff_left fun hzero ↦ ?_
    have h2 : (2 : ZMod q) * (x 0 + x 1) = (3 : ZMod q) := by
      calc (2 : ZMod q) * (x 0 + x 1)
          = (2 : ZMod q) * x 0 + (2 : ZMod q) * x 1 := by ring
        _ = (3 : ZMod q) := by simpa using hzero
    obtain ⟨k, rfl⟩ := heven
    have hdvd_mod : ((2 * k : ℕ) : ℤ) ∣ (2 : ℤ) * ((x 0 + x 1).val : ℤ) - 3 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, h2]
      norm_num
    have h2d : (2 : ℤ) ∣ ((2 * k : ℕ) : ℤ) := ⟨k, by push_cast; ring⟩
    have h3 : (2 : ℤ) ∣ 3 := by
      have hsub := dvd_sub (dvd_mul_right 2 ((x 0 + x 1).val : ℤ)) (h2d.trans hdvd_mod)
      simp at hsub
    omega
  rw [hfilt]
  let e : {x : Fin 2 → ZMod q // (2 : ZMod q) * x 0 = 0} ≃
      {t : ZMod q // (2 : ZMod q) * t = 0} × ZMod q :=
    { toFun := fun x ↦ (⟨x.1 0, x.2⟩, x.1 1)
      invFun := fun p ↦ ⟨![p.1.1, p.2], p.1.2⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun i ↦ by
        fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  have hcard : (Finset.univ.filter fun x : Fin 2 → ZMod q ↦ (2 : ZMod q) * x 0 = 0).card =
      Nat.card {t : ZMod q // (2 : ZMod q) * t = 0} * q := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_prod,
      Nat.card_zmod]
  rw [hcard]
  have hg : Nat.card {t : ZMod q // (2 : ZMod q) * t = 0} = 2 := by
    let φ : ZMod q →+ ZMod q := AddMonoidHom.mulLeft (2 : ZMod q)
    have heq : {t : ZMod q // (2 : ZMod q) * t = 0} ≃ φ.ker :=
      ⟨fun t ↦ ⟨t.1, t.2⟩, fun t ↦ ⟨t.1, t.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr heq]
    obtain ⟨k, rfl⟩ := heven
    have hk : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hq; omega
    have : NeZero k := ⟨hk.ne'⟩
    let ψ : ZMod (2 * k) →+ ZMod k :=
      (ZMod.castHom (dvd_mul_left k 2) (ZMod k)).toAddMonoidHom
    have hψ_surj : Function.Surjective ψ := fun y ↦
      ⟨(y.val : ZMod (2 * k)), by
        change ZMod.castHom (dvd_mul_left k 2) (ZMod k) (y.val : ZMod (2 * k)) = y
        rw [ZMod.castHom_apply, ZMod.cast_natCast (dvd_mul_left k 2), ZMod.natCast_zmod_val]⟩
    have hker_eq : φ.ker = ψ.ker := by
      ext x
      rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
      change (2 : ZMod (2 * k)) * x = 0 ↔
        ZMod.castHom (dvd_mul_left k 2) (ZMod k) x = 0
      rw [← ZMod.natCast_zmod_val x, ZMod.castHom_apply,
        ZMod.cast_natCast (dvd_mul_left k 2), ZMod.natCast_eq_zero_iff,
        ← Nat.cast_ofNat (n := 2) (R := ZMod (2 * k)), ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
        Nat.mul_dvd_mul_iff_left (by omega)]
    have hidx : φ.ker.index = k := by
      rw [AddSubgroup.index_eq_card,
        Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq hker_eq).toEquiv,
        Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv,
        Nat.card_zmod]
    have hlag := φ.ker.index_mul_card
    rw [hidx, Nat.card_zmod] at hlag
    exact Nat.mul_left_cancel hk (hlag.trans (mul_comm 2 k))
  rw [hg]

private lemma card_truncComplement_example_odd (q : ℕ) (hq : 0 < q) (hodd : ¬ 2 ∣ q) :
    truncComplementCard q exampleB exampleBVec exampleA exampleAVec = q - 1 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hcop : Nat.Coprime 2 q := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
  have hunit : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hcop
  rw [truncComplementCard_eq_card_filter]
  have hfilt : (Finset.univ.filter fun x : Fin 2 → ZMod q ↦
      Matrix.modMulVec q exampleB x = Matrix.intCastVecHom (Fin 1) q exampleBVec ∧
        ∀ i : Fin 1, ∑ k : Fin 2, (exampleA i k : ZMod q) * x k ≠ (exampleAVec i : ZMod q)) =
      Finset.univ.filter fun x : Fin 2 → ZMod q ↦
        x 0 = 0 ∧ (2 : ZMod q) * x 1 ≠ (3 : ZMod q) := by
    ext x
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, exampleB, exampleBVec, exampleA,
      exampleAVec, funext_iff, Fin.forall_fin_one, Matrix.modMulVec_apply, Matrix.mulVec,
      dotProduct, Matrix.map_apply, Int.coe_castRingHom, Matrix.intCastVecHom_apply,
      Fin.sum_univ_two, Matrix.of_apply, ↓reduceIte, h10,
      Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero]
    constructor
    · rintro ⟨hx0, hne⟩
      have hx00 : x 0 = 0 := by
        obtain ⟨u, hu⟩ := hunit
        have hmul := congrArg (fun z : ZMod q ↦ (u⁻¹ : (ZMod q)ˣ) • z) hx0
        simpa [← hu, Units.smul_def, smul_eq_mul, ← mul_assoc] using hmul
      refine ⟨hx00, ?_⟩
      simpa [hx00] using hne
    · rintro ⟨hx0, hne⟩
      exact ⟨by simp [hx0], by simpa [hx0] using hne⟩
  rw [hfilt]
  let c₀ : ZMod q := ((hunit.unit⁻¹ : (ZMod q)ˣ) : ZMod q) * (3 : ZMod q)
  have hc₀ : (2 : ZMod q) * c₀ = (3 : ZMod q) := by
    dsimp [c₀]
    calc (2 : ZMod q) * (((hunit.unit⁻¹ : (ZMod q)ˣ) : ZMod q) * 3)
        = (((hunit.unit : (ZMod q)ˣ) : ZMod q) * ((hunit.unit⁻¹ : (ZMod q)ˣ) : ZMod q)) * 3 := by
          rw [IsUnit.unit_spec, mul_assoc]
      _ = 3 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  let e : {x : Fin 2 → ZMod q // x 0 = 0 ∧ (2 : ZMod q) * x 1 ≠ (3 : ZMod q)} ≃
      {t : ZMod q // t ≠ c₀} :=
    { toFun := fun x ↦ ⟨x.1 1, fun h ↦ x.2.2 (by rw [h, hc₀])⟩
      invFun := fun t ↦ ⟨![0, t.1], rfl, fun h ↦ t.2 (by
        have heq : (2 : ZMod q) * t.1 = (2 : ZMod q) * c₀ := h.trans hc₀.symm
        exact hunit.mul_left_cancel heq)⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun i ↦ by
        fin_cases i
        · exact x.2.1.symm
        · rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]
  have hsub : (Finset.univ.filter fun t : ZMod q ↦ t ≠ c₀).card = q - 1 := by
    have heq : Finset.univ.filter (fun t : ZMod q ↦ t ≠ c₀) = Finset.univ.erase c₀ := by
      ext t; simp [Finset.mem_erase]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, ZMod.card]
  rw [← hsub, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ⟨fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
    fun y ↦ ⟨y.1, (Finset.mem_filter.mp y.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Section 3.1 Example (`Manuscript.tex`, lines 804--830):** for `B = [[2, 0]], b = ![0],
A = [[2, 2]], a = ![3]`, we have `lcmPeriod = 2`, `thresholdQ0 = 0`, and for `(3, 6)`,
`gcd(3, 2) ∣ gcd(6, 2)`, yet `betaCoeff` fails monotonicity at `j = 2`
(`beta_2(3) = 1 > 0 = beta_2(6)`) because `¬ CombEquiv 3 6`. -/
theorem nonCentral_example_spec :
    lcmPeriod exampleB exampleBVec exampleA exampleAVec = 2 ∧
      thresholdQ0 exampleB exampleBVec exampleA exampleAVec = 0 ∧
      (Nat.gcd 3 (lcmPeriod exampleB exampleBVec exampleA exampleAVec) ∣
        Nat.gcd 6 (lcmPeriod exampleB exampleBVec exampleA exampleAVec)) ∧
      betaCoeff exampleB exampleBVec exampleA exampleAVec 3 1 = 1 ∧
      betaCoeff exampleB exampleBVec exampleA exampleAVec 6 1 = 2 ∧
      betaCoeff exampleB exampleBVec exampleA exampleAVec 3 2 = 1 ∧
      betaCoeff exampleB exampleBVec exampleA exampleAVec 6 2 = 0 ∧
      ¬ CombEquiv exampleB exampleBVec exampleA exampleAVec 3 6 := by
  classical
  have hrB : intRank exampleB = 1 := by
    rw [intRank_def]
    refine le_antisymm (exampleB.map (Int.cast : ℤ → ℚ)).rank_le_height ?_
    have hdet : ((exampleB.map (Int.cast : ℤ → ℚ)).submatrix
        (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0)).det ≠ 0 := by
      rw [Matrix.det_fin_one]
      simp [exampleB]
    simpa [Matrix.rank_of_det_ne_zero hdet] using
      Matrix.rank_submatrix_le (exampleB.map (Int.cast : ℤ → ℚ))
        (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0)
  have hrStack : intRank (stackRows exampleB exampleA) = 2 := by
    rw [intRank_def]
    refine le_antisymm (Matrix.rank_le_width _) ?_
    have hdet : (((stackRows exampleB exampleA).map (Int.cast : ℤ → ℚ)).submatrix id id).det ≠
        0 := by
      rw [Matrix.det_fin_two]
      have h00 : (stackRows exampleB exampleA 0 0 : ℚ) = 2 := by
        change ((stackRows exampleB exampleA (finSumFinEquiv (Sum.inl 0)) 0 : ℤ) : ℚ) = 2
        rw [stackRows_apply_inl]; simp [exampleB]
      have h01 : (stackRows exampleB exampleA 0 1 : ℚ) = 0 := by
        change ((stackRows exampleB exampleA (finSumFinEquiv (Sum.inl 0)) 1 : ℤ) : ℚ) = 0
        rw [stackRows_apply_inl]; simp [exampleB]
      have h10 : (stackRows exampleB exampleA 1 0 : ℚ) = 2 := by
        change ((stackRows exampleB exampleA (finSumFinEquiv (Sum.inr 0)) 0 : ℤ) : ℚ) = 2
        rw [stackRows_apply_inr]; simp [exampleA]
      have h11 : (stackRows exampleB exampleA 1 1 : ℚ) = 2 := by
        change ((stackRows exampleB exampleA (finSumFinEquiv (Sum.inr 0)) 1 : ℤ) : ℚ) = 2
        rw [stackRows_apply_inr]; simp [exampleA]
      simp only [Matrix.submatrix_apply, id_eq, Matrix.map_apply, Fin.isValue]
      rw [h00, h01, h10, h11]
      norm_num
    have hle := Matrix.rank_submatrix_le
      ((stackRows exampleB exampleA).map (Int.cast : ℤ → ℚ)) id id
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hle
    exact hle
  have hcent_empty : IsCentralSubset exampleB exampleBVec exampleA exampleAVec ∅ := by
    rw [isCentralSubset_iff]
    refine ⟨0, (mem_truncSubspace_iff _ _ _ _ _ _).mpr ⟨by ext i; simp [exampleB, exampleBVec],
      fun j hj ↦ False.elim (Finset.notMem_empty j hj)⟩⟩
  have hcent_univ :
      IsCentralSubset exampleB exampleBVec exampleA exampleAVec ({0} : Finset (Fin 1)) := by
    rw [isCentralSubset_iff]
    refine ⟨fun i ↦ if i = 0 then (0 : ℝ) else (3 / 2 : ℝ),
      (mem_truncSubspace_iff _ _ _ _ _ _).mpr ⟨?_, fun j hj ↦ ?_⟩⟩
    · ext i; simp [exampleB, exampleBVec, Matrix.mulVec, dotProduct]
    · simp only [Finset.mem_singleton] at hj; subst hj
      simp [exampleA, exampleAVec]; norm_num
  have hsub_empty : subRank exampleB exampleA ∅ = 1 := by
    rw [subRank_empty_eq_intRank, hrB]
  have hsub_univ : subRank exampleB exampleA ({0} : Finset (Fin 1)) = 2 := by
    have hu : ({0} : Finset (Fin 1)) = Finset.univ := by ext i; fin_cases i; simp
    rw [hu, ← intRank_stackRows_eq_subRank_univ, hrStack]
  have hJ_cases : ∀ J : Finset (Fin 1), J = ∅ ∨ J = ({0} : Finset (Fin 1)) := fun J ↦ by
    by_cases h0 : (0 : Fin 1) ∈ J
    · right; ext i; fin_cases i; simp [h0]
    · left; ext i; fin_cases i; simp [h0]
  have hinv_empty :
      invFactor (truncMatrix exampleB exampleA ∅) 0 = 2 := by
    let M0 := truncMatrix exampleB exampleA ∅
    have hr0 : intRank M0 = 1 := by
      rw [intRank_truncMatrix_eq_subRank, hsub_empty]
    have hsnf : ((1 : GL (Fin (1 + (∅ : Finset (Fin 1)).card)) ℤ) :
          Matrix (Fin (1 + (∅ : Finset (Fin 1)).card)) (Fin (1 + (∅ : Finset (Fin 1)).card)) ℤ) *
          M0 * ((1 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
        Matrix.rectDiagonal (1 + (∅ : Finset (Fin 1)).card) 2 (fun _ : Fin 1 ↦ (2 : ℤ)) := by
      ext i j
      simp only [Units.val_one, Matrix.one_mul, Matrix.mul_one, M0, truncMatrix_apply,
        Matrix.rectDiagonal_def, Matrix.of_apply, exampleB]
      have hcard0 : (∅ : Finset (Fin 1)).card = 0 := Finset.card_empty
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi
      have hsum : finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (1 + (∅ : Finset (Fin 1)).card)) =
          Sum.inl 0 := by
        apply finSumFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        rfl
      rw [hsum]
      fin_cases j <;> simp
    have huniq := invFactor_eq_of_rect_snf M0 (by simp) (by decide) 1 1 (fun _ ↦ by norm_num)
      (fun _ _ _ ↦ dvd_rfl) hsnf
    exact (huniq.2 ⟨0, by decide⟩).symm
  have hmax_empty :
      maxInvFactor (truncMatrix exampleB exampleA ∅) = 2 := by
    have hr0 : intRank (truncMatrix exampleB exampleA ∅) = 1 := by
      rw [intRank_truncMatrix_eq_subRank, hsub_empty]
    rw [maxInvFactor_def, ite_eq_left (by omega), hr0]
    exact hinv_empty
  have hinv_univ : ∀ j : Fin 2,
      invFactor (truncMatrix exampleB exampleA ({0} : Finset (Fin 1))) j = 2 := by
    let M1 := truncMatrix exampleB exampleA ({0} : Finset (Fin 1))
    have hcard1 : ({0} : Finset (Fin 1)).card = 1 := Finset.card_singleton 0
    let M1' : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of fun i j : Fin 2 ↦
        if i = j then (2 : ℤ) else if i = 1 ∧ j = 0 then 2 else 0
    let e : Fin 2 ≃ Fin (1 + ({0} : Finset (Fin 1)).card) :=
      (Fin.castOrderIso (by omega)).symm.toEquiv
    have hM : ∀ i k, M1 (e i) k = M1' i k := by
      intro i k
      simp only [M1, M1', e, RelIso.coe_fn_toEquiv, truncMatrix_apply, exampleB, exampleA,
        Matrix.of_apply]
      fin_cases i
      · have he0 : finSumFinEquiv.symm (Fin.cast (by omega) (0 : Fin 2) :
            Fin (1 + ({0} : Finset (Fin 1)).card)) = Sum.inl 0 := by
          apply finSumFinEquiv.injective
          rw [Equiv.apply_symm_apply]
          rfl
        change (match (finSumFinEquiv.symm (Fin.cast (by omega) (0 : Fin 2) :
            Fin (1 + ({0} : Finset (Fin 1)).card)) :
            Fin 1 ⊕ Fin ({0} : Finset (Fin 1)).card) with
          | Sum.inl _ => if k = 0 then (2 : ℤ) else 0
          | Sum.inr _ => 2) = _
        rw [he0]
        fin_cases k <;> simp
      · have he1 : finSumFinEquiv.symm (Fin.cast (by omega) (1 : Fin 2) :
            Fin (1 + ({0} : Finset (Fin 1)).card)) = Sum.inr ⟨0, by omega⟩ := by
          apply finSumFinEquiv.injective
          rw [Equiv.apply_symm_apply]
          apply Fin.ext
          simp [finSumFinEquiv]
        change (match (finSumFinEquiv.symm (Fin.cast (by omega) (1 : Fin 2) :
            Fin (1 + ({0} : Finset (Fin 1)).card)) :
            Fin 1 ⊕ Fin ({0} : Finset (Fin 1)).card) with
          | Sum.inl _ => if k = 0 then (2 : ℤ) else 0
          | Sum.inr _ => 2) = _
        rw [he1]
        fin_cases k <;> simp
    let P : GL (Fin 2) ℤ :=
      { val := Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then -1 else 0
        inv := Matrix.of fun i j ↦ if i = j then 1 else if i = 1 ∧ j = 0 then 1 else 0
        val_inv := by
          ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases i <;> fin_cases j <;> simp
        inv_val := by
          ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases i <;> fin_cases j <;> simp }
    have hsnf : (P : Matrix (Fin 2) (Fin 2) ℤ) * M1' *
        ((1 : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
        Matrix.rectDiagonal 2 2 (fun _ : Fin 2 ↦ (2 : ℤ)) := by
      ext i j
      rw [Units.val_one, Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [P, M1', Matrix.rectDiagonal_def]
    have huniq := invFactor_eq_of_rect_snf M1' le_rfl le_rfl P 1 (fun _ ↦ by norm_num)
      (fun _ _ _ ↦ dvd_rfl) hsnf
    intro j
    have hinv_j : invFactor M1' j = 2 := (huniq.2 j).symm
    rwa [invFactor_rowReindex hM j]
  have hmax_univ :
      maxInvFactor (truncMatrix exampleB exampleA ({0} : Finset (Fin 1))) = 2 := by
    have hr1 : intRank (truncMatrix exampleB exampleA ({0} : Finset (Fin 1))) = 2 := by
      rw [intRank_truncMatrix_eq_subRank, hsub_univ]
    simp only [maxInvFactor_def, hr1]
    rw [ite_eq_left (by omega)]
    exact hinv_univ ⟨1, by omega⟩
  have hlcm : lcmPeriod exampleB exampleBVec exampleA exampleAVec = 2 := by
    rw [lcmPeriod_def]
    have hfilt : Finset.univ.filter (IsCentralSubset exampleB exampleBVec exampleA exampleAVec) =
        {∅, ({0} : Finset (Fin 1))} := by
      ext J
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rcases hJ_cases J with rfl | rfl
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hcent_empty⟩
      · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ hcent_univ⟩
    rw [hfilt, Finset.lcm_insert, Finset.lcm_singleton, hmax_empty, hmax_univ]
    norm_num
  have hq0 : thresholdQ0 exampleB exampleBVec exampleA exampleAVec = 0 := by
    rw [thresholdQ0_def]
    have hfilt : (Finset.univ.filter fun J : Finset (Fin 1) ↦
        ¬ IsCentralSubset exampleB exampleBVec exampleA exampleAVec J) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro J _
      rcases hJ_cases J with rfl | rfl <;>
        [exact not_not.mpr hcent_empty; exact not_not.mpr hcent_univ]
    rw [hfilt, Finset.sup_empty]
    rfl
  have hsol_univ_3 :
      (modSolSet 3 (truncMatrix exampleB exampleA ({0} : Finset (Fin 1)))
        (truncRhs exampleBVec exampleAVec ({0} : Finset (Fin 1)))).Nonempty := by
    refine ⟨![0, 0], ?_⟩
    rw [mem_modSolSet_iff]; ext i
    simp only [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Int.coe_castRingHom, Matrix.intCastVecHom_apply, truncMatrix_apply, truncRhs_apply]
    have hcard1 : ({0} : Finset (Fin 1)).card = 1 := Finset.card_singleton 0
    have hi2 : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
    rcases hi2 with hi0 | hi1
    · have h0 : finSumFinEquiv.symm i = Sum.inl 0 := by
        apply finSumFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext; exact hi0
      simp [h0, exampleB, exampleBVec]
    · have h1 : finSumFinEquiv.symm i = Sum.inr ⟨0, by omega⟩ := by
        apply finSumFinEquiv.injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext; simpa [finSumFinEquiv] using hi1
      simp only [h1, exampleA, exampleAVec, Matrix.of_apply, Int.cast_ofNat]
      decide
  have hsol_univ_6 :
      ¬ (modSolSet 6 (truncMatrix exampleB exampleA ({0} : Finset (Fin 1)))
        (truncRhs exampleBVec exampleAVec ({0} : Finset (Fin 1)))).Nonempty := by
    rintro ⟨x, hx⟩
    rw [mem_modSolSet_iff] at hx
    have hcard1 : ({0} : Finset (Fin 1)).card = 1 := Finset.card_singleton 0
    have h1 := congrFun hx ⟨1, by omega⟩
    simp only [Matrix.modMulVec_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Int.coe_castRingHom, Matrix.intCastVecHom_apply, truncMatrix_apply, truncRhs_apply] at h1
    have hsum1 : finSumFinEquiv.symm (⟨1, by omega⟩ : Fin (1 + ({0} : Finset (Fin 1)).card)) =
        Sum.inr ⟨0, by omega⟩ := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext; simp [finSumFinEquiv]
    rw [hsum1, Fin.sum_univ_two] at h1
    simp only [exampleA, exampleAVec, Matrix.of_apply, Int.cast_ofNat] at h1
    have hdvd_mod : ((6 : ℕ) : ℤ) ∣ 2 * ((x 0 + x 1).val : ℤ) - 3 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val]
      have h1' : (2 : ZMod 6) * (x 0 + x 1) = 3 := by
        calc (2 : ZMod 6) * (x 0 + x 1) = 2 * x 0 + 2 * x 1 := by ring
          _ = 3 := h1
      rw [h1']
      norm_num
    have h2d : (2 : ℤ) ∣ ((6 : ℕ) : ℤ) := by decide
    have h3 : (2 : ℤ) ∣ 3 := by
      simpa using dvd_sub (dvd_mul_right 2 ((x 0 + x 1).val : ℤ)) (h2d.trans hdvd_mod)
    omega
  have hnot_comb : ¬ CombEquiv exampleB exampleBVec exampleA exampleAVec 3 6 := by
    intro hcomb
    exact hsol_univ_6 ((hcomb.2.2 {0} hcent_univ).mp hsol_univ_3)
  have hb3_2 : betaCoeff exampleB exampleBVec exampleA exampleAVec 3 2 = 1 := by
    rw [betaCoeff_def, hrB]
    have hfilt : (Finset.univ.filter fun J : Finset (Fin 1) ↦
        IsCentralSubset exampleB exampleBVec exampleA exampleAVec J ∧
          subRank exampleB exampleA J = 2) = {({0} : Finset (Fin 1))} := by
      ext J; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases hJ_cases J with rfl | rfl
      · constructor
        · rintro ⟨_, hr⟩; omega
        · intro h; exact False.elim (Finset.empty_ne_singleton (0 : Fin 1) h)
      · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨hcent_univ, hsub_univ⟩⟩
    rw [hfilt, Finset.sum_singleton, Finset.card_singleton]
    have htilde : tildeDJ 3 exampleB exampleBVec exampleA exampleAVec ({0} : Finset (Fin 1)) =
        dJFactor 3 exampleB exampleA ({0} : Finset (Fin 1)) := by
      rw [tildeDJ_eq_ite_mem_modSubgroup (by decide), ite_eq_left]
      exact (modSolSet_nonempty_iff 3 _ _).mp hsol_univ_3
    have hdJ : dJFactor 3 exampleB exampleA ({0} : Finset (Fin 1)) = 1 := by
      rw [dJFactor_def]
      have hr_u : intRank (truncMatrix exampleB exampleA ({0} : Finset (Fin 1))) = 2 := by
        rw [intRank_truncMatrix_eq_subRank, hsub_univ]
      rw [Fin.prod_univ_eq_prod_range (fun j ↦ (3 : ℕ).gcd
          (invFactor (truncMatrix exampleB exampleA ({0} : Finset (Fin 1))) j).natAbs),
        hr_u, Finset.prod_range_succ, Finset.prod_range_one, hinv_univ ⟨0, by decide⟩,
        hinv_univ ⟨1, by decide⟩]
      decide
    rw [htilde, hdJ]; norm_num
  have hb3_1 : betaCoeff exampleB exampleBVec exampleA exampleAVec 3 1 = 1 := by
    have heven3 : ¬ 2 ∣ 3 := by decide
    have hc3 := card_truncComplement_example_odd 3 (by decide) heven3
    have hc_eq := truncComplementCard_eq_charQuasiPoly_of_gt
      exampleB exampleBVec exampleA exampleAVec
      (by rw [hq0]; decide : thresholdQ0 exampleB exampleBVec exampleA exampleAVec < 3)
    have hc3' : (truncComplementCard 3 exampleB exampleBVec exampleA exampleAVec : ℤ) = 2 := by
      rw [hc3]; decide
    have hsum : charQuasiPoly exampleB exampleBVec exampleA exampleAVec 3 =
        betaCoeff exampleB exampleBVec exampleA exampleAVec 3 1 * 3 -
          betaCoeff exampleB exampleBVec exampleA exampleAVec 3 2 := by
      rw [charQuasiPoly_eq_sum_betaCoeff, hrB, hrStack]
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide)]
      norm_num; ring
    have heq := hc3'.symm.trans (hc_eq.trans hsum)
    rw [hb3_2] at heq
    linarith
  have hb6_2 : betaCoeff exampleB exampleBVec exampleA exampleAVec 6 2 = 0 := by
    rw [betaCoeff_def, hrB]
    have hfilt : (Finset.univ.filter fun J : Finset (Fin 1) ↦
        IsCentralSubset exampleB exampleBVec exampleA exampleAVec J ∧
          subRank exampleB exampleA J = 2) = {({0} : Finset (Fin 1))} := by
      ext J; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases hJ_cases J with rfl | rfl
      · constructor
        · rintro ⟨_, hr⟩; omega
        · intro h; exact False.elim (Finset.empty_ne_singleton (0 : Fin 1) h)
      · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨hcent_univ, hsub_univ⟩⟩
    rw [hfilt, Finset.sum_singleton]
    have htilde :
        tildeDJ 6 exampleB exampleBVec exampleA exampleAVec ({0} : Finset (Fin 1)) = 0 := by
      rw [tildeDJ_eq_ite_mem_modSubgroup (by decide), ite_eq_right]
      intro hmem
      exact hsol_univ_6 ((modSolSet_nonempty_iff 6 _ _).mpr hmem)
    rw [htilde]; simp
  have hb6_1 : betaCoeff exampleB exampleBVec exampleA exampleAVec 6 1 = 2 := by
    have hc6 := card_truncComplement_example_even 6 (by decide) (by decide)
    have hc_eq := truncComplementCard_eq_charQuasiPoly_of_gt
      exampleB exampleBVec exampleA exampleAVec
      (by rw [hq0]; decide : thresholdQ0 exampleB exampleBVec exampleA exampleAVec < 6)
    have hc6' : (truncComplementCard 6 exampleB exampleBVec exampleA exampleAVec : ℤ) = 12 := by
      rw [hc6]; decide
    have hsum : charQuasiPoly exampleB exampleBVec exampleA exampleAVec 6 =
        betaCoeff exampleB exampleBVec exampleA exampleAVec 6 1 * 6 -
          betaCoeff exampleB exampleBVec exampleA exampleAVec 6 2 := by
      rw [charQuasiPoly_eq_sum_betaCoeff, hrB, hrStack]
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide)]
      norm_num; ring
    have heq := hc6'.symm.trans (hc_eq.trans hsum)
    rw [hb6_2] at heq
    linarith
  refine ⟨hlcm, hq0, ?_, hb3_1, hb6_1, hb3_2, hb6_2, hnot_comb⟩
  rw [hlcm]
  decide

end NonCentralExample

end Papers.arxiv_2601_02912
