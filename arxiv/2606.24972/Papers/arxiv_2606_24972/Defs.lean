module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Wang, "Sparse Polynomial-Weighted
   Expansions", arXiv:2606.24972 (v4), https://arxiv.org/abs/2606.24972. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import PaperLib.NumberTheory.RomanoffSumset.Basic
public import PaperLib.NumberTheory.SmoothNumbers.Basic
public import PaperLib.RingTheory.Polynomial.IntValued
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Nth
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Core Definitions for Sparse Polynomial-Weighted Expansions

This module defines the polynomial-weighted fixed-base series $\Phi_{b,p}(S)$, the least positive
integer multiplier $A_p$ clearing denominators of $p \in \mathbb{Q}[X]$, the $b$-power clearing
lemma for `Nat.radicalPart`, Newton (binomial-basis) coefficients on $\mathbb{Q}[X]$, the scaled
carry sequence $R_N$, support gap words and window spans, and the affine polynomial-graph and
top-Newton-coefficient dynamics used in `arXiv:2606.24972v4` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_24972.weightedSeriesTerm`, `Papers.arxiv_2606_24972.weightedSeries`:
  the series $\Phi_{b,p}(S) = \sum_{n \in S} p(n) b^{-n}$.
- `Papers.arxiv_2606_24972.leastIntMultiplier`: the least positive integer $A_p$ such that
  $A_p p \in \mathbb{Z}[X]$.
- `Papers.arxiv_2606_24972.exists_dvd_pow_radicalPart`: divisibility of `Nat.radicalPart b n`
  into a power of $b$ (complementing `Nat.radicalPart` and `Nat.radicalCoprimePart` from
  `PaperLib.NumberTheory.SmoothNumbers.Basic`).
- `Papers.arxiv_2606_24972.binomialPoly`, `Papers.arxiv_2606_24972.newtonCoeff`:
  binomial basis polynomials $\binom{X}{j}$ and Newton coordinates in $\mathbb{Q}[X]$.
- `Papers.arxiv_2606_24972.carrySeq`: the normalized carry tail
  $R_N = Q \sum_{j \ge 1} w(N+j) \mathbf{1}_S(N+j) b^{-j}$.
- `Papers.arxiv_2606_24972.supportEnum`, `Papers.arxiv_2606_24972.supportGap`,
  `Papers.arxiv_2606_24972.windowWord`, `Papers.arxiv_2606_24972.windowSpan`:
  increasing enumeration $a_i$ of $S$, gaps $g_i = a_{i+1} - a_i$, $m$-gap words, and spans $V_k$.
- `Papers.arxiv_2606_24972.graphStep`, `Papers.arxiv_2606_24972.graphWalk`,
  `Papers.arxiv_2606_24972.topState`, `Papers.arxiv_2606_24972.stateStep`,
  `Papers.arxiv_2606_24972.stateWalk`, `Papers.arxiv_2606_24972.IsInteriorState`,
  `Papers.arxiv_2606_24972.IsStrictlyExteriorState`: carry-graph transforms and top-coefficient
  dynamics $\mu \mapsto b^g \mu - 1$.
- `Papers.arxiv_2606_24972.triangularDim`, `Papers.arxiv_2606_24972.lockConst`,
  `Papers.arxiv_2606_24972.extConst`, `Papers.arxiv_2606_24972.contConst`,
  `Papers.arxiv_2606_24972.wordEntropyExp`: dimensional exponents and word-complexity functions.

## Source correspondence

- `EP260_v5.tex`, lines 59–69, 162–183, 234–263, 307–317,
  350–376, 402–407, 493–509 (`arXiv:2606.24972v4`).
-/

public section

namespace Papers.arxiv_2606_24972

open Polynomial

/-! ### Polynomial-weighted fixed-base series -/

/-- Individual $n$-th term $p(n) b^{-n} \mathbf{1}_S(n)$ of the weighted series $\Phi_{b,p}(S)$. -/
noncomputable def weightedSeriesTerm (b : ℕ) (p : ℚ[X]) (S : Set ℕ) (n : ℕ) : ℝ :=
  S.indicator (fun k : ℕ ↦ Rat.cast (p.eval (k : ℚ)) / (b : ℝ) ^ k) n

theorem weightedSeriesTerm_def (b : ℕ) (p : ℚ[X]) (S : Set ℕ) :
    weightedSeriesTerm b p S =
      S.indicator (fun k : ℕ ↦ Rat.cast (p.eval (k : ℚ)) / (b : ℝ) ^ k) := by
  rfl

@[simp]
theorem weightedSeriesTerm_apply (b : ℕ) (p : ℚ[X]) (S : Set ℕ) (n : ℕ) :
    weightedSeriesTerm b p S n =
      S.indicator (fun k : ℕ ↦ Rat.cast (p.eval (k : ℚ)) / (b : ℝ) ^ k) n := by
  rfl

theorem weightedSeriesTerm_of_mem {b : ℕ} {p : ℚ[X]} {S : Set ℕ} {n : ℕ} (hn : n ∈ S) :
    weightedSeriesTerm b p S n = Rat.cast (p.eval (n : ℚ)) / (b : ℝ) ^ n :=
  Set.indicator_of_mem hn _

theorem weightedSeriesTerm_of_notMem {b : ℕ} {p : ℚ[X]} {S : Set ℕ} {n : ℕ} (hn : n ∉ S) :
    weightedSeriesTerm b p S n = 0 :=
  Set.indicator_of_notMem hn _

/-- The polynomial-weighted base-$b$ series $\Phi_{b,p}(S) = \sum_{n \in S} p(n) b^{-n}$. -/
noncomputable def weightedSeries (b : ℕ) (p : ℚ[X]) (S : Set ℕ) : ℝ :=
  ∑' n : ℕ, weightedSeriesTerm b p S n

theorem weightedSeries_def (b : ℕ) (p : ℚ[X]) (S : Set ℕ) :
    weightedSeries b p S = ∑' n : ℕ, weightedSeriesTerm b p S n := by
  rfl

/-- Equivalence between the indicator `tsum` over `ℕ` and the subtype `tsum` over `S`. -/
theorem weightedSeries_eq_tsum_subtype (b : ℕ) (p : ℚ[X]) (S : Set ℕ) :
    weightedSeries b p S = ∑' n : S, Rat.cast (p.eval ((n : ℕ) : ℚ)) / (b : ℝ) ^ (n : ℕ) := by
  symm
  exact tsum_subtype S (fun k : ℕ ↦ Rat.cast (p.eval (k : ℚ)) / (b : ℝ) ^ k)

/-- Absolute summability of $|p(n)| b^{-n}$ for any polynomial $p \in \mathbb{Q}[X]$ and base
$b \ge 2$. -/
theorem summable_abs_eval_div_pow {b : ℕ} (hb : 2 ≤ b) (p : ℚ[X]) :
    Summable (fun n : ℕ ↦ |Rat.cast (p.eval (n : ℚ))| / (b : ℝ) ^ n) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb_inv_lt : ((b : ℝ)⁻¹) < 1 := by
    rw [inv_lt_one_iff₀]
    right
    exact_mod_cast (by omega : 1 < b)
  have hb_inv_nonneg : 0 ≤ (b : ℝ)⁻¹ := inv_nonneg.mpr hb_pos.le
  have hpow : ∀ k : ℕ, Summable (fun n : ℕ ↦ (n : ℝ) ^ k * ((b : ℝ)⁻¹) ^ n) := fun k ↦
    summable_pow_mul_geometric_of_norm_lt_one k (by
      rw [Real.norm_of_nonneg hb_inv_nonneg]
      exact hb_inv_lt)
  have hsum_poly :
      Summable (fun n : ℕ ↦ ∑ i ∈ Finset.range (p.natDegree + 1),
        |Rat.cast (p.coeff i)| * ((n : ℝ) ^ i * ((b : ℝ)⁻¹) ^ n)) :=
    summable_sum fun i _ ↦ (hpow i).mul_left |Rat.cast (p.coeff i)|
  refine Summable.of_nonneg_of_le (fun n ↦ div_nonneg (abs_nonneg _) (pow_nonneg hb_pos.le n))
    (fun n ↦ ?_) hsum_poly
  rw [div_eq_mul_inv, ← inv_pow]
  have heval : Rat.cast (p.eval (n : ℚ)) =
      ∑ i ∈ Finset.range (p.natDegree + 1), Rat.cast (p.coeff i) * (n : ℝ) ^ i := by
    rw [Polynomial.eval_eq_sum_range]
    push_cast
    rfl
  rw [heval]
  calc
    |∑ i ∈ Finset.range (p.natDegree + 1), Rat.cast (p.coeff i) * (n : ℝ) ^ i| * ((b : ℝ)⁻¹) ^ n
      ≤ (∑ i ∈ Finset.range (p.natDegree + 1), |Rat.cast (p.coeff i) * (n : ℝ) ^ i|) *
          ((b : ℝ)⁻¹) ^ n := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (p.natDegree + 1),
          |Rat.cast (p.coeff i)| * ((n : ℝ) ^ i * ((b : ℝ)⁻¹) ^ n) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hn_abs : |(n : ℝ) ^ i| = (n : ℝ) ^ i :=
          abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n) i)
        rw [abs_mul, hn_abs, mul_assoc]

/-- Summability of the terms of $\Phi_{b,p}(S)$ for any $b \ge 2$, $p \in \mathbb{Q}[X]$, and
$S \subseteq \mathbb{N}$. -/
theorem summable_weightedSeriesTerm {b : ℕ} (hb : 2 ≤ b) (p : ℚ[X]) (S : Set ℕ) :
    Summable (weightedSeriesTerm b p S) := by
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  refine Summable.of_norm_bounded (summable_abs_eval_div_pow hb p) fun n ↦ ?_
  by_cases hn : n ∈ S
  · rw [weightedSeriesTerm_of_mem hn, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (pow_nonneg hb0 n)]
  · rw [weightedSeriesTerm_of_notMem hn, norm_zero]
    exact div_nonneg (abs_nonneg _) (pow_nonneg hb0 n)

/-! ### Least integer multiplier $A_p$ and $b$-coprime denominator splitting -/

/-- The least positive integer $A_p$ such that $A_p p \in \mathbb{Z}[X]$, computed as the least
common multiple of the reduced denominators of the coefficients of $p$. -/
def leastIntMultiplier (p : ℚ[X]) : ℕ :=
  p.support.lcm (fun i ↦ (p.coeff i).den)

theorem leastIntMultiplier_def (p : ℚ[X]) :
    leastIntMultiplier p = p.support.lcm (fun i ↦ (p.coeff i).den) := by
  rfl

/-- $A_p$ is strictly positive for every $p \in \mathbb{Q}[X]$. -/
theorem leastIntMultiplier_pos (p : ℚ[X]) : 1 ≤ leastIntMultiplier p := by
  have hne : leastIntMultiplier p ≠ 0 := by
    rw [leastIntMultiplier_def, Finset.lcm_ne_zero_iff]
    intro i _
    exact (p.coeff i).den_nz
  omega

/-- Characterization of integer multiples clearing all denominators of $p \in \mathbb{Q}[X]$. -/
theorem leastIntMultiplier_dvd_iff (p : ℚ[X]) (A : ℕ) :
    leastIntMultiplier p ∣ A ↔
      ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = (A : ℚ) • p := by
  rw [leastIntMultiplier_def, Finset.lcm_dvd_iff]
  constructor
  · intro hA
    refine ⟨∑ i ∈ p.support,
        Polynomial.monomial i (((A / (p.coeff i).den : ℕ) : ℤ) * (p.coeff i).num), ?_⟩
    ext k
    have hmap :
        (∑ i ∈ p.support,
          Polynomial.monomial i (((A / (p.coeff i).den : ℕ) : ℤ) * (p.coeff i).num)).coeff k =
          if k ∈ p.support then ((A / (p.coeff k).den : ℕ) : ℤ) * (p.coeff k).num else 0 := by
      have hl := map_sum (Polynomial.lcoeff ℤ k)
        (fun i ↦ Polynomial.monomial i (((A / (p.coeff i).den : ℕ) : ℤ) * (p.coeff i).num))
        p.support
      simpa only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
        Finset.sum_ite_eq'] using hl
    rw [Polynomial.coeff_map, hmap, eq_intCast, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]
    by_cases hk : k ∈ p.support
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
      have hdvd : (p.coeff k).den ∣ A := hA k hk
      have hmul : ((A / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ) = (A : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hden_ne : ((p.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff k).den_nz
      have hnum : (A : ℚ) * p.coeff k * ((p.coeff k).den : ℚ) =
          (A : ℚ) * ((p.coeff k).num : ℚ) := by
        rw [mul_assoc, ((div_eq_iff hden_ne).mp (Rat.num_div_den (p.coeff k))).symm]
      push_cast
      refine mul_right_cancel₀ hden_ne ?_
      calc
        ((A / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).num : ℚ) * ((p.coeff k).den : ℚ)
          = (((A / (p.coeff k).den : ℕ) : ℚ) * ((p.coeff k).den : ℚ)) *
              ((p.coeff k).num : ℚ) := by ring
        _ = (A : ℚ) * ((p.coeff k).num : ℚ) := by rw [hmul]
        _ = (A : ℚ) * p.coeff k * ((p.coeff k).den : ℚ) := hnum.symm
    · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
      rw [Polynomial.mem_support_iff, not_not] at hk
      simp [hk]
  · rintro ⟨q, hq⟩ i _
    have hcoeff := congr_arg (fun r : ℚ[X] ↦ r.coeff i) hq
    simp only [Polynomial.coeff_map, eq_intCast, Polynomial.smul_eq_C_mul,
      Polynomial.coeff_C_mul] at hcoeff
    have hden_ne : ((p.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff i).den_nz
    have hnum : p.coeff i * ((p.coeff i).den : ℚ) = ((p.coeff i).num : ℚ) :=
      ((div_eq_iff hden_ne).mp (Rat.num_div_den (p.coeff i))).symm
    have hrat : ((q.coeff i : ℤ) : ℚ) * ((p.coeff i).den : ℚ) =
        (A : ℚ) * ((p.coeff i).num : ℚ) := by
      calc
        ((q.coeff i : ℤ) : ℚ) * ((p.coeff i).den : ℚ)
          = (A : ℚ) * p.coeff i * ((p.coeff i).den : ℚ) := by rw [hcoeff]
        _ = (A : ℚ) * (p.coeff i * ((p.coeff i).den : ℚ)) := by ring
        _ = (A : ℚ) * ((p.coeff i).num : ℚ) := by rw [hnum]
    have hint : (q.coeff i) * ((p.coeff i).den : ℤ) = (A : ℤ) * (p.coeff i).num := by
      exact_mod_cast hrat
    have hdvdZ : ((p.coeff i).den : ℤ) ∣ (A : ℤ) * (p.coeff i).num :=
      ⟨q.coeff i, by linarith⟩
    have hcopZ : IsCoprime ((p.coeff i).den : ℤ) (p.coeff i).num :=
      Int.isCoprime_iff_nat_coprime.mpr
        (by simpa [Int.natAbs_natCast] using (p.coeff i).reduced.symm)
    exact Int.ofNat_dvd.mp (hcopZ.dvd_of_dvd_mul_right hdvdZ)

/-- Existence of the integer polynomial $A_p p \in \mathbb{Z}[X]$. -/
theorem exists_intPoly_eq_leastIntMultiplier_smul (p : ℚ[X]) :
    ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = (leastIntMultiplier p : ℚ) • p :=
  (leastIntMultiplier_dvd_iff p (leastIntMultiplier p)).mp dvd_rfl

/-- Minimality of $A_p$ among all positive integers $A$ with $A p \in \mathbb{Z}[X]$. -/
theorem leastIntMultiplier_le_of_pos {p : ℚ[X]} {A : ℕ} (hA : 1 ≤ A)
    (hq : ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = (A : ℚ) • p) :
    leastIntMultiplier p ≤ A :=
  Nat.le_of_dvd hA ((leastIntMultiplier_dvd_iff p A).mpr hq)

/-- `Nat.radicalPart b n` divides a sufficiently high power of $b$. -/
theorem exists_dvd_pow_radicalPart (b n : ℕ) :
    ∃ N : ℕ, Nat.radicalPart b n ∣ b ^ N := by
  refine ⟨∑ p ∈ n.primeFactors with p ∣ b, n.factorization p, ?_⟩
  rw [Nat.radicalPart_def, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_
  exact pow_dvd_pow_of_dvd (Finset.mem_filter.mp hp).2 _

/-! ### Binomial basis polynomials and Newton coefficients -/

section BinomialBasis

attribute [local instance] TauCeti.moduleNNRat
attribute [local instance] BinomialRing.toHasUniqueDiv

/-- The $j$-th binomial basis polynomial $\binom{X}{j} \in \mathbb{Q}[X]$ from
`TauCeti.binomialPolynomialBasis ℚ`. -/
noncomputable def binomialPoly (j : ℕ) : ℚ[X] :=
  TauCeti.binomialPolynomialBasis ℚ j

theorem binomialPoly_def (j : ℕ) :
    binomialPoly j = TauCeti.binomialPolynomialBasis ℚ j := by
  rfl

/-- Degree of $\binom{X}{j}$ is $j$. -/
@[simp]
theorem natDegree_binomialPoly (j : ℕ) : (binomialPoly j).natDegree = j := by
  rw [binomialPoly_def, TauCeti.binomialPolynomialBasis_apply]
  exact TauCeti.natDegree_ringChoose_X (K := ℚ) j

/-- Leading coefficient of $\binom{X}{j}$ is $(j!)^{-1}$. -/
theorem leadingCoeff_binomialPoly (j : ℕ) :
    (binomialPoly j).leadingCoeff = (j.factorial : ℚ)⁻¹ := by
  rw [binomialPoly_def, TauCeti.binomialPolynomialBasis_apply]
  simp [TauCeti.leadingCoeff_ringChoose_X]

/-- Degree-$j$ monomial coefficient of $\binom{X}{j}$ is $(j!)^{-1}$. -/
theorem coeff_binomialPoly_self (j : ℕ) :
    (binomialPoly j).coeff j = (j.factorial : ℚ)⁻¹ := by
  have h := leadingCoeff_binomialPoly j
  rwa [Polynomial.leadingCoeff, natDegree_binomialPoly] at h

/-- Evaluation of $\binom{X}{j}$ at any integer $z \in \mathbb{Z}$ equals `Ring.choose z j`. -/
@[simp]
theorem eval_intCast_binomialPoly (j : ℕ) (z : ℤ) :
    (binomialPoly j).eval (z : ℚ) = ((Ring.choose z j : ℤ) : ℚ) := by
  rw [binomialPoly_def, TauCeti.binomialPolynomialBasis_apply]
  exact Polynomial.eval_intCast_ringChoose_X ℚ j z

/-- Evaluation of $\binom{X}{j}$ at any natural number $n \in \mathbb{N}$ equals `n.choose j`. -/
@[simp]
theorem eval_natCast_binomialPoly (j n : ℕ) :
    (binomialPoly j).eval (n : ℚ) = (n.choose j : ℚ) := by
  have h := eval_intCast_binomialPoly j (n : ℤ)
  simpa [TauCeti.Ring.choose_intCast, Ring.choose_natCast] using h

/-- Every $\binom{X}{j}$ is integer-valued on $\mathbb{Z}$. -/
theorem binomialPoly_mem_intValuedInt (j : ℕ) :
    binomialPoly j ∈ Polynomial.intValuedInt := by
  rw [binomialPoly_def, TauCeti.binomialPolynomialBasis_apply]
  exact Polynomial.ringChoose_X_mem_intValued_int ℚ j

/-- Multiplication by $j!$ relates $\binom{X}{j}$ to the descending Pochhammer polynomial
$X(X-1)\cdots(X-j+1)$. -/
theorem factorial_smul_binomialPoly_eq_descPochhammer (j : ℕ) :
    (j.factorial : ℚ) • binomialPoly j = descPochhammer ℚ j := by
  rw [binomialPoly_def, TauCeti.binomialPolynomialBasis_apply]
  exact TauCeti.factorial_smul_ringChoose_X_eq_descPochhammer (K := ℚ) j

/-- The $j$-th Newton coefficient $\vartheta_j$ of $P \in \mathbb{Q}[X]$ in the binomial basis
$\binom{X}{j}$. -/
noncomputable def newtonCoeff (P : ℚ[X]) (j : ℕ) : ℚ :=
  (TauCeti.binomialPolynomialBasis ℚ).repr P j

theorem newtonCoeff_def (P : ℚ[X]) (j : ℕ) :
    newtonCoeff P j = (TauCeti.binomialPolynomialBasis ℚ).repr P j := by
  rfl

@[simp]
theorem newtonCoeff_zero (j : ℕ) : newtonCoeff 0 j = 0 := by
  simp [newtonCoeff_def]

@[simp]
theorem newtonCoeff_add (P Q : ℚ[X]) (j : ℕ) :
    newtonCoeff (P + Q) j = newtonCoeff P j + newtonCoeff Q j := by
  simp [newtonCoeff_def]

@[simp]
theorem newtonCoeff_sub (P Q : ℚ[X]) (j : ℕ) :
    newtonCoeff (P - Q) j = newtonCoeff P j - newtonCoeff Q j := by
  simp [newtonCoeff_def]

@[simp]
theorem newtonCoeff_smul (c : ℚ) (P : ℚ[X]) (j : ℕ) :
    newtonCoeff (c • P) j = c * newtonCoeff P j := by
  simp [newtonCoeff_def]

@[simp]
theorem newtonCoeff_binomialPoly (i j : ℕ) :
    newtonCoeff (binomialPoly i) j = if i = j then 1 else 0 := by
  rw [newtonCoeff_def, binomialPoly_def, Module.Basis.repr_self, Finsupp.single_apply]

/-- Newton coefficients vanish above `natDegree`. -/
theorem newtonCoeff_eq_zero_of_natDegree_lt {P : ℚ[X]} {j : ℕ} (hj : P.natDegree < j) :
    newtonCoeff P j = 0 := by
  rw [newtonCoeff_def, Polynomial.binomialPolynomialBasis_repr_apply]
  exact Polynomial.eval_zero_iterate_stepFwdDiff_one_eq_zero_of_natDegree_lt (K := ℚ) hj

/-- Binomial-basis expansion $P = \sum_{j=0}^d \vartheta_j \binom{X}{j}$ for $\deg P \le d$. -/
theorem eq_sum_newtonCoeff_binomialPoly {P : ℚ[X]} {d : ℕ} (hP : P.natDegree ≤ d) :
    P = ∑ j ∈ Finset.range (d + 1), C (newtonCoeff P j) * binomialPoly j := by
  have h1 := Polynomial.eq_sum_range_natDegree_ringChoose_X ℚ P
  have hsub : Finset.range (P.natDegree + 1) ⊆ Finset.range (d + 1) :=
    Finset.range_mono (by omega)
  have h2 :
      ∑ j ∈ Finset.range (P.natDegree + 1), C (newtonCoeff P j) * binomialPoly j =
      ∑ j ∈ Finset.range (d + 1), C (newtonCoeff P j) * binomialPoly j := by
    refine Finset.sum_subset hsub fun j _ hj_not ↦ ?_
    have hlt : P.natDegree < j := by
      simp only [Finset.mem_range, not_lt] at hj_not
      omega
    rw [newtonCoeff_eq_zero_of_natDegree_lt hlt, map_zero, zero_mul]
  rw [← h2]
  conv_lhs => rw [h1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [newtonCoeff_def, Polynomial.binomialPolynomialBasis_repr_apply, binomialPoly_def,
    TauCeti.binomialPolynomialBasis_apply, Algebra.smul_def, Polynomial.algebraMap_eq]

/-- Top Newton coefficient $\vartheta_d$ equals $d!$ times the degree-$d$ monomial coefficient when
`P.natDegree ≤ d`. -/
theorem newtonCoeff_top_eq_factorial_mul_coeff {P : ℚ[X]} {d : ℕ} (hP : P.natDegree ≤ d) :
    newtonCoeff P d = (d.factorial : ℚ) * P.coeff d := by
  have hexp := eq_sum_newtonCoeff_binomialPoly hP
  have hcoeff : P.coeff d =
      ∑ j ∈ Finset.range (d + 1), (C (newtonCoeff P j) * binomialPoly j).coeff d := by
    simpa using congr_arg (Polynomial.lcoeff ℚ d) hexp
  rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self] at hcoeff
  have hrest : ∑ j ∈ Finset.range d,
      (C (newtonCoeff P j) * binomialPoly j).coeff d = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Polynomial.coeff_C_mul]
    have hdeg : (binomialPoly j).natDegree < d := (natDegree_binomialPoly j).trans_lt hj
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
  rw [hrest, add_zero, Polynomial.coeff_C_mul, coeff_binomialPoly_self] at hcoeff
  have hfac_ne : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  calc
    newtonCoeff P d = newtonCoeff P d * ((d.factorial : ℚ)⁻¹ * (d.factorial : ℚ)) := by
      rw [inv_mul_cancel₀ hfac_ne, mul_one]
    _ = (newtonCoeff P d * (d.factorial : ℚ)⁻¹) * (d.factorial : ℚ) := by ring
    _ = P.coeff d * (d.factorial : ℚ) := by rw [← hcoeff]
    _ = (d.factorial : ℚ) * P.coeff d := by ring

/-- Shifting $P(X)$ to $P(X - g)$ preserves the degree-$d$ Newton coefficient when
$\deg P \le d$. -/
theorem newtonCoeff_comp_X_sub_C_top {P : ℚ[X]} {d : ℕ} (hP : P.natDegree ≤ d) (g : ℚ) :
    newtonCoeff (P.comp (X - C g)) d = newtonCoeff P d := by
  have hlin_deg : (X - C g : ℚ[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C g
  have hcomp_deg : (P.comp (X - C g)).natDegree ≤ d := by
    calc
      (P.comp (X - C g)).natDegree ≤ P.natDegree * (X - C g).natDegree :=
        Polynomial.natDegree_comp_le
      _ = P.natDegree := by rw [hlin_deg, mul_one]
      _ ≤ d := hP
  rw [newtonCoeff_top_eq_factorial_mul_coeff hcomp_deg,
    newtonCoeff_top_eq_factorial_mul_coeff hP]
  congr 1
  by_cases hd0 : d = 0
  · subst hd0
    rw [Polynomial.eq_C_of_natDegree_le_zero hP]
    simp
  · let Q : ℚ[X] := P - C (P.coeff d) * X ^ d
    have hQ_lt : Q.natDegree < d := by
      by_cases hQ0 : Q = 0
      · rw [hQ0, Polynomial.natDegree_zero]
        exact Nat.pos_of_ne_zero hd0
      · refine (Polynomial.natDegree_lt_iff_degree_lt hQ0).mpr ?_
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rcases eq_or_lt_of_le hm with rfl | hgt
        · simp
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hgt)]
          simp [ne_of_gt hgt]
    have hQcomp_lt : (Q.comp (X - C g)).natDegree < d := by
      calc
        (Q.comp (X - C g)).natDegree ≤ Q.natDegree * (X - C g).natDegree :=
          Polynomial.natDegree_comp_le
        _ = Q.natDegree := by rw [hlin_deg, mul_one]
        _ < d := hQ_lt
    have hQcoeff : (Q.comp (X - C g)).coeff d = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hQcomp_lt
    have hP_eq : P = Q + C (P.coeff d) * X ^ d := by simp [Q]
    have hmonic : ((X - C g : ℚ[X]) ^ d).Monic := (Polynomial.monic_X_sub_C g).pow d
    have hdeg_pow : ((X - C g : ℚ[X]) ^ d).natDegree = d := by
      rw [Polynomial.natDegree_pow' (by simp [Polynomial.leadingCoeff_X_sub_C]), hlin_deg, mul_one]
    have hcoeff_one : ((X - C g : ℚ[X]) ^ d).coeff d = 1 := by
      have hm := hmonic.leadingCoeff
      rwa [Polynomial.leadingCoeff, hdeg_pow] at hm
    calc
      (P.comp (X - C g)).coeff d
        = ((Q + C (P.coeff d) * X ^ d).comp (X - C g)).coeff d := by rw [← hP_eq]
      _ = (Q.comp (X - C g)).coeff d + (C (P.coeff d) * (X - C g) ^ d).coeff d := by
          simp [Polynomial.add_comp]
      _ = P.coeff d := by rw [hQcoeff, zero_add, Polynomial.coeff_C_mul, hcoeff_one, mul_one]

/-- Characterization of integer-valued polynomials of degree at most $d$ via integrality of their
Newton coefficients. -/
theorem mem_intValuedInt_iff_newtonCoeff {P : ℚ[X]} {d : ℕ} (hP : P.natDegree ≤ d) :
    P ∈ Polynomial.intValuedInt ↔ ∀ j ≤ d, ∃ c : ℤ, (c : ℚ) = newtonCoeff P j := by
  constructor
  · intro hmem j _
    let f : Polynomial.intValued ℤ ℚ := ⟨P, hmem⟩
    refine ⟨(Polynomial.intValuedIntBasis ℚ).repr f j, ?_⟩
    rw [Polynomial.intCast_intValuedIntBasis_repr_apply, newtonCoeff_def,
      Polynomial.binomialPolynomialBasis_repr_apply]
  · intro hint
    rw [eq_sum_newtonCoeff_binomialPoly hP]
    refine Subalgebra.sum_mem _ fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases hint j hjd with ⟨c, hc⟩
    rw [← hc]
    exact Subalgebra.mul_mem _ (Polynomial.C_algebraMap_mem_intValued c)
      (binomialPoly_mem_intValuedInt j)

end BinomialBasis

/-! ### Carry sequence, support enumeration, gap words, and graph/state dynamics -/

/-- Scaled carry sequence $R_N = Q \sum_{j \ge 1} w(N+j) \mathbf{1}_S(N+j) b^{-j}$. -/
noncomputable def carrySeq (b Q : ℕ) (w : ℚ[X]) (S : Set ℕ) (N : ℕ) : ℝ :=
  (Q : ℝ) * ∑' j : ℕ,
    S.indicator (fun k : ℕ ↦ Rat.cast (w.eval (k : ℚ))) (N + (j + 1)) / (b : ℝ) ^ (j + 1)

theorem carrySeq_def (b Q : ℕ) (w : ℚ[X]) (S : Set ℕ) (N : ℕ) :
    carrySeq b Q w S N =
      (Q : ℝ) * ∑' j : ℕ,
        S.indicator (fun k : ℕ ↦ Rat.cast (w.eval (k : ℚ))) (N + (j + 1)) /
          (b : ℝ) ^ (j + 1) := by
  rfl

/-- Increasing 0-based enumeration $a_i$ of an infinite support $S \subseteq \mathbb{N}$. -/
noncomputable def supportEnum (S : Set ℕ) (i : ℕ) : ℕ :=
  Nat.nth (· ∈ S) i

theorem supportEnum_def (S : Set ℕ) (i : ℕ) :
    supportEnum S i = Nat.nth (· ∈ S) i := by
  rfl

/-- Consecutive support gap $g_i = a_{i+1} - a_i$. -/
noncomputable def supportGap (S : Set ℕ) (i : ℕ) : ℕ :=
  supportEnum S (i + 1) - supportEnum S i

theorem supportGap_def (S : Set ℕ) (i : ℕ) :
    supportGap S i = supportEnum S (i + 1) - supportEnum S i := by
  rfl

/-- Total span $\sum_{g \in \mathrm{gs}} g$ of a gap word. -/
def wordSpan (gs : List ℕ) : ℕ :=
  gs.sum

theorem wordSpan_def (gs : List ℕ) : wordSpan gs = gs.sum := by
  rfl

@[simp]
theorem wordSpan_nil : wordSpan [] = 0 := by
  rfl

@[simp]
theorem wordSpan_cons (g : ℕ) (gs : List ℕ) : wordSpan (g :: gs) = g + wordSpan gs := by
  exact List.sum_cons

@[simp]
theorem wordSpan_append (gs₁ gs₂ : List ℕ) :
    wordSpan (gs₁ ++ gs₂) = wordSpan gs₁ + wordSpan gs₂ := by
  exact List.sum_append

/-- The forward $m$-gap word $\mathbf{g}_k = (g_k, \ldots, g_{k+m-1})$ starting at $a_k$. -/
noncomputable def windowWord (S : Set ℕ) (k m : ℕ) : List ℕ :=
  (List.range m).map (fun r ↦ supportGap S (k + r))

theorem windowWord_def (S : Set ℕ) (k m : ℕ) :
    windowWord S k m = (List.range m).map (fun r ↦ supportGap S (k + r)) := by
  rfl

@[simp]
theorem length_windowWord (S : Set ℕ) (k m : ℕ) :
    (windowWord S k m).length = m := by
  simp [windowWord_def]

/-- Total span $V_k = a_{k+m} - a_k$ of the $m$-gap window starting at $a_k$. -/
noncomputable def windowSpan (S : Set ℕ) (k m : ℕ) : ℕ :=
  supportEnum S (k + m) - supportEnum S k

theorem windowSpan_def (S : Set ℕ) (k m : ℕ) :
    windowSpan S k m = supportEnum S (k + m) - supportEnum S k := by
  rfl

/-- Single-gap carry-graph transform $P^{(g)}(y) = b^g P(y - g) - Q w(y)$. -/
noncomputable def graphStep (b Q : ℕ) (w P : ℚ[X]) (g : ℕ) : ℚ[X] :=
  ((b : ℚ) ^ g) • P.comp (X - C (g : ℚ)) - (Q : ℚ) • w

theorem graphStep_def (b Q : ℕ) (w P : ℚ[X]) (g : ℕ) :
    graphStep b Q w P g = ((b : ℚ) ^ g) • P.comp (X - C (g : ℚ)) - (Q : ℚ) • w := by
  rfl

@[simp]
theorem eval_graphStep (b Q : ℕ) (w P : ℚ[X]) (g : ℕ) (y : ℚ) :
    (graphStep b Q w P g).eval y = (b : ℚ) ^ g * P.eval (y - (g : ℚ)) - (Q : ℚ) * w.eval y := by
  simp [graphStep_def]

/-- Iterated carry-graph transform along a gap word `gs`. -/
noncomputable def graphWalk (b Q : ℕ) (w P : ℚ[X]) (gs : List ℕ) : ℚ[X] :=
  gs.foldl (graphStep b Q w) P

theorem graphWalk_def (b Q : ℕ) (w P : ℚ[X]) (gs : List ℕ) :
    graphWalk b Q w P gs = gs.foldl (graphStep b Q w) P := by
  rfl

@[simp]
theorem graphWalk_nil (b Q : ℕ) (w P : ℚ[X]) : graphWalk b Q w P [] = P := by
  rfl

@[simp]
theorem graphWalk_cons (b Q : ℕ) (w P : ℚ[X]) (g : ℕ) (gs : List ℕ) :
    graphWalk b Q w P (g :: gs) = graphWalk b Q w (graphStep b Q w P g) gs := by
  rfl

@[simp]
theorem graphWalk_append (b Q : ℕ) (w P : ℚ[X]) (gs₁ gs₂ : List ℕ) :
    graphWalk b Q w P (gs₁ ++ gs₂) = graphWalk b Q w (graphWalk b Q w P gs₁) gs₂ := by
  exact List.foldl_append

/-- Normalized top Newton state $\mu = \vartheta_d / A$ of a polynomial graph $P$, where
$A = Q \omega_d$. -/
noncomputable def topState (A : ℤ) (d : ℕ) (P : ℚ[X]) : ℚ :=
  newtonCoeff P d / (A : ℚ)

theorem topState_def (A : ℤ) (d : ℕ) (P : ℚ[X]) :
    topState A d P = newtonCoeff P d / (A : ℚ) := by
  rfl

/-- Single-gap affine map $\mu \mapsto b^g \mu - 1$ on the normalized top Newton state. -/
def stateStep (b : ℕ) (μ : ℚ) (g : ℕ) : ℚ :=
  (b : ℚ) ^ g * μ - 1

theorem stateStep_def (b : ℕ) (μ : ℚ) (g : ℕ) :
    stateStep b μ g = (b : ℚ) ^ g * μ - 1 := by
  rfl

/-- Iterated affine map along a gap word `gs`. -/
def stateWalk (b : ℕ) (μ : ℚ) (gs : List ℕ) : ℚ :=
  gs.foldl (stateStep b) μ

theorem stateWalk_def (b : ℕ) (μ : ℚ) (gs : List ℕ) :
    stateWalk b μ gs = gs.foldl (stateStep b) μ := by
  rfl

@[simp]
theorem stateWalk_nil (b : ℕ) (μ : ℚ) : stateWalk b μ [] = μ := by
  rfl

@[simp]
theorem stateWalk_cons (b : ℕ) (μ : ℚ) (g : ℕ) (gs : List ℕ) :
    stateWalk b μ (g :: gs) = stateWalk b (stateStep b μ g) gs := by
  rfl

@[simp]
theorem stateWalk_append (b : ℕ) (μ : ℚ) (gs₁ gs₂ : List ℕ) :
    stateWalk b μ (gs₁ ++ gs₂) = stateWalk b (stateWalk b μ gs₁) gs₂ := by
  exact List.foldl_append

/-- Interior top-coefficient state: $0 < (b - 1) \mu < 1$. -/
def IsInteriorState (b : ℕ) (μ : ℚ) : Prop :=
  0 < ((b - 1 : ℕ) : ℚ) * μ ∧ ((b - 1 : ℕ) : ℚ) * μ < 1

@[simp]
theorem isInteriorState_iff (b : ℕ) (μ : ℚ) :
    IsInteriorState b μ ↔ 0 < ((b - 1 : ℕ) : ℚ) * μ ∧ ((b - 1 : ℕ) : ℚ) * μ < 1 := by
  rfl

/-- Strictly exterior top-coefficient state: $\mu < 0$ or $(b - 1) \mu > 1$. -/
def IsStrictlyExteriorState (b : ℕ) (μ : ℚ) : Prop :=
  μ < 0 ∨ 1 < ((b - 1 : ℕ) : ℚ) * μ

@[simp]
theorem isStrictlyExteriorState_iff (b : ℕ) (μ : ℚ) :
    IsStrictlyExteriorState b μ ↔ μ < 0 ∨ 1 < ((b - 1 : ℕ) : ℚ) * μ := by
  rfl

/-! ### Dimensional constants and word-complexity exponent -/

/-- Triangular Vandermonde exponent $s = d(d+1)/2$. -/
def triangularDim (d : ℕ) : ℕ :=
  d * (d + 1) / 2

theorem triangularDim_def (d : ℕ) : triangularDim d = d * (d + 1) / 2 := by
  rfl

/-- Prefix-locking span multiplier $\Lambda_{\mathrm{lock}} = d + s + 2$. -/
noncomputable def lockConst (d : ℕ) : ℝ :=
  (d + triangularDim d + 2 : ℝ)

theorem lockConst_def (d : ℕ) : lockConst d = (d + triangularDim d + 2 : ℝ) := by
  rfl

/-- Exterior continuation span multiplier $\Lambda_{\mathrm{ext}} = d + s + 2$. -/
noncomputable def extConst (d : ℕ) : ℝ :=
  (d + triangularDim d + 2 : ℝ)

theorem extConst_def (d : ℕ) : extConst d = (d + triangularDim d + 2 : ℝ) := by
  rfl

/-- Interior coalescence continuation multiplier $\Lambda_{\mathrm{cont}} = 2s + 3d/2 + 2$. -/
noncomputable def contConst (d : ℕ) : ℝ :=
  2 * (triangularDim d : ℝ) + 3 * (d : ℝ) / 2 + 2

theorem contConst_def (d : ℕ) :
    contConst d = 2 * (triangularDim d : ℝ) + 3 * (d : ℝ) / 2 + 2 := by
  rfl

/-- Word-complexity exponent
$\omega_{C_1}(\rho) = \frac{\rho}{\log b} \log \frac{e(C_1 + 1)}{\rho}$. -/
noncomputable def wordEntropyExp (b : ℕ) (C₁ ρ : ℝ) : ℝ :=
  (ρ / Real.log (b : ℝ)) * Real.log (Real.exp 1 * (C₁ + 1) / ρ)

theorem wordEntropyExp_def (b : ℕ) (C₁ ρ : ℝ) :
    wordEntropyExp b C₁ ρ = (ρ / Real.log (b : ℝ)) * Real.log (Real.exp 1 * (C₁ + 1) / ρ) := by
  rfl

end Papers.arxiv_2606_24972
