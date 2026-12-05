module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iana Vranesko, "A counterexample to the
   Gowers $U^k$ uncertainty conjecture for $k\ge 6$", arXiv:2609.06531v1,
   https://arxiv.org/abs/2609.06531v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.GowersUncertainty.Uncertainty

/-!
# Counterexample to the Gowers $U^k$ Uncertainty Conjecture on $\mathbb{Z}_3$

This module formalizes Sections 1 and 2 of Iana Vranesko, *A counterexample to the Gowers $U^k$
uncertainty conjecture for $k \ge 6$* (`arXiv:2609.06531v1`), under standard Lean axioms.

For a nonzero signal $f : \mathbb{Z}_N^d \to \mathbb{C}$ with support $E = \mathrm{supp}(f)$
and unitary discrete Fourier support $\Sigma = \mathrm{supp}(\widehat{f})$, the higher-order Gowers
$U^k$ uncertainty conjecture asserts that
$$1 \le |E| \cdot \|1_\Sigma\|_{U^k}^{2^k / (k + 1)}$$
holds for every $k \ge 2$. We formalize the paper-carrier Gowers $U^k$ norm and combinatorial cube
identities on $\mathbb{Z}_N^d$, construct the two-point difference signal
$f = \delta_0 - \delta_1$ on $\mathbb{Z}_N$ and $\mathbb{Z}_N^1$, prove the subset-sum cube-count
formulas for $T_k(A)$ and $T_k(\mathbb{Z}_N^d \setminus \{0\})$, establish the exact evaluation
$T_k(\{1, 2\}) = 2(k + 1)$ on $\mathbb{Z}_3$ by splitting over the number of nonzero coordinates of
$h \in \mathbb{Z}_3^k$, and prove the main counterexample theorem on $\mathbb{Z}_3$:
$$|E| \cdot \|1_\Sigma\|_{U^k}^{2^k / (k + 1)} = \frac{2}{3}\bigl(2(k + 1)\bigr)^{1 / (k + 1)},$$
which is strictly less than $1$ if and only if $k \ge 6$, strictly decreases for $k \ge 2$, and
converges to $2/3$ as $k \to \infty$, refuting the Gowers $U^k$ uncertainty conjecture for every
$k \ge 6$.

## Main declarations

* `Papers.arxiv_2609_06531.gowersNorm_pow_two_pow_eq_sum_zmodProd`,
  `Papers.arxiv_2609_06531.eq_gowersNorm_of_nonneg_pow_two_pow`,
  `Papers.arxiv_2609_06531.existsUnique_nonneg_pow_two_pow_zmodProd`: paper-carrier sum formula
  and nonnegative $2^k$-th root uniqueness for $\|f\|_{U^k}$ on $\mathbb{Z}_N^d$.
* `Papers.arxiv_2609_06531.twoPointDiff`, `Papers.arxiv_2609_06531.twoPointDiffProd`,
  `Papers.arxiv_2609_06531.prodDFT_twoPointDiffProd`,
  `Papers.arxiv_2609_06531.supportFinset_prodDFT_twoPointDiffProd`: the two-point difference
  signal $f = \delta_0 - \delta_1$, its physical support $\{0, 1\}$, its unitary discrete Fourier
  transform, and its punctured Fourier support $\mathbb{Z}_N \setminus \{0\}$.
* `Papers.arxiv_2609_06531.cubeCount_zmodProd_eq_sum_subsetSums`,
  `Papers.arxiv_2609_06531.cubeCount_zmodProd_univ_erase_zero`: subset-sum formulas for $T_k(A)$
  and $T_k(\mathbb{Z}_N^d \setminus \{0\})$.
* `Papers.arxiv_2609_06531.cubeCount_zmodThree_one_two`,
  `Papers.arxiv_2609_06531.cubeCount_finOne_zmodThree_erase_zero`: exact cube count
  $T_k(\{1, 2\}) = 2(k + 1)$ on $\mathbb{Z}_3$ for every $k \ge 1$.
* `Papers.arxiv_2609_06531.twoPointDiffProd_three_uncertainty_eq`,
  `Papers.arxiv_2609_06531.twoPointDiff_three_uncertainty_eq`,
  `Papers.arxiv_2609_06531.two_div_three_mul_rpow_lt_one_iff`,
  `Papers.arxiv_2609_06531.twoPointDiffProd_three_uncertainty_lt_one_iff`,
  `Papers.arxiv_2609_06531.twoPointDiff_three_uncertainty_lt_one_iff`,
  `Papers.arxiv_2609_06531.strictAntiOn_twoPointDiffProd_three_uncertainty`,
  `Papers.arxiv_2609_06531.strictAntiOn_twoPointDiff_three_uncertainty`,
  `Papers.arxiv_2609_06531.tendsto_twoPointDiffProd_three_uncertainty`,
  `Papers.arxiv_2609_06531.tendsto_twoPointDiff_three_uncertainty`: exact evaluation, $k \ge 6$
  threshold, strict decrease in $k$, and limit $2/3$ as $k \to \infty$.
* `Papers.arxiv_2609_06531.counterexample_zmod_three_main`,
  `Papers.arxiv_2609_06531.not_gowersUncertaintyConjectureAt_of_six_le`,
  `Papers.arxiv_2609_06531.not_gowersUncertaintyConjecture`: combined $\mathbb{Z}_3$ counterexample
  theorem and refutation of the Gowers $U^k$ uncertainty conjecture for all $k \ge 6$.
* `Papers.arxiv_2609_06531.cubeCount_zmodThree_one_two_table`,
  `Papers.arxiv_2609_06531.one_lt_two_div_three_mul_rpow_of_le_five`,
  `Papers.arxiv_2609_06531.one_lt_twoPointDiffProd_three_uncertainty_of_le_five`,
  `Papers.arxiv_2609_06531.one_lt_twoPointDiff_three_uncertainty_of_le_five`,
  `Papers.arxiv_2609_06531.addEnergy_zmodThree_one_two`,
  `Papers.arxiv_2609_06531.three_lt_two_mul_six_rpow_one_third`,
  `Papers.arxiv_2609_06531.twoPointDiffProd_three_u2_remark`: numerical cube-count table checks,
  survival of $\delta_0 - \delta_1$ on $\mathbb{Z}_3$ for $2 \le k \le 5$, and $k = 2$
  additive-energy consistency.

## Source correspondence

`Gowers_Counterexample_k6.tex` (`arXiv:2609.06531v1`, Sections 1 and 2):
* `\label{eq:DS}`: `ZMod.donoho_stark_uncertainty`, `ZMod.donoho_stark_eq_iff`.
* `\label{eq:additive}`: `ZMod.additive_energy_uncertainty`.
* `\label{def:gowers}`: `Papers.arxiv_2609_06531.gowersNorm_pow_two_pow_eq_sum_zmodProd`,
  `Papers.arxiv_2609_06531.eq_gowersNorm_of_nonneg_pow_two_pow`,
  `Papers.arxiv_2609_06531.existsUnique_nonneg_pow_two_pow_zmodProd`.
* `\label{eq:U2}`: `Papers.arxiv_2609_06531.addEnergy_eq_pow_mul_gowersNorm_two_pow_four_zmodProd`,
  `ZMod.gowers_u2_uncertainty`.
* `\label{conj:main}`, `\label{eq:conj}`: `ZMod.GowersUncertaintyConjectureAt`,
  `ZMod.GowersUncertaintyConjecture`, `ZMod.mul_gowersNorm_indicator_prodDFT_rpow_cosetIndicator`,
  `ZMod.card_mul_gowersNorm_indicator_dotOrtho_rpow`.
* `\label{thm:main}`, `\label{eq:mainvalue}`: `Papers.arxiv_2609_06531.twoPointDiff`,
  `Papers.arxiv_2609_06531.twoPointDiffProd`,
  `Papers.arxiv_2609_06531.twoPointDiffProd_three_uncertainty_eq`,
  `Papers.arxiv_2609_06531.twoPointDiff_three_uncertainty_eq`,
  `Papers.arxiv_2609_06531.two_div_three_mul_rpow_lt_one_iff`,
  `Papers.arxiv_2609_06531.twoPointDiffProd_three_uncertainty_lt_one_iff`,
  `Papers.arxiv_2609_06531.twoPointDiff_three_uncertainty_lt_one_iff`,
  `Papers.arxiv_2609_06531.strictAntiOn_twoPointDiffProd_three_uncertainty`,
  `Papers.arxiv_2609_06531.strictAntiOn_twoPointDiff_three_uncertainty`,
  `Papers.arxiv_2609_06531.tendsto_twoPointDiffProd_three_uncertainty`,
  `Papers.arxiv_2609_06531.tendsto_twoPointDiff_three_uncertainty`,
  `Papers.arxiv_2609_06531.counterexample_zmod_three_main`,
  `Papers.arxiv_2609_06531.not_gowersUncertaintyConjectureAt_of_six_le`,
  `Papers.arxiv_2609_06531.not_gowersUncertaintyConjecture`.
* `\label{not:cubes}`, `\label{eq:cubecount}`, `\label{eq:conjcubes}`: `Finset.cubeCount`,
  `Papers.arxiv_2609_06531.gowersNorm_indicator_pow_two_pow_zmodProd`,
  `Papers.arxiv_2609_06531.gowersNorm_indicator_rpow_div_zmodProd`,
  `ZMod.one_le_mul_gowersNorm_indicator_rpow_iff_cubeCount`,
  `ZMod.gowersUncertaintyConjectureAt_iff_cubeCount`.
* `\label{lem:subsetsums}`: `Papers.arxiv_2609_06531.cubeCount_zmodProd_eq_sum_subsetSums`,
  `Papers.arxiv_2609_06531.cubeCount_zmodProd_univ_erase_zero`.
* `\label{lem:Z3count}`: `Papers.arxiv_2609_06531.univ_erase_zero_zmodThree`,
  `Papers.arxiv_2609_06531.cubeCount_zmodThree_one_two`,
  `Papers.arxiv_2609_06531.cubeCount_finOne_zmodThree_erase_zero`,
  `Papers.arxiv_2609_06531.cubeCount_zmodThree_one_two_table`,
  `Papers.arxiv_2609_06531.one_lt_two_div_three_mul_rpow_of_le_five`,
  `Papers.arxiv_2609_06531.one_lt_twoPointDiffProd_three_uncertainty_of_le_five`,
  `Papers.arxiv_2609_06531.one_lt_twoPointDiff_three_uncertainty_of_le_five`,
  `Papers.arxiv_2609_06531.addEnergy_zmodThree_one_two`,
  `Papers.arxiv_2609_06531.three_lt_two_mul_six_rpow_one_third`,
  `Papers.arxiv_2609_06531.twoPointDiffProd_three_u2_remark`.
-/

@[expose] public section

open Finset ZMod
open scoped BigOperators Pointwise Topology

namespace Papers.arxiv_2609_06531

/-! ### Paper-Carrier Gowers $U^k$ Norm and Cube Identities on $\mathbb{Z}_N^d$ -/

section ZModProdGowersNorm
/-- Explicit double-sum expansion of $\|f\|_{U^k}^{2^k}$ over $(x, h) \in (\mathbb{Z}_N^d)^{k+1}$
with normalization factor $1 / N^{d(k+1)}$ for $k \ge 2$. -/
theorem gowersNorm_pow_two_pow_eq_sum_zmodProd {N d k : ℕ} [NeZero N] (hk : 2 ≤ k)
    (f : (Fin d → ZMod N) → ℂ) :
    ((AddCommGroup.gowersNorm k f) ^ (2 ^ k) : ℂ) =
      (1 / (N : ℂ) ^ (d * (k + 1))) *
        ∑ x : Fin d → ZMod N, ∑ h : Fin k → Fin d → ZMod N,
          ∏ w : Fin k → Bool,
            AddCommGroup.parityConj (AddCommGroup.cubeWeight w)
              (f (x + AddCommGroup.cubeShift w h)) := by
  have hk1 : 1 ≤ k := Nat.one_le_of_lt hk
  rw [← Complex.ofReal_pow, AddCommGroup.gowersNorm_pow_two_pow hk1 f,
    AddCommGroup.ofReal_gowersBoxDiag_re hk1 f, AddCommGroup.gowersBoxDiag_def,
    AddCommGroup.gowersBoxInner_def, Finset.expect_eq_sum_div_card, Finset.card_univ,
    div_eq_inv_mul]
  simp_rw [Finset.expect_eq_sum_div_card, Finset.card_univ, div_eq_inv_mul]
  rw [← Finset.mul_sum, ← mul_assoc]; congr 1
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, ← mul_inv,
    ← pow_mul, ← pow_add]
  rw [mul_one]; congr 2; ring
/-- Uniqueness of $\|f\|_{U^k}$ ($k \ge 2$) as a nonnegative real $2^k$-th root of the normalized
hypercube sum on $\mathbb{Z}_N^d$. -/
theorem eq_gowersNorm_of_nonneg_pow_two_pow {N d k : ℕ} [NeZero N] (hk : 2 ≤ k)
    {f : (Fin d → ZMod N) → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hpow : ((r ^ (2 ^ k) : ℝ) : ℂ) =
      (1 / (N : ℂ) ^ (d * (k + 1))) *
        ∑ x : Fin d → ZMod N, ∑ h : Fin k → Fin d → ZMod N,
          ∏ w : Fin k → Bool,
            AddCommGroup.parityConj (AddCommGroup.cubeWeight w)
              (f (x + AddCommGroup.cubeShift w h))) :
    r = AddCommGroup.gowersNorm k f := by
  have hk1 : 1 ≤ k := Nat.one_le_of_lt hk
  have hreal : r ^ (2 ^ k) = (AddCommGroup.gowersNorm k f) ^ (2 ^ k) :=
    Complex.ofReal_inj.mp (hpow.trans ((gowersNorm_pow_two_pow_eq_sum_zmodProd hk f).symm.trans
      (Complex.ofReal_pow _ _).symm))
  exact (pow_left_inj₀ hr (AddCommGroup.gowersNorm_nonneg hk1 f) (pow_ne_zero k two_ne_zero)).mp
    hreal
/-- Existence and uniqueness of the nonnegative real $2^k$-th root defining $\|f\|_{U^k}$
($k \ge 2$) on $\mathbb{Z}_N^d$. -/
theorem existsUnique_nonneg_pow_two_pow_zmodProd {N d k : ℕ} [NeZero N] (hk : 2 ≤ k)
    (f : (Fin d → ZMod N) → ℂ) :
    ∃! r : ℝ, 0 ≤ r ∧ ((r ^ (2 ^ k) : ℝ) : ℂ) =
      (1 / (N : ℂ) ^ (d * (k + 1))) *
        ∑ x : Fin d → ZMod N, ∑ h : Fin k → Fin d → ZMod N,
          ∏ w : Fin k → Bool,
            AddCommGroup.parityConj (AddCommGroup.cubeWeight w)
              (f (x + AddCommGroup.cubeShift w h)) := by
  refine ⟨AddCommGroup.gowersNorm k f, ⟨AddCommGroup.gowersNorm_nonneg (Nat.one_le_of_lt hk) f, ?_⟩,
    fun r hr ↦ eq_gowersNorm_of_nonneg_pow_two_pow hk hr.1 hr.2⟩
  rw [Complex.ofReal_pow]; exact gowersNorm_pow_two_pow_eq_sum_zmodProd hk f
/-- Relation $\Lambda_2(S) = N^{3d}\,\|1_S\|_{U^2}^4$ between additive energy and the $U^2$ norm of
an indicator function on $\mathbb{Z}_N^d$. -/
theorem addEnergy_eq_pow_mul_gowersNorm_two_pow_four_zmodProd {N d : ℕ} [NeZero N]
    (S : Finset (Fin d → ZMod N)) :
    (Finset.addEnergy S S : ℝ) =
      (N : ℝ) ^ (3 * d) * (AddCommGroup.gowersNorm 2
        ((S : Set (Fin d → ZMod N)).indicator (1 : (Fin d → ZMod N) → ℂ))) ^ 4 := by
  rw [Finset.addEnergy_eq_card_pow_three_mul_gowersNorm_two_pow_four S, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, Nat.cast_pow, ← pow_mul, mul_comm d 3]
/-- Cube-count identity $\|1_A\|_{U^k}^{2^k} = T_k(A) / N^{d(k+1)}$ for $A \subseteq \mathbb{Z}_N^d$
and $k \ge 1$. -/
theorem gowersNorm_indicator_pow_two_pow_zmodProd {N d k : ℕ} [NeZero N] (hk : 1 ≤ k)
    (A : Finset (Fin d → ZMod N)) :
    (AddCommGroup.gowersNorm k
      ((A : Set (Fin d → ZMod N)).indicator (1 : (Fin d → ZMod N) → ℂ))) ^ (2 ^ k) =
      (A.cubeCount k : ℝ) / (N : ℝ) ^ (d * (k + 1)) := by
  rw [Finset.gowersNorm_indicator_one_pow_two_pow hk A, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, Nat.cast_pow, ← pow_mul]
/-- Normalized cube-count identity $\|1_A\|_{U^k}^{2^k / (k + 1)} = T_k(A)^{1 / (k + 1)} / N^d$ for
$A \subseteq \mathbb{Z}_N^d$. -/
theorem gowersNorm_indicator_rpow_div_zmodProd {N d : ℕ} [NeZero N] (k : ℕ)
    (A : Finset (Fin d → ZMod N)) :
    (AddCommGroup.gowersNorm k
      ((A : Set (Fin d → ZMod N)).indicator (1 : (Fin d → ZMod N) → ℂ))) ^
        ((2 : ℝ) ^ k / ((k : ℝ) + 1)) =
      (A.cubeCount k : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) / (N : ℝ) ^ d := by
  rw [Finset.gowersNorm_indicator_one_rpow_div k A, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.cast_pow]
end ZModProdGowersNorm

/-! ### Two-Point Difference Signal $f = \delta_0 - \delta_1$ on $\mathbb{Z}_N$ and $\mathbb{Z}_N^1$
-/

section TwoPointDiffSignal
/-- Two-point difference signal $f = \delta_0 - \delta_1 : \mathbb{Z}_N \to \mathbb{C}$. -/
noncomputable def twoPointDiff (N : ℕ) : ZMod N → ℂ :=
  Pi.single 0 1 - Pi.single 1 1
/-- Definitional unfolding of `ZMod.twoPointDiff`. -/
lemma twoPointDiff_def (N : ℕ) :
    twoPointDiff N = Pi.single 0 1 - Pi.single 1 1 := rfl
@[simp, grind =] lemma twoPointDiff_apply (N : ℕ) (x : ZMod N) :
    twoPointDiff N x = (if x = 0 then (1 : ℂ) else 0) - (if x = 1 then (1 : ℂ) else 0) := by
  simp [twoPointDiff, Pi.single_apply]
/-- One-dimensional product lift $x \mapsto (\delta_0 - \delta_1)(x_0)$ on
$\mathrm{Fin}\, 1 \to \mathbb{Z}_N$. -/
noncomputable def twoPointDiffProd (N : ℕ) : (Fin 1 → ZMod N) → ℂ :=
  fun x ↦ twoPointDiff N (x 0)
/-- Definitional unfolding of `ZMod.twoPointDiffProd`. -/
lemma twoPointDiffProd_def (N : ℕ) :
    twoPointDiffProd N = fun x ↦ twoPointDiff N (x 0) := rfl
@[simp, grind =] lemma twoPointDiffProd_apply (N : ℕ) (x : Fin 1 → ZMod N) :
    twoPointDiffProd N x = twoPointDiff N (x 0) := rfl
private lemma one_ne_zero_zmod_of_two_le {N : ℕ} (hN : 2 ≤ N) : (1 : ZMod N) ≠ 0 := by
  have : Fact (1 < N) := ⟨by omega⟩; exact one_ne_zero
/-- At $0 \in \mathbb{Z}_N$ ($N \ge 2$), the two-point difference signal evaluates to $1$. -/
theorem twoPointDiff_zero {N : ℕ} (hN : 2 ≤ N) : twoPointDiff N 0 = 1 := by
  rw [twoPointDiff_apply, ite_eq_left rfl, ite_eq_right (one_ne_zero_zmod_of_two_le hN).symm,
    sub_zero]
/-- At $1 \in \mathbb{Z}_N$ ($N \ge 2$), the two-point difference signal evaluates to $-1$. -/
theorem twoPointDiff_one {N : ℕ} (hN : 2 ≤ N) : twoPointDiff N 1 = -1 := by
  rw [twoPointDiff_apply, ite_eq_right (one_ne_zero_zmod_of_two_le hN), ite_eq_left rfl, zero_sub]
/-- Outside $\{0, 1\} \subseteq \mathbb{Z}_N$, the two-point difference signal vanishes. -/
theorem twoPointDiff_of_ne {N : ℕ} {x : ZMod N} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    twoPointDiff N x = 0 := by
  rw [twoPointDiff_apply, ite_eq_right hx0, ite_eq_right hx1, sub_self]
/-- For every $N \ge 2$, the two-point difference signal $\delta_0 - \delta_1$ on $\mathbb{Z}_N$ is
nonzero. -/
theorem twoPointDiff_ne_zero {N : ℕ} (hN : 2 ≤ N) : twoPointDiff N ≠ 0 := by
  intro h0; have hval := congr_fun h0 0
  rw [twoPointDiff_zero hN, Pi.zero_apply] at hval; exact one_ne_zero hval
/-- For every $N \ge 2$, the lifted two-point difference signal on
$\mathrm{Fin}\, 1 \to \mathbb{Z}_N$ is nonzero. -/
theorem twoPointDiffProd_ne_zero {N : ℕ} (hN : 2 ≤ N) : twoPointDiffProd N ≠ 0 := by
  intro h0; have hval := congr_fun h0 0
  rw [twoPointDiffProd_apply, Pi.zero_apply, twoPointDiff_zero hN] at hval; exact one_ne_zero hval
/-- For $N \ge 2$, the finite support of $\delta_0 - \delta_1 : \mathbb{Z}_N \to \mathbb{C}$ is
$\{0, 1\}$. -/
theorem supportFinset_twoPointDiff {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    Function.supportFinset (twoPointDiff N) = {0, 1} := by
  ext x; rw [Function.mem_supportFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  by_cases hx0 : x = 0
  · subst hx0; exact iff_of_true (by rw [twoPointDiff_zero hN]; exact one_ne_zero) (Or.inl rfl)
  · by_cases hx1 : x = 1
    · subst hx1; exact iff_of_true (by rw [twoPointDiff_one hN]; norm_num) (Or.inr rfl)
    · exact iff_of_false (not_not.mpr (twoPointDiff_of_ne hx0 hx1)) (by tauto)
/-- For $N \ge 2$, $|\mathrm{supp}(\delta_0 - \delta_1)| = 2$ on $\mathbb{Z}_N$. -/
theorem card_supportFinset_twoPointDiff {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    #(Function.supportFinset (twoPointDiff N)) = 2 := by
  rw [supportFinset_twoPointDiff hN,
    Finset.card_insert_of_notMem (by simp [(one_ne_zero_zmod_of_two_le hN).symm]),
    Finset.card_singleton]
/-- For $N \ge 2$, the finite support of `ZMod.twoPointDiffProd N` on
$\mathrm{Fin}\, 1 \to \mathbb{Z}_N$ is $\{0, 1\}$. -/
theorem supportFinset_twoPointDiffProd {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    Function.supportFinset (twoPointDiffProd N) = {0, 1} := by
  ext x
  have hx0_iff : x = 0 ↔ x 0 = 0 :=
    ⟨fun h ↦ by rw [h]; rfl, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]; rfl⟩
  have hx1_iff : x = 1 ↔ x 0 = 1 :=
    ⟨fun h ↦ by rw [h]; rfl, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]; rfl⟩
  rw [Function.mem_supportFinset_iff, twoPointDiffProd_apply, ← Function.mem_supportFinset_iff,
    supportFinset_twoPointDiff hN, Finset.mem_insert, Finset.mem_singleton, Finset.mem_insert,
    Finset.mem_singleton, hx0_iff, hx1_iff]
/-- For $N \ge 2$, $|\mathrm{supp}(\mathrm{twoPointDiffProd}\, N)| = 2$. -/
theorem card_supportFinset_twoPointDiffProd {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    #(Function.supportFinset (twoPointDiffProd N)) = 2 := by
  have heq : twoPointDiffProd N = twoPointDiff N ∘ (finOneAddEquiv N).toEquiv := rfl
  rw [heq, Function.card_supportFinset_comp_equiv, card_supportFinset_twoPointDiff hN]
/-- Unitary discrete Fourier transform of $\delta_0 - \delta_1$ on
$\mathrm{Fin}\, 1 \to \mathbb{Z}_N$: $\widehat{f}(m) = N^{-1/2}(1 - \chi(-m_0))$. -/
theorem prodDFT_twoPointDiffProd {N : ℕ} [NeZero N] (m : Fin 1 → ZMod N) :
    prodDFT (twoPointDiffProd N) m =
      (((N : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) * (1 - ZMod.stdAddChar (-m 0)) := by
  rw [prodDFT_apply, Nat.cast_one]; congr 1
  rw [Fintype.sum_equiv (finOneAddEquiv N).toEquiv
    (fun x : Fin 1 → ZMod N ↦ twoPointDiffProd N x * ZMod.stdAddChar (-dotProduct m x))
    (fun a : ZMod N ↦ twoPointDiff N a * ZMod.stdAddChar (-(m 0 * a)))
    (fun x ↦ by
      rw [twoPointDiffProd_apply, show dotProduct m x = m 0 * x 0 from Fin.sum_univ_one _]; rfl)]
  simp_rw [twoPointDiff_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Fintype.sum_ite_eq']
  simp
/-- The Fourier support of $\delta_0 - \delta_1$ on $\mathrm{Fin}\, 1 \to \mathbb{Z}_N$ is the
punctured group $(\mathrm{Fin}\, 1 \to \mathbb{Z}_N) \setminus \{0\}$. -/
theorem supportFinset_prodDFT_twoPointDiffProd {N : ℕ} [NeZero N] :
    Function.supportFinset (prodDFT (twoPointDiffProd N)) =
      (Finset.univ : Finset (Fin 1 → ZMod N)).erase 0 := by
  ext m
  have hscale_ne : (((N : ℝ) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos N)) _).ne'
  have hm0_iff : m 0 ≠ 0 ↔ m ≠ 0 :=
    ⟨fun h hm ↦ h (by rw [hm]; rfl), fun h hm0 ↦ h (funext fun i ↦ by rw [Fin.eq_zero i, hm0]; rfl)⟩
  rw [Function.mem_supportFinset_iff, prodDFT_twoPointDiffProd, mul_ne_zero_iff,
    and_iff_right hscale_ne, sub_ne_zero, ne_comm, ← (ZMod.stdAddChar (N := N)).map_zero_eq_one,
    (ZMod.injective_stdAddChar (N := N)).ne_iff, neg_ne_zero, hm0_iff, Finset.mem_erase,
    and_iff_left (Finset.mem_univ m)]
/-- Cardinality of the Fourier support of $\delta_0 - \delta_1$ on
$\mathrm{Fin}\, 1 \to \mathbb{Z}_N$: $|\mathrm{supp}(\widehat{f})| = N - 1$. -/
theorem card_supportFinset_prodDFT_twoPointDiffProd {N : ℕ} [NeZero N] :
    #(Function.supportFinset (prodDFT (twoPointDiffProd N))) = N - 1 := by
  rw [supportFinset_prodDFT_twoPointDiffProd, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_one]
/-- On $\mathbb{Z}_3$, the physical support of $\delta_0 - \delta_1$ is $\{0, 1\}$. -/
theorem supportFinset_twoPointDiff_three :
    Function.supportFinset (twoPointDiff 3) = {0, 1} :=
  supportFinset_twoPointDiff (by decide : 2 ≤ 3)
/-- On $\mathbb{Z}_3$, the punctured group $\mathbb{Z}_3 \setminus \{0\}$ equals $\{1, 2\}$. -/
theorem univ_erase_zero_zmodThree :
    (Finset.univ : Finset (ZMod 3)).erase 0 = {1, 2} := by decide
/-- Under `ZMod.finOneAddEquiv 3`, the physical support of `ZMod.twoPointDiffProd 3` maps onto
$\{0, 1\} \subseteq \mathbb{Z}_3$. -/
theorem map_finOneAddEquiv_supportFinset_twoPointDiffProd_three :
    (Function.supportFinset (twoPointDiffProd 3)).map
      (finOneAddEquiv 3 : (Fin 1 → ZMod 3) ≃ ZMod 3).toEmbedding = {0, 1} := by
  rw [supportFinset_twoPointDiffProd (by decide : 2 ≤ 3)]; decide
/-- Under `ZMod.finOneAddEquiv 3`, the Fourier support of `ZMod.twoPointDiffProd 3` maps onto
$\{1, 2\} \subseteq \mathbb{Z}_3$. -/
theorem map_finOneAddEquiv_supportFinset_prodDFT_twoPointDiffProd_three :
    (Function.supportFinset (prodDFT (twoPointDiffProd 3))).map
      (finOneAddEquiv 3 : (Fin 1 → ZMod 3) ≃ ZMod 3).toEmbedding = {1, 2} := by
  rw [supportFinset_prodDFT_twoPointDiffProd]; decide
/-- Transport of the Gowers $U^k$ norm of the Fourier-support indicator of `ZMod.twoPointDiffProd 3`
along `ZMod.finOneAddEquiv 3` to $1_{\{1, 2\}}$ on $\mathbb{Z}_3$. -/
theorem gowersNorm_indicator_prodDFT_twoPointDiffProd_three (k : ℕ) :
    AddCommGroup.gowersNorm k
      ((Function.supportFinset (prodDFT (twoPointDiffProd 3)) :
        Set (Fin 1 → ZMod 3)).indicator (1 : (Fin 1 → ZMod 3) → ℂ)) =
    AddCommGroup.gowersNorm k
      ((({1, 2} : Finset (ZMod 3)) : Set (ZMod 3)).indicator (1 : ZMod 3 → ℂ)) := by
  have hind : ((Function.supportFinset (prodDFT (twoPointDiffProd 3)) :
        Set (Fin 1 → ZMod 3)).indicator (1 : (Fin 1 → ZMod 3) → ℂ)) =
      ((({1, 2} : Finset (ZMod 3)) : Set (ZMod 3)).indicator (1 : ZMod 3 → ℂ)) ∘
        (finOneAddEquiv 3) := by
    ext m
    rw [Function.comp_apply, finOneAddEquiv_apply, supportFinset_prodDFT_twoPointDiffProd,
      ← univ_erase_zero_zmodThree]
    have hm_iff : m ∈ ((Finset.univ : Finset (Fin 1 → ZMod 3)).erase 0 : Set (Fin 1 → ZMod 3)) ↔
        m 0 ∈ ((Finset.univ : Finset (ZMod 3)).erase 0 : Set (ZMod 3)) := by
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
      exact ⟨fun hm hm0 ↦ hm (funext fun i ↦ by rw [Fin.eq_zero i, hm0]; rfl),
        fun hm0 hm ↦ hm0 (by rw [hm]; rfl)⟩
    by_cases hm : m ∈ ((Finset.univ : Finset (Fin 1 → ZMod 3)).erase 0 : Set (Fin 1 → ZMod 3))
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hm_iff.mp hm), Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hm_iff.mpr hm)]
  rw [hind]; exact AddCommGroup.gowersNorm_comp_addEquiv k _ (finOneAddEquiv 3)
end TwoPointDiffSignal

/-! ### Subset-Sum Cube-Count Formulas and Exact $\mathbb{Z}_3$ Cube Count -/

section SubsetSumsAndZModThreeCount
/-- Subset-sum decomposition of the combinatorial $k$-cube count on $\mathbb{Z}_N^d$ ($k \ge 1$):
$T_k(A) = \sum_{h \in (\mathbb{Z}_N^d)^k} \#\{x \in \mathbb{Z}_N^d \mid x + S(h) \subseteq A\}$. -/
theorem cubeCount_zmodProd_eq_sum_subsetSums {N d k : ℕ} [NeZero N] (hk : 1 ≤ k)
    (A : Finset (Fin d → ZMod N)) :
    A.cubeCount k =
      ∑ h : Fin k → Fin d → ZMod N,
        #{x : Fin d → ZMod N | x +ᵥ AddCommGroup.tupleSubsetSum h ⊆ A} := by
  have hpow := gowersNorm_indicator_pow_two_pow_zmodProd hk A
  have hN_pos : (0 : ℝ) < (N : ℝ) ^ (d * (k + 1)) :=
    pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) _
  have hcard : (A.cubeCount k : ℝ) =
      (AddCommGroup.gowersNorm k
        ((A : Set (Fin d → ZMod N)).indicator (1 : (Fin d → ZMod N) → ℂ))) ^ (2 ^ k) *
        (N : ℝ) ^ (d * (k + 1)) := by
    rw [hpow, div_mul_cancel₀ _ hN_pos.ne']
  conv_rhs at hcard =>
    rw [Finset.gowersNorm_indicator_one_pow_two_pow hk A, Finset.cubeCount_eq_sum_card_subset k A,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, ← pow_mul,
      div_mul_cancel₀ _ hN_pos.ne']
  exact_mod_cast hcard
/-- Subset-sum formula for the $k$-cube count of the punctured group
$\mathbb{Z}_N^d \setminus \{0\}$ ($k \ge 1$):
$T_k(\mathbb{Z}_N^d \setminus \{0\}) = \sum_{h \in (\mathbb{Z}_N^d)^k} (N^d - |S(h)|)$. -/
theorem cubeCount_zmodProd_univ_erase_zero {N d k : ℕ} [NeZero N] (hk : 1 ≤ k) :
    ((Finset.univ : Finset (Fin d → ZMod N)).erase 0).cubeCount k =
      ∑ h : Fin k → Fin d → ZMod N, (N ^ d - #(AddCommGroup.tupleSubsetSum h)) := by
  rw [cubeCount_zmodProd_eq_sum_subsetSums hk, ← Finset.cubeCount_eq_sum_card_subset,
    Finset.cubeCount_univ_erase_zero, Fintype.card_fun, ZMod.card, Fintype.card_fin]
private lemma zmodThree_four_point_cover :
    ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → ∀ y : ZMod 3, y = 0 ∨ y = a ∨ y = b ∨ y = a + b := by decide
private lemma card_tupleSubsetSum_zmodThree_of_card_eq_one {k : ℕ} {h : Fin k → ZMod 3}
    (h1 : #{i : Fin k | h i ≠ 0} = 1) :
    #(AddCommGroup.tupleSubsetSum h) = 2 := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
  have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : Fin k ↦ h i ≠ 0) :=
    hi₀ ▸ Finset.mem_singleton_self i₀
  have hne0 : h i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hzero_other : ∀ i : Fin k, i ≠ i₀ → h i = 0 := fun i hi ↦ by
    by_contra hni
    have himem : i ∈ Finset.univ.filter (fun j : Fin k ↦ h j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩
    rw [hi₀, Finset.mem_singleton] at himem; exact hi himem
  have hset : AddCommGroup.tupleSubsetSum h = {0, h i₀} := by
    ext y; rw [AddCommGroup.mem_tupleSubsetSum_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ω, rfl⟩
      rw [AddCommGroup.cubeShift_def, Finset.sum_eq_single i₀
        (fun i _ hi ↦ by rw [hzero_other i hi, ite_self])
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ i₀)))]
      cases ω i₀ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨fun _ ↦ false, AddCommGroup.cubeShift_const_false h⟩
      · refine ⟨fun i ↦ decide (i = i₀), ?_⟩
        rw [AddCommGroup.cubeShift_def, Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi])
          (fun hnot ↦ False.elim (hnot (Finset.mem_univ i₀)))]; simp
  rw [hset, Finset.card_insert_of_notMem (by simp [hne0.symm]), Finset.card_singleton]
private lemma card_tupleSubsetSum_zmodThree_of_two_le_card {k : ℕ} {h : Fin k → ZMod 3}
    (h2 : 2 ≤ #{i : Fin k | h i ≠ 0}) :
    #(AddCommGroup.tupleSubsetSum h) = 3 := by
  obtain ⟨i₁, i₂, hi₁, hi₂, hne⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < #{i | h i ≠ 0})
  have hne1 : h i₁ ≠ 0 := (Finset.mem_filter.mp hi₁).2
  have hne2 : h i₂ ≠ 0 := (Finset.mem_filter.mp hi₂).2
  have huniv : AddCommGroup.tupleSubsetSum h = Finset.univ := by
    ext y; simp only [Finset.mem_univ, iff_true, AddCommGroup.mem_tupleSubsetSum_iff]
    rcases zmodThree_four_point_cover (h i₁) (h i₂) hne1 hne2 y with rfl | rfl | rfl | rfl
    · exact ⟨fun _ ↦ false, AddCommGroup.cubeShift_const_false h⟩
    · refine ⟨fun j ↦ decide (j = i₁), ?_⟩
      rw [AddCommGroup.cubeShift_def, Finset.sum_eq_single i₁ (fun j _ hj ↦ by simp [hj])
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ i₁)))]; simp
    · refine ⟨fun j ↦ decide (j = i₂), ?_⟩
      rw [AddCommGroup.cubeShift_def, Finset.sum_eq_single i₂ (fun j _ hj ↦ by simp [hj])
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ i₂)))]; simp
    · refine ⟨fun j ↦ decide (j = i₁ ∨ j = i₂), ?_⟩
      rw [AddCommGroup.cubeShift_def, ← Finset.sum_subset (s₁ := {i₁, i₂}) (Finset.subset_univ _)
        (fun j _ hj ↦ by
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; simp [hj.1, hj.2]),
        Finset.sum_pair hne]; simp
  rw [huniv, Finset.card_univ, ZMod.card]
private lemma card_weight_one_tuples_zmodThree (k : ℕ) :
    #{h : Fin k → ZMod 3 | #{i : Fin k | h i ≠ 0} = 1} = 2 * k := by
  let S : Finset (Fin k × ZMod 3) := Finset.univ ×ˢ ({1, 2} : Finset (ZMod 3))
  have hcardS : #S = 2 * k := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin,
      show #({1, 2} : Finset (ZMod 3)) = 2 by decide, mul_comm]
  rw [← hcardS]
  refine (Finset.card_bij (fun (p : Fin k × ZMod 3) _ ↦ Pi.single p.1 p.2) ?_ ?_ ?_).symm
  · intro ⟨i, a⟩ hp
    have ha : a ∈ ({1, 2} : Finset (ZMod 3)) := (Finset.mem_product.mp hp).2
    have ha0 : a ≠ 0 := by
      rcases Finset.mem_insert.mp ha with rfl | ha2
      · decide
      · rw [Finset.mem_singleton.mp ha2]; decide
    dsimp only
    have hfilt :
        (Finset.univ.filter fun j : Fin k ↦ (Pi.single i a : Fin k → ZMod 3) j ≠ 0) = {i} := by
      ext j; rw [Finset.mem_filter, Finset.mem_singleton, and_iff_right (Finset.mem_univ j)]
      by_cases hji : j = i
      · subst hji; rw [Pi.single_eq_same]; exact iff_of_true ha0 rfl
      · rw [Pi.single_eq_of_ne hji]; exact iff_of_false (not_not.mpr rfl) hji
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), hfilt, Finset.card_singleton]
  · rintro ⟨i₁, a₁⟩ hp₁ ⟨i₂, a₂⟩ _ heq
    have ha₁ : a₁ ∈ ({1, 2} : Finset (ZMod 3)) := (Finset.mem_product.mp hp₁).2
    have ha₁0 : a₁ ≠ 0 := by
      rcases Finset.mem_insert.mp ha₁ with rfl | ha2
      · decide
      · rw [Finset.mem_singleton.mp ha2]; decide
    have hi : i₁ = i₂ := by
      by_contra hne; have hval := congr_fun heq i₁
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval; exact ha₁0 hval
    subst hi; exact Prod.ext rfl (by simpa using congr_fun heq i₁)
  · intro h hh
    have h1 : #{i : Fin k | h i ≠ 0} = 1 := (Finset.mem_filter.mp hh).2
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
    have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : Fin k ↦ h i ≠ 0) :=
      hi₀ ▸ Finset.mem_singleton_self i₀
    have hne0 : h i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
    have hmem12 : h i₀ ∈ ({1, 2} : Finset (ZMod 3)) := by
      rw [← univ_erase_zero_zmodThree, Finset.mem_erase]; exact ⟨hne0, Finset.mem_univ _⟩
    refine ⟨(i₀, h i₀), Finset.mem_product.mpr ⟨Finset.mem_univ i₀, hmem12⟩, funext fun j ↦ ?_⟩
    by_cases hji : j = i₀
    · subst hji; simp
    · rw [Pi.single_eq_of_ne hji]; refine Eq.symm ?_; by_contra hnj
      have hjmem : j ∈ Finset.univ.filter (fun i : Fin k ↦ h i ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnj⟩
      rw [hi₀, Finset.mem_singleton] at hjmem; exact hji hjmem
/-- Exact combinatorial $k$-cube count $T_k(\{1, 2\}) = 2(k + 1)$ for $\Sigma = \{1, 2\} =
\mathbb{Z}_3 \setminus \{0\}$ and every $k \ge 1$. -/
theorem cubeCount_zmodThree_one_two {k : ℕ} (hk : 1 ≤ k) :
    ({1, 2} : Finset (ZMod 3)).cubeCount k = 2 * (k + 1) := by
  have hmap : (((Finset.univ : Finset (Fin 1 → ZMod 3)).erase 0).map
      (finOneAddEquiv 3 : (Fin 1 → ZMod 3) ≃ ZMod 3).toEmbedding) =
      ({1, 2} : Finset (ZMod 3)) := by decide
  rw [← hmap, Finset.cubeCount_map_addEquiv (finOneAddEquiv 3),
    cubeCount_zmodProd_univ_erase_zero hk, pow_one]
  rw [Fintype.sum_equiv
    (Equiv.arrowCongr (Equiv.refl (Fin k)) (finOneAddEquiv 3).toEquiv)
    (fun h : Fin k → Fin 1 → ZMod 3 ↦ 3 - #(AddCommGroup.tupleSubsetSum h))
    (fun h : Fin k → ZMod 3 ↦ 3 - #(AddCommGroup.tupleSubsetSum h))
    (fun h ↦ by
      congr 1
      have himg : AddCommGroup.tupleSubsetSum
            (((Equiv.refl (Fin k)).arrowCongr (finOneAddEquiv 3).toEquiv) h) =
          (AddCommGroup.tupleSubsetSum h).map
            (finOneAddEquiv 3 : (Fin 1 → ZMod 3) ≃ ZMod 3).toEmbedding := by
        ext y; simp only [AddCommGroup.mem_tupleSubsetSum_iff, Finset.mem_map_equiv]
        have hshift (ω : Fin k → Bool) : AddCommGroup.cubeShift ω h 0 =
            AddCommGroup.cubeShift ω
              (((Equiv.refl (Fin k)).arrowCongr (finOneAddEquiv 3).toEquiv) h) := by
          rw [AddCommGroup.cubeShift_def, AddCommGroup.cubeShift_def,
            Finset.sum_apply 0 Finset.univ]
          exact Finset.sum_congr rfl fun j _ ↦ by cases ω j <;> rfl
        refine ⟨fun ⟨ω, hω⟩ ↦ ⟨ω, funext fun i ↦ ?_⟩, fun ⟨ω, hω⟩ ↦ ⟨ω, ?_⟩⟩
        · have hy : ((finOneAddEquiv 3 : (Fin 1 → ZMod 3) ≃ ZMod 3).symm y) i = y := by
            rw [Fin.eq_zero i]; rfl
          rw [hy, Fin.eq_zero i, hshift ω, hω]
        · rw [← hshift ω]; exact congr_fun hω 0
      rw [himg, Finset.card_map])]
  have hterm (h : Fin k → ZMod 3) :
      3 - #(AddCommGroup.tupleSubsetSum h) =
        (if h = 0 then 2 else 0) + (if #{i : Fin k | h i ≠ 0} = 1 then 1 else 0) := by
    by_cases hh0 : h = 0
    · subst hh0
      have hcard0 : #{i : Fin k | (0 : Fin k → ZMod 3) i ≠ 0} = 0 := by simp
      rw [AddCommGroup.tupleSubsetSum_const_zero, Finset.card_singleton, ite_eq_left rfl, hcard0]
      decide
    · rw [ite_eq_right hh0, zero_add]
      have hpos : 1 ≤ #{i : Fin k | h i ≠ 0} := by
        refine Finset.one_le_card.mpr ?_
        have hex : ∃ i : Fin k, h i ≠ 0 := by by_contra! hall; exact hh0 (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex; exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
      by_cases hh1 : #{i : Fin k | h i ≠ 0} = 1
      · rw [ite_eq_left hh1, card_tupleSubsetSum_zmodThree_of_card_eq_one hh1]
      · rw [ite_eq_right hh1, card_tupleSubsetSum_zmodThree_of_two_le_card (by omega)]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Fintype.sum_ite_eq', Finset.sum_boole, Nat.cast_id,
    card_weight_one_tuples_zmodThree]
  ring
/-- Exact combinatorial $k$-cube count $T_k((\mathrm{Fin}\, 1 \to \mathbb{Z}_3) \setminus \{0\}) =
2(k + 1)$ for every $k \ge 1$. -/
theorem cubeCount_finOne_zmodThree_erase_zero {k : ℕ} (hk : 1 ≤ k) :
    ((Finset.univ : Finset (Fin 1 → ZMod 3)).erase 0).cubeCount k = 2 * (k + 1) := by
  have hmap : (((Finset.univ : Finset (Fin 1 → ZMod 3)).erase 0).map
      (finOneAddEquiv 3 : (Fin 1 → ZMod 3) ≃ ZMod 3).toEmbedding) =
      ({1, 2} : Finset (ZMod 3)) := by decide
  rw [← Finset.cubeCount_map_addEquiv (finOneAddEquiv 3), hmap, cubeCount_zmodThree_one_two hk]
end SubsetSumsAndZModThreeCount

/-! ### Main Counterexample on $\mathbb{Z}_3$: Evaluation, Threshold, Monotonicity, and Limit -/

section MainCounterexampleZModThree
/-- Exact evaluation of the Gowers $U^k$ uncertainty product for $f = \delta_0 - \delta_1$ on
$\mathrm{Fin}\, 1 \to \mathbb{Z}_3$ ($k \ge 2$):
$|E| \cdot \|1_\Sigma\|_{U^k}^{2^k / (k + 1)} = \frac{2}{3}(2(k + 1))^{1 / (k + 1)}$. -/
theorem twoPointDiffProd_three_uncertainty_eq {k : ℕ} (hk : 2 ≤ k) :
    (#(Function.supportFinset (twoPointDiffProd 3)) : ℝ) *
      AddCommGroup.gowersNorm k
        ((Function.supportFinset (prodDFT (twoPointDiffProd 3)) :
          Set (Fin 1 → ZMod 3)).indicator (1 : (Fin 1 → ZMod 3) → ℂ)) ^
        ((2 : ℝ) ^ k / ((k : ℝ) + 1)) =
      (2 / 3 : ℝ) * (2 * ((k : ℝ) + 1)) ^ ((1 : ℝ) / ((k : ℝ) + 1)) := by
  rw [card_supportFinset_twoPointDiffProd (by decide : 2 ≤ 3),
    supportFinset_prodDFT_twoPointDiffProd, gowersNorm_indicator_rpow_div_zmodProd,
    cubeCount_finOne_zmodThree_erase_zero (Nat.one_le_of_lt hk), pow_one]
  push_cast; ring
/-- Exact evaluation of the Gowers $U^k$ uncertainty product for $f = \delta_0 - \delta_1$ on
$\mathbb{Z}_3$ with $\Sigma = \{1, 2\}$ ($k \ge 2$):
$|E| \cdot \|1_{\{1, 2\}}\|_{U^k}^{2^k / (k + 1)} = \frac{2}{3}(2(k + 1))^{1 / (k + 1)}$. -/
theorem twoPointDiff_three_uncertainty_eq {k : ℕ} (hk : 2 ≤ k) :
    (#(Function.supportFinset (twoPointDiff 3)) : ℝ) *
      AddCommGroup.gowersNorm k
        ((({1, 2} : Finset (ZMod 3)) : Set (ZMod 3)).indicator (1 : ZMod 3 → ℂ)) ^
        ((2 : ℝ) ^ k / ((k : ℝ) + 1)) =
      (2 / 3 : ℝ) * (2 * ((k : ℝ) + 1)) ^ ((1 : ℝ) / ((k : ℝ) + 1)) := by
  rw [card_supportFinset_twoPointDiff (by decide : 2 ≤ 3),
    Finset.gowersNorm_indicator_one_rpow_div, cubeCount_zmodThree_one_two (Nat.one_le_of_lt hk),
    ZMod.card]
  push_cast; ring
private lemma two_mul_lt_three_div_two_pow_iff {n : ℕ} (hn : 3 ≤ n) :
    2 * (n : ℝ) < (3 / 2 : ℝ) ^ n ↔ 7 ≤ n := by
  constructor
  · intro hlt; by_contra hlt7
    have hn6 : n ≤ 6 := by omega
    interval_cases n <;> norm_num at hlt
  · intro hn7; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn7; clear hn hn7
    induction m with
    | zero => norm_num
    | succ m ih =>
      have hstep : (3 / 2 : ℝ) * (2 * ((m + 7 : ℕ) : ℝ)) < (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m + 7) :=
        mul_lt_mul_of_pos_left ih (by norm_num)
      have hlin : 2 * ((m + 1 + 7 : ℕ) : ℝ) < (3 / 2 : ℝ) * (2 * ((m + 7 : ℕ) : ℝ)) := by
        push_cast; linarith
      exact hlin.trans (by simpa [pow_succ'] using hstep)
/-- Sharp numerical threshold for the $\mathbb{Z}_3$ Gowers uncertainty value ($k \ge 2$):
$\frac{2}{3}(2(k + 1))^{1 / (k + 1)} < 1 \iff k \ge 6$. -/
theorem two_div_three_mul_rpow_lt_one_iff {k : ℕ} (hk : 2 ≤ k) :
    (2 / 3 : ℝ) * (2 * ((k : ℝ) + 1)) ^ ((1 : ℝ) / ((k : ℝ) + 1)) < 1 ↔ 6 ≤ k := by
  let n : ℕ := k + 1
  have hn3 : 3 ≤ n := by omega
  have hn_ne : n ≠ 0 := by omega
  have hnR_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
  have hbase_nonneg : 0 ≤ 2 * (n : ℝ) := by positivity
  have hrpow_nonneg : 0 ≤ (2 * (n : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) := Real.rpow_nonneg hbase_nonneg _
  rw [show ((k : ℝ) + 1) = (n : ℝ) by simp [n]]
  have hmul_iff : (2 / 3 : ℝ) * (2 * (n : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) < 1 ↔
      (2 * (n : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) < (3 / 2 : ℝ) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hmul_iff, ← pow_lt_pow_iff_left₀ hrpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hn_ne,
    ← Real.rpow_natCast _ n, ← Real.rpow_mul hbase_nonneg, one_div_mul_cancel hnR_ne,
    Real.rpow_one, two_mul_lt_three_div_two_pow_iff hn3]
  omega
/-- For $k \ge 2$, the Gowers $U^k$ uncertainty product of `ZMod.twoPointDiffProd 3` is strictly
less than $1$ if and only if $k \ge 6$. -/
theorem twoPointDiffProd_three_uncertainty_lt_one_iff {k : ℕ} (hk : 2 ≤ k) :
    (#(Function.supportFinset (twoPointDiffProd 3)) : ℝ) *
      AddCommGroup.gowersNorm k
        ((Function.supportFinset (prodDFT (twoPointDiffProd 3)) :
          Set (Fin 1 → ZMod 3)).indicator (1 : (Fin 1 → ZMod 3) → ℂ)) ^
        ((2 : ℝ) ^ k / ((k : ℝ) + 1)) < 1 ↔ 6 ≤ k := by
  rw [twoPointDiffProd_three_uncertainty_eq hk, two_div_three_mul_rpow_lt_one_iff hk]
/-- For $k \ge 2$, the Gowers $U^k$ uncertainty product of `ZMod.twoPointDiff 3` on $\mathbb{Z}_3$
is strictly less than $1$ if and only if $k \ge 6$. -/
theorem twoPointDiff_three_uncertainty_lt_one_iff {k : ℕ} (hk : 2 ≤ k) :
    (#(Function.supportFinset (twoPointDiff 3)) : ℝ) *
      AddCommGroup.gowersNorm k
        ((({1, 2} : Finset (ZMod 3)) : Set (ZMod 3)).indicator (1 : ZMod 3 → ℂ)) ^
        ((2 : ℝ) ^ k / ((k : ℝ) + 1)) < 1 ↔ 6 ≤ k := by
  rw [twoPointDiff_three_uncertainty_eq hk, two_div_three_mul_rpow_lt_one_iff hk]
private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hquarter : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ (Real.exp (-(1 / 2 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hhalf 2
    have hexp2 : (Real.exp (-(1 / 2 : ℝ))) ^ 2 = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hprod : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
  have hmul := mul_le_mul_of_nonneg_right hquarter (Real.exp_pos 1).le
  linarith
private lemma succ_pow_lt_two_mul_pow_succ {n : ℕ} (hn : 3 ≤ n) :
    (2 * ((n : ℝ) + 1)) ^ n < (2 * (n : ℝ)) ^ (n + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1n : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
    have hle : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (n : ℝ))]
    calc
      (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
        pow_le_pow_left₀ (by positivity) hle n
      _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp 1 := by rw [mul_one_div_cancel hn_pos.ne']
  have hlt_2n : (1 + 1 / (n : ℝ)) ^ n < 2 * (n : ℝ) := by
    have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [exp_one_le_four]
  have hpow_lt : ((n : ℝ) + 1) ^ n < 2 * (n : ℝ) ^ (n + 1) := by
    have hrewrite : (n : ℝ) + 1 = (n : ℝ) * (1 + 1 / (n : ℝ)) := by field_simp [hn_pos.ne']
    calc
      ((n : ℝ) + 1) ^ n = (n : ℝ) ^ n * (1 + 1 / (n : ℝ)) ^ n := by rw [hrewrite, mul_pow]
      _ < (n : ℝ) ^ n * (2 * (n : ℝ)) := mul_lt_mul_of_pos_left hlt_2n (pow_pos hn_pos n)
      _ = 2 * (n : ℝ) ^ (n + 1) := by ring
  calc
    (2 * ((n : ℝ) + 1)) ^ n = (2 : ℝ) ^ n * ((n : ℝ) + 1) ^ n := mul_pow _ _ _
    _ < (2 : ℝ) ^ n * (2 * (n : ℝ) ^ (n + 1)) := mul_lt_mul_of_pos_left hpow_lt (by positivity)
    _ = (2 * (n : ℝ)) ^ (n + 1) := by rw [mul_pow]; ring
private lemma rpow_inv_succ_lt_rpow_inv {n : ℕ} (hn : 3 ≤ n) :
    (2 * ((n : ℝ) + 1)) ^ ((1 : ℝ) / ((n : ℝ) + 1)) <
      (2 * (n : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hm_ne : n * (n + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  rw [← pow_lt_pow_iff_left₀ (by positivity) (by positivity) hm_ne,
    ← Real.rpow_natCast _ (n * (n + 1)), ← Real.rpow_natCast _ (n * (n + 1)),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    show (1 : ℝ) / ((n : ℝ) + 1) * ((n : ℝ) * ((n : ℝ) + 1)) = (n : ℝ) by
      field_simp [hn1_pos.ne'],
    show (1 : ℝ) / (n : ℝ) * ((n : ℝ) * ((n : ℝ) + 1)) = ((n + 1 : ℕ) : ℝ) by
      push_cast; field_simp [hn_pos.ne'],
    Real.rpow_natCast, Real.rpow_natCast]
  exact succ_pow_lt_two_mul_pow_succ hn
private lemma strictAntiOn_Ici_of_lt_succ {g : ℕ → ℝ} {k₀ : ℕ}
    (hstep : ∀ k : ℕ, k₀ ≤ k → g (k + 1) < g k) :
    StrictAntiOn g (Set.Ici k₀) := by
  intro a ha b hb hab
  have ha0 : k₀ ≤ a := ha
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hab
  clear hb hab
  induction m with
  | zero => simpa using hstep a ha0
  | succ m ih =>
    have hnext : g (a + (m + 1 + 1)) < g (a + (m + 1)) := by
      simpa [Nat.add_assoc] using hstep (a + m + 1) (by omega)
    exact hnext.trans ih
private lemma strictAntiOn_two_div_three_mul_rpow :
    StrictAntiOn
      (fun k : ℕ ↦ (2 / 3 : ℝ) * (2 * ((k : ℝ) + 1)) ^ ((1 : ℝ) / ((k : ℝ) + 1)))
      (Set.Ici 2) := by
  refine strictAntiOn_Ici_of_lt_succ fun k hk ↦ ?_
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  simpa [Nat.cast_add, Nat.cast_one] using rpow_inv_succ_lt_rpow_inv (n := k + 1) (by omega)
/-- Strict decrease of the Gowers $U^k$ uncertainty product for `ZMod.twoPointDiffProd 3` on
$\{k \in \mathbb{N} \mid k \ge 2\}$. -/
theorem strictAntiOn_twoPointDiffProd_three_uncertainty :
    StrictAntiOn
      (fun k : ℕ ↦
        (#(Function.supportFinset (twoPointDiffProd 3)) : ℝ) *
          AddCommGroup.gowersNorm k
            ((Function.supportFinset (prodDFT (twoPointDiffProd 3)) :
              Set (Fin 1 → ZMod 3)).indicator (1 : (Fin 1 → ZMod 3) → ℂ)) ^
            ((2 : ℝ) ^ k / ((k : ℝ) + 1)))
      (Set.Ici 2) := by
  intro a ha b hb hab; dsimp only
  rw [twoPointDiffProd_three_uncertainty_eq ha, twoPointDiffProd_three_uncertainty_eq hb]
  exact strictAntiOn_two_div_three_mul_rpow ha hb hab
/-- Strict decrease of the Gowers $U^k$ uncertainty product for `ZMod.twoPointDiff 3` on
$\mathbb{Z}_3$ over $\{k \in \mathbb{N} \mid k \ge 2\}$. -/
theorem strictAntiOn_twoPointDiff_three_uncertainty :
    StrictAntiOn
      (fun k : ℕ ↦
        (#(Function.supportFinset (twoPointDiff 3)) : ℝ) *
          AddCommGroup.gowersNorm k
            ((({1, 2} : Finset (ZMod 3)) : Set (ZMod 3)).indicator (1 : ZMod 3 → ℂ)) ^
            ((2 : ℝ) ^ k / ((k : ℝ) + 1)))
      (Set.Ici 2) := by
  intro a ha b hb hab; dsimp only
  rw [twoPointDiff_three_uncertainty_eq ha, twoPointDiff_three_uncertainty_eq hb]
  exact strictAntiOn_two_div_three_mul_rpow ha hb hab
/-- As $k \to \infty$, the Gowers $U^k$ uncertainty product for `ZMod.twoPointDiffProd 3` converges
to $2 / 3$. -/
theorem tendsto_twoPointDiffProd_three_uncertainty :
    Filter.Tendsto
      (fun k : ℕ ↦
        (#(Function.supportFinset (twoPointDiffProd 3)) : ℝ) *
          AddCommGroup.gowersNorm k
            ((Function.supportFinset (prodDFT (twoPointDiffProd 3)) :
              Set (Fin 1 → ZMod 3)).indicator (1 : (Fin 1 → ZMod 3) → ℂ)) ^
            ((2 : ℝ) ^ k / ((k : ℝ) + 1)))
      Filter.atTop (𝓝 (2 / 3 : ℝ)) := by
  have hS_nonempty : (Function.supportFinset (prodDFT (twoPointDiffProd 3))).Nonempty :=
    Function.supportFinset_nonempty_iff.mpr
      (prodDFT_ne_zero_iff.mpr (twoPointDiffProd_ne_zero (by decide : 2 ≤ 3)))
  have hcS : (Function.supportFinset (prodDFT (twoPointDiffProd 3))).maxCosetCard = 1 := by
    rw [← Finset.maxCosetCard_map_addEquiv (finOneAddEquiv 3),
      map_finOneAddEquiv_supportFinset_prodDFT_twoPointDiffProd_three,
      Finset.maxCosetCard_one_two_zmod_three]
  have hlim := Finset.tendsto_mul_gowersNorm_indicator_rpow_of_poly_bound hS_nonempty
    (#(Function.supportFinset (twoPointDiffProd 3)) : ℝ)
    (P := 2 * (Polynomial.X + 1)) (fun k hk ↦ by
      rw [hcS, supportFinset_prodDFT_twoPointDiffProd,
        cubeCount_finOne_zmodThree_erase_zero hk]
      simp)
  have htarget :
      (#(Function.supportFinset (twoPointDiffProd 3)) : ℝ) *
          ((Function.supportFinset (prodDFT (twoPointDiffProd 3))).maxCosetCard : ℝ) /
          (Fintype.card (Fin 1 → ZMod 3) : ℝ) = (2 / 3 : ℝ) := by
    rw [card_supportFinset_twoPointDiffProd (by decide : 2 ≤ 3), hcS, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
    norm_num
  rwa [htarget] at hlim
/-- As $k \to \infty$, the Gowers $U^k$ uncertainty product for `ZMod.twoPointDiff 3` on
$\mathbb{Z}_3$ converges to $2 / 3$. -/
theorem tendsto_twoPointDiff_three_uncertainty :
    Filter.Tendsto
      (fun k : ℕ ↦
        (#(Function.supportFinset (twoPointDiff 3)) : ℝ) *
          AddCommGroup.gowersNorm k
            ((({1, 2} : Finset (ZMod 3)) : Set (ZMod 3)).indicator (1 : ZMod 3 → ℂ)) ^
            ((2 : ℝ) ^ k / ((k : ℝ) + 1)))
      Filter.atTop (𝓝 (2 / 3 : ℝ)) := by
  refine tendsto_twoPointDiffProd_three_uncertainty.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  rw [twoPointDiffProd_three_uncertainty_eq hk, twoPointDiff_three_uncertainty_eq hk]
/-- **Refutation of the Gowers $U^k$ uncertainty conjecture at every order $k \ge 6$**, witnessed
by $f = \delta_0 - \delta_1$ on $\mathbb{Z}_3$. -/
theorem not_gowersUncertaintyConjectureAt_of_six_le {k : ℕ} (hk : 6 ≤ k) :
    ¬ GowersUncertaintyConjectureAt k := by
  intro hconj
  rw [gowersUncertaintyConjectureAt_def, hasGowersUncertaintyExponent_def] at hconj
  have hle := hconj (by decide : 2 ≤ 3) (by decide : 1 ≤ 1) (twoPointDiffProd 3)
    (twoPointDiffProd_ne_zero (by decide : 2 ≤ 3))
  have hlt := (twoPointDiffProd_three_uncertainty_lt_one_iff (by omega : 2 ≤ k)).mpr hk
  linarith
/-- **Refutation of the global higher-order Gowers $U^k$ uncertainty conjecture**. -/
theorem not_gowersUncertaintyConjecture : ¬ GowersUncertaintyConjecture := by
  intro hconj; rw [gowersUncertaintyConjecture_def] at hconj
  exact not_gowersUncertaintyConjectureAt_of_six_le (le_refl 6) (hconj (by decide : 2 ≤ 6))
/-- **Main $\mathbb{Z}_3$ counterexample theorem**: for $N = 3$, $d = 1$, and
$f = \delta_0 - \delta_1$, the physical support is $E = \{0, 1\}$, the Fourier support is
$\Sigma = \{1, 2\}$, $|E| \cdot \|1_\Sigma\|_{U^k}^{2^k / (k + 1)} =
\frac{2}{3}(2(k + 1))^{1 / (k + 1)}$ for every $k \ge 2$, this value is $< 1$ iff $k \ge 6$,
strictly decreases for $k \ge 2$, tends to $2 / 3$ as $k \to \infty$, and refutes the Gowers $U^k$
uncertainty conjecture for every $k \ge 6$. -/
theorem counterexample_zmod_three_main :
    (Function.supportFinset (twoPointDiffProd 3)).map
      (finOneAddEquiv 3 : (Fin 1 → ZMod 3) ≃ ZMod 3).toEmbedding = {0, 1} ∧
    (Function.supportFinset (prodDFT (twoPointDiffProd 3))).map
      (finOneAddEquiv 3 : (Fin 1 → ZMod 3) ≃ ZMod 3).toEmbedding = {1, 2} ∧
    (∀ k : ℕ, 2 ≤ k →
      (#(Function.supportFinset (twoPointDiffProd 3)) : ℝ) *
        AddCommGroup.gowersNorm k
          ((Function.supportFinset (prodDFT (twoPointDiffProd 3)) :
            Set (Fin 1 → ZMod 3)).indicator (1 : (Fin 1 → ZMod 3) → ℂ)) ^
          ((2 : ℝ) ^ k / ((k : ℝ) + 1)) =
        (2 / 3 : ℝ) * (2 * ((k : ℝ) + 1)) ^ ((1 : ℝ) / ((k : ℝ) + 1))) ∧
    (∀ k : ℕ, 2 ≤ k →
      ((#(Function.supportFinset (twoPointDiffProd 3)) : ℝ) *
        AddCommGroup.gowersNorm k
          ((Function.supportFinset (prodDFT (twoPointDiffProd 3)) :
            Set (Fin 1 → ZMod 3)).indicator (1 : (Fin 1 → ZMod 3) → ℂ)) ^
          ((2 : ℝ) ^ k / ((k : ℝ) + 1)) < 1 ↔ 6 ≤ k)) ∧
    StrictAntiOn
      (fun k : ℕ ↦
        (#(Function.supportFinset (twoPointDiffProd 3)) : ℝ) *
          AddCommGroup.gowersNorm k
            ((Function.supportFinset (prodDFT (twoPointDiffProd 3)) :
              Set (Fin 1 → ZMod 3)).indicator (1 : (Fin 1 → ZMod 3) → ℂ)) ^
            ((2 : ℝ) ^ k / ((k : ℝ) + 1)))
      (Set.Ici 2) ∧
    Filter.Tendsto
      (fun k : ℕ ↦
        (#(Function.supportFinset (twoPointDiffProd 3)) : ℝ) *
          AddCommGroup.gowersNorm k
            ((Function.supportFinset (prodDFT (twoPointDiffProd 3)) :
              Set (Fin 1 → ZMod 3)).indicator (1 : (Fin 1 → ZMod 3) → ℂ)) ^
            ((2 : ℝ) ^ k / ((k : ℝ) + 1)))
      Filter.atTop (𝓝 (2 / 3 : ℝ)) ∧
    (∀ k : ℕ, 6 ≤ k → ¬ GowersUncertaintyConjectureAt k) :=
  ⟨map_finOneAddEquiv_supportFinset_twoPointDiffProd_three,
    map_finOneAddEquiv_supportFinset_prodDFT_twoPointDiffProd_three,
    fun _ hk ↦ twoPointDiffProd_three_uncertainty_eq hk,
    fun _ hk ↦ twoPointDiffProd_three_uncertainty_lt_one_iff hk,
    strictAntiOn_twoPointDiffProd_three_uncertainty,
    tendsto_twoPointDiffProd_three_uncertainty,
    fun _ hk ↦ not_gowersUncertaintyConjectureAt_of_six_le hk⟩
end MainCounterexampleZModThree

/-! ### Numerical Cube-Count Table, Low-Order Survival ($2 \le k \le 5$), and $U^2$ Consistency -/

section ZModThreeTableAndRemark
/-- Tabulated combinatorial $k$-cube counts $T_k(\{1, 2\})$ on $\mathbb{Z}_3$ at
$k \in \{2, 3, 4, 5, 6, 7, 8, 10\}$. -/
theorem cubeCount_zmodThree_one_two_table :
    ({1, 2} : Finset (ZMod 3)).cubeCount 2 = 6 ∧
    ({1, 2} : Finset (ZMod 3)).cubeCount 3 = 8 ∧
    ({1, 2} : Finset (ZMod 3)).cubeCount 4 = 10 ∧
    ({1, 2} : Finset (ZMod 3)).cubeCount 5 = 12 ∧
    ({1, 2} : Finset (ZMod 3)).cubeCount 6 = 14 ∧
    ({1, 2} : Finset (ZMod 3)).cubeCount 7 = 16 ∧
    ({1, 2} : Finset (ZMod 3)).cubeCount 8 = 18 ∧
    ({1, 2} : Finset (ZMod 3)).cubeCount 10 = 22 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact cubeCount_zmodThree_one_two (by decide)
/-- For every $2 \le k \le 5$, $\frac{2}{3}(2(k + 1))^{1 / (k + 1)} > 1$. -/
theorem one_lt_two_div_three_mul_rpow_of_le_five {k : ℕ} (hk2 : 2 ≤ k) (hk5 : k ≤ 5) :
    1 < (2 / 3 : ℝ) * (2 * ((k : ℝ) + 1)) ^ ((1 : ℝ) / ((k : ℝ) + 1)) := by
  let n : ℕ := k + 1
  have hn_ne : n ≠ 0 := by omega
  have hnR_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
  have hbase_nonneg : 0 ≤ 2 * (n : ℝ) := by positivity
  have hrpow_nonneg : 0 ≤ (2 * (n : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) := Real.rpow_nonneg hbase_nonneg _
  have hpow : (3 / 2 : ℝ) ^ n < 2 * (n : ℝ) := by
    change (3 / 2 : ℝ) ^ (k + 1) < 2 * ((k + 1 : ℕ) : ℝ)
    interval_cases k <;> norm_num
  have hrpow : (3 / 2 : ℝ) < (2 * (n : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) := by
    rw [← pow_lt_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hrpow_nonneg hn_ne,
      ← Real.rpow_natCast ((2 * (n : ℝ)) ^ ((1 : ℝ) / (n : ℝ))) n, ← Real.rpow_mul hbase_nonneg,
      one_div_mul_cancel hnR_ne, Real.rpow_one]
    exact hpow
  rw [show ((k : ℝ) + 1) = (n : ℝ) by simp [n]]; linarith
/-- For every $2 \le k \le 5$, the signal `ZMod.twoPointDiffProd 3` satisfies the strict inequality
$1 < |E| \cdot \|1_\Sigma\|_{U^k}^{2^k / (k + 1)}$. -/
theorem one_lt_twoPointDiffProd_three_uncertainty_of_le_five {k : ℕ} (hk2 : 2 ≤ k) (hk5 : k ≤ 5) :
    1 < (#(Function.supportFinset (twoPointDiffProd 3)) : ℝ) *
      AddCommGroup.gowersNorm k
        ((Function.supportFinset (prodDFT (twoPointDiffProd 3)) :
          Set (Fin 1 → ZMod 3)).indicator (1 : (Fin 1 → ZMod 3) → ℂ)) ^
        ((2 : ℝ) ^ k / ((k : ℝ) + 1)) := by
  rw [twoPointDiffProd_three_uncertainty_eq hk2]
  exact one_lt_two_div_three_mul_rpow_of_le_five hk2 hk5
/-- For every $2 \le k \le 5$, the signal `ZMod.twoPointDiff 3` on $\mathbb{Z}_3$ satisfies
$1 < |E| \cdot \|1_{\{1, 2\}}\|_{U^k}^{2^k / (k + 1)}$. -/
theorem one_lt_twoPointDiff_three_uncertainty_of_le_five {k : ℕ} (hk2 : 2 ≤ k) (hk5 : k ≤ 5) :
    1 < (#(Function.supportFinset (twoPointDiff 3)) : ℝ) *
      AddCommGroup.gowersNorm k
        ((({1, 2} : Finset (ZMod 3)) : Set (ZMod 3)).indicator (1 : ZMod 3 → ℂ)) ^
        ((2 : ℝ) ^ k / ((k : ℝ) + 1)) := by
  rw [twoPointDiff_three_uncertainty_eq hk2]
  exact one_lt_two_div_three_mul_rpow_of_le_five hk2 hk5
/-- Exact additive energy $\Lambda_2(\{1, 2\}) = 6$ of $\Sigma = \{1, 2\} \subseteq \mathbb{Z}_3$.
-/
theorem addEnergy_zmodThree_one_two :
    Finset.addEnergy ({1, 2} : Finset (ZMod 3)) {1, 2} = 6 := by decide
/-- Strict additive-energy uncertainty margin $3 < 2 \cdot 6^{1 / 3}$ at $k = 2$ on
$\mathbb{Z}_3$. -/
theorem three_lt_two_mul_six_rpow_one_third :
    (3 : ℝ) < 2 * (6 : ℝ) ^ ((1 : ℝ) / 3) := by
  have h1 := one_lt_two_div_three_mul_rpow_of_le_five (by decide : 2 ≤ 2) (by decide : 2 ≤ 5)
  have hnorm : (2 * (((2 : ℕ) : ℝ) + 1)) ^ ((1 : ℝ) / (((2 : ℕ) : ℝ) + 1)) =
      (6 : ℝ) ^ ((1 : ℝ) / 3) := by norm_num
  rw [hnorm] at h1; linarith
/-- Consistency of the $k = 2$ evaluation $\frac{2}{3} \cdot 6^{1/3}$ with the additive energy
uncertainty principle $|E| \cdot \Lambda_2(\Sigma)^{1/3} > 3$ for $\delta_0 - \delta_1$ on
$\mathbb{Z}_3$. -/
theorem twoPointDiffProd_three_u2_remark :
    Finset.addEnergy (Function.supportFinset (prodDFT (twoPointDiffProd 3)))
      (Function.supportFinset (prodDFT (twoPointDiffProd 3))) = 6 ∧
    #(Function.supportFinset (twoPointDiffProd 3)) = 2 ∧
    (3 : ℝ) < (#(Function.supportFinset (twoPointDiffProd 3)) : ℝ) *
      (Finset.addEnergy (Function.supportFinset (prodDFT (twoPointDiffProd 3)))
        (Function.supportFinset (prodDFT (twoPointDiffProd 3))) : ℝ) ^ ((1 : ℝ) / 3) := by
  have henergy : Finset.addEnergy (Function.supportFinset (prodDFT (twoPointDiffProd 3)))
      (Function.supportFinset (prodDFT (twoPointDiffProd 3))) = 6 := by
    rw [← Finset.cubeCount_two_eq_addEnergy, supportFinset_prodDFT_twoPointDiffProd,
      cubeCount_finOne_zmodThree_erase_zero (by decide : 1 ≤ 2)]
  have hcard : #(Function.supportFinset (twoPointDiffProd 3)) = 2 :=
    card_supportFinset_twoPointDiffProd (by decide : 2 ≤ 3)
  refine ⟨henergy, hcard, ?_⟩
  rw [hcard, henergy]; simpa using three_lt_two_mul_six_rpow_one_third
end ZModThreeTableAndRemark

end Papers.arxiv_2609_06531
