module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "$B_h$-sets and
   perturbations in normed vector spaces", arXiv:2609.09249, https://arxiv.org/abs/2609.09249.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Papers.arxiv_2609_09249.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# $B_h$-Set Perturbation Theorems, Cardinality Characterizations, and Witnesses

This module formalizes the existence, infinitude, and exact uncountability characterizations of
arbitrarily small $B_h$-sets and $\varepsilon$-perturbations of subsets $A$ with positive sumset
separation $\Delta_{hA} > 0$ in normed vector spaces over characteristic-zero normed fields, for
Melvyn B. Nathanson's note *"$B_h$-sets and perturbations in normed vector spaces"*
(`arXiv:2609.09249`), under standard Lean axioms.

We establish base-$g$ and rational $g$-adic $B_h$-family lemmas together with a norm-lacunary
$B_h$-criterion over arbitrary characteristic-zero nontrivially normed fields (handling both
Archimedean and non-Archimedean norms uniformly). We then prove the exact cardinality dichotomy for
`smallBhSets` and `bhPerturbations` across finite and countably infinite index sets, deduce
uncountability over complete scalar fields (including $\mathbf{R}$, $\mathbf{C}$, and
$\mathbf{Q}_p$) and unconditional infinitude over all characteristic-zero normed vector spaces, and
construct finite-over-$\mathbf{Q}$ and $p$-adic $g$-adic scaling counterexamples alongside
multi-dimensional countably infinite non-$B_h$ perturbation witnesses.

## Main declarations

* `Papers.arxiv_2609_09249.isIndexedBhFamily_nat_pow`,
  `Papers.arxiv_2609_09249.isIndexedBhFamily_rat_inv_pow`,
  `Papers.arxiv_2609_09249.isIndexedBhFamily_of_lacunary_norm`,
  `Papers.arxiv_2609_09249.exists_norm_lt_isIndexedBhFamily`: base-$g$, rational $g$-adic, and
  norm-lacunary $B_h$-families over characteristic-zero nontrivially normed fields.
* `Papers.arxiv_2609_09249.not_countable_of_complete_normedSpace`: uncountability of every
  nontrivial normed vector space over a complete nontrivially normed field.
* `Papers.arxiv_2609_09249.not_countable_smallBhSets_iff`,
  `not_countable_smallBhSets_of_infinite`, `not_countable_smallBhSets_of_not_countable`,
  `not_countable_smallBhSets_of_completeSpace`, `infinite_smallBhSets`, `nonempty_smallBhSets`,
  `countable_smallBhSets_of_finite`: cardinality dichotomy and infinitude of `smallBhSets I X h ε`.
* `Papers.arxiv_2609_09249.isIndexedBhFamily_add_of_minPairDist_pos`,
  `Papers.arxiv_2609_09249.range_eq_of_range_add_eq_of_minPairDist_pos`,
  `Papers.arxiv_2609_09249.not_countable_bhPerturbations_iff`,
  `not_countable_bhPerturbations_of_infinite`, `not_countable_bhPerturbations_of_not_countable`,
  `not_countable_bhPerturbations_of_completeSpace`, `infinite_bhPerturbations`,
  `nonempty_bhPerturbations`, `exists_isAddSidonOfOrder_perturbation_of_countable`,
  `not_countable_bhPerturbations_finite_of_completeSpace`: $B_h$-stability and perturbations under
  $\Delta_{hA} > 0$.
* `Papers.arxiv_2609_09249.countable_smallBhSets_rat_fin`,
  `Papers.arxiv_2609_09249.exists_rat_fin_not_uncountable_bhPerturbations`,
  `Papers.arxiv_2609_09249.padic_inv_pow_smul_notMem_smallBhSets`,
  `Papers.arxiv_2609_09249.exists_infinite_nonBh_euclidean_uncountable_bhPerturbations`:
  finite-index rational and $p$-adic $g$-adic scaling counterexamples, plus a countably infinite
  non-$B_h$ witness in $\mathbf{R}^2$.

## Source correspondence

Compiled lines 91–100 and 153–269 of `Perturbations_in_normed_vector_spaces.tex`
(`arXiv:2609.09249`):
* Lines 91–100 (Abstract existential perturbation statement): `nonempty_bhPerturbations`,
  `exists_isAddSidonOfOrder_perturbation_of_countable`.
* Lines 153–188 ($g$-adic $B_h$-families and small $B_h$-sets in $X \neq \{0\}$):
  `isIndexedBhFamily_rat_inv_pow`, `isIndexedBhFamily_of_lacunary_norm`,
  `exists_norm_lt_isIndexedBhFamily`, `not_countable_smallBhSets_iff`,
  `not_countable_smallBhSets_of_infinite`, `not_countable_smallBhSets_of_not_countable`,
  `not_countable_smallBhSets_of_completeSpace`, `infinite_smallBhSets`, `nonempty_smallBhSets`,
  `countable_smallBhSets_rat_fin`, `padic_inv_pow_smul_notMem_smallBhSets`.
* Lines 207–269 ($B_h$-perturbations under $\Delta_{hA} > 0$):
  `isIndexedBhFamily_add_of_minPairDist_pos`, `range_eq_of_range_add_eq_of_minPairDist_pos`,
  `not_countable_bhPerturbations_iff`, `not_countable_bhPerturbations_of_infinite`,
  `not_countable_bhPerturbations_of_not_countable`,
  `not_countable_bhPerturbations_of_completeSpace`, `infinite_bhPerturbations`,
  `nonempty_bhPerturbations`, `not_countable_bhPerturbations_finite_of_completeSpace`.

## Formalization Notes

* **Finite index sets over countable normed vector spaces** (compiled lines 108, 153–188, and
  207–213 of `arXiv:2609.09249`): when $I = \{1, \ldots, k\}$ is finite and $X$ is countable (e.g.
  $X = \mathbf{Q}$ over $\mathbf{F} = \mathbf{Q}$), restrictions of infinite sequences to $I$ lie
  in $\mathbf{N}^k$ and `smallBhSets I X h ε` and `bhPerturbations a h ε` are countably infinite
  rather than uncountable (`countable_smallBhSets_rat_fin`,
  `exists_rat_fin_not_uncountable_bhPerturbations`). Uncountability holds if and only if $I$ is
  infinite or $X$ is uncountable (`not_countable_smallBhSets_iff`,
  `not_countable_bhPerturbations_iff`), while infinitude holds unconditionally
  (`infinite_smallBhSets`, `infinite_bhPerturbations`).
* **Non-Archimedean scalar norms and unit vectors** (compiled lines 171–186 of
  `arXiv:2609.09249`): in non-Archimedean characteristic-zero normed fields such as $\mathbf{Q}_p$
  or $\mathbf{Q}((t))$, $|1 / g^j| \ge 1$ (`padic_inv_pow_smul_notMem_smallBhSets`) and unit-norm
  vectors need not exist in $X \neq \{0\}$. Using lacunary powers $\pi^{j_i}$ of
  $\pi \in \mathbf{F}$ with $0 < |\pi| < 1$ scaled against any $v \in X \setminus \{0\}$
  (`isIndexedBhFamily_of_lacunary_norm`, `exists_norm_lt_isIndexedBhFamily`) yields small
  $B_h$-families over every characteristic-zero nontrivially normed field.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2609_09249

/-- Rewriting `evalLinearComb a m` over any superset `S` of `m.support`. -/
private theorem evalLinearComb_eq_sum_of_subset {I X : Type*} [AddCommMonoid X] (a : I → X)
    {m : I →₀ ℕ} {S : Finset I} (hsub : m.support ⊆ S) :
    evalLinearComb a m = ∑ i ∈ S, m i • a i := by
  rw [evalLinearComb_def]
  exact Finsupp.sum_of_support_subset m hsub (fun i k ↦ k • a i) fun i _ ↦ zero_nsmul (a i)

/-- Rewriting the total weight of `m : I →₀ ℕ` over any superset `S` of `m.support`. -/
private theorem sum_apply_eq_of_subset {I : Type*} {m : I →₀ ℕ} {S : Finset I}
    (hsub : m.support ⊆ S) : ∑ i ∈ S, m i = m.sum (fun _ k ↦ k) :=
  (Finsupp.sum_of_support_subset m hsub (fun _ k ↦ k) fun _ _ ↦ rfl).symm

/-! ### Base-$g$ and Rational $g$-Adic $B_h$-Families -/

section GAdicBh

/-- Any base-$g$ polynomial with digits strictly below $g$ on `Finset.range M` is strictly less
than $g^M$. -/
private theorem nat_sum_mul_pow_lt {g M : ℕ} {f : ℕ → ℕ} (hf : ∀ k < M, f k < g) :
    ∑ k ∈ Finset.range M, f k * g ^ k < g ^ M := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hlt := ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
    calc
      ∑ k ∈ Finset.range n, f k * g ^ k + f n * g ^ n
          < g ^ n + f n * g ^ n := Nat.add_lt_add_right hlt _
      _ = (f n + 1) * g ^ n := by ring
      _ ≤ g * g ^ n := Nat.mul_le_mul_right (g ^ n) (hf n (Nat.lt_succ_self n))

/-- Top-digit comparison helper for base-$g$ polynomials. -/
private theorem not_lt_top_of_nat_sum_mul_pow_eq {g n : ℕ} {f₁ f₂ : ℕ → ℕ}
    (hf₁ : ∀ k < n, f₁ k < g) (hlt : f₁ n < f₂ n)
    (heq : ∑ k ∈ Finset.range n, f₁ k * g ^ k + f₁ n * g ^ n =
      ∑ k ∈ Finset.range n, f₂ k * g ^ k + f₂ n * g ^ n) : False := by
  refine (?_ : ∑ k ∈ Finset.range n, f₁ k * g ^ k + f₁ n * g ^ n <
    ∑ k ∈ Finset.range n, f₂ k * g ^ k + f₂ n * g ^ n).ne heq
  calc
    ∑ k ∈ Finset.range n, f₁ k * g ^ k + f₁ n * g ^ n
        < g ^ n + f₁ n * g ^ n := Nat.add_lt_add_right (nat_sum_mul_pow_lt hf₁) _
    _ = (f₁ n + 1) * g ^ n := by ring
    _ ≤ f₂ n * g ^ n := Nat.mul_le_mul_right (g ^ n) hlt
    _ ≤ ∑ k ∈ Finset.range n, f₂ k * g ^ k + f₂ n * g ^ n := Nat.le_add_left _ _

/-- Uniqueness of base-$g$ digits strictly below $g$ on `Finset.range M`. -/
private theorem eq_of_nat_sum_mul_pow_eq {g M : ℕ} {f₁ f₂ : ℕ → ℕ}
    (hf₁ : ∀ k < M, f₁ k < g) (hf₂ : ∀ k < M, f₂ k < g)
    (heq : ∑ k ∈ Finset.range M, f₁ k * g ^ k = ∑ k ∈ Finset.range M, f₂ k * g ^ k) :
    ∀ k < M, f₁ k = f₂ k := by
  induction M with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at heq
    have htop : f₁ n = f₂ n := by
      rcases lt_trichotomy (f₁ n) (f₂ n) with hlt | hEq | hgt
      · exact False.elim (not_lt_top_of_nat_sum_mul_pow_eq
          (fun k hk ↦ hf₁ k (Nat.lt_succ_of_lt hk)) hlt heq)
      · exact hEq
      · exact False.elim (not_lt_top_of_nat_sum_mul_pow_eq
          (fun k hk ↦ hf₂ k (Nat.lt_succ_of_lt hk)) hgt heq.symm)
    rw [htop] at heq
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkn | rfl
    · exact ih (fun j hj ↦ hf₁ j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hf₂ j (Nat.lt_succ_of_lt hj)) (Nat.add_right_cancel heq) k hkn
    · exact htop

/-- Common `Finset.range` bound for the supports of two finitely supported maps on `ℕ`. -/
private theorem support_subset_range_sup (m₁ m₂ : ℕ →₀ ℕ) :
    ∃ N : ℕ, m₁.support ⊆ Finset.range (N + 1) ∧ m₂.support ⊆ Finset.range (N + 1) :=
  ⟨(m₁.support ∪ m₂.support).sup id,
    fun _ hi ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_left _ hi))),
    fun _ hi ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_right _ hi)))⟩

/-- For every natural base $g \ge h + 1$, the geometric sequence $n \mapsto g^n$ in $\mathbf{N}$ is
an indexed $B_h$-family. -/
theorem isIndexedBhFamily_nat_pow {g h : ℕ} (hg : h + 1 ≤ g) :
    IsIndexedBhFamily (fun n : ℕ ↦ g ^ n) h := by
  rw [isIndexedBhFamily_iff_eq_of_evalLinearComb_eq]
  intro m₁ hm₁ m₂ hm₂ heq
  obtain ⟨N, hsub₁, hsub₂⟩ := support_subset_range_sup m₁ m₂
  rw [evalLinearComb_eq_sum_of_subset _ hsub₁, evalLinearComb_eq_sum_of_subset _ hsub₂] at heq
  have hdigits := eq_of_nat_sum_mul_pow_eq (g := g)
    (fun k _ ↦ Nat.lt_of_le_of_lt (apply_le_of_mem_coeffMultisets hm₁ k) (by omega))
    (fun k _ ↦ Nat.lt_of_le_of_lt (apply_le_of_mem_coeffMultisets hm₂ k) (by omega))
    (by simpa only [smul_eq_mul] using heq)
  ext i
  by_cases hi : i < N + 1
  · exact hdigits i hi
  · rw [Finsupp.notMem_support_iff.mp fun hm ↦ hi (Finset.mem_range.mp (hsub₁ hm)),
      Finsupp.notMem_support_iff.mp fun hm ↦ hi (Finset.mem_range.mp (hsub₂ hm))]

/-- Clearing denominators of a $g$-adic reciprocal linear combination in $\mathbf{Q}$ converts it
into a reflected base-$g$ polynomial sum in $\mathbf{N}$. -/
private theorem evalLinearComb_rat_inv_pow_mul_pow {g N : ℕ} (hg : 1 ≤ g) {m : ℕ →₀ ℕ}
    (hsub : m.support ⊆ Finset.range (N + 1)) :
    evalLinearComb (fun n : ℕ ↦ ((g : ℚ) ^ (n + 1))⁻¹) m * (g : ℚ) ^ (N + 1) =
      ((∑ k ∈ Finset.range (N + 1), m (N - k) * g ^ k : ℕ) : ℚ) := by
  have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [evalLinearComb_eq_sum_of_subset _ hsub, Finset.sum_mul]
  have hterm :
      ∑ i ∈ Finset.range (N + 1), (m i • ((g : ℚ) ^ (i + 1))⁻¹) * (g : ℚ) ^ (N + 1) =
        ∑ i ∈ Finset.range (N + 1), ((m i * g ^ (N - i) : ℕ) : ℚ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [nsmul_eq_mul, mul_assoc, show N + 1 = (i + 1) + (N - i) by omega,
      pow_add (g : ℚ) (i + 1) (N - i), inv_mul_cancel_left₀ (pow_ne_zero _ hg_ne),
      Nat.cast_mul, Nat.cast_pow]
  rw [hterm, Nat.cast_sum,
    ← Finset.sum_range_reflect (fun k ↦ ((m (N - k) * g ^ k : ℕ) : ℚ)) (N + 1)]
  simp only [Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- For every integer base $g \ge h + 1$, the rational $g$-adic sequence
$n \mapsto (g^{n + 1})^{-1}$ in $\mathbf{Q}$ is an indexed $B_h$-family. -/
theorem isIndexedBhFamily_rat_inv_pow {g h : ℕ} (hg : h + 1 ≤ g) :
    IsIndexedBhFamily (fun n : ℕ ↦ ((g : ℚ) ^ (n + 1))⁻¹) h := by
  rw [isIndexedBhFamily_iff_eq_of_evalLinearComb_eq]
  intro m₁ hm₁ m₂ hm₂ heq
  obtain ⟨N, hsub₁, hsub₂⟩ := support_subset_range_sup m₁ m₂
  have hmul := congrArg (· * (g : ℚ) ^ (N + 1)) heq
  rw [evalLinearComb_rat_inv_pow_mul_pow (by omega) hsub₁,
    evalLinearComb_rat_inv_pow_mul_pow (by omega) hsub₂] at hmul
  have hdigits := eq_of_nat_sum_mul_pow_eq (g := g)
    (fun k _ ↦ Nat.lt_of_le_of_lt (apply_le_of_mem_coeffMultisets hm₁ (N - k)) (by omega))
    (fun k _ ↦ Nat.lt_of_le_of_lt (apply_le_of_mem_coeffMultisets hm₂ (N - k)) (by omega))
    (Nat.cast_injective hmul)
  ext i
  by_cases hi : i < N + 1
  · have hsub_eq := hdigits (N - i) (by omega)
    rwa [Nat.sub_sub_self (by omega)] at hsub_eq
  · rw [Finsupp.notMem_support_iff.mp fun hm ↦ hi (Finset.mem_range.mp (hsub₁ hm)),
      Finsupp.notMem_support_iff.mp fun hm ↦ hi (Finset.mem_range.mp (hsub₂ hm))]

end GAdicBh

/-! ### Universal Lacunary Norm $B_h$-Criterion Over Normed Fields -/

section LacunaryBh

/-- Monotonicity of norms along a sequence satisfying `‖s (n + 1)‖ ≤ c * ‖s n‖` with `c ≤ 1`. -/
private theorem norm_le_of_step_le_one {𝔽 : Type*} [SeminormedRing 𝔽] {s : ℕ → 𝔽} {c : ℝ}
    (hc_le_one : c ≤ 1) (hs_step : ∀ n : ℕ, ‖s (n + 1)‖ ≤ c * ‖s n‖) {a b : ℕ} (hab : a ≤ b) :
    ‖s b‖ ≤ ‖s a‖ := by
  induction hab with
  | refl => exact le_rfl
  | @step k _ ih =>
    exact (hs_step k).trans ((mul_le_of_le_one_left (norm_nonneg _) hc_le_one).trans ih)

/-- Asymmetric contradiction step for `isIndexedBhFamily_of_lacunary_norm` when `m₂ n₀ < m₁ n₀` at
the first index `n₀` where `m₁` and `m₂` differ. -/
private theorem false_of_lacunary_evalLinearComb_eq_of_lt {𝔽 : Type*} [NormedField 𝔽]
    {s : ℕ → 𝔽} {h : ℕ} (hs_ne : ∀ n : ℕ, s n ≠ 0) {c : ℝ} (hc_le_one : c ≤ 1)
    (hc_gap : ∀ d : ℕ, 1 ≤ d → d ≤ h → 2 * (h : ℝ) * c < ‖(d : 𝔽)‖)
    (hs_step : ∀ n : ℕ, ‖s (n + 1)‖ ≤ c * ‖s n‖) {m₁ m₂ : ℕ →₀ ℕ}
    (hm₁ : m₁ ∈ coeffMultisets h ℕ) (hm₂ : m₂ ∈ coeffMultisets h ℕ)
    (heq : evalLinearComb s m₁ = evalLinearComb s m₂) {n₀ : ℕ}
    (hpre : ∀ k < n₀, m₁ k = m₂ k) (hlt : m₂ n₀ < m₁ n₀) : False := by
  have hc_nonneg : 0 ≤ c :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (s 1)).trans (hs_step 0)) (norm_pos_iff.mpr (hs_ne 0))
  let d : ℕ := m₁ n₀ - m₂ n₀
  have hm₁_le : m₁ n₀ ≤ h := apply_le_of_mem_coeffMultisets hm₁ n₀
  let S : Finset ℕ := m₁.support ∪ m₂.support
  let T : Finset ℕ := S.filter (n₀ < ·)
  have hn₀_mem : n₀ ∈ S := Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr (by omega))
  rw [evalLinearComb_eq_sum_of_subset s Finset.subset_union_left,
    evalLinearComb_eq_sum_of_subset s Finset.subset_union_right] at heq
  have hsub_zero : ∑ i ∈ S, (m₁ i • s i - m₂ i • s i) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]; exact heq
  rw [← Finset.add_sum_erase _ _ hn₀_mem] at hsub_zero
  have herase_eq :
      ∑ i ∈ S.erase n₀, (m₁ i • s i - m₂ i • s i) = ∑ i ∈ T, (m₁ i • s i - m₂ i • s i) := by
    refine (Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hnotT ↦ ?_)).symm
    · exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hi).2.ne', (Finset.mem_filter.mp hi).1⟩
    · obtain ⟨hne_i, hmemS⟩ := Finset.mem_erase.mp hi
      have hnot_lt : ¬ n₀ < i := fun hlt_i ↦ hnotT (Finset.mem_filter.mpr ⟨hmemS, hlt_i⟩)
      rw [hpre i (by omega), sub_self]
  have hd_head : m₁ n₀ • s n₀ - m₂ n₀ • s n₀ = d • s n₀ := by
    rw [show m₁ n₀ = m₂ n₀ + d by omega, add_nsmul, add_sub_cancel_left]
  rw [herase_eq, hd_head] at hsub_zero
  have hd_eq : d • s n₀ = -(∑ i ∈ T, (m₁ i • s i - m₂ i • s i)) :=
    eq_neg_of_add_eq_zero_left hsub_zero
  have hT_sub : T ⊆ S := Finset.filter_subset _ _
  have hweight₁ : ∑ i ∈ T, m₁ i ≤ h :=
    (Finset.sum_le_sum_of_subset hT_sub).trans_eq
      ((sum_apply_eq_of_subset Finset.subset_union_left).trans (mem_coeffMultisets_iff.mp hm₁))
  have hweight₂ : ∑ i ∈ T, m₂ i ≤ h :=
    (Finset.sum_le_sum_of_subset hT_sub).trans_eq
      ((sum_apply_eq_of_subset Finset.subset_union_right).trans (mem_coeffMultisets_iff.mp hm₂))
  have hweight_real : ∑ i ∈ T, ((m₁ i : ℝ) + (m₂ i : ℝ)) ≤ 2 * (h : ℝ) := by
    exact_mod_cast (by rw [Finset.sum_add_distrib]; omega : ∑ i ∈ T, (m₁ i + m₂ i) ≤ 2 * h)
  have hrhs : ‖-(∑ i ∈ T, (m₁ i • s i - m₂ i • s i))‖ ≤ (2 * (h : ℝ) * c) * ‖s n₀‖ := by
    rw [norm_neg]
    calc
      ‖∑ i ∈ T, (m₁ i • s i - m₂ i • s i)‖
          ≤ ∑ i ∈ T, (‖m₁ i • s i‖ + ‖m₂ i • s i‖) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sub_le _ _)
      _ ≤ ∑ i ∈ T, ((m₁ i : ℝ) + (m₂ i : ℝ)) * ‖s i‖ :=
          Finset.sum_le_sum fun i _ ↦ by rw [add_mul]; exact add_le_add norm_nsmul_le norm_nsmul_le
      _ ≤ ∑ i ∈ T, ((m₁ i : ℝ) + (m₂ i : ℝ)) * (c * ‖s n₀‖) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hle_step := norm_le_of_step_le_one hc_le_one hs_step (Finset.mem_filter.mp hi).2
          exact mul_le_mul_of_nonneg_left (hle_step.trans (hs_step n₀)) (by positivity)
      _ = (∑ i ∈ T, ((m₁ i : ℝ) + (m₂ i : ℝ))) * (c * ‖s n₀‖) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * (h : ℝ) * c) * ‖s n₀‖ := by
          have hmul :=
            mul_le_mul_of_nonneg_right hweight_real (mul_nonneg hc_nonneg (norm_nonneg (s n₀)))
          linarith
  have hcmp : ‖(d : 𝔽)‖ * ‖s n₀‖ ≤ (2 * (h : ℝ) * c) * ‖s n₀‖ := by
    have hlhs : ‖d • s n₀‖ = ‖(d : 𝔽)‖ * ‖s n₀‖ := by rw [nsmul_eq_mul, norm_mul]
    rwa [← hlhs, hd_eq]
  exact (hcmp.trans_lt (mul_lt_mul_of_pos_right (hc_gap d (by omega) (by omega))
    (norm_pos_iff.mpr (hs_ne n₀)))).false

/-- Norm-lacunary $B_h$-family criterion: in any normed field $\mathbf{F}$, if a sequence
`s : ℕ → 𝔽` of nonzero scalars decays fast enough that `‖s (n + 1)‖ ≤ c * ‖s n‖` where `c ≤ 1` and
`2 * h * c < ‖(d : 𝔽)‖` for every integer `1 ≤ d ≤ h`, then `s` is an indexed $B_h$-family. -/
theorem isIndexedBhFamily_of_lacunary_norm {𝔽 : Type*} [NormedField 𝔽] {s : ℕ → 𝔽} {h : ℕ}
    (hs_ne : ∀ n : ℕ, s n ≠ 0) {c : ℝ} (hc_le_one : c ≤ 1)
    (hc_gap : ∀ d : ℕ, 1 ≤ d → d ≤ h → 2 * (h : ℝ) * c < ‖(d : 𝔽)‖)
    (hs_step : ∀ n : ℕ, ‖s (n + 1)‖ ≤ c * ‖s n‖) :
    IsIndexedBhFamily s h := by
  classical
  rw [isIndexedBhFamily_iff_eq_of_evalLinearComb_eq]
  intro m₁ hm₁ m₂ hm₂ heq
  by_contra hne
  have hex : ∃ n : ℕ, m₁ n ≠ m₂ n := by
    by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
  let n₀ : ℕ := Nat.find hex
  have hn₀_min : ∀ k < n₀, m₁ k = m₂ k := fun k hk ↦ by
    by_contra hkne; exact Nat.find_min hex hk hkne
  rcases lt_or_gt_of_ne (Nat.find_spec hex) with hlt | hgt
  · exact false_of_lacunary_evalLinearComb_eq_of_lt hs_ne hc_le_one hc_gap hs_step hm₂ hm₁
      heq.symm (fun k hk ↦ (hn₀_min k hk).symm) hlt
  · exact false_of_lacunary_evalLinearComb_eq_of_lt hs_ne hc_le_one hc_gap hs_step hm₁ hm₂
      heq hn₀_min hgt

/-- Uniform choice of a contracting scalar `π : 𝔽` (`0 < ‖π‖ < 1`) and a positive exponent gap
`step ≥ 1` satisfying the lacunary $B_h$-gap inequality in any characteristic-zero nontrivially
normed field. -/
private theorem exists_lacunary_scalar_and_step (𝔽 : Type*) [NontriviallyNormedField 𝔽]
    [CharZero 𝔽] {h : ℕ} (hh : 1 ≤ h) :
    ∃ (π : 𝔽) (step : ℕ), π ≠ 0 ∧ 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ 1 ≤ step ∧ ‖π‖ ^ step ≤ 1 / 2 ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ h → 2 * (h : ℝ) * ‖π‖ ^ step < ‖(d : 𝔽)‖ := by
  obtain ⟨π, hπ_pos, hπ_lt_one⟩ := NormedField.exists_norm_lt_one 𝔽
  let μ : ℝ := (Finset.Icc 1 h).inf' (Finset.nonempty_Icc.mpr hh) fun d : ℕ ↦ ‖(d : 𝔽)‖
  have hμ_pos : 0 < μ := (Finset.lt_inf'_iff _).mpr fun d hd ↦
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hd).1; omega))
  let target : ℝ := min (1 / 2) (μ / (2 * (h : ℝ) + 1))
  obtain ⟨step₀, hstep₀⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < target) hπ_lt_one
  let step : ℕ := step₀ + 1
  have hpow_lt : ‖π‖ ^ step < target := by
    refine (?_ : ‖π‖ ^ step ≤ ‖π‖ ^ step₀).trans_lt hstep₀
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hπ_pos.le _) hπ_lt_one.le
  refine ⟨π, step, norm_pos_iff.mp hπ_pos, hπ_pos, hπ_lt_one, Nat.succ_pos step₀,
    (hpow_lt.trans_le (min_le_left _ _)).le, fun d hd1 hdh ↦ ?_⟩
  have hμ_le : μ ≤ ‖(d : 𝔽)‖ := Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hd1, hdh⟩)
  have hdenom_pos : (0 : ℝ) < 2 * (h : ℝ) + 1 := by positivity
  have hp : 0 ≤ ‖π‖ ^ step := pow_nonneg hπ_pos.le _
  have hmul := mul_lt_mul_of_pos_left (hpow_lt.trans_le (min_le_right _ _)) hdenom_pos
  rw [mul_div_cancel₀ μ hdenom_pos.ne'] at hmul
  linarith

/-- Construction of a strictly increasing exponent grid `G : ℕ → ℕ` satisfying `r ^ (G n) < η n`
and `G n + 1 + step ≤ G (n + 1)` for `0 < r < 1`. -/
private theorem exists_lacunary_grid {r : ℝ} (hr_pos : 0 < r) (hr_lt_one : r < 1) (step : ℕ)
    {η : ℕ → ℝ} (hη : ∀ n : ℕ, 0 < η n) :
    ∃ G : ℕ → ℕ, (∀ n : ℕ, r ^ (G n) < η n) ∧ ∀ n : ℕ, G n + 1 + step ≤ G (n + 1) := by
  classical
  have hex : ∀ n : ℕ, ∃ k : ℕ, r ^ k < η n := fun n ↦ exists_pow_lt_of_lt_one (hη n) hr_lt_one
  let k0 : ℕ → ℕ := fun n ↦ Classical.choose (hex n)
  let G : ℕ → ℕ := Nat.rec (k0 0) (fun n prev ↦ max (k0 (n + 1)) (prev + 1 + step))
  have hG_ge : ∀ n : ℕ, k0 n ≤ G n := fun n ↦ by cases n <;> [exact le_rfl; exact le_max_left _ _]
  refine ⟨G, fun n ↦ ?_, fun n ↦ le_max_right _ _⟩
  exact (pow_le_pow_of_le_one hr_pos.le hr_lt_one.le (hG_ge n)).trans_lt
    (Classical.choose_spec (hex n))

/-- Along any grid satisfying `G n + 2 ≤ G (n + 1)`, `a < b` implies `G a + 2 ≤ G b`. -/
private theorem grid_gap_of_lt {G : ℕ → ℕ} (hG : ∀ n : ℕ, G n + 2 ≤ G (n + 1)) {a b : ℕ}
    (hab : a < b) : G a + 2 ≤ G b := by
  induction hab with
  | refl => exact hG a
  | @step k _ ih => change G a + 2 ≤ G (k + 1); have hk := hG k; omega

/-- Over every characteristic-zero nontrivially normed field $\mathbf{F}$, for every integer
$h \ge 1$ and every sequence of positive real bounds `δ : ℕ → ℝ`, there exists an indexed
$B_h$-family `s : ℕ → 𝔽` of nonzero scalars with strictly decreasing norms satisfying
`‖s n‖ < δ n` for all `n : ℕ`. -/
theorem exists_norm_lt_isIndexedBhFamily {𝔽 : Type*} [NontriviallyNormedField 𝔽] [CharZero 𝔽]
    {h : ℕ} (hh : 1 ≤ h) {δ : ℕ → ℝ} (hδ : ∀ n : ℕ, 0 < δ n) :
    ∃ s : ℕ → 𝔽, IsIndexedBhFamily s h ∧ (∀ n : ℕ, s n ≠ 0) ∧
      StrictAnti (fun n : ℕ ↦ ‖s n‖) ∧ ∀ n : ℕ, ‖s n‖ < δ n := by
  obtain ⟨π, step, hπ_ne, hπ_pos, hπ_lt_one, _, hstep_half, hc_gap⟩ :=
    exists_lacunary_scalar_and_step 𝔽 hh
  obtain ⟨G, hG_bound, hG_step⟩ := exists_lacunary_grid hπ_pos hπ_lt_one step hδ
  let s : ℕ → 𝔽 := fun n ↦ π ^ (G n)
  have hs_ne : ∀ n : ℕ, s n ≠ 0 := fun _ ↦ pow_ne_zero _ hπ_ne
  have hs_step : ∀ n : ℕ, ‖s (n + 1)‖ ≤ ‖π‖ ^ step * ‖s n‖ := fun n ↦ by
    simp only [s, norm_pow]
    have hle : G n + step ≤ G (n + 1) := by have := hG_step n; omega
    exact (pow_le_pow_of_le_one hπ_pos.le hπ_lt_one.le hle).trans_eq (by rw [pow_add, mul_comm])
  have hs_bh : IsIndexedBhFamily s h :=
    isIndexedBhFamily_of_lacunary_norm hs_ne (by linarith) hc_gap hs_step
  have hG_strict : StrictMono G := strictMono_nat_of_lt_succ fun n ↦ by have := hG_step n; omega
  have hs_anti : StrictAnti (fun n : ℕ ↦ ‖s n‖) := fun _ _ hab ↦ by
    simpa only [s, norm_pow] using pow_lt_pow_right_of_lt_one₀ hπ_pos hπ_lt_one (hG_strict hab)
  exact ⟨s, hs_bh, hs_ne, hs_anti, fun n ↦ by simpa only [s, norm_pow] using hG_bound n⟩

end LacunaryBh

/-! ### Cardinality Helpers and Uncountability of Complete Normed Vector Spaces -/

section CardinalityHelpers

/-- Cantor's diagonal theorem in elementary form: `ℕ → Bool` is uncountable. -/
private theorem not_countable_nat_arrow_bool : ¬ Countable (ℕ → Bool) := by
  intro hcount
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun k ↦ !(f k k))
  have hdiag : f n n = !(f n n) := congrFun hn n
  cases hval : f n n <;> simp [hval] at hdiag

/-- Every countably infinite type admits a bijection with `ℕ`. -/
private theorem nonempty_equiv_nat_of_countable_infinite (I : Type*) [Countable I] [Infinite I] :
    Nonempty (I ≃ ℕ) := by
  obtain ⟨f, hf⟩ := exists_injective_nat I
  obtain ⟨g, hg⟩ := Function.Embedding.schroeder_bernstein hf (Infinite.natEmbedding I).injective
  exact ⟨Equiv.ofBijective g hg⟩

/-- 2-adic valuation uniqueness for `2 ^ m * (2 * n + 1)`: equal products have equal powers of
`2`. -/
private theorem eq_of_two_pow_mul_odd_eq {m₁ n₁ m₂ n₂ : ℕ}
    (heq : 2 ^ m₁ * (2 * n₁ + 1) = 2 ^ m₂ * (2 * n₂ + 1)) : m₁ = m₂ := by
  induction m₁ generalizing m₂ with
  | zero =>
    cases m₂ with
    | zero => rfl
    | succ k => rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq; omega
  | succ k ih =>
    cases m₂ with
    | zero => rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq; omega
    | succ l =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at heq
      exact congrArg Nat.succ (ih (by omega))

/-- Every nontrivial normed vector space over a complete nontrivially normed field (such as
$\mathbf{R}$, $\mathbf{C}$, or $\mathbf{Q}_p$) is uncountable. -/
theorem not_countable_of_complete_normedSpace {𝔽 X : Type*} [NontriviallyNormedField 𝔽]
    [CompleteSpace 𝔽] [NormedAddCommGroup X] [NormedSpace 𝔽 X] [Nontrivial X] :
    ¬ Countable X := by
  have hF_uncount : ¬ Countable 𝔽 := by
    intro hcount
    obtain ⟨x, y, hy⟩ := nonempty_interior_of_iUnion_of_closed (f := fun x : 𝔽 ↦ ({x} : Set 𝔽))
      (fun _ ↦ isClosed_singleton) (Set.iUnion_of_singleton 𝔽)
    rw [Set.mem_singleton_iff.mp (interior_subset hy)] at hy
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
    obtain ⟨z, hz_pos, hz_lt⟩ := NormedField.exists_norm_lt 𝔽 hr_pos
    have hmem : x + z ∈ Metric.ball x r := by rwa [Metric.mem_ball, dist_self_add_left]
    have hxz : x + z = x := Set.mem_singleton_iff.mp (hball hmem)
    exact (norm_pos_iff.mp hz_pos) (by simpa using congrArg (fun t ↦ -x + t) hxz)
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hinj : Function.Injective (fun c : 𝔽 ↦ c • v) := fun c₁ c₂ heq ↦ by
    have hsub : (c₁ - c₂) • v = 0 := by rw [sub_smul, sub_eq_zero]; exact heq
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)
  exact fun _ ↦ hF_uncount (Function.Injective.countable hinj)

/-- In any uncountable normed vector space over a nontrivially normed field, the punctured closed
unit ball `{u : X | u ≠ 0 ∧ ‖u‖ ≤ 1}` is uncountable. -/
private theorem not_countable_punctured_unitClosedBall (𝔽 : Type*) {X : Type*}
    [NontriviallyNormedField 𝔽] [NormedAddCommGroup X] [NormedSpace 𝔽 X] (hX : ¬ Countable X) :
    ¬ {u : X | u ≠ 0 ∧ ‖u‖ ≤ 1}.Countable := by
  let U : Set X := {u : X | u ≠ 0 ∧ ‖u‖ ≤ 1}
  intro hU
  obtain ⟨π, hπ_pos, hπ_lt_one⟩ := NormedField.exists_norm_lt_one 𝔽
  have hπ_ne : π ≠ 0 := norm_pos_iff.mp hπ_pos
  have hcover : (Set.univ \ ({0} : Set X)) ⊆ ⋃ n : ℕ, (fun u : X ↦ (π ^ n)⁻¹ • u) '' U := by
    intro x hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hx_pos) hπ_lt_one
    have hmemU : (π ^ n) • x ∈ U := ⟨smul_ne_zero (pow_ne_zero n hπ_ne) hx.2, by
      rw [norm_smul, norm_pow]
      exact (mul_le_mul_of_nonneg_right hn.le hx_pos.le).trans_eq (inv_mul_cancel₀ hx_pos.ne')⟩
    exact Set.mem_iUnion.mpr ⟨n, (π ^ n) • x, hmemU, inv_smul_smul₀ (pow_ne_zero n hπ_ne) x⟩
  have hdiff_count : (Set.univ \ ({0} : Set X)).Countable :=
    (Set.countable_iUnion fun n ↦ hU.image _).mono hcover
  have heq : (Set.univ : Set X) = insert (0 : X) (Set.univ \ {0}) := by
    ext x; by_cases hx : x = 0 <;> simp [hx]
  exact hX (Set.countable_univ_iff.mp (heq ▸ hdiff_count.insert 0))

end CardinalityHelpers

/-! ### Small $B_h$-Sets in Normed Vector Spaces -/

/-- Over a finite index type `I` and a countable seminormed group `X`, the family
`smallBhSets I X h ε` of `I`-indexed small $B_h$-sets is countable. -/
theorem countable_smallBhSets_of_finite {I X : Type*} [SeminormedAddCommGroup X] [Finite I]
    [Countable X] (h : ℕ) (ε : I → ℝ) :
    (smallBhSets I X h ε).Countable := by
  refine (Set.countable_range (fun w : I → X ↦ Set.range w)).mono fun W hW ↦ ?_
  obtain ⟨_, w, _, rfl, _⟩ := mem_smallBhSets_iff.mp hW
  exact ⟨w, rfl⟩

section SmallBhSets

variable {𝔽 I X : Type*} [NontriviallyNormedField 𝔽] [CharZero 𝔽]
  [NormedAddCommGroup X] [NormedSpace 𝔽 X]
include 𝔽

/-- Over a countably infinite index type `I`, every nontrivial normed vector space `X` over a
characteristic-zero nontrivially normed field contains uncountably many `B_h`-sets
`W = {w_i : i ∈ I}` (`h ≥ 2`) satisfying `‖w i‖ < ε i` for all `i : I`. -/
theorem not_countable_smallBhSets_of_infinite [Countable I] [Infinite I] [Nontrivial X]
    {h : ℕ} (hh : 2 ≤ h) {ε : I → ℝ} (hε : ∀ i : I, 0 < ε i) :
    ¬ (smallBhSets I X h ε).Countable := by
  have hh1 : 1 ≤ h := by omega
  obtain ⟨e⟩ := nonempty_equiv_nat_of_countable_infinite I
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨π, step, hπ_ne, hπ_pos, hπ_lt_one, _, hstep_half, hc_gap⟩ :=
    exists_lacunary_scalar_and_step 𝔽 hh1
  let η : ℕ → ℝ := fun n ↦ ε (e.symm n) / ‖v‖
  obtain ⟨G, hG_bound, hG_step⟩ :=
    exists_lacunary_grid hπ_pos hπ_lt_one step fun n ↦ div_pos (hε (e.symm n)) hv_pos
  have hG_gap2 : ∀ n : ℕ, G n + 2 ≤ G (n + 1) := fun n ↦ by have := hG_step n; omega
  let expOf : (ℕ → Bool) → ℕ → ℕ := fun b n ↦ G n + (b n).toNat
  let sOf : (ℕ → Bool) → ℕ → 𝔽 := fun b n ↦ π ^ (expOf b n)
  let wOf : (ℕ → Bool) → I → X := fun b i ↦ sOf b (e i) • v
  have hw_mem : ∀ b : ℕ → Bool, Set.range (wOf b) ∈ smallBhSets I X h ε := fun b ↦ by
    have hs_step : ∀ n : ℕ, ‖sOf b (n + 1)‖ ≤ ‖π‖ ^ step * ‖sOf b n‖ := fun n ↦ by
      simp only [sOf, norm_pow]
      have hb_le : (b n).toNat ≤ 1 := Bool.toNat_le (b n)
      have hle : expOf b n + step ≤ expOf b (n + 1) := by
        dsimp only [expOf]; have := hG_step n; omega
      exact (pow_le_pow_of_le_one hπ_pos.le hπ_lt_one.le hle).trans_eq (by rw [pow_add, mul_comm])
    have hs_bh : IsIndexedBhFamily (sOf b) h :=
      isIndexedBhFamily_of_lacunary_norm (fun _ ↦ pow_ne_zero _ hπ_ne) (by linarith) hc_gap hs_step
    refine range_mem_smallBhSets ((hs_bh.smul_vec hv).comp_injective e.injective) hh1 fun i ↦ ?_
    simp only [wOf, sOf, norm_smul, norm_pow]
    have hpow_lt : ‖π‖ ^ (expOf b (e i)) < η (e i) :=
      (pow_le_pow_of_le_one hπ_pos.le hπ_lt_one.le (Nat.le_add_right _ _)).trans_lt (hG_bound (e i))
    simpa only [η, e.symm_apply_apply, div_mul_cancel₀ _ hv_pos.ne'] using
      mul_lt_mul_of_pos_right hpow_lt hv_pos
  let Φ : (ℕ → Bool) → smallBhSets I X h ε := fun b ↦ ⟨Set.range (wOf b), hw_mem b⟩
  have hΦ_inj : Function.Injective Φ := by
    intro b₁ b₂ heq
    have hrange : Set.range (wOf b₁) = Set.range (wOf b₂) := congrArg Subtype.val heq
    funext n
    obtain ⟨j, hj⟩ : wOf b₁ (e.symm n) ∈ Set.range (wOf b₂) := hrange ▸ ⟨e.symm n, rfl⟩
    have hnorm : ‖π‖ ^ (expOf b₁ n) * ‖v‖ = ‖π‖ ^ (expOf b₂ (e j)) * ‖v‖ := by
      simpa only [wOf, sOf, norm_smul, norm_pow, e.apply_symm_apply] using
        congrArg Norm.norm hj.symm
    have hpow_eq := mul_right_cancel₀ hv_pos.ne' hnorm
    have hexp_eq : expOf b₁ n = expOf b₂ (e j) := by
      rcases lt_trichotomy (expOf b₁ n) (expOf b₂ (e j)) with hlt | hEq | hgt
      · exact False.elim ((pow_lt_pow_right_of_lt_one₀ hπ_pos hπ_lt_one hlt).ne hpow_eq.symm)
      · exact hEq
      · exact False.elim ((pow_lt_pow_right_of_lt_one₀ hπ_pos hπ_lt_one hgt).ne hpow_eq)
    dsimp only [expOf] at hexp_eq
    have hb₁_le : (b₁ n).toNat ≤ 1 := Bool.toNat_le (b₁ n)
    have hb₂_le : (b₂ (e j)).toNat ≤ 1 := Bool.toNat_le (b₂ (e j))
    have hnj : e j = n := by
      rcases lt_trichotomy n (e j) with hlt | hEq | hgt
      · have := grid_gap_of_lt hG_gap2 hlt; omega
      · exact hEq.symm
      · have := grid_gap_of_lt hG_gap2 hgt; omega
    rw [hnj] at hexp_eq
    have hbit : (b₁ n).toNat = (b₂ n).toNat := by omega
    cases hb1 : b₁ n <;> cases hb2 : b₂ n <;> simp [hb1, hb2] at hbit ⊢
  intro hcount
  have : Countable (smallBhSets I X h ε) := hcount.to_subtype
  exact not_countable_nat_arrow_bool (Function.Injective.countable hΦ_inj)

/-- Over an uncountable normed vector space `X` over a characteristic-zero nontrivially normed
field, `smallBhSets I X h ε` (`h ≥ 2`) is uncountable for every nonempty countable `I`. -/
theorem not_countable_smallBhSets_of_not_countable [Countable I] [Nonempty I]
    (hX : ¬ Countable X) {h : ℕ} (hh : 2 ≤ h) {ε : I → ℝ} (hε : ∀ i : I, 0 < ε i) :
    ¬ (smallBhSets I X h ε).Countable := by
  classical
  have : Nontrivial X := by
    by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot; exact hX inferInstance
  by_cases hinf : Infinite I
  · exact not_countable_smallBhSets_of_infinite (𝔽 := 𝔽) hh hε
  · have : Finite I := not_infinite_iff_finite.mp hinf
    let _ : Fintype I := Fintype.ofFinite I
    let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
    let εMin : ℝ := Finset.univ.inf' Finset.univ_nonempty ε
    have hεMin_pos : 0 < εMin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hε i
    have hh1 : 1 ≤ h := by omega
    obtain ⟨sNat, hsNat_bh, hsNat_ne, hsNat_anti, hsNat_lt⟩ :=
      exists_norm_lt_isIndexedBhFamily (𝔽 := 𝔽) hh1 (fun _ : ℕ ↦ hεMin_pos)
    let emb : I → ℕ := fun i ↦ (e i).val
    let s : I → 𝔽 := sNat ∘ emb
    have hs_bh : IsIndexedBhFamily s h :=
      hsNat_bh.comp_injective fun _ _ heq ↦ e.injective (Fin.ext heq)
    let i₀ : I := e.symm ⟨0, Fintype.card_pos⟩
    have hi₀_max : ∀ i : I, i ≠ i₀ → ‖s i‖ < ‖s i₀‖ := fun i hi ↦ by
      have hval_ne : (e i).val ≠ 0 := fun hzero ↦
        hi (e.injective (by rw [e.apply_symm_apply]; exact Fin.ext hzero))
      exact hsNat_anti (by simp only [emb, i₀, e.apply_symm_apply]; omega)
    let U : Set X := {u : X | u ≠ 0 ∧ ‖u‖ ≤ 1}
    have hu_mem : ∀ u : U, Set.range (fun i : I ↦ s i • u.1) ∈ smallBhSets I X h ε := fun u ↦ by
      refine range_mem_smallBhSets (hs_bh.smul_vec u.2.1) hh1 fun i ↦ ?_
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) u.2.2).trans_lt
        ((hsNat_lt (emb i)).trans_le (Finset.inf'_le _ (Finset.mem_univ i)))
    let Φ : U → smallBhSets I X h ε := fun u ↦ ⟨Set.range (fun i : I ↦ s i • u.1), hu_mem u⟩
    have hs_i₀_ne : s i₀ ≠ 0 := hsNat_ne (emb i₀)
    have hs_i₀_pos : 0 < ‖s i₀‖ := norm_pos_iff.mpr hs_i₀_ne
    have hnorm_le_of_subset : ∀ u₁ u₂ : U,
        Set.range (fun i : I ↦ s i • u₁.1) ⊆ Set.range (fun i : I ↦ s i • u₂.1) →
          ‖u₁.1‖ ≤ ‖u₂.1‖ := fun u₁ u₂ hsub ↦ by
      obtain ⟨j, hj⟩ := hsub ⟨i₀, rfl⟩
      have hnorm : ‖s i₀‖ * ‖u₁.1‖ = ‖s j‖ * ‖u₂.1‖ := by
        simpa only [norm_smul] using congrArg Norm.norm hj.symm
      have hsj_le : ‖s j‖ ≤ ‖s i₀‖ := if hji : j = i₀ then hji ▸ le_rfl else (hi₀_max j hji).le
      exact le_of_mul_le_mul_left
        (hnorm.trans_le (mul_le_mul_of_nonneg_right hsj_le (norm_nonneg _))) hs_i₀_pos
    have hΦ_inj : Function.Injective Φ := by
      intro u₁ u₂ heq
      have hrange : Set.range (fun i : I ↦ s i • u₁.1) = Set.range (fun i : I ↦ s i • u₂.1) :=
        congrArg Subtype.val heq
      have hu_norm_eq : ‖u₁.1‖ = ‖u₂.1‖ :=
        le_antisymm (hnorm_le_of_subset u₁ u₂ hrange.le) (hnorm_le_of_subset u₂ u₁ hrange.symm.le)
      obtain ⟨j, hj⟩ : s i₀ • u₁.1 ∈ Set.range (fun i : I ↦ s i • u₂.1) := hrange ▸ ⟨i₀, rfl⟩
      have hnorm : ‖s i₀‖ * ‖u₂.1‖ = ‖s j‖ * ‖u₂.1‖ := by
        have hraw : ‖s i₀‖ * ‖u₁.1‖ = ‖s j‖ * ‖u₂.1‖ := by
          simpa only [norm_smul] using congrArg Norm.norm hj.symm
        rwa [hu_norm_eq] at hraw
      have hs_eq : ‖s i₀‖ = ‖s j‖ := mul_right_cancel₀ (norm_pos_iff.mpr u₂.2.1).ne' hnorm
      have hj_eq : j = i₀ := by by_contra hj_ne; exact (hi₀_max j hj_ne).ne hs_eq.symm
      subst hj_eq; apply Subtype.ext; dsimp only at hj
      rw [← inv_smul_smul₀ hs_i₀_ne u₁.1, ← hj, inv_smul_smul₀ hs_i₀_ne u₂.1]
    intro hcount
    have : Countable (smallBhSets I X h ε) := hcount.to_subtype
    exact not_countable_punctured_unitClosedBall 𝔽 hX (Function.Injective.countable hΦ_inj)

/-- Exact uncountability characterization for `smallBhSets I X h ε` (`h ≥ 2`) over any nonempty
countable index type `I` and nontrivial normed vector space `X`: `smallBhSets I X h ε` is
uncountable if and only if `I` is infinite or `X` is uncountable. -/
theorem not_countable_smallBhSets_iff [Countable I] [Nonempty I] [Nontrivial X]
    {h : ℕ} (hh : 2 ≤ h) {ε : I → ℝ} (hε : ∀ i : I, 0 < ε i) :
    ¬ (smallBhSets I X h ε).Countable ↔ Infinite I ∨ ¬ Countable X := by
  refine ⟨fun hnot ↦ ?_, fun hor ↦ ?_⟩
  · by_contra hnor; push Not at hnor; obtain ⟨hfin, hX_count⟩ := hnor
    have : Finite I := hfin; have : Countable X := hX_count
    exact hnot (countable_smallBhSets_of_finite h ε)
  · exact hor.elim (fun _ ↦ not_countable_smallBhSets_of_infinite (𝔽 := 𝔽) hh hε)
      (fun hX ↦ not_countable_smallBhSets_of_not_countable (𝔽 := 𝔽) hX hh hε)

/-- Over any complete characteristic-zero nontrivially normed field $\mathbf{F}$ (including
$\mathbf{R}$, $\mathbf{C}$, and $\mathbf{Q}_p$), `smallBhSets I X h ε` (`h ≥ 2`) is uncountable for
every nonempty countable index type `I` and nontrivial normed $\mathbf{F}$-vector space `X`. -/
theorem not_countable_smallBhSets_of_completeSpace [CompleteSpace 𝔽] [Countable I] [Nonempty I]
    [Nontrivial X] {h : ℕ} (hh : 2 ≤ h) {ε : I → ℝ} (hε : ∀ i : I, 0 < ε i) :
    ¬ (smallBhSets I X h ε).Countable :=
  not_countable_smallBhSets_of_not_countable (𝔽 := 𝔽)
    (not_countable_of_complete_normedSpace (𝔽 := 𝔽)) hh hε

/-- Unconditional infinitude of `smallBhSets I X h ε` (`h ≥ 2`) over any characteristic-zero
nontrivially normed field, nontrivial normed space `X`, and nonempty countable index type `I`. -/
theorem infinite_smallBhSets [Countable I] [Nonempty I] [Nontrivial X]
    {h : ℕ} (hh : 2 ≤ h) {ε : I → ℝ} (hε : ∀ i : I, 0 < ε i) :
    (smallBhSets I X h ε).Infinite := by
  classical
  have hh1 : 1 ≤ h := by omega
  obtain ⟨e, he_inj⟩ := exists_injective_nat I
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let δ : ℕ → ℝ := fun n ↦ if hex : ∃ i : I, e i = n then ε (Classical.choose hex) / ‖v‖ else 1
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by
    dsimp only [δ]; split_ifs with hex; exacts [div_pos (hε _) hv_pos, zero_lt_one]
  have hδ_apply : ∀ i : I, δ (e i) = ε i / ‖v‖ := fun i ↦ by
    dsimp only [δ]; split_ifs with hex
    · rw [he_inj (Classical.choose_spec hex)]
    · exact False.elim (hex ⟨i, rfl⟩)
  obtain ⟨sNat, hsNat_bh, _, hsNat_anti, hsNat_lt⟩ :=
    exists_norm_lt_isIndexedBhFamily (𝔽 := 𝔽) hh1 hδ_pos
  let idx : ℕ → I → ℕ := fun m i ↦ 2 ^ m * (2 * e i + 1)
  have hidx_inj : ∀ m : ℕ, Function.Injective (idx m) := fun m _ _ heq ↦ by
    have hodd_eq := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) m) heq; exact he_inj (by omega)
  have hidx_ge : ∀ (m : ℕ) (i : I), e i ≤ idx m i := fun m i ↦
    (by omega : e i ≤ 1 * (2 * e i + 1)).trans
      (Nat.mul_le_mul_right _ (Nat.one_le_pow m 2 (by decide)))
  let wSeq : ℕ → I → X := fun m i ↦ sNat (idx m i) • v
  have hw_mem : ∀ m : ℕ, Set.range (wSeq m) ∈ smallBhSets I X h ε := fun m ↦ by
    refine range_mem_smallBhSets ((hsNat_bh.smul_vec hv).comp_injective (hidx_inj m)) hh1 fun i ↦ ?_
    simp only [wSeq, norm_smul]
    have hlt_norm : ‖sNat (idx m i)‖ < ε i / ‖v‖ :=
      (hsNat_anti.antitone (hidx_ge m i)).trans_lt ((hsNat_lt (e i)).trans_eq (hδ_apply i))
    exact (mul_lt_mul_of_pos_right hlt_norm hv_pos).trans_eq (div_mul_cancel₀ _ hv_pos.ne')
  obtain ⟨i₀⟩ := ‹Nonempty I›
  let Ψ : ℕ → smallBhSets I X h ε := fun m ↦ ⟨Set.range (wSeq m), hw_mem m⟩
  have hΨ_inj : Function.Injective Ψ := fun m₁ m₂ heq ↦ by
    have hrange : Set.range (wSeq m₁) = Set.range (wSeq m₂) := congrArg Subtype.val heq
    obtain ⟨j, hj⟩ : wSeq m₁ i₀ ∈ Set.range (wSeq m₂) := hrange ▸ ⟨i₀, rfl⟩
    have hnorm : ‖sNat (idx m₁ i₀)‖ * ‖v‖ = ‖sNat (idx m₂ j)‖ * ‖v‖ := by
      simpa only [wSeq, norm_smul] using congrArg Norm.norm hj.symm
    exact eq_of_two_pow_mul_odd_eq (hsNat_anti.injective (mul_right_cancel₀ hv_pos.ne' hnorm))
  rw [← Set.infinite_coe_iff]; exact Infinite.of_injective Ψ hΨ_inj

/-- Unconditional nonemptiness of `smallBhSets I X h ε` (`h ≥ 2`) over any characteristic-zero
nontrivially normed field and nontrivial normed vector space `X`. -/
theorem nonempty_smallBhSets [Countable I] [Nonempty I] [Nontrivial X]
    {h : ℕ} (hh : 2 ≤ h) {ε : I → ℝ} (hε : ∀ i : I, 0 < ε i) :
    (smallBhSets I X h ε).Nonempty :=
  (infinite_smallBhSets (𝔽 := 𝔽) hh hε).nonempty

end SmallBhSets

/-! ### $B_h$-Perturbations Under Positive Sumset Separation $\Delta_{hA} > 0$ -/

/-- Positive separation of `indexedSumset a h` (`1 ≤ h`) implies `Nonempty I` and `Nontrivial X`. -/
private theorem nonempty_and_nontrivial_of_minPairDist_indexedSumset_pos {I X : Type*}
    [SeminormedAddCommGroup X] {a : I → X} {h : ℕ} (hh : 1 ≤ h)
    (hΔ : 0 < minPairDist (indexedSumset a h)) : Nonempty I ∧ Nontrivial X := by
  obtain ⟨x, hx, y, _, hxy⟩ := nontrivial_of_minPairDist_pos hΔ
  obtain ⟨m, hm, _⟩ := mem_indexedSumset_iff.mp hx
  obtain ⟨i, _⟩ := support_nonempty_of_mem_coeffMultisets hh hm
  exact ⟨⟨i⟩, ⟨⟨x, y, hxy⟩⟩⟩

/-- Pointwise $B_h$-perturbation stability: if `w : I → X` is an indexed $B_h$-family (`h ≥ 2`) and
`‖w i‖ < minPairDist (indexedSumset a h) / (2 * h)` for all `i : I`, then `i ↦ a i + w i` is an
indexed $B_h$-family. -/
theorem isIndexedBhFamily_add_of_minPairDist_pos {I X : Type*} [NormedAddCommGroup X]
    {a w : I → X} {h : ℕ} (hh : 2 ≤ h) (hw : IsIndexedBhFamily w h)
    (hw_norm : ∀ i : I, ‖w i‖ < minPairDist (indexedSumset a h) / (2 * (h : ℝ))) :
    IsIndexedBhFamily (fun i ↦ a i + w i) h := by
  have hh1 : 1 ≤ h := by omega
  rw [isIndexedBhFamily_iff_eq_of_evalLinearComb_eq]
  intro m₁ hm₁ m₂ hm₂ heq
  rw [evalLinearComb_add_family, evalLinearComb_add_family] at heq
  by_cases ha_eq : evalLinearComb a m₁ = evalLinearComb a m₂
  · rw [ha_eq] at heq; exact hw.eq_of_evalLinearComb_eq hm₁ hm₂ (add_left_cancel heq)
  · exfalso
    let Δ : ℝ := minPairDist (indexedSumset a h)
    have hdiff_eq :
        evalLinearComb a m₁ - evalLinearComb a m₂ = evalLinearComb w m₂ - evalLinearComb w m₁ := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm (evalLinearComb w m₂), heq]
    have hlhs : Δ ≤ ‖evalLinearComb a m₁ - evalLinearComb a m₂‖ :=
      minPairDist_le_norm_sub (evalLinearComb_mem_indexedSumset a hm₁)
        (evalLinearComb_mem_indexedSumset a hm₂) ha_eq
    have hw₁_lt := norm_evalLinearComb_lt_of_forall_lt hh1 hm₁ hw_norm
    have hw₂_lt := norm_evalLinearComb_lt_of_forall_lt hh1 hm₂ hw_norm
    have hsimp : (h : ℝ) * (Δ / (2 * (h : ℝ))) = Δ / 2 := by
      have hh_ne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hh_ne]
    rw [hsimp] at hw₁_lt hw₂_lt
    have hrhs : ‖evalLinearComb w m₂ - evalLinearComb w m₁‖ < Δ :=
      (norm_sub_le _ _).trans_lt ((add_lt_add hw₂_lt hw₁_lt).trans_eq (add_halves Δ))
    rw [hdiff_eq] at hlhs; exact (hlhs.trans_lt hrhs).false

/-- Range-injectivity transfer: whenever `0 < minPairDist (indexedSumset a h)` (`1 ≤ h`) and two
perturbation families `w₁, w₂ : I → X` satisfy `‖wₖ i‖ < minPairDist (indexedSumset a h) / (2 * h)`,
`Set.range (fun i ↦ a i + w₁ i) = Set.range (fun i ↦ a i + w₂ i)` implies
`Set.range w₁ = Set.range w₂`. -/
theorem range_eq_of_range_add_eq_of_minPairDist_pos {I X : Type*} [NormedAddCommGroup X]
    {a w₁ w₂ : I → X} {h : ℕ} (hh : 1 ≤ h) (hΔ : 0 < minPairDist (indexedSumset a h))
    (hw₁ : ∀ i : I, ‖w₁ i‖ < minPairDist (indexedSumset a h) / (2 * (h : ℝ)))
    (hw₂ : ∀ i : I, ‖w₂ i‖ < minPairDist (indexedSumset a h) / (2 * (h : ℝ)))
    (hrange : Set.range (fun i ↦ a i + w₁ i) = Set.range (fun i ↦ a i + w₂ i)) :
    Set.range w₁ = Set.range w₂ := by
  let Δ : ℝ := minPairDist (indexedSumset a h)
  have hΔ_le_range : Δ ≤ minPairDist (Set.range a) := by
    change minPairDist (indexedSumset a h) ≤ minPairDist (Set.range a)
    rw [indexedSumset_eq_sumsetNsmul]; exact minPairDist_sumsetNsmul_le (Set.range a) hh
  have hdiv_le : Δ / (2 * (h : ℝ)) + Δ / (2 * (h : ℝ)) ≤ Δ := by
    have hh_pos : (0 : ℝ) < (h : ℝ) := by positivity
    have hsum : Δ / (2 * (h : ℝ)) + Δ / (2 * (h : ℝ)) = Δ / (h : ℝ) := by
      field_simp [hh_pos.ne']; ring
    exact hsum ▸ div_le_self hΔ.le (Nat.one_le_cast.mpr hh)
  have hsub : ∀ {u₁ u₂ : I → X},
      (∀ i : I, ‖u₁ i‖ < Δ / (2 * (h : ℝ))) → (∀ i : I, ‖u₂ i‖ < Δ / (2 * (h : ℝ))) →
      Set.range (fun i ↦ a i + u₁ i) ⊆ Set.range (fun i ↦ a i + u₂ i) →
        Set.range u₁ ⊆ Set.range u₂ := by
    rintro u₁ u₂ hu₁ hu₂ hsub_range _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hsub_range ⟨i, rfl⟩; dsimp only at hj
    have haij_eq : a i = a j := by
      by_contra hne
      have hsep : Δ ≤ ‖a i - a j‖ :=
        hΔ_le_range.trans (minPairDist_le_norm_sub ⟨i, rfl⟩ ⟨j, rfl⟩ hne)
      have hdiff : a i - a j = u₂ j - u₁ i :=
        sub_eq_sub_iff_add_eq_add.mpr (hj.symm.trans (add_comm _ _))
      exact (hsep.trans_lt (hdiff ▸ (norm_sub_le _ _).trans_lt
        ((add_lt_add (hu₂ j) (hu₁ i)).trans_le hdiv_le))).false
    rw [haij_eq] at hj; exact ⟨j, add_left_cancel hj⟩
  exact Set.Subset.antisymm (hsub hw₁ hw₂ hrange.le) (hsub hw₂ hw₁ hrange.symm.le)

/-- Injection from `smallBhSets I X h ε'` (`ε' i = min (ε i) (Δ_{hA} / (2h))`) into
`bhPerturbations a h ε`. -/
private theorem exists_injective_smallBhSets_bhPerturbations {I X : Type*} [NormedAddCommGroup X]
    {a : I → X} {h : ℕ} (hh : 2 ≤ h) (hΔ : 0 < minPairDist (indexedSumset a h)) {ε : I → ℝ}
    (hε : ∀ i : I, 0 < ε i) :
    ∃ (ε' : I → ℝ), (∀ i : I, 0 < ε' i) ∧
      ∃ f : smallBhSets I X h ε' → bhPerturbations a h ε, Function.Injective f := by
  classical
  have hh1 : 1 ≤ h := by omega
  let Δ : ℝ := minPairDist (indexedSumset a h)
  let ε' : I → ℝ := fun i ↦ min (ε i) (Δ / (2 * (h : ℝ)))
  have hε'_pos : ∀ i : I, 0 < ε' i := fun i ↦ lt_min (hε i) (div_pos hΔ (by positivity))
  have hex : ∀ W : smallBhSets I X h ε',
      ∃ w : I → X, IsIndexedBhFamily w h ∧ W.1 = Set.range w ∧ ∀ i : I, ‖w i‖ < ε' i :=
    fun W ↦ (mem_smallBhSets_iff_exists_isIndexedBhFamily hh1).mp W.2
  let wOf : smallBhSets I X h ε' → I → X := fun W ↦ Classical.choose (hex W)
  have hwOf_spec : ∀ W : smallBhSets I X h ε',
      IsIndexedBhFamily (wOf W) h ∧ W.1 = Set.range (wOf W) ∧ ∀ i : I, ‖wOf W i‖ < ε' i :=
    fun W ↦ Classical.choose_spec (hex W)
  have hpert_mem : ∀ W : smallBhSets I X h ε',
      Set.range (fun i ↦ a i + wOf W i) ∈ bhPerturbations a h ε := fun W ↦ by
    obtain ⟨hw_bh, _, hw_lt⟩ := hwOf_spec W
    have ha'_bh : IsIndexedBhFamily (fun i ↦ a i + wOf W i) h :=
      isIndexedBhFamily_add_of_minPairDist_pos hh hw_bh
        fun i ↦ (hw_lt i).trans_le (min_le_right _ _)
    refine range_mem_bhPerturbations ha'_bh hh1 fun i ↦ ?_
    rw [add_sub_cancel_left]; exact (hw_lt i).trans_le (min_le_left _ _)
  let f : smallBhSets I X h ε' → bhPerturbations a h ε :=
    fun W ↦ ⟨Set.range (fun i ↦ a i + wOf W i), hpert_mem W⟩
  refine ⟨ε', hε'_pos, f, fun W₁ W₂ heq ↦ Subtype.ext ?_⟩
  rw [(hwOf_spec W₁).2.1, (hwOf_spec W₂).2.1]
  exact range_eq_of_range_add_eq_of_minPairDist_pos hh1 hΔ
    (fun i ↦ ((hwOf_spec W₁).2.2 i).trans_le (min_le_right _ _))
    (fun i ↦ ((hwOf_spec W₂).2.2 i).trans_le (min_le_right _ _)) (congrArg Subtype.val heq)

/-- Over a finite index type `I` and countable `X`, `bhPerturbations a h ε` is countable. -/
theorem countable_bhPerturbations_of_finite {I X : Type*} [SeminormedAddCommGroup X] [Finite I]
    [Countable X] (a : I → X) (h : ℕ) (ε : I → ℝ) :
    (bhPerturbations a h ε).Countable := by
  refine (Set.countable_range (fun a' : I → X ↦ Set.range a')).mono fun A' hA' ↦ ?_
  obtain ⟨a', _, rfl, _⟩ := isPerturbation_iff.mp (mem_bhPerturbations_iff.mp hA').2
  exact ⟨a', rfl⟩

section BhPerturbations

variable {𝔽 I X : Type*} [NontriviallyNormedField 𝔽] [CharZero 𝔽]
  [NormedAddCommGroup X] [NormedSpace 𝔽 X]
include 𝔽

/-- Exact uncountability characterization for $B_h$-perturbations: over any characteristic-zero
nontrivially normed field, normed space `X`, countable `I`, family `a : I → X` with
`0 < minPairDist (indexedSumset a h)` (`h ≥ 2`), and positive radii `ε : I → ℝ`,
`bhPerturbations a h ε` is uncountable if and only if `I` is infinite or `X` is uncountable. -/
theorem not_countable_bhPerturbations_iff [Countable I] {a : I → X} {h : ℕ} (hh : 2 ≤ h)
    (hΔ : 0 < minPairDist (indexedSumset a h)) {ε : I → ℝ} (hε : ∀ i : I, 0 < ε i) :
    ¬ (bhPerturbations a h ε).Countable ↔ Infinite I ∨ ¬ Countable X := by
  obtain ⟨_, _⟩ := nonempty_and_nontrivial_of_minPairDist_indexedSumset_pos (by omega) hΔ
  refine ⟨fun hnot ↦ ?_, fun hor ↦ ?_⟩
  · by_contra hnor; push Not at hnor; obtain ⟨hfin, hX_count⟩ := hnor
    have : Finite I := hfin; have : Countable X := hX_count
    exact hnot (countable_bhPerturbations_of_finite a h ε)
  · obtain ⟨ε', hε', f, hf_inj⟩ := exists_injective_smallBhSets_bhPerturbations hh hΔ hε
    have hsmall_uncount := (not_countable_smallBhSets_iff (𝔽 := 𝔽) hh hε').mpr hor
    intro hcount; have : Countable (bhPerturbations a h ε) := hcount.to_subtype
    exact hsmall_uncount (Set.countable_coe_iff.mp (Function.Injective.countable hf_inj))

/-- Over a countably infinite index type `I`, any family `a : I → X` in a normed vector space over a
characteristic-zero nontrivially normed field with `0 < minPairDist (indexedSumset a h)` (`h ≥ 2`)
admits uncountably many $B_h$-set $\varepsilon$-perturbations. -/
theorem not_countable_bhPerturbations_of_infinite [Countable I] [Infinite I] {a : I → X}
    {h : ℕ} (hh : 2 ≤ h) (hΔ : 0 < minPairDist (indexedSumset a h)) {ε : I → ℝ}
    (hε : ∀ i : I, 0 < ε i) : ¬ (bhPerturbations a h ε).Countable :=
  (not_countable_bhPerturbations_iff (𝔽 := 𝔽) hh hΔ hε).mpr (Or.inl inferInstance)

/-- Over an uncountable normed vector space `X` over a characteristic-zero nontrivially normed
field, any countably indexed `a : I → X` with `0 < minPairDist (indexedSumset a h)` (`h ≥ 2`)
admits uncountably many $B_h$-set $\varepsilon$-perturbations. -/
theorem not_countable_bhPerturbations_of_not_countable [Countable I] (hX : ¬ Countable X)
    {a : I → X} {h : ℕ} (hh : 2 ≤ h) (hΔ : 0 < minPairDist (indexedSumset a h)) {ε : I → ℝ}
    (hε : ∀ i : I, 0 < ε i) : ¬ (bhPerturbations a h ε).Countable :=
  (not_countable_bhPerturbations_iff (𝔽 := 𝔽) hh hΔ hε).mpr (Or.inr hX)

/-- Over any complete characteristic-zero nontrivially normed field $\mathbf{F}$ (including
$\mathbf{R}$, $\mathbf{C}$, and $\mathbf{Q}_p$), any countably indexed `a : I → X` with
`0 < minPairDist (indexedSumset a h)` (`h ≥ 2`) admits uncountably many $B_h$-set
$\varepsilon$-perturbations. -/
theorem not_countable_bhPerturbations_of_completeSpace [CompleteSpace 𝔽] [Countable I]
    {a : I → X} {h : ℕ} (hh : 2 ≤ h) (hΔ : 0 < minPairDist (indexedSumset a h)) {ε : I → ℝ}
    (hε : ∀ i : I, 0 < ε i) : ¬ (bhPerturbations a h ε).Countable := by
  obtain ⟨_, _⟩ := nonempty_and_nontrivial_of_minPairDist_indexedSumset_pos (by omega) hΔ
  exact not_countable_bhPerturbations_of_not_countable (𝔽 := 𝔽)
    (not_countable_of_complete_normedSpace (𝔽 := 𝔽)) hh hΔ hε

/-- Unconditional infinitude of `bhPerturbations a h ε` (`h ≥ 2`) under
`0 < minPairDist (indexedSumset a h)` over every characteristic-zero nontrivially normed field. -/
theorem infinite_bhPerturbations [Countable I] {a : I → X} {h : ℕ} (hh : 2 ≤ h)
    (hΔ : 0 < minPairDist (indexedSumset a h)) {ε : I → ℝ} (hε : ∀ i : I, 0 < ε i) :
    (bhPerturbations a h ε).Infinite := by
  obtain ⟨_, _⟩ := nonempty_and_nontrivial_of_minPairDist_indexedSumset_pos (by omega) hΔ
  obtain ⟨ε', hε', f, hf_inj⟩ := exists_injective_smallBhSets_bhPerturbations hh hΔ hε
  have hsmall_inf : (smallBhSets I X h ε').Infinite := infinite_smallBhSets (𝔽 := 𝔽) hh hε'
  rw [← Set.infinite_coe_iff] at hsmall_inf ⊢
  exact Infinite.of_injective f hf_inj

/-- Unconditional existence of a $B_h$-set $\varepsilon$-perturbation (`h ≥ 2`) under
`0 < minPairDist (indexedSumset a h)` over every characteristic-zero nontrivially normed field. -/
theorem nonempty_bhPerturbations [Countable I] {a : I → X} {h : ℕ} (hh : 2 ≤ h)
    (hΔ : 0 < minPairDist (indexedSumset a h)) {ε : I → ℝ} (hε : ∀ i : I, 0 < ε i) :
    (bhPerturbations a h ε).Nonempty :=
  (infinite_bhPerturbations (𝔽 := 𝔽) hh hΔ hε).nonempty

/-- Set-level perturbation theorem: every countable subset `A ⊆ X` with
`0 < minPairDist (Set.sumsetNsmul h A)` (`h ≥ 2`) admits a $B_h$-set $\varepsilon$-perturbation. -/
theorem exists_isAddSidonOfOrder_perturbation_of_countable {A : Set X} (hA : A.Countable)
    {h : ℕ} (hh : 2 ≤ h) (hΔ : 0 < minPairDist (Set.sumsetNsmul h A)) {ε : A → ℝ}
    (hε : ∀ a : A, 0 < ε a) :
    ∃ A' : Set X, Set.IsAddSidonOfOrder A' h 1 ∧ IsPerturbation Subtype.val ε A' := by
  have : Countable A := hA.to_subtype
  have hΔ_idx : 0 < minPairDist (indexedSumset (Subtype.val : A → X) h) := by
    rwa [indexedSumset_eq_sumsetNsmul, Subtype.range_coe]
  obtain ⟨A', hA'⟩ := nonempty_bhPerturbations (𝔽 := 𝔽) hh hΔ_idx hε
  exact ⟨A', mem_bhPerturbations_iff.mp hA'⟩

/-- Every finite nontrivial subset `A ⊆ X` over a complete characteristic-zero nontrivially normed
field admits uncountably many $B_h$-set $\varepsilon$-perturbations (`h ≥ 2`). -/
theorem not_countable_bhPerturbations_finite_of_completeSpace [CompleteSpace 𝔽] {A : Set X}
    (hA : A.Finite) (hnt : A.Nontrivial) {h : ℕ} (hh : 2 ≤ h) {ε : A → ℝ}
    (hε : ∀ a : A, 0 < ε a) :
    ¬ (bhPerturbations (Subtype.val : A → X) h ε).Countable := by
  have : Countable A := hA.countable.to_subtype
  have hΔ_idx : 0 < minPairDist (indexedSumset (Subtype.val : A → X) h) := by
    rw [indexedSumset_eq_sumsetNsmul, Subtype.range_coe]
    exact minPairDist_sumsetNsmul_pos_of_finite hA hnt (by omega)
  exact not_countable_bhPerturbations_of_completeSpace (𝔽 := 𝔽) hh hΔ_idx hε

end BhPerturbations

/-! ### Finite-Index Rational, $p$-Adic, and Euclidean Counterexamples and Witnesses -/

section CounterexamplesAndWitnesses

/-- Over the characteristic-zero normed vector space $X = \mathbf{Q}$ and any finite index set
`Fin k`, the family `smallBhSets (Fin k) ℚ h ε` of small $B_h$-sets is countable. -/
theorem countable_smallBhSets_rat_fin (k h : ℕ) (ε : Fin k → ℝ) :
    (smallBhSets (Fin k) ℚ h ε).Countable :=
  countable_smallBhSets_of_finite h ε

/-- Finite-index rational counterexample to uncountability: on the nontrivial normed
$\mathbf{Q}$-vector space $X = \mathbf{Q}$ with `I = Fin 2`, there exist an injective family
`a : Fin 2 → ℚ` (`a = ![0, 1]`) and positive radii `ε : Fin 2 → ℝ` satisfying
`0 < minPairDist (indexedSumset a h)` for every `h ≥ 2`, while `bhPerturbations a h ε` is countable
(and countably infinite). -/
theorem exists_rat_fin_not_uncountable_bhPerturbations {h : ℕ} (hh : 2 ≤ h) :
    ∃ (a : Fin 2 → ℚ) (ε : Fin 2 → ℝ),
      Function.Injective a ∧ 0 < minPairDist (indexedSumset a h) ∧ (∀ i, 0 < ε i) ∧
        (bhPerturbations a h ε).Countable := by
  let a : Fin 2 → ℚ := ![0, 1]
  let ε : Fin 2 → ℝ := fun _ ↦ 1
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
  have ha_nt : (Set.range a).Nontrivial := ⟨0, ⟨0, rfl⟩, 1, ⟨1, rfl⟩, zero_ne_one⟩
  have hΔ : 0 < minPairDist (indexedSumset a h) := by
    rw [indexedSumset_eq_sumsetNsmul]
    exact minPairDist_sumsetNsmul_pos_of_finite (Set.finite_range a) ha_nt (by omega)
  exact ⟨a, ε, ha_inj, hΔ, fun _ ↦ zero_lt_one, countable_bhPerturbations_of_finite a h ε⟩

/-- Non-Archimedean $g$-adic scaling counterexample in $\mathbf{Q}_p$: for every prime `p`,
nonempty index type `I`, integer base `1 ≤ g`, exponent sequence `j : I → ℕ`, order `h : ℕ`, and
unit-norm vector `w : ℚ_[p]` (`‖w‖ = 1`), every element of
`Set.range (fun i : I ↦ (((g : ℚ_[p]) ^ (j i))⁻¹) • w)` has $p$-adic norm at least `1`, so the set
does not belong to `smallBhSets I ℚ_[p] h (fun _ : I ↦ (1 / 2 : ℝ))`. -/
theorem padic_inv_pow_smul_notMem_smallBhSets {p : ℕ} [Fact p.Prime] {I : Type*} [Nonempty I]
    {g : ℕ} (hg : 1 ≤ g) (j : I → ℕ) (h : ℕ) {w : ℚ_[p]} (hw : ‖w‖ = 1) :
    Set.range (fun i : I ↦ (((g : ℚ_[p]) ^ (j i))⁻¹) • w) ∉
      smallBhSets I ℚ_[p] h (fun _ : I ↦ (1 / 2 : ℝ)) := by
  intro hsmall
  obtain ⟨_, w', _, hrange, hlt⟩ := mem_smallBhSets_iff.mp hsmall
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hmem : w' i₀ ∈ Set.range (fun i : I ↦ (((g : ℚ_[p]) ^ (j i))⁻¹) • w) := hrange ▸ ⟨i₀, rfl⟩
  obtain ⟨i, hi⟩ := hmem
  let c : ℚ_[p] := (g : ℚ_[p]) ^ j i
  change c⁻¹ • w = w' i₀ at hi
  have hc_ne : c ≠ 0 := pow_ne_zero (j i) (Nat.cast_ne_zero.mpr (by omega))
  have hg_le : ‖(g : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) g
  have hc_le : ‖c‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hg_le
  have hw_eq : c • w' i₀ = w := by
    rw [← hi, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
  have hnorm_eq : ‖c‖ * ‖w' i₀‖ = 1 := by
    rw [← norm_smul, hw_eq, hw]
  nlinarith [norm_nonneg c, norm_nonneg (w' i₀), hc_le, hlt i₀]

/-- Explicit evaluation of `evalLinearComb` along the lattice ray
`n ↦ (n : ℝ) • EuclideanSpace.single 0 1` in `EuclideanSpace ℝ (Fin 2)`. -/
private theorem evalLinearComb_nat_ray_euclidean (m : ℕ →₀ ℕ) :
    evalLinearComb (fun n : ℕ ↦ (n : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) m =
      ((m.sum fun i k ↦ k * i : ℕ) : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  change evalLinearComb (fun n : ℕ ↦ (n : ℝ) • e₀) m = ((m.sum fun i k ↦ k * i : ℕ) : ℝ) • e₀
  rw [evalLinearComb_def, Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Nat.cast_smul_eq_nsmul ℝ (m i * i) e₀, mul_nsmul', Nat.cast_smul_eq_nsmul ℝ i e₀]

/-- Two-point weight decomposition in `coeffMultisets`. -/
private theorem add_single_mem_coeffMultisets {I : Type*} (i j : I) {k₁ k₂ h : ℕ}
    (hk : k₁ + k₂ = h) : Finsupp.single i k₁ + Finsupp.single j k₂ ∈ coeffMultisets h I :=
  hk ▸ add_mem_coeffMultisets (single_mem_coeffMultisets i k₁) (single_mem_coeffMultisets j k₂)

/-- Intended-domain joint non-vacuity witness in `EuclideanSpace ℝ (Fin 2)`: for every `h ≥ 2`,
the countably infinite lattice ray `a n = (n : ℝ) • e₀` is injective with infinite range, fails to
be a $B_h$-set, yet satisfies `minPairDist (indexedSumset a h) = 1` and admits uncountably many
$B_h$-set $\varepsilon$-perturbations in $\mathbf{R}^2$. -/
theorem exists_infinite_nonBh_euclidean_uncountable_bhPerturbations {h : ℕ} (hh : 2 ≤ h) :
    ∃ (a : ℕ → EuclideanSpace ℝ (Fin 2)) (ε : ℕ → ℝ),
      Function.Injective a ∧ (Set.range a).Infinite ∧ ¬ Set.IsAddSidonOfOrder (Set.range a) h 1 ∧
        minPairDist (indexedSumset a h) = 1 ∧ (∀ n : ℕ, 0 < ε n) ∧
        ¬ (bhPerturbations a h ε).Countable := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 (0 : Fin 2)
  have he₀_ne : e₀ ≠ 0 := by rw [← norm_ne_zero_iff, he₀_norm]; exact one_ne_zero
  let a : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ (n : ℝ) • e₀
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ha_inj : Function.Injective a := fun m n hmn ↦ by
    have hsub : ((m : ℝ) - (n : ℝ)) • e₀ = 0 := by rw [sub_smul, sub_eq_zero]; exact hmn
    exact Nat.cast_injective (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right he₀_ne))
  have ha_not_sidon : ¬ Set.IsAddSidonOfOrder (Set.range a) h 1 := by
    intro hsidon
    have hbh := (isIndexedBhFamily_iff_isAddSidonOfOrder (by omega)).mpr ⟨ha_inj, hsidon⟩
    let m₁ : ℕ →₀ ℕ := Finsupp.single 0 (h - 1) + Finsupp.single 2 1
    let m₂ : ℕ →₀ ℕ := Finsupp.single 0 (h - 2) + Finsupp.single 1 2
    have hm₁ := add_single_mem_coeffMultisets 0 2 (h := h) (by omega : h - 1 + 1 = h)
    have hm₂ := add_single_mem_coeffMultisets 0 1 (h := h) (by omega : h - 2 + 2 = h)
    have heval : evalLinearComb a m₁ = evalLinearComb a m₂ := by
      simp only [m₁, m₂, a, evalLinearComb_add_finsupp, evalLinearComb_single, Nat.cast_zero,
        zero_smul, smul_zero, zero_add, one_smul]
      rw [Nat.cast_smul_eq_nsmul ℝ 2 e₀, Nat.cast_one, one_smul]
    have hval2 : m₁ 2 = m₂ 2 := congrArg (fun m ↦ m 2) (hbh.eq_of_evalLinearComb_eq hm₁ hm₂ heval)
    simp [m₁, m₂] at hval2
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ indexedSumset a h :=
    mem_indexedSumset_iff.mpr ⟨Finsupp.single 0 h, single_mem_coeffMultisets 0 h, by simp [a]⟩
  have he₀_mem : e₀ ∈ indexedSumset a h := by
    refine mem_indexedSumset_iff.mpr
      ⟨_, add_single_mem_coeffMultisets 0 1 (h := h) (by omega : h - 1 + 1 = h), ?_⟩
    simp only [a, evalLinearComb_add_finsupp, evalLinearComb_single, Nat.cast_zero, zero_smul,
      smul_zero, zero_add, Nat.cast_one, one_smul]
  have hΔ_le : minPairDist (indexedSumset a h) ≤ 1 := by
    simpa [sub_zero, he₀_norm] using minPairDist_le_norm_sub he₀_mem hzero_mem he₀_ne
  have hΔ_ge : 1 ≤ minPairDist (indexedSumset a h) := by
    rw [le_minPairDist_iff ⟨e₀, he₀_mem, 0, hzero_mem, he₀_ne⟩]
    intro x hx y hy hxy
    obtain ⟨mx, _, rfl⟩ := mem_indexedSumset_iff.mp hx
    obtain ⟨my, _, rfl⟩ := mem_indexedSumset_iff.mp hy
    dsimp only [a, e₀] at hxy ⊢
    rw [evalLinearComb_nat_ray_euclidean, evalLinearComb_nat_ray_euclidean] at hxy ⊢
    let kx : ℕ := mx.sum fun i k ↦ k * i
    let ky : ℕ := my.sum fun i k ↦ k * i
    change (kx : ℝ) • e₀ ≠ (ky : ℝ) • e₀ at hxy
    have habs_ge : (1 : ℝ) ≤ |(kx : ℝ) - (ky : ℝ)| := by
      rcases lt_or_gt_of_ne (fun hk : kx = ky ↦ hxy (by rw [hk])) with hlt | hgt
      · have hle : (kx : ℝ) + 1 ≤ (ky : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : (ky : ℝ) + 1 ≤ (kx : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    change 1 ≤ ‖(kx : ℝ) • e₀ - (ky : ℝ) • e₀‖
    rwa [← sub_smul, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun _ ↦ by positivity
  exact ⟨a, ε, ha_inj, Set.infinite_range_of_injective ha_inj, ha_not_sidon,
    le_antisymm hΔ_le hΔ_ge, hε_pos,
    not_countable_bhPerturbations_of_infinite (𝔽 := ℝ) hh (by linarith) hε_pos⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2609_09249
