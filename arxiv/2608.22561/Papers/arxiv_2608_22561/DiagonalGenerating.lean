module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gómez-Aíza, "Young-lattice
   diagonals and a doubly graded multiple-zeta decomposition of $e^γ$", arXiv:2608.22561 (v1),
   https://arxiv.org/abs/2608.22561v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22561.Defs

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FinCases
import Papers.arxiv_2608_22561.AnalyticTools
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial

/-!
# From Partition Sums to Fixed-Excess Diagonals

Formalizes the finite bivariate master generating function $F_n(u,v)$, fixed-excess diagonal
coefficient extraction $D_r(n;z) = [u^{r-1}]\prod_{q=1}^n (1 + z\phi_q(u))$, and the Young-shape
bijection indexing partitions on the $r$-th diagonal by $(\nu, m)$ with $\nu \vdash r - 1$ and
$m \ge 0$, under standard Lean axioms.

## Main declarations

* `coeff_masterGenFun`, `coeff_masterGenFun_nat`, `coeff_masterGenFun_finsupp`: bivariate formal
  power series coefficient extraction $[u^j v^i] F_n(u,v) = E_{i,j}(n)$.
* `partition31`, `partition22`, `E_two_four`, `coeff_masterGenFun_four_two`: explicit evaluation
  of $[u^4 v^2] F_n(u,v) = m_{(3,1)} / 6 + m_{(2,2)} / 4$.
* `phiPowerSeries`, `coeff_prod_one_add_phiPowerSeries`, `diagPoly_eq_taylorCoeff`,
  `diagMass_eq_taylorCoeff`: both formal power series and holomorphic Taylor-coefficient
  extractions of the diagonal generating polynomial $D_r(n;z)$.
* `equivDiagonalPartitions`, `parts_eq_of_equivDiagonalPartitions`: explicit equivalence between
  partitions on the fixed-excess diagonal $|\mu| - \ell(\mu) = r - 1$ ($r \ge 2$) and pairs
  $(\nu, m) \in \mathrm{Part}(r - 1) \times \mathbb{N}$.

## Source correspondence

Corresponds to Section 2 (`\label{sec:finite}`, lines 427–726) of
`GomezYoungLattice.tex` (`arXiv:2608.22561v1`), including
Proposition 2.1, the $[u^4 v^2]$ example (lines 590–608),
Proposition 2.3, and Corollary 2.4.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2608_22561

section MasterGeneratingFunction

private noncomputable def masterExpTerm (q : ℕ) : MvPowerSeries (Fin 2) ℝ :=
  PowerSeries.subst (MvPowerSeries.C (1 / (q : ℝ)) * MvPowerSeries.X 0) (PowerSeries.exp ℝ) - 1

private noncomputable def masterFactor (q : ℕ) : MvPowerSeries (Fin 2) ℝ :=
  1 + MvPowerSeries.X (1 : Fin 2) * masterExpTerm q

private lemma masterGenFun_eq_prod_fin (n : ℕ) :
    masterGenFun n = ∏ k : Fin n, masterFactor ((k : ℕ) + 1) := by
  rw [masterGenFun_def, ← Finset.Ico_succ_right_eq_Icc 1 n, Order.succ_eq_add_one,
    Finset.prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel, Nat.add_comm 1]
  exact (Fin.prod_univ_eq_prod_range (fun k ↦ masterFactor (k + 1)) n).symm

private lemma fin2_finsupp_eq_single_zero_iff (e : Fin 2 →₀ ℕ) (d : ℕ) :
    e = Finsupp.single (0 : Fin 2) d ↔ e 0 = d ∧ e 1 = 0 := by
  refine ⟨fun h ↦ by subst h; simp, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext x; fin_cases x <;> simp [h0, h1]

private lemma fin2_finsupp_eq_zero_iff (e : Fin 2 →₀ ℕ) :
    e = 0 ↔ e 0 = 0 ∧ e 1 = 0 := by
  refine ⟨fun h ↦ by subst h; simp, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext x; fin_cases x <;> simp [h0, h1]

private lemma finsupp_finset_sum_apply {α β : Type*} (s : Finset α) (f : α → β →₀ ℕ) (b : β) :
    (s.sum f) b = ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

private lemma coeff_masterExpTerm (q : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (masterExpTerm q) =
      if e 1 = 0 ∧ 1 ≤ e 0 then ((1 / (q : ℝ)) ^ (e 0)) / ((e 0).factorial : ℝ) else 0 := by
  let a : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.C (1 / (q : ℝ)) * MvPowerSeries.X 0
  have ha_eq : a = MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) 1) (1 / (q : ℝ)) := by
    dsimp only [a]
    rw [← MvPowerSeries.monomial_zero_eq_C_apply, MvPowerSeries.X_def,
      MvPowerSeries.monomial_mul_monomial, zero_add, mul_one]
  have ha_subst : PowerSeries.HasSubst a :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp [a])
  have ha_pow : ∀ d : ℕ,
      a ^ d = MvPowerSeries.monomial (Finsupp.single (0 : Fin 2) d) ((1 / (q : ℝ)) ^ d) :=
    fun d ↦ by rw [ha_eq, MvPowerSeries.monomial_pow, Finsupp.smul_single', mul_one]
  change MvPowerSeries.coeff e (PowerSeries.subst a (PowerSeries.exp ℝ) - 1) = _
  rw [map_sub, PowerSeries.coeff_subst ha_subst, MvPowerSeries.coeff_one]
  have hsingle : ∀ d : ℕ, d ≠ e 0 →
      PowerSeries.coeff d (PowerSeries.exp ℝ) • MvPowerSeries.coeff e (a ^ d) = 0 := by
    intro d hd
    rw [ha_pow, MvPowerSeries.coeff_monomial]
    have hne : e ≠ Finsupp.single (0 : Fin 2) d := by
      rw [ne_eq, fin2_finsupp_eq_single_zero_iff]; exact fun h ↦ hd h.1.symm
    simp [hne]
  rw [finsum_eq_single _ (e 0) (fun d hd ↦ hsingle d hd), ha_pow, MvPowerSeries.coeff_monomial,
    PowerSeries.coeff_exp]
  simp only [smul_eq_mul, map_div₀, map_one, map_natCast, fin2_finsupp_eq_single_zero_iff,
    true_and, fin2_finsupp_eq_zero_iff]
  by_cases he1 : e 1 = 0
  · by_cases he0 : e 0 = 0
    · simp [he1, he0]
    · simp [he1, he0, Nat.one_le_iff_ne_zero.mpr he0, div_eq_mul_inv, mul_comm]
  · simp [he1]

private lemma coeff_masterFactor (q : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (masterFactor q) =
      if e = 0 then 1
      else if e 1 = 1 ∧ 1 ≤ e 0 then ((1 / (q : ℝ)) ^ (e 0)) / ((e 0).factorial : ℝ)
      else 0 := by
  change MvPowerSeries.coeff e (1 + MvPowerSeries.X (1 : Fin 2) * masterExpTerm q) = _
  rw [map_add, MvPowerSeries.coeff_one, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
  have hle_iff : Finsupp.single (1 : Fin 2) 1 ≤ e ↔ 1 ≤ e 1 := by
    rw [Finsupp.le_def]
    refine ⟨fun h ↦ by simpa using h 1, fun h x ↦ ?_⟩
    fin_cases x <;> simp [h]
  by_cases he0 : e = 0
  · subst he0; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he0), zero_add]
    by_cases hle : 1 ≤ e 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hle_iff.mpr hle) h), one_mul,
        coeff_masterExpTerm]
      have hsub1 : ((e - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ)) 1 = e 1 - 1 := by simp
      have hsub0 : ((e - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ)) 0 = e 0 := by simp
      rw [hsub1, hsub0]
      have heq1 : (e 1 - 1 = 0) ↔ e 1 = 1 := by omega
      simp [heq1, he0]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hle_iff.mp h) hle)]
      have hne1 : e 1 ≠ 1 := by omega
      simp [he0, hne1]

private def degFinset (i j n : ℕ) : Finset (Fin n →₀ ℕ) :=
  ((Finset.univ : Finset (Fin n)).finsuppAntidiag j).filter fun d ↦ d.support.card = i

private lemma finset_univ_sum_eq_degree {n : ℕ} (d : Fin n →₀ ℕ) :
    Finset.univ.sum d = d.degree := by
  rw [Finsupp.degree_apply]
  exact (Finset.sum_subset (Finset.subset_univ d.support) fun k _ hk ↦
    Finsupp.notMem_support_iff.mp hk).symm

private lemma mem_degFinset_iff {i j n : ℕ} {d : Fin n →₀ ℕ} :
    d ∈ degFinset i j n ↔ d.degree = j ∧ d.support.card = i := by
  rw [degFinset, Finset.mem_filter, Finset.mem_finsuppAntidiag, finset_univ_sum_eq_degree]
  simp [Finset.subset_univ]

private lemma card_support_eq_sum_ite {n : ℕ} (d : Fin n →₀ ℕ) :
    d.support.card = ∑ k : Fin n, if d k = 0 then 0 else 1 := by
  rw [Finset.card_eq_sum_ones]
  have hsup : d.support = Finset.univ.filter (fun k : Fin n ↦ d k ≠ 0) := by ext k; simp
  rw [hsup, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : d k = 0 <;> simp [hk]

private lemma coeff_masterGenFun_eq_sum_degFinset (n i j : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) j + Finsupp.single (1 : Fin 2) i)
        (masterGenFun n) =
      ∑ d ∈ degFinset i j n,
        ∏ k : Fin n, ((1 / (((k : ℕ) + 1 : ℝ))) ^ (d k)) / ((d k).factorial : ℝ) := by
  let target : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) j + Finsupp.single (1 : Fin 2) i
  let good : (Fin n →₀ (Fin 2 →₀ ℕ)) → Prop :=
    fun l ↦ ∀ k : Fin n, l k = 0 ∨ ((l k) 1 = 1 ∧ 1 ≤ (l k) 0)
  classical
  rw [masterGenFun_eq_prod_fin, MvPowerSeries.coeff_prod]
  have hfilter :
      ∑ l ∈ (Finset.univ : Finset (Fin n)).finsuppAntidiag target,
          ∏ k : Fin n, MvPowerSeries.coeff (l k) (masterFactor ((k : ℕ) + 1)) =
        ∑ l ∈ ((Finset.univ : Finset (Fin n)).finsuppAntidiag target).filter good,
          ∏ k : Fin n, MvPowerSeries.coeff (l k) (masterFactor ((k : ℕ) + 1)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs with hl
    · rfl
    · simp only [not_forall, not_or] at hl
      rcases hl with ⟨k, hk0, hk1⟩
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rw [coeff_masterFactor]
      simp [hk0, hk1]
  rw [hfilter]
  refine Finset.sum_bij'
    (fun l _ ↦ Finsupp.equivFunOnFinite.symm fun k : Fin n ↦ (l k) 0)
    (fun d _ ↦ Finsupp.equivFunOnFinite.symm fun k : Fin n ↦
      if d k = 0 then 0 else Finsupp.single (0 : Fin 2) (d k) + Finsupp.single (1 : Fin 2) 1)
    (fun l hl ↦ ?_)
    (fun d hd ↦ ?_)
    (fun l hl ↦ ?_)
    (fun d _ ↦ ?_)
    (fun l hl ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
    rw [mem_degFinset_iff]
    let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k : Fin n ↦ (l k) 0
    have hd_deg : d.degree = j := by
      rw [← finset_univ_sum_eq_degree]
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hl.1.1
      rw [finsupp_finset_sum_apply] at h0
      simpa [d, target] using h0
    have hd_card : d.support.card = i := by
      rw [card_support_eq_sum_ite]
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hl.1.1
      rw [finsupp_finset_sum_apply] at h1
      have h1' : ∑ k : Fin n, (l k) 1 = i := by simpa [target] using h1
      rw [← h1']
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases hl.2 k with hk | ⟨hk1, hk0⟩
      · simp [d, hk]
      · have hne : (l k) 0 ≠ 0 := by omega
        simp [d, hk1, hne]
    exact ⟨hd_deg, hd_card⟩
  · rw [mem_degFinset_iff] at hd
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
    set l : Fin n →₀ (Fin 2 →₀ ℕ) := Finsupp.equivFunOnFinite.symm fun k : Fin n ↦
      if d k = 0 then 0 else Finsupp.single (0 : Fin 2) (d k) + Finsupp.single (1 : Fin 2) 1
    have hl_sum : Finset.univ.sum l = target := by
      ext x
      rw [finsupp_finset_sum_apply]
      fin_cases x
      · have htarget0 : target 0 = j := by simp [target]
        change (∑ k : Fin n, (l k) 0) = target 0
        rw [htarget0]
        have hsum : (∑ k : Fin n, (l k) 0) = ∑ k : Fin n, d k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : d k = 0 <;> simp [l, hk]
        rw [hsum]
        exact (finset_univ_sum_eq_degree d).trans hd.1
      · have htarget1 : target 1 = i := by simp [target]
        change (∑ k : Fin n, (l k) 1) = target 1
        rw [htarget1]
        have hsum : (∑ k : Fin n, (l k) 1) = ∑ k : Fin n, if d k = 0 then 0 else 1 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hk : d k = 0 <;> simp [l, hk]
        rw [hsum, ← card_support_eq_sum_ite, hd.2]
    refine ⟨⟨hl_sum, Finset.subset_univ _⟩, fun k ↦ ?_⟩
    by_cases hk : d k = 0
    · left
      simp [l, hk]
    · right
      have hpos : 1 ≤ d k := Nat.one_le_iff_ne_zero.mpr hk
      simp [l, hk, hpos]
  · rw [Finset.mem_filter] at hl
    ext k x
    rcases hl.2 k with hk | ⟨hk1, hk0⟩
    · simp [hk]
    · have hne : (l k) 0 ≠ 0 := by omega
      fin_cases x <;> simp [hne, hk1]
  · ext k
    by_cases hk : d k = 0 <;> simp [hk]
  · rw [Finset.mem_filter] at hl
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [coeff_masterFactor]
    rcases hl.2 k with hk | ⟨hk1, hk0⟩
    · simp [hk]
    · have hne : l k ≠ 0 := by
        intro h0
        rw [h0] at hk1
        simp at hk1
      simp [hne, hk1, hk0, Nat.cast_add, Nat.cast_one]

private lemma prod_parts_factorial_weightPartition {j n : ℕ} (d : Fin n →₀ ℕ) (hd : d.degree = j) :
    (((TauCeti.weightPartition d hd).parts.map Nat.factorial).prod : ℝ) =
      ∏ k : Fin n, ((d k).factorial : ℝ) := by
  rw [TauCeti.weightPartition_parts, Multiset.map_map]
  have hprod_sup : ((Multiset.map (Nat.factorial ∘ ⇑d) d.support.val).prod : ℕ) =
      ∏ k ∈ d.support, (d k).factorial := rfl
  have hprod_univ : (∏ k ∈ d.support, (d k).factorial) = ∏ k : Fin n, (d k).factorial := by
    refine Finset.prod_subset (Finset.subset_univ d.support) fun k _ hk ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hk, Nat.factorial_zero]
  rw [hprod_sup, hprod_univ, Nat.cast_prod]

private lemma eval_msymm_eq_sum_degFinset {i j n : ℕ} (μ : j.Partition) (hμ : μ.parts.card = i)
    (x : Fin n → ℝ) :
    MvPolynomial.eval x (MvPolynomial.msymm (Fin n) ℝ μ) =
      ∑ d ∈ degFinset i j n,
        (MvPolynomial.msymm (Fin n) ℝ μ).coeff d * ∏ k : Fin n, x k ^ d k := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_subset (fun d hd ↦ ?_) (fun d _ hd ↦ ?_)
  · rw [MvPolynomial.mem_support_iff] at hd
    rw [mem_degFinset_iff]
    have hd_deg : d.degree = j := by
      by_contra hne
      exact hd (TauCeti.coeff_msymm_eq_zero_of_degree_ne ℝ μ hne)
    rw [TauCeti.coeff_msymm ℝ μ hd_deg] at hd
    have hwp : TauCeti.weightPartition d hd_deg = μ := by
      by_contra hne
      exact hd (ite_eq_right_iff.mpr fun h ↦ absurd h hne)
    have hcard : d.support.card = i := by
      have hc := congrArg (fun p : j.Partition ↦ p.parts.card) hwp
      rw [TauCeti.weightPartition_parts, Multiset.card_map, Finset.card_val] at hc
      exact hc.trans hμ
    exact ⟨hd_deg, hcard⟩
  · rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]

private lemma E_eq_sum_degFinset (n i j : ℕ) :
    E i j n =
      ∑ d ∈ degFinset i j n,
        ∏ k : Fin n, ((1 / (((k : ℕ) + 1 : ℝ))) ^ (d k)) / ((d k).factorial : ℝ) := by
  rw [E_def]
  set x : Fin n → ℝ := fun k ↦ (1 : ℝ) / ((k : ℕ) + 1)
  have hterm : ∀ μ : {μ : j.Partition // μ.parts.card = i},
      MvPolynomial.eval x (MvPolynomial.msymm (Fin n) ℝ μ.1) /
          ((μ.1.parts.map Nat.factorial).prod : ℝ) =
        ∑ d ∈ degFinset i j n,
          ((MvPolynomial.msymm (Fin n) ℝ μ.1).coeff d * ∏ k : Fin n, x k ^ d k) /
            ((μ.1.parts.map Nat.factorial).prod : ℝ) := fun μ ↦ by
    rw [eval_msymm_eq_sum_degFinset μ.1 μ.2 x, Finset.sum_div]
  rw [Finset.sum_congr rfl fun μ _ ↦ hterm μ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_mem := mem_degFinset_iff.mp hd
  let μ₀ : {μ : j.Partition // μ.parts.card = i} :=
    ⟨TauCeti.weightPartition d hd_mem.1, by
      rw [TauCeti.weightPartition_parts, Multiset.card_map, Finset.card_val]
      exact hd_mem.2⟩
  have hsingle : ∀ μ : {μ : j.Partition // μ.parts.card = i}, μ ≠ μ₀ →
      ((MvPolynomial.msymm (Fin n) ℝ μ.1).coeff d * ∏ k : Fin n, x k ^ d k) /
          ((μ.1.parts.map Nat.factorial).prod : ℝ) = 0 := by
    intro μ hne
    have hne1 : TauCeti.weightPartition d hd_mem.1 ≠ μ.1 := fun h ↦ hne (Subtype.ext h.symm)
    rw [TauCeti.coeff_msymm ℝ μ.1 hd_mem.1,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne1), zero_mul, zero_div]
  rw [Finset.sum_eq_single μ₀ (fun μ _ hne ↦ hsingle μ hne)
    (fun hnot ↦ absurd (Finset.mem_univ μ₀) hnot)]
  rw [TauCeti.coeff_msymm ℝ μ₀.1 hd_mem.1]
  simp only [μ₀, ↓reduceIte, one_mul, prod_parts_factorial_weightPartition d hd_mem.1,
    Finset.prod_div_distrib, x]

/-- Coefficient extraction for the finite bivariate master generating function $F_n(u,v)$ for
$n \ge 1$: $[u^j v^i] F_n(u,v) = E_{i,j}(n)$. -/
theorem coeff_masterGenFun {n : ℕ} (hn : 1 ≤ n) (i j : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) j + Finsupp.single (1 : Fin 2) i)
        (masterGenFun n) =
      E i j n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (coeff_masterGenFun_eq_sum_degFinset (m + 1) i j).trans
    (E_eq_sum_degFinset (m + 1) i j).symm

/-- Unrestricted coefficient extraction $[u^j v^i] F_n(u,v) = E_{i,j}(n)$ valid for all $n \ge 0$,
including $n = 0$ where $F_0(u,v) = 1$, $E_{0,0}(0) = 1$, and $E_{i,j}(0) = 0$ for
$(i,j) \neq (0,0)$. -/
theorem coeff_masterGenFun_nat (n i j : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) j + Finsupp.single (1 : Fin 2) i)
        (masterGenFun n) =
      E i j n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hm0 : masterGenFun 0 = 1 := by
      rw [masterGenFun_def, Finset.Icc_eq_empty_of_lt (by omega), Finset.prod_empty]
    rw [hm0, MvPowerSeries.coeff_one]
    split_ifs with h0
    · rw [fin2_finsupp_eq_zero_iff] at h0
      have hj0 : j = 0 := by simpa using h0.1
      have hi0 : i = 0 := by simpa using h0.2
      subst hi0 hj0
      exact (E_zero_zero 0).symm
    · rw [fin2_finsupp_eq_zero_iff] at h0
      have hij : ¬ (j = 0 ∧ i = 0) := fun ⟨hj0, hi0⟩ ↦ h0 ⟨by simp [hj0], by simp [hi0]⟩
      by_cases hi : i = 0
      · subst hi
        exact (E_zero_of_ne_zero (fun hj0 ↦ hij ⟨hj0, rfl⟩) 0).symm
      · exact (E_eq_zero_of_lt_parts (Nat.pos_of_ne_zero hi)).symm
  · exact coeff_masterGenFun hn i j

/-- Full formal power series coefficient characterization of $F_n(u,v)$ on arbitrary multi-indices
`e : Fin 2 →₀ ℕ`: `(masterGenFun n).coeff e = E (e 1) (e 0) n`. -/
theorem coeff_masterGenFun_finsupp (n : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (masterGenFun n) = E (e 1) (e 0) n := by
  have he : e = Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single (1 : Fin 2) (e 1) := by
    ext x; fin_cases x <;> simp
  conv_lhs => rw [he]
  exact coeff_masterGenFun_nat n (e 1) (e 0)

end MasterGeneratingFunction

section ExampleDegreeFourLengthTwo

/-- The partition $(3, 1) \vdash 4$ of length $2$. -/
def partition31 : (4 : ℕ).Partition where
  parts := [3, 1]
  parts_pos {k} hk := by
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  parts_sum := by decide

@[simp]
theorem partition31_parts : partition31.parts = ([3, 1] : Multiset ℕ) := by rfl

/-- The partition `(3, 1)` has exactly `2` parts. -/
theorem card_parts_partition31 : partition31.parts.card = 2 := by decide

/-- The partition $(2, 2) \vdash 4$ of length $2$. -/
def partition22 : (4 : ℕ).Partition where
  parts := [2, 2]
  parts_pos {k} hk := by
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  parts_sum := by decide

@[simp]
theorem partition22_parts : partition22.parts = ([2, 2] : Multiset ℕ) := by rfl

/-- The partition `(2, 2)` has exactly `2` parts. -/
theorem card_parts_partition22 : partition22.parts.card = 2 := by decide

private lemma partition4_len2_eq (μ : (4 : ℕ).Partition) (hμ : μ.parts.card = 2) :
    μ = partition31 ∨ μ = partition22 := by
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hμ
  have ha_pos : 0 < a := μ.parts_pos (by simp [hab])
  have hb_pos : 0 < b := μ.parts_pos (by simp [hab])
  have hsum : a + b = 4 := by simpa [hab] using μ.parts_sum
  have hcases : (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨ (a = 1 ∧ b = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (Nat.Partition.ext hab)
  · exact Or.inr (Nat.Partition.ext hab)
  · refine Or.inl (Nat.Partition.ext ?_)
    rw [hab, partition31_parts]; exact Multiset.cons_swap 1 3 0

private lemma partition31_ne_partition22 : partition31 ≠ partition22 := by
  intro h
  have hmem : (3 : ℕ) ∈ partition22.parts := by rw [← h, partition31_parts]; decide
  rw [partition22_parts] at hmem
  revert hmem; decide

/-- Explicit evaluation of $E_{2,4}(n)$ into the $(3,1)$ and $(2,2)$ monomial symmetric polynomial
contributions:
$E_{2,4}(n) = m_{(3,1)}(1,1/2,\dots,1/n) / 6 + m_{(2,2)}(1,1/2,\dots,1/n) / 4$. -/
theorem E_two_four (n : ℕ) :
    E 2 4 n =
      (MvPolynomial.eval (fun k : Fin n ↦ (1 : ℝ) / ((k : ℕ) + 1))
          (MvPolynomial.msymm (Fin n) ℝ partition31)) / 6 +
        (MvPolynomial.eval (fun k : Fin n ↦ (1 : ℝ) / ((k : ℕ) + 1))
          (MvPolynomial.msymm (Fin n) ℝ partition22)) / 4 := by
  rw [E_def]
  let p1 : {μ : (4 : ℕ).Partition // μ.parts.card = 2} := ⟨partition31, card_parts_partition31⟩
  let p2 : {μ : (4 : ℕ).Partition // μ.parts.card = 2} := ⟨partition22, card_parts_partition22⟩
  have huniv : (Finset.univ : Finset {μ : (4 : ℕ).Partition // μ.parts.card = 2}) = {p1, p2} := by
    ext μ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (partition4_len2_eq μ.1 μ.2).imp Subtype.ext Subtype.ext
  have hp12 : p1 ≠ p2 := fun h ↦ partition31_ne_partition22 (congrArg Subtype.val h)
  rw [huniv, Finset.sum_pair hp12]
  have hf1 : ((partition31.parts.map Nat.factorial).prod : ℕ) = 6 := by decide
  have hf2 : ((partition22.parts.map Nat.factorial).prod : ℕ) = 4 := by decide
  simp only [p1, p2, hf1, hf2, Nat.cast_ofNat]

/-- Explicit $[u^4 v^2] F_n(u,v)$ example grouping assignments of positive exponents summing to $4$
across $2$ distinct indices into shapes $(3,1)$ and $(2,2)$. -/
theorem coeff_masterGenFun_four_two (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 4 + Finsupp.single (1 : Fin 2) 2)
        (masterGenFun n) =
      (MvPolynomial.eval (fun k : Fin n ↦ (1 : ℝ) / ((k : ℕ) + 1))
          (MvPolynomial.msymm (Fin n) ℝ partition31)) / 6 +
        (MvPolynomial.eval (fun k : Fin n ↦ (1 : ℝ) / ((k : ℕ) + 1))
          (MvPolynomial.msymm (Fin n) ℝ partition22)) / 4 := by
  rw [coeff_masterGenFun_nat, E_two_four]

end ExampleDegreeFourLengthTwo

section DiagonalExtraction

/-- The formal power series
$\phi_q(u) = (e^{u/q} - 1)/u = \sum_{k \ge 0} \frac{u^k}{(k+1)!\,q^{k+1}}$ over `ℂ`. -/
noncomputable def phiPowerSeries (q : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ 1 / (((k + 1).factorial : ℂ) * (q : ℂ) ^ (k + 1))

/-- Equational unfolding lemma for `phiPowerSeries`. -/
theorem phiPowerSeries_def (q : ℕ) :
    phiPowerSeries q =
      PowerSeries.mk fun k ↦ 1 / (((k + 1).factorial : ℂ) * (q : ℂ) ^ (k + 1)) := by rfl

@[simp]
theorem coeff_phiPowerSeries (q k : ℕ) :
    PowerSeries.coeff k (phiPowerSeries q) =
      1 / (((k + 1).factorial : ℂ) * (q : ℂ) ^ (k + 1)) := by
  simp [phiPowerSeries_def]

@[simp]
theorem constantCoeff_phiPowerSeries (q : ℕ) :
    PowerSeries.constantCoeff (phiPowerSeries q) = 1 / (q : ℂ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_phiPowerSeries]
  simp

/-- Formal power series identity $u\,\phi_q(u) = e^{u/q} - 1$ in `PowerSeries ℂ`. -/
theorem X_mul_phiPowerSeries (q : ℕ) :
    PowerSeries.X * phiPowerSeries q =
      PowerSeries.rescale (1 / (q : ℂ)) (PowerSeries.exp ℂ) - 1 := by
  ext m
  cases m with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, map_sub, PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp]
    simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_phiPowerSeries, map_sub, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), sub_zero]
    rw [map_div₀, map_one, map_natCast, one_div_pow, div_mul_div_comm, one_mul,
      mul_comm ((q : ℂ) ^ (k + 1))]

private noncomputable def phiRealPowerSeries (q : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ 1 / (((k + 1).factorial : ℝ) * (q : ℝ) ^ (k + 1))

private lemma coeff_phiRealPowerSeries (q k : ℕ) :
    PowerSeries.coeff k (phiRealPowerSeries q) =
      1 / (((k + 1).factorial : ℝ) * (q : ℝ) ^ (k + 1)) := by
  simp [phiRealPowerSeries]

private lemma map_ofReal_phiRealPowerSeries (q : ℕ) :
    (phiRealPowerSeries q).map Complex.ofRealHom = phiPowerSeries q := by
  ext k
  simp [PowerSeries.coeff_map, coeff_phiRealPowerSeries]

private lemma masterExpTerm_eq_subst_X_mul_phiReal (q : ℕ) :
    masterExpTerm q =
      PowerSeries.subst (MvPowerSeries.X (0 : Fin 2)) (PowerSeries.X * phiRealPowerSeries q) := by
  ext e
  rw [coeff_masterExpTerm, PowerSeries.coeff_subst_single]
  have hsingle_iff : e = Finsupp.single (0 : Fin 2) (e 0) ↔ e 1 = 0 := by
    rw [fin2_finsupp_eq_single_zero_iff]; simp
  simp only [hsingle_iff]
  by_cases he1 : e 1 = 0
  · cases h0 : e 0 with
    | zero => simp [he1, PowerSeries.coeff_zero_X_mul]
    | succ k =>
      have hpos : 1 ≤ k + 1 := Nat.succ_pos k
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨he1, hpos⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd he1 h), PowerSeries.coeff_succ_X_mul,
        coeff_phiRealPowerSeries, one_div_pow, div_div, mul_comm ((q : ℝ) ^ (k + 1))]
  · simp [he1]

private lemma coeff_X1_pow_mul_subst_X0 (m i j : ℕ) (P : PowerSeries ℝ) :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) j + Finsupp.single (1 : Fin 2) i)
        (MvPowerSeries.X (1 : Fin 2) ^ m * PowerSeries.subst (MvPowerSeries.X 0) P) =
      if m = i then PowerSeries.coeff j P else 0 := by
  let target : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) j + Finsupp.single (1 : Fin 2) i
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul]
  have hle_iff : Finsupp.single (1 : Fin 2) m ≤ target ↔ m ≤ i := by
    rw [Finsupp.le_def]
    refine ⟨fun h ↦ by simpa [target] using h 1, fun h x ↦ ?_⟩
    fin_cases x <;> simp [target, h]
  by_cases hle : m ≤ i
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hle_iff.mpr hle) h), one_mul,
      PowerSeries.coeff_subst_single]
    have hsub0 : ((target - Finsupp.single (1 : Fin 2) m : Fin 2 →₀ ℕ)) 0 = j := by simp [target]
    have hsub1 : ((target - Finsupp.single (1 : Fin 2) m : Fin 2 →₀ ℕ)) 1 = i - m := by
      simp [target]
    have heq_iff :
        target - Finsupp.single (1 : Fin 2) m =
          Finsupp.single (0 : Fin 2)
            (((target - Finsupp.single (1 : Fin 2) m : Fin 2 →₀ ℕ)) 0) ↔ m = i := by
      rw [fin2_finsupp_eq_single_zero_iff, hsub1]; omega
    by_cases hmi : m = i
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (heq_iff.mpr hmi) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hmi h), hsub0]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (heq_iff.mp h) hmi),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hmi)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hle_iff.mp h) hle)]
    have hne : m ≠ i := by omega
    simp [hne]

private lemma E_eq_sum_powersetCard_phiReal (n i j : ℕ) :
    E i j n =
      ∑ s ∈ (Finset.Icc 1 n).powersetCard i,
        PowerSeries.coeff j (PowerSeries.X ^ i * ∏ q ∈ s, phiRealPowerSeries q) := by
  rw [← coeff_masterGenFun_nat]
  have hm : masterGenFun n = ∏ q ∈ Finset.Icc 1 n, (1 + MvPowerSeries.X 1 * masterExpTerm q) := by
    rw [masterGenFun_def]; rfl
  rw [hm, Finset.prod_one_add, map_sum]
  have hterm : ∀ s ∈ (Finset.Icc 1 n).powerset,
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) j + Finsupp.single (1 : Fin 2) i)
          (∏ q ∈ s, (MvPowerSeries.X (1 : Fin 2) * masterExpTerm q)) =
        if s.card = i then
          PowerSeries.coeff j (PowerSeries.X ^ i * ∏ q ∈ s, phiRealPowerSeries q)
        else 0 := by
    intro s _
    have hprod_s :
        ∏ q ∈ s, (MvPowerSeries.X (1 : Fin 2) * masterExpTerm q) =
          MvPowerSeries.X (1 : Fin 2) ^ s.card *
            PowerSeries.subst (MvPowerSeries.X 0)
              (PowerSeries.X ^ s.card * ∏ q ∈ s, phiRealPowerSeries q) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      congr 1
      simp_rw [masterExpTerm_eq_subst_X_mul_phiReal, ← PowerSeries.coe_substAlgHom
        (PowerSeries.HasSubst.X (0 : Fin 2))]
      rw [← map_prod, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hprod_s, coeff_X1_pow_mul_subst_X0]
    split_ifs with hsc
    · rw [hsc]
    · rfl
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  congr 1; ext s
  rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset]

/-- Algebraic formal power series diagonal extraction: for every $r \ge 1$,
$[u^{r-1}] \prod_{q=1}^n (1 + z\,\phi_q(u)) = D_r(n; z)$ in `PowerSeries ℂ`. -/
theorem coeff_prod_one_add_phiPowerSeries {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (z : ℂ) :
    PowerSeries.coeff (r - 1) (∏ q ∈ Finset.Icc 1 n, (1 + PowerSeries.C z * phiPowerSeries q)) =
      diagPoly r n z := by
  rw [Finset.prod_one_add, map_sum]
  have hterm : ∀ s ∈ (Finset.Icc 1 n).powerset,
      PowerSeries.coeff (r - 1) (∏ q ∈ s, (PowerSeries.C z * phiPowerSeries q)) =
        (((PowerSeries.coeff (r - 1) (∏ q ∈ s, phiRealPowerSeries q) : ℝ) : ℂ)) * z ^ s.card := by
    intro s _
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_pow, PowerSeries.coeff_C_mul, mul_comm]
    congr 1
    have hmap : ∏ q ∈ s, phiPowerSeries q =
        (∏ q ∈ s, phiRealPowerSeries q).map Complex.ofRealHom := by
      rw [map_prod]
      exact Finset.prod_congr rfl fun q _ ↦ (map_ofReal_phiRealPowerSeries q).symm
    rw [hmap, PowerSeries.coeff_map]
    rfl
  rw [Finset.sum_congr rfl hterm]
  have hmaps : ∀ s ∈ (Finset.Icc 1 n).powerset, s.card ∈ Finset.range (n + 1) := by
    intro s hs
    rw [Finset.mem_powerset] at hs
    exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ((Finset.card_le_card hs).trans (by simp)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, diagPoly_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilt : ((Finset.Icc 1 n).powerset.filter fun s ↦ s.card = i) =
      (Finset.Icc 1 n).powersetCard i := by
    ext s; rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset]
  have hir : i + r - 1 = (r - 1) + i := by omega
  rw [hfilt, E_eq_sum_powersetCard_phiReal n i (i + r - 1), hir]
  simp_rw [PowerSeries.coeff_X_pow_mul]
  have hconst : ∀ s ∈ (Finset.Icc 1 n).powersetCard i,
      (((PowerSeries.coeff (r - 1) (∏ q ∈ s, phiRealPowerSeries q) : ℝ) : ℂ)) * z ^ s.card =
        (((PowerSeries.coeff (r - 1) (∏ q ∈ s, phiRealPowerSeries q) : ℝ) : ℂ)) * z ^ i :=
    fun s hs ↦ by rw [(Finset.mem_powersetCard.mp hs).2]
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
  push_cast
  rfl

private lemma summable_norm_coeff_phi_mul_pow (q : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ ‖PowerSeries.coeff k (phiPowerSeries q)‖ * R ^ k := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact summable_zero.congr fun k ↦ by simp [coeff_phiPowerSeries]
  · refine (NormedSpace.expSeries_div_summable R).of_nonneg_of_le
      (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR k)) fun k ↦ ?_
    rw [coeff_phiPowerSeries, norm_div, norm_one, norm_mul, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast]
    have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ (k + 1) := one_le_pow₀ (by exact_mod_cast hq)
    have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ k)
    have hden : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) * (q : ℝ) ^ (k + 1) := by
      calc
        (k.factorial : ℝ) = (k.factorial : ℝ) * 1 := (mul_one _).symm
        _ ≤ ((k + 1).factorial : ℝ) * (q : ℝ) ^ (k + 1) :=
          mul_le_mul hfac hq1 zero_le_one (by positivity)
    have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    calc
      1 / (((k + 1).factorial : ℝ) * (q : ℝ) ^ (k + 1)) * R ^ k
        ≤ (1 / (k.factorial : ℝ)) * R ^ k :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hk_pos hden) (pow_nonneg hR k)
      _ = R ^ k / (k.factorial : ℝ) := by ring

private lemma phi_eq_tsum_coeff (q : ℕ) (u : ℂ) :
    phi q u = ∑' k : ℕ, PowerSeries.coeff k (phiPowerSeries q) * u ^ k := by
  rw [phi_def]
  exact tsum_congr fun k ↦ by rw [coeff_phiPowerSeries, one_div_mul_eq_div]

/-- For every $q \in \mathbb{N}$, the analytic factor $\phi_q$ is entire on `ℂ`. -/
theorem differentiable_phi (q : ℕ) : Differentiable ℂ (phi q) := by
  have heq : phi q = fun u : ℂ ↦ ∑' k : ℕ, PowerSeries.coeff k (phiPowerSeries q) * u ^ k :=
    funext (phi_eq_tsum_coeff q)
  rw [heq]
  exact differentiable_tsum_pow_of_summable
    (c := fun k ↦ PowerSeries.coeff k (phiPowerSeries q))
    (fun R hR ↦ summable_norm_coeff_phi_mul_pow q R hR.le)

/-- For every $q \in \mathbb{N}$, $\phi_q$ is smooth of order $\top$ on `ℂ`. -/
theorem contDiff_phi (q : ℕ) : ContDiff ℂ (⊤ : WithTop ℕ∞) (phi q) :=
  (differentiable_phi q).contDiff

/-- Normalized Taylor coefficient of $\phi_q$ at $0$:
$\phi_q^{(k)}(0) / k! = 1 / ((k + 1)!\, q^{k + 1})$. -/
theorem taylorCoeff_phi (q k : ℕ) :
    iteratedDeriv k (phi q) 0 / (k.factorial : ℂ) =
      PowerSeries.coeff k (phiPowerSeries q) := by
  have heq : phi q = fun u : ℂ ↦ ∑' m : ℕ, PowerSeries.coeff m (phiPowerSeries q) * u ^ m :=
    funext (phi_eq_tsum_coeff q)
  rw [heq]
  exact iteratedDeriv_tsum_pow_div_factorial zero_lt_one
    (summable_norm_coeff_phi_mul_pow q 1 zero_le_one) k

/-- Analytic diagonal coefficient extraction: for every $r \ge 1$, $n \ge 0$, and
$z \in \mathbb{C}$, the diagonal generating polynomial $D_r(n; z)$ equals the normalized
$(r - 1)$-st Taylor coefficient at $u = 0$ of $\prod_{q=1}^n (1 + z\,\phi_q(u))$. -/
theorem diagPoly_eq_taylorCoeff {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (z : ℂ) :
    diagPoly r n z =
      iteratedDeriv (r - 1) (fun u : ℂ ↦ ∏ q ∈ Finset.Icc 1 n, (1 + z * phi q u)) 0 /
        ((r - 1).factorial : ℂ) := by
  rw [← coeff_prod_one_add_phiPowerSeries hr n z, PowerSeries.coeff_prod]
  have hcd : ∀ q ∈ Finset.Icc 1 n,
      ContDiffAt ℂ (⊤ : WithTop ℕ∞) (fun u : ℂ ↦ 1 + z * phi q u) 0 :=
    fun q _ ↦ contDiffAt_const.add (contDiffAt_const.mul (contDiff_phi q).contDiffAt)
  rw [iteratedDeriv_finset_prod_div_factorial (Finset.Icc 1 n) (r - 1) hcd]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.prod_congr rfl fun q _ ↦ ?_
  cases hk : e q with
  | zero =>
    simp [iteratedDeriv_zero, phi_zero]
  | succ k =>
    have hcd_mul : ContDiffAt ℂ ((k + 1 : ℕ) : WithTop ℕ∞) (fun u : ℂ ↦ z * phi q u) 0 :=
      (contDiffAt_const.mul (contDiff_phi q).contDiffAt).of_le le_top
    have hcd_phi : ContDiffAt ℂ ((k + 1 : ℕ) : WithTop ℕ∞) (phi q) 0 :=
      (contDiff_phi q).contDiffAt.of_le le_top
    have hadd : (fun u : ℂ ↦ (1 : ℂ) + z * phi q u) =
        (fun _ : ℂ ↦ (1 : ℂ)) + fun u ↦ z * phi q u := rfl
    rw [hadd, iteratedDeriv_add (contDiffAt_const.of_le le_top) hcd_mul,
      iteratedDeriv_const, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), zero_add,
      iteratedDeriv_const_mul z hcd_phi, mul_div_assoc, taylorCoeff_phi,
      map_add, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), zero_add,
      PowerSeries.coeff_C_mul]

/-- Analytic Taylor-coefficient representation of the total diagonal mass $D_r(n; 1)$ for
$r \ge 1$. -/
theorem diagMass_eq_taylorCoeff {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (diagMass r n : ℂ) =
      iteratedDeriv (r - 1) (fun u : ℂ ↦ ∏ q ∈ Finset.Icc 1 n, (1 + phi q u)) 0 /
        ((r - 1).factorial : ℂ) := by
  simpa [diagPoly_one] using diagPoly_eq_taylorCoeff hr n 1

end DiagonalExtraction

section DiagonalPartitionIndexing

private lemma sum_map_add_one (s : Multiset ℕ) :
    (s.map (· + 1)).sum = s.sum + s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]; omega

private lemma parts_eq_filter_two_le_add_replicate_one {N : ℕ} (P : N.Partition) :
    P.parts = P.parts.filter (2 ≤ ·) + Multiset.replicate (P.parts.count 1) 1 := by
  refine (Multiset.filter_add_not (2 ≤ ·) P.parts).symm.trans ?_
  congr 1; ext y
  rw [Multiset.count_filter, Multiset.count_replicate]
  by_cases hy1 : y = 1
  · subst hy1; simp
  · have h1y : 1 ≠ y := Ne.symm hy1
    by_cases hy2 : 2 ≤ y
    · simp [h1y, hy2]
    · have hy0 : y = 0 := by omega
      subst hy0
      have hnot : (0 : ℕ) ∉ P.parts := fun h0 ↦ (Nat.lt_irrefl 0) (P.parts_pos h0)
      simp [Multiset.count_eq_zero_of_notMem hnot]

private lemma map_sub_one_map_add_one_filter_two_le (s : Multiset ℕ) :
    ((s.filter (2 ≤ ·)).map (· - 1)).map (· + 1) = s.filter (2 ≤ ·) := by
  rw [Multiset.map_map]
  refine (Multiset.map_congr rfl fun x hx ↦ ?_).trans (Multiset.map_id _)
  have hx2 : 2 ≤ x := (Multiset.mem_filter.mp hx).2
  dsimp only [Function.comp_apply, id_eq]; omega

private lemma diagSubtype_ext {r : ℕ}
    {a b : {μ : Σ i : ℕ, (i + r - 1).Partition // μ.2.parts.card = μ.1}}
    (hi : a.1.1 = b.1.1) (hp : a.1.2.parts = b.1.2.parts) : a = b := by
  rcases a with ⟨⟨ia, Pa⟩, ha⟩; rcases b with ⟨⟨ib, Pb⟩, hb⟩
  dsimp only at hi hp; subst hi
  exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Nat.Partition.ext hp)))

/-- Explicit bijection for $r \ge 2$ between partitions $\mu$ on the $r$-th diagonal
$|\mu| - \ell(\mu) = r - 1$ (packaged as $\ell(\mu) = i$ and $\mu \vdash i + r - 1$) and pairs
$(\nu, m) \in \mathrm{Part}(r - 1) \times \mathbb{N}$, matching $\mu$ with
$(\nu_1 + 1, \dots, \nu_d + 1, 1^m)$. -/
def equivDiagonalPartitions {r : ℕ} (hr : 2 ≤ r) :
    {μ : Σ i : ℕ, (i + r - 1).Partition // μ.2.parts.card = μ.1} ≃ (r - 1).Partition × ℕ where
  toFun μ :=
    ( { parts := (μ.1.2.parts.filter (2 ≤ ·)).map (· - 1)
        parts_pos := by
          intro y hy
          rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
          have hx2 : 2 ≤ x := (Multiset.mem_filter.mp hx).2
          omega
        parts_sum := by
          set F := μ.1.2.parts.filter (2 ≤ ·)
          set m := μ.1.2.parts.count 1
          have hp : μ.1.2.parts = F + Multiset.replicate m 1 :=
            parts_eq_filter_two_le_add_replicate_one μ.1.2
          have hcard : μ.1.1 = F.card + m := by
            have hc := congrArg Multiset.card hp; simpa [μ.2] using hc
          have hsum_P : μ.1.1 + r - 1 = F.sum + m := by
            have hs := congrArg Multiset.sum hp; simpa [μ.1.2.parts_sum] using hs
          have hF_sum : F.sum = (F.map (· - 1)).sum + F.card := by
            have hmap := congrArg Multiset.sum (map_sub_one_map_add_one_filter_two_le μ.1.2.parts)
            rw [sum_map_add_one, Multiset.card_map] at hmap; exact hmap.symm
          omega },
      μ.1.2.parts.count 1 )
  invFun p :=
    ⟨⟨p.1.parts.card + p.2,
      { parts := p.1.parts.map (· + 1) + Multiset.replicate p.2 1
        parts_pos := by
          intro y hy
          rcases Multiset.mem_add.mp hy with hy1 | hy2
          · rcases Multiset.mem_map.mp hy1 with ⟨x, _, rfl⟩; omega
          · rw [Multiset.mem_replicate] at hy2; omega
        parts_sum := by
          rw [Multiset.sum_add, sum_map_add_one, Multiset.sum_replicate, smul_eq_mul, mul_one,
            p.1.parts_sum]
          omega }⟩,
      by simp⟩
  left_inv μ := by
    refine diagSubtype_ext ?_ ?_
    · dsimp only
      rw [Multiset.card_map]
      have hc := congrArg Multiset.card (parts_eq_filter_two_le_add_replicate_one μ.1.2)
      simpa [μ.2] using hc.symm
    · dsimp only
      rw [map_sub_one_map_add_one_filter_two_le]
      exact (parts_eq_filter_two_le_add_replicate_one μ.1.2).symm
  right_inv p := by
    rcases p with ⟨ν, m⟩
    ext : 1
    · refine Nat.Partition.ext ?_
      dsimp only
      rw [Multiset.filter_add]
      have hfilt1 : (ν.parts.map (· + 1)).filter (2 ≤ ·) = ν.parts.map (· + 1) := by
        refine Multiset.filter_eq_self.mpr fun y hy ↦ ?_
        rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
        have hx1 : 0 < x := ν.parts_pos hx; omega
      have hfilt2 : (Multiset.replicate m 1).filter (2 ≤ ·) = 0 := by
        refine Multiset.filter_eq_nil.mpr fun y hy ↦ ?_
        rw [Multiset.mem_replicate] at hy; omega
      rw [hfilt1, hfilt2, add_zero, Multiset.map_map]
      exact (Multiset.map_congr rfl fun x _ ↦ Nat.add_sub_cancel x 1).trans (Multiset.map_id _)
    · dsimp only
      rw [Multiset.count_add, Multiset.count_replicate_self]
      have hnot1 : (1 : ℕ) ∉ ν.parts.map (· + 1) := by
        intro hmem
        rcases Multiset.mem_map.mp hmem with ⟨x, hx, hx_eq⟩
        have hx1 : 0 < x := ν.parts_pos hx; omega
      rw [Multiset.count_eq_zero_of_notMem hnot1, zero_add]

@[simp]
theorem equivDiagonalPartitions_fst_parts {r : ℕ} (hr : 2 ≤ r)
    (μ : {μ : Σ i : ℕ, (i + r - 1).Partition // μ.2.parts.card = μ.1}) :
    (equivDiagonalPartitions hr μ).1.parts = (μ.1.2.parts.filter (2 ≤ ·)).map (· - 1) := by rfl

@[simp]
theorem equivDiagonalPartitions_snd {r : ℕ} (hr : 2 ≤ r)
    (μ : {μ : Σ i : ℕ, (i + r - 1).Partition // μ.2.parts.card = μ.1}) :
    (equivDiagonalPartitions hr μ).2 = μ.1.2.parts.count 1 := by rfl

@[simp]
theorem equivDiagonalPartitions_symm_fst {r : ℕ} (hr : 2 ≤ r) (p : (r - 1).Partition × ℕ) :
    ((equivDiagonalPartitions hr).symm p).1.1 = p.1.parts.card + p.2 := by rfl

@[simp]
theorem equivDiagonalPartitions_symm_parts {r : ℕ} (hr : 2 ≤ r) (p : (r - 1).Partition × ℕ) :
    ((equivDiagonalPartitions hr).symm p).1.2.parts =
      p.1.parts.map (· + 1) + Multiset.replicate p.2 1 := by rfl

/-- Every partition $\mu$ on the $r$-th diagonal ($r \ge 2$) decomposes into
$(\nu_1 + 1, \dots, \nu_d + 1, 1^m)$ where $(\nu, m) = \mathrm{equivDiagonalPartitions}\;\mu$. -/
theorem parts_eq_of_equivDiagonalPartitions {r : ℕ} (hr : 2 ≤ r)
    (μ : {μ : Σ i : ℕ, (i + r - 1).Partition // μ.2.parts.card = μ.1}) :
    μ.1.2.parts =
      (equivDiagonalPartitions hr μ).1.parts.map (· + 1) +
        Multiset.replicate (equivDiagonalPartitions hr μ).2 1 := by
  have h := congrArg (fun x : {μ : Σ i : ℕ, (i + r - 1).Partition // μ.2.parts.card = μ.1} ↦
    x.1.2.parts) ((equivDiagonalPartitions hr).symm_apply_apply μ)
  simpa only [equivDiagonalPartitions_symm_parts] using h.symm

/-- Filtering parts $\ge 2$ of $(\nu_1 + 1, \dots, \nu_d + 1, 1^m)$ and subtracting $1$ recovers
$\nu$. -/
theorem filter_two_le_map_sub_one_symm {r : ℕ} (hr : 2 ≤ r) (ν : (r - 1).Partition) (m : ℕ) :
    ((((equivDiagonalPartitions hr).symm (ν, m)).1.2.parts.filter (2 ≤ ·)).map (· - 1)) =
      ν.parts := by
  have h := congrArg (fun p : (r - 1).Partition × ℕ ↦ p.1.parts)
    ((equivDiagonalPartitions hr).apply_symm_apply (ν, m))
  simpa only [equivDiagonalPartitions_fst_parts] using h

/-- Counting unit parts in $(\nu_1 + 1, \dots, \nu_d + 1, 1^m)$ recovers $m$. -/
theorem count_one_symm {r : ℕ} (hr : 2 ≤ r) (ν : (r - 1).Partition) (m : ℕ) :
    ((equivDiagonalPartitions hr).symm (ν, m)).1.2.parts.count 1 = m := by
  have h := congrArg Prod.snd ((equivDiagonalPartitions hr).apply_symm_apply (ν, m))
  simpa only [equivDiagonalPartitions_snd] using h

/-- For $r \ge 2$, every partition on the $r$-th diagonal has at least one part (and its indexing
shape $\nu \vdash r - 1$ is nonempty). -/
theorem one_le_parts_card_of_mem_diagonal {r : ℕ} (hr : 2 ≤ r)
    (μ : {μ : Σ i : ℕ, (i + r - 1).Partition // μ.2.parts.card = μ.1}) :
    1 ≤ (equivDiagonalPartitions hr μ).1.parts.card ∧ 1 ≤ μ.1.1 := by
  have hν_pos : 1 ≤ (equivDiagonalPartitions hr μ).1.parts.card := by
    by_contra hlt
    have h0 : (equivDiagonalPartitions hr μ).1.parts = 0 := Multiset.card_eq_zero.mp (by omega)
    have hs := (equivDiagonalPartitions hr μ).1.parts_sum
    rw [h0, Multiset.sum_zero] at hs
    omega
  have hμ_eq := congrArg (fun x : {μ : Σ i : ℕ, (i + r - 1).Partition // μ.2.parts.card = μ.1} ↦
    x.1.1) ((equivDiagonalPartitions hr).symm_apply_apply μ)
  rw [equivDiagonalPartitions_symm_fst] at hμ_eq
  exact ⟨hν_pos, by omega⟩

end DiagonalPartitionIndexing

end Papers.arxiv_2608_22561
