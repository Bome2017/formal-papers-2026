module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitchayut Saengrungkongka, "Sparse $k$-AP
   Covering Sets and the Arithmetic Kakeya Conjecture", arXiv:2609.02041,
   https://arxiv.org/abs/2609.02041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2609_02041.Defs

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_02041.FourierConstruction

/-!
# Probabilistic Sampling and Disproof of the Kiss–Sándor–Yang Conjecture for $k \ge 6$

This module completes the Fourier-analytic construction of Pitchayut Saengrungkongka, *Sparse
$k$-AP Covering Sets and the Arithmetic Kakeya Conjecture* (`arXiv:2609.02041`), by formalizing
the probabilistic sampling step (`lemma_sampling`), combining it with the base-$N$ tensor-power
construction to prove the Fourier covering bound (`thm_fourier`), and deducing the disproof of
the Kiss–Sándor–Yang conjecture for all $k \ge 6$ (`not_kissSandorYangConjecture_of_six_le`).

Instead of constructing an infinite product probability measure, the independent Bernoulli trials
on $\{0, \dots, N - 1\}$ are represented directly via exact finite weighted sums over subsets
$S \subseteq \{0, \dots, N - 1\}$, yielding elementary finite proofs of linearity of expectation,
independence across pairwise disjoint progressions, Markov's inequality, and the union bound in
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_02041.lemma_sampling`: for every `k ≥ 6`, existence of a positive integer
  `N` and a covering block `B ⊆ Finset.range N` with `B.card < (1 / 2) * N ^ ((k - 2) / (k - 1))`
  that `k`-AP covers `Finset.range N`.
- `Papers.arxiv_2609_02041.thm_fourier`: for every `k ≥ 6`, existence of `ε > 0` and a
  `k`-AP covering set `A ⊆ ℕ` with `|A ∩ {0, ..., n}| < n ^ ((k - 2) / (k - 1) - ε)` eventually.
- `Papers.arxiv_2609_02041.not_kissSandorYangConjecture_of_six_le`: disproof of
  `KissSandorYangConjecture k` for all `k ≥ 6`.

## Source correspondence

- `ap_covering_paper.tex`: Section 2 (`sec:fourier`), the
  sampling lemma and Fourier-analytic sparse covering theorem, together with the deduction from
  Section 1 (`conj:general_k`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_02041

section BernoulliSampling

private noncomputable def bernoulliWeight (q : ℕ → ℝ) (E S : Finset ℕ) : ℝ :=
  (∏ i ∈ S, q i) * (∏ i ∈ E \ S, (1 - q i))

private lemma bernoulliWeight_nonneg {q : ℕ → ℝ} {E S : Finset ℕ}
    (hq : ∀ i ∈ E, 0 ≤ q i ∧ q i ≤ 1) (hSE : S ∈ E.powerset) :
    0 ≤ bernoulliWeight q E S := by
  have hS : S ⊆ E := Finset.mem_powerset.mp hSE
  refine mul_nonneg ?_ ?_
  · exact Finset.prod_nonneg fun i hi ↦ (hq i (hS hi)).1
  · exact Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hq i (Finset.sdiff_subset hi)).2

private lemma sum_powerset_bernoulliWeight (q : ℕ → ℝ) (E : Finset ℕ) :
    ∑ S ∈ E.powerset, bernoulliWeight q E S = 1 := by
  have hprod := Finset.prod_add q (fun i ↦ 1 - q i) E
  have h1 : ∏ i ∈ E, (q i + (1 - q i)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    ring
  rw [h1] at hprod
  exact hprod.symm

private lemma bernoulliWeight_union (q : ℕ → ℝ) {E₁ E₂ S₁ S₂ : Finset ℕ}
    (hdisj : Disjoint E₁ E₂) (hS₁ : S₁ ⊆ E₁) (hS₂ : S₂ ⊆ E₂) :
    bernoulliWeight q (E₁ ∪ E₂) (S₁ ∪ S₂) =
      bernoulliWeight q E₁ S₁ * bernoulliWeight q E₂ S₂ := by
  have hS_disj : Disjoint S₁ S₂ := hdisj.mono hS₁ hS₂
  have hdiff_disj : Disjoint (E₁ \ S₁) (E₂ \ S₂) :=
    hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
  have hdiff_eq : (E₁ ∪ E₂) \ (S₁ ∪ S₂) = (E₁ \ S₁) ∪ (E₂ \ S₂) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx | hx, hnot⟩
      · exact Or.inl ⟨hx, fun h ↦ hnot (Or.inl h)⟩
      · exact Or.inr ⟨hx, fun h ↦ hnot (Or.inr h)⟩
    · rintro (⟨hx₁, hxS₁⟩ | ⟨hx₂, hxS₂⟩)
      · refine ⟨Or.inl hx₁, ?_⟩
        rintro (h1 | h2)
        · exact hxS₁ h1
        · exact Finset.disjoint_left.mp hdisj hx₁ (hS₂ h2)
      · refine ⟨Or.inr hx₂, ?_⟩
        rintro (h1 | h2)
        · exact Finset.disjoint_left.mp hdisj (hS₁ h1) hx₂
        · exact hxS₂ h2
  dsimp only [bernoulliWeight]
  rw [Finset.prod_union hS_disj, hdiff_eq, Finset.prod_union hdiff_disj]
  ring

private lemma sum_powerset_union_bernoulliWeight (q : ℕ → ℝ) {E₁ E₂ : Finset ℕ}
    (hdisj : Disjoint E₁ E₂) (f₁ f₂ : Finset ℕ → ℝ) :
    ∑ S ∈ (E₁ ∪ E₂).powerset,
        bernoulliWeight q (E₁ ∪ E₂) S * f₁ (S ∩ E₁) * f₂ (S ∩ E₂) =
      (∑ S₁ ∈ E₁.powerset, bernoulliWeight q E₁ S₁ * f₁ S₁) *
        (∑ S₂ ∈ E₂.powerset, bernoulliWeight q E₂ S₂ * f₂ S₂) := by
  have hbij :
      ∑ p ∈ E₁.powerset ×ˢ E₂.powerset,
          (bernoulliWeight q E₁ p.1 * f₁ p.1) * (bernoulliWeight q E₂ p.2 * f₂ p.2) =
        ∑ S ∈ (E₁ ∪ E₂).powerset,
          bernoulliWeight q (E₁ ∪ E₂) S * f₁ (S ∩ E₁) * f₂ (S ∩ E₂) := by
    refine Finset.sum_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      rw [Finset.mem_powerset]
      exact Finset.union_subset_union hp.1 hp.2
    · intro p hp q' hq' heq
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp hq'
      have hp2E1 : p.2 ∩ E₁ = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right hp.2).symm
      have hq2E1 : q'.2 ∩ E₁ = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right hq'.2).symm
      have hp1E2 : p.1 ∩ E₂ = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hp.1)
      have hq1E2 : q'.1 ∩ E₂ = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hq'.1)
      have h1 : p.1 = q'.1 := by
        have hi := congrArg (· ∩ E₁) heq
        rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr hp.1, Finset.inter_eq_left.mpr hq'.1,
          hp2E1, hq2E1, Finset.union_empty, Finset.union_empty] at hi
        exact hi
      have h2 : p.2 = q'.2 := by
        have hi := congrArg (· ∩ E₂) heq
        rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
          Finset.inter_eq_left.mpr hp.2, Finset.inter_eq_left.mpr hq'.2,
          hp1E2, hq1E2, Finset.empty_union, Finset.empty_union] at hi
        exact hi
      exact Prod.ext h1 h2
    · intro S hS
      rw [Finset.mem_powerset] at hS
      refine ⟨(S ∩ E₁, S ∩ E₂), ?_, ?_⟩
      · simp [Finset.mem_product, Finset.mem_powerset]
      · rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hS]
    · intro p hp
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      have hp2E1 : p.2 ∩ E₁ = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right hp.2).symm
      have hp1E2 : p.1 ∩ E₂ = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hp.1)
      have hi1 : (p.1 ∪ p.2) ∩ E₁ = p.1 := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.1,
          hp2E1, Finset.union_empty]
      have hi2 : (p.1 ∪ p.2) ∩ E₂ = p.2 := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.2,
          hp1E2, Finset.empty_union]
      rw [hi1, hi2, bernoulliWeight_union q hdisj hp.1 hp.2]
      ring
  have hprod_sum :
      ∑ p ∈ E₁.powerset ×ˢ E₂.powerset,
          (bernoulliWeight q E₁ p.1 * f₁ p.1) * (bernoulliWeight q E₂ p.2 * f₂ p.2) =
        (∑ S₁ ∈ E₁.powerset, bernoulliWeight q E₁ S₁ * f₁ S₁) *
          (∑ S₂ ∈ E₂.powerset, bernoulliWeight q E₂ S₂ * f₂ S₂) := by
    rw [Finset.sum_product (f := fun x ↦ (bernoulliWeight q E₁ x.1 * f₁ x.1) *
      (bernoulliWeight q E₂ x.2 * f₂ x.2)), Finset.sum_mul_sum]
  exact hbij.symm.trans hprod_sum

private lemma sum_powerset_bernoulliWeight_mem (q : ℕ → ℝ) {E : Finset ℕ} {i₀ : ℕ}
    (hi₀ : i₀ ∈ E) :
    ∑ S ∈ E.powerset, bernoulliWeight q E S * (if i₀ ∈ S then (1 : ℝ) else 0) = q i₀ := by
  have hunion : ({i₀} : Finset ℕ) ∪ (E \ {i₀}) = E := by
    ext x
    by_cases hx : x = i₀
    · simp [hx, hi₀]
    · simp [hx]
  have hdisj : Disjoint ({i₀} : Finset ℕ) (E \ {i₀}) := Finset.disjoint_singleton_left.mpr (by simp)
  have hsplit := sum_powerset_union_bernoulliWeight q hdisj
    (fun A ↦ if i₀ ∈ A then (1 : ℝ) else 0) (fun _ ↦ 1)
  have hrewrite :
      ∑ S ∈ E.powerset, bernoulliWeight q E S * (if i₀ ∈ S then (1 : ℝ) else 0) =
        ∑ S ∈ (({i₀} : Finset ℕ) ∪ (E \ {i₀})).powerset,
          bernoulliWeight q (({i₀} : Finset ℕ) ∪ (E \ {i₀})) S *
            (if i₀ ∈ S ∩ {i₀} then (1 : ℝ) else 0) * ((fun _ ↦ (1 : ℝ)) (S ∩ (E \ {i₀}))) := by
    rw [hunion]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [mul_one, Finset.mem_inter, Finset.mem_singleton, and_true]
  rw [hrewrite, hsplit]
  have h1 :
      ∑ S₁ ∈ ({i₀} : Finset ℕ).powerset,
          bernoulliWeight q {i₀} S₁ * (if i₀ ∈ S₁ then (1 : ℝ) else 0) = q i₀ := by
    have hpow : ({i₀} : Finset ℕ).powerset = {∅, {i₀}} := by
      ext S
      simp [Finset.mem_powerset, Finset.subset_singleton_iff]
    have hne : (∅ : Finset ℕ) ∉ ({({i₀} : Finset ℕ)} : Finset (Finset ℕ)) := by simp
    rw [hpow, Finset.sum_insert hne, Finset.sum_singleton]
    simp [bernoulliWeight]
  have h2 : ∑ S₂ ∈ (E \ {i₀}).powerset, bernoulliWeight q (E \ {i₀}) S₂ * 1 = 1 := by
    simp [sum_powerset_bernoulliWeight]
  rw [h1, h2, mul_one]

private lemma sum_powerset_bernoulliWeight_card (q : ℕ → ℝ) (E : Finset ℕ) :
    ∑ S ∈ E.powerset, bernoulliWeight q E S * (S.card : ℝ) = ∑ i ∈ E, q i := by
  have hcard : ∀ S ∈ E.powerset,
      (S.card : ℝ) = ∑ i ∈ E, (if i ∈ S then (1 : ℝ) else 0) := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : E.filter (· ∈ S) = S := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hS h, h⟩⟩
    rw [hfilt]
  calc
    ∑ S ∈ E.powerset, bernoulliWeight q E S * (S.card : ℝ)
        = ∑ S ∈ E.powerset, bernoulliWeight q E S * ∑ i ∈ E, (if i ∈ S then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun S hS ↦ by rw [hcard S hS]
    _ = ∑ S ∈ E.powerset, ∑ i ∈ E, bernoulliWeight q E S * (if i ∈ S then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun S _ ↦ Finset.mul_sum _ _ _
    _ = ∑ i ∈ E, ∑ S ∈ E.powerset, bernoulliWeight q E S * (if i ∈ S then (1 : ℝ) else 0) :=
          Finset.sum_comm
    _ = ∑ i ∈ E, q i := by
          refine Finset.sum_congr rfl fun i hi ↦ sum_powerset_bernoulliWeight_mem q hi

private lemma sum_powerset_bernoulliWeight_not_subset (q : ℕ → ℝ) (T : Finset ℕ) :
    ∑ S ∈ T.powerset, bernoulliWeight q T S * (if T ⊆ S then (0 : ℝ) else 1) =
      1 - ∏ i ∈ T, q i := by
  have hsub :
      ∑ S ∈ T.powerset, bernoulliWeight q T S * (if T ⊆ S then (0 : ℝ) else 1) =
        ∑ S ∈ T.powerset, (bernoulliWeight q T S - if S = T then bernoulliWeight q T S else 0) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.mem_powerset] at hS
    by_cases hTS : T ⊆ S
    · have hST : S = T := Finset.Subset.antisymm hS hTS
      simp [hST]
    · have hne : S ≠ T := fun h ↦ hTS (h ▸ Finset.Subset.refl T)
      simp [hTS, hne]
  rw [hsub, Finset.sum_sub_distrib, sum_powerset_bernoulliWeight, Finset.sum_ite_eq']
  simp [Finset.mem_powerset, bernoulliWeight]

private lemma sum_powerset_bernoulliWeight_prod_not_subset (q : ℕ → ℝ) (X : Finset ℕ)
    (T : ℕ → Finset ℕ) :
    ∀ E : Finset ℕ, (∀ x ∈ X, T x ⊆ E) → (X : Set ℕ).PairwiseDisjoint T →
      ∑ S ∈ E.powerset, bernoulliWeight q E S * (∏ x ∈ X, if T x ⊆ S then (0 : ℝ) else 1) =
        ∏ x ∈ X, (1 - ∏ i ∈ T x, q i) := by
  classical
  induction X using Finset.induction_on with
  | empty =>
      intro E _ _
      simp [sum_powerset_bernoulliWeight]
  | insert x X hx ih =>
      intro E hTE hdisj
      have hTxE : T x ⊆ E := hTE x (Finset.mem_insert_self x X)
      have hunion : T x ∪ (E \ T x) = E := Finset.union_sdiff_of_subset hTxE
      have hE_disj : Disjoint (T x) (E \ T x) := disjoint_sdiff_self_right
      have hX_sub : ∀ y ∈ X, T y ⊆ E \ T x := by
        intro y hy
        refine Finset.subset_sdiff.mpr ⟨hTE y (Finset.mem_insert_of_mem hy), ?_⟩
        exact (hdisj (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy))
          (Finset.mem_coe.mpr (Finset.mem_insert_self x X)) (fun h ↦ hx (h ▸ hy)))
      have hdisj_X : (X : Set ℕ).PairwiseDisjoint T :=
        hdisj.subset (by simp)
      have hsplit := sum_powerset_union_bernoulliWeight q hE_disj
        (fun A ↦ if T x ⊆ A then (0 : ℝ) else 1)
        (fun A ↦ ∏ y ∈ X, if T y ⊆ A then (0 : ℝ) else 1)
      have hrewrite :
          ∑ S ∈ E.powerset,
              bernoulliWeight q E S * (∏ z ∈ insert x X, if T z ⊆ S then (0 : ℝ) else 1) =
            ∑ S ∈ (T x ∪ (E \ T x)).powerset,
              bernoulliWeight q (T x ∪ (E \ T x)) S *
                (if T x ⊆ S ∩ T x then (0 : ℝ) else 1) *
                (∏ y ∈ X, if T y ⊆ S ∩ (E \ T x) then (0 : ℝ) else 1) := by
        rw [hunion]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.prod_insert hx]
        have hx_iff : T x ⊆ S ↔ T x ⊆ S ∩ T x := by
          simp [Finset.subset_inter_iff]
        have hy_iff : ∀ y ∈ X, (T y ⊆ S ↔ T y ⊆ S ∩ (E \ T x)) := by
          intro y hy
          have hyE : T y ⊆ E \ T x := hX_sub y hy
          exact ⟨fun hTyS ↦ Finset.subset_inter hTyS hyE,
            fun hTyS ↦ hTyS.trans Finset.inter_subset_left⟩
        have h1 : (if T x ⊆ S then (0 : ℝ) else 1) = if T x ⊆ S ∩ T x then (0 : ℝ) else 1 := by
          simp only [hx_iff]
        have h2 :
            (∏ y ∈ X, if T y ⊆ S then (0 : ℝ) else 1) =
              ∏ y ∈ X, if T y ⊆ S ∩ (E \ T x) then (0 : ℝ) else 1 := by
          refine Finset.prod_congr rfl fun y hy ↦ ?_
          simp only [hy_iff y hy]
        rw [h1, h2, mul_assoc]
      rw [hrewrite, hsplit, sum_powerset_bernoulliWeight_not_subset q (T x),
        ih (E \ T x) hX_sub hdisj_X, Finset.prod_insert hx]

private lemma markov_bernoulli (q : ℕ → ℝ) (E : Finset ℕ)
    (hq : ∀ i ∈ E, 0 ≤ q i ∧ q i ≤ 1) {C : ℝ} (hC : 0 < C)
    (hexp : ∑ i ∈ E, q i < (1 / 2 : ℝ) * C) :
    ∑ S ∈ E.powerset, (if C ≤ (S.card : ℝ) then bernoulliWeight q E S else 0) < 1 / 2 := by
  have hmul :
      C * ∑ S ∈ E.powerset, (if C ≤ (S.card : ℝ) then bernoulliWeight q E S else 0) ≤
        ∑ S ∈ E.powerset, bernoulliWeight q E S * (S.card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS ↦ ?_
    have hw : 0 ≤ bernoulliWeight q E S := bernoulliWeight_nonneg hq hS
    split_ifs with hCS
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hCS hw
    · rw [mul_zero]
      exact mul_nonneg hw (Nat.cast_nonneg _)
  have hlt :
      C * ∑ S ∈ E.powerset, (if C ≤ (S.card : ℝ) then bernoulliWeight q E S else 0) <
        C * (1 / 2 : ℝ) := by
    calc
      C * ∑ S ∈ E.powerset, (if C ≤ (S.card : ℝ) then bernoulliWeight q E S else 0)
          ≤ ∑ S ∈ E.powerset, bernoulliWeight q E S * (S.card : ℝ) := hmul
      _ = ∑ i ∈ E, q i := sum_powerset_bernoulliWeight_card q E
      _ < (1 / 2 : ℝ) * C := hexp
      _ = C * (1 / 2 : ℝ) := mul_comm _ _
  exact lt_of_mul_lt_mul_left hlt hC.le

private lemma exists_good_subset_of_prob_lt (q : ℕ → ℝ) (E : Finset ℕ)
    (hq : ∀ i ∈ E, 0 ≤ q i ∧ q i ≤ 1) {C : ℝ} (hC : 0 < C)
    (hexp : ∑ i ∈ E, q i < (1 / 2 : ℝ) * C)
    (bad : Finset ℕ → ℕ → Prop) [∀ S a, Decidable (bad S a)]
    (hbad : ∀ a ∈ E,
      ∑ S ∈ E.powerset, (if bad S a then bernoulliWeight q E S else 0) ≤ 1 / (2 * (E.card : ℝ))) :
    ∃ S ∈ E.powerset, (S.card : ℝ) < C ∧ ∀ a ∈ E, ¬ bad S a := by
  classical
  have h1 :
      ∑ S ∈ E.powerset, (if C ≤ (S.card : ℝ) then bernoulliWeight q E S else 0) < 1 / 2 :=
    markov_bernoulli q E hq hC hexp
  have h2 :
      ∑ S ∈ E.powerset, (if ∃ a ∈ E, bad S a then bernoulliWeight q E S else 0) ≤ 1 / 2 := by
    have hpt : ∀ S ∈ E.powerset,
        (if ∃ a ∈ E, bad S a then bernoulliWeight q E S else 0) ≤
          ∑ a ∈ E, (if bad S a then bernoulliWeight q E S else 0) := by
      intro S hS
      have hw : 0 ≤ bernoulliWeight q E S := bernoulliWeight_nonneg hq hS
      split_ifs with hex
      · obtain ⟨a, haE, hba⟩ := hex
        have hle : (if bad S a then bernoulliWeight q E S else 0) ≤
            ∑ a' ∈ E, (if bad S a' then bernoulliWeight q E S else 0) :=
          Finset.single_le_sum (f := fun a' ↦ if bad S a' then bernoulliWeight q E S else 0)
            (fun a' _ ↦ by split_ifs <;> linarith) haE
        simpa [hba] using hle
      · exact Finset.sum_nonneg fun a' _ ↦ by split_ifs <;> linarith
    calc
      ∑ S ∈ E.powerset, (if ∃ a ∈ E, bad S a then bernoulliWeight q E S else 0)
          ≤ ∑ S ∈ E.powerset, ∑ a ∈ E, (if bad S a then bernoulliWeight q E S else 0) :=
            Finset.sum_le_sum hpt
      _ = ∑ a ∈ E, ∑ S ∈ E.powerset, (if bad S a then bernoulliWeight q E S else 0) :=
            Finset.sum_comm
      _ ≤ ∑ _a ∈ E, (1 / (2 * (E.card : ℝ))) := Finset.sum_le_sum hbad
      _ = (E.card : ℝ) * (1 / (2 * (E.card : ℝ))) := by simp
      _ ≤ 1 / 2 := by
            by_cases hE0 : E.card = 0
            · simp [hE0]
            · have hEpos : (E.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE0
              field_simp [hEpos]
              exact le_rfl
  have hunion :
      ∑ S ∈ E.powerset,
          (if C ≤ (S.card : ℝ) ∨ ∃ a ∈ E, bad S a then bernoulliWeight q E S else 0) <
        ∑ S ∈ E.powerset, bernoulliWeight q E S := by
    have hpt : ∀ S ∈ E.powerset,
        (if C ≤ (S.card : ℝ) ∨ ∃ a ∈ E, bad S a then bernoulliWeight q E S else 0) ≤
          (if C ≤ (S.card : ℝ) then bernoulliWeight q E S else 0) +
            (if ∃ a ∈ E, bad S a then bernoulliWeight q E S else 0) := by
      intro S hS
      have hw : 0 ≤ bernoulliWeight q E S := bernoulliWeight_nonneg hq hS
      by_cases hC_le : C ≤ (S.card : ℝ) <;> by_cases hEx : ∃ a ∈ E, bad S a <;>
        simp [hC_le, hEx, hw]
    calc
      ∑ S ∈ E.powerset,
          (if C ≤ (S.card : ℝ) ∨ ∃ a ∈ E, bad S a then bernoulliWeight q E S else 0)
          ≤ ∑ S ∈ E.powerset,
              ((if C ≤ (S.card : ℝ) then bernoulliWeight q E S else 0) +
                (if ∃ a ∈ E, bad S a then bernoulliWeight q E S else 0)) :=
            Finset.sum_le_sum hpt
      _ = (∑ S ∈ E.powerset, (if C ≤ (S.card : ℝ) then bernoulliWeight q E S else 0)) +
            (∑ S ∈ E.powerset, (if ∃ a ∈ E, bad S a then bernoulliWeight q E S else 0)) :=
          Finset.sum_add_distrib
      _ < 1 / 2 + 1 / 2 := add_lt_add_of_lt_of_le h1 h2
      _ = 1 := by norm_num
      _ = ∑ S ∈ E.powerset, bernoulliWeight q E S := (sum_powerset_bernoulliWeight q E).symm
  by_contra hnone
  push Not at hnone
  have heq :
      ∑ S ∈ E.powerset,
          (if C ≤ (S.card : ℝ) ∨ ∃ a ∈ E, bad S a then bernoulliWeight q E S else 0) =
        ∑ S ∈ E.powerset, bernoulliWeight q E S := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hbadS : C ≤ (S.card : ℝ) ∨ ∃ a ∈ E, bad S a := by
      by_cases hC_le : C ≤ (S.card : ℝ)
      · exact Or.inl hC_le
      · exact Or.inr (hnone S hS (lt_of_not_ge hC_le))
    simp [hbadS]
  linarith

end BernoulliSampling

section ArithmeticEstimates

private lemma sum_Ico_rpow_neg_inv_lt {k Q : ℕ} (hk : 6 ≤ k) (hQ : 1 ≤ Q) :
    ∑ r ∈ Finset.Ico 1 Q, (r : ℝ) ^ (-(1 / ((k : ℝ) - 1))) <
      (5 / 4 : ℝ) * (Q : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)) := by
  let α : ℝ := 1 / ((k : ℝ) - 1)
  let β : ℝ := ((k : ℝ) - 2) / ((k : ℝ) - 1)
  have hk_sub : (5 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hkm2_pos : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hβ_pos : 0 < β := div_pos hkm2_pos hkm1_pos
  have hβ_ge : (4 / 5 : ℝ) ≤ β := by
    dsimp only [β]
    rw [le_div_iff₀ hkm1_pos]
    have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hβ_le_one : β ≤ 1 := by
    dsimp only [β]
    rw [div_le_one hkm1_pos]
    linarith
  have hβ_sub : β - 1 = -α := by
    dsimp only [α, β]
    field_simp [hkm1_pos.ne']
    ring
  have hstep : ∀ r : ℕ, 1 ≤ r →
      β * (r : ℝ) ^ (-α) ≤ (r : ℝ) ^ β - ((r - 1 : ℕ) : ℝ) ^ β := by
    intro r hr
    by_cases hr1 : r = 1
    · subst hr1
      simp only [Nat.cast_one, Real.one_rpow, mul_one, tsub_self, CharP.cast_eq_zero]
      rw [Real.zero_rpow hβ_pos.ne', sub_zero]
      exact hβ_le_one
    · have hr2 : 2 ≤ r := by omega
      have ha_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
      have hab : ((r - 1 : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : r - 1 < r)
      have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub hr, Nat.cast_one]
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ β) (Set.Icc ((r - 1 : ℕ) : ℝ) (r : ℝ)) := by
        refine ContinuousOn.rpow_const continuousOn_id fun t ht ↦ ?_
        left
        exact ne_of_gt (lt_of_lt_of_le ha_pos ht.1)
      have hderiv : ∀ t ∈ Set.Ioo ((r - 1 : ℕ) : ℝ) (r : ℝ),
          HasDerivAt (fun t : ℝ ↦ t ^ β) (β * t ^ (β - 1)) t := by
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1.le
        simpa [mul_one] using Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ β)
        (fun t ↦ β * t ^ (β - 1)) hab hcont hderiv
      have hc_pos : 0 < c := lt_of_lt_of_le ha_pos hc_mem.1.le
      have hden : (r : ℝ) - ((r - 1 : ℕ) : ℝ) = 1 := by linarith
      rw [hden, div_one] at hc_eq
      have hpow_le : (r : ℝ) ^ (-α) ≤ c ^ (-α) := by
        refine Real.rpow_le_rpow_of_nonpos hc_pos hc_mem.2.le ?_
        dsimp only [α]
        have : 0 ≤ 1 / ((k : ℝ) - 1) := div_nonneg zero_le_one hkm1_pos.le
        linarith
      calc
        β * (r : ℝ) ^ (-α) ≤ β * c ^ (-α) := mul_le_mul_of_nonneg_left hpow_le hβ_pos.le
        _ = β * c ^ (β - 1) := by rw [hβ_sub]
        _ = (r : ℝ) ^ β - ((r - 1 : ℕ) : ℝ) ^ β := hc_eq
  have hsum_le :
      β * ∑ r ∈ Finset.Ico 1 Q, (r : ℝ) ^ (-α) ≤ ((Q - 1 : ℕ) : ℝ) ^ β := by
    have hmul :
        β * ∑ r ∈ Finset.Ico 1 Q, (r : ℝ) ^ (-α) ≤
          ∑ r ∈ Finset.Ico 1 Q, ((r : ℝ) ^ β - ((r - 1 : ℕ) : ℝ) ^ β) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun r hr ↦ hstep r (Finset.mem_Ico.mp hr).1
    have htele :
        ∑ r ∈ Finset.Ico 1 Q, ((r : ℝ) ^ β - ((r - 1 : ℕ) : ℝ) ^ β) =
          ((Q - 1 : ℕ) : ℝ) ^ β := by
      have hshift :
          ∑ r ∈ Finset.Ico 1 Q, ((r : ℝ) ^ β - ((r - 1 : ℕ) : ℝ) ^ β) =
            ∑ m ∈ Finset.range (Q - 1), (((m + 1 : ℕ) : ℝ) ^ β - (m : ℝ) ^ β) := by
        refine Finset.sum_bij (fun r _ ↦ r - 1) ?_ ?_ ?_ ?_
        · intro r hr
          rw [Finset.mem_Ico] at hr
          rw [Finset.mem_range]
          omega
        · intro r₁ hr₁ r₂ hr₂ heq
          rw [Finset.mem_Ico] at hr₁ hr₂
          omega
        · intro m hm
          rw [Finset.mem_range] at hm
          refine ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro r hr
          rw [Finset.mem_Ico] at hr
          have : r - 1 + 1 = r := by omega
          rw [this]
      rw [hshift, Finset.sum_range_sub (fun m : ℕ ↦ (m : ℝ) ^ β) (Q - 1)]
      simp [hβ_pos.ne']
    exact hmul.trans_eq htele
  have hQ_lt : ((Q - 1 : ℕ) : ℝ) ^ β < (Q : ℝ) ^ β := by
    refine Real.rpow_lt_rpow (Nat.cast_nonneg _) ?_ hβ_pos
    exact_mod_cast (by omega : Q - 1 < Q)
  have hstrict : β * ∑ r ∈ Finset.Ico 1 Q, (r : ℝ) ^ (-α) < (Q : ℝ) ^ β :=
    hsum_le.trans_lt hQ_lt
  have hsum_nonneg : 0 ≤ ∑ r ∈ Finset.Ico 1 Q, (r : ℝ) ^ (-α) :=
    Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h45 : (4 / 5 : ℝ) * ∑ r ∈ Finset.Ico 1 Q, (r : ℝ) ^ (-α) < (Q : ℝ) ^ β := by
    have hmul45 : (4 / 5 : ℝ) * ∑ r ∈ Finset.Ico 1 Q, (r : ℝ) ^ (-α) ≤
        β * ∑ r ∈ Finset.Ico 1 Q, (r : ℝ) ^ (-α) :=
      mul_le_mul_of_nonneg_right hβ_ge hsum_nonneg
    exact hmul45.trans_lt hstrict
  dsimp only [α, β] at h45
  linarith

private lemma hundred_mul_sq_le_ten_pow {k : ℕ} (hk : 6 ≤ k) : 100 * k ^ 2 ≤ 10 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hsq : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
      calc
        100 * (k + 1) ^ 2 ≤ 100 * (4 * k ^ 2) := Nat.mul_le_mul_left 100 hsq
        _ = 4 * (100 * k ^ 2) := by ring
        _ ≤ 10 * (100 * k ^ 2) := by omega
        _ ≤ 10 * 10 ^ k := Nat.mul_le_mul_left 10 ih
        _ = 10 ^ (k + 1) := by ring

private lemma hundred_mul_sq_pow_le {k : ℕ} (hk : 6 ≤ k) :
    (100 * k ^ 2) ^ (k - 1) ≤ 10 ^ (k ^ 2) := by
  have h1 : (100 * k ^ 2) ^ (k - 1) ≤ (10 ^ k) ^ (k - 1) :=
    Nat.pow_le_pow_left (hundred_mul_sq_le_ten_pow hk) (k - 1)
  have h2 : (10 ^ k) ^ (k - 1) = 10 ^ (k * (k - 1)) := (pow_mul 10 k (k - 1)).symm
  have h3 : 10 ^ (k * (k - 1)) ≤ 10 ^ (k ^ 2) := by
    refine Nat.pow_le_pow_right (by decide) ?_
    have hk_le : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
    simpa [sq] using hk_le
  exact h1.trans (h2.trans_le h3)

private lemma sum_range_zmod_shift (Q : ℕ) [NeZero Q] (a : ℕ) (h : ZMod Q → ℝ) :
    ∑ y ∈ Finset.range Q, h ((a + y : ℕ) : ZMod Q) = ∑ z : ZMod Q, h z := by
  refine Finset.sum_bij (fun y _ ↦ ((a + y : ℕ) : ZMod Q)) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro y₁ hy₁ y₂ hy₂ heq
    rw [Finset.mem_range] at hy₁ hy₂
    have heq' : (y₁ : ZMod Q) = (y₂ : ZMod Q) := by
      push_cast at heq
      exact add_left_cancel heq
    have hval := congrArg ZMod.val heq'
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hy₁,
      Nat.mod_eq_of_lt hy₂] at hval
  · intro z _
    let r : ℕ := (z - (a : ZMod Q)).val
    have hr : r < Q := ZMod.val_lt _
    refine ⟨r, Finset.mem_range.mpr hr, ?_⟩
    push_cast
    dsimp only [r]
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  · intro _ _
    rfl

private lemma sum_range_mul_zmod (Q : ℕ) [NeZero Q] (m a : ℕ) (h : ZMod Q → ℝ) :
    ∑ y ∈ Finset.range (m * Q), h ((a + y : ℕ) : ZMod Q) = (m : ℝ) * ∑ z : ZMod Q, h z := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
      have hsplit : (m + 1) * Q = m * Q + Q := by ring
      rw [hsplit, Finset.sum_range_add]
      have h2 :
          ∑ y ∈ Finset.range Q, h ((a + (m * Q + y) : ℕ) : ZMod Q) =
            ∑ z : ZMod Q, h z := by
        simpa [add_assoc] using sum_range_zmod_shift Q (a + m * Q) h
      rw [ih a, h2]
      push_cast
      ring

end ArithmeticEstimates

section SamplingConstruction

private noncomputable def samplingProb (k Q : ℕ) (g : ZMod Q → ℝ) (x : ℕ) : ℝ :=
  let r := x / (10 * k ^ 2 * Q)
  if r = 0 then 1
  else (1 / (100 * (k : ℝ) ^ 2)) *
    (((r * Q : ℕ) : ℝ) ^ (-(1 / ((k : ℝ) - 1)))) * g (x : ZMod Q)

private lemma samplingProb_bounds {k Q : ℕ} (hk : 6 ≤ k) (hQ : 2 ≤ Q) {g : ZMod Q → ℝ}
    (hg : ∀ z : ZMod Q, 0 < g z ∧ g z < (Q : ℝ) ^ (1 / (100 * k : ℝ))) (x : ℕ) :
    0 ≤ samplingProb k Q g x ∧ samplingProb k Q g x ≤ 1 := by
  dsimp only [samplingProb]
  split_ifs with hr
  · norm_num
  · have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hα_pos : (0 : ℝ) < 1 / ((k : ℝ) - 1) := div_pos zero_lt_one hkm1_pos
    have hα_le : 1 / (100 * k : ℝ) ≤ 1 / ((k : ℝ) - 1) := by
      refine div_le_div_of_nonneg_left zero_le_one hkm1_pos ?_
      have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hQ_gt1 : (1 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 1 < Q)
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
    have hr1 : 1 ≤ x / (10 * k ^ 2 * Q) := Nat.pos_of_ne_zero hr
    have hrQ_ge : Q ≤ (x / (10 * k ^ 2 * Q)) * Q := by
      simpa using Nat.mul_le_mul_right Q hr1
    have hrQ_pos : (0 : ℝ) < (((x / (10 * k ^ 2 * Q)) * Q : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < (x / (10 * k ^ 2 * Q)) * Q)
    have hg_pos : 0 < g (x : ZMod Q) := (hg (x : ZMod Q)).1
    have hg_le : g (x : ZMod Q) ≤ (((x / (10 * k ^ 2 * Q)) * Q : ℕ) : ℝ) ^ (1 / ((k : ℝ) - 1)) :=
      calc
        g (x : ZMod Q) ≤ (Q : ℝ) ^ (1 / (100 * k : ℝ)) := (hg (x : ZMod Q)).2.le
        _ ≤ (Q : ℝ) ^ (1 / ((k : ℝ) - 1)) :=
            Real.rpow_le_rpow_of_exponent_le hQ_gt1.le hα_le
        _ ≤ (((x / (10 * k ^ 2 * Q)) * Q : ℕ) : ℝ) ^ (1 / ((k : ℝ) - 1)) :=
            Real.rpow_le_rpow hQ_pos.le (Nat.cast_le.mpr hrQ_ge) hα_pos.le
    have hprod_le :
        (((x / (10 * k ^ 2 * Q)) * Q : ℕ) : ℝ) ^ (-(1 / ((k : ℝ) - 1))) * g (x : ZMod Q) ≤ 1 := by
      calc
        (((x / (10 * k ^ 2 * Q)) * Q : ℕ) : ℝ) ^ (-(1 / ((k : ℝ) - 1))) * g (x : ZMod Q)
            ≤ (((x / (10 * k ^ 2 * Q)) * Q : ℕ) : ℝ) ^ (-(1 / ((k : ℝ) - 1))) *
                (((x / (10 * k ^ 2 * Q)) * Q : ℕ) : ℝ) ^ (1 / ((k : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hg_le (Real.rpow_nonneg hrQ_pos.le _)
        _ = 1 := by rw [← Real.rpow_add hrQ_pos, neg_add_cancel, Real.rpow_zero]
    have hk2_ge1 : (1 : ℝ) ≤ 100 * (k : ℝ) ^ 2 := by
      have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    constructor
    · positivity
    · calc
        (1 / (100 * (k : ℝ) ^ 2)) *
            (((x / (10 * k ^ 2 * Q)) * Q : ℕ) : ℝ) ^ (-(1 / ((k : ℝ) - 1))) * g (x : ZMod Q)
            = (1 / (100 * (k : ℝ) ^ 2)) *
                ((((x / (10 * k ^ 2 * Q)) * Q : ℕ) : ℝ) ^ (-(1 / ((k : ℝ) - 1))) *
                  g (x : ZMod Q)) := mul_assoc _ _ _
        _ ≤ (1 / (100 * (k : ℝ) ^ 2)) * 1 :=
              mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ ≤ 1 := by
              rw [mul_one, one_div]
              exact inv_le_one_of_one_le₀ hk2_ge1

private lemma samplingProb_sum_lt {k Q : ℕ} (hk : 6 ≤ k) (hQ : 2 ≤ Q)
    (hMQ : (80 * k ^ 2) ^ 2 ≤ Q) {g : ZMod Q → ℝ}
    (hg_exp : have : NeZero Q := ⟨by omega⟩; uniformExp Q g = 1) :
    ∑ x ∈ Finset.range (10 * k ^ 2 * Q ^ 2), samplingProb k Q g x <
      (1 / 2 : ℝ) *
        ((1 / 2 : ℝ) * ((10 * k ^ 2 * Q ^ 2 : ℕ) : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1))) := by
  have : NeZero Q := ⟨by omega⟩
  let blockLen : ℕ := 10 * k ^ 2 * Q
  let N : ℕ := Q * blockLen
  have hN_eq : 10 * k ^ 2 * Q ^ 2 = N := by dsimp only [N, blockLen]; ring
  have hQ_pos : 0 < Q := by omega
  have hblock_pos : 0 < blockLen := by dsimp only [blockLen]; positivity
  let α : ℝ := 1 / ((k : ℝ) - 1)
  let β : ℝ := ((k : ℝ) - 2) / ((k : ℝ) - 1)
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hkm2_pos : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hβ_pos : 0 < β := div_pos hkm2_pos hkm1_pos
  have hQ_gt1 : (1 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 1 < Q)
  have hQ_pos_r : (0 : ℝ) < (Q : ℝ) := by positivity
  rw [hN_eq]
  have hsplit :
      ∑ x ∈ Finset.range N, samplingProb k Q g x =
        ∑ r ∈ Finset.range Q, ∑ y ∈ Finset.range blockLen,
          samplingProb k Q g (r * blockLen + y) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun x _ ↦ (x / blockLen, x % blockLen)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_range] at hx
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨Nat.div_lt_of_lt_mul (by simpa [N, mul_comm] using hx), Nat.mod_lt x hblock_pos⟩
    · intro x₁ _ x₂ _ heq
      have hdiv : x₁ / blockLen = x₂ / blockLen := congrArg Prod.fst heq
      have hmod : x₁ % blockLen = x₂ % blockLen := congrArg Prod.snd heq
      rw [← Nat.div_add_mod x₁ blockLen, ← Nat.div_add_mod x₂ blockLen, mul_comm blockLen,
        mul_comm blockLen, hdiv, hmod]
    · intro q' hq'
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq'
      refine ⟨q'.1 * blockLen + q'.2, Finset.mem_range.mpr ?_, ?_⟩
      · calc
          q'.1 * blockLen + q'.2 < q'.1 * blockLen + blockLen := Nat.add_lt_add_left hq'.2 _
          _ = (q'.1 + 1) * blockLen := by ring
          _ ≤ Q * blockLen := Nat.mul_le_mul_right blockLen (by omega)
      · ext
        · dsimp only
          rw [add_comm, Nat.add_mul_div_right _ _ hblock_pos, Nat.div_eq_of_lt hq'.2, zero_add]
        · dsimp only
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq'.2]
    · intro x _
      dsimp only
      rw [mul_comm (x / blockLen) blockLen, Nat.div_add_mod]
  have hr0 :
      ∑ y ∈ Finset.range blockLen, samplingProb k Q g (0 * blockLen + y) =
        10 * (k : ℝ) ^ 2 * (Q : ℝ) := by
    have hterm : ∀ y ∈ Finset.range blockLen, samplingProb k Q g (0 * blockLen + y) = 1 := by
      intro y hy
      rw [Finset.mem_range] at hy
      have hdiv : (0 * blockLen + y) / (10 * k ^ 2 * Q) = 0 := by
        rw [zero_mul, zero_add]
        exact Nat.div_eq_of_lt hy
      dsimp only [samplingProb]
      rw [hdiv]
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    dsimp only [blockLen]
    push_cast
    ring
  have hr_ge1 : ∀ r ∈ Finset.Ico 1 Q,
      ∑ y ∈ Finset.range blockLen, samplingProb k Q g (r * blockLen + y) =
        (1 / 10 : ℝ) * (Q : ℝ) ^ β * (r : ℝ) ^ (-α) := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hr0_ne : r ≠ 0 := by omega
    have hterm : ∀ y ∈ Finset.range blockLen,
        samplingProb k Q g (r * blockLen + y) =
          (1 / (100 * (k : ℝ) ^ 2)) * (((r * Q : ℕ) : ℝ) ^ (-α)) *
            g ((r * blockLen + y : ℕ) : ZMod Q) := by
      intro y hy
      rw [Finset.mem_range] at hy
      have hdiv : (r * blockLen + y) / blockLen = r := by
        rw [add_comm, Nat.add_mul_div_right _ _ hblock_pos, Nat.div_eq_of_lt hy, zero_add]
      dsimp only [samplingProb, α]
      change (if (r * blockLen + y) / blockLen = 0 then 1 else _) = _
      rw [hdiv]
      simp [hr0_ne]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum_g :
        ∑ y ∈ Finset.range blockLen, g ((r * blockLen + y : ℕ) : ZMod Q) =
          10 * (k : ℝ) ^ 2 * (Q : ℝ) := by
      have hbl : blockLen = (10 * k ^ 2) * Q := rfl
      rw [hbl, sum_range_mul_zmod Q (10 * k ^ 2) (r * ((10 * k ^ 2) * Q)) g]
      have hsum_zmod : ∑ z : ZMod Q, g z = (Q : ℝ) := by
        have h : uniformExp Q g = 1 := hg_exp
        rw [uniformExp_def, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (NeZero.ne Q))] at h
        exact h
      rw [hsum_zmod]
      push_cast
      ring
    rw [hsum_g]
    have hrQ_mul : (((r * Q : ℕ) : ℝ) ^ (-α)) = (r : ℝ) ^ (-α) * (Q : ℝ) ^ (-α) := by
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hQ_exp : (Q : ℝ) ^ (-α) * (Q : ℝ) = (Q : ℝ) ^ β := by
      have hpow : (Q : ℝ) ^ (-α) * (Q : ℝ) ^ (1 : ℝ) = (Q : ℝ) ^ (-α + 1) :=
        (Real.rpow_add hQ_pos_r (-α) 1).symm
      have hexp_eq : -α + 1 = β := by
        dsimp only [α, β]
        field_simp [hkm1_pos.ne']
        ring
      simpa [hexp_eq] using hpow
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    calc
      (1 / (100 * (k : ℝ) ^ 2)) * (((r * Q : ℕ) : ℝ) ^ (-α)) * (10 * (k : ℝ) ^ 2 * (Q : ℝ))
          = ((10 * (k : ℝ) ^ 2) / (100 * (k : ℝ) ^ 2)) *
              ((Q : ℝ) ^ (-α) * (Q : ℝ)) * (r : ℝ) ^ (-α) := by
            rw [hrQ_mul]
            ring
      _ = (1 / 10 : ℝ) * (Q : ℝ) ^ β * (r : ℝ) ^ (-α) := by
            rw [hQ_exp]
            field_simp [hk_ne]
            ring
  have hsplit_Q : Finset.range Q = insert 0 (Finset.Ico 1 Q) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_not_mem : (0 : ℕ) ∉ Finset.Ico 1 Q := by simp
  have htotal_lt :
      ∑ x ∈ Finset.range N, samplingProb k Q g x <
        10 * (k : ℝ) ^ 2 * (Q : ℝ) + (1 / 8 : ℝ) * (Q : ℝ) ^ (2 * β) := by
    rw [hsplit, hsplit_Q, Finset.sum_insert h0_not_mem, hr0]
    have hIco :
        ∑ r ∈ Finset.Ico 1 Q, ∑ y ∈ Finset.range blockLen,
            samplingProb k Q g (r * blockLen + y) =
          (1 / 10 : ℝ) * (Q : ℝ) ^ β * ∑ r ∈ Finset.Ico 1 Q, (r : ℝ) ^ (-α) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hr_ge1
    rw [hIco]
    have hlt_rpow := sum_Ico_rpow_neg_inv_lt hk (by omega : 1 ≤ Q)
    have hQβ_pos : 0 < (Q : ℝ) ^ β := Real.rpow_pos_of_pos hQ_pos_r β
    have hmul_lt :
        (1 / 10 : ℝ) * (Q : ℝ) ^ β * ∑ r ∈ Finset.Ico 1 Q, (r : ℝ) ^ (-α) <
          (1 / 10 : ℝ) * (Q : ℝ) ^ β * ((5 / 4 : ℝ) * (Q : ℝ) ^ β) :=
      mul_lt_mul_of_pos_left hlt_rpow (by positivity)
    have hcoeff :
        (1 / 10 : ℝ) * (Q : ℝ) ^ β * ((5 / 4 : ℝ) * (Q : ℝ) ^ β) =
          (1 / 8 : ℝ) * (Q : ℝ) ^ (2 * β) := by
      have hQQ : (Q : ℝ) ^ β * (Q : ℝ) ^ β = (Q : ℝ) ^ (2 * β) := by
        rw [← Real.rpow_add hQ_pos_r, two_mul]
      calc
        (1 / 10 : ℝ) * (Q : ℝ) ^ β * ((5 / 4 : ℝ) * (Q : ℝ) ^ β)
            = (1 / 8 : ℝ) * ((Q : ℝ) ^ β * (Q : ℝ) ^ β) := by ring
        _ = (1 / 8 : ℝ) * (Q : ℝ) ^ (2 * β) := by rw [hQQ]
    linarith
  have hfirst_le : 10 * (k : ℝ) ^ 2 * (Q : ℝ) ≤ (1 / 8 : ℝ) * (Q : ℝ) ^ (2 * β) := by
    have h2β_ge : (3 / 2 : ℝ) ≤ 2 * β := by
      dsimp only [β]
      rw [mul_div_assoc', le_div_iff₀ hkm1_pos]
      have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hhalf_le : (1 / 2 : ℝ) ≤ 2 * β - 1 := by linarith
    have hQ_rpow_ge : 80 * (k : ℝ) ^ 2 ≤ (Q : ℝ) ^ (2 * β - 1) := by
      have hM_le : (80 * (k : ℝ) ^ 2) ^ 2 ≤ (Q : ℝ) := by exact_mod_cast hMQ
      have hsqrt_le : 80 * (k : ℝ) ^ 2 ≤ (Q : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : ((80 * (k : ℝ) ^ 2) ^ 2) ^ (1 / 2 : ℝ) ≤ (Q : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hM_le (by norm_num)
        have h2 : ((80 * (k : ℝ) ^ 2) ^ 2) ^ (1 / 2 : ℝ) = 80 * (k : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        linarith
      exact hsqrt_le.trans (Real.rpow_le_rpow_of_exponent_le hQ_gt1.le hhalf_le)
    have hmulQ := mul_le_mul_of_nonneg_right hQ_rpow_ge hQ_pos_r.le
    have hQ2β : (Q : ℝ) ^ (2 * β - 1) * (Q : ℝ) = (Q : ℝ) ^ (2 * β) := by
      have h := Real.rpow_add hQ_pos_r (2 * β - 1) 1
      simpa using h.symm
    rw [hQ2β] at hmulQ
    linarith
  have hQN_le : (Q : ℝ) ^ (2 * β) ≤ (N : ℝ) ^ β := by
    have hQ2_le_N : (Q : ℝ) ^ (2 : ℝ) ≤ (N : ℝ) := by
      have hnat : Q ^ 2 ≤ N := by
        rw [← hN_eq]
        have : 1 ≤ 10 * k ^ 2 := by nlinarith
        simpa using Nat.mul_le_mul_right (Q ^ 2) this
      simpa using (Nat.cast_le (α := ℝ).mpr hnat)
    have h1 : ((Q : ℝ) ^ (2 : ℝ)) ^ β = (Q : ℝ) ^ (2 * β) := by
      rw [← Real.rpow_mul hQ_pos_r.le]
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) hQ2_le_N hβ_pos.le
  change ∑ x ∈ Finset.range N, samplingProb k Q g x < (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ β)
  linarith

private lemma samplingProb_bad_le {k Q : ℕ} (hk : 6 ≤ k) (hQ : 2 ≤ Q)
    (hMQ : (80 * k ^ 2) ^ 2 ≤ Q) {g : ZMod Q → ℝ}
    (hg_bounds : ∀ z : ZMod Q, 0 < g z ∧ g z < (Q : ℝ) ^ (1 / (100 * k : ℝ)))
    (hg_prod : have : NeZero Q := ⟨by omega⟩
      ∀ a : ZMod Q, (50 : ℝ) ^ (k ^ 2) * Real.log (Q : ℝ) <
        uniformExp Q (fun x ↦ ∏ j ∈ Finset.Ico 1 k, g (a - (j : ZMod Q) * x)))
    {a : ℕ} (haN : a ∈ Finset.range (10 * k ^ 2 * Q ^ 2))
    [∀ S : Finset ℕ, Decidable (¬ ∃ d : ℕ, ∀ j ∈ Finset.Ico 1 k, j * d ≤ a ∧ a - j * d ∈ S)] :
    ∑ S ∈ (Finset.range (10 * k ^ 2 * Q ^ 2)).powerset,
        (if ¬ ∃ d : ℕ, ∀ j ∈ Finset.Ico 1 k, j * d ≤ a ∧ a - j * d ∈ S
         then bernoulliWeight (samplingProb k Q g) (Finset.range (10 * k ^ 2 * Q ^ 2)) S
         else 0) ≤
      1 / (2 * ((Finset.range (10 * k ^ 2 * Q ^ 2)).card : ℝ)) := by
  classical
  have : NeZero Q := ⟨by omega⟩
  let blockLen : ℕ := 10 * k ^ 2 * Q
  let N : ℕ := 10 * k ^ 2 * Q ^ 2
  let p : ℕ → ℝ := samplingProb k Q g
  have hp_bounds : ∀ x ∈ Finset.range N, 0 ≤ p x ∧ p x ≤ 1 :=
    fun x _ ↦ samplingProb_bounds hk hQ hg_bounds x
  have hQ_pos : 0 < Q := by omega
  have hblock_pos : 0 < blockLen := by dsimp only [blockLen]; positivity
  have hN_eq : N = Q * blockLen := by dsimp only [N, blockLen]; ring
  rw [Finset.mem_range] at haN
  let n : ℕ := a / blockLen
  have ha_lt_Qbl : a < Q * blockLen := hN_eq ▸ haN
  have hn_lt_Q : n < Q := Nat.div_lt_of_lt_mul (by simpa [mul_comm Q blockLen] using ha_lt_Qbl)
  by_cases hn0 : n = 0
  · have ha_lt : a < blockLen := by
      by_contra hge
      have : 1 ≤ a / blockLen := Nat.div_pos (not_lt.mp hge) hblock_pos
      omega
    have hp_a : p a = 1 := by
      dsimp only [p, samplingProb]
      change (if a / blockLen = 0 then 1 else _) = 1
      rw [Nat.div_eq_of_lt ha_lt]
      rfl
    have hzero : ∀ S ∈ (Finset.range N).powerset,
        (if ¬ ∃ d : ℕ, ∀ j ∈ Finset.Ico 1 k, j * d ≤ a ∧ a - j * d ∈ S
         then bernoulliWeight p (Finset.range N) S else 0) = 0 := by
      intro S _
      by_cases hbadS : ¬ ∃ d : ℕ, ∀ j ∈ Finset.Ico 1 k, j * d ≤ a ∧ a - j * d ∈ S
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbadS h]
        have ha_not_S : a ∉ S := by
          intro haS
          apply hbadS
          exact ⟨0, fun _ _ ↦ by simpa using haS⟩
        have ha_diff : a ∈ Finset.range N \ S :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr haN, ha_not_S⟩
        have hprod0 : ∏ i ∈ Finset.range N \ S, (1 - p i) = 0 := by
          refine Finset.prod_eq_zero ha_diff ?_
          rw [hp_a, sub_self]
        dsimp only [bernoulliWeight]
        rw [hprod0, mul_zero]
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h hbadS
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
    positivity
  · have hn_ge1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hna_le : n * blockLen ≤ a := by
      simpa [mul_comm] using Nat.div_mul_le_self a blockLen
    have ha_lt_succ : a < (n + 1) * blockLen := by
      have h1 := Nat.div_add_mod a blockLen
      have h2 := Nat.mod_lt a hblock_pos
      dsimp only [n]
      nlinarith
    let α : ℝ := 1 / ((k : ℝ) - 1)
    have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hα_pos : 0 < α := div_pos zero_lt_one hkm1_pos
    have hα_exp_le : 1 / (100 * k : ℝ) ≤ α := by
      dsimp only [α]
      refine div_le_div_of_nonneg_left zero_le_one hkm1_pos ?_
      have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hQ_gt1 : (1 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 1 < Q)
    have hQ_pos_r : (0 : ℝ) < (Q : ℝ) := by positivity
    let X : Finset ℕ := Finset.Ico (k * n * Q) ((k + 1) * n * Q)
    let T : ℕ → Finset ℕ := fun x ↦ (Finset.Ico 1 k).image (fun j ↦ a - j * x)
    have hjx_le : ∀ x ∈ X, ∀ j ∈ Finset.Ico 1 k, j * x ≤ a := by
      intro x hx j hj
      rw [Finset.mem_Ico] at hx hj
      have hjk : j ≤ k - 1 := by omega
      have hx_le : x ≤ (k + 1) * n * Q := by omega
      have hk2_id : (k - 1) * ((k + 1) * n * Q) = (k ^ 2 - 1) * n * Q := by
        zify [show 1 ≤ k by omega, show 1 ≤ k ^ 2 by nlinarith]
        ring
      calc
        j * x ≤ (k - 1) * ((k + 1) * n * Q) := Nat.mul_le_mul hjk hx_le
        _ = (k ^ 2 - 1) * n * Q := hk2_id
        _ ≤ 10 * k ^ 2 * n * Q := by
              have hk2 : k ^ 2 - 1 ≤ 10 * k ^ 2 := by omega
              exact Nat.mul_le_mul_right Q (Nat.mul_le_mul_right n hk2)
        _ = n * blockLen := by dsimp only [blockLen]; ring
        _ ≤ a := hna_le
    have hTX : ∀ x ∈ X, T x ⊆ Finset.range N := by
      intro x _ y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨j, _, rfl⟩
      rw [Finset.mem_range]
      omega
    have hdisj_T : (X : Set ℕ).PairwiseDisjoint T := by
      intro x₁ hx₁ x₂ hx₂ hne
      rw [Finset.mem_coe, Finset.mem_Ico] at hx₁ hx₂
      rw [Function.onFun, Finset.disjoint_left]
      intro y hy₁ hy₂
      rw [Finset.mem_image] at hy₁ hy₂
      rcases hy₁ with ⟨u, hu, hy₁⟩
      rcases hy₂ with ⟨v, hv, hy₂⟩
      rw [Finset.mem_Ico] at hu hv
      have hu_le : u * x₁ ≤ a := hjx_le x₁ (Finset.mem_Ico.mpr hx₁) u (Finset.mem_Ico.mpr hu)
      have hv_le : v * x₂ ≤ a := hjx_le x₂ (Finset.mem_Ico.mpr hx₂) v (Finset.mem_Ico.mpr hv)
      have huv_eq : u * x₁ = v * x₂ := by omega
      rcases lt_trichotomy u v with huv | rfl | hvu
      · have hx₁_lt : u * x₁ < u * ((k + 1) * (n * Q)) := by
          have : x₁ < (k + 1) * (n * Q) := by linarith [hx₁.2]
          exact Nat.mul_lt_mul_of_pos_left this hu.1
        have hx₂_ge : v * (k * (n * Q)) ≤ v * x₂ := by
          have : k * (n * Q) ≤ x₂ := by linarith [hx₂.1]
          exact Nat.mul_le_mul_left v this
        have hmid : u * ((k + 1) * (n * Q)) ≤ v * (k * (n * Q)) := by
          have h1 : u * (k + 1) ≤ v * k := by
            have huv1 : (u : ℤ) + 1 ≤ (v : ℤ) := by exact_mod_cast huv
            have hvk : (v : ℤ) ≤ (k : ℤ) - 1 := by omega
            have hin : (u : ℤ) * ((k : ℤ) + 1) ≤ (v : ℤ) * (k : ℤ) := by nlinarith
            exact_mod_cast hin
          calc
            u * ((k + 1) * (n * Q)) = (u * (k + 1)) * (n * Q) := by ring
            _ ≤ (v * k) * (n * Q) := Nat.mul_le_mul_right (n * Q) h1
            _ = v * (k * (n * Q)) := by ring
        omega
      · exact hne (Nat.eq_of_mul_eq_mul_left hu.1 huv_eq)
      · have hx₂_lt : v * x₂ < v * ((k + 1) * (n * Q)) := by
          have : x₂ < (k + 1) * (n * Q) := by linarith [hx₂.2]
          exact Nat.mul_lt_mul_of_pos_left this hv.1
        have hx₁_ge : u * (k * (n * Q)) ≤ u * x₁ := by
          have : k * (n * Q) ≤ x₁ := by linarith [hx₁.1]
          exact Nat.mul_le_mul_left u this
        have hmid : v * ((k + 1) * (n * Q)) ≤ u * (k * (n * Q)) := by
          have h1 : v * (k + 1) ≤ u * k := by
            have hvu1 : (v : ℤ) + 1 ≤ (u : ℤ) := by exact_mod_cast hvu
            have huk : (u : ℤ) ≤ (k : ℤ) - 1 := by omega
            have hin : (v : ℤ) * ((k : ℤ) + 1) ≤ (u : ℤ) * (k : ℤ) := by nlinarith
            exact_mod_cast hin
          calc
            v * ((k + 1) * (n * Q)) = (v * (k + 1)) * (n * Q) := by ring
            _ ≤ (u * k) * (n * Q) := Nat.mul_le_mul_right (n * Q) h1
            _ = u * (k * (n * Q)) := by ring
        omega
    have hbad_le : ∀ S ∈ (Finset.range N).powerset,
        (if ¬ ∃ d : ℕ, ∀ j ∈ Finset.Ico 1 k, j * d ≤ a ∧ a - j * d ∈ S
         then bernoulliWeight p (Finset.range N) S else 0) ≤
          bernoulliWeight p (Finset.range N) S *
            ∏ x ∈ X, (if T x ⊆ S then (0 : ℝ) else 1) := by
      intro S hS
      have hw : 0 ≤ bernoulliWeight p (Finset.range N) S :=
        bernoulliWeight_nonneg hp_bounds hS
      by_cases hbadS : ¬ ∃ d : ℕ, ∀ j ∈ Finset.Ico 1 k, j * d ≤ a ∧ a - j * d ∈ S
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbadS h]
        have hprod1 : ∏ x ∈ X, (if T x ⊆ S then (0 : ℝ) else 1) = 1 := by
          refine Finset.prod_eq_one fun x hx ↦ ?_
          have hnot : ¬ T x ⊆ S := by
            intro hTxS
            apply hbadS
            exact ⟨x, fun j hj ↦ ⟨hjx_le x hx j hj, hTxS (Finset.mem_image.mpr ⟨j, hj, rfl⟩)⟩⟩
          simp [hnot]
        rw [hprod1, mul_one]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbadS]
        exact mul_nonneg hw (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
    have hprod_eq := sum_powerset_bernoulliWeight_prod_not_subset p X T (Finset.range N)
      hTX hdisj_T
    let u : ℕ → ℝ := fun x ↦
      (1 / ((10 : ℝ) ^ (k ^ 2) * ((n * Q : ℕ) : ℝ))) *
        ∏ j ∈ Finset.Ico 1 k, g ((a : ZMod Q) - (j : ZMod Q) * (x : ZMod Q))
    have hu_bound : ∀ x ∈ X,
        0 ≤ 1 - ∏ i ∈ T x, p i ∧ 1 - ∏ i ∈ T x, p i ≤ Real.exp (-u x) := by
      intro x hx
      have hT_le1 : ∏ i ∈ T x, p i ≤ 1 :=
        Finset.prod_le_one₀ (fun i hi ↦ (hp_bounds i (hTX x hx hi)).1)
          (fun i hi ↦ (hp_bounds i (hTX x hx hi)).2)
      have hT_inj : Set.InjOn (fun j ↦ a - j * x) (Finset.Ico 1 k : Set ℕ) := by
        intro j₁ hj₁ j₂ hj₂ heq
        have hjx1 := hjx_le x hx j₁ hj₁
        have hjx2 := hjx_le x hx j₂ hj₂
        have hx_pos : 0 < x := by
          rw [Finset.mem_Ico] at hx
          have : 0 < k * n * Q := by positivity
          omega
        have hmul_eq : j₁ * x = j₂ * x := by
          dsimp only at heq
          zify [hjx1, hjx2] at heq
          exact_mod_cast (by linarith : (j₁ * x : ℤ) = (j₂ * x : ℤ))
        exact Nat.eq_of_mul_eq_mul_right hx_pos hmul_eq
      have hprod_T : ∏ i ∈ T x, p i = ∏ j ∈ Finset.Ico 1 k, p (a - j * x) := by
        dsimp only [T]
        exact Finset.prod_image hT_inj
      have hpt_j : ∀ j ∈ Finset.Ico 1 k,
          (1 / (100 * (k : ℝ) ^ 2)) * (((n * Q : ℕ) : ℝ) ^ (-α)) *
              g ((a : ZMod Q) - (j : ZMod Q) * (x : ZMod Q)) ≤
            p (a - j * x) := by
        intro j hj
        have hjx := hjx_le x hx j hj
        have hzmod : ((a - j * x : ℕ) : ZMod Q) = (a : ZMod Q) - (j : ZMod Q) * (x : ZMod Q) := by
          rw [Nat.cast_sub hjx, Nat.cast_mul]
        rw [← hzmod]
        have hr_le_n : (a - j * x) / blockLen ≤ n := by
          have hle : a - j * x < (n + 1) * blockLen := lt_of_le_of_lt (Nat.sub_le a _) ha_lt_succ
          exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hle))
        dsimp only [p, samplingProb]
        change _ ≤ if (a - j * x) / blockLen = 0 then 1 else _
        split_ifs with hr0
        · have hnQ_pos : (0 : ℝ) < ((n * Q : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_pos hn_ge1 hQ_pos)
          have hnQ_ge_Q : Q ≤ n * Q := by
            simpa using Nat.mul_le_mul_right Q hn_ge1
          have hg_le : g ((a - j * x : ℕ) : ZMod Q) ≤ ((n * Q : ℕ) : ℝ) ^ α := by
            calc
              g ((a - j * x : ℕ) : ZMod Q) ≤ (Q : ℝ) ^ (1 / (100 * k : ℝ)) :=
                  (hg_bounds _).2.le
              _ ≤ (Q : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hQ_gt1.le hα_exp_le
              _ ≤ ((n * Q : ℕ) : ℝ) ^ α :=
                  Real.rpow_le_rpow hQ_pos_r.le (Nat.cast_le.mpr hnQ_ge_Q) hα_pos.le
          have hmul1 : ((n * Q : ℕ) : ℝ) ^ (-α) * g ((a - j * x : ℕ) : ZMod Q) ≤ 1 := by
            calc
              ((n * Q : ℕ) : ℝ) ^ (-α) * g ((a - j * x : ℕ) : ZMod Q)
                  ≤ ((n * Q : ℕ) : ℝ) ^ (-α) * ((n * Q : ℕ) : ℝ) ^ α :=
                    mul_le_mul_of_nonneg_left hg_le (Real.rpow_nonneg hnQ_pos.le _)
              _ = 1 := by rw [← Real.rpow_add hnQ_pos, neg_add_cancel, Real.rpow_zero]
          have hk2_ge1 : (1 : ℝ) ≤ 100 * (k : ℝ) ^ 2 := by
            have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            nlinarith
          calc
            (1 / (100 * (k : ℝ) ^ 2)) * ((n * Q : ℕ) : ℝ) ^ (-α) *
                g ((a - j * x : ℕ) : ZMod Q)
                = (1 / (100 * (k : ℝ) ^ 2)) *
                    (((n * Q : ℕ) : ℝ) ^ (-α) * g ((a - j * x : ℕ) : ZMod Q)) := mul_assoc _ _ _
            _ ≤ (1 / (100 * (k : ℝ) ^ 2)) * 1 :=
                  mul_le_mul_of_nonneg_left hmul1 (by positivity)
            _ ≤ 1 := by
                  rw [mul_one, one_div]
                  exact inv_le_one_of_one_le₀ hk2_ge1
        · have hr1 : 1 ≤ (a - j * x) / blockLen := Nat.pos_of_ne_zero hr0
          have hrQ_pos : (0 : ℝ) < ((((a - j * x) / blockLen) * Q : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_pos hr1 hQ_pos)
          have hrQ_le : (((a - j * x) / blockLen) * Q : ℕ) ≤ n * Q :=
            Nat.mul_le_mul_right Q hr_le_n
          have hrpow_le :
              ((n * Q : ℕ) : ℝ) ^ (-α) ≤
                ((((a - j * x) / blockLen) * Q : ℕ) : ℝ) ^ (-α) := by
            refine Real.rpow_le_rpow_of_nonpos hrQ_pos (Nat.cast_le.mpr hrQ_le) ?_
            linarith [hα_pos]
          have hg_nonneg : 0 ≤ g ((a - j * x : ℕ) : ZMod Q) := (hg_bounds _).1.le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrpow_le (by positivity)) hg_nonneg
      have hprod_lb :
          (1 / ((100 * (k : ℝ) ^ 2) ^ (k - 1) * ((n * Q : ℕ) : ℝ))) *
              ∏ j ∈ Finset.Ico 1 k, g ((a : ZMod Q) - (j : ZMod Q) * (x : ZMod Q)) ≤
            ∏ i ∈ T x, p i := by
        rw [hprod_T]
        have hprod_ge := Finset.prod_le_prod₀
          (fun j _ ↦ by
            have := (hg_bounds ((a : ZMod Q) - (j : ZMod Q) * (x : ZMod Q))).1
            positivity)
          hpt_j
        have hsplit_prod :
            ∏ j ∈ Finset.Ico 1 k,
                (1 / (100 * (k : ℝ) ^ 2)) * (((n * Q : ℕ) : ℝ) ^ (-α)) *
                  g ((a : ZMod Q) - (j : ZMod Q) * (x : ZMod Q)) =
              (1 / ((100 * (k : ℝ) ^ 2) ^ (k - 1) * ((n * Q : ℕ) : ℝ))) *
                ∏ j ∈ Finset.Ico 1 k, g ((a : ZMod Q) - (j : ZMod Q) * (x : ZMod Q)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.prod_const, Nat.card_Ico]
          have hpow_nQ : (((n * Q : ℕ) : ℝ) ^ (-α)) ^ (k - 1) =
              ((n * Q : ℕ) : ℝ)⁻¹ := by
            have hnQ_nonneg : (0 : ℝ) ≤ ((n * Q : ℕ) : ℝ) := Nat.cast_nonneg _
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnQ_nonneg]
            have hexp_eq : -α * ((k - 1 : ℕ) : ℝ) = -1 := by
              have hk1 : 1 ≤ k := by omega
              rw [Nat.cast_sub hk1, Nat.cast_one]
              dsimp only [α]
              field_simp [hkm1_pos.ne']
            rw [hexp_eq, Real.rpow_neg_one]
          rw [hpow_nQ, one_div_pow, one_div, ← mul_inv, ← one_div]
        exact hsplit_prod ▸ hprod_ge
      have hu_le : u x ≤ ∏ i ∈ T x, p i := by
        have hpow10 : ((100 * k ^ 2) ^ (k - 1) : ℝ) ≤ (10 : ℝ) ^ (k ^ 2) := by
          exact_mod_cast hundred_mul_sq_pow_le hk
        have hnQ_pos : (0 : ℝ) < ((n * Q : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_pos hn_ge1 hQ_pos)
        have hden_le : (100 * (k : ℝ) ^ 2) ^ (k - 1) * ((n * Q : ℕ) : ℝ) ≤
            (10 : ℝ) ^ (k ^ 2) * ((n * Q : ℕ) : ℝ) := by
          have hpow_cast : (100 * (k : ℝ) ^ 2) ^ (k - 1) ≤ (10 : ℝ) ^ (k ^ 2) := by
            simpa using hpow10
          exact mul_le_mul_of_nonneg_right hpow_cast hnQ_pos.le
        have hinv_le : 1 / ((10 : ℝ) ^ (k ^ 2) * ((n * Q : ℕ) : ℝ)) ≤
            1 / ((100 * (k : ℝ) ^ 2) ^ (k - 1) * ((n * Q : ℕ) : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) hden_le
        have hg_prod_nonneg : 0 ≤ ∏ j ∈ Finset.Ico 1 k,
            g ((a : ZMod Q) - (j : ZMod Q) * (x : ZMod Q)) :=
          Finset.prod_nonneg fun _ _ ↦ (hg_bounds _).1.le
        exact (mul_le_mul_of_nonneg_right hinv_le hg_prod_nonneg).trans hprod_lb
      refine ⟨sub_nonneg.mpr hT_le1, ?_⟩
      have hexp1 : 1 - u x ≤ Real.exp (-u x) := by linarith [Real.add_one_le_exp (-u x)]
      linarith
    have hprod_le_exp :
        ∏ x ∈ X, (1 - ∏ i ∈ T x, p i) ≤ Real.exp (- ∑ x ∈ X, u x) := by
      calc
        ∏ x ∈ X, (1 - ∏ i ∈ T x, p i)
            ≤ ∏ x ∈ X, Real.exp (-u x) :=
              Finset.prod_le_prod₀ (fun x hx ↦ (hu_bound x hx).1)
                (fun x hx ↦ (hu_bound x hx).2)
        _ = Real.exp (∑ x ∈ X, -u x) := (Real.exp_sum X (fun x ↦ -u x)).symm
        _ = Real.exp (- ∑ x ∈ X, u x) := by rw [Finset.sum_neg_distrib]
    have hsum_u_gt : 100 * Real.log (Q : ℝ) < ∑ x ∈ X, u x := by
      let F : ZMod Q → ℝ := fun z ↦
        ∏ j ∈ Finset.Ico 1 k, g ((a : ZMod Q) - (j : ZMod Q) * z)
      have hX_sum : ∑ x ∈ X, F (x : ZMod Q) = ((n * Q : ℕ) : ℝ) * uniformExp Q F := by
        have hX_eq : X = Finset.Ico (k * n * Q) (k * n * Q + n * Q) := by
          dsimp only [X]
          congr 1
          ring
        have hIco_eq :
            ∑ x ∈ X, F (x : ZMod Q) =
              ∑ y ∈ Finset.range (n * Q), F ((k * n * Q + y : ℕ) : ZMod Q) := by
          rw [hX_eq]
          refine Finset.sum_bij (fun x _ ↦ x - k * n * Q) ?_ ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_Ico] at hx
            rw [Finset.mem_range]
            omega
          · intro x₁ hx₁ x₂ hx₂ heq
            rw [Finset.mem_Ico] at hx₁ hx₂
            omega
          · intro y hy
            rw [Finset.mem_range] at hy
            refine ⟨k * n * Q + y, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro x hx
            rw [Finset.mem_Ico] at hx
            have : k * n * Q + (x - k * n * Q) = x := by omega
            rw [this]
        rw [hIco_eq, sum_range_mul_zmod Q n (k * n * Q) F, uniformExp_def]
        have hQ_ne : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
        push_cast
        field_simp [hQ_ne]
      have hsum_u_eq : ∑ x ∈ X, u x = (1 / (10 : ℝ) ^ (k ^ 2)) * uniformExp Q F := by
        dsimp only [u]
        rw [← Finset.mul_sum]
        change (1 / ((10 : ℝ) ^ (k ^ 2) * ((n * Q : ℕ) : ℝ))) * ∑ x ∈ X, F (x : ZMod Q) = _
        rw [hX_sum]
        have hnQ_ne : ((n * Q : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.mul_pos hn_ge1 hQ_pos).ne'
        field_simp [hnQ_ne]
      have hF_gt : (50 : ℝ) ^ (k ^ 2) * Real.log (Q : ℝ) < uniformExp Q F :=
        hg_prod (a : ZMod Q)
      have h5_gt : (100 : ℝ) ≤ (5 : ℝ) ^ (k ^ 2) := by
        have hk3 : 3 ≤ k ^ 2 := by nlinarith
        have h5 : (100 : ℝ) ≤ (5 : ℝ) ^ 3 := by norm_num
        exact h5.trans (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 5) hk3)
      have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos hQ_gt1
      calc
        100 * Real.log (Q : ℝ)
            ≤ (5 : ℝ) ^ (k ^ 2) * Real.log (Q : ℝ) :=
              mul_le_mul_of_nonneg_right h5_gt hlogQ_pos.le
        _ = (1 / (10 : ℝ) ^ (k ^ 2)) * ((50 : ℝ) ^ (k ^ 2) * Real.log (Q : ℝ)) := by
              have hpow50 : (50 : ℝ) ^ (k ^ 2) = (5 : ℝ) ^ (k ^ 2) * (10 : ℝ) ^ (k ^ 2) := by
                rw [← mul_pow]
                norm_num
              rw [hpow50]
              field_simp
        _ < (1 / (10 : ℝ) ^ (k ^ 2)) * uniformExp Q F :=
              mul_lt_mul_of_pos_left hF_gt (by positivity)
        _ = ∑ x ∈ X, u x := hsum_u_eq.symm
    have hexp_lt : Real.exp (- ∑ x ∈ X, u x) < 1 / (Q : ℝ) ^ 100 := by
      have hlt_exp : Real.exp (- ∑ x ∈ X, u x) < Real.exp (- (100 * Real.log (Q : ℝ))) :=
        Real.exp_lt_exp.mpr (by linarith)
      have heq_exp : Real.exp (- (100 * Real.log (Q : ℝ))) = 1 / (Q : ℝ) ^ 100 := by
        rw [Real.exp_neg, show (100 : ℝ) * Real.log (Q : ℝ) = ((100 : ℕ) : ℝ) * Real.log (Q : ℝ)
          by norm_num, Real.exp_nat_mul, Real.exp_log hQ_pos_r, one_div]
      exact hlt_exp.trans_eq heq_exp
    have hQ100_ge : 2 * N ≤ Q ^ 100 := by
      have h2N : 2 * N = 20 * k ^ 2 * Q ^ 2 := by dsimp only [N]; ring
      have h20k2_le_Q : 20 * k ^ 2 ≤ Q := by
        have : 20 * k ^ 2 ≤ (80 * k ^ 2) ^ 2 := by nlinarith
        exact this.trans hMQ
      have hQ_le_Q98 : Q ≤ Q ^ 98 := Nat.le_self_pow (by decide : 98 ≠ 0) Q
      calc
        2 * N = (20 * k ^ 2) * Q ^ 2 := by rw [h2N]
        _ ≤ Q ^ 98 * Q ^ 2 := Nat.mul_le_mul_right (Q ^ 2) (h20k2_le_Q.trans hQ_le_Q98)
        _ = Q ^ 100 := by ring
    have hinv_le : 1 / (Q : ℝ) ^ 100 ≤ 1 / (2 * ((Finset.range N).card : ℝ)) := by
      rw [Finset.card_range]
      have hcast : 2 * (N : ℝ) ≤ (Q : ℝ) ^ 100 := by exact_mod_cast hQ100_ge
      exact one_div_le_one_div_of_le (by positivity) hcast
    calc
      ∑ S ∈ (Finset.range N).powerset,
          (if ¬ ∃ d : ℕ, ∀ j ∈ Finset.Ico 1 k, j * d ≤ a ∧ a - j * d ∈ S
           then bernoulliWeight p (Finset.range N) S else 0)
          ≤ ∑ S ∈ (Finset.range N).powerset,
              bernoulliWeight p (Finset.range N) S *
                ∏ x ∈ X, (if T x ⊆ S then (0 : ℝ) else 1) :=
            Finset.sum_le_sum hbad_le
      _ = ∏ x ∈ X, (1 - ∏ i ∈ T x, p i) := hprod_eq
      _ ≤ Real.exp (- ∑ x ∈ X, u x) := hprod_le_exp
      _ ≤ 1 / (Q : ℝ) ^ 100 := hexp_lt.le
      _ ≤ 1 / (2 * ((Finset.range N).card : ℝ)) := hinv_le

end SamplingConstruction

section SamplingAndFourier

/-- **Sampling lemma**: for every `k ≥ 6`, there exist `N > 0` and a subset `B ⊆ Finset.range N`
with `B.card < (1 / 2) * N ^ ((k - 2) / (k - 1))` such that every `a ∈ Finset.range N` admits
`d : ℕ` with `j * d ≤ a` and `a - j * d ∈ B` for all `1 ≤ j < k`. -/
theorem lemma_sampling {k : ℕ} (hk : 6 ≤ k) :
    ∃ N : ℕ, 0 < N ∧ ∃ B : Finset ℕ, B ⊆ Finset.range N ∧
      (B.card : ℝ) < (1 / 2 : ℝ) * (N : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)) ∧
      ∀ a ∈ Finset.range N, ∃ d : ℕ,
        ∀ j ∈ Finset.Ico 1 k, j * d ≤ a ∧ a - j * d ∈ B := by
  classical
  obtain ⟨Q, hQ2, hMQ, g, hg_bounds, hg_exp, hg_prod⟩ :=
    exists_smoothing_of_le hk ((80 * k ^ 2) ^ 2)
  have : NeZero Q := ⟨by omega⟩
  let N : ℕ := 10 * k ^ 2 * Q ^ 2
  have hN_pos : 0 < N := by dsimp only [N]; positivity
  let C : ℝ := (1 / 2 : ℝ) * (N : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1))
  have hC_pos : 0 < C := by positivity
  let bad : Finset ℕ → ℕ → Prop :=
    fun S a ↦ ¬ ∃ d : ℕ, ∀ j ∈ Finset.Ico 1 k, j * d ≤ a ∧ a - j * d ∈ S
  obtain ⟨B, hBN, hB_card, hB_cov⟩ := exists_good_subset_of_prob_lt
    (samplingProb k Q g) (Finset.range N)
    (fun x _ ↦ samplingProb_bounds hk hQ2 hg_bounds x)
    hC_pos
    (samplingProb_sum_lt hk hQ2 hMQ hg_exp)
    bad
    (fun a ha ↦ samplingProb_bad_le hk hQ2 hMQ hg_bounds hg_prod ha)
  refine ⟨N, hN_pos, B, Finset.mem_powerset.mp hBN, hB_card, fun a ha ↦ ?_⟩
  have hnot := hB_cov a ha
  dsimp only [bad] at hnot
  push Not at hnot
  exact hnot

/-- **Fourier-analytic sparse covering theorem**: for every `k ≥ 6`, there exist `ε > 0` and a
`k`-AP covering set `A ⊆ ℕ` such that `|A ∩ {0, ..., n}| < n ^ ((k - 2) / (k - 1) - ε)` for all
sufficiently large `n`. -/
theorem thm_fourier {k : ℕ} (hk : 6 ≤ k) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ A : Set ℕ, IsAPCovering k A ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ((A ∩ Set.Icc 0 n).ncard : ℝ) < (n : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1) - ε) := by
  obtain ⟨N, hN_pos, B, _, hB_card, hB_cov⟩ := lemma_sampling hk
  have hN2 : 2 ≤ N := by
    by_contra hlt
    have hN1 : N = 1 := by omega
    have h0 : 0 ∈ B := zero_mem_of_apCovering_range (by omega) hN_pos hB_cov
    have hcard1 : (1 : ℝ) ≤ (B.card : ℝ) := Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨0, h0⟩)
    rw [hN1, Nat.cast_one, Real.one_rpow, mul_one] at hB_card
    linarith
  have hrpow_pos : 0 < (N : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN_pos) _
  have hB_card_lt : (B.card : ℝ) < (N : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)) := by
    linarith
  obtain ⟨hcov, ε, hε_pos, hevent⟩ :=
    exists_eventually_ncard_lt_rpow_baseNDigitSet (by omega) hN2 hB_cov hB_card_lt
  exact ⟨ε, hε_pos, baseNDigitSet N B, hcov, hevent⟩

/-- Disproof of the **Kiss–Sándor–Yang conjecture** for every `k ≥ 6`. -/
theorem not_kissSandorYangConjecture_of_six_le {k : ℕ} (hk : 6 ≤ k) :
    ¬ KissSandorYangConjecture k := by
  intro hKSY
  obtain ⟨c, hc_pos, hc_spec⟩ := hKSY
  obtain ⟨ε, hε_pos, A, hA_cov, hA_lt⟩ := thm_fourier hk
  have hfreq := hc_spec A hA_cov
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((1 / c) ^ (1 / ε))
  have hpow_gt : ∀ᶠ n : ℕ in Filter.atTop, 1 / c < (n : ℝ) ^ ε := by
    refine Filter.eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ ?_⟩
    have h1c_pos : 0 < 1 / c := one_div_pos.mpr hc_pos
    have hn_gt : (1 / c) ^ (1 / ε) < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left N₀ 1) hn))
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg h1c_pos.le _) hn_gt hε_pos
    rwa [← Real.rpow_mul h1c_pos.le, one_div_mul_cancel hε_pos.ne', Real.rpow_one] at hpow
  have hge1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n :=
    Filter.eventually_atTop.mpr ⟨1, fun _ hn ↦ hn⟩
  have hcomb : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ n ∧ 1 / c < (n : ℝ) ^ ε ∧
        ((A ∩ Set.Icc 0 n).ncard : ℝ) < (n : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1) - ε) :=
    hge1.and (hpow_gt.and hA_lt)
  obtain ⟨n, hn_freq, hn1, hpow_n, hlt_n⟩ := (hfreq.and_eventually hcomb).exists
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hrpow_pos : 0 < (n : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)) :=
    Real.rpow_pos_of_pos hn_pos _
  have hsplit :
      (n : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1) - ε) =
        (n : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)) * (n : ℝ) ^ (-ε) := by
    rw [sub_eq_add_neg, Real.rpow_add hn_pos]
  have hmul_lt :
      c * (n : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)) <
        (n : ℝ) ^ (-ε) * (n : ℝ) ^ (((k : ℝ) - 2) / ((k : ℝ) - 1)) := by
    have hlt := hn_freq.trans hlt_n
    rw [hsplit, mul_comm _ ((n : ℝ) ^ (-ε))] at hlt
    exact hlt
  have hc_lt : c < (n : ℝ) ^ (-ε) := lt_of_mul_lt_mul_right hmul_lt hrpow_pos.le
  rw [Real.rpow_neg hn_pos.le] at hc_lt
  have hinv : ((n : ℝ) ^ ε)⁻¹ < c := by
    simpa [one_div] using inv_strictAnti₀ (by positivity : 0 < 1 / c) hpow_n
  linarith

end SamplingAndFourier

end Papers.arxiv_2609_02041
