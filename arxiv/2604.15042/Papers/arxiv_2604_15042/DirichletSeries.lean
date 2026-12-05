module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3),
   https://arxiv.org/abs/2604.15042, DOI: https://doi.org/10.1112/jlms.70761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2604_15042.LocalEulerProduct

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Papers.arxiv_2604_15042.DirichletAlgebra

/-!
# Multivariate $L^1$ Dirichlet-Series Expansions for the Normalized Euler Product

This module constructs the global prime-by-prime multiplicative Dirichlet coefficients and proves
multipliability and absolutely convergent ($L^1$) multivariate Dirichlet-series expansions for the
normalized local Euler product $\prod_{p > w} \widetilde{E}_{k_\ast, d_\ast, p}$ from Subsection 6.2
of `main__1_.tex` (v3).

## Main declarations

- `Papers.arxiv_2604_15042.globalDirichletCoeff`,
  `Papers.arxiv_2604_15042.globalDirichletCoeff_def`,
  `Papers.arxiv_2604_15042.globalDirichletCoeff_one`,
  `Papers.arxiv_2604_15042.globalDirichletCoeff_factorization`: prime-by-prime multiplicative
  extension of a family of single-prime exponent-tuple coefficients over primes $p > w$.
- `Papers.arxiv_2604_15042.multipliable_normEulerLocalFactor`: multipliability of the normalized
  local Euler factors $\widetilde{E}_{k_\ast, d_\ast, p}$ over primes $p > w$.
- `Papers.arxiv_2604_15042.exists_dirichletSeries_normEuler_one`: convergent multivariate
  Dirichlet-series expansion for $\prod_{p > w} \widetilde{E}_{k_\ast, 1, p}$ with $C(1, 1) = 1$
  and non-constant $L^1$ tail bound $\le \exp(150 K^2 / w) - 1$.
- `Papers.arxiv_2604_15042.exists_dirichletSeries_normEuler_general`: convergent multivariate
  Dirichlet-series expansion for general squarefree $d_\ast$ with $L^1$ coefficient norm
  $\le \exp(150 K^2 / w) \cdot 8^{\omega(d_\ast)} / d_\ast$.
- `Papers.arxiv_2604_15042.exists_dirichletSeries_normEuler_medium`: convergent multivariate
  Dirichlet-series expansion factoring $\prod_{p \mid d_\ast} E_{k_\ast, d_\ast, p}$ outside the
  series, with $L^1$ coefficient norm $\le \exp(150 K^2 / w) (1 + 8 K / w)^{\omega(d_\ast)}$.

## Source correspondence

- `main__1_.tex` (v3), Subsection 6.2
  (Lemma `\label{lem:sieve-integral}`):
  `Papers.arxiv_2604_15042.globalDirichletCoeff`,
  `Papers.arxiv_2604_15042.multipliable_normEulerLocalFactor`,
  `Papers.arxiv_2604_15042.exists_dirichletSeries_normEuler_one`,
  `Papers.arxiv_2604_15042.exists_dirichletSeries_normEuler_general`,
  `Papers.arxiv_2604_15042.exists_dirichletSeries_normEuler_medium`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2604_15042

/-! ### 1. Prime-by-Prime Global Dirichlet Coefficients -/

section GlobalDirichlet

/-- Prime-by-prime Dirichlet multiplication: given a family of local exponent coefficient functions
`c p` on primes `p > w_cut` with `c p 0 = 1` outside a finite set `D_fin` of primes,
`globalDirichletCoeff w_cut D_fin c mm'` multiplies `c p` at the `p`-adic exponent tuples of
`mm'` whenever every entry of `mm'` is positive and supported on primes `p > w_cut`. -/
noncomputable def globalDirichletCoeff {K : ℕ} (w_cut : ℝ) (D_fin : Finset ℕ)
    (c : ℕ → (Fin K → ℕ) × (Fin K → ℕ) → ℂ) (mm' : (Fin K → ℕ) × (Fin K → ℕ)) : ℂ :=
  let _ := Classical.propDecidable
  if ∀ i, 1 ≤ mm'.1 i ∧ 1 ≤ mm'.2 i ∧
      (∀ p ∈ (mm'.1 i).primeFactors, w_cut < (p : ℝ)) ∧
      (∀ p ∈ (mm'.2 i).primeFactors, w_cut < (p : ℝ)) then
    let supp := D_fin ∪ (Finset.univ : Finset (Fin K)).biUnion fun i ↦
      (mm'.1 i).primeFactors ∪ (mm'.2 i).primeFactors
    ∏ p ∈ supp, c p (fun i ↦ (mm'.1 i).factorization p, fun i ↦ (mm'.2 i).factorization p)
  else 0

/-- Defining equation for `globalDirichletCoeff`. -/
lemma globalDirichletCoeff_def {K : ℕ} (w_cut : ℝ) (D_fin : Finset ℕ)
    (c : ℕ → (Fin K → ℕ) × (Fin K → ℕ) → ℂ) (mm' : (Fin K → ℕ) × (Fin K → ℕ)) :
    globalDirichletCoeff w_cut D_fin c mm' =
      let _ := Classical.propDecidable
      if ∀ i, 1 ≤ mm'.1 i ∧ 1 ≤ mm'.2 i ∧
          (∀ p ∈ (mm'.1 i).primeFactors, w_cut < (p : ℝ)) ∧
          (∀ p ∈ (mm'.2 i).primeFactors, w_cut < (p : ℝ)) then
        let supp := D_fin ∪ (Finset.univ : Finset (Fin K)).biUnion fun i ↦
          (mm'.1 i).primeFactors ∪ (mm'.2 i).primeFactors
        ∏ p ∈ supp, c p (fun i ↦ (mm'.1 i).factorization p, fun i ↦ (mm'.2 i).factorization p)
      else 0 := rfl

/-- Factorization of `globalDirichletCoeff` on prime-power products supported on a finite prime set
`S` containing `D_fin`. -/
theorem globalDirichletCoeff_factorization {K : ℕ} {w_cut : ℝ} {D_fin : Finset ℕ}
    (c : ℕ → (Fin K → ℕ) × (Fin K → ℕ) → ℂ)
    (hc1 : ∀ p : ℕ, p.Prime → w_cut < (p : ℝ) → p ∉ D_fin → c p (fun _ ↦ 0, fun _ ↦ 0) = 1)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ w_cut < (p : ℝ)) (hDS : D_fin ⊆ S)
    (e : S → (Fin K → ℕ) × (Fin K → ℕ)) :
    globalDirichletCoeff w_cut D_fin c
        (fun i ↦ ∏ p : S, p.1 ^ (e p).1 i, fun i ↦ ∏ p : S, p.1 ^ (e p).2 i) =
      ∏ p : S, c p.1 (e p) := by
  classical
  have hSp : ∀ p ∈ S, p.Prime := fun p hp ↦ (hS p hp).1
  let m1 : Fin K → ℕ := fun i ↦ ∏ p : S, p.1 ^ (e p).1 i
  let m2 : Fin K → ℕ := fun i ↦ ∏ p : S, p.1 ^ (e p).2 i
  have hm1_pos (i : Fin K) : 0 < m1 i := Finset.prod_pos fun p _ ↦ pow_pos (hSp p.1 p.2).pos _
  have hm2_pos (i : Fin K) : 0 < m2 i := Finset.prod_pos fun p _ ↦ pow_pos (hSp p.1 p.2).pos _
  have hfac1 (i : Fin K) (q : ℕ) : (m1 i).factorization q =
      if h : q ∈ S then (e ⟨q, h⟩).1 i else 0 := by
    rw [Nat.factorization_prod_apply fun p _ ↦ (pow_pos (hSp p.1 p.2).pos _).ne']
    have hterm (p : S) : (p.1 ^ (e p).1 i).factorization q = if p.1 = q then (e p).1 i else 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hSp p.1 p.2).factorization,
        Finsupp.single_apply]
      split_ifs <;> simp
    simp_rw [hterm]
    by_cases hqS : q ∈ S
    · have : (∑ p : S, if p.1 = q then (e p).1 i else 0) =
          ∑ p : S, if p = (⟨q, hqS⟩ : S) then (e p).1 i else 0 :=
        Finset.sum_congr rfl fun p _ ↦ by simp [Subtype.ext_iff]
      rw [this, Finset.sum_ite_eq']; simp [hqS]
    · have hne : ∀ p : S, p.1 ≠ q := fun p h ↦ hqS (h ▸ p.2)
      simp [hqS, hne]
  have hfac2 (i : Fin K) (q : ℕ) : (m2 i).factorization q =
      if h : q ∈ S then (e ⟨q, h⟩).2 i else 0 := by
    rw [Nat.factorization_prod_apply fun p _ ↦ (pow_pos (hSp p.1 p.2).pos _).ne']
    have hterm (p : S) : (p.1 ^ (e p).2 i).factorization q = if p.1 = q then (e p).2 i else 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hSp p.1 p.2).factorization,
        Finsupp.single_apply]
      split_ifs <;> simp
    simp_rw [hterm]
    by_cases hqS : q ∈ S
    · have : (∑ p : S, if p.1 = q then (e p).2 i else 0) =
          ∑ p : S, if p = (⟨q, hqS⟩ : S) then (e p).2 i else 0 :=
        Finset.sum_congr rfl fun p _ ↦ by simp [Subtype.ext_iff]
      rw [this, Finset.sum_ite_eq']; simp [hqS]
    · have hne : ∀ p : S, p.1 ≠ q := fun p h ↦ hqS (h ▸ p.2)
      simp [hqS, hne]
  have hpf1 (i : Fin K) : (m1 i).primeFactors ⊆ S := fun q hq ↦ by
    have hpos : 0 < (m1 i).factorization q :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization (m1 i) ▸ hq))
    rw [hfac1 i q] at hpos
    by_contra hnot; simp [hnot] at hpos
  have hpf2 (i : Fin K) : (m2 i).primeFactors ⊆ S := fun q hq ↦ by
    have hpos : 0 < (m2 i).factorization q :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization (m2 i) ▸ hq))
    rw [hfac2 i q] at hpos
    by_contra hnot; simp [hnot] at hpos
  have hcond : ∀ i, 1 ≤ m1 i ∧ 1 ≤ m2 i ∧
      (∀ p ∈ (m1 i).primeFactors, w_cut < (p : ℝ)) ∧
      (∀ p ∈ (m2 i).primeFactors, w_cut < (p : ℝ)) :=
    fun i ↦ ⟨hm1_pos i, hm2_pos i, fun p hp ↦ (hS p (hpf1 i hp)).2,
      fun p hp ↦ (hS p (hpf2 i hp)).2⟩
  change globalDirichletCoeff w_cut D_fin c (m1, m2) = _
  rw [globalDirichletCoeff_def, ite_eq_left hcond]
  dsimp only
  let supp := D_fin ∪ (Finset.univ : Finset (Fin K)).biUnion fun i ↦
    (m1 i).primeFactors ∪ (m2 i).primeFactors
  have hsub : supp ⊆ S := Finset.union_subset hDS
    (Finset.biUnion_subset.mpr fun i _ ↦ Finset.union_subset (hpf1 i) (hpf2 i))
  have hprod_eq : ∏ p ∈ supp, c p (fun i ↦ (m1 i).factorization p, fun i ↦ (m2 i).factorization p) =
      ∏ p ∈ S, c p (fun i ↦ (m1 i).factorization p, fun i ↦ (m2 i).factorization p) := by
    refine Finset.prod_subset hsub fun p hpS hpnot ↦ ?_
    have hpD : p ∉ D_fin := fun h ↦ hpnot (Finset.mem_union_left _ h)
    have hf1 (i : Fin K) : (m1 i).factorization p = 0 := by
      by_contra hne
      have hpm : p ∈ (m1 i).primeFactors :=
        Nat.support_factorization (m1 i) ▸ Finsupp.mem_support_iff.mpr hne
      exact hpnot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hpm⟩))
    have hf2 (i : Fin K) : (m2 i).factorization p = 0 := by
      by_contra hne
      have hpm : p ∈ (m2 i).primeFactors :=
        Nat.support_factorization (m2 i) ▸ Finsupp.mem_support_iff.mpr hne
      exact hpnot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hpm⟩))
    simp only [hf1, hf2]
    exact hc1 p (hS p hpS).1 (hS p hpS).2 hpD
  have hprod_eq2 : ∏ p ∈ S, c p (fun i ↦ (m1 i).factorization p, fun i ↦ (m2 i).factorization p) =
      ∏ p : S, c p.1 (e p) := by
    rw [← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hpe : (fun i ↦ (m1 i).factorization p.1, fun i ↦ (m2 i).factorization p.1) = e p :=
      Prod.ext (funext fun i ↦ by dsimp only; rw [hfac1 i p.1, dite_eq_left p.2])
        (funext fun i ↦ by dsimp only; rw [hfac2 i p.1, dite_eq_left p.2])
    rw [hpe]
  exact (Finset.prod_congr (by ext p; simp [supp]) fun _ _ ↦ rfl).trans (hprod_eq.trans hprod_eq2)

/-- Evaluation of `globalDirichletCoeff` with empty `D_fin` at the constant-`1` tuple. -/
@[simp, grind =]
theorem globalDirichletCoeff_one {K : ℕ} (w_cut : ℝ)
    (c : ℕ → (Fin K → ℕ) × (Fin K → ℕ) → ℂ) :
    globalDirichletCoeff w_cut ∅ c (fun _ ↦ 1, fun _ ↦ 1) = 1 := by
  classical
  have hcond : ∀ i : Fin K, 1 ≤ (1 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧
      (∀ p ∈ (1 : ℕ).primeFactors, w_cut < (p : ℝ)) ∧
      (∀ p ∈ (1 : ℕ).primeFactors, w_cut < (p : ℝ)) := fun _ ↦ by simp
  rw [globalDirichletCoeff_def, ite_eq_left hcond]
  exact Finset.prod_eq_one fun p hp ↦ by simp at hp

end GlobalDirichlet

/-! ### 2. Master Assembly and Convergent Dirichlet-Series Expansions -/

section DirichletSeriesExpansions

private lemma globalDirichletCoeff_master {K : ℕ} {w_cut : ℝ} {D_fin : Finset ℕ}
    (hD : ∀ p ∈ D_fin, p.Prime ∧ w_cut < (p : ℝ))
    (c : ℕ → (Fin K → ℕ) × (Fin K → ℕ) → ℂ)
    (hc1 : ∀ p : ℕ, p.Prime → w_cut < (p : ℝ) → p ∉ D_fin → c p (fun _ ↦ 0, fun _ ↦ 0) = 1)
    (hc_sum : ∀ p : ℕ, p.Prime → w_cut < (p : ℝ) → Summable fun e ↦ ‖c p e‖)
    {B : ℕ → ℝ} (hB_nonneg : ∀ p, 0 ≤ B p)
    (hB_sum : Summable fun p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} ↦ B p.1)
    (hB_bd : ∀ p : ℕ, p.Prime → w_cut < (p : ℝ) → p ∉ D_fin →
      (∑' e, if e = (fun _ ↦ 0, fun _ ↦ 0) then (0 : ℝ) else ‖c p e‖) ≤ B p) :
    let C := globalDirichletCoeff w_cut D_fin c
    (∀ mm', C mm' ≠ 0 → ∀ i, 1 ≤ mm'.1 i ∧ 1 ≤ mm'.2 i) ∧
    Summable (fun mm' ↦ ‖C mm'‖) ∧
    (∑' mm', ‖C mm'‖) ≤
      (∏ p ∈ D_fin, ∑' e, ‖c p e‖) *
        Real.exp (∑' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)}, B p.1) ∧
    (∀ w w' : Fin K → ℂ, (∀ i, 0 < (w i).re ∧ 0 < (w' i).re) →
      HasProd (fun p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} ↦
          ∑' e, c p.1 e * dirichletMonomial w w' (expToNat p.1 e))
        (∑' mm', C mm' * dirichletMonomial w w' mm')) := by
  classical
  intro C
  have hsupp_pos : ∀ mm', C mm' ≠ 0 → ∀ i, 1 ≤ mm'.1 i ∧ 1 ≤ mm'.2 i := by
    intro mm' hne i
    by_contra hnot
    apply hne
    rw [show C mm' = globalDirichletCoeff w_cut D_fin c mm' from rfl, globalDirichletCoeff_def,
      ite_eq_right fun h ↦ hnot ⟨(h i).1, (h i).2.1⟩]
  let phi (S : Finset ℕ) (e : S → (Fin K → ℕ) × (Fin K → ℕ)) : (Fin K → ℕ) × (Fin K → ℕ) :=
    (fun i ↦ ∏ p : S, p.1 ^ (e p).1 i, fun i ↦ ∏ p : S, p.1 ^ (e p).2 i)
  have hphi_inj {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : Function.Injective (phi S) := by
    intro e₁ e₂ h
    funext ⟨p, hpS⟩
    have hp := hS p hpS
    have hfac (e : S → (Fin K → ℕ) × (Fin K → ℕ)) (i : Fin K) :
        ((phi S e).1 i).factorization p = (e ⟨p, hpS⟩).1 i ∧
        ((phi S e).2 i).factorization p = (e ⟨p, hpS⟩).2 i := by
      constructor
      · rw [Nat.factorization_prod_apply fun q _ ↦ (pow_pos (hS q.1 q.2).pos _).ne']
        have ht (q : S) : (q.1 ^ (e q).1 i).factorization p =
            if q = ⟨p, hpS⟩ then (e q).1 i else 0 := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hS q.1 q.2).factorization,
            Finsupp.single_apply]
          by_cases hqp : q = ⟨p, hpS⟩
          · subst hqp; simp
          · have hne : q.1 ≠ p := fun h' ↦ hqp (Subtype.ext h')
            simp [hqp, hne]
        simp_rw [ht]; simp
      · rw [Nat.factorization_prod_apply fun q _ ↦ (pow_pos (hS q.1 q.2).pos _).ne']
        have ht (q : S) : (q.1 ^ (e q).2 i).factorization p =
            if q = ⟨p, hpS⟩ then (e q).2 i else 0 := by
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hS q.1 q.2).factorization,
            Finsupp.single_apply]
          by_cases hqp : q = ⟨p, hpS⟩
          · subst hqp; simp
          · have hne : q.1 ≠ p := fun h' ↦ hqp (Subtype.ext h')
            simp [hqp, hne]
        simp_rw [ht]; simp
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · rw [← (hfac e₁ i).1, ← (hfac e₂ i).1, congrFun (congrArg Prod.fst h) i]
    · rw [← (hfac e₁ i).2, ← (hfac e₂ i).2, congrFun (congrArg Prod.snd h) i]
  have hphi_surj {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {mm' : (Fin K → ℕ) × (Fin K → ℕ)}
      (hpos : ∀ i, 1 ≤ mm'.1 i ∧ 1 ≤ mm'.2 i)
      (hpf : ∀ i, (mm'.1 i).primeFactors ⊆ S ∧ (mm'.2 i).primeFactors ⊆ S) :
      ∃ e : S → (Fin K → ℕ) × (Fin K → ℕ), phi S e = mm' := by
    refine ⟨fun p ↦ (fun i ↦ (mm'.1 i).factorization p.1, fun i ↦ (mm'.2 i).factorization p.1), ?_⟩
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · have hne : mm'.1 i ≠ 0 := by have := (hpos i).1; omega
      rw [← Nat.prod_factorization_pow_eq_self hne, Nat.prod_factorization_eq_prod_primeFactors]
      change (∏ p : S, p.1 ^ (mm'.1 i).factorization p.1) = _
      rw [Finset.prod_coe_sort S fun p ↦ p ^ (mm'.1 i).factorization p]
      exact (Finset.prod_subset (hpf i).1 fun p _ hpnot ↦ by
        have : (mm'.1 i).factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        simp [this]).symm
    · have hne : mm'.2 i ≠ 0 := by have := (hpos i).2; omega
      rw [← Nat.prod_factorization_pow_eq_self hne, Nat.prod_factorization_eq_prod_primeFactors]
      change (∏ p : S, p.1 ^ (mm'.2 i).factorization p.1) = _
      rw [Finset.prod_coe_sort S fun p ↦ p ^ (mm'.2 i).factorization p]
      exact (Finset.prod_subset (hpf i).2 fun p _ hpnot ↦ by
        have : (mm'.2 i).factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
        simp [this]).symm
  let M : ℝ := (∏ p ∈ D_fin, ∑' e, ‖c p e‖) *
      Real.exp (∑' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)}, B p.1)
  have hS_norm_bound {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ w_cut < (p : ℝ)) (hDS : D_fin ⊆ S) :
      Summable (fun e : S → (Fin K → ℕ) × (Fin K → ℕ) ↦ ‖C (phi S e)‖) ∧
        (∑' e : S → (Fin K → ℕ) × (Fin K → ℕ), ‖C (phi S e)‖) ≤ M := by
    have heq (e : S → (Fin K → ℕ) × (Fin K → ℕ)) :
        ‖C (phi S e)‖ = ∏ p : S, ‖c p.1 (e p)‖ := by
      rw [show C (phi S e) = _ from globalDirichletCoeff_factorization c hc1 hS hDS e, norm_prod]
    obtain ⟨hs_p, ht_p⟩ := summable_and_tsum_finset_pi_prod S (fun p e ↦ ‖c p e‖)
      (fun p hp ↦ (hc_sum p (hS p hp).1 (hS p hp).2).congr fun e ↦
        (Real.norm_of_nonneg (norm_nonneg _)).symm)
    have hs : Summable (fun e : S → (Fin K → ℕ) × (Fin K → ℕ) ↦ ‖C (phi S e)‖) :=
      hs_p.congr fun e ↦ by
        rw [heq e, Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]
    refine ⟨hs, ?_⟩
    have ht : (∑' e : S → (Fin K → ℕ) × (Fin K → ℕ), ‖C (phi S e)‖) =
        ∏ p ∈ S, ∑' e, ‖c p e‖ := by rw [← ht_p]; exact tsum_congr heq
    rw [ht, ← Finset.prod_sdiff hDS, mul_comm]
    have hnonneg_D : 0 ≤ ∏ p ∈ D_fin, ∑' e, ‖c p e‖ :=
      Finset.prod_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _
    refine mul_le_mul_of_nonneg_left ?_ hnonneg_D
    have h1_le (p : ℕ) (hp : p ∈ S \ D_fin) : ∑' e, ‖c p e‖ ≤ 1 + B p := by
      rcases Finset.mem_sdiff.mp hp with ⟨hpS, hpD⟩
      rw [(hc_sum p (hS p hpS).1 (hS p hpS).2).tsum_eq_add_tsum_ite (fun _ ↦ 0, fun _ ↦ 0),
        hc1 p (hS p hpS).1 (hS p hpS).2 hpD, norm_one]
      linarith [hB_bd p (hS p hpS).1 (hS p hpS).2 hpD]
    calc ∏ p ∈ S \ D_fin, ∑' e, ‖c p e‖
        ≤ ∏ p ∈ S \ D_fin, (1 + B p) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) h1_le
      _ ≤ Real.exp (∑ p ∈ S \ D_fin, B p) := Real.prod_one_add_le_exp_sum _ hB_nonneg
      _ ≤ Real.exp (∑' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)}, B p.1) := by
          gcongr
          let t : Finset {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} :=
            (S \ D_fin).attach.map
              ⟨fun p ↦ ⟨p.1, hS p.1 (Finset.mem_sdiff.mp p.2).1⟩,
                fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h : _ = _)⟩
          have hsum_eq : ∑ p ∈ S \ D_fin, B p = ∑ p ∈ t, B p.1 := by
            rw [Finset.sum_map]; exact (Finset.sum_attach (S \ D_fin) B).symm
          rw [hsum_eq]
          exact hB_sum.sum_le_tsum t fun _ _ ↦ hB_nonneg _
  have hT_bound (T : Finset ((Fin K → ℕ) × (Fin K → ℕ))) : ∑ mm' ∈ T, ‖C mm'‖ ≤ M := by
    let S : Finset ℕ := D_fin ∪ T.biUnion fun mm' ↦ (Finset.univ : Finset (Fin K)).biUnion fun i ↦
      ((mm'.1 i).primeFactors ∪ (mm'.2 i).primeFactors).filter (fun p ↦ w_cut < (p : ℝ))
    have hS : ∀ p ∈ S, p.Prime ∧ w_cut < (p : ℝ) := by
      intro p hp
      rcases Finset.mem_union.mp hp with hpD | hpT
      · exact hD p hpD
      · rcases Finset.mem_biUnion.mp hpT with ⟨mm', -, hpT'⟩
        rcases Finset.mem_biUnion.mp hpT' with ⟨i, -, hpfi⟩
        rcases Finset.mem_filter.mp hpfi with ⟨hpm, hpw⟩
        rcases Finset.mem_union.mp hpm with h1 | h2
        · exact ⟨(Nat.mem_primeFactors.mp h1).1, hpw⟩
        · exact ⟨(Nat.mem_primeFactors.mp h2).1, hpw⟩
    obtain ⟨hsS, hleS⟩ := hS_norm_bound hS Finset.subset_union_left
    let T' := T.filter fun mm' ↦ C mm' ≠ 0
    have hT_eq : ∑ mm' ∈ T, ‖C mm'‖ = ∑ mm' ∈ T', ‖C mm'‖ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun mm' _ ↦ by by_cases h : C mm' = 0 <;> simp [h]
    have hmem_range : ∀ mm' ∈ T', ∃ e : S → (Fin K → ℕ) × (Fin K → ℕ), phi S e = mm' := by
      intro mm' hmm'
      rcases Finset.mem_filter.mp hmm' with ⟨hmm'T, hne⟩
      have hcond : ∀ i, 1 ≤ mm'.1 i ∧ 1 ≤ mm'.2 i ∧
          (∀ p ∈ (mm'.1 i).primeFactors, w_cut < (p : ℝ)) ∧
          (∀ p ∈ (mm'.2 i).primeFactors, w_cut < (p : ℝ)) := by
        by_contra hnot; apply hne
        rw [show C mm' = globalDirichletCoeff w_cut D_fin c mm' from rfl, globalDirichletCoeff_def,
          ite_eq_right hnot]
      refine hphi_surj (fun p hp ↦ (hS p hp).1) (fun i ↦ ⟨(hcond i).1, (hcond i).2.1⟩) fun i ↦ ?_
      exact ⟨fun p hp ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨mm', hmm'T,
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hp, (hcond i).2.2.1 p hp⟩⟩⟩),
        fun p hp ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨mm', hmm'T,
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hp, (hcond i).2.2.2 p hp⟩⟩⟩)⟩
    choose inv_e hinv_e using hmem_range
    let E : Finset (S → (Fin K → ℕ) × (Fin K → ℕ)) := T'.attach.image fun x ↦ inv_e x.1 x.2
    have hsum_eq : ∑ mm' ∈ T', ‖C mm'‖ = ∑ e ∈ E, ‖C (phi S e)‖ := by
      rw [Finset.sum_image fun x _ y _ h ↦
        Subtype.ext (by rw [← hinv_e x.1 x.2, ← hinv_e y.1 y.2, h])]
      rw [← Finset.sum_attach T' fun mm' ↦ ‖C mm'‖]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hinv_e x.1 x.2]
    rw [hT_eq, hsum_eq]
    exact (hsS.sum_le_tsum E fun _ _ ↦ norm_nonneg _).trans hleS
  have hC_sum : Summable (fun mm' ↦ ‖C mm'‖) :=
    summable_of_sum_le (c := M) (fun _ ↦ norm_nonneg _) hT_bound
  have hC_le : ∑' mm', ‖C mm'‖ ≤ M := hC_sum.tsum_le_of_sum_le hT_bound
  refine ⟨hsupp_pos, hC_sum, hC_le, fun w w' hw ↦ ?_⟩
  have hCw_norm : Summable (fun mm' ↦ ‖C mm' * dirichletMonomial w w' mm'‖) :=
    hC_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun mm' ↦ by
      by_cases h0 : C mm' = 0
      · simp [h0]
      · rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (norm_dirichletMonomial_le_one hw (hsupp_pos mm' h0))
  rw [HasProd, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hCw_norm.hasSum ε hε
  let S₀ : Finset ℕ := D_fin ∪ T₀.biUnion fun mm' ↦ (Finset.univ : Finset (Fin K)).biUnion fun i ↦
    ((mm'.1 i).primeFactors ∪ (mm'.2 i).primeFactors).filter (fun p ↦ w_cut < (p : ℝ))
  have hS₀ : ∀ p ∈ S₀, p.Prime ∧ w_cut < (p : ℝ) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpD | hpT
    · exact hD p hpD
    · rcases Finset.mem_biUnion.mp hpT with ⟨mm', -, hpT'⟩
      rcases Finset.mem_biUnion.mp hpT' with ⟨i, -, hpfi⟩
      rcases Finset.mem_filter.mp hpfi with ⟨hpm, hpw⟩
      rcases Finset.mem_union.mp hpm with h1 | h2
      · exact ⟨(Nat.mem_primeFactors.mp h1).1, hpw⟩
      · exact ⟨(Nat.mem_primeFactors.mp h2).1, hpw⟩
  let s₀ : Finset {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} :=
    S₀.attach.map ⟨fun p ↦ ⟨p.1, hS₀ p.1 p.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h : _ = _)⟩
  refine ⟨s₀, fun s hs ↦ ?_⟩
  let S : Finset ℕ := s.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS : ∀ p ∈ S, p.Prime ∧ w_cut < (p : ℝ) := fun p hp ↦ by
    rcases Finset.mem_map.mp hp with ⟨⟨q, hq⟩, -, rfl⟩; exact hq
  have hS₀_sub : S₀ ⊆ S := fun p hp ↦
    Finset.mem_map.mpr ⟨⟨p, hS₀ p hp⟩,
      hs (Finset.mem_map.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩
  have hDS : D_fin ⊆ S := Finset.subset_union_left.trans hS₀_sub
  have hprod_S : (∏ p ∈ s, ∑' e, c p.1 e * dirichletMonomial w w' (expToNat p.1 e)) =
      ∑' e : S → (Fin K → ℕ) × (Fin K → ℕ), C (phi S e) * dirichletMonomial w w' (phi S e) := by
    have hmap : (∏ p ∈ s, ∑' e, c p.1 e * dirichletMonomial w w' (expToNat p.1 e)) =
        ∏ p ∈ S, ∑' e, c p e * dirichletMonomial w w' (expToNat p e) := by
      rw [Finset.prod_map]; rfl
    rw [hmap]
    obtain ⟨_, hts⟩ := summable_and_tsum_finset_pi_prod S
      (fun p e ↦ c p e * dirichletMonomial w w' (expToNat p e))
      (fun p hp ↦ (hc_sum p (hS p hp).1 (hS p hp).2).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun e ↦ by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (norm_dirichletMonomial_expToNat_le_one (hS p hp).1.pos hw e))
    rw [← hts]
    refine tsum_congr fun e ↦ ?_
    rw [Finset.prod_mul_distrib,
      show C (phi S e) = _ from globalDirichletCoeff_factorization c hc1 hS hDS e,
      dirichletMonomial_primeProd]
  rw [dist_eq_norm, hprod_S]
  have htsum_range : (∑' e : S → (Fin K → ℕ) × (Fin K → ℕ),
      C (phi S e) * dirichletMonomial w w' (phi S e)) =
      ∑' x : Set.range (phi S), C x.1 * dirichletMonomial w w' x.1 := by
    let eR : (S → (Fin K → ℕ) × (Fin K → ℕ)) ≃ Set.range (phi S) :=
      Equiv.ofBijective (fun e ↦ ⟨phi S e, ⟨e, rfl⟩⟩)
        ⟨fun _ _ h ↦ hphi_inj (fun p hp ↦ (hS p hp).1) (congrArg Subtype.val h),
         fun ⟨_, e, he⟩ ↦ ⟨e, Subtype.ext he⟩⟩
    exact eR.tsum_eq fun x ↦ C x.1 * dirichletMonomial w w' x.1
  rw [htsum_range]
  let Rset : Set ((Fin K → ℕ) × (Fin K → ℕ)) := Set.range (phi S)
  let Tset : Set ((Fin K → ℕ) × (Fin K → ℕ)) := (T₀ : Set ((Fin K → ℕ) × (Fin K → ℕ)))
  have hsplit := hCw_norm.of_norm.tsum_subtype_add_tsum_subtype_compl Rset
  have hdiff : (∑' x : Rset, C x.1 * dirichletMonomial w w' x.1) -
      (∑' mm', C mm' * dirichletMonomial w w' mm') =
      -(∑' x : (Rsetᶜ : Set _), C x.1 * dirichletMonomial w w' x.1) := by
    rw [← hsplit]; ring
  rw [hdiff, norm_neg]
  have hcompl_norm : Summable (fun x : (Rsetᶜ : Set _) ↦
      ‖C x.1 * dirichletMonomial w w' x.1‖) := hCw_norm.subtype _
  calc ‖∑' x : (Rsetᶜ : Set _), C x.1 * dirichletMonomial w w' x.1‖
      ≤ ∑' x : (Rsetᶜ : Set _), ‖C x.1 * dirichletMonomial w w' x.1‖ :=
        norm_tsum_le_tsum_norm hcompl_norm
    _ ≤ ∑' x : (Tsetᶜ : Set _), ‖C x.1 * dirichletMonomial w w' x.1‖ := by
        have hsub_compl : {x : (Fin K → ℕ) × (Fin K → ℕ) | x ∈ Rsetᶜ ∧ C x ≠ 0} ⊆ Tsetᶜ := by
          intro mm' ⟨hnotR, hne⟩ hT
          apply hnotR
          have hcond : ∀ i, 1 ≤ mm'.1 i ∧ 1 ≤ mm'.2 i ∧
              (∀ p ∈ (mm'.1 i).primeFactors, w_cut < (p : ℝ)) ∧
              (∀ p ∈ (mm'.2 i).primeFactors, w_cut < (p : ℝ)) := by
            by_contra hnot; apply hne
            rw [show C mm' = globalDirichletCoeff w_cut D_fin c mm' from rfl,
              globalDirichletCoeff_def, ite_eq_right hnot]
          exact hphi_surj (fun p hp ↦ (hS p hp).1) (fun i ↦ ⟨(hcond i).1, (hcond i).2.1⟩) fun i ↦
            ⟨fun p hp ↦ hS₀_sub (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨mm', hT,
                Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
                  Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hp, (hcond i).2.2.1 p hp⟩⟩⟩)),
             fun p hp ↦ hS₀_sub (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨mm', hT,
                Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
                  Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hp, (hcond i).2.2.2 p hp⟩⟩⟩))⟩
        have h1 : (∑' x : (Rsetᶜ : Set _), ‖C x.1 * dirichletMonomial w w' x.1‖) =
            ∑' mm', Rsetᶜ.indicator (fun mm' ↦ ‖C mm' * dirichletMonomial w w' mm'‖) mm' :=
          _root_.tsum_subtype Rsetᶜ (fun mm' ↦ ‖C mm' * dirichletMonomial w w' mm'‖)
        have h2 : (∑' x : (Tsetᶜ : Set _), ‖C x.1 * dirichletMonomial w w' x.1‖) =
            ∑' mm', Tsetᶜ.indicator (fun mm' ↦ ‖C mm' * dirichletMonomial w w' mm'‖) mm' :=
          _root_.tsum_subtype Tsetᶜ (fun mm' ↦ ‖C mm' * dirichletMonomial w w' mm'‖)
        rw [h1, h2]
        refine (hCw_norm.indicator _).tsum_le_tsum (fun mm' ↦ ?_) (hCw_norm.indicator _)
        by_cases hR : mm' ∈ Rsetᶜ
        · by_cases hC0 : C mm' = 0
          · simp [Set.indicator_of_mem hR, hC0, Set.indicator_apply]
          · have hnotT : mm' ∈ Tsetᶜ := hsub_compl ⟨hR, hC0⟩
            rw [Set.indicator_of_mem hR, Set.indicator_of_mem hnotT]
        · rw [Set.indicator_of_notMem hR]
          exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) mm'
    _ < ε := by
        have hT₀' := hT₀ T₀ le_rfl
        rw [Real.dist_eq, ← hCw_norm.sum_add_tsum_subtype_compl T₀] at hT₀'
        have hnn : 0 ≤ ∑' x : (Tsetᶜ : Set _), ‖C x.1 * dirichletMonomial w w' x.1‖ :=
          tsum_nonneg fun _ ↦ norm_nonneg _
        have hsub : (∑ x ∈ T₀, ‖C x * dirichletMonomial w w' x‖) -
            ((∑ x ∈ T₀, ‖C x * dirichletMonomial w w' x‖) +
              ∑' x : (Tsetᶜ : Set _), ‖C x.1 * dirichletMonomial w w' x.1‖) =
            -(∑' x : (Tsetᶜ : Set _), ‖C x.1 * dirichletMonomial w w' x.1‖) := by ring
        change |((∑ x ∈ T₀, ‖C x * dirichletMonomial w w' x‖) -
            ((∑ x ∈ T₀, ‖C x * dirichletMonomial w w' x‖) +
              ∑' x : (Tsetᶜ : Set _), ‖C x.1 * dirichletMonomial w w' x.1‖))| < ε at hT₀'
        rw [hsub, abs_neg, abs_of_nonneg hnn] at hT₀'
        exact hT₀'

private lemma tsum_prime_gt_inv_sq_le {w_cut : ℝ} (hw : 2 ≤ w_cut) :
    Summable (fun p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} ↦ 1 / (p.1 : ℝ) ^ 2) ∧
      (∑' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)}, 1 / (p.1 : ℝ) ^ 2) ≤ 2 / w_cut := by
  have hsum_nat : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hs : Summable (fun p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} ↦ 1 / (p.1 : ℝ) ^ 2) :=
    hsum_nat.comp_injective Subtype.val_injective
  refine ⟨hs, hs.tsum_le_of_sum_le fun s ↦ ?_⟩
  let N : ℕ := max (⌊w_cut⌋₊ + 1) ((s.image Subtype.val).sup id + 1)
  have hsub : s.image Subtype.val ⊆ Finset.Ioc ⌊w_cut⌋₊ N := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨q, hq⟩, hqs, rfl⟩
    refine Finset.mem_Ioc.mpr ⟨Nat.floor_lt (by linarith) |>.mpr hq.2, ?_⟩
    have hle : q ≤ (s.image Subtype.val).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨⟨q, hq⟩, hqs, rfl⟩)
    exact le_trans (Nat.le_succ_of_le hle) (le_max_right _ _)
  have htele (n : ℕ) (hn : 2 ≤ n) :
      1 / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
    have hn1 : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have h1n : 1 ≤ n := by omega
      exact_mod_cast Nat.cast_sub (R := ℝ) h1n
    rw [hcast] at hn1 ⊢
    rw [div_sub_div _ _ hn1.ne' hn0.ne', div_le_div_iff₀ (sq_pos_of_pos hn0) (mul_pos hn1 hn0)]
    nlinarith
  have hfl2 : 2 ≤ ⌊w_cut⌋₊ := Nat.le_floor hw
  have htele_sum : ∑ n ∈ Finset.Ioc ⌊w_cut⌋₊ N, (1 / (n : ℝ) ^ 2) ≤
      1 / (⌊w_cut⌋₊ : ℝ) - 1 / (N : ℝ) := by
    have hstep : ∑ n ∈ Finset.Ioc ⌊w_cut⌋₊ N, (1 / (n : ℝ) ^ 2) ≤
        ∑ n ∈ Finset.Ioc ⌊w_cut⌋₊ N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
      Finset.sum_le_sum fun n hn ↦ htele n (by have := (Finset.mem_Ioc.mp hn).1; omega)
    have hle_fl : ⌊w_cut⌋₊ ≤ N := le_trans (Nat.le_succ _) (le_max_left _ _)
    have hsum_t : ∀ m, ⌊w_cut⌋₊ ≤ m →
        ∑ n ∈ Finset.Ioc ⌊w_cut⌋₊ m, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
          1 / (⌊w_cut⌋₊ : ℝ) - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hIoc : Finset.Ioc ⌊w_cut⌋₊ (k + 1) = insert (k + 1) (Finset.Ioc ⌊w_cut⌋₊ k) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hIoc, Finset.sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]; ring
    exact hstep.trans_eq (hsum_t N hle_fl)
  have hfl_pos : (0 : ℝ) < ⌊w_cut⌋₊ := by exact_mod_cast (by omega : 0 < ⌊w_cut⌋₊)
  have hfl_ge : w_cut / 2 ≤ (⌊w_cut⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one w_cut
    have h1 : (1 : ℝ) ≤ (⌊w_cut⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊w_cut⌋₊)
    linarith
  calc ∑ p ∈ s, 1 / (p.1 : ℝ) ^ 2
      = ∑ p ∈ s.image Subtype.val, 1 / (p : ℝ) ^ 2 :=
        (Finset.sum_image (f := fun p : ℕ ↦ 1 / (p : ℝ) ^ 2)
          fun _ _ _ _ h ↦ Subtype.ext h).symm
    _ ≤ ∑ n ∈ Finset.Ioc ⌊w_cut⌋₊ N, 1 / (n : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ 1 / (⌊w_cut⌋₊ : ℝ) - 1 / (N : ℝ) := htele_sum
    _ ≤ 1 / (⌊w_cut⌋₊ : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
    _ ≤ 1 / (w_cut / 2) := one_div_le_one_div_of_le (by linarith) hfl_ge
    _ = 2 / w_cut := by ring

private lemma normLocalCoeff_global_master {K kStar dStar : ℕ} {w_cut : ℝ}
    (hK1 : 1 ≤ K) (hKw : 8 * (K : ℝ) ≤ w_cut)
    (hd1 : 1 ≤ dStar) (hdw : ∀ p ∈ dStar.primeFactors, w_cut < (p : ℝ)) :
    let c : ℕ → (Fin K → ℕ) × (Fin K → ℕ) → ℂ := fun p ↦ normLocalCoeff kStar dStar p
    let C := globalDirichletCoeff w_cut dStar.primeFactors c
    (∀ mm', C mm' ≠ 0 → ∀ i, 1 ≤ mm'.1 i ∧ 1 ≤ mm'.2 i) ∧
    Summable (fun mm' ↦ ‖C mm'‖) ∧
    (∑' mm', ‖C mm'‖) ≤
      (∏ p ∈ dStar.primeFactors, ∑' e, ‖c p e‖) * Real.exp (150 * (K : ℝ) ^ 2 / w_cut) ∧
    (∀ w w' : Fin K → ℂ, (∀ i, 0 < (w i).re ∧ 0 < (w' i).re) →
      HasProd (fun p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} ↦
          normEulerLocalFactor K kStar dStar p.1 w w')
        (∑' mm', C mm' * dirichletMonomial w w' mm')) := by
  have hw2 : 2 ≤ w_cut := by linarith [show (1 : ℝ) ≤ K by exact_mod_cast hK1]
  let c : ℕ → (Fin K → ℕ) × (Fin K → ℕ) → ℂ := fun p ↦ normLocalCoeff kStar dStar p
  let B : ℕ → ℝ := fun p ↦ 75 * (K : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2)
  obtain ⟨hsq_sum, hsq_le⟩ := tsum_prime_gt_inv_sq_le hw2
  have hB_sum : Summable (fun p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} ↦ B p.1) :=
    hsq_sum.mul_left _
  have hD : ∀ p ∈ dStar.primeFactors, p.Prime ∧ w_cut < (p : ℝ) :=
    fun p hp ↦ ⟨(Nat.mem_primeFactors.mp hp).1, hdw p hp⟩
  have hnd_of_notMem {p : ℕ} (hp : p.Prime) (hpD : p ∉ dStar.primeFactors) : ¬ p ∣ dStar :=
    fun hd ↦ hpD (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩)
  have hc_sum (p : ℕ) (hp : p.Prime) (hpw : w_cut < (p : ℝ)) : Summable (fun e ↦ ‖c p e‖) :=
    normLocalCoeff_summable_norm hp hK1 (hKw.trans hpw.le)
  obtain ⟨hsupp, hC_sum, hC_le, hHasProd⟩ := globalDirichletCoeff_master (w_cut := w_cut)
    (D_fin := dStar.primeFactors) hD c
    (fun p hp hpw hpD ↦ (normLocalCoeff_not_dvd_bounds hp (hnd_of_notMem hp hpD) hK1
      (hKw.trans hpw.le)).1)
    hc_sum (fun p ↦ by dsimp [B]; positivity) hB_sum
    (fun p hp hpw hpD ↦ (normLocalCoeff_not_dvd_bounds hp (hnd_of_notMem hp hpD) hK1
      (hKw.trans hpw.le)).2.2.trans_eq (by dsimp [B]; ring))
  have hB_le :
      ∑' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)}, B p.1 ≤ 150 * (K : ℝ) ^ 2 / w_cut := by
    dsimp only [B]; rw [tsum_mul_left]
    calc 75 * (K : ℝ) ^ 2 * ∑' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)}, 1 / (p.1 : ℝ) ^ 2
        ≤ 75 * (K : ℝ) ^ 2 * (2 / w_cut) := mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = 150 * (K : ℝ) ^ 2 / w_cut := by ring
  refine ⟨hsupp, hC_sum, hC_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB_le)
    (Finset.prod_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)), fun w w' hw ↦ ?_⟩
  refine (hHasProd w w' hw).congr_fun fun p ↦ ?_
  exact (normLocalCoeff_tsum_eval p.2.1 hK1 (hKw.trans p.2.2.le) hw).symm

/-- Multipliability of the normalized local Euler factors `normEulerLocalFactor K kStar dStar p`
over primes `p > w_cut`, ready to feed directly into
`tprod_eulerLocalFactor_eq_zeta_mul_normEulerLocalFactor`. -/
theorem multipliable_normEulerLocalFactor {K kStar dStar : ℕ} {w_cut : ℝ}
    (hK1 : 1 ≤ K) (hKw : 8 * (K : ℝ) ≤ w_cut)
    (hd1 : 1 ≤ dStar) (hdw : ∀ p ∈ dStar.primeFactors, w_cut < (p : ℝ))
    {w w' : Fin K → ℂ} (hw : ∀ i, 0 < (w i).re ∧ 0 < (w' i).re) :
    Multipliable (fun p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} ↦
      normEulerLocalFactor K kStar dStar p.1 w w') :=
  ((normLocalCoeff_global_master (kStar := kStar) hK1 hKw hd1 hdw).2.2.2 w w' hw).multipliable

/-- **Case `dStar = 1`**: convergent multivariate Dirichlet-series expansion for the normalized
Euler product `∏_{p > w_cut} normEulerLocalFactor K kStar 1 p w w'` with `C(1, 1) = 1` and
explicit non-constant `L^1` tail bound `≤ exp(150 * K^2 / w_cut) - 1`. -/
theorem exists_dirichletSeries_normEuler_one {K kStar : ℕ} {w_cut : ℝ}
    (hK1 : 1 ≤ K) (hKw : 8 * (K : ℝ) ≤ w_cut) :
    ∃ C : (Fin K → ℕ) × (Fin K → ℕ) → ℂ,
      (∀ mm', C mm' ≠ 0 → ∀ i, 1 ≤ mm'.1 i ∧ 1 ≤ mm'.2 i) ∧
      C (fun _ ↦ 1, fun _ ↦ 1) = 1 ∧
      Summable (fun mm' ↦ ‖C mm'‖) ∧
      (∑' mm', if mm' = (fun _ ↦ 1, fun _ ↦ 1) then (0 : ℝ) else ‖C mm'‖) ≤
        Real.exp (150 * (K : ℝ) ^ 2 / w_cut) - 1 ∧
      (∀ w w' : Fin K → ℂ, (∀ i, 0 < (w i).re ∧ 0 < (w' i).re) →
        ∏' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)}, normEulerLocalFactor K kStar 1 p.1 w w' =
          ∑' mm', C mm' * ∏ i : Fin K, (mm'.1 i : ℂ) ^ (-w i) * (mm'.2 i : ℂ) ^ (-w' i)) := by
  obtain ⟨hsupp, hC_sum, hC_le, hHasProd⟩ := normLocalCoeff_global_master
    (K := K) (kStar := kStar) (dStar := 1) hK1 hKw le_rfl (by simp)
  have h1_val :
      globalDirichletCoeff (K := K) w_cut (1 : ℕ).primeFactors (fun p ↦ normLocalCoeff kStar 1 p)
        (fun _ ↦ 1, fun _ ↦ 1) = 1 := by
    simp [Nat.primeFactors_one]
  refine ⟨globalDirichletCoeff w_cut (1 : ℕ).primeFactors (fun p ↦ normLocalCoeff kStar 1 p),
    hsupp, h1_val, hC_sum, ?_, fun w w' hw ↦ ?_⟩
  · rw [hC_sum.tsum_eq_add_tsum_ite (fun _ ↦ 1, fun _ ↦ 1), h1_val, norm_one] at hC_le
    simp only [Nat.primeFactors_one, Finset.prod_empty, one_mul] at hC_le ⊢
    linarith
  · exact (hHasProd w w' hw).tprod_eq.trans (tsum_congr fun mm' ↦ by rw [dirichletMonomial_def])

/-- **Case general squarefree `dStar`**: convergent multivariate Dirichlet-series expansion for
`∏_{p > w_cut} normEulerLocalFactor K kStar dStar p w w'` with `L^1` norm
`≤ exp(150 * K^2 / w_cut) * (8 ^ dStar.primeFactors.card / dStar)`. -/
theorem exists_dirichletSeries_normEuler_general {K kStar dStar : ℕ} {w_cut : ℝ}
    (hK1 : 1 ≤ K) (hKw : 8 * (K : ℝ) ≤ w_cut)
    (hd1 : 1 ≤ dStar) (hdsq : Squarefree dStar)
    (hdw : ∀ p ∈ dStar.primeFactors, w_cut < (p : ℝ)) :
    ∃ C : (Fin K → ℕ) × (Fin K → ℕ) → ℂ,
      (∀ mm', C mm' ≠ 0 → ∀ i, 1 ≤ mm'.1 i ∧ 1 ≤ mm'.2 i) ∧
      Summable (fun mm' ↦ ‖C mm'‖) ∧
      (∑' mm', ‖C mm'‖) ≤
        Real.exp (150 * (K : ℝ) ^ 2 / w_cut) * ((8 : ℝ) ^ dStar.primeFactors.card / (dStar : ℝ)) ∧
      (∀ w w' : Fin K → ℂ, (∀ i, 0 < (w i).re ∧ 0 < (w' i).re) →
        ∏' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)}, normEulerLocalFactor K kStar dStar p.1 w w' =
          ∑' mm', C mm' * ∏ i : Fin K, (mm'.1 i : ℂ) ^ (-w i) * (mm'.2 i : ℂ) ^ (-w' i)) := by
  obtain ⟨hsupp, hC_sum, hC_le, hHasProd⟩ :=
    normLocalCoeff_global_master (K := K) (kStar := kStar) hK1 hKw hd1 hdw
  refine ⟨globalDirichletCoeff w_cut dStar.primeFactors (fun p ↦ normLocalCoeff kStar dStar p),
    hsupp, hC_sum, ?_, fun w w' hw ↦
      (hHasProd w w' hw).tprod_eq.trans (tsum_congr fun mm' ↦ by rw [dirichletMonomial_def])⟩
  have hD_prod : ∏ p ∈ dStar.primeFactors, ∑' e, ‖normLocalCoeff (K := K) kStar dStar p e‖ ≤
      (8 : ℝ) ^ dStar.primeFactors.card / (dStar : ℝ) := by
    have hterm (p : ℕ) (hp : p ∈ dStar.primeFactors) :
        ∑' e, ‖normLocalCoeff (K := K) kStar dStar p e‖ ≤ 8 / (p : ℝ) :=
      normLocalCoeff_tsum_norm_dvd_le (Nat.mem_primeFactors.mp hp).1
        (Nat.mem_primeFactors.mp hp).2.1 hK1 (hKw.trans (hdw p hp).le)
    calc ∏ p ∈ dStar.primeFactors, ∑' e, ‖normLocalCoeff (K := K) kStar dStar p e‖
        ≤ ∏ p ∈ dStar.primeFactors, (8 / (p : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hterm
      _ = (8 : ℝ) ^ dStar.primeFactors.card / (∏ p ∈ dStar.primeFactors, (p : ℝ)) := by
          rw [Finset.prod_div_distrib, Finset.prod_const]
      _ = (8 : ℝ) ^ dStar.primeFactors.card / (dStar : ℝ) := by
          congr 1; rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hdsq]
  calc ∑' mm', ‖globalDirichletCoeff w_cut dStar.primeFactors
          (fun p ↦ normLocalCoeff kStar dStar p) mm'‖
      ≤ (∏ p ∈ dStar.primeFactors, ∑' e, ‖normLocalCoeff (K := K) kStar dStar p e‖) *
          Real.exp (150 * (K : ℝ) ^ 2 / w_cut) := hC_le
    _ ≤ ((8 : ℝ) ^ dStar.primeFactors.card / (dStar : ℝ)) *
          Real.exp (150 * (K : ℝ) ^ 2 / w_cut) :=
        mul_le_mul_of_nonneg_right hD_prod (Real.exp_nonneg _)
    _ = Real.exp (150 * (K : ℝ) ^ 2 / w_cut) *
          ((8 : ℝ) ^ dStar.primeFactors.card / (dStar : ℝ)) := mul_comm _ _

/-- **Case medium primes (separated `∏_{p ∣ dStar} eulerLocalFactor p`)**: convergent multivariate
Dirichlet-series expansion factoring `∏_{p ∈ dStar.primeFactors} eulerLocalFactor K kStar dStar p`
outside the series, with `L^1` coefficient norm
`≤ exp(150 * K^2 / w_cut) * (1 + 8 * K / w_cut) ^ dStar.primeFactors.card`. -/
theorem exists_dirichletSeries_normEuler_medium {K kStar dStar : ℕ} {w_cut : ℝ}
    (hK1 : 1 ≤ K) (hKw : 8 * (K : ℝ) ≤ w_cut)
    (hd1 : 1 ≤ dStar) (hdw : ∀ p ∈ dStar.primeFactors, w_cut < (p : ℝ)) :
    ∃ C : (Fin K → ℕ) × (Fin K → ℕ) → ℂ,
      (∀ mm', C mm' ≠ 0 → ∀ i, 1 ≤ mm'.1 i ∧ 1 ≤ mm'.2 i) ∧
      Summable (fun mm' ↦ ‖C mm'‖) ∧
      (∑' mm', ‖C mm'‖) ≤
        Real.exp (150 * (K : ℝ) ^ 2 / w_cut) *
          (1 + 8 * (K : ℝ) / w_cut) ^ dStar.primeFactors.card ∧
      (∀ w w' : Fin K → ℂ, (∀ i, 0 < (w i).re ∧ 0 < (w' i).re) →
        ∏' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)}, normEulerLocalFactor K kStar dStar p.1 w w' =
          (∏ p ∈ dStar.primeFactors, eulerLocalFactor K kStar dStar p w w') *
            ∑' mm', C mm' * ∏ i : Fin K, (mm'.1 i : ℂ) ^ (-w i) * (mm'.2 i : ℂ) ^ (-w' i)) := by
  have hw2 : 2 ≤ w_cut := by linarith [show (1 : ℝ) ≤ K by exact_mod_cast hK1]
  let c : ℕ → (Fin K → ℕ) × (Fin K → ℕ) → ℂ := fun p ↦
    if p ∣ dStar then zetaLocalCoeff p else normLocalCoeff kStar dStar p
  let B : ℕ → ℝ := fun p ↦ 75 * (K : ℝ) ^ 2 * (1 / (p : ℝ) ^ 2)
  obtain ⟨hsq_sum, hsq_le⟩ := tsum_prime_gt_inv_sq_le hw2
  have hB_sum : Summable (fun p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} ↦ B p.1) :=
    hsq_sum.mul_left _
  have hD : ∀ p ∈ dStar.primeFactors, p.Prime ∧ w_cut < (p : ℝ) :=
    fun p hp ↦ ⟨(Nat.mem_primeFactors.mp hp).1, hdw p hp⟩
  have hnd_of_notMem {p : ℕ} (hp : p.Prime) (hpD : p ∉ dStar.primeFactors) : ¬ p ∣ dStar :=
    fun hd ↦ hpD (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩)
  have hc_sum (p : ℕ) (hp : p.Prime) (hpw : w_cut < (p : ℝ)) : Summable (fun e ↦ ‖c p e‖) := by
    dsimp only [c]; split_ifs with hd
    · exact (zetaLocalCoeff_props hp (hKw.trans hpw.le) hK1).1
    · exact (normLocalCoeff_not_dvd_bounds hp hd hK1 (hKw.trans hpw.le)).2.1
  obtain ⟨hsupp, hC_sum, hC_le, hHasProd⟩ := globalDirichletCoeff_master (w_cut := w_cut)
    (D_fin := dStar.primeFactors) hD c
    (fun p hp hpw hpD ↦ by
      have hnd := hnd_of_notMem hp hpD
      simp only [c, ite_eq_right hnd]
      exact (normLocalCoeff_not_dvd_bounds hp hnd hK1 (hKw.trans hpw.le)).1)
    hc_sum (fun p ↦ by dsimp [B]; positivity) hB_sum
    (fun p hp hpw hpD ↦ by
      have hnd := hnd_of_notMem hp hpD
      simp only [c, ite_eq_right hnd]
      exact (normLocalCoeff_not_dvd_bounds hp hnd hK1 (hKw.trans hpw.le)).2.2.trans_eq
        (by dsimp [B]; ring))
  refine ⟨globalDirichletCoeff w_cut dStar.primeFactors c, hsupp, hC_sum, ?_, fun w w' hw ↦ ?_⟩
  · have hD_prod : ∏ p ∈ dStar.primeFactors, ∑' e, ‖c p e‖ ≤
        (1 + 8 * (K : ℝ) / w_cut) ^ dStar.primeFactors.card := by
      have hterm (p : ℕ) (hp : p ∈ dStar.primeFactors) :
          ∑' e, ‖c p e‖ ≤ 1 + 8 * (K : ℝ) / w_cut := by
        have hpp := (Nat.mem_primeFactors.mp hp).1
        have hpd := (Nat.mem_primeFactors.mp hp).2.1
        have hpw : w_cut < (p : ℝ) := hdw p hp
        simp only [c, ite_eq_left hpd]
        refine (zetaLocalCoeff_props hpp (hKw.trans hpw.le) hK1).2.1.trans ?_
        gcongr
      calc ∏ p ∈ dStar.primeFactors, ∑' e, ‖c p e‖
          ≤ ∏ _p ∈ dStar.primeFactors, (1 + 8 * (K : ℝ) / w_cut) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hterm
        _ = (1 + 8 * (K : ℝ) / w_cut) ^ dStar.primeFactors.card := Finset.prod_const _
    have hB_le :
        ∑' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)}, B p.1 ≤ 150 * (K : ℝ) ^ 2 / w_cut := by
      dsimp only [B]; rw [tsum_mul_left]
      calc 75 * (K : ℝ) ^ 2 * ∑' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)}, 1 / (p.1 : ℝ) ^ 2
          ≤ 75 * (K : ℝ) ^ 2 * (2 / w_cut) := mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = 150 * (K : ℝ) ^ 2 / w_cut := by ring
    calc ∑' mm', ‖globalDirichletCoeff w_cut dStar.primeFactors c mm'‖
        ≤ (∏ p ∈ dStar.primeFactors, ∑' e, ‖c p e‖) *
            Real.exp (∑' p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)}, B p.1) := hC_le
      _ ≤ (1 + 8 * (K : ℝ) / w_cut) ^ dStar.primeFactors.card *
            Real.exp (150 * (K : ℝ) ^ 2 / w_cut) :=
          mul_le_mul hD_prod (Real.exp_le_exp.mpr hB_le) (Real.exp_nonneg _) (by positivity)
      _ = Real.exp (150 * (K : ℝ) ^ 2 / w_cut) *
            (1 + 8 * (K : ℝ) / w_cut) ^ dStar.primeFactors.card := mul_comm _ _
  · have hhp := hHasProd w w' hw
    let D_sub : Finset {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} :=
      dStar.primeFactors.attach.map ⟨fun p ↦ ⟨p.1, hD p.1 p.2⟩,
        fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h : _ = _)⟩
    have hmem_D (p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)}) : p ∈ D_sub ↔ p.1 ∣ dStar := by
      simp only [D_sub, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
        Nat.mem_primeFactors, ne_eq, show dStar ≠ 0 by omega, not_false_eq_true, and_true]
      refine ⟨fun ⟨q, ⟨_, hqd⟩, hqp⟩ ↦ ?_, fun hpd ↦ ⟨p.1, ⟨p.2.1, hpd⟩, rfl⟩⟩
      have : q = p.1 := congrArg Subtype.val hqp; subst this; exact hqd
    have hfin_prod : HasProd
        (fun p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} ↦
          if p.1 ∣ dStar then eulerLocalFactor K kStar dStar p.1 w w' else 1)
        (∏ p ∈ dStar.primeFactors, eulerLocalFactor K kStar dStar p w w') := by
      have h1 := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional _) (s := D_sub)
        (f := fun p : {p : ℕ // p.Prime ∧ w_cut < (p : ℝ)} ↦
          if p.1 ∣ dStar then eulerLocalFactor K kStar dStar p.1 w w' else 1)
        fun p hp ↦ ite_eq_right (mt (hmem_D p).mpr hp)
      have hval : (∏ p ∈ D_sub,
          if p.1 ∣ dStar then eulerLocalFactor K kStar dStar p.1 w w' else 1) =
          ∏ p ∈ dStar.primeFactors, eulerLocalFactor K kStar dStar p w w' := by
        rw [Finset.prod_map]
        have hattach := Finset.prod_attach dStar.primeFactors
          (fun p ↦ eulerLocalFactor K kStar dStar p w w')
        rw [← hattach]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        exact ite_eq_left (Nat.mem_primeFactors.mp p.2).2.1
      rwa [hval] at h1
    have hmul_prod := hfin_prod.mul hhp
    refine ((hmul_prod.congr_fun fun p ↦ ?_).tprod_eq).trans ?_
    · have hKp : 8 * (K : ℝ) ≤ (p.1 : ℝ) := hKw.trans p.2.2.le
      obtain ⟨_, _, hz_ev⟩ := zetaLocalCoeff_props p.2.1 hKp hK1
      by_cases hpd : p.1 ∣ dStar
      · simp only [c, ite_eq_left hpd, normEulerLocalFactor_def, hz_ev w w' hw]
      · simp only [c, ite_eq_right hpd, one_mul]
        exact (normLocalCoeff_tsum_eval p.2.1 hK1 hKp hw).symm
    · rw [tsum_congr fun mm' ↦ by rw [dirichletMonomial_def]]

end DirichletSeriesExpansions

end Papers.arxiv_2604_15042
