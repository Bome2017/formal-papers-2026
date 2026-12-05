module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surender Kumar, Sumandeep Kaur,
   "Irreducible $\mathbb Z_+$-modules over $\mathbb Z[\sqrt[m]{d_1},\sqrt[m]{d_2},\ldots,
   \sqrt[m]{d_r}]$", arXiv:2609.36904, https://arxiv.org/abs/2609.36904. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Real.BesicovitchNthRoot
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Papers.arxiv_2609_36904.Defs
public import Papers.arxiv_2609_36904.MatrixMethod

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The Radical Subring $\mathbb{Z}[\sqrt[m]{d_1}, \ldots, \sqrt[m]{d_r}] \subseteq \mathbb{R}$

This module constructs the canonical real subring
`R = ℤ[d₁^(1/m), ..., dᵣ^(1/m)] ⊆ ℝ` (`radicalSubring m d`), proves that it is a unital integral
domain with a $\mathbb{Z}$-basis of rank `m ^ r` satisfying `IsZPlusRingBasis`, and constructs the
explicit cyclic $\mathbb{Z}_+$-modules of rank `m` over `ℤ[d^(1/m)]` arising in `Theorem 3.2`.

## Main declarations

* `Papers.arxiv_2609_36904.radicalRoot`: `((d j : ℝ) ^ ((1 : ℝ) / (m : ℝ)))`.
* `Papers.arxiv_2609_36904.radicalSubring`: `Subring.closure` of `{radicalRoot m d j}` in `ℝ`.
* `Papers.arxiv_2609_36904.radicalMonomial`: real product `∏ j, (d j) ^ (e j / m)` for
  `e : Fin r → Fin m`.
* `Papers.arxiv_2609_36904.radicalMonomial_linearIndependent_rat`: `ℚ`-linear independence of
  `radicalMonomial` proved directly from `Real.linearIndependent_prod_rpow_prime_lt` when each
  `d j` satisfies `IsNotPrimePower m (d j)` and distinct `d j` are pairwise coprime.
* `Papers.arxiv_2609_36904.radicalBasis`: canonical $\mathbb{Z}$-basis of `radicalSubring m d`
  indexed by `Fin r → Fin m`.
* `Papers.arxiv_2609_36904.isZPlusRingBasis_radicalBasis`: proof that `radicalBasis` is a
  unital $\mathbb{Z}_+$-ring basis.
* `Papers.arxiv_2609_36904.singleRadicalSubmodule`: the explicit cyclic $\mathbb{Z}_+$-module
  `ℤ⟨...⟩` inside `ℝ` attached to a factorization `∏ i, b i = d`, together with its
  $\mathbb{Z}_+$-basis, action matrix `cyclicMatrix b`, and irreducibility when
  `IsNotPrimePower m d`.

## Source correspondence

* Section 1 & Section 2: `radicalSubring`, `radicalBasis`,
  `isZPlusRingBasis_radicalBasis`
* Section 3, Theorem 3.2, explicit module side: `singleRadicalSubmodule`,
  `singleRadicalBasis`, `isZPlusModuleBasis_singleRadicalBasis`,
  `isIrreducibleZPlusModule_singleRadicalBasis`

## Formalization Notes

* When `d` is `m`-th power free (`d ≥ 2`) and `m` is composite, `d` can still be a `p`-th power
  for some prime `p ∣ m` (e.g. `m = 4, d = 4`), in which case `ℤ[d^(1/m)]` does not have rank
  `m` over `ℤ`. Replacing "`m`-th power free" by `IsNotPrimePower m (d j)` ensures exact rank
  `m ^ r`.
-/

@[expose] public section

namespace Papers.arxiv_2609_36904

section RadicalSubring

/-- The positive real `m`-th root `(d : ℝ) ^ (1 / (m : ℝ))`. -/
noncomputable def radicalRoot (m d : ℕ) : ℝ :=
  (d : ℝ) ^ ((1 : ℝ) / (m : ℝ))

theorem radicalRoot_def (m d : ℕ) : radicalRoot m d = (d : ℝ) ^ ((1 : ℝ) / (m : ℝ)) :=
  rfl

@[simp]
theorem radicalRoot_one_left (d : ℕ) : radicalRoot 1 d = d := by
  simp [radicalRoot]

@[simp]
theorem radicalRoot_one_right (m : ℕ) : radicalRoot m 1 = 1 := by
  simp [radicalRoot]

@[simp]
theorem radicalRoot_pos {m d : ℕ} (hd : 0 < d) : 0 < radicalRoot m d :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _

theorem radicalRoot_pow_m {m d : ℕ} (hm : 0 < m) : (radicalRoot m d) ^ m = d := by
  unfold radicalRoot
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg d)]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [one_div_mul_cancel hm0, Real.rpow_one]

/-- The real subring `ℤ[d₁^(1/m), ..., dᵣ^(1/m)] ⊆ ℝ`. -/
noncomputable def radicalSubring {r : ℕ} (m : ℕ) (d : Fin r → ℕ) : Subring ℝ :=
  Subring.closure (Set.range fun j : Fin r ↦ radicalRoot m (d j))

theorem radicalSubring_def {r : ℕ} (m : ℕ) (d : Fin r → ℕ) :
    radicalSubring m d = Subring.closure (Set.range fun j : Fin r ↦ radicalRoot m (d j)) :=
  rfl

theorem radicalSubring_le_iff {r m : ℕ} {d : Fin r → ℕ} {S : Subring ℝ} :
    radicalSubring m d ≤ S ↔ ∀ j : Fin r, radicalRoot m (d j) ∈ S := by
  rw [radicalSubring, Subring.closure_le]
  exact ⟨fun h j ↦ h ⟨j, rfl⟩, by rintro h _ ⟨j, rfl⟩; exact h j⟩

theorem radicalRoot_mem_subring {r : ℕ} (m : ℕ) (d : Fin r → ℕ) (j : Fin r) :
    radicalRoot m (d j) ∈ radicalSubring m d :=
  Subring.subset_closure ⟨j, rfl⟩

/-- The real monomial `∏ j, (d j : ℝ) ^ ((e j : ℝ) / (m : ℝ))` for `e : Fin r → Fin m`. -/
noncomputable def radicalMonomial {r : ℕ} (m : ℕ) (d : Fin r → ℕ) (e : Fin r → Fin m) : ℝ :=
  ∏ j : Fin r, (d j : ℝ) ^ (((e j : ℕ) : ℝ) / (m : ℝ))

theorem radicalMonomial_eq_prod_pow {r : ℕ} (m : ℕ) {d : Fin r → ℕ}
    (e : Fin r → Fin m) :
    radicalMonomial m d e = ∏ j : Fin r, (radicalRoot m (d j)) ^ (e j : ℕ) := by
  unfold radicalMonomial radicalRoot
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg (d j)), one_div, mul_comm, ← div_eq_mul_inv]

theorem radicalMonomial_mem_subring {r : ℕ} (m : ℕ) (d : Fin r → ℕ) (e : Fin r → Fin m) :
    radicalMonomial m d e ∈ radicalSubring m d := by
  rw [radicalMonomial_eq_prod_pow]
  exact prod_mem fun j _ ↦ pow_mem (radicalRoot_mem_subring m d j) (e j : ℕ)

theorem radicalMonomial_zero {r : ℕ} {m : ℕ} (hm : 0 < m) (d : Fin r → ℕ) :
    radicalMonomial m d (fun _ ↦ ⟨0, hm⟩) = 1 := by
  simp [radicalMonomial]

theorem radicalMonomial_single {r : ℕ} {m : ℕ} (hm : 1 < m) (d : Fin r → ℕ) (j₀ : Fin r) :
    let _ : DecidableEq (Fin r) := inferInstance
    radicalMonomial m d (fun j ↦ if j = j₀ then ⟨1, hm⟩ else ⟨0, Nat.zero_lt_of_lt hm⟩) =
      radicalRoot m (d j₀) := by
  let _ : DecidableEq (Fin r) := inferInstance
  change radicalMonomial m d _ = _
  rw [radicalMonomial_eq_prod_pow, Finset.prod_eq_single j₀]
  · simp
  · intro j _ hj
    simp [hj]
  · exact fun h ↦ absurd (Finset.mem_univ j₀) h

theorem radicalMonomial_mul {r : ℕ} {m : ℕ} (hm : 0 < m) {d : Fin r → ℕ}
    (hd : ∀ j : Fin r, 0 < d j) (e₁ e₂ : Fin r → Fin m) :
    radicalMonomial m d e₁ * radicalMonomial m d e₂ =
      ((∏ j : Fin r, (d j) ^ (((e₁ j : ℕ) + (e₂ j : ℕ)) / m) : ℕ) : ℝ) *
        radicalMonomial m d fun j ↦
          ⟨((e₁ j : ℕ) + (e₂ j : ℕ)) % m, Nat.mod_lt _ hm⟩ := by
  unfold radicalMonomial
  push_cast
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hdj : (0 : ℝ) < d j := Nat.cast_pos.mpr (hd j)
  rw [← Real.rpow_add hdj, ← Real.rpow_natCast (d j : ℝ), ← Real.rpow_add hdj]
  congr 1
  have hdiv : (e₁ j : ℕ) + (e₂ j : ℕ) =
      m * (((e₁ j : ℕ) + (e₂ j : ℕ)) / m) + (((e₁ j : ℕ) + (e₂ j : ℕ)) % m) :=
    (Nat.div_add_mod _ m).symm
  have hdiv_r : ((e₁ j : ℕ) : ℝ) + ((e₂ j : ℕ) : ℝ) =
      (m : ℝ) * ((((e₁ j : ℕ) + (e₂ j : ℕ)) / m : ℕ) : ℝ) +
        ((((e₁ j : ℕ) + (e₂ j : ℕ)) % m : ℕ) : ℝ) := by
    exact_mod_cast hdiv
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp [hm0]
  linarith

end RadicalSubring

section LinearIndependence

private theorem prime_factor_mod_ne_of_not_prime_power {m d : ℕ} (hm : 0 < m)
    (hd : IsNotPrimePower m d) (k₁ k₂ : Fin m) (hk : k₁ ≠ k₂) :
    ∃ p : ℕ, p.Prime ∧ p ∣ d ∧
      ¬ ((m : ℤ) ∣ ((k₁.1 : ℤ) - (k₂.1 : ℤ)) * (d.factorization p : ℤ)) := by
  by_contra h
  push Not at h
  have hne : (k₁.1 : ℤ) - (k₂.1 : ℤ) ≠ 0 := fun h0 ↦
    hk (Fin.ext (by omega))
  let δ : ℕ := ((k₁.1 : ℤ) - (k₂.1 : ℤ)).natAbs
  have hδ_pos : 0 < δ := Int.natAbs_pos.mpr hne
  have hδ_lt : δ < m := by
    have hk1 : k₁.1 < m := k₁.2
    have hk2 : k₂.1 < m := k₂.2
    dsimp [δ]
    omega
  let g : ℕ := Nat.gcd m δ
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m hδ_pos
  have hg_lt : g < m := lt_of_le_of_lt (Nat.gcd_le_right m hδ_pos) hδ_lt
  have hm_div : 1 < m / g := by
    have hmul : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m δ)
    by_contra hle
    have hle' : m / g ≤ 1 := Nat.le_of_not_lt hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle' with h0 | h1
    · rw [h0, mul_zero] at hmul; omega
    · rw [h1, mul_one] at hmul; omega
  obtain ⟨q, hq_prime, hq_dvd_mg⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hm_div)
  have hq_dvd_m : q ∣ m := dvd_trans hq_dvd_mg (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m δ))
  have hq_not_dvd_d : ∃ p ∈ d.primeFactors, ¬ (q ∣ d.factorization p) := by
    by_contra h_all
    push Not at h_all
    let a : ℕ := ∏ p ∈ d.primeFactors, p ^ (d.factorization p / q)
    have ha_pow : a ^ q = d := by
      dsimp [a]
      rw [← Finset.prod_pow]
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hd.1.ne']
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [← pow_mul, Nat.div_mul_cancel (h_all p hp)]
    exact hd.2 q hq_prime hq_dvd_m a ha_pow
  obtain ⟨p, hp_mem, hp_not_dvd⟩ := hq_not_dvd_d
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp_mem
  have hm_dvd_z : (m : ℤ) ∣ ((k₁.1 : ℤ) - (k₂.1 : ℤ)) * (d.factorization p : ℤ) :=
    h p hp_prime hp_dvd_d
  have hm_dvd : m ∣ δ * d.factorization p := by
    rcases hm_dvd_z with ⟨c, hc⟩
    have hc_abs : (m : ℕ) ∣ ((m : ℤ) * c).natAbs := ⟨c.natAbs, by simp [Int.natAbs_mul]⟩
    have heq_abs : ((m : ℤ) * c).natAbs = δ * d.factorization p := by
      rw [← hc, Int.natAbs_mul, Int.natAbs_natCast]
    exact heq_abs ▸ hc_abs
  have hm_div_g_eq : q ∣ m / g := hq_dvd_mg
  have hcop : Nat.Coprime (m / g) (δ / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hq_cop : Nat.Coprime q (δ / g) := hcop.coprime_dvd_left hm_div_g_eq
  have hm_mul_div : (m / g) * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m δ)
  have hδ_mul_div : (δ / g) * g = δ := Nat.div_mul_cancel (Nat.gcd_dvd_right m δ)
  have hdvd_div : (m / g) ∣ (δ / g) * d.factorization p := by
    rcases hm_dvd with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have h1 : g * ((m / g) * c) = g * ((δ / g) * d.factorization p) := by
      have hm1 : (m / g) * g = m := hm_mul_div
      have hδ1 : (δ / g) * g = δ := hδ_mul_div
      calc
        g * ((m / g) * c) = ((m / g) * g) * c := by ring
        _ = m * c := by rw [hm1]
        _ = δ * d.factorization p := hc.symm
        _ = ((δ / g) * g) * d.factorization p := by rw [hδ1]
        _ = g * ((δ / g) * d.factorization p) := by ring
    exact (Nat.mul_left_cancel hg_pos h1).symm
  have hq_dvd_prod : q ∣ (δ / g) * d.factorization p := dvd_trans hm_div_g_eq hdvd_div
  exact hp_not_dvd (hq_cop.dvd_of_dvd_mul_left hq_dvd_prod)

private theorem finset_prod_rpow_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (y : ℝ) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, f i ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

theorem radicalMonomial_linearIndependent_rat {r m : ℕ} (hm : 0 < m)
    {d : Fin r → ℕ} (hd : ∀ j : Fin r, IsNotPrimePower m (d j))
    (hcop : Pairwise fun j₁ j₂ : Fin r ↦ Nat.Coprime (d j₁) (d j₂)) :
    LinearIndependent ℚ (radicalMonomial m d) := by
  classical
  let S : Finset ℕ := Finset.univ.biUnion fun j : Fin r ↦ (d j).primeFactors
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨j, _, hpj⟩
    exact Nat.prime_of_mem_primeFactors hpj
  have hdisj : ∀ (j₁ j₂ : Fin r) (p : ℕ), j₁ ≠ j₂ → p ∣ d j₁ → p ∣ d j₂ → ¬ p.Prime := by
    intro j₁ j₂ p hne h1 h2 hp
    have hc : Nat.Coprime (d j₁) (d j₂) := hcop hne
    have hp1 : p ∣ 1 := hc.gcd_eq_one ▸ Nat.dvd_gcd h1 h2
    exact hp.not_dvd_one hp1
  let expQ : (Fin r → Fin m) → S → ℕ :=
    fun e p ↦ (∑ j : Fin r, (e j : ℕ) * (d j).factorization p.1) / m
  let expR : (Fin r → Fin m) → (S → Fin m) :=
    fun e p ↦ ⟨(∑ j : Fin r, (e j : ℕ) * (d j).factorization p.1) % m, Nat.mod_lt _ hm⟩
  have hde_eq : ∀ e : Fin r → Fin m,
      radicalMonomial m d e =
        ((∏ p : S, (p.1 : ℚ) ^ expQ e p : ℚ) : ℝ) *
          ∏ p : S, (p.1 : ℝ) ^ (((expR e p : ℕ) : ℝ) / (m : ℝ)) := by
    intro e
    have hd_prod : ∀ j : Fin r, (d j : ℝ) =
        ∏ p ∈ (d j).primeFactors, (p : ℝ) ^ (d j).factorization p := fun j ↦ by
      exact_mod_cast (Nat.prod_factorization_pow_eq_self (hd j).1.ne').symm
    have hmon_S : radicalMonomial m d e =
        ∏ p : S, (p.1 : ℝ) ^ (((∑ j : Fin r, (e j : ℕ) * (d j).factorization p.1 : ℕ) : ℝ) /
          (m : ℝ)) := by
      unfold radicalMonomial
      have hfactor : ∀ j : Fin r,
          (d j : ℝ) ^ (((e j : ℕ) : ℝ) / (m : ℝ)) =
            ∏ p ∈ (d j).primeFactors,
              (p : ℝ) ^ ((((e j : ℕ) * (d j).factorization p : ℕ) : ℝ) / (m : ℝ)) := by
        intro j
        rw [hd_prod j, finset_prod_rpow_aux _ _ (fun p _ ↦ pow_nonneg (Nat.cast_nonneg p) _)]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
        rw [← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul hp_pos.le]
        congr 1
        push_cast
        ring
      simp_rw [hfactor]
      have hsub : ∀ j : Fin r, (d j).primeFactors ⊆ S := fun j ↦
        Finset.subset_biUnion_of_mem (fun j ↦ (d j).primeFactors) (Finset.mem_univ j)
      have hprod_S : ∀ j : Fin r,
          (∏ p ∈ (d j).primeFactors,
            (p : ℝ) ^ ((((e j : ℕ) * (d j).factorization p : ℕ) : ℝ) / (m : ℝ))) =
            ∏ p : S, (p.1 : ℝ) ^ ((((e j : ℕ) * (d j).factorization p.1 : ℕ) : ℝ) / (m : ℝ)) := by
        intro j
        rw [Finset.prod_subset (hsub j) (fun p hpS hp ↦ by
          have hfac0 : (d j).factorization p = 0 := by
            by_contra hnz
            exact hp (Nat.mem_primeFactors.mpr
              ⟨hS p hpS, Nat.dvd_of_factorization_pos hnz, (hd j).1.ne'⟩)
          simp [hfac0])]
        exact (Finset.prod_attach S _).symm
      simp_rw [hprod_S]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hp_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (hS p.1 p.2).pos
      have hsum_r : ((∑ j : Fin r, (e j : ℕ) * (d j).factorization p.1 : ℕ) : ℝ) / (m : ℝ) =
          ∑ j : Fin r, (((e j : ℕ) * (d j).factorization p.1 : ℕ) : ℝ) / (m : ℝ) := by
        push_cast
        rw [Finset.sum_div]
      rw [hsum_r, Real.rpow_sum_of_pos hp_pos]
    rw [hmon_S]
    push_cast
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hp_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (hS p.1 p.2).pos
    rw [← Real.rpow_natCast (p.1 : ℝ) (expQ e p), ← Real.rpow_add hp_pos]
    congr 1
    let N : ℕ := ∑ j : Fin r, (e j : ℕ) * (d j).factorization p.1
    have hdiv : N = m * expQ e p + (expR e p : ℕ) := (Nat.div_add_mod N m).symm
    have hdiv_r : (N : ℝ) = (m : ℝ) * (expQ e p : ℝ) + ((expR e p : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    calc
      (∑ x : Fin r, ((e x : ℕ) : ℝ) * ((d x).factorization p.1 : ℝ)) / (m : ℝ)
          = (N : ℝ) / (m : ℝ) := by push_cast [N]; rfl
      _ = ((m : ℝ) * (expQ e p : ℝ) + ((expR e p : ℕ) : ℝ)) / (m : ℝ) := by rw [hdiv_r]
      _ = (expQ e p : ℝ) + ((expR e p : ℕ) : ℝ) / (m : ℝ) := by field_simp [hm0]
  have hexpR_inj : Function.Injective expR := by
    intro e₁ e₂ heq
    ext j
    by_contra hne
    have hkj : e₁ j ≠ e₂ j := fun h ↦ hne (congrArg Fin.val h)
    obtain ⟨p, hp_prime, hp_dvd, hp_not_dvd⟩ :=
      prime_factor_mod_ne_of_not_prime_power hm (hd j) (e₁ j) (e₂ j) hkj
    have hpS : p ∈ S :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, (hd j).1.ne'⟩⟩
    have hmod : (∑ l : Fin r, (e₁ l : ℕ) * (d l).factorization p) % m =
        (∑ l : Fin r, (e₂ l : ℕ) * (d l).factorization p) % m :=
      congrArg Fin.val (congrFun heq ⟨p, hpS⟩)
    have hfac_zero : ∀ l : Fin r, l ≠ j → (d l).factorization p = 0 := by
      intro l hlj
      by_contra hnz
      have hp_dvd_l : p ∣ d l := Nat.dvd_of_factorization_pos hnz
      exact hdisj j l p hlj.symm hp_dvd hp_dvd_l hp_prime
    have hsum1 : ∑ l : Fin r, (e₁ l : ℕ) * (d l).factorization p =
        (e₁ j : ℕ) * (d j).factorization p := by
      rw [Finset.sum_eq_single j]
      · intro l _ hlj
        rw [hfac_zero l hlj, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ j) h
    have hsum2 : ∑ l : Fin r, (e₂ l : ℕ) * (d l).factorization p =
        (e₂ j : ℕ) * (d j).factorization p := by
      rw [Finset.sum_eq_single j]
      · intro l _ hlj
        rw [hfac_zero l hlj, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ j) h
    rw [hsum1, hsum2] at hmod
    have hmod_z : (((e₁ j : ℕ) : ℤ) * ((d j).factorization p : ℤ)) % (m : ℤ) =
        (((e₂ j : ℕ) : ℤ) * ((d j).factorization p : ℤ)) % (m : ℤ) := by
      exact_mod_cast hmod
    have hdvd_z :
        (m : ℤ) ∣ (((e₁ j : ℕ) : ℤ) - ((e₂ j : ℕ) : ℤ)) * ((d j).factorization p : ℤ) := by
      rw [sub_mul]
      exact Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod_z)
    exact hp_not_dvd hdvd_z
  let w : (Fin r → Fin m) → ℚ := fun e ↦ ∏ p : S, (p.1 : ℚ) ^ expQ e p
  have hw_ne : ∀ e : Fin r → Fin m, w e ≠ 0 := fun e ↦
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr (hS p.1 p.2).ne_zero)
  have hli_base := (Real.linearIndependent_prod_rpow_prime_lt hm hS).comp expR hexpR_inj
  rw [Fintype.linearIndependent_iff] at hli_base ⊢
  intro c hc e
  have hc' : ∑ i : Fin r → Fin m, (c i * w i) •
      (fun e₀ : S → Fin m ↦ ∏ p : S, (p.1 : ℝ) ^ (((e₀ p : ℕ) : ℝ) / (m : ℝ))) (expR i) = 0 := by
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Rat.smul_def, Rat.smul_def, hde_eq i]
    dsimp [w]
    push_cast
    ring
  have hzero := hli_base (fun i ↦ c i * w i) hc' e
  exact (mul_eq_zero.mp hzero).resolve_right (hw_ne e)

end LinearIndependence

section ZBasisAndRingStructure

theorem radicalSubring_le_span {r m : ℕ} (hm : 0 < m) {d : Fin r → ℕ}
    (hd : ∀ j : Fin r, 0 < d j) :
    (radicalSubring m d).toAddSubgroup.toIntSubmodule ≤
      Submodule.span ℤ (Set.range (radicalMonomial m d)) := by
  let V : AddSubgroup ℝ := (Submodule.span ℤ (Set.range (radicalMonomial m d))).toAddSubgroup
  have h1 : (1 : ℝ) ∈ V := by
    refine Submodule.subset_span ⟨fun _ ↦ ⟨0, hm⟩, ?_⟩
    exact radicalMonomial_zero hm d
  have hmul_gen : ∀ e₁ e₂ : Fin r → Fin m, radicalMonomial m d e₁ * radicalMonomial m d e₂ ∈ V := by
    intro e₁ e₂
    rw [radicalMonomial_mul hm hd e₁ e₂]
    let c : ℕ := ∏ j : Fin r, (d j) ^ (((e₁ j : ℕ) + (e₂ j : ℕ)) / m)
    have hsmul : (c : ℝ) *
        radicalMonomial m d (fun j ↦ ⟨((e₁ j : ℕ) + (e₂ j : ℕ)) % m, Nat.mod_lt _ hm⟩) =
        (c : ℤ) • radicalMonomial m d
          (fun j ↦ ⟨((e₁ j : ℕ) + (e₂ j : ℕ)) % m, Nat.mod_lt _ hm⟩) := by
      simp [zsmul_eq_mul]
    rw [hsmul]
    exact Submodule.smul_mem _ (c : ℤ) (Submodule.subset_span ⟨_, rfl⟩)
  have hmul : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V := by
    intro x hx y hy
    change x ∈ Submodule.span ℤ (Set.range (radicalMonomial m d)) at hx
    change y ∈ Submodule.span ℤ (Set.range (radicalMonomial m d)) at hy
    induction hx using Submodule.span_induction generalizing y with
    | mem x hx =>
      rcases hx with ⟨e₁, rfl⟩
      induction hy using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨e₂, rfl⟩
        exact hmul_gen e₁ e₂
      | zero => simp
      | add a b _ _ ha hb => rw [mul_add]; exact V.add_mem ha hb
      | smul n a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ n ha
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact V.add_mem (ha _ hy) (hb _ hy)
    | smul n a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ n (ha _ hy)
  let S : Subring ℝ :=
    { carrier := V
      mul_mem' := fun ha hb ↦ hmul _ ha _ hb
      one_mem' := h1
      add_mem' := fun ha hb ↦ V.add_mem ha hb
      zero_mem' := V.zero_mem
      neg_mem' := fun ha ↦ V.neg_mem ha }
  have hgen : ∀ j : Fin r, radicalRoot m (d j) ∈ S := by
    intro j
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm_gt
    · change (d j : ℝ) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) ∈
        Submodule.span ℤ (Set.range (radicalMonomial 1 d))
      have h_eq : (d j : ℝ) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) = (d j : ℤ) • (1 : ℝ) := by
        simp [zsmul_eq_mul]
      rw [h_eq]
      exact Submodule.smul_mem _ (d j : ℤ) h1
    · classical
      rw [← radicalMonomial_single hm_gt d j]
      exact Submodule.subset_span ⟨_, rfl⟩
  have hle : radicalSubring m d ≤ S := by
    rw [radicalSubring, Subring.closure_le]
    rintro _ ⟨j, rfl⟩
    exact hgen j
  exact hle

/-- Canonical $\mathbb{Z}$-basis of `radicalSubring m d` indexed by `Fin r → Fin m`. -/
noncomputable def radicalBasis {r m : ℕ} (hm : 0 < m)
    {d : Fin r → ℕ} (hd : ∀ j : Fin r, IsNotPrimePower m (d j))
    (hcop : Pairwise fun j₁ j₂ : Fin r ↦ Nat.Coprime (d j₁) (d j₂)) :
    Module.Basis (Fin r → Fin m) ℤ (radicalSubring m d) :=
  let vec : (Fin r → Fin m) → radicalSubring m d :=
    fun e ↦ ⟨radicalMonomial m d e, radicalMonomial_mem_subring m d e⟩
  have hli : LinearIndependent ℤ vec := by
    have hli_Q : LinearIndependent ℚ (radicalMonomial m d) :=
      radicalMonomial_linearIndependent_rat hm hd hcop
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hc_real : ∑ j ∈ s, (c j : ℚ) • radicalMonomial m d j = 0 := by
      have hval := congrArg Subtype.val hc
      have hsum_val : (∑ j ∈ s, c j • vec j : radicalSubring m d).1 =
          ∑ j ∈ s, c j • radicalMonomial m d j := by
        simp [vec]
      rw [hsum_val] at hval
      change ∑ j ∈ s, c j • radicalMonomial m d j = 0 at hval
      rw [← hval]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Rat.smul_def, zsmul_eq_mul]
    have hq0 : (c i : ℚ) = 0 :=
      linearIndependent_iff'.mp hli_Q s (fun j ↦ (c j : ℚ)) hc_real i hi
    exact Int.cast_injective hq0
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range vec) := by
    intro x _
    have hx := radicalSubring_le_span hm (fun j ↦ (hd j).1) x.2
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx ⊢
    rcases hx with ⟨c, hc⟩
    refine ⟨c, Subtype.ext ?_⟩
    have hsum_val : ((c.sum fun e a ↦ a • vec e : radicalSubring m d) : ℝ) =
        c.sum fun e a ↦ a • radicalMonomial m d e := by
      simp [Finsupp.sum, vec]
    rw [hsum_val]
    exact hc
  Module.Basis.mk hli hsp

@[simp]
theorem radicalBasis_apply {r m : ℕ} (hm : 0 < m)
    {d : Fin r → ℕ} (hd : ∀ j : Fin r, IsNotPrimePower m (d j))
    (hcop : Pairwise fun j₁ j₂ : Fin r ↦ Nat.Coprime (d j₁) (d j₂))
    (e : Fin r → Fin m) :
    ((radicalBasis hm hd hcop e : radicalSubring m d) : ℝ) = radicalMonomial m d e := by
  unfold radicalBasis
  rw [Module.Basis.coe_mk]

/-- `radicalBasis hm hd hcop` is a unital $\mathbb{Z}_+$-ring basis of `radicalSubring m d`. -/
theorem isZPlusRingBasis_radicalBasis {r m : ℕ} (hm : 0 < m)
    {d : Fin r → ℕ} (hd : ∀ j : Fin r, IsNotPrimePower m (d j))
    (hcop : Pairwise fun j₁ j₂ : Fin r ↦ Nat.Coprime (d j₁) (d j₂)) :
    IsZPlusRingBasis (radicalBasis hm hd hcop) := by
  classical
  let b := radicalBasis hm hd hcop
  let e0 : Fin r → Fin m := fun _ ↦ ⟨0, hm⟩
  have hb0 : b e0 = 1 := by
    apply Subtype.ext
    simpa [b, e0] using radicalMonomial_zero hm d
  refine ⟨⟨e0, hb0⟩, fun e₁ e₂ l ↦ ?_⟩
  let c : ℕ := ∏ j : Fin r, (d j) ^ (((e₁ j : ℕ) + (e₂ j : ℕ)) / m)
  let rExp : Fin r → Fin m := fun j ↦ ⟨((e₁ j : ℕ) + (e₂ j : ℕ)) % m, Nat.mod_lt _ hm⟩
  have hmul : b e₁ * b e₂ = (c : ℤ) • b rExp := by
    apply Subtype.ext
    change ((b e₁ : radicalSubring m d) : ℝ) * ((b e₂ : radicalSubring m d) : ℝ) =
      ((c : ℤ) • ((b rExp : radicalSubring m d) : ℝ))
    rw [radicalBasis_apply, radicalBasis_apply, radicalBasis_apply,
      radicalMonomial_mul hm (fun j ↦ (hd j).1) e₁ e₂]
    simp [c, rExp, zsmul_eq_mul]
  rw [hmul, map_zsmul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_apply]
  split_ifs
  · exact Int.natCast_nonneg c
  · exact le_rfl

/-- `radicalSubring m d` has rank `m ^ r` as a $\mathbb{Z}$-module when each `d j` satisfies
`IsNotPrimePower m (d j)` and distinct `d j` are pairwise coprime. -/
theorem finrank_radicalSubring {r m : ℕ} (hm : 0 < m)
    {d : Fin r → ℕ} (hd : ∀ j : Fin r, IsNotPrimePower m (d j))
    (hcop : Pairwise fun j₁ j₂ : Fin r ↦ Nat.Coprime (d j₁) (d j₂)) :
    Module.finrank ℤ (radicalSubring m d) = m ^ r := by
  have hb := radicalBasis hm hd hcop
  rw [Module.finrank_eq_card_basis hb, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

end ZBasisAndRingStructure

section SingleRadicalExplicitModule

/-- Cyclic basis vector `μ i` in `ℝ` attached to a factorization `b : Fin m → ℕ`:
`μ i = (∏ k : Fin m, (b k : ℝ) ^ ((k - i).1)) ^ (1 / m)`.
In 1-based notation `b_1, …, b_m` (`b_k = b ⟨k - 1, _⟩`),
`μ_1 = (b_2 b_3^2 ⋯ b_m^(m-1))^(1/m)`, `μ_2 = (b_3 b_4^2 ⋯ b_1^(m-1))^(1/m)`, ...,
`μ_m = (b_1 b_2^2 ⋯ b_(m-1)^(m-1))^(1/m)`, satisfying `d^(1/m) * μ i = b (i - 1) * μ (i - 1)`,
so the action matrix of `d^(1/m)` on `μ` is `cyclicMatrix b`. -/
noncomputable def cyclicProdVector {m : ℕ} (hm : 0 < m) (b : Fin m → ℕ) (i : Fin m) : ℝ :=
  let _ : NeZero m := ⟨hm.ne'⟩
  (∏ k : Fin m, (b k : ℝ) ^ ((k - i).1)) ^ ((1 : ℝ) / (m : ℝ))

private theorem cyclicProdVector_pos {m : ℕ} (hm : 0 < m) {b : Fin m → ℕ}
    (hb : ∀ k : Fin m, 0 < b k) (i : Fin m) :
    0 < cyclicProdVector hm b i := by
  unfold cyclicProdVector
  apply Real.rpow_pos_of_pos
  exact Finset.prod_pos fun k _ ↦ pow_pos (Nat.cast_pos.mpr (hb k)) _

/-- Explicit `d^(1/m)` action on `cyclicProdVector`:
`d^(1/m) * μ i = b (i - 1) * μ (i - 1)` in `ℝ`. -/
theorem radicalRoot_mul_cyclicProdVector {m d : ℕ} (hm : 0 < m) {b : Fin m → ℕ}
    (hprod : ∏ k : Fin m, b k = d) (hd : 0 < d) (i : Fin m) :
    let _ : NeZero m := ⟨hm.ne'⟩
    radicalRoot m d * cyclicProdVector hm b i =
      (b (i - 1) : ℝ) * cyclicProdVector hm b (i - 1) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have hb_pos : ∀ k : Fin m, 0 < b k := fun k ↦
    Nat.pos_of_dvd_of_pos (hprod ▸ Finset.dvd_prod_of_mem b (Finset.mem_univ k)) hd
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hLHS_pos : 0 < radicalRoot m d * cyclicProdVector hm b i :=
    mul_pos (radicalRoot_pos hd) (cyclicProdVector_pos hm hb_pos i)
  have hRHS_pos : 0 < (b (i - 1) : ℝ) * cyclicProdVector hm b (i - 1) :=
    mul_pos (Nat.cast_pos.mpr (hb_pos (i - 1))) (cyclicProdVector_pos hm hb_pos (i - 1))
  refine (pow_left_inj₀ hLHS_pos.le hRHS_pos.le hm.ne').mp ?_
  rw [mul_pow, mul_pow, radicalRoot_pow_m hm]
  have hpow_cyc : ∀ x : Fin m, (cyclicProdVector hm b x) ^ m =
      ∏ k : Fin m, (b k : ℝ) ^ ((k - x).1) := by
    intro x
    unfold cyclicProdVector
    have hnonneg : 0 ≤ ∏ k : Fin m, (b k : ℝ) ^ ((k - x).1) :=
      Finset.prod_nonneg fun k _ ↦ pow_nonneg (Nat.cast_nonneg _) _
    rw [← Real.rpow_mul_natCast hnonneg, one_div_mul_cancel hm0, Real.rpow_one]
  rw [hpow_cyc i, hpow_cyc (i - 1), ← hprod]
  push_cast
  rw [← Finset.prod_mul_distrib]
  have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin m))
    (fun k ↦ (b k : ℝ) ^ ((k - (i - 1)).1)) (Finset.mem_univ (i - 1))
  have hprod_rhs : (b (i - 1) : ℝ) ^ m * ∏ k : Fin m, (b k : ℝ) ^ ((k - (i - 1)).1) =
      ∏ k : Fin m, (b k : ℝ) ^ ((k - (i - 1)).1 + if k = i - 1 then m else 0) := by
    let g : Fin m → ℝ := fun k ↦ (b k : ℝ) ^ ((k - (i - 1)).1 + if k = i - 1 then m else 0)
    have hsplit_g := Finset.mul_prod_erase (Finset.univ : Finset (Fin m)) g
      (Finset.mem_univ (i - 1))
    rw [← hsplit, ← hsplit_g]
    have hg_self : g (i - 1) =
        (b (i - 1) : ℝ) ^ m * (b (i - 1) : ℝ) ^ ((i - 1 - (i - 1)).1) := by
      dsimp [g]
      simp [mul_comm]
    have hg_erase : ∏ x ∈ Finset.univ.erase (i - 1), g x =
        ∏ x ∈ Finset.univ.erase (i - 1), (b x : ℝ) ^ ((x - (i - 1)).1) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hne : k ≠ i - 1 := (Finset.mem_erase.mp hk).1
      simp [g, hne]
    rw [hg_self, hg_erase]
    ring
  rw [hprod_rhs]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← pow_succ']
  congr 1
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm1
  · have hki : k = i := Subsingleton.elim k i
    have hi0 : i - 1 = k := Subsingleton.elim (i - 1) k
    subst hki
    simp
  · have h1val : ((1 : Fin m) : ℕ) = 1 := by
      simp [Nat.mod_eq_of_lt hm1]
    have hm1_val : ((-1 : Fin m) : ℕ) = m - 1 := by
      change (0 - 1 : Fin m).1 = m - 1
      rw [Fin.val_sub, Fin.val_zero, h1val, add_zero, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    by_cases hk : k = i - 1
    · subst hk
      have hki : i - 1 - i = (-1 : Fin m) := by abel
      simp only [sub_self, Fin.val_zero, ↓reduceIte, zero_add]
      rw [hki, hm1_val, Nat.sub_add_cancel hm]
    · simp only [hk, ↓reduceIte, add_zero]
      have hdiff : k - (i - 1) = (k - i) + 1 := by abel
      have hne : k - i ≠ -1 := by
        intro h0
        apply hk
        calc k = (k - i) + i := (sub_add_cancel k i).symm
          _ = (-1) + i := by rw [h0]
          _ = i - 1 := by abel
      have hne_val : (k - i).1 ≠ m - 1 := by
        intro hval
        apply hne
        apply Fin.ext
        rw [hval, hm1_val]
      have hlt : (k - i).1 + 1 < m := Nat.lt_of_le_of_ne (k - i).2 (by omega)
      rw [hdiff, Fin.val_add, h1val, Nat.mod_eq_of_lt hlt, add_comm]

theorem cyclicProdVector_linearIndependent_int {m d : ℕ} (hm : 0 < m)
    (hd : IsNotPrimePower m d) {b : Fin m → ℕ} (hprod : ∏ k : Fin m, b k = d) :
    LinearIndependent ℤ (cyclicProdVector hm b) := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  have hb_pos : ∀ k : Fin m, 0 < b k := fun k ↦
    Nat.pos_of_dvd_of_pos (hprod ▸ Finset.dvd_prod_of_mem b (Finset.mem_univ k)) hd.1
  let μ₀ : ℝ := cyclicProdVector hm b 0
  have hμ₀_pos : 0 < μ₀ := cyclicProdVector_pos hm hb_pos 0
  have hμ₀_ne : μ₀ ≠ 0 := hμ₀_pos.ne'
  let powTerm : Fin m → ℝ := fun k ↦ (radicalRoot m d) ^ (k.1)
  have hpow_single : ∀ k : Fin m, powTerm k =
      radicalMonomial m (fun _ : Fin 1 ↦ d) (fun _ ↦ k) := by
    intro k
    unfold powTerm radicalMonomial
    rw [Fintype.prod_unique, radicalRoot,
      ← Real.rpow_mul_natCast (Nat.cast_nonneg d), one_div, mul_comm, ← div_eq_mul_inv]
  have hpow_li : LinearIndependent ℚ powTerm := by
    let hcop : Pairwise fun j₁ j₂ : Fin 1 ↦ Nat.Coprime d d := fun j₁ j₂ h ↦
      absurd (Subsingleton.elim j₁ j₂) h
    have hli_mon := radicalMonomial_linearIndependent_rat hm (fun _ ↦ hd) hcop
    let e : Fin m ≃ (Fin 1 → Fin m) := (Equiv.funUnique (Fin 1) (Fin m)).symm
    have hcomp : powTerm = (radicalMonomial m (fun _ : Fin 1 ↦ d)) ∘ e := by
      ext k
      rw [Function.comp_apply, hpow_single]
      congr 1
    rw [hcomp]
    exact hli_mon.comp e e.injective
  have hvec_formula : ∀ s : Fin m, ∃ q : ℕ, 0 < q ∧
      (radicalRoot m d) ^ s.1 * μ₀ =
        (q : ℝ) * cyclicProdVector hm b (-s) := by
    intro s
    rcases s with ⟨n, hn⟩
    induction n with
    | zero =>
      refine ⟨1, one_pos, ?_⟩
      simp [μ₀]
    | succ n ih =>
      obtain ⟨q, hq_pos, hq_eq⟩ := ih (Nat.lt_of_succ_lt hn)
      let f : Fin m := ⟨n, Nat.lt_of_succ_lt hn⟩
      let g : Fin m := ⟨n + 1, hn⟩
      have hg_eq : g = f + 1 := Fin.ext (by simp [g, f, Fin.val_add, Nat.mod_eq_of_lt hn])
      have hneg : -g = -f - 1 := by rw [hg_eq]; abel
      have hact := radicalRoot_mul_cyclicProdVector hm hprod hd.1 (-f)
      refine ⟨q * b (-f - 1), mul_pos hq_pos (hb_pos _), ?_⟩
      calc
        (radicalRoot m d) ^ (n + 1) * μ₀ =
            radicalRoot m d * ((radicalRoot m d) ^ n * μ₀) := by rw [pow_succ', mul_assoc]
        _ = radicalRoot m d * ((q : ℝ) * cyclicProdVector hm b (-f)) := by rw [hq_eq]
        _ = (q : ℝ) * (radicalRoot m d * cyclicProdVector hm b (-f)) := by ring
        _ = (q : ℝ) * ((b (-f - 1) : ℝ) * cyclicProdVector hm b (-f - 1)) := by rw [hact]
        _ = ((q * b (-f - 1) : ℕ) : ℝ) * cyclicProdVector hm b (-g) := by
            push_cast [hneg]; ring
  choose coeff hcoeff_pos hcoeff_eq using hvec_formula
  let invPerm : Equiv.Perm (Fin m) := Equiv.neg (Fin m)
  have hli_neg : LinearIndependent ℤ (fun k : Fin m ↦ cyclicProdVector hm b (-k)) := by
    rw [linearIndependent_iff']
    intro S c hc i hi
    have hc' : ∑ k ∈ S, ((c k : ℚ) * (coeff k : ℚ)⁻¹) • powTerm k = 0 := by
      have hsum : ∑ k ∈ S, ((c k : ℝ) / (coeff k : ℝ)) * ((radicalRoot m d) ^ k.1 * μ₀) = 0 := by
        calc
          ∑ k ∈ S, ((c k : ℝ) / (coeff k : ℝ)) * ((radicalRoot m d) ^ k.1 * μ₀) =
              ∑ k ∈ S, (c k : ℝ) * cyclicProdVector hm b (-k) := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [hcoeff_eq k]
                have hk0 : (coeff k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hcoeff_pos k).ne'
                field_simp [hk0]
          _ = 0 := by simpa [zsmul_eq_mul] using hc
      have hfactor : (∑ k ∈ S, ((c k : ℝ) / (coeff k : ℝ)) * powTerm k) * μ₀ = 0 := by
        rw [Finset.sum_mul]
        calc
          ∑ k ∈ S, ((c k : ℝ) / (coeff k : ℝ)) * powTerm k * μ₀
              = ∑ k ∈ S, ((c k : ℝ) / (coeff k : ℝ)) * ((radicalRoot m d) ^ k.1 * μ₀) := by
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  simp only [powTerm]
                  ring
          _ = 0 := hsum
      have hpow_zero : ∑ k ∈ S, ((c k : ℝ) / (coeff k : ℝ)) * powTerm k = 0 :=
        (mul_eq_zero.mp hfactor).resolve_right hμ₀_ne
      rw [← hpow_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Rat.smul_def]
      push_cast
      rw [div_eq_mul_inv]
    have hq := linearIndependent_iff'.mp hpow_li S (fun k ↦ (c k : ℚ) * (coeff k : ℚ)⁻¹) hc' i hi
    have hinv_ne : (coeff i : ℚ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (hcoeff_pos i).ne')
    have hc0 : (c i : ℚ) = 0 := (mul_eq_zero.mp hq).resolve_right hinv_ne
    exact Int.cast_injective hc0
  have hcomp_id :
      (fun k : Fin m ↦ cyclicProdVector hm b (-k)) ∘ invPerm = cyclicProdVector hm b := by
    ext k
    simp [invPerm]
  rw [← hcomp_id]
  exact hli_neg.comp invPerm invPerm.injective

/-- The explicit rank-`m` `ℤ[d^(1/m)]`-submodule inside `ℝ` attached to a factorization
`∏ k, b k = d`. -/
noncomputable def singleRadicalSubmodule {m d : ℕ} (hm : 0 < m) (hd : 0 < d) {b : Fin m → ℕ}
    (hprod : ∏ k : Fin m, b k = d) : Submodule (radicalSubring m (fun _ : Fin 1 ↦ d)) ℝ where
  carrier := Submodule.span ℤ (Set.range (cyclicProdVector hm b))
  zero_mem' := Submodule.zero_mem _
  add_mem' ha hb := Submodule.add_mem _ ha hb
  smul_mem' r x hx := by
    let R := radicalSubring m (fun _ : Fin 1 ↦ d)
    let V : AddSubgroup ℝ := (Submodule.span ℤ (Set.range (cyclicProdVector hm b))).toAddSubgroup
    change x ∈ V at hx
    let S : Subring ℝ :=
      { carrier := {a : ℝ | ∀ y ∈ V, a * y ∈ V}
        mul_mem' := fun {a c} ha hc y hy ↦ by rw [mul_assoc]; exact ha _ (hc y hy)
        one_mem' := fun y hy ↦ by simpa using hy
        add_mem' := fun {a c} ha hc y hy ↦ by rw [add_mul]; exact V.add_mem (ha y hy) (hc y hy)
        zero_mem' := fun _ _ ↦ by simp
        neg_mem' := fun {a} ha y hy ↦ by rw [neg_mul]; exact V.neg_mem (ha y hy) }
    have hgen : ∀ j : Fin 1, radicalRoot m d ∈ S := by
      intro _ y hy
      change y ∈ Submodule.span ℤ (Set.range (cyclicProdVector hm b)) at hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨i, rfl⟩
        rw [radicalRoot_mul_cyclicProdVector hm hprod hd i]
        let _ : NeZero m := ⟨hm.ne'⟩
        have hsmul : (b (i - 1) : ℝ) * cyclicProdVector hm b (i - 1) =
            (b (i - 1) : ℤ) • cyclicProdVector hm b (i - 1) := by simp [zsmul_eq_mul]
        rw [hsmul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i - 1, rfl⟩)
      | zero => simp
      | add a c _ _ ha hc => rw [mul_add]; exact V.add_mem ha hc
      | smul n a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ n ha
    have hle : R ≤ S := Subring.closure_le.mpr (by rintro _ ⟨j, rfl⟩; exact hgen j)
    exact hle r.2 x hx

/-- Canonical $\mathbb{Z}$-basis of `singleRadicalSubmodule hm hd hprod` given by
`cyclicProdVector hm b`. -/
noncomputable def singleRadicalBasis {m d : ℕ} (hm : 0 < m) (hd : IsNotPrimePower m d)
    {b : Fin m → ℕ} (hprod : ∏ k : Fin m, b k = d) :
    Module.Basis (Fin m) ℤ (singleRadicalSubmodule hm hd.1 hprod) :=
  let vec : Fin m → singleRadicalSubmodule hm hd.1 hprod :=
    fun i ↦ ⟨cyclicProdVector hm b i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hli : LinearIndependent ℤ vec := by
    have hli_R := cyclicProdVector_linearIndependent_int hm hd hprod
    rw [linearIndependent_iff']
    intro S c hc i hi
    have hval := congrArg Subtype.val hc
    have hsum : (∑ j ∈ S, c j • vec j : singleRadicalSubmodule hm hd.1 hprod).1 =
        ∑ j ∈ S, c j • cyclicProdVector hm b j := by
      simp [vec]
    rw [hsum] at hval
    exact linearIndependent_iff'.mp hli_R S c hval i hi
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range vec) := by
    intro x _
    have hx : x.1 ∈ Submodule.span ℤ (Set.range (cyclicProdVector hm b)) := x.2
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx ⊢
    rcases hx with ⟨c, hc⟩
    refine ⟨c, Subtype.ext ?_⟩
    have hsum : ((c.sum fun i a ↦ a • vec i : singleRadicalSubmodule hm hd.1 hprod) : ℝ) =
        c.sum fun i a ↦ a • cyclicProdVector hm b i := by
      simp [Finsupp.sum, vec]
    rw [hsum]
    exact hc
  Module.Basis.mk hli hsp

@[simp]
theorem singleRadicalBasis_apply {m d : ℕ} (hm : 0 < m) (hd : IsNotPrimePower m d)
    {b : Fin m → ℕ} (hprod : ∏ k : Fin m, b k = d) (i : Fin m) :
    ((singleRadicalBasis hm hd hprod i : singleRadicalSubmodule hm hd.1 hprod) : ℝ) =
      cyclicProdVector hm b i := by
  unfold singleRadicalBasis
  rw [Module.Basis.coe_mk]

/-- The nonnegative action matrix of `radicalRoot m d` on `singleRadicalBasis hm hd hprod` is
precisely `cyclicMatrix b`. -/
theorem natActionMatrix_singleRadicalBasis {m d : ℕ} (hm : 0 < m) (hd : IsNotPrimePower m d)
    {b : Fin m → ℕ} (hprod : ∏ k : Fin m, b k = d) :
    natActionMatrix (singleRadicalBasis hm hd hprod)
        (⟨radicalRoot m d, radicalRoot_mem_subring m (fun _ : Fin 1 ↦ d) 0⟩ :
          radicalSubring m (fun _ : Fin 1 ↦ d)) =
      cyclicMatrix b := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  let bM := singleRadicalBasis hm hd hprod
  let α : radicalSubring m (fun _ : Fin 1 ↦ d) :=
    ⟨radicalRoot m d, radicalRoot_mem_subring m (fun _ : Fin 1 ↦ d) 0⟩
  have hsmul : ∀ i : Fin m, α • bM i = (b (i - 1) : ℤ) • bM (i - 1) := by
    intro i
    apply Subtype.ext
    change radicalRoot m d * (bM i : ℝ) = ((b (i - 1) : ℤ) • (bM (i - 1) : ℝ))
    rw [singleRadicalBasis_apply, singleRadicalBasis_apply,
      radicalRoot_mul_cyclicProdVector hm hprod hd.1 i]
    simp [zsmul_eq_mul]
  ext l j
  rw [natActionMatrix_apply]
  change ((singleRadicalBasis hm hd hprod).repr (α • bM j) l).toNat = cyclicMatrix b l j
  rw [hsmul j, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    (singleRadicalBasis hm hd hprod).repr_self_apply, cyclicMatrix_apply]
  have heq_iff : j - 1 = l ↔ j = l + 1 := ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩
  by_cases h : j - 1 = l
  · have h' : j = l + 1 := heq_iff.mp h
    simp [h']
  · have h' : j ≠ l + 1 := fun hj ↦ h (heq_iff.mpr hj)
    simp [h, h']

/-- Every power of `radicalRoot m d` acts with nonnegative coordinates on `singleRadicalBasis`,
so `singleRadicalBasis` is a $\mathbb{Z}_+$-module basis over `radicalBasis` (`Theorem 3.2`). -/
theorem isZPlusModuleBasis_singleRadicalBasis {m d : ℕ} (hm : 0 < m) (hd : IsNotPrimePower m d)
    {b : Fin m → ℕ} (hprod : ∏ k : Fin m, b k = d) :
    let hcop : Pairwise (fun _ _ : Fin 1 ↦ Nat.Coprime d d) := fun _ _ h ↦
      absurd (Subsingleton.elim _ _) h
    IsZPlusModuleBasis (radicalBasis hm (fun _ ↦ hd) hcop) (singleRadicalBasis hm hd hprod) := by
  intro hcop e j l
  let _ : NeZero m := ⟨hm.ne'⟩
  let R := radicalSubring m (fun _ : Fin 1 ↦ d)
  let bR := radicalBasis hm (fun _ ↦ hd) hcop
  let bM := singleRadicalBasis hm hd hprod
  let α : R := ⟨radicalRoot m d, radicalRoot_mem_subring m (fun _ : Fin 1 ↦ d) 0⟩
  have hbasis_eq : bR e = α ^ ((e 0 : ℕ)) := by
    apply Subtype.ext
    change ((bR e : R) : ℝ) = (radicalRoot m d) ^ (e 0 : ℕ)
    rw [radicalBasis_apply, radicalMonomial_eq_prod_pow, Fintype.prod_unique]
    rfl
  have hnonneg_α : ∀ a c : Fin m, 0 ≤ bM.repr (α • bM a) c := by
    intro a c
    have hsmul : α • bM a = (b (a - 1) : ℤ) • bM (a - 1) := by
      apply Subtype.ext
      change radicalRoot m d * (bM a : ℝ) = ((b (a - 1) : ℤ) • (bM (a - 1) : ℝ))
      rw [singleRadicalBasis_apply, singleRadicalBasis_apply,
        radicalRoot_mul_cyclicProdVector hm hprod hd.1 a]
      simp [zsmul_eq_mul]
    rw [hsmul, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, bM.repr_self_apply]
    split_ifs
    · exact mul_nonneg (Int.natCast_nonneg _) zero_le_one
    · rw [mul_zero]
  have hpow_nonneg : ∀ k : ℕ, ∀ a c : Fin m, 0 ≤ bM.repr ((α ^ k) • bM a) c := by
    intro k
    induction k with
    | zero =>
      intro a c
      simp only [pow_zero, one_smul, bM.repr_self_apply]
      split_ifs <;> norm_num
    | succ k ih =>
      intro a c
      rw [pow_succ', mul_smul]
      have hx : ((α ^ k) • bM a) = ∑ u : Fin m, bM.repr ((α ^ k) • bM a) u • bM u :=
        (bM.sum_repr _).symm
      rw [hx, Finset.smul_sum, map_sum, Finset.sum_apply']
      refine Finset.sum_nonneg fun u _ ↦ ?_
      rw [smul_comm, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (ih a u) (hnonneg_α u c)
  rw [hbasis_eq]
  exact hpow_nonneg (e 0 : ℕ) j l

/-- The explicit cyclic module `(singleRadicalSubmodule hm hd.1 hprod, singleRadicalBasis)` is an
irreducible $\mathbb{Z}_+$-module over `ℤ[d^(1/m)]` whenever `0 < m` and `IsNotPrimePower m d`. -/
theorem isIrreducibleZPlusModule_singleRadicalBasis {m d : ℕ} (hm : 0 < m)
    (hd : IsNotPrimePower m d) {b : Fin m → ℕ} (hprod : ∏ k : Fin m, b k = d) :
    IsIrreducibleZPlusModule (radicalSubring m (fun _ : Fin 1 ↦ d))
      (singleRadicalBasis hm hd hprod) := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  let bM := singleRadicalBasis hm hd hprod
  let α : radicalSubring m (fun _ : Fin 1 ↦ d) :=
    ⟨radicalRoot m d, radicalRoot_mem_subring m (fun _ : Fin 1 ↦ d) 0⟩
  have hb_pos : ∀ k : Fin m, 0 < b k := fun k ↦
    Nat.pos_of_dvd_of_pos (hprod ▸ Finset.dvd_prod_of_mem b (Finset.mem_univ k)) hd.1
  refine ⟨⟨⟨bM ⟨0, hm⟩, 0, fun h ↦ bM.ne_zero ⟨0, hm⟩ h⟩⟩, fun S hS ↦ ?_⟩
  by_cases hne : S = ∅
  · left; exact hne
  · right
    obtain ⟨j₀, hj₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hstep : ∀ j ∈ S, j - 1 ∈ S := by
      intro j hj
      have hmem : α • bM j ∈ Submodule.span ℤ (bM '' S) :=
        hS α (bM j) (Submodule.subset_span ⟨j, hj, rfl⟩)
      have hsmul : α • bM j = (b (j - 1) : ℤ) • bM (j - 1) := by
        apply Subtype.ext
        change radicalRoot m d * (bM j : ℝ) = ((b (j - 1) : ℤ) • (bM (j - 1) : ℝ))
        rw [singleRadicalBasis_apply, singleRadicalBasis_apply,
          radicalRoot_mul_cyclicProdVector hm hprod hd.1 j]
        simp [zsmul_eq_mul]
      rw [hsmul, Finsupp.mem_span_image_iff_linearCombination] at hmem
      rcases hmem with ⟨c, hc_supp, hc_eq⟩
      have hrepr : c = bM.repr ((b (j - 1) : ℤ) • bM (j - 1)) := by
        have hcoe : bM.repr.symm c = Finsupp.linearCombination ℤ bM c :=
          DFunLike.congr_fun bM.coe_repr_symm c
        apply bM.repr.symm.injective
        rw [bM.repr.symm_apply_apply, hcoe, hc_eq]
      have hsupp : j - 1 ∈ c.support := by
        rw [hrepr, Finsupp.mem_support_iff, map_zsmul, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul, bM.repr_self_apply]
        simp only [↓reduceIte, mul_one]
        exact Int.natCast_ne_zero.mpr (hb_pos _).ne'
      exact hc_supp hsupp
    have hback : ∀ n : ℕ, j₀ - Fin.ofNat m n ∈ S := by
      intro n
      induction n with
      | zero =>
        have h0 : Fin.ofNat m 0 = 0 := Fin.ext (by simp)
        simpa [h0] using hj₀
      | succ n ih =>
        have h1 : Fin.ofNat m 1 = 1 := Fin.ext (by simp)
        have hadd : Fin.ofNat m (n + 1) = Fin.ofNat m n + Fin.ofNat m 1 :=
          Fin.ext (by simp [Fin.val_add])
        have hsub : j₀ - Fin.ofNat m (n + 1) = (j₀ - Fin.ofNat m n) - 1 := by
          rw [hadd, h1]; abel
        rw [hsub]
        exact hstep _ ih
    ext j
    simp only [Set.mem_univ, iff_true]
    have hj_eq : j = j₀ - Fin.ofNat m (j₀ - j).1 := by
      have hfin : Fin.ofNat m (j₀ - j).1 = j₀ - j := Fin.ext (by simp)
      rw [hfin]
      abel
    rw [hj_eq]
    exact hback (j₀ - j).1

end SingleRadicalExplicitModule

end Papers.arxiv_2609_36904
