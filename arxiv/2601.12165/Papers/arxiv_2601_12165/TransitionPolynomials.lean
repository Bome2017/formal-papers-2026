module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v3), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12165.PartitionsRenewal
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basis
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic

/-!
# Monomial Symmetric Polynomials and Power-Sum Transition Polynomials

Formalization of the symmetric-function and power-sum transition polynomial machinery
(`m_b`, `Pol_b`, stability and padding invariance, uniqueness for `M ≥ |b|`, and explicit
non-uniqueness for `N < |b|`) supporting Section 1.1 (`FQHS_as_MPS_CMP.tex`, Theorem 1.1,
lines 230--272) of Severin Schraven and Simone Warzel, *"Fractional Quantum Hall States:
Infinite Matrix Product Representation and its Implications"* (`arXiv:2601.12165v3`).

## Main declarations

- `monomialSymm`, `occFact_smul_monomialSymm`, `monomialSymm_eq_inv_occFact_smul_sum`: bridge
  between `OrdPartition` and `MvPolynomial.msymm`.
- `stableMsymm`, `psumPartPoly`, `transitionPolyOfNatPart`, `transitionPoly`,
  `aeval_psum_transitionPoly`, `aeval_psum_transitionPoly_complex`: stable power-sum expansion of
  monomial symmetric polynomials.
- `aeval_psum_injective_of_le`, `transitionPoly_unique`, `transitionPoly_unique_of_forall`,
  `transitionPoly_bConcat_zero`, `thm_root_states_transitionPoly_nonunique_of_lt`: stability,
  padding invariance, uniqueness for `M ≥ |b|` (and uniformly across all `M`), and counterexample
  for `N < |b|`.
-/

public section

namespace Papers.arxiv_2601_12165

open MvPolynomial

noncomputable section

section MonomialSymmetric

/-- Monomial symmetric polynomial `m_b` indexed by an ordered partition `b : OrdPartition N`,
defined via `MvPolynomial.msymm` on `b.toNatPartition rfl`. -/
def monomialSymm (N : ℕ) (R : Type*) [CommSemiring R] (b : OrdPartition N) :
    MvPolynomial (Fin N) R :=
  MvPolynomial.msymm (Fin N) R (b.toNatPartition rfl)

/-- Unfolding lemma for `monomialSymm`. -/
theorem monomialSymm_def (N : ℕ) (R : Type*) [CommSemiring R] (b : OrdPartition N) :
    monomialSymm N R b = MvPolynomial.msymm (Fin N) R (b.toNatPartition rfl) := by rfl

/-- Explicit cardinality formula for the occupation number `lam.occ j`. -/
theorem ordPartition_occ_eq {k : ℕ} (lam : OrdPartition k) (j : ℕ) :
    lam.occ j = (Finset.univ.filter fun i : Fin k ↦ lam i = j).card := rfl

/-- Parts of `lam.toNatPartition hw` are the nonzero entries of `lam.occMultiset`. -/
theorem toNatPartition_parts_eq {k n : ℕ} (lam : OrdPartition k) (hw : lam.weight = n) :
    (lam.toNatPartition hw).parts = (Multiset.map lam.toFun Finset.univ.val).filter (· ≠ 0) :=
  Nat.Partition.ofSums_parts n lam.occMultiset hw

private lemma perm_fiber_eq {N M : ℕ} {lam : Fin N → ℕ} (hle : ∀ i, lam i ≤ M)
    (f : ∀ j : Fin (M + 1), { i : Fin N // lam i = j.1 } → { i : Fin N // lam i = j.1 })
    {j : Fin (M + 1)} {i : Fin N} (hi : lam i = j.1) :
    (f ⟨lam i, Nat.lt_succ_of_le (hle i)⟩ ⟨i, rfl⟩).1 = (f j ⟨i, hi⟩).1 := by
  rcases j with ⟨j, _⟩; dsimp only at hi; subst hi; rfl

/-- The permutation stabilizer of an ordered partition `lam` has cardinality `lam.occFact`. -/
theorem card_perm_stabilizer_eq_occFact {N : ℕ} (lam : OrdPartition N) :
    Fintype.card { π : Equiv.Perm (Fin N) // lam ∘ π = lam } = lam.occFact := by
  let M : ℕ := Finset.univ.sup lam.toFun
  have hle (i : Fin N) : lam i ≤ M := Finset.le_sup (f := lam.toFun) (Finset.mem_univ i)
  let eqv : { π : Equiv.Perm (Fin N) // lam ∘ π = lam } ≃
      ∀ j : Fin (M + 1), Equiv.Perm { i : Fin N // lam i = j.1 } :=
    { toFun := fun ⟨π, hπ⟩ j ↦
        { toFun := fun ⟨i, hi⟩ ↦ ⟨π i, by simpa [← hi] using congrFun hπ i⟩
          invFun := fun ⟨i, hi⟩ ↦ ⟨π.symm i, by
            simpa [← hi] using (congrFun hπ (π.symm i)).symm⟩
          left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (π.symm_apply_apply i)
          right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (π.apply_symm_apply i) }
      invFun := fun g ↦
        ⟨{ toFun := fun i ↦ (g ⟨lam i, Nat.lt_succ_of_le (hle i)⟩ ⟨i, rfl⟩).1
           invFun := fun i ↦ ((g ⟨lam i, Nat.lt_succ_of_le (hle i)⟩).symm ⟨i, rfl⟩).1
           left_inv := fun i ↦ by
             dsimp; rw [perm_fiber_eq hle (fun j ↦ ⇑(g j).symm) (g _ ⟨i, rfl⟩).2]
             exact congrArg Subtype.val ((g _).left_inv ⟨i, rfl⟩)
           right_inv := fun i ↦ by
             dsimp; rw [perm_fiber_eq hle (fun j ↦ ⇑(g j)) ((g _).symm ⟨i, rfl⟩).2]
             exact congrArg Subtype.val ((g _).right_inv ⟨i, rfl⟩) },
         funext fun i ↦ (g ⟨lam i, Nat.lt_succ_of_le (hle i)⟩ ⟨i, rfl⟩).2⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl)
      right_inv := fun g ↦ funext fun j ↦ Equiv.ext fun ⟨i, hi⟩ ↦
        Subtype.ext (perm_fiber_eq hle (fun r ↦ ⇑(g r)) hi) }
  rw [Fintype.card_congr eqv, Fintype.card_pi, lam.occFact_eq_prod_of_le hle,
    ← Fin.prod_univ_eq_prod_range (fun j ↦ Nat.factorial (lam.occ j))]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Fintype.card_perm, Fintype.card_subtype, ordPartition_occ_eq]

private lemma weightPartition_eq_toNatPartition_iff {N : ℕ} (b : OrdPartition N)
    {d : Fin N →₀ ℕ} (hd : d.degree = b.weight) :
    TauCeti.weightPartition d hd = b.toNatPartition rfl ↔
      ∃ σ : Equiv.Perm (Fin N), (fun i ↦ b (σ.symm i)) = d := by
  classical
  have hparts_d : (TauCeti.weightPartition d hd).parts =
      (Multiset.map (⇑d) Finset.univ.val).filter (· ≠ 0) := by
    have hsupp : d.support.val = Finset.univ.val.filter (fun i ↦ d i ≠ 0) := by
      rw [← Finset.filter_val]; congr 1; ext i; simp [Finsupp.mem_support_iff]
    rw [TauCeti.weightPartition_parts, hsupp, Multiset.filter_map]; rfl
  have hparts_b : (b.toNatPartition rfl).parts =
      (Multiset.map b.toFun Finset.univ.val).filter (· ≠ 0) := toNatPartition_parts_eq b rfl
  constructor
  · intro heq
    have hflt : (Multiset.map (⇑d) Finset.univ.val).filter (· ≠ 0) =
        (Multiset.map b.toFun Finset.univ.val).filter (· ≠ 0) := by
      rw [← hparts_d, ← hparts_b, heq]
    have hzero (f : Fin N → ℕ) : (Multiset.map f Finset.univ.val).filter (· = 0) =
        Multiset.replicate (N - ((Multiset.map f Finset.univ.val).filter (· ≠ 0)).card) 0 := by
      have ht := congrArg Multiset.card
        (Multiset.filter_add_not (· = 0) (Multiset.map f Finset.univ.val))
      rw [Multiset.card_add, Multiset.card_map, Finset.card_val, Finset.card_fin] at ht
      have hc : ((Multiset.map f Finset.univ.val).filter (· = 0)).card =
          N - ((Multiset.map f Finset.univ.val).filter (· ≠ 0)).card := by
        change _ + ((Multiset.map f Finset.univ.val).filter (· ≠ 0)).card = N at ht; omega
      rw [← hc]; exact Multiset.eq_replicate_card.mpr fun _ hx ↦ (Multiset.mem_filter.mp hx).2
    have hms : Multiset.map (⇑d) Finset.univ.val = Multiset.map b.toFun Finset.univ.val := by
      rw [← Multiset.filter_add_not (· = 0) (Multiset.map (⇑d) Finset.univ.val),
        ← Multiset.filter_add_not (· = 0) (Multiset.map b.toFun Finset.univ.val)]
      change (Multiset.map (⇑d) Finset.univ.val).filter (· = 0) +
          (Multiset.map (⇑d) Finset.univ.val).filter (· ≠ 0) =
        (Multiset.map b.toFun Finset.univ.val).filter (· = 0) +
          (Multiset.map b.toFun Finset.univ.val).filter (· ≠ 0)
      rw [hzero (⇑d), hzero b.toFun, hflt]
    have hcard (k : ℕ) : Fintype.card {x : Fin N // d x = k} =
        Fintype.card {x : Fin N // b x = k} := by
      have hk := congrArg (Multiset.count k) hms
      rw [Multiset.count_map, Multiset.count_map, Fintype.card_subtype, Fintype.card_subtype] at *
      simpa only [Finset.card_def, Finset.filter_val, eq_comm (a := k)] using hk
    let e := Equiv.ofFiberEquiv fun k ↦ Fintype.equivOfCardEq (hcard k)
    exact ⟨e.symm, funext fun i ↦ by
      simpa [e] using Equiv.ofFiberEquiv_map (fun k ↦ Fintype.equivOfCardEq (hcard k)) i⟩
  · rintro ⟨σ, hσ⟩; refine Nat.Partition.ext ?_; rw [hparts_d, hparts_b, ← hσ]
    have hmap : Multiset.map (fun i ↦ b (σ.symm i)) Finset.univ.val =
        Multiset.map b.toFun Finset.univ.val := by
      change Multiset.map (b.toFun ∘ σ.symm) Finset.univ.val = _
      rw [← Multiset.map_map, show Multiset.map (σ.symm : Fin N → Fin N) Finset.univ.val =
        Finset.univ.val from congrArg Finset.val (Finset.map_univ_equiv σ.symm)]
    rw [hmap]

private lemma prod_X_pow_perm {N : ℕ} (R : Type*) [CommSemiring R] (b : OrdPartition N)
    (σ : Equiv.Perm (Fin N)) :
    (∏ j : Fin N, (X (σ j) : MvPolynomial (Fin N) R) ^ b j) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ b (σ.symm i)) 1 := by
  have h1 : (∏ j : Fin N, (X (σ j) : MvPolynomial (Fin N) R) ^ b j) =
      ∏ i : Fin N, (X i : MvPolynomial (Fin N) R) ^ b (σ.symm i) :=
    Fintype.prod_equiv σ _ _ fun j ↦ by simp
  rw [h1, MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl

/-- Permutation-sum formula for monomial symmetric polynomials:
`M(b)! • m_b(X) = ∑_{σ ∈ S_N} ∏_j X_{σ(j)}^{b_j}`. -/
theorem occFact_smul_monomialSymm (N : ℕ) (R : Type*) [CommSemiring R] (b : OrdPartition N) :
    (b.occFact : R) • monomialSymm N R b =
      ∑ σ : Equiv.Perm (Fin N), ∏ j : Fin N, (X (σ j) : MvPolynomial (Fin N) R) ^ b j := by
  classical
  ext d; rw [monomialSymm_def, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum]
  simp_rw [prod_X_pow_perm R b, MvPolynomial.coeff_monomial]
  by_cases hd : d.degree = b.weight
  · rw [TauCeti.coeff_msymm R (b.toNatPartition rfl) hd]
    by_cases hwp : TauCeti.weightPartition d hd = b.toNatPartition rfl
    · simp only [hwp, ↓reduceIte, mul_one]
      obtain ⟨σ₀, hσ₀⟩ := (weightPartition_eq_toNatPartition_iff b hd).mp hwp
      have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦
          Finsupp.equivFunOnFinite.symm (fun i ↦ b (σ.symm i)) = d).card = b.occFact := by
        rw [← card_perm_stabilizer_eq_occFact b, Fintype.card_subtype]
        refine Finset.card_bij (fun σ _ ↦ σ.symm * σ₀) (fun σ hσ ↦ ?_)
          (fun _ _ _ _ h ↦ Equiv.symm_bijective.injective (mul_right_cancel h)) (fun π hπ ↦ ?_)
        · rw [Finset.mem_filter] at hσ ⊢; refine ⟨Finset.mem_univ _, funext fun j ↦ ?_⟩
          simpa [Equiv.Perm.mul_apply] using
            (congrFun (congrArg DFunLike.coe hσ.2) (σ₀ j)).trans (congrFun hσ₀ (σ₀ j)).symm
        · refine ⟨σ₀ * π⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            by ext j; simp [← Equiv.Perm.inv_def]⟩
          ext i
          have heq : (σ₀ * π⁻¹).symm i = π (σ₀.symm i) := by
            rw [← Equiv.Perm.inv_def, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply,
              Equiv.Perm.inv_def]
          change b ((σ₀ * π⁻¹).symm i) = d i; rw [heq]
          exact (congrFun (Finset.mem_filter.mp hπ).2 (σ₀.symm i)).trans (congrFun hσ₀ i)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    · simp only [hwp, ↓reduceIte, mul_zero]; symm
      refine Finset.sum_eq_zero fun σ _ ↦ ?_; rw [ite_eq_right_iff]; intro h
      exact absurd ((weightPartition_eq_toNatPartition_iff b hd).mpr
        ⟨σ, funext fun i ↦ congrFun (congrArg DFunLike.coe h) i⟩) hwp
  · rw [TauCeti.coeff_msymm_eq_zero_of_degree_ne R (b.toNatPartition rfl) hd, mul_zero]; symm
    refine Finset.sum_eq_zero fun σ _ ↦ ?_; rw [ite_eq_right_iff]; intro h; exfalso; apply hd
    rw [← h, show (Finsupp.equivFunOnFinite.symm fun i ↦ b (σ.symm i)).degree =
        ∑ i : Fin N, b (σ.symm i) from by rw [Finsupp.degree_eq_sum]; rfl,
      Equiv.sum_comp σ.symm b.toFun]; rfl

/-- The monomial symmetric polynomial on zero variables equals `1`. -/
@[simp] theorem monomialSymm_zero (R : Type*) [CommSemiring R] (b : OrdPartition 0) :
    monomialSymm 0 R b = 1 := by
  have h := occFact_smul_monomialSymm 0 R b
  have hocc : b.occFact = 1 := by
    rw [b.occFact_eq_prod_of_le (M := 0) fun i ↦ Fin.elim0 i, Finset.prod_range_one,
      ordPartition_occ_eq]
    simp
  simpa [hocc] using h

/-- Complex normalized formula for monomial symmetric polynomials:
`m_b(X) = (1 / M(b)!) • ∑_{σ ∈ S_N} ∏_j X_{σ(j)}^{b_j}`. -/
theorem monomialSymm_eq_inv_occFact_smul_sum (N : ℕ) (b : OrdPartition N) :
    monomialSymm N ℂ b = (1 / (b.occFact : ℂ)) •
      ∑ σ : Equiv.Perm (Fin N), ∏ j : Fin N, (X (σ j) : MvPolynomial (Fin N) ℂ) ^ b j := by
  have h := congrArg ((1 / (b.occFact : ℂ)) • ·) (occFact_smul_monomialSymm N ℂ b)
  rw [smul_smul, one_div, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr b.occFact_pos.ne'),
    one_smul] at h
  simpa [one_div] using h

end MonomialSymmetric

section TransitionPolynomial

private lemma coeff_aeval_snoc_zero {R : Type*} [CommSemiring R] (d : ℕ)
    (p : MvPolynomial (Fin (d + 1)) R) (e : Fin d →₀ ℕ) :
    (MvPolynomial.aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0) p).coeff e =
      p.coeff (Finsupp.mapDomain Fin.castSucc e) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | monomial k c =>
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    by_cases hk : k (Fin.last d) = 0
    · rw [hk, pow_zero, mul_one]
      let e₀ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ k i.castSucc
      have he₀ : C c * (∏ i : Fin d, (X i : MvPolynomial (Fin d) R) ^ k i.castSucc) =
          monomial e₀ c := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl
      have hmap : Finsupp.mapDomain (Fin.castSucc : Fin d → Fin (d + 1)) e₀ = k := by
        ext j; induction j using Fin.lastCases with
        | last =>
          rw [hk]; exact Finsupp.mapDomain_of_notMem_range _ _
            fun ⟨i, hi⟩ ↦ (Fin.castSucc_lt_last i).ne hi
        | cast i =>
          rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective (n := d))]; rfl
      rw [he₀, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : e₀ = e ↔ k = Finsupp.mapDomain (Fin.castSucc : Fin d → Fin (d + 1)) e := by
        rw [← hmap]; exact ⟨fun h ↦ by subst h; rfl,
          fun h ↦ Finsupp.mapDomain_injective (Fin.castSucc_injective (n := d)) h⟩
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · rfl
    · rw [zero_pow hk, mul_zero, mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
        MvPolynomial.coeff_monomial]
      symm; rw [ite_eq_right_iff]; intro h
      have hnot := Finsupp.mapDomain_of_notMem_range e (Fin.last d)
        (fun ⟨i, hi⟩ ↦ (Fin.castSucc_lt_last i).ne hi :
          Fin.last d ∉ Set.range (Fin.castSucc : Fin d → Fin (d + 1)))
      exact absurd (by rw [h]; exact hnot) hk

/-- Setting the last variable to zero in `msymm (Fin (d + 1)) R nu` yields `msymm (Fin d) R nu`
for all `d : ℕ`. -/
theorem aeval_snoc_zero_msymm {R : Type*} [CommSemiring R] {n : ℕ} (d : ℕ)
    (nu : n.Partition) :
    MvPolynomial.aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)
        (MvPolynomial.msymm (Fin (d + 1)) R nu) =
      MvPolynomial.msymm (Fin d) R nu := by
  classical
  ext e; rw [coeff_aeval_snoc_zero]
  set e' := Finsupp.mapDomain (Fin.castSucc : Fin d → Fin (d + 1)) e
  have hdeg : e'.degree = e.degree := Finsupp.degree_mapDomain Fin.castSucc e
  by_cases he : e.degree = n
  · have he' : e'.degree = n := hdeg.trans he
    rw [TauCeti.coeff_msymm R nu he', TauCeti.coeff_msymm R nu he]
    have hwp : TauCeti.weightPartition e' he' = TauCeti.weightPartition e he := by
      refine Nat.Partition.ext ?_
      rw [TauCeti.weightPartition_parts, TauCeti.weightPartition_parts,
        Finsupp.mapDomain_support_of_injective (Fin.castSucc_injective (n := d)),
        Finset.image_val_of_injOn (Fin.castSucc_injective (n := d)).injOn, Multiset.map_map]
      exact Multiset.map_congr rfl fun i _ ↦
        Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective (n := d)) e i
    simp [hwp]
  · have he' : e'.degree ≠ n := by rwa [hdeg]
    rw [TauCeti.coeff_msymm_eq_zero_of_degree_ne R nu he',
      TauCeti.coeff_msymm_eq_zero_of_degree_ne R nu he]

/-- The stable monomial symmetric function `m_ν` in `TauCeti.stableSymmetricSubmodule R n`. -/
def stableMsymm (R : Type*) [CommSemiring R] {n : ℕ} (nu : n.Partition) :
    TauCeti.stableSymmetricSubmodule R n :=
  ⟨fun d ↦ ⟨MvPolynomial.msymm (Fin d) R nu, TauCeti.msymm_mem_symmetricHomogeneousSubmodule nu⟩,
    TauCeti.mem_stableSymmetricSubmodule.mpr fun d ↦ by
      simpa using aeval_snoc_zero_msymm (R := R) d nu⟩

/-- Projection of `stableMsymm R nu` to `d` variables is `MvPolynomial.msymm (Fin d) R nu`. -/
@[simp] theorem coe_stableSymmetricProj_stableMsymm (R : Type*) [CommSemiring R] {n : ℕ}
    (d : ℕ) (nu : n.Partition) :
    (TauCeti.stableSymmetricProj R n d (stableMsymm R nu) : MvPolynomial (Fin d) R) =
      MvPolynomial.msymm (Fin d) R nu := by
  rw [stableMsymm, TauCeti.stableSymmetricProj_mk]

/-- Formal polynomial in `X_0, ..., X_{n-1}` representing the power-sum product `p_μ` for a
partition `μ` of `n`. -/
def psumPartPoly {n : ℕ} (mu : n.Partition) : MvPolynomial (Fin n) ℝ :=
  (mu.parts.map fun k : ℕ ↦
    if hk : 0 < k ∧ k ≤ n then (X ⟨k - 1, by omega⟩ : MvPolynomial (Fin n) ℝ) else 1).prod

/-- Unfolding lemma for `psumPartPoly`. -/
theorem psumPartPoly_def {n : ℕ} (mu : n.Partition) :
    psumPartPoly mu = (mu.parts.map fun k : ℕ ↦
      if hk : 0 < k ∧ k ≤ n then (X ⟨k - 1, by omega⟩ : MvPolynomial (Fin n) ℝ) else 1).prod := by
  rfl

/-- Evaluating `psumPartPoly mu` at `p_1, ..., p_n` in `M` variables yields
`psumPart (Fin M) ℝ mu`. -/
@[simp] theorem aeval_psum_psumPartPoly {n : ℕ} (mu : n.Partition) (M : ℕ) :
    MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.psum (Fin M) ℝ (i.1 + 1))
      (psumPartPoly mu) = MvPolynomial.psumPart (Fin M) ℝ mu := by
  rw [psumPartPoly_def, MvPolynomial.psumPart, map_multiset_prod, Multiset.map_map]
  congr 1; refine Multiset.map_congr rfl fun k hk ↦ ?_
  have hkpos : 0 < k := mu.parts_pos hk
  simp [hkpos, Nat.Partition.le_of_mem_parts hk, Nat.sub_add_cancel hkpos]

/-- Transition polynomial `Pol_ν ∈ ℝ[x_1, ..., x_n]` expressing `m_ν` in terms of `p_1, ..., p_n`.
-/
def transitionPolyOfNatPart {n : ℕ} (nu : n.Partition) : MvPolynomial (Fin n) ℝ :=
  ∑ mu : n.Partition,
    ((TauCeti.psumPartBasis (Fin n) ℝ (by simp : n ≤ Fintype.card (Fin n))).repr
      ⟨MvPolynomial.msymm (Fin n) ℝ nu, TauCeti.msymm_mem_symmetricHomogeneousSubmodule nu⟩ mu) •
    psumPartPoly mu

/-- Unfolding lemma for `transitionPolyOfNatPart`. -/
theorem transitionPolyOfNatPart_def {n : ℕ} (nu : n.Partition) :
    transitionPolyOfNatPart nu = ∑ mu : n.Partition,
      ((TauCeti.psumPartBasis (Fin n) ℝ (by simp : n ≤ Fintype.card (Fin n))).repr
        ⟨MvPolynomial.msymm (Fin n) ℝ nu, TauCeti.msymm_mem_symmetricHomogeneousSubmodule nu⟩
        mu) • psumPartPoly mu := by rfl

/-- Transition polynomial `Pol_b ∈ ℝ[x_1, ..., x_{|b|}]` for an ordered partition `b`. -/
def transitionPoly {N : ℕ} (b : OrdPartition N) : MvPolynomial (Fin b.weight) ℝ :=
  transitionPolyOfNatPart (b.toNatPartition rfl)

/-- Unfolding lemma for `transitionPoly`. -/
theorem transitionPoly_def {N : ℕ} (b : OrdPartition N) :
    transitionPoly b = transitionPolyOfNatPart (b.toNatPartition rfl) := by rfl

private lemma psumPartPoly_lift_degree {n : ℕ} (mu : n.Partition) :
    ∃ y : TauCeti.stableSymmetricSubmodule ℝ n,
      (MvPolynomial.aeval fun i : Fin n ↦
        DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule ℝ m) (i.1 + 1)
          (TauCeti.stablePsum ℝ (Nat.succ_ne_zero i.1))) (psumPartPoly mu) =
        DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule ℝ m) n y := by
  let g : MvPolynomial (Fin n) ℝ →ₐ[ℝ] TauCeti.SymmetricFunction ℝ :=
    MvPolynomial.aeval fun i : Fin n ↦
      DirectSum.of _ (i.1 + 1) (TauCeti.stablePsum ℝ (Nat.succ_ne_zero i.1))
  have hcast_of : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (z : TauCeti.stableSymmetricSubmodule ℝ d₁),
      DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule ℝ m) d₂ (cast (by rw [hd]) z) =
        DirectSum.of _ d₁ z := fun {d₁ d₂} hd z ↦ by subst hd; rfl
  have hex : ∀ s : Multiset ℕ, (∀ k ∈ s, 0 < k ∧ k ≤ n) →
      ∃ y : TauCeti.stableSymmetricSubmodule ℝ s.sum,
        (s.map fun k ↦ g (if hk : 0 < k ∧ k ≤ n then X ⟨k - 1, by omega⟩ else 1)).prod =
          DirectSum.of _ s.sum y := by
    intro s hs; induction s using Multiset.induction_on with
    | empty =>
      exact ⟨TauCeti.stableSymmetricOne ℝ,
        (TauCeti.SymmetricFunction.of_stableSymmetricOne (R := ℝ)).symm⟩
    | cons a s' ih =>
      have ha := hs a (Multiset.mem_cons_self a s')
      obtain ⟨y, hy⟩ := ih fun k hk ↦ hs k (Multiset.mem_cons_of_mem hk)
      have ha1 : (a - 1).succ = a := Nat.sub_add_cancel ha.1
      let z_a : TauCeti.stableSymmetricSubmodule ℝ a :=
        cast (by rw [ha1]) (TauCeti.stablePsum ℝ (Nat.succ_ne_zero (a - 1)))
      refine ⟨cast (by rw [Multiset.sum_cons]) (TauCeti.stableSymmetricMul ℝ a s'.sum z_a y), ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, hy,
        show g (if hk : 0 < a ∧ a ≤ n then X ⟨a - 1, by omega⟩ else 1) = DirectSum.of _ a z_a by
          simp only [ha.1, ha.2, and_self, ↓reduceDIte, g, aeval_X, z_a]
          exact (hcast_of ha1 _).symm,
        DirectSum.of_mul_of]
      exact (hcast_of (Multiset.sum_cons a s').symm _).symm
  obtain ⟨y, hy⟩ := hex mu.parts fun k hk ↦ ⟨mu.parts_pos hk, Nat.Partition.le_of_mem_parts hk⟩
  refine ⟨cast (by rw [mu.parts_sum]) y, ?_⟩
  rw [psumPartPoly_def, map_multiset_prod, Multiset.map_map, hcast_of mu.parts_sum y]
  exact hy

/-- Evaluating `transitionPolyOfNatPart nu` at the power sums in `M` variables gives
`MvPolynomial.msymm (Fin M) ℝ nu` for EVERY `M : ℕ`. -/
theorem aeval_psum_transitionPolyOfNatPart {n : ℕ} (nu : n.Partition) (M : ℕ) :
    MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.psum (Fin M) ℝ (i.1 + 1))
      (transitionPolyOfNatPart nu) = MvPolynomial.msymm (Fin M) ℝ nu := by
  let g : MvPolynomial (Fin n) ℝ →ₐ[ℝ] TauCeti.SymmetricFunction ℝ :=
    MvPolynomial.aeval fun i : Fin n ↦
      DirectSum.of _ (i.1 + 1) (TauCeti.stablePsum ℝ (Nat.succ_ne_zero i.1))
  let lhs : TauCeti.SymmetricFunction ℝ := g (transitionPolyOfNatPart nu)
  let rhs : TauCeti.SymmetricFunction ℝ := DirectSum.of _ n (stableMsymm ℝ nu)
  have hspec (d : ℕ) : TauCeti.SymmetricFunction.specialization ℝ d lhs =
      MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.psum (Fin d) ℝ (i.1 + 1))
        (transitionPolyOfNatPart nu) := by
    have hcomp : (TauCeti.SymmetricFunction.specialization ℝ d).comp g =
        MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.psum (Fin d) ℝ (i.1 + 1)) :=
      MvPolynomial.algHom_ext fun i ↦ by
        simp only [AlgHom.comp_apply, aeval_X, g, TauCeti.SymmetricFunction.specialization_of]
        exact TauCeti.coe_stableSymmetricProj_stablePsum ℝ (Nat.succ_ne_zero i.1) d
    exact DFunLike.congr_fun hcomp (transitionPolyOfNatPart nu)
  choose y hy using fun mu : n.Partition ↦ psumPartPoly_lift_degree mu
  let c (mu : n.Partition) : ℝ :=
    (TauCeti.psumPartBasis (Fin n) ℝ (by simp : n ≤ Fintype.card (Fin n))).repr
      ⟨MvPolynomial.msymm (Fin n) ℝ nu, TauCeti.msymm_mem_symmetricHomogeneousSubmodule nu⟩ mu
  let x : TauCeti.stableSymmetricSubmodule ℝ n := ∑ mu : n.Partition, c mu • y mu
  have hdeg : lhs = DirectSum.of _ n x := by
    simp only [lhs, transitionPolyOfNatPart_def, map_sum, map_smul]
    simp_rw [show ∀ mu, g (psumPartPoly mu) = DirectSum.of _ n (y mu) from hy,
      ← DirectSum.of_smul, ← map_sum]; rfl
  have hsn : TauCeti.SymmetricFunction.specialization ℝ n lhs =
      TauCeti.SymmetricFunction.specialization ℝ n rhs := by
    rw [hspec n, transitionPolyOfNatPart_def, map_sum]
    simp_rw [map_smul, aeval_psum_psumPartPoly]
    have hval := congrArg Subtype.val
      ((TauCeti.psumPartBasis (Fin n) ℝ (by simp : n ≤ Fintype.card (Fin n))).sum_repr
        ⟨MvPolynomial.msymm (Fin n) ℝ nu, TauCeti.msymm_mem_symmetricHomogeneousSubmodule nu⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul, TauCeti.coe_psumPartBasis] at hval
    rw [hval]; simp [rhs, TauCeti.SymmetricFunction.specialization_of]
  have heq_comp : x = stableMsymm ℝ nu := by
    refine TauCeti.stableSymmetricProj_injective (le_refl n) (Subtype.ext ?_)
    have h1 := TauCeti.SymmetricFunction.specialization_of (R := ℝ) n x
    have h2 := TauCeti.SymmetricFunction.specialization_of (R := ℝ) n (stableMsymm ℝ nu)
    rw [← hdeg] at h1; exact h1.symm.trans (hsn.trans h2)
  have hM := congrArg (TauCeti.SymmetricFunction.specialization ℝ M)
    (hdeg.trans (congrArg (DirectSum.of _ n) heq_comp))
  rw [hspec M] at hM; simpa [rhs, TauCeti.SymmetricFunction.specialization_of] using hM

/-- Evaluating `transitionPoly b` at `p_1, ..., p_{|b|}` in `M` variables gives
`MvPolynomial.msymm (Fin M) ℝ (b.toNatPartition rfl)` for any `M : ℕ`. -/
theorem aeval_psum_transitionPoly {N : ℕ} (b : OrdPartition N) (M : ℕ) :
    MvPolynomial.aeval (fun i : Fin b.weight ↦ MvPolynomial.psum (Fin M) ℝ (i.1 + 1))
      (transitionPoly b) = MvPolynomial.msymm (Fin M) ℝ (b.toNatPartition rfl) :=
  aeval_psum_transitionPolyOfNatPart (b.toNatPartition rfl) M

/-- Evaluating `transitionPoly b` at `p_1, ..., p_{|b|}` in `N` variables recovers
`monomialSymm N ℝ b`. -/
theorem aeval_psum_transitionPoly_self {N : ℕ} (b : OrdPartition N) :
    MvPolynomial.aeval (fun i : Fin b.weight ↦ MvPolynomial.psum (Fin N) ℝ (i.1 + 1))
      (transitionPoly b) = monomialSymm N ℝ b :=
  aeval_psum_transitionPoly b N

private lemma map_msymm_ringHom {σ R S : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] [CommSemiring S] (f : R →+* S) {n : ℕ} (nu : n.Partition) :
    MvPolynomial.map f (MvPolynomial.msymm σ R nu) = MvPolynomial.msymm σ S nu := by
  simp [MvPolynomial.msymm, map_sum, ← Multiset.prod_hom, Multiset.map_map]

/-- Complex version of the transition polynomial evaluation: evaluating `transitionPoly b` at
complex power sums yields `monomialSymm N ℂ b`. -/
theorem aeval_psum_transitionPoly_complex {N : ℕ} (b : OrdPartition N) :
    MvPolynomial.aeval (fun i : Fin b.weight ↦ MvPolynomial.psum (Fin N) ℂ (i.1 + 1))
      (MvPolynomial.map Complex.ofRealHom (transitionPoly b)) = monomialSymm N ℂ b := by
  have hcomp : (MvPolynomial.aeval fun i : Fin b.weight ↦
        MvPolynomial.psum (Fin N) ℂ (i.1 + 1)).toRingHom.comp
        (MvPolynomial.map Complex.ofRealHom) =
      (MvPolynomial.map Complex.ofRealHom).comp
        (MvPolynomial.aeval fun i : Fin b.weight ↦
          MvPolynomial.psum (Fin N) ℝ (i.1 + 1)).toRingHom := by
    ext x <;> simp [MvPolynomial.psum, map_sum]
  have h := congrArg (fun φ ↦ φ (transitionPoly b)) hcomp
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [h, aeval_psum_transitionPoly_self, monomialSymm_def, map_msymm_ringHom]; rfl

private def iterAlgHom {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (g : A →ₐ[R] A) : ℕ → A →ₐ[R] A
  | 0 => AlgHom.id R A
  | k + 1 => g.comp (iterAlgHom g k)

private lemma injective_of_surjective_algEnd {A : Type*} [CommRing A] [IsNoetherianRing A]
    {R : Type*} [CommRing R] [Algebra R A] (g : A →ₐ[R] A) (hsurj : Function.Surjective g) :
    Function.Injective g := by
  let I : ℕ →o Ideal A :=
    { toFun := fun k ↦ RingHom.ker (iterAlgHom g k).toRingHom
      monotone' := monotone_nat_of_le_succ fun k x hx ↦ by
        simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          iterAlgHom, AlgHom.comp_apply] at hx ⊢
        rw [hx, map_zero] }
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance I
  refine (injective_iff_map_eq_zero g).mpr fun x hx ↦ ?_
  have hit_surj : ∀ k : ℕ, Function.Surjective (iterAlgHom g k) := fun k ↦ by
    induction k with
    | zero => exact Function.surjective_id
    | succ k ih => exact hsurj.comp ih
  obtain ⟨y, hy⟩ := hit_surj m x
  have hym : y ∈ I (m + 1) := by
    change iterAlgHom g (m + 1) y = 0; rw [iterAlgHom, AlgHom.comp_apply, hy, hx]
  rw [← hm (m + 1) (Nat.le_succ m)] at hym; exact hy.symm.trans hym

/-- Algebraic independence of the first `n` power sums `p_1, ..., p_n` over `ℝ` in `M ≥ n`
variables. -/
theorem aeval_psum_injective_of_le {n M : ℕ} (hnM : n ≤ M) :
    Function.Injective
      (MvPolynomial.aeval (R := ℝ) (fun i : Fin n ↦ MvPolynomial.psum (Fin M) ℝ (i.1 + 1))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · have heq : (MvPolynomial.aeval (R := ℝ)
        (fun i : Fin 0 ↦ MvPolynomial.psum (Fin M) ℝ (i.1 + 1))) =
        (Algebra.ofId ℝ (MvPolynomial (Fin M) ℝ)).comp
          (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)).toAlgHom :=
      MvPolynomial.algHom_ext fun i ↦ Fin.elim0 i
    rw [heq]; exact (MvPolynomial.C_injective (Fin M) ℝ).comp
      (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)).injective
  · let φ_n : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
      MvPolynomial.aeval (R := ℝ) (fun i : Fin n ↦ MvPolynomial.psum (Fin n) ℝ (i.1 + 1))
    let π : MvPolynomial (Fin M) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
      MvPolynomial.aeval (R := ℝ) fun k : Fin M ↦ if hk : k.1 < n then X ⟨k.1, hk⟩ else 0
    have hcomp : π.comp (MvPolynomial.aeval (R := ℝ)
        (fun i : Fin n ↦ MvPolynomial.psum (Fin M) ℝ (i.1 + 1))) = φ_n := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      simp only [AlgHom.comp_apply, aeval_X, φ_n, π, MvPolynomial.psum, map_sum, map_pow]
      rw [← Finset.sum_subset (Finset.filter_subset (fun x : Fin M ↦ x.1 < n) Finset.univ)
        fun x _ hx ↦ by
          have hnx : ¬ x.1 < n := by simpa using hx
          simp [hnx, zero_pow (Nat.succ_ne_zero i.1)]]
      refine Finset.sum_nbij' (fun x ↦ if hx : x.1 < n then ⟨x.1, hx⟩ else ⟨0, hn0⟩)
        (fun j ↦ Fin.castLE hnM j) (fun _ _ ↦ Finset.mem_univ _)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
        (fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2])
        (fun j _ ↦ by simp [j.isLt]) (fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2])
    suffices hφ : Function.Injective φ_n from
      Function.Injective.of_comp (f := π) (by simpa [← AlgHom.coe_comp, hcomp] using hφ)
    let φ_symm : MvPolynomial (Fin n) ℝ →ₐ[ℝ] symmetricSubalgebra (Fin n) ℝ :=
      MvPolynomial.aeval (R := ℝ) fun i : Fin n ↦
        ⟨MvPolynomial.psum (Fin n) ℝ (i.1 + 1), psum_isSymmetric (Fin n) ℝ (i.1 + 1)⟩
    have hsurj : Function.Surjective φ_symm := by
      have hset : MvPolynomial.psum (Fin n) ℝ '' Set.Icc 1 n =
          Set.range (fun i : Fin n ↦ MvPolynomial.psum (Fin n) ℝ (i.1 + 1)) := by
        ext y; simp only [Set.mem_image, Set.mem_Icc, Set.mem_range]
        exact ⟨fun ⟨k, ⟨h1, h2⟩, hk⟩ ↦
            ⟨⟨k - 1, by omega⟩, by simpa [Nat.sub_add_cancel h1] using hk⟩,
          fun ⟨i, hi⟩ ↦ ⟨i.1 + 1, ⟨Nat.succ_pos _, i.isLt⟩, hi⟩⟩
      intro ⟨p, hp⟩
      have hp_adj : p ∈ Algebra.adjoin ℝ
          (Set.range (fun i : Fin n ↦ MvPolynomial.psum (Fin n) ℝ (i.1 + 1))) := by
        rw [← hset, TauCeti.adjoin_psum_Icc_eq_symmetricSubalgebra (Fin n) ℝ (by simp)]; exact hp
      have hmap : Algebra.adjoin ℝ
          (Set.range (fun i : Fin n ↦ MvPolynomial.psum (Fin n) ℝ (i.1 + 1))) =
          Subalgebra.map (symmetricSubalgebra (Fin n) ℝ).val φ_symm.range := by
        rw [← Algebra.adjoin_range_eq_range_aeval, AlgHom.map_adjoin, ← Set.range_comp]; rfl
      rw [hmap, Subalgebra.mem_map] at hp_adj
      obtain ⟨q, ⟨r, rfl⟩, hqp⟩ := hp_adj; exact ⟨r, Subtype.ext hqp⟩
    let g : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
      (MvPolynomial.esymmAlgEquiv (Fin n) ℝ (Fintype.card_fin n)).symm.toAlgHom.comp φ_symm
    have hg_inj : Function.Injective g := injective_of_surjective_algEnd g
      ((MvPolynomial.esymmAlgEquiv (Fin n) ℝ (Fintype.card_fin n)).symm.surjective.comp hsurj)
    have hφ_symm_inj : Function.Injective φ_symm := Function.Injective.of_comp
      (f := (MvPolynomial.esymmAlgEquiv (Fin n) ℝ (Fintype.card_fin n)).symm) hg_inj
    have hval : (symmetricSubalgebra (Fin n) ℝ).val.comp φ_symm = φ_n :=
      MvPolynomial.algHom_ext fun i ↦ by simp [φ_symm, φ_n]
    rw [← hval]; exact Subtype.val_injective.comp hφ_symm_inj

/-- Uniqueness of the transition polynomial `transitionPolyOfNatPart nu` when tested in any
alphabet of size `M ≥ n`. -/
theorem transitionPolyOfNatPart_unique {n M : ℕ} (hnM : n ≤ M) (nu : n.Partition)
    {P : MvPolynomial (Fin n) ℝ}
    (hP : MvPolynomial.aeval (fun i : Fin n ↦ MvPolynomial.psum (Fin M) ℝ (i.1 + 1)) P =
      MvPolynomial.msymm (Fin M) ℝ nu) :
    P = transitionPolyOfNatPart nu :=
  aeval_psum_injective_of_le hnM (hP.trans (aeval_psum_transitionPolyOfNatPart nu M).symm)

/-- Uniqueness of `transitionPoly b` in any alphabet of size `M ≥ |b|`. -/
theorem transitionPoly_unique {N M : ℕ} {b : OrdPartition N} (hbM : b.weight ≤ M)
    {P : MvPolynomial (Fin b.weight) ℝ}
    (hP : MvPolynomial.aeval (fun i : Fin b.weight ↦ MvPolynomial.psum (Fin M) ℝ (i.1 + 1)) P =
      MvPolynomial.msymm (Fin M) ℝ (b.toNatPartition rfl)) :
    P = transitionPoly b :=
  transitionPolyOfNatPart_unique hbM (b.toNatPartition rfl) hP

/-- Uniqueness of `transitionPoly b` without restricting `N ≥ |b|` when the power-sum identity
holds uniformly across all alphabet sizes `M : ℕ` (in the ring of symmetric functions). -/
theorem transitionPoly_unique_of_forall {N : ℕ} {b : OrdPartition N}
    {P : MvPolynomial (Fin b.weight) ℝ}
    (hP : ∀ M : ℕ,
      MvPolynomial.aeval (fun i : Fin b.weight ↦ MvPolynomial.psum (Fin M) ℝ (i.1 + 1)) P =
        MvPolynomial.msymm (Fin M) ℝ (b.toNatPartition rfl)) :
    P = transitionPoly b :=
  transitionPoly_unique (le_refl b.weight) (hP b.weight)

/-- Prepending `m` leading zeros to `b` preserves its total weight `|b|`. -/
theorem weight_bConcat_zero (m : ℕ) {N : ℕ} (b : OrdPartition N) :
    (bConcat (0 : OrdPartition m) b).weight = b.weight := by
  simp only [OrdPartition.weight_def, Fin.sum_univ_add]
  have h1 : ∑ a : Fin m, bConcat (0 : OrdPartition m) b (Fin.castAdd N a) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by rw [bConcat_apply_lt _ _ a.isLt]; rfl
  have hlast : (0 : OrdPartition m).lastVal = 0 := by cases m <;> simp
  have h2 : ∑ a : Fin N, bConcat (0 : OrdPartition m) b (Fin.natAdd m a) = ∑ a : Fin N, b a :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [bConcat_apply_ge _ _ (Nat.le_add_right m a.1), hlast, zero_add]
      exact congrArg b (Fin.ext (by simp))
  rw [h1, zero_add, h2]

private lemma toNatPartition_bConcat_zero_parts (m : ℕ) {N : ℕ} (b : OrdPartition N) :
    ((bConcat (0 : OrdPartition m) b).toNatPartition rfl).parts =
      (b.toNatPartition rfl).parts := by
  classical
  refine Multiset.ext.mpr fun k ↦ ?_
  rw [toNatPartition_parts_eq, toNatPartition_parts_eq]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp only [Multiset.count_filter, ite_eq_left_iff.mpr fun h ↦ absurd hk h,
      Multiset.count_map, ← Finset.filter_val, Finset.card_val, ← Fintype.card_subtype]
    have hlast : (0 : OrdPartition m).lastVal = 0 := by cases m <;> simp
    refine Fintype.card_congr
      { toFun := fun ⟨i, hi⟩ ↦
          have hge : m ≤ i.1 := by
            by_contra hlt
            have hz : (bConcat (0 : OrdPartition m) b) i = 0 := by
              rw [bConcat_apply_lt _ _ (not_le.mp hlt)]; rfl
            exact hk (hi.trans hz)
          ⟨⟨i.1 - m, by omega⟩, by
            have h := hi; rw [bConcat_apply_ge _ _ hge, hlast, zero_add] at h
            exact h⟩
        invFun := fun ⟨a, ha⟩ ↦ ⟨Fin.natAdd m a, by
          rw [bConcat_apply_ge _ _ (Nat.le_add_right m a.1), hlast, zero_add]
          exact ha.trans (congrArg b (Fin.ext (by simp)).symm)⟩
        left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext (by
          have hge : m ≤ i.1 := by
            by_contra hlt
            have hz : (bConcat (0 : OrdPartition m) b) i = 0 := by
              rw [bConcat_apply_lt _ _ (not_le.mp hlt)]; rfl
            exact hk (hi.trans hz)
          dsimp; omega))
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Fin.ext (by simp)) }

private lemma msymm_eq_of_parts_eq {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R]
    {n₁ n₂ : ℕ} (hn : n₁ = n₂) (nu₁ : n₁.Partition) (nu₂ : n₂.Partition)
    (hparts : nu₁.parts = nu₂.parts) :
    MvPolynomial.msymm σ R nu₁ = MvPolynomial.msymm σ R nu₂ := by
  subst hn; congr 1; exact Nat.Partition.ext hparts

/-- Padding invariance: prepending leading zeros to `b` leaves the transition polynomial
`Pol_b` unchanged. -/
theorem transitionPoly_bConcat_zero (m : ℕ) {N : ℕ} (b : OrdPartition N) :
    MvPolynomial.rename (Fin.cast (weight_bConcat_zero m b))
      (transitionPoly (bConcat (0 : OrdPartition m) b)) = transitionPoly b := by
  refine transitionPoly_unique (le_refl b.weight) ?_
  rw [MvPolynomial.aeval_rename]
  have harg : (fun i : Fin b.weight ↦ MvPolynomial.psum (Fin b.weight) ℝ (i.1 + 1)) ∘
      Fin.cast (weight_bConcat_zero m b) =
      fun i ↦ MvPolynomial.psum (Fin b.weight) ℝ (i.1 + 1) := rfl
  rw [harg, aeval_psum_transitionPoly]
  exact msymm_eq_of_parts_eq (weight_bConcat_zero m b) _ _ (toNatPartition_bConcat_zero_parts m b)

/-- Explicit counterexample showing non-uniqueness of `Pol_b` when `N < |b|`:
for `N = 1` and `b = (2)` (`|b| = 2 > 1`), both `x₁²` and `x₂` evaluate to `m_b(z₁) = z₁²`. -/
theorem thm_root_states_transitionPoly_nonunique_of_lt :
    ∃ (b : OrdPartition 1) (P₁ P₂ : MvPolynomial (Fin b.weight) ℝ),
      1 < b.weight ∧ P₁ ≠ P₂ ∧
      MvPolynomial.aeval (fun i : Fin b.weight ↦ MvPolynomial.psum (Fin 1) ℝ (i.1 + 1)) P₁ =
        monomialSymm 1 ℝ b ∧
      MvPolynomial.aeval (fun i : Fin b.weight ↦ MvPolynomial.psum (Fin 1) ℝ (i.1 + 1)) P₂ =
        monomialSymm 1 ℝ b := by
  let b : OrdPartition 1 := ⟨fun _ ↦ 2, monotone_const⟩
  have hwt : b.weight = 2 := by simp [OrdPartition.weight_def, b]
  let P₁ : MvPolynomial (Fin b.weight) ℝ := (X (Fin.cast hwt.symm 0)) ^ 2
  let P₂ : MvPolynomial (Fin b.weight) ℝ := X (Fin.cast hwt.symm 1)
  have hm : monomialSymm 1 ℝ b = (X 0 : MvPolynomial (Fin 1) ℝ) ^ 2 := by
    have h := occFact_smul_monomialSymm 1 ℝ b
    have hocc : b.occFact = 1 := by
      rw [b.occFact_eq_prod_of_le (M := 2) fun _ ↦ le_rfl, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_one]
      have ho0 : b.occ 0 = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun _ _ ↦ by simp [b])
      have ho1 : b.occ 1 = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun _ _ ↦ by simp [b])
      have ho2 : b.occ 2 = 1 := by rw [ordPartition_occ_eq]; simp [b]
      simp [ho0, ho1, ho2]
    simp only [hocc, Nat.cast_one, one_smul, Fintype.sum_unique] at h; simpa [b] using h
  refine ⟨b, P₁, P₂, by omega, ?_, ?_, ?_⟩
  · intro heq
    have hc := congrArg (fun p ↦ p.coeff (Finsupp.single (Fin.cast hwt.symm 0) 2)) heq
    have hne_s : Finsupp.single (Fin.cast hwt.symm 1) 1 ≠
        Finsupp.single (Fin.cast hwt.symm 0) 2 := by
      intro h; have h0 := DFunLike.congr_fun h (Fin.cast hwt.symm 0); simp at h0
    simp [P₁, P₂, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X, hne_s] at hc
  · simp [P₁, hm, MvPolynomial.psum]
  · simp [P₂, hm, MvPolynomial.psum]

end TransitionPolynomial

end

end Papers.arxiv_2601_12165
