module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Jain, Y. M. Borse, R. Barabde, "On
   main eigenvalues of zero-divisor graphs of reduced rings", arXiv:2604.26603,
   https://arxiv.org/abs/2604.26603v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26603.SupportBlowUp

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg

/-!
# Characteristic Polynomials of the Subset Quotient and $-Q[m, n]$

This module establishes the characteristic polynomial decompositions of the support-subset
quotient matrix $M[\alpha, n]$ and the Pascal-type quotient matrices $-Q[\alpha, n]$ and
$Q[\alpha, n]$ directly under standard Lean axioms.

## Main declarations

- `charpoly_subsetQuotientReal`: exact characteristic polynomial factorization
  $\chi_M(X) = \chi_P(X) \prod_{i=1}^{n-1} (X - \phi^i \xi^{n-i})^{\binom{n}{i}-1}$.
- `charpoly_neg_quotientQReal` and `charpoly_quotientQReal`: exact spectral factorizations
  $\chi_{-Q}(X) = \prod_{i=1}^{n-1} (X - \phi^i \xi^{n-i})$ and
  $\chi_Q(X) = \prod_{i=1}^{n-1} (X + \phi^i \xi^{n-i})$ showing all eigenvalues of $Q[\alpha, n]$
  and $-Q[\alpha, n]$ are simple and nonzero.
- `isRoot_charpoly_neg_quotientQ_iff`: root characterization for $-Q[m, n]$.

## Source correspondence

Supports the spectral decomposition and Theorem `\label{spectS}` in Section 1 (L139–145) together
with the cited quotient spectral properties in Sections 4–5 (L378, L731) of
`V2_Arxiv_Main_eigenvalues_of_ZDG_RR.tex` (`arXiv:2604.26603v2`).

## Formalization Notes

None in this quotient-spectral module.

All results in this module are proved under standard Lean axioms.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2604_26603

/-! ### 1. Characteristic Polynomial of $M[\alpha, n]$ -/

section SubsetQuotientCharpoly

/-- Cardinality-bin index `n - 1 - |S| ∈ Fin (n - 1)` of a nonempty proper support subset
`S : supportSet n`. -/
def supportCardBin {n : ℕ} (S : supportSet n) : Fin (n - 1) :=
  ⟨n - 1 - S.1.card, by
    have hpos : 1 ≤ S.1.card := Finset.card_pos.mpr S.2.1
    have hlt : S.1.card < n := by
      have hss : S.1 ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr S.2.2
      simpa using Finset.card_lt_card hss
    omega⟩

@[simp] theorem supportCardBin_val {n : ℕ} (S : supportSet n) :
    (supportCardBin S).1 = n - 1 - S.1.card := rfl

private lemma card_eq_sub_supportCardBin {n : ℕ} (S : supportSet n) :
    S.1.card = n - ((supportCardBin S).1 + 1) := by
  have hpos : 1 ≤ S.1.card := Finset.card_pos.mpr S.2.1
  have hlt : S.1.card < n := by
    have hss : S.1 ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr S.2.2
    simpa using Finset.card_lt_card hss
  rw [supportCardBin_val]
  omega

/-- For $n \ge 2$, every cardinality bin `Fin (n - 1)` is realized by some nonempty proper support
subset. -/
theorem surjective_supportSet_card {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    ∃ S : supportSet n, n - 1 - S.1.card = i.1 := by
  have hi : i.1 < n - 1 := i.isLt
  have hle : n - (i.1 + 1) ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨U, hU⟩ := Finset.powersetCard_nonempty.mpr hle
  obtain ⟨_, hUc⟩ := Finset.mem_powersetCard.mp hU
  have hne : U.Nonempty := Finset.card_pos.mp (by omega)
  have hnu : U ≠ Finset.univ := fun h ↦ by
    have := congrArg Finset.card h
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  refine ⟨⟨U, hne, hnu⟩, ?_⟩
  rw [hUc]
  omega

/-- For $n \ge 2$, the cardinality-bin map `supportCardBin` is surjective onto `Fin (n - 1)`. -/
theorem surjective_supportCardBin {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (supportCardBin (n := n)) := fun i ↦ by
  obtain ⟨S, hS⟩ := surjective_supportSet_card hn i
  exact ⟨S, Fin.ext hS⟩

private def constCardSubmodule (n : ℕ) : Submodule ℝ (supportSet n → ℝ) where
  carrier := {x | ∀ S T : supportSet n, supportCardBin S = supportCardBin T → x S = x T}
  add_mem' hx hy S T h := by simp [hx S T h, hy S T h]
  zero_mem' _ _ _ := rfl
  smul_mem' r x hx S T h := by simp [hx S T h]

private def zeroSumCardSubmodule (n : ℕ) : Submodule ℝ (supportSet n → ℝ) where
  carrier :=
    {x | ∀ i : Fin (n - 1), ∑ S ∈ Finset.univ.filter (fun S ↦ supportCardBin S = i), x S = 0}
  add_mem' hx hy i := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, hx i, hy i, add_zero]
  zero_mem' _ := by simp
  smul_mem' r x hx i := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx i, mul_zero]

private lemma card_fiber_supportCardBin_pos {n : ℕ} (i : Fin (n - 1)) :
    0 < (Finset.univ.filter fun S : supportSet n ↦ supportCardBin S = i).card := by
  have hi : i.1 < n - 1 := i.isLt
  obtain ⟨S, hS⟩ := surjective_supportCardBin (by omega : 2 ≤ n) i
  exact Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩

private lemma isCompl_constCard_zeroSumCard (n : ℕ) :
    IsCompl (constCardSubmodule n) (zeroSumCardSubmodule n) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxC hxZ
    ext S
    let i := supportCardBin S
    have hsum : ∑ T ∈ Finset.univ.filter (fun T : supportSet n ↦ supportCardBin T = i), x T =
        ((Finset.univ.filter fun T : supportSet n ↦ supportCardBin T = i).card : ℝ) * x S := by
      have hcongr :
          ∑ T ∈ Finset.univ.filter (fun T : supportSet n ↦ supportCardBin T = i), x T =
            ∑ _T ∈ Finset.univ.filter (fun T : supportSet n ↦ supportCardBin T = i), x S :=
        Finset.sum_congr rfl fun T hT ↦ hxC T S (Finset.mem_filter.mp hT).2
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have h0 :
        ((Finset.univ.filter fun T : supportSet n ↦ supportCardBin T = i).card : ℝ) * x S = 0 := by
      rw [← hsum]
      exact hxZ i
    have hc_ne : ((Finset.univ.filter fun T : supportSet n ↦ supportCardBin T = i).card : ℝ) ≠ 0 :=
      by exact_mod_cast (card_fiber_supportCardBin_pos i).ne'
    exact (mul_eq_zero.mp h0).resolve_left hc_ne
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let avg : Fin (n - 1) → ℝ := fun i ↦
      (∑ T ∈ Finset.univ.filter (fun T : supportSet n ↦ supportCardBin T = i), x T) /
        ((Finset.univ.filter fun T : supportSet n ↦ supportCardBin T = i).card : ℝ)
    let y : supportSet n → ℝ := fun S ↦ avg (supportCardBin S)
    let z : supportSet n → ℝ := x - y
    have hy : y ∈ constCardSubmodule n := fun S T h ↦ by simp [y, h]
    have hz : z ∈ zeroSumCardSubmodule n := by
      intro i
      have hc_ne :
          ((Finset.univ.filter fun T : supportSet n ↦ supportCardBin T = i).card : ℝ) ≠ 0 := by
        exact_mod_cast (card_fiber_supportCardBin_pos i).ne'
      simp only [z, Pi.sub_apply, Finset.sum_sub_distrib]
      have hconst :
          ∑ T ∈ Finset.univ.filter (fun T : supportSet n ↦ supportCardBin T = i), y T =
            ∑ _T ∈ Finset.univ.filter (fun T : supportSet n ↦ supportCardBin T = i), avg i :=
        Finset.sum_congr rfl fun T hT ↦ by simp [y, (Finset.mem_filter.mp hT).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
      simp only [avg, mul_div_cancel₀ _ hc_ne, sub_self]
    have hxy : x = y + z := by simp [z]
    rw [hxy]
    exact Submodule.add_mem_sup hy hz

private lemma card_disjoint_supportCardBin_eq {n : ℕ} (S : supportSet n) (j : Fin (n - 1)) :
    (Finset.univ.filter fun T : supportSet n ↦ supportCardBin T = j ∧ Disjoint S.1 T.1).card =
      ((supportCardBin S).1 + 1).choose (n - (j.1 + 1)) := by
  have hj : j.1 < n - 1 := j.isLt
  have h1 : 1 ≤ n - (j.1 + 1) := by omega
  have hlt : n - (j.1 + 1) < n := by omega
  let A := Finset.univ.filter fun T : supportSet n ↦ supportCardBin T = j ∧ Disjoint S.1 T.1
  let B := S.1ᶜ.powersetCard (n - (j.1 + 1))
  have hbij : A.card = B.card := by
    refine Finset.card_bij (fun T _ ↦ T.1) (fun T hT ↦ ?_) (fun T₁ _ T₂ _ h ↦ Subtype.ext h)
      (fun U hU ↦ ?_)
    · obtain ⟨hTj, hdisj⟩ := (Finset.mem_filter.mp hT).2
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_compl_iff_disjoint_left.mpr hdisj, ?_⟩
      rw [card_eq_sub_supportCardBin T, hTj]
    · obtain ⟨hUsub, hUc⟩ := Finset.mem_powersetCard.mp hU
      have hne : U.Nonempty := Finset.card_pos.mp (by omega)
      have hnu : U ≠ Finset.univ := fun h ↦ by
        have := congrArg Finset.card h
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      let U' : supportSet n := ⟨U, hne, hnu⟩
      refine ⟨U', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
      · ext
        change n - 1 - U.card = j.1
        rw [hUc]
        omega
      · exact Finset.subset_compl_iff_disjoint_left.mp hUsub
  rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
    card_eq_sub_supportCardBin S]
  have hsub : n - (n - ((supportCardBin S).1 + 1)) = (supportCardBin S).1 + 1 := by
    have := (supportCardBin S).isLt
    omega
  rw [hsub]

/-- Equivariance of `subsetQuotientReal α n` with `quotientPReal α n` along the cardinality bin
projection `S ↦ n - 1 - |S|`. -/
theorem subsetQuotientReal_mulVec_card (α : ℝ) (n : ℕ) (y : Fin (n - 1) → ℝ)
    (S : supportSet n) :
    (subsetQuotientReal α n *ᵥ fun T ↦ y (supportCardBin T)) S =
      (quotientPReal α n *ᵥ y) (supportCardBin S) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin (n - 1))))
    (fun T _ ↦ Finset.mem_univ (supportCardBin T))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm :
      ∑ T ∈ Finset.univ.filter (fun T : supportSet n ↦ supportCardBin T = j),
          subsetQuotientReal α n S T * y (supportCardBin T) =
        ∑ T ∈ Finset.univ.filter (fun T : supportSet n ↦ supportCardBin T = j),
          (if Disjoint S.1 T.1 then (α - 1) ^ (n - (j.1 + 1)) else 0) * y j :=
    Finset.sum_congr rfl fun T hT ↦ by
      have hTj : supportCardBin T = j := (Finset.mem_filter.mp hT).2
      rw [subsetQuotientReal_apply, card_eq_sub_supportCardBin T, hTj]
  rw [hterm, ← Finset.sum_mul]
  have hfilt :
      ∑ T ∈ Finset.univ.filter (fun T : supportSet n ↦ supportCardBin T = j),
          (if Disjoint S.1 T.1 then (α - 1) ^ (n - (j.1 + 1)) else 0) =
        ∑ _T ∈ Finset.univ.filter
            (fun T : supportSet n ↦ supportCardBin T = j ∧ Disjoint S.1 T.1),
          (α - 1) ^ (n - (j.1 + 1)) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    split_ifs <;> simp_all
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, card_disjoint_supportCardBin_eq,
    quotientPReal_apply_eq_choose]

private noncomputable def constCardEquiv (n : ℕ) (hn : 2 ≤ n) :
    (Fin (n - 1) → ℝ) ≃ₗ[ℝ] constCardSubmodule n where
  toFun y := ⟨fun S ↦ y (supportCardBin S), fun _ _ h ↦ by simp [h]⟩
  invFun x i := x.1 (Classical.choose (surjective_supportCardBin hn i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv y := funext fun i ↦ by
    dsimp only
    rw [Classical.choose_spec (surjective_supportCardBin hn i)]
  right_inv x := Subtype.ext <| funext fun S ↦
    (x.2 S _ (Classical.choose_spec (surjective_supportCardBin hn (supportCardBin S))).symm).symm

private lemma constCard_invariant (α : ℝ) (n : ℕ) :
    ∀ x ∈ constCardSubmodule n,
      Matrix.toLin' (subsetQuotientReal α n) x ∈ constCardSubmodule n := by
  intro x hx S T hST
  have hn : 2 ≤ n := by have := (supportCardBin S).isLt; omega
  let y : Fin (n - 1) → ℝ := (constCardEquiv n hn).symm ⟨x, hx⟩
  have hxy : x = fun U ↦ y (supportCardBin U) :=
    (congrArg Subtype.val ((constCardEquiv n hn).apply_symm_apply ⟨x, hx⟩)).symm
  simp only [Matrix.toLin'_apply]
  rw [hxy, subsetQuotientReal_mulVec_card, subsetQuotientReal_mulVec_card, hST]

private lemma zeroSumCard_invariant (α : ℝ) (n : ℕ) :
    ∀ x ∈ zeroSumCardSubmodule n,
      Matrix.toLin' (subsetQuotientReal α n) x ∈ zeroSumCardSubmodule n := by
  intro x hx k
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  have hinner : ∀ T : supportSet n,
      (∑ S ∈ Finset.univ.filter (fun S : supportSet n ↦ supportCardBin S = k),
          subsetQuotientReal α n S T * x T) =
        (((supportCardBin T).1 + 1).choose (n - (k.1 + 1)) : ℝ) *
          (α - 1) ^ (n - ((supportCardBin T).1 + 1)) * x T := by
    intro T
    rw [← Finset.sum_mul]
    have hsum :
        ∑ S ∈ Finset.univ.filter (fun S : supportSet n ↦ supportCardBin S = k),
            subsetQuotientReal α n S T =
          (((supportCardBin T).1 + 1).choose (n - (k.1 + 1)) : ℝ) *
            (α - 1) ^ (n - ((supportCardBin T).1 + 1)) := by
      have hterm :
          ∑ S ∈ Finset.univ.filter (fun S : supportSet n ↦ supportCardBin S = k),
              subsetQuotientReal α n S T =
            ∑ _S ∈ Finset.univ.filter
                (fun S : supportSet n ↦ supportCardBin S = k ∧ Disjoint T.1 S.1),
              (α - 1) ^ T.1.card := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [subsetQuotientReal_apply]
        by_cases hdisj : Disjoint S.1 T.1
        · have hdisj' : Disjoint T.1 S.1 := hdisj.symm
          by_cases hk : supportCardBin S = k <;> simp [hdisj, hdisj', hk]
        · have hdisj' : ¬ Disjoint T.1 S.1 := fun h ↦ hdisj h.symm
          simp [hdisj, hdisj']
      rw [hterm, Finset.sum_const, nsmul_eq_mul, card_disjoint_supportCardBin_eq,
        card_eq_sub_supportCardBin T]
    rw [hsum]
  simp_rw [hinner]
  rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin (n - 1))))
    (fun T _ ↦ Finset.mem_univ (supportCardBin T))]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hconst :
      ∑ T ∈ Finset.univ.filter (fun T : supportSet n ↦ supportCardBin T = j),
          (((supportCardBin T).1 + 1).choose (n - (k.1 + 1)) : ℝ) *
            (α - 1) ^ (n - ((supportCardBin T).1 + 1)) * x T =
        (((j.1 + 1).choose (n - (k.1 + 1)) : ℝ) * (α - 1) ^ (n - (j.1 + 1))) *
          ∑ T ∈ Finset.univ.filter (fun T : supportSet n ↦ supportCardBin T = j), x T := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [(Finset.mem_filter.mp hT).2]
  rw [hconst, hx j, mul_zero]

/-- Two subsets of `Fin n` of equal cardinality are related by a coordinate permutation. -/
theorem exists_perm_mem_iff {n : ℕ} {A B : Finset (Fin n)} (hcard : A.card = B.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ r : Fin n, σ r ∈ B ↔ r ∈ A := by
  let e1 : ↥(A : Set (Fin n)) ≃ ↥(B : Set (Fin n)) :=
    Fintype.equivOfCardEq (by simp [hcard])
  have hc2 : Fintype.card ↥((A : Set (Fin n))ᶜ) = Fintype.card ↥((B : Set (Fin n))ᶜ) := by
    rw [Fintype.card_compl_set, Fintype.card_compl_set]
    simp [hcard]
  let e2 : ↥((A : Set (Fin n))ᶜ) ≃ ↥((B : Set (Fin n))ᶜ) := Fintype.equivOfCardEq hc2
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.Set.sumCompl (A : Set (Fin n))).symm.trans
      ((Equiv.sumCongr e1 e2).trans (Equiv.Set.sumCompl (B : Set (Fin n))))
  refine ⟨σ, fun r ↦ ?_⟩
  by_cases hr : r ∈ (A : Set (Fin n))
  · have hsig : σ r = (e1 ⟨r, hr⟩).1 := by
      change (Equiv.Set.sumCompl (B : Set (Fin n)))
        (Equiv.sumCongr e1 e2 ((Equiv.Set.sumCompl (A : Set (Fin n))).symm r)) = _
      rw [Equiv.Set.sumCompl_symm_apply_of_mem hr, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.Set.sumCompl_apply_inl]
    rw [hsig]
    exact ⟨fun _ ↦ Finset.mem_coe.mp hr, fun _ ↦ Finset.mem_coe.mp (e1 ⟨r, hr⟩).2⟩
  · have hsig : σ r = (e2 ⟨r, hr⟩).1 := by
      change (Equiv.Set.sumCompl (B : Set (Fin n)))
        (Equiv.sumCongr e1 e2 ((Equiv.Set.sumCompl (A : Set (Fin n))).symm r)) = _
      rw [Equiv.Set.sumCompl_symm_apply_of_notMem hr, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.Set.sumCompl_apply_inr]
    rw [hsig]
    have hnotB : (e2 ⟨r, hr⟩).1 ∉ B := Finset.mem_coe.not.mp (e2 ⟨r, hr⟩).2
    have hnotA : r ∉ A := Finset.mem_coe.not.mp hr
    exact ⟨fun h ↦ absurd h hnotB, fun h ↦ absurd h hnotA⟩

private lemma eigenProdVec_map_perm (α : ℝ) {n : ℕ} {A A₀ : Finset (Fin n)}
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ r : Fin n, σ r ∈ A ↔ r ∈ A₀) (S : Finset (Fin n)) :
    eigenProdVec α A (S.image σ) = eigenProdVec α A₀ S := by
  simp only [eigenProdVec_def, prodVec_apply]
  let φ : Fin n → ℝ := fun x ↦
    (if x ∈ A then uPlus α else uMinus α) (if x ∈ S.image σ then 1 else 0)
  have hcomp : (∏ r : Fin n, φ (σ r)) = ∏ x : Fin n, φ x :=
    Fintype.prod_equiv σ (fun r ↦ φ (σ r)) φ (fun _ ↦ rfl)
  rw [← hcomp]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  dsimp only [φ]
  have hmemA : σ r ∈ A ↔ r ∈ A₀ := hσ r
  have hmemS : σ r ∈ S.image σ ↔ r ∈ S := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨s, hs, hss⟩ ↦ σ.injective hss ▸ hs, fun hr ↦ ⟨r, hr, rfl⟩⟩
  simp only [hmemA, hmemS]

/-- Restricting a vector `v : Finset (Fin n) → ℝ` with `v ∅ = 0` to `supportSet n` intertwines
`subsetQuotientReal` with `fullSubsetOp` on nonempty proper subsets. -/
theorem subsetQuotientReal_mulVec_res (α : ℝ) (n : ℕ) (v : Finset (Fin n) → ℝ)
    (hv0 : v ∅ = 0) (S : supportSet n) :
    (subsetQuotientReal α n *ᵥ fun T : supportSet n ↦ v T.1) S =
      (fullSubsetOp α n *ᵥ v) S.1 := by
  simp only [Matrix.mulVec, dotProduct, fullSubsetOp_apply, subsetQuotientReal_apply]
  let inc : supportSet n → Finset (Fin n) := Subtype.val
  have hinc_inj : Function.Injective inc := Subtype.val_injective
  have hsub :
      ∑ T ∈ Finset.univ.image inc,
          (if Disjoint S.1 T then (α - 1) ^ T.card else 0) * v T =
        ∑ T : supportSet n,
          (if Disjoint S.1 T.1 then (α - 1) ^ T.1.card else 0) * v T.1 :=
    Finset.sum_image fun _ _ _ _ h ↦ hinc_inj h
  rw [← hsub]
  refine Finset.sum_subset (Finset.subset_univ (Finset.univ.image inc)) fun T _ hT ↦ ?_
  by_cases hTe : T = ∅
  · subst hTe
    simp [hv0]
  · by_cases hTu : T = Finset.univ
    · subst hTu
      have hnd : ¬ Disjoint S.1 Finset.univ := by
        obtain ⟨x, hx⟩ := S.2.1
        exact fun hd ↦ Finset.disjoint_left.mp hd hx (Finset.mem_univ x)
      simp [hnd]
    · exfalso
      apply hT
      rw [Finset.mem_image]
      exact ⟨⟨T, Finset.nonempty_iff_ne_empty.mpr hTe, hTu⟩, Finset.mem_univ _, rfl⟩

/-- Characteristic polynomial factorization of the support-subset quotient $M[\alpha, n]$ for
$\alpha > 1$ and $n \ge 2$:
$$\chi_{M[\alpha, n]}(X) = \chi_{P[\alpha, n]}(X)
  \prod_{i=1}^{n-1} (X - \phi^i \xi^{n-i})^{\binom{n}{i}-1}.$$ -/
theorem charpoly_subsetQuotientReal {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n) :
    (subsetQuotientReal α n).charpoly =
      (quotientPReal α n).charpoly *
        ∏ i ∈ Finset.Icc 1 (n - 1),
          (Polynomial.X - Polynomial.C (genGoldenPow α n i)) ^ (n.choose i - 1) := by
  let T : Module.End ℝ (supportSet n → ℝ) := Matrix.toLin' (subsetQuotientReal α n)
  let hC := constCard_invariant α n
  let hZ := zeroSumCard_invariant α n
  have hfact : T.charpoly = (T.restrict hC).charpoly * (T.restrict hZ).charpoly :=
    LinearMap.charpoly_eq_mul_of_isCompl_invariant T (isCompl_constCard_zeroSumCard n) hC hZ
  have hTchar : T.charpoly = (subsetQuotientReal α n).charpoly := Matrix.charpoly_toLin' _
  have hCchar : (T.restrict hC).charpoly = (quotientPReal α n).charpoly := by
    let P_lin : Module.End ℝ (Fin (n - 1) → ℝ) := Matrix.toLin' (quotientPReal α n)
    have hconj : (constCardEquiv n hn).conj P_lin = T.restrict hC := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      let y : Fin (n - 1) → ℝ := (constCardEquiv n hn).symm x
      have hx : x.1 = fun S ↦ y (supportCardBin S) :=
        (congrArg Subtype.val ((constCardEquiv n hn).apply_symm_apply x)).symm
      ext S
      change ((constCardEquiv n hn) (P_lin y)).1 S = (T x.1) S
      change (quotientPReal α n *ᵥ y) (supportCardBin S) = (subsetQuotientReal α n *ᵥ x.1) S
      rw [hx, subsetQuotientReal_mulVec_card]
    rw [← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_toLin']
  have hZdvd :
      ∀ i ∈ Finset.Icc 1 (n - 1),
        (Polynomial.X - Polynomial.C (genGoldenPow α n i)) ^ (n.choose i - 1) ∣
          (T.restrict hZ).charpoly := by
    intro i hi
    have hi_le : i ≤ n - 1 := (Finset.mem_Icc.mp hi).2
    let A₀ : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ r.1 < i
    have hA₀_card : A₀.card = i := by
      have hbij : A₀.card = (Finset.range i).card :=
        Finset.card_bij (fun r _ ↦ r.1)
          (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    let Idx := {A : Finset (Fin n) // A.card = i ∧ A ≠ A₀}
    let diffVec : Idx → (supportSet n → ℝ) :=
      fun A S ↦ eigenProdVec α A.1 S.1 - eigenProdVec α A₀ S.1
    have hmemZ : ∀ A : Idx, diffVec A ∈ zeroSumCardSubmodule n := fun A k ↦ by
      have hcardA : A₀.card = A.1.card := hA₀_card.trans A.2.1.symm
      obtain ⟨σ, hσ⟩ := exists_perm_mem_iff hcardA
      simp only [diffVec, Finset.sum_sub_distrib, sub_eq_zero]
      symm
      refine Finset.sum_bij (fun S _ ↦ ⟨S.1.image σ, ?_, ?_⟩) (fun S hS ↦ ?_)
        (fun S₁ _ S₂ _ h ↦ ?_) (fun S hS ↦ ?_) (fun S _ ↦ ?_)
      · exact S.2.1.image σ
      · intro hu
        apply S.2.2
        have hc := congrArg Finset.card hu
        rw [Finset.card_image_of_injective _ σ.injective, Finset.card_univ] at hc
        exact Finset.eq_univ_of_card _ hc
      · have hSk : supportCardBin S = k := (Finset.mem_filter.mp hS).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        ext
        change n - 1 - (S.1.image σ).card = k.1
        rw [Finset.card_image_of_injective _ σ.injective]
        exact congrArg Fin.val hSk
      · exact Subtype.ext (Finset.image_injective σ.injective (congrArg Subtype.val h))
      · have hSk : supportCardBin S = k := (Finset.mem_filter.mp hS).2
        have hnu' : S.1.image σ.symm ≠ Finset.univ := fun hu ↦ by
          apply S.2.2
          have hc := congrArg Finset.card hu
          rw [Finset.card_image_of_injective _ σ.symm.injective, Finset.card_univ] at hc
          exact Finset.eq_univ_of_card _ hc
        let S' : supportSet n := ⟨S.1.image σ.symm, S.2.1.image σ.symm, hnu'⟩
        refine ⟨S', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · ext
          change n - 1 - (S.1.image σ.symm).card = k.1
          rw [Finset.card_image_of_injective _ σ.symm.injective]
          exact congrArg Fin.val hSk
        · apply Subtype.ext
          ext r
          simp [S', Finset.mem_image]
      · exact (eigenProdVec_map_perm α σ hσ S.1).symm
    let vZ : Idx → zeroSumCardSubmodule n := fun A ↦ ⟨diffVec A, hmemZ A⟩
    have hvZ_indep : LinearIndependent ℝ vZ := by
      rw [Fintype.linearIndependent_iff]
      intro c hsum A
      let w : Finset (Fin n) → ℝ :=
        ∑ B : Idx, c B • (eigenProdVec α B.1 - eigenProdVec α A₀)
      have hw_supp : ∀ S : supportSet n, w S.1 = 0 := fun S ↦ by
        have hval := congrFun (congrArg Subtype.val hsum) S
        simpa [w, vZ, diffVec] using hval
      have hw_empty : w ∅ = 0 := by simp [w]
      have hw_univ : w Finset.univ = 0 := by
        simp only [w, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          eigenProdVec_univ]
        refine Finset.sum_eq_zero fun B _ ↦ ?_
        rw [B.2.1, hA₀_card, sub_self, mul_zero]
      have hw0 : w = 0 := funext fun S ↦ by
        by_cases hSe : S = ∅
        · exact hSe ▸ hw_empty
        · by_cases hSu : S = Finset.univ
          · exact hSu ▸ hw_univ
          · exact hw_supp ⟨S, Finset.nonempty_iff_ne_empty.mpr hSe, hSu⟩
      let d : Finset (Fin n) → ℝ := fun B ↦
        if h : B.card = i ∧ B ≠ A₀ then c ⟨B, h⟩
        else if B = A₀ then -(∑ B' : Idx, c B') else 0
      have hd_pos : ∀ B : Idx, d B.1 = c B := fun B ↦ by
        dsimp only [d]
        exact dite_eq_left_of_eq_true (eq_true B.2)
      have hd_A₀ : d A₀ = -(∑ B' : Idx, c B') := by
        have hA₀_not : ¬ (A₀.card = i ∧ A₀ ≠ A₀) := fun h ↦ h.2 rfl
        dsimp only [d]
        rw [dite_eq_right_of_eq_false (eq_false hA₀_not)]
        exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      have hd_sum : ∑ B : Finset (Fin n), d B • eigenProdVec α B = 0 := by
        calc
          ∑ B : Finset (Fin n), d B • eigenProdVec α B
              = (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) ↦ B.card = i ∧ B ≠ A₀),
                    d B • eigenProdVec α B) + d A₀ • eigenProdVec α A₀ := by
                rw [← Finset.sum_erase_add _ _ (Finset.mem_univ A₀)]
                congr 1
                rw [← Finset.sum_filter_ne_zero]
                have hsub :
                    (Finset.univ.erase A₀).filter
                        (fun B : Finset (Fin n) ↦ d B • eigenProdVec α B ≠ 0) ⊆
                      Finset.univ.filter (fun B : Finset (Fin n) ↦ B.card = i ∧ B ≠ A₀) := by
                  intro B hB
                  obtain ⟨hBe, hBne⟩ := Finset.mem_filter.mp hB
                  have hBneA : B ≠ A₀ := (Finset.mem_erase.mp hBe).1
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  by_contra hnot
                  have hd0 : d B = 0 := by
                    dsimp only [d]
                    rw [dite_eq_right_of_eq_false (eq_false hnot),
                      ite_eq_right_iff.mpr fun h ↦ absurd h hBneA]
                  exact hBne (by simp [hd0])
                refine Finset.sum_subset hsub fun B hB hB' ↦ ?_
                have hB_mem : B.card = i ∧ B ≠ A₀ := (Finset.mem_filter.mp hB).2
                by_contra hne0
                apply hB'
                exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hB_mem.2, Finset.mem_univ _⟩,
                  hne0⟩
          _ = (∑ B : Idx, c B • eigenProdVec α B.1) -
                (∑ B' : Idx, c B') • eigenProdVec α A₀ := by
                rw [hd_A₀, neg_smul, ← sub_eq_add_neg]
                congr 1
                symm
                refine Finset.sum_bij (fun (B : Idx) _ ↦ B.1)
                  (fun B _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.2⟩)
                  (fun _ _ _ _ h ↦ Subtype.ext h)
                  (fun B hB ↦ ⟨⟨B, (Finset.mem_filter.mp hB).2⟩, Finset.mem_univ _, rfl⟩)
                  (fun B _ ↦ by rw [hd_pos B])
          _ = w := by simp only [w, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
          _ = 0 := hw0
      have hd_zero := Fintype.linearIndependent_iff.mp (linearIndependent_eigenProdVec hα n) d
        hd_sum A.1
      rwa [hd_pos A] at hd_zero
    let E_sub : Submodule ℝ (zeroSumCardSubmodule n) := Submodule.span ℝ (Set.range vZ)
    have hE_eig : ∀ x ∈ E_sub, T.restrict hZ x = genGoldenPow α n i • x := by
      intro x hx
      refine Submodule.span_induction (p := fun y _ ↦ T.restrict hZ y = genGoldenPow α n i • y)
        ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨A, rfl⟩
        apply Subtype.ext
        have heig : T (diffVec A) = genGoldenPow α n i • diffVec A := by
          ext S
          simp only [T, Matrix.toLin'_apply, diffVec, Pi.smul_apply, smul_eq_mul]
          have hsub : (fun T : supportSet n ↦
              eigenProdVec α A.1 T.1 - eigenProdVec α A₀ T.1) =
              fun T : supportSet n ↦ (eigenProdVec α A.1 - eigenProdVec α A₀) T.1 := rfl
          rw [hsub, subsetQuotientReal_mulVec_res α n _ (by simp)]
          have hlin : fullSubsetOp α n *ᵥ (eigenProdVec α A.1 - eigenProdVec α A₀) =
              fullSubsetOp α n *ᵥ eigenProdVec α A.1 - fullSubsetOp α n *ᵥ eigenProdVec α A₀ :=
            Matrix.mulVec_sub _ _ _
          rw [hlin, Pi.sub_apply, fullSubsetOp_mulVec_eigenProdVec hα,
            fullSubsetOp_mulVec_eigenProdVec hα, A.2.1, hA₀_card]
          simp [smul_eq_mul, mul_sub]
        exact heig
      · simp
      · intro x y _ _ hx' hy'
        rw [map_add, hx', hy', smul_add]
      · intro r x _ hx'
        rw [map_smul, hx', smul_comm]
    have hE_dvd := LinearMap.X_sub_C_pow_finrank_dvd_charpoly_of_forall_mem
      (T.restrict hZ) E_sub (genGoldenPow α n i) hE_eig
    have hrank_E : Module.finrank ℝ E_sub = n.choose i - 1 := by
      rw [finrank_span_eq_card hvZ_indep]
      have hcard_idx : Fintype.card Idx =
          (((Finset.univ : Finset (Fin n)).powersetCard i).erase A₀).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun A ↦ ⟨A.1, Finset.mem_erase.mpr
              ⟨A.2.2, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, A.2.1⟩⟩⟩
            invFun := fun A ↦ ⟨A.1, (Finset.mem_powersetCard.mp (Finset.mem_erase.mp A.2).2).2,
              (Finset.mem_erase.mp A.2).1⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [hcard_idx, Finset.card_erase_of_mem
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA₀_card⟩),
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rwa [hrank_E] at hE_dvd
  let f : ℕ → ℝ[X] := fun i ↦
    (Polynomial.X - Polynomial.C (genGoldenPow α n i)) ^ (n.choose i - 1)
  have hcop : (Finset.Icc 1 (n - 1) : Set ℕ).Pairwise (Function.onFun IsCoprime f) := by
    intro i hi j hj hij
    have hi_le : i ≤ n := Nat.le_trans (Finset.mem_Icc.mp hi).2 (Nat.sub_le n 1)
    have hj_le : j ≤ n := Nat.le_trans (Finset.mem_Icc.mp hj).2 (Nat.sub_le n 1)
    have hne : genGoldenPow α n i ≠ genGoldenPow α n j :=
      fun h ↦ hij (genGoldenPow_injOn hα n hi_le hj_le h)
    have hlin : IsCoprime (Polynomial.X - Polynomial.C (genGoldenPow α n i))
        (Polynomial.X - Polynomial.C (genGoldenPow α n j)) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
    exact hlin.pow
  have hprod_dvd : (∏ i ∈ Finset.Icc 1 (n - 1), f i) ∣ (T.restrict hZ).charpoly :=
    Finset.prod_dvd_of_coprime hcop hZdvd
  have hprod_monic : (∏ i ∈ Finset.Icc 1 (n - 1), f i).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C _).pow _
  have hZ_monic : (T.restrict hZ).charpoly.Monic := LinearMap.charpoly_monic _
  have hdeg_le : (T.restrict hZ).charpoly.natDegree ≤
      (∏ i ∈ Finset.Icc 1 (n - 1), f i).natDegree := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C _).pow _]
    have hdeg_f : ∀ i, (f i).natDegree = n.choose i - 1 := fun i ↦ by
      simp [f, Polynomial.natDegree_pow]
    simp_rw [hdeg_f]
    have hrank_add := Submodule.finrank_add_eq_of_isCompl (isCompl_constCard_zeroSumCard n)
    have hrank_V : Module.finrank ℝ (supportSet n → ℝ) = 2 ^ n - 2 := by
      rw [Module.finrank_pi, card_supportSet (by omega : 1 ≤ n)]
    have hrank_C : Module.finrank ℝ (constCardSubmodule n) = n - 1 := by
      rw [← (constCardEquiv n hn).finrank_eq, Module.finrank_pi, Fintype.card_fin]
    have hrank_Z : Module.finrank ℝ (zeroSumCardSubmodule n) = 2 ^ n - 2 - (n - 1) := by
      omega
    have hchar_deg : (T.restrict hZ).charpoly.natDegree =
        Module.finrank ℝ (zeroSumCardSubmodule n) :=
      LinearMap.charpoly_natDegree _
    have hchoose_sum :
        ∑ i ∈ Finset.Icc 1 (n - 1), (n.choose i - 1) = 2 ^ n - 2 - (n - 1) := by
      have hge1 : ∀ i ∈ Finset.Icc 1 (n - 1), 1 ≤ n.choose i := fun i hi ↦ by
        have hi' := Finset.mem_Icc.mp hi
        exact Nat.choose_pos (by omega)
      have hsum_add :
          (∑ i ∈ Finset.Icc 1 (n - 1), (n.choose i - 1)) + (n - 1) =
            ∑ i ∈ Finset.Icc 1 (n - 1), n.choose i := by
        have hones : n - 1 = ∑ _i ∈ Finset.Icc 1 (n - 1), 1 := by simp
        calc
          (∑ i ∈ Finset.Icc 1 (n - 1), (n.choose i - 1)) + (n - 1)
              = (∑ i ∈ Finset.Icc 1 (n - 1), (n.choose i - 1)) +
                  ∑ _i ∈ Finset.Icc 1 (n - 1), 1 :=
                congrArg ((∑ i ∈ Finset.Icc 1 (n - 1), (n.choose i - 1)) + ·) hones
          _ = ∑ i ∈ Finset.Icc 1 (n - 1), ((n.choose i - 1) + 1) := by
                rw [← Finset.sum_add_distrib]
          _ = ∑ i ∈ Finset.Icc 1 (n - 1), n.choose i :=
                Finset.sum_congr rfl fun i hi ↦ Nat.sub_add_cancel (hge1 i hi)
      have htot : (∑ i ∈ Finset.Icc 1 (n - 1), n.choose i) + 2 = 2 ^ n := by
        have hrange := Nat.sum_range_choose n
        rw [Finset.sum_range_succ, Nat.choose_self] at hrange
        have hIco : Finset.Icc 1 (n - 1) = Finset.Ico 1 n := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        have hsplit := Finset.sum_range_add_sum_Ico (fun k ↦ n.choose k) (by omega : 1 ≤ n)
        rw [Finset.sum_range_one, Nat.choose_zero_right] at hsplit
        rw [hIco]
        omega
      omega
    rw [hchar_deg, hrank_Z, hchoose_sum]
  have hZeq : (T.restrict hZ).charpoly = ∏ i ∈ Finset.Icc 1 (n - 1), f i :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le hprod_monic hZ_monic hprod_dvd hdeg_le
  rw [← hTchar, hfact, hCchar, hZeq]

end SubsetQuotientCharpoly

/-! ### 2. Characteristic Polynomial of $-Q[\alpha, n]$ and $Q[\alpha, n]$ -/

section QuotientQSpectrum

private lemma prod_fin_eq_sub_two_mul_last_two {n : ℕ} (hn : 2 ≤ n) (g : Fin n → ℝ) :
    (∏ r : Fin n, g r) =
      (∏ r : Fin (n - 2), g ⟨r.1, by omega⟩) * g ⟨n - 2, by omega⟩ * g ⟨n - 1, by omega⟩ := by
  let f : Fin (n - 2) ⊕ Bool → Fin n := fun
    | .inl r => ⟨r.1, by omega⟩
    | .inr false => ⟨n - 2, by omega⟩
    | .inr true => ⟨n - 1, by omega⟩
  have hf_inl : ∀ r : Fin (n - 2), f (.inl r) = ⟨r.1, by omega⟩ := fun _ ↦ rfl
  have hf_false : f (.inr false) = ⟨n - 2, by omega⟩ := rfl
  have hf_true : f (.inr true) = ⟨n - 1, by omega⟩ := rfl
  let e : Fin (n - 2) ⊕ Bool ≃ Fin n :=
    { toFun := f
      invFun := fun r ↦
        if h : r.1 < n - 2 then .inl ⟨r.1, h⟩
        else if r.1 = n - 2 then .inr false
        else .inr true
      left_inv := fun
        | .inl r => by
          rw [hf_inl]
          simp [r.isLt]
        | .inr false => by
          rw [hf_false]
          simp
        | .inr true => by
          rw [hf_true]
          have h1 : ¬ n - 1 < n - 2 := by omega
          have h2 : n - 1 ≠ n - 2 := by omega
          simp [h1, h2]
      right_inv := fun r ↦ by
        dsimp only
        split_ifs with h1 h2
        · rfl
        · rw [hf_false]
          exact Fin.ext h2.symm
        · rw [hf_true]
          apply Fin.ext
          change n - 1 = r.1
          have := r.isLt
          omega }
  rw [← Fintype.prod_equiv e (fun x ↦ g (e x)) g (fun _ ↦ rfl), Fintype.prod_sum_type,
    Fintype.prod_bool]
  change (∏ x : Fin (n - 2), g (f (.inl x))) * (g (f (.inr true)) * g (f (.inr false))) = _
  simp only [hf_inl, hf_false, hf_true]
  ring

private lemma choose_compl_card_eq {n k : ℕ} (T₀ : Finset (Fin n)) :
    (Finset.univ.filter fun S₀ : Finset (Fin n) ↦ S₀.card = k ∧ Disjoint S₀ T₀).card =
      (n - T₀.card).choose k := by
  let A := Finset.univ.filter fun S₀ : Finset (Fin n) ↦ S₀.card = k ∧ Disjoint S₀ T₀
  let B := T₀ᶜ.powersetCard k
  have hbij : A.card = B.card :=
    Finset.card_bij (fun S _ ↦ S)
      (fun S hS ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_compl_iff_disjoint_right.mpr (Finset.mem_filter.mp hS).2.2,
          (Finset.mem_filter.mp hS).2.1⟩)
      (fun _ _ _ _ h ↦ h)
      (fun S hS ↦ ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_powersetCard.mp hS).2,
        Finset.subset_compl_iff_disjoint_right.mp (Finset.mem_powersetCard.mp hS).1⟩, rfl⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]

/-- Exact characteristic polynomial of $-Q[\alpha, n]$ for $\alpha > 1$ and $n \ge 2$:
$$\chi_{-Q[\alpha, n]}(X) = \prod_{i=1}^{n-1} (X - \phi^i \xi^{n-i}).$$ -/
theorem charpoly_neg_quotientQReal {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n) :
    (-quotientQReal α n).charpoly =
      ∏ i ∈ Finset.Icc 1 (n - 1), (Polynomial.X - Polynomial.C (genGoldenPow α n i)) := by
  have hdvd :
      ∀ i ∈ Finset.Icc 1 (n - 1),
        Polynomial.X - Polynomial.C (genGoldenPow α n i) ∣ (-quotientQReal α n).charpoly := by
    intro i hi
    have hi_ge : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi_le : i ≤ n - 1 := (Finset.mem_Icc.mp hi).2
    let p0 : Fin n := ⟨n - 2, by omega⟩
    let p1 : Fin n := ⟨n - 1, by omega⟩
    have hp0_val : p0.1 = n - 2 := rfl
    have hp1_val : p1.1 = n - 1 := rfl
    have hp01 : p0 ≠ p1 := fun h ↦ by
      have hval := congrArg Fin.val h
      rw [hp0_val, hp1_val] at hval
      omega
    let liftFin : Fin (n - 2) → Fin n := fun r ↦ ⟨r.1, by omega⟩
    have hlift_val : ∀ r : Fin (n - 2), (liftFin r).1 = r.1 := fun _ ↦ rfl
    have hlift_inj : Function.Injective liftFin := fun r₁ r₂ h ↦ by
      have hval := congrArg Fin.val h
      rw [hlift_val, hlift_val] at hval
      exact Fin.ext hval
    have hlift_ne_p0 : ∀ r : Fin (n - 2), liftFin r ≠ p0 := fun r h ↦ by
      have hval := congrArg Fin.val h
      rw [hlift_val, hp0_val] at hval
      have := r.isLt
      omega
    have hlift_ne_p1 : ∀ r : Fin (n - 2), liftFin r ≠ p1 := fun r h ↦ by
      have hval := congrArg Fin.val h
      rw [hlift_val, hp1_val] at hval
      have := r.isLt
      omega
    have hp0_not_lift : ∀ S₀ : Finset (Fin (n - 2)), p0 ∉ S₀.image liftFin := fun S₀ h ↦ by
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
      exact hlift_ne_p0 r hr
    have hp1_not_lift : ∀ S₀ : Finset (Fin (n - 2)), p1 ∉ S₀.image liftFin := fun S₀ h ↦ by
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
      exact hlift_ne_p1 r hr
    let B : Finset (Fin (n - 2)) := Finset.univ.filter fun r : Fin (n - 2) ↦ r.1 < i - 1
    have hB_card : B.card = i - 1 := by
      have hbij : B.card = (Finset.range (i - 1)).card :=
        Finset.card_bij (fun r _ ↦ r.1)
          (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    let A₁ : Finset (Fin n) := insert p0 (B.image liftFin)
    let A₂ : Finset (Fin n) := insert p1 (B.image liftFin)
    have hA₁_card : A₁.card = i := by
      rw [Finset.card_insert_of_notMem (hp0_not_lift B),
        Finset.card_image_of_injective _ hlift_inj, hB_card]
      omega
    have hA₂_card : A₂.card = i := by
      rw [Finset.card_insert_of_notMem (hp1_not_lift B),
        Finset.card_image_of_injective _ hlift_inj, hB_card]
      omega
    let w : Finset (Fin n) → ℝ := eigenProdVec α A₁ - eigenProdVec α A₂
    have hw_eig : fullSubsetOp α n *ᵥ w = genGoldenPow α n i • w := by
      have hlin : fullSubsetOp α n *ᵥ w =
          fullSubsetOp α n *ᵥ eigenProdVec α A₁ - fullSubsetOp α n *ᵥ eigenProdVec α A₂ :=
        Matrix.mulVec_sub _ _ _
      rw [hlin, fullSubsetOp_mulVec_eigenProdVec hα, fullSubsetOp_mulVec_eigenProdVec hα,
        hA₁_card, hA₂_card, ← smul_sub]
    have hA₁_lift : ∀ r : Fin (n - 2), liftFin r ∈ A₁ ↔ r ∈ B := fun r ↦ by
      simp only [A₁, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro (hr | ⟨s, hs, hrs⟩)
        · exact absurd hr (hlift_ne_p0 r)
        · exact hlift_inj hrs ▸ hs
      · exact fun hr ↦ Or.inr ⟨r, hr, rfl⟩
    have hA₂_lift : ∀ r : Fin (n - 2), liftFin r ∈ A₂ ↔ r ∈ B := fun r ↦ by
      simp only [A₂, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro (hr | ⟨s, hs, hrs⟩)
        · exact absurd hr (hlift_ne_p1 r)
        · exact hlift_inj hrs ▸ hs
      · exact fun hr ↦ Or.inr ⟨r, hr, rfl⟩
    have hw_eval : ∀ S : Finset (Fin n),
        w S =
          (∏ r : Fin (n - 2),
              (if r ∈ B then uPlus α else uMinus α) (if liftFin r ∈ S then 1 else 0)) *
            ((if p0 ∈ S then (genGoldenRatio α)⁻¹ else 1) *
              (if p1 ∈ S then (genGoldenConj α)⁻¹ else 1) -
            (if p0 ∈ S then (genGoldenConj α)⁻¹ else 1) *
              (if p1 ∈ S then (genGoldenRatio α)⁻¹ else 1)) := fun S ↦ by
      simp only [w, Pi.sub_apply, eigenProdVec_def, prodVec_apply]
      rw [prod_fin_eq_sub_two_mul_last_two hn, prod_fin_eq_sub_two_mul_last_two hn]
      have hp0A₁ : p0 ∈ A₁ := Finset.mem_insert_self _ _
      have hp1A₁ : p1 ∉ A₁ := by
        intro h
        rcases Finset.mem_insert.mp h with h0 | h1
        · exact hp01.symm h0
        · exact hp1_not_lift B h1
      have hp0A₂ : p0 ∉ A₂ := by
        intro h
        rcases Finset.mem_insert.mp h with h0 | h1
        · exact hp01 h0
        · exact hp0_not_lift B h1
      have hp1A₂ : p1 ∈ A₂ := Finset.mem_insert_self _ _
      have hpref₁ :
          (∏ r : Fin (n - 2),
              (if liftFin r ∈ A₁ then uPlus α else uMinus α)
                (if liftFin r ∈ S then 1 else 0)) =
            ∏ r : Fin (n - 2),
              (if r ∈ B then uPlus α else uMinus α) (if liftFin r ∈ S then 1 else 0) :=
        Finset.prod_congr rfl fun r _ ↦ by simp [hA₁_lift r]
      have hpref₂ :
          (∏ r : Fin (n - 2),
              (if liftFin r ∈ A₂ then uPlus α else uMinus α)
                (if liftFin r ∈ S then 1 else 0)) =
            ∏ r : Fin (n - 2),
              (if r ∈ B then uPlus α else uMinus α) (if liftFin r ∈ S then 1 else 0) :=
        Finset.prod_congr rfl fun r _ ↦ by simp [hA₂_lift r]
      rw [hpref₁, hpref₂]
      change _ * (if p0 ∈ A₁ then uPlus α else uMinus α) (if p0 ∈ S then 1 else 0) *
          (if p1 ∈ A₁ then uPlus α else uMinus α) (if p1 ∈ S then 1 else 0) -
        _ * (if p0 ∈ A₂ then uPlus α else uMinus α) (if p0 ∈ S then 1 else 0) *
          (if p1 ∈ A₂ then uPlus α else uMinus α) (if p1 ∈ S then 1 else 0) = _
      simp only [hp0A₁, hp1A₁, hp0A₂, hp1A₂, ↓reduceIte]
      by_cases hp0S : p0 ∈ S <;> by_cases hp1S : p1 ∈ S <;> simp [hp0S, hp1S] <;> ring
    have hw_zero_same : ∀ S : Finset (Fin n),
        ((p0 ∈ S ∧ p1 ∈ S) ∨ (p0 ∉ S ∧ p1 ∉ S)) → w S = 0 := fun S h ↦ by
      rw [hw_eval]
      rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, mul_comm]
    let f₀ : Finset (Fin (n - 2)) → ℝ := fun S₀ ↦ w (insert p0 (S₀.image liftFin))
    have hw_swap : ∀ S₀ : Finset (Fin (n - 2)),
        w (insert p1 (S₀.image liftFin)) = -f₀ S₀ := fun S₀ ↦ by
      dsimp only [f₀]
      rw [hw_eval, hw_eval]
      have h10 : p0 ∉ insert p1 (S₀.image liftFin) := fun h ↦ by
        rcases Finset.mem_insert.mp h with h0 | h1
        · exact hp01 h0
        · exact hp0_not_lift S₀ h1
      have h11 : p1 ∈ insert p1 (S₀.image liftFin) := Finset.mem_insert_self _ _
      have h00 : p0 ∈ insert p0 (S₀.image liftFin) := Finset.mem_insert_self _ _
      have h01 : p1 ∉ insert p0 (S₀.image liftFin) := fun h ↦ by
        rcases Finset.mem_insert.mp h with h0 | h1
        · exact hp01.symm h0
        · exact hp1_not_lift S₀ h1
      have hpref :
          (∏ r : Fin (n - 2),
              (if r ∈ B then uPlus α else uMinus α)
                (if liftFin r ∈ insert p1 (S₀.image liftFin) then 1 else 0)) =
            ∏ r : Fin (n - 2),
              (if r ∈ B then uPlus α else uMinus α)
                (if liftFin r ∈ insert p0 (S₀.image liftFin) then 1 else 0) :=
        Finset.prod_congr rfl fun r _ ↦ by
          have hl1 : liftFin r ∈ insert p1 (S₀.image liftFin) ↔ r ∈ S₀ := by
            simp only [Finset.mem_insert, Finset.mem_image]
            constructor
            · rintro (h | ⟨s, hs, hrs⟩)
              · exact absurd h (hlift_ne_p1 r)
              · exact hlift_inj hrs ▸ hs
            · exact fun hr ↦ Or.inr ⟨r, hr, rfl⟩
          have hl0 : liftFin r ∈ insert p0 (S₀.image liftFin) ↔ r ∈ S₀ := by
            simp only [Finset.mem_insert, Finset.mem_image]
            constructor
            · rintro (h | ⟨s, hs, hrs⟩)
              · exact absurd h (hlift_ne_p0 r)
              · exact hlift_inj hrs ▸ hs
            · exact fun hr ↦ Or.inr ⟨r, hr, rfl⟩
          simp [hl1, hl0]
      rw [hpref]
      simp only [h10, h11, h00, h01, ↓reduceIte]
      ring
    have hf₀_eig : ∀ S₀ : Finset (Fin (n - 2)),
        ∑ T₀ : Finset (Fin (n - 2)),
            (if Disjoint S₀ T₀ then -(α - 1) ^ (T₀.card + 1) else 0) * f₀ T₀ =
          genGoldenPow α n i * f₀ S₀ := fun S₀ ↦ by
      have hmul := congrFun hw_eig (insert p0 (S₀.image liftFin))
      simp only [Matrix.mulVec, dotProduct, fullSubsetOp_apply, Pi.smul_apply, smul_eq_mul]
        at hmul
      rw [← hmul]
      let g : Finset (Fin (n - 2)) → Finset (Fin n) := fun T₀ ↦ insert p1 (T₀.image liftFin)
      have hg_inj : Function.Injective g := fun T₁ T₂ h ↦ by
        ext r
        have hr1 : liftFin r ∈ g T₁ ↔ r ∈ T₁ := by
          simp only [g, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro (h0 | ⟨s, hs, hrs⟩)
            · exact absurd h0 (hlift_ne_p1 r)
            · exact hlift_inj hrs ▸ hs
          · exact fun hr ↦ Or.inr ⟨r, hr, rfl⟩
        have hr2 : liftFin r ∈ g T₂ ↔ r ∈ T₂ := by
          simp only [g, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro (h0 | ⟨s, hs, hrs⟩)
            · exact absurd h0 (hlift_ne_p1 r)
            · exact hlift_inj hrs ▸ hs
          · exact fun hr ↦ Or.inr ⟨r, hr, rfl⟩
        rw [← hr1, ← hr2, h]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image g))]
      · rw [Finset.sum_image fun _ _ _ _ h ↦ hg_inj h]
        refine Finset.sum_congr rfl fun T₀ _ ↦ ?_
        have hdisj_iff : Disjoint (insert p0 (S₀.image liftFin)) (g T₀) ↔ Disjoint S₀ T₀ := by
          rw [Finset.disjoint_left, Finset.disjoint_left]
          constructor
          · intro hd r hrS hrT
            exact hd (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hrS))
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hrT))
          · intro hd x hxS hxT
            rcases Finset.mem_insert.mp hxS with rfl | hxS'
            · rcases Finset.mem_insert.mp hxT with h01 | hxT'
              · exact hp01 h01
              · exact hp0_not_lift T₀ hxT'
            · rcases Finset.mem_insert.mp hxT with rfl | hxT'
              · exact hp1_not_lift S₀ hxS'
              · obtain ⟨r, hrS, rfl⟩ := Finset.mem_image.mp hxS'
                obtain ⟨s, hsT, hrs⟩ := Finset.mem_image.mp hxT'
                exact hd hrS (hlift_inj hrs ▸ hsT)
        have hcard_g : (g T₀).card = T₀.card + 1 := by
          rw [Finset.card_insert_of_notMem (hp1_not_lift T₀),
            Finset.card_image_of_injective _ hlift_inj]
        rw [hcard_g, hw_swap T₀]
        by_cases hST : Disjoint S₀ T₀
        · have hST' : Disjoint (insert p0 (S₀.image liftFin)) (g T₀) := hdisj_iff.mpr hST
          simp only [hST, hST', ↓reduceIte]
          ring
        · have hST' : ¬ Disjoint (insert p0 (S₀.image liftFin)) (g T₀) :=
            fun h ↦ hST (hdisj_iff.mp h)
          simp only [hST, hST', ↓reduceIte, zero_mul]
      · intro T _ hT
        by_cases hdisj : Disjoint (insert p0 (S₀.image liftFin)) T
        · have hp0T : p0 ∉ T := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _)
          by_cases hp1T : p1 ∈ T
          · exfalso
            apply hT
            rw [Finset.mem_image]
            let T₀ : Finset (Fin (n - 2)) := Finset.univ.filter fun r ↦ liftFin r ∈ T
            refine ⟨T₀, Finset.mem_univ _, ?_⟩
            ext x
            simp only [g, T₀, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · rintro (rfl | ⟨r, hr, rfl⟩)
              · exact hp1T
              · exact hr
            · intro hxT
              by_cases hlt : x.1 < n - 2
              · exact Or.inr ⟨⟨x.1, hlt⟩, hxT, rfl⟩
              · have hxlt := x.isLt
                have hxne : x.1 ≠ n - 2 := fun hval ↦ by
                  have hxp0 : x = p0 := Fin.ext (hval.trans hp0_val.symm)
                  exact hp0T (hxp0 ▸ hxT)
                have hxeq : x = p1 := Fin.ext (by
                  rw [hp1_val]
                  omega)
                exact Or.inl hxeq
          · rw [hw_zero_same T (Or.inr ⟨hp0T, hp1T⟩), mul_zero]
        · simp [hdisj]
    let u : Fin (n - 1) → ℝ := fun k ↦
      ∑ S₀ ∈ Finset.univ.filter (fun S₀ : Finset (Fin (n - 2)) ↦ S₀.card = n - 2 - k.1), f₀ S₀
    let v : Fin (n - 1) → ℝ := fun k ↦ (α - 1) ^ (n - 1 - k.1) * u k
    have hv_ne : v ≠ 0 := by
      let k_last : Fin (n - 1) := ⟨n - 2, by omega⟩
      intro hv0
      have hvk := congrFun hv0 k_last
      have hsub : n - 2 - k_last.1 = 0 := by dsimp [k_last]; omega
      have hu_last : u k_last = f₀ ∅ := by
        dsimp only [u]
        rw [hsub]
        have hfilt : (Finset.univ.filter fun S₀ : Finset (Fin (n - 2)) ↦ S₀.card = 0) = {∅} := by
          ext S₀; simp [Finset.card_eq_zero]
        rw [hfilt, Finset.sum_singleton]
      have hf₀_empty : f₀ ∅ = (genGoldenRatio α)⁻¹ - (genGoldenConj α)⁻¹ := by
        dsimp only [f₀]
        rw [hw_eval]
        have hpref1 :
            (∏ r : Fin (n - 2),
                (if r ∈ B then uPlus α else uMinus α)
                  (if liftFin r ∈ insert p0 ((∅ : Finset (Fin (n - 2))).image liftFin)
                    then 1 else 0)) = 1 := by
          refine Finset.prod_eq_one fun r _ ↦ ?_
          have hnot' : liftFin r ≠ p0 := hlift_ne_p0 r
          by_cases hr : r ∈ B <;>
            simp only [Finset.image_empty, Finset.mem_insert, Finset.notMem_empty, or_false,
              hnot', hr, ↓reduceIte, uPlus_zero, uMinus_zero]
        rw [hpref1, one_mul]
        simp only [Finset.image_empty, Finset.mem_insert, Finset.notMem_empty, or_false,
          hp01.symm, ↓reduceIte, mul_one]
      have hne_inv : (genGoldenRatio α)⁻¹ - (genGoldenConj α)⁻¹ ≠ 0 := by
        intro h
        have hlt := genGoldenConj_neg hα
        have hgt := genGoldenRatio_gt_one hα
        have := inv_injective (sub_eq_zero.mp h)
        linarith
      have hpow_ne : (α - 1) ^ (n - 1 - k_last.1) ≠ 0 :=
        pow_ne_zero _ (sub_ne_zero.mpr hα.ne')
      dsimp only [v] at hvk
      rw [hu_last, hf₀_empty] at hvk
      exact mul_ne_zero hpow_ne hne_inv hvk
    have hv_eig : (-quotientQReal α n)ᵀ *ᵥ v = genGoldenPow α n i • v := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.neg_apply,
        quotientQReal_apply_eq_choose, Pi.smul_apply, smul_eq_mul, v]
      have hk := k.isLt
      have hsum_k :
          ∑ l : Fin (n - 1),
              -((l.1.choose (n - (k.1 + 1) - 1) : ℝ) * (α - 1) ^ (n - (k.1 + 1))) *
                ((α - 1) ^ (n - 1 - l.1) * u l) =
            (α - 1) ^ (n - 1 - k.1) *
              ∑ l : Fin (n - 1),
                (-(l.1.choose (n - 2 - k.1) : ℝ) * (α - 1) ^ (n - 1 - l.1) * u l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have h1 : n - 1 - k.1 - 1 = n - 2 - k.1 := by omega
        have h3 : n - (k.1 + 1) = n - 1 - k.1 := by omega
        simp only [h1, h3]
        ring
      rw [hsum_k, mul_left_comm (genGoldenPow α n i)]
      congr 1
      have hfib :
          ∑ l : Fin (n - 1),
              -(l.1.choose (n - 2 - k.1) : ℝ) * (α - 1) ^ (n - 1 - l.1) * u l =
            ∑ T₀ : Finset (Fin (n - 2)),
              -(((n - 2 - T₀.card).choose (n - 2 - k.1) : ℝ) *
                (α - 1) ^ (T₀.card + 1)) * f₀ T₀ := by
        let sizeBin : Finset (Fin (n - 2)) → Fin (n - 1) := fun T₀ ↦
          ⟨n - 2 - T₀.card, by
            have := T₀.card_le_univ
            simp only [Fintype.card_fin] at this
            omega⟩
        symm
        rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin (n - 1))))
          (fun T₀ _ ↦ Finset.mem_univ (sizeBin T₀))]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hterm :
            ∑ T₀ ∈ Finset.univ.filter (fun T₀ : Finset (Fin (n - 2)) ↦ sizeBin T₀ = l),
                -(((n - 2 - T₀.card).choose (n - 2 - k.1) : ℝ) *
                  (α - 1) ^ (T₀.card + 1)) * f₀ T₀ =
              (-(l.1.choose (n - 2 - k.1) : ℝ) * (α - 1) ^ (n - 1 - l.1)) * u l := by
          dsimp only [u]
          rw [Finset.mul_sum]
          have hfilt_eq :
              (Finset.univ.filter fun T₀ : Finset (Fin (n - 2)) ↦ sizeBin T₀ = l) =
                Finset.univ.filter fun T₀ : Finset (Fin (n - 2)) ↦ T₀.card = n - 2 - l.1 := by
            ext T₀
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, sizeBin, Fin.ext_iff]
            have hle := T₀.card_le_univ
            rw [Fintype.card_fin] at hle
            have hl := l.isLt
            omega
          rw [hfilt_eq]
          refine Finset.sum_congr rfl fun T₀ hT₀ ↦ ?_
          have hTc : T₀.card = n - 2 - l.1 := (Finset.mem_filter.mp hT₀).2
          have hl := l.isLt
          have h1 : n - 2 - T₀.card = l.1 := by omega
          have h2 : T₀.card + 1 = n - 1 - l.1 := by omega
          rw [h1, h2]
          ring
        exact hterm
      rw [hfib]
      have hswap :
          (∑ T₀ : Finset (Fin (n - 2)),
              -(((n - 2 - T₀.card).choose (n - 2 - k.1) : ℝ) * (α - 1) ^ (T₀.card + 1)) *
                f₀ T₀) =
            ∑ S₀ ∈ Finset.univ.filter (fun S₀ : Finset (Fin (n - 2)) ↦ S₀.card = n - 2 - k.1),
              ∑ T₀ : Finset (Fin (n - 2)),
                (if Disjoint S₀ T₀ then -(α - 1) ^ (T₀.card + 1) else 0) * f₀ T₀ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T₀ _ ↦ ?_
        have hdisj :
            ∑ S₀ ∈ Finset.univ.filter (fun S₀ : Finset (Fin (n - 2)) ↦ S₀.card = n - 2 - k.1),
                (if Disjoint S₀ T₀ then -(α - 1) ^ (T₀.card + 1) else 0) * f₀ T₀ =
              ∑ _S₀ ∈ Finset.univ.filter
                  (fun S₀ : Finset (Fin (n - 2)) ↦ S₀.card = n - 2 - k.1 ∧ Disjoint S₀ T₀),
                  (-(α - 1) ^ (T₀.card + 1) * f₀ T₀) := by
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun S₀ _ ↦ ?_
          split_ifs <;> simp_all
        rw [hdisj, Finset.sum_const, nsmul_eq_mul, choose_compl_card_eq]
        ring
      rw [hswap]
      have heig_sum :
          ∑ S₀ ∈ Finset.univ.filter (fun S₀ : Finset (Fin (n - 2)) ↦ S₀.card = n - 2 - k.1),
              ∑ T₀ : Finset (Fin (n - 2)),
                (if Disjoint S₀ T₀ then -(α - 1) ^ (T₀.card + 1) else 0) * f₀ T₀ =
            ∑ S₀ ∈ Finset.univ.filter (fun S₀ : Finset (Fin (n - 2)) ↦ S₀.card = n - 2 - k.1),
              genGoldenPow α n i * f₀ S₀ :=
        Finset.sum_congr rfl fun S₀ _ ↦ hf₀_eig S₀
      rw [heig_sum, ← Finset.mul_sum]
    have hdet0 : (Matrix.scalar (Fin (n - 1)) (genGoldenPow α n i) - (-quotientQReal α n)ᵀ).det =
        0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨v, hv_ne, ?_⟩
      rw [Matrix.sub_mulVec, hv_eig, Matrix.scalar_apply]
      ext k
      simp
    have hroot : (-quotientQReal α n).charpoly.IsRoot (genGoldenPow α n i) := by
      rw [← Matrix.charpoly_transpose, Polynomial.IsRoot.def, Matrix.eval_charpoly]
      exact hdet0
    exact Polynomial.dvd_iff_isRoot.mpr hroot
  let g : ℕ → ℝ[X] := fun i ↦ Polynomial.X - Polynomial.C (genGoldenPow α n i)
  have hcop : (Finset.Icc 1 (n - 1) : Set ℕ).Pairwise (Function.onFun IsCoprime g) := by
    intro i hi j hj hij
    have hi_le : i ≤ n := Nat.le_trans (Finset.mem_Icc.mp hi).2 (Nat.sub_le n 1)
    have hj_le : j ≤ n := Nat.le_trans (Finset.mem_Icc.mp hj).2 (Nat.sub_le n 1)
    have hne : genGoldenPow α n i ≠ genGoldenPow α n j :=
      fun h ↦ hij (genGoldenPow_injOn hα n hi_le hj_le h)
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit
  have hprod_dvd : (∏ i ∈ Finset.Icc 1 (n - 1), g i) ∣ (-quotientQReal α n).charpoly :=
    Finset.prod_dvd_of_coprime hcop hdvd
  have hprod_monic : (∏ i ∈ Finset.Icc 1 (n - 1), g i).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  have hQ_monic : (-quotientQReal α n).charpoly.Monic := Matrix.charpoly_monic _
  have hdeg_le : (-quotientQReal α n).charpoly.natDegree ≤
      (∏ i ∈ Finset.Icc 1 (n - 1), g i).natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]
    have hg_deg : ∀ i, (g i).natDegree = 1 := fun i ↦ Polynomial.natDegree_X_sub_C _
    simp_rw [hg_deg, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
    omega
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hprod_monic hQ_monic hprod_dvd hdeg_le

/-- Exact characteristic polynomial of $Q[\alpha, n]$ for $\alpha > 1$ and $n \ge 2$:
$$\chi_{Q[\alpha, n]}(X) = \prod_{i=1}^{n-1} (X + \phi^i \xi^{n-i}).$$ -/
theorem charpoly_quotientQReal {α : ℝ} (hα : 1 < α) {n : ℕ} (hn : 2 ≤ n) :
    (quotientQReal α n).charpoly =
      ∏ i ∈ Finset.Icc 1 (n - 1), (Polynomial.X - Polynomial.C (-genGoldenPow α n i)) := by
  have hneg := congrArg (fun p : ℝ[X] ↦ p.comp (-Polynomial.X))
    (charpoly_neg_quotientQReal hα hn)
  rw [Matrix.charpoly_neg, Polynomial.mul_comp] at hneg
  have hcomp_pow : ((-1 : ℝ[X]) ^ Fintype.card (Fin (n - 1))).comp (-Polynomial.X) =
      (-1 : ℝ[X]) ^ (n - 1) := by
    rw [Polynomial.pow_comp, Polynomial.neg_comp, Polynomial.one_comp, Fintype.card_fin]
  rw [hcomp_pow, Polynomial.comp_neg_X_comp_neg_X, Polynomial.prod_comp] at hneg
  have hmul := congrArg (fun p : ℝ[X] ↦ (-1 : ℝ[X]) ^ (n - 1) * p) hneg
  rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at hmul
  rw [hmul]
  have hpow1 : (-1 : ℝ[X]) ^ (n - 1) =
      ∏ _i ∈ Finset.Icc 1 (n - 1), (-1 : ℝ[X]) := by
    simp
  rw [hpow1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_neg]
  ring

/-- The roots of $(-Q[m, n]).\mathrm{charpoly}$ ($m \ge 2$, $n \ge 2$) are precisely the values
$\phi^i \xi^{n - i}$ for $1 \le i \le n - 1$, all nonzero and simple. -/
theorem isRoot_charpoly_neg_quotientQ_iff {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (hn : 2 ≤ n) (μ : ℝ) :
    (-quotientQ m n).charpoly.IsRoot μ ↔
      ∃ i ∈ Finset.Icc 1 (n - 1), μ = genGoldenPow (m : ℝ) n i := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  rw [quotientQ_eq_quotientQReal (by omega : 1 ≤ m) n, charpoly_neg_quotientQReal hm1 hn,
    Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]

end QuotientQSpectrum

end Papers.arxiv_2604_26603
