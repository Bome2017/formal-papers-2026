module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Kafando, Jean Kaboré, Ibrahim
   Nonkané, "Differential Operators on $G(r,n)$-Invariant Functions", arXiv:2608.18139,
   https://arxiv.org/abs/2608.18139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Elementary Symmetric Bases, Partitions, and Normalized Symmetric Polynomials

This module formalizes the polynomial and combinatorial prerequisites for $S_n$ from Section 3.1 of
`arXiv:2608.18139`: subset elementary symmetric polynomials $e_l(y_I)$, the subset splitting
`esymm_eq_sum_esymmSubset`, normalized symmetric polynomials $\tilde{e}_h$ and $\tilde{e}_\lambda$,
partition part-replacement $\lambda - d\varepsilon_h$, the $R$-basis $\{e_\lambda\}$ of
homogeneous symmetric polynomials, and algebra generation of $R[y_1,\dots,y_n]^{S_n}$ by
$\{e_1,\dots,e_n\}$.

## Main declarations

- `esymmSubset`, `isHomogeneous_esymmSubset`, `pderiv_esymmSubset`, `esymmSubset_disjoint_union`,
  `esymm_eq_sum_esymmSubset`: subset elementary symmetric polynomials and subset splitting.
- `normEsymm`, `normEsymmPart`, `partitionReplace`, `partitionReplace₀`: normalized symmetric
  polynomials $\tilde{e}_h$, $\tilde{e}_\lambda$, and part replacement $\lambda - d\varepsilon_h$.
- `PartitionLE`, `esymmPartHomogeneousSubmodule`, `partitionLEEquivWeight`, `esymmPart_basis`,
  `symmetricSubalgebra_eq_adjoin_esymm`: $R$-basis $\{e_\lambda\}$ and algebra generation.

## Source correspondence

- `manuscript.tex` (`arXiv:2608.18139`, Section 3.1):
  - `\label{fact:A}`: `esymmPart_basis`, `symmetricSubalgebra_eq_adjoin_esymm`.
  - `\label{fact:B}`: `esymm_eq_sum_esymmSubset`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_18139

section ElementaryAndPartitions

/-- Elementary symmetric polynomial $e_l(y_I)$ in the subset of variables indexed by `I`. -/
noncomputable def esymmSubset {n : ℕ} (I : Finset (Fin n)) (R : Type*) [CommSemiring R]
    (l : ℕ) : MvPolynomial (Fin n) R :=
  ∑ t ∈ I.powersetCard l, ∏ i ∈ t, MvPolynomial.X i

theorem esymmSubset_def {n : ℕ} (I : Finset (Fin n)) (R : Type*) [CommSemiring R] (l : ℕ) :
    esymmSubset I R l = ∑ t ∈ I.powersetCard l, ∏ i ∈ t, MvPolynomial.X i := rfl

@[simp]
theorem esymmSubset_univ (n : ℕ) (R : Type*) [CommSemiring R] (l : ℕ) :
    esymmSubset (Finset.univ : Finset (Fin n)) R l = MvPolynomial.esymm (Fin n) R l := rfl

@[simp]
theorem esymmSubset_zero {n : ℕ} (I : Finset (Fin n)) (R : Type*) [CommSemiring R] :
    esymmSubset I R 0 = 1 := by
  simp [esymmSubset]

theorem esymmSubset_empty {n : ℕ} (R : Type*) [CommSemiring R] {l : ℕ} (hl : 1 ≤ l) :
    esymmSubset (∅ : Finset (Fin n)) R l = 0 := by
  have hlt : (∅ : Finset (Fin n)).card < l := by simp only [Finset.card_empty]; omega
  rw [esymmSubset, Finset.powersetCard_eq_empty.mpr hlt, Finset.sum_empty]

theorem esymmSubset_eq_zero_of_card_lt {n : ℕ} {I : Finset (Fin n)} (R : Type*) [CommSemiring R]
    {l : ℕ} (hl : I.card < l) : esymmSubset I R l = 0 := by
  rw [esymmSubset, Finset.powersetCard_eq_empty.mpr hl, Finset.sum_empty]

theorem isHomogeneous_esymmSubset {n : ℕ} (I : Finset (Fin n)) (R : Type*) [CommSemiring R]
    (l : ℕ) : (esymmSubset I R l).IsHomogeneous l := by
  refine MvPolynomial.IsHomogeneous.sum _ _ l fun t ht ↦ ?_
  have hcard : t.card = l := (Finset.mem_powersetCard.mp ht).2
  simpa [hcard] using MvPolynomial.IsHomogeneous.prod t (fun i ↦ MvPolynomial.X i)
    (fun _ ↦ 1) (fun _ _ ↦ MvPolynomial.isHomogeneous_X R _)

theorem esymmSubset_insert {n : ℕ} {I : Finset (Fin n)} {i : Fin n} (hi : i ∉ I)
    (R : Type*) [CommSemiring R] (l : ℕ) :
    esymmSubset (insert i I) R l =
      esymmSubset I R l + if 1 ≤ l then MvPolynomial.X i * esymmSubset I R (l - 1) else 0 := by
  classical
  cases l with
  | zero => simp [esymmSubset]
  | succ k =>
    have hdisj : Disjoint (I.powersetCard (k + 1)) ((I.powersetCard k).image (insert i)) := by
      refine Finset.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
      rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
      exact hi ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self i u))
    have hinj : Set.InjOn (insert i) (I.powersetCard k : Set (Finset (Fin n))) := by
      intro u hu v hv huv
      have hui : i ∉ u := fun h ↦ hi ((Finset.mem_powersetCard.mp hu).1 h)
      have hvi : i ∉ v := fun h ↦ hi ((Finset.mem_powersetCard.mp hv).1 h)
      rw [← Finset.erase_insert hui, huv, Finset.erase_insert hvi]
    simp only [Nat.add_sub_cancel, Nat.le_add_left, ↓reduceIte, esymmSubset,
      Finset.powersetCard_succ_insert hi, Finset.sum_union hdisj, Finset.sum_image hinj,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_not : i ∉ u := fun h ↦ hi ((Finset.mem_powersetCard.mp hu).1 h)
    rw [Finset.prod_insert hu_not]

theorem esymmSubset_erase_add {n : ℕ} {I : Finset (Fin n)} {i : Fin n} (hi : i ∈ I)
    (R : Type*) [CommSemiring R] (l : ℕ) :
    esymmSubset I R l = esymmSubset (I.erase i) R l +
      if 1 ≤ l then MvPolynomial.X i * esymmSubset (I.erase i) R (l - 1) else 0 := by
  classical
  conv_lhs => rw [← Finset.insert_erase hi]
  exact esymmSubset_insert (Finset.notMem_erase i I) R l

private lemma pderiv_prod_X_of_notMem {n : ℕ} {i : Fin n} (R : Type*) [CommRing R] :
    ∀ t : Finset (Fin n), i ∉ t →
      MvPolynomial.pderiv i (∏ j ∈ t, MvPolynomial.X j : MvPolynomial (Fin n) R) = 0 := by
  classical
  intro t
  induction t using Finset.induction with
  | empty => intro _; rw [Finset.prod_empty, MvPolynomial.pderiv_one]
  | @insert a s ha ih =>
    intro hmem
    have hai : a ≠ i := fun h ↦ hmem (h ▸ Finset.mem_insert_self a s)
    have his : i ∉ s := fun h ↦ hmem (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hai,
      ih his, zero_mul, mul_zero, add_zero]

theorem pderiv_esymmSubset {n : ℕ} (I : Finset (Fin n)) (R : Type*) [CommRing R]
    (i : Fin n) (l : ℕ) :
    MvPolynomial.pderiv i (esymmSubset I R l) =
      if i ∈ I then if 1 ≤ l then esymmSubset (I.erase i) R (l - 1) else 0 else 0 := by
  classical
  have hindep : ∀ J : Finset (Fin n), i ∉ J → ∀ m,
      MvPolynomial.pderiv i (esymmSubset J R m) = 0 := by
    intro J hiJ m
    rw [esymmSubset_def, map_sum]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    exact pderiv_prod_X_of_notMem R t fun hit ↦ hiJ ((Finset.mem_powersetCard.mp ht).1 hit)
  by_cases hi : i ∈ I
  · by_cases hl : 1 ≤ l
    · simp only [hi, hl, ↓reduceIte]
      rw [esymmSubset_erase_add hi R l]
      simp only [hl, ↓reduceIte, map_add, hindep (I.erase i) (Finset.notMem_erase i I) l,
        zero_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul,
        hindep (I.erase i) (Finset.notMem_erase i I) (l - 1), mul_zero, add_zero]
    · have hl0 : l = 0 := by omega
      subst hl0
      rw [esymmSubset_zero, MvPolynomial.pderiv_one]
      simp
  · simp only [hi, ↓reduceIte]
    exact hindep I hi l

theorem esymmSubset_disjoint_union {n : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (R : Type*) [CommSemiring R] (h : ℕ) :
    esymmSubset (A ∪ B) R h =
      ∑ l ∈ Finset.range (h + 1), esymmSubset A R l * esymmSubset B R (h - l) := by
  classical
  induction A using Finset.induction generalizing h with
  | empty =>
    rw [Finset.empty_union, Finset.sum_range_succ']
    simp only [esymmSubset_zero, Nat.sub_zero, one_mul]
    rw [Finset.sum_eq_zero, zero_add]
    intro l _
    rw [esymmSubset_empty R (Nat.succ_le_succ (Nat.zero_le l)), zero_mul]
  | @insert a A ha ih =>
    have haB : a ∉ B := fun hB ↦ Finset.disjoint_left.mp hAB (Finset.mem_insert_self a A) hB
    have haAB : a ∉ A ∪ B := by simp [ha, haB]
    have hAB' : Disjoint A B := hAB.mono_left (Finset.subset_insert a A)
    rw [Finset.insert_union, esymmSubset_insert haAB R h]
    cases h with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.le_add_left, ↓reduceIte, ih hAB' (m + 1), ih hAB' m]
      conv_rhs =>
        rw [Finset.sum_range_succ', esymmSubset_insert ha R 0]
        simp [esymmSubset_zero]
      have hsplit_rhs : ∑ l ∈ Finset.range (m + 1),
          esymmSubset (insert a A) R (l + 1) * esymmSubset B R (m - l) =
          ∑ l ∈ Finset.range (m + 1),
            (esymmSubset A R (l + 1) * esymmSubset B R (m - l) +
              MvPolynomial.X a * (esymmSubset A R l * esymmSubset B R (m - l))) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [esymmSubset_insert ha R (l + 1)]
        simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, add_mul, mul_assoc]
      rw [hsplit_rhs, Finset.sum_add_distrib, ← Finset.mul_sum]
      conv_lhs =>
        arg 1
        rw [Finset.sum_range_succ', Nat.sub_zero]
      simp only [esymmSubset_zero, one_mul, Nat.add_sub_add_right]
      ring

/-- Splitting identity expressing elementary symmetric polynomials across `I` and `Iᶜ`. -/
theorem esymm_eq_sum_esymmSubset {n : ℕ} (I : Finset (Fin n)) (R : Type*) [CommSemiring R]
    (h : ℕ) :
    MvPolynomial.esymm (Fin n) R h =
      ∑ l ∈ Finset.range (h + 1), esymmSubset I R l * esymmSubset Iᶜ R (h - l) := by
  rw [← esymmSubset_univ, ← Finset.union_compl I]
  exact esymmSubset_disjoint_union disjoint_compl_right R h

/-- Normalized elementary symmetric polynomial $\tilde{e}_h := \frac{(n-h)!}{n!} e_h$ for
$h \le n$, and $0$ for $h > n$. -/
noncomputable def normEsymm (n : ℕ) (R : Type*) [Field R] (h : ℕ) : MvPolynomial (Fin n) R :=
  if h ≤ n then (((n - h).factorial : R) / (n.factorial : R)) • MvPolynomial.esymm (Fin n) R h
  else 0

theorem normEsymm_def (n : ℕ) (R : Type*) [Field R] (h : ℕ) :
    normEsymm n R h =
      if h ≤ n then (((n - h).factorial : R) / (n.factorial : R)) • MvPolynomial.esymm (Fin n) R h
      else 0 := rfl

@[simp]
theorem normEsymm_zero (n : ℕ) (R : Type*) [Field R] [CharZero R] :
    normEsymm n R 0 = 1 := by
  simp only [normEsymm, Nat.zero_le, ↓reduceIte, Nat.sub_zero, MvPolynomial.esymm_zero]
  have hfac : (n.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp [div_self hfac]

theorem normEsymm_of_le (n : ℕ) (R : Type*) [Field R] {h : ℕ} (hh : h ≤ n) :
    normEsymm n R h =
      (((n - h).factorial : R) / (n.factorial : R)) • MvPolynomial.esymm (Fin n) R h := by
  simp [normEsymm, hh]

theorem normEsymm_of_gt (n : ℕ) (R : Type*) [Field R] {h : ℕ} (hh : n < h) :
    normEsymm n R h = 0 := by
  have hle : ¬ h ≤ n := by omega
  simp [normEsymm, hle]

theorem isHomogeneous_normEsymm (n : ℕ) (R : Type*) [Field R] (h : ℕ) :
    (normEsymm n R h).IsHomogeneous h := by
  by_cases hh : h ≤ n
  · rw [normEsymm_of_le n R hh, MvPolynomial.smul_eq_C_mul]
    have hC : (MvPolynomial.C (((n - h).factorial : R) / (n.factorial : R)) :
        MvPolynomial (Fin n) R).IsHomogeneous 0 := MvPolynomial.isHomogeneous_C (Fin n) _
    have he : (MvPolynomial.esymm (Fin n) R h).IsHomogeneous h := by
      rw [← esymmSubset_univ]; exact isHomogeneous_esymmSubset Finset.univ R h
    simpa using hC.mul he
  · simp [normEsymm, hh, MvPolynomial.isHomogeneous_zero]

theorem normEsymm_isSymmetric (n : ℕ) (R : Type*) [Field R] (h : ℕ) :
    (normEsymm n R h).IsSymmetric := by
  by_cases hh : h ≤ n
  · rw [normEsymm_of_le n R hh]
    exact (MvPolynomial.esymm_isSymmetric (Fin n) R h).smul _
  · simp [normEsymm, hh, MvPolynomial.IsSymmetric.zero]

/-- Normalized partition symmetric polynomial $\tilde{e}_\lambda := \prod_{p \in \lambda}
\tilde{e}_p$. -/
noncomputable def normEsymmPart (n : ℕ) (R : Type*) [Field R] {k : ℕ} (lam : k.Partition) :
    MvPolynomial (Fin n) R :=
  (lam.parts.map (normEsymm n R)).prod

theorem normEsymmPart_def (n : ℕ) (R : Type*) [Field R] {k : ℕ} (lam : k.Partition) :
    normEsymmPart n R lam = (lam.parts.map (normEsymm n R)).prod := rfl

@[simp]
theorem normEsymmPart_zero (n : ℕ) (R : Type*) [Field R] (lam : (0 : ℕ).Partition) :
    normEsymmPart n R lam = 1 := by
  rw [normEsymmPart_def, Nat.Partition.partition_zero_parts lam, Multiset.map_zero,
    Multiset.prod_zero]

theorem normEsymmPart_indiscrete (n : ℕ) (R : Type*) [Field R] {k : ℕ} (hk : 1 ≤ k) :
    normEsymmPart n R (Nat.Partition.indiscrete k) = normEsymm n R k := by
  rw [normEsymmPart_def, Nat.Partition.indiscrete_parts (by omega), Multiset.map_singleton,
    Multiset.prod_singleton]

theorem normEsymmPart_eq_prod_pow_Icc (n : ℕ) (R : Type*) [Field R] {k : ℕ} (lam : k.Partition) :
    normEsymmPart n R lam =
      ∏ h ∈ Finset.Icc 1 k, normEsymm n R h ^ lam.parts.count h := by
  classical
  have hgen : ∀ m : Multiset ℕ, (∀ p ∈ m, p ∈ Finset.Icc 1 k) →
      (m.map (normEsymm n R)).prod = ∏ h ∈ Finset.Icc 1 k, normEsymm n R h ^ m.count h := by
    intro m hm
    induction m using Multiset.induction with
    | empty => simp
    | @cons a m ih =>
      have ha : a ∈ Finset.Icc 1 k := hm a (Multiset.mem_cons_self a m)
      have hm' : ∀ p ∈ m, p ∈ Finset.Icc 1 k := fun p hp ↦ hm p (Multiset.mem_cons_of_mem hp)
      rw [Multiset.map_cons, Multiset.prod_cons, ih hm',
        ← Finset.mul_prod_erase (Finset.Icc 1 k) _ ha,
        ← Finset.mul_prod_erase (Finset.Icc 1 k) (fun h ↦ normEsymm n R h ^ (a ::ₘ m).count h) ha]
      simp only [Multiset.count_cons_self, pow_succ', mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun h hh ↦ ?_
      rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hh)]
  rw [normEsymmPart_def]
  exact hgen lam.parts fun p hp ↦ Finset.mem_Icc.mpr ⟨lam.parts_pos hp, lam.le_of_mem_parts hp⟩

/-- Partition $\lambda - d\varepsilon_h \vdash (k - d)$ obtained by replacing one part $h$ of
$\lambda \vdash k$ with $h - d$ (removing the part if $h = d$). -/
def partitionReplace {k : ℕ} (lam : k.Partition) {h d : ℕ} (hd : d ≤ h)
    (hh : h ∈ lam.parts) : (k - d).Partition where
  parts := if h = d then lam.parts.erase h else (h - d) ::ₘ lam.parts.erase h
  parts_pos := by
    intro i hi
    split_ifs at hi with hhd
    · exact lam.parts_pos (Multiset.mem_of_mem_erase hi)
    · rcases Multiset.mem_cons.mp hi with rfl | hi'
      · omega
      · exact lam.parts_pos (Multiset.mem_of_mem_erase hi')
  parts_sum := by
    have hsum : (lam.parts.erase h).sum + h = k := by
      have hce := congr_arg Multiset.sum (Multiset.cons_erase hh)
      rw [Multiset.sum_cons, lam.parts_sum] at hce
      omega
    have hle : h ≤ k := lam.le_of_mem_parts hh
    split_ifs with hhd
    · subst hhd; omega
    · rw [Multiset.sum_cons]; omega

/-- Totalized partition replacement $\lambda - d\varepsilon_h \vdash (k - d)$, returning
`Nat.Partition.indiscrete (k - d)` when `¬ (d ≤ h ∧ h ∈ lam.parts)`. -/
def partitionReplace₀ {k : ℕ} (lam : k.Partition) (h d : ℕ) : (k - d).Partition :=
  if hh : d ≤ h ∧ h ∈ lam.parts then partitionReplace lam hh.1 hh.2
  else Nat.Partition.indiscrete (k - d)

theorem partitionReplace₀_of_mem {k : ℕ} (lam : k.Partition) {h d : ℕ} (hd : d ≤ h)
    (hh : h ∈ lam.parts) :
    partitionReplace₀ lam h d = partitionReplace lam hd hh := by
  simp [partitionReplace₀, hd, hh]

theorem normEsymmPart_partitionReplace {n k d h : ℕ} (R : Type*) [Field R] [CharZero R]
    (lam : k.Partition) (hd : d ≤ h) (hh : h ∈ lam.parts) :
    normEsymmPart n R (partitionReplace lam hd hh) =
      ((lam.parts.erase h).map (normEsymm n R)).prod * normEsymm n R (h - d) := by
  rw [normEsymmPart_def]
  dsimp [partitionReplace]
  split_ifs with hhd
  · subst hhd; simp [mul_one]
  · rw [Multiset.map_cons, Multiset.prod_cons, mul_comm]

end ElementaryAndPartitions

section FactABasis

/-- Partitions of $k$ satisfying $l(\lambda^t) \le n$, i.e., every part is at most $n$. -/
abbrev PartitionLE (n k : ℕ) : Type := {lam : k.Partition // ∀ p ∈ lam.parts, p ≤ n}

/-- The $R$-submodule of homogeneous symmetric polynomials of degree $k$. -/
noncomputable def esymmPartHomogeneousSubmodule (n k : ℕ) (R : Type*) [CommSemiring R] :
    Submodule R (MvPolynomial.symmetricSubalgebra (Fin n) R) :=
  (MvPolynomial.homogeneousSubmodule (Fin n) R k).comap
    (MvPolynomial.symmetricSubalgebra (Fin n) R).val.toLinearMap

@[simp]
theorem mem_esymmPartHomogeneousSubmodule_iff {n k : ℕ} {R : Type*} [CommSemiring R]
    (p : MvPolynomial.symmetricSubalgebra (Fin n) R) :
    p ∈ esymmPartHomogeneousSubmodule n k R ↔ p.1.IsHomogeneous k := by
  simp [esymmPartHomogeneousSubmodule, MvPolynomial.mem_homogeneousSubmodule]

private lemma multiset_sum_count_replicate_eq {n : ℕ} (m : Multiset ℕ)
    (hm : ∀ p ∈ m, 1 ≤ p ∧ p ≤ n) :
    m = ∑ i : Fin n, Multiset.replicate (m.count (i.1 + 1)) (i.1 + 1) := by
  classical
  ext a
  rw [Multiset.count_sum']
  by_cases ha : 1 ≤ a ∧ a ≤ n
  · let idx : Fin n := ⟨a - 1, by omega⟩
    rw [Finset.sum_eq_single idx]
    · simp [idx, Nat.sub_add_cancel ha.1]
    · intro j _ hj
      have hjv : j.1 ≠ idx.1 := Fin.val_ne_of_ne hj
      have hne : j.1 + 1 ≠ a := by dsimp [idx] at hjv; omega
      simp [Multiset.count_replicate, hne]
    · intro hmem; exact absurd (Finset.mem_univ idx) hmem
  · have hzero : m.count a = 0 := Multiset.count_eq_zero.mpr fun hp ↦ ha (hm a hp)
    rw [hzero]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : j.1 + 1 ≠ a := fun h ↦ ha ⟨by omega, by omega⟩
    simp [Multiset.count_replicate, hne]

lemma sum_replicate_of_weight {n k : ℕ} (t : Fin n →₀ ℕ)
    (ht : ∑ i : Fin n, (i.1 + 1) * t i = k) :
    (∑ i : Fin n, Multiset.replicate (t i) (i.1 + 1)).sum = k := by
  simp only [Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul]
  simpa [mul_comm] using ht

/-- Equivalence between `PartitionLE n k` and exponent vectors `t : Fin n →₀ ℕ` of weighted
degree $\sum_i (i + 1) t_i = k$. -/
noncomputable def partitionLEEquivWeight (n k : ℕ) :
    PartitionLE n k ≃ {t : Fin n →₀ ℕ // ∑ i : Fin n, (i.1 + 1) * t i = k} where
  toFun lam :=
    ⟨Finsupp.equivFunOnFinite.symm (fun i : Fin n ↦ lam.1.parts.count (i.1 + 1)), by
      have hcount := multiset_sum_count_replicate_eq lam.1.parts
        fun p hp ↦ ⟨lam.1.parts_pos hp, lam.2 p hp⟩
      have hsum := congr_arg Multiset.sum hcount
      rw [lam.1.parts_sum] at hsum
      simp only [Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul] at hsum
      simpa [mul_comm] using hsum.symm⟩
  invFun t :=
    ⟨Nat.Partition.ofSums k (∑ i : Fin n, Multiset.replicate (t.1 i) (i.1 + 1))
        (sum_replicate_of_weight t.1 t.2), by
      intro p hp
      rw [Nat.Partition.ofSums] at hp
      dsimp only at hp
      have hp' := Multiset.mem_filter.mp hp
      rcases Multiset.mem_sum.mp hp'.1 with ⟨i, _, hi⟩
      rw [Multiset.mem_replicate] at hi
      omega⟩
  left_inv lam := by
    ext m
    dsimp only
    by_cases hm : m = 0
    · subst hm
      rw [Nat.Partition.count_ofSums_zero, Multiset.count_eq_zero.mpr (fun h ↦
        Nat.not_lt_zero _ (lam.1.parts_pos h))]
    · rw [Nat.Partition.count_ofSums_of_ne_zero _ hm, Multiset.count_sum']
      by_cases hm_le : m ≤ n
      · let idx : Fin n := ⟨m - 1, by omega⟩
        rw [Finset.sum_eq_single idx]
        · simp [idx, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]
        · intro j _ hj
          have hjv : j.1 ≠ idx.1 := Fin.val_ne_of_ne hj
          have hne : j.1 + 1 ≠ m := by dsimp [idx] at hjv; omega
          simp [Multiset.count_replicate, hne]
        · intro hmem; exact absurd (Finset.mem_univ idx) hmem
      · have hzero : lam.1.parts.count m = 0 := Multiset.count_eq_zero.mpr fun hp ↦
          hm_le (lam.2 m hp)
        rw [hzero]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : j.1 + 1 ≠ m := fun h ↦ hm_le (by omega)
        simp [Multiset.count_replicate, hne]
  right_inv t := by
    ext i
    dsimp only
    have hval : (Finsupp.equivFunOnFinite.symm fun j : Fin n ↦
        (Nat.Partition.ofSums k (∑ j' : Fin n, Multiset.replicate (t.1 j') (j'.1 + 1))
          (sum_replicate_of_weight t.1 t.2)).parts.count (j.1 + 1)) i =
        (Nat.Partition.ofSums k (∑ j' : Fin n, Multiset.replicate (t.1 j') (j'.1 + 1))
          (sum_replicate_of_weight t.1 t.2)).parts.count (i.1 + 1) := rfl
    rw [hval]
    rw [Nat.Partition.count_ofSums_of_ne_zero _ (Nat.succ_ne_zero _), Multiset.count_sum']
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have hjv : j.1 ≠ i.1 := Fin.val_ne_of_ne hj
      rw [Multiset.count_replicate]
      split_ifs with heq
      · omega
      · rfl
    · intro hmem; exact absurd (Finset.mem_univ i) hmem

private lemma prod_esymm_count_eq_map_prod {n : ℕ} (R : Type*) [CommRing R] :
    ∀ m : Multiset ℕ, (∀ p ∈ m, 1 ≤ p ∧ p ≤ n) →
      (∏ i : Fin n, MvPolynomial.esymm (Fin n) R (i.1 + 1) ^ m.count (i.1 + 1)) =
        (m.map (MvPolynomial.esymm (Fin n) R)).prod := by
  classical
  intro m
  induction m using Multiset.induction with
  | empty => intro _; simp
  | @cons a m ih =>
    intro hm
    have ha := hm a (Multiset.mem_cons_self a m)
    have hm' : ∀ p ∈ m, 1 ≤ p ∧ p ≤ n := fun p hp ↦ hm p (Multiset.mem_cons_of_mem hp)
    let idx : Fin n := ⟨a - 1, by omega⟩
    have hidx : idx.1 + 1 = a := Nat.sub_add_cancel ha.1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx), hidx,
      Multiset.count_cons_self, pow_succ', Multiset.map_cons, Multiset.prod_cons, mul_assoc,
      ← ih hm', ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx), hidx]
    congr 2
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : j.1 + 1 ≠ a := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext (by omega))
    rw [Multiset.count_cons_of_ne hne]

theorem esymmPart_isSymmetric (n k : ℕ) (R : Type*) [CommSemiring R] (lam : k.Partition) :
    (MvPolynomial.esymmPart (Fin n) R lam).IsSymmetric := by
  rw [MvPolynomial.esymmPart]
  have hprod : ∀ m : Multiset ℕ, (m.map (MvPolynomial.esymm (Fin n) R)).prod.IsSymmetric := by
    intro m
    induction m using Multiset.induction with
    | empty => simp [MvPolynomial.IsSymmetric.one]
    | cons a m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact (MvPolynomial.esymm_isSymmetric (Fin n) R a).mul ih
  exact hprod lam.parts

theorem esymmAlgHom_monomial_eq_esymmPart (n k : ℕ) (R : Type*) [CommRing R]
    (lam : PartitionLE n k) :
    (MvPolynomial.esymmAlgHom (Fin n) R n
      (MvPolynomial.monomial (partitionLEEquivWeight n k lam).1 1)).1 =
      MvPolynomial.esymmPart (Fin n) R lam.1 := by
  classical
  rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_monomial, map_one, one_mul,
    MvPolynomial.esymmPart]
  have hprod : (partitionLEEquivWeight n k lam).1.prod
      (fun i e ↦ MvPolynomial.esymm (Fin n) R (i.1 + 1) ^ e) =
      ∏ i : Fin n, MvPolynomial.esymm (Fin n) R (i.1 + 1) ^ lam.1.parts.count (i.1 + 1) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _)]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hval : (partitionLEEquivWeight n k lam).1 i = lam.1.parts.count (i.1 + 1) := rfl
      rw [hval]
    · intro i _; simp
  rw [hprod]
  exact prod_esymm_count_eq_map_prod R lam.1.parts fun p hp ↦ ⟨lam.1.parts_pos hp, lam.2 p hp⟩

theorem isHomogeneous_esymmPart (n k : ℕ) (R : Type*) [CommSemiring R] (lam : k.Partition) :
    (MvPolynomial.esymmPart (Fin n) R lam).IsHomogeneous k := by
  rw [MvPolynomial.esymmPart]
  have hprod : ∀ (m : Multiset ℕ),
      (m.map (MvPolynomial.esymm (Fin n) R)).prod.IsHomogeneous m.sum := by
    intro m
    induction m using Multiset.induction with
    | empty => simp [MvPolynomial.isHomogeneous_one]
    | cons a m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      have ha : (MvPolynomial.esymm (Fin n) R a).IsHomogeneous a := by
        rw [← esymmSubset_univ]; exact isHomogeneous_esymmSubset Finset.univ R a
      exact ha.mul ih
  simpa [lam.parts_sum] using hprod lam.parts

theorem isHomogeneous_esymmAlgHomMonomial (n : ℕ) (R : Type*) [CommRing R]
    (t : Fin n →₀ ℕ) (c : R) :
    (MvPolynomial.esymmAlgHom (Fin n) R n (MvPolynomial.monomial t c)).1.IsHomogeneous
      (∑ i : Fin n, (i.1 + 1) * t i) := by
  classical
  rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hp : (t.prod fun i e ↦ MvPolynomial.esymm (Fin n) R (i.1 + 1) ^ e).IsHomogeneous
      (∑ i : Fin n, (i.1 + 1) * t i) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    exact MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin n))
      (fun i ↦ MvPolynomial.esymm (Fin n) R (i.1 + 1) ^ t i)
      (fun i ↦ (i.1 + 1) * t i) fun i _ ↦ by
        have hei : (MvPolynomial.esymm (Fin n) R (i.1 + 1)).IsHomogeneous (i.1 + 1) := by
          rw [← esymmSubset_univ]; exact isHomogeneous_esymmSubset Finset.univ R (i.1 + 1)
        exact hei.pow (t i)
  have hC : (MvPolynomial.C c : MvPolynomial (Fin n) R).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin n) c
  simpa using hC.mul hp

/-- For any commutative ring $R$, `{e_\lambda}` for $\lambda \vdash k$ with
$l(\lambda^t) \le n$ forms an $R$-basis of the homogeneous symmetric polynomials of degree $k$. -/
noncomputable def esymmPart_basis (n k : ℕ) (R : Type*) [CommRing R] :
    Module.Basis (PartitionLE n k) R (esymmPartHomogeneousSubmodule n k R) := by
  classical
  let equiv := MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)
  let v : PartitionLE n k → esymmPartHomogeneousSubmodule n k R := fun lam ↦
    ⟨⟨MvPolynomial.esymmPart (Fin n) R lam.1, esymmPart_isSymmetric n k R lam.1⟩,
      (mem_esymmPartHomogeneousSubmodule_iff _).mpr (isHomogeneous_esymmPart n k R lam.1)⟩
  have hv_li : LinearIndependent R v := by
    let f : esymmPartHomogeneousSubmodule n k R →ₗ[R] MvPolynomial (Fin n) R :=
      equiv.symm.toLinearMap.comp (esymmPartHomogeneousSubmodule n k R).subtype
    have hmon : f ∘ v = fun lam ↦ MvPolynomial.monomial (partitionLEEquivWeight n k lam).1 1 := by
      ext lam
      dsimp [f, v]
      have heq : (⟨MvPolynomial.esymmPart (Fin n) R lam.1,
            esymmPart_isSymmetric n k R lam.1⟩ :
            MvPolynomial.symmetricSubalgebra (Fin n) R) =
          equiv (MvPolynomial.monomial (partitionLEEquivWeight n k lam).1 1) := by
        apply Subtype.ext
        exact (esymmAlgHom_monomial_eq_esymmPart n k R lam).symm
      rw [heq]
      simp [equiv.symm_apply_apply]
    have hli_mon : LinearIndependent R (f ∘ v) := by
      rw [hmon]
      have hinj : Function.Injective (fun lam : PartitionLE n k ↦
          (partitionLEEquivWeight n k lam).1) :=
        Subtype.coe_injective.comp (partitionLEEquivWeight n k).injective
      have hbm : LinearIndependent R (fun s : Fin n →₀ ℕ ↦ MvPolynomial.monomial s (1 : R)) := by
        rw [← MvPolynomial.coe_basisMonomials]
        exact (MvPolynomial.basisMonomials (Fin n) R).linearIndependent
      exact hbm.comp _ hinj
    exact LinearIndependent.of_comp f hli_mon
  have hv_sp : ⊤ ≤ Submodule.span R (Set.range v) := by
    intro p _
    let q : MvPolynomial (Fin n) R := equiv.symm p.1
    have hp_hom : (equiv q).1.IsHomogeneous k := by
      simpa [q, equiv.apply_symm_apply] using (mem_esymmPartHomogeneousSubmodule_iff p.1).mp p.2
    have hcomp : MvPolynomial.homogeneousComponent k (equiv q).1 = (equiv q).1 :=
      MvPolynomial.homogeneousComponent_eq_self hp_hom
    have hcomp_sum : MvPolynomial.homogeneousComponent k (equiv q).1 =
        (equiv (∑ s ∈ q.support with (∑ i : Fin n, (i.1 + 1) * s i) = k,
          MvPolynomial.monomial s (q.coeff s))).1 := by
      conv_lhs => rw [q.as_sum]
      rw [map_sum, AddSubmonoidClass.coe_finsetSum, map_sum, map_sum,
        AddSubmonoidClass.coe_finsetSum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hhom := isHomogeneous_esymmAlgHomMonomial n R s (q.coeff s)
      change MvPolynomial.homogeneousComponent k
          (MvPolynomial.esymmAlgHom (Fin n) R n (MvPolynomial.monomial s (q.coeff s))).1 =
        if (∑ i : Fin n, (i.1 + 1) * s i) = k then
          (MvPolynomial.esymmAlgHom (Fin n) R n (MvPolynomial.monomial s (q.coeff s))).1 else 0
      rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hhom)]
      simp only [eq_comm]
    have hq_eq : q = ∑ s ∈ q.support with (∑ i : Fin n, (i.1 + 1) * s i) = k,
        MvPolynomial.monomial s (q.coeff s) :=
      equiv.injective (Subtype.ext (hcomp.symm.trans hcomp_sum))
    have hp_eq : p.1 = equiv q := (equiv.apply_symm_apply p.1).symm
    let F := q.support.filter (fun s ↦ (∑ i : Fin n, (i.1 + 1) * s i) = k)
    let term : (Fin n →₀ ℕ) → esymmPartHomogeneousSubmodule n k R := fun s ↦
      if hs : (∑ i : Fin n, (i.1 + 1) * s i) = k then
        q.coeff s • v ((partitionLEEquivWeight n k).symm ⟨s, hs⟩)
      else 0
    have hp_sum : p = ∑ s ∈ F, term s := by
      apply Subtype.ext
      apply Subtype.ext
      rw [hp_eq, hq_eq, map_sum, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum,
        AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_wt : (∑ i : Fin n, (i.1 + 1) * s i) = k := (Finset.mem_filter.mp hs).2
      dsimp [term]
      simp only [hs_wt, ↓reduceDIte]
      have hmon_smul : MvPolynomial.monomial s (q.coeff s) =
          q.coeff s • MvPolynomial.monomial s (1 : R) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      have hlam :
          (partitionLEEquivWeight n k ((partitionLEEquivWeight n k).symm ⟨s, hs_wt⟩)).1 = s :=
        congrArg Subtype.val ((partitionLEEquivWeight n k).apply_symm_apply ⟨s, hs_wt⟩)
      have hv_eq := esymmAlgHom_monomial_eq_esymmPart n k R
        ((partitionLEEquivWeight n k).symm ⟨s, hs_wt⟩)
      rw [hlam] at hv_eq
      rw [hmon_smul, map_smul]
      simp only [SetLike.val_smul]
      dsimp [v, equiv]
      rw [MvPolynomial.esymmAlgEquiv_apply, hv_eq]
    rw [hp_sum]
    refine Submodule.sum_mem _ fun s _ ↦ ?_
    dsimp [term]
    split_ifs with hs
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · exact Submodule.zero_mem _
  exact Module.Basis.mk hv_li hv_sp

theorem esymmPart_basis_apply (n k : ℕ) (R : Type*) [CommRing R] (lam : PartitionLE n k) :
    (esymmPart_basis n k R lam).1.1 = MvPolynomial.esymmPart (Fin n) R lam.1 := by
  dsimp [esymmPart_basis]
  rw [Module.Basis.mk_apply]

/-- The $R$-algebra of $S_n$-symmetric polynomials is generated by $e_1, \dots, e_n$. -/
theorem symmetricSubalgebra_eq_adjoin_esymm (n : ℕ) (R : Type*) [CommRing R] :
    (⊤ : Subalgebra R (MvPolynomial.symmetricSubalgebra (Fin n) R)) =
      Algebra.adjoin R (Set.range (fun h : Fin n ↦
        (⟨MvPolynomial.esymm (Fin n) R (h.1 + 1), MvPolynomial.esymm_isSymmetric _ _ _⟩ :
          MvPolynomial.symmetricSubalgebra (Fin n) R))) := by
  symm
  refine eq_top_iff.mpr fun p hp ↦ ?_
  clear hp
  obtain ⟨q, rfl⟩ := (MvPolynomial.esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).surjective p
  change MvPolynomial.esymmAlgHom (Fin n) R n q ∈ _
  induction q using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | add a b ha hb =>
    rw [map_add]
    exact Subalgebra.add_mem _ ha hb
  | mul_X a i ha =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ ha (Algebra.subset_adjoin ⟨i, Subtype.ext ?_⟩)
    rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_X]

end FactABasis

end Papers.arxiv_2608_18139

end
