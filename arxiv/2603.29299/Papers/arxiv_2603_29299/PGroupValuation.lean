module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan McCulloch, "An answer regarding
   automorphisms of finite abelian groups", arXiv:2603.29299, https://arxiv.org/abs/2603.29299,
   DOI: https://doi.org/10.1142/s0219498828500077. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteAbelian.HillarRhea
public import Mathlib.Data.Nat.PadicValNat

import PaperLib.GroupTheory.FiniteAbelian.AutomorphismBound
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Automorphism Order Formula and $p$-Adic Valuation for Finite Abelian $p$-Groups

Bridges between multiplicative and additive finite abelian groups, primary-component factorization
of $|\mathrm{Aut}(G)|/|G|$, the Hillar--Rhea cardinality formula, canonical block-multiplicity
normal form for finite abelian $p$-groups, and the exact $p$-adic valuation of $|\mathrm{Aut}(G)|$.

## Main declarations

- **Group bridges & primary factorization**: `natCard_mulAut_eq_natCard_addAut_additive`,
  `addAut_div_card_congr`, `mulAut_div_card_congr`, `mulAut_div_card_prod_of_coprime`,
  `mulAut_div_card_eq_prod_primaryComponent`.
- **Hillar--Rhea formula**: `hillarRheaMaxIdx_eq_succ_max'`, `hillarRheaMinIdx_eq_succ_min'`,
  `card_addAut_of_addEquiv_pi_zmod_prime_pow`, `card_mulAut_of_mulEquiv_pi_zmod_prime_pow`.
- **Block normal form & exact $p$-adic valuation**: `sigmaFinEquivFin`, `blockExponents`,
  `hillarRheaD`, `hillarRheaC`, `hillarRheaValExp`, `factorization_card_addAut_block`,
  `padicValNat_card_addAut_block`, `largest_pow_dvd_card_mulAut_block`,
  `exists_block_normalForm_of_isAddPGroup`, `natCard_block`,
  `exists_block_normalForm_of_isPGroup`.

## Source correspondence

`An_Answer.tex` (`arXiv:2603.29299`):
- Section 2: `card_addAut_of_addEquiv_pi_zmod_prime_pow`,
  `card_mulAut_of_mulEquiv_pi_zmod_prime_pow`, `hillarRheaMaxIdx_eq_succ_max'`,
  `hillarRheaMinIdx_eq_succ_min'`.
- Section 2: `hillarRheaD`, `hillarRheaC`, `hillarRheaValExp`,
  `factorization_card_addAut_block`, `padicValNat_card_addAut_block`,
  `largest_pow_dvd_card_mulAut_block`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_29299

/-! ### 1. Bridges between `CommGroup` and `AddCommGroup`, and primary factorization -/

section Bridges

/-- Cardinality of `MulAut G` equals cardinality of `AddAut (Additive G)`. -/
theorem natCard_mulAut_eq_natCard_addAut_additive (G : Type*) [Group G] :
    Nat.card (MulAut G) = Nat.card (AddAut (Additive G)) := by
  refine Nat.card_congr ?_
  exact ((AddAutAdditive G).toEquiv.trans Additive.toMul).symm

/-- Cardinality of `Additive G` equals cardinality of `G`. -/
private lemma natCard_additive (G : Type*) :
    Nat.card (Additive G) = Nat.card G :=
  Nat.card_congr Additive.toMul

/-- Congruence invariance of $|\mathrm{AddAut}(A)|/|A|$ under additive isomorphism. -/
theorem addAut_div_card_congr {A B : Type*} [AddGroup A] [AddGroup B] (e : A ≃+ B) :
    (Nat.card (AddAut A) : ℚ) / Nat.card A =
      (Nat.card (AddAut B) : ℚ) / Nat.card B := by
  rw [Nat.card_congr e.toEquiv, Nat.card_congr (AddAut.congr e).toEquiv]

/-- Congruence invariance of $|\mathrm{MulAut}(G)|/|G|$ under multiplicative isomorphism. -/
theorem mulAut_div_card_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (Nat.card (MulAut G) : ℚ) / Nat.card G =
      (Nat.card (MulAut H) : ℚ) / Nat.card H := by
  rw [Nat.card_congr e.toEquiv, Nat.card_congr (MulAut.congr e).toEquiv]

/-- Ratio $|\mathrm{Aut}(G)|/|G|$ agrees with $|\mathrm{AddAut}(\mathrm{Additive}\,G)|/|G|$ in
$\mathbb{Q}$. -/
theorem mulAut_div_card_eq_addAut_div_card (G : Type*) [Group G] :
    (Nat.card (MulAut G) : ℚ) / Nat.card G =
      (Nat.card (AddAut (Additive G)) : ℚ) / Nat.card (Additive G) := by
  rw [natCard_mulAut_eq_natCard_addAut_additive, natCard_additive]

/-- `Additive G` is an additive $p$-group if and only if `G` is a multiplicative $p$-group. -/
theorem isAddPGroup_additive_iff {p : ℕ} {G : Type*} [Group G] :
    IsAddPGroup p (Additive G) ↔ IsPGroup p G :=
  Iff.rfl

/-- Canonical additive equivalence between `Additive (CommGroup.primaryComponent G p)` and
`AddCommGroup.primaryComponent (Additive G) p`. -/
def additivePrimaryComponentEquiv (G : Type*) [CommGroup G] (p : ℕ) :
    Additive (CommGroup.primaryComponent G p) ≃+ AddCommGroup.primaryComponent (Additive G) p where
  toFun x := ⟨Additive.ofMul x.toMul.1, x.toMul.2⟩
  invFun y := Additive.ofMul ⟨y.1.toMul, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Multiplicativity of $|\mathrm{AddAut}(A)|/|A|$ across coprime direct products. -/
theorem addAut_div_card_prod_of_coprime {A B : Type*} [AddGroup A] [AddGroup B]
    (hcop : Nat.Coprime (Nat.card A) (Nat.card B)) :
    (Nat.card (AddAut (A × B)) : ℚ) / Nat.card (A × B) =
      ((Nat.card (AddAut A) : ℚ) / Nat.card A) *
        ((Nat.card (AddAut B) : ℚ) / Nat.card B) := by
  rw [AddAut.card_prod_of_coprime hcop, Nat.card_prod]
  push_cast
  ring

/-- Multiplicativity of $|\mathrm{MulAut}(G)|/|G|$ across coprime direct products. -/
theorem mulAut_div_card_prod_of_coprime {G H : Type*} [Group G] [Group H]
    (hcop : Nat.Coprime (Nat.card G) (Nat.card H)) :
    (Nat.card (MulAut (G × H)) : ℚ) / Nat.card (G × H) =
      ((Nat.card (MulAut G) : ℚ) / Nat.card G) *
        ((Nat.card (MulAut H) : ℚ) / Nat.card H) := by
  rw [MulAut.card_prod_of_coprime hcop, Nat.card_prod]
  push_cast
  ring

/-- Primary-component factorization of $|\mathrm{AddAut}(A)|/|A|$ for a finite abelian group
$A$. -/
theorem addAut_div_card_eq_prod_primaryComponent (A : Type*) [AddCommGroup A] [Finite A] :
    (Nat.card (AddAut A) : ℚ) / Nat.card A =
      ∏ p ∈ (Nat.card A).primeFactors,
        ((Nat.card (AddAut (AddCommGroup.primaryComponent A p)) : ℚ) /
          Nat.card (AddCommGroup.primaryComponent A p)) := by
  have haut : Nat.card (AddAut A) =
      ∏ p ∈ (Nat.card A).primeFactors,
        Nat.card (AddAut (AddCommGroup.primaryComponent A p)) :=
    AddCommGroup.card_addAut_eq_prod_primaryComponent A
  have hcard : Nat.card A =
      ∏ p ∈ (Nat.card A).primeFactors,
        Nat.card (AddCommGroup.primaryComponent A p) := by
    let decomp := TauCeti.AddCommGroup.primaryDecomposition A
    calc Nat.card A
        = Nat.card (∀ p : (Nat.card A).primeFactors, AddCommGroup.primaryComponent A p.1) :=
          Nat.card_congr decomp.symm.toEquiv
      _ = ∏ p : (Nat.card A).primeFactors, Nat.card (AddCommGroup.primaryComponent A p.1) :=
          Nat.card_pi
      _ = ∏ p ∈ (Nat.card A).primeFactors, Nat.card (AddCommGroup.primaryComponent A p) :=
          Finset.prod_coe_sort (Nat.card A).primeFactors
            (fun p ↦ Nat.card (AddCommGroup.primaryComponent A p))
  rw [haut]
  nth_rw 2 [hcard]
  push_cast
  rw [Finset.prod_div_distrib]

/-- Primary-component factorization of $|\mathrm{MulAut}(G)|/|G|$ for a finite abelian group
$G$. -/
theorem mulAut_div_card_eq_prod_primaryComponent (G : Type*) [CommGroup G] [Finite G] :
    (Nat.card (MulAut G) : ℚ) / Nat.card G =
      ∏ p ∈ (Nat.card G).primeFactors,
        ((Nat.card (MulAut (CommGroup.primaryComponent G p)) : ℚ) /
          Nat.card (CommGroup.primaryComponent G p)) := by
  rw [mulAut_div_card_eq_addAut_div_card, addAut_div_card_eq_prod_primaryComponent,
    natCard_additive]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  let e := additivePrimaryComponentEquiv G p
  rw [mulAut_div_card_eq_addAut_div_card, Nat.card_congr e.toEquiv,
    Nat.card_congr (AddAut.congr e).toEquiv]

/-- Every prime factor $p$ of $|A|$ gives a nontrivial $p$-primary component $A_{(p)}$. -/
theorem nontrivial_addPrimaryComponent_of_mem_primeFactors {A : Type*} [AddCommGroup A] [Finite A]
    {p : ℕ} (hp : p ∈ (Nat.card A).primeFactors) :
    Nontrivial (AddCommGroup.primaryComponent A p) := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hcard : Nat.card (AddCommGroup.primaryComponent A p) = p ^ (Nat.card A).factorization p :=
    TauCeti.AddCommGroup.natCard_primaryComponent A hp_prime
  have hpos : 0 < (Nat.card A).factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp_prime Nat.card_pos.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hgt : 1 < Nat.card (AddCommGroup.primaryComponent A p) := by
    rw [hcard]
    exact one_lt_pow₀ hp_prime.one_lt hpos.ne'
  exact Finite.one_lt_card_iff_nontrivial.mp hgt

/-- Every prime factor $p$ of $|G|$ gives a nontrivial $p$-primary component $G_{(p)}$. -/
theorem nontrivial_primaryComponent_of_mem_primeFactors {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p ∈ (Nat.card G).primeFactors) :
    Nontrivial (CommGroup.primaryComponent G p) := by
  have hp_add : p ∈ (Nat.card (Additive G)).primeFactors := by rwa [natCard_additive]
  have hnt := nontrivial_addPrimaryComponent_of_mem_primeFactors hp_add
  exact @Equiv.nontrivial _ _
    ((additivePrimaryComponentEquiv G p).symm.toEquiv.trans Additive.toMul) hnt

end Bridges

/-! ### 2. Hillar--Rhea formula and block-index characterization -/

section HillarRheaFormula

/-- For monotone $e : \mathrm{Fin}\,n \to \mathbb{N}$, `AddCommGroup.hillarRheaMaxIdx e r` equals
$1 + \max\{s \mid e_s = e_r\}$, matching the 1-based index $d_r = \max\{s : e_s = e_r\}$. -/
theorem hillarRheaMaxIdx_eq_succ_max' {n : ℕ} {e : Fin n → ℕ} (he : Monotone e) (r : Fin n) :
    AddCommGroup.hillarRheaMaxIdx e r =
      ((Finset.univ.filter fun s : Fin n ↦ e s = e r).max'
        ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩).1 + 1 := by
  set S : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ e s = e r
  have hS_ne : S.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩
  set m : Fin n := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  have hm_eq : e m = e r := (Finset.mem_filter.mp hm_mem).2
  have hlt : m.1 < AddCommGroup.hillarRheaMaxIdx e r :=
    (AddCommGroup.lt_hillarRheaMaxIdx_iff_of_monotone he r m).mpr hm_eq.le
  have hle : AddCommGroup.hillarRheaMaxIdx e r ≤ m.1 + 1 := by
    by_contra! hgt
    have hlt_n : m.1 + 1 < n := lt_of_lt_of_le hgt (AddCommGroup.hillarRheaMaxIdx_le e r)
    let m1 : Fin n := ⟨m.1 + 1, hlt_n⟩
    have hm1_lt : m1.1 < AddCommGroup.hillarRheaMaxIdx e r := hgt
    have hm1_le : e m1 ≤ e r :=
      (AddCommGroup.lt_hillarRheaMaxIdx_iff_of_monotone he r m1).mp hm1_lt
    have hr_le : e r ≤ e m1 := hm_eq ▸ he (Fin.le_def.mpr (Nat.le_succ m.1))
    have hm1_mem : m1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m1, le_antisymm hm1_le hr_le⟩
    have hm1_le_m : m1 ≤ m := Finset.le_max' S m1 hm1_mem
    exact Nat.not_succ_le_self m.1 (Fin.le_def.mp hm1_le_m)
  omega

/-- For monotone $e : \mathrm{Fin}\,n \to \mathbb{N}$, `AddCommGroup.hillarRheaMinIdx e r` equals
$1 + \min\{s \mid e_s = e_r\}$, matching the 1-based index $c_r = \min\{s : e_s = e_r\}$. -/
theorem hillarRheaMinIdx_eq_succ_min' {n : ℕ} {e : Fin n → ℕ} (he : Monotone e) (r : Fin n) :
    AddCommGroup.hillarRheaMinIdx e r =
      ((Finset.univ.filter fun s : Fin n ↦ e s = e r).min'
        ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩).1 + 1 := by
  set S : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ e s = e r
  have hS_ne : S.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩
  set m : Fin n := S.min' hS_ne
  have hm_mem : m ∈ S := Finset.min'_mem S hS_ne
  have hm_eq : e m = e r := (Finset.mem_filter.mp hm_mem).2
  have hle : AddCommGroup.hillarRheaMinIdx e r ≤ m.1 + 1 :=
    (AddCommGroup.hillarRheaMinIdx_le_add_one_iff_of_monotone he r m).mpr hm_eq.ge
  have hge : m.1 + 1 ≤ AddCommGroup.hillarRheaMinIdx e r := by
    by_contra! hlt
    have hm_pos : 0 < m.1 := by
      have := AddCommGroup.one_le_hillarRheaMinIdx e r
      omega
    let m0 : Fin n := ⟨m.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) m.2⟩
    have hm0_le : AddCommGroup.hillarRheaMinIdx e r ≤ m0.1 + 1 := by
      change AddCommGroup.hillarRheaMinIdx e r ≤ m.1 - 1 + 1
      omega
    have hr_le : e r ≤ e m0 :=
      (AddCommGroup.hillarRheaMinIdx_le_add_one_iff_of_monotone he r m0).mp hm0_le
    have hm0_le_r : e m0 ≤ e r := hm_eq ▸ he (Fin.le_def.mpr (Nat.sub_le _ _))
    have hm0_mem : m0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ m0, le_antisymm hm0_le_r hr_le⟩
    have hm_le_m0 : m ≤ m0 := Finset.min'_le S m0 hm0_mem
    have hm0_lt_m : m0.1 < m.1 := Nat.sub_lt hm_pos Nat.one_pos
    exact (not_le_of_gt hm0_lt_m) (Fin.le_def.mp hm_le_m0)
  omega

/-- Hillar--Rhea automorphism order formula for any additive finite abelian $p$-group
$A \simeq_+ \prod_{k=0}^{n-1} \mathbb{Z}/p^{e_k}\mathbb{Z}$ with $1 \le e_0 \le \cdots \le
e_{n-1}$. -/
theorem card_addAut_of_addEquiv_pi_zmod_prime_pow {A : Type*} [AddCommGroup A]
    {p n : ℕ} (hp : p.Prime) {e : Fin n → ℕ} (he : Monotone e) (hpos : ∀ k, 1 ≤ e k)
    (iso : A ≃+ ∀ k : Fin n, ZMod (p ^ e k)) :
    Nat.card (AddAut A) =
      (∏ k : Fin n, (p ^ AddCommGroup.hillarRheaMaxIdx e k - p ^ k.1)) *
        (∏ j : Fin n, (p ^ e j) ^ (n - AddCommGroup.hillarRheaMaxIdx e j)) *
        (∏ i : Fin n, (p ^ (e i - 1)) ^ (n + 1 - AddCommGroup.hillarRheaMinIdx e i)) := by
  rw [Nat.card_congr (AddAut.congr iso).toEquiv,
    AddCommGroup.card_addAut_pi_zmod_prime_pow_hillarRhea hp he hpos]
  simp_rw [← pow_mul]

/-- Hillar--Rhea automorphism order formula for any multiplicative finite abelian $p$-group
$G \simeq_* \prod_{k=0}^{n-1} \mathrm{Multiplicative}(\mathbb{Z}/p^{e_k}\mathbb{Z})$ with
$1 \le e_0 \le \cdots \le e_{n-1}$. -/
theorem card_mulAut_of_mulEquiv_pi_zmod_prime_pow {G : Type*} [CommGroup G]
    {p n : ℕ} (hp : p.Prime) {e : Fin n → ℕ} (he : Monotone e) (hpos : ∀ k, 1 ≤ e k)
    (iso : G ≃* ∀ k : Fin n, Multiplicative (ZMod (p ^ e k))) :
    Nat.card (MulAut G) =
      (∏ k : Fin n, (p ^ AddCommGroup.hillarRheaMaxIdx e k - p ^ k.1)) *
        (∏ j : Fin n, (p ^ e j) ^ (n - AddCommGroup.hillarRheaMaxIdx e j)) *
        (∏ i : Fin n, (p ^ (e i - 1)) ^ (n + 1 - AddCommGroup.hillarRheaMinIdx e i)) := by
  let addIso : Additive G ≃+ ∀ k : Fin n, ZMod (p ^ e k) :=
    iso.toAdditive.trans (MulEquiv.piMultiplicative fun k : Fin n ↦ ZMod (p ^ e k)).toAdditive.symm
  rw [natCard_mulAut_eq_natCard_addAut_additive]
  exact card_addAut_of_addEquiv_pi_zmod_prime_pow hp he hpos addIso

end HillarRheaFormula

/-! ### 3. Block-multiplicity normal form and exact $p$-adic valuation -/

section BlockValuation

/-- Canonical flattening equivalence $(\Sigma j : \mathrm{Fin}\,m,\, \mathrm{Fin}\,(k_j)) \simeq
\mathrm{Fin}\,(\sum_j k_j)$ preserving the lexicographic block order. -/
def sigmaFinEquivFin : {m : ℕ} → (k : Fin m → ℕ) → (Σ j : Fin m, Fin (k j)) ≃ Fin (∑ j : Fin m, k j)
  | 0, _ =>
    { toFun := fun x ↦ x.1.elim0
      invFun := fun x ↦ Fin.elim0 (by simpa using x)
      left_inv := fun x ↦ x.1.elim0
      right_inv := fun x ↦ Fin.elim0 (by simpa using x) }
  | m + 1, k =>
    let ePrev := sigmaFinEquivFin (fun j : Fin m ↦ k j.castSucc)
    let split : (Σ j : Fin (m + 1), Fin (k j)) ≃
        (Σ j : Fin m, Fin (k j.castSucc)) ⊕ Fin (k (Fin.last m)) :=
      { toFun := fun x ↦
          Fin.lastCases (fun i ↦ Sum.inr i) (fun j i ↦ Sum.inl ⟨j, i⟩) x.1 x.2
        invFun := Sum.elim (fun x ↦ ⟨x.1.castSucc, x.2⟩) (fun i ↦ ⟨Fin.last m, i⟩)
        left_inv := by
          rintro ⟨j, i⟩
          refine Fin.lastCases ?_ ?_ j i <;> intro <;> simp
        right_inv := by
          rintro (⟨j, i⟩ | i) <;> simp }
    let sumEq : Fin ((∑ j : Fin m, k j.castSucc) + k (Fin.last m)) ≃
        Fin (∑ j : Fin (m + 1), k j) :=
      { toFun := Fin.cast (Fin.sum_univ_castSucc k).symm
        invFun := Fin.cast (Fin.sum_univ_castSucc k)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    split.trans ((ePrev.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans sumEq))

/-- Value formula for `sigmaFinEquivFin`: index at `⟨j, i⟩` equals the prefix block sum plus
`i`. -/
theorem sigmaFinEquivFin_val {m : ℕ} (k : Fin m → ℕ) (j : Fin m) (i : Fin (k j)) :
    (sigmaFinEquivFin k ⟨j, i⟩).1 = (∑ r ∈ Finset.Iio j, k r) + i.1 := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    refine Fin.lastCases ?_ ?_ j i
    · intro i
      have hIio : Finset.Iio (Fin.last m) = Finset.univ.map Fin.castSuccEmb := by
        ext r
        simp only [Finset.mem_Iio, Finset.mem_map, Finset.mem_univ, Fin.coe_castSuccEmb,
          true_and]
        exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, Fin.ext rfl⟩, fun ⟨s, hs⟩ ↦ hs ▸ s.isLt⟩
      rw [hIio, Finset.sum_map]
      simp [sigmaFinEquivFin]
    · intro j i
      have hIio : Finset.Iio j.castSucc = (Finset.Iio j).map Fin.castSuccEmb := by
        ext r
        simp only [Finset.mem_Iio, Finset.mem_map, Fin.coe_castSuccEmb]
        exact ⟨fun hr ↦ ⟨⟨r.1, lt_trans (Fin.lt_def.mp hr) j.isLt⟩, hr, Fin.ext rfl⟩,
          fun ⟨s, hs, hsr⟩ ↦ hsr ▸ hs⟩
      rw [hIio, Finset.sum_map]
      have hstep : (sigmaFinEquivFin k ⟨j.castSucc, i⟩).1 =
          (sigmaFinEquivFin (fun r : Fin m ↦ k r.castSucc) ⟨j, i⟩).1 := by
        simp [sigmaFinEquivFin]
      rw [hstep]
      exact ih (fun r : Fin m ↦ k r.castSucc) j i

/-- Order monotonicity of `sigmaFinEquivFin` in the lexicographic block order. -/
theorem sigmaFinEquivFin_mono_lex {m : ℕ} (k : Fin m → ℕ)
    {j₁ j₂ : Fin m} {i₁ : Fin (k j₁)} {i₂ : Fin (k j₂)} (hj : j₁ < j₂) :
    sigmaFinEquivFin k ⟨j₁, i₁⟩ < sigmaFinEquivFin k ⟨j₂, i₂⟩ := by
  rw [Fin.lt_def, sigmaFinEquivFin_val, sigmaFinEquivFin_val]
  have hsub : Finset.Iio j₁ ⊆ (Finset.Iio j₂).erase j₁ := fun r hr ↦
    Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_Iio.mp hr),
      Finset.mem_Iio.mpr (lt_trans (Finset.mem_Iio.mp hr) hj)⟩
  have hle : ∑ r ∈ Finset.Iio j₁, k r ≤ ∑ r ∈ (Finset.Iio j₂).erase j₁, k r :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
  have hsplit := Finset.add_sum_erase (Finset.Iio j₂) k (Finset.mem_Iio.mpr hj)
  have hi₁ : i₁.1 < k j₁ := i₁.isLt
  omega

/-- Flattened exponent tuple obtained by repeating each `e j` with multiplicity `k j`. -/
def blockExponents {m : ℕ} (e k : Fin m → ℕ) : Fin (∑ j : Fin m, k j) → ℕ :=
  fun u ↦ e ((sigmaFinEquivFin k).symm u).1

/-- Definitional unfolding of `blockExponents`. -/
theorem blockExponents_def {m : ℕ} (e k : Fin m → ℕ) :
    blockExponents e k = fun u ↦ e ((sigmaFinEquivFin k).symm u).1 := (rfl)

/-- Evaluation of `blockExponents` on `sigmaFinEquivFin k ⟨j, i⟩`. -/
@[simp]
theorem blockExponents_apply_sigma {m : ℕ} (e k : Fin m → ℕ) (j : Fin m) (i : Fin (k j)) :
    blockExponents e k (sigmaFinEquivFin k ⟨j, i⟩) = e j := by
  simp [blockExponents_def]

/-- Whenever `e` is monotone, the flattened tuple `blockExponents e k` is monotone. -/
theorem blockExponents_monotone {m : ℕ} {e k : Fin m → ℕ} (he : Monotone e) :
    Monotone (blockExponents e k) := by
  intro u v huv
  have huv' : (sigmaFinEquivFin k) ((sigmaFinEquivFin k).symm u) ≤
      (sigmaFinEquivFin k) ((sigmaFinEquivFin k).symm v) := by simpa using huv
  set su := (sigmaFinEquivFin k).symm u
  set sv := (sigmaFinEquivFin k).symm v
  change e su.1 ≤ e sv.1
  rcases le_or_gt su.1 sv.1 with h | h
  · exact he h
  · exact absurd (sigmaFinEquivFin_mono_lex k h) (not_lt_of_ge huv')

/-- Lower-block exponent shift $d = \sum_{j=1}^{m-1} (e_j k_j \sum_{i=j+1}^m k_i)$. -/
def hillarRheaD {m : ℕ} (e k : Fin m → ℕ) : ℕ :=
  ∑ j : Fin m, e j * k j * ∑ i : Fin m, if j < i then k i else 0

/-- Definitional unfolding of `hillarRheaD`. -/
theorem hillarRheaD_def {m : ℕ} (e k : Fin m → ℕ) :
    hillarRheaD e k = ∑ j : Fin m, e j * k j * ∑ i : Fin m, if j < i then k i else 0 := (rfl)

/-- Upper-block exponent shift $c = \sum_{j=1}^m ((e_j - 1) k_j \sum_{i=j}^m k_i)$. -/
def hillarRheaC {m : ℕ} (e k : Fin m → ℕ) : ℕ :=
  ∑ j : Fin m, (e j - 1) * k j * ∑ i : Fin m, if j ≤ i then k i else 0

/-- Definitional unfolding of `hillarRheaC`. -/
theorem hillarRheaC_def {m : ℕ} (e k : Fin m → ℕ) :
    hillarRheaC e k = ∑ j : Fin m, (e j - 1) * k j * ∑ i : Fin m, if j ≤ i then k i else 0 :=
  (rfl)

/-- Combined $p$-adic valuation exponent $((n - 1) n / 2) + d + c$. -/
def hillarRheaValExp {m : ℕ} (e k : Fin m → ℕ) : ℕ :=
  ((∑ j : Fin m, k j) - 1) * (∑ j : Fin m, k j) / 2 + hillarRheaD e k + hillarRheaC e k

/-- Definitional unfolding of `hillarRheaValExp`. -/
theorem hillarRheaValExp_def {m : ℕ} (e k : Fin m → ℕ) :
    hillarRheaValExp e k =
      ((∑ j : Fin m, k j) - 1) * (∑ j : Fin m, k j) / 2 +
        hillarRheaD e k + hillarRheaC e k := (rfl)

private lemma card_filter_lt_blockExponents {m : ℕ} {e k : Fin m → ℕ} (he : StrictMono e)
    (j : Fin m) :
    (Finset.univ.filter fun u : Fin (∑ r : Fin m, k r) ↦ e j < blockExponents e k u).card =
      ∑ i : Fin m, if j < i then k i else 0 := by
  let σ := sigmaFinEquivFin k
  have h1 : (Finset.univ.filter fun u ↦ e j < blockExponents e k u).card =
      (Finset.univ.filter fun x : Σ i : Fin m, Fin (k i) ↦ j < x.1).card := by
    refine Finset.card_bij (fun u _ ↦ σ.symm u) (fun u hu ↦ ?_)
      (fun u₁ _ u₂ _ h ↦ σ.symm.injective h) (fun x hx ↦ ⟨σ x, ?_, by simp⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockExponents_def] at hu ⊢
      exact he.lt_iff_lt.mp hu
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockExponents_def] at hx ⊢
      dsimp only [σ]
      rw [Equiv.symm_apply_apply]
      exact he.lt_iff_lt.mpr hx
  rw [h1]
  have hsigma : (Finset.univ.filter fun x : Σ i : Fin m, Fin (k i) ↦ j < x.1).card =
      ∑ x : Σ i : Fin m, Fin (k i), if j < x.1 then 1 else 0 := by
    rw [Finset.card_filter]
  rw [hsigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hji : j < i <;> simp [hji]

private lemma card_filter_le_blockExponents {m : ℕ} {e k : Fin m → ℕ} (he : StrictMono e)
    (j : Fin m) :
    (Finset.univ.filter fun u : Fin (∑ r : Fin m, k r) ↦ e j ≤ blockExponents e k u).card =
      ∑ i : Fin m, if j ≤ i then k i else 0 := by
  let σ := sigmaFinEquivFin k
  have h1 : (Finset.univ.filter fun u ↦ e j ≤ blockExponents e k u).card =
      (Finset.univ.filter fun x : Σ i : Fin m, Fin (k i) ↦ j ≤ x.1).card := by
    refine Finset.card_bij (fun u _ ↦ σ.symm u) (fun u hu ↦ ?_)
      (fun u₁ _ u₂ _ h ↦ σ.symm.injective h) (fun x hx ↦ ⟨σ x, ?_, by simp⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockExponents_def] at hu ⊢
      exact he.le_iff_le.mp hu
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockExponents_def] at hx ⊢
      dsimp only [σ]
      rw [Equiv.symm_apply_apply]
      exact he.le_iff_le.mpr hx
  rw [h1]
  have hsigma : (Finset.univ.filter fun x : Σ i : Fin m, Fin (k i) ↦ j ≤ x.1).card =
      ∑ x : Σ i : Fin m, Fin (k i), if j ≤ x.1 then 1 else 0 := by
    rw [Finset.card_filter]
  rw [hsigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hji : j ≤ i <;> simp [hji]

private lemma sum_sub_hillarRheaMaxIdx_blockExponents {m : ℕ} {e k : Fin m → ℕ}
    (he : StrictMono e) :
    (∑ u : Fin (∑ r : Fin m, k r),
        blockExponents e k u *
          ((∑ r : Fin m, k r) - AddCommGroup.hillarRheaMaxIdx (blockExponents e k) u)) =
      hillarRheaD e k := by
  let σ := sigmaFinEquivFin k
  rw [← Equiv.sum_comp σ, Fintype.sum_sigma, hillarRheaD_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ i : Fin (k j),
      blockExponents e k (σ ⟨j, i⟩) *
          ((∑ r : Fin m, k r) -
            AddCommGroup.hillarRheaMaxIdx (blockExponents e k) (σ ⟨j, i⟩)) =
        e j * ∑ r : Fin m, if j < r then k r else 0 := fun i ↦ by
    rw [blockExponents_apply_sigma, AddCommGroup.sub_hillarRheaMaxIdx_eq_card_filter_lt,
      blockExponents_apply_sigma, card_filter_lt_blockExponents he j]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

private lemma sum_add_one_sub_hillarRheaMinIdx_blockExponents {m : ℕ} {e k : Fin m → ℕ}
    (he : StrictMono e) :
    (∑ u : Fin (∑ r : Fin m, k r),
        (blockExponents e k u - 1) *
          ((∑ r : Fin m, k r) + 1 - AddCommGroup.hillarRheaMinIdx (blockExponents e k) u)) =
      hillarRheaC e k := by
  let σ := sigmaFinEquivFin k
  rw [← Equiv.sum_comp σ, Fintype.sum_sigma, hillarRheaC_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ i : Fin (k j),
      (blockExponents e k (σ ⟨j, i⟩) - 1) *
          ((∑ r : Fin m, k r) + 1 -
            AddCommGroup.hillarRheaMinIdx (blockExponents e k) (σ ⟨j, i⟩)) =
        (e j - 1) * ∑ r : Fin m, if j ≤ r then k r else 0 := fun i ↦ by
    rw [blockExponents_apply_sigma,
      AddCommGroup.add_one_sub_hillarRheaMinIdx_eq_card_filter_le,
      blockExponents_apply_sigma, card_filter_le_blockExponents he j]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

private lemma factorization_prod_sub_pow {p n : ℕ} (hp : p.Prime) {e : Fin n → ℕ}
    (he : Monotone e) :
    (∏ k : Fin n, (p ^ AddCommGroup.hillarRheaMaxIdx e k - p ^ k.1)).factorization p =
      (n - 1) * n / 2 := by
  have hfactor (k : Fin n) :
      p ^ AddCommGroup.hillarRheaMaxIdx e k - p ^ k.1 =
        p ^ k.1 * (p ^ (AddCommGroup.hillarRheaMaxIdx e k - k.1) - 1) := by
    have hle : k.1 ≤ AddCommGroup.hillarRheaMaxIdx e k :=
      le_trans (Nat.le_succ _) (AddCommGroup.le_hillarRheaMaxIdx_of_monotone he k)
    rw [Nat.mul_sub_left_distrib, ← pow_add, Nat.add_sub_cancel' hle, mul_one]
  have hne (k : Fin n) : p ^ AddCommGroup.hillarRheaMaxIdx e k - p ^ k.1 ≠ 0 := by
    have hlt : k.1 < AddCommGroup.hillarRheaMaxIdx e k :=
      AddCommGroup.le_hillarRheaMaxIdx_of_monotone he k
    exact Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_right hp.one_lt hlt)
  have hndvd (k : Fin n) : ¬ p ∣ (p ^ (AddCommGroup.hillarRheaMaxIdx e k - k.1) - 1) := by
    have hpos : 1 ≤ AddCommGroup.hillarRheaMaxIdx e k - k.1 := by
      have hlt : k.1 < AddCommGroup.hillarRheaMaxIdx e k :=
        AddCommGroup.le_hillarRheaMaxIdx_of_monotone he k
      omega
    have hdvd_pow : p ∣ p ^ (AddCommGroup.hillarRheaMaxIdx e k - k.1) := dvd_pow_self p (by omega)
    have hpow_ge : 1 ≤ p ^ (AddCommGroup.hillarRheaMaxIdx e k - k.1) :=
      Nat.one_le_pow _ _ hp.pos
    intro hdvd_sub
    have h1 := (Nat.dvd_add_right hdvd_sub).mp (by rwa [Nat.sub_add_cancel hpow_ge])
    exact hp.not_dvd_one h1
  rw [Nat.factorization_prod (fun k _ ↦ hne k), Finset.sum_apply']
  have hterm (k : Fin n) :
      (p ^ AddCommGroup.hillarRheaMaxIdx e k - p ^ k.1).factorization p = k.1 := by
    have hrem_ne : p ^ (AddCommGroup.hillarRheaMaxIdx e k - k.1) - 1 ≠ 0 := by
      have hlt : k.1 < AddCommGroup.hillarRheaMaxIdx e k :=
        AddCommGroup.le_hillarRheaMaxIdx_of_monotone he k
      exact Nat.sub_ne_zero_of_lt (one_lt_pow₀ hp.one_lt (by omega))
    rw [hfactor k, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hrem_ne,
      Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (hndvd k), add_zero]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) n, Finset.sum_range_id, mul_comm]

/-- Exact $p$-adic factorization of $|\mathrm{AddAut}(\prod_{j=0}^{m-1}
(\mathbb{Z}/p^{e_j}\mathbb{Z})^{k_j})|$ for prime $p$ and strictly increasing positive exponents
$1 \le e_0 < \cdots < e_{m-1}$. -/
theorem factorization_card_addAut_block {p m : ℕ} (hp : p.Prime) {e k : Fin m → ℕ}
    (he : StrictMono e) (hpos : ∀ j, 1 ≤ e j) :
    (Nat.card (AddAut (∀ j : Fin m, Fin (k j) → ZMod (p ^ e j)))).factorization p =
      hillarRheaValExp e k := by
  let n := ∑ j : Fin m, k j
  let eFlat := blockExponents e k
  have heFlat_mono : Monotone eFlat := blockExponents_monotone he.monotone
  have heFlat_pos : ∀ u, 1 ≤ eFlat u := fun u ↦ hpos ((sigmaFinEquivFin k).symm u).1
  let curry : (∀ j : Fin m, Fin (k j) → ZMod (p ^ e j)) ≃+
      ∀ x : Σ j : Fin m, Fin (k j), ZMod (p ^ e x.1) :=
    { toFun := fun f x ↦ f x.1 x.2
      invFun := fun g j i ↦ g ⟨j, i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let reidx : (∀ x : Σ j : Fin m, Fin (k j), ZMod (p ^ e x.1)) ≃+
      ∀ u : Fin n, ZMod (p ^ eFlat u) :=
    (RingEquiv.piCongrLeft' (fun x : Σ j : Fin m, Fin (k j) ↦ ZMod (p ^ e x.1))
      (sigmaFinEquivFin k)).toAddEquiv
  let iso : (∀ j : Fin m, Fin (k j) → ZMod (p ^ e j)) ≃+ ∀ u : Fin n, ZMod (p ^ eFlat u) :=
    curry.trans reidx
  rw [Nat.card_congr (AddAut.congr iso).toEquiv,
    AddCommGroup.card_addAut_pi_zmod_prime_pow_hillarRhea hp heFlat_mono heFlat_pos]
  have h1_ne : (∏ u : Fin n, (p ^ AddCommGroup.hillarRheaMaxIdx eFlat u - p ^ u.1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun u _ ↦ ?_
    have hlt := AddCommGroup.le_hillarRheaMaxIdx_of_monotone heFlat_mono u
    exact Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_right hp.one_lt hlt)
  have h2_ne : (∏ j : Fin n, p ^ (eFlat j * (n - AddCommGroup.hillarRheaMaxIdx eFlat j))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ hp.ne_zero
  have h3_ne :
      (∏ i : Fin n, p ^ ((eFlat i - 1) * (n + 1 - AddCommGroup.hillarRheaMinIdx eFlat i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ hp.ne_zero
  rw [Nat.factorization_mul (Nat.mul_ne_zero h1_ne h2_ne) h3_ne,
    Nat.factorization_mul h1_ne h2_ne, Finsupp.add_apply, Finsupp.add_apply,
    factorization_prod_sub_pow hp heFlat_mono,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    hp.factorization_pow, hp.factorization_pow, Finsupp.single_eq_same, Finsupp.single_eq_same,
    sum_sub_hillarRheaMaxIdx_blockExponents he,
    sum_add_one_sub_hillarRheaMinIdx_blockExponents he,
    hillarRheaValExp_def]

/-- Exact `padicValNat` exponent formula for additive block-multiplicity products. -/
theorem padicValNat_card_addAut_block {p m : ℕ} (hp : p.Prime) {e k : Fin m → ℕ}
    (he : StrictMono e) (hpos : ∀ j, 1 ≤ e j) :
    padicValNat p (Nat.card (AddAut (∀ j : Fin m, Fin (k j) → ZMod (p ^ e j)))) =
      hillarRheaValExp e k := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
  exact factorization_card_addAut_block hp he hpos

/-- Largest $p$-power dividing $|\mathrm{Aut}(G)|$ in block-multiplicity form for any finite
abelian $p$-group $G \simeq_* \prod_{j=0}^{m-1} (\mathbb{Z}/p^{e_j}\mathbb{Z})^{k_j}$. -/
theorem largest_pow_dvd_card_mulAut_block {G : Type*} [CommGroup G] {p m : ℕ} (hp : p.Prime)
    {e k : Fin m → ℕ} (he : StrictMono e) (hpos : ∀ j, 1 ≤ e j)
    (iso : G ≃* ∀ j : Fin m, Fin (k j) → Multiplicative (ZMod (p ^ e j))) :
    p ^ hillarRheaValExp e k ∣ Nat.card (MulAut G) ∧
      ¬ p ^ (hillarRheaValExp e k + 1) ∣ Nat.card (MulAut G) := by
  let addIso : Additive G ≃+ ∀ j : Fin m, Fin (k j) → ZMod (p ^ e j) :=
    { toFun := fun x j i ↦ (iso x.toMul j i).toAdd
      invFun := fun f ↦ Additive.ofMul (iso.symm fun j i ↦ Multiplicative.ofAdd (f j i))
      left_inv := fun x ↦ by
        change Additive.ofMul (iso.symm fun j i ↦ Multiplicative.ofAdd (iso x.toMul j i).toAdd) = x
        simp
      right_inv := fun f ↦ by
        ext j i
        simp
      map_add' := fun x y ↦ by
        ext j i
        change (iso (x.toMul * y.toMul) j i).toAdd =
          (iso x.toMul j i).toAdd + (iso y.toMul j i).toAdd
        rw [map_mul]
        rfl }
  have hcard : Nat.card (MulAut G) =
      Nat.card (AddAut (∀ j : Fin m, Fin (k j) → ZMod (p ^ e j))) := by
    rw [natCard_mulAut_eq_natCard_addAut_additive, Nat.card_congr (AddAut.congr addIso).toEquiv]
  have hne : Nat.card (MulAut G) ≠ 0 := by
    rw [hcard]
    have : Finite (∀ j : Fin m, Fin (k j) → ZMod (p ^ e j)) := by
      have : ∀ j, NeZero (p ^ e j) := fun j ↦ ⟨pow_ne_zero (e j) hp.ne_zero⟩
      infer_instance
    exact Nat.card_pos.ne'
  have hfac : (Nat.card (MulAut G)).factorization p = hillarRheaValExp e k := by
    rw [hcard]
    exact factorization_card_addAut_block hp he hpos
  rw [hp.pow_dvd_iff_le_factorization hne, hp.pow_dvd_iff_le_factorization hne, hfac]
  omega

/-- Every finite additive abelian $p$-group admits a block-multiplicity normal form
$A \simeq_+ \prod_{j=0}^{m-1} (\mathbb{Z}/p^{e_j}\mathbb{Z})^{k_j}$ with $1 \le e_0 < \cdots <
e_{m-1}$ and $k_j \ge 1$. -/
theorem exists_block_normalForm_of_isAddPGroup {A : Type*} [AddCommGroup A] [Finite A]
    {p : ℕ} (hp : p.Prime) (hA : IsAddPGroup p A) :
    ∃ (m : ℕ) (e k : Fin m → ℕ),
      StrictMono e ∧ (∀ j, 1 ≤ e j) ∧ (∀ j, 1 ≤ k j) ∧
        Nonempty (A ≃+ ∀ j : Fin m, Fin (k j) → ZMod (p ^ e j)) := by
  classical
  obtain ⟨ι, q, e₀, hι, hq, he₀, ⟨iso⟩⟩ := AddCommGroup.exists_pi_zmod_prime_pow_pos_addEquiv A
  let _ := Fintype.ofFinite ι
  have hqp : ∀ i : ι, q i = p := fun i ↦ by
    have : NeZero (q i ^ e₀ i) := ⟨pow_ne_zero (e₀ i) (hq i).ne_zero⟩
    have hq_p : IsAddPGroup p (∀ i : ι, ZMod (q i ^ e₀ i)) := hA.of_equiv iso
    let g : ∀ i : ι, ZMod (q i ^ e₀ i) := Pi.single i (1 : ZMod (q i ^ e₀ i))
    have hord_dvd_q : addOrderOf g ∣ q i ^ e₀ i := by
      have : (q i ^ e₀ i) • g = 0 := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [g, nsmul_eq_mul]
        · simp [g, hji]
      exact addOrderOf_dvd_of_nsmul_eq_zero this
    have hord_dvd_p : ∃ t, addOrderOf g ∣ p ^ t := hq_p.exists_addOrderOf_dvd_pow g
    have hord_eq : addOrderOf g = q i ^ e₀ i := by
      refine Nat.dvd_antisymm hord_dvd_q ?_
      have hsmul : addOrderOf g • g = 0 := addOrderOf_nsmul_eq_zero g
      have h1 : (addOrderOf g : ZMod (q i ^ e₀ i)) = 0 := by
        have := congrFun hsmul i
        simpa [g, nsmul_eq_mul] using this
      exact (ZMod.natCast_eq_zero_iff _ _).mp h1
    rcases hord_dvd_p with ⟨t, ht⟩
    rw [hord_eq] at ht
    have hqi_dvd : q i ∣ p ^ t := (dvd_pow_self (q i) (he₀ i).ne').trans ht
    exact (Nat.prime_dvd_prime_iff_eq (hq i) hp).mp ((hq i).dvd_of_dvd_pow hqi_dvd)
  let S : Finset ℕ := Finset.univ.image e₀
  let m : ℕ := S.card
  let emb : Fin m ↪o ℕ := S.orderEmbOfFin rfl
  let e : Fin m → ℕ := emb
  let fib (j : Fin m) : Type := {i : ι // e₀ i = e j}
  let k : Fin m → ℕ := fun j ↦ Fintype.card (fib j)
  have hk_pos : ∀ j, 1 ≤ k j := fun j ↦ by
    have hmem : e j ∈ S := Finset.orderEmbOfFin_mem S rfl j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
  have he_pos : ∀ j, 1 ≤ e j := fun j ↦ by
    have hmem : e j ∈ S := Finset.orderEmbOfFin_mem S rfl j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact hi ▸ he₀ i
  have he_strict : StrictMono e := emb.strictMono
  have he_inj : Function.Injective e := he_strict.injective
  let mkJ (i : ι) : Fin m :=
    (((Finset.range_orderEmbOfFin S rfl).symm ▸
      Finset.mem_image_of_mem e₀ (Finset.mem_univ i)) : e₀ i ∈ Set.range emb).choose
  have hmkJ (i : ι) : e (mkJ i) = e₀ i :=
    (((Finset.range_orderEmbOfFin S rfl).symm ▸
      Finset.mem_image_of_mem e₀ (Finset.mem_univ i)) : e₀ i ∈ Set.range emb).choose_spec
  let fibEquiv (j : Fin m) : fib j ≃ Fin (k j) := Fintype.equivFin (fib j)
  let fibTransfer (j : Fin m) : {i : ι // mkJ i = j} ≃ fib j :=
    Equiv.subtypeEquivRight fun i ↦ ⟨fun h ↦ (hmkJ i).symm.trans (congrArg e h),
      fun h ↦ he_inj ((hmkJ i).trans h)⟩
  let ιEquiv : ι ≃ Σ j : Fin m, Fin (k j) :=
    (Equiv.sigmaFiberEquiv mkJ).symm.trans
      (Equiv.sigmaCongrRight fun j ↦ (fibTransfer j).trans (fibEquiv j))
  have hιEquiv_symm_exp (x : Σ j : Fin m, Fin (k j)) : e₀ (ιEquiv.symm x) = e x.1 := by
    exact ((fibEquiv x.1).symm x.2).2
  let step1 : (∀ i : ι, ZMod (q i ^ e₀ i)) ≃+ ∀ i : ι, ZMod (p ^ e₀ i) :=
    AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (by rw [hqp i])).toAddEquiv
  let step2 : (∀ i : ι, ZMod (p ^ e₀ i)) ≃+ ∀ x : Σ j : Fin m, Fin (k j),
      ZMod (p ^ e₀ (ιEquiv.symm x)) :=
    (RingEquiv.piCongrLeft' (fun i : ι ↦ ZMod (p ^ e₀ i)) ιEquiv).toAddEquiv
  let step3 : (∀ x : Σ j : Fin m, Fin (k j), ZMod (p ^ e₀ (ιEquiv.symm x))) ≃+
      ∀ x : Σ j : Fin m, Fin (k j), ZMod (p ^ e x.1) :=
    AddEquiv.piCongrRight fun x ↦ (ZMod.ringEquivCongr (by rw [hιEquiv_symm_exp x])).toAddEquiv
  let step4 : (∀ x : Σ j : Fin m, Fin (k j), ZMod (p ^ e x.1)) ≃+
      ∀ j : Fin m, Fin (k j) → ZMod (p ^ e j) :=
    { toFun := fun g j r ↦ g ⟨j, r⟩
      invFun := fun h x ↦ h x.1 x.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact ⟨m, e, k, he_strict, he_pos, hk_pos,
    ⟨iso.trans ((step1.trans step2).trans (step3.trans step4))⟩⟩

/-- Cardinality of a block-multiplicity product $\prod_{j=0}^{m-1}
(\mathbb{Z}/p^{e_j}\mathbb{Z})^{k_j}$. -/
theorem natCard_block {p m : ℕ} (hp : p.Prime) (e k : Fin m → ℕ) :
    Nat.card (∀ j : Fin m, Fin (k j) → ZMod (p ^ e j)) = p ^ ∑ j : Fin m, e j * k j := by
  have : ∀ j, NeZero (p ^ e j) := fun j ↦ ⟨pow_ne_zero (e j) hp.ne_zero⟩
  rw [Nat.card_pi]
  simp_rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, Finset.prod_pow_eq_pow_sum]

/-- Multiplicative block-multiplicity normal form for any finite abelian $p$-group $G$. -/
theorem exists_block_normalForm_of_isPGroup {G : Type*} [CommGroup G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) :
    ∃ (m : ℕ) (e k : Fin m → ℕ),
      StrictMono e ∧ (∀ j, 1 ≤ e j) ∧ (∀ j, 1 ≤ k j) ∧
        Nonempty (G ≃* ∀ j : Fin m, Fin (k j) → Multiplicative (ZMod (p ^ e j))) := by
  obtain ⟨m, e, k, he, hpos, hk, ⟨iso⟩⟩ :=
    exists_block_normalForm_of_isAddPGroup hp (isAddPGroup_additive_iff.mpr hG)
  refine ⟨m, e, k, he, hpos, hk, ⟨?_⟩⟩
  exact
    { toFun := fun g j i ↦ Multiplicative.ofAdd (iso (Additive.ofMul g) j i)
      invFun := fun f ↦ (iso.symm fun j i ↦ (f j i).toAdd).toMul
      left_inv := fun g ↦ by
        change (iso.symm fun j i ↦
          (Multiplicative.ofAdd (iso (Additive.ofMul g) j i)).toAdd).toMul = g
        simp
      right_inv := fun f ↦ by
        ext j i
        change Multiplicative.ofAdd (iso (iso.symm fun j i ↦ (f j i).toAdd) j i) = f j i
        simp
      map_mul' := fun g₁ g₂ ↦ by
        ext j i
        change Multiplicative.ofAdd (iso (Additive.ofMul g₁ + Additive.ofMul g₂) j i) =
          Multiplicative.ofAdd (iso (Additive.ofMul g₁) j i) *
            Multiplicative.ofAdd (iso (Additive.ofMul g₂) j i)
        rw [map_add]
        rfl }

end BlockValuation

end Papers.arxiv_2603_29299
