module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Ashley, Håvard Bakke Bjerkevik,
   Justin Curry, Riley Decker, Robert Green, "Counting Barcodes with the same Betti Curve",
   arXiv:2602.09011, https://arxiv.org/abs/2602.09011v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09011.TypeAQuivers
public import TauCeti.LinearAlgebra.RootSystem.KostantPartition.Basic

/-!
# Type-A Positive Roots and the Kostant Partition Function

This module formalizes Sections 1.3 (Theorem A) and 2.2 (Kostant partition function and
Example 2.6) of *Counting Barcodes with the same Betti Curve* (`arXiv:2602.09011v1`), building
on `Papers.arxiv_2602_09011.TypeAQuivers` (Theorems 2.1–2.2) and proving under standard Lean
axioms:

* **Betti weights** (`bettiWeight`), mapping a Betti curve $\beta$ to
  $\mu = \sum_{i=1}^n \beta_i \alpha_i$ in the type-$A_n$ root lattice;
* **Theorem A** (`barcFiberEquivKostantPartition`, `card_barcFiber_eq_kostantPartition`),
  identifying the cardinality of the fiber $\mathbf{Barc}(\beta)$ with the type-$A_n$ Kostant
  partition function $K(\mu)$ evaluated at $\mu = \sum_{i=1}^n \beta_i \alpha_i$;
* **Example 2.6** (`kostantPartition_example_2_6`, $K(\alpha_1 + 2\alpha_2 + \alpha_3) = 5$).

## Main declarations

* `Papers.arxiv_2602_09011.bettiWeight`, `Papers.arxiv_2602_09011.bettiWeight_def`,
  `Papers.arxiv_2602_09011.bettiWeight_apply`, `Papers.arxiv_2602_09011.bettiWeight_zero`:
  the type-$A_n$ root-lattice weight $\mu = \sum_i \beta_i \alpha_i$ associated to a Betti curve
  $\beta$.
* `Papers.arxiv_2602_09011.barcFiberEquivKostantPartition`: explicit equivalence between
  $\mathbf{Barc}(\beta)$ and Kostant partitions of `bettiWeight n β`.
* `Papers.arxiv_2602_09011.card_barcFiber_eq_kostantPartition`: Theorem A
  ($|\mathbf{Barc}(\beta)| = K(\mu)$).
* `Papers.arxiv_2602_09011.kostantPartition_example_2_6`: Example 2.6
  ($K(\alpha_1 + 2\alpha_2 + \alpha_3) = 5$).

## Source correspondence

`arxiv-version-v1.tex`:
* `\label{sec:contributions}`: Theorem A.
* `\label{sec:lie_alg}`: Definitions 2.3–2.5 (`bettiWeight`, Kostant partition function),
  Example 2.6 (`kostantPartition_example_2_6`), and proof of Theorem A (using Theorems 2.1–2.2
  from `Papers.arxiv_2602_09011.TypeAQuivers`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_09011

open TauCeti TauCeti.DynkinType
open scoped BigOperators

/-! ### Section 2.2 & Section 1.3 (Theorem A): Kostant Partition Function -/

section KostantPartition

/-- The weight $\mu = \sum_{i=1}^n \beta_i \alpha_i$ in the type-$A_n$ root lattice associated to a
Betti curve `β : BettiCurve n`. -/
@[expose] def bettiWeight (n : ℕ) (β : BettiCurve n) : Fin n → ℤ :=
  ∑ i : Fin n, (β i : ℤ) • (typeASimplyConnectedRootDatum n).root (typeASimpleIndex n i)

theorem bettiWeight_def (n : ℕ) (β : BettiCurve n) :
    bettiWeight n β =
      ∑ i : Fin n, (β i : ℤ) • (typeASimplyConnectedRootDatum n).root (typeASimpleIndex n i) :=
  rfl

@[simp]
theorem bettiWeight_apply (n : ℕ) (β : BettiCurve n) (k : Fin n) :
    bettiWeight n β k = ∑ i : Fin n, (β i : ℤ) * CartanMatrix.A n i k := by
  simp [bettiWeight, Finset.sum_apply]

@[simp]
theorem bettiWeight_zero (n : ℕ) : bettiWeight n (0 : BettiCurve n) = 0 := by
  simp [bettiWeight]

private theorem sum_posRootsFinset_typeA_eq_sum_interval {α : Type*} [AddCommMonoid α] (n : ℕ)
    (f : Fin (n * (n + 1)) → α) :
    ∑ r ∈ posRootsFinset (typeASimplyConnectedRootDatum n) (typeASimplyConnectedBase n), f r =
      ∑ I : Interval n, f (intervalEquivPosRootsTypeA n I).1 := by
  refine Finset.sum_bij
    (fun r hr ↦ (intervalEquivPosRootsTypeA n).symm
      ⟨r, (mem_posRootsFinset _ _ r).mp hr⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun r₁ hr₁ r₂ hr₂ h ↦ by
      have h' := congrArg (fun I : Interval n ↦ (intervalEquivPosRootsTypeA n I).1) h
      simpa using h')
    (fun I _ ↦ ⟨(intervalEquivPosRootsTypeA n I).1,
      (mem_posRootsFinset _ _ _).mpr (intervalEquivPosRootsTypeA n I).2, by simp⟩)
    (fun r hr ↦ by simp)

private theorem count_finset_sum_interval {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Barcode n) (I : Interval n) :
    (∑ i ∈ s, f i).count I = ∑ i ∈ s, (f i).count I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem sum_interval_smul_root_eq_bettiWeight {n : ℕ} (B : Barcode n) :
    (∑ I : Interval n,
      (B.count I : ℤ) •
        (typeASimplyConnectedRootDatum n).root (intervalEquivPosRootsTypeA n I).1) =
      bettiWeight n (bettiCurve B) := by
  have hroot (I : Interval n) :
      (typeASimplyConnectedRootDatum n).root (intervalEquivPosRootsTypeA n I).1 =
        ∑ i : Fin n, (if Interval.contains I i then (1 : ℤ) else 0) •
          (typeASimplyConnectedRootDatum n).root (typeASimpleIndex n i) := by
    rw [root_intervalEquivPosRootsTypeA_eq_sum_dimVector ℚ I]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dimVector_intervalRepOfInterval]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun I _ ↦ by rw [hroot I, Finset.smul_sum]]
  rw [Finset.sum_comm, bettiWeight_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [← mul_smul]
  rw [← Finset.sum_smul]
  congr 1
  have hcnt : (∑ I : Interval n, if Interval.contains I i then B.count I else 0) =
      bettiCurve B i := (bettiCurve_eq_sum_count B i).symm
  have hcntZ : (∑ I : Interval n, (B.count I : ℤ) * if Interval.contains I i then 1 else 0) =
      (bettiCurve B i : ℤ) := by
    have h1 : (∑ I : Interval n, (B.count I : ℤ) * if Interval.contains I i then 1 else 0) =
        ((∑ I : Interval n, if Interval.contains I i then B.count I else 0 : ℕ) : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      split_ifs <;> simp
    rw [h1, hcnt]
  simpa [smul_eq_mul] using hcntZ

/-- **Explicit bijection between barcodes in $\mathbf{Barc}(\beta)$ and Kostant partitions of
$\mu = \sum_{i=1}^n \beta_i \alpha_i$** in the root system of type $A_n$. -/
noncomputable def barcFiberEquivKostantPartition (n : ℕ) (β : BettiCurve n) :
    BarcFiber β ≃ {c : Fin (n * (n + 1)) → ℕ //
      IsKostantPartition (typeASimplyConnectedRootDatum n) (typeASimplyConnectedBase n)
        (bettiWeight n β) c} where
  toFun B :=
    ⟨fun r ↦
        if h : r ∈ posRootsFinset (typeASimplyConnectedRootDatum n) (typeASimplyConnectedBase n)
        then B.1.count ((intervalEquivPosRootsTypeA n).symm ⟨r, (mem_posRootsFinset _ _ r).mp h⟩)
        else 0,
      (isKostantPartition_iff _ _ _ _).mpr ⟨fun r hr ↦ by
        rw [Function.mem_support] at hr
        split_ifs at hr with h
        · exact (mem_posRootsFinset _ _ r).mp h
        · exact absurd rfl hr,
      by
        have hβ : bettiWeight n β = bettiWeight n (bettiCurve B.1) :=
          congrArg (bettiWeight n) B.2.symm
        rw [sum_posRootsFinset_typeA_eq_sum_interval, hβ,
          ← sum_interval_smul_root_eq_bettiWeight B.1]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        have hmem : (intervalEquivPosRootsTypeA n I).1 ∈
            posRootsFinset (typeASimplyConnectedRootDatum n) (typeASimplyConnectedBase n) :=
          (mem_posRootsFinset _ _ _).mpr (intervalEquivPosRootsTypeA n I).2
        simp only [dite_eq_left hmem, Subtype.coe_eta, Equiv.symm_apply_apply, natCast_zsmul]⟩⟩
  invFun c :=
    ⟨∑ I : Interval n, c.1 (intervalEquivPosRootsTypeA n I).1 • ({I} : Barcode n), by
      have hlin := linearIndependent_typeASimpleIndex_root n
      rw [Fintype.linearIndependent_iff] at hlin
      have hdiff : ∑ i : Fin n,
          ((bettiCurve (∑ I : Interval n,
              c.1 (intervalEquivPosRootsTypeA n I).1 • ({I} : Barcode n)) i : ℤ) -
            (β i : ℤ)) •
            (typeASimplyConnectedRootDatum n).root (typeASimpleIndex n i) = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib]
        rw [← bettiWeight_def, ← bettiWeight_def, ← sum_interval_smul_root_eq_bettiWeight]
        have hcnt (I : Interval n) :
            (∑ J : Interval n, c.1 (intervalEquivPosRootsTypeA n J).1 •
              ({J} : Barcode n)).count I = c.1 (intervalEquivPosRootsTypeA n I).1 := by
          rw [count_finset_sum_interval, Finset.sum_eq_single I]
          · simp
          · intro J _ hJI
            simp [Ne.symm hJI]
          · intro hmem
            exact absurd (Finset.mem_univ I) hmem
        simp_rw [hcnt]
        have hsum : (∑ I : Interval n,
            (c.1 (intervalEquivPosRootsTypeA n I).1 : ℤ) •
              (typeASimplyConnectedRootDatum n).root (intervalEquivPosRootsTypeA n I).1) =
            bettiWeight n β := by
          rw [← sum_posRootsFinset_typeA_eq_sum_interval n
            (fun r ↦ (c.1 r : ℤ) • (typeASimplyConnectedRootDatum n).root r)]
          exact ((isKostantPartition_iff _ _ _ _).mp c.2).2
        exact sub_eq_zero.mpr hsum
      ext i
      have hi := hlin _ hdiff i
      exact Int.ofNat.inj (sub_eq_zero.mp hi)⟩
  left_inv B := by
    ext I
    rw [count_finset_sum_interval, Finset.sum_eq_single I]
    · have hmem : (intervalEquivPosRootsTypeA n I).1 ∈
          posRootsFinset (typeASimplyConnectedRootDatum n) (typeASimplyConnectedBase n) :=
        (mem_posRootsFinset _ _ _).mpr (intervalEquivPosRootsTypeA n I).2
      simp only [Multiset.count_nsmul, Multiset.count_singleton, ↓reduceIte, mul_one,
        dite_eq_left hmem, Subtype.coe_eta, Equiv.symm_apply_apply]
    · intro J _ hJI
      simp only [Multiset.count_nsmul, Multiset.count_singleton, Ne.symm hJI, ↓reduceIte, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ I) hmem
  right_inv c := by
    ext r
    dsimp only
    by_cases h : r ∈ posRootsFinset (typeASimplyConnectedRootDatum n) (typeASimplyConnectedBase n)
    · rw [dite_eq_left h, count_finset_sum_interval]
      set I₀ : Interval n :=
        (intervalEquivPosRootsTypeA n).symm ⟨r, (mem_posRootsFinset _ _ r).mp h⟩
      rw [Finset.sum_eq_single I₀]
      · simp only [Multiset.count_nsmul, Multiset.count_singleton, ↓reduceIte, mul_one, I₀,
          Equiv.apply_symm_apply]
      · intro J _ hJI
        simp only [Multiset.count_nsmul, Multiset.count_singleton, Ne.symm hJI, ↓reduceIte,
          mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ I₀) hmem
    · rw [dite_eq_right h]
      symm
      by_contra hnz
      have hpos : r ∈ posRoots (typeASimplyConnectedRootDatum n) (typeASimplyConnectedBase n) :=
        ((isKostantPartition_iff _ _ _ _).mp c.2).1 (Function.mem_support.mpr hnz)
      exact h ((mem_posRootsFinset _ _ r).mpr hpos)

/-- **Theorem A**: for any Betti curve $\beta$ of length
$n$, the number of barcodes with Betti curve $\beta$ equals the type-$A_n$ Kostant partition
function evaluated at $\mu = \sum_{i=1}^n \beta_i \alpha_i$. -/
theorem card_barcFiber_eq_kostantPartition (n : ℕ) (β : BettiCurve n) :
    Fintype.card (BarcFiber β) =
      kostantPartition (typeASimplyConnectedRootDatum n) (typeASimplyConnectedBase n)
        (bettiWeight n β) := by
  rw [kostantPartition_def, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (barcFiberEquivKostantPartition n β)

/-- **Example 2.6**: for $n = 3$ and $\beta = (1, 2, 1)$, corresponding to the weight
$\mu = \alpha_1 + 2\alpha_2 + \alpha_3$, the Kostant partition function evaluates to
$K(\mu) = 5$. -/
theorem kostantPartition_example_2_6 :
    kostantPartition (typeASimplyConnectedRootDatum 3) (typeASimplyConnectedBase 3)
      (bettiWeight 3 (![1, 2, 1] : BettiCurve 3)) = 5 := by
  rw [← card_barcFiber_eq_kostantPartition]
  let β : BettiCurve 3 := ![1, 2, 1]
  let i01 : Interval 3 := Interval.mk' 0 1 (by decide)
  let i12 : Interval 3 := Interval.mk' 1 2 (by decide)
  let i23 : Interval 3 := Interval.mk' 2 3 (by decide)
  let i02 : Interval 3 := Interval.mk' 0 2 (by decide)
  let i13 : Interval 3 := Interval.mk' 1 3 (by decide)
  let i03 : Interval 3 := Interval.mk' 0 3 (by decide)
  let allInt : Fin 6 → Interval 3 := ![i01, i12, i23, i02, i13, i03]
  have hallInt_bij : Function.Bijective allInt := by decide
  let intEquiv : Fin 6 ≃ Interval 3 := Equiv.ofBijective allInt hallInt_bij
  let code : BarcFiber β → Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 := fun B ↦
    (⟨B.1.count i01, by
        have := count_le_bettiCurve_birthFin B.1 i01
        rw [B.2] at this
        change B.1.count i01 ≤ 1 at this
        omega⟩,
     ⟨B.1.count i12, by
        have := count_le_bettiCurve_birthFin B.1 i12
        rw [B.2] at this
        change B.1.count i12 ≤ 2 at this
        omega⟩,
     ⟨B.1.count i23, by
        have := count_le_bettiCurve_birthFin B.1 i23
        rw [B.2] at this
        change B.1.count i23 ≤ 1 at this
        omega⟩,
     ⟨B.1.count i02, by
        have := count_le_bettiCurve_birthFin B.1 i02
        rw [B.2] at this
        change B.1.count i02 ≤ 1 at this
        omega⟩,
     ⟨B.1.count i13, by
        have := count_le_bettiCurve_birthFin B.1 i13
        rw [B.2] at this
        change B.1.count i13 ≤ 2 at this
        omega⟩,
     ⟨B.1.count i03, by
        have := count_le_bettiCurve_birthFin B.1 i03
        rw [B.2] at this
        change B.1.count i03 ≤ 1 at this
        omega⟩)
  have hcode_inj : Function.Injective code := by
    intro B₁ B₂ h
    ext I
    obtain ⟨k, rfl⟩ := intEquiv.surjective I
    fin_cases k <;>
      [exact congrArg Fin.val (congrArg Prod.fst h);
       exact congrArg Fin.val (congrArg (fun x ↦ x.2.1) h);
       exact congrArg Fin.val (congrArg (fun x ↦ x.2.2.1) h);
       exact congrArg Fin.val (congrArg (fun x ↦ x.2.2.2.1) h);
       exact congrArg Fin.val (congrArg (fun x ↦ x.2.2.2.2.1) h);
       exact congrArg Fin.val (congrArg (fun x ↦ x.2.2.2.2.2) h)]
  let check : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 → Bool := fun t ↦
    decide (t.1.val + t.2.2.2.1.val + t.2.2.2.2.2.val = 1 ∧
      t.2.2.1.val + t.2.2.2.2.1.val + t.2.2.2.2.2.val = 1 ∧
      t.2.1.val + t.2.2.2.1.val + t.2.2.2.2.1.val + t.2.2.2.2.2.val = 2)
  let S := Finset.univ.filter fun t : Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 ↦
    check t = true
  have hS_card : S.card = 5 := by decide
  have hmem : ∀ B : BarcFiber β, code B ∈ S := by
    intro B
    simp only [S, check, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, code]
    have h0 := congrFun B.2 0
    have h1 := congrFun B.2 1
    have h2 := congrFun B.2 2
    have hsum_eq (k : Fin 3) : bettiCurve B.1 k =
        (if decide ((allInt 0).contains k) then B.1.count (allInt 0) else 0) +
        (if decide ((allInt 1).contains k) then B.1.count (allInt 1) else 0) +
        (if decide ((allInt 2).contains k) then B.1.count (allInt 2) else 0) +
        (if decide ((allInt 3).contains k) then B.1.count (allInt 3) else 0) +
        (if decide ((allInt 4).contains k) then B.1.count (allInt 4) else 0) +
        (if decide ((allInt 5).contains k) then B.1.count (allInt 5) else 0) := by
      rw [bettiCurve_eq_sum_count]
      rw [← Fintype.sum_equiv intEquiv
        (fun j ↦ if decide ((allInt j).contains k) then B.1.count (allInt j) else 0)
        (fun I ↦ if Interval.contains I k then B.1.count I else 0)
        (fun j ↦ by simp [intEquiv])]
      simp only [Fin.sum_univ_succ, Fin.isValue, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      simp only [add_assoc]
      rfl
    have hc :
        i01.contains 0 ∧ ¬i12.contains 0 ∧ ¬i23.contains 0 ∧
        i02.contains 0 ∧ ¬i13.contains 0 ∧ i03.contains 0 ∧
        ¬i01.contains 1 ∧ i12.contains 1 ∧ ¬i23.contains 1 ∧
        i02.contains 1 ∧ i13.contains 1 ∧ i03.contains 1 ∧
        ¬i01.contains 2 ∧ ¬i12.contains 2 ∧ i23.contains 2 ∧
        ¬i02.contains 2 ∧ i13.contains 2 ∧ i03.contains 2 := by
      decide
    have ha : allInt 0 = i01 ∧ allInt 1 = i12 ∧ allInt 2 = i23 ∧
        allInt 3 = i02 ∧ allInt 4 = i13 ∧ allInt 5 = i03 := by
      decide
    have hβ : β 0 = 1 ∧ β 1 = 2 ∧ β 2 = 1 := by decide
    rw [hsum_eq 0] at h0
    rw [hsum_eq 1] at h1
    rw [hsum_eq 2] at h2
    simp only [ha, hc, hβ, decide_eq_true_eq, ↓reduceIte, add_zero, zero_add] at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩ <;> omega
  let f : BarcFiber β → S := fun B ↦ ⟨code B, hmem B⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun B₁ B₂ h ↦ hcode_inj (Subtype.ext_iff.mp h), ?_⟩
    rintro ⟨t, ht⟩
    simp only [S, check, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at ht
    let B : Barcode 3 :=
      t.1.val • ({i01} : Barcode 3) + t.2.1.val • {i12} + t.2.2.1.val • {i23} +
      t.2.2.2.1.val • {i02} + t.2.2.2.2.1.val • {i13} + t.2.2.2.2.2.val • {i03}
    have hB : bettiCurve B = β := by
      ext k
      simp only [B, β, bettiCurve_add, bettiCurve_nsmul, bettiCurve_singleton, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, i01, i12, i23, i02, i13, i03, Interval.mk'_contains_iff]
      fin_cases k <;> simp <;> omega
    refine ⟨⟨B, hB⟩, Subtype.ext ?_⟩
    simp only [f, code, B, Multiset.count_add, Multiset.count_nsmul, Multiset.count_singleton]
    have h01 : i01 ≠ i12 ∧ i01 ≠ i23 ∧ i01 ≠ i02 ∧ i01 ≠ i13 ∧ i01 ≠ i03 := by decide
    have h12 : i12 ≠ i23 ∧ i12 ≠ i02 ∧ i12 ≠ i13 ∧ i12 ≠ i03 := by decide
    have h23 : i23 ≠ i02 ∧ i23 ≠ i13 ∧ i23 ≠ i03 := by decide
    have h02 : i02 ≠ i13 ∧ i02 ≠ i03 := by decide
    have h13 : i13 ≠ i03 := by decide
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_)
      (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))))) <;>
      simp only [h01.1, h01.1.symm, h01.2.1, h01.2.1.symm, h01.2.2.1, h01.2.2.1.symm,
        h01.2.2.2.1, h01.2.2.2.1.symm, h01.2.2.2.2, h01.2.2.2.2.symm,
        h12.1, h12.1.symm, h12.2.1, h12.2.1.symm, h12.2.2.1, h12.2.2.1.symm,
        h12.2.2.2, h12.2.2.2.symm, h23.1, h23.1.symm, h23.2.1, h23.2.1.symm,
        h23.2.2, h23.2.2.symm, h02.1, h02.1.symm, h02.2, h02.2.symm, h13, h13.symm,
        ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  exact (Fintype.card_congr (Equiv.ofBijective f hf_bij)).trans
    (by rw [Fintype.card_coe]; exact hS_card)

end KostantPartition

end Papers.arxiv_2602_09011
