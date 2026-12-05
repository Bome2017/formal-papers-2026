module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yu, Louxin Zhang, "A Short
   Combinatorial Proof of the Pons-Batle Identity for Counting Tree-Child Networks",
   arXiv:2609.04979, https://arxiv.org/abs/2609.04979v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04979.NonFreeLeafInsertion

/-!
# Recurrence Formula for Counting Non-Free Leaves

Formalizes Section 5 (Proposition `prop:forcing` / `eq:forcing`) of Yu and Zhang
(`arXiv:2609.04979`), establishing the forcing recurrence:
$$
  2\,H(n,k) = \sum_{\substack{m+p=n\\ i+j+c=k}}
    \Bigl[K_1\,H(m,i)\,a_{p,j} + K_2\,a_{m,i}\,H(p,j) + (m K_3 + p K_4)a_{m,i}\,a_{p,j}\Bigr].
$$

## Main declarations

- `nonFreeLeafCount_recurrence`: Proposition `prop:forcing` (`eq:forcing`) for `2 ≤ n` and
  `0 ≤ k < n`.
-/

public section

namespace Papers.arxiv_2609_04979

open Digraph Finset Relation BinaryPhylogeneticNetwork

private noncomputable def innerSetSum (n k : ℕ) (S : Finset (Fin n)) : ℕ :=
  ∑ i : Fin (k + 1), ∑ j : Fin (k + 1 - i.1),
    ∑ A_src : TCNetwork {x : Fin n // x ∈ S} i.1,
    ∑ A_tgt : TCNetwork {x : Fin n // x ∉ S} j.1,
    ∑ b : BucketPartition (TreeEdges (Quotient.out A_src).1) (k - i.1 - j.1),
    ∑ tc : TargetChoice (FreeTreeNodes (Quotient.out A_tgt).1) (k - i.1 - j.1),
      targetChoiceWeight tc *
        (mergeInsertNet (Quotient.out A_src).1 (Quotient.out A_tgt).1
          (Equiv.sumCompl (· ∈ S)) b tc).nonFreeLeafCount

private theorem innerSetSum_eq {n k m : ℕ}
    (hm_lt : m < n) (S : Finset (Fin n)) (hS : S.card = m) :
    innerSetSum n k S =
    ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i),
      (2 ^ (k - i - j) * Nat.choose (n - m - j) (k - i - j) *
          (2 * m + i - 2).ascFactorial (k - i - j) * countH m i * tcCount (n - m) j +
       2 ^ (k - i - j) * Nat.choose (n - m - j - 1) (k - i - j) *
          (2 * m + i - 1).ascFactorial (k - i - j) * tcCount m i * countH (n - m) j +
       (m * (if k - i - j = 0 then 0 else
          2 ^ (k - i - j) * Nat.choose (n - m - j) (k - i - j) * (k - i - j) *
            (2 * m + i - 1).ascFactorial (k - i - j - 1)) +
        (n - m) * (if k - i - j = 0 then 0 else
          2 ^ (k - i - j) * Nat.choose (n - m - j - 1) (k - i - j - 1) *
            (2 * m + i - 1).ascFactorial (k - i - j))) *
          tcCount m i * tcCount (n - m) j) := by
  classical
  dsimp only [innerSetSum]
  have hcard_src : Fintype.card {x : Fin n // x ∈ S} = m := by rw [Fintype.card_coe, hS]
  have hcard_tgt : Fintype.card {x : Fin n // x ∉ S} = n - m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS]
  let eS : {x : Fin n // x ∈ S} ≃ Fin m := Fintype.equivFinOfCardEq hcard_src
  let eT : {x : Fin n // x ∉ S} ≃ Fin (n - m) := Fintype.equivFinOfCardEq hcard_tgt
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ∑ j : Fin (k + 1 - i),
    ∑ A_src : TCNetwork {x : Fin n // x ∈ S} i,
    ∑ A_tgt : TCNetwork {x : Fin n // x ∉ S} j.1,
    ∑ b : BucketPartition (TreeEdges (Quotient.out A_src).1) (k - i - j.1),
    ∑ tc : TargetChoice (FreeTreeNodes (Quotient.out A_tgt).1) (k - i - j.1),
      targetChoiceWeight tc *
        (mergeInsertNet (Quotient.out A_src).1 (Quotient.out A_tgt).1
          (Equiv.sumCompl (· ∈ S)) b tc).nonFreeLeafCount)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    ∑ A_src : TCNetwork {x : Fin n // x ∈ S} i,
    ∑ A_tgt : TCNetwork {x : Fin n // x ∉ S} j,
    ∑ b : BucketPartition (TreeEdges (Quotient.out A_src).1) (k - i - j),
    ∑ tc : TargetChoice (FreeTreeNodes (Quotient.out A_tgt).1) (k - i - j),
      targetChoiceWeight tc *
        (mergeInsertNet (Quotient.out A_src).1 (Quotient.out A_tgt).1
          (Equiv.sumCompl (· ∈ S)) b tc).nonFreeLeafCount)]
  refine sum_congr rfl fun j _ ↦ ?_
  rcases le_or_gt m i with hmi | hmi
  · have hemp : IsEmpty (TCNetwork {x : Fin n // x ∈ S} i) := by
      rw [← Fintype.card_eq_zero_iff, card_tcNetwork_eq, hcard_src, tcCount_eq_zero_of_le hmi]
    rw [Fintype.sum_eq_zero _ fun x ↦ hemp.elim x]
    simp [tcCount_eq_zero_of_le hmi, countH_eq_zero_of_le hmi]
  · rcases le_or_gt (n - m) j with hpj | hpj
    · have hemp : IsEmpty (TCNetwork {x : Fin n // x ∉ S} j) := by
        rw [← Fintype.card_eq_zero_iff, card_tcNetwork_eq, hcard_tgt, tcCount_eq_zero_of_le hpj]
      rw [sum_eq_zero fun A_src _ ↦ Fintype.sum_eq_zero _ fun x ↦ hemp.elim x]
      simp [tcCount_eq_zero_of_le hpj, countH_eq_zero_of_le hpj]
    · set c := k - i - j
      set eL : {x : Fin n // x ∈ S} ⊕ {x : Fin n // x ∉ S} ≃ Fin n := Equiv.sumCompl (· ∈ S)
      set Q₀ := 2 ^ c * Nat.choose (n - m - j) c
      set S₀ := (2 * m + i - 1).ascFactorial c
      set S₁ := (2 * m + i - 2).ascFactorial c
      set S₃ := if c = 0 then 0 else c * (2 * m + i - 1).ascFactorial (c - 1)
      set T₂ := 2 ^ c * Nat.choose (n - m - j - 1) c
      set T₄ := if c = 0 then 0 else 2 ^ c * Nat.choose (n - m - j - 1) (c - 1)
      have hS_split : S₀ = S₁ + S₃ := ascFactorial_sub_one_add (by omega) c
      have hT_split : Q₀ = T₂ + T₄ := by
        dsimp only [Q₀, T₂, T₄]
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n - m - j)
        rw [show n - m - j = t + 1 by omega, show t + 1 - 1 = t by omega]
        cases c with
        | zero => simp
        | succ c' =>
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [Nat.choose_succ_succ t c']
          ring
      have hpair : ∀ (A_src : TCNetwork {x : Fin n // x ∈ S} i)
          (A_tgt : TCNetwork {x : Fin n // x ∉ S} j),
          (∑ b : BucketPartition (TreeEdges (Quotient.out A_src).1) c,
           ∑ tc : TargetChoice (FreeTreeNodes (Quotient.out A_tgt).1) c,
             targetChoiceWeight tc *
               (mergeInsertNet (Quotient.out A_src).1 (Quotient.out A_tgt).1
                 eL b tc).nonFreeLeafCount) =
          (tcNonFreeLeafCount A_src * (Q₀ * S₀) +
            (m - tcNonFreeLeafCount A_src) * (Q₀ * S₃)) +
          (tcNonFreeLeafCount A_tgt * (Q₀ * S₀) +
            (n - m - tcNonFreeLeafCount A_tgt) * (T₄ * S₀)) := by
        intro A_src A_tgt
        set M_src := Quotient.out A_src
        set M_tgt := Quotient.out A_tgt
        have hnf_src : M_src.1.nonFreeLeafCount = tcNonFreeLeafCount A_src := by
          rw [← (toTCNetwork_self M_src).trans (Quotient.out_eq A_src),
            tcNonFreeLeafCount_toTCNetwork]
        have hnf_tgt : M_tgt.1.nonFreeLeafCount = tcNonFreeLeafCount A_tgt := by
          rw [← (toTCNetwork_self M_tgt).trans (Quotient.out_eq A_tgt),
            tcNonFreeLeafCount_toTCNetwork]
        have hp := nonFreeLeafCount_pair_sum M_src.1 M_tgt.1 eL M_src.2.1 M_tgt.2.1
          hcard_src hcard_tgt M_src.2.2 M_tgt.2.2 c
        rw [hnf_src, hnf_tgt] at hp
        exact hp
      have hsum_A_src : (∑ A_src : TCNetwork {x : Fin n // x ∈ S} i,
          (tcNonFreeLeafCount A_src * (Q₀ * S₀) +
            (m - tcNonFreeLeafCount A_src) * (Q₀ * S₃))) =
          countH m i * (Q₀ * S₀) + (m * tcCount m i - countH m i) * (Q₀ * S₃) := by
        simp_rw [sum_add_distrib, ← sum_mul]
        congr 1
        · rw [sum_tcNonFreeLeafCount_relabel eS i, ← countH_def]
        · have hsub := sum_sub_tcNonFreeLeafCount_relabel eS i
          rw [hcard_src, Fintype.card_fin, ← countH_def] at hsub
          rw [hsub]
      have hsum_A_tgt : (∑ A_tgt : TCNetwork {x : Fin n // x ∉ S} j,
          (tcNonFreeLeafCount A_tgt * (Q₀ * S₀) +
            (n - m - tcNonFreeLeafCount A_tgt) * (T₄ * S₀))) =
          countH (n - m) j * (Q₀ * S₀) +
            ((n - m) * tcCount (n - m) j - countH (n - m) j) * (T₄ * S₀) := by
        simp_rw [sum_add_distrib, ← sum_mul]
        congr 1
        · rw [sum_tcNonFreeLeafCount_relabel eT j, ← countH_def]
        · have hsub := sum_sub_tcNonFreeLeafCount_relabel eT j
          rw [hcard_tgt, Fintype.card_fin, ← countH_def] at hsub
          rw [hsub]
      have hcard_src_tc : Fintype.card (TCNetwork {x : Fin n // x ∈ S} i) = tcCount m i := by
        rw [card_tcNetwork_eq, hcard_src]
      have hcard_tgt_tc : Fintype.card (TCNetwork {x : Fin n // x ∉ S} j) =
        tcCount (n - m) j := by
        rw [card_tcNetwork_eq, hcard_tgt]
      have hle_Hsrc : countH m i ≤ m * tcCount m i := by
        have h := countH_add_countGamma m i; omega
      have hle_Htgt : countH (n - m) j ≤ (n - m) * tcCount (n - m) j := by
        have h := countH_add_countGamma (n - m) j; omega
      have h1_comb : countH m i * (Q₀ * S₀) + (m * tcCount m i - countH m i) * (Q₀ * S₃) =
          countH m i * (Q₀ * S₁) + m * (Q₀ * S₃) * tcCount m i := by
        zify [hle_Hsrc]
        rw [hS_split]
        push_cast
        ring
      have h2_comb : countH (n - m) j * (Q₀ * S₀) +
          ((n - m) * tcCount (n - m) j - countH (n - m) j) * (T₄ * S₀) =
          countH (n - m) j * (T₂ * S₀) + (n - m) * (T₄ * S₀) * tcCount (n - m) j := by
        zify [hle_Htgt]
        rw [hT_split]
        push_cast
        ring
      have hsplit2 : (∑ A_src : TCNetwork {x : Fin n // x ∈ S} i,
          ∑ A_tgt : TCNetwork {x : Fin n // x ∉ S} j,
            ((tcNonFreeLeafCount A_src * (Q₀ * S₀) +
                (m - tcNonFreeLeafCount A_src) * (Q₀ * S₃)) +
             (tcNonFreeLeafCount A_tgt * (Q₀ * S₀) +
                (n - m - tcNonFreeLeafCount A_tgt) * (T₄ * S₀)))) =
          tcCount (n - m) j * (∑ A_src : TCNetwork {x : Fin n // x ∈ S} i,
            (tcNonFreeLeafCount A_src * (Q₀ * S₀) +
              (m - tcNonFreeLeafCount A_src) * (Q₀ * S₃))) +
          tcCount m i * (∑ A_tgt : TCNetwork {x : Fin n // x ∉ S} j,
            (tcNonFreeLeafCount A_tgt * (Q₀ * S₀) +
              (n - m - tcNonFreeLeafCount A_tgt) * (T₄ * S₀))) := by
        have hA : ∀ A_src : TCNetwork {x : Fin n // x ∈ S} i,
            (∑ A_tgt : TCNetwork {x : Fin n // x ∉ S} j,
              ((tcNonFreeLeafCount A_src * (Q₀ * S₀) +
                  (m - tcNonFreeLeafCount A_src) * (Q₀ * S₃)) +
               (tcNonFreeLeafCount A_tgt * (Q₀ * S₀) +
                  (n - m - tcNonFreeLeafCount A_tgt) * (T₄ * S₀)))) =
            tcCount (n - m) j * (tcNonFreeLeafCount A_src * (Q₀ * S₀) +
                (m - tcNonFreeLeafCount A_src) * (Q₀ * S₃)) +
            (∑ A_tgt : TCNetwork {x : Fin n // x ∉ S} j,
              (tcNonFreeLeafCount A_tgt * (Q₀ * S₀) +
                (n - m - tcNonFreeLeafCount A_tgt) * (T₄ * S₀))) := by
          intro A_src
          rw [sum_add_distrib, sum_const, card_univ, hcard_tgt_tc, smul_eq_mul]
        rw [sum_congr rfl fun A_src _ ↦ hA A_src, sum_add_distrib, ← mul_sum, sum_const,
          card_univ, hcard_src_tc, smul_eq_mul]
      calc (∑ A_src : TCNetwork {x : Fin n // x ∈ S} i,
             ∑ A_tgt : TCNetwork {x : Fin n // x ∉ S} j,
             ∑ b : BucketPartition (TreeEdges (Quotient.out A_src).1) c,
             ∑ tc : TargetChoice (FreeTreeNodes (Quotient.out A_tgt).1) c,
               targetChoiceWeight tc *
                 (mergeInsertNet (Quotient.out A_src).1 (Quotient.out A_tgt).1
                   eL b tc).nonFreeLeafCount)
          = (∑ A_src : TCNetwork {x : Fin n // x ∈ S} i,
             ∑ A_tgt : TCNetwork {x : Fin n // x ∉ S} j,
               ((tcNonFreeLeafCount A_src * (Q₀ * S₀) +
                   (m - tcNonFreeLeafCount A_src) * (Q₀ * S₃)) +
                (tcNonFreeLeafCount A_tgt * (Q₀ * S₀) +
                   (n - m - tcNonFreeLeafCount A_tgt) * (T₄ * S₀)))) :=
            sum_congr rfl fun A_src _ ↦ sum_congr rfl fun A_tgt _ ↦ hpair A_src A_tgt
        _ = tcCount (n - m) j * (countH m i * (Q₀ * S₁) + m * (Q₀ * S₃) * tcCount m i) +
            tcCount m i * (countH (n - m) j * (T₂ * S₀) +
              (n - m) * (T₄ * S₀) * tcCount (n - m) j) := by
            rw [hsplit2, hsum_A_src, hsum_A_tgt, h1_comb, h2_comb]
        _ = Q₀ * S₁ * countH m i * tcCount (n - m) j +
            T₂ * S₀ * tcCount m i * countH (n - m) j +
            (m * (Q₀ * S₃) + (n - m) * (T₄ * S₀)) * tcCount m i * tcCount (n - m) j := by
            ring
        _ = _ := by
            dsimp only [S₃, T₄]
            split_ifs <;> ring

private noncomputable def bundleWeightTerm (L : Type*) [Fintype L] [DecidableEq L]
    (k : ℕ) (x : RootSplitBundle L k) : ℕ :=
  targetChoiceWeight x.2.2.2.2.2.2 *
    (mergeInsertNet (Quotient.out x.2.2.2.1).1 (Quotient.out x.2.2.2.2.1).1
      (Equiv.sumCompl (· ∈ x.1)) x.2.2.2.2.2.1 x.2.2.2.2.2.2).nonFreeLeafCount

private theorem rootSplitBundleEquiv_apply (L : Type*) [Fintype L] [DecidableEq L]
    (hn : 2 ≤ Fintype.card L) (k : ℕ) (x : RootSplitBundle L k) :
    rootSplitBundleEquiv hn k x = rootSplitBundleMap L x := by
  rfl

private theorem bundleWeightTerm_eq (L : Type*) [Fintype L] [DecidableEq L]
    (hn : 2 ≤ Fintype.card L) (k : ℕ) (x : RootSplitBundle L k) :
    (@ite ℕ (rootSplitBundleEquiv hn k x).isCaseT (Classical.propDecidable _) 1 2) *
      tcNonFreeLeafCount (rootSplitProj (rootSplitBundleEquiv hn k x)) =
    bundleWeightTerm L k x := by
  rcases x with ⟨S, i, j, A_src, A_tgt, b, tc⟩
  refine congrArg₂ (· * ·)
    (weight_rootSplitBundleMap L S i j A_src A_tgt b tc)
    ((congrArg tcNonFreeLeafCount (rootSplitProj_rootSplitBundleMap L S i j A_src A_tgt b tc)).trans
      (tcNonFreeLeafCount_toTCNetwork _ _ _))

private theorem sum_bundleWeightTerm_eq_sum_S (n k : ℕ) :
    (∑ x : RootSplitBundle (Fin n) k, bundleWeightTerm (Fin n) k x) =
      ∑ S : Finset (Fin n), innerSetSum n k S := by
  classical
  dsimp only [bundleWeightTerm, innerSetSum]
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun A_src _ ↦ ?_
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun A_tgt _ ↦ ?_
  rw [Fintype.sum_prod_type]

/-- Proposition `prop:forcing` (`eq:forcing`): recurrence for counting non-free leaves `H(n, k)`
for all `2 ≤ n` and `0 ≤ k < n`. -/
theorem nonFreeLeafCount_recurrence {n k : ℕ} (hn : 2 ≤ n) (_hk : k < n) :
    2 * countH n k = ∑ m ∈ Icc 1 (n - 1), ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i),
      (kernelK1 n m (n - m) i j (k - i - j) * countH m i * tcCount (n - m) j +
       kernelK2 n m (n - m) i j (k - i - j) * tcCount m i * countH (n - m) j +
       (m * kernelK3 n m (n - m) i j (k - i - j) +
         (n - m) * kernelK4 n m (n - m) i j (k - i - j)) *
         tcCount m i * tcCount (n - m) j) := by
  classical
  have hn_fin : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  have hstart : 2 * countH n k = ∑ S : Finset (Fin n), innerSetSum n k S := by
    rw [countH_def, ← sum_weighted_rootSplitTC_mul (k := k) hn_fin tcNonFreeLeafCount]
    have hbij : (∑ x : RootSplitBundle (Fin n) k, bundleWeightTerm (Fin n) k x) =
        ∑ r : RootSplitTC (Fin n) k,
          (@ite ℕ r.isCaseT (Classical.propDecidable _) 1 2) *
            tcNonFreeLeafCount (rootSplitProj r) :=
      Fintype.sum_equiv (rootSplitBundleEquiv hn_fin k)
        (bundleWeightTerm (Fin n) k)
        (fun r ↦ (@ite ℕ r.isCaseT (Classical.propDecidable _) 1 2) *
          tcNonFreeLeafCount (rootSplitProj r))
        fun x ↦ (bundleWeightTerm_eq (Fin n) hn_fin k x).symm
    exact hbij.symm.trans (sum_bundleWeightTerm_eq_sum_S n k)
  rw [hstart]
  have huniv_S : (Finset.univ : Finset (Finset (Fin n))) =
      (range (n + 1)).biUnion (fun m ↦ powersetCard m Finset.univ) := by
    ext S
    simp only [mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨fun _ ↦ ⟨S.card, Nat.lt_succ_of_le (by simpa using card_le_univ S),
      subset_univ S, rfl⟩, fun _ ↦ mem_univ S⟩
  have hdisj_S : (range (n + 1) : Set ℕ).PairwiseDisjoint
      (fun m ↦ powersetCard m (Finset.univ : Finset (Fin n))) := fun m₁ _ m₂ _ hne ↦
    Finset.disjoint_left.mpr fun S h₁ h₂ ↦
      hne ((mem_powersetCard.mp h₁).2.symm.trans (mem_powersetCard.mp h₂).2)
  rw [huniv_S, sum_biUnion hdisj_S, sum_range_succ]
  conv_lhs => arg 1; arg 1; rw [show n = (n - 1) + 1 by omega]
  rw [sum_range_succ']
  have hm0 : ∀ S ∈ powersetCard 0 (Finset.univ : Finset (Fin n)), innerSetSum n k S = 0 :=
    fun S hS ↦ by
    dsimp only [innerSetSum]
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
    have hcard0 : Fintype.card {x : Fin n // x ∈ S} = 0 := by
      rw [Fintype.card_coe]; exact (mem_powersetCard.mp hS).2
    have hemp : IsEmpty (TCNetwork {x : Fin n // x ∈ S} i.1) := by
      rw [← Fintype.card_eq_zero_iff, card_tcNetwork_eq, hcard0, tcCount_eq_zero_zero]
    exact Fintype.sum_eq_zero _ fun x ↦ hemp.elim x
  have hmn : ∀ S ∈ powersetCard n (Finset.univ : Finset (Fin n)), innerSetSum n k S = 0 :=
    fun S hS ↦ by
    dsimp only [innerSetSum]
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ sum_eq_zero fun A_src _ ↦ ?_
    have hcard0 : Fintype.card {x : Fin n // x ∉ S} = 0 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
        (mem_powersetCard.mp hS).2, Nat.sub_self]
    have hemp : IsEmpty (TCNetwork {x : Fin n // x ∉ S} j.1) := by
      rw [← Fintype.card_eq_zero_iff, card_tcNetwork_eq, hcard0, tcCount_eq_zero_zero]
    exact Fintype.sum_eq_zero _ fun x ↦ hemp.elim x
  rw [sum_eq_zero hm0, sum_eq_zero hmn, add_zero, add_zero]
  have hIcc : Icc 1 (n - 1) = (range (n - 1)).map ⟨(· + 1), Nat.succ_injective⟩ := by
    ext m; simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  rw [hIcc, sum_map]
  refine sum_congr rfl fun m' hm' ↦ ?_
  set m := m' + 1
  have hm_lt : m < n := by rw [mem_range] at hm'; omega
  have hinner : ∀ S ∈ powersetCard m (Finset.univ : Finset (Fin n)),
      innerSetSum n k S =
      ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i),
        (2 ^ (k - i - j) * Nat.choose (n - m - j) (k - i - j) *
            (2 * m + i - 2).ascFactorial (k - i - j) * countH m i * tcCount (n - m) j +
         2 ^ (k - i - j) * Nat.choose (n - m - j - 1) (k - i - j) *
            (2 * m + i - 1).ascFactorial (k - i - j) * tcCount m i * countH (n - m) j +
         (m * (if k - i - j = 0 then 0 else
            2 ^ (k - i - j) * Nat.choose (n - m - j) (k - i - j) * (k - i - j) *
              (2 * m + i - 1).ascFactorial (k - i - j - 1)) +
          (n - m) * (if k - i - j = 0 then 0 else
            2 ^ (k - i - j) * Nat.choose (n - m - j - 1) (k - i - j - 1) *
              (2 * m + i - 1).ascFactorial (k - i - j))) *
            tcCount m i * tcCount (n - m) j) :=
    fun S hS ↦ innerSetSum_eq hm_lt S (mem_powersetCard.mp hS).2
  rw [sum_congr rfl hinner, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul,
    mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [kernelK1_def, kernelK2_def, kernelK3_def, kernelK4_def]
  cases hc : k - i - j with
  | zero => simp only [↓reduceIte, mul_zero, zero_mul, add_zero]; ring
  | succ c' => simp only [Nat.add_one_ne_zero, ↓reduceIte]; ring

end Papers.arxiv_2609_04979
