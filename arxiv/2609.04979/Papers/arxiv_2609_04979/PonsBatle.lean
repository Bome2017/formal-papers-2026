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

public import Papers.arxiv_2609_04979.NonFreeForcing
public import Papers.arxiv_2609_04979.CandidateRecurrence

/-!
# The Pons–Batle Identity for Counting Tree-Child Networks

Formalizes Theorem 6.4 (Section 6) of Yu and Zhang (`arXiv:2609.04979`), proving by strong
induction on `n` that `H(n, k) = Φ(n, k)` for all `1 ≤ n` and `0 ≤ k < n`, and hence deducing
the Pons–Batle identity in both `ℕ` and `ℚ` for all `2 ≤ n` and `0 ≤ k < n`.

## Main declarations

- `countH_eq_candPhi`: `countH n k = candPhi n k` for all `1 ≤ n` and `k < n`.
- `countHIdentity_holds`: Equation `eqn66` (`CountHIdentity n k`) for all `1 ≤ n` and `k < n`.
- `ponsBatleIdentity_holds`, `ponsBatle_recurrence_nat`: integer (`ℕ`) form of the Pons–Batle
  identity for all `2 ≤ n` and `k < n`.
- `ponsBatleIdentityRat_holds`, `ponsBatle_recurrence_rat`: rational (`ℚ`) form of the Pons–Batle
  identity (Equation `conjecture`) for all `2 ≤ n` and `k < n`.
- `ponsBatle_nonvacuous`: concrete witness instantiation on `1` and `2` taxa.
-/

public section

namespace Papers.arxiv_2609_04979

open Finset

/-- Strong induction on `n`: `H(n, k) = Φ(n, k)` for all `1 ≤ n` and `0 ≤ k < n`. -/
theorem countH_eq_candPhi : ∀ (n k : ℕ), 1 ≤ n → k < n → countH n k = candPhi n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k hn hk
    rcases eq_or_lt_of_le hn with rfl | hn2
    · obtain rfl : k = 0 := by omega
      rw [countH_one_zero, candPhi_zero]
    · have hH := nonFreeLeafCount_recurrence hn2 hk
      have hPhi := candPhi_recurrence hn2 hk
      have hrhs : (∑ m ∈ Icc 1 (n - 1), ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i),
          (kernelK1 n m (n - m) i j (k - i - j) * countH m i * tcCount (n - m) j +
           kernelK2 n m (n - m) i j (k - i - j) * tcCount m i * countH (n - m) j +
           (m * kernelK3 n m (n - m) i j (k - i - j) +
             (n - m) * kernelK4 n m (n - m) i j (k - i - j)) *
             tcCount m i * tcCount (n - m) j)) =
          (∑ m ∈ Icc 1 (n - 1), ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1 - i),
          (kernelK1 n m (n - m) i j (k - i - j) * candPhi m i * tcCount (n - m) j +
           kernelK2 n m (n - m) i j (k - i - j) * tcCount m i * candPhi (n - m) j +
           (m * kernelK3 n m (n - m) i j (k - i - j) +
             (n - m) * kernelK4 n m (n - m) i j (k - i - j)) *
             tcCount m i * tcCount (n - m) j)) := by
        refine sum_congr rfl fun m hm ↦ sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
        rw [mem_Icc] at hm
        have hm1 : 1 ≤ m := hm.1
        have hmn : m < n := by omega
        have hp1 : 1 ≤ n - m := by omega
        have hpn : n - m < n := by omega
        have hmi : countH m i = candPhi m i := by
          rcases lt_or_ge i m with him | him
          · exact ih m hmn i hm1 him
          · rw [countH_eq_zero_of_le him, candPhi_eq_zero_of_le him]
        have hpj : countH (n - m) j = candPhi (n - m) j := by
          rcases lt_or_ge j (n - m) with hjp | hjp
          · exact ih (n - m) hpn j hp1 hjp
          · rw [countH_eq_zero_of_le hjp, candPhi_eq_zero_of_le hjp]
        rw [hmi, hpj]
      have h2eq : 2 * countH n k = 2 * candPhi n k := hH.trans (hrhs.trans hPhi.symm)
      omega

/-- Equation `eqn66` (`CountHIdentity n k`):
`H(n, k) = k a_{n, k} + (n - k)(n - k + 1) a_{n, k - 1}` for all `1 ≤ n` and `0 ≤ k < n`. -/
theorem countHIdentity_holds {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) : CountHIdentity n k :=
  (countHIdentity_iff_eq_candPhi n k).mpr (countH_eq_candPhi n k hn hk)

/-- The Pons–Batle identity in `ℕ` (`PonsBatleIdentity n k`) for all `2 ≤ n` and `0 ≤ k < n`. -/
theorem ponsBatleIdentity_holds {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) : PonsBatleIdentity n k :=
  forall_ponsBatleIdentity_iff_forall_countHIdentity.mpr
    (fun _ _ hm hj ↦ countHIdentity_holds hm hj) n k hn hk

/-- Expanded integer (`ℕ`) form of the Pons–Batle recurrence for all `2 ≤ n` and `0 ≤ k < n`. -/
theorem ponsBatle_recurrence_nat {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    (n - k) * tcCount n k =
      (if k = 0 then 0 else (n - k) * (n - k + 1) * tcCount n (k - 1)) +
      n * (2 * n + k - 3) * tcCount (n - 1) k :=
  (ponsBatleIdentity_def n k).mp (ponsBatleIdentity_holds hn hk)

/-- The Pons–Batle identity in `ℚ` (`PonsBatleIdentityRat n k`) for all `2 ≤ n` and `0 ≤ k < n`. -/
theorem ponsBatleIdentityRat_holds {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    PonsBatleIdentityRat n k :=
  (ponsBatleIdentity_iff_rat hk).mp (ponsBatleIdentity_holds hn hk)

/-- Main Theorem (Theorem 6.4 / Equation `conjecture` of Yu and Zhang, `arXiv:2609.04979`):
for all `n ≥ 2` and `0 ≤ k < n`,
$$
  a_{n,k} = (n - k + 1)\,a_{n,k-1} + \frac{n(2n + k - 3)}{n - k}\,a_{n-1,k}.
$$ -/
theorem ponsBatle_recurrence_rat {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    (tcCount n k : ℚ) =
      (if k = 0 then 0 else ((n - k + 1 : ℚ) * tcCount n (k - 1))) +
      (n * (2 * n + k - 3) : ℚ) / (n - k : ℚ) * tcCount (n - 1) k :=
  (ponsBatleIdentityRat_def n k).mp (ponsBatleIdentityRat_holds hn hk)

/-- Non-vacuity witness: concrete `TCNetwork` representatives exist on `1` and `2` taxa, including
both trees (`k = 0`) and reticulate networks (`k = 1`, where `0 < tcCount 2 1` and
`0 < countH 2 1`), and satisfy the Pons–Batle identity on non-degenerate `k ≥ 1` instances. -/
theorem ponsBatle_nonvacuous :
    0 < tcCount 1 0 ∧ 0 < tcCount 2 0 ∧ 0 < tcCount 2 1 ∧ 0 < countH 2 1 ∧
      PonsBatleIdentityRat 2 0 ∧ PonsBatleIdentityRat 2 1 := by
  have h1 : 0 < tcCount 1 0 := by rw [tcCount_one_zero]; exact Nat.zero_lt_one
  let eL : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
    { toFun := fun | .inl _ => ⟨0, by decide⟩ | .inr _ => ⟨1, by decide⟩
      invFun := fun i ↦ if i.1 = 0 then .inl ⟨0, by decide⟩ else .inr ⟨0, by decide⟩
      left_inv := fun | .inl ⟨0, _⟩ => rfl | .inr ⟨0, _⟩ => rfl
      right_inv := fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl }
  let b0 : BucketPartition (TreeEdges singleTaxonNetwork) 0 :=
    { buckets := fun _ ↦ []
      nodup := fun _ ↦ List.nodup_nil
      disjoint := fun _ _ _ ↦ List.disjoint_nil_left _
      exists_mem := fun r ↦ Fin.elim0 r }
  let tc0 : TargetChoice (FreeTreeNodes singleTaxonNetwork) 0 :=
    Sum.inl ⟨⟨∅, Finset.card_empty⟩, fun x ↦ (Finset.notMem_empty x.1 x.2).elim⟩
  let N2 := mergeInsertNet singleTaxonNetwork singleTaxonNetwork eL b0 tc0
  have hTC2 : N2.IsTreeChild :=
    mergeInsertNet_isTreeChild _ _ eL b0 tc0
      singleTaxonNetwork_isTreeChild singleTaxonNetwork_isTreeChild
  have hret2 : N2.reticCount = 0 := by
    rw [mergeInsertNet_reticCount, singleTaxonNetwork_reticCount]
  have h20 : 0 < tcCount 2 0 := by
    rw [tcCount_def]
    exact Fintype.card_pos_iff.mpr ⟨toTCNetwork N2 hTC2 hret2⟩
  have hrec21 := ponsBatle_recurrence_nat (n := 2) (k := 1) (by decide) (by decide)
  simp only [Nat.reduceSub, Nat.reduceAdd, one_mul, Nat.one_ne_zero, ↓reduceIte,
    Nat.sub_self, Nat.mul_zero, tcCount_eq_zero_of_le (le_refl 1), add_zero] at hrec21
  have h21 : 0 < tcCount 2 1 := by omega
  have hH21 : 0 < countH 2 1 := by
    have hid := (countHIdentity_def 2 1).mp (countHIdentity_holds (by decide) (by decide))
    simp only [Nat.one_ne_zero, ↓reduceIte, one_mul] at hid
    omega
  exact ⟨h1, h20, h21, hH21, ponsBatleIdentityRat_holds (by decide) (by decide),
    ponsBatleIdentityRat_holds (by decide) (by decide)⟩

end Papers.arxiv_2609_04979
