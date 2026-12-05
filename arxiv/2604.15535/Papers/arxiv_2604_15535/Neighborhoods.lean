module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anagha Khiste, Ganesh Tarte, Vinayak Joshi,
   "A Proof of the Conjecture on complemented zero-divisor graphs of semigroups",
   arXiv:2604.15535, https://arxiv.org/abs/2604.15535. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15535.Basic

import Mathlib.Data.Nat.Choose.Sum

/-!
# Strata Partition and Exact Neighborhood Degrees for Uniquely Complemented Zero-Divisor Graphs

Second stage of the structure analysis for commutative semigroups with zero `S` whose
zero-divisor graph `G(S) = Semigroup.zeroDivisorGraph S` is uniquely complemented with
unique complements and clique number `n ≥ 3`:

1. **Product injectivity and strata `A_k`**:
   `Papers.arxiv_2604_15535.finsetProd_complement_injective`
   shows distinct nonempty subsets `I ≠ J ⊆ Fin n` yield distinct products `∏_{r ∈ I} b r`, so the
   strata `Papers.arxiv_2604_15535.strataSet b k` (`1 ≤ k ≤ n - 1`) are nonempty, pairwise
   disjoint subsets of `Semigroup.nonZeroZeroDivisors S` consisting of idempotent elements, with
   `A₁ = Set.range b` and `A_{n-1} = Set.range a`.
2. **Complements within `⋃ A_k`**: every `x ∈ A_p` (`1 ≤ p ≤ n - 1`) has unique orthogonal
   complement `huniq.complement x ∈ A_{n-p}`.
3. **Neighborhood layer sets `N_j(x)`**: `layerNeighborSet G A n k j x = A_{n-k+j} ∩ N(x)`
   has cardinality `k.choose j` for `x ∈ A_k` and `0 ≤ j < k`, yielding the universal lower bound
   `2 ^ k - 1` on `|N(x)|` and `G.degree x`.
4. **Exact clique and intermediate neighborhoods**: `N(a i) = ⋃ j < n - 1, N_j(a i)` of size
   `2 ^ (n - 1) - 1`, and for `2 ≤ k ≤ n - 2` and `x ∈ A_k`, `N(x) = ⋃ j < k, N_j(x)` of size
   `2 ^ k - 1`.

## Main declarations

- `Papers.arxiv_2604_15535.finsetProd_complement_injective`
- `Papers.arxiv_2604_15535.strataSet`, `Papers.arxiv_2604_15535.strataSet_def`,
  `Papers.arxiv_2604_15535.mem_strataSet_iff`
- `Papers.arxiv_2604_15535.strataSet_nonempty`, `Papers.arxiv_2604_15535.strataSet_disjoint`,
  `Papers.arxiv_2604_15535.mul_self_of_mem_strataSet`
- `Papers.arxiv_2604_15535.exists_isOrthogonal_mem_strataSet`,
  `Papers.arxiv_2604_15535.complement_mem_strataSet_of_mem_strataSet`
- `Papers.arxiv_2604_15535.layerNeighborSet`, `Papers.arxiv_2604_15535.layerNeighborSet_def`,
  `Papers.arxiv_2604_15535.mem_layerNeighborSet_iff`
- `Papers.arxiv_2604_15535.natCard_layerNeighborSet`,
  `Papers.arxiv_2604_15535.natCard_biUnion_layerNeighborSet`,
  `Papers.arxiv_2604_15535.enatCard_neighborSet_ge_of_mem_strataSet`
- `Papers.arxiv_2604_15535.neighborSet_clique_eq_biUnion_layerNeighborSet`,
  `Papers.arxiv_2604_15535.natCard_neighborSet_clique_eq`,
  `Papers.arxiv_2604_15535.degree_clique_eq`
- `Papers.arxiv_2604_15535.neighborSet_strata_eq_biUnion_layerNeighborSet`,
  `Papers.arxiv_2604_15535.natCard_neighborSet_strata_eq`,
  `Papers.arxiv_2604_15535.degree_strata_eq`
- `Papers.arxiv_2604_15535.neighborSet_mem_strataSet_eq_biUnion_layerNeighborSet`,
  `Papers.arxiv_2604_15535.natCard_neighborSet_mem_strataSet_eq`

## Source correspondence

`Proof_of_-_Conjucture_3_17_April-2026.tex` (compiled lines 1–963):
- Section 2, Observation `(7)` and Equation `(G)`:
  `Papers.arxiv_2604_15535.finsetProd_complement_injective`.
- Section 2, Observation `(8)`: `Papers.arxiv_2604_15535.strataSet`,
  `Papers.arxiv_2604_15535.strataSet_nonempty`, `Papers.arxiv_2604_15535.strataSet_disjoint`,
  `Papers.arxiv_2604_15535.mul_self_of_mem_strataSet`,
  `Papers.arxiv_2604_15535.strataSet_one_eq_range`,
  `Papers.arxiv_2604_15535.strataSet_pred_eq_range`.
- Section 2, Observation `(9)` and Equation `(H)`:
  `Papers.arxiv_2604_15535.exists_isOrthogonal_mem_strataSet`,
  `Papers.arxiv_2604_15535.complement_mem_strataSet_of_mem_strataSet`.
- Section 2, Observation `(10)`: `Papers.arxiv_2604_15535.layerNeighborSet`,
  `Papers.arxiv_2604_15535.mem_layerNeighborSet_iff_exists_subset`,
  `Papers.arxiv_2604_15535.natCard_layerNeighborSet`,
  `Papers.arxiv_2604_15535.natCard_biUnion_layerNeighborSet`,
  `Papers.arxiv_2604_15535.enatCard_neighborSet_ge_of_mem_strataSet`.
- Section 2, Observation `(11)`:
  `Papers.arxiv_2604_15535.neighborSet_clique_eq_biUnion_layerNeighborSet`,
  `Papers.arxiv_2604_15535.natCard_neighborSet_clique_eq`,
  `Papers.arxiv_2604_15535.degree_clique_eq`.
- Section 2, Observation `(12)`:
  `Papers.arxiv_2604_15535.neighborSet_strata_eq_biUnion_layerNeighborSet`,
  `Papers.arxiv_2604_15535.natCard_neighborSet_strata_eq`,
  `Papers.arxiv_2604_15535.degree_strata_eq`.
-/

public section

namespace Papers.arxiv_2604_15535

open Semigroup

section StrataAndComplements

variable {S : Type*} [SemigroupWithZero S] [IsMulCommutative S]

private lemma not_forall_adj_nClique {n : ℕ}
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 1 ≤ n)
    (c : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (hc : (Semigroup.zeroDivisorGraph S).IsClique (Set.range c))
    {w : Semigroup.nonZeroZeroDivisors S} (hw : w ∉ Set.range c)
    (hadj : ∀ r : Fin n, (Semigroup.zeroDivisorGraph S).Adj w (c r)) :
    False := by
  classical
  let t : Finset (Semigroup.nonZeroZeroDivisors S) := insert w (Finset.univ.image c)
  have hw_img : w ∉ Finset.univ.image c := fun hmem ↦ by
    rw [Finset.mem_image] at hmem
    obtain ⟨k, _, rfl⟩ := hmem
    exact hw ⟨k, rfl⟩
  have ht_card : t.card = n + 1 := by
    dsimp [t]
    rw [Finset.card_insert_of_notMem hw_img, Finset.card_image_of_injective _ c.injective,
      Finset.card_fin]
  have ht_clique : (Semigroup.zeroDivisorGraph S).IsClique (t : Set _) := by
    intro u hu v hv huv
    simp only [t, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range] at hu hv
    rcases hu with rfl | ⟨i, rfl⟩
    · rcases hv with rfl | ⟨j, rfl⟩
      · exact absurd rfl huv
      · exact hadj j
    · rcases hv with rfl | ⟨j, rfl⟩
      · exact (hadj i).symm
      · exact hc ⟨i, rfl⟩ ⟨j, rfl⟩ huv
  have hne : (Semigroup.zeroDivisorGraph S).cliqueNum ≠ 0 := by omega
  have hle := ht_clique.card_le_cliqueNum_of_ne_zero hne
  rw [ht_card, hclique] at hle
  omega

/-- Subset-product injectivity: distinct nonempty index subsets `I, J ⊆ Fin n` yield distinct
semigroup products of `b r = huniq.complement (a r)`. -/
theorem finsetProd_complement_injective
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {I J : Finset (Fin n)} (hI : I.Nonempty) (hJ : J.Nonempty)
    (heq : Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) I hI =
      Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) J hJ) :
    I = J := by
  ext s
  refine ⟨fun hsI ↦ by_contra fun hsJ ↦ ?_, fun hsJ ↦ by_contra fun hsI ↦ ?_⟩
  · have h0 : (a s).1 * Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) I hI = 0 :=
      nClique_mul_finsetProd_complement_eq_zero_of_mem huniq a hI hsI
    have h1 : (a s).1 * Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) J hJ = (a s).1 :=
      nClique_mul_finsetProd_complement_eq_self_of_notMem huniq hclique hn a ha hJ hsJ
    rw [heq, h1] at h0
    exact (a s).2.1 h0
  · have h0 : (a s).1 * Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) J hJ = 0 :=
      nClique_mul_finsetProd_complement_eq_zero_of_mem huniq a hJ hsJ
    have h1 : (a s).1 * Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) I hI = (a s).1 :=
      nClique_mul_finsetProd_complement_eq_self_of_notMem huniq hclique hn a ha hI hsI
    rw [← heq, h1] at h0
    exact (a s).2.1 h0

/-- The `k`-th product stratum `A_k` generated by an `n`-family `b` in
`Semigroup.nonZeroZeroDivisors S`: elements of the form `∏_{r ∈ I} b r` with `I.card = k` and
`I.Nonempty`. -/
@[expose] def strataSet {n : ℕ} (b : Fin n → Semigroup.nonZeroZeroDivisors S) (k : ℕ) :
    Set (Semigroup.nonZeroZeroDivisors S) :=
  {x : Semigroup.nonZeroZeroDivisors S |
    ∃ (I : Finset (Fin n)) (hI : I.Nonempty),
      I.card = k ∧ x.1 = Semigroup.finsetProd (fun r ↦ (b r).1) I hI}

/-- Definitional expansion of `Papers.arxiv_2604_15535.strataSet`. -/
theorem strataSet_def {n : ℕ} (b : Fin n → Semigroup.nonZeroZeroDivisors S) (k : ℕ) :
    strataSet b k = {x : Semigroup.nonZeroZeroDivisors S |
      ∃ (I : Finset (Fin n)) (hI : I.Nonempty),
        I.card = k ∧ x.1 = Semigroup.finsetProd (fun r ↦ (b r).1) I hI} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2604_15535.strataSet`. -/
@[simp, grind =]
theorem mem_strataSet_iff {n : ℕ} {b : Fin n → Semigroup.nonZeroZeroDivisors S} {k : ℕ}
    {x : Semigroup.nonZeroZeroDivisors S} :
    x ∈ strataSet b k ↔
      ∃ (I : Finset (Fin n)) (hI : I.Nonempty),
        I.card = k ∧ x.1 = Semigroup.finsetProd (fun r ↦ (b r).1) I hI :=
  Iff.rfl

/-- Every nonempty proper subset product of `huniq.complement (a r)` lies in
`strataSet b I.card`. -/
theorem finsetProd_complement_mem_strataSet
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {I : Finset (Fin n)} (hI : I.Nonempty) (hI_nu : I ≠ Finset.univ) :
    (⟨Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) I hI,
        finsetProd_complement_mem_nonZeroZeroDivisors huniq hclique hn a ha hI hI_nu⟩ :
        Semigroup.nonZeroZeroDivisors S) ∈
      strataSet (fun r ↦ huniq.complement (a r)) I.card :=
  ⟨I, hI, rfl, rfl⟩

/-- Every singleton factor `b i` lies in `strataSet b 1`. -/
theorem complement_mem_strataSet_one {n : ℕ} (b : Fin n → Semigroup.nonZeroZeroDivisors S)
    (i : Fin n) : b i ∈ strataSet b 1 := by
  refine ⟨{i}, Finset.singleton_nonempty i, Finset.card_singleton i, ?_⟩
  rw [Semigroup.finsetProd_singleton]

/-- `strataSet b 1 = Set.range b`. -/
theorem strataSet_one_eq_range {n : ℕ} (b : Fin n → Semigroup.nonZeroZeroDivisors S) :
    strataSet b 1 = Set.range b := by
  ext x
  refine ⟨fun ⟨I, hI, hcard, hval⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ complement_mem_strataSet_one b i⟩
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
  refine ⟨i, Subtype.ext ?_⟩
  simpa only [Semigroup.finsetProd_singleton] using hval.symm

/-- Every clique vertex `a i` lies in `strataSet (fun r ↦ huniq.complement (a r)) (n - 1)`. -/
theorem clique_mem_strataSet_pred
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    (i : Fin n) :
    a i ∈ strataSet (fun r ↦ huniq.complement (a r)) (n - 1) := by
  have he : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    omega)
  refine ⟨Finset.univ.erase i, he, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  · exact (finsetProd_erase_complement_eq_clique huniq hclique hn a ha i).symm

/-- `strataSet (fun r ↦ huniq.complement (a r)) (n - 1) = Set.range a`. -/
theorem strataSet_pred_eq_range
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a)) :
    strataSet (fun r ↦ huniq.complement (a r)) (n - 1) = Set.range a := by
  ext x
  refine ⟨fun ⟨I, hI, hcard, hval⟩ ↦ ?_,
    fun ⟨i, hi⟩ ↦ hi ▸ clique_mem_strataSet_pred huniq hclique hn a ha i⟩
  have hcomp_card : (Iᶜ).card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hcard]
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcomp_card
  have hI_eq : I = Finset.univ.erase i := by
    ext r
    have hmem : r ∈ Iᶜ ↔ r = i := by rw [hi, Finset.mem_singleton]
    simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_univ, and_true] at hmem ⊢
    tauto
  subst hI_eq
  refine ⟨i, Subtype.ext ?_⟩
  simpa only [finsetProd_erase_complement_eq_clique huniq hclique hn a ha i] using hval.symm

/-- Every stratum `strataSet b k` for `1 ≤ k ≤ n - 1` is nonempty. -/
theorem strataSet_nonempty
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
    (strataSet (fun r ↦ huniq.complement (a r)) k).Nonempty := by
  have hk_le : k ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_fin]
    omega
  obtain ⟨I, _, hI_card⟩ := Finset.exists_subset_card_eq hk_le
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  have hI_nu : I ≠ Finset.univ := fun h ↦ by
    have hcard := congrArg Finset.card h
    rw [hI_card, Finset.card_fin] at hcard
    omega
  exact ⟨⟨Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) I hI_ne,
      finsetProd_complement_mem_nonZeroZeroDivisors huniq hclique hn a ha hI_ne hI_nu⟩,
    I, hI_ne, hI_card, rfl⟩

/-- Distinct strata `strataSet b p` and `strataSet b q` (`p ≠ q`) are disjoint. -/
theorem strataSet_disjoint
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {p q : ℕ} (hpq : p ≠ q) :
    Disjoint (strataSet (fun r ↦ huniq.complement (a r)) p)
      (strataSet (fun r ↦ huniq.complement (a r)) q) := by
  rw [Set.disjoint_iff]
  rintro x ⟨⟨I, hI, rfl, hxI⟩, ⟨J, hJ, rfl, hxJ⟩⟩
  have hIJ := finsetProd_complement_injective huniq hclique hn a ha hI hJ (hxI.symm.trans hxJ)
  exact hpq (congrArg Finset.card hIJ)

/-- Every element in any stratum `strataSet b k` is multiplicatively idempotent
(`x.1 * x.1 = x.1`). -/
theorem mul_self_of_mem_strataSet
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {k : ℕ} {x : Semigroup.nonZeroZeroDivisors S}
    (hx : x ∈ strataSet (fun r ↦ huniq.complement (a r)) k) :
    x.1 * x.1 = x.1 := by
  classical
  obtain ⟨I, hI, _, hxI⟩ := hx
  rw [hxI]
  have hidem : ∀ r ∈ I, (huniq.complement (a r)).1 * (huniq.complement (a r)).1 =
      (huniq.complement (a r)).1 := fun r _ ↦
    complement_mul_self_of_nClique huniq hclique hn a ha r
  have hmul := Semigroup.finsetProd_mul_finsetProd_of_idem
    (fun r ↦ (huniq.complement (a r)).1) hI hI hidem
  exact hmul.trans (Semigroup.finsetProd_congr (Finset.union_self I) _ hI fun _ _ ↦ rfl)

/-- Two complementary nonempty products `x = ∏_{r ∈ I} b r` and `y = ∏_{r ∈ Iᶜ} b r` are
orthogonal in `Semigroup.zeroDivisorGraph S`. -/
theorem isOrthogonal_finsetProd_compl
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {I : Finset (Fin n)} (hI : I.Nonempty) (hIc : Iᶜ.Nonempty)
    (hI_nu : I ≠ Finset.univ) (hIc_nu : Iᶜ ≠ Finset.univ) :
    let b : Fin n → S := fun r ↦ (huniq.complement (a r)).1
    let x : Semigroup.nonZeroZeroDivisors S :=
      ⟨Semigroup.finsetProd b I hI,
        finsetProd_complement_mem_nonZeroZeroDivisors huniq hclique hn a ha hI hI_nu⟩
    let y : Semigroup.nonZeroZeroDivisors S :=
      ⟨Semigroup.finsetProd b Iᶜ hIc,
        finsetProd_complement_mem_nonZeroZeroDivisors huniq hclique hn a ha hIc hIc_nu⟩
    (Semigroup.zeroDivisorGraph S).IsOrthogonal x y := by
  intro b x y
  let _ : NeZero n := ⟨by omega⟩
  have hxy_ne : x ≠ y := fun h ↦ by
    have hIJ := finsetProd_complement_injective huniq hclique hn a ha hI hIc
      (congrArg Subtype.val h)
    obtain ⟨r, hr⟩ := hI
    have hrc : r ∈ Iᶜ := hIJ ▸ hr
    exact (Finset.mem_compl.mp hrc) hr
  have hxy_mul : x.1 * y.1 = 0 := by
    have hu := Semigroup.finsetProd_union_disjoint b hI hIc disjoint_compl_right
    have huni : I ∪ Iᶜ = Finset.univ := Finset.union_compl I
    have huniv0 := finsetProd_univ_complement_eq_zero huniq hclique hn a ha
    have hcongr :
        Semigroup.finsetProd b (I ∪ Iᶜ) (hI.mono Finset.subset_union_left) =
          Semigroup.finsetProd b Finset.univ Finset.univ_nonempty :=
      Semigroup.finsetProd_congr huni (hI.mono Finset.subset_union_left)
        Finset.univ_nonempty fun _ _ ↦ rfl
    exact hu.symm.trans (hcongr.trans huniv0)
  have hadj : (Semigroup.zeroDivisorGraph S).Adj x y := ⟨hxy_ne, hxy_mul⟩
  refine ⟨hadj, fun d ⟨hxd, hyd⟩ ↦ ?_⟩
  have hdx0 : d.1 * x.1 = 0 := (Semigroup.zeroDivisorGraph_adj.mp hxd.symm).2
  have hdy0 : d.1 * y.1 = 0 := (Semigroup.zeroDivisorGraph_adj.mp hyd.symm).2
  have hda : ∀ t : Fin n, d.1 * (a t).1 = 0 := fun t ↦ by
    by_cases ht : t ∈ I
    · have ht_not : t ∉ Iᶜ := Finset.notMem_compl.mpr ht
      have habs := nClique_mul_finsetProd_complement_eq_self_of_notMem huniq hclique hn a ha
        hIc ht_not
      calc d.1 * (a t).1 = d.1 * ((a t).1 * y.1) := by rw [habs]
        _ = (d.1 * y.1) * (a t).1 := by
          rw [mul_comm' (a t).1 y.1, mul_assoc]
        _ = 0 := by rw [hdy0, zero_mul]
    · have habs := nClique_mul_finsetProd_complement_eq_self_of_notMem huniq hclique hn a ha
        hI ht
      calc d.1 * (a t).1 = d.1 * ((a t).1 * x.1) := by rw [habs]
        _ = (d.1 * x.1) * (a t).1 := by
          rw [mul_comm' (a t).1 x.1, mul_assoc]
        _ = 0 := by rw [hdx0, zero_mul]
  have hd_not_a : d ∉ Set.range a := by
    rintro ⟨t, rfl⟩
    by_cases ht : t ∈ I
    · have ht_not : t ∉ Iᶜ := Finset.notMem_compl.mpr ht
      have habs := nClique_mul_finsetProd_complement_eq_self_of_notMem huniq hclique hn a ha
        hIc ht_not
      rw [hdy0] at habs
      exact (a t).2.1 habs.symm
    · have habs := nClique_mul_finsetProd_complement_eq_self_of_notMem huniq hclique hn a ha
        hI ht
      rw [hdx0] at habs
      exact (a t).2.1 habs.symm
  exact not_forall_adj_nClique hclique (by omega) a ha hd_not_a fun t ↦
    ⟨fun h ↦ hd_not_a ⟨t, h.symm⟩, hda t⟩

/-- Existence of an orthogonal partner in the complementary stratum: every element
`x ∈ strataSet b p` (`1 ≤ p ≤ n - 1`) has an orthogonal partner `y ∈ strataSet b (n - p)`. -/
theorem exists_isOrthogonal_mem_strataSet
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ n - 1)
    {x : Semigroup.nonZeroZeroDivisors S}
    (hx : x ∈ strataSet (fun r ↦ huniq.complement (a r)) p) :
    ∃ y ∈ strataSet (fun r ↦ huniq.complement (a r)) (n - p),
      (Semigroup.zeroDivisorGraph S).IsOrthogonal x y := by
  obtain ⟨I, hI, hI_card, hxI⟩ := hx
  have hI_nu : I ≠ Finset.univ := fun h ↦ by
    have hc := congrArg Finset.card h
    rw [hI_card, Finset.card_fin] at hc
    omega
  have hIc_card : (Iᶜ).card = n - p := by
    rw [Finset.card_compl, Fintype.card_fin, hI_card]
  have hIc : (Iᶜ).Nonempty := Finset.card_pos.mp (by omega)
  have hIc_nu : Iᶜ ≠ Finset.univ := fun h ↦ by
    have hc := congrArg Finset.card h
    rw [hIc_card, Finset.card_fin] at hc
    omega
  let b : Fin n → S := fun r ↦ (huniq.complement (a r)).1
  let y : Semigroup.nonZeroZeroDivisors S :=
    ⟨Semigroup.finsetProd b Iᶜ hIc,
      finsetProd_complement_mem_nonZeroZeroDivisors huniq hclique hn a ha hIc hIc_nu⟩
  have hxy_orth := isOrthogonal_finsetProd_compl huniq hclique hn a ha hI hIc hI_nu hIc_nu
  have hx_eq : x = ⟨Semigroup.finsetProd b I hI,
      finsetProd_complement_mem_nonZeroZeroDivisors huniq hclique hn a ha hI hI_nu⟩ :=
    Subtype.ext hxI
  exact ⟨y, ⟨Iᶜ, hIc, hIc_card, rfl⟩, hx_eq ▸ hxy_orth⟩

/-- Complementary-stratum invariance: for `1 ≤ p ≤ n - 1` and `x ∈ strataSet b p`,
`huniq.complement x ∈ strataSet b (n - p)`. -/
theorem complement_mem_strataSet_of_mem_strataSet
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ n - 1)
    {x : Semigroup.nonZeroZeroDivisors S}
    (hx : x ∈ strataSet (fun r ↦ huniq.complement (a r)) p) :
    huniq.complement x ∈ strataSet (fun r ↦ huniq.complement (a r)) (n - p) := by
  obtain ⟨y, hy_mem, hy_orth⟩ :=
    exists_isOrthogonal_mem_strataSet huniq hclique hn a ha hp1 hp2 hx
  rwa [huniq.complement_eq_iff.mpr hy_orth]

end StrataAndComplements

section LayerNeighborhoods

variable {S : Type*} [SemigroupWithZero S] [IsMulCommutative S]

/-- The `j`-th stratum layer inside the neighborhood of `x`: `A (n - k + j) ∩ G.neighborSet x`. -/
@[expose] def layerNeighborSet {V : Type*} (G : SimpleGraph V) (A : ℕ → Set V)
    (n k j : ℕ) (x : V) : Set V :=
  A (n - k + j) ∩ G.neighborSet x

/-- Definitional expansion of `Papers.arxiv_2604_15535.layerNeighborSet`. -/
theorem layerNeighborSet_def {V : Type*} (G : SimpleGraph V) (A : ℕ → Set V)
    (n k j : ℕ) (x : V) :
    layerNeighborSet G A n k j x = A (n - k + j) ∩ G.neighborSet x :=
  rfl

/-- Membership characterization for `Papers.arxiv_2604_15535.layerNeighborSet`. -/
@[simp, grind =]
theorem mem_layerNeighborSet_iff {V : Type*} {G : SimpleGraph V} {A : ℕ → Set V}
    {n k j : ℕ} {x y : V} :
    y ∈ layerNeighborSet G A n k j x ↔ y ∈ A (n - k + j) ∧ y ∈ G.neighborSet x :=
  Iff.rfl

/-- Every layer neighborhood `layerNeighborSet G A n k j x` is contained in `G.neighborSet x`. -/
theorem layerNeighborSet_subset_neighborSet {V : Type*} (G : SimpleGraph V) (A : ℕ → Set V)
    (n k j : ℕ) (x : V) :
    layerNeighborSet G A n k j x ⊆ G.neighborSet x :=
  fun _ hy ↦ hy.2

/-- The union of `layerNeighborSet G A n k j x` over `j < k` lies inside `G.neighborSet x`. -/
theorem biUnion_layerNeighborSet_subset_neighborSet {V : Type*} (G : SimpleGraph V)
    (A : ℕ → Set V) (n k : ℕ) (x : V) :
    (⋃ j ∈ Finset.range k, layerNeighborSet G A n k j x) ⊆ G.neighborSet x := by
  intro y hy
  simp only [Set.mem_iUnion, exists_prop] at hy
  obtain ⟨_, _, hy_mem⟩ := hy
  exact hy_mem.2

/-- Characterization of `layerNeighborSet` for `x ∈ strataSet b k` (`x.1 = ∏_{r ∈ I} b r`,
`1 ≤ k ≤ n - 1`, `j < k`) as products over `Iᶜ ∪ T` with `T ⊆ I`, `T.card = j`. -/
theorem mem_layerNeighborSet_iff_exists_subset
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {k j : ℕ} (hk2 : k ≤ n - 1)
    {x : Semigroup.nonZeroZeroDivisors S} {I : Finset (Fin n)} (hI : I.Nonempty)
    (hI_card : I.card = k)
    (hxI : x.1 = Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) I hI)
    {z : Semigroup.nonZeroZeroDivisors S} :
    z ∈ layerNeighborSet (Semigroup.zeroDivisorGraph S)
      (strataSet (fun r ↦ huniq.complement (a r))) n k j x ↔
      ∃ (T : Finset (Fin n)) (hU : (Iᶜ ∪ T).Nonempty),
        T ⊆ I ∧ T.card = j ∧
          z.1 = Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) (Iᶜ ∪ T) hU := by
  classical
  let b : Fin n → S := fun r ↦ (huniq.complement (a r)).1
  have hidem : ∀ r : Fin n, b r * b r = b r :=
    complement_mul_self_of_nClique huniq hclique hn a ha
  have hIc_card : (Iᶜ).card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hI_card]
  have hIc : (Iᶜ).Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨fun hz ↦ ?_, fun ⟨T, hU, hTI, hTcard, hz_eq⟩ ↦ ?_⟩
  · obtain ⟨⟨K, hK, hKcard, hzK⟩, hxz⟩ := hz
    have hxz0 : x.1 * z.1 = 0 := (Semigroup.zeroDivisorGraph_adj.mp hxz).2
    have hprod0 : Semigroup.finsetProd b (I ∪ K) (hI.mono Finset.subset_union_left) = 0 := by
      rw [← Semigroup.finsetProd_mul_finsetProd_of_idem b hI hK fun r _ ↦ hidem r, ← hxI, ← hzK]
      exact hxz0
    have hIK_univ : I ∪ K = Finset.univ :=
      (finsetProd_complement_eq_zero_iff huniq hclique hn a ha
        (hI.mono Finset.subset_union_left)).mp hprod0
    have hIc_sub : Iᶜ ⊆ K := fun r hr ↦ by
      have hmem : r ∈ I ∪ K := hIK_univ ▸ Finset.mem_univ r
      rcases Finset.mem_union.mp hmem with h1 | h2
      · exact absurd h1 (Finset.mem_compl.mp hr)
      · exact h2
    let T : Finset (Fin n) := K ∩ I
    have hKT : Iᶜ ∪ T = K := by
      ext r
      simp only [T, Finset.mem_union, Finset.mem_compl, Finset.mem_inter]
      refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
      · rcases hr with hr_not | ⟨hrK, _⟩
        · exact hIc_sub (Finset.mem_compl.mpr hr_not)
        · exact hrK
      · by_cases hrI : r ∈ I
        · exact Or.inr ⟨hr, hrI⟩
        · exact Or.inl hrI
    have hdisj : Disjoint Iᶜ T :=
      Finset.disjoint_left.mpr fun r hrc hrT ↦ (Finset.mem_compl.mp hrc) (Finset.mem_inter.mp hrT).2
    have hcard_eq : (Iᶜ).card + T.card = K.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hKT]
    refine ⟨T, hKT.symm ▸ hK, Finset.inter_subset_right, by omega, ?_⟩
    exact hzK.trans (Semigroup.finsetProd_congr hKT.symm hK (hKT.symm ▸ hK) fun _ _ ↦ rfl)
  · have hdisj : Disjoint Iᶜ T :=
      Finset.disjoint_left.mpr fun r hrc hrT ↦ (Finset.mem_compl.mp hrc) (hTI hrT)
    have hUcard : (Iᶜ ∪ T).card = n - k + j := by
      rw [Finset.card_union_of_disjoint hdisj, hIc_card, hTcard]
    refine ⟨⟨Iᶜ ∪ T, hU, hUcard, hz_eq⟩, ?_⟩
    have hxz_ne : x ≠ z := fun h ↦ by
      have hIU := finsetProd_complement_injective huniq hclique hn a ha hI hU
        (hxI.symm.trans (congrArg Subtype.val h |>.trans hz_eq))
      obtain ⟨r, hr⟩ := hIc
      have hrU : r ∈ Iᶜ ∪ T := Finset.mem_union_left T hr
      rw [← hIU] at hrU
      exact (Finset.mem_compl.mp hr) hrU
    have hxz0 : x.1 * z.1 = 0 := by
      have hmul := Semigroup.finsetProd_mul_finsetProd_of_idem b hI hU fun r _ ↦ hidem r
      have huni : I ∪ (Iᶜ ∪ T) = Finset.univ := by
        ext r
        simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
        tauto
      have h0 := (finsetProd_complement_eq_zero_iff huniq hclique hn a ha
        (hI.mono Finset.subset_union_left)).mpr huni
      rw [← hxI, ← hz_eq] at hmul
      exact hmul.trans h0
    exact Semigroup.zeroDivisorGraph_adj.mpr ⟨hxz_ne, hxz0⟩

/-- Equivalence between `layerNeighborSet ... n k j x` and `Finset.powersetCard j I`. -/
noncomputable def layerNeighborSetEquivPowersetCard
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {k j : ℕ} (hk2 : k ≤ n - 1) (hj : j < k)
    {x : Semigroup.nonZeroZeroDivisors S} {I : Finset (Fin n)} (hI : I.Nonempty)
    (hI_card : I.card = k)
    (hxI : x.1 = Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) I hI) :
    layerNeighborSet (Semigroup.zeroDivisorGraph S)
      (strataSet (fun r ↦ huniq.complement (a r))) n k j x ≃
      Finset.powersetCard j I := by
  classical
  let b : Fin n → S := fun r ↦ (huniq.complement (a r)).1
  have hIc_card : (Iᶜ).card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hI_card]
  have hIc : (Iᶜ).Nonempty := Finset.card_pos.mp (by omega)
  exact
    { toFun := fun z ↦
        let hex := (mem_layerNeighborSet_iff_exists_subset huniq hclique hn a ha hk2
          hI hI_card hxI).mp z.2
        ⟨hex.choose, Finset.mem_powersetCard.mpr
          ⟨hex.choose_spec.choose_spec.1, hex.choose_spec.choose_spec.2.1⟩⟩
      invFun := fun T ↦
        let hT := Finset.mem_powersetCard.mp T.2
        let hU : (Iᶜ ∪ T.1).Nonempty := hIc.mono Finset.subset_union_left
        let hdisj : Disjoint Iᶜ T.1 :=
          Finset.disjoint_left.mpr fun r hrc hrT ↦ (Finset.mem_compl.mp hrc) (hT.1 hrT)
        let hU_nu : Iᶜ ∪ T.1 ≠ Finset.univ := fun hu ↦ by
          have hcard := congrArg Finset.card hu
          rw [Finset.card_union_of_disjoint hdisj, hIc_card, hT.2, Finset.card_fin] at hcard
          omega
        ⟨⟨Semigroup.finsetProd b (Iᶜ ∪ T.1) hU,
            finsetProd_complement_mem_nonZeroZeroDivisors huniq hclique hn a ha hU hU_nu⟩,
          (mem_layerNeighborSet_iff_exists_subset huniq hclique hn a ha hk2
            hI hI_card hxI).mpr ⟨T.1, hU, hT.1, hT.2, rfl⟩⟩
      left_inv := fun z ↦ by
        apply Subtype.ext
        apply Subtype.ext
        let hex := (mem_layerNeighborSet_iff_exists_subset huniq hclique hn a ha hk2
          hI hI_card hxI).mp z.2
        exact hex.choose_spec.choose_spec.2.2.symm
      right_inv := fun T ↦ by
        apply Subtype.ext
        have hT := Finset.mem_powersetCard.mp T.2
        let hU : (Iᶜ ∪ T.1).Nonempty := hIc.mono Finset.subset_union_left
        let hdisj : Disjoint Iᶜ T.1 :=
          Finset.disjoint_left.mpr fun r hrc hrT ↦ (Finset.mem_compl.mp hrc) (hT.1 hrT)
        let hU_nu : Iᶜ ∪ T.1 ≠ Finset.univ := fun hu ↦ by
          have hcard := congrArg Finset.card hu
          rw [Finset.card_union_of_disjoint hdisj, hIc_card, hT.2, Finset.card_fin] at hcard
          omega
        let z : Semigroup.nonZeroZeroDivisors S :=
          ⟨Semigroup.finsetProd b (Iᶜ ∪ T.1) hU,
            finsetProd_complement_mem_nonZeroZeroDivisors huniq hclique hn a ha hU hU_nu⟩
        have hz : z ∈ layerNeighborSet (Semigroup.zeroDivisorGraph S)
            (strataSet (fun r ↦ huniq.complement (a r))) n k j x :=
          (mem_layerNeighborSet_iff_exists_subset huniq hclique hn a ha hk2
            hI hI_card hxI).mpr ⟨T.1, hU, hT.1, hT.2, rfl⟩
        let hex := (mem_layerNeighborSet_iff_exists_subset huniq hclique hn a ha hk2
          hI hI_card hxI).mp hz
        let T' := hex.choose
        let hU' := hex.choose_spec.choose
        have hTI' : T' ⊆ I := hex.choose_spec.choose_spec.1
        have heq_prod : Semigroup.finsetProd b (Iᶜ ∪ T') hU' =
            Semigroup.finsetProd b (Iᶜ ∪ T.1) hU :=
          hex.choose_spec.choose_spec.2.2.symm
        have hU_eq := finsetProd_complement_injective huniq hclique hn a ha hU' hU heq_prod
        ext r
        have hmem := Finset.ext_iff.mp hU_eq r
        simp only [Finset.mem_union, Finset.mem_compl] at hmem
        refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
        · have hrI : r ∈ I := hTI' hr
          exact (hmem.mp (Or.inr hr)).resolve_left (not_not.mpr hrI)
        · have hrI : r ∈ I := hT.1 hr
          exact (hmem.mpr (Or.inr hr)).resolve_left (not_not.mpr hrI) }

/-- Finiteness and exact cardinality `k.choose j` of `layerNeighborSet ... n k j x`. -/
theorem natCard_layerNeighborSet
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {k j : ℕ} (hk2 : k ≤ n - 1) (hj : j < k)
    {x : Semigroup.nonZeroZeroDivisors S}
    (hx : x ∈ strataSet (fun r ↦ huniq.complement (a r)) k) :
    (layerNeighborSet (Semigroup.zeroDivisorGraph S)
        (strataSet (fun r ↦ huniq.complement (a r))) n k j x).Finite ∧
      Nat.card (layerNeighborSet (Semigroup.zeroDivisorGraph S)
        (strataSet (fun r ↦ huniq.complement (a r))) n k j x) = k.choose j := by
  obtain ⟨I, hI, hI_card, hxI⟩ := hx
  let e := layerNeighborSetEquivPowersetCard huniq hclique hn a ha hk2 hj hI hI_card hxI
  have hfin : Finite (layerNeighborSet (Semigroup.zeroDivisorGraph S)
      (strataSet (fun r ↦ huniq.complement (a r))) n k j x) :=
    Finite.of_equiv _ e.symm
  refine ⟨Set.toFinite _, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    hI_card]

private noncomputable def biUnionEquivSigma {V : Type*} (s : Finset ℕ) (f : ℕ → Set V)
    (hdisj : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Disjoint (f p) (f q)) :
    (⋃ j ∈ s, f j : Set V) ≃ (j : s) × f j.1 := by
  classical
  have choose_fn : ∀ y : (⋃ j ∈ s, f j : Set V), ∃ j ∈ s, y.1 ∈ f j := fun y ↦ by
    have hy := y.2
    simp only [Set.mem_iUnion, exists_prop] at hy
    exact hy
  have mk_eq : ∀ {j₁ j₂ : s}, j₁ = j₂ →
      ∀ {x₁ : f j₁.1} {x₂ : f j₂.1}, x₁.1 = x₂.1 →
        (⟨j₁, x₁⟩ : (j : s) × f j.1) = ⟨j₂, x₂⟩ := by
    rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hx
    cases h
    cases hx
    rfl
  exact
    { toFun := fun y ↦
        ⟨⟨(choose_fn y).choose, (choose_fn y).choose_spec.1⟩,
          ⟨y.1, (choose_fn y).choose_spec.2⟩⟩
      invFun := fun p ↦ ⟨p.2.1, Set.mem_iUnion₂.mpr ⟨p.1.1, p.1.2, p.2.2⟩⟩
      left_inv := fun y ↦ Subtype.ext rfl
      right_inv := fun ⟨⟨j, hj⟩, ⟨y, hy⟩⟩ ↦ by
        have hmem := (choose_fn ⟨y, Set.mem_iUnion₂.mpr ⟨j, hj, hy⟩⟩).choose_spec
        have hjeq : (choose_fn ⟨y, Set.mem_iUnion₂.mpr ⟨j, hj, hy⟩⟩).choose = j := by
          by_contra hne
          exact (Set.disjoint_iff.mp (hdisj _ hmem.1 _ hj hne)) ⟨hmem.2, hy⟩
        exact mk_eq (Subtype.ext hjeq) rfl }

/-- The union `⋃ j ∈ Finset.range k, layerNeighborSet ... n k j x` is finite of cardinality
`2 ^ k - 1`. -/
theorem natCard_biUnion_layerNeighborSet
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {k : ℕ} (hk2 : k ≤ n - 1)
    {x : Semigroup.nonZeroZeroDivisors S}
    (hx : x ∈ strataSet (fun r ↦ huniq.complement (a r)) k) :
    (⋃ j ∈ Finset.range k, layerNeighborSet (Semigroup.zeroDivisorGraph S)
        (strataSet (fun r ↦ huniq.complement (a r))) n k j x).Finite ∧
      Nat.card (⋃ j ∈ Finset.range k, layerNeighborSet (Semigroup.zeroDivisorGraph S)
        (strataSet (fun r ↦ huniq.complement (a r))) n k j x) = 2 ^ k - 1 := by
  let b : Fin n → Semigroup.nonZeroZeroDivisors S := fun r ↦ huniq.complement (a r)
  let N : ℕ → Set (Semigroup.nonZeroZeroDivisors S) := fun j ↦
    layerNeighborSet (Semigroup.zeroDivisorGraph S) (strataSet b) n k j x
  have hdisj : ∀ p ∈ Finset.range k, ∀ q ∈ Finset.range k, p ≠ q → Disjoint (N p) (N q) := by
    intro p hp q hq hpq
    rw [Finset.mem_range] at hp hq
    have hidx : n - k + p ≠ n - k + q := by omega
    exact (strataSet_disjoint huniq hclique hn a ha hidx).mono
      Set.inter_subset_left Set.inter_subset_left
  let e := biUnionEquivSigma (Finset.range k) N hdisj
  have hfin_j : ∀ j : Finset.range k, Finite (N j.1) := fun j ↦
    (natCard_layerNeighborSet huniq hclique hn a ha hk2
      (Finset.mem_range.mp j.2) hx).1.to_subtype
  have hfin : Finite (⋃ j ∈ Finset.range k, N j : Set (Semigroup.nonZeroZeroDivisors S)) :=
    Finite.of_equiv _ e.symm
  refine ⟨Set.toFinite _, ?_⟩
  rw [Nat.card_congr e, Nat.card_sigma]
  have hsum : (∑ j : Finset.range k, Nat.card (N j.1)) = ∑ j ∈ Finset.range k, k.choose j := by
    rw [Finset.sum_coe_sort (Finset.range k) (fun j ↦ Nat.card (N j))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact (natCard_layerNeighborSet huniq hclique hn a ha hk2 (Finset.mem_range.mp hj) hx).2
  have hbinom := Nat.sum_range_choose k
  rw [Finset.sum_range_succ, Nat.choose_self] at hbinom
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  rw [hsum]
  omega

/-- Unconditional lower bound `2 ^ k - 1 ≤ ENat.card (neighborSet x)` for
`x ∈ strataSet b k` (`1 ≤ k ≤ n - 1`). -/
theorem enatCard_neighborSet_ge_of_mem_strataSet
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {k : ℕ} (hk2 : k ≤ n - 1)
    {x : Semigroup.nonZeroZeroDivisors S}
    (hx : x ∈ strataSet (fun r ↦ huniq.complement (a r)) k) :
    ((2 ^ k - 1 : ℕ) : ℕ∞) ≤ ENat.card ((Semigroup.zeroDivisorGraph S).neighborSet x) := by
  let b : Fin n → Semigroup.nonZeroZeroDivisors S := fun r ↦ huniq.complement (a r)
  let U : Set (Semigroup.nonZeroZeroDivisors S) :=
    ⋃ j ∈ Finset.range k, layerNeighborSet (Semigroup.zeroDivisorGraph S) (strataSet b) n k j x
  obtain ⟨hU_fin, hU_card⟩ := natCard_biUnion_layerNeighborSet huniq hclique hn a ha hk2 hx
  let _ : Fintype U := hU_fin.fintype
  have hsub : U ⊆ (Semigroup.zeroDivisorGraph S).neighborSet x :=
    biUnion_layerNeighborSet_subset_neighborSet (Semigroup.zeroDivisorGraph S) (strataSet b) n k x
  have hle : ENat.card U ≤ ENat.card ((Semigroup.zeroDivisorGraph S).neighborSet x) :=
    ENat.card_le_card_of_injective (Set.inclusion_injective hsub)
  rw [ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card, hU_card] at hle
  exact hle

/-- Finite-neighborhood lower bound: `2 ^ k - 1 ≤ Nat.card (neighborSet x)` for
`x ∈ strataSet b k` (`1 ≤ k ≤ n - 1`). -/
theorem natCard_neighborSet_ge_of_mem_strataSet
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {k : ℕ} (hk2 : k ≤ n - 1)
    {x : Semigroup.nonZeroZeroDivisors S}
    (hx : x ∈ strataSet (fun r ↦ huniq.complement (a r)) k)
    [Finite ((Semigroup.zeroDivisorGraph S).neighborSet x)] :
    2 ^ k - 1 ≤ Nat.card ((Semigroup.zeroDivisorGraph S).neighborSet x) := by
  have hle := enatCard_neighborSet_ge_of_mem_strataSet huniq hclique hn a ha hk2 hx
  have hfin : ((Semigroup.zeroDivisorGraph S).neighborSet x).Finite := Set.toFinite _
  let _ : Fintype ((Semigroup.zeroDivisorGraph S).neighborSet x) := hfin.fintype
  rw [ENat.card_eq_coe_fintype_card, ← Nat.card_eq_fintype_card] at hle
  exact Nat.cast_le.mp hle

/-- Degree lower bound: `2 ^ k - 1 ≤ degree x` for `x ∈ strataSet b k` (`1 ≤ k ≤ n - 1`). -/
theorem degree_ge_of_mem_strataSet
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {k : ℕ} (hk2 : k ≤ n - 1)
    {x : Semigroup.nonZeroZeroDivisors S}
    (hx : x ∈ strataSet (fun r ↦ huniq.complement (a r)) k)
    [Fintype ((Semigroup.zeroDivisorGraph S).neighborSet x)] :
    2 ^ k - 1 ≤ (Semigroup.zeroDivisorGraph S).degree x := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact natCard_neighborSet_ge_of_mem_strataSet huniq hclique hn a ha hk2 hx

end LayerNeighborhoods

section ExactNeighborhoods

variable {S : Type*} [SemigroupWithZero S] [IsMulCommutative S]

private lemma notMem_strata_biUnion_of_notMem_layerNeighborSet
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {k : ℕ} (hk2 : k ≤ n - 1)
    {x y : Semigroup.nonZeroZeroDivisors S}
    (hx : x ∈ strataSet (fun r ↦ huniq.complement (a r)) k)
    (hxy : y ∈ (Semigroup.zeroDivisorGraph S).neighborSet x)
    (hy_out : y ∉ ⋃ j ∈ Finset.range k, layerNeighborSet (Semigroup.zeroDivisorGraph S)
      (strataSet (fun r ↦ huniq.complement (a r))) n k j x) :
    ∀ m ∈ Finset.Icc 1 (n - 1), y ∉ strataSet (fun r ↦ huniq.complement (a r)) m := by
  classical
  let b : Fin n → S := fun r ↦ (huniq.complement (a r)).1
  have hidem : ∀ r : Fin n, b r * b r = b r :=
    complement_mul_self_of_nClique huniq hclique hn a ha
  obtain ⟨I, hI, hI_card, hxI⟩ := hx
  intro m hm hy_m
  rw [Finset.mem_Icc] at hm
  obtain ⟨M, hM, hM_card, hyM⟩ := hy_m
  have hxy0 : x.1 * y.1 = 0 := (Semigroup.zeroDivisorGraph_adj.mp hxy).2
  have hprod0 : Semigroup.finsetProd b (I ∪ M) (hI.mono Finset.subset_union_left) = 0 := by
    rw [← Semigroup.finsetProd_mul_finsetProd_of_idem b hI hM fun r _ ↦ hidem r, ← hxI, ← hyM]
    exact hxy0
  have hIM_univ : I ∪ M = Finset.univ :=
    (finsetProd_complement_eq_zero_iff huniq hclique hn a ha
      (hI.mono Finset.subset_union_left)).mp hprod0
  have hIc_sub : Iᶜ ⊆ M := fun r hr ↦ by
    have hmem : r ∈ I ∪ M := hIM_univ ▸ Finset.mem_univ r
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact absurd h1 (Finset.mem_compl.mp hr)
    · exact h2
  let T : Finset (Fin n) := M ∩ I
  have hMT : Iᶜ ∪ T = M := by
    ext r
    simp only [T, Finset.mem_union, Finset.mem_compl, Finset.mem_inter]
    refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
    · rcases hr with hr_not | ⟨hrM, _⟩
      · exact hIc_sub (Finset.mem_compl.mpr hr_not)
      · exact hrM
    · by_cases hrI : r ∈ I
      · exact Or.inr ⟨hr, hrI⟩
      · exact Or.inl hrI
  have hdisj : Disjoint Iᶜ T :=
    Finset.disjoint_left.mpr fun r hrc hrT ↦ (Finset.mem_compl.mp hrc) (Finset.mem_inter.mp hrT).2
  have hIc_card : (Iᶜ).card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hI_card]
  have hM_eq_add : m = (n - k) + T.card := by
    rw [← hM_card, ← hMT, Finset.card_union_of_disjoint hdisj, hIc_card]
  have hT_lt : T.card < k := by
    by_contra hge
    have hT_eq : T = I := by
      apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      omega
    have hM_univ : M = Finset.univ := by
      rw [← hMT, hT_eq, Finset.union_comm]
      exact Finset.union_compl I
    have hc := congrArg Finset.card hM_univ
    rw [hM_card, Finset.card_fin] at hc
    omega
  apply hy_out
  refine Set.mem_iUnion₂.mpr ⟨T.card, Finset.mem_range.mpr hT_lt, ?_, hxy⟩
  refine ⟨M, hM, hM_card.trans hM_eq_add, hyM⟩

private lemma exists_clique_partition_complement_adj
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {x y : Semigroup.nonZeroZeroDivisors S}
    (hxy : (Semigroup.zeroDivisorGraph S).IsOrthogonal x y)
    (hx_not_a : x ∉ Set.range a) (hy_not_a : y ∉ Set.range a) :
    ∀ r : Fin n,
      (Semigroup.zeroDivisorGraph S).Adj x (a r) ∨
        (Semigroup.zeroDivisorGraph S).Adj y (a r) := by
  intro r
  by_cases hxr : (Semigroup.zeroDivisorGraph S).Adj x (a r)
  · exact Or.inl hxr
  · refine Or.inr ?_
    by_contra hyr
    have hne : y ≠ a r := fun h ↦ hy_not_a ⟨r, h.symm⟩
    obtain ⟨z, hz⟩ := Semigroup.exists_neighborSet_union_subset_closedNeighborSet hne hyr
    let b : Fin n → Semigroup.nonZeroZeroDivisors S := fun t ↦ huniq.complement (a t)
    have hb : ∀ t : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a t) (b t) :=
      fun t ↦ huniq.isOrthogonal_complement (a t)
    have hbr_z : b r ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z :=
      hz (Or.inr (hb r).adj)
    have hx_z : x ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z :=
      hz (Or.inl hxy.adj.symm)
    have hz_ne_br : z ≠ b r := fun h ↦ by
      obtain ⟨t, htr⟩ : ∃ t : Fin n, t ≠ r := by
        by_cases hr0 : r = ⟨0, by omega⟩
        · refine ⟨⟨1, by omega⟩, fun h1 ↦ ?_⟩
          have hv : (1 : ℕ) = 0 := congrArg Fin.val (h1.trans hr0)
          omega
        · exact ⟨⟨0, by omega⟩, fun h0 ↦ hr0 h0.symm⟩
      have hat_z : a t ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z :=
        hz (Or.inr (ha ⟨r, rfl⟩ ⟨t, rfl⟩ (a.injective.ne htr.symm)))
      rw [h, SimpleGraph.mem_closedNeighborSet] at hat_z
      rcases hat_z with hEq | hadj
      · exact (nClique_complement_ne_and_not_adj hn a ha hb htr.symm).1 hEq.symm
      · exact (nClique_complement_ne_and_not_adj hn a ha hb htr).2.1 hadj.symm
    have hbr_adj_z : (Semigroup.zeroDivisorGraph S).Adj (b r) z := by
      rw [SimpleGraph.mem_closedNeighborSet] at hbr_z
      exact (hbr_z.resolve_left hz_ne_br.symm).symm
    have hnb := neighborSet_complement_of_nClique huniq hclique hn a ha hb r
    have hz_eq_ar : z = a r := Set.mem_singleton_iff.mp
      (hnb ▸ (hbr_adj_z : z ∈ (Semigroup.zeroDivisorGraph S).neighborSet (b r)))
    rw [hz_eq_ar, SimpleGraph.mem_closedNeighborSet] at hx_z
    rcases hx_z with hEq | hadj
    · exact hx_not_a ⟨r, hEq.symm⟩
    · exact hxr hadj.symm

private lemma clique_partition_card_ge_two
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {x y : Semigroup.nonZeroZeroDivisors S}
    (hxy : (Semigroup.zeroDivisorGraph S).IsOrthogonal x y)
    (hy_not_a : y ∉ Set.range a)
    {I J : Finset (Fin n)} (hunion : I ∪ J = Finset.univ)
    (hI_adj : ∀ r ∈ I, (Semigroup.zeroDivisorGraph S).Adj x (a r))
    (hJ_adj : ∀ r ∈ J, (Semigroup.zeroDivisorGraph S).Adj y (a r))
    (hI_ne : I.Nonempty) :
    2 ≤ I.card := by
  classical
  by_contra hlt
  have hI1 : I.card = 1 := by
    have hpos : 0 < I.card := Finset.card_pos.mpr hI_ne
    omega
  obtain ⟨j, hjI⟩ := Finset.card_eq_one.mp hI1
  subst hjI
  have hJ_erase : ∀ r : Fin n, r ≠ j → r ∈ J := fun r hrj ↦ by
    have hmem : r ∈ ({j} : Finset (Fin n)) ∪ J := hunion ▸ Finset.mem_univ r
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact absurd (Finset.mem_singleton.mp h1) hrj
    · exact h2
  let c_fun : Fin n → Semigroup.nonZeroZeroDivisors S := Function.update a j y
  have hc_inj : Function.Injective c_fun := by
    intro r₁ r₂ hr
    by_cases h1 : r₁ = j <;> by_cases h2 : r₂ = j
    · exact h1.trans h2.symm
    · subst h1
      simp only [c_fun, Function.update_self, Function.update_of_ne h2] at hr
      exact absurd ⟨r₂, hr.symm⟩ hy_not_a
    · subst h2
      simp only [c_fun, Function.update_of_ne h1, Function.update_self] at hr
      exact absurd ⟨r₁, hr⟩ hy_not_a
    · simp only [c_fun, Function.update_of_ne h1, Function.update_of_ne h2] at hr
      exact a.injective hr
  let c : Fin n ↪ Semigroup.nonZeroZeroDivisors S := ⟨c_fun, hc_inj⟩
  have hc_clique : (Semigroup.zeroDivisorGraph S).IsClique (Set.range c) := by
    intro u ⟨r₁, hr₁⟩ v ⟨r₂, hr₂⟩ huv
    subst hr₁ hr₂
    have hr12 : r₁ ≠ r₂ := fun h ↦ huv (congrArg c h)
    by_cases h1 : r₁ = j
    · have hr2j : r₂ ≠ j := h1 ▸ hr12.symm
      simpa [c, c_fun, h1, hr2j] using hJ_adj r₂ (hJ_erase r₂ hr2j)
    · by_cases h2 : r₂ = j
      · simpa [c, c_fun, h1, h2] using (hJ_adj r₁ (hJ_erase r₁ h1)).symm
      · simpa [c, c_fun, h1, h2] using ha ⟨r₁, rfl⟩ ⟨r₂, rfl⟩ (a.injective.ne hr12)
  let b' : Fin n → Semigroup.nonZeroZeroDivisors S :=
    Function.update (fun t ↦ huniq.complement (a t)) j x
  have hb' : ∀ r : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (c r) (b' r) := fun r ↦ by
    change (Semigroup.zeroDivisorGraph S).IsOrthogonal (c_fun r) (b' r)
    by_cases hr : r = j
    · subst hr
      simpa [c_fun, b'] using hxy.symm
    · simp only [c_fun, b', Function.update_of_ne hr]
      exact huniq.isOrthogonal_complement (a r)
  have hnb := neighborSet_complement_of_nClique huniq hclique hn c hc_clique hb' j
  have haj_x : a j ∈ (Semigroup.zeroDivisorGraph S).neighborSet (b' j) := by
    simpa [b'] using hI_adj j (Finset.mem_singleton_self j)
  rw [hnb] at haj_x
  have hEq : a j = y := by simpa [c, c_fun] using Set.mem_singleton_iff.mp haj_x
  exact hy_not_a ⟨j, hEq⟩

private lemma adj_finsetProd_of_clique_partition
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {x y : Semigroup.nonZeroZeroDivisors S}
    (hxy : (Semigroup.zeroDivisorGraph S).IsOrthogonal x y)
    (hy_not_a : y ∉ Set.range a)
    {Ix Iy : Finset (Fin n)} (hIx : Ix.Nonempty) (hIy : Iy.Nonempty)
    (hdisj : Disjoint Ix Iy) (hunion : Ix ∪ Iy = Finset.univ)
    (hIx_lt : Ix.card < n - 1) (hIy_lt : Iy.card < n - 1)
    (hIx_adj : ∀ r ∈ Ix, (Semigroup.zeroDivisorGraph S).Adj x (a r))
    (hx_not_strata : ∀ m ∈ Finset.Icc 1 (n - 1),
      x ∉ strataSet (fun r ↦ huniq.complement (a r)) m) :
    let b : Fin n → S := fun r ↦ (huniq.complement (a r)).1
    let hIy_nu : Iy ≠ Finset.univ := fun h ↦ by
      have hcard := congrArg Finset.card h
      rw [Finset.card_fin] at hcard
      omega
    let u_y : Semigroup.nonZeroZeroDivisors S :=
      ⟨Semigroup.finsetProd b Iy hIy,
        finsetProd_complement_mem_nonZeroZeroDivisors huniq hclique hn a ha hIy hIy_nu⟩
    (Semigroup.zeroDivisorGraph S).Adj x u_y := by
  intro b hIy_nu u_y
  have hIx_nu : Ix ≠ Finset.univ := fun h ↦ by
    have hcard := congrArg Finset.card h
    rw [Finset.card_fin] at hcard
    omega
  let u_x : Semigroup.nonZeroZeroDivisors S :=
    ⟨Semigroup.finsetProd b Ix hIx,
      finsetProd_complement_mem_nonZeroZeroDivisors huniq hclique hn a ha hIx hIx_nu⟩
  have hIy_eq : Iy = Ixᶜ := by
    ext r
    have hr := Finset.ext_iff.mp hunion r
    simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hr
    have hdj := Finset.disjoint_left.mp hdisj
    rw [Finset.mem_compl]
    exact ⟨fun hr_y hr_x ↦ hdj hr_x hr_y, fun hr_not ↦ hr.resolve_left hr_not⟩
  have hu_orth : (Semigroup.zeroDivisorGraph S).IsOrthogonal u_x u_y := by
    have hIc : (Ixᶜ).Nonempty := hIy_eq ▸ hIy
    have hIc_nu : Ixᶜ ≠ Finset.univ := hIy_eq ▸ hIy_nu
    have h0 := isOrthogonal_finsetProd_compl huniq hclique hn a ha hIx hIc hIx_nu hIc_nu
    have huy_eq : u_y = ⟨Semigroup.finsetProd b Ixᶜ hIc,
        finsetProd_complement_mem_nonZeroZeroDivisors huniq hclique hn a ha hIc hIc_nu⟩ :=
      Subtype.ext (Semigroup.finsetProd_congr hIy_eq hIy hIc fun _ _ ↦ rfl)
    exact huy_eq ▸ h0
  by_contra hnadj
  have hne : x ≠ u_y := fun h ↦ by
    have hu_mem : u_y ∈ strataSet (fun r ↦ huniq.complement (a r)) Iy.card :=
      finsetProd_complement_mem_strataSet huniq hclique hn a ha hIy hIy_nu
    have hmem : Iy.card ∈ Finset.Icc 1 (n - 1) :=
      Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hIy, by omega⟩
    exact hx_not_strata Iy.card hmem (h ▸ hu_mem)
  obtain ⟨z, hz⟩ := Semigroup.exists_neighborSet_union_subset_closedNeighborSet hne hnadj
  have hz_not_a : z ∉ Set.range a := by
    rintro ⟨r, rfl⟩
    by_cases hrIx : r ∈ Ix
    · have hy_z : y ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet (a r) :=
        hz (Or.inl hxy.adj)
      rw [SimpleGraph.mem_closedNeighborSet] at hy_z
      rcases hy_z with hy_eq | hy_adj
      · exact hy_not_a ⟨r, hy_eq.symm⟩
      · exact hxy.2 (a r) ⟨hIx_adj r hrIx, hy_adj.symm⟩
    · have hu_x_z : u_x ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet (a r) :=
        hz (Or.inr hu_orth.adj.symm)
      rw [SimpleGraph.mem_closedNeighborSet] at hu_x_z
      rcases hu_x_z with hu_eq | hu_adj
      · have hcard : Ix.card = n - 1 := by
          have hmem : u_x ∈ strataSet (fun t ↦ huniq.complement (a t)) Ix.card :=
            finsetProd_complement_mem_strataSet huniq hclique hn a ha hIx hIx_nu
          have har_mem : a r ∈ strataSet (fun t ↦ huniq.complement (a t)) (n - 1) :=
            clique_mem_strataSet_pred huniq hclique hn a ha r
          by_contra hne_c
          exact (Set.disjoint_iff.mp (strataSet_disjoint huniq hclique hn a ha hne_c))
            ⟨hmem, hu_eq ▸ har_mem⟩
        omega
      · have h0 : (a r).1 * u_x.1 = 0 := (Semigroup.zeroDivisorGraph_adj.mp hu_adj).2
        have h1 : (a r).1 * u_x.1 = (a r).1 :=
          nClique_mul_finsetProd_complement_eq_self_of_notMem huniq hclique hn a ha hIx hrIx
        rw [h0] at h1
        exact (a r).2.1 h1.symm
  have hz_all : ∀ r : Fin n, (Semigroup.zeroDivisorGraph S).Adj z (a r) := fun r ↦ by
    have har_z : a r ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z := by
      by_cases hrIx : r ∈ Ix
      · exact hz (Or.inl (hIx_adj r hrIx))
      · have hrIy : r ∈ Iy := by
          have hmem := Finset.ext_iff.mp hunion r
          rw [Finset.mem_union] at hmem
          exact (hmem.mpr (Finset.mem_univ r)).resolve_left hrIx
        have har_ne_uy : u_y ≠ a r := fun h ↦ by
          have hmem : u_y ∈ strataSet (fun t ↦ huniq.complement (a t)) Iy.card :=
            finsetProd_complement_mem_strataSet huniq hclique hn a ha hIy hIy_nu
          have har_mem : a r ∈ strataSet (fun t ↦ huniq.complement (a t)) (n - 1) :=
            clique_mem_strataSet_pred huniq hclique hn a ha r
          have hne_c : Iy.card ≠ n - 1 := by omega
          exact (Set.disjoint_iff.mp (strataSet_disjoint huniq hclique hn a ha hne_c))
            ⟨hmem, h ▸ har_mem⟩
        have har_mul0 : u_y.1 * (a r).1 = 0 := by
          rw [mul_comm']
          exact nClique_mul_finsetProd_complement_eq_zero_of_mem huniq a hIy hrIy
        exact hz (Or.inr ⟨har_ne_uy, har_mul0⟩)
    rw [SimpleGraph.mem_closedNeighborSet] at har_z
    exact har_z.resolve_left fun h ↦ hz_not_a ⟨r, h⟩
  exact not_forall_adj_nClique hclique (by omega) a ha hz_not_a hz_all

/-- Exact layer decomposition of maximal-clique neighborhoods: every clique vertex `a i`
satisfies `neighborSet (a i) = ⋃ j ∈ Finset.range (n - 1), layerNeighborSet ... n (n - 1) j (a i)`.
-/
theorem neighborSet_clique_eq_biUnion_layerNeighborSet
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    (i : Fin n) :
    (Semigroup.zeroDivisorGraph S).neighborSet (a i) =
      ⋃ j ∈ Finset.range (n - 1),
        layerNeighborSet (Semigroup.zeroDivisorGraph S)
          (strataSet (fun r ↦ huniq.complement (a r))) n (n - 1) j (a i) := by
  classical
  let b : Fin n → Semigroup.nonZeroZeroDivisors S := fun r ↦ huniq.complement (a r)
  let U : Set (Semigroup.nonZeroZeroDivisors S) :=
    ⋃ j ∈ Finset.range (n - 1),
      layerNeighborSet (Semigroup.zeroDivisorGraph S) (strataSet b) n (n - 1) j (a i)
  refine Set.Subset.antisymm ?_
    (biUnion_layerNeighborSet_subset_neighborSet (Semigroup.zeroDivisorGraph S)
      (strataSet b) n (n - 1) (a i))
  intro x hx
  by_contra hxU
  have hai_mem : a i ∈ strataSet b (n - 1) :=
    clique_mem_strataSet_pred huniq hclique hn a ha i
  have hx_not_strata : ∀ m ∈ Finset.Icc 1 (n - 1), x ∉ strataSet b m :=
    notMem_strata_biUnion_of_notMem_layerNeighborSet huniq hclique hn a ha
      (le_refl (n - 1)) hai_mem hx hxU
  obtain ⟨y, hy_orth⟩ := huniq.isComplemented x
  have hy_not_strata : ∀ m ∈ Finset.Icc 1 (n - 1), y ∉ strataSet b m := fun m hm hy_m ↦ by
    rw [Finset.mem_Icc] at hm
    obtain ⟨y', hy'_mem, hy'_orth⟩ :=
      exists_isOrthogonal_mem_strataSet huniq hclique hn a ha hm.1 hm.2 hy_m
    have hxy_eq : x = y' := (huniq y).unique hy_orth.symm hy'_orth
    have hm' : n - m ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact hx_not_strata (n - m) hm' (hxy_eq ▸ hy'_mem)
  have hx_not_a : x ∉ Set.range a := fun ⟨r, hr⟩ ↦
    hx_not_strata (n - 1) (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
      (hr ▸ clique_mem_strataSet_pred huniq hclique hn a ha r)
  have hy_not_a : y ∉ Set.range a := fun ⟨r, hr⟩ ↦
    hy_not_strata (n - 1) (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
      (hr ▸ clique_mem_strataSet_pred huniq hclique hn a ha r)
  let Ix : Finset (Fin n) := Finset.univ.filter fun r ↦ (Semigroup.zeroDivisorGraph S).Adj x (a r)
  let Iy : Finset (Fin n) := Finset.univ.filter fun r ↦ (Semigroup.zeroDivisorGraph S).Adj y (a r)
  have hIx_adj : ∀ r ∈ Ix, (Semigroup.zeroDivisorGraph S).Adj x (a r) := fun r hr ↦
    (Finset.mem_filter.mp hr).2
  have hIy_adj : ∀ r ∈ Iy, (Semigroup.zeroDivisorGraph S).Adj y (a r) := fun r hr ↦
    (Finset.mem_filter.mp hr).2
  have hdisj : Disjoint Ix Iy := Finset.disjoint_left.mpr fun r hrx hry ↦
    hy_orth.2 (a r) ⟨hIx_adj r hrx, hIy_adj r hry⟩
  have hpart := exists_clique_partition_complement_adj huniq hclique hn a ha hy_orth
    hx_not_a hy_not_a
  have hunion : Ix ∪ Iy = Finset.univ := by
    ext r
    simp only [Ix, Iy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hpart r
  have hIx_ne : Ix.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx.symm⟩⟩
  have hIy_ne : Iy.Nonempty := by
    by_contra hIy_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hIy_empty
    rw [hIy_empty, Finset.union_empty] at hunion
    exact not_forall_adj_nClique hclique (by omega) a ha hx_not_a fun r ↦
      hIx_adj r (hunion ▸ Finset.mem_univ r)
  have hIx2 : 2 ≤ Ix.card := clique_partition_card_ge_two huniq hclique hn a ha hy_orth
    hy_not_a hunion hIx_adj hIy_adj hIx_ne
  have hIy2 : 2 ≤ Iy.card := clique_partition_card_ge_two huniq hclique hn a ha hy_orth.symm
    hx_not_a (Finset.union_comm Ix Iy ▸ hunion) hIy_adj hIx_adj hIy_ne
  have hcard_sum : Ix.card + Iy.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  have hIx_lt : Ix.card < n - 1 := by omega
  have hIy_lt : Iy.card < n - 1 := by omega
  have hIx_nu : Ix ≠ Finset.univ := fun h ↦ by
    have hc := congrArg Finset.card h
    rw [Finset.card_fin] at hc
    omega
  have hIy_nu : Iy ≠ Finset.univ := fun h ↦ by
    have hc := congrArg Finset.card h
    rw [Finset.card_fin] at hc
    omega
  let u_x : Semigroup.nonZeroZeroDivisors S :=
    ⟨Semigroup.finsetProd (fun r ↦ (b r).1) Ix hIx_ne,
      finsetProd_complement_mem_nonZeroZeroDivisors huniq hclique hn a ha hIx_ne hIx_nu⟩
  let u_y : Semigroup.nonZeroZeroDivisors S :=
    ⟨Semigroup.finsetProd (fun r ↦ (b r).1) Iy hIy_ne,
      finsetProd_complement_mem_nonZeroZeroDivisors huniq hclique hn a ha hIy_ne hIy_nu⟩
  have hux_mem : u_x ∈ strataSet b Ix.card :=
    finsetProd_complement_mem_strataSet huniq hclique hn a ha hIx_ne hIx_nu
  have huy_mem : u_y ∈ strataSet b Iy.card :=
    finsetProd_complement_mem_strataSet huniq hclique hn a ha hIy_ne hIy_nu
  have hIy_eq : Iy = Ixᶜ := by
    ext r
    have hr := Finset.ext_iff.mp hunion r
    simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hr
    have hdj := Finset.disjoint_left.mp hdisj
    rw [Finset.mem_compl]
    exact ⟨fun hr_y hr_x ↦ hdj hr_x hr_y, fun hr_not ↦ hr.resolve_left hr_not⟩
  have hu_orth : (Semigroup.zeroDivisorGraph S).IsOrthogonal u_x u_y := by
    have hIc : (Ixᶜ).Nonempty := hIy_eq ▸ hIy_ne
    have hIc_nu : Ixᶜ ≠ Finset.univ := hIy_eq ▸ hIy_nu
    have h0 := isOrthogonal_finsetProd_compl huniq hclique hn a ha hIx_ne hIc hIx_nu hIc_nu
    have huy_eq : u_y = ⟨Semigroup.finsetProd (fun r ↦ (b r).1) Ixᶜ hIc,
        finsetProd_complement_mem_nonZeroZeroDivisors huniq hclique hn a ha hIc hIc_nu⟩ :=
      Subtype.ext (Semigroup.finsetProd_congr hIy_eq hIy_ne hIc fun _ _ ↦ rfl)
    exact huy_eq ▸ h0
  have hx_uy : (Semigroup.zeroDivisorGraph S).Adj x u_y :=
    adj_finsetProd_of_clique_partition huniq hclique hn a ha hy_orth hy_not_a hIx_ne hIy_ne
      hdisj hunion hIx_lt hIy_lt hIx_adj hx_not_strata
  have hy_ux : (Semigroup.zeroDivisorGraph S).Adj y u_x :=
    adj_finsetProd_of_clique_partition huniq hclique hn a ha hy_orth.symm hx_not_a hIy_ne hIx_ne
      hdisj.symm (Finset.union_comm Ix Iy ▸ hunion) hIy_lt hIx_lt hIy_adj hy_not_strata
  have hx_not_orth_uy : ¬ (Semigroup.zeroDivisorGraph S).IsOrthogonal x u_y := fun ho ↦ by
    have heq : x = u_x := (huniq u_y).unique ho.symm hu_orth.symm
    exact hx_not_strata Ix.card (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (heq ▸ hux_mem)
  have hy_not_orth_ux : ¬ (Semigroup.zeroDivisorGraph S).IsOrthogonal y u_x := fun ho ↦ by
    have heq : y = u_y := (huniq u_x).unique ho.symm hu_orth
    exact hy_not_strata Iy.card (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (heq ▸ huy_mem)
  rw [SimpleGraph.isOrthogonal_iff] at hx_not_orth_uy hy_not_orth_ux
  push Not at hx_not_orth_uy hy_not_orth_ux
  obtain ⟨s, hxs, huys⟩ := hx_not_orth_uy hx_uy
  obtain ⟨t, hyt, huxt⟩ := hy_not_orth_ux hy_ux
  have hxt_ne : x ≠ t := fun h ↦
    hu_orth.2 x ⟨h ▸ huxt, hx_uy.symm⟩
  have hxt_nadj : ¬ (Semigroup.zeroDivisorGraph S).Adj x t := fun hxt ↦
    hy_orth.2 t ⟨hxt, hyt⟩
  obtain ⟨z, hz⟩ := Semigroup.exists_neighborSet_union_subset_closedNeighborSet hxt_ne hxt_nadj
  have hs_z : s ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z := hz (Or.inl hxs)
  have hy_z : y ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z := hz (Or.inl hy_orth.adj)
  have huy_z : u_y ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z := hz (Or.inl hx_uy)
  have hux_z : u_x ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z := hz (Or.inr huxt.symm)
  by_cases hz_uy : z = u_y
  · rw [hz_uy, SimpleGraph.mem_closedNeighborSet] at hy_z
    rcases hy_z with hy_eq | hadj
    · exact hy_not_strata Iy.card (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (hy_eq ▸ huy_mem)
    · exact hu_orth.2 y ⟨hy_ux.symm, hadj⟩
  · by_cases hz_ux : z = u_x
    · rw [hz_ux, SimpleGraph.mem_closedNeighborSet] at hs_z
      rcases hs_z with hs_eq | hadj
      · exact hu_orth.2 x ⟨hs_eq ▸ hxs.symm, hx_uy.symm⟩
      · exact hu_orth.2 s ⟨hadj, huys⟩
    · rw [SimpleGraph.mem_closedNeighborSet] at hux_z huy_z
      exact hu_orth.2 z ⟨(hux_z.resolve_left (Ne.symm hz_ux)).symm,
        (huy_z.resolve_left (Ne.symm hz_uy)).symm⟩

/-- Finiteness of `neighborSet (a i)` and exact cardinality `2 ^ (n - 1) - 1`. -/
theorem natCard_neighborSet_clique_eq
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    (i : Fin n) :
    ((Semigroup.zeroDivisorGraph S).neighborSet (a i)).Finite ∧
      Nat.card ((Semigroup.zeroDivisorGraph S).neighborSet (a i)) = 2 ^ (n - 1) - 1 := by
  have heq := neighborSet_clique_eq_biUnion_layerNeighborSet huniq hclique hn a ha i
  have hai := clique_mem_strataSet_pred huniq hclique hn a ha i
  rw [heq]
  exact natCard_biUnion_layerNeighborSet huniq hclique hn a ha (le_refl (n - 1)) hai

/-- Exact degree of maximal-clique vertices:
`(Semigroup.zeroDivisorGraph S).degree (a i) = 2 ^ (n - 1) - 1`. -/
theorem degree_clique_eq
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    (i : Fin n)
    [Fintype ((Semigroup.zeroDivisorGraph S).neighborSet (a i))] :
    (Semigroup.zeroDivisorGraph S).degree (a i) = 2 ^ (n - 1) - 1 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact (natCard_neighborSet_clique_eq huniq hclique hn a ha i).2

/-- Exact layer decomposition of intermediate-strata neighborhoods: for `2 ≤ k ≤ n - 2` and
`x ∈ strataSet b k`, `neighborSet x = ⋃ j ∈ Finset.range k, layerNeighborSet ... n k j x`. -/
theorem neighborSet_strata_eq_biUnion_layerNeighborSet
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {k : ℕ} (hk2 : 2 ≤ k) (hk_ub : k ≤ n - 2)
    {x : Semigroup.nonZeroZeroDivisors S}
    (hx : x ∈ strataSet (fun r ↦ huniq.complement (a r)) k) :
    (Semigroup.zeroDivisorGraph S).neighborSet x =
      ⋃ j ∈ Finset.range k,
        layerNeighborSet (Semigroup.zeroDivisorGraph S)
          (strataSet (fun r ↦ huniq.complement (a r))) n k j x := by
  classical
  let b : Fin n → Semigroup.nonZeroZeroDivisors S := fun r ↦ huniq.complement (a r)
  let hb : ∀ r : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a r) (b r) :=
    fun r ↦ huniq.isOrthogonal_complement (a r)
  refine Set.Subset.antisymm ?_
    (biUnion_layerNeighborSet_subset_neighborSet (Semigroup.zeroDivisorGraph S)
      (strataSet b) n k x)
  intro y hy
  by_contra hyU
  have hy_not_strata : ∀ m ∈ Finset.Icc 1 (n - 1), y ∉ strataSet b m :=
    notMem_strata_biUnion_of_notMem_layerNeighborSet huniq hclique hn a ha
      (by omega : k ≤ n - 1) hx hy hyU
  obtain ⟨I, hI, hI_card, hxI⟩ := hx
  have hIc_nonempty : (Iᶜ).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_compl, Fintype.card_fin, hI_card]
    omega)
  obtain ⟨t₀, ht₀_c⟩ := hIc_nonempty
  have ht₀ : t₀ ∉ I := Finset.mem_compl.mp ht₀_c
  have hdown : ∀ m : ℕ, m ≤ k - 1 →
      ∀ (J : Finset (Fin n)) (hJ : J.Nonempty), J ⊆ I → J.card = k - m →
        y.1 * Semigroup.finsetProd (fun r ↦ (b r).1) J hJ = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ J hJ hJI hJcard
      have hJ_eq : J = I := Finset.eq_of_subset_of_card_le hJI (by omega)
      have hprod_eq : Semigroup.finsetProd (fun r ↦ (b r).1) J hJ = x.1 := by
        rw [hxI]
        exact Semigroup.finsetProd_congr hJ_eq hJ hI fun _ _ ↦ rfl
      rw [hprod_eq]
      exact (Semigroup.zeroDivisorGraph_adj.mp hy.symm).2
    | succ m ih =>
      intro hm J hJ hJI hJcard
      have hJ_lt : J.card < I.card := by omega
      have hsub : ∃ r ∈ I, r ∉ J := by
        by_contra hnone
        push Not at hnone
        have hIJ : I ⊆ J := fun r hr ↦ hnone r hr
        have hle := Finset.card_le_card hIJ
        omega
      obtain ⟨r, hrI, hrJ⟩ := hsub
      let J' : Finset (Fin n) := insert r J
      have hJ' : J'.Nonempty := J.insert_nonempty r
      have hJ'I : J' ⊆ I := Finset.insert_subset_iff.mpr ⟨hrI, hJI⟩
      have hJ'card : J'.card = k - m := by
        dsimp only [J']
        rw [Finset.card_insert_of_notMem hrJ, hJcard]
        omega
      have hyJ'0 := ih (by omega) J' hJ' hJ'I hJ'card
      have hJ'_eq : Semigroup.finsetProd (fun t ↦ (b t).1) J' hJ' =
          (b r).1 * Semigroup.finsetProd (fun t ↦ (b t).1) J hJ :=
        Semigroup.finsetProd_insert_of_notMem (fun t ↦ (b t).1) hJ hrJ
      have hmul_br : (y.1 * Semigroup.finsetProd (fun t ↦ (b t).1) J hJ) * (b r).1 = 0 := by
        calc (y.1 * Semigroup.finsetProd (fun t ↦ (b t).1) J hJ) * (b r).1
            = y.1 * ((b r).1 * Semigroup.finsetProd (fun t ↦ (b t).1) J hJ) := by
              rw [mul_assoc, mul_comm' (Semigroup.finsetProd _ J hJ) (b r).1]
          _ = y.1 * Semigroup.finsetProd (fun t ↦ (b t).1) J' hJ' := by rw [← hJ'_eq]
          _ = 0 := hyJ'0
      by_contra hne0
      let w : Semigroup.nonZeroZeroDivisors S :=
        ⟨y.1 * Semigroup.finsetProd (fun t ↦ (b t).1) J hJ,
          Semigroup.mem_nonZeroZeroDivisors_of_mul_eq_zero hne0 (b r).2.1 hmul_br⟩
      by_cases hw_br : w = b r
      · have ⟨s, hsJ⟩ := hJ
        have hsr : s ≠ r := fun h ↦ hrJ (h ▸ hsJ)
        have h1 : (a s).1 * w.1 = (a s).1 := by
          have hw_val : w.1 = (b r).1 := congrArg Subtype.val hw_br
          rw [hw_val]
          exact nClique_mul_complement_eq_self huniq hclique hn a ha hsr
        have h2 : (a s).1 * w.1 = 0 := by
          change (a s).1 * (y.1 * Semigroup.finsetProd (fun t ↦ (b t).1) J hJ) = 0
          rw [mul_comm' y.1 _, ← mul_assoc,
            nClique_mul_finsetProd_complement_eq_zero_of_mem huniq a hJ hsJ, zero_mul]
        rw [h2] at h1
        exact (a s).2.1 h1.symm
      · have hadj_w : (Semigroup.zeroDivisorGraph S).Adj (b r) w :=
          Semigroup.zeroDivisorGraph_adj.mpr ⟨Ne.symm hw_br, mul_comm' w.1 (b r).1 ▸ hmul_br⟩
        have hnb := neighborSet_complement_of_nClique huniq hclique hn a ha hb r
        have hw_ar : w = a r :=
          Set.mem_singleton_iff.mp
            (hnb ▸ (hadj_w : w ∈ (Semigroup.zeroDivisorGraph S).neighborSet (b r)))
        have hyt0_mul : y.1 * (a t₀).1 = 0 := by
          have ht₀J : t₀ ∉ J := fun h ↦ ht₀ (hJI h)
          have htr : r ≠ t₀ := fun h ↦ ht₀ (h ▸ hrI)
          have habs := nClique_mul_finsetProd_complement_eq_self_of_notMem huniq hclique hn a ha
            hJ ht₀J
          have hw_val : w.1 = (a r).1 := congrArg Subtype.val hw_ar
          calc y.1 * (a t₀).1
              = y.1 * ((a t₀).1 * Semigroup.finsetProd (fun t ↦ (b t).1) J hJ) := by rw [habs]
            _ = (y.1 * Semigroup.finsetProd (fun t ↦ (b t).1) J hJ) * (a t₀).1 := by
              rw [mul_comm' (a t₀).1 _, ← mul_assoc]
            _ = w.1 * (a t₀).1 := rfl
            _ = (a r).1 * (a t₀).1 := by rw [hw_val]
            _ = 0 := (Semigroup.zeroDivisorGraph_adj.mp
              (ha ⟨r, rfl⟩ ⟨t₀, rfl⟩ (a.injective.ne htr))).2
        have hy_ne_at0 : y ≠ a t₀ := fun h ↦
          hy_not_strata (n - 1) (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
            (h ▸ clique_mem_strataSet_pred huniq hclique hn a ha t₀)
        have hy_nb_at0 : y ∈ (Semigroup.zeroDivisorGraph S).neighborSet (a t₀) :=
          (Semigroup.zeroDivisorGraph_adj.mpr ⟨hy_ne_at0, hyt0_mul⟩).symm
        rw [neighborSet_clique_eq_biUnion_layerNeighborSet huniq hclique hn a ha t₀] at hy_nb_at0
        simp only [Set.mem_iUnion, exists_prop, Finset.mem_range] at hy_nb_at0
        obtain ⟨j, hj, hy_layer⟩ := hy_nb_at0
        have hj_mem : n - (n - 1) + j ∈ Finset.Icc 1 (n - 1) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact hy_not_strata (n - (n - 1) + j) hj_mem hy_layer.1
  obtain ⟨i₀, hi₀I⟩ := hI
  have hy_bi0 : y.1 * (b i₀).1 = 0 := by
    have h1 := hdown (k - 1) (le_refl _) {i₀} (Finset.singleton_nonempty i₀)
      (Finset.singleton_subset_iff.mpr hi₀I) (by simp only [Finset.card_singleton]; omega)
    simpa only [Semigroup.finsetProd_singleton] using h1
  have hy_ne_bi0 : y ≠ b i₀ := fun h ↦
    hy_not_strata 1 (Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩)
      (h ▸ complement_mem_strataSet_one b i₀)
  have hadj_y : (Semigroup.zeroDivisorGraph S).Adj (b i₀) y :=
    Semigroup.zeroDivisorGraph_adj.mpr ⟨Ne.symm hy_ne_bi0, mul_comm' y.1 (b i₀).1 ▸ hy_bi0⟩
  have hnb := neighborSet_complement_of_nClique huniq hclique hn a ha hb i₀
  have hy_ai0 : y = a i₀ :=
    Set.mem_singleton_iff.mp
      (hnb ▸ (hadj_y : y ∈ (Semigroup.zeroDivisorGraph S).neighborSet (b i₀)))
  exact hy_not_strata (n - 1) (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩)
    (hy_ai0 ▸ clique_mem_strataSet_pred huniq hclique hn a ha i₀)

/-- Finiteness and exact cardinality `2 ^ k - 1` for intermediate strata `2 ≤ k ≤ n - 2`. -/
theorem natCard_neighborSet_strata_eq
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {k : ℕ} (hk2 : 2 ≤ k) (hk_ub : k ≤ n - 2)
    {x : Semigroup.nonZeroZeroDivisors S}
    (hx : x ∈ strataSet (fun r ↦ huniq.complement (a r)) k) :
    ((Semigroup.zeroDivisorGraph S).neighborSet x).Finite ∧
      Nat.card ((Semigroup.zeroDivisorGraph S).neighborSet x) = 2 ^ k - 1 := by
  rw [neighborSet_strata_eq_biUnion_layerNeighborSet huniq hclique hn a ha hk2 hk_ub hx]
  exact natCard_biUnion_layerNeighborSet huniq hclique hn a ha (by omega : k ≤ n - 1) hx

/-- Exact degree of intermediate-strata vertices: `degree x = 2 ^ k - 1` for `2 ≤ k ≤ n - 2`
and `x ∈ strataSet b k`. -/
theorem degree_strata_eq
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {k : ℕ} (hk2 : 2 ≤ k) (hk_ub : k ≤ n - 2)
    {x : Semigroup.nonZeroZeroDivisors S}
    (hx : x ∈ strataSet (fun r ↦ huniq.complement (a r)) k)
    [Fintype ((Semigroup.zeroDivisorGraph S).neighborSet x)] :
    (Semigroup.zeroDivisorGraph S).degree x = 2 ^ k - 1 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact (natCard_neighborSet_strata_eq huniq hclique hn a ha hk2 hk_ub hx).2

/-- Unified neighborhood description across all strata `1 ≤ k ≤ n - 1`:
`neighborSet x = ⋃ j ∈ Finset.range k, layerNeighborSet ... n k j x`. -/
theorem neighborSet_mem_strataSet_eq_biUnion_layerNeighborSet
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1)
    {x : Semigroup.nonZeroZeroDivisors S}
    (hx : x ∈ strataSet (fun r ↦ huniq.complement (a r)) k) :
    (Semigroup.zeroDivisorGraph S).neighborSet x =
      ⋃ j ∈ Finset.range k,
        layerNeighborSet (Semigroup.zeroDivisorGraph S)
          (strataSet (fun r ↦ huniq.complement (a r))) n k j x := by
  let b : Fin n → Semigroup.nonZeroZeroDivisors S := fun r ↦ huniq.complement (a r)
  have hb : ∀ r : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a r) (b r) :=
    fun r ↦ huniq.isOrthogonal_complement (a r)
  by_cases hk_one : k = 1
  · subst hk_one
    rw [strataSet_one_eq_range] at hx
    obtain ⟨i, rfl⟩ := hx
    have hnb := neighborSet_complement_of_nClique huniq hclique hn a ha hb i
    have heq : (⋃ j ∈ Finset.range 1, layerNeighborSet (Semigroup.zeroDivisorGraph S)
        (strataSet b) n 1 j (b i)) = {a i} := by
      ext y
      simp only [Finset.range_one, Finset.mem_singleton, Set.mem_iUnion, exists_prop,
        exists_eq_left, mem_layerNeighborSet_iff, Nat.add_zero, hnb, Set.mem_singleton_iff]
      refine ⟨fun h ↦ h.2, fun hy ↦ ?_⟩
      subst hy
      exact ⟨clique_mem_strataSet_pred huniq hclique hn a ha i, rfl⟩
    exact hnb.trans heq.symm
  · by_cases hk_pred : k = n - 1
    · subst hk_pred
      rw [strataSet_pred_eq_range huniq hclique hn a ha] at hx
      obtain ⟨i, rfl⟩ := hx
      exact neighborSet_clique_eq_biUnion_layerNeighborSet huniq hclique hn a ha i
    · exact neighborSet_strata_eq_biUnion_layerNeighborSet huniq hclique hn a ha
        (by omega) (by omega) hx

/-- Unified finiteness and cardinality `2 ^ k - 1` of `neighborSet x` across all strata
`1 ≤ k ≤ n - 1`. -/
theorem natCard_neighborSet_mem_strataSet_eq
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1)
    {x : Semigroup.nonZeroZeroDivisors S}
    (hx : x ∈ strataSet (fun r ↦ huniq.complement (a r)) k) :
    ((Semigroup.zeroDivisorGraph S).neighborSet x).Finite ∧
      Nat.card ((Semigroup.zeroDivisorGraph S).neighborSet x) = 2 ^ k - 1 := by
  rw [neighborSet_mem_strataSet_eq_biUnion_layerNeighborSet huniq hclique hn a ha hk1 hk2 hx]
  exact natCard_biUnion_layerNeighborSet huniq hclique hn a ha hk2 hx

end ExactNeighborhoods

end Papers.arxiv_2604_15535
