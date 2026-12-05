module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan, "On the degree distribution of
   large tentacular Bienaymé-Galton-Watson trees", arXiv:2607.14792,
   https://arxiv.org/abs/2607.14792v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14792.ConditionedExpectations
public import Papers.arxiv_2607_14792.WalkBridge

/-!
# Reduced Tree Size, High-Degree Negligibility, and Main Asymptotics

Formalizes Section 3 and Theorem 1.1 of `arXiv:2607.14792v1`: the reduced tree $R(T)$ obtained
by contracting outdegree-$1$ vertices, deterministic handshaking identities, high-degree
negligibility (Lemma 3.3), asymptotic binarity of $R_n^{k_n}$
(Proposition 3.2), and outdegree asymptotics for $T_n^{k_n}$
(Theorem 1.1).

## Main declarations

- `reducedTree`, `reducedTreeCard`, `reducedTreePhi`, `reducedTreePhi_eq_treePhi_of_ne_one`,
  `reducedTreePhi_one_eq_zero`, `reducedTreeCard_eq_sub_treePhi_one`, `measurable_reducedTreePhi`,
  `measurable_reducedTreeCard`, `reducedTree_leaf_handshaking`, `reducedTreeCard_sub_one_eq`.
- `tendsto_condBGWMeasure_sum_mul_reducedTreePhi_ge` (Lemma 3.3).
- `tendsto_condBGWMeasure_reducedTreePhi_two_div`,
  `tendsto_condBGWMeasure_reducedTreeCard_div` (Proposition 3.2).
- `tendsto_condBGWMeasure_treePhi_two_div`,
  `tendsto_condBGWMeasure_treePhi_one_sub` (Theorem 1.1).

## Source correspondence

- `main.tex` (`arXiv:2607.14792v1`): Section 3 and Section 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_14792

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Finset

/-! ### 1. Reduced tree definitions, measurability, and handshaking identities -/

section ReducedTreeStatistics

/-- The reduced tree $R(T(\omega))$ obtained by contracting outdegree-$1$ vertices when
$T(\omega)$ is a finite rooted ordered tree, and $\emptyset$ otherwise. -/
noncomputable def reducedTree (ω : BGWSpace) : Set (List ℕ) := by
  classical
  exact if h : ∃ V : Finset (List ℕ), IsRootedOrderedTree V ∧ bgwTree ω = (V : Set (List ℕ)) then
    (reducedOrderedTree h.choose : Set (List ℕ)) else ∅

/-- Evaluation of `reducedTree` when $T(\omega)$ equals a finite rooted ordered tree $V$. -/
theorem reducedTree_eq_of_aliveSet {ω : BGWSpace} {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) (hω : bgwTree ω = (V : Set (List ℕ))) :
    reducedTree ω = (reducedOrderedTree V : Set (List ℕ)) := by
  classical
  simp only [reducedTree]; split_ifs with h
  · rw [Finset.coe_injective (h.choose_spec.2.symm.trans hω)]
  · exact absurd ⟨V, hV, hω⟩ h

/-- The number $|R(T(\omega))|$ of vertices in the reduced tree when $T(\omega)$ is a finite
rooted ordered tree, and $0$ otherwise. -/
noncomputable def reducedTreeCard (ω : BGWSpace) : ℕ := by
  classical
  exact if h : ∃ V : Finset (List ℕ), IsRootedOrderedTree V ∧ bgwTree ω = (V : Set (List ℕ)) then
    (reducedOrderedTree h.choose).card else 0

/-- Evaluation of `reducedTreeCard` when $T(\omega)$ equals a finite rooted ordered tree $V$. -/
theorem reducedTreeCard_eq_of_aliveSet {ω : BGWSpace} {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) (hω : bgwTree ω = (V : Set (List ℕ))) :
    reducedTreeCard ω = (reducedOrderedTree V).card := by
  classical
  simp only [reducedTreeCard]; split_ifs with h
  · rw [Finset.coe_injective (h.choose_spec.2.symm.trans hω)]
  · exact absurd ⟨V, hV, hω⟩ h

/-- The outdegree-$i$ count $\phi_i(R(T(\omega)))$ in the reduced tree when $T(\omega)$ is a
finite rooted ordered tree, and $0$ otherwise. -/
noncomputable def reducedTreePhi (i : ℕ) (ω : BGWSpace) : ℕ := by
  classical
  exact if h : ∃ V : Finset (List ℕ), IsRootedOrderedTree V ∧ bgwTree ω = (V : Set (List ℕ)) then
    treeDegreeCount i (reducedOrderedTree h.choose) else 0

/-- Evaluation of `reducedTreePhi` when $T(\omega)$ equals a finite rooted ordered tree $V$. -/
theorem reducedTreePhi_eq_of_aliveSet (i : ℕ) {ω : BGWSpace} {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) (hω : bgwTree ω = (V : Set (List ℕ))) :
    reducedTreePhi i ω = treeDegreeCount i (reducedOrderedTree V) := by
  classical
  simp only [reducedTreePhi]; split_ifs with h
  · rw [Finset.coe_injective (h.choose_spec.2.symm.trans hω)]
  · exact absurd ⟨V, hV, hω⟩ h

/-- For $i \neq 1$, $\phi_i(R(T(\omega))) = \phi_i(T(\omega))$ whenever $T(\omega)$ is a finite
rooted ordered tree. -/
theorem reducedTreePhi_eq_treePhi_of_ne_one {i : ℕ} (hi : i ≠ 1) {ω : BGWSpace}
    (hfin : ∃ V : Finset (List ℕ), IsRootedOrderedTree V ∧ bgwTree ω = (V : Set (List ℕ))) :
    reducedTreePhi i ω = treePhi i ω := by
  rcases hfin with ⟨V, hV, hω⟩
  rw [reducedTreePhi_eq_of_aliveSet i hV hω, hV.treeDegreeCount_reducedOrderedTree_of_ne_one hi,
    treePhi_eq_of_aliveSet i hV hω, treeDegreeCount_apply]

/-- The reduced tree has no vertices of outdegree $1$: $\phi_1(R(T(\omega))) = 0$. -/
@[simp]
theorem reducedTreePhi_one_eq_zero (ω : BGWSpace) : reducedTreePhi 1 ω = 0 := by
  classical
  simp only [reducedTreePhi]; split_ifs with h
  · exact h.choose_spec.1.treeDegreeCount_reducedOrderedTree_one
  · rfl

/-- On `{T ∈ 𝕋_n^k}`, $|R(T(\omega))| = n - \phi_1(T(\omega))$. -/
theorem reducedTreeCard_eq_sub_treePhi_one {n k : ℕ} {ω : BGWSpace}
    (hω : ω ∈ bgwSizeLeavesEvent n k) :
    reducedTreeCard ω = n - treePhi 1 ω := by
  obtain ⟨V, hVmem, htree⟩ := mem_bgwSizeLeavesEvent_iff.mp hω
  obtain ⟨hV, hnV, _⟩ := mem_treesOfSizeLeaves_iff.mp hVmem
  rw [reducedTreeCard_eq_of_aliveSet hV htree, hV.card_reducedOrderedTree, hnV,
    treePhi_eq_of_aliveSet 1 hV htree, treeDegreeCount_apply]

private lemma measurable_of_aliveSet_nat (f : BGWSpace → ℕ) (g : Finset (List ℕ) → ℕ)
    (heq : ∀ {ω : BGWSpace} {V : Finset (List ℕ)},
      IsRootedOrderedTree V → bgwTree ω = (V : Set (List ℕ)) → f ω = g V)
    (hzero : ∀ {ω : BGWSpace},
      (¬ ∃ V : Finset (List ℕ), IsRootedOrderedTree V ∧ bgwTree ω = (V : Set (List ℕ))) →
      f ω = 0) : Measurable f := by
  have hfib : ∀ {c : ℕ}, c ≠ 0 → MeasurableSet (f ⁻¹' {c}) := fun {c} hc ↦ by
    have hset : f ⁻¹' {c} = ⋃ (V : Finset (List ℕ)) (_ : IsRootedOrderedTree V ∧ g V = c),
        {ω : BGWSpace | bgwTree ω = (V : Set (List ℕ))} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
      refine ⟨fun h ↦ ?_, fun ⟨V, ⟨hV, hcard⟩, hω⟩ ↦ (heq hV hω).trans hcard⟩
      by_cases hex : ∃ V : Finset (List ℕ), IsRootedOrderedTree V ∧ bgwTree ω = (V : Set (List ℕ))
      · rcases hex with ⟨V, hV, hω⟩; exact ⟨V, ⟨hV, (heq hV hω).symm.trans h⟩, hω⟩
      · exact absurd ((hzero hex).symm.trans h) (Ne.symm hc)
    rw [hset]
    exact MeasurableSet.biUnion (Set.to_countable _) fun V _ ↦ measurableSet_bgwTree_eq V
  refine measurable_to_countable' fun c ↦ ?_
  by_cases hc : c = 0
  · subst hc
    have hcomp : f ⁻¹' {0} = (⋃ (d : ℕ) (_ : d ≠ 0), f ⁻¹' {d})ᶜ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
        Set.mem_iUnion, not_exists]
      exact ⟨fun h0 d hd h ↦ hd (h.symm.trans h0), fun h ↦ by_contra fun h0 ↦ h _ h0 rfl⟩
    rw [hcomp]
    exact MeasurableSet.compl (MeasurableSet.biUnion (Set.to_countable _) fun d hd ↦ hfib hd)
  · exact hfib hc

/-- Product measurability of `Papers.arxiv_2607_14792.reducedTreePhi` $i$ on `BGWSpace`. -/
@[fun_prop]
theorem measurable_reducedTreePhi (i : ℕ) : Measurable (reducedTreePhi i) :=
  measurable_of_aliveSet_nat (reducedTreePhi i) (fun V ↦ treeDegreeCount i (reducedOrderedTree V))
    (fun hV hω ↦ reducedTreePhi_eq_of_aliveSet i hV hω) fun {ω} h ↦ by
      classical
      simp only [reducedTreePhi]
      split_ifs
      rfl

/-- Product measurability of `Papers.arxiv_2607_14792.reducedTreeCard` on `BGWSpace`. -/
@[fun_prop]
theorem measurable_reducedTreeCard : Measurable reducedTreeCard :=
  measurable_of_aliveSet_nat reducedTreeCard (fun V ↦ (reducedOrderedTree V).card)
    (fun hV hω ↦ reducedTreeCard_eq_of_aliveSet hV hω) fun {ω} h ↦ by
      classical
      simp only [reducedTreeCard]
      split_ifs
      rfl

private lemma treeOffspringCount_lt_card {R : Finset (List ℕ)} (hR : IsRootedOrderedTree R)
    {u : List ℕ} (hu : u ∈ R) : treeOffspringCount R u < R.card := by
  have hle := Finset.single_le_sum (f := treeOffspringCount R) (fun _ _ ↦ Nat.zero_le _) hu
  rw [hR.sum_treeOffspringCount_eq_card_sub_one] at hle
  have hpos := hR.card_pos; omega

private lemma treeDegreeCount_eq_zero_of_card_le {R : Finset (List ℕ)}
    (hR : IsRootedOrderedTree R) {i : ℕ} (hi : R.card ≤ i) : treeDegreeCount i R = 0 := by
  rw [treeDegreeCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro _ hu; have hlt := treeOffspringCount_lt_card hR hu; omega

private lemma sum_treeDegreeCount_range_eq_card {R : Finset (List ℕ)}
    (hR : IsRootedOrderedTree R) {m : ℕ} (hm : R.card ≤ m) :
    ∑ i ∈ Finset.range m, treeDegreeCount i R = R.card :=
  (Finset.card_eq_sum_card_fiberwise fun _ hu ↦
    Finset.mem_range.mpr ((treeOffspringCount_lt_card hR hu).trans_le hm)).symm

private lemma sum_int_mul_treeDegreeCount_range {R : Finset (List ℕ)} (hR : IsRootedOrderedTree R)
    {m : ℕ} (hm : R.card ≤ m) :
    ∑ i ∈ Finset.range m, (i : ℤ) * (treeDegreeCount i R : ℤ) = (R.card : ℤ) - 1 := by
  have hnat : ∑ i ∈ Finset.range m, i * treeDegreeCount i R = R.card - 1 := by
    rw [← hR.sum_treeOffspringCount_eq_card_sub_one,
      ← Finset.sum_fiberwise_of_maps_to (g := treeOffspringCount R) (s := R)
        (t := Finset.range m) (fun _ hu ↦ Finset.mem_range.mpr
          ((treeOffspringCount_lt_card hR hu).trans_le hm))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2,
      Finset.sum_const, smul_eq_mul, mul_comm, treeDegreeCount_apply]
  have hZ : ((∑ i ∈ Finset.range m, i * treeDegreeCount i R : ℕ) : ℤ) =
      ((R.card - 1 : ℕ) : ℤ) := congrArg Nat.cast hnat
  have hpos := hR.card_pos
  push_cast at hZ; rwa [show ((R.card - 1 : ℕ) : ℤ) = (R.card : ℤ) - 1 by omega] at hZ

private lemma sum_range_succ_split (f : ℕ → ℤ) {n : ℕ} (hn : 2 ≤ n) :
    ∑ i ∈ Finset.range (n + 1), f i = f 0 + f 1 + f 2 + ∑ d ∈ Finset.Ico 2 n, f (d + 1) := by
  rw [← Finset.sum_range_add_sum_Ico f (by omega : 3 ≤ n + 1), ← Finset.sum_Ico_add' f 2 n 1]
  simp [Finset.sum_range_succ, add_assoc]

private lemma reducedOrderedTree_identities {R : Finset (List ℕ)} (hR : IsRootedOrderedTree R)
    (hc1 : treeDegreeCount 1 R = 0) {n : ℕ} (hn : 1 ≤ n) (hRn : R.card ≤ n) :
    ((treeDegreeCount 0 R : ℤ) - 1 = (treeDegreeCount 2 R : ℤ) +
        ∑ d ∈ Finset.Ico 2 n, (d : ℤ) * (treeDegreeCount (d + 1) R : ℤ)) ∧
      ((R.card : ℤ) - 1 = 2 * (treeDegreeCount 2 R : ℤ) +
        ∑ d ∈ Finset.Ico 2 n, ((d + 1 : ℕ) : ℤ) * (treeDegreeCount (d + 1) R : ℤ)) := by
  have hRpos := hR.card_pos
  by_cases hn1 : n = 1
  · subst hn1; have hR1 : R.card = 1 := by omega
    have hc0 : treeDegreeCount 0 R = 1 := by
      simpa [Finset.sum_range_one, hR1] using
        sum_treeDegreeCount_range_eq_card hR (by omega : R.card ≤ 1)
    have hc2 := treeDegreeCount_eq_zero_of_card_le hR (by omega : R.card ≤ 2)
    rw [hR1, hc0, hc2, Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]; norm_num
  · have hdeg : (∑ i ∈ Finset.range (n + 1), (treeDegreeCount i R : ℤ)) = (R.card : ℤ) := by
      exact_mod_cast sum_treeDegreeCount_range_eq_card hR (by omega)
    have hmul := sum_int_mul_treeDegreeCount_range hR (by omega : R.card ≤ n + 1)
    have hcard : (R.card : ℤ) - 1 = 2 * (treeDegreeCount 2 R : ℤ) +
        ∑ d ∈ Finset.Ico 2 n, ((d + 1 : ℕ) : ℤ) * (treeDegreeCount (d + 1) R : ℤ) := by
      rw [sum_range_succ_split (fun i ↦ (i : ℤ) * (treeDegreeCount i R : ℤ)) (by omega)] at hmul
      simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul, hc1, add_zero] at hmul
      exact hmul.symm
    have hleaf : (treeDegreeCount 0 R : ℤ) - 1 = (treeDegreeCount 2 R : ℤ) +
        ∑ d ∈ Finset.Ico 2 n, (d : ℤ) * (treeDegreeCount (d + 1) R : ℤ) := by
      have hdiff : ∑ i ∈ Finset.range (n + 1), ((i : ℤ) - 1) * (treeDegreeCount i R : ℤ) = -1 := by
        simp_rw [sub_mul, one_mul]; rw [Finset.sum_sub_distrib, hmul, hdeg]; ring
      rw [sum_range_succ_split (fun i ↦ ((i : ℤ) - 1) * (treeDegreeCount i R : ℤ))
        (by omega)] at hdiff
      simp only [Nat.cast_zero, zero_sub, neg_mul, one_mul, Nat.cast_one, sub_self, zero_mul,
        add_zero, hc1] at hdiff
      rw [Finset.sum_congr rfl (fun _ _ ↦ by push_cast; ring :
        ∀ d ∈ Finset.Ico 2 n, (((d + 1 : ℕ) : ℤ) - 1) * (treeDegreeCount (d + 1) R : ℤ) =
          (d : ℤ) * (treeDegreeCount (d + 1) R : ℤ)),
        show ((2 : ℕ) : ℤ) - 1 = 1 from rfl, one_mul] at hdiff
      linarith
    exact ⟨hleaf, hcard⟩

/-- On `{T ∈ 𝕋_n^k}`, `reducedTreePhi (d + 1) ω = 0` whenever `n ≤ d`. -/
theorem reducedTreePhi_succ_eq_zero_of_le {n k d : ℕ} {ω : BGWSpace}
    (hω : ω ∈ bgwSizeLeavesEvent n k) (hd : n ≤ d) :
    reducedTreePhi (d + 1) ω = 0 := by
  obtain ⟨V, hVmem, htree⟩ := mem_bgwSizeLeavesEvent_iff.mp hω
  obtain ⟨hV, hnV, _⟩ := mem_treesOfSizeLeaves_iff.mp hVmem
  rw [reducedTreePhi_eq_of_aliveSet (d + 1) hV htree]
  exact treeDegreeCount_eq_zero_of_card_le hV.reducedOrderedTree
    (by rw [hV.card_reducedOrderedTree, hnV]; omega)

/-- On `{T ∈ 𝕋_n^k}`, `reducedTreePhi i ω ≤ n` for all `i : ℕ`. -/
theorem reducedTreePhi_le_of_mem {n k : ℕ} (i : ℕ) {ω : BGWSpace}
    (hω : ω ∈ bgwSizeLeavesEvent n k) :
    reducedTreePhi i ω ≤ n := by
  obtain ⟨V, hVmem, htree⟩ := mem_bgwSizeLeavesEvent_iff.mp hω
  obtain ⟨hV, hnV, _⟩ := mem_treesOfSizeLeaves_iff.mp hVmem
  rw [reducedTreePhi_eq_of_aliveSet i hV htree, treeDegreeCount_apply]
  exact (Finset.card_filter_le _ _).trans (by rw [hV.card_reducedOrderedTree, hnV]; omega)

/-- **Leaf-handshaking identity for the reduced tree**: on `{T ∈ 𝕋_n^k}` with $1 \le n$,
$k - 1 = \phi_2(R) + \sum_{d=2}^{n-1} d \phi_{d+1}(R)$. -/
theorem reducedTree_leaf_handshaking {n k : ℕ} (hn : 1 ≤ n) {ω : BGWSpace}
    (hω : ω ∈ bgwSizeLeavesEvent n k) :
    (k : ℤ) - 1 =
      (reducedTreePhi 2 ω : ℤ) +
        ∑ d ∈ Finset.Ico 2 n, (d : ℤ) * (reducedTreePhi (d + 1) ω : ℤ) := by
  obtain ⟨V, hVmem, htree⟩ := mem_bgwSizeLeavesEvent_iff.mp hω
  obtain ⟨hV, hnV, hleaf⟩ := mem_treesOfSizeLeaves_iff.mp hVmem
  have hc0 : treeDegreeCount 0 (reducedOrderedTree V) = k := by
    rw [hV.treeDegreeCount_reducedOrderedTree_of_ne_one (by omega), treeDegreeCount_apply, hleaf]
  have hRn : (reducedOrderedTree V).card ≤ n := by rw [hV.card_reducedOrderedTree, hnV]; omega
  simp_rw [reducedTreePhi_eq_of_aliveSet _ hV htree]; rw [← hc0]
  exact (reducedOrderedTree_identities hV.reducedOrderedTree
    hV.treeDegreeCount_reducedOrderedTree_one hn hRn).1

/-- On `{T ∈ 𝕋_n^k}`, the tail series over $\{d : \mathbb{N} \mid 2 \le d\}$ equals the finite
sum over `Finset.Ico 2 n`. -/
theorem tsum_mul_reducedTreePhi_eq_sum_Ico {n k : ℕ} {ω : BGWSpace}
    (hω : ω ∈ bgwSizeLeavesEvent n k) :
    (∑' d : {d : ℕ // 2 ≤ d}, (d.1 : ℝ) * (reducedTreePhi (d.1 + 1) ω : ℝ)) =
      ∑ d ∈ Finset.Ico 2 n, (d : ℝ) * (reducedTreePhi (d + 1) ω : ℝ) := by
  let s : Finset {d : ℕ // 2 ≤ d} := (Finset.Ico 2 n).subtype fun d ↦ 2 ≤ d
  rw [tsum_eq_sum (s := s)]
  · refine Finset.sum_bij (fun x _ ↦ x.1) (fun _ hx ↦ by simpa [s] using hx)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun d hd ↦ ?_) (fun _ _ ↦ rfl)
    exact ⟨⟨d, (Finset.mem_Ico.mp hd).1⟩, Finset.mem_subtype.mpr hd, rfl⟩
  · intro x hx
    simp only [s, Finset.mem_subtype, Finset.mem_Ico, not_and, not_lt] at hx
    rw [reducedTreePhi_succ_eq_zero_of_le hω (hx x.2), Nat.cast_zero, mul_zero]

/-- **Reduced-tree size identity**: on `{T ∈ 𝕋_n^k}` with $1 \le n$,
$|R| - 1 = 2 \phi_2(R) + \sum_{d=2}^{n-1} (d + 1) \phi_{d+1}(R)$. -/
theorem reducedTreeCard_sub_one_eq {n k : ℕ} (hn : 1 ≤ n) {ω : BGWSpace}
    (hω : ω ∈ bgwSizeLeavesEvent n k) :
    (reducedTreeCard ω : ℤ) - 1 =
      2 * (reducedTreePhi 2 ω : ℤ) +
        ∑ d ∈ Finset.Ico 2 n, ((d + 1 : ℕ) : ℤ) * (reducedTreePhi (d + 1) ω : ℤ) := by
  obtain ⟨V, hVmem, htree⟩ := mem_bgwSizeLeavesEvent_iff.mp hω
  obtain ⟨hV, hnV, _⟩ := mem_treesOfSizeLeaves_iff.mp hVmem
  have hRn : (reducedOrderedTree V).card ≤ n := by rw [hV.card_reducedOrderedTree, hnV]; omega
  rw [reducedTreeCard_eq_of_aliveSet hV htree]; simp_rw [reducedTreePhi_eq_of_aliveSet _ hV htree]
  exact (reducedOrderedTree_identities hV.reducedOrderedTree
    hV.treeDegreeCount_reducedOrderedTree_one hn hRn).2

end ReducedTreeStatistics

/-! ### 2. High-degree negligibility (Lemma 3.3) -/

section HighDegreeNegligibility

private lemma sum_Ico_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr4 : r ≤ 1 / 4) (m : ℕ) :
    ∑ d ∈ Finset.Ico 2 m, (d : ℝ) * r ^ d ≤ 4 * r ^ 2 := by
  by_cases hm : m ≤ 2
  · rw [Finset.Ico_eq_empty_of_le hm, Finset.sum_empty]; positivity
  · rw [Finset.sum_Ico_eq_sum_range]
    have hnat : ∀ j : ℕ, 2 + j ≤ 2 * 2 ^ j := Nat.rec (by norm_num) fun j ih ↦ by
      have := Nat.one_le_pow j 2 (by norm_num); omega
    have hterm : ∀ j ∈ Finset.range (m - 2),
        ((2 + j : ℕ) : ℝ) * r ^ (2 + j) ≤ (2 * r ^ 2) * (1 / 2 : ℝ) ^ j := fun j _ ↦
      calc ((2 + j : ℕ) : ℝ) * r ^ (2 + j)
          ≤ (2 * (2 : ℝ) ^ j) * r ^ (2 + j) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hnat j) (pow_nonneg hr0 _)
        _ = (2 * r ^ 2) * (2 * r) ^ j := by rw [pow_add, mul_pow]; ring
        _ ≤ (2 * r ^ 2) * (1 / 2 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) j)
              (by positivity)
    have hgeom : ∑ j ∈ Finset.range (m - 2), (1 / 2 : ℝ) ^ j ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
        show ((1 / 2 : ℝ) ^ (m - 2) - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ (m - 2)) by ring]
      linarith [show 0 ≤ (1 / 2 : ℝ) ^ (m - 2) by positivity]
    calc ∑ j ∈ Finset.range (m - 2), ((2 + j : ℕ) : ℝ) * r ^ (2 + j)
        ≤ (2 * r ^ 2) * ∑ j ∈ Finset.range (m - 2), (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (2 * r ^ 2) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 4 * r ^ 2 := by ring

private lemma condBGWMeasure_sum_Ico_markov_bound (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n k : ℕ} (hk : 1 ≤ k) (hpos : 0 < (bgwMeasure μ).real (bgwSizeLeavesEvent n k))
    {ε : ℝ} (hε : 0 < ε) :
    (condBGWMeasure μ n k).real
        {ω | ε * (k : ℝ) ≤ ∑ d ∈ Finset.Ico 2 n, (d : ℝ) * (reducedTreePhi (d + 1) ω : ℝ)} ≤
      (ε * (k : ℝ))⁻¹ *
        ∑ d ∈ Finset.Ico 2 n, (d : ℝ) * ∫ ω, (treePhi (d + 1) ω : ℝ) ∂(condBGWMeasure μ n k) := by
  have _ : IsProbabilityMeasure (condBGWMeasure μ n k) := by
    rw [condBGWMeasure_def]
    exact cond_isProbabilityMeasure fun h0 ↦ by simp [Measure.real, h0] at hpos
  let f : ℕ → BGWSpace → ℝ := fun d ω ↦
    (bgwSizeLeavesEvent n k).indicator (fun ω' ↦ (d : ℝ) * (reducedTreePhi (d + 1) ω' : ℝ)) ω
  let S' : BGWSpace → ℝ := fun ω ↦ ∑ d ∈ Finset.Ico 2 n, f d ω
  have hf_int : ∀ d ∈ Finset.Ico 2 n, Integrable (f d) (condBGWMeasure μ n k) := fun d hd ↦ by
    refine Integrable.of_bound ((measurable_const.mul ((measurable_from_top (f := fun m : ℕ ↦
      (m : ℝ))).comp (measurable_reducedTreePhi (d + 1)))).indicator
      (measurableSet_bgwSizeLeavesEvent n k)).aestronglyMeasurable ((n : ℝ) * (n : ℝ))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ bgwSizeLeavesEvent n k
    · rw [show f d ω = (d : ℝ) * (reducedTreePhi (d + 1) ω : ℝ) from Set.indicator_of_mem hω _,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (by exact_mod_cast (Finset.mem_Ico.mp hd).2.le)
        (by exact_mod_cast reducedTreePhi_le_of_mem (d + 1) hω)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · simp only [f, Set.indicator_of_notMem hω, norm_zero]; positivity
  have hS'_nn : 0 ≤ᵐ[condBGWMeasure μ n k] S' := Filter.Eventually.of_forall fun ω ↦
    Finset.sum_nonneg fun d _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _
  have hreal_eq : (condBGWMeasure μ n k).real
        {ω | ε * (k : ℝ) ≤ ∑ d ∈ Finset.Ico 2 n, (d : ℝ) * (reducedTreePhi (d + 1) ω : ℝ)} =
      (condBGWMeasure μ n k).real {ω | ε * (k : ℝ) ≤ S' ω} := by
    rw [condBGWMeasure_real_eq, condBGWMeasure_real_eq]; congr 2; ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact and_congr_right fun hω ↦ by simp [S', f, Set.indicator_of_mem hω]
  have hle : (condBGWMeasure μ n k).real {ω | ε * (k : ℝ) ≤ S' ω} ≤
      (ε * (k : ℝ))⁻¹ * ∫ ω, S' ω ∂(condBGWMeasure μ n k) := by
    rw [← div_eq_inv_mul, le_div_iff₀' (mul_pos hε (Nat.cast_pos.mpr hk))]
    exact mul_meas_ge_le_integral_of_nonneg hS'_nn (integrable_finsetSum _ hf_int) _
  rw [hreal_eq]; refine hle.trans_eq ?_; congr 1
  rw [show ∫ ω, S' ω ∂(condBGWMeasure μ n k) = ∑ d ∈ Finset.Ico 2 n, ∫ ω, f d ω ∂_ from
    integral_finsetSum _ hf_int]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [condBGWMeasure_integral_eq, condBGWMeasure_integral_eq, ← mul_div_assoc]; congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ bgwSizeLeavesEvent n k
  · obtain ⟨V, hVmem, htree⟩ := mem_bgwSizeLeavesEvent_iff.mp hω
    obtain ⟨hV, _, _⟩ := mem_treesOfSizeLeaves_iff.mp hVmem
    have hphi := reducedTreePhi_eq_treePhi_of_ne_one
      (by have := (Finset.mem_Ico.mp hd).1; omega : d + 1 ≠ 1) ⟨V, hV, htree⟩
    simp only [f, Set.indicator_of_mem hω, hphi]
  · simp only [f, Set.indicator_of_notMem hω, mul_zero]

/-- **Lemma 3.3 (`\label{prop_deg_Rnk}`, finite-sum form)**: under `SublinearLeafRegime μ k` and
`HasPosBinaryOffspring μ`, for every $\varepsilon > 0$,
$\mathbb{P}(\sum_{d=2}^{n-1} d \phi_{d+1}(R_n^{k_n}) \ge \varepsilon k_n) \to 0$. -/
theorem tendsto_condBGWMeasure_sum_Ico_mul_reducedTreePhi_ge {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ (condBGWMeasure μ n (k n)).real
      {ω | ε * (k n : ℝ) ≤ ∑ d ∈ Finset.Ico 2 n, (d : ℝ) * (reducedTreePhi (d + 1) ω : ℝ)})
      atTop (𝓝 0) := by
  have := hreg.isProb
  let η := nonnegStepLaw μ
  have hη_prob := isProbabilityMeasure_nonnegStepLaw μ hreg.measure_real_zero_lt_one
  have hη0 : 0 < η.real {0} := by
    dsimp [η]; rw [nonnegStepLaw_real_singleton]; exact div_pos hreg.one_pos hreg.one_sub_zero_pos
  have hη1 : 0 < η.real {1} := by
    dsimp [η]; rw [nonnegStepLaw_real_singleton]
    exact div_pos (hasPosBinaryOffspring_iff μ |>.mp h2) hreg.one_sub_zero_pos
  obtain ⟨b, hb⟩ := exists_eventually_saddlepoint η hη0 hη1 hreg.sublinear hreg.tendsto_atTop
  have hb_zero := tendsto_saddlepoint_zero η hη0 hη1 hreg.sublinear hreg.tendsto_atTop hb
  have hb_div := tendsto_saddlepoint_div η hη0 hη1 hreg.sublinear hreg.tendsto_atTop hb
  obtain ⟨C₁, hC₁, hev_num⟩ :=
    eventually_pi_prob_shift_le η hη0 hη1 hreg.sublinear hreg.tendsto_atTop 1 hb
  have hden_lim := tendsto_pi_prob_shift_asymp η hη0 hη1 hreg.sublinear hreg.tendsto_atTop 0 1 hb
  let C_ratio : ℝ := 2 * C₁ * Real.sqrt (2 * Real.pi) / η.real {0}
  let C_b : ℝ := 2 * (η.real {0} / η.real {1})
  let C_tot : ℝ := 4 * C_ratio * C_b ^ 2 / ε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hreg.sublinear.const_mul C_tot)
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1, hreg.eventually_one_le_k,
    hreg.eventually_two_mul_k_le_n, eventually_bgwSizeLeavesEvent_pos hreg h2,
    hb, hb_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hb_div.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    hev_num, hden_lim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with
    n hn1 hk1 hk2 hpos ⟨hb0, hb1, _⟩ hb_quarter hb_asymp hnum_n hden_n
  have hkn_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hG_ge : η.real {0} ≤ natGenFun η (b n) := (natGenFun_zero η).symm.trans_le
    (monotoneOn_natGenFun η ⟨le_rfl, zero_le_one⟩ ⟨hb0.le, hb1.le⟩ hb0.le)
  have hG_pos : 0 < natGenFun η (b n) := lt_of_lt_of_le hη0 hG_ge
  have hb_le_Cb : b n ≤ C_b * ((k n : ℝ) / (n : ℝ)) := by
    rw [div_lt_iff₀ (by positivity)] at hb_asymp
    exact hb_asymp.le.trans_eq (by dsimp [C_b]; ring)
  let den_walk : ℝ := (Measure.pi fun _ : Fin (n - k n) ↦ η).real
    {y : Fin (n - k n) → ℕ | ∑ j : Fin (n - k n), (y j : ℤ) = (k n : ℤ) - 1}
  let den_asymp : ℝ := (1 / Real.sqrt (2 * Real.pi * (k n : ℝ))) *
    (natGenFun η (b n) ^ (n - k n) / b n ^ (k n - 1))
  have hden_ge : (1 / 2 : ℝ) * den_asymp ≤ den_walk := by
    dsimp [den_walk, den_asymp]
    rw [← show ((k n : ℤ) - 1).toNat = k n - 1 by omega, ← Nat.sub_zero (n - k n)]
    exact (lt_div_iff₀ (by dsimp [den_asymp]; positivity)).mp hden_n |>.le
  have hden_pos : 0 < den_walk := lt_of_lt_of_le (by dsimp [den_asymp]; positivity) hden_ge
  have hterm_bound : ∀ d ∈ Finset.Ico 2 n,
      (d : ℝ) * ∫ ω, (treePhi (d + 1) ω : ℝ) ∂(condBGWMeasure μ n (k n)) ≤
        (n : ℝ) * C_ratio * ((d : ℝ) * b n ^ d) := fun d hd ↦ by
    have hd2 : 2 ≤ d := (Finset.mem_Ico.mp hd).1
    rw [condBGWMeasure_integral_treePhi μ hn1 hpos d]
    by_cases hdk : d < k n
    · have hnum_le := hnum_n (-((d : ℤ) + 1)) (by omega) (by omega)
      rw [show ((k n : ℤ) + -((d : ℤ) + 1)).toNat = k n - d - 1 by omega,
        show (k n : ℤ) + -((d : ℤ) + 1) = (k n : ℤ) - (d : ℤ) - 1 by ring] at hnum_le
      let p_num : ℝ := (Measure.pi fun _ : Fin (n - k n - 1) ↦ η).real
        {z : Fin (n - k n - 1) → ℕ | ∑ j, (z j : ℤ) = (k n : ℤ) - (d : ℤ) - 1}
      have hratio_le : p_num / den_walk ≤ C_ratio * b n ^ d := by
        refine (div_le_div₀ (by positivity) hnum_le (by dsimp [den_asymp]; positivity)
          hden_ge).trans ?_
        have heq_simpl : (C₁ * (1 / Real.sqrt (k n)) *
            (natGenFun η (b n) ^ (n - k n - 1) / b n ^ (k n - d - 1))) / ((1 / 2) * den_asymp) =
            (2 * C₁ * Real.sqrt (2 * Real.pi) / natGenFun η (b n)) * b n ^ d := by
          dsimp [den_asymp]
          rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) (k n : ℝ),
            show natGenFun η (b n) ^ (n - k n) =
              natGenFun η (b n) ^ (n - k n - 1) * natGenFun η (b n) by
              rw [← pow_succ, show n - k n - 1 + 1 = n - k n by omega],
            show b n ^ (k n - 1) = b n ^ (k n - d - 1) * b n ^ d by
              rw [← pow_add, show k n - d - 1 + d = k n - 1 by omega]]
          have hs1 : Real.sqrt (k n) ≠ 0 := (Real.sqrt_pos.mpr hkn_pos).ne'
          have hs2 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          field_simp [hs1, hs2, hG_pos.ne', hb0.ne']
        rw [heq_simpl]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) hη0 hG_ge) (pow_nonneg hb0.le d)
      have hηd_le : η.real {d} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _) (measure_ne_top η _)).trans_eq probReal_univ
      calc (d : ℝ) * (((n - k n : ℕ) : ℝ) * η.real {d} * (p_num / den_walk))
          ≤ (d : ℝ) * ((n : ℝ) * 1 * (C_ratio * b n ^ d)) := by
            gcongr; exact_mod_cast Nat.sub_le n (k n)
        _ = (n : ℝ) * C_ratio * ((d : ℝ) * b n ^ d) := by ring
    · rw [pi_real_sum_eq_zero_of_neg η (n - k n - 1) (by omega), zero_div, mul_zero, mul_zero]
      positivity
  have hsum_le :
      ∑ d ∈ Finset.Ico 2 n, (d : ℝ) * ∫ ω, (treePhi (d + 1) ω : ℝ) ∂(condBGWMeasure μ n (k n)) ≤
        (n : ℝ) * C_ratio * (4 * b n ^ 2) := (Finset.sum_le_sum hterm_bound).trans <| by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_Ico_mul_pow_le hb0.le hb_quarter.le n) (by positivity)
  calc (condBGWMeasure μ n (k n)).real
        {ω | ε * (k n : ℝ) ≤ ∑ d ∈ Finset.Ico 2 n, (d : ℝ) * (reducedTreePhi (d + 1) ω : ℝ)}
      ≤ (ε * (k n : ℝ))⁻¹ * ((n : ℝ) * C_ratio * (4 * b n ^ 2)) :=
        (condBGWMeasure_sum_Ico_markov_bound μ hk1 hpos hε).trans
          (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    _ ≤ (ε * (k n : ℝ))⁻¹ *
          ((n : ℝ) * C_ratio * (4 * (C_b ^ 2 * ((k n : ℝ) / (n : ℝ)) ^ 2))) := by
        have hb_sq : b n ^ 2 ≤ C_b ^ 2 * ((k n : ℝ) / (n : ℝ)) ^ 2 := by
          simpa only [mul_pow] using pow_le_pow_left₀ hb0.le hb_le_Cb 2
        gcongr
    _ = C_tot * ((k n : ℝ) / (n : ℝ)) := by
        dsimp [C_tot]; field_simp [hε.ne', hkn_pos.ne', hn_pos.ne']

/-- **Lemma 3.3**: under `SublinearLeafRegime μ k` and
`HasPosBinaryOffspring μ`, for every $\varepsilon > 0$,
$\mathbb{P}(\sum_{d \ge 2} d \phi_{d+1}(R_n^{k_n}) \ge \varepsilon k_n) \to 0$. -/
theorem tendsto_condBGWMeasure_sum_mul_reducedTreePhi_ge {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ (condBGWMeasure μ n (k n)).real
      {ω | ε * (k n : ℝ) ≤
        ∑' d : {d : ℕ // 2 ≤ d}, (d.1 : ℝ) * (reducedTreePhi (d.1 + 1) ω : ℝ)})
      atTop (𝓝 0) := by
  have := hreg.isProb
  refine (tendsto_condBGWMeasure_sum_Ico_mul_reducedTreePhi_ge hreg h2 ε hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [condBGWMeasure_real_eq, condBGWMeasure_real_eq]; congr 2; ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact and_congr_right fun hω ↦ by rw [tsum_mul_reducedTreePhi_eq_sum_Ico hω]

end HighDegreeNegligibility

/-! ### 3. Asymptotic size of `R_n^{k_n}` (Proposition 3.2) and `T_n^{k_n}` (Theorem 1.1) -/

section MainAsymptotics

private lemma tendsto_condBGWMeasure_div_sub_of_bound {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ) (ε : ℝ) (hε : 0 < ε)
    (F : BGWSpace → ℝ) (c : ℝ)
    (hbound : ∀ {n : ℕ} {ω : BGWSpace}, 1 ≤ n → 1 ≤ k n → ω ∈ bgwSizeLeavesEvent n (k n) →
      |F ω / (k n : ℝ) - c| ≤ (1 : ℝ) / (k n : ℝ) +
        (∑ d ∈ Finset.Ico 2 n, (d : ℝ) * (reducedTreePhi (d + 1) ω : ℝ)) / (k n : ℝ)) :
    Tendsto (fun n ↦ (condBGWMeasure μ n (k n)).real {ω | ε ≤ |F ω / (k n : ℝ) - c|})
      atTop (𝓝 0) := by
  have := hreg.isProb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_condBGWMeasure_sum_Ico_mul_reducedTreePhi_ge hreg h2 (ε / 2) (half_pos hε))
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  have hk_inv : Tendsto (fun n ↦ (1 : ℝ) / (k n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hreg.tendsto_atTop)
  filter_upwards [eventually_ge_atTop 1, hreg.eventually_one_le_k,
    hk_inv.eventually (gt_mem_nhds (half_pos hε))] with n hn1 hk1 hkinv
  rw [condBGWMeasure_real_eq, condBGWMeasure_real_eq]
  refine div_le_div_of_nonneg_right (measureReal_mono ?_ (measure_ne_top (bgwMeasure μ) _))
    measureReal_nonneg
  rintro ω ⟨hω, hge⟩
  have hge' : ε ≤ |F ω / (k n : ℝ) - c| := hge
  exact ⟨hω, (le_div_iff₀ (Nat.cast_pos.mpr hk1)).mp
    (show ε / 2 ≤ _ by linarith [hbound hn1 hk1 hω])⟩

/-- **Proposition 3.2 (`\label{prop_size_R}`, part 1)**: under `SublinearLeafRegime μ k` and
`HasPosBinaryOffspring μ`, $\phi_2(R_n^{k_n}) / k_n \to 1$ in probability. -/
theorem tendsto_condBGWMeasure_reducedTreePhi_two_div {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ (condBGWMeasure μ n (k n)).real
      {ω | ε ≤ |(reducedTreePhi 2 ω : ℝ) / (k n : ℝ) - 1|})
      atTop (𝓝 0) := by
  refine tendsto_condBGWMeasure_div_sub_of_bound hreg h2 ε hε
    (fun ω ↦ (reducedTreePhi 2 ω : ℝ)) 1 fun {n} {ω} hn1 hk1 hω ↦ ?_
  have hkn_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
  have hhand : (k n : ℝ) - 1 = (reducedTreePhi 2 ω : ℝ) +
      ∑ d ∈ Finset.Ico 2 n, (d : ℝ) * (reducedTreePhi (d + 1) ω : ℝ) := by
    exact_mod_cast reducedTree_leaf_handshaking hn1 hω
  have hsum_nn : 0 ≤ ∑ d ∈ Finset.Ico 2 n, (d : ℝ) * (reducedTreePhi (d + 1) ω : ℝ) :=
    Finset.sum_nonneg fun d _ ↦ by positivity
  rw [show (reducedTreePhi 2 ω : ℝ) / (k n : ℝ) - 1 =
      -(1 + ∑ d ∈ Finset.Ico 2 n, (d : ℝ) * (reducedTreePhi (d + 1) ω : ℝ)) / (k n : ℝ) by
    field_simp [hkn_pos.ne']; linarith,
    abs_div, abs_neg, abs_of_pos hkn_pos, abs_of_nonneg (by linarith), add_div]

/-- **Proposition 3.2 (`\label{prop_size_R}`, part 2)**: under `SublinearLeafRegime μ k` and
`HasPosBinaryOffspring μ`, $|R_n^{k_n}| / k_n \to 2$ in probability. -/
theorem tendsto_condBGWMeasure_reducedTreeCard_div {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ (condBGWMeasure μ n (k n)).real
      {ω | ε ≤ |(reducedTreeCard ω : ℝ) / (k n : ℝ) - 2|})
      atTop (𝓝 0) := by
  refine tendsto_condBGWMeasure_div_sub_of_bound hreg h2 ε hε
    (fun ω ↦ (reducedTreeCard ω : ℝ)) 2 fun {n} {ω} hn1 hk1 hω ↦ ?_
  have hkn_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
  have hhand : (k n : ℝ) - 1 = (reducedTreePhi 2 ω : ℝ) +
      ∑ d ∈ Finset.Ico 2 n, (d : ℝ) * (reducedTreePhi (d + 1) ω : ℝ) := by
    exact_mod_cast reducedTree_leaf_handshaking hn1 hω
  have hcard : (reducedTreeCard ω : ℝ) - 1 = 2 * (reducedTreePhi 2 ω : ℝ) +
      ∑ d ∈ Finset.Ico 2 n, ((d + 1 : ℕ) : ℝ) * (reducedTreePhi (d + 1) ω : ℝ) := by
    exact_mod_cast reducedTreeCard_sub_one_eq hn1 hω
  have hsub : (∑ d ∈ Finset.Ico 2 n, ((d + 1 : ℕ) : ℝ) * (reducedTreePhi (d + 1) ω : ℝ)) -
      2 * ∑ d ∈ Finset.Ico 2 n, (d : ℝ) * (reducedTreePhi (d + 1) ω : ℝ) =
      -∑ d ∈ Finset.Ico 2 n, ((d : ℝ) - 1) * (reducedTreePhi (d + 1) ω : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  have hsum_nn : 0 ≤ ∑ d ∈ Finset.Ico 2 n, ((d : ℝ) - 1) * (reducedTreePhi (d + 1) ω : ℝ) :=
    Finset.sum_nonneg fun d hd ↦ mul_nonneg (sub_nonneg.mpr (by
      exact_mod_cast (by have := (Finset.mem_Ico.mp hd).1; omega : 1 ≤ d))) (Nat.cast_nonneg _)
  rw [show (reducedTreeCard ω : ℝ) / (k n : ℝ) - 2 =
      -(1 + ∑ d ∈ Finset.Ico 2 n, ((d : ℝ) - 1) * (reducedTreePhi (d + 1) ω : ℝ)) /
        (k n : ℝ) by field_simp [hkn_pos.ne']; linarith,
    abs_div, abs_neg, abs_of_pos hkn_pos, abs_of_nonneg (by linarith), add_div]
  have hsum_le : ∑ d ∈ Finset.Ico 2 n, ((d : ℝ) - 1) * (reducedTreePhi (d + 1) ω : ℝ) ≤
      ∑ d ∈ Finset.Ico 2 n, (d : ℝ) * (reducedTreePhi (d + 1) ω : ℝ) :=
    Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  linarith [div_le_div_of_nonneg_right hsum_le hkn_pos.le]

/-- **Theorem 1.1 (`\label{Th_size_R}`, part 1)**: under `SublinearLeafRegime μ k` and
`HasPosBinaryOffspring μ`, $\phi_2(T_n^{k_n}) / k_n \to 1$ in probability. -/
theorem tendsto_condBGWMeasure_treePhi_two_div {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ (condBGWMeasure μ n (k n)).real
      {ω | ε ≤ |(treePhi 2 ω : ℝ) / (k n : ℝ) - 1|})
      atTop (𝓝 0) := by
  have := hreg.isProb
  refine (tendsto_condBGWMeasure_reducedTreePhi_two_div hreg h2 ε hε).congr fun n ↦ ?_
  rw [condBGWMeasure_real_eq, condBGWMeasure_real_eq]; congr 2; ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hω ↦ ?_
  obtain ⟨V, hVmem, htree⟩ := mem_bgwSizeLeavesEvent_iff.mp hω
  rw [reducedTreePhi_eq_treePhi_of_ne_one (by omega : (2 : ℕ) ≠ 1)
    ⟨V, (mem_treesOfSizeLeaves_iff.mp hVmem).1, htree⟩]

/-- **Theorem 1.1 (`\label{Th_size_R}`, part 2)**: under `SublinearLeafRegime μ k` and
`HasPosBinaryOffspring μ`, $(\phi_1(T_n^{k_n}) - (n - 2k_n)) / k_n \to 0$ in probability. -/
theorem tendsto_condBGWMeasure_treePhi_one_sub {μ : Measure ℕ} {k : ℕ → ℕ}
    (hreg : SublinearLeafRegime μ k) (h2 : HasPosBinaryOffspring μ) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ (condBGWMeasure μ n (k n)).real
      {ω | ε ≤ |((treePhi 1 ω : ℝ) - ((n : ℝ) - 2 * (k n : ℝ))) / (k n : ℝ)|})
      atTop (𝓝 0) := by
  have := hreg.isProb
  refine (tendsto_condBGWMeasure_reducedTreeCard_div hreg h2 ε hε).congr' ?_
  filter_upwards [hreg.eventually_one_le_k] with n hk1
  rw [condBGWMeasure_real_eq, condBGWMeasure_real_eq]; congr 2; ext ω
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun hω ↦ ?_
  obtain ⟨V, hVmem, htree⟩ := mem_bgwSizeLeavesEvent_iff.mp hω
  obtain ⟨hV, hnV, _⟩ := mem_treesOfSizeLeaves_iff.mp hVmem
  have hrc : (reducedTreeCard ω : ℝ) = (n : ℝ) - (treePhi 1 ω : ℝ) := by
    rw [reducedTreeCard_eq_sub_treePhi_one hω]
    exact Nat.cast_sub
      (by rw [treePhi_eq_of_aliveSet 1 hV htree, ← hnV]; exact Finset.card_filter_le _ _)
  have hkn_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
  rw [show (reducedTreeCard ω : ℝ) / (k n : ℝ) - 2 =
      -((treePhi 1 ω : ℝ) - ((n : ℝ) - 2 * (k n : ℝ))) / (k n : ℝ) by
    rw [hrc]; field_simp [hkn_pos.ne']; ring, neg_div, abs_neg]

end MainAsymptotics

end Papers.arxiv_2607_14792
