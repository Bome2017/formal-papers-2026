module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ismaili Alaoui, "Independent Set
   Reconfiguration via Dilworth Decompositions", arXiv:2607.10629 (v2),
   https://arxiv.org/abs/2607.10629v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10629.Prelims

/-!
# Sliding Token Weights, Single-Token Reachable Sets, and Neighborhood-Domination Monotonicity

This module formalizes the first part of Section 4 ("On Sliding Token") of Ziad Ismaili Alaoui,
*Independent Set Reconfiguration via Dilworth Decompositions* (`arXiv:2607.10629v2`), in Lean
with standard Lean axioms:

1. **Exponential vertex weights, configuration weights, and canonical representatives**:
   For a Dilworth-2 decomposition $V(G) = A \sqcup B$ with $a_1 \preceq \cdots \preceq a_{|A|}$ and
   $b_1 \preceq \cdots \preceq b_{|B|}$, the vertex weight $w(a_i) = 2^{n - i + 1}$ and
   $w(b_i) = 2^{|B| - i + 1}$ (in 0-based indices, $2^{n - \mathrm{index}_A(v)}$ on $A$ and
   $2^{|B| - \mathrm{index}_B(v)}$ on $B$), the configuration weight $W(I) = \sum_{v \in I} w(v)$,
   injectivity of $W$ across all vertex subsets, and the unique maximum-weight canonical
   configuration $\mathrm{can}(I) = \mathrm{arg\,max}_{I \leftrightsquigarrow I'} W(I')$.
2. **Single-token reachable destination sets $M_I(v)$**:
   Single-token sliding steps keeping $I \setminus \{v\}$ fixed, the reachable destination set
   $M_I(v)$, preservation of independence and cardinality, reversibility
   $M_{(I \setminus \{v\}) \cup \{u\}}(u) = M_I(v)$ for $u \in M_I(v)$, and embedding into full
   Sliding Token reachability.
3. **Rightmost movable tokens and the no-overtaking linear token order**:
   Proof that only the rightmost occupied token of a neighborhood-inclusion chain is movable,
   hence at most two tokens are movable in a Dilworth-2 graph and at most $\mathcal{D}(G)$ tokens
   are movable in any finite graph $G$; proof that any token slid into a chain lands at the
   rightmost occupied position and is the unique movable token of that chain; and the canonical
   linear token order $a_1, \ldots, a_{|A|}, b_{|B|}, \ldots, b_1$ under which no token ever
   overtakes another token.
4. **Blocking and greedy transfer lemmas**:
   Proof that moving a token from $u$ to $v$ with $u \preceq v$ cannot create new destinations for
   any other token $x \ne u$ ($M_{I'}(x) \subseteq M_I(x)$), greedy dominance of leftmost transfers
   between chains ($b_1 \preceq b_2 \implies M_{I_2}(x) \subseteq M_{I_1}(x)$), and weight
   optimality of transferring to the leftmost reachable destination.

Algorithm 2 (`Canonical`), left-normalisation, half-passes, full passes, pass monotonicity, forced
exposure, forced transfers, Theorem 5, and Theorem 3 are
formalized across `Papers.arxiv_2607_10629.SlidingTokenLeftNorm`,
`Papers.arxiv_2607_10629.SlidingTokenPass`, `Papers.arxiv_2607_10629.SlidingTokenCanonical`,
`Papers.arxiv_2607_10629.SlidingTokenAlgorithm`, and
`Papers.arxiv_2607_10629.SlidingTokenExecution`.

## Source correspondence

- `st.tex:3-5` — single-token reachable set $M_I(v)$ and invariance under single-token slides
  (`\label{obs:M-invariant}`, `reachableDestST_insert_erase`).
- `st.tex:11` — vertex weights $w(v)$ (`weightRank`, `vertexWeight`), configuration weight $W(I)$
  (`configWeight`), injectivity of $W$, and canonical configuration $\mathrm{can}(I)$
  (`canonicalST`).
- `st.tex:36-44` — Lemma 4, Corollary 2,
  `ncard_isMovableST_le_two`, `ncard_isMovableST_le_dilworthNumber`, and the no-overtaking linear
  token order $a_1, \ldots, a_{|A|}, b_{|B|}, \ldots, b_1$ (`sortedTokens`).
- `st.tex:48-54` — Lemma 5 and Lemma 6.
- `st.tex:64-66` — Lemma 7.
-/

@[expose] public section

namespace Papers.arxiv_2607_10629

variable {V : Type*}

/-! ### 1. Vertex Weights, Configuration Weights, and Canonical Configurations -/

private theorem sum_two_pow_lt_two_pow {S : Finset ℕ} {m : ℕ} (hS : ∀ x ∈ S, x < m) :
    ∑ x ∈ S, 2 ^ x < 2 ^ m := by
  have hsub : S ⊆ Finset.range m := fun x hx ↦ Finset.mem_range.mpr (hS x hx)
  have hle : ∑ x ∈ S, 2 ^ x ≤ ∑ x ∈ Finset.range m, 2 ^ x :=
    Finset.sum_le_sum_of_subset hsub
  have hrange : ∀ k : ℕ, ∑ x ∈ Finset.range k, 2 ^ x < 2 ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, Nat.pow_succ]; omega
  exact lt_of_le_of_lt hle (hrange m)

private theorem finset_eq_of_sum_two_pow_eq {A B : Finset ℕ}
    (h : ∑ x ∈ A, 2 ^ x = ∑ x ∈ B, 2 ^ x) : A = B := by
  by_contra hne
  have hdiff : ((A \ B) ∪ (B \ A)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    apply hne
    ext x
    have hAB : A \ B = ∅ := (Finset.union_eq_empty.mp hemp).1
    have hBA : B \ A = ∅ := (Finset.union_eq_empty.mp hemp).2
    rw [Finset.sdiff_eq_empty_iff_subset] at hAB hBA
    exact ⟨fun hx ↦ hAB hx, fun hx ↦ hBA hx⟩
  let m := ((A \ B) ∪ (B \ A)).max' hdiff
  have hm_mem : m ∈ (A \ B) ∪ (B \ A) := Finset.max'_mem _ hdiff
  have hfilter_gt : A.filter (fun x ↦ ¬ x ≤ m) = B.filter (fun x ↦ ¬ x ≤ m) := by
    ext x
    simp only [Finset.mem_filter, and_congr_left_iff]
    intro hgt
    by_contra hiff
    have hmem_diff : x ∈ (A \ B) ∪ (B \ A) := by
      rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
      tauto
    exact hgt (Finset.le_max' _ x hmem_diff)
  have hsplitA := Finset.sum_filter_add_sum_filter_not A (fun x ↦ x ≤ m) (fun x ↦ 2 ^ x)
  have hsplitB := Finset.sum_filter_add_sum_filter_not B (fun x ↦ x ≤ m) (fun x ↦ 2 ^ x)
  have hsum_le : ∑ x ∈ A.filter (fun x ↦ x ≤ m), 2 ^ x =
      ∑ x ∈ B.filter (fun x ↦ x ≤ m), 2 ^ x := by
    rw [hfilter_gt] at hsplitA
    omega
  rcases Finset.mem_union.mp hm_mem with hmA | hmB
  · have hlt : ∀ x ∈ B.filter (fun x ↦ x ≤ m), x < m := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxB, hle⟩
      have hne_m : x ≠ m := fun hxm ↦ (Finset.mem_sdiff.mp hmA).2 (hxm ▸ hxB)
      omega
    have h1 : ∑ x ∈ B.filter (fun x ↦ x ≤ m), 2 ^ x < 2 ^ m := sum_two_pow_lt_two_pow hlt
    have hm_in : m ∈ A.filter (fun x ↦ x ≤ m) :=
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hmA).1, le_refl m⟩
    have h2 : 2 ^ m ≤ ∑ x ∈ A.filter (fun x ↦ x ≤ m), 2 ^ x :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm_in
    omega
  · have hlt : ∀ x ∈ A.filter (fun x ↦ x ≤ m), x < m := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxA, hle⟩
      have hne_m : x ≠ m := fun hxm ↦ (Finset.mem_sdiff.mp hmB).2 (hxm ▸ hxA)
      omega
    have h1 : ∑ x ∈ A.filter (fun x ↦ x ≤ m), 2 ^ x < 2 ^ m := sum_two_pow_lt_two_pow hlt
    have hm_in : m ∈ B.filter (fun x ↦ x ≤ m) :=
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hmB).1, le_refl m⟩
    have h2 : 2 ^ m ≤ ∑ x ∈ B.filter (fun x ↦ x ≤ m), 2 ^ x :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm_in
    omega

namespace Dilworth2Decomposition

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} (D : Dilworth2Decomposition G)

/-- The binary exponent rank of a vertex $v$, equal to $n - \mathrm{index}_A(v)$ for $v \in A$ and
$|B| - \mathrm{index}_B(v)$ for $v \in B$ (matching $n - i + 1$ and $|B| - i + 1$ in 1-based
indexing). -/
def weightRank (v : V) : ℕ :=
  if v ∈ D.setA then Fintype.card V - D.indexA v else D.chainB.length - D.indexB v

theorem weightRank_def (v : V) :
    D.weightRank v =
      if v ∈ D.setA then Fintype.card V - D.indexA v else D.chainB.length - D.indexB v := rfl

@[simp, grind =] theorem weightRank_of_mem_setA {v : V} (hv : v ∈ D.setA) :
    D.weightRank v = Fintype.card V - D.indexA v := by
  unfold weightRank; split_ifs; rfl

@[simp, grind =] theorem weightRank_of_mem_setB {v : V} (hv : v ∈ D.setB) :
    D.weightRank v = D.chainB.length - D.indexB v := by
  have hnot := D.not_mem_setA_of_mem_setB hv
  unfold weightRank; split_ifs; rfl

theorem weightRank_pos (v : V) : 0 < D.weightRank v := by
  rcases D.mem_setA_or_mem_setB v with hvA | hvB
  · rw [D.weightRank_of_mem_setA hvA]
    have hlt := D.indexA_lt_length hvA
    have hsum := D.card_setA_add_card_setB
    omega
  · rw [D.weightRank_of_mem_setB hvB]
    have hlt := D.indexB_lt_length hvB
    omega

theorem weightRank_le_card_univ (v : V) : D.weightRank v ≤ Fintype.card V := by
  rcases D.mem_setA_or_mem_setB v with hvA | hvB
  · rw [D.weightRank_of_mem_setA hvA]; omega
  · rw [D.weightRank_of_mem_setB hvB]
    have hsum := D.card_setA_add_card_setB
    omega

theorem weightRank_le_length_chainB {v : V} (hv : v ∈ D.setB) :
    D.weightRank v ≤ D.chainB.length := by
  rw [D.weightRank_of_mem_setB hv]; omega

theorem length_chainB_lt_weightRank {v : V} (hv : v ∈ D.setA) :
    D.chainB.length < D.weightRank v := by
  rw [D.weightRank_of_mem_setA hv]
  have hlt := D.indexA_lt_length hv
  have hsum := D.card_setA_add_card_setB
  omega

theorem weightRank_lt_of_mem_setB_of_mem_setA {b a : V} (hb : b ∈ D.setB) (ha : a ∈ D.setA) :
    D.weightRank b < D.weightRank a :=
  lt_of_le_of_lt (D.weightRank_le_length_chainB hb) (D.length_chainB_lt_weightRank ha)

theorem weightRank_lt_of_ltA {u v : V} (hu : u ∈ D.setA) (hv : v ∈ D.setA) (h : D.ltA u v) :
    D.weightRank v < D.weightRank u := by
  rw [D.weightRank_of_mem_setA hu, D.weightRank_of_mem_setA hv]
  have hlt := D.indexA_lt_length hv
  have hsum := D.card_setA_add_card_setB
  rw [ltA_iff] at h
  omega

theorem weightRank_le_of_leA {u v : V} (hu : u ∈ D.setA) (hv : v ∈ D.setA) (h : D.leA u v) :
    D.weightRank v ≤ D.weightRank u := by
  rw [D.weightRank_of_mem_setA hu, D.weightRank_of_mem_setA hv]
  rw [leA_iff] at h
  omega

theorem weightRank_lt_of_ltB {u v : V} (hu : u ∈ D.setB) (hv : v ∈ D.setB) (h : D.ltB u v) :
    D.weightRank v < D.weightRank u := by
  rw [D.weightRank_of_mem_setB hu, D.weightRank_of_mem_setB hv]
  have hlt := D.indexB_lt_length hv
  rw [ltB_iff] at h
  omega

theorem weightRank_le_of_leB {u v : V} (hu : u ∈ D.setB) (hv : v ∈ D.setB) (h : D.leB u v) :
    D.weightRank v ≤ D.weightRank u := by
  rw [D.weightRank_of_mem_setB hu, D.weightRank_of_mem_setB hv]
  rw [leB_iff] at h
  omega

/-- The exponent rank mapping `D.weightRank` is injective on `V`. -/
theorem weightRank_inj : Function.Injective D.weightRank := by
  intro u v huv
  rcases D.mem_setA_or_mem_setB u with huA | huB <;>
    rcases D.mem_setA_or_mem_setB v with hvA | hvB
  · rw [D.weightRank_of_mem_setA huA, D.weightRank_of_mem_setA hvA] at huv
    have hu_lt := D.indexA_lt_length huA
    have hv_lt := D.indexA_lt_length hvA
    have hsum := D.card_setA_add_card_setB
    exact (D.indexA_inj huA hvA).mp (by omega)
  · exfalso
    have hlt := D.weightRank_lt_of_mem_setB_of_mem_setA hvB huA
    omega
  · exfalso
    have hlt := D.weightRank_lt_of_mem_setB_of_mem_setA huB hvA
    omega
  · rw [D.weightRank_of_mem_setB huB, D.weightRank_of_mem_setB hvB] at huv
    have hu_lt := D.indexB_lt_length huB
    have hv_lt := D.indexB_lt_length hvB
    exact (D.indexB_inj huB hvB).mp (by omega)

/-- The exponential vertex weight $w(v) = 2^{\mathrm{weightRank}(v)}$, matching
$w(a_i) = 2^{n - i + 1}$ and $w(b_i) = 2^{|B| - i + 1}$. -/
def vertexWeight (v : V) : ℕ := 2 ^ D.weightRank v

theorem vertexWeight_def (v : V) : D.vertexWeight v = 2 ^ D.weightRank v := rfl

theorem vertexWeight_pos (v : V) : 0 < D.vertexWeight v :=
  Nat.two_pow_pos (D.weightRank v)

@[simp, grind =] theorem vertexWeight_lt_iff {u v : V} :
    D.vertexWeight u < D.vertexWeight v ↔ D.weightRank u < D.weightRank v :=
  Nat.pow_lt_pow_iff_right (by decide : 1 < 2)

@[simp, grind =] theorem vertexWeight_le_iff {u v : V} :
    D.vertexWeight u ≤ D.vertexWeight v ↔ D.weightRank u ≤ D.weightRank v :=
  Nat.pow_le_pow_iff_right (by decide : 1 < 2)

theorem vertexWeight_inj : Function.Injective D.vertexWeight := by
  intro u v huv
  exact D.weightRank_inj (Nat.pow_right_injective (by decide : 2 ≤ 2) huv)

theorem vertexWeight_lt_of_mem_setB_of_mem_setA {b a : V} (hb : b ∈ D.setB) (ha : a ∈ D.setA) :
    D.vertexWeight b < D.vertexWeight a :=
  D.vertexWeight_lt_iff.mpr (D.weightRank_lt_of_mem_setB_of_mem_setA hb ha)

theorem vertexWeight_lt_of_ltA {u v : V} (hu : u ∈ D.setA) (hv : v ∈ D.setA) (h : D.ltA u v) :
    D.vertexWeight v < D.vertexWeight u :=
  D.vertexWeight_lt_iff.mpr (D.weightRank_lt_of_ltA hu hv h)

theorem vertexWeight_le_of_leA {u v : V} (hu : u ∈ D.setA) (hv : v ∈ D.setA) (h : D.leA u v) :
    D.vertexWeight v ≤ D.vertexWeight u :=
  D.vertexWeight_le_iff.mpr (D.weightRank_le_of_leA hu hv h)

theorem vertexWeight_lt_of_ltB {u v : V} (hu : u ∈ D.setB) (hv : v ∈ D.setB) (h : D.ltB u v) :
    D.vertexWeight v < D.vertexWeight u :=
  D.vertexWeight_lt_iff.mpr (D.weightRank_lt_of_ltB hu hv h)

theorem vertexWeight_le_of_leB {u v : V} (hu : u ∈ D.setB) (hv : v ∈ D.setB) (h : D.leB u v) :
    D.vertexWeight v ≤ D.vertexWeight u :=
  D.vertexWeight_le_iff.mpr (D.weightRank_le_of_leB hu hv h)

/-- The total weight $W(I) = \sum_{v \in I} w(v)$ of a vertex configuration `I`. -/
def configWeight (I : Finset V) : ℕ := ∑ v ∈ I, D.vertexWeight v

theorem configWeight_def (I : Finset V) : D.configWeight I = ∑ v ∈ I, D.vertexWeight v := rfl

@[simp] theorem configWeight_empty : D.configWeight ∅ = 0 := Finset.sum_empty

@[simp] theorem configWeight_singleton (v : V) : D.configWeight {v} = D.vertexWeight v :=
  Finset.sum_singleton D.vertexWeight v

theorem configWeight_insert_erase {I : Finset V} {u v : V} (hu : u ∈ I) (hv : v ∉ I.erase u) :
    D.configWeight (insert v (I.erase u)) + D.vertexWeight u =
      D.configWeight I + D.vertexWeight v := by
  unfold configWeight
  rw [Finset.sum_insert hv, ← Finset.add_sum_erase I D.vertexWeight hu]
  omega

/-- Distinct configurations receive distinct total weights $W(I)$. -/
theorem configWeight_inj : Function.Injective D.configWeight := by
  intro I J hIJ
  have hI : ∑ r ∈ I.image D.weightRank, 2 ^ r = D.configWeight I := by
    rw [Finset.sum_image (fun x _ y _ hxy ↦ D.weightRank_inj hxy)]; rfl
  have hJ : ∑ r ∈ J.image D.weightRank, 2 ^ r = D.configWeight J := by
    rw [Finset.sum_image (fun x _ y _ hxy ↦ D.weightRank_inj hxy)]; rfl
  have himg : I.image D.weightRank = J.image D.weightRank :=
    finset_eq_of_sum_two_pow_eq (hI.trans (hIJ.trans hJ.symm))
  exact Finset.image_injective D.weightRank_inj himg

/-- The canonical configuration $\mathrm{can}(I) = \mathrm{arg\,max}_{I \leftrightsquigarrow I'}
W(I')$, defined as the unique maximum-weight configuration in the Sliding Token reconfiguration
component of `I` (or `I` itself if `I` is not independent). -/
noncomputable def canonicalST (I : Finset V) : Finset V :=
  have := Classical.dec (G.IsIndepSet (I : Set V))
  if hI : G.IsIndepSet (I : Set V) then
    Classical.choose
      ((slidingTokenComponentFinset G I).exists_max_image D.configWeight
        (slidingTokenComponentFinset_nonempty hI))
  else I

theorem slidingTokenReachable_canonicalST {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    SlidingTokenReachable G I (D.canonicalST I) := by
  classical
  have hspec := Classical.choose_spec
    ((slidingTokenComponentFinset G I).exists_max_image D.configWeight
      (slidingTokenComponentFinset_nonempty hI))
  have hdef : D.canonicalST I = Classical.choose
      ((slidingTokenComponentFinset G I).exists_max_image D.configWeight
        (slidingTokenComponentFinset_nonempty hI)) := by
    unfold canonicalST; split_ifs; rfl
  rw [hdef]
  exact mem_slidingTokenComponentFinset.mp hspec.1

theorem isIndepSet_canonicalST {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    G.IsIndepSet ((D.canonicalST I : Finset V) : Set V) :=
  (D.slidingTokenReachable_canonicalST hI).isIndepSet_right

@[simp] theorem card_canonicalST (I : Finset V) : (D.canonicalST I).card = I.card := by
  classical
  by_cases hI : G.IsIndepSet (I : Set V)
  · exact (D.slidingTokenReachable_canonicalST hI).card_eq.symm
  · have hdef : D.canonicalST I = I := by unfold canonicalST; split_ifs; rfl
    rw [hdef]

theorem configWeight_le_configWeight_canonicalST {I J : Finset V}
    (hIJ : SlidingTokenReachable G I J) :
    D.configWeight J ≤ D.configWeight (D.canonicalST I) := by
  classical
  have hI := hIJ.isIndepSet_left
  have hspec := Classical.choose_spec
    ((slidingTokenComponentFinset G I).exists_max_image D.configWeight
      (slidingTokenComponentFinset_nonempty hI))
  have hdef : D.canonicalST I = Classical.choose
      ((slidingTokenComponentFinset G I).exists_max_image D.configWeight
        (slidingTokenComponentFinset_nonempty hI)) := by
    unfold canonicalST; split_ifs; rfl
  rw [hdef]
  exact hspec.2 J (mem_slidingTokenComponentFinset.mpr hIJ)

theorem self_configWeight_le_configWeight_canonicalST (I : Finset V) :
    D.configWeight I ≤ D.configWeight (D.canonicalST I) := by
  classical
  by_cases hI : G.IsIndepSet (I : Set V)
  · exact D.configWeight_le_configWeight_canonicalST (SlidingTokenReachable.refl hI)
  · have hdef : D.canonicalST I = I := by unfold canonicalST; split_ifs; rfl
    rw [hdef]

/-- Any configuration $J \leftrightsquigarrow I$ that maximizes $W$ over the reconfiguration
component of $I$ is equal to $\mathrm{can}(I)$. -/
theorem eq_canonicalST_of_reachable_of_max {I J : Finset V}
    (hIJ : SlidingTokenReachable G I J)
    (hmax : ∀ K, SlidingTokenReachable G I K → D.configWeight K ≤ D.configWeight J) :
    J = D.canonicalST I := by
  have h1 := D.configWeight_le_configWeight_canonicalST hIJ
  have h2 := hmax (D.canonicalST I) (D.slidingTokenReachable_canonicalST hIJ.isIndepSet_left)
  exact D.configWeight_inj (le_antisymm h1 h2)

theorem canonicalST_eq_of_slidingTokenReachable {I J : Finset V}
    (hIJ : SlidingTokenReachable G I J) : D.canonicalST I = D.canonicalST J := by
  symm
  refine D.eq_canonicalST_of_reachable_of_max
    (hIJ.trans (D.slidingTokenReachable_canonicalST hIJ.isIndepSet_right)) ?_
  intro K hIK
  exact D.configWeight_le_configWeight_canonicalST (hIJ.symm.trans hIK)

/-- Two independent sets $I$ and $J$ are reachable from one another under Sliding Token if and only
if their canonical configurations coincide: $I \leftrightsquigarrow J \iff \mathrm{can}(I) =
\mathrm{can}(J)$. -/
theorem slidingTokenReachable_iff_canonicalST_eq {I J : Finset V}
    (hI : G.IsIndepSet (I : Set V)) (hJ : G.IsIndepSet (J : Set V)) :
    SlidingTokenReachable G I J ↔ D.canonicalST I = D.canonicalST J := by
  refine ⟨D.canonicalST_eq_of_slidingTokenReachable, fun heq ↦ ?_⟩
  have h1 := D.slidingTokenReachable_canonicalST hI
  have h2 := D.slidingTokenReachable_canonicalST hJ
  rw [heq] at h1
  exact h1.trans h2.symm

@[simp] theorem canonicalST_idem (I : Finset V) :
    D.canonicalST (D.canonicalST I) = D.canonicalST I := by
  classical
  by_cases hI : G.IsIndepSet (I : Set V)
  · exact (D.canonicalST_eq_of_slidingTokenReachable (D.slidingTokenReachable_canonicalST hI)).symm
  · have hdef : D.canonicalST I = I := by unfold canonicalST; split_ifs; rfl
    rw [hdef, hdef]

end Dilworth2Decomposition

/-! ### 2. Single-Token Slide Steps and Reachable Destination Set $M_I(v)$ -/

/-- A single-token slide step for the token originally at `v ∈ I`, moving along an edge `xy ∈ E(G)`
while keeping all other tokens `I.erase v` fixed and preserving independence at both `x` and `y`. -/
def SingleTokenSlideStep [DecidableEq V] (G : SimpleGraph V) (I : Finset V) (v : V) (x y : V) :
    Prop :=
  G.Adj x y ∧
    G.IsIndepSet ((insert x (I.erase v) : Finset V) : Set V) ∧
    G.IsIndepSet ((insert y (I.erase v) : Finset V) : Set V)

theorem singleTokenSlideStep_def [DecidableEq V] (G : SimpleGraph V) (I : Finset V) (v x y : V) :
    SingleTokenSlideStep G I v x y =
      (G.Adj x y ∧
        G.IsIndepSet ((insert x (I.erase v) : Finset V) : Set V) ∧
        G.IsIndepSet ((insert y (I.erase v) : Finset V) : Set V)) := rfl

@[simp, grind =] theorem singleTokenSlideStep_iff [DecidableEq V] {G : SimpleGraph V}
    {I : Finset V} {v x y : V} :
    SingleTokenSlideStep G I v x y ↔
      G.Adj x y ∧
        G.IsIndepSet ((insert x (I.erase v) : Finset V) : Set V) ∧
        G.IsIndepSet ((insert y (I.erase v) : Finset V) : Set V) := Iff.rfl

@[symm] theorem SingleTokenSlideStep.symm [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    {v x y : V} (h : SingleTokenSlideStep G I v x y) : SingleTokenSlideStep G I v y x :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

theorem SingleTokenSlideStep.notMem_erase_left [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    {v x y : V} (h : SingleTokenSlideStep G I v x y) : x ∉ I.erase v := by
  intro hx
  have hx' : x ∈ (insert y (I.erase v) : Finset V) := Finset.mem_insert_of_mem hx
  have hy' : y ∈ (insert y (I.erase v) : Finset V) := Finset.mem_insert_self y _
  exact h.2.2 hx' hy' (G.ne_of_adj h.1) h.1

theorem SingleTokenSlideStep.notMem_erase_right [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    {v x y : V} (h : SingleTokenSlideStep G I v x y) : y ∉ I.erase v :=
  h.symm.notMem_erase_left

theorem SingleTokenSlideStep.slidingTokenStep [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    {v x y : V} (h : SingleTokenSlideStep G I v x y) :
    SlidingTokenStep G (insert x (I.erase v)) (insert y (I.erase v)) := by
  have hx : x ∉ I.erase v := h.notMem_erase_left
  have hy : y ∉ I.erase v := h.notMem_erase_right
  have hyx : y ≠ x := (G.ne_of_adj h.1).symm
  refine ⟨h.2.1, h.2.2, x, Finset.mem_insert_self x _, y, ?_, h.1, ?_⟩
  · simp [hy, hyx]
  · rw [Finset.erase_insert hx]

theorem reflTransGen_singleTokenSlideStep_symm [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    {v x y : V} (h : Relation.ReflTransGen (SingleTokenSlideStep G I v) x y) :
    Relation.ReflTransGen (SingleTokenSlideStep G I v) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single hstep.symm).trans ih

/-- Predicate $u \in M_I(v)$ asserting that `I` is an independent set, `v ∈ I`, and the token at
`v` can be slid to `u` along a path of `SingleTokenSlideStep` moves without moving any other token
in `I.erase v`. -/
def MemReachableDestST [DecidableEq V] (G : SimpleGraph V) (I : Finset V) (v u : V) : Prop :=
  G.IsIndepSet (I : Set V) ∧ v ∈ I ∧ Relation.ReflTransGen (SingleTokenSlideStep G I v) v u

theorem memReachableDestST_def [DecidableEq V] (G : SimpleGraph V) (I : Finset V) (v u : V) :
    MemReachableDestST G I v u =
      (G.IsIndepSet (I : Set V) ∧ v ∈ I ∧
        Relation.ReflTransGen (SingleTokenSlideStep G I v) v u) := rfl

@[simp, grind =] theorem memReachableDestST_iff [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    {v u : V} :
    MemReachableDestST G I v u ↔
      G.IsIndepSet (I : Set V) ∧ v ∈ I ∧
        Relation.ReflTransGen (SingleTokenSlideStep G I v) v u := Iff.rfl

/-- The finite set $M_I(v)$ of vertices to which the token at `v ∈ I` can be slid without moving any
other token. -/
noncomputable def reachableDestST [Fintype V] [DecidableEq V] (G : SimpleGraph V) (I : Finset V)
    (v : V) : Finset V :=
  have := Classical.decPred (MemReachableDestST G I v)
  Finset.univ.filter (MemReachableDestST G I v)

@[simp, grind =] theorem mem_reachableDestST [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {I : Finset V} {v u : V} :
    u ∈ reachableDestST G I v ↔ MemReachableDestST G I v u := by
  simp [reachableDestST]

theorem self_mem_reachableDestST [Fintype V] [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    {v : V} (hI : G.IsIndepSet (I : Set V)) (hv : v ∈ I) :
    v ∈ reachableDestST G I v :=
  mem_reachableDestST.mpr ⟨hI, hv, .refl⟩

theorem isIndepSet_of_mem_reachableDestST [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {I : Finset V} {v u : V} (hu : u ∈ reachableDestST G I v) :
    G.IsIndepSet (I : Set V) := (mem_reachableDestST.mp hu).1

theorem mem_of_mem_reachableDestST [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {I : Finset V} {v u : V} (hu : u ∈ reachableDestST G I v) :
    v ∈ I := (mem_reachableDestST.mp hu).2.1

theorem isIndepSet_insert_erase_of_mem_reachableDestST [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I : Finset V} {v u : V} (hu : u ∈ reachableDestST G I v) :
    G.IsIndepSet ((insert u (I.erase v) : Finset V) : Set V) := by
  rcases mem_reachableDestST.mp hu with ⟨hI, hv, hrel⟩
  cases hrel with
  | refl => rw [Finset.insert_erase hv]; exact hI
  | tail _ hstep => exact hstep.2.2

theorem notMem_erase_of_mem_reachableDestST [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {I : Finset V} {v u : V} (hu : u ∈ reachableDestST G I v) :
    u ∉ I.erase v := by
  rcases mem_reachableDestST.mp hu with ⟨_, _, hrel⟩
  cases hrel with
  | refl => exact Finset.notMem_erase v I
  | tail _ hstep => exact hstep.notMem_erase_right

theorem mem_iff_eq_of_mem_reachableDestST [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {I : Finset V} {v u : V} (hu : u ∈ reachableDestST G I v) :
    u ∈ I ↔ u = v := by
  have hnot := notMem_erase_of_mem_reachableDestST hu
  have hv := mem_of_mem_reachableDestST hu
  refine ⟨fun huI ↦ ?_, fun h ↦ h ▸ hv⟩
  by_contra hne
  exact hnot (Finset.mem_erase.mpr ⟨hne, huI⟩)

theorem card_insert_erase_of_mem_reachableDestST [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I : Finset V} {v u : V} (hu : u ∈ reachableDestST G I v) :
    (insert u (I.erase v)).card = I.card := by
  rw [Finset.card_insert_of_notMem (notMem_erase_of_mem_reachableDestST hu),
    Finset.card_erase_add_one (mem_of_mem_reachableDestST hu)]

theorem slidingTokenReachable_of_mem_reachableDestST [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I : Finset V} {v u : V} (hu : u ∈ reachableDestST G I v) :
    SlidingTokenReachable G I (insert u (I.erase v)) := by
  rcases mem_reachableDestST.mp hu with ⟨hI, hv, hrel⟩
  refine ⟨hI, ?_⟩
  have hgen : ∀ x y : V, Relation.ReflTransGen (SingleTokenSlideStep G I v) x y →
      Relation.ReflTransGen (SlidingTokenStep G)
        (insert x (I.erase v)) (insert y (I.erase v)) := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail hstep.slidingTokenStep
  have h0 : insert v (I.erase v) = I := Finset.insert_erase hv
  simpa [h0] using hgen v u hrel

/-- Reversibility and invariance of $M$: after sliding the token at `v ∈ I` to `u ∈ M_I(v)`, the
reachable set of `u` in `insert u (I.erase v)` is identical to `M_I(v)`. -/
theorem reachableDestST_insert_erase [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {I : Finset V} {v u : V} (hu : u ∈ reachableDestST G I v) :
    reachableDestST G (insert u (I.erase v)) u = reachableDestST G I v := by
  have hI' := isIndepSet_insert_erase_of_mem_reachableDestST hu
  have hu_not := notMem_erase_of_mem_reachableDestST hu
  rcases mem_reachableDestST.mp hu with ⟨hI, hv, hrel_vu⟩
  have herase : (insert u (I.erase v)).erase u = I.erase v := Finset.erase_insert hu_not
  have hstep_eq : SingleTokenSlideStep G (insert u (I.erase v)) u = SingleTokenSlideStep G I v := by
    ext x y; simp [SingleTokenSlideStep, herase]
  ext w
  simp only [mem_reachableDestST, MemReachableDestST, hstep_eq]
  refine ⟨fun ⟨_, _, hrel_uw⟩ ↦ ⟨hI, hv, hrel_vu.trans hrel_uw⟩,
    fun ⟨_, _, hrel_vw⟩ ↦ ⟨hI', Finset.mem_insert_self u _,
      (reflTransGen_singleTokenSlideStep_symm hrel_vu).trans hrel_vw⟩⟩

theorem symm_mem_reachableDestST [Fintype V] [DecidableEq V] {G : SimpleGraph V} {I : Finset V}
    {v u : V} (hu : u ∈ reachableDestST G I v) :
    v ∈ reachableDestST G (insert u (I.erase v)) u := by
  rw [reachableDestST_insert_erase hu]
  exact self_mem_reachableDestST (isIndepSet_of_mem_reachableDestST hu)
    (mem_of_mem_reachableDestST hu)

/-- A token at `v ∈ I` is movable under Sliding Token if and only if $M_I(v)$ contains a vertex
$u \ne v$. -/
theorem isMovableST_iff_exists_mem_reachableDestST_ne [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I : Finset V} {v : V} :
    IsMovableST G I v ↔ ∃ u ∈ reachableDestST G I v, u ≠ v := by
  rw [isMovableST_iff]
  constructor
  · rintro ⟨hI, hv, u, huI, hadj, hInd'⟩
    have huv : u ≠ v := fun h ↦ huI (h ▸ hv)
    have hstep : SingleTokenSlideStep G I v v u := by
      refine ⟨hadj, ?_, hInd'⟩
      rw [Finset.insert_erase hv]; exact hI
    exact ⟨u, mem_reachableDestST.mpr ⟨hI, hv, Relation.ReflTransGen.single hstep⟩, huv⟩
  · rintro ⟨u, hu, huv⟩
    rcases mem_reachableDestST.mp hu with ⟨hI, hv, hrel⟩
    refine ⟨hI, hv, ?_⟩
    have hfirst : ∀ a b : V, Relation.ReflTransGen (SingleTokenSlideStep G I v) a b →
        a ≠ b → ∃ c : V, SingleTokenSlideStep G I v a c := by
      intro a b hab
      induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => intro hne; exact (hne rfl).elim
      | @head x y hstep _ _ => intro _; exact ⟨y, hstep⟩
    rcases hfirst v u hrel huv.symm with ⟨b, hstep⟩
    have hb_erase : b ∉ I.erase v := hstep.notMem_erase_right
    have hvb : b ≠ v := (G.ne_of_adj hstep.1).symm
    have hbI : b ∉ I := fun hb ↦ hb_erase (Finset.mem_erase.mpr ⟨hvb, hb⟩)
    exact ⟨b, hbI, hstep.1, hstep.2.2⟩

theorem isMovableST_of_mem_reachableDestST_ne [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {I : Finset V} {v u : V} (hu : u ∈ reachableDestST G I v) (huv : u ≠ v) :
    IsMovableST G I v :=
  isMovableST_iff_exists_mem_reachableDestST_ne.mpr ⟨u, hu, huv⟩

theorem isMovableST_insert_erase_of_mem_reachableDestST_ne [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I : Finset V} {v u : V} (hu : u ∈ reachableDestST G I v) (huv : u ≠ v) :
    IsMovableST G (insert u (I.erase v)) u :=
  isMovableST_of_mem_reachableDestST_ne (symm_mem_reachableDestST hu) huv.symm

/-! ### 3. Rightmost Tokens, Movable Token Bounds, and the No-Overtaking Linear Token Order -/

/-- A vertex `u` is the rightmost token of configuration `I` in a chain list `L` if `u ∈ I ∩ L` and
every token `w ∈ I ∩ L` appears at or to the left of `u` in `L`. -/
def IsRightmostInChain [DecidableEq V] (L : List V) (I : Finset V) (u : V) : Prop :=
  u ∈ I ∩ L.toFinset ∧ ∀ w ∈ I ∩ L.toFinset, L.idxOf w ≤ L.idxOf u

theorem isRightmostInChain_def [DecidableEq V] (L : List V) (I : Finset V) (u : V) :
    IsRightmostInChain L I u =
      (u ∈ I ∩ L.toFinset ∧ ∀ w ∈ I ∩ L.toFinset, L.idxOf w ≤ L.idxOf u) := rfl

@[simp, grind =] theorem isRightmostInChain_iff [DecidableEq V] {L : List V} {I : Finset V}
    {u : V} :
    IsRightmostInChain L I u ↔
      u ∈ I ∩ L.toFinset ∧ ∀ w ∈ I ∩ L.toFinset, L.idxOf w ≤ L.idxOf u := Iff.rfl

theorem IsRightmostInChain.unique [DecidableEq V] {L : List V} {I : Finset V} {u₁ u₂ : V}
    (h₁ : IsRightmostInChain L I u₁) (h₂ : IsRightmostInChain L I u₂) : u₁ = u₂ := by
  have hle₁ : L.idxOf u₁ ≤ L.idxOf u₂ := h₂.2 u₁ h₁.1
  have hle₂ : L.idxOf u₂ ≤ L.idxOf u₁ := h₁.2 u₂ h₂.1
  have hidx : L.idxOf u₁ = L.idxOf u₂ := le_antisymm hle₁ hle₂
  have hlt₁ : L.idxOf u₁ < L.length :=
    List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (Finset.mem_inter.mp h₁.1).2)
  have hlt₂ : L.idxOf u₂ < L.length :=
    List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (Finset.mem_inter.mp h₂.1).2)
  rw [← List.getElem_idxOf hlt₁, ← List.getElem_idxOf hlt₂]
  simp [hidx]

/-- In any independent set, only the rightmost token of a neighborhood-inclusion chain can be
slid. -/
theorem isRightmostInChain_of_isMovableST [DecidableEq V] {G : SimpleGraph V} {L : List V}
    (hL : IsNeighborhoodChain G L) {I : Finset V} {u : V}
    (huL : u ∈ L.toFinset) (hmov : IsMovableST G I u) :
    IsRightmostInChain L I u := by
  rcases isMovableST_iff.mp hmov with ⟨_, huI, x, hxI, hadj_ux, hInd'⟩
  refine ⟨Finset.mem_inter.mpr ⟨huI, huL⟩, fun w hw ↦ ?_⟩
  rcases Finset.mem_inter.mp hw with ⟨hwI, hwL⟩
  by_contra hnot
  have hlt : L.idxOf u < L.idxOf w := Nat.lt_of_not_le hnot
  have hwu : w ≠ u := fun h ↦ Nat.ne_of_lt hlt (h ▸ rfl)
  have hu_lt : L.idxOf u < L.length := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp huL)
  have hw_lt : L.idxOf w < L.length := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hwL)
  have hdom : Dominates G u w := by
    have h := hL.vicinalLe_of_le (i := ⟨L.idxOf u, hu_lt⟩) (j := ⟨L.idxOf w, hw_lt⟩) (le_of_lt hlt)
    simp only [Fin.getElem_fin] at h
    rwa [List.getElem_idxOf hu_lt, List.getElem_idxOf hw_lt] at h
  have hxw : x ≠ w := fun h ↦ hxI (h ▸ hwI)
  have hadj_wx : G.Adj w x := ((dominates_iff.mp hdom) x hadj_ux).resolve_left hxw
  have hw_mem : w ∈ (insert x (I.erase u) : Finset V) :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwu, hwI⟩)
  have hx_mem : x ∈ (insert x (I.erase u) : Finset V) := Finset.mem_insert_self x _
  exact hInd' hw_mem hx_mem hxw.symm hadj_wx

theorem isRightmostInChain_of_mem_reachableDestST_ne [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L : List V} (hL : IsNeighborhoodChain G L) {I : Finset V} {u x : V}
    (huL : u ∈ L.toFinset) (hx : x ∈ reachableDestST G I u) (hxu : x ≠ u) :
    IsRightmostInChain L I u :=
  isRightmostInChain_of_isMovableST hL huL (isMovableST_of_mem_reachableDestST_ne hx hxu)

/-- If a configuration $I' = (I \setminus \{u\}) \cup \{v\}$ is obtained from $I$ by sliding a token
from $u \in I$ to $v \in M_I(u)$ with $v \ne u$ and $v$ lies in a neighborhood-inclusion chain $L$,
then $v$ is the rightmost token of $L$ in $I'$. -/
theorem isRightmostInChain_insert_erase_of_mem_reachableDestST_ne [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L : List V} (hL : IsNeighborhoodChain G L) {I : Finset V} {u v : V}
    (hvL : v ∈ L.toFinset) (hv : v ∈ reachableDestST G I u) (hvu : v ≠ u) :
    IsRightmostInChain L (insert v (I.erase u)) v :=
  isRightmostInChain_of_isMovableST hL hvL
    (isMovableST_insert_erase_of_mem_reachableDestST_ne hv hvu)

/-- After sliding a token from $u \in I$ to $v \in M_I(u)$ ($v \ne u$) into a neighborhood-inclusion
chain $L$, $v$ is the unique movable token of $L$ in $I' = (I \setminus \{u\}) \cup \{v\}$. -/
theorem eq_of_isMovableST_insert_erase_of_mem_reachableDestST_ne [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L : List V} (hL : IsNeighborhoodChain G L) {I : Finset V} {u v w : V}
    (hvL : v ∈ L.toFinset) (hv : v ∈ reachableDestST G I u) (hvu : v ≠ u)
    (hwL : w ∈ L.toFinset) (hmov : IsMovableST G (insert v (I.erase u)) w) :
    w = v :=
  (isRightmostInChain_of_isMovableST hL hwL hmov).unique
    (isRightmostInChain_insert_erase_of_mem_reachableDestST_ne hL hvL hv hvu)

/-- In any configuration `I` of any finite graph `G`, the number of movable tokens under Sliding
Token is at most the Dilworth number $\mathcal{D}(G)$. -/
theorem ncard_isMovableST_le_dilworthNumber [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (I : Finset V) :
    {v ∈ (I : Set V) | IsMovableST G I v}.ncard ≤ dilworthNumber G := by
  classical
  cases nonempty_fintype V
  rcases (isDilworthKGraph_iff.mp (isDilworthKGraph_dilworthNumber G)) with
    ⟨chains, hlen, hchains, _, hcov⟩
  let S : Set V := {v ∈ (I : Set V) | IsMovableST G I v}
  have hex : ∀ x : S, ∃ i : Fin chains.length, x.1 ∈ (chains.get i).toFinset := by
    intro x
    rcases hcov x.1 with ⟨L, hL, hxL⟩
    rcases List.mem_iff_get.mp hL with ⟨i, rfl⟩
    exact ⟨i, List.mem_toFinset.mpr hxL⟩
  let f : S → Fin chains.length := fun x ↦ Classical.choose (hex x)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    ext
    have hx_mem : x.1 ∈ (chains.get (f x)).toFinset := Classical.choose_spec (hex x)
    have hy_mem : y.1 ∈ (chains.get (f x)).toFinset := by
      have hspec : y.1 ∈ (chains.get (f y)).toFinset := Classical.choose_spec (hex y)
      rwa [← hxy] at hspec
    have hL : IsNeighborhoodChain G (chains.get (f x)) :=
      hchains (chains.get (f x)) (List.get_mem chains (f x))
    have hrx := isRightmostInChain_of_isMovableST hL hx_mem x.2.2
    have hry := isRightmostInChain_of_isMovableST hL hy_mem y.2.2
    exact hrx.unique hry
  have hcard : Fintype.card S ≤ chains.length := by
    simpa using Fintype.card_le_of_injective f hf_inj
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  exact hcard.trans hlen

private theorem list_eq_of_pairwise {α : Type*} {R : α → α → Prop}
    (hirr : ∀ x, ¬ R x x) (hasym : ∀ x y, R x y → ¬ R y x)
    {L₁ L₂ : List α} (h₁ : L₁.Pairwise R) (h₂ : L₂.Pairwise R)
    (hmem : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b M₂ => exfalso; exact List.not_mem_nil ((hmem b).mpr List.mem_cons_self)
  | cons a M₁ ih =>
    cases L₂ with
    | nil => exfalso; exact List.not_mem_nil ((hmem a).mp List.mem_cons_self)
    | cons b M₂ =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        by_contra hne
        have haM₂ : a ∈ M₂ :=
          (List.mem_cons.mp ((hmem a).mp List.mem_cons_self)).resolve_left hne
        have hbM₁ : b ∈ M₁ :=
          (List.mem_cons.mp ((hmem b).mpr List.mem_cons_self)).resolve_left (Ne.symm hne)
        exact hasym a b (h₁.1 b hbM₁) (h₂.1 a haM₂)
      subst hab
      congr 1
      refine ih h₁.2 h₂.2 (fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩)
      · have hxa : x ≠ a := fun h ↦ hirr a (h ▸ h₁.1 x hx)
        exact (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left hxa
      · have hxa : x ≠ a := fun h ↦ hirr a (h ▸ h₂.1 x hx)
        exact (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left hxa

namespace Dilworth2Decomposition

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} (D : Dilworth2Decomposition G)

/-- A vertex `u` is the rightmost token of chain $A$ in configuration `I` ($r_A(I)$). -/
def IsRightmostA (I : Finset V) (u : V) : Prop := IsRightmostInChain D.chainA I u

/-- A vertex `u` is the rightmost token of chain $B$ in configuration `I` ($r_B(I)$). -/
def IsRightmostB (I : Finset V) (u : V) : Prop := IsRightmostInChain D.chainB I u

@[simp, grind =] theorem isRightmostA_iff {I : Finset V} {u : V} :
    D.IsRightmostA I u ↔ u ∈ D.tokensA I ∧ ∀ w ∈ D.tokensA I, D.leA w u := Iff.rfl

@[simp, grind =] theorem isRightmostB_iff {I : Finset V} {u : V} :
    D.IsRightmostB I u ↔ u ∈ D.tokensB I ∧ ∀ w ∈ D.tokensB I, D.leB w u := Iff.rfl

theorem isRightmostA_unique {I : Finset V} {u₁ u₂ : V}
    (h₁ : D.IsRightmostA I u₁) (h₂ : D.IsRightmostA I u₂) : u₁ = u₂ :=
  IsRightmostInChain.unique h₁ h₂

theorem isRightmostB_unique {I : Finset V} {u₁ u₂ : V}
    (h₁ : D.IsRightmostB I u₁) (h₂ : D.IsRightmostB I u₂) : u₁ = u₂ :=
  IsRightmostInChain.unique h₁ h₂

theorem isRightmostA_of_isMovableST {I : Finset V} {u : V}
    (huA : u ∈ D.setA) (hmov : IsMovableST G I u) : D.IsRightmostA I u :=
  isRightmostInChain_of_isMovableST D.isNeighborhoodChain_chainA huA hmov

theorem isRightmostB_of_isMovableST {I : Finset V} {u : V}
    (huB : u ∈ D.setB) (hmov : IsMovableST G I u) : D.IsRightmostB I u :=
  isRightmostInChain_of_isMovableST D.isNeighborhoodChain_chainB huB hmov

theorem isRightmostA_of_mem_reachableDestST_ne {I : Finset V} {u x : V}
    (huA : u ∈ D.setA) (hx : x ∈ reachableDestST G I u) (hxu : x ≠ u) :
    D.IsRightmostA I u :=
  isRightmostInChain_of_mem_reachableDestST_ne D.isNeighborhoodChain_chainA huA hx hxu

theorem isRightmostB_of_mem_reachableDestST_ne {I : Finset V} {u x : V}
    (huB : u ∈ D.setB) (hx : x ∈ reachableDestST G I u) (hxu : x ≠ u) :
    D.IsRightmostB I u :=
  isRightmostInChain_of_mem_reachableDestST_ne D.isNeighborhoodChain_chainB huB hx hxu

theorem isRightmostA_insert_erase_of_mem_reachableDestST_ne {I : Finset V} {u v : V}
    (hvA : v ∈ D.setA) (hv : v ∈ reachableDestST G I u) (hvu : v ≠ u) :
    D.IsRightmostA (insert v (I.erase u)) v :=
  isRightmostInChain_insert_erase_of_mem_reachableDestST_ne
    D.isNeighborhoodChain_chainA hvA hv hvu

theorem isRightmostB_insert_erase_of_mem_reachableDestST_ne {I : Finset V} {u v : V}
    (hvB : v ∈ D.setB) (hv : v ∈ reachableDestST G I u) (hvu : v ≠ u) :
    D.IsRightmostB (insert v (I.erase u)) v :=
  isRightmostInChain_insert_erase_of_mem_reachableDestST_ne
    D.isNeighborhoodChain_chainB hvB hv hvu

/-- **Corollary 2 (`cor:atmosttwo`, chain $A$)**: If $I' = (I \setminus \{u\}) \cup \{v\}$ is
obtained from $I$ by a single Sliding Token step moving a token from $u$ to $v \in A$, then $v$ is
the rightmost token of $A$ in $I'$ and is the unique movable token of $A$ in $I'$. -/
theorem isRightmostA_of_slidingTokenStep_to_setA {I : Finset V} {u v : V}
    (hstep : SlidingTokenStep G I (insert v (I.erase u))) (hu : u ∈ I) (hv : v ∉ I)
    (hvA : v ∈ D.setA) :
    D.IsRightmostA (insert v (I.erase u)) v ∧
      ∀ w ∈ D.setA, IsMovableST G (insert v (I.erase u)) w → w = v := by
  have hvu : v ≠ u := fun h ↦ hv (h ▸ hu)
  have hv_mem : v ∈ reachableDestST G I u := by
    rcases hstep with ⟨hI, hI', a, haI, b, hbI, hadj, heq⟩
    have ha_eq : a = u := by
      by_contra hne
      have hu_in : u ∈ insert b (I.erase a) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, hu⟩)
      rw [← heq] at hu_in
      rcases Finset.mem_insert.mp hu_in with huv | hu_er
      · exact hvu huv.symm
      · exact (Finset.mem_erase.mp hu_er).1 rfl
    subst a
    have hb_eq : b = v := by
      have hb_in : b ∈ insert v (I.erase u) := heq ▸ Finset.mem_insert_self b _
      rcases Finset.mem_insert.mp hb_in with hbv | hb_er
      · exact hbv
      · exact (hbI (Finset.mem_of_mem_erase hb_er)).elim
    subst b
    refine mem_reachableDestST.mpr
      ⟨hI, hu, Relation.ReflTransGen.single ⟨hadj, ?_, hI'⟩⟩
    rwa [Finset.insert_erase hu]
  exact ⟨D.isRightmostA_insert_erase_of_mem_reachableDestST_ne hvA hv_mem hvu,
    fun w hwA hmov ↦ eq_of_isMovableST_insert_erase_of_mem_reachableDestST_ne
      D.isNeighborhoodChain_chainA hvA hv_mem hvu hwA hmov⟩

/-- **Corollary 2 (`cor:atmosttwo`, chain $B$)**: If $I' = (I \setminus \{u\}) \cup \{v\}$ is
obtained from $I$ by a single Sliding Token step moving a token from $u$ to $v \in B$, then $v$ is
the rightmost token of $B$ in $I'$ and is the unique movable token of $B$ in $I'$. -/
theorem isRightmostB_of_slidingTokenStep_to_setB {I : Finset V} {u v : V}
    (hstep : SlidingTokenStep G I (insert v (I.erase u))) (hu : u ∈ I) (hv : v ∉ I)
    (hvB : v ∈ D.setB) :
    D.IsRightmostB (insert v (I.erase u)) v ∧
      ∀ w ∈ D.setB, IsMovableST G (insert v (I.erase u)) w → w = v := by
  have hvu : v ≠ u := fun h ↦ hv (h ▸ hu)
  have hv_mem : v ∈ reachableDestST G I u := by
    rcases hstep with ⟨hI, hI', a, haI, b, hbI, hadj, heq⟩
    have ha_eq : a = u := by
      by_contra hne
      have hu_in : u ∈ insert b (I.erase a) :=
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, hu⟩)
      rw [← heq] at hu_in
      rcases Finset.mem_insert.mp hu_in with huv | hu_er
      · exact hvu huv.symm
      · exact (Finset.mem_erase.mp hu_er).1 rfl
    subst a
    have hb_eq : b = v := by
      have hb_in : b ∈ insert v (I.erase u) := heq ▸ Finset.mem_insert_self b _
      rcases Finset.mem_insert.mp hb_in with hbv | hb_er
      · exact hbv
      · exact (hbI (Finset.mem_of_mem_erase hb_er)).elim
    subst b
    refine mem_reachableDestST.mpr
      ⟨hI, hu, Relation.ReflTransGen.single ⟨hadj, ?_, hI'⟩⟩
    rwa [Finset.insert_erase hu]
  exact ⟨D.isRightmostB_insert_erase_of_mem_reachableDestST_ne hvB hv_mem hvu,
    fun w hwB hmov ↦ eq_of_isMovableST_insert_erase_of_mem_reachableDestST_ne
      D.isNeighborhoodChain_chainB hvB hv_mem hvu hwB hmov⟩

/-- In any Dilworth-2 decomposition, at most two tokens are movable in any configuration `I`. -/
theorem ncard_isMovableST_le_two (D : Dilworth2Decomposition G) (I : Finset V) :
    {v ∈ (I : Set V) | IsMovableST G I v}.ncard ≤ 2 := by
  have hle : dilworthNumber G ≤ 2 :=
    dilworthNumber_le_iff.mpr (nonempty_dilworth2Decomposition_iff.mp ⟨D⟩)
  exact (ncard_isMovableST_le_dilworthNumber G I).trans hle

/-- In any Dilworth-2 decomposition, the finite filter of movable tokens in `I` has cardinality at
most 2. -/
theorem card_filter_isMovableST_le_two (D : Dilworth2Decomposition G) (I : Finset V)
    [DecidablePred (IsMovableST G I)] :
    (I.filter (IsMovableST G I)).card ≤ 2 := by
  have h := D.ncard_isMovableST_le_two I
  rw [Set.ncard_eq_toFinset_card'] at h
  have heq : I.filter (IsMovableST G I) = {v ∈ (I : Set V) | IsMovableST G I v}.toFinset := by
    ext v; simp
  rwa [heq]

/-- The natural linear order $a_1, a_2, \ldots, a_{|A|}, b_{|B|}, b_{|B|-1}, \ldots, b_1$ on `V`
under which tokens never overtake one another. -/
def tokenOrderList : List V := D.chainA ++ D.chainB.reverse

/-- The tokens of `I` in chain $A$, sorted left-to-right ($a_1 \prec \cdots \prec a_{|A|}$). -/
def sortedTokensA (I : Finset V) : List V := D.chainA.filter (· ∈ I)

/-- The tokens of `I` in chain $B$, sorted right-to-left ($b_{|B|} \succ \cdots \succ b_1$). -/
def sortedTokensBRev (I : Finset V) : List V := D.chainB.reverse.filter (· ∈ I)

/-- The tokens of configuration `I` sorted along `D.tokenOrderList`. -/
def sortedTokens (I : Finset V) : List V := D.tokenOrderList.filter (· ∈ I)

theorem sortedTokens_eq_append (I : Finset V) :
    D.sortedTokens I = D.sortedTokensA I ++ D.sortedTokensBRev I := by
  simp [sortedTokens, tokenOrderList, sortedTokensA, sortedTokensBRev]

theorem nodup_sortedTokensA (I : Finset V) : (D.sortedTokensA I).Nodup :=
  D.nodupA.filter _

theorem nodup_sortedTokensBRev (I : Finset V) : (D.sortedTokensBRev I).Nodup :=
  (List.nodup_reverse.mpr D.nodupB).filter _

@[simp] theorem mem_sortedTokensA {I : Finset V} {v : V} :
    v ∈ D.sortedTokensA I ↔ v ∈ D.tokensA I := by
  simp [sortedTokensA, tokensA_def, Finset.mem_inter, And.comm]

@[simp] theorem mem_sortedTokensBRev {I : Finset V} {v : V} :
    v ∈ D.sortedTokensBRev I ↔ v ∈ D.tokensB I := by
  simp [sortedTokensBRev, tokensB_def, Finset.mem_inter, And.comm]

@[simp] theorem toFinset_sortedTokensA (I : Finset V) :
    (D.sortedTokensA I).toFinset = D.tokensA I := by
  ext v; simp

@[simp] theorem toFinset_sortedTokensBRev (I : Finset V) :
    (D.sortedTokensBRev I).toFinset = D.tokensB I := by
  ext v; simp

@[simp] theorem length_sortedTokensA (I : Finset V) :
    (D.sortedTokensA I).length = D.countA I := by
  rw [← List.toFinset_card_of_nodup (D.nodup_sortedTokensA I), D.toFinset_sortedTokensA]; rfl

@[simp] theorem length_sortedTokensBRev (I : Finset V) :
    (D.sortedTokensBRev I).length = D.countB I := by
  rw [← List.toFinset_card_of_nodup (D.nodup_sortedTokensBRev I), D.toFinset_sortedTokensBRev]; rfl

theorem nodup_sortedTokens (I : Finset V) : (D.sortedTokens I).Nodup := by
  rw [D.sortedTokens_eq_append, List.nodup_append]
  refine ⟨D.nodup_sortedTokensA I, D.nodup_sortedTokensBRev I, ?_⟩
  intro x hxA y hyB hxy
  subst hxy
  exact Finset.disjoint_left.mp (D.disjoint_tokensA_tokensB I)
    (D.mem_sortedTokensA.mp hxA) (D.mem_sortedTokensBRev.mp hyB)

@[simp] theorem mem_sortedTokens {I : Finset V} {v : V} :
    v ∈ D.sortedTokens I ↔ v ∈ I := by
  rw [D.sortedTokens_eq_append, List.mem_append, D.mem_sortedTokensA, D.mem_sortedTokensBRev,
    ← Finset.mem_union, D.tokensA_union_tokensB]

@[simp] theorem toFinset_sortedTokens (I : Finset V) :
    (D.sortedTokens I).toFinset = I := by
  ext v; simp

@[simp] theorem length_sortedTokens (I : Finset V) :
    (D.sortedTokens I).length = I.card := by
  rw [D.sortedTokens_eq_append, List.length_append, D.length_sortedTokensA,
    D.length_sortedTokensBRev, D.countA_add_countB]

theorem sortedTokens_eq_iff {I J : Finset V} :
    D.sortedTokens I = D.sortedTokens J ↔ I = J := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rw [← D.toFinset_sortedTokens I, ← D.toFinset_sortedTokens J, h]

theorem getElem_sortedTokens_mem {I : Finset V} {m : ℕ} (hm : m < I.card) :
    (D.sortedTokens I)[m]'(by simpa using hm) ∈ I := by
  rw [← D.mem_sortedTokens]
  exact List.getElem_mem _

theorem getElem_sortedTokens_mem_setA_iff {I : Finset V} {m : ℕ} (hm : m < I.card) :
    (D.sortedTokens I)[m]'(by simpa using hm) ∈ D.setA ↔ m < D.countA I := by
  have hm' : m < (D.sortedTokens I).length := by simpa using hm
  have hsplit : (D.sortedTokens I)[m]'hm' =
      (D.sortedTokensA I ++ D.sortedTokensBRev I)[m]'(by
        simpa [← D.sortedTokens_eq_append] using hm') := by
    congr 1; exact D.sortedTokens_eq_append I
  rw [hsplit]
  by_cases hlt : m < D.countA I
  · have hltA : m < (D.sortedTokensA I).length := by simpa using hlt
    rw [List.getElem_append_left hltA]
    have hmem : (D.sortedTokensA I)[m]'hltA ∈ D.tokensA I :=
      D.mem_sortedTokensA.mp (List.getElem_mem _)
    exact ⟨fun _ ↦ hlt, fun _ ↦ (Finset.mem_inter.mp hmem).2⟩
  · have hleA : (D.sortedTokensA I).length ≤ m := by simpa using Nat.le_of_not_lt hlt
    rw [List.getElem_append_right hleA]
    have hmem : (D.sortedTokensBRev I)[m - (D.sortedTokensA I).length]'(by
        have hlen := D.length_sortedTokens I
        rw [D.sortedTokens_eq_append, List.length_append] at hlen
        omega) ∈ D.tokensB I :=
      D.mem_sortedTokensBRev.mp (List.getElem_mem _)
    exact ⟨fun hA ↦ (D.not_mem_setA_of_mem_setB (Finset.mem_inter.mp hmem).2 hA).elim,
      fun h ↦ (hlt h).elim⟩

theorem getElem_sortedTokens_mem_setB_iff {I : Finset V} {m : ℕ} (hm : m < I.card) :
    (D.sortedTokens I)[m]'(by simpa using hm) ∈ D.setB ↔ D.countA I ≤ m := by
  rw [D.mem_setB_iff_not_mem_setA, D.getElem_sortedTokens_mem_setA_iff hm, not_lt]

theorem pairwise_sortedTokensA (I : Finset V) : (D.sortedTokensA I).Pairwise D.ltA := by
  have hchain : D.chainA.Pairwise D.ltA := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [ltA_iff, D.indexA_getElem hi, D.indexA_getElem hj]
    exact hij
  exact hchain.filter _

theorem pairwise_sortedTokensBRev (I : Finset V) :
    (D.sortedTokensBRev I).Pairwise (fun u v ↦ D.ltB v u) := by
  have hchain : D.chainB.Pairwise D.ltB := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [ltB_iff, D.indexB_getElem hi, D.indexB_getElem hj]
    exact hij
  have hrev : D.chainB.reverse.Pairwise (fun u v ↦ D.ltB v u) :=
    List.pairwise_reverse.mpr hchain
  exact hrev.filter _

theorem sortedTokens_eq_of_isRightmostA {I : Finset V} {u : V} (hu : D.IsRightmostA I u) :
    D.sortedTokens I =
      D.sortedTokensA (I.erase u) ++ [u] ++ D.sortedTokensBRev (I.erase u) := by
  rw [D.sortedTokens_eq_append]
  rcases D.isRightmostA_iff.mp hu with ⟨huA, hmax⟩
  have hu_setA : u ∈ D.setA := (Finset.mem_inter.mp huA).2
  have hu_notB : u ∉ D.setB := D.not_mem_setB_of_mem_setA hu_setA
  have hB : D.sortedTokensBRev I = D.sortedTokensBRev (I.erase u) := by
    refine list_eq_of_pairwise (R := fun x y ↦ D.ltB y x)
      (fun _ h ↦ Nat.lt_irrefl _ h) (fun _ _ h₁ h₂ ↦ Nat.lt_asymm h₁ h₂)
      (D.pairwise_sortedTokensBRev I) (D.pairwise_sortedTokensBRev (I.erase u)) ?_
    intro x
    simp only [mem_sortedTokensBRev, tokensB_def, Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨hxI, hxB⟩ ↦ ⟨⟨fun hxu ↦ hu_notB (hxu ▸ hxB), hxI⟩, hxB⟩,
      fun ⟨⟨_, hxI⟩, hxB⟩ ↦ ⟨hxI, hxB⟩⟩
  have hA : D.sortedTokensA I = D.sortedTokensA (I.erase u) ++ [u] := by
    refine list_eq_of_pairwise (R := D.ltA)
      (fun _ h ↦ Nat.lt_irrefl _ h) (fun _ _ h₁ h₂ ↦ Nat.lt_asymm h₁ h₂)
      (D.pairwise_sortedTokensA I) ?_ ?_
    · rw [List.pairwise_append]
      refine ⟨D.pairwise_sortedTokensA (I.erase u), List.pairwise_singleton _ u, ?_⟩
      intro x hx y hy
      have hyu : y = u := List.mem_singleton.mp hy
      subst hyu
      rw [mem_sortedTokensA, tokensA_def, Finset.mem_inter, Finset.mem_erase] at hx
      have hle : D.indexA x ≤ D.indexA y := hmax x (Finset.mem_inter.mpr ⟨hx.1.2, hx.2⟩)
      have hne : D.indexA x ≠ D.indexA y := fun h ↦ hx.1.1 ((D.indexA_inj hx.2 hu_setA).mp h)
      exact lt_of_le_of_ne hle hne
    · intro x
      simp only [List.mem_append, mem_sortedTokensA, List.mem_singleton, tokensA_def,
        Finset.mem_inter, Finset.mem_erase]
      refine ⟨fun ⟨hxI, hxA⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hxu : x = u
        · exact Or.inr hxu
        · exact Or.inl ⟨⟨hxu, hxI⟩, hxA⟩
      · rcases h with ⟨⟨_, hxI⟩, hxA⟩ | rfl
        · exact ⟨hxI, hxA⟩
        · exact ⟨(Finset.mem_inter.mp huA).1, hu_setA⟩
  rw [hA, hB]

theorem sortedTokens_eq_of_isRightmostB {I : Finset V} {u : V} (hu : D.IsRightmostB I u) :
    D.sortedTokens I =
      D.sortedTokensA (I.erase u) ++ [u] ++ D.sortedTokensBRev (I.erase u) := by
  rw [D.sortedTokens_eq_append, List.append_assoc]
  rcases D.isRightmostB_iff.mp hu with ⟨huB, hmax⟩
  have hu_setB : u ∈ D.setB := (Finset.mem_inter.mp huB).2
  have hu_notA : u ∉ D.setA := D.not_mem_setA_of_mem_setB hu_setB
  have hA : D.sortedTokensA I = D.sortedTokensA (I.erase u) := by
    refine list_eq_of_pairwise (R := D.ltA)
      (fun _ h ↦ Nat.lt_irrefl _ h) (fun _ _ h₁ h₂ ↦ Nat.lt_asymm h₁ h₂)
      (D.pairwise_sortedTokensA I) (D.pairwise_sortedTokensA (I.erase u)) ?_
    intro x
    simp only [mem_sortedTokensA, tokensA_def, Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨hxI, hxA⟩ ↦ ⟨⟨fun hxu ↦ hu_notA (hxu ▸ hxA), hxI⟩, hxA⟩,
      fun ⟨⟨_, hxI⟩, hxA⟩ ↦ ⟨hxI, hxA⟩⟩
  have hB : D.sortedTokensBRev I = u :: D.sortedTokensBRev (I.erase u) := by
    refine list_eq_of_pairwise (R := fun x y ↦ D.ltB y x)
      (fun _ h ↦ Nat.lt_irrefl _ h) (fun _ _ h₁ h₂ ↦ Nat.lt_asymm h₁ h₂)
      (D.pairwise_sortedTokensBRev I) ?_ ?_
    · rw [List.pairwise_cons]
      refine ⟨?_, D.pairwise_sortedTokensBRev (I.erase u)⟩
      intro x hx
      rw [mem_sortedTokensBRev, tokensB_def, Finset.mem_inter, Finset.mem_erase] at hx
      have hle : D.indexB x ≤ D.indexB u := hmax x (Finset.mem_inter.mpr ⟨hx.1.2, hx.2⟩)
      have hne : D.indexB x ≠ D.indexB u := fun h ↦ hx.1.1 ((D.indexB_inj hx.2 hu_setB).mp h)
      exact lt_of_le_of_ne hle hne
    · intro x
      simp only [List.mem_cons, mem_sortedTokensBRev, tokensB_def, Finset.mem_inter,
        Finset.mem_erase]
      refine ⟨fun ⟨hxI, hxB⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hxu : x = u
        · exact Or.inl hxu
        · exact Or.inr ⟨⟨hxu, hxI⟩, hxB⟩
      · rcases h with rfl | ⟨⟨_, hxI⟩, hxB⟩
        · exact ⟨(Finset.mem_inter.mp huB).1, hu_setB⟩
        · exact ⟨hxI, hxB⟩
  rw [hA, hB]; rfl

/-- The No-Overtaking Theorem: whenever a token slides from $u \in I$ to $v \in M_I(u)$, the sorted
token list of $I' = (I \setminus \{u\}) \cup \{v\}$ is obtained from `D.sortedTokens I` by replacing
the single entry at `u`'s index with `v`, leaving every other token at the same index. -/
theorem sortedTokens_insert_erase_of_mem_reachableDestST {I : Finset V} {u v : V}
    (hv : v ∈ reachableDestST G I u) :
    ∃ (m : ℕ) (hm : m < I.card),
      (D.sortedTokens I)[m]'(by simpa using hm) = u ∧
      D.sortedTokens (insert v (I.erase u)) = (D.sortedTokens I).set m v := by
  have huI : u ∈ I := mem_of_mem_reachableDestST hv
  by_cases hvu : v = u
  · subst hvu
    rw [Finset.insert_erase huI]
    have hu_mem : v ∈ D.sortedTokens I := D.mem_sortedTokens.mpr huI
    let m := (D.sortedTokens I).idxOf v
    have hm_lt : m < (D.sortedTokens I).length := List.idxOf_lt_length_of_mem hu_mem
    have hm_card : m < I.card := by simpa using hm_lt
    have hget : (D.sortedTokens I)[m]'hm_lt = v := List.getElem_idxOf hm_lt
    refine ⟨m, hm_card, hget, ?_⟩
    conv_rhs => rw [← hget]
    exact (List.set_getElem_self hm_lt).symm
  · have hdecompI : D.sortedTokens I =
        D.sortedTokensA (I.erase u) ++ [u] ++ D.sortedTokensBRev (I.erase u) := by
      rcases D.mem_setA_or_mem_setB u with huA | huB
      · exact D.sortedTokens_eq_of_isRightmostA
          (D.isRightmostA_of_mem_reachableDestST_ne huA hv hvu)
      · exact D.sortedTokens_eq_of_isRightmostB
          (D.isRightmostB_of_mem_reachableDestST_ne huB hv hvu)
    have herase : (insert v (I.erase u)).erase v = I.erase u :=
      Finset.erase_insert (notMem_erase_of_mem_reachableDestST hv)
    have hdecompI' : D.sortedTokens (insert v (I.erase u)) =
        D.sortedTokensA (I.erase u) ++ [v] ++ D.sortedTokensBRev (I.erase u) := by
      rcases D.mem_setA_or_mem_setB v with hvA | hvB
      · have h := D.sortedTokens_eq_of_isRightmostA
          (D.isRightmostA_insert_erase_of_mem_reachableDestST_ne hvA hv hvu)
        rwa [herase] at h
      · have h := D.sortedTokens_eq_of_isRightmostB
          (D.isRightmostB_insert_erase_of_mem_reachableDestST_ne hvB hv hvu)
        rwa [herase] at h
    let m := (D.sortedTokensA (I.erase u)).length
    have hm_lt : m < (D.sortedTokens I).length := by
      rw [hdecompI, List.length_append, List.length_append, List.length_singleton]; omega
    have hm_card : m < I.card := by simpa using hm_lt
    refine ⟨m, hm_card, ?_, ?_⟩
    · simp [hdecompI, m]
    · rw [hdecompI, hdecompI']
      simp [m, List.set_append_right]

end Dilworth2Decomposition

/-! ### 4. Neighborhood-Domination Monotonicity of $M_I(x)$ and Greedy Transfer Lemmas -/

/-- Master neighborhood-domination lemma for reachable sets: if every stationary token in
$I \setminus \{x\}$ dominates some stationary token in $I' \setminus \{x'\}$, and $I$ is
independent, then every single-token slide step valid for $I' \setminus \{x'\}$ is also valid for
$I \setminus \{x\}$. -/
theorem singleTokenSlideStep_of_forall_exists_dominates [DecidableEq V]
    {G : SimpleGraph V} {I I' : Finset V} (hI : G.IsIndepSet (I : Set V))
    {x x' z₁ z₂ : V}
    (hdom : ∀ u ∈ I.erase x, ∃ v ∈ I'.erase x', Dominates G u v)
    (hstep : SingleTokenSlideStep G I' x' z₁ z₂) :
    SingleTokenSlideStep G I x z₁ z₂ := by
  have hind : ∀ z : V, z ∉ I'.erase x' →
      G.IsIndepSet ((insert z (I'.erase x') : Finset V) : Set V) →
      G.IsIndepSet ((insert z (I.erase x) : Finset V) : Set V) := by
    intro z hz_not hz_ind a ha b hb hab hadj
    have hK : G.IsIndepSet ((I.erase x : Finset V) : Set V) :=
      hI.mono (by intro w hw; exact Finset.mem_of_mem_erase hw)
    rcases Finset.mem_insert.mp ha with rfl | haK
    · rcases Finset.mem_insert.mp hb with rfl | hbK
      · exact hab rfl
      · rcases hdom b hbK with ⟨v, hvK', hdom_bv⟩
        rcases (dominates_iff.mp hdom_bv) a hadj.symm with rfl | hadj_va
        · exact hz_not hvK'
        · exact hz_ind (Finset.mem_insert_of_mem hvK') (Finset.mem_insert_self a _)
            (G.ne_of_adj hadj_va) hadj_va
    · rcases Finset.mem_insert.mp hb with rfl | hbK
      · rcases hdom a haK with ⟨v, hvK', hdom_av⟩
        rcases (dominates_iff.mp hdom_av) b hadj with rfl | hadj_vb
        · exact hz_not hvK'
        · exact hz_ind (Finset.mem_insert_of_mem hvK') (Finset.mem_insert_self b _)
            (G.ne_of_adj hadj_vb) hadj_vb
      · exact hK haK hbK hab hadj
  exact ⟨hstep.1,
    hind z₁ hstep.notMem_erase_left hstep.2.1,
    hind z₂ hstep.notMem_erase_right hstep.2.2⟩

/-- Master neighborhood-domination inclusion for $M_I(x)$: if every other token $u \in I \setminus
\{x\}$ dominates some token $v \in I' \setminus \{x\}$ ($u \preceq v$), then
$M_{I'}(x) \subseteq M_I(x)$. -/
theorem reachableDestST_subset_of_forall_exists_dominates [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {I I' : Finset V} (hI : G.IsIndepSet (I : Set V))
    {x : V} (hx : x ∈ I)
    (hdom : ∀ u ∈ I.erase x, ∃ v ∈ I'.erase x, Dominates G u v) :
    reachableDestST G I' x ⊆ reachableDestST G I x := by
  intro y hy
  rcases mem_reachableDestST.mp hy with ⟨_, _, hrel⟩
  refine mem_reachableDestST.mpr ⟨hI, hx, ?_⟩
  have hgen : ∀ a b : V, Relation.ReflTransGen (SingleTokenSlideStep G I' x) a b →
      Relation.ReflTransGen (SingleTokenSlideStep G I x) a b := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hstep ih =>
      exact ih.tail (singleTokenSlideStep_of_forall_exists_dominates hI hdom hstep)
  exact hgen x y hrel

/-- If $u \preceq v$ ($\Gamma(u) \subseteq \Gamma[v]$), then replacing $u \in I$ by $v \notin I
\setminus \{u\}$ to form $I' = (I \setminus \{u\}) \cup \{v\}$ satisfies $M_{I'}(x) \subseteq
M_I(x)$ for every other token $x \in I$ with $x \ne u$. -/
theorem reachableDestST_subset_of_dominates [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (hdom : Dominates G u v)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (hv : v ∉ I.erase u)
    {x : V} (hx : x ∈ I) (hxu : x ≠ u) :
    reachableDestST G (insert v (I.erase u)) x ⊆ reachableDestST G I x := by
  refine reachableDestST_subset_of_forall_exists_dominates hI hx ?_
  intro w hw
  rcases Finset.mem_erase.mp hw with ⟨hwx, hwI⟩
  by_cases hwu : w = u
  · subst hwu
    have hvx : v ≠ x := fun h ↦ hv (h ▸ Finset.mem_erase.mpr ⟨hxu, hx⟩)
    exact ⟨v, Finset.mem_erase.mpr ⟨hvx, Finset.mem_insert_self v _⟩, hdom⟩
  · exact ⟨w, Finset.mem_erase.mpr ⟨hwx, Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hwu, hwI⟩)⟩, dominates_refl G w⟩

namespace Dilworth2Decomposition

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} (D : Dilworth2Decomposition G)

/-- Moving a token from $u \in A$ to $v \in A$ with $u \preceq_A v$ cannot create new destinations
for any other token $x \ne u$: $M_{(I \setminus \{u\}) \cup \{v\}}(x) \subseteq M_I(x)$. -/
theorem reachableDestST_subset_of_leA {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {u v : V} (huA : u ∈ D.setA) (hvA : v ∈ D.setA) (hle : D.leA u v)
    (hv : v ∉ I.erase u) {x : V} (hx : x ∈ I) (hxu : x ≠ u) :
    reachableDestST G (insert v (I.erase u)) x ⊆ reachableDestST G I x :=
  reachableDestST_subset_of_dominates (D.dominates_of_leA huA hvA hle) hI hv hx hxu

/-- Moving a token from $u \in B$ to $v \in B$ with $u \preceq_B v$ cannot create new destinations
for any other token $x \ne u$: $M_{(I \setminus \{u\}) \cup \{v\}}(x) \subseteq M_I(x)$. -/
theorem reachableDestST_subset_of_leB {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {u v : V} (huB : u ∈ D.setB) (hvB : v ∈ D.setB) (hle : D.leB u v)
    (hv : v ∉ I.erase u) {x : V} (hx : x ∈ I) (hxu : x ≠ u) :
    reachableDestST G (insert v (I.erase u)) x ⊆ reachableDestST G I x :=
  reachableDestST_subset_of_dominates (D.dominates_of_leB huB hvB hle) hI hv hx hxu

/-- Greedy $A \to B$ transfer dominance: if $b_1, b_2 \in M_I(u) \cap B$ satisfy $b_1 \preceq_B b_2$
and $I_i = (I \setminus \{u\}) \cup \{b_i\}$, then $M_{I_2}(x) \subseteq M_{I_1}(x)$ for every token
$x \in I$ with $x \ne u$. -/
theorem reachableDestST_subset_of_transfer_A_to_B {I : Finset V} {u b₁ b₂ : V}
    (hb₁ : b₁ ∈ reachableDestST G I u ∩ D.setB)
    (hb₂ : b₂ ∈ reachableDestST G I u ∩ D.setB) (h12 : D.leB b₁ b₂)
    {x : V} (hx : x ∈ I) (hxu : x ≠ u) :
    reachableDestST G (insert b₂ (I.erase u)) x ⊆
      reachableDestST G (insert b₁ (I.erase u)) x := by
  rcases Finset.mem_inter.mp hb₁ with ⟨hb₁_reach, hb₁B⟩
  rcases Finset.mem_inter.mp hb₂ with ⟨hb₂_reach, hb₂B⟩
  have hI₁ : G.IsIndepSet ((insert b₁ (I.erase u) : Finset V) : Set V) :=
    isIndepSet_insert_erase_of_mem_reachableDestST hb₁_reach
  have hb₁_not : b₁ ∉ I.erase u := notMem_erase_of_mem_reachableDestST hb₁_reach
  have hb₂_not : b₂ ∉ I.erase u := notMem_erase_of_mem_reachableDestST hb₂_reach
  have hx_mem : x ∈ insert b₁ (I.erase u) :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxu, hx⟩)
  have hxb₁ : x ≠ b₁ := fun h ↦ hb₁_not (h ▸ Finset.mem_erase.mpr ⟨hxu, hx⟩)
  have heq : insert b₂ ((insert b₁ (I.erase u)).erase b₁) = insert b₂ (I.erase u) := by
    rw [Finset.erase_insert hb₁_not]
  have hb₂_not' : b₂ ∉ (insert b₁ (I.erase u)).erase b₁ := by
    rwa [Finset.erase_insert hb₁_not]
  rw [← heq]
  exact D.reachableDestST_subset_of_leB hI₁ hb₁B hb₂B h12 hb₂_not' hx_mem hxb₁

/-- Greedy $B \to A$ transfer dominance: if $a_1, a_2 \in M_I(u) \cap A$ satisfy $a_1 \preceq_A a_2$
and $I_i = (I \setminus \{u\}) \cup \{a_i\}$, then $M_{I_2}(x) \subseteq M_{I_1}(x)$ for every token
$x \in I$ with $x \ne u$. -/
theorem reachableDestST_subset_of_transfer_B_to_A {I : Finset V} {u a₁ a₂ : V}
    (ha₁ : a₁ ∈ reachableDestST G I u ∩ D.setA)
    (ha₂ : a₂ ∈ reachableDestST G I u ∩ D.setA) (h12 : D.leA a₁ a₂)
    {x : V} (hx : x ∈ I) (hxu : x ≠ u) :
    reachableDestST G (insert a₂ (I.erase u)) x ⊆
      reachableDestST G (insert a₁ (I.erase u)) x := by
  rcases Finset.mem_inter.mp ha₁ with ⟨ha₁_reach, ha₁A⟩
  rcases Finset.mem_inter.mp ha₂ with ⟨ha₂_reach, ha₂A⟩
  have hI₁ : G.IsIndepSet ((insert a₁ (I.erase u) : Finset V) : Set V) :=
    isIndepSet_insert_erase_of_mem_reachableDestST ha₁_reach
  have ha₁_not : a₁ ∉ I.erase u := notMem_erase_of_mem_reachableDestST ha₁_reach
  have ha₂_not : a₂ ∉ I.erase u := notMem_erase_of_mem_reachableDestST ha₂_reach
  have hx_mem : x ∈ insert a₁ (I.erase u) :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxu, hx⟩)
  have hxa₁ : x ≠ a₁ := fun h ↦ ha₁_not (h ▸ Finset.mem_erase.mpr ⟨hxu, hx⟩)
  have heq : insert a₂ ((insert a₁ (I.erase u)).erase a₁) = insert a₂ (I.erase u) := by
    rw [Finset.erase_insert ha₁_not]
  have ha₂_not' : a₂ ∉ (insert a₁ (I.erase u)).erase a₁ := by
    rwa [Finset.erase_insert ha₁_not]
  rw [← heq]
  exact D.reachableDestST_subset_of_leA hI₁ ha₁A ha₂A h12 ha₂_not' hx_mem hxa₁

/-- Among all possible transfers of a token $u \in I$ to $B$, transferring to a destination further
to the left in $B$ ($b_1 \preceq_B b_2$) yields a configuration of at least as large total weight
$W$. -/
theorem configWeight_insert_erase_le_of_leB {I : Finset V} {u b₁ b₂ : V}
    (hb₁ : b₁ ∈ reachableDestST G I u ∩ D.setB)
    (hb₂ : b₂ ∈ reachableDestST G I u ∩ D.setB) (h12 : D.leB b₁ b₂) :
    D.configWeight (insert b₂ (I.erase u)) ≤ D.configWeight (insert b₁ (I.erase u)) := by
  rcases Finset.mem_inter.mp hb₁ with ⟨hb₁_reach, hb₁B⟩
  rcases Finset.mem_inter.mp hb₂ with ⟨hb₂_reach, hb₂B⟩
  have hu : u ∈ I := mem_of_mem_reachableDestST hb₁_reach
  have h1 := D.configWeight_insert_erase hu (notMem_erase_of_mem_reachableDestST hb₁_reach)
  have h2 := D.configWeight_insert_erase hu (notMem_erase_of_mem_reachableDestST hb₂_reach)
  have hw := D.vertexWeight_le_of_leB hb₁B hb₂B h12
  omega

/-- Among all possible transfers of a token $u \in I$ to $A$, transferring to a destination further
to the left in $A$ ($a_1 \preceq_A a_2$) yields a configuration of at least as large total weight
$W$. -/
theorem configWeight_insert_erase_le_of_leA {I : Finset V} {u a₁ a₂ : V}
    (ha₁ : a₁ ∈ reachableDestST G I u ∩ D.setA)
    (ha₂ : a₂ ∈ reachableDestST G I u ∩ D.setA) (h12 : D.leA a₁ a₂) :
    D.configWeight (insert a₂ (I.erase u)) ≤ D.configWeight (insert a₁ (I.erase u)) := by
  rcases Finset.mem_inter.mp ha₁ with ⟨ha₁_reach, ha₁A⟩
  rcases Finset.mem_inter.mp ha₂ with ⟨ha₂_reach, ha₂A⟩
  have hu : u ∈ I := mem_of_mem_reachableDestST ha₁_reach
  have h1 := D.configWeight_insert_erase hu (notMem_erase_of_mem_reachableDestST ha₁_reach)
  have h2 := D.configWeight_insert_erase hu (notMem_erase_of_mem_reachableDestST ha₂_reach)
  have hw := D.vertexWeight_le_of_leA ha₁A ha₂A h12
  omega

end Dilworth2Decomposition

end Papers.arxiv_2607_10629

end
