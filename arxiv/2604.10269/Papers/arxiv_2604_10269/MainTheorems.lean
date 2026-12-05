module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: My Hanh Pham, Thanh Vu, "Contractible
   independence complexes of trees", arXiv:2604.10269, https://arxiv.org/abs/2604.10269.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ForestIndependenceComplex
public import Papers.arxiv_2604_10269.BranchRemoval
public import Papers.arxiv_2604_10269.Defs
public import Papers.arxiv_2604_10269.TreeReduction

/-!
# Main Theorems, Order Independence, and Worked Examples

This module establishes the main results of Pham and Vu, *Contractible independence complexes of
trees* (`arXiv:2604.10269`):
- **Theorem 1.2** (`thm_contractible`): for a finite tree `G`, the independence complex
  `indepComplex G` is contractible iff `G` is reducible to a path `P_n` with `n ≡ 1 (mod 3)`;
- **Theorem 1.4** (`thm_pm1`, `thm_pm1_one`, `thm_pm1_neg_one`): parity characterization of
  `I(G; -1) = 1` and `I(G; -1) = -1` via reduction to paths;
- **Remark 2.9** (`remark_order_independence`, `remark_order_independence_mod_three`): order
  independence of the reduction sign and residue class;
- **Example 2.8** (`exampleGraph`, `exampleGraph_isTree`,
  `exampleGraph_reducibleIn_pathGraph_six`, `exampleGraph_eval_neg_one`): the 13-vertex tree
  reducing to `P_6` via 2 odd moves and satisfying `I(G; -1) = 1`;
- Concrete non-path tree witnesses for the remaining regimes `I(G; -1) = 0` (contractible) and
  `I(G; -1) = -1`.
-/

universe u v w

namespace Papers.arxiv_2604_10269

open SimpleGraph

public section

/-! ### Theorem 1.2: Contractibility Characterization -/

/-- For a finite tree `G`, `I(G; -1) = 0` if and only if `G` is reducible to a path `P_n` with
`n ≥ 1` and `n ≡ 1 (mod 3)`. -/
theorem eval_neg_one_eq_zero_iff_reducible {V : Type u} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) :
    G.independencePolynomial.eval (-1) = 0 ↔
      ∃ n : ℕ, 1 ≤ n ∧ n % 3 = 1 ∧ Reducible G (pathGraph n) := by
  constructor
  · intro h0
    obtain ⟨n, hn, hred'⟩ := lemma_reducible_trees hG
    obtain ⟨k, hred⟩ := (reducible_iff G (pathGraph n)).mp hred'
    have hval := hred.eval_neg_one_eq
    rw [h0, lemma_paths] at hval
    have hpow : (-1 : ℤ) ^ k = 1 ∨ (-1 : ℤ) ^ k = -1 := by
      rcases Nat.even_or_odd k with hev | hodd
      · exact Or.inl hev.neg_one_pow
      · exact Or.inr hodd.neg_one_pow
    have hlt : n % 6 < 6 := Nat.mod_lt n (by omega)
    have hmod3 : n % 3 = 1 := by
      have hdiv : n % 3 = (n % 6) % 3 := by omega
      rw [hdiv]
      generalize n % 6 = r at hlt hval
      interval_cases r <;> rcases hpow with hk | hk <;> simp [hk] at hval ⊢
    exact ⟨n, hn, hmod3, hred'⟩
  · rintro ⟨n, _, hmod3, hred'⟩
    obtain ⟨k, hred⟩ := (reducible_iff G (pathGraph n)).mp hred'
    rw [hred.eval_neg_one_eq, lemma_paths]
    have hmod6 : n % 6 = 1 ∨ n % 6 = 4 := by omega
    rcases hmod6 with h | h <;> rw [h] <;> norm_num

/-- **Theorem 1.2**: for a finite tree `G`, the geometric
realization of the independence complex `Ind(G)` is contractible if and only if `G` is reducible
to a path `P_n` with `n ≡ 1 (mod 3)`. -/
theorem thm_contractible {V : Type u} [Finite V] {G : SimpleGraph V} (hG : G.IsTree) :
    ContractibleSpace (AbstractSimplicialComplex.Realization (indepComplex G)) ↔
      ∃ n : ℕ, 1 ≤ n ∧ n % 3 = 1 ∧ Reducible G (pathGraph n) := by
  have : Fintype V := Fintype.ofFinite V
  rw [indepComplex_def, hG.isAcyclic.contractibleSpace_realization_rIndepAbstractComplex_iff,
    eval_neg_one_eq_zero_iff_reducible hG]

/-! ### Theorem 1.4: Characterization of `I(G; -1) = ±1` -/

/-- **Theorem 1.4(1)**: for a finite tree `G`, `I(G; -1) = 1` if and only if
`G` is reducible to `P_n` with `n ≡ 5, 0 (mod 6)` by an even number of odd moves, or to `P_n`
with `n ≡ 2, 3 (mod 6)` by an odd number of odd moves. -/
theorem thm_pm1_one {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) :
    G.independencePolynomial.eval (-1) = 1 ↔
      (∃ n k : ℕ, 1 ≤ n ∧ (n % 6 = 5 ∨ n % 6 = 0) ∧ Even k ∧ ReducibleIn G (pathGraph n) k) ∨
      (∃ n k : ℕ, 1 ≤ n ∧ (n % 6 = 2 ∨ n % 6 = 3) ∧ Odd k ∧ ReducibleIn G (pathGraph n) k) := by
  constructor
  · intro h1
    obtain ⟨n, hn, hred'⟩ := lemma_reducible_trees hG
    obtain ⟨k, hred⟩ := (reducible_iff G (pathGraph n)).mp hred'
    have hval := hred.eval_neg_one_eq
    rw [h1, lemma_paths] at hval
    have hlt : n % 6 < 6 := Nat.mod_lt n (by omega)
    rcases Nat.even_or_odd k with hev | hodd
    · rw [hev.neg_one_pow, one_mul] at hval
      left
      refine ⟨n, k, hn, ?_, hev, hred⟩
      generalize n % 6 = r at hlt hval
      interval_cases r <;> simp at hval ⊢
    · rw [hodd.neg_one_pow] at hval
      right
      refine ⟨n, k, hn, ?_, hodd, hred⟩
      generalize n % 6 = r at hlt hval
      interval_cases r <;> simp at hval ⊢
  · rintro (⟨n, k, _, hmod, hev, hred⟩ | ⟨n, k, _, hmod, hodd, hred⟩)
    · rw [hred.eval_neg_one_eq, lemma_paths, hev.neg_one_pow]
      rcases hmod with h | h <;> rw [h] <;> norm_num
    · rw [hred.eval_neg_one_eq, lemma_paths, hodd.neg_one_pow]
      rcases hmod with h | h <;> rw [h] <;> norm_num

/-- **Theorem 1.4(2)**: for a finite tree `G`, `I(G; -1) = -1` if and only if
`G` is reducible to `P_n` with `n ≡ 5, 0 (mod 6)` by an odd number of odd moves, or to `P_n`
with `n ≡ 2, 3 (mod 6)` by an even number of odd moves. -/
theorem thm_pm1_neg_one {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) :
    G.independencePolynomial.eval (-1) = -1 ↔
      (∃ n k : ℕ, 1 ≤ n ∧ (n % 6 = 5 ∨ n % 6 = 0) ∧ Odd k ∧ ReducibleIn G (pathGraph n) k) ∨
      (∃ n k : ℕ, 1 ≤ n ∧ (n % 6 = 2 ∨ n % 6 = 3) ∧ Even k ∧ ReducibleIn G (pathGraph n) k) := by
  constructor
  · intro hm1
    obtain ⟨n, hn, hred'⟩ := lemma_reducible_trees hG
    obtain ⟨k, hred⟩ := (reducible_iff G (pathGraph n)).mp hred'
    have hval := hred.eval_neg_one_eq
    rw [hm1, lemma_paths] at hval
    have hlt : n % 6 < 6 := Nat.mod_lt n (by omega)
    rcases Nat.even_or_odd k with hev | hodd
    · rw [hev.neg_one_pow, one_mul] at hval
      right
      refine ⟨n, k, hn, ?_, hev, hred⟩
      generalize n % 6 = r at hlt hval
      interval_cases r <;> simp at hval ⊢
    · rw [hodd.neg_one_pow] at hval
      left
      refine ⟨n, k, hn, ?_, hodd, hred⟩
      generalize n % 6 = r at hlt hval
      interval_cases r <;> simp at hval ⊢
  · rintro (⟨n, k, _, hmod, hodd, hred⟩ | ⟨n, k, _, hmod, hev, hred⟩)
    · rw [hred.eval_neg_one_eq, lemma_paths, hodd.neg_one_pow]
      rcases hmod with h | h <;> rw [h] <;> norm_num
    · rw [hred.eval_neg_one_eq, lemma_paths, hev.neg_one_pow]
      rcases hmod with h | h <;> rw [h] <;> norm_num

/-- **Theorem 1.4**: combined characterization of `I(G; -1) = 1` and
`I(G; -1) = -1` for finite trees. -/
theorem thm_pm1 {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) :
    (G.independencePolynomial.eval (-1) = 1 ↔
      (∃ n k : ℕ, 1 ≤ n ∧ (n % 6 = 5 ∨ n % 6 = 0) ∧ Even k ∧ ReducibleIn G (pathGraph n) k) ∨
      (∃ n k : ℕ, 1 ≤ n ∧ (n % 6 = 2 ∨ n % 6 = 3) ∧ Odd k ∧ ReducibleIn G (pathGraph n) k)) ∧
    (G.independencePolynomial.eval (-1) = -1 ↔
      (∃ n k : ℕ, 1 ≤ n ∧ (n % 6 = 5 ∨ n % 6 = 0) ∧ Odd k ∧ ReducibleIn G (pathGraph n) k) ∨
      (∃ n k : ℕ, 1 ≤ n ∧ (n % 6 = 2 ∨ n % 6 = 3) ∧ Even k ∧ ReducibleIn G (pathGraph n) k)) :=
  ⟨thm_pm1_one hG, thm_pm1_neg_one hG⟩

/-! ### Remark 2.9: Order Independence of Reductions -/

/-- **Remark 2.9**: any two reduction sequences from a finite graph `G` to path graphs `P_{n₁}`
and `P_{n₂}` yield the same signed evaluation `(-1)^k * I(P_n; -1)`. -/
theorem remark_order_independence {V : Type u} [Finite V] {G : SimpleGraph V}
    {n₁ n₂ k₁ k₂ : ℕ} (h₁ : ReducibleIn G (pathGraph n₁) k₁)
    (h₂ : ReducibleIn G (pathGraph n₂) k₂) :
    (-1 : ℤ) ^ k₁ * (pathGraph n₁).independencePolynomial.eval (-1) =
      (-1 : ℤ) ^ k₂ * (pathGraph n₂).independencePolynomial.eval (-1) := by
  have : Fintype V := Fintype.ofFinite V
  rw [← h₁.eval_neg_one_eq, ← h₂.eval_neg_one_eq]

/-- **Remark 2.9 (mod-3 corollary)**: if a finite graph `G` reduces to both `P_{n₁}` and
`P_{n₂}`, then `n₁ ≡ 1 (mod 3)` if and only if `n₂ ≡ 1 (mod 3)`. -/
theorem remark_order_independence_mod_three {V : Type u} [Finite V] {G : SimpleGraph V}
    {n₁ n₂ : ℕ} (h₁ : Reducible G (pathGraph n₁)) (h₂ : Reducible G (pathGraph n₂)) :
    n₁ % 3 = 1 ↔ n₂ % 3 = 1 := by
  obtain ⟨k₁, hk₁⟩ := (reducible_iff G (pathGraph n₁)).mp h₁
  obtain ⟨k₂, hk₂⟩ := (reducible_iff G (pathGraph n₂)).mp h₂
  have heq := remark_order_independence hk₁ hk₂
  have hzero : ∀ n : ℕ, (pathGraph n).independencePolynomial.eval (-1) = 0 ↔ n % 3 = 1 := by
    intro n
    rw [lemma_paths]
    have hlt : n % 6 < 6 := Nat.mod_lt n (by omega)
    have hdiv : n % 3 = (n % 6) % 3 := by omega
    rw [hdiv]
    generalize n % 6 = r at hlt
    interval_cases r <;> decide
  have hpow_ne : ∀ k : ℕ, ((-1 : ℤ) ^ k) ≠ 0 := fun k => by
    rcases Nat.even_or_odd k with hev | hodd
    · simp [hev.neg_one_pow]
    · simp [hodd.neg_one_pow]
  rw [← hzero n₁, ← hzero n₂]
  constructor
  · intro h
    rw [h, mul_zero] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left (hpow_ne k₂)
  · intro h
    rw [h, mul_zero] at heq
    exact (mul_eq_zero.mp heq).resolve_left (hpow_ne k₁)

/-! ### Private Helpers for Concrete Tree Reductions -/

private lemma isTree_of_connected_and_card_edgeFinset {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : G.edgeFinset.card + 1 = Fintype.card V) :
    G.IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Set.toFinset_card]
  simpa only [SimpleGraph.edgeFinset] using hcard

private def pureBranchLen1 {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (huv : G.Adj u v) (hbu : 2 < G.degree u) (hlv : G.degree v = 1) :
    PureBranch G u where
  leaf := v
  walk := Walk.cons huv Walk.nil
  isBranching := (isBranchingPoint_iff_degree G u).mpr hbu
  isLeaf := (isLeaf_iff_degree G v).mpr hlv
  isPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne])
  deg_le_two := by
    intro w hw hwu
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact False.elim (hwu rfl)
    · rw [Set.encard_eq_coe_toFinset_card]
      simp only [Set.toFinset_card, SimpleGraph.card_neighborSet_eq_degree, hlv]
      norm_cast

private lemma pureBranchLen1_tailVerts {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (huv : G.Adj u v) (hbu : 2 < G.degree u) (hlv : G.degree v = 1) :
    (pureBranchLen1 G u v huv hbu hlv).tailVerts = {v} := by
  ext w
  simp only [PureBranch.mem_tailVerts_iff, pureBranchLen1, Walk.support_cons, Walk.support_nil,
    List.mem_cons, List.not_mem_nil, or_false, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, hwu⟩
    · exact False.elim (hwu rfl)
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, huv.ne'⟩

private def pureBranchLen2 {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v w : V)
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : u ≠ w)
    (hbu : 2 < G.degree u) (hdv : G.degree v ≤ 2) (hlw : G.degree w = 1) :
    PureBranch G u where
  leaf := w
  walk := Walk.cons huv (Walk.cons hvw Walk.nil)
  isBranching := (isBranchingPoint_iff_degree G u).mpr hbu
  isLeaf := (isLeaf_iff_degree G w).mpr hlw
  isPath := Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hvw.ne]))
    (by simp [huv.ne, huw])
  deg_le_two := by
    intro x hx hxu
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact False.elim (hxu rfl)
    · rw [Set.encard_eq_coe_toFinset_card]
      simp only [Set.toFinset_card, SimpleGraph.card_neighborSet_eq_degree]
      exact_mod_cast hdv
    · rw [Set.encard_eq_coe_toFinset_card]
      simp only [Set.toFinset_card, SimpleGraph.card_neighborSet_eq_degree, hlw]
      norm_cast

private lemma pureBranchLen2_tailVerts {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v w : V)
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : u ≠ w)
    (hbu : 2 < G.degree u) (hdv : G.degree v ≤ 2) (hlw : G.degree w = 1) :
    (pureBranchLen2 G u v w huv hvw huw hbu hdv hlw).tailVerts = {v, w} := by
  ext x
  simp only [PureBranch.mem_tailVerts_iff, pureBranchLen2, Walk.support_cons, Walk.support_nil,
    List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, hxu⟩
    · exact False.elim (hxu rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), huv.ne'⟩
    · exact ⟨Or.inr (Or.inr rfl), huw.symm⟩

private def pureBranchLen3 {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v w z : V)
    (huv : G.Adj u v) (hvw : G.Adj v w) (hwz : G.Adj w z)
    (huw : u ≠ w) (huz : u ≠ z) (hvz : v ≠ z)
    (hbu : 2 < G.degree u) (hdv : G.degree v ≤ 2) (hdw : G.degree w ≤ 2) (hlz : G.degree z = 1) :
    PureBranch G u where
  leaf := z
  walk := Walk.cons huv (Walk.cons hvw (Walk.cons hwz Walk.nil))
  isBranching := (isBranchingPoint_iff_degree G u).mpr hbu
  isLeaf := (isLeaf_iff_degree G z).mpr hlz
  isPath := Walk.IsPath.cons
    (Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hwz.ne]))
      (by simp [hvw.ne, hvz]))
    (by simp [huv.ne, huw, huz])
  deg_le_two := by
    intro x hx hxu
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact False.elim (hxu rfl)
    · rw [Set.encard_eq_coe_toFinset_card]
      simp only [Set.toFinset_card, SimpleGraph.card_neighborSet_eq_degree]
      exact_mod_cast hdv
    · rw [Set.encard_eq_coe_toFinset_card]
      simp only [Set.toFinset_card, SimpleGraph.card_neighborSet_eq_degree]
      exact_mod_cast hdw
    · rw [Set.encard_eq_coe_toFinset_card]
      simp only [Set.toFinset_card, SimpleGraph.card_neighborSet_eq_degree, hlz]
      norm_cast

private lemma moveStep_sameType_singleton {V : Type u} {G : SimpleGraph V} {u : V}
    (c : ℕ) (hc : c = 1 ∨ c = 2) (P₀ P₁ : PureBranch G u)
    (hne : P₀ ≠ P₁) (hP₀ : P₀.branchType = c) (hP₁ : P₁.branchType = c)
    (hmax : ∀ P : PureBranch G u, P.branchType = c → P = P₀ ∨ P = P₁)
    {isOdd : Bool}
    (hisOdd : isOdd = decide (if c = 1 then P₁.length % 6 = 4 else P₁.length % 6 = 2)) :
    MoveStep G P₁.tailVertsᶜ isOdd := by
  classical
  have hP₀_notMem : P₀ ∉ ({P₁} : Finset (PureBranch G u)) := by
    simp [hne]
  have hstep := MoveStep.sameType u c hc P₀ {P₁} (Finset.singleton_nonempty P₁) hP₀_notMem hP₀
    (by intro P hP; rw [Finset.mem_singleton] at hP; subst hP; exact hP₁)
    (by intro P hPc; simpa [Finset.mem_singleton] using hmax P hPc)
  have hset : (⋃ P ∈ ({P₁} : Finset (PureBranch G u)), P.tailVerts)ᶜ = P₁.tailVertsᶜ := by
    simp
  have hodd :
      decide (Odd (({P₁} : Finset (PureBranch G u)).filter fun P =>
        if c = 1 then P.length % 6 = 4 else P.length % 6 = 2).card) = isOdd := by
    rw [hisOdd, Finset.filter_singleton]
    by_cases hp : (if c = 1 then P₁.length % 6 = 4 else P₁.length % 6 = 2)
    · simp [hp]
    · simp [hp]
  rwa [hset, hodd] at hstep

private lemma pureBranch_eq_of_deg_gt_two_third {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v₀ v₁ : V} (v₂ : V)
    (hN : ∀ x : V, G.Adj u x → x = v₀ ∨ x = v₁ ∨ x = v₂)
    (P₀ P₁ : PureBranch G u) (h0 : P₀.firstVertex = v₀) (h1 : P₁.firstVertex = v₁)
    (hdeg2 : 2 < G.degree v₂) :
    ∀ P : PureBranch G u, P = P₀ ∨ P = P₁ := by
  intro P
  rcases hN P.firstVertex P.adj_firstVertex with hv | hv | hv
  · exact Or.inl (PureBranch.eq_of_firstVertex_eq (hv.trans h0.symm))
  · exact Or.inr (PureBranch.eq_of_firstVertex_eq (hv.trans h1.symm))
  · have hle : G.degree v₂ ≤ 2 :=
      hv ▸ P.degree_le_two (Walk.getVert_mem_support P.walk 1) P.firstVertex_ne_root
    omega

private lemma pureBranch_eq_of_three_firstVertices {V : Type u}
    {G : SimpleGraph V} {u v₀ v₁ v₂ : V}
    (hN : ∀ x : V, G.Adj u x → x = v₀ ∨ x = v₁ ∨ x = v₂)
    (P₀ P₁ P₂ : PureBranch G u) (h0 : P₀.firstVertex = v₀) (h1 : P₁.firstVertex = v₁)
    (h2 : P₂.firstVertex = v₂) {c : ℕ} (hc2 : P₂.branchType ≠ c) :
    ∀ P : PureBranch G u, P.branchType = c → P = P₀ ∨ P = P₁ := by
  intro P hPc
  rcases hN P.firstVertex P.adj_firstVertex with hv | hv | hv
  · exact Or.inl (PureBranch.eq_of_firstVertex_eq (hv.trans h0.symm))
  · exact Or.inr (PureBranch.eq_of_firstVertex_eq (hv.trans h1.symm))
  · have hEq : P = P₂ := PureBranch.eq_of_firstVertex_eq (hv.trans h2.symm)
    exact False.elim (hc2 (hEq ▸ hPc))

private def induceFinsetSubsetIso {V : Type u} (G : SimpleGraph V)
    (S₁ S₂ : Finset V) (T : Set ↑(S₁ : Set V))
    (hT : ∀ x : ↑(S₁ : Set V), x ∈ T ↔ x.1 ∈ S₂) (hsub : S₂ ⊆ S₁) :
    (G.induce (S₁ : Set V)).induce T ≃g G.induce (S₂ : Set V) where
  toEquiv :=
    { toFun := fun x => ⟨x.1.1, (hT x.1).mp x.2⟩
      invFun := fun y => ⟨⟨y.1, hsub y.2⟩, (hT ⟨y.1, hsub y.2⟩).mpr y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_rel_iff' := Iff.rfl

private lemma reducibleIn_of_moveStep_iso {V : Type u} {W : Type v} {X : Type w}
    {G : SimpleGraph V} {G' : SimpleGraph W} {H : SimpleGraph X}
    {S : Set V} {isOdd : Bool} {k : ℕ}
    (hM : MoveStep G S isOdd) (e : G.induce S ≃g G') (hred : ReducibleIn G' H k) :
    ReducibleIn G H (k + if isOdd then 1 else 0) :=
  ReducibleIn.step hM (hred.of_iso_left e)

/-! ### Example 2.8: The 13-Vertex Tree Reducing to `P_6` -/

private def exampleEdges : List (Fin 13 × Fin 13) :=
  [(0, 7), (0, 1), (1, 2), (1, 3), (0, 4), (4, 5), (4, 6),
   (7, 8), (8, 9), (8, 10), (7, 11), (11, 12)]

private def exampleAdjBool (i j : Fin 13) : Bool :=
  exampleEdges.any fun e => (e.1 == i && e.2 == j) || (e.1 == j && e.2 == i)

/-- The 13-vertex tree of **Example 2.8** (with vertices `0..12` corresponding to nodes `1..13`
in the paper's diagram). -/
def exampleGraph : SimpleGraph (Fin 13) where
  Adj i j := exampleAdjBool i j = true
  symm := ⟨fun i j h => by revert i j h; decide⟩
  loopless := ⟨fun i h => by revert i h; decide⟩

private instance instDecidableRelExampleGraphAdj : DecidableRel exampleGraph.Adj :=
  fun i j => inferInstanceAs (Decidable (exampleAdjBool i j = true))

/-- The 13-vertex graph of **Example 2.8** is a tree. -/
theorem exampleGraph_isTree : exampleGraph.IsTree := by
  have hreach : ∀ v : Fin 13, exampleGraph.Reachable 0 v := by
    have h07 : exampleGraph.Adj 0 7 := by decide
    have h01 : exampleGraph.Adj 0 1 := by decide
    have h12 : exampleGraph.Adj 1 2 := by decide
    have h13 : exampleGraph.Adj 1 3 := by decide
    have h04 : exampleGraph.Adj 0 4 := by decide
    have h45 : exampleGraph.Adj 4 5 := by decide
    have h46 : exampleGraph.Adj 4 6 := by decide
    have h78 : exampleGraph.Adj 7 8 := by decide
    have h89 : exampleGraph.Adj 8 9 := by decide
    have h8a : exampleGraph.Adj 8 10 := by decide
    have h7b : exampleGraph.Adj 7 11 := by decide
    have hbc : exampleGraph.Adj 11 12 := by decide
    intro v
    fin_cases v
    · exact Reachable.rfl
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.trans h13.reachable
    · exact h04.reachable
    · exact h04.reachable.trans h45.reachable
    · exact h04.reachable.trans h46.reachable
    · exact h07.reachable
    · exact h07.reachable.trans h78.reachable
    · exact (h07.reachable.trans h78.reachable).trans h89.reachable
    · exact (h07.reachable.trans h78.reachable).trans h8a.reachable
    · exact h07.reachable.trans h7b.reachable
    · exact (h07.reachable.trans h7b.reachable).trans hbc.reachable
  exact isTree_of_connected_and_card_edgeFinset exampleGraph
    (Connected.mk fun u v => (hreach u).symm.trans (hreach v)) (by decide)

private def exampleS0 : Finset (Fin 13) := Finset.univ
private def exampleS1 : Finset (Fin 13) := {0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12}
private def exampleS2 : Finset (Fin 13) := {0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12}
private def exampleS3 : Finset (Fin 13) := {0, 1, 2, 4, 6, 7, 8, 9, 11, 12}
private def exampleS4 : Finset (Fin 13) := {0, 1, 2, 7, 8, 9, 11, 12}
private def exampleS5 : Finset (Fin 13) := {0, 1, 2, 7, 8, 9}

private lemma exampleStep5 :
    ReducibleIn (exampleGraph.induce (exampleS5 : Set (Fin 13))) (pathGraph 6) 0 := by
  let pVerts : Fin 6 → ↑(exampleS5 : Set (Fin 13)) := fun i =>
    match i with
    | 0 => ⟨2, by decide⟩
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨0, by decide⟩
    | 3 => ⟨7, by decide⟩
    | 4 => ⟨8, by decide⟩
    | 5 => ⟨9, by decide⟩
  have hp_bij : Function.Bijective pVerts := by
    refine ⟨by decide, fun x => ?_⟩
    rcases x with ⟨v, hv⟩
    fin_cases v <;> simp [exampleS5] at hv
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
  have e₅ : exampleGraph.induce (exampleS5 : Set (Fin 13)) ≃g pathGraph 6 :=
    SimpleGraph.Iso.symm
      { toEquiv := Equiv.ofBijective pVerts hp_bij
        map_rel_iff' := by
          intro a b
          change exampleGraph.Adj (pVerts a).1 (pVerts b).1 ↔ (pathGraph 6).Adj a b
          fin_cases a <;> fin_cases b <;> decide }
  exact ReducibleIn.of_iso ⟨e₅⟩

private lemma exampleStep4 :
    ReducibleIn (exampleGraph.induce (exampleS4 : Set (Fin 13))) (pathGraph 6) 1 := by
  let G₄ := exampleGraph.induce (exampleS4 : Set (Fin 13))
  let P₄₀ := pureBranchLen2 G₄ ⟨7, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let P₄₁ := pureBranchLen2 G₄ ⟨7, by decide⟩ ⟨11, by decide⟩ ⟨12, by decide⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let P₄₂ := pureBranchLen3 G₄ ⟨7, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hM₄ : MoveStep G₄ P₄₁.tailVertsᶜ true :=
    moveStep_sameType_singleton 2 (Or.inr rfl) P₄₀ P₄₁
      (fun h => absurd (congrArg PureBranch.leaf h) (by decide)) rfl rfl
      (pureBranch_eq_of_three_firstVertices (by decide) P₄₀ P₄₁ P₄₂ rfl rfl rfl (by decide))
      (by decide)
  have e₄ : G₄.induce P₄₁.tailVertsᶜ ≃g exampleGraph.induce (exampleS5 : Set (Fin 13)) :=
    induceFinsetSubsetIso exampleGraph exampleS4 exampleS5 _ (fun ⟨v, hv⟩ => by
      dsimp only [P₄₁]
      rw [Set.mem_compl_iff, pureBranchLen2_tailVerts]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq]
      fin_cases v <;> simp [exampleS4, exampleS5] at hv ⊢) (by decide)
  exact reducibleIn_of_moveStep_iso hM₄ e₄ exampleStep5

private lemma exampleStep3 :
    ReducibleIn (exampleGraph.induce (exampleS3 : Set (Fin 13))) (pathGraph 6) 2 := by
  let G₃ := exampleGraph.induce (exampleS3 : Set (Fin 13))
  let P₃₀ := pureBranchLen2 G₃ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let P₃₁ := pureBranchLen2 G₃ ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨6, by decide⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let v7 : ↑(exampleS3 : Set (Fin 13)) := ⟨7, by decide⟩
  have hM₃ : MoveStep G₃ P₃₁.tailVertsᶜ true :=
    moveStep_sameType_singleton 2 (Or.inr rfl) P₃₀ P₃₁
      (fun h => absurd (congrArg PureBranch.leaf h) (by decide)) rfl rfl
      (fun P _ => pureBranch_eq_of_deg_gt_two_third v7 (by decide) P₃₀ P₃₁ rfl rfl (by decide) P)
      (by decide)
  have e₃ : G₃.induce P₃₁.tailVertsᶜ ≃g exampleGraph.induce (exampleS4 : Set (Fin 13)) :=
    induceFinsetSubsetIso exampleGraph exampleS3 exampleS4 _ (fun ⟨v, hv⟩ => by
      dsimp only [P₃₁]
      rw [Set.mem_compl_iff, pureBranchLen2_tailVerts]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq]
      fin_cases v <;> simp [exampleS3, exampleS4] at hv ⊢) (by decide)
  exact reducibleIn_of_moveStep_iso hM₃ e₃ exampleStep4

private lemma exampleStep2 :
    ReducibleIn (exampleGraph.induce (exampleS2 : Set (Fin 13))) (pathGraph 6) 2 := by
  let G₂ := exampleGraph.induce (exampleS2 : Set (Fin 13))
  let P₂₀ := pureBranchLen1 G₂ ⟨8, by decide⟩ ⟨9, by decide⟩
    (by decide) (by decide) (by decide)
  let P₂₁ := pureBranchLen1 G₂ ⟨8, by decide⟩ ⟨10, by decide⟩
    (by decide) (by decide) (by decide)
  let v7 : ↑(exampleS2 : Set (Fin 13)) := ⟨7, by decide⟩
  have hM₂ : MoveStep G₂ P₂₁.tailVertsᶜ false :=
    moveStep_sameType_singleton 1 (Or.inl rfl) P₂₀ P₂₁
      (fun h => absurd (congrArg PureBranch.leaf h) (by decide)) rfl rfl
      (fun P _ => pureBranch_eq_of_deg_gt_two_third v7 (by decide) P₂₀ P₂₁ rfl rfl (by decide) P)
      (by decide)
  have e₂ : G₂.induce P₂₁.tailVertsᶜ ≃g exampleGraph.induce (exampleS3 : Set (Fin 13)) :=
    induceFinsetSubsetIso exampleGraph exampleS2 exampleS3 _ (fun ⟨v, hv⟩ => by
      dsimp only [P₂₁]
      rw [Set.mem_compl_iff, pureBranchLen1_tailVerts]
      simp only [Set.mem_singleton_iff, Subtype.mk.injEq]
      fin_cases v <;> simp [exampleS2, exampleS3] at hv ⊢) (by decide)
  exact reducibleIn_of_moveStep_iso hM₂ e₂ exampleStep3

private lemma exampleStep1 :
    ReducibleIn (exampleGraph.induce (exampleS1 : Set (Fin 13))) (pathGraph 6) 2 := by
  let G₁ := exampleGraph.induce (exampleS1 : Set (Fin 13))
  let P₁₀ := pureBranchLen1 G₁ ⟨4, by decide⟩ ⟨6, by decide⟩
    (by decide) (by decide) (by decide)
  let P₁₁ := pureBranchLen1 G₁ ⟨4, by decide⟩ ⟨5, by decide⟩
    (by decide) (by decide) (by decide)
  let v0 : ↑(exampleS1 : Set (Fin 13)) := ⟨0, by decide⟩
  have hM₁ : MoveStep G₁ P₁₁.tailVertsᶜ false :=
    moveStep_sameType_singleton 1 (Or.inl rfl) P₁₀ P₁₁
      (fun h => absurd (congrArg PureBranch.leaf h) (by decide)) rfl rfl
      (fun P _ => pureBranch_eq_of_deg_gt_two_third v0 (by decide) P₁₀ P₁₁ rfl rfl (by decide) P)
      (by decide)
  have e₁ : G₁.induce P₁₁.tailVertsᶜ ≃g exampleGraph.induce (exampleS2 : Set (Fin 13)) :=
    induceFinsetSubsetIso exampleGraph exampleS1 exampleS2 _ (fun ⟨v, hv⟩ => by
      dsimp only [P₁₁]
      rw [Set.mem_compl_iff, pureBranchLen1_tailVerts]
      simp only [Set.mem_singleton_iff, Subtype.mk.injEq]
      fin_cases v <;> simp [exampleS1, exampleS2] at hv ⊢) (by decide)
  exact reducibleIn_of_moveStep_iso hM₁ e₁ exampleStep2

private lemma exampleStep0 :
    ReducibleIn (exampleGraph.induce (exampleS0 : Set (Fin 13))) (pathGraph 6) 2 := by
  let G₀ := exampleGraph.induce (exampleS0 : Set (Fin 13))
  let P₀₀ := pureBranchLen1 G₀ ⟨1, by decide⟩ ⟨2, by decide⟩
    (by decide) (by decide) (by decide)
  let P₀₁ := pureBranchLen1 G₀ ⟨1, by decide⟩ ⟨3, by decide⟩
    (by decide) (by decide) (by decide)
  let v0 : ↑(exampleS0 : Set (Fin 13)) := ⟨0, by decide⟩
  have hM₀ : MoveStep G₀ P₀₁.tailVertsᶜ false :=
    moveStep_sameType_singleton 1 (Or.inl rfl) P₀₀ P₀₁
      (fun h => absurd (congrArg PureBranch.leaf h) (by decide)) rfl rfl
      (fun P _ => pureBranch_eq_of_deg_gt_two_third v0 (by decide) P₀₀ P₀₁ rfl rfl (by decide) P)
      (by decide)
  have e₀ : G₀.induce P₀₁.tailVertsᶜ ≃g exampleGraph.induce (exampleS1 : Set (Fin 13)) :=
    induceFinsetSubsetIso exampleGraph exampleS0 exampleS1 _ (fun ⟨v, hv⟩ => by
      dsimp only [P₀₁]
      rw [Set.mem_compl_iff, pureBranchLen1_tailVerts]
      simp only [Set.mem_singleton_iff, Subtype.mk.injEq]
      fin_cases v <;> simp [exampleS0, exampleS1] at hv ⊢) (by decide)
  exact reducibleIn_of_moveStep_iso hM₀ e₀ exampleStep1

/-- **Example 2.8**: `exampleGraph` reduces to `P_6` via 3 even moves and 2 odd moves (total
`2` odd moves). -/
theorem exampleGraph_reducibleIn_pathGraph_six :
    ReducibleIn exampleGraph (pathGraph 6) 2 := by
  have eTop : exampleGraph ≃g exampleGraph.induce (exampleS0 : Set (Fin 13)) :=
    { toEquiv :=
        { toFun := fun v => ⟨v, Finset.mem_univ v⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  exact exampleStep0.of_iso_left eTop

/-- **Example 2.8**: `I(exampleGraph; -1) = 1`, deduced from Theorem 1.4. -/
theorem exampleGraph_eval_neg_one :
    exampleGraph.independencePolynomial.eval (-1) = 1 :=
  (thm_pm1_one exampleGraph_isTree).mpr
    (Or.inl ⟨6, 2, by omega, Or.inr rfl, ⟨1, rfl⟩, exampleGraph_reducibleIn_pathGraph_six⟩)

/-! ### Non-Vacuity Witnesses for `I(G; -1) = 0` and `I(G; -1) = -1` -/

private def contractibleTreeAdjBool (i j : Fin 5) : Bool :=
  [(0, 1), (0, 2), (2, 3), (0, 4)].any fun e =>
    (e.1 == i && e.2 == j) || (e.1 == j && e.2 == i)

/-- A 5-vertex non-path tree with branching point `0`, a type-1 branch `0-1`, a type-2 branch
`0-2-3`, and a third branch `0-4`. -/
def contractibleTree : SimpleGraph (Fin 5) where
  Adj i j := contractibleTreeAdjBool i j = true
  symm := ⟨fun i j h => by revert i j h; decide⟩
  loopless := ⟨fun i h => by revert i h; decide⟩

private instance instDecidableRelContractibleTreeAdj : DecidableRel contractibleTree.Adj :=
  fun i j => inferInstanceAs (Decidable (contractibleTreeAdjBool i j = true))

/-- `contractibleTree` is a tree. -/
theorem contractibleTree_isTree : contractibleTree.IsTree := by
  have hreach : ∀ v : Fin 5, contractibleTree.Reachable 0 v := by
    have h01 : contractibleTree.Adj 0 1 := by decide
    have h02 : contractibleTree.Adj 0 2 := by decide
    have h23 : contractibleTree.Adj 2 3 := by decide
    have h04 : contractibleTree.Adj 0 4 := by decide
    intro v
    fin_cases v
    · exact Reachable.rfl
    · exact h01.reachable
    · exact h02.reachable
    · exact h02.reachable.trans h23.reachable
    · exact h04.reachable
  exact isTree_of_connected_and_card_edgeFinset contractibleTree
    (Connected.mk fun u v => (hreach u).symm.trans (hreach v)) (by decide)

/-- Non-path contractible witness: `contractibleTree` reduces to `P_4` via Move 1, hence has
contractible independence complex and `I(contractibleTree; -1) = 0`. -/
theorem contractibleTree_contractible_and_eval_zero :
    ContractibleSpace (AbstractSimplicialComplex.Realization (indepComplex contractibleTree)) ∧
      contractibleTree.independencePolynomial.eval (-1) = 0 := by
  let P := pureBranchLen1 contractibleTree 0 1 (by decide) (by decide) (by decide)
  let Q := pureBranchLen2 contractibleTree 0 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hM : MoveStep contractibleTree (insert 0 (P.tailVerts ∪ Q.tailVerts)) false :=
    MoveStep.mix12 0 P Q rfl rfl
  have hne : P ≠ Q := by
    intro h
    have := congrArg PureBranch.length h
    exact absurd this (by decide)
  have hred : Reducible contractibleTree (pathGraph 4) :=
    Reducible.step hM (Reducible.of_iso (P.iso_pathGraph_union hne))
  exact ⟨(thm_contractible contractibleTree_isTree).mpr ⟨4, by omega, by decide, hred⟩,
    (eval_neg_one_eq_zero_iff_reducible contractibleTree_isTree).mpr
      ⟨4, by omega, by decide, hred⟩⟩

private def starTreeAdjBool (i j : Fin 4) : Bool :=
  [(0, 1), (0, 2), (0, 3)].any fun e =>
    (e.1 == i && e.2 == j) || (e.1 == j && e.2 == i)

/-- The 4-vertex star tree `K_{1,3}` with branching point `0` and leaves `1, 2, 3`. -/
def starTree : SimpleGraph (Fin 4) where
  Adj i j := starTreeAdjBool i j = true
  symm := ⟨fun i j h => by revert i j h; decide⟩
  loopless := ⟨fun i h => by revert i h; decide⟩

private instance instDecidableRelStarTreeAdj : DecidableRel starTree.Adj :=
  fun i j => inferInstanceAs (Decidable (starTreeAdjBool i j = true))

/-- `starTree` is a tree. -/
theorem starTree_isTree : starTree.IsTree := by
  have hreach : ∀ v : Fin 4, starTree.Reachable 0 v := by
    have h01 : starTree.Adj 0 1 := by decide
    have h02 : starTree.Adj 0 2 := by decide
    have h03 : starTree.Adj 0 3 := by decide
    intro v
    fin_cases v
    · exact Reachable.rfl
    · exact h01.reachable
    · exact h02.reachable
    · exact h03.reachable
  exact isTree_of_connected_and_card_edgeFinset starTree
    (Connected.mk fun u v => (hreach u).symm.trans (hreach v)) (by decide)

/-- Non-path `-1` witness: `starTree` reduces to `P_2` via 0 odd moves, hence
`I(starTree; -1) = -1` and its independence complex is not contractible. -/
theorem starTree_eval_neg_one_and_not_contractible :
    starTree.independencePolynomial.eval (-1) = -1 ∧
      ¬ ContractibleSpace (AbstractSimplicialComplex.Realization (indepComplex starTree)) := by
  classical
  let P₀ := pureBranchLen1 starTree 0 1 (by decide) (by decide) (by decide)
  let P₁ := pureBranchLen1 starTree 0 2 (by decide) (by decide) (by decide)
  let P₂ := pureBranchLen1 starTree 0 3 (by decide) (by decide) (by decide)
  let R : Finset (PureBranch starTree 0) := {P₁, P₂}
  have hP₀ : P₀ ∉ R := by
    simp only [R, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> exact absurd (congrArg PureBranch.leaf h) (by decide)
  have hmax : ∀ P : PureBranch starTree 0, P.branchType = 1 → P = P₀ ∨ P ∈ R := by
    intro P _
    have hadj : starTree.Adj 0 P.firstVertex := P.adj_firstVertex
    have hN : ∀ x : Fin 4, starTree.Adj 0 x → x = 1 ∨ x = 2 ∨ x = 3 := by decide
    rcases hN P.firstVertex hadj with hv | hv | hv
    · exact Or.inl (PureBranch.eq_of_firstVertex_eq hv)
    · exact Or.inr (Finset.mem_insert.mpr (Or.inl (PureBranch.eq_of_firstVertex_eq hv)))
    · exact Or.inr (Finset.mem_insert.mpr (Or.inr
        (Finset.mem_singleton.mpr (PureBranch.eq_of_firstVertex_eq hv))))
  have hM : MoveStep starTree (⋃ P ∈ R, P.tailVerts)ᶜ false := by
    have h := MoveStep.sameType 0 1 (Or.inl rfl) P₀ R (Finset.insert_nonempty _ _) hP₀ rfl
      (by intro P hP; simp only [R, Finset.mem_insert, Finset.mem_singleton] at hP
          rcases hP with rfl | rfl <;> rfl) hmax
    have hfilt : (R.filter fun P => if (1 : ℕ) = 1 then P.length % 6 = 4 else P.length % 6 = 2) =
        ∅ := by
      ext P
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hP
      simp only [R, Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl <;> decide
    have hodd :
        decide (Odd (R.filter fun P =>
          if (1 : ℕ) = 1 then P.length % 6 = 4 else P.length % 6 = 2).card) = false := by
      rw [hfilt]; decide
    rwa [hodd] at h
  have hmem0 : (0 : Fin 4) ∈ (⋃ P ∈ R, P.tailVerts)ᶜ := by
    simp only [R, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton,
      not_exists]
    rintro P (rfl | rfl) h0
    · dsimp only [P₁] at h0; rw [pureBranchLen1_tailVerts] at h0; exact absurd h0 (by decide)
    · dsimp only [P₂] at h0; rw [pureBranchLen1_tailVerts] at h0; exact absurd h0 (by decide)
  have hmem1 : (1 : Fin 4) ∈ (⋃ P ∈ R, P.tailVerts)ᶜ := by
    simp only [R, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton,
      not_exists]
    rintro P (rfl | rfl) h1
    · dsimp only [P₁] at h1; rw [pureBranchLen1_tailVerts] at h1; exact absurd h1 (by decide)
    · dsimp only [P₂] at h1; rw [pureBranchLen1_tailVerts] at h1; exact absurd h1 (by decide)
  let f : Fin 2 → ↑(⋃ P ∈ R, P.tailVerts)ᶜ := fun i =>
    match i with
    | 0 => ⟨0, hmem0⟩
    | 1 => ⟨1, hmem1⟩
  have hf_val : ∀ i : Fin 2, (f i).1 = ⟨i.1, by omega⟩ := fun i => by fin_cases i <;> rfl
  have hbij : Function.Bijective f := by
    refine ⟨fun a b h => Fin.ext (by
        have hv : (f a).1 = (f b).1 := congrArg Subtype.val h
        rw [hf_val, hf_val] at hv
        exact congrArg (Fin.val (n := 4)) hv),
      fun ⟨v, hv⟩ => ?_⟩
    fin_cases v
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exfalso
      simp only [R, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton,
        not_exists] at hv
      exact hv P₁ (Or.inl rfl) (by dsimp only [P₁]; rw [pureBranchLen1_tailVerts]; rfl)
    · exfalso
      simp only [R, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton,
        not_exists] at hv
      exact hv P₂ (Or.inr rfl) (by dsimp only [P₂]; rw [pureBranchLen1_tailVerts]; rfl)
  have e : starTree.induce (⋃ P ∈ R, P.tailVerts)ᶜ ≃g pathGraph 2 :=
    SimpleGraph.Iso.symm
      { toEquiv := Equiv.ofBijective f hbij
        map_rel_iff' := by
          intro a b
          change starTree.Adj (f a).1 (f b).1 ↔ (pathGraph 2).Adj a b
          rw [hf_val a, hf_val b]
          fin_cases a <;> fin_cases b <;> decide }
  have hred : ReducibleIn starTree (pathGraph 2) 0 :=
    ReducibleIn.step hM (ReducibleIn.of_iso ⟨e⟩)
  have hm1 : starTree.independencePolynomial.eval (-1) = -1 :=
    (thm_pm1_neg_one starTree_isTree).mpr
      (Or.inr ⟨2, 0, by omega, Or.inl rfl, ⟨0, rfl⟩, hred⟩)
  refine ⟨hm1, fun hc => ?_⟩
  have h0 := (starTree_isTree.isAcyclic.contractibleSpace_realization_rIndepAbstractComplex_iff).mp
    hc
  omega

end

end Papers.arxiv_2604_10269
