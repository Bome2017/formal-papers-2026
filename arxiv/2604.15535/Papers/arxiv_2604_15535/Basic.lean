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

public import PaperLib.GroupTheory.Semigroup.ZeroDivisor

/-!
# Basic Clique-Complement Identities for Uniquely Complemented Zero-Divisor Graphs

First stage of the structure analysis for commutative semigroups with zero `S` whose
zero-divisor graph `G(S) = Semigroup.zeroDivisorGraph S` satisfies `HasUniqueComplement` and
has clique number `n ≥ 3`:

1. Extraction of an `n`-clique `a : Fin n ↪ Semigroup.nonZeroZeroDivisors S` from
   `cliqueNum = n ≥ 3`, induced clique `K_n`, and `|N(a i)| ≥ n`.
2. **General `n`-clique complement theorem**: for any `n`-clique `c` and any choice of
   orthogonal partners `b' i` with `c i ⊥ b' i`, edges inside `c` fail orthogonality
   (`¬ IsOrthogonal (c i) (c j)`), `b' i` is distinct from and non-adjacent to `c j` (`i ≠ j`),
   the partners `b' i` form an independent set (`¬ Adj (b' i) (b' j)`), induce `I_n`, and every
   `b' i` has singleton neighborhood `neighborSet (b' i) = {c i}` (degree `1`).
3. **Algebraic identities on `b i = huniq.complement (a i)`**: absorption `a i * b j = a i`
   (`i ≠ j`), idempotence `b i * b i = b i`, full annihilation `∏ i, b i = 0`, product formula
   `a i = ∏ r ≠ i, b r`, idempotence `a i * a i = a i`, and product helpers over nonempty
   `Finset (Fin n)` index sets.

## Main declarations

- `Papers.arxiv_2604_15535.exists_nClique_zeroDivisorGraph`
- `Papers.arxiv_2604_15535.nClique_not_isOrthogonal`
- `Papers.arxiv_2604_15535.nClique_induce_iso_top`
- `Papers.arxiv_2604_15535.nClique_complement_ne_and_not_adj`
- `Papers.arxiv_2604_15535.nClique_complement_independent`
- `Papers.arxiv_2604_15535.nClique_complement_induce_iso_bot`
- `Papers.arxiv_2604_15535.enatCard_neighborSet_clique_ge`
- `Papers.arxiv_2604_15535.neighborSet_complement_of_nClique`
- `Papers.arxiv_2604_15535.nClique_mul_complement_eq_self`
- `Papers.arxiv_2604_15535.complement_mul_self_of_nClique`
- `Papers.arxiv_2604_15535.finsetProd_univ_complement_eq_zero`
- `Papers.arxiv_2604_15535.finsetProd_erase_complement_eq_clique`
- `Papers.arxiv_2604_15535.nClique_mul_self_eq_self`
- `Papers.arxiv_2604_15535.finsetProd_complement_eq_zero_iff`
- `Papers.arxiv_2604_15535.finsetProd_complement_mem_nonZeroZeroDivisors`

## Source correspondence

`Proof_of_-_Conjucture_3_17_April-2026.tex` (compiled lines 1–963):
- Section 2, Observations `(1)–(4)` and Equations `(A)–(B)`:
  `Papers.arxiv_2604_15535.nClique_not_isOrthogonal`,
  `Papers.arxiv_2604_15535.nClique_induce_iso_top`,
  `Papers.arxiv_2604_15535.nClique_complement_ne_and_not_adj`,
  `Papers.arxiv_2604_15535.nClique_complement_independent`,
  `Papers.arxiv_2604_15535.nClique_complement_induce_iso_bot`,
  `Papers.arxiv_2604_15535.enatCard_neighborSet_clique_ge`,
  `Papers.arxiv_2604_15535.neighborSet_complement_of_nClique`.
- Section 2, Observations `(5)–(6)` and Equations `(C)–(F)`:
  `Papers.arxiv_2604_15535.nClique_mul_complement_eq_self`,
  `Papers.arxiv_2604_15535.complement_mul_self_of_nClique`,
  `Papers.arxiv_2604_15535.finsetProd_univ_complement_eq_zero`,
  `Papers.arxiv_2604_15535.finsetProd_erase_complement_eq_clique`,
  `Papers.arxiv_2604_15535.nClique_mul_self_eq_self`.
-/

public section

namespace Papers.arxiv_2604_15535

section CliquePrelims

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_ne_fin {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ∃ j : Fin n, j ≠ i := by
  by_cases hi0 : i = ⟨0, by omega⟩
  · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
    have hv : (1 : ℕ) = 0 := congrArg Fin.val (h.trans hi0)
    omega
  · exact ⟨⟨0, by omega⟩, fun h ↦ hi0 h.symm⟩

private lemma exists_third_fin {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  have hcard : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have hle : ({i, j} : Finset (Fin n)).card ≤ 2 :=
      (Finset.card_insert_le i {j}).trans (by simp)
    simpa only [Finset.card_fin] using lt_of_le_of_lt hle (by omega)
  obtain ⟨k, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hk
  exact ⟨k, hk.1, hk.2⟩

private lemma exists_nmem_clique_not_adj {n : ℕ}
    (hclique : G.cliqueNum = n) (hn : 1 ≤ n)
    (c : Fin n ↪ V) (hc : G.IsClique (Set.range c))
    {w : V} (hw : w ∉ Set.range c) :
    ∃ k : Fin n, ¬ G.Adj w (c k) := by
  classical
  by_contra hall
  push Not at hall
  let t : Finset V := insert w (Finset.univ.image c)
  have hw_img : w ∉ Finset.univ.image c := fun hmem ↦ by
    rw [Finset.mem_image] at hmem
    obtain ⟨k, _, rfl⟩ := hmem
    exact hw ⟨k, rfl⟩
  have ht_card : t.card = n + 1 := by
    dsimp [t]
    rw [Finset.card_insert_of_notMem hw_img, Finset.card_image_of_injective _ c.injective,
      Finset.card_fin]
  have ht_clique : G.IsClique (t : Set V) := by
    intro u hu v hv huv
    simp only [t, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range] at hu hv
    rcases hu with rfl | ⟨i, rfl⟩
    · rcases hv with rfl | ⟨j, rfl⟩
      · exact absurd rfl huv
      · exact hall j
    · rcases hv with rfl | ⟨j, rfl⟩
      · exact (hall i).symm
      · exact hc ⟨i, rfl⟩ ⟨j, rfl⟩ huv
  have hne : G.cliqueNum ≠ 0 := by omega
  have hle := ht_clique.card_le_cliqueNum_of_ne_zero hne
  rw [ht_card, hclique] at hle
  omega

private lemma exists_erase_clique_not_adj_or {n : ℕ}
    (hclique : G.cliqueNum = n) (hn : 1 ≤ n)
    (c : Fin n ↪ V) (hc : G.IsClique (Set.range c))
    (i : Fin n) {w₁ w₂ : V} (hw12 : w₁ ≠ w₂)
    (hw1 : w₁ ∉ Set.range c) (hw2 : w₂ ∉ Set.range c) (hadj : G.Adj w₁ w₂) :
    (∃ k : Fin n, k ≠ i ∧ ¬ G.Adj w₁ (c k)) ∨ (∃ k : Fin n, k ≠ i ∧ ¬ G.Adj w₂ (c k)) := by
  classical
  by_contra hnone
  push Not at hnone
  let s0 : Finset V := (Finset.univ.erase i).image c
  let t : Finset V := insert w₁ (insert w₂ s0)
  have hw1_s0 : w₁ ∉ s0 := fun hmem ↦ by
    rw [Finset.mem_image] at hmem
    obtain ⟨k, _, rfl⟩ := hmem
    exact hw1 ⟨k, rfl⟩
  have hw2_s0 : w₂ ∉ s0 := fun hmem ↦ by
    rw [Finset.mem_image] at hmem
    obtain ⟨k, _, rfl⟩ := hmem
    exact hw2 ⟨k, rfl⟩
  have hw1_ins : w₁ ∉ insert w₂ s0 := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hw12, hw1_s0⟩
  have hs0_card : s0.card = n - 1 := by
    dsimp [s0]
    rw [Finset.card_image_of_injective _ c.injective, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin]
  have ht_card : t.card = n + 1 := by
    dsimp [t]
    rw [Finset.card_insert_of_notMem hw1_ins, Finset.card_insert_of_notMem hw2_s0, hs0_card]
    omega
  have ht_clique : G.IsClique (t : Set V) := by
    intro u hu v hv huv
    simp only [t, s0, Finset.coe_insert, Finset.coe_image, Finset.coe_erase, Finset.coe_univ,
      Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
      true_and] at hu hv
    rcases hu with rfl | rfl | ⟨k₁, hk₁, rfl⟩
    · rcases hv with rfl | rfl | ⟨k₂, hk₂, rfl⟩
      · exact absurd rfl huv
      · exact hadj
      · exact hnone.1 k₂ hk₂
    · rcases hv with rfl | rfl | ⟨k₂, hk₂, rfl⟩
      · exact hadj.symm
      · exact absurd rfl huv
      · exact hnone.2 k₂ hk₂
    · rcases hv with rfl | rfl | ⟨k₂, hk₂, rfl⟩
      · exact (hnone.1 k₁ hk₁).symm
      · exact (hnone.2 k₁ hk₁).symm
      · exact hc ⟨k₁, rfl⟩ ⟨k₂, rfl⟩ huv
  have hne : G.cliqueNum ≠ 0 := by omega
  have hle := ht_clique.card_le_cliqueNum_of_ne_zero hne
  rw [ht_card, hclique] at hle
  omega

end CliquePrelims

section CliqueAndComplements

variable {S : Type*} [SemigroupWithZero S] [IsMulCommutative S]

/-- Extract an `n`-clique embedding into `Semigroup.nonZeroZeroDivisors S` from `cliqueNum = n`. -/
theorem exists_nClique_zeroDivisorGraph {n : ℕ}
    (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) :
    ∃ a : Fin n ↪ Semigroup.nonZeroZeroDivisors S,
      (Semigroup.zeroDivisorGraph S).IsClique (Set.range a) := by
  classical
  obtain ⟨s, hs⟩ := (Semigroup.zeroDivisorGraph S).exists_isNClique_cliqueNum
  rw [hclique] at hs
  have hcard : Fintype.card s = n := by simpa only [Fintype.card_coe] using hs.card_eq
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let a : Fin n ↪ Semigroup.nonZeroZeroDivisors S :=
    e.toEmbedding.trans (Function.Embedding.subtype _)
  have ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a) := by
    intro x hx y hy hxy
    rcases hx with ⟨i, rfl⟩
    rcases hy with ⟨j, rfl⟩
    exact hs.isClique (e i).2 (e j).2 hxy
  exact ⟨a, ha⟩

/-- In an `n`-clique with `n ≥ 3`, distinct clique vertices lie on a triangle and are not
orthogonal. -/
theorem nClique_not_isOrthogonal {n : ℕ} (hn : 3 ≤ n)
    (c : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (hc : (Semigroup.zeroDivisorGraph S).IsClique (Set.range c))
    (i j : Fin n) :
    ¬ (Semigroup.zeroDivisorGraph S).IsOrthogonal (c i) (c j) := by
  intro ho
  obtain ⟨k, hki, hkj⟩ := exists_third_fin hn i j
  have hcik : (Semigroup.zeroDivisorGraph S).Adj (c i) (c k) :=
    hc ⟨i, rfl⟩ ⟨k, rfl⟩ (c.injective.ne hki.symm)
  have hcjk : (Semigroup.zeroDivisorGraph S).Adj (c j) (c k) :=
    hc ⟨j, rfl⟩ ⟨k, rfl⟩ (c.injective.ne hkj.symm)
  exact ho.2 (c k) ⟨hcik, hcjk⟩

/-- An `n`-clique `c` induces a complete graph `K_n` inside `Semigroup.zeroDivisorGraph S`. -/
noncomputable def nClique_induce_iso_top {n : ℕ}
    (c : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (hc : (Semigroup.zeroDivisorGraph S).IsClique (Set.range c)) :
    (Semigroup.zeroDivisorGraph S).induce (Set.range c) ≃g (⊤ : SimpleGraph (Fin n)) where
  toEquiv := (Equiv.ofInjective c c.injective).symm
  map_rel_iff' {u v} := by
    change (⊤ : SimpleGraph (Fin n)).Adj ((Equiv.ofInjective c c.injective).symm u)
        ((Equiv.ofInjective c c.injective).symm v) ↔
      (Semigroup.zeroDivisorGraph S).Adj u.1 v.1
    rw [SimpleGraph.top_adj]
    have hu := congrArg Subtype.val ((Equiv.ofInjective c c.injective).apply_symm_apply u)
    have hv := congrArg Subtype.val ((Equiv.ofInjective c c.injective).apply_symm_apply v)
    refine ⟨fun hne ↦ ?_, fun hadj heq ↦ hadj.ne <| Subtype.ext ?_⟩
    · rw [← hu, ← hv]
      exact hc ⟨_, rfl⟩ ⟨_, rfl⟩ (c.injective.ne hne)
    · rw [← hu, ← hv, heq]

/-- For any `n`-clique `c` (`n ≥ 3`) with complements `c i ⊥ b' i`, distinct indices satisfy
`b' i ≠ c j`, `¬ Adj (c i) (b' j)`, `(c i).1 * (b' j).1 ≠ 0`, and (with unique complements)
`b' i ≠ b' j`. -/
theorem nClique_complement_ne_and_not_adj {n : ℕ} (hn : 3 ≤ n)
    (c : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (hc : (Semigroup.zeroDivisorGraph S).IsClique (Set.range c))
    {b' : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb' : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (c i) (b' i))
    {i j : Fin n} (hij : i ≠ j) :
    b' i ≠ c j ∧ ¬ (Semigroup.zeroDivisorGraph S).Adj (c i) (b' j) ∧
      (c i).1 * (b' j).1 ≠ 0 := by
  have hne : b' i ≠ c j := fun h ↦
    nClique_not_isOrthogonal hn c hc i j (h ▸ hb' i)
  have hnadj : ¬ (Semigroup.zeroDivisorGraph S).Adj (c i) (b' j) := fun hadj ↦ by
    have hcij : (Semigroup.zeroDivisorGraph S).Adj (c i) (c j) :=
      hc ⟨i, rfl⟩ ⟨j, rfl⟩ (c.injective.ne hij)
    exact (hb' j).2 (c i) ⟨hcij.symm, hadj.symm⟩
  have hmul : (c i).1 * (b' j).1 ≠ 0 := fun hz ↦ by
    have hne_ij : c i ≠ b' j := fun h ↦
      nClique_not_isOrthogonal hn c hc j i (h ▸ hb' j)
    exact hnadj (Semigroup.zeroDivisorGraph_adj.mpr ⟨hne_ij, hz⟩)
  exact ⟨hne, hnadj, hmul⟩

/-- Under `HasUniqueComplement`, orthogonal partners `b'` of distinct clique vertices are
distinct. -/
theorem nClique_complement_injective
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (c : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    {b' : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb' : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (c i) (b' i)) :
    Function.Injective b' := by
  intro i j hij
  have hc_eq : c i = c j := (huniq (b' j)).unique (hij ▸ (hb' i).symm) (hb' j).symm
  exact c.injective hc_eq

/-- Under `HasUniqueComplement` and `n ≥ 3`, the orthogonal partners `b'` of an `n`-clique `c`
form an independent set (`¬ Adj (b' i) (b' j)` and `(b' i).1 * (b' j).1 ≠ 0` for `i ≠ j`). -/
theorem nClique_complement_independent
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hn : 3 ≤ n)
    (c : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (hc : (Semigroup.zeroDivisorGraph S).IsClique (Set.range c))
    {b' : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb' : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (c i) (b' i))
    {i j : Fin n} (hij : i ≠ j) :
    ¬ (Semigroup.zeroDivisorGraph S).Adj (b' i) (b' j) ∧ (b' i).1 * (b' j).1 ≠ 0 := by
  have hnadj : ¬ (Semigroup.zeroDivisorGraph S).Adj (b' i) (b' j) := by
    intro hadj
    by_cases htri : ∃ x : Semigroup.nonZeroZeroDivisors S,
        (Semigroup.zeroDivisorGraph S).Adj (b' i) x ∧
        (Semigroup.zeroDivisorGraph S).Adj (b' j) x
    · obtain ⟨x, hxbi, hxbj⟩ := htri
      have hx_not_c : x ∉ Set.range c := by
        rintro ⟨k, rfl⟩
        by_cases hki : k = i
        · rw [hki] at hxbj
          exact (nClique_complement_ne_and_not_adj hn c hc hb' hij).2.1 hxbj.symm
        · exact (nClique_complement_ne_and_not_adj hn c hc hb' hki).2.1 hxbi.symm
      have hx_nadj_ci : ¬ (Semigroup.zeroDivisorGraph S).Adj x (c i) := fun h ↦
        (hb' i).2 x ⟨h.symm, hxbi⟩
      have hx_ne_ci : x ≠ c i := fun h ↦ hx_not_c ⟨i, h.symm⟩
      obtain ⟨z, hz⟩ := Semigroup.exists_neighborSet_union_subset_closedNeighborSet
        hx_ne_ci hx_nadj_ci
      have hbi_z : b' i ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z :=
        hz (Or.inl hxbi.symm)
      have hbj_z : b' j ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z :=
        hz (Or.inl hxbj.symm)
      have hck_z : ∀ k : Fin n, k ≠ i →
          c k ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z := fun k hki ↦
        hz (Or.inr (hc ⟨i, rfl⟩ ⟨k, rfl⟩ (c.injective.ne hki.symm)))
      have hne_z_cj : z ≠ c j := fun h ↦ by
        rw [h, SimpleGraph.mem_closedNeighborSet] at hbi_z
        rcases hbi_z with hEq | hadj_cb
        · exact (nClique_complement_ne_and_not_adj hn c hc hb' hij).1 hEq
        · exact (nClique_complement_ne_and_not_adj hn c hc hb' hij.symm).2.1 hadj_cb
      have hne_z_bj : z ≠ b' j := fun h ↦ by
        obtain ⟨p, hpi, hpj⟩ := exists_third_fin hn i j
        have hcp := hck_z p hpi
        rw [h, SimpleGraph.mem_closedNeighborSet] at hcp
        rcases hcp with hEq | hadj_bc
        · exact (nClique_complement_ne_and_not_adj hn c hc hb' hpj.symm).1 hEq.symm
        · exact (nClique_complement_ne_and_not_adj hn c hc hb' hpj).2.1 hadj_bc.symm
      have hcj_z : (Semigroup.zeroDivisorGraph S).Adj (c j) z := by
        have hmem := hck_z j hij.symm
        rw [SimpleGraph.mem_closedNeighborSet] at hmem
        exact (hmem.resolve_left (Ne.symm hne_z_cj)).symm
      have hbj_z' : (Semigroup.zeroDivisorGraph S).Adj (b' j) z := by
        rw [SimpleGraph.mem_closedNeighborSet] at hbj_z
        exact (hbj_z.resolve_left (Ne.symm hne_z_bj)).symm
      exact (hb' j).2 z ⟨hcj_z, hbj_z'⟩
    · have ho_bibj : (Semigroup.zeroDivisorGraph S).IsOrthogonal (b' i) (b' j) :=
        ⟨hadj, fun w ⟨h₁, h₂⟩ ↦ htri ⟨w, h₁, h₂⟩⟩
      have hEq := (huniq (b' i)).unique (hb' i).symm ho_bibj
      exact (nClique_complement_ne_and_not_adj hn c hc hb' hij.symm).1 hEq.symm
  have hmul : (b' i).1 * (b' j).1 ≠ 0 := fun hz ↦
    hnadj (Semigroup.zeroDivisorGraph_adj.mpr ⟨(nClique_complement_injective huniq c hb').ne hij,
      hz⟩)
  exact ⟨hnadj, hmul⟩

/-- Under `HasUniqueComplement` and `n ≥ 3`, the orthogonal partners `b'` induce an edgeless
graph `I_n`. -/
noncomputable def nClique_complement_induce_iso_bot
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hn : 3 ≤ n)
    (c : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (hc : (Semigroup.zeroDivisorGraph S).IsClique (Set.range c))
    {b' : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb' : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (c i) (b' i)) :
    (Semigroup.zeroDivisorGraph S).induce (Set.range b') ≃g (⊥ : SimpleGraph (Fin n)) where
  toEquiv := (Equiv.ofInjective b' (nClique_complement_injective huniq c hb')).symm
  map_rel_iff' {u v} := by
    change (⊥ : SimpleGraph (Fin n)).Adj _ _ ↔ (Semigroup.zeroDivisorGraph S).Adj u.1 v.1
    rw [SimpleGraph.bot_adj, false_iff]
    intro hadj
    obtain ⟨i, hi⟩ := u.2
    obtain ⟨j, hj⟩ := v.2
    rw [← hi, ← hj] at hadj
    by_cases hij : i = j
    · subst hij
      exact hadj.ne rfl
    · exact (nClique_complement_independent huniq hn c hc hb' hij).1 hadj

/-- Every vertex `c i` of an `n`-clique (`n ≥ 3`) with complements `b'` has at least `n`
neighbors (`c j` for `j ≠ i`, together with `b' i`). -/
theorem enatCard_neighborSet_clique_ge {n : ℕ} (hn : 3 ≤ n)
    (c : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (hc : (Semigroup.zeroDivisorGraph S).IsClique (Set.range c))
    {b' : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb' : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (c i) (b' i))
    (i : Fin n) :
    (n : ℕ∞) ≤ ENat.card ((Semigroup.zeroDivisorGraph S).neighborSet (c i)) := by
  classical
  let s : Finset (Semigroup.nonZeroZeroDivisors S) :=
    insert (b' i) ((Finset.univ.erase i).image c)
  have hbi_nmem : b' i ∉ (Finset.univ.erase i).image c := by
    rw [Finset.mem_image]
    rintro ⟨j, hj, heq⟩
    exact (nClique_complement_ne_and_not_adj hn c hc hb'
      (Finset.mem_erase.mp hj).1.symm).1 heq.symm
  have hs_card : s.card = n := by
    dsimp [s]
    rw [Finset.card_insert_of_notMem hbi_nmem, Finset.card_image_of_injective _ c.injective,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    omega
  have hs_sub : (s : Set (Semigroup.nonZeroZeroDivisors S)) ⊆
      (Semigroup.zeroDivisorGraph S).neighborSet (c i) := by
    intro v hv
    simp only [s, Finset.coe_insert, Finset.coe_image, Finset.coe_erase, Finset.coe_univ,
      Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
      true_and] at hv
    rcases hv with rfl | ⟨j, hj, rfl⟩
    · exact (hb' i).adj
    · exact hc ⟨i, rfl⟩ ⟨j, rfl⟩ (c.injective.ne (Ne.symm hj))
  have hle := ENat.card_le_card_of_injective (Set.inclusion_injective hs_sub)
  simpa [hs_card] using hle

private lemma neighborSet_complement_triangle_contradiction
    {n : ℕ} (hn : 3 ≤ n)
    (c : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (hc : (Semigroup.zeroDivisorGraph S).IsClique (Set.range c))
    {b' : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb' : ∀ t : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (c t) (b' t))
    {i k : Fin n} (hki : k ≠ i)
    {w₁ : Semigroup.nonZeroZeroDivisors S}
    (hw1_bi : (Semigroup.zeroDivisorGraph S).Adj (b' i) w₁)
    (hw1_ck : ¬ (Semigroup.zeroDivisorGraph S).Adj w₁ (c k))
    (hw1_ne_ck : w₁ ≠ c k) :
    False := by
  obtain ⟨z, hz⟩ := Semigroup.exists_neighborSet_union_subset_closedNeighborSet hw1_ne_ck hw1_ck
  have hbi_z : b' i ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z :=
    hz (Or.inl hw1_bi.symm)
  have hci_z : c i ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z :=
    hz (Or.inr (hc ⟨k, rfl⟩ ⟨i, rfl⟩ (c.injective.ne hki)))
  have hbk_z : b' k ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z :=
    hz (Or.inr (hb' k).adj)
  have hne_z_ci : z ≠ c i := fun h ↦ by
    rw [h, SimpleGraph.mem_closedNeighborSet] at hbk_z
    rcases hbk_z with hEq | hadj
    · exact (nClique_complement_ne_and_not_adj hn c hc hb' hki).1 hEq
    · exact (nClique_complement_ne_and_not_adj hn c hc hb' hki.symm).2.1 hadj
  have hne_z_bi : z ≠ b' i := fun h ↦ by
    obtain ⟨j, hji, hjk⟩ := exists_third_fin hn i k
    have hcj_z : c j ∈ (Semigroup.zeroDivisorGraph S).closedNeighborSet z :=
      hz (Or.inr (hc ⟨k, rfl⟩ ⟨j, rfl⟩ (c.injective.ne hjk.symm)))
    rw [h, SimpleGraph.mem_closedNeighborSet] at hcj_z
    rcases hcj_z with hEq | hadj
    · exact (nClique_complement_ne_and_not_adj hn c hc hb' hji.symm).1 hEq.symm
    · exact (nClique_complement_ne_and_not_adj hn c hc hb' hji).2.1 hadj.symm
  rw [SimpleGraph.mem_closedNeighborSet] at hci_z hbi_z
  exact (hb' i).2 z ⟨(hci_z.resolve_left (Ne.symm hne_z_ci)).symm,
    (hbi_z.resolve_left (Ne.symm hne_z_bi)).symm⟩

/-- **General `n`-clique complement degree-one theorem**: for any `n`-clique `c` (`n ≥ 3`,
`cliqueNum = n`) and any orthogonal partners `c i ⊥ b' i`, every `b' i` has singleton
neighborhood `neighborSet (b' i) = {c i}` under `HasUniqueComplement`. -/
theorem neighborSet_complement_of_nClique
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (c : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (hc : (Semigroup.zeroDivisorGraph S).IsClique (Set.range c))
    {b' : Fin n → Semigroup.nonZeroZeroDivisors S}
    (hb' : ∀ i : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (c i) (b' i))
    (i : Fin n) :
    (Semigroup.zeroDivisorGraph S).neighborSet (b' i) = {c i} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ (Set.mem_singleton_iff.mp hx) ▸ (hb' i).adj.symm⟩
  by_contra hx_ne_ci
  have hx_bi : (Semigroup.zeroDivisorGraph S).Adj (b' i) x := hx
  have hx_not_c : x ∉ Set.range c := by
    rintro ⟨k, rfl⟩
    by_cases hki : k = i
    · exact hx_ne_ci (congrArg c hki)
    · exact (nClique_complement_ne_and_not_adj hn c hc hb' hki).2.1 hx_bi.symm
  by_cases htri : ∃ p : Semigroup.nonZeroZeroDivisors S,
      (Semigroup.zeroDivisorGraph S).Adj (b' i) p ∧
      (Semigroup.zeroDivisorGraph S).Adj x p
  · obtain ⟨p, hp_bi, hxp⟩ := htri
    have hpx_ne : x ≠ p := hxp.ne
    have hp_not_c : p ∉ Set.range c := by
      rintro ⟨k, rfl⟩
      by_cases hki : k = i
      · rw [hki] at hxp
        exact (hb' i).2 x ⟨hxp.symm, hx_bi⟩
      · exact (nClique_complement_ne_and_not_adj hn c hc hb' hki).2.1 hp_bi.symm
    rcases exists_erase_clique_not_adj_or hclique (by omega) c hc i hpx_ne hx_not_c hp_not_c hxp
        with ⟨k, hki, hx_nadj⟩ | ⟨k, hki, hp_nadj⟩
    · have hx_ne_ck : x ≠ c k := fun h ↦ hx_not_c ⟨k, h.symm⟩
      exact neighborSet_complement_triangle_contradiction hn c hc hb' hki hx_bi hx_nadj
        hx_ne_ck
    · have hp_ne_ck : p ≠ c k := fun h ↦ hp_not_c ⟨k, h.symm⟩
      exact neighborSet_complement_triangle_contradiction hn c hc hb' hki hp_bi hp_nadj
        hp_ne_ck
  · have ho : (Semigroup.zeroDivisorGraph S).IsOrthogonal (b' i) x :=
      ⟨hx_bi, fun w ⟨h₁, h₂⟩ ↦ htri ⟨w, h₁, h₂⟩⟩
    exact hx_ne_ci ((huniq (b' i)).unique ho (hb' i).symm)

end CliqueAndComplements

section AlgebraicIdentities

variable {S : Type*} [SemigroupWithZero S] [IsMulCommutative S]

/-- Clique-complement absorption: `(a i).1 * (b j).1 = (a i).1` for `i ≠ j`. -/
theorem nClique_mul_complement_eq_self
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {i j : Fin n} (hij : i ≠ j) :
    (a i).1 * (huniq.complement (a j)).1 = (a i).1 := by
  let b : Fin n → Semigroup.nonZeroZeroDivisors S := fun k ↦ huniq.complement (a k)
  have hb : ∀ k : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a k) (b k) :=
    fun k ↦ huniq.isOrthogonal_complement (a k)
  have hmul_ne : (a i).1 * (b j).1 ≠ 0 :=
    (nClique_complement_ne_and_not_adj hn a ha hb hij).2.2
  have hbi_mul0 : ((a i).1 * (b j).1) * (b i).1 = 0 := by
    have hai_bi : (a i).1 * (b i).1 = 0 := (Semigroup.zeroDivisorGraph_adj.mp (hb i).adj).2
    rw [mul_assoc, mul_comm' (b j).1 (b i).1, ← mul_assoc, hai_bi, zero_mul]
  let w : Semigroup.nonZeroZeroDivisors S :=
    ⟨(a i).1 * (b j).1, Semigroup.mem_nonZeroZeroDivisors_of_mul_eq_zero hmul_ne (b i).2.1 hbi_mul0⟩
  by_cases hw_bi : w = b i
  · have hwa : w.1 * (a j).1 = 0 := by
      dsimp only [w]
      have haj_bj : (a j).1 * (b j).1 = 0 :=
        (Semigroup.zeroDivisorGraph_adj.mp (hb j).adj).2
      rw [mul_assoc, mul_comm' (b j).1 (a j).1, haj_bj, mul_zero]
    have hbi_aj : (b i).1 * (a j).1 = 0 := (congrArg Subtype.val hw_bi).symm ▸ hwa
    exact absurd (mul_comm' (b i).1 (a j).1 ▸ hbi_aj)
      (nClique_complement_ne_and_not_adj hn a ha hb hij.symm).2.2
  · have hadj : (Semigroup.zeroDivisorGraph S).Adj (b i) w :=
      Semigroup.zeroDivisorGraph_adj.mpr ⟨Ne.symm hw_bi, mul_comm' w.1 (b i).1 ▸ hbi_mul0⟩
    have hnb : (Semigroup.zeroDivisorGraph S).neighborSet (b i) = {a i} :=
      neighborSet_complement_of_nClique huniq hclique hn a ha hb i
    have hw_mem : w ∈ ({a i} : Set (Semigroup.nonZeroZeroDivisors S)) := hnb ▸ hadj
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp hw_mem)

/-- Clique-complement idempotence: `(huniq.complement (a i)).1 * (huniq.complement (a i)).1 =
(huniq.complement (a i)).1`. -/
theorem complement_mul_self_of_nClique
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    (k : Fin n) :
    (huniq.complement (a k)).1 * (huniq.complement (a k)).1 = (huniq.complement (a k)).1 := by
  let b : Fin n → Semigroup.nonZeroZeroDivisors S := fun r ↦ huniq.complement (a r)
  have hb : ∀ r : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a r) (b r) :=
    fun r ↦ huniq.isOrthogonal_complement (a r)
  by_contra hne_sq
  obtain ⟨i₀, hi₀k⟩ := exists_ne_fin (by omega) k
  have habs : ∀ i : Fin n, i ≠ k → (a i).1 * ((b k).1 * (b k).1) = (a i).1 := fun i hik ↦ by
    rw [← mul_assoc, nClique_mul_complement_eq_self huniq hclique hn a ha hik,
      nClique_mul_complement_eq_self huniq hclique hn a ha hik]
  have hsq_ne0 : (b k).1 * (b k).1 ≠ 0 := fun hz ↦ by
    have h1 := habs i₀ hi₀k
    rw [hz, mul_zero] at h1
    exact (a i₀).2.1 h1.symm
  have hak_bk : (a k).1 * (b k).1 = 0 := (Semigroup.zeroDivisorGraph_adj.mp (hb k).adj).2
  have hsq_ak : ((b k).1 * (b k).1) * (a k).1 = 0 := by
    rw [mul_assoc, mul_comm' (b k).1 (a k).1, hak_bk, mul_zero]
  let b2 : Semigroup.nonZeroZeroDivisors S :=
    ⟨(b k).1 * (b k).1, Semigroup.mem_nonZeroZeroDivisors_of_mul_eq_zero hsq_ne0 (a k).2.1 hsq_ak⟩
  have hb2_ne_ak : b2 ≠ a k := fun hEq ↦ by
    have hval : (b k).1 * (b k).1 = (a k).1 := congrArg Subtype.val hEq
    have h1 := habs i₀ hi₀k
    rw [hval] at h1
    have hai_ak : (a i₀).1 * (a k).1 = 0 :=
      (Semigroup.zeroDivisorGraph_adj.mp (ha ⟨i₀, rfl⟩ ⟨k, rfl⟩ (a.injective.ne hi₀k))).2
    exact (a i₀).2.1 (h1.symm.trans hai_ak)
  have hb2_ne_bk : b2 ≠ b k := fun hEq ↦ hne_sq (congrArg Subtype.val hEq)
  have hadj_ak_b2 : (Semigroup.zeroDivisorGraph S).Adj (a k) b2 :=
    Semigroup.zeroDivisorGraph_adj.mpr ⟨hb2_ne_ak.symm, mul_comm' (a k).1 b2.1 ▸ hsq_ak⟩
  have hnot_orth : ¬ (Semigroup.zeroDivisorGraph S).IsOrthogonal (a k) b2 := fun ho ↦
    hb2_ne_bk ((huniq (a k)).unique ho (hb k))
  rw [SimpleGraph.isOrthogonal_iff] at hnot_orth
  push Not at hnot_orth
  obtain ⟨x, hx_ak, hx_b2⟩ := hnot_orth hadj_ak_b2
  have hxb20 : x.1 * ((b k).1 * (b k).1) = 0 :=
    (Semigroup.zeroDivisorGraph_adj.mp hx_b2.symm).2
  have hx_nadj_bk : ¬ (Semigroup.zeroDivisorGraph S).Adj x (b k) := fun h ↦
    (hb k).2 x ⟨hx_ak, h.symm⟩
  have hx_ne_bk : x ≠ b k := fun h ↦ by
    have h0 : ((b k).1 * (b k).1) * (b k).1 = 0 := by
      have hm : b2.1 * x.1 = 0 := (Semigroup.zeroDivisorGraph_adj.mp hx_b2).2
      rw [h] at hm
      exact hm
    have h3 : (a i₀).1 * (((b k).1 * (b k).1) * (b k).1) = (a i₀).1 := by
      rw [← mul_assoc, habs i₀ hi₀k, nClique_mul_complement_eq_self huniq hclique hn a ha hi₀k]
    rw [h0, mul_zero] at h3
    exact (a i₀).2.1 h3.symm
  have hxbk_ne0 : x.1 * (b k).1 ≠ 0 := fun hz ↦
    hx_nadj_bk (Semigroup.zeroDivisorGraph_adj.mpr ⟨hx_ne_bk, hz⟩)
  have hxbk_sq0 : (x.1 * (b k).1) * (b k).1 = 0 := by
    rw [mul_assoc]
    exact hxb20
  let w : Semigroup.nonZeroZeroDivisors S :=
    ⟨x.1 * (b k).1, Semigroup.mem_nonZeroZeroDivisors_of_mul_eq_zero hxbk_ne0 (b k).2.1 hxbk_sq0⟩
  by_cases hw_bk : w = b k
  · have hval : x.1 * (b k).1 = (b k).1 := congrArg Subtype.val hw_bk
    have h0 : (b k).1 * (b k).1 = 0 := by
      simpa only [← mul_assoc, hval] using hxb20
    exact hsq_ne0 h0
  · have hadj_bkw : (Semigroup.zeroDivisorGraph S).Adj (b k) w :=
      Semigroup.zeroDivisorGraph_adj.mpr ⟨Ne.symm hw_bk, mul_comm' w.1 (b k).1 ▸ hxbk_sq0⟩
    have hnb := neighborSet_complement_of_nClique huniq hclique hn a ha hb k
    have hw_eq : w = a k := Set.mem_singleton_iff.mp (hnb ▸ hadj_bkw)
    have hval : x.1 * (b k).1 = (a k).1 := congrArg Subtype.val hw_eq
    have hx_all : ∀ r : Fin n, (Semigroup.zeroDivisorGraph S).Adj x (a r) := fun r ↦ by
      by_cases hrk : r = k
      · exact hrk ▸ hx_ak.symm
      · have hxr0 : x.1 * (a r).1 = 0 := by
          have h1 := nClique_mul_complement_eq_self huniq hclique hn a ha hrk
          calc
            x.1 * (a r).1 = x.1 * ((a r).1 * (b k).1) := by rw [h1]
            _ = (x.1 * (b k).1) * (a r).1 := by
              rw [mul_comm' (a r).1 (b k).1, mul_assoc]
            _ = (a k).1 * (a r).1 := by rw [hval]
            _ = 0 := (Semigroup.zeroDivisorGraph_adj.mp
              (ha ⟨k, rfl⟩ ⟨r, rfl⟩ (a.injective.ne (Ne.symm hrk)))).2
        have hx_ne_ar : x ≠ a r := fun hxr ↦ by
          have h2 : (a r).1 * (b k).1 = (a k).1 := by rw [← hxr]; exact hval
          rw [nClique_mul_complement_eq_self huniq hclique hn a ha hrk] at h2
          exact (a.injective.ne hrk) (Subtype.ext h2)
        exact Semigroup.zeroDivisorGraph_adj.mpr ⟨hx_ne_ar, hxr0⟩
    have hx_not_a : x ∉ Set.range a := fun ⟨r, hr⟩ ↦ by
      by_cases hrk : r = k
      · rw [← hr, hrk] at hx_ak
        exact hx_ak.ne rfl
      · have h2 : (a r).1 * (b k).1 = (a k).1 := by rw [hr]; exact hval
        rw [nClique_mul_complement_eq_self huniq hclique hn a ha hrk] at h2
        exact (a.injective.ne hrk) (Subtype.ext h2)
    obtain ⟨r, hr⟩ := exists_nmem_clique_not_adj hclique (by omega) a ha hx_not_a
    exact hr (hx_all r)

/-- Full annihilation of clique complements:
`Semigroup.finsetProd (fun i ↦ (huniq.complement (a i)).1) Finset.univ huniv = 0`. -/
theorem finsetProd_univ_complement_eq_zero
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a)) :
    Semigroup.finsetProd (fun i : Fin n ↦ (huniq.complement (a i)).1)
      Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ = 0 := by
  let _ : NeZero n := ⟨by omega⟩
  let b : Fin n → S := fun i ↦ (huniq.complement (a i)).1
  by_contra hne0
  have hmul_a : ∀ i : Fin n, Semigroup.finsetProd b Finset.univ Finset.univ_nonempty * (a i).1 =
      0 := fun i ↦ by
    rw [mul_comm']
    exact Semigroup.mul_finsetProd_eq_zero_of_mem Finset.univ_nonempty (Finset.mem_univ i)
      (Semigroup.zeroDivisorGraph_adj.mp (huniq.isOrthogonal_complement (a i)).adj).2
  let x : Semigroup.nonZeroZeroDivisors S :=
    ⟨Semigroup.finsetProd b Finset.univ Finset.univ_nonempty,
      Semigroup.mem_nonZeroZeroDivisors_of_mul_eq_zero hne0 (a ⟨0, by omega⟩).2.1
        (hmul_a ⟨0, by omega⟩)⟩
  by_cases hx_a : x ∈ Set.range a
  · obtain ⟨k, hkx⟩ := hx_a
    have hbidem : b k * b k = b k := complement_mul_self_of_nClique huniq hclique hn a ha k
    have hmul_bk : x.1 * b k = x.1 :=
      Semigroup.finsetProd_mul_singleton_of_isIdempotentElem b (Finset.mem_univ k) hbidem
    have hak_bk : (a k).1 * b k = 0 :=
      (Semigroup.zeroDivisorGraph_adj.mp (huniq.isOrthogonal_complement (a k)).adj).2
    rw [← hkx, hak_bk] at hmul_bk
    exact (a k).2.1 hmul_bk.symm
  · obtain ⟨k, hk⟩ := exists_nmem_clique_not_adj hclique (by omega) a ha hx_a
    have hx_ne_ak : x ≠ a k := fun h ↦ hx_a ⟨k, h.symm⟩
    exact hk (Semigroup.zeroDivisorGraph_adj.mpr ⟨hx_ne_ak, hmul_a k⟩)

/-- Helper: `(a i).1 * finsetProd b I = 0` when `i ∈ I`. -/
theorem nClique_mul_finsetProd_complement_eq_zero_of_mem
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    {I : Finset (Fin n)} (hI : I.Nonempty) {i : Fin n} (hi : i ∈ I) :
    (a i).1 * Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) I hI = 0 :=
  Semigroup.mul_finsetProd_eq_zero_of_mem hI hi
    (Semigroup.zeroDivisorGraph_adj.mp (huniq.isOrthogonal_complement (a i)).adj).2

/-- Helper: `(a i).1 * finsetProd b I = (a i).1` when `i ∉ I`. -/
theorem nClique_mul_finsetProd_complement_eq_self_of_notMem
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {I : Finset (Fin n)} (hI : I.Nonempty) {i : Fin n} (hi : i ∉ I) :
    (a i).1 * Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) I hI = (a i).1 :=
  Semigroup.mul_finsetProd_eq_self hI fun _ hr ↦
    nClique_mul_complement_eq_self huniq hclique hn a ha fun heq ↦ hi (heq ▸ hr)

/-- Coatom product formula: `a i = ∏ r ≠ i, b r`. -/
theorem finsetProd_erase_complement_eq_clique
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    (i : Fin n) :
    Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) (Finset.univ.erase i)
      (Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        omega)) =
      (a i).1 := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨j₀, hij₀⟩ := exists_ne_fin (by omega) i
  have he : (Finset.univ.erase i).Nonempty :=
    ⟨j₀, Finset.mem_erase.mpr ⟨hij₀, Finset.mem_univ j₀⟩⟩
  let b : Fin n → S := fun r ↦ (huniq.complement (a r)).1
  let t : S := Semigroup.finsetProd b (Finset.univ.erase i) he
  have hti : (a i).1 * t = (a i).1 :=
    nClique_mul_finsetProd_complement_eq_self_of_notMem huniq hclique hn a ha he
      (Finset.notMem_erase i Finset.univ)
  have ht_ne0 : t ≠ 0 := fun hz ↦ by
    rw [hz, mul_zero] at hti
    exact (a i).2.1 hti.symm
  have ht_bi : t * b i = 0 := by
    have huniv := finsetProd_univ_complement_eq_zero huniq hclique hn a ha
    rw [Semigroup.finsetProd_erase_mul b (Finset.mem_univ i) he] at huniv
    simpa only [t, mul_comm'] using huniv
  let tv : Semigroup.nonZeroZeroDivisors S :=
    ⟨t, Semigroup.mem_nonZeroZeroDivisors_of_mul_eq_zero ht_ne0 (huniq.complement (a i)).2.1 ht_bi⟩
  have htv_ne_bi : tv ≠ huniq.complement (a i) := fun hEq ↦ by
    have hval : t = b i := congrArg Subtype.val hEq
    have hai_bi : (a i).1 * b i = 0 :=
      (Semigroup.zeroDivisorGraph_adj.mp (huniq.isOrthogonal_complement (a i)).adj).2
    rw [hval, hai_bi] at hti
    exact (a i).2.1 hti.symm
  have hadj : (Semigroup.zeroDivisorGraph S).Adj (huniq.complement (a i)) tv :=
    Semigroup.zeroDivisorGraph_adj.mpr ⟨htv_ne_bi.symm, mul_comm' t (b i) ▸ ht_bi⟩
  let b' : Fin n → Semigroup.nonZeroZeroDivisors S := fun r ↦ huniq.complement (a r)
  have hb' : ∀ r : Fin n, (Semigroup.zeroDivisorGraph S).IsOrthogonal (a r) (b' r) :=
    fun r ↦ huniq.isOrthogonal_complement (a r)
  have hnb := neighborSet_complement_of_nClique huniq hclique hn a ha hb' i
  have hmem : tv ∈ (Semigroup.zeroDivisorGraph S).neighborSet (b' i) := hadj
  rw [hnb] at hmem
  exact congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)

/-- Idempotence of maximal-clique elements: `(a i).1 * (a i).1 = (a i).1`. -/
theorem nClique_mul_self_eq_self
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    (i : Fin n) :
    (a i).1 * (a i).1 = (a i).1 := by
  let _ : NeZero n := ⟨by omega⟩
  obtain ⟨j₀, hij₀⟩ := exists_ne_fin (by omega) i
  have he : (Finset.univ.erase i).Nonempty :=
    ⟨j₀, Finset.mem_erase.mpr ⟨hij₀, Finset.mem_univ j₀⟩⟩
  have hfeq := finsetProd_erase_complement_eq_clique huniq hclique hn a ha i
  have habs := nClique_mul_finsetProd_complement_eq_self_of_notMem huniq hclique hn a ha he
    (Finset.notMem_erase i Finset.univ)
  simpa only [hfeq] using habs

/-- A nonempty product of `b r = huniq.complement (a r)` equals `0` iff the index set is
`Finset.univ`. -/
theorem finsetProd_complement_eq_zero_iff
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {I : Finset (Fin n)} (hI : I.Nonempty) :
    Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) I hI = 0 ↔ I = Finset.univ := by
  let _ : NeZero n := ⟨by omega⟩
  refine ⟨fun hz ↦ ?_, fun hEq ↦ ?_⟩
  · by_contra hnu
    have hsub : ∃ i : Fin n, i ∉ I := by
      by_contra hall
      push Not at hall
      exact hnu (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨i, hi⟩ := hsub
    have habs := nClique_mul_finsetProd_complement_eq_self_of_notMem huniq hclique hn a ha hI hi
    rw [hz, mul_zero] at habs
    exact (a i).2.1 habs.symm
  · subst hEq
    exact finsetProd_univ_complement_eq_zero huniq hclique hn a ha

/-- Every nonempty proper subset product of `huniq.complement (a r)` is a nonzero zero divisor. -/
theorem finsetProd_complement_mem_nonZeroZeroDivisors
    (huniq : (Semigroup.zeroDivisorGraph S).HasUniqueComplement)
    {n : ℕ} (hclique : (Semigroup.zeroDivisorGraph S).cliqueNum = n) (hn : 3 ≤ n)
    (a : Fin n ↪ Semigroup.nonZeroZeroDivisors S)
    (ha : (Semigroup.zeroDivisorGraph S).IsClique (Set.range a))
    {I : Finset (Fin n)} (hI : I.Nonempty) (hI_nu : I ≠ Finset.univ) :
    Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) I hI ∈
      Semigroup.nonZeroZeroDivisors S := by
  have hne0 : Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) I hI ≠ 0 :=
    mt (finsetProd_complement_eq_zero_iff huniq hclique hn a ha hI).mp hI_nu
  have ⟨i, hi⟩ := hI
  have hmul : Semigroup.finsetProd (fun r ↦ (huniq.complement (a r)).1) I hI * (a i).1 = 0 := by
    rw [mul_comm']
    exact nClique_mul_finsetProd_complement_eq_zero_of_mem huniq a hI hi
  exact Semigroup.mem_nonZeroZeroDivisors_of_mul_eq_zero hne0 (a i).2.1 hmul

end AlgebraicIdentities

end Papers.arxiv_2604_15535
