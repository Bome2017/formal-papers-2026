module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Brignall, "Hereditary pattern-free
   classes are not always 2-wqo", arXiv:2607.22921 (v1), https://arxiv.org/abs/2607.22921v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2607_22921.Defs

/-!
# Non-2-Well-Quasi-Ordering of the Widdershins Age

Formalizes an unconditional proof under standard Lean axioms that the hereditary Widdershins
graph class $\mathcal{C} = \mathrm{Age}(W_\infty)$ (`widdershinsClass`) is not
`2`-well-quasi-ordered (`arXiv:2607.22921v1`, Abstract and Section 1, following Brignall, Engen,
and Vatter, Proposition 4.4):

1. **Finite Widdershins subgraphs $W_k$**: `finWiddershinsVertexEmb` embeds `Fin k ⊕ Fin k` onto
   $\{u_1, \ldots, u_k, v_1, \ldots, v_k\} \subseteq V(W_\infty)$, inducing the finite graph
   `finWiddershinsGraph` ($W_k$) together with its canonical induced embedding
   `finWiddershinsEmbedding` into $W_\infty$ and class-membership proof
   `finWiddershinsGraph_mem_widdershinsClass`.
2. **Canonical `2`-labeling and embedding rigidity**: `finWiddershinsLabel` labels the three
   anchor vertices representing $\{u_1, u_{n+4}, v_2\}$ in $W_{n+4}$ by `1` and all other vertices
   by `0`. Any label-preserving induced subgraph embedding $W_{m+4} \hookrightarrow_i W_{n+4}$
   forces $m = n$ (and equals the identity when $m = n$), so the sequence $(W_{n+4})_{n \in
   \mathbb{N}}$ witnesses `¬ widdershinsClass.IsTwoWqo` and `¬ widdershinsClass.IsKWqo k` for all
   $k \ge 2$.

## Main declarations

- **Finite Widdershins subgraphs $W_k$**: `Papers.arxiv_2607_22921.finWiddershinsVertexEmb`,
  `Papers.arxiv_2607_22921.finWiddershinsGraph`,
  `Papers.arxiv_2607_22921.finWiddershinsGraph_def`,
  `Papers.arxiv_2607_22921.instDecidableRelFinWiddershinsGraphAdj`,
  `Papers.arxiv_2607_22921.finWiddershinsEmbedding`,
  `Papers.arxiv_2607_22921.finWiddershinsGraph_adj_inl_inl`,
  `Papers.arxiv_2607_22921.finWiddershinsGraph_adj_inr_inr`,
  `Papers.arxiv_2607_22921.finWiddershinsGraph_adj_inl_inr`,
  `Papers.arxiv_2607_22921.finWiddershinsGraph_adj_inr_inl`,
  `Papers.arxiv_2607_22921.finWiddershinsGraph_mem_widdershinsClass`.
- **Canonical `2`-labeling, rigidity & non-`2`-wqo**:
  `Papers.arxiv_2607_22921.finWiddershinsLabel`,
  `Papers.arxiv_2607_22921.finWiddershinsLabel_def`,
  `Papers.arxiv_2607_22921.finWiddershinsLabel_eq_one_iff`,
  `Papers.arxiv_2607_22921.finWiddershinsLabel_eq_zero_iff`,
  `Papers.arxiv_2607_22921.eq_of_label_preserving_embedding_finWiddershinsGraph`,
  `Papers.arxiv_2607_22921.label_preserving_embedding_finWiddershinsGraph_self_eq_refl`,
  `Papers.arxiv_2607_22921.not_label_preserving_embedding_finWiddershinsGraph_of_lt`,
  `Papers.arxiv_2607_22921.not_isTwoWqo_widdershinsClass`,
  `Papers.arxiv_2607_22921.not_isKWqo_widdershinsClass`.

## Source correspondence

Corresponds to `2wqo-pattern.tex` (`arXiv:2607.22921v1`):
- Lines 158–160 (Abstract) and lines 174–188 (Section 1, $\mathcal{C} = \mathrm{Age}(W_\infty)$ is
  not $2$-wqo, citing Brignall–Engen–Vatter Proposition 4.4):
  `finWiddershinsGraph`, `finWiddershinsLabel`,
  `eq_of_label_preserving_embedding_finWiddershinsGraph`,
  `not_label_preserving_embedding_finWiddershinsGraph_of_lt`, `not_isTwoWqo_widdershinsClass`,
  `not_isKWqo_widdershinsClass`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_22921

open SimpleGraph

/-! ### 1. Finite Induced Widdershins Subgraphs $W_k$ -/

section FiniteSubgraphs

/-- Canonical injection mapping `Fin k ⊕ Fin k` onto the initial `2k` vertices
$\{u_1, \ldots, u_k, v_1, \ldots, v_k\}$ of $W_\infty$. -/
def finWiddershinsVertexEmb (k : ℕ) : Fin k ⊕ Fin k ↪ WiddershinsVertex where
  toFun
    | .inl i => .u ⟨i.1 + 1, Nat.succ_pos i.1⟩
    | .inr j => .v ⟨j.1 + 1, Nat.succ_pos j.1⟩
  inj' x y h := by
    cases x with
    | inl i =>
      cases y with
      | inl i' =>
        have hinj := WiddershinsVertex.u_injective h
        exact congrArg Sum.inl (Fin.ext (Nat.succ.inj (congrArg PNat.val hinj)))
      | inr j' => exact absurd h (WiddershinsVertex.u_ne_v _ _)
    | inr j =>
      cases y with
      | inl i' => exact absurd h (WiddershinsVertex.v_ne_u _ _)
      | inr j' =>
        have hinj := WiddershinsVertex.v_injective h
        exact congrArg Sum.inr (Fin.ext (Nat.succ.inj (congrArg PNat.val hinj)))

@[simp, grind =]
lemma finWiddershinsVertexEmb_apply_inl (k : ℕ) (i : Fin k) :
    finWiddershinsVertexEmb k (.inl i) = .u ⟨i.1 + 1, Nat.succ_pos i.1⟩ := rfl

@[simp, grind =]
lemma finWiddershinsVertexEmb_apply_inr (k : ℕ) (j : Fin k) :
    finWiddershinsVertexEmb k (.inr j) = .v ⟨j.1 + 1, Nat.succ_pos j.1⟩ := rfl

/-- The finite subgraph $W_k$ of $W_\infty$ induced on $\{u_1, \ldots, u_k, v_1, \ldots, v_k\}$,
realized on `Fin k ⊕ Fin k` via pullback along `finWiddershinsVertexEmb k`. -/
def finWiddershinsGraph (k : ℕ) : SimpleGraph (Fin k ⊕ Fin k) :=
  widdershinsGraph.comap (finWiddershinsVertexEmb k)

/-- Definitional unfolding of `finWiddershinsGraph`. -/
lemma finWiddershinsGraph_def (k : ℕ) :
    finWiddershinsGraph k = widdershinsGraph.comap (finWiddershinsVertexEmb k) := rfl

/-- Computable decidable adjacency instance for `finWiddershinsGraph`. -/
instance instDecidableRelFinWiddershinsGraphAdj (k : ℕ) :
    DecidableRel (finWiddershinsGraph k).Adj :=
  fun x y ↦ decidable_of_iff
    (widdershinsGraph.Adj (finWiddershinsVertexEmb k x) (finWiddershinsVertexEmb k y))
    (by rw [finWiddershinsGraph_def, comap_adj])

/-- Canonical induced subgraph embedding of `finWiddershinsGraph k` into `widdershinsGraph`. -/
def finWiddershinsEmbedding (k : ℕ) : finWiddershinsGraph k ↪g widdershinsGraph where
  toEmbedding := finWiddershinsVertexEmb k
  map_rel_iff' := by
    intro x y
    rw [finWiddershinsGraph_def, comap_adj]

@[simp, grind =]
lemma finWiddershinsEmbedding_apply (k : ℕ) (x : Fin k ⊕ Fin k) :
    finWiddershinsEmbedding k x = finWiddershinsVertexEmb k x := rfl

@[simp, grind .]
lemma finWiddershinsGraph_adj_inl_inl (k : ℕ) (i j : Fin k) :
    ¬ (finWiddershinsGraph k).Adj (.inl i) (.inl j) := by
  rw [finWiddershinsGraph_def, comap_adj, finWiddershinsVertexEmb_apply_inl,
    finWiddershinsVertexEmb_apply_inl]
  exact widdershinsGraph_adj_u_u _ _

@[simp, grind =]
lemma finWiddershinsGraph_adj_inr_inr (k : ℕ) (i j : Fin k) :
    (finWiddershinsGraph k).Adj (.inr i) (.inr j) ↔ i ≠ j := by
  rw [finWiddershinsGraph_def, comap_adj, finWiddershinsVertexEmb_apply_inr,
    finWiddershinsVertexEmb_apply_inr]
  refine (widdershinsGraph_adj_v_v ⟨i.1 + 1, Nat.succ_pos i.1⟩
    ⟨j.1 + 1, Nat.succ_pos j.1⟩).trans ?_
  refine ⟨fun h heq ↦ h (congrArg (fun x : Fin k ↦ (⟨x.1 + 1, Nat.succ_pos x.1⟩ : ℕ+)) heq),
    fun h heq ↦ h (Fin.ext (Nat.succ.inj (congrArg PNat.val heq)))⟩

@[simp, grind =]
lemma finWiddershinsGraph_adj_inl_inr (k : ℕ) (i j : Fin k) :
    (finWiddershinsGraph k).Adj (.inl i) (.inr j) ↔ i.1 = j.1 ∨ i.1 + 2 ≤ j.1 := by
  rw [finWiddershinsGraph_def, comap_adj, finWiddershinsVertexEmb_apply_inl,
    finWiddershinsVertexEmb_apply_inr]
  refine (widdershinsGraph_adj_u_v_iff_nat ⟨i.1 + 1, Nat.succ_pos i.1⟩
    ⟨j.1 + 1, Nat.succ_pos j.1⟩).trans ?_
  constructor
  · rintro (h | h)
    · exact Or.inl (Nat.succ.inj (congrArg PNat.val h))
    · change (i.1 + 1) + 2 ≤ j.1 + 1 at h
      omega
  · rintro (h | h)
    · exact Or.inl (PNat.coe_inj.mp (congrArg (· + 1) h))
    · refine Or.inr ?_
      change (i.1 + 1) + 2 ≤ j.1 + 1
      omega

@[simp, grind =]
lemma finWiddershinsGraph_adj_inr_inl (k : ℕ) (j i : Fin k) :
    (finWiddershinsGraph k).Adj (.inr j) (.inl i) ↔ i.1 = j.1 ∨ i.1 + 2 ≤ j.1 := by
  rw [adj_comm, finWiddershinsGraph_adj_inl_inr]

/-- Every finite Widdershins graph `finWiddershinsGraph k` belongs to
`widdershinsClass` ($\mathrm{Age}(W_\infty)$). -/
theorem finWiddershinsGraph_mem_widdershinsClass (k : ℕ) :
    widdershinsClass (finWiddershinsGraph k) :=
  (widdershinsClass_apply (finWiddershinsGraph k)).mpr ⟨inferInstance, ⟨finWiddershinsEmbedding k⟩⟩

end FiniteSubgraphs

/-! ### 2. Canonical `2`-Labeling on $W_{n+4}$ and Rigidity of Label-Preserving Embeddings -/

section LabelAndRigidity

/-- Canonical `2`-labeling on `finWiddershinsGraph (n + 4)` assigning label `1` to the three
anchor vertices `.inl ⟨0, _⟩`, `.inl ⟨n + 3, _⟩`, and `.inr ⟨1, _⟩` (representing
$\{u_1, u_{n+4}, v_2\}$) and label `0` to all remaining vertices. -/
def finWiddershinsLabel (n : ℕ) (x : Fin (n + 4) ⊕ Fin (n + 4)) : Fin 2 :=
  if x = .inl ⟨0, by omega⟩ ∨ x = .inl ⟨n + 3, by omega⟩ ∨ x = .inr ⟨1, by omega⟩ then 1 else 0

/-- Definitional unfolding of `finWiddershinsLabel`. -/
lemma finWiddershinsLabel_def (n : ℕ) (x : Fin (n + 4) ⊕ Fin (n + 4)) :
    finWiddershinsLabel n x =
      if x = .inl ⟨0, by omega⟩ ∨ x = .inl ⟨n + 3, by omega⟩ ∨ x = .inr ⟨1, by omega⟩ then 1
      else 0 :=
  rfl

@[simp, grind =]
lemma finWiddershinsLabel_eq_one_iff (n : ℕ) (x : Fin (n + 4) ⊕ Fin (n + 4)) :
    finWiddershinsLabel n x = 1 ↔
      x = .inl ⟨0, by omega⟩ ∨ x = .inl ⟨n + 3, by omega⟩ ∨ x = .inr ⟨1, by omega⟩ := by
  rw [finWiddershinsLabel_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

@[simp, grind =]
lemma finWiddershinsLabel_eq_zero_iff (n : ℕ) (x : Fin (n + 4) ⊕ Fin (n + 4)) :
    finWiddershinsLabel n x = 0 ↔
      x ≠ .inl ⟨0, by omega⟩ ∧ x ≠ .inl ⟨n + 3, by omega⟩ ∧ x ≠ .inr ⟨1, by omega⟩ := by
  rw [finWiddershinsLabel_def]
  split_ifs with h
  · refine iff_of_false (by decide) ?_
    rintro ⟨h1, h2, h3⟩
    rcases h with h | h | h
    · exact h1 h
    · exact h2 h
    · exact h3 h
  · push Not at h
    exact iff_of_true rfl h

private lemma eq_inr_last_of_adj_inl_last {n : ℕ} {y : Fin (n + 4) ⊕ Fin (n + 4)}
    (h : (finWiddershinsGraph (n + 4)).Adj (.inl ⟨n + 3, by omega⟩) y) :
    y = .inr ⟨n + 3, by omega⟩ := by
  cases y with
  | inl i => exact absurd h (finWiddershinsGraph_adj_inl_inl _ _ _)
  | inr j =>
    rw [finWiddershinsGraph_adj_inl_inr] at h
    dsimp only at h
    have hj : j.1 < n + 4 := j.isLt
    refine congrArg Sum.inr (Fin.ext ?_)
    dsimp only
    omega

private lemma apply_ne_inl_last_of_two_neighbors {m n : ℕ}
    (f : finWiddershinsGraph (m + 4) ↪g finWiddershinsGraph (n + 4))
    {x y₁ y₂ : Fin (m + 4) ⊕ Fin (m + 4)} (hy : y₁ ≠ y₂)
    (h₁ : (finWiddershinsGraph (m + 4)).Adj x y₁)
    (h₂ : (finWiddershinsGraph (m + 4)).Adj x y₂) :
    f x ≠ .inl ⟨n + 3, by omega⟩ := by
  intro hx
  have hadj₁ : (finWiddershinsGraph (n + 4)).Adj (.inl ⟨n + 3, by omega⟩) (f y₁) :=
    hx ▸ f.map_rel_iff.mpr h₁
  have hadj₂ : (finWiddershinsGraph (n + 4)).Adj (.inl ⟨n + 3, by omega⟩) (f y₂) :=
    hx ▸ f.map_rel_iff.mpr h₂
  have hfy₁ := eq_inr_last_of_adj_inl_last hadj₁
  have hfy₂ := eq_inr_last_of_adj_inl_last hadj₂
  exact hy (f.injective (hfy₁.trans hfy₂.symm))

private lemma anchor_images_of_label_preserving {m n : ℕ}
    (f : finWiddershinsGraph (m + 4) ↪g finWiddershinsGraph (n + 4))
    (hf : ∀ x, finWiddershinsLabel n (f x) = finWiddershinsLabel m x) :
    f (.inl ⟨0, by omega⟩) = .inl ⟨0, by omega⟩ ∧
      f (.inl ⟨m + 3, by omega⟩) = .inl ⟨n + 3, by omega⟩ ∧
      f (.inr ⟨1, by omega⟩) = .inr ⟨1, by omega⟩ := by
  have hl_u0 : finWiddershinsLabel n (f (.inl ⟨0, by omega⟩)) = 1 := by
    rw [hf, finWiddershinsLabel_eq_one_iff]; exact Or.inl rfl
  have hl_ul : finWiddershinsLabel n (f (.inl ⟨m + 3, by omega⟩)) = 1 := by
    rw [hf, finWiddershinsLabel_eq_one_iff]; exact Or.inr (Or.inl rfl)
  have hl_v1 : finWiddershinsLabel n (f (.inr ⟨1, by omega⟩)) = 1 := by
    rw [hf, finWiddershinsLabel_eq_one_iff]; exact Or.inr (Or.inr rfl)
  rw [finWiddershinsLabel_eq_one_iff] at hl_u0 hl_ul hl_v1
  have hy_ne : (.inr ⟨0, by omega⟩ : Fin (m + 4) ⊕ Fin (m + 4)) ≠ .inr ⟨2, by omega⟩ := by
    intro h; injection h with h'
    have hval := congrArg Fin.val h'; dsimp only at hval; omega
  have hu0_ne_last : f (.inl ⟨0, by omega⟩) ≠ .inl ⟨n + 3, by omega⟩ :=
    apply_ne_inl_last_of_two_neighbors f hy_ne
      (by rw [finWiddershinsGraph_adj_inl_inr]; exact Or.inl rfl)
      (by rw [finWiddershinsGraph_adj_inl_inr]; dsimp only; omega)
  have hv1_ne_last : f (.inr ⟨1, by omega⟩) ≠ .inl ⟨n + 3, by omega⟩ :=
    apply_ne_inl_last_of_two_neighbors f hy_ne
      (by
        rw [finWiddershinsGraph_adj_inr_inr]
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
      (by
        rw [finWiddershinsGraph_adj_inr_inr]
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
  have hv1_ne_u0 : f (.inr ⟨1, by omega⟩) ≠ .inl ⟨0, by omega⟩ := by
    intro hv1
    have hadj₁ : (finWiddershinsGraph (n + 4)).Adj (.inl ⟨0, by omega⟩)
        (f (.inl ⟨1, by omega⟩)) :=
      hv1 ▸ f.map_rel_iff.mpr (by rw [finWiddershinsGraph_adj_inr_inl]; exact Or.inl rfl)
    have hadj₂ : (finWiddershinsGraph (n + 4)).Adj (.inl ⟨0, by omega⟩)
        (f (.inr ⟨0, by omega⟩)) :=
      hv1 ▸ f.map_rel_iff.mpr (by
        rw [finWiddershinsGraph_adj_inr_inr]
        intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)
    rcases hx₁ : f (.inl ⟨1, by omega⟩) with j₁ | j₁
    · exact finWiddershinsGraph_adj_inl_inl _ _ _ (hx₁ ▸ hadj₁)
    · rcases hx₂ : f (.inr ⟨0, by omega⟩) with j₂ | j₂
      · exact finWiddershinsGraph_adj_inl_inl _ _ _ (hx₂ ▸ hadj₂)
      · have hj_ne : j₁ ≠ j₂ := by
          intro hjj
          have hfeq : f (.inl ⟨1, by omega⟩) = f (.inr ⟨0, by omega⟩) := by
            rw [hx₁, hx₂, hjj]
          cases f.injective hfeq
        have hadj₁₂ : (finWiddershinsGraph (n + 4)).Adj (f (.inl ⟨1, by omega⟩))
            (f (.inr ⟨0, by omega⟩)) := by
          rw [hx₁, hx₂, finWiddershinsGraph_adj_inr_inr]
          exact hj_ne
        have hnadj : ¬ (finWiddershinsGraph (m + 4)).Adj (.inl ⟨1, by omega⟩)
            (.inr ⟨0, by omega⟩) := by
          rw [finWiddershinsGraph_adj_inl_inr]; dsimp only; omega
        exact hnadj (f.map_rel_iff.mp hadj₁₂)
  have hv1_eq : f (.inr ⟨1, by omega⟩) = .inr ⟨1, by omega⟩ := by
    rcases hl_v1 with h | h | h
    · exact absurd h hv1_ne_u0
    · exact absurd h hv1_ne_last
    · exact h
  have hu0_ne_v1 : f (.inl ⟨0, by omega⟩) ≠ .inr ⟨1, by omega⟩ := by
    rw [← hv1_eq]
    exact f.injective.ne (by simp)
  have hu0_eq : f (.inl ⟨0, by omega⟩) = .inl ⟨0, by omega⟩ := by
    rcases hl_u0 with h | h | h
    · exact h
    · exact absurd h hu0_ne_last
    · exact absurd h hu0_ne_v1
  have hul_ne_u0 : f (.inl ⟨m + 3, by omega⟩) ≠ .inl ⟨0, by omega⟩ := by
    rw [← hu0_eq]
    refine f.injective.ne fun h ↦ ?_
    injection h with h'
    have hv := congrArg Fin.val h'; dsimp only at hv; omega
  have hul_ne_v1 : f (.inl ⟨m + 3, by omega⟩) ≠ .inr ⟨1, by omega⟩ := by
    rw [← hv1_eq]
    exact f.injective.ne (by simp)
  have hul_eq : f (.inl ⟨m + 3, by omega⟩) = .inl ⟨n + 3, by omega⟩ := by
    rcases hl_ul with h | h | h
    · exact absurd h hul_ne_u0
    · exact h
    · exact absurd h hul_ne_v1
  exact ⟨hu0_eq, hul_eq, hv1_eq⟩

private lemma exists_inl_of_label_preserving {m n : ℕ}
    (f : finWiddershinsGraph (m + 4) ↪g finWiddershinsGraph (n + 4))
    (hu0 : f (.inl ⟨0, by omega⟩) = .inl ⟨0, by omega⟩)
    (hv1 : f (.inr ⟨1, by omega⟩) = .inr ⟨1, by omega⟩)
    (i : Fin (m + 4)) :
    ∃ i' : Fin (n + 4), f (.inl i) = .inl i' := by
  rcases hfi : f (.inl i) with i' | j'
  · exact ⟨i', rfl⟩
  · by_cases hj1 : j'.1 = 1
    · have hj_eq : j' = ⟨1, by omega⟩ := Fin.ext hj1
      have hfeq : f (.inl i) = f (.inr ⟨1, by omega⟩) := by rw [hfi, hj_eq, hv1]
      cases f.injective hfeq
    · have hadj : (finWiddershinsGraph (n + 4)).Adj (f (.inl ⟨0, by omega⟩)) (f (.inl i)) := by
        rw [hu0, hfi, finWiddershinsGraph_adj_inl_inr]
        dsimp only
        omega
      exact absurd (f.map_rel_iff.mp hadj) (finWiddershinsGraph_adj_inl_inl _ _ _)

private lemma exists_inr_of_label_preserving {m n : ℕ}
    (f : finWiddershinsGraph (m + 4) ↪g finWiddershinsGraph (n + 4))
    (hu0 : f (.inl ⟨0, by omega⟩) = .inl ⟨0, by omega⟩)
    (hv1 : f (.inr ⟨1, by omega⟩) = .inr ⟨1, by omega⟩)
    (j : Fin (m + 4)) :
    ∃ j' : Fin (n + 4), f (.inr j) = .inr j' := by
  rcases hfj : f (.inr j) with i' | j'
  · by_cases hj1 : j.1 = 1
    · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
      rw [hj_eq, hv1] at hfj
      cases hfj
    · have hadj : (finWiddershinsGraph (m + 4)).Adj (.inl ⟨0, by omega⟩) (.inr j) := by
        rw [finWiddershinsGraph_adj_inl_inr]
        dsimp only
        omega
      have hadj' : (finWiddershinsGraph (n + 4)).Adj (.inl ⟨0, by omega⟩) (.inl i') := by
        rw [← hu0, ← hfj]
        exact f.map_rel_iff.mpr hadj
      exact absurd hadj' (finWiddershinsGraph_adj_inl_inl _ _ _)
  · exact ⟨j', rfl⟩

private lemma map_sub_of_label_preserving {m n : ℕ} (hmn : m ≤ n)
    (f : finWiddershinsGraph (m + 4) ↪g finWiddershinsGraph (n + 4))
    (hf : ∀ x, finWiddershinsLabel n (f x) = finWiddershinsLabel m x)
    (t : ℕ) (ht : t ≤ m + 3) :
    f (.inl ⟨m + 3 - t, by omega⟩) = .inl ⟨n + 3 - t, by omega⟩ ∧
      f (.inr ⟨m + 3 - t, by omega⟩) = .inr ⟨n + 3 - t, by omega⟩ := by
  obtain ⟨hu0, hul, hv1⟩ := anchor_images_of_label_preserving f hf
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      refine ⟨hul, ?_⟩
      have hadj : (finWiddershinsGraph (m + 4)).Adj (.inl ⟨m + 3, by omega⟩)
          (.inr ⟨m + 3, by omega⟩) := by
        rw [finWiddershinsGraph_adj_inl_inr]; exact Or.inl rfl
      exact eq_inr_last_of_adj_inl_last (hul ▸ f.map_rel_iff.mpr hadj)
    | succ k =>
      obtain ⟨a, ha⟩ := exists_inl_of_label_preserving f hu0 hv1 ⟨m + 3 - (k + 1), by omega⟩
      have ha_le : a.1 ≤ n + 3 - (k + 1) := by
        by_contra hgt
        have ha_lt : a.1 < n + 4 := a.isLt
        let s : ℕ := n + 3 - a.1
        have hs_lt : s < k + 1 := by omega
        have hs_le : s ≤ m + 3 := by omega
        have ha_eq : (⟨n + 3 - s, by omega⟩ : Fin (n + 4)) = a := by
          apply Fin.ext; dsimp only; omega
        have hfeq : f (.inl ⟨m + 3 - s, by omega⟩) =
            f (.inl ⟨m + 3 - (k + 1), by omega⟩) := by
          rw [(ih s hs_lt hs_le).1, ha_eq, ha]
        have hinj := f.injective hfeq
        injection hinj with hfin
        have hval := congrArg Fin.val hfin
        dsimp only at hval
        omega
      have hnadj : ¬ (finWiddershinsGraph (m + 4)).Adj (.inl ⟨m + 3 - (k + 1), by omega⟩)
          (.inr ⟨m + 3 - k, by omega⟩) := by
        rw [finWiddershinsGraph_adj_inl_inr]; dsimp only; omega
      have hnadj' : ¬ (finWiddershinsGraph (n + 4)).Adj (.inl a)
          (.inr ⟨n + 3 - k, by omega⟩) := by
        rw [← ha, ← (ih k (by omega) (by omega)).2]
        exact mt f.map_rel_iff.mp hnadj
      rw [finWiddershinsGraph_adj_inl_inr] at hnadj'
      dsimp only at hnadj'
      have ha_val : a.1 = n + 3 - (k + 1) := by omega
      have hu_step : f (.inl ⟨m + 3 - (k + 1), by omega⟩) =
          .inl ⟨n + 3 - (k + 1), by omega⟩ :=
        ha.trans (congrArg Sum.inl (Fin.ext ha_val))
      obtain ⟨b, hb⟩ := exists_inr_of_label_preserving f hu0 hv1 ⟨m + 3 - (k + 1), by omega⟩
      have hb_le : b.1 ≤ n + 3 - (k + 1) := by
        by_contra hgt
        have hb_lt : b.1 < n + 4 := b.isLt
        let s : ℕ := n + 3 - b.1
        have hs_lt : s < k + 1 := by omega
        have hs_le : s ≤ m + 3 := by omega
        have hb_eq : (⟨n + 3 - s, by omega⟩ : Fin (n + 4)) = b := by
          apply Fin.ext; dsimp only; omega
        have hfeq : f (.inr ⟨m + 3 - s, by omega⟩) =
            f (.inr ⟨m + 3 - (k + 1), by omega⟩) := by
          rw [(ih s hs_lt hs_le).2, hb_eq, hb]
        have hinj := f.injective hfeq
        injection hinj with hfin
        have hval := congrArg Fin.val hfin
        dsimp only at hval
        omega
      have hadj : (finWiddershinsGraph (m + 4)).Adj (.inl ⟨m + 3 - (k + 1), by omega⟩)
          (.inr ⟨m + 3 - (k + 1), by omega⟩) := by
        rw [finWiddershinsGraph_adj_inl_inr]; exact Or.inl rfl
      have hadj' : (finWiddershinsGraph (n + 4)).Adj (.inl ⟨n + 3 - (k + 1), by omega⟩)
          (.inr b) := by
        rw [← hu_step, ← hb]
        exact f.map_rel_iff.mpr hadj
      rw [finWiddershinsGraph_adj_inl_inr] at hadj'
      dsimp only at hadj'
      have hb_val : b.1 = n + 3 - (k + 1) := by omega
      exact ⟨hu_step, hb.trans (congrArg Sum.inr (Fin.ext hb_val))⟩

/-- Any label-preserving induced subgraph embedding from `finWiddershinsGraph (m + 4)` into
`finWiddershinsGraph (n + 4)` (with respect to `finWiddershinsLabel`) forces `m = n`. -/
theorem eq_of_label_preserving_embedding_finWiddershinsGraph {m n : ℕ}
    (f : finWiddershinsGraph (m + 4) ↪g finWiddershinsGraph (n + 4))
    (hf : ∀ x, finWiddershinsLabel n (f x) = finWiddershinsLabel m x) :
    m = n := by
  have hcard := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have hmn : m ≤ n := by omega
  obtain ⟨hu0, _, _⟩ := anchor_images_of_label_preserving f hf
  have hsub := (map_sub_of_label_preserving hmn f hf (m + 3) le_rfl).1
  have hzero_m : (⟨m + 3 - (m + 3), by omega⟩ : Fin (m + 4)) = ⟨0, by omega⟩ := by
    apply Fin.ext; dsimp only; omega
  rw [hzero_m, hu0] at hsub
  injection hsub with hfin
  have hval := congrArg Fin.val hfin
  dsimp only at hval
  omega

/-- Every label-preserving induced self-embedding of `finWiddershinsGraph (n + 4)` is the
identity embedding `Embedding.refl`. -/
theorem label_preserving_embedding_finWiddershinsGraph_self_eq_refl {n : ℕ}
    (f : finWiddershinsGraph (n + 4) ↪g finWiddershinsGraph (n + 4))
    (hf : ∀ x, finWiddershinsLabel n (f x) = finWiddershinsLabel n x) :
    f = Embedding.refl := by
  ext x
  cases x with
  | inl i =>
    have hi : i.1 < n + 4 := i.isLt
    have hstep := (map_sub_of_label_preserving le_rfl f hf (n + 3 - i.1) (by omega)).1
    have hi_eq : (⟨n + 3 - (n + 3 - i.1), by omega⟩ : Fin (n + 4)) = i := by
      apply Fin.ext; dsimp only; omega
    rw [hi_eq] at hstep
    exact hstep
  | inr j =>
    have hj : j.1 < n + 4 := j.isLt
    have hstep := (map_sub_of_label_preserving le_rfl f hf (n + 3 - j.1) (by omega)).2
    have hj_eq : (⟨n + 3 - (n + 3 - j.1), by omega⟩ : Fin (n + 4)) = j := by
      apply Fin.ext; dsimp only; omega
    rw [hj_eq] at hstep
    exact hstep

/-- For `m < n`, no induced subgraph embedding
`finWiddershinsGraph (m + 4) ↪g finWiddershinsGraph (n + 4)` preserves `finWiddershinsLabel`. -/
theorem not_label_preserving_embedding_finWiddershinsGraph_of_lt {m n : ℕ} (hmn : m < n)
    (f : finWiddershinsGraph (m + 4) ↪g finWiddershinsGraph (n + 4)) :
    ¬ ∀ x, finWiddershinsLabel n (f x) = finWiddershinsLabel m x :=
  fun hf ↦ hmn.ne (eq_of_label_preserving_embedding_finWiddershinsGraph f hf)

/-- The Widdershins graph class $\mathcal{C} = \mathrm{Age}(W_\infty)$ (`widdershinsClass`) is not
`2`-well-quasi-ordered. -/
theorem not_isTwoWqo_widdershinsClass : ¬ widdershinsClass.IsTwoWqo :=
  GraphClass.not_isTwoWqo_of_seq
    isGraphClass_widdershinsClass
    (fun n ↦ Fin (n + 4) ⊕ Fin (n + 4))
    (fun n ↦ finWiddershinsGraph (n + 4))
    (fun n ↦ finWiddershinsGraph_mem_widdershinsClass (n + 4))
    finWiddershinsLabel
    (fun _ _ hij f ↦ not_label_preserving_embedding_finWiddershinsGraph_of_lt hij f)

/-- For every `k ≥ 2`, `widdershinsClass` is not `k`-well-quasi-ordered. -/
theorem not_isKWqo_widdershinsClass {k : ℕ} (hk : 2 ≤ k) : ¬ widdershinsClass.IsKWqo k :=
  fun h ↦ not_isTwoWqo_widdershinsClass (GraphClass.isTwoWqo_iff.mpr (h.mono_label hk))

end LabelAndRigidity

end Papers.arxiv_2607_22921
