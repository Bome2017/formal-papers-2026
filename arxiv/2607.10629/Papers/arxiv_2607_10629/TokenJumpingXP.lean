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

public import Papers.arxiv_2607_10629.TokenJumping

/-!
# Section 3 (Part 2): XP Algorithm for Token Jumping Parameterized by Dilworth Number

This module formalizes Theorem 2 of Ziad Ismaili Alaoui, *Independent Set
Reconfiguration via Dilworth Decompositions* (`arXiv:2607.10629v2`), giving an $n^{O(d)}$-time
Token Jumping decision algorithm on arbitrary $n$-vertex graphs of Dilworth number $d$:

1. **Token-count vectors and generalised left-normalisation (`tj.tex:99`)**:
   For a $d$-chain Dilworth decomposition $V(G) = X_1 \sqcup \cdots \sqcup X_d$
   (`DilworthDecomposition G d`), we define the token-count vector $\boldsymbol{\nabla}(I)$
   (`countVec`), the canonical prefix union $\bigcup_{i=1}^d \{x_{i,1}, \ldots, x_{i, c_i}\}$
   (`configOfCountVec`), and the generalised left-normalisation $\mathrm{L}(I)$
   (`DilworthDecomposition.leftNormaliseTJ`). We prove by induction across chains $1, \ldots, d$
   that every independent set $I$ reaches $\mathrm{L}(I)$ under Token Jumping
   (`tokenJumpingReachable_leftNormaliseTJ`), and that $\boldsymbol{\nabla}(I) =
   \boldsymbol{\nabla}(J)$ implies $\mathrm{L}(I) = \mathrm{L}(J)$
   (`leftNormaliseTJ_eq_of_countVec_eq`).
2. **Candidate count vectors and reduced graph $\mathcal{H}_k$ (`tj.tex:101-103`)**:
   We define candidate count vectors `candidateCountVecs` and valid independent count vectors
   `validCountVecs`, proving $|\mathrm{validCountVecs}(k)| \le \prod_{i=1}^d (\min(|X_i|, k) + 1)
   \le (k + 1)^d \le (n + 1)^d$. We define single-transfer adjacency `CountVecAdj` and the reduced
   graph $\mathcal{H}_k$ (`reducedGraphTJ`), proving that $I \leftrightsquigarrow J$ if and only
   if $\boldsymbol{\nabla}(I)$ and $\boldsymbol{\nabla}(J)$ lie in the same connected component of
   $\mathcal{H}_k$ (`tokenJumpingReachable_iff_reducedGraphTJ_reachable`).
3. **Computable BFS decision procedure (`thm:xp`) and Dilworth-3 witness**:
   We implement computable breadth-first search (`bfsStepXP`, `bfsIterXP`, and
   `decideTokenJumpingXP`) over `validCountVecs`, prove Theorem 2
   (`exists_decideTokenJumpingXP_of_isDilworthKGraph` and
   `exists_decideTokenJumpingXP_of_dilworthNumber`), and verify execution on the 6-vertex
   octahedral Dilworth-3 graph (`SimpleGraph.octahedralGraph 3`, $\mathcal{D}(K_{2,2,2}) = 3$).

## Source correspondence

- `tj.tex:96-99` — generalised left-normalisation $\mathrm{L}(S)$ and uniqueness via
  $\boldsymbol{\nabla}(S) = (\nabla_S(X_1), \ldots, \nabla_S(X_d))$.
- `tj.tex:101` — reduced graph $\mathcal{H}_k$ and equivalence
  $I \leftrightsquigarrow J \iff \mathrm{L}(I) \sim_{\mathcal{H}_k} \mathrm{L}(J)$.
- `tj.tex:103`, `intro.tex:73-76` — Theorem 2: $(k + 1)^d \le (n + 1)^d$
  state-space bound and $n^{O(d)}$-time Token Jumping decision algorithm.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10629

open SimpleGraph

variable {V : Type*}

/-! ### 1. Token-Count Vectors and Generalised Left-Normalisation (`tj.tex:99`) -/

namespace DilworthDecomposition

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ} (D : DilworthDecomposition G d)

/-- The token-count vector $\boldsymbol{\nabla}(I) = (\nabla_I(X_1), \ldots, \nabla_I(X_d))$. -/
def countVec (I : Finset V) : Fin d → ℕ := fun i ↦ D.countOn I i
theorem countVec_def (I : Finset V) : D.countVec I = fun i ↦ D.countOn I i := rfl
@[simp, grind =] theorem countVec_apply (I : Finset V) (i : Fin d) :
    D.countVec I i = D.countOn I i := rfl

/-- The vertex configuration $\bigcup_{i=1}^d \{x_{i,1}, \ldots, x_{i, c_i}\}$ placing the
first `c i` vertices on each chain `D.chains i`. -/
def configOfCountVec (c : Fin d → ℕ) : Finset V :=
  Finset.univ.biUnion fun i ↦ chainPrefix (D.chains i) (c i)
theorem configOfCountVec_def (c : Fin d → ℕ) :
    D.configOfCountVec c = Finset.univ.biUnion fun i ↦ chainPrefix (D.chains i) (c i) := rfl
@[simp, grind =] theorem mem_configOfCountVec {c : Fin d → ℕ} {v : V} :
    v ∈ D.configOfCountVec c ↔ ∃ i : Fin d, v ∈ chainPrefix (D.chains i) (c i) := by
  simp [configOfCountVec]

theorem disjoint_chainPrefix {c₁ c₂ : Fin d → ℕ} {i j : Fin d} (hij : i ≠ j) :
    Disjoint (chainPrefix (D.chains i) (c₁ i)) (chainPrefix (D.chains j) (c₂ j)) :=
  (D.disjoint_chainSet hij).mono
    (chainPrefix_subset_toFinset (D.chains i) (c₁ i))
    (chainPrefix_subset_toFinset (D.chains j) (c₂ j))

theorem configOfCountVec_inter_chainSet (c : Fin d → ℕ) (i : Fin d) :
    D.configOfCountVec c ∩ D.chainSet i = chainPrefix (D.chains i) (c i) := by
  ext v; simp only [Finset.mem_inter, mem_configOfCountVec]
  constructor
  · rintro ⟨⟨j, hj⟩, hv⟩
    by_cases hji : j = i
    · rwa [← hji]
    · exact (Finset.disjoint_left.mp (D.disjoint_chainSet hji)
        (chainPrefix_subset_toFinset _ _ hj) hv).elim
  · intro hv; exact ⟨⟨i, hv⟩, chainPrefix_subset_toFinset (D.chains i) (c i) hv⟩

theorem countVec_configOfCountVec {c : Fin d → ℕ} (hc : ∀ i : Fin d, c i ≤ (D.chains i).length) :
    D.countVec (D.configOfCountVec c) = c := by
  ext i
  rw [D.countVec_apply, D.countOn_def, D.configOfCountVec_inter_chainSet,
    card_chainPrefix_of_nodup (D.nodup i) (hc i)]

theorem card_configOfCountVec {c : Fin d → ℕ} (hc : ∀ i : Fin d, c i ≤ (D.chains i).length) :
    (D.configOfCountVec c).card = ∑ i : Fin d, c i := by
  have hsum := D.sum_countOn (D.configOfCountVec c)
  have hvec := D.countVec_configOfCountVec hc
  have hcard : ∀ i : Fin d, D.countOn (D.configOfCountVec c) i = c i := fun i ↦ congrFun hvec i
  simpa [hcard] using hsum.symm

/-- Generalised left-normalisation $\mathrm{L}(I)$ on a $d$-chain Dilworth decomposition,
replacing the tokens on each chain $X_i$ with the leftmost $\nabla_I(X_i)$ vertices of $X_i$. -/
def leftNormaliseTJ (I : Finset V) : Finset V := D.configOfCountVec (D.countVec I)
theorem leftNormaliseTJ_def (I : Finset V) :
    D.leftNormaliseTJ I = D.configOfCountVec (D.countVec I) := rfl

theorem leftNormaliseTJ_inter_chainSet (I : Finset V) (i : Fin d) :
    D.leftNormaliseTJ I ∩ D.chainSet i = chainPrefix (D.chains i) (D.countVec I i) :=
  D.configOfCountVec_inter_chainSet (D.countVec I) i

@[simp] theorem countVec_leftNormaliseTJ (I : Finset V) :
    D.countVec (D.leftNormaliseTJ I) = D.countVec I :=
  D.countVec_configOfCountVec (fun i ↦ D.countOn_le_length I i)

@[simp] theorem card_leftNormaliseTJ (I : Finset V) :
    (D.leftNormaliseTJ I).card = I.card := by
  have hc : ∀ i : Fin d, D.countVec I i ≤ (D.chains i).length :=
    fun i ↦ D.countOn_le_length I i
  rw [leftNormaliseTJ, D.card_configOfCountVec hc]
  exact D.sum_countOn I

@[simp] theorem leftNormaliseTJ_idem (I : Finset V) :
    D.leftNormaliseTJ (D.leftNormaliseTJ I) = D.leftNormaliseTJ I := by
  rw [leftNormaliseTJ, D.countVec_leftNormaliseTJ, ← leftNormaliseTJ]

theorem leftNormaliseTJ_eq_of_countVec_eq {I J : Finset V} (h : D.countVec I = D.countVec J) :
    D.leftNormaliseTJ I = D.leftNormaliseTJ J := by
  rw [leftNormaliseTJ, leftNormaliseTJ, h]

private def leftNormalisePrefix (m : ℕ) (I : Finset V) : Finset V :=
  Finset.univ.biUnion fun i : Fin d ↦
    if i.val < m then chainPrefix (D.chains i) (D.countOn I i) else D.tokensOn I i

private theorem leftNormalisePrefix_zero (I : Finset V) : D.leftNormalisePrefix 0 I = I := by
  simp only [leftNormalisePrefix, Nat.not_lt_zero, ↓reduceIte]
  exact D.biUnion_tokensOn I

private theorem leftNormalisePrefix_self (I : Finset V) :
    D.leftNormalisePrefix d I = D.leftNormaliseTJ I := by
  simp only [leftNormalisePrefix, leftNormaliseTJ, configOfCountVec, countVec_apply]
  exact Finset.biUnion_congr rfl fun i _ ↦ by simp [i.isLt]

private theorem leftNormalisePrefix_piece_subset (m : ℕ) (I : Finset V) (i : Fin d) :
    (if i.val < m then chainPrefix (D.chains i) (D.countOn I i) else D.tokensOn I i) ⊆
      D.chainSet i := by
  split_ifs
  · exact chainPrefix_subset_toFinset _ _
  · exact Finset.inter_subset_right

private theorem leftNormalisePrefix_succ {m : ℕ} (hm : m < d) (I : Finset V) :
    let j : Fin d := ⟨m, hm⟩
    let S := D.leftNormalisePrefix m I
    (S \ D.chainSet j) ∪ chainPrefix (D.chains j) (S ∩ D.chainSet j).card =
      D.leftNormalisePrefix (m + 1) I := by
  intro j S
  have hjnot : ¬ (j.val < m) := by simp [j]
  have hS_inter : S ∩ D.chainSet j = D.tokensOn I j := by
    ext v; simp only [S, leftNormalisePrefix, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨i, hi⟩, hvj⟩
      have hij : i = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (D.disjoint_chainSet hne)
          (D.leftNormalisePrefix_piece_subset m I i hi) hvj
      rw [hij] at hi; simpa [hjnot] using hi
    · intro hv; refine ⟨⟨j, by simpa [hjnot] using hv⟩, (D.mem_tokensOn.mp hv).2⟩
  have hcount : (S ∩ D.chainSet j).card = D.countOn I j := by rw [hS_inter]; rfl
  rw [hcount]; ext v
  simp only [Finset.mem_union, Finset.mem_sdiff, leftNormalisePrefix, Finset.mem_biUnion,
    Finset.mem_univ, true_and, S]
  constructor
  · rintro (⟨⟨i, hi⟩, hvj⟩ | hvpref)
    · have hne : i ≠ j := by
        rintro rfl; simp only [hjnot, ↓reduceIte, D.mem_tokensOn] at hi; exact hvj hi.2
      have hlt_iff : i.val < m + 1 ↔ i.val < m := by
        have hval : i.val ≠ m := fun h ↦ hne (Fin.ext h)
        omega
      exact ⟨i, by simpa [hlt_iff] using hi⟩
    · exact ⟨j, by simp [j, hvpref]⟩
  · rintro ⟨i, hi⟩
    by_cases hij : i = j
    · rw [hij] at hi; right; simpa [j] using hi
    · left
      have hlt_iff : i.val < m + 1 ↔ i.val < m := by
        have hval : i.val ≠ m := fun h ↦ hij (Fin.ext h)
        omega
      have hi' : v ∈ if i.val < m then chainPrefix (D.chains i) (D.countOn I i)
          else D.tokensOn I i := by simpa [hlt_iff] using hi
      exact ⟨⟨i, hi'⟩, Finset.disjoint_left.mp (D.disjoint_chainSet hij)
        (D.leftNormalisePrefix_piece_subset m I i hi')⟩

/-- Every independent set `I` reaches its generalised left-normalisation $\mathrm{L}(I)$ under
Token Jumping (`tj.tex:99`). -/
theorem tokenJumpingReachable_leftNormaliseTJ {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    TokenJumpingReachable G I (D.leftNormaliseTJ I) := by
  have hprefix : ∀ m : ℕ, m ≤ d → TokenJumpingReachable G I (D.leftNormalisePrefix m I) := by
    intro m hm
    induction m with
    | zero => rw [D.leftNormalisePrefix_zero]; exact TokenJumpingReachable.refl hI
    | succ m ih =>
      have hm_lt : m < d := hm
      have hreach_m := ih (Nat.le_of_lt hm_lt)
      have hstep := tokenJumpingReachable_sdiff_union_chainPrefix
        (D.isNeighborhoodChain ⟨m, hm_lt⟩) hreach_m.isIndepSet_right
      simp_rw [← D.chainSet_def] at hstep
      rw [D.leftNormalisePrefix_succ hm_lt I] at hstep
      exact hreach_m.trans hstep
  rw [← D.leftNormalisePrefix_self I]
  exact hprefix d (le_refl d)

/-- Generalised left-normalisation preserves independence. -/
theorem isIndepSet_leftNormaliseTJ {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    G.IsIndepSet (D.leftNormaliseTJ I : Set V) :=
  (D.tokenJumpingReachable_leftNormaliseTJ hI).isIndepSet_right

end DilworthDecomposition

/-! ### 2. Candidate Count Vectors and Reduced Graph $\mathcal{H}_k$ (`tj.tex:101-103`) -/

/-- Single-transfer adjacency between count vectors `c` and `c'`: one token jumps from chain `i`
to a distinct chain `j`, decreasing `c i` by 1 and increasing `c j` by 1. -/
def CountVecAdj {d : ℕ} (c c' : Fin d → ℕ) : Prop :=
  ∃ i j : Fin d, i ≠ j ∧ c' i + 1 = c i ∧ c' j = c j + 1 ∧
    ∀ p : Fin d, p ≠ i → p ≠ j → c' p = c p

theorem countVecAdj_def {d : ℕ} (c c' : Fin d → ℕ) :
    CountVecAdj c c' =
      (∃ i j : Fin d, i ≠ j ∧ c' i + 1 = c i ∧ c' j = c j + 1 ∧
        ∀ p : Fin d, p ≠ i → p ≠ j → c' p = c p) := rfl

@[simp, grind =] theorem countVecAdj_iff {d : ℕ} {c c' : Fin d → ℕ} :
    CountVecAdj c c' ↔
      ∃ i j : Fin d, i ≠ j ∧ c' i + 1 = c i ∧ c' j = c j + 1 ∧
        ∀ p : Fin d, p ≠ i → p ≠ j → c' p = c p := Iff.rfl

instance instDecidableCountVecAdj {d : ℕ} (c c' : Fin d → ℕ) : Decidable (CountVecAdj c c') :=
  inferInstanceAs
    (Decidable (∃ i j : Fin d, i ≠ j ∧ c' i + 1 = c i ∧ c' j = c j + 1 ∧
      ∀ p : Fin d, p ≠ i → p ≠ j → c' p = c p))

theorem CountVecAdj.symm {d : ℕ} {c c' : Fin d → ℕ} (h : CountVecAdj c c') :
    CountVecAdj c' c := by
  rcases h with ⟨i, j, hij, hi, hj, hp⟩
  exact ⟨j, i, hij.symm, hj.symm, hi.symm, fun p hpi hpj ↦ (hp p hpj hpi).symm⟩

theorem CountVecAdj.ne {d : ℕ} {c c' : Fin d → ℕ} (h : CountVecAdj c c') : c ≠ c' := by
  rcases h with ⟨i, _, _, hi, _, _⟩
  intro heq; rw [heq] at hi; omega

namespace DilworthDecomposition

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : ℕ} (D : DilworthDecomposition G d)

/-- A candidate vector `c : Fin d → ℕ` is valid for `k` tokens if $0 \le c_i \le
\min(|X_i|, k)$ for all $i$, $\sum_{i=1}^d c_i = k$, and $\bigcup_{i=1}^d \{x_{i,1}, \ldots,
x_{i,c_i}\}$ is an independent set of `G`. -/
def IsValidCountVec (k : ℕ) (c : Fin d → ℕ) : Prop :=
  (∀ i : Fin d, c i ≤ min (D.chains i).length k) ∧
    (∑ i : Fin d, c i = k) ∧ G.IsIndepSet (D.configOfCountVec c : Set V)

theorem isValidCountVec_def (k : ℕ) (c : Fin d → ℕ) :
    D.IsValidCountVec k c =
      ((∀ i : Fin d, c i ≤ min (D.chains i).length k) ∧
        (∑ i : Fin d, c i = k) ∧ G.IsIndepSet (D.configOfCountVec c : Set V)) := rfl

@[simp, grind =] theorem isValidCountVec_iff {k : ℕ} {c : Fin d → ℕ} :
    D.IsValidCountVec k c ↔
      (∀ i : Fin d, c i ≤ min (D.chains i).length k) ∧
        (∑ i : Fin d, c i = k) ∧ G.IsIndepSet (D.configOfCountVec c : Set V) := Iff.rfl

instance instDecidableIsValidCountVec [DecidableRel G.Adj] (k : ℕ) (c : Fin d → ℕ) :
    Decidable (D.IsValidCountVec k c) :=
  inferInstanceAs
    (Decidable ((∀ i : Fin d, c i ≤ min (D.chains i).length k) ∧
      (∑ i : Fin d, c i = k) ∧ G.IsIndepSet (D.configOfCountVec c : Set V)))

theorem isValidCountVec_countVec {k : ℕ} {I : Finset V} (hI : IsIndepConfig G k I) :
    D.IsValidCountVec k (D.countVec I) := by
  refine ⟨fun i ↦ le_min (D.countOn_le_length I i) ?_, ?_,
    D.isIndepSet_leftNormaliseTJ hI.isIndepSet⟩
  · rw [D.countVec_apply, ← hI.card_eq]; exact D.countOn_le_card I i
  · simp only [countVec_apply]; rw [D.sum_countOn, hI.card_eq]

theorem isIndepConfig_configOfCountVec {k : ℕ} {c : Fin d → ℕ} (hc : D.IsValidCountVec k c) :
    IsIndepConfig G k (D.configOfCountVec c) := by
  refine ⟨hc.2.2, ?_⟩
  rw [D.card_configOfCountVec (fun i ↦ le_trans (hc.1 i) (min_le_left _ _)), hc.2.1]

/-- All candidate count vectors $\mathbf{c}$ with $0 \le c_i \le \min(|X_i|, k)$. -/
def candidateCountVecs (k : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i : Fin d ↦ Finset.range (min (D.chains i).length k + 1)

/-- The finite set of all valid `k`-token count vectors (`tj.tex:103`). -/
def validCountVecs [DecidableRel G.Adj] (k : ℕ) : Finset (Fin d → ℕ) :=
  (D.candidateCountVecs k).filter (D.IsValidCountVec k)

theorem mem_candidateCountVecs_iff {k : ℕ} {c : Fin d → ℕ} :
    c ∈ D.candidateCountVecs k ↔ ∀ i : Fin d, c i ≤ min (D.chains i).length k := by
  simp [candidateCountVecs, Fintype.mem_piFinset]

@[simp, grind =] theorem mem_validCountVecs_iff [DecidableRel G.Adj] {k : ℕ} {c : Fin d → ℕ} :
    c ∈ D.validCountVecs k ↔ D.IsValidCountVec k c := by
  simp only [validCountVecs, Finset.mem_filter, D.mem_candidateCountVecs_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.1, h⟩⟩

theorem card_candidateCountVecs (k : ℕ) :
    (D.candidateCountVecs k).card = ∏ i : Fin d, (min (D.chains i).length k + 1) := by
  simp [candidateCountVecs, Fintype.card_piFinset]

theorem card_candidateCountVecs_le (k : ℕ) : (D.candidateCountVecs k).card ≤ (k + 1) ^ d := by
  rw [D.card_candidateCountVecs]
  calc ∏ i : Fin d, (min (D.chains i).length k + 1)
      ≤ ∏ _ : Fin d, (k + 1) := by gcongr; exact min_le_right _ _
    _ = (k + 1) ^ d := by simp

theorem card_validCountVecs_le_prod [DecidableRel G.Adj] (k : ℕ) :
    (D.validCountVecs k).card ≤ ∏ i : Fin d, (min (D.chains i).length k + 1) := by
  rw [← D.card_candidateCountVecs]; exact Finset.card_filter_le _ _

theorem card_validCountVecs_le_pow [DecidableRel G.Adj] (k : ℕ) :
    (D.validCountVecs k).card ≤ (k + 1) ^ d :=
  le_trans (Finset.card_filter_le _ _) (D.card_candidateCountVecs_le k)

theorem card_validCountVecs_le_univ_pow [DecidableRel G.Adj] {k : ℕ}
    (hk : k ≤ Fintype.card V) : (D.validCountVecs k).card ≤ (Fintype.card V + 1) ^ d :=
  le_trans (D.card_validCountVecs_le_pow k) (Nat.pow_le_pow_left (Nat.succ_le_succ hk) d)

/-- The reduced graph $\mathcal{H}_k$ (`tj.tex:101`) whose vertices are valid $k$-token
left-normalised configurations represented by their count vectors, with edges given by
`CountVecAdj`. -/
def reducedGraphTJ (k : ℕ) : SimpleGraph {c : Fin d → ℕ // D.IsValidCountVec k c} where
  Adj x y := CountVecAdj x.1 y.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

@[simp, grind =] theorem reducedGraphTJ_adj {k : ℕ}
    {x y : {c : Fin d → ℕ // D.IsValidCountVec k c}} :
    (D.reducedGraphTJ k).Adj x y ↔ CountVecAdj x.1 y.1 := Iff.rfl

/-- Every edge in $\mathcal{H}_k$ corresponds to a valid single-step token jump between
left-normalised configurations (`tj.tex:101`). -/
theorem tokenJumpingStep_of_countVecAdj {k : ℕ} {c c' : Fin d → ℕ}
    (hc : D.IsValidCountVec k c) (hc' : D.IsValidCountVec k c') (hadj : CountVecAdj c c') :
    TokenJumpingStep G (D.configOfCountVec c) (D.configOfCountVec c') := by
  rcases hadj with ⟨i, j, hij, hi_eq, hj_eq, hp_eq⟩
  have hci_le : c i ≤ (D.chains i).length := le_trans (hc.1 i) (min_le_left _ _)
  have hcj'_le : c' j ≤ (D.chains j).length := le_trans (hc'.1 j) (min_le_left _ _)
  have hci'_lt : c' i < (D.chains i).length := by omega
  have hcj_lt : c j < (D.chains j).length := by omega
  set u : V := (D.chains i)[c' i]'hci'_lt
  set v : V := (D.chains j)[c j]'hcj_lt
  have hu_mem : u ∈ D.configOfCountVec c := by
    rw [D.mem_configOfCountVec]; exact ⟨i, getElem_mem_chainPrefix hci'_lt (by omega)⟩
  have hu_chain : u ∈ D.chainSet i := List.mem_toFinset.mpr (List.getElem_mem hci'_lt)
  have hv_chain : v ∈ D.chainSet j := List.mem_toFinset.mpr (List.getElem_mem hcj_lt)
  have hv_notMem : v ∉ D.configOfCountVec c := by
    intro hv
    have h1 : v ∈ D.configOfCountVec c ∩ D.chainSet j := Finset.mem_inter.mpr ⟨hv, hv_chain⟩
    rw [D.configOfCountVec_inter_chainSet] at h1
    exact getElem_notMem_chainPrefix_of_nodup (D.nodup j) hcj_lt (le_refl _) h1
  have hpref_i : chainPrefix (D.chains i) (c i) =
      insert u (chainPrefix (D.chains i) (c' i)) := by
    rw [← hi_eq]; exact chainPrefix_succ_of_nodup (D.nodup i) hci'_lt
  have hpref_j : chainPrefix (D.chains j) (c' j) =
      insert v (chainPrefix (D.chains j) (c j)) := by
    rw [hj_eq]; exact chainPrefix_succ_of_nodup (D.nodup j) hcj_lt
  have hu_not_pref : u ∉ chainPrefix (D.chains i) (c' i) :=
    getElem_notMem_chainPrefix_of_nodup (D.nodup i) hci'_lt (le_refl _)
  have hcfg_eq : D.configOfCountVec c' = insert v ((D.configOfCountVec c).erase u) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_erase, D.mem_configOfCountVec]
    constructor
    · rintro ⟨p, hpx⟩
      by_cases hpi : p = i
      · subst hpi
        exact Or.inr ⟨fun h ↦ hu_not_pref (h ▸ hpx), p, hpref_i ▸ Finset.mem_insert_of_mem hpx⟩
      · by_cases hpj : p = j
        · subst hpj; rw [hpref_j, Finset.mem_insert] at hpx
          rcases hpx with rfl | hpx'
          · exact Or.inl rfl
          · exact Or.inr ⟨fun h ↦ Finset.disjoint_left.mp (D.disjoint_chainSet hij)
              (h ▸ hu_chain) (chainPrefix_subset_toFinset _ _ hpx'), p, hpx'⟩
        · rw [hp_eq p hpi hpj] at hpx
          exact Or.inr ⟨fun h ↦ Finset.disjoint_left.mp (D.disjoint_chainSet hpi)
            (chainPrefix_subset_toFinset _ _ hpx) (h ▸ hu_chain), p, hpx⟩
    · rintro (rfl | ⟨hxu, p, hpx⟩)
      · exact ⟨j, by rw [hpref_j]; exact Finset.mem_insert_self v _⟩
      · refine ⟨p, ?_⟩
        by_cases hpi : p = i
        · subst hpi; rw [hpref_i, Finset.mem_insert] at hpx; exact hpx.resolve_left hxu
        · by_cases hpj : p = j
          · subst hpj; rw [hpref_j]; exact Finset.mem_insert_of_mem hpx
          · rwa [hp_eq p hpi hpj]
  exact ⟨hc.2.2, hc'.2.2, u, hu_mem, v, hv_notMem, hcfg_eq⟩

/-- Any single `TokenJumpingStep` either preserves the count vector (intra-chain jump) or
produces an edge in `CountVecAdj` (inter-chain jump) (`tj.tex:101`). -/
theorem eq_or_countVecAdj_of_tokenJumpingStep {S S' : Finset V}
    (hstep : TokenJumpingStep G S S') :
    D.countVec S = D.countVec S' ∨ CountVecAdj (D.countVec S) (D.countVec S') := by
  rcases hstep with ⟨_, _, u, huS, v, hvS, rfl⟩
  rcases D.cover u with ⟨i, hui⟩; rcases D.cover v with ⟨j, hvj⟩
  have hui_set : u ∈ D.chainSet i := D.mem_chainSet.mpr hui
  have hvj_set : v ∈ D.chainSet j := D.mem_chainSet.mpr hvj
  have hother : ∀ p : Fin d, p ≠ i → p ≠ j →
      D.countOn (insert v (S.erase u)) p = D.countOn S p := by
    intro p hpi hpj; simp only [countOn_def]; congr 1; ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨h1, hxp⟩ ↦ h1.elim
        (fun hxv ↦ (Finset.disjoint_left.mp (D.disjoint_chainSet hpj) hxp
          (hxv ▸ hvj_set)).elim)
        (fun ⟨_, hxS⟩ ↦ ⟨hxS, hxp⟩),
      fun ⟨hxS, hxp⟩ ↦ ⟨Or.inr ⟨fun hxu ↦ Finset.disjoint_left.mp (D.disjoint_chainSet hpi) hxp
        (hxu ▸ hui_set), hxS⟩, hxp⟩⟩
  by_cases hij : i = j
  · subst hij; left; ext p
    by_cases hpi : p = i
    · subst hpi; simp only [countVec_apply, countOn_def]
      have heq : insert v (S.erase u) ∩ D.chainSet p =
          insert v ((S ∩ D.chainSet p).erase u) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl (fun ⟨hxu, hxS⟩ ↦ Or.inr ⟨hxu, hxS, h2⟩),
          fun h ↦ h.elim (fun hxv ↦ ⟨Or.inl hxv, hxv ▸ hvj_set⟩)
            (fun ⟨hxu, hxS, hxp⟩ ↦ ⟨Or.inr ⟨hxu, hxS⟩, hxp⟩)⟩
      have hu_in : u ∈ S ∩ D.chainSet p := Finset.mem_inter.mpr ⟨huS, hui_set⟩
      have hv_not : v ∉ (S ∩ D.chainSet p).erase u :=
        fun h ↦ hvS (Finset.mem_inter.mp (Finset.mem_of_mem_erase h)).1
      rw [heq, Finset.card_insert_of_notMem hv_not, Finset.card_erase_add_one hu_in]
    · simp only [countVec_apply]; exact (hother p hpi hpi).symm
  · right; refine ⟨i, j, hij, ?_, ?_, hother⟩
    · simp only [countVec_apply, countOn_def]
      have heq : insert v (S.erase u) ∩ D.chainSet i = (S ∩ D.chainSet i).erase u := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun ⟨h1, hxi⟩ ↦ h1.elim
            (fun hxv ↦ (Finset.disjoint_left.mp (D.disjoint_chainSet hij) (hxv ▸ hxi)
              hvj_set).elim)
            (fun ⟨hxu, hxS⟩ ↦ ⟨hxu, hxS, hxi⟩),
          fun ⟨hxu, hxS, hxi⟩ ↦ ⟨Or.inr ⟨hxu, hxS⟩, hxi⟩⟩
      rw [heq]; exact Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨huS, hui_set⟩)
    · simp only [countVec_apply, countOn_def]
      have heq : insert v (S.erase u) ∩ D.chainSet j = insert v (S ∩ D.chainSet j) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun ⟨h1, hxj⟩ ↦ h1.elim Or.inl (fun ⟨_, hxS⟩ ↦ Or.inr ⟨hxS, hxj⟩),
          fun h ↦ h.elim (fun hxv ↦ ⟨Or.inl hxv, hxv ▸ hvj_set⟩)
            (fun ⟨hxS, hxj⟩ ↦ ⟨Or.inr ⟨fun hxu ↦
              Finset.disjoint_left.mp (D.disjoint_chainSet hij) hui_set (hxu ▸ hxj), hxS⟩, hxj⟩)⟩
      have hv_not : v ∉ S ∩ D.chainSet j := fun h ↦ hvS (Finset.mem_inter.mp h).1
      rw [heq, Finset.card_insert_of_notMem hv_not]

/-- **Equivalence with $\mathcal{H}_k$-Reachability (`tj.tex:101`)**:
For two $k$-token independent configurations `I` and `J`, $I \leftrightsquigarrow J$ under Token
Jumping if and only if $\boldsymbol{\nabla}(I)$ and $\boldsymbol{\nabla}(J)$ are in the same
connected component of the reduced graph $\mathcal{H}_k$. -/
theorem tokenJumpingReachable_iff_reducedGraphTJ_reachable {k : ℕ} {I J : Finset V}
    (hI : IsIndepConfig G k I) (hJ : IsIndepConfig G k J) :
    TokenJumpingReachable G I J ↔
      (D.reducedGraphTJ k).Reachable
        ⟨D.countVec I, D.isValidCountVec_countVec hI⟩
        ⟨D.countVec J, D.isValidCountVec_countVec hJ⟩ := by
  constructor
  · rintro ⟨_, hrel⟩
    have hgen : ∀ B : Finset V, Relation.ReflTransGen (TokenJumpingStep G) I B →
        ∀ hB : IsIndepConfig G k B,
          (D.reducedGraphTJ k).Reachable
            ⟨D.countVec I, D.isValidCountVec_countVec hI⟩
            ⟨D.countVec B, D.isValidCountVec_countVec hB⟩ := by
      intro B hIB
      induction hIB with
      | refl => intro _; exact Reachable.refl _
      | @tail B C hIB hBC ih =>
        intro hC
        have hBcard : B.card = k := (TokenJumpingReachable.card_eq ⟨hI.isIndepSet, hIB⟩).symm.trans
          hI.card_eq
        have hB : IsIndepConfig G k B := ⟨hBC.isIndepSet_left, hBcard⟩
        have hreachB := ih hB
        rcases D.eq_or_countVecAdj_of_tokenJumpingStep hBC with heq | hadj
        · have hsub : (⟨D.countVec B, D.isValidCountVec_countVec hB⟩ :
              {c : Fin d → ℕ // D.IsValidCountVec k c}) =
              ⟨D.countVec C, D.isValidCountVec_countVec hC⟩ := Subtype.ext heq
          exact hsub ▸ hreachB
        · exact hreachB.trans (Adj.reachable (show (D.reducedGraphTJ k).Adj _ _ from hadj))
    exact hgen J hrel hJ
  · intro hreach
    rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
    have hgen : ∀ a b : {c : Fin d → ℕ // D.IsValidCountVec k c},
        Relation.ReflTransGen (D.reducedGraphTJ k).Adj a b →
        TokenJumpingReachable G (D.configOfCountVec a.1) (D.configOfCountVec b.1) := by
      intro a b hab
      induction hab with
      | refl => exact TokenJumpingReachable.refl a.2.2.2
      | @tail x y _ hxy ih =>
        exact ih.trans (D.tokenJumpingStep_of_countVecAdj x.2 y.2 hxy).tokenJumpingReachable
    exact (D.tokenJumpingReachable_leftNormaliseTJ hI.isIndepSet).trans
      ((hgen _ _ hreach).trans (D.tokenJumpingReachable_leftNormaliseTJ hJ.isIndepSet).symm)

/-! ### 3. Computable $n^{O(d)}$-Time BFS Decision Procedure (`thm:xp`) -/

/-- One breadth-first frontier expansion step inside `D.validCountVecs k` along `CountVecAdj`. -/
def bfsStepXP [DecidableRel G.Adj] (k : ℕ) (acc : Finset (Fin d → ℕ)) : Finset (Fin d → ℕ) :=
  acc ∪ (D.validCountVecs k).filter (fun w ↦ ∃ x ∈ acc, CountVecAdj x w)

/-- Iterated BFS expansion for `n` rounds inside `D.validCountVecs k`. -/
def bfsIterXP [DecidableRel G.Adj] (k : ℕ) : ℕ → Finset (Fin d → ℕ) → Finset (Fin d → ℕ)
  | 0, acc => acc
  | n + 1, acc => bfsIterXP k n (D.bfsStepXP k acc)

private theorem subset_bfsStepXP [DecidableRel G.Adj] (k : ℕ) (acc : Finset (Fin d → ℕ)) :
    acc ⊆ D.bfsStepXP k acc :=
  Finset.subset_union_left

private theorem bfsStepXP_mono [DecidableRel G.Adj] (k : ℕ)
    {acc₁ acc₂ : Finset (Fin d → ℕ)} (h : acc₁ ⊆ acc₂) :
    D.bfsStepXP k acc₁ ⊆ D.bfsStepXP k acc₂ := by
  intro w hw
  rcases Finset.mem_union.mp hw with hw₁ | hw₂
  · exact Finset.mem_union_left _ (h hw₁)
  · rcases Finset.mem_filter.mp hw₂ with ⟨hw_mem, x, hx, hadj⟩
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw_mem, x, h hx, hadj⟩)

private theorem bfsIterXP_mono [DecidableRel G.Adj] (k : ℕ) (n : ℕ)
    {acc₁ acc₂ : Finset (Fin d → ℕ)} (h : acc₁ ⊆ acc₂) :
    D.bfsIterXP k n acc₁ ⊆ D.bfsIterXP k n acc₂ := by
  induction n generalizing acc₁ acc₂ with
  | zero => exact h
  | succ n ih => exact ih (D.bfsStepXP_mono k h)

private theorem bfsIterXP_succ_eq [DecidableRel G.Adj] (k n : ℕ) (acc : Finset (Fin d → ℕ)) :
    D.bfsIterXP k (n + 1) acc = D.bfsStepXP k (D.bfsIterXP k n acc) := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => exact ih (D.bfsStepXP k acc)

private theorem bfsIterXP_le_mono [DecidableRel G.Adj] (k : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    (acc : Finset (Fin d → ℕ)) : D.bfsIterXP k n₁ acc ⊆ D.bfsIterXP k n₂ acc := by
  induction hn with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih => rw [D.bfsIterXP_succ_eq]; exact ih.trans (D.subset_bfsStepXP k _)

private theorem bfsIterXP_mem_of_walk [DecidableRel G.Adj] {k : ℕ}
    {a b : {c : Fin d → ℕ // D.IsValidCountVec k c}} (p : (D.reducedGraphTJ k).Walk a b) :
    b.1 ∈ D.bfsIterXP k p.length {a.1} := by
  induction p with
  | nil => exact Finset.mem_singleton_self _
  | @cons u v _ hadj p ih =>
    have hstep : v.1 ∈ D.bfsStepXP k {u.1} := by
      refine Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨D.mem_validCountVecs_iff.mpr v.2, u.1,
          Finset.mem_singleton_self _, hadj⟩)
    exact D.bfsIterXP_mono k p.length (Finset.singleton_subset_iff.mpr hstep) ih

private theorem reachable_reducedGraphTJ_of_mem_bfsIterXP [DecidableRel G.Adj] {k : ℕ}
    {a : Fin d → ℕ} (ha : D.IsValidCountVec k a) (n : ℕ) :
    ∀ b ∈ D.bfsIterXP k n {a},
      ∃ hb : D.IsValidCountVec k b, (D.reducedGraphTJ k).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction n with
  | zero =>
    intro b hb; rcases Finset.mem_singleton.mp hb with rfl; exact ⟨ha, Reachable.refl _⟩
  | succ n ih =>
    rw [D.bfsIterXP_succ_eq]; intro b hb
    rcases Finset.mem_union.mp hb with hb_prev | hb_new
    · exact ih b hb_prev
    · rcases Finset.mem_filter.mp hb_new with ⟨hb_val, x, hx_prev, hadj⟩
      have hb' : D.IsValidCountVec k b := D.mem_validCountVecs_iff.mp hb_val
      rcases ih x hx_prev with ⟨hx', hreach⟩
      exact ⟨hb', hreach.trans (Adj.reachable (show (D.reducedGraphTJ k).Adj ⟨x, hx'⟩ ⟨b, hb'⟩
        from hadj))⟩

theorem mem_bfsIterXP_iff_reachable [DecidableRel G.Adj] {k : ℕ} {a b : Fin d → ℕ}
    (ha : D.IsValidCountVec k a) (hb : D.IsValidCountVec k b) :
    b ∈ D.bfsIterXP k (D.validCountVecs k).card {a} ↔
      (D.reducedGraphTJ k).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  constructor
  · exact fun hmem ↦ (D.reachable_reducedGraphTJ_of_mem_bfsIterXP ha _ b hmem).2
  · intro hreach
    rcases hreach.exists_isPath with ⟨p, hp⟩
    have hnodup := hp.support_nodup.map Subtype.coe_injective
    have hsub : (p.support.map Subtype.val).toFinset ⊆ D.validCountVecs k := by
      intro c hc; rcases List.mem_map.mp (List.mem_toFinset.mp hc) with ⟨x, _, rfl⟩
      exact D.mem_validCountVecs_iff.mpr x.2
    have hcard_le : p.support.length ≤ (D.validCountVecs k).card := by
      rw [← List.length_map Subtype.val, ← List.toFinset_card_of_nodup hnodup]
      exact Finset.card_le_card hsub
    have hlen : p.length ≤ (D.validCountVecs k).card := by
      have : p.length + 1 = p.support.length := by simp
      omega
    exact D.bfsIterXP_le_mono k hlen {a} (D.bfsIterXP_mem_of_walk p)

/-- Computable $n^{O(d)}$-time Token Jumping decision procedure on a $d$-chain Dilworth
decomposition (`thm:xp`, `tj.tex:103`), checking independence, equal size, and BFS reachability in
the reduced graph $\mathcal{H}_k$ over `D.validCountVecs I.card`. -/
def decideTokenJumpingXP [DecidableRel G.Adj] (I J : Finset V) : Bool :=
  decide (G.IsIndepSet (I : Set V)) && decide (G.IsIndepSet (J : Set V)) &&
    decide (I.card = J.card) &&
    decide (D.countVec J ∈ D.bfsIterXP I.card (D.validCountVecs I.card).card {D.countVec I})

/-- **Correctness of `decideTokenJumpingXP`**:
`D.decideTokenJumpingXP I J = true` if and only if `TokenJumpingReachable G I J`. -/
theorem decideTokenJumpingXP_eq_true_iff [DecidableRel G.Adj] (I J : Finset V) :
    D.decideTokenJumpingXP I J = true ↔ TokenJumpingReachable G I J := by
  simp only [decideTokenJumpingXP, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨hI, hJ, hcard, hbfs⟩
    have hIc : IsIndepConfig G I.card I := ⟨hI, rfl⟩
    have hJc : IsIndepConfig G I.card J := ⟨hJ, hcard.symm⟩
    exact (D.tokenJumpingReachable_iff_reducedGraphTJ_reachable hIc hJc).mpr
      ((D.mem_bfsIterXP_iff_reachable (D.isValidCountVec_countVec hIc)
        (D.isValidCountVec_countVec hJc)).mp hbfs)
  · intro hreach
    have hIc : IsIndepConfig G I.card I := ⟨hreach.isIndepSet_left, rfl⟩
    have hJc : IsIndepConfig G I.card J := ⟨hreach.isIndepSet_right, hreach.card_eq.symm⟩
    refine ⟨hIc.1, hJc.1, hreach.card_eq,
      (D.mem_bfsIterXP_iff_reachable (D.isValidCountVec_countVec hIc)
        (D.isValidCountVec_countVec hJc)).mpr
        ((D.tokenJumpingReachable_iff_reducedGraphTJ_reachable hIc hJc).mp hreach)⟩

/-- Computable `Decidable` instance for `TokenJumpingReachable G I J` via `decideTokenJumpingXP`. -/
def decidableTokenJumpingReachableXP [DecidableRel G.Adj] (I J : Finset V) :
    Decidable (TokenJumpingReachable G I J) :=
  decidable_of_iff (D.decideTokenJumpingXP I J = true) (D.decideTokenJumpingXP_eq_true_iff I J)

end DilworthDecomposition

/-- **Theorem 2 (`thm:xp`) on Dilworth-$d$ Graphs**:
For any finite simple graph `G` with `IsDilworthKGraph G d`, there exists a $d$-chain Dilworth
decomposition `D` such that `D.decideTokenJumpingXP I J` decides $I \leftrightsquigarrow J$ over
at most $\prod_{i=1}^d (\min(|X_i|, k) + 1) \le (k + 1)^d \le (n + 1)^d$ valid count vectors. -/
theorem exists_decideTokenJumpingXP_of_isDilworthKGraph
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hG : IsDilworthKGraph G d) :
    ∃ D : DilworthDecomposition G d,
      ∀ I J : Finset V,
        (D.decideTokenJumpingXP I J = true ↔ TokenJumpingReachable G I J) ∧
        (D.validCountVecs I.card).card ≤ ∏ i : Fin d, (min (D.chains i).length I.card + 1) ∧
        (D.validCountVecs I.card).card ≤ (I.card + 1) ^ d ∧
        (D.validCountVecs I.card).card ≤ (Fintype.card V + 1) ^ d := by
  rcases nonempty_dilworthDecomposition_iff.mpr hG with ⟨D⟩
  exact ⟨D, fun I J ↦ ⟨D.decideTokenJumpingXP_eq_true_iff I J,
    D.card_validCountVecs_le_prod I.card,
    D.card_validCountVecs_le_pow I.card,
    D.card_validCountVecs_le_univ_pow (Finset.card_le_univ I)⟩⟩

/-- **Theorem 2 (`thm:xp`) Parameterized by Dilworth Number (`intro.tex:73-76`, `tj.tex:92-104`)**:
For any $n$-vertex simple graph `G` of Dilworth number $\mathcal{D}(G) = d$, there exists a
$d$-chain Dilworth decomposition `D` such that `D.decideTokenJumpingXP I J` decides Token Jumping
reachability $I \leftrightsquigarrow J$ over a reduced state space of size at most
$\prod_{i=1}^d (\min(|X_i|, k) + 1) \le (k + 1)^d \le (n + 1)^d$. -/
theorem exists_decideTokenJumpingXP_of_dilworthNumber
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : dilworthNumber G = d) :
    ∃ D : DilworthDecomposition G d,
      ∀ I J : Finset V,
        (D.decideTokenJumpingXP I J = true ↔ TokenJumpingReachable G I J) ∧
        (D.validCountVecs I.card).card ≤ ∏ i : Fin d, (min (D.chains i).length I.card + 1) ∧
        (D.validCountVecs I.card).card ≤ (I.card + 1) ^ d ∧
        (D.validCountVecs I.card).card ≤ (Fintype.card V + 1) ^ d :=
  exists_decideTokenJumpingXP_of_isDilworthKGraph (hd ▸ dilworthNumber_le_iff.mp (le_refl _))

/-! ### 4. Concrete Dilworth-3 Non-Vacuity and Execution Witness ($K_{2,2,2}$) -/

section OctahedralWitness

open scoped Papers.arxiv_2607_10629

/-- Explicit 3-chain Dilworth decomposition of the canonical 6-vertex octahedral graph
`PaperLib.SimpleGraph.octahedralGraph 3` ($K_{2,2,2}$ on `Fin 3 × Fin 2`) using the three
antipodal pairs `[(0, 0), (0, 1)]`, `[(1, 0), (1, 1)]`, and `[(2, 0), (2, 1)]`. -/
def octahedralDecomp : DilworthDecomposition (PaperLib.SimpleGraph.octahedralGraph 3) 3 where
  chains := ![[(0, 0), (0, 1)], [(1, 0), (1, 1)], [(2, 0), (2, 1)]]
  nodup := fun i ↦ by fin_cases i <;> decide
  pairwise := fun i ↦ by fin_cases i <;> decide
  disjoint := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij <;> decide
  cover := fun v ↦ by
    rcases v with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

/-- Kernel-reduced positive witness on `octahedralDecomp` (using
`SimpleGraph.dilworthNumber_octahedralGraph_three` certifying
`(SimpleGraph.octahedralGraph 3).dilworthNumber = 3`):
1-token reconfiguration `{(0, 0)}` to `{(1, 0)}` succeeds via `decideTokenJumpingXP`. -/
theorem decideTokenJumpingXP_octahedralGraph_singleton :
    octahedralDecomp.decideTokenJumpingXP
      ({(0, 0)} : Finset (Fin 3 × Fin 2)) ({(1, 0)} : Finset (Fin 3 × Fin 2)) = true := by
  decide

/-- Kernel-reduced negative witness on `octahedralDecomp`: the two 2-token independent sets
`{(0, 0), (0, 1)}` and `{(1, 0), (1, 1)}` in $K_{2,2,2}$ are disconnected under Token Jumping. -/
theorem decideTokenJumpingXP_octahedralGraph_pair :
    octahedralDecomp.decideTokenJumpingXP
      ({(0, 0), (0, 1)} : Finset (Fin 3 × Fin 2))
      ({(1, 0), (1, 1)} : Finset (Fin 3 × Fin 2)) = false := by
  decide

end OctahedralWitness

end Papers.arxiv_2607_10629

end
