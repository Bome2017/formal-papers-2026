module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wangjun Yuan, "Limiting moments of sample
covariance matrices from large fold tensor vectors", arXiv:2610.33687 (v1),
https://arxiv.org/abs/2610.33687. Original paper copyright (c) 2026 Wangjun Yuan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import Papers.arxiv_2610_33687.Defs

/-!
# Moment Graphs: Sequence Factorization, Vertex Bounds, and Block Deletion

Combinatorics of $s$-sequences, canonical factorization, moment-graph invariance, vertex splitting,
simplified-graph connectivity, vertex-sum bounds, and interior
consecutive-block deletion (`\label{prop-Sn-recursion}`, part 1).

## Main declarations
- `biUnion_sSeqFinset_eq_univ`, `pairwiseDisjoint_sSeqFinset`,
  `sSeqEquivCanonicalProdEmb`, `card_filter_seqEquiv`,
  `sum_univ_eq_sum_canonicalSeq_embedSeq`,
  `prod_embedSeq_eq_prod_pow_seqDeg`: decomposition of $[m]^p$ into $s$-sequences
  and unique canonical-sequence factorization.
- `walkEntryMoment_embedSeq`, `singleFactorMoment_embedSeq`,
  `singleFactorMoment_eq_sum_canonicalSeq`,
  `integral_trace_tensorSampleCov_pow_eq_sum_canonicalSeq`: embedding invariance
  of $E(i, \alpha)$ and $S_n(\alpha)$ and canonical raw-moment sums.
- `exists_glueIVerticesByPartition_splitIVertexSeq_val_eq`,
  `isBalancedMomentGraph_splitIVertexSeq_iff`,
  `connected_simplifiedGraph`, `sum_reducedEdgeMult_eq`:
  gluing-reverses-splitting recovery, balanced-graph criterion for $i$-vertex splitting,
  connectedness of $g^{\mathrm{simp}}(i, \alpha)$, and total reduced edge multiplicity.
- `vertex_sum_le_succ_of_isBalancedMomentGraph`,
  `isBalancedMomentGraph_and_vertex_sum_eq_iff_isLeadingTreeMomentGraph`,
  `vertex_sum_le_of_isUnbalancedMomentGraph`: vertex-sum bounds for balanced,
  leading-tree, and unbalanced moment graphs.
- `exists_interior_consecutive_block_of_isNoncrossingSeq`,
  `skipInterval`, `deleteBlockSeq`,
  `deleteBlockCanonicalSeq`, `seqDeg_deleteBlockSeq_eq`,
  `upEdgeMult_sub_downEdgeMult_of_block_eq_Icc`,
  `downEdgeMult_deleteBlockSeq_eq`,
  `upEdgeMult_deleteBlockSeq_eq`: interior consecutive-block existence, deletion
  operators, and edge-multiplicity preservation under block deletion.

## Source correspondence
- `Limiting_moments_20261024_arXiv.tex` (`arXiv:2610.33687v1`):
  - Section 2.1: `\label{eq-0.3}`, and
    splitting/gluing inversion remark.
  - Section 2.2: `\label{Rmk-glue-split-Delta(1)}`,
    `\label{Rmk-red-simp-properties}`.
  - Section 3: `\label{eq-Sn-canonical-sum}`, `\label{lem-yuan-vertex-bound}`.

## Formalization notes
None.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2610_33687

/-! ### Section 2.1: Sequence Decomposition, Canonical Factorization, and Moment Invariance -/

section SequenceDecomposition

/-- For $p \ge 1$, every $\alpha : \mathrm{Fin}\, p \to \mathrm{Fin}\, m$ has $1 \le |\alpha|
\le p$. -/
theorem mem_Icc_seqCard {p m : ℕ} (hp : 1 ≤ p) (α : Fin p → Fin m) :
    seqCard α ∈ Finset.Icc 1 p := by
  rw [seqCard_def, Finset.mem_Icc]
  exact ⟨Finset.one_le_card.mpr ⟨α ⟨0, hp⟩, Finset.mem_image_of_mem α (Finset.mem_univ _)⟩,
    Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])⟩

/-- The $s$-sequence sets $\mathcal{J}_{s,p}(m)$ are pairwise disjoint across $s \in \mathbb{N}$. -/
theorem pairwiseDisjoint_sSeqFinset (p m : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint fun s ↦ sSeqFinset s p m :=
  fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_sSeqFinset.mp h₁).symm.trans (mem_sSeqFinset.mp h₂))

/-- Decomposition $[m]^p = \bigsqcup_{s=1}^p \mathcal{J}_{s,p}(m)$ for $p \ge 1$. -/
theorem biUnion_sSeqFinset_eq_univ {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    (Finset.Icc 1 p).biUnion (fun s ↦ sSeqFinset s p m) = Finset.univ := by
  ext α; simp only [Finset.mem_biUnion, mem_sSeqFinset, Finset.mem_univ, iff_true]
  exact ⟨seqCard α, mem_Icc_seqCard hp α, rfl⟩

/-- Every canonical $s$-sequence of length $p$ satisfies $s \le p$. -/
theorem le_of_mem_canonicalSeqFinset {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqFinset s p) : s ≤ p := by
  rw [← (mem_canonicalSeqFinset.mp hα).seqCard_eq, seqCard_def]
  exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])

private lemma canonicalSeq_lt_exists {s p : ℕ} {α : Fin p → Fin s} (hα : IsCanonicalSeq α) :
    ∀ (u : Fin p) {k : ℕ}, k < (α u : ℕ) → ∃ w < u, (α w : ℕ) = k := by
  intro u; induction hn : (u : ℕ) using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    intro k hk
    rcases (isCanonicalSeq_iff.mp hα).2 u with h0 | ⟨v, hvu, hle⟩
    · omega
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (hk.trans_le hle)) with rfl | hlt
      · exact ⟨v, hvu, rfl⟩
      · obtain ⟨w, hwv, hwk⟩ := ih (v : ℕ) (hn ▸ hvu) v rfl hlt; exact ⟨w, hwv.trans hvu, hwk⟩

/-- Two canonical sequences of length $p$ with the same equality kernel have identical numerical
entries at every position. -/
theorem IsCanonicalSeq.val_eq_of_eq_iff {s r p : ℕ} {α : Fin p → Fin s} {β : Fin p → Fin r}
    (hα : IsCanonicalSeq α) (hβ : IsCanonicalSeq β)
    (heq : ∀ u v : Fin p, α u = α v ↔ β u = β v) (u : Fin p) :
    (α u : ℕ) = (β u : ℕ) := by
  induction hn : (u : ℕ) using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    by_cases hex : ∃ v < u, α u = α v
    · obtain ⟨v, hvu, huv⟩ := hex; rw [huv, (heq u v).mp huv]
      exact ih (v : ℕ) (hn ▸ hvu) v rfl
    · push Not at hex
      have hexβ : ∀ v < u, β u ≠ β v := fun v hvu hβuv ↦ hex v hvu ((heq u v).mpr hβuv)
      rcases lt_trichotomy (α u : ℕ) (β u : ℕ) with hlt | hval | hgt
      · obtain ⟨w, hwu, hwk⟩ := canonicalSeq_lt_exists hβ u hlt
        exact absurd (Fin.ext ((ih (w : ℕ) (hn ▸ hwu) w rfl).trans hwk).symm) (hex w hwu)
      · exact hval
      · obtain ⟨w, hwu, hwk⟩ := canonicalSeq_lt_exists hα u hgt
        exact absurd (Fin.ext ((ih (w : ℕ) (hn ▸ hwu) w rfl).symm.trans hwk).symm) (hexβ w hwu)

/-- Two canonical sequences of alphabet size $s$ with the same equality kernel are equal. -/
theorem IsCanonicalSeq.eq_of_eq_iff {s p : ℕ} {α β : Fin p → Fin s}
    (hα : IsCanonicalSeq α) (hβ : IsCanonicalSeq β)
    (heq : ∀ u v : Fin p, α u = α v ↔ β u = β v) : α = β :=
  funext fun u ↦ Fin.ext (hα.val_eq_of_eq_iff hβ heq u)

/-- Casting the codomain of a canonical sequence along $s = r$ preserves `IsCanonicalSeq`. -/
theorem IsCanonicalSeq.finCast {s r p : ℕ} (h : s = r) {α : Fin p → Fin s}
    (hα : IsCanonicalSeq α) : IsCanonicalSeq (fun u ↦ Fin.cast h (α u)) := by subst h; exact hα

/-- Embedding a sequence along an injection preserves `seqCard`. -/
@[simp, grind =]
theorem seqCard_embedSeq {s p m : ℕ} (φ : Fin s ↪ Fin m) (α₀ : Fin p → Fin s) :
    seqCard (embedSeq φ α₀) = seqCard α₀ := by
  rw [seqCard_def, seqCard_def]
  have himg : Finset.univ.image (embedSeq φ α₀) = (Finset.univ.image α₀).map φ := by
    ext x; simp [embedSeq_apply]
  rw [himg, Finset.card_map]

/-- Embedding a canonical $s$-sequence along $\varphi : \mathrm{Fin}\, s \hookrightarrow
\mathrm{Fin}\, m$ yields an $s$-sequence in $\mathcal{J}_{s,p}(m)$. -/
theorem embedSeq_mem_sSeqFinset {s p m : ℕ} (φ : Fin s ↪ Fin m) {α₀ : Fin p → Fin s}
    (hα₀ : α₀ ∈ canonicalSeqFinset s p) : embedSeq φ α₀ ∈ sSeqFinset s p m := by
  rw [mem_sSeqFinset, seqCard_embedSeq, (mem_canonicalSeqFinset.mp hα₀).seqCard_eq]

/-- Canonicalizing an embedded canonical sequence recovers its numerical entries pointwise. -/
theorem canonicalizeSeq_embedSeq_val {s p m : ℕ} (φ : Fin s ↪ Fin m) {α₀ : Fin p → Fin s}
    (hα₀ : IsCanonicalSeq α₀) (u : Fin p) :
    (canonicalizeSeq (embedSeq φ α₀) u : ℕ) = (α₀ u : ℕ) :=
  (isCanonicalSeq_canonicalizeSeq _).val_eq_of_eq_iff hα₀
    (fun x y ↦ by simp [canonicalizeSeq_eq_iff, φ.injective.eq_iff]) u

private lemma card_image_eq_of_mem_sSeqFinset {s p m : ℕ} {α : Fin p → Fin m}
    (hα : α ∈ sSeqFinset s p m) : #(Finset.univ.image α) = s := by
  rw [← seqCard_def, ← mem_sSeqFinset]; exact hα

/-- Unique canonical factorization bijection $\mathcal{J}_{s,p}(m) \simeq \mathcal{C}_{s,p} \times
(\mathrm{Fin}\, s \hookrightarrow \mathrm{Fin}\, m)$. -/
noncomputable def sSeqEquivCanonicalProdEmb (s p m : ℕ) :
    {α : Fin p → Fin m // α ∈ sSeqFinset s p m} ≃
      {α₀ : Fin p → Fin s // α₀ ∈ canonicalSeqFinset s p} × (Fin s ↪ Fin m) where
  toFun α :=
    let hcard := card_image_eq_of_mem_sSeqFinset α.2
    (⟨fun u ↦ Fin.cast hcard (canonicalizeSeq α.1 u),
        mem_canonicalSeqFinset.mpr ((isCanonicalSeq_canonicalizeSeq α.1).finCast hcard)⟩,
      (Fin.castOrderIso hcard.symm).toEquiv.toEmbedding.trans (canonicalizeEmbedding α.1))
  invFun p := ⟨embedSeq p.2 p.1.1, embedSeq_mem_sSeqFinset p.2 p.1.2⟩
  left_inv α := Subtype.ext <| funext fun u ↦ by simp [embedSeq_apply]
  right_inv := by
    rintro ⟨⟨α₀, hα₀⟩, φ⟩
    have hcan : IsCanonicalSeq α₀ := mem_canonicalSeqFinset.mp hα₀
    let hcard := card_image_eq_of_mem_sSeqFinset (embedSeq_mem_sSeqFinset φ hα₀)
    have hα₀_eq : (fun u ↦ Fin.cast hcard (canonicalizeSeq (embedSeq φ α₀) u)) = α₀ :=
      funext fun u ↦ Fin.ext (canonicalizeSeq_embedSeq_val φ hcan u)
    refine Prod.ext (Subtype.ext hα₀_eq) (Function.Embedding.ext fun b ↦ ?_)
    obtain ⟨u, rfl⟩ := (isCanonicalSeq_iff.mp hcan).1 b
    have hu : Fin.cast hcard.symm (α₀ u) = canonicalizeSeq (embedSeq φ α₀) u :=
      Fin.ext (canonicalizeSeq_embedSeq_val φ hcan u).symm
    change canonicalizeEmbedding (embedSeq φ α₀) (Fin.cast hcard.symm (α₀ u)) = φ (α₀ u)
    rw [hu, canonicalizeEmbedding_canonicalizeSeq, embedSeq_apply]

@[simp]
theorem sSeqEquivCanonicalProdEmb_symm_apply {s p m : ℕ}
    (x : {α₀ : Fin p → Fin s // α₀ ∈ canonicalSeqFinset s p} × (Fin s ↪ Fin m)) :
    ((sSeqEquivCanonicalProdEmb s p m).symm x).1 = embedSeq x.2 x.1.1 := by rfl

@[simp]
theorem embedSeq_sSeqEquivCanonicalProdEmb {s p m : ℕ}
    (α : {α : Fin p → Fin m // α ∈ sSeqFinset s p m}) :
    embedSeq (sSeqEquivCanonicalProdEmb s p m α).2 (sSeqEquivCanonicalProdEmb s p m α).1.1 =
      α.1 :=
  congrArg Subtype.val ((sSeqEquivCanonicalProdEmb s p m).left_inv α)

/-- Decidability of sequence equivalence `SeqEquiv`. -/
instance instDecidableSeqEquiv {p m : ℕ} (α β : Fin p → Fin m) : Decidable (SeqEquiv α β) := by
  rw [seqEquiv_def]; infer_instance

private lemma exists_perm_comp_embedding {s m : ℕ} (φ₁ φ₂ : Fin s ↪ Fin m) :
    ∃ π : Equiv.Perm (Fin m), ∀ a : Fin s, π (φ₁ a) = φ₂ a := by
  classical
  let eOn : ↥(Set.range φ₁) ≃ ↥(Set.range φ₂) :=
    (Equiv.ofInjective φ₁ φ₁.injective).symm.trans (Equiv.ofInjective φ₂ φ₂.injective)
  have hcardOff : Fintype.card ↥(Set.range φ₁)ᶜ = Fintype.card ↥(Set.range φ₂)ᶜ := by
    have hcardOn := Fintype.card_congr eOn
    have h₁ := Fintype.card_compl_set (Set.range φ₁)
    have h₂ := Fintype.card_compl_set (Set.range φ₂)
    omega
  let π : Equiv.Perm (Fin m) := (Equiv.Set.sumCompl (Set.range φ₁)).symm.trans
    ((Equiv.sumCongr eOn (Fintype.equivOfCardEq hcardOff)).trans
      (Equiv.Set.sumCompl (Set.range φ₂)))
  refine ⟨π, fun a ↦ ?_⟩
  change (Equiv.Set.sumCompl (Set.range φ₂))
    ((Equiv.sumCongr eOn (Fintype.equivOfCardEq hcardOff))
      ((Equiv.Set.sumCompl (Set.range φ₁)).symm (φ₁ a))) = φ₂ a
  have hmem : φ₁ a ∈ Set.range φ₁ := ⟨a, rfl⟩
  rw [Equiv.Set.sumCompl_symm_apply_of_mem hmem, Equiv.sumCongr_apply, Sum.map_inl]
  have heOn : eOn ⟨φ₁ a, hmem⟩ = ⟨φ₂ a, ⟨a, rfl⟩⟩ := Subtype.ext <| by dsimp [eOn]; simp
  rw [heOn]; rfl

/-- Every $s$-sequence $\alpha \in \mathcal{J}_{s,p}(m)$ has $m(m-1)\cdots(m-s+1)$ equivalent
sequences in $[m]^p$. -/
theorem card_filter_seqEquiv {s p m : ℕ} {α : Fin p → Fin m} (hα : α ∈ sSeqFinset s p m) :
    #{β : Fin p → Fin m | SeqEquiv α β} = Nat.descFactorial m s := by
  let pair := sSeqEquivCanonicalProdEmb s p m ⟨α, hα⟩
  let α₀ : Fin p → Fin s := pair.1.1
  have hα₀ : α₀ ∈ canonicalSeqFinset s p := pair.1.2
  let φ₀ : Fin s ↪ Fin m := pair.2
  have hα_eq : α = embedSeq φ₀ α₀ := (embedSeq_sSeqEquivCanonicalProdEmb ⟨α, hα⟩).symm
  rw [hα_eq]
  have hsurj : Function.Surjective α₀ := (isCanonicalSeq_iff.mp (mem_canonicalSeqFinset.mp hα₀)).1
  have himg : ({β : Fin p → Fin m | SeqEquiv (embedSeq φ₀ α₀) β} : Finset (Fin p → Fin m)) =
      Finset.univ.image (fun φ : Fin s ↪ Fin m ↦ embedSeq φ α₀) := by
    ext β; simp only [Finset.mem_filter, Finset.mem_univ, true_and, seqEquiv_iff, Finset.mem_image]
    refine ⟨fun ⟨π, hπ⟩ ↦ ⟨φ₀.trans π.toEmbedding, funext fun j ↦ ?_⟩, fun ⟨φ, hφ⟩ ↦ ?_⟩
    · rw [embedSeq_apply, hπ j, embedSeq_apply]; rfl
    · subst hφ; obtain ⟨π, hπ⟩ := exists_perm_comp_embedding φ₀ φ
      exact ⟨π, fun j ↦ by rw [embedSeq_apply, embedSeq_apply, hπ (α₀ j)]⟩
  have hinj : Function.Injective (fun φ : Fin s ↪ Fin m ↦ embedSeq φ α₀) := fun φ₁ φ₂ h ↦
    Function.Embedding.ext fun a ↦ by
      obtain ⟨u, rfl⟩ := hsurj a
      exact (embedSeq_apply φ₁ α₀ u).symm.trans ((congrFun h u).trans (embedSeq_apply φ₂ α₀ u))
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin]

/-- Summation over $[m]^p$ decomposed by $s$-sequence cardinality, canonical representative
$\alpha_0 \in \mathcal{C}_{s,p}$, and embedding $\varphi : \mathrm{Fin}\, s \hookrightarrow
\mathrm{Fin}\, m$ for $p \ge 1$. -/
theorem sum_univ_eq_sum_canonicalSeq_embedSeq {M : Type*} [AddCommMonoid M] {p m : ℕ}
    (hp : 1 ≤ p) (F : (Fin p → Fin m) → M) :
    ∑ α : Fin p → Fin m, F α =
      ∑ s ∈ Finset.Icc 1 p, ∑ α₀ ∈ canonicalSeqFinset s p,
        ∑ φ : Fin s ↪ Fin m, F (embedSeq φ α₀) := by
  conv_lhs => rw [(biUnion_sSeqFinset_eq_univ hp m).symm]
  rw [Finset.sum_biUnion ((pairwiseDisjoint_sSeqFinset p m).subset (Set.subset_univ _))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_coe_sort (sSeqFinset s p m) F,
    ← (sSeqEquivCanonicalProdEmb s p m).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [sSeqEquivCanonicalProdEmb_symm_apply]
  exact Finset.sum_coe_sort (canonicalSeqFinset s p)
    (fun α₀ ↦ ∑ φ : Fin s ↪ Fin m, F (embedSeq φ α₀))

/-- Product along an embedded sequence grouped by letter frequencies $\deg_a(\alpha_0)$. -/
theorem prod_embedSeq_eq_prod_pow_seqDeg {M : Type*} [CommMonoid M] {s p m : ℕ}
    (f : Fin m → M) (φ : Fin s ↪ Fin m) (α₀ : Fin p → Fin s) :
    ∏ t : Fin p, f (φ (α₀ t)) = ∏ a : Fin s, f (φ a) ^ seqDeg a α₀ := by
  rw [← Finset.prod_fiberwise (s := (Finset.univ : Finset (Fin p))) α₀ (fun t ↦ f (φ (α₀ t)))]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Finset.prod_congr rfl (g := fun _ ↦ f (φ a))
    (fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]), Finset.prod_const, seqDeg_def]

@[simp, grind =]
theorem downEdgeMult_embedSeq {p r s m n : ℕ} (ψ : Fin r ↪ Fin n) (φ : Fin s ↪ Fin m)
    (i₀ : Fin p → Fin r) (α₀ : Fin p → Fin s) (a : Fin s) (b : Fin r) :
    downEdgeMult (embedSeq ψ i₀) (embedSeq φ α₀) (φ a) (ψ b) = downEdgeMult i₀ α₀ a b := by
  simp [downEdgeMult_def, φ.injective.eq_iff, ψ.injective.eq_iff]

@[simp, grind =]
theorem upEdgeMult_embedSeq {p r s m n : ℕ} (ψ : Fin r ↪ Fin n) (φ : Fin s ↪ Fin m)
    (i₀ : Fin p → Fin r) (α₀ : Fin p → Fin s) (a : Fin s) (b : Fin r) :
    upEdgeMult (embedSeq ψ i₀) (embedSeq φ α₀) (φ a) (ψ b) = upEdgeMult i₀ α₀ a b := by
  simp [upEdgeMult_def, φ.injective.eq_iff, ψ.injective.eq_iff]

@[simp]
theorem embedSeq_refl {p m : ℕ} (α : Fin p → Fin m) :
    embedSeq (Function.Embedding.refl (Fin m)) α = α := funext fun u ↦ embedSeq_apply _ _ u

theorem downEdgeMult_embedSeq_eq_zero_of_notMem {p r s m n : ℕ} (ψ : Fin r ↪ Fin n)
    (φ : Fin s ↪ Fin m) (i₀ : Fin p → Fin r) (α₀ : Fin p → Fin s) {a : Fin m} {b : Fin n}
    (h : a ∉ (Finset.univ : Finset (Fin s)).map φ ∨ b ∉ (Finset.univ : Finset (Fin r)).map ψ) :
    downEdgeMult (embedSeq ψ i₀) (embedSeq φ α₀) a b = 0 := by
  rw [downEdgeMult_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro u - ⟨ha, hb⟩; rw [embedSeq_apply] at ha hb
  exact h.elim (fun ha' ↦ ha' (Finset.mem_map.mpr ⟨α₀ u, Finset.mem_univ _, ha⟩))
    (fun hb' ↦ hb' (Finset.mem_map.mpr ⟨i₀ u, Finset.mem_univ _, hb⟩))

theorem upEdgeMult_embedSeq_eq_zero_of_notMem {p r s m n : ℕ} (ψ : Fin r ↪ Fin n)
    (φ : Fin s ↪ Fin m) (i₀ : Fin p → Fin r) (α₀ : Fin p → Fin s) {a : Fin m} {b : Fin n}
    (h : a ∉ (Finset.univ : Finset (Fin s)).map φ ∨ b ∉ (Finset.univ : Finset (Fin r)).map ψ) :
    upEdgeMult (embedSeq ψ i₀) (embedSeq φ α₀) a b = 0 := by
  rw [upEdgeMult_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro u - ⟨ha, hb⟩; rw [embedSeq_apply] at ha hb
  exact h.elim (fun ha' ↦ ha' (Finset.mem_map.mpr ⟨α₀ (finRotate p u), Finset.mem_univ _, ha⟩))
    (fun hb' ↦ hb' (Finset.mem_map.mpr ⟨i₀ u, Finset.mem_univ _, hb⟩))

/-- Embedding invariance of the closed-walk entry expectation $E(i, \alpha)$ under injective
relabelings of both vertex lines. -/
@[simp]
theorem walkEntryMoment_embedSeq {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ) (P : Measure Ω)
    [IsProbabilityMeasure P] {p r s m n : ℕ} (ψ : Fin r ↪ Fin n) (φ : Fin s ↪ Fin m)
    (i₀ : Fin p → Fin r) (α₀ : Fin p → Fin s) :
    walkEntryMoment ξ P (embedSeq ψ i₀) (embedSeq φ α₀) = walkEntryMoment ξ P i₀ α₀ := by
  rw [walkEntryMoment_eq_prod, walkEntryMoment_eq_prod]
  let G : Fin m → Fin n → ℂ := fun a b ↦
    ∫ ω, star (ξ ω) ^ downEdgeMult (embedSeq ψ i₀) (embedSeq φ α₀) a b *
      ξ ω ^ upEdgeMult (embedSeq ψ i₀) (embedSeq φ α₀) a b ∂P
  change (∏ a : Fin m, ∏ b : Fin n, G a b) = _
  have ha_sub : (∏ a : Fin m, ∏ b : Fin n, G a b) =
      ∏ a ∈ (Finset.univ : Finset (Fin s)).map φ, ∏ b : Fin n, G a b :=
    (Finset.prod_subset (Finset.subset_univ _) fun a _ ha ↦ Finset.prod_eq_one fun b _ ↦ by
      simp [G, downEdgeMult_embedSeq_eq_zero_of_notMem ψ φ i₀ α₀ (Or.inl ha),
        upEdgeMult_embedSeq_eq_zero_of_notMem ψ φ i₀ α₀ (Or.inl ha)]).symm
  rw [ha_sub, Finset.prod_map]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hb_sub : (∏ b : Fin n, G (φ a) b) =
      ∏ b ∈ (Finset.univ : Finset (Fin r)).map ψ, G (φ a) b :=
    (Finset.prod_subset (Finset.subset_univ _) fun b _ hb ↦ by
      simp [G, downEdgeMult_embedSeq_eq_zero_of_notMem ψ φ i₀ α₀ (Or.inr hb),
        upEdgeMult_embedSeq_eq_zero_of_notMem ψ φ i₀ α₀ (Or.inr hb)]).symm
  rw [hb_sub, Finset.prod_map]; exact Finset.prod_congr rfl fun b _ ↦ by simp [G]

/-- Equivalence of $\Delta(p; \alpha)$-graphs preserves the closed-walk expectation
$E(i, \alpha)$. -/
theorem walkEntryMoment_eq_of_momentGraphEquiv {Ω : Type*} [MeasurableSpace Ω] (ξ : Ω → ℂ)
    (P : Measure Ω) [IsProbabilityMeasure P] {p m n : ℕ} {i i' : Fin p → Fin n}
    {α α' : Fin p → Fin m} (h : MomentGraphEquiv i α i' α') :
    walkEntryMoment ξ P i α = walkEntryMoment ξ P i' α' := by
  rw [momentGraphEquiv_iff, seqEquiv_iff, seqEquiv_iff] at h
  obtain ⟨⟨π₁, hπ₁⟩, ⟨π₂, hπ₂⟩⟩ := h
  rw [funext fun j ↦ (hπ₁ j).trans (embedSeq_apply π₁.toEmbedding i j).symm,
    funext fun j ↦ (hπ₂ j).trans (embedSeq_apply π₂.toEmbedding α j).symm,
    walkEntryMoment_embedSeq]

/-- Embedding invariance $S_n(\varphi(\alpha_0)) = S_n(\alpha_0)$ of the single-factor moment
under admissible base entries. -/
@[simp]
theorem singleFactorMoment_embedSeq {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P) (n : ℕ) {s p m : ℕ}
    (φ : Fin s ↪ Fin m) (α₀ : Fin p → Fin s) :
    singleFactorMoment ξ P n (embedSeq φ α₀) = singleFactorMoment ξ P n α₀ := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [singleFactorMoment_def]
  · rw [singleFactorMoment_eq_sum_walkEntryMoment hξ hp,
      singleFactorMoment_eq_sum_walkEntryMoment hξ hp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := walkEntryMoment_embedSeq ξ P (Function.Embedding.refl (Fin n)) φ i α₀
    rwa [embedSeq_refl] at h

/-- Canonical decomposition of the single-factor moment
$S_n(\alpha) = \sum_{r=1}^p n(n-1)\cdots(n-r+1) \sum_{i \in \mathcal{C}_{r,p}} E(i, \alpha)$
for $p \ge 1$. -/
theorem singleFactorMoment_eq_sum_canonicalSeq {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P) {n p m : ℕ}
    (hp : 1 ≤ p) (α : Fin p → Fin m) :
    singleFactorMoment ξ P n α =
      ∑ r ∈ Finset.Icc 1 p, (Nat.descFactorial n r : ℂ) *
        ∑ i ∈ canonicalSeqFinset r p, walkEntryMoment ξ P i α := by
  rw [singleFactorMoment_eq_sum_walkEntryMoment hξ hp,
    sum_univ_eq_sum_canonicalSeq_embedSeq hp (fun i ↦ walkEntryMoment ξ P i α)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
  have hcon : (∑ ψ : Fin r ↪ Fin n, walkEntryMoment ξ P (embedSeq ψ i₀) α) =
      ∑ _ψ : Fin r ↪ Fin n, walkEntryMoment ξ P i₀ α :=
    Finset.sum_congr rfl fun ψ _ ↦ by
      have h := walkEntryMoment_embedSeq ξ P ψ (Function.Embedding.refl (Fin m)) i₀ α
      rwa [embedSeq_refl] at h
  rw [hcon, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin, nsmul_eq_mul]

/-- Exact raw moment formula grouped by canonical sequences $\alpha \in \mathcal{C}_{s,p}$ for
$p \ge 1$. -/
theorem integral_trace_tensorSampleCov_pow_eq_sum_canonicalSeq {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P)
    {n k m p : ℕ} (hp : 1 ≤ p) (τ : ℕ → ℝ) {y : Fin m → Fin k → Fin n → Ω → ℂ}
    (hy : IsIIDBaseCopyFamily ξ y P) :
    (1 / ((n : ℂ) ^ k)) * ∫ ω, (tensorSampleCov τ (fun α l b ↦ y α l b ω) ^ p).trace ∂P =
      (1 / ((n : ℂ) ^ k)) * ∑ s ∈ Finset.Icc 1 p, ∑ α ∈ canonicalSeqFinset s p,
        (∑ φ : Fin s ↪ Fin m, ∏ t : Fin p, (τ (φ (α t)) : ℂ)) *
          (singleFactorMoment ξ P n α) ^ k := by
  congr 1
  rw [integral_trace_tensorSampleCov_pow_eq_sum_singleFactorMoment hξ hp τ hy,
    sum_univ_eq_sum_canonicalSeq_embedSeq hp]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun φ _ ↦ by simp [singleFactorMoment_embedSeq hξ]

end SequenceDecomposition

/-! ### Section 2.2: Moment Graph Operations and Classification Remarks -/

section MomentGraphRemarks

/-- Canonicalizing the $i$-sequence preserves `IsBalancedMomentGraph`. -/
@[grind =]
theorem isBalancedMomentGraph_canonicalizeSeq_iff {p m n : ℕ} (i : Fin p → Fin n)
    (α : Fin p → Fin m) :
    IsBalancedMomentGraph (canonicalizeSeq i) α ↔ IsBalancedMomentGraph i α := by
  rw [isBalancedMomentGraph_iff, isBalancedMomentGraph_iff]
  constructor
  · intro h a b
    by_cases hb : b ∈ Finset.univ.image i
    · obtain ⟨u₀, -, rfl⟩ := Finset.mem_image.mp hb
      have hup : upEdgeMult (canonicalizeSeq i) α a (canonicalizeSeq i u₀) =
          upEdgeMult i α a (i u₀) := by simp [upEdgeMult_def, canonicalizeSeq_eq_iff]
      have hdown : downEdgeMult (canonicalizeSeq i) α a (canonicalizeSeq i u₀) =
          downEdgeMult i α a (i u₀) := by simp [downEdgeMult_def, canonicalizeSeq_eq_iff]
      exact hup.symm.trans ((h a (canonicalizeSeq i u₀)).trans hdown)
    · have hup0 : upEdgeMult i α a b = 0 := by
        rw [upEdgeMult_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun u _ h' ↦ hb (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, h'.2⟩)
      have hdown0 : downEdgeMult i α a b = 0 := by
        rw [downEdgeMult_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun u _ h' ↦ hb (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, h'.2⟩)
      rw [hup0, hdown0]
  · intro h a b'
    obtain ⟨u₀, rfl⟩ := (isCanonicalSeq_iff.mp (isCanonicalSeq_canonicalizeSeq i)).1 b'
    have hup : upEdgeMult (canonicalizeSeq i) α a (canonicalizeSeq i u₀) =
        upEdgeMult i α a (i u₀) := by simp [upEdgeMult_def, canonicalizeSeq_eq_iff]
    have hdown : downEdgeMult (canonicalizeSeq i) α a (canonicalizeSeq i u₀) =
        downEdgeMult i α a (i u₀) := by simp [downEdgeMult_def, canonicalizeSeq_eq_iff]
    rw [hup, hdown]; exact h a (i u₀)

/-- Gluing the two $i$-vertices produced by splitting a vertex $v$ of a canonical $i$-sequence
recovers the original canonical $i$-sequence. -/
theorem exists_glueIVerticesByPartition_splitIVertexSeq_val_eq {p r : ℕ} {i : Fin p → Fin r}
    (hi : IsCanonicalSeq i) {v : Fin r} {J : Finset (Fin p)}
    (hJ : J ⊆ Finset.univ.filter fun u ↦ i u = v) :
    ∃ π : Finpartition (Finset.univ : Finset (Fin #(Finset.univ.image (rawSplitIVertex i v J)))),
      (∀ w₁ w₂, π.part w₁ = π.part w₂ ↔
        w₁ = w₂ ∨ (∃ u₁ ∈ J, splitIVertexSeq i v J u₁ = w₁) ∧
          (∃ u₂, i u₂ = v ∧ u₂ ∉ J ∧ splitIVertexSeq i v J u₂ = w₂) ∨
        (∃ u₁, i u₁ = v ∧ u₁ ∉ J ∧ splitIVertexSeq i v J u₁ = w₁) ∧
          (∃ u₂ ∈ J, splitIVertexSeq i v J u₂ = w₂)) ∧
      ∀ u : Fin p, (glueIVerticesByPartition (splitIVertexSeq i v J) π u : ℕ) = (i u : ℕ) := by
  let i' := splitIVertexSeq i v J
  have hi'_surj : Function.Surjective i' :=
    (isCanonicalSeq_iff.mp (isCanonicalSeq_splitIVertexSeq i v J)).1
  have hJv : ∀ {u : Fin p}, u ∈ J → i u = v := fun hu ↦ (Finset.mem_filter.mp (hJ hu)).2
  have hker : ∀ u₁ u₂ : Fin p, i' u₁ = i' u₂ → i u₁ = i u₂ := fun u₁ u₂ heq ↦ by
    dsimp only [i'] at heq
    rw [splitIVertexSeq_def, canonicalizeSeq_eq_iff, rawSplitIVertex_apply,
      rawSplitIVertex_apply] at heq
    by_cases h₁ : i u₁ = v ∧ u₁ ∈ J <;> by_cases h₂ : i u₂ = v ∧ u₂ ∈ J
    · exact h₁.1.trans h₂.1.symm
    · simp [h₁, h₂, (Fin.castSucc_lt_last _).ne'] at heq
    · simp [h₁, h₂, (Fin.castSucc_lt_last _).ne] at heq
    · simp only [h₁, h₂, ↓reduceIte, Fin.castSucc_inj] at heq; exact heq
  let proj : Fin #(Finset.univ.image (rawSplitIVertex i v J)) → Fin r :=
    fun w ↦ i (hi'_surj w).choose
  have hproj_apply : ∀ u : Fin p, proj (i' u) = i u := fun u ↦
    hker _ u (hi'_surj (i' u)).choose_spec
  let π : Finpartition (Finset.univ : Finset (Fin #(Finset.univ.image (rawSplitIVertex i v J)))) :=
    @Finpartition.ofSetoid _ _ _ (Setoid.ker proj) (fun x y ↦ decEq (proj x) (proj y))
  have hpart_eq : ∀ w₁ w₂, π.part w₁ = π.part w₂ ↔ proj w₁ = proj w₂ := fun w₁ w₂ ↦ by
    rw [eq_comm (a := π.part w₁), π.part_eq_iff_mem (π.part_mem.mpr (Finset.mem_univ w₁))]
    exact @Finpartition.mem_part_ofSetoid_iff_rel _ _ w₁ _ (Setoid.ker proj)
      (fun x y ↦ decEq (proj x) (proj y)) w₂
  refine ⟨π, fun w₁ w₂ ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨u₁, rfl⟩ := hi'_surj w₁
    obtain ⟨u₂, rfl⟩ := hi'_surj w₂
    rw [hpart_eq, hproj_apply, hproj_apply]
    constructor
    · intro hiu
      by_cases hw : i' u₁ = i' u₂
      · exact Or.inl hw
      · by_cases h₁ : u₁ ∈ J
        · have hiv₁ : i u₁ = v := hJv h₁
          have hiv₂ : i u₂ = v := hiu.symm.trans hiv₁
          have h₂ : u₂ ∉ J := fun h₂ ↦ hw (by
            dsimp only [i']; rw [splitIVertexSeq_def, canonicalizeSeq_eq_iff]
            simp [hiv₁, hiv₂, h₁, h₂])
          exact Or.inr (Or.inl ⟨⟨u₁, h₁, rfl⟩, ⟨u₂, hiv₂, h₂, rfl⟩⟩)
        · by_cases h₂ : u₂ ∈ J
          · have hiv₂ : i u₂ = v := hJv h₂
            have hiv₁ : i u₁ = v := hiu.trans hiv₂
            exact Or.inr (Or.inr ⟨⟨u₁, hiv₁, h₁, rfl⟩, ⟨u₂, h₂, rfl⟩⟩)
          · exfalso; apply hw
            dsimp only [i']; rw [splitIVertexSeq_def, canonicalizeSeq_eq_iff]
            simp [h₁, h₂, hiu]
    · rintro (hw | ⟨⟨x₁, hx₁, hx₁_eq⟩, ⟨x₂, hix₂, _, hx₂_eq⟩⟩ |
          ⟨⟨x₁, hix₁, _, hx₁_eq⟩, ⟨x₂, hx₂, hx₂_eq⟩⟩)
      · exact hker u₁ u₂ hw
      · exact (hker u₁ x₁ hx₁_eq.symm).trans ((hJv hx₁).trans (hix₂.symm.trans (hker x₂ u₂ hx₂_eq)))
      · exact (hker u₁ x₁ hx₁_eq.symm).trans (hix₁.trans ((hJv hx₂).symm.trans (hker x₂ u₂ hx₂_eq)))
  · refine IsCanonicalSeq.val_eq_of_eq_iff
      (isCanonicalSeq_glueIVerticesByPartition i' π) hi (fun u₁ u₂ ↦ ?_) u
    rw [glueIVerticesByPartition_eq_iff, hpart_eq, hproj_apply, hproj_apply]

/-- Splitting a glued $i$-vertex along the preimage of a proper non-empty sub-block
$B_1 \subset B$ refines gluing along $\pi$ to gluing along the refined partition $\pi'$. -/
theorem splitIVertexSeq_glueIVerticesByPartition_val_eq {p r : ℕ} {i : Fin p → Fin r}
    (hi : IsCanonicalSeq i) (π π' : Finpartition (Finset.univ : Finset (Fin r)))
    {B B₁ B₂ : Finset (Fin r)} (hB : B ∈ π.parts) (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    (hdisj : Disjoint B₁ B₂) (hunion : B₁ ∪ B₂ = B)
    (hparts : π'.parts = insert B₁ (insert B₂ (π.parts.erase B))) :
    ∃ (w : Fin #(Finset.univ.image (fun u ↦ π.part (i u)))) (J : Finset (Fin p)),
      J.Nonempty ∧
      J ⊂ (Finset.univ.filter fun u ↦ glueIVerticesByPartition i π u = w) ∧
      ∀ u : Fin p,
        (splitIVertexSeq (glueIVerticesByPartition i π) w J u : ℕ) =
          (glueIVerticesByPartition i π' u : ℕ) := by
  let g := glueIVerticesByPartition i π
  have hi_surj : Function.Surjective i := (isCanonicalSeq_iff.mp hi).1
  obtain ⟨b₀, _, hb₀⟩ := π.part_surjOn hB
  obtain ⟨u₀, hu₀⟩ := hi_surj b₀
  have hpart_u₀ : π.part (i u₀) = B := hu₀ ▸ hb₀
  let w := g u₀
  let J : Finset (Fin p) := Finset.univ.filter fun u ↦ i u ∈ B₁
  have hg_eq_w : ∀ u : Fin p, g u = w ↔ i u ∈ B := fun u ↦ by
    dsimp only [w, g]
    rw [glueIVerticesByPartition_eq_iff, hpart_u₀, π.part_eq_iff_mem hB]
  have hB₁_mem : B₁ ∈ π'.parts := by rw [hparts]; exact Finset.mem_insert_self _ _
  have hB₂_mem : B₂ ∈ π'.parts := by
    rw [hparts]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hpart'_eq : ∀ u : Fin p,
      (i u ∈ B₁ ∧ π'.part (i u) = B₁) ∨
      (i u ∈ B₂ ∧ π'.part (i u) = B₂) ∨
      (i u ∉ B ∧ π'.part (i u) = π.part (i u)) := fun u ↦ by
    by_cases hu₁ : i u ∈ B₁
    · exact Or.inl ⟨hu₁, (π'.part_eq_iff_mem hB₁_mem).mpr hu₁⟩
    · by_cases hu₂ : i u ∈ B₂
      · exact Or.inr (Or.inl ⟨hu₂, (π'.part_eq_iff_mem hB₂_mem).mpr hu₂⟩)
      · have huB : i u ∉ B := by rw [← hunion, Finset.mem_union]; tauto
        have hpart_ne : π.part (i u) ≠ B := fun h ↦
          huB ((π.part_eq_iff_mem hB).mp h)
        have hpart_mem' : π.part (i u) ∈ π'.parts := by
          rw [hparts]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hpart_ne, π.part_mem.mpr (Finset.mem_univ _)⟩))
        exact Or.inr (Or.inr ⟨huB, (π'.part_eq_iff_mem hpart_mem').mpr
          ((π.part_eq_iff_mem (π.part_mem.mpr (Finset.mem_univ _))).mp rfl)⟩)
  have hraw_cases : ∀ u : Fin p,
      (i u ∈ B₁ ∧ rawSplitIVertex g w J u = Fin.last _ ∧ π'.part (i u) = B₁) ∨
      (i u ∈ B₂ ∧ rawSplitIVertex g w J u = w.castSucc ∧ π'.part (i u) = B₂) ∨
      (i u ∉ B ∧ rawSplitIVertex g w J u = (g u).castSucc ∧ g u ≠ w ∧
        π'.part (i u) = π.part (i u)) := fun u ↦ by
    rcases hpart'_eq u with ⟨hu₁, hp₁⟩ | ⟨hu₂, hp₂⟩ | ⟨huB, hpB⟩
    · have hcond : g u = w ∧ u ∈ J := ⟨(hg_eq_w u).mpr (hunion ▸ Finset.mem_union_left _ hu₁),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁⟩⟩
      exact Or.inl ⟨hu₁, by simp [rawSplitIVertex_apply, hcond], hp₁⟩
    · have huJ : u ∉ J := fun h ↦
        Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h).2 hu₂
      have hgu : g u = w := (hg_eq_w u).mpr (hunion ▸ Finset.mem_union_right _ hu₂)
      exact Or.inr (Or.inl ⟨hu₂, by simp [rawSplitIVertex_apply, huJ, hgu], hp₂⟩)
    · have hgu : g u ≠ w := fun h ↦ huB ((hg_eq_w u).mp h)
      exact Or.inr (Or.inr ⟨huB, by simp [rawSplitIVertex_apply, hgu], hgu, hpB⟩)
  have hB₁_ne_B₂ : B₁ ≠ B₂ := fun h ↦
    Finset.disjoint_left.mp hdisj hB₁.choose_spec (h ▸ hB₁.choose_spec)
  have hB₁_ne_part : ∀ {u : Fin p}, i u ∉ B → B₁ ≠ π.part (i u) := fun huB h ↦
    huB (hunion ▸ Finset.mem_union_left _
      (h ▸ (π.part_eq_iff_mem (π.part_mem.mpr (Finset.mem_univ _))).mp rfl))
  have hB₂_ne_part : ∀ {u : Fin p}, i u ∉ B → B₂ ≠ π.part (i u) := fun huB h ↦
    huB (hunion ▸ Finset.mem_union_right _
      (h ▸ (π.part_eq_iff_mem (π.part_mem.mpr (Finset.mem_univ _))).mp rfl))
  have hraw_iff : ∀ u₁ u₂ : Fin p,
      rawSplitIVertex g w J u₁ = rawSplitIVertex g w J u₂ ↔
        glueIVerticesByPartition i π' u₁ = glueIVerticesByPartition i π' u₂ := fun u₁ u₂ ↦ by
    rw [glueIVerticesByPartition_eq_iff]
    rcases hraw_cases u₁ with ⟨_, hr₁, hp₁⟩ | ⟨_, hr₁, hp₁⟩ | ⟨huB₁, hr₁, hgw₁, hp₁⟩ <;>
    rcases hraw_cases u₂ with ⟨_, hr₂, hp₂⟩ | ⟨_, hr₂, hp₂⟩ | ⟨huB₂, hr₂, hgw₂, hp₂⟩ <;>
    rw [hr₁, hr₂, hp₁, hp₂]
    · simp
    · simp [hB₁_ne_B₂, (Fin.castSucc_lt_last _).ne']
    · simp [hB₁_ne_part huB₂, (Fin.castSucc_lt_last _).ne']
    · simp [hB₁_ne_B₂.symm, (Fin.castSucc_lt_last _).ne]
    · simp
    · simp [hB₂_ne_part huB₂, Fin.castSucc_inj, hgw₂.symm]
    · simp [(hB₁_ne_part huB₁).symm, (Fin.castSucc_lt_last _).ne]
    · simp [(hB₂_ne_part huB₁).symm, Fin.castSucc_inj, hgw₁]
    · simp only [Fin.castSucc_inj]
      exact glueIVerticesByPartition_eq_iff i π u₁ u₂
  obtain ⟨b₁, hb₁⟩ := hB₁
  obtain ⟨u₁, hu₁⟩ := hi_surj b₁
  obtain ⟨b₂, hb₂⟩ := hB₂
  obtain ⟨u₂, hu₂⟩ := hi_surj b₂
  refine ⟨w, J, ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁ ▸ hb₁⟩⟩,
    ⟨fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hg_eq_w u).mpr (hunion ▸ Finset.mem_union_left _ (Finset.mem_filter.mp hu).2)⟩,
     fun hsub ↦ ?_⟩, fun u ↦ ?_⟩
  · have hu₂_mem : u₂ ∈ Finset.univ.filter fun u ↦ g u = w :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hg_eq_w u₂).mpr (hunion ▸ Finset.mem_union_right _ (hu₂ ▸ hb₂))⟩
    have hu₂_J := (Finset.mem_filter.mp (hsub hu₂_mem)).2
    rw [hu₂] at hu₂_J
    exact Finset.disjoint_left.mp hdisj hu₂_J hb₂
  · refine IsCanonicalSeq.val_eq_of_eq_iff (isCanonicalSeq_splitIVertexSeq g w J)
      (isCanonicalSeq_glueIVerticesByPartition i π') (fun u₁ u₂ ↦ ?_) u
    rw [splitIVertexSeq_def, canonicalizeSeq_eq_iff, hraw_iff]

/-- Criterion for splitting an $i$-vertex $v$ along $J \subseteq \{u : i_u = v\}$ of a balanced
moment graph to remain in $\Delta^{(1)}(p; \alpha)$. -/
theorem isBalancedMomentGraph_splitIVertexSeq_iff {p m r : ℕ} {i : Fin p → Fin r}
    {α : Fin p → Fin m} (hbal : IsBalancedMomentGraph i α) {v : Fin r} {J : Finset (Fin p)}
    (hJ : J ⊆ Finset.univ.filter fun u ↦ i u = v) :
    IsBalancedMomentGraph (splitIVertexSeq i v J) α ↔
      ∀ a : Fin m, #{u ∈ J | α u = a} = #{u ∈ J | α (finRotate p u) = a} := by
  rw [splitIVertexSeq_def, isBalancedMomentGraph_canonicalizeSeq_iff, isBalancedMomentGraph_iff]
  have hJv : ∀ {u : Fin p}, u ∈ J → i u = v := fun hu ↦ (Finset.mem_filter.mp (hJ hu)).2
  have hlast_filter : ∀ (P : Fin p → Prop) [DecidablePred P],
      #{u : Fin p | P u ∧ rawSplitIVertex i v J u = Fin.last r} = #{u ∈ J | P u} := by
    intro P _; congr 1; ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rawSplitIVertex_apply]
    by_cases huJ : u ∈ J <;> simp [huJ, hJv, (Fin.castSucc_lt_last (i u)).ne]
  have hsplit_sum : ∀ (P : Fin p → Prop) [DecidablePred P],
      #{u : Fin p | P u ∧ i u = v} =
        #{u : Fin p | P u ∧ rawSplitIVertex i v J u = Fin.last r} +
          #{u : Fin p | P u ∧ rawSplitIVertex i v J u = v.castSucc} := by
    intro P _; rw [hlast_filter P, ← Finset.card_union_of_disjoint]
    · congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        rawSplitIVertex_apply]
      by_cases huJ : u ∈ J
      · simp [huJ, hJv huJ, (Fin.castSucc_lt_last v).ne']
      · simp [huJ, and_comm]
    · refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
      have huJ : u ∈ J := (Finset.mem_filter.mp hu₁).1
      have heq := (Finset.mem_filter.mp hu₂).2.2
      simp [rawSplitIVertex_apply, huJ, hJv huJ, (Fin.castSucc_lt_last v).ne'] at heq
  refine ⟨fun h a ↦ ?_, fun h a w ↦ Fin.lastCases ?_ (fun w₀ ↦ ?_) w⟩
  · have hd := hlast_filter (fun u ↦ α u = a)
    have hu := hlast_filter (fun u ↦ α (finRotate p u) = a)
    rw [← downEdgeMult_def] at hd; rw [← upEdgeMult_def] at hu
    exact hd.symm.trans ((h a (Fin.last r)).symm.trans hu)
  · rw [upEdgeMult_def, downEdgeMult_def, hlast_filter, hlast_filter, h a]
  · rcases eq_or_ne w₀ v with rfl | hwv
    · have hpart_d := hsplit_sum (fun u ↦ α u = a)
      have hpart_u := hsplit_sum (fun u ↦ α (finRotate p u) = a)
      have hbal_v : upEdgeMult i α a w₀ = downEdgeMult i α a w₀ :=
        (isBalancedMomentGraph_iff.mp hbal) a w₀
      rw [upEdgeMult_def, downEdgeMult_def, hpart_u, hpart_d, hlast_filter, hlast_filter,
        h a] at hbal_v
      rw [upEdgeMult_def, downEdgeMult_def]; exact Nat.add_left_cancel hbal_v
    · have hraw : ∀ u : Fin p, rawSplitIVertex i v J u = w₀.castSucc ↔ i u = w₀ := fun u ↦ by
        rw [rawSplitIVertex_apply]
        by_cases huJ : i u = v ∧ u ∈ J
        · simp [huJ, (Fin.castSucc_lt_last w₀).ne', Ne.symm hwv]
        · simp [huJ, Fin.castSucc_inj]
      simp_rw [upEdgeMult_def, downEdgeMult_def, hraw, ← upEdgeMult_def, ← downEdgeMult_def]
      exact (isBalancedMomentGraph_iff.mp hbal) a w₀

theorem coe_finRotate_of_pos {m : ℕ} (hm : 1 ≤ m) (x : Fin m) :
    (finRotate m x : ℕ) = if (x : ℕ) = m - 1 then 0 else (x : ℕ) + 1 := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one.mpr hm
  rw [coe_finRotate]
  by_cases hxl : x = Fin.last q
  · subst hxl; simp
  · have hne : (x : ℕ) ≠ q := fun h ↦ hxl (Fin.ext h)
    simp [hxl, hne]

private lemma finRotate_eq_succ_of_lt {p k : ℕ} (hk : k + 1 < p) :
    finRotate p ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one.mpr (by omega : 1 ≤ p)
  exact finRotate_of_lt (Nat.lt_of_succ_lt_succ hk)

/-- For $p \ge 1$, the simplified graph $g^{\mathrm{simp}}(i, \alpha)$ is connected. -/
theorem connected_simplifiedGraph {p m n : ℕ} (hp : 1 ≤ p) (i : Fin p → Fin n)
    (α : Fin p → Fin m) : (simplifiedGraph i α).Connected := by
  let inlV : Fin p → ↥(Finset.univ.image α) ⊕ ↥(Finset.univ.image i) :=
    fun t ↦ Sum.inl ⟨α t, Finset.mem_image_of_mem α (Finset.mem_univ t)⟩
  let inrV : Fin p → ↥(Finset.univ.image α) ⊕ ↥(Finset.univ.image i) :=
    fun t ↦ Sum.inr ⟨i t, Finset.mem_image_of_mem i (Finset.mem_univ t)⟩
  have hadj_down : ∀ t : Fin p, (simplifiedGraph i α).Adj (inlV t) (inrV t) := fun t ↦ by
    rw [simplifiedGraph_adj_inl_inr]; dsimp [inlV, inrV]
    have hpos : 0 < downEdgeMult i α (α t) (i t) := by
      rw [downEdgeMult_def, Finset.card_pos]; exact ⟨t, by simp⟩
    omega
  have hadj_up : ∀ t : Fin p,
      (simplifiedGraph i α).Adj (inrV t) (inlV (finRotate p t)) := fun t ↦ by
    rw [simplifiedGraph_adj_inr_inl]; dsimp [inlV, inrV]
    have hpos : 0 < upEdgeMult i α (α (finRotate p t)) (i t) := by
      rw [upEdgeMult_def, Finset.card_pos]; exact ⟨t, by simp⟩
    omega
  have hreach_inl : ∀ (k : ℕ) (hk : k < p),
      (simplifiedGraph i α).Reachable (inlV ⟨0, hp⟩) (inlV ⟨k, hk⟩) := by
    intro k; induction k with
    | zero => exact fun _ ↦ SimpleGraph.Reachable.rfl
    | succ k ih =>
      intro hk; have hk0 : k < p := by omega
      refine (ih hk0).trans ((hadj_down ⟨k, hk0⟩).reachable.trans ?_)
      simpa [inlV, finRotate_eq_succ_of_lt hk] using (hadj_up ⟨k, hk0⟩).reachable
  have hreach_all : ∀ x, (simplifiedGraph i α).Reachable (inlV ⟨0, hp⟩) x := by
    rintro (⟨a, ha⟩ | ⟨b, hb⟩)
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp ha; exact hreach_inl t.val t.isLt
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hb
      exact (hreach_inl t.val t.isLt).trans (hadj_down t).reachable
  exact { preconnected := fun x y ↦ (hreach_all x).symm.trans (hreach_all y),
          nonempty := ⟨inlV ⟨0, hp⟩⟩ }

/-- Total down-edge multiplicity across all vertex pairs equals $p$. -/
theorem sum_downEdgeMult_eq {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) :
    ∑ a : Fin m, ∑ b : Fin n, downEdgeMult i α a b = p := by
  rw [← Fintype.sum_prod_type fun x : Fin m × Fin n ↦ downEdgeMult i α x.1 x.2]
  rw [Finset.sum_congr rfl (g := fun x : Fin m × Fin n ↦ seqDeg x (fun u ↦ (α u, i u)))
    fun ⟨a, b⟩ _ ↦ by simp [downEdgeMult_def, seqDeg_def, Prod.ext_iff], sum_seqDeg_eq]

/-- Total up-edge multiplicity across all vertex pairs equals $p$. -/
theorem sum_upEdgeMult_eq {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m) :
    ∑ a : Fin m, ∑ b : Fin n, upEdgeMult i α a b = p := by
  rw [← Fintype.sum_prod_type fun x : Fin m × Fin n ↦ upEdgeMult i α x.1 x.2]
  rw [Finset.sum_congr rfl (g := fun x : Fin m × Fin n ↦
    seqDeg x (fun u ↦ (α (finRotate p u), i u)))
    fun ⟨a, b⟩ _ ↦ by simp [upEdgeMult_def, seqDeg_def, Prod.ext_iff], sum_seqDeg_eq]

/-- For a balanced moment graph $g(i, \alpha) \in \Delta^{(1)}(p; \alpha)$, the reduced graph
$g^{\mathrm{red}}(i, \alpha)$ has $p$ undirected edges. -/
theorem sum_reducedEdgeMult_eq {p m n : ℕ} {i : Fin p → Fin n} {α : Fin p → Fin m}
    (h : IsBalancedMomentGraph i α) :
    ∑ a : Fin m, ∑ b : Fin n, reducedEdgeMult i α a b = p := by
  simp_rw [h.reducedEdgeMult_eq_downEdgeMult]; exact sum_downEdgeMult_eq i α

end MomentGraphRemarks

/-! ### Section 3 (Step 2 Prelude): Vertex Bounds for Moment Graphs -/

section VertexBounds

private lemma fintype_card_simplifiedGraph_verts {p r s : ℕ} {i : Fin p → Fin r}
    {α : Fin p → Fin s} (hα : α ∈ canonicalSeqFinset s p) (hi : i ∈ canonicalSeqFinset r p) :
    Fintype.card (↥(Finset.univ.image α) ⊕ ↥(Finset.univ.image i)) = r + s := by
  have hs : #(Finset.univ.image α) = s := by
    rw [← seqCard_def, (mem_canonicalSeqFinset.mp hα).seqCard_eq]
  have hr : #(Finset.univ.image i) = r := by
    rw [← seqCard_def, (mem_canonicalSeqFinset.mp hi).seqCard_eq]
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, hs, hr, add_comm]

private lemma card_edgeFinset_simplifiedGraph {p r s : ℕ} {i : Fin p → Fin r}
    {α : Fin p → Fin s} (hα : α ∈ canonicalSeqFinset s p) (hi : i ∈ canonicalSeqFinset r p) :
    #(simplifiedGraph i α).edgeFinset =
      #{ab : Fin s × Fin r | 0 < downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2} := by
  have hsurj_α : ∀ a : Fin s, a ∈ Finset.univ.image α := fun a ↦ by
    obtain ⟨u, rfl⟩ := (isCanonicalSeq_iff.mp (mem_canonicalSeqFinset.mp hα)).1 a
    exact Finset.mem_image_of_mem α (Finset.mem_univ u)
  have hsurj_i : ∀ b : Fin r, b ∈ Finset.univ.image i := fun b ↦ by
    obtain ⟨u, rfl⟩ := (isCanonicalSeq_iff.mp (mem_canonicalSeqFinset.mp hi)).1 b
    exact Finset.mem_image_of_mem i (Finset.mem_univ u)
  refine Eq.symm (Finset.card_bij
    (fun ab _ ↦ s(Sum.inl ⟨ab.1, hsurj_α ab.1⟩, Sum.inr ⟨ab.2, hsurj_i ab.2⟩))
    (fun ab hab ↦ ?_) (fun ab₁ _ ab₂ _ heq ↦ ?_) (fun e he ↦ ?_))
  · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, simplifiedGraph_adj_inl_inr]
    exact (Finset.mem_filter.mp hab).2
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · injection h1 with ha; injection h2 with hb
      exact Prod.ext (congrArg Subtype.val ha) (congrArg Subtype.val hb)
    · cases h1
  · refine Sym2.ind (fun x y hxy ↦ ?_) e he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hxy
    rcases x with ⟨a, ha⟩ | ⟨b, hb⟩ <;> rcases y with ⟨a', ha'⟩ | ⟨b', hb'⟩
    · exact False.elim (simplifiedGraph_not_adj_inl_inl i α _ _ hxy)
    · exact ⟨(a, b'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, rfl⟩
    · exact ⟨(a', b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, Sym2.eq_swap⟩
    · exact False.elim (simplifiedGraph_not_adj_inr_inr i α _ _ hxy)

private lemma sum_active_edgeMult_eq_two_mul {p r s : ℕ} (i : Fin p → Fin r)
    (α : Fin p → Fin s) :
    ∑ ab ∈ ({ab : Fin s × Fin r |
        0 < downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2} : Finset (Fin s × Fin r)),
      (downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2) = 2 * p := by
  have hsub := Finset.sum_subset (s₁ := {ab : Fin s × Fin r |
      0 < downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2}) (Finset.subset_univ _)
    (f := fun ab : Fin s × Fin r ↦ downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2)
    (fun ab _ hab ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab; omega)
  rw [hsub, Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type,
    sum_downEdgeMult_eq, sum_upEdgeMult_eq, two_mul]

private lemma active_card_bounds {p r s : ℕ} (hp : 1 ≤ p) {α : Fin p → Fin s}
    {i : Fin p → Fin r} (hα : α ∈ canonicalSeqFinset s p) (hi : i ∈ canonicalSeqFinset r p)
    (h2le : ∀ ab ∈ ({ab : Fin s × Fin r |
        0 < downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2} : Finset (Fin s × Fin r)),
      2 ≤ downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2) :
    r + s ≤ #{ab : Fin s × Fin r |
        0 < downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2} + 1 ∧
      #{ab : Fin s × Fin r |
        0 < downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2} ≤ p := by
  have hcard_ge := (connected_simplifiedGraph hp i α).card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, fintype_card_simplifiedGraph_verts hα hi,
    Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    card_edgeFinset_simplifiedGraph hα hi] at hcard_ge
  have h2mul : 2 * #{ab : Fin s × Fin r |
      0 < downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2} ≤ 2 * p := by
    calc
      2 * #{ab : Fin s × Fin r |
          0 < downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2} =
          ∑ _ab ∈ ({ab : Fin s × Fin r |
            0 < downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2} : Finset _), 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum h2le
      _ = 2 * p := sum_active_edgeMult_eq_two_mul i α
  exact ⟨hcard_ge, by omega⟩

/-- Vertex-sum upper bound $r + s \le p + 1$ for balanced canonical moment graphs
$g(i, \alpha) \in \Delta^{(1)}(p; \alpha)$. -/
theorem vertex_sum_le_succ_of_isBalancedMomentGraph {p r s : ℕ} (hp : 1 ≤ p)
    {α : Fin p → Fin s} {i : Fin p → Fin r} (hα : α ∈ canonicalSeqFinset s p)
    (hi : i ∈ canonicalSeqFinset r p) (hbal : IsBalancedMomentGraph i α) :
    r + s ≤ p + 1 := by
  have hb := active_card_bounds hp hα hi fun ab hab ↦ by
    have hpos := (Finset.mem_filter.mp hab).2
    have heq := (isBalancedMomentGraph_iff.mp hbal) ab.1 ab.2; omega
  omega

/-- Equality $r + s = p + 1$ for a balanced canonical moment graph holds if and only if
$g(i, \alpha) \in \Delta_0^{(1)}(p; \alpha)$. -/
theorem isBalancedMomentGraph_and_vertex_sum_eq_iff_isLeadingTreeMomentGraph {p r s : ℕ}
    (hp : 1 ≤ p) {α : Fin p → Fin s} {i : Fin p → Fin r} (hα : α ∈ canonicalSeqFinset s p)
    (hi : i ∈ canonicalSeqFinset r p) :
    (IsBalancedMomentGraph i α ∧ r + s = p + 1) ↔ IsLeadingTreeMomentGraph i α := by
  rw [isLeadingTreeMomentGraph_iff]
  have hconn : (simplifiedGraph i α).Connected := connected_simplifiedGraph hp i α
  constructor
  · rintro ⟨hbal, hsum⟩
    have h2le : ∀ ab ∈ ({ab : Fin s × Fin r |
        0 < downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2} : Finset _),
        2 ≤ downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2 := fun ab hab ↦ by
      have hpos := (Finset.mem_filter.mp hab).2
      have heq := (isBalancedMomentGraph_iff.mp hbal) ab.1 ab.2; omega
    obtain ⟨hge, hle⟩ := active_card_bounds hp hα hi h2le
    have hA_eq : #{ab : Fin s × Fin r |
        0 < downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2} = p := by omega
    have htree : (simplifiedGraph i α).IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hconn, ?_⟩
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
        card_edgeFinset_simplifiedGraph hα hi, Nat.card_eq_fintype_card,
        fintype_card_simplifiedGraph_verts hα hi, hA_eq, hsum]
    refine ⟨hbal, fun a b ↦ ?_, htree.isAcyclic⟩
    by_cases hab : 0 < downEdgeMult i α a b + upEdgeMult i α a b
    · have hsum_eq : (∑ ab ∈ ({ab : Fin s × Fin r |
          0 < downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2} : Finset _),
          (downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2)) =
          ∑ _ab ∈ ({ab : Fin s × Fin r |
            0 < downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2} : Finset _), 2 := by
        rw [sum_active_edgeMult_eq_two_mul, Finset.sum_const, smul_eq_mul, hA_eq, mul_comm]
      have hall := (Finset.sum_eq_sum_iff_of_le h2le).mp hsum_eq.symm (a, b)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
      have heq := (isBalancedMomentGraph_iff.mp hbal) a b; dsimp at hall; omega
    · omega
  · rintro ⟨hbal, hup, hacyc⟩
    have htree_card := (SimpleGraph.IsTree.mk hconn hacyc).card_edgeFinset
    rw [fintype_card_simplifiedGraph_verts hα hi,
      card_edgeFinset_simplifiedGraph hα hi] at htree_card
    have h2eq : ∀ ab ∈ ({ab : Fin s × Fin r |
        0 < downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2} : Finset _),
        downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2 = 2 := fun ab hab ↦ by
      have hpos := (Finset.mem_filter.mp hab).2
      have heq := (isBalancedMomentGraph_iff.mp hbal) ab.1 ab.2
      have hle := hup ab.1 ab.2; omega
    have hsumA : 2 * #{ab : Fin s × Fin r |
        0 < downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2} = 2 * p := by
      calc
        2 * #{ab : Fin s × Fin r |
            0 < downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2} =
            ∑ _ab ∈ ({ab : Fin s × Fin r |
              0 < downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2} : Finset _), 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = _ := (Finset.sum_congr rfl h2eq).symm
        _ = 2 * p := sum_active_edgeMult_eq_two_mul i α
    have hA_eq : #{ab : Fin s × Fin r |
        0 < downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2} = p := by omega
    exact ⟨hbal, by omega⟩

private lemma eq_zero_of_isAcyclic_of_sum_eq_zero {V : Type*} [Fintype V]
    (H : SimpleGraph V) (hH : H.IsAcyclic) (w : V → V → ℤ)
    (hsym : ∀ x y, w x y = w y x) (hadj : ∀ x y, ¬ H.Adj x y → w x y = 0)
    (hsum : ∀ x, ∑ y : V, w x y = 0) : ∀ x y, w x y = 0 := by
  classical
  induction hn : #H.edgeFinset using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    by_cases hne : H.edgeFinset.Nonempty
    · obtain ⟨e₀, he₀⟩ := hne
      obtain ⟨u₀, v₀, huv₀⟩ : ∃ u₀ v₀ : V, H.Adj u₀ v₀ :=
        Sym2.ind (fun x y hxy ↦ ⟨x, y, (SimpleGraph.mem_edgeSet H).1
          (SimpleGraph.mem_edgeFinset.1 hxy)⟩) e₀ he₀
      let S : Finset ℕ := (Finset.range (Fintype.card V)).filter fun l ↦
        ∃ (u v : V) (p : H.Walk u v), p.IsPath ∧ p.length = l
      have h1_lt : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u₀, v₀, huv₀.ne⟩
      have h1_mem : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1_lt,
        u₀, v₀, SimpleGraph.Walk.cons huv₀ SimpleGraph.Walk.nil,
        SimpleGraph.Walk.IsPath.nil.cons (by simpa using huv₀.ne), rfl⟩
      have hS_ne : S.Nonempty := ⟨1, h1_mem⟩
      have hL_pos : 1 ≤ S.max' hS_ne := Finset.le_max' S 1 h1_mem
      obtain ⟨u, v, p, hp, hlen⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
      have hnot_nil : ¬ p.Nil := fun hnil ↦ by cases hnil; simp at hlen; omega
      let y₀ : V := p.snd
      have hadj_uy₀ : H.Adj u y₀ := p.adj_snd hnot_nil
      have hleaf : ∀ z : V, H.Adj u z → z = y₀ := fun z huz ↦ by
        by_cases hz : z ∈ p.support
        · exact hH.eq_snd_of_adj_start hp huz hz
        · let p' : H.Walk z v := SimpleGraph.Walk.cons huz.symm p
          have hp' : p'.IsPath := (SimpleGraph.Walk.cons_isPath_iff huz.symm p).mpr ⟨hp, hz⟩
          have hlen' : p'.length < Fintype.card V := by
            have hnodup := hp'.support_nodup.length_le_card
            rw [SimpleGraph.Walk.length_support] at hnodup; omega
          have hmem' : S.max' hS_ne + 1 ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by simpa [p', hlen] using hlen'), z, v, p', hp',
              by simp [p', hlen]⟩
          have hle := Finset.le_max' S (S.max' hS_ne + 1) hmem'
          omega
      have hw_uy₀ : w u y₀ = 0 :=
        (Finset.sum_eq_single y₀ (fun z _ hzy ↦ hadj u z fun huz ↦ hzy (hleaf z huz))
          fun hy₀ ↦ False.elim (hy₀ (Finset.mem_univ y₀))).symm.trans (hsum u)
      let H' : SimpleGraph V := H.deleteEdges {s(u, y₀)}
      have hcard_lt : #H'.edgeFinset < n := by
        rw [← hn]
        refine Finset.card_lt_card ⟨fun e he ↦ ?_, fun hsub ↦ ?_⟩
        · rw [SimpleGraph.mem_edgeFinset] at he ⊢
          exact SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le _) he
        · have hmem' := hsub (SimpleGraph.mem_edgeFinset.2 ((SimpleGraph.mem_edgeSet H).2 hadj_uy₀))
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
            Set.mem_sdiff, Set.mem_singleton_iff] at hmem'
          exact hmem'.2 rfl
      have hadj' : ∀ x y, ¬ H'.Adj x y → w x y = 0 := fun x y hxy ↦ by
        by_cases hHxy : H.Adj x y
        · have heq : s(x, y) = s(u, y₀) := by
            by_contra hne_e; exact hxy (SimpleGraph.deleteEdges_adj.mpr ⟨hHxy, hne_e⟩)
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · rw [hx, hy]; exact hw_uy₀
          · rw [hx, hy]; exact (hsym y₀ u).trans hw_uy₀
        · exact hadj x y hHxy
      exact ih (#H'.edgeFinset) hcard_lt H' (hH.anti (SimpleGraph.deleteEdges_le _)) hadj'
        (by convert rfl)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact fun x y ↦ hadj x y fun hxy ↦ by
        have hmem : s(x, y) ∈ H.edgeFinset := H.mem_edgeFinset.mpr hxy
        rw [hne] at hmem; exact Finset.notMem_empty _ hmem

private lemma sum_card_filter_and_eq {p m : ℕ} (P : Fin p → Prop) [DecidablePred P]
    (g : Fin p → Fin m) : ∑ b : Fin m, #{u : Fin p | P u ∧ g u = b} = #{u : Fin p | P u} := by
  rw [← Finset.card_biUnion]
  · congr 1; ext u; simp
  · exact fun b₁ _ b₂ _ hne ↦ Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦
      hne ((Finset.mem_filter.mp hu₁).2.2.symm.trans (Finset.mem_filter.mp hu₂).2.2)

/-- Vertex-sum bound $r + s \le p$ for unbalanced canonical moment graphs
$g(i, \alpha) \in \Delta^{(2)}(p; \alpha)$ having no unit edge imbalance
$|e_u(a, b) - e_d(a, b)| = 1$. -/
theorem vertex_sum_le_of_isUnbalancedMomentGraph {p r s : ℕ} (hp : 1 ≤ p)
    {α : Fin p → Fin s} {i : Fin p → Fin r} (hα : α ∈ canonicalSeqFinset s p)
    (hi : i ∈ canonicalSeqFinset r p) (hunbal : IsUnbalancedMomentGraph i α)
    (hdiff : ∀ (a : Fin s) (b : Fin r),
      |(upEdgeMult i α a b : ℤ) - (downEdgeMult i α a b : ℤ)| ≠ 1) :
    r + s ≤ p := by
  have h2le : ∀ ab ∈ ({ab : Fin s × Fin r |
      0 < downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2} : Finset _),
      2 ≤ downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2 := fun ab hab ↦ by
    have hpos := (Finset.mem_filter.mp hab).2; have hne1 := hdiff ab.1 ab.2; by_contra hlt2
    have h1 : downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2 = 1 := by omega
    rcases Nat.eq_zero_or_pos (downEdgeMult i α ab.1 ab.2) with hd0 | hdpos
    · have hu1 : upEdgeMult i α ab.1 ab.2 = 1 := by omega
      exact hne1 (by rw [hd0, hu1]; norm_num)
    · have hd1 : downEdgeMult i α ab.1 ab.2 = 1 := by omega
      have hu0 : upEdgeMult i α ab.1 ab.2 = 0 := by omega
      exact hne1 (by rw [hd1, hu0]; norm_num)
  obtain ⟨hge, hle⟩ := active_card_bounds hp hα hi h2le
  by_contra hgt
  have hsum_eq : r + s = p + 1 := by omega
  have hA_eq : #{ab : Fin s × Fin r |
      0 < downEdgeMult i α ab.1 ab.2 + upEdgeMult i α ab.1 ab.2} = p := by omega
  have htree : (simplifiedGraph i α).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨connected_simplifiedGraph hp i α, ?_⟩
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      card_edgeFinset_simplifiedGraph hα hi, Nat.card_eq_fintype_card,
      fintype_card_simplifiedGraph_verts hα hi, hA_eq, hsum_eq]
  let V := ↥(Finset.univ.image α) ⊕ ↥(Finset.univ.image i)
  let w : V → V → ℤ := fun x y ↦ match x, y with
    | Sum.inl a, Sum.inr b => (upEdgeMult i α a.1 b.1 : ℤ) - (downEdgeMult i α a.1 b.1 : ℤ)
    | Sum.inr b, Sum.inl a => (upEdgeMult i α a.1 b.1 : ℤ) - (downEdgeMult i α a.1 b.1 : ℤ)
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inr _, Sum.inr _ => 0
  have hadj : ∀ x y : V, ¬ (simplifiedGraph i α).Adj x y → w x y = 0 := by
    rintro (a | b) (a' | b') hna
    · rfl
    · rw [simplifiedGraph_adj_inl_inr] at hna
      have hd0 : downEdgeMult i α a.1 b'.1 = 0 := by omega
      have hu0 : upEdgeMult i α a.1 b'.1 = 0 := by omega
      change (upEdgeMult i α a.1 b'.1 : ℤ) - (downEdgeMult i α a.1 b'.1 : ℤ) = 0
      rw [hd0, hu0]; simp
    · rw [simplifiedGraph_adj_inr_inl] at hna
      have hd0 : downEdgeMult i α a'.1 b.1 = 0 := by omega
      have hu0 : upEdgeMult i α a'.1 b.1 = 0 := by omega
      change (upEdgeMult i α a'.1 b.1 : ℤ) - (downEdgeMult i α a'.1 b.1 : ℤ) = 0
      rw [hd0, hu0]; simp
    · rfl
  have himg_α : Finset.univ.image α = Finset.univ := Finset.eq_univ_of_forall fun a ↦ by
    obtain ⟨u, rfl⟩ := (isCanonicalSeq_iff.mp (mem_canonicalSeqFinset.mp hα)).1 a
    exact Finset.mem_image_of_mem α (Finset.mem_univ u)
  have himg_i : Finset.univ.image i = Finset.univ := Finset.eq_univ_of_forall fun b ↦ by
    obtain ⟨u, rfl⟩ := (isCanonicalSeq_iff.mp (mem_canonicalSeqFinset.mp hi)).1 b
    exact Finset.mem_image_of_mem i (Finset.mem_univ u)
  have hsum : ∀ x : V, ∑ y : V, w x y = 0 := by
    rintro (⟨a, -⟩ | ⟨b, -⟩)
    · rw [Fintype.sum_sum_type]; simp only [w, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_coe_sort (Finset.univ.image i)
        (fun b ↦ (upEdgeMult i α a b : ℤ) - (downEdgeMult i α a b : ℤ)),
        himg_i, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum]
      simp_rw [upEdgeMult_def, downEdgeMult_def, sum_card_filter_and_eq]
      have hrot : #{u : Fin p | α (finRotate p u) = a} = #{u : Fin p | α u = a} :=
        Finset.card_bij (fun u _ ↦ finRotate p u)
          (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
          (fun _ _ _ _ h ↦ (finRotate p).injective h)
          (fun j hj ↦ ⟨(finRotate p).symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [(finRotate p).apply_symm_apply]; exact (Finset.mem_filter.mp hj).2⟩,
            (finRotate p).apply_symm_apply j⟩)
      rw [hrot, sub_self]
    · rw [Fintype.sum_sum_type]; simp only [w, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_coe_sort (Finset.univ.image α)
        (fun a ↦ (upEdgeMult i α a b : ℤ) - (downEdgeMult i α a b : ℤ)),
        himg_α, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum]
      have hu_swap : ∑ a : Fin s, upEdgeMult i α a b =
          ∑ a : Fin s, #{u : Fin p | i u = b ∧ α (finRotate p u) = a} :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [upEdgeMult_def]; congr 1; ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
      have hd_swap : ∑ a : Fin s, downEdgeMult i α a b =
          ∑ a : Fin s, #{u : Fin p | i u = b ∧ α u = a} :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [downEdgeMult_def]; congr 1; ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
      rw [hu_swap, hd_swap, sum_card_filter_and_eq, sum_card_filter_and_eq, sub_self]
  have hzero := eq_zero_of_isAcyclic_of_sum_eq_zero (simplifiedGraph i α) htree.isAcyclic
    w (by rintro (a | b) (a' | b') <;> rfl) hadj hsum
  refine (isUnbalancedMomentGraph_iff.mp hunbal) (isBalancedMomentGraph_iff.mpr fun a b ↦ ?_)
  have hab := hzero (Sum.inl ⟨a, himg_α ▸ Finset.mem_univ a⟩)
    (Sum.inr ⟨b, himg_i ▸ Finset.mem_univ b⟩)
  dsimp [w] at hab; omega

end VertexBounds

/-! ### Section 3 (Step 1): Interior Consecutive-Block Deletion -/

section BlockDeletion

/-- Every canonical non-crossing $s$-sequence with $s \ge 2$ admits an interior value $a \neq
\alpha_0$ whose occurrences form a contiguous interval $[u, v]$ with $u \ge 1$. -/
theorem exists_interior_consecutive_block_of_isNoncrossingSeq {s p : ℕ} (hs : 2 ≤ s)
    {α : Fin p → Fin s} (hα : α ∈ canonicalSeqFinset s p) (hnc : IsNoncrossingSeq α) :
    ∃ (a : Fin s) (u v : Fin p),
      1 ≤ (u : ℕ) ∧ u ≤ v ∧ ({t : Fin p | α t = a} : Finset (Fin p)) = Finset.Icc u v := by
  have hsp : s ≤ p := le_of_mem_canonicalSeqFinset hα
  have hp : 1 ≤ p := by omega
  have hsurj : Function.Surjective α := (isCanonicalSeq_iff.mp (mem_canonicalSeqFinset.mp hα)).1
  let F : Fin s → Finset (Fin p) := fun c ↦ {t : Fin p | α t = c}
  have hF_ne : ∀ c : Fin s, (F c).Nonempty := fun c ↦
    ⟨(hsurj c).choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsurj c).choose_spec⟩⟩
  let minP : Fin s → Fin p := fun c ↦ (F c).min' (hF_ne c)
  let maxP : Fin s → Fin p := fun c ↦ (F c).max' (hF_ne c)
  let span : Fin s → ℕ := fun c ↦ (maxP c : ℕ) - (minP c : ℕ)
  let t₀ : Fin p := ⟨0, hp⟩; let a₀ : Fin s := α t₀
  let S : Finset (Fin s) := (Finset.univ : Finset (Fin s)).erase a₀
  have hS_ne : S.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ a₀),
      Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨a, haS, hmin⟩ := S.exists_min_image span hS_ne
  have ha_ne : a ≠ a₀ := (Finset.mem_erase.mp haS).1
  let u : Fin p := minP a; let v : Fin p := maxP a
  have hαu : α u = a := (Finset.mem_filter.mp (Finset.min'_mem (F a) (hF_ne a))).2
  have hαv : α v = a := (Finset.mem_filter.mp (Finset.max'_mem (F a) (hF_ne a))).2
  have hu_pos : 1 ≤ (u : ℕ) := by
    by_contra hu0; have hut₀ : u = t₀ := Fin.ext (by dsimp [t₀]; omega)
    exact ha_ne (hαu.symm.trans (congrArg α hut₀))
  refine ⟨a, u, v, hu_pos, Finset.min'_le (F a) v (Finset.max'_mem (F a) (hF_ne a)),
    Finset.Subset.antisymm (fun t ht ↦ Finset.mem_Icc.mpr
      ⟨Finset.min'_le (F a) t ht, Finset.le_max' (F a) t ht⟩) fun t ht ↦ ?_⟩
  rw [Finset.mem_Icc] at ht; by_contra ht_not
  have hαt_ne : α t ≠ a := fun h ↦ ht_not (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
  let b : Fin s := α t
  have hut : u < t := lt_of_le_of_ne ht.1 fun h ↦ hαt_ne (h ▸ hαu)
  have htv : t < v := lt_of_le_of_ne ht.2 fun h ↦ hαt_ne (h ▸ hαv)
  have ht₀u : t₀ < u := Fin.lt_def.mpr hu_pos
  have hb_ne : b ≠ a₀ := fun hb0 ↦ (isNoncrossingSeq_iff.mp hnc) <|
    isCrossingSeq_iff.mpr ⟨t₀, u, t, v, ht₀u, hut, htv, hb0.symm,
      show α t₀ ≠ α u from hαu ▸ ha_ne.symm, hαu.trans hαv.symm⟩
  have hbS : b ∈ S := Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_univ b⟩
  have hbetween : ∀ w ∈ F b, u < w ∧ w < v := fun w hw ↦ by
    have hαw : α w = b := (Finset.mem_filter.mp hw).2
    refine ⟨lt_of_not_ge fun hwu ↦ ?_, lt_of_not_ge fun hvw ↦ ?_⟩
    · have hwu' : w < u := lt_of_le_of_ne hwu fun h ↦ hαt_ne (hαw.symm.trans (h ▸ hαu))
      exact (isNoncrossingSeq_iff.mp hnc) <| isCrossingSeq_iff.mpr
        ⟨w, u, t, v, hwu', hut, htv, hαw, show α w ≠ α u from hαw ▸ hαu ▸ hαt_ne,
          hαu.trans hαv.symm⟩
    · have hvw' : v < w := lt_of_le_of_ne hvw fun h ↦ hαt_ne (hαw.symm.trans (h ▸ hαv))
      exact (isNoncrossingSeq_iff.mp hnc) <| isCrossingSeq_iff.mpr
        ⟨u, t, v, w, hut, htv, hvw', hαu.trans hαv.symm,
          show α u ≠ α t from hαu ▸ Ne.symm hαt_ne, hαw.symm⟩
  have hmin_b := (hbetween (minP b) (Finset.min'_mem (F b) (hF_ne b))).1
  have hmax_b := (hbetween (maxP b) (Finset.max'_mem (F b) (hF_ne b))).2
  have hle_b : minP b ≤ maxP b := Finset.min'_le (F b) (maxP b) (Finset.max'_mem (F b) (hF_ne b))
  rw [Fin.lt_def] at hmin_b hmax_b; rw [Fin.le_iff_val_le_val] at hle_b
  exact (hmin b hbS).not_gt (by dsimp [span, u, v] at *; omega)

/-- Strictly monotone index map skipping the interval $[u, v]$ of length $v + 1 - u$. -/
def skipInterval {p : ℕ} (u v : Fin p) (k : Fin (p - ((v : ℕ) + 1 - (u : ℕ)))) : Fin p :=
  if (k : ℕ) < (u : ℕ) then ⟨(k : ℕ), by omega⟩
  else ⟨(k : ℕ) + ((v : ℕ) + 1 - (u : ℕ)), by omega⟩

theorem skipInterval_def {p : ℕ} (u v : Fin p) (k : Fin (p - ((v : ℕ) + 1 - (u : ℕ)))) :
    skipInterval u v k = if (k : ℕ) < (u : ℕ) then ⟨(k : ℕ), by omega⟩
      else ⟨(k : ℕ) + ((v : ℕ) + 1 - (u : ℕ)), by omega⟩ := by rfl

@[simp, grind =]
theorem val_skipInterval {p : ℕ} (u v : Fin p) (k : Fin (p - ((v : ℕ) + 1 - (u : ℕ)))) :
    (skipInterval u v k : ℕ) =
      if (k : ℕ) < (u : ℕ) then (k : ℕ) else (k : ℕ) + ((v : ℕ) + 1 - (u : ℕ)) := by
  rw [skipInterval_def]; split_ifs <;> rfl

theorem skipInterval_strictMono {p : ℕ} (u v : Fin p) : StrictMono (skipInterval u v) := by
  intro k₁ k₂ hk; rw [Fin.lt_def] at hk ⊢; rw [val_skipInterval, val_skipInterval]
  split_ifs <;> omega

theorem skipInterval_injective {p : ℕ} (u v : Fin p) : Function.Injective (skipInterval u v) :=
  (skipInterval_strictMono u v).injective

theorem skipInterval_notMem_Icc {p : ℕ} {u v : Fin p} (huv : u ≤ v)
    (k : Fin (p - ((v : ℕ) + 1 - (u : ℕ)))) : skipInterval u v k ∉ Finset.Icc u v := by
  rw [Finset.mem_Icc, Fin.le_iff_val_le_val, Fin.le_iff_val_le_val, val_skipInterval]
  rw [Fin.le_iff_val_le_val] at huv; split_ifs <;> omega

theorem exists_skipInterval_eq_of_notMem_Icc {p : ℕ} {u v t : Fin p} (huv : u ≤ v)
    (ht : t ∉ Finset.Icc u v) :
    ∃ k : Fin (p - ((v : ℕ) + 1 - (u : ℕ))), skipInterval u v k = t := by
  rw [Finset.mem_Icc, Fin.le_iff_val_le_val, Fin.le_iff_val_le_val] at ht
  rw [Fin.le_iff_val_le_val] at huv
  by_cases htu : (t : ℕ) < (u : ℕ)
  · exact ⟨⟨(t : ℕ), by omega⟩, Fin.ext (by simp [val_skipInterval, htu])⟩
  · refine ⟨⟨(t : ℕ) - ((v : ℕ) + 1 - (u : ℕ)), by omega⟩, Fin.ext ?_⟩
    rw [val_skipInterval]; dsimp; split_ifs <;> omega

/-- Sequence obtained by deleting the index block $[u, v]$ from $\alpha$. -/
def deleteBlockSeq {β : Type*} {p : ℕ} (u v : Fin p) (α : Fin p → β) :
    Fin (p - ((v : ℕ) + 1 - (u : ℕ))) → β := fun k ↦ α (skipInterval u v k)

theorem deleteBlockSeq_def {β : Type*} {p : ℕ} (u v : Fin p) (α : Fin p → β) :
    deleteBlockSeq u v α = fun k ↦ α (skipInterval u v k) := by rfl

@[simp, grind =]
theorem deleteBlockSeq_apply {β : Type*} {p : ℕ} (u v : Fin p) (α : Fin p → β)
    (k : Fin (p - ((v : ℕ) + 1 - (u : ℕ)))) :
    deleteBlockSeq u v α k = α (skipInterval u v k) := by rfl

/-- Canonical relabeling of `deleteBlockSeq u v α`. -/
def deleteBlockCanonicalSeq {β : Type*} [DecidableEq β] {p : ℕ} (u v : Fin p) (α : Fin p → β) :
    Fin (p - ((v : ℕ) + 1 - (u : ℕ))) → Fin #(Finset.univ.image (deleteBlockSeq u v α)) :=
  canonicalizeSeq (deleteBlockSeq u v α)

theorem deleteBlockCanonicalSeq_def {β : Type*} [DecidableEq β] {p : ℕ} (u v : Fin p)
    (α : Fin p → β) :
    deleteBlockCanonicalSeq u v α = canonicalizeSeq (deleteBlockSeq u v α) := by rfl

theorem isCanonicalSeq_deleteBlockCanonicalSeq {β : Type*} [DecidableEq β] {p : ℕ} (u v : Fin p)
    (α : Fin p → β) : IsCanonicalSeq (deleteBlockCanonicalSeq u v α) :=
  isCanonicalSeq_canonicalizeSeq _

theorem IsNoncrossingSeq.deleteBlockSeq {β : Type*} {p : ℕ} {α : Fin p → β}
    (hnc : IsNoncrossingSeq α) (u v : Fin p) : IsNoncrossingSeq (deleteBlockSeq u v α) := by
  rw [isNoncrossingSeq_iff, isCrossingSeq_iff]
  rintro ⟨k₁, k₂, k₃, k₄, h12, h23, h34, he13, hne12, he24⟩
  exact (isNoncrossingSeq_iff.mp hnc) <| isCrossingSeq_iff.mpr
    ⟨skipInterval u v k₁, skipInterval u v k₂, skipInterval u v k₃, skipInterval u v k₄,
      skipInterval_strictMono u v h12, skipInterval_strictMono u v h23,
      skipInterval_strictMono u v h34, he13, hne12, he24⟩

theorem IsNoncrossingSeq.deleteBlockCanonicalSeq {β : Type*} [DecidableEq β] {p : ℕ}
    {α : Fin p → β} (hnc : IsNoncrossingSeq α) (u v : Fin p) :
    IsNoncrossingSeq (Papers.arxiv_2610_33687.deleteBlockCanonicalSeq u v α) := by
  rw [deleteBlockCanonicalSeq_def, isNoncrossingSeq_canonicalizeSeq_iff]
  exact hnc.deleteBlockSeq u v

/-- Length of a consecutive occurrence block $\{t : \alpha_t = a\} = [u, v]$ is $\deg_a(\alpha)$. -/
theorem seqDeg_eq_of_filter_eq_Icc {p : ℕ} {β : Type*} [DecidableEq β] {a : β} {α : Fin p → β}
    {u v : Fin p} (hblock : ({t : Fin p | α t = a} : Finset (Fin p)) = Finset.Icc u v) :
    seqDeg a α = (v : ℕ) + 1 - (u : ℕ) := by rw [seqDeg_def, hblock, Fin.card_Icc]

/-- Deleting $\{t : \alpha_t = a\} = [u, v]$ from a canonical $s$-sequence leaves the alphabet
$\mathrm{Fin}\, s \setminus \{a\}$. -/
theorem image_deleteBlockSeq_eq_erase {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqFinset s p) {a : Fin s} {u v : Fin p} (huv : u ≤ v)
    (hblock : ({t : Fin p | α t = a} : Finset (Fin p)) = Finset.Icc u v) :
    Finset.univ.image (deleteBlockSeq u v α) = (Finset.univ : Finset (Fin s)).erase a := by
  have hsurj : Function.Surjective α := (isCanonicalSeq_iff.mp (mem_canonicalSeqFinset.mp hα)).1
  ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, deleteBlockSeq_apply,
    Finset.mem_erase, and_true]
  refine ⟨?_, fun hca ↦ ?_⟩
  · rintro ⟨k, rfl⟩ h
    exact skipInterval_notMem_Icc huv k (hblock ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  · obtain ⟨t, rfl⟩ := hsurj c
    have ht_not : t ∉ Finset.Icc u v := by
      rw [← hblock, Finset.mem_filter]; exact fun ht ↦ hca ht.2
    obtain ⟨k, rfl⟩ := exists_skipInterval_eq_of_notMem_Icc huv ht_not; exact ⟨k, rfl⟩

/-- Deleting $\{t : \alpha_t = a\} = [u, v]$ from a canonical $s$-sequence leaves $s - 1$ values. -/
theorem card_image_deleteBlockSeq_eq {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqFinset s p) {a : Fin s} {u v : Fin p} (huv : u ≤ v)
    (hblock : ({t : Fin p | α t = a} : Finset (Fin p)) = Finset.Icc u v) :
    #(Finset.univ.image (deleteBlockSeq u v α)) = s - 1 := by
  rw [image_deleteBlockSeq_eq_erase hα huv hblock, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin]

/-- Deleting $[u, v] = \{t : \alpha_t = a\}$ preserves $\deg_c$ for every $c \neq a$. -/
theorem seqDeg_deleteBlockSeq_eq {p : ℕ} {β : Type*} [DecidableEq β] {α : Fin p → β}
    {a c : β} {u v : Fin p} (huv : u ≤ v)
    (hblock : ({t : Fin p | α t = a} : Finset (Fin p)) = Finset.Icc u v) (hca : c ≠ a) :
    seqDeg c (deleteBlockSeq u v α) = seqDeg c α := by
  rw [seqDeg_def, seqDeg_def]
  refine Finset.card_bij (fun k _ ↦ skipInterval u v k)
    (fun k hk ↦ by simpa [deleteBlockSeq_apply] using hk)
    (fun _ _ _ _ h ↦ skipInterval_injective u v h) fun t ht ↦ ?_
  have hαt : α t = c := (Finset.mem_filter.mp ht).2
  have ht_not : t ∉ Finset.Icc u v := by
    rw [← hblock, Finset.mem_filter]; exact fun h ↦ hca (hαt.symm.trans h.2)
  obtain ⟨k, rfl⟩ := exists_skipInterval_eq_of_notMem_Icc huv ht_not
  exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, show deleteBlockSeq u v α k = c from hαt⟩,
    rfl⟩

private lemma alpha_finRotate_eq_iff_mem_Icc {p : ℕ} {β : Type*} [DecidableEq β] {α : Fin p → β}
    {a : β} {u v : Fin p} (hu1 : 1 ≤ (u : ℕ)) (huv : u ≤ v)
    (hblock : ({t : Fin p | α t = a} : Finset (Fin p)) = Finset.Icc u v) (t : Fin p) :
    α (finRotate p t) = a ↔ (u : ℕ) - 1 ≤ (t : ℕ) ∧ (t : ℕ) ≤ (v : ℕ) - 1 := by
  have hp : 1 ≤ p := by omega
  have hmem : α (finRotate p t) = a ↔ finRotate p t ∈ Finset.Icc u v := by
    rw [← hblock, Finset.mem_filter]; simp
  rw [hmem, Finset.mem_Icc, Fin.le_iff_val_le_val, Fin.le_iff_val_le_val, coe_finRotate_of_pos hp]
  rw [Fin.le_iff_val_le_val] at huv; split_ifs <;> omega

/-- Telescopic edge-imbalance identity for an interior consecutive block $\{t : \alpha_t = a\} =
[u, v]$ ($u \ge 1$): $e_u(a, b) - e_d(a, b) = \mathbf{1}_{i_{u-1} = b} - \mathbf{1}_{i_v = b}$. -/
theorem upEdgeMult_sub_downEdgeMult_of_block_eq_Icc {p m n : ℕ} (i : Fin p → Fin n)
    (α : Fin p → Fin m) {a : Fin m} {u v : Fin p} (hu1 : 1 ≤ (u : ℕ)) (huv : u ≤ v)
    (hblock : ({t : Fin p | α t = a} : Finset (Fin p)) = Finset.Icc u v) (b : Fin n) :
    (upEdgeMult i α a b : ℤ) - (downEdgeMult i α a b : ℤ) =
      (if i ⟨(u : ℕ) - 1, by omega⟩ = b then 1 else 0) - (if i v = b then 1 else 0) := by
  let mid : Finset (Fin p) := {t : Fin p | (u : ℕ) ≤ (t : ℕ) ∧ (t : ℕ) < (v : ℕ) ∧ i t = b}
  let uPrev : Fin p := ⟨(u : ℕ) - 1, by omega⟩
  have huv_nat : (u : ℕ) ≤ (v : ℕ) := Fin.le_iff_val_le_val.mp huv
  have hdown_eq : downEdgeMult i α a b = #mid + (if i v = b then 1 else 0) := by
    let endSet : Finset (Fin p) := if i v = b then {v} else ∅
    have hunion : ({t : Fin p | α t = a ∧ i t = b} : Finset (Fin p)) = mid ∪ endSet := by
      ext t; have hsub := Finset.ext_iff.mp hblock t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc,
        Fin.le_iff_val_le_val] at hsub
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsub, Finset.mem_union, mid, endSet]
      rcases eq_or_ne (i v) b with hiv | hiv <;> rcases eq_or_ne t v with rfl | htv
      · simp [hiv, huv_nat]
      · have hne : (t : ℕ) ≠ (v : ℕ) := fun h ↦ htv (Fin.ext h); simp [hiv, htv]; omega
      · simp [hiv]
      · have hne : (t : ℕ) ≠ (v : ℕ) := fun h ↦ htv (Fin.ext h); simp [hiv]; omega
    have hdisj : Disjoint mid endSet := Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ by
      have hlt : (t : ℕ) < (v : ℕ) := (Finset.mem_filter.mp ht₁).2.2.1
      by_cases hiv : i v = b
      · have hs1 : endSet = {v} := ite_eq_left hiv
        rw [hs1, Finset.mem_singleton] at ht₂; subst ht₂; exact lt_irrefl _ hlt
      · have hs0 : endSet = ∅ := ite_eq_right hiv
        rw [hs0] at ht₂; exact False.elim (Finset.notMem_empty _ ht₂)
    rw [downEdgeMult_def, hunion, Finset.card_union_of_disjoint hdisj]
    by_cases hiv : i v = b <;> simp [endSet, hiv]
  have hup_eq : upEdgeMult i α a b = (if i uPrev = b then 1 else 0) + #mid := by
    let startSet : Finset (Fin p) := if i uPrev = b then {uPrev} else ∅
    have hunion : ({t : Fin p | α (finRotate p t) = a ∧ i t = b} : Finset (Fin p)) =
        startSet ∪ mid := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        alpha_finRotate_eq_iff_mem_Icc hu1 huv hblock t, Finset.mem_union, startSet, mid]
      rcases eq_or_ne (i uPrev) b with hiu | hiu <;> rcases eq_or_ne t uPrev with rfl | htu
      · have hval : (uPrev : ℕ) = (u : ℕ) - 1 := rfl; simp [hiu, hval]; omega
      · have hne : (t : ℕ) ≠ (u : ℕ) - 1 := fun h ↦ htu (Fin.ext h); simp [hiu, htu]; omega
      · simp [hiu]
      · have hne : (t : ℕ) ≠ (u : ℕ) - 1 := fun h ↦ htu (Fin.ext h); simp [hiu]; omega
    have hdisj : Disjoint startSet mid := Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ by
      have hge : (u : ℕ) ≤ (t : ℕ) := (Finset.mem_filter.mp ht₂).2.1
      by_cases hiu : i uPrev = b
      · have hs1 : startSet = {uPrev} := ite_eq_left hiu
        rw [hs1, Finset.mem_singleton] at ht₁; subst ht₁; dsimp [uPrev] at hge; omega
      · have hs0 : startSet = ∅ := ite_eq_right hiu
        rw [hs0] at ht₁; exact False.elim (Finset.notMem_empty _ ht₁)
    rw [upEdgeMult_def, hunion, Finset.card_union_of_disjoint hdisj]
    by_cases hiu : i uPrev = b <;> simp [startSet, hiu]
  rw [hup_eq, hdown_eq]; push_cast; ring

/-- Deleting $[u, v] = \{t : \alpha_t = a\}$ preserves $e_d(c, b)$ for all $c \neq a$. -/
theorem downEdgeMult_deleteBlockSeq_eq {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m)
    {a c : Fin m} {u v : Fin p} (huv : u ≤ v)
    (hblock : ({t : Fin p | α t = a} : Finset (Fin p)) = Finset.Icc u v) (hca : c ≠ a)
    (b : Fin n) :
    downEdgeMult (deleteBlockSeq u v i) (deleteBlockSeq u v α) c b = downEdgeMult i α c b := by
  rw [downEdgeMult_def, downEdgeMult_def]
  refine Finset.card_bij (fun k _ ↦ skipInterval u v k)
    (fun k hk ↦ by simpa [deleteBlockSeq_apply] using hk)
    (fun _ _ _ _ h ↦ skipInterval_injective u v h) fun t ht ↦ ?_
  obtain ⟨hαt, hit⟩ := (Finset.mem_filter.mp ht).2
  have ht_not : t ∉ Finset.Icc u v := by
    rw [← hblock, Finset.mem_filter]; exact fun h ↦ hca (hαt.symm.trans h.2)
  obtain ⟨k, rfl⟩ := exists_skipInterval_eq_of_notMem_Icc huv ht_not
  exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k,
    show deleteBlockSeq u v α k = c from hαt, show deleteBlockSeq u v i k = b from hit⟩, rfl⟩

theorem card_sub_interval_pos {p : ℕ} {u v : Fin p} (hu1 : 1 ≤ (u : ℕ)) (huv : u ≤ v) :
    1 ≤ p - ((v : ℕ) + 1 - (u : ℕ)) := by
  have huv_nat : (u : ℕ) ≤ (v : ℕ) := Fin.le_iff_val_le_val.mp huv
  have ht₀ : (⟨0, by omega⟩ : Fin p) ∉ Finset.Icc u v := by
    rw [Finset.mem_Icc, Fin.le_iff_val_le_val]; dsimp; omega
  have hneq : (Finset.Icc u v).card < (Finset.univ : Finset (Fin p)).card :=
    Finset.card_lt_card ⟨Finset.subset_univ _, fun h ↦ ht₀ (h (Finset.mem_univ _))⟩
  rw [Fin.card_Icc, Finset.card_univ, Fintype.card_fin] at hneq; omega

/-- When $i_v = i_{u-1}$, deleting an interior consecutive block $[u, v] = \{t : \alpha_t = a\}$
($u \ge 1$) preserves $e_u(c, b)$ for all $c \neq a$. -/
theorem upEdgeMult_deleteBlockSeq_eq {p m n : ℕ} (i : Fin p → Fin n) (α : Fin p → Fin m)
    {a c : Fin m} {u v : Fin p} (hu1 : 1 ≤ (u : ℕ)) (huv : u ≤ v)
    (hblock : ({t : Fin p | α t = a} : Finset (Fin p)) = Finset.Icc u v) (hca : c ≠ a)
    (hiv : i v = i ⟨(u : ℕ) - 1, by omega⟩) (b : Fin n) :
    upEdgeMult (deleteBlockSeq u v i) (deleteBlockSeq u v α) c b = upEdgeMult i α c b := by
  have huv_nat : (u : ℕ) ≤ (v : ℕ) := Fin.le_iff_val_le_val.mp huv
  let d : ℕ := (v : ℕ) + 1 - (u : ℕ); let q : ℕ := p - d
  have hq1 : 1 ≤ q := card_sub_interval_pos hu1 huv
  have hp1 : 1 ≤ p := by omega
  have hu_le_q : (u : ℕ) ≤ q := by omega
  let f : Fin q → Fin p := fun k ↦ if (k : ℕ) = (u : ℕ) - 1 then v else skipInterval u v k
  have hf_val : ∀ k : Fin q, (f k : ℕ) = if (k : ℕ) = (u : ℕ) - 1 then (v : ℕ)
      else if (k : ℕ) < (u : ℕ) then (k : ℕ) else (k : ℕ) + d := fun k ↦ by
    dsimp [f]; by_cases hku : (k : ℕ) = (u : ℕ) - 1
    · simp [hku]
    · simp [hku, val_skipInterval, d]
  have hf_rot : ∀ k : Fin q, skipInterval u v (finRotate q k) = finRotate p (f k) := fun k ↦ by
    ext; rw [val_skipInterval, coe_finRotate_of_pos hq1 k, coe_finRotate_of_pos hp1 (f k), hf_val k]
    have hk_lt : (k : ℕ) < q := k.isLt; split_ifs <;> omega
  have hf_i : ∀ k : Fin q, deleteBlockSeq u v i k = i (f k) := fun k ↦ by
    rw [deleteBlockSeq_apply]; dsimp [f]
    split_ifs with hku
    · have hskip : skipInterval u v k = ⟨(u : ℕ) - 1, by omega⟩ := by
        ext; rw [val_skipInterval]; dsimp; split_ifs <;> omega
      rw [hskip, hiv]
    · rfl
  rw [upEdgeMult_def, upEdgeMult_def]
  refine Finset.card_bij (fun k _ ↦ f k)
    (fun k hk ↦ ?_) (fun k₁ _ k₂ _ hfk ↦ ?_) (fun t ht ↦ ?_)
  · obtain ⟨hαk, hik⟩ := (Finset.mem_filter.mp hk).2
    rw [deleteBlockSeq_apply, hf_rot k] at hαk; rw [hf_i k] at hik
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαk, hik⟩
  · have hv1 := congrArg Fin.val hfk; rw [hf_val k₁, hf_val k₂] at hv1
    have hk1 := k₁.isLt; have hk2 := k₂.isLt; ext; split_ifs at hv1 <;> omega
  · obtain ⟨hαt, hit⟩ := (Finset.mem_filter.mp ht).2
    have ht_not_rot : ¬ ((u : ℕ) - 1 ≤ (t : ℕ) ∧ (t : ℕ) ≤ (v : ℕ) - 1) := by
      rw [← alpha_finRotate_eq_iff_mem_Icc hu1 huv hblock t]
      exact fun h ↦ hca (hαt.symm.trans h)
    rcases eq_or_ne t v with rfl | htv
    · let k₀ : Fin q := ⟨(u : ℕ) - 1, by omega⟩
      have hfk₀ : f k₀ = t := by simp [f, k₀]
      exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀,
        by rw [deleteBlockSeq_apply, hf_rot k₀, hfk₀]; exact hαt,
        by rw [hf_i k₀, hfk₀]; exact hit⟩, hfk₀⟩
    · have ht_ne_v : (t : ℕ) ≠ (v : ℕ) := fun h ↦ htv (Fin.ext h)
      have ht_ord : (t : ℕ) < (u : ℕ) - 1 ∨ (v : ℕ) < (t : ℕ) := by omega
      by_cases htu : (t : ℕ) < (u : ℕ) - 1
      · let k₀ : Fin q := ⟨(t : ℕ), by omega⟩
        have hfk₀ : f k₀ = t := by ext; rw [hf_val k₀]; dsimp [k₀]; split_ifs <;> omega
        exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀,
          by rw [deleteBlockSeq_apply, hf_rot k₀, hfk₀]; exact hαt,
          by rw [hf_i k₀, hfk₀]; exact hit⟩, hfk₀⟩
      · let k₀ : Fin q := ⟨(t : ℕ) - d, by omega⟩
        have hfk₀ : f k₀ = t := by ext; rw [hf_val k₀]; dsimp [k₀]; split_ifs <;> omega
        exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀,
          by rw [deleteBlockSeq_apply, hf_rot k₀, hfk₀]; exact hαt,
          by rw [hf_i k₀, hfk₀]; exact hit⟩, hfk₀⟩

end BlockDeletion

end Papers.arxiv_2610_33687
