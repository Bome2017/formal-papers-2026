module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Arcis, "A note on the submonoids of
   the tied-symmetric monoid containing the symmetric group", arXiv:2607.03727,
   https://arxiv.org/abs/2607.03727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SemidirectProduct.MonoidSemidirect
public import PaperLib.GroupTheory.SemidirectProduct.MonoidSetoidAction
public import PaperLib.Order.UpperLower.Antichain
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Basic Definitions for the Tied-Symmetric Monoid and Its Submonoids

Foundational definitions and basic API for the tied-symmetric monoid
$T\mathfrak{S}_n = \mathcal{P}_n \rtimes \mathfrak{S}_n$, its embedded symmetric group
$\mathfrak{S}_n$, its lattice of set partitions $\mathcal{P}_n$, simple transpositions
$s_1, \dots, s_{n-1}$, partition types $\|e\| \in \mathrm{Par}_n$, $\mathcal{J}$-classes
$J_\lambda$, the product-coarsening partial order $\preceq$ on $\mathrm{Par}_n$ and
$\mathrm{Par}_n^* = \mathrm{Par}_n \setminus \{(1,\dots,1)\}$, and the minimum non-singleton
part invariant $\varsigma(\lambda)$.

## Main declarations

- `PartitionMonoid`, `setoidPermAction`, `TiedSymmetricMonoid`, `symEmbedding`,
  `partitionEmbedding`, `symSubmonoid`, `partitionSubmonoid`, `partitionSubmonoidOf`,
  `SymContainingSubmonoid`.
- `simpleTransposition`, `simpleTranspositionInTSym`, `subgroupClosure_range_simpleTransposition`,
  `submonoidClosure_range_simpleTranspositionInTSym`.
- `partitionType`, `ProperPartition`, `jClass`, `PartitionProdLE`, `minNonOnePart`.

## Source correspondence

- `main.tex`:
  - Section  (Introduction, lines 91–105): $\mathfrak{S}_n$, simple transpositions
    $s_1, \dots, s_{n-1}$ (`[Moo896]`), set-partition lattice $\mathcal{P}_n$, tied-symmetric
    monoid $T\mathfrak{S}_n = \mathcal{P}_n \rtimes \mathfrak{S}_n$ (`[AiArJu23]`), block-size
    type $\|e\| \in \mathrm{Par}_n$, partial order $\lambda \preceq \lambda'$ (`[OrSaSchZa25]`),
    and $\mathrm{Par}_n^* = \mathrm{Par}_n \setminus \{(1, \dots, 1)\}$.
  - Section  (lines 111–135): left-factor idempotent submonoid
    $\mathcal{P}_n^M = \mathcal{P}_n \cap M$, $\mathcal{J}$-classes $J_\lambda$, and
    smallest non-$1$ part $\varsigma(\lambda)$ (line 161).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_03727

open scoped Monoid Setoid

/-! ### 1. Set Partitions, Symmetric Group Action, and the Tied-Symmetric Monoid -/

/-- The lattice $\mathcal{P}_n$ of set partitions of $[n] = \{0, \dots, n - 1\}$ (modeled as
equivalence relations `Setoid (Fin n)`) equipped with its supremum monoid structure ($1 = \bot$,
$e_1 \cdot e_2 = e_1 \sqcup e_2$). -/
abbrev PartitionMonoid (n : ℕ) : Type :=
  Semigroup.SupMonoid (Setoid (Fin n))

/-- Left action of the symmetric group $\mathfrak{S}_n = \mathrm{Perm}(\mathrm{Fin}\,n)$ on
$\mathcal{P}_n$ by monoid endomorphisms induced by $s \cdot e$. -/
def setoidPermAction (n : ℕ) : Equiv.Perm (Fin n) →* Monoid.End (PartitionMonoid n) where
  toFun s := Semigroup.SupMonoid.endOfOrderIso s.setoidOrderIso
  map_one' := MonoidHom.ext fun _ ↦ Semigroup.SupMonoid.ext rfl
  map_mul' _ _ := MonoidHom.ext fun _ ↦ Semigroup.SupMonoid.ext rfl

/-- Definitional unfolding of `setoidPermAction`. -/
lemma setoidPermAction_def (n : ℕ) (s : Equiv.Perm (Fin n)) (e : PartitionMonoid n) :
    setoidPermAction n s e = Semigroup.SupMonoid.ofSup (s • e.toSup) :=
  rfl

/-- Evaluation of `setoidPermAction n s` on `e : PartitionMonoid n`. -/
@[simp, grind =]
theorem setoidPermAction_apply (n : ℕ) (s : Equiv.Perm (Fin n)) (e : PartitionMonoid n) :
    setoidPermAction n s e = Semigroup.SupMonoid.ofSup (s • e.toSup) :=
  rfl

/-- The tied-symmetric monoid $T\mathfrak{S}_n = \mathcal{P}_n \rtimes \mathfrak{S}_n$. -/
abbrev TiedSymmetricMonoid (n : ℕ) : Type :=
  PartitionMonoid n ⋊ₘ[setoidPermAction n] Equiv.Perm (Fin n)

/-- Canonical right embedding $\mathfrak{S}_n \hookrightarrow T\mathfrak{S}_n$,
$s \mapsto (1, s)$. -/
def symEmbedding (n : ℕ) : Equiv.Perm (Fin n) →* TiedSymmetricMonoid n :=
  Monoid.SemidirectProduct.inr

/-- Definitional unfolding of `symEmbedding`. -/
lemma symEmbedding_def (n : ℕ) :
    symEmbedding n = Monoid.SemidirectProduct.inr :=
  rfl

/-- Evaluation of `symEmbedding n` on `s : Equiv.Perm (Fin n)`. -/
@[simp, grind =]
theorem symEmbedding_apply (n : ℕ) (s : Equiv.Perm (Fin n)) :
    symEmbedding n s = Monoid.SemidirectProduct.inr s :=
  rfl

/-- `symEmbedding n` is injective. -/
theorem symEmbedding_injective (n : ℕ) : Function.Injective (symEmbedding n) :=
  Monoid.SemidirectProduct.inr_injective

/-- Canonical left embedding $\mathcal{P}_n \hookrightarrow T\mathfrak{S}_n$,
$e \mapsto (e, 1)$. -/
def partitionEmbedding (n : ℕ) : PartitionMonoid n →* TiedSymmetricMonoid n :=
  Monoid.SemidirectProduct.inl

/-- Definitional unfolding of `partitionEmbedding`. -/
lemma partitionEmbedding_def (n : ℕ) :
    partitionEmbedding n = Monoid.SemidirectProduct.inl :=
  rfl

/-- Evaluation of `partitionEmbedding n` on `e : PartitionMonoid n`. -/
@[simp, grind =]
theorem partitionEmbedding_apply (n : ℕ) (e : PartitionMonoid n) :
    partitionEmbedding n e = Monoid.SemidirectProduct.inl e :=
  rfl

/-- `partitionEmbedding n` is injective. -/
theorem partitionEmbedding_injective (n : ℕ) : Function.Injective (partitionEmbedding n) :=
  Monoid.SemidirectProduct.inl_injective

/-- The symmetric group $\mathfrak{S}_n$ identified as the subgroup/submonoid of units of
$T\mathfrak{S}_n$. -/
def symSubmonoid (n : ℕ) : Submonoid (TiedSymmetricMonoid n) :=
  MonoidHom.mrange (symEmbedding n)

/-- Definitional unfolding of `symSubmonoid`. -/
lemma symSubmonoid_def (n : ℕ) : symSubmonoid n = MonoidHom.mrange (symEmbedding n) :=
  rfl

/-- Membership characterization for `symSubmonoid n`. -/
@[simp, grind =]
theorem mem_symSubmonoid_iff {n : ℕ} {x : TiedSymmetricMonoid n} :
    x ∈ symSubmonoid n ↔ ∃ s : Equiv.Perm (Fin n), symEmbedding n s = x :=
  Iff.rfl

/-- An element $x \in T\mathfrak{S}_n$ lies in $\mathfrak{S}_n$ if and only if $x_1 = 1$. -/
theorem mem_symSubmonoid_iff_left_eq_one {n : ℕ} {x : TiedSymmetricMonoid n} :
    x ∈ symSubmonoid n ↔ x.left = 1 := by
  rw [mem_symSubmonoid_iff]
  exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ rfl, fun h ↦ ⟨x.right, Monoid.SemidirectProduct.ext h.symm rfl⟩⟩

/-- The set-partition submonoid $\mathcal{P}_n \le T\mathfrak{S}_n$. -/
def partitionSubmonoid (n : ℕ) : Submonoid (TiedSymmetricMonoid n) :=
  MonoidHom.mrange (partitionEmbedding n)

/-- Definitional unfolding of `partitionSubmonoid`. -/
lemma partitionSubmonoid_def (n : ℕ) :
    partitionSubmonoid n = MonoidHom.mrange (partitionEmbedding n) :=
  rfl

/-- Membership characterization for `partitionSubmonoid n`. -/
@[simp, grind =]
theorem mem_partitionSubmonoid_iff {n : ℕ} {x : TiedSymmetricMonoid n} :
    x ∈ partitionSubmonoid n ↔ ∃ e : PartitionMonoid n, partitionEmbedding n e = x :=
  Iff.rfl

/-- An element $x \in T\mathfrak{S}_n$ lies in $\mathcal{P}_n$ if and only if $x_2 = 1$. -/
theorem mem_partitionSubmonoid_iff_right_eq_one {n : ℕ} {x : TiedSymmetricMonoid n} :
    x ∈ partitionSubmonoid n ↔ x.right = 1 := by
  rw [mem_partitionSubmonoid_iff]
  exact ⟨fun ⟨e, he⟩ ↦ he ▸ rfl, fun h ↦ ⟨x.left, Monoid.SemidirectProduct.ext rfl h.symm⟩⟩

/-- The submonoid of idempotents $\mathcal{P}_n^M = \mathcal{P}_n \cap M$ of a submonoid
$M \le T\mathfrak{S}_n$, realized as a submonoid of $\mathcal{P}_n$. -/
def partitionSubmonoidOf {n : ℕ} (M : Submonoid (TiedSymmetricMonoid n)) :
    Submonoid (PartitionMonoid n) :=
  Monoid.SemidirectProduct.leftSubmonoid M

/-- Definitional unfolding of `partitionSubmonoidOf`. -/
lemma partitionSubmonoidOf_def {n : ℕ} (M : Submonoid (TiedSymmetricMonoid n)) :
    partitionSubmonoidOf M = Monoid.SemidirectProduct.leftSubmonoid M :=
  rfl

/-- Membership characterization for `partitionSubmonoidOf M`. -/
@[simp, grind =]
theorem mem_partitionSubmonoidOf_iff {n : ℕ} {M : Submonoid (TiedSymmetricMonoid n)}
    {e : PartitionMonoid n} :
    e ∈ partitionSubmonoidOf M ↔ partitionEmbedding n e ∈ M :=
  Iff.rfl

/-- The embedded image of $\mathcal{P}_n^M$ in $T\mathfrak{S}_n$ equals
$\mathcal{P}_n \cap M$. -/
theorem map_partitionSubmonoidOf_eq_inf {n : ℕ} (M : Submonoid (TiedSymmetricMonoid n)) :
    (partitionSubmonoidOf M).map (partitionEmbedding n) = partitionSubmonoid n ⊓ M := by
  ext x
  simp only [Submonoid.mem_map, mem_partitionSubmonoidOf_iff, Submonoid.mem_inf,
    mem_partitionSubmonoid_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨⟨e, rfl⟩, he⟩
  · rintro ⟨⟨e, rfl⟩, hx⟩
    exact ⟨e, hx, rfl⟩

/-- The subtype of submonoids of $T\mathfrak{S}_n$ containing $\mathfrak{S}_n$. -/
abbrev SymContainingSubmonoid (n : ℕ) : Type :=
  {M : Submonoid (TiedSymmetricMonoid n) // symSubmonoid n ≤ M}

/-! ### 2. Simple Transpositions Generating $\mathfrak{S}_n$ -/

/-- The $i$-th simple transposition $s_i = (i\;\;i+1) \in \mathfrak{S}_n$ for
$i \in \{0, \dots, n - 2\}$. -/
def simpleTransposition {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  TauCeti.BraidGroup.transposition i

/-- Definitional unfolding of `simpleTransposition`. -/
lemma simpleTransposition_def {n : ℕ} (i : Fin (n - 1)) :
    simpleTransposition i = TauCeti.BraidGroup.transposition i :=
  rfl

/-- Simple transpositions are involutions ($s_i^2 = 1$). -/
@[simp]
theorem simpleTransposition_mul_self {n : ℕ} (i : Fin (n - 1)) :
    simpleTransposition i * simpleTransposition i = 1 :=
  TauCeti.BraidGroup.transposition_mul_self i

/-- The image of $s_i$ in $T\mathfrak{S}_n$. -/
def simpleTranspositionInTSym {n : ℕ} (i : Fin (n - 1)) : TiedSymmetricMonoid n :=
  symEmbedding n (simpleTransposition i)

/-- Definitional unfolding of `simpleTranspositionInTSym`. -/
lemma simpleTranspositionInTSym_def {n : ℕ} (i : Fin (n - 1)) :
    simpleTranspositionInTSym i = symEmbedding n (simpleTransposition i) :=
  rfl

/-- Moore's presentation corollary: the simple transpositions $s_1, \dots, s_{n-1}$ generate
$\mathfrak{S}_n$ as a group. -/
theorem subgroupClosure_range_simpleTransposition (n : ℕ) :
    Subgroup.closure (Set.range (simpleTransposition (n := n))) = ⊤ := by
  refine eq_top_iff.mpr ?_
  intro s
  induction s using (TauCeti.permCoxeterSystem n).simple_induction with
  | simple i =>
    intro _
    rw [TauCeti.permCoxeterSystem_simple]
    exact Subgroup.subset_closure ⟨i, rfl⟩
  | one => exact fun _ ↦ Subgroup.one_mem _
  | mul _ _ hw₁ hw₂ => exact fun _ ↦ Subgroup.mul_mem _ (hw₁ trivial) (hw₂ trivial)

/-- The simple transpositions $s_1, \dots, s_{n-1}$ generate $\mathfrak{S}_n$ as a submonoid
(since each $s_i$ has order $2$). -/
theorem submonoidClosure_range_simpleTransposition (n : ℕ) :
    Submonoid.closure (Set.range (simpleTransposition (n := n))) = ⊤ := by
  let H : Subgroup (Equiv.Perm (Fin n)) :=
    { toSubmonoid := Submonoid.closure (Set.range (simpleTransposition (n := n)))
      inv_mem' := by
        intro s hs
        induction hs using Submonoid.closure_induction with
        | mem _ hx =>
          rcases hx with ⟨i, rfl⟩
          have hinv : (simpleTransposition i)⁻¹ = simpleTransposition i :=
            inv_eq_of_mul_eq_one_right (simpleTransposition_mul_self i)
          rw [hinv]
          exact Submonoid.subset_closure ⟨i, rfl⟩
        | one => rw [inv_one]; exact Submonoid.one_mem _
        | mul _ _ _ _ iha ihb =>
          rw [mul_inv_rev]
          exact Submonoid.mul_mem _ ihb iha }
  have hH : H = ⊤ := by
    rw [eq_top_iff, ← subgroupClosure_range_simpleTransposition n]
    exact (Subgroup.closure_le _).mpr fun _ hx ↦ Submonoid.subset_closure hx
  exact eq_top_iff.mpr fun s _ ↦ by
    have hs : s ∈ H := hH ▸ Subgroup.mem_top s
    exact hs

/-- The simple transpositions in $T\mathfrak{S}_n$ generate `symSubmonoid n`. -/
theorem submonoidClosure_range_simpleTranspositionInTSym (n : ℕ) :
    Submonoid.closure (Set.range (simpleTranspositionInTSym (n := n))) = symSubmonoid n := by
  have hrange : Set.range (simpleTranspositionInTSym (n := n)) =
      (symEmbedding n) '' Set.range (simpleTransposition (n := n)) := by
    ext x
    simp [simpleTranspositionInTSym]
  rw [hrange, ← MonoidHom.map_mclosure, submonoidClosure_range_simpleTransposition n]
  ext x
  simp [symSubmonoid]

/-! ### 3. Partition Types, $\mathcal{J}$-Classes, and the Coarsening-Type Partial Order -/

/-- The integer partition type $\|e\| \in \mathrm{Par}_n$ of a set partition $e \in \mathcal{P}_n$,
recording its sorted block sizes. -/
noncomputable def partitionType {n : ℕ} (e : PartitionMonoid n) : n.Partition :=
  e.toSup.finBlockPartition

/-- Definitional unfolding of `partitionType`. -/
lemma partitionType_def {n : ℕ} (e : PartitionMonoid n) :
    partitionType e = e.toSup.finBlockPartition :=
  rfl

/-- Evaluation of `partitionType` on `Semigroup.SupMonoid.ofSup r`. -/
@[simp, grind =]
theorem partitionType_ofSup {n : ℕ} (r : Setoid (Fin n)) :
    partitionType (Semigroup.SupMonoid.ofSup r) = r.finBlockPartition :=
  rfl

/-- Acting by $s \in \mathfrak{S}_n$ preserves the partition type $\|s \cdot e\| = \|e\|$. -/
@[grind =]
theorem partitionType_smul {n : ℕ} (s : Equiv.Perm (Fin n)) (e : PartitionMonoid n) :
    partitionType (setoidPermAction n s e) = partitionType e :=
  Setoid.finBlockPartition_smul s e.toSup

/-- The identity partition $1 \in \mathcal{P}_n$ has type $(1, \dots, 1)$. -/
@[simp, grind =]
theorem partitionType_one (n : ℕ) :
    partitionType (1 : PartitionMonoid n) = TauCeti.Nat.Partition.ones n :=
  Setoid.finBlockPartition_bot

/-- An element $e \in \mathcal{P}_n$ has type $(1, \dots, 1)$ iff $e = 1$. -/
theorem partitionType_eq_ones_iff {n : ℕ} {e : PartitionMonoid n} :
    partitionType e = TauCeti.Nat.Partition.ones n ↔ e = 1 :=
  Setoid.finBlockPartition_eq_ones_iff.trans Semigroup.SupMonoid.ext_iff.symm

/-- Two set partitions in $\mathcal{P}_n$ have the same type iff they lie in the same
$\mathfrak{S}_n$-orbit. -/
theorem partitionType_eq_iff_exists_perm_smul {n : ℕ} {e₁ e₂ : PartitionMonoid n} :
    partitionType e₁ = partitionType e₂ ↔ ∃ s : Equiv.Perm (Fin n), setoidPermAction n s e₁ = e₂ :=
  Setoid.finBlockPartition_eq_iff_exists_perm_smul.trans
    (exists_congr fun _ ↦ Semigroup.SupMonoid.ext_iff.symm)

/-- Canonical set partition $e_\mu \in \mathcal{P}_n$ of prescribed type
$\mu \in \mathrm{Par}_n$. -/
def canonicalPartition {n : ℕ} (μ : n.Partition) : PartitionMonoid n :=
  Semigroup.SupMonoid.ofSup (Nat.Partition.canonicalSetoid μ)

/-- `canonicalPartition μ` has partition type $\mu$. -/
@[simp, grind =]
theorem partitionType_canonicalPartition {n : ℕ} (μ : n.Partition) :
    partitionType (canonicalPartition μ) = μ :=
  Nat.Partition.finBlockPartition_canonicalSetoid μ

/-- The set $\mathrm{Par}_n^* = \mathrm{Par}_n \setminus \{(1, \dots, 1)\}$ of non-trivial
partitions of $n$. -/
abbrev ProperPartition (n : ℕ) : Type :=
  {μ : n.Partition // μ ≠ TauCeti.Nat.Partition.ones n}

/-- The $\mathcal{J}$-class $J_\mu = \{x \in T\mathfrak{S}_n \mid \|x_1\| = \mu\}$
indexed by $\mu \in \mathrm{Par}_n$. -/
def jClass (n : ℕ) (μ : n.Partition) : Set (TiedSymmetricMonoid n) :=
  {x | partitionType x.left = μ}

/-- Definitional unfolding of `jClass`. -/
lemma jClass_def (n : ℕ) (μ : n.Partition) :
    jClass n μ = {x | partitionType x.left = μ} :=
  rfl

/-- Membership characterization for `jClass n μ`. -/
@[simp, grind =]
theorem mem_jClass_iff {n : ℕ} {μ : n.Partition} {x : TiedSymmetricMonoid n} :
    x ∈ jClass n μ ↔ partitionType x.left = μ :=
  Iff.rfl

/-- The $\mathcal{J}$-class indexed by $(1, \dots, 1)$ is $\mathfrak{S}_n$. -/
theorem jClass_ones_eq_symSubmonoid (n : ℕ) :
    jClass n (TauCeti.Nat.Partition.ones n) = (symSubmonoid n : Set (TiedSymmetricMonoid n)) := by
  ext x
  rw [mem_jClass_iff, SetLike.mem_coe, mem_symSubmonoid_iff_left_eq_one,
    partitionType_eq_ones_iff]

/-- The product-generated relation $\mu \preceq \mu'$ on $\mathrm{Par}_n$: there exist
non-empty $d_1, \dots, d_r \in \mathcal{P}_n$ with $\|d_1 \cdots d_r\| = \mu$ and
$\|d_1\| = \cdots = \|d_r\| = \mu'$. -/
def PartitionProdLE {n : ℕ} (μ μ' : n.Partition) : Prop :=
  ∃ l : List (PartitionMonoid n), l ≠ [] ∧ (∀ d ∈ l, partitionType d = μ') ∧
    partitionType l.prod = μ

/-- Definitional unfolding of `PartitionProdLE`. -/
lemma partitionProdLE_def {n : ℕ} (μ μ' : n.Partition) :
    PartitionProdLE μ μ' =
      ∃ l : List (PartitionMonoid n), l ≠ [] ∧ (∀ d ∈ l, partitionType d = μ') ∧
        partitionType l.prod = μ :=
  rfl

/-- Reflexivity of `PartitionProdLE`. -/
theorem PartitionProdLE.refl {n : ℕ} (μ : n.Partition) : PartitionProdLE μ μ := by
  refine ⟨[canonicalPartition μ], List.cons_ne_nil _ _, ?_, ?_⟩
  · intro d hd
    rcases List.mem_singleton.mp hd with rfl
    exact partitionType_canonicalPartition μ
  · rw [List.prod_singleton]
    exact partitionType_canonicalPartition μ

/-- Transitivity of `PartitionProdLE`. -/
theorem PartitionProdLE.trans {n : ℕ} {μ₁ μ₂ μ₃ : n.Partition}
    (h₁₂ : PartitionProdLE μ₁ μ₂) (h₂₃ : PartitionProdLE μ₂ μ₃) :
    PartitionProdLE μ₁ μ₃ := by
  classical
  obtain ⟨l₁, hl₁_ne, hl₁_type, hl₁_prod⟩ := h₁₂
  obtain ⟨l₂, hl₂_ne, hl₂_type, hl₂_prod⟩ := h₂₃
  have hex : ∀ d ∈ l₁, ∃ s : Equiv.Perm (Fin n), setoidPermAction n s l₂.prod = d := by
    intro d hd
    exact partitionType_eq_iff_exists_perm_smul.mp (hl₂_prod.trans (hl₁_type d hd).symm)
  choose s hs using hex
  let l₃ : List (PartitionMonoid n) :=
    l₁.attach.flatMap fun d ↦ l₂.map (setoidPermAction n (s d.1 d.2))
  refine ⟨l₃, ?_, ?_, ?_⟩
  · obtain ⟨d₀, hd₀⟩ := List.exists_mem_of_ne_nil l₁ hl₁_ne
    obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil l₂ hl₂_ne
    intro hnil
    have hmem : setoidPermAction n (s d₀ hd₀) c₀ ∈ l₃ := by
      refine List.mem_flatMap.mpr ⟨⟨d₀, hd₀⟩, List.mem_attach _ _, ?_⟩
      exact List.mem_map.mpr ⟨c₀, hc₀, rfl⟩
    rw [hnil] at hmem
    cases hmem
  · intro c hc
    obtain ⟨d, _, hc'⟩ := List.mem_flatMap.mp hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
    rw [partitionType_smul]
    exact hl₂_type c₀ hc₀
  · have hprod_eq : l₃.prod = l₁.prod := by
      have hmap_prod : ∀ (σ : Equiv.Perm (Fin n)) (m : List (PartitionMonoid n)),
          (m.map (setoidPermAction n σ)).prod = setoidPermAction n σ m.prod := by
        intro σ m
        induction m with
        | nil => simp
        | cons a tl ih => simp [ih]
      have hflat : ∀ (k : List {d // d ∈ l₁}),
          (k.flatMap fun d ↦ l₂.map (setoidPermAction n (s d.1 d.2))).prod =
            (k.map Subtype.val).prod := by
        intro k
        induction k with
        | nil => rfl
        | cons d tl ih =>
          rw [List.flatMap_cons, List.prod_append, hmap_prod, hs d.1 d.2, ih,
            List.map_cons, List.prod_cons]
      rw [hflat l₁.attach, List.attach_map_subtype_val]
    rw [hprod_eq, hl₁_prod]

/-- The smallest part $\varsigma(\mu)$ of $\mu \in \mathrm{Par}_n$ not equal to $1$,
valued in `WithTop ℕ` (`⊤` when $\mu = (1, \dots, 1)$). -/
def minNonOnePart {n : ℕ} (μ : n.Partition) : WithTop ℕ :=
  ((μ.parts.filter (· ≠ 1)).map (WithTop.some)).inf

/-- Definitional unfolding of `minNonOnePart`. -/
lemma minNonOnePart_def {n : ℕ} (μ : n.Partition) :
    minNonOnePart μ = ((μ.parts.filter (· ≠ 1)).map (WithTop.some)).inf :=
  rfl

/-- For any part $p \in \mu.\mathrm{parts}$ with $p \ne 1$, $\varsigma(\mu) \le p$. -/
theorem minNonOnePart_le_of_mem {n : ℕ} {μ : n.Partition} {p : ℕ}
    (hp : p ∈ μ.parts) (hp1 : p ≠ 1) :
    minNonOnePart μ ≤ (p : WithTop ℕ) := by
  apply Multiset.inf_le
  exact Multiset.mem_map.mpr ⟨p, Multiset.mem_filter.mpr ⟨hp, hp1⟩, rfl⟩

/-- `minNonOnePart μ` is bounded below by any common lower bound on non-1 parts of $\mu$. -/
theorem le_minNonOnePart {n : ℕ} {μ : n.Partition} {m : WithTop ℕ}
    (hm : ∀ p ∈ μ.parts, p ≠ 1 → m ≤ (p : WithTop ℕ)) :
    m ≤ minNonOnePart μ := by
  refine Multiset.le_inf.mpr fun x hx ↦ ?_
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨hp_mem, hp1⟩ := Multiset.mem_filter.mp hp
  exact hm p hp_mem hp1

/-- `minNonOnePart μ = ⊤` if and only if $\mu = (1, \dots, 1)$. -/
theorem minNonOnePart_eq_top_iff {n : ℕ} {μ : n.Partition} :
    minNonOnePart μ = ⊤ ↔ μ = TauCeti.Nat.Partition.ones n := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : ∀ p ∈ μ.parts, p = 1 := by
      intro p hp
      by_contra hp1
      have hle := minNonOnePart_le_of_mem hp hp1
      rw [h] at hle
      simp at hle
    ext1
    rw [TauCeti.Nat.Partition.ones_parts]
    refine Multiset.eq_replicate.mpr ⟨?_, h1⟩
    have hsum : μ.parts.sum = μ.parts.card := by
      rw [Multiset.eq_replicate_of_mem h1, Multiset.sum_replicate, smul_eq_mul, mul_one,
        Multiset.card_replicate]
    rw [← hsum, μ.parts_sum]
  · subst h
    have hempty : ((TauCeti.Nat.Partition.ones n).parts.filter (· ≠ 1)) = 0 := by
      rw [TauCeti.Nat.Partition.ones_parts, Multiset.filter_eq_nil]
      intro p hp
      rw [Multiset.mem_replicate] at hp
      exact not_not.mpr hp.2
    rw [minNonOnePart_def, hempty, Multiset.map_zero, Multiset.inf_zero]

/-- For every proper partition $\mu \in \mathrm{Par}_n^*$, $\varsigma(\mu) \ge 2$. -/
theorem two_le_minNonOnePart {n : ℕ} (μ : ProperPartition n) :
    (2 : WithTop ℕ) ≤ minNonOnePart μ.1 := by
  refine le_minNonOnePart fun p hp hp1 ↦ ?_
  have hp_pos : 0 < p := μ.1.parts_pos hp
  have hp2 : 2 ≤ p := by omega
  exact WithTop.coe_le_coe.mpr hp2

end Papers.arxiv_2607_03727
