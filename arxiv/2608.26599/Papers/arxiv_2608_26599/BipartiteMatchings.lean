module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Chen, Eric Vigoda, Xiongxin Yang,
   "Faster FPRAS for the Permanent via Restricted Poincaré Inequalities and Coupled Flows",
   arXiv:2608.26599 (v1), https://arxiv.org/abs/2608.26599. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm

/-!
# Bipartite Matchings, Partition Functions, and Ideal Hole Weights

This module formalizes bipartite matchings on `Fin n × Fin n`, perfect and near-perfect
matchings, the unified matching space
$\Omega = \mathcal{P} \sqcup \bigsqcup_{(u,z)} \mathcal{N}(u,z)$, multiplicative activity weights,
partition functions $Z_\emptyset = \mathrm{per}(\lambda)$ and $Z_{uz}$, ideal hole weights
$w^*(u, z) = Z_\emptyset / Z_{uz}$, hole insertion and edge deletion bijections, and row/column
permanent expansion identities under standard Lean axioms.

## Main declarations

* `IsBipartiteMatching`, `PerfectMatching`, `NearPerfectMatching`, `MatchingSpace`:
  bipartite matchings on `Fin n × Fin n` and the unified space $\Omega$.
* `perfectMatchingEquivPerm`, `NearPerfectMatching.equivSubtypes`,
  `card_perfectMatching`, `card_nearPerfectMatching`: canonical bijections with permutations
  and restricted bijections, together with exact factorial cardinalities.
* `NearPerfectMatching.insertHole`, `PerfectMatching.eraseEdge`,
  `perfectMatchingEquivSigmaLeft`, `perfectMatchingEquivSigmaRight`: mutual inverses between
  near-perfect matchings and perfect matchings via hole insertion and edge deletion.
* `matchingWeight`, `perfectPartFn`, `nearPerfectPartFn`, `idealHoleWeight`,
  `perfectPartFn_eq_permanent`: activity weights, partition functions, and ideal hole weights.
* `sum_lam_mul_nearPerfectPartFn_left`, `sum_lam_mul_nearPerfectPartFn_right`,
  `lam_mul_nearPerfectPartFn_le_perfectPartFn`: permanent expansion along a fixed column or row,
  and the hole-insertion upper bound $\lambda(u, z) Z_{uz} \le Z_\emptyset$.

## Source correspondence

* `arXiv:2608.26599v1` (`main.tex`):
  * Perfect and near-perfect matchings and ideal hole weights (,
    lines 180–198, 240–298, 928–941, 1004–1010)
  * Hole-insertion bound $\lambda_{(u,z)} Z_{uz} \le Z_\emptyset$ (lines 1380–1386, 1464–1470)

## Formalization Notes

None.
-/

public section

open Finset Equiv

namespace Papers.arxiv_2608_26599

/-! ### Bipartite Matchings -/

/-- A finite set of bipartite edges on `Fin n × Fin n` is a matching if left endpoints
uniquely determine right endpoints and vice versa. -/
def IsBipartiteMatching {n : ℕ} (M : Finset (Fin n × Fin n)) : Prop :=
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, (e₁.1 = e₂.1 ↔ e₁.2 = e₂.2)

theorem isBipartiteMatching_def {n : ℕ} (M : Finset (Fin n × Fin n)) :
    IsBipartiteMatching M ↔ ∀ e₁ ∈ M, ∀ e₂ ∈ M, (e₁.1 = e₂.1 ↔ e₁.2 = e₂.2) :=
  Iff.rfl

/-- Decidability of `IsBipartiteMatching` on finite edge sets. -/
instance instDecidablePredIsBipartiteMatching {n : ℕ} :
    DecidablePred (@IsBipartiteMatching n) :=
  fun _ ↦ decidable_of_iff _ (isBipartiteMatching_def _).symm

namespace IsBipartiteMatching

@[simp]
theorem empty {n : ℕ} : IsBipartiteMatching (∅ : Finset (Fin n × Fin n)) := by
  intro _ h; cases h

theorem mono {n : ℕ} {M₁ M₂ : Finset (Fin n × Fin n)}
    (h : IsBipartiteMatching M₂) (hsub : M₁ ⊆ M₂) : IsBipartiteMatching M₁ :=
  fun e₁ he₁ e₂ he₂ ↦ h e₁ (hsub he₁) e₂ (hsub he₂)

theorem erase {n : ℕ} {M : Finset (Fin n × Fin n)}
    (h : IsBipartiteMatching M) (e : Fin n × Fin n) : IsBipartiteMatching (M.erase e) :=
  h.mono (erase_subset _ _)

theorem insert {n : ℕ} {M : Finset (Fin n × Fin n)} (h : IsBipartiteMatching M)
    {e : Fin n × Fin n} (h1 : ∀ e' ∈ M, e'.1 ≠ e.1) (h2 : ∀ e' ∈ M, e'.2 ≠ e.2) :
    IsBipartiteMatching (Insert.insert e M) := by
  intro e₁ he₁ e₂ he₂
  rcases mem_insert.mp he₁ with rfl | he₁' <;> rcases mem_insert.mp he₂ with rfl | he₂'
  · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact ⟨fun h' ↦ absurd h'.symm (h1 e₂ he₂'), fun h' ↦ absurd h'.symm (h2 e₂ he₂')⟩
  · exact ⟨fun h' ↦ absurd h' (h1 e₁ he₁'), fun h' ↦ absurd h' (h2 e₁ he₁')⟩
  · exact h e₁ he₁' e₂ he₂'

theorem union_of_disjoint {n : ℕ} {M₁ M₂ : Finset (Fin n × Fin n)}
    (h1 : IsBipartiteMatching M₁) (h2 : IsBipartiteMatching M₂)
    (hL : ∀ a ∈ M₁, ∀ b ∈ M₂, a.1 ≠ b.1) (hR : ∀ a ∈ M₁, ∀ b ∈ M₂, a.2 ≠ b.2) :
    IsBipartiteMatching (M₁ ∪ M₂) := by
  intro e₁ he₁ e₂ he₂
  rcases mem_union.mp he₁ with he₁' | he₁' <;> rcases mem_union.mp he₂ with he₂' | he₂'
  · exact h1 e₁ he₁' e₂ he₂'
  · exact ⟨fun h ↦ absurd h (hL e₁ he₁' e₂ he₂'), fun h ↦ absurd h (hR e₁ he₁' e₂ he₂')⟩
  · exact ⟨fun h ↦ absurd h.symm (hL e₂ he₂' e₁ he₁'),
      fun h ↦ absurd h.symm (hR e₂ he₂' e₁ he₁')⟩
  · exact h2 e₁ he₁' e₂ he₂'

theorem eq_of_fst_eq {n : ℕ} {M : Finset (Fin n × Fin n)} (h : IsBipartiteMatching M)
    {e₁ e₂ : Fin n × Fin n} (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M) (hfst : e₁.1 = e₂.1) : e₁ = e₂ :=
  Prod.ext hfst ((h e₁ he₁ e₂ he₂).mp hfst)

theorem eq_of_snd_eq {n : ℕ} {M : Finset (Fin n × Fin n)} (h : IsBipartiteMatching M)
    {e₁ e₂ : Fin n × Fin n} (he₁ : e₁ ∈ M) (he₂ : e₂ ∈ M) (hsnd : e₁.2 = e₂.2) : e₁ = e₂ :=
  Prod.ext ((h e₁ he₁ e₂ he₂).mpr hsnd) hsnd

theorem card_image_fst {n : ℕ} {M : Finset (Fin n × Fin n)}
    (h : IsBipartiteMatching M) : (M.image Prod.fst).card = M.card :=
  Finset.card_image_of_injOn fun _ he₁ _ he₂ hfst ↦ h.eq_of_fst_eq he₁ he₂ hfst

theorem card_image_snd {n : ℕ} {M : Finset (Fin n × Fin n)}
    (h : IsBipartiteMatching M) : (M.image Prod.snd).card = M.card :=
  Finset.card_image_of_injOn fun _ he₁ _ he₂ hsnd ↦ h.eq_of_snd_eq he₁ he₂ hsnd

theorem card_le {n : ℕ} {M : Finset (Fin n × Fin n)}
    (h : IsBipartiteMatching M) : M.card ≤ n := by
  calc M.card = (M.image Prod.fst).card := h.card_image_fst.symm
    _ ≤ Fintype.card (Fin n) := card_le_univ _
    _ = n := Fintype.card_fin n

end IsBipartiteMatching

/-! ### Perfect Matchings -/

/-- A perfect matching on `Fin n × Fin n`: a bipartite matching of cardinality `n`. -/
@[expose]
def PerfectMatching (n : ℕ) : Type :=
  {M : Finset (Fin n × Fin n) // IsBipartiteMatching M ∧ M.card = n}

/-- Finite type instance on `PerfectMatching n`. -/
instance instFintypePerfectMatching (n : ℕ) : Fintype (PerfectMatching n) :=
  Subtype.fintype _

/-- Decidable equality on `PerfectMatching n`. -/
instance instDecidableEqPerfectMatching (n : ℕ) : DecidableEq (PerfectMatching n) :=
  Subtype.instDecidableEq

namespace PerfectMatching

@[ext]
theorem ext {n : ℕ} {M₁ M₂ : PerfectMatching n} (h : M₁.1 = M₂.1) : M₁ = M₂ :=
  Subtype.ext h

theorem isMatching {n : ℕ} (M : PerfectMatching n) : IsBipartiteMatching M.1 := M.2.1

@[simp]
theorem card_eq {n : ℕ} (M : PerfectMatching n) : M.1.card = n := M.2.2

theorem image_fst {n : ℕ} (M : PerfectMatching n) : M.1.image Prod.fst = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [M.isMatching.card_image_fst, M.card_eq, Fintype.card_fin]

theorem image_snd {n : ℕ} (M : PerfectMatching n) : M.1.image Prod.snd = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [M.isMatching.card_image_snd, M.card_eq, Fintype.card_fin]

theorem exists_unique_right {n : ℕ} (M : PerfectMatching n) (i : Fin n) :
    ∃! j : Fin n, (i, j) ∈ M.1 := by
  have hi : i ∈ M.1.image Prod.fst := by rw [M.image_fst]; exact mem_univ i
  rcases mem_image.mp hi with ⟨⟨i', j⟩, hij, rfl⟩
  exact ⟨j, hij, fun j' hj' ↦ (M.isMatching _ hj' _ hij).mp rfl⟩

theorem exists_unique_left {n : ℕ} (M : PerfectMatching n) (j : Fin n) :
    ∃! i : Fin n, (i, j) ∈ M.1 := by
  have hj : j ∈ M.1.image Prod.snd := by rw [M.image_snd]; exact mem_univ j
  rcases mem_image.mp hj with ⟨⟨i, j'⟩, hij, rfl⟩
  exact ⟨i, hij, fun i' hi' ↦ (M.isMatching _ hi' _ hij).mpr rfl⟩

/-- The unique right partner of `i` in a perfect matching `M`. -/
noncomputable def partnerLeft {n : ℕ} (M : PerfectMatching n) (i : Fin n) : Fin n :=
  (M.exists_unique_right i).choose

theorem partnerLeft_def {n : ℕ} (M : PerfectMatching n) (i : Fin n) :
    M.partnerLeft i = (M.exists_unique_right i).choose := by rfl

@[simp]
theorem partnerLeft_mem {n : ℕ} (M : PerfectMatching n) (i : Fin n) :
    (i, M.partnerLeft i) ∈ M.1 := (M.exists_unique_right i).choose_spec.1

theorem partnerLeft_eq_of_mem {n : ℕ} (M : PerfectMatching n) {i j : Fin n}
    (hij : (i, j) ∈ M.1) : M.partnerLeft i = j :=
  (M.isMatching _ (M.partnerLeft_mem i) _ hij).mp rfl

/-- The unique left partner of `j` in a perfect matching `M`. -/
noncomputable def partnerRight {n : ℕ} (M : PerfectMatching n) (j : Fin n) : Fin n :=
  (M.exists_unique_left j).choose

theorem partnerRight_def {n : ℕ} (M : PerfectMatching n) (j : Fin n) :
    M.partnerRight j = (M.exists_unique_left j).choose := by rfl

@[simp]
theorem partnerRight_mem {n : ℕ} (M : PerfectMatching n) (j : Fin n) :
    (M.partnerRight j, j) ∈ M.1 := (M.exists_unique_left j).choose_spec.1

theorem partnerRight_eq_of_mem {n : ℕ} (M : PerfectMatching n) {i j : Fin n}
    (hij : (i, j) ∈ M.1) : M.partnerRight j = i :=
  (M.isMatching _ (M.partnerRight_mem j) _ hij).mpr rfl

@[simp]
theorem partnerRight_partnerLeft {n : ℕ} (M : PerfectMatching n) (i : Fin n) :
    M.partnerRight (M.partnerLeft i) = i :=
  M.partnerRight_eq_of_mem (M.partnerLeft_mem i)

@[simp]
theorem partnerLeft_partnerRight {n : ℕ} (M : PerfectMatching n) (j : Fin n) :
    M.partnerLeft (M.partnerRight j) = j :=
  M.partnerLeft_eq_of_mem (M.partnerRight_mem j)

end PerfectMatching

/-- Construct a perfect matching from a permutation `σ : Equiv.Perm (Fin n)`. -/
def permToMatching {n : ℕ} (σ : Equiv.Perm (Fin n)) : PerfectMatching n :=
  ⟨Finset.univ.image (fun i ↦ (i, σ i)),
    by
      intro e₁ he₁ e₂ he₂
      rcases mem_image.mp he₁ with ⟨i₁, _, rfl⟩
      rcases mem_image.mp he₂ with ⟨i₂, _, rfl⟩
      exact ⟨fun h ↦ by subst h; rfl, fun h ↦ σ.injective h⟩,
    by
      rw [Finset.card_image_of_injective _ fun i₁ i₂ h ↦ (Prod.mk.inj h).1,
        Finset.card_univ, Fintype.card_fin]⟩

@[simp]
theorem permToMatching_edges {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permToMatching σ).1 = Finset.univ.image (fun i ↦ (i, σ i)) := by rfl

/-- Canonical equivalence between perfect matchings on `Fin n × Fin n` and permutations
`Equiv.Perm (Fin n)`, associating `σ` to `{(i, σ i) | i : Fin n}`. -/
noncomputable def perfectMatchingEquivPerm (n : ℕ) :
    PerfectMatching n ≃ Equiv.Perm (Fin n) where
  toFun M :=
    { toFun := M.partnerLeft, invFun := M.partnerRight
      left_inv := M.partnerRight_partnerLeft
      right_inv := M.partnerLeft_partnerRight }
  invFun := permToMatching
  left_inv M := by
    apply PerfectMatching.ext; apply Finset.eq_of_subset_of_card_le
    · intro e he; rcases mem_image.mp he with ⟨i, _, rfl⟩; exact M.partnerLeft_mem i
    · rw [permToMatching_edges,
        Finset.card_image_of_injective _ fun i₁ i₂ h ↦ (Prod.mk.inj h).1,
        Finset.card_univ, Fintype.card_fin, M.card_eq]
  right_inv σ :=
    Equiv.ext fun i ↦
      (permToMatching σ).partnerLeft_eq_of_mem (mem_image.mpr ⟨i, mem_univ i, rfl⟩)

theorem perfectMatchingEquivPerm_apply_eq {n : ℕ} (M : PerfectMatching n) (i : Fin n) :
    perfectMatchingEquivPerm n M i = M.partnerLeft i := by rfl

theorem perfectMatchingEquivPerm_apply_mem {n : ℕ} (M : PerfectMatching n) (i : Fin n) :
    (i, perfectMatchingEquivPerm n M i) ∈ M.1 := M.partnerLeft_mem i

theorem perfectMatchingEquivPerm_symm_apply_mem {n : ℕ} (M : PerfectMatching n) (j : Fin n) :
    ((perfectMatchingEquivPerm n M).symm j, j) ∈ M.1 := M.partnerRight_mem j

theorem mem_iff_perfectMatchingEquivPerm_eq {n : ℕ} (M : PerfectMatching n) (i j : Fin n) :
    (i, j) ∈ M.1 ↔ perfectMatchingEquivPerm n M i = j :=
  ⟨fun h ↦ M.partnerLeft_eq_of_mem h, fun h ↦ h ▸ M.partnerLeft_mem i⟩

@[simp]
theorem perfectMatchingEquivPerm_symm_edges {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((perfectMatchingEquivPerm n).symm σ).1 = Finset.univ.image (fun i ↦ (i, σ i)) := by rfl

/-- The number of perfect matchings on `Fin n × Fin n` is `n!`. -/
@[simp]
theorem card_perfectMatching (n : ℕ) : Fintype.card (PerfectMatching n) = n.factorial := by
  rw [Fintype.card_congr (perfectMatchingEquivPerm n), Fintype.card_perm, Fintype.card_fin]

/-! ### Near-Perfect Matchings and Hole Operations -/

/-- A near-perfect matching with holes `(u, z)`: a bipartite matching on `Fin n × Fin n` of
cardinality `n - 1` leaving `u` unmatched on the left and `z` unmatched on the right. -/
@[expose]
def NearPerfectMatching (n : ℕ) (u z : Fin n) : Type :=
  {M : Finset (Fin n × Fin n) //
    IsBipartiteMatching M ∧ M.card = n - 1 ∧ ∀ e ∈ M, e.1 ≠ u ∧ e.2 ≠ z}

/-- Finite type instance on `NearPerfectMatching n u z`. -/
instance instFintypeNearPerfectMatching (n : ℕ) (u z : Fin n) :
    Fintype (NearPerfectMatching n u z) := Subtype.fintype _

/-- Decidable equality on `NearPerfectMatching n u z`. -/
instance instDecidableEqNearPerfectMatching (n : ℕ) (u z : Fin n) :
    DecidableEq (NearPerfectMatching n u z) := Subtype.instDecidableEq

namespace NearPerfectMatching

@[ext]
theorem ext {n : ℕ} {u z : Fin n} {M₁ M₂ : NearPerfectMatching n u z} (h : M₁.1 = M₂.1) :
    M₁ = M₂ :=
  Subtype.ext h

theorem isMatching {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z) :
    IsBipartiteMatching M.1 := M.2.1

@[simp]
theorem card_eq {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z) :
    M.1.card = n - 1 := M.2.2.1

theorem avoids_holes {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z)
    {e : Fin n × Fin n} (he : e ∈ M.1) : e.1 ≠ u ∧ e.2 ≠ z := M.2.2.2 e he

@[simp]
theorem notMem_hole {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z) :
    (u, z) ∉ M.1 :=
  fun h ↦ (M.avoids_holes h).1 rfl

theorem image_fst {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z) :
    M.1.image Prod.fst = Finset.univ.erase u := by
  apply Finset.eq_of_subset_of_card_le
  · intro v hv; rcases mem_image.mp hv with ⟨e, he, rfl⟩
    exact mem_erase.mpr ⟨(M.avoids_holes he).1, mem_univ _⟩
  · rw [card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin,
      M.isMatching.card_image_fst, M.card_eq]

theorem image_snd {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z) :
    M.1.image Prod.snd = Finset.univ.erase z := by
  apply Finset.eq_of_subset_of_card_le
  · intro w hw; rcases mem_image.mp hw with ⟨e, he, rfl⟩
    exact mem_erase.mpr ⟨(M.avoids_holes he).2, mem_univ _⟩
  · rw [card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin,
      M.isMatching.card_image_snd, M.card_eq]

theorem exists_unique_right {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z)
    {v : Fin n} (hv : v ≠ u) : ∃! w : Fin n, (v, w) ∈ M.1 := by
  have hmem : v ∈ M.1.image Prod.fst := by
    rw [M.image_fst]; exact mem_erase.mpr ⟨hv, mem_univ v⟩
  rcases mem_image.mp hmem with ⟨⟨v', w⟩, hvw, rfl⟩
  exact ⟨w, hvw, fun w' hw' ↦ (M.isMatching _ hw' _ hvw).mp rfl⟩

theorem exists_unique_left {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z)
    {w : Fin n} (hw : w ≠ z) : ∃! v : Fin n, (v, w) ∈ M.1 := by
  have hmem : w ∈ M.1.image Prod.snd := by
    rw [M.image_snd]; exact mem_erase.mpr ⟨hw, mem_univ w⟩
  rcases mem_image.mp hmem with ⟨⟨v, w'⟩, hvw, rfl⟩
  exact ⟨v, hvw, fun v' hv' ↦ (M.isMatching _ hv' _ hvw).mpr rfl⟩

/-- The unique right partner of `v ≠ u` in a near-perfect matching `M ∈ 𝒩(u, z)`. -/
noncomputable def partnerLeft {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z)
    {v : Fin n} (hv : v ≠ u) : Fin n := (M.exists_unique_right hv).choose

theorem partnerLeft_def {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z)
    {v : Fin n} (hv : v ≠ u) : M.partnerLeft hv = (M.exists_unique_right hv).choose := by rfl

@[simp]
theorem partnerLeft_mem {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z)
    {v : Fin n} (hv : v ≠ u) : (v, M.partnerLeft hv) ∈ M.1 :=
  (M.exists_unique_right hv).choose_spec.1

theorem partnerLeft_ne {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z)
    {v : Fin n} (hv : v ≠ u) : M.partnerLeft hv ≠ z :=
  (M.avoids_holes (M.partnerLeft_mem hv)).2

theorem partnerLeft_eq_of_mem {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z)
    {v w : Fin n} (hvw : (v, w) ∈ M.1) : M.partnerLeft (M.avoids_holes hvw).1 = w :=
  (M.isMatching (v, M.partnerLeft (M.avoids_holes hvw).1)
    (M.partnerLeft_mem _) (v, w) hvw).mp rfl

/-- The unique left partner of `w ≠ z` in a near-perfect matching `M ∈ 𝒩(u, z)`. -/
noncomputable def partnerRight {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z)
    {w : Fin n} (hw : w ≠ z) : Fin n := (M.exists_unique_left hw).choose

theorem partnerRight_def {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z)
    {w : Fin n} (hw : w ≠ z) : M.partnerRight hw = (M.exists_unique_left hw).choose := by rfl

@[simp]
theorem partnerRight_mem {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z)
    {w : Fin n} (hw : w ≠ z) : (M.partnerRight hw, w) ∈ M.1 :=
  (M.exists_unique_left hw).choose_spec.1

theorem partnerRight_ne {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z)
    {w : Fin n} (hw : w ≠ z) : M.partnerRight hw ≠ u :=
  (M.avoids_holes (M.partnerRight_mem hw)).1

theorem partnerRight_eq_of_mem {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z)
    {v w : Fin n} (hvw : (v, w) ∈ M.1) : M.partnerRight (M.avoids_holes hvw).2 = v :=
  (M.isMatching (M.partnerRight (M.avoids_holes hvw).2, w)
    (M.partnerRight_mem _) (v, w) hvw).mpr rfl

@[simp]
theorem partnerRight_partnerLeft {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z)
    {v : Fin n} (hv : v ≠ u) : M.partnerRight (M.partnerLeft_ne hv) = v :=
  M.partnerRight_eq_of_mem (M.partnerLeft_mem hv)

@[simp]
theorem partnerLeft_partnerRight {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z)
    {w : Fin n} (hw : w ≠ z) : M.partnerLeft (M.partnerRight_ne hw) = w :=
  M.partnerLeft_eq_of_mem (M.partnerRight_mem hw)

private theorem card_subtype_ne_fin {n : ℕ} (u : Fin n) :
    Fintype.card {x : Fin n // x ≠ u} = n - 1 := by
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ, Fintype.card_fin]

/-- Construct a near-perfect matching in `𝒩(u, z)` from a bijection
`{x : Fin n // x ≠ u} ≃ {y : Fin n // y ≠ z}`. -/
def subtypeEquivToNearPerfect {n : ℕ} (u z : Fin n)
    (e : {x : Fin n // x ≠ u} ≃ {y : Fin n // y ≠ z}) : NearPerfectMatching n u z :=
  ⟨Finset.univ.image (fun x : {x : Fin n // x ≠ u} ↦ (x.1, (e x).1)),
    by
      intro e₁ he₁ e₂ he₂
      rcases mem_image.mp he₁ with ⟨x₁, _, rfl⟩
      rcases mem_image.mp he₂ with ⟨x₂, _, rfl⟩
      exact ⟨fun h ↦ by have hx : x₁ = x₂ := Subtype.ext h; subst hx; rfl,
        fun h ↦ congrArg Subtype.val (e.injective (Subtype.ext h))⟩,
    by
      rw [Finset.card_image_of_injective _ fun x₁ x₂ h ↦ Subtype.ext (Prod.mk.inj h).1,
        Finset.card_univ, card_subtype_ne_fin],
    by
      intro edge hedge; rcases mem_image.mp hedge with ⟨x, _, rfl⟩; exact ⟨x.2, (e x).2⟩⟩

@[simp]
theorem subtypeEquivToNearPerfect_edges {n : ℕ} (u z : Fin n)
    (e : {x : Fin n // x ≠ u} ≃ {y : Fin n // y ≠ z}) :
    (subtypeEquivToNearPerfect u z e).1 =
      Finset.univ.image (fun x : {x : Fin n // x ≠ u} ↦ (x.1, (e x).1)) := by rfl

/-- Canonical equivalence between `NearPerfectMatching n u z` and bijections
`{x : Fin n // x ≠ u} ≃ {y : Fin n // y ≠ z}`. -/
noncomputable def equivSubtypes {n : ℕ} (u z : Fin n) :
    NearPerfectMatching n u z ≃ ({x : Fin n // x ≠ u} ≃ {y : Fin n // y ≠ z}) where
  toFun M :=
    { toFun := fun x ↦ ⟨M.partnerLeft x.2, M.partnerLeft_ne x.2⟩
      invFun := fun y ↦ ⟨M.partnerRight y.2, M.partnerRight_ne y.2⟩
      left_inv := fun x ↦ Subtype.ext (M.partnerRight_partnerLeft x.2)
      right_inv := fun y ↦ Subtype.ext (M.partnerLeft_partnerRight y.2) }
  invFun := subtypeEquivToNearPerfect u z
  left_inv M := by
    apply NearPerfectMatching.ext; apply Finset.eq_of_subset_of_card_le
    · intro edge hedge; rcases mem_image.mp hedge with ⟨x, _, rfl⟩; exact M.partnerLeft_mem x.2
    · rw [subtypeEquivToNearPerfect_edges,
        Finset.card_image_of_injective _ fun x₁ x₂ h ↦ Subtype.ext (Prod.mk.inj h).1,
        Finset.card_univ, card_subtype_ne_fin, M.card_eq]
  right_inv e :=
    Equiv.ext fun x ↦
      Subtype.ext ((subtypeEquivToNearPerfect u z e).partnerLeft_eq_of_mem
        (mem_image.mpr ⟨x, mem_univ x, rfl⟩))

@[simp]
theorem equivSubtypes_symm_edges {n : ℕ} (u z : Fin n)
    (e : {x : Fin n // x ≠ u} ≃ {y : Fin n // y ≠ z}) :
    ((equivSubtypes u z).symm e).1 =
      Finset.univ.image (fun x : {x : Fin n // x ≠ u} ↦ (x.1, (e x).1)) := by rfl

/-- Filling the hole pair `(u, z)` of a near-perfect matching produces a perfect matching. -/
def insertHole {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z) : PerfectMatching n :=
  ⟨insert (u, z) M.1,
    M.isMatching.insert (e := (u, z))
      (fun e he ↦ (M.avoids_holes he).1) (fun e he ↦ (M.avoids_holes he).2),
    by
      rw [card_insert_of_notMem M.notMem_hole, M.card_eq]
      have hn : 1 ≤ n := Nat.succ_le_of_lt u.pos; omega⟩

@[simp]
theorem insertHole_edges {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z) :
    M.insertHole.1 = insert (u, z) M.1 := by rfl

theorem insertHole_mem {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z) :
    (u, z) ∈ M.insertHole.1 := by
  rw [insertHole_edges]
  exact mem_insert_self _ _

theorem insertHole_injective {n : ℕ} (u z : Fin n) :
    Function.Injective (@insertHole n u z) := by
  intro M₁ M₂ h
  apply NearPerfectMatching.ext
  have heq : insert (u, z) M₁.1 = insert (u, z) M₂.1 := by
    simpa [insertHole_edges] using congrArg Subtype.val h
  have herase := congrArg (fun s ↦ s.erase (u, z)) heq
  simpa [erase_insert M₁.notMem_hole, erase_insert M₂.notMem_hole] using herase

end NearPerfectMatching

/-- The number of near-perfect matchings on `Fin n × Fin n` with holes `(u, z)` is `(n - 1)!`. -/
@[simp]
theorem card_nearPerfectMatching {n : ℕ} (u z : Fin n) :
    Fintype.card (NearPerfectMatching n u z) = (n - 1).factorial := by
  have heq : Fintype.card {x : Fin n // x ≠ u} = Fintype.card {y : Fin n // y ≠ z} := by
    rw [NearPerfectMatching.card_subtype_ne_fin, NearPerfectMatching.card_subtype_ne_fin]
  rw [Fintype.card_congr (NearPerfectMatching.equivSubtypes u z),
    Fintype.card_equiv (Fintype.equivOfCardEq heq), NearPerfectMatching.card_subtype_ne_fin]

namespace PerfectMatching

/-- Deleting an edge `(u, z) ∈ M.1` from a perfect matching `M` yields a near-perfect matching
with holes `(u, z)`. -/
def eraseEdge {n : ℕ} (M : PerfectMatching n) {u z : Fin n}
    (hmem : (u, z) ∈ M.1) : NearPerfectMatching n u z :=
  ⟨M.1.erase (u, z),
    M.isMatching.erase (u, z),
    by rw [card_erase_of_mem hmem, M.card_eq],
    fun e he ↦
      ⟨fun h1 ↦ (mem_erase.mp he).1 (M.isMatching.eq_of_fst_eq (mem_erase.mp he).2 hmem h1),
       fun h2 ↦ (mem_erase.mp he).1 (M.isMatching.eq_of_snd_eq (mem_erase.mp he).2 hmem h2)⟩⟩

@[simp]
theorem eraseEdge_edges {n : ℕ} (M : PerfectMatching n) {u z : Fin n}
    (hmem : (u, z) ∈ M.1) : (M.eraseEdge hmem).1 = M.1.erase (u, z) := by rfl

@[simp]
theorem insertHole_eraseEdge {n : ℕ} (M : PerfectMatching n) {u z : Fin n}
    (hmem : (u, z) ∈ M.1) : (M.eraseEdge hmem).insertHole = M := by
  apply PerfectMatching.ext
  rw [NearPerfectMatching.insertHole_edges, eraseEdge_edges, insert_erase hmem]

end PerfectMatching

namespace NearPerfectMatching

@[simp]
theorem eraseEdge_insertHole {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z)
    (h : (u, z) ∈ M.insertHole.1) : M.insertHole.eraseEdge h = M := by
  apply NearPerfectMatching.ext
  rw [PerfectMatching.eraseEdge_edges, insertHole_edges, erase_insert M.notMem_hole]

end NearPerfectMatching

private theorem sigma_nearPerfect_ext_left {n : ℕ} {z : Fin n}
    {p₁ p₂ : Σ u : Fin n, NearPerfectMatching n u z}
    (hu : p₁.1 = p₂.1) (hM : p₁.2.1 = p₂.2.1) : p₁ = p₂ := by
  rcases p₁ with ⟨u₁, M₁⟩; rcases p₂ with ⟨u₂, M₂⟩
  dsimp only at hu hM; subst hu; exact congrArg (Sigma.mk u₁) (Subtype.ext hM)

private theorem sigma_nearPerfect_ext_right {n : ℕ} {u : Fin n}
    {p₁ p₂ : Σ z : Fin n, NearPerfectMatching n u z}
    (hz : p₁.1 = p₂.1) (hM : p₁.2.1 = p₂.2.1) : p₁ = p₂ := by
  rcases p₁ with ⟨z₁, M₁⟩; rcases p₂ with ⟨z₂, M₂⟩
  dsimp only at hz hM; subst hz; exact congrArg (Sigma.mk z₁) (Subtype.ext hM)

/-- Decomposition of perfect matchings by the left partner of a fixed right vertex `z`. -/
noncomputable def perfectMatchingEquivSigmaLeft (n : ℕ) (z : Fin n) :
    PerfectMatching n ≃ Σ u : Fin n, NearPerfectMatching n u z where
  toFun M := ⟨M.partnerRight z, M.eraseEdge (M.partnerRight_mem z)⟩
  invFun p := p.2.insertHole
  left_inv M := M.insertHole_eraseEdge (M.partnerRight_mem z)
  right_inv p := by
    rcases p with ⟨u, N⟩
    have hu : N.insertHole.partnerRight z = u :=
      N.insertHole.partnerRight_eq_of_mem N.insertHole_mem
    refine sigma_nearPerfect_ext_left hu ?_
    dsimp only
    rw [PerfectMatching.eraseEdge_edges, hu, NearPerfectMatching.insertHole_edges,
      erase_insert N.notMem_hole]

@[simp]
theorem perfectMatchingEquivSigmaLeft_symm_apply {n : ℕ} (z : Fin n)
    (p : Σ u : Fin n, NearPerfectMatching n u z) :
    (perfectMatchingEquivSigmaLeft n z).symm p = p.2.insertHole := by rfl

/-- Decomposition of perfect matchings by the right partner of a fixed left vertex `u`. -/
noncomputable def perfectMatchingEquivSigmaRight (n : ℕ) (u : Fin n) :
    PerfectMatching n ≃ Σ z : Fin n, NearPerfectMatching n u z where
  toFun M := ⟨M.partnerLeft u, M.eraseEdge (M.partnerLeft_mem u)⟩
  invFun p := p.2.insertHole
  left_inv M := M.insertHole_eraseEdge (M.partnerLeft_mem u)
  right_inv p := by
    rcases p with ⟨z, N⟩
    have hz : N.insertHole.partnerLeft u = z :=
      N.insertHole.partnerLeft_eq_of_mem N.insertHole_mem
    refine sigma_nearPerfect_ext_right hz ?_
    dsimp only
    rw [PerfectMatching.eraseEdge_edges, hz, NearPerfectMatching.insertHole_edges,
      erase_insert N.notMem_hole]

@[simp]
theorem perfectMatchingEquivSigmaRight_symm_apply {n : ℕ} (u : Fin n)
    (p : Σ z : Fin n, NearPerfectMatching n u z) :
    (perfectMatchingEquivSigmaRight n u).symm p = p.2.insertHole := by rfl

/-! ### Unified Matching Space $\Omega$ -/

/-- Unified space $\Omega = \mathcal{P} \sqcup \bigsqcup_{(u,z)} \mathcal{N}(u,z)$ of
perfect and near-perfect matchings on `Fin n × Fin n`. -/
abbrev MatchingSpace (n : ℕ) : Type :=
  PerfectMatching n ⊕ Σ p : Fin n × Fin n, NearPerfectMatching n p.1 p.2

namespace MatchingSpace

/-- Embed a perfect matching into `MatchingSpace n`. -/
def perfect {n : ℕ} (M : PerfectMatching n) : MatchingSpace n := Sum.inl M

theorem perfect_def {n : ℕ} (M : PerfectMatching n) : perfect M = Sum.inl M := by rfl

/-- Embed a near-perfect matching with holes `(u, z)` into `MatchingSpace n`. -/
def nearPerfect {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z) : MatchingSpace n :=
  Sum.inr ⟨(u, z), M⟩

theorem nearPerfect_def {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z) :
    nearPerfect M = Sum.inr ⟨(u, z), M⟩ := by rfl

@[simp]
theorem perfect_inj {n : ℕ} {M₁ M₂ : PerfectMatching n} :
    perfect M₁ = perfect M₂ ↔ M₁ = M₂ :=
  Sum.inl_injective.eq_iff

theorem perfect_injective {n : ℕ} : Function.Injective (@perfect n) :=
  Sum.inl_injective

theorem nearPerfect_eq_holes {n : ℕ} {u₁ z₁ u₂ z₂ : Fin n}
    {M₁ : NearPerfectMatching n u₁ z₁} {M₂ : NearPerfectMatching n u₂ z₂}
    (h : nearPerfect M₁ = nearPerfect M₂) : u₁ = u₂ ∧ z₁ = z₂ :=
  Prod.mk.inj (congrArg Sigma.fst (Sum.inr.inj h))

@[simp]
theorem nearPerfect_inj {n : ℕ} {u z : Fin n}
    {M₁ M₂ : NearPerfectMatching n u z} :
    nearPerfect M₁ = nearPerfect M₂ ↔ M₁ = M₂ := by
  simp [nearPerfect]

theorem nearPerfect_injective {n : ℕ} (u z : Fin n) :
    Function.Injective (@nearPerfect n u z) :=
  fun _ _ h ↦ nearPerfect_inj.mp h

@[simp]
theorem perfect_ne_nearPerfect {n : ℕ} (M₁ : PerfectMatching n) {u z : Fin n}
    (M₂ : NearPerfectMatching n u z) : perfect M₁ ≠ nearPerfect M₂ := by
  intro h; cases h

@[simp]
theorem nearPerfect_ne_perfect {n : ℕ} {u z : Fin n}
    (M₁ : NearPerfectMatching n u z) (M₂ : PerfectMatching n) :
    nearPerfect M₁ ≠ perfect M₂ := by
  intro h; cases h

/-- Underlying edge set of an element of `MatchingSpace n`. -/
def edges {n : ℕ} : MatchingSpace n → Finset (Fin n × Fin n)
  | Sum.inl M => M.1
  | Sum.inr ⟨_, M⟩ => M.1

theorem edges_def {n : ℕ} (s : MatchingSpace n) :
    s.edges = match s with | Sum.inl M => M.1 | Sum.inr ⟨_, M⟩ => M.1 := by rfl

@[simp]
theorem edges_perfect {n : ℕ} (M : PerfectMatching n) : (perfect M).edges = M.1 := by rfl

@[simp]
theorem edges_nearPerfect {n : ℕ} {u z : Fin n} (M : NearPerfectMatching n u z) :
    (nearPerfect M).edges = M.1 := by rfl

theorem edges_injective {n : ℕ} : Function.Injective (@edges n) := by
  intro s₁ s₂ h
  rcases s₁ with M₁ | ⟨⟨u₁, z₁⟩, M₁⟩ <;> rcases s₂ with M₂ | ⟨⟨u₂, z₂⟩, M₂⟩
  · exact congrArg Sum.inl (Subtype.ext h)
  · exfalso; have hc : M₁.1.card = M₂.1.card := congrArg Finset.card h
    rw [M₁.card_eq, M₂.card_eq] at hc; have hn : 1 ≤ n := Nat.succ_le_of_lt u₂.pos; omega
  · exfalso; have hc : M₁.1.card = M₂.1.card := congrArg Finset.card h
    rw [M₁.card_eq, M₂.card_eq] at hc; have hn : 1 ≤ n := Nat.succ_le_of_lt u₁.pos; omega
  · change M₁.1 = M₂.1 at h
    have hfst : Finset.univ.erase u₁ = Finset.univ.erase u₂ := by
      rw [← M₁.image_fst, ← M₂.image_fst, h]
    have hu : u₁ = u₂ := by
      by_contra hne; have : u₁ ∈ Finset.univ.erase u₂ := mem_erase.mpr ⟨hne, mem_univ u₁⟩
      rw [← hfst] at this; exact (mem_erase.mp this).1 rfl
    have hsnd : Finset.univ.erase z₁ = Finset.univ.erase z₂ := by
      rw [← M₁.image_snd, ← M₂.image_snd, h]
    have hz : z₁ = z₂ := by
      by_contra hne; have : z₁ ∈ Finset.univ.erase z₂ := mem_erase.mpr ⟨hne, mem_univ z₁⟩
      rw [← hsnd] at this; exact (mem_erase.mp this).1 rfl
    subst hu; subst hz; have hM : M₁ = M₂ := Subtype.ext h; subst hM; rfl

theorem cases {n : ℕ} (s : MatchingSpace n) :
    (∃ M : PerfectMatching n, s = perfect M) ∨
      ∃ (u z : Fin n) (M : NearPerfectMatching n u z), s = nearPerfect M := by
  rcases s with M | ⟨⟨u, z⟩, M⟩
  · exact Or.inl ⟨M, rfl⟩
  · exact Or.inr ⟨u, z, M, rfl⟩

/-- Decomposition of a finite sum over `MatchingSpace n` into the perfect-matching block and
each near-perfect hole block `(u, z)`. -/
theorem sum_univ {n : ℕ} {β : Type*} [AddCommMonoid β] (f : MatchingSpace n → β) :
    (∑ s : MatchingSpace n, f s) =
      (∑ M : PerfectMatching n, f (perfect M)) +
        ∑ u : Fin n, ∑ z : Fin n, ∑ M : NearPerfectMatching n u z, f (nearPerfect M) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  rfl

end MatchingSpace

/-! ### Activity Weights, Partition Functions, and Permanent Expansions -/

/-- Multiplicative activity weight $\lambda(M) = \prod_{e \in M} \lambda(e)$ of an edge set. -/
noncomputable def matchingWeight {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ)
    (M : Finset (Fin n × Fin n)) : ℝ := ∏ e ∈ M, lam e.1 e.2

theorem matchingWeight_def {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ)
    (M : Finset (Fin n × Fin n)) : matchingWeight lam M = ∏ e ∈ M, lam e.1 e.2 := by rfl

@[simp]
theorem matchingWeight_empty {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ) :
    matchingWeight lam ∅ = 1 := by exact prod_empty

@[simp]
theorem matchingWeight_singleton {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ)
    (e : Fin n × Fin n) : matchingWeight lam {e} = lam e.1 e.2 := by
  exact prod_singleton _ _

theorem matchingWeight_insert {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ)
    {e : Fin n × Fin n} {M : Finset (Fin n × Fin n)} (he : e ∉ M) :
    matchingWeight lam (insert e M) = lam e.1 e.2 * matchingWeight lam M := by
  exact prod_insert he

theorem matchingWeight_erase {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ)
    {e : Fin n × Fin n} {M : Finset (Fin n × Fin n)} (he : e ∈ M) :
    lam e.1 e.2 * matchingWeight lam (M.erase e) = matchingWeight lam M := by
  exact mul_prod_erase M (fun x ↦ lam x.1 x.2) he

theorem NearPerfectMatching.matchingWeight_insertHole {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ)
    {u z : Fin n} (M : NearPerfectMatching n u z) :
    matchingWeight lam M.insertHole.1 = lam u z * matchingWeight lam M.1 := by
  rw [M.insertHole_edges]
  exact matchingWeight_insert lam M.notMem_hole

theorem PerfectMatching.matchingWeight_eraseEdge {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ)
    (M : PerfectMatching n) {u z : Fin n} (hmem : (u, z) ∈ M.1) :
    lam u z * matchingWeight lam (M.eraseEdge hmem).1 = matchingWeight lam M.1 := by
  rw [M.eraseEdge_edges]
  exact matchingWeight_erase lam hmem

theorem matchingWeight_union_disjoint {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ)
    {M₁ M₂ : Finset (Fin n × Fin n)} (hdisj : Disjoint M₁ M₂) :
    matchingWeight lam (M₁ ∪ M₂) = matchingWeight lam M₁ * matchingWeight lam M₂ := by
  exact prod_union hdisj

theorem matchingWeight_sdiff {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ)
    {M₁ M₂ : Finset (Fin n × Fin n)} (hsub : M₁ ⊆ M₂) :
    matchingWeight lam (M₂ \ M₁) * matchingWeight lam M₁ = matchingWeight lam M₂ := by
  exact prod_sdiff hsub

theorem matchingWeight_pos {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) (M : Finset (Fin n × Fin n)) :
    0 < matchingWeight lam M := by
  exact Finset.prod_pos fun e _ ↦ hlam e.1 e.2

theorem matchingWeight_nonneg {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 ≤ lam i j) (M : Finset (Fin n × Fin n)) :
    0 ≤ matchingWeight lam M := by
  exact Finset.prod_nonneg fun e _ ↦ hlam e.1 e.2

theorem matchingWeight_mul_eq_of_val_add {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ)
    {M₁ M₂ N₁ N₂ : Finset (Fin n × Fin n)} (h : M₁.val + M₂.val = N₁.val + N₂.val) :
    matchingWeight lam M₁ * matchingWeight lam M₂ =
      matchingWeight lam N₁ * matchingWeight lam N₂ := by
  have hp := congrArg (fun s : Multiset (Fin n × Fin n) ↦ (s.map fun e ↦ lam e.1 e.2).prod) h
  simpa [matchingWeight, Multiset.map_add, Multiset.prod_add] using hp

/-- Perfect-matching partition function $Z_\emptyset = \sum_{M \in \mathcal{P}} \lambda(M)$. -/
noncomputable def perfectPartFn {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ M : PerfectMatching n, matchingWeight lam M.1

theorem perfectPartFn_def {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ) :
    perfectPartFn lam = ∑ M : PerfectMatching n, matchingWeight lam M.1 := by rfl

/-- Near-perfect-matching partition function
$Z_{uz} = \sum_{M \in \mathcal{N}(u,z)} \lambda(M)$. -/
noncomputable def nearPerfectPartFn {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ)
    (u z : Fin n) : ℝ :=
  ∑ M : NearPerfectMatching n u z, matchingWeight lam M.1

theorem nearPerfectPartFn_def {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ) (u z : Fin n) :
    nearPerfectPartFn lam u z = ∑ M : NearPerfectMatching n u z, matchingWeight lam M.1 := by
  rfl

/-- Ideal hole weight $w^*(u, z) = Z_\emptyset / Z_{uz}$. -/
noncomputable def idealHoleWeight {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ)
    (u z : Fin n) : ℝ :=
  perfectPartFn lam / nearPerfectPartFn lam u z

theorem idealHoleWeight_def {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ) (u z : Fin n) :
    idealHoleWeight lam u z = perfectPartFn lam / nearPerfectPartFn lam u z := by rfl

/-- The perfect-matching partition function equals the permanent of the activity matrix. -/
theorem perfectPartFn_eq_permanent {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ) :
    perfectPartFn lam = lam.permanent := by
  rw [perfectPartFn_def, ← Equiv.sum_comp (perfectMatchingEquivPerm n).symm]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      matchingWeight lam ((perfectMatchingEquivPerm n).symm σ).1 =
        ∏ i : Fin n, lam i (σ i) := by
    intro σ
    rw [matchingWeight_def, perfectMatchingEquivPerm_symm_edges,
      Finset.prod_image fun i₁ _ i₂ _ h ↦ (Prod.mk.inj h).1]
  simp_rw [hterm]
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  rfl

theorem perfectPartFn_pos {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) : 0 < perfectPartFn lam := by
  have hne : Nonempty (PerfectMatching n) := ⟨(perfectMatchingEquivPerm n).symm 1⟩
  exact Finset.sum_pos (fun M _ ↦ matchingWeight_pos hlam M.1) Finset.univ_nonempty

theorem nearPerfectPartFn_pos {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) (u z : Fin n) : 0 < nearPerfectPartFn lam u z := by
  have heq : Fintype.card {x : Fin n // x ≠ u} = Fintype.card {y : Fin n // y ≠ z} := by
    rw [NearPerfectMatching.card_subtype_ne_fin, NearPerfectMatching.card_subtype_ne_fin]
  have hne : Nonempty (NearPerfectMatching n u z) :=
    ⟨(NearPerfectMatching.equivSubtypes u z).symm (Fintype.equivOfCardEq heq)⟩
  exact Finset.sum_pos (fun M _ ↦ matchingWeight_pos hlam M.1) Finset.univ_nonempty

theorem idealHoleWeight_pos {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) (u z : Fin n) : 0 < idealHoleWeight lam u z :=
  div_pos (perfectPartFn_pos hlam) (nearPerfectPartFn_pos hlam u z)

theorem idealHoleWeight_mul_nearPerfectPartFn {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 < lam i j) (u z : Fin n) :
    idealHoleWeight lam u z * nearPerfectPartFn lam u z = perfectPartFn lam :=
  div_mul_cancel₀ _ (nearPerfectPartFn_pos hlam u z).ne'

theorem perfectPartFn_nonneg {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 ≤ lam i j) : 0 ≤ perfectPartFn lam :=
  Finset.sum_nonneg fun M _ ↦ matchingWeight_nonneg hlam M.1

theorem nearPerfectPartFn_nonneg {n : ℕ} {lam : Matrix (Fin n) (Fin n) ℝ}
    (hlam : ∀ i j, 0 ≤ lam i j) (u z : Fin n) : 0 ≤ nearPerfectPartFn lam u z :=
  Finset.sum_nonneg fun M _ ↦ matchingWeight_nonneg hlam M.1

/-- Column permanent expansion: partitioning perfect matchings by the left partner of `z`
yields $\sum_u \lambda(u, z) Z_{uz} = Z_\emptyset$. -/
theorem sum_lam_mul_nearPerfectPartFn_left {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin n) :
    ∑ u : Fin n, lam u z * nearPerfectPartFn lam u z = perfectPartFn lam := by
  rw [perfectPartFn_def, ← Equiv.sum_comp (perfectMatchingEquivSigmaLeft n z).symm,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [nearPerfectPartFn_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun N _ ↦ (N.matchingWeight_insertHole lam).symm

/-- Row permanent expansion: partitioning perfect matchings by the right partner of `u`
yields $\sum_z \lambda(u, z) Z_{uz} = Z_\emptyset$. -/
theorem sum_lam_mul_nearPerfectPartFn_right {n : ℕ} (lam : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n) :
    ∑ z : Fin n, lam u z * nearPerfectPartFn lam u z = perfectPartFn lam := by
  rw [perfectPartFn_def, ← Equiv.sum_comp (perfectMatchingEquivSigmaRight n u).symm,
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [nearPerfectPartFn_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun N _ ↦ (N.matchingWeight_insertHole lam).symm

/-- Hole-insertion upper bound: for nonnegative activities, inserting the hole edge `(u, z)`
injectively into perfect matchings gives $\lambda(u, z) Z_{uz} \le Z_\emptyset$. -/
theorem lam_mul_nearPerfectPartFn_le_perfectPartFn {n : ℕ}
    {lam : Matrix (Fin n) (Fin n) ℝ} (hlam : ∀ i j, 0 ≤ lam i j) (u z : Fin n) :
    lam u z * nearPerfectPartFn lam u z ≤ perfectPartFn lam := by
  rw [← sum_lam_mul_nearPerfectPartFn_left lam z]
  exact Finset.single_le_sum
    (fun u' _ ↦ mul_nonneg (hlam u' z) (nearPerfectPartFn_nonneg hlam u' z)) (mem_univ u)

end Papers.arxiv_2608_26599
