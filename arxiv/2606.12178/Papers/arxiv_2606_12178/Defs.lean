module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Lobatskii, Yakov Shubin, "On the
   maximum number of vectors in $\{0,\pm1\}^n$ with forbidden inner products", arXiv:2606.12178,
   https://arxiv.org/abs/2606.12178. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12178.TernaryVectors

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Suitable Families, Equivalence Classes, Snakes, 5-Clusters, and Serpentaria

Formalizes suitable families $\mathcal{M} \subset \{0, \pm 1\}^n$, the equivalence relation
$u \sim v \iff (u, v) \ge 3$ and partition $\mathcal{M}/\sim$, snakes, snake heads, 5-clusters,
compatible snakes, serpentaria, and Claim `prop42` from Section 2 of Lobatskii and Shubin
(`arXiv:2606.12178`).

## Main declarations

- `IsSuitable`: norm-4 ternary families whose distinct pairwise inner products lie in
  `{-4, -3, -2, -1, 0, 3}`.
- `classOf`, `quotClasses`: equivalence classes under `u ~ v ↔ (u, v) ≥ 3` and `M / ~`.
- `IsSnake`, `snakeHead`: snakes and their uniquely determined norm-3 heads.
- `IsFiveCluster`: 5-clusters with norm-5 witness vectors.
- `AreCompatibleSnakes`, `IsSerpentarium`: compatible snake pairs and 4-snake serpentaria.
- `snake_nonmember_dot_le_zero`: every `v ∈ M \ S` satisfies `(v, h) ≤ 0` for a snake
  `S ∈ M / ~` of cardinality at least `4` with head `h`.

## Source correspondence

`eng_main.tex`:
- Section 2: `IsSuitable`, `classOf`, `quotClasses`, `IsSnake`, `snakeHead`,
  `IsFiveCluster`, `AreCompatibleSnakes`, `IsSerpentarium`.
- `\label{prop42}`: `snake_nonmember_dot_le_zero`.

## Formalization Notes

None for Section 2 (see `README.md#formalization-notes` for Section 1).
-/

public section

namespace Papers.arxiv_2606_12178

/-! ### Suitable sets and equivalence classes -/

/-- A finite family `M ⊂ {0, ±1}^n` is suitable if every vector has squared norm `4` and all
distinct pairwise inner products lie in `{-4, -3, -2, -1, 0, 3}`. -/
def IsSuitable {n : ℕ} (M : Finset (Fin n → ℤ)) : Prop :=
  (∀ m ∈ M, Combinatorics.IsTernarySeq m ∧ m ⬝ᵥ m = 4) ∧
    (∀ m₁ ∈ M, ∀ m₂ ∈ M, m₁ ≠ m₂ → m₁ ⬝ᵥ m₂ ∈ ({-4, -3, -2, -1, 0, 3} : Finset ℤ))

theorem isSuitable_iff {n : ℕ} {M : Finset (Fin n → ℤ)} :
    IsSuitable M ↔
      (∀ m ∈ M, Combinatorics.IsTernarySeq m ∧ m ⬝ᵥ m = 4) ∧
        (∀ m₁ ∈ M, ∀ m₂ ∈ M, m₁ ≠ m₂ →
          m₁ ⬝ᵥ m₂ ∈ ({-4, -3, -2, -1, 0, 3} : Finset ℤ)) := by
  rfl

theorem IsSuitable.isTernarySeq {n : ℕ} {M : Finset (Fin n → ℤ)} (hM : IsSuitable M)
    {m : Fin n → ℤ} (hm : m ∈ M) : Combinatorics.IsTernarySeq m :=
  (hM.1 m hm).1

theorem IsSuitable.dotProduct_self {n : ℕ} {M : Finset (Fin n → ℤ)} (hM : IsSuitable M)
    {m : Fin n → ℤ} (hm : m ∈ M) : m ⬝ᵥ m = 4 :=
  (hM.1 m hm).2

theorem IsSuitable.card_posSet {n : ℕ} {M : Finset (Fin n → ℤ)} (hM : IsSuitable M)
    {m : Fin n → ℤ} (hm : m ∈ M) : (posSet m).card = 4 := by
  have h := card_posSet_int_of_isTernarySeq (hM.isTernarySeq hm)
  rw [hM.dotProduct_self hm] at h
  omega

theorem IsSuitable.dotProduct_mem {n : ℕ} {M : Finset (Fin n → ℤ)} (hM : IsSuitable M)
    {m₁ m₂ : Fin n → ℤ} (hm₁ : m₁ ∈ M) (hm₂ : m₂ ∈ M) (hne : m₁ ≠ m₂) :
    m₁ ⬝ᵥ m₂ ∈ ({-4, -3, -2, -1, 0, 3} : Finset ℤ) :=
  hM.2 m₁ hm₁ m₂ hm₂ hne

theorem IsSuitable.dotProduct_eq_three_of_pos {n : ℕ} {M : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) {m₁ m₂ : Fin n → ℤ} (hm₁ : m₁ ∈ M) (hm₂ : m₂ ∈ M)
    (hne : m₁ ≠ m₂) (hpos : 1 ≤ m₁ ⬝ᵥ m₂) : m₁ ⬝ᵥ m₂ = 3 := by
  have hmem := hM.dotProduct_mem hm₁ hm₂ hne
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h <;> omega

theorem IsSuitable.dotProduct_le_zero_of_lt_three {n : ℕ} {M : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) {m₁ m₂ : Fin n → ℤ} (hm₁ : m₁ ∈ M) (hm₂ : m₂ ∈ M)
    (h : m₁ ⬝ᵥ m₂ < 3) : m₁ ⬝ᵥ m₂ ≤ 0 := by
  by_cases heq : m₁ = m₂
  · subst heq
    have := hM.dotProduct_self hm₁
    omega
  · have hmem := hM.dotProduct_mem hm₁ hm₂ heq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h1 | h1 | h1 | h1 | h1 <;> omega

theorem IsSuitable.card_inter_posSet_eq_three_of_dot_eq_three {n : ℕ}
    {M : Finset (Fin n → ℤ)} (hM : IsSuitable M) {u v : Fin n → ℤ}
    (hu : u ∈ M) (hv : v ∈ M) (hne : u ≠ v) (huv : u ⬝ᵥ v = 3) :
    (posSet u ∩ posSet v).card = 3 ∧ ∀ a ∈ posSet u, -a ∉ posSet v := by
  have hcard_u := hM.card_posSet hu
  have hcard_v := hM.card_posSet hv
  have h_inter_lt : (posSet u ∩ posSet v).card ≤ 3 := by
    by_contra h4
    have hle := Finset.card_le_card (Finset.inter_subset_left : posSet u ∩ posSet v ⊆ posSet u)
    have heq1 : posSet u ∩ posSet v = posSet u :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq2 : posSet u ∩ posSet v = posSet v :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (eq_of_posSet_subset_of_card_eq_of_isTernarySeq (hM.isTernarySeq hu)
      (hM.isTernarySeq hv) (le_of_eq (heq1.symm.trans heq2)) (by omega))
  have hdot := dotProduct_eq_card_posSet_sub_of_isTernarySeq
    (hM.isTernarySeq hu) (hM.isTernarySeq hv)
  have h3 : (posSet u ∩ posSet v).card = 3 := by omega
  have hcard_opp : ((posSet u).filter fun a ↦ -a ∈ posSet v).card = 0 := by omega
  refine ⟨h3, fun a hau haneg ↦ ?_⟩
  have hmem : a ∈ (posSet u).filter fun a ↦ -a ∈ posSet v :=
    Finset.mem_filter.mpr ⟨hau, haneg⟩
  rw [Finset.card_eq_zero.mp hcard_opp] at hmem
  exact Finset.notMem_empty a hmem

theorem IsSuitable.dotProduct_ge_three_trans {n : ℕ} {M : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) {u v w : Fin n → ℤ} (hu : u ∈ M) (hv : v ∈ M) (hw : w ∈ M)
    (huv : 3 ≤ u ⬝ᵥ v) (hvw : 3 ≤ v ⬝ᵥ w) : 3 ≤ u ⬝ᵥ w := by
  by_cases huw : u = w
  · subst huw
    rw [hM.dotProduct_self hu]
    omega
  · by_cases huv_eq : u = v
    · subst huv_eq; exact hvw
    · by_cases hvw_eq : v = w
      · subst hvw_eq; exact huv
      · have huv3 : u ⬝ᵥ v = 3 := hM.dotProduct_eq_three_of_pos hu hv huv_eq (by omega)
        have hvw3 : v ⬝ᵥ w = 3 := hM.dotProduct_eq_three_of_pos hv hw hvw_eq (by omega)
        obtain ⟨h_uv, _⟩ :=
          hM.card_inter_posSet_eq_three_of_dot_eq_three hu hv huv_eq huv3
        obtain ⟨h_vw, hvw_no_opp⟩ :=
          hM.card_inter_posSet_eq_three_of_dot_eq_three hv hw hvw_eq hvw3
        have hcard_u := hM.card_posSet hu
        have hcard_v := hM.card_posSet hv
        have h_uvw : 2 ≤ (posSet u ∩ posSet v ∩ posSet w).card := by
          have hsub :
              (posSet u ∩ posSet v) ∪ (posSet v ∩ posSet w) ⊆ posSet v :=
            Finset.union_subset Finset.inter_subset_right Finset.inter_subset_left
          have hunion := Finset.card_le_card hsub
          have hinc :=
            Finset.card_union_add_card_inter (posSet u ∩ posSet v) (posSet v ∩ posSet w)
          have hinter_eq :
              (posSet u ∩ posSet v) ∩ (posSet v ∩ posSet w) =
                posSet u ∩ posSet v ∩ posSet w := by
            ext a
            simp [and_left_comm, and_comm]
          rw [hinter_eq] at hinc
          omega
        have h_uw_ge : 2 ≤ (posSet u ∩ posSet w).card := by
          have hsub : posSet u ∩ posSet v ∩ posSet w ⊆ posSet u ∩ posSet w := by
            intro a ha
            simp only [Finset.mem_inter] at ha ⊢
            exact ⟨ha.1.1, ha.2⟩
          exact h_uvw.trans (Finset.card_le_card hsub)
        have h_opp_le : ((posSet u).filter fun a ↦ -a ∈ posSet w).card ≤ 1 := by
          have hsub :
              ((posSet u).filter fun a ↦ -a ∈ posSet w) ⊆
                posSet u \ (posSet u ∩ posSet v) := by
            intro a ha
            simp only [Finset.mem_filter] at ha
            exact Finset.mem_sdiff.mpr ⟨ha.1, fun huv_mem ↦
              hvw_no_opp a (Finset.mem_inter.mp huv_mem).2 ha.2⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_sdiff_of_subset Finset.inter_subset_left] at hc
          omega
        have hdot_uw := dotProduct_eq_card_posSet_sub_of_isTernarySeq
          (hM.isTernarySeq hu) (hM.isTernarySeq hw)
        have heq3 := hM.dotProduct_eq_three_of_pos hu hw huw (by omega)
        omega

/-- Equivalence class of `u` in `M` with respect to `u ~ v ↔ 3 ≤ u ⬝ᵥ v`. -/
def classOf {n : ℕ} (M : Finset (Fin n → ℤ)) (u : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  M.filter fun v ↦ 3 ≤ u ⬝ᵥ v

theorem classOf_def {n : ℕ} (M : Finset (Fin n → ℤ)) (u : Fin n → ℤ) :
    classOf M u = M.filter fun v ↦ 3 ≤ u ⬝ᵥ v := by
  rfl

@[simp]
theorem mem_classOf_iff {n : ℕ} {M : Finset (Fin n → ℤ)} {u v : Fin n → ℤ} :
    v ∈ classOf M u ↔ v ∈ M ∧ 3 ≤ u ⬝ᵥ v := by
  simp [classOf]

/-- The set `M / ~` of equivalence classes of `M`. -/
def quotClasses {n : ℕ} (M : Finset (Fin n → ℤ)) : Finset (Finset (Fin n → ℤ)) :=
  M.image (classOf M)

theorem quotClasses_def {n : ℕ} (M : Finset (Fin n → ℤ)) :
    quotClasses M = M.image (classOf M) := by
  rfl

theorem mem_quotClasses_iff {n : ℕ} {M F : Finset (Fin n → ℤ)} :
    F ∈ quotClasses M ↔ ∃ u ∈ M, F = classOf M u := by
  simp [quotClasses, eq_comm]

theorem classOf_mem_quotClasses {n : ℕ} {M : Finset (Fin n → ℤ)} {u : Fin n → ℤ}
    (hu : u ∈ M) : classOf M u ∈ quotClasses M :=
  mem_quotClasses_iff.mpr ⟨u, hu, rfl⟩

theorem mem_classOf_self {n : ℕ} {M : Finset (Fin n → ℤ)} (hM : IsSuitable M)
    {u : Fin n → ℤ} (hu : u ∈ M) : u ∈ classOf M u := by
  rw [mem_classOf_iff, hM.dotProduct_self hu]
  exact ⟨hu, by omega⟩

theorem classOf_eq_of_mem {n : ℕ} {M : Finset (Fin n → ℤ)} (hM : IsSuitable M)
    {u v : Fin n → ℤ} (hu : u ∈ M) (hv : v ∈ classOf M u) :
    classOf M v = classOf M u := by
  rw [mem_classOf_iff] at hv
  ext w
  simp only [mem_classOf_iff]
  constructor
  · rintro ⟨hw, hvw⟩
    exact ⟨hw, hM.dotProduct_ge_three_trans hu hv.1 hw hv.2 hvw⟩
  · rintro ⟨hw, huw⟩
    have hvu : 3 ≤ v ⬝ᵥ u := by rw [dotProduct_comm]; exact hv.2
    exact ⟨hw, hM.dotProduct_ge_three_trans hv.1 hu hw hvu huw⟩

theorem quotClasses_subset {n : ℕ} {M F : Finset (Fin n → ℤ)}
    (hF : F ∈ quotClasses M) : F ⊆ M := by
  rcases mem_quotClasses_iff.mp hF with ⟨u, _, rfl⟩
  exact Finset.filter_subset _ _

theorem quotClasses_nonempty {n : ℕ} {M F : Finset (Fin n → ℤ)} (hM : IsSuitable M)
    (hF : F ∈ quotClasses M) : F.Nonempty := by
  rcases mem_quotClasses_iff.mp hF with ⟨u, hu, rfl⟩
  exact ⟨u, mem_classOf_self hM hu⟩

theorem quotClasses_eq_classOf {n : ℕ} {M F : Finset (Fin n → ℤ)} (hM : IsSuitable M)
    (hF : F ∈ quotClasses M) {v : Fin n → ℤ} (hv : v ∈ F) : F = classOf M v := by
  rcases mem_quotClasses_iff.mp hF with ⟨u, hu, rfl⟩
  exact (classOf_eq_of_mem hM hu hv).symm

theorem quotClasses_pairwise_dot_three {n : ℕ} {M F : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hF : F ∈ quotClasses M) {u v : Fin n → ℤ}
    (hu : u ∈ F) (hv : v ∈ F) (hne : u ≠ v) : u ⬝ᵥ v = 3 := by
  have hFu := quotClasses_eq_classOf hM hF hu
  have hv' : v ∈ classOf M u := hFu ▸ hv
  rw [mem_classOf_iff] at hv'
  exact hM.dotProduct_eq_three_of_pos (quotClasses_subset hF hu) hv'.1 hne (by omega)

theorem quotClasses_dot_le_zero_of_ne {n : ℕ} {M F₁ F₂ : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hF₁ : F₁ ∈ quotClasses M) (hF₂ : F₂ ∈ quotClasses M)
    (hne : F₁ ≠ F₂) {u v : Fin n → ℤ} (hu : u ∈ F₁) (hv : v ∈ F₂) :
    u ⬝ᵥ v ≤ 0 := by
  refine hM.dotProduct_le_zero_of_lt_three (quotClasses_subset hF₁ hu)
    (quotClasses_subset hF₂ hv) ?_
  by_contra hle
  push Not at hle
  have h1 := quotClasses_eq_classOf hM hF₁ hu
  have h2 := quotClasses_eq_classOf hM hF₂ hv
  have hv1 : v ∈ classOf M u := mem_classOf_iff.mpr ⟨quotClasses_subset hF₂ hv, hle⟩
  have h12 := classOf_eq_of_mem hM (quotClasses_subset hF₁ hu) hv1
  exact hne (h1.trans (h12.symm.trans h2.symm))

theorem quotClasses_disjoint {n : ℕ} {M : Finset (Fin n → ℤ)} (hM : IsSuitable M) :
    (quotClasses M : Set (Finset (Fin n → ℤ))).PairwiseDisjoint id := by
  intro F₁ hF₁ F₂ hF₂ hne
  change Disjoint F₁ F₂
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  have h1 := quotClasses_eq_classOf hM hF₁ hv₁
  have h2 := quotClasses_eq_classOf hM hF₂ hv₂
  exact hne (h1.trans h2.symm)

theorem biUnion_quotClasses {n : ℕ} {M : Finset (Fin n → ℤ)} (hM : IsSuitable M) :
    (quotClasses M).biUnion id = M := by
  ext v
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨F, hF, hvF⟩
    exact quotClasses_subset hF hvF
  · intro hv
    exact ⟨classOf M v, classOf_mem_quotClasses hv, mem_classOf_self hM hv⟩

theorem sum_card_quotClasses {n : ℕ} {M : Finset (Fin n → ℤ)} (hM : IsSuitable M) :
    ∑ F ∈ quotClasses M, F.card = M.card := by
  have h := Finset.card_biUnion (quotClasses_disjoint hM)
  rw [biUnion_quotClasses hM] at h
  exact h.symm

/-! ### Snakes, 5-clusters, compatibility, and serpentaria -/

/-- A subset `S ⊆ M` is a snake if `|S| ≥ 2` and there exists a ternary head `h` with
`(h, h) = 3` and `(v, h) = 3` for all `v ∈ S`. -/
def IsSnake {n : ℕ} (M S : Finset (Fin n → ℤ)) : Prop :=
  S ⊆ M ∧ 2 ≤ S.card ∧
    ∃ h : Fin n → ℤ, Combinatorics.IsTernarySeq h ∧ h ⬝ᵥ h = 3 ∧ ∀ v ∈ S, v ⬝ᵥ h = 3

theorem isSnake_iff {n : ℕ} {M S : Finset (Fin n → ℤ)} :
    IsSnake M S ↔ S ⊆ M ∧ 2 ≤ S.card ∧
      ∃ h : Fin n → ℤ, Combinatorics.IsTernarySeq h ∧ h ⬝ᵥ h = 3 ∧ ∀ v ∈ S, v ⬝ᵥ h = 3 := by
  rfl

theorem IsSnake.posSet_head_subset {n : ℕ} {M S : Finset (Fin n → ℤ)} (hM : IsSuitable M)
    (hS : IsSnake M S) {h : Fin n → ℤ} (hh : Combinatorics.IsTernarySeq h) (hh3 : h ⬝ᵥ h = 3)
    (hvh : ∀ v ∈ S, v ⬝ᵥ h = 3) {v : Fin n → ℤ} (hv : v ∈ S) :
    posSet h ⊆ posSet v := by
  refine card_inter_posSet_eq_of_dot_eq_self_of_isTernarySeq hh (hM.isTernarySeq (hS.1 hv)) ?_
  rw [dotProduct_comm, hvh v hv, hh3]

theorem IsSnake.head_unique {n : ℕ} {M S : Finset (Fin n → ℤ)} (hM : IsSuitable M)
    (hS : IsSnake M S) {h₁ h₂ : Fin n → ℤ}
    (hh₁ : Combinatorics.IsTernarySeq h₁ ∧ h₁ ⬝ᵥ h₁ = 3 ∧ ∀ v ∈ S, v ⬝ᵥ h₁ = 3)
    (hh₂ : Combinatorics.IsTernarySeq h₂ ∧ h₂ ⬝ᵥ h₂ = 3 ∧ ∀ v ∈ S, v ⬝ᵥ h₂ = 3) :
    h₁ = h₂ := by
  have h1lt : 1 < S.card := by
    have h2 := hS.2.1
    omega
  obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp h1lt
  have hsub1 : posSet h₁ ⊆ posSet v₁ ∩ posSet v₂ :=
    Finset.subset_inter (hS.posSet_head_subset hM hh₁.1 hh₁.2.1 hh₁.2.2 hv₁)
      (hS.posSet_head_subset hM hh₁.1 hh₁.2.1 hh₁.2.2 hv₂)
  have hsub2 : posSet h₂ ⊆ posSet v₁ ∩ posSet v₂ :=
    Finset.subset_inter (hS.posSet_head_subset hM hh₂.1 hh₂.2.1 hh₂.2.2 hv₁)
      (hS.posSet_head_subset hM hh₂.1 hh₂.2.1 hh₂.2.2 hv₂)
  have hv₁M := hS.1 hv₁
  have hv₂M := hS.1 hv₂
  have hinter_le : (posSet v₁ ∩ posSet v₂).card ≤ 3 := by
    by_contra h4
    have hc1 := hM.card_posSet hv₁M
    have hc2 := hM.card_posSet hv₂M
    have hle := Finset.card_le_card (Finset.inter_subset_left : posSet v₁ ∩ posSet v₂ ⊆ posSet v₁)
    have heq1 : posSet v₁ ∩ posSet v₂ = posSet v₁ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heq2 : posSet v₁ ∩ posSet v₂ = posSet v₂ :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (eq_of_posSet_subset_of_card_eq_of_isTernarySeq (hM.isTernarySeq hv₁M)
      (hM.isTernarySeq hv₂M) (le_of_eq (heq1.symm.trans heq2)) (by omega))
  have hc_h₁ : (posSet h₁).card = 3 := by
    have := card_posSet_int_of_isTernarySeq hh₁.1; omega
  have hc_h₂ : (posSet h₂).card = 3 := by
    have := card_posSet_int_of_isTernarySeq hh₂.1; omega
  have heq1 : posSet h₁ = posSet v₁ ∩ posSet v₂ :=
    Finset.eq_of_subset_of_card_le hsub1 (by omega)
  have heq2 : posSet h₂ = posSet v₁ ∩ posSet v₂ :=
    Finset.eq_of_subset_of_card_le hsub2 (by omega)
  rw [← vecOfPositions_posSet_of_isTernarySeq hh₁.1,
    ← vecOfPositions_posSet_of_isTernarySeq hh₂.1, heq1, heq2]

/-- The head `h` of a snake `S`. When `IsSuitable M` and `IsSnake M S`, this is the unique
ternary vector satisfying `(h, h) = 3` and `(v, h) = 3` for all `v ∈ S`. -/
noncomputable def snakeHead {n : ℕ} (S : Finset (Fin n → ℤ)) : Fin n → ℤ :=
  by
    classical
    exact if hex : ∃ h : Fin n → ℤ,
        Combinatorics.IsTernarySeq h ∧ h ⬝ᵥ h = 3 ∧ ∀ v ∈ S, v ⬝ᵥ h = 3
      then Classical.choose hex else 0

theorem snakeHead_spec {n : ℕ} {M S : Finset (Fin n → ℤ)} (hS : IsSnake M S) :
    Combinatorics.IsTernarySeq (snakeHead S) ∧ snakeHead S ⬝ᵥ snakeHead S = 3 ∧
      ∀ v ∈ S, v ⬝ᵥ snakeHead S = 3 := by
  classical
  have hex : ∃ h : Fin n → ℤ,
      Combinatorics.IsTernarySeq h ∧ h ⬝ᵥ h = 3 ∧ ∀ v ∈ S, v ⬝ᵥ h = 3 := hS.2.2
  have hd : snakeHead S = Classical.choose hex := by
    rw [snakeHead]
    split_ifs
    rfl
  rw [hd]
  exact Classical.choose_spec hex

theorem snakeHead_eq_of_witness {n : ℕ} {M S : Finset (Fin n → ℤ)} (hM : IsSuitable M)
    (hS : IsSnake M S) {h : Fin n → ℤ}
    (hh : Combinatorics.IsTernarySeq h ∧ h ⬝ᵥ h = 3 ∧ ∀ v ∈ S, v ⬝ᵥ h = 3) :
    snakeHead S = h :=
  hS.head_unique hM (snakeHead_spec hS) hh

theorem IsSnake.card_posSet_snakeHead {n : ℕ} {M S : Finset (Fin n → ℤ)} (hS : IsSnake M S) :
    (posSet (snakeHead S)).card = 3 := by
  have hs := snakeHead_spec hS
  have hc := card_posSet_int_of_isTernarySeq hs.1
  omega

theorem IsSnake.mem_eq_head_add {n : ℕ} {M S : Finset (Fin n → ℤ)} (hM : IsSuitable M)
    (hS : IsSnake M S) {v : Fin n → ℤ} (hv : v ∈ S) :
    ∃ a ∈ positions n, a ∉ posSet (snakeHead S) ∧ -a ∉ posSet (snakeHead S) ∧
      v = snakeHead S + a := by
  have hs := snakeHead_spec hS
  have hvM := hS.1 hv
  have hvT := hM.isTernarySeq hvM
  have hsub : posSet (snakeHead S) ⊆ posSet v :=
    hS.posSet_head_subset hM hs.1 hs.2.1 hs.2.2 hv
  have hcv : (posSet v).card = 4 := hM.card_posSet hvM
  have hch : (posSet (snakeHead S)).card = 3 := hS.card_posSet_snakeHead
  have hsdiff : (posSet v \ posSet (snakeHead S)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  rcases Finset.card_eq_one.mp hsdiff with ⟨a, ha⟩
  have ha_mem : a ∈ posSet v \ posSet (snakeHead S) := by
    rw [ha]
    exact Finset.mem_singleton_self a
  rcases Finset.mem_sdiff.mp ha_mem with ⟨hav, hah⟩
  have haneg : -a ∉ posSet (snakeHead S) := fun hmem ↦ neg_not_mem_posSet hav (hsub hmem)
  have hpos_eq : posSet v = insert a (posSet (snakeHead S)) := by
    ext b
    simp only [Finset.mem_insert]
    constructor
    · intro hb
      by_cases hbh : b ∈ posSet (snakeHead S)
      · exact Or.inr hbh
      · have hbs : b ∈ posSet v \ posSet (snakeHead S) := Finset.mem_sdiff.mpr ⟨hb, hbh⟩
        rw [ha, Finset.mem_singleton] at hbs
        exact Or.inl hbs
    · rintro (rfl | hb)
      · exact hav
      · exact hsub hb
  have hadd := add_pos_of_isTernarySeq hs.1 (posSet_subset_positions v hav) hah haneg
  refine ⟨a, posSet_subset_positions v hav, hah, haneg, ?_⟩
  exact eq_of_posSet_subset_of_card_eq_of_isTernarySeq hvT hadd.1
    (le_of_eq (hpos_eq.trans hadd.2.2.symm))
    (by rw [hpos_eq, hadd.2.2])

theorem IsSnake.vecSupp_disjoint_outside {n : ℕ} {M S : Finset (Fin n → ℤ)} (hM : IsSuitable M)
    (hS : IsSnake M S) {v₁ v₂ : Fin n → ℤ} (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S) (hne : v₁ ≠ v₂) :
    Disjoint (vecSupp v₁ \ vecSupp (snakeHead S)) (vecSupp v₂ \ vecSupp (snakeHead S)) := by
  obtain ⟨a₁, ha₁P, ha₁h, ha₁nh, rfl⟩ := hS.mem_eq_head_add hM hv₁
  obtain ⟨a₂, ha₂P, ha₂h, ha₂nh, rfl⟩ := hS.mem_eq_head_add hM hv₂
  have hne_a : a₁ ≠ a₂ := fun h ↦ hne (by rw [h])
  have hne_neg : a₁ ≠ -a₂ := by
    intro h
    subst h
    have hv₁M := hS.1 hv₁
    have hv₂M := hS.1 hv₂
    have hs := snakeHead_spec hS
    have hha2 : snakeHead S ⬝ᵥ a₂ = 0 := by
      have hadd := add_pos_of_isTernarySeq hs.1 ha₂P ha₂h ha₂nh
      have hdot := hadd.2.1
      rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm a₂ (snakeHead S),
        dotProduct_self_of_mem_positions ha₂P] at hdot
      omega
    have hdot_v : (snakeHead S + -a₂) ⬝ᵥ (snakeHead S + a₂) = 2 := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, neg_dotProduct, neg_dotProduct,
        dotProduct_comm a₂ (snakeHead S), hs.2.1, hha2, dotProduct_self_of_mem_positions ha₂P]
      ring
    have hmem := hM.dotProduct_mem hv₁M hv₂M hne
    rw [hdot_v] at hmem
    simp at hmem
  have hi_ne_of_eq : ∀ i₁ i₂ : Fin n,
      (a₁ = unitPos i₁ ∨ a₁ = -unitPos i₁) → (a₂ = unitPos i₂ ∨ a₂ = -unitPos i₂) → i₁ ≠ i₂ := by
    rintro i₁ i₂ (rfl | rfl) (rfl | rfl) rfl
    · exact hne_a rfl
    · exact hne_neg (by rw [neg_neg])
    · exact hne_neg rfl
    · exact hne_a rfl
  rcases mem_positions_iff_exists.mp ha₁P with ⟨i₁, hi₁⟩
  rcases mem_positions_iff_exists.mp ha₂P with ⟨i₂, hi₂⟩
  have hi_ne := hi_ne_of_eq i₁ i₂ hi₁ hi₂
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  have hj₁_eq : j = i₁ := by
    rcases hi₁ with rfl | rfl <;>
    · simp only [Finset.mem_sdiff, mem_vecSupp, Pi.add_apply, unitPos_apply,
        Pi.neg_apply] at hj₁
      by_contra h
      simp [h] at hj₁
  have hj₂_eq : j = i₂ := by
    rcases hi₂ with rfl | rfl <;>
    · simp only [Finset.mem_sdiff, mem_vecSupp, Pi.add_apply, unitPos_apply,
        Pi.neg_apply] at hj₂
      by_contra h
      simp [h] at hj₂
  exact hi_ne (hj₁_eq.symm.trans hj₂_eq)

/-- A subset `C ⊆ M` is a 5-cluster if `|C| ≥ 3` and there exists a ternary head `h` with
`(h, h) = 5` and `(v, h) = 4` for all `v ∈ C`. -/
def IsFiveCluster {n : ℕ} (M C : Finset (Fin n → ℤ)) : Prop :=
  C ⊆ M ∧ 3 ≤ C.card ∧
    ∃ h : Fin n → ℤ, Combinatorics.IsTernarySeq h ∧ h ⬝ᵥ h = 5 ∧ ∀ v ∈ C, v ⬝ᵥ h = 4

theorem isFiveCluster_iff {n : ℕ} {M C : Finset (Fin n → ℤ)} :
    IsFiveCluster M C ↔ C ⊆ M ∧ 3 ≤ C.card ∧
      ∃ h : Fin n → ℤ, Combinatorics.IsTernarySeq h ∧ h ⬝ᵥ h = 5 ∧ ∀ v ∈ C, v ⬝ᵥ h = 4 := by
  rfl

/-- Two snakes `S₁, S₂` are compatible if their heads satisfy `(h₁, h₂) ≤ -1`. -/
def AreCompatibleSnakes {n : ℕ} (M S₁ S₂ : Finset (Fin n → ℤ)) : Prop :=
  IsSnake M S₁ ∧ IsSnake M S₂ ∧ snakeHead S₁ ⬝ᵥ snakeHead S₂ ≤ -1

theorem areCompatibleSnakes_iff {n : ℕ} {M S₁ S₂ : Finset (Fin n → ℤ)} :
    AreCompatibleSnakes M S₁ S₂ ↔
      IsSnake M S₁ ∧ IsSnake M S₂ ∧ snakeHead S₁ ⬝ᵥ snakeHead S₂ ≤ -1 := by
  rfl

theorem AreCompatibleSnakes.symm {n : ℕ} {M S₁ S₂ : Finset (Fin n → ℤ)}
    (h : AreCompatibleSnakes M S₁ S₂) : AreCompatibleSnakes M S₂ S₁ :=
  ⟨h.2.1, h.1, by rw [dotProduct_comm]; exact h.2.2⟩

theorem AreCompatibleSnakes.ne {n : ℕ} {M S₁ S₂ : Finset (Fin n → ℤ)}
    (h : AreCompatibleSnakes M S₁ S₂) : S₁ ≠ S₂ := by
  intro heq
  subst heq
  have h1 := (snakeHead_spec h.1).2.1
  have h2 := h.2.2
  omega

/-- Four distinct equivalence classes in `M / ~` form a serpentarium if they are pairwise
compatible snakes each of cardinality at least `4`. -/
def IsSerpentarium {n : ℕ} (M : Finset (Fin n → ℤ))
    (𝒮 : Finset (Finset (Fin n → ℤ))) : Prop :=
  𝒮 ⊆ quotClasses M ∧ 𝒮.card = 4 ∧
    (∀ S ∈ 𝒮, IsSnake M S ∧ 4 ≤ S.card) ∧
    (𝒮 : Set (Finset (Fin n → ℤ))).Pairwise (AreCompatibleSnakes M)

theorem isSerpentarium_iff {n : ℕ} {M : Finset (Fin n → ℤ)}
    {𝒮 : Finset (Finset (Fin n → ℤ))} :
    IsSerpentarium M 𝒮 ↔
      𝒮 ⊆ quotClasses M ∧ 𝒮.card = 4 ∧
        (∀ S ∈ 𝒮, IsSnake M S ∧ 4 ≤ S.card) ∧
        (𝒮 : Set (Finset (Fin n → ℤ))).Pairwise (AreCompatibleSnakes M) := by
  rfl

/-! ### Claim `prop42` -/

/-- For a snake `S ∈ M / ~` of cardinality at least `4` with head `h`, every vector
`v ∈ M \ S` satisfies `(v, h) ≤ 0`. -/
theorem snake_nonmember_dot_le_zero {n : ℕ} {M S : Finset (Fin n → ℤ)}
    (hM : IsSuitable M) (hS_class : S ∈ quotClasses M) (hS : IsSnake M S)
    (hS4 : 4 ≤ S.card) {v : Fin n → ℤ} (hv : v ∈ M) (hvS : v ∉ S) :
    v ⬝ᵥ snakeHead S ≤ 0 := by
  by_contra hgt
  push Not at hgt
  have hs := snakeHead_spec hS
  have hvT := hM.isTernarySeq hv
  have hvh_pos : 1 ≤ v ⬝ᵥ snakeHead S := by omega
  have hmeet : (vecSupp v ∩ vecSupp (snakeHead S)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty,
      Finset.disjoint_left] at hempty
    have hzero : v ⬝ᵥ snakeHead S = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i ∈ vecSupp v
      · have hni := hempty hi
        simp only [mem_vecSupp, not_not] at hni
        simp [hni]
      · simp only [mem_vecSupp, not_not] at hi
        simp [hi]
    omega
  have hsupp_v : (vecSupp v).card = 4 := by
    have := dotProduct_self_eq_card_vecSupp_of_isTernarySeq hvT
    have := hM.dotProduct_self hv
    omega
  have hsub_le : (vecSupp v \ vecSupp (snakeHead S)).card ≤ 3 := by
    have hdisj : (vecSupp v \ vecSupp (snakeHead S)).card +
        (vecSupp v ∩ vecSupp (snakeHead S)).card = (vecSupp v).card :=
      Finset.card_sdiff_add_card_inter _ _
    have hpos : 1 ≤ (vecSupp v ∩ vecSupp (snakeHead S)).card :=
      Finset.Nonempty.card_pos hmeet
    omega
  have hex_disj : ∃ w ∈ S, Disjoint (vecSupp v) (vecSupp w \ vecSupp (snakeHead S)) := by
    by_contra hnone
    push Not at hnone
    have hmap : ∀ w ∈ S, ∃ i ∈ vecSupp v \ vecSupp (snakeHead S),
        i ∈ vecSupp w \ vecSupp (snakeHead S) := by
      intro w hw
      have hnd := hnone w hw
      rw [Finset.not_disjoint_iff] at hnd
      rcases hnd with ⟨i, hiv, hiw⟩
      exact ⟨i, Finset.mem_sdiff.mpr ⟨hiv, (Finset.mem_sdiff.mp hiw).2⟩, hiw⟩
    have hcard_le : S.card ≤ (vecSupp v \ vecSupp (snakeHead S)).card := by
      have hsub : S ⊆ (vecSupp v \ vecSupp (snakeHead S)).biUnion
          (fun i ↦ S.filter fun w ↦ i ∈ vecSupp w \ vecSupp (snakeHead S)) := by
        intro w hw
        rcases hmap w hw with ⟨i, hiv, hiw⟩
        exact Finset.mem_biUnion.mpr ⟨i, hiv, Finset.mem_filter.mpr ⟨hw, hiw⟩⟩
      have hunit : ∀ i ∈ vecSupp v \ vecSupp (snakeHead S),
          (S.filter fun w ↦ i ∈ vecSupp w \ vecSupp (snakeHead S)).card ≤ 1 := by
        intro i _
        rw [Finset.card_le_one]
        intro w₁ hw₁ w₂ hw₂
        rw [Finset.mem_filter] at hw₁ hw₂
        by_contra hne
        have hdisj := hS.vecSupp_disjoint_outside hM hw₁.1 hw₂.1 hne
        exact Finset.disjoint_left.mp hdisj hw₁.2 hw₂.2
      calc
        S.card ≤ ((vecSupp v \ vecSupp (snakeHead S)).biUnion
            (fun i ↦ S.filter fun w ↦ i ∈ vecSupp w \ vecSupp (snakeHead S))).card :=
          Finset.card_le_card hsub
        _ ≤ (vecSupp v \ vecSupp (snakeHead S)).card * 1 :=
          Finset.card_biUnion_le_card_mul _ _ 1 hunit
        _ = (vecSupp v \ vecSupp (snakeHead S)).card := mul_one _
    omega
  obtain ⟨w, hwS, hdisj⟩ := hex_disj
  have hvw_eq : v ⬝ᵥ w = v ⬝ᵥ snakeHead S := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hiv : i ∈ vecSupp v
    · by_cases hih : i ∈ vecSupp (snakeHead S)
      · obtain ⟨a, haP, hah, hanh, rfl⟩ := hS.mem_eq_head_add hM hwS
        have hai : a i = 0 := by
          rcases mem_positions_iff_exists.mp haP with ⟨j, rfl | rfl⟩
          · by_cases hij : i = j
            · subst hij
              exfalso
              have hnz := mem_vecSupp.mp hih
              rcases Combinatorics.isTernarySeq_iff.mp hs.1 i with hi | hi | hi
              · exact hah (unitPos_mem_posSet_iff.mpr hi)
              · exact hnz hi
              · exact hanh (neg_unitPos_mem_posSet_iff.mpr hi)
            · simp [unitPos_apply, hij]
          · by_cases hij : i = j
            · subst hij
              exfalso
              have hnz := mem_vecSupp.mp hih
              rcases Combinatorics.isTernarySeq_iff.mp hs.1 i with hi | hi | hi
              · exact hanh (by simpa [unitPos_mem_posSet_iff] using hi)
              · exact hnz hi
              · exact hah (neg_unitPos_mem_posSet_iff.mpr hi)
            · simp [unitPos_apply, hij]
        simp [hai]
      · have hiw : i ∉ vecSupp w := fun hw_mem ↦
          Finset.disjoint_left.mp hdisj hiv (Finset.mem_sdiff.mpr ⟨hw_mem, hih⟩)
        simp only [mem_vecSupp, not_not] at hih hiw
        simp [hih, hiw]
    · simp only [mem_vecSupp, not_not] at hiv
      simp [hiv]
  have hvw_pos : 1 ≤ v ⬝ᵥ w := by omega
  have hwM := hS.1 hwS
  have hne_vw : v ≠ w := fun heq ↦ hvS (heq ▸ hwS)
  have hvw3 := hM.dotProduct_eq_three_of_pos hv hwM hne_vw hvw_pos
  have hv_in_S : v ∈ S := by
    rw [quotClasses_eq_classOf hM hS_class hwS, mem_classOf_iff, dotProduct_comm]
    exact ⟨hv, by omega⟩
  exact hvS hv_in_S

end Papers.arxiv_2606_12178
