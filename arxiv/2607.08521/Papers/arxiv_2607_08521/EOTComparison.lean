module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuilong Yang, Zengfu Wang, and Hua Lan,
   "On the Convergence of Belief Propagation for Multipath Data Association in Target Tracking",
   arXiv:2607.08521 (v2), https://arxiv.org/abs/2607.08521. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08521.EventSpace

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Comparison of Extended Object Tracking (EOT) and MPDA Event Spaces (`arXiv:2607.08521v2`)

Formalization of the discussion in Section V of Kuilong Yang, Zengfu Wang, and Hua Lan,
*"On the Convergence of Belief Propagation for Multipath Data Association in Target Tracking"*
(`arXiv:2607.08521v2`, `MPDA_Kuilong2025.tex`), comparing extended object tracking (EOT)
and multipath data association (MPDA) feasible event spaces, virtual-path over-counting, slot-prior
compensation, and non-separability across virtual paths.

## Main declarations

- **EOT feasible association event space**:
  `Papers.arxiv_2607_08521.EOTAssocMatrix`,
  `Papers.arxiv_2607_08521.eotAssocMatrixEquiv`,
  `Papers.arxiv_2607_08521.instFintypeEOTAssocMatrix`,
  `Papers.arxiv_2607_08521.instDecidableEqEOTAssocMatrix`,
  `Papers.arxiv_2607_08521.card_eotAssocMatrix`,
  `Papers.arxiv_2607_08521.IsFeasibleEOTEvent`,
  `Papers.arxiv_2607_08521.isFeasibleEOTEvent_def`,
  `Papers.arxiv_2607_08521.isFeasibleEOTEvent_iff`,
  `Papers.arxiv_2607_08521.instDecidablePredIsFeasibleEOTEvent`,
  `Papers.arxiv_2607_08521.FeasibleEOTEvent`,
  `Papers.arxiv_2607_08521.FeasibleEOTEvent.empty`,
  `Papers.arxiv_2607_08521.instNonemptyFeasibleEOTEvent`,
  `Papers.arxiv_2607_08521.card_feasibleEOTEvent_eq`.
- **MPDA event space cardinality**:
  `Papers.arxiv_2607_08521.card_feasibleMPDAEvent_eq`.
- **Degenerate coincidence and strict separation**:
  `Papers.arxiv_2607_08521.feasibleEOTEventEquivMPDAOne`,
  `Papers.arxiv_2607_08521.card_feasibleEOTEvent_one_eq_mpda_one`,
  `Papers.arxiv_2607_08521.card_feasibleEOTEvent_two_two_two`,
  `Papers.arxiv_2607_08521.card_feasibleMPDAEvent_two_two_two`,
  `Papers.arxiv_2607_08521.card_feasibleEOTEvent_two_two_two_ne_mpda`,
  `Papers.arxiv_2607_08521.mpdaPathOrder01`,
  `Papers.arxiv_2607_08521.mpdaPathOrder10`,
  `Papers.arxiv_2607_08521.mpda_path_permutation_distinct_witness`.
- **Virtual-path projection, over-counting, slot-prior compensation, and non-separability**:
  `Papers.arxiv_2607_08521.mpdaToEOTEvent`,
  `Papers.arxiv_2607_08521.mpdaToEOTEvent_surjective`,
  `Papers.arxiv_2607_08521.card_mpdaToEOTEvent_fiber`,
  `Papers.arxiv_2607_08521.eot_slotPrior_compensation`,
  `Papers.arxiv_2607_08521.eot_poissonSlotComp3`,
  `Papers.arxiv_2607_08521.eotCountingWeight`,
  `Papers.arxiv_2607_08521.eotCountingWeight_def`,
  `Papers.arxiv_2607_08521.eot_countingWeight_not_separable`.

## Source correspondence

`MPDA_Kuilong2025.tex` (Section V, lines 1449--1640):
- **EOT event space and cardinality (Eq. (20), lines 1467--1483)**:
  `Papers.arxiv_2607_08521.EOTAssocMatrix`, `Papers.arxiv_2607_08521.IsFeasibleEOTEvent`,
  `Papers.arxiv_2607_08521.FeasibleEOTEvent`,
  `Papers.arxiv_2607_08521.card_feasibleEOTEvent_eq`.
- **MPDA event space cardinality (Eq. (21), lines 1487--1504)**:
  `Papers.arxiv_2607_08521.card_feasibleMPDAEvent_eq`.
- **Degenerate coincidence ($M = l^{\max} = 1$) and separation ($2, 2, 2, 2$ and path swap,
  lines 1508--1530)**:
  `Papers.arxiv_2607_08521.feasibleEOTEventEquivMPDAOne`,
  `Papers.arxiv_2607_08521.card_feasibleEOTEvent_one_eq_mpda_one`,
  `Papers.arxiv_2607_08521.card_feasibleEOTEvent_two_two_two`,
  `Papers.arxiv_2607_08521.card_feasibleMPDAEvent_two_two_two`,
  `Papers.arxiv_2607_08521.mpda_path_permutation_distinct_witness`.
- **Virtual-path projection and over-counting factor (lines 1534--1548)**:
  `Papers.arxiv_2607_08521.mpdaToEOTEvent`,
  `Papers.arxiv_2607_08521.mpdaToEOTEvent_surjective`,
  `Papers.arxiv_2607_08521.card_mpdaToEOTEvent_fiber`.
- **Slot-prior compensation (Eq. (22)) and Poisson specialization
  (Eq. (23), lines 1552--1591)**:
  `Papers.arxiv_2607_08521.eot_slotPrior_compensation`,
  `Papers.arxiv_2607_08521.eot_poissonSlotComp3`.
- **Non-separability of the counting weight $(l^{\max} - m_i)! m_i!$ across virtual paths
  (lines 1595--1614)**:
  `Papers.arxiv_2607_08521.eotCountingWeight`,
  `Papers.arxiv_2607_08521.eot_countingWeight_not_separable`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2607_08521

section EOTEventSpace

/-- Binary extended object tracking (EOT) association matrix with entries
$a_k^{i,j} \in \{0, 1\}$, where $a_k^{i,j} = 1$ indicates that measurement $j$ is generated by
target $i$. -/
@[ext]
structure EOTAssocMatrix (X Y : ℕ) : Type where
  /-- Target--measurement binary association indicators $a_k^{i,j} \in \{0, 1\}$. -/
  assoc : Fin X → Fin Y → Fin 2

attribute [nolint defsWithUnderscore] EOTAssocMatrix.assoc

/-- Explicit equivalence between `EOTAssocMatrix X Y` and `(Fin X × Fin Y → Fin 2)`. -/
@[expose, nolint defsWithUnderscore]
def eotAssocMatrixEquiv (X Y : ℕ) : EOTAssocMatrix X Y ≃ (Fin X × Fin Y → Fin 2) where
  toFun B := fun p ↦ B.assoc p.1 p.2
  invFun f := ⟨fun i j ↦ f (i, j)⟩
  left_inv B := by ext; rfl
  right_inv f := by ext; rfl

/-- Forward evaluation of `eotAssocMatrixEquiv`. -/
@[simp]
lemma eotAssocMatrixEquiv_apply {X Y : ℕ} (B : EOTAssocMatrix X Y) (p : Fin X × Fin Y) :
    eotAssocMatrixEquiv X Y B p = B.assoc p.1 p.2 :=
  rfl

/-- Inverse evaluation of `eotAssocMatrixEquiv`. -/
@[simp]
lemma eotAssocMatrixEquiv_symm_apply {X Y : ℕ} (f : Fin X × Fin Y → Fin 2) :
    (eotAssocMatrixEquiv X Y).symm f = ⟨fun i j ↦ f (i, j)⟩ :=
  rfl

/-- `Fintype` instance on `EOTAssocMatrix X Y` via `eotAssocMatrixEquiv`. -/
@[nolint defsWithUnderscore]
instance instFintypeEOTAssocMatrix (X Y : ℕ) : Fintype (EOTAssocMatrix X Y) :=
  Fintype.ofEquiv _ (eotAssocMatrixEquiv X Y).symm

/-- `DecidableEq` instance on `EOTAssocMatrix X Y` via `eotAssocMatrixEquiv`. -/
@[nolint defsWithUnderscore]
instance instDecidableEqEOTAssocMatrix (X Y : ℕ) : DecidableEq (EOTAssocMatrix X Y) :=
  Equiv.decidableEq (eotAssocMatrixEquiv X Y)

/-- Total number of unrestricted binary EOT association matrices in `EOTAssocMatrix X Y`. -/
lemma card_eotAssocMatrix (X Y : ℕ) :
    Fintype.card (EOTAssocMatrix X Y) = 2 ^ (X * Y) := by
  rw [Fintype.card_congr (eotAssocMatrixEquiv X Y)]
  simp

/-- Feasibility predicate for an EOT event matrix $B$:
1. Each target $i$ generates at most $l^{\max}$ measurements: $\sum_j a_k^{i,j} \le l^{\max}$.
2. Each measurement $j$ is generated by at most one target: $\sum_i a_k^{i,j} \le 1$. -/
@[expose, nolint defsWithUnderscore]
def IsFeasibleEOTEvent {X Y : ℕ} (lMax : ℕ) (B : EOTAssocMatrix X Y) : Prop :=
  (∀ i : Fin X, (∑ j : Fin Y, (B.assoc i j : ℕ)) ≤ lMax) ∧
    (∀ j : Fin Y, (∑ i : Fin X, (B.assoc i j : ℕ)) ≤ 1)

/-- Unfolding formula for `IsFeasibleEOTEvent`. -/
lemma isFeasibleEOTEvent_def {X Y : ℕ} (lMax : ℕ) (B : EOTAssocMatrix X Y) :
    IsFeasibleEOTEvent lMax B =
      ((∀ i : Fin X, (∑ j : Fin Y, (B.assoc i j : ℕ)) ≤ lMax) ∧
        (∀ j : Fin Y, (∑ i : Fin X, (B.assoc i j : ℕ)) ≤ 1)) :=
  rfl

/-- Equivalence characterization of `IsFeasibleEOTEvent`. -/
@[simp, grind =]
lemma isFeasibleEOTEvent_iff {X Y : ℕ} {lMax : ℕ} {B : EOTAssocMatrix X Y} :
    IsFeasibleEOTEvent lMax B ↔
      (∀ i : Fin X, (∑ j : Fin Y, (B.assoc i j : ℕ)) ≤ lMax) ∧
        (∀ j : Fin Y, (∑ i : Fin X, (B.assoc i j : ℕ)) ≤ 1) :=
  Iff.rfl

/-- `DecidablePred` instance for `IsFeasibleEOTEvent`. -/
@[nolint defsWithUnderscore]
instance instDecidablePredIsFeasibleEOTEvent (X Y lMax : ℕ) :
    DecidablePred (@IsFeasibleEOTEvent X Y lMax) := fun B ↦
  decidable_of_iff
    ((∀ i : Fin X, (∑ j : Fin Y, (B.assoc i j : ℕ)) ≤ lMax) ∧
      (∀ j : Fin Y, (∑ i : Fin X, (B.assoc i j : ℕ)) ≤ 1))
    isFeasibleEOTEvent_iff.symm

/-- The set $\mathcal{A}_k^{\mathrm{EOT}}$ of all feasible EOT association matrices. -/
@[nolint defsWithUnderscore]
abbrev FeasibleEOTEvent (X Y lMax : ℕ) : Type :=
  { B : EOTAssocMatrix X Y // IsFeasibleEOTEvent lMax B }

/-- Canonical feasible EOT event with all entries equal to $0$ (every measurement is clutter). -/
@[expose, nolint defsWithUnderscore]
def FeasibleEOTEvent.empty (X Y lMax : ℕ) : FeasibleEOTEvent X Y lMax where
  val := ⟨fun _ _ ↦ 0⟩
  property := by simp

/-- Entries of `FeasibleEOTEvent.empty` vanish. -/
@[simp]
lemma FeasibleEOTEvent.empty_assoc (X Y lMax : ℕ) (i : Fin X) (j : Fin Y) :
    (FeasibleEOTEvent.empty X Y lMax).1.assoc i j = 0 :=
  rfl

/-- The set of feasible EOT events is nonempty for all dimensions $X, Y, l^{\max}$. -/
instance instNonemptyFeasibleEOTEvent (X Y lMax : ℕ) : Nonempty (FeasibleEOTEvent X Y lMax) :=
  ⟨FeasibleEOTEvent.empty X Y lMax⟩

private lemma finTwo_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private lemma finTwo_val_eq_ite (b : Fin 2) :
    (b : ℕ) = if b = 1 then 1 else 0 := by
  fin_cases b <;> rfl

private lemma sum_finTwo_eq_card_filter {ι : Type*} [Fintype ι] (f : ι → Fin 2) :
    (∑ x : ι, (f x : ℕ)) = (Finset.univ.filter fun x ↦ f x = 1).card := by
  simp_rw [finTwo_val_eq_ite, Finset.sum_boole, Nat.cast_id]

private lemma card_fiberwise_subset {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (s : Finset β) (hs : ∀ a : α, f a ∈ s) :
    Fintype.card α = ∑ b ∈ s, Fintype.card { a : α // f a = b } := by
  let eqv : (Σ b : s, { a : α // f a = b.1 }) ≃ α :=
    { toFun := fun p ↦ p.2.1
      invFun := fun a ↦ ⟨⟨f a, hs a⟩, ⟨a, rfl⟩⟩
      left_inv := fun ⟨⟨b, hb⟩, ⟨a, h⟩⟩ ↦ by
        dsimp only at h
        subst h
        rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr eqv.symm, Fintype.card_sigma]
  exact Finset.sum_coe_sort s (fun b ↦ Fintype.card { a : α // f a = b })

private lemma equiv_heq_of_subtype_eq {α γ : Type*} {S₁ S₂ : Finset γ}
    (hS : S₁ = S₂) (e₁ : α ≃ S₁) (e₂ : α ≃ S₂)
    (hval : ∀ a : α, (e₁ a : γ) = (e₂ a : γ)) : e₁ ≍ e₂ := by
  subst hS
  exact heq_of_eq (Equiv.ext fun a ↦ Subtype.ext (hval a))

private lemma card_filter_le_one_iff_pairwise_disjoint {X Y : ℕ}
    (S : Fin X → Finset (Fin Y)) :
    (∀ j : Fin Y, (Finset.univ.filter fun i : Fin X ↦ j ∈ S i).card ≤ 1) ↔
      (∀ i₁ i₂ : Fin X, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂)) := by
  constructor
  · intro h i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    have hsub : ({i₁, i₂} : Finset (Fin X)) ⊆ Finset.univ.filter fun i ↦ y ∈ S i := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl <;> assumption
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hcard
    exact absurd (hcard.trans (h y)) (by omega)
  · intro hdisj y
    rw [Finset.card_le_one]
    intro i₁ hi₁ i₂ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj i₁ i₂ hne) hi₁ hi₂

private def feasibleEOTEventEquivDisjointFinsets (X Y lMax : ℕ) :
    FeasibleEOTEvent X Y lMax ≃
      { S : Fin X → Finset (Fin Y) //
        (∀ i : Fin X, (S i).card ≤ lMax) ∧
          (∀ i₁ i₂ : Fin X, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂)) } where
  toFun B :=
    ⟨fun i ↦ Finset.univ.filter fun j : Fin Y ↦ B.1.assoc i j = 1, by
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [← sum_finTwo_eq_card_filter]
        exact B.2.1 i
      · rw [← card_filter_le_one_iff_pairwise_disjoint]
        intro j
        have hcol : (Finset.univ.filter fun i : Fin X ↦
            j ∈ Finset.univ.filter fun j' ↦ B.1.assoc i j' = 1) =
            Finset.univ.filter fun i : Fin X ↦ B.1.assoc i j = 1 := by
          ext i
          simp
        rw [hcol, ← sum_finTwo_eq_card_filter]
        exact B.2.2 j⟩
  invFun S :=
    ⟨⟨fun i j ↦ if j ∈ S.1 i then 1 else 0⟩, by
      rw [isFeasibleEOTEvent_iff]
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [sum_finTwo_eq_card_filter]
        have hflt : (Finset.univ.filter fun j : Fin Y ↦
            (if j ∈ S.1 i then (1 : Fin 2) else 0) = 1) = S.1 i := by
          ext j
          simp
        rw [hflt]
        exact S.2.1 i
      · rw [sum_finTwo_eq_card_filter]
        have hflt : (Finset.univ.filter fun i : Fin X ↦
            (if j ∈ S.1 i then (1 : Fin 2) else 0) = 1) =
            Finset.univ.filter fun i : Fin X ↦ j ∈ S.1 i := by
          ext i
          simp
        rw [hflt]
        exact (card_filter_le_one_iff_pairwise_disjoint S.1).mpr S.2.2 j⟩
  left_inv B := by
    ext i j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases finTwo_cases (B.1.assoc i j) with h | h <;> simp [h]
  right_inv S := by
    ext i j
    simp

private noncomputable def disjointFinsetsFixedCardEmbeddingEquiv {X Y : ℕ} (m : Fin X → ℕ) :
    ((Σ i : Fin X, Fin (m i)) ↪ Fin Y) ≃
      Σ S : { S : Fin X → Finset (Fin Y) //
          (∀ i₁ i₂ : Fin X, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂)) ∧
            ∀ i : Fin X, (S i).card = m i },
        ∀ i : Fin X, Fin (m i) ≃ S.1 i where
  toFun e :=
    ⟨⟨fun i ↦ Finset.univ.map ⟨fun k ↦ e ⟨i, k⟩, fun k₁ k₂ h ↦ by
        have := e.injective h
        simpa using this⟩, by
        refine ⟨fun i₁ i₂ hne ↦ ?_, fun i ↦ by simp⟩
        rw [Finset.disjoint_left]
        intro y hy₁ hy₂
        rcases Finset.mem_map.mp hy₁ with ⟨k₁, _, rfl⟩
        rcases Finset.mem_map.mp hy₂ with ⟨k₂, _, hk⟩
        have := e.injective hk
        exact hne (congrArg Sigma.fst this).symm⟩,
      fun i ↦ Equiv.ofBijective
        (fun k ↦ ⟨e ⟨i, k⟩, Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun k₁ k₂ h ↦ by
              have h' : e ⟨i, k₁⟩ = e ⟨i, k₂⟩ := congrArg Subtype.val h
              have := e.injective h'
              simpa using this,
            by rw [Fintype.card_fin, Fintype.card_coe, Finset.card_map, Finset.card_fin]⟩)⟩
  invFun p :=
    ⟨fun ⟨i, k⟩ ↦ (p.2 i k).1, by
      rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h
      by_cases hi : i₁ = i₂
      · subst hi
        have hk : p.2 i₁ k₁ = p.2 i₁ k₂ := Subtype.ext h
        rw [(p.2 i₁).injective hk]
      · exfalso
        have hval : (p.2 i₁ k₁).1 = (p.2 i₂ k₂).1 := h
        exact Finset.disjoint_left.mp (p.1.2.1 i₁ i₂ hi) (p.2 i₁ k₁).2 (hval ▸ (p.2 i₂ k₂).2)⟩
  left_inv e := by
    ext ⟨i, k⟩
    rfl
  right_inv p := by
    have hS : (fun i ↦ Finset.univ.map ⟨fun k ↦ (p.2 i k).1, fun k₁ k₂ h ↦
        (p.2 i).injective (Subtype.ext h)⟩) = p.1.1 := by
      funext i
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        rcases Finset.mem_map.mp hy with ⟨k, _, rfl⟩
        exact (p.2 i k).2
      · rw [Finset.card_map, Finset.card_fin, p.1.2.2 i]
    have hSi : ∀ i, Finset.univ.map ⟨fun k ↦ (p.2 i k).1, fun k₁ k₂ h ↦
        (p.2 i).injective (Subtype.ext h)⟩ = p.1.1 i := fun i ↦ congrFun hS i
    refine Sigma.ext (Subtype.ext hS) (Function.hfunext rfl fun i _ hi ↦ ?_)
    subst hi
    exact equiv_heq_of_subtype_eq (hSi i) _ _ (fun _ ↦ rfl)

private lemma card_disjointFinsetsFixedCard {X Y : ℕ} {m : Fin X → ℕ}
    (hmY : (∑ i : Fin X, m i) ≤ Y) :
    Fintype.card { S : Fin X → Finset (Fin Y) //
        (∀ i₁ i₂ : Fin X, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂)) ∧
          ∀ i : Fin X, (S i).card = m i } =
      Nat.factorial Y /
        ((∏ i : Fin X, Nat.factorial (m i)) * Nat.factorial (Y - ∑ i : Fin X, m i)) := by
  classical
  have hemb := Fintype.card_congr (disjointFinsetsFixedCardEmbeddingEquiv (Y := Y) m)
  rw [Fintype.card_embedding_eq, Fintype.card_sigma, Fintype.card_sigma] at hemb
  simp only [Fintype.card_fin] at hemb
  have hfiber : ∀ S : { S : Fin X → Finset (Fin Y) //
      (∀ i₁ i₂ : Fin X, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂)) ∧
        ∀ i : Fin X, (S i).card = m i },
      Fintype.card (∀ i : Fin X, Fin (m i) ≃ S.1 i) = ∏ i : Fin X, Nat.factorial (m i) := by
    intro S
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have heq : Fin (m i) ≃ S.1 i := (Fintype.equivFinOfCardEq (by simp [S.2.2 i])).symm
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) heq.symm),
      Fintype.card_perm, Fintype.card_fin]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hemb
  rw [Nat.descFactorial_eq_div hmY] at hemb
  have hpos : 0 < ∏ i : Fin X, Nat.factorial (m i) :=
    Finset.prod_pos fun i _ ↦ Nat.factorial_pos (m i)
  rw [mul_comm (∏ i : Fin X, Nat.factorial (m i)), ← Nat.div_div_eq_div_mul, hemb,
    Nat.mul_div_cancel _ hpos]

/-- Exact cardinality of the feasible EOT association-event space (Eq. (20)):
$$|\mathcal{A}_k^{\mathrm{EOT}}| =
  \sum_{\substack{0 \le m_i \le l^{\max} \\ \sum_i m_i \le \mathfrak{Y}_k}}
  \frac{\mathfrak{Y}_k!}{m_1!\cdots m_{\mathfrak{X}_k}!(\mathfrak{Y}_k - \sum_i m_i)!}.$$ -/
theorem card_feasibleEOTEvent_eq (X Y lMax : ℕ) :
    Fintype.card (FeasibleEOTEvent X Y lMax) =
      ∑ m ∈ (Finset.univ.filter fun m : Fin X → Fin (lMax + 1) ↦
          (∑ i, (m i : ℕ)) ≤ Y),
        Nat.factorial Y /
          ((∏ i, Nat.factorial (m i : ℕ)) * Nat.factorial (Y - ∑ i, (m i : ℕ))) := by
  rw [Fintype.card_congr (feasibleEOTEventEquivDisjointFinsets X Y lMax)]
  let Dom := { S : Fin X → Finset (Fin Y) //
    (∀ i : Fin X, (S i).card ≤ lMax) ∧
      (∀ i₁ i₂ : Fin X, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂)) }
  let Mset := Finset.univ.filter fun m : Fin X → Fin (lMax + 1) ↦ (∑ i, (m i : ℕ)) ≤ Y
  let counts (S : Dom) : Fin X → Fin (lMax + 1) :=
    fun i ↦ ⟨(S.1 i).card, Nat.lt_succ_of_le (S.2.1 i)⟩
  have hmap : ∀ S : Dom, counts S ∈ Mset := by
    intro S
    simp only [Mset, counts, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ S.2.2 i j hij)]
    simpa using Finset.card_le_univ (Finset.univ.biUnion S.1)
  rw [card_fiberwise_subset counts Mset hmap]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  let Target := { S : Fin X → Finset (Fin Y) //
    (∀ i₁ i₂ : Fin X, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂)) ∧
      ∀ i : Fin X, (S i).card = (m i : ℕ) }
  have hequiv : { S : Dom // counts S = m } ≃ Target :=
    { toFun := fun S ↦
        ⟨S.1.1, S.1.2.2, fun i ↦ congrArg Fin.val (congrFun S.2 i)⟩
      invFun := fun S ↦
        ⟨⟨S.1, fun i ↦ (S.2.2 i).le.trans (Nat.le_of_lt_succ (m i).2), S.2.1⟩,
          funext fun i ↦ Fin.ext (S.2.2 i)⟩
      left_inv := fun S ↦ by ext; rfl
      right_inv := fun S ↦ by ext; rfl }
  rw [Fintype.card_congr hequiv, card_disjointFinsetsFixedCard hm]

end EOTEventSpace

section MPDAEventCardinality

private def mpdaActiveIndicator {X Y M : ℕ} (A : FeasibleMPDAEvent X Y M) :
    Fin X × Fin M → Fin 2 :=
  fun p ↦ if A.1.target p.1 none p.2 = 0 then 1 else 0

private lemma mpda_row_sum_some {X Y M : ℕ} (A : FeasibleMPDAEvent X Y M)
    (i : Fin X) (τ : Fin M) :
    (∑ j : Fin Y, (A.1.target i (some j) τ : ℕ)) = (mpdaActiveIndicator A (i, τ) : ℕ) := by
  have hrow := A.2.1 i τ
  rw [Fintype.sum_option] at hrow
  simp only [mpdaActiveIndicator]
  rcases finTwo_cases (A.1.target i none τ) with h0 | h0 <;> simp [h0] at hrow ⊢ <;> omega

private lemma mpda_col_sum_le_one {X Y M : ℕ} (A : FeasibleMPDAEvent X Y M) (j : Fin Y) :
    (∑ p : Fin X × Fin M, (A.1.target p.1 (some j) p.2 : ℕ)) ≤ 1 := by
  have hcol := A.2.2 j
  rw [← Fintype.sum_prod_type'] at hcol
  omega

private noncomputable def mpdaAssignedMeas {X Y M : ℕ} (A : FeasibleMPDAEvent X Y M)
    {p : Fin X × Fin M} (hp : mpdaActiveIndicator A p = 1) : Fin Y :=
  Classical.choose (p := fun j : Fin Y ↦ A.1.target p.1 (some j) p.2 = 1) (by
    have hsum := mpda_row_sum_some A p.1 p.2
    rw [hp, sum_finTwo_eq_card_filter] at hsum
    have hpos :
        0 < (Finset.univ.filter fun j : Fin Y ↦ A.1.target p.1 (some j) p.2 = 1).card := by
      simp only [Fin.val_one] at hsum
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩)

private lemma mpdaAssignedMeas_spec {X Y M : ℕ} (A : FeasibleMPDAEvent X Y M)
    {p : Fin X × Fin M} (hp : mpdaActiveIndicator A p = 1) :
    A.1.target p.1 (some (mpdaAssignedMeas A hp)) p.2 = 1 :=
  Classical.choose_spec (p := fun j : Fin Y ↦ A.1.target p.1 (some j) p.2 = 1) _

private lemma mpdaAssignedMeas_eq_iff {X Y M : ℕ} (A : FeasibleMPDAEvent X Y M)
    {p : Fin X × Fin M} (hp : mpdaActiveIndicator A p = 1) {j : Fin Y} :
    mpdaAssignedMeas A hp = j ↔ A.1.target p.1 (some j) p.2 = 1 := by
  constructor
  · rintro rfl; exact mpdaAssignedMeas_spec A hp
  · intro hj
    have hrow := mpda_row_sum_some A p.1 p.2
    rw [hp, sum_finTwo_eq_card_filter] at hrow
    have hle1 :
        (Finset.univ.filter fun j' : Fin Y ↦ A.1.target p.1 (some j') p.2 = 1).card ≤ 1 := by
      simp only [Fin.val_one] at hrow
      omega
    exact Finset.card_le_one.mp hle1
      (mpdaAssignedMeas A hp)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mpdaAssignedMeas_spec A hp⟩)
      j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)

private noncomputable def mpdaFiberToEmbedding {X Y M : ℕ} (m : Fin X × Fin M → Fin 2)
    (A : { A : FeasibleMPDAEvent X Y M // mpdaActiveIndicator A = m }) :
    { p : Fin X × Fin M // m p = 1 } ↪ Fin Y :=
  ⟨fun p ↦ mpdaAssignedMeas A.1 (congrFun A.2 p.1 ▸ p.2), by
    intro p₁ p₂ h
    dsimp only at h
    have h1 := mpdaAssignedMeas_spec A.1 (congrFun A.2 p₁.1 ▸ p₁.2)
    have h2 := mpdaAssignedMeas_spec A.1 (congrFun A.2 p₂.1 ▸ p₂.2)
    rw [h] at h1
    have hcol := mpda_col_sum_le_one A.1 (mpdaAssignedMeas A.1 (congrFun A.2 p₂.1 ▸ p₂.2))
    rw [sum_finTwo_eq_card_filter, Finset.card_le_one] at hcol
    exact Subtype.ext (hcol
      p₁.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      p₂.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))⟩

private lemma mpdaFiberToEmbedding_apply {X Y M : ℕ} (m : Fin X × Fin M → Fin 2)
    (A : { A : FeasibleMPDAEvent X Y M // mpdaActiveIndicator A = m })
    (p : { p : Fin X × Fin M // m p = 1 }) :
    mpdaFiberToEmbedding m A p = mpdaAssignedMeas A.1 (congrFun A.2 p.1 ▸ p.2) :=
  rfl

private def mpdaFiberOfEmbedding {X Y M : ℕ} (m : Fin X × Fin M → Fin 2)
    (e : { p : Fin X × Fin M // m p = 1 } ↪ Fin Y) :
    { A : FeasibleMPDAEvent X Y M // mpdaActiveIndicator A = m } :=
  ⟨⟨{ target := fun i j τ ↦ match j with
        | none => if m (i, τ) = 0 then 1 else 0
        | some j => if h : m (i, τ) = 1 then (if e ⟨(i, τ), h⟩ = j then 1 else 0) else 0
      clutter := fun j ↦ if ∃ q : { p : Fin X × Fin M // m p = 1 }, e q = j then 0 else 1 }, by
    rw [isFeasibleMPDAEvent_iff]
    refine ⟨fun i τ ↦ ?_, fun j ↦ ?_⟩
    · rw [Fintype.sum_option]
      rcases finTwo_cases (m (i, τ)) with hm | hm
      · simp [hm]
      · simp [hm, apply_ite Fin.val]
    · rw [← Fintype.sum_prod_type']
      simp only [Prod.mk.eta, apply_dite Fin.val, apply_ite Fin.val, Fin.val_one, Fin.val_zero]
      by_cases hex : ∃ q : { p : Fin X × Fin M // m p = 1 }, e q = j
      · obtain ⟨q, hq⟩ := hex
        have hsum : (∑ p : Fin X × Fin M,
            (if h : m p = 1 then (if e ⟨p, h⟩ = j then (1 : ℕ) else 0) else 0)) = 1 := by
          rw [Finset.sum_eq_single q.1]
          · simp [q.2, hq]
          · intro p _ hp
            by_cases hmp : m p = 1
            · have hne : e ⟨p, hmp⟩ ≠ j := fun heq ↦
                hp (congrArg Subtype.val (e.injective (heq.trans hq.symm)))
              simp [hmp, hne]
            · simp [hmp]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsum]
        simp only [Nat.add_eq_left, ite_eq_left_iff, one_ne_zero, imp_false, Classical.not_not]
        exact ⟨q, hq⟩
      · have hsum : (∑ p : Fin X × Fin M,
            (if h : m p = 1 then (if e ⟨p, h⟩ = j then (1 : ℕ) else 0) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          by_cases hmp : m p = 1
          · have hne : e ⟨p, hmp⟩ ≠ j := fun heq ↦ hex ⟨⟨p, hmp⟩, heq⟩
            simp [hmp, hne]
          · simp [hmp]
        rw [hsum]
        simp [hex]⟩, by
    funext p
    simp only [mpdaActiveIndicator]
    rcases finTwo_cases (m p) with hp | hp <;> simp [hp]⟩

private lemma mpdaFiberOfEmbedding_toEmbedding {X Y M : ℕ} (m : Fin X × Fin M → Fin 2)
    (A : { A : FeasibleMPDAEvent X Y M // mpdaActiveIndicator A = m }) :
    mpdaFiberOfEmbedding m (mpdaFiberToEmbedding m A) = A := by
  apply Subtype.ext
  apply Subtype.ext
  ext1
  · funext i j τ
    cases j with
    | none =>
      have hm := congrFun A.2 (i, τ)
      simp only [mpdaActiveIndicator] at hm
      change (if m (i, τ) = 0 then (1 : Fin 2) else 0) = A.1.1.target i none τ
      rcases finTwo_cases (A.1.1.target i none τ) with h0 | h0
      · simp [h0] at hm
        simp [h0, ← hm]
      · simp [h0] at hm
        simp [h0, ← hm]
    | some j =>
      change (if h : m (i, τ) = 1 then
          (if mpdaFiberToEmbedding m A ⟨(i, τ), h⟩ = j then (1 : Fin 2) else 0) else 0) =
        A.1.1.target i (some j) τ
      simp only [mpdaFiberToEmbedding_apply]
      by_cases hmp : m (i, τ) = 1
      · simp only [hmp, ↓reduceDIte]
        by_cases hj' : mpdaAssignedMeas A.1 (congrFun A.2 (i, τ) ▸ hmp) = j
        · simp only [hj', ↓reduceIte]
          exact ((mpdaAssignedMeas_eq_iff A.1 _).mp hj').symm
        · simp only [hj', ↓reduceIte]
          rcases finTwo_cases (A.1.1.target i (some j) τ) with hv | hv
          · exact hv.symm
          · exact absurd ((mpdaAssignedMeas_eq_iff A.1 _).mpr hv) hj'
      · simp only [hmp, ↓reduceDIte]
        have hrow := mpda_row_sum_some A.1 i τ
        rw [congrFun A.2 (i, τ)] at hrow
        rcases finTwo_cases (m (i, τ)) with hm0 | hm1
        · rw [hm0] at hrow
          have hle := Finset.single_le_sum
            (f := fun j' : Fin Y ↦ (A.1.1.target i (some j') τ : ℕ))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          rcases finTwo_cases (A.1.1.target i (some j) τ) with hv | hv
          · exact hv.symm
          · simp [hv] at hle
            omega
        · exact absurd hm1 hmp
  · funext j
    have hcol := A.1.2.2 j
    rw [← Fintype.sum_prod_type'] at hcol
    change (if ∃ q : { p : Fin X × Fin M // m p = 1 }, mpdaFiberToEmbedding m A q = j then
        (0 : Fin 2) else 1) = A.1.1.clutter j
    simp only [mpdaFiberToEmbedding_apply]
    by_cases hex' : ∃ q : { p : Fin X × Fin M // m p = 1 },
        mpdaAssignedMeas A.1 (congrFun A.2 q.1 ▸ q.2) = j
    · simp only [hex', ↓reduceIte]
      rcases hex' with ⟨q, hq⟩
      have h1 := (mpdaAssignedMeas_eq_iff A.1 _).mp hq
      have hle := Finset.single_le_sum
        (f := fun p : Fin X × Fin M ↦ (A.1.1.target p.1 (some j) p.2 : ℕ))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ q.1)
      rcases finTwo_cases (A.1.1.clutter j) with hc | hc
      · exact hc.symm
      · simp only [hc, h1, Fin.val_one] at hle hcol
        omega
    · simp only [hex', ↓reduceIte]
      have hall0 : ∀ p : Fin X × Fin M, A.1.1.target p.1 (some j) p.2 = 0 := by
        intro p
        rcases finTwo_cases (A.1.1.target p.1 (some j) p.2) with hv | hv
        · exact hv
        · exfalso
          have hmp : m p = 1 := by
            have hrow := mpda_row_sum_some A.1 p.1 p.2
            rw [congrFun A.2 p] at hrow
            have hle := Finset.single_le_sum
              (f := fun j' : Fin Y ↦ (A.1.1.target p.1 (some j') p.2 : ℕ))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
            rcases finTwo_cases (m p) with hm0 | hm1
            · rw [hrow] at hle
              simp [hm0, hv] at hle
            · exact hm1
          exact hex' ⟨⟨p, hmp⟩, (mpdaAssignedMeas_eq_iff A.1 _).mpr hv⟩
      have hsum0 : (∑ p : Fin X × Fin M, (A.1.1.target p.1 (some j) p.2 : ℕ)) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by simp [hall0 p]
      rcases finTwo_cases (A.1.1.clutter j) with hc | hc
      · simp [hc, hsum0] at hcol
      · exact hc.symm

private lemma mpdaFiberToEmbedding_ofEmbedding {X Y M : ℕ} (m : Fin X × Fin M → Fin 2)
    (e : { p : Fin X × Fin M // m p = 1 } ↪ Fin Y) :
    mpdaFiberToEmbedding m (mpdaFiberOfEmbedding m e) = e := by
  apply Function.Embedding.ext
  intro q
  rw [mpdaFiberToEmbedding_apply, mpdaFiberOfEmbedding, mpdaAssignedMeas_eq_iff]
  simp only [q.2, ↓reduceDIte, ↓reduceIte]

private noncomputable def mpdaFiberEquivEmbedding {X Y M : ℕ} (m : Fin X × Fin M → Fin 2) :
    { A : FeasibleMPDAEvent X Y M // mpdaActiveIndicator A = m } ≃
      ({ p : Fin X × Fin M // m p = 1 } ↪ Fin Y) where
  toFun := mpdaFiberToEmbedding m
  invFun := mpdaFiberOfEmbedding m
  left_inv := mpdaFiberOfEmbedding_toEmbedding m
  right_inv := mpdaFiberToEmbedding_ofEmbedding m

/-- Exact cardinality of the feasible MPDA association-event space (Eq. (21)):
$$|\mathcal{A}_k^{\mathrm{MPDA}}| =
  \sum_{\substack{m_{i,\tau} \in \{0, 1\} \\ \sum_{i,\tau} m_{i,\tau} \le \mathfrak{Y}_k}}
  \frac{\mathfrak{Y}_k!}{(\mathfrak{Y}_k - \sum_{i,\tau} m_{i,\tau})!}.$$ -/
theorem card_feasibleMPDAEvent_eq (X Y M : ℕ) :
    Fintype.card (FeasibleMPDAEvent X Y M) =
      ∑ m ∈ (Finset.univ.filter fun m : Fin X × Fin M → Fin 2 ↦
          (∑ p, (m p : ℕ)) ≤ Y),
        Nat.factorial Y / Nat.factorial (Y - ∑ p, (m p : ℕ)) := by
  let Mset := Finset.univ.filter fun m : Fin X × Fin M → Fin 2 ↦ (∑ p, (m p : ℕ)) ≤ Y
  have hmap : ∀ A : FeasibleMPDAEvent X Y M, mpdaActiveIndicator A ∈ Mset := by
    intro A
    simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [sum_finTwo_eq_card_filter]
    have hcard : Fintype.card { p : Fin X × Fin M // mpdaActiveIndicator A p = 1 } ≤ Y := by
      have hinj := (mpdaFiberEquivEmbedding (mpdaActiveIndicator A) ⟨A, rfl⟩).injective
      simpa using Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_subtype] using hcard
  rw [card_fiberwise_subset mpdaActiveIndicator Mset hmap]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  rw [Fintype.card_congr (mpdaFiberEquivEmbedding m), Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_subtype, ← sum_finTwo_eq_card_filter,
    Nat.descFactorial_eq_div hm]

end MPDAEventCardinality

section CoincidenceAndSeparation

/-- In the degenerate single-path, single-measurement-per-target regime ($M = 1, l^{\max} = 1$),
feasible EOT events and feasible MPDA events are in canonical bijection. -/
@[expose, nolint defsWithUnderscore]
def feasibleEOTEventEquivMPDAOne (X Y : ℕ) :
    FeasibleEOTEvent X Y 1 ≃ FeasibleMPDAEvent X Y 1 where
  toFun B :=
    ⟨{ target := fun i j _ ↦ match j with
          | none => if (∑ j' : Fin Y, (B.1.assoc i j' : ℕ)) = 0 then 1 else 0
          | some j' => B.1.assoc i j'
       clutter := fun j ↦ if (∑ i' : Fin X, (B.1.assoc i' j : ℕ)) = 0 then 1 else 0 }, by
      rw [isFeasibleMPDAEvent_iff]
      refine ⟨fun i τ ↦ ?_, fun j ↦ ?_⟩
      · fin_cases τ
        rw [Fintype.sum_option]
        have hrow : (∑ j' : Fin Y, (B.1.assoc i j' : ℕ)) ≤ 1 := B.2.1 i
        dsimp only
        split_ifs with hz <;> omega
      · simp only [Fin.sum_univ_one]
        have hcol : (∑ i' : Fin X, (B.1.assoc i' j : ℕ)) ≤ 1 := B.2.2 j
        split_ifs with hz <;> omega⟩
  invFun A :=
    ⟨⟨fun i j ↦ A.1.target i (some j) 0⟩, by
      rw [isFeasibleEOTEvent_iff]
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hrow : (A.1.target i none 0 : ℕ) + ∑ j : Fin Y, (A.1.target i (some j) 0 : ℕ) = 1 := by
          simpa [Fintype.sum_option] using A.2.1 i 0
        change (∑ j : Fin Y, (A.1.target i (some j) 0 : ℕ)) ≤ 1
        omega
      · have hcol : (∑ i : Fin X, (A.1.target i (some j) 0 : ℕ)) + (A.1.clutter j : ℕ) = 1 := by
          simpa using A.2.2 j
        change (∑ i : Fin X, (A.1.target i (some j) 0 : ℕ)) ≤ 1
        omega⟩
  left_inv B := by
    ext i j
    rfl
  right_inv A := by
    apply Subtype.ext
    ext1
    · funext i j τ
      fin_cases τ
      cases j with
      | none =>
        have hrow : (A.1.target i none 0 : ℕ) + ∑ j : Fin Y, (A.1.target i (some j) 0 : ℕ) = 1 := by
          simpa [Fintype.sum_option] using A.2.1 i 0
        rcases finTwo_cases (A.1.target i none 0) with h0 | h0
        · simp [h0] at hrow; simp [h0, hrow]
        · simp [h0] at hrow; simp [h0, hrow]
      | some j => rfl
    · funext j
      have hcol : (∑ i : Fin X, (A.1.target i (some j) 0 : ℕ)) + (A.1.clutter j : ℕ) = 1 := by
        simpa using A.2.2 j
      rcases finTwo_cases (A.1.clutter j) with hc | hc
      · simp [hc] at hcol; simp [hc, hcol]
      · simp [hc] at hcol; simp [hc, hcol]

/-- Degenerate coincidence: when $\mathfrak{M}_k = 1$ and $l^{\max} = 1$,
$|\mathcal{A}_k^{\mathrm{EOT}}| = |\mathcal{A}_k^{\mathrm{MPDA}}|$. -/
theorem card_feasibleEOTEvent_one_eq_mpda_one (X Y : ℕ) :
    Fintype.card (FeasibleEOTEvent X Y 1) = Fintype.card (FeasibleMPDAEvent X Y 1) :=
  Fintype.card_congr (feasibleEOTEventEquivMPDAOne X Y)

/-- Concrete separation example: for $\mathfrak{X}_k = 2, \mathfrak{Y}_k = 2, l^{\max} = 2$,
$|\mathcal{A}_k^{\mathrm{EOT}}| = 9$. -/
theorem card_feasibleEOTEvent_two_two_two :
    Fintype.card (FeasibleEOTEvent 2 2 2) = 9 := by
  rw [card_feasibleEOTEvent_eq]
  decide

/-- Concrete separation example: for $\mathfrak{X}_k = 2, \mathfrak{Y}_k = 2, \mathfrak{M}_k = 2$,
$|\mathcal{A}_k^{\mathrm{MPDA}}| = 21$. -/
theorem card_feasibleMPDAEvent_two_two_two :
    Fintype.card (FeasibleMPDAEvent 2 2 2) = 21 := by
  rw [card_feasibleMPDAEvent_eq]
  decide

/-- Strict separation of event-space cardinalities at $(2, 2, 2, 2)$: $9 \neq 21$. -/
theorem card_feasibleEOTEvent_two_two_two_ne_mpda :
    Fintype.card (FeasibleEOTEvent 2 2 2) ≠ Fintype.card (FeasibleMPDAEvent 2 2 2) := by
  rw [card_feasibleEOTEvent_two_two_two, card_feasibleMPDAEvent_two_two_two]
  decide

end CoincidenceAndSeparation

section VirtualPathsAndNonSeparability

/-- Natural projection from feasible MPDA events with $l^{\max}$ virtual paths to feasible EOT
events with capacity $l^{\max}$: $a_k^{i,j} = 1$ iff target $i$ receives measurement $j$ on some
path $\tau \in [l^{\max}]$. -/
@[expose, nolint defsWithUnderscore]
def mpdaToEOTEvent {X Y lMax : ℕ} (A : FeasibleMPDAEvent X Y lMax) :
    FeasibleEOTEvent X Y lMax where
  val := ⟨fun i j ↦ if ∃ τ : Fin lMax, A.1.target i (some j) τ = 1 then 1 else 0⟩
  property := by
    have hle_sum : ∀ i j,
        (if ∃ τ : Fin lMax, A.1.target i (some j) τ = 1 then (1 : ℕ) else 0) ≤
          ∑ τ : Fin lMax, (A.1.target i (some j) τ : ℕ) := by
      intro i j
      split_ifs with hex
      · rcases hex with ⟨τ, hτ⟩
        have h1 := Finset.single_le_sum
          (f := fun τ' : Fin lMax ↦ (A.1.target i (some j) τ' : ℕ))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ τ)
        omega
      · exact Nat.zero_le _
    rw [isFeasibleEOTEvent_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [apply_ite Fin.val, Fin.val_one, Fin.val_zero]
      calc
        (∑ j : Fin Y,
            if ∃ τ : Fin lMax, A.1.target i (some j) τ = 1 then (1 : ℕ) else 0)
          ≤ ∑ j : Fin Y, ∑ τ : Fin lMax, (A.1.target i (some j) τ : ℕ) :=
            Finset.sum_le_sum fun j _ ↦ hle_sum i j
        _ = ∑ τ : Fin lMax, ∑ j : Fin Y, (A.1.target i (some j) τ : ℕ) := Finset.sum_comm
        _ ≤ ∑ _τ : Fin lMax, 1 := by
            refine Finset.sum_le_sum fun τ _ ↦ ?_
            have hrow := A.2.1 i τ
            rw [Fintype.sum_option] at hrow
            omega
        _ = lMax := by simp
    · simp only [apply_ite Fin.val, Fin.val_one, Fin.val_zero]
      calc
        (∑ i : Fin X,
            if ∃ τ : Fin lMax, A.1.target i (some j) τ = 1 then (1 : ℕ) else 0)
          ≤ ∑ i : Fin X, ∑ τ : Fin lMax, (A.1.target i (some j) τ : ℕ) :=
            Finset.sum_le_sum fun i _ ↦ hle_sum i j
        _ ≤ 1 := by
            have hcol := A.2.2 j
            omega

/-- Evaluation of `mpdaToEOTEvent`. -/
@[simp]
lemma mpdaToEOTEvent_assoc {X Y lMax : ℕ} (A : FeasibleMPDAEvent X Y lMax)
    (i : Fin X) (j : Fin Y) :
    (mpdaToEOTEvent A).1.assoc i j =
      if ∃ τ : Fin lMax, A.1.target i (some j) τ = 1 then 1 else 0 :=
  rfl

/-- Path-permutation witness for $X = 1, Y = 2, M = 2$: path $0$ receives measurement $0$ and
path $1$ receives measurement $1$. -/
@[expose, nolint defsWithUnderscore]
def mpdaPathOrder01 : FeasibleMPDAEvent 1 2 2 where
  val :=
    { target := fun _ j τ ↦ match j with
        | none => 0
        | some j => if τ = j then 1 else 0
      clutter := fun _ ↦ 0 }
  property := by
    rw [isFeasibleMPDAEvent_iff]
    refine ⟨fun i τ ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i; fin_cases τ <;> decide
    · fin_cases j <;> decide

/-- Path-permutation witness for $X = 1, Y = 2, M = 2$: path $0$ receives measurement $1$ and
path $1$ receives measurement $0$. -/
@[expose, nolint defsWithUnderscore]
def mpdaPathOrder10 : FeasibleMPDAEvent 1 2 2 where
  val :=
    { target := fun _ j τ ↦ match j with
        | none => 0
        | some j => if τ ≠ j then 1 else 0
      clutter := fun _ ↦ 0 }
  property := by
    rw [isFeasibleMPDAEvent_iff]
    refine ⟨fun i τ ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i; fin_cases τ <;> decide
    · fin_cases j <;> decide

/-- Assigning the same two measurements to paths $(0, 1)$ versus $(1, 0)$ yields two distinct
MPDA events that project to the exact same EOT event. -/
theorem mpda_path_permutation_distinct_witness :
    mpdaPathOrder01 ≠ mpdaPathOrder10 ∧
      mpdaToEOTEvent mpdaPathOrder01 = mpdaToEOTEvent mpdaPathOrder10 := by
  refine ⟨?_, ?_⟩
  · intro h
    have hval := congrArg (fun A : FeasibleMPDAEvent 1 2 2 ↦ A.1.target 0 (some 0) 0) h
    simp [mpdaPathOrder01, mpdaPathOrder10] at hval
  · ext i j
    fin_cases i; fin_cases j <;> decide

private noncomputable def mpdaAssignedPath {X Y lMax : ℕ} (A : FeasibleMPDAEvent X Y lMax)
    {i : Fin X} {j : Fin Y} (hj : (mpdaToEOTEvent A).1.assoc i j = 1) : Fin lMax :=
  Classical.choose (p := fun τ : Fin lMax ↦ A.1.target i (some j) τ = 1) (by
    simp only [mpdaToEOTEvent_assoc] at hj
    by_contra hnot
    simp [hnot] at hj)

private lemma mpdaAssignedPath_spec {X Y lMax : ℕ} (A : FeasibleMPDAEvent X Y lMax)
    {i : Fin X} {j : Fin Y} (hj : (mpdaToEOTEvent A).1.assoc i j = 1) :
    A.1.target i (some j) (mpdaAssignedPath A hj) = 1 :=
  Classical.choose_spec (p := fun τ : Fin lMax ↦ A.1.target i (some j) τ = 1) _

private lemma mpdaAssignedPath_eq_iff {X Y lMax : ℕ} (A : FeasibleMPDAEvent X Y lMax)
    {i : Fin X} {j : Fin Y} (hj : (mpdaToEOTEvent A).1.assoc i j = 1) {τ : Fin lMax} :
    mpdaAssignedPath A hj = τ ↔ A.1.target i (some j) τ = 1 := by
  constructor
  · rintro rfl; exact mpdaAssignedPath_spec A hj
  · intro hτ
    have hcol := mpda_col_sum_le_one A j
    rw [sum_finTwo_eq_card_filter] at hcol
    have hcard := Finset.card_le_one.mp hcol
    have hp := hcard
      (i, mpdaAssignedPath A hj)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mpdaAssignedPath_spec A hj⟩)
      (i, τ)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩)
    exact congrArg Prod.snd hp

private noncomputable def mpdaFiberOverEOTToFun {X Y lMax : ℕ} (B : FeasibleEOTEvent X Y lMax)
    (A : { A : FeasibleMPDAEvent X Y lMax // mpdaToEOTEvent A = B })
    (i : Fin X) : { j : Fin Y // B.1.assoc i j = 1 } ↪ Fin lMax :=
  ⟨fun j ↦ mpdaAssignedPath A.1 (by rw [A.2]; exact j.2), by
    intro j₁ j₂ h
    dsimp only at h
    have h1 := mpdaAssignedPath_spec A.1 (by rw [A.2]; exact j₁.2)
    have h2 := mpdaAssignedPath_spec A.1 (by rw [A.2]; exact j₂.2)
    rw [h] at h1
    have hrow := mpda_row_sum_some A.1 i (mpdaAssignedPath A.1 (by rw [A.2]; exact j₂.2))
    have hle1 : (mpdaActiveIndicator A.1 (i, mpdaAssignedPath A.1 (by rw [A.2]; exact j₂.2)) :
        ℕ) ≤ 1 :=
      Nat.le_of_lt_succ (mpdaActiveIndicator A.1 _).2
    rw [sum_finTwo_eq_card_filter] at hrow
    have hcard := Finset.card_le_one.mp (hrow ▸ hle1)
    exact Subtype.ext (hcard
      j₁.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      j₂.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))⟩

private lemma mpdaFiberOverEOTToFun_apply {X Y lMax : ℕ} (B : FeasibleEOTEvent X Y lMax)
    (A : { A : FeasibleMPDAEvent X Y lMax // mpdaToEOTEvent A = B })
    (i : Fin X) (j : { j : Fin Y // B.1.assoc i j = 1 }) :
    mpdaFiberOverEOTToFun B A i j = mpdaAssignedPath A.1 (by rw [A.2]; exact j.2) :=
  rfl

private def mpdaFiberOverEOTInvFun {X Y lMax : ℕ} (B : FeasibleEOTEvent X Y lMax)
    (ψ : ∀ i : Fin X, { j : Fin Y // B.1.assoc i j = 1 } ↪ Fin lMax) :
    { A : FeasibleMPDAEvent X Y lMax // mpdaToEOTEvent A = B } :=
  ⟨⟨{ target := fun i j τ ↦ match j with
        | none => if ∃ u : { j : Fin Y // B.1.assoc i j = 1 }, ψ i u = τ then 0 else 1
        | some j => if hj : B.1.assoc i j = 1 then (if ψ i ⟨j, hj⟩ = τ then 1 else 0) else 0
      clutter := fun j ↦ if ∃ i : Fin X, B.1.assoc i j = 1 then 0 else 1 }, by
    rw [isFeasibleMPDAEvent_iff]
    refine ⟨fun i τ ↦ ?_, fun j ↦ ?_⟩
    · rw [Fintype.sum_option]
      simp only [apply_dite Fin.val, apply_ite Fin.val, Fin.val_one, Fin.val_zero]
      by_cases hex : ∃ u : { j : Fin Y // B.1.assoc i j = 1 }, ψ i u = τ
      · obtain ⟨u, hu⟩ := hex
        have hsum : (∑ j : Fin Y,
            (if hj : B.1.assoc i j = 1 then
              (if ψ i ⟨j, hj⟩ = τ then (1 : ℕ) else 0) else 0)) = 1 := by
          rw [Finset.sum_eq_single u.1]
          · simp [u.2, hu]
          · intro j _ hjne
            by_cases hbj : B.1.assoc i j = 1
            · have hne : ψ i ⟨j, hbj⟩ ≠ τ := fun heq ↦
                hjne (congrArg Subtype.val ((ψ i).injective (heq.trans hu.symm)))
              simp [hbj, hne]
            · simp [hbj]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsum]
        simp only [Nat.add_eq_right, ite_eq_left_iff, one_ne_zero, imp_false, Classical.not_not]
        exact ⟨u, hu⟩
      · have hsum : (∑ j : Fin Y,
            (if hj : B.1.assoc i j = 1 then
              (if ψ i ⟨j, hj⟩ = τ then (1 : ℕ) else 0) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hbj : B.1.assoc i j = 1
          · have hne : ψ i ⟨j, hbj⟩ ≠ τ := fun heq ↦ hex ⟨⟨j, hbj⟩, heq⟩
            simp [hbj, hne]
          · simp [hbj]
        rw [hsum]
        simp [hex]
    · simp only [apply_dite Fin.val, apply_ite Fin.val, Fin.val_one, Fin.val_zero]
      by_cases hex : ∃ i : Fin X, B.1.assoc i j = 1
      · obtain ⟨i₀, hi₀⟩ := hex
        have hcolB := B.2.2 j
        rw [sum_finTwo_eq_card_filter] at hcolB
        have hcardB := Finset.card_le_one.mp hcolB
        have hsum : (∑ i : Fin X, ∑ τ : Fin lMax,
            (if hj : B.1.assoc i j = 1 then
              (if ψ i ⟨j, hj⟩ = τ then (1 : ℕ) else 0) else 0)) = 1 := by
          rw [Finset.sum_eq_single i₀]
          · simp [hi₀]
          · intro i _ hine
            have hbi : B.1.assoc i j ≠ 1 := fun hbi ↦ hine
              (hcardB i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi⟩)
                i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩))
            simp [hbi]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsum]
        simp only [Nat.add_eq_left, ite_eq_left_iff, one_ne_zero, imp_false, Classical.not_not]
        exact ⟨i₀, hi₀⟩
      · have hsum : (∑ i : Fin X, ∑ τ : Fin lMax,
            (if hj : B.1.assoc i j = 1 then
              (if ψ i ⟨j, hj⟩ = τ then (1 : ℕ) else 0) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hbi : B.1.assoc i j ≠ 1 := fun hbi ↦ hex ⟨i, hbi⟩
          simp [hbi]
        rw [hsum]
        simp [hex]⟩, by
    ext i j
    simp only [mpdaToEOTEvent_assoc]
    rcases finTwo_cases (B.1.assoc i j) with hb0 | hb1
    · simp [hb0]
    · have hex : ∃ τ : Fin lMax,
          (if hj : B.1.assoc i j = 1 then
            (if ψ i ⟨j, hj⟩ = τ then (1 : Fin 2) else 0) else 0) = 1 :=
        ⟨ψ i ⟨j, hb1⟩, by simp [hb1]⟩
      simp [hb1]⟩

private lemma mpdaFiberOverEOTInvFun_toFun {X Y lMax : ℕ} (B : FeasibleEOTEvent X Y lMax)
    (A : { A : FeasibleMPDAEvent X Y lMax // mpdaToEOTEvent A = B }) :
    mpdaFiberOverEOTInvFun B (mpdaFiberOverEOTToFun B A) = A := by
  apply Subtype.ext
  apply Subtype.ext
  ext1
  · funext i j τ
    cases j with
    | none =>
      change (if ∃ u : { j : Fin Y // B.1.assoc i j = 1 },
          mpdaFiberOverEOTToFun B A i u = τ then (0 : Fin 2) else 1) = A.1.1.target i none τ
      simp only [mpdaFiberOverEOTToFun_apply]
      by_cases hex' : ∃ u : { j : Fin Y // B.1.assoc i j = 1 },
          mpdaAssignedPath A.1 (by rw [A.2]; exact u.2) = τ
      · simp only [hex', ↓reduceIte]
        rcases hex' with ⟨u, hu⟩
        have h1 := (mpdaAssignedPath_eq_iff A.1 _).mp hu
        have hrow := A.1.2.1 i τ
        rw [Fintype.sum_option] at hrow
        have hle := Finset.single_le_sum
          (f := fun j' : Fin Y ↦ (A.1.1.target i (some j') τ : ℕ))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u.1)
        rcases finTwo_cases (A.1.1.target i none τ) with h0 | h0
        · exact h0.symm
        · rw [h0] at hrow
          simp only [Fin.val_one] at hrow hle
          omega
      · simp only [hex', ↓reduceIte]
        have hall0 : ∀ j : Fin Y, A.1.1.target i (some j) τ = 0 := by
          intro j
          rcases finTwo_cases (A.1.1.target i (some j) τ) with hv | hv
          · exact hv
          · exfalso
            have hbj : B.1.assoc i j = 1 := by
              rw [← A.2]; simp only [mpdaToEOTEvent_assoc]
              exact ite_eq_left_iff.mpr fun hn ↦ absurd ⟨τ, hv⟩ hn
            exact hex' ⟨⟨j, hbj⟩, (mpdaAssignedPath_eq_iff A.1 _).mpr hv⟩
        have hrow := A.1.2.1 i τ
        rw [Fintype.sum_option] at hrow
        have hsum0 : (∑ j : Fin Y, (A.1.1.target i (some j) τ : ℕ)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [hall0 j]
        rcases finTwo_cases (A.1.1.target i none τ) with h0 | h0
        · simp [h0, hsum0] at hrow
        · exact h0.symm
    | some j =>
      change (if hj : B.1.assoc i j = 1 then
          (if mpdaFiberOverEOTToFun B A i ⟨j, hj⟩ = τ then (1 : Fin 2) else 0) else 0) =
        A.1.1.target i (some j) τ
      simp only [mpdaFiberOverEOTToFun_apply]
      by_cases hbj : B.1.assoc i j = 1
      · simp only [hbj, ↓reduceDIte]
        by_cases hτ' : mpdaAssignedPath A.1 (by rw [A.2]; exact hbj) = τ
        · simp only [hτ', ↓reduceIte]
          exact ((mpdaAssignedPath_eq_iff A.1 _).mp hτ').symm
        · simp only [hτ', ↓reduceIte]
          rcases finTwo_cases (A.1.1.target i (some j) τ) with hv | hv
          · exact hv.symm
          · exact absurd ((mpdaAssignedPath_eq_iff A.1 _).mpr hv) hτ'
      · simp only [hbj, ↓reduceDIte]
        rcases finTwo_cases (A.1.1.target i (some j) τ) with hv | hv
        · exact hv.symm
        · exfalso
          have hbj' : B.1.assoc i j = 1 := by
            rw [← A.2]; simp only [mpdaToEOTEvent_assoc]
            exact ite_eq_left_iff.mpr fun hn ↦ absurd ⟨τ, hv⟩ hn
          exact hbj hbj'
  · funext j
    have hcol := A.1.2.2 j
    rw [← Fintype.sum_prod_type'] at hcol
    change (if ∃ i : Fin X, B.1.assoc i j = 1 then (0 : Fin 2) else 1) = A.1.1.clutter j
    by_cases hex : ∃ i : Fin X, B.1.assoc i j = 1
    · simp only [hex, ↓reduceIte]
      rcases hex with ⟨i₀, hi₀⟩
      have h1 := mpdaAssignedPath_spec A.1 (by rw [A.2]; exact hi₀)
      have hle := Finset.single_le_sum
        (f := fun p : Fin X × Fin lMax ↦ (A.1.1.target p.1 (some j) p.2 : ℕ))
        (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (i₀, mpdaAssignedPath A.1 (by rw [A.2]; exact hi₀)))
      rcases finTwo_cases (A.1.1.clutter j) with hc | hc
      · exact hc.symm
      · simp only [hc, h1, Fin.val_one] at hle hcol
        omega
    · simp only [hex, ↓reduceIte]
      have hall0 : ∀ p : Fin X × Fin lMax, A.1.1.target p.1 (some j) p.2 = 0 := by
        intro p
        rcases finTwo_cases (A.1.1.target p.1 (some j) p.2) with hv | hv
        · exact hv
        · exfalso
          have hbp : B.1.assoc p.1 j = 1 := by
            rw [← A.2]; simp only [mpdaToEOTEvent_assoc]
            exact ite_eq_left_iff.mpr fun hn ↦ absurd ⟨p.2, hv⟩ hn
          exact hex ⟨p.1, hbp⟩
      have hsum0 : (∑ p : Fin X × Fin lMax, (A.1.1.target p.1 (some j) p.2 : ℕ)) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by simp [hall0 p]
      rcases finTwo_cases (A.1.1.clutter j) with hc | hc
      · simp [hc, hsum0] at hcol
      · exact hc.symm

private lemma mpdaFiberOverEOTToFun_invFun {X Y lMax : ℕ} (B : FeasibleEOTEvent X Y lMax)
    (ψ : ∀ i : Fin X, { j : Fin Y // B.1.assoc i j = 1 } ↪ Fin lMax) :
    mpdaFiberOverEOTToFun B (mpdaFiberOverEOTInvFun B ψ) = ψ := by
  funext i
  apply Function.Embedding.ext
  intro u
  rw [mpdaFiberOverEOTToFun_apply, mpdaFiberOverEOTInvFun, mpdaAssignedPath_eq_iff]
  simp only [u.2, ↓reduceDIte, ↓reduceIte]

private noncomputable def mpdaFiberOverEOTEquiv {X Y lMax : ℕ} (B : FeasibleEOTEvent X Y lMax) :
    { A : FeasibleMPDAEvent X Y lMax // mpdaToEOTEvent A = B } ≃
      ∀ i : Fin X, { j : Fin Y // B.1.assoc i j = 1 } ↪ Fin lMax where
  toFun := mpdaFiberOverEOTToFun B
  invFun := mpdaFiberOverEOTInvFun B
  left_inv := mpdaFiberOverEOTInvFun_toFun B
  right_inv := mpdaFiberOverEOTToFun_invFun B

/-- Surjectivity of `mpdaToEOTEvent`: every feasible EOT event lifts to a feasible MPDA event
with $l^{\max}$ virtual paths. -/
theorem mpdaToEOTEvent_surjective (X Y lMax : ℕ) :
    Function.Surjective (@mpdaToEOTEvent X Y lMax) := by
  intro B
  have hemb : ∀ i : Fin X, { j : Fin Y // B.1.assoc i j = 1 } ↪ Fin lMax := by
    intro i
    have hcard : Fintype.card { j : Fin Y // B.1.assoc i j = 1 } ≤ lMax := by
      rw [Fintype.card_subtype, ← sum_finTwo_eq_card_filter]
      exact B.2.1 i
    exact (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard)
  let A := (mpdaFiberOverEOTEquiv B).symm hemb
  exact ⟨A.1, A.2⟩

/-- Virtual-path over-counting: each feasible EOT event $B$ in which target $i$ receives $m_i$
measurements is represented by $\prod_{i=1}^{\mathfrak{X}_k} \frac{l^{\max}!}{(l^{\max} - m_i)!}$
distinct labeled virtual-path assignments in $\mathcal{A}_k^{\mathrm{MPDA}}$. -/
theorem card_mpdaToEOTEvent_fiber {X Y lMax : ℕ} (B : FeasibleEOTEvent X Y lMax) :
    Fintype.card { A : FeasibleMPDAEvent X Y lMax // mpdaToEOTEvent A = B } =
      ∏ i : Fin X,
        Nat.factorial lMax / Nat.factorial (lMax - ∑ j : Fin Y, (B.1.assoc i j : ℕ)) := by
  rw [Fintype.card_congr (mpdaFiberOverEOTEquiv B), Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype,
    ← sum_finTwo_eq_card_filter, Nat.descFactorial_eq_div (B.2.1 i)]

/-- Slot-prior compensation (Eq. (22)): multiplying the virtual-path over-counting
factor $\frac{l^{\max}!}{(l^{\max} - m_i)!}$ by the slot-compensated prior
$\frac{(l^{\max} - m_i)!}{l^{\max}!} m_i!\,p$ recovers the target-wise counting weight $m_i!\,p$. -/
theorem eot_slotPrior_compensation {lMax m : ℕ} (hm : m ≤ lMax) (p : ℝ) :
    ((Nat.descFactorial lMax m : ℝ) *
        (((Nat.factorial (lMax - m) : ℝ) / (Nat.factorial lMax : ℝ)) *
          (Nat.factorial m : ℝ) * p)) =
      (Nat.factorial m : ℝ) * p := by
  have hfac : ((Nat.factorial (lMax - m) : ℝ) * (Nat.descFactorial lMax m : ℝ)) =
      (Nat.factorial lMax : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hm
  have hne : (Nat.factorial lMax : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero lMax)
  calc
    ((Nat.descFactorial lMax m : ℝ) *
        (((Nat.factorial (lMax - m) : ℝ) / (Nat.factorial lMax : ℝ)) *
          (Nat.factorial m : ℝ) * p))
      = (((Nat.factorial (lMax - m) : ℝ) * (Nat.descFactorial lMax m : ℝ)) /
          (Nat.factorial lMax : ℝ)) * ((Nat.factorial m : ℝ) * p) := by ring
    _ = ((Nat.factorial lMax : ℝ) / (Nat.factorial lMax : ℝ)) *
          ((Nat.factorial m : ℝ) * p) := by rw [hfac]
    _ = (Nat.factorial m : ℝ) * p := by rw [div_self hne, one_mul]

/-- Poisson slot-prior specialization (Eq. (23)): substituting the Poisson
count distribution $p(m_i \mid x_{i,k}) = e^{-\gamma_i}\gamma_i^{m_i} / m_i!$ cancels $m_i!$,
leaving the residual non-separable factor $(l^{\max} - m_i)! / l^{\max}!$. -/
theorem eot_poissonSlotComp3 (lMax m : ℕ) (γ : ℝ) :
    (((Nat.factorial (lMax - m) : ℝ) / (Nat.factorial lMax : ℝ)) *
        (Nat.factorial m : ℝ) * (Real.exp (-γ) * γ ^ m / (Nat.factorial m : ℝ))) =
      ((Nat.factorial (lMax - m) : ℝ) / (Nat.factorial lMax : ℝ)) *
        Real.exp (-γ) * γ ^ m := by
  have hne : (Nat.factorial m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hne]

/-- Target-wise virtual-path counting weight $(l^{\max} - m_i)!\,m_i!$ appearing in the
slot-prior compensation factor (Eq. (22)). -/
@[expose, nolint defsWithUnderscore]
def eotCountingWeight (lMax m : ℕ) : ℝ :=
  ((Nat.factorial (lMax - m) * Nat.factorial m : ℕ) : ℝ)

/-- Unfolding formula for `eotCountingWeight`. -/
lemma eotCountingWeight_def (lMax m : ℕ) :
    eotCountingWeight lMax m = ((Nat.factorial (lMax - m) * Nat.factorial m : ℕ) : ℝ) :=
  rfl

/-- Non-separability across virtual paths: for every $l^{\max} \ge 2$, the target-wise counting
weight $(l^{\max} - m_i)!\,m_i!$ with $m_i = \sum_{\tau=1}^{l^{\max}} u_\tau$ cannot be factored
as a product $\prod_{\tau=1}^{l^{\max}} f_\tau(u_\tau)$ of per-path functions. -/
theorem eot_countingWeight_not_separable {lMax : ℕ} (hl : 2 ≤ lMax) :
    ¬ ∃ f : Fin lMax → Fin 2 → ℝ,
      ∀ u : Fin lMax → Fin 2,
        eotCountingWeight lMax (∑ τ : Fin lMax, (u τ : ℕ)) = ∏ τ : Fin lMax, f τ (u τ) := by
  rintro ⟨f, hf⟩
  let τ₀ : Fin lMax := ⟨0, by omega⟩
  let τ₁ : Fin lMax := ⟨1, by omega⟩
  have hτ : τ₀ ≠ τ₁ := by
    intro h
    have := congrArg Fin.val h
    simp [τ₀, τ₁] at this
  let u00 : Fin lMax → Fin 2 := fun _ ↦ 0
  let u10 : Fin lMax → Fin 2 := fun τ ↦ if τ = τ₀ then 1 else 0
  let u01 : Fin lMax → Fin 2 := fun τ ↦ if τ = τ₁ then 1 else 0
  let u11 : Fin lMax → Fin 2 := fun τ ↦ if τ = τ₀ ∨ τ = τ₁ then 1 else 0
  have hsum00 : (∑ τ : Fin lMax, (u00 τ : ℕ)) = 0 := by simp [u00]
  have hsum10 : (∑ τ : Fin lMax, (u10 τ : ℕ)) = 1 := by
    simp [u10, apply_ite Fin.val]
  have hsum01 : (∑ τ : Fin lMax, (u01 τ : ℕ)) = 1 := by
    simp [u01, apply_ite Fin.val]
  have hsum11 : (∑ τ : Fin lMax, (u11 τ : ℕ)) = 2 := by
    have hsplit : ∀ τ : Fin lMax,
        (u11 τ : ℕ) = (if τ = τ₀ then 1 else 0) + (if τ = τ₁ then 1 else 0) := by
      intro τ
      by_cases h0 : τ = τ₀
      · simp [u11, h0, hτ]
      · by_cases h1 : τ = τ₁
        · simp [u11, h1, hτ.symm]
        · simp [u11, h0, h1]
    simp_rw [hsplit, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  have hprod :
      (∏ τ : Fin lMax, f τ (u00 τ)) * (∏ τ : Fin lMax, f τ (u11 τ)) =
        (∏ τ : Fin lMax, f τ (u10 τ)) * (∏ τ : Fin lMax, f τ (u01 τ)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    by_cases h0 : τ = τ₀
    · simp [u00, u10, u01, u11, h0, hτ, mul_comm]
    · by_cases h1 : τ = τ₁
      · simp [u00, u10, u01, u11, h1, hτ.symm]
      · simp [u00, u10, u01, u11, h0, h1]
  have hw := hprod
  rw [← hf u00, ← hf u11, ← hf u10, ← hf u01, hsum00, hsum11, hsum10, hsum01] at hw
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  simp only [eotCountingWeight_def, Nat.sub_zero, Nat.add_sub_cancel_left,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, mul_one, Nat.cast_mul,
    Nat.cast_ofNat] at hw
  have hk1 : 2 + k - 1 = k + 1 := by omega
  have h2k : 2 + k = (k + 1) + 1 := by omega
  rw [hk1, h2k, Nat.factorial_succ (k + 1), Nat.factorial_succ k] at hw
  push_cast at hw
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith [sq_pos_of_pos hfac_pos]

end VirtualPathsAndNonSeparability

end Papers.arxiv_2607_08521
