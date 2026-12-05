module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Jie Wang, "Note on unique
   representation bases", arXiv:2602.07743, https://arxiv.org/abs/2602.07743, DOI:
   https://doi.org/10.1016/j.disc.2026.115243. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07743.Defs

import Papers.arxiv_2602_07743.SidonGapped

/-!
# Even and Odd Inductive Extension Steps for Unique Representation Bases

This module formalizes the two finite inductive extension steps from Section 2 of Yuchen Ding and
Jie Wang, *Note on unique representation bases*
(`Ding-Wang-unique-basis.tex`, `arXiv:2602.07743`, lines 296–383):

1. **Even inductive step** (`insertRepPair`, `exists_min_abs_zero_repCount`,
   `exists_even_basis_step`): given a finite additive Sidon set $A \subset \mathbb{Z}$
   avoiding $0$ with $r_A(n) = 1$ for all $|n| < h$, choosing an integer $m$ of minimal absolute
   value with $r_A(m) = 0$ and adjoining $\{-b, b + m\}$ (where $b = 4 \max_{a \in A} |a| + |m|$),
   followed if needed by adjoining $\{-\widetilde{b}, \widetilde{b} - m\}$ (where
   $\widetilde{b} = 4b + 5|m|$), yields a finite additive Sidon extension $A' \supseteq A$ avoiding
   $0$ and satisfying $r_{A'}(n) = 1$ for all $|n| \le h$.
2. **Odd inductive step** (`exists_odd_basis_step`): given a nonempty finite additive Sidon
   set $A \subset \mathbb{Z}$ avoiding $0$, a bound $x \in \mathbb{N}$, and $0 < \varepsilon < 1$,
   selecting a sufficiently large prime $p$ and removing at most $16 (\max_{a \in A} |a|)^2$ bad
   elements from the gapped Sidon set of `exists_isAddSidon_gapped_subset_ge` produces a
   finite additive Sidon extension $A' \supseteq A$ avoiding $0$ and $x' = p^2 > x$ satisfying
   $A'(-x', x') \ge (1 - \varepsilon)\sqrt{x'}$.

All declarations live inside `namespace Papers.arxiv_2602_07743`.

## Main declarations

* `insertRepPair`, `insertRepPair_def`, `mem_insertRepPair_iff`, `subset_insertRepPair`,
  `zero_notMem_insertRepPair`, `isAddSidon_insertRepPair`, `repCount_insertRepPair_self`,
  `natAbs_le_of_mem_insertRepPair`: two-element representation extension preserving the Sidon
  property.
* `exists_min_abs_zero_repCount`, `repCount_eq_one_of_subset_of_isAddSidon`,
  `exists_even_basis_step`: existence of minimal missing sum and the even inductive step.
* `exists_odd_basis_step`: dense gapped Sidon extension and the odd inductive step.
* `isAddSidon_even_basis_step_neg_one_one_witness`: explicit concrete check on
  `{-1, 1}` $\to$ `{-5, -1, 1, 6}` $\to$ `{-25, -5, -1, 1, 6, 24}`.

## Source correspondence

* `Ding-Wang-unique-basis.tex`, Section 2 (lines 296–315):
  `insertRepPair`, `exists_min_abs_zero_repCount`, `exists_even_basis_step`.
* `Ding-Wang-unique-basis.tex`, Section 2 (lines 317–383):
  `exists_odd_basis_step`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_07743

open Finset

/-! ### 1. Pair extension and even inductive step -/

section EvenStep

/-- Auxiliary two-element extension `S ∪ {-b, b + t}` inserting a pair summing to `t`. -/
def insertRepPair (S : Finset ℤ) (b : ℕ) (t : ℤ) : Finset ℤ :=
  insert (-(b : ℤ)) (insert ((b : ℤ) + t) S)

/-- Definitional unfolding of `insertRepPair`. -/
theorem insertRepPair_def (S : Finset ℤ) (b : ℕ) (t : ℤ) :
    insertRepPair S b t = insert (-(b : ℤ)) (insert ((b : ℤ) + t) S) :=
  rfl

/-- Membership characterization for `insertRepPair`. -/
@[simp, grind =]
theorem mem_insertRepPair_iff {S : Finset ℤ} {b : ℕ} {t x : ℤ} :
    x ∈ insertRepPair S b t ↔ x = -(b : ℤ) ∨ x = (b : ℤ) + t ∨ x ∈ S := by
  simp only [insertRepPair_def, Finset.mem_insert]

/-- Inclusion of the base finset into `insertRepPair`. -/
theorem subset_insertRepPair (S : Finset ℤ) (b : ℕ) (t : ℤ) : S ⊆ insertRepPair S b t :=
  fun _ hx ↦ mem_insertRepPair_iff.mpr (Or.inr (Or.inr hx))

private lemma forall_add_ne_of_repCount_eq_zero {S : Finset ℤ} {t : ℤ}
    (ht : repCount (S : Set ℤ) t = 0) : ∀ a ∈ S, ∀ c ∈ S, a + c ≠ t := by
  intro a ha c hc hsum
  have hle : 1 ≤ repCount (S : Set ℤ) t := by
    rw [one_le_repCount_iff]
    rcases le_total a c with hac | hca
    · exact ⟨a, ha, c, hc, hac, hsum⟩
    · exact ⟨c, hc, a, ha, hca, by rw [add_comm c a, hsum]⟩
  rw [ht] at hle
  simp at hle

/-- If `1 ≤ M`, `0 ∉ S`, and `4 * M + t.natAbs ≤ b`, then `0 ∉ insertRepPair S b t`. -/
theorem zero_notMem_insertRepPair {S : Finset ℤ} {M b : ℕ} {t : ℤ}
    (hM : 1 ≤ M) (hS_zero : (0 : ℤ) ∉ S) (hb : 4 * M + t.natAbs ≤ b) :
    (0 : ℤ) ∉ insertRepPair S b t := by
  rw [mem_insertRepPair_iff]
  rintro (h1 | h2 | h3)
  · omega
  · omega
  · exact hS_zero h3

/-- Under `∀ a ∈ S, a.natAbs ≤ M`, every element of `insertRepPair S b t` has
`natAbs ≤ b + t.natAbs` whenever `M ≤ b`. -/
theorem natAbs_le_of_mem_insertRepPair {S : Finset ℤ} {M b : ℕ} {t : ℤ}
    (hS_bnd : ∀ a ∈ S, a.natAbs ≤ M) (hMb : M ≤ b) :
    ∀ x ∈ insertRepPair S b t, x.natAbs ≤ b + t.natAbs := by
  intro x hx
  rcases mem_insertRepPair_iff.mp hx with rfl | rfl | hxS
  · simp
  · omega
  · exact (hS_bnd x hxS).trans (hMb.trans (Nat.le_add_right _ _))

private lemma insertRepPair_pair_cases {S : Finset ℤ} {M b : ℕ} {t x y : ℤ}
    (hM : 1 ≤ M) (hS_bnd : ∀ a ∈ S, a.natAbs ≤ M) (hb : 4 * M + t.natAbs ≤ b)
    (hx : x ∈ insertRepPair S b t) (hy : y ∈ insertRepPair S b t) (hxy : x ≤ y) :
    (x = -(b : ℤ) ∧ y = -(b : ℤ) ∧ x + y = -2 * (b : ℤ)) ∨
    (x = -(b : ℤ) ∧ y ∈ S ∧ -(b : ℤ) - M ≤ x + y ∧ x + y ≤ -(b : ℤ) + M) ∨
    (x ∈ S ∧ y ∈ S ∧ -2 * (M : ℤ) ≤ x + y ∧ x + y ≤ 2 * (M : ℤ)) ∨
    (x = -(b : ℤ) ∧ y = (b : ℤ) + t ∧ x + y = t) ∨
    (x ∈ S ∧ y = (b : ℤ) + t ∧ (b : ℤ) + t - M ≤ x + y ∧ x + y ≤ (b : ℤ) + t + M) ∨
    (x = (b : ℤ) + t ∧ y = (b : ℤ) + t ∧ x + y = 2 * ((b : ℤ) + t)) := by
  rcases mem_insertRepPair_iff.mp hx with rfl | rfl | hxS <;>
    rcases mem_insertRepPair_iff.mp hy with rfl | rfl | hyS
  · exact Or.inl ⟨rfl, rfl, by omega⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)))
  · have hyb := hS_bnd y hyS
    exact Or.inr (Or.inl ⟨rfl, hyS, by omega, by omega⟩)
  · omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega⟩))))
  · have hyb := hS_bnd y hyS
    omega
  · have hxb := hS_bnd x hxS
    omega
  · have hxb := hS_bnd x hxS
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxS, rfl, by omega, by omega⟩))))
  · have hxb := hS_bnd x hxS
    have hyb := hS_bnd y hyS
    exact Or.inr (Or.inr (Or.inl ⟨hxS, hyS, by omega, by omega⟩))

/-- Preserving the Sidon property under `insertRepPair` when `repCount (S : Set ℤ) t = 0`. -/
theorem isAddSidon_insertRepPair {S : Finset ℤ} {M b : ℕ} {t : ℤ}
    (hM : 1 ≤ M) (hS_bnd : ∀ a ∈ S, a.natAbs ≤ M)
    (hS_sidon : Set.IsAddSidon (S : Set ℤ)) (ht_zero : repCount (S : Set ℤ) t = 0)
    (hb : 4 * M + t.natAbs ≤ b) :
    Set.IsAddSidon (insertRepPair S b t : Set ℤ) := by
  rw [isAddSidon_iff_forall_repCount_le_one]
  intro n
  rw [repCount_le_one_iff]
  intro x₁ hx₁ y₁ hy₁ hle₁ hsum₁ x₂ hx₂ y₂ hy₂ hle₂ hsum₂
  have hsum : x₁ + y₁ = x₂ + y₂ := hsum₁.trans hsum₂.symm
  have h1 := insertRepPair_pair_cases hM hS_bnd hb hx₁ hy₁ hle₁
  have h2 := insertRepPair_pair_cases hM hS_bnd hb hx₂ hy₂ hle₂
  have hne := forall_add_ne_of_repCount_eq_zero ht_zero
  have hsid := repCount_le_one_iff.mp (repCount_le_one_of_isAddSidon hS_sidon n)
  rcases h1 with
    ⟨hx₁e, hy₁e, hs₁⟩ | ⟨hx₁e, hy₁S, hs₁lo, hs₁hi⟩ | ⟨hx₁S, hy₁S, hs₁lo, hs₁hi⟩ |
    ⟨hx₁e, hy₁e, hs₁⟩ | ⟨hx₁S, hy₁e, hs₁lo, hs₁hi⟩ | ⟨hx₁e, hy₁e, hs₁⟩ <;>
    rcases h2 with
      ⟨hx₂e, hy₂e, hs₂⟩ | ⟨hx₂e, hy₂S, hs₂lo, hs₂hi⟩ | ⟨hx₂S, hy₂S, hs₂lo, hs₂hi⟩ |
      ⟨hx₂e, hy₂e, hs₂⟩ | ⟨hx₂S, hy₂e, hs₂lo, hs₂hi⟩ | ⟨hx₂e, hy₂e, hs₂⟩
  all_goals try omega
  · exact hsid x₁ hx₁S y₁ hy₁S hle₁ hsum₁ x₂ hx₂S y₂ hy₂S hle₂ hsum₂
  · exact absurd (by omega : x₁ + y₁ = t) (hne x₁ hx₁S y₁ hy₁S)
  · exact absurd (by omega : x₂ + y₂ = t) (hne x₂ hx₂S y₂ hy₂S)

/-- If `repCount (S : Set ℤ) t = 0` and the separation bounds hold, then the extended set
`insertRepPair S b t` has representation count `1` at `t`. -/
theorem repCount_insertRepPair_self {S : Finset ℤ} {M b : ℕ} {t : ℤ}
    (hM : 1 ≤ M) (hS_bnd : ∀ a ∈ S, a.natAbs ≤ M)
    (hS_sidon : Set.IsAddSidon (S : Set ℤ)) (ht_zero : repCount (S : Set ℤ) t = 0)
    (hb : 4 * M + t.natAbs ≤ b) :
    repCount (insertRepPair S b t : Set ℤ) t = 1 := by
  have hSid := isAddSidon_insertRepPair hM hS_bnd hS_sidon ht_zero hb
  refine le_antisymm (repCount_le_one_of_isAddSidon hSid t) ?_
  rw [one_le_repCount_iff]
  refine ⟨-(b : ℤ), mem_insertRepPair_iff.mpr (Or.inl rfl),
    (b : ℤ) + t, mem_insertRepPair_iff.mpr (Or.inr (Or.inl rfl)), by omega, by omega⟩

/-- Monotonicity of `repCount = 1`: if `A ⊆ B` and `B` is an additive Sidon set, any integer
already uniquely represented in `A` remains uniquely represented in `B`. -/
theorem repCount_eq_one_of_subset_of_isAddSidon {A B : Finset ℤ} (hAB : A ⊆ B)
    (hB : Set.IsAddSidon (B : Set ℤ)) {n : ℤ} (hn : repCount (A : Set ℤ) n = 1) :
    repCount (B : Set ℤ) n = 1 := by
  refine le_antisymm (repCount_le_one_of_isAddSidon hB n) ?_
  rw [← hn]
  exact repCount_mono (Finset.coe_subset.mpr hAB) n

/-- For any finite additive Sidon set `S : Finset ℤ`, there exists `m : ℤ` with
`repCount (S : Set ℤ) m = 0` such that every `n : ℤ` with `n.natAbs < m.natAbs` satisfies
`repCount (S : Set ℤ) n = 1`. -/
theorem exists_min_abs_zero_repCount {S : Finset ℤ} (hS : Set.IsAddSidon (S : Set ℤ)) :
    ∃ m : ℤ, repCount (S : Set ℤ) m = 0 ∧
      ∀ n : ℤ, n.natAbs < m.natAbs → repCount (S : Set ℤ) n = 1 := by
  classical
  let M : ℕ := S.sup Int.natAbs
  let P : ℕ → Prop := fun k ↦ repCount (S : Set ℤ) (k : ℤ) = 0 ∨ repCount (S : Set ℤ) (-(k : ℤ)) = 0
  have hex : ∃ k : ℕ, P k := by
    refine ⟨2 * M + 1, Or.inl ?_⟩
    rw [repCount_coe_finset, Nat.cast_eq_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ hab ⟨_, hsum⟩
    rw [Finset.mem_product] at hab
    have ha : a.natAbs ≤ M := Finset.le_sup hab.1
    have hb : b.natAbs ≤ M := Finset.le_sup hab.2
    omega
  let k₀ : ℕ := Nat.find hex
  have hk₀ : P k₀ := Nat.find_spec hex
  have hk₀_min : ∀ j < k₀, ¬ P j := fun j hj ↦ Nat.find_min hex hj
  let m : ℤ := if repCount (S : Set ℤ) (k₀ : ℤ) = 0 then (k₀ : ℤ) else -(k₀ : ℤ)
  have hm_abs : m.natAbs = k₀ := by
    dsimp [m]
    split_ifs <;> simp
  have hm_zero : repCount (S : Set ℤ) m = 0 := by
    dsimp [m]
    split_ifs with h0
    · exact h0
    · exact hk₀.resolve_left h0
  refine ⟨m, hm_zero, fun n hn ↦ ?_⟩
  rw [hm_abs] at hn
  have hn_ne : repCount (S : Set ℤ) n ≠ 0 := by
    intro hn0
    have hnot : ¬ P n.natAbs := hk₀_min n.natAbs hn
    have hn_cases : n = (n.natAbs : ℤ) ∨ n = -(n.natAbs : ℤ) := by omega
    rcases hn_cases with hn_eq | hn_eq
    · rw [hn_eq] at hn0
      exact hnot (Or.inl hn0)
    · rw [hn_eq] at hn0
      exact hnot (Or.inr hn0)
  have hn_le : repCount (S : Set ℤ) n ≤ 1 := repCount_le_one_of_isAddSidon hS n
  rw [repCount_coe_finset] at hn_ne hn_le ⊢
  rw [← Nat.cast_zero, ne_eq, Nat.cast_inj] at hn_ne
  rw [← Nat.cast_one, Nat.cast_le] at hn_le
  rw [← Nat.cast_one, Nat.cast_inj]
  omega

private lemma repCount_eq_zero_or_one_of_isAddSidon {S : Finset ℤ}
    (hS : Set.IsAddSidon (S : Set ℤ)) (n : ℤ) :
    repCount (S : Set ℤ) n = 0 ∨ repCount (S : Set ℤ) n = 1 := by
  have hle := repCount_le_one_of_isAddSidon hS n
  rw [repCount_coe_finset] at hle ⊢
  rw [← Nat.cast_one, Nat.cast_le] at hle
  rw [← Nat.cast_zero, ← Nat.cast_one, Nat.cast_inj, Nat.cast_inj]
  omega

/-- Even inductive step: given a nonempty finite additive Sidon set `A ⊆ ℤ` avoiding `0` with
`repCount (A : Set ℤ) n = 1` for all `|n| < h`, there exists a finite additive Sidon extension
`A' ⊇ A` avoiding `0` such that `repCount (A' : Set ℤ) n = 1` for all `|n| ≤ h`. -/
theorem exists_even_basis_step {A : Finset ℤ} {h : ℕ}
    (hA_sidon : Set.IsAddSidon (A : Set ℤ)) (hA_zero : (0 : ℤ) ∉ A) (hA_ne : A.Nonempty)
    (hA_rep : ∀ n : ℤ, n.natAbs < h → repCount (A : Set ℤ) n = 1) :
    ∃ A' : Finset ℤ, A ⊆ A' ∧ Set.IsAddSidon (A' : Set ℤ) ∧ (0 : ℤ) ∉ A' ∧
      ∀ n : ℤ, n.natAbs ≤ h → repCount (A' : Set ℤ) n = 1 := by
  obtain ⟨m, hm_zero, hm_min⟩ := exists_min_abs_zero_repCount hA_sidon
  have hh_le : h ≤ m.natAbs := by
    by_contra hlt
    have hm_lt : m.natAbs < h := Nat.lt_of_not_ge hlt
    have h1 := hA_rep m hm_lt
    rw [hm_zero] at h1
    simp at h1
  let M : ℕ := A.sup Int.natAbs
  have hM_pos : 1 ≤ M := by
    obtain ⟨a₀, ha₀⟩ := hA_ne
    have hne0 : a₀ ≠ 0 := fun h0 ↦ hA_zero (h0 ▸ ha₀)
    have h1 : 1 ≤ a₀.natAbs := Int.natAbs_pos.mpr hne0
    exact h1.trans (Finset.le_sup ha₀)
  have hA_bnd : ∀ a ∈ A, a.natAbs ≤ M := fun a ha ↦ Finset.le_sup ha
  let b : ℕ := 4 * M + m.natAbs
  let B : Finset ℤ := insertRepPair A b m
  have hAB : A ⊆ B := subset_insertRepPair A b m
  have hB_zero : (0 : ℤ) ∉ B := zero_notMem_insertRepPair hM_pos hA_zero le_rfl
  have hB_sidon : Set.IsAddSidon (B : Set ℤ) :=
    isAddSidon_insertRepPair hM_pos hA_bnd hA_sidon hm_zero le_rfl
  have hB_rep_m : repCount (B : Set ℤ) m = 1 :=
    repCount_insertRepPair_self hM_pos hA_bnd hA_sidon hm_zero le_rfl
  have hB_bnd : ∀ x ∈ B, x.natAbs ≤ b + m.natAbs :=
    natAbs_le_of_mem_insertRepPair hA_bnd (by dsimp [b]; omega)
  by_cases hBm_neg : repCount (B : Set ℤ) (-m) = 1
  · refine ⟨B, hAB, hB_sidon, hB_zero, fun n hn ↦ ?_⟩
    rcases lt_or_eq_of_le (hn.trans hh_le) with hlt | heq
    · exact repCount_eq_one_of_subset_of_isAddSidon hAB hB_sidon (hm_min n hlt)
    · have hcases : n = m ∨ n = -m := by omega
      rcases hcases with rfl | rfl
      · exact hB_rep_m
      · exact hBm_neg
  · have hBm_zero : repCount (B : Set ℤ) (-m) = 0 :=
      (repCount_eq_zero_or_one_of_isAddSidon hB_sidon (-m)).resolve_right hBm_neg
    let MB : ℕ := b + m.natAbs
    have hMB_pos : 1 ≤ MB := by dsimp [MB, b]; omega
    let b' : ℕ := 4 * b + 5 * m.natAbs
    have hb'_eq : 4 * MB + (-m).natAbs = b' := by
      dsimp [MB, b']
      rw [Int.natAbs_neg]
      omega
    let B' : Finset ℤ := insertRepPair B b' (-m)
    have hBB' : B ⊆ B' := subset_insertRepPair B b' (-m)
    have hB'_zero : (0 : ℤ) ∉ B' :=
      zero_notMem_insertRepPair hMB_pos hB_zero hb'_eq.le
    have hB'_sidon : Set.IsAddSidon (B' : Set ℤ) :=
      isAddSidon_insertRepPair hMB_pos hB_bnd hB_sidon hBm_zero hb'_eq.le
    have hB'_rep_negm : repCount (B' : Set ℤ) (-m) = 1 :=
      repCount_insertRepPair_self hMB_pos hB_bnd hB_sidon hBm_zero hb'_eq.le
    refine ⟨B', hAB.trans hBB', hB'_sidon, hB'_zero, fun n hn ↦ ?_⟩
    rcases lt_or_eq_of_le (hn.trans hh_le) with hlt | heq
    · exact repCount_eq_one_of_subset_of_isAddSidon (hAB.trans hBB') hB'_sidon (hm_min n hlt)
    · have hcases : n = m ∨ n = -m := by omega
      rcases hcases with rfl | rfl
      · exact repCount_eq_one_of_subset_of_isAddSidon hBB' hB'_sidon hB_rep_m
      · exact hB'_rep_negm

/-- Non-vacuity benchmark: applying two `insertRepPair` extensions to `{-1, 1}` produces the
$6$-element additive Sidon set `{-25, -5, -1, 1, 6, 24}` avoiding `0` and representing `-1, 0, 1`
uniquely. -/
theorem isAddSidon_even_basis_step_neg_one_one_witness :
    let S₁ : Finset ℤ := {-1, 1}
    let B := insertRepPair S₁ 5 1
    let B' := insertRepPair B 25 (-1)
    Set.IsAddSidon (B' : Set ℤ) ∧ (0 : ℤ) ∉ B' ∧
      ∀ n : ℤ, n.natAbs ≤ 1 → repCount (B' : Set ℤ) n = 1 := by
  intro S₁ B B'
  have hS₁_sidon : Set.IsAddSidon (S₁ : Set ℤ) := by
    simpa [S₁] using isAddSidon_pair_neg_one_one
  have hS₁_zero : (0 : ℤ) ∉ S₁ := by decide
  have hS₁_bnd : ∀ a ∈ S₁, a.natAbs ≤ 1 := by decide
  have hS₁_rep0 : repCount (S₁ : Set ℤ) 0 = 1 := by
    rw [repCount_coe_finset, ← Nat.cast_one, Nat.cast_inj]
    decide
  have hS₁_rep1 : repCount (S₁ : Set ℤ) 1 = 0 := by
    rw [repCount_coe_finset, Nat.cast_eq_zero]
    decide
  have hB_sidon : Set.IsAddSidon (B : Set ℤ) :=
    isAddSidon_insertRepPair le_rfl hS₁_bnd hS₁_sidon hS₁_rep1 (by omega)
  have hB_zero : (0 : ℤ) ∉ B := zero_notMem_insertRepPair le_rfl hS₁_zero (by omega)
  have hB_rep1 : repCount (B : Set ℤ) 1 = 1 :=
    repCount_insertRepPair_self le_rfl hS₁_bnd hS₁_sidon hS₁_rep1 (by omega)
  have hB_bnd : ∀ x ∈ B, x.natAbs ≤ 6 := natAbs_le_of_mem_insertRepPair hS₁_bnd (by omega)
  have hB_eq : B = ({-5, -1, 1, 6} : Finset ℤ) := by decide
  have hB_rep_neg1 : repCount (B : Set ℤ) (-1) = 0 := by
    rw [hB_eq, repCount_coe_finset, Nat.cast_eq_zero]
    decide
  have hB'_sidon : Set.IsAddSidon (B' : Set ℤ) :=
    isAddSidon_insertRepPair (by omega) hB_bnd hB_sidon hB_rep_neg1 (by omega)
  have hB'_zero : (0 : ℤ) ∉ B' :=
    zero_notMem_insertRepPair (M := 6) (by omega) hB_zero (by omega)
  have hB'_rep_neg1 : repCount (B' : Set ℤ) (-1) = 1 :=
    repCount_insertRepPair_self (by omega) hB_bnd hB_sidon hB_rep_neg1 (by omega)
  refine ⟨hB'_sidon, hB'_zero, fun n hn ↦ ?_⟩
  have hcases : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact hB'_rep_neg1
  · exact repCount_eq_one_of_subset_of_isAddSidon
      ((subset_insertRepPair S₁ 5 1).trans (subset_insertRepPair B 25 (-1)))
      hB'_sidon hS₁_rep0
  · exact repCount_eq_one_of_subset_of_isAddSidon
      (subset_insertRepPair B 25 (-1)) hB'_sidon hB_rep1

end EvenStep

/-! ### 2. Dense gapped Sidon extension and odd inductive step -/

section OddStep

private lemma abs_add_add_ge_of_mem_symm_gap {L U u v w : ℝ} (hLU : L + U ≥ 0)
    (hu : (-U ≤ u ∧ u ≤ -L) ∨ (L ≤ u ∧ u ≤ U))
    (hv : (-U ≤ v ∧ v ≤ -L) ∨ (L ≤ v ∧ v ≤ U))
    (hw : (-U ≤ w ∧ w ≤ -L) ∨ (L ≤ w ∧ w ≤ U)) :
    2 * L - U ≤ |u + v + w| := by
  rcases hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ <;>
    rcases hv with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ <;>
    rcases hw with ⟨hw1, hw2⟩ | ⟨hw1, hw2⟩
  · have h : 2 * L - U ≤ -(u + v + w) := by linarith
    exact h.trans (neg_le_abs _)
  · have h : 2 * L - U ≤ -(u + v + w) := by linarith
    exact h.trans (neg_le_abs _)
  · have h : 2 * L - U ≤ -(u + v + w) := by linarith
    exact h.trans (neg_le_abs _)
  · have h : 2 * L - U ≤ u + v + w := by linarith
    exact h.trans (le_abs_self _)
  · have h : 2 * L - U ≤ -(u + v + w) := by linarith
    exact h.trans (neg_le_abs _)
  · have h : 2 * L - U ≤ u + v + w := by linarith
    exact h.trans (le_abs_self _)
  · have h : 2 * L - U ≤ u + v + w := by linarith
    exact h.trans (le_abs_self _)
  · have h : 2 * L - U ≤ u + v + w := by linarith
    exact h.trans (le_abs_self _)

private lemma card_le_two_mul_sup_of_zero_notMem {A : Finset ℤ} (hA_zero : (0 : ℤ) ∉ A) :
    #A ≤ 2 * A.sup Int.natAbs := by
  let M : ℕ := A.sup Int.natAbs
  have hsub : A ⊆ (Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0 := by
    intro a ha
    have hna : a ≠ 0 := fun h0 ↦ hA_zero (h0 ▸ ha)
    have hle : a.natAbs ≤ M := Finset.le_sup ha
    exact Finset.mem_erase.mpr ⟨hna, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard_Icc : #(Finset.Icc (-(M : ℤ)) (M : ℤ)) = 2 * M + 1 := by
    rw [Int.card_Icc]
    omega
  have hcard_erase : #((Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0) = 2 * M := by
    rw [Finset.card_erase_of_mem h0_mem, hcard_Icc]
    omega
  exact (Finset.card_le_card hsub).trans_eq hcard_erase

private lemma odd_basis_step_one_in_S_false {A S' : Finset ℤ} {M p : ℕ}
    (hA_bnd : ∀ a ∈ A, a.natAbs ≤ M)
    (hS'_abs : ∀ s ∈ S', (1 / 2 : ℝ) * (p : ℝ) ^ 2 ≤ |(s : ℝ)|)
    (h3M : 3 * (M : ℝ) < (1 / 2 : ℝ) * (p : ℝ) ^ 2)
    {s a b c : ℤ} (hs : s ∈ S') (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (heq : s = a + b - c) : False := by
  have h1 := hS'_abs s hs
  have ha_abs := hA_bnd a ha
  have hb_abs := hA_bnd b hb
  have hc_abs := hA_bnd c hc
  have hsum_abs : (a + b - c).natAbs ≤ 3 * M := by omega
  have hsum_real : |(s : ℝ)| ≤ 3 * (M : ℝ) := by
    have hle : |(s : ℝ)| = (s.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hle, heq]
    exact_mod_cast hsum_abs
  linarith

private lemma odd_basis_step_three_in_S_false {A S' : Finset ℤ} {M p : ℕ} {ε : ℝ}
    (hA_bnd : ∀ a ∈ A, a.natAbs ≤ M)
    (hS'_gap : ∀ s ∈ S',
      (-(p : ℝ) ^ 2 ≤ (s : ℝ) ∧ (s : ℝ) ≤ (-1 / 2 - ε ^ 2 / 8) * (p : ℝ) ^ 2) ∨
      ((1 / 2 + ε ^ 2 / 8) * (p : ℝ) ^ 2 ≤ (s : ℝ) ∧ (s : ℝ) ≤ (p : ℝ) ^ 2))
    (hM_lt : (M : ℝ) < (ε ^ 2 / 4) * (p : ℝ) ^ 2)
    {a s₁ s₂ s₃ : ℤ} (ha : a ∈ A) (hs₁ : s₁ ∈ S') (hs₂ : s₂ ∈ S') (hs₃ : s₃ ∈ S')
    (heq : a = s₁ + s₂ - s₃) : False := by
  let L : ℝ := (1 / 2 + ε ^ 2 / 8) * (p : ℝ) ^ 2
  let U : ℝ := (p : ℝ) ^ 2
  have hnegL : (-1 / 2 - ε ^ 2 / 8) * (p : ℝ) ^ 2 = -L := by dsimp [L]; ring
  have hLU : L + U ≥ 0 := by dsimp [L, U]; positivity
  have hgap : ∀ z : ℤ, z ∈ S' →
      (-U ≤ (z : ℝ) ∧ (z : ℝ) ≤ -L) ∨ (L ≤ (z : ℝ) ∧ (z : ℝ) ≤ U) := by
    intro z hz
    simpa [L, U, hnegL] using hS'_gap z hz
  have h3_neg : (-U ≤ (-(s₃ : ℝ)) ∧ (-(s₃ : ℝ)) ≤ -L) ∨
      (L ≤ (-(s₃ : ℝ)) ∧ (-(s₃ : ℝ)) ≤ U) := by
    rcases hgap s₃ hs₃ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  have hbig : 2 * L - U ≤ |(s₁ : ℝ) + (s₂ : ℝ) + (-(s₃ : ℝ))| :=
    abs_add_add_ge_of_mem_symm_gap hLU (hgap s₁ hs₁) (hgap s₂ hs₂) h3_neg
  have h2LU : 2 * L - U = (ε ^ 2 / 4) * (p : ℝ) ^ 2 := by dsimp [L, U]; ring
  have hsum_eq : (s₁ : ℝ) + (s₂ : ℝ) + (-(s₃ : ℝ)) = (a : ℝ) := by
    have : (a : ℝ) = ((s₁ + s₂ - s₃ : ℤ) : ℝ) := by rw [heq]
    push_cast at this
    linarith
  have ha_abs := hA_bnd a ha
  have ha_real : |(a : ℝ)| ≤ (M : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast ha_abs
  rw [h2LU, hsum_eq] at hbig
  linarith

private lemma odd_basis_step_isAddSidon_union {A S Sc bad : Finset ℤ} {M p : ℕ} {ε : ℝ}
    (hA_sidon : Set.IsAddSidon (A : Set ℤ)) (hS_sidon : Set.IsAddSidon (S : Set ℤ))
    (hSc_def : Sc = S \ bad)
    (hDiff_sub : ∀ q ∈ S ×ˢ S, ∀ a₁ ∈ A, ∀ a₂ ∈ A,
      0 < q.1 - q.2 → q.1 - q.2 = a₁ - a₂ → q.1 ∈ bad)
    (hSum_sub : ∀ q ∈ S ×ˢ S, ∀ a₁ ∈ A, ∀ a₂ ∈ A,
      q.1 ≤ q.2 → q.1 + q.2 = a₁ + a₂ → q.1 ∈ bad)
    (hA_bnd : ∀ a ∈ A, a.natAbs ≤ M)
    (hS_gap : ∀ s ∈ S,
      (-(p : ℝ) ^ 2 ≤ (s : ℝ) ∧ (s : ℝ) ≤ (-1 / 2 - ε ^ 2 / 8) * (p : ℝ) ^ 2) ∨
      ((1 / 2 + ε ^ 2 / 8) * (p : ℝ) ^ 2 ≤ (s : ℝ) ∧ (s : ℝ) ≤ (p : ℝ) ^ 2))
    (h3M : 3 * (M : ℝ) < (1 / 2 : ℝ) * (p : ℝ) ^ 2)
    (hM_lt : (M : ℝ) < (ε ^ 2 / 4) * (p : ℝ) ^ 2) :
    Set.IsAddSidon ((A ∪ Sc : Finset ℤ) : Set ℤ) := by
  have hSc_sub : Sc ⊆ S := hSc_def ▸ Finset.sdiff_subset
  have hSc_sidon : Set.IsAddSidon (Sc : Set ℤ) := hS_sidon.mono (Finset.coe_subset.mpr hSc_sub)
  have hSc_gap : ∀ s ∈ Sc,
      (-(p : ℝ) ^ 2 ≤ (s : ℝ) ∧ (s : ℝ) ≤ (-1 / 2 - ε ^ 2 / 8) * (p : ℝ) ^ 2) ∨
      ((1 / 2 + ε ^ 2 / 8) * (p : ℝ) ^ 2 ≤ (s : ℝ) ∧ (s : ℝ) ≤ (p : ℝ) ^ 2) :=
    fun s hs ↦ hS_gap s (hSc_sub hs)
  have hSc_abs : ∀ s ∈ Sc, (1 / 2 : ℝ) * (p : ℝ) ^ 2 ≤ |(s : ℝ)| := by
    intro s hs
    have hεnn : 0 ≤ (ε ^ 2 / 8) * (p : ℝ) ^ 2 := by positivity
    rcases hSc_gap s hs with ⟨_, hhi⟩ | ⟨hlo, _⟩
    · have : (1 / 2 : ℝ) * (p : ℝ) ^ 2 ≤ -(s : ℝ) := by linarith
      exact this.trans (neg_le_abs _)
    · have : (1 / 2 : ℝ) * (p : ℝ) ^ 2 ≤ (s : ℝ) := by linarith
      exact this.trans (le_abs_self _)
  have hOneFalse : ∀ {s a b c : ℤ}, s ∈ Sc → a ∈ A → b ∈ A → c ∈ A → s = a + b - c → False :=
    fun hs ha hb hc heq ↦ odd_basis_step_one_in_S_false hA_bnd hSc_abs h3M hs ha hb hc heq
  have hThreeFalse :
      ∀ {a s₁ s₂ s₃ : ℤ}, a ∈ A → s₁ ∈ Sc → s₂ ∈ Sc → s₃ ∈ Sc → a = s₁ + s₂ - s₃ → False :=
    fun ha hs₁ hs₂ hs₃ heq ↦
      odd_basis_step_three_in_S_false hA_bnd hSc_gap hM_lt ha hs₁ hs₂ hs₃ heq
  have hSameSide :
      ∀ {s₁ s₂ a₁ a₂ : ℤ}, s₁ ∈ Sc → s₂ ∈ Sc → a₁ ∈ A → a₂ ∈ A → s₁ + s₂ = a₁ + a₂ → False := by
    intro s₁ s₂ a₁ a₂ hs₁ hs₂ ha₁ ha₂ heq
    rcases le_total s₁ s₂ with h12 | h21
    · have hbad : s₁ ∈ bad :=
        hSum_sub (s₁, s₂) (Finset.mem_product.mpr ⟨hSc_sub hs₁, hSc_sub hs₂⟩) a₁ ha₁ a₂ ha₂
          h12 heq
      rw [hSc_def, Finset.mem_sdiff] at hs₁
      exact hs₁.2 hbad
    · have hbad : s₂ ∈ bad :=
        hSum_sub (s₂, s₁) (Finset.mem_product.mpr ⟨hSc_sub hs₂, hSc_sub hs₁⟩) a₁ ha₁ a₂ ha₂
          h21 (by rw [add_comm s₂ s₁, heq])
      rw [hSc_def, Finset.mem_sdiff] at hs₂
      exact hs₂.2 hbad
  have hEachSide :
      ∀ {s₁ s₂ a₁ a₂ : ℤ}, s₁ ∈ Sc → s₂ ∈ Sc → a₁ ∈ A → a₂ ∈ A →
        s₁ + a₁ = s₂ + a₂ → s₁ = s₂ ∧ a₁ = a₂ := by
    intro s₁ s₂ a₁ a₂ hs₁ hs₂ ha₁ ha₂ heq
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · have hbad : s₂ ∈ bad :=
        hDiff_sub (s₂, s₁) (Finset.mem_product.mpr ⟨hSc_sub hs₂, hSc_sub hs₁⟩) a₁ ha₁ a₂ ha₂
          (by omega) (by omega)
      rw [hSc_def, Finset.mem_sdiff] at hs₂
      exact False.elim (hs₂.2 hbad)
    · exact ⟨rfl, by omega⟩
    · have hbad : s₁ ∈ bad :=
        hDiff_sub (s₁, s₂) (Finset.mem_product.mpr ⟨hSc_sub hs₁, hSc_sub hs₂⟩) a₂ ha₂ a₁ ha₁
          (by omega) (by omega)
      rw [hSc_def, Finset.mem_sdiff] at hs₁
      exact False.elim (hs₁.2 hbad)
  rw [Set.isAddSidon_iff]
  intro y₁ hy₁ y₂ hy₂ z₁ hz₁ z₂ hz₂ hsum
  simp only [Finset.mem_coe, Finset.mem_union] at hy₁ hy₂ hz₁ hz₂
  rcases hy₁ with hy₁A | hy₁S <;> rcases hy₂ with hy₂A | hy₂S <;>
    rcases hz₁ with hz₁A | hz₁S <;> rcases hz₂ with hz₂A | hz₂S
  · exact hA_sidon hy₁A hy₂A hz₁A hz₂A hsum
  · exact False.elim (hOneFalse hz₂S hy₁A hy₂A hz₁A (by omega))
  · exact False.elim (hOneFalse hz₁S hy₁A hy₂A hz₂A (by omega))
  · exact False.elim (hSameSide hz₁S hz₂S hy₁A hy₂A hsum.symm)
  · exact False.elim (hOneFalse hy₂S hz₁A hz₂A hy₁A (by omega))
  · exact Or.inl (by
      have hswap : y₂ + y₁ = z₂ + z₁ := by omega
      obtain ⟨hS, hA⟩ := hEachSide hy₂S hz₂S hy₁A hz₁A hswap
      exact ⟨hA, hS⟩)
  · exact Or.inr (by
      have hswap : y₂ + y₁ = z₁ + z₂ := by omega
      obtain ⟨hS, hA⟩ := hEachSide hy₂S hz₁S hy₁A hz₂A hswap
      exact ⟨hA, hS⟩)
  · exact False.elim (hThreeFalse hy₁A hz₁S hz₂S hy₂S (by omega))
  · exact False.elim (hOneFalse hy₁S hz₁A hz₂A hy₂A (by omega))
  · exact Or.inr (hEachSide hy₁S hz₂S hy₂A hz₁A (by omega))
  · exact Or.inl (hEachSide hy₁S hz₁S hy₂A hz₂A hsum)
  · exact False.elim (hThreeFalse hy₂A hz₁S hz₂S hy₁S (by omega))
  · exact False.elim (hSameSide hy₁S hy₂S hz₁A hz₂A hsum)
  · exact False.elim (hThreeFalse hz₁A hy₁S hy₂S hz₂S (by omega))
  · exact False.elim (hThreeFalse hz₂A hy₁S hy₂S hz₁S (by omega))
  · exact hSc_sidon hy₁S hy₂S hz₁S hz₂S hsum

/-- Odd inductive step: given a nonempty finite additive Sidon set `A ⊆ ℤ` avoiding `0`, a bound
`x : ℕ`, and `0 < ε < 1`, there exist a finite additive Sidon extension `A' ⊇ A` avoiding `0` and
an integer `x' > x` such that `(1 - ε) * √x' ≤ symmIntervalCount (A' : Set ℤ) x'`. -/
theorem exists_odd_basis_step {A : Finset ℤ} {x : ℕ} {ε : ℝ}
    (hA_sidon : Set.IsAddSidon (A : Set ℤ)) (hA_zero : (0 : ℤ) ∉ A) (hA_ne : A.Nonempty)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ A' : Finset ℤ, ∃ x' : ℕ,
      A ⊆ A' ∧ x < x' ∧ Set.IsAddSidon (A' : Set ℤ) ∧ (0 : ℤ) ∉ A' ∧
        (1 - ε) * Real.sqrt (x' : ℝ) ≤ (symmIntervalCount (A' : Set ℤ) (x' : ℝ) : ℝ) := by
  classical
  let M : ℕ := A.sup Int.natAbs
  have hM_pos : 1 ≤ M := by
    obtain ⟨a₀, ha₀⟩ := hA_ne
    have hne0 : a₀ ≠ 0 := fun h0 ↦ hA_zero (h0 ▸ ha₀)
    exact (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hne0)).trans (Finset.le_sup ha₀)
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_pos
  have hA_bnd : ∀ a ∈ A, a.natAbs ≤ M := fun a ha ↦ Finset.le_sup ha
  have hcardA : #A ≤ 2 * M := card_le_two_mul_sup_of_zero_notMem hA_zero
  let P₀ : ℕ := ⌈max (64 * (M : ℝ) ^ 2 / ε) (x : ℝ)⌉₊ + 1
  obtain ⟨p, hpge, hp, S, hS_sidon, hS_gap, hS_card⟩ :=
    exists_isAddSidon_gapped_subset_ge hε0 P₀
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_gt : max (64 * (M : ℝ) ^ 2 / ε) (x : ℝ) < (p : ℝ) := by
    have hceil : max (64 * (M : ℝ) ^ 2 / ε) (x : ℝ) ≤
        (⌈max (64 * (M : ℝ) ^ 2 / ε) (x : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have hP₀ : (P₀ : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hpge
    have hP₀_eq : (P₀ : ℝ) = (⌈max (64 * (M : ℝ) ^ 2 / ε) (x : ℝ)⌉₊ : ℝ) + 1 := by
      dsimp [P₀]
      push_cast
      rfl
    linarith
  have hp_gt_64 : 64 * (M : ℝ) ^ 2 / ε < (p : ℝ) := (le_max_left _ _).trans_lt hp_gt
  have hx_lt_p : x < p := by
    have hxR : (x : ℝ) < (p : ℝ) := (le_max_right _ _).trans_lt hp_gt
    exact_mod_cast hxR
  have hp2 : 2 ≤ p := hp.two_le
  let x' : ℕ := p ^ 2
  have hx_lt_x' : x < x' := by
    have hp_le_sq : p ≤ p ^ 2 := Nat.le_self_pow two_ne_zero p
    exact hx_lt_p.trans_le hp_le_sq
  have heps_p : 64 * (M : ℝ) ^ 2 < ε * (p : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hp_gt_64 hε0
    rw [mul_div_cancel₀ _ hε0.ne'] at hmul
    exact hmul
  have h64_lt_p : 64 * (M : ℝ) ^ 2 < (p : ℝ) := by nlinarith
  have h3M_lt : 3 * (M : ℝ) < (1 / 2 : ℝ) * (p : ℝ) ^ 2 := by
    have hM_le_sq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    have h64M : 64 * (M : ℝ) < (p : ℝ) := by nlinarith
    have h64sq : (64 * (M : ℝ)) ^ 2 < (p : ℝ) ^ 2 := by nlinarith
    linarith
  have hM_lt : (M : ℝ) < (ε ^ 2 / 4) * (p : ℝ) ^ 2 := by
    have hM_le_sq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    have hM_le_four : (M : ℝ) ≤ (M : ℝ) ^ 4 := by nlinarith
    have hsq : (64 * (M : ℝ) ^ 2) ^ 2 < (ε * (p : ℝ)) ^ 2 := by nlinarith
    linarith
  let Dpos : Finset ℤ := ((A ×ˢ A).image fun q : ℤ × ℤ ↦ q.1 - q.2).filter (0 < ·)
  let S2 : Finset ℤ := (A ×ˢ A).image fun q : ℤ × ℤ ↦ q.1 + q.2
  let badPairsDiff : Finset (ℤ × ℤ) := (S ×ˢ S).filter fun q : ℤ × ℤ ↦ q.1 - q.2 ∈ Dpos
  let badPairsSum : Finset (ℤ × ℤ) := (S ×ˢ S).filter fun q : ℤ × ℤ ↦ q.1 ≤ q.2 ∧ q.1 + q.2 ∈ S2
  let bad : Finset ℤ :=
    badPairsDiff.image Prod.fst ∪ badPairsDiff.image Prod.snd ∪
      badPairsSum.image Prod.fst ∪ badPairsSum.image Prod.snd
  let Sc : Finset ℤ := S \ bad
  let A' : Finset ℤ := A ∪ Sc
  have hcard_Dpos : #Dpos ≤ 4 * M ^ 2 := by
    have h1 : #Dpos ≤ #((A ×ˢ A).image fun q : ℤ × ℤ ↦ q.1 - q.2) := Finset.card_filter_le _ _
    have h2 : #((A ×ˢ A).image fun q : ℤ × ℤ ↦ q.1 - q.2) ≤ #(A ×ˢ A) := Finset.card_image_le
    have h3 : #(A ×ˢ A) ≤ 4 * M ^ 2 := by
      rw [Finset.card_product]
      nlinarith
    exact h1.trans (h2.trans h3)
  have hcard_S2 : #S2 ≤ 4 * M ^ 2 := by
    have h2 : #S2 ≤ #(A ×ˢ A) := Finset.card_image_le
    have h3 : #(A ×ˢ A) ≤ 4 * M ^ 2 := by
      rw [Finset.card_product]
      nlinarith
    exact h2.trans h3
  have hcard_badDiff : #badPairsDiff ≤ 4 * M ^ 2 := by
    have hmap : Set.MapsTo (fun q : ℤ × ℤ ↦ q.1 - q.2) badPairsDiff Dpos :=
      fun _ hq ↦ (Finset.mem_filter.mp hq).2
    have hinj : (badPairsDiff : Set (ℤ × ℤ)).InjOn fun q : ℤ × ℤ ↦ q.1 - q.2 := by
      intro q₁ hq₁ q₂ hq₂ hdiff
      dsimp only at hdiff
      have h1 := Finset.mem_filter.mp hq₁
      have h2 := Finset.mem_filter.mp hq₂
      have hpos : 0 < q₁.1 - q₁.2 := (Finset.mem_filter.mp h1.2).2
      have hq1_mem := Finset.mem_product.mp h1.1
      have hq2_mem := Finset.mem_product.mp h2.1
      have hsum : q₁.1 + q₂.2 = q₂.1 + q₁.2 := by omega
      rcases hS_sidon hq1_mem.1 hq2_mem.2 hq2_mem.1 hq1_mem.2 hsum with ⟨h11, h22⟩ | ⟨h12, h21⟩
      · exact Prod.ext h11 h22.symm
      · omega
    exact (Finset.card_le_card_of_injOn _ hmap hinj).trans hcard_Dpos
  have hcard_badSum : #badPairsSum ≤ 4 * M ^ 2 := by
    have hmap : Set.MapsTo (fun q : ℤ × ℤ ↦ q.1 + q.2) badPairsSum S2 :=
      fun _ hq ↦ (Finset.mem_filter.mp hq).2.2
    have hinj : (badPairsSum : Set (ℤ × ℤ)).InjOn fun q : ℤ × ℤ ↦ q.1 + q.2 := by
      intro q₁ hq₁ q₂ hq₂ hsum
      have h1 := Finset.mem_filter.mp hq₁
      have h2 := Finset.mem_filter.mp hq₂
      have hq1_mem := Finset.mem_product.mp h1.1
      have hq2_mem := Finset.mem_product.mp h2.1
      rcases hS_sidon hq1_mem.1 hq1_mem.2 hq2_mem.1 hq2_mem.2 hsum with
        ⟨h11, h22⟩ | ⟨h12, h21⟩
      · exact Prod.ext h11 h22
      · have hle1 : q₁.1 ≤ q₁.2 := h1.2.1
        have hle2 : q₂.1 ≤ q₂.2 := h2.2.1
        exact Prod.ext (by omega) (by omega)
    exact (Finset.card_le_card_of_injOn _ hmap hinj).trans hcard_S2
  have hcard_bad : #bad ≤ 16 * M ^ 2 := by
    have h1 : #(badPairsDiff.image Prod.fst ∪ badPairsDiff.image Prod.snd) ≤
        #(badPairsDiff.image Prod.fst) + #(badPairsDiff.image Prod.snd) := Finset.card_union_le _ _
    have h2 : #(badPairsSum.image Prod.fst ∪ badPairsSum.image Prod.snd) ≤
        #(badPairsSum.image Prod.fst) + #(badPairsSum.image Prod.snd) := Finset.card_union_le _ _
    have h3 : #bad ≤
        #(badPairsDiff.image Prod.fst ∪ badPairsDiff.image Prod.snd ∪ badPairsSum.image Prod.fst) +
          #(badPairsSum.image Prod.snd) := Finset.card_union_le _ _
    have h4 :
        #(badPairsDiff.image Prod.fst ∪ badPairsDiff.image Prod.snd ∪ badPairsSum.image Prod.fst) ≤
          #(badPairsDiff.image Prod.fst ∪ badPairsDiff.image Prod.snd) +
            #(badPairsSum.image Prod.fst) := Finset.card_union_le _ _
    have h5 : #(badPairsDiff.image Prod.fst) ≤ #badPairsDiff := Finset.card_image_le
    have h6 : #(badPairsDiff.image Prod.snd) ≤ #badPairsDiff := Finset.card_image_le
    have h7 : #(badPairsSum.image Prod.fst) ≤ #badPairsSum := Finset.card_image_le
    have h8 : #(badPairsSum.image Prod.snd) ≤ #badPairsSum := Finset.card_image_le
    omega
  have hDiff_sub : ∀ q ∈ S ×ˢ S, ∀ a₁ ∈ A, ∀ a₂ ∈ A,
      0 < q.1 - q.2 → q.1 - q.2 = a₁ - a₂ → q.1 ∈ bad := by
    intro q hqS a₁ ha₁ a₂ ha₂ hpos heq
    have hD : q.1 - q.2 ∈ Dpos := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨(a₁, a₂), Finset.mem_product.mpr ⟨ha₁, ha₂⟩, heq.symm⟩, hpos⟩
    have hbp : q ∈ badPairsDiff := Finset.mem_filter.mpr ⟨hqS, hD⟩
    exact Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, hbp, rfl⟩)))
  have hSum_sub : ∀ q ∈ S ×ˢ S, ∀ a₁ ∈ A, ∀ a₂ ∈ A,
      q.1 ≤ q.2 → q.1 + q.2 = a₁ + a₂ → q.1 ∈ bad := by
    intro q hqS a₁ ha₁ a₂ ha₂ hle heq
    have hS2m : q.1 + q.2 ∈ S2 :=
      Finset.mem_image.mpr ⟨(a₁, a₂), Finset.mem_product.mpr ⟨ha₁, ha₂⟩, heq.symm⟩
    have hbp : q ∈ badPairsSum := Finset.mem_filter.mpr ⟨hqS, hle, hS2m⟩
    exact Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, hbp, rfl⟩))
  have hA'_sidon : Set.IsAddSidon (A' : Set ℤ) :=
    odd_basis_step_isAddSidon_union hA_sidon hS_sidon rfl hDiff_sub hSum_sub hA_bnd hS_gap
      h3M_lt hM_lt
  have hS_abs : ∀ s ∈ S, (1 / 2 : ℝ) * (p : ℝ) ^ 2 ≤ |(s : ℝ)| := by
    intro s hs
    have hεnn : 0 ≤ (ε ^ 2 / 8) * (p : ℝ) ^ 2 := by positivity
    rcases hS_gap s hs with ⟨_, hhi⟩ | ⟨hlo, _⟩
    · have : (1 / 2 : ℝ) * (p : ℝ) ^ 2 ≤ -(s : ℝ) := by linarith
      exact this.trans (neg_le_abs _)
    · have : (1 / 2 : ℝ) * (p : ℝ) ^ 2 ≤ (s : ℝ) := by linarith
      exact this.trans (le_abs_self _)
  have h0_notMem_S : (0 : ℤ) ∉ S := by
    intro h0
    have habs := hS_abs 0 h0
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (p : ℝ) ^ 2 := by positivity
    simp only [Int.cast_zero, abs_zero] at habs
    linarith
  have hA'_zero : (0 : ℤ) ∉ A' := by
    intro h0
    rcases Finset.mem_union.mp h0 with hA0 | hS0
    · exact hA_zero hA0
    · exact h0_notMem_S (Finset.sdiff_subset hS0)
  have hSc_card : (1 - ε) * (p : ℝ) ≤ (#Sc : ℝ) := by
    have hle_sdiff : #S ≤ #Sc + #bad := by
      have hsub : S ⊆ Sc ∪ bad := fun s hs ↦ by
        by_cases hbad : s ∈ bad
        · exact Finset.mem_union_right _ hbad
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hs, hbad⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hle_real : (#S : ℝ) ≤ (#Sc : ℝ) + (#bad : ℝ) := by exact_mod_cast hle_sdiff
    have hbad_real : (#bad : ℝ) ≤ 16 * (M : ℝ) ^ 2 := by exact_mod_cast hcard_bad
    have h16_le : 16 * (M : ℝ) ^ 2 ≤ (ε / 4) * (p : ℝ) := by linarith
    linarith
  have hA'_bnd : ∀ z ∈ A', -((x' : ℕ) : ℝ) ≤ (z : ℝ) ∧ (z : ℝ) ≤ ((x' : ℕ) : ℝ) := by
    have hx'_eq : ((x' : ℕ) : ℝ) = (p : ℝ) ^ 2 := by
      dsimp [x']
      push_cast
      rfl
    rw [hx'_eq]
    intro z hz
    rcases Finset.mem_union.mp hz with hzA | hzS
    · have hz_abs : |(z : ℝ)| ≤ (M : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        exact_mod_cast hA_bnd z hzA
      have hM_le_p2 : (M : ℝ) ≤ (p : ℝ) ^ 2 := by linarith [h3M_lt]
      rw [abs_le] at hz_abs
      exact ⟨by linarith, by linarith⟩
    · rcases hS_gap z (Finset.sdiff_subset hzS) with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · have hεnn : 0 ≤ (1 / 2 + ε ^ 2 / 8) * (p : ℝ) ^ 2 := by positivity
        exact ⟨hlo, by linarith⟩
      · have hεnn : 0 ≤ (1 / 2 + ε ^ 2 / 8) * (p : ℝ) ^ 2 := by positivity
        exact ⟨by linarith, hhi⟩
  have hcount : (symmIntervalCount (A' : Set ℤ) (x' : ℝ) : ℝ) = (#A' : ℝ) := by
    rw [card_symmIntervalCount_of_coe_finset A' hA'_bnd]
  have hsqrt : Real.sqrt (x' : ℝ) = (p : ℝ) := by
    have hx'_eq : (x' : ℝ) = (p : ℝ) ^ 2 := by
      dsimp [x']
      push_cast
      rfl
    rw [hx'_eq, Real.sqrt_sq hp_pos.le]
  have hSc_le_A' : (#Sc : ℝ) ≤ (#A' : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.subset_union_right
  refine ⟨A', x', Finset.subset_union_left, hx_lt_x', hA'_sidon, hA'_zero, ?_⟩
  rw [hcount, hsqrt]
  exact hSc_card.trans hSc_le_A'

end OddStep

end Papers.arxiv_2602_07743
