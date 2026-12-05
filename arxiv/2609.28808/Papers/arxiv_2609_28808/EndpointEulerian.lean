module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madjid Mirzavaziri, Daniel Yaqubi, "Cyclic
   Latin Eulerian Numbers", arXiv:2609.28808, https://arxiv.org/abs/2609.28808. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Excedance
public import Papers.arxiv_2609_28808.Basic

/-!
# Endpoint-Refined Eulerian Numbers and Boundary Recurrence

Formalization of the first half of Section 7 (`def:E`, `thm:E-recursion`, and `cor:boundary`, lines
543–595) of `CLEN.tex`: the two-endpoint Eulerian count
$E(n, j, a, b)$, its recursive insertion formula along the maximum entry $n - 1$, and its
one-endpoint boundary specializations $F(n, j, 0)$ and $F(n, j, n - 1)$.

## Main declarations

- **Two-endpoint Eulerian count (`def:E`)**: `endpointEulerian`, `endpointEulerian_def`,
  `endpointEulerian_zero`, `endpointEulerian_eq_card_filter`, `endpointEulerian_succ`,
  `endpointEulerian_eq_zero_of_neg`, `endpointEulerian_eq_zero_of_ge`,
  `endpointEulerian_eq_zero_of_le_left`, `endpointEulerian_eq_zero_of_le_right`,
  `endpointEulerian_diag_eq_zero`, `card_filter_ascentCount_eq_eulerianNumber`,
  `sum_endpointEulerian_eq_card_filter_ascentCount`, `sum_endpointEulerian_eq_eulerianNumber`.
- **Two-endpoint recurrence (`thm:E-recursion`)**: `endpointEulerian_one_zero`,
  `endpointEulerian_one_eq_ite`, `endpointEulerian_rec_interior`,
  `endpointEulerian_rec_interior_nat`, `endpointEulerian_rec_front_max`,
  `endpointEulerian_rec_back_max`.
- **One-endpoint boundary formulas (`cor:boundary`)**: `oneEndpointEulerian`,
  `oneEndpointEulerian_def`, `oneEndpointEulerian_eq_card_filter`, `oneEndpointEulerian_succ`,
  `oneEndpointEulerian_pred`, `oneEndpointEulerian_zero`, `oneEndpointEulerian_one_zero_zero`,
  `oneEndpointEulerian_one_one_zero_ne_eulerianNumber`.

## Source correspondence

`CLEN.tex`, Section 7 (lines 543–595):
- Definition `def:E` (lines 546–551): `endpointEulerian` and vanishing / marginalization lemmas.
- Theorem `thm:E-recursion` (lines 561–578): `endpointEulerian_one_zero`,
  `endpointEulerian_rec_interior`, `endpointEulerian_rec_front_max`, and
  `endpointEulerian_rec_back_max`.
- Corollary `cor:boundary` (lines 582–590): `oneEndpointEulerian`, `oneEndpointEulerian_pred`, and
  `oneEndpointEulerian_zero`.

## Formalization Notes

- **Corollary `cor:boundary` (`F(n, j, 0)` at `n = 1`)**: The source states
  `F(n, j, 0) = \EN{n - 1 \atop j - 1}` without guarding `2 ≤ n` (its proof assumes `π(2)` exists
  so that `(π(1), π(2))` is an ascent). At `n = 1`, `oneEndpointEulerian 1 0 0 = 1` (whereas
  signed Eulerian convention gives `0` at `j - 1 = -1`) and `oneEndpointEulerian 1 1 0 = 0` while
  `(1 - 1).eulerianNumber 0 = 1`. Theorem `oneEndpointEulerian_zero` carries the explicit guard
  `2 ≤ n` (and `if j = 0 then 0 else ...`), and the `n = 1` counterexamples are proved in
  `oneEndpointEulerian_one_zero_zero` and `oneEndpointEulerian_one_one_zero_ne_eulerianNumber`.
- **Definition `def:E` (`n = 1` diagonal)**: Definition `def:E` assumes distinct `a, b ∈ ℤ_n`, yet
  `thm:E-recursion` uses the base case `E(1, 0, 0, 0) = 1`. Defining `endpointEulerian` without an
  `a ≠ b` side condition recovers `E(1, 0, 0, 0) = 1` while `endpointEulerian_diag_eq_zero` proves
  `E(n, j, a, a) = 0` for all `2 ≤ n`.
-/

public section

namespace Papers.arxiv_2609_28808

open LatinSquare

open scoped Papers.arxiv_2609_28808

/-! ### Two-endpoint Eulerian numbers (`def:E`) -/

section EndpointDef

/-- The two-endpoint Eulerian number $E(n, j, a, b)$ counting permutations
`π : Equiv.Perm (Fin n)` with `(π.ascentCount : ℤ) = j`, `(π ⟨0, hn⟩).val = a`, and
`(π ⟨n - 1, _⟩).val = b` (and `0` when `n = 0`). Parameterized by `j : ℤ` so `j - 1` in
recurrences needs no truncation guards. -/
@[expose] def endpointEulerian (n : ℕ) (j : ℤ) (a b : ℕ) : ℕ :=
  if hn : 0 < n then
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      (π.ascentCount : ℤ) = j ∧ (π ⟨0, hn⟩).val = a ∧
        (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val = b).card
  else 0

/-- Definitional unfolding of `endpointEulerian`. -/
lemma endpointEulerian_def (n : ℕ) (j : ℤ) (a b : ℕ) :
    endpointEulerian n j a b =
      if hn : 0 < n then
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
          (π.ascentCount : ℤ) = j ∧ (π ⟨0, hn⟩).val = a ∧
            (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val = b).card
      else 0 := by rfl

/-- At `n = 0`, `endpointEulerian 0 j a b` vanishes. -/
@[simp]
theorem endpointEulerian_zero (j : ℤ) (a b : ℕ) : endpointEulerian 0 j a b = 0 := by
  simp [endpointEulerian_def]

/-- For `1 ≤ n`, `endpointEulerian n j a b` is the cardinality of the matching filtered
permutation set on `Fin n`. -/
theorem endpointEulerian_eq_card_filter {n : ℕ} (hn : 1 ≤ n) (j : ℤ) (a b : ℕ) :
    endpointEulerian n j a b =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        (π.ascentCount : ℤ) = j ∧ (π ⟨0, hn⟩).val = a ∧
          (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val = b).card := by
  rw [endpointEulerian_def]
  split_ifs
  · rfl
  · omega

/-- Specialization of `endpointEulerian` to `m + 1` in terms of `0` and `Fin.last m`. -/
theorem endpointEulerian_succ (m : ℕ) (j : ℤ) (a b : ℕ) :
    endpointEulerian (m + 1) j a b =
      (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦
        (π.ascentCount : ℤ) = j ∧ (π 0).val = a ∧ (π (Fin.last m)).val = b).card := by
  rw [endpointEulerian_eq_card_filter (Nat.succ_pos m)]; rfl

/-- For every negative integer `j < 0`, `endpointEulerian n j a b = 0`. -/
theorem endpointEulerian_eq_zero_of_neg {n : ℕ} {j : ℤ} (hj : j < 0) (a b : ℕ) :
    endpointEulerian n j a b = 0 := by
  by_cases hn : 0 < n
  · rw [endpointEulerian_eq_card_filter hn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hπ; have hnn : (0 : ℤ) ≤ (π.ascentCount : ℤ) := Nat.cast_nonneg _; omega
  · obtain rfl : n = 0 := by omega
    exact endpointEulerian_zero j a b

/-- For `1 ≤ n` and `n ≤ j`, `endpointEulerian n j a b = 0` since `π.ascentCount ≤ n - 1`. -/
theorem endpointEulerian_eq_zero_of_ge {n : ℕ} (hn : 1 ≤ n) {j : ℤ} (hj : (n : ℤ) ≤ j)
    (a b : ℕ) : endpointEulerian n j a b = 0 := by
  rw [endpointEulerian_eq_card_filter hn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _ hπ; have hle := Equiv.Perm.ascentCount_le_pred π; omega

/-- If `n ≤ a`, `endpointEulerian n j a b = 0`. -/
theorem endpointEulerian_eq_zero_of_le_left {n : ℕ} {j : ℤ} {a : ℕ} (ha : n ≤ a) (b : ℕ) :
    endpointEulerian n j a b = 0 := by
  by_cases hn : 0 < n
  · rw [endpointEulerian_eq_card_filter hn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hπ; have hlt := (π ⟨0, hn⟩).isLt; omega
  · obtain rfl : n = 0 := by omega
    exact endpointEulerian_zero j a b

/-- If `n ≤ b`, `endpointEulerian n j a b = 0`. -/
theorem endpointEulerian_eq_zero_of_le_right {n : ℕ} {j : ℤ} (a : ℕ) {b : ℕ} (hb : n ≤ b) :
    endpointEulerian n j a b = 0 := by
  by_cases hn : 0 < n
  · rw [endpointEulerian_eq_card_filter hn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hπ; have hlt := (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).isLt; omega
  · obtain rfl : n = 0 := by omega
    exact endpointEulerian_zero j a b

/-- For `2 ≤ n`, the endpoints `0` and `n - 1` are distinct, so `endpointEulerian n j a a = 0`. -/
theorem endpointEulerian_diag_eq_zero {n : ℕ} (hn : 2 ≤ n) (j : ℤ) (a : ℕ) :
    endpointEulerian n j a a = 0 := by
  have hn1 : 1 ≤ n := by omega
  rw [endpointEulerian_eq_card_filter hn1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _ hπ
  have hne : (⟨0, hn1⟩ : Fin n) ≠ ⟨n - 1, Nat.sub_lt hn1 Nat.one_pos⟩ := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp at hv; omega
  exact hne (π.injective (Fin.ext (hπ.2.1.trans hπ.2.2.symm)))

/-- Permutations on `Fin n` with `k` ascents are counted by `n.eulerianNumber k`, via reversal
`σ ↦ σ * Fin.revPerm`. -/
theorem card_filter_ascentCount_eq_eulerianNumber (n k : ℕ) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π.ascentCount = k).card =
      n.eulerianNumber k := by
  rw [← Equiv.Perm.card_filter_descentCount_eq_eulerianNumber n k]; symm
  refine Finset.card_bij (fun σ _ ↦ σ * Fin.revPerm) ?_ (fun _ _ _ _ h ↦ mul_right_cancel h) ?_
  · intro σ hσ; rw [Finset.mem_filter] at hσ ⊢
    exact ⟨Finset.mem_univ _, (Equiv.Perm.ascentCount_mul_revPerm σ).trans hσ.2⟩
  · intro π hπ; rw [Finset.mem_filter] at hπ
    refine ⟨π * Fin.revPerm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hinv : π * Fin.revPerm * Fin.revPerm = π := by
        ext i; simp [Equiv.Perm.mul_apply, Fin.revPerm_apply]
      rw [← Equiv.Perm.ascentCount_mul_revPerm, hinv]; exact hπ.2
    · ext i; simp [Equiv.Perm.mul_apply, Fin.revPerm_apply]

private lemma sum_range_ite_eq {n : ℕ} (v : Fin n) (P : Prop) [Decidable P] :
    (∑ x ∈ Finset.range n, if P ∧ v.val = x then 1 else 0) = if P then 1 else 0 := by
  by_cases hP : P
  · simp only [hP, true_and, ite_true]
    rw [Finset.sum_eq_single v.val
      (fun x _ hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hx)
      (fun h ↦ absurd (Finset.mem_range.mpr v.isLt) h)]
    simp
  · simp [hP]

/-- Summing `endpointEulerian n j a b` over all `a, b ∈ Finset.range n` (`1 ≤ n`) counts
permutations in `Equiv.Perm (Fin n)` with `(π.ascentCount : ℤ) = j`. -/
theorem sum_endpointEulerian_eq_card_filter_ascentCount {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, endpointEulerian n j a b =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ (π.ascentCount : ℤ) = j).card := by
  simp_rw [endpointEulerian_eq_card_filter hn, Finset.card_filter]
  have hswap : ∀ a : ℕ,
      (∑ b ∈ Finset.range n, ∑ π : Equiv.Perm (Fin n),
          if (π.ascentCount : ℤ) = j ∧ (π ⟨0, hn⟩).val = a ∧
              (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val = b then 1 else 0) =
        ∑ π : Equiv.Perm (Fin n), ∑ b ∈ Finset.range n,
          if (π.ascentCount : ℤ) = j ∧ (π ⟨0, hn⟩).val = a ∧
              (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val = b then 1 else 0 :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have h1 : ∀ a : ℕ,
      (∑ b ∈ Finset.range n,
          if ((π.ascentCount : ℤ) = j ∧ (π ⟨0, hn⟩).val = a) ∧
              (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val = b then 1 else 0) =
        if (π.ascentCount : ℤ) = j ∧ (π ⟨0, hn⟩).val = a then 1 else 0 := fun a ↦
    sum_range_ite_eq (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
      ((π.ascentCount : ℤ) = j ∧ (π ⟨0, hn⟩).val = a)
  simp_rw [and_assoc] at h1 ⊢; simp_rw [h1]
  exact sum_range_ite_eq (π ⟨0, hn⟩) ((π.ascentCount : ℤ) = j)

/-- For `1 ≤ n` and `0 ≤ j`, summing `endpointEulerian n j a b` over all `a, b < n` gives the
Eulerian number `n.eulerianNumber j.toNat`. -/
theorem sum_endpointEulerian_eq_eulerianNumber {n : ℕ} (hn : 1 ≤ n) {j : ℤ} (hj : 0 ≤ j) :
    ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, endpointEulerian n j a b =
      n.eulerianNumber j.toNat := by
  rw [sum_endpointEulerian_eq_card_filter_ascentCount hn j,
    ← card_filter_ascentCount_eq_eulerianNumber n j.toNat]
  congr 1; ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

end EndpointDef

/-! ### Base case and insertion recurrence -/

section InsertionRec

private lemma perm_fin_one_eq_one (π : Equiv.Perm (Fin 1)) : π = 1 :=
  Equiv.Perm.ext fun i ↦ Fin.ext (by
    have h1 := (π i).isLt
    have h2 := ((1 : Equiv.Perm (Fin 1)) i).isLt
    omega)

/-- Base case evaluation of `endpointEulerian` at `n = 1`: `E(1, 0, 0, 0) = 1`. -/
theorem endpointEulerian_one_zero : endpointEulerian 1 0 0 0 = 1 := by
  rw [endpointEulerian_succ 0, Finset.card_eq_one]
  exact ⟨1, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨by simp [Equiv.Perm.ascentCount_one], fun π _ ↦ perm_fin_one_eq_one π⟩⟩

/-- Full closed-form evaluation of `endpointEulerian 1 j a b`. -/
theorem endpointEulerian_one_eq_ite (j : ℤ) (a b : ℕ) :
    endpointEulerian 1 j a b = if j = 0 ∧ a = 0 ∧ b = 0 then 1 else 0 := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl, rfl⟩; exact endpointEulerian_one_zero
  · rw [endpointEulerian_succ 0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hπ; obtain rfl := perm_fin_one_eq_one π
    simp only [Equiv.Perm.ascentCount_one, Nat.cast_zero, Equiv.Perm.one_apply, Fin.val_zero] at hπ
    exact h ⟨hπ.1.symm, hπ.2.1.symm, hπ.2.2.symm⟩

private def insertPosEquiv {m : ℕ} (p : Fin (m + 2)) : Option (Fin (m + 1)) ≃ Fin (m + 2) where
  toFun
    | none => p
    | some i => p.succAbove i
  invFun := p.insertNth none some
  left_inv x := by cases x <;> simp
  right_inv x := by
    by_cases hx : x = p
    · subst hx; simp
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx; simp

private def insertMax {m : ℕ} (π' : Equiv.Perm (Fin (m + 1))) (p : Fin (m + 2)) :
    Equiv.Perm (Fin (m + 2)) :=
  (insertPosEquiv p).symm.trans ((Equiv.optionCongr π').trans (insertPosEquiv (Fin.last (m + 1))))

private lemma insertMax_apply_self {m : ℕ} (π' : Equiv.Perm (Fin (m + 1))) (p : Fin (m + 2)) :
    insertMax π' p p = Fin.last (m + 1) := by
  simp [insertMax, insertPosEquiv]

private lemma insertMax_apply_succAbove {m : ℕ} (π' : Equiv.Perm (Fin (m + 1)))
    (p : Fin (m + 2)) (i : Fin (m + 1)) :
    insertMax π' p (p.succAbove i) = (π' i).castSucc := by
  have h1 : (insertPosEquiv p).symm (p.succAbove i) = some i :=
    (insertPosEquiv p).symm_apply_eq.mpr rfl
  have h2 : insertPosEquiv (Fin.last (m + 1)) (some (π' i)) = (π' i).castSucc := by
    change (Fin.last (m + 1)).succAbove (π' i) = (π' i).castSucc; rw [Fin.succAbove_last]
  simp only [insertMax, Equiv.trans_apply, h1, Equiv.optionCongr_apply, Option.map_some, h2]

private lemma insertMax_injective (m : ℕ) :
    Function.Injective (fun xp : Equiv.Perm (Fin (m + 1)) × Fin (m + 2) ↦ insertMax xp.1 xp.2) := by
  rintro ⟨π₁, p₁⟩ ⟨π₂, p₂⟩ h
  have hp : p₁ = p₂ := by
    have hv := congrArg (fun f : Equiv.Perm (Fin (m + 2)) ↦ f p₁) h
    dsimp at hv
    rw [insertMax_apply_self, ← insertMax_apply_self π₂ p₂] at hv
    exact ((insertMax π₂ p₂).injective hv).symm
  subst hp
  congr 1; apply Equiv.Perm.ext; intro i
  have hv := congrArg (fun f : Equiv.Perm (Fin (m + 2)) ↦ f (p₁.succAbove i)) h
  dsimp at hv
  rw [insertMax_apply_succAbove, insertMax_apply_succAbove] at hv
  exact Fin.castSucc_inj.mp hv

private noncomputable def insertMaxEquiv (m : ℕ) :
    Equiv.Perm (Fin (m + 1)) × Fin (m + 2) ≃ Equiv.Perm (Fin (m + 2)) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨insertMax_injective m, by
    simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ]
    ring⟩)

private lemma insertMax_zero_endpoints {m : ℕ} (π' : Equiv.Perm (Fin (m + 1))) :
    (insertMax π' 0 0).val = m + 1 ∧
      (insertMax π' 0 (Fin.last (m + 1))).val = (π' (Fin.last m)).val := by
  refine ⟨by rw [insertMax_apply_self, Fin.val_last], ?_⟩
  have hl : (Fin.last (m + 1) : Fin (m + 2)) = (0 : Fin (m + 2)).succAbove (Fin.last m) := by
    rw [Fin.succAbove_zero, Fin.succ_last]
  rw [hl, insertMax_apply_succAbove, Fin.val_castSucc]

private lemma insertMax_last_endpoints {m : ℕ} (π' : Equiv.Perm (Fin (m + 1))) :
    (insertMax π' (Fin.last (m + 1)) 0).val = (π' 0).val ∧
      (insertMax π' (Fin.last (m + 1)) (Fin.last (m + 1))).val = m + 1 := by
  refine ⟨?_, by rw [insertMax_apply_self, Fin.val_last]⟩
  have h0 : (0 : Fin (m + 2)) = (Fin.last (m + 1)).succAbove 0 := by
    rw [Fin.succAbove_last, Fin.castSucc_zero]
  rw [h0, insertMax_apply_succAbove, Fin.val_castSucc]

private lemma insertMax_interior_endpoints {m : ℕ} (π' : Equiv.Perm (Fin (m + 1))) (k : Fin m) :
    (insertMax π' k.castSucc.succ 0).val = (π' 0).val ∧
      (insertMax π' k.castSucc.succ (Fin.last (m + 1))).val = (π' (Fin.last m)).val := by
  refine ⟨?_, ?_⟩
  · have h0 : (0 : Fin (m + 2)) = k.castSucc.succ.succAbove 0 := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp), Fin.castSucc_zero]
    rw [h0, insertMax_apply_succAbove, Fin.val_castSucc]
  · have hle : k.castSucc.succ ≤ (Fin.last m).castSucc := by
      rw [Fin.le_def]; simp [Fin.val_last]
    have hl : (Fin.last (m + 1) : Fin (m + 2)) = k.castSucc.succ.succAbove (Fin.last m) := by
      rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succ_last]
    rw [hl, insertMax_apply_succAbove, Fin.val_castSucc]

private lemma ascentCount_insertMax_zero {m : ℕ} (π' : Equiv.Perm (Fin (m + 1))) :
    (insertMax π' 0).ascentCount = π'.ascentCount := by
  rcases m with _ | r
  · rw [Equiv.Perm.ascentCount_one, Equiv.Perm.ascentCount_succ_eq_card_filter,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _; obtain rfl : j = 0 := Subsingleton.elim j 0
    have h1 : (1 : Fin 2) = (0 : Fin 2).succAbove 0 := by
      rw [Fin.succAbove_zero, Fin.succ_zero_eq_one]
    rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, insertMax_apply_self, h1,
      insertMax_apply_succAbove, not_lt]
    exact Fin.le_last _
  · rw [Equiv.Perm.ascentCount_succ_eq_card_filter, Equiv.Perm.ascentCount_succ_eq_card_filter,
      Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    have h0 : (if insertMax π' 0 0 < insertMax π' 0 (0 : Fin (r + 2)).succ then 1 else 0) = 0 := by
      have h1 : (0 : Fin (r + 2)).succ = (0 : Fin (r + 3)).succAbove 0 := by rw [Fin.succAbove_zero]
      rw [insertMax_apply_self, h1, insertMax_apply_succAbove]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.le_last _) (not_le.mpr h)
    rw [Fin.castSucc_zero, h0, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcs : k.succ.castSucc = (0 : Fin (r + 3)).succAbove k.castSucc := by
      rw [Fin.succAbove_zero, Fin.castSucc_succ]
    have hss : k.succ.succ = (0 : Fin (r + 3)).succAbove k.succ := by rw [Fin.succAbove_zero]
    simp only [hcs, hss, insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff]

private lemma ascentCount_insertMax_last {m : ℕ} (π' : Equiv.Perm (Fin (m + 1))) :
    (insertMax π' (Fin.last (m + 1))).ascentCount = π'.ascentCount + 1 := by
  rcases m with _ | r
  · rw [Equiv.Perm.ascentCount_one, Equiv.Perm.ascentCount_succ_eq_card_filter,
      Finset.card_eq_one]
    refine ⟨0, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun j _ ↦ Subsingleton.elim j 0⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_zero,
      Fin.succ_zero_eq_one]
    change insertMax π' (Fin.last 1) ((Fin.last 1).succAbove 0) <
      insertMax π' (Fin.last 1) (Fin.last 1)
    rw [insertMax_apply_succAbove, insertMax_apply_self]
    exact Fin.castSucc_lt_last _
  · rw [Equiv.Perm.ascentCount_succ_eq_card_filter, Equiv.Perm.ascentCount_succ_eq_card_filter,
      Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    have hlast : (if insertMax π' (Fin.last (r + 2)) (Fin.last (r + 1)).castSucc <
        insertMax π' (Fin.last (r + 2)) (Fin.last (r + 1)).succ then 1 else 0) = 1 := by
      have hcs : (Fin.last (r + 1)).castSucc =
          (Fin.last (r + 2)).succAbove (Fin.last (r + 1)) := by rw [Fin.succAbove_last]
      rw [hcs, Fin.succ_last, insertMax_apply_succAbove, insertMax_apply_self]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (Fin.castSucc_lt_last _) h
    rw [hlast]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcs : k.castSucc.castSucc = (Fin.last (r + 2)).succAbove k.castSucc := by
      rw [Fin.succAbove_last]
    have hss : k.castSucc.succ = (Fin.last (r + 2)).succAbove k.succ := by
      rw [Fin.succAbove_last, Fin.castSucc_succ]
    simp only [hcs, hss, insertMax_apply_succAbove, Fin.castSucc_lt_castSucc_iff]

private lemma ascentCount_insertMax_interior {m : ℕ} (π' : Equiv.Perm (Fin (m + 1))) (k : Fin m) :
    (insertMax π' k.castSucc.succ).ascentCount =
      if k.castSucc ∈ π'.ascentSet then π'.ascentCount else π'.ascentCount + 1 := by
  simp only [Equiv.Perm.castSucc_mem_ascentSet_iff, Equiv.Perm.ascentCount_succ_eq_card_filter]
  let S : Finset (Fin (m + 1)) := Finset.univ.filter fun j : Fin (m + 1) ↦
    insertMax π' k.castSucc.succ j.castSucc < insertMax π' k.castSucc.succ j.succ
  let S' : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ π' i.castSucc < π' i.succ
  have hmem_iff : ∀ i : Fin m, (k.succ.succAbove i ∈ S) ↔ (i = k ∨ i ∈ S') := fun i ↦ by
    simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_trichotomy k i with hki | rfl | hik
    · rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)]
      have h1 : i.succ.castSucc = k.castSucc.succ.succAbove i.castSucc := by
        rw [← Fin.succ_castSucc,
          Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)]
      have h2 : i.succ.succ = k.castSucc.succ.succAbove i.succ := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)]
      rw [h1, h2, insertMax_apply_succAbove, insertMax_apply_succAbove,
        Fin.castSucc_lt_castSucc_iff]
      exact ⟨Or.inr, fun h ↦ h.elim (fun he ↦ absurd he hki.ne') id⟩
    · rw [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
      have h1 : k.castSucc.castSucc = k.castSucc.succ.succAbove k.castSucc := by
        rw [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
      rw [h1, insertMax_apply_succAbove, insertMax_apply_self]
      simp [Fin.castSucc_lt_last]
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; omega)]
      have h1 : i.castSucc.castSucc = k.castSucc.succ.succAbove i.castSucc := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; omega)]
      have h2 : i.castSucc.succ = k.castSucc.succ.succAbove i.succ := by
        rw [← Fin.castSucc_succ,
          Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; omega)]
      rw [h1, h2, insertMax_apply_succAbove, insertMax_apply_succAbove,
        Fin.castSucc_lt_castSucc_iff]
      exact ⟨Or.inr, fun h ↦ h.elim (fun he ↦ absurd he hik.ne) id⟩
  have hk_not_mem : k.succ ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    have h2 : k.succ.succ = k.castSucc.succ.succAbove k.succ := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp)]
    rw [Fin.castSucc_succ, insertMax_apply_self, h2, insertMax_apply_succAbove]
    exact Fin.le_last _
  have hS : S = (insert k S').map ⟨k.succ.succAbove, Fin.succAbove_right_injective⟩ := by
    ext j; simp only [Finset.mem_map, Finset.mem_insert, Function.Embedding.coeFn_mk]
    constructor
    · intro hj
      have hne : j ≠ k.succ := fun h ↦ hk_not_mem (h ▸ hj)
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
      exact ⟨i, (hmem_iff i).mp (hi ▸ hj), hi⟩
    · rintro ⟨i, hi, rfl⟩; exact (hmem_iff i).mpr hi
  change S.card = if π' k.castSucc < π' k.succ then S'.card else S'.card + 1
  rw [hS, Finset.card_map]
  split_ifs with hkS'
  · have hkmem : k ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkS'⟩
    rw [Finset.insert_eq_of_mem hkmem]
  · exact Finset.card_insert_of_notMem fun h ↦ hkS' (Finset.mem_filter.mp h).2

private lemma sum_fin_succ_succ {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Fin (m + 2) → M) :
    ∑ p : Fin (m + 2), f p = f 0 + f (Fin.last (m + 1)) + ∑ k : Fin m, f k.castSucc.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hcast : (∑ k : Fin m, f k.castSucc.succ) = ∑ k : Fin m, f k.succ.castSucc :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Fin.castSucc_succ]
  rw [hcast, Fin.succ_last]; abel

private lemma card_filter_insertMax_eq_sum {m : ℕ}
    (P : Equiv.Perm (Fin (m + 2)) → Prop) [DecidablePred P] :
    ((Finset.univ.filter P).card : ℤ) =
      ∑ π' : Equiv.Perm (Fin (m + 1)), ∑ p : Fin (m + 2),
        if P (insertMax π' p) then (1 : ℤ) else 0 := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← Equiv.sum_comp (insertMaxEquiv m) fun π ↦ if P π then (1 : ℤ) else 0,
    Fintype.sum_prod_type]
  rfl

private lemma sum_interior_ascent_count {m : ℕ} (π' : Equiv.Perm (Fin (m + 1))) (j : ℤ) :
    (∑ k : Fin m,
        if (if k.castSucc ∈ π'.ascentSet then (π'.ascentCount : ℤ)
            else (π'.ascentCount : ℤ) + 1) = j then (1 : ℤ) else 0) =
      j * (if (π'.ascentCount : ℤ) = j then 1 else 0) +
        ((m : ℤ) + 1 - j) * (if (π'.ascentCount : ℤ) = j - 1 then 1 else 0) := by
  have hcard : (Finset.univ.filter fun k : Fin m ↦ k.castSucc ∈ π'.ascentSet).card =
      π'.ascentCount := by
    rw [Equiv.Perm.ascentCount_succ_eq_card_filter]
    congr 1; ext k; rw [Finset.mem_filter, Finset.mem_filter, Equiv.Perm.castSucc_mem_ascentSet_iff]
  have hsum_asc : (∑ k : Fin m, if k.castSucc ∈ π'.ascentSet then (1 : ℤ) else 0) =
      (π'.ascentCount : ℤ) := by rw [Finset.sum_boole, hcard]
  have hsum_not : (∑ k : Fin m, if k.castSucc ∉ π'.ascentSet then (1 : ℤ) else 0) =
      (m : ℤ) - (π'.ascentCount : ℤ) := by
    have h1 : ∀ k : Fin m, ((if k.castSucc ∈ π'.ascentSet then (1 : ℤ) else 0) +
        if k.castSucc ∉ π'.ascentSet then (1 : ℤ) else 0) = 1 := fun k ↦ by
      by_cases hk : k.castSucc ∈ π'.ascentSet <;> simp [hk]
    have hpart : (∑ k : Fin m, if k.castSucc ∈ π'.ascentSet then (1 : ℤ) else 0) +
        (∑ k : Fin m, if k.castSucc ∉ π'.ascentSet then (1 : ℤ) else 0) = (m : ℤ) := by
      rw [← Finset.sum_add_distrib]; simp_rw [h1]; simp
    linarith [hsum_asc]
  have hsplit : ∀ k : Fin m,
      (if (if k.castSucc ∈ π'.ascentSet then (π'.ascentCount : ℤ)
          else (π'.ascentCount : ℤ) + 1) = j then (1 : ℤ) else 0) =
        (if (π'.ascentCount : ℤ) = j then (1 : ℤ) else 0) *
            (if k.castSucc ∈ π'.ascentSet then 1 else 0) +
          (if (π'.ascentCount : ℤ) = j - 1 then (1 : ℤ) else 0) *
            (if k.castSucc ∉ π'.ascentSet then 1 else 0) := fun k ↦ by
    by_cases hk : k.castSucc ∈ π'.ascentSet <;> simp [hk]; split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_asc, hsum_not]
  by_cases hj1 : (π'.ascentCount : ℤ) = j
  · have hj2 : j ≠ j - 1 := by omega
    simp only [hj1, hj2, ite_true, ite_false]
    ring
  · by_cases hj2 : (π'.ascentCount : ℤ) = j - 1
    · have hj1' : j - 1 ≠ j := by omega
      simp only [hj2, hj1', ite_true, ite_false]
      ring
    · simp [hj1, hj2]

/-- Interior insertion recurrence for `endpointEulerian`: for `2 ≤ n` and `a, b < n - 1`,
`(E(n, j, a, b) : ℤ) = j * E(n - 1, j, a, b) + (n - 1 - j) * E(n - 1, j - 1, a, b)`. -/
theorem endpointEulerian_rec_interior {n : ℕ} (hn : 2 ≤ n) (j : ℤ) {a b : ℕ}
    (ha : a < n - 1) (hb : b < n - 1) :
    (endpointEulerian n j a b : ℤ) =
      j * (endpointEulerian (n - 1) j a b : ℤ) +
        ((n : ℤ) - 1 - j) * (endpointEulerian (n - 1) (j - 1) a b : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have ha' : a < m + 1 := by omega
  have hb' : b < m + 1 := by omega
  have hn_cast : ((m + 2 : ℕ) : ℤ) - 1 - j = (m : ℤ) + 1 - j := by omega
  rw [show m + 2 - 1 = m + 1 from rfl, endpointEulerian_succ (m + 1),
    endpointEulerian_succ m, endpointEulerian_succ m, hn_cast, card_filter_insertMax_eq_sum]
  have hsplit :
      (∑ π' : Equiv.Perm (Fin (m + 1)), ∑ p : Fin (m + 2),
          if ((insertMax π' p).ascentCount : ℤ) = j ∧ (insertMax π' p 0).val = a ∧
              (insertMax π' p (Fin.last (m + 1))).val = b then (1 : ℤ) else 0) =
        ∑ π' : Equiv.Perm (Fin (m + 1)),
          if (π' 0).val = a ∧ (π' (Fin.last m)).val = b then
            ∑ k : Fin m,
              if (if k.castSucc ∈ π'.ascentSet then (π'.ascentCount : ℤ)
                  else (π'.ascentCount : ℤ) + 1) = j then (1 : ℤ) else 0
          else 0 := by
    refine Finset.sum_congr rfl fun π' _ ↦ ?_
    rw [sum_fin_succ_succ]
    have h0 :
        (if ((insertMax π' 0).ascentCount : ℤ) = j ∧ (insertMax π' 0 0).val = a ∧
            (insertMax π' 0 (Fin.last (m + 1))).val = b then (1 : ℤ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd ((insertMax_zero_endpoints π').1.symm.trans h.2.1) ha'.ne'
    have hlast :
        (if ((insertMax π' (Fin.last (m + 1))).ascentCount : ℤ) = j ∧
            (insertMax π' (Fin.last (m + 1)) 0).val = a ∧
            (insertMax π' (Fin.last (m + 1)) (Fin.last (m + 1))).val = b
            then (1 : ℤ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd ((insertMax_last_endpoints π').2.symm.trans h.2.2) hb'.ne'
    rw [h0, hlast, zero_add, zero_add]
    by_cases hend : (π' 0).val = a ∧ (π' (Fin.last m)).val = b
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hend h]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have he := insertMax_interior_endpoints π' k
      simp only [ascentCount_insertMax_interior π' k, he.1, he.2, hend, and_self, and_true]
      by_cases hk : k.castSucc ∈ π'.ascentSet
      · simp [hk]
      · simp [hk, Nat.cast_add, Nat.cast_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hend]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [ite_eq_right_iff]; intro h
      have he := insertMax_interior_endpoints π' k
      exact absurd ⟨he.1 ▸ h.2.1, he.2 ▸ h.2.2⟩ hend
  rw [hsplit]; simp_rw [sum_interior_ascent_count]
  have hrewrite :
      (∑ π' : Equiv.Perm (Fin (m + 1)),
          if (π' 0).val = a ∧ (π' (Fin.last m)).val = b then
            j * (if (π'.ascentCount : ℤ) = j then 1 else 0) +
              ((m : ℤ) + 1 - j) * (if (π'.ascentCount : ℤ) = j - 1 then 1 else 0)
          else 0) =
        j * (∑ π' : Equiv.Perm (Fin (m + 1)),
            if (π'.ascentCount : ℤ) = j ∧ (π' 0).val = a ∧ (π' (Fin.last m)).val = b
              then (1 : ℤ) else 0) +
          ((m : ℤ) + 1 - j) * (∑ π' : Equiv.Perm (Fin (m + 1)),
            if (π'.ascentCount : ℤ) = j - 1 ∧ (π' 0).val = a ∧ (π' (Fin.last m)).val = b
              then (1 : ℤ) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π' _ ↦ ?_
    by_cases hend : (π' 0).val = a ∧ (π' (Fin.last m)).val = b <;> simp [hend]
  rw [hrewrite, Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Natural-number specialization of `endpointEulerian_rec_interior` for `j : ℕ` with `j < n`. -/
theorem endpointEulerian_rec_interior_nat {n : ℕ} (hn : 2 ≤ n) {j a b : ℕ} (hj : j < n)
    (ha : a < n - 1) (hb : b < n - 1) :
    endpointEulerian n j a b =
      j * endpointEulerian (n - 1) j a b +
        (n - 1 - j) * endpointEulerian (n - 1) ((j : ℤ) - 1) a b := by
  have hint := endpointEulerian_rec_interior hn (j : ℤ) ha hb
  have hcast : ((n : ℤ) - 1 - (j : ℤ)) = ((n - 1 - j : ℕ) : ℤ) := by omega
  rw [hcast] at hint
  exact Int.ofNat.inj (by simpa [Nat.cast_add, Nat.cast_mul] using hint)

private lemma sum_endpointEulerian_left {n : ℕ} (hn : 1 ≤ n) (j : ℤ) (b : ℕ) :
    ∑ a ∈ Finset.range n, endpointEulerian n j a b =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        (π.ascentCount : ℤ) = j ∧ (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val = b).card := by
  simp_rw [endpointEulerian_eq_card_filter hn, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hiff : ∀ a : ℕ, ((π.ascentCount : ℤ) = j ∧ (π ⟨0, hn⟩).val = a ∧
      (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val = b) ↔
      ((π.ascentCount : ℤ) = j ∧ (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val = b) ∧
        (π ⟨0, hn⟩).val = a := fun _ ↦ by tauto
  simp_rw [hiff]
  exact sum_range_ite_eq (π ⟨0, hn⟩)
    ((π.ascentCount : ℤ) = j ∧ (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val = b)

/-- Front-maximum insertion recurrence for `endpointEulerian`: for `2 ≤ n` and any `b : ℕ`,
`E(n, j, n - 1, b) = ∑ a' ∈ Finset.range (n - 1), E(n - 1, j, a', b)`. -/
theorem endpointEulerian_rec_front_max {n : ℕ} (hn : 2 ≤ n) (j : ℤ) (b : ℕ) :
    endpointEulerian n j (n - 1) b =
      ∑ a' ∈ Finset.range (n - 1), endpointEulerian (n - 1) j a' b := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 from rfl, endpointEulerian_succ (m + 1),
    sum_endpointEulerian_left (Nat.succ_pos m) j b, ← @Nat.cast_inj ℤ,
    card_filter_insertMax_eq_sum]
  have hsum :
      (∑ π' : Equiv.Perm (Fin (m + 1)), ∑ p : Fin (m + 2),
          if ((insertMax π' p).ascentCount : ℤ) = j ∧ (insertMax π' p 0).val = m + 1 ∧
              (insertMax π' p (Fin.last (m + 1))).val = b then (1 : ℤ) else 0) =
        ∑ π' : Equiv.Perm (Fin (m + 1)),
          if (π'.ascentCount : ℤ) = j ∧ (π' (Fin.last m)).val = b then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun π' _ ↦ ?_
    rw [Fin.sum_univ_succ]
    have hrest :
        ∑ k : Fin (m + 1),
            (if ((insertMax π' k.succ).ascentCount : ℤ) = j ∧ (insertMax π' k.succ 0).val = m + 1 ∧
                (insertMax π' k.succ (Fin.last (m + 1))).val = b
              then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [ite_eq_right_iff]; intro h
      have heq : insertMax π' k.succ 0 = insertMax π' k.succ k.succ :=
        Fin.ext (by rw [insertMax_apply_self, Fin.val_last, h.2.1])
      exact absurd ((insertMax π' k.succ).injective heq).symm (Fin.succ_ne_zero k)
    have h0 := insertMax_zero_endpoints π'
    rw [hrest, add_zero, ascentCount_insertMax_zero, h0.1, h0.2]; simp
  rw [hsum, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; rfl

/-- Back-maximum insertion recurrence for `endpointEulerian`: for `2 ≤ n` and any `a : ℕ`,
`E(n, j, a, n - 1) = ∑ b' ∈ Finset.range (n - 1), E(n - 1, j - 1, a, b')`. -/
theorem endpointEulerian_rec_back_max {n : ℕ} (hn : 2 ≤ n) (j : ℤ) (a : ℕ) :
    endpointEulerian n j a (n - 1) =
      ∑ b' ∈ Finset.range (n - 1), endpointEulerian (n - 1) (j - 1) a b' := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 from rfl, endpointEulerian_succ (m + 1)]
  have hsum_right :
      ∑ b' ∈ Finset.range (m + 1), endpointEulerian (m + 1) (j - 1) a b' =
        (Finset.univ.filter fun π' : Equiv.Perm (Fin (m + 1)) ↦
          (π'.ascentCount : ℤ) = j - 1 ∧ (π' 0).val = a).card := by
    simp_rw [endpointEulerian_succ m, Finset.card_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π' _ ↦ ?_
    simpa [and_assoc] using sum_range_ite_eq (π' (Fin.last m))
      ((π'.ascentCount : ℤ) = j - 1 ∧ (π' 0).val = a)
  rw [hsum_right, ← @Nat.cast_inj ℤ, card_filter_insertMax_eq_sum]
  have hsum :
      (∑ π' : Equiv.Perm (Fin (m + 1)), ∑ p : Fin (m + 2),
          if ((insertMax π' p).ascentCount : ℤ) = j ∧ (insertMax π' p 0).val = a ∧
              (insertMax π' p (Fin.last (m + 1))).val = m + 1 then (1 : ℤ) else 0) =
        ∑ π' : Equiv.Perm (Fin (m + 1)),
          if (π'.ascentCount : ℤ) = j - 1 ∧ (π' 0).val = a then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun π' _ ↦ ?_
    rw [Fin.sum_univ_castSucc]
    have hrest :
        ∑ k : Fin (m + 1),
            (if ((insertMax π' k.castSucc).ascentCount : ℤ) = j ∧
                (insertMax π' k.castSucc 0).val = a ∧
                (insertMax π' k.castSucc (Fin.last (m + 1))).val = m + 1
              then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [ite_eq_right_iff]; intro h
      have heq : insertMax π' k.castSucc (Fin.last (m + 1)) =
          insertMax π' k.castSucc k.castSucc :=
        Fin.ext (by rw [insertMax_apply_self, Fin.val_last, h.2.2])
      exact absurd ((insertMax π' k.castSucc).injective heq).symm (Fin.castSucc_lt_last k).ne
    have hl := insertMax_last_endpoints π'
    rw [hrest, zero_add, ascentCount_insertMax_last, hl.1, hl.2]
    simp only [Nat.cast_add, Nat.cast_one, and_true]
    split_ifs <;> omega
  rw [hsum, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

end InsertionRec

/-! ### One-endpoint boundary formulas -/

section Boundary

/-- The one-endpoint Eulerian count $F(n, j, a) = \sum_{b = 0}^{n - 1} E(n, j, a, b)$. -/
def oneEndpointEulerian (n : ℕ) (j : ℤ) (a : ℕ) : ℕ :=
  ∑ b ∈ Finset.range n, endpointEulerian n j a b

/-- Definitional unfolding of `oneEndpointEulerian`. -/
lemma oneEndpointEulerian_def (n : ℕ) (j : ℤ) (a : ℕ) :
    oneEndpointEulerian n j a = ∑ b ∈ Finset.range n, endpointEulerian n j a b := by rfl

/-- Filter characterization of `oneEndpointEulerian n j a` for `1 ≤ n`. -/
theorem oneEndpointEulerian_eq_card_filter {n : ℕ} (hn : 1 ≤ n) (j : ℤ) (a : ℕ) :
    oneEndpointEulerian n j a =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        (π.ascentCount : ℤ) = j ∧ (π ⟨0, hn⟩).val = a).card := by
  rw [oneEndpointEulerian_def]
  simp_rw [endpointEulerian_eq_card_filter hn, Finset.card_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simpa [and_assoc] using sum_range_ite_eq (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
    ((π.ascentCount : ℤ) = j ∧ (π ⟨0, hn⟩).val = a)

/-- Specialization of `oneEndpointEulerian` to `m + 1`. -/
theorem oneEndpointEulerian_succ (m : ℕ) (j : ℤ) (a : ℕ) :
    oneEndpointEulerian (m + 1) j a =
      (Finset.univ.filter fun π : Equiv.Perm (Fin (m + 1)) ↦
        (π.ascentCount : ℤ) = j ∧ (π 0).val = a).card := by
  rw [oneEndpointEulerian_eq_card_filter (Nat.succ_pos m)]; rfl

/-- Exact evaluation of `oneEndpointEulerian` when the permutation starts at `n - 1`: for `1 ≤ n`
and `j : ℕ`, `F(n, j, n - 1) = (n - 1).eulerianNumber j`. -/
theorem oneEndpointEulerian_pred {n j : ℕ} (hn : 1 ≤ n) :
    oneEndpointEulerian n j (n - 1) = (n - 1).eulerianNumber j := by
  obtain rfl | hn2 : n = 1 ∨ 2 ≤ n := by omega
  · rw [oneEndpointEulerian_def, Finset.sum_range_one, endpointEulerian_one_eq_ite]
    cases j with
    | zero => simp [Nat.eulerianNumber_zero_zero]
    | succ k => simp [Nat.eulerianNumber_zero_succ]; omega
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [oneEndpointEulerian_def, show m + 2 - 1 = m + 1 from rfl, Finset.sum_range_succ,
      endpointEulerian_diag_eq_zero (by omega) j (m + 1), add_zero]
    have hterm :
        ∑ b ∈ Finset.range (m + 1), endpointEulerian (m + 2) j (m + 1) b =
          ∑ b ∈ Finset.range (m + 1),
            ∑ a' ∈ Finset.range (m + 1), endpointEulerian (m + 1) j a' b :=
      Finset.sum_congr rfl fun b _ ↦
        endpointEulerian_rec_front_max (by omega) j b
    rw [hterm, Finset.sum_comm]
    simpa using sum_endpointEulerian_eq_eulerianNumber (n := m + 1) (Nat.succ_pos m)
      (Nat.cast_nonneg j)

/-- Exact evaluation of `oneEndpointEulerian` when the permutation starts at `0`: for `2 ≤ n` and
`j : ℕ`, `F(n, j, 0) = if j = 0 then 0 else (n - 1).eulerianNumber (j - 1)`. -/
theorem oneEndpointEulerian_zero {n j : ℕ} (hn : 2 ≤ n) :
    oneEndpointEulerian n j 0 = if j = 0 then 0 else (n - 1).eulerianNumber (j - 1) := by
  have hn1 : 1 ≤ n := by omega
  cases j with
  | zero =>
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), oneEndpointEulerian_eq_card_filter hn1,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hπ
    have h0v : (π ⟨0, hn1⟩).val = 0 := hπ.2
    have hne : (⟨0, hn1⟩ : Fin n) ≠ ⟨1, hn⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    have hp : π ⟨0, hn1⟩ ≠ π ⟨1, hn⟩ := fun h ↦ hne (π.injective h)
    have hlt : π ⟨0, hn1⟩ < π ⟨1, hn⟩ := Fin.lt_def.mpr (by
      rw [h0v]; exact Nat.pos_of_ne_zero fun hz ↦ hp (Fin.ext (h0v.trans hz.symm)))
    have hmem : (⟨0, hn1⟩ : Fin n) ∈ π.ascentSet := by
      rw [Equiv.Perm.mem_ascentSet_iff, Equiv.Perm.isAscentAt_iff]; exact ⟨hn, hlt⟩
    have hpos : 0 < π.ascentCount := by
      rw [Equiv.Perm.ascentCount_def]; exact Finset.card_pos.mpr ⟨⟨0, hn1⟩, hmem⟩
    have h0asc : (π.ascentCount : ℤ) = 0 := hπ.1
    omega
  | succ k =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), Nat.succ_sub_one]
    by_cases hkn : n ≤ k + 1
    · rw [Nat.eulerianNumber_eq_zero_of_le (by omega) (by omega),
        oneEndpointEulerian_eq_card_filter hn1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro π _ hπ; have hle := Equiv.Perm.ascentCount_le_pred π; omega
    · have hrev :
          oneEndpointEulerian n (k + 1 : ℕ) 0 =
            oneEndpointEulerian n (n - 1 - (k + 1) : ℕ) (n - 1) := by
        rw [oneEndpointEulerian_eq_card_filter hn1, oneEndpointEulerian_eq_card_filter hn1]
        refine Finset.card_bij (fun π _ ↦ Fin.revPerm * π) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
        · intro π hπ; rw [Finset.mem_filter] at hπ ⊢
          have hasc := Equiv.Perm.ascentCount_revPerm_mul π
          have hsum := Equiv.Perm.descentCount_add_ascentCount π
          refine ⟨Finset.mem_univ _, by omega, ?_⟩
          simp [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev, hπ.2.2]
        · intro σ hσ; rw [Finset.mem_filter] at hσ
          have hasc := Equiv.Perm.ascentCount_revPerm_mul σ
          have hsum := Equiv.Perm.descentCount_add_ascentCount σ
          refine ⟨Fin.revPerm * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_⟩, ?_⟩
          · simp [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev, hσ.2.2]; omega
          · ext i; simp [Equiv.Perm.mul_apply, Fin.revPerm_apply]
      rw [hrev, oneEndpointEulerian_pred hn1, show n - 1 - (k + 1) = (n - 1) - 1 - k by omega]
      exact Nat.eulerianNumber_sub (by omega) (by omega)

/-- Boundary evaluation at `n = 1, j = 0`: `F(1, 0, 0) = 1`, showing that the `2 ≤ n` vanishing
at `j = 0` fails at `n = 1` (while signed Eulerian conventions assign `0` to index `-1`). -/
theorem oneEndpointEulerian_one_zero_zero : oneEndpointEulerian 1 0 0 = 1 := by
  rw [oneEndpointEulerian_def, Finset.sum_range_one]
  exact endpointEulerian_one_zero

/-- Counterexample at `n = 1, j = 1`: `F(1, 1, 0) = 0` while `(1 - 1).eulerianNumber 0 = 1`,
confirming that `F(n, j, 0) = (n - 1).eulerianNumber (j - 1)` requires `2 ≤ n`. -/
theorem oneEndpointEulerian_one_one_zero_ne_eulerianNumber :
    oneEndpointEulerian 1 1 0 = 0 ∧ (1 - 1).eulerianNumber 0 = 1 := by
  refine ⟨?_, Nat.eulerianNumber_zero_zero⟩
  rw [oneEndpointEulerian_def, Finset.sum_range_one, endpointEulerian_one_eq_ite]
  simp

end Boundary

end Papers.arxiv_2609_28808
