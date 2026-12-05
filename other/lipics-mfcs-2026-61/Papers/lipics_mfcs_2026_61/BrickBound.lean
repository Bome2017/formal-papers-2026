module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty and Anna Gal, "Nearly
   Tight Bounds on the Block Number of Boolean Functions in Terms of Sensitivity",
   lipics-mfcs-2026-61, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2026.61. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2026_61.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper bounds on brick number and block number in terms of sensitivity

This file formalizes Section 2 of `lipics-mfcs-2026-61`, proving the main upper bounds on the
`ℓ`-brick number, brick number, `ℓ`-block number, and block number in terms of sensitivity.

## Main definitions

- `blockWeight`, `totalWeight`: two-level weight function `w_i = w` for `i < ℓ` and `w_ℓ = 1`
  and total weight `t(C) = ∑_{B ∈ C} w_{|B|}`.
- `shiftedBricks`: the family `A_k` associated with coordinate `k` (Definition 13).

## Main results

- `shiftedBricks_subset`: Claim 14 (`A_k ⊆ BR^f_{x^k, ℓ}`).
- `brickNumberLe_le`: Theorem 9 (`Nbr_ℓ(f) ≤ (6 * s(f)) ^ ℓ`).
- `brickNumber_le`: `Nbr(f) ≤ (6 * s(f)) ^ s(f)`.
- `blockNumberLe_le`: Theorem 5 (`Nbs_ℓ(f) ≤ (6 * s(f)) ^ ℓ`).
- `blockNumber_le`: Theorem 5 (`Nbs(f) ≤ (6 * s(f)) ^ s(f)`).
-/

public section

namespace Papers.lipics_mfcs_2026_61

open Finset Cslib Cslib.BitString Cslib.QueryComplexity

variable {n : ℕ}

/-! ## Weighted block counting and shifted families (Definitions 12–13, Claim 14) -/

/-- Two-level weight function `w_{|B|}`: weight `w` for blocks of size `< ℓ` and weight `1` for
blocks of size `≥ ℓ`. -/
def blockWeight (ℓ w : ℕ) (B : Block n) : ℕ :=
  if B.card < ℓ then w else 1

/-- Total weight `t(C) = ∑_{B ∈ C} w_{|B|}` of a family of blocks. -/
def totalWeight (ℓ w : ℕ) (C : Finset (Block n)) : ℕ :=
  ∑ B ∈ C, blockWeight ℓ w B

/-- Since every weight is at least `1` when `1 ≤ w`, `|C| ≤ t(C)` (Equation 3). -/
theorem card_le_totalWeight {ℓ w : ℕ} (hw : 1 ≤ w) (C : Finset (Block n)) :
    C.card ≤ totalWeight ℓ w C := by
  calc C.card = ∑ _B ∈ C, 1 := by simp
    _ ≤ ∑ B ∈ C, blockWeight ℓ w B := Finset.sum_le_sum fun B _ => by
        unfold blockWeight; split_ifs <;> omega

/-- Total weight is monotone under inclusion of block families. -/
theorem totalWeight_le_totalWeight {ℓ w : ℕ} {C₁ C₂ : Finset (Block n)} (h : C₁ ⊆ C₂) :
    totalWeight ℓ w C₁ ≤ totalWeight ℓ w C₂ :=
  Finset.sum_le_sum_of_subset h

/-- The family `A_k` of blocks constructed from `Bset = BR^f_{x, ℓ}` at coordinate `k`
(Definition 13). -/
def shiftedBricks (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ) (k : Fin n) :
    Finset (Block n) :=
  let Bset := bricksLeAt f x ℓ
  let xk := Function.update x k (!x k)
  (Bset.filter fun B => B = {k}) ∪
    ((Bset.filter fun B => 2 ≤ B.card ∧ k ∈ B).image fun B => B.erase k) ∪
    (Bset.filter fun B => k ∉ B ∧ IsBrick f xk B)

/-- If `B` is a brick for `f` at `x` with `|B| ≥ 2` and `k ∈ B`, then `B \ {k}` is a brick for
`f` at `x^k`. -/
theorem isBrick_erase_update {f : BooleanFunction n} {x : BitString n} {B : Block n} {k : Fin n}
    (hB : IsBrick f x B) (hcard : 2 ≤ B.card) (hk : k ∈ B) :
    IsBrick f (Function.update x k (!x k)) (B.erase k) := by
  rw [isBrick_iff]
  refine ⟨?_, fun j hj => ?_⟩
  · have hpos : 0 < (B.erase k).card := by
      rw [Finset.card_erase_of_mem hk]
      omega
    exact Finset.card_pos.mp hpos
  · obtain ⟨hjk, hjB⟩ := Finset.mem_erase.mp hj
    have hk_in : k ∈ B.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, hk⟩
    rw [flipBlock_erase_update hk, Finset.erase_right_comm, flipBlock_erase_update hk_in]
    exact hB.ne_erase hjB

/-- **Claim 14**: Every block in `A_k` is a brick of size at most `ℓ` for `x^k`, i.e.,
`A_k ⊆ BR^f_{x^k, ℓ}`. -/
theorem shiftedBricks_subset (f : BooleanFunction n) (x : BitString n) (ℓ : ℕ) (k : Fin n) :
    shiftedBricks f x ℓ k ⊆ bricksLeAt f (Function.update x k (!x k)) ℓ := by
  intro A hA
  simp only [shiftedBricks, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hA
  rcases hA with (⟨hB, rfl⟩ | ⟨B, ⟨hB, hcard, hk⟩, rfl⟩) | ⟨hB, _, hbr⟩
  · obtain ⟨hbr, hle⟩ := mem_bricksLeAt.mp hB
    refine mem_bricksLeAt.mpr ⟨?_, hle⟩
    rw [isBrick_singleton_iff] at hbr ⊢
    rw [isSensitiveCoord_iff] at hbr ⊢
    simpa [Function.update_idem, Bool.not_not] using hbr.symm
  · obtain ⟨hbr, hle⟩ := mem_bricksLeAt.mp hB
    refine mem_bricksLeAt.mpr ⟨isBrick_erase_update hbr hcard hk, ?_⟩
    exact (Finset.card_erase_le).trans hle
  · exact mem_bricksLeAt.mpr ⟨hbr, (mem_bricksLeAt.mp hB).2⟩

/-! ## Overlap-aware weight accounting and double counting -/

/-- Exact weight inequality at a maximizer `x` of `totalWeight ℓ w (bricksLeAt f · ℓ)` for a single
coordinate `k`, accounting for blocks `B ∈ Γ_k` whose shrunk block `B \ {k}` already belongs to
`BR^f_{x, ℓ}`. -/
private theorem single_coord_weight_bound {f : BooleanFunction n} {x : BitString n} {ℓ w : ℕ}
    (hℓ : 2 ≤ ℓ) (hw : 1 ≤ w)
    (hmax : ∀ y : BitString n,
      totalWeight ℓ w (bricksLeAt f y ℓ) ≤ totalWeight ℓ w (bricksLeAt f x ℓ))
    (k : Fin n) :
    (w - 1) * ((bricksLeAt f x ℓ).filter fun B => B.card = ℓ ∧ k ∈ B).card ≤
      (∑ A ∈ (bricksLeAt f x ℓ).filter (fun A => k ∉ A ∧ insert k A ∈ bricksLeAt f x ℓ),
        blockWeight ℓ w A) +
      (∑ B ∈ (bricksLeAt f x ℓ).filter
        (fun B => k ∉ B ∧ ¬ IsBrick f (Function.update x k (!x k)) B),
        blockWeight ℓ w B) := by
  set Bset := bricksLeAt f x ℓ
  set xk := Function.update x k (!x k)
  set S_sing := Bset.filter fun B => B = {k}
  set Gamma := Bset.filter fun B => 2 ≤ B.card ∧ k ∈ B
  set Gamma_new := Gamma.filter fun B => B.erase k ∉ Bset
  set Gamma_old := Gamma.filter fun B => B.erase k ∈ Bset
  set B_good := Bset.filter fun B => k ∉ B ∧ IsBrick f xk B
  set Lambda := Bset.filter fun B => k ∉ B ∧ ¬ IsBrick f xk B
  have hB_part : totalWeight ℓ w Bset =
      totalWeight ℓ w S_sing + totalWeight ℓ w Gamma +
      totalWeight ℓ w B_good + totalWeight ℓ w Lambda := by
    have hdisj1 : Disjoint S_sing Gamma := Finset.disjoint_filter.mpr fun B _ h1 h2 => by
      subst h1; simp at h2
    have hdisj2 : Disjoint (S_sing ∪ Gamma) B_good :=
      Finset.disjoint_left.mpr fun B h1 h2 => by
        simp only [S_sing, Gamma, B_good, Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with ⟨_, rfl⟩ | ⟨_, _, hk⟩
        · exact h2.2.1 (Finset.mem_singleton_self k)
        · exact h2.2.1 hk
    have hdisj3 : Disjoint (S_sing ∪ Gamma ∪ B_good) Lambda :=
      Finset.disjoint_left.mpr fun B h1 h2 => by
        simp only [S_sing, Gamma, B_good, Lambda, Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with (⟨_, rfl⟩ | ⟨_, _, hk⟩) | ⟨_, _, hbr⟩
        · exact h2.2.1 (Finset.mem_singleton_self k)
        · exact h2.2.1 hk
        · exact h2.2.2 hbr
    have hunion : Bset = S_sing ∪ Gamma ∪ B_good ∪ Lambda := by
      ext B
      simp only [S_sing, Gamma, B_good, Lambda, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hB
        by_cases hk : k ∈ B
        · by_cases h2 : 2 ≤ B.card
          · exact Or.inl (Or.inl (Or.inr ⟨hB, h2, hk⟩))
          · have hcard1 : B.card = 1 := by
              have hne := (mem_bricksLeAt.mp hB).1.nonempty.card_pos
              omega
            obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
            have hkj : k = j := by rw [hj, Finset.mem_singleton] at hk; exact hk
            subst hkj
            exact Or.inl (Or.inl (Or.inl ⟨hB, hj⟩))
        · by_cases hbr : IsBrick f xk B
          · exact Or.inl (Or.inr ⟨hB, hk, hbr⟩)
          · exact Or.inr ⟨hB, hk, hbr⟩
      · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    unfold totalWeight
    rw [hunion, Finset.sum_union hdisj3, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  set A_sub := S_sing ∪ Gamma_new.image (·.erase k) ∪ B_good
  have hA_sub : A_sub ⊆ shiftedBricks f x ℓ k := by
    intro A hA
    simp only [A_sub, shiftedBricks, S_sing, Gamma_new, Gamma, B_good,
      Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hA ⊢
    rcases hA with (h1 | ⟨B, ⟨⟨hB, h2, hk⟩, _⟩, rfl⟩) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr ⟨B, ⟨hB, h2, hk⟩, rfl⟩)
    · exact Or.inr h3
  have hA_tw : totalWeight ℓ w A_sub =
      totalWeight ℓ w S_sing + (∑ B ∈ Gamma_new, blockWeight ℓ w (B.erase k)) +
      totalWeight ℓ w B_good := by
    have hd1 : Disjoint S_sing (Gamma_new.image (·.erase k)) :=
      Finset.disjoint_left.mpr fun A h1 h2 => by
        simp only [S_sing, Finset.mem_filter, Finset.mem_image] at h1 h2
        obtain ⟨B, _, rfl⟩ := h2
        have : k ∈ B.erase k := by rw [h1.2]; exact Finset.mem_singleton_self k
        exact Finset.notMem_erase k B this
    have hd2 : Disjoint (S_sing ∪ Gamma_new.image (·.erase k)) B_good :=
      Finset.disjoint_left.mpr fun A h1 h2 => by
        simp only [S_sing, Gamma_new, B_good, Finset.mem_union, Finset.mem_filter,
          Finset.mem_image] at h1 h2
        rcases h1 with ⟨_, rfl⟩ | ⟨B, ⟨_, hnot⟩, rfl⟩
        · exact h2.2.1 (Finset.mem_singleton_self k)
        · exact hnot h2.1
    have hinj : Set.InjOn (·.erase k) (Gamma_new : Set (Block n)) := by
      intro B₁ h1 B₂ h2 heq
      dsimp only at heq
      have hk₁ : k ∈ B₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2
      have hk₂ : k ∈ B₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2
      rw [← Finset.insert_erase hk₁, ← Finset.insert_erase hk₂, heq]
    unfold totalWeight
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_image hinj]
  have hA_le_B : totalWeight ℓ w A_sub ≤ totalWeight ℓ w Bset :=
    (totalWeight_le_totalWeight hA_sub).trans
      ((totalWeight_le_totalWeight (shiftedBricks_subset f x ℓ k)).trans (hmax xk))
  have hGamma_split : ∑ B ∈ Gamma, blockWeight ℓ w (B.erase k) =
      (∑ B ∈ Gamma_new, blockWeight ℓ w (B.erase k)) +
      (∑ B ∈ Gamma_old, blockWeight ℓ w (B.erase k)) := by
    have hd : Disjoint Gamma_new Gamma_old :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    rw [← Finset.sum_union hd]
    congr 1; ext B; simp only [Gamma_new, Gamma_old, Finset.mem_union, Finset.mem_filter]
    tauto
  have hGamma_diff : ∑ B ∈ Gamma, blockWeight ℓ w (B.erase k) =
      totalWeight ℓ w Gamma +
      (w - 1) * (Bset.filter fun B => B.card = ℓ ∧ k ∈ B).card := by
    have hpt : ∀ B ∈ Gamma, blockWeight ℓ w (B.erase k) =
        blockWeight ℓ w B + if B.card = ℓ then w - 1 else 0 := by
      intro B hB
      obtain ⟨hBset, h2, hk⟩ := Finset.mem_filter.mp hB
      have hle : B.card ≤ ℓ := (mem_bricksLeAt.mp hBset).2
      have herase : (B.erase k).card = B.card - 1 := Finset.card_erase_of_mem hk
      unfold blockWeight
      rw [herase]
      by_cases heq : B.card = ℓ
      · have hlt : ℓ - 1 < ℓ := by omega
        simp [heq, hlt]
        omega
      · have hlt1 : B.card < ℓ := by omega
        have hlt2 : B.card - 1 < ℓ := by omega
        simp [hlt1, hlt2, heq]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Nat.nsmul_eq_mul,
      mul_comm]
    congr 1
    have hfilt : Gamma.filter (fun B => B.card = ℓ) =
        Bset.filter (fun B => B.card = ℓ ∧ k ∈ B) := by
      ext B
      simp only [Gamma, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hB, _, hk⟩, hcard⟩; exact ⟨hB, hcard, hk⟩
      · rintro ⟨hB, hcard, hk⟩; exact ⟨⟨hB, hcard ▸ hℓ, hk⟩, hcard⟩
    rw [hfilt]
  have hGamma_old_eq : ∑ B ∈ Gamma_old, blockWeight ℓ w (B.erase k) =
      ∑ A ∈ Bset.filter (fun A => k ∉ A ∧ insert k A ∈ Bset), blockWeight ℓ w A := by
    refine Finset.sum_bij (fun B _ => B.erase k) ?_ ?_ ?_ ?_
    · intro B hB
      obtain ⟨hG, herase⟩ := Finset.mem_filter.mp hB
      obtain ⟨hBset, _, hk⟩ := Finset.mem_filter.mp hG
      exact Finset.mem_filter.mpr
        ⟨herase, Finset.notMem_erase k B, by rwa [Finset.insert_erase hk]⟩
    · intro B₁ h1 B₂ h2 heq
      have hk₁ : k ∈ B₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2
      have hk₂ : k ∈ B₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2
      rw [← Finset.insert_erase hk₁, ← Finset.insert_erase hk₂, heq]
    · intro A hA
      obtain ⟨hAset, hkA, hins⟩ := Finset.mem_filter.mp hA
      refine ⟨insert k A, ?_, Finset.erase_insert hkA⟩
      have hne : 0 < A.card := (mem_bricksLeAt.mp hAset).1.nonempty.card_pos
      have hcard2 : 2 ≤ (insert k A).card := by
        rw [Finset.card_insert_of_notMem hkA]; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hins, hcard2, Finset.mem_insert_self k A⟩, ?_⟩
      rwa [Finset.erase_insert hkA]
    · intro _ _; rfl
  have hLambda_eq : totalWeight ℓ w Lambda =
      ∑ B ∈ Bset.filter (fun B => k ∉ B ∧ ¬ IsBrick f xk B), blockWeight ℓ w B := rfl
  rw [← hLambda_eq, ← hGamma_old_eq]
  linarith

/-- For any brick `A ∈ BR^f_{x, ℓ}`, the total number of coordinates `k ∉ A` that either extend
`A` to a brick `insert k A ∈ BR^f_{x, ℓ}` or destroy `A`'s brick property under flipping `k` is
at most `(|A| + 1) * s(f)`. -/
private theorem bad_and_extend_coords_card_le {f : BooleanFunction n} {x : BitString n} {ℓ : ℕ}
    {A : Block n} (hA : A ∈ bricksLeAt f x ℓ) :
    (Finset.univ.filter fun k : Fin n => k ∉ A ∧ insert k A ∈ bricksLeAt f x ℓ).card +
      (Finset.univ.filter fun k : Fin n =>
        k ∉ A ∧ ¬ IsBrick f (Function.update x k (!x k)) A).card ≤
      (A.card + 1) * sensitivity f := by
  set U₁ := Finset.univ.filter fun k : Fin n => k ∉ A ∧ insert k A ∈ bricksLeAt f x ℓ
  set U₂ := Finset.univ.filter fun k : Fin n =>
    k ∉ A ∧ ¬ IsBrick f (Function.update x k (!x k)) A
  have hAbr : IsBrick f x A := (mem_bricksLeAt.mp hA).1
  have hdisj : Disjoint U₁ U₂ := by
    refine Finset.disjoint_filter.mpr fun k _ h1 h2 => ?_
    have hins : IsBrick f x (insert k A) := (mem_bricksLeAt.mp h1.2).1
    have hcard2 : 2 ≤ (insert k A).card := by
      rw [Finset.card_insert_of_notMem h1.1]
      have := hAbr.nonempty.card_pos
      omega
    have hbr_erase := isBrick_erase_update hins hcard2 (Finset.mem_insert_self k A)
    rw [Finset.erase_insert h1.1] at hbr_erase
    exact h2.2 hbr_erase
  set S : Finset (Fin n) :=
    sensitiveCoords f (flipBlock A x) ∪
      A.biUnion fun j => sensitiveCoords f (flipBlock (A.erase j) x)
  have hsub : U₁ ∪ U₂ ⊆ S := by
    intro k hk
    simp only [U₁, U₂, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, mem_sensitiveCoords] at hk ⊢
    rcases hk with ⟨hkA, hins⟩ | ⟨hkA, hnotbr⟩
    · left
      have hins_br : IsBrick f x (insert k A) := (mem_bricksLeAt.mp hins).1
      have hne := hins_br.ne_erase (Finset.mem_insert_self k A)
      rw [Finset.erase_insert hkA, ← flipBlock_update_of_notMem hkA] at hne
      exact hne
    · have hex : ∃ j ∈ A,
          f (flipBlock A (Function.update x k (!x k))) =
            f (flipBlock (A.erase j) (Function.update x k (!x k))) := by
        by_contra hall
        push Not at hall
        exact hnotbr (isBrick_iff.mpr ⟨hAbr.nonempty, hall⟩)
      obtain ⟨j, hjA, heq⟩ := hex
      have hne_orig := hAbr.ne_erase hjA
      by_cases h1 : f (flipBlock A (Function.update x k (!x k))) ≠ f (flipBlock A x)
      · left
        rwa [isSensitiveCoord_iff, ← flipBlock_update_comm]
      · push Not at h1
        right
        refine ⟨j, hjA, ?_⟩
        rw [isSensitiveCoord_iff, ← flipBlock_update_comm]
        intro h2
        exact hne_orig (h1.symm.trans (heq.trans h2))
  have hcard_union : (U₁ ∪ U₂).card = U₁.card + U₂.card := Finset.card_union_of_disjoint hdisj
  have hle_S : U₁.card + U₂.card ≤ S.card := by
    rw [← hcard_union]
    exact Finset.card_le_card hsub
  have hS_le : S.card ≤ (A.card + 1) * sensitivity f := by
    calc S.card
        ≤ (sensitiveCoords f (flipBlock A x)).card +
            (A.biUnion fun j => sensitiveCoords f (flipBlock (A.erase j) x)).card :=
          Finset.card_union_le _ _
      _ ≤ sensitivity f + ∑ j ∈ A, (sensitiveCoords f (flipBlock (A.erase j) x)).card := by
          gcongr
          · exact sensitivityAt_le_sensitivity f (flipBlock A x)
          · exact Finset.card_biUnion_le
      _ ≤ sensitivity f + ∑ _j ∈ A, sensitivity f := by
          gcongr
          exact sensitivityAt_le_sensitivity f _
      _ = (A.card + 1) * sensitivity f := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul]
          ring
  exact hle_S.trans hS_le

/-- Inductive step for Theorem 9: when `2 ≤ s(f)` and `2 ≤ ℓ`,
`Nbr_ℓ(f) ≤ 6 * s(f) * Nbr_{ℓ - 1}(f)`. -/
private theorem brickNumberLe_step {f : BooleanFunction n} {ℓ : ℕ}
    (hs : 2 ≤ sensitivity f) (hℓ : 2 ≤ ℓ) :
    brickNumberLe f ℓ ≤ 6 * sensitivity f * brickNumberLe f (ℓ - 1) := by
  set s := sensitivity f
  set w := 3 * s
  have hw : 1 ≤ w := by omega
  obtain ⟨x, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun y : BitString n => totalWeight ℓ w (bricksLeAt f y ℓ)) Finset.univ_nonempty
  have hmax' : ∀ y : BitString n,
      totalWeight ℓ w (bricksLeAt f y ℓ) ≤ totalWeight ℓ w (bricksLeAt f x ℓ) :=
    fun y => hmax y (Finset.mem_univ y)
  set Bset := bricksLeAt f x ℓ
  set B_eq := Bset.filter fun B => B.card = ℓ
  set B_lt := Bset.filter fun B => B.card < ℓ
  have hsum_ineq :
      ∑ k : Fin n, (w - 1) * (Bset.filter fun B => B.card = ℓ ∧ k ∈ B).card ≤
      (∑ k : Fin n,
        ∑ A ∈ Bset.filter (fun A => k ∉ A ∧ insert k A ∈ Bset), blockWeight ℓ w A) +
      (∑ k : Fin n,
        ∑ B ∈ Bset.filter (fun B => k ∉ B ∧ ¬ IsBrick f (Function.update x k (!x k)) B),
          blockWeight ℓ w B) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => single_coord_weight_bound hℓ hw hmax' k
  have hlhs :
      ∑ k : Fin n, (w - 1) * (Bset.filter fun B => B.card = ℓ ∧ k ∈ B).card =
      (w - 1) * (ℓ * B_eq.card) := by
    rw [← Finset.mul_sum]
    congr 1
    have hcard_eq : ∀ k : Fin n,
        (Bset.filter fun B => B.card = ℓ ∧ k ∈ B).card =
        ∑ B ∈ B_eq, if k ∈ B then 1 else 0 := by
      intro k
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext B
      simp only [B_eq, Finset.mem_filter]
      tauto
    simp_rw [hcard_eq]
    rw [Finset.sum_comm]
    have hinner : ∀ B ∈ B_eq, (∑ k : Fin n, if k ∈ B then (1 : ℕ) else 0) = ℓ := by
      intro B hB
      have hcard : B.card = ℓ := (Finset.mem_filter.mp hB).2
      rw [Finset.sum_boole, Nat.cast_id]
      have : Finset.univ.filter (fun k : Fin n => k ∈ B) = B := by
        ext k; simp
      rw [this, hcard]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]
  have hrhs_swap :
      (∑ k : Fin n,
        ∑ A ∈ Bset.filter (fun A => k ∉ A ∧ insert k A ∈ Bset), blockWeight ℓ w A) +
      (∑ k : Fin n,
        ∑ B ∈ Bset.filter (fun B => k ∉ B ∧ ¬ IsBrick f (Function.update x k (!x k)) B),
          blockWeight ℓ w B) =
      ∑ A ∈ Bset, blockWeight ℓ w A *
        ((Finset.univ.filter fun k : Fin n => k ∉ A ∧ insert k A ∈ Bset).card +
         (Finset.univ.filter fun k : Fin n =>
           k ∉ A ∧ ¬ IsBrick f (Function.update x k (!x k)) A).card) := by
    have h1 :
        ∑ k : Fin n,
          ∑ A ∈ Bset.filter (fun A => k ∉ A ∧ insert k A ∈ Bset), blockWeight ℓ w A =
        ∑ A ∈ Bset, blockWeight ℓ w A *
          (Finset.univ.filter fun k : Fin n => k ∉ A ∧ insert k A ∈ Bset).card := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Nat.nsmul_eq_mul,
        mul_comm]
    have h2 :
        ∑ k : Fin n,
          ∑ A ∈ Bset.filter (fun A => k ∉ A ∧ ¬ IsBrick f (Function.update x k (!x k)) A),
            blockWeight ℓ w A =
        ∑ A ∈ Bset, blockWeight ℓ w A *
          (Finset.univ.filter fun k : Fin n =>
            k ∉ A ∧ ¬ IsBrick f (Function.update x k (!x k)) A).card := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Nat.nsmul_eq_mul,
        mul_comm]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => by ring
  have hB_union : Bset = B_lt ∪ B_eq := by
    ext B
    simp only [B_lt, B_eq, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hB
      have hle : B.card ≤ ℓ := (mem_bricksLeAt.mp hB).2
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨hB, hlt⟩
      · exact Or.inr ⟨hB, heq⟩
    · rintro (⟨hB, _⟩ | ⟨hB, _⟩) <;> exact hB
  have hB_disj : Disjoint B_lt B_eq :=
    Finset.disjoint_filter.mpr fun _ _ hlt heq => by omega
  have hrhs_le :
      ∑ A ∈ Bset, blockWeight ℓ w A *
        ((Finset.univ.filter fun k : Fin n => k ∉ A ∧ insert k A ∈ Bset).card +
         (Finset.univ.filter fun k : Fin n =>
           k ∉ A ∧ ¬ IsBrick f (Function.update x k (!x k)) A).card) ≤
      B_lt.card * (w * ℓ * s) + B_eq.card * ((ℓ + 1) * s) := by
    calc ∑ A ∈ Bset, blockWeight ℓ w A *
          ((Finset.univ.filter fun k : Fin n => k ∉ A ∧ insert k A ∈ Bset).card +
           (Finset.univ.filter fun k : Fin n =>
             k ∉ A ∧ ¬ IsBrick f (Function.update x k (!x k)) A).card)
        ≤ ∑ A ∈ Bset, blockWeight ℓ w A * ((A.card + 1) * s) :=
          Finset.sum_le_sum fun A hA =>
            Nat.mul_le_mul_left _ (bad_and_extend_coords_card_le hA)
      _ = (∑ A ∈ B_lt, blockWeight ℓ w A * ((A.card + 1) * s)) +
          (∑ A ∈ B_eq, blockWeight ℓ w A * ((A.card + 1) * s)) := by
          conv_lhs => rw [hB_union]
          rw [Finset.sum_union hB_disj]
      _ ≤ (∑ _A ∈ B_lt, w * ℓ * s) + (∑ _A ∈ B_eq, (ℓ + 1) * s) := by
          refine add_le_add (Finset.sum_le_sum fun A hA => ?_) (Finset.sum_le_sum fun A hA => ?_)
          · have hlt : A.card < ℓ := (Finset.mem_filter.mp hA).2
            have hbw : blockWeight ℓ w A = w := by simp [blockWeight, hlt]
            calc blockWeight ℓ w A * ((A.card + 1) * s)
                = w * ((A.card + 1) * s) := by rw [hbw]
              _ ≤ w * (ℓ * s) := Nat.mul_le_mul_left w (Nat.mul_le_mul_right s (by omega))
              _ = w * ℓ * s := by ring
          · have heq : A.card = ℓ := (Finset.mem_filter.mp hA).2
            have hbw : blockWeight ℓ w A = 1 := by simp [blockWeight, heq]
            rw [hbw, one_mul, heq]
      _ = B_lt.card * (w * ℓ * s) + B_eq.card * ((ℓ + 1) * s) := by
          rw [Finset.sum_const, Finset.sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul]
  have hineq : (w - 1) * (ℓ * B_eq.card) ≤ B_lt.card * (w * ℓ * s) + B_eq.card * ((ℓ + 1) * s) := by
    rw [← hlhs]
    exact hsum_ineq.trans (hrhs_swap.le.trans hrhs_le)
  have hprod : ℓ + s ≤ ℓ * s := by nlinarith
  have hcoef : s * ℓ + (ℓ + 1) * s ≤ (w - 1) * ℓ := by
    have hsub : (w - 1) * ℓ = 3 * s * ℓ - ℓ := by
      rw [Nat.sub_mul, one_mul]
    zify [show ℓ ≤ 3 * s * ℓ by nlinarith] at hsub ⊢
    nlinarith
  have hm_mul : (s * ℓ) * B_eq.card ≤ (s * ℓ) * (3 * s * B_lt.card) := by
    have h1 : (s * ℓ) * B_eq.card + B_eq.card * ((ℓ + 1) * s) ≤ (w - 1) * (ℓ * B_eq.card) := by
      calc (s * ℓ) * B_eq.card + B_eq.card * ((ℓ + 1) * s)
          = (s * ℓ + (ℓ + 1) * s) * B_eq.card := by ring
        _ ≤ ((w - 1) * ℓ) * B_eq.card := Nat.mul_le_mul_right _ hcoef
        _ = (w - 1) * (ℓ * B_eq.card) := by ring
    have h2 : B_lt.card * (w * ℓ * s) = (s * ℓ) * (3 * s * B_lt.card) := by
      dsimp only [w]; ring
    omega
  have hm_le : B_eq.card ≤ 3 * s * B_lt.card :=
    Nat.le_of_mul_le_mul_left hm_mul (by nlinarith)
  have hBlt_eq : B_lt = bricksLeAt f x (ℓ - 1) := by
    ext B
    simp only [B_lt, Bset, Finset.mem_filter, mem_bricksLeAt]
    constructor
    · rintro ⟨⟨hbr, _⟩, hlt⟩; exact ⟨hbr, by omega⟩
    · rintro ⟨hbr, hle⟩; exact ⟨⟨hbr, by omega⟩, by omega⟩
  have htw_x : totalWeight ℓ w Bset = w * B_lt.card + B_eq.card := by
    unfold totalWeight
    conv_lhs => rw [hB_union]
    rw [Finset.sum_union hB_disj]
    have h1 : ∑ B ∈ B_lt, blockWeight ℓ w B = w * B_lt.card := by
      have : ∀ B ∈ B_lt, blockWeight ℓ w B = w := fun B hB => by
        have hlt : B.card < ℓ := (Finset.mem_filter.mp hB).2
        simp [blockWeight, hlt]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]
    have h2 : ∑ B ∈ B_eq, blockWeight ℓ w B = B_eq.card := by
      have : ∀ B ∈ B_eq, blockWeight ℓ w B = 1 := fun B hB => by
        have heq : B.card = ℓ := (Finset.mem_filter.mp hB).2
        simp [blockWeight, heq]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
    rw [h1, h2]
  have htw_le : totalWeight ℓ w Bset ≤ 6 * s * brickNumberLe f (ℓ - 1) := by
    have hBlt_le : B_lt.card ≤ brickNumberLe f (ℓ - 1) := by
      rw [hBlt_eq, ← brickNumberLeAt_eq_card]
      exact brickNumberLeAt_le_brickNumberLe f x (ℓ - 1)
    calc totalWeight ℓ w Bset
        = 3 * s * B_lt.card + B_eq.card := htw_x
      _ ≤ 3 * s * B_lt.card + 3 * s * B_lt.card := Nat.add_le_add_left hm_le _
      _ = 6 * s * B_lt.card := by ring
      _ ≤ 6 * s * brickNumberLe f (ℓ - 1) := Nat.mul_le_mul_left _ hBlt_le
  rw [brickNumberLe_eq_sup]
  refine Finset.sup_le fun y _ => ?_
  calc brickNumberLeAt f y ℓ
      = (bricksLeAt f y ℓ).card := brickNumberLeAt_eq_card f y ℓ
    _ ≤ totalWeight ℓ w (bricksLeAt f y ℓ) := card_le_totalWeight hw _
    _ ≤ totalWeight ℓ w Bset := hmax' y
    _ ≤ 6 * s * brickNumberLe f (ℓ - 1) := htw_le

/-! ## Main upper bounds (Theorems 5 and 9) -/

/-- `Nbr_0(f) = 0`. -/
theorem brickNumberLe_zero (f : BooleanFunction n) : brickNumberLe f 0 = 0 := by
  rw [brickNumberLe_eq_sup]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun x _ => by rw [brickNumberLeAt_zero])

/-- `Nbr_1(f) = s(f)`. -/
theorem brickNumberLe_one (f : BooleanFunction n) : brickNumberLe f 1 = sensitivity f := by
  rw [brickNumberLe_eq_sup, sensitivity_eq_sup]
  exact Finset.sup_congr rfl fun x _ => brickNumberLeAt_one f x

/-- **Theorem 9**: For every Boolean function `f` and every `ℓ : ℕ`,
`Nbr_ℓ(f) ≤ (6 * s(f)) ^ ℓ`. -/
theorem brickNumberLe_le (f : BooleanFunction n) (ℓ : ℕ) :
    brickNumberLe f ℓ ≤ (6 * sensitivity f) ^ ℓ := by
  rcases Nat.eq_zero_or_pos (sensitivity f) with hs0 | hspos
  · have h0 : brickNumberLe f ℓ = 0 := by
      rw [brickNumberLe_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun x _ => ?_)
      rw [brickNumberLeAt_eq_card, Nat.le_zero, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro B hB
      have hbr := (mem_bricksLeAt.mp hB).1
      have h1 := hbr.nonempty.card_pos
      have h2 := hbr.card_le_sensitivity
      omega
    rw [h0]
    exact Nat.zero_le _
  · by_cases hs1 : sensitivity f = 1
    · rw [hs1, mul_one]
      rcases ℓ with _ | ℓ
      · rw [brickNumberLe_zero]; exact Nat.zero_le _
      · have heq : brickNumberLe f (ℓ + 1) = brickNumberLe f 1 := by
          rw [brickNumberLe_eq_sup, brickNumberLe_eq_sup]
          refine Finset.sup_congr rfl fun x _ => ?_
          rw [brickNumberLeAt_eq_card, brickNumberLeAt_eq_card]
          congr 1
          ext B
          simp only [mem_bricksLeAt]
          constructor
          · rintro ⟨hbr, _⟩; exact ⟨hbr, hs1 ▸ hbr.card_le_sensitivity⟩
          · rintro ⟨hbr, hle⟩; exact ⟨hbr, by omega⟩
        rw [heq, brickNumberLe_one, hs1]
        exact Nat.one_le_pow _ _ (by omega)
    · have hs2 : 2 ≤ sensitivity f := by omega
      induction ℓ with
      | zero =>
        rw [brickNumberLe_zero]
        exact Nat.zero_le _
      | succ k ih =>
        rcases k with _ | k
        · rw [brickNumberLe_one, pow_one]
          omega
        · calc brickNumberLe f (k + 2)
              ≤ 6 * sensitivity f * brickNumberLe f (k + 1) :=
                brickNumberLe_step hs2 (by omega)
            _ ≤ 6 * sensitivity f * (6 * sensitivity f) ^ (k + 1) :=
                Nat.mul_le_mul_left _ ih
            _ = (6 * sensitivity f) ^ (k + 2) := by
                ring

/-- **Theorem 9 (unbounded form)**: `Nbr(f) ≤ (6 * s(f)) ^ s(f)`. -/
theorem brickNumber_le (f : BooleanFunction n) :
    brickNumber f ≤ (6 * sensitivity f) ^ sensitivity f := by
  rw [brickNumber_eq_brickNumberLe_sensitivity]
  exact brickNumberLe_le f (sensitivity f)

/-- **Theorem 5 (bounded form)**: `Nbs_ℓ(f) ≤ (6 * s(f)) ^ ℓ`. -/
theorem blockNumberLe_le (f : BooleanFunction n) (ℓ : ℕ) :
    blockNumberLe f ℓ ≤ (6 * sensitivity f) ^ ℓ :=
  (blockNumberLe_le_brickNumberLe f ℓ).trans (brickNumberLe_le f ℓ)

/-- **Theorem 5 (unbounded form)**: `Nbs(f) ≤ (6 * s(f)) ^ s(f)`. -/
theorem blockNumber_le (f : BooleanFunction n) :
    blockNumber f ≤ (6 * sensitivity f) ^ sensitivity f :=
  (blockNumber_le_brickNumber f).trans (brickNumber_le f)

end Papers.lipics_mfcs_2026_61
