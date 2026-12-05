module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lianna Hambardzumyan, Konstantin Myasnikov,
   Artur Riazanov, Morgan Shirley, and Adi Shraibman, "Spiky Rank and Its Applications to Rigidity
   and Circuits", lipics-icalp-2026-106, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.106.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2026_106.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Connection to Depth-2 ReLU Circuits (Section 1.2.2 and Section 5)

This module formalizes the connection between spiky rank and depth-2 `Σ ∘ ReLU` circuits:

- **Definition 34**: ReLU gates (`reluGate`, `IsReLUGateMatrix`) and `Σ ∘ ReLU` circuits
  (`HasSigmaReLUCircuit`).
- **Section 1.2.2 LTF-to-ReLU simulation**: For integer weights `w ∈ ℤⁿ` and threshold `α ∈ ℤ`,
  `𝟙[⟨w, x⟩ ≥ α] = max(0, ⟨w, x⟩ - α + 1) - max(0, ⟨w, x⟩ - α)`.
- **Avraham–Yehudayoff staircase lemma**: Any threshold matrix `𝟙[φ(x) + ψ(y) > 0]` on `X × Y`
  with `|X| ≤ 2ⁿ` is a sum of at most `n + 1` blocky matrices.
- **Claim 35**: Every ReLU gate `L` on `{0, 1}ⁿ × {0, 1}ⁿ` satisfies `spikyRank L ≤ 3n + 3`.
- **Proposition 36 / Proposition 4**: Any `Σ ∘ ReLU` circuit of size `s` computing
  `M : {0, 1}ⁿ × {0, 1}ⁿ → ℝ` satisfies `s ≥ spikyRank M / (3(n + 1))`.
-/

public section

namespace Papers.lipics_icalp_2026_106

open Matrix
open scoped BigOperators Matrix

section Definitions

/-- Convert a Boolean vector `x : Fin n → Bool` to `{0, 1}ⁿ ⊆ ℝⁿ`. -/
@[expose] def boolToRealVec {n : ℕ} (x : Fin n → Bool) : Fin n → ℝ :=
  fun i => if x i then 1 else 0

/-- **Definition 34 (ReLU gate as a Boolean-input function)**:
`ℓ(x) = max(0, ⟨w, x⟩ + a)`. -/
@[expose] def reluGate {n : ℕ} (w : Fin n → ℝ) (a : ℝ) (x : Fin n → Bool) : ℝ :=
  max 0 (∑ i, w i * boolToRealVec x i + a)

/-- **Definition 34 (ReLU gate as a matrix)**:
`L(x, y) = max(0, ⟨w₁, x⟩ + ⟨w₂, y⟩ + α)` on `{0, 1}ⁿ × {0, 1}ⁿ`. -/
@[expose] def reluGateMatrix {n : ℕ} (w₁ w₂ : Fin n → ℝ) (α : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  Matrix.of fun x y =>
    max 0 (∑ i, w₁ i * boolToRealVec x i + ∑ i, w₂ i * boolToRealVec y i + α)

/-- A matrix `L` is a ReLU gate matrix if it has the form `reluGateMatrix w₁ w₂ α`. -/
@[expose] def IsReLUGateMatrix {n : ℕ} (L : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) : Prop :=
  ∃ (w₁ w₂ : Fin n → ℝ) (α : ℝ), L = reluGateMatrix w₁ w₂ α

/-- A matrix `M` is computed by a `Σ ∘ ReLU` circuit of size `s` if it is a linear combination
of `s` ReLU gate matrices. -/
@[expose] def HasSigmaReLUCircuit {n : ℕ} (s : ℕ)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℝ) : Prop :=
  ∃ (c : Fin s → ℝ) (L : Fin s → Matrix (Fin n → Bool) (Fin n → Bool) ℝ),
    (∀ k, IsReLUGateMatrix (L k)) ∧ M = ∑ k, c k • L k

end Definitions

section LTFSimulation

/-- **Section 1.2.2 LTF simulation by ReLU**: For integer weights `w : Fin n → ℤ` and threshold
`α : ℤ`, the linear threshold function `𝟙[⟨w, x⟩ ≥ α]` is a difference of two ReLU gates. -/
theorem ltf_eq_relu_sub_relu_of_int {n : ℕ} (w : Fin n → ℤ) (α : ℤ) (x : Fin n → Bool) :
    (if (α : ℝ) ≤ ∑ i, (w i : ℝ) * boolToRealVec x i then (1 : ℝ) else 0) =
      reluGate (fun i => (w i : ℝ)) (-(α : ℝ) + 1) x -
        reluGate (fun i => (w i : ℝ)) (-(α : ℝ)) x := by
  set z : ℤ := ∑ i : Fin n, if x i then w i else 0
  have hz : (∑ i : Fin n, (w i : ℝ) * boolToRealVec x i) = (z : ℝ) := by
    simp only [z, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hxi : x i <;> simp [boolToRealVec, hxi]
  rw [reluGate, reluGate, hz]
  by_cases h : α ≤ z
  · have hr : (α : ℝ) ≤ (z : ℝ) := Int.cast_le.mpr h
    simp only [hr, ↓reduceIte]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · have hlt : z ≤ α - 1 := by omega
    have hr1 : ¬ ((α : ℝ) ≤ (z : ℝ)) := by
      have : (z : ℝ) < (α : ℝ) := Int.cast_lt.mpr (by omega)
      linarith
    have hr2 : (z : ℝ) ≤ (α : ℝ) - 1 := by exact_mod_cast hlt
    simp only [hr1, ↓reduceIte]
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring

end LTFSimulation

section StaircaseDecomposition

/-- Sum of two blocky matrices whose row and column supports are disjoint is blocky. -/
private theorem isBlocky_add_of_disjoint_support {α β K : Type*} [Semiring K]
    {A B : Matrix α β K} {X₁ X₂ : Set α} {Y₁ Y₂ : Set β}
    (hA : IsBlocky A) (hB : IsBlocky B)
    (hX : Disjoint X₁ X₂) (hY : Disjoint Y₁ Y₂)
    (hAsupp : ∀ i j, A i j ≠ 0 → i ∈ X₁ ∧ j ∈ Y₁)
    (hBsupp : ∀ i j, B i j ≠ 0 → i ∈ X₂ ∧ j ∈ Y₂) :
    IsBlocky (A + B) := by
  classical
  rcases hA with ⟨k₁, S₁, T₁, hS₁, hT₁, hAeq⟩
  rcases hB with ⟨k₂, S₂, T₂, hS₂, hT₂, hBeq⟩
  let S : Fin (k₁ + k₂) → Set α := Fin.append (fun l => S₁ l ∩ X₁) (fun l => S₂ l ∩ X₂)
  let T : Fin (k₁ + k₂) → Set β := Fin.append (fun l => T₁ l ∩ Y₁) (fun l => T₂ l ∩ Y₂)
  refine ⟨k₁ + k₂, S, T, ?_, ?_, fun i j => ?_⟩
  · intro a b
    refine Fin.addCases (fun a₁ => Fin.addCases (fun b₁ hab => ?_) (fun b₂ _ => ?_) b)
      (fun a₂ => Fin.addCases (fun b₁ _ => ?_) (fun b₂ hab => ?_) b) a
    · simp only [S, Fin.append_left]
      have hne : a₁ ≠ b₁ := fun h => hab (by rw [h])
      exact (hS₁ hne).mono Set.inter_subset_left Set.inter_subset_left
    · simp only [S, Fin.append_left, Fin.append_right]
      exact hX.mono Set.inter_subset_right Set.inter_subset_right
    · simp only [S, Fin.append_left, Fin.append_right]
      exact hX.symm.mono Set.inter_subset_right Set.inter_subset_right
    · simp only [S, Fin.append_right]
      have hne : a₂ ≠ b₂ := fun h => hab (by rw [h])
      exact (hS₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  · intro a b
    refine Fin.addCases (fun a₁ => Fin.addCases (fun b₁ hab => ?_) (fun b₂ _ => ?_) b)
      (fun a₂ => Fin.addCases (fun b₁ _ => ?_) (fun b₂ hab => ?_) b) a
    · simp only [T, Fin.append_left]
      have hne : a₁ ≠ b₁ := fun h => hab (by rw [h])
      exact (hT₁ hne).mono Set.inter_subset_left Set.inter_subset_left
    · simp only [T, Fin.append_left, Fin.append_right]
      exact hY.mono Set.inter_subset_right Set.inter_subset_right
    · simp only [T, Fin.append_left, Fin.append_right]
      exact hY.symm.mono Set.inter_subset_right Set.inter_subset_right
    · simp only [T, Fin.append_right]
      have hne : a₂ ≠ b₂ := fun h => hab (by rw [h])
      exact (hT₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  · rw [Matrix.add_apply]
    have hA' : A i j = if ∃ l, i ∈ S₁ l ∩ X₁ ∧ j ∈ T₁ l ∩ Y₁ then 1 else 0 := by
      by_cases h0 : A i j = 0
      · rw [h0]; symm
        rw [ite_eq_right_iff]
        rintro ⟨l, ⟨hi, _⟩, ⟨hj, _⟩⟩
        have h1 := hAeq i j
        have hex : ∃ l, i ∈ S₁ l ∧ j ∈ T₁ l := ⟨l, hi, hj⟩
        rw [h0] at h1
        simp only [hex, ↓reduceIte] at h1
        exact h1.symm
      · have hmem := hAsupp i j h0
        have h1 := hAeq i j
        have hex : ∃ l, i ∈ S₁ l ∧ j ∈ T₁ l := by
          by_contra hnex
          simp only [hnex, ↓reduceIte] at h1
          exact h0 h1
        rcases hex with ⟨l, hi, hj⟩
        have hex' : ∃ l, i ∈ S₁ l ∩ X₁ ∧ j ∈ T₁ l ∩ Y₁ :=
          ⟨l, ⟨hi, hmem.1⟩, ⟨hj, hmem.2⟩⟩
        have hex0 : ∃ l, i ∈ S₁ l ∧ j ∈ T₁ l := ⟨l, hi, hj⟩
        simp only [hex', hex0, ↓reduceIte] at h1 ⊢
        exact h1
    have hB' : B i j = if ∃ l, i ∈ S₂ l ∩ X₂ ∧ j ∈ T₂ l ∩ Y₂ then 1 else 0 := by
      by_cases h0 : B i j = 0
      · rw [h0]; symm
        rw [ite_eq_right_iff]
        rintro ⟨l, ⟨hi, _⟩, ⟨hj, _⟩⟩
        have h1 := hBeq i j
        have hex : ∃ l, i ∈ S₂ l ∧ j ∈ T₂ l := ⟨l, hi, hj⟩
        rw [h0] at h1
        simp only [hex, ↓reduceIte] at h1
        exact h1.symm
      · have hmem := hBsupp i j h0
        have h1 := hBeq i j
        have hex : ∃ l, i ∈ S₂ l ∧ j ∈ T₂ l := by
          by_contra hnex
          simp only [hnex, ↓reduceIte] at h1
          exact h0 h1
        rcases hex with ⟨l, hi, hj⟩
        have hex' : ∃ l, i ∈ S₂ l ∩ X₂ ∧ j ∈ T₂ l ∩ Y₂ :=
          ⟨l, ⟨hi, hmem.1⟩, ⟨hj, hmem.2⟩⟩
        have hex0 : ∃ l, i ∈ S₂ l ∧ j ∈ T₂ l := ⟨l, hi, hj⟩
        simp only [hex', hex0, ↓reduceIte] at h1 ⊢
        exact h1
    have hiff : (∃ l : Fin (k₁ + k₂), i ∈ S l ∧ j ∈ T l) ↔
        (∃ l₁, i ∈ S₁ l₁ ∩ X₁ ∧ j ∈ T₁ l₁ ∩ Y₁) ∨
        (∃ l₂, i ∈ S₂ l₂ ∩ X₂ ∧ j ∈ T₂ l₂ ∩ Y₂) := by
      constructor
      · rintro ⟨l, hi, hj⟩
        refine Fin.addCases (fun l₁ => ?_) (fun l₂ => ?_) l hi hj
        · intro hi hj; exact Or.inl ⟨l₁, by simpa [S] using hi, by simpa [T] using hj⟩
        · intro hi hj; exact Or.inr ⟨l₂, by simpa [S] using hi, by simpa [T] using hj⟩
      · rintro (⟨l₁, hi, hj⟩ | ⟨l₂, hi, hj⟩)
        · exact ⟨Fin.castAdd k₂ l₁, by simpa [S] using hi, by simpa [T] using hj⟩
        · exact ⟨Fin.natAdd k₁ l₂, by simpa [S] using hi, by simpa [T] using hj⟩
    rw [hA', hB']
    by_cases ha : ∃ l₁, i ∈ S₁ l₁ ∩ X₁ ∧ j ∈ T₁ l₁ ∩ Y₁
    · have hnb : ¬ ∃ l₂, i ∈ S₂ l₂ ∩ X₂ ∧ j ∈ T₂ l₂ ∩ Y₂ := by
        rintro ⟨l₂, ⟨_, hi₂⟩, _⟩
        rcases ha with ⟨l₁, ⟨_, hi₁⟩, _⟩
        exact Set.disjoint_left.mp hX hi₁ hi₂
      have hboth : ∃ l, i ∈ S l ∧ j ∈ T l := hiff.mpr (Or.inl ha)
      simp only [ha, hnb, hboth, ↓reduceIte, add_zero]
    · by_cases hb : ∃ l₂, i ∈ S₂ l₂ ∩ X₂ ∧ j ∈ T₂ l₂ ∩ Y₂
      · have hboth : ∃ l, i ∈ S l ∧ j ∈ T l := hiff.mpr (Or.inr hb)
        simp only [ha, hb, hboth, ↓reduceIte, zero_add]
      · have hnboth : ¬ ∃ l, i ∈ S l ∧ j ∈ T l := by
          intro h; rcases hiff.mp h with h1 | h2
          · exact ha h1
          · exact hb h2
        simp only [ha, hb, hnboth, ↓reduceIte, add_zero]

/-- Split a finite set `X` of size at most `2^(k + 1)` into two disjoint subsets `X₁, X₂` of size
at most `2^k` such that `φ` on `X₁` is everywhere `≤` `φ` on `X₂`. -/
private theorem exists_ordered_halves {α : Type*} [DecidableEq α] (φ : α → ℝ)
    (X : Finset α) (k : ℕ) (hcard : X.card ≤ 2 ^ (k + 1)) :
    ∃ X₁ X₂ : Finset α, Disjoint X₁ X₂ ∧ X = X₁ ∪ X₂ ∧
      X₁.card ≤ 2 ^ k ∧ X₂.card ≤ 2 ^ k ∧
      ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, φ x₁ ≤ φ x₂ := by
  classical
  suffices h : ∀ (m : ℕ) (S : Finset α), m ≤ S.card →
      ∃ A B : Finset α, Disjoint A B ∧ S = A ∪ B ∧ A.card = m ∧
        ∀ a ∈ A, ∀ b ∈ B, φ a ≤ φ b by
    have hm : X.card / 2 ≤ X.card := Nat.div_le_self _ 2
    rcases h (X.card / 2) X hm with ⟨X₁, X₂, hdisj, hunion, hcard1, hord⟩
    refine ⟨X₁, X₂, hdisj, hunion, ?_, ?_, hord⟩
    · have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    · have hsum : X.card = X₁.card + X₂.card := by
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
  intro m
  induction m with
  | zero =>
    intro S _
    exact ⟨∅, S, Finset.disjoint_empty_left S, by simp, rfl, fun _ ha => absurd ha (by simp)⟩
  | succ m ih =>
    intro S hm
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a₀, ha₀S, ha₀min⟩ := Finset.exists_min_image S φ hSne
    have hm' : m ≤ (S.erase a₀).card := by
      rw [Finset.card_erase_of_mem ha₀S]; omega
    rcases ih (S.erase a₀) hm' with ⟨A, B, hdisj, hunion, hAcard, hord⟩
    have ha₀A : a₀ ∉ A := fun h => by
      have : a₀ ∈ S.erase a₀ := by rw [hunion]; exact Finset.mem_union_left B h
      exact (Finset.mem_erase.mp this).1 rfl
    have ha₀B : a₀ ∉ B := fun h => by
      have : a₀ ∈ S.erase a₀ := by rw [hunion]; exact Finset.mem_union_right A h
      exact (Finset.mem_erase.mp this).1 rfl
    refine ⟨insert a₀ A, B, Finset.disjoint_insert_left.mpr ⟨ha₀B, hdisj⟩, ?_, ?_, ?_⟩
    · rw [Finset.insert_union, ← hunion, Finset.insert_erase ha₀S]
    · rw [Finset.card_insert_of_notMem ha₀A, hAcard]
    · intro a ha b hb
      rcases Finset.mem_insert.mp ha with rfl | haA
      · have hbS : b ∈ S := by
          have : b ∈ S.erase a := by rw [hunion]; exact Finset.mem_union_right A hb
          exact Finset.mem_of_mem_erase this
        exact ha₀min b hbS
      · exact hord a haA b hb

/-- **Avraham–Yehudayoff staircase lemma**: Any threshold matrix `𝟙[x ∈ X ∧ φ(x) + ψ(y) > 0]`
restricted to `X × Y` with `|X| ≤ 2ⁿ` can be expressed as a sum of `n + 1` blocky matrices
supported inside `X × Y`. -/
theorem exists_blocky_sum_of_threshold {α β : Type*}
    (φ : α → ℝ) (ψ : β → ℝ) :
    ∀ (n : ℕ) (X : Finset α) (Y : Set β), X.card ≤ 2 ^ n →
      ∃ B : Fin (n + 1) → Matrix α β ℝ,
        (∀ k, IsBlocky (B k)) ∧
        (∀ k i j, B k i j ≠ 0 → i ∈ X ∧ j ∈ Y) ∧
        ∀ i j,
          @ite ℝ (i ∈ X ∧ j ∈ Y ∧ 0 < φ i + ψ j) (Classical.propDecidable _) 1 0 =
            ∑ k, B k i j := by
  intro n
  induction n with
  | zero =>
    intro X Y hX
    classical
    by_cases hne : X.Nonempty
    · have hpos : 0 < X.card := Finset.card_pos.mpr hne
      have hle1 : X.card ≤ 1 := hX
      obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp (Nat.le_antisymm hle1 hpos)
      subst hx₀
      let B₀ : Matrix α β ℝ := Matrix.of fun i j =>
        @ite ℝ (i ∈ ({x₀} : Set α) ∧ j ∈ (Y ∩ {y | 0 < φ x₀ + ψ y}))
          (Classical.propDecidable _) 1 0
      refine ⟨fun _ => B₀, fun _ => isBlocky_rect _ _, fun _ i j hij => ?_, fun i j => ?_⟩
      · by_contra hnot
        have hfalse : ¬ (i ∈ ({x₀} : Set α) ∧ j ∈ (Y ∩ {y | 0 < φ x₀ + ψ y})) := by
          rintro ⟨hi, hj, _⟩
          exact hnot ⟨by simpa using hi, hj⟩
        have h0 : B₀ i j = 0 := by
          simp only [B₀, Matrix.of_apply, hfalse, ↓reduceIte]
        exact hij h0
      · rw [Fin.sum_univ_one]
        simp only [B₀, Matrix.of_apply, Finset.mem_singleton, Set.mem_singleton_iff,
          Set.mem_inter_iff, Set.mem_ofPred_eq]
        by_cases hi : i = x₀
        · subst hi
          by_cases hj : j ∈ Y ∧ 0 < φ i + ψ j <;> simp [hj]
        · simp [hi]
    · have hemp : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hemp
      refine ⟨fun _ => 0, fun _ => isBlocky_zero, fun _ _ _ h => absurd rfl h, fun i j => ?_⟩
      simp
  | succ n ih =>
    intro X Y hX
    classical
    rcases exists_ordered_halves φ X n hX with ⟨X₁, X₂, hdisjX, hunionX, hX₁, hX₂, hord⟩
    let Y₁ : Set β := {y ∈ Y | ∀ x₂ ∈ X₂, 0 < φ x₂ + ψ y}
    let Y₂ : Set β := Y \ Y₁
    have hdisjY : Disjoint Y₁ Y₂ := disjoint_sdiff_self_right
    have hunionY : Y₁ ∪ Y₂ = Y := Set.union_sdiff_cancel (fun _ hy => hy.1)
    rcases ih X₁ Y₁ hX₁ with ⟨A, hA_blocky, hA_supp, hA_sum⟩
    rcases ih X₂ Y₂ hX₂ with ⟨C, hC_blocky, hC_supp, hC_sum⟩
    let D : Matrix α β ℝ := Matrix.of fun i j =>
      @ite ℝ (i ∈ (X₂ : Set α) ∧ j ∈ Y₁) (Classical.propDecidable _) 1 0
    have hD_blocky : IsBlocky D := isBlocky_rect (X₂ : Set α) Y₁
    let B : Fin (n + 2) → Matrix α β ℝ := Fin.cons D (fun k => A k + C k)
    have hdisjX_set : Disjoint (X₁ : Set α) (X₂ : Set α) := Finset.disjoint_coe.mpr hdisjX
    refine ⟨B, fun k => ?_, fun k i j hij => ?_, fun i j => ?_⟩
    · refine Fin.cases ?_ (fun k' => ?_) k
      · simpa [B] using hD_blocky
      · simp only [B, Fin.cons_succ]
        exact isBlocky_add_of_disjoint_support (hA_blocky k') (hC_blocky k')
          hdisjX_set hdisjY (hA_supp k') (hC_supp k')
    · refine Fin.cases (fun h => ?_) (fun k' h => ?_) k hij
      · simp only [B, Fin.cons_zero, D, Matrix.of_apply] at h
        by_contra hnot
        have hfalse : ¬ (i ∈ (X₂ : Set α) ∧ j ∈ Y₁) := by
          rintro ⟨hi2, hj1⟩
          have hi2' : i ∈ X₂ := Finset.mem_coe.mp hi2
          exact hnot ⟨by rw [hunionX]; exact Finset.mem_union_right X₁ hi2', hj1.1⟩
        simp only [hfalse, ↓reduceIte] at h
        exact h rfl
      · simp only [B, Fin.cons_succ, Matrix.add_apply] at h
        by_cases hA0 : A k' i j = 0
        · rw [hA0, zero_add] at h
          have hc := hC_supp k' i j h
          exact ⟨by rw [hunionX]; exact Finset.mem_union_right X₁ hc.1, hc.2.1⟩
        · have ha := hA_supp k' i j hA0
          exact ⟨by rw [hunionX]; exact Finset.mem_union_left X₂ ha.1, ha.2.1⟩
    · rw [Fin.sum_univ_succ]
      simp only [B, Fin.cons_zero, Fin.cons_succ, Matrix.add_apply, Finset.sum_add_distrib]
      rw [← hA_sum i j, ← hC_sum i j]
      by_cases hjY : j ∈ Y
      · have hj_split : j ∈ Y₁ ∨ j ∈ Y₂ := by
          rw [← Set.mem_union, hunionY]; exact hjY
        by_cases hiX₁ : i ∈ X₁
        · have hiX : i ∈ X := by rw [hunionX]; exact Finset.mem_union_left X₂ hiX₁
          have hiX₂ : i ∉ X₂ := Finset.disjoint_left.mp hdisjX hiX₁
          rcases hj_split with hj₁ | hj₂
          · have hD0 : D i j = 0 := by simp [D, hiX₂]
            have hC0 :
                @ite ℝ (i ∈ X₂ ∧ j ∈ Y₂ ∧ 0 < φ i + ψ j) (Classical.propDecidable _) 1 0 = 0 := by
              simp [hiX₂]
            rw [hD0, hC0, zero_add, add_zero]
            by_cases hpos : 0 < φ i + ψ j <;> simp [hiX, hjY, hiX₁, hj₁, hpos]
          · have hnotpos : ¬ (0 < φ i + ψ j) := by
              have hnotY₁ : ¬ (j ∈ Y ∧ ∀ x₂ ∈ X₂, 0 < φ x₂ + ψ j) := hj₂.2
              push Not at hnotY₁
              rcases hnotY₁ hjY with ⟨x₂, hx₂, hle⟩
              have := hord i hiX₁ x₂ hx₂
              linarith
            have hD0 : D i j = 0 := by simp [D, hiX₂]
            rw [hD0]
            simp [hnotpos]
        · by_cases hiX₂ : i ∈ X₂
          · have hiX : i ∈ X := by rw [hunionX]; exact Finset.mem_union_right X₁ hiX₂
            rcases hj_split with hj₁ | hj₂
            · have hpos : 0 < φ i + ψ j := hj₁.2 i hiX₂
              have hD1 : D i j = 1 := by simp [D, hiX₂, hj₁]
              have hnj₂ : j ∉ Y₂ := Set.disjoint_left.mp hdisjY hj₁
              rw [hD1]
              simp [hiX, hjY, hpos, hiX₁, hnj₂]
            · have hnj₁ : j ∉ Y₁ := hj₂.2
              have hD0 : D i j = 0 := by simp [D, hnj₁]
              rw [hD0]
              by_cases hpos : 0 < φ i + ψ j <;> simp [hiX, hjY, hiX₁, hiX₂, hj₂, hpos]
          · have hiX : i ∉ X := by rw [hunionX]; simp [hiX₁, hiX₂]
            have hD0 : D i j = 0 := by simp [D, hiX₂]
            rw [hD0]
            simp [hiX, hiX₁, hiX₂]
      · have hnj₁ : j ∉ Y₁ := fun h => hjY h.1
        have hnj₂ : j ∉ Y₂ := fun h => hjY h.1
        have hD0 : D i j = 0 := by simp [D, hnj₁]
        rw [hD0]
        simp [hjY, hnj₁, hnj₂]

end StaircaseDecomposition

section CircuitLowerBound

/-- **Claim 35**: Every ReLU gate `L : {0, 1}ⁿ × {0, 1}ⁿ → ℝ` satisfies `spr(L) ≤ 3n + 3`. -/
theorem spikyRank_reluGate_le {n : ℕ} {L : Matrix (Fin n → Bool) (Fin n → Bool) ℝ}
    (hL : IsReLUGateMatrix L) :
    spikyRank L ≤ 3 * n + 3 := by
  classical
  rcases hL with ⟨w₁, w₂, α, rfl⟩
  let φ : (Fin n → Bool) → ℝ := fun x => ∑ i, w₁ i * boolToRealVec x i
  let ψ : (Fin n → Bool) → ℝ := fun y => ∑ i, w₂ i * boolToRealVec y i + α
  have hcard : (Finset.univ : Finset (Fin n → Bool)).card ≤ 2 ^ n := by simp
  rcases exists_blocky_sum_of_threshold φ ψ n Finset.univ Set.univ hcard with
    ⟨B, hB_blocky, _, hB_sum⟩
  let C₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℝ := Matrix.vecMulVec φ (fun _ => 1)
  let C₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℝ := Matrix.vecMulVec (fun _ => 1) ψ
  have hL_eq : reluGateMatrix w₁ w₂ α =
      ∑ k : Fin (n + 1), (Matrix.hadamard (B k) C₁ + Matrix.hadamard (B k) C₂) := by
    ext x y
    rw [Matrix.sum_apply]
    simp only [Matrix.add_apply, Matrix.hadamard_apply, C₁, C₂, Matrix.vecMulVec_apply,
      mul_one, one_mul, ← mul_add, ← Finset.sum_mul]
    have hsum := hB_sum x y
    simp only [Finset.mem_univ, Set.mem_univ, true_and] at hsum
    rw [← hsum]
    simp only [reluGateMatrix, Matrix.of_apply, φ, ψ, add_assoc]
    by_cases hpos : 0 < ∑ i, w₁ i * boolToRealVec x i + (∑ i, w₂ i * boolToRealVec y i + α)
    · simp only [hpos, ↓reduceIte, one_mul]
      exact max_eq_right hpos.le
    · push Not at hpos
      have hnot : ¬ (0 < ∑ i, w₁ i * boolToRealVec x i + (∑ i, w₂ i * boolToRealVec y i + α)) :=
        not_lt.mpr hpos
      simp only [hnot, ↓reduceIte, zero_mul]
      exact max_eq_left hpos
  rw [hL_eq]
  calc spikyRank (∑ k : Fin (n + 1), (Matrix.hadamard (B k) C₁ + Matrix.hadamard (B k) C₂))
      ≤ ∑ k : Fin (n + 1), spikyRank (Matrix.hadamard (B k) C₁ + Matrix.hadamard (B k) C₂) :=
        spikyRank_sum_le Finset.univ _
    _ ≤ ∑ _k : Fin (n + 1), 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : IsSpiky (Matrix.hadamard (B k) C₁) := ⟨B k, φ, fun _ => 1, hB_blocky k, rfl⟩
        have h2 : IsSpiky (Matrix.hadamard (B k) C₂) := ⟨B k, fun _ => 1, ψ, hB_blocky k, rfl⟩
        exact (spikyRank_add_le _ _).trans (Nat.add_le_add h1.spikyRank_le_one h2.spikyRank_le_one)
    _ = 2 * (n + 1) := by simp [mul_comm]
    _ ≤ 3 * n + 3 := by omega

/-- **Proposition 36 / Proposition 4 (integer form)**: If `M` is computed by a `Σ ∘ ReLU` circuit
of size `s`, then `spr(M) ≤ s * (3n + 3)`. -/
theorem spikyRank_le_of_sigmaReLU {n s : ℕ} {M : Matrix (Fin n → Bool) (Fin n → Bool) ℝ}
    (hM : HasSigmaReLUCircuit s M) :
    spikyRank M ≤ s * (3 * n + 3) := by
  rcases hM with ⟨c, L, hL, rfl⟩
  calc spikyRank (∑ k : Fin s, c k • L k)
      ≤ ∑ k : Fin s, spikyRank (c k • L k) := spikyRank_sum_le Finset.univ _
    _ ≤ ∑ k : Fin s, spikyRank (L k) := Finset.sum_le_sum fun k _ => spikyRank_smul_le (c k) (L k)
    _ ≤ ∑ _k : Fin s, (3 * n + 3) := Finset.sum_le_sum fun k _ => spikyRank_reluGate_le (hL k)
    _ = s * (3 * n + 3) := by simp

/-- **Proposition 36 / Proposition 4 (real form)**: For `M : {0, 1}ⁿ × {0, 1}ⁿ → ℝ`, if `s` is the
size of a `Σ ∘ ReLU` circuit computing `M`, then `s ≥ spr(M) / (3(n + 1))`. -/
theorem sigmaReLU_size_ge {n s : ℕ} {M : Matrix (Fin n → Bool) (Fin n → Bool) ℝ}
    (hM : HasSigmaReLUCircuit s M) :
    (spikyRank M : ℝ) / (3 * ((n : ℝ) + 1)) ≤ (s : ℝ) := by
  have h := spikyRank_le_of_sigmaReLU hM
  have hreal : (spikyRank M : ℝ) ≤ (s : ℝ) * (3 * ((n : ℝ) + 1)) := by
    have : (spikyRank M : ℝ) ≤ ((s * (3 * n + 3) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    linarith
  have hpos : (0 : ℝ) < 3 * ((n : ℝ) + 1) := by positivity
  exact (div_le_iff₀ hpos).mpr hreal

end CircuitLowerBound

end Papers.lipics_icalp_2026_106
