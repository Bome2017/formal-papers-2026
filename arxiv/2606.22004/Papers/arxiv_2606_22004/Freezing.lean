module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan de Gier, Richard Kenyon, Michael
   Wheeler, Yuyang Zhou, "The five vertex model on a rectangle", arXiv:2606.22004,
   https://arxiv.org/abs/2606.22004, DOI: https://doi.org/10.4171/aihpd/240. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2606_22004.Partition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Asymmetric Five-Vertex Model: Particle Conservation and Tail-Freezing Identities

This module proves particle-number conservation for `sixVertexMatrix`, `lMatrix`, and
`lPrimeMatrix`, horizontal and vertical splitting identities for `rowTransfer` and
`rectPartition`, and right/left tail-freezing invariance (`eq:G-right-extend`) for `G`, `F`,
and `FT`.

## Main declarations

* `Papers.arxiv_2606_22004.IsParticleConserving`,
  `Papers.arxiv_2606_22004.sixVertexMatrix_particle_conservation`: particle-number conservation
  at any nonzero vertex entry.
* `Papers.arxiv_2606_22004.rowTransfer_add`,
  `Papers.arxiv_2606_22004.rowTransfer_empty_tail`,
  `Papers.arxiv_2606_22004.rectPartition_col_add`: horizontal decomposition and empty-tail
  freezing of row and rectangular transfer operators.
* `Papers.arxiv_2606_22004.partitionG_right_extend`,
  `Papers.arxiv_2606_22004.partitionG_left_extend`,
  `Papers.arxiv_2606_22004.partitionF_eq_partitionFFinite_of_le`,
  `Papers.arxiv_2606_22004.partitionFTFinite_left_extend`: tail-freezing identities for `G`,
  `F`, and `FT`.

## Source correspondence

* `sections/one.tex` (lines 37-38): empty-column invariance.
* `sections/two.tex` (lines 28-40, 84-93): tail freezing and
  `eq:G-right-extend`.
-/

public section

namespace Papers.arxiv_2606_22004

open scoped BigOperators

section ConservationAndFreezing

variable {K : Type*} [Field K]

/-- Boolean occupation indicator `1` for `true`, `0` for `false`. -/
def boolNat (b : Bool) : ℕ := if b then 1 else 0

@[simp]
theorem boolNat_false : boolNat false = 0 := by rw [boolNat]; rfl

@[simp]
theorem boolNat_true : boolNat true = 1 := by rw [boolNat]; rfl

/-- Particle-number conservation predicate for a `4 × 4` vertex matrix: every nonzero entry
satisfies `left + bottom = right + top`. -/
def IsParticleConserving (M : Matrix (Bool × Bool) (Bool × Bool) K) : Prop :=
  ∀ l b r t : Bool, vertexEntry M l b r t ≠ 0 →
    boolNat l + boolNat b = boolNat r + boolNat t

/-- Every nonzero entry of `sixVertexMatrix` conserves particle count
`(left + bottom = right + top)`. -/
theorem sixVertexMatrix_particle_conservation {w₁ w₂ w₃ w₄ w₅ w₆ : K} {l b r t : Bool}
    (h : vertexEntry (sixVertexMatrix w₁ w₂ w₃ w₄ w₅ w₆) l b r t ≠ 0) :
    (if l then 1 else 0 : ℕ) + (if b then 1 else 0) =
      (if r then 1 else 0) + (if t then 1 else 0) := by
  cases l <;> cases b <;> cases r <;> cases t <;> simp_all [vertexEntry_apply]

/-- `sixVertexMatrix` is particle-conserving. -/
theorem isParticleConserving_sixVertexMatrix (w₁ w₂ w₃ w₄ w₅ w₆ : K) :
    IsParticleConserving (sixVertexMatrix w₁ w₂ w₃ w₄ w₅ w₆) :=
  fun _ _ _ _ h ↦ sixVertexMatrix_particle_conservation h

/-- Every nonzero entry of `lMatrix` conserves particle count. -/
theorem lMatrix_particle_conservation {r α ζRt : K} {l b rt t : Bool}
    (h : vertexEntry (lMatrix r α ζRt) l b rt t ≠ 0) :
    (if l then 1 else 0 : ℕ) + (if b then 1 else 0) =
      (if rt then 1 else 0) + (if t then 1 else 0) := by
  rw [lMatrix_def] at h; exact sixVertexMatrix_particle_conservation h

/-- `lMatrix` is particle-conserving. -/
theorem isParticleConserving_lMatrix (r α ζRt : K) :
    IsParticleConserving (lMatrix r α ζRt) :=
  fun _ _ _ _ h ↦ lMatrix_particle_conservation h

/-- Every nonzero entry of `lPrimeMatrix` conserves particle count. -/
theorem lPrimeMatrix_particle_conservation {r α ζRt : K} {l b rt t : Bool}
    (h : vertexEntry (lPrimeMatrix r α ζRt) l b rt t ≠ 0) :
    (if l then 1 else 0 : ℕ) + (if b then 1 else 0) =
      (if rt then 1 else 0) + (if t then 1 else 0) := by
  rw [lPrimeMatrix_def] at h; exact sixVertexMatrix_particle_conservation h

/-- `lPrimeMatrix` is particle-conserving. -/
theorem isParticleConserving_lPrimeMatrix (r α ζRt : K) :
    IsParticleConserving (lPrimeMatrix r α ζRt) :=
  fun _ _ _ _ h ↦ lPrimeMatrix_particle_conservation h

theorem vertexEntry_lMatrix_empty (r α ζRt : K) :
    vertexEntry (lMatrix r α ζRt) false false false false = 1 := by
  rw [lMatrix_def, vertexEntry_apply, sixVertexMatrix_apply]

theorem vertexEntry_lMatrix_occupied (r α ζRt : K) :
    vertexEntry (lMatrix r α ζRt) true false true false =
      weightW4 α (ζRt ^ 2) / weightW1 r α (ζRt ^ 2) := by
  rw [lMatrix_def, vertexEntry_apply, sixVertexMatrix_apply]

theorem vertexEntry_lPrimeMatrix_empty (r α ζRt : K) :
    vertexEntry (lPrimeMatrix r α ζRt) false false false false =
      weightW1 r α (ζRt ^ 2) / weightW4 α (ζRt ^ 2) := by
  rw [lPrimeMatrix_def, vertexEntry_apply, sixVertexMatrix_apply]

theorem vertexEntry_lPrimeMatrix_occupied (r α ζRt : K) :
    vertexEntry (lPrimeMatrix r α ζRt) true false true false = 1 := by
  rw [lPrimeMatrix_def, vertexEntry_apply, sixVertexMatrix_apply]

/-- Cast invariance of `rowTransfer` along a column-count equality. -/
theorem rowTransfer_cast {N₁ N₂ : ℕ} (h : N₁ = N₂)
    (M₁ : Fin N₁ → Matrix (Bool × Bool) (Bool × Bool) K)
    (M₂ : Fin N₂ → Matrix (Bool × Bool) (Bool × Bool) K)
    (lBC rBC : Bool) (bot₁ top₁ : Fin N₁ → Bool) (bot₂ top₂ : Fin N₂ → Bool)
    (hM : ∀ j : Fin N₁, M₁ j = M₂ (Fin.cast h j))
    (hb : ∀ j : Fin N₁, bot₁ j = bot₂ (Fin.cast h j))
    (ht : ∀ j : Fin N₁, top₁ j = top₂ (Fin.cast h j)) :
    rowTransfer N₁ M₁ lBC rBC bot₁ top₁ = rowTransfer N₂ M₂ lBC rBC bot₂ top₂ := by
  subst h; obtain rfl := funext hM; obtain rfl := funext hb; obtain rfl := funext ht; rfl

/-- Cast invariance of `rectPartition` along a row-count equality. -/
theorem rectPartition_cast {M₁ M₂ N : ℕ} (h : M₁ = M₂)
    (verts₁ : Fin M₁ → Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (verts₂ : Fin M₂ → Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (l₁ r₁ : Fin M₁ → Bool) (l₂ r₂ : Fin M₂ → Bool)
    (hv : ∀ i : Fin M₁, verts₁ i = verts₂ (Fin.cast h i))
    (hl : ∀ i : Fin M₁, l₁ i = l₂ (Fin.cast h i))
    (hr : ∀ i : Fin M₁, r₁ i = r₂ (Fin.cast h i)) (botBC topBC : Fin N → Bool) :
    rectPartition M₁ N verts₁ l₁ r₁ botBC topBC =
      rectPartition M₂ N verts₂ l₂ r₂ botBC topBC := by
  subst h; obtain rfl := funext hv; obtain rfl := funext hl; obtain rfl := funext hr; rfl

/-- Cast invariance of `rectPartition` along a column-count equality. -/
theorem rectPartition_colCast {M N₁ N₂ : ℕ} (h : N₁ = N₂)
    (verts₁ : Fin M → Fin N₁ → Matrix (Bool × Bool) (Bool × Bool) K)
    (verts₂ : Fin M → Fin N₂ → Matrix (Bool × Bool) (Bool × Bool) K)
    (lBC rBC : Fin M → Bool) (bot₁ top₁ : Fin N₁ → Bool) (bot₂ top₂ : Fin N₂ → Bool)
    (hv : ∀ i j, verts₁ i j = verts₂ i (Fin.cast h j))
    (hb : ∀ j, bot₁ j = bot₂ (Fin.cast h j))
    (ht : ∀ j, top₁ j = top₂ (Fin.cast h j)) :
    rectPartition M N₁ verts₁ lBC rBC bot₁ top₁ =
      rectPartition M N₂ verts₂ lBC rBC bot₂ top₂ := by
  subst h; obtain rfl : verts₁ = verts₂ := funext fun i ↦ funext (hv i)
  obtain rfl := funext hb; obtain rfl := funext ht; rfl

/-- Splitting a single-row transfer matrix horizontally into `N₁ + N₂` columns over the
intermediate horizontal bond at column `N₁`. -/
theorem rowTransfer_add (N₁ N₂ : ℕ)
    (M : Fin (N₁ + N₂) → Matrix (Bool × Bool) (Bool × Bool) K)
    (lBC rBC : Bool) (bot top : Fin (N₁ + N₂) → Bool) :
    rowTransfer (N₁ + N₂) M lBC rBC bot top =
      ∑ mid : Bool,
        rowTransfer N₁ (fun j ↦ M (Fin.castAdd N₂ j)) lBC mid
            (fun j ↦ bot (Fin.castAdd N₂ j)) (fun j ↦ top (Fin.castAdd N₂ j)) *
          rowTransfer N₂ (fun j ↦ M (Fin.natAdd N₁ j)) mid rBC
            (fun j ↦ bot (Fin.natAdd N₁ j)) (fun j ↦ top (Fin.natAdd N₁ j)) := by
  induction N₁ generalizing lBC with
  | zero =>
      simp only [rowTransfer_zero, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single lBC]
      · simp only [↓reduceIte]
        exact rowTransfer_cast (Nat.zero_add N₂) M (fun j ↦ M (Fin.natAdd 0 j)) lBC rBC bot top
          (fun j ↦ bot (Fin.natAdd 0 j)) (fun j ↦ top (Fin.natAdd 0 j))
          (fun j ↦ congrArg M (Fin.ext (Nat.zero_add j.1).symm))
          (fun j ↦ congrArg bot (Fin.ext (Nat.zero_add j.1).symm))
          (fun j ↦ congrArg top (Fin.ext (Nat.zero_add j.1).symm))
      · intro b _ hb; simp [Ne.symm hb]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  | succ n ih =>
      have hcast : n + 1 + N₂ = (n + N₂) + 1 := Nat.succ_add n N₂
      rw [rowTransfer_cast hcast M (fun j ↦ M (Fin.cast hcast.symm j)) lBC rBC bot top
        (fun j ↦ bot (Fin.cast hcast.symm j)) (fun j ↦ top (Fin.cast hcast.symm j))
        (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp), rowTransfer_succ]
      simp_rw [rowTransfer_succ]
      have htail : ∀ x : Bool,
          rowTransfer (n + N₂) (Fin.tail (fun j ↦ M (Fin.cast hcast.symm j))) x rBC
              (Fin.tail (fun j ↦ bot (Fin.cast hcast.symm j)))
              (Fin.tail (fun j ↦ top (Fin.cast hcast.symm j))) =
            ∑ mid : Bool,
              rowTransfer n (Fin.tail (fun j ↦ M (Fin.castAdd N₂ j))) x mid
                  (Fin.tail (fun j ↦ bot (Fin.castAdd N₂ j)))
                  (Fin.tail (fun j ↦ top (Fin.castAdd N₂ j))) *
                rowTransfer N₂ (fun j ↦ M (Fin.natAdd (n + 1) j)) mid rBC
                  (fun j ↦ bot (Fin.natAdd (n + 1) j))
                  (fun j ↦ top (Fin.natAdd (n + 1) j)) := by
        intro x
        change rowTransfer (n + N₂) (fun j ↦ M (Fin.cast hcast.symm j.succ)) x rBC
          (fun j ↦ bot (Fin.cast hcast.symm j.succ))
          (fun j ↦ top (Fin.cast hcast.symm j.succ)) = _
        rw [ih]; refine Finset.sum_congr rfl fun mid _ ↦ ?_; congr 1
        exact rowTransfer_cast rfl _ _ mid rBC _ _ _ _
          (fun j ↦ congrArg M (Fin.ext (Nat.add_right_comm n j.1 1)))
          (fun j ↦ congrArg bot (Fin.ext (Nat.add_right_comm n j.1 1)))
          (fun j ↦ congrArg top (Fin.ext (Nat.add_right_comm n j.1 1)))
      simp_rw [htail, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun mid _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      have h0 : Fin.cast hcast.symm (0 : Fin ((n + N₂) + 1)) =
          Fin.castAdd N₂ (0 : Fin (n + 1)) := Fin.ext rfl
      simp only [h0]; ring

private lemma rowTransfer_sum_eq_single_const (N : ℕ)
    (M : Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (lBC rBC : Bool) (bot top : Fin N → Bool) (b : Bool) (P : Prop) [Decidable P]
    (hiff : P ↔ lBC = b ∧ rBC = b ∧ bot = (fun _ ↦ false) ∧ top = (fun _ ↦ false))
    (hforce : ∀ h : Fin (N + 1) → Bool, h 0 = lBC → h ⟨N, Nat.lt_succ_self N⟩ = rBC →
      (∀ j : Fin N, vertexEntry (M j) (h j.castSucc) (bot j) (h j.succ) (top j) ≠ 0) →
      P ∧ h = fun _ ↦ b) :
    rowTransfer N M lBC rBC bot top =
      if P then ∏ j : Fin N, vertexEntry (M j) b false b false else 0 := by
  rw [rowTransfer_def]; by_cases hP : P
  · obtain ⟨hl, hr, hb, ht⟩ := hiff.mp hP; subst hb ht; simp only [hP, ↓reduceIte]
    rw [Finset.sum_eq_single (fun _ ↦ b)]
    · simp [hl, hr]
    · intro h _ hne
      by_cases hc : h 0 = lBC ∧ h ⟨N, Nat.lt_succ_self N⟩ = rBC
      · simp only [hc.1, hc.2, and_self, ↓reduceIte]; apply Finset.prod_eq_zero_iff.mpr
        by_contra hall; push Not at hall
        exact hne (hforce h hc.1 hc.2 (fun j ↦ hall j (Finset.mem_univ j))).2
      · simp [hc]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · simp only [hP, ↓reduceIte]; refine Finset.sum_eq_zero fun h _ ↦ ?_
    by_cases hc : h 0 = lBC ∧ h ⟨N, Nat.lt_succ_self N⟩ = rBC
    · simp only [hc.1, hc.2, and_self, ↓reduceIte]; apply Finset.prod_eq_zero_iff.mpr
      by_contra hall; push Not at hall
      exact hP (hforce h hc.1 hc.2 (fun j ↦ hall j (Finset.mem_univ j))).1
    · simp [hc]

private lemma bool_step_backward {N : ℕ} (h : Fin (N + 1) → Bool) (s : Fin N → Bool) (b : Bool)
    (hstep : ∀ j : Fin N, boolNat (h j.castSucc) + boolNat (if b then false else s j) =
      boolNat (h j.succ) + boolNat (if b then s j else false))
    (hN : h ⟨N, Nat.lt_succ_self N⟩ = b) :
    (∀ i : Fin (N + 1), h i = b) ∧ s = fun _ ↦ false := by
  have hind : ∀ d : ℕ, d ≤ N → h ⟨N - d, by omega⟩ = b := by
    intro d; induction d with
    | zero => intro _; simpa using hN
    | succ d ih =>
        intro hd; let j : Fin N := ⟨N - (d + 1), by omega⟩
        have hsj : h j.succ = b := by
          have : j.succ = ⟨N - d, by omega⟩ := Fin.ext (by simp [j]; omega)
          rw [this]; exact ih (by omega)
        have hcj : h j.castSucc = h ⟨N - (d + 1), by omega⟩ := rfl
        have hstepj := hstep j; rw [hsj, hcj] at hstepj
        cases b <;> cases hj : h ⟨N - (d + 1), by omega⟩ <;> cases hsj' : s j <;>
          simp_all [boolNat]
  have hh : ∀ i : Fin (N + 1), h i = b := fun i ↦ by
    have := hind (N - i.1) (Nat.sub_le N i.1)
    have hi : (⟨N - (N - i.1), by omega⟩ : Fin (N + 1)) = i := Fin.ext (by simp; omega)
    rwa [hi] at this
  refine ⟨hh, funext fun j ↦ ?_⟩
  have hstepj := hstep j; rw [hh j.castSucc, hh j.succ] at hstepj
  cases b <;> cases hs2 : s j <;> simp [boolNat, hs2] at hstepj <;> rfl

private lemma bool_step_forward {N : ℕ} (h : Fin (N + 1) → Bool) (s : Fin N → Bool) (b : Bool)
    (hstep : ∀ j : Fin N, boolNat (h j.castSucc) + boolNat (if b then s j else false) =
      boolNat (h j.succ) + boolNat (if b then false else s j))
    (h0 : h 0 = b) :
    (∀ i : Fin (N + 1), h i = b) ∧ s = fun _ ↦ false := by
  have hind : ∀ (i : ℕ) (hi : i ≤ N), h ⟨i, Nat.lt_succ_of_le hi⟩ = b := by
    intro i; induction i with
    | zero => intro _; exact h0
    | succ i ih =>
        intro hi; let j : Fin N := ⟨i, by omega⟩
        have hcj : h j.castSucc = h ⟨i, Nat.lt_succ_of_le (by omega)⟩ := rfl
        have hsj : h j.succ = h ⟨i + 1, Nat.lt_succ_of_le hi⟩ := rfl
        have hstepj := hstep j; rw [hcj, ih (by omega), hsj] at hstepj
        cases b <;> cases hj : h ⟨i + 1, Nat.lt_succ_of_le hi⟩ <;> cases hsj' : s j <;>
          simp_all [boolNat]
  have hh : ∀ i : Fin (N + 1), h i = b := fun i ↦ hind i.1 (Nat.le_of_lt_succ i.isLt)
  refine ⟨hh, funext fun j ↦ ?_⟩
  have hstepj := hstep j; rw [hh j.castSucc, hh j.succ] at hstepj
  cases b <;> cases hs2 : s j <;> simp [boolNat, hs2] at hstepj <;> rfl

/-- Single-row freezing from the right when `rightBC = b` forces all horizontal bonds to `b`
and vertical differences `s` to `false`. -/
theorem rowTransfer_zero_right (b : Bool) (N : ℕ)
    (M : Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (hM : ∀ j, IsParticleConserving (M j)) (lBC : Bool) (s : Fin N → Bool) :
    rowTransfer N M lBC b (if b then fun _ ↦ false else s) (if b then s else fun _ ↦ false) =
      if lBC = b ∧ s = (fun _ ↦ false) then
        ∏ j : Fin N, vertexEntry (M j) b false b false
      else 0 := by
  refine rowTransfer_sum_eq_single_const N M lBC b _ _ b (lBC = b ∧ s = fun _ ↦ false)
    (by cases b <;> simp [funext_iff]) (fun h hl hr hnz ↦ ?_)
  have hs : ∀ j : Fin N, boolNat (h j.castSucc) + boolNat (if b then false else s j) =
      boolNat (h j.succ) + boolNat (if b then s j else false) := fun j ↦ by
    cases b <;> exact hM j _ _ _ _ (hnz j)
  obtain ⟨hh, hbot⟩ := bool_step_backward h s b hs hr
  exact ⟨⟨(hh 0).symm.trans hl |>.symm, hbot⟩, funext hh⟩

/-- Single-row freezing from the left when `leftBC = b` forces all horizontal bonds to `b`
and vertical differences `s` to `false`. -/
theorem rowTransfer_zero_left (b : Bool) (N : ℕ)
    (M : Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (hM : ∀ j, IsParticleConserving (M j)) (rBC : Bool) (s : Fin N → Bool) :
    rowTransfer N M b rBC (if b then s else fun _ ↦ false) (if b then fun _ ↦ false else s) =
      if rBC = b ∧ s = (fun _ ↦ false) then
        ∏ j : Fin N, vertexEntry (M j) b false b false
      else 0 := by
  refine rowTransfer_sum_eq_single_const N M b rBC _ _ b (rBC = b ∧ s = fun _ ↦ false)
    (by cases b <;> simp [funext_iff]) (fun h hl hr hnz ↦ ?_)
  have hs : ∀ j : Fin N, boolNat (h j.castSucc) + boolNat (if b then s j else false) =
      boolNat (h j.succ) + boolNat (if b then false else s j) := fun j ↦ by
    cases b <;> exact hM j _ _ _ _ (hnz j)
  obtain ⟨hh, hbot⟩ := bool_step_forward h s b hs hl
  exact ⟨⟨(hh ⟨N, Nat.lt_succ_self N⟩).symm.trans hr |>.symm, hbot⟩, funext hh⟩

/-- Single-row empty right-tail freezing (`bot = 0, top = 0, rightBC = false` forces `mid = 0`
and tail factor `1` when `(0,0,0,0)` has weight `1`). -/
theorem rowTransfer_empty_tail (N₁ N₂ : ℕ)
    (M : Fin (N₁ + N₂) → Matrix (Bool × Bool) (Bool × Bool) K)
    (hM : ∀ j l b r t, vertexEntry (M j) l b r t ≠ 0 →
      (if l then 1 else 0 : ℕ) + (if b then 1 else 0) =
        (if r then 1 else 0) + (if t then 1 else 0))
    (h1 : ∀ j : Fin N₂, vertexEntry (M (Fin.natAdd N₁ j)) false false false false = 1)
    (lBC : Bool) (bot top : Fin (N₁ + N₂) → Bool)
    (hbot : ∀ j : Fin N₂, bot (Fin.natAdd N₁ j) = false)
    (htop : ∀ j : Fin N₂, top (Fin.natAdd N₁ j) = false) :
    rowTransfer (N₁ + N₂) M lBC false bot top =
      rowTransfer N₁ (fun j ↦ M (Fin.castAdd N₂ j)) lBC false
        (fun j ↦ bot (Fin.castAdd N₂ j)) (fun j ↦ top (Fin.castAdd N₂ j)) := by
  rw [rowTransfer_add]
  have hbt : (fun j : Fin N₂ ↦ bot (Fin.natAdd N₁ j)) = (fun _ ↦ false) := funext hbot
  have htt : (fun j : Fin N₂ ↦ top (Fin.natAdd N₁ j)) = (fun _ ↦ false) := funext htop
  rw [hbt, htt]
  have hzero := fun x ↦ rowTransfer_zero_right false N₂ _ (fun j ↦ hM (Fin.natAdd N₁ j)) x
    (fun _ ↦ false)
  simp only [Bool.false_eq_true, ↓reduceIte] at hzero
  simp_rw [hzero, h1, Finset.prod_const_one, Fintype.sum_bool]; simp

/-- Reindex a sum over `Fin (N₁ + N₂) → Bool` by splitting into left and right blocks. -/
theorem sum_fin_add_bool {α : Type*} [AddCommMonoid α] (N₁ N₂ : ℕ)
    (f : (Fin (N₁ + N₂) → Bool) → α) :
    (∑ g : Fin (N₁ + N₂) → Bool, f g) =
      ∑ g₁ : Fin N₁ → Bool, ∑ g₂ : Fin N₂ → Bool, f (Fin.append g₁ g₂) := by
  let e : (Fin (N₁ + N₂) → Bool) ≃ (Fin N₁ → Bool) × (Fin N₂ → Bool) :=
    ⟨fun g ↦ (fun j ↦ g (Fin.castAdd N₂ j), fun j ↦ g (Fin.natAdd N₁ j)),
     fun p ↦ Fin.append p.1 p.2,
     fun g ↦ funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)),
     fun ⟨g₁, g₂⟩ ↦ by ext j <;> simp⟩
  rw [Fintype.sum_equiv e f (fun p ↦ f (Fin.append p.1 p.2))
    (fun g ↦ congrArg f (e.left_inv g).symm)]
  exact Fintype.sum_prod_type _

private lemma fin_append_snoc_eq {α : Type*} {m : ℕ} (f : Fin (m + 1) → α) (i : Fin (m + 1)) :
    Fin.append (fun j : Fin m ↦ f j.castSucc) (fun _ : Fin 1 ↦ f (Fin.last m)) i = f i := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hl : Fin.last m = Fin.natAdd m (0 : Fin 1) := Fin.ext rfl
    rw [hl, Fin.append_right]
  · have hc : j.castSucc = Fin.castAdd 1 j := Fin.ext rfl
    rw [hc, Fin.append_left]; simp [hc]

private lemma rectPartition_snoc (m N : ℕ)
    (verts : Fin (m + 1) → Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (leftBC rightBC : Fin (m + 1) → Bool) (botBC topBC : Fin N → Bool) :
    rectPartition (m + 1) N verts leftBC rightBC botBC topBC =
      ∑ mid : Fin N → Bool,
        rectPartition m N (fun i ↦ verts i.castSucc)
            (fun i ↦ leftBC i.castSucc) (fun i ↦ rightBC i.castSucc) mid topBC *
          rowTransfer N (verts (Fin.last m)) (leftBC (Fin.last m)) (rightBC (Fin.last m))
            botBC mid := by
  rw [rectPartition_cast rfl verts
    (Fin.append (fun i : Fin m ↦ verts i.castSucc) (fun _ : Fin 1 ↦ verts (Fin.last m)))
    leftBC rightBC
    (Fin.append (fun i : Fin m ↦ leftBC i.castSucc) (fun _ : Fin 1 ↦ leftBC (Fin.last m)))
    (Fin.append (fun i : Fin m ↦ rightBC i.castSucc) (fun _ : Fin 1 ↦ rightBC (Fin.last m)))
    (fun i ↦ (fin_append_snoc_eq verts i).symm)
    (fun i ↦ (fin_append_snoc_eq leftBC i).symm)
    (fun i ↦ (fin_append_snoc_eq rightBC i).symm) botBC topBC, rectPartition_add m 1 N]
  simp only [rectPartition_one]

private lemma sum_swap4 {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → K) :
    (∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, f a b c d) =
      ∑ d : D, ∑ c : C, ∑ b : B, ∑ a : A, f a b c d := by
  calc _ = ∑ a, ∑ b, ∑ d, ∑ c, f a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a, ∑ d, ∑ b, ∑ c, f a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ b, ∑ c, f a b c d := Finset.sum_comm
    _ = ∑ d, ∑ a, ∑ c, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Horizontal splitting of `rectPartition` across `N₁ + N₂` columns over the vertical seam
of horizontal bonds. -/
theorem rectPartition_col_add (M N₁ N₂ : ℕ)
    (verts : Fin M → Fin (N₁ + N₂) → Matrix (Bool × Bool) (Bool × Bool) K)
    (leftBC rightBC : Fin M → Bool) (botBC topBC : Fin (N₁ + N₂) → Bool) :
    rectPartition M (N₁ + N₂) verts leftBC rightBC botBC topBC =
      ∑ mid : Fin M → Bool,
        rectPartition M N₁ (fun i j ↦ verts i (Fin.castAdd N₂ j)) leftBC mid
            (fun j ↦ botBC (Fin.castAdd N₂ j)) (fun j ↦ topBC (Fin.castAdd N₂ j)) *
          rectPartition M N₂ (fun i j ↦ verts i (Fin.natAdd N₁ j)) mid rightBC
            (fun j ↦ botBC (Fin.natAdd N₁ j)) (fun j ↦ topBC (Fin.natAdd N₁ j)) := by
  induction M generalizing topBC with
  | zero =>
      simp only [rectPartition_zero]
      let e0 : (Fin 0 → Bool) ≃ Unit := ⟨fun _ ↦ (), fun _ i ↦ i.elim0,
        fun f ↦ funext fun i ↦ i.elim0, fun _ ↦ rfl⟩
      rw [Fintype.sum_equiv e0 _ (fun _ ↦
        (if (fun j : Fin N₁ ↦ botBC (Fin.castAdd N₂ j)) =
            (fun j : Fin N₁ ↦ topBC (Fin.castAdd N₂ j)) then (1 : K) else 0) *
          (if (fun j : Fin N₂ ↦ botBC (Fin.natAdd N₁ j)) =
            (fun j : Fin N₂ ↦ topBC (Fin.natAdd N₁ j)) then 1 else 0)) (fun _ ↦ rfl),
        Fintype.sum_unique]
      have hiff : botBC = topBC ↔
          (fun j : Fin N₁ ↦ botBC (Fin.castAdd N₂ j)) =
            (fun j : Fin N₁ ↦ topBC (Fin.castAdd N₂ j)) ∧
          (fun j : Fin N₂ ↦ botBC (Fin.natAdd N₁ j)) =
            (fun j : Fin N₂ ↦ topBC (Fin.natAdd N₁ j)) :=
        ⟨fun h ↦ ⟨funext fun j ↦ congr_fun h _, funext fun j ↦ congr_fun h _⟩,
         fun ⟨h1, h2⟩ ↦ funext (Fin.addCases (congr_fun h1) (congr_fun h2))⟩
      by_cases hb1 : (fun j : Fin N₁ ↦ botBC (Fin.castAdd N₂ j)) =
          (fun j : Fin N₁ ↦ topBC (Fin.castAdd N₂ j)) <;>
        by_cases hb2 : (fun j : Fin N₂ ↦ botBC (Fin.natAdd N₁ j)) =
          (fun j : Fin N₂ ↦ topBC (Fin.natAdd N₁ j)) <;> simp [hiff, hb1, hb2]
  | succ m ih =>
      simp only [rectPartition_succ]; rw [sum_fin_add_bool N₁ N₂]; simp_rw [rowTransfer_add, ih]
      let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
        ⟨fun f ↦ (f 0, Fin.tail f), fun p ↦ Fin.cons p.1 p.2,
         fun f ↦ funext (Fin.cases rfl (fun _ ↦ rfl)), fun p ↦ by ext <;> simp⟩
      have hR := (Fintype.sum_equiv e _ (fun p ↦
        (∑ mid : Fin N₁ → Bool,
          rowTransfer N₁ (fun j ↦ verts 0 (Fin.castAdd N₂ j)) (leftBC 0) p.1 mid
              (fun j ↦ topBC (Fin.castAdd N₂ j)) *
            rectPartition m N₁ (fun i j ↦ verts i.succ (Fin.castAdd N₂ j))
              (fun i ↦ leftBC i.succ) p.2 (fun j ↦ botBC (Fin.castAdd N₂ j)) mid) *
        (∑ mid : Fin N₂ → Bool,
          rowTransfer N₂ (fun j ↦ verts 0 (Fin.natAdd N₁ j)) p.1 (rightBC 0) mid
              (fun j ↦ topBC (Fin.natAdd N₁ j)) *
            rectPartition m N₂ (fun i j ↦ verts i.succ (Fin.natAdd N₁ j))
              p.2 (fun i ↦ rightBC i.succ) (fun j ↦ botBC (Fin.natAdd N₁ j)) mid))
        (fun _ ↦ rfl)).symm
      change _ = ∑ x : Fin (m + 1) → Bool,
        (∑ mid : Fin N₁ → Bool,
          rowTransfer N₁ (fun j ↦ verts 0 (Fin.castAdd N₂ j)) (leftBC 0) (e x).1 mid
              (fun j ↦ topBC (Fin.castAdd N₂ j)) *
            rectPartition m N₁ (fun i j ↦ verts i.succ (Fin.castAdd N₂ j))
              (fun i ↦ leftBC i.succ) (e x).2 (fun j ↦ botBC (Fin.castAdd N₂ j)) mid) *
        (∑ mid : Fin N₂ → Bool,
          rowTransfer N₂ (fun j ↦ verts 0 (Fin.natAdd N₁ j)) (e x).1 (rightBC 0) mid
              (fun j ↦ topBC (Fin.natAdd N₁ j)) *
            rectPartition m N₂ (fun i j ↦ verts i.succ (Fin.natAdd N₁ j))
              (e x).2 (fun i ↦ rightBC i.succ) (fun j ↦ botBC (Fin.natAdd N₁ j)) mid)
      rw [← hR, Fintype.sum_prod_type]
      simp only [Fin.append_left, Fin.append_right, Finset.sum_mul, Finset.mul_sum]
      refine (sum_swap4 (fun (v₁ : Fin N₁ → Bool) (v₂ : Fin N₂ → Bool) (x2 : Fin m → Bool)
          (i : Bool) ↦
        (rowTransfer N₁ (fun j ↦ verts 0 (Fin.castAdd N₂ j)) (leftBC 0) i v₁
            (fun j ↦ topBC (Fin.castAdd N₂ j)) *
          rowTransfer N₂ (fun j ↦ verts 0 (Fin.natAdd N₁ j)) i (rightBC 0) v₂
            (fun j ↦ topBC (Fin.natAdd N₁ j))) *
        (rectPartition m N₁ (fun i j ↦ verts i.succ (Fin.castAdd N₂ j))
            (fun i ↦ leftBC i.succ) x2 (fun j ↦ botBC (Fin.castAdd N₂ j)) v₁ *
          rectPartition m N₂ (fun i j ↦ verts i.succ (Fin.natAdd N₁ j))
            x2 (fun i ↦ rightBC i.succ) (fun j ↦ botBC (Fin.natAdd N₁ j)) v₂))).trans ?_
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Multi-row freezing from the right when `rightBC = fun _ ↦ b` and the corresponding top/bottom
boundary is empty. -/
theorem rectPartition_empty_right (b : Bool) (M N : ℕ)
    (verts : Fin M → Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (hverts : ∀ i j, IsParticleConserving (verts i j))
    (h1 : ∀ i j, vertexEntry (verts i j) b false b false = 1)
    (leftBC : Fin M → Bool) (s : Fin N → Bool) :
    rectPartition M N verts leftBC (fun _ ↦ b)
        (if b then fun _ ↦ false else s) (if b then s else fun _ ↦ false) =
      if leftBC = (fun _ ↦ b) ∧ s = (fun _ ↦ false) then 1 else 0 := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    induction M generalizing s with
    | zero => have hl : leftBC = (fun _ ↦ false) := funext fun i ↦ i.elim0; simp [hl]
    | succ m ih =>
        simp only [rectPartition_succ]
        have hz := fun mid ↦ rowTransfer_zero_right false N (verts 0) (hverts 0) (leftBC 0) mid
        simp only [Bool.false_eq_true, ↓reduceIte, h1 0, Finset.prod_const_one] at hz
        simp_rw [hz]
        by_cases hl0 : leftBC 0 = false
        · rw [Finset.sum_eq_single (fun _ ↦ false)]
          · simp only [hl0, and_self, ↓reduceIte, one_mul,
              ih (verts := fun i ↦ verts i.succ) (hverts := fun i ↦ hverts i.succ)
                (h1 := fun i ↦ h1 i.succ) (leftBC := fun i ↦ leftBC i.succ) s]
            have hiff : leftBC = (fun _ ↦ false) ↔
                (fun i : Fin m ↦ leftBC i.succ) = (fun _ ↦ false) :=
              ⟨fun h ↦ funext fun i ↦ congr_fun h i.succ,
               fun h ↦ funext (Fin.cases hl0 (fun i ↦ congr_fun h i))⟩
            simp [hiff]
          · intro mid _ hne; simp [hl0, hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · have hne : ¬ (leftBC = (fun _ ↦ false) ∧ s = (fun _ ↦ false)) :=
            fun ⟨h, _⟩ ↦ hl0 (congr_fun h 0)
          simp [hl0, hne]
  · simp only [↓reduceIte]
    induction M generalizing s with
    | zero => have hl : leftBC = (fun _ ↦ true) := funext fun i ↦ i.elim0; simp [hl, eq_comm]
    | succ m ih =>
        simp only [rectPartition_snoc]
        have hz := fun mid ↦ rowTransfer_zero_right true N (verts (Fin.last m))
          (hverts (Fin.last m)) (leftBC (Fin.last m)) mid
        simp only [↓reduceIte, h1 (Fin.last m), Finset.prod_const_one] at hz
        simp_rw [hz]
        by_cases hlm : leftBC (Fin.last m) = true
        · rw [Finset.sum_eq_single (fun _ ↦ false)]
          · simp only [hlm, and_self, ↓reduceIte, mul_one,
              ih (verts := fun i ↦ verts i.castSucc) (hverts := fun i ↦ hverts i.castSucc)
                (h1 := fun i ↦ h1 i.castSucc) (leftBC := fun i ↦ leftBC i.castSucc) s]
            have hiff : leftBC = (fun _ ↦ true) ↔
                (fun i : Fin m ↦ leftBC i.castSucc) = (fun _ ↦ true) :=
              ⟨fun h ↦ funext fun i ↦ congr_fun h i.castSucc,
               fun h ↦ funext (Fin.lastCases hlm (fun i ↦ congr_fun h i))⟩
            simp [hiff]
          · intro mid _ hne; simp [hlm, hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · have hne : ¬ (leftBC = (fun _ ↦ true) ∧ s = (fun _ ↦ false)) :=
            fun ⟨h, _⟩ ↦ hlm (congr_fun h (Fin.last m))
          simp [hlm, hne]

/-- Multi-row freezing from the left when `leftBC = fun _ ↦ b` and the corresponding top/bottom
boundary is empty. -/
theorem rectPartition_empty_left (b : Bool) (M N : ℕ)
    (verts : Fin M → Fin N → Matrix (Bool × Bool) (Bool × Bool) K)
    (hverts : ∀ i j, IsParticleConserving (verts i j))
    (h1 : ∀ i j, vertexEntry (verts i j) b false b false = 1)
    (rightBC : Fin M → Bool) (s : Fin N → Bool) :
    rectPartition M N verts (fun _ ↦ b) rightBC
        (if b then s else fun _ ↦ false) (if b then fun _ ↦ false else s) =
      if rightBC = (fun _ ↦ b) ∧ s = (fun _ ↦ false) then 1 else 0 := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    induction M generalizing s with
    | zero => have hr : rightBC = (fun _ ↦ false) := funext fun i ↦ i.elim0; simp [hr, eq_comm]
    | succ m ih =>
        simp only [rectPartition_snoc]
        have hz := fun mid ↦ rowTransfer_zero_left false N (verts (Fin.last m))
          (hverts (Fin.last m)) (rightBC (Fin.last m)) mid
        simp only [Bool.false_eq_true, ↓reduceIte, h1 (Fin.last m), Finset.prod_const_one] at hz
        simp_rw [hz]
        by_cases hrm : rightBC (Fin.last m) = false
        · rw [Finset.sum_eq_single (fun _ ↦ false)]
          · simp only [hrm, and_self, ↓reduceIte, mul_one,
              ih (verts := fun i ↦ verts i.castSucc) (hverts := fun i ↦ hverts i.castSucc)
                (h1 := fun i ↦ h1 i.castSucc) (rightBC := fun i ↦ rightBC i.castSucc) s]
            have hiff : rightBC = (fun _ ↦ false) ↔
                (fun i : Fin m ↦ rightBC i.castSucc) = (fun _ ↦ false) :=
              ⟨fun h ↦ funext fun i ↦ congr_fun h i.castSucc,
               fun h ↦ funext (Fin.lastCases hrm (fun i ↦ congr_fun h i))⟩
            simp [hiff]
          · intro mid _ hne; simp [hrm, hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · have hne : ¬ (rightBC = (fun _ ↦ false) ∧ s = (fun _ ↦ false)) :=
            fun ⟨h, _⟩ ↦ hrm (congr_fun h (Fin.last m))
          simp [hrm, hne]
  · simp only [↓reduceIte]
    induction M generalizing s with
    | zero => have hr : rightBC = (fun _ ↦ true) := funext fun i ↦ i.elim0; simp [hr]
    | succ m ih =>
        simp only [rectPartition_succ]
        have hz := fun mid ↦ rowTransfer_zero_left true N (verts 0) (hverts 0) (rightBC 0) mid
        simp only [↓reduceIte, h1 0, Finset.prod_const_one] at hz
        simp_rw [hz]
        by_cases hr0 : rightBC 0 = true
        · rw [Finset.sum_eq_single (fun _ ↦ false)]
          · simp only [hr0, and_self, ↓reduceIte, one_mul,
              ih (verts := fun i ↦ verts i.succ) (hverts := fun i ↦ hverts i.succ)
                (h1 := fun i ↦ h1 i.succ) (rightBC := fun i ↦ rightBC i.succ) s]
            have hiff : rightBC = (fun _ ↦ true) ↔
                (fun i : Fin m ↦ rightBC i.succ) = (fun _ ↦ true) :=
              ⟨fun h ↦ funext fun i ↦ congr_fun h i.succ,
               fun h ↦ funext (Fin.cases hr0 (fun i ↦ congr_fun h i))⟩
            simp [hiff]
          · intro mid _ hne; simp [hr0, hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · have hne : ¬ (rightBC = (fun _ ↦ true) ∧ s = (fun _ ↦ false)) :=
            fun ⟨h, _⟩ ↦ hr0 (congr_fun h 0)
          simp [hr0, hne]

private lemma posIndicator_castAdd {N₁ N₂ k : ℕ} (x : Fin k → ℕ) (j : Fin N₁) :
    posIndicator (N₁ + N₂) x (Fin.castAdd N₂ j) = posIndicator N₁ x j := by
  simp [posIndicator_apply]

private lemma posIndicator_natAdd_false {N₁ N₂ k : ℕ} (x : Fin k → ℕ)
    (hx : ∀ i, x i ≤ N₁) (j : Fin N₂) :
    posIndicator (N₁ + N₂) x (Fin.natAdd N₁ j) = false := by
  simp only [posIndicator_apply, Fin.val_natAdd, decide_eq_false_iff_not, not_exists]
  intro i h; have := hx i; omega

private lemma posIndicator_shift_castAdd {N₁ N₂ k : ℕ} (x : Fin k → ℕ)
    (hx : ∀ i, 1 ≤ x i) (j : Fin N₁) :
    posIndicator (N₁ + N₂) (fun i ↦ N₁ + x i) (Fin.castAdd N₂ j) = false := by
  simp only [posIndicator_apply, Fin.val_castAdd, decide_eq_false_iff_not, not_exists]
  intro i h; have := hx i; have := j.isLt; omega

private lemma posIndicator_shift_natAdd {N₁ N₂ k : ℕ} (x : Fin k → ℕ) (j : Fin N₂) :
    posIndicator (N₁ + N₂) (fun i ↦ N₁ + x i) (Fin.natAdd N₁ j) = posIndicator N₂ x j := by
  simp only [posIndicator_apply, Fin.val_natAdd, decide_eq_decide]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by omega⟩, fun ⟨i, hi⟩ ↦ ⟨i, by omega⟩⟩

/-- Right-tail freezing of `G_{x/y}` (`eq:G-right-extend`): appending `N₂` columns on the right
preserves `partitionG` when `1 ≤ x i ≤ N` and `1 ≤ y i ≤ N`. -/
theorem partitionG_right_extend (r α : K) {M N N₂ k : ℕ}
    (uRt : Fin N → K) (uRight : Fin N₂ → K) (vRt : Fin M → K)
    (x y : Fin k → ℕ) (hx : ∀ i, 1 ≤ x i ∧ x i ≤ N) (hy : ∀ i, 1 ≤ y i ∧ y i ≤ N) :
    partitionG r α (Fin.append uRt uRight) vRt x y = partitionG r α uRt vRt x y := by
  simp only [partitionG_def]; rw [rectPartition_col_add M N N₂]
  have hbt : (fun j : Fin N₂ ↦ posIndicator (N + N₂) y (Fin.natAdd N j)) = (fun _ ↦ false) :=
    funext (posIndicator_natAdd_false y (fun i ↦ (hy i).2))
  have htt : (fun j : Fin N₂ ↦ posIndicator (N + N₂) x (Fin.natAdd N j)) = (fun _ ↦ false) :=
    funext (posIndicator_natAdd_false x (fun i ↦ (hx i).2))
  have hr := fun mid ↦ rectPartition_empty_right false M N₂
    (fun i j ↦ lMatrix r α ((Fin.append uRt uRight) (Fin.natAdd N j) / vRt i))
    (fun _ _ ↦ isParticleConserving_lMatrix r α _) (fun _ _ ↦ vertexEntry_lMatrix_empty r α _)
    mid (fun _ ↦ false)
  simp only [Bool.false_eq_true, ↓reduceIte] at hr
  simp_rw [hbt, htt, hr]
  rw [Finset.sum_eq_single (fun _ ↦ false)]
  · simp only [and_self, ↓reduceIte, mul_one]
    exact rectPartition_colCast rfl _ _ _ _ _ _ _ _
      (fun i j ↦ by simp) (posIndicator_castAdd y) (posIndicator_castAdd x)
  · intro mid _ hne; simp [hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Left-tail freezing of `G_{x/y}` (`eq:G-right-extend`): prepending `N₁` columns on the left with
positions shifted by `N₁` preserves `partitionG` when `1 ≤ x i` and `1 ≤ y i`. -/
theorem partitionG_left_extend (r α : K) {M N₁ N k : ℕ}
    (uLeft : Fin N₁ → K) (uRt : Fin N → K) (vRt : Fin M → K)
    (x y : Fin k → ℕ) (hx : ∀ i, 1 ≤ x i) (hy : ∀ i, 1 ≤ y i) :
    partitionG r α (Fin.append uLeft uRt) vRt (fun i ↦ N₁ + x i) (fun i ↦ N₁ + y i) =
      partitionG r α uRt vRt x y := by
  simp only [partitionG_def]; rw [rectPartition_col_add M N₁ N]
  have hbl : (fun j : Fin N₁ ↦ posIndicator (N₁ + N) (fun i ↦ N₁ + y i) (Fin.castAdd N j)) =
      (fun _ ↦ false) := funext (posIndicator_shift_castAdd y hy)
  have htl : (fun j : Fin N₁ ↦ posIndicator (N₁ + N) (fun i ↦ N₁ + x i) (Fin.castAdd N j)) =
      (fun _ ↦ false) := funext (posIndicator_shift_castAdd x hx)
  have hl := fun mid ↦ rectPartition_empty_left false M N₁
    (fun i j ↦ lMatrix r α ((Fin.append uLeft uRt) (Fin.castAdd N j) / vRt i))
    (fun _ _ ↦ isParticleConserving_lMatrix r α _) (fun _ _ ↦ vertexEntry_lMatrix_empty r α _)
    mid (fun _ ↦ false)
  simp only [Bool.false_eq_true, ↓reduceIte] at hl
  simp_rw [hbl, htl, hl]
  rw [Finset.sum_eq_single (fun _ ↦ false)]
  · simp only [and_self, ↓reduceIte, one_mul]
    exact rectPartition_colCast rfl _ _ _ _ _ _ _ _
      (fun i j ↦ by simp) (posIndicator_shift_natAdd y) (posIndicator_shift_natAdd x)
  · intro mid _ hne; simp [hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Tail freezing of `F_x`: for `N ≥ Finset.univ.sup x`, `partitionFFinite` on `N` columns
equals `partitionF`. -/
theorem partitionF_eq_partitionFFinite_of_le (r α : K) {N k : ℕ}
    (uRt : ℕ → K) (zRt : Fin k → K) (x : Fin k → ℕ) (hN : Finset.univ.sup x ≤ N) :
    partitionFFinite r α (fun j : Fin N ↦ uRt (j.1 + 1)) zRt x =
      partitionF r α uRt zRt x := by
  let N₀ := Finset.univ.sup x; have hadd : N₀ + (N - N₀) = N := Nat.add_sub_of_le hN
  rw [partitionF_def, partitionFFinite_def, partitionFFinite_def]
  change rectPartition k N _ _ _ _ _ = rectPartition k N₀ _ _ _ _ _
  rw [rectPartition_colCast hadd.symm
    (fun i j ↦ lPrimeMatrix r α (uRt (j.1 + 1) / zRt i))
    (fun i j ↦ lPrimeMatrix r α (uRt (j.1 + 1) / zRt i))
    (fun _ ↦ false) (fun _ ↦ true) (posIndicator N x) (fun _ ↦ false)
    (posIndicator (N₀ + (N - N₀)) x) (fun _ ↦ false)
    (fun _ _ ↦ by simp) (fun _ ↦ by simp [posIndicator_apply]) (fun _ ↦ rfl),
    rectPartition_col_add k N₀ (N - N₀)]
  have hbt : (fun j : Fin (N - N₀) ↦ posIndicator (N₀ + (N - N₀)) x (Fin.natAdd N₀ j)) =
      (fun _ ↦ false) :=
    funext (posIndicator_natAdd_false x fun i ↦ Finset.le_sup (Finset.mem_univ i))
  have hr := fun mid ↦ rectPartition_empty_right true k (N - N₀)
    (fun i j ↦ lPrimeMatrix r α (uRt ((Fin.natAdd N₀ j).1 + 1) / zRt i))
    (fun _ _ ↦ isParticleConserving_lPrimeMatrix r α _)
    (fun _ _ ↦ vertexEntry_lPrimeMatrix_occupied r α _) mid (fun _ ↦ false)
  simp only [↓reduceIte] at hr
  simp_rw [hbt, hr]
  rw [Finset.sum_eq_single (fun _ ↦ true)]
  · simp only [and_self, ↓reduceIte, mul_one]
    exact rectPartition_colCast rfl _ _ _ _ _ _ _ _
      (fun _ _ ↦ rfl) (posIndicator_castAdd x) (fun _ ↦ rfl)
  · intro mid _ hne; simp [hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Left-tail freezing of `FT_y`: prepending `N₁` columns on the left with positions shifted by
`N₁` preserves `partitionFTFinite` when `1 ≤ y i`. -/
theorem partitionFTFinite_left_extend (r α : K) {N₁ N k : ℕ}
    (uLeft : Fin N₁ → K) (uRt : Fin N → K) (zRt : Fin k → K)
    (y : Fin k → ℕ) (hy : ∀ i, 1 ≤ y i) :
    partitionFTFinite r α (Fin.append uLeft uRt) zRt (fun i ↦ N₁ + y i) =
      partitionFTFinite r α uRt zRt y := by
  simp only [partitionFTFinite_def]; rw [rectPartition_col_add k N₁ N]
  have htl : (fun j : Fin N₁ ↦ posIndicator (N₁ + N) (fun i ↦ N₁ + y i) (Fin.castAdd N j)) =
      (fun _ ↦ false) := funext (posIndicator_shift_castAdd y hy)
  have hl := fun mid ↦ rectPartition_empty_left true k N₁
    (fun i j ↦ lPrimeMatrix r α ((Fin.append uLeft uRt) (Fin.castAdd N j) / zRt i))
    (fun _ _ ↦ isParticleConserving_lPrimeMatrix r α _)
    (fun _ _ ↦ vertexEntry_lPrimeMatrix_occupied r α _) mid (fun _ ↦ false)
  simp only [↓reduceIte] at hl
  simp_rw [htl, hl]
  rw [Finset.sum_eq_single (fun _ ↦ true)]
  · simp only [and_self, ↓reduceIte, one_mul]
    exact rectPartition_colCast rfl _ _ _ _ _ _ _ _
      (fun i j ↦ by simp) (fun _ ↦ rfl) (posIndicator_shift_natAdd y)
  · intro mid _ hne; simp [hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

end ConservationAndFreezing

end Papers.arxiv_2606_22004

end
