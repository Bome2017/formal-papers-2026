module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, "Optimal Non-Binary
   Single-Track Gray Code", arXiv:2607.13588 (v1), https://arxiv.org/abs/2607.13588v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13588.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ternary Seed Arrangement of Period 27 via Three-Way Interleaving

This module formalizes the combinatorial three-way interleaving seed arrangement of the `729`
canonical ternary self-dual sequences of period `27` over `ZMod 3` for Tuvi Etzion, *"Optimal
Non-Binary Single-Track Gray Code"* (`arXiv:2607.13588v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_13588.interleave3`, `Papers.arxiv_2607_13588.deinterleaveTrack`:
  ternary three-way sequence interleaving and track extraction, together with canonical self-dual
  extension preservation, Hamming-distance additivity, and cyclic-shift track rotation formulas.
* `Papers.arxiv_2607_13588.baseSeqA`, `Papers.arxiv_2607_13588.baseSeqB`,
  `Papers.arxiv_2607_13588.baseSeqC`:
  the three canonical period-`9` ternary self-dual base sequences, their minimal period `9`,
  pairwise necklace inequivalence, and self- and cross-shift Hamming-distance-`3` adjacencies.
* `Papers.arxiv_2607_13588.diagTorusPath`, `Papers.arxiv_2607_13588.jMajorTorusPath`:
  Hamiltonian `81`-element torus paths on `ZMod 9 × ZMod 9` used to traverse the heterogeneous
  interleaving subtypes and splice the `27` homogeneous shift-equivalence classes.
* `Papers.arxiv_2607_13588.exists_recursiveSeedArrangement_three_three`,
  `Papers.arxiv_2607_13588.exists_ternary_period27_seed_P1_P2`,
  `Papers.arxiv_2607_13588.exists_stgc_three_nine`:
  the `729`-element ternary recursive seed arrangement for `(p, t) = (3, 3)` and the resulting
  full-period length-`9` ternary single-track Gray code of period `3 ^ 9 = 19683`.
-/

public section

namespace Papers.arxiv_2607_13588

open InformationTheory.Coding

/-! ### Ternary Three-Way Interleaving -/

section Interleaving

/-- Three-way interleaving of three ternary sequences `S₀, S₁, S₂ : Fin L → ZMod 3` into a
sequence of length `3 * L`. -/
def interleave3 {L : ℕ} (S₀ S₁ S₂ : Fin L → ZMod 3) : Fin (3 * L) → ZMod 3 :=
  fun j ↦
    have hj : j.1 / 3 < L := (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr
      (by linarith [j.2])
    match j.1 % 3 with
    | 0 => S₀ ⟨j.1 / 3, hj⟩
    | 1 => S₁ ⟨j.1 / 3, hj⟩
    | _ => S₂ ⟨j.1 / 3, hj⟩

/-- Defining equation for `interleave3`. -/
theorem interleave3_def {L : ℕ} (S₀ S₁ S₂ : Fin L → ZMod 3) :
    interleave3 S₀ S₁ S₂ = fun j : Fin (3 * L) ↦
      have hj : j.1 / 3 < L := (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr
        (by linarith [j.2])
      match j.1 % 3 with
      | 0 => S₀ ⟨j.1 / 3, hj⟩
      | 1 => S₁ ⟨j.1 / 3, hj⟩
      | _ => S₂ ⟨j.1 / 3, hj⟩ := by rfl

/-- Coordinate evaluation of `interleave3`. -/
@[simp, grind =]
theorem interleave3_apply {L : ℕ} (S₀ S₁ S₂ : Fin L → ZMod 3) (j : Fin (3 * L)) :
    interleave3 S₀ S₁ S₂ j =
      have hj : j.1 / 3 < L := (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr
        (by linarith [j.2])
      match j.1 % 3 with
      | 0 => S₀ ⟨j.1 / 3, hj⟩
      | 1 => S₁ ⟨j.1 / 3, hj⟩
      | _ => S₂ ⟨j.1 / 3, hj⟩ := by rfl

/-- Track extractor recovering track `t : Fin 3` (`j ↦ S (3 * j + t)`) from a length-`(3 * L)`
ternary sequence. -/
def deinterleaveTrack {L : ℕ} (t : Fin 3) (S : Fin (3 * L) → ZMod 3) : Fin L → ZMod 3 :=
  fun j ↦ S ⟨3 * j.1 + t.1, by omega⟩

/-- Defining equation for `deinterleaveTrack`. -/
theorem deinterleaveTrack_def {L : ℕ} (t : Fin 3) (S : Fin (3 * L) → ZMod 3) :
    deinterleaveTrack t S = fun j ↦ S ⟨3 * j.1 + t.1, by omega⟩ := by rfl

/-- Coordinate evaluation of `deinterleaveTrack`. -/
@[simp, grind =]
theorem deinterleaveTrack_apply {L : ℕ} (t : Fin 3) (S : Fin (3 * L) → ZMod 3) (j : Fin L) :
    deinterleaveTrack t S j = S ⟨3 * j.1 + t.1, by omega⟩ := by rfl

/-- Extracting track `t` from `interleave3 S₀ S₁ S₂` recovers `S₀`, `S₁`, or `S₂`. -/
@[simp]
theorem deinterleaveTrack_interleave3 {L : ℕ} (t : Fin 3) (S₀ S₁ S₂ : Fin L → ZMod 3) :
    deinterleaveTrack t (interleave3 S₀ S₁ S₂) =
      match t.1 with
      | 0 => S₀
      | 1 => S₁
      | _ => S₂ := by
  ext j
  rw [deinterleaveTrack_apply, interleave3_apply]
  have hdiv : (3 * j.1 + t.1) / 3 = j.1 := by
    rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt t.2, Nat.add_zero]
  have hmod : (3 * j.1 + t.1) % 3 = t.1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
  have hfin : (⟨(3 * j.1 + t.1) / 3, (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr
      (by omega)⟩ : Fin L) = j := Fin.ext hdiv
  fin_cases t <;> simp_all

/-- Interleaving the three extracted tracks of `S : Fin (3 * L) → ZMod 3` recovers `S`. -/
@[simp]
theorem interleave3_deinterleaveTrack {L : ℕ} (S : Fin (3 * L) → ZMod 3) :
    interleave3 (deinterleaveTrack 0 S) (deinterleaveTrack 1 S) (deinterleaveTrack 2 S) = S := by
  ext j; rw [interleave3_apply]
  have hdecomp : 3 * (j.1 / 3) + j.1 % 3 = j.1 := Nat.div_add_mod j.1 3
  rcases (by omega : j.1 % 3 = 0 ∨ j.1 % 3 = 1 ∨ j.1 % 3 = 2) with h | h | h <;>
    (simp only [h, deinterleaveTrack_apply]; exact congrArg S (Fin.ext (by dsimp only; omega)))

/-- Three-way interleaving of canonical self-dual extensions `sdsExtend 3 Xᵢ` coincides with
`sdsExtend 3 (interleave3 X₀ X₁ X₂)`. -/
theorem interleave3_sdsExtend_three {m : ℕ} (X₀ X₁ X₂ : Fin m → ZMod 3) :
    interleave3 (sdsExtend 3 X₀) (sdsExtend 3 X₁) (sdsExtend 3 X₂) =
      sdsExtend 3 (interleave3 X₀ X₁ X₂) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext j; exact Fin.elim0 j
  · have h3m : 0 < 3 * m := by omega
    ext j
    rw [interleave3_apply, sdsExtend_apply_of_pos h3m, interleave3_apply]
    have hmod3 : (j.1 % (3 * m)) % 3 = j.1 % 3 :=
      Nat.mod_mod_of_dvd j.1 (dvd_mul_right 3 m)
    have hdiv_mod : (j.1 % (3 * m)) / 3 = (j.1 / 3) % m := by
      have hj_eq : j.1 = j.1 % (3 * m) + 3 * (m * (j.1 / (3 * m))) := by
        have h := Nat.div_add_mod j.1 (3 * m); linarith
      have hr_lt : (j.1 % (3 * m)) / 3 < m :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr
          (by linarith [Nat.mod_lt j.1 h3m])
      conv_rhs => rw [hj_eq]
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hr_lt]
    have hdiv_div : j.1 / (3 * m) = (j.1 / 3) / m :=
      (Nat.div_div_eq_div_mul j.1 3 m).symm
    have hfin : (⟨(j.1 % (3 * m)) / 3,
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr (by linarith [Nat.mod_lt j.1 h3m])⟩ :
          Fin m) = ⟨(j.1 / 3) % m, Nat.mod_lt _ hm⟩ := Fin.ext hdiv_mod
    rcases (by omega : j.1 % 3 = 0 ∨ j.1 % 3 = 1 ∨ j.1 % 3 = 2) with h | h | h <;>
      simp [hmod3, h, hm, hfin, hdiv_div]

private lemma sdsExtend_three_of_shift_eq_add_one {L : ℕ} (hL : 0 < L)
    {S : Fin (3 * L) → ZMod 3}
    (hstep : leftCyclicShift (3 * L) L S = fun j ↦ S j + 1) :
    S = sdsExtend 3 (fun c : Fin L ↦ S ⟨c.1, by omega⟩) := by
  have h3L : 0 < 3 * L := by omega
  ext j
  rw [sdsExtend_apply_of_pos hL]
  dsimp only
  have hq : j.1 / L < 3 := (Nat.div_lt_iff_lt_mul hL).mpr (by linarith [j.2])
  have hj_eq : L * (j.1 / L) + j.1 % L = j.1 := Nat.div_add_mod j.1 L
  have hstep1 : ∀ i : Fin (3 * L), S ⟨(i.1 + L) % (3 * L), Nat.mod_lt _ h3L⟩ = S i + 1 := by
    intro i; simpa [leftCyclicShift_apply] using congrFun hstep i
  set r := j.1 % L
  have hr : r < L := Nat.mod_lt j.1 hL
  rcases (by have := Nat.zero_le (j.1 / L); omega :
      j.1 / L = 0 ∨ j.1 / L = 1 ∨ j.1 / L = 2) with h | h | h
  · rw [h] at hj_eq ⊢
    have hj0 : j = ⟨r, by omega⟩ := Fin.ext (by dsimp only; omega)
    conv_lhs => rw [hj0]
    simp only [Nat.cast_zero, add_zero]; rfl
  · rw [h] at hj_eq ⊢
    have hj1 : j = ⟨(r + L) % (3 * L), Nat.mod_lt _ h3L⟩ :=
      Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    conv_lhs => rw [hj1]
    rw [hstep1 ⟨r, by omega⟩]; simp only [Nat.cast_one]; rfl
  · rw [h] at hj_eq ⊢
    have hj2 : j = ⟨(r + L + L) % (3 * L), Nat.mod_lt _ h3L⟩ :=
      Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have hstep2 : S ⟨(r + L + L) % (3 * L), Nat.mod_lt _ h3L⟩ = S ⟨r + L, by omega⟩ + 1 :=
      hstep1 ⟨r + L, by omega⟩
    have hstep0 := hstep1 ⟨r, by omega⟩
    have hmid : (⟨(r + L) % (3 * L), Nat.mod_lt _ h3L⟩ : Fin (3 * L)) = ⟨r + L, by omega⟩ :=
      Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)])
    rw [hmid] at hstep0
    conv_lhs => rw [hj2]
    rw [hstep2, hstep0]; push_cast; ring

private lemma shift_eq_add_one_leftCyclicShift {L : ℕ} (hL : 0 < L) (s : ℕ)
    (X : Fin L → ZMod 3) :
    leftCyclicShift (3 * L) L (leftCyclicShift (3 * L) s (sdsExtend 3 X)) =
      fun j ↦ leftCyclicShift (3 * L) s (sdsExtend 3 X) j + 1 := by
  rw [← leftCyclicShift_add, Nat.add_comm, leftCyclicShift_add,
    leftCyclicShift_sdsExtend (by decide) hL X]
  ext j; simp [leftCyclicShift_apply]

/-- If three length-`9` tracks are cyclic shifts of canonical period-`9` self-dual extensions,
their `interleave3` equals `sdsExtend 3` of its `9`-coordinate prefix. -/
theorem sdsExtend_three_prefix_interleave3 (s₀ s₁ s₂ : ℕ) (X₀ X₁ X₂ : Fin 3 → ZMod 3) :
    let U := interleave3
      (leftCyclicShift 9 s₀ (sdsExtend 3 X₀))
      (leftCyclicShift 9 s₁ (sdsExtend 3 X₁))
      (leftCyclicShift 9 s₂ (sdsExtend 3 X₂))
    sdsExtend 3 (fun c : Fin 9 ↦ U ⟨c.1, by omega⟩) = U := by
  intro U
  have h0 := sdsExtend_three_of_shift_eq_add_one (by decide : 0 < 3)
    (shift_eq_add_one_leftCyclicShift (by decide : 0 < 3) s₀ X₀)
  have h1 := sdsExtend_three_of_shift_eq_add_one (by decide : 0 < 3)
    (shift_eq_add_one_leftCyclicShift (by decide : 0 < 3) s₁ X₁)
  have h2 := sdsExtend_three_of_shift_eq_add_one (by decide : 0 < 3)
    (shift_eq_add_one_leftCyclicShift (by decide : 0 < 3) s₂ X₂)
  have hU : U = sdsExtend 3 (interleave3
      (fun c : Fin 3 ↦ leftCyclicShift 9 s₀ (sdsExtend 3 X₀) ⟨c.1, by omega⟩)
      (fun c : Fin 3 ↦ leftCyclicShift 9 s₁ (sdsExtend 3 X₁) ⟨c.1, by omega⟩)
      (fun c : Fin 3 ↦ leftCyclicShift 9 s₂ (sdsExtend 3 X₂) ⟨c.1, by omega⟩)) := by
    dsimp only [U]
    conv_lhs => rw [h0, h1, h2]
    exact interleave3_sdsExtend_three _ _ _
  have hpref : (fun c : Fin 9 ↦ U ⟨c.1, by omega⟩) = interleave3
      (fun c : Fin 3 ↦ leftCyclicShift 9 s₀ (sdsExtend 3 X₀) ⟨c.1, by omega⟩)
      (fun c : Fin 3 ↦ leftCyclicShift 9 s₁ (sdsExtend 3 X₁) ⟨c.1, by omega⟩)
      (fun c : Fin 3 ↦ leftCyclicShift 9 s₂ (sdsExtend 3 X₂) ⟨c.1, by omega⟩) := by
    ext c
    conv_lhs => rw [hU]
    rw [sdsExtend_apply_of_pos (by decide : 0 < 3 * 3)]
    have hdiv : c.1 / (3 * 3) = 0 := Nat.div_eq_of_lt c.2
    have hfin : (⟨c.1 % (3 * 3), Nat.mod_lt _ (by decide)⟩ : Fin (3 * 3)) = c :=
      Fin.ext (Nat.mod_eq_of_lt c.2)
    rw [hfin, hdiv]; simp
  rw [hpref, ← hU]

/-- Hamming distance of `interleave3` decomposes as the sum of the three track Hamming distances.
-/
theorem hammingDist_interleave3 {L : ℕ} (S₀ S₁ S₂ T₀ T₁ T₂ : Fin L → ZMod 3) :
    hammingDist (interleave3 S₀ S₁ S₂) (interleave3 T₀ T₁ T₂) =
      hammingDist S₀ T₀ + hammingDist S₁ T₁ + hammingDist S₂ T₂ := by
  let e : Fin L × Fin 3 ≃ Fin (3 * L) :=
    { toFun := fun p ↦ ⟨3 * p.1.1 + p.2.1, by omega⟩
      invFun := fun j ↦
        (⟨j.1 / 3, (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr (by omega)⟩,
         ⟨j.1 % 3, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun p ↦ by
        ext
        · dsimp only
          rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt p.2.2, Nat.add_zero]
        · dsimp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
      right_inv := fun j ↦ Fin.ext (Nat.div_add_mod j.1 3) }
  let P : Fin (3 * L) → Prop := fun j ↦ interleave3 S₀ S₁ S₂ j ≠ interleave3 T₀ T₁ T₂ j
  change (Finset.univ.filter P).card = _
  have hbij : (Finset.univ.filter P).card =
      (Finset.univ.filter (fun p : Fin L × Fin 3 ↦ P (e p))).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ e p) ?_ ?_ ?_
    · intro p hp; simpa using hp
    · intro p₁ _ p₂ _ heq; exact e.injective heq
    · intro j hj; exact ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩
  rw [hbij]
  have hsplit : (Finset.univ.filter (fun p : Fin L × Fin 3 ↦ P (e p))).card =
      ∑ t : Fin 3, (Finset.univ.filter (fun i : Fin L ↦ P (e (i, t)))).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp ⊢
      exact hp
    · rintro ⟨i₁, t₁⟩ _ ⟨i₂, t₂⟩ _ heq
      simp only [Sigma.mk.inj_iff] at heq
      rcases heq with ⟨rfl, heq2⟩
      rw [heq_eq_eq] at heq2; subst heq2; rfl
    · rintro ⟨t, i⟩ hti
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hti
      exact ⟨(i, t), by simpa using hti, rfl⟩
  rw [hsplit, Fin.sum_univ_three]
  have htrack : ∀ t : Fin 3, ∀ i : Fin L,
      P (e (i, t)) ↔
        deinterleaveTrack t (interleave3 S₀ S₁ S₂) i ≠
          deinterleaveTrack t (interleave3 T₀ T₁ T₂) i := fun _ _ ↦ Iff.rfl
  simp only [htrack, deinterleaveTrack_interleave3]
  rfl

private def shiftEquivNine (s : Fin 9) : Fin 9 ≃ Fin 9 where
  toFun i := ⟨(i.1 + s.1) % 9, Nat.mod_lt _ (by decide)⟩
  invFun i := ⟨(i.1 + (9 - s.1)) % 9, Nat.mod_lt _ (by decide)⟩
  left_inv := by revert s; decide
  right_inv := by revert s; decide

private lemma hammingDist_leftCyclicShift_nine (s : Fin 9) (u v : Fin 9 → ZMod 3) :
    hammingDist (leftCyclicShift 9 s.1 u) (leftCyclicShift 9 s.1 v) = hammingDist u v := by
  rw [leftCyclicShift_def, leftCyclicShift_def]
  let e := shiftEquivNine s
  change (Finset.univ.filter (fun i : Fin 9 ↦ u (e i) ≠ v (e i))).card =
    (Finset.univ.filter (fun i : Fin 9 ↦ u i ≠ v i)).card
  exact Finset.card_bij (fun i _ ↦ e i) (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, by simpa [e.apply_symm_apply] using hj, e.apply_symm_apply j⟩)

private lemma add_sub_val_mod_nine :
    ∀ a b : ZMod 9, (a.val + (b - a).val) % 9 = b.val := by decide

private lemma hammingDist_shift_nine (s₁ s₂ : ZMod 9) (S T : Fin 9 → ZMod 3) :
    hammingDist (leftCyclicShift 9 s₁.val S) (leftCyclicShift 9 s₂.val T) =
      hammingDist S (leftCyclicShift 9 (s₂ - s₁).val T) := by
  rw [← add_sub_val_mod_nine s₁ s₂, leftCyclicShift_mod, leftCyclicShift_add,
    hammingDist_leftCyclicShift_nine ⟨s₁.val, s₁.val_lt⟩]

private lemma hammingDist_shift_nine_symm (s₁ s₂ : ZMod 9) (S T : Fin 9 → ZMod 3) :
    hammingDist (leftCyclicShift 9 s₁.val S) (leftCyclicShift 9 s₂.val T) =
      hammingDist T (leftCyclicShift 9 (s₁ - s₂).val S) := by
  rw [hammingDist_comm, hammingDist_shift_nine]

/-- Track extraction after shifting `interleave3 S₀ S₁ S₂` left by `k` coordinates (`q = k / 3`,
`r = k % 3`) cyclically permutes the three tracks and advances wrapped tracks by `q + 1`. -/
theorem deinterleaveTrack_leftCyclicShift_interleave3 {L : ℕ} (k : ℕ)
    (S₀ S₁ S₂ : Fin L → ZMod 3) :
    let U := leftCyclicShift (3 * L) k (interleave3 S₀ S₁ S₂)
    let q := k / 3
    (deinterleaveTrack 0 U, deinterleaveTrack 1 U, deinterleaveTrack 2 U) =
      match k % 3 with
      | 0 => (leftCyclicShift L q S₀, leftCyclicShift L q S₁, leftCyclicShift L q S₂)
      | 1 => (leftCyclicShift L q S₁, leftCyclicShift L q S₂, leftCyclicShift L (q + 1) S₀)
      | _ => (leftCyclicShift L q S₂, leftCyclicShift L (q + 1) S₀,
              leftCyclicShift L (q + 1) S₁) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;> simp only [h] <;>
      exact Prod.ext (Subsingleton.elim _ _)
        (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  · dsimp only
    have htrack : ∀ (t : Fin 3) (j : Fin L),
        deinterleaveTrack t (leftCyclicShift (3 * L) k (interleave3 S₀ S₁ S₂)) j =
          let s := t.1 + k % 3
          let idx : Fin L := ⟨(j.1 + (k / 3 + s / 3)) % L, Nat.mod_lt _ hL⟩
          match s % 3 with | 0 => S₀ idx | 1 => S₁ idx | _ => S₂ idx := by
      intro t j
      rw [deinterleaveTrack_apply, leftCyclicShift_apply, interleave3_apply]
      set m := 3 * j.1 + t.1 + k
      have hm_eq : m = 3 * (j.1 + (k / 3 + (t.1 + k % 3) / 3)) + (t.1 + k % 3) % 3 := by
        have := Nat.div_add_mod k 3; have := Nat.div_add_mod (t.1 + k % 3) 3; omega
      have hmod3 : (m % (3 * L)) % 3 = (t.1 + k % 3) % 3 := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 3 L), hm_eq, Nat.mul_add_mod, Nat.mod_mod]
      have hdiv3 : (m % (3 * L)) / 3 = (j.1 + (k / 3 + (t.1 + k % 3) / 3)) % L := by
        have hm_div : m = m % (3 * L) + 3 * (L * (m / (3 * L))) := by
          have h := Nat.div_add_mod m (3 * L); linarith
        have hr_lt : (m % (3 * L)) / 3 < L :=
          (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr
            (by linarith [Nat.mod_lt m (by omega : 0 < 3 * L)])
        have hlhs : m / 3 = (m % (3 * L)) / 3 + L * (m / (3 * L)) := by
          conv_lhs => rw [hm_div]
          rw [Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
        have hm3 : m / 3 = j.1 + (k / 3 + (t.1 + k % 3) / 3) := by
          rw [hm_eq, Nat.mul_add_div (by decide : 0 < 3),
            Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.add_zero]
        rw [← hm3, hlhs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
      have hfin : (⟨(m % (3 * L)) / 3,
          (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr
            (by linarith [Nat.mod_lt m (by omega : 0 < 3 * L)])⟩ : Fin L) =
          ⟨(j.1 + (k / 3 + (t.1 + k % 3) / 3)) % L, Nat.mod_lt _ hL⟩ := Fin.ext hdiv3
      rcases (by omega : (t.1 + k % 3) % 3 = 0 ∨ (t.1 + k % 3) % 3 = 1 ∨
          (t.1 + k % 3) % 3 = 2) with hs | hs | hs <;> simp [m, hmod3, hs, hfin]
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;>
      (simp only [h]; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        (ext j; dsimp only; rw [htrack]; simp [h, leftCyclicShift_apply]))

end Interleaving

/-! ### Period-9 Ternary Base Self-Dual Sequences `A`, `B`, `C` -/

section BaseSequences

/-- First canonical period-`9` ternary self-dual sequence `[0, 0, 0, 1, 1, 1, 2, 2, 2]`. -/
def baseSeqA : Fin (3 * 3) → ZMod 3 :=
  sdsExtend 3 (![0, 0, 0] : Fin 3 → ZMod 3)

/-- Defining equation for `baseSeqA`. -/
theorem baseSeqA_def : baseSeqA = sdsExtend 3 (![0, 0, 0] : Fin 3 → ZMod 3) := by rfl

/-- Second canonical period-`9` ternary self-dual sequence `[0, 1, 0, 1, 2, 1, 2, 0, 2]`. -/
def baseSeqB : Fin (3 * 3) → ZMod 3 :=
  sdsExtend 3 (![0, 1, 0] : Fin 3 → ZMod 3)

/-- Defining equation for `baseSeqB`. -/
theorem baseSeqB_def : baseSeqB = sdsExtend 3 (![0, 1, 0] : Fin 3 → ZMod 3) := by rfl

/-- Third canonical period-`9` ternary self-dual sequence `[1, 1, 0, 2, 2, 1, 0, 0, 2]`. -/
def baseSeqC : Fin (3 * 3) → ZMod 3 :=
  sdsExtend 3 (![1, 1, 0] : Fin 3 → ZMod 3)

/-- Defining equation for `baseSeqC`. -/
theorem baseSeqC_def : baseSeqC = sdsExtend 3 (![1, 1, 0] : Fin 3 → ZMod 3) := by rfl

private lemma baseSeqA_eq_vec : baseSeqA = ![0, 0, 0, 1, 1, 1, 2, 2, 2] := by
  ext j; rw [baseSeqA_def, sdsExtend_apply]; fin_cases j <;> decide

private lemma baseSeqB_eq_vec : baseSeqB = ![0, 1, 0, 1, 2, 1, 2, 0, 2] := by
  ext j; rw [baseSeqB_def, sdsExtend_apply]; fin_cases j <;> decide

private lemma baseSeqC_eq_vec : baseSeqC = ![1, 1, 0, 2, 2, 1, 0, 0, 2] := by
  ext j; rw [baseSeqC_def, sdsExtend_apply]; fin_cases j <;> decide

/-- `baseSeqA` has minimal cyclic period `9`. -/
theorem hasMinimalPeriod_baseSeqA : HasMinimalPeriod baseSeqA := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact period_sdsExtend_prime_pow 3 (n := 2) (by decide) (![0, 0, 0] : Fin 3 → ZMod 3)

/-- `baseSeqB` has minimal cyclic period `9`. -/
theorem hasMinimalPeriod_baseSeqB : HasMinimalPeriod baseSeqB := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact period_sdsExtend_prime_pow 3 (n := 2) (by decide) (![0, 1, 0] : Fin 3 → ZMod 3)

/-- `baseSeqC` has minimal cyclic period `9`. -/
theorem hasMinimalPeriod_baseSeqC : HasMinimalPeriod baseSeqC := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact period_sdsExtend_prime_pow 3 (n := 2) (by decide) (![1, 1, 0] : Fin 3 → ZMod 3)

private lemma necklace_mk_eq_mk_iff_shift {α : Type*} {n : ℕ} (hn : 0 < n)
    {u v : Fin n → α} :
    Necklace.mk u = Necklace.mk v ↔ ∃ k : ℕ, leftCyclicShift n k u = v := by
  rw [Necklace.mk_eq_mk_iff]
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨n - k % n, ?_⟩
    rw [leftCyclicShift_eq_wordRotate]
    rcases Nat.eq_zero_or_pos (k % n) with hk0 | hkpos
    · rw [hk0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, wordRotate_self,
        ← wordRotate_mod, hk0, wordRotate_zero]
    · rw [Nat.mod_eq_of_lt (Nat.sub_lt hn hkpos),
        Nat.sub_sub_self (Nat.mod_lt k hn).le, wordRotate_mod]
  · rintro ⟨k, rfl⟩
    exact ⟨n - k % n, (leftCyclicShift_eq_wordRotate n k u).symm⟩

private lemma not_exists_shift_nine {u v : Fin 9 → ZMod 3}
    (h : ∀ s : Fin 9, (fun i : Fin 9 ↦ u ⟨(i.1 + s.1) % 9, Nat.mod_lt _ (by decide)⟩) ≠ v) :
    Necklace.mk u ≠ Necklace.mk v := by
  rw [ne_eq, necklace_mk_eq_mk_iff_shift (by decide)]
  rintro ⟨k, hk⟩
  rw [← leftCyclicShift_mod 9 k, leftCyclicShift_def] at hk
  exact h ⟨k % 9, Nat.mod_lt _ (by decide)⟩ hk

/-- `baseSeqA` and `baseSeqB` belong to distinct cyclic necklaces. -/
theorem necklace_baseSeqA_ne_baseSeqB :
    Necklace.mk baseSeqA ≠ Necklace.mk baseSeqB := by
  apply not_exists_shift_nine
  rw [baseSeqA_eq_vec, baseSeqB_eq_vec]; decide

/-- `baseSeqA` and `baseSeqC` belong to distinct cyclic necklaces. -/
theorem necklace_baseSeqA_ne_baseSeqC :
    Necklace.mk baseSeqA ≠ Necklace.mk baseSeqC := by
  apply not_exists_shift_nine
  rw [baseSeqA_eq_vec, baseSeqC_eq_vec]; decide

/-- `baseSeqB` and `baseSeqC` belong to distinct cyclic necklaces. -/
theorem necklace_baseSeqB_ne_baseSeqC :
    Necklace.mk baseSeqB ≠ Necklace.mk baseSeqC := by
  apply not_exists_shift_nine
  rw [baseSeqB_eq_vec, baseSeqC_eq_vec]; decide

/-- Self-shift Hamming-distance-`3` adjacencies of `baseSeqA` (`s = 1` and `s = 8`). -/
theorem hammingDist_baseSeqA_shift :
    hammingDist baseSeqA (leftCyclicShift 9 1 baseSeqA) = 3 ∧
      hammingDist baseSeqA (leftCyclicShift 9 8 baseSeqA) = 3 := by
  rw [baseSeqA_eq_vec, leftCyclicShift_def, leftCyclicShift_def]; decide

/-- Self-shift Hamming-distance-`3` adjacencies of `baseSeqB` (`s = 2` and `s = 7`). -/
theorem hammingDist_baseSeqB_shift :
    hammingDist baseSeqB (leftCyclicShift 9 2 baseSeqB) = 3 ∧
      hammingDist baseSeqB (leftCyclicShift 9 7 baseSeqB) = 3 := by
  rw [baseSeqB_eq_vec, leftCyclicShift_def, leftCyclicShift_def]; decide

/-- Self-shift Hamming-distance-`3` adjacencies of `baseSeqC` (`s = 4` and `s = 5`). -/
theorem hammingDist_baseSeqC_shift :
    hammingDist baseSeqC (leftCyclicShift 9 4 baseSeqC) = 3 ∧
      hammingDist baseSeqC (leftCyclicShift 9 5 baseSeqC) = 3 := by
  rw [baseSeqC_eq_vec, leftCyclicShift_def, leftCyclicShift_def]; decide

/-- Cross-shift Hamming-distance-`3` adjacencies of `baseSeqA` and `baseSeqB` (`s = 0, 7`). -/
theorem hammingDist_baseSeqA_baseSeqB_shift :
    hammingDist baseSeqA (leftCyclicShift 9 0 baseSeqB) = 3 ∧
      hammingDist baseSeqA (leftCyclicShift 9 7 baseSeqB) = 3 := by
  rw [baseSeqA_eq_vec, baseSeqB_eq_vec, leftCyclicShift_def, leftCyclicShift_def]; decide

/-- Cross-shift Hamming-distance-`3` adjacencies of `baseSeqB` and `baseSeqC` (`s = 0, 4`). -/
theorem hammingDist_baseSeqB_baseSeqC_shift :
    hammingDist baseSeqB (leftCyclicShift 9 0 baseSeqC) = 3 ∧
      hammingDist baseSeqB (leftCyclicShift 9 4 baseSeqC) = 3 := by
  rw [baseSeqB_eq_vec, baseSeqC_eq_vec, leftCyclicShift_def, leftCyclicShift_def]; decide

/-- Cross-shift Hamming-distance-`3` adjacencies of `baseSeqC` and `baseSeqA` (`s = 3, 4`). -/
theorem hammingDist_baseSeqC_baseSeqA_shift :
    hammingDist baseSeqC (leftCyclicShift 9 3 baseSeqA) = 3 ∧
      hammingDist baseSeqC (leftCyclicShift 9 4 baseSeqA) = 3 := by
  rw [baseSeqC_eq_vec, baseSeqA_eq_vec, leftCyclicShift_def, leftCyclicShift_def]; decide

end BaseSequences

/-! ### Torus Hamiltonian Paths and Interleaving Subtype Descriptors -/

section TorusAndDescriptors

private def diagCoeff (t : Fin 81) : ZMod 9 × ZMod 9 :=
  (((t.1 / 9 : ℕ) : ZMod 9), ((t.1 % 9 : ℕ) : ZMod 9) - ((t.1 / 9 : ℕ) : ZMod 9))

private def diagTorusFn (i₀ j₀ di dj : ZMod 9) (t : Fin 81) : ZMod 9 × ZMod 9 :=
  (i₀ + (diagCoeff t).1 * di, j₀ + (diagCoeff t).2 * dj)

/-- Hamiltonian `81`-element diagonal torus path on `ZMod 9 × ZMod 9`, starting at `(i₀, j₀)`
and ending at `(i₀ - di, j₀)`. -/
def diagTorusPath (i₀ j₀ di dj : ZMod 9) : List (ZMod 9 × ZMod 9) :=
  List.ofFn (diagTorusFn i₀ j₀ di dj)

/-- Defining equation for `diagTorusPath`. -/
theorem diagTorusPath_def (i₀ j₀ di dj : ZMod 9) :
    diagTorusPath i₀ j₀ di dj =
      List.ofFn fun t : Fin 81 ↦
        (i₀ + ((t.1 / 9 : ℕ) : ZMod 9) * di,
         j₀ + (((t.1 % 9 : ℕ) : ZMod 9) - ((t.1 / 9 : ℕ) : ZMod 9)) * dj) := by rfl

private def diagCoeffInv (a b : ZMod 9) : Fin 81 :=
  ⟨9 * a.val + (b + a).val, by have := a.val_lt; have := (b + a).val_lt; omega⟩

private lemma diagCoeff_leftInverse :
    ∀ t : Fin 81, diagCoeffInv (diagCoeff t).1 (diagCoeff t).2 = t := by decide

private lemma diagTorusFn_injective (i₀ j₀ di dj : ZMod 9)
    (hdi : IsUnit di) (hdj : IsUnit dj) :
    Function.Injective (diagTorusFn i₀ j₀ di dj) := by
  intro t₁ t₂ heq
  dsimp only [diagTorusFn] at heq
  have h1 : (diagCoeff t₁).1 = (diagCoeff t₂).1 :=
    hdi.mul_right_cancel (add_left_cancel (congrArg Prod.fst heq))
  have h2 : (diagCoeff t₁).2 = (diagCoeff t₂).2 :=
    hdj.mul_right_cancel (add_left_cancel (congrArg Prod.snd heq))
  have hpair : diagCoeff t₁ = diagCoeff t₂ := Prod.ext h1 h2
  rw [← diagCoeff_leftInverse t₁, ← diagCoeff_leftInverse t₂, hpair]

/-- When `di` and `dj` are units in `ZMod 9`, `diagTorusPath i₀ j₀ di dj` has length `81` and no
duplicate vertices. -/
theorem diagTorusPath_length_and_nodup (i₀ j₀ di dj : ZMod 9)
    (hdi : IsUnit di) (hdj : IsUnit dj) :
    (diagTorusPath i₀ j₀ di dj).length = 81 ∧ (diagTorusPath i₀ j₀ di dj).Nodup :=
  ⟨List.length_ofFn, List.nodup_ofFn.mpr (diagTorusFn_injective i₀ j₀ di dj hdi hdj)⟩

private lemma diagCoeff_endpoints :
    diagCoeff ⟨0, by decide⟩ = (0, 0) ∧ diagCoeff ⟨80, by decide⟩ = (-1, 0) := by decide

private lemma diagCoeff_step :
    ∀ t : Fin 80,
      diagCoeff t.succ = ((diagCoeff t.castSucc).1, (diagCoeff t.castSucc).2 + 1) ∨
        diagCoeff t.succ = ((diagCoeff t.castSucc).1 + 1, (diagCoeff t.castSucc).2) := by
  decide

/-- `diagTorusPath i₀ j₀ di dj` starts at `(i₀, j₀)`, ends at `(i₀ - di, j₀)`, and advances each
consecutive pair by `(0, dj)` or `(di, 0)`. -/
theorem diagTorusPath_endpoints_and_step (i₀ j₀ di dj : ZMod 9) :
    (diagTorusPath i₀ j₀ di dj)[0]'(by simp [diagTorusPath]) = (i₀, j₀) ∧
    (diagTorusPath i₀ j₀ di dj)[80]'(by simp [diagTorusPath]) = (i₀ - di, j₀) ∧
    ∀ t : Fin 80,
      let p := (diagTorusPath i₀ j₀ di dj)[t.1]'(by simp [diagTorusPath]; omega)
      let q := (diagTorusPath i₀ j₀ di dj)[t.1 + 1]'(by simp [diagTorusPath]; omega)
      q = (p.1, p.2 + dj) ∨ q = (p.1 + di, p.2) := by
  simp only [diagTorusPath, List.getElem_ofFn]
  refine ⟨?_, ?_, fun t ↦ ?_⟩
  · dsimp only [diagTorusFn]; rw [(diagCoeff_endpoints).1]; ext <;> dsimp only <;> ring
  · dsimp only [diagTorusFn]; rw [(diagCoeff_endpoints).2]; ext <;> dsimp only <;> ring
  · let f := diagTorusFn i₀ j₀ di dj
    change f t.succ = ((f t.castSucc).1, (f t.castSucc).2 + dj) ∨
      f t.succ = ((f t.castSucc).1 + di, (f t.castSucc).2)
    dsimp only [f, diagTorusFn]
    rcases diagCoeff_step t with h | h <;> rw [h]
    · left; exact Prod.ext rfl (by dsimp only; ring)
    · right; exact Prod.ext (by dsimp only; ring) rfl

private def jMajorCoeff (t : Fin 81) : ZMod 9 × ZMod 9 :=
  if t.1 = 0 then (0, 0)
  else if t.1 ≤ 72 then
    let u := t.1 - 1
    (((u / 9 + 1 : ℕ) : ZMod 9), -(((u % 9 : ℕ) : ZMod 9) - ((u / 9 : ℕ) : ZMod 9)))
  else
    (0, -(((t.1 - 72 : ℕ) : ZMod 9)))

private def jMajorTorusFn (i₀ j₀ di dj : ZMod 9) (t : Fin 81) : ZMod 9 × ZMod 9 :=
  (i₀ + (jMajorCoeff t).1 * di, j₀ + (jMajorCoeff t).2 * dj)

/-- Hamiltonian `81`-element `j`-major torus path on `ZMod 9 × ZMod 9`, starting at `(i₀, j₀)`
and ending at `(i₀, j₀ + dj)`. -/
def jMajorTorusPath (i₀ j₀ di dj : ZMod 9) : List (ZMod 9 × ZMod 9) :=
  List.ofFn (jMajorTorusFn i₀ j₀ di dj)

/-- Defining equation for `jMajorTorusPath`. -/
theorem jMajorTorusPath_def (i₀ j₀ di dj : ZMod 9) :
    jMajorTorusPath i₀ j₀ di dj =
      List.ofFn fun t : Fin 81 ↦
        if t.1 = 0 then (i₀ + 0 * di, j₀ + 0 * dj)
        else if t.1 ≤ 72 then
          (i₀ + (((t.1 - 1) / 9 + 1 : ℕ) : ZMod 9) * di,
           j₀ + (-((((t.1 - 1) % 9 : ℕ) : ZMod 9) - (((t.1 - 1) / 9 : ℕ) : ZMod 9))) * dj)
        else
          (i₀ + 0 * di, j₀ + (-(((t.1 - 72 : ℕ) : ZMod 9))) * dj) := by
  unfold jMajorTorusPath jMajorTorusFn jMajorCoeff
  congr 1; funext t; split_ifs <;> rfl

private def jMajorCoeffInv (a b : ZMod 9) : Fin 81 :=
  if ha : a = 0 then
    if hb : b = 0 then ⟨0, by decide⟩
    else ⟨72 + (-b).val, by
      have hlt := (-b).val_lt
      have hne : (-b).val ≠ 0 := by
        intro h0
        have : -b = 0 := by
          have := ZMod.natCast_zmod_val (-b); rw [h0, Nat.cast_zero] at this; exact this.symm
        exact hb (neg_eq_zero.mp this)
      omega⟩
  else
    ⟨1 + 9 * (a.val - 1) + (((a.val - 1 : ℕ) : ZMod 9) - b).val, by
      have ha_lt := a.val_lt
      have ha_pos : 0 < a.val := by
        by_contra hle
        have h0 : a.val = 0 := by omega
        have := ZMod.natCast_zmod_val a; rw [h0, Nat.cast_zero] at this
        exact ha this.symm
      have hc_lt := (((a.val - 1 : ℕ) : ZMod 9) - b).val_lt
      omega⟩

private lemma jMajorCoeff_leftInverse :
    ∀ t : Fin 81, jMajorCoeffInv (jMajorCoeff t).1 (jMajorCoeff t).2 = t := by decide

private lemma jMajorTorusFn_injective (i₀ j₀ di dj : ZMod 9)
    (hdi : IsUnit di) (hdj : IsUnit dj) :
    Function.Injective (jMajorTorusFn i₀ j₀ di dj) := by
  intro t₁ t₂ heq
  dsimp only [jMajorTorusFn] at heq
  have h1 : (jMajorCoeff t₁).1 = (jMajorCoeff t₂).1 :=
    hdi.mul_right_cancel (add_left_cancel (congrArg Prod.fst heq))
  have h2 : (jMajorCoeff t₁).2 = (jMajorCoeff t₂).2 :=
    hdj.mul_right_cancel (add_left_cancel (congrArg Prod.snd heq))
  have hpair : jMajorCoeff t₁ = jMajorCoeff t₂ := Prod.ext h1 h2
  rw [← jMajorCoeff_leftInverse t₁, ← jMajorCoeff_leftInverse t₂, hpair]

/-- When `di` and `dj` are units in `ZMod 9`, `jMajorTorusPath i₀ j₀ di dj` has length `81` and no
duplicate vertices. -/
theorem jMajorTorusPath_length_and_nodup (i₀ j₀ di dj : ZMod 9)
    (hdi : IsUnit di) (hdj : IsUnit dj) :
    (jMajorTorusPath i₀ j₀ di dj).length = 81 ∧ (jMajorTorusPath i₀ j₀ di dj).Nodup :=
  ⟨List.length_ofFn, List.nodup_ofFn.mpr (jMajorTorusFn_injective i₀ j₀ di dj hdi hdj)⟩

private lemma jMajorCoeff_endpoints :
    jMajorCoeff ⟨0, by decide⟩ = (0, 0) ∧ jMajorCoeff ⟨80, by decide⟩ = (0, 1) := by decide

private lemma jMajorCoeff_step :
    ∀ t : Fin 80,
      jMajorCoeff t.succ = ((jMajorCoeff t.castSucc).1, (jMajorCoeff t.castSucc).2 - 1) ∨
        jMajorCoeff t.succ = ((jMajorCoeff t.castSucc).1 + 1, (jMajorCoeff t.castSucc).2) := by
  decide

/-- `jMajorTorusPath i₀ j₀ di dj` starts at `(i₀, j₀)`, ends at `(i₀, j₀ + dj)`, and advances each
consecutive pair by `(0, -dj)` or `(di, 0)`. -/
theorem jMajorTorusPath_endpoints_and_step (i₀ j₀ di dj : ZMod 9) :
    (jMajorTorusPath i₀ j₀ di dj)[0]'(by simp [jMajorTorusPath]) = (i₀, j₀) ∧
    (jMajorTorusPath i₀ j₀ di dj)[80]'(by simp [jMajorTorusPath]) = (i₀, j₀ + dj) ∧
    ∀ t : Fin 80,
      let p := (jMajorTorusPath i₀ j₀ di dj)[t.1]'(by simp [jMajorTorusPath]; omega)
      let q := (jMajorTorusPath i₀ j₀ di dj)[t.1 + 1]'(by simp [jMajorTorusPath]; omega)
      q = (p.1, p.2 - dj) ∨ q = (p.1 + di, p.2) := by
  simp only [jMajorTorusPath, List.getElem_ofFn]
  refine ⟨?_, ?_, fun t ↦ ?_⟩
  · dsimp only [jMajorTorusFn]; rw [(jMajorCoeff_endpoints).1]; ext <;> dsimp only <;> ring
  · dsimp only [jMajorTorusFn]; rw [(jMajorCoeff_endpoints).2]; ext <;> dsimp only <;> ring
  · let f := jMajorTorusFn i₀ j₀ di dj
    change f t.succ = ((f t.castSucc).1, (f t.castSucc).2 - dj) ∨
      f t.succ = ((f t.castSucc).1 + di, (f t.castSucc).2)
    dsimp only [f, jMajorTorusFn]
    rcases jMajorCoeff_step t with h | h <;> rw [h]
    · left; exact Prod.ext rfl (by dsimp only; ring)
    · right; exact Prod.ext (by dsimp only; ring) rfl

/- The `11` cyclic subtype orders of `baseSeqA`, `baseSeqB`, and `baseSeqC` used to interleave
all `729` canonical ternary self-dual sequences of period `27`. -/
private inductive Subtype11
  | AAB | BAB | BAC | CAC | CBC | BBC | ABC | AAC | AAA | BBB | CCC
  deriving DecidableEq

/-- The `27` canonical shift-pair representatives `(i, j) : ZMod 9 × ZMod 9` for homogeneous
interleavings `[0, i, j]`, partitioning `ZMod 9 × ZMod 9` into `27` three-element cyclic-shift
orbits. -/
def reps27 : List (ZMod 9 × ZMod 9) :=
  [(0, 0), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 0),
   (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6),
   (2, 7), (3, 2), (3, 6), (4, 2), (4, 3), (5, 2), (5, 3), (5, 4), (6, 3)]

/-- Defining equation for `reps27`. -/
theorem reps27_def :
    reps27 =
      [(0, 0), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 0),
       (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (2, 6),
       (2, 7), (3, 2), (3, 6), (4, 2), (4, 3), (5, 2), (5, 3), (5, 4), (6, 3)] := by rfl

private def orbitIdNat : ℕ → ℕ → ℕ
  | 0, c => match c with
    | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 4 | 6 => 5 | 7 => 6 | _ => 7
  | 1, c => match c with
    | 0 => 8 | 1 => 0 | 2 => 8 | 3 => 9 | 4 => 10 | 5 => 11 | 6 => 12 | 7 => 13 | _ => 14
  | 2, c => match c with
    | 0 => 9 | 1 => 1 | 2 => 7 | 3 => 14 | 4 => 15 | 5 => 16 | 6 => 17 | 7 => 18 | _ => 15
  | 3, c => match c with
    | 0 => 10 | 1 => 2 | 2 => 19 | 3 => 6 | 4 => 13 | 5 => 18 | 6 => 20 | 7 => 20 | _ => 16
  | 4, c => match c with
    | 0 => 11 | 1 => 3 | 2 => 21 | 3 => 22 | 4 => 5 | 5 => 12 | 6 => 17 | 7 => 20 | _ => 17
  | 5, c => match c with
    | 0 => 12 | 1 => 4 | 2 => 23 | 3 => 24 | 4 => 25 | 5 => 4 | 6 => 11 | 7 => 16 | _ => 18
  | 6, c => match c with
    | 0 => 13 | 1 => 5 | 2 => 25 | 3 => 26 | 4 => 26 | 5 => 23 | 6 => 3 | 7 => 10 | _ => 15
  | 7, c => match c with
    | 0 => 14 | 1 => 6 | 2 => 22 | 3 => 24 | 4 => 26 | 5 => 24 | 6 => 21 | 7 => 2 | _ => 9
  | _, c => match c with
    | 0 => 8 | 1 => 7 | 2 => 19 | 3 => 21 | 4 => 23 | 5 => 25 | 6 => 22 | 7 => 19 | _ => 1

private def orbitId (p : ZMod 9 × ZMod 9) : Fin 27 :=
  ⟨orbitIdNat p.1.val p.2.val % 27, Nat.mod_lt _ (by decide)⟩

private lemma orbitId_invariant :
    ∀ i j : ZMod 9,
      orbitId (j - i, 1 - i) = orbitId (i, j) ∧
        orbitId (1 - j, i + 1 - j) = orbitId (i, j) := by
  decide

private inductive BaseTag
  | A | B | C
  deriving DecidableEq

private def tagSeq : BaseTag → Fin 9 → ZMod 3
  | .A => baseSeqA
  | .B => baseSeqB
  | .C => baseSeqC

private lemma hasMinimalPeriod_tagSeq (b : BaseTag) : HasMinimalPeriod (tagSeq b) := by
  cases b
  · exact hasMinimalPeriod_baseSeqA
  · exact hasMinimalPeriod_baseSeqB
  · exact hasMinimalPeriod_baseSeqC

private lemma tagSeq_shift_eq_iff (b₁ b₂ : BaseTag) (s₁ s₂ : ℕ) :
    leftCyclicShift 9 s₁ (tagSeq b₁) = leftCyclicShift 9 s₂ (tagSeq b₂) ↔
      b₁ = b₂ ∧ (s₁ : ZMod 9) = (s₂ : ZMod 9) := by
  constructor
  · intro heq
    have hneck : Necklace.mk (tagSeq b₁) = Necklace.mk (tagSeq b₂) := by
      rw [← necklace_mk_leftCyclicShift 9 s₁ (tagSeq b₁), heq,
        necklace_mk_leftCyclicShift 9 s₂ (tagSeq b₂)]
    have hb : b₁ = b₂ := by
      cases b₁ <;> cases b₂ <;> first
        | rfl
        | exact False.elim (necklace_baseSeqA_ne_baseSeqB hneck)
        | exact False.elim (necklace_baseSeqA_ne_baseSeqB hneck.symm)
        | exact False.elim (necklace_baseSeqA_ne_baseSeqC hneck)
        | exact False.elim (necklace_baseSeqA_ne_baseSeqC hneck.symm)
        | exact False.elim (necklace_baseSeqB_ne_baseSeqC hneck)
        | exact False.elim (necklace_baseSeqB_ne_baseSeqC hneck.symm)
    subst hb
    refine ⟨rfl, ?_⟩
    have hshift := congrArg (leftCyclicShift 9 (9 - s₂ % 9)) heq
    rw [← leftCyclicShift_add, ← leftCyclicShift_mod 9 s₂ (tagSeq b₁), ← leftCyclicShift_add,
      Nat.sub_add_cancel (Nat.mod_lt s₂ (by decide)).le, leftCyclicShift_self] at hshift
    have hdvd := (hasMinimalPeriod_tagSeq b₁).dvd_of_leftCyclicShift_eq hshift
    have hz : (((9 - s₂ % 9 + s₁ : ℕ) : ZMod 9)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ 9).mpr hdvd
    have hsub : (((9 - s₂ % 9 : ℕ) : ZMod 9)) = -(s₂ : ZMod 9) := by
      have hadd : (((9 - s₂ % 9) + s₂ % 9 : ℕ) : ZMod 9) = 0 := by
        rw [Nat.sub_add_cancel (Nat.mod_lt s₂ (by decide)).le]; decide
      rw [Nat.cast_add, ZMod.natCast_mod] at hadd
      exact eq_neg_of_add_eq_zero_left hadd
    rw [Nat.cast_add, hsub, neg_add_eq_zero] at hz
    exact hz.symm
  · rintro ⟨rfl, hs⟩
    have hmod : s₁ % 9 = s₂ % 9 := by
      have h1 : (((s₁ % 9 : ℕ) : ZMod 9)).val = s₁ % 9 :=
        ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))
      have h2 : (((s₂ % 9 : ℕ) : ZMod 9)).val = s₂ % 9 :=
        ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))
      rw [← h1, ← h2, ZMod.natCast_mod, ZMod.natCast_mod, hs]
    rw [← leftCyclicShift_mod 9 s₁, ← leftCyclicShift_mod 9 s₂, hmod]

private def subTag0 : Subtype11 → BaseTag
  | .AAB | .ABC | .AAC | .AAA => .A
  | .BAB | .BAC | .BBC | .BBB => .B
  | .CAC | .CBC | .CCC => .C

private def subTag1 : Subtype11 → BaseTag
  | .AAB | .BAB | .BAC | .CAC | .AAC | .AAA => .A
  | .CBC | .BBC | .ABC | .BBB => .B
  | .CCC => .C

private def subTag2 : Subtype11 → BaseTag
  | .AAA => .A
  | .AAB | .BAB | .BBB => .B
  | .BAC | .CAC | .CBC | .BBC | .ABC | .AAC | .CCC => .C

private def isHomog : Subtype11 → Bool
  | .AAA | .BBB | .CCC => true
  | _ => false

private structure SeedDesc where
  sub : Subtype11
  s₀ : ZMod 9
  s₁ : ZMod 9
  s₂ : ZMod 9
  deriving DecidableEq

private def evalDesc (d : SeedDesc) : Fin (3 * 9) → ZMod 3 :=
  interleave3
    (leftCyclicShift 9 d.s₀.val (tagSeq (subTag0 d.sub)))
    (leftCyclicShift 9 d.s₁.val (tagSeq (subTag1 d.sub)))
    (leftCyclicShift 9 d.s₂.val (tagSeq (subTag2 d.sub)))

private def seedWordOfDesc (d : SeedDesc) : Fin 9 → ZMod 3 :=
  fun c ↦ evalDesc d ⟨c.1, by omega⟩

private lemma sdsExtend_seedWordOfDesc (d : SeedDesc) :
    sdsExtend 3 (seedWordOfDesc d) = evalDesc d := by
  unfold seedWordOfDesc evalDesc
  have hb : ∀ b : BaseTag, ∃ X : Fin 3 → ZMod 3, tagSeq b = sdsExtend 3 X := by
    intro b; cases b
    · exact ⟨![0, 0, 0], rfl⟩
    · exact ⟨![0, 1, 0], rfl⟩
    · exact ⟨![1, 1, 0], rfl⟩
  obtain ⟨X₀, hX₀⟩ := hb (subTag0 d.sub)
  obtain ⟨X₁, hX₁⟩ := hb (subTag1 d.sub)
  obtain ⟨X₂, hX₂⟩ := hb (subTag2 d.sub)
  rw [hX₀, hX₁, hX₂]
  exact sdsExtend_three_prefix_interleave3 d.s₀.val d.s₁.val d.s₂.val X₀ X₁ X₂

private lemma subTags_rot0_eq {u₁ u₂ : Subtype11}
    (h0 : subTag0 u₁ = subTag0 u₂) (h1 : subTag1 u₁ = subTag1 u₂)
    (h2 : subTag2 u₁ = subTag2 u₂) : u₁ = u₂ := by
  cases u₁ <;> cases u₂ <;> simp [subTag0, subTag1, subTag2] at h0 h1 h2 <;> rfl

private lemma subTags_rot1_eq {u₁ u₂ : Subtype11}
    (h0 : subTag1 u₁ = subTag0 u₂) (h1 : subTag2 u₁ = subTag1 u₂)
    (h2 : subTag0 u₁ = subTag2 u₂) : u₁ = u₂ ∧ isHomog u₁ = true := by
  cases u₁ <;> cases u₂ <;> simp [subTag0, subTag1, subTag2, isHomog] at h0 h1 h2 ⊢

private lemma subTags_rot2_eq {u₁ u₂ : Subtype11}
    (h0 : subTag2 u₁ = subTag0 u₂) (h1 : subTag0 u₁ = subTag1 u₂)
    (h2 : subTag1 u₁ = subTag2 u₂) : u₁ = u₂ ∧ isHomog u₁ = true := by
  cases u₁ <;> cases u₂ <;> simp [subTag0, subTag1, subTag2, isHomog] at h0 h1 h2 ⊢

private lemma necklace_evalDesc_eq {d₁ d₂ : SeedDesc}
    (hneck : Necklace.mk (evalDesc d₁) = Necklace.mk (evalDesc d₂)) :
    d₁.sub = d₂.sub ∧
      ((isHomog d₁.sub = false →
          ((d₁.s₀ = 0 ∧ d₂.s₀ = 0) ∨ (d₁.s₁ = 0 ∧ d₂.s₁ = 0)) → d₁ = d₂) ∧
       (isHomog d₁.sub = true → d₁.s₀ = 0 → d₂.s₀ = 0 →
          orbitId (d₁.s₁, d₁.s₂) = orbitId (d₂.s₁, d₂.s₂))) := by
  rw [necklace_mk_eq_mk_iff_shift (by decide)] at hneck
  obtain ⟨k, hk⟩ := hneck
  have htracks :
      (deinterleaveTrack 0 (leftCyclicShift (3 * 9) k (evalDesc d₁)),
       deinterleaveTrack 1 (leftCyclicShift (3 * 9) k (evalDesc d₁)),
       deinterleaveTrack 2 (leftCyclicShift (3 * 9) k (evalDesc d₁))) =
      (deinterleaveTrack 0 (evalDesc d₂),
       deinterleaveTrack 1 (evalDesc d₂),
       deinterleaveTrack 2 (evalDesc d₂)) := by rw [hk]
  unfold evalDesc at htracks
  rw [deinterleaveTrack_leftCyclicShift_interleave3] at htracks
  simp only [deinterleaveTrack_interleave3, Fin.val_zero, Fin.val_one,
    show (2 : Fin 3).val = 2 from rfl] at htracks
  set q := k / 3
  rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with hr | hr | hr
  · simp only [hr, Prod.mk.injEq, ← leftCyclicShift_add] at htracks
    rcases htracks with ⟨h0, h1, h2⟩
    rw [tagSeq_shift_eq_iff] at h0 h1 h2
    have hsub : d₁.sub = d₂.sub := subTags_rot0_eq h0.1 h1.1 h2.1
    simp only [Nat.cast_add, ZMod.natCast_zmod_val] at h0 h1 h2
    refine ⟨hsub, ?_, ?_⟩
    · intro _ hpiv
      have hq0 : (q : ZMod 9) = 0 := by
        rcases hpiv with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
        · have := h0.2; rwa [hs1, hs2, add_zero] at this
        · have := h1.2; rwa [hs1, hs2, add_zero] at this
      have eq0 : d₁.s₀ = d₂.s₀ := by have := h0.2; rwa [hq0, zero_add] at this
      have eq1 : d₁.s₁ = d₂.s₁ := by have := h1.2; rwa [hq0, zero_add] at this
      have eq2 : d₁.s₂ = d₂.s₂ := by have := h2.2; rwa [hq0, zero_add] at this
      cases d₁; cases d₂
      dsimp only at hsub eq0 eq1 eq2
      subst hsub eq0 eq1 eq2; rfl
    · intro _ hs0_1 hs0_2
      have hq0 : (q : ZMod 9) = 0 := by
        have := h0.2; rwa [hs0_1, hs0_2, add_zero] at this
      have eq1 : d₁.s₁ = d₂.s₁ := by have := h1.2; rwa [hq0, zero_add] at this
      have eq2 : d₁.s₂ = d₂.s₂ := by have := h2.2; rwa [hq0, zero_add] at this
      rw [eq1, eq2]
  · simp only [hr, Prod.mk.injEq, ← leftCyclicShift_add] at htracks
    rcases htracks with ⟨h0, h1, h2⟩
    rw [tagSeq_shift_eq_iff] at h0 h1 h2
    obtain ⟨hsub, hhom⟩ := subTags_rot1_eq h0.1 h1.1 h2.1
    simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at h0 h1 h2
    refine ⟨hsub, fun hnhom _ ↦ by simp [hhom] at hnhom, fun _ hs0_1 hs0_2 ↦ ?_⟩
    have hq : (q : ZMod 9) = -d₁.s₁ := by
      have := h0.2; rw [hs0_2] at this; exact eq_neg_of_add_eq_zero_left this
    have hs1' : d₂.s₁ = d₁.s₂ - d₁.s₁ := by
      rw [← h1.2, hq]; ring
    have hs2' : d₂.s₂ = 1 - d₁.s₁ := by
      rw [← h2.2, hs0_1, hq]; ring
    rw [hs1', hs2', (orbitId_invariant d₁.s₁ d₁.s₂).1]
  · simp only [hr, Prod.mk.injEq, ← leftCyclicShift_add] at htracks
    rcases htracks with ⟨h0, h1, h2⟩
    rw [tagSeq_shift_eq_iff] at h0 h1 h2
    obtain ⟨hsub, hhom⟩ := subTags_rot2_eq h0.1 h1.1 h2.1
    simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at h0 h1 h2
    refine ⟨hsub, fun hnhom _ ↦ by simp [hhom] at hnhom, fun _ hs0_1 hs0_2 ↦ ?_⟩
    have hq : (q : ZMod 9) = -d₁.s₂ := by
      have := h0.2; rw [hs0_2] at this; exact eq_neg_of_add_eq_zero_left this
    have hs1' : d₂.s₁ = 1 - d₁.s₂ := by
      rw [← h1.2, hs0_1, hq]; ring
    have hs2' : d₂.s₂ = d₁.s₁ + 1 - d₁.s₂ := by
      rw [← h2.2, hq]; ring
    rw [hs1', hs2', (orbitId_invariant d₁.s₁ d₁.s₂).2]

private def validTagStep (b₁ b₂ : BaseTag) (δ : ZMod 9) : Bool :=
  match b₁, b₂ with
  | .A, .A => δ == 1 || δ == 8
  | .B, .B => δ == 2 || δ == 7
  | .C, .C => δ == 4 || δ == 5
  | .A, .B => δ == 0 || δ == 7
  | .B, .A => δ == 0 || δ == 2
  | .B, .C => δ == 0 || δ == 4
  | .C, .B => δ == 0 || δ == 5
  | .C, .A => δ == 3 || δ == 4
  | .A, .C => δ == 5 || δ == 6

private lemma hammingDist_of_validTagStep {b₁ b₂ : BaseTag} {s₁ s₂ : ZMod 9}
    (h : validTagStep b₁ b₂ (s₂ - s₁) = true) :
    hammingDist (leftCyclicShift 9 s₁.val (tagSeq b₁))
      (leftCyclicShift 9 s₂.val (tagSeq b₂)) = 3 := by
  have hval_cases : ∀ x : ZMod 9, ∀ a b : ZMod 9,
      (x == a || x == b) = true → x.val = a.val ∨ x.val = b.val := by
    intro x a b hab
    simp only [Bool.or_eq_true, beq_iff_eq] at hab
    exact hab.imp (congrArg ZMod.val) (congrArg ZMod.val)
  have hneg_cases : ∀ x : ZMod 9, ∀ a b : ZMod 9,
      (x == a || x == b) = true → (-x).val = (-a).val ∨ (-x).val = (-b).val := by
    intro x a b hab
    simp only [Bool.or_eq_true, beq_iff_eq] at hab
    exact hab.imp (fun hx ↦ by rw [hx]) (fun hx ↦ by rw [hx])
  cases b₁ <;> cases b₂
  · rw [hammingDist_shift_nine]; dsimp only [tagSeq]
    rcases hval_cases _ 1 8 h with hv | hv <;> rw [hv]
    exacts [hammingDist_baseSeqA_shift.1, hammingDist_baseSeqA_shift.2]
  · rw [hammingDist_shift_nine]; dsimp only [tagSeq]
    rcases hval_cases _ 0 7 h with hv | hv <;> rw [hv]
    exacts [hammingDist_baseSeqA_baseSeqB_shift.1, hammingDist_baseSeqA_baseSeqB_shift.2]
  · rw [hammingDist_shift_nine_symm, show s₁ - s₂ = -(s₂ - s₁) by ring]; dsimp only [tagSeq]
    rcases hneg_cases _ 5 6 h with hv | hv <;> rw [hv]
    exacts [hammingDist_baseSeqC_baseSeqA_shift.2, hammingDist_baseSeqC_baseSeqA_shift.1]
  · rw [hammingDist_shift_nine_symm, show s₁ - s₂ = -(s₂ - s₁) by ring]; dsimp only [tagSeq]
    rcases hneg_cases _ 0 2 h with hv | hv <;> rw [hv]
    exacts [hammingDist_baseSeqA_baseSeqB_shift.1, hammingDist_baseSeqA_baseSeqB_shift.2]
  · rw [hammingDist_shift_nine]; dsimp only [tagSeq]
    rcases hval_cases _ 2 7 h with hv | hv <;> rw [hv]
    exacts [hammingDist_baseSeqB_shift.1, hammingDist_baseSeqB_shift.2]
  · rw [hammingDist_shift_nine]; dsimp only [tagSeq]
    rcases hval_cases _ 0 4 h with hv | hv <;> rw [hv]
    exacts [hammingDist_baseSeqB_baseSeqC_shift.1, hammingDist_baseSeqB_baseSeqC_shift.2]
  · rw [hammingDist_shift_nine]; dsimp only [tagSeq]
    rcases hval_cases _ 3 4 h with hv | hv <;> rw [hv]
    exacts [hammingDist_baseSeqC_baseSeqA_shift.1, hammingDist_baseSeqC_baseSeqA_shift.2]
  · rw [hammingDist_shift_nine_symm, show s₁ - s₂ = -(s₂ - s₁) by ring]; dsimp only [tagSeq]
    rcases hneg_cases _ 0 5 h with hv | hv <;> rw [hv]
    exacts [hammingDist_baseSeqB_baseSeqC_shift.1, hammingDist_baseSeqB_baseSeqC_shift.2]
  · rw [hammingDist_shift_nine]; dsimp only [tagSeq]
    rcases hval_cases _ 4 5 h with hv | hv <;> rw [hv]
    exacts [hammingDist_baseSeqC_shift.1, hammingDist_baseSeqC_shift.2]

private def validDescStep (d₁ d₂ : SeedDesc) : Bool :=
  (validTagStep (subTag0 d₁.sub) (subTag0 d₂.sub) (d₂.s₀ - d₁.s₀) &&
      subTag1 d₁.sub == subTag1 d₂.sub && d₁.s₁ == d₂.s₁ &&
      subTag2 d₁.sub == subTag2 d₂.sub && d₁.s₂ == d₂.s₂) ||
    (subTag0 d₁.sub == subTag0 d₂.sub && d₁.s₀ == d₂.s₀ &&
      validTagStep (subTag1 d₁.sub) (subTag1 d₂.sub) (d₂.s₁ - d₁.s₁) &&
      subTag2 d₁.sub == subTag2 d₂.sub && d₁.s₂ == d₂.s₂) ||
    (subTag0 d₁.sub == subTag0 d₂.sub && d₁.s₀ == d₂.s₀ &&
      subTag1 d₁.sub == subTag1 d₂.sub && d₁.s₁ == d₂.s₁ &&
      validTagStep (subTag2 d₁.sub) (subTag2 d₂.sub) (d₂.s₂ - d₁.s₂))

private lemma hammingDist_seedWord_of_validDescStep {d₁ d₂ : SeedDesc}
    (h : validDescStep d₁ d₂ = true) :
    hammingDist (seedWordOfDesc d₁) (seedWordOfDesc d₂) = 1 := by
  have heval : hammingDist (evalDesc d₁) (evalDesc d₂) = 3 := by
    unfold validDescStep at h
    unfold evalDesc
    rw [hammingDist_interleave3]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (⟨⟨⟨⟨hv, hb1⟩, hs1⟩, hb2⟩, hs2⟩ | ⟨⟨⟨⟨hb0, hs0⟩, hv⟩, hb2⟩, hs2⟩) |
        ⟨⟨⟨⟨hb0, hs0⟩, hb1⟩, hs1⟩, hv⟩
    · rw [hb1, hs1, hb2, hs2, hammingDist_self, hammingDist_self, hammingDist_of_validTagStep hv]
    · rw [hb0, hs0, hb2, hs2, hammingDist_self, hammingDist_self, hammingDist_of_validTagStep hv]
    · rw [hb0, hs0, hb1, hs1, hammingDist_self, hammingDist_self, hammingDist_of_validTagStep hv]
  have hmul : 3 * hammingDist (seedWordOfDesc d₁) (seedWordOfDesc d₂) = 3 := by
    rw [← hammingDist_sdsExtend (by decide : 0 < 9),
      sdsExtend_seedWordOfDesc, sdsExtend_seedWordOfDesc, heval]
  omega

end TorusAndDescriptors

/-! ### Complete 729-Element Period-27 Ternary Seed Arrangement -/

section SeedArrangement729

private def tagVec : BaseTag → Fin 9 → ZMod 3
  | .A => ![0, 0, 0, 1, 1, 1, 2, 2, 2]
  | .B => ![0, 1, 0, 1, 2, 1, 2, 0, 2]
  | .C => ![1, 1, 0, 2, 2, 1, 0, 0, 2]

private lemma tagSeq_eq_tagVec (b : BaseTag) : tagSeq b = tagVec b := by
  cases b
  · exact baseSeqA_eq_vec
  · exact baseSeqB_eq_vec
  · exact baseSeqC_eq_vec

private def computeSeedWord (d : SeedDesc) (c : Fin 9) : ZMod 3 :=
  match c.1 % 3 with
  | 0 => tagVec (subTag0 d.sub) ⟨(c.1 / 3 + d.s₀.val) % 9, Nat.mod_lt _ (by decide)⟩
  | 1 => tagVec (subTag1 d.sub) ⟨(c.1 / 3 + d.s₁.val) % 9, Nat.mod_lt _ (by decide)⟩
  | _ => tagVec (subTag2 d.sub) ⟨(c.1 / 3 + d.s₂.val) % 9, Nat.mod_lt _ (by decide)⟩

private lemma seedWordOfDesc_eq_compute (d : SeedDesc) :
    seedWordOfDesc d = computeSeedWord d := by
  ext c
  unfold seedWordOfDesc evalDesc computeSeedWord
  rw [interleave3_apply]
  rcases (by omega : c.1 % 3 = 0 ∨ c.1 % 3 = 1 ∨ c.1 % 3 = 2) with h | h | h <;>
    simp [h, leftCyclicShift_apply, tagSeq_eq_tagVec]

private def aaaInsNat : ℕ → Bool
  | 1 | 2 | 3 | 4 | 6 | 7 | 8 | 12 | 13 | 15 | 16 | 17 | 20 | 22 | 30
  | 34 | 39 | 40 | 44 | 49 | 73 | 74 | 75 | 77 | 78 => true
  | _ => false

private def cccInsNat : ℕ → Bool
  | 3 | 4 | 5 | 8 | 13 | 14 | 19 | 20 | 23 | 24 | 33 | 34 | 35 | 37
  | 38 | 39 | 43 | 46 | 47 | 52 | 53 | 64 | 65 | 66 | 74 | 75 | 79 => true
  | _ => false

private def bbbInsNat : ℕ → Bool
  | 1 | 4 | 6 | 8 | 13 | 15 | 17 | 23 | 37 | 39 | 40 | 41 | 42 | 43
  | 44 | 46 | 47 | 56 | 61 | 69 | 73 | 74 | 75 | 76 | 77 | 78 | 79 => true
  | _ => false

private def countRange (ins : ℕ → Bool) (base : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => countRange ins base r + if ins (base + r) then 1 else 0

private def countBlocks9 (ins : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | q + 1 => countBlocks9 ins q + countRange ins (9 * q) 9

private def countBefore (ins : ℕ → Bool) (t : ℕ) : ℕ :=
  countBlocks9 ins (t / 9) + countRange ins (9 * (t / 9)) (t % 9)

private def bsearchAux (ins : ℕ → Bool) (u : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | k + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if mid + countBefore ins mid ≤ u then bsearchAux ins u k mid hi
    else bsearchAux ins u k lo mid

private def bsearchSlot (ins : ℕ → Bool) (u : ℕ) : Fin 81 × Bool :=
  let lo := bsearchAux ins u 7 0 81
  (⟨lo % 81, Nat.mod_lt _ (by decide)⟩, decide (lo + countBefore ins lo < u))

private def seg0Nat : ℕ → SeedDesc
  | 0 => ⟨.AAA, 0, 0, 0⟩
  | 1 => ⟨.AAC, 0, 0, 5⟩
  | 2 => ⟨.AAC, 0, 0, 1⟩
  | 3 => ⟨.AAA, 0, 0, 4⟩
  | _ => ⟨.AAC, 0, 0, 0⟩

private def seg1Nat (u : ℕ) : SeedDesc :=
  let tb := bsearchSlot aaaInsNat u
  let p := jMajorTorusFn 0 0 1 2 tb.1
  ⟨if tb.2 then .AAA else .AAB, 0, p.1, p.2⟩

private def seg2Nat (u : ℕ) : SeedDesc :=
  let p := diagTorusFn 2 0 2 1 ⟨u % 81, Nat.mod_lt _ (by decide)⟩
  ⟨.BAB, 0, p.2, p.1⟩

private def seg3Nat (u : ℕ) : SeedDesc :=
  let p := diagTorusFn 0 0 8 4 ⟨u % 81, Nat.mod_lt _ (by decide)⟩
  ⟨.BAC, 0, p.1, p.2⟩

private def seg4Nat (u : ℕ) : SeedDesc :=
  let tb := bsearchSlot cccInsNat u
  let p := jMajorTorusFn 0 1 4 8 tb.1
  if tb.2 then ⟨.CCC, 0, p.2 - 3, p.1⟩ else ⟨.CAC, 0, p.2, p.1⟩

private def seg5Nat (u : ℕ) : SeedDesc :=
  let p := diagTorusFn 0 0 5 4 ⟨u % 81, Nat.mod_lt _ (by decide)⟩
  ⟨.CBC, p.2, 0, p.1⟩

private def seg6Nat (u : ℕ) : SeedDesc :=
  let tb := bsearchSlot bbbInsNat u
  let p := jMajorTorusFn 0 4 2 5 tb.1
  ⟨if tb.2 then .BBB else .BBC, 0, p.1, p.2⟩

private def seg7Nat (u : ℕ) : SeedDesc :=
  let p := diagTorusFn 0 0 5 2 ⟨u % 81, Nat.mod_lt _ (by decide)⟩
  ⟨.ABC, 0, p.2, p.1⟩

private def seg8Nat (u : ℕ) : SeedDesc :=
  let p := jMajorTorusFn 0 4 1 5 ⟨u % 81, Nat.mod_lt _ (by decide)⟩
  ⟨.AAC, 0, p.1, p.2⟩

private def seedDescNat (n : ℕ) : SeedDesc :=
  if n < 5 then seg0Nat n
  else if n < 111 then seg1Nat (n - 5)
  else if n < 192 then seg2Nat (n - 111)
  else if n < 273 then seg3Nat (n - 192)
  else if n < 381 then seg4Nat (n - 273)
  else if n < 462 then seg5Nat (n - 381)
  else if n < 570 then seg6Nat (n - 462)
  else if n < 651 then seg7Nat (n - 570)
  else seg8Nat (n - 651)

private def seedDescFn (idx : Fin 729) : SeedDesc := seedDescNat idx.1

private def ternarySeedWord (idx : Fin 729) : Fin 9 → ZMod 3 :=
  seedWordOfDesc (seedDescFn idx)

private lemma seg0_steps :
    ∀ u : Fin 5, validDescStep (seedDescNat u.1) (seedDescNat (u.1 + 1)) = true := by decide
private lemma seg1_steps : ∀ u : Fin 106,
    validDescStep (seedDescNat (5 + u.1)) (seedDescNat (5 + u.1 + 1)) = true := by decide
private lemma seg2_steps : ∀ u : Fin 81,
    validDescStep (seedDescNat (111 + u.1)) (seedDescNat (111 + u.1 + 1)) = true := by decide
private lemma seg3_steps : ∀ u : Fin 81,
    validDescStep (seedDescNat (192 + u.1)) (seedDescNat (192 + u.1 + 1)) = true := by decide
private lemma seg4_steps : ∀ u : Fin 108,
    validDescStep (seedDescNat (273 + u.1)) (seedDescNat (273 + u.1 + 1)) = true := by decide
private lemma seg5_steps : ∀ u : Fin 81,
    validDescStep (seedDescNat (381 + u.1)) (seedDescNat (381 + u.1 + 1)) = true := by decide
private lemma seg6_steps : ∀ u : Fin 108,
    validDescStep (seedDescNat (462 + u.1)) (seedDescNat (462 + u.1 + 1)) = true := by decide
private lemma seg7_steps : ∀ u : Fin 81,
    validDescStep (seedDescNat (570 + u.1)) (seedDescNat (570 + u.1 + 1)) = true := by decide
private lemma seg8_steps : ∀ u : Fin 78,
    validDescStep (seedDescNat (651 + u.1)) (seedDescNat ((651 + u.1 + 1) % 729)) = true := by
  decide

private lemma seedDescFn_cyclic_validStep (idx : Fin 729) :
    validDescStep (seedDescFn idx)
      (seedDescFn ⟨(idx.1 + 1) % 729, Nat.mod_lt _ (by decide)⟩) = true := by
  change validDescStep (seedDescNat idx.1) (seedDescNat ((idx.1 + 1) % 729)) = true
  have hn := idx.2
  by_cases h8 : 651 ≤ idx.1
  · simpa only [Nat.add_sub_of_le h8] using seg8_steps ⟨idx.1 - 651, by omega⟩
  rw [Nat.mod_eq_of_lt (by omega)]
  rcases (by omega : idx.1 < 5 ∨ (5 ≤ idx.1 ∧ idx.1 < 111) ∨
      (111 ≤ idx.1 ∧ idx.1 < 192) ∨ (192 ≤ idx.1 ∧ idx.1 < 273) ∨
      (273 ≤ idx.1 ∧ idx.1 < 381) ∨ (381 ≤ idx.1 ∧ idx.1 < 462) ∨
      (462 ≤ idx.1 ∧ idx.1 < 570) ∨ (570 ≤ idx.1 ∧ idx.1 < 651)) with
    h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact seg0_steps ⟨idx.1, h0⟩
  · simpa only [Nat.add_sub_of_le h1.1] using seg1_steps ⟨idx.1 - 5, by omega⟩
  · simpa only [Nat.add_sub_of_le h2.1] using seg2_steps ⟨idx.1 - 111, by omega⟩
  · simpa only [Nat.add_sub_of_le h3.1] using seg3_steps ⟨idx.1 - 192, by omega⟩
  · simpa only [Nat.add_sub_of_le h4.1] using seg4_steps ⟨idx.1 - 273, by omega⟩
  · simpa only [Nat.add_sub_of_le h5.1] using seg5_steps ⟨idx.1 - 381, by omega⟩
  · simpa only [Nat.add_sub_of_le h6.1] using seg6_steps ⟨idx.1 - 462, by omega⟩
  · simpa only [Nat.add_sub_of_le h7.1] using seg7_steps ⟨idx.1 - 570, by omega⟩

private def hasPivot (d : SeedDesc) : Bool :=
  if d.sub == .CBC then d.s₁ == 0 else d.s₀ == 0

private def necklaceCanonKey (d : SeedDesc) : Subtype11 × ZMod 9 × Fin 27 × ZMod 9 :=
  if isHomog d.sub then
    (d.sub, 0, orbitId (d.s₁, d.s₂), 0)
  else
    (d.sub, d.s₀, ⟨d.s₁.val, by have := d.s₁.val_lt; omega⟩, d.s₂)

private lemma necklaceCanonKey_eq_of_necklace_eq {d₁ d₂ : SeedDesc}
    (hp₁ : hasPivot d₁ = true) (hp₂ : hasPivot d₂ = true)
    (hneck : Necklace.mk (evalDesc d₁) = Necklace.mk (evalDesc d₂)) :
    necklaceCanonKey d₁ = necklaceCanonKey d₂ := by
  obtain ⟨hsub, hhet, hhom⟩ := necklace_evalDesc_eq hneck
  unfold necklaceCanonKey
  by_cases hh : isHomog d₁.sub = true
  · have hh2 : isHomog d₂.sub = true := hsub ▸ hh
    have hnc1 : d₁.sub ≠ .CBC := by intro hc; rw [hc] at hh; revert hh; decide
    have hnc2 : d₂.sub ≠ .CBC := by intro hc; rw [hc] at hh2; revert hh2; decide
    have hs1 : d₁.s₀ = 0 := by simpa [hasPivot, hnc1] using hp₁
    have hs2 : d₂.s₀ = 0 := by simpa [hasPivot, hnc2] using hp₂
    simp only [hh2, ↓reduceIte, hsub, hhom hh hs1 hs2]
  · simp only [Bool.not_eq_true] at hh
    have hpiv : (d₁.s₀ = 0 ∧ d₂.s₀ = 0) ∨ (d₁.s₁ = 0 ∧ d₂.s₁ = 0) := by
      unfold hasPivot at hp₁ hp₂
      rw [← hsub] at hp₂
      by_cases hc : d₁.sub = .CBC
      · exact Or.inr ⟨by simpa [hc] using hp₁, by simpa [hc] using hp₂⟩
      · exact Or.inl ⟨by simpa [hc] using hp₁, by simpa [hc] using hp₂⟩
    rw [hhet hh hpiv]

private def aaaIdxList : List ℕ :=
  [0, 30, 103, 3, 101, 108, 99, 106, 7, 13, 20, 11, 18, 9,
   16, 32, 27, 34, 25, 38, 41, 50, 55, 63, 68, 61, 74]

private def cccIdxList : List ℕ :=
  [372, 333, 305, 277, 359, 347, 317, 291, 374, 307, 279, 361, 379, 319,
   293, 281, 363, 337, 321, 324, 339, 326, 345, 328, 299, 285, 301]

private def bbbIdxList : List ℕ :=
  [566, 562, 558, 486, 568, 564, 560, 556, 513, 519, 515, 511, 508, 521,
   517, 464, 474, 471, 468, 524, 526, 483, 480, 536, 551, 542, 493]

private def recoverIdxNat (key : Subtype11 × ZMod 9 × Fin 27 × ZMod 9) : ℕ :=
  let (sub, s₀, k₁, s₂) := key
  let s₁ : ZMod 9 := (k₁.1 : ZMod 9)
  match sub with
  | .AAA => aaaIdxList.getD k₁.1 0
  | .CCC => cccIdxList.getD k₁.1 0
  | .BBB => bbbIdxList.getD k₁.1 0
  | .AAB =>
    let t := (jMajorCoeffInv s₁ (s₂ * 5)).1
    5 + t + countBefore aaaInsNat t
  | .BAB => 111 + (diagCoeffInv ((s₂ - 2) * 5) s₁).1
  | .BAC => 192 + (diagCoeffInv (s₁ * 8) (s₂ * 7)).1
  | .CAC =>
    let t := (jMajorCoeffInv (s₂ * 7) ((s₁ - 1) * 8)).1
    273 + t + countBefore cccInsNat t
  | .CBC => 381 + (diagCoeffInv (s₂ * 2) (s₀ * 7)).1
  | .BBC =>
    let t := (jMajorCoeffInv (s₁ * 5) ((s₂ - 4) * 2)).1
    462 + t + countBefore bbbInsNat t
  | .ABC => 570 + (diagCoeffInv (s₂ * 2) (s₁ * 5)).1
  | .AAC =>
    let t := (jMajorCoeffInv s₁ ((s₂ - 4) * 2)).1
    if t < 78 then 651 + t else if t == 78 then 2 else if t == 79 then 1 else 4

private lemma recover_seg0 :
    ∀ u : Fin 5, hasPivot (seedDescNat u.1) = true ∧
      recoverIdxNat (necklaceCanonKey (seedDescNat u.1)) = u.1 := by decide
private lemma recover_seg1 :
    ∀ u : Fin 106, hasPivot (seedDescNat (5 + u.1)) = true ∧
      recoverIdxNat (necklaceCanonKey (seedDescNat (5 + u.1))) = 5 + u.1 := by decide
private lemma recover_seg2 :
    ∀ u : Fin 81, hasPivot (seedDescNat (111 + u.1)) = true ∧
      recoverIdxNat (necklaceCanonKey (seedDescNat (111 + u.1))) = 111 + u.1 := by decide
private lemma recover_seg3 :
    ∀ u : Fin 81, hasPivot (seedDescNat (192 + u.1)) = true ∧
      recoverIdxNat (necklaceCanonKey (seedDescNat (192 + u.1))) = 192 + u.1 := by decide
private lemma recover_seg4 :
    ∀ u : Fin 108, hasPivot (seedDescNat (273 + u.1)) = true ∧
      recoverIdxNat (necklaceCanonKey (seedDescNat (273 + u.1))) = 273 + u.1 := by decide
private lemma recover_seg5 :
    ∀ u : Fin 81, hasPivot (seedDescNat (381 + u.1)) = true ∧
      recoverIdxNat (necklaceCanonKey (seedDescNat (381 + u.1))) = 381 + u.1 := by decide
private lemma recover_seg6 :
    ∀ u : Fin 108, hasPivot (seedDescNat (462 + u.1)) = true ∧
      recoverIdxNat (necklaceCanonKey (seedDescNat (462 + u.1))) = 462 + u.1 := by decide
private lemma recover_seg7 :
    ∀ u : Fin 81, hasPivot (seedDescNat (570 + u.1)) = true ∧
      recoverIdxNat (necklaceCanonKey (seedDescNat (570 + u.1))) = 570 + u.1 := by decide
private lemma recover_seg8 :
    ∀ u : Fin 78, hasPivot (seedDescNat (651 + u.1)) = true ∧
      recoverIdxNat (necklaceCanonKey (seedDescNat (651 + u.1))) = 651 + u.1 := by decide

private lemma seedDescFn_pivot_and_recover (idx : Fin 729) :
    hasPivot (seedDescFn idx) = true ∧
      recoverIdxNat (necklaceCanonKey (seedDescFn idx)) = idx.1 := by
  change hasPivot (seedDescNat idx.1) = true ∧
    recoverIdxNat (necklaceCanonKey (seedDescNat idx.1)) = idx.1
  have hn := idx.2
  rcases (by omega : idx.1 < 5 ∨ (5 ≤ idx.1 ∧ idx.1 < 111) ∨
      (111 ≤ idx.1 ∧ idx.1 < 192) ∨ (192 ≤ idx.1 ∧ idx.1 < 273) ∨
      (273 ≤ idx.1 ∧ idx.1 < 381) ∨ (381 ≤ idx.1 ∧ idx.1 < 462) ∨
      (462 ≤ idx.1 ∧ idx.1 < 570) ∨ (570 ≤ idx.1 ∧ idx.1 < 651) ∨ 651 ≤ idx.1) with
    h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · exact recover_seg0 ⟨idx.1, h0⟩
  · simpa only [Nat.add_sub_of_le h1.1] using recover_seg1 ⟨idx.1 - 5, by omega⟩
  · simpa only [Nat.add_sub_of_le h2.1] using recover_seg2 ⟨idx.1 - 111, by omega⟩
  · simpa only [Nat.add_sub_of_le h3.1] using recover_seg3 ⟨idx.1 - 192, by omega⟩
  · simpa only [Nat.add_sub_of_le h4.1] using recover_seg4 ⟨idx.1 - 273, by omega⟩
  · simpa only [Nat.add_sub_of_le h5.1] using recover_seg5 ⟨idx.1 - 381, by omega⟩
  · simpa only [Nat.add_sub_of_le h6.1] using recover_seg6 ⟨idx.1 - 462, by omega⟩
  · simpa only [Nat.add_sub_of_le h7.1] using recover_seg7 ⟨idx.1 - 570, by omega⟩
  · simpa only [Nat.add_sub_of_le h8] using recover_seg8 ⟨idx.1 - 651, by omega⟩

private def witnessIdx : Fin 9 → ℕ
  | ⟨0, _⟩ => 381 | ⟨1, _⟩ => 113 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 383 | ⟨4, _⟩ => 112
  | ⟨5, _⟩ => 2 | ⟨6, _⟩ => 382 | ⟨7, _⟩ => 111 | ⟨_, _⟩ => 1

/-- Existence of a `729`-element ternary recursive seed arrangement
`IsRecursiveSeedArrangement 3 3` encoding all `729` canonical period-`27` self-dual necklaces over
`ZMod 3`. -/
theorem exists_recursiveSeedArrangement_three_three :
    ∃ X : Fin (3 ^ (3 ^ (3 - 1) - 3)) → Fin (3 ^ (3 - 1)) → ZMod 3,
      IsRecursiveSeedArrangement 3 3 X := by
  refine ⟨ternarySeedWord, ?_⟩
  rw [isRecursiveSeedArrangement_iff]
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij hneck
    change Necklace.mk (sdsExtend 3 (seedWordOfDesc (seedDescFn i))) =
      Necklace.mk (sdsExtend 3 (seedWordOfDesc (seedDescFn j))) at hneck
    rw [sdsExtend_seedWordOfDesc, sdsExtend_seedWordOfDesc] at hneck
    obtain ⟨hpi, hri⟩ := seedDescFn_pivot_and_recover i
    obtain ⟨hpj, hrj⟩ := seedDescFn_pivot_and_recover j
    have hkey := necklaceCanonKey_eq_of_necklace_eq hpi hpj hneck
    rw [hkey, hrj] at hri
    exact hij (Fin.ext hri.symm)
  · intro i
    exact hammingDist_seedWord_of_validDescStep (seedDescFn_cyclic_validStep i)
  · ext c
    change seedWordOfDesc (seedDescFn ⟨0, by decide⟩) c = 0
    rw [seedWordOfDesc_eq_compute]
    revert c; decide
  · intro c
    change seedWordOfDesc (seedDescFn ⟨728, by decide⟩) c =
      if c.1 = 8 then ((3 - 1 : ℕ) : ZMod 3) else 0
    rw [seedWordOfDesc_eq_compute]
    revert c; decide
  · refine ⟨10, by decide, ⟨2, by decide, ?_, ?_⟩, ?_⟩
    · intro c
      change seedWordOfDesc (seedDescFn ⟨11, by decide⟩) c =
        seedWordOfDesc (seedDescFn ⟨10, by decide⟩) c + if c.1 = 8 then 2 else 0
      rw [seedWordOfDesc_eq_compute, seedWordOfDesc_eq_compute]
      revert c; decide
    · intro c
      change seedWordOfDesc (seedDescFn ⟨12, by decide⟩) c =
        seedWordOfDesc (seedDescFn ⟨11, by decide⟩) c + if c.1 = 8 then 2 else 0
      rw [seedWordOfDesc_eq_compute, seedWordOfDesc_eq_compute]
      revert c; decide
    · intro c
      have hcov :
          ∀ c : Fin 9,
            ∃ hm : witnessIdx c + 1 < 729,
              witnessIdx c ≠ 10 ∧ witnessIdx c ≠ 11 ∧
              computeSeedWord (seedDescFn ⟨witnessIdx c, Nat.lt_of_succ_lt hm⟩) c ≠
                computeSeedWord (seedDescFn ⟨witnessIdx c + 1, hm⟩) c := by
        intro c'; fin_cases c' <;> decide
      obtain ⟨hm, hne10, hne11, hdiff⟩ := hcov c
      refine ⟨witnessIdx c, hm, hne10, hne11, ?_⟩
      change seedWordOfDesc (seedDescFn ⟨witnessIdx c, Nat.lt_of_succ_lt hm⟩) c ≠
        seedWordOfDesc (seedDescFn ⟨witnessIdx c + 1, hm⟩) c
      rwa [seedWordOfDesc_eq_compute, seedWordOfDesc_eq_compute]

/-- Existence of a `729`-element initial arrangement of canonical period-`27` ternary self-dual
sequences simultaneously satisfying `IsInitialSDSArrangement 3 9 729`, `SatisfiesPropertyP1`, and
`SatisfiesPropertyP2`. -/
theorem exists_ternary_period27_seed_P1_P2 :
    ∃ S : Fin 729 → Fin (3 ^ 3) → ZMod 3,
      IsInitialSDSArrangement 3 9 729 S ∧
      SatisfiesPropertyP1 3 3 729 S ∧
      SatisfiesPropertyP2 3 3 729 S := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨X, hX⟩ := exists_recursiveSeedArrangement_three_three
  have heq : (fun i : Fin 729 ↦ sdsExtend 3 (X i)) = (fun i : Fin 729 ↦ sdsOfWord 3 3 (X i)) := by
    ext i j
    exact sdsExtend_cast_eq_sdsOfWord (by decide : 1 ≤ 3) (X i) j
  refine ⟨fun i ↦ sdsOfWord 3 3 (X i), ?_, hX.satisfiesPropertyP1, hX.satisfiesPropertyP2⟩
  rw [← heq]
  exact hX.toSDSArrangement

/-- Existence of a full-period ternary single-track Gray code of length `9` and period `3 ^ 9`. -/
theorem exists_stgc_three_nine :
    ∃ W : Fin (3 ^ 9) → Fin 9 → ZMod 3, IsFullPeriodSingleTrackGrayCode W := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨X, hX⟩ := exists_recursiveSeedArrangement_three_three
  exact hX.exists_fullPeriod_stgc

end SeedArrangement729

end Papers.arxiv_2607_13588
