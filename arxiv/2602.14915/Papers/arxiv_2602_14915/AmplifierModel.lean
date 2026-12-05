module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Jerrum, "The antiferromagnetic Ising
   model beyond line graphs", arXiv:2602.14915, https://arxiv.org/abs/2602.14915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2602_14915.Ising
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2602_14915.Combinatorics

/-!
# 3-permutation 2-star-matching model for bipartite `(2, 3)`-amplifiers

This module defines the 3-permutation 2-star-matching bipartite graph `ampGraph`, proves its
bipartiteness, degrees, edge count (`36 q = 12 k`), collision-free triple count
(`card_validAmpTriples_ge`), and the cut-violation reduction `exists_badTriple_of_cut_lt`.
-/

public section

namespace Papers.arxiv_2602_14915

/-! ### Part 1: Color maps, collision-avoiding triples, and the amplifier graph -/

section GraphDef

/-- Vertex type of the random bipartite `(2, 3)`-amplifier model of parameter `q`:
contacts `Fin (3 q)`, right parts `R₁, R₂ : Fin (6 q)`, and internal left vertices `Fin (10 q)`. -/
abbrev AmpVert (q : ℕ) :=
  Fin (3 * q) ⊕ Fin (6 * q) ⊕ Fin (6 * q) ⊕ Fin (10 * q)

/-- Embed a contact vertex into `AmpVert q`. -/
@[expose] def vC {q : ℕ} (c : Fin (3 * q)) : AmpVert q := Sum.inl c
/-- Explicit formula for the contact-vertex embedding `vC`. -/
theorem vC_eq {q : ℕ} (c : Fin (3 * q)) : vC c = Sum.inl c := rfl
/-- The contact-vertex embedding `vC` is injective. -/
theorem vC_injective {q : ℕ} : Function.Injective (vC (q := q)) := Sum.inl_injective
/-- Embed a first-layer right vertex (`R₁`) into `AmpVert q`. -/
@[expose] def vR1 {q : ℕ} (r : Fin (6 * q)) : AmpVert q := Sum.inr (Sum.inl r)
/-- Embed a second-layer right vertex (`R₂`) into `AmpVert q`. -/
@[expose] def vR2 {q : ℕ} (r : Fin (6 * q)) : AmpVert q := Sum.inr (Sum.inr (Sum.inl r))
/-- Embed an internal left vertex (`L_int`) into `AmpVert q`. -/
@[expose] def vL {q : ℕ} (u : Fin (10 * q)) : AmpVert q := Sum.inr (Sum.inr (Sum.inr u))

/-- Embed a right-side vertex (`R₁ ⊕ R₂`) into `AmpVert q`. -/
@[expose] def vR {q : ℕ} : Fin (6 * q) ⊕ Fin (6 * q) → AmpVert q
  | Sum.inl r => vR1 r
  | Sum.inr r => vR2 r

private theorem vR_injective {q : ℕ} : Function.Injective (vR (q := q)) := by
  intro a b h
  cases a <;> cases b <;>
    simp only [vR, vR1, vR2, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢ <;> exact h

/-- First color map `Fin (10 q) → R₁ ⊕ R₂`: covers `R₂` (`[0, 6q)`) and `R₁[0, 4q)`. -/
@[expose] def colorMap1 (q : ℕ) (i : Fin (10 * q)) : Fin (6 * q) ⊕ Fin (6 * q) :=
  if h : i.val < 6 * q then Sum.inr ⟨i.val, h⟩
  else Sum.inl ⟨i.val - 6 * q, by omega⟩

/-- Second color map `Fin (10 q) → R₁ ⊕ R₂`: covers `R₂` (`[0, 6q)`), `R₁[4q, 6q)`, `R₁[2q, 4q)`. -/
@[expose] def colorMap2 (q : ℕ) (i : Fin (10 * q)) : Fin (6 * q) ⊕ Fin (6 * q) :=
  if h : i.val < 6 * q then Sum.inr ⟨i.val, h⟩
  else if h2 : i.val < 8 * q then Sum.inl ⟨i.val - 2 * q, by omega⟩
  else Sum.inl ⟨i.val - 6 * q, by omega⟩

/-- Third color map `Fin (10 q) → R₁ ⊕ R₂`: covers `R₂` (`[0, 6q)`), `R₁[0, 2q)`, `R₁[4q, 6q)`. -/
@[expose] def colorMap3 (q : ℕ) (i : Fin (10 * q)) : Fin (6 * q) ⊕ Fin (6 * q) :=
  if h : i.val < 6 * q then Sum.inr ⟨i.val, h⟩
  else if h2 : i.val < 8 * q then Sum.inl ⟨i.val - 6 * q, by omega⟩
  else Sum.inl ⟨i.val - 4 * q, by omega⟩

private theorem colorMap1_inj (q : ℕ) : Function.Injective (colorMap1 q) := by
  intro x y h
  simp only [colorMap1] at h
  split_ifs at h <;> simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.mk.injEq] at h <;>
    exact Fin.ext (by omega)

private theorem colorMap2_inj (q : ℕ) : Function.Injective (colorMap2 q) := by
  intro x y h
  simp only [colorMap2] at h
  split_ifs at h <;> simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.mk.injEq] at h <;>
    exact Fin.ext (by omega)

private theorem colorMap3_inj (q : ℕ) : Function.Injective (colorMap3 q) := by
  intro x y h
  simp only [colorMap3] at h
  split_ifs at h <;> simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.mk.injEq] at h <;>
    exact Fin.ext (by omega)

/-- Involution on `Fin (10 q)` fixing `[0, 6q)` and swapping `[6q, 8q)` with `[8q, 10q)`. -/
@[expose] def ampSwapFn (q : ℕ) (i : Fin (10 * q)) : Fin (10 * q) :=
  if _ : i.val < 6 * q then i
  else if h2 : i.val < 8 * q then ⟨i.val + 2 * q, by omega⟩
  else ⟨i.val - 2 * q, by omega⟩

theorem ampSwapFn_invol (q : ℕ) (i : Fin (10 * q)) :
    ampSwapFn q (ampSwapFn q i) = i := by
  simp only [ampSwapFn]
  by_cases h1 : i.val < 6 * q
  · simp only [h1, ↓reduceDIte]
  · by_cases h2 : i.val < 8 * q
    · simp only [h1, h2, ↓reduceDIte]
      have ha : ¬ i.val + 2 * q < 6 * q := by omega
      have hb : ¬ i.val + 2 * q < 8 * q := by omega
      simp only [ha, hb, ↓reduceDIte]; apply Fin.ext; dsimp; omega
    · simp only [h1, h2, ↓reduceDIte]
      have ha : ¬ i.val - 2 * q < 6 * q := by omega
      have hb : i.val - 2 * q < 8 * q := by omega
      simp only [ha, hb, ↓reduceDIte]; apply Fin.ext; dsimp; omega

/-- The involution `ampSwapFn q` packaged as a permutation of `Fin (10 q)`. -/
@[expose] def ampSwap (q : ℕ) : Equiv.Perm (Fin (10 * q)) :=
  ⟨ampSwapFn q, ampSwapFn q, ampSwapFn_invol q, ampSwapFn_invol q⟩

/-- Fixed-point-free permutation on `Fin (10 q)` (for `q ≥ 1`) that agrees with `ampSwap` on
`[6q, 10q)` and shifts `[0, 6q)` by `+1 mod (6 q)`. -/
@[expose] def ampShiftFn (q : ℕ) (i : Fin (10 * q)) : Fin (10 * q) :=
  if h1 : i.val < 6 * q then ⟨(i.val + 1) % (6 * q), by
    have h0 : 0 < 6 * q := by omega
    exact lt_of_lt_of_le (Nat.mod_lt _ h0) (by omega)⟩
  else if h2 : i.val < 8 * q then ⟨i.val + 2 * q, by omega⟩
  else ⟨i.val - 2 * q, by omega⟩

/-- Inverse function of `ampShiftFn q`, shifting `[0, 6q)` by `-1 mod (6 q)` and swapping
`[6q, 8q)` with `[8q, 10q)`. -/
@[expose] def ampShiftInvFn (q : ℕ) (i : Fin (10 * q)) : Fin (10 * q) :=
  if h1 : i.val < 6 * q then ⟨(i.val + 6 * q - 1) % (6 * q), by
    have h0 : 0 < 6 * q := by omega
    exact lt_of_lt_of_le (Nat.mod_lt _ h0) (by omega)⟩
  else if h2 : i.val < 8 * q then ⟨i.val + 2 * q, by omega⟩
  else ⟨i.val - 2 * q, by omega⟩

/-- The fixed-point-free shift permutation `ampShiftFn q` packaged as an `Equiv.Perm`. -/
@[expose] def ampShift (q : ℕ) (hq : 1 ≤ q) : Equiv.Perm (Fin (10 * q)) where
  toFun := ampShiftFn q
  invFun := ampShiftInvFn q
  left_inv i := by
    simp only [ampShiftFn, ampShiftInvFn]
    by_cases h1 : i.val < 6 * q
    · have hm : (i.val + 1) % (6 * q) < 6 * q := Nat.mod_lt _ (by omega)
      simp only [h1, hm, ↓reduceDIte]
      apply Fin.ext; dsimp
      by_cases hlast : i.val + 1 = 6 * q
      · rw [hlast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · have hlt : i.val + 1 < 6 * q := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have heq : i.val + 1 + 6 * q - 1 = i.val + 6 * q := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
    · by_cases h2 : i.val < 8 * q
      · simp only [h1, h2, ↓reduceDIte]
        have ha : ¬ (i.val + 2 * q < 6 * q) := by omega
        have hb : ¬ (i.val + 2 * q < 8 * q) := by omega
        simp only [ha, hb, ↓reduceDIte]; apply Fin.ext; dsimp; omega
      · simp only [h1, h2, ↓reduceDIte]
        have ha : ¬ (i.val - 2 * q < 6 * q) := by omega
        have hb : i.val - 2 * q < 8 * q := by omega
        simp only [ha, hb, ↓reduceDIte]; apply Fin.ext; dsimp; omega
  right_inv i := by
    simp only [ampShiftFn, ampShiftInvFn]
    by_cases h1 : i.val < 6 * q
    · have hm : (i.val + 6 * q - 1) % (6 * q) < 6 * q := Nat.mod_lt _ (by omega)
      simp only [h1, hm, ↓reduceDIte]
      apply Fin.ext; dsimp
      by_cases hz : i.val = 0
      · have hlt : 6 * q - 1 < 6 * q := by omega
        rw [hz, Nat.zero_add, Nat.mod_eq_of_lt hlt]
        have h6 : 6 * q - 1 + 1 = 6 * q := by omega
        rw [h6, Nat.mod_self]
      · have heq : i.val + 6 * q - 1 = (i.val - 1) + 6 * q := by omega
        have hlt : i.val - 1 < 6 * q := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        have hback : i.val - 1 + 1 = i.val := by omega
        rw [hback, Nat.mod_eq_of_lt h1]
    · by_cases h2 : i.val < 8 * q
      · simp only [h1, h2, ↓reduceDIte]
        have ha : ¬ (i.val + 2 * q < 6 * q) := by omega
        have hb : ¬ (i.val + 2 * q < 8 * q) := by omega
        simp only [ha, hb, ↓reduceDIte]; apply Fin.ext; dsimp; omega
      · simp only [h1, h2, ↓reduceDIte]
        have ha : ¬ (i.val - 2 * q < 6 * q) := by omega
        have hb : i.val - 2 * q < 8 * q := by omega
        simp only [ha, hb, ↓reduceDIte]; apply Fin.ext; dsimp; omega

private theorem ampShift_ne_self {q : ℕ} (hq : 1 ≤ q) (i : Fin (10 * q)) :
    ampShift q hq i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [ampShift, Equiv.coe_fn_mk, ampShiftFn] at hv
  by_cases h1 : i.val < 6 * q
  · simp only [h1, ↓reduceDIte] at hv
    by_cases hlast : i.val + 1 = 6 * q
    · rw [hlast, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
  · by_cases h2 : i.val < 8 * q <;> simp only [h1, h2, ↓reduceDIte] at hv <;> omega

private theorem ampSwap_eq_id_or_ampShift {q : ℕ} (hq : 1 ≤ q) (i : Fin (10 * q)) :
    ampSwap q i = i ∨ ampSwap q i = ampShift q hq i := by
  by_cases h1 : i.val < 6 * q
  · left; apply Fin.ext; simp [ampSwap, ampSwapFn, h1]
  · right; apply Fin.ext; simp [ampSwap, ampSwapFn, ampShift, ampShiftFn, h1]

private theorem colorMap1_eq_colorMap2 {q : ℕ} {x y : Fin (10 * q)}
    (h : colorMap1 q x = colorMap2 q y) : x = y := by
  simp only [colorMap1, colorMap2] at h
  split_ifs at h <;> simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.mk.injEq] at h <;>
    exact Fin.ext (by omega)

private theorem colorMap1_eq_colorMap3 {q : ℕ} {x y : Fin (10 * q)}
    (h : colorMap1 q x = colorMap3 q y) : x = y := by
  simp only [colorMap1, colorMap3] at h
  split_ifs at h <;> simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.mk.injEq] at h <;>
    exact Fin.ext (by omega)

private theorem colorMap2_eq_colorMap3 {q : ℕ} {x y : Fin (10 * q)}
    (h : colorMap2 q x = colorMap3 q y) : y = ampSwap q x := by
  simp only [colorMap2, colorMap3] at h
  split_ifs at h <;> simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.mk.injEq] at h <;>
    apply Fin.ext <;> simp only [ampSwap, Equiv.coe_fn_mk, ampSwapFn] <;>
    split_ifs <;> (try dsimp only) <;> omega

private theorem vR_ne_vC {q : ℕ} (x : Fin (6 * q) ⊕ Fin (6 * q)) (c : Fin (3 * q)) :
    vR x ≠ vC c := by
  cases x <;> simp [vR, vR1, vR2, vC]

private theorem vR_ne_vL {q : ℕ} (x : Fin (6 * q) ⊕ Fin (6 * q)) (u : Fin (10 * q)) :
    vR x ≠ vL u := by
  cases x <;> simp [vR, vR1, vR2, vL]

private theorem ampBipColor_vR {q : ℕ} (x : Fin (6 * q) ⊕ Fin (6 * q)) :
    (match vR x with
      | Sum.inl _ => false
      | Sum.inr (Sum.inl _) => true
      | Sum.inr (Sum.inr (Sum.inl _)) => true
      | Sum.inr (Sum.inr (Sum.inr _)) => false) = true := by
  cases x <;> rfl

/-- A valid triple `(π₁, π₂, π₃)` avoids all collisions between the three color maps. -/
@[expose] def IsValidAmpTriple (q : ℕ) (hq : 1 ≤ q)
    (π₁ π₂ π₃ : Equiv.Perm (Fin (10 * q))) : Prop :=
  (∀ u, π₂ u ≠ π₁ u ∧ π₂ u ≠ ampShift q hq (π₁ u)) ∧
  (∀ u, π₃ u ≠ π₁ u ∧ π₃ u ≠ ampSwap q (π₂ u))

theorem card_validAmpTriples_ge {q : ℕ} (hq : 100 ≤ q) :
    (Nat.factorial (10 * q)) ^ 3 ≤
      400 * (@Finset.filter _
          (fun t : Equiv.Perm (Fin (10 * q)) × Equiv.Perm (Fin (10 * q)) ×
              Equiv.Perm (Fin (10 * q)) =>
            IsValidAmpTriple q (by omega) t.1 t.2.1 t.2.2)
          (fun _ => Classical.propDecidable _) Finset.univ).card := by
  classical
  have hq1 : 1 ≤ q := by omega
  have ha : 1000 ≤ 10 * q := by omega
  set P12 := Finset.univ.filter fun
      p : Equiv.Perm (Fin (10 * q)) × Equiv.Perm (Fin (10 * q)) =>
    ∀ u, p.2 u ≠ p.1 u ∧ p.2 u ≠ ampShift q hq1 (p.1 u)
  have hP12 : (Nat.factorial (10 * q)) ^ 2 ≤ 20 * P12.card := by
    have hsum : P12.card = ∑ π₁ : Equiv.Perm (Fin (10 * q)),
        (Finset.univ.filter fun π₂ : Equiv.Perm (Fin (10 * q)) =>
          ∀ u, π₂ u ≠ π₁ u ∧ π₂ u ≠ (ampShift q hq1 * π₁) u).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun π₁ _ => ?_
      rw [Finset.card_filter]; rfl
    rw [hsum, Finset.mul_sum]
    calc (Nat.factorial (10 * q)) ^ 2
        = ∑ _π₁ : Equiv.Perm (Fin (10 * q)), Nat.factorial (10 * q) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              smul_eq_mul, sq]
      _ ≤ _ := Finset.sum_le_sum fun π₁ _ =>
            card_avoiding_two_perms_ge ha π₁ (ampShift q hq1 * π₁) fun u =>
              (ampShift_ne_self hq1 (π₁ u)).symm
  have hsum3 : (Finset.univ.filter fun
      t : Equiv.Perm (Fin (10 * q)) × Equiv.Perm (Fin (10 * q)) ×
          Equiv.Perm (Fin (10 * q)) =>
      IsValidAmpTriple q hq1 t.1 t.2.1 t.2.2).card =
      ∑ p ∈ P12, (Finset.univ.filter fun π₃ : Equiv.Perm (Fin (10 * q)) =>
        ∀ u, π₃ u ≠ p.1 u ∧ π₃ u ≠ (ampSwap q * p.2) u).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hlhs : ∑ π₁ : Equiv.Perm (Fin (10 * q)),
        ∑ p23 : Equiv.Perm (Fin (10 * q)) × Equiv.Perm (Fin (10 * q)),
          (if IsValidAmpTriple q hq1 π₁ p23.1 p23.2 then 1 else 0) =
        ∑ p : Equiv.Perm (Fin (10 * q)) × Equiv.Perm (Fin (10 * q)),
          ∑ π₃ : Equiv.Perm (Fin (10 * q)),
            if IsValidAmpTriple q hq1 p.1 p.2 π₃ then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun π₁ _ => Fintype.sum_prod_type _
    rw [hlhs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ⟨π₁, π₂⟩ _ => ?_
    dsimp only
    split_ifs with h12
    · rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun π₃ _ => ?_
      by_cases h3 : ∀ u, π₃ u ≠ π₁ u ∧ π₃ u ≠ ampSwap q (π₂ u)
      · have hv : IsValidAmpTriple q hq1 π₁ π₂ π₃ := ⟨h12, h3⟩
        simp [hv, h3]
      · have hv : ¬ IsValidAmpTriple q hq1 π₁ π₂ π₃ := fun h => h3 h.2
        simp [hv, h3]
    · refine Finset.sum_eq_zero fun π₃ _ => ?_
      have hnot : ¬ IsValidAmpTriple q hq1 π₁ π₂ π₃ := fun h => h12 h.1
      simp [hnot]
  rw [hsum3]
  calc (Nat.factorial (10 * q)) ^ 3
      = (Nat.factorial (10 * q)) ^ 2 * Nat.factorial (10 * q) := by ring
    _ ≤ (20 * P12.card) * Nat.factorial (10 * q) := Nat.mul_le_mul_right _ hP12
    _ = 20 * ∑ _p ∈ P12, Nat.factorial (10 * q) := by simp [mul_assoc]
    _ ≤ 20 * ∑ p ∈ P12, 20 * (Finset.univ.filter fun π₃ : Equiv.Perm (Fin (10 * q)) =>
          ∀ u, π₃ u ≠ p.1 u ∧ π₃ u ≠ (ampSwap q * p.2) u).card := by
        refine Nat.mul_le_mul_left 20 (Finset.sum_le_sum fun p hp => ?_)
        have hp12 := (Finset.mem_filter.1 hp).2
        refine card_avoiding_two_perms_ge ha p.1 (ampSwap q * p.2) fun u h => ?_
        have h' : ampSwap q (p.1 u) = p.2 u := by
          have := congrArg (ampSwap q) h
          simpa [ampSwap, ampSwapFn_invol] using this
        rcases ampSwap_eq_id_or_ampShift hq1 (p.1 u) with h0 | h0
        · exact (hp12 u).1 (h'.symm.trans h0)
        · exact (hp12 u).2 (h'.symm.trans h0)
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- Directed adjacency from the left side (`C ∪ L_int`) to the right side (`R₁ ∪ R₂`). -/
@[expose] def ampDirAdj (q : ℕ) (π₁ π₂ π₃ : Equiv.Perm (Fin (10 * q))) :
    AmpVert q → AmpVert q → Prop
  | Sum.inl c, Sum.inr (Sum.inl r) => r.val = 2 * c.val ∨ r.val = 2 * c.val + 1
  | Sum.inr (Sum.inr (Sum.inr u)), w =>
      w = vR (colorMap1 q (π₁ u)) ∨ w = vR (colorMap2 q (π₂ u)) ∨ w = vR (colorMap3 q (π₃ u))
  | _, _ => False

/-- Undirected bipartite `(2, 3)`-amplifier graph defined by permutation triple `(π₁, π₂, π₃)`. -/
@[expose] def ampGraph (q : ℕ) (π₁ π₂ π₃ : Equiv.Perm (Fin (10 * q))) :
    SimpleGraph (AmpVert q) where
  Adj x y := ampDirAdj q π₁ π₂ π₃ x y ∨ ampDirAdj q π₁ π₂ π₃ y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    rcases h with h | h <;> rcases x with c | r1 | r2 | u
    all_goals simp only [ampDirAdj] at h
    · rcases h with h | h | h
      · exact vR_ne_vL _ u h.symm
      · exact vR_ne_vL _ u h.symm
      · exact vR_ne_vL _ u h.symm
    · rcases h with h | h | h
      · exact vR_ne_vL _ u h.symm
      · exact vR_ne_vL _ u h.symm
      · exact vR_ne_vL _ u h.symm⟩

/-- Classical decidability of adjacency in `ampGraph`. -/
noncomputable instance instDecidableRelAmpGraphAdj (q : ℕ)
    (π₁ π₂ π₃ : Equiv.Perm (Fin (10 * q))) :
    DecidableRel (ampGraph q π₁ π₂ π₃).Adj :=
  Classical.decRel _

/-- Canonical bipartition coloring of `AmpVert q` (`false` on `C ∪ L_int`, `true` on `R₁ ∪ R₂`). -/
@[expose] def ampBipColor {q : ℕ} : AmpVert q → Bool
  | Sum.inl _ => false
  | Sum.inr (Sum.inl _) => true
  | Sum.inr (Sum.inr (Sum.inl _)) => true
  | Sum.inr (Sum.inr (Sum.inr _)) => false

theorem ampGraph_bipartite (q : ℕ) (π₁ π₂ π₃ : Equiv.Perm (Fin (10 * q))) :
    ∀ x y, (ampGraph q π₁ π₂ π₃).Adj x y → ampBipColor x ≠ ampBipColor y := by
  have hdir : ∀ x y, ampDirAdj q π₁ π₂ π₃ x y → ampBipColor x = false ∧ ampBipColor y = true := by
    intro x y h
    rcases x with c | r1 | r2 | u
    · rcases y with c' | r1' | r2' | u' <;> simp [ampDirAdj, ampBipColor] at h ⊢
    · simp [ampDirAdj] at h
    · simp [ampDirAdj] at h
    · simp only [ampDirAdj] at h
      refine ⟨rfl, ?_⟩
      rcases h with rfl | rfl | rfl <;> exact ampBipColor_vR _
  intro x y h
  rcases h with h | h
  · obtain ⟨hx, hy⟩ := hdir x y h; simp [hx, hy]
  · obtain ⟨hy, hx⟩ := hdir y x h; simp [hx, hy]

theorem ampGraph_deg_C {q : ℕ} (π₁ π₂ π₃ : Equiv.Perm (Fin (10 * q)))
    [DecidableRel (ampGraph q π₁ π₂ π₃).Adj]
    (c : Fin (3 * q)) :
    (ampGraph q π₁ π₂ π₃).degree (vC c) = 2 := by
  let w0 : AmpVert q := vR1 ⟨2 * c.val, by omega⟩
  let w1 : AmpVert q := vR1 ⟨2 * c.val + 1, by omega⟩
  have hne : w0 ≠ w1 := by
    intro h; simp only [w0, w1, vR1, Sum.inr.injEq, Sum.inl.injEq, Fin.mk.injEq] at h; omega
  have hnf : (ampGraph q π₁ π₂ π₃).neighborFinset (vC c) = {w0, w1} := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    simp only [ampGraph, vC, Finset.mem_insert, Finset.mem_singleton, w0, w1, vR1]
    rcases y with c' | r1 | r2 | u
    · simp [ampDirAdj]
    · simp only [ampDirAdj, or_false, Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]
    · simp [ampDirAdj]
    · simp only [ampDirAdj, false_or]
      constructor
      · rintro (h | h | h) <;> exact False.elim (vR_ne_vC _ c h.symm)
      · rintro (h | h) <;> simp at h
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_pair hne]

theorem ampGraph_deg_L {q : ℕ} {hq : 1 ≤ q} {π₁ π₂ π₃ : Equiv.Perm (Fin (10 * q))}
    [DecidableRel (ampGraph q π₁ π₂ π₃).Adj]
    (hvalid : IsValidAmpTriple q hq π₁ π₂ π₃) (u : Fin (10 * q)) :
    (ampGraph q π₁ π₂ π₃).degree (vL u) = 3 := by
  let w1 : AmpVert q := vR (colorMap1 q (π₁ u))
  let w2 : AmpVert q := vR (colorMap2 q (π₂ u))
  let w3 : AmpVert q := vR (colorMap3 q (π₃ u))
  have h12 : w1 ≠ w2 := fun h =>
    (hvalid.1 u).1 (colorMap1_eq_colorMap2 (vR_injective h)).symm
  have h13 : w1 ≠ w3 := fun h =>
    (hvalid.2 u).1 (colorMap1_eq_colorMap3 (vR_injective h)).symm
  have h23 : w2 ≠ w3 := fun h =>
    (hvalid.2 u).2 (colorMap2_eq_colorMap3 (vR_injective h))
  have hnf : (ampGraph q π₁ π₂ π₃).neighborFinset (vL u) = {w1, w2, w3} := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    simp only [ampGraph, vL, Finset.mem_insert, Finset.mem_singleton, w1, w2, w3]
    rcases y with c | r1 | r2 | u'
    · simp only [ampDirAdj, or_false]
    · simp [ampDirAdj]
    · simp [ampDirAdj]
    · simp only [ampDirAdj]
      constructor
      · rintro ((h | h | h) | (h | h | h))
        · exact False.elim (vR_ne_vL _ u' h.symm)
        · exact False.elim (vR_ne_vL _ u' h.symm)
        · exact False.elim (vR_ne_vL _ u' h.symm)
        · exact False.elim (vR_ne_vL _ u h.symm)
        · exact False.elim (vR_ne_vL _ u h.symm)
        · exact False.elim (vR_ne_vL _ u h.symm)
      · rintro (h | h | h) <;> exact False.elim (vR_ne_vL _ u' h.symm)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf]
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

private theorem vR_colorMap1_eq_vR1 {q : ℕ} (i : Fin (10 * q)) (r : Fin (6 * q)) :
    vR (colorMap1 q i) = vR1 r ↔ r.val < 4 * q ∧ i.val = 6 * q + r.val := by
  simp only [colorMap1, vR, vR1, vR2]
  split_ifs with h
  · simp only [Sum.inr.injEq, reduceCtorEq, false_iff]; omega
  · simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]; omega

private theorem vR_colorMap2_eq_vR1 {q : ℕ} (i : Fin (10 * q)) (r : Fin (6 * q)) :
    vR (colorMap2 q i) = vR1 r ↔
      (2 * q ≤ r.val ∧ r.val < 4 * q ∧ i.val = 6 * q + r.val) ∨
      (4 * q ≤ r.val ∧ i.val = 2 * q + r.val) := by
  simp only [colorMap2, vR, vR1, vR2]
  split_ifs with h1 h2
  · simp only [Sum.inr.injEq, reduceCtorEq, false_iff]; omega
  · simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]; omega
  · simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]; omega

private theorem vR_colorMap3_eq_vR1 {q : ℕ} (i : Fin (10 * q)) (r : Fin (6 * q)) :
    vR (colorMap3 q i) = vR1 r ↔
      (r.val < 2 * q ∧ i.val = 6 * q + r.val) ∨
      (4 * q ≤ r.val ∧ i.val = 4 * q + r.val) := by
  simp only [colorMap3, vR, vR1, vR2]
  split_ifs with h1 h2
  · simp only [Sum.inr.injEq, reduceCtorEq, false_iff]; omega
  · simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]; omega
  · simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]; omega

private theorem vR_colorMap1_eq_vR2 {q : ℕ} (i : Fin (10 * q)) (r : Fin (6 * q)) :
    vR (colorMap1 q i) = vR2 r ↔ i.val = r.val := by
  simp only [colorMap1, vR, vR1, vR2]
  split_ifs with h
  · simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]
  · simp only [Sum.inr.injEq, reduceCtorEq, false_iff]; omega

private theorem vR_colorMap2_eq_vR2 {q : ℕ} (i : Fin (10 * q)) (r : Fin (6 * q)) :
    vR (colorMap2 q i) = vR2 r ↔ i.val = r.val := by
  simp only [colorMap2, vR, vR1, vR2]
  split_ifs with h1 h2
  · simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]
  · simp only [Sum.inr.injEq, reduceCtorEq, false_iff]; omega
  · simp only [Sum.inr.injEq, reduceCtorEq, false_iff]; omega

private theorem vR_colorMap3_eq_vR2 {q : ℕ} (i : Fin (10 * q)) (r : Fin (6 * q)) :
    vR (colorMap3 q i) = vR2 r ↔ i.val = r.val := by
  simp only [colorMap3, vR, vR1, vR2]
  split_ifs with h1 h2
  · simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]
  · simp only [Sum.inr.injEq, reduceCtorEq, false_iff]; omega
  · simp only [Sum.inr.injEq, reduceCtorEq, false_iff]; omega

theorem ampGraph_deg_R1 {q : ℕ} {hq : 1 ≤ q} {π₁ π₂ π₃ : Equiv.Perm (Fin (10 * q))}
    [DecidableRel (ampGraph q π₁ π₂ π₃).Adj]
    (hvalid : IsValidAmpTriple q hq π₁ π₂ π₃) (r : Fin (6 * q)) :
    (ampGraph q π₁ π₂ π₃).degree (vR1 r) = 3 := by
  let wc : AmpVert q := vC ⟨r.val / 2, by omega⟩
  have hmem_c : ∀ c : Fin (3 * q),
      (r.val = 2 * c.val ∨ r.val = 2 * c.val + 1) ↔ c = ⟨r.val / 2, by omega⟩ := by
    intro c
    constructor
    · intro h; apply Fin.ext; dsimp; omega
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
  by_cases hr1 : r.val < 2 * q
  · let x : Fin (10 * q) := ⟨6 * q + r.val, by omega⟩
    let wl1 : AmpVert q := vL (π₁.symm x)
    let wl3 : AmpVert q := vL (π₃.symm x)
    have h13 : wl1 ≠ wl3 := by
      intro h
      simp only [wl1, wl3, vL, Sum.inr.injEq] at h
      have h1 := π₁.apply_symm_apply x
      have h3 : π₃ (π₁.symm x) = x := by rw [h, π₃.apply_symm_apply]
      exact (hvalid.2 (π₁.symm x)).1 (h3.trans h1.symm)
    have hnf : (ampGraph q π₁ π₂ π₃).neighborFinset (vR1 r) = {wc, wl1, wl3} := by
      ext y
      rw [SimpleGraph.mem_neighborFinset]
      simp only [ampGraph, vR1, Finset.mem_insert, Finset.mem_singleton, wc, wl1, wl3, vC, vL]
      rcases y with c | r1' | r2' | u
      · simpa [ampDirAdj] using hmem_c c
      · simp [ampDirAdj]
      · simp [ampDirAdj]
      · simp only [ampDirAdj, false_or, reduceCtorEq, Sum.inr.injEq]
        have h1 : vR1 r = vR (colorMap1 q (π₁ u)) ↔ u = π₁.symm x := by
          rw [eq_comm, vR_colorMap1_eq_vR1, Equiv.eq_symm_apply, Fin.ext_iff]
          dsimp [x]; omega
        have h2 : ¬ (vR1 r = vR (colorMap2 q (π₂ u))) := by
          rw [eq_comm, vR_colorMap2_eq_vR1]; omega
        have h3 : vR1 r = vR (colorMap3 q (π₃ u)) ↔ u = π₃.symm x := by
          rw [eq_comm, vR_colorMap3_eq_vR1, Equiv.eq_symm_apply, Fin.ext_iff]
          dsimp [x]; omega
        tauto
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf]
    rw [Finset.card_insert_of_notMem (by simp [wc, wl1, wl3, vC, vL]), Finset.card_pair h13]
  · by_cases hr2 : r.val < 4 * q
    · let x : Fin (10 * q) := ⟨6 * q + r.val, by omega⟩
      let wl1 : AmpVert q := vL (π₁.symm x)
      let wl2 : AmpVert q := vL (π₂.symm x)
      have h12 : wl1 ≠ wl2 := by
        intro h
        simp only [wl1, wl2, vL, Sum.inr.injEq] at h
        have h1 := π₁.apply_symm_apply x
        have h2 : π₂ (π₁.symm x) = x := by rw [h, π₂.apply_symm_apply]
        exact (hvalid.1 (π₁.symm x)).1 (h2.trans h1.symm)
      have hnf : (ampGraph q π₁ π₂ π₃).neighborFinset (vR1 r) = {wc, wl1, wl2} := by
        ext y
        rw [SimpleGraph.mem_neighborFinset]
        simp only [ampGraph, vR1, Finset.mem_insert, Finset.mem_singleton, wc, wl1, wl2, vC, vL]
        rcases y with c | r1' | r2' | u
        · simpa [ampDirAdj] using hmem_c c
        · simp [ampDirAdj]
        · simp [ampDirAdj]
        · simp only [ampDirAdj, false_or, reduceCtorEq, Sum.inr.injEq]
          have h1 : vR1 r = vR (colorMap1 q (π₁ u)) ↔ u = π₁.symm x := by
            rw [eq_comm, vR_colorMap1_eq_vR1, Equiv.eq_symm_apply, Fin.ext_iff]
            dsimp [x]; omega
          have h2 : vR1 r = vR (colorMap2 q (π₂ u)) ↔ u = π₂.symm x := by
            rw [eq_comm, vR_colorMap2_eq_vR1, Equiv.eq_symm_apply, Fin.ext_iff]
            dsimp [x]; omega
          have h3 : ¬ (vR1 r = vR (colorMap3 q (π₃ u))) := by
            rw [eq_comm, vR_colorMap3_eq_vR1]; omega
          tauto
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf]
      rw [Finset.card_insert_of_notMem (by simp [wc, wl1, wl2, vC, vL]), Finset.card_pair h12]
    · let x2 : Fin (10 * q) := ⟨2 * q + r.val, by omega⟩
      let x3 : Fin (10 * q) := ⟨4 * q + r.val, by omega⟩
      let wl2 : AmpVert q := vL (π₂.symm x2)
      let wl3 : AmpVert q := vL (π₃.symm x3)
      have h23 : wl2 ≠ wl3 := by
        intro h
        simp only [wl2, wl3, vL, Sum.inr.injEq] at h
        have h2 := π₂.apply_symm_apply x2
        have h3 : π₃ (π₂.symm x2) = x3 := by rw [h, π₃.apply_symm_apply]
        have hsw : ampSwap q x2 = x3 := by
          apply Fin.ext; simp only [ampSwap, Equiv.coe_fn_mk, ampSwapFn, x2, x3]
          split_ifs <;> dsimp <;> omega
        exact (hvalid.2 (π₂.symm x2)).2 (by rw [h3, h2, hsw])
      have hnf : (ampGraph q π₁ π₂ π₃).neighborFinset (vR1 r) = {wc, wl2, wl3} := by
        ext y
        rw [SimpleGraph.mem_neighborFinset]
        simp only [ampGraph, vR1, Finset.mem_insert, Finset.mem_singleton, wc, wl2, wl3, vC, vL]
        rcases y with c | r1' | r2' | u
        · simpa [ampDirAdj] using hmem_c c
        · simp [ampDirAdj]
        · simp [ampDirAdj]
        · simp only [ampDirAdj, false_or, reduceCtorEq, Sum.inr.injEq]
          have h1 : ¬ (vR1 r = vR (colorMap1 q (π₁ u))) := by
            rw [eq_comm, vR_colorMap1_eq_vR1]; omega
          have h2 : vR1 r = vR (colorMap2 q (π₂ u)) ↔ u = π₂.symm x2 := by
            rw [eq_comm, vR_colorMap2_eq_vR1, Equiv.eq_symm_apply, Fin.ext_iff]
            dsimp [x2]; omega
          have h3 : vR1 r = vR (colorMap3 q (π₃ u)) ↔ u = π₃.symm x3 := by
            rw [eq_comm, vR_colorMap3_eq_vR1, Equiv.eq_symm_apply, Fin.ext_iff]
            dsimp [x3]; omega
          tauto
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf]
      rw [Finset.card_insert_of_notMem (by simp [wc, wl2, wl3, vC, vL]), Finset.card_pair h23]

theorem ampGraph_deg_R2 {q : ℕ} {hq : 1 ≤ q} {π₁ π₂ π₃ : Equiv.Perm (Fin (10 * q))}
    [DecidableRel (ampGraph q π₁ π₂ π₃).Adj]
    (hvalid : IsValidAmpTriple q hq π₁ π₂ π₃) (r : Fin (6 * q)) :
    (ampGraph q π₁ π₂ π₃).degree (vR2 r) = 3 := by
  let x : Fin (10 * q) := ⟨r.val, by omega⟩
  let wl1 : AmpVert q := vL (π₁.symm x)
  let wl2 : AmpVert q := vL (π₂.symm x)
  let wl3 : AmpVert q := vL (π₃.symm x)
  have h12 : wl1 ≠ wl2 := by
    intro h; simp only [wl1, wl2, vL, Sum.inr.injEq] at h
    have h1 := π₁.apply_symm_apply x
    have h2 : π₂ (π₁.symm x) = x := by rw [h, π₂.apply_symm_apply]
    exact (hvalid.1 (π₁.symm x)).1 (h2.trans h1.symm)
  have h13 : wl1 ≠ wl3 := by
    intro h; simp only [wl1, wl3, vL, Sum.inr.injEq] at h
    have h1 := π₁.apply_symm_apply x
    have h3 : π₃ (π₁.symm x) = x := by rw [h, π₃.apply_symm_apply]
    exact (hvalid.2 (π₁.symm x)).1 (h3.trans h1.symm)
  have h23 : wl2 ≠ wl3 := by
    intro h; simp only [wl2, wl3, vL, Sum.inr.injEq] at h
    have h2 := π₂.apply_symm_apply x
    have h3 : π₃ (π₂.symm x) = x := by rw [h, π₃.apply_symm_apply]
    have hsw : ampSwap q x = x := by
      apply Fin.ext; simp [ampSwap, ampSwapFn, x]
    exact (hvalid.2 (π₂.symm x)).2 (by rw [h3, h2, hsw])
  have hnf : (ampGraph q π₁ π₂ π₃).neighborFinset (vR2 r) = {wl1, wl2, wl3} := by
    ext y
    rw [SimpleGraph.mem_neighborFinset]
    simp only [ampGraph, vR2, Finset.mem_insert, Finset.mem_singleton, wl1, wl2, wl3, vL]
    rcases y with c | r1' | r2' | u
    · simp [ampDirAdj]
    · simp [ampDirAdj]
    · simp [ampDirAdj]
    · simp only [ampDirAdj, false_or, Sum.inr.injEq]
      have h1 : vR2 r = vR (colorMap1 q (π₁ u)) ↔ u = π₁.symm x := by
        rw [eq_comm, vR_colorMap1_eq_vR2, Equiv.eq_symm_apply, Fin.ext_iff]
      have h2 : vR2 r = vR (colorMap2 q (π₂ u)) ↔ u = π₂.symm x := by
        rw [eq_comm, vR_colorMap2_eq_vR2, Equiv.eq_symm_apply, Fin.ext_iff]
      have h3 : vR2 r = vR (colorMap3 q (π₃ u)) ↔ u = π₃.symm x := by
        rw [eq_comm, vR_colorMap3_eq_vR2, Equiv.eq_symm_apply, Fin.ext_iff]
      tauto
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf]
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

theorem ampGraph_card_edges {q : ℕ} {hq : 1 ≤ q} {π₁ π₂ π₃ : Equiv.Perm (Fin (10 * q))}
    [DecidableRel (ampGraph q π₁ π₂ π₃).Adj]
    (hvalid : IsValidAmpTriple q hq π₁ π₂ π₃) :
    (ampGraph q π₁ π₂ π₃).edgeFinset.card = 36 * q := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (ampGraph q π₁ π₂ π₃)
  have hdeg : ∑ v : AmpVert q, (ampGraph q π₁ π₂ π₃).degree v = 72 * q := by
    simp only [Fintype.sum_sum_type]
    have hC : ∑ c : Fin (3 * q), (ampGraph q π₁ π₂ π₃).degree (vC c) = 6 * q := by
      simp [ampGraph_deg_C]; ring
    have hR1 : ∑ r : Fin (6 * q), (ampGraph q π₁ π₂ π₃).degree (vR1 r) = 18 * q := by
      simp [ampGraph_deg_R1 hvalid]; ring
    have hR2 : ∑ r : Fin (6 * q), (ampGraph q π₁ π₂ π₃).degree (vR2 r) = 18 * q := by
      simp [ampGraph_deg_R2 hvalid]; ring
    have hL : ∑ u : Fin (10 * q), (ampGraph q π₁ π₂ π₃).degree (vL u) = 30 * q := by
      simp [ampGraph_deg_L hvalid]; ring
    change (∑ c : Fin (3 * q), (ampGraph q π₁ π₂ π₃).degree (vC c)) +
      ((∑ r : Fin (6 * q), (ampGraph q π₁ π₂ π₃).degree (vR1 r)) +
        ((∑ r : Fin (6 * q), (ampGraph q π₁ π₂ π₃).degree (vR2 r)) +
          ∑ u : Fin (10 * q), (ampGraph q π₁ π₂ π₃).degree (vL u))) = 72 * q
    omega
  omega

end GraphDef

/-! ### Part 2: Exact cut decomposition and `Fin 7` contact-state encoding -/

section CutDecomp

/-- The 7 contact-plus-private-neighbor states with no isolated `C`-vertices (`s₀ = 0`):
- `0`: `c ∉ S`, neither private neighbor in `S`
- `1`: `c ∉ S`, `r_{2c} ∈ S`, `r_{2c+1} ∉ S`
- `2`: `c ∉ S`, `r_{2c} ∉ S`, `r_{2c+1} ∈ S`
- `3`: `c ∉ S`, both `r_{2c}, r_{2c+1} ∈ S`
- `4`: `c ∈ S`, `r_{2c} ∈ S`, `r_{2c+1} ∉ S`
- `5`: `c ∈ S`, `r_{2c} ∉ S`, `r_{2c+1} ∈ S`
- `6`: `c ∈ S`, both `r_{2c}, r_{2c+1} ∈ S` -/
@[expose] def stInC : Fin 7 → Bool
  | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => true
  | _ => false

/-- Characterization of `stInC` on `Fin 7`. -/
theorem stInC_eq (x : Fin 7) :
    stInC x = decide (x.val = 4 ∨ x.val = 5 ∨ x.val = 6) := by
  fin_cases x <;> rfl

/-- Indicator for whether the first `R₁`-neighbor `r_{2c}` belongs to `S` in local state `Fin 7`. -/
@[expose] def stInR0 : Fin 7 → Bool
  | ⟨1, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨6, _⟩ => true
  | _ => false

/-- Characterization of `stInR0` on `Fin 7`. -/
theorem stInR0_eq (x : Fin 7) :
    stInR0 x = decide (x.val = 1 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 6) := by
  fin_cases x <;> rfl

/-- Indicator for whether the second `R₁`-neighbor `r_{2c+1}` belongs to `S` in local state. -/
@[expose] def stInR1 : Fin 7 → Bool
  | ⟨2, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => true
  | _ => false

/-- Characterization of `stInR1` on `Fin 7`. -/
theorem stInR1_eq (x : Fin 7) :
    stInR1 x = decide (x.val = 2 ∨ x.val = 3 ∨ x.val = 5 ∨ x.val = 6) := by
  fin_cases x <;> rfl

/-- Local cut-deficit penalty associated with each contact-neighborhood state `Fin 7`. -/
@[expose] def stPen : Fin 7 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 6
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 3

/-- Number of half-edges entering `L_int` from the `R₁`-neighbors of a contact in state `Fin 7`. -/
@[expose] def stHR : Fin 7 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 4

private def stCutCR : Fin 7 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 0

private theorem st_arith (st : Fin 7) :
    stCutCR st + stHR st = (if stInC st then 1 else 0) + stPen st := by
  fin_cases st <;> decide

/-- Membership of an `R₁` vertex in `S` determined by the local contact states `cs`. -/
@[expose] def cfgR1Mem {q : ℕ} (cs : Fin (3 * q) → Fin 7) (r : Fin (6 * q)) : Bool :=
  if r.val % 2 = 0 then stInR0 (cs ⟨r.val / 2, by omega⟩)
  else stInR1 (cs ⟨r.val / 2, by omega⟩)

/-- Explicit formula for `cfgR1Mem`. -/
theorem cfgR1Mem_eq {q : ℕ} (cs : Fin (3 * q) → Fin 7) (r : Fin (6 * q)) :
    cfgR1Mem cs r =
      if r.val % 2 = 0 then stInR0 (cs ⟨r.val / 2, by omega⟩)
      else stInR1 (cs ⟨r.val / 2, by omega⟩) := rfl

/-- Membership of a right-side vertex (`R₁ ⊕ R₂`) in `S` from contact states `cs` and `sR2`. -/
@[expose] def cfgRMem {q : ℕ} (cs : Fin (3 * q) → Fin 7) (sR2 : Fin (6 * q) → Bool) :
    Fin (6 * q) ⊕ Fin (6 * q) → Bool
  | Sum.inl r => cfgR1Mem cs r
  | Sum.inr r => sR2 r

/-- Subset of `Fin (10 q)` mapped by color map `f` into the marked right-side vertices of `S`. -/
@[expose] def colorSet {q : ℕ} (f : Fin (10 * q) → Fin (6 * q) ⊕ Fin (6 * q))
    (cs : Fin (3 * q) → Fin 7) (sR2 : Fin (6 * q) → Bool) : Finset (Fin (10 * q)) :=
  Finset.univ.filter fun x => cfgRMem cs sR2 (f x) = true

theorem card_colorSet_sum {q : ℕ} (cs : Fin (3 * q) → Fin 7) (sR2 : Fin (6 * q) → Bool) :
    (colorSet (colorMap1 q) cs sR2).card + (colorSet (colorMap2 q) cs sR2).card +
      (colorSet (colorMap3 q) cs sR2).card =
    (∑ c : Fin (3 * q), stHR (cs c)) +
      3 * (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card := by
  have h1 : ∀ j : Fin (6 * q),
      (if cfgR1Mem cs j = true then 2 else 0) =
      (if j.val < 4 * q then (if cfgR1Mem cs j = true then 1 else 0) else 0) +
      (if 2 * q ≤ j.val then (if cfgR1Mem cs j = true then 1 else 0) else 0) +
      (if j.val < 2 * q ∨ 4 * q ≤ j.val then (if cfgR1Mem cs j = true then 1 else 0) else 0) := by
    intro j; by_cases h : cfgR1Mem cs j = true <;> split_ifs <;> omega
  have hR1_sum : ∑ r : Fin (6 * q), (if cfgR1Mem cs r = true then 2 else 0) =
      ∑ c : Fin (3 * q), stHR (cs c) := by
    have hpair : ∑ r : Fin (6 * q), (if cfgR1Mem cs r = true then 2 else 0) =
        ∑ c : Fin (3 * q), ((if stInR0 (cs c) = true then 2 else 0) +
          (if stInR1 (cs c) = true then 2 else 0)) := by
      let e : Fin (3 * q) × Bool ≃ Fin (6 * q) :=
        { toFun := fun p => ⟨2 * p.1.val + if p.2 then 1 else 0, by
            cases p.2 <;> dsimp <;> omega⟩
          invFun := fun r => (⟨r.val / 2, by omega⟩, decide (r.val % 2 = 1))
          left_inv := fun ⟨c, b⟩ => by cases b <;> ext <;> simp; omega
          right_inv := fun r => by
            apply Fin.ext; dsimp
            by_cases hm : r.val % 2 = 1 <;> simp [hm] <;> omega }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Fintype.sum_bool, add_comm]
      have h0 : cfgR1Mem cs (e (c, false)) = stInR0 (cs c) := by
        simp [e, cfgR1Mem]
      have h1' : cfgR1Mem cs (e (c, true)) = stInR1 (cs c) := by
        have hdiv : (2 * c.val + 1) / 2 = c.val := by omega
        simp [e, cfgR1Mem, hdiv]
      rw [h0, h1']
    rw [hpair]
    refine Finset.sum_congr rfl fun c _ => ?_
    generalize cs c = s; fin_cases s <;> decide
  have hR2_part :
      (∑ x : Fin (10 * q),
        if h : x.val < 6 * q then (if sR2 ⟨x.val, h⟩ = true then 1 else 0) else 0) =
      ∑ r : Fin (6 * q), if sR2 r = true then 1 else 0 := by
    refine Finset.sum_bij_ne_zero (fun x _ hx => ⟨x.val, by
        by_contra hc; simp [hc] at hx⟩)
      (by intro _ _ _; exact Finset.mem_univ _)
      (by intro a _ _ b _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h))
      (by intro r _ hr
          refine ⟨⟨r.val, by omega⟩, Finset.mem_univ _, ?_, by apply Fin.ext; rfl⟩
          have hlt : r.val < 6 * q := r.isLt
          simp only [hlt, ↓reduceDIte]
          exact hr)
      (by intro x _ hx
          have hx' : x.val < 6 * q := by by_contra hc; simp [hc] at hx
          simp [hx'])
  have hC1 : (colorSet (colorMap1 q) cs sR2).card =
      (∑ r : Fin (6 * q), if sR2 r = true then 1 else 0) +
      (∑ r : Fin (6 * q),
        if r.val < 4 * q then (if cfgR1Mem cs r = true then 1 else 0) else 0) := by
    rw [colorSet, Finset.card_filter]
    have hsplit : ∑ x : Fin (10 * q), (if cfgRMem cs sR2 (colorMap1 q x) = true then 1 else 0) =
        (∑ x : Fin (10 * q),
          if h : x.val < 6 * q then (if sR2 ⟨x.val, h⟩ = true then 1 else 0) else 0) +
        (∑ x : Fin (10 * q), if h : ¬ x.val < 6 * q then
          (if cfgR1Mem cs ⟨x.val - 6 * q, by omega⟩ = true then 1 else 0) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : x.val < 6 * q <;> simp [colorMap1, cfgRMem, h]
    rw [hsplit, hR2_part]
    congr 1
    refine Finset.sum_bij_ne_zero (fun x _ _ => ⟨x.val - 6 * q, by omega⟩)
      (by intro _ _ _; exact Finset.mem_univ _)
      (by intro a _ ha b _ hb h
          have ha' : ¬ a.val < 6 * q := by by_contra hc; simp [hc] at ha
          have hb' : ¬ b.val < 6 * q := by by_contra hc; simp [hc] at hb
          have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
      (by intro r _ hr
          have hr4 : r.val < 4 * q := by by_contra hc; simp [hc] at hr
          refine ⟨⟨r.val + 6 * q, by omega⟩, Finset.mem_univ _, ?_, ?_⟩
          · have hge : ¬ r.val + 6 * q < 6 * q := by omega
            simp only [hge, Nat.add_sub_cancel]
            simpa [hr4] using hr
          · apply Fin.ext; dsimp; omega)
      (by intro x _ hx
          have hx' : ¬ x.val < 6 * q := by by_contra hc; simp [hc] at hx
          have hlt : x.val - 6 * q < 4 * q := by omega
          simp [hx', hlt])
  have hC2 : (colorSet (colorMap2 q) cs sR2).card =
      (∑ r : Fin (6 * q), if sR2 r = true then 1 else 0) +
      (∑ r : Fin (6 * q),
        if 2 * q ≤ r.val then (if cfgR1Mem cs r = true then 1 else 0) else 0) := by
    rw [colorSet, Finset.card_filter]
    have hsplit : ∑ x : Fin (10 * q), (if cfgRMem cs sR2 (colorMap2 q x) = true then 1 else 0) =
        (∑ x : Fin (10 * q),
          if h : x.val < 6 * q then (if sR2 ⟨x.val, h⟩ = true then 1 else 0) else 0) +
        (∑ x : Fin (10 * q), if h : ¬ x.val < 6 * q then
          (if cfgR1Mem cs ⟨if x.val < 8 * q then x.val - 2 * q else x.val - 6 * q,
            by split_ifs <;> omega⟩ = true then 1 else 0) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : x.val < 6 * q
      · simp [colorMap2, cfgRMem, h1]
      · by_cases h2 : x.val < 8 * q <;> simp [colorMap2, cfgRMem, h1, h2]
    rw [hsplit, hR2_part]
    congr 1
    refine Finset.sum_bij_ne_zero
      (fun x _ _ => ⟨if x.val < 8 * q then x.val - 2 * q else x.val - 6 * q,
        by split_ifs <;> omega⟩)
      (by intro _ _ _; exact Finset.mem_univ _)
      (by intro a _ ha b _ hb h
          have ha' : ¬ a.val < 6 * q := by by_contra hc; simp [hc] at ha
          have hb' : ¬ b.val < 6 * q := by by_contra hc; simp [hc] at hb
          have hv := congrArg Fin.val h; dsimp at hv
          split_ifs at hv <;> exact Fin.ext (by omega))
      (by intro r _ hr
          have hr2 : 2 * q ≤ r.val := by by_contra hc; simp [hc] at hr
          by_cases hr4 : r.val < 4 * q
          · refine ⟨⟨r.val + 6 * q, by omega⟩, Finset.mem_univ _, ?_, ?_⟩
            · have h1 : ¬ r.val + 6 * q < 6 * q := by omega
              have h2 : ¬ r.val + 6 * q < 8 * q := by omega
              simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel]
              simpa [hr2] using hr
            · apply Fin.ext; dsimp
              have h2 : ¬ r.val + 6 * q < 8 * q := by omega
              simp [h2]
          · refine ⟨⟨r.val + 2 * q, by omega⟩, Finset.mem_univ _, ?_, ?_⟩
            · have h1 : ¬ r.val + 2 * q < 6 * q := by omega
              have h2 : r.val + 2 * q < 8 * q := by omega
              simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel]
              simpa [hr2] using hr
            · apply Fin.ext; dsimp
              have h2 : r.val + 2 * q < 8 * q := by omega
              simp [h2])
      (by intro x _ hx
          have hx' : ¬ x.val < 6 * q := by by_contra hc; simp [hc] at hx
          have hge : 2 * q ≤ (if x.val < 8 * q then x.val - 2 * q else x.val - 6 * q) := by
            split_ifs <;> omega
          simp [hx', hge])
  have hC3 : (colorSet (colorMap3 q) cs sR2).card =
      (∑ r : Fin (6 * q), if sR2 r = true then 1 else 0) +
      (∑ r : Fin (6 * q), if r.val < 2 * q ∨ 4 * q ≤ r.val then
        (if cfgR1Mem cs r = true then 1 else 0) else 0) := by
    rw [colorSet, Finset.card_filter]
    have hsplit : ∑ x : Fin (10 * q), (if cfgRMem cs sR2 (colorMap3 q x) = true then 1 else 0) =
        (∑ x : Fin (10 * q),
          if h : x.val < 6 * q then (if sR2 ⟨x.val, h⟩ = true then 1 else 0) else 0) +
        (∑ x : Fin (10 * q), if h : ¬ x.val < 6 * q then
          (if cfgR1Mem cs ⟨if x.val < 8 * q then x.val - 6 * q else x.val - 4 * q,
            by split_ifs <;> omega⟩ = true then 1 else 0) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : x.val < 6 * q
      · simp [colorMap3, cfgRMem, h1]
      · by_cases h2 : x.val < 8 * q <;> simp [colorMap3, cfgRMem, h1, h2]
    rw [hsplit, hR2_part]
    congr 1
    refine Finset.sum_bij_ne_zero
      (fun x _ _ => ⟨if x.val < 8 * q then x.val - 6 * q else x.val - 4 * q,
        by split_ifs <;> omega⟩)
      (by intro _ _ _; exact Finset.mem_univ _)
      (by intro a _ ha b _ hb h
          have ha' : ¬ a.val < 6 * q := by by_contra hc; simp [hc] at ha
          have hb' : ¬ b.val < 6 * q := by by_contra hc; simp [hc] at hb
          have hv := congrArg Fin.val h; dsimp at hv
          split_ifs at hv <;> exact Fin.ext (by omega))
      (by intro r _ hr
          have hrp : r.val < 2 * q ∨ 4 * q ≤ r.val := by by_contra hc; simp [hc] at hr
          rcases hrp with hr2 | hr4
          · refine ⟨⟨r.val + 6 * q, by omega⟩, Finset.mem_univ _, ?_, ?_⟩
            · have h1 : ¬ r.val + 6 * q < 6 * q := by omega
              have h2 : r.val + 6 * q < 8 * q := by omega
              simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel]
              simpa [hr2] using hr
            · apply Fin.ext; dsimp
              have h2 : r.val + 6 * q < 8 * q := by omega
              simp [h2]
          · refine ⟨⟨r.val + 4 * q, by omega⟩, Finset.mem_univ _, ?_, ?_⟩
            · have h1 : ¬ r.val + 4 * q < 6 * q := by omega
              have h2 : ¬ r.val + 4 * q < 8 * q := by omega
              simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel]
              simpa [hr4] using hr
            · apply Fin.ext; dsimp
              have h2 : ¬ r.val + 4 * q < 8 * q := by omega
              simp [h2])
      (by intro x _ hx
          have hx' : ¬ x.val < 6 * q := by by_contra hc; simp [hc] at hx
          have hp : (if x.val < 8 * q then x.val - 6 * q else x.val - 4 * q) < 2 * q ∨
              4 * q ≤ (if x.val < 8 * q then x.val - 6 * q else x.val - 4 * q) := by
            split_ifs <;> omega
          simp [hx', hp])
  rw [hC1, hC2, hC3, Finset.card_filter]
  have hsum_R1 :
      (∑ r : Fin (6 * q), if r.val < 4 * q then (if cfgR1Mem cs r = true then 1 else 0) else 0) +
      (∑ r : Fin (6 * q), if 2 * q ≤ r.val then (if cfgR1Mem cs r = true then 1 else 0) else 0) +
      (∑ r : Fin (6 * q), if r.val < 2 * q ∨ 4 * q ≤ r.val then
        (if cfgR1Mem cs r = true then 1 else 0) else 0) =
      ∑ c : Fin (3 * q), stHR (cs c) := by
    rw [← hR1_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => (h1 r).symm
  omega

/-- A triple `(π₁, π₂, π₃)` is bad if some valid `s₀ = 0` configuration `(cs, sR2, L)` with
`1 ≤ |S ∩ C| ≤ (3 q) / 2` satisfies the cut-violation inequality. -/
@[expose] def IsBadTriple (q : ℕ) (π₁ π₂ π₃ : Equiv.Perm (Fin (10 * q))) : Prop :=
  ∃ (cs : Fin (3 * q) → Fin 7) (sR2 : Fin (6 * q) → Bool) (L : Finset (Fin (10 * q))),
    let cCnt := ∑ c : Fin (3 * q), if stInC (cs c) then 1 else 0
    let r2Cnt := (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card
    let e1 := (L.filter fun u => π₁ u ∈ colorSet (colorMap1 q) cs sR2).card
    let e2 := (L.filter fun u => π₂ u ∈ colorSet (colorMap2 q) cs sR2).card
    let e3 := (L.filter fun u => π₃ u ∈ colorSet (colorMap3 q) cs sR2).card
    1 ≤ cCnt ∧ 2 * cCnt ≤ 3 * q ∧
    (∑ c : Fin (3 * q), stPen (cs c)) + 3 * r2Cnt + 3 * L.card + 1 ≤ 2 * (e1 + e2 + e3)

theorem exists_badTriple_of_cut_lt {q : ℕ} {hq : 1 ≤ q}
    {π₁ π₂ π₃ : Equiv.Perm (Fin (10 * q))}
    [DecidableRel (ampGraph q π₁ π₂ π₃).Adj]
    (hvalid : IsValidAmpTriple q hq π₁ π₂ π₃)
    {σ : AmpVert q → Bool}
    (hbad : cutSize (ampGraph q π₁ π₂ π₃) σ <
      min ((Finset.univ.filter fun c : Fin (3 * q) => σ (vC c) = true).card)
          ((Finset.univ.filter fun c : Fin (3 * q) => σ (vC c) = false).card)) :
    IsBadTriple q π₁ π₂ π₃ := by
  classical
  -- Step 1: orient `σ` so that at most `(3 q) / 2` contacts have color `true`.
  have hflip : ∀ τ : AmpVert q → Bool,
      cutSize (ampGraph q π₁ π₂ π₃) (fun v => !τ v) = cutSize (ampGraph q π₁ π₂ π₃) τ :=
    fun τ => cutSize_comp_not (ampGraph q π₁ π₂ π₃) τ
  let τ : AmpVert q → Bool :=
    if (Finset.univ.filter fun c : Fin (3 * q) => σ (vC c) = true).card ≤
       (Finset.univ.filter fun c : Fin (3 * q) => σ (vC c) = false).card
    then σ else fun v => !σ v
  have hτ_le : 2 * (Finset.univ.filter fun c : Fin (3 * q) => τ (vC c) = true).card ≤ 3 * q := by
    have htot : (Finset.univ.filter fun c : Fin (3 * q) => σ (vC c) = true).card +
        (Finset.univ.filter fun c : Fin (3 * q) => σ (vC c) = false).card = 3 * q := by
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      have : ∀ c : Fin (3 * q), (if σ (vC c) = true then 1 else 0) +
          (if σ (vC c) = false then 1 else 0) = 1 := fun c => by cases σ (vC c) <;> rfl
      simp [this]
    dsimp only [τ]
    split_ifs with hle
    · omega
    · have hcard : (Finset.univ.filter fun c : Fin (3 * q) => (!σ (vC c)) = true).card =
          (Finset.univ.filter fun c : Fin (3 * q) => σ (vC c) = false).card := by
        refine congrArg Finset.card ?_; ext c; simp
      rw [hcard]; omega
  have hτ_bad : cutSize (ampGraph q π₁ π₂ π₃) τ <
      (Finset.univ.filter fun c : Fin (3 * q) => τ (vC c) = true).card := by
    dsimp only [τ]
    split_ifs with hle
    · exact lt_of_lt_of_le hbad (min_le_left _ _)
    · rw [hflip]
      have hcard : (Finset.univ.filter fun c : Fin (3 * q) => (!σ (vC c)) = true).card =
          (Finset.univ.filter fun c : Fin (3 * q) => σ (vC c) = false).card := by
        refine congrArg Finset.card ?_; ext c; simp
      rw [hcard]
      exact lt_of_lt_of_le hbad (min_le_right _ _)
  -- Step 2: drop isolated `C`-vertices (`s₀ = 0`) to define `cs : Fin (3 q) → Fin 7`.
  let cs : Fin (3 * q) → Fin 7 := fun c =>
    let b0 := τ (vR1 ⟨2 * c.val, by omega⟩)
    let b1 := τ (vR1 ⟨2 * c.val + 1, by omega⟩)
    if τ (vC c) then
      match b0, b1 with
      | false, false => ⟨0, by omega⟩
      | true, false => ⟨4, by omega⟩
      | false, true => ⟨5, by omega⟩
      | true, true => ⟨6, by omega⟩
    else
      match b0, b1 with
      | false, false => ⟨0, by omega⟩
      | true, false => ⟨1, by omega⟩
      | false, true => ⟨2, by omega⟩
      | true, true => ⟨3, by omega⟩
  let sR2 : Fin (6 * q) → Bool := fun r => τ (vR2 r)
  let L : Finset (Fin (10 * q)) := Finset.univ.filter fun u => τ (vL u) = true
  -- Step 3: decompose `cutSize` into the 4 disjoint edge families.
  -- First note `cfgR1Mem cs r = τ (vR1 r)`.
  have hR1_eq : ∀ r : Fin (6 * q), cfgR1Mem cs r = τ (vR1 r) := by
    intro r
    dsimp only [cfgR1Mem, cs]
    by_cases hev : r.val % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hr0 : (⟨2 * (r.val / 2), by omega⟩ : Fin (6 * q)) = r := Fin.ext (by dsimp; omega)
      rw [hr0]
      cases τ (vC ⟨r.val / 2, by omega⟩) <;> cases τ (vR1 r) <;>
        cases τ (vR1 ⟨2 * (r.val / 2) + 1, by omega⟩) <;> rfl
    · simp only [hev, ↓reduceIte]
      have hr1 : (⟨2 * (r.val / 2) + 1, by omega⟩ : Fin (6 * q)) = r := Fin.ext (by dsimp; omega)
      rw [hr1]
      cases τ (vC ⟨r.val / 2, by omega⟩) <;>
        cases τ (vR1 ⟨2 * (r.val / 2), by omega⟩) <;> cases τ (vR1 r) <;> rfl
  have hR_eq : ∀ x : Fin (6 * q) ⊕ Fin (6 * q), cfgRMem cs sR2 x = τ (vR x) := by
    rintro (r | r)
    · exact hR1_eq r
    · rfl
  -- Count cut edges via the explicit 4-family decomposition of `(ampGraph q π₁ π₂ π₃).edgeFinset`.
  let G := ampGraph q π₁ π₂ π₃
  let cutE := G.edgeFinset.filter fun e => Sym2.lift ⟨fun u v => τ u ≠ τ v, fun _ _ => by grind⟩ e
  -- Family 0: edges between `C` and `R₁` (`Fin (3 q) × Bool`)
  let emb0 : Fin (3 * q) × Bool → Sym2 (AmpVert q) :=
    fun p => s(vC p.1, vR1 ⟨2 * p.1.val + if p.2 then 1 else 0, by cases p.2 <;> dsimp <;> omega⟩)
  -- Families 1, 2, 3: edges of color `1, 2, 3` (`Fin (10 q)`)
  let emb1 : Fin (10 * q) → Sym2 (AmpVert q) := fun u => s(vL u, vR (colorMap1 q (π₁ u)))
  let emb2 : Fin (10 * q) → Sym2 (AmpVert q) := fun u => s(vL u, vR (colorMap2 q (π₂ u)))
  let emb3 : Fin (10 * q) → Sym2 (AmpVert q) := fun u => s(vL u, vR (colorMap3 q (π₃ u)))
  let S0 : Finset (Sym2 (AmpVert q)) :=
    (Finset.univ.filter fun p : Fin (3 * q) × Bool =>
      τ (vC p.1) ≠ τ (vR1 ⟨2 * p.1.val + if p.2 then 1 else 0,
        by cases p.2 <;> dsimp <;> omega⟩)).image emb0
  let S1 : Finset (Sym2 (AmpVert q)) :=
    (Finset.univ.filter fun u : Fin (10 * q) =>
      τ (vL u) ≠ τ (vR (colorMap1 q (π₁ u)))).image emb1
  let S2 : Finset (Sym2 (AmpVert q)) :=
    (Finset.univ.filter fun u : Fin (10 * q) =>
      τ (vL u) ≠ τ (vR (colorMap2 q (π₂ u)))).image emb2
  let S3 : Finset (Sym2 (AmpVert q)) :=
    (Finset.univ.filter fun u : Fin (10 * q) =>
      τ (vL u) ≠ τ (vR (colorMap3 q (π₃ u)))).image emb3
  have hS0_sub : S0 ⊆ cutE := by
    intro e he
    rcases Finset.mem_image.1 he with ⟨⟨c, b⟩, hcb, rfl⟩
    have hne := (Finset.mem_filter.1 hcb).2
    refine Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 ?_, by simpa [emb0] using hne⟩
    left; cases b <;> simp [ampDirAdj, vC, vR1]
  have hS1_sub : S1 ⊆ cutE := by
    intro e he
    rcases Finset.mem_image.1 he with ⟨u, hu, rfl⟩
    refine Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 (Or.inl ?_),
      by simpa [emb1] using (Finset.mem_filter.1 hu).2⟩
    left; rfl
  have hS2_sub : S2 ⊆ cutE := by
    intro e he
    rcases Finset.mem_image.1 he with ⟨u, hu, rfl⟩
    refine Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 (Or.inl ?_),
      by simpa [emb2] using (Finset.mem_filter.1 hu).2⟩
    right; left; rfl
  have hS3_sub : S3 ⊆ cutE := by
    intro e he
    rcases Finset.mem_image.1 he with ⟨u, hu, rfl⟩
    refine Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 (Or.inl ?_),
      by simpa [emb3] using (Finset.mem_filter.1 hu).2⟩
    right; right; rfl
  -- Pairwise disjointness of `S0, S1, S2, S3` (from `IsValidAmpTriple`)
  have hdisj01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro e h0 h1
    rcases Finset.mem_image.1 h0 with ⟨p, _, rfl⟩
    rcases Finset.mem_image.1 h1 with ⟨u, _, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [vC, vL, vR1] at h
  have hdisj02 : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]; intro e h0 h2
    rcases Finset.mem_image.1 h0 with ⟨p, _, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨u, _, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [vC, vL, vR1] at h
  have hdisj03 : Disjoint S0 S3 := by
    rw [Finset.disjoint_left]; intro e h0 h3
    rcases Finset.mem_image.1 h0 with ⟨p, _, rfl⟩
    rcases Finset.mem_image.1 h3 with ⟨u, _, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [vC, vL, vR1] at h
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_image.1 h1 with ⟨u1, _, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨u2, _, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hL, hR⟩ | ⟨h, _⟩
    · have hu : u1 = u2 := by simpa [vL] using hL.symm
      subst hu
      exact (hvalid.1 u1).1 (colorMap1_eq_colorMap2 (vR_injective hR.symm)).symm
    · exact vR_ne_vL _ u2 h.symm
  have hdisj13 : Disjoint S1 S3 := by
    rw [Finset.disjoint_left]; intro e h1 h3
    rcases Finset.mem_image.1 h1 with ⟨u1, _, rfl⟩
    rcases Finset.mem_image.1 h3 with ⟨u3, _, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hL, hR⟩ | ⟨h, _⟩
    · have hu : u1 = u3 := by simpa [vL] using hL.symm
      subst hu
      exact (hvalid.2 u1).1 (colorMap1_eq_colorMap3 (vR_injective hR.symm)).symm
    · exact vR_ne_vL _ u3 h.symm
  have hdisj23 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]; intro e h2 h3
    rcases Finset.mem_image.1 h2 with ⟨u2, _, rfl⟩
    rcases Finset.mem_image.1 h3 with ⟨u3, _, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hL, hR⟩ | ⟨h, _⟩
    · have hu : u2 = u3 := by simpa [vL] using hL.symm
      subst hu
      exact (hvalid.2 u2).2 (colorMap2_eq_colorMap3 (vR_injective hR.symm))
    · exact vR_ne_vL _ u3 h.symm
  have hcard_ge : S0.card + S1.card + S2.card + S3.card ≤ cutSize (ampGraph q π₁ π₂ π₃) τ := by
    have hunion : S0 ∪ S1 ∪ S2 ∪ S3 ⊆ cutE :=
      Finset.union_subset
        (Finset.union_subset (Finset.union_subset hS0_sub hS1_sub) hS2_sub) hS3_sub
    have hc := Finset.card_le_card hunion
    have hd1 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_union_left.2 ⟨hdisj02, hdisj12⟩
    have hd2 : Disjoint (S0 ∪ S1 ∪ S2) S3 :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hdisj03, hdisj13⟩, hdisj23⟩
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_union_of_disjoint hdisj01] at hc
    have hcut_eq : cutE.card = cutSize (ampGraph q π₁ π₂ π₃) τ := by
      rw [cutSize_eq]
      refine congrArg Finset.card ?_
      ext e
      refine Sym2.ind (fun u v => ?_) e
      simp [cutE, G, cutEdges_eq]
    omega
  -- Injectivity of `emb0, emb1, emb2, emb3`
  have hemb0_inj : Function.Injective emb0 := by
    intro ⟨c1, b1⟩ ⟨c2, b2⟩ h
    simp only [emb0, Sym2.eq_iff] at h
    rcases h with ⟨hC, hR⟩ | ⟨h, _⟩
    · have hc : c1 = c2 := by simpa [vC] using hC
      subst hc
      have hv : (2 * c1.val + if b1 then 1 else 0) = (2 * c1.val + if b2 then 1 else 0) := by
        simpa [vR1, Fin.ext_iff] using hR
      cases b1 <;> cases b2 <;> simp_all
    · simp [vC, vR1] at h
  have hemb_inj : ∀ f : Fin (10 * q) → Fin (6 * q) ⊕ Fin (6 * q),
      Function.Injective (fun u : Fin (10 * q) => s(vL u, vR (f u))) := by
    intro f u1 u2 h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨hL, _⟩ | ⟨h, _⟩
    · simpa [vL] using hL
    · exact False.elim (vR_ne_vL _ u1 h.symm)
  -- Compute `S0.card`, `S1.card`, `S2.card`, `S3.card`
  have hS0_card : S0.card =
      ∑ c : Fin (3 * q), ((if τ (vC c) ≠ τ (vR1 ⟨2 * c.val, by omega⟩) then 1 else 0) +
        (if τ (vC c) ≠ τ (vR1 ⟨2 * c.val + 1, by omega⟩) then 1 else 0)) := by
    rw [Finset.card_image_of_injective _ hemb0_inj, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_bool, add_comm]; simp
  have hcol_card : ∀ (f : Fin (10 * q) → Fin (6 * q) ⊕ Fin (6 * q))
      (π : Equiv.Perm (Fin (10 * q))),
      ((Finset.univ.filter fun u : Fin (10 * q) => τ (vL u) ≠ τ (vR (f (π u)))).image
          (fun u => s(vL u, vR (f (π u))))).card +
        2 * (L.filter fun u => π u ∈ colorSet f cs sR2).card =
      L.card + (colorSet f cs sR2).card := by
    intro f π
    have hinj : Function.Injective (fun u : Fin (10 * q) => s(vL u, vR (f (π u)))) :=
      hemb_inj (f ∘ π)
    rw [Finset.card_image_of_injective _ hinj]
    have hRcard : (colorSet f cs sR2).card =
        (Finset.univ.filter fun u : Fin (10 * q) => τ (vR (f (π u))) = true).card := by
      rw [colorSet]
      refine Finset.card_bij (fun x _ => π.symm x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [π.apply_symm_apply, ← hR_eq]; exact hx
      · intro a _ b _ h; exact π.symm.injective h
      · intro u hu
        refine ⟨π u, ?_, π.symm_apply_apply u⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rw [hR_eq]; exact hu
    have hLfilter : (L.filter fun u => π u ∈ colorSet f cs sR2).card =
        (Finset.univ.filter fun u : Fin (10 * q) =>
          τ (vL u) = true ∧ τ (vR (f (π u))) = true).card := by
      congr 1; ext u; simp [L, colorSet, hR_eq]
    rw [hRcard, hLfilter]
    simp only [L, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    cases τ (vL u) <;> cases τ (vR (f (π u))) <;> decide
  have hS1_eq : S1.card + 2 * (L.filter fun u => π₁ u ∈ colorSet (colorMap1 q) cs sR2).card =
      L.card + (colorSet (colorMap1 q) cs sR2).card := hcol_card (colorMap1 q) π₁
  have hS2_eq : S2.card + 2 * (L.filter fun u => π₂ u ∈ colorSet (colorMap2 q) cs sR2).card =
      L.card + (colorSet (colorMap2 q) cs sR2).card := hcol_card (colorMap2 q) π₂
  have hS3_eq : S3.card + 2 * (L.filter fun u => π₃ u ∈ colorSet (colorMap3 q) cs sR2).card =
      L.card + (colorSet (colorMap3 q) cs sR2).card := hcol_card (colorMap3 q) π₃
  -- Compare `S0.card` and `|S ∩ C|` with `stCutCR (cs c)` and `stInC (cs c)`:
  -- Every isolated contact (`τ(vC c) = true`, both nbrs `false`) contributes `2` to `S0.card` and
  -- `1` to `|S ∩ C|`, whereas `cs c = 0` contributes `0` to both, so `S0.card - |S ∩ C|` only
  -- DECREASES (by `s₀ ≥ 0`) when passing to `cs`!
  have hCR_diff : ∀ c : Fin (3 * q),
      (if stInC (cs c) then 1 else 0) +
        ((if τ (vC c) ≠ τ (vR1 ⟨2 * c.val, by omega⟩) then 1 else 0) +
         (if τ (vC c) ≠ τ (vR1 ⟨2 * c.val + 1, by omega⟩) then 1 else 0)) ≥
      (if τ (vC c) = true then 1 else 0) + stCutCR (cs c) := by
    intro c
    dsimp only [cs]
    rcases Bool.eq_false_or_eq_true (τ (vC c)) with hc | hc <;>
      rcases Bool.eq_false_or_eq_true (τ (vR1 ⟨2 * c.val, by omega⟩)) with h0 | h0 <;>
      rcases Bool.eq_false_or_eq_true (τ (vR1 ⟨2 * c.val + 1, by omega⟩)) with h1 | h1 <;>
      (simp only [hc, h0, h1, ↓reduceIte, Bool.false_eq_true, stInC, stCutCR]; norm_num)
  have hc_le : ∀ c : Fin (3 * q),
      (if stInC (cs c) then 1 else 0) ≤ (if τ (vC c) = true then 1 else 0) := by
    intro c; dsimp only [cs]
    rcases Bool.eq_false_or_eq_true (τ (vC c)) with hc | hc <;>
      rcases Bool.eq_false_or_eq_true (τ (vR1 ⟨2 * c.val, by omega⟩)) with h0 | h0 <;>
      rcases Bool.eq_false_or_eq_true (τ (vR1 ⟨2 * c.val + 1, by omega⟩)) with h1 | h1 <;>
      (simp only [hc, h0, h1, ↓reduceIte, Bool.false_eq_true, stInC]; norm_num)
  have hCR_sum :
      (∑ c : Fin (3 * q), if τ (vC c) = true then 1 else 0) +
        (∑ c : Fin (3 * q), stCutCR (cs c)) ≤
      (∑ c : Fin (3 * q), if stInC (cs c) then 1 else 0) + S0.card := by
    rw [hS0_card, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ => hCR_diff c
  have hcCnt_le_orig :
      (∑ c : Fin (3 * q), if stInC (cs c) then 1 else 0) ≤
      (Finset.univ.filter fun c : Fin (3 * q) => τ (vC c) = true).card := by
    rw [Finset.card_filter]
    exact Finset.sum_le_sum fun c _ => hc_le c
  have hst_sum :
      (∑ c : Fin (3 * q), stCutCR (cs c)) + (∑ c : Fin (3 * q), stHR (cs c)) =
      (∑ c : Fin (3 * q), if stInC (cs c) then 1 else 0) +
        (∑ c : Fin (3 * q), stPen (cs c)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => st_arith (cs c)
  have hR_tot := card_colorSet_sum cs sR2
  -- Combine all arithmetic inequalities!
  have hpen_ineq :
      (∑ c : Fin (3 * q), stPen (cs c)) +
        3 * (Finset.univ.filter fun r : Fin (6 * q) => sR2 r = true).card + 3 * L.card + 1 ≤
      2 * ((L.filter fun u => π₁ u ∈ colorSet (colorMap1 q) cs sR2).card +
           (L.filter fun u => π₂ u ∈ colorSet (colorMap2 q) cs sR2).card +
           (L.filter fun u => π₃ u ∈ colorSet (colorMap3 q) cs sR2).card) := by
    have horig_card : (Finset.univ.filter fun c : Fin (3 * q) => τ (vC c) = true).card =
        ∑ c : Fin (3 * q), if τ (vC c) = true then 1 else 0 := Finset.card_filter _ _
    omega
  -- Also check `1 ≤ cCnt`! If `cCnt = 0`, then `∀ c, cs c ∈ {0, 1, 2, 3}`, so `stHR ≤ stPen`!
  have hcCnt_pos : 1 ≤ ∑ c : Fin (3 * q), if stInC (cs c) then 1 else 0 := by
    by_contra hzero
    push Not at hzero
    have hall0 : ∀ c : Fin (3 * q), stInC (cs c) = false := by
      intro c
      have h0 : (∑ c' : Fin (3 * q), if stInC (cs c') then 1 else 0) = 0 := by omega
      have hmem := Finset.sum_eq_zero_iff.1 h0 c (Finset.mem_univ c)
      cases hst : stInC (cs c)
      · rfl
      · simp [hst] at hmem
    have hHR_le_pen : ∑ c : Fin (3 * q), stHR (cs c) ≤ ∑ c : Fin (3 * q), stPen (cs c) := by
      refine Finset.sum_le_sum fun c _ => ?_
      have hc0 := hall0 c
      generalize cs c = s at hc0 ⊢
      fin_cases s <;> simp [stInC, stHR, stPen] at hc0 ⊢
    have he_le_L : (L.filter fun u => π₁ u ∈ colorSet (colorMap1 q) cs sR2).card +
        (L.filter fun u => π₂ u ∈ colorSet (colorMap2 q) cs sR2).card +
        (L.filter fun u => π₃ u ∈ colorSet (colorMap3 q) cs sR2).card ≤ 3 * L.card := by
      have h1 := Finset.card_filter_le L (fun u => π₁ u ∈ colorSet (colorMap1 q) cs sR2)
      have h2 := Finset.card_filter_le L (fun u => π₂ u ∈ colorSet (colorMap2 q) cs sR2)
      have h3 := Finset.card_filter_le L (fun u => π₃ u ∈ colorSet (colorMap3 q) cs sR2)
      omega
    have he_le_R : (L.filter fun u => π₁ u ∈ colorSet (colorMap1 q) cs sR2).card +
        (L.filter fun u => π₂ u ∈ colorSet (colorMap2 q) cs sR2).card +
        (L.filter fun u => π₃ u ∈ colorSet (colorMap3 q) cs sR2).card ≤
        (colorSet (colorMap1 q) cs sR2).card + (colorSet (colorMap2 q) cs sR2).card +
        (colorSet (colorMap3 q) cs sR2).card := by
      have hle_j : ∀ (f : Fin (10 * q) → Fin (6 * q) ⊕ Fin (6 * q))
          (π : Equiv.Perm (Fin (10 * q))),
          (L.filter fun u => π u ∈ colorSet f cs sR2).card ≤ (colorSet f cs sR2).card := by
        intro f π
        refine Finset.card_le_card_of_injOn π (fun u hu => (Finset.mem_filter.1 hu).2)
          (fun a _ b _ h => π.injective h)
      have h1 := hle_j (colorMap1 q) π₁
      have h2 := hle_j (colorMap2 q) π₂
      have h3 := hle_j (colorMap3 q) π₃
      omega
    omega
  exact ⟨cs, sR2, L, hcCnt_pos, by omega, hpen_ineq⟩

end CutDecomp


end Papers.arxiv_2602_14915
