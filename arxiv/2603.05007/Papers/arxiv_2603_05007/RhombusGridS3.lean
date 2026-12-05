module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Duchêne, Valentin Gledel, Miloš
   Stojaković, "Positional s-of-k games", arXiv:2603.05007 (v1),
   https://arxiv.org/abs/2603.05007v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2603_05007.Basic
public import Papers.arxiv_2603_05007.RhombusGrid
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rhombus Grid $s = 3$ and Dual $s = 2$: Section 5.3 (Theorem 13)

This module formalizes Section 5.3 (`\label{sec:rhombus}`, Theorem 13) of Duchêne, Gledel, and
Stojaković (*"Positional $s$-of-$k$
games"*, `arXiv:2603.05007v1`) on both toroidal rhombus grids `toroidalRhombusGridGame` (exact
bounds with zero boundary error) and finite planar rhombus grids `rhombusGridGame` (explicit
$O(R + C)$ linear error bounds and asymptotic $o(n)$ forms) under standard Lean axioms:

- **6-Case Global Pairing Involution**: `rhomS3Inv` on `ℤ × ℤ` and `torusRhomS3Inv` on
  `ZMod (16 * A) × ZMod (8 * B)` (`A, B ≥ 1`, Figure 15), pairing hexagon centers `c` with
  `(c.1 + 2 * c.2) % 8 = 0` (`y` even with `y` odd), green opposite vertices, two orange pairs,
  and purple wrapped pairs (`(c.1 + 2 * c.2) % 16 = 0`).
- **4-Hexagon Coupled Block (`7` rhombi per `96`)**: unwrapped hexagons guarantee `≥ 3` rhombi and
  purple-wrapped hexagons guarantee `≥ 4` rhombi, yielding `7n / 96 ≤ pairingScore 3` and, by
  Observation 1 duality, `score 2 ≤ 89n / 96` (`thm_rhom_pairing_s3_torus`,
  `thm_rhom_s2_upper_torus`, `thm_rhom_pairing_s3_planar`, `thm_rhom_s2_upper_planar`,
  `thm_rhom_s3_s2_planar_asymp`).

## Source correspondence

- `main_journal.tex`, Section 5.3
  (`\label{thm:rhombus-pairing-s3}`, lines 705–731), Figure 15
  (`figures/rhombuses-s3-pairing-new.pdf`).

## Formalization Notes

None in this module (the $q = 5$ codegree erratum is documented in `RhombusGrid.lean`).
-/

public section

namespace Papers.arxiv_2603_05007

open scoped BigOperators

/-! ### 1. Projection, Involution, and Asymptotic Helpers -/

private def torusS3Proj (R C : ℕ) (p : ℤ × ℤ) : ZMod R × ZMod C :=
  ((p.1 : ZMod R), (p.2 : ZMod C))

private lemma zmod_intCast_val_s3 {N : ℕ} (hN : 1 ≤ N) (a : ℤ) :
    ((a : ZMod N).val : ℤ) = a % (N : ℤ) := by
  have : NeZero N := ⟨by omega⟩
  have hnn : 0 ≤ a % (N : ℤ) := Int.emod_nonneg a (by omega)
  have hlt : (a % (N : ℤ)).toNat < N := by
    have := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < N); omega
  have hCst : (((a % (N : ℤ)).toNat : ℕ) : ZMod N) = (a : ZMod N) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]; exact ZMod.intCast_mod a N
  rw [← hCst, ZMod.val_natCast_of_lt hlt]; exact Int.toNat_of_nonneg hnn

private lemma torusS3Proj_surj {R C : ℕ} (hR : 1 ≤ R) (hC : 1 ≤ C) (v : ZMod R × ZMod C) :
    ∃ p : ℤ × ℤ, torusS3Proj R C p = v := by
  have : NeZero R := ⟨by omega⟩; have : NeZero C := ⟨by omega⟩
  exact ⟨(v.1.val, v.2.val), by ext <;> simp [torusS3Proj]⟩

private lemma zmod_natCast_inj_s3 {N a b : ℕ} (ha : a < N) (hb : b < N)
    (h : (a : ZMod N) = (b : ZMod N)) : a = b := by
  have : NeZero N := ⟨by omega⟩
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private lemma planar_err_le_s3 (E D : ℕ) (hD : 0 < D) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ R C : ℕ, N ≤ R → N ≤ C →
      (E : ℝ) * ((R : ℝ) + C) ≤ (D : ℝ) * ε * ((rhombusGridGame R C).numWinningSets : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (E : ℝ)) / (3 * (D : ℝ) * ε))
  refine ⟨max N 1, fun R C hR hC ↦ ?_⟩
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast le_trans (le_max_right N 1) hR
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast le_trans (le_max_right N 1) hC
  have hRN : (N : ℝ) ≤ R := by exact_mod_cast le_trans (le_max_left N 1) hR
  have hCN : (N : ℝ) ≤ C := by exact_mod_cast le_trans (le_max_left N 1) hC
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hDen : 0 < 3 * (D : ℝ) * ε := by positivity
  have h1 : 2 * (E : ℝ) ≤ (N : ℝ) * (3 * (D : ℝ) * ε) := ((div_lt_iff₀ hDen).mp hN).le
  have hER : 2 * (E : ℝ) * R ≤ 3 * (D : ℝ) * ε * R * C := by
    have : 2 * (E : ℝ) ≤ 3 * (D : ℝ) * ε * C := h1.trans (by nlinarith); nlinarith
  have hEC : 2 * (E : ℝ) * C ≤ 3 * (D : ℝ) * ε * R * C := by
    have : 2 * (E : ℝ) ≤ 3 * (D : ℝ) * ε * R := h1.trans (by nlinarith); nlinarith
  rw [rhombusGridGame_numWinningSets]; push_cast; linarith

/-! ### 2. Global 6-Case Pairing Involution on $\mathbb{Z}^2$ and the $16A \times 8B$ Torus -/

/-- Global fixed-point-free pairing involution for $s = 3$ on $\mathbb{Z} \times \mathbb{Z}$
(Figure 15). -/
@[expose] def rhomS3Inv (p : ℤ × ℤ) : ℤ × ℤ :=
  let r8 := (p.1 + 2 * p.2) % 8
  let r16 := (p.1 + 2 * p.2) % 16
  if r8 = 0 then (if p.2 % 2 = 0 then (p.1 + 2, p.2 - 1) else (p.1 - 2, p.2 + 1))
  else if r8 = 4 then (if r16 = 4 then (p.1 - 4, p.2 - 2) else (p.1 + 4, p.2 + 2))
  else if r8 = 2 then (p.1, p.2 - 2)
  else if r8 = 6 then (p.1, p.2 + 2)
  else if r8 = 7 ∨ r8 = 5 then (p.1 + 2, p.2 + 1)
  else (p.1 - 2, p.2 - 1)

/-- Definitional unfolding of `rhomS3Inv`. -/
lemma rhomS3Inv_def (p : ℤ × ℤ) :
    rhomS3Inv p =
      let r8 := (p.1 + 2 * p.2) % 8
      let r16 := (p.1 + 2 * p.2) % 16
      if r8 = 0 then (if p.2 % 2 = 0 then (p.1 + 2, p.2 - 1) else (p.1 - 2, p.2 + 1))
      else if r8 = 4 then (if r16 = 4 then (p.1 - 4, p.2 - 2) else (p.1 + 4, p.2 + 2))
      else if r8 = 2 then (p.1, p.2 - 2)
      else if r8 = 6 then (p.1, p.2 + 2)
      else if r8 = 7 ∨ r8 = 5 then (p.1 + 2, p.2 + 1)
      else (p.1 - 2, p.2 - 1) := rfl

private lemma rhomS3Inv_step (p : ℤ × ℤ) :
    let d := ((rhomS3Inv p).1 - p.1, (rhomS3Inv p).2 - p.2)
    (rhomS3Inv (rhomS3Inv p) = p ∧ rhomS3Inv p ≠ p) ∧
      (d.1.natAbs ≤ 4 ∧ d.2.natAbs ≤ 2) := by
  rcases p with ⟨x, y⟩
  have hMod : (x + 2 * y) % 8 = 0 ∨ (x + 2 * y) % 8 = 4 ∨ (x + 2 * y) % 8 = 2 ∨
      (x + 2 * y) % 8 = 6 ∨ (x + 2 * y) % 8 = 7 ∨ (x + 2 * y) % 8 = 5 ∨
      (x + 2 * y) % 8 = 1 ∨ (x + 2 * y) % 8 = 3 := by omega
  rcases hMod with h8 | h8 | h8 | h8 | h8 | h8 | h8 | h8
  · by_cases hy : y % 2 = 0
    · have hp1 : rhomS3Inv (x, y) = (x + 2, y - 1) := by
        dsimp only [rhomS3Inv]; split_ifs; exact Prod.ext (by omega) (by omega)
      have hp2 : rhomS3Inv (x + 2, y - 1) = (x, y) := by
        dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)
      rw [hp1, hp2]; refine ⟨⟨rfl, fun h ↦ ?_⟩, by omega, by omega⟩
      rw [Prod.mk.injEq] at h; omega
    · have hp1 : rhomS3Inv (x, y) = (x - 2, y + 1) := by
        dsimp only [rhomS3Inv]; split_ifs; exact Prod.ext (by omega) (by omega)
      have hp2 : rhomS3Inv (x - 2, y + 1) = (x, y) := by
        dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)
      rw [hp1, hp2]; refine ⟨⟨rfl, fun h ↦ ?_⟩, by omega, by omega⟩
      rw [Prod.mk.injEq] at h; omega
  · by_cases h16 : (x + 2 * y) % 16 = 4
    · have hp1 : rhomS3Inv (x, y) = (x - 4, y - 2) := by
        dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)
      have hp2 : rhomS3Inv (x - 4, y - 2) = (x, y) := by
        dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)
      rw [hp1, hp2]; refine ⟨⟨rfl, fun h ↦ ?_⟩, by omega, by omega⟩
      rw [Prod.mk.injEq] at h; omega
    · have hp1 : rhomS3Inv (x, y) = (x + 4, y + 2) := by
        dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)
      have hp2 : rhomS3Inv (x + 4, y + 2) = (x, y) := by
        dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)
      rw [hp1, hp2]; refine ⟨⟨rfl, fun h ↦ ?_⟩, by omega, by omega⟩
      rw [Prod.mk.injEq] at h; omega
  · have hp1 : rhomS3Inv (x, y) = (x, y - 2) := by
      dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)
    have hp2 : rhomS3Inv (x, y - 2) = (x, y) := by
      dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)
    rw [hp1, hp2]; refine ⟨⟨rfl, fun h ↦ ?_⟩, by omega, by omega⟩
    rw [Prod.mk.injEq] at h; omega
  · have hp1 : rhomS3Inv (x, y) = (x, y + 2) := by
      dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)
    have hp2 : rhomS3Inv (x, y + 2) = (x, y) := by
      dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)
    rw [hp1, hp2]; refine ⟨⟨rfl, fun h ↦ ?_⟩, by omega, by omega⟩
    rw [Prod.mk.injEq] at h; omega
  · have hp1 : rhomS3Inv (x, y) = (x + 2, y + 1) := by
      dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)
    have hp2 : rhomS3Inv (x + 2, y + 1) = (x, y) := by
      dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)
    rw [hp1, hp2]; refine ⟨⟨rfl, fun h ↦ ?_⟩, by omega, by omega⟩
    rw [Prod.mk.injEq] at h; omega
  · have hp1 : rhomS3Inv (x, y) = (x + 2, y + 1) := by
      dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)
    have hp2 : rhomS3Inv (x + 2, y + 1) = (x, y) := by
      dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)
    rw [hp1, hp2]; refine ⟨⟨rfl, fun h ↦ ?_⟩, by omega, by omega⟩
    rw [Prod.mk.injEq] at h; omega
  · have hp1 : rhomS3Inv (x, y) = (x - 2, y - 1) := by
      dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)
    have hp2 : rhomS3Inv (x - 2, y - 1) = (x, y) := by
      dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)
    rw [hp1, hp2]; refine ⟨⟨rfl, fun h ↦ ?_⟩, by omega, by omega⟩
    rw [Prod.mk.injEq] at h; omega
  · have hp1 : rhomS3Inv (x, y) = (x - 2, y - 1) := by
      dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)
    have hp2 : rhomS3Inv (x - 2, y - 1) = (x, y) := by
      dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)
    rw [hp1, hp2]; refine ⟨⟨rfl, fun h ↦ ?_⟩, by omega, by omega⟩
    rw [Prod.mk.injEq] at h; omega

/-- `rhomS3Inv` is an involution on $\mathbb{Z} \times \mathbb{Z}$. -/
lemma rhomS3Inv_invol (p : ℤ × ℤ) : rhomS3Inv (rhomS3Inv p) = p :=
  (rhomS3Inv_step p).1.1

/-- `rhomS3Inv` has no fixed points on $\mathbb{Z} \times \mathbb{Z}$. -/
lemma rhomS3Inv_ne (p : ℤ × ℤ) : rhomS3Inv p ≠ p :=
  (rhomS3Inv_step p).1.2

private lemma rhomS3Inv_center_even {cx cy : ℤ} (h8 : (cx + 2 * cy) % 8 = 0)
    (hy : cy % 2 = 0) : rhomS3Inv (cx, cy) = (cx + 2, cy - 1) := by
  dsimp only [rhomS3Inv]; split_ifs; exact Prod.ext (by omega) (by omega)

private lemma rhomS3Inv_green {cx cy : ℤ} (h8 : (cx + 2 * cy) % 8 = 0) :
    rhomS3Inv (cx, cy + 1) = (cx, cy - 1) := by
  dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)

private lemma rhomS3Inv_orange1 {cx cy : ℤ} (h8 : (cx + 2 * cy) % 8 = 0) :
    rhomS3Inv (cx - 1, cy) = (cx + 1, cy + 1) := by
  dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)

private lemma rhomS3Inv_orange2 {cx cy : ℤ} (h8 : (cx + 2 * cy) % 8 = 0) :
    rhomS3Inv (cx - 1, cy - 1) = (cx + 1, cy) := by
  dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)

private lemma rhomS3Inv_purple {cx cy : ℤ} (h16 : (cx + 2 * cy) % 16 = 0) :
    rhomS3Inv (cx - 2, cy - 1) = (cx + 2, cy + 1) := by
  dsimp only [rhomS3Inv]; split_ifs; all_goals first | omega | (ext <;> omega)

/-- Planar $s = 3$ pairing strategy on `rhombusGridGame R C`. -/
def rhomS3Pairing (R C : ℕ) : Pairing (rhombusGridGame R C).board :=
  pairingOfGlobalInvolution (rhombusGridGame R C).board rhomS3Inv
    (fun v _ _ ↦ rhomS3Inv_invol v) (fun v _ ↦ rhomS3Inv_ne v)

/-- Toroidal $s = 3$ pairing involution on `ZMod (16 * A) × ZMod (8 * B)`. -/
@[expose] def torusRhomS3Inv (A B : ℕ) (v : ZMod (16 * A) × ZMod (8 * B)) :
    ZMod (16 * A) × ZMod (8 * B) :=
  let r8 := (v.1.val + 2 * v.2.val) % 8
  let r16 := (v.1.val + 2 * v.2.val) % 16
  if r8 = 0 then (if v.2.val % 2 = 0 then (v.1 + 2, v.2 - 1) else (v.1 - 2, v.2 + 1))
  else if r8 = 4 then (if r16 = 4 then (v.1 - 4, v.2 - 2) else (v.1 + 4, v.2 + 2))
  else if r8 = 2 then (v.1, v.2 - 2)
  else if r8 = 6 then (v.1, v.2 + 2)
  else if r8 = 7 ∨ r8 = 5 then (v.1 + 2, v.2 + 1)
  else (v.1 - 2, v.2 - 1)

/-- Definitional unfolding of `torusRhomS3Inv`. -/
lemma torusRhomS3Inv_def (A B : ℕ) (v : ZMod (16 * A) × ZMod (8 * B)) :
    torusRhomS3Inv A B v =
      let r8 := (v.1.val + 2 * v.2.val) % 8
      let r16 := (v.1.val + 2 * v.2.val) % 16
      if r8 = 0 then (if v.2.val % 2 = 0 then (v.1 + 2, v.2 - 1) else (v.1 - 2, v.2 + 1))
      else if r8 = 4 then (if r16 = 4 then (v.1 - 4, v.2 - 2) else (v.1 + 4, v.2 + 2))
      else if r8 = 2 then (v.1, v.2 - 2)
      else if r8 = 6 then (v.1, v.2 + 2)
      else if r8 = 7 ∨ r8 = 5 then (v.1 + 2, v.2 + 1)
      else (v.1 - 2, v.2 - 1) := rfl

private lemma torusRhomS3Inv_proj {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (p : ℤ × ℤ) :
    torusRhomS3Inv A B (torusS3Proj (16 * A) (8 * B) p) =
      torusS3Proj (16 * A) (8 * B) (rhomS3Inv p) := by
  let v1 := (p.1 : ZMod (16 * A)).val
  let v2 := (p.2 : ZMod (8 * B)).val
  have hv1 : (v1 : ℤ) = p.1 % ((16 * A : ℕ) : ℤ) := zmod_intCast_val_s3 (by omega) p.1
  have hv2 : (v2 : ℤ) = p.2 % ((8 * B : ℕ) : ℤ) := zmod_intCast_val_s3 (by omega) p.2
  have hEx : p.1 = 16 * (A * (p.1 / ((16 * A : ℕ) : ℤ))) + (v1 : ℤ) := by
    rw [hv1]; have := Int.mul_ediv_add_emod p.1 ((16 * A : ℕ) : ℤ); push_cast at this ⊢; linarith
  have hEy : p.2 = 8 * (B * (p.2 / ((8 * B : ℕ) : ℤ))) + (v2 : ℤ) := by
    rw [hv2]; have := Int.mul_ediv_add_emod p.2 ((8 * B : ℕ) : ℤ); push_cast at this ⊢; linarith
  have hM8 : ∀ k : ℕ, (v1 + 2 * v2) % 8 = k ↔ (p.1 + 2 * p.2) % 8 = (k : ℤ) := fun k ↦ by
    zify; rw [hEx, hEy]; push_cast; omega
  have hM16 : (v1 + 2 * v2) % 16 = 4 ↔ (p.1 + 2 * p.2) % 16 = 4 := by
    zify; rw [hEx, hEy]; push_cast; omega
  have hM2 : v2 % 2 = 0 ↔ p.2 % 2 = 0 := by zify; rw [hEy]; push_cast; omega
  dsimp only [torusRhomS3Inv, rhomS3Inv, torusS3Proj]
  change
    (let r8 := (v1 + 2 * v2) % 8; let r16 := (v1 + 2 * v2) % 16
     if r8 = 0 then (if v2 % 2 = 0 then ((p.1 : ZMod (16 * A)) + 2, (p.2 : ZMod (8 * B)) - 1)
       else ((p.1 : ZMod (16 * A)) - 2, (p.2 : ZMod (8 * B)) + 1))
     else if r8 = 4 then (if r16 = 4 then ((p.1 : ZMod (16 * A)) - 4, (p.2 : ZMod (8 * B)) - 2)
       else ((p.1 : ZMod (16 * A)) + 4, (p.2 : ZMod (8 * B)) + 2))
     else if r8 = 2 then ((p.1 : ZMod (16 * A)), (p.2 : ZMod (8 * B)) - 2)
     else if r8 = 6 then ((p.1 : ZMod (16 * A)), (p.2 : ZMod (8 * B)) + 2)
     else if r8 = 7 ∨ r8 = 5 then ((p.1 : ZMod (16 * A)) + 2, (p.2 : ZMod (8 * B)) + 1)
     else ((p.1 : ZMod (16 * A)) - 2, (p.2 : ZMod (8 * B)) - 1)) = _
  dsimp only
  simp only [hM8 0, hM8 4, hM8 2, hM8 6, hM8 7, hM8 5, hM16, hM2, Nat.cast_zero, Nat.cast_ofNat]
  split_ifs <;> exact Prod.ext (by push_cast; ring) (by push_cast; ring)

/-- `torusRhomS3Inv A B` is an involution for $A, B \ge 1$. -/
lemma torusRhomS3Inv_invol {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (v : ZMod (16 * A) × ZMod (8 * B)) :
    torusRhomS3Inv A B (torusRhomS3Inv A B v) = v := by
  obtain ⟨p, rfl⟩ := torusS3Proj_surj (by omega : 1 ≤ 16 * A) (by omega : 1 ≤ 8 * B) v
  rw [torusRhomS3Inv_proj hA hB, torusRhomS3Inv_proj hA hB, rhomS3Inv_invol]

/-- `torusRhomS3Inv A B` has no fixed points for $A, B \ge 1$. -/
lemma torusRhomS3Inv_ne {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (v : ZMod (16 * A) × ZMod (8 * B)) : torusRhomS3Inv A B v ≠ v := by
  have hneX : ∀ a : ℤ, a ≠ 0 → a.natAbs < 16 * A → v.1 + (a : ZMod (16 * A)) ≠ v.1 :=
    fun a ha hLt ↦ by
      simpa using zmod_add_int_ne (N := 16 * A) (x := v.1) (a := a) (b := 0) ha (by simpa using hLt)
  have hneY : ∀ b : ℤ, b ≠ 0 → b.natAbs < 8 * B → v.2 + (b : ZMod (8 * B)) ≠ v.2 :=
    fun b hb hLt ↦ by
      simpa using zmod_add_int_ne (N := 8 * B) (x := v.2) (a := b) (b := 0) hb (by simpa using hLt)
  dsimp only [torusRhomS3Inv]; split_ifs <;> intro h <;> rw [Prod.mk.injEq] at h
  · exact hneX 2 (by omega) (by omega) (by simpa using h.1)
  · exact hneX (-2) (by omega) (by omega) (by simpa [sub_eq_add_neg] using h.1)
  · exact hneX (-4) (by omega) (by omega) (by simpa [sub_eq_add_neg] using h.1)
  · exact hneX 4 (by omega) (by omega) (by simpa using h.1)
  · exact hneY (-2) (by omega) (by omega) (by simpa [sub_eq_add_neg] using h.2)
  · exact hneY 2 (by omega) (by omega) (by simpa using h.2)
  · exact hneX 2 (by omega) (by omega) (by simpa using h.1)
  · exact hneX (-2) (by omega) (by omega) (by simpa [sub_eq_add_neg] using h.1)

/-- Toroidal $s = 3$ pairing strategy on `toroidalRhombusGridGame (16 * A) (8 * B)`. -/
def torusRhomS3Pairing (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    Pairing (toroidalRhombusGridGame (16 * A) (8 * B)).board :=
  pairingOfGlobalInvolution (toroidalRhombusGridGame (16 * A) (8 * B)).board
    (torusRhomS3Inv A B) (fun v _ _ ↦ torusRhomS3Inv_invol hA hB v)
    (fun v _ ↦ torusRhomS3Inv_ne hA hB v)

/-! ### 3. Local Hexagon Scoring and Mod-8 Star Disjointness -/

private lemma base_unwrapped_three :
    ∀ g ∈ ({(0, 1), (0, -1)} : Finset (ℤ × ℤ)),
      ∀ o₁ ∈ ({(-1, 0), (1, 1)} : Finset (ℤ × ℤ)),
        ∀ o₂ ∈ ({(-1, -1), (1, 0)} : Finset (ℤ × ℤ)),
          3 ≤ (baseIncidentRhombi.filter (fun e ↦
            3 ≤ (e ∩ {(0, 0), g, o₁, o₂}).card)).card := by decide

private lemma base_wrapped_four :
    ∀ g ∈ ({(0, 1), (0, -1)} : Finset (ℤ × ℤ)),
      ∀ o₁ ∈ ({(-1, 0), (1, 1)} : Finset (ℤ × ℤ)),
        ∀ o₂ ∈ ({(-1, -1), (1, 0)} : Finset (ℤ × ℤ)),
          ∀ q ∈ ({(-2, -1), (2, 1)} : Finset (ℤ × ℤ)),
            4 ≤ (baseIncidentRhombi.filter (fun e ↦
              3 ≤ (e ∩ {(0, 0), g, o₁, o₂, q}).card)).card := by decide

private lemma baseIncidentRhombi_origin_mem :
    ∀ e ∈ baseIncidentRhombi, (0, 0) ∈ e := by decide

private lemma baseIncidentRhombi_nonzero_mod8 :
    ∀ d ∈ baseIncidentRhombi.biUnion id, d = (0, 0) ∨ (d.1 + 2 * d.2) % 8 ≠ 0 := by decide

private lemma baseIncidentRhombi_bounds :
    ∀ e ∈ baseIncidentRhombi, ∀ p ∈ e, -2 ≤ p.1 ∧ p.1 ≤ 2 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2 := by decide

private lemma hex_filter_transfer {V : Type*} [DecidableEq V] (f : ℤ × ℤ → V)
    (hf : Set.InjOn f (baseIncidentRhombi.biUnion id)) (M : Finset V)
    (T₀ : Finset (ℤ × ℤ)) (hT₀Sub : T₀ ⊆ baseIncidentRhombi.biUnion id)
    (hT₀In : ∀ p ∈ T₀, f p ∈ M) :
    (baseIncidentRhombi.filter (fun e ↦ 3 ≤ (e ∩ T₀).card)).card ≤
      ((baseIncidentRhombi.image (Finset.image f)).filter (fun e ↦ 3 ≤ (e ∩ M).card)).card := by
  have hInjImg : Set.InjOn (Finset.image f) baseIncidentRhombi := by
    intro e₁ he₁ e₂ he₂ hEq
    ext p; constructor <;> intro hp
    · obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp (hEq ▸ Finset.mem_image_of_mem f hp)
      rwa [← hf (Finset.mem_biUnion.mpr ⟨e₂, he₂, hq⟩)
        (Finset.mem_biUnion.mpr ⟨e₁, he₁, hp⟩) hqp]
    · obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp (hEq.symm ▸ Finset.mem_image_of_mem f hp)
      rwa [← hf (Finset.mem_biUnion.mpr ⟨e₁, he₁, hq⟩)
        (Finset.mem_biUnion.mpr ⟨e₂, he₂, hp⟩) hqp]
  rw [← Finset.card_image_of_injOn (hInjImg.mono (Finset.filter_subset _ _))]
  refine Finset.card_le_card fun e he ↦ ?_
  obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨he₀B, hCard⟩ := Finset.mem_filter.mp he₀
  refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ he₀B, ?_⟩
  have hInjInter : Set.InjOn f ↑(e₀ ∩ T₀) :=
    hf.mono (Finset.coe_subset.mpr (Finset.inter_subset_right.trans hT₀Sub))
  rw [← Finset.card_image_of_injOn hInjInter] at hCard
  refine hCard.trans (Finset.card_le_card fun v hv ↦ ?_)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hpe₀, hpT₀⟩ := Finset.mem_inter.mp hp
  exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem f hpe₀, hT₀In p hpT₀⟩

private lemma base_unwrapped_pts_mem :
    ∀ g ∈ ({(0, 1), (0, -1)} : Finset (ℤ × ℤ)),
      ∀ o₁ ∈ ({(-1, 0), (1, 1)} : Finset (ℤ × ℤ)),
        ∀ o₂ ∈ ({(-1, -1), (1, 0)} : Finset (ℤ × ℤ)),
          ∀ p ∈ ({(0, 0), g, o₁, o₂} : Finset (ℤ × ℤ)),
            p ∈ baseIncidentRhombi.biUnion id := by decide

private lemma base_wrapped_pts_mem :
    ∀ g ∈ ({(0, 1), (0, -1)} : Finset (ℤ × ℤ)),
      ∀ o₁ ∈ ({(-1, 0), (1, 1)} : Finset (ℤ × ℤ)),
        ∀ o₂ ∈ ({(-1, -1), (1, 0)} : Finset (ℤ × ℤ)),
          ∀ q ∈ ({(-2, -1), (2, 1)} : Finset (ℤ × ℤ)),
            ∀ p ∈ ({(0, 0), g, o₁, o₂, q} : Finset (ℤ × ℤ)),
              p ∈ baseIncidentRhombi.biUnion id := by decide

private lemma hex_unwrapped_three {V : Type*} [DecidableEq V] (f : ℤ × ℤ → V)
    (hf : Set.InjOn f (baseIncidentRhombi.biUnion id)) (M : Finset V)
    (hc : f (0, 0) ∈ M) (hg : f (0, 1) ∈ M ∨ f (0, -1) ∈ M)
    (ho1 : f (-1, 0) ∈ M ∨ f (1, 1) ∈ M) (ho2 : f (-1, -1) ∈ M ∨ f (1, 0) ∈ M) :
    3 ≤ ((baseIncidentRhombi.image (Finset.image f)).filter (fun e ↦ 3 ≤ (e ∩ M).card)).card := by
  obtain ⟨g, hgMem, hgM⟩ : ∃ g ∈ ({(0, 1), (0, -1)} : Finset (ℤ × ℤ)), f g ∈ M := by
    rcases hg with h | h <;> [exact ⟨(0, 1), by simp, h⟩; exact ⟨(0, -1), by simp, h⟩]
  obtain ⟨o₁, ho1Mem, ho1M⟩ : ∃ o₁ ∈ ({(-1, 0), (1, 1)} : Finset (ℤ × ℤ)), f o₁ ∈ M := by
    rcases ho1 with h | h <;> [exact ⟨(-1, 0), by simp, h⟩; exact ⟨(1, 1), by simp, h⟩]
  obtain ⟨o₂, ho2Mem, ho2M⟩ : ∃ o₂ ∈ ({(-1, -1), (1, 0)} : Finset (ℤ × ℤ)), f o₂ ∈ M := by
    rcases ho2 with h | h <;> [exact ⟨(-1, -1), by simp, h⟩; exact ⟨(1, 0), by simp, h⟩]
  refine (base_unwrapped_three g hgMem o₁ ho1Mem o₂ ho2Mem).trans
    (hex_filter_transfer f hf M {(0, 0), g, o₁, o₂}
      (base_unwrapped_pts_mem g hgMem o₁ ho1Mem o₂ ho2Mem) (fun p hp ↦ ?_))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

private lemma hex_wrapped_four {V : Type*} [DecidableEq V] (f : ℤ × ℤ → V)
    (hf : Set.InjOn f (baseIncidentRhombi.biUnion id)) (M : Finset V)
    (hc : f (0, 0) ∈ M) (hg : f (0, 1) ∈ M ∨ f (0, -1) ∈ M)
    (ho1 : f (-1, 0) ∈ M ∨ f (1, 1) ∈ M) (ho2 : f (-1, -1) ∈ M ∨ f (1, 0) ∈ M)
    (hq : f (-2, -1) ∈ M ∨ f (2, 1) ∈ M) :
    4 ≤ ((baseIncidentRhombi.image (Finset.image f)).filter (fun e ↦ 3 ≤ (e ∩ M).card)).card := by
  obtain ⟨g, hgMem, hgM⟩ : ∃ g ∈ ({(0, 1), (0, -1)} : Finset (ℤ × ℤ)), f g ∈ M := by
    rcases hg with h | h <;> [exact ⟨(0, 1), by simp, h⟩; exact ⟨(0, -1), by simp, h⟩]
  obtain ⟨o₁, ho1Mem, ho1M⟩ : ∃ o₁ ∈ ({(-1, 0), (1, 1)} : Finset (ℤ × ℤ)), f o₁ ∈ M := by
    rcases ho1 with h | h <;> [exact ⟨(-1, 0), by simp, h⟩; exact ⟨(1, 1), by simp, h⟩]
  obtain ⟨o₂, ho2Mem, ho2M⟩ : ∃ o₂ ∈ ({(-1, -1), (1, 0)} : Finset (ℤ × ℤ)), f o₂ ∈ M := by
    rcases ho2 with h | h <;> [exact ⟨(-1, -1), by simp, h⟩; exact ⟨(1, 0), by simp, h⟩]
  obtain ⟨q, hqMem, hqM⟩ : ∃ q ∈ ({(-2, -1), (2, 1)} : Finset (ℤ × ℤ)), f q ∈ M := by
    rcases hq with h | h <;> [exact ⟨(-2, -1), by simp, h⟩; exact ⟨(2, 1), by simp, h⟩]
  refine (base_wrapped_four g hgMem o₁ ho1Mem o₂ ho2Mem q hqMem).trans
    (hex_filter_transfer f hf M {(0, 0), g, o₁, o₂, q}
      (base_wrapped_pts_mem g hgMem o₁ ho1Mem o₂ ho2Mem q hqMem) (fun p hp ↦ ?_))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption

private def torusHexRhombi (R C : ℕ) (c : ℤ × ℤ) : Finset (Finset (ZMod R × ZMod C)) :=
  baseIncidentRhombi.image (Finset.image (torusShift R C (c.1 : ZMod R) (c.2 : ZMod C)))

private lemma torusHexRhombi_subset_winningSets {R C : ℕ} (hR : 0 < R) (hC : 0 < C)
    (c : ℤ × ℤ) : torusHexRhombi R C c ⊆ (toroidalRhombusGridGame R C).winningSets := by
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
  have h1 : ∀ a b : ℤ, (rhombusDir1 a b).image (torusShift R C (c.1 : ZMod R) (c.2 : ZMod C)) ∈
      (toroidalRhombusGridGame R C).winningSets := fun a b ↦ by
    rw [torusShift_rhom1]; exact torusRhom1_mem_winningSets hR hC _ _
  have h2 : ∀ a b : ℤ, (rhombusDir2 a b).image (torusShift R C (c.1 : ZMod R) (c.2 : ZMod C)) ∈
      (toroidalRhombusGridGame R C).winningSets := fun a b ↦ by
    rw [torusShift_rhom2]; exact torusRhom2_mem_winningSets hR hC _ _
  have h3 : ∀ a b : ℤ, (rhombusDir3 a b).image (torusShift R C (c.1 : ZMod R) (c.2 : ZMod C)) ∈
      (toroidalRhombusGridGame R C).winningSets := fun a b ↦ by
    rw [torusShift_rhom3]; exact torusRhom3_mem_winningSets hR hC _ _
  rw [baseIncidentRhombi_def] at he₀
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he₀
  rcases he₀ with ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) |
    (rfl | rfl | rfl | rfl)
  · exact h1 0 0
  · exact h1 (-1) 0
  · exact h1 0 (-1)
  · exact h1 (-1) (-1)
  · exact h2 0 0
  · exact h2 (-1) 0
  · exact h2 (-1) (-1)
  · exact h2 (-2) (-1)
  · exact h3 0 0
  · exact h3 0 (-1)
  · exact h3 (-1) (-1)
  · exact h3 (-1) (-2)

private lemma torusShift_apply_s3 (R C : ℕ) (x : ZMod R) (y : ZMod C) (p : ℤ × ℤ) :
    torusShift R C x y p = (x + p.1, y + p.2) := rfl

private lemma rhomShiftPt_apply_s3 (dx dy : ℤ) (p : ℤ × ℤ) :
    rhomShiftPt dx dy p = (p.1 + dx, p.2 + dy) := rfl

private lemma torusHexRhombi_disj {A B : ℕ} {c₁ c₂ : ℤ × ℤ}
    (h1 : (c₁.1 + 2 * c₁.2) % 8 = 0) (h2 : (c₂.1 + 2 * c₂.2) % 8 = 0)
    (hNe : torusS3Proj (16 * A) (8 * B) c₁ ≠ torusS3Proj (16 * A) (8 * B) c₂) :
    Disjoint (torusHexRhombi (16 * A) (8 * B) c₁) (torusHexRhombi (16 * A) (8 * B) c₂) := by
  rw [Finset.disjoint_left]; intro e he1 he2; apply hNe
  obtain ⟨e₁, he₁B, rfl⟩ := Finset.mem_image.mp he1
  obtain ⟨e₂, he₂B, hEq⟩ := Finset.mem_image.mp he2
  have hc2In : torusS3Proj (16 * A) (8 * B) c₂ ∈
      e₁.image (torusShift (16 * A) (8 * B) (c₁.1 : ZMod (16 * A)) (c₁.2 : ZMod (8 * B))) := by
    rw [← hEq]
    refine Finset.mem_image.mpr ⟨(0, 0), baseIncidentRhombi_origin_mem e₂ he₂B, ?_⟩
    simp [torusShift_apply_s3, torusS3Proj]
  obtain ⟨d, hd, hdEq⟩ := Finset.mem_image.mp hc2In
  have hdMem : d ∈ baseIncidentRhombi.biUnion id := Finset.mem_biUnion.mpr ⟨e₁, he₁B, hd⟩
  have hdEq' := hdEq; rw [torusShift_apply_s3, torusS3Proj, Prod.mk.injEq] at hdEq'
  let π₁ : ZMod (16 * A) →+* ZMod 8 := ZMod.castHom ⟨2 * A, by ring⟩ (ZMod 8)
  let π₂ : ZMod (8 * B) →+* ZMod 8 := ZMod.castHom ⟨B, rfl⟩ (ZMod 8)
  have hMod : ((d.1 + 2 * d.2 : ℤ) : ZMod 8) = 0 := by
    have hX := congrArg π₁ hdEq'.1
    have hY := congrArg π₂ hdEq'.2
    rw [map_add, map_intCast, map_intCast] at hX hY
    have hSum : ((c₁.1 + 2 * c₁.2 : ℤ) : ZMod 8) + ((d.1 + 2 * d.2 : ℤ) : ZMod 8) =
        ((c₂.1 + 2 * c₂.2 : ℤ) : ZMod 8) := by
      calc ((c₁.1 + 2 * c₁.2 : ℤ) : ZMod 8) + ((d.1 + 2 * d.2 : ℤ) : ZMod 8)
          = ((c₁.1 : ZMod 8) + (d.1 : ZMod 8)) + 2 * ((c₁.2 : ZMod 8) + (d.2 : ZMod 8)) := by
            push_cast; ring
        _ = π₁ (c₂.1 : ZMod (16 * A)) + 2 * π₂ (c₂.2 : ZMod (8 * B)) := by rw [hX, hY]
        _ = ((c₂.1 + 2 * c₂.2 : ℤ) : ZMod 8) := by
            rw [map_intCast, map_intCast]; push_cast; ring
    have hz1 : ((c₁.1 + 2 * c₁.2 : ℤ) : ZMod 8) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr (Int.dvd_of_emod_eq_zero h1)
    have hz2 : ((c₂.1 + 2 * c₂.2 : ℤ) : ZMod 8) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr (Int.dvd_of_emod_eq_zero h2)
    rw [hz1, hz2, zero_add] at hSum; exact hSum
  have hd0 : d = (0, 0) := (baseIncidentRhombi_nonzero_mod8 d hdMem).resolve_right
    (fun hdMod ↦ hdMod (Int.emod_eq_zero_of_dvd
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp hMod)))
  rw [← hdEq, hd0]; simp [torusShift_apply_s3, torusS3Proj]

private def planarHexRhombi (cx cy : ℤ) : Finset (Finset (ℤ × ℤ)) :=
  baseIncidentRhombi.image (Finset.image (rhomShiftPt cx cy))

private lemma planarHexRhombi_subset_winningSets {R C : ℕ} {cx cy : ℤ}
    (hx2 : 2 ≤ cx) (hxR : cx < R) (hy2 : 2 ≤ cy) (hyC : cy < C) :
    planarHexRhombi cx cy ⊆ (rhombusGridGame R C).winningSets := by
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
  have hApp : ∀ a b : ℤ, rhomShiftPt cx cy (a, b) = (a + cx, b + cy) := fun _ _ ↦ rfl
  have hS1 : ∀ a b : ℤ, (rhombusDir1 a b).image (rhomShiftPt cx cy) =
      rhombusDir1 (a + cx) (b + cy) := fun a b ↦ by
    simp only [rhombusDir1_def, Finset.image_insert, Finset.image_singleton, hApp, add_right_comm]
  have hS2 : ∀ a b : ℤ, (rhombusDir2 a b).image (rhomShiftPt cx cy) =
      rhombusDir2 (a + cx) (b + cy) := fun a b ↦ by
    simp only [rhombusDir2_def, Finset.image_insert, Finset.image_singleton, hApp, add_right_comm]
  have hS3 : ∀ a b : ℤ, (rhombusDir3 a b).image (rhomShiftPt cx cy) =
      rhombusDir3 (a + cx) (b + cy) := fun a b ↦ by
    simp only [rhombusDir3_def, Finset.image_insert, Finset.image_singleton, hApp, add_right_comm]
  rw [baseIncidentRhombi_def] at he₀
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he₀
  rcases he₀ with ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)) |
    (rfl | rfl | rfl | rfl)
  · rw [hS1]; exact rhombusDir1_mem_winningSets (by omega) (by omega) (by omega) (by omega)
  · rw [hS1]; exact rhombusDir1_mem_winningSets (by omega) (by omega) (by omega) (by omega)
  · rw [hS1]; exact rhombusDir1_mem_winningSets (by omega) (by omega) (by omega) (by omega)
  · rw [hS1]; exact rhombusDir1_mem_winningSets (by omega) (by omega) (by omega) (by omega)
  · rw [hS2]; exact rhombusDir2_mem_winningSets (by omega) (by omega) (by omega) (by omega)
  · rw [hS2]; exact rhombusDir2_mem_winningSets (by omega) (by omega) (by omega) (by omega)
  · rw [hS2]; exact rhombusDir2_mem_winningSets (by omega) (by omega) (by omega) (by omega)
  · rw [hS2]; exact rhombusDir2_mem_winningSets (by omega) (by omega) (by omega) (by omega)
  · rw [hS3]; exact rhombusDir3_mem_winningSets (by omega) (by omega) (by omega) (by omega)
  · rw [hS3]; exact rhombusDir3_mem_winningSets (by omega) (by omega) (by omega) (by omega)
  · rw [hS3]; exact rhombusDir3_mem_winningSets (by omega) (by omega) (by omega) (by omega)
  · rw [hS3]; exact rhombusDir3_mem_winningSets (by omega) (by omega) (by omega) (by omega)

private lemma planarHexRhombi_disj {c₁ c₂ : ℤ × ℤ}
    (h1 : (c₁.1 + 2 * c₁.2) % 8 = 0) (h2 : (c₂.1 + 2 * c₂.2) % 8 = 0) (hNe : c₁ ≠ c₂) :
    Disjoint (planarHexRhombi c₁.1 c₁.2) (planarHexRhombi c₂.1 c₂.2) := by
  rw [Finset.disjoint_left]; intro e he1 he2; apply hNe
  obtain ⟨e₁, he₁B, rfl⟩ := Finset.mem_image.mp he1
  obtain ⟨e₂, he₂B, hEq⟩ := Finset.mem_image.mp he2
  have hc2In : c₂ ∈ e₁.image (rhomShiftPt c₁.1 c₁.2) := by
    rw [← hEq]
    refine Finset.mem_image.mpr ⟨(0, 0), baseIncidentRhombi_origin_mem e₂ he₂B, ?_⟩
    simp [rhomShiftPt_apply_s3]
  obtain ⟨d, hd, hdEq⟩ := Finset.mem_image.mp hc2In
  have hdMem : d ∈ baseIncidentRhombi.biUnion id := Finset.mem_biUnion.mpr ⟨e₁, he₁B, hd⟩
  change (d.1 + c₁.1, d.2 + c₁.2) = c₂ at hdEq
  have hd0 : d = (0, 0) := (baseIncidentRhombi_nonzero_mod8 d hdMem).resolve_right
    (fun hMod ↦ hMod (by have := Prod.ext_iff.mp hdEq; omega))
  rw [← hdEq, hd0]; ext <;> omega

/-! ### 4. Section 5.3, Theorem 13 (`7n / 96 ≤ SC₂(G, 3)`) on Torus and Plane -/

private lemma torusHex_unwrapped_three {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) {cx cy : ℤ}
    (h8 : (cx + 2 * cy) % 8 = 0) (hy : cy % 2 = 0)
    {M : Finset (ZMod (16 * A) × ZMod (8 * B))}
    (hM : (torusRhomS3Pairing A B hA hB).IsTransversal M) :
    3 ≤ ((torusHexRhombi (16 * A) (8 * B) (cx, cy)).filter
      (fun e ↦ 3 ≤ (e ∩ M).card)).card ∨
    3 ≤ ((torusHexRhombi (16 * A) (8 * B) (cx + 2, cy - 1)).filter
      (fun e ↦ 3 ≤ (e ∩ M).card)).card := by
  have hBnd := mem_torusGridBoard (by omega : 0 < 16 * A) (by omega : 0 < 8 * B)
  have hPair : ∀ p q : ℤ × ℤ, rhomS3Inv p = q →
      torusS3Proj (16 * A) (8 * B) p ∈ M ∨ torusS3Proj (16 * A) (8 * B) q ∈ M := by
    intro p q hEq
    have hInv := mem_or_inv_mem_of_isTransversal hM
      (hBnd (torusS3Proj (16 * A) (8 * B) p))
      (hBnd (torusRhomS3Inv A B (torusS3Proj (16 * A) (8 * B) p)))
    rwa [torusRhomS3Inv_proj hA hB, hEq] at hInv
  have hPairAt : ∀ a₁ b₁ a₂ b₂ p₁ q₁ p₂ q₂ : ℤ,
      rhomS3Inv (p₁, q₁) = (p₂, q₂) → a₁ = p₁ → b₁ = q₁ → a₂ = p₂ → b₂ = q₂ →
      torusS3Proj (16 * A) (8 * B) (a₁, b₁) ∈ M ∨
        torusS3Proj (16 * A) (8 * B) (a₂, b₂) ∈ M := by
    intro _ _ _ _ _ _ _ _ hEq h1 h2 h3 h4; subst h1 h2 h3 h4; exact hPair _ _ hEq
  have hInj : ∀ u v, Set.InjOn (torusShift (16 * A) (8 * B) u v)
      (baseIncidentRhombi.biUnion id) := fun u v _ hp _ hq hEq ↦
    baseIncidentRhombi_zmod_inj (by omega) (by omega) hp hq hEq
  have hShift : ∀ u v a b : ℤ,
      torusShift (16 * A) (8 * B) (u : ZMod (16 * A)) (v : ZMod (8 * B)) (a, b) =
        torusS3Proj (16 * A) (8 * B) (u + a, v + b) := fun u v a b ↦ by
    simp [torusShift_apply_s3, torusS3Proj]
  have hSh2 : ∀ a b : ℤ,
      torusShift (16 * A) (8 * B) ((cx + 2 : ℤ) : ZMod (16 * A))
        ((cy - 1 : ℤ) : ZMod (8 * B)) (a, b) =
        torusS3Proj (16 * A) (8 * B) ((cx + 2) + a, (cy - 1) + b) := fun a b ↦ by
    simp [torusShift_apply_s3, torusS3Proj]
  dsimp only [torusHexRhombi]
  rcases hPair (cx, cy) (cx + 2, cy - 1) (rhomS3Inv_center_even h8 hy) with hc1 | hc2
  · left
    refine hex_unwrapped_three
      (torusShift (16 * A) (8 * B) (cx : ZMod (16 * A)) (cy : ZMod (8 * B)))
      (hInj _ _) M ?_ ?_ ?_ ?_
    · rw [hShift, add_zero, add_zero]; exact hc1
    · rw [hShift, hShift]; exact hPairAt _ _ _ _ _ _ _ _ (rhomS3Inv_green h8)
        (by ring) (by ring) (by ring) (by ring)
    · rw [hShift, hShift]; exact hPairAt _ _ _ _ _ _ _ _ (rhomS3Inv_orange1 h8)
        (by ring) (by ring) (by ring) (by ring)
    · rw [hShift, hShift]; exact hPairAt _ _ _ _ _ _ _ _ (rhomS3Inv_orange2 h8)
        (by ring) (by ring) (by ring) (by ring)
  · right
    refine hex_unwrapped_three
      (torusShift (16 * A) (8 * B) ((cx + 2 : ℤ) : ZMod (16 * A)) ((cy - 1 : ℤ) : ZMod (8 * B)))
      (hInj _ _) M ?_ ?_ ?_ ?_
    · rw [hSh2, add_zero, add_zero]; exact hc2
    · rw [hSh2, hSh2]; exact hPairAt _ _ _ _ _ _ _ _
        (rhomS3Inv_green (cx := cx + 2) (cy := cy - 1) (by omega))
        (by ring) (by ring) (by ring) (by ring)
    · rw [hSh2, hSh2]; exact hPairAt _ _ _ _ _ _ _ _
        (rhomS3Inv_orange1 (cx := cx + 2) (cy := cy - 1) (by omega))
        (by ring) (by ring) (by ring) (by ring)
    · rw [hSh2, hSh2]; exact hPairAt _ _ _ _ _ _ _ _
        (rhomS3Inv_orange2 (cx := cx + 2) (cy := cy - 1) (by omega))
        (by ring) (by ring) (by ring) (by ring)

private lemma torusHex_wrapped_four {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) {cx cy : ℤ}
    (h16 : (cx + 2 * cy) % 16 = 0) (hy : cy % 2 = 0)
    {M : Finset (ZMod (16 * A) × ZMod (8 * B))}
    (hM : (torusRhomS3Pairing A B hA hB).IsTransversal M) :
    4 ≤ ((torusHexRhombi (16 * A) (8 * B) (cx, cy)).filter
      (fun e ↦ 3 ≤ (e ∩ M).card)).card ∨
    4 ≤ ((torusHexRhombi (16 * A) (8 * B) (cx + 2, cy - 1)).filter
      (fun e ↦ 3 ≤ (e ∩ M).card)).card := by
  have h8 : (cx + 2 * cy) % 8 = 0 := by omega
  have hBnd := mem_torusGridBoard (by omega : 0 < 16 * A) (by omega : 0 < 8 * B)
  have hPair : ∀ p q : ℤ × ℤ, rhomS3Inv p = q →
      torusS3Proj (16 * A) (8 * B) p ∈ M ∨ torusS3Proj (16 * A) (8 * B) q ∈ M := by
    intro p q hEq
    have hInv := mem_or_inv_mem_of_isTransversal hM
      (hBnd (torusS3Proj (16 * A) (8 * B) p))
      (hBnd (torusRhomS3Inv A B (torusS3Proj (16 * A) (8 * B) p)))
    rwa [torusRhomS3Inv_proj hA hB, hEq] at hInv
  have hPairAt : ∀ a₁ b₁ a₂ b₂ p₁ q₁ p₂ q₂ : ℤ,
      rhomS3Inv (p₁, q₁) = (p₂, q₂) → a₁ = p₁ → b₁ = q₁ → a₂ = p₂ → b₂ = q₂ →
      torusS3Proj (16 * A) (8 * B) (a₁, b₁) ∈ M ∨
        torusS3Proj (16 * A) (8 * B) (a₂, b₂) ∈ M := by
    intro _ _ _ _ _ _ _ _ hEq h1 h2 h3 h4; subst h1 h2 h3 h4; exact hPair _ _ hEq
  have hInj : ∀ u v, Set.InjOn (torusShift (16 * A) (8 * B) u v)
      (baseIncidentRhombi.biUnion id) := fun u v _ hp _ hq hEq ↦
    baseIncidentRhombi_zmod_inj (by omega) (by omega) hp hq hEq
  have hShift : ∀ u v a b : ℤ,
      torusShift (16 * A) (8 * B) (u : ZMod (16 * A)) (v : ZMod (8 * B)) (a, b) =
        torusS3Proj (16 * A) (8 * B) (u + a, v + b) := fun u v a b ↦ by
    simp [torusShift_apply_s3, torusS3Proj]
  have hSh2 : ∀ a b : ℤ,
      torusShift (16 * A) (8 * B) ((cx + 2 : ℤ) : ZMod (16 * A))
        ((cy - 1 : ℤ) : ZMod (8 * B)) (a, b) =
        torusS3Proj (16 * A) (8 * B) ((cx + 2) + a, (cy - 1) + b) := fun a b ↦ by
    simp [torusShift_apply_s3, torusS3Proj]
  dsimp only [torusHexRhombi]
  rcases hPair (cx, cy) (cx + 2, cy - 1) (rhomS3Inv_center_even h8 hy) with hc1 | hc2
  · left
    refine hex_wrapped_four
      (torusShift (16 * A) (8 * B) (cx : ZMod (16 * A)) (cy : ZMod (8 * B)))
      (hInj _ _) M ?_ ?_ ?_ ?_ ?_
    · rw [hShift, add_zero, add_zero]; exact hc1
    · rw [hShift, hShift]; exact hPairAt _ _ _ _ _ _ _ _ (rhomS3Inv_green h8)
        (by ring) (by ring) (by ring) (by ring)
    · rw [hShift, hShift]; exact hPairAt _ _ _ _ _ _ _ _ (rhomS3Inv_orange1 h8)
        (by ring) (by ring) (by ring) (by ring)
    · rw [hShift, hShift]; exact hPairAt _ _ _ _ _ _ _ _ (rhomS3Inv_orange2 h8)
        (by ring) (by ring) (by ring) (by ring)
    · rw [hShift, hShift]; exact hPairAt _ _ _ _ _ _ _ _ (rhomS3Inv_purple h16)
        (by ring) (by ring) (by ring) (by ring)
  · right
    refine hex_wrapped_four
      (torusShift (16 * A) (8 * B) ((cx + 2 : ℤ) : ZMod (16 * A)) ((cy - 1 : ℤ) : ZMod (8 * B)))
      (hInj _ _) M ?_ ?_ ?_ ?_ ?_
    · rw [hSh2, add_zero, add_zero]; exact hc2
    · rw [hSh2, hSh2]; exact hPairAt _ _ _ _ _ _ _ _
        (rhomS3Inv_green (cx := cx + 2) (cy := cy - 1) (by omega))
        (by ring) (by ring) (by ring) (by ring)
    · rw [hSh2, hSh2]; exact hPairAt _ _ _ _ _ _ _ _
        (rhomS3Inv_orange1 (cx := cx + 2) (cy := cy - 1) (by omega))
        (by ring) (by ring) (by ring) (by ring)
    · rw [hSh2, hSh2]; exact hPairAt _ _ _ _ _ _ _ _
        (rhomS3Inv_orange2 (cx := cx + 2) (cy := cy - 1) (by omega))
        (by ring) (by ring) (by ring) (by ring)
    · rw [hSh2, hSh2]; exact hPairAt _ _ _ _ _ _ _ _
        (rhomS3Inv_purple (cx := cx + 2) (cy := cy - 1) (by omega))
        (by ring) (by ring) (by ring) (by ring)

private lemma torusS3_center_proj_inj {A B : ℕ} {a₁ b₁ a₂ b₂ : ℕ} {o₁ o₂ : Fin 4}
    (ha1 : a₁ < A) (hb1 : b₁ < 4 * B) (ha2 : a₂ < A) (hb2 : b₂ < 4 * B)
    (hEq : torusS3Proj (16 * A) (8 * B)
        (16 * (a₁ : ℤ) + ((16 - (4 * (b₁ : ℤ)) % 16) % 16) +
          (if o₁.val = 0 then 0 else if o₁.val = 1 then 2
            else if o₁.val = 2 then 8 else 10),
         2 * (b₁ : ℤ) - (if o₁.val = 1 ∨ o₁.val = 3 then 1 else 0)) =
      torusS3Proj (16 * A) (8 * B)
        (16 * (a₂ : ℤ) + ((16 - (4 * (b₂ : ℤ)) % 16) % 16) +
          (if o₂.val = 0 then 0 else if o₂.val = 1 then 2
            else if o₂.val = 2 then 8 else 10),
         2 * (b₂ : ℤ) - (if o₂.val = 1 ∨ o₂.val = 3 then 1 else 0))) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ o₁ = o₂ := by
  let π₁ : ZMod (16 * A) →+* ZMod 16 := ZMod.castHom ⟨A, rfl⟩ (ZMod 16)
  let σ₂ : ZMod (8 * B) →+* ZMod 2 := ZMod.castHom ⟨4 * B, by ring⟩ (ZMod 2)
  rw [torusS3Proj, torusS3Proj, Prod.mk.injEq] at hEq
  have hOdd : (o₁.val = 1 ∨ o₁.val = 3) ↔ (o₂.val = 1 ∨ o₂.val = 3) := by
    have hs := congrArg σ₂ hEq.2
    rw [map_intCast, map_intCast] at hs
    push_cast at hs
    simp only [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_sub, apply_ite] at hs
    by_cases h1 : o₁.val = 1 ∨ o₁.val = 3 <;> by_cases h2 : o₂.val = 1 ∨ o₂.val = 3
    · exact iff_of_true h1 h2
    · simp only [h1, h2, ↓reduceIte, neg_zero] at hs; exact absurd hs (by decide)
    · simp only [h1, h2, ↓reduceIte, neg_zero] at hs; exact absurd hs (by decide)
    · exact iff_of_false h1 h2
  have hbEq : b₁ = b₂ := by
    have hy : ((2 * b₁ : ℕ) : ZMod (8 * B)) = ((2 * b₂ : ℕ) : ZMod (8 * B)) := by
      have h2' := hEq.2
      by_cases hp1 : o₁.val = 1 ∨ o₁.val = 3
      · have hp2 : o₂.val = 1 ∨ o₂.val = 3 := hOdd.mp hp1
        simp only [hp1, hp2, ↓reduceIte] at h2'
        have h3 := congrArg (· + 1) h2'
        push_cast at h3 ⊢
        simpa [sub_add_cancel] using h3
      · have hp2 : ¬ (o₂.val = 1 ∨ o₂.val = 3) := fun h ↦ hp1 (hOdd.mpr h)
        simp only [hp1, hp2, ↓reduceIte, sub_zero] at h2'
        push_cast at h2' ⊢; exact h2'
    have := zmod_natCast_inj_s3 (by omega : 2 * b₁ < 8 * B) (by omega : 2 * b₂ < 8 * B) hy
    omega
  subst hbEq
  have hoEq : o₁ = o₂ := by
    have hX := congrArg π₁ hEq.1
    rw [map_intCast, map_intCast] at hX
    push_cast at hX
    simp only [show (16 : ZMod 16) = 0 from rfl, zero_mul, zero_add] at hX
    have hX' := add_left_cancel hX
    fin_cases o₁ <;> fin_cases o₂
    all_goals first | rfl | (exfalso; revert hX'; decide)
  subst hoEq
  have hr0 : 0 ≤ (16 - (4 * (b₁ : ℤ)) % 16) % 16 := by omega
  have hr16 : (16 - (4 * (b₁ : ℤ)) % 16) % 16 < 16 := Int.emod_lt_of_pos _ (by omega)
  obtain ⟨r, hrLt, hrZ⟩ :
      ∃ r : ℕ, r < 16 ∧ (r : ℤ) = (16 - (4 * (b₁ : ℤ)) % 16) % 16 :=
    ⟨((16 - (4 * (b₁ : ℤ)) % 16) % 16).toNat, by omega, Int.toNat_of_nonneg hr0⟩
  have haEqZ : ((16 * a₁ + r : ℕ) : ZMod (16 * A)) = ((16 * a₂ + r : ℕ) : ZMod (16 * A)) := by
    have h1' := hEq.1
    push_cast at h1'
    have h1'' := add_right_cancel h1'
    rw [← hrZ] at h1''
    push_cast at h1'' ⊢
    exact h1''
  have haLt1 : 16 * a₁ + r < 16 * A := by omega
  have haLt2 : 16 * a₂ + r < 16 * A := by omega
  have haNat := zmod_natCast_inj_s3 haLt1 haLt2 haEqZ
  exact ⟨by omega, rfl, rfl⟩

/-- **Section 5.3, Theorem 13 on Toroidal Rhombus Grid**:
on `toroidalRhombusGridGame (16 * A) (8 * B)` ($A, B \ge 1$, $n = 384 A B$ rhombi),
$7 n \le 96 \cdot \mathrm{SC}_2(\mathcal{G}, 3)$, $7 n \le 96 \cdot \mathrm{SC}(\mathcal{G}, 3)$,
and $7 n / 96 \le \mathrm{SC}_2(\mathcal{G}, 3)$ with zero boundary error. -/
theorem thm_rhom_pairing_s3_torus {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    7 * (toroidalRhombusGridGame (16 * A) (8 * B)).numWinningSets ≤
      96 * (toroidalRhombusGridGame (16 * A) (8 * B)).pairingScore 3 ∧
    7 * (toroidalRhombusGridGame (16 * A) (8 * B)).numWinningSets ≤
      96 * (toroidalRhombusGridGame (16 * A) (8 * B)).score 3 ∧
    7 * ((toroidalRhombusGridGame (16 * A) (8 * B)).numWinningSets : ℝ) / 96 ≤
      ((toroidalRhombusGridGame (16 * A) (8 * B)).pairingScore 3 : ℝ) := by
  let G := toroidalRhombusGridGame (16 * A) (8 * B)
  let P := torusRhomS3Pairing A B hA hB
  let I := Finset.range A ×ˢ Finset.range (4 * B)
  let center : ℕ × ℕ → Fin 4 → ℤ × ℤ := fun ab o ↦
    (16 * (ab.1 : ℤ) + ((16 - (4 * (ab.2 : ℤ)) % 16) % 16) +
      (if o.val = 0 then 0 else if o.val = 1 then 2 else if o.val = 2 then 8 else 10),
     2 * (ab.2 : ℤ) - (if o.val = 1 ∨ o.val = 3 then 1 else 0))
  have hMod8 : ∀ ab o, ((center ab o).1 + 2 * (center ab o).2) % 8 = 0 := fun ab o ↦ by
    fin_cases o <;> dsimp [center] <;> omega
  have hMod16 : ∀ ab, ((center ab 0).1 + 2 * (center ab 0).2) % 16 = 0 := fun ab ↦ by
    dsimp [center]; omega
  let W : ℕ × ℕ → Finset (Finset (ZMod (16 * A) × ZMod (8 * B))) := fun ab ↦
    torusHexRhombi (16 * A) (8 * B) (center ab 0) ∪
    torusHexRhombi (16 * A) (8 * B) (center ab 1) ∪
    torusHexRhombi (16 * A) (8 * B) (center ab 2) ∪
    torusHexRhombi (16 * A) (8 * B) (center ab 3)
  have hWin : ∀ ab ∈ I, W ab ⊆ G.winningSets := fun ab _ ↦
    Finset.union_subset (Finset.union_subset (Finset.union_subset
      (torusHexRhombi_subset_winningSets (by omega) (by omega) _)
      (torusHexRhombi_subset_winningSets (by omega) (by omega) _))
      (torusHexRhombi_subset_winningSets (by omega) (by omega) _))
      (torusHexRhombi_subset_winningSets (by omega) (by omega) _)
  have hProjNe : ∀ {ab₁ ab₂ : ℕ × ℕ} {o₁ o₂ : Fin 4},
      ab₁ ∈ I → ab₂ ∈ I → (ab₁, o₁) ≠ (ab₂, o₂) →
      torusS3Proj (16 * A) (8 * B) (center ab₁ o₁) ≠
        torusS3Proj (16 * A) (8 * B) (center ab₂ o₂) := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ o₁ o₂ hab1 hab2 hne hEq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab1 hab2
    have hRes := torusS3_center_proj_inj hab1.1 hab1.2 hab2.1 hab2.2 hEq
    apply hne; exact Prod.ext (Prod.ext hRes.1 hRes.2.1) hRes.2.2
  have hStarDisj : ∀ {ab₁ ab₂ : ℕ × ℕ} {o₁ o₂ : Fin 4},
      ab₁ ∈ I → ab₂ ∈ I → (ab₁, o₁) ≠ (ab₂, o₂) →
      Disjoint (torusHexRhombi (16 * A) (8 * B) (center ab₁ o₁))
        (torusHexRhombi (16 * A) (8 * B) (center ab₂ o₂)) := fun hab1 hab2 hne ↦
    torusHexRhombi_disj (hMod8 _ _) (hMod8 _ _) (hProjNe hab1 hab2 hne)
  have hWinDisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint W := fun ab₁ h1 ab₂ h2 hne ↦ by
    rw [Finset.mem_coe] at h1 h2; dsimp only [Function.onFun, W]
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩ <;>
    refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩ <;>
    exact hStarDisj h1 h2 (fun h ↦ hne (congrArg Prod.fst h))
  have hBlock : ∀ ab ∈ I, ∀ M : Finset (ZMod (16 * A) × ZMod (8 * B)),
      P.IsTransversal M → 7 ≤ ((W ab).filter (fun e ↦ 3 ≤ (e ∩ M).card)).card := by
    intro ab hab M hM
    let fS : Fin 4 → Finset (Finset (ZMod (16 * A) × ZMod (8 * B))) := fun o ↦
      (torusHexRhombi (16 * A) (8 * B) (center ab o)).filter (fun e ↦ 3 ≤ (e ∩ M).card)
    have hD01 : Disjoint (fS 0) (fS 1) :=
      (hStarDisj hab hab (by simp)).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hD23 : Disjoint (fS 2) (fS 3) :=
      (hStarDisj hab hab (by simp)).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hD01_23 : Disjoint (fS 0 ∪ fS 1) (fS 2 ∪ fS 3) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr
          ⟨(hStarDisj hab hab (by simp)).mono (Finset.filter_subset _ _)
            (Finset.filter_subset _ _),
           (hStarDisj hab hab (by simp)).mono (Finset.filter_subset _ _)
            (Finset.filter_subset _ _)⟩,
         Finset.disjoint_union_right.mpr
          ⟨(hStarDisj hab hab (by simp)).mono (Finset.filter_subset _ _)
            (Finset.filter_subset _ _),
           (hStarDisj hab hab (by simp)).mono (Finset.filter_subset _ _)
            (Finset.filter_subset _ _)⟩⟩
    have hSubW : (fS 0 ∪ fS 1) ∪ (fS 2 ∪ fS 3) ⊆ (W ab).filter (fun e ↦ 3 ≤ (e ∩ M).card) := by
      intro e he
      simp only [Finset.mem_union, fS, Finset.mem_filter, W] at he ⊢
      rcases he with (⟨h, hc⟩ | ⟨h, hc⟩) | (⟨h, hc⟩ | ⟨h, hc⟩)
      · exact ⟨Or.inl (Or.inl (Or.inl h)), hc⟩
      · exact ⟨Or.inl (Or.inl (Or.inr h)), hc⟩
      · exact ⟨Or.inl (Or.inr h), hc⟩
      · exact ⟨Or.inr h, hc⟩
    have hCardEq : ((fS 0 ∪ fS 1) ∪ (fS 2 ∪ fS 3)).card =
        (fS 0).card + (fS 1).card + ((fS 2).card + (fS 3).card) := by
      rw [Finset.card_union_of_disjoint hD01_23, Finset.card_union_of_disjoint hD01,
        Finset.card_union_of_disjoint hD23]
    have hc01 : center ab 1 = ((center ab 0).1 + 2, (center ab 0).2 - 1) := by
      dsimp [center]; ext <;> omega
    have hc23 : center ab 3 = ((center ab 2).1 + 2, (center ab 2).2 - 1) := by
      dsimp [center]; ext <;> omega
    have hWrap : 4 ≤ (fS 0).card ∨ 4 ≤ (fS 1).card := by
      have hW4 := torusHex_wrapped_four hA hB (hMod16 ab) (by dsimp [center]; omega) hM
      dsimp only [fS]; rw [hc01]; exact hW4
    have hUnwrap : 3 ≤ (fS 2).card ∨ 3 ≤ (fS 3).card := by
      have hU3 := torusHex_unwrapped_three hA hB (hMod8 ab 2) (by dsimp [center]; omega) hM
      dsimp only [fS]; rw [hc23]; exact hU3
    have h7 : 7 ≤ (fS 0).card + (fS 1).card + ((fS 2).card + (fS 3).card) := by omega
    exact h7.trans (hCardEq ▸ Finset.card_le_card hSubW)
  have hScore := G.le_pairingScore_of_disjoint_winningSetBlocks P I W 3 (fun _ ↦ 7)
    hWin hWinDisj hBlock
  rw [Finset.sum_const, smul_eq_mul,
    show I.card = 4 * (A * B) by simp [I, Finset.card_product]; ring] at hScore
  have hNum : G.numWinningSets = 384 * (A * B) := by
    change (toroidalRhombusGridGame (16 * A) (8 * B)).numWinningSets = 384 * (A * B)
    rw [toroidalRhombusGridGame_numWinningSets (by omega) (by omega)]; ring
  have hP : 7 * G.numWinningSets ≤ 96 * G.pairingScore 3 := by omega
  have hS := hP.trans (Nat.mul_le_mul_left 96 (G.obs_two_pairingScore_le 3))
  have hR : ((7 * G.numWinningSets : ℕ) : ℝ) ≤ ((96 * G.pairingScore 3 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hP
  push_cast at hR; exact ⟨hP, hS, by linarith⟩

/-- **Section 5.3, Theorem 13 Dual Upper Bound on Toroidal Rhombus Grid**:
on `toroidalRhombusGridGame (16 * A) (8 * B)` ($A, B \ge 1$), Observation 1 duality gives
$96 \cdot \mathrm{SC}(\mathcal{G}, 2) \le 89 n$ and $\mathrm{SC}(\mathcal{G}, 2) \le 89 n / 96$. -/
theorem thm_rhom_s2_upper_torus {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    96 * (toroidalRhombusGridGame (16 * A) (8 * B)).score 2 ≤
      89 * (toroidalRhombusGridGame (16 * A) (8 * B)).numWinningSets ∧
    ((toroidalRhombusGridGame (16 * A) (8 * B)).score 2 : ℝ) ≤
      89 * ((toroidalRhombusGridGame (16 * A) (8 * B)).numWinningSets : ℝ) / 96 := by
  let G := toroidalRhombusGridGame (16 * A) (8 * B)
  have hUnif : G.IsUniform 4 := toroidalRhombusGridGame_isUniform (by omega) (by omega)
  have hNat : 96 * G.score 2 ≤ 89 * G.numWinningSets :=
    mul_score_le_of_mul_le_pairingScore hUnif (by omega) rfl (by omega : 89 + 7 = 96)
      (thm_rhom_pairing_s3_torus hA hB).1
  have hReal : ((96 * G.score 2 : ℕ) : ℝ) ≤ ((89 * G.numWinningSets : ℕ) : ℝ) :=
    Nat.cast_le.mpr hNat
  push_cast at hReal; exact ⟨hNat, by linarith⟩

private lemma planar_pair_mem {R C : ℕ} {M : Finset (ℤ × ℤ)}
    (hM : (rhomS3Pairing R C).IsTransversal M) {u v : ℤ × ℤ} (hEq : rhomS3Inv u = v)
    (hu1 : 0 ≤ u.1) (hu2 : u.1 < R + 2) (hu3 : 0 ≤ u.2) (hu4 : u.2 < C + 2)
    (hv1 : 0 ≤ v.1) (hv2 : v.1 < R + 2) (hv3 : 0 ≤ v.2) (hv4 : v.2 < C + 2) :
    u ∈ M ∨ v ∈ M := by
  have huB : u ∈ (rhombusGridGame R C).board := by rw [mem_rhombusGridBoard]; omega
  have hvB : v ∈ (rhombusGridGame R C).board := by rw [mem_rhombusGridBoard]; omega
  have hInv := mem_or_inv_mem_of_isTransversal hM huB (hEq ▸ hvB)
  rwa [hEq] at hInv

private lemma planarHex_unwrapped_three {R C : ℕ} {cx cy : ℤ}
    (hxL : 2 ≤ cx) (hx2R : cx + 2 < R) (hyL : 2 ≤ cy) (hyR : cy < C)
    (h8 : (cx + 2 * cy) % 8 = 0) (hy : cy % 2 = 0)
    {M : Finset (ℤ × ℤ)} (hM : (rhomS3Pairing R C).IsTransversal M) :
    3 ≤ ((planarHexRhombi cx cy).filter (fun e ↦ 3 ≤ (e ∩ M).card)).card ∨
    3 ≤ ((planarHexRhombi (cx + 2) (cy - 1)).filter (fun e ↦ 3 ≤ (e ∩ M).card)).card := by
  have hInj : ∀ u v : ℤ, Set.InjOn (rhomShiftPt u v) (baseIncidentRhombi.biUnion id) :=
    fun u v _ _ _ _ h ↦ (rhomShiftPt u v).injective h
  have hShift : ∀ u v a b : ℤ, rhomShiftPt u v (a, b) = (u + a, v + b) :=
    fun _ _ _ _ ↦ Prod.ext (add_comm _ _) (add_comm _ _)
  have hPairAt : ∀ a₁ b₁ a₂ b₂ p₁ q₁ p₂ q₂ : ℤ,
      rhomS3Inv (p₁, q₁) = (p₂, q₂) → a₁ = p₁ → b₁ = q₁ → a₂ = p₂ → b₂ = q₂ →
      0 ≤ p₁ → p₁ < R + 2 → 0 ≤ q₁ → q₁ < C + 2 →
      0 ≤ p₂ → p₂ < R + 2 → 0 ≤ q₂ → q₂ < C + 2 →
      (a₁, b₁) ∈ M ∨ (a₂, b₂) ∈ M := by
    intro _ _ _ _ _ _ _ _ hEq h1 h2 h3 h4 u1 u2 u3 u4 v1 v2 v3 v4
    subst h1 h2 h3 h4; exact planar_pair_mem hM hEq u1 u2 u3 u4 v1 v2 v3 v4
  have hpC := planar_pair_mem hM (rhomS3Inv_center_even h8 hy)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only [planarHexRhombi]
  rcases hpC with hc0 | hc1
  · left; refine hex_unwrapped_three (rhomShiftPt cx cy) (hInj cx cy) M ?_ ?_ ?_ ?_
    · rw [hShift, add_zero, add_zero]; exact hc0
    · rw [hShift, hShift]; exact hPairAt _ _ _ _ _ _ _ _ (rhomS3Inv_green h8)
        (by ring) (by ring) (by ring) (by ring)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [hShift, hShift]; exact hPairAt _ _ _ _ _ _ _ _ (rhomS3Inv_orange1 h8)
        (by ring) (by ring) (by ring) (by ring)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [hShift, hShift]; exact hPairAt _ _ _ _ _ _ _ _ (rhomS3Inv_orange2 h8)
        (by ring) (by ring) (by ring) (by ring)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · right
    refine hex_unwrapped_three (rhomShiftPt (cx + 2) (cy - 1)) (hInj (cx + 2) (cy - 1)) M
      ?_ ?_ ?_ ?_
    · rw [hShift, add_zero, add_zero]; exact hc1
    · rw [hShift, hShift]; exact hPairAt _ _ _ _ _ _ _ _
        (rhomS3Inv_green (cx := cx + 2) (cy := cy - 1) (by omega))
        (by ring) (by ring) (by ring) (by ring)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [hShift, hShift]; exact hPairAt _ _ _ _ _ _ _ _
        (rhomS3Inv_orange1 (cx := cx + 2) (cy := cy - 1) (by omega))
        (by ring) (by ring) (by ring) (by ring)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [hShift, hShift]; exact hPairAt _ _ _ _ _ _ _ _
        (rhomS3Inv_orange2 (cx := cx + 2) (cy := cy - 1) (by omega))
        (by ring) (by ring) (by ring) (by ring)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma planarHex_wrapped_four {R C : ℕ} {cx cy : ℤ}
    (hxL : 2 ≤ cx) (hx2R : cx + 2 < R) (hyL : 2 ≤ cy) (hyR : cy < C)
    (h16 : (cx + 2 * cy) % 16 = 0) (hy : cy % 2 = 0)
    {M : Finset (ℤ × ℤ)} (hM : (rhomS3Pairing R C).IsTransversal M) :
    4 ≤ ((planarHexRhombi cx cy).filter (fun e ↦ 3 ≤ (e ∩ M).card)).card ∨
    4 ≤ ((planarHexRhombi (cx + 2) (cy - 1)).filter (fun e ↦ 3 ≤ (e ∩ M).card)).card := by
  have h8 : (cx + 2 * cy) % 8 = 0 := by omega
  have hInj : ∀ u v : ℤ, Set.InjOn (rhomShiftPt u v) (baseIncidentRhombi.biUnion id) :=
    fun u v _ _ _ _ h ↦ (rhomShiftPt u v).injective h
  have hShift : ∀ u v a b : ℤ, rhomShiftPt u v (a, b) = (u + a, v + b) :=
    fun _ _ _ _ ↦ Prod.ext (add_comm _ _) (add_comm _ _)
  have hPairAt : ∀ a₁ b₁ a₂ b₂ p₁ q₁ p₂ q₂ : ℤ,
      rhomS3Inv (p₁, q₁) = (p₂, q₂) → a₁ = p₁ → b₁ = q₁ → a₂ = p₂ → b₂ = q₂ →
      0 ≤ p₁ → p₁ < R + 2 → 0 ≤ q₁ → q₁ < C + 2 →
      0 ≤ p₂ → p₂ < R + 2 → 0 ≤ q₂ → q₂ < C + 2 →
      (a₁, b₁) ∈ M ∨ (a₂, b₂) ∈ M := by
    intro _ _ _ _ _ _ _ _ hEq h1 h2 h3 h4 u1 u2 u3 u4 v1 v2 v3 v4
    subst h1 h2 h3 h4; exact planar_pair_mem hM hEq u1 u2 u3 u4 v1 v2 v3 v4
  have hpC := planar_pair_mem hM (rhomS3Inv_center_even h8 hy)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only [planarHexRhombi]
  rcases hpC with hc0 | hc1
  · left; refine hex_wrapped_four (rhomShiftPt cx cy) (hInj cx cy) M ?_ ?_ ?_ ?_ ?_
    · rw [hShift, add_zero, add_zero]; exact hc0
    · rw [hShift, hShift]; exact hPairAt _ _ _ _ _ _ _ _ (rhomS3Inv_green h8)
        (by ring) (by ring) (by ring) (by ring)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [hShift, hShift]; exact hPairAt _ _ _ _ _ _ _ _ (rhomS3Inv_orange1 h8)
        (by ring) (by ring) (by ring) (by ring)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [hShift, hShift]; exact hPairAt _ _ _ _ _ _ _ _ (rhomS3Inv_orange2 h8)
        (by ring) (by ring) (by ring) (by ring)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [hShift, hShift]; exact hPairAt _ _ _ _ _ _ _ _ (rhomS3Inv_purple h16)
        (by ring) (by ring) (by ring) (by ring)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · right
    refine hex_wrapped_four (rhomShiftPt (cx + 2) (cy - 1)) (hInj (cx + 2) (cy - 1)) M
      ?_ ?_ ?_ ?_ ?_
    · rw [hShift, add_zero, add_zero]; exact hc1
    · rw [hShift, hShift]; exact hPairAt _ _ _ _ _ _ _ _
        (rhomS3Inv_green (cx := cx + 2) (cy := cy - 1) (by omega))
        (by ring) (by ring) (by ring) (by ring)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [hShift, hShift]; exact hPairAt _ _ _ _ _ _ _ _
        (rhomS3Inv_orange1 (cx := cx + 2) (cy := cy - 1) (by omega))
        (by ring) (by ring) (by ring) (by ring)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [hShift, hShift]; exact hPairAt _ _ _ _ _ _ _ _
        (rhomS3Inv_orange2 (cx := cx + 2) (cy := cy - 1) (by omega))
        (by ring) (by ring) (by ring) (by ring)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [hShift, hShift]; exact hPairAt _ _ _ _ _ _ _ _
        (rhomS3Inv_purple (cx := cx + 2) (cy := cy - 1) (by omega))
        (by ring) (by ring) (by ring) (by ring)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- **Section 5.3, Theorem 13 on Finite Planar Rhombus Grid**:
for all $R, C \in \mathbb{N}$,
$7 n \le 96 \cdot \mathrm{SC}_2(\mathcal{G}_\lozenge, 3) + 567 (R + C)$ and
$7 n \le 96 \cdot \mathrm{SC}(\mathcal{G}_\lozenge, 3) + 567 (R + C)$. -/
theorem thm_rhom_pairing_s3_planar (R C : ℕ) :
    7 * (rhombusGridGame R C).numWinningSets ≤
      96 * (rhombusGridGame R C).pairingScore 3 + 567 * (R + C) ∧
    7 * (rhombusGridGame R C).numWinningSets ≤
      96 * (rhombusGridGame R C).score 3 + 567 * (R + C) := by
  have hMain : 7 * (rhombusGridGame R C).numWinningSets ≤
      96 * (rhombusGridGame R C).pairingScore 3 + 567 * (R + C) := by
    rw [rhombusGridGame_numWinningSets]
    by_cases hRC : R < 12 ∨ C < 3
    · rcases hRC with hR | hC <;> nlinarith
    push Not at hRC; obtain ⟨hR12, hC3⟩ := hRC
    let q := (R - 12) / 16; let p := (C - 3) / 2
    let I := Finset.range q ×ˢ Finset.range p
    let P := rhomS3Pairing R C
    let center : ℕ × ℕ → Fin 4 → ℤ × ℤ := fun ab o ↦
      (16 * (ab.1 : ℤ) + 2 + ((16 - (4 * (ab.2 : ℤ) + 10) % 16) % 16) +
        (if o.val = 0 then 0 else if o.val = 1 then 2 else if o.val = 2 then 8 else 10),
       2 * (ab.2 : ℤ) + 4 - (if o.val = 1 ∨ o.val = 3 then 1 else 0))
    have hMod8 : ∀ ab o, ((center ab o).1 + 2 * (center ab o).2) % 8 = 0 := fun ab o ↦ by
      fin_cases o <;> dsimp [center] <;> omega
    have hMod16 : ∀ ab, ((center ab 0).1 + 2 * (center ab 0).2) % 16 = 0 := fun ab ↦ by
      dsimp [center]; omega
    have hBnd : ∀ ab ∈ I, ∀ o : Fin 4,
        2 ≤ (center ab o).1 ∧ (center ab o).1 < R ∧
        2 ≤ (center ab o).2 ∧ (center ab o).2 < C := fun ⟨a, b⟩ hab o ↦ by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
      have hqLe : 16 * q ≤ R - 12 := Nat.mul_div_le (R - 12) 16
      have hpLe : 2 * p ≤ C - 3 := Nat.mul_div_le (C - 3) 2
      fin_cases o <;> dsimp [center] <;> omega
    let W : ℕ × ℕ → Finset (Finset (ℤ × ℤ)) := fun ab ↦
      planarHexRhombi (center ab 0).1 (center ab 0).2 ∪
      planarHexRhombi (center ab 1).1 (center ab 1).2 ∪
      planarHexRhombi (center ab 2).1 (center ab 2).2 ∪
      planarHexRhombi (center ab 3).1 (center ab 3).2
    have hWin : ∀ ab ∈ I, W ab ⊆ (rhombusGridGame R C).winningSets := fun ab hab ↦
      Finset.union_subset (Finset.union_subset (Finset.union_subset
        (planarHexRhombi_subset_winningSets (hBnd ab hab 0).1 (hBnd ab hab 0).2.1
          (hBnd ab hab 0).2.2.1 (hBnd ab hab 0).2.2.2)
        (planarHexRhombi_subset_winningSets (hBnd ab hab 1).1 (hBnd ab hab 1).2.1
          (hBnd ab hab 1).2.2.1 (hBnd ab hab 1).2.2.2))
        (planarHexRhombi_subset_winningSets (hBnd ab hab 2).1 (hBnd ab hab 2).2.1
          (hBnd ab hab 2).2.2.1 (hBnd ab hab 2).2.2.2))
        (planarHexRhombi_subset_winningSets (hBnd ab hab 3).1 (hBnd ab hab 3).2.1
          (hBnd ab hab 3).2.2.1 (hBnd ab hab 3).2.2.2)
    have hCenterInj : ∀ {ab₁ ab₂ : ℕ × ℕ} {o₁ o₂ : Fin 4},
        center ab₁ o₁ = center ab₂ o₂ → ab₁ = ab₂ ∧ o₁ = o₂ := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ o₁ o₂ hEq
      rw [Prod.mk.injEq] at hEq
      have hbEq : b₁ = b₂ := by
        fin_cases o₁ <;> fin_cases o₂ <;> dsimp [center] at hEq <;> omega
      subst hbEq
      have hoEq : o₁ = o₂ := by
        fin_cases o₁ <;> fin_cases o₂ <;> dsimp [center] at hEq <;> omega
      subst hoEq
      have haEq : a₁ = a₂ := by
        fin_cases o₁ <;> dsimp [center] at hEq <;> omega
      exact ⟨Prod.ext haEq rfl, rfl⟩
    have hStarDisj : ∀ {ab₁ ab₂ : ℕ × ℕ} {o₁ o₂ : Fin 4}, (ab₁, o₁) ≠ (ab₂, o₂) →
        Disjoint (planarHexRhombi (center ab₁ o₁).1 (center ab₁ o₁).2)
          (planarHexRhombi (center ab₂ o₂).1 (center ab₂ o₂).2) := fun hne ↦
      planarHexRhombi_disj (hMod8 _ _) (hMod8 _ _) fun hEq ↦ by
        have h := hCenterInj hEq; exact hne (Prod.ext h.1 h.2)
    have hWinDisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint W := fun _ _ _ _ hne ↦ by
      dsimp only [Function.onFun, W]
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩ <;>
      refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩ <;>
      exact hStarDisj (fun h ↦ hne (congrArg Prod.fst h))
    have hBlock : ∀ ab ∈ I, ∀ M : Finset (ℤ × ℤ), P.IsTransversal M →
        7 ≤ ((W ab).filter (fun e ↦ 3 ≤ (e ∩ M).card)).card := fun ab hab M hM ↦ by
      let fS : Fin 4 → Finset (Finset (ℤ × ℤ)) := fun o ↦
        (planarHexRhombi (center ab o).1 (center ab o).2).filter (fun e ↦ 3 ≤ (e ∩ M).card)
      have hc01 : center ab 1 = ((center ab 0).1 + 2, (center ab 0).2 - 1) := by
        dsimp [center]; ext <;> omega
      have hc23 : center ab 3 = ((center ab 2).1 + 2, (center ab 2).2 - 1) := by
        dsimp [center]; ext <;> omega
      have hWrap : 4 ≤ (fS 0).card ∨ 4 ≤ (fS 1).card := by
        have hx0L := (hBnd ab hab 0).1
        have hx1R : (center ab 0).1 + 2 < R := by
          have := (hBnd ab hab 1).2.1; rw [hc01] at this; exact this
        have hy0L := (hBnd ab hab 0).2.2.1
        have hy0R := (hBnd ab hab 0).2.2.2
        have hW4 := planarHex_wrapped_four hx0L hx1R hy0L hy0R (hMod16 ab)
          (by dsimp [center]; omega) hM
        dsimp only [fS]; rw [hc01]; exact hW4
      have hUnwrap : 3 ≤ (fS 2).card ∨ 3 ≤ (fS 3).card := by
        have hx2L := (hBnd ab hab 2).1
        have hx3R : (center ab 2).1 + 2 < R := by
          have := (hBnd ab hab 3).2.1; rw [hc23] at this; exact this
        have hy2L := (hBnd ab hab 2).2.2.1
        have hy2R := (hBnd ab hab 2).2.2.2
        have hU3 := planarHex_unwrapped_three hx2L hx3R hy2L hy2R (hMod8 ab 2)
          (by dsimp [center]; omega) hM
        dsimp only [fS]; rw [hc23]; exact hU3
      have hD01 : Disjoint (fS 0) (fS 1) :=
        (hStarDisj (by simp)).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hD23 : Disjoint (fS 2) (fS 3) :=
        (hStarDisj (by simp)).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hD01_23 : Disjoint (fS 0 ∪ fS 1) (fS 2 ∪ fS 3) :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr
            ⟨(hStarDisj (by simp)).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _),
             (hStarDisj (by simp)).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)⟩,
           Finset.disjoint_union_right.mpr
            ⟨(hStarDisj (by simp)).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _),
             (hStarDisj (by simp)).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)⟩⟩
      have hSubW : (fS 0 ∪ fS 1) ∪ (fS 2 ∪ fS 3) ⊆ (W ab).filter (fun e ↦ 3 ≤ (e ∩ M).card) := by
        intro e he
        simp only [Finset.mem_union, fS, Finset.mem_filter, W] at he ⊢
        rcases he with (⟨h, hc⟩ | ⟨h, hc⟩) | (⟨h, hc⟩ | ⟨h, hc⟩)
        · exact ⟨Or.inl (Or.inl (Or.inl h)), hc⟩
        · exact ⟨Or.inl (Or.inl (Or.inr h)), hc⟩
        · exact ⟨Or.inl (Or.inr h), hc⟩
        · exact ⟨Or.inr h, hc⟩
      have hCardEq : ((fS 0 ∪ fS 1) ∪ (fS 2 ∪ fS 3)).card =
          (fS 0).card + (fS 1).card + ((fS 2).card + (fS 3).card) := by
        rw [Finset.card_union_of_disjoint hD01_23, Finset.card_union_of_disjoint hD01,
          Finset.card_union_of_disjoint hD23]
      have h7 : 7 ≤ (fS 0).card + (fS 1).card + ((fS 2).card + (fS 3).card) := by omega
      exact h7.trans (hCardEq ▸ Finset.card_le_card hSubW)
    have hScore := (rhombusGridGame R C).le_pairingScore_of_disjoint_winningSetBlocks
      P I W 3 (fun _ ↦ 7) hWin hWinDisj hBlock
    rw [Finset.sum_const, smul_eq_mul,
      show I.card = q * p by simp [I, Finset.card_product]] at hScore
    have hr : R ≤ 16 * q + 27 := by dsimp [q]; omega
    have hc : C ≤ 2 * p + 4 := by dsimp [p]; omega
    have hqLe : 16 * q ≤ R - 12 := by dsimp [q]; omega
    have hpLe : 2 * p ≤ C - 3 := by dsimp [p]; omega
    have hProd := Nat.mul_le_mul hr hc
    zify [hR12, hC3] at hProd hqLe hpLe ⊢
    nlinarith
  exact ⟨hMain, hMain.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left 96 ((rhombusGridGame R C).obs_two_pairingScore_le 3)) _)⟩

/-- **Section 5.3, Theorem 13 Dual Upper Bound on Finite Planar Rhombus Grid**:
for all $R, C \in \mathbb{N}$,
$96 \cdot \mathrm{SC}(\mathcal{G}_\lozenge, 2) \le 89 n + 567 (R + C)$. -/
theorem thm_rhom_s2_upper_planar (R C : ℕ) :
    96 * (rhombusGridGame R C).score 2 ≤
      89 * (rhombusGridGame R C).numWinningSets + 567 * (R + C) :=
  mul_score_le_of_mul_le_pairingScore_add (rhombusGridGame_isUniform R C) (by omega) rfl
    (by omega : 89 + 7 = 96) (thm_rhom_pairing_s3_planar R C).1

/-- Asymptotic $o(n)$ form of **Theorem 13** and its dual $s = 2$ bound on finite planar rhombus
grids: for every $\varepsilon > 0$ and sufficiently large $R, C$,
$(7/96 - \varepsilon) n \le \mathrm{SC}_2(\mathcal{G}_\lozenge, 3) \le
\mathrm{SC}(\mathcal{G}_\lozenge, 3)$ and
$\mathrm{SC}(\mathcal{G}_\lozenge, 2) \le (89/96 + \varepsilon) n$. -/
theorem thm_rhom_s3_s2_planar_asymp :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ R C : ℕ, N ≤ R → N ≤ C →
      (7 / 96 - ε) * ((rhombusGridGame R C).numWinningSets : ℝ) ≤
        ((rhombusGridGame R C).pairingScore 3 : ℝ) ∧
      (7 / 96 - ε) * ((rhombusGridGame R C).numWinningSets : ℝ) ≤
        ((rhombusGridGame R C).score 3 : ℝ) ∧
      ((rhombusGridGame R C).score 2 : ℝ) ≤
        (89 / 96 + ε) * ((rhombusGridGame R C).numWinningSets : ℝ) := by
  intro ε hε
  obtain ⟨N, hN⟩ := planar_err_le_s3 567 96 (by omega) hε
  refine ⟨N, fun R C hR hC ↦ ?_⟩
  have hErr := hN R C hR hC
  have hP : ((7 * (rhombusGridGame R C).numWinningSets : ℕ) : ℝ) ≤
      ((96 * (rhombusGridGame R C).pairingScore 3 + 567 * (R + C) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (thm_rhom_pairing_s3_planar R C).1
  have hS : ((7 * (rhombusGridGame R C).numWinningSets : ℕ) : ℝ) ≤
      ((96 * (rhombusGridGame R C).score 3 + 567 * (R + C) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (thm_rhom_pairing_s3_planar R C).2
  have hD : ((96 * (rhombusGridGame R C).score 2 : ℕ) : ℝ) ≤
      ((89 * (rhombusGridGame R C).numWinningSets + 567 * (R + C) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (thm_rhom_s2_upper_planar R C)
  push_cast at hP hS hD hErr; exact ⟨by linarith, by linarith, by linarith⟩

end Papers.arxiv_2603_05007
