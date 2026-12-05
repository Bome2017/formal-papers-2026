module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Yuling Li, Zhaojun Lan, Gennian Ge,
   "Bounds and Constructions of Codes for Ordered Composite DNA Sequences", arXiv:2602.16406
   (v1), https://arxiv.org/abs/2602.16406. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2602_16406.Defs
public import Papers.arxiv_2602_16406.DeletionCodes
public import Papers.arxiv_2602_16406.SubstitutionCodes1

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonbinary $1$-Composite-Error Correcting Codes

Formalization of the nonbinary $1$-CECC portion ($q > 2$) of Section 6.2 of *Bounds and
Constructions of Codes for Ordered Composite DNA Sequences* (`arXiv:2602.16406v1`):
1. **Nonbinary $1$-CECC syndrome decoding and existential bound (`Lemma 6.2`, `Corollary 6.2`)**:
   three syndromes `q1Syn1`, `q1Syn2`, `q1Syn3`, explicit decoder `q1CECCDecode`, `IsTotalSubCECC 1`
   proof, and pigeonhole redundancy bound `≤ log_{Q_{q,k}}(p₁ p₂ (2q - 1))`.
2. **Explicit systematic nonbinary $1$-CECC (`Construction 6.1`, `Theorem 6.2`) & erratum**:
   repaired systematic encoder `phiOneS` (summing over the `m` information digits and packing
   `(a₂, a₃)` as a `0`-based integer in `Fin (p₁ * p₂)`), `IsTotalSubCECC 1` proof, explicit
   decoder `decPhiOneS`, exact redundancy `2 + ⌈log_{Q_{q,k}}(p₁ p₂)⌉`, and compiling
   counterexample `phiOneS_oneBased_overflow_345` for line 1633's `[1, p₁ p₂]` range.

## Main declarations

* `q1Syn1`, `q1Syn2`, `q1Syn3`, `q1CECCDecode`, `q1CECCDecode_eq`, `codeQ1CECC`,
  `isTotalSubCECC_codeQ1CECC`, `exists_codeQ1CECC_redundancy_le`: Lemma 6.2 and Corollary 6.2.
* `phiOneSDelta`, `phiOneSLen`, `phiOneS`, `codePhiOneS`, `phiOneS_infoPos`, `phiOneS_injective`,
  `decPhiOneS`, `decPhiOneS_phiOneS`, `isTotalSubCECC_codePhiOneS`, `codeRedundancy_codePhiOneS`,
  `phiOneS_oneBased_overflow_345`: Construction 6.1, Theorem 6.2, and erratum counterexample.

## Source correspondence

* `main.tex`, Section 6.2 (`\label{lem_q1CECC}` through
  `\label{theo:1-CECC}`, lines 1568–1643).

## Formalization notes

* In `arXiv:2602.16406v1` (Section 6.2, line 1633, `Construction 6.1`), mapping `(a₂, a₃) ∈ Z_{p₁} ×
  Z_{p₂}` to a `1`-based integer in `[1, p₁ p₂]` and encoding it into `Δ = ⌈log_{Q_{q,k}}(p₁ p₂)⌉`
  digits base `Q_{q,k}` overflows when `p₁ p₂ = Q_{q,k}^Δ` (for instance at `q = 3, k = 4, m = 5,
  p₁ = 5, p₂ = 3`, where `Q_{3,4} = 15 = p₁ p₂`, `Δ = 1`, and `a(x) = 15` is not `< 15`). Using
  the `m` information digits in `a₃` (line 1633 prints `n`) and `0`-based packing in
  `Fin (p₁ * p₂)` repairs `Construction 6.1`.
-/

@[expose] public section

namespace Papers.arxiv_2602_16406

open Finset

/-! ### 1. Nonbinary `1`-CECC syndromes and existential bound (`Lemma 6.2`, `Corollary 6.2`) -/

section Lemma62

/-- First syndrome of `Lemma 6.2`: total symbol sum modulo `2q - 1`. -/
def q1Syn1 {q k n : ℕ} (y : Fin k → Fin n → Fin q) : ZMod (2 * q - 1) :=
  ((∑ i : Fin k, ∑ j : Fin n, (y i j).val : ℕ) : ZMod (2 * q - 1))

theorem q1Syn1_def {q k n : ℕ} (y : Fin k → Fin n → Fin q) :
    q1Syn1 y = ((∑ i : Fin k, ∑ j : Fin n, (y i j).val : ℕ) : ZMod (2 * q - 1)) :=
  rfl

/-- Second syndrome of `Lemma 6.2`: sum of row VT syndromes modulo `p₁`. -/
def q1Syn2 {q k n p₁ : ℕ} (y : Fin k → Fin n → Fin q) : ZMod p₁ :=
  ((∑ i : Fin k, finVT (y i) : ℕ) : ZMod p₁)

theorem q1Syn2_def {q k n p₁ : ℕ} (y : Fin k → Fin n → Fin q) :
    q1Syn2 y = ((∑ i : Fin k, finVT (y i) : ℕ) : ZMod p₁) :=
  rfl

/-- Third syndrome of `Lemma 6.2`: quadratic weight syndrome modulo `p₂`. -/
def q1Syn3 {q k n p₂ : ℕ} (y : Fin k → Fin n → Fin q) : ZMod p₂ :=
  ((∑ j : Fin n, ∑ l : Fin q, l.val ^ 2 * letterWeight l (fun i ↦ y i j) : ℕ) : ZMod p₂)

theorem q1Syn3_def {q k n p₂ : ℕ} (y : Fin k → Fin n → Fin q) :
    q1Syn3 y =
      ((∑ j : Fin n, ∑ l : Fin q, l.val ^ 2 * letterWeight l (fun i ↦ y i j) : ℕ) : ZMod p₂) :=
  rfl

private lemma q1Syn3_eq_sum_sq {q k n p₂ : ℕ} (y : Fin k → Fin n → Fin q) :
    q1Syn3 (p₂ := p₂) y = ((∑ j : Fin n, ∑ i : Fin k, (y i j).val ^ 2 : ℕ) : ZMod p₂) := by
  simp only [q1Syn3_def]
  refine congrArg (Nat.cast : ℕ → ZMod p₂) (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact (sum_sq_eq_sum_sq_mul_letterWeight (fun i ↦ y i j)).symm

/-- Computable decoder for `Lemma 6.2` (`lem_q1CECC`). -/
def q1CECCDecode (q k n p₁ p₂ : ℕ) (hq : 0 < q) (a₁ : ZMod (2 * q - 1))
    (a₂ : ZMod p₁) (a₃ : ZMod p₂) (y : Fin k → Fin n → Fin q) : OrderedSeq q k n :=
  let Δ₁ : ZMod (2 * q - 1) := q1Syn1 y - a₁
  let δ : ℤ := if Δ₁.val < q then (Δ₁.val : ℤ) else (Δ₁.val : ℤ) - (2 * q - 1 : ℤ)
  if δ = 0 then seqFromRows hq y
  else
    let badCols : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
      ¬ Monotone (fun i ↦ y i j)
    if hbad : badCols.Nonempty then
      let j := badCols.min' hbad
      let invs : Finset (Fin (k - 1)) := Finset.univ.filter fun r : Fin (k - 1) ↦
        y ⟨r.val + 1, by omega⟩ j < y ⟨r.val, by omega⟩ j
      if hinv : invs.Nonempty then
        let r := invs.min' hinv
        let i : Fin k := if 0 < δ then ⟨r.val, by omega⟩ else ⟨r.val + 1, by omega⟩
        let v : ℤ := ((y i j).val : ℤ) - δ
        if hv : 0 ≤ v ∧ v < q then
          seqFromRows hq (fun i' j' ↦ if i' = i ∧ j' = j then ⟨v.toNat, by omega⟩ else y i' j')
        else seqFromRows hq y
      else seqFromRows hq y
    else
      let Δ₂ : ZMod p₁ := q1Syn2 y - a₂
      let jMod : ℕ := (Δ₂ * (δ : ZMod p₁)⁻¹).val
      let jIdx : ℕ := if jMod = 0 then p₁ - 1 else jMod - 1
      if hj : jIdx < n then
        let j : Fin n := ⟨jIdx, hj⟩
        let Δ₃ : ZMod p₂ := q1Syn3 y - a₃
        let α : ℕ := ((2 : ZMod p₂)⁻¹ * (Δ₃ * (δ : ZMod p₂)⁻¹ - (δ : ZMod p₂))).val
        if hα : α < q then
          let candRows : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦
            ((y i j).val : ℤ) = (α : ℤ) + δ
          if hcand : candRows.Nonempty then
            let i := if 0 < δ then candRows.min' hcand else candRows.max' hcand
            seqFromRows hq (fun i' j' ↦ if i' = i ∧ j' = j then ⟨α, hα⟩ else y i' j')
          else seqFromRows hq y
        else seqFromRows hq y
      else seqFromRows hq y

private lemma exists_adjacent_inversion_of_not_monotone {q k : ℕ} {v : Fin k → Fin q}
    (hnot : ¬ Monotone v) :
    ∃ r : Fin (k - 1), v ⟨r.val + 1, by omega⟩ < v ⟨r.val, by omega⟩ := by
  by_contra hall
  push Not at hall
  refine hnot fun i₁ i₂ hii ↦ ?_
  set d := i₂.val - i₁.val
  have hd : i₂.val = i₁.val + d := by have : i₁.val ≤ i₂.val := hii; omega
  suffices ∀ t : ℕ, ∀ a b : Fin k, b.val = a.val + t → v a ≤ v b from this d i₁ i₂ hd
  intro t
  induction t with
  | zero => intro a b hab; have hba : a = b := Fin.ext hab.symm; rw [hba]
  | succ t ih =>
    intro a b hab
    let m : Fin k := ⟨a.val + t, by have := b.isLt; omega⟩
    have hm1 : v a ≤ v m := ih a m rfl
    have hm2 : v m ≤ v b := by
      let r : Fin (k - 1) := ⟨a.val + t, by have := b.isLt; omega⟩
      have hb_eq : b = (⟨r.val + 1, by omega⟩ : Fin k) := Fin.ext (by dsimp [r]; omega)
      rw [hb_eq]
      exact hall r
    exact hm1.trans hm2

/-- **Lemma 6.2** (`lem_q1CECC`): for `q > 2`, `k ≥ 2`, `n ≥ q`, and primes `p₁ ≥ n`, `p₂ ≥ q`,
`q1CECCDecode` recovers `c` from any `y` within total Hamming distance `≤ 1`. -/
theorem q1CECCDecode_eq {q k n p₁ p₂ : ℕ} (hq : 2 < q) (_hk : 2 ≤ k) (hn : q ≤ n)
    (hp₁ : p₁.Prime) (hnp₁ : n ≤ p₁) (hp₂ : p₂.Prime) (hqp₂ : q ≤ p₂)
    {c : OrderedSeq q k n} {y : Fin k → Fin n → Fin q}
    (hy : ∑ i : Fin k, hammingDist (seqRow c i) (y i) ≤ 1) :
    q1CECCDecode q k n p₁ p₂ (by omega)
      (q1Syn1 (seqRow c)) (q1Syn2 (seqRow c)) (q1Syn3 (seqRow c)) y = c := by
  have hp₁_fact : Fact p₁.Prime := ⟨hp₁⟩
  have hp₂_fact : Fact p₂.Prime := ⟨hp₂⟩
  have : NeZero (2 * q - 1) := ⟨by omega⟩
  rcases (sum_hammingDist_le_one_iff c y).mp hy with heq | ⟨i₀, j₀, hne0, hout⟩
  · have hyeq : y = seqRow c := funext fun i ↦ funext fun j ↦ heq i j
    have hΔ₁ : q1Syn1 y - q1Syn1 (seqRow c) = 0 := by rw [hyeq, sub_self]
    have hδ0 : (if (q1Syn1 y - q1Syn1 (seqRow c)).val < q then
        ((q1Syn1 y - q1Syn1 (seqRow c)).val : ℤ)
        else ((q1Syn1 y - q1Syn1 (seqRow c)).val : ℤ) - (2 * q - 1 : ℤ)) = 0 := by
      rw [hΔ₁, ZMod.val_zero, ite_eq_left (by omega)]; simp
    dsimp only [q1CECCDecode]
    rw [ite_eq_left hδ0, hyeq, seqFromRows_seqRow]
  · set δ_true : ℤ := ((y i₀ j₀).val : ℤ) - ((c j₀).vec i₀).val
    have hδ_ne : δ_true ≠ 0 := fun h ↦ hne0 (Fin.ext (by omega))
    have hδ_abs : δ_true.natAbs < q := by
      have := (y i₀ j₀).isLt; have := ((c j₀).vec i₀).isLt; omega
    have hΔ₁_eq : q1Syn1 y - q1Syn1 (seqRow c) = (δ_true : ZMod (2 * q - 1)) := by
      have hsub := sum_coord_sub_eq hout (fun _ _ a ↦ (a.val : ℤ))
      change (q1Syn1 y : ZMod (2 * q - 1)) - q1Syn1 (seqRow c) = (δ_true : ZMod (2 * q - 1))
      simp only [q1Syn1_def, Nat.cast_sum]
      have hcz := congrArg (Int.cast : ℤ → ZMod (2 * q - 1)) hsub
      push_cast at hcz
      simpa [δ_true, seqRow_apply] using hcz
    have hδ_rec :
        (if (q1Syn1 y - q1Syn1 (seqRow c)).val < q then
          ((q1Syn1 y - q1Syn1 (seqRow c)).val : ℤ)
          else ((q1Syn1 y - q1Syn1 (seqRow c)).val : ℤ) - (2 * q - 1 : ℤ)) = δ_true := by
      rw [hΔ₁_eq]
      rcases lt_or_gt_of_ne hδ_ne with hneg | hpos
      · have hcast : (δ_true : ZMod (2 * q - 1)) =
            (((2 * q - 1 + δ_true).toNat : ℕ) : ZMod (2 * q - 1)) := by
          rw [show (((2 * q - 1 + δ_true).toNat : ℕ) : ZMod (2 * q - 1)) =
              (((2 * q - 1 + δ_true).toNat : ℤ) : ZMod (2 * q - 1)) from by push_cast; rfl,
            ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
          refine ⟨1, ?_⟩
          have : ((2 * q - 1 + δ_true).toNat : ℤ) = 2 * q - 1 + δ_true := by omega
          omega
        have hlt_m : (2 * q - 1 + δ_true).toNat < 2 * q - 1 := by omega
        have hval : (δ_true : ZMod (2 * q - 1)).val = (2 * q - 1 + δ_true).toNat := by
          rw [hcast, ZMod.val_natCast_of_lt hlt_m]
        rw [hval, ite_eq_right (by omega)]
        omega
      · have hcast : (δ_true : ZMod (2 * q - 1)) = ((δ_true.toNat : ℕ) : ZMod (2 * q - 1)) := by
          rw [show ((δ_true.toNat : ℕ) : ZMod (2 * q - 1)) =
              ((δ_true.toNat : ℤ) : ZMod (2 * q - 1)) from by push_cast; rfl]
          congr 1; omega
        have hlt_m : δ_true.toNat < 2 * q - 1 := by omega
        have hval : (δ_true : ZMod (2 * q - 1)).val = δ_true.toNat := by
          rw [hcast, ZMod.val_natCast_of_lt hlt_m]
        rw [hval, ite_eq_left (by omega)]
        omega
    let badCols : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
      ¬ Monotone (fun i ↦ y i j)
    dsimp only [q1CECCDecode]
    rw [ite_eq_right (by rw [hδ_rec]; exact hδ_ne)]
    change (if hbad : badCols.Nonempty then _ else _) = c
    by_cases hbad : badCols.Nonempty
    · rw [dite_eq_left hbad]
      have hbad_sub : badCols ⊆ {j₀} := fun j hj ↦ by
        rw [Finset.mem_singleton]
        by_contra hjne
        have hmono : Monotone (fun i ↦ y i j) := by
          have hcol : (fun i ↦ y i j) = (c j).vec := funext fun i ↦
            hout i j (fun h ↦ hjne (congrArg Prod.snd h))
          rw [hcol]; exact (c j).mono
        exact (Finset.mem_filter.mp hj).2 hmono
      have hj_eq : badCols.min' hbad = j₀ :=
        Finset.mem_singleton.mp (hbad_sub (Finset.min'_mem badCols hbad))
      have hnot_mono : ¬ Monotone (fun i ↦ y i (badCols.min' hbad)) :=
        (Finset.mem_filter.mp (Finset.min'_mem badCols hbad)).2
      obtain ⟨r₀, hr₀⟩ := exists_adjacent_inversion_of_not_monotone hnot_mono
      have hinv : (Finset.univ.filter fun r : Fin (k - 1) ↦
          y ⟨r.val + 1, by omega⟩ (badCols.min' hbad) <
            y ⟨r.val, by omega⟩ (badCols.min' hbad)).Nonempty :=
        ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩⟩
      rw [dite_eq_left hinv]
      set invs := Finset.univ.filter fun r : Fin (k - 1) ↦
        y ⟨r.val + 1, by omega⟩ (badCols.min' hbad) <
          y ⟨r.val, by omega⟩ (badCols.min' hbad)
      set r := invs.min' hinv
      have hr_inv : y ⟨r.val + 1, by omega⟩ j₀ < y ⟨r.val, by omega⟩ j₀ := by
        rw [← hj_eq]
        exact (Finset.mem_filter.mp (Finset.min'_mem invs hinv)).2
      have hmono_c : (c j₀).vec ⟨r.val, by omega⟩ ≤ (c j₀).vec ⟨r.val + 1, by omega⟩ := by
        have := r.isLt
        exact (c j₀).mono (Fin.le_def.mpr (by dsimp; omega))
      have hi_cases : i₀ = ⟨r.val, by omega⟩ ∨ i₀ = ⟨r.val + 1, by omega⟩ := by
        by_contra hneither
        push Not at hneither
        have h1 := hout ⟨r.val, by omega⟩ j₀ (fun h ↦ hneither.1 (congrArg Prod.fst h).symm)
        have h2 := hout ⟨r.val + 1, by omega⟩ j₀ (fun h ↦ hneither.2 (congrArg Prod.fst h).symm)
        rw [h1, h2] at hr_inv
        exact absurd hmono_c (not_le_of_gt hr_inv)
      have hi_eq : (if 0 < δ_true then (⟨r.val, by omega⟩ : Fin k) else ⟨r.val + 1, by omega⟩) =
          i₀ := by
        split_ifs with hpos
        · rcases hi_cases with hi1 | hi2
          · exact hi1.symm
          · exfalso
            have hne1 : (⟨r.val, by omega⟩ : Fin k) ≠ i₀ := by
              intro h; have := congrArg Fin.val (h.trans hi2); simp at this
            have h1 := hout ⟨r.val, by omega⟩ j₀ (fun h ↦ hne1 (congrArg Prod.fst h))
            have hlt_c : ((c j₀).vec i₀).val < (y i₀ j₀).val := by omega
            have h2 : (y ⟨r.val + 1, by omega⟩ j₀).val = (y i₀ j₀).val := by rw [hi2]
            have h1' : (y ⟨r.val, by omega⟩ j₀).val = ((c j₀).vec ⟨r.val, by omega⟩).val := by
              rw [h1]
            have hm' : ((c j₀).vec ⟨r.val, by omega⟩).val ≤ ((c j₀).vec i₀).val := by
              rw [hi2]; exact hmono_c
            have hr_val : (y ⟨r.val + 1, by omega⟩ j₀).val < (y ⟨r.val, by omega⟩ j₀).val := hr_inv
            omega
        · rcases hi_cases with hi1 | hi2
          · exfalso
            have hne2 : (⟨r.val + 1, by omega⟩ : Fin k) ≠ i₀ := by
              intro h; have := congrArg Fin.val (h.trans hi1); simp at this
            have h2 := hout ⟨r.val + 1, by omega⟩ j₀ (fun h ↦ hne2 (congrArg Prod.fst h))
            have hlt_c : (y i₀ j₀).val < ((c j₀).vec i₀).val := by omega
            have h1 : (y ⟨r.val, by omega⟩ j₀).val = (y i₀ j₀).val := by rw [hi1]
            have h2' : (y ⟨r.val + 1, by omega⟩ j₀).val = ((c j₀).vec ⟨r.val + 1, by omega⟩).val :=
              by rw [h2]
            have hm' : ((c j₀).vec i₀).val ≤ ((c j₀).vec ⟨r.val + 1, by omega⟩).val := by
              rw [hi1]; exact hmono_c
            have hr_val : (y ⟨r.val + 1, by omega⟩ j₀).val < (y ⟨r.val, by omega⟩ j₀).val := hr_inv
            omega
          · exact hi2.symm
      set δ := if (q1Syn1 y - q1Syn1 (seqRow c)).val < q then
        ((q1Syn1 y - q1Syn1 (seqRow c)).val : ℤ)
        else ((q1Syn1 y - q1Syn1 (seqRow c)).val : ℤ) - (2 * q - 1 : ℤ)
      set j := badCols.min' hbad
      set i := if 0 < δ then (⟨r.val, by omega⟩ : Fin k) else ⟨r.val + 1, by omega⟩
      have hi_eq' : i = i₀ := by dsimp only [i]; rw [hδ_rec]; exact hi_eq
      have hv_eq : ((y i j).val : ℤ) - δ = ((c j₀).vec i₀).val := by
        rw [hi_eq', hj_eq, hδ_rec]; dsimp [δ_true]; omega
      have hv_bounds : 0 ≤ ((y i j).val : ℤ) - δ ∧ ((y i j).val : ℤ) - δ < q := by
        rw [hv_eq]; exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr ((c j₀).vec i₀).isLt⟩
      rw [dite_eq_left hv_bounds]
      have hrows : (fun i' j' ↦ if i' = i ∧ j' = j then
          (⟨(((y i j).val : ℤ) - δ).toNat, by omega⟩ : Fin q) else y i' j') = seqRow c := by
        ext i' j'
        by_cases hij : i' = i₀ ∧ j' = j₀
        · rcases hij with ⟨rfl, rfl⟩
          have hc1 : i' = i ∧ j' = j := ⟨hi_eq'.symm, hj_eq.symm⟩
          simp only [hc1, and_self, ↓reduceIte, seqRow_apply]
          rw [hv_eq]
          simp [hc1.1, hc1.2]
        · have hc2 : ¬ (i' = i ∧ j' = j) := fun ⟨h1, h2⟩ ↦ hij ⟨h1.trans hi_eq', h2.trans hj_eq⟩
          simp only [hc2, ↓reduceIte, seqRow_apply]
          exact congrArg Fin.val (hout i' j' (fun h ↦ hij (Prod.ext_iff.mp h)))
      change seqFromRows (by omega) _ = c
      rw [hrows, seqFromRows_seqRow]
    · rw [dite_eq_right hbad]
      have hδ_p₁ : (δ_true : ZMod p₁) ≠ 0 := intCast_zmod_ne_zero hδ_ne (by omega)
      have hΔ₂_eq : q1Syn2 (p₁ := p₁) y - q1Syn2 (p₁ := p₁) (seqRow c) =
          ((j₀.val + 1 : ℕ) : ZMod p₁) * (δ_true : ZMod p₁) := by
        have hsub := sum_coord_sub_eq hout (fun _ j a ↦ (j.val + 1 : ℤ) * (a.val : ℤ))
        simp only [q1Syn2_def, finVT_def, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hz : ((∑ i : Fin k, ∑ j : Fin n, ((j.val : ℤ) + 1) * (y i j).val) -
            ∑ i : Fin k, ∑ j : Fin n, ((j.val : ℤ) + 1) * ((c j).vec i).val) =
            ((j₀.val : ℤ) + 1) * δ_true := by
          simpa [δ_true, mul_sub] using hsub
        have hcz := congrArg (Int.cast : ℤ → ZMod p₁) hz
        push_cast at hcz
        simpa [seqRow_apply] using hcz
      have hjMod_eq : (q1Syn2 (p₁ := p₁) y - q1Syn2 (p₁ := p₁) (seqRow c)) *
          (δ_true : ZMod p₁)⁻¹ = ((j₀.val + 1 : ℕ) : ZMod p₁) := by
        rw [hΔ₂_eq, mul_assoc, mul_inv_cancel₀ hδ_p₁, mul_one]
      have hjIdx_eq : (if ((q1Syn2 (p₁ := p₁) y - q1Syn2 (p₁ := p₁) (seqRow c)) *
          (δ_true : ZMod p₁)⁻¹).val = 0 then p₁ - 1 else
          ((q1Syn2 (p₁ := p₁) y - q1Syn2 (p₁ := p₁) (seqRow c)) *
          (δ_true : ZMod p₁)⁻¹).val - 1) = j₀.val := by
        rw [hjMod_eq]
        have hjlt : j₀.val < n := j₀.isLt
        by_cases hlast : j₀.val + 1 = p₁
        · rw [hlast, ZMod.natCast_self, ZMod.val_zero, ite_eq_left rfl]; omega
        · have hlt_p₁ : j₀.val + 1 < p₁ := by omega
          rw [ZMod.val_natCast_of_lt hlt_p₁, ite_eq_right (by omega)]; omega
      set δ := if (q1Syn1 y - q1Syn1 (seqRow c)).val < q then
        ((q1Syn1 y - q1Syn1 (seqRow c)).val : ℤ)
        else ((q1Syn1 y - q1Syn1 (seqRow c)).val : ℤ) - (2 * q - 1 : ℤ)
      set jMod : ℕ := ((q1Syn2 (p₁ := p₁) y - q1Syn2 (p₁ := p₁) (seqRow c)) * (δ : ZMod p₁)⁻¹).val
      set jIdx : ℕ := if jMod = 0 then p₁ - 1 else jMod - 1
      have hjIdx' : jIdx = j₀.val := by
        have hjMod_rec : jMod = ((q1Syn2 (p₁ := p₁) y - q1Syn2 (p₁ := p₁) (seqRow c)) *
            (δ_true : ZMod p₁)⁻¹).val := by simp only [jMod, hδ_rec]
        simpa [jIdx, hjMod_rec] using hjIdx_eq
      have hj_lt : jIdx < n := by rw [hjIdx']; exact j₀.isLt
      rw [dite_eq_left hj_lt]
      have hfin_j : (⟨jIdx, hj_lt⟩ : Fin n) = j₀ := Fin.ext hjIdx'
      have hδ_p₂ : (δ_true : ZMod p₂) ≠ 0 := intCast_zmod_ne_zero hδ_ne (by omega)
      have h2_p₂ : (2 : ZMod p₂) ≠ 0 := by
        simpa using intCast_zmod_ne_zero (p := p₂) (x := (2 : ℤ)) (by decide) (by omega)
      set α₀ := ((c j₀).vec i₀).val
      have hΔ₃_eq : q1Syn3 (p₂ := p₂) y - q1Syn3 (p₂ := p₂) (seqRow c) =
          (2 * (α₀ : ZMod p₂) + (δ_true : ZMod p₂)) * (δ_true : ZMod p₂) := by
        rw [q1Syn3_eq_sum_sq, q1Syn3_eq_sum_sq]
        have hsub := sum_coord_sub_eq hout (fun _ _ a ↦ (a.val : ℤ) ^ 2)
        have hswap₁ : (∑ j : Fin n, ∑ i : Fin k, (y i j).val ^ 2) =
            ∑ i : Fin k, ∑ j : Fin n, (y i j).val ^ 2 := Finset.sum_comm
        have hswap₂ : (∑ j : Fin n, ∑ i : Fin k, (seqRow c i j).val ^ 2) =
            ∑ i : Fin k, ∑ j : Fin n, (seqRow c i j).val ^ 2 := Finset.sum_comm
        rw [hswap₁, hswap₂]
        have hz : ((∑ i : Fin k, ∑ j : Fin n, ((y i j).val : ℤ) ^ 2) -
            ∑ i : Fin k, ∑ j : Fin n, (((c j).vec i).val : ℤ) ^ 2) =
            (2 * (α₀ : ℤ) + δ_true) * δ_true := by
          rw [hsub]
          change ((y i₀ j₀).val : ℤ) ^ 2 - (α₀ : ℤ) ^ 2 = (2 * (α₀ : ℤ) + δ_true) * δ_true
          dsimp [δ_true, α₀]; ring
        have hcz := congrArg (Int.cast : ℤ → ZMod p₂) hz
        push_cast at hcz
        simpa [seqRow_apply] using hcz
      have hα_zmod : (2 : ZMod p₂)⁻¹ *
          ((q1Syn3 (p₂ := p₂) y - q1Syn3 (p₂ := p₂) (seqRow c)) * (δ_true : ZMod p₂)⁻¹ -
            (δ_true : ZMod p₂)) = (α₀ : ZMod p₂) := by
        rw [hΔ₃_eq, mul_assoc, mul_inv_cancel₀ hδ_p₂, mul_one]
        calc (2 : ZMod p₂)⁻¹ * (2 * (α₀ : ZMod p₂) + (δ_true : ZMod p₂) - (δ_true : ZMod p₂))
            = ((2 : ZMod p₂)⁻¹ * 2) * (α₀ : ZMod p₂) := by ring
          _ = (α₀ : ZMod p₂) := by rw [inv_mul_cancel₀ h2_p₂, one_mul]
      have hα_lt_p₂ : α₀ < p₂ := lt_of_lt_of_le ((c j₀).vec i₀).isLt hqp₂
      set α : ℕ := ((2 : ZMod p₂)⁻¹ *
        ((q1Syn3 (p₂ := p₂) y - q1Syn3 (p₂ := p₂) (seqRow c)) * (δ : ZMod p₂)⁻¹ -
          (δ : ZMod p₂))).val
      have hα_eq : α = α₀ := by
        dsimp only [α]
        rw [hδ_rec, hα_zmod, ZMod.val_natCast_of_lt hα_lt_p₂]
      have hα_lt_q : α < q := by rw [hα_eq]; exact ((c j₀).vec i₀).isLt
      rw [dite_eq_left hα_lt_q]
      have hi₀_cand : ((y i₀ ⟨jIdx, hj_lt⟩).val : ℤ) = (α : ℤ) + δ := by
        rw [hfin_j, hα_eq, hδ_rec]; dsimp [δ_true, α₀]; omega
      set candRows := Finset.univ.filter fun i : Fin k ↦
        ((y i ⟨jIdx, hj_lt⟩).val : ℤ) = (α : ℤ) + δ
      have hcand : candRows.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_cand⟩⟩
      rw [dite_eq_left hcand]
      have hi_eq : (if 0 < δ then candRows.min' hcand else candRows.max' hcand) = i₀ := by
        split_ifs with hpos
        · refine le_antisymm (Finset.min'_le candRows i₀
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_cand⟩)) ?_
          by_contra hnot
          have hlt := lt_of_not_ge hnot
          have hmem := (Finset.mem_filter.mp (Finset.min'_mem candRows hcand)).2
          have hyc := hout (candRows.min' hcand) j₀ (fun h ↦ (ne_of_lt hlt) (congrArg Prod.fst h))
          have hval : ((c j₀).vec (candRows.min' hcand)).val ≤ α₀ := (c j₀).mono hlt.le
          rw [hfin_j, hα_eq, hδ_rec] at hmem
          rw [← hyc] at hval; omega
        · refine le_antisymm ?_ (Finset.le_max' candRows i₀
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_cand⟩))
          by_contra hnot
          have hlt := lt_of_not_ge hnot
          have hmem := (Finset.mem_filter.mp (Finset.max'_mem candRows hcand)).2
          have hyc := hout (candRows.max' hcand) j₀ (fun h ↦ (ne_of_gt hlt) (congrArg Prod.fst h))
          have hval : α₀ ≤ ((c j₀).vec (candRows.max' hcand)).val := (c j₀).mono hlt.le
          rw [hfin_j, hα_eq, hδ_rec] at hmem
          rw [← hyc] at hval; omega
      set iSel := if 0 < δ then candRows.min' hcand else candRows.max' hcand
      have hrows : (fun i' j' ↦ if i' = iSel ∧ j' = ⟨jIdx, hj_lt⟩ then
          (⟨α, hα_lt_q⟩ : Fin q) else y i' j') = seqRow c := by
        ext i' j'
        by_cases hij : i' = i₀ ∧ j' = j₀
        · rcases hij with ⟨rfl, rfl⟩
          have hc1 : i' = iSel ∧ j' = ⟨jIdx, hj_lt⟩ := ⟨hi_eq.symm, hfin_j.symm⟩
          rw [ite_eq_left hc1, seqRow_apply]
          exact hα_eq
        · have hc2 : ¬ (i' = iSel ∧ j' = ⟨jIdx, hj_lt⟩) :=
            fun ⟨h1, h2⟩ ↦ hij ⟨h1.trans hi_eq, h2.trans hfin_j⟩
          simp only [hc2, ↓reduceIte, seqRow_apply]
          exact congrArg Fin.val (hout i' j' (fun h ↦ hij (Prod.ext_iff.mp h)))
      change seqFromRows (by omega) _ = c
      rw [hrows, seqFromRows_seqRow]

/-- Syndrome-defined nonbinary `1`-CECC (`Corollary 6.2`). -/
def codeQ1CECC (q k n p₁ p₂ : ℕ) (a₁ : ZMod (2 * q - 1)) (a₂ : ZMod p₁) (a₃ : ZMod p₂) :
    Finset (OrderedSeq q k n) :=
  Finset.univ.filter fun c ↦
    q1Syn1 (seqRow c) = a₁ ∧ q1Syn2 (seqRow c) = a₂ ∧ q1Syn3 (seqRow c) = a₃

@[simp]
theorem mem_codeQ1CECC_iff {q k n p₁ p₂ : ℕ} {a₁ : ZMod (2 * q - 1)} {a₂ : ZMod p₁} {a₃ : ZMod p₂}
    {c : OrderedSeq q k n} :
    c ∈ codeQ1CECC q k n p₁ p₂ a₁ a₂ a₃ ↔
      q1Syn1 (seqRow c) = a₁ ∧ q1Syn2 (seqRow c) = a₂ ∧ q1Syn3 (seqRow c) = a₃ := by
  simp only [codeQ1CECC, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Corollary 6.2** (`cor_q1CECC2`, error correction): `codeQ1CECC` is a `1`-CECC. -/
theorem isTotalSubCECC_codeQ1CECC {q k n p₁ p₂ : ℕ} (hq : 2 < q) (hk : 2 ≤ k) (hn : q ≤ n)
    (hp₁ : p₁.Prime) (hnp₁ : n ≤ p₁) (hp₂ : p₂.Prime) (hqp₂ : q ≤ p₂)
    (a₁ : ZMod (2 * q - 1)) (a₂ : ZMod p₁) (a₃ : ZMod p₂) :
    IsTotalSubCECC 1 (codeQ1CECC q k n p₁ p₂ a₁ a₂ a₃) := by
  intro c₁ hc₁ c₂ hc₂ y hy₁ hy₂
  obtain ⟨h1a, h2a, h3a⟩ := mem_codeQ1CECC_iff.mp hc₁
  obtain ⟨h1b, h2b, h3b⟩ := mem_codeQ1CECC_iff.mp hc₂
  have d₁ := q1CECCDecode_eq hq hk hn hp₁ hnp₁ hp₂ hqp₂ hy₁
  have d₂ := q1CECCDecode_eq hq hk hn hp₁ hnp₁ hp₂ hqp₂ hy₂
  rw [h1a, h2a, h3a] at d₁
  rw [h1b, h2b, h3b] at d₂
  exact d₁.symm.trans d₂

/-- **Corollary 6.2** (`cor_q1CECC2`, redundancy bound): there exist `(a₁, a₂, a₃)` such that
`codeQ1CECC` has redundancy at most `log_{Q_{q,k}}(p₁ p₂ (2q - 1))`. -/
theorem exists_codeQ1CECC_redundancy_le {q k n p₁ p₂ : ℕ} (hq : 2 < q) (hk : 2 ≤ k) (hn : q ≤ n)
    (hp₁ : p₁.Prime) (hnp₁ : n ≤ p₁) (hp₂ : p₂.Prime) (hqp₂ : q ≤ p₂) :
    ∃ (a₁ : ZMod (2 * q - 1)) (a₂ : ZMod p₁) (a₃ : ZMod p₂),
      IsTotalSubCECC 1 (codeQ1CECC q k n p₁ p₂ a₁ a₂ a₃) ∧
      0 < (codeQ1CECC q k n p₁ p₂ a₁ a₂ a₃).card ∧
      codeRedundancy q k n (codeQ1CECC q k n p₁ p₂ a₁ a₂ a₃) ≤
        Real.logb (alphabetSize q k : ℝ) ((p₁ * p₂ * (2 * q - 1) : ℕ) : ℝ) := by
  have : NeZero (2 * q - 1) := ⟨by omega⟩
  have : NeZero p₁ := ⟨hp₁.pos.ne'⟩
  have : NeZero p₂ := ⟨hp₂.pos.ne'⟩
  let f : OrderedSeq q k n → ZMod (2 * q - 1) × ZMod p₁ × ZMod p₂ :=
    fun c ↦ (q1Syn1 (seqRow c), q1Syn2 (seqRow c), q1Syn3 (seqRow c))
  obtain ⟨⟨a₁, a₂, a₃⟩, hpos, hred⟩ :=
    exists_codeRedundancy_le_of_partition (q := q) (k := k) (n := n) (by omega) (by omega) f
  have hCeq : codeQ1CECC q k n p₁ p₂ a₁ a₂ a₃ =
      Finset.univ.filter fun c ↦ f c = (a₁, a₂, a₃) := by
    ext c; simp [mem_codeQ1CECC_iff, f, Prod.ext_iff]
  refine ⟨a₁, a₂, a₃, isTotalSubCECC_codeQ1CECC hq hk hn hp₁ hnp₁ hp₂ hqp₂ a₁ a₂ a₃, ?_, ?_⟩
  · rwa [hCeq]
  · rw [hCeq]
    have hcard : Fintype.card (ZMod (2 * q - 1) × ZMod p₁ × ZMod p₂) = p₁ * p₂ * (2 * q - 1) := by
      simp [ZMod.card]; ring
    rwa [hcard] at hred

end Lemma62

/-! ### 2. Explicit systematic nonbinary `1`-CECC (`Construction 6.1`, `Theorem 6.2`) & erratum -/

section Construction61

/-- Parity expansion length `Δ = ⌈log_{Q_{q,k}}(p₁ * p₂)⌉` of `Construction 6.1`. -/
def phiOneSDelta (q k p₁ p₂ : ℕ) : ℕ :=
  Nat.clog (alphabetSize q k) (p₁ * p₂)

/-- Total codeword length `n = m + 2 + Δ` of `Construction 6.1`. -/
def phiOneSLen (q k m p₁ p₂ : ℕ) : ℕ :=
  m + 2 + phiOneSDelta q k p₁ p₂

/-- **Construction 6.1** (`construction_q1CECC`, repaired): systematic encoder `φ_1^S` mapping
`x : OrderedSeq q k m` into `OrderedSeq q k (m + 2 + Δ)` using `m` information digits in `a₃`
and `0`-based packing `u₁ * p₂ + u₂ ∈ Fin (p₁ * p₂)`. -/
noncomputable def phiOneS (q k m p₁ p₂ : ℕ) (hq : 2 < q) (_hp₁ : 0 < p₁) (_hp₂ : 0 < p₂)
    (x : OrderedSeq q k m) : OrderedSeq q k (phiOneSLen q k m p₁ p₂) :=
  let s₁ : ℕ := (q1Syn1 (seqRow x)).val
  let a : Fin q := ⟨s₁ / q, by
    have : NeZero (2 * q - 1) := ⟨by omega⟩
    have hlt := ZMod.val_lt (q1Syn1 (seqRow x))
    have hm : s₁ < 2 * q - 1 := by simpa [s₁] using hlt
    have hqq : 2 * q - 1 ≤ q * q := Nat.le_trans (Nat.sub_le _ _) (by nlinarith)
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (lt_of_lt_of_le hm hqq)⟩
  let b : Fin q := ⟨s₁ % q, Nat.mod_lt _ (by omega)⟩
  let u₁ : ℕ := (q1Syn2 (p₁ := p₁) (seqRow x)).val
  let u₂ : ℕ := (q1Syn3 (p₂ := p₂) (seqRow x)).val
  let aVal : ℕ := u₁ * p₂ + u₂
  let Δ := phiOneSDelta q k p₁ p₂
  let hQ : 1 ≤ alphabetSize q k := alphabetSize_pos (by omega)
  fun j ↦
    if hj1 : j.val < m then x ⟨j.val, hj1⟩
    else if hj2 : j.val = m then constLetter q k a
    else if hj3 : j.val = m + 1 then constLetter q k b
    else
      let r : Fin Δ := ⟨j.val - (m + 2), by
        have := j.isLt; dsimp only [Δ, phiOneSLen] at this ⊢; omega⟩
      (orderedLetterEquivFin q k (by omega)).symm (expanSeq (alphabetSize q k) Δ hQ aVal r)

/-- Explicit systematic code `C_1^S` of `Construction 6.1`. -/
noncomputable def codePhiOneS (q k m p₁ p₂ : ℕ) (hq : 2 < q) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    Finset (OrderedSeq q k (phiOneSLen q k m p₁ p₂)) :=
  Finset.univ.image (phiOneS q k m p₁ p₂ hq hp₁ hp₂)

theorem phiOneS_infoPos {q k m p₁ p₂ : ℕ} (hq : 2 < q) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (x : OrderedSeq q k m) (j : Fin m) :
    phiOneS q k m p₁ p₂ hq hp₁ hp₂ x ⟨j.val, by dsimp [phiOneSLen]; omega⟩ = x j := by
  dsimp only [phiOneS]
  rw [dite_eq_left j.isLt]

theorem phiOneS_injective {q k m p₁ p₂ : ℕ} (hq : 2 < q) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    Function.Injective (phiOneS q k m p₁ p₂ hq hp₁ hp₂) := by
  intro x₁ x₂ h
  ext j i
  have hj := congrFun h ⟨j.val, by dsimp [phiOneSLen]; omega⟩
  rw [phiOneS_infoPos, phiOneS_infoPos] at hj
  exact congrArg Fin.val (congrArg (fun σ : OrderedLetter q k ↦ σ.vec i) hj)

/-- Decoder for `Construction 6.1` (`theo:1-CECC`). -/
noncomputable def decPhiOneS (q k m p₁ p₂ : ℕ) (hq : 2 < q) (hk : 2 ≤ k)
    (y : Fin k → Fin (phiOneSLen q k m p₁ p₂) → Fin q) : OrderedSeq q k m :=
  let jM : Fin (phiOneSLen q k m p₁ p₂) := ⟨m, by dsimp [phiOneSLen]; omega⟩
  let jM1 : Fin (phiOneSLen q k m p₁ p₂) := ⟨m + 1, by dsimp [phiOneSLen]; omega⟩
  let yPref : Fin k → Fin m → Fin q := fun i j ↦ y i ⟨j.val, by dsimp [phiOneSLen]; omega⟩
  if (∀ i : Fin k, y i jM = y ⟨0, by omega⟩ jM) ∧
      (∀ i : Fin k, y i jM1 = y ⟨0, by omega⟩ jM1) then
    let a₁ : ZMod (2 * q - 1) :=
      ((q * (y ⟨0, by omega⟩ jM).val + (y ⟨0, by omega⟩ jM1).val : ℕ) : ZMod (2 * q - 1))
    if q1Syn1 yPref = a₁ then seqFromRows (by omega) yPref
    else
      let Δ := phiOneSDelta q k p₁ p₂
      let digits : Fin Δ → Fin (alphabetSize q k) := fun r ↦
        let col : Fin k → Fin q := fun i ↦
          y i ⟨m + 2 + r.val, by dsimp [phiOneSLen]; omega⟩
        if hmono : Monotone col then orderedLetterEquivFin q k (by omega) ⟨col, hmono⟩
        else ⟨0, alphabetSize_pos (by omega)⟩
      let aVal := expanDecode (alphabetSize q k) Δ digits
      let a₂ : ZMod p₁ := ((aVal / p₂ : ℕ) : ZMod p₁)
      let a₃ : ZMod p₂ := ((aVal % p₂ : ℕ) : ZMod p₂)
      q1CECCDecode q k m p₁ p₂ (by omega) a₁ a₂ a₃ yPref
  else seqFromRows (by omega) yPref

private lemma col_eq_of_const_of_hamming_le_one {q k n : ℕ} (hk : 2 ≤ k)
    {c : OrderedSeq q k n} {y : Fin k → Fin n → Fin q}
    (hy : ∑ i : Fin k, hammingDist (seqRow c i) (y i) ≤ 1)
    (j : Fin n) (hcc : ∀ i₁ i₂, (c j).vec i₁ = (c j).vec i₂)
    (hyc : ∀ i, y i j = y ⟨0, by omega⟩ j) :
    ∀ i, y i j = (c j).vec i := by
  rcases (sum_hammingDist_le_one_iff c y).mp hy with heq | ⟨i₀, j₀, hne0, hout⟩
  · exact fun i ↦ heq i j
  · by_cases hjj : j₀ = j
    · subst hjj
      exfalso
      let i₁ : Fin k := if i₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hne_i : i₁ ≠ i₀ := by
        dsimp [i₁]
        split_ifs with h <;> intro h' <;> have hv := congrArg Fin.val h' <;> dsimp at hv <;> omega
      have hy1 := hout i₁ j₀ (fun h ↦ hne_i (congrArg Prod.fst h))
      exact hne0 (((hyc i₁).trans (hyc i₀).symm).symm.trans (hy1.trans (hcc i₁ i₀)))
    · exact fun i ↦ hout i j (fun h ↦ hjj (congrArg Prod.snd h).symm)

private lemma sum_hammingDist_pref_le {q k m n : ℕ} (hm : m ≤ n) (c : OrderedSeq q k n)
    (x : OrderedSeq q k m) (hx : ∀ j : Fin m, c ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ = x j)
    (y : Fin k → Fin n → Fin q) :
    ∑ i : Fin k, hammingDist (seqRow x i) (fun j : Fin m ↦ y i ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) ≤
      ∑ i : Fin k, hammingDist (seqRow c i) (y i) := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let f : Fin m → Fin n := fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
  have hf_inj : Function.Injective f := fun a b h ↦
    Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  calc hammingDist (seqRow x i) (fun j : Fin m ↦ y i (f j))
      = (Finset.univ.filter fun j : Fin m ↦ seqRow x i j ≠ y i (f j)).card := rfl
    _ = ((Finset.univ.filter fun j : Fin m ↦ seqRow x i j ≠ y i (f j)).image f).card :=
        (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (Finset.univ.filter fun j' : Fin n ↦ seqRow c i j' ≠ y i j').card := by
        refine Finset.card_le_card fun j' hj' ↦ ?_
        rcases Finset.mem_image.mp hj' with ⟨j, hj, rfl⟩
        have hne := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [f, seqRow_apply, hx j] using hne

/-- **Theorem 6.2** (`theo:1-CECC`, decoding): `decPhiOneS` recovers `x` from any `y` within
total Hamming distance `≤ 1` of `phiOneS ... x`. -/
theorem decPhiOneS_phiOneS {q k m p₁ p₂ : ℕ} (hq : 2 < q) (hk : 2 ≤ k) (hm : q ≤ m)
    (hp₁ : p₁.Prime) (hmp₁ : m ≤ p₁) (hp₂ : p₂.Prime) (hqp₂ : q ≤ p₂)
    (x : OrderedSeq q k m) {y : Fin k → Fin (phiOneSLen q k m p₁ p₂) → Fin q}
    (hy : ∑ i : Fin k, hammingDist (seqRow (phiOneS q k m p₁ p₂ hq hp₁.pos hp₂.pos x) i)
      (y i) ≤ 1) :
    decPhiOneS q k m p₁ p₂ hq hk y = x := by
  let c := phiOneS q k m p₁ p₂ hq hp₁.pos hp₂.pos x
  let jM : Fin (phiOneSLen q k m p₁ p₂) := ⟨m, by dsimp [phiOneSLen]; omega⟩
  let jM1 : Fin (phiOneSLen q k m p₁ p₂) := ⟨m + 1, by dsimp [phiOneSLen]; omega⟩
  let yPref : Fin k → Fin m → Fin q := fun i j ↦ y i ⟨j.val, by dsimp [phiOneSLen]; omega⟩
  have hc_pref : ∀ j : Fin m, c ⟨j.val, by dsimp [phiOneSLen]; omega⟩ = x j :=
    fun j ↦ phiOneS_infoPos hq hp₁.pos hp₂.pos x j
  have : NeZero (2 * q - 1) := ⟨by omega⟩
  have : NeZero p₁ := ⟨hp₁.pos.ne'⟩
  have : NeZero p₂ := ⟨hp₂.pos.ne'⟩
  have hqq : 2 * q - 1 ≤ q * q := Nat.le_trans (Nat.sub_le _ _) (by nlinarith)
  have hc_m : ∀ i : Fin k, (c jM).vec i =
      ⟨(q1Syn1 (seqRow x)).val / q, (Nat.div_lt_iff_lt_mul (by omega)).mpr
        (lt_of_lt_of_le (ZMod.val_lt _) hqq)⟩ := fun i ↦ by
    dsimp only [c, phiOneS]
    rw [dite_eq_right (by omega : ¬ m < m), dite_eq_left rfl, constLetter_vec]
  have hc_m1 : ∀ i : Fin k, (c jM1).vec i =
      ⟨(q1Syn1 (seqRow x)).val % q, Nat.mod_lt _ (by omega)⟩ := fun i ↦ by
    dsimp only [c, phiOneS]
    rw [dite_eq_right (by omega : ¬ m + 1 < m), dite_eq_right (by omega : m + 1 ≠ m),
      dite_eq_left rfl, constLetter_vec]
  dsimp only [decPhiOneS]
  by_cases hconst : (∀ i : Fin k, y i jM = y ⟨0, by omega⟩ jM) ∧
      (∀ i : Fin k, y i jM1 = y ⟨0, by omega⟩ jM1)
  · rw [ite_eq_left hconst]
    have hM_ok := col_eq_of_const_of_hamming_le_one hk hy jM
      (fun i₁ i₂ ↦ by rw [hc_m i₁, hc_m i₂]) hconst.1 ⟨0, by omega⟩
    have hM1_ok := col_eq_of_const_of_hamming_le_one hk hy jM1
      (fun i₁ i₂ ↦ by rw [hc_m1 i₁, hc_m1 i₂]) hconst.2 ⟨0, by omega⟩
    have ha₁ : ((q * (y ⟨0, by omega⟩ jM).val + (y ⟨0, by omega⟩ jM1).val : ℕ) :
        ZMod (2 * q - 1)) = q1Syn1 (seqRow x) := by
      rw [hM_ok, hc_m, hM1_ok, hc_m1]
      dsimp only
      rw [Nat.div_add_mod, ZMod.natCast_zmod_val]
    have hyPref_dist : ∑ i : Fin k, hammingDist (seqRow x i) (yPref i) ≤ 1 :=
      (sum_hammingDist_pref_le (by dsimp [phiOneSLen]; omega) c x hc_pref y).trans hy
    by_cases hsyn : q1Syn1 yPref =
        ((q * (y ⟨0, by omega⟩ jM).val + (y ⟨0, by omega⟩ jM1).val : ℕ) : ZMod (2 * q - 1))
    · rw [ite_eq_left hsyn]
      rw [ha₁] at hsyn
      have hyPref_eq : yPref = seqRow x := by
        rcases (sum_hammingDist_le_one_iff x yPref).mp hyPref_dist with heq | ⟨i₀, j₀, hne0, hout⟩
        · exact funext fun i ↦ funext fun j ↦ heq i j
        · exfalso
          have hsub := sum_coord_sub_eq hout (fun _ _ a ↦ (a.val : ℤ))
          have hmod : ((((yPref i₀ j₀).val : ℤ) - ((x j₀).vec i₀).val : ℤ) :
              ZMod (2 * q - 1)) = 0 := by
            have hcz := congrArg (Int.cast : ℤ → ZMod (2 * q - 1)) hsub
            push_cast at hcz ⊢
            have h0 : (q1Syn1 yPref - q1Syn1 (seqRow x)) = 0 := sub_eq_zero.mpr hsyn
            simp only [q1Syn1_def, Nat.cast_sum] at h0
            simpa [seqRow_apply] using (h0.symm.trans hcz).symm
          have hdvd : ((2 * q - 1 : ℕ) : ℤ) ∣ ((yPref i₀ j₀).val : ℤ) - ((x j₀).vec i₀).val :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
          have hnat : 2 * q - 1 ∣ (((yPref i₀ j₀).val : ℤ) - ((x j₀).vec i₀).val).natAbs :=
            Int.natCast_dvd.mp hdvd
          have hne_z : ((yPref i₀ j₀).val : ℤ) - ((x j₀).vec i₀).val ≠ 0 :=
            fun h ↦ hne0 (Fin.ext (by omega))
          have hlt : (((yPref i₀ j₀).val : ℤ) - ((x j₀).vec i₀).val).natAbs < 2 * q - 1 := by
            have := (yPref i₀ j₀).isLt; have := ((x j₀).vec i₀).isLt; omega
          exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hne_z) hlt hnat
      change seqFromRows (by omega) yPref = x
      rw [hyPref_eq, seqFromRows_seqRow]
    · rw [ite_eq_right hsyn]
      rw [ha₁] at hsyn ⊢
      have hyPref_ne : yPref ≠ seqRow x := fun h ↦ hsyn (by rw [h])
      have htail : ∀ (r : Fin (phiOneSDelta q k p₁ p₂)) (i : Fin k),
          y i ⟨m + 2 + r.val, by dsimp [phiOneSLen]; omega⟩ =
            (c ⟨m + 2 + r.val, by dsimp [phiOneSLen]; omega⟩).vec i := by
        rcases (sum_hammingDist_le_one_iff c y).mp hy with heq | ⟨i₀, j₀, _, hout⟩
        · exact fun r i ↦ heq i ⟨m + 2 + r.val, by dsimp [phiOneSLen]; omega⟩
        · have hj₀_lt : j₀.val < m := by
            by_contra hge
            exact hyPref_ne (funext fun i ↦ funext fun j ↦ by
              have hne_pair : (i, (⟨j.val, by dsimp [phiOneSLen]; omega⟩ :
                  Fin (phiOneSLen q k m p₁ p₂))) ≠ (i₀, j₀) := fun h ↦ by
                have := congrArg (fun p ↦ p.2.val) h
                dsimp at this; have := j.isLt; omega
              simpa [yPref, seqRow_apply, hc_pref j] using
                hout i ⟨j.val, by dsimp [phiOneSLen]; omega⟩ hne_pair)
          intro r i
          have hne_pair : (i, (⟨m + 2 + r.val, by dsimp [phiOneSLen]; omega⟩ :
              Fin (phiOneSLen q k m p₁ p₂))) ≠ (i₀, j₀) := fun h ↦ by
            have := congrArg (fun p ↦ p.2.val) h
            dsimp at this; omega
          exact hout i ⟨m + 2 + r.val, by dsimp [phiOneSLen]; omega⟩ hne_pair
      let aValTrue : ℕ := (q1Syn2 (p₁ := p₁) (seqRow x)).val * p₂ +
        (q1Syn3 (p₂ := p₂) (seqRow x)).val
      have hc_tail : ∀ r : Fin (phiOneSDelta q k p₁ p₂),
          c ⟨m + 2 + r.val, by dsimp [phiOneSLen]; omega⟩ =
            (orderedLetterEquivFin q k (by omega)).symm
              (expanSeq (alphabetSize q k) (phiOneSDelta q k p₁ p₂) (alphabetSize_pos (by omega))
                aValTrue r) := by
        intro r
        have h1 : ¬ (m + 2 + r.val < m) := by omega
        have h2 : m + 2 + r.val ≠ m := by omega
        have h3 : m + 2 + r.val ≠ m + 1 := by omega
        dsimp only [c, phiOneS]
        rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
        congr 2
        ext
        simp [show m + 2 + r.val - (m + 2) = r.val by omega]
      have hdigits : (fun r : Fin (phiOneSDelta q k p₁ p₂) ↦
          let col : Fin k → Fin q := fun i ↦
            y i ⟨m + 2 + r.val, by dsimp [phiOneSLen]; omega⟩
          if hmono : Monotone col then orderedLetterEquivFin q k (by omega) ⟨col, hmono⟩
          else ⟨0, alphabetSize_pos (by omega)⟩) =
          expanSeq (alphabetSize q k) (phiOneSDelta q k p₁ p₂) (alphabetSize_pos (by omega))
            aValTrue := by
        ext r
        have hcol : (fun i ↦ y i ⟨m + 2 + r.val, by dsimp [phiOneSLen]; omega⟩) =
            (c ⟨m + 2 + r.val, by dsimp [phiOneSLen]; omega⟩).vec := funext (htail r)
        have hmono : Monotone (fun i ↦ y i ⟨m + 2 + r.val, by dsimp [phiOneSLen]; omega⟩) := by
          rw [hcol]; exact (c _).mono
        rw [dite_eq_left hmono]
        have hlet : (⟨fun i ↦ y i ⟨m + 2 + r.val, by dsimp [phiOneSLen]; omega⟩, hmono⟩ :
            OrderedLetter q k) = c ⟨m + 2 + r.val, by dsimp [phiOneSLen]; omega⟩ :=
          OrderedLetter.ext hcol
        rw [hlet, hc_tail r, Equiv.apply_symm_apply]
      have haVal_lt : aValTrue < alphabetSize q k ^ phiOneSDelta q k p₁ p₂ := by
        have h1 : (q1Syn2 (p₁ := p₁) (seqRow x)).val < p₁ := ZMod.val_lt _
        have h2 : (q1Syn3 (p₂ := p₂) (seqRow x)).val < p₂ := ZMod.val_lt _
        have hprod : aValTrue < p₁ * p₂ := by
          dsimp [aValTrue]
          nlinarith
        have hQ2 : 1 < alphabetSize q k := two_le_alphabetSize_of_ge (by omega) (by omega)
        exact lt_of_lt_of_le hprod (Nat.le_pow_clog hQ2 (p₁ * p₂))
      have haVal_eq : expanDecode (alphabetSize q k) (phiOneSDelta q k p₁ p₂)
          (fun r : Fin (phiOneSDelta q k p₁ p₂) ↦
            let col : Fin k → Fin q := fun i ↦
              y i ⟨m + 2 + r.val, by dsimp [phiOneSLen]; omega⟩
            if hmono : Monotone col then orderedLetterEquivFin q k (by omega) ⟨col, hmono⟩
            else ⟨0, alphabetSize_pos (by omega)⟩) = aValTrue := by
        rw [hdigits, expanDecode_expanSeq (alphabetSize_pos (by omega)) _ aValTrue haVal_lt]
      have hu₁ : aValTrue / p₂ = (q1Syn2 (p₁ := p₁) (seqRow x)).val := by
        dsimp [aValTrue]
        rw [mul_comm _ p₂, Nat.mul_add_div hp₂.pos, Nat.div_eq_of_lt (ZMod.val_lt _), add_zero]
      have hu₂ : aValTrue % p₂ = (q1Syn3 (p₂ := p₂) (seqRow x)).val := by
        dsimp [aValTrue]
        rw [mul_comm _ p₂, Nat.mul_add_mod, Nat.mod_eq_of_lt (ZMod.val_lt _)]
      have ha₂ : ((aValTrue / p₂ : ℕ) : ZMod p₁) = q1Syn2 (p₁ := p₁) (seqRow x) := by
        rw [hu₁, ZMod.natCast_zmod_val]
      have ha₃ : ((aValTrue % p₂ : ℕ) : ZMod p₂) = q1Syn3 (p₂ := p₂) (seqRow x) := by
        rw [hu₂, ZMod.natCast_zmod_val]
      rw [haVal_eq, ha₂, ha₃]
      exact q1CECCDecode_eq hq hk hm hp₁ hmp₁ hp₂ hqp₂ hyPref_dist
  · rw [ite_eq_right hconst]
    have hpref : yPref = seqRow x := by
      ext i j
      rcases (sum_hammingDist_le_one_iff c y).mp hy with heq | ⟨i₀, j₀, _, hout⟩
      · simp [yPref, heq, hc_pref]
      · have hj0_ge : m ≤ j₀.val := by
          by_contra hlt
          have hj0_m : j₀ ≠ jM := fun h ↦ by have := congrArg Fin.val h; dsimp [jM] at this; omega
          have hj0_m1 : j₀ ≠ jM1 := fun h ↦ by
            have := congrArg Fin.val h; dsimp [jM1] at this; omega
          exact hconst ⟨fun i' ↦ by rw [hout i' jM (fun h ↦ hj0_m (congrArg Prod.snd h).symm),
              hout ⟨0, by omega⟩ jM (fun h ↦ hj0_m (congrArg Prod.snd h).symm), hc_m, hc_m],
            fun i' ↦ by rw [hout i' jM1 (fun h ↦ hj0_m1 (congrArg Prod.snd h).symm),
              hout ⟨0, by omega⟩ jM1 (fun h ↦ hj0_m1 (congrArg Prod.snd h).symm), hc_m1, hc_m1]⟩
        have hne : (i, (⟨j.val, by dsimp [phiOneSLen]; omega⟩ : Fin (phiOneSLen q k m p₁ p₂))) ≠
            (i₀, j₀) := fun h ↦ by
          have := congrArg (fun p ↦ p.2.val) h
          dsimp at this; omega
        simp [yPref, hout i ⟨j.val, by dsimp [phiOneSLen]; omega⟩ hne, hc_pref]
    change seqFromRows (by omega) yPref = x
    rw [hpref, seqFromRows_seqRow]

/-- **Theorem 6.2** (`theo:1-CECC`, error correction): `codePhiOneS` is a $q$-ary $k$-resolution
`1`-CECC. -/
theorem isTotalSubCECC_codePhiOneS {q k m p₁ p₂ : ℕ} (hq : 2 < q) (hk : 2 ≤ k) (hm : q ≤ m)
    (hp₁ : p₁.Prime) (hmp₁ : m ≤ p₁) (hp₂ : p₂.Prime) (hqp₂ : q ≤ p₂) :
    IsTotalSubCECC 1 (codePhiOneS q k m p₁ p₂ hq hp₁.pos hp₂.pos) := by
  intro c₁ hc₁ c₂ hc₂ y hy₁ hy₂
  rcases Finset.mem_image.mp hc₁ with ⟨x₁, _, rfl⟩
  rcases Finset.mem_image.mp hc₂ with ⟨x₂, _, rfl⟩
  have d₁ := decPhiOneS_phiOneS hq hk hm hp₁ hmp₁ hp₂ hqp₂ x₁ hy₁
  have d₂ := decPhiOneS_phiOneS hq hk hm hp₁ hmp₁ hp₂ hqp₂ x₂ hy₂
  rw [d₁.symm.trans d₂]

/-- **Theorem 6.2** (`theo:1-CECC`, redundancy): `codePhiOneS` has exact redundancy
`2 + ⌈log_{Q_{q,k}}(p₁ p₂)⌉`. -/
theorem codeRedundancy_codePhiOneS {q k m p₁ p₂ : ℕ} (hq : 2 < q) (hk : 2 ≤ k)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) :
    codeRedundancy q k (phiOneSLen q k m p₁ p₂)
        (codePhiOneS q k m p₁ p₂ hq hp₁.pos hp₂.pos) =
      2 + (Nat.ceil (Real.logb (alphabetSize q k : ℝ) ((p₁ * p₂ : ℕ) : ℝ)) : ℝ) := by
  have hcard : (codePhiOneS q k m p₁ p₂ hq hp₁.pos hp₂.pos).card = (alphabetSize q k) ^ m := by
    rw [codePhiOneS, Finset.card_image_of_injective _ (phiOneS_injective hq hp₁.pos hp₂.pos),
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_orderedLetter q k (by omega)]
  have hQ2 : 2 ≤ alphabetSize q k := two_le_alphabetSize_of_ge (by omega) (by omega)
  have hQ1 : (1 : ℝ) < (alphabetSize q k : ℝ) := by exact_mod_cast (by omega : 1 < alphabetSize q k)
  rw [codeRedundancy_def, hcard]
  have hsplit : (alphabetSize q k : ℝ) ^ (phiOneSLen q k m p₁ p₂) /
      ((alphabetSize q k : ℝ) ^ m) =
      (alphabetSize q k : ℝ) ^ (2 + phiOneSDelta q k p₁ p₂) := by
    have hne : (alphabetSize q k : ℝ) ^ m ≠ 0 := by positivity
    rw [div_eq_iff hne, ← pow_add]
    congr 1
    dsimp [phiOneSLen]
    omega
  push_cast
  rw [hsplit, Real.logb_pow, Real.logb_self_eq_one hQ1, mul_one, phiOneSDelta,
    ← natCeil_logb_eq_clog hQ2 (Nat.mul_pos hp₁.pos hp₂.pos)]
  push_cast
  rfl

/-- **Erratum #1 counterexample** (`arXiv:2602.16406v1`, Sec. 6.2, line 1633, `Construction 6.1`):
at `q = 3, k = 4, m = 5, p₁ = 5, p₂ = 3`, we have `Q_{3,4} = 15 = p₁ p₂` and `Δ = 1`, and the
valid sequence `x` with columns `[0,0,1,1], [0,0,0,1], [0,0,0,0], [0,0,0,0], [0,0,1,1]` produces
`(u₁, u₂) = (4, 2)`. Under `1`-based packing `u₁ * p₂ + u₂ + 1 ∈ [1, p₁ p₂]`, `a(x) = 15`
overflows the single base-`15` digit (`15 ≮ 15`). -/
theorem phiOneS_oneBased_overflow_345 :
    let q := 3
    let k := 4
    let m := 5
    let p₁ := 5
    let p₂ := 3
    let col0 : OrderedLetter q k := ⟨![0, 0, 1, 1], by decide⟩
    let col1 : OrderedLetter q k := ⟨![0, 0, 0, 1], by decide⟩
    let colZ : OrderedLetter q k := ⟨![0, 0, 0, 0], by decide⟩
    let x : OrderedSeq q k m := ![col0, col1, colZ, colZ, col0]
    (2 < q ∧ 2 ≤ k ∧ q ≤ m ∧ p₁.Prime ∧ m ≤ p₁ ∧ p₂.Prime ∧ q ≤ p₂) ∧
    (q1Syn2 (p₁ := p₁) (seqRow x)).val = 4 ∧
    (q1Syn3 (p₂ := p₂) (seqRow x)).val = 2 ∧
    (q1Syn2 (p₁ := p₁) (seqRow x)).val * p₂ + (q1Syn3 (p₂ := p₂) (seqRow x)).val + 1 =
      alphabetSize q k ^ phiOneSDelta q k p₁ p₂ := by
  decide

end Construction61

end Papers.arxiv_2602_16406
