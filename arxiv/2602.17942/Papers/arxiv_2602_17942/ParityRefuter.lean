module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ngu Dang, Tim Jackman,
   "Convergent Gate Elimination and Constructive Circuit Lower Bounds", arXiv:2602.17942,
   https://arxiv.org/abs/2602.17942. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17942.NormDAGRestrict
public import Papers.arxiv_2602_17942.BasesAndEquivalence
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Computability.Circuit.Boolean.Parity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.SplitIfs

/-!
# Constructive Gate-Elimination Parity Refuter and Schnorr's `3(n - 1)` Lower Bound

This module formalizes Section 5 (`05-XOR-lower-bounds.tex`) and Appendix C
(`c-schnorr-revisted.tex`) of Carmosino, Dang, and Jackman over canonical `Cslib.Circuits.Circuit`
and `Cslib.parity`:
1. **Parity identities** (`def:xor`, `fact:xor-dsr`, `fact:xor-non-degeneracy`):
   - `parity_eq_sum_mod_two`: `Cslib.parity n x = decide ((∑ i, (if x i then 1 else 0)) % 2 = 1)`.
   - `parity_insertBit`: downward self-reducibility
     `Cslib.parity (m + 1) (insertBit p b y) = xor b (Cslib.parity m y)`.
   - `parity_flipBit`: maximal sensitivity `Cslib.parity n (flipBit x p) = !(Cslib.parity n x)`.
2. **Constructive Gate-Elimination Refuter (`refuteParity`, Algorithm 2)**:
   total witness-producing function `refuteParity : Circuit Boolean.signature n 1 → BitString n`
   using `compileCircuitToNormDAG`, `gcNormDAG`, `restrictNormDAG`, and
   `restrictNormDAG_three_gate_elimination` with zero `Classical.choice` in the refuter itself.
   - `refuteParity_spec`: for `n ≥ 2` and `C.program.cost Boolean.binaryCost < 3 * (n - 1)`,
     `C.eval Boolean.interpretation (refuteParity C) 0 ≠ Cslib.parity n (refuteParity C)`.
   - `refuteParityU2_spec`: analogous constructive refuter for `U_2` circuits of size `< 3(n - 1)`.
3. **Theorem `\label{thm:schnorr}` & Sharpness**:
   - `schnorr_demorgan_parity_lower_bound` and `schnorr_u2_parity_lower_bound`.
   - `schnorr_demorgan_parity_tight_iff` and `schnorr_u2_parity_tight_iff`.
4. **Concrete refuter witnesses** at `n = 2, 3, 4` (`concrete_refuteParity_n2`, `_n3`, `_n4`).
-/

public section

namespace Papers.arxiv_2602_17942

open Cslib Cslib.Circuits

/-! ## 1. Parity Facts (`def:xor`, `fact:xor-dsr`, `fact:xor-non-degeneracy`) -/

/-- Flip coordinate `p : Fin n` of a bit string `x : BitString n`. -/
@[expose] def flipBit {n : ℕ} (x : BitString n) (p : Fin n) : BitString n :=
  fun k ↦ if k = p then !(x k) else x k

/-- `flipBit` agrees with `Function.update x p !(x p)`. -/
theorem flipBit_eq_update {n : ℕ} (x : BitString n) (p : Fin n) :
    flipBit x p = Function.update x p !(x p) := by
  funext k
  by_cases h : k = p
  · subst h; simp [flipBit]
  · simp [flipBit, h]

/-- `flipBit` flips coordinate `p`. -/
theorem flipBit_self {n : ℕ} (x : BitString n) (p : Fin n) :
    flipBit x p p = !(x p) := by
  dsimp only [flipBit]; simp only [↓reduceIte]

/-- `flipBit` leaves coordinates `i ≠ p` unchanged. -/
theorem flipBit_ne {n : ℕ} (x : BitString n) {p i : Fin n} (h : i ≠ p) :
    flipBit x p i = x i := by
  dsimp only [flipBit]; simp only [h, ↓reduceIte]

/-- **Definition `\label{def:xor}` (`05-XOR-lower-bounds.tex:14-16`)**:
`Cslib.parity n x` equals the sum of the bits of `x` modulo `2`. -/
theorem parity_eq_sum_mod_two {n : ℕ} (x : BitString n) :
    parity n x = decide ((∑ i : Fin n, if x i then (1 : ℕ) else 0) % 2 = 1) := by
  have hfin : ∀ s : Finset (Fin n),
      parityOn s x = decide ((∑ i ∈ s, if x i then (1 : ℕ) else 0) % 2 = 1) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [parityOn_empty]
    | cons a s ha ih =>
      rw [Finset.cons_eq_insert, parityOn_insert ha, Finset.sum_insert ha, ih]
      generalize (∑ i ∈ s, if x i then (1 : ℕ) else 0) = m
      cases x a
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, Nat.zero_add]
      · simp only [↓reduceIte, Bool.true_xor]
        rcases Nat.mod_two_eq_zero_or_one m with hm | hm
        · have h1 : (1 + m) % 2 = 1 := by omega
          simp [hm, h1]
        · have h0 : (1 + m) % 2 = 0 := by omega
          simp [hm, h0]
  exact hfin Finset.univ

/-- **Fact `\label{fact:xor-dsr}` (`05-XOR-lower-bounds.tex:19-22`, Downward Self-Reducibility)**:
restricting input `x_p ← b` in `parity (m + 1)` yields `xor b (parity m)`. -/
theorem parity_insertBit {m : ℕ} (p : Fin (m + 1)) (b : Bool) (y : BitString m) :
    parity (m + 1) (insertBit p b y) = xor b (parity m y) := by
  change parityOn Finset.univ (insertBit p b y) = xor b (parityOn Finset.univ y)
  rw [parityOn_eq_xor_erase (Finset.mem_univ p), insertBit_same,
    parityOn_eq_sum, parityOn_eq_sum]
  congr 1
  symm
  refine Finset.sum_bij (fun (j : Fin m) _ ↦ expandFin p j)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨expandFin_ne p j, Finset.mem_univ _⟩)
    (fun j₁ _ j₂ _ heq ↦ by
      have h1 := congrArg (fun k ↦ if h : k = p then j₁ else compressFin p k h) heq
      simp only [expandFin_ne, ↓reduceDIte, compressFin_expandFin] at h1
      exact h1)
    (fun i hi ↦ ⟨compressFin p i (Finset.mem_erase.mp hi).1, Finset.mem_univ _,
      expandFin_compressFin p i _⟩)
    (fun j _ ↦ (insertBit_expandFin p b y j).symm)

/-- **Fact `\label{fact:xor-non-degeneracy}` (`05-XOR-lower-bounds.tex:24-27`)**:
maximal sensitivity: flipping any single coordinate `p` negates `Cslib.parity n`. -/
theorem parity_flipBit {n : ℕ} (x : BitString n) (p : Fin n) :
    parity n (flipBit x p) = !(parity n x) := by
  rw [flipBit_eq_update]
  exact parity_update_not x p

/-- `Cslib.parity n` is never equal to a constant function when `1 ≤ n`. -/
theorem parity_ne_const {n : ℕ} (hn : 1 ≤ n) (b : Bool) : parity n ≠ fun _ ↦ b := by
  intro h
  let p : Fin n := ⟨0, hn⟩
  let x₀ : BitString n := fun _ ↦ false
  have h1 := congrFun h x₀
  have h2 := congrFun h (flipBit x₀ p)
  rw [parity_flipBit] at h2
  rw [h1] at h2
  cases b <;> cases h2

/-- `Cslib.parity n` is never equal to a single negated input `x ↦ !(x i)` when `2 ≤ n`. -/
theorem parity_ne_negInput {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    parity n ≠ fun x ↦ !(x i) := by
  intro h
  let other : Fin n := if i.val = 0 then ⟨1, hn⟩ else ⟨0, by omega⟩
  have hne : i ≠ other := by
    intro heq
    have hv := congrArg Fin.val heq
    by_cases hi0 : i.val = 0
    · simp only [other, hi0, ↓reduceIte] at hv; cases hv
    · simp only [other, hi0, ↓reduceIte] at hv
  let x₀ : BitString n := fun _ ↦ false
  have h1 := congrFun h x₀
  have h2 := congrFun h (flipBit x₀ other)
  rw [parity_flipBit, flipBit_ne x₀ hne] at h2
  rw [h1] at h2
  cases x₀ i <;> cases h2

/-! ## 2. Base Case `n = 2` and Constructive Gate-Elimination Refuter (Algorithm 2) -/

/-- Base-case 2-bit candidate `00`. -/
@[expose] def cand2_00 : BitString 2 := fun _ ↦ false
/-- Base-case 2-bit candidate `01`. -/
@[expose] def cand2_01 : BitString 2 := fun i ↦ decide (i.val = 1)
/-- Base-case 2-bit candidate `10`. -/
@[expose] def cand2_10 : BitString 2 := fun i ↦ decide (i.val = 0)
/-- Base-case 2-bit candidate `11`. -/
@[expose] def cand2_11 : BitString 2 := fun _ ↦ true

/-- Explicit 4-point base-case refuter for `n = 2` (`≤ 2` binary gates). -/
@[expose] def refuteBase2 (sign : Bool) (D : NormDAG 2) : BitString 2 :=
  if D.eval cand2_00 != xor sign (parity 2 cand2_00) then cand2_00
  else if D.eval cand2_01 != xor sign (parity 2 cand2_01) then cand2_01
  else if D.eval cand2_10 != xor sign (parity 2 cand2_10) then cand2_10
  else cand2_11

/-- Unfolding equation for `refuteBase2`. -/
theorem refuteBase2_eq (sign : Bool) (D : NormDAG 2) :
    refuteBase2 sign D =
      if D.eval cand2_00 != xor sign (parity 2 cand2_00) then cand2_00
      else if D.eval cand2_01 != xor sign (parity 2 cand2_01) then cand2_01
      else if D.eval cand2_10 != xor sign (parity 2 cand2_10) then cand2_10
      else cand2_11 := rfl

/-- Correctness of `refuteBase2`: any `NormDAG 2` with `< 3` binary gates errs on `refuteBase2`.
-/
theorem refuteBase2_spec (sign : Bool) (D : NormDAG 2) (hsmall : D.numGates < 3) :
    D.eval (refuteBase2 sign D) ≠ xor sign (parity 2 (refuteBase2 sign D)) := by
  unfold refuteBase2
  by_cases h00 : (D.eval cand2_00 != xor sign (parity 2 cand2_00)) = true
  · simp only [h00, ↓reduceIte]; exact bne_iff_ne.mp h00
  · simp only [h00, Bool.false_eq_true, ↓reduceIte]
    by_cases h01 : (D.eval cand2_01 != xor sign (parity 2 cand2_01)) = true
    · simp only [h01, ↓reduceIte]; exact bne_iff_ne.mp h01
    · simp only [h01, Bool.false_eq_true, ↓reduceIte]
      by_cases h10 : (D.eval cand2_10 != xor sign (parity 2 cand2_10)) = true
      · simp only [h10, ↓reduceIte]; exact bne_iff_ne.mp h10
      · simp only [h10, Bool.false_eq_true, ↓reduceIte]
        intro h11_eq
        have heq00 : D.eval cand2_00 = xor sign (parity 2 cand2_00) :=
          Decidable.byContradiction fun hne ↦ h00 (bne_iff_ne.mpr hne)
        have heq01 : D.eval cand2_01 = xor sign (parity 2 cand2_01) :=
          Decidable.byContradiction fun hne ↦ h01 (bne_iff_ne.mpr hne)
        have heq10 : D.eval cand2_10 = xor sign (parity 2 cand2_10) :=
          Decidable.byContradiction fun hne ↦ h10 (bne_iff_ne.mpr hne)
        have hall : ∀ x : BitString 2, D.eval x = xor sign (parity 2 x) := by
          intro x
          have hx : x = cand2_00 ∨ x = cand2_01 ∨ x = cand2_10 ∨ x = cand2_11 := by
            cases hb0 : x ⟨0, by decide⟩ <;> cases hb1 : x ⟨1, by decide⟩
            · left; funext i; rcases i with ⟨v, hv⟩
              have hv2 : v = 0 ∨ v = 1 := by omega
              rcases hv2 with rfl | rfl <;> assumption
            · right; left; funext i; rcases i with ⟨v, hv⟩
              have hv2 : v = 0 ∨ v = 1 := by omega
              rcases hv2 with rfl | rfl <;> assumption
            · right; right; left; funext i; rcases i with ⟨v, hv⟩
              have hv2 : v = 0 ∨ v = 1 := by omega
              rcases hv2 with rfl | rfl <;> assumption
            · right; right; right; funext i; rcases i with ⟨v, hv⟩
              have hv2 : v = 0 ∨ v = 1 := by omega
              rcases hv2 with rfl | rfl <;> assumption
          rcases hx with rfl | rfl | rfl | rfl
          · exact heq00
          · exact heq01
          · exact heq10
          · exact h11_eq
        rcases gcNormDAG_spec D with ⟨hgc_le, _, hgc_ev, htrim⟩
        set Dt := gcNormDAG D
        have hDt_all : ∀ x : BitString 2, Dt.eval x = xor sign (parity 2 x) := fun x ↦
          (congrFun hgc_ev x).trans (hall x)
        have hDt_lt : Dt.numGates ≤ 2 := by omega
        by_cases hpos : 0 < Dt.numGates
        · rcases NormDAG.trim_pos_output_is_last_gate htrim hpos with
            ⟨g_out, neg_out, hout, hg_last⟩
          have hg_le1 : g_out.val ≤ 1 := by omega
          let gl := Dt.gates g_out
          have h_has_inp : ∃ (i : Fin 2) (bi : Bool),
              ∀ x : BitString 2, x i = bi → Dt.eval x = xor gl.isOr neg_out := by
            cases hl_ref : gl.lhs.ref with
            | input i =>
              refine ⟨i, xor gl.isOr gl.lhs.neg, fun x hxi ↦ ?_⟩
              rw [NormDAG.eval_eq_output, hout, NormVal.evalWith_lit, NormLit.evalWith_eq,
                NormRef.evalWith_gate, NormDAG.gateVals_eq Dt x g_out]
              change xor (gl.evalWith x _) neg_out = _
              rw [NormGate.evalWith_eq]
              have hl_val : gl.lhs.evalWith x (fun j : Fin g_out.val ↦
                  Dt.gateVals x Dt.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt g_out.isLt⟩) =
                  gl.isOr := by
                rw [NormLit.evalWith_eq, hl_ref, NormRef.evalWith_input, hxi]
                cases gl.isOr <;> cases gl.lhs.neg <;> rfl
              rw [hl_val]
              cases gl.isOr <;> simp
            | gate j₁ =>
              cases hr_ref : gl.rhs.ref with
              | gate j₂ =>
                exfalso; apply gl.distinct; rw [hl_ref, hr_ref]; congr 1; apply Fin.ext
                have := j₁.isLt; have := j₂.isLt; omega
              | input i =>
                refine ⟨i, xor gl.isOr gl.rhs.neg, fun x hxi ↦ ?_⟩
                rw [NormDAG.eval_eq_output, hout, NormVal.evalWith_lit, NormLit.evalWith_eq,
                  NormRef.evalWith_gate, NormDAG.gateVals_eq Dt x g_out]
                change xor (gl.evalWith x _) neg_out = _
                rw [NormGate.evalWith_eq]
                have hr_val : gl.rhs.evalWith x (fun j : Fin g_out.val ↦
                    Dt.gateVals x Dt.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt g_out.isLt⟩) =
                    gl.isOr := by
                  rw [NormLit.evalWith_eq, hr_ref, NormRef.evalWith_input, hxi]
                  cases gl.isOr <;> cases gl.rhs.neg <;> rfl
                rw [hr_val]
                cases gl.isOr <;> simp
          rcases h_has_inp with ⟨i, bi, hfix⟩
          let other : Fin 2 := ⟨1 - i.val, by have := i.isLt; omega⟩
          have hne_other : i ≠ other := by
            intro h; have hv := congrArg Fin.val h; dsimp only [other] at hv
            have := i.isLt; omega
          let x₀ : BitString 2 := fun k ↦ if k = i then bi else false
          let x₁ : BitString 2 := flipBit x₀ other
          have hx₀_i : x₀ i = bi := by dsimp only [x₀]; simp only [↓reduceIte]
          have hx₁_i : x₁ i = bi := by dsimp only [x₁]; rw [flipBit_ne x₀ hne_other]; exact hx₀_i
          have hev_eq : Dt.eval x₀ = Dt.eval x₁ := (hfix x₀ hx₀_i).trans (hfix x₁ hx₁_i).symm
          rw [hDt_all x₀, hDt_all x₁, parity_flipBit x₀ other] at hev_eq
          revert hev_eq; cases sign <;> cases parity 2 x₀ <;> intro h <;> cases h
        · have hzero : Dt.numGates = 0 := by omega
          cases hout : Dt.output with
          | constVal c =>
            let x₀ : BitString 2 := fun _ ↦ false
            let x₁ : BitString 2 := flipBit x₀ ⟨0, by decide⟩
            have hev_eq : Dt.eval x₀ = Dt.eval x₁ := by
              rw [NormDAG.eval_eq_output, NormDAG.eval_eq_output, hout]
              simp
            rw [hDt_all x₀, hDt_all x₁, parity_flipBit] at hev_eq
            revert hev_eq; cases sign <;> cases parity 2 x₀ <;> intro h <;> cases h
          | lit l =>
            rcases l with ⟨r, neg⟩
            cases r with
            | gate j => exfalso; have := j.isLt; omega
            | input i =>
              let other : Fin 2 := ⟨1 - i.val, by have := i.isLt; omega⟩
              have hne_other : i ≠ other := by
                intro h; have hv := congrArg Fin.val h; dsimp only [other] at hv
                have := i.isLt; omega
              let x₀ : BitString 2 := fun _ ↦ false
              let x₁ : BitString 2 := flipBit x₀ other
              have hev_eq : Dt.eval x₀ = Dt.eval x₁ := by
                rw [NormDAG.eval_eq_output, NormDAG.eval_eq_output, hout]
                simp [NormLit.evalWith_eq, x₁, flipBit_ne x₀ hne_other]
              rw [hDt_all x₀, hDt_all x₁, parity_flipBit] at hev_eq
              revert hev_eq; cases sign <;> cases parity 2 x₀ <;> intro h <;> cases h

/-- Extract the primary input index from any `NormRef n 0` (since `Fin 0` is empty). -/
@[expose] def normRefZeroInput {n : ℕ} : NormRef n 0 → Fin n
  | .input i => i
  | .gate j => j.elim0

/-- Characterization of `normRefZeroInput`. -/
theorem normRefZeroInput_spec {n : ℕ} (r : NormRef n 0) :
    r = .input (normRefZeroInput r) := by
  cases r with
  | input _ => rfl
  | gate j => exact j.elim0

/-- Single inductive step of Algorithm 2 (`05-XOR-lower-bounds.tex:62-100`) on `NormDAG (m + 1)`.
-/
@[expose] def stepRefute {m : ℕ} (rec : Bool → NormDAG m → BitString m)
    (sign : Bool) (D : NormDAG (m + 1)) : BitString (m + 1) :=
  let Dt := gcNormDAG D
  if hpos : 0 < Dt.numGates then
    let g0 := Dt.gates ⟨0, hpos⟩
    let p := normRefZeroInput g0.lhs.ref
    let q := normRefZeroInput g0.rhs.ref
    let later := ((List.finRange Dt.numGates).filter (fun g ↦ decide (0 < g.val))).find?
      (fun g ↦ (Dt.gates g).readsInput p)
    match later with
    | some f =>
      let bp := fixingValForInput (Dt.gates f) p
      insertBit p bp (rec (xor sign bp) (restrictNormDAG Dt p bp))
    | none =>
      let bq := xor g0.isOr g0.rhs.neg
      let x0 : BitString (m + 1) := fun i ↦ if i = q then bq else false
      if Dt.eval x0 != xor sign (parity (m + 1) x0) then x0
      else flipBit x0 p
  else
    let p0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    insertBit p0 false (rec sign (restrictNormDAG Dt p0 false))

/-- `stepRefute` when the garbage-collected DAG has `0` gates. -/
theorem stepRefute_zero {m : ℕ} (rec : Bool → NormDAG m → BitString m)
    (sign : Bool) (D : NormDAG (m + 1)) (hzero : ¬ 0 < (gcNormDAG D).numGates) :
    stepRefute rec sign D =
      insertBit ⟨0, Nat.zero_lt_succ m⟩ false
        (rec sign (restrictNormDAG (gcNormDAG D) ⟨0, Nat.zero_lt_succ m⟩ false)) := by
  unfold stepRefute; simp only [hzero, ↓reduceDIte]

/-- `stepRefute` when the garbage-collected DAG has positive gate count. -/
theorem stepRefute_pos {m : ℕ} (rec : Bool → NormDAG m → BitString m)
    (sign : Bool) (D : NormDAG (m + 1)) (hpos : 0 < (gcNormDAG D).numGates) :
    let Dt := gcNormDAG D
    let g0 := Dt.gates ⟨0, hpos⟩
    let p := normRefZeroInput g0.lhs.ref
    let q := normRefZeroInput g0.rhs.ref
    stepRefute rec sign D =
      match ((List.finRange Dt.numGates).filter (fun g ↦ decide (0 < g.val))).find?
          (fun g ↦ (Dt.gates g).readsInput p) with
      | some f =>
        let bp := fixingValForInput (Dt.gates f) p
        insertBit p bp (rec (xor sign bp) (restrictNormDAG Dt p bp))
      | none =>
        let bq := xor g0.isOr g0.rhs.neg
        let x0 : BitString (m + 1) := fun i ↦ if i = q then bq else false
        if Dt.eval x0 != xor sign (parity (m + 1) x0) then x0
        else flipBit x0 p := by
  unfold stepRefute; simp only [hpos, ↓reduceDIte]

private def refuteSignedParityFrom2 :
    (d : ℕ) → Bool → NormDAG (d + 2) → BitString (d + 2) :=
  Nat.rec refuteBase2 (fun _ ih ↦ stepRefute ih)

private theorem refuteSignedParityFrom2_succ (d : ℕ) :
    refuteSignedParityFrom2 (d + 1) = stepRefute (refuteSignedParityFrom2 d) := rfl

/-- Total constructive refuter for `xor sign (parity n x)` on normalized binary DAGs `NormDAG n`.
-/
def refuteSignedParity : (n : ℕ) → Bool → NormDAG n → BitString n
  | 0 => fun _ _ ↦ Fin.elim0
  | 1 => fun sign D ↦
      let x0 : BitString 1 := fun _ ↦ false
      if D.eval x0 != xor sign (parity 1 x0) then x0 else fun _ ↦ true
  | d + 2 => refuteSignedParityFrom2 d

/-- `refuteSignedParity` at `n = 0`. -/
theorem refuteSignedParity_zero (sign : Bool) (D : NormDAG 0) :
    refuteSignedParity 0 sign D = Fin.elim0 := by rfl

/-- `refuteSignedParity` at `n = 1`. -/
theorem refuteSignedParity_one (sign : Bool) (D : NormDAG 1) :
    refuteSignedParity 1 sign D =
      let x0 : BitString 1 := fun _ ↦ false
      if D.eval x0 != xor sign (parity 1 x0) then x0 else fun _ ↦ true := by rfl

/-- `refuteSignedParity` at `n = 2` equals `refuteBase2`. -/
theorem refuteSignedParity_two : refuteSignedParity 2 = refuteBase2 := by rfl

/-- Inductive step equation of `refuteSignedParity` at `d + 3`. -/
theorem refuteSignedParity_succ_add_two (d : ℕ) :
    refuteSignedParity (d + 3) = stepRefute (refuteSignedParity (d + 2)) := by rfl

/-- Correctness of `refuteSignedParity`: for every `n ≥ 2` and every `NormDAG n` with fewer than
`3 * (n - 1)` binary gates, `refuteSignedParity n sign D` explicitly falsifies
`D.eval x = xor sign (parity n x)`. -/
theorem refuteSignedParity_spec :
    ∀ {n : ℕ} (_hn : 2 ≤ n) (sign : Bool) (D : NormDAG n),
      D.numGates < 3 * (n - 1) →
      D.eval (refuteSignedParity n sign D) ≠
        xor sign (parity n (refuteSignedParity n sign D)) := by
  have hind : ∀ (d : ℕ) (sign : Bool) (D : NormDAG (d + 2)),
      D.numGates < 3 * (d + 1) →
      D.eval (refuteSignedParityFrom2 d sign D) ≠
        xor sign (parity (d + 2) (refuteSignedParityFrom2 d sign D)) := by
    intro d
    induction d with
    | zero => intro sign D hlt; exact refuteBase2_spec sign D hlt
    | succ d ih =>
      intro sign D hlt
      let m := d + 2
      rw [refuteSignedParityFrom2_succ]
      unfold stepRefute
      rcases gcNormDAG_spec D with ⟨hgc_le, _, hgc_ev, htrim⟩
      set Dt := gcNormDAG D
      have hDt_lt : Dt.numGates < 3 * (d + 2) := by omega
      have hD_eq_Dt : ∀ x : BitString (m + 1), D.eval x = Dt.eval x :=
        fun x ↦ (congrFun hgc_ev x).symm
      by_cases hpos : 0 < Dt.numGates
      · simp only [hpos, ↓reduceDIte]
        let g0 := Dt.gates ⟨0, hpos⟩
        let p := normRefZeroInput g0.lhs.ref
        let q := normRefZeroInput g0.rhs.ref
        have hp_lhs : g0.lhs.ref = .input p := normRefZeroInput_spec g0.lhs.ref
        have hq_rhs : g0.rhs.ref = .input q := normRefZeroInput_spec g0.rhs.ref
        have hpq : p ≠ q := by
          intro heq; apply g0.distinct; rw [hp_lhs, hq_rhs, heq]
        have hrd0 : g0.readsInput p = true := by
          rw [NormGate.readsInput_eq_or, hp_lhs]; simp
        cases hlat : ((List.finRange Dt.numGates).filter (fun g ↦ decide (0 < g.val))).find?
            (fun g ↦ (Dt.gates g).readsInput p) with
        | some f =>
          dsimp only
          have hf_mem := List.mem_of_find?_eq_some hlat
          have hf_rd := List.find?_some hlat
          rw [List.mem_filter] at hf_mem
          have hf_pos : 0 < f.val := of_decide_eq_true hf_mem.2
          let bp := fixingValForInput (Dt.gates f) p
          have h3 := restrictNormDAG_three_gate_elimination htrim hpos p hrd0 f hf_pos hf_rd
          have hsub_lt : (restrictNormDAG Dt p bp).numGates < 3 * (d + 1) := by
            dsimp only [bp] at h3 ⊢
            rcases h3 with hz | hle3 <;> omega
          have hrec := ih (xor sign bp) (restrictNormDAG Dt p bp) hsub_lt
          rw [hD_eq_Dt, ← (restrictNormDAG_spec Dt p bp).2.1, parity_insertBit]
          have hxor_assoc : ∀ a b c : Bool, xor a (xor b c) = xor (xor a b) c := by
            intro a b c; cases a <;> cases b <;> cases c <;> rfl
          rw [hxor_assoc]; exact hrec
        | none =>
          dsimp only
          set bq := xor g0.isOr g0.rhs.neg
          set x0 : BitString (m + 1) := fun i ↦ if i = q then bq else false
          split_ifs with hx0
          · rw [hD_eq_Dt]; exact bne_iff_ne.mp hx0
          · rw [hD_eq_Dt]
            have hx0_eq : Dt.eval x0 = xor sign (parity (m + 1) x0) :=
              Decidable.byContradiction fun hne ↦ hx0 (bne_iff_ne.mpr hne)
            have hno_later_p : ∀ g : Fin Dt.numGates, 0 < g.val →
                (Dt.gates g).readsInput p = false := by
              intro g hg_pos
              have hg_in : g ∈ (List.finRange Dt.numGates).filter (fun x ↦ decide (0 < x.val)) :=
                List.mem_filter.mpr ⟨List.mem_finRange g, decide_eq_true hg_pos⟩
              have hnot := List.find?_eq_none.mp hlat g hg_in
              cases h : (Dt.gates g).readsInput p
              · rfl
              · exact False.elim (hnot h)
            let x1 := flipBit x0 p
            have hgv_agree : ∀ (k : ℕ) (hk : k < Dt.numGates),
                Dt.gateVals x1 Dt.numGates le_rfl ⟨k, hk⟩ =
                  Dt.gateVals x0 Dt.numGates le_rfl ⟨k, hk⟩ := by
              intro k
              refine Nat.strong_induction_on k fun idx ih_g hidx ↦ ?_
              rw [NormDAG.gateVals_eq Dt x1 ⟨idx, hidx⟩, NormDAG.gateVals_eq Dt x0 ⟨idx, hidx⟩]
              by_cases hidx0 : idx = 0
              · subst hidx0
                let prev1 : Fin 0 → Bool := fun j ↦
                  Dt.gateVals x1 Dt.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt hidx⟩
                let prev0 : Fin 0 → Bool := fun j ↦
                  Dt.gateVals x0 Dt.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt hidx⟩
                change g0.evalWith x1 prev1 = g0.evalWith x0 prev0
                rw [NormGate.evalWith_eq, NormGate.evalWith_eq]
                have hr1 : g0.rhs.evalWith x1 prev1 = g0.isOr := by
                  rw [NormLit.evalWith_eq, hq_rhs, NormRef.evalWith_input]
                  dsimp only [x1]
                  rw [flipBit_ne x0 hpq.symm]
                  have hxq : x0 q = bq := by simp [x0]
                  rw [hxq]
                  dsimp only [bq]; cases g0.isOr <;> cases g0.rhs.neg <;> rfl
                have hr0 : g0.rhs.evalWith x0 prev0 = g0.isOr := by
                  rw [NormLit.evalWith_eq, hq_rhs, NormRef.evalWith_input]
                  have hxq : x0 q = bq := by simp [x0]
                  rw [hxq]
                  dsimp only [bq]; cases g0.isOr <;> cases g0.rhs.neg <;> rfl
                rw [hr1, hr0]
                cases g0.isOr <;> simp
              · have hidx_pos : 0 < idx := Nat.pos_of_ne_zero hidx0
                have hno_p := hno_later_p ⟨idx, hidx⟩ hidx_pos
                rw [NormGate.readsInput_eq_or, Bool.or_eq_false_iff] at hno_p
                have href_eq : ∀ (r : NormRef (m + 1) idx), r.isInputEq p = false →
                    r.evalWith x1 (fun j : Fin idx ↦
                      Dt.gateVals x1 Dt.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt hidx⟩) =
                    r.evalWith x0 (fun j : Fin idx ↦
                      Dt.gateVals x0 Dt.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt hidx⟩) := by
                  intro r hrp
                  cases r with
                  | input i =>
                    simp only [NormRef.isInputEq_input, decide_eq_false_iff_not] at hrp
                    rw [NormRef.evalWith_input, NormRef.evalWith_input]
                    exact flipBit_ne x0 hrp
                  | gate j => exact ih_g j.val j.isLt (Nat.lt_trans j.isLt hidx)
                rw [NormGate.evalWith_eq, NormGate.evalWith_eq, NormLit.evalWith_eq,
                  NormLit.evalWith_eq, NormLit.evalWith_eq, NormLit.evalWith_eq,
                  href_eq _ hno_p.1, href_eq _ hno_p.2]
            rcases NormDAG.trim_pos_output_is_last_gate htrim hpos with ⟨g_out, neg_out, hout, _⟩
            have hev_same : Dt.eval x1 = Dt.eval x0 := by
              rw [NormDAG.eval_eq_output, NormDAG.eval_eq_output, hout, NormVal.evalWith_lit,
                NormVal.evalWith_lit, NormLit.evalWith_eq, NormLit.evalWith_eq,
                NormRef.evalWith_gate, NormRef.evalWith_gate, hgv_agree g_out.val g_out.isLt]
            intro hbad
            rw [hev_same, hx0_eq, parity_flipBit x0 p] at hbad
            revert hbad; cases sign <;> cases parity (m + 1) x0 <;> intro h <;> cases h
      · simp only [hpos, ↓reduceDIte]
        have hzero : Dt.numGates = 0 := by omega
        let p0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
        have hsub_lt : (restrictNormDAG Dt p0 false).numGates < 3 * (d + 1) := by
          have hle := (restrictNormDAG_spec Dt p0 false).1; omega
        have hrec := ih sign (restrictNormDAG Dt p0 false) hsub_lt
        rw [hD_eq_Dt, ← (restrictNormDAG_spec Dt p0 false).2.1, parity_insertBit, Bool.false_xor]
        exact hrec
  intro n hn sign D hlt
  match n with
  | 0 => exfalso; omega
  | 1 => exfalso; omega
  | d + 2 => exact hind d sign D hlt

/-- **Constructive Gate-Elimination Parity Refuter (`refuteParity`, Algorithm 2)**:
total explicit witness-producing function mapping any `n`-input De Morgan `Cslib.Circuits.Circuit`
to an assignment `refuteParity C : BitString n`. -/
@[expose] def refuteParity {n : ℕ} (C : Circuit Boolean.signature n 1) : BitString n :=
  refuteSignedParity n false (compileCircuitToNormDAG C)

/-- `refuteParity` compiles `C` and calls `refuteSignedParity n false`. -/
theorem refuteParity_eq {n : ℕ} (C : Circuit Boolean.signature n 1) :
    refuteParity C = refuteSignedParity n false (compileCircuitToNormDAG C) := rfl

/-- **Constructive Parity Separation (`refuteParity_spec`, Section 5)**:
for every `n ≥ 2` and every `n`-input De Morgan circuit `C` with binary gate cost
`C.program.cost Boolean.binaryCost < 3 * (n - 1)`, `refuteParity C` explicitly falsifies
`C(x) = parity n x`. -/
theorem refuteParity_spec {n : ℕ} (hn : 2 ≤ n) (C : Circuit Boolean.signature n 1)
    (hsmall : C.program.cost Boolean.binaryCost < 3 * (n - 1)) :
    C.eval Boolean.interpretation (refuteParity C) 0 ≠ parity n (refuteParity C) := by
  rcases compileCircuitToNormDAG_spec C with ⟨hcnt, _, hev⟩
  have hlt : (compileCircuitToNormDAG C).numGates < 3 * (n - 1) := Nat.lt_of_le_of_lt hcnt hsmall
  have href := refuteSignedParity_spec hn false (compileCircuitToNormDAG C) hlt
  rw [Bool.false_xor] at href
  unfold refuteParity
  rw [← hev]
  exact href

/-- Size-bounded corollary of `refuteParity_spec` (since `Program.cost Boolean.binaryCost ≤ size`).
-/
theorem refuteParity_of_size_lt {n : ℕ} (hn : 2 ≤ n) (C : Circuit Boolean.signature n 1)
    (hsmall : C.size < 3 * (n - 1)) :
    C.eval Boolean.interpretation (refuteParity C) 0 ≠ parity n (refuteParity C) := by
  have hle : ∀ {g : ℕ} (p : Program Boolean.signature n g), p.cost Boolean.binaryCost ≤ g := by
    intro g p
    induction p with
    | empty => exact le_rfl
    | gate p line ih =>
      rw [Program.cost_gate]; cases line.op <;> simp [Boolean.binaryCost] <;> omega
  exact refuteParity_spec hn C (Nat.lt_of_le_of_lt (hle C.program) hsmall)

/-- Constructive `U_2` parity refuter: translates `U : Circuit u2Signature n 1` via `u2ToDeMorgan`
and runs `refuteParity`. -/
def refuteParityU2 {n : ℕ} (U : Circuit u2Signature n 1) : BitString n :=
  refuteParity (u2ToDeMorgan U)

/-- Correctness of `refuteParityU2`: for `n ≥ 2` and `U.size < 3 * (n - 1)`, `refuteParityU2 U`
explicitly falsifies `U(x) = parity n x`. -/
theorem refuteParityU2_spec {n : ℕ} (hn : 2 ≤ n) (U : Circuit u2Signature n 1)
    (hsmall : U.size < 3 * (n - 1)) :
    U.eval u2Interpretation (refuteParityU2 U) 0 ≠ parity n (refuteParityU2 U) := by
  rcases u2ToDeMorgan_spec U with ⟨hcnt, _, hev⟩
  have href := refuteParity_spec hn (u2ToDeMorgan U) (Nat.lt_of_le_of_lt hcnt hsmall)
  unfold refuteParityU2
  rw [← hev]
  exact href

/-! ## 3. Theorem `\label{thm:schnorr}` (Constructive Lower Bound and Exact Tightness) -/

/-- **Theorem `\label{thm:schnorr}` (`05-XOR-lower-bounds.tex:31-33`, Appendix C)**:
every De Morgan circuit computing `Cslib.parity n` (`n ≥ 1`) requires at least `3 * (n - 1)`
costly binary (`∧` / `∨`) gates, proved constructively via `refuteParity_spec`. -/
theorem schnorr_demorgan_parity_lower_bound {n : ℕ} (_hn : 1 ≤ n)
    (C : Circuit Boolean.signature n 1)
    (hC : ∀ x : BitString n, C.eval Boolean.interpretation x 0 = parity n x) :
    3 * (n - 1) ≤ C.program.cost Boolean.binaryCost := by
  by_cases hn2 : 2 ≤ n
  · refine Decidable.byContradiction fun hlt ↦ ?_
    exact refuteParity_spec hn2 C (by omega) (hC (refuteParity C))
  · omega

/-- **Schnorr's `3 * (n - 1)` `U_2` lower bound for `Cslib.parity n`**, derived constructively
from `refuteParityU2_spec`. -/
theorem schnorr_u2_parity_lower_bound {n : ℕ} (_hn : 1 ≤ n) (U : Circuit u2Signature n 1)
    (hU : ∀ x : BitString n, U.eval u2Interpretation x 0 = parity n x) :
    3 * (n - 1) ≤ U.size := by
  by_cases hn2 : 2 ≤ n
  · refine Decidable.byContradiction fun hlt ↦ ?_
    exact refuteParityU2_spec hn2 U (by omega) (hU (refuteParityU2 U))
  · omega

/-- **Exact Sharpness of Schnorr's De Morgan Parity Bound**:
for every `n ≥ 1`, `Cslib.parity n` is computable by a De Morgan circuit of binary cost `≤ s`
if and only if `3 * (n - 1) ≤ s` (upper bound via `Cslib.Circuits.Boolean.exists_computes_parity`).
-/
theorem schnorr_demorgan_parity_tight_iff {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    (∃ C : Circuit Boolean.signature n 1,
      C.program.cost Boolean.binaryCost ≤ s ∧
      ∀ x : BitString n, C.eval Boolean.interpretation x 0 = parity n x) ↔
    3 * (n - 1) ≤ s := by
  constructor
  · rintro ⟨C, hCs, hCev⟩
    exact le_trans (schnorr_demorgan_parity_lower_bound hn C hCev) hCs
  · intro hs
    cases n with
    | zero => omega
    | succ m =>
      rcases Boolean.exists_computes_parity m with ⟨C, hCcomp, hCcost, _⟩
      refine ⟨C, by omega, fun x ↦ ?_⟩
      exact congrFun (hCcomp x) 0

/-- **Exact Sharpness of Schnorr's `U_2` Parity Bound**:
for every `n ≥ 2`, `Cslib.parity n` is computable by a `U_2` circuit of size `≤ s` if and only if
`3 * (n - 1) ≤ s` (combining `schnorr_demorgan_parity_tight_iff` with `u2_demorgan_size_depth_iff`).
-/
theorem schnorr_u2_parity_tight_iff {n : ℕ} (hn : 2 ≤ n) (s : ℕ) :
    (∃ U : Circuit u2Signature n 1,
      U.size ≤ s ∧
      ∀ x : BitString n, U.eval u2Interpretation x 0 = parity n x) ↔
    3 * (n - 1) ≤ s := by
  constructor
  · rintro ⟨U, hUs, hUev⟩
    exact le_trans (schnorr_u2_parity_lower_bound (by omega) U hUev) hUs
  · intro hs
    rcases (schnorr_demorgan_parity_tight_iff (by omega) s).mpr hs with ⟨C, hCs, hCev⟩
    have hiff := u2_demorgan_size_depth_iff (parity n) (parity_ne_const (by omega))
      (parity_ne_negInput hn) s (C.depthWith Boolean.binaryCost)
    rcases hiff.mpr ⟨C, hCs, le_rfl, hCev⟩ with ⟨U, hUs, _, hUev⟩
    exact ⟨U, hUs, hUev⟩

/-! ## 4. Concrete Non-Vacuity Witnesses (`n = 2, 3, 4`) -/

/-- Undersized 2-binary-gate De Morgan candidate for `parity 2` (`(x₀ ∨ x₁) ∧ ¬x₀`, cost `2 < 3`).
-/
def undersizedParityCand2 : Circuit Boolean.signature 2 1 :=
  let p0 : Program Boolean.signature 2 0 := .empty
  let p1 := p0.gate ⟨.or, ![.input 0, .input 1]⟩
  let p2 := p1.gate ⟨.not, ![.input 0]⟩
  let p3 := p2.gate ⟨.and, ![.gate ⟨0, by decide⟩, .gate ⟨1, by decide⟩]⟩
  { size := 3, program := p3, outputs := fun _ ↦ .gate ⟨2, by decide⟩ }

/-- Verified refuter witness at `n = 2`. -/
theorem concrete_refuteParity_n2 :
    undersizedParityCand2.program.cost Boolean.binaryCost = 2 ∧
    undersizedParityCand2.eval Boolean.interpretation
      (refuteParity undersizedParityCand2) 0 ≠
      parity 2 (refuteParity undersizedParityCand2) := by
  have hc : undersizedParityCand2.program.cost Boolean.binaryCost = 2 := by
    simp [undersizedParityCand2, Program.cost_gate, Program.cost_empty, Boolean.binaryCost]
  exact ⟨hc, refuteParity_spec (by decide) undersizedParityCand2 (by omega)⟩

/-- Undersized 5-binary-gate De Morgan candidate for `parity 3` (cost `5 < 6`). -/
def undersizedParityCand3 : Circuit Boolean.signature 3 1 :=
  let p1 := (Program.empty : Program Boolean.signature 3 0).appendXor (.input 0) (.input 1)
  let p2 := p1.gate ⟨.or, ![.gate ⟨3, by decide⟩, .input 2]⟩
  let p3 := p2.gate ⟨.and, ![.gate ⟨4, by decide⟩, .input 2]⟩
  { size := 6, program := p3, outputs := fun _ ↦ .gate ⟨5, by decide⟩ }

/-- Verified refuter witness at `n = 3`. -/
theorem concrete_refuteParity_n3 :
    undersizedParityCand3.program.cost Boolean.binaryCost = 5 ∧
    undersizedParityCand3.eval Boolean.interpretation
      (refuteParity undersizedParityCand3) 0 ≠
      parity 3 (refuteParity undersizedParityCand3) := by
  have hc : undersizedParityCand3.program.cost Boolean.binaryCost = 5 := by
    dsimp only [undersizedParityCand3]
    rw [Program.cost_gate, Program.cost_gate, Program.cost_appendXor, Program.cost_empty]
    rfl
  exact ⟨hc, refuteParity_spec (by decide) undersizedParityCand3 (by omega)⟩

/-- Undersized 8-binary-gate De Morgan candidate for `parity 4` (cost `8 < 9`). -/
def undersizedParityCand4 : Circuit Boolean.signature 4 1 :=
  let p1 := (Program.empty : Program Boolean.signature 4 0).appendXor (.input 0) (.input 1)
  let p2 := p1.appendXor (.gate ⟨3, by decide⟩) (.input 2)
  let p3 := p2.gate ⟨.or, ![.gate ⟨7, by decide⟩, .input 3]⟩
  let p4 := p3.gate ⟨.and, ![.gate ⟨8, by decide⟩, .input 3]⟩
  { size := 10, program := p4, outputs := fun _ ↦ .gate ⟨9, by decide⟩ }

/-- Verified refuter witness at `n = 4`. -/
theorem concrete_refuteParity_n4 :
    undersizedParityCand4.program.cost Boolean.binaryCost = 8 ∧
    undersizedParityCand4.eval Boolean.interpretation
      (refuteParity undersizedParityCand4) 0 ≠
      parity 4 (refuteParity undersizedParityCand4) := by
  have hc : undersizedParityCand4.program.cost Boolean.binaryCost = 8 := by
    dsimp only [undersizedParityCand4]
    rw [Program.cost_gate, Program.cost_gate, Program.cost_appendXor, Program.cost_appendXor,
      Program.cost_empty]
    rfl
  exact ⟨hc, refuteParity_spec (by decide) undersizedParityCand4 (by omega)⟩

end Papers.arxiv_2602_17942
