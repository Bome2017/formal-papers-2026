module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Gutowski, Mikołaj Rams, "A Note on
   the Complexity of Directed Clique", arXiv:2602.11773 (v1), https://arxiv.org/abs/2602.11773v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11773.SlotEncoding
public import PaperLib.Computability.Complexity.DirectedClique.Basic

/-!
# Finite Digraph Realization and Language-Membership Equivalence of the Reduction

This module formalizes the arithmetic slot-code adjacency relation, concrete `Fin (N Φ)` digraph
realization, and many-one language-membership equivalence for the Section 2 reduction of
Grzegorz Gutowski and Mikołaj Rams, *"A Note on the Complexity of Directed Clique"*
(`arXiv:2602.11773v1`), under standard Lean axioms:

1. **Arithmetic adjacency on slot codes (`binCodeAdj`, `portMidCodeAdj`, `copyLeftCodeAdj`,
   `copyRightCodeAdj`, `copyIntCodeAdj`, `slotInGroup`, `slotGroupKP`, `slotGadgetAdj`,
   `slotCrossAdj`, `slotAdj`)**:
   computes internal binary-gadget, copy-gadget, opposite-arc `Y`-pair, and cross-clause
   compatibility arcs directly on raw natural-number slot codes.
2. **Concrete finite digraph and isomorphism (`finReductionDigraph`,
   `instDecidableRelFinReductionDigraphAdj`, `finReductionDigraph_iso`)**:
   realizes the reduction on `Fin (N Φ)` with zero dummy vertices and exhibits an explicit
   `Digraph.Iso` to `reductionDigraph Φ` whenever `6 < Φ.clauses.length`.
3. **Many-one reduction instance (`reductionInstance`,
   `mem_sigma2DistinctThreeSATLanguage_iff_reductionInstance`)**:
   maps valid distinct-variable instances with `6 < Φ.clauses.length` to
   `(⟨N Φ, finReductionDigraph Φ⟩, reductionTarget Φ)` and invalid inputs to the fixed
   no-instance `(Digraph.cycTournamentFinThreeInst.1, 1)`.

## Main declarations

- `Papers.arxiv_2602_11773.slotGadgetAdj`
- `Papers.arxiv_2602_11773.slotCrossAdj`
- `Papers.arxiv_2602_11773.slotAdj`
- `Papers.arxiv_2602_11773.finReductionDigraph`
- `Papers.arxiv_2602_11773.finReductionDigraph_iso`
- `Papers.arxiv_2602_11773.reductionInstance`
- `Papers.arxiv_2602_11773.mem_sigma2DistinctThreeSATLanguage_iff_reductionInstance`

## Source correspondence

- `directed_clique.tex` (`arXiv:2602.11773v1`, Section 2,
  lines 229–232 and 347–416): concrete finite-graph realization of the reduction from
  `Existential-2-Level-3-CNF` to `DirectedClique`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_11773

open Computability

/-! ### 1. Arithmetic Adjacency on Slot Codes and `finReductionDigraph` -/

private lemma mul_add_div_eq {a b c : ℕ} (hb : 0 < b) (hc : c < b) : (a * b + c) / b = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hc, zero_add]

private lemma mul_add_mod_eq {a b c : ℕ} (hc : c < b) : (a * b + c) % b = c := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

/-- Arithmetic binary-gadget adjacency on quotient-remainder codes `r₁, r₂ < 7 * t`. -/
def binCodeAdj (t r₁ r₂ : ℕ) : Bool :=
  let q₁ := r₁ / t; let i₁ := r₁ % t; let q₂ := r₂ / t; let i₂ := r₂ % t
  (decide (q₁ = 0) && decide (q₂ = 1)) || (decide (q₁ = 2) && decide (q₂ = 0)) ||
    (decide (q₁ = 1) && decide (q₂ = 3)) || (decide (q₁ = 3) && decide (q₂ = 2)) ||
    (decide (q₁ = 1) && decide (q₂ = 2)) || (decide (q₁ = 2) && decide (q₂ = 1)) ||
    (decide (q₁ = 4) && decide (q₂ < 3)) || (decide (q₁ < 3) && decide (q₂ = 4)) ||
    (decide (q₁ = 4) && decide (q₂ = 4) && !(decide (i₁ = i₂))) ||
    (decide (q₁ = 5) && (decide (q₂ = 1) || decide (q₂ = 3))) ||
    ((decide (q₁ = 1) || decide (q₁ = 3)) && decide (q₂ = 5)) ||
    (decide (q₁ = 5) && decide (q₂ = 5) && !(decide (i₁ = i₂))) ||
    (decide (q₁ = 6) && (decide (q₂ = 2) || decide (q₂ = 3))) ||
    ((decide (q₁ = 2) || decide (q₁ = 3)) && decide (q₂ = 6)) ||
    (decide (q₁ = 6) && decide (q₂ = 6) && !(decide (i₁ = i₂)))

private lemma binCodeAdj_eq {t : ℕ} (ht : 2 ≤ t) (u v : BinaryVertex t) :
    binCodeAdj t (binToCode u) (binToCode v) = binaryAdj u v := by
  rw [binaryAdj_def]
  cases u <;> cases v <;>
    simp only [binCodeAdj, binToCode_div ht, binToCode_mod ht, bne, Nat.reduceEqDiff, Nat.reduceLT,
      decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
      Bool.false_or, Bool.or_true, Bool.or_false]
  all_goals rfl

/-- Arithmetic port-to-middle adjacency on quotient-remainder codes. -/
def portMidCodeAdj (t r₁ r₂ : ℕ) : Bool :=
  let q₁ := r₁ / t; let q₂ := r₂ / t
  (decide (q₁ = 0) && decide (q₂ < 3)) ||
    (decide (q₁ = 1) && (decide (q₂ = 0) || decide (q₂ = 2))) ||
    (decide (q₁ = 2) && (decide (q₂ = 0) || decide (q₂ = 1)))

/-- Arithmetic left-port-to-internal copy-gadget adjacency on codes. -/
def copyLeftCodeAdj (t r₁ r₂ : ℕ) : Bool :=
  let q₁ := r₁ / t; let q₂ := r₂ / t
  (decide (q₂ < 7) && portMidCodeAdj t r₁ r₂) ||
    ((decide (q₁ = 0) || decide (q₁ = 1)) && decide (q₂ = 7)) ||
    ((decide (q₁ = 0) || decide (q₁ = 2)) && decide (q₂ = 8))

/-- Arithmetic right-port-to-internal copy-gadget adjacency on codes. -/
def copyRightCodeAdj (t r₁ r₂ : ℕ) : Bool :=
  let q₁ := r₁ / t; let q₂ := r₂ / t
  (decide (q₂ < 7) && portMidCodeAdj t r₁ r₂) ||
    ((decide (q₁ = 0) || decide (q₁ = 1)) && decide (q₂ = 9)) ||
    ((decide (q₁ = 0) || decide (q₁ = 2)) && decide (q₂ = 10))

/-- Arithmetic internal copy-gadget adjacency on codes `r₁, r₂ < 11 * t`. -/
def copyIntCodeAdj (t r₁ r₂ : ℕ) : Bool :=
  let q₁ := r₁ / t; let i₁ := r₁ % t; let q₂ := r₂ / t; let i₂ := r₂ % t
  (decide (q₁ < 7) && decide (q₂ < 7) && binCodeAdj t r₁ r₂) ||
    (decide (7 ≤ q₁) && decide (q₁ < 11) && decide (q₁ = q₂) && !(decide (i₁ = i₂))) ||
    ((decide (q₁ = 0) || decide (q₁ = 2)) && (decide (q₂ = 7) || decide (q₂ = 9))) ||
    ((decide (q₁ = 7) || decide (q₁ = 9)) && (decide (q₂ = 0) || decide (q₂ = 2))) ||
    ((decide (q₁ = 0) || decide (q₁ = 1)) && (decide (q₂ = 8) || decide (q₂ = 10))) ||
    ((decide (q₁ = 8) || decide (q₁ = 10)) && (decide (q₂ = 0) || decide (q₂ = 1)))

private lemma copyLeftCodeAdj_eq {t : ℕ} (ht : 3 ≤ t) (u : BinaryVertex t) (v : CopyIntVertex t) :
    copyLeftCodeAdj t (binToCode u) (copyToCode v) = copyLeftIntAdj u v := by
  have ht2 : 2 ≤ t := by omega
  cases v with
  | mid b =>
    cases u <;> cases b <;>
      (simp only [copyLeftCodeAdj, portMidCodeAdj, copyToCode_div ht, binToCode_div ht2]; rfl)
  | a1 i | a2 i | a3 i | a4 i =>
    cases u <;>
      (simp only [copyLeftCodeAdj, portMidCodeAdj, copyToCode_div ht, binToCode_div ht2]; rfl)

private lemma copyRightCodeAdj_eq {t : ℕ} (ht : 3 ≤ t) (u : BinaryVertex t)
    (v : CopyIntVertex t) :
    copyRightCodeAdj t (binToCode u) (copyToCode v) = copyRightIntAdj u v := by
  have ht2 : 2 ≤ t := by omega
  cases v with
  | mid b =>
    cases u <;> cases b <;>
      (simp only [copyRightCodeAdj, portMidCodeAdj, copyToCode_div ht, binToCode_div ht2]; rfl)
  | a1 i | a2 i | a3 i | a4 i =>
    cases u <;>
      (simp only [copyRightCodeAdj, portMidCodeAdj, copyToCode_div ht, binToCode_div ht2]; rfl)

private lemma copyIntCodeAdj_eq {t : ℕ} (ht : 3 ≤ t) (u v : CopyIntVertex t) :
    copyIntCodeAdj t (copyToCode u) (copyToCode v) = copyIntAdj u v := by
  have ht2 : 2 ≤ t := by omega
  have ht0 : 0 < t := by omega
  cases u with
  | mid a =>
    cases v with
    | mid b =>
      have ha : binToCode a / t < 7 :=
        (Nat.div_lt_iff_lt_mul ht0).mpr (by have := binToCode_lt ht2 a; omega)
      have hb : binToCode b / t < 7 :=
        (Nat.div_lt_iff_lt_mul ht0).mpr (by have := binToCode_lt ht2 b; omega)
      have hne : ∀ x < 7, ¬ (7 ≤ x) := fun _ h ↦ by omega
      have hne' : ∀ x < 7, ¬ (x = 7) ∧ ¬ (x = 9) ∧ ¬ (x = 8) ∧ ¬ (x = 10) := fun _ h ↦ by omega
      simp only [copyIntCodeAdj, copyToCode_mid, ha, hb, decide_true, hne _ ha, decide_false,
        Bool.true_and, Bool.false_and, Bool.or_false, Bool.and_false,
        (hne' _ ha).1, (hne' _ ha).2.1, (hne' _ ha).2.2.1, (hne' _ ha).2.2.2,
        (hne' _ hb).1, (hne' _ hb).2.1, (hne' _ hb).2.2.1, (hne' _ hb).2.2.2]
      exact binCodeAdj_eq ht2 a b
    | a1 j | a2 j | a3 j | a4 j =>
      cases a <;> (simp only [copyIntCodeAdj, copyToCode_div ht, binToCode_div ht2]; rfl)
  | a1 i | a2 i | a3 i | a4 i =>
    cases v with
    | mid b =>
      cases b <;> (simp only [copyIntCodeAdj, copyToCode_div ht, binToCode_div ht2]; rfl)
    | a1 j | a2 j | a3 j | a4 j =>
      simp only [copyIntCodeAdj, copyToCode_div ht, copyToCode_mod ht]
      first
      | rfl
      | (have h : (!(decide (i.1 = j.1))) = (i != j) :=
           Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff])
         have h7 : decide (7 ≤ 7) = true ∧ decide (7 ≤ 8) = true ∧
             decide (7 ≤ 9) = true ∧ decide (7 ≤ 10) = true := by decide
         change _ = (i != j)
         simpa only [h7.1, h7.2.1, h7.2.2.1, h7.2.2.2, Nat.reduceLT, Nat.reduceEqDiff,
           decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.and_true,
           Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false] using h)

/-- Arithmetic predicate checking whether slot `s` belongs to a clause literal group. -/
def slotInGroup (Φ : Sigma2ThreeSATInstance) (s : ℕ) : Bool :=
  let t := reductionTarget Φ; let xLim := xSlotLimit Φ; let yLim := ySlotLimit Φ
  if decide (s < xLim) then
    let kp := s / (7 * t); let q := (s % (7 * t)) / t
    let pol := litPolBool Φ (kp / 3) (kp % 3)
    decide (q = 0) || (pol && decide (q = 2)) || (!pol && decide (q = 1))
  else decide (s < yLim)

/-- Clause-literal index `k * 3 + p` associated to a group slot `s`. -/
def slotGroupKP (Φ : Sigma2ThreeSATInstance) (s : ℕ) : ℕ :=
  if decide (s < xSlotLimit Φ) then s / (7 * reductionTarget Φ) else (s - xSlotLimit Φ) / 2

/-- Arithmetic internal gadget adjacency on raw slot codes `s₁, s₂`. -/
def slotGadgetAdj (Φ : Sigma2ThreeSATInstance) (s₁ s₂ : ℕ) : Bool :=
  let c := Φ.clauses.length; let t := reductionTarget Φ
  let xLim := xSlotLimit Φ; let yLim := ySlotLimit Φ
  let inX₁ := decide (s₁ < xLim); let inX₂ := decide (s₂ < xLim)
  let inY₁ := !inX₁ && decide (s₁ < yLim); let inY₂ := !inX₂ && decide (s₂ < yLim)
  let inC₁ := !decide (s₁ < yLim); let inC₂ := !decide (s₂ < yLim)
  let xkp₁ := s₁ / (7 * t); let xr₁ := s₁ % (7 * t)
  let xkp₂ := s₂ / (7 * t); let xr₂ := s₂ % (7 * t)
  let ykp₁ := (s₁ - xLim) / 2; let yb₁ := (s₁ - xLim) % 2
  let ykp₂ := (s₂ - xLim) / 2; let yb₂ := (s₂ - xLim) % 2
  let cp₁ := (s₁ - yLim) / (11 * t); let cr₁ := (s₁ - yLim) % (11 * t)
  let cp₂ := (s₂ - yLim) / (11 * t); let cr₂ := (s₂ - yLim) % (11 * t)
  let cl₁ := cp₁ / (3 * c); let crg₁ := cp₁ % (3 * c)
  let cl₂ := cp₂ / (3 * c); let crg₂ := cp₂ % (3 * c)
  (inX₁ && inX₂ && decide (xkp₁ = xkp₂) && binCodeAdj t xr₁ xr₂) ||
    (inY₁ && inY₂ && decide (ykp₁ = ykp₂) && !(decide (yb₁ = yb₂))) ||
    (inX₁ && inC₂ &&
      ((decide (xkp₁ = cl₂) && copyLeftCodeAdj t xr₁ cr₂) ||
        (decide (xkp₁ = crg₂) && copyRightCodeAdj t xr₁ cr₂))) ||
    (inC₁ && inX₂ &&
      ((decide (xkp₂ = cl₁) && copyLeftCodeAdj t xr₂ cr₁) ||
        (decide (xkp₂ = crg₁) && copyRightCodeAdj t xr₂ cr₁))) ||
    (inC₁ && inC₂ && decide (cp₁ = cp₂) && copyIntCodeAdj t cr₁ cr₂)

/-- Arithmetic cross-clause adjacency on raw slot codes `s₁, s₂`. -/
def slotCrossAdj (Φ : Sigma2ThreeSATInstance) (s₁ s₂ : ℕ) : Bool :=
  let kp₁ := slotGroupKP Φ s₁; let kp₂ := slotGroupKP Φ s₂
  let k₁ := kp₁ / 3; let p₁ := kp₁ % 3; let k₂ := kp₂ / 3; let p₂ := kp₂ % 3
  slotInGroup Φ s₁ && slotInGroup Φ s₂ && !(decide (k₁ = k₂)) &&
    (!(decide (litVarNat Φ k₁ p₁ = litVarNat Φ k₂ p₂)) ||
      (litPolBool Φ k₁ p₁ == litPolBool Φ k₂ p₂))

/-- Full arithmetic adjacency predicate on raw slot codes `s₁, s₂`. -/
def slotAdj (Φ : Sigma2ThreeSATInstance) (s₁ s₂ : ℕ) : Bool :=
  slotGadgetAdj Φ s₁ s₂ || slotCrossAdj Φ s₁ s₂

private lemma slotInGroup_vertexToSlot {Φ : Sigma2ThreeSATInstance} (hc : 6 < Φ.clauses.length)
    (w : ReductionVertex Φ) :
    slotInGroup Φ (vertexToSlot Φ w) = match w with
      | .xBin k p h v => inClauseGroup Φ k p (.xBin k p h v)
      | .yPair _ _ _ _ => true | .copyInt _ _ _ _ _ _ => false := by
  have ht2 : 2 ≤ reductionTarget Φ := by rw [reductionTarget_def]; omega
  cases w with
  | xBin k p h v =>
    rw [slotInGroup]
    simp only [xBin_slot_lt hc k p h v, decide_true, ↓reduceIte, xBin_slot_div hc, xBin_slot_mod hc,
      mul_add_div_eq (by omega : 0 < 3) p.2, mul_add_mod_eq p.2, litPolBool_eq, inClauseGroup_def]
    cases v <;> cases hpol : (occLit Φ k p).2 <;> simp [binToCode_div ht2]
  | yPair k p h b =>
    have hbd := yPair_slot_bounds k p h b; simp [slotInGroup, hbd.1, hbd.2]
  | copyInt k₁ p₁ k₂ p₂ h u =>
    have hbd := copyInt_slot_bounds k₁ p₁ k₂ p₂ h u
    simp [slotInGroup, hbd.1, hbd.2]

private lemma slotCrossAdj_vertexToSlot {Φ : Sigma2ThreeSATInstance} (hc : 6 < Φ.clauses.length)
    (u v : ReductionVertex Φ) :
    slotCrossAdj Φ (vertexToSlot Φ u) (vertexToSlot Φ v) = crossClauseAdj Φ u v := by
  have hkp_x : ∀ (k : Fin Φ.clauses.length) (p : Fin 3) h b,
      slotGroupKP Φ (vertexToSlot Φ (.xBin k p h b)) = k.1 * 3 + p.1 := fun k p h b ↦ by
    simp [slotGroupKP, xBin_slot_lt hc k p h b, xBin_slot_div hc]
  have hkp_y : ∀ (k : Fin Φ.clauses.length) (p : Fin 3) h b,
      slotGroupKP Φ (vertexToSlot Φ (.yPair k p h b)) = k.1 * 3 + p.1 := fun k p h b ↦ by
    have hb : cond b 1 0 < 2 := by cases b <;> decide
    simp only [slotGroupKP, (yPair_slot_bounds k p h b).1, decide_false, Bool.false_eq_true,
      ↓reduceIte, yPair_slot_sub]
    exact mul_add_div_eq (by omega : 0 < 2) hb
  have hcompat : ∀ (k₁ k₂ : Fin Φ.clauses.length) (p₁ p₂ : Fin 3),
      (!(decide (k₁.1 = k₂.1)) &&
        (!(decide (litVarNat Φ k₁.1 p₁.1 = litVarNat Φ k₂.1 p₂.1)) ||
          (litPolBool Φ k₁.1 p₁.1 == litPolBool Φ k₂.1 p₂.1))) =
        groupsCompatible Φ k₁ p₁ k₂ p₂ := fun k₁ k₂ p₁ p₂ ↦ by
    rw [groupsCompatible_def, litVarNat_eq, litVarNat_eq, litPolBool_eq, litPolBool_eq]
    exact Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff])
  apply Bool.eq_iff_iff.mpr; rw [crossClauseAdj_eq_true_iff]
  cases u with
  | copyInt _ _ _ _ _ _ => simp [slotCrossAdj, slotInGroup_vertexToSlot hc]
  | xBin k₁ p₁ h₁ a =>
    cases v with
    | copyInt _ _ _ _ _ _ => simp [slotCrossAdj, slotInGroup_vertexToSlot hc]
    | xBin k₂ p₂ h₂ b =>
      simp only [slotCrossAdj, slotInGroup_vertexToSlot hc, hkp_x,
        mul_add_div_eq (by omega : 0 < 3) p₁.2, mul_add_mod_eq p₁.2,
        mul_add_div_eq (by omega : 0 < 3) p₂.2, mul_add_mod_eq p₂.2]
      rw [Bool.and_assoc, Bool.and_assoc, hcompat]
      refine ⟨fun h ↦ ?_, fun ⟨ka, pa, kb, pb, ha, hb, hcomp⟩ ↦ ?_⟩
      · simp only [Bool.and_eq_true] at h; exact ⟨k₁, p₁, k₂, p₂, h.1, h.2.1, h.2.2⟩
      · obtain ⟨rfl, rfl, _⟩ := (inClauseGroup_xBin_iff Φ ka k₁ pa p₁ h₁ a).mp ha
        obtain ⟨rfl, rfl, _⟩ := (inClauseGroup_xBin_iff Φ kb k₂ pb p₂ h₂ b).mp hb
        simp [ha, hb, hcomp]
    | yPair k₂ p₂ h₂ b =>
      simp only [slotCrossAdj, slotInGroup_vertexToSlot hc, hkp_x, hkp_y, Bool.and_true,
        mul_add_div_eq (by omega : 0 < 3) p₁.2, mul_add_mod_eq p₁.2,
        mul_add_div_eq (by omega : 0 < 3) p₂.2, mul_add_mod_eq p₂.2]
      rw [Bool.and_assoc, hcompat]
      refine ⟨fun h ↦ ?_, fun ⟨ka, pa, kb, pb, ha, hb, hcomp⟩ ↦ ?_⟩
      · simp only [Bool.and_eq_true] at h
        exact ⟨k₁, p₁, k₂, p₂, h.1, (inClauseGroup_yPair_iff Φ k₂ k₂ p₂ p₂ h₂ b).mpr ⟨rfl, rfl⟩,
          h.2⟩
      · obtain ⟨rfl, rfl, _⟩ := (inClauseGroup_xBin_iff Φ ka k₁ pa p₁ h₁ a).mp ha
        obtain ⟨rfl, rfl⟩ := (inClauseGroup_yPair_iff Φ kb k₂ pb p₂ h₂ b).mp hb
        simp [ha, hcomp]
  | yPair k₁ p₁ h₁ a =>
    cases v with
    | copyInt _ _ _ _ _ _ => simp [slotCrossAdj, slotInGroup_vertexToSlot hc]
    | xBin k₂ p₂ h₂ b =>
      simp only [slotCrossAdj, slotInGroup_vertexToSlot hc, hkp_x, hkp_y, Bool.true_and,
        mul_add_div_eq (by omega : 0 < 3) p₁.2, mul_add_mod_eq p₁.2,
        mul_add_div_eq (by omega : 0 < 3) p₂.2, mul_add_mod_eq p₂.2]
      rw [Bool.and_assoc, hcompat]
      refine ⟨fun h ↦ ?_, fun ⟨ka, pa, kb, pb, ha, hb, hcomp⟩ ↦ ?_⟩
      · simp only [Bool.and_eq_true] at h
        exact ⟨k₁, p₁, k₂, p₂, (inClauseGroup_yPair_iff Φ k₁ k₁ p₁ p₁ h₁ a).mpr ⟨rfl, rfl⟩,
          h.1, h.2⟩
      · obtain ⟨rfl, rfl⟩ := (inClauseGroup_yPair_iff Φ ka k₁ pa p₁ h₁ a).mp ha
        obtain ⟨rfl, rfl, _⟩ := (inClauseGroup_xBin_iff Φ kb k₂ pb p₂ h₂ b).mp hb
        simp [hb, hcomp]
    | yPair k₂ p₂ h₂ b =>
      simp only [slotCrossAdj, slotInGroup_vertexToSlot hc, hkp_y, Bool.true_and,
        mul_add_div_eq (by omega : 0 < 3) p₁.2, mul_add_mod_eq p₁.2,
        mul_add_div_eq (by omega : 0 < 3) p₂.2, mul_add_mod_eq p₂.2]
      rw [hcompat]
      refine ⟨fun hcomp ↦ ⟨k₁, p₁, k₂, p₂,
          (inClauseGroup_yPair_iff Φ k₁ k₁ p₁ p₁ h₁ a).mpr ⟨rfl, rfl⟩,
          (inClauseGroup_yPair_iff Φ k₂ k₂ p₂ p₂ h₂ b).mpr ⟨rfl, rfl⟩, hcomp⟩,
        fun ⟨ka, pa, kb, pb, ha, hb, hcomp⟩ ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := (inClauseGroup_yPair_iff Φ ka k₁ pa p₁ h₁ a).mp ha
      obtain ⟨rfl, rfl⟩ := (inClauseGroup_yPair_iff Φ kb k₂ pb p₂ h₂ b).mp hb
      exact hcomp

private lemma kp_eq_iff {c : ℕ} {k₁ k₂ : Fin c} {p₁ p₂ : Fin 3} :
    k₁.1 * 3 + p₁.1 = k₂.1 * 3 + p₂.1 ↔ k₁ = k₂ ∧ p₁ = p₂ :=
  ⟨fun h ↦ ⟨Fin.ext (by omega), Fin.ext (by omega)⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

private lemma slotGadgetAdj_vertexToSlot {Φ : Sigma2ThreeSATInstance} (hc : 6 < Φ.clauses.length)
    (u v : ReductionVertex Φ) :
    slotGadgetAdj Φ (vertexToSlot Φ u) (vertexToSlot Φ v) = gadgetAdj Φ u v := by
  have ht : 3 ≤ reductionTarget Φ := by rw [reductionTarget_def]; omega
  have h3c : 0 < 3 * Φ.clauses.length := by omega
  have hxy : ∀ s, s < xSlotLimit Φ → s < ySlotLimit Φ := fun _ hs ↦
    lt_of_lt_of_le hs (xSlotLimit_le_ySlotLimit Φ)
  have hc_ge1 : ∀ k₁ p₁ k₂ p₂ h a,
      ¬ vertexToSlot Φ (.copyInt k₁ p₁ k₂ p₂ h a) < xSlotLimit Φ :=
    fun k₁ p₁ k₂ p₂ h a ↦ (copyInt_slot_bounds k₁ p₁ k₂ p₂ h a).1
  have hc_ge2 : ∀ k₁ p₁ k₂ p₂ h a,
      ¬ vertexToSlot Φ (.copyInt k₁ p₁ k₂ p₂ h a) < ySlotLimit Φ :=
    fun k₁ p₁ k₂ p₂ h a ↦ (copyInt_slot_bounds k₁ p₁ k₂ p₂ h a).2
  rw [gadgetAdj_def]
  cases u with
  | xBin k₁ p₁ h₁ a =>
    have hx1 := xBin_slot_lt hc k₁ p₁ h₁ a
    cases v with
    | xBin k₂ p₂ h₂ b =>
      have hx2 := xBin_slot_lt hc k₂ p₂ h₂ b
      have ht2 : 2 ≤ reductionTarget Φ := by omega
      simp only [slotGadgetAdj, hx1, hx2, hxy _ hx1, hxy _ hx2, xBin_slot_div hc, xBin_slot_mod hc,
        decide_true, Bool.not_true, Bool.true_and, Bool.false_and, Bool.or_false,
        binCodeAdj_eq ht2]
      rw [decide_eq_decide.mpr kp_eq_iff]
    | yPair k₂ p₂ h₂ b =>
      have hbd := yPair_slot_bounds k₂ p₂ h₂ b
      simp [slotGadgetAdj, hx1, hxy _ hx1, hbd.1, hbd.2]
    | copyInt k₁' p₁' k₂' p₂' h' b =>
      have hdiv_pair := mul_add_div_eq (a := k₁'.1 * 3 + p₁'.1) h3c
        (by omega : k₂'.1 * 3 + p₂'.1 < 3 * Φ.clauses.length)
      have hmod_pair := mul_add_mod_eq (a := k₁'.1 * 3 + p₁'.1)
        (by omega : k₂'.1 * 3 + p₂'.1 < 3 * Φ.clauses.length)
      simp only [slotGadgetAdj, hx1, hxy _ hx1, hc_ge1, hc_ge2, xBin_slot_div hc, xBin_slot_mod hc,
        copyInt_slot_div hc, copyInt_slot_mod hc, hdiv_pair, hmod_pair, decide_true, decide_false,
        Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false,
        copyLeftCodeAdj_eq ht, copyRightCodeAdj_eq ht]
      rw [decide_eq_decide.mpr kp_eq_iff, decide_eq_decide.mpr kp_eq_iff]
  | yPair k₁ p₁ h₁ a =>
    have hbd1 := yPair_slot_bounds k₁ p₁ h₁ a
    cases v with
    | xBin k₂ p₂ h₂ b =>
      have hx2 := xBin_slot_lt hc k₂ p₂ h₂ b
      simp [slotGadgetAdj, hx2, hxy _ hx2, hbd1.1, hbd1.2]
    | yPair k₂ p₂ h₂ b =>
      have ha : cond a 1 0 < 2 := by cases a <;> decide
      have hb : cond b 1 0 < 2 := by cases b <;> decide
      have hbd2 := yPair_slot_bounds k₂ p₂ h₂ b
      simp only [slotGadgetAdj, hbd1.1, hbd1.2, hbd2.1, hbd2.2, yPair_slot_sub,
        mul_add_div_eq (by omega : 0 < 2) ha, mul_add_div_eq (by omega : 0 < 2) hb,
        mul_add_mod_eq ha, mul_add_mod_eq hb, decide_true, decide_false,
        Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false]
      rw [decide_eq_decide.mpr kp_eq_iff]; cases a <;> cases b <;> rfl
    | copyInt k₁' p₁' k₂' p₂' h' b =>
      simp [slotGadgetAdj, hbd1.1, hbd1.2, hc_ge1, hc_ge2]
  | copyInt k₁ p₁ k₂ p₂ h a =>
    cases v with
    | xBin k' p' h' b =>
      have hx2 := xBin_slot_lt hc k' p' h' b
      have hdiv_pair := mul_add_div_eq (a := k₁.1 * 3 + p₁.1) h3c
        (by omega : k₂.1 * 3 + p₂.1 < 3 * Φ.clauses.length)
      have hmod_pair := mul_add_mod_eq (a := k₁.1 * 3 + p₁.1)
        (by omega : k₂.1 * 3 + p₂.1 < 3 * Φ.clauses.length)
      simp only [slotGadgetAdj, hx2, hxy _ hx2, hc_ge1, hc_ge2, xBin_slot_div hc, xBin_slot_mod hc,
        copyInt_slot_div hc, copyInt_slot_mod hc, hdiv_pair, hmod_pair, decide_true, decide_false,
        Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false,
        copyLeftCodeAdj_eq ht, copyRightCodeAdj_eq ht]
      rw [decide_eq_decide.mpr kp_eq_iff, decide_eq_decide.mpr kp_eq_iff]
    | yPair k' p' h' b =>
      have hbd := yPair_slot_bounds k' p' h' b
      simp [slotGadgetAdj, hbd.1, hbd.2, hc_ge1, hc_ge2]
    | copyInt k₁' p₁' k₂' p₂' h' b =>
      simp only [slotGadgetAdj, hc_ge1, hc_ge2, copyInt_slot_div hc, copyInt_slot_mod hc,
        decide_false, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_or,
        copyIntCodeAdj_eq ht]
      have hpeq :
          ((k₁.1 * 3 + p₁.1) * (3 * Φ.clauses.length) + (k₂.1 * 3 + p₂.1) =
            (k₁'.1 * 3 + p₁'.1) * (3 * Φ.clauses.length) + (k₂'.1 * 3 + p₂'.1)) ↔
          (k₁ = k₁' ∧ p₁ = p₁' ∧ k₂ = k₂' ∧ p₂ = p₂') := by
        refine ⟨fun heq ↦ ?_, fun ⟨rfl, rfl, rfl, rfl⟩ ↦ rfl⟩
        have h1 := congrArg (· / (3 * Φ.clauses.length)) heq
        have h2 := congrArg (· % (3 * Φ.clauses.length)) heq
        rw [mul_add_div_eq h3c (by omega), mul_add_div_eq h3c (by omega)] at h1
        rw [mul_add_mod_eq (by omega), mul_add_mod_eq (by omega)] at h2
        obtain ⟨rfl, rfl⟩ := kp_eq_iff.mp h1; obtain ⟨rfl, rfl⟩ := kp_eq_iff.mp h2
        exact ⟨rfl, rfl, rfl, rfl⟩
      rw [decide_eq_decide.mpr hpeq]

private lemma slotAdj_vertexToSlot {Φ : Sigma2ThreeSATInstance} (hc : 6 < Φ.clauses.length)
    (u v : ReductionVertex Φ) :
    slotAdj Φ (vertexToSlot Φ u) (vertexToSlot Φ v) = reductionAdj Φ u v := by
  rw [slotAdj, slotGadgetAdj_vertexToSlot hc, slotCrossAdj_vertexToSlot hc, reductionAdj_def]

/-- Concrete finite digraph `finReductionDigraph Φ : Digraph (Fin (N Φ))` indexed by active slots
in strictly increasing order. -/
def finReductionDigraph (Φ : Sigma2ThreeSATInstance) : Digraph (Fin (N Φ)) where
  Adj i j := slotAdj Φ ((activeSlots Φ)[i.1]'i.2) ((activeSlots Φ)[j.1]'j.2) = true

/-- Definitional adjacency characterization of `finReductionDigraph Φ`. -/
lemma finReductionDigraph_adj_def (Φ : Sigma2ThreeSATInstance) (i j : Fin (N Φ)) :
    (finReductionDigraph Φ).Adj i j =
      (slotAdj Φ ((activeSlots Φ)[i.1]'i.2) ((activeSlots Φ)[j.1]'j.2) = true) := rfl

/-- Decidability of adjacency in `finReductionDigraph Φ`. -/
instance instDecidableRelFinReductionDigraphAdj (Φ : Sigma2ThreeSATInstance) :
    DecidableRel (finReductionDigraph Φ).Adj :=
  fun i j ↦ inferInstanceAs
    (Decidable (slotAdj Φ ((activeSlots Φ)[i.1]'i.2) ((activeSlots Φ)[j.1]'j.2) = true))

/-- Explicit digraph isomorphism between `finReductionDigraph Φ` and `reductionDigraph Φ` when
`6 < Φ.clauses.length` (zero dummy vertices). -/
theorem finReductionDigraph_iso {Φ : Sigma2ThreeSATInstance} (hc : 6 < Φ.clauses.length) :
    Nonempty ((finReductionDigraph Φ).Iso (reductionDigraph Φ)) := by
  refine ⟨⟨finReductionEquiv hc, ?_⟩⟩
  intro i j
  have hslot : ∀ idx : Fin (N Φ),
      (activeSlots Φ)[idx.1]'idx.2 = vertexToSlot Φ (finReductionEquiv hc idx) := fun idx ↦ by
    have hinv := (activeSlotEquiv hc).symm_apply_apply (finEquivActiveSlot Φ idx)
    exact (congrArg (fun x : {s : Fin (slotBound Φ) // isActiveSlot Φ s.1 = true} ↦ x.1.1)
      hinv).symm
  rw [finReductionDigraph_adj_def, reductionDigraph_adj_def, hslot i, hslot j,
    slotAdj_vertexToSlot hc]

/-! ### 2. Many-One Reduction Instance and Membership Equivalence -/

/-- Canonical many-one reduction map from `Sigma2ThreeSATInstance` to `DirectedCliqueInstance`. -/
def reductionInstance (Φ : Sigma2ThreeSATInstance) : DirectedCliqueInstance :=
  if decide Φ.IsDistinctVar && decide (6 < Φ.clauses.length) then
    (⟨N Φ, finReductionDigraph Φ⟩, reductionTarget Φ)
  else (Digraph.cycTournamentFinThreeInst.1, 1)

/-- Definitional unfolding of `reductionInstance`. -/
lemma reductionInstance_def (Φ : Sigma2ThreeSATInstance) :
    reductionInstance Φ =
      (if decide Φ.IsDistinctVar && decide (6 < Φ.clauses.length) then
        (⟨N Φ, finReductionDigraph Φ⟩, reductionTarget Φ)
      else (Digraph.cycTournamentFinThreeInst.1, 1)) := rfl

/-- Exact language-membership equivalence for `reductionInstance`:
`Φ ∈ sigma2DistinctThreeSATLanguage ↔ reductionInstance Φ ∈ directedCliqueLanguage`. -/
theorem mem_sigma2DistinctThreeSATLanguage_iff_reductionInstance
    (Φ : Sigma2ThreeSATInstance) :
    Φ ∈ sigma2DistinctThreeSATLanguage ↔ reductionInstance Φ ∈ directedCliqueLanguage := by
  rw [mem_sigma2DistinctThreeSATLanguage_iff, reductionInstance_def]
  by_cases hok : Φ.IsDistinctVar ∧ 6 < Φ.clauses.length
  · rcases hok with ⟨hdist, hc⟩
    have hcond : (decide Φ.IsDistinctVar && decide (6 < Φ.clauses.length)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact ⟨hdist, hc⟩
    simp only [hcond, ↓reduceIte, mem_directedCliqueLanguage_iff]
    obtain ⟨φ⟩ := finReductionDigraph_iso hc
    have hloop : (finReductionDigraph Φ).IsLoopless :=
      φ.isLoopless_iff.mpr (reductionDigraph_isLoopless Φ)
    have hpos : 0 < reductionTarget Φ := by rw [reductionTarget_def]; omega
    simp only [hdist, hc, hloop, hpos, φ.directedCliqueNum_eq, true_and, and_true]
    exact holds_iff_reductionDigraph_directedCliqueNum_le hdist hc
  · have hcond : ¬ (decide Φ.IsDistinctVar && decide (6 < Φ.clauses.length)) = true := by
      simpa [Bool.and_eq_true] using hok
    rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim]
    have hnot : (Digraph.cycTournamentFinThreeInst.1, 1) ∉ directedCliqueLanguage :=
      exists_directedClique_language_witnesses.2.2.2.2.1
    exact ⟨fun ⟨_, h1, h2⟩ ↦ (hok ⟨h1, h2⟩).elim, fun h ↦ (hnot h).elim⟩

end Papers.arxiv_2602_11773
