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

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Cubic 4-LIN MaxCut gadgets

This module constructs explicit cubic (degree-3) MaxCut gadgets for 4-variable parity equations
`x₀ ⊕ x₁ ⊕ x₂ ⊕ x₃ = b` (`b : Bool`), used in `CubicMaxCut.lean` to prove Berman–Karpinski's
cubic MaxCut hardness theorem (`lem:BK`) from bounded-occurrence MAX-E4LIN-2:

- **`oddGadget`** (`b = true`): `68` internal degree-3 vertices (`4` hubs `U₀..U₃` of 10 vertices
  each and `2` star-centers `Z₀, Z₁` of 14 vertices each) with `100` internal edges and `4`
  external edges attaching to `x₀..x₃`. Its exact maximum cut is `97` when `x₀ ⊕ x₁ ⊕ x₂ ⊕ x₃ =
  true` and `96` when `false`.
- **`evenGadget`** (`b = false`): `72` internal degree-3 vertices obtained from `oddGadget` by
  replacing the external edge `(x₀, U₀.0)` with a 4-vertex diamond inverter `K₄ - e`, which
  contributes `5 + δ(!x₀, U₀.0)` and yields exact maximum cut `102` when `x₀ ⊕ x₁ ⊕ x₂ ⊕ x₃ =
  false` and `101` when `true`.

The upper bound proof decomposes each gadget into its 6 small blocks (`4` hubs + `2` star-centers)
and applies the Hamming triangle inequality to the 18 inter-block edges, reducing the 68-vertex
maximization to a 10-bit `decide` check (`2¹⁰ = 1024` cases).
-/

public section

namespace Papers.arxiv_2602_14915

/-! ### Explicit edge lists for the odd and even 4-LIN cubic gadgets -/

/-- The 12 internal edges of a 10-vertex hub (`K₄` subdivision) shifted by `base`.
Terminals are `base + 0 .. base + 5` (each degree 2 inside the hub);
internal vertices are `base + 6 .. base + 9` (each degree 3 inside the hub). -/
@[expose] def hubEdges (base : ℕ) : List (ℕ × ℕ) :=
  [(base + 0, base + 6), (base + 1, base + 6), (base + 2, base + 6),
   (base + 0, base + 7), (base + 3, base + 7), (base + 4, base + 7),
   (base + 1, base + 8), (base + 3, base + 8), (base + 5, base + 8),
   (base + 2, base + 9), (base + 4, base + 9), (base + 5, base + 9)]

/-- The 7 edges of a 4-vertex diamond `K₄ - e` (`p = base, q = base+1, r = base+2, s = base+3`)
attached to `t1` (at `p`) and `t2` (at `q`), normalized with smaller endpoint first. -/
@[expose] def diamondEdges (t1 t2 base : ℕ) : List (ℕ × ℕ) :=
  [(min t1 base, max t1 base),
   (min t2 (base + 1), max t2 (base + 1)),
   (base, base + 2), (base, base + 3),
   (base + 1, base + 2), (base + 1, base + 3), (base + 2, base + 3)]

/-- The 19 internal edges of a 14-vertex star-center shifted by `base`:
a 10-vertex hub on `base .. base + 9` with terminals `base + 4, base + 5` capped by a diamond
on `base + 10 .. base + 13`, leaving 4 degree-2 terminals `base .. base + 3`. -/
@[expose] def starCenterEdges (base : ℕ) : List (ℕ × ℕ) :=
  hubEdges base ++ diamondEdges (base + 4) (base + 5) (base + 10)

/-- The 14 inter-block edges of `oddGadget` (`6` `K₄` edges among `U₀..U₃` plus `8` star edges
to `Z₀, Z₁`). -/
@[expose] def oddInterEdges : List (ℕ × ℕ) :=
  [(1, 11), (2, 21), (3, 31), (12, 22), (13, 32), (23, 33),
   (4, 40), (14, 41), (24, 42), (34, 43),
   (5, 54), (15, 55), (25, 56), (35, 57)]

/-- The 100 internal edges of `oddGadget` on vertices `0 .. 67`. -/
@[expose] def oddInternalEdges : List (ℕ × ℕ) :=
  hubEdges 0 ++ hubEdges 10 ++ hubEdges 20 ++ hubEdges 30 ++
    starCenterEdges 40 ++ starCenterEdges 54 ++ oddInterEdges

/-- The 6 internal edges of the diamond inverter (`68..71`, attached to `U₀.0 = 0` at `69`)
added to `oddGadget` to obtain `evenGadget` (the 7th edge is the external edge `(x₀, 68)`). -/
@[expose] def invInternalEdges : List (ℕ × ℕ) :=
  [(0, 69), (68, 70), (68, 71), (69, 70), (69, 71), (70, 71)]

/-- Number of internal vertices of the 4-LIN gadget for target parity `b` (`68` odd, `72` even). -/
@[expose] def gadgetNumVerts (b : Bool) : ℕ :=
  if b then 68 else 72

/-- The 4 internal port vertices receiving the 4 external edges from variable contacts `x₀..x₃`. -/
@[expose] def gadgetPort (b : Bool) (j : Fin 4) : ℕ :=
  match j with
  | ⟨0, _⟩ => if b then 0 else 68
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 20
  | ⟨3, _⟩ => 30

/-- Explicit formula for `gadgetPort`. -/
theorem gadgetPort_eq (b : Bool) (j : Fin 4) :
    gadgetPort b j =
      match j with
      | ⟨0, _⟩ => if b then 0 else 68
      | ⟨1, _⟩ => 10
      | ⟨2, _⟩ => 20
      | ⟨3, _⟩ => 30 := rfl

/-- List of internal edges of the 4-LIN gadget for target parity `b`. -/
@[expose] def gadgetInternalEdges (b : Bool) : List (ℕ × ℕ) :=
  if b then oddInternalEdges else oddInternalEdges ++ invInternalEdges

/-- Maximum achievable cut size of the gadget when the parity constraint is satisfied
(`97` for odd parity `b = true`, `102` for even parity `b = false`). -/
@[expose] def gadgetBase (b : Bool) : ℕ :=
  if b then 97 else 102

/-- Total cut size contributed by a single gadget (internal edges plus its 4 external edges)
under external contact spins `x : Fin 4 → Bool` and internal spins `τ : ℕ → Bool`. -/
@[expose] def gadgetCut (b : Bool) (x : Fin 4 → Bool) (τ : ℕ → Bool) : ℕ :=
  (gadgetInternalEdges b).countP (fun e => τ e.1 != τ e.2) +
    (if x 0 != τ (gadgetPort b 0) then 1 else 0) +
    (if x 1 != τ (gadgetPort b 1) then 1 else 0) +
    (if x 2 != τ (gadgetPort b 2) then 1 else 0) +
    (if x 3 != τ (gadgetPort b 3) then 1 else 0)

/-- Explicit formula for `gadgetCut`. -/
theorem gadgetCut_eq (b : Bool) (x : Fin 4 → Bool) (τ : ℕ → Bool) :
    gadgetCut b x τ =
      (gadgetInternalEdges b).countP (fun e => τ e.1 != τ e.2) +
        (if x 0 != τ (gadgetPort b 0) then 1 else 0) +
        (if x 1 != τ (gadgetPort b 1) then 1 else 0) +
        (if x 2 != τ (gadgetPort b 2) then 1 else 0) +
        (if x 3 != τ (gadgetPort b 3) then 1 else 0) := rfl

/-! ### Structural invariants (validity, distinctness, degree 3) -/

theorem gadgetInternalEdges_ordered (b : Bool) :
    ∀ e ∈ gadgetInternalEdges b, e.1 < e.2 ∧ e.2 < gadgetNumVerts b := by
  cases b <;> decide

theorem gadgetInternalEdges_nodup (b : Bool) :
    (gadgetInternalEdges b).Nodup := by
  cases b <;> decide

theorem gadgetPort_lt (b : Bool) (j : Fin 4) :
    gadgetPort b j < gadgetNumVerts b := by
  cases b <;> fin_cases j <;> decide

theorem gadgetPort_injective (b : Bool) :
    Function.Injective (gadgetPort b) := by
  intro i j h
  cases b <;> fin_cases i <;> fin_cases j <;> simp_all [gadgetPort]

private theorem odd_deg_sum (w : Fin 68) :
    (hubEdges 0).countP (fun e => e.1 == w.val || e.2 == w.val) +
    (hubEdges 10).countP (fun e => e.1 == w.val || e.2 == w.val) +
    (hubEdges 20).countP (fun e => e.1 == w.val || e.2 == w.val) +
    (hubEdges 30).countP (fun e => e.1 == w.val || e.2 == w.val) +
    (starCenterEdges 40).countP (fun e => e.1 == w.val || e.2 == w.val) +
    (starCenterEdges 54).countP (fun e => e.1 == w.val || e.2 == w.val) +
    oddInterEdges.countP (fun e => e.1 == w.val || e.2 == w.val) +
      (if w.val = 0 then 1 else 0) + (if w.val = 10 then 1 else 0) +
      (if w.val = 20 then 1 else 0) + (if w.val = 30 then 1 else 0) = 3 := by
  revert w; decide

private theorem even_deg_sum (w : Fin 72) :
    (hubEdges 0).countP (fun e => e.1 == w.val || e.2 == w.val) +
    (hubEdges 10).countP (fun e => e.1 == w.val || e.2 == w.val) +
    (hubEdges 20).countP (fun e => e.1 == w.val || e.2 == w.val) +
    (hubEdges 30).countP (fun e => e.1 == w.val || e.2 == w.val) +
    (starCenterEdges 40).countP (fun e => e.1 == w.val || e.2 == w.val) +
    (starCenterEdges 54).countP (fun e => e.1 == w.val || e.2 == w.val) +
    oddInterEdges.countP (fun e => e.1 == w.val || e.2 == w.val) +
    invInternalEdges.countP (fun e => e.1 == w.val || e.2 == w.val) +
      (if w.val = 68 then 1 else 0) + (if w.val = 10 then 1 else 0) +
      (if w.val = 20 then 1 else 0) + (if w.val = 30 then 1 else 0) = 3 := by
  revert w; decide

/-- Every internal vertex `w < gadgetNumVerts b` has total degree exactly `3`
(counting internal edges plus external port incidence). -/
theorem gadget_degree_three (b : Bool) (w : Fin (gadgetNumVerts b)) :
    (gadgetInternalEdges b).countP (fun e => e.1 == w.val || e.2 == w.val) +
      (if w.val = gadgetPort b 0 then 1 else 0) +
      (if w.val = gadgetPort b 1 then 1 else 0) +
      (if w.val = gadgetPort b 2 then 1 else 0) +
      (if w.val = gadgetPort b 3 then 1 else 0) = 3 := by
  cases b
  · simp only [gadgetInternalEdges, oddInternalEdges, gadgetPort, ↓reduceIte, Bool.false_eq_true,
      List.countP_append]
    exact even_deg_sum ⟨w.val, w.isLt⟩
  · simp only [gadgetInternalEdges, oddInternalEdges, gadgetPort, ↓reduceIte,
      List.countP_append]
    exact odd_deg_sum ⟨w.val, w.isLt⟩

/-! ### Block cut bounds via small finite verification -/

/-- Indicator `1` if `a ≠ b`, else `0`. -/
private def bdiff (a b : Bool) : ℕ := if a != b then 1 else 0

private theorem bdiff_triangle (a b c d : Bool) :
    bdiff a b ≤ bdiff c d + bdiff a c + bdiff b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem bdiff_eq_ite (a b : Bool) : (if a != b then 1 else 0) = bdiff a b := rfl

/-- Majority bit of 6 booleans (`true` iff at least 3 are `true`). -/
private def maj6 (a0 a1 a2 a3 a4 a5 : Bool) : Bool :=
  decide ((if a0 then 1 else 0) + (if a1 then 1 else 0) + (if a2 then 1 else 0) +
          (if a3 then 1 else 0) + (if a4 then 1 else 0) + (if a5 then 1 else 0) ≥ 3)

/-- Majority bit of 4 booleans (`true` iff at least 2 are `true`). -/
private def maj4 (a0 a1 a2 a3 : Bool) : Bool :=
  decide ((if a0 then 1 else 0) + (if a1 then 1 else 0) +
          (if a2 then 1 else 0) + (if a3 then 1 else 0) ≥ 2)

/-- Hub cut upper bound: for any 6 terminal spins `a₀..a₅` and 4 internal spins `b₀..b₃`,
the 12 hub edges contribute at most `12 - ∑ᵢ δ(aᵢ, maj6 a)` cut edges. -/
private theorem hub_cut_le (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 : Bool) :
    bdiff a0 b0 + bdiff a1 b0 + bdiff a2 b0 +
    bdiff a0 b1 + bdiff a3 b1 + bdiff a4 b1 +
    bdiff a1 b2 + bdiff a3 b2 + bdiff a5 b2 +
    bdiff a2 b3 + bdiff a4 b3 + bdiff a5 b3 +
    (bdiff a0 (maj6 a0 a1 a2 a3 a4 a5) + bdiff a1 (maj6 a0 a1 a2 a3 a4 a5) +
     bdiff a2 (maj6 a0 a1 a2 a3 a4 a5) + bdiff a3 (maj6 a0 a1 a2 a3 a4 a5) +
     bdiff a4 (maj6 a0 a1 a2 a3 a4 a5) + bdiff a5 (maj6 a0 a1 a2 a3 a4 a5)) ≤ 12 := by
  revert a0 a1 a2 a3 a4 a5 b0 b1 b2 b3; decide

/-- Diamond cut upper bound: the 7 edges of `K₄ - e` attached to `t1, t2` contribute at most
`5 + δ(!t1, t2)`. -/
private theorem diamond_cut_le (t1 t2 p q r s : Bool) :
    bdiff t1 p + bdiff t2 q + bdiff p r + bdiff p s +
    bdiff q r + bdiff q s + bdiff r s ≤ 5 + bdiff (!t1) t2 := by
  revert t1 t2 p q r s; decide

/-- Star-center cut upper bound: for any 4 terminal spins `a₀..a₃`, 2 capped hub terminals `a₄, a₅`,
4 hub internals `b₀..b₃`, and 4 diamond internals `p, q, r, s`, the 19 star-center edges contribute
at most `18 - ∑ᵢ δ(aᵢ, maj4 a)`. -/
private theorem starCenter_cut_le (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 p q r s : Bool) :
    (bdiff a0 b0 + bdiff a1 b0 + bdiff a2 b0 +
     bdiff a0 b1 + bdiff a3 b1 + bdiff a4 b1 +
     bdiff a1 b2 + bdiff a3 b2 + bdiff a5 b2 +
     bdiff a2 b3 + bdiff a4 b3 + bdiff a5 b3) +
    (bdiff a4 p + bdiff a5 q + bdiff p r + bdiff p s +
     bdiff q r + bdiff q s + bdiff r s) +
    (bdiff a0 (maj4 a0 a1 a2 a3) + bdiff a1 (maj4 a0 a1 a2 a3) +
     bdiff a2 (maj4 a0 a1 a2 a3) + bdiff a3 (maj4 a0 a1 a2 a3)) ≤ 18 := by
  have h1 := hub_cut_le a0 a1 a2 a3 a4 a5 b0 b1 b2 b3
  have h2 := diamond_cut_le a4 a5 p q r s
  have hcomb : ∀ a0 a1 a2 a3 a4 a5 : Bool,
      5 + bdiff (!a4) a5 +
      (bdiff a0 (maj4 a0 a1 a2 a3) + bdiff a1 (maj4 a0 a1 a2 a3) +
       bdiff a2 (maj4 a0 a1 a2 a3) + bdiff a3 (maj4 a0 a1 a2 a3)) ≤
      6 + (bdiff a0 (maj6 a0 a1 a2 a3 a4 a5) + bdiff a1 (maj6 a0 a1 a2 a3 a4 a5) +
           bdiff a2 (maj6 a0 a1 a2 a3 a4 a5) + bdiff a3 (maj6 a0 a1 a2 a3 a4 a5) +
           bdiff a4 (maj6 a0 a1 a2 a3 a4 a5) + bdiff a5 (maj6 a0 a1 a2 a3 a4 a5)) := by
    decide
  have h3 := hcomb a0 a1 a2 a3 a4 a5
  omega

/-- Reduced 10-bit inter-block cut bound for `oddGadget`:
at most `13` when `x₀ ⊕ x₁ ⊕ x₂ ⊕ x₃ = true`, and at most `12` when `false`. -/
private theorem oddReduced_cut_le (x0 x1 x2 x3 y0 y1 y2 y3 w0 w1 : Bool) :
    bdiff x0 y0 + bdiff x1 y1 + bdiff x2 y2 + bdiff x3 y3 +
    bdiff y0 y1 + bdiff y0 y2 + bdiff y0 y3 + bdiff y1 y2 + bdiff y1 y3 + bdiff y2 y3 +
    bdiff y0 w0 + bdiff y1 w0 + bdiff y2 w0 + bdiff y3 w0 +
    bdiff y0 w1 + bdiff y1 w1 + bdiff y2 w1 + bdiff y3 w1 ≤
    13 - (if (x0 ^^ x1 ^^ x2 ^^ x3) == true then 0 else 1) := by
  revert x0 x1 x2 x3 y0 y1 y2 y3 w0 w1; decide

private theorem countP_cons_bdiff {α : Type*} (a : α) (l : List α) (f g : α → Bool) :
    (a :: l).countP (fun e => f e != g e) = l.countP (fun e => f e != g e) + bdiff (f a) (g a) := by
  simp only [List.countP_cons, bdiff]

private theorem countP_hubEdges (base : ℕ) (τ : ℕ → Bool) :
    (hubEdges base).countP (fun e => τ e.1 != τ e.2) =
    bdiff (τ (base + 0)) (τ (base + 6)) + bdiff (τ (base + 1)) (τ (base + 6)) +
    bdiff (τ (base + 2)) (τ (base + 6)) + bdiff (τ (base + 0)) (τ (base + 7)) +
    bdiff (τ (base + 3)) (τ (base + 7)) + bdiff (τ (base + 4)) (τ (base + 7)) +
    bdiff (τ (base + 1)) (τ (base + 8)) + bdiff (τ (base + 3)) (τ (base + 8)) +
    bdiff (τ (base + 5)) (τ (base + 8)) + bdiff (τ (base + 2)) (τ (base + 9)) +
    bdiff (τ (base + 4)) (τ (base + 9)) + bdiff (τ (base + 5)) (τ (base + 9)) := by
  simp only [hubEdges, countP_cons_bdiff, List.countP_nil]
  omega

private theorem countP_starCenterEdges (base : ℕ) (τ : ℕ → Bool) :
    (starCenterEdges base).countP (fun e => τ e.1 != τ e.2) =
    (hubEdges base).countP (fun e => τ e.1 != τ e.2) +
    (bdiff (τ (base + 4)) (τ (base + 10)) + bdiff (τ (base + 5)) (τ (base + 11)) +
     bdiff (τ (base + 10)) (τ (base + 12)) + bdiff (τ (base + 10)) (τ (base + 13)) +
     bdiff (τ (base + 11)) (τ (base + 12)) + bdiff (τ (base + 11)) (τ (base + 13)) +
     bdiff (τ (base + 12)) (τ (base + 13))) := by
  have hm1 : min (base + 4) (base + 10) = base + 4 := by omega
  have hm2 : max (base + 4) (base + 10) = base + 10 := by omega
  have hm3 : min (base + 5) (base + 10 + 1) = base + 5 := by omega
  have hm4 : max (base + 5) (base + 10 + 1) = base + 11 := by omega
  simp only [starCenterEdges, List.countP_append, diamondEdges, hm1, hm2, hm3, hm4,
    show base + 10 + 1 = base + 11 by omega, show base + 10 + 2 = base + 12 by omega,
    show base + 10 + 3 = base + 13 by omega, countP_cons_bdiff, List.countP_nil]
  omega

private theorem countP_oddInterEdges (τ : ℕ → Bool) :
    oddInterEdges.countP (fun e => τ e.1 != τ e.2) =
    bdiff (τ 1) (τ 11) + bdiff (τ 2) (τ 21) + bdiff (τ 3) (τ 31) +
    bdiff (τ 12) (τ 22) + bdiff (τ 13) (τ 32) + bdiff (τ 23) (τ 33) +
    bdiff (τ 4) (τ 40) + bdiff (τ 14) (τ 41) + bdiff (τ 24) (τ 42) + bdiff (τ 34) (τ 43) +
    bdiff (τ 5) (τ 54) + bdiff (τ 15) (τ 55) + bdiff (τ 25) (τ 56) + bdiff (τ 35) (τ 57) := by
  simp only [oddInterEdges, countP_cons_bdiff, List.countP_nil]
  omega

private theorem countP_invInternalEdges (τ : ℕ → Bool) :
    invInternalEdges.countP (fun e => τ e.1 != τ e.2) =
    bdiff (τ 0) (τ 69) + bdiff (τ 68) (τ 70) + bdiff (τ 68) (τ 71) +
    bdiff (τ 69) (τ 70) + bdiff (τ 69) (τ 71) + bdiff (τ 70) (τ 71) := by
  simp only [invInternalEdges, countP_cons_bdiff, List.countP_nil]
  omega

/-! ### Exact max-cut characterization for `oddGadget` and `evenGadget` -/

private theorem oddGadgetCut_le (x : Fin 4 → Bool) (τ : ℕ → Bool) :
    gadgetCut true x τ ≤ 97 - (if (x 0 ^^ x 1 ^^ x 2 ^^ x 3) == true then 0 else 1) := by
  unfold gadgetCut gadgetInternalEdges gadgetPort oddInternalEdges
  simp only [↓reduceIte, List.countP_append, countP_starCenterEdges, countP_hubEdges,
    countP_oddInterEdges, bdiff_eq_ite, Nat.add_zero, Nat.reduceAdd]
  set y0 := maj6 (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) (τ 5)
  set y1 := maj6 (τ 10) (τ 11) (τ 12) (τ 13) (τ 14) (τ 15)
  set y2 := maj6 (τ 20) (τ 21) (τ 22) (τ 23) (τ 24) (τ 25)
  set y3 := maj6 (τ 30) (τ 31) (τ 32) (τ 33) (τ 34) (τ 35)
  set w0 := maj4 (τ 40) (τ 41) (τ 42) (τ 43)
  set w1 := maj4 (τ 54) (τ 55) (τ 56) (τ 57)
  have hu0 := hub_cut_le (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) (τ 5) (τ 6) (τ 7) (τ 8) (τ 9)
  have hu1 := hub_cut_le (τ 10) (τ 11) (τ 12) (τ 13) (τ 14) (τ 15) (τ 16) (τ 17) (τ 18) (τ 19)
  have hu2 := hub_cut_le (τ 20) (τ 21) (τ 22) (τ 23) (τ 24) (τ 25) (τ 26) (τ 27) (τ 28) (τ 29)
  have hu3 := hub_cut_le (τ 30) (τ 31) (τ 32) (τ 33) (τ 34) (τ 35) (τ 36) (τ 37) (τ 38) (τ 39)
  have hz0 := starCenter_cut_le (τ 40) (τ 41) (τ 42) (τ 43) (τ 44) (τ 45)
    (τ 46) (τ 47) (τ 48) (τ 49) (τ 50) (τ 51) (τ 52) (τ 53)
  have hz1 := starCenter_cut_le (τ 54) (τ 55) (τ 56) (τ 57) (τ 58) (τ 59)
    (τ 60) (τ 61) (τ 62) (τ 63) (τ 64) (τ 65) (τ 66) (τ 67)
  have hred := oddReduced_cut_le (x 0) (x 1) (x 2) (x 3) y0 y1 y2 y3 w0 w1
  have ht0 := bdiff_triangle (x 0) (τ 0) (x 0) y0
  have ht1 := bdiff_triangle (x 1) (τ 10) (x 1) y1
  have ht2 := bdiff_triangle (x 2) (τ 20) (x 2) y2
  have ht3 := bdiff_triangle (x 3) (τ 30) (x 3) y3
  have hk01 := bdiff_triangle (τ 1) (τ 11) y0 y1
  have hk02 := bdiff_triangle (τ 2) (τ 21) y0 y2
  have hk03 := bdiff_triangle (τ 3) (τ 31) y0 y3
  have hk12 := bdiff_triangle (τ 12) (τ 22) y1 y2
  have hk13 := bdiff_triangle (τ 13) (τ 32) y1 y3
  have hk23 := bdiff_triangle (τ 23) (τ 33) y2 y3
  have hs00 := bdiff_triangle (τ 4) (τ 40) y0 w0
  have hs10 := bdiff_triangle (τ 14) (τ 41) y1 w0
  have hs20 := bdiff_triangle (τ 24) (τ 42) y2 w0
  have hs30 := bdiff_triangle (τ 34) (τ 43) y3 w0
  have hs01 := bdiff_triangle (τ 5) (τ 54) y0 w1
  have hs11 := bdiff_triangle (τ 15) (τ 55) y1 w1
  have hs21 := bdiff_triangle (τ 25) (τ 56) y2 w1
  have hs31 := bdiff_triangle (τ 35) (τ 57) y3 w1
  have hself : ∀ b : Bool, bdiff b b = 0 := fun b => by cases b <;> rfl
  rw [hself] at ht0 ht1 ht2 ht3
  have hle_sum :
      (bdiff (τ 0) (τ 6) + bdiff (τ 1) (τ 6) + bdiff (τ 2) (τ 6) + bdiff (τ 0) (τ 7) +
       bdiff (τ 3) (τ 7) + bdiff (τ 4) (τ 7) + bdiff (τ 1) (τ 8) + bdiff (τ 3) (τ 8) +
       bdiff (τ 5) (τ 8) + bdiff (τ 2) (τ 9) + bdiff (τ 4) (τ 9) + bdiff (τ 5) (τ 9)) +
      (bdiff (τ 10) (τ 16) + bdiff (τ 11) (τ 16) + bdiff (τ 12) (τ 16) + bdiff (τ 10) (τ 17) +
       bdiff (τ 13) (τ 17) + bdiff (τ 14) (τ 17) + bdiff (τ 11) (τ 18) + bdiff (τ 13) (τ 18) +
       bdiff (τ 15) (τ 18) + bdiff (τ 12) (τ 19) + bdiff (τ 14) (τ 19) + bdiff (τ 15) (τ 19)) +
      (bdiff (τ 20) (τ 26) + bdiff (τ 21) (τ 26) + bdiff (τ 22) (τ 26) + bdiff (τ 20) (τ 27) +
       bdiff (τ 23) (τ 27) + bdiff (τ 24) (τ 27) + bdiff (τ 21) (τ 28) + bdiff (τ 23) (τ 28) +
       bdiff (τ 25) (τ 28) + bdiff (τ 22) (τ 29) + bdiff (τ 24) (τ 29) + bdiff (τ 25) (τ 29)) +
      (bdiff (τ 30) (τ 36) + bdiff (τ 31) (τ 36) + bdiff (τ 32) (τ 36) + bdiff (τ 30) (τ 37) +
       bdiff (τ 33) (τ 37) + bdiff (τ 34) (τ 37) + bdiff (τ 31) (τ 38) + bdiff (τ 33) (τ 38) +
       bdiff (τ 35) (τ 38) + bdiff (τ 32) (τ 39) + bdiff (τ 34) (τ 39) + bdiff (τ 35) (τ 39)) +
      ((bdiff (τ 40) (τ 46) + bdiff (τ 41) (τ 46) + bdiff (τ 42) (τ 46) + bdiff (τ 40) (τ 47) +
        bdiff (τ 43) (τ 47) + bdiff (τ 44) (τ 47) + bdiff (τ 41) (τ 48) + bdiff (τ 43) (τ 48) +
        bdiff (τ 45) (τ 48) + bdiff (τ 42) (τ 49) + bdiff (τ 44) (τ 49) + bdiff (τ 45) (τ 49)) +
       (bdiff (τ 44) (τ 50) + bdiff (τ 45) (τ 51) + bdiff (τ 50) (τ 52) + bdiff (τ 50) (τ 53) +
        bdiff (τ 51) (τ 52) + bdiff (τ 51) (τ 53) + bdiff (τ 52) (τ 53))) +
      ((bdiff (τ 54) (τ 60) + bdiff (τ 55) (τ 60) + bdiff (τ 56) (τ 60) + bdiff (τ 54) (τ 61) +
        bdiff (τ 57) (τ 61) + bdiff (τ 58) (τ 61) + bdiff (τ 55) (τ 62) + bdiff (τ 57) (τ 62) +
        bdiff (τ 59) (τ 62) + bdiff (τ 56) (τ 63) + bdiff (τ 58) (τ 63) + bdiff (τ 59) (τ 63)) +
       (bdiff (τ 58) (τ 64) + bdiff (τ 59) (τ 65) + bdiff (τ 64) (τ 66) + bdiff (τ 64) (τ 67) +
        bdiff (τ 65) (τ 66) + bdiff (τ 65) (τ 67) + bdiff (τ 66) (τ 67))) +
      (bdiff (τ 1) (τ 11) + bdiff (τ 2) (τ 21) + bdiff (τ 3) (τ 31) +
       bdiff (τ 12) (τ 22) + bdiff (τ 13) (τ 32) + bdiff (τ 23) (τ 33) +
       bdiff (τ 4) (τ 40) + bdiff (τ 14) (τ 41) + bdiff (τ 24) (τ 42) + bdiff (τ 34) (τ 43) +
       bdiff (τ 5) (τ 54) + bdiff (τ 15) (τ 55) + bdiff (τ 25) (τ 56) + bdiff (τ 35) (τ 57)) +
      bdiff (x 0) (τ 0) + bdiff (x 1) (τ 10) + bdiff (x 2) (τ 20) + bdiff (x 3) (τ 30) ≤
      97 - (if (x 0 ^^ x 1 ^^ x 2 ^^ x 3) == true then 0 else 1) := by
    have h13 : 13 - (if (x 0 ^^ x 1 ^^ x 2 ^^ x 3) == true then 0 else 1) + 84 =
        97 - (if (x 0 ^^ x 1 ^^ x 2 ^^ x 3) == true then 0 else 1) := by
      split_ifs <;> rfl
    linarith
  exact hle_sum

/-- **Universal gadget upper bound**: for any target parity `b`, external spins `x`, and internal
coloring `τ`, the gadget cut size is at most `gadgetBase b` when `x` satisfies parity `b`, and
at most `gadgetBase b - 1` when `x` violates parity `b`. -/
theorem gadgetCut_le (b : Bool) (x : Fin 4 → Bool) (τ : ℕ → Bool) :
    gadgetCut b x τ ≤
      gadgetBase b - (if (x 0 ^^ x 1 ^^ x 2 ^^ x 3) == b then 0 else 1) := by
  cases b
  · let x' : Fin 4 → Bool := fun i => if i = 0 then !x 0 else x i
    have hodd := oddGadgetCut_le x' τ
    have hdia := diamond_cut_le (x 0) (τ 0) (τ 68) (τ 69) (τ 70) (τ 71)
    have hpar : ((x' 0 ^^ x' 1 ^^ x' 2 ^^ x' 3) == true) =
        ((x 0 ^^ x 1 ^^ x 2 ^^ x 3) == false) := by
      dsimp only [x']
      cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl
    have hrel : gadgetCut false x τ + bdiff (!(x 0)) (τ 0) =
        gadgetCut true x' τ +
          (bdiff (x 0) (τ 68) + bdiff (τ 0) (τ 69) + bdiff (τ 68) (τ 70) +
           bdiff (τ 68) (τ 71) + bdiff (τ 69) (τ 70) + bdiff (τ 69) (τ 71) +
           bdiff (τ 70) (τ 71)) := by
      have hlhs : gadgetCut false x τ =
          (oddInternalEdges.countP (fun e => τ e.1 != τ e.2) +
            invInternalEdges.countP (fun e => τ e.1 != τ e.2)) +
          bdiff (x 0) (τ 68) + bdiff (x 1) (τ 10) + bdiff (x 2) (τ 20) + bdiff (x 3) (τ 30) := by
        unfold gadgetCut gadgetInternalEdges gadgetPort bdiff
        simp only [Bool.false_eq_true, ↓reduceIte, List.countP_append]
      have hrhs : gadgetCut true x' τ =
          oddInternalEdges.countP (fun e => τ e.1 != τ e.2) +
          bdiff (!x 0) (τ 0) + bdiff (x 1) (τ 10) + bdiff (x 2) (τ 20) + bdiff (x 3) (τ 30) := by
        unfold gadgetCut gadgetInternalEdges gadgetPort bdiff
        simp only [↓reduceIte, x']
        rfl
      rw [hlhs, hrhs, countP_invInternalEdges]
      omega
    dsimp only [bdiff] at hdia hrel
    rw [hpar] at hodd
    simp only [gadgetBase, Bool.false_eq_true, ↓reduceIte]
    have h97 : (97 - (if (x 0 ^^ x 1 ^^ x 2 ^^ x 3) == false then 0 else 1)) + 5 =
        102 - (if (x 0 ^^ x 1 ^^ x 2 ^^ x 3) == false then 0 else 1) := by
      split_ifs <;> rfl
    linarith
  · exact oddGadgetCut_le x τ

/-- Explicit optimal internal coloring of `oddGadget` for external spins `x`. -/
@[expose] def oddOptColor (x : Fin 4 → Bool) (v : ℕ) : Bool :=
  let w : Bool := decide ((if x 0 then 1 else 0) + (if x 1 then 1 else 0) +
    (if x 2 then 1 else 0) + (if x 3 then 1 else 0) ≥ 3)
  if v < 10 then if v < 6 then !x 0 else x 0
  else if v < 20 then if v < 16 then !x 1 else x 1
  else if v < 30 then if v < 26 then !x 2 else x 2
  else if v < 40 then if v < 36 then !x 3 else x 3
  else if v < 54 then
    if v < 46 then w else if v < 52 then !w else w
  else
    if v < 60 then w else if v < 66 then !w else w

/-- Explicit optimal internal coloring of `gadget b` for external spins `x`. -/
@[expose] def gadgetOptColor (b : Bool) (x : Fin 4 → Bool) (v : ℕ) : Bool :=
  if b then oddOptColor x v
  else if v < 68 then oddOptColor (fun i => if i = 0 then !x 0 else x i) v
  else if v < 70 then !x 0
  else x 0

private def mkFin4 (x0 x1 x2 x3 : Bool) : Fin 4 → Bool
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3

private theorem oddOptColor_cut (x0 x1 x2 x3 : Bool) :
    gadgetCut true (mkFin4 x0 x1 x2 x3) (oddOptColor (mkFin4 x0 x1 x2 x3)) =
      97 - (if (x0 ^^ x1 ^^ x2 ^^ x3) == true then 0 else 1) := by
  unfold gadgetCut gadgetInternalEdges gadgetPort oddInternalEdges
  simp only [↓reduceIte, List.countP_append, countP_starCenterEdges, countP_hubEdges,
    countP_oddInterEdges, bdiff_eq_ite, Nat.add_zero, Nat.reduceAdd]
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide

private theorem evenOptColor_cut (x0 x1 x2 x3 : Bool) :
    gadgetCut false (mkFin4 x0 x1 x2 x3) (gadgetOptColor false (mkFin4 x0 x1 x2 x3)) =
      102 - (if (x0 ^^ x1 ^^ x2 ^^ x3) == false then 0 else 1) := by
  unfold gadgetCut gadgetInternalEdges gadgetPort oddInternalEdges
  simp only [Bool.false_eq_true, ↓reduceIte, List.countP_append, countP_starCenterEdges,
    countP_hubEdges, countP_oddInterEdges, countP_invInternalEdges, bdiff_eq_ite,
    Nat.add_zero, Nat.reduceAdd]
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide

/-- **Exact achievability**: for every target parity `b` and external spins `x`,
`gadgetOptColor b x` achieves `gadgetBase b - (if parity satisfied then 0 else 1)`. -/
theorem gadgetCut_optColor (b : Bool) (x : Fin 4 → Bool) :
    gadgetCut b x (gadgetOptColor b x) =
      gadgetBase b - (if (x 0 ^^ x 1 ^^ x 2 ^^ x 3) == b then 0 else 1) := by
  have hx : x = mkFin4 (x 0) (x 1) (x 2) (x 3) := by
    funext i; fin_cases i <;> rfl
  conv_lhs => rw [hx]
  cases b
  · exact evenOptColor_cut (x 0) (x 1) (x 2) (x 3)
  · exact oddOptColor_cut (x 0) (x 1) (x 2) (x 3)

end Papers.arxiv_2602_14915
