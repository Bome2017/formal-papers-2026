/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Shastri, "Lower Bounds for
   Noncommutative Circuits with Low Syntactic Degree", lipics-itcs-2026-115, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2026.115. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Circuit
public import CslibFrontier.Foundations.LinearAlgebra.FreeAlgebra
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Program

/-!
# Syntactic Degree of Noncommutative Arithmetic Circuits

Syntactic degree (`wireSynDeg`, `circuitSyntacticDegrees`, `circuitSyntacticDegree`) for
arithmetic circuits over `Cslib.Circuits.arithSignature K`, following Pratik Shastri,
*Lower Bounds for Noncommutative Circuits with Low Syntactic Degree* (`lipics-itcs-2026-115`,
Sections 2–4).

## Main definitions

* `Papers.«lipics-itcs-2026-115».synDegInterpretation`: algebra of syntactic degrees (`0` on
  constants, `max` on addition, `+` on multiplication).
* `Papers.«lipics-itcs-2026-115».wireSynDeg`: syntactic degree of a wire in a straight-line
  program (input wires have degree `1`).
* `Papers.«lipics-itcs-2026-115».circuitSyntacticDegrees`: the finset `D_Ψ` of distinct syntactic
  degrees appearing at wires of a circuit.
* `Papers.«lipics-itcs-2026-115».circuitSyntacticDegree`: the maximum syntactic degree over all
  wires of a circuit.
* `Papers.«lipics-itcs-2026-115».HasDegreeLE`: predicate asserting every nonzero monomial of a
  `FreeAlgebra` element has length at most `d`.

## Main results

* `Papers.«lipics-itcs-2026-115».hasDegreeLE_trace`: the polynomial computed at any wire has degree
  at most its syntactic degree.
* `Papers.«lipics-itcs-2026-115».wireSynDeg_le_two_pow_card`: path-halving lower bound on the
  number of distinct positive syntactic degrees up to a wire.
-/

public section

namespace Papers.lipics_itcs_2026_115

open Cslib.Circuits FreeAlgebra

section DegreeBound

variable {R : Type*} [CommSemiring R] {X : Type*}

/-- A noncommutative polynomial `a` has degree at most `d` if every word with nonzero
coefficient has length at most `d`. -/
@[expose] def HasDegreeLE (a : FreeAlgebra R X) (d : ℕ) : Prop :=
  ∀ w : FreeMonoid X, coeff w a ≠ 0 → w.toList.length ≤ d

theorem HasDegreeLE.le_of_coeff_ne_zero {a : FreeAlgebra R X} {d : ℕ} (h : HasDegreeLE a d)
    {w : FreeMonoid X} (hw : coeff w a ≠ 0) : w.toList.length ≤ d :=
  h w hw

theorem HasDegreeLE.eq_algebraMap_of_zero {a : FreeAlgebra R X} (h : HasDegreeLE a 0) :
    a = algebraMap R (FreeAlgebra R X) (coeff 1 a) := by
  apply ext_coeff
  intro w
  rw [coeff_algebraMap]
  by_cases hw : w = 1
  · subst hw
    simp
  · have hlen : w.toList.length ≠ 0 := fun h0 => hw (FreeMonoid.ext (List.length_eq_zero_iff.mp h0))
    have hzero : coeff w a = 0 := by
      by_contra hne
      exact hlen (Nat.eq_zero_of_le_zero (h w hne))
    rw [hzero, Finsupp.single_eq_of_ne' (Ne.symm hw)]

theorem HasDegreeLE.mono {a : FreeAlgebra R X} {d₁ d₂ : ℕ} (h : HasDegreeLE a d₁)
    (hle : d₁ ≤ d₂) : HasDegreeLE a d₂ :=
  fun w hw => (h w hw).trans hle

theorem hasDegreeLE_zero {d : ℕ} : HasDegreeLE (0 : FreeAlgebra R X) d := by
  intro w hw
  simp at hw

theorem hasDegreeLE_algebraMap (r : R) {d : ℕ} :
    HasDegreeLE (algebraMap R (FreeAlgebra R X) r) d := by
  intro w hw
  rw [coeff_algebraMap] at hw
  by_cases h : w = 1
  · subst h; simp
  · exact absurd (Finsupp.single_eq_of_ne' (Ne.symm h)) hw

theorem hasDegreeLE_ι (x : X) : HasDegreeLE (ι R x) 1 :=
  fun w hw => (isHomogeneous_ι x w hw).le

theorem HasDegreeLE.add {a b : FreeAlgebra R X} {d₁ d₂ : ℕ}
    (ha : HasDegreeLE a d₁) (hb : HasDegreeLE b d₂) :
    HasDegreeLE (a + b) (max d₁ d₂) := by
  intro w hw
  rw [map_add] at hw
  by_cases h1 : coeff w a = 0
  · rw [h1, zero_add] at hw
    exact (hb w hw).trans (le_max_right _ _)
  · exact (ha w h1).trans (le_max_left _ _)

theorem HasDegreeLE.mul {a b : FreeAlgebra R X} {d₁ d₂ : ℕ}
    (ha : HasDegreeLE a d₁) (hb : HasDegreeLE b d₂) :
    HasDegreeLE (a * b) (d₁ + d₂) := by
  intro w hw
  rw [coeff_mul] at hw
  obtain ⟨i, hi, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have ha' : coeff (FreeMonoid.ofList (w.toList.take i)) a ≠ 0 := left_ne_zero_of_mul hterm
  have hb' : coeff (FreeMonoid.ofList (w.toList.drop i)) b ≠ 0 := right_ne_zero_of_mul hterm
  have h1 := ha _ ha'
  have h2 := hb _ hb'
  simp only [List.length_take, List.length_drop] at h1 h2
  rw [Finset.mem_range] at hi
  omega

theorem HasDegreeLE.of_isHomogeneous {a : FreeAlgebra R X} {d : ℕ}
    (h : a.IsHomogeneous d) : HasDegreeLE a d :=
  fun w hw => (h w hw).le

end DegreeBound

section SyntacticDegree

variable {K : Type*}

/-- The interpretation computing syntactic degree of arithmetic operations:
constants have degree `0`, additions take `max`, and multiplications add degrees. -/
@[expose] def synDegInterpretation (K : Type*) : Interpretation (arithSignature K) ℕ
  | .const _, _ => 0
  | .add, x => max (x 0) (x 1)
  | .mul, x => x 0 + x 1

@[simp] theorem synDegInterpretation_const (c : K) (x : Fin 0 → ℕ) :
    synDegInterpretation K (.const c) x = 0 := rfl

@[simp] theorem synDegInterpretation_add (x : Fin 2 → ℕ) :
    synDegInterpretation K .add x = max (x 0) (x 1) := rfl

@[simp] theorem synDegInterpretation_mul (x : Fin 2 → ℕ) :
    synDegInterpretation K .mul x = x 0 + x 1 := rfl

theorem synDegInterpretation_mono (op : ArithOp K) {a b : Fin (ArithOp.arity K op) → ℕ}
    (h : ∀ i, a i ≤ b i) :
    synDegInterpretation K op a ≤ synDegInterpretation K op b := by
  cases op with
  | const c => simp
  | add => exact max_le_max (h 0) (h 1)
  | mul => exact Nat.add_le_add (h 0) (h 1)

/-- The syntactic degree of a wire in an arithmetic program, with input wires having degree `1`. -/
@[expose] def wireSynDeg {n g : ℕ} (p : Program (arithSignature K) n g) (w : Wire n g) : ℕ :=
  p.trace (synDegInterpretation K) (fun _ => 1) w

@[simp] theorem wireSynDeg_input {n g : ℕ} (p : Program (arithSignature K) n g) (i : Fin n) :
    wireSynDeg p (.input i) = 1 := rfl

theorem wireSynDeg_gate {n g : ℕ} (p : Program (arithSignature K) n g) (k : Fin g) :
    wireSynDeg p (.gate k) =
      synDegInterpretation K (p.lines k).op (fun a => wireSynDeg p ((p.lines k).wires a)) :=
  p.trace_gate (synDegInterpretation K) (fun _ => 1) k

theorem wireSynDeg_append_castAdd {n k g₁ g₂ : ℕ} (p : Program (arithSignature K) n g₁)
    (feed : Fin k → Wire n g₁) (q : Program (arithSignature K) k g₂) (w : Wire n g₁) :
    wireSynDeg (p.append feed q) (w.castAdd g₂) = wireSynDeg p w :=
  p.trace_append_castAdd feed (synDegInterpretation K) (fun _ => 1) q w

theorem wireSynDeg_append_appendedWire_le {n k g₁ g₂ : ℕ}
    (p : Program (arithSignature K) n g₁) (feed : Fin k → Wire n g₁)
    (q : Program (arithSignature K) k g₂) (D : ℕ)
    (hD : ∀ i, wireSynDeg p (feed i) ≤ D) (w : Wire k g₂) :
    wireSynDeg (p.append feed q) (Program.appendedWire feed w) ≤
      q.trace (synDegInterpretation K) (fun _ => D) w := by
  unfold wireSynDeg
  rw [p.trace_append_appendedWire]
  exact q.trace_rel (· ≤ ·) hD (fun j _ _ h => synDegInterpretation_mono _ h) w

/-- The set `D_Ψ` of distinct syntactic degrees appearing at wires of a circuit. -/
noncomputable def circuitSyntacticDegrees {n m : ℕ} (c : Circuit (arithSignature K) n m) :
    Finset ℕ :=
  by classical exact Finset.univ.image (wireSynDeg c.program)

/-- The syntactic degree of a circuit: the maximum syntactic degree over all its wires. -/
noncomputable def circuitSyntacticDegree {n m : ℕ} (c : Circuit (arithSignature K) n m) : ℕ :=
  (circuitSyntacticDegrees c).sup id

theorem wireSynDeg_mem_syntacticDegrees {n m : ℕ} (c : Circuit (arithSignature K) n m)
    (w : Wire n c.size) : wireSynDeg c.program w ∈ circuitSyntacticDegrees c := by
  classical
  exact Finset.mem_image_of_mem _ (Finset.mem_univ w)

theorem wireSynDeg_le_circuitSyntacticDegree {n m : ℕ} (c : Circuit (arithSignature K) n m)
    (w : Wire n c.size) : wireSynDeg c.program w ≤ circuitSyntacticDegree c :=
  Finset.le_sup (f := id) (wireSynDeg_mem_syntacticDegrees c w)

theorem circuitSyntacticDegree_le {n m : ℕ} (c : Circuit (arithSignature K) n m) {d : ℕ}
    (h : ∀ w, wireSynDeg c.program w ≤ d) : circuitSyntacticDegree c ≤ d := by
  classical
  refine Finset.sup_le fun k hk => ?_
  rcases Finset.mem_image.mp hk with ⟨w, _, rfl⟩
  exact h w

theorem circuitSyntacticDegrees_subset_Iic {n m : ℕ} (c : Circuit (arithSignature K) n m) :
    circuitSyntacticDegrees c ⊆ Finset.Iic (circuitSyntacticDegree c) := by
  intro d hd
  rw [Finset.mem_Iic]
  exact Finset.le_sup (f := id) hd

theorem card_circuitSyntacticDegrees_le_succ {n m : ℕ} (c : Circuit (arithSignature K) n m) :
    (circuitSyntacticDegrees c).card ≤ circuitSyntacticDegree c + 1 := by
  calc (circuitSyntacticDegrees c).card
      ≤ (Finset.Iic (circuitSyntacticDegree c)).card :=
        Finset.card_le_card (circuitSyntacticDegrees_subset_Iic c)
    _ = circuitSyntacticDegree c + 1 := Nat.card_Iic _

private theorem hasDegreeLE_op [CommSemiring K] {n : ℕ} (op : ArithOp K)
    {vals : Fin (ArithOp.arity K op) → FreeAlgebra K (Fin n)}
    {degs : Fin (ArithOp.arity K op) → ℕ}
    (ih : ∀ a, HasDegreeLE (vals a) (degs a)) :
    HasDegreeLE (arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin n))) op vals)
      (synDegInterpretation K op degs) := by
  cases op with
  | const c => exact hasDegreeLE_algebraMap (X := Fin n) c
  | add => exact (ih 0).add (ih 1)
  | mul => exact (ih 0).mul (ih 1)

/-- Every wire in an arithmetic program computes a noncommutative polynomial of degree at most
its syntactic degree. -/
theorem hasDegreeLE_trace [CommSemiring K] {n g : ℕ} (p : Program (arithSignature K) n g)
    (w : Wire n g) :
    HasDegreeLE (p.trace (arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin n))))
      (ι K) w) (wireSynDeg p w) := by
  refine p.wire_induction (P := fun w =>
    HasDegreeLE (p.trace (arithInterpretationWith K (algebraMap K _)) (ι K) w)
      (wireSynDeg p w)) ?_ ?_ w
  · intro i
    exact hasDegreeLE_ι i
  · intro k ih
    rw [p.trace_gate, wireSynDeg_gate]
    exact hasDegreeLE_op (p.lines k).op ih

theorem hasDegreeLE_noncommPolynomial [CommSemiring K] {n m : ℕ}
    (c : Circuit (arithSignature K) n m) (j : Fin m) :
    HasDegreeLE (c.noncommPolynomial j) (wireSynDeg c.program (c.outputs j)) := by
  rw [Circuit.noncommPolynomial_eq_eval]
  exact hasDegreeLE_trace c.program (c.outputs j)

theorem hasDegreeLE_noncommPolynomial_circuit [CommSemiring K] {n m : ℕ}
    (c : Circuit (arithSignature K) n m) (j : Fin m) :
    HasDegreeLE (c.noncommPolynomial j) (circuitSyntacticDegree c) :=
  (hasDegreeLE_noncommPolynomial c j).mono
    (wireSynDeg_le_circuitSyntacticDegree c (c.outputs j))

private theorem wireSynDeg_gate_le_two_pow_helper {n g : ℕ}
    (p : Program (arithSignature K) n g) (D : Finset ℕ)
    (hmem : ∀ u : Wire n g, wireSynDeg p u ∈ D)
    (op : ArithOp K) (wires : Fin (ArithOp.arity K op) → Wire n g)
    (ih : ∀ a, 1 ≤ wireSynDeg p (wires a) →
      wireSynDeg p (wires a) ≤
        2 ^ ((D.filter fun d => 1 ≤ d ∧ d ≤ wireSynDeg p (wires a)).card - 1))
    (hd_mem : synDegInterpretation K op (fun a => wireSynDeg p (wires a)) ∈ D)
    (hk : 1 ≤ synDegInterpretation K op (fun a => wireSynDeg p (wires a))) :
    synDegInterpretation K op (fun a => wireSynDeg p (wires a)) ≤
      2 ^ ((D.filter fun d =>
        1 ≤ d ∧ d ≤ synDegInterpretation K op (fun a => wireSynDeg p (wires a))).card - 1) := by
  cases op with
  | const c =>
    simp at hk
  | add =>
    rw [synDegInterpretation_add] at hk ⊢
    rcases le_total (wireSynDeg p (wires 0)) (wireSynDeg p (wires 1)) with h01 | h10
    · rw [max_eq_right h01] at hk ⊢
      exact ih 1 hk
    · rw [max_eq_left h10] at hk ⊢
      exact ih 0 hk
  | mul =>
    rw [synDegInterpretation_mul] at hk hd_mem ⊢
    set d₀ := wireSynDeg p (wires 0)
    set d₁ := wireSynDeg p (wires 1)
    by_cases h0 : d₀ = 0
    · have hd1 : 1 ≤ d₁ := by omega
      have hsum : d₀ + d₁ = d₁ := by omega
      rw [hsum]
      exact ih 1 hd1
    · by_cases h1 : d₁ = 0
      · have hd0 : 1 ≤ d₀ := by omega
        have hsum : d₀ + d₁ = d₀ := by omega
        rw [hsum]
        exact ih 0 hd0
      · have hd0 : 1 ≤ d₀ := Nat.pos_of_ne_zero h0
        have hd1 : 1 ≤ d₁ := Nat.pos_of_ne_zero h1
        have hstep : ∀ i : Fin 2, 1 ≤ wireSynDeg p (wires i) →
            wireSynDeg p (wires i) < d₀ + d₁ →
            2 * wireSynDeg p (wires i) ≤
              2 ^ ((D.filter fun d => 1 ≤ d ∧ d ≤ d₀ + d₁).card - 1) := by
          intro i hi hlt
          let S₁ : Finset ℕ := D.filter fun d => 1 ≤ d ∧ d ≤ wireSynDeg p (wires i)
          let S₂ : Finset ℕ := D.filter fun d => 1 ≤ d ∧ d ≤ d₀ + d₁
          have hsub : S₁ ⊂ S₂ := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨d₀ + d₁, Finset.mem_filter.mpr ⟨hd_mem, hk, le_rfl⟩, ?_⟩
              simp [S₁]
              omega
            · intro x hx
              rw [Finset.mem_filter] at hx ⊢
              exact ⟨hx.1, hx.2.1, hx.2.2.trans hlt.le⟩
          have hcard1 : 1 ≤ S₁.card := Finset.card_pos.mpr
            ⟨wireSynDeg p (wires i),
              Finset.mem_filter.mpr ⟨hmem (wires i), hi, le_rfl⟩⟩
          have hcard_lt : S₁.card ≤ S₂.card - 1 := by
            have := Finset.card_lt_card hsub
            omega
          calc 2 * wireSynDeg p (wires i)
              ≤ 2 * 2 ^ (S₁.card - 1) := Nat.mul_le_mul_left 2 (ih i hi)
            _ = 2 ^ S₁.card := by
                rw [← pow_succ', Nat.sub_add_cancel hcard1]
            _ ≤ 2 ^ (S₂.card - 1) := Nat.pow_le_pow_right two_pos hcard_lt
        rcases le_total d₀ d₁ with h01 | h10
        · calc d₀ + d₁ ≤ 2 * d₁ := by omega
            _ ≤ 2 ^ ((D.filter fun d => 1 ≤ d ∧ d ≤ d₀ + d₁).card - 1) :=
                hstep 1 hd1 (by omega)
        · calc d₀ + d₁ ≤ 2 * d₀ := by omega
            _ ≤ 2 ^ ((D.filter fun d => 1 ≤ d ∧ d ≤ d₀ + d₁).card - 1) :=
                hstep 0 hd0 (by omega)

/-- A wire with syntactic degree `d ≥ 1` has at least `log₂ d + 1` distinct positive syntactic
degrees on a path to a leaf; hence `d ≤ 2 ^ (|D_Ψ ∩ [1, d]| - 1)`. -/
theorem wireSynDeg_le_two_pow_card {n g : ℕ} (p : Program (arithSignature K) n g)
    (w : Wire n g) (hw : 1 ≤ wireSynDeg p w) :
    let D : Finset ℕ := by classical exact Finset.univ.image (wireSynDeg p)
    wireSynDeg p w ≤ 2 ^ ((D.filter fun d => 1 ≤ d ∧ d ≤ wireSynDeg p w).card - 1) := by
  classical
  let D : Finset ℕ := Finset.univ.image (wireSynDeg p)
  have hmem : ∀ u : Wire n g, wireSynDeg p u ∈ D :=
    fun u => Finset.mem_image_of_mem _ (Finset.mem_univ u)
  refine p.wire_induction (P := fun w => 1 ≤ wireSynDeg p w →
    wireSynDeg p w ≤ 2 ^ ((D.filter fun d => 1 ≤ d ∧ d ≤ wireSynDeg p w).card - 1))
    ?_ ?_ w hw
  · intro i _
    rw [wireSynDeg_input]
    exact Nat.one_le_two_pow
  · intro k ih hk
    rw [wireSynDeg_gate] at hk ⊢
    exact wireSynDeg_gate_le_two_pow_helper p D hmem (p.lines k).op (p.lines k).wires ih
      (by simpa [wireSynDeg_gate] using hmem (.gate k)) hk

/-- For a circuit computing a polynomial with a monomial of degree at least `2 * n` (with `n ≥ 1`),
`2 * n ≤ 2 ^ (|D_Ψ| - 1)` and `2 ≤ |D_Ψ|`. -/
theorem two_mul_le_two_pow_card_syntacticDegrees {n m : ℕ}
    (c : Circuit (arithSignature K) m 1) (hn : 1 ≤ n)
    (hdeg : 2 * n ≤ wireSynDeg c.program (c.outputs 0)) :
    2 * n ≤ 2 ^ ((circuitSyntacticDegrees c).card - 1) ∧
      2 ≤ (circuitSyntacticDegrees c).card := by
  classical
  have h1 : 1 ≤ wireSynDeg c.program (c.outputs 0) := by omega
  have hpow := wireSynDeg_le_two_pow_card c.program (c.outputs 0) h1
  have hfilt : ((Finset.univ.image (wireSynDeg c.program)).filter
      fun d => 1 ≤ d ∧ d ≤ wireSynDeg c.program (c.outputs 0)).card ≤
      (circuitSyntacticDegrees c).card := by
    simpa [circuitSyntacticDegrees] using Finset.card_filter_le
      (Finset.univ.image (wireSynDeg c.program))
      (fun d => 1 ≤ d ∧ d ≤ wireSynDeg c.program (c.outputs 0))
  have hbound : 2 * n ≤ 2 ^ ((circuitSyntacticDegrees c).card - 1) :=
    hdeg.trans (hpow.trans (Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_right hfilt 1)))
  have hcard : 2 ≤ (circuitSyntacticDegrees c).card := by
    by_contra hlt
    have hle : (circuitSyntacticDegrees c).card - 1 = 0 := by omega
    rw [hle, pow_zero] at hbound
    omega
  exact ⟨hbound, hcard⟩

theorem logb_le_card_sub_one {n m : ℕ}
    (c : Circuit (arithSignature K) m 1) (hn : 1 ≤ n)
    (hdeg : 2 * n ≤ wireSynDeg c.program (c.outputs 0)) :
    Real.logb 2 (2 * (n : ℝ)) ≤ ((circuitSyntacticDegrees c).card : ℝ) - 1 := by
  obtain ⟨hbound, hcard⟩ := two_mul_le_two_pow_card_syntacticDegrees c hn hdeg
  have hreal : (2 * (n : ℝ)) ≤ (2 : ℝ) ^ ((circuitSyntacticDegrees c).card - 1) := by
    exact_mod_cast hbound
  have hpos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hlog := Real.logb_le_logb_of_le one_lt_two hpos hreal
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
  have hcard1 : 1 ≤ (circuitSyntacticDegrees c).card := by omega
  rwa [Nat.cast_sub hcard1, Nat.cast_one] at hlog

end SyntacticDegree

end Papers.lipics_itcs_2026_115
