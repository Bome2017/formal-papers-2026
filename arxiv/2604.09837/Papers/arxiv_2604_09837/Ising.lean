module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itay Hen, "Planted-solution SAT and Ising
   benchmarks from integer factorization", arXiv:2604.09837, https://arxiv.org/abs/2604.09837.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2604_09837.Circuit
public import Papers.arxiv_2604_09837.IsingGadgets

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compiled Ising Hamiltonians, Spectral Gap, Ground-State Degeneracy, and Interaction Graph

This module formalizes Sections 5.2–5.4 (`subsec:assembly`, `subsec:ising_scaling`,
`subsec:graph_structure`) of Itay Hen, *"Planted-solution SAT and Ising benchmarks from integer
factorization"* (`arXiv:2604.09837`).

## Main definitions

- `Papers.arxiv_2604_09837.IsingSpin`: spin index set `V ⊕ Fin n_xor` (physical + XOR auxiliary).
- `Papers.arxiv_2604_09837.compileIsing`, `Papers.arxiv_2604_09837.compilePinnedIsing`:
  compiled quadratic Ising Hamiltonians summing all AND and XOR gadgets (Eq. (24)), optionally
  with linear pinning penalties.
- `Papers.arxiv_2604_09837.plantedSpin`: planted spin configuration lifting a Boolean assignment.
- `Papers.arxiv_2604_09837.violatedAndCount`, `Papers.arxiv_2604_09837.violatedXorCount`,
  `Papers.arxiv_2604_09837.violatedPinCount`: violation counters.
- `Papers.arxiv_2604_09837.mulVarCol`: column index of a non-input multiplication variable.

## Main results

- `eval_compileIsing_eq_gadgetSum`, `offset_compileIsing_of_nonDegenerate`.
- `eval_compileIsing_ge_staircase`, `spinEnergy_compileIsing_ge_staircase`,
  `eval_compileIsing_eq_zero_iff`, `eval_compileIsing_plantedSpin`.
- `ising_ground_energy_ne_offset_counterexample`: **Formalization Note 2** (`main.tex:722-726,
  806-813`) disproving `H(s★) = E_0` and `H(s) ≥ E_0 + 2v` under Eqs. (18) and (24), paired with
  the sharp repaired bounds `H(s★) = 0`, `H(s) ≥ 2v`, and `H_spin(s) ≥ -E_0 + 2v`.
- `ising_groundStates_card_symm_primes`, `ising_groundStates_card_asymm_primes`,
  `ising_groundStates_card_sq_prime`, `ising_spectral_gap_exact`.
- `card_isingSpin_mulSystem_symm` (Eq. (26)), `edgeCard_compileIsing_mulSystem_symm_le` (Eq. (25)),
  `three_mul_contractions_le_edgeCard_compileIsing` (`Θ(d^4)` merged coupling lower bound),
  `degree_xorAux_eq_three`, `mulSystem_interaction_col_locality`.
-/

public section

namespace Papers.arxiv_2604_09837

/-! ### Helper lemma for summing integers over `List.finRange` -/

private theorem sum_int_map_finRange {m : ℕ} (f : Fin m → ℤ) :
    ((List.finRange m).map f).sum = ∑ k : Fin m, f k := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih (f ∘ Fin.succ))

/-! ### Hamiltonian assembly for a `ConstraintSystem` (`eq:H_sum`) -/

/-- Spin index type for compiling a constraint system over `V` with `n_xor` XOR clauses:
physical spins `Sum.inl v` plus one auxiliary spin `Sum.inr β` per XOR clause (Sec. 5.1–5.2). -/
abbrev IsingSpin (V : Type*) (n_xor : ℕ) : Type _ :=
  V ⊕ Fin n_xor

/-- Compiled quadratic Ising Hamiltonian `H = ∑_{α ∈ A} E_∧^{(α)} + ∑_{β ∈ X} E_⊕^{(β)}`
summing all AND and XOR gadgets with merged couplings and absorbed constant offset (Eq. (24),
`eq:H_sum`). -/
def compileIsing {V : Type*} [DecidableEq V] (sys : ConstraintSystem V) :
    IsingHamiltonian (IsingSpin V sys.xorClauses.length) :=
  (sys.andClauses.map fun cl ↦
    andGadgetHamiltonian (Sum.inl cl.a) (Sum.inl cl.b) (Sum.inl cl.c)).sum +
  ((List.finRange sys.xorClauses.length).map fun β ↦
    let cl := sys.xorClauses[β.val]'β.isLt
    xorGadgetHamiltonian (Sum.inl cl.a) (Sum.inl cl.b) (Sum.inl cl.c) (Sum.inr β)).sum

/-- Compiled quadratic Ising Hamiltonian with pinning constraints included via linear pinning
penalties `1 - s_val * s_v` (gap `2`, zero extra couplings, zero extra auxiliary spins). -/
def compilePinnedIsing {V : Type*} [DecidableEq V] (sys : ConstraintSystem V) :
    IsingHamiltonian (IsingSpin V sys.xorClauses.length) :=
  compileIsing sys +
    (sys.pins.map fun pin ↦ pinGadgetHamiltonian (Sum.inl pin.v) pin.val).sum

/-- Lift a Boolean assignment `σ : V → Bool` to the planted spin configuration on `IsingSpin`
using `boolToSpin` on physical spins and `xorAuxPlanted` on XOR auxiliaries (Sec. 5.2). -/
def plantedSpin {V : Type*} (sys : ConstraintSystem V) (σ : V → Bool) :
    IsingSpin V sys.xorClauses.length → ℤˣ
  | Sum.inl v => boolToSpin (σ v)
  | Sum.inr β =>
    let cl := sys.xorClauses[β.val]'β.isLt
    xorAuxPlanted (boolToSpin (σ cl.a)) (boolToSpin (σ cl.b))

/-- Physical spin value of `plantedSpin`. -/
@[simp] theorem plantedSpin_inl {V : Type*} (sys : ConstraintSystem V) (σ : V → Bool) (v : V) :
    plantedSpin sys σ (Sum.inl v) = boolToSpin (σ v) := by
  unfold plantedSpin; rfl

/-- Auxiliary spin value of `plantedSpin`. -/
@[simp] theorem plantedSpin_inr {V : Type*} (sys : ConstraintSystem V) (σ : V → Bool)
    (β : Fin sys.xorClauses.length) :
    plantedSpin sys σ (Sum.inr β) =
      xorAuxPlanted (boolToSpin (σ (sys.xorClauses[β.val]'β.isLt).a))
        (boolToSpin (σ (sys.xorClauses[β.val]'β.isLt).b)) := by
  unfold plantedSpin; rfl

/-- Exact assembly identity (Eq. (24) = Eq. (18)): evaluating the merged quadratic Hamiltonian
`compileIsing sys` equals the sum of all AND and XOR gadget energies. -/
theorem eval_compileIsing_eq_gadgetSum {V : Type*} [Fintype V] [DecidableEq V]
    (sys : ConstraintSystem V) (s : IsingSpin V sys.xorClauses.length → ℤˣ) :
    (compileIsing sys).eval s =
      (sys.andClauses.map fun cl ↦
        andGadget (s (Sum.inl cl.a)) (s (Sum.inl cl.b)) (s (Sum.inl cl.c))).sum +
      ((List.finRange sys.xorClauses.length).map fun β ↦
        let cl := sys.xorClauses[β.val]'β.isLt
        xorGadget (s (Sum.inl cl.a)) (s (Sum.inl cl.b)) (s (Sum.inl cl.c))
          (s (Sum.inr β))).sum := by
  unfold compileIsing
  rw [IsingHamiltonian.eval_add, IsingHamiltonian.eval_list_sum, IsingHamiltonian.eval_list_sum,
    List.map_map, List.map_map]
  congr 1
  · exact congrArg List.sum (List.map_congr_left fun cl _ ↦ eval_andGadgetHamiltonian _ _ _ s)
  · exact congrArg List.sum (List.map_congr_left fun β _ ↦ eval_xorGadgetHamiltonian _ _ _ _ s)

/-- Exact offset `E_0 = 3 |A| + 4 |X|` for any non-degenerate constraint system. -/
theorem offset_compileIsing_of_nonDegenerate {V : Type*} [DecidableEq V]
    {sys : ConstraintSystem V} (hnd : sys.NonDegenerate) :
    (compileIsing sys).offset = 3 * sys.andClauses.length + 4 * sys.xorClauses.length := by
  rw [ConstraintSystem.nonDegenerate_iff] at hnd
  unfold compileIsing
  rw [IsingHamiltonian.offset_add, IsingHamiltonian.offset_list_sum,
    IsingHamiltonian.offset_list_sum, List.map_map, List.map_map]
  simp only [Function.comp_def]
  have h1 : (sys.andClauses.map fun cl ↦
      (andGadgetHamiltonian (Sum.inl cl.a) (Sum.inl cl.b) (Sum.inl cl.c) :
        IsingHamiltonian (IsingSpin V sys.xorClauses.length)).offset) =
      List.replicate sys.andClauses.length (3 : ℤ) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      simp only [List.getElem_map, List.getElem_replicate]
      have hlt : i < sys.andClauses.length := by simpa using hi1
      have hcl := hnd.1 (sys.andClauses[i]'hlt) (List.getElem_mem hlt)
      exact offset_andGadgetHamiltonian (fun h ↦ hcl.1 (Sum.inl.inj h))
        (fun h ↦ hcl.2.1 (Sum.inl.inj h)) (fun h ↦ hcl.2.2 (Sum.inl.inj h))
  have h2 : ((List.finRange sys.xorClauses.length).map fun β ↦
      (xorGadgetHamiltonian (Sum.inl (sys.xorClauses[β.val]'β.isLt).a)
        (Sum.inl (sys.xorClauses[β.val]'β.isLt).b)
        (Sum.inl (sys.xorClauses[β.val]'β.isLt).c) (Sum.inr β) :
        IsingHamiltonian (IsingSpin V sys.xorClauses.length)).offset) =
      List.replicate sys.xorClauses.length (4 : ℤ) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_replicate]
      have hlt : i < sys.xorClauses.length := by simpa using hi1
      have hcl := hnd.2 (sys.xorClauses[i]'hlt) (List.getElem_mem hlt)
      exact offset_xorGadgetHamiltonian (fun h ↦ hcl.1 (Sum.inl.inj h))
        (fun h ↦ hcl.2.1 (Sum.inl.inj h)) (fun h ↦ hcl.2.2 (Sum.inl.inj h))
        (by simp) (by simp) (by simp)
  rw [h1, h2, List.sum_replicate, List.sum_replicate]
  simp only [nsmul_eq_mul]
  ring

/-! ### Staircase penalty inequality, spectral gap, and Formalization Note 2 -/

/-- Number of AND clauses violated by spin configuration `s`. -/
def violatedAndCount {V : Type*} (sys : ConstraintSystem V)
    (s : IsingSpin V sys.xorClauses.length → ℤˣ) : ℕ :=
  sys.andClauses.countP fun cl ↦
    decide (andGadget (s (Sum.inl cl.a)) (s (Sum.inl cl.b)) (s (Sum.inl cl.c)) ≠ 0)

/-- Number of XOR gadgets (including auxiliary spin) violated by spin configuration `s`. -/
def violatedXorCount {V : Type*} (sys : ConstraintSystem V)
    (s : IsingSpin V sys.xorClauses.length → ℤˣ) : ℕ :=
  (List.finRange sys.xorClauses.length).countP fun β ↦
    let cl := sys.xorClauses[β.val]'β.isLt
    decide (xorGadget (s (Sum.inl cl.a)) (s (Sum.inl cl.b)) (s (Sum.inl cl.c)) (s (Sum.inr β)) ≠ 0)

/-- Number of pinning constraints violated by spin configuration `s`. -/
def violatedPinCount {V : Type*} (sys : ConstraintSystem V)
    (s : IsingSpin V sys.xorClauses.length → ℤˣ) : ℕ :=
  sys.pins.countP fun pin ↦ decide (s (Sum.inl pin.v) ≠ boolToSpin pin.val)

private theorem list_sum_ge_mul_countP {α : Type*} (l : List α) (f : α → ℤ) (Δ : ℤ)
    (hnn : ∀ x ∈ l, 0 ≤ f x) (hgap : ∀ x ∈ l, f x ≠ 0 → Δ ≤ f x) :
    Δ * (l.countP fun x ↦ decide (f x ≠ 0) : ℤ) ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons]
    have ih' := ih (fun y hy ↦ hnn y (List.mem_cons_of_mem x hy))
      (fun y hy ↦ hgap y (List.mem_cons_of_mem x hy))
    by_cases hfx : f x = 0
    · simp only [hfx, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        zero_add]
      exact ih'
    · have hg : Δ ≤ f x := hgap x List.mem_cons_self hfx
      simp only [hfx, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, Nat.cast_add,
        Nat.cast_one]
      linarith

/-- Sharp staircase penalty lower bound (repaired Sec. 5.2, lines 808–813):
`H(s) ≥ 4 v_∧ + 2 v_⊕ ≥ 2 (v_∧ + v_⊕)`. -/
theorem eval_compileIsing_ge_staircase {V : Type*} [Fintype V] [DecidableEq V]
    (sys : ConstraintSystem V) (s : IsingSpin V sys.xorClauses.length → ℤˣ) :
    4 * (violatedAndCount sys s : ℤ) + 2 * (violatedXorCount sys s : ℤ) ≤
      (compileIsing sys).eval s := by
  rw [eval_compileIsing_eq_gadgetSum]
  have h1 := list_sum_ge_mul_countP sys.andClauses
    (fun cl ↦ andGadget (s (Sum.inl cl.a)) (s (Sum.inl cl.b)) (s (Sum.inl cl.c))) 4
    (fun _ _ ↦ andGadget_nonneg _ _ _)
    (fun _ _ h ↦ andGadget_ge_four_of_ne_zero h)
  have h2 := list_sum_ge_mul_countP (List.finRange sys.xorClauses.length)
    (fun β ↦ let cl := sys.xorClauses[β.val]'β.isLt
      xorGadget (s (Sum.inl cl.a)) (s (Sum.inl cl.b)) (s (Sum.inl cl.c)) (s (Sum.inr β))) 2
    (fun _ _ ↦ xorGadget_nonneg _ _ _ _)
    (fun _ _ h ↦ xorGadget_ge_two_of_ne_zero h)
  unfold violatedAndCount violatedXorCount
  linarith

/-- Corollary: `H(s) ≥ 2 v` where `v = v_∧ + v_⊕` is the total number of violated gadgets. -/
theorem eval_compileIsing_ge_two_mul_violated {V : Type*} [Fintype V] [DecidableEq V]
    (sys : ConstraintSystem V) (s : IsingSpin V sys.xorClauses.length → ℤˣ) :
    2 * ((violatedAndCount sys s + violatedXorCount sys s : ℕ) : ℤ) ≤
      (compileIsing sys).eval s := by
  have h := eval_compileIsing_ge_staircase sys s
  push_cast
  linarith

/-- Equivalent spin-only energy staircase bound (Sec. 5.2):
`H_spin(s) = H(s) - E_0 ≥ -E_0 + 2 v`. -/
theorem spinEnergy_compileIsing_ge_staircase {V : Type*} [Fintype V] [DecidableEq V]
    (sys : ConstraintSystem V) (s : IsingSpin V sys.xorClauses.length → ℤˣ) :
    -(compileIsing sys).offset +
      2 * ((violatedAndCount sys s + violatedXorCount sys s : ℕ) : ℤ) ≤
      (compileIsing sys).spinEnergy s := by
  have h := eval_compileIsing_ge_two_mul_violated sys s
  rw [IsingHamiltonian.eval_eq_offset_add_spinEnergy] at h
  linarith

/-- Non-negativity of `compileIsing`. -/
theorem eval_compileIsing_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (sys : ConstraintSystem V) (s : IsingSpin V sys.xorClauses.length → ℤˣ) :
    0 ≤ (compileIsing sys).eval s := by
  have h := eval_compileIsing_ge_staircase sys s
  have h1 : (0 : ℤ) ≤ violatedAndCount sys s := Nat.cast_nonneg _
  have h2 : (0 : ℤ) ≤ violatedXorCount sys s := Nat.cast_nonneg _
  linarith

private theorem list_sum_eq_zero_iff_of_nonneg {α : Type*} (l : List α) (f : α → ℤ)
    (hnn : ∀ x ∈ l, 0 ≤ f x) :
    (l.map f).sum = 0 ↔ ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    have hx := hnn x List.mem_cons_self
    have hxs : 0 ≤ (xs.map f).sum := by
      have h := list_sum_ge_mul_countP xs f 0
        (fun y hy ↦ hnn y (List.mem_cons_of_mem x hy))
        (fun y hy _ ↦ hnn y (List.mem_cons_of_mem x hy))
      simpa using h
    rw [← ih (fun y hy ↦ hnn y (List.mem_cons_of_mem x hy))]
    exact ⟨fun hsum ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩

/-- Exact ground-state characterization of `compileIsing`: `H(s) = 0` iff the physical spins
satisfy all AND and XOR clauses and every auxiliary spin equals `xorAuxPlanted`. -/
theorem eval_compileIsing_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (sys : ConstraintSystem V) (s : IsingSpin V sys.xorClauses.length → ℤˣ) :
    (compileIsing sys).eval s = 0 ↔
      sys.SatisfiesClauses (fun v ↦ boolToSpin.symm (s (Sum.inl v))) ∧
      ∀ β : Fin sys.xorClauses.length,
        let cl := sys.xorClauses[β.val]'β.isLt
        s (Sum.inr β) = xorAuxPlanted (s (Sum.inl cl.a)) (s (Sum.inl cl.b)) := by
  rw [eval_compileIsing_eq_gadgetSum]
  have h1_nn : 0 ≤ (sys.andClauses.map fun cl ↦
      andGadget (s (Sum.inl cl.a)) (s (Sum.inl cl.b)) (s (Sum.inl cl.c))).sum := by
    have h := list_sum_ge_mul_countP sys.andClauses
      (fun cl ↦ andGadget (s (Sum.inl cl.a)) (s (Sum.inl cl.b)) (s (Sum.inl cl.c))) 0
      (fun _ _ ↦ andGadget_nonneg _ _ _) (fun _ _ _ ↦ andGadget_nonneg _ _ _)
    simpa using h
  have h2_nn : 0 ≤ ((List.finRange sys.xorClauses.length).map fun β ↦
      let cl := sys.xorClauses[β.val]'β.isLt
      xorGadget (s (Sum.inl cl.a)) (s (Sum.inl cl.b)) (s (Sum.inl cl.c)) (s (Sum.inr β))).sum := by
    have h := list_sum_ge_mul_countP (List.finRange sys.xorClauses.length)
      (fun β ↦ let cl := sys.xorClauses[β.val]'β.isLt
        xorGadget (s (Sum.inl cl.a)) (s (Sum.inl cl.b)) (s (Sum.inl cl.c)) (s (Sum.inr β))) 0
      (fun _ _ ↦ xorGadget_nonneg _ _ _ _) (fun _ _ _ ↦ xorGadget_nonneg _ _ _ _)
    simpa using h
  have hsplit :
      (sys.andClauses.map fun cl ↦
        andGadget (s (Sum.inl cl.a)) (s (Sum.inl cl.b)) (s (Sum.inl cl.c))).sum +
      ((List.finRange sys.xorClauses.length).map fun β ↦
        let cl := sys.xorClauses[β.val]'β.isLt
        xorGadget (s (Sum.inl cl.a)) (s (Sum.inl cl.b)) (s (Sum.inl cl.c))
          (s (Sum.inr β))).sum = 0 ↔
      (sys.andClauses.map fun cl ↦
        andGadget (s (Sum.inl cl.a)) (s (Sum.inl cl.b)) (s (Sum.inl cl.c))).sum = 0 ∧
      ((List.finRange sys.xorClauses.length).map fun β ↦
        let cl := sys.xorClauses[β.val]'β.isLt
        xorGadget (s (Sum.inl cl.a)) (s (Sum.inl cl.b)) (s (Sum.inl cl.c))
          (s (Sum.inr β))).sum = 0 :=
    ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨ha, hb⟩ ↦ by linarith⟩
  rw [hsplit, list_sum_eq_zero_iff_of_nonneg _ _ (fun _ _ ↦ andGadget_nonneg _ _ _),
    list_sum_eq_zero_iff_of_nonneg _ _ (fun _ _ ↦ xorGadget_nonneg _ _ _ _)]
  simp only [andGadget_eq_zero_iff, xorGadget_eq_zero_iff, List.mem_finRange, true_implies]
  rw [ConstraintSystem.satisfiesClauses_iff]
  constructor
  · rintro ⟨hand, hxor⟩
    refine ⟨⟨fun cl hcl ↦ (AndClause.satisfies_iff _ _).mpr (hand cl hcl), ?_⟩,
      fun β ↦ (hxor β).2⟩
    intro cl hcl
    rcases List.getElem_of_mem hcl with ⟨i, hi, rfl⟩
    exact (XorClause.satisfies_iff _ _).mpr (hxor ⟨i, hi⟩).1
  · rintro ⟨⟨hand, hxor⟩, haux⟩
    refine ⟨fun cl hcl ↦ (AndClause.satisfies_iff _ _).mp (hand cl hcl),
      fun β ↦ ⟨(XorClause.satisfies_iff _ _).mp (hxor _ (List.getElem_mem β.isLt)), haux β⟩⟩

/-- On a satisfying assignment `σ`, the planted spin configuration achieves `H(s★) = 0` and
`H_spin(s★) = -E_0`. -/
theorem eval_compileIsing_plantedSpin {V : Type*} [Fintype V] [DecidableEq V]
    {sys : ConstraintSystem V} {σ : V → Bool} (hσ : sys.SatisfiesClauses σ) :
    (compileIsing sys).eval (plantedSpin sys σ) = 0 ∧
    (compileIsing sys).spinEnergy (plantedSpin sys σ) = -(compileIsing sys).offset := by
  have heval : (compileIsing sys).eval (plantedSpin sys σ) = 0 := by
    rw [eval_compileIsing_eq_zero_iff]
    refine ⟨?_, fun β ↦ by simp⟩
    simpa [plantedSpin_inl] using hσ
  refine ⟨heval, ?_⟩
  rw [IsingHamiltonian.eval_eq_offset_add_spinEnergy] at heval
  linarith

/-- **Formalization Note 2 (Sec. 5.2, `main.tex:722-726, 806-813`)**: under Eq. (18) and Eq. (24)
with absorbed offset `E_0 = 3|A| + 4|X|`, the prose claims `H(s★) = E_0` and `H(s) ≥ E_0 + 2v`
conflate `H` with `H_spin = H - E_0`. On a single non-degenerate AND clause (`E_0 = 3`), the
planted state has `H(s★) = 0 ≠ 3 = E_0` and a 1-violation state has `H(s) = 4 < 5 = E_0 + 2·1`;
on a single non-degenerate XOR clause (`E_0 = 4`), `H(s★) = 0 ≠ 4 = E_0` and a 1-violation state
has `H(s) = 2 < 6 = E_0 + 2·1`. -/
theorem ising_ground_energy_ne_offset_counterexample :
    (let sysA : ConstraintSystem (Fin 3) := ⟨[⟨0, 1, 2⟩], [], []⟩
     let sStar : IsingSpin (Fin 3) 0 → ℤˣ := plantedSpin sysA (fun _ ↦ true)
     let sViol : IsingSpin (Fin 3) 0 → ℤˣ :=
       fun x ↦ match x with
         | Sum.inl 0 => -1
         | Sum.inl 1 => 1
         | Sum.inl 2 => 1
         | Sum.inr β => β.elim0
     sysA.NonDegenerate ∧
     (compileIsing sysA).offset = 3 ∧
     (compileIsing sysA).eval sStar = 0 ∧
     (compileIsing sysA).eval sStar ≠ (compileIsing sysA).offset ∧
     violatedAndCount sysA sViol = 1 ∧
     (compileIsing sysA).eval sViol < (compileIsing sysA).offset + 2 * 1) ∧
    (let sysX : ConstraintSystem (Fin 3) := ⟨[], [⟨0, 1, 2⟩], []⟩
     let sStar : IsingSpin (Fin 3) 1 → ℤˣ := plantedSpin sysX (fun _ ↦ false)
     let sViol : IsingSpin (Fin 3) 1 → ℤˣ :=
       fun x ↦ match x with
         | Sum.inl 0 => -1
         | Sum.inl 1 => -1
         | Sum.inl 2 => 1
         | Sum.inr _ => -1
     sysX.NonDegenerate ∧
     (compileIsing sysX).offset = 4 ∧
     (compileIsing sysX).eval sStar = 0 ∧
     (compileIsing sysX).eval sStar ≠ (compileIsing sysX).offset ∧
     violatedXorCount sysX sViol = 1 ∧
     (compileIsing sysX).eval sViol < (compileIsing sysX).offset + 2 * 1) := by
  constructor
  · dsimp only
    let sysA : ConstraintSystem (Fin 3) := ⟨[⟨0, 1, 2⟩], [], []⟩
    have hnd : sysA.NonDegenerate := by
      rw [ConstraintSystem.nonDegenerate_iff]
      refine ⟨?_, by simp [sysA]⟩
      intro cl hcl
      simp only [sysA, List.mem_singleton] at hcl
      subst hcl
      decide
    have hoff : (compileIsing sysA).offset = 3 := by
      simpa [sysA] using offset_compileIsing_of_nonDegenerate hnd
    have hstar : (compileIsing sysA).eval (plantedSpin sysA (fun _ ↦ true)) = 0 :=
      (eval_compileIsing_plantedSpin (sys := sysA) (σ := fun _ ↦ true) (by
        rw [ConstraintSystem.satisfiesClauses_iff]
        refine ⟨?_, by simp [sysA]⟩
        intro cl hcl
        simp only [sysA, List.mem_singleton] at hcl
        subst hcl; rw [AndClause.satisfies_iff]; rfl)).1
    let sViol : IsingSpin (Fin 3) 0 → ℤˣ :=
      fun x ↦ match x with
        | Sum.inl 0 => -1
        | Sum.inl 1 => 1
        | Sum.inl 2 => 1
        | Sum.inr β => β.elim0
    have hviol_cnt : violatedAndCount sysA sViol = 1 := by
      unfold violatedAndCount
      simp [sysA, sViol, andGadget_eq]
    have hviol_eval : (compileIsing sysA).eval sViol = 4 := by
      rw [eval_compileIsing_eq_gadgetSum]
      simp [sysA, sViol, andGadget_eq]
    refine ⟨hnd, hoff, hstar, ?_, hviol_cnt, ?_⟩
    · change (compileIsing sysA).eval _ ≠ (compileIsing sysA).offset
      rw [hstar, hoff]; omega
    · change (compileIsing sysA).eval sViol < (compileIsing sysA).offset + 2
      rw [hviol_eval, hoff]; omega
  · dsimp only
    let sysX : ConstraintSystem (Fin 3) := ⟨[], [⟨0, 1, 2⟩], []⟩
    have hnd : sysX.NonDegenerate := by
      rw [ConstraintSystem.nonDegenerate_iff]
      refine ⟨by simp [sysX], ?_⟩
      intro cl hcl
      simp only [sysX, List.mem_singleton] at hcl
      subst hcl
      decide
    have hoff : (compileIsing sysX).offset = 4 := by
      simpa [sysX] using offset_compileIsing_of_nonDegenerate hnd
    have hstar : (compileIsing sysX).eval (plantedSpin sysX (fun _ ↦ false)) = 0 :=
      (eval_compileIsing_plantedSpin (sys := sysX) (σ := fun _ ↦ false) (by
        rw [ConstraintSystem.satisfiesClauses_iff]
        refine ⟨by simp [sysX], ?_⟩
        intro cl hcl
        simp only [sysX, List.mem_singleton] at hcl
        subst hcl; rw [XorClause.satisfies_iff]; rfl)).1
    let sViol : IsingSpin (Fin 3) 1 → ℤˣ :=
      fun x ↦ match x with
        | Sum.inl 0 => -1
        | Sum.inl 1 => -1
        | Sum.inl 2 => 1
        | Sum.inr _ => -1
    have hviol_cnt : violatedXorCount sysX sViol = 1 := by
      unfold violatedXorCount
      simp [sysX, sViol, xorGadget_eq]
    have hviol_eval : (compileIsing sysX).eval sViol = 2 := by
      rw [eval_compileIsing_eq_gadgetSum]
      simp [sysX, sViol, xorGadget_eq]
    refine ⟨hnd, hoff, hstar, ?_, hviol_cnt, ?_⟩
    · change (compileIsing sysX).eval _ ≠ (compileIsing sysX).offset
      rw [hstar, hoff]; omega
    · change (compileIsing sysX).eval sViol < (compileIsing sysX).offset + 2
      rw [hviol_eval, hoff]; omega

/-! ### Pinned Ising Hamiltonian, ground-state degeneracy, and spectral gap -/

/-- Staircase penalty lower bound for `compilePinnedIsing`:
`H_pinned(s) ≥ 4 v_∧ + 2 v_⊕ + 2 v_pin`. -/
theorem eval_compilePinnedIsing_ge_staircase {V : Type*} [Fintype V] [DecidableEq V]
    (sys : ConstraintSystem V) (s : IsingSpin V sys.xorClauses.length → ℤˣ) :
    4 * (violatedAndCount sys s : ℤ) + 2 * (violatedXorCount sys s : ℤ) +
      2 * (violatedPinCount sys s : ℤ) ≤ (compilePinnedIsing sys).eval s := by
  unfold compilePinnedIsing
  rw [IsingHamiltonian.eval_add, IsingHamiltonian.eval_list_sum, List.map_map]
  have h1 := eval_compileIsing_ge_staircase sys s
  have hpin_fn : (fun pin : PinConstraint V ↦
      (pinGadgetHamiltonian (Sum.inl pin.v) pin.val :
        IsingHamiltonian (IsingSpin V sys.xorClauses.length)).eval s) =
      fun pin ↦ if s (Sum.inl pin.v) = boolToSpin pin.val then (0 : ℤ) else 2 := by
    funext pin
    exact eval_pinGadgetHamiltonian _ _ s
  have h2 := list_sum_ge_mul_countP sys.pins
    (fun pin ↦ if s (Sum.inl pin.v) = boolToSpin pin.val then (0 : ℤ) else 2) 2
    (fun _ _ ↦ by split_ifs <;> decide)
    (fun _ _ h ↦ by split_ifs at h ⊢ <;> simp_all)
  have hcnt : (sys.pins.countP fun pin ↦
      decide ((if s (Sum.inl pin.v) = boolToSpin pin.val then (0 : ℤ) else 2) ≠ 0)) =
      violatedPinCount sys s := by
    unfold violatedPinCount
    congr 1
    funext pin
    by_cases h : s (Sum.inl pin.v) = boolToSpin pin.val <;> simp [h]
  rw [Function.comp_def, hpin_fn]
  rw [hcnt] at h2
  linarith

/-- Exact ground-state characterization of `compilePinnedIsing`: energy is `0` iff the physical
spins satisfy `sys` (AND, XOR, and pins) and all XOR auxiliaries equal `xorAuxPlanted`. -/
theorem eval_compilePinnedIsing_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (sys : ConstraintSystem V) (s : IsingSpin V sys.xorClauses.length → ℤˣ) :
    (compilePinnedIsing sys).eval s = 0 ↔
      sys.Satisfies (fun v ↦ boolToSpin.symm (s (Sum.inl v))) ∧
      ∀ β : Fin sys.xorClauses.length,
        let cl := sys.xorClauses[β.val]'β.isLt
        s (Sum.inr β) = xorAuxPlanted (s (Sum.inl cl.a)) (s (Sum.inl cl.b)) := by
  have hpin_eval : ((sys.pins.map fun pin ↦
      (pinGadgetHamiltonian (Sum.inl pin.v) pin.val :
        IsingHamiltonian (IsingSpin V sys.xorClauses.length))).sum).eval s =
      (sys.pins.map fun pin ↦
        if s (Sum.inl pin.v) = boolToSpin pin.val then (0 : ℤ) else 2).sum := by
    rw [IsingHamiltonian.eval_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun pin _ ↦ eval_pinGadgetHamiltonian _ _ s)
  have hpin_nn : 0 ≤ (sys.pins.map fun pin ↦
      if s (Sum.inl pin.v) = boolToSpin pin.val then (0 : ℤ) else 2).sum := by
    have h := list_sum_ge_mul_countP sys.pins
      (fun pin ↦ if s (Sum.inl pin.v) = boolToSpin pin.val then (0 : ℤ) else 2) 0
      (fun _ _ ↦ by split_ifs <;> decide) (fun _ _ _ ↦ by split_ifs <;> decide)
    simpa using h
  have hpin_zero :
      (sys.pins.map fun pin ↦
        if s (Sum.inl pin.v) = boolToSpin pin.val then (0 : ℤ) else 2).sum = 0 ↔
      sys.SatisfiesPins (fun v ↦ boolToSpin.symm (s (Sum.inl v))) := by
    rw [list_sum_eq_zero_iff_of_nonneg _ _ (fun _ _ ↦ by split_ifs <;> decide),
      ConstraintSystem.satisfiesPins_iff]
    refine forall₂_congr fun pin _ ↦ ?_
    rw [PinConstraint.satisfies_iff]
    constructor
    · intro h0
      by_cases he : s (Sum.inl pin.v) = boolToSpin pin.val
      · rw [he, Equiv.symm_apply_apply]
      · simp [he] at h0
    · intro hsat
      have he : s (Sum.inl pin.v) = boolToSpin pin.val := by
        rw [← hsat, Equiv.apply_symm_apply]
      simp [he]
  unfold compilePinnedIsing
  rw [IsingHamiltonian.eval_add, hpin_eval]
  have hc_nn := eval_compileIsing_nonneg sys s
  have hsplit : (compileIsing sys).eval s + (sys.pins.map fun pin ↦
      if s (Sum.inl pin.v) = boolToSpin pin.val then (0 : ℤ) else 2).sum = 0 ↔
      (compileIsing sys).eval s = 0 ∧ (sys.pins.map fun pin ↦
        if s (Sum.inl pin.v) = boolToSpin pin.val then (0 : ℤ) else 2).sum = 0 :=
    ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨ha, hb⟩ ↦ by linarith⟩
  rw [hsplit, eval_compileIsing_eq_zero_iff, hpin_zero,
    ConstraintSystem.satisfies_iff_clauses_and_pins]
  tauto

/-- Every non-ground spin configuration of `compilePinnedIsing` incurs energy penalty at least
`Δ = 2`. -/
theorem eval_compilePinnedIsing_ge_two_of_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (sys : ConstraintSystem V) (s : IsingSpin V sys.xorClauses.length → ℤˣ)
    (hne : (compilePinnedIsing sys).eval s ≠ 0) :
    2 ≤ (compilePinnedIsing sys).eval s := by
  have hstair := eval_compilePinnedIsing_ge_staircase sys s
  by_contra hlt
  push Not at hlt
  have h0a : violatedAndCount sys s = 0 := by omega
  have h0x : violatedXorCount sys s = 0 := by omega
  have h0p : violatedPinCount sys s = 0 := by omega
  apply hne
  rw [eval_compilePinnedIsing_eq_zero_iff, ConstraintSystem.satisfies_iff]
  unfold violatedAndCount at h0a
  unfold violatedXorCount at h0x
  unfold violatedPinCount at h0p
  rw [List.countP_eq_zero] at h0a h0x h0p
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro cl hcl
    have := h0a cl hcl
    simp only [ne_eq, decide_eq_true_eq, not_not] at this
    exact (AndClause.satisfies_iff _ _).mpr ((andGadget_eq_zero_iff _ _ _).mp this)
  · intro cl hcl
    rcases List.getElem_of_mem hcl with ⟨i, hi, rfl⟩
    have := h0x ⟨i, hi⟩ (List.mem_finRange _)
    simp only [ne_eq, decide_eq_true_eq, not_not] at this
    exact (XorClause.satisfies_iff _ _).mpr ((xorGadget_eq_zero_iff _ _ _ _).mp this).1
  · intro pin hpin
    have := h0p pin hpin
    simp only [ne_eq, decide_eq_true_eq, not_not] at this
    rw [PinConstraint.satisfies_iff, this, Equiv.symm_apply_apply]
  · intro β
    have := h0x β (List.mem_finRange _)
    simp only [ne_eq, decide_eq_true_eq, not_not] at this
    exact ((xorGadget_eq_zero_iff _ _ _ _).mp this).2

/-- Exact bijection between Ising ground states of `compilePinnedIsing (mulSystem n_p n_q N)` and
ordered `(n_p, n_q)`-bit factorizations of `N`. -/
theorem ising_groundStates_card_eq_factorizations {n_p n_q N : ℕ} (hN : N < 2 ^ (n_p * n_q)) :
    (Finset.univ.filter fun s :
        IsingSpin (MulVar n_p n_q) (mulSystem n_p n_q N).xorClauses.length → ℤˣ ↦
        (compilePinnedIsing (mulSystem n_p n_q N)).eval s = 0).card =
      ((Finset.univ : Finset (Fin (2 ^ n_p) × Fin (2 ^ n_q))).filter
        (fun ab ↦ ab.1.val * ab.2.val = N)).card := by
  refine Finset.card_bij
    (fun s _ ↦ (⟨bitsToNat (fun i ↦ boolToSpin.symm (s (Sum.inl (.pBit i)))), bitsToNat_lt _⟩,
                ⟨bitsToNat (fun j ↦ boolToSpin.symm (s (Sum.inl (.qBit j)))), bitsToNat_lt _⟩))
    ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rw [eval_compilePinnedIsing_eq_zero_iff, satisfies_mulSystem_iff hN] at hs
    exact hs.1.1
  · intro s₁ hs₁ s₂ hs₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
    rw [eval_compilePinnedIsing_eq_zero_iff, satisfies_mulSystem_iff hN] at hs₁ hs₂
    simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
    have hp_eq : (fun i ↦ boolToSpin.symm (s₁ (Sum.inl (.pBit i)))) =
        (fun i ↦ boolToSpin.symm (s₂ (Sum.inl (.pBit i)))) := bitsToNat_injective heq.1
    have hq_eq : (fun j ↦ boolToSpin.symm (s₁ (Sum.inl (.qBit j)))) =
        (fun j ↦ boolToSpin.symm (s₂ (Sum.inl (.qBit j)))) := bitsToNat_injective heq.2
    have hphys : ∀ v : MulVar n_p n_q, s₁ (Sum.inl v) = s₂ (Sum.inl v) := by
      intro v
      have hb : boolToSpin.symm (s₁ (Sum.inl v)) = boolToSpin.symm (s₂ (Sum.inl v)) := by
        have h1 := congrFun hs₁.1.2 v
        have h2 := congrFun hs₂.1.2 v
        rw [h1, h2, hp_eq, hq_eq]
      exact boolToSpin.symm.injective hb
    funext x
    cases x with
    | inl v => exact hphys v
    | inr β =>
      rw [hs₁.2 β, hs₂.2 β, hphys, hphys]
  · intro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    let σ := plantedAssignment (natToBits n_p a) (natToBits n_q b)
    refine ⟨plantedSpin (mulSystem n_p n_q N) σ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [eval_compilePinnedIsing_eq_zero_iff]
      refine ⟨?_, fun β ↦ by simp⟩
      have hsat : (mulSystem n_p n_q N).Satisfies σ := by
        rw [← hab]
        exact plantedAssignment_satisfies_mulSystem ha hb
      simpa [plantedSpin_inl] using hsat
    · simp only [plantedSpin_inl, Equiv.symm_apply_apply, σ, plantedAssignment_pBit,
        plantedAssignment_qBit, bitsToNat_natToBits ha, bitsToNat_natToBits hb]

/-- **Twofold Ising Ground-State Degeneracy for Symmetric Distinct Primes** (Sec. 5.2,
lines 727–731): for distinct `d`-bit primes `p ≠ q`, the compiled Ising Hamiltonian has
exact ground-state degeneracy `2`. -/
theorem ising_groundStates_card_symm_primes {d p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hp_lo : 2 ^ (d - 1) ≤ p) (hp_hi : p < 2 ^ d)
    (hq_lo : 2 ^ (d - 1) ≤ q) (hq_hi : q < 2 ^ d) :
    (Finset.univ.filter fun s :
        IsingSpin (MulVar d d) (mulSystem d d (p * q)).xorClauses.length → ℤˣ ↦
        (compilePinnedIsing (mulSystem d d (p * q))).eval s = 0).card = 2 := by
  rw [ising_groundStates_card_eq_factorizations (mul_lt_two_pow_mul hp_hi hq_hi)]
  have hset :
      (Finset.univ : Finset (Fin (2 ^ d) × Fin (2 ^ d))).filter
        (fun ab ↦ ab.1.val * ab.2.val = p * q) =
      {(⟨p, hp_hi⟩, ⟨q, hq_hi⟩), (⟨q, hq_hi⟩, ⟨p, hp_hi⟩)} := by
    ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, Fin.mk.injEq]
    constructor
    · intro hab
      rcases prime_factorizations_in_box hp hq hp_lo hp_hi hq_lo hq_hi ha hb hab with
        ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩)
      · rw [ha_eq, hb_eq]
      · rw [ha_eq, hb_eq, mul_comm]
  rw [hset, Finset.card_pair]
  intro heq
  simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
  exact hne heq.1

/-- **Unique Ising Ground State for Asymmetric Primes** (Sec. 5.2, lines 731–733): for primes
`p, q` with unequal exact bit-lengths `n_p ≠ n_q`, the compiled Ising Hamiltonian has a unique
ground state. -/
theorem ising_groundStates_card_asymm_primes {n_p n_q p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : n_p ≠ n_q)
    (hp_lo : 2 ^ (n_p - 1) ≤ p) (hp_hi : p < 2 ^ n_p)
    (hq_lo : 2 ^ (n_q - 1) ≤ q) (hq_hi : q < 2 ^ n_q) :
    (Finset.univ.filter fun s :
        IsingSpin (MulVar n_p n_q) (mulSystem n_p n_q (p * q)).xorClauses.length → ℤˣ ↦
        (compilePinnedIsing (mulSystem n_p n_q (p * q))).eval s = 0).card = 1 := by
  rw [ising_groundStates_card_eq_factorizations (mul_lt_two_pow_mul hp_hi hq_hi)]
  have hset :
      (Finset.univ : Finset (Fin (2 ^ n_p) × Fin (2 ^ n_q))).filter
        (fun ab ↦ ab.1.val * ab.2.val = p * q) =
      {(⟨p, hp_hi⟩, ⟨q, hq_hi⟩)} := by
    ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq,
      Fin.mk.injEq]
    constructor
    · intro hab
      rcases prime_factorizations_in_box hp hq hp_lo hp_hi hq_lo hq_hi ha hb hab with
        ⟨rfl, rfl⟩ | ⟨heq_n, _, _⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd heq_n hne
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [hset, Finset.card_singleton]

/-- **Unique Ising Ground State for a Prime Square** (`p = q`): when `N = p^2` with `p` a `d`-bit
prime, the compiled Ising Hamiltonian has a unique ground state. -/
theorem ising_groundStates_card_sq_prime {d p : ℕ} (hp : p.Prime)
    (hp_lo : 2 ^ (d - 1) ≤ p) (hp_hi : p < 2 ^ d) :
    (Finset.univ.filter fun s :
        IsingSpin (MulVar d d) (mulSystem d d (p * p)).xorClauses.length → ℤˣ ↦
        (compilePinnedIsing (mulSystem d d (p * p))).eval s = 0).card = 1 := by
  rw [ising_groundStates_card_eq_factorizations (mul_lt_two_pow_mul hp_hi hp_hi)]
  have hset :
      (Finset.univ : Finset (Fin (2 ^ d) × Fin (2 ^ d))).filter
        (fun ab ↦ ab.1.val * ab.2.val = p * p) =
      {(⟨p, hp_hi⟩, ⟨p, hp_hi⟩)} := by
    ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq,
      Fin.mk.injEq]
    constructor
    · intro hab
      rcases prime_factorizations_in_box hp hp hp_lo hp_hi hp_lo hp_hi ha hb hab with
        ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [hset, Finset.card_singleton]

/-- Exact spectral gap `Δ = 2` for `compileIsing (mulSystem d d N)` for every `d ≥ 2`: every
non-ground state has energy `≥ 2`, and flipping the sole output sum variable in column `1` yields
energy exactly `2`. -/
theorem ising_spectral_gap_exact {d N : ℕ} (hd : 2 ≤ d) :
    (∀ s, (compileIsing (mulSystem d d N)).eval s ≠ 0 →
      2 ≤ (compileIsing (mulSystem d d N)).eval s) ∧
    ∃ s, (compileIsing (mulSystem d d N)).eval s = 2 := by
  constructor
  · intro s hne
    have h := eval_compileIsing_ge_two_mul_violated (mulSystem d d N) s
    by_contra hlt
    push Not at hlt
    have h0a : violatedAndCount (mulSystem d d N) s = 0 := by omega
    have h0x : violatedXorCount (mulSystem d d N) s = 0 := by omega
    apply hne
    rw [eval_compileIsing_eq_zero_iff, ConstraintSystem.satisfiesClauses_iff]
    unfold violatedAndCount at h0a
    unfold violatedXorCount at h0x
    rw [List.countP_eq_zero] at h0a h0x
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro cl hcl
      have := h0a cl hcl
      simp only [ne_eq, decide_eq_true_eq, not_not] at this
      exact (AndClause.satisfies_iff _ _).mpr ((andGadget_eq_zero_iff _ _ _).mp this)
    · intro cl hcl
      rcases List.getElem_of_mem hcl with ⟨i, hi, rfl⟩
      have := h0x ⟨i, hi⟩ (List.mem_finRange _)
      simp only [ne_eq, decide_eq_true_eq, not_not] at this
      exact (XorClause.satisfies_iff _ _).mpr ((xorGadget_eq_zero_iff _ _ _ _).mp this).1
    · intro β
      have := h0x β (List.mem_finRange _)
      simp only [ne_eq, decide_eq_true_eq, not_not] at this
      exact ((xorGadget_eq_zero_iff _ _ _ _).mp this).2
  · let k1 : Fin (d * d) := ⟨1, by nlinarith⟩
    have hc1 : columnContractions d d 1 = 1 := by
      rw [columnContractions_eq_sub_one, columnPop_asc (by omega)]
    let t0 : Fin (columnContractions d d k1.val) := ⟨0, by simp [k1, hc1]⟩
    let v0 : MulVar d d := .sumVar k1 t0
    let σ0 : MulVar d d → Bool := plantedAssignment (fun _ ↦ false) (fun _ ↦ false)
    let s0 : IsingSpin (MulVar d d) (mulSystem d d N).xorClauses.length → ℤˣ :=
      plantedSpin (mulSystem d d N) σ0
    let s1 : IsingSpin (MulVar d d) (mulSystem d d N).xorClauses.length → ℤˣ :=
      fun x ↦ if x = Sum.inl v0 then -(s0 x) else s0 x
    refine ⟨s1, ?_⟩
    have hv0_not_entry : ∀ k : Fin (d * d), v0 ∉ colEntries d d k := by
      intro k hv
      rcases mem_colEntries_is_pp_or_carry hv with ⟨_, _, h, _⟩ | ⟨_, _, h⟩ <;>
        (dsimp only [v0] at h; cases h)
    have hv0_not_wire : ∀ (k : Fin (d * d)) (t : Fin (columnContractions d d k.val)),
        colWire d d k t.val (le_of_lt t.isLt) ≠ v0 := by
      intro k ⟨tv, htv⟩ h
      cases tv with
      | zero =>
        rw [colWire_zero] at h
        exact hv0_not_entry k (h ▸ List.getElem_mem _)
      | succ tv' =>
        rw [colWire_succ] at h
        have hk : k = k1 := (MulVar.sumVar.inj h).1
        subst hk
        have hlt : tv' + 1 < columnContractions d d 1 := htv
        omega
    have hv0_not_in : ∀ (k : Fin (d * d)) (t : Fin (columnContractions d d k.val)),
        colStepInput d d k t ≠ v0 :=
      fun k t h ↦ hv0_not_entry k (h ▸ colStepInput_mem_colEntries d d k t)
    have hsat0 : (mulSystem d d N).SatisfiesClauses σ0 :=
      plantedAssignment_satisfiesClauses _ _
    rw [ConstraintSystem.satisfiesClauses_iff] at hsat0
    have hand_zero : ∀ cl ∈ (mulSystem d d N).andClauses,
        andGadget (s1 (Sum.inl cl.a)) (s1 (Sum.inl cl.b)) (s1 (Sum.inl cl.c)) = 0 := by
      intro cl hcl
      have hne : cl.a ≠ v0 ∧ cl.b ≠ v0 ∧ cl.c ≠ v0 := by
        rw [mulSystem_andClauses] at hcl
        rcases List.mem_append.mp hcl with hpp | hcar
        · rcases (mem_ppAndClauses_iff d d cl).mp hpp with ⟨i, j, rfl⟩
          refine ⟨?_, ?_, ?_⟩ <;> (intro h; dsimp only [v0] at h; cases h)
        · rcases (mem_carryAndClauses_iff d d cl).mp hcar with ⟨k, t, rfl⟩
          exact ⟨hv0_not_wire k t, hv0_not_in k t, fun h ↦ by dsimp only [v0] at h; cases h⟩
      have hs : s1 (Sum.inl cl.a) = s0 (Sum.inl cl.a) ∧
          s1 (Sum.inl cl.b) = s0 (Sum.inl cl.b) ∧
          s1 (Sum.inl cl.c) = s0 (Sum.inl cl.c) := by
        simp [s1, hne.1, hne.2.1, hne.2.2]
      rw [hs.1, hs.2.1, hs.2.2, andGadget_eq_zero_iff]
      simpa [s0, plantedSpin_inl] using (AndClause.satisfies_iff _ _).mp (hsat0.1 cl hcl)
    have hcl0_mem : ∃ β0 : Fin (mulSystem d d N).xorClauses.length,
        ((mulSystem d d N).xorClauses[β0.val]'β0.isLt).c = v0 := by
      rcases List.getElem_of_mem (mem_xorClauses_sum d d N k1 t0) with ⟨idx, hidx, hEq⟩
      exact ⟨⟨idx, hidx⟩, congrArg XorClause.c hEq⟩
    rcases hcl0_mem with ⟨β0, hβ0⟩
    have hxor_nodup : ((mulSystem d d N).xorClauses.map XorClause.c).Nodup := by
      rw [mulSystem_xorClauses]
      exact nodup_sumXorClauses_c d d
    have hxor_val : ∀ β : Fin (mulSystem d d N).xorClauses.length,
        let cl := (mulSystem d d N).xorClauses[β.val]'β.isLt
        xorGadget (s1 (Sum.inl cl.a)) (s1 (Sum.inl cl.b)) (s1 (Sum.inl cl.c)) (s1 (Sum.inr β)) =
          if β = β0 then 2 else 0 := by
      intro β
      set cl := (mulSystem d d N).xorClauses[β.val]'β.isLt with hcl_def
      have hcl_mem : cl ∈ (mulSystem d d N).xorClauses := List.getElem_mem β.isLt
      have hab_ne : cl.a ≠ v0 ∧ cl.b ≠ v0 := by
        rw [mulSystem_xorClauses] at hcl_mem
        rcases (mem_sumXorClauses_iff d d cl).mp hcl_mem with ⟨k, t, hEq⟩
        rw [hEq]
        exact ⟨hv0_not_wire k t, hv0_not_in k t⟩
      have hsa : s1 (Sum.inl cl.a) = s0 (Sum.inl cl.a) := by simp [s1, hab_ne.1]
      have hsb : s1 (Sum.inl cl.b) = s0 (Sum.inl cl.b) := by simp [s1, hab_ne.2]
      have hsaux : s1 (Sum.inr β) = s0 (Sum.inr β) := by simp [s1]
      by_cases hβ : β = β0
      · subst hβ
        simp only [↓reduceIte]
        have hcl_c : cl.c = v0 := by rw [hcl_def]; exact hβ0
        have hsc : s1 (Sum.inl cl.c) = -(s0 (Sum.inl cl.c)) := by simp [s1, hcl_c]
        rw [hsa, hsb, hsc, hsaux]
        have hsat_cl := (XorClause.satisfies_iff _ _).mp (hsat0.2 cl (List.getElem_mem β.isLt))
        have h00 : s0 (Sum.inl cl.c) = boolToSpin (xor (σ0 cl.a) (σ0 cl.b)) := by
          simp [s0, plantedSpin_inl, hsat_cl]
        have ha0 : s0 (Sum.inl cl.a) = boolToSpin (σ0 cl.a) := plantedSpin_inl _ _ _
        have hb0 : s0 (Sum.inl cl.b) = boolToSpin (σ0 cl.b) := plantedSpin_inl _ _ _
        have haux0 : s0 (Sum.inr β) =
            xorAuxPlanted (boolToSpin (σ0 cl.a)) (boolToSpin (σ0 cl.b)) := plantedSpin_inr _ _ _
        rw [ha0, hb0, h00, haux0]
        exact xorGadget_flip_output (σ0 cl.a) (σ0 cl.b)
      · simp only [hβ, ↓reduceIte]
        have hc_ne : cl.c ≠ v0 := by
          intro hEq
          have h1 : ((mulSystem d d N).xorClauses.map XorClause.c)[β.val]'(by simp) =
              ((mulSystem d d N).xorClauses.map XorClause.c)[β0.val]'(by simp) := by
            simp only [List.getElem_map]
            rw [← hcl_def, hEq, hβ0]
          have hidx := (List.Nodup.getElem_inj_iff hxor_nodup).mp h1
          exact hβ (Fin.ext hidx)
        have hsc : s1 (Sum.inl cl.c) = s0 (Sum.inl cl.c) := by simp [s1, hc_ne]
        rw [hsa, hsb, hsc, hsaux, xorGadget_eq_zero_iff]
        exact ⟨by simpa [s0, plantedSpin_inl] using
            (XorClause.satisfies_iff _ _).mp (hsat0.2 cl (List.getElem_mem β.isLt)),
          by simp [s0, plantedSpin_inl, plantedSpin_inr, hcl_def]⟩
    rw [eval_compileIsing_eq_gadgetSum]
    have hsum_and : ((mulSystem d d N).andClauses.map fun cl ↦
        andGadget (s1 (Sum.inl cl.a)) (s1 (Sum.inl cl.b)) (s1 (Sum.inl cl.c))).sum = 0 := by
      have h : ((mulSystem d d N).andClauses.map fun cl ↦
          andGadget (s1 (Sum.inl cl.a)) (s1 (Sum.inl cl.b)) (s1 (Sum.inl cl.c))) =
          List.replicate (mulSystem d d N).andClauses.length 0 := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.getElem_map, List.getElem_replicate]
          exact hand_zero _ (List.getElem_mem _)
      rw [h, List.sum_replicate, smul_zero]
    rw [hsum_and, zero_add]
    have hmap : ((List.finRange (mulSystem d d N).xorClauses.length).map fun β ↦
        let cl := (mulSystem d d N).xorClauses[β.val]'β.isLt
        xorGadget (s1 (Sum.inl cl.a)) (s1 (Sum.inl cl.b)) (s1 (Sum.inl cl.c))
          (s1 (Sum.inr β))) =
        (List.finRange (mulSystem d d N).xorClauses.length).map
          (fun β ↦ if β = β0 then (2 : ℤ) else 0) :=
      List.map_congr_left fun β _ ↦ hxor_val β
    rw [hmap, sum_int_map_finRange, Finset.sum_ite_eq']
    simp

/-! ### Ising size scaling (Eqs. (25)–(26)) and interaction-graph structure (Sec. 5.4) -/

/-- Exact spin count of the compiled Ising model for `mulSystem d d N` (Eq. (26),
`eq:spin_count`): `n_spins = 2d + d^2 + 3 C(d) = preRedIsingSpins d`. -/
theorem card_isingSpin_mulSystem_symm (d N : ℕ) :
    Fintype.card (IsingSpin (MulVar d d) (mulSystem d d N).xorClauses.length) =
      preRedIsingSpins d := by
  rw [Fintype.card_sum, Fintype.card_fin, card_mulVar_symm,
    (mulSystem_symm_counts d N).2.1, preRedIsingSpins_eq_sum]

/-- Coupling upper bound for any constraint system (Eq. (25), `eq:coupling_count`):
`|{J_{ij} ≠ 0}| ≤ 3 |A| + 6 |X|`. -/
theorem edgeCard_compileIsing_le {V : Type*} [Fintype V] [DecidableEq V]
    (sys : ConstraintSystem V) :
    (compileIsing sys).interactionGraph.edgeFinset.card ≤
      3 * sys.andClauses.length + 6 * sys.xorClauses.length := by
  unfold compileIsing
  refine (IsingHamiltonian.edgeCard_add_le _ _).trans ?_
  let ι := IsingSpin V sys.xorClauses.length
  have h1 := IsingHamiltonian.edgeCard_list_sum_le
    (sys.andClauses.map fun cl ↦
      (andGadgetHamiltonian (Sum.inl cl.a) (Sum.inl cl.b) (Sum.inl cl.c) : IsingHamiltonian ι))
  have h2 := IsingHamiltonian.edgeCard_list_sum_le
    ((List.finRange sys.xorClauses.length).map fun β ↦
      let cl := sys.xorClauses[β.val]'β.isLt
      (xorGadgetHamiltonian (Sum.inl cl.a) (Sum.inl cl.b) (Sum.inl cl.c) (Sum.inr β) :
        IsingHamiltonian ι))
  have hb1 : ∀ (l : List (AndClause V)),
      (l.map fun cl ↦
        (andGadgetHamiltonian (Sum.inl cl.a) (Sum.inl cl.b) (Sum.inl cl.c) :
          IsingHamiltonian ι).interactionGraph.edgeFinset.card).sum ≤
        3 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons cl cls ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hcl := edgeCard_andGadgetHamiltonian_le (ι := ι)
        (Sum.inl cl.a) (Sum.inl cl.b) (Sum.inl cl.c)
      omega
  have hb2 : ∀ (l : List (Fin sys.xorClauses.length)),
      (l.map fun β ↦
        (xorGadgetHamiltonian
          (Sum.inl (sys.xorClauses[β.val]'β.isLt).a)
          (Sum.inl (sys.xorClauses[β.val]'β.isLt).b)
          (Sum.inl (sys.xorClauses[β.val]'β.isLt).c) (Sum.inr β) :
          IsingHamiltonian ι).interactionGraph.edgeFinset.card).sum ≤
        6 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons β βs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hcl := edgeCard_xorGadgetHamiltonian_le (ι := ι)
        (Sum.inl (sys.xorClauses[β.val]'β.isLt).a)
        (Sum.inl (sys.xorClauses[β.val]'β.isLt).b)
        (Sum.inl (sys.xorClauses[β.val]'β.isLt).c) (Sum.inr β)
      omega
  rw [List.map_map] at h1 h2
  simp only [Function.comp_def] at h1 h2
  have h1' := h1.trans (hb1 sys.andClauses)
  have h2' := h2.trans (hb2 (List.finRange sys.xorClauses.length))
  rw [List.length_finRange] at h2'
  exact Nat.add_le_add h1' h2'

/-- Exact Eq. (25) (`eq:coupling_count`) bound on the actual compiled multiplication interaction
graph: `|{J_{ij} ≠ 0}| ≤ 3d^2 + 9 C(d) = preRedRawIsingCouplings d`. -/
theorem edgeCard_compileIsing_mulSystem_symm_le (d N : ℕ) :
    (compileIsing (mulSystem d d N)).interactionGraph.edgeFinset.card ≤
      preRedRawIsingCouplings d := by
  refine (edgeCard_compileIsing_le (mulSystem d d N)).trans_eq ?_
  rw [(mulSystem_symm_counts d N).1, (mulSystem_symm_counts d N).2.1,
    ← preRedRawIsingCouplings_eq_sum]

/-- Pinning terms add zero couplings, so `compilePinnedIsing` satisfies the identical coupling
upper bound. -/
theorem edgeCard_compilePinnedIsing_mulSystem_symm_le (d N : ℕ) :
    (compilePinnedIsing (mulSystem d d N)).interactionGraph.edgeFinset.card ≤
      preRedRawIsingCouplings d := by
  unfold compilePinnedIsing
  refine (IsingHamiltonian.edgeCard_add_le _ _).trans ?_
  let ι := IsingSpin (MulVar d d) (mulSystem d d N).xorClauses.length
  have hpins : ((mulSystem d d N).pins.map fun pin ↦
      (pinGadgetHamiltonian (Sum.inl pin.v) pin.val :
        IsingHamiltonian ι)).sum.interactionGraph.edgeFinset.card = 0 := by
    have h := IsingHamiltonian.edgeCard_list_sum_le
      ((mulSystem d d N).pins.map fun pin ↦
        (pinGadgetHamiltonian (Sum.inl pin.v) pin.val : IsingHamiltonian ι))
    rw [List.map_map] at h
    simp only [Function.comp_def] at h
    have h0 : ((mulSystem d d N).pins.map fun pin ↦
        (pinGadgetHamiltonian (Sum.inl pin.v) pin.val :
          IsingHamiltonian ι).interactionGraph.edgeFinset.card) =
        List.replicate (mulSystem d d N).pins.length 0 := by
      apply List.ext_getElem
      · simp
      · intro i _ _
        simp only [List.getElem_map, List.getElem_replicate]
        exact edgeCard_pinGadgetHamiltonian_eq_zero _ _
    rw [h0, List.sum_replicate, smul_zero] at h
    exact Nat.eq_zero_of_le_zero h
  rw [hpins, add_zero]
  exact edgeCard_compileIsing_mulSystem_symm_le d N

/-- Exact neighborhood of an XOR auxiliary spin `Sum.inr β` in a non-degenerate compiled system:
`{Sum.inl cl.a, Sum.inl cl.b, Sum.inl cl.c}`. -/
theorem neighborFinset_xorAux {V : Type*} [Fintype V] [DecidableEq V]
    {sys : ConstraintSystem V} (hnd : sys.NonDegenerate) (β : Fin sys.xorClauses.length) :
    (compileIsing sys).interactionGraph.neighborFinset (Sum.inr β) =
      let cl := sys.xorClauses[β.val]'β.isLt
      {Sum.inl cl.a, Sum.inl cl.b, Sum.inl cl.c} := by
  rw [ConstraintSystem.nonDegenerate_iff] at hnd
  set cl := sys.xorClauses[β.val]'β.isLt with hcl_def
  have hdist := hnd.2 cl (List.getElem_mem β.isLt)
  ext x
  rw [SimpleGraph.mem_neighborFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hne_inl : ∀ u v : V, s(Sum.inr β, x) ≠ s(Sum.inl u, Sum.inl v) := by
    intro u v heq; rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  have hc_val : (compileIsing sys).coupling s(Sum.inr β, x) =
      (xorGadgetHamiltonian (Sum.inl cl.a) (Sum.inl cl.b) (Sum.inl cl.c) (Sum.inr β) :
        IsingHamiltonian (IsingSpin V sys.xorClauses.length)).coupling s(Sum.inr β, x) := by
    unfold compileIsing
    rw [IsingHamiltonian.coupling_add, IsingHamiltonian.coupling_list_sum,
      IsingHamiltonian.coupling_list_sum, List.map_map, List.map_map]
    simp only [Function.comp_def]
    have hA : (sys.andClauses.map fun c ↦
        (andGadgetHamiltonian (Sum.inl c.a) (Sum.inl c.b) (Sum.inl c.c) :
          IsingHamiltonian (IsingSpin V sys.xorClauses.length)).coupling s(Sum.inr β, x)) =
        List.replicate sys.andClauses.length 0 := by
      apply List.ext_getElem
      · simp
      · intro i _ _
        simp only [List.getElem_map, List.getElem_replicate]
        exact coupling_andGadgetHamiltonian_eq_zero (hne_inl _ _) (hne_inl _ _) (hne_inl _ _)
    rw [hA, List.sum_replicate, smul_zero, zero_add]
    have hmap : ((List.finRange sys.xorClauses.length).map fun γ ↦
        (xorGadgetHamiltonian (Sum.inl (sys.xorClauses[γ.val]'γ.isLt).a)
          (Sum.inl (sys.xorClauses[γ.val]'γ.isLt).b)
          (Sum.inl (sys.xorClauses[γ.val]'γ.isLt).c) (Sum.inr γ) :
          IsingHamiltonian (IsingSpin V sys.xorClauses.length)).coupling s(Sum.inr β, x)) =
        (List.finRange sys.xorClauses.length).map fun γ ↦
          if γ = β then
            (xorGadgetHamiltonian (Sum.inl cl.a) (Sum.inl cl.b) (Sum.inl cl.c) (Sum.inr β) :
              IsingHamiltonian (IsingSpin V sys.xorClauses.length)).coupling s(Sum.inr β, x)
          else 0 := by
      refine List.map_congr_left fun γ _ ↦ ?_
      by_cases hγ : γ = β
      · subst hγ; simp [hcl_def]
      · simp only [hγ, ↓reduceIte]
        have hne_aux : ∀ u : V, s(Sum.inr β, x) ≠ s(Sum.inl u, Sum.inr γ) := by
          intro u heq
          rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
          · cases h
          · exact hγ (Sum.inr.inj h).symm
        exact coupling_xorGadgetHamiltonian_eq_zero (hne_inl _ _) (hne_inl _ _) (hne_inl _ _)
          (hne_aux _) (hne_aux _) (hne_aux _)
    rw [hmap, sum_int_map_finRange, Finset.sum_ite_eq']
    simp
  rw [IsingHamiltonian.interactionGraph_adj, hc_val,
    coupling_xorGadgetHamiltonian_aux (by simp [hdist.1]) (by simp [hdist.2.1])
      (by simp [hdist.2.2]) (by simp) (by simp) (by simp)]
  by_cases ha : x = Sum.inl cl.a
  · subst ha; simp
  · by_cases hb : x = Sum.inl cl.b
    · subst hb; simp [ha]
    · by_cases hc : x = Sum.inl cl.c
      · subst hc; simp [ha, hb]
      · simp [ha, hb, hc]

/-- Every XOR auxiliary spin `Sum.inr β` in a non-degenerate compiled system has degree exactly `3`
in the interaction graph (coupled exclusively to the three spins `a, b, c` of its XOR clause). -/
theorem degree_xorAux_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    {sys : ConstraintSystem V} (hnd : sys.NonDegenerate) (β : Fin sys.xorClauses.length) :
    (compileIsing sys).interactionGraph.degree (Sum.inr β) = 3 := by
  have hdist := ((ConstraintSystem.nonDegenerate_iff _).mp hnd).2
    (sys.xorClauses[β.val]'β.isLt) (List.getElem_mem β.isLt)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_xorAux hnd β]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hdist.2.2]
  · simp [hdist.1, hdist.2.1]

/-- Lower bound on merged distinct couplings for any non-degenerate compiled system:
`|{J_{ij} ≠ 0}| ≥ 3 |X|`, because the `3` incident couplings of distinct XOR auxiliary spins are
pairwise disjoint. -/
theorem three_mul_xorClauses_le_edgeCard_compileIsing {V : Type*} [Fintype V] [DecidableEq V]
    {sys : ConstraintSystem V} (hnd : sys.NonDegenerate) :
    3 * sys.xorClauses.length ≤ (compileIsing sys).interactionGraph.edgeFinset.card := by
  let G := (compileIsing sys).interactionGraph
  let E : Fin sys.xorClauses.length → Finset (Sym2 (IsingSpin V sys.xorClauses.length)) :=
    fun β ↦ (G.neighborFinset (Sum.inr β)).image (fun x ↦ s(Sum.inr β, x))
  have hsub : Finset.univ.biUnion E ⊆ G.edgeFinset := by
    intro e he
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, E, Finset.mem_image,
      SimpleGraph.mem_neighborFinset] at he
    rcases he with ⟨β, x, hadj, rfl⟩
    exact SimpleGraph.mem_edgeFinset.mpr hadj
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin sys.xorClauses.length)) E := by
    intro β₁ _ β₂ _ hne
    change Disjoint (E β₁) (E β₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [E, Finset.mem_image] at he₁ he₂
    rcases he₁ with ⟨x₁, hx₁, rfl⟩
    rcases he₂ with ⟨x₂, hx₂, heq⟩
    rw [neighborFinset_xorAux hnd β₁] at hx₁
    rw [neighborFinset_xorAux hnd β₂] at hx₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne (Sum.inr.inj h1).symm
    · rcases hx₁ with rfl | rfl | rfl <;> cases h1
  have hcardE : ∀ β, (E β).card = 3 := by
    intro β
    have hinj : Function.Injective (fun x : IsingSpin V sys.xorClauses.length ↦ s(Sum.inr β, x)) :=
      fun x y h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact h2
        · exact h2.trans h1
    rw [Finset.card_image_of_injective _ hinj, SimpleGraph.card_neighborFinset_eq_degree]
    exact degree_xorAux_eq_three hnd β
  calc 3 * sys.xorClauses.length
      = ∑ _β : Fin sys.xorClauses.length, 3 := by simp [mul_comm]
    _ = ∑ β : Fin sys.xorClauses.length, (E β).card := by
        refine Finset.sum_congr rfl fun β _ ↦ (hcardE β).symm
    _ = (Finset.univ.biUnion E).card := (Finset.card_biUnion hdisj).symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card hsub

/-- Exact `Θ(d^4)` sandwich on merged distinct couplings of `compileIsing (mulSystem d d N)`
(Sec. 5.3, lines 750–751): `3 C(d) ≤ |{J_{ij} ≠ 0}| ≤ 3 d^2 + 9 C(d)`, with lower bound
`~ (3/2) d^4` and upper bound `~ (9/2) d^4`. -/
theorem three_mul_contractions_le_edgeCard_compileIsing (d N : ℕ) :
    3 * totalContractions d d ≤
      (compileIsing (mulSystem d d N)).interactionGraph.edgeFinset.card := by
  refine le_trans ?_ (three_mul_xorClauses_le_edgeCard_compileIsing (mulSystem_nonDegenerate d d N))
  rw [(mulSystem_symm_counts d N).2.1, preRedXorClauses_eq_totalContractions]

/-- Column index of a non-input multiplication-circuit variable (`pp i j` has column `i + j`;
`sumVar k t` and `carryVar k t` originate in column `k`). -/
def mulVarCol {n_p n_q : ℕ} : MulVar n_p n_q → Option ℕ
  | .pBit _ => none
  | .qBit _ => none
  | .pp i j => some (i.val + j.val)
  | .sumVar k _ => some k.val
  | .carryVar k _ => some k.val

/-- **Pre-reduction column-locality (Sec. 5.4)**: every edge of the compiled pre-reduction
interaction graph between two non-input physical spins connects variables whose column indices
differ by at most `1` (inter-column edges arise exclusively from carry promotion). -/
theorem mulSystem_interaction_col_locality {n_p n_q N : ℕ} {u v : MulVar n_p n_q} {cu cv : ℕ}
    (hu : mulVarCol u = some cu) (hv : mulVarCol v = some cv)
    (hadj : (compileIsing (mulSystem n_p n_q N)).interactionGraph.Adj (Sum.inl u) (Sum.inl v)) :
    cu ≤ cv + 1 ∧ cv ≤ cu + 1 := by
  have hedge : s(Sum.inl u, Sum.inl v) ∈
      (compileIsing (mulSystem n_p n_q N)).interactionGraph.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr hadj
  have hcol_entry : ∀ (k : Fin (n_p * n_q)) (w : MulVar n_p n_q),
      w ∈ colEntries n_p n_q k →
        ∃ cw, mulVarCol w = some cw ∧ (cw = k.val ∨ cw + 1 = k.val) := by
    intro k w hw
    rcases mem_colEntries_is_pp_or_carry hw with ⟨i, j, rfl, hij⟩ | ⟨hk, _, rfl⟩
    · exact ⟨i.val + j.val, rfl, Or.inl hij⟩
    · exact ⟨k.val - 1, rfl, Or.inr (by omega)⟩
  have hcol_wire : ∀ (k : Fin (n_p * n_q)) (t : Fin (columnContractions n_p n_q k.val)),
      ∃ cw, mulVarCol (colWire n_p n_q k t.val (le_of_lt t.isLt)) = some cw ∧
        (cw = k.val ∨ cw + 1 = k.val) := by
    intro k ⟨tv, htv⟩
    cases tv with
    | zero => rw [colWire_zero]; exact hcol_entry k _ (List.getElem_mem _)
    | succ tv' => rw [colWire_succ]; exact ⟨k.val, rfl, Or.inl rfl⟩
  let ι := IsingSpin (MulVar n_p n_q) (mulSystem n_p n_q N).xorClauses.length
  have hpair_mem : ∀ (a b c : MulVar n_p n_q),
      s((Sum.inl u : ι), Sum.inl v) ∈
        (andGadgetHamiltonian (Sum.inl a : ι) (Sum.inl b) (Sum.inl c)).interactionGraph.edgeFinset →
      (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c) := by
    intro a b c hm
    rw [IsingHamiltonian.mem_edgeFinset_interactionGraph] at hm
    by_contra hnot
    have hne : ∀ x y : MulVar n_p n_q,
        (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
        s((Sum.inl u : ι), Sum.inl v) ≠ s(Sum.inl x, Sum.inl y) := by
      intro x y hx hy heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases Sum.inl.inj h1; cases Sum.inl.inj h2; exact hnot ⟨hx, hy⟩
      · cases Sum.inl.inj h1; cases Sum.inl.inj h2; exact hnot ⟨hy, hx⟩
    exact hm.2 (coupling_andGadgetHamiltonian_eq_zero
      (hne a b (Or.inl rfl) (Or.inr (Or.inl rfl)))
      (hne a c (Or.inl rfl) (Or.inr (Or.inr rfl)))
      (hne b c (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))))
  have hpair_xor : ∀ (a b c : MulVar n_p n_q) (β : Fin (mulSystem n_p n_q N).xorClauses.length),
      s((Sum.inl u : ι), Sum.inl v) ∈
        (xorGadgetHamiltonian (Sum.inl a : ι) (Sum.inl b) (Sum.inl c)
          (Sum.inr β)).interactionGraph.edgeFinset →
      (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c) := by
    intro a b c β hm
    rw [IsingHamiltonian.mem_edgeFinset_interactionGraph] at hm
    by_contra hnot
    have hne : ∀ x y : MulVar n_p n_q,
        (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
        s((Sum.inl u : ι), Sum.inl v) ≠ s(Sum.inl x, Sum.inl y) := by
      intro x y hx hy heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · cases Sum.inl.inj h1; cases Sum.inl.inj h2; exact hnot ⟨hx, hy⟩
      · cases Sum.inl.inj h1; cases Sum.inl.inj h2; exact hnot ⟨hy, hx⟩
    have hne_aux : ∀ x : MulVar n_p n_q,
        s((Sum.inl u : ι), Sum.inl v) ≠ s(Sum.inl x, Sum.inr β) := by
      intro x heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · cases h2
      · cases h1
    exact hm.2 (coupling_xorGadgetHamiltonian_eq_zero
      (hne a b (Or.inl rfl) (Or.inr (Or.inl rfl)))
      (hne a c (Or.inl rfl) (Or.inr (Or.inr rfl)))
      (hne b c (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)))
      (hne_aux a) (hne_aux b) (hne_aux c))
  unfold compileIsing at hedge
  rcases Finset.mem_union.mp (IsingHamiltonian.edgeFinset_add_subset _ _ hedge) with hA | hX
  · rcases IsingHamiltonian.exists_mem_edgeFinset_of_mem_list_sum _ _ hA with ⟨H, hH, hmemH⟩
    rw [List.mem_map] at hH
    rcases hH with ⟨cl, hcl, rfl⟩
    have ⟨hu_cl, hv_cl⟩ := hpair_mem cl.a cl.b cl.c hmemH
    rw [mulSystem_andClauses] at hcl
    rcases List.mem_append.mp hcl with hpp | hcar
    · rcases (mem_ppAndClauses_iff n_p n_q cl).mp hpp with ⟨i, j, rfl⟩
      rcases hu_cl with rfl | rfl | rfl
      · simp [mulVarCol] at hu
      · simp [mulVarCol] at hu
      · rcases hv_cl with rfl | rfl | rfl
        · simp [mulVarCol] at hv
        · simp [mulVarCol] at hv
        · exact absurd rfl hadj.ne
    · rcases (mem_carryAndClauses_iff n_p n_q cl).mp hcar with ⟨k, t, rfl⟩
      have ha_col := hcol_wire k t
      have hb_col := hcol_entry k _ (colStepInput_mem_colEntries n_p n_q k t)
      have hu_rng : cu = k.val ∨ cu + 1 = k.val := by
        rcases hu_cl with rfl | rfl | rfl
        · rcases ha_col with ⟨cw, hcw, hr⟩; rw [hcw] at hu; cases hu; exact hr
        · rcases hb_col with ⟨cw, hcw, hr⟩; rw [hcw] at hu; cases hu; exact hr
        · simp [mulVarCol] at hu; omega
      have hv_rng : cv = k.val ∨ cv + 1 = k.val := by
        rcases hv_cl with rfl | rfl | rfl
        · rcases ha_col with ⟨cw, hcw, hr⟩; rw [hcw] at hv; cases hv; exact hr
        · rcases hb_col with ⟨cw, hcw, hr⟩; rw [hcw] at hv; cases hv; exact hr
        · simp [mulVarCol] at hv; omega
      omega
  · rcases IsingHamiltonian.exists_mem_edgeFinset_of_mem_list_sum _ _ hX with ⟨H, hH, hmemH⟩
    rw [List.mem_map] at hH
    rcases hH with ⟨β, _, rfl⟩
    set cl := (mulSystem n_p n_q N).xorClauses[β.val]'β.isLt
    have hcl : cl ∈ (mulSystem n_p n_q N).xorClauses := List.getElem_mem β.isLt
    have ⟨hu_cl, hv_cl⟩ := hpair_xor cl.a cl.b cl.c β hmemH
    rw [mulSystem_xorClauses] at hcl
    rcases (mem_sumXorClauses_iff n_p n_q cl).mp hcl with ⟨k, t, hEq⟩
    rw [hEq] at hu_cl hv_cl
    have ha_col := hcol_wire k t
    have hb_col := hcol_entry k _ (colStepInput_mem_colEntries n_p n_q k t)
    have hu_rng : cu = k.val ∨ cu + 1 = k.val := by
      rcases hu_cl with rfl | rfl | rfl
      · rcases ha_col with ⟨cw, hcw, hr⟩; rw [hcw] at hu; cases hu; exact hr
      · rcases hb_col with ⟨cw, hcw, hr⟩; rw [hcw] at hu; cases hu; exact hr
      · simp [mulVarCol] at hu; omega
    have hv_rng : cv = k.val ∨ cv + 1 = k.val := by
      rcases hv_cl with rfl | rfl | rfl
      · rcases ha_col with ⟨cw, hcw, hr⟩; rw [hcw] at hv; cases hv; exact hr
      · rcases hb_col with ⟨cw, hcw, hr⟩; rw [hcw] at hv; cases hv; exact hr
      · simp [mulVarCol] at hv; omega
    omega

end Papers.arxiv_2604_09837
