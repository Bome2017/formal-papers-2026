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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Sym.Sym2

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ising Energy Gadgets and Quadratic Ising Hamiltonians

This module formalizes Section 5.1 (`subsec:gadgets`) and the general quadratic Ising Hamiltonian
carrier (Eq. (18), `eq:ising_H`) of Itay Hen, *"Planted-solution SAT and Ising benchmarks from
integer factorization"* (`arXiv:2604.09837`).

## Main definitions

- `Papers.arxiv_2604_09837.boolToSpin`: canonical bijection `Bool ≃ ℤˣ` (`s = 2b - 1`).
- `Papers.arxiv_2604_09837.andBoolPenalty`, `Papers.arxiv_2604_09837.andGadget`: AND Boolean
  penalty (Eq. (19)) and 3-spin quadratic Ising gadget (Eq. (20), gap `Δ_∧ = 4`).
- `Papers.arxiv_2604_09837.xorBoolPenalty`, `Papers.arxiv_2604_09837.xorAuxPlanted`,
  `Papers.arxiv_2604_09837.xorGadget`: XOR Boolean penalty (Eq. (21)), planted auxiliary
  (Eq. (23)), and 4-spin quadratic Ising gadget (Eq. (22), gap `Δ_⊕ = 2`).
- `Papers.arxiv_2604_09837.IsingHamiltonian`: quadratic Ising Hamiltonian `(E_0, h, J)` with
  `AddCommMonoid` coupling merging, evaluation (`eval`, `spinEnergy`), and `interactionGraph`.
- `Papers.arxiv_2604_09837.andGadgetHamiltonian`,
  `Papers.arxiv_2604_09837.xorGadgetHamiltonian`,
  `Papers.arxiv_2604_09837.pinGadgetHamiltonian`: elementary gadget Hamiltonians.

## Main results

- `andGadget_eq_four_mul_andBoolPenalty`, `andGadget_eq_zero_iff`, `andGadget_ge_four_of_ne_zero`.
- `xorGadget_eq_two_mul_sq`, `xorGadget_eq_zero_iff`, `xorGadget_ge_two_of_ne_zero`,
  `min_xorGadget_eq_two_mul_xorBoolPenalty`.
- `IsingHamiltonian.eval_eq_ordered_sum`, `IsingHamiltonian.edgeCard_list_sum_le`,
  `eval_andGadgetHamiltonian`, `eval_xorGadgetHamiltonian`, `eval_pinGadgetHamiltonian`,
  `edgeCard_andGadgetHamiltonian_le`, `edgeCard_xorGadgetHamiltonian_le`.
-/

public section

namespace Papers.arxiv_2604_09837

/-! ### Spin-Boolean equivalence (`s_i = 2 b_i - 1`) -/

/-- Canonical bijection between Booleans `{false, true}` and Ising spins `ℤˣ = {-1, +1}` via
`s = 2b - 1` (Sec. 5, line 576). -/
def boolToSpin : Bool ≃ ℤˣ where
  toFun b := if b then 1 else -1
  invFun s := decide (s = 1)
  left_inv b := by cases b <;> decide
  right_inv s := by rcases Int.units_eq_one_or s with rfl | rfl <;> decide

/-- Value of `boolToSpin true`. -/
@[simp] theorem boolToSpin_true : boolToSpin true = 1 := by
  unfold boolToSpin; rfl

/-- Value of `boolToSpin false`. -/
@[simp] theorem boolToSpin_false : boolToSpin false = -1 := by
  unfold boolToSpin; rfl

/-- Inverse evaluation `boolToSpin.symm 1 = true`. -/
@[simp] theorem boolToSpin_symm_one : boolToSpin.symm 1 = true := by
  unfold boolToSpin; decide

/-- Inverse evaluation `boolToSpin.symm (-1) = false`. -/
@[simp] theorem boolToSpin_symm_neg_one : boolToSpin.symm (-1) = false := by
  unfold boolToSpin; decide

/-- Explicit spin value of `boolToSpin b` as an integer: `2 b - 1`. -/
theorem coe_boolToSpin (b : Bool) : ((boolToSpin b : ℤˣ) : ℤ) = 2 * (b.toNat : ℤ) - 1 := by
  cases b <;> simp

/-- Inverse relation `1 + s = 2 b` (equivalently `b = (1 + s)/2`). -/
theorem one_add_coe_boolToSpin (b : Bool) : 1 + ((boolToSpin b : ℤˣ) : ℤ) = 2 * (b.toNat : ℤ) := by
  cases b <;> simp

/-- Spin-to-Boolean relation for arbitrary `s : ℤˣ`. -/
theorem two_mul_spinToBool (s : ℤˣ) : 2 * ((boolToSpin.symm s).toNat : ℤ) = 1 + (s : ℤ) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

/-- Every Ising spin satisfies `(s : ℤ) * (s : ℤ) = 1`. -/
theorem coe_spin_mul_self (s : ℤˣ) : (s : ℤ) * (s : ℤ) = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> decide

/-- Under the Ising mapping `s = 2b - 1`, XOR `c = a ⊕ b` becomes the cubic spin identity
`s_3 = -s_1 s_2` (Sec. 5.1, line 623). -/
theorem boolToSpin_xor (a b : Bool) :
    ((boolToSpin (xor a b) : ℤˣ) : ℤ) =
      -((boolToSpin a : ℤˣ) : ℤ) * ((boolToSpin b : ℤˣ) : ℤ) := by
  cases a <;> cases b <;> simp

/-! ### AND and XOR Boolean penalties and Ising gadgets (Eqs. (19)–(23), Table II) -/

/-- Non-negative quadratic Boolean penalty for `c = a ∧ b` (Eq. (19), `eq:and_bool_penalty`):
`P_∧(a, b, c) = ab - 2ac - 2bc + 3c`. -/
def andBoolPenalty (a b c : Bool) : ℤ :=
  (a.toNat : ℤ) * b.toNat - 2 * a.toNat * c.toNat - 2 * b.toNat * c.toNat + 3 * c.toNat

/-- Three-spin quadratic Ising gadget for `c = a ∧ b` (Eq. (20), `eq:and_gadget`):
`E_∧(s_1, s_2, s_3) = 3 - s_1 - s_2 + s_1 s_2 + 2 s_3 - 2 s_1 s_3 - 2 s_2 s_3`. -/
def andGadget (s₁ s₂ s₃ : ℤˣ) : ℤ :=
  3 - (s₁ : ℤ) - (s₂ : ℤ) + (s₁ : ℤ) * (s₂ : ℤ) +
    2 * (s₃ : ℤ) - 2 * (s₁ : ℤ) * (s₃ : ℤ) - 2 * (s₂ : ℤ) * (s₃ : ℤ)

/-- Formula expansion for `andGadget`. -/
theorem andGadget_eq (s₁ s₂ s₃ : ℤˣ) :
    andGadget s₁ s₂ s₃ =
      3 - (s₁ : ℤ) - (s₂ : ℤ) + (s₁ : ℤ) * (s₂ : ℤ) +
        2 * (s₃ : ℤ) - 2 * (s₁ : ℤ) * (s₃ : ℤ) - 2 * (s₂ : ℤ) * (s₃ : ℤ) := by
  unfold andGadget; rfl

/-- The preliminary signed penalty `ab - c` (line 599) vanishes iff `c = a ∧ b`, but is not
non-negative (`0 * 0 - 1 = -1`). -/
theorem andRawPenalty_properties :
    (∀ a b c : Bool, (a.toNat : ℤ) * b.toNat - c.toNat = 0 ↔ c = (a && b)) ∧
    ((false.toNat : ℤ) * false.toNat - true.toNat = -1) := by
  refine ⟨fun a b c ↦ ?_, rfl⟩
  cases a <;> cases b <;> cases c <;> decide

/-- Exact correspondence between Eq. (20) and Eq. (19):
`E_∧(2a - 1, 2b - 1, 2c - 1) = 4 P_∧(a, b, c)`. -/
theorem andGadget_eq_four_mul_andBoolPenalty (a b c : Bool) :
    andGadget (boolToSpin a) (boolToSpin b) (boolToSpin c) = 4 * andBoolPenalty a b c := by
  cases a <;> cases b <;> cases c <;> simp [andGadget, andBoolPenalty]

/-- Non-negativity of `andBoolPenalty`. -/
theorem andBoolPenalty_nonneg (a b c : Bool) : 0 ≤ andBoolPenalty a b c := by
  cases a <;> cases b <;> cases c <;> decide

/-- Exact zero locus of `andBoolPenalty`: vanishes iff `c = a ∧ b`. -/
theorem andBoolPenalty_eq_zero_iff (a b c : Bool) :
    andBoolPenalty a b c = 0 ↔ c = (a && b) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Exact violating values of `andBoolPenalty` (line 607): `1, 1, 1, 3`. -/
theorem andBoolPenalty_viol_values :
    andBoolPenalty false true true = 1 ∧
    andBoolPenalty true false true = 1 ∧
    andBoolPenalty true true false = 1 ∧
    andBoolPenalty false false true = 3 := by
  decide

/-- Non-negativity of the AND Ising gadget `E_∧`. -/
theorem andGadget_nonneg (s₁ s₂ s₃ : ℤˣ) : 0 ≤ andGadget s₁ s₂ s₃ := by
  rcases Int.units_eq_one_or s₁ with rfl | rfl <;>
  rcases Int.units_eq_one_or s₂ with rfl | rfl <;>
  rcases Int.units_eq_one_or s₃ with rfl | rfl <;> decide

/-- Exact zero locus of the AND Ising gadget `E_∧`: vanishes iff the corresponding Booleans
satisfy `c = a ∧ b`. -/
theorem andGadget_eq_zero_iff (s₁ s₂ s₃ : ℤˣ) :
    andGadget s₁ s₂ s₃ = 0 ↔
      boolToSpin.symm s₃ = (boolToSpin.symm s₁ && boolToSpin.symm s₂) := by
  rcases Int.units_eq_one_or s₁ with rfl | rfl <;>
  rcases Int.units_eq_one_or s₂ with rfl | rfl <;>
  rcases Int.units_eq_one_or s₃ with rfl | rfl <;> simp [andGadget]

/-- Spectral gap of the AND gadget (Table II, `Δ_∧ = 4`): every violating spin configuration has
energy at least `4`. -/
theorem andGadget_ge_four_of_ne_zero {s₁ s₂ s₃ : ℤˣ} (h : andGadget s₁ s₂ s₃ ≠ 0) :
    4 ≤ andGadget s₁ s₂ s₃ := by
  rcases Int.units_eq_one_or s₁ with rfl | rfl <;>
  rcases Int.units_eq_one_or s₂ with rfl | rfl <;>
  rcases Int.units_eq_one_or s₃ with rfl | rfl <;> simp_all [andGadget]

/-- Exact violating values of `andGadget` (line 616): `4, 4, 4, 12`. -/
theorem andGadget_viol_values :
    andGadget (-1) 1 1 = 4 ∧
    andGadget 1 (-1) 1 = 4 ∧
    andGadget 1 1 (-1) = 4 ∧
    andGadget (-1) (-1) 1 = 12 := by
  decide

/-- Cubic Boolean penalty for `c = a ⊕ b` (Eq. (21), `eq:xor_bool_penalty`):
`P_⊕(a, b, c) = a + b + c - 2ab - 2ac - 2bc + 4abc`. -/
def xorBoolPenalty (a b c : Bool) : ℤ :=
  (a.toNat : ℤ) + b.toNat + c.toNat - 2 * a.toNat * b.toNat -
    2 * a.toNat * c.toNat - 2 * b.toNat * c.toNat + 4 * a.toNat * b.toNat * c.toNat

/-- Planted auxiliary spin for an XOR gadget (Eq. (23), `eq:xor_aux_planted`):
`+1` if `s_1 = s_2 = +1`, and `-1` otherwise. -/
def xorAuxPlanted (s₁ s₂ : ℤˣ) : ℤˣ :=
  if s₁ = 1 ∧ s₂ = 1 then 1 else -1

/-- Four-spin quadratic Ising gadget for `c = a ⊕ b` with auxiliary spin `s_a` (Eq. (22),
`eq:xor_gadget`). -/
def xorGadget (s₁ s₂ s₃ sₐ : ℤˣ) : ℤ :=
  4 - (s₁ : ℤ) - (s₂ : ℤ) + (s₁ : ℤ) * (s₂ : ℤ) + (s₃ : ℤ) - (s₁ : ℤ) * (s₃ : ℤ) -
    (s₂ : ℤ) * (s₃ : ℤ) + 2 * (sₐ : ℤ) - 2 * (s₁ : ℤ) * (sₐ : ℤ) - 2 * (s₂ : ℤ) * (sₐ : ℤ) +
    2 * (s₃ : ℤ) * (sₐ : ℤ)

/-- Formula expansion for `xorGadget`. -/
theorem xorGadget_eq (s₁ s₂ s₃ sₐ : ℤˣ) :
    xorGadget s₁ s₂ s₃ sₐ =
      4 - (s₁ : ℤ) - (s₂ : ℤ) + (s₁ : ℤ) * (s₂ : ℤ) + (s₃ : ℤ) - (s₁ : ℤ) * (s₃ : ℤ) -
        (s₂ : ℤ) * (s₃ : ℤ) + 2 * (sₐ : ℤ) - 2 * (s₁ : ℤ) * (sₐ : ℤ) - 2 * (s₂ : ℤ) * (sₐ : ℤ) +
        2 * (s₃ : ℤ) * (sₐ : ℤ) := by
  unfold xorGadget; rfl

/-- `xorBoolPenalty` vanishes iff `c = a ⊕ b` and equals `1` on all four violating triples. -/
theorem xorBoolPenalty_spec (a b c : Bool) :
    (xorBoolPenalty a b c = 0 ↔ c = xor a b) ∧
    (c ≠ xor a b → xorBoolPenalty a b c = 1) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem neg_one_ne_one_units : (-1 : ℤˣ) ≠ 1 := by decide
private theorem one_ne_neg_one_units : (1 : ℤˣ) ≠ -1 := by decide

/-- In Boolean coordinates, `xorAuxPlanted` corresponds to `d★ = a ∧ b` (line 655). -/
theorem xorAuxPlanted_boolToSpin (a b : Bool) :
    xorAuxPlanted (boolToSpin a) (boolToSpin b) = boolToSpin (a && b) := by
  cases a <;> cases b <;> simp [xorAuxPlanted, neg_one_ne_one_units]

/-- Algebraic square identity for the XOR Ising gadget:
`E_⊕(2a - 1, 2b - 1, 2c - 1, 2d - 1) = 2 (a + b - c - 2d)^2`. -/
theorem xorGadget_eq_two_mul_sq (a b c d : Bool) :
    xorGadget (boolToSpin a) (boolToSpin b) (boolToSpin c) (boolToSpin d) =
      2 * ((a.toNat : ℤ) + b.toNat - c.toNat - 2 * d.toNat) ^ 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [xorGadget]

/-- Non-negativity of the XOR Ising gadget `E_⊕`. -/
theorem xorGadget_nonneg (s₁ s₂ s₃ sₐ : ℤˣ) : 0 ≤ xorGadget s₁ s₂ s₃ sₐ := by
  rcases Int.units_eq_one_or s₁ with rfl | rfl <;>
  rcases Int.units_eq_one_or s₂ with rfl | rfl <;>
  rcases Int.units_eq_one_or s₃ with rfl | rfl <;>
  rcases Int.units_eq_one_or sₐ with rfl | rfl <;> decide

/-- Exact zero locus of the XOR Ising gadget `E_⊕`: vanishes iff `c = a ⊕ b` and
`s_a = xorAuxPlanted s₁ s₂`. -/
theorem xorGadget_eq_zero_iff (s₁ s₂ s₃ sₐ : ℤˣ) :
    xorGadget s₁ s₂ s₃ sₐ = 0 ↔
      boolToSpin.symm s₃ = xor (boolToSpin.symm s₁) (boolToSpin.symm s₂) ∧
      sₐ = xorAuxPlanted s₁ s₂ := by
  rcases Int.units_eq_one_or s₁ with rfl | rfl <;>
  rcases Int.units_eq_one_or s₂ with rfl | rfl <;>
  rcases Int.units_eq_one_or s₃ with rfl | rfl <;>
  rcases Int.units_eq_one_or sₐ with rfl | rfl <;>
    simp [xorGadget, xorAuxPlanted, neg_one_ne_one_units, one_ne_neg_one_units]

/-- Spectral gap of the XOR gadget (Table II, `Δ_⊕ = 2`): every violating spin configuration has
energy at least `2`. -/
theorem xorGadget_ge_two_of_ne_zero {s₁ s₂ s₃ sₐ : ℤˣ} (h : xorGadget s₁ s₂ s₃ sₐ ≠ 0) :
    2 ≤ xorGadget s₁ s₂ s₃ sₐ := by
  rcases Int.units_eq_one_or s₁ with rfl | rfl <;>
  rcases Int.units_eq_one_or s₂ with rfl | rfl <;>
  rcases Int.units_eq_one_or s₃ with rfl | rfl <;>
  rcases Int.units_eq_one_or sₐ with rfl | rfl <;> simp_all [xorGadget]

/-- The XOR gadget spectral gap `2` is achieved on flipping the output spin of any planted
triple. -/
theorem xorGadget_flip_output (a b : Bool) :
    xorGadget (boolToSpin a) (boolToSpin b) (-(boolToSpin (xor a b)))
      (xorAuxPlanted (boolToSpin a) (boolToSpin b)) = 2 := by
  cases a <;> cases b <;> simp [xorGadget, xorAuxPlanted, neg_one_ne_one_units]

/-- Minimizing the quadratic XOR gadget over the auxiliary spin `s_a ∈ {-1, +1}` recovers exactly
twice the cubic Boolean penalty `P_⊕(a, b, c)` (lines 634–637). -/
theorem min_xorGadget_eq_two_mul_xorBoolPenalty (a b c : Bool) :
    min (xorGadget (boolToSpin a) (boolToSpin b) (boolToSpin c) 1)
        (xorGadget (boolToSpin a) (boolToSpin b) (boolToSpin c) (-1)) =
      2 * xorBoolPenalty a b c := by
  cases a <;> cases b <;> cases c <;> simp [xorGadget, xorBoolPenalty]

/-! ### Quadratic Ising Hamiltonians (`eq:ising_H`) and coupling merging -/

/-- A quadratic Ising Hamiltonian `H(s) = E_0 + ∑_i h_i s_i + ∑_{i < j} J_{ij} s_i s_j`
(Eq. (18), `eq:ising_H`) on spin index set `ι`, with symmetric couplings stored on `Sym2 ι`. -/
@[ext] structure IsingHamiltonian (ι : Type*) where
  /-- Constant energy offset `E_0`. -/
  offset : ℤ
  /-- Local magnetic fields `h_i`. -/
  field : ι → ℤ
  /-- Pairwise spin couplings `J_{ij}` (indexed symmetrically on `Sym2 ι`). -/
  coupling : Sym2 ι → ℤ

/-- Zero Ising Hamiltonian. -/
instance instZeroIsingHamiltonian (ι : Type*) : Zero (IsingHamiltonian ι) where
  zero := ⟨0, 0, 0⟩

/-- Merging two Ising Hamiltonians adds their offsets, local fields, and pairwise couplings
(Sec. 5.2, Steps (iii)–(iv)). -/
instance instAddIsingHamiltonian (ι : Type*) : Add (IsingHamiltonian ι) where
  add H₁ H₂ := ⟨H₁.offset + H₂.offset, H₁.field + H₂.field, H₁.coupling + H₂.coupling⟩

/-- `AddCommMonoid` structure on `IsingHamiltonian ι`. -/
instance instAddCommMonoidIsingHamiltonian (ι : Type*) : AddCommMonoid (IsingHamiltonian ι) where
  add_assoc a b c :=
    IsingHamiltonian.ext (add_assoc a.offset b.offset c.offset)
      (add_assoc a.field b.field c.field) (add_assoc a.coupling b.coupling c.coupling)
  zero_add a :=
    IsingHamiltonian.ext (zero_add a.offset) (zero_add a.field) (zero_add a.coupling)
  add_zero a :=
    IsingHamiltonian.ext (add_zero a.offset) (add_zero a.field) (add_zero a.coupling)
  add_comm a b :=
    IsingHamiltonian.ext (add_comm a.offset b.offset) (add_comm a.field b.field)
      (add_comm a.coupling b.coupling)
  nsmul := nsmulRec

/-- Offset of zero Hamiltonian is `0`. -/
@[simp] theorem IsingHamiltonian.offset_zero {ι : Type*} :
    (0 : IsingHamiltonian ι).offset = 0 := rfl

/-- Offset of summed Hamiltonians is the sum of offsets. -/
@[simp] theorem IsingHamiltonian.offset_add {ι : Type*} (H₁ H₂ : IsingHamiltonian ι) :
    (H₁ + H₂).offset = H₁.offset + H₂.offset := rfl

/-- Local field of zero Hamiltonian is `0`. -/
@[simp] theorem IsingHamiltonian.field_zero {ι : Type*} (i : ι) :
    (0 : IsingHamiltonian ι).field i = 0 := rfl

/-- Local field of summed Hamiltonians is the sum of local fields. -/
@[simp] theorem IsingHamiltonian.field_add {ι : Type*} (H₁ H₂ : IsingHamiltonian ι) (i : ι) :
    (H₁ + H₂).field i = H₁.field i + H₂.field i := rfl

/-- Coupling of zero Hamiltonian is `0`. -/
@[simp] theorem IsingHamiltonian.coupling_zero {ι : Type*} (e : Sym2 ι) :
    (0 : IsingHamiltonian ι).coupling e = 0 := rfl

/-- Coupling of summed Hamiltonians is the sum of couplings (coupling merging). -/
@[simp] theorem IsingHamiltonian.coupling_add {ι : Type*} (H₁ H₂ : IsingHamiltonian ι)
    (e : Sym2 ι) :
    (H₁ + H₂).coupling e = H₁.coupling e + H₂.coupling e := rfl

/-- Product of the two spins of an unordered pair `e : Sym2 ι`. -/
def spinPairProd {ι : Type*} (s : ι → ℤˣ) (e : Sym2 ι) : ℤ :=
  Sym2.lift ⟨fun i j ↦ (s i : ℤ) * (s j : ℤ), fun _ _ ↦ mul_comm _ _⟩ e

/-- Evaluation of `spinPairProd` on `s(i, j)`. -/
@[simp] theorem spinPairProd_mk {ι : Type*} (s : ι → ℤˣ) (i j : ι) :
    spinPairProd s s(i, j) = (s i : ℤ) * (s j : ℤ) := by
  unfold spinPairProd; rfl

/-- Spin-dependent part of an Ising Hamiltonian:
`H_spin(s) = ∑_i h_i s_i + ∑_{i < j} J_{ij} s_i s_j`. -/
def IsingHamiltonian.spinEnergy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : IsingHamiltonian ι) (s : ι → ℤˣ) : ℤ :=
  (∑ i : ι, H.field i * (s i : ℤ)) +
    ∑ e ∈ (Finset.univ : Finset (Sym2 ι)).filter (fun e ↦ ¬e.IsDiag),
      H.coupling e * spinPairProd s e

/-- Total energy of a quadratic Ising Hamiltonian (Eq. (18), `eq:ising_H`):
`H(s) = E_0 + ∑_i h_i s_i + ∑_{i < j} J_{ij} s_i s_j`. -/
def IsingHamiltonian.eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : IsingHamiltonian ι) (s : ι → ℤˣ) : ℤ :=
  H.offset + H.spinEnergy s

/-- Relation between total energy and spin-only energy: `H.eval s = H.offset + H.spinEnergy s`. -/
theorem IsingHamiltonian.eval_eq_offset_add_spinEnergy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : IsingHamiltonian ι) (s : ι → ℤˣ) :
    H.eval s = H.offset + H.spinEnergy s := by
  unfold IsingHamiltonian.eval; rfl

/-- On any linearly ordered spin set, `H.eval s` equals the ordered double-sum form of Eq. (18):
`E_0 + ∑_i h_i s_i + ∑_{i < j} J_{ij} s_i s_j`. -/
theorem IsingHamiltonian.eval_eq_ordered_sum {ι : Type*} [Fintype ι] [LinearOrder ι]
    (H : IsingHamiltonian ι) (s : ι → ℤˣ) :
    H.eval s =
      H.offset + (∑ i : ι, H.field i * (s i : ℤ)) +
        ∑ p ∈ (Finset.univ : Finset (ι × ι)).filter (fun p ↦ p.1 < p.2),
          H.coupling s(p.1, p.2) * (s p.1 : ℤ) * (s p.2 : ℤ) := by
  unfold IsingHamiltonian.eval IsingHamiltonian.spinEnergy
  rw [add_assoc]
  congr 1
  congr 1
  symm
  refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [Sym2.mk_isDiag_iff]
    exact ne_of_lt hp
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have : p₁.1 < p₁.2 := hp₁
      rw [h1, h2] at this
      exact lt_asymm hp₂ this
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at he
      rcases lt_or_gt_of_ne he with hlt | hgt
      · exact ⟨(a, b), by simp [hlt], rfl⟩
      · exact ⟨(b, a), by simp [hgt], Sym2.eq_swap⟩
  · intro p _
    rw [spinPairProd_mk, mul_assoc]

/-- Evaluating the zero Hamiltonian yields `0`. -/
@[simp] theorem IsingHamiltonian.eval_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℤˣ) : (0 : IsingHamiltonian ι).eval s = 0 := by
  simp [IsingHamiltonian.eval, IsingHamiltonian.spinEnergy]

/-- Evaluating a sum of Hamiltonians equals the sum of their evaluations. -/
@[simp] theorem IsingHamiltonian.eval_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₁ H₂ : IsingHamiltonian ι) (s : ι → ℤˣ) :
    (H₁ + H₂).eval s = H₁.eval s + H₂.eval s := by
  unfold IsingHamiltonian.eval IsingHamiltonian.spinEnergy
  simp only [offset_add, field_add, coupling_add, add_mul, Finset.sum_add_distrib]
  ring

/-- Evaluating a `List.sum` of Hamiltonians equals the sum of their evaluations. -/
theorem IsingHamiltonian.eval_list_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Hs : List (IsingHamiltonian ι)) (s : ι → ℤˣ) :
    Hs.sum.eval s = (Hs.map fun H ↦ H.eval s).sum := by
  induction Hs with
  | nil => simp
  | cons H Hs ih => simp [ih]

/-- Offset of a `List.sum` of Hamiltonians equals the sum of offsets. -/
theorem IsingHamiltonian.offset_list_sum {ι : Type*} (Hs : List (IsingHamiltonian ι)) :
    Hs.sum.offset = (Hs.map IsingHamiltonian.offset).sum := by
  induction Hs with
  | nil => rfl
  | cons H Hs ih => simp [ih]

/-- Coupling of a `List.sum` of Hamiltonians equals the sum of couplings. -/
theorem IsingHamiltonian.coupling_list_sum {ι : Type*} (Hs : List (IsingHamiltonian ι))
    (e : Sym2 ι) :
    Hs.sum.coupling e = (Hs.map fun H ↦ H.coupling e).sum := by
  induction Hs with
  | nil => rfl
  | cons H Hs ih => simp [ih]

/-- Interaction graph `G = (V, E)` of an Ising Hamiltonian (Sec. 5.4): vertices are spins and
edges connect distinct pairs `{i, j}` with nonzero merged coupling `J_{ij} ≠ 0`. -/
def IsingHamiltonian.interactionGraph {ι : Type*} (H : IsingHamiltonian ι) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ H.coupling s(i, j) ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `H.interactionGraph`. -/
theorem IsingHamiltonian.interactionGraph_adj {ι : Type*} (H : IsingHamiltonian ι) (i j : ι) :
    H.interactionGraph.Adj i j ↔ i ≠ j ∧ H.coupling s(i, j) ≠ 0 := by
  unfold IsingHamiltonian.interactionGraph; rfl

/-- Decidability of adjacency in `H.interactionGraph`. -/
instance IsingHamiltonian.instDecidableRelInteractionGraph {ι : Type*} [DecidableEq ι]
    (H : IsingHamiltonian ι) : DecidableRel H.interactionGraph.Adj :=
  fun i j ↦ decidable_of_iff (i ≠ j ∧ H.coupling s(i, j) ≠ 0)
    (H.interactionGraph_adj i j).symm

/-- Edge-set characterization of `H.interactionGraph`. -/
theorem IsingHamiltonian.mem_edgeFinset_interactionGraph {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : IsingHamiltonian ι) (e : Sym2 ι) :
    e ∈ H.interactionGraph.edgeFinset ↔ ¬e.IsDiag ∧ H.coupling e ≠ 0 := by
  rw [SimpleGraph.mem_edgeFinset]
  induction e using Sym2.ind with
  | _ a b =>
    simp [IsingHamiltonian.interactionGraph_adj, Sym2.mk_isDiag_iff]

/-- Merging two Hamiltonians can only produce edges already present in one of the summands. -/
theorem IsingHamiltonian.edgeFinset_add_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₁ H₂ : IsingHamiltonian ι) :
    (H₁ + H₂).interactionGraph.edgeFinset ⊆
      H₁.interactionGraph.edgeFinset ∪ H₂.interactionGraph.edgeFinset := by
  intro e he
  rw [mem_edgeFinset_interactionGraph] at he
  rw [Finset.mem_union, mem_edgeFinset_interactionGraph, mem_edgeFinset_interactionGraph]
  by_contra h
  push Not at h
  have h1 : H₁.coupling e = 0 := h.1 he.1
  have h2 : H₂.coupling e = 0 := h.2 he.1
  exact he.2 (by simp [h1, h2])

/-- Subadditivity of interaction-graph edge count under Hamiltonian addition. -/
theorem IsingHamiltonian.edgeCard_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₁ H₂ : IsingHamiltonian ι) :
    (H₁ + H₂).interactionGraph.edgeFinset.card ≤
      H₁.interactionGraph.edgeFinset.card + H₂.interactionGraph.edgeFinset.card :=
  (Finset.card_le_card (edgeFinset_add_subset H₁ H₂)).trans (Finset.card_union_le _ _)

/-- Subadditivity of interaction-graph edge count across a list of Hamiltonians. -/
theorem IsingHamiltonian.edgeCard_list_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Hs : List (IsingHamiltonian ι)) :
    Hs.sum.interactionGraph.edgeFinset.card ≤
      (Hs.map fun H ↦ H.interactionGraph.edgeFinset.card).sum := by
  induction Hs with
  | nil =>
    have hempty : (0 : IsingHamiltonian ι).interactionGraph.edgeFinset = ∅ := by
      ext e
      rw [mem_edgeFinset_interactionGraph]
      simp
    rw [List.sum_nil, hempty]
    simp
  | cons H Hs ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (edgeCard_add_le H Hs.sum).trans (Nat.add_le_add_left ih _)

/-- Any edge of a summed list of Hamiltonians belongs to at least one summand's interaction
graph. -/
theorem IsingHamiltonian.exists_mem_edgeFinset_of_mem_list_sum {ι : Type*} [Fintype ι]
    [DecidableEq ι] (Hs : List (IsingHamiltonian ι)) (e : Sym2 ι)
    (he : e ∈ Hs.sum.interactionGraph.edgeFinset) :
    ∃ H ∈ Hs, e ∈ H.interactionGraph.edgeFinset := by
  induction Hs with
  | nil =>
    rw [List.sum_nil, mem_edgeFinset_interactionGraph] at he
    simp at he
  | cons H Hs ih =>
    simp only [List.sum_cons] at he
    rcases Finset.mem_union.mp (edgeFinset_add_subset H Hs.sum he) with h1 | h2
    · exact ⟨H, List.mem_cons_self, h1⟩
    · rcases ih h2 with ⟨H', hmem, h'⟩
      exact ⟨H', List.mem_cons_of_mem H hmem, h'⟩

/-! ### Elementary Hamiltonian terms and gadget Hamiltonians -/

/-- Constant-offset Ising Hamiltonian `w`. -/
def IsingHamiltonian.constTerm {ι : Type*} (w : ℤ) : IsingHamiltonian ι :=
  ⟨w, 0, 0⟩

/-- Single local-field Ising Hamiltonian `w * s_i`. -/
def IsingHamiltonian.fieldTerm {ι : Type*} [DecidableEq ι] (i : ι) (w : ℤ) :
    IsingHamiltonian ι :=
  ⟨0, fun k ↦ if k = i then w else 0, 0⟩

/-- Single pairwise-coupling Ising Hamiltonian `w * s_i s_j` (collapses to constant `w` if `i = j`
since `s_i^2 = 1`). -/
def IsingHamiltonian.pairTerm {ι : Type*} [DecidableEq ι] (i j : ι) (w : ℤ) :
    IsingHamiltonian ι :=
  if i = j then
    ⟨w, 0, 0⟩
  else
    ⟨0, 0, fun e ↦ if e = s(i, j) then w else 0⟩

@[simp] private theorem eval_constTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℤ) (s : ι → ℤˣ) : (IsingHamiltonian.constTerm w).eval s = w := by
  simp [IsingHamiltonian.constTerm, IsingHamiltonian.eval, IsingHamiltonian.spinEnergy]

@[simp] private theorem eval_fieldTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (w : ℤ) (s : ι → ℤˣ) :
    (IsingHamiltonian.fieldTerm i w).eval s = w * (s i : ℤ) := by
  simp [IsingHamiltonian.fieldTerm, IsingHamiltonian.eval, IsingHamiltonian.spinEnergy]

@[simp] private theorem eval_pairTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (w : ℤ) (s : ι → ℤˣ) :
    (IsingHamiltonian.pairTerm i j w).eval s = w * (s i : ℤ) * (s j : ℤ) := by
  unfold IsingHamiltonian.pairTerm
  split_ifs with hij
  · subst hij
    simp only [IsingHamiltonian.eval, IsingHamiltonian.spinEnergy, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [mul_assoc, coe_spin_mul_self, mul_one]
  · unfold IsingHamiltonian.eval IsingHamiltonian.spinEnergy
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    have hmem : s(i, j) ∈ (Finset.univ : Finset (Sym2 ι)).filter (fun e ↦ ¬e.IsDiag) := by
      simp [Sym2.mk_isDiag_iff, hij]
    rw [Finset.sum_eq_single s(i, j)]
    · simp [mul_assoc]
    · intro e _ hne
      simp [hne]
    · intro hnot
      exact absurd hmem hnot

private theorem edgeCard_constTerm {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ℤ) :
    (IsingHamiltonian.constTerm w : IsingHamiltonian ι).interactionGraph.edgeFinset.card = 0 := by
  have h : (IsingHamiltonian.constTerm w : IsingHamiltonian ι).interactionGraph.edgeFinset = ∅ := by
    ext e
    rw [IsingHamiltonian.mem_edgeFinset_interactionGraph]
    simp [IsingHamiltonian.constTerm]
  simp [h]

private theorem edgeCard_fieldTerm {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (w : ℤ) :
    (IsingHamiltonian.fieldTerm i w).interactionGraph.edgeFinset.card = 0 := by
  have h : (IsingHamiltonian.fieldTerm i w).interactionGraph.edgeFinset = ∅ := by
    ext e
    rw [IsingHamiltonian.mem_edgeFinset_interactionGraph]
    simp [IsingHamiltonian.fieldTerm]
  simp [h]

private theorem edgeCard_pairTerm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (w : ℤ) :
    (IsingHamiltonian.pairTerm i j w).interactionGraph.edgeFinset.card ≤ 1 := by
  have hsub : (IsingHamiltonian.pairTerm i j w).interactionGraph.edgeFinset ⊆ {s(i, j)} := by
    intro e he
    rw [IsingHamiltonian.mem_edgeFinset_interactionGraph] at he
    unfold IsingHamiltonian.pairTerm at he
    split_ifs at he with hij
    · simp at he
    · simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at he
      exact Finset.mem_singleton.mpr he.2.1
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Quadratic Ising Hamiltonian realizing the 3-spin AND gadget `E_∧(s_a, s_b, s_c)`
(Eq. (20), `eq:and_gadget`). -/
def andGadgetHamiltonian {ι : Type*} [DecidableEq ι] (a b c : ι) : IsingHamiltonian ι :=
  IsingHamiltonian.constTerm 3 +
  IsingHamiltonian.fieldTerm a (-1) +
  IsingHamiltonian.fieldTerm b (-1) +
  IsingHamiltonian.fieldTerm c 2 +
  IsingHamiltonian.pairTerm a b 1 +
  IsingHamiltonian.pairTerm a c (-2) +
  IsingHamiltonian.pairTerm b c (-2)

/-- Quadratic Ising Hamiltonian realizing the 4-spin XOR gadget `E_⊕(s_a, s_b, s_c, s_aux)`
(Eq. (22), `eq:xor_gadget`). -/
def xorGadgetHamiltonian {ι : Type*} [DecidableEq ι] (a b c aux : ι) : IsingHamiltonian ι :=
  IsingHamiltonian.constTerm 4 +
  IsingHamiltonian.fieldTerm a (-1) +
  IsingHamiltonian.fieldTerm b (-1) +
  IsingHamiltonian.fieldTerm c 1 +
  IsingHamiltonian.fieldTerm aux 2 +
  IsingHamiltonian.pairTerm a b 1 +
  IsingHamiltonian.pairTerm a c (-1) +
  IsingHamiltonian.pairTerm b c (-1) +
  IsingHamiltonian.pairTerm a aux (-2) +
  IsingHamiltonian.pairTerm b aux (-2) +
  IsingHamiltonian.pairTerm c aux 2

/-- Linear Ising pinning Hamiltonian `1 - s_val * s_v`, vanishing iff `s v = boolToSpin val` and
evaluating to `2` otherwise (zero couplings, zero auxiliary spins). -/
def pinGadgetHamiltonian {ι : Type*} [DecidableEq ι] (v : ι) (val : Bool) :
    IsingHamiltonian ι :=
  IsingHamiltonian.constTerm 1 +
  IsingHamiltonian.fieldTerm v (-(boolToSpin val : ℤˣ))

/-- `andGadgetHamiltonian` evaluates identically to `andGadget`. -/
theorem eval_andGadgetHamiltonian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b c : ι) (s : ι → ℤˣ) :
    (andGadgetHamiltonian a b c).eval s = andGadget (s a) (s b) (s c) := by
  unfold andGadgetHamiltonian andGadget
  simp only [IsingHamiltonian.eval_add, eval_constTerm, eval_fieldTerm, eval_pairTerm]
  ring

/-- `xorGadgetHamiltonian` evaluates identically to `xorGadget`. -/
theorem eval_xorGadgetHamiltonian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b c aux : ι) (s : ι → ℤˣ) :
    (xorGadgetHamiltonian a b c aux).eval s = xorGadget (s a) (s b) (s c) (s aux) := by
  unfold xorGadgetHamiltonian xorGadget
  simp only [IsingHamiltonian.eval_add, eval_constTerm, eval_fieldTerm, eval_pairTerm]
  ring

/-- `pinGadgetHamiltonian` evaluates to `0` iff `s v = boolToSpin val`, and `2` otherwise. -/
theorem eval_pinGadgetHamiltonian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι) (val : Bool) (s : ι → ℤˣ) :
    (pinGadgetHamiltonian v val).eval s = if s v = boolToSpin val then 0 else 2 := by
  unfold pinGadgetHamiltonian
  simp only [IsingHamiltonian.eval_add, eval_constTerm, eval_fieldTerm]
  rcases Int.units_eq_one_or (s v) with h1 | h1 <;> cases val <;>
    simp [h1, neg_one_ne_one_units, one_ne_neg_one_units]

/-- Constant offset of `andGadgetHamiltonian` is `3` whenever `a, b, c` are pairwise distinct. -/
theorem offset_andGadgetHamiltonian {ι : Type*} [DecidableEq ι] {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (andGadgetHamiltonian a b c).offset = 3 := by
  unfold andGadgetHamiltonian IsingHamiltonian.constTerm IsingHamiltonian.fieldTerm
    IsingHamiltonian.pairTerm
  simp [hab, hac, hbc]

/-- Constant offset of `xorGadgetHamiltonian` is `4` whenever `a, b, c, aux` are pairwise
distinct. -/
theorem offset_xorGadgetHamiltonian {ι : Type*} [DecidableEq ι] {a b c aux : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ≠ aux) (hb : b ≠ aux) (hc : c ≠ aux) :
    (xorGadgetHamiltonian a b c aux).offset = 4 := by
  unfold xorGadgetHamiltonian IsingHamiltonian.constTerm IsingHamiltonian.fieldTerm
    IsingHamiltonian.pairTerm
  simp [hab, hac, hbc, ha, hb, hc]

/-- Coupling value of `andGadgetHamiltonian` vanishes outside `{s(a,b), s(a,c), s(b,c)}`. -/
theorem coupling_andGadgetHamiltonian_eq_zero {ι : Type*} [DecidableEq ι] {a b c : ι} {e : Sym2 ι}
    (h1 : e ≠ s(a, b)) (h2 : e ≠ s(a, c)) (h3 : e ≠ s(b, c)) :
    (andGadgetHamiltonian a b c).coupling e = 0 := by
  unfold andGadgetHamiltonian IsingHamiltonian.constTerm IsingHamiltonian.fieldTerm
    IsingHamiltonian.pairTerm
  simp only [IsingHamiltonian.coupling_add, Pi.zero_apply]
  split_ifs <;> simp [h1, h2, h3]

/-- Coupling value of `xorGadgetHamiltonian` vanishes outside the 6 pairs among `{a,b,c,aux}`. -/
theorem coupling_xorGadgetHamiltonian_eq_zero {ι : Type*} [DecidableEq ι] {a b c aux : ι}
    {e : Sym2 ι} (h1 : e ≠ s(a, b)) (h2 : e ≠ s(a, c)) (h3 : e ≠ s(b, c))
    (h4 : e ≠ s(a, aux)) (h5 : e ≠ s(b, aux)) (h6 : e ≠ s(c, aux)) :
    (xorGadgetHamiltonian a b c aux).coupling e = 0 := by
  unfold xorGadgetHamiltonian IsingHamiltonian.constTerm IsingHamiltonian.fieldTerm
    IsingHamiltonian.pairTerm
  simp only [IsingHamiltonian.coupling_add, Pi.zero_apply]
  split_ifs <;> simp [h1, h2, h3, h4, h5, h6]

/-- Exact coupling value of `xorGadgetHamiltonian` incident to the auxiliary spin `aux` when
`a, b, c, aux` are pairwise distinct. -/
theorem coupling_xorGadgetHamiltonian_aux {ι : Type*} [DecidableEq ι] {a b c aux x : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ≠ aux) (hb : b ≠ aux) (hc : c ≠ aux) :
    (xorGadgetHamiltonian a b c aux).coupling s(aux, x) =
      if x = a then -2 else if x = b then -2 else if x = c then 2 else 0 := by
  unfold xorGadgetHamiltonian IsingHamiltonian.constTerm IsingHamiltonian.fieldTerm
    IsingHamiltonian.pairTerm
  simp only [IsingHamiltonian.coupling_add, Pi.zero_apply, hab, hac, hbc, ha, hb, hc, ↓reduceIte]
  have hne_ab : s(aux, x) ≠ s(a, b) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ha h1.symm
    · exact hb h1.symm
  have hne_ac : s(aux, x) ≠ s(a, c) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ha h1.symm
    · exact hc h1.symm
  have hne_bc : s(aux, x) ≠ s(b, c) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hb h1.symm
    · exact hc h1.symm
  have haux_iff : ∀ u : ι, u ≠ aux → (s(aux, x) = s(u, aux) ↔ x = u) := by
    intro u hu
    rw [Sym2.eq_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact absurd h1.symm hu
      · exact h2
    · rintro rfl; exact Or.inr ⟨rfl, rfl⟩
  simp only [hne_ab, hne_ac, hne_bc, ↓reduceIte, haux_iff a ha, haux_iff b hb, haux_iff c hc]
  by_cases hxa : x = a
  · subst hxa; simp [hab, hac]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa, hbc]
    · by_cases hxc : x = c
      · subst hxc; simp [hxa, hxb]
      · simp [hxa, hxb, hxc]

/-- An AND gadget contributes at most `3` couplings (Table II). -/
theorem edgeCard_andGadgetHamiltonian_le {ι : Type*} [Fintype ι] [DecidableEq ι] (a b c : ι) :
    (andGadgetHamiltonian a b c).interactionGraph.edgeFinset.card ≤ 3 := by
  have hsub : (andGadgetHamiltonian a b c).interactionGraph.edgeFinset ⊆
      ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 ι)) := by
    intro e he
    rw [IsingHamiltonian.mem_edgeFinset_interactionGraph] at he
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact he.2 (coupling_andGadgetHamiltonian_eq_zero hnot.1 hnot.2.1 hnot.2.2)
  calc (andGadgetHamiltonian a b c).interactionGraph.edgeFinset.card
      ≤ ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 ι)).card := Finset.card_le_card hsub
    _ ≤ 3 := by
        refine (Finset.card_insert_le _ _).trans ?_
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        simp

/-- An AND gadget on three pairwise distinct spins has exact coupling count `3` (Table II). -/
theorem edgeCard_andGadgetHamiltonian_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (andGadgetHamiltonian a b c).interactionGraph.edgeFinset.card = 3 := by
  have hneq1 : s(a, b) ≠ s(a, c) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hbc h2
    · exact hac h1
  have hneq2 : s(a, b) ≠ s(b, c) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hac h1
  have hneq3 : s(a, c) ≠ s(b, c) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hab h1
    · exact hac h1
  have hset : (andGadgetHamiltonian a b c).interactionGraph.edgeFinset =
      ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 ι)) := by
    ext e
    rw [IsingHamiltonian.mem_edgeFinset_interactionGraph]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro he
      by_contra hnot
      push Not at hnot
      exact he.2 (coupling_andGadgetHamiltonian_eq_zero hnot.1 hnot.2.1 hnot.2.2)
    · rintro (rfl | rfl | rfl) <;>
        refine ⟨by simp [Sym2.mk_isDiag_iff, hab, hac, hbc], ?_⟩ <;>
        (unfold andGadgetHamiltonian IsingHamiltonian.constTerm IsingHamiltonian.fieldTerm
          IsingHamiltonian.pairTerm
         simp [hab, hac, hbc, hneq1, hneq2, hneq3, hneq1.symm, hneq2.symm, hneq3.symm])
  rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hneq3]
  · simp [hneq1, hneq2]

/-- An XOR gadget contributes at most `6` couplings (Table II). -/
theorem edgeCard_xorGadgetHamiltonian_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b c aux : ι) :
    (xorGadgetHamiltonian a b c aux).interactionGraph.edgeFinset.card ≤ 6 := by
  have hsub : (xorGadgetHamiltonian a b c aux).interactionGraph.edgeFinset ⊆
      ({s(a, b), s(a, c), s(b, c), s(a, aux), s(b, aux), s(c, aux)} : Finset (Sym2 ι)) := by
    intro e he
    rw [IsingHamiltonian.mem_edgeFinset_interactionGraph] at he
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact he.2 (coupling_xorGadgetHamiltonian_eq_zero hnot.1 hnot.2.1 hnot.2.2.1
      hnot.2.2.2.1 hnot.2.2.2.2.1 hnot.2.2.2.2.2)
  calc (xorGadgetHamiltonian a b c aux).interactionGraph.edgeFinset.card
      ≤ ({s(a, b), s(a, c), s(b, c), s(a, aux), s(b, aux), s(c, aux)} : Finset (Sym2 ι)).card :=
        Finset.card_le_card hsub
    _ ≤ 6 := by
        refine (Finset.card_insert_le _ _).trans ?_
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
        simp

/-- An XOR gadget on four pairwise distinct spins has exact coupling count `6` (Table II). -/
theorem edgeCard_xorGadgetHamiltonian_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b c aux : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ≠ aux) (hb : b ≠ aux) (hc : c ≠ aux) :
    (xorGadgetHamiltonian a b c aux).interactionGraph.edgeFinset.card = 6 := by
  have hp : ∀ {u₁ v₁ u₂ v₂ : ι}, u₁ ≠ v₁ → u₂ ≠ v₂ →
      (u₁ ≠ u₂ ∧ u₁ ≠ v₂) ∨ (v₁ ≠ u₂ ∧ v₁ ≠ v₂) → s(u₁, v₁) ≠ s(u₂, v₂) := by
    intro u₁ v₁ u₂ v₂ _ _ h heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  have h12 : s(a, b) ≠ s(a, c) := hp hab hac (Or.inr ⟨hab.symm, hbc⟩)
  have h13 : s(a, b) ≠ s(b, c) := hp hab hbc (Or.inl ⟨hab, hac⟩)
  have h14 : s(a, b) ≠ s(a, aux) := hp hab ha (Or.inr ⟨hab.symm, hb⟩)
  have h15 : s(a, b) ≠ s(b, aux) := hp hab hb (Or.inl ⟨hab, ha⟩)
  have h16 : s(a, b) ≠ s(c, aux) := hp hab hc (Or.inl ⟨hac, ha⟩)
  have h23 : s(a, c) ≠ s(b, c) := hp hac hbc (Or.inl ⟨hab, hac⟩)
  have h24 : s(a, c) ≠ s(a, aux) := hp hac ha (Or.inr ⟨hac.symm, hc⟩)
  have h25 : s(a, c) ≠ s(b, aux) := hp hac hb (Or.inl ⟨hab, ha⟩)
  have h26 : s(a, c) ≠ s(c, aux) := hp hac hc (Or.inl ⟨hac, ha⟩)
  have h34 : s(b, c) ≠ s(a, aux) := hp hbc ha (Or.inl ⟨hab.symm, hb⟩)
  have h35 : s(b, c) ≠ s(b, aux) := hp hbc hb (Or.inr ⟨hbc.symm, hc⟩)
  have h36 : s(b, c) ≠ s(c, aux) := hp hbc hc (Or.inl ⟨hbc, hb⟩)
  have h45 : s(a, aux) ≠ s(b, aux) := hp ha hb (Or.inl ⟨hab, ha⟩)
  have h46 : s(a, aux) ≠ s(c, aux) := hp ha hc (Or.inl ⟨hac, ha⟩)
  have h56 : s(b, aux) ≠ s(c, aux) := hp hb hc (Or.inl ⟨hbc, hb⟩)
  have hset : (xorGadgetHamiltonian a b c aux).interactionGraph.edgeFinset =
      ({s(a, b), s(a, c), s(b, c), s(a, aux), s(b, aux), s(c, aux)} : Finset (Sym2 ι)) := by
    ext e
    rw [IsingHamiltonian.mem_edgeFinset_interactionGraph]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro he
      by_contra hnot
      push Not at hnot
      exact he.2 (coupling_xorGadgetHamiltonian_eq_zero hnot.1 hnot.2.1 hnot.2.2.1
        hnot.2.2.2.1 hnot.2.2.2.2.1 hnot.2.2.2.2.2)
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        refine ⟨by simp [Sym2.mk_isDiag_iff, hab, hac, hbc, ha, hb, hc], ?_⟩ <;>
        (unfold xorGadgetHamiltonian IsingHamiltonian.constTerm IsingHamiltonian.fieldTerm
          IsingHamiltonian.pairTerm
         simp [hab, hac, hbc, ha, hb, hc, h12, h13, h14, h15, h16, h23, h24, h25, h26,
           h34, h35, h36, h45, h46, h56, h12.symm, h13.symm, h14.symm, h15.symm, h16.symm,
           h23.symm, h24.symm, h25.symm, h26.symm, h34.symm, h35.symm, h36.symm, h45.symm,
           h46.symm, h56.symm])
  rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h56]
  · simp [h45, h46]
  · simp [h34, h35, h36]
  · simp [h23, h24, h25, h26]
  · simp [h12, h13, h14, h15, h16]

/-- A pinning gadget contributes zero couplings. -/
theorem edgeCard_pinGadgetHamiltonian_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι) (val : Bool) :
    (pinGadgetHamiltonian v val).interactionGraph.edgeFinset.card = 0 := by
  have h := IsingHamiltonian.edgeCard_add_le
    (IsingHamiltonian.constTerm 1) (IsingHamiltonian.fieldTerm v (-(boolToSpin val : ℤˣ)))
  rw [edgeCard_constTerm, edgeCard_fieldTerm] at h
  exact Nat.eq_zero_of_le_zero h

end Papers.arxiv_2604_09837
