module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Rucy Carneiro Alves de Lima, Victor
   Henrique Cabral Pinheiro, Evgenii Dolzhkov, Joseph Haske, "Towards Datalog on Quantum
   Annealers: Compiling Recursive Logic Programs with Bottom-up Semantics to 2-local Ising
   Models", arXiv:2608.04645, https://arxiv.org/abs/2608.04645. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2608_04645.MinOnes
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stage 4: 2-Local Ising Encoding and End-to-End Correspondence

Formalizes Stage 4, Theorem 1,
Theorem 2, $2$-locality,
and finite ground-state existence of
`arXiv:2608.04645`.

## Main definitions

* `spinVal`, `spinIndicator`, `C4.Model`, `IsGroundState`, `IsTwoLocal`, `IsTwoLocalUpperTri`.
* `C4.factGate`, `C4.imply1Gate`, `C4.imply2Gate`: the three binary Horn gate energies (Table 1).
* `C4.clauseEnergy`, `C4.clauseFloor`, `C4.run`: Stage 4 integer-valued Ising model.
* `C4.hamiltonian`: rational physical Hamiltonian with uniform field `ε / 2`.

## Main results

* `C4.factGate_spec`, `C4.imply1Gate_spec`, `C4.imply2Gate_ge_floor`, `C4.imply2Gate_violated`,
  `C4.imply2Gate_opt`, `C4.imply2Gate_ancilla_tie_left`, `C4.imply2Gate_ancilla_tie_right`:
  exact gate energy table (Table 1) and ancilla tie behavior.
* `C4.encode`, `C4.encode_hamiltonian`: Theorem 1 ($\varepsilon$-minimality).
* `C4.twolocal`, `C4.twolocal_hamiltonian`, `IsTwoLocal.toUpperTri`: $2$-locality of $H$.
* `exists_groundState`: existence of a ground state over any finite spin index type.
* `C4.pipeline_correct_edb`, `C4.pipeline_correct_relevant`, `C4.pipeline_correct_relevant_edb`,
  `C4.pipeline_correct_aux`, `C4.pipeline_correct_atoms`: Theorem 2 (Correspondence).
-/

public section

namespace Papers.arxiv_2608_04645

universe u v w

/-- The `±1` integer value of a Boolean Ising spin (`true ↦ +1`, `false ↦ -1`). -/
def spinVal (b : Bool) : ℤ :=
  if b then 1 else -1

/-- `spinVal true = 1`. -/
@[simp]
theorem spinVal_true : spinVal true = 1 := by
  rfl

/-- `spinVal false = -1`. -/
@[simp]
theorem spinVal_false : spinVal false = -1 := by
  rfl

/-- Every spin squares to `1`. -/
@[simp]
theorem spinVal_mul_self (b : Bool) : spinVal b * spinVal b = 1 := by
  cases b <;> decide

/-- Integer indicator of a true spin (`1` if `true`, `0` if `false`). -/
def spinIndicator (b : Bool) : ℤ :=
  if b then 1 else 0

/-- Rational identity expressing `spinIndicator b` in terms of `spinVal b`. -/
theorem spinIndicator_cast_rat (b : Bool) :
    (spinIndicator b : ℚ) = (1 / 2 : ℚ) + (1 / 2 : ℚ) * (spinVal b : ℚ) := by
  cases b <;> norm_num [spinIndicator, spinVal]

namespace C4

/-- An Ising energy model over a spin index type `ι`. -/
structure Model (ι : Type u) where
  /-- Energy function mapping spin configurations to integers. -/
  energy : (ι → Bool) → ℤ

end C4

/-- A spin configuration `σ` is a ground state of `m` when it minimizes `m.energy`. -/
def IsGroundState {ι : Type u} (m : C4.Model ι) (σ : ι → Bool) : Prop :=
  ∀ τ : ι → Bool, m.energy σ ≤ m.energy τ

/-- Characterization of `IsGroundState`. -/
theorem isGroundState_iff {ι : Type u} (m : C4.Model ι) (σ : ι → Bool) :
    IsGroundState m σ ↔ ∀ τ : ι → Bool, m.energy σ ≤ m.energy τ :=
  Iff.rfl

/-- A rational spin function is 2-local in full-matrix form:
`f σ = c₀ + ∑_i h_i s_i + ∑_{i,j} J_{ij} s_i s_j`. -/
def IsTwoLocal {ι : Type u} (f : (ι → Bool) → ℚ) [Fintype ι] : Prop :=
  ∃ (c₀ : ℚ) (h : ι → ℚ) (J : ι → ι → ℚ), ∀ σ : ι → Bool,
    f σ = c₀ + (∑ i, h i * (spinVal (σ i) : ℚ))
      + (∑ i, ∑ j, J i j * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ))

/-- A rational spin function is 2-local in strict upper-triangular form (Section 2.3):
`f σ = c₀ + ∑_i h_i s_i + ∑_{i < j} J_{ij} s_i s_j`. -/
def IsTwoLocalUpperTri {ι : Type u} (f : (ι → Bool) → ℚ) [Fintype ι] [LinearOrder ι] : Prop :=
  ∃ (c₀ : ℚ) (h : ι → ℚ) (J : ι → ι → ℚ), ∀ σ : ι → Bool,
    f σ = c₀ + (∑ i, h i * (spinVal (σ i) : ℚ))
      + (∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
          J i j * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ))

/-- Folding diagonal terms into `c₀` and lower-triangular couplings into the upper triangle
converts full-matrix 2-locality into strict upper-triangular 2-locality (Section 2.3). -/
theorem IsTwoLocal.toUpperTri {ι : Type u} (f : (ι → Bool) → ℚ) [Fintype ι] [LinearOrder ι]
    (hf : IsTwoLocal f) : IsTwoLocalUpperTri f := by
  obtain ⟨c₀, h, J, heq⟩ := hf
  refine ⟨c₀ + ∑ i, J i i, h, fun i j ↦ J i j + J j i, fun σ ↦ ?_⟩
  rw [heq σ]
  have hsplit :
      (∑ i : ι, ∑ j : ι, J i j * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ)) =
      (∑ i : ι, J i i) +
        (∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·),
          (J i j + J j i) * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ)) := by
    have hrow : ∀ i : ι,
        (∑ j : ι, J i j * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ)) =
          J i i +
            (∑ j ∈ Finset.univ.filter (i < ·),
              J i j * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ)) +
            (∑ j ∈ Finset.univ.filter (· < i),
              J i j * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ)) := by
      intro i
      have hunion :
          (Finset.univ : Finset ι) =
            insert i (Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i)) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy j i with hlt | rfl | hgt
        · exact Or.inr (Or.inr hlt)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hgt)
      have hnotmem : i ∉ Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i) := by
        simp
      have hdisj : Disjoint (Finset.univ.filter (i < ·)) (Finset.univ.filter (· < i)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        exact lt_asymm (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
      conv_lhs => rw [hunion]
      rw [Finset.sum_insert hnotmem, Finset.sum_union hdisj]
      have hdiag : J i i * (spinVal (σ i) : ℚ) * (spinVal (σ i) : ℚ) = J i i := by
        have hs : (spinVal (σ i) : ℚ) * (spinVal (σ i) : ℚ) = 1 := by
          exact_mod_cast spinVal_mul_self (σ i)
        calc
          J i i * (spinVal (σ i) : ℚ) * (spinVal (σ i) : ℚ)
              = J i i * ((spinVal (σ i) : ℚ) * (spinVal (σ i) : ℚ)) := by ring
          _ = J i i * 1 := by rw [hs]
          _ = J i i := mul_one _
      rw [hdiag]
      ring
    have hlow :
        (∑ i : ι, ∑ j ∈ Finset.univ.filter (· < i),
          J i j * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ)) =
        (∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·),
          J j i * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ)) := by
      have h1 :
          (∑ i : ι, ∑ j ∈ Finset.univ.filter (· < i),
            J i j * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ)) =
          ∑ i : ι, ∑ j : ι,
            if j < i then J i j * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_filter]
      have h2 :
          (∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·),
            J j i * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ)) =
          ∑ i : ι, ∑ j : ι,
            if i < j then J j i * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_filter]
      rw [h1, h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i < j <;> simp [hij]
      ring
    calc
      (∑ i : ι, ∑ j : ι, J i j * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ))
          = ∑ i : ι, (J i i +
              (∑ j ∈ Finset.univ.filter (i < ·),
                J i j * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ)) +
              (∑ j ∈ Finset.univ.filter (· < i),
                J i j * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ))) :=
            Finset.sum_congr rfl fun i _ ↦ hrow i
      _ = (∑ i : ι, J i i) +
            (∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·),
              J i j * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ)) +
            (∑ i : ι, ∑ j ∈ Finset.univ.filter (· < i),
              J i j * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ)) := by
            simp only [Finset.sum_add_distrib]
      _ = (∑ i : ι, J i i) +
            ((∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·),
              J i j * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ)) +
            (∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·),
              J j i * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ))) := by
            rw [hlow]; ring
      _ = (∑ i : ι, J i i) +
            ∑ i : ι, ∑ j ∈ Finset.univ.filter (i < ·),
              (J i j + J j i) * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ) := by
            congr 1
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
  rw [hsplit]
  ring

/-- Ground states always exist over any finite spin space. -/
theorem exists_groundState {ι : Type u} (m : C4.Model ι) [Finite ι] :
    ∃ σ : ι → Bool, IsGroundState m σ := by
  classical
  have := Fintype.ofFinite ι
  have hne : (Finset.univ : Finset (ι → Bool)).Nonempty :=
    ⟨fun _ ↦ false, Finset.mem_univ _⟩
  obtain ⟨σ, _, hmin⟩ := Finset.exists_min_image Finset.univ m.energy hne
  exact ⟨σ, fun τ ↦ hmin τ (Finset.mem_univ τ)⟩

namespace C4

/-! ### Closure properties of `IsTwoLocal` -/

/-- Constant functions are 2-local. -/
theorem isTwoLocal_const {ι : Type u} (c : ℚ) [Fintype ι] :
    IsTwoLocal (fun _ : ι → Bool ↦ c) :=
  ⟨c, fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ by simp⟩

/-- A single-spin linear term `a * spinVal (σ k)` is 2-local. -/
theorem isTwoLocal_linear {ι : Type u} (k : ι) (a : ℚ) [Fintype ι] :
    IsTwoLocal (fun σ : ι → Bool ↦ a * (spinVal (σ k) : ℚ)) := by
  classical
  refine ⟨0, fun i ↦ if i = k then a else 0, fun _ _ ↦ 0, fun σ ↦ ?_⟩
  simp

/-- A pairwise spin product `a * spinVal (σ k) * spinVal (σ l)` is 2-local. -/
theorem isTwoLocal_pair {ι : Type u} (k l : ι) (a : ℚ) [Fintype ι] :
    IsTwoLocal (fun σ : ι → Bool ↦ a * (spinVal (σ k) : ℚ) * (spinVal (σ l) : ℚ)) := by
  classical
  refine ⟨0, fun _ ↦ 0, fun i j ↦ if i = k ∧ j = l then a else 0, fun σ ↦ ?_⟩
  have hsum :
      (∑ i : ι, ∑ j : ι,
        (if i = k ∧ j = l then a else 0) * (spinVal (σ i) : ℚ) * (spinVal (σ j) : ℚ)) =
      a * (spinVal (σ k) : ℚ) * (spinVal (σ l) : ℚ) := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single l]
      · simp
      · intro j _ hjl; simp [hjl]
      · intro hl; exact False.elim (hl (Finset.mem_univ l))
    · intro i _ hik
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hik]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  dsimp only
  rw [hsum]
  simp

/-- Sum of two 2-local functions is 2-local. -/
theorem isTwoLocal_add {ι : Type u} (f g : (ι → Bool) → ℚ) [Fintype ι]
    (hf : IsTwoLocal f) (hg : IsTwoLocal g) :
    IsTwoLocal (fun σ ↦ f σ + g σ) := by
  obtain ⟨c₁, h₁, J₁, he₁⟩ := hf
  obtain ⟨c₂, h₂, J₂, he₂⟩ := hg
  refine ⟨c₁ + c₂, fun i ↦ h₁ i + h₂ i, fun i j ↦ J₁ i j + J₂ i j, fun σ ↦ ?_⟩
  dsimp only
  rw [he₁ σ, he₂ σ]
  simp only [add_mul, Finset.sum_add_distrib]
  ring

/-- Scalar multiple of a 2-local function is 2-local. -/
theorem isTwoLocal_smul {ι : Type u} (a : ℚ) {f : (ι → Bool) → ℚ} [Fintype ι]
    (hf : IsTwoLocal f) :
    IsTwoLocal (fun σ ↦ a * f σ) := by
  obtain ⟨c, h, J, he⟩ := hf
  refine ⟨a * c, fun i ↦ a * h i, fun i j ↦ a * J i j, fun σ ↦ ?_⟩
  dsimp only
  rw [he σ]
  simp only [mul_add, Finset.mul_sum, mul_assoc]

/-- Finite sums of 2-local functions are 2-local. -/
theorem isTwoLocal_sum {ι : Type u} {α : Type*}
    (s : Finset α) (f : α → (ι → Bool) → ℚ) [Fintype ι]
    (hf : ∀ x ∈ s, IsTwoLocal (f x)) :
    IsTwoLocal (fun σ ↦ ∑ x ∈ s, f x σ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isTwoLocal_const (ι := ι) 0
  | insert x s hx ih =>
    have h1 : IsTwoLocal (f x) := hf x (Finset.mem_insert_self x s)
    have h2 : IsTwoLocal (fun σ ↦ ∑ y ∈ s, f y σ) :=
      ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)
    have heq : (fun σ ↦ ∑ y ∈ insert x s, f y σ) = (fun σ ↦ f x σ + ∑ y ∈ s, f y σ) := by
      funext σ
      exact Finset.sum_insert hx
    rw [heq]
    exact isTwoLocal_add _ _ h1 h2

/-! ### Binary Horn Implication Gates (Table 1) -/

/-- Fact (`0`-IMPLY) gate energy `-5 * s_h` (Table 1: floor `-5`, violation `+5`, gap `10`). -/
def factGate (sh : Bool) : ℤ :=
  -5 * spinVal sh

/-- `1`-IMPLY gate energy `s_b - s_h - s_b * s_h` (Table 1: floor `-1`, violation `+3`, gap `4`). -/
def imply1Gate (sb sh : Bool) : ℤ :=
  spinVal sb - spinVal sh - spinVal sb * spinVal sh

/-- `2`-IMPLY gate energy with ancilla `sz` (Table 1: floor `-2`, violation `+2`, gap `4`):
`s_z - s_h + s_l * s_r - s_z * s_l - s_z * s_r - s_z * s_h`. -/
def imply2Gate (sl sr sh sz : Bool) : ℤ :=
  spinVal sz - spinVal sh + spinVal sl * spinVal sr
    - spinVal sz * spinVal sl - spinVal sz * spinVal sr - spinVal sz * spinVal sh

/-- Exact Table 1 values for `factGate`. -/
theorem factGate_spec (sh : Bool) :
    (sh = true → factGate sh = -5) ∧ (sh = false → factGate sh = 5) := by
  cases sh <;> decide

/-- Exact Table 1 values for `imply1Gate`. -/
theorem imply1Gate_spec (sb sh : Bool) :
    ((sb = true → sh = true) → imply1Gate sb sh = -1) ∧
    (sb = true → sh = false → imply1Gate sb sh = 3) := by
  cases sb <;> cases sh <;> decide

/-- `imply2Gate` is bounded below by its floor `-2` for all spin and ancilla values. -/
theorem imply2Gate_ge_floor (sl sr sh sz : Bool) :
    -2 ≤ imply2Gate sl sr sh sz := by
  cases sl <;> cases sr <;> cases sh <;> cases sz <;> decide

/-- On the unique violating assignment `(l=T, r=T, h=F)`, `imply2Gate` equals `+2` for every
ancilla value (gap `Δ = 4` above floor `-2`). -/
theorem imply2Gate_violated (sz : Bool) :
    imply2Gate true true false sz = 2 := by
  cases sz <;> decide

/-- Optimal ancilla witness `sz = sl && sr`: whenever `(sl, sr, sh)` satisfies the `2`-IMPLY rule,
`imply2Gate sl sr sh (sl && sr) = -2`. -/
theorem imply2Gate_opt (sl sr sh : Bool) (hsat : (sl = true ∧ sr = true) → sh = true) :
    imply2Gate sl sr sh (sl && sr) = -2 := by
  cases sl <;> cases sr <;> cases sh <;> simp_all [imply2Gate, spinVal]

/-- Ancilla tie (left case): when `h = T, l = T, r = F`, both ancilla values achieve floor `-2`. -/
theorem imply2Gate_ancilla_tie_left (sz : Bool) :
    imply2Gate true false true sz = -2 := by
  cases sz <;> decide

/-- Ancilla tie (right case): when `h = T, l = F, r = T`, both ancilla values achieve floor `-2`. -/
theorem imply2Gate_ancilla_tie_right (sz : Bool) :
    imply2Gate false true true sz = -2 := by
  cases sz <;> decide

/-! ### Clause-Level Gate Assignment and Stage 4 Hamiltonian -/

/-- Canonical, order-independent gate energy for a clause `c` under spin configuration `σ`.
For a binary Horn clause with positive atom `h` and negative atoms `bs` (`|bs| ≤ 2`), this
computes `factGate`, `imply1Gate`, or `imply2Gate` using ancilla spin `σ (.inr c)`. -/
def clauseEnergy {S : Signature.{u, v, w}}
    (c : Clause S) (σ : GroundAtom S ⊕ Clause S → Bool) : ℤ :=
  let pos := C3.posAtoms c
  let neg := C3.negAtoms c
  let sh : ℤ := ∑ h ∈ pos, spinVal (σ (.inl h))
  match pos.card, neg.card with
  | 1, 0 => -5 * sh
  | 1, 1 =>
      let sb : ℤ := ∑ b ∈ neg, spinVal (σ (.inl b))
      sb - sh - sb * sh
  | 1, 2 =>
      let sz : ℤ := spinVal (σ (.inr c))
      let ssum : ℤ := ∑ b ∈ neg, spinVal (σ (.inl b))
      let sprod : ℤ := ∏ b ∈ neg, spinVal (σ (.inl b))
      sz - sh + sprod - sz * ssum - sz * sh
  | _, _ => 0

/-- Gate floor of a clause `c` (`-5` for Fact, `-1` for `1`-IMPLY, `-2` for `2`-IMPLY). -/
def clauseFloor {S : Signature.{u, v, w}}
    (c : Clause S) : ℤ :=
  match (C3.posAtoms c).card, (C3.negAtoms c).card with
  | 1, 0 => -5
  | 1, 1 => -1
  | 1, 2 => -2
  | _, _ => 0

/-- Optimal ancilla value for a clause `c` given atom spins `α : GroundAtom S → Bool`:
`true` iff every negative atom of `c` is true (for `2`-IMPLY, equals `l && r`). -/
def optimalAncilla {S : Signature.{u, v, w}}
    (α : GroundAtom S → Bool) (c : Clause S) : Bool :=
  decide (∀ b ∈ C3.negAtoms c, α b = true)

/-- On a Fact rule (`gr.body = ∅`), `clauseEnergy` equals `factGate`. -/
theorem clauseEnergy_ruleToClause_zero {S : Signature.{u, v, w}}
    (gr : GroundBinaryRule S) (h0 : gr.body = ∅)
    (σ : GroundAtom S ⊕ Clause S → Bool) :
    clauseEnergy (C3.ruleToClause gr) σ = factGate (σ (.inl gr.head)) := by
  simp [clauseEnergy, factGate, h0]

/-- On a Fact rule (`gr.body = ∅`), `clauseFloor` equals `-5`. -/
theorem clauseFloor_ruleToClause_zero {S : Signature.{u, v, w}}
    (gr : GroundBinaryRule S) (h0 : gr.body = ∅) :
    clauseFloor (C3.ruleToClause gr) = -5 := by
  simp [clauseFloor, h0]

/-- On a `1`-IMPLY rule (`gr.body = {b}`), `clauseEnergy` equals `imply1Gate`. -/
theorem clauseEnergy_ruleToClause_one {S : Signature.{u, v, w}}
    (gr : GroundBinaryRule S) {b : GroundAtom S} (h1 : gr.body = {b})
    (σ : GroundAtom S ⊕ Clause S → Bool) :
    clauseEnergy (C3.ruleToClause gr) σ = imply1Gate (σ (.inl b)) (σ (.inl gr.head)) := by
  simp [clauseEnergy, imply1Gate, h1]

/-- On a `1`-IMPLY rule (`gr.body = {b}`), `clauseFloor` equals `-1`. -/
theorem clauseFloor_ruleToClause_one {S : Signature.{u, v, w}}
    (gr : GroundBinaryRule S) {b : GroundAtom S} (h1 : gr.body = {b}) :
    clauseFloor (C3.ruleToClause gr) = -1 := by
  simp [clauseFloor, h1]

/-- On a `2`-IMPLY rule (`gr.body = {l, r}` with `l ≠ r`), `clauseEnergy` equals `imply2Gate`. -/
theorem clauseEnergy_ruleToClause_two {S : Signature.{u, v, w}}
    (gr : GroundBinaryRule S) {l r : GroundAtom S} (hne : l ≠ r) (h2 : gr.body = {l, r})
    (σ : GroundAtom S ⊕ Clause S → Bool) :
    clauseEnergy (C3.ruleToClause gr) σ =
      imply2Gate (σ (.inl l)) (σ (.inl r)) (σ (.inl gr.head)) (σ (.inr (C3.ruleToClause gr))) := by
  have hcard : ({l, r} : Finset (GroundAtom S)).card = 2 := Finset.card_pair hne
  simp only [clauseEnergy, C3.posAtoms_ruleToClause, C3.negAtoms_ruleToClause, h2,
    Finset.card_singleton, hcard, Finset.sum_singleton, Finset.sum_pair hne,
    Finset.prod_pair hne, imply2Gate]
  ring

/-- On a `2`-IMPLY rule (`gr.body = {l, r}` with `l ≠ r`), `clauseFloor` equals `-2`. -/
theorem clauseFloor_ruleToClause_two {S : Signature.{u, v, w}}
    (gr : GroundBinaryRule S) {l r : GroundAtom S} (hne : l ≠ r) (h2 : gr.body = {l, r}) :
    clauseFloor (C3.ruleToClause gr) = -2 := by
  have hcard : ({l, r} : Finset (GroundAtom S)).card = 2 := Finset.card_pair hne
  simp [clauseFloor, h2, hcard]

/-- Helper: every `GroundBinaryRule` has body of size `0`, `1`, or `2`. -/
private theorem body_cases {S : Signature.{u, v, w}}
    (gr : GroundBinaryRule S) :
    gr.body = ∅ ∨ (∃ b, gr.body = {b}) ∨ (∃ l r, l ≠ r ∧ gr.body = {l, r}) := by
  have hle := gr.card_body_le
  rcases Nat.le_succ_iff.1 hle with hle1 | h2
  · rcases Nat.le_succ_iff.1 hle1 with h0 | h1
    · left
      exact Finset.card_eq_zero.1 (Nat.le_zero.1 h0)
    · right; left
      exact Finset.card_eq_one.1 h1
  · right; right
    obtain ⟨l, r, hne, hpair⟩ := Finset.card_eq_two.1 h2
    exact ⟨l, r, hne, hpair⟩

/-- Every clause of a ground binary program has gate energy at least its floor. -/
theorem clauseFloor_le_clauseEnergy {S : Signature.{u, v, w}}
    (gr : GroundBinaryRule S) (σ : GroundAtom S ⊕ Clause S → Bool) :
    clauseFloor (C3.ruleToClause gr) ≤ clauseEnergy (C3.ruleToClause gr) σ := by
  rcases body_cases gr with h0 | ⟨b, h1⟩ | ⟨l, r, hne, h2⟩
  · rw [clauseFloor_ruleToClause_zero gr h0, clauseEnergy_ruleToClause_zero gr h0]
    cases σ (.inl gr.head) <;> decide
  · rw [clauseFloor_ruleToClause_one gr h1, clauseEnergy_ruleToClause_one gr h1]
    cases σ (.inl b) <;> cases σ (.inl gr.head) <;> decide
  · rw [clauseFloor_ruleToClause_two gr hne h2, clauseEnergy_ruleToClause_two gr hne h2]
    exact imply2Gate_ge_floor _ _ _ _

/-- The interpretation (true-set) projected from the atom coordinates of a spin configuration. -/
def atomInterp {S : Signature.{u, v, w}}
    (σ : GroundAtom S ⊕ Clause S → Bool) : Interpretation S :=
  Finset.univ.filter fun g ↦ σ (.inl g) = true

/-- Membership in `atomInterp σ`. -/
@[simp]
theorem mem_atomInterp_iff {S : Signature.{u, v, w}}
    (σ : GroundAtom S ⊕ Clause S → Bool) (g : GroundAtom S) :
    g ∈ atomInterp σ ↔ σ (.inl g) = true := by
  simp [atomInterp]

/-- If `atomInterp σ` violates `ruleToClause gr`, then `clauseEnergy` rises by at least `4`
above `clauseFloor`. -/
theorem clauseFloor_add_four_le_of_not_sat {S : Signature.{u, v, w}}
    (gr : GroundBinaryRule S) (σ : GroundAtom S ⊕ Clause S → Bool)
    (hviol : ¬ clauseSat (atomInterp σ) (C3.ruleToClause gr)) :
    clauseFloor (C3.ruleToClause gr) + 4 ≤ clauseEnergy (C3.ruleToClause gr) σ := by
  rw [C3.clauseSat_ruleToClause_iff, GroundBinaryRule.satisfies_iff] at hviol
  push Not at hviol
  obtain ⟨hbody, hhead⟩ := hviol
  have hheadF : σ (.inl gr.head) = false := by
    cases h : σ (.inl gr.head) with
    | false => rfl
    | true => exact False.elim (hhead ((mem_atomInterp_iff σ gr.head).2 h))
  rcases body_cases gr with h0 | ⟨b, h1⟩ | ⟨l, r, hne, h2⟩
  · rw [clauseFloor_ruleToClause_zero gr h0, clauseEnergy_ruleToClause_zero gr h0, hheadF]
    decide
  · have hbT : σ (.inl b) = true :=
      (mem_atomInterp_iff σ b).1 (hbody b (by rw [h1]; exact Finset.mem_singleton_self b))
    rw [clauseFloor_ruleToClause_one gr h1, clauseEnergy_ruleToClause_one gr h1, hbT, hheadF]
    decide
  · have hlT : σ (.inl l) = true :=
      (mem_atomInterp_iff σ l).1 (hbody l (by rw [h2]; exact Finset.mem_insert_self l {r}))
    have hrT : σ (.inl r) = true :=
      (mem_atomInterp_iff σ r).1
        (hbody r (by rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self r)))
    rw [clauseFloor_ruleToClause_two gr hne h2, clauseEnergy_ruleToClause_two gr hne h2,
      hlT, hrT, hheadF, imply2Gate_violated]
    decide

/-- Extend an interpretation `I` to a full spin configuration using optimal ancillas. -/
def optConfig {S : Signature.{u, v, w}}
    (I : Interpretation S) : GroundAtom S ⊕ Clause S → Bool
  | .inl g => interpAssign I g
  | .inr c => optimalAncilla (interpAssign I) c

/-- Atom coordinate of `optConfig I`. -/
@[simp]
theorem optConfig_inl {S : Signature.{u, v, w}}
    (I : Interpretation S) (g : GroundAtom S) :
    optConfig I (.inl g) = interpAssign I g := by
  rfl

/-- When `I` satisfies `ruleToClause gr`, `optConfig I` attains `clauseFloor`. -/
theorem clauseEnergy_optConfig_eq_floor {S : Signature.{u, v, w}}
    (I : Interpretation S) (gr : GroundBinaryRule S)
    (hsat : clauseSat I (C3.ruleToClause gr)) :
    clauseEnergy (C3.ruleToClause gr) (optConfig I) = clauseFloor (C3.ruleToClause gr) := by
  rw [C3.clauseSat_ruleToClause_iff, GroundBinaryRule.satisfies_iff] at hsat
  rcases body_cases gr with h0 | ⟨b, h1⟩ | ⟨l, r, hne, h2⟩
  · rw [clauseFloor_ruleToClause_zero gr h0, clauseEnergy_ruleToClause_zero gr h0]
    have hh : gr.head ∈ I := hsat fun _ hb ↦ by
      rw [h0] at hb
      exact False.elim (Finset.notMem_empty _ hb)
    simp [optConfig, factGate, hh]
  · rw [clauseFloor_ruleToClause_one gr h1, clauseEnergy_ruleToClause_one gr h1]
    have himp : (interpAssign I b = true → interpAssign I gr.head = true) := by
      intro hb
      have hbI : b ∈ I := by simpa using hb
      have hhI : gr.head ∈ I := hsat fun x hx ↦ by
        rw [h1, Finset.mem_singleton] at hx
        rwa [hx]
      simpa using hhI
    exact (imply1Gate_spec (interpAssign I b) (interpAssign I gr.head)).1 himp
  · rw [clauseFloor_ruleToClause_two gr hne h2, clauseEnergy_ruleToClause_two gr hne h2]
    have hanc : optConfig I (.inr (C3.ruleToClause gr)) =
        (interpAssign I l && interpAssign I r) := by
      dsimp only [optConfig, optimalAncilla]
      rw [C3.negAtoms_ruleToClause, h2]
      apply Bool.eq_iff_iff.2
      simp only [decide_eq_true_eq, Bool.and_eq_true, Finset.mem_insert, Finset.mem_singleton,
        forall_eq_or_imp, forall_eq]
    have himp : (interpAssign I l = true ∧ interpAssign I r = true) →
        interpAssign I gr.head = true := by
      rintro ⟨hl, hr⟩
      have hlI : l ∈ I := by simpa using hl
      have hrI : r ∈ I := by simpa using hr
      have hhI : gr.head ∈ I := hsat fun x hx ↦ by
        rw [h2, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      simpa using hhI
    change imply2Gate (interpAssign I l) (interpAssign I r) (interpAssign I gr.head)
      (optConfig I (.inr (C3.ruleToClause gr))) = -2
    rw [hanc]
    exact imply2Gate_opt _ _ _ himp

/-- Stage 4 integer-valued Ising model `C4.run`: sums scaled gate energies
over `φ` plus the cardinality field `∑_g spinIndicator (σ (.inl g))` (which differs from the
physical `ε = 1` Hamiltonian by the constant shift `|GroundAtom S| / 2`). -/
def run {S : Signature.{u, v, w}}
    (φ : CNF S) (W : ℤ) : Model (GroundAtom S ⊕ Clause S) where
  energy σ :=
    W * (∑ c ∈ φ, clauseEnergy c σ) +
      ∑ g : GroundAtom S, spinIndicator (σ (.inl g))

/-- The physical rational Hamiltonian of Stage 4 (Section 2.3 and Section 3.4) with gate weight
`W` and uniform atom field `ε / 2` on every ground atom spin. -/
def hamiltonian {S : Signature.{u, v, w}}
    (φ : CNF S) (W ε : ℚ) (σ : GroundAtom S ⊕ Clause S → Bool) : ℚ :=
  W * (∑ c ∈ φ, (clauseEnergy c σ : ℚ)) +
    (ε / 2) * (∑ g : GroundAtom S, (spinVal (σ (.inl g)) : ℚ))

/-- The atom-cardinality term in `C4.run` equals `(atomInterp σ).card`. -/
theorem sum_indicator_eq_card_atomInterp {S : Signature.{u, v, w}}
    (σ : GroundAtom S ⊕ Clause S → Bool) :
    (∑ g : GroundAtom S, spinIndicator (σ (.inl g))) = ((atomInterp σ).card : ℤ) := by
  simp [atomInterp, spinIndicator, Finset.sum_boole]

/-- At zero gate weight `W = 0`, `(C4.run φ 0).energy σ` reduces to the atom cardinality
`((atomInterp σ).card : ℤ)`. -/
@[simp]
theorem run_energy_zero {S : Signature.{u, v, w}}
    (φ : CNF S) (σ : GroundAtom S ⊕ Clause S → Bool) :
    (run φ 0).energy σ = ((atomInterp σ).card : ℤ) := by
  simp [run, sum_indicator_eq_card_atomInterp]

/-- Rational sum identity relating `∑ g, spinIndicator (σ (.inl g))` to
`∑ g, spinVal (σ (.inl g))`. -/
private theorem sum_spinIndicator_cast_rat {S : Signature.{u, v, w}}
    (σ : GroundAtom S ⊕ Clause S → Bool) :
    (∑ g : GroundAtom S, (spinIndicator (σ (.inl g)) : ℚ)) =
      (Fintype.card (GroundAtom S) : ℚ) / 2 +
        (1 / 2 : ℚ) * (∑ g : GroundAtom S, (spinVal (σ (.inl g)) : ℚ)) := by
  calc
    (∑ g : GroundAtom S, (spinIndicator (σ (.inl g)) : ℚ))
        = ∑ g : GroundAtom S, ((1 / 2 : ℚ) + (1 / 2 : ℚ) * (spinVal (σ (.inl g)) : ℚ)) :=
          Finset.sum_congr rfl fun g _ ↦ spinIndicator_cast_rat (σ (.inl g))
    _ = (∑ _g : GroundAtom S, (1 / 2 : ℚ)) +
          ∑ g : GroundAtom S, (1 / 2 : ℚ) * (spinVal (σ (.inl g)) : ℚ) :=
          Finset.sum_add_distrib
    _ = (Fintype.card (GroundAtom S) : ℚ) / 2 +
          (1 / 2 : ℚ) * (∑ g : GroundAtom S, (spinVal (σ (.inl g)) : ℚ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
          ring

/-- At `ε = 1` and integer weight `W`, the physical Hamiltonian differs from `(C4.run φ W).energy`
by the configuration-independent constant `-|GroundAtom S| / 2`. -/
theorem hamiltonian_one_eq_energy_sub {S : Signature.{u, v, w}}
    (φ : CNF S) (W : ℤ) (σ : GroundAtom S ⊕ Clause S → Bool) :
    hamiltonian φ (W : ℚ) 1 σ =
      ((run φ W).energy σ : ℚ) - (Fintype.card (GroundAtom S) : ℚ) / 2 := by
  simp only [hamiltonian, run, Int.cast_add, Int.cast_mul, Int.cast_sum]
  rw [sum_spinIndicator_cast_rat σ]
  ring

/-- For any satisfying interpretation `I` of `C3.run P`, the physical Hamiltonian at `optConfig I`
equals `W * ∑ c ∈ C3.run P, clauseFloor c + ε * (|I| - |GroundAtom S| / 2)` (Section 3.5). -/
theorem hamiltonian_optConfig_of_sat {S : Signature.{u, v, w}}
    (P : GroundBinaryProgram S) (I : Interpretation S) (hI : Sat I (C3.run P))
    (W ε : ℚ) :
    hamiltonian (C3.run P) W ε (optConfig I) =
      W * (∑ c ∈ C3.run P, (clauseFloor c : ℚ)) +
        ε * ((I.card : ℚ) - (Fintype.card (GroundAtom S) : ℚ) / 2) := by
  unfold hamiltonian
  have hsum : ∑ c ∈ C3.run P, (clauseEnergy c (optConfig I) : ℚ) =
      ∑ c ∈ C3.run P, (clauseFloor c : ℚ) := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    obtain ⟨gr, hgr, rfl⟩ := C3.mem_run_iff.1 hc
    have hsat := (sat_iff I (C3.run P)).1 hI (C3.ruleToClause gr) hc
    exact_mod_cast clauseEnergy_optConfig_eq_floor I gr hsat
  have hspin : (∑ g : GroundAtom S, (spinVal (optConfig I (.inl g)) : ℚ)) =
      2 * (I.card : ℚ) - (Fintype.card (GroundAtom S) : ℚ) := by
    have hind := sum_spinIndicator_cast_rat (optConfig I)
    have hcard : (∑ g : GroundAtom S, (spinIndicator (optConfig I (.inl g)) : ℚ)) =
        (I.card : ℚ) := by
      have h1 : (∑ g : GroundAtom S, spinIndicator (optConfig I (.inl g))) =
          ((atomInterp (optConfig I)).card : ℤ) :=
        sum_indicator_eq_card_atomInterp (optConfig I)
      have h2 : atomInterp (optConfig I) = I := by
        ext g
        simp [atomInterp, optConfig]
      rw [h2] at h1
      exact_mod_cast h1
    linarith
  rw [hsum, hspin]
  ring

/-- Ground states of the physical `ε = 1` Hamiltonian coincide identically with ground states of
`C4.run φ W`. -/
theorem isGroundState_hamiltonian_one_iff {S : Signature.{u, v, w}}
    (φ : CNF S) (W : ℤ) (σ : GroundAtom S ⊕ Clause S → Bool) :
    (∀ τ, hamiltonian φ (W : ℚ) 1 σ ≤ hamiltonian φ (W : ℚ) 1 τ) ↔
      IsGroundState (run φ W) σ := by
  rw [isGroundState_iff]
  constructor
  · intro h τ
    have hq := h τ
    rw [hamiltonian_one_eq_energy_sub, hamiltonian_one_eq_energy_sub] at hq
    exact_mod_cast (sub_le_sub_iff_right _).1 hq
  · intro h τ
    rw [hamiltonian_one_eq_energy_sub, hamiltonian_one_eq_energy_sub]
    have hq : ((run φ W).energy σ : ℚ) ≤ ((run φ W).energy τ : ℚ) := by
      exact_mod_cast h τ
    linarith

/-- Exact energy of `optConfig I` when `I` satisfies `C3.run P`. -/
theorem energy_optConfig_of_sat {S : Signature.{u, v, w}}
    (P : GroundBinaryProgram S) (W : ℤ) (I : Interpretation S)
    (hI : Sat I (C3.run P)) :
    (run (C3.run P) W).energy (optConfig I) =
      W * (∑ c ∈ C3.run P, clauseFloor c) + (I.card : ℤ) := by
  have hsum : (∑ c ∈ C3.run P, clauseEnergy c (optConfig I)) =
      ∑ c ∈ C3.run P, clauseFloor c := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    obtain ⟨gr, _, rfl⟩ := C3.mem_run_iff.1 hc
    exact clauseEnergy_optConfig_eq_floor I gr ((sat_iff I (C3.run P)).1 hI _ hc)
  have hcard : atomInterp (optConfig I) = I := by
    ext g
    simp [atomInterp, optConfig]
  simp only [run, hsum, sum_indicator_eq_card_atomInterp, hcard]

/-- Theorem 1 (Ising Encoding, $\varepsilon$-minimality): for any ground binary program `P` and
weight `W > N ≥ |M_P(∅)|`,
every ground state of `C4.run (C3.run P) W` projects onto the minimal Herbrand model of `P`. -/
theorem encode {S : Signature.{u, v, w}}
    (P : GroundBinaryProgram S) (N : ℕ) (W : ℤ)
    (hN : (minimalModel (GroundBinaryProgram.toProgram P) ∅).card ≤ N)
    (hW : (N : ℤ) < W)
    (σ : GroundAtom S ⊕ Clause S → Bool)
    (hs : IsGroundState (run (C3.run P) W) σ) :
    ∀ g : GroundAtom S,
      σ (.inl g) = true ↔ g ∈ minimalModel (GroundBinaryProgram.toProgram P) ∅ := by
  let M := minimalModel (GroundBinaryProgram.toProgram P) ∅
  let I := atomInterp σ
  let F : ℤ := ∑ c ∈ C3.run P, clauseFloor c
  have hminOnes : IsMinOnes (C3.run P) M := C3.minOnes P
  have hMsat : Sat M (C3.run P) := ((isMinOnes_iff _ _).1 hminOnes).1
  have hWpos : 0 < W := by omega
  have hle : (run (C3.run P) W).energy σ ≤ W * F + (M.card : ℤ) := by
    rw [← energy_optConfig_of_sat P W M hMsat]
    exact (isGroundState_iff _ _).1 hs (optConfig M)
  have hfloor : ∀ c ∈ C3.run P, clauseFloor c ≤ clauseEnergy c σ := by
    intro c hc
    obtain ⟨gr, _, rfl⟩ := C3.mem_run_iff.1 hc
    exact clauseFloor_le_clauseEnergy gr σ
  -- Step 1: `I` must satisfy `C3.run P`, otherwise a violated gate adds at least `4W > N ≥ |M|`.
  have hIsat : Sat I (C3.run P) := by
    by_contra hnot
    rw [sat_iff] at hnot
    push Not at hnot
    obtain ⟨c₀, hc₀, hviol⟩ := hnot
    obtain ⟨gr₀, _, rfl⟩ := C3.mem_run_iff.1 hc₀
    have hgap : clauseFloor (C3.ruleToClause gr₀) + 4 ≤ clauseEnergy (C3.ruleToClause gr₀) σ :=
      clauseFloor_add_four_le_of_not_sat gr₀ σ hviol
    have hsum_ge : F + 4 ≤ ∑ c ∈ C3.run P, clauseEnergy c σ := by
      have h1 := Finset.add_sum_erase (C3.run P) (fun c ↦ clauseEnergy c σ) hc₀
      have h2 := Finset.add_sum_erase (C3.run P) clauseFloor hc₀
      have hrest : ∑ c ∈ (C3.run P).erase (C3.ruleToClause gr₀), clauseFloor c ≤
          ∑ c ∈ (C3.run P).erase (C3.ruleToClause gr₀), clauseEnergy c σ :=
        Finset.sum_le_sum fun c hc ↦ hfloor c (Finset.mem_of_mem_erase hc)
      dsimp only [F]
      linarith
    have henergy_ge : W * (F + 4) ≤ (run (C3.run P) W).energy σ := by
      change W * (F + 4) ≤ W * (∑ c ∈ C3.run P, clauseEnergy c σ) +
        ∑ g : GroundAtom S, spinIndicator (σ (.inl g))
      rw [sum_indicator_eq_card_atomInterp]
      have hmul : W * (F + 4) ≤ W * ∑ c ∈ C3.run P, clauseEnergy c σ :=
        mul_le_mul_of_nonneg_left hsum_ge hWpos.le
      have hcard0 : (0 : ℤ) ≤ ((atomInterp σ).card : ℤ) := Int.natCast_nonneg _
      linarith
    have hMleN : (M.card : ℤ) ≤ (N : ℤ) := Int.ofNat_le.2 hN
    nlinarith
  -- Step 2: Among satisfying interpretations, `M` is the unique cardinality minimum.
  have hIcard_le : I.card ≤ M.card := by
    have hsum_ge : F ≤ ∑ c ∈ C3.run P, clauseEnergy c σ :=
      Finset.sum_le_sum hfloor
    have henergy_ge : W * F + (I.card : ℤ) ≤ (run (C3.run P) W).energy σ := by
      change W * F + (I.card : ℤ) ≤ W * (∑ c ∈ C3.run P, clauseEnergy c σ) +
        ∑ g : GroundAtom S, spinIndicator (σ (.inl g))
      rw [sum_indicator_eq_card_atomInterp]
      have hmul : W * F ≤ W * ∑ c ∈ C3.run P, clauseEnergy c σ :=
        mul_le_mul_of_nonneg_left hsum_ge hWpos.le
      linarith
    have hleZ : (I.card : ℤ) ≤ (M.card : ℤ) := by linarith
    exact Int.ofNat_le.1 hleZ
  have hIM : I = M := by
    by_contra hne
    have hlt : M.card < I.card := ((isMinOnes_iff _ _).1 hminOnes).2 I hIsat hne
    omega
  intro g
  change σ (.inl g) = true ↔ g ∈ M
  rw [← mem_atomInterp_iff σ g]
  change g ∈ I ↔ g ∈ M
  rw [hIM]

/-- General-`ε` Theorem 1 for the physical rational Hamiltonian `C4.hamiltonian` (Section 3.4):
whenever `ε > 0`, `W > 0`, and `ε * N < 4 * W` (in particular whenever `ε * N < W`), every
ground state of `C4.hamiltonian (C3.run P) W ε` projects onto `minimalModel P.toProgram ∅`. -/
theorem encode_hamiltonian {S : Signature.{u, v, w}}
    (P : GroundBinaryProgram S) (N : ℕ) (W ε : ℚ)
    (hN : (minimalModel (GroundBinaryProgram.toProgram P) ∅).card ≤ N)
    (hε : 0 < ε) (hWpos : 0 < W) (hgap : ε * (N : ℚ) < 4 * W)
    (σ : GroundAtom S ⊕ Clause S → Bool)
    (hs : ∀ τ, hamiltonian (C3.run P) W ε σ ≤ hamiltonian (C3.run P) W ε τ) :
    ∀ g : GroundAtom S,
      σ (.inl g) = true ↔ g ∈ minimalModel (GroundBinaryProgram.toProgram P) ∅ := by
  let M := minimalModel (GroundBinaryProgram.toProgram P) ∅
  let I := atomInterp σ
  let F : ℚ := ∑ c ∈ C3.run P, (clauseFloor c : ℚ)
  let C0 : ℚ := ε * ((Fintype.card (GroundAtom S) : ℚ) / 2)
  have hham_eq : ∀ τ : GroundAtom S ⊕ Clause S → Bool,
      hamiltonian (C3.run P) W ε τ =
        W * (∑ c ∈ C3.run P, (clauseEnergy c τ : ℚ)) + ε * ((atomInterp τ).card : ℚ) - C0 := by
    intro τ
    have hfield :
        (∑ g : GroundAtom S, (spinVal (τ (.inl g)) : ℚ)) =
          2 * ((atomInterp τ).card : ℚ) - (Fintype.card (GroundAtom S) : ℚ) := by
      have hind := sum_spinIndicator_cast_rat τ
      have hcard :
          (∑ g : GroundAtom S, (spinIndicator (τ (.inl g)) : ℚ)) =
            ((atomInterp τ).card : ℚ) := by
        have hZ := sum_indicator_eq_card_atomInterp τ
        exact_mod_cast hZ
      linarith
    simp only [hamiltonian, C0, hfield]
    ring
  have hminOnes : IsMinOnes (C3.run P) M := C3.minOnes P
  have hMsat : Sat M (C3.run P) := ((isMinOnes_iff _ _).1 hminOnes).1
  have hopt : hamiltonian (C3.run P) W ε (optConfig M) = W * F + ε * (M.card : ℚ) - C0 := by
    rw [hham_eq (optConfig M)]
    have hsum : (∑ c ∈ C3.run P, (clauseEnergy c (optConfig M) : ℚ)) = F := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      obtain ⟨gr, _, rfl⟩ := C3.mem_run_iff.1 hc
      exact_mod_cast clauseEnergy_optConfig_eq_floor M gr ((sat_iff M (C3.run P)).1 hMsat _ hc)
    have hcard : atomInterp (optConfig M) = M := by
      ext g; simp [atomInterp, optConfig]
    rw [hsum, hcard]
  have hle : hamiltonian (C3.run P) W ε σ ≤ W * F + ε * (M.card : ℚ) - C0 := by
    rw [← hopt]
    exact hs (optConfig M)
  have hfloor : ∀ c ∈ C3.run P, (clauseFloor c : ℚ) ≤ (clauseEnergy c σ : ℚ) := by
    intro c hc
    obtain ⟨gr, _, rfl⟩ := C3.mem_run_iff.1 hc
    exact_mod_cast clauseFloor_le_clauseEnergy gr σ
  have hIsat : Sat I (C3.run P) := by
    by_contra hnot
    rw [sat_iff] at hnot
    push Not at hnot
    obtain ⟨c₀, hc₀, hviol⟩ := hnot
    obtain ⟨gr₀, _, rfl⟩ := C3.mem_run_iff.1 hc₀
    have hgapc : (clauseFloor (C3.ruleToClause gr₀) : ℚ) + 4 ≤
        (clauseEnergy (C3.ruleToClause gr₀) σ : ℚ) := by
      exact_mod_cast clauseFloor_add_four_le_of_not_sat gr₀ σ hviol
    have hsum_ge : F + 4 ≤ ∑ c ∈ C3.run P, (clauseEnergy c σ : ℚ) := by
      have h1 := Finset.add_sum_erase (C3.run P) (fun c ↦ (clauseEnergy c σ : ℚ)) hc₀
      have h2 := Finset.add_sum_erase (C3.run P) (fun c ↦ (clauseFloor c : ℚ)) hc₀
      have hrest : ∑ c ∈ (C3.run P).erase (C3.ruleToClause gr₀), (clauseFloor c : ℚ) ≤
          ∑ c ∈ (C3.run P).erase (C3.ruleToClause gr₀), (clauseEnergy c σ : ℚ) :=
        Finset.sum_le_sum fun c hc ↦ hfloor c (Finset.mem_of_mem_erase hc)
      dsimp only [F]
      linarith
    have hσ_ge : W * (F + 4) - C0 ≤ hamiltonian (C3.run P) W ε σ := by
      rw [hham_eq σ]
      have hmul : W * (F + 4) ≤ W * ∑ c ∈ C3.run P, (clauseEnergy c σ : ℚ) :=
        mul_le_mul_of_nonneg_left hsum_ge hWpos.le
      have hcard0 : (0 : ℚ) ≤ ε * (I.card : ℚ) :=
        mul_nonneg hε.le (Nat.cast_nonneg _)
      linarith
    have hMN : (M.card : ℚ) ≤ (N : ℚ) := Nat.cast_le.2 hN
    have hεM : ε * (M.card : ℚ) ≤ ε * (N : ℚ) := mul_le_mul_of_nonneg_left hMN hε.le
    linarith
  have hIcard_le : I.card ≤ M.card := by
    have hsum_ge : F ≤ ∑ c ∈ C3.run P, (clauseEnergy c σ : ℚ) := Finset.sum_le_sum hfloor
    have hσ_ge : W * F + ε * (I.card : ℚ) - C0 ≤ hamiltonian (C3.run P) W ε σ := by
      rw [hham_eq σ]
      have hmul : W * F ≤ W * ∑ c ∈ C3.run P, (clauseEnergy c σ : ℚ) :=
        mul_le_mul_of_nonneg_left hsum_ge hWpos.le
      linarith
    have hεle : ε * (I.card : ℚ) ≤ ε * (M.card : ℚ) := by linarith
    have hqle : (I.card : ℚ) ≤ (M.card : ℚ) := le_of_mul_le_mul_left hεle hε
    exact Nat.cast_le.1 hqle
  have hIM : I = M := by
    by_contra hne
    have hlt : M.card < I.card := ((isMinOnes_iff _ _).1 hminOnes).2 I hIsat hne
    omega
  intro g
  change σ (.inl g) = true ↔ g ∈ M
  rw [← mem_atomInterp_iff σ g]
  change g ∈ I ↔ g ∈ M
  rw [hIM]

/-! ### 2-Locality of the Compiled Hamiltonian -/

/-- Each binary Horn clause gate is 2-local. -/
theorem isTwoLocal_clauseEnergy {S : Signature.{u, v, w}}
    (gr : GroundBinaryRule S) :
    IsTwoLocal (fun σ : GroundAtom S ⊕ Clause S → Bool ↦
      (clauseEnergy (C3.ruleToClause gr) σ : ℚ)) := by
  rcases body_cases gr with h0 | ⟨b, h1⟩ | ⟨l, r, hne, h2⟩
  · have heq : (fun σ : GroundAtom S ⊕ Clause S → Bool ↦
        (clauseEnergy (C3.ruleToClause gr) σ : ℚ)) =
        fun σ ↦ (-5 : ℚ) * (spinVal (σ (.inl gr.head)) : ℚ) := by
      funext σ
      rw [clauseEnergy_ruleToClause_zero gr h0, factGate]
      push_cast
      rfl
    rw [heq]
    exact isTwoLocal_linear (Sum.inl gr.head) (-5)
  · have heq : (fun σ : GroundAtom S ⊕ Clause S → Bool ↦
        (clauseEnergy (C3.ruleToClause gr) σ : ℚ)) =
        fun σ ↦ (1 : ℚ) * (spinVal (σ (.inl b)) : ℚ) +
          ((-1 : ℚ) * (spinVal (σ (.inl gr.head)) : ℚ) +
            (-1 : ℚ) * (spinVal (σ (.inl b)) : ℚ) * (spinVal (σ (.inl gr.head)) : ℚ)) := by
      funext σ
      rw [clauseEnergy_ruleToClause_one gr h1, imply1Gate]
      push_cast
      ring
    rw [heq]
    exact isTwoLocal_add _ _ (isTwoLocal_linear (Sum.inl b) 1)
      (isTwoLocal_add _ _ (isTwoLocal_linear (Sum.inl gr.head) (-1))
        (isTwoLocal_pair (Sum.inl b) (Sum.inl gr.head) (-1)))
  · set c := C3.ruleToClause gr
    have heq : (fun σ : GroundAtom S ⊕ Clause S → Bool ↦ (clauseEnergy c σ : ℚ)) =
        fun σ ↦
          (1 : ℚ) * (spinVal (σ (.inr c)) : ℚ) +
          ((-1 : ℚ) * (spinVal (σ (.inl gr.head)) : ℚ) +
          ((1 : ℚ) * (spinVal (σ (.inl l)) : ℚ) * (spinVal (σ (.inl r)) : ℚ) +
          ((-1 : ℚ) * (spinVal (σ (.inr c)) : ℚ) * (spinVal (σ (.inl l)) : ℚ) +
          ((-1 : ℚ) * (spinVal (σ (.inr c)) : ℚ) * (spinVal (σ (.inl r)) : ℚ) +
            (-1 : ℚ) * (spinVal (σ (.inr c)) : ℚ) * (spinVal (σ (.inl gr.head)) : ℚ))))) := by
      funext σ
      rw [clauseEnergy_ruleToClause_two gr hne h2, imply2Gate]
      push_cast
      ring
    rw [heq]
    exact isTwoLocal_add _ _ (isTwoLocal_linear (Sum.inr c) 1)
      (isTwoLocal_add _ _ (isTwoLocal_linear (Sum.inl gr.head) (-1))
        (isTwoLocal_add _ _ (isTwoLocal_pair (Sum.inl l) (Sum.inl r) 1)
          (isTwoLocal_add _ _ (isTwoLocal_pair (Sum.inr c) (Sum.inl l) (-1))
            (isTwoLocal_add _ _ (isTwoLocal_pair (Sum.inr c) (Sum.inl r) (-1))
              (isTwoLocal_pair (Sum.inr c) (Sum.inl gr.head) (-1))))))

/-- $2$-locality of `C4.run`: the Stage 4 Ising energy for any ground
binary program is 2-local over `GroundAtom S ⊕ Clause S`. -/
theorem twolocal {S : Signature.{u, v, w}}
    (P : GroundBinaryProgram S) (W : ℤ) :
    IsTwoLocal (fun σ : GroundAtom S ⊕ Clause S → Bool ↦
      ((run (C3.run P) W).energy σ : ℚ)) := by
  have heq : (fun σ : GroundAtom S ⊕ Clause S → Bool ↦ ((run (C3.run P) W).energy σ : ℚ)) =
      fun σ ↦
        (W : ℚ) * (∑ c ∈ C3.run P, (clauseEnergy c σ : ℚ)) +
          ∑ g : GroundAtom S, ((1 / 2 : ℚ) + (1 / 2 : ℚ) * (spinVal (σ (.inl g)) : ℚ)) := by
    funext σ
    simp only [run, Int.cast_add, Int.cast_mul, Int.cast_sum]
    congr 1
    exact Finset.sum_congr rfl fun g _ ↦ spinIndicator_cast_rat (σ (.inl g))
  rw [heq]
  refine isTwoLocal_add _ _
    (isTwoLocal_smul (W : ℚ) (isTwoLocal_sum (C3.run P) _ fun c hc ↦ ?_))
    (isTwoLocal_sum Finset.univ _ fun g _ ↦
      isTwoLocal_add _ _ (isTwoLocal_const (1 / 2 : ℚ))
        (isTwoLocal_linear (Sum.inl g) (1 / 2 : ℚ)))
  obtain ⟨gr, _, rfl⟩ := C3.mem_run_iff.1 hc
  exact isTwoLocal_clauseEnergy gr

/-- $2$-locality of the physical rational Hamiltonian `C4.hamiltonian (C3.run P) W ε`. -/
theorem twolocal_hamiltonian {S : Signature.{u, v, w}}
    (P : GroundBinaryProgram S) (W ε : ℚ) :
    IsTwoLocal (hamiltonian (C3.run P) W ε) := by
  have heq : hamiltonian (C3.run P) W ε = fun σ ↦
      W * (∑ c ∈ C3.run P, (clauseEnergy c σ : ℚ)) +
        (ε / 2) * (∑ g : GroundAtom S, (1 : ℚ) * (spinVal (σ (.inl g)) : ℚ)) := by
    funext σ
    simp [hamiltonian]
  rw [heq]
  refine isTwoLocal_add _ _
    (isTwoLocal_smul W (isTwoLocal_sum (C3.run P) _ fun c hc ↦ ?_))
    (isTwoLocal_smul (ε / 2) (isTwoLocal_sum Finset.univ _ fun g _ ↦
      isTwoLocal_linear (Sum.inl g) 1))
  obtain ⟨gr, _, rfl⟩ := C3.mem_run_iff.1 hc
  exact isTwoLocal_clauseEnergy gr

/-! ### Ancilla Flip Invariance on Tying `2`-IMPLY Gates -/

/-- Flipping the ancilla spin of a `2`-IMPLY gate `h ← l, r` whose head is true and exactly one
body atom is true leaves `C4.run` energy unchanged (and thus preserves ground states;
Section 3.5, Theorem 1 and Theorem 2). -/
theorem energy_update_ancilla_of_tie {S : Signature.{u, v, w}}
    (P : GroundBinaryProgram S) (W : ℤ)
    (gr : GroundBinaryRule S)
    {l r : GroundAtom S} (hne : l ≠ r) (hbody : gr.body = {l, r})
    (σ : GroundAtom S ⊕ Clause S → Bool)
    (hh : σ (.inl gr.head) = true)
    (hxor : (σ (.inl l) = true ∧ σ (.inl r) = false) ∨
      (σ (.inl l) = false ∧ σ (.inl r) = true))
    (z : Bool) :
    (run (C3.run P) W).energy (Function.update σ (.inr (C3.ruleToClause gr)) z) =
      (run (C3.run P) W).energy σ := by
  set c₀ := C3.ruleToClause gr
  set σ' := Function.update σ (.inr c₀) z
  have hsum : ∑ c ∈ C3.run P, clauseEnergy c σ' = ∑ c ∈ C3.run P, clauseEnergy c σ := by
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    by_cases hcc : c = c₀
    · subst hcc
      rw [clauseEnergy_ruleToClause_two gr hne hbody σ',
        clauseEnergy_ruleToClause_two gr hne hbody σ]
      have hl' : σ' (.inl l) = σ (.inl l) := by simp [σ']
      have hr' : σ' (.inl r) = σ (.inl r) := by simp [σ']
      have hh' : σ' (.inl gr.head) = σ (.inl gr.head) := by simp [σ']
      rw [hl', hr', hh', hh]
      rcases hxor with ⟨hlT, hrF⟩ | ⟨hlF, hrT⟩
      · rw [hlT, hrF, imply2Gate_ancilla_tie_left, imply2Gate_ancilla_tie_left]
      · rw [hlF, hrT, imply2Gate_ancilla_tie_right, imply2Gate_ancilla_tie_right]
    · obtain ⟨gr', _, rfl⟩ := C3.mem_run_iff.1 hc
      rcases body_cases gr' with h0 | ⟨b, h1⟩ | ⟨l', r', hne', h2⟩
      · rw [clauseEnergy_ruleToClause_zero gr' h0 σ', clauseEnergy_ruleToClause_zero gr' h0 σ]
        simp [σ']
      · rw [clauseEnergy_ruleToClause_one gr' h1 σ', clauseEnergy_ruleToClause_one gr' h1 σ]
        simp [σ']
      · rw [clauseEnergy_ruleToClause_two gr' hne' h2 σ',
          clauseEnergy_ruleToClause_two gr' hne' h2 σ]
        have hne_inr : (Sum.inr (C3.ruleToClause gr') : GroundAtom S ⊕ Clause S) ≠ Sum.inr c₀ :=
          fun h ↦ hcc (Sum.inr.inj h)
        simp [σ', hne_inr]
  have hind : (∑ g : GroundAtom S, spinIndicator (σ' (.inl g))) =
      ∑ g : GroundAtom S, spinIndicator (σ (.inl g)) := by
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [σ']
  simp only [run, hsum, hind]

/-! ### Theorem 2: End-to-End Compiler Correspondence -/

/-- Auxiliary-atom clause of Theorem 2: every ground atom
(auxiliary or non-auxiliary) is pinned by any ground state to its value in the minimal model
of `C2.run (C1.run ...)`. -/
theorem pipeline_correct_aux {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ}
    (supply : AuxSupply isAux K) (P : Program S) (D : Interpretation S)
    (hP : ∀ ρ ∈ P ∪ edbRules D,
      isAux ρ.head.pred = false ∧ ∀ a ∈ ρ.body, isAux a.pred = false)
    (hK : C1.excess (P ∪ edbRules D) ≤ K)
    (N : ℕ) (W : ℤ)
    (hN : (minimalModel
      (GroundBinaryProgram.toProgram (C2.run (C1.run supply (P ∪ edbRules D) hP hK))) ∅).card ≤ N)
    (hW : (N : ℤ) < W)
    (σ : GroundAtom S ⊕ Clause S → Bool)
    (hs : IsGroundState
      (run (C3.run (C2.run (C1.run supply (P ∪ edbRules D) hP hK))) W) σ)
    (g : GroundAtom S) :
    σ (.inl g) = true ↔
      g ∈ minimalModel
        (GroundBinaryProgram.toProgram (C2.run (C1.run supply (P ∪ edbRules D) hP hK))) ∅ :=
  encode (C2.run (C1.run supply (P ∪ edbRules D) hP hK)) N W hN hW σ hs g

/-- Theorem 2 (Correspondence): for any Datalog program `P` and EDB `D` avoiding
auxiliary predicates, the non-auxiliary atom projection of every ground state of the compiled
Ising model equals `minimalModel P D`. -/
theorem pipeline_correct_edb {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ}
    (supply : AuxSupply isAux K) (P : Program S) (D : Interpretation S)
    (hP : ∀ ρ ∈ P ∪ edbRules D,
      isAux ρ.head.pred = false ∧ ∀ a ∈ ρ.body, isAux a.pred = false)
    (hK : C1.excess (P ∪ edbRules D) ≤ K)
    (N : ℕ) (W : ℤ)
    (hN : (minimalModel
      (GroundBinaryProgram.toProgram (C2.run (C1.run supply (P ∪ edbRules D) hP hK))) ∅).card ≤ N)
    (hW : (N : ℤ) < W)
    (σ : GroundAtom S ⊕ Clause S → Bool)
    (hs : IsGroundState
      (run (C3.run (C2.run (C1.run supply (P ∪ edbRules D) hP hK))) W) σ)
    (g : GroundAtom S) (hg : isAux g.pred = false) :
    σ (.inl g) = true ↔ g ∈ minimalModel P D := by
  rw [pipeline_correct_aux supply P D hP hK N W hN hW σ hs g]
  rw [C2.correct]
  have hrestrict := C1.correct supply (∅ : Interpretation S) (P ∪ edbRules D) hP
    (fun _ h ↦ False.elim (Finset.notMem_empty _ h)) hK
  rw [minimalModel_edb_absorb] at hrestrict
  rw [← hrestrict, C1.mem_restrictNonAux_iff]
  simp [hg]

/-- Theorem 2 at the certified relevant-base weight `W = |relevantBase| + 1`, empty-EDB core. -/
theorem pipeline_correct_relevant {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ}
    (supply : AuxSupply isAux K) (P : Program S)
    (hP : ∀ ρ ∈ P, isAux ρ.head.pred = false ∧ ∀ a ∈ ρ.body, isAux a.pred = false)
    (hK : C1.excess P ≤ K)
    (σ : GroundAtom S ⊕ Clause S → Bool)
    (hs : IsGroundState
      (run (C3.run (C2.run (C1.run supply P hP hK)))
        (((C2.relevantBase (C2.run (C1.run supply P hP hK))).card : ℤ) + 1)) σ)
    (g : GroundAtom S) (hg : isAux g.pred = false) :
    σ (.inl g) = true ↔ g ∈ minimalModel P (∅ : Interpretation S) := by
  set Pgnd := C2.run (C1.run supply P hP hK)
  have hN : (minimalModel (GroundBinaryProgram.toProgram Pgnd) ∅).card ≤
      (C2.relevantBase Pgnd).card :=
    Finset.card_le_card (C2.minimalModel_subset_relevantBase Pgnd)
  have hW : ((C2.relevantBase Pgnd).card : ℤ) < ((C2.relevantBase Pgnd).card : ℤ) + 1 := by
    omega
  rw [encode Pgnd (C2.relevantBase Pgnd).card _ hN hW σ hs g, C2.correct]
  have hrestrict := C1.correct supply (∅ : Interpretation S) P hP
    (fun _ h ↦ False.elim (Finset.notMem_empty _ h)) hK
  rw [← hrestrict, C1.mem_restrictNonAux_iff]
  simp [hg]

/-- Theorem 2 at the certified relevant-base weight `W = |relevantBase| + 1` with explicit EDB
`D` (`\label{thm:correspondence}`, proof sketch lines 604--615). -/
theorem pipeline_correct_relevant_edb {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ}
    (supply : AuxSupply isAux K) (P : Program S) (D : Interpretation S)
    (hP : ∀ ρ ∈ P ∪ edbRules D,
      isAux ρ.head.pred = false ∧ ∀ a ∈ ρ.body, isAux a.pred = false)
    (hK : C1.excess (P ∪ edbRules D) ≤ K)
    (σ : GroundAtom S ⊕ Clause S → Bool)
    (hs : IsGroundState
      (run (C3.run (C2.run (C1.run supply (P ∪ edbRules D) hP hK)))
        (((C2.relevantBase (C2.run (C1.run supply (P ∪ edbRules D) hP hK))).card : ℤ) + 1)) σ)
    (g : GroundAtom S) (hg : isAux g.pred = false) :
    σ (.inl g) = true ↔ g ∈ minimalModel P D := by
  set Pgnd := C2.run (C1.run supply (P ∪ edbRules D) hP hK)
  have hN : (minimalModel (GroundBinaryProgram.toProgram Pgnd) ∅).card ≤
      (C2.relevantBase Pgnd).card :=
    Finset.card_le_card (C2.minimalModel_subset_relevantBase Pgnd)
  exact pipeline_correct_edb supply P D hP hK (C2.relevantBase Pgnd).card _ hN (by omega) σ hs g hg

/-- Theorem 2 at the tightened atom-spin weight `W = |programAtoms| + 1`
(Section 3.4, lines 528--531). -/
theorem pipeline_correct_atoms {S : Signature.{u, v, w}}
    {isAux : S.Pred → Bool} {K : ℕ}
    (supply : AuxSupply isAux K) (P : Program S) (D : Interpretation S)
    (hP : ∀ ρ ∈ P ∪ edbRules D,
      isAux ρ.head.pred = false ∧ ∀ a ∈ ρ.body, isAux a.pred = false)
    (hK : C1.excess (P ∪ edbRules D) ≤ K)
    (σ : GroundAtom S ⊕ Clause S → Bool)
    (hs : IsGroundState
      (run (C3.run (C2.run (C1.run supply (P ∪ edbRules D) hP hK)))
        (((C2.programAtoms (C2.run (C1.run supply (P ∪ edbRules D) hP hK))).card : ℤ) + 1)) σ)
    (g : GroundAtom S) (hg : isAux g.pred = false) :
    σ (.inl g) = true ↔ g ∈ minimalModel P D := by
  set Pgnd := C2.run (C1.run supply (P ∪ edbRules D) hP hK)
  have hN : (minimalModel (GroundBinaryProgram.toProgram Pgnd) ∅).card ≤
      (C2.programAtoms Pgnd).card :=
    Finset.card_le_card (C2.minimalModel_subset_programAtoms Pgnd)
  exact pipeline_correct_edb supply P D hP hK (C2.programAtoms Pgnd).card _ hN (by omega) σ hs g hg

end C4

end Papers.arxiv_2608_04645
