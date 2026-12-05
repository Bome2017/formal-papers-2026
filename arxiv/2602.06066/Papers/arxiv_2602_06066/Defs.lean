module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madhav Dhiman, Rohan Pandey,
   "Non-Definability of Reachability in Büchi Arithmetic for a Family of Generalized Collatz
   Maps", arXiv:2602.06066 (v2), https://arxiv.org/abs/2602.06066. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Buchi.Language
public import Mathlib.ModelTheory.Definability

/-!
# Core Definitions for Non-Definability of Generalized Collatz Reachability in Büchi Arithmetic

Shared definitions and formula builders for the Lean 4 formalization of Madhav Dhiman and
Rohan Pandey, *"Non-Definability of Reachability in Büchi Arithmetic for a Family of Generalized
Collatz Maps"* (`arXiv:2602.06066v2`).

## Main definitions

* `Papers.«arxiv-2602.06066».buchiBaseLanguage` and
  `Papers.«arxiv-2602.06066».buchiBaseStructureNat`: the minimal signature
  `⟨ℕ, +, V_q⟩` of base-`q` Büchi arithmetic, together with its canonical expansion
  `buchiBaseToBuchi` into `FirstOrder.Language.buchi`.
* `Papers.«arxiv-2602.06066».powersOfTwo`: the set `{2 ^ k | k : ℕ}` of powers of `2`.
* `Papers.«arxiv-2602.06066».collatzGen`: the generalized Collatz map `T_{q,d}`.
* `Papers.«arxiv-2602.06066».Reachable`, `reachabilitySet`, `reachabilityRel`: the unparameterized
  reachability relation `R ⊆ ℤ_{>0} × ℤ_{>0}` embedded in `ℕ × ℕ` with positivity guards.
* `Papers.«arxiv-2602.06066».terminalCycle`: the terminal halving cycle `{1, 2, ..., 2 ^ (s - 1)}`.
* `Papers.«arxiv-2602.06066».parity_even_iff`, `parity_odd_iff`, and `ReachableFloor`: the parity
  predicates (Definition 1) and reachable floor relation `D(x, y)` (Definition 2).
* `Papers.«arxiv-2602.06066».extractionPred` and `extractionFormula`: the logical extraction
  predicate and first-order Büchi formula `ψ(x)`.
-/

public section

namespace Papers.arxiv_2602_06066

open FirstOrder FirstOrder.Language FirstOrder.Buchi

/-! ### Minimal Büchi Signature ⟨ℕ, +, V_q⟩ -/

/-- Function symbols of the minimal Büchi signature `(+, V_q)`. -/
inductive BuchiBaseFunc : ℕ → Type
  /-- Binary addition `+`. -/
  | add : BuchiBaseFunc 2
  /-- Unary `q`-power valuation `V_q`. -/
  | vp : BuchiBaseFunc 1
  deriving DecidableEq

/-- The minimal algebraic first-order language `⟨+, V_q⟩` of Büchi arithmetic. -/
@[expose]
def buchiBaseLanguage : Language :=
  { Functions := BuchiBaseFunc, Relations := fun _ ↦ Empty }

/-- Definitional unfolding of `buchiBaseLanguage`. -/
theorem buchiBaseLanguage_def :
    buchiBaseLanguage = { Functions := BuchiBaseFunc, Relations := fun _ ↦ Empty } := rfl

instance instIsAlgebraicBuchiBase : buchiBaseLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Standard structure of `⟨ℕ, +, V_q⟩` for base `q`. Intentionally not registered globally. -/
@[instance_reducible]
def buchiBaseStructureNat (q : ℕ) : buchiBaseLanguage.Structure ℕ where
  funMap
    | .add, x => x 0 + x 1
    | .vp, x => Nat.powVal q (x 0)

@[simp]
theorem buchiBaseAdd_buchiBaseStructureNat (q : ℕ) (x : Fin 2 → ℕ) :
    @Structure.funMap buchiBaseLanguage ℕ (buchiBaseStructureNat q) 2 BuchiBaseFunc.add x =
      x 0 + x 1 := by rfl

@[simp]
theorem buchiBaseVp_buchiBaseStructureNat (q : ℕ) (x : Fin 1 → ℕ) :
    @Structure.funMap buchiBaseLanguage ℕ (buchiBaseStructureNat q) 1 BuchiBaseFunc.vp x =
      Nat.powVal q (x 0) := by rfl

/-- Canonical embedding of `⟨+, V_q⟩` into `FirstOrder.Language.buchi`. -/
def buchiBaseToBuchi : buchiBaseLanguage →ᴸ Language.buchi where
  onFunction
    | 2, BuchiBaseFunc.add => buchiFunc.add
    | 1, BuchiBaseFunc.vp => buchiFunc.vp
  onRelation := fun {_} r ↦ Empty.elim r

@[simp]
theorem buchiBaseToBuchi_onFunction_add :
    buchiBaseToBuchi.onFunction (n := 2) BuchiBaseFunc.add = buchiFunc.add := by rfl

@[simp]
theorem buchiBaseToBuchi_onFunction_vp :
    buchiBaseToBuchi.onFunction (n := 1) BuchiBaseFunc.vp = buchiFunc.vp := by rfl

/-- `buchiStructureNat q` is an expansion of `buchiBaseStructureNat q` along `buchiBaseToBuchi`. -/
theorem isExpansionOn_buchiBaseToBuchi (q : ℕ) :
    @LHom.IsExpansionOn buchiBaseLanguage Language.buchi buchiBaseToBuchi ℕ
      (buchiBaseStructureNat q) (buchiStructureNat q) := by
  let _ := buchiBaseStructureNat q
  let _ := buchiStructureNat q
  refine ⟨fun {n} f x ↦ ?_, fun {_} r _ ↦ Empty.elim r⟩
  cases f <;> rfl

/-! ### Powers of Two -/

/-- The set `P = {2 ^ k | k ∈ ℕ}` of powers of `2`. -/
def powersOfTwo : Set ℕ := {n : ℕ | ∃ k : ℕ, n = 2 ^ k}

theorem powersOfTwo_def : powersOfTwo = {n : ℕ | ∃ k : ℕ, n = 2 ^ k} := by rfl

theorem mem_powersOfTwo_iff {n : ℕ} : n ∈ powersOfTwo ↔ ∃ k : ℕ, n = 2 ^ k := by rfl

/-- Unary `Fin 1 → ℕ` predicate corresponding to `powersOfTwo`. -/
def powersOfTwoVec : Set (Fin 1 → ℕ) := {v : Fin 1 → ℕ | v 0 ∈ powersOfTwo}

@[simp]
theorem mem_powersOfTwoVec_iff {v : Fin 1 → ℕ} : v ∈ powersOfTwoVec ↔ v 0 ∈ powersOfTwo := by
  rfl

/-! ### Generalized Collatz Map and Reachability -/

/-- The generalized Collatz map `T_{q,d}(n) = n / 2` (if even) or `(q * n + d) / 2` (if odd). -/
def collatzGen (q d n : ℕ) : ℕ :=
  if Even n then n / 2 else (q * n + d) / 2

theorem collatzGen_def (q d n : ℕ) :
    collatzGen q d n = if Even n then n / 2 else (q * n + d) / 2 := by rfl

theorem collatzGen_of_even (q d : ℕ) {n : ℕ} (hn : Even n) :
    collatzGen q d n = n / 2 := by
  simp [collatzGen_def, hn]

theorem collatzGen_of_odd (q d : ℕ) {n : ℕ} (hn : Odd n) :
    collatzGen q d n = (q * n + d) / 2 := by
  simp [collatzGen_def, Nat.not_even_iff_odd.mpr hn]

theorem collatzGen_pos {q d n : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d) (hn : 0 < n) :
    0 < collatzGen q d n := by
  rw [collatzGen_def]
  split_ifs with he
  · obtain ⟨k, rfl⟩ := he
    omega
  · have hqn : 3 ≤ q * n := Nat.le_trans (by omega) (Nat.mul_le_mul hq hn)
    have hge : 4 ≤ q * n + d := by omega
    omega

theorem iterate_collatzGen_pos {q d n : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d) (hn : 0 < n) (k : ℕ) :
    0 < (collatzGen q d)^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact collatzGen_pos hq hd ih

/-- Unparameterized reachability relation `R(x, z)` on positive integers (`x > 0`, `z > 0`,
`∃ k, T_{q,d}^k(x) = z`). -/
def Reachable (q d x z : ℕ) : Prop :=
  0 < x ∧ 0 < z ∧ ∃ k : ℕ, (collatzGen q d)^[k] x = z

theorem reachable_def (q d x z : ℕ) :
    Reachable q d x z = (0 < x ∧ 0 < z ∧ ∃ k : ℕ, (collatzGen q d)^[k] x = z) := by rfl

theorem reachable_iff (q d x z : ℕ) :
    Reachable q d x z ↔ 0 < x ∧ 0 < z ∧ ∃ k : ℕ, (collatzGen q d)^[k] x = z := by rfl

theorem reachable_refl {q d x : ℕ} (hx : 0 < x) : Reachable q d x x :=
  ⟨hx, hx, 0, rfl⟩

theorem reachable_trans {q d x y z : ℕ} (hxy : Reachable q d x y) (hyz : Reachable q d y z) :
    Reachable q d x z := by
  rcases hxy with ⟨hx, _, i, rfl⟩
  rcases hyz with ⟨_, hz, j, h⟩
  refine ⟨hx, hz, j + i, ?_⟩
  rw [Function.iterate_add_apply, h]

theorem reachable_step {q d x : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d) (hx : 0 < x) :
    Reachable q d x (collatzGen q d x) :=
  ⟨hx, collatzGen_pos hq hd hx, 1, rfl⟩

/-- Binary `Fin 2 → ℕ` set encoding `Reachable q d`. -/
def reachabilitySet (q d : ℕ) : Set (Fin 2 → ℕ) :=
  {v : Fin 2 → ℕ | Reachable q d (v 0) (v 1)}

@[simp]
theorem mem_reachabilitySet_iff {q d : ℕ} {v : Fin 2 → ℕ} :
    v ∈ reachabilitySet q d ↔ Reachable q d (v 0) (v 1) := by rfl

/-- Product relation encoding `Reachable q d` for `Set.Definable₂`. -/
def reachabilityRel (q d : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | Reachable q d p.1 p.2}

@[simp]
theorem mem_reachabilityRel_iff {q d : ℕ} {p : ℕ × ℕ} :
    p ∈ reachabilityRel q d ↔ Reachable q d p.1 p.2 := by rfl

/-! ### Terminal Cycle, Parity, Reachable Floor, and Extraction Formula -/

/-- The terminal halving cycle `C = {1, 2, 4, ..., 2 ^ (s - 1)}`. -/
def terminalCycle (s : ℕ) : Set ℕ := {n : ℕ | ∃ j : ℕ, j < s ∧ n = 2 ^ j}

theorem terminalCycle_def (s : ℕ) :
    terminalCycle s = {n : ℕ | ∃ j : ℕ, j < s ∧ n = 2 ^ j} := by rfl

theorem mem_terminalCycle_iff {s n : ℕ} :
    n ∈ terminalCycle s ↔ ∃ j : ℕ, j < s ∧ n = 2 ^ j := by rfl

/-- Parity characterization matching Definition 1 (`Even n ↔ ∃ y, n = y + y`). -/
theorem parity_even_iff (n : ℕ) : Even n ↔ ∃ y : ℕ, n = y + y :=
  even_iff_exists_two_mul.trans (exists_congr fun y ↦ by rw [two_mul])

/-- Parity characterization matching Definition 1 (`Odd n ↔ ¬ Even n`). -/
theorem parity_odd_iff (n : ℕ) : Odd n ↔ ¬ Even n :=
  Nat.not_even_iff_odd.symm

/-- The reachable floor relation `D(x, y)` of Definition 2. -/
def ReachableFloor (R : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  R x y ∧ ∀ z : ℕ, R x z → R z y → y ≤ z

theorem reachableFloor_def (R : ℕ → ℕ → Prop) (x y : ℕ) :
    ReachableFloor R x y = (R x y ∧ ∀ z : ℕ, R x z → R z y → y ≤ z) := by rfl

theorem reachableFloor_iff (R : ℕ → ℕ → Prop) (x y : ℕ) :
    ReachableFloor R x y ↔ R x y ∧ ∀ z : ℕ, R x z → R z y → y ≤ z := by rfl

/-- The extracted unary predicate `ψ(x)` of Lemma 6. -/
def extractionPred (R : ℕ → ℕ → Prop) (x : ℕ) : Prop :=
  ReachableFloor R x 1 ∧ ∀ u : ℕ, ReachableFloor R x u → u ≠ 1 → Even u

theorem extractionPred_def (R : ℕ → ℕ → Prop) (x : ℕ) :
    extractionPred R x =
      (ReachableFloor R x 1 ∧ ∀ u : ℕ, ReachableFloor R x u → u ≠ 1 → Even u) := by
  rfl

theorem extractionPred_iff (R : ℕ → ℕ → Prop) (x : ℕ) :
    extractionPred R x ↔
      ReachableFloor R x 1 ∧ ∀ u : ℕ, ReachableFloor R x u → u ≠ 1 → Even u := by
  rfl

/-- The set `S = {x ∈ ℕ | ψ(x)}` extracted from `Reachable q d`. -/
def extractionSet (q d : ℕ) : Set ℕ := {x : ℕ | extractionPred (Reachable q d) x}

@[simp]
theorem mem_extractionSet_iff {q d x : ℕ} :
    x ∈ extractionSet q d ↔ extractionPred (Reachable q d) x := by rfl

/-! ### Explicit First-Order Büchi Formulas for Logical Extraction -/

/-- Substitute two terms `t₀, t₁` into a `Language.buchi.Formula (Fin 2)` inside context `Fin n`. -/
def substPairFormula {n : ℕ} (φR : Language.buchi.Formula (Fin 2))
    (t₀ t₁ : Language.buchi.Term (Empty ⊕ Fin n)) : Language.buchi.BoundedFormula Empty n :=
  (φR.subst ![t₀, t₁]).relabel id

theorem substPairFormula_def {n : ℕ} (φR : Language.buchi.Formula (Fin 2))
    (t₀ t₁ : Language.buchi.Term (Empty ⊕ Fin n)) :
    substPairFormula φR t₀ t₁ = (φR.subst ![t₀, t₁]).relabel id := by rfl

/-- First-order Büchi formula `∃ y, x = y + y` defining evenness (Definition 1). -/
def evenFormula : Language.buchi.BoundedFormula Empty 1 :=
  ∃' ((&0 : Language.buchi.Term (Empty ⊕ Fin 2)) =' (&1 + &1))

theorem evenFormula_def :
    evenFormula = ∃' ((&0 : Language.buchi.Term (Empty ⊕ Fin 2)) =' (&1 + &1)) := by rfl

/-- First-order Büchi formula `¬ Even(x)` defining oddness (Definition 1). -/
def oddFormula : Language.buchi.BoundedFormula Empty 1 :=
  ∼evenFormula

theorem oddFormula_def : oddFormula = ∼evenFormula := by rfl

/-- First-order Büchi formula defining `D(x, y)` from a defining formula `φR` for `R`
(Definition 2). -/
def reachableFloorFormula (φR : Language.buchi.Formula (Fin 2)) :
    Language.buchi.BoundedFormula Empty 2 :=
  substPairFormula φR &0 &1 ⊓
    ∀' ((substPairFormula φR &0 &2 ⊓ substPairFormula φR &2 &1) ⟹
      leFormula (&1 : Language.buchi.Term (Empty ⊕ Fin 3)) &2)

theorem reachableFloorFormula_def (φR : Language.buchi.Formula (Fin 2)) :
    reachableFloorFormula φR =
      substPairFormula φR &0 &1 ⊓
        ∀' ((substPairFormula φR &0 &2 ⊓ substPairFormula φR &2 &1) ⟹
          leFormula (&1 : Language.buchi.Term (Empty ⊕ Fin 3)) &2) := by rfl

/-- First-order Büchi formula `ψ(x)` of Lemma 6 built from `φR`. -/
def extractionFormula (φR : Language.buchi.Formula (Fin 2)) :
    Language.buchi.BoundedFormula Empty 1 :=
  (∃' ((&1 =' (1 : Language.buchi.Term (Empty ⊕ Fin 2))) ⊓
      reachableFloorFormula φR)) ⊓
    ∀' ((reachableFloorFormula φR ⊓
        ∼((&1 : Language.buchi.Term (Empty ⊕ Fin 2)) =' 1)) ⟹
      evenFormula.liftAt 1 0)

theorem extractionFormula_def (φR : Language.buchi.Formula (Fin 2)) :
    extractionFormula φR =
      (∃' ((&1 =' (1 : Language.buchi.Term (Empty ⊕ Fin 2))) ⊓
          reachableFloorFormula φR)) ⊓
        ∀' ((reachableFloorFormula φR ⊓
            ∼((&1 : Language.buchi.Term (Empty ⊕ Fin 2)) =' 1)) ⟹
          evenFormula.liftAt 1 0) := by rfl

end Papers.arxiv_2602_06066
