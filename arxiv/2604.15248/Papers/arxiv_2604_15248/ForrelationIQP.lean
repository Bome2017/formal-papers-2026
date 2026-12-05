module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Buzet, André Chailloux, "IQP
   circuits for 2-Forrelation", arXiv:2604.15248, https://arxiv.org/abs/2604.15248. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Probabilistic.Oracle
public import Papers.arxiv_2604_15248.QuadBent
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Semantics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit IQP Circuits for Signed and Squared 2-Forrelation

This module formalizes Sections 3.4 and 3.5 of Buzet and Chailloux, *"IQP circuits for
2-Forrelation"* (`arXiv:2604.15248`, `2forr4.tex`):

- Explicit `O(n²)`-gate single-query IQP circuit descriptions (`oddCircuitDesc`,
  `evenCircuitDesc`, `oddCircuitDescPad`, `evenCircuitDescPad`) using only `CZ` gates and a single
  phase-oracle query to `O_{f,g}`, together with polynomial-time classical acceptance tests
  (`oddAcceptBool`, `evenAcceptBool`).
- **Propositions `Proposition:PhiOdd` and `Proposition:PhiEven`** (`2forr4.tex:125-199`): exact
  acceptance probabilities `1/2 + (1 / √2) Φ_odd(f, g)` and `1/2 + (1 / √2) Φ_even(f, g)` for
  odd `n`.
- **Padding Definition and `forrelation_padFun`** (`2forr4.tex:216-235`):
  `Φ(f̄, ḡ) = (1/√2) Φ(f, g)`.
- **Propositions `Proposition:MainOdd` and `Proposition:MainEven`**, **Theorem 1** (`Theorem:Main`,
  `2forr4.tex:6`, `204-237`), and **Theorem 2** (`Theorem:Absolute`, `2forr4.tex:242-249`):
  concrete `WordOracleComp Unit Bool` computations (`forrelationSingleQueryComp`,
  `forrelationTwoQueryComp`) running against `iqpOracle O` with exact acceptance probabilities.
- Non-vacuity witness (`forrelation_witness_n2`) at `n = 2` with a bent function achieving
  `Φ = 1`, `P_acc^(1) = 3/4`, and `P_acc^(2) = 5/8`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2604_15248

open Finset Cslib Cslib.BitString Cslib.Quantum Cslib.Probability
open scoped BigOperators

/-! ## Explicit Gate Lists and Polynomial-Time Post-Processing -/

/-- The `C(n, 2)` controlled-`Z` gates implementing `(-1)^{Q(x)}` on data qubits `1, …, n`. -/
@[expose]
def quadCZGates (n : ℕ) : List IQPGate :=
  (List.range n).flatMap fun i ↦
    ((List.range n).filter fun j ↦ decide (i < j)).map fun j ↦ IQPGate.cz (i + 1) (j + 1)

/-- The `n` controlled-`Z` gates implementing `(-1)^{b · |x|}` between qubit `0` and data qubits
`1, …, n`. -/
@[expose]
def weightCZGates (n : ℕ) : List IQPGate :=
  (List.range n).map fun i ↦ IQPGate.cz 0 (i + 1)

/-- Explicit `(n + 1)`-qubit single-query IQP circuit description for `Φ_odd` (`2forr4.tex:125`). -/
@[expose]
def oddCircuitDesc (n : ℕ) : IQPCircuitDesc :=
  ⟨n + 1, IQPGate.oracleQuery (List.range (n + 1)) :: quadCZGates n⟩

/-- Explicit `(n + 1)`-qubit single-query IQP circuit description for `Φ_even`
(`2forr4.tex:167`). -/
@[expose]
def evenCircuitDesc (n : ℕ) : IQPCircuitDesc :=
  ⟨n + 1, IQPGate.oracleQuery (List.range (n + 1)) :: (quadCZGates n ++ weightCZGates n)⟩

/-- Explicit `(n + 2)`-qubit padded single-query IQP circuit description for `Φ_odd` on `(f̄, ḡ)`
making a single query to the `(n + 1)`-qubit oracle `O_{f,g}` (`2forr4.tex:221`). -/
@[expose]
def oddCircuitDescPad (n : ℕ) : IQPCircuitDesc :=
  ⟨n + 2, IQPGate.oracleQuery (List.range (n + 1)) :: quadCZGates (n + 1)⟩

/-- Explicit `(n + 2)`-qubit padded single-query IQP circuit description for `Φ_even` on `(f̄, ḡ)`
making a single query to the `(n + 1)`-qubit oracle `O_{f,g}` (`2forr4.tex:221`). -/
@[expose]
def evenCircuitDescPad (n : ℕ) : IQPCircuitDesc :=
  ⟨n + 2,
    IQPGate.oracleQuery (List.range (n + 1)) :: (quadCZGates (n + 1) ++ weightCZGates (n + 1))⟩

/-- Classical post-processing membership test for `F_odd` (`2forr4.tex:139-154`). -/
@[expose]
def oddAcceptBool (n : ℕ) (y : List Bool) : Bool :=
  let b := y.headD false
  let w := y.tail.count true
  let r := (n + 6 * w) % 8
  let inT := (r == 1) || (r == 3)
  if !b then inT else !inT

/-- Classical post-processing membership test for `F_even` (`2forr4.tex:176-199`). -/
@[expose]
def evenAcceptBool (n : ℕ) (y : List Bool) : Bool :=
  let b := y.headD false
  let w := y.tail.count true
  let r := (n + 6 * w) % 8
  let inT := (r == 1) || (r == 7)
  if !b then inT else !inT

private lemma count_true_ofFn {n : ℕ} (x : BitString n) :
    (List.ofFn x).count true = hammingWeight x := by
  rw [List.count_eq_countP, List.countP_ofFn, hammingWeight_eq_card]
  congr 1

theorem oddAcceptBool_ofFn {n : ℕ} (hn : Odd n) (bx : BitString (n + 1)) :
    oddAcceptBool n (List.ofFn bx) = true ↔
      bx ∈ bentAcceptSet (Finset.univ.filter fun x : BitString n ↦
        hadamardTransformReal sigmaOdd x = 1) := by
  have hofFn : List.ofFn bx = bx 0 :: List.ofFn (Fin.tail bx) := List.ofFn_succ
  simp only [oddAcceptBool, hofFn, List.headD_cons, List.tail_cons, count_true_ofFn,
    mem_bentAcceptSet_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    hadamardTransformReal_sigmaOdd_eq_one_iff hn]
  cases h0 : bx 0 <;> simp

theorem evenAcceptBool_ofFn {n : ℕ} (hn : Odd n) (bx : BitString (n + 1)) :
    evenAcceptBool n (List.ofFn bx) = true ↔
      bx ∈ bentAcceptSet (Finset.univ.filter fun x : BitString n ↦
        hadamardTransformReal sigmaEven x = 1) := by
  have hofFn : List.ofFn bx = bx 0 :: List.ofFn (Fin.tail bx) := List.ofFn_succ
  simp only [evenAcceptBool, hofFn, List.headD_cons, List.tail_cons, count_true_ofFn,
    mem_bentAcceptSet_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    hadamardTransformReal_sigmaEven_eq_one_iff hn]
  cases h0 : bx 0 <;> simp

private lemma list_prod_flatMap {α β : Type*} [Monoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).prod = (l.map fun a ↦ (f a).prod).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.prod_append, ih]

private lemma prod_quadCZGates {n : ℕ} (O : Set (List Bool)) (bx : BitString (n + 1)) :
    ((quadCZGates n).map fun g ↦ g.phaseFactor O bx).prod =
      ((-1 : ℝ) ^ quadForm (Fin.tail bx) : ℂ) := by
  unfold quadCZGates
  rw [List.map_flatMap, list_prod_flatMap]
  have hstep :
      (List.range n).map (fun i ↦
        (((List.range n).filter fun j ↦ decide (i < j)).map
          (fun j ↦ IQPGate.cz (i + 1) (j + 1)) |>.map fun g ↦ g.phaseFactor O bx).prod) =
      (List.range n).map fun i ↦
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < (j : ℕ)),
          (-1 : ℂ) ^ (readQubit bx (i + 1) && readQubit bx ((j : ℕ) + 1)).toNat := by
    refine List.map_congr_left fun i _ ↦ ?_
    rw [List.map_map]
    have hnd : ((List.range n).filter fun j ↦ decide (i < j)).Nodup :=
      List.nodup_range.filter _
    have hinner :
        (List.map ((fun g ↦ g.phaseFactor O bx) ∘ fun j ↦ IQPGate.cz (i + 1) (j + 1))
          ((List.range n).filter fun j ↦ decide (i < j))).prod =
        ∏ j ∈ (List.range n).toFinset.filter (fun j ↦ i < j),
          (-1 : ℂ) ^ (readQubit bx (i + 1) && readQubit bx (j + 1)).toNat := by
      rw [← List.prod_toFinset _ hnd]
      have hset : ((List.range n).filter fun j ↦ decide (i < j)).toFinset =
          (List.range n).toFinset.filter fun j ↦ i < j := by
        ext j
        simp
      rw [hset]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [Function.comp_apply, IQPGate.phaseFactor_cz]
      cases readQubit bx (i + 1) <;> cases readQubit bx (j + 1) <;> simp
    rw [hinner]
    refine Finset.prod_bij (fun (j : ℕ) hj ↦ ⟨j, by
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_range] at hj
        exact hj.1⟩)
      (fun j hj ↦ by
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_range, Finset.mem_univ,
          true_and] at hj ⊢
        exact hj.2)
      (fun a _ b _ h ↦ congrArg Fin.val h)
      (fun j hj ↦ ⟨j.1, by
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_range, Finset.mem_univ,
          true_and] at hj ⊢
        exact ⟨j.2, hj⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hstep, ← List.prod_toFinset _ List.nodup_range]
  have houter :
      ∏ i ∈ (List.range n).toFinset,
          ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < (j : ℕ)),
            (-1 : ℂ) ^ (readQubit bx (i + 1) && readQubit bx ((j : ℕ) + 1)).toNat =
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          (-1 : ℂ) ^ (Fin.tail bx i && Fin.tail bx j).toNat := by
    refine Finset.prod_bij (fun (i : ℕ) hi ↦ ⟨i, by
        simpa [List.mem_toFinset, List.mem_range] using hi⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ congrArg Fin.val h)
      (fun i _ ↦ ⟨i.1, by simp [List.mem_toFinset, List.mem_range, i.2], rfl⟩)
      (fun i hi ↦ ?_)
    have hi' : i < n := by simpa [List.mem_toFinset, List.mem_range] using hi
    refine Finset.prod_congr (by ext j; simp [Fin.lt_def]) fun j _ ↦ ?_
    have hri : readQubit bx (i + 1) = Fin.tail bx ⟨i, hi'⟩ := by
      simp [readQubit_apply, hi', Fin.tail, Fin.succ]
    have hrj : readQubit bx ((j : ℕ) + 1) = Fin.tail bx j := by
      simp [readQubit_apply, j.2, Fin.tail, Fin.succ]
    rw [hri, hrj]
  rw [houter]
  simp only [quadForm_eq_sum, Complex.ofReal_neg, Complex.ofReal_one, Finset.prod_pow_eq_pow_sum]

private lemma prod_weightCZGates {n : ℕ} (O : Set (List Bool)) (bx : BitString (n + 1)) :
    ((weightCZGates n).map fun g ↦ g.phaseFactor O bx).prod =
      if bx 0 = false then (1 : ℂ) else ((-1 : ℝ) ^ hammingWeight (Fin.tail bx) : ℂ) := by
  unfold weightCZGates
  rw [List.map_map]
  change (List.map (fun i ↦ (IQPGate.cz 0 (i + 1)).phaseFactor O bx) (List.range n)).prod = _
  rw [← List.prod_toFinset _ List.nodup_range]
  have hbij :
      ∏ i ∈ (List.range n).toFinset, (IQPGate.cz 0 (i + 1)).phaseFactor O bx =
        ∏ i : Fin n, if bx 0 && Fin.tail bx i then (-1 : ℂ) else 1 := by
    refine Finset.prod_bij (fun (i : ℕ) hi ↦ ⟨i, by
        simpa [List.mem_toFinset, List.mem_range] using hi⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ congrArg Fin.val h)
      (fun i _ ↦ ⟨i.1, by simp [List.mem_toFinset, List.mem_range, i.2], rfl⟩)
      (fun i hi ↦ ?_)
    have hi' : i < n := by simpa [List.mem_toFinset, List.mem_range] using hi
    have h0 : readQubit bx 0 = bx 0 := by simp [readQubit_apply]
    have hri : readQubit bx (i + 1) = Fin.tail bx ⟨i, hi'⟩ := by
      simp [readQubit_apply, hi', Fin.tail, Fin.succ]
    simp [IQPGate.phaseFactor_cz, h0, hri]
  rw [hbij]
  cases bx 0
  · simp
  · simp only [Bool.true_eq_false, ↓reduceIte, Bool.true_and, hammingWeight_eq_sum,
      Complex.ofReal_neg, Complex.ofReal_one, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases Fin.tail bx i <;> simp

theorem oddCircuitDesc_diagPhase (O : Set (List Bool)) (n : ℕ) (bx : BitString (n + 1)) :
    (oddCircuitDesc n).diagPhase O bx =
      pairDiagPhase
        (fun x ↦ (-1 : ℝ) ^ quadForm x * signVal ((oraclePairAt O n).1 x))
        (fun x ↦ (-1 : ℝ) ^ quadForm x * signVal ((oraclePairAt O n).2 x)) bx := by
  simp only [IQPCircuitDesc.diagPhase_apply, oddCircuitDesc, List.map_cons, List.prod_cons,
    oracleQuery_range_eq_jointOraclePhase, prod_quadCZGates, jointOraclePhase_apply,
    pairDiagPhase_apply]
  cases bx 0 <;> simp [mul_comm]

theorem evenCircuitDesc_diagPhase (O : Set (List Bool)) (n : ℕ) (bx : BitString (n + 1)) :
    (evenCircuitDesc n).diagPhase O bx =
      pairDiagPhase
        (fun x ↦ (-1 : ℝ) ^ quadForm x * signVal ((oraclePairAt O n).1 x))
        (fun x ↦ (-1 : ℝ) ^ (quadForm x + hammingWeight x) * signVal ((oraclePairAt O n).2 x))
        bx := by
  simp only [IQPCircuitDesc.diagPhase_apply, evenCircuitDesc, List.map_cons, List.prod_cons,
    List.map_append, List.prod_append, oracleQuery_range_eq_jointOraclePhase, prod_quadCZGates,
    prod_weightCZGates, jointOraclePhase_apply, pairDiagPhase_apply]
  cases bx 0
  · simp [mul_comm]
  · simp only [Bool.true_eq_false, ↓reduceIte, pow_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one]
    ring

/-! ## Propositions `Proposition:PhiOdd` and `Proposition:PhiEven` (`2forr4.tex:125-199`) -/

private lemma iqpAcceptProb_congr {m : ℕ} {d₁ d₂ : BitString m → ℂ}
    (h₁ : ∀ x, ‖d₁ x‖ = 1) (h₂ : ∀ x, ‖d₂ x‖ = 1) (heq : d₁ = d₂) (F : Finset (BitString m)) :
    iqpAcceptProb d₁ h₁ F = iqpAcceptProb d₂ h₂ F := by
  subst heq
  rfl

/-- **Proposition `Proposition:PhiOdd`** (`2forr4.tex:125-163`): for odd `n` and any oracle `O`
encoding `(f, g) = oraclePairAt O n`, the explicit `(n + 1)`-qubit single-query IQP circuit
`oddCircuitDesc n` accepts on `F_odd` with probability `1/2 + (1 / √2) Φ_odd(f, g)`. -/
theorem oddCircuitDesc_acceptProb (O : Set (List Bool)) {n : ℕ} (hn : Odd n) :
    let T := Finset.univ.filter fun x : BitString n ↦ hadamardTransformReal sigmaOdd x = 1
    iqpAcceptProb ((oddCircuitDesc n).diagPhase O) ((oddCircuitDesc n).norm_diagPhase O)
        (bentAcceptSet T) =
      1 / 2 + (Real.sqrt 2)⁻¹ * forrelationOdd (oraclePairAt O n).1 (oraclePairAt O n).2 := by
  intro T
  let f := (oraclePairAt O n).1
  let g := (oraclePairAt O n).2
  let ρ₀ : BitString n → ℝ := fun x ↦ (-1 : ℝ) ^ quadForm x
  have hρ₀ : ∀ x, |ρ₀ x| = 1 := fun x ↦ by simp [ρ₀]
  have hphase : (oddCircuitDesc n).diagPhase O =
      pairDiagPhase (fun x ↦ ρ₀ x * signVal (f x)) (fun x ↦ ρ₀ x * signVal (g x)) :=
    funext fun bx ↦ oddCircuitDesc_diagPhase O n bx
  have hacc_eq :
      iqpAcceptProb ((oddCircuitDesc n).diagPhase O) ((oddCircuitDesc n).norm_diagPhase O)
          (bentAcceptSet T) =
        iqpAcceptProb
          (pairDiagPhase (fun x ↦ ρ₀ x * signVal (f x)) (fun x ↦ ρ₀ x * signVal (g x)))
          (norm_pairDiagPhase (fun x ↦ by simp [ρ₀, abs_mul, abs_signVal])
            (fun x ↦ by simp [ρ₀, abs_mul, abs_signVal]))
          (bentAcceptSet T) :=
    iqpAcceptProb_congr _ _ hphase _
  rw [hacc_eq, iqp_acceptProb_of_bent f g ρ₀ ρ₀ sigmaOdd hρ₀ hρ₀
    (abs_hadamardTransformReal_sigmaOdd_of_odd hn)]
  congr 1
  have hsqrt : (Real.sqrt ((2 : ℝ) ^ (3 * n + 2)))⁻¹ * Real.sqrt 2 =
      (Real.sqrt 2)⁻¹ * (Real.sqrt ((2 : ℝ) ^ (3 * n)))⁻¹ := by
    have h2 : Real.sqrt ((2 : ℝ) ^ (3 * n + 2)) = 2 * Real.sqrt ((2 : ℝ) ^ (3 * n)) := by
      rw [pow_add, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne1 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hne2 : Real.sqrt ((2 : ℝ) ^ (3 * n)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [h2]
    field_simp
    linarith
  rw [forrelationOdd_eq_real, forrelationOddReal_eq_sum, ← mul_assoc, ← hsqrt, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [sigmaOdd_apply]
  by_cases hodd : Odd (hammingWeight (x + y))
  · simp only [hodd, ↓reduceIte]
    have hpar : Even (hammingWeight x * hammingWeight y) := by
      have h1 : (-1 : ℝ) ^ hammingWeight (x + y) =
          (-1 : ℝ) ^ hammingWeight x * (-1 : ℝ) ^ hammingWeight y :=
        neg_one_pow_hammingWeight_add ℝ x y
      rw [hodd.neg_one_pow] at h1
      by_cases hx : Even (hammingWeight x)
      · exact hx.mul_right _
      · by_cases hy : Even (hammingWeight y)
        · exact hy.mul_left _
        · rw [(Nat.not_even_iff_odd.mp hx).neg_one_pow,
            (Nat.not_even_iff_odd.mp hy).neg_one_pow] at h1
          norm_num at h1
    have hQ : ρ₀ x * ρ₀ y * (-1 : ℝ) ^ quadForm (x + y) = dotSign ℝ x y := by
      calc ρ₀ x * ρ₀ y * (-1 : ℝ) ^ quadForm (x + y)
          = (-1 : ℝ) ^ (quadForm x + quadForm y + quadForm (x + y)) := by
            simp only [ρ₀, pow_add]
        _ = dotSign ℝ x y * (-1 : ℝ) ^ (hammingWeight x * hammingWeight y) :=
            neg_one_pow_quadForm_add x y
        _ = dotSign ℝ x y := by rw [hpar.neg_one_pow, mul_one]
    calc signVal (f x) * signVal (g y) * ρ₀ x * ρ₀ y * (Real.sqrt 2 * (-1 : ℝ) ^ quadForm (x + y))
        = Real.sqrt 2 * ((ρ₀ x * ρ₀ y * (-1 : ℝ) ^ quadForm (x + y)) *
            signVal (f x) * signVal (g y)) := by ring
      _ = Real.sqrt 2 * (dotSign ℝ x y * signVal (f x) * signVal (g y)) := by rw [hQ]
  · simp [hodd]

/-- **Proposition `Proposition:PhiEven`** (`2forr4.tex:167-199`): for odd `n` and any oracle `O`
encoding `(f, g) = oraclePairAt O n`, the explicit `(n + 1)`-qubit single-query IQP circuit
`evenCircuitDesc n` accepts on `F_even` with probability `1/2 + (1 / √2) Φ_even(f, g)`. -/
theorem evenCircuitDesc_acceptProb (O : Set (List Bool)) {n : ℕ} (hn : Odd n) :
    let T := Finset.univ.filter fun x : BitString n ↦ hadamardTransformReal sigmaEven x = 1
    iqpAcceptProb ((evenCircuitDesc n).diagPhase O) ((evenCircuitDesc n).norm_diagPhase O)
        (bentAcceptSet T) =
      1 / 2 + (Real.sqrt 2)⁻¹ * forrelationEven (oraclePairAt O n).1 (oraclePairAt O n).2 := by
  intro T
  let f := (oraclePairAt O n).1
  let g := (oraclePairAt O n).2
  let ρ₀ : BitString n → ℝ := fun x ↦ (-1 : ℝ) ^ quadForm x
  let ρ₁ : BitString n → ℝ := fun x ↦ (-1 : ℝ) ^ (quadForm x + hammingWeight x)
  have hρ₀ : ∀ x, |ρ₀ x| = 1 := fun x ↦ by simp [ρ₀]
  have hρ₁ : ∀ x, |ρ₁ x| = 1 := fun x ↦ by simp [ρ₁]
  have hphase : (evenCircuitDesc n).diagPhase O =
      pairDiagPhase (fun x ↦ ρ₀ x * signVal (f x)) (fun x ↦ ρ₁ x * signVal (g x)) :=
    funext fun bx ↦ evenCircuitDesc_diagPhase O n bx
  have hacc_eq :
      iqpAcceptProb ((evenCircuitDesc n).diagPhase O) ((evenCircuitDesc n).norm_diagPhase O)
          (bentAcceptSet T) =
        iqpAcceptProb
          (pairDiagPhase (fun x ↦ ρ₀ x * signVal (f x)) (fun x ↦ ρ₁ x * signVal (g x)))
          (norm_pairDiagPhase (fun x ↦ by simp [ρ₀, abs_mul, abs_signVal])
            (fun x ↦ by simp [ρ₁, abs_mul, abs_signVal]))
          (bentAcceptSet T) :=
    iqpAcceptProb_congr _ _ hphase _
  rw [hacc_eq, iqp_acceptProb_of_bent f g ρ₀ ρ₁ sigmaEven hρ₀ hρ₁
    (abs_hadamardTransformReal_sigmaEven_of_odd hn)]
  congr 1
  have hsqrt : (Real.sqrt ((2 : ℝ) ^ (3 * n + 2)))⁻¹ * Real.sqrt 2 =
      (Real.sqrt 2)⁻¹ * (Real.sqrt ((2 : ℝ) ^ (3 * n)))⁻¹ := by
    have h2 : Real.sqrt ((2 : ℝ) ^ (3 * n + 2)) = 2 * Real.sqrt ((2 : ℝ) ^ (3 * n)) := by
      rw [pow_add, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne1 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hne2 : Real.sqrt ((2 : ℝ) ^ (3 * n)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [h2]
    field_simp
    linarith
  rw [forrelationEven_eq_real, forrelationEvenReal_eq_sum, ← mul_assoc, ← hsqrt, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [sigmaEven_apply]
  by_cases heven : Even (hammingWeight (x + y))
  · simp only [heven, ↓reduceIte]
    have hpar : Even (hammingWeight x * hammingWeight y + hammingWeight y) := by
      have h1 : (-1 : ℝ) ^ hammingWeight (x + y) =
          (-1 : ℝ) ^ hammingWeight x * (-1 : ℝ) ^ hammingWeight y :=
        neg_one_pow_hammingWeight_add ℝ x y
      rw [heven.neg_one_pow] at h1
      by_cases hy : Even (hammingWeight y)
      · exact (hy.mul_left _).add hy
      · have hyo := Nat.not_even_iff_odd.mp hy
        have hxo : Odd (hammingWeight x) := by
          by_contra hx
          rw [(Nat.not_odd_iff_even.mp hx).neg_one_pow, hyo.neg_one_pow] at h1
          norm_num at h1
        exact (hxo.mul hyo).add_odd hyo
    have hQ : ρ₀ x * ρ₁ y * (-1 : ℝ) ^ quadForm (x + y) = dotSign ℝ x y := by
      calc ρ₀ x * ρ₁ y * (-1 : ℝ) ^ quadForm (x + y)
          = (-1 : ℝ) ^ (quadForm x + quadForm y + quadForm (x + y)) *
              (-1 : ℝ) ^ hammingWeight y := by
            simp only [ρ₀, ρ₁, pow_add]
            ring
        _ = dotSign ℝ x y * (-1 : ℝ) ^ (hammingWeight x * hammingWeight y + hammingWeight y) := by
            rw [neg_one_pow_quadForm_add x y, pow_add, mul_assoc]
        _ = dotSign ℝ x y := by rw [hpar.neg_one_pow, mul_one]
    calc signVal (f x) * signVal (g y) * ρ₀ x * ρ₁ y * (Real.sqrt 2 * (-1 : ℝ) ^ quadForm (x + y))
        = Real.sqrt 2 * ((ρ₀ x * ρ₁ y * (-1 : ℝ) ^ quadForm (x + y)) *
            signVal (f x) * signVal (g y)) := by ring
      _ = Real.sqrt 2 * (dotSign ℝ x y * signVal (f x) * signVal (g y)) := by rw [hQ]
  · simp [heven]

/-! ## Padding for Even `n` (`2forr4.tex:213-236`) -/

/-- One-bit padded function `f̄(x₁, …, x_{n+1}) = f(x₁, …, x_n)` (`2forr4.tex:216-219`). -/
@[expose]
def padFun {n : ℕ} (f : BitString n → Bool) : BitString (n + 1) → Bool :=
  fun x ↦ f (Fin.init x)

/-- Padding scales 2-Forrelation by `1 / √2`: `Φ(f̄, ḡ) = (1 / √2) Φ(f, g)`
(`2forr4.tex:228-233`). -/
theorem forrelation_padFun {n : ℕ} (f g : BitString n → Bool) :
    forrelation (padFun f) (padFun g) = (Real.sqrt 2)⁻¹ * forrelation f g := by
  rw [forrelation_eq_forrelationReal, forrelationReal_eq_sum, forrelation_eq_forrelationReal,
    forrelationReal_eq_sum]
  unfold padFun
  let e : BitString (n + 1) ≃ BitString n × Bool :=
    ⟨fun x ↦ (Fin.init x, x (Fin.last n)), fun p ↦ Fin.snoc p.1 p.2,
      fun x ↦ Fin.snoc_init_self x, fun ⟨x', a⟩ ↦ by simp [Fin.init_snoc, Fin.snoc_last]⟩
  have hsum :
      ∑ x : BitString (n + 1), ∑ y : BitString (n + 1),
          dotSign ℝ x y * signVal (f (Fin.init x)) * signVal (g (Fin.init y)) =
        2 * ∑ x' : BitString n, ∑ y' : BitString n,
          dotSign ℝ x' y' * signVal (f x') * signVal (g y') := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ (x' : BitString n) (a : Bool),
        ∑ y : BitString (n + 1),
            dotSign ℝ (Fin.snoc (α := fun _ ↦ Bool) x' a) y *
              signVal (f (Fin.init (Fin.snoc (α := fun _ ↦ Bool) x' a))) *
              signVal (g (Fin.init y)) =
          ∑ y' : BitString n, ∑ b : Bool,
            (-1 : ℝ) ^ (a && b).toNat * (dotSign ℝ x' y' * signVal (f x') * signVal (g y')) := by
      intro x' a
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y' _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hdot : dotSign ℝ (Fin.snoc (α := fun _ ↦ Bool) x' a)
          (Fin.snoc (α := fun _ ↦ Bool) y' b) =
          dotSign ℝ x' y' * (-1 : ℝ) ^ (a && b).toNat := by
        simp only [dotSign_eq_neg_one_pow, dotNat_eq_sum, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last, pow_add]
      change dotSign ℝ (Fin.snoc (α := fun _ ↦ Bool) x' a) (Fin.snoc (α := fun _ ↦ Bool) y' b) *
          signVal (f (Fin.init (Fin.snoc (α := fun _ ↦ Bool) x' a))) *
          signVal (g (Fin.init (Fin.snoc (α := fun _ ↦ Bool) y' b))) = _
      rw [hdot, Fin.init_snoc, Fin.init_snoc]
      ring
    calc ∑ x' : BitString n, ∑ a : Bool, ∑ y : BitString (n + 1),
          dotSign ℝ (e.symm (x', a)) y * signVal (f (Fin.init (e.symm (x', a)))) *
            signVal (g (Fin.init y))
        = ∑ x' : BitString n, ∑ a : Bool, ∑ y' : BitString n, ∑ b : Bool,
            (-1 : ℝ) ^ (a && b).toNat * (dotSign ℝ x' y' * signVal (f x') * signVal (g y')) :=
          Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun a _ ↦ hinner x' a
      _ = ∑ x' : BitString n, ∑ y' : BitString n,
            (∑ a : Bool, ∑ b : Bool, (-1 : ℝ) ^ (a && b).toNat) *
              (dotSign ℝ x' y' * signVal (f x') * signVal (g y')) := by
          refine Finset.sum_congr rfl fun x' _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul]
      _ = 2 * ∑ x' : BitString n, ∑ y' : BitString n,
            dotSign ℝ x' y' * signVal (f x') * signVal (g y') := by
          have hab : ∑ a : Bool, ∑ b : Bool, (-1 : ℝ) ^ (a && b).toNat = 2 := by
            simp only [Fintype.sum_bool]
            norm_num
          simp only [hab, Finset.mul_sum]
  rw [hsum, ← mul_assoc, ← mul_assoc]
  congr 1
  have hsqrt : Real.sqrt ((2 : ℝ) ^ (3 * (n + 1))) =
      2 * Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ (3 * n)) := by
    rw [show 3 * (n + 1) = 3 * n + 2 + 1 by omega, pow_add, pow_add, pow_one,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hsqrt]
  have hne1 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hne2 : Real.sqrt ((2 : ℝ) ^ (3 * n)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

private lemma map_readQubit_pad {n : ℕ} (bx : BitString (n + 2)) :
    (List.range (n + 1)).map (readQubit bx) =
      bx 0 :: List.ofFn (Fin.init (Fin.tail bx)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < n + 1 := by simpa using h1
    have hi2 : i < n + 2 := by omega
    simp only [readQubit_apply, hi2, ↓reduceDIte]
    cases i with
    | zero => rfl
    | succ j =>
      simp only [List.getElem_cons_succ, List.getElem_ofFn, Fin.init, Fin.tail, Fin.castSucc,
        Fin.succ]
      rfl

theorem oddCircuitDescPad_diagPhase (O : Set (List Bool)) (n : ℕ) (bx : BitString (n + 2)) :
    (oddCircuitDescPad n).diagPhase O bx =
      pairDiagPhase
        (fun x ↦ (-1 : ℝ) ^ quadForm x * signVal (padFun (oraclePairAt O n).1 x))
        (fun x ↦ (-1 : ℝ) ^ quadForm x * signVal (padFun (oraclePairAt O n).2 x)) bx := by
  classical
  simp only [IQPCircuitDesc.diagPhase_apply, oddCircuitDescPad, List.map_cons, List.prod_cons,
    prod_quadCZGates]
  simp only [IQPGate.phaseFactor_oracleQuery, map_readQubit_pad, padFun, pairDiagPhase_apply,
    oraclePairAt_fst, oraclePairAt_snd]
  cases bx 0 <;> simp [mul_comm]

theorem evenCircuitDescPad_diagPhase (O : Set (List Bool)) (n : ℕ) (bx : BitString (n + 2)) :
    (evenCircuitDescPad n).diagPhase O bx =
      pairDiagPhase
        (fun x ↦ (-1 : ℝ) ^ quadForm x * signVal (padFun (oraclePairAt O n).1 x))
        (fun x ↦ (-1 : ℝ) ^ (quadForm x + hammingWeight x) *
          signVal (padFun (oraclePairAt O n).2 x))
        bx := by
  classical
  simp only [IQPCircuitDesc.diagPhase_apply, evenCircuitDescPad, List.map_cons, List.prod_cons,
    List.map_append, List.prod_append, prod_quadCZGates, prod_weightCZGates]
  simp only [IQPGate.phaseFactor_oracleQuery, map_readQubit_pad, padFun, pairDiagPhase_apply,
    oraclePairAt_fst, oraclePairAt_snd]
  cases bx 0
  · simp [mul_comm]
  · simp only [Bool.true_eq_false, ↓reduceIte, pow_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one]
    ring

private lemma oraclePairAt_padOracle (O : Set (List Bool)) (n : ℕ) :
    let O' : Set (List Bool) := {w | w.length = n + 2 ∧ w.take (n + 1) ∈ O}
    oraclePairAt O' (n + 1) =
      (padFun (oraclePairAt O n).1, padFun (oraclePairAt O n).2) := by
  classical
  intro O'
  have htake : ∀ (b : Bool) (x : BitString (n + 1)),
      (b :: List.ofFn x).take (n + 1) = b :: List.ofFn (Fin.init x) := by
    intro b x
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_take]
      cases i with
      | zero => rfl
      | succ j =>
        simp only [List.getElem_cons_succ, List.getElem_ofFn, Fin.init]
        rfl
  refine Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_)
  · simp only [oraclePairAt_fst, padFun, O', Set.mem_ofPred_eq, List.length_cons, List.length_ofFn,
      true_and, htake]
  · simp only [oraclePairAt_snd, padFun, O', Set.mem_ofPred_eq, List.length_cons, List.length_ofFn,
      true_and, htake]

theorem oddCircuitDescPad_acceptProb (O : Set (List Bool)) {n : ℕ} (hn : Even n) :
    let T := Finset.univ.filter fun x : BitString (n + 1) ↦ hadamardTransformReal sigmaOdd x = 1
    iqpAcceptProb ((oddCircuitDescPad n).diagPhase O) ((oddCircuitDescPad n).norm_diagPhase O)
        (bentAcceptSet T) =
      1 / 2 + (Real.sqrt 2)⁻¹ *
        forrelationOdd (padFun (oraclePairAt O n).1) (padFun (oraclePairAt O n).2) := by
  intro T
  have hn1 : Odd (n + 1) := hn.add_one
  let O' : Set (List Bool) := {w | w.length = n + 2 ∧ w.take (n + 1) ∈ O}
  have hpair := oraclePairAt_padOracle O n
  have hphase : (fun bx : BitString (n + 2) ↦ (oddCircuitDescPad n).diagPhase O bx) =
      (fun bx : BitString (n + 2) ↦ (oddCircuitDesc (n + 1)).diagPhase O' bx) := by
    funext bx
    rw [oddCircuitDescPad_diagPhase, oddCircuitDesc_diagPhase, hpair]
  have hacc := iqpAcceptProb_congr (m := n + 2)
    (fun bx ↦ (oddCircuitDescPad n).norm_diagPhase O bx)
    (fun bx ↦ (oddCircuitDesc (n + 1)).norm_diagPhase O' bx) hphase (bentAcceptSet T)
  have hodd := oddCircuitDesc_acceptProb O' hn1
  rw [hpair] at hodd
  exact hacc.trans hodd

theorem evenCircuitDescPad_acceptProb (O : Set (List Bool)) {n : ℕ} (hn : Even n) :
    let T := Finset.univ.filter fun x : BitString (n + 1) ↦ hadamardTransformReal sigmaEven x = 1
    iqpAcceptProb ((evenCircuitDescPad n).diagPhase O) ((evenCircuitDescPad n).norm_diagPhase O)
        (bentAcceptSet T) =
      1 / 2 + (Real.sqrt 2)⁻¹ *
        forrelationEven (padFun (oraclePairAt O n).1) (padFun (oraclePairAt O n).2) := by
  intro T
  have hn1 : Odd (n + 1) := hn.add_one
  let O' : Set (List Bool) := {w | w.length = n + 2 ∧ w.take (n + 1) ∈ O}
  have hpair := oraclePairAt_padOracle O n
  have hphase : (fun bx : BitString (n + 2) ↦ (evenCircuitDescPad n).diagPhase O bx) =
      (fun bx : BitString (n + 2) ↦ (evenCircuitDesc (n + 1)).diagPhase O' bx) := by
    funext bx
    rw [evenCircuitDescPad_diagPhase, evenCircuitDesc_diagPhase, hpair]
  have hacc := iqpAcceptProb_congr (m := n + 2)
    (fun bx ↦ (evenCircuitDescPad n).norm_diagPhase O bx)
    (fun bx ↦ (evenCircuitDesc (n + 1)).norm_diagPhase O' bx) hphase (bentAcceptSet T)
  have heven := evenCircuitDesc_acceptProb O' hn1
  rw [hpair] at heven
  exact hacc.trans heven

/-! ## Section 3.5: Main Theorem 1 (`Theorem:Main`) and Theorem 2 (`Theorem:Absolute`) -/

/-- Single-query IQP computation (`WordOracleComp Unit Bool`) for signed 2-Forrelation
(`Theorem:Main`, `2forr4.tex:6`, `204-237`): flips one uniform classical coin, queries the IQP
oracle once on either the odd-weight or even-weight circuit description (with 1-bit padding when
`n` is even), and accepts according to `oddAcceptBool` / `evenAcceptBool`. -/
@[expose]
noncomputable def forrelationSingleQueryComp (n : ℕ) : WordOracleComp Unit Bool := do
  let r ← ProbOracleComp.sample (ProbComp.uniform Bool)
  if n % 2 = 1 then
    if !r then
      let y ← ProbOracleComp.query ((), encIQPCircuitDesc (oddCircuitDesc n))
      pure (oddAcceptBool n y)
    else
      let y ← ProbOracleComp.query ((), encIQPCircuitDesc (evenCircuitDesc n))
      pure (evenAcceptBool n y)
  else
    if !r then
      let y ← ProbOracleComp.query ((), encIQPCircuitDesc (oddCircuitDescPad n))
      pure (oddAcceptBool (n + 1) y)
    else
      let y ← ProbOracleComp.query ((), encIQPCircuitDesc (evenCircuitDescPad n))
      pure (evenAcceptBool (n + 1) y)

/-- Two-query IQP computation (`WordOracleComp Unit Bool`) for absolute-value / squared
2-Forrelation (`Theorem:Absolute`, `2forr4.tex:242-249`): runs `forrelationSingleQueryComp n`
twice independently and accepts iff both runs produce the same Boolean outcome. -/
@[expose]
noncomputable def forrelationTwoQueryComp (n : ℕ) : WordOracleComp Unit Bool := do
  let b₁ ← forrelationSingleQueryComp n
  let b₂ ← forrelationSingleQueryComp n
  pure (b₁ == b₂)

private lemma pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  simp [PMF.map, PMF.pure_bind]

private lemma runWith_query_acceptProb (O : Set (List Bool)) (desc : IQPCircuitDesc)
    (acc : List Bool → Bool) (F : Finset (BitString desc.qubits))
    (hacc : ∀ y : BitString desc.qubits, acc (List.ofFn y) = true ↔ y ∈ F) :
    ((ProbOracleComp.runWith (iqpOracle O)
      (do
        let y ← ProbOracleComp.query ((), encIQPCircuitDesc desc)
        pure (acc y)) ()).map Prod.fst true).toReal =
      iqpAcceptProb (desc.diagPhase O) (desc.norm_diagPhase O) F := by
  have hrun :
      (ProbOracleComp.runWith (iqpOracle O)
        (do
          let y ← ProbOracleComp.query ((), encIQPCircuitDesc desc)
          pure (acc y)) ()).map Prod.fst =
        (desc.outputPMF O).map (fun y ↦ acc (List.ofFn y)) := by
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, iqpOracle_encIQPCircuitDesc, PMF.map_bind, PMF.bind_map,
      Function.comp_def, pmf_map_pure]
    rfl
  rw [hrun, PMF.map_apply]
  have htsum :
      (∑' a : BitString desc.qubits,
          @ite ENNReal (true = acc (List.ofFn a)) (Classical.propDecidable _)
            (desc.outputPMF O a) 0) =
        ∑ y ∈ F, desc.outputPMF O y := by
    rw [tsum_fintype]
    trans (∑ y : BitString desc.qubits, if y ∈ F then desc.outputPMF O y else 0)
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y ∈ F
      · have h1 : true = acc (List.ofFn y) := ((hacc y).mpr hy).symm
        simp only [hy, h1, ↓reduceIte]
      · have h1 : ¬(true = acc (List.ofFn y)) := fun h ↦ hy ((hacc y).mp h.symm)
        simp only [hy, h1, ↓reduceIte]
    · simp
  rw [htsum, ENNReal.toReal_sum (fun y _ ↦ PMF.apply_ne_top _ _)]
  rw [iqpAcceptProb_eq_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [IQPCircuitDesc.outputPMF_eq, iqpOutputPMF_apply]
  exact ENNReal.toReal_ofReal (sq_nonneg _)

/-- **Proposition `Proposition:MainOdd`** (`2forr4.tex:204-211`): for odd `n`,
`forrelationSingleQueryComp n` accepts with probability `1/2 + (1 / (2√2)) Φ(f, g)`. -/
theorem forrelationSingleQueryComp_prob_odd (O : Set (List Bool)) {n : ℕ} (hn : Odd n) :
    ((ProbOracleComp.runWith (iqpOracle O) (forrelationSingleQueryComp n) ()).map Prod.fst
        true).toReal =
      1 / 2 + (2 * Real.sqrt 2)⁻¹ * forrelation (oraclePairAt O n).1 (oraclePairAt O n).2 := by
  have hmod : n % 2 = 1 := Nat.odd_iff.mp hn
  have hrun :
      ((ProbOracleComp.runWith (iqpOracle O) (forrelationSingleQueryComp n) ()).map Prod.fst
          true).toReal =
        (1 / 2 : ℝ) *
          ((ProbOracleComp.runWith (iqpOracle O)
            (do let y ← ProbOracleComp.query ((), encIQPCircuitDesc (oddCircuitDesc n))
                pure (oddAcceptBool n y)) ()).map Prod.fst true).toReal +
        (1 / 2 : ℝ) *
          ((ProbOracleComp.runWith (iqpOracle O)
            (do let y ← ProbOracleComp.query ((), encIQPCircuitDesc (evenCircuitDesc n))
                pure (evenAcceptBool n y)) ()).map Prod.fst true).toReal := by
    unfold forrelationSingleQueryComp
    rw [ProbOracleComp.runWith_sample_bind, ProbComp.eval_uniform, PMF.map_bind, PMF.bind_apply,
      tsum_bool]
    simp only [hmod, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hhalf : ((2 : ENNReal)⁻¹).toReal = 1 / 2 := by norm_num
    rw [hhalf]
  rw [hrun,
    runWith_query_acceptProb O (oddCircuitDesc n) (oddAcceptBool n) _
      (oddAcceptBool_ofFn hn),
    runWith_query_acceptProb O (evenCircuitDesc n) (evenAcceptBool n) _
      (evenAcceptBool_ofFn hn),
    oddCircuitDesc_acceptProb O hn, evenCircuitDesc_acceptProb O hn,
    forrelation_eq_odd_add_even]
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp
  ring

/-- **Proposition `Proposition:MainEven`** (`2forr4.tex:221-235`): for even `n`,
`forrelationSingleQueryComp n` accepts with probability `1/2 + (1 / 4) Φ(f, g)`. -/
theorem forrelationSingleQueryComp_prob_even (O : Set (List Bool)) {n : ℕ} (hn : Even n) :
    ((ProbOracleComp.runWith (iqpOracle O) (forrelationSingleQueryComp n) ()).map Prod.fst
        true).toReal =
      1 / 2 + (1 / 4 : ℝ) * forrelation (oraclePairAt O n).1 (oraclePairAt O n).2 := by
  have hmod : n % 2 ≠ 1 := by
    have := Nat.even_iff.mp hn
    omega
  have hn1 : Odd (n + 1) := hn.add_one
  have hrun :
      ((ProbOracleComp.runWith (iqpOracle O) (forrelationSingleQueryComp n) ()).map Prod.fst
          true).toReal =
        (1 / 2 : ℝ) *
          ((ProbOracleComp.runWith (iqpOracle O)
            (do let y ← ProbOracleComp.query ((), encIQPCircuitDesc (oddCircuitDescPad n))
                pure (oddAcceptBool (n + 1) y)) ()).map Prod.fst true).toReal +
        (1 / 2 : ℝ) *
          ((ProbOracleComp.runWith (iqpOracle O)
            (do let y ← ProbOracleComp.query ((), encIQPCircuitDesc (evenCircuitDescPad n))
                pure (evenAcceptBool (n + 1) y)) ()).map Prod.fst true).toReal := by
    unfold forrelationSingleQueryComp
    rw [ProbOracleComp.runWith_sample_bind, ProbComp.eval_uniform, PMF.map_bind, PMF.bind_apply,
      tsum_bool]
    simp only [hmod, ↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hhalf : ((2 : ENNReal)⁻¹).toReal = 1 / 2 := by norm_num
    rw [hhalf]
  rw [hrun,
    runWith_query_acceptProb O (oddCircuitDescPad n) (oddAcceptBool (n + 1)) _
      (oddAcceptBool_ofFn hn1),
    runWith_query_acceptProb O (evenCircuitDescPad n) (evenAcceptBool (n + 1)) _
      (evenAcceptBool_ofFn hn1),
    oddCircuitDescPad_acceptProb O hn, evenCircuitDescPad_acceptProb O hn]
  have hsum := forrelation_eq_odd_add_even (padFun (oraclePairAt O n).1)
    (padFun (oraclePairAt O n).2)
  rw [forrelation_padFun] at hsum
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp at hsum ⊢
  have hmul := congrArg (fun t : ℝ ↦ Real.sqrt 2 * t) hsum
  rw [← mul_assoc, ← sq, hsq2] at hmul
  linarith

/-- **Theorem 1** (`Theorem:Main`, `introduction3d.tex:200-206`, `2forr4.tex:6`, `237`):
for all `n` and any oracle `O` encoding `(f, g) = oraclePairAt O n`, the single-query IQP
computation `forrelationSingleQueryComp n` accepts with probability
`1/2 + (1 / (2√2)) Φ(f, g)` when `n` is odd and `1/2 + (1 / 4) Φ(f, g)` when `n` is even. -/
theorem theorem_main_signed_forrelation (O : Set (List Bool)) (n : ℕ) :
    ((ProbOracleComp.runWith (iqpOracle O) (forrelationSingleQueryComp n) ()).map Prod.fst
        true).toReal =
      if Odd n then
        1 / 2 + (2 * Real.sqrt 2)⁻¹ * forrelation (oraclePairAt O n).1 (oraclePairAt O n).2
      else
        1 / 2 + (1 / 4 : ℝ) * forrelation (oraclePairAt O n).1 (oraclePairAt O n).2 := by
  by_cases hn : Odd n
  · simp only [hn, ↓reduceIte]
    exact forrelationSingleQueryComp_prob_odd O hn
  · simp only [hn, ↓reduceIte]
    exact forrelationSingleQueryComp_prob_even O (Nat.not_odd_iff_even.mp hn)

/-- **Theorem 2** (`Theorem:Absolute`, `introduction3d.tex:302-309`, `2forr4.tex:242-249`):
for all `n` and any oracle `O` encoding `(f, g) = oraclePairAt O n`, the two-query IQP computation
`forrelationTwoQueryComp n` accepts with probability
`1/2 + (1 / 4) Φ(f, g)^2` when `n` is odd and `1/2 + (1 / 8) Φ(f, g)^2` when `n` is even. -/
theorem theorem_absolute_forrelation (O : Set (List Bool)) (n : ℕ) :
    ((ProbOracleComp.runWith (iqpOracle O) (forrelationTwoQueryComp n) ()).map Prod.fst
        true).toReal =
      if Odd n then
        1 / 2 + (1 / 4 : ℝ) * forrelation (oraclePairAt O n).1 (oraclePairAt O n).2 ^ 2
      else
        1 / 2 + (1 / 8 : ℝ) * forrelation (oraclePairAt O n).1 (oraclePairAt O n).2 ^ 2 := by
  let μ : PMF Bool :=
    (ProbOracleComp.runWith (iqpOracle O) (forrelationSingleQueryComp n) ()).map Prod.fst
  have hrun :
      (ProbOracleComp.runWith (iqpOracle O) (forrelationTwoQueryComp n) ()).map Prod.fst =
        μ.bind fun b₁ ↦ μ.map fun b₂ ↦ (b₁ == b₂) := by
    have hunit : ∀ p : Bool × PUnit, p.2 = () := fun _ ↦ rfl
    simp only [forrelationTwoQueryComp, μ, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      PMF.map_bind, PMF.bind_map, pmf_map_pure, PMF.map_comp, Function.comp_def, hunit]
    rfl
  have hprob :
      (((ProbOracleComp.runWith (iqpOracle O) (forrelationTwoQueryComp n) ()).map Prod.fst)
          true).toReal =
        (μ true).toReal ^ 2 + (1 - (μ true).toReal) ^ 2 := by
    rw [hrun, PMF.bind_apply, tsum_bool]
    have htrue : (μ.map fun b₂ ↦ (true == b₂)) true = μ true := by
      rw [PMF.map_apply, tsum_bool]
      simp
    have hfalse : (μ.map fun b₂ ↦ (false == b₂)) true = μ false := by
      rw [PMF.map_apply, tsum_bool]
      simp
    rw [htrue, hfalse,
      ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ← sq, ← sq]
    have hsum1 : (μ false).toReal + (μ true).toReal = 1 := by
      have hts := μ.tsum_coe
      rw [tsum_bool] at hts
      have hto := congrArg ENNReal.toReal hts
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        ENNReal.toReal_one] at hto
      linarith
    have hf : (μ false).toReal = 1 - (μ true).toReal := by linarith
    rw [hf, add_comm]
  rw [hprob]
  have hsingle : (μ true).toReal =
      if Odd n then
        1 / 2 + (2 * Real.sqrt 2)⁻¹ * forrelation (oraclePairAt O n).1 (oraclePairAt O n).2
      else
        1 / 2 + (1 / 4 : ℝ) * forrelation (oraclePairAt O n).1 (oraclePairAt O n).2 :=
    theorem_main_signed_forrelation O n
  rw [hsingle]
  by_cases hn : Odd n
  · simp only [hn, ↓reduceIte]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
    nlinarith
  · simp only [hn, ↓reduceIte]
    ring

/-- Concrete non-vacuity witness for `theorem_main_signed_forrelation` and
`theorem_absolute_forrelation` at `n = 2` (even) with a bent function `f(x) = g(x) = (-1)^{x₀ x₁}`
achieving `Φ(f, g) = 1`, `P_acc^(1) = 3/4`, and `P_acc^(2) = 5/8`. -/
theorem forrelation_witness_n2 :
    let O : Set (List Bool) :=
      {w | w = [false, true, true] ∨ w = [true, true, true]}
    forrelation (oraclePairAt O 2).1 (oraclePairAt O 2).2 = 1 ∧
    ((ProbOracleComp.runWith (iqpOracle O) (forrelationSingleQueryComp 2) ()).map Prod.fst
        true).toReal = 3 / 4 ∧
    ((ProbOracleComp.runWith (iqpOracle O) (forrelationTwoQueryComp 2) ()).map Prod.fst
        true).toReal = 5 / 8 := by
  intro O
  have hphi : forrelation (oraclePairAt O 2).1 (oraclePairAt O 2).2 = 1 := by
    rw [forrelation_eq_forrelationReal, forrelationReal_eq_sum]
    have hsqrt : Real.sqrt ((2 : ℝ) ^ (3 * 2)) = 8 := by
      rw [show (2 : ℝ) ^ (3 * 2) = (8 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    have hsum :
        ∑ x : BitString 2, ∑ y : BitString 2,
            dotSign ℝ x y *
              signVal ((oraclePairAt O 2).1 x) *
              signVal ((oraclePairAt O 2).2 y) = 8 := by
      let e : BitString 2 ≃ Bool × Bool :=
        ⟨fun x ↦ (x 0, x 1), fun p i ↦ if i = 0 then p.1 else p.2,
          fun x ↦ funext fun i ↦ by fin_cases i <;> rfl, fun ⟨a, b⟩ ↦ by simp⟩
      rw [← e.symm.sum_comp]
      simp_rw [← e.symm.sum_comp]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, dotSign_eq_neg_one_pow, dotNat_eq_sum,
        Fin.sum_univ_two, oraclePairAt_fst, oraclePairAt_snd, List.ofFn_succ, List.ofFn_zero, O,
        Set.mem_ofPred_eq, e]
      norm_num [signVal]
    rw [hsum]
    norm_num
  have h1 := theorem_main_signed_forrelation O 2
  have h2 := theorem_absolute_forrelation O 2
  have hnotodd : ¬Odd 2 := by decide
  simp only [hnotodd, ↓reduceIte, hphi] at h1 h2
  exact ⟨hphi, by linarith, by linarith⟩

/-! ## Semantic API Projection Lemmas -/

theorem quadCZGates_eq (n : ℕ) :
    quadCZGates n = (List.range n).flatMap fun i ↦
      ((List.range n).filter fun j ↦ decide (i < j)).map fun j ↦
        IQPGate.cz (i + 1) (j + 1) := rfl

theorem weightCZGates_eq (n : ℕ) :
    weightCZGates n = (List.range n).map fun i ↦ IQPGate.cz 0 (i + 1) := rfl

theorem oddCircuitDesc_qubits (n : ℕ) : (oddCircuitDesc n).qubits = n + 1 := rfl

theorem oddCircuitDesc_gates (n : ℕ) :
    (oddCircuitDesc n).gates = IQPGate.oracleQuery (List.range (n + 1)) :: quadCZGates n := rfl

theorem evenCircuitDesc_qubits (n : ℕ) : (evenCircuitDesc n).qubits = n + 1 := rfl

theorem evenCircuitDesc_gates (n : ℕ) :
    (evenCircuitDesc n).gates =
      IQPGate.oracleQuery (List.range (n + 1)) :: (quadCZGates n ++ weightCZGates n) := rfl

theorem oddCircuitDescPad_qubits (n : ℕ) : (oddCircuitDescPad n).qubits = n + 2 := rfl

theorem oddCircuitDescPad_gates (n : ℕ) :
    (oddCircuitDescPad n).gates =
      IQPGate.oracleQuery (List.range (n + 1)) :: quadCZGates (n + 1) := rfl

theorem evenCircuitDescPad_qubits (n : ℕ) : (evenCircuitDescPad n).qubits = n + 2 := rfl

theorem evenCircuitDescPad_gates (n : ℕ) :
    (evenCircuitDescPad n).gates =
      IQPGate.oracleQuery (List.range (n + 1)) ::
        (quadCZGates (n + 1) ++ weightCZGates (n + 1)) := rfl

theorem forrelationSingleQueryComp_eq (n : ℕ) :
    forrelationSingleQueryComp n =
      (do
        let coin ← ProbOracleComp.sample (ProbComp.uniform Bool)
        if n % 2 = 1 then
          if !coin then
            let y ← ProbOracleComp.query ((), encIQPCircuitDesc (oddCircuitDesc n))
            pure (oddAcceptBool n y)
          else
            let y ← ProbOracleComp.query ((), encIQPCircuitDesc (evenCircuitDesc n))
            pure (evenAcceptBool n y)
        else
          if !coin then
            let y ← ProbOracleComp.query ((), encIQPCircuitDesc (oddCircuitDescPad n))
            pure (oddAcceptBool (n + 1) y)
          else
            let y ← ProbOracleComp.query ((), encIQPCircuitDesc (evenCircuitDescPad n))
            pure (evenAcceptBool (n + 1) y)) := rfl

theorem forrelationTwoQueryComp_eq (n : ℕ) :
    forrelationTwoQueryComp n =
      (do
        let b₁ ← forrelationSingleQueryComp n
        let b₂ ← forrelationSingleQueryComp n
        pure (b₁ == b₂)) := rfl

end Papers.arxiv_2604_15248
