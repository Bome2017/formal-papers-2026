module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kamil Otal, "Angle Between Two Vectors over Finite Fields and an Application to Projective Unique
Decoding", arXiv:2605.12216 (v1), https://arxiv.org/abs/2605.12216. Original paper copyright (c)
2026 Kamil Otal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import CslibFrontier.Computability.GenericRAM.Defs
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2605_12216.Properties

/-!
# Formal RAM-Model Realization and $O(n)$ Runtime Bound for $\mathrm{angle}_H$

This module formalizes Proposition 4.3 (`Angle.tex`, lines 301–326)
of Kamil Otal, *"Angle Between Two Vectors over Finite Fields and an Application to Projective
Unique Decoding"* (`arXiv:2605.12216v1`) in a formal unit-cost Random-Access Machine model
(`Cslib.GenericRAM`) with an asymptotic `Cslib.CostIsBigO` linear-time bound.

While `Papers.arxiv_2605_12216.Properties` establishes the coordinate-partition identities for
$N_0, N_1, N_2, A_c$ and a functional single-pass scan (`singlePassRatioScan`, `fastHammingAngle`)
with at most $n$ field divisions, Proposition 4.3 states that $\mathrm{angle}_H(u, v)$ can be
computed in time $O(n)$ on a RAM under the standard assumption that field operations cost $O(1)$.

Here we instantiate `Cslib.GenericRAM.Model` (`finiteFieldRAM F`) with tagged word/field values
`ℕ ⊕ F`, natural-number memory addresses `ℕ`, bounded $w$-bit words (`< 2 ^ w`), exact unit-cost
field operations (including field division), and canonical $O(1)$ bucket indexing into
$\{0, \dots, |F| - 1\}$ via `Fintype.equivFin F`. We construct a fixed 36-instruction program
`hammingAngleRAMProgram F` that reads $u, v \in F^n$ in a single pass, increments the bucket
counter $A_{u_i / v_i}$ via indirect memory load/store, tracks $\max_c A_c$, and halts with
$n - N_0 - \max_c A_c = \mathrm{angle}_H(u, v)$ in at most $18 n + 15$ unit-cost RAM steps,
yielding `Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))`.

## Main declarations

* `Papers.arxiv_2605_12216.FieldRAMOp`, `Papers.arxiv_2605_12216.FieldRAMTest`,
  `Papers.arxiv_2605_12216.finiteFieldRAM`: unit-cost finite-field algebraic RAM model in
  `Cslib.GenericRAM.Model`.
* `Papers.arxiv_2605_12216.hammingAngleRAMInputMem`,
  `Papers.arxiv_2605_12216.hammingAngleRAMInitState`,
  `Papers.arxiv_2605_12216.hammingAngleRAMProgram`: memory layout and fixed 36-instruction RAM
  program computing $\mathrm{angle}_H(u, v)$.
* `Papers.arxiv_2605_12216.hammingAngleRAMProgram_executes`,
  `Papers.arxiv_2605_12216.hammingAngleRAMWidth`,
  `Papers.arxiv_2605_12216.hammingAngleRAMTime`,
  `Papers.arxiv_2605_12216.hammingAngleRAM_executes`,
  `Papers.arxiv_2605_12216.hammingAngleRAMTime_le`: exact execution correctness and $18 n + 15$
  step bound.
* `Papers.arxiv_2605_12216.hammingAngleRAM_costIsBigO`,
  `Papers.arxiv_2605_12216.hammingAngleRAM_costIsBigO_nonzero`: formal asymptotic $O(n)$ runtime
  theorems via `Cslib.CostIsBigO`.

## Source correspondence

* Section 4.2 & Proposition 4.3 (`Angle.tex`, lines 295–326): `finiteFieldRAM`,
  `hammingAngleRAMProgram`, `hammingAngleRAMProgram_executes`, `hammingAngleRAM_executes`,
  `hammingAngleRAM_costIsBigO`, `hammingAngleRAM_costIsBigO_nonzero`.
-/

public section

namespace Papers.arxiv_2605_12216

/-- Operation symbols of the unit-cost finite-field algebraic RAM: natural-word arithmetic
(`wordAdd`, `wordSub`, `wordMul`), exact field division (`div`), word-to-field conversion
(`toField`), and canonical finite-field bucket indexing into $\{0, \dots, |F| - 1\}$ (`fieldIndex`).
-/
inductive FieldRAMOp : Type where
  | wordAdd
  | wordSub
  | wordMul
  | div
  | toField
  | fieldIndex
  deriving DecidableEq

attribute [nolint defsWithUnderscore] instDecidableEqFieldRAMOp

/-- Arity of each `FieldRAMOp` operation symbol. -/
@[nolint defsWithUnderscore]
abbrev FieldRAMOp.arity : FieldRAMOp → ℕ
  | .toField | .fieldIndex => 1
  | _ => 2

/-- Test symbols of the unit-cost finite-field algebraic RAM: unsigned word comparison (`wordLt`)
and exact field equality (`eq`). -/
inductive FieldRAMTest : Type where
  | wordLt
  | eq
  deriving DecidableEq

attribute [nolint defsWithUnderscore] instDecidableEqFieldRAMTest

/-- Every `FieldRAMTest` takes two register operands. -/
@[nolint defsWithUnderscore]
abbrev FieldRAMTest.arity (_ : FieldRAMTest) : ℕ := 2

section FieldRAMModel

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- Word admissibility at width `w`: natural words must satisfy `< 2 ^ w`, while exact field
elements are unrestricted. -/
@[expose, nolint defsWithUnderscore]
def fieldRAMAdmissible (w : ℕ) : ℕ ⊕ F → Bool
  | .inl n => decide (n < 2 ^ w)
  | .inr _ => true

/-- Address extraction from a tagged value: natural words `< 2 ^ w` denote RAM addresses. -/
@[expose, nolint defsWithUnderscore]
def fieldRAMAddress (w : ℕ) : ℕ ⊕ F → Option ℕ
  | .inl n => if n < 2 ^ w then some n else none
  | .inr _ => none

/-- Primitive operation semantics for `finiteFieldRAM F`: checked natural-word arithmetic, exact
field division (faulting on division by `0`), word-to-field embedding, and $O(1)$ bucket indexing
into $\{0, \dots, |F| - 1\}$ via `Fintype.equivFin F`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fieldRAMEvalOp :
    (op : FieldRAMOp) → (Fin op.arity → ℕ ⊕ F) → Option (ℕ ⊕ F)
  | .wordAdd, xs => match xs 0, xs 1 with
    | .inl a, .inl b => some (.inl (a + b))
    | _, _ => none
  | .wordSub, xs => match xs 0, xs 1 with
    | .inl a, .inl b => if b ≤ a then some (.inl (a - b)) else none
    | _, _ => none
  | .wordMul, xs => match xs 0, xs 1 with
    | .inl a, .inl b => some (.inl (a * b))
    | _, _ => none
  | .div, xs => match xs 0, xs 1 with
    | .inr a, .inr b => if b = 0 then none else some (.inr (a / b))
    | _, _ => none
  | .toField, xs => match xs 0 with
    | .inl a => some (.inr (a : F))
    | _ => none
  | .fieldIndex, xs => match xs 0 with
    | .inr x => some (.inl (Fintype.equivFin F x).val)
    | _ => none

/-- Primitive test semantics for `finiteFieldRAM F`. -/
@[expose, nolint defsWithUnderscore]
def fieldRAMEvalTest (t : FieldRAMTest) (xs : Fin 2 → ℕ ⊕ F) : Option Bool :=
  match t, xs 0, xs 1 with
  | .wordLt, .inl a, .inl b => some (decide (a < b))
  | .eq, .inr a, .inr b => some (decide (a = b))
  | _, _, _ => none

/-- Unit-cost finite-field algebraic RAM model in `Cslib.GenericRAM.Model` with tagged values
`ℕ ⊕ F`, natural-number memory addresses `ℕ`, word-width configuration `w : ℕ`, exact field
operations at unit cost, and canonical $O(1)$ bucket indexing `Fintype.equivFin F`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev finiteFieldRAM : Cslib.GenericRAM.Model where
  Value := ℕ ⊕ F
  Address := ℕ
  Config := ℕ
  Const := ℕ
  operations := ⟨FieldRAMOp, FieldRAMOp.arity⟩
  tests := ⟨FieldRAMTest, FieldRAMTest.arity⟩
  constant _ c := some (.inl c)
  evalOp w op xs :=
    if ∀ i, fieldRAMAdmissible F w (xs i) = true then fieldRAMEvalOp F op xs else none
  evalTest w t xs :=
    if ∀ i, fieldRAMAdmissible F w (xs i) = true then fieldRAMEvalTest F t xs else none
  admissible := fieldRAMAdmissible F
  address := fieldRAMAddress F
  validMove := fieldRAMAdmissible F
  validPC w pc := decide (pc < 2 ^ w)

end FieldRAMModel

section PrefixCounters

variable {F : Type*} [Field F] [DecidableEq F]

private def prefixJointZero {n : ℕ} (u v : Fin n → F) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ i.val < k ∧ u i = 0 ∧ v i = 0).card

private lemma prefixJointZero_zero {n : ℕ} (u v : Fin n → F) :
    prefixJointZero u v 0 = 0 := by
  simp [prefixJointZero]

private lemma prefixJointZero_eq {n : ℕ} (u v : Fin n → F) :
    prefixJointZero u v n = jointZeroCount u v := by
  rw [prefixJointZero, jointZeroCount_def]
  congr 1
  ext i
  simp

private lemma prefixJointZero_le {n : ℕ} (u v : Fin n → F) (k : ℕ) :
    prefixJointZero u v k ≤ n := by
  rw [prefixJointZero]
  exact (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _).trans_eq (Finset.card_fin n)

private lemma prefixJointZero_succ {n : ℕ} (u v : Fin n → F) {k : ℕ} (hk : k < n) :
    prefixJointZero u v (k + 1) =
      prefixJointZero u v k + if u ⟨k, hk⟩ = 0 ∧ v ⟨k, hk⟩ = 0 then 1 else 0 := by
  let i₀ : Fin n := ⟨k, hk⟩
  simp_rw [prefixJointZero, Finset.card_filter]
  have hterm : (if u i₀ = 0 ∧ v i₀ = 0 then 1 else 0) =
      ∑ i : Fin n, if i = i₀ then (if u i₀ = 0 ∧ v i₀ = 0 then 1 else 0) else 0 := by
    simp
  rw [hterm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = i₀
  · subst hi
    simp [i₀]
  · have hne : i.val ≠ k := fun h ↦ hi (Fin.ext h)
    have hlt : i.val < k + 1 ↔ i.val < k := by omega
    simp [hi, hlt]

private def prefixRatioMatch {n : ℕ} (u v : Fin n → F) (k : ℕ) (c : Fˣ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦
    i.val < k ∧ u i ≠ 0 ∧ v i ≠ 0 ∧ u i = (c : F) * v i).card

private lemma prefixRatioMatch_zero {n : ℕ} (u v : Fin n → F) (c : Fˣ) :
    prefixRatioMatch u v 0 c = 0 := by
  simp [prefixRatioMatch]

private lemma prefixRatioMatch_eq {n : ℕ} (u v : Fin n → F) (c : Fˣ) :
    prefixRatioMatch u v n c = ratioMatchCount u v c := by
  rw [prefixRatioMatch, ratioMatchCount_def]
  congr 1
  ext i
  simp

private lemma prefixRatioMatch_le {n : ℕ} (u v : Fin n → F) (k : ℕ) (c : Fˣ) :
    prefixRatioMatch u v k c ≤ n := by
  rw [prefixRatioMatch]
  exact (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _).trans_eq (Finset.card_fin n)

private lemma prefixRatioMatch_succ_of_zero {n : ℕ} (u v : Fin n → F) {k : ℕ} (hk : k < n)
    (hzero : u ⟨k, hk⟩ = 0 ∨ v ⟨k, hk⟩ = 0) (c : Fˣ) :
    prefixRatioMatch u v (k + 1) c = prefixRatioMatch u v k c := by
  rw [prefixRatioMatch, prefixRatioMatch]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hik : i.val = k
  · have hi : i = ⟨k, hk⟩ := Fin.ext hik
    subst hi
    rcases hzero with h | h <;> simp [h]
  · have hlt : i.val < k + 1 ↔ i.val < k := by omega
    simp [hlt]

private lemma prefixRatioMatch_succ_of_ne {n : ℕ} (u v : Fin n → F) {k : ℕ} (hk : k < n)
    (hu : u ⟨k, hk⟩ ≠ 0) (hv : v ⟨k, hk⟩ ≠ 0) (c : Fˣ) :
    prefixRatioMatch u v (k + 1) c =
      prefixRatioMatch u v k c +
        if c = Units.mk0 (u ⟨k, hk⟩ / v ⟨k, hk⟩) (div_ne_zero hu hv) then 1 else 0 := by
  let i₀ : Fin n := ⟨k, hk⟩
  let c₀ : Fˣ := Units.mk0 (u i₀ / v i₀) (div_ne_zero hu hv)
  have hc₀ : u i₀ = (c : F) * v i₀ ↔ c = c₀ := by
    rw [Units.ext_iff, Units.val_mk0, eq_div_iff hv, eq_comm]
  simp_rw [prefixRatioMatch, Finset.card_filter]
  have hterm : (if c = c₀ then 1 else 0) =
      ∑ i : Fin n, if i = i₀ then (if c = c₀ then 1 else 0) else 0 := by
    simp
  rw [hterm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i = i₀
  · subst hi
    simp [i₀, hu, hv, hc₀]
  · have hne : i.val ≠ k := fun h ↦ hi (Fin.ext h)
    have hlt : i.val < k + 1 ↔ i.val < k := by omega
    simp [hi, hlt]

end PrefixCounters

section ProgramAndVerification

private abbrev rN : Fin 14 := 0
private abbrev rI : Fin 14 := 1
private abbrev rN0 : Fin 14 := 2
private abbrev rMaxA : Fin 14 := 3
private abbrev rBaseV : Fin 14 := 4
private abbrev rBaseA : Fin 14 := 5
private abbrev rAddr : Fin 14 := 6
private abbrev rU : Fin 14 := 7
private abbrev rV : Fin 14 := 8
private abbrev rRatio : Fin 14 := 9
private abbrev rCount : Fin 14 := 10
private abbrev rZeroF : Fin 14 := 11
private abbrev rOne : Fin 14 := 12
private abbrev rTwo : Fin 14 := 13

/-- Fixed 36-instruction `Cslib.GenericRAM` program implementing the single-pass $O(n)$ algorithm
of Proposition 4.3: scans $i \in \{0, \dots, n - 1\}$ once, maintaining $N_0$, incrementing bucket
$A_{u_i / v_i}$ when $u_i \neq 0$ and $v_i \neq 0$, tracking $\max_c A_c$, and halting with
$n - N_0 - \max_c A_c$. -/
@[nolint defsWithUnderscore]
noncomputable def hammingAngleRAMProgram (F : Type*)
    [Field F] [Fintype F] [DecidableEq F] :
    Cslib.GenericRAM.Program (finiteFieldRAM F) 14 :=
  [ /-  0 -/ .op (.const rI 0),
    /-  1 -/ .op (.const rOne 1),
    /-  2 -/ .op (.const rTwo 2),
    /-  3 -/ .op (.const rN0 0),
    /-  4 -/ .op (.const rMaxA 0),
    /-  5 -/ .op (.alu .toField rZeroF ![rI]),
    /-  6 -/ .op (.load rN rI),
    /-  7 -/ .op (.alu .wordAdd rBaseV ![rOne, rN]),
    /-  8 -/ .op (.alu .wordMul rAddr ![rTwo, rN]),
    /-  9 -/ .op (.alu .wordAdd rBaseA ![rOne, rAddr]),
    /- 10 -/ .branch (.test .wordLt ![rI, rN]) 12,
    /- 11 -/ .jump 33,
    /- 12 -/ .op (.alu .wordAdd rAddr ![rOne, rI]),
    /- 13 -/ .op (.load rU rAddr),
    /- 14 -/ .op (.alu .wordAdd rAddr ![rBaseV, rI]),
    /- 15 -/ .op (.load rV rAddr),
    /- 16 -/ .branch (.test .eq ![rU, rZeroF]) 28,
    /- 17 -/ .branch (.test .eq ![rV, rZeroF]) 31,
    /- 18 -/ .op (.alu .div rRatio ![rU, rV]),
    /- 19 -/ .op (.alu .fieldIndex rAddr ![rRatio]),
    /- 20 -/ .op (.alu .wordAdd rAddr ![rBaseA, rAddr]),
    /- 21 -/ .op (.load rCount rAddr),
    /- 22 -/ .op (.alu .wordAdd rCount ![rCount, rOne]),
    /- 23 -/ .op (.store rAddr rCount),
    /- 24 -/ .branch (.test .wordLt ![rMaxA, rCount]) 26,
    /- 25 -/ .jump 27,
    /- 26 -/ .op (.copy rMaxA rCount),
    /- 27 -/ .jump 31,
    /- 28 -/ .branch (.test .eq ![rV, rZeroF]) 30,
    /- 29 -/ .jump 31,
    /- 30 -/ .op (.alu .wordAdd rN0 ![rN0, rOne]),
    /- 31 -/ .op (.alu .wordAdd rI ![rI, rOne]),
    /- 32 -/ .jump 10,
    /- 33 -/ .op (.alu .wordSub rAddr ![rN, rN0]),
    /- 34 -/ .op (.alu .wordSub rAddr ![rAddr, rMaxA]),
    /- 35 -/ .halt rAddr ]

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Initial RAM memory layout for `u, v : Fin n → F`: cell `0` stores `n`, cells `1 .. n` store
`u 0 .. u (n - 1)`, cells `1 + n .. 2 * n` store `v 0 .. v (n - 1)`, and all scratch cells
(including the ratio-bucket array `[1 + 2 * n, 1 + 2 * n + |F|)`) start at `0`. -/
@[nolint defsWithUnderscore]
def hammingAngleRAMInputMem {n : ℕ} (u v : Fin n → F) (a : ℕ) : ℕ ⊕ F :=
  if a = 0 then .inl n
  else if h₁ : 1 ≤ a ∧ a < 1 + n then .inr (u ⟨a - 1, by omega⟩)
  else if h₂ : 1 + n ≤ a ∧ a < 1 + 2 * n then .inr (v ⟨a - (1 + n), by omega⟩)
  else .inl 0

/-- Initial RAM state for `hammingAngleRAMProgram` on input vectors `u, v : Fin n → F`. -/
@[nolint defsWithUnderscore]
noncomputable def hammingAngleRAMInitState {n : ℕ} (u v : Fin n → F) :
    Cslib.GenericRAM.State (finiteFieldRAM F) 14 :=
  ⟨0, Cslib.GenericRAM.Data.init (.inl 0) (hammingAngleRAMInputMem u v)⟩

private noncomputable def prefixMaxRatio {n : ℕ} (u v : Fin n → F) (k : ℕ) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (fun c : Fˣ ↦ prefixRatioMatch u v k c)

private lemma prefixMaxRatio_zero {n : ℕ} (u v : Fin n → F) :
    prefixMaxRatio u v 0 = 0 := by
  apply Nat.le_zero.mp
  exact Finset.sup'_le _ _ fun c _ ↦ by simp [prefixRatioMatch_zero]

private lemma prefixMaxRatio_le {n : ℕ} (u v : Fin n → F) (k : ℕ) :
    prefixMaxRatio u v k ≤ n :=
  Finset.sup'_le _ _ fun c _ ↦ prefixRatioMatch_le u v k c

private lemma prefixMaxRatio_le_sub {n : ℕ} (u v : Fin n → F) :
    prefixMaxRatio u v n ≤ n - jointZeroCount u v := by
  refine Finset.sup'_le _ _ fun c _ ↦ ?_
  rw [prefixRatioMatch_eq]
  have h1 := hammingAgreement_units_smul_eq u v c
  have h2 := hammingDist_add_hammingAgreement u ((c : F) • v)
  rw [Fintype.card_fin] at h2
  omega

private lemma prefixMaxRatio_succ_of_zero {n : ℕ} (u v : Fin n → F) {k : ℕ} (hk : k < n)
    (hzero : u ⟨k, hk⟩ = 0 ∨ v ⟨k, hk⟩ = 0) :
    prefixMaxRatio u v (k + 1) = prefixMaxRatio u v k := by
  simp_rw [prefixMaxRatio, prefixRatioMatch_succ_of_zero u v hk hzero]

private lemma prefixMaxRatio_succ_of_ne {n : ℕ} (u v : Fin n → F) {k : ℕ} (hk : k < n)
    (hu : u ⟨k, hk⟩ ≠ 0) (hv : v ⟨k, hk⟩ ≠ 0) :
    prefixMaxRatio u v (k + 1) =
      max (prefixMaxRatio u v k)
        (prefixRatioMatch u v k (Units.mk0 (u ⟨k, hk⟩ / v ⟨k, hk⟩) (div_ne_zero hu hv)) + 1) := by
  let c₀ : Fˣ := Units.mk0 (u ⟨k, hk⟩ / v ⟨k, hk⟩) (div_ne_zero hu hv)
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun c _ ↦ ?_
    rw [prefixRatioMatch_succ_of_ne u v hk hu hv c]
    by_cases hcc₀ : c = c₀
    · subst hcc₀
      simp [c₀]
    · simp only [c₀, hcc₀, ↓reduceIte, Nat.add_zero]
      exact (Finset.le_sup' (fun c : Fˣ ↦ prefixRatioMatch u v k c)
        (Finset.mem_univ c)).trans (le_max_left _ _)
  · refine max_le ?_ ?_
    · refine Finset.sup'_le _ _ fun c _ ↦ ?_
      have hle : prefixRatioMatch u v k c ≤ prefixRatioMatch u v (k + 1) c := by
        rw [prefixRatioMatch_succ_of_ne u v hk hu hv c]
        omega
      exact hle.trans (Finset.le_sup' (fun c : Fˣ ↦ prefixRatioMatch u v (k + 1) c)
        (Finset.mem_univ c))
    · have hc₀ : prefixRatioMatch u v k c₀ + 1 = prefixRatioMatch u v (k + 1) c₀ := by
        rw [prefixRatioMatch_succ_of_ne u v hk hu hv c₀]
        simp [c₀]
      rw [hc₀]
      exact Finset.le_sup' (fun c : Fˣ ↦ prefixRatioMatch u v (k + 1) c) (Finset.mem_univ c₀)

private noncomputable def loopMem {n : ℕ} (u v : Fin n → F) (k : ℕ) (a : ℕ) : ℕ ⊕ F :=
  if h : 1 + 2 * n ≤ a ∧ a < 1 + 2 * n + Fintype.card F then
    let c : F := (Fintype.equivFin F).symm ⟨a - (1 + 2 * n), by omega⟩
    if hc : c = 0 then .inl 0
    else .inl (prefixRatioMatch u v k (Units.mk0 c hc))
  else
    hammingAngleRAMInputMem u v a

private lemma loopMem_zero {n : ℕ} (u v : Fin n → F) :
    loopMem u v 0 = hammingAngleRAMInputMem u v := by
  funext a
  by_cases h : 1 + 2 * n ≤ a ∧ a < 1 + 2 * n + Fintype.card F
  · have hmem : hammingAngleRAMInputMem u v a = .inl 0 := by
      rw [hammingAngleRAMInputMem]
      have ha0 : a ≠ 0 := by omega
      have ha1 : ¬ (1 ≤ a ∧ a < 1 + n) := by omega
      have ha2 : ¬ (1 + n ≤ a ∧ a < 1 + 2 * n) := by omega
      simp [ha0, ha1, ha2]
    rw [loopMem, dite_eq_left_of_eq_true (eq_true h), hmem]
    dsimp only
    by_cases hc : (Fintype.equivFin F).symm ⟨a - (1 + 2 * n), by omega⟩ = 0 <;>
      simp [hc, prefixRatioMatch_zero]
  · rw [loopMem, dite_eq_right_of_eq_false (eq_false h)]

private lemma loopMem_u {n : ℕ} (u v : Fin n → F) (k : ℕ) {i : ℕ} (hi : i < n) :
    loopMem u v k (1 + i) = .inr (u ⟨i, hi⟩) := by
  have h1 : ¬ (1 + 2 * n ≤ 1 + i ∧ 1 + i < 1 + 2 * n + Fintype.card F) := by omega
  have h2 : 1 + i ≠ 0 := by omega
  have h3 : 1 ≤ 1 + i ∧ 1 + i < 1 + n := by omega
  rw [loopMem, dite_eq_right_of_eq_false (eq_false h1), hammingAngleRAMInputMem, ite_eq_right h2,
    dite_eq_left_of_eq_true (eq_true h3)]
  exact congrArg (Sum.inr ∘ u) (Fin.ext (by dsimp; omega))

private lemma loopMem_v {n : ℕ} (u v : Fin n → F) (k : ℕ) {i : ℕ} (hi : i < n) :
    loopMem u v k (1 + n + i) = .inr (v ⟨i, hi⟩) := by
  have h1 : ¬ (1 + 2 * n ≤ 1 + n + i ∧ 1 + n + i < 1 + 2 * n + Fintype.card F) := by omega
  have h2 : 1 + n + i ≠ 0 := by omega
  have h3 : ¬ (1 ≤ 1 + n + i ∧ 1 + n + i < 1 + n) := by omega
  have h4 : 1 + n ≤ 1 + n + i ∧ 1 + n + i < 1 + 2 * n := by omega
  rw [loopMem, dite_eq_right_of_eq_false (eq_false h1), hammingAngleRAMInputMem, ite_eq_right h2,
    dite_eq_right_of_eq_false (eq_false h3), dite_eq_left_of_eq_true (eq_true h4)]
  exact congrArg (Sum.inr ∘ v) (Fin.ext (by dsimp; omega))

private lemma loopMem_ratio {n : ℕ} (u v : Fin n → F) (k : ℕ) (c : Fˣ) :
    loopMem u v k (1 + 2 * n + (Fintype.equivFin F (c : F)).val) =
      .inl (prefixRatioMatch u v k c) := by
  have hlt : (Fintype.equivFin F (c : F)).val < Fintype.card F :=
    (Fintype.equivFin F (c : F)).isLt
  have h1 : 1 + 2 * n ≤ 1 + 2 * n + (Fintype.equivFin F (c : F)).val ∧
      1 + 2 * n + (Fintype.equivFin F (c : F)).val < 1 + 2 * n + Fintype.card F := by
    omega
  rw [loopMem, dite_eq_left_of_eq_true (eq_true h1)]
  have hidx : (⟨1 + 2 * n + (Fintype.equivFin F (c : F)).val - (1 + 2 * n), by omega⟩ :
      Fin (Fintype.card F)) = Fintype.equivFin F (c : F) := by
    ext
    dsimp
    omega
  simp only [hidx, Equiv.symm_apply_apply, c.ne_zero, ↓reduceDIte, Units.mk0_val]

private lemma loopMem_succ_of_zero {n : ℕ} (u v : Fin n → F) {k : ℕ} (hk : k < n)
    (hzero : u ⟨k, hk⟩ = 0 ∨ v ⟨k, hk⟩ = 0) :
    loopMem u v (k + 1) = loopMem u v k := by
  funext a
  by_cases h : 1 + 2 * n ≤ a ∧ a < 1 + 2 * n + Fintype.card F
  · rw [loopMem, dite_eq_left_of_eq_true (eq_true h), loopMem, dite_eq_left_of_eq_true (eq_true h)]
    dsimp only
    split_ifs with hc
    · rfl
    · rw [prefixRatioMatch_succ_of_zero u v hk hzero]
  · rw [loopMem, dite_eq_right_of_eq_false (eq_false h),
      loopMem, dite_eq_right_of_eq_false (eq_false h)]

private lemma loopMem_succ_of_ne {n : ℕ} (u v : Fin n → F) {k : ℕ} (hk : k < n)
    (hu : u ⟨k, hk⟩ ≠ 0) (hv : v ⟨k, hk⟩ ≠ 0) :
    let c₀ : Fˣ := Units.mk0 (u ⟨k, hk⟩ / v ⟨k, hk⟩) (div_ne_zero hu hv)
    let addr := 1 + 2 * n + (Fintype.equivFin F (c₀ : F)).val
    loopMem u v (k + 1) =
      Function.update (loopMem u v k) addr (.inl (prefixRatioMatch u v k c₀ + 1)) := by
  intro c₀ addr
  funext a
  by_cases ha : a = addr
  · subst ha
    rw [Function.update_self, loopMem_ratio]
    have hc₀ := prefixRatioMatch_succ_of_ne u v hk hu hv c₀
    simp only [c₀, ↓reduceIte] at hc₀
    rw [hc₀]
  · rw [Function.update_of_ne ha]
    by_cases h : 1 + 2 * n ≤ a ∧ a < 1 + 2 * n + Fintype.card F
    · rw [loopMem, dite_eq_left_of_eq_true (eq_true h),
        loopMem, dite_eq_left_of_eq_true (eq_true h)]
      dsimp only
      split_ifs with hc
      · rfl
      · have hne : Units.mk0 ((Fintype.equivFin F).symm ⟨a - (1 + 2 * n), by omega⟩) hc ≠ c₀ := by
          intro heq
          apply ha
          have hfeq : (Fintype.equivFin F).symm ⟨a - (1 + 2 * n), by omega⟩ = (c₀ : F) := by
            simpa [Units.ext_iff] using heq
          have hval := congrArg (fun x ↦ (Fintype.equivFin F x).val) hfeq
          simp only [Equiv.apply_symm_apply] at hval
          dsimp [addr]
          omega
        have hsucc := prefixRatioMatch_succ_of_ne u v hk hu hv
          (Units.mk0 ((Fintype.equivFin F).symm ⟨a - (1 + 2 * n), by omega⟩) hc)
        simp only [c₀, hne, ↓reduceIte, Nat.add_zero] at hsucc
        rw [hsucc]
    · rw [loopMem, dite_eq_right_of_eq_false (eq_false h),
        loopMem, dite_eq_right_of_eq_false (eq_false h)]

private lemma runs_head {w : ℕ} {p : Cslib.GenericRAM.Program (finiteFieldRAM F) 14}
    {s t u : Cslib.GenericRAM.State (finiteFieldRAM F) 14} {m : ℕ}
    (h1 : Cslib.GenericRAM.step w p s = .next t)
    (h2 : Cslib.GenericRAM.Runs w p t u m) :
    Cslib.GenericRAM.Runs w p s u (m + 1) :=
  h2.head s t u m h1

private lemma step_op_const {w : ℕ} {s : Cslib.GenericRAM.State (finiteFieldRAM F) 14}
    {d : Fin 14} {c : ℕ}
    (hpc : s.pc < 2 ^ w) (hpc' : s.pc + 1 < 2 ^ w) (hc : c < 2 ^ w)
    (hinstr : (hammingAngleRAMProgram F)[s.pc]? = some (.op (.const d c))) :
    Cslib.GenericRAM.step w (hammingAngleRAMProgram F) s =
      .next ⟨s.pc + 1, s.data.set d (.inl c)⟩ := by
  unfold Cslib.GenericRAM.step
  rw [ite_eq_left (by simp [finiteFieldRAM, hpc]), hinstr]
  simp [Cslib.GenericRAM.Op.eval, Cslib.GenericRAM.Data.put, Cslib.GenericRAM.Outcome.continue,
    finiteFieldRAM, fieldRAMAdmissible, hpc', hc]

private lemma step_op_copy {w : ℕ} {s : Cslib.GenericRAM.State (finiteFieldRAM F) 14}
    {d src : Fin 14}
    (hpc : s.pc < 2 ^ w) (hpc' : s.pc + 1 < 2 ^ w)
    (hsrc : fieldRAMAdmissible F w (s.data.regs src) = true)
    (hinstr : (hammingAngleRAMProgram F)[s.pc]? = some (.op (.copy d src))) :
    Cslib.GenericRAM.step w (hammingAngleRAMProgram F) s =
      .next ⟨s.pc + 1, s.data.set d (s.data.regs src)⟩ := by
  unfold Cslib.GenericRAM.step
  rw [ite_eq_left (by simp [finiteFieldRAM, hpc]), hinstr]
  simp [Cslib.GenericRAM.Op.eval, Cslib.GenericRAM.Data.move, Cslib.GenericRAM.Outcome.continue,
    finiteFieldRAM, hpc', hsrc]

private lemma step_op_alu {w : ℕ} {s : Cslib.GenericRAM.State (finiteFieldRAM F) 14}
    {f : FieldRAMOp} {d : Fin 14} {args : Fin f.arity → Fin 14} {v : ℕ ⊕ F}
    (hpc : s.pc < 2 ^ w) (hpc' : s.pc + 1 < 2 ^ w)
    (hargs : ∀ i, fieldRAMAdmissible F w (s.data.regs (args i)) = true)
    (heval : fieldRAMEvalOp F f (s.data.regs ∘ args) = some v)
    (hv : fieldRAMAdmissible F w v = true)
    (hinstr : (hammingAngleRAMProgram F)[s.pc]? = some (.op (.alu f d args))) :
    Cslib.GenericRAM.step w (hammingAngleRAMProgram F) s =
      .next ⟨s.pc + 1, s.data.set d v⟩ := by
  unfold Cslib.GenericRAM.step
  rw [ite_eq_left (by simp [finiteFieldRAM, hpc]), hinstr]
  simp [Cslib.GenericRAM.Op.eval, Cslib.GenericRAM.Data.put, Cslib.GenericRAM.Outcome.continue,
    finiteFieldRAM, hpc', hargs, heval, hv]

private lemma step_op_load {w : ℕ} {s : Cslib.GenericRAM.State (finiteFieldRAM F) 14}
    {d a : Fin 14} {addr : ℕ}
    (hpc : s.pc < 2 ^ w) (hpc' : s.pc + 1 < 2 ^ w)
    (ha : s.data.regs a = .inl addr) (haddr : addr < 2 ^ w)
    (hmem : fieldRAMAdmissible F w (s.data.mem addr) = true)
    (hinstr : (hammingAngleRAMProgram F)[s.pc]? = some (.op (.load d a))) :
    Cslib.GenericRAM.step w (hammingAngleRAMProgram F) s =
      .next ⟨s.pc + 1, s.data.set d (s.data.mem addr)⟩ := by
  unfold Cslib.GenericRAM.step
  rw [ite_eq_left (by simp [finiteFieldRAM, hpc]), hinstr]
  simp [Cslib.GenericRAM.Op.eval, Cslib.GenericRAM.Data.move, Cslib.GenericRAM.Outcome.continue,
    finiteFieldRAM, fieldRAMAddress, hpc', ha, haddr, hmem]

private lemma step_op_store {w : ℕ} {s : Cslib.GenericRAM.State (finiteFieldRAM F) 14}
    {a src : Fin 14} {addr : ℕ}
    (hpc : s.pc < 2 ^ w) (hpc' : s.pc + 1 < 2 ^ w)
    (ha : s.data.regs a = .inl addr) (haddr : addr < 2 ^ w)
    (hsrc : fieldRAMAdmissible F w (s.data.regs src) = true)
    (hinstr : (hammingAngleRAMProgram F)[s.pc]? = some (.op (.store a src))) :
    Cslib.GenericRAM.step w (hammingAngleRAMProgram F) s =
      .next ⟨s.pc + 1, s.data.write addr (s.data.regs src)⟩ := by
  unfold Cslib.GenericRAM.step
  rw [ite_eq_left (by simp [finiteFieldRAM, hpc]), hinstr]
  simp [Cslib.GenericRAM.Op.eval, Cslib.GenericRAM.Outcome.continue, finiteFieldRAM,
    fieldRAMAddress, hpc', ha, haddr, hsrc]

private lemma step_jump {w : ℕ} {s : Cslib.GenericRAM.State (finiteFieldRAM F) 14} {tgt : ℕ}
    (hpc : s.pc < 2 ^ w) (htgt : tgt < 2 ^ w)
    (hinstr : (hammingAngleRAMProgram F)[s.pc]? = some (.jump tgt)) :
    Cslib.GenericRAM.step w (hammingAngleRAMProgram F) s = .next ⟨tgt, s.data⟩ := by
  unfold Cslib.GenericRAM.step
  rw [ite_eq_left (by simp [finiteFieldRAM, hpc]), hinstr]
  simp [Cslib.GenericRAM.Outcome.continue, finiteFieldRAM, htgt]

private lemma step_branch {w : ℕ} {s : Cslib.GenericRAM.State (finiteFieldRAM F) 14}
    {t : FieldRAMTest} {args : Fin 2 → Fin 14} {tgt : ℕ} {b : Bool}
    (hpc : s.pc < 2 ^ w)
    (hargs : ∀ i, fieldRAMAdmissible F w (s.data.regs (args i)) = true)
    (heval : fieldRAMEvalTest F t (s.data.regs ∘ args) = some b)
    (hnext : (if b then tgt else s.pc + 1) < 2 ^ w)
    (hinstr : (hammingAngleRAMProgram F)[s.pc]? = some (.branch (.test t args) tgt)) :
    Cslib.GenericRAM.step w (hammingAngleRAMProgram F) s =
      .next ⟨if b then tgt else s.pc + 1, s.data⟩ := by
  unfold Cslib.GenericRAM.step
  rw [ite_eq_left (by simp [finiteFieldRAM, hpc]), hinstr]
  simp [Cslib.GenericRAM.Cond.eval, Cslib.GenericRAM.Outcome.continue, finiteFieldRAM, hargs,
    heval, hnext]

private lemma step_halt {w : ℕ} {s : Cslib.GenericRAM.State (finiteFieldRAM F) 14} {i : Fin 14}
    (hpc : s.pc < 2 ^ w) (hi : fieldRAMAdmissible F w (s.data.regs i) = true)
    (hinstr : (hammingAngleRAMProgram F)[s.pc]? = some (.halt i)) :
    Cslib.GenericRAM.step w (hammingAngleRAMProgram F) s = .halt (s.data.regs i) := by
  unfold Cslib.GenericRAM.step
  rw [ite_eq_left (by simp [finiteFieldRAM, hpc]), hinstr]
  simp [finiteFieldRAM, hi]

private structure LoopInv {n : ℕ} (u v : Fin n → F) (k : ℕ)
    (st : Cslib.GenericRAM.State (finiteFieldRAM F) 14) : Prop where
  pc_eq : st.pc = 10
  reg_N : st.data.regs rN = .inl n
  reg_I : st.data.regs rI = .inl k
  reg_N0 : st.data.regs rN0 = .inl (prefixJointZero u v k)
  reg_MaxA : st.data.regs rMaxA = .inl (prefixMaxRatio u v k)
  reg_BaseV : st.data.regs rBaseV = .inl (1 + n)
  reg_BaseA : st.data.regs rBaseA = .inl (1 + 2 * n)
  reg_ZeroF : st.data.regs rZeroF = .inr (0 : F)
  reg_One : st.data.regs rOne = .inl 1
  reg_Two : st.data.regs rTwo = .inl 2
  mem_eq : st.data.mem = loopMem u v k

private lemma init_to_loop {n w : ℕ} (u v : Fin n → F)
    (hw_pc : 36 ≤ 2 ^ w) (hw_mem : 1 + 2 * n + Fintype.card F < 2 ^ w) :
    ∃ st, Cslib.GenericRAM.Runs w (hammingAngleRAMProgram F)
        (hammingAngleRAMInitState u v) st 10 ∧ LoopInv u v 0 st := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw_pc
  let s0 := hammingAngleRAMInitState u v
  let d1 := s0.data.set rI (.inl 0)
  let d2 := d1.set rOne (.inl 1)
  let d3 := d2.set rTwo (.inl 2)
  let d4 := d3.set rN0 (.inl 0)
  let d5 := d4.set rMaxA (.inl 0)
  let d6 := d5.set rZeroF (.inr (0 : F))
  let d7 := d6.set rN (.inl n)
  let d8 := d7.set rBaseV (.inl (1 + n))
  let d9 := d8.set rAddr (.inl (2 * n))
  let d10 := d9.set rBaseA (.inl (1 + 2 * n))
  have h0 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) s0 = .next ⟨1, d1⟩ :=
    step_op_const (by dsimp [s0, hammingAngleRAMInitState]; omega)
      (by dsimp [s0, hammingAngleRAMInitState]; omega) (by omega)
      (by simp [hammingAngleRAMProgram, s0, hammingAngleRAMInitState])
  have h1 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨1, d1⟩ = .next ⟨2, d2⟩ :=
    step_op_const (by dsimp; omega) (by dsimp; omega) (by omega)
      (by simp [hammingAngleRAMProgram])
  have h2 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨2, d2⟩ = .next ⟨3, d3⟩ :=
    step_op_const (by dsimp; omega) (by dsimp; omega) (by omega)
      (by simp [hammingAngleRAMProgram])
  have h3 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨3, d3⟩ = .next ⟨4, d4⟩ :=
    step_op_const (by dsimp; omega) (by dsimp; omega) (by omega)
      (by simp [hammingAngleRAMProgram])
  have h4 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨4, d4⟩ = .next ⟨5, d5⟩ :=
    step_op_const (by dsimp; omega) (by dsimp; omega) (by omega)
      (by simp [hammingAngleRAMProgram])
  have h5 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨5, d5⟩ = .next ⟨6, d6⟩ := by
    refine step_op_alu (by dsimp; omega) (by dsimp; omega) ?_ ?_
      (by simp [fieldRAMAdmissible]) rfl
    · intro i; fin_cases i
      simp [d5, d4, d3, d2, d1, Cslib.GenericRAM.Data.set, Function.update, fieldRAMAdmissible,
        rI, rOne, rTwo, rN0, rMaxA]
    · simp [d5, d4, d3, d2, d1, Cslib.GenericRAM.Data.set, Function.update, fieldRAMEvalOp,
        rI, rOne, rTwo, rN0, rMaxA]
  have h6 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨6, d6⟩ = .next ⟨7, d7⟩ := by
    have hrI : d6.regs rI = .inl 0 := by
      simp [d6, d5, d4, d3, d2, d1, Cslib.GenericRAM.Data.set, Function.update,
        rI, rOne, rTwo, rN0, rMaxA, rZeroF]
    let z : ℕ := 0
    have hmem0 : d6.mem z = .inl n := by
      simp [z, d6, d5, d4, d3, d2, d1, Cslib.GenericRAM.Data.set, s0, hammingAngleRAMInitState,
        Cslib.GenericRAM.Data.init, hammingAngleRAMInputMem]
    have hst := step_op_load (F := F) (w := w) (s := ⟨6, d6⟩) (d := rN) (a := rI) (addr := z)
      (by dsimp; omega) (by dsimp; omega) hrI (by dsimp [z]; omega)
      (by dsimp; rw [hmem0]; simp [fieldRAMAdmissible]; omega) (by simp [hammingAngleRAMProgram])
    simpa [hmem0, d7] using hst
  have h7 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨7, d7⟩ = .next ⟨8, d8⟩ := by
    refine step_op_alu (by dsimp; omega) (by dsimp; omega) ?_ ?_
      (by simp [fieldRAMAdmissible]; omega) rfl
    · intro i; fin_cases i
      · simp [d7, d6, d5, d4, d3, d2, d1, Cslib.GenericRAM.Data.set, Function.update,
          fieldRAMAdmissible, rOne, rN, rZeroF, rMaxA, rN0, rTwo, hw0]
      · simp [d7, Cslib.GenericRAM.Data.set, Function.update, fieldRAMAdmissible]; omega
    · simp [d7, d6, d5, d4, d3, d2, d1, Cslib.GenericRAM.Data.set, Function.update, fieldRAMEvalOp,
        rOne, rN, rZeroF, rMaxA, rN0, rTwo]
  have h8 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨8, d8⟩ = .next ⟨9, d9⟩ := by
    refine step_op_alu (by dsimp; omega) (by dsimp; omega) ?_ ?_
      (by simp [fieldRAMAdmissible]; omega) rfl
    · intro i; fin_cases i
      · simp [d8, d7, d6, d5, d4, d3, d2, d1, Cslib.GenericRAM.Data.set, Function.update,
          fieldRAMAdmissible, rTwo, rBaseV, rN, rZeroF, rMaxA, rN0]; omega
      · simp [d8, d7, Cslib.GenericRAM.Data.set, Function.update, fieldRAMAdmissible,
          rBaseV, rN]; omega
    · simp [d8, d7, d6, d5, d4, d3, d2, d1, Cslib.GenericRAM.Data.set, Function.update,
        fieldRAMEvalOp, rTwo, rBaseV, rN, rZeroF, rMaxA, rN0]
  have h9 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨9, d9⟩ = .next ⟨10, d10⟩ := by
    refine step_op_alu (by dsimp; omega) (by dsimp; omega) ?_ ?_
      (by simp [fieldRAMAdmissible]; omega) rfl
    · intro i; fin_cases i
      · simp [d9, d8, d7, d6, d5, d4, d3, d2, d1, Cslib.GenericRAM.Data.set, Function.update,
          fieldRAMAdmissible, rOne, rAddr, rBaseV, rN, rZeroF, rMaxA, rN0, rTwo, hw0]
      · simp [d9, Cslib.GenericRAM.Data.set, Function.update, fieldRAMAdmissible]; omega
    · simp [d9, d8, d7, d6, d5, d4, d3, d2, d1, Cslib.GenericRAM.Data.set, Function.update,
        fieldRAMEvalOp, rOne, rAddr, rBaseV, rN, rZeroF, rMaxA, rN0, rTwo]
  refine ⟨⟨10, d10⟩, ?_, ?_⟩
  · exact runs_head h0 (runs_head h1 (runs_head h2 (runs_head h3 (runs_head h4
      (runs_head h5 (runs_head h6 (runs_head h7 (runs_head h8 (runs_head h9
        (Relation.RelatesInSteps.refl _))))))))))
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [d10, d9, d8, d7, Cslib.GenericRAM.Data.set, Function.update, rN, rBaseA, rAddr, rBaseV]
    · simp [d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, Cslib.GenericRAM.Data.set, Function.update,
        rI, rBaseA, rAddr, rBaseV, rN, rZeroF, rMaxA, rN0, rTwo, rOne]
    · simp [d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, Cslib.GenericRAM.Data.set, Function.update,
        prefixJointZero_zero, rN0, rBaseA, rAddr, rBaseV, rN, rZeroF, rMaxA]
    · simp [d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, Cslib.GenericRAM.Data.set, Function.update,
        prefixMaxRatio_zero, rMaxA, rBaseA, rAddr, rBaseV, rN, rZeroF]
    · simp [d10, d9, d8, Cslib.GenericRAM.Data.set, Function.update, rBaseV, rBaseA, rAddr]
    · simp [d10, d9, Cslib.GenericRAM.Data.set, Function.update]
    · simp [d10, d9, d8, d7, d6, Cslib.GenericRAM.Data.set, Function.update,
        rZeroF, rBaseA, rAddr, rBaseV, rN]
    · simp [d10, d9, d8, d7, d6, d5, d4, d3, d2, Cslib.GenericRAM.Data.set, Function.update,
        rOne, rBaseA, rAddr, rBaseV, rN, rZeroF, rMaxA, rN0, rTwo]
    · simp [d10, d9, d8, d7, d6, d5, d4, d3, d2, Cslib.GenericRAM.Data.set, Function.update,
        rTwo, rBaseA, rAddr, rBaseV, rN, rZeroF, rMaxA, rN0]
    · simp [d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, Cslib.GenericRAM.Data.set, s0,
        hammingAngleRAMInitState, Cslib.GenericRAM.Data.init, loopMem_zero]

private lemma loop_step {n w k : ℕ} {u v : Fin n → F}
    {st : Cslib.GenericRAM.State (finiteFieldRAM F) 14}
    (hk : k < n) (hw_pc : 36 ≤ 2 ^ w) (hw_mem : 1 + 2 * n + Fintype.card F < 2 ^ w)
    (hinv : LoopInv u v k st) :
    ∃ st' steps, steps ≤ 18 ∧
      Cslib.GenericRAM.Runs w (hammingAngleRAMProgram F) st st' steps ∧
      LoopInv u v (k + 1) st' := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw_pc
  have hpc10 : st.pc = 10 := hinv.pc_eq
  have hd10 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) st = .next ⟨12, st.data⟩ := by
    have hbr := step_branch (F := F) (w := w) (s := st) (t := .wordLt) (args := ![rI, rN])
      (tgt := 12) (b := true) (by rw [hpc10]; omega) ?_ ?_ (by simp; omega)
      (by rw [hpc10]; simp [hammingAngleRAMProgram])
    · simpa using hbr
    · intro i; fin_cases i
      · simp [hinv.reg_I, fieldRAMAdmissible]; omega
      · simp [hinv.reg_N, fieldRAMAdmissible]; omega
    · simp [hinv.reg_I, hinv.reg_N, fieldRAMEvalTest, hk]
  let d13 := st.data.set rAddr (.inl (1 + k))
  let d14 := d13.set rU (.inr (u ⟨k, hk⟩))
  let d15 := d14.set rAddr (.inl (1 + n + k))
  let d16 := d15.set rV (.inr (v ⟨k, hk⟩))
  have hd12 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨12, st.data⟩ =
      .next ⟨13, d13⟩ := by
    refine step_op_alu (by dsimp; omega) (by dsimp; omega) ?_ ?_
      (by simp [fieldRAMAdmissible]; omega) rfl
    · intro i; fin_cases i
      · simp [hinv.reg_One, fieldRAMAdmissible, hw0]
      · simp [hinv.reg_I, fieldRAMAdmissible]; omega
    · simp [hinv.reg_One, hinv.reg_I, fieldRAMEvalOp]
  have hd13 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨13, d13⟩ =
      .next ⟨14, d14⟩ := by
    let a1 : ℕ := 1 + k
    have hmem : d13.mem a1 = .inr (u ⟨k, hk⟩) := by
      simp [a1, d13, Cslib.GenericRAM.Data.set, hinv.mem_eq, loopMem_u u v k hk]
    have hst := step_op_load (F := F) (w := w) (s := ⟨13, d13⟩) (d := rU) (a := rAddr)
      (addr := a1) (by dsimp; omega) (by dsimp; omega)
      (by simp [a1, d13, Cslib.GenericRAM.Data.set, Function.update]) (by dsimp [a1]; omega)
      (by dsimp; rw [hmem]; simp [fieldRAMAdmissible]) (by simp [hammingAngleRAMProgram])
    simpa [hmem, d14] using hst
  have hd14 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨14, d14⟩ =
      .next ⟨15, d15⟩ := by
    refine step_op_alu (by dsimp; omega) (by dsimp; omega) ?_ ?_
      (by simp [fieldRAMAdmissible]; omega) rfl
    · intro i; fin_cases i
      · simp [d14, d13, Cslib.GenericRAM.Data.set, Function.update, hinv.reg_BaseV,
          fieldRAMAdmissible, rBaseV, rU, rAddr]; omega
      · simp [d14, d13, Cslib.GenericRAM.Data.set, Function.update, hinv.reg_I,
          fieldRAMAdmissible, rI, rU, rAddr]; omega
    · simp [d14, d13, Cslib.GenericRAM.Data.set, Function.update, hinv.reg_BaseV, hinv.reg_I,
        fieldRAMEvalOp, rBaseV, rI, rU, rAddr]
  have hd15 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨15, d15⟩ =
      .next ⟨16, d16⟩ := by
    let a2 : ℕ := 1 + n + k
    have hmem : d15.mem a2 = .inr (v ⟨k, hk⟩) := by
      simp [a2, d15, d14, d13, Cslib.GenericRAM.Data.set, hinv.mem_eq, loopMem_v u v k hk]
    have hst := step_op_load (F := F) (w := w) (s := ⟨15, d15⟩) (d := rV) (a := rAddr)
      (addr := a2) (by dsimp; omega) (by dsimp; omega)
      (by simp [a2, d15, Cslib.GenericRAM.Data.set, Function.update]) (by dsimp [a2]; omega)
      (by dsimp; rw [hmem]; simp [fieldRAMAdmissible]) (by simp [hammingAngleRAMProgram])
    simpa [hmem, d16] using hst
  have hrU : d16.regs rU = .inr (u ⟨k, hk⟩) := by
    simp [d16, d15, d14, Cslib.GenericRAM.Data.set, Function.update, rU, rV, rAddr]
  have hrV : d16.regs rV = .inr (v ⟨k, hk⟩) := by
    simp [d16, Cslib.GenericRAM.Data.set, Function.update]
  have hrZeroF : d16.regs rZeroF = .inr (0 : F) := by
    simp [d16, d15, d14, d13, Cslib.GenericRAM.Data.set, Function.update, hinv.reg_ZeroF,
      rZeroF, rV, rAddr, rU]
  have hrOne : d16.regs rOne = .inl 1 := by
    simp [d16, d15, d14, d13, Cslib.GenericRAM.Data.set, Function.update, hinv.reg_One,
      rOne, rV, rAddr, rU]
  have hrI : d16.regs rI = .inl k := by
    simp [d16, d15, d14, d13, Cslib.GenericRAM.Data.set, Function.update, hinv.reg_I,
      rI, rV, rAddr, rU]
  have hrN0 : d16.regs rN0 = .inl (prefixJointZero u v k) := by
    simp [d16, d15, d14, d13, Cslib.GenericRAM.Data.set, Function.update, hinv.reg_N0,
      rN0, rV, rAddr, rU]
  have hrMaxA : d16.regs rMaxA = .inl (prefixMaxRatio u v k) := by
    simp [d16, d15, d14, d13, Cslib.GenericRAM.Data.set, Function.update, hinv.reg_MaxA,
      rMaxA, rV, rAddr, rU]
  have hrBaseA : d16.regs rBaseA = .inl (1 + 2 * n) := by
    simp [d16, d15, d14, d13, Cslib.GenericRAM.Data.set, Function.update, hinv.reg_BaseA,
      rBaseA, rV, rAddr, rU]
  have hpre : Cslib.GenericRAM.Runs w (hammingAngleRAMProgram F) st ⟨16, d16⟩ 5 :=
    runs_head hd10 (runs_head hd12 (runs_head hd13 (runs_head hd14 (runs_head hd15
      (Relation.RelatesInSteps.refl _)))))
  by_cases hu : u ⟨k, hk⟩ = 0
  · have hd16 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨16, d16⟩ =
        .next ⟨28, d16⟩ := by
      have hbr := step_branch (F := F) (w := w) (s := ⟨16, d16⟩) (t := .eq)
        (args := ![rU, rZeroF]) (tgt := 28) (b := true) (by dsimp; omega) ?_ ?_ (by simp; omega)
        (by simp [hammingAngleRAMProgram])
      · simpa using hbr
      · intro i; fin_cases i
        · simp [hrU, fieldRAMAdmissible]
        · simp [hrZeroF, fieldRAMAdmissible]
      · simp [hrU, hrZeroF, fieldRAMEvalTest, hu]
    by_cases hv : v ⟨k, hk⟩ = 0
    · have hd28 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨28, d16⟩ =
          .next ⟨30, d16⟩ := by
        have hbr := step_branch (F := F) (w := w) (s := ⟨28, d16⟩) (t := .eq)
          (args := ![rV, rZeroF]) (tgt := 30) (b := true) (by dsimp; omega) ?_ ?_ (by simp; omega)
          (by simp [hammingAngleRAMProgram])
        · simpa using hbr
        · intro i; fin_cases i
          · simp [hrV, fieldRAMAdmissible]
          · simp [hrZeroF, fieldRAMAdmissible]
        · simp [hrV, hrZeroF, fieldRAMEvalTest, hv]
      let d31 := d16.set rN0 (.inl (prefixJointZero u v k + 1))
      let d32 := d31.set rI (.inl (k + 1))
      have hN0_le : prefixJointZero u v k + 1 ≤ n := by
        have hs := prefixJointZero_le u v (k + 1)
        rw [prefixJointZero_succ u v hk] at hs
        simpa [hu, hv] using hs
      have hd30 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨30, d16⟩ =
          .next ⟨31, d31⟩ := by
        refine step_op_alu (by dsimp; omega) (by dsimp; omega) ?_ ?_
          (by simp [fieldRAMAdmissible]; omega) rfl
        · intro i; fin_cases i
          · simp [hrN0, fieldRAMAdmissible]; have := prefixJointZero_le u v k; omega
          · simp [hrOne, fieldRAMAdmissible, hw0]
        · simp [hrN0, hrOne, fieldRAMEvalOp]
      have hd31 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨31, d31⟩ =
          .next ⟨32, d32⟩ := by
        refine step_op_alu (by dsimp; omega) (by dsimp; omega) ?_ ?_
          (by simp [fieldRAMAdmissible]; omega) rfl
        · intro i; fin_cases i
          · simp [d31, Cslib.GenericRAM.Data.set, Function.update, hrI, fieldRAMAdmissible,
              rI, rN0]; omega
          · simp [d31, Cslib.GenericRAM.Data.set, Function.update, hrOne, fieldRAMAdmissible,
              rOne, rN0, hw0]
        · simp [d31, Cslib.GenericRAM.Data.set, Function.update, hrI, hrOne, fieldRAMEvalOp,
            rI, rOne, rN0]
      have hd32 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨32, d32⟩ =
          .next ⟨10, d32⟩ :=
        step_jump (by dsimp; omega) (by omega) (by simp [hammingAngleRAMProgram])
      refine ⟨⟨10, d32⟩, 10, by omega, ?_, ?_⟩
      · simpa using hpre.trans (runs_head hd16 (runs_head hd28 (runs_head hd30
          (runs_head hd31 (runs_head hd32 (Relation.RelatesInSteps.refl _))))))
      · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [d32, d31, d16, d15, d14, d13, Cslib.GenericRAM.Data.set, Function.update,
            hinv.reg_N, rN, rI, rN0, rV, rAddr, rU]
        · simp [d32, Cslib.GenericRAM.Data.set, Function.update]
        · simp [d32, d31, Cslib.GenericRAM.Data.set, Function.update, prefixJointZero_succ u v hk,
            hu, hv, rN0, rI]
        · simp [d32, d31, hrMaxA, Cslib.GenericRAM.Data.set, Function.update,
            prefixMaxRatio_succ_of_zero u v hk (Or.inl hu), rMaxA, rI, rN0]
        · simp [d32, d31, d16, d15, d14, d13, Cslib.GenericRAM.Data.set, Function.update,
            hinv.reg_BaseV, rBaseV, rI, rN0, rV, rAddr, rU]
        · simp [d32, d31, hrBaseA, Cslib.GenericRAM.Data.set, Function.update, rBaseA, rI, rN0]
        · simp [d32, d31, hrZeroF, Cslib.GenericRAM.Data.set, Function.update, rZeroF, rI, rN0]
        · simp [d32, d31, hrOne, Cslib.GenericRAM.Data.set, Function.update, rOne, rI, rN0]
        · simp [d32, d31, d16, d15, d14, d13, Cslib.GenericRAM.Data.set, Function.update,
            hinv.reg_Two, rTwo, rI, rN0, rV, rAddr, rU]
        · simp [d32, d31, d16, d15, d14, d13, Cslib.GenericRAM.Data.set, hinv.mem_eq,
            loopMem_succ_of_zero u v hk (Or.inl hu)]
    · have hd28 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨28, d16⟩ =
          .next ⟨29, d16⟩ := by
        have hbr := step_branch (F := F) (w := w) (s := ⟨28, d16⟩) (t := .eq)
          (args := ![rV, rZeroF]) (tgt := 30) (b := false) (by dsimp; omega) ?_ ?_ (by simp; omega)
          (by simp [hammingAngleRAMProgram])
        · simpa using hbr
        · intro i; fin_cases i
          · simp [hrV, fieldRAMAdmissible]
          · simp [hrZeroF, fieldRAMAdmissible]
        · simp [hrV, hrZeroF, fieldRAMEvalTest, hv]
      have hd29 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨29, d16⟩ =
          .next ⟨31, d16⟩ :=
        step_jump (by dsimp; omega) (by omega) (by simp [hammingAngleRAMProgram])
      let d32 := d16.set rI (.inl (k + 1))
      have hd31 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨31, d16⟩ =
          .next ⟨32, d32⟩ := by
        refine step_op_alu (by dsimp; omega) (by dsimp; omega) ?_ ?_
          (by simp [fieldRAMAdmissible]; omega) rfl
        · intro i; fin_cases i
          · simp [hrI, fieldRAMAdmissible]; omega
          · simp [hrOne, fieldRAMAdmissible, hw0]
        · simp [hrI, hrOne, fieldRAMEvalOp]
      have hd32 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨32, d32⟩ =
          .next ⟨10, d32⟩ :=
        step_jump (by dsimp; omega) (by omega) (by simp [hammingAngleRAMProgram])
      refine ⟨⟨10, d32⟩, 10, by omega, ?_, ?_⟩
      · simpa using hpre.trans (runs_head hd16 (runs_head hd28 (runs_head hd29
          (runs_head hd31 (runs_head hd32 (Relation.RelatesInSteps.refl _))))))
      · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [d32, d16, d15, d14, d13, Cslib.GenericRAM.Data.set, Function.update, hinv.reg_N,
            rN, rI, rV, rAddr, rU]
        · simp [d32, Cslib.GenericRAM.Data.set, Function.update]
        · simp [d32, hrN0, Cslib.GenericRAM.Data.set, Function.update, prefixJointZero_succ u v hk,
            hv, rN0, rI]
        · simp [d32, hrMaxA, Cslib.GenericRAM.Data.set, Function.update,
            prefixMaxRatio_succ_of_zero u v hk (Or.inl hu), rMaxA, rI]
        · simp [d32, d16, d15, d14, d13, Cslib.GenericRAM.Data.set, Function.update,
            hinv.reg_BaseV, rBaseV, rI, rV, rAddr, rU]
        · simp [d32, hrBaseA, Cslib.GenericRAM.Data.set, Function.update, rBaseA, rI]
        · simp [d32, hrZeroF, Cslib.GenericRAM.Data.set, Function.update, rZeroF, rI]
        · simp [d32, hrOne, Cslib.GenericRAM.Data.set, Function.update, rOne, rI]
        · simp [d32, d16, d15, d14, d13, Cslib.GenericRAM.Data.set, Function.update, hinv.reg_Two,
            rTwo, rI, rV, rAddr, rU]
        · simp [d32, d16, d15, d14, d13, Cslib.GenericRAM.Data.set, hinv.mem_eq,
            loopMem_succ_of_zero u v hk (Or.inl hu)]
  · have hd16 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨16, d16⟩ =
        .next ⟨17, d16⟩ := by
      have hbr := step_branch (F := F) (w := w) (s := ⟨16, d16⟩) (t := .eq)
        (args := ![rU, rZeroF]) (tgt := 28) (b := false) (by dsimp; omega) ?_ ?_ (by simp; omega)
        (by simp [hammingAngleRAMProgram])
      · simpa using hbr
      · intro i; fin_cases i
        · simp [hrU, fieldRAMAdmissible]
        · simp [hrZeroF, fieldRAMAdmissible]
      · simp [hrU, hrZeroF, fieldRAMEvalTest, hu]
    by_cases hv : v ⟨k, hk⟩ = 0
    · have hd17 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨17, d16⟩ =
          .next ⟨31, d16⟩ := by
        have hbr := step_branch (F := F) (w := w) (s := ⟨17, d16⟩) (t := .eq)
          (args := ![rV, rZeroF]) (tgt := 31) (b := true) (by dsimp; omega) ?_ ?_ (by simp; omega)
          (by simp [hammingAngleRAMProgram])
        · simpa using hbr
        · intro i; fin_cases i
          · simp [hrV, fieldRAMAdmissible]
          · simp [hrZeroF, fieldRAMAdmissible]
        · simp [hrV, hrZeroF, fieldRAMEvalTest, hv]
      let d32 := d16.set rI (.inl (k + 1))
      have hd31 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨31, d16⟩ =
          .next ⟨32, d32⟩ := by
        refine step_op_alu (by dsimp; omega) (by dsimp; omega) ?_ ?_
          (by simp [fieldRAMAdmissible]; omega) rfl
        · intro i; fin_cases i
          · simp [hrI, fieldRAMAdmissible]; omega
          · simp [hrOne, fieldRAMAdmissible, hw0]
        · simp [hrI, hrOne, fieldRAMEvalOp]
      have hd32 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨32, d32⟩ =
          .next ⟨10, d32⟩ :=
        step_jump (by dsimp; omega) (by omega) (by simp [hammingAngleRAMProgram])
      refine ⟨⟨10, d32⟩, 9, by omega, ?_, ?_⟩
      · simpa using hpre.trans (runs_head hd16 (runs_head hd17 (runs_head hd31
          (runs_head hd32 (Relation.RelatesInSteps.refl _)))))
      · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [d32, d16, d15, d14, d13, Cslib.GenericRAM.Data.set, Function.update, hinv.reg_N,
            rN, rI, rV, rAddr, rU]
        · simp [d32, Cslib.GenericRAM.Data.set, Function.update]
        · simp [d32, hrN0, Cslib.GenericRAM.Data.set, Function.update, prefixJointZero_succ u v hk,
            hu, rN0, rI]
        · simp [d32, hrMaxA, Cslib.GenericRAM.Data.set, Function.update,
            prefixMaxRatio_succ_of_zero u v hk (Or.inr hv), rMaxA, rI]
        · simp [d32, d16, d15, d14, d13, Cslib.GenericRAM.Data.set, Function.update,
            hinv.reg_BaseV, rBaseV, rI, rV, rAddr, rU]
        · simp [d32, hrBaseA, Cslib.GenericRAM.Data.set, Function.update, rBaseA, rI]
        · simp [d32, hrZeroF, Cslib.GenericRAM.Data.set, Function.update, rZeroF, rI]
        · simp [d32, hrOne, Cslib.GenericRAM.Data.set, Function.update, rOne, rI]
        · simp [d32, d16, d15, d14, d13, Cslib.GenericRAM.Data.set, Function.update, hinv.reg_Two,
            rTwo, rI, rV, rAddr, rU]
        · simp [d32, d16, d15, d14, d13, Cslib.GenericRAM.Data.set, hinv.mem_eq,
            loopMem_succ_of_zero u v hk (Or.inr hv)]
    · have hd17 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨17, d16⟩ =
          .next ⟨18, d16⟩ := by
        have hbr := step_branch (F := F) (w := w) (s := ⟨17, d16⟩) (t := .eq)
          (args := ![rV, rZeroF]) (tgt := 31) (b := false) (by dsimp; omega) ?_ ?_ (by simp; omega)
          (by simp [hammingAngleRAMProgram])
        · simpa using hbr
        · intro i; fin_cases i
          · simp [hrV, fieldRAMAdmissible]
          · simp [hrZeroF, fieldRAMAdmissible]
        · simp [hrV, hrZeroF, fieldRAMEvalTest, hv]
      let c₀ : Fˣ := Units.mk0 (u ⟨k, hk⟩ / v ⟨k, hk⟩) (div_ne_zero hu hv)
      let idx := (Fintype.equivFin F (c₀ : F)).val
      let addr := 1 + 2 * n + idx
      let cnt := prefixRatioMatch u v k c₀
      have hidx_lt : idx < Fintype.card F := (Fintype.equivFin F (c₀ : F)).isLt
      have hcnt_le : cnt + 1 ≤ n := by
        have hs := prefixRatioMatch_le u v (k + 1) c₀
        have hsucc := prefixRatioMatch_succ_of_ne u v hk hu hv c₀
        rw [ite_eq_left (rfl : c₀ = _)] at hsucc
        change cnt + 1 ≤ n
        rw [← hsucc]
        exact hs
      let d18 := d16.set rRatio (.inr (c₀ : F))
      let d19 := d18.set rAddr (.inl idx)
      let d20 := d19.set rAddr (.inl addr)
      let d21 := d20.set rCount (.inl cnt)
      let d22 := d21.set rCount (.inl (cnt + 1))
      let d23 := d22.write addr (.inl (cnt + 1))
      have hd18_step : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨18, d16⟩ =
          .next ⟨19, d18⟩ := by
        refine step_op_alu (by dsimp; omega) (by dsimp; omega) ?_ ?_
          (by simp [fieldRAMAdmissible]) rfl
        · intro i; fin_cases i
          · simp [hrU, fieldRAMAdmissible]
          · simp [hrV, fieldRAMAdmissible]
        · simp [hrU, hrV, fieldRAMEvalOp, hv, c₀]
      have hd19_step : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨19, d18⟩ =
          .next ⟨20, d19⟩ := by
        refine step_op_alu (by dsimp; omega) (by dsimp; omega) ?_ ?_
          (by simp [fieldRAMAdmissible]; omega) rfl
        · intro i; fin_cases i
          simp [d18, Cslib.GenericRAM.Data.set, Function.update, fieldRAMAdmissible]
        · simp [d18, Cslib.GenericRAM.Data.set, Function.update, fieldRAMEvalOp, idx]
      have hd20_step : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨20, d19⟩ =
          .next ⟨21, d20⟩ := by
        refine step_op_alu (by dsimp; omega) (by dsimp; omega) ?_ ?_
          (by simp [fieldRAMAdmissible]; omega) rfl
        · intro i; fin_cases i
          · simp [d19, d18, Cslib.GenericRAM.Data.set, Function.update, hrBaseA,
              fieldRAMAdmissible, rBaseA, rAddr, rRatio]; omega
          · simp [d19, Cslib.GenericRAM.Data.set, Function.update, fieldRAMAdmissible]; omega
        · simp [d19, d18, Cslib.GenericRAM.Data.set, Function.update, hrBaseA, fieldRAMEvalOp,
            addr, rBaseA, rAddr, rRatio]
      have hd21_step : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨21, d20⟩ =
          .next ⟨22, d21⟩ := by
        have hmem : d20.mem addr = .inl cnt := by
          simp [d20, d19, d18, d16, d15, d14, d13, Cslib.GenericRAM.Data.set, hinv.mem_eq, addr,
            idx, loopMem_ratio, cnt]
        have hst := step_op_load (F := F) (w := w) (s := ⟨21, d20⟩) (d := rCount) (a := rAddr)
          (addr := addr) (by dsimp; omega) (by dsimp; omega)
          (by simp [d20, Cslib.GenericRAM.Data.set, Function.update]) (by dsimp [addr]; omega)
          (by dsimp; rw [hmem]; simp [fieldRAMAdmissible]; omega)
          (by simp [hammingAngleRAMProgram])
        simpa [hmem, d21] using hst
      have hd22_step : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨22, d21⟩ =
          .next ⟨23, d22⟩ := by
        refine step_op_alu (by dsimp; omega) (by dsimp; omega) ?_ ?_
          (by simp [fieldRAMAdmissible]; omega) rfl
        · intro i; fin_cases i
          · simp [d21, Cslib.GenericRAM.Data.set, Function.update, fieldRAMAdmissible]; omega
          · simp [d21, d20, d19, d18, Cslib.GenericRAM.Data.set, Function.update, hrOne,
              fieldRAMAdmissible, rOne, rCount, rAddr, rRatio, hw0]
        · simp [d21, d20, d19, d18, Cslib.GenericRAM.Data.set, Function.update, hrOne,
            fieldRAMEvalOp, rOne, rCount, rAddr, rRatio]
      have hd23_step : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨23, d22⟩ =
          .next ⟨24, d23⟩ := by
        refine step_op_store (F := F) (w := w) (s := ⟨23, d22⟩) (a := rAddr) (src := rCount)
          (addr := addr) (by dsimp; omega) (by dsimp; omega) ?_ (by dsimp [addr]; omega) ?_
          (by simp [hammingAngleRAMProgram])
        · simp [d22, d21, d20, Cslib.GenericRAM.Data.set, Function.update, rAddr, rCount]
        · simp [d22, Cslib.GenericRAM.Data.set, Function.update, fieldRAMAdmissible]; omega
      have hmid : Cslib.GenericRAM.Runs w (hammingAngleRAMProgram F) ⟨16, d16⟩ ⟨24, d23⟩ 8 :=
        runs_head hd16 (runs_head hd17 (runs_head hd18_step (runs_head hd19_step
          (runs_head hd20_step (runs_head hd21_step (runs_head hd22_step
            (runs_head hd23_step (Relation.RelatesInSteps.refl _))))))))
      have hmem23 : d23.mem = loopMem u v (k + 1) := by
        have hsucc := loopMem_succ_of_ne u v hk hu hv
        dsimp only at hsucc
        rw [hsucc]
        simp [d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18, d16, d15, d14, d13,
          Cslib.GenericRAM.Data.set, hinv.mem_eq, c₀, addr, idx, cnt]
      have hmax23 : d23.regs rMaxA = .inl (prefixMaxRatio u v k) := by
        simp [d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18,
          Cslib.GenericRAM.Data.set, Function.update, hrMaxA, rMaxA, rCount, rAddr, rRatio]
      have hcnt23 : d23.regs rCount = .inl (cnt + 1) := by
        simp [d23, Cslib.GenericRAM.Data.write, d22, Cslib.GenericRAM.Data.set, Function.update]
      by_cases hlt : prefixMaxRatio u v k < cnt + 1
      · have hd24 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨24, d23⟩ =
            .next ⟨26, d23⟩ := by
          have hbr := step_branch (F := F) (w := w) (s := ⟨24, d23⟩) (t := .wordLt)
            (args := ![rMaxA, rCount]) (tgt := 26) (b := true) (by dsimp; omega) ?_ ?_
            (by simp; omega) (by simp [hammingAngleRAMProgram])
          · simpa using hbr
          · intro i; fin_cases i
            · simp [hmax23, fieldRAMAdmissible]; have := prefixMaxRatio_le u v k; omega
            · simp [hcnt23, fieldRAMAdmissible]; omega
          · simp [hmax23, hcnt23, fieldRAMEvalTest, hlt]
        let d26 := d23.set rMaxA (.inl (cnt + 1))
        have hd26 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨26, d23⟩ =
            .next ⟨27, d26⟩ := by
          have hcp := step_op_copy (F := F) (w := w) (s := ⟨26, d23⟩) (d := rMaxA) (src := rCount)
            (by dsimp; omega) (by dsimp; omega)
            (by dsimp; simp [hcnt23, fieldRAMAdmissible]; omega) (by simp [hammingAngleRAMProgram])
          simpa [hcnt23, d26] using hcp
        have hd27 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨27, d26⟩ =
            .next ⟨31, d26⟩ :=
          step_jump (by dsimp; omega) (by omega) (by simp [hammingAngleRAMProgram])
        let d32 := d26.set rI (.inl (k + 1))
        have hd31 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨31, d26⟩ =
            .next ⟨32, d32⟩ := by
          refine step_op_alu (by dsimp; omega) (by dsimp; omega) ?_ ?_
            (by simp [fieldRAMAdmissible]; omega) rfl
          · intro i; fin_cases i
            · simp [d26, d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18,
                Cslib.GenericRAM.Data.set, Function.update, hrI, fieldRAMAdmissible,
                rI, rMaxA, rCount, rAddr, rRatio]; omega
            · simp [d26, d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18,
                Cslib.GenericRAM.Data.set, Function.update, hrOne, fieldRAMAdmissible,
                rOne, rMaxA, rCount, rAddr, rRatio, hw0]
          · simp [d26, d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18,
              Cslib.GenericRAM.Data.set, Function.update, hrI, hrOne, fieldRAMEvalOp,
              rI, rOne, rMaxA, rCount, rAddr, rRatio]
        have hd32 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨32, d32⟩ =
            .next ⟨10, d32⟩ :=
          step_jump (by dsimp; omega) (by omega) (by simp [hammingAngleRAMProgram])
        refine ⟨⟨10, d32⟩, 18, by omega, ?_, ?_⟩
        · simpa using (hpre.trans hmid).trans (runs_head hd24 (runs_head hd26 (runs_head hd27
            (runs_head hd31 (runs_head hd32 (Relation.RelatesInSteps.refl _))))))
        · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [d32, d26, d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18, d16, d15,
              d14, d13, Cslib.GenericRAM.Data.set, Function.update, hinv.reg_N,
              rN, rI, rMaxA, rCount, rAddr, rRatio, rV, rU]
          · simp [d32, Cslib.GenericRAM.Data.set, Function.update]
          · simp [d32, d26, d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18,
              Cslib.GenericRAM.Data.set, Function.update, hrN0, prefixJointZero_succ u v hk, hu,
              rN0, rI, rMaxA, rCount, rAddr, rRatio]
          · have hmax_eq : prefixMaxRatio u v (k + 1) = cnt + 1 := by
              rw [prefixMaxRatio_succ_of_ne u v hk hu hv]
              exact max_eq_right hlt.le
            simp [d32, d26, Cslib.GenericRAM.Data.set, Function.update, hmax_eq, rMaxA, rI]
          · simp [d32, d26, d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18, d16, d15,
              d14, d13, Cslib.GenericRAM.Data.set, Function.update, hinv.reg_BaseV,
              rBaseV, rI, rMaxA, rCount, rAddr, rRatio, rV, rU]
          · simp [d32, d26, d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18,
              Cslib.GenericRAM.Data.set, Function.update, hrBaseA,
              rBaseA, rI, rMaxA, rCount, rAddr, rRatio]
          · simp [d32, d26, d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18,
              Cslib.GenericRAM.Data.set, Function.update, hrZeroF,
              rZeroF, rI, rMaxA, rCount, rAddr, rRatio]
          · simp [d32, d26, d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18,
              Cslib.GenericRAM.Data.set, Function.update, hrOne,
              rOne, rI, rMaxA, rCount, rAddr, rRatio]
          · simp [d32, d26, d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18, d16, d15,
              d14, d13, Cslib.GenericRAM.Data.set, Function.update, hinv.reg_Two,
              rTwo, rI, rMaxA, rCount, rAddr, rRatio, rV, rU]
          · simp [d32, d26, d23, Cslib.GenericRAM.Data.set, hmem23]
      · have hd24 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨24, d23⟩ =
            .next ⟨25, d23⟩ := by
          have hbr := step_branch (F := F) (w := w) (s := ⟨24, d23⟩) (t := .wordLt)
            (args := ![rMaxA, rCount]) (tgt := 26) (b := false) (by dsimp; omega) ?_ ?_
            (by simp; omega) (by simp [hammingAngleRAMProgram])
          · simpa using hbr
          · intro i; fin_cases i
            · simp [hmax23, fieldRAMAdmissible]; have := prefixMaxRatio_le u v k; omega
            · simp [hcnt23, fieldRAMAdmissible]; omega
          · simp [hmax23, hcnt23, fieldRAMEvalTest, hlt]
        have hd25 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨25, d23⟩ =
            .next ⟨27, d23⟩ :=
          step_jump (by dsimp; omega) (by omega) (by simp [hammingAngleRAMProgram])
        have hd27 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨27, d23⟩ =
            .next ⟨31, d23⟩ :=
          step_jump (by dsimp; omega) (by omega) (by simp [hammingAngleRAMProgram])
        let d32 := d23.set rI (.inl (k + 1))
        have hd31 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨31, d23⟩ =
            .next ⟨32, d32⟩ := by
          refine step_op_alu (by dsimp; omega) (by dsimp; omega) ?_ ?_
            (by simp [fieldRAMAdmissible]; omega) rfl
          · intro i; fin_cases i
            · simp [d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18,
                Cslib.GenericRAM.Data.set, Function.update, hrI, fieldRAMAdmissible,
                rI, rCount, rAddr, rRatio]; omega
            · simp [d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18,
                Cslib.GenericRAM.Data.set, Function.update, hrOne, fieldRAMAdmissible,
                rOne, rCount, rAddr, rRatio, hw0]
          · simp [d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18,
              Cslib.GenericRAM.Data.set, Function.update, hrI, hrOne, fieldRAMEvalOp,
              rI, rOne, rCount, rAddr, rRatio]
        have hd32 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨32, d32⟩ =
            .next ⟨10, d32⟩ :=
          step_jump (by dsimp; omega) (by omega) (by simp [hammingAngleRAMProgram])
        refine ⟨⟨10, d32⟩, 18, by omega, ?_, ?_⟩
        · simpa using (hpre.trans hmid).trans (runs_head hd24 (runs_head hd25 (runs_head hd27
            (runs_head hd31 (runs_head hd32 (Relation.RelatesInSteps.refl _))))))
        · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [d32, d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18, d16, d15, d14,
              d13, Cslib.GenericRAM.Data.set, Function.update, hinv.reg_N,
              rN, rI, rCount, rAddr, rRatio, rV, rU]
          · simp [d32, Cslib.GenericRAM.Data.set, Function.update]
          · simp [d32, d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18,
              Cslib.GenericRAM.Data.set, Function.update, hrN0, prefixJointZero_succ u v hk, hu,
              rN0, rI, rCount, rAddr, rRatio]
          · have hmax_eq : prefixMaxRatio u v (k + 1) = prefixMaxRatio u v k := by
              rw [prefixMaxRatio_succ_of_ne u v hk hu hv]
              exact max_eq_left (Nat.le_of_not_lt hlt)
            simp [d32, hmax23, Cslib.GenericRAM.Data.set, Function.update, hmax_eq, rMaxA, rI]
          · simp [d32, d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18, d16, d15, d14,
              d13, Cslib.GenericRAM.Data.set, Function.update, hinv.reg_BaseV,
              rBaseV, rI, rCount, rAddr, rRatio, rV, rU]
          · simp [d32, d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18,
              Cslib.GenericRAM.Data.set, Function.update, hrBaseA,
              rBaseA, rI, rCount, rAddr, rRatio]
          · simp [d32, d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18,
              Cslib.GenericRAM.Data.set, Function.update, hrZeroF,
              rZeroF, rI, rCount, rAddr, rRatio]
          · simp [d32, d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18,
              Cslib.GenericRAM.Data.set, Function.update, hrOne, rOne, rI, rCount, rAddr, rRatio]
          · simp [d32, d23, Cslib.GenericRAM.Data.write, d22, d21, d20, d19, d18, d16, d15, d14,
              d13, Cslib.GenericRAM.Data.set, Function.update, hinv.reg_Two,
              rTwo, rI, rCount, rAddr, rRatio, rV, rU]
          · simp [d32, Cslib.GenericRAM.Data.set, hmem23]

private lemma loop_run {n w : ℕ} (u v : Fin n → F)
    (hw_pc : 36 ≤ 2 ^ w) (hw_mem : 1 + 2 * n + Fintype.card F < 2 ^ w) :
    ∀ k ≤ n, ∃ st steps, steps ≤ 10 + 18 * k ∧
      Cslib.GenericRAM.Runs w (hammingAngleRAMProgram F)
        (hammingAngleRAMInitState u v) st steps ∧ LoopInv u v k st := by
  intro k hk
  induction k with
  | zero =>
    obtain ⟨st, hr, hinv⟩ := init_to_loop u v hw_pc hw_mem
    exact ⟨st, 10, by omega, hr, hinv⟩
  | succ k ih =>
    obtain ⟨st, steps, hsteps, hr, hinv⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨st', dsteps, hdsteps, hr', hinv'⟩ := loop_step hk hw_pc hw_mem hinv
    exact ⟨st', steps + dsteps, by omega, hr.trans hr', hinv'⟩

private lemma exit_halt {n w : ℕ} {u v : Fin n → F}
    {st : Cslib.GenericRAM.State (finiteFieldRAM F) 14}
    (hw_pc : 36 ≤ 2 ^ w) (hw_mem : 1 + 2 * n + Fintype.card F < 2 ^ w)
    (hinv : LoopInv u v n st) :
    Cslib.GenericRAM.Executes w (hammingAngleRAMProgram F) st (.inl (hammingAngle u v)) 5 := by
  have hpc10 : st.pc = 10 := hinv.pc_eq
  have hd10 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) st = .next ⟨11, st.data⟩ := by
    have hbr := step_branch (F := F) (w := w) (s := st) (t := .wordLt) (args := ![rI, rN])
      (tgt := 12) (b := false) (by rw [hpc10]; omega) ?_ ?_ (by simp; omega)
      (by rw [hpc10]; simp [hammingAngleRAMProgram])
    · simpa [hpc10] using hbr
    · intro i; fin_cases i
      · simp [hinv.reg_I, fieldRAMAdmissible]; omega
      · simp [hinv.reg_N, fieldRAMAdmissible]; omega
    · simp [hinv.reg_I, hinv.reg_N, fieldRAMEvalTest]
  have hd11 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨11, st.data⟩ =
      .next ⟨33, st.data⟩ :=
    step_jump (by dsimp; omega) (by omega) (by simp [hammingAngleRAMProgram])
  have hN0_le : prefixJointZero u v n ≤ n := prefixJointZero_le u v n
  have hmax_le : prefixMaxRatio u v n ≤ n - prefixJointZero u v n := by
    rw [prefixJointZero_eq]
    exact prefixMaxRatio_le_sub u v
  let d34 := st.data.set rAddr (.inl (n - prefixJointZero u v n))
  let d35 := d34.set rAddr (.inl (n - prefixJointZero u v n - prefixMaxRatio u v n))
  have hd33 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨33, st.data⟩ =
      .next ⟨34, d34⟩ := by
    refine step_op_alu (by dsimp; omega) (by dsimp; omega) ?_ ?_
      (by simp [fieldRAMAdmissible]; omega) rfl
    · intro i; fin_cases i
      · simp [hinv.reg_N, fieldRAMAdmissible]; omega
      · simp [hinv.reg_N0, fieldRAMAdmissible]; omega
    · simp [hinv.reg_N, hinv.reg_N0, fieldRAMEvalOp, hN0_le]
  have hd34 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨34, d34⟩ =
      .next ⟨35, d35⟩ := by
    refine step_op_alu (by dsimp; omega) (by dsimp; omega) ?_ ?_
      (by simp [fieldRAMAdmissible]; omega) rfl
    · intro i; fin_cases i
      · simp [d34, Cslib.GenericRAM.Data.set, Function.update, fieldRAMAdmissible]; omega
      · simp [d34, Cslib.GenericRAM.Data.set, Function.update, hinv.reg_MaxA,
          fieldRAMAdmissible, rMaxA, rAddr]; omega
    · simp [d34, Cslib.GenericRAM.Data.set, Function.update, hinv.reg_MaxA, fieldRAMEvalOp,
        hmax_le, rMaxA, rAddr]
  have hangle : n - prefixJointZero u v n - prefixMaxRatio u v n = hammingAngle u v := by
    rw [prefixJointZero_eq, prefixMaxRatio, hammingAngle_eq_card_sub_jointZeroCount_sub_sup',
      Fintype.card_fin]
    congr 2
    ext c
    exact prefixRatioMatch_eq u v c
  have hd35 : Cslib.GenericRAM.step w (hammingAngleRAMProgram F) ⟨35, d35⟩ =
      .halt (.inl (hammingAngle u v)) := by
    have hh := step_halt (F := F) (w := w) (s := ⟨35, d35⟩) (i := rAddr) (by dsimp; omega)
      (by dsimp; simp [d35, Cslib.GenericRAM.Data.set, Function.update, fieldRAMAdmissible]; omega)
      (by simp [hammingAngleRAMProgram])
    simpa [d35, Cslib.GenericRAM.Data.set, Function.update, hangle] using hh
  exact Cslib.GenericRAM.Executes.head hd10
    (.head hd11 (.head hd33 (.head hd34 (.halt hd35))))

/-- **Proposition 4.3 (RAM execution & linear step bound)**: for any finite field $F$, any
vectors $u, v \in F^n$, and any word width $w$ accommodating the 36-instruction program and the
address range $1 + 2n + |F|$, `hammingAngleRAMProgram F` halts on `hammingAngleRAMInitState u v`
with output `.inl (hammingAngle u v)` in `T ≤ 18 * n + 15` unit-cost RAM steps. -/
theorem hammingAngleRAMProgram_executes {n w : ℕ} (u v : Fin n → F)
    (hw_pc : 36 ≤ 2 ^ w) (hw_mem : 1 + 2 * n + Fintype.card F < 2 ^ w) :
    ∃ T, T ≤ 18 * n + 15 ∧
      Cslib.GenericRAM.Executes w (hammingAngleRAMProgram F)
        (hammingAngleRAMInitState u v) (.inl (hammingAngle u v)) T := by
  obtain ⟨st, steps, hsteps, hr, hinv⟩ := loop_run u v hw_pc hw_mem n le_rfl
  refine ⟨steps + 5, by omega, Cslib.GenericRAM.Executes.of_runs hr (exit_halt hw_pc hw_mem hinv)⟩

end ProgramAndVerification

/-- Canonical word width sufficient to execute `hammingAngleRAMProgram` on dimension-$n$ inputs
over $F$: guarantees $36 \le 2^w$ and $1 + 2n + |F| < 2^w$. -/
@[nolint defsWithUnderscore]
def hammingAngleRAMWidth (F : Type*) [Fintype F] (n : ℕ) : ℕ :=
  Nat.clog 2 (max 36 (2 + 2 * n + Fintype.card F))

section TimeAndBigO

private lemma hammingAngleRAMWidth_pc (F : Type*) [Fintype F] (n : ℕ) :
    36 ≤ 2 ^ hammingAngleRAMWidth F n :=
  (le_max_left _ _).trans (Nat.le_pow_clog (by decide) _)

private lemma hammingAngleRAMWidth_mem (F : Type*) [Fintype F] (n : ℕ) :
    1 + 2 * n + Fintype.card F < 2 ^ hammingAngleRAMWidth F n := by
  have h : max 36 (2 + 2 * n + Fintype.card F) ≤ 2 ^ hammingAngleRAMWidth F n :=
    Nat.le_pow_clog (by decide) (max 36 (2 + 2 * n + Fintype.card F))
  have h2 := le_max_right 36 (2 + 2 * n + Fintype.card F)
  omega

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Exact execution step count of `hammingAngleRAMProgram` on `u, v : Fin n → F` at the
canonical word width `hammingAngleRAMWidth F n`. -/
@[nolint defsWithUnderscore]
noncomputable def hammingAngleRAMTime {n : ℕ} (u v : Fin n → F) : ℕ :=
  ((Cslib.GenericRAM.run (hammingAngleRAMWidth F n) (hammingAngleRAMProgram F)
    (18 * n + 15) (hammingAngleRAMInitState u v)).map Prod.snd).getD 0

/-- `hammingAngleRAMProgram` executes on `(u, v)` and returns `.inl (hammingAngle u v)` in
exactly `hammingAngleRAMTime u v` unit-cost RAM steps. -/
theorem hammingAngleRAM_executes {n : ℕ} (u v : Fin n → F) :
    Cslib.GenericRAM.Executes (hammingAngleRAMWidth F n) (hammingAngleRAMProgram F)
      (hammingAngleRAMInitState u v) (.inl (hammingAngle u v)) (hammingAngleRAMTime u v) := by
  obtain ⟨T, hT, hex⟩ := hammingAngleRAMProgram_executes u v
    (hammingAngleRAMWidth_pc F n) (hammingAngleRAMWidth_mem F n)
  have hrun : Cslib.GenericRAM.run (hammingAngleRAMWidth F n) (hammingAngleRAMProgram F)
      (18 * n + 15) (hammingAngleRAMInitState u v) = some (.inl (hammingAngle u v), T) :=
    Cslib.GenericRAM.run_mono hex.run_eq hT
  have htime : hammingAngleRAMTime u v = T := by
    simp [hammingAngleRAMTime, hrun]
  rwa [htime]

/-- Linear step bound: `hammingAngleRAMTime u v ≤ 18 * n + 15`. -/
theorem hammingAngleRAMTime_le {n : ℕ} (u v : Fin n → F) :
    hammingAngleRAMTime u v ≤ 18 * n + 15 := by
  obtain ⟨T, hT, hex⟩ := hammingAngleRAMProgram_executes u v
    (hammingAngleRAMWidth_pc F n) (hammingAngleRAMWidth_mem F n)
  have hrun : Cslib.GenericRAM.run (hammingAngleRAMWidth F n) (hammingAngleRAMProgram F)
      (18 * n + 15) (hammingAngleRAMInitState u v) = some (.inl (hammingAngle u v), T) :=
    Cslib.GenericRAM.run_mono hex.run_eq hT
  have htime : hammingAngleRAMTime u v = T := by
    simp [hammingAngleRAMTime, hrun]
  rwa [htime]

/-- **Proposition 4.3 (Asymptotic $O(n)$ RAM runtime)**: the unit-cost finite-field algebraic RAM
program `hammingAngleRAMProgram F` computes $\mathrm{angle}_H(u, v)$ for all $u, v \in F^n$
in asymptotic time $O(n)$ (`Cslib.CostIsBigO` along `Filter.atTop`). -/
theorem hammingAngleRAM_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun x : Σ n : ℕ, (Fin n → F) × (Fin n → F) ↦ x.1)
      (fun x ↦ hammingAngleRAMTime x.2.1 x.2.2) :=
  Cslib.CostIsBigO.of_le_add_mul 15 18 fun ⟨_, u, v⟩ ↦
    (hammingAngleRAMTime_le u v).trans (Nat.add_comm _ _).le

/-- **Proposition 4.3 (Nonzero-vector specialization)**: restricted to
$u, v \in F^n \setminus \{0\}$ (as stated in Proposition 4.3 of the source paper),
`hammingAngleRAMProgram F` computes $\mathrm{angle}_H(u, v)$ in asymptotic time $O(n)$ under
unit-cost field operations. -/
theorem hammingAngleRAM_costIsBigO_nonzero :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun x : Σ n : ℕ, {p : (Fin n → F) × (Fin n → F) // p.1 ≠ 0 ∧ p.2 ≠ 0} ↦ x.1)
      (fun x ↦ hammingAngleRAMTime x.2.1.1 x.2.1.2) :=
  Cslib.CostIsBigO.of_le_add_mul 15 18 fun ⟨_, p⟩ ↦
    (hammingAngleRAMTime_le p.1.1 p.1.2).trans (Nat.add_comm _ _).le

end TimeAndBigO

end Papers.arxiv_2605_12216
