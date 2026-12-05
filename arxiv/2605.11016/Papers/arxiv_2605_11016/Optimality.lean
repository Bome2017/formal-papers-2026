module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunho Cha, Jungwoo Lee, "Counting
   anticommuting Pauli pairs in linear time", arXiv:2605.11016,
   https://arxiv.org/abs/2605.11016. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2605_11016.Complexity

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sparse-Input Optimality and Section 7 Worked Example

This module formalizes Corollary 11 (fixed-`k` optimality in the sparse-input model via
`Cslib.FreeM`) and Section 7 (worked example and non-degenerate joint non-vacuity witnesses) of
Hyunho Cha and Jungwoo Lee, *Counting anticommuting Pauli pairs in linear time*
(`arXiv:2605.11016`).

## Main definitions

* `SparseInputQuery`, `sparseOracle`, `queriedIndices`: sparse-input query oracle model built on
  `Cslib.FreeM`.
* `singleSparse`, `allSingleX`, `flipToSingleZ`: `1`-local adversarial lower-bound families.
* `exampleStrings`, `exampleCommutingStrings`: the Section 7 worked example (`XY`, `YZ`, `YI`) and
  a non-degenerate pairwise-commuting `2`-local family (`XX`, `YY`, `ZZ`).

## Main results

* `sparseInput_counting_query_lower_bound`, `sparseInput_certification_query_lower_bound`,
  `sparseInput_lasVegas_expected_lower_bound`: `Ω(m)` lower bounds for counting, certification,
  and Las Vegas randomized algorithms in the sparse-input model (`n ≥ 1`, `k ≥ 1`, `m ≥ 2`).
* `localityZeta_optimal_up_to_k_constant`, `kLocal_time_isTheta_linear` (**Corollary 11**):
  for every fixed `k ≥ 1`, the locality-zeta algorithm is optimal up to a constant depending only
  on `k` in the sparse-input model and runs in `Θ(m)` time.
* `section7_example_verified`, `commuting_witness_verified`: full verification of every
  calculation in Section 7 and non-degenerate joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2605_11016

open Asymptotics Cslib Filter Finset
open scoped ENNReal

/-! ### 1. Optimality in the sparse-input query model (Corollary 11) -/

/-- Query functor for the sparse-input model: querying index `i : Fin m` returns the `i`-th
sparse Pauli string `P⁽ⁱ⁾`. -/
inductive SparseInputQuery (n m : ℕ) : Type → Type
  | /-- Read the `i`-th sparse Pauli string from the input array. -/
    readString (i : Fin m) : SparseInputQuery n m (SparsePauliString n)

/-- Canonical oracle answering `SparseInputQuery n m` from a sequence of sparse Pauli strings. -/
def sparseOracle {n m : ℕ} (P : Fin m → SparsePauliString n) :
    {ι : Type} → SparseInputQuery n m ι → ι
  | _, .readString i => P i

/-- The finite set of input indices queried by a `FreeM` algorithm on oracle `P`. -/
def queriedIndices {n m : ℕ} {α : Type} (P : Fin m → SparsePauliString n) :
    FreeM (SparseInputQuery n m) α → Finset (Fin m)
  | .pure _ => ∅
  | .liftBind (.readString i) cont => insert i (queriedIndices P (cont (P i)))

private theorem queriedIndices_pure {n m : ℕ} {α : Type} (P : Fin m → SparsePauliString n)
    (a : α) :
    queriedIndices P (pure a) = ∅ :=
  rfl

private theorem queriedIndices_liftBind {n m : ℕ} {α : Type} (P : Fin m → SparsePauliString n)
    (i : Fin m) (cont : SparsePauliString n → FreeM (SparseInputQuery n m) α) :
    queriedIndices P ((FreeM.lift (SparseInputQuery.readString i)).bind cont) =
      insert i (queriedIndices P (cont (P i))) :=
  rfl

/-- The number of distinct queried indices is at most the total query count. -/
theorem card_queriedIndices_le {n m : ℕ} {α : Type} (P : Fin m → SparsePauliString n)
    (prog : FreeM (SparseInputQuery n m) α) :
    (queriedIndices P prog).card ≤ prog.countQueries (sparseOracle P) := by
  induction prog with
  | pure a =>
    rw [queriedIndices_pure, FreeM.countQueries_pure]
    simp
  | lift_bind op cont ih =>
    cases op with
    | readString i =>
      rw [queriedIndices_liftBind]
      change (insert i (queriedIndices P (cont (P i)))).card ≤
        (FreeM.lift (SparseInputQuery.readString i) >>= cont).countQueries (sparseOracle P)
      rw [FreeM.countQueries_liftBind]
      have hcard : (insert i (queriedIndices P (cont (P i)))).card ≤
          (queriedIndices P (cont (P i))).card + 1 := Finset.card_insert_le _ _
      have hrec := ih (P i)
      change (insert i (queriedIndices P (cont (P i)))).card ≤
        1 + (cont (P i)).countQueries (sparseOracle P)
      omega

/-- Adversary invariance: two inputs agreeing on all indices queried by `prog` on `P` produce
the exact same output. -/
theorem eval_eq_of_eq_on_queried {n m : ℕ} {α : Type} {P P' : Fin m → SparsePauliString n}
    (prog : FreeM (SparseInputQuery n m) α)
    (hagree : ∀ i ∈ queriedIndices P prog, P' i = P i) :
    prog.eval (sparseOracle P') = prog.eval (sparseOracle P) := by
  induction prog with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | readString i =>
      change (FreeM.lift (SparseInputQuery.readString i) >>= cont).eval (sparseOracle P') =
        (FreeM.lift (SparseInputQuery.readString i) >>= cont).eval (sparseOracle P)
      rw [FreeM.eval_liftBind, FreeM.eval_liftBind]
      rw [queriedIndices_liftBind] at hagree
      have hi : P' i = P i := hagree i (Finset.mem_insert_self i _)
      change (cont (P' i)).eval (sparseOracle P') = (cont (P i)).eval (sparseOracle P)
      rw [hi]
      exact ih (P i) fun j hj ↦ hagree j (Finset.mem_insert_of_mem hj)

/-- Single-qubit sparse Pauli string acting as `a ∈ {X, Y, Z}` on qubit `q` and `I` elsewhere. -/
def singleSparse {n : ℕ} (q : Fin n) (a : NonIdPauli) : SparsePauliString n where
  entries := [(q, a)]
  sorted := List.pairwise_singleton _ _

theorem weight_singleSparse {n : ℕ} (q : Fin n) (a : NonIdPauli) :
    (singleSparse q a).toPauliString.weight = 1 := by
  rw [← SparsePauliString.entries_length_eq_weight]
  rfl

theorem conflictSet_singleSparse_X_Z {n : ℕ} (q : Fin n) :
    PauliString.conflictSet (singleSparse q .X).toPauliString (singleSparse q .Z).toPauliString =
      {q} := by
  ext j
  rw [PauliString.mem_conflictSet, Finset.mem_singleton, SparsePauliString.toPauliString_apply,
    SparsePauliString.toPauliString_apply]
  simp only [singleSparse, SparsePauliString.lookupEntries_cons,
    SparsePauliString.lookupEntries_nil]
  by_cases h : q = j
  · subst h
    simp only [↓reduceIte, iff_true]
    exact ⟨NonIdPauli.X.toPauliLetter_ne_I, NonIdPauli.Z.toPauliLetter_ne_I,
      NonIdPauli.toPauliLetter_injective.ne (by decide)⟩
  · simp [h, Ne.symm h]

/-- All-`X₀` `1`-local sparse input of length `m`. -/
def allSingleX (n m : ℕ) (hn : 0 < n) : Fin m → SparsePauliString n :=
  fun _ ↦ singleSparse ⟨0, hn⟩ .X

/-- `1`-local sparse input agreeing with `allSingleX` everywhere except index `i₀`, which is
flipped to `Z₀`. -/
def flipToSingleZ (n m : ℕ) (hn : 0 < n) (i₀ : Fin m) : Fin m → SparsePauliString n :=
  Function.update (allSingleX n m hn) i₀ (singleSparse ⟨0, hn⟩ .Z)

theorem allSingleX_isKLocal {n m k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (i : Fin m) :
    ((allSingleX n m hn i).toPauliString).IsKLocal k := by
  rw [PauliString.isKLocal_iff, allSingleX, weight_singleSparse]
  exact hk

theorem flipToSingleZ_isKLocal {n m k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (i₀ i : Fin m) :
    ((flipToSingleZ n m hn i₀ i).toPauliString).IsKLocal k := by
  unfold flipToSingleZ
  by_cases hi : i = i₀
  · subst hi
    rw [Function.update_self, PauliString.isKLocal_iff, weight_singleSparse]
    exact hk
  · rw [Function.update_of_ne hi]
    exact allSingleX_isKLocal hn hk i

theorem allSingleX_allCommute {n m : ℕ} (hn : 0 < n) :
    PauliString.AllCommute (fun i ↦ (allSingleX n m hn i).toPauliString) := by
  rw [PauliString.allCommute_iff]
  intro i j
  rfl

theorem allSingleX_anticommCount {n m : ℕ} (hn : 0 < n) :
    PauliString.anticommCount (fun i ↦ (allSingleX n m hn i).toPauliString) = 0 :=
  (PauliString.anticommCount_eq_zero_iff_allCommute _).mpr (allSingleX_allCommute hn)

theorem flipToSingleZ_not_allCommute {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (i₀ : Fin m) :
    ¬ PauliString.AllCommute (fun i ↦ (flipToSingleZ n m hn i₀ i).toPauliString) := by
  intro hall
  have hex : ∃ j : Fin m, j ≠ i₀ := by
    by_cases h0 : i₀ = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, fun heq ↦ ?_⟩
      rw [h0] at heq
      have hval : (1 : ℕ) = 0 := congrArg Fin.val heq
      omega
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  rcases hex with ⟨j, hjne⟩
  have hcomm := (PauliString.allCommute_iff _).mp hall j i₀
  have hanti :
      (flipToSingleZ n m hn i₀ j).toPauliString.toMatrix *
        (flipToSingleZ n m hn i₀ i₀).toPauliString.toMatrix =
      -((flipToSingleZ n m hn i₀ i₀).toPauliString.toMatrix *
        (flipToSingleZ n m hn i₀ j).toPauliString.toMatrix) := by
    rw [PauliString.anticommute_toMatrix_iff]
    simp only [flipToSingleZ, Function.update_of_ne hjne, Function.update_self, allSingleX,
      conflictSet_singleSparse_X_Z, Finset.card_singleton]
    exact odd_one
  exact PauliString.not_commute_and_anticommute _ _ ⟨hcomm, hanti⟩

theorem flipToSingleZ_anticommCount_pos {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (i₀ : Fin m) :
    0 < PauliString.anticommCount (fun i ↦ (flipToSingleZ n m hn i₀ i).toPauliString) := by
  by_contra h
  have h0 : PauliString.anticommCount (fun i ↦ (flipToSingleZ n m hn i₀ i).toPauliString) = 0 := by
    omega
  exact flipToSingleZ_not_allCommute hn hm i₀
    ((PauliString.anticommCount_eq_zero_iff_allCommute _).mp h0)

/-- **Sparse-input lower bound for anticommutation counting**: every deterministic sparse-input
query algorithm that correctly computes `A(P⁽¹⁾, ..., P⁽ᵐ⁾)` on all `k`-local inputs (`n ≥ 1`,
`k ≥ 1`, `m ≥ 2`) must make at least `m` input queries on `allSingleX`. -/
theorem sparseInput_counting_query_lower_bound {n m k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (hm : 2 ≤ m)
    (prog : FreeM (SparseInputQuery n m) ℕ)
    (hcorr : ∀ P : Fin m → SparsePauliString n, (∀ i, (P i).toPauliString.IsKLocal k) →
      prog.eval (sparseOracle P) = PauliString.anticommCount (fun i ↦ (P i).toPauliString)) :
    m ≤ prog.countQueries (sparseOracle (allSingleX n m hn)) := by
  by_contra hlt
  push Not at hlt
  have hcard : (queriedIndices (allSingleX n m hn) prog).card < m :=
    lt_of_le_of_lt (card_queriedIndices_le _ prog) hlt
  have hne_univ : queriedIndices (allSingleX n m hn) prog ≠ Finset.univ := by
    intro heq
    rw [heq, Finset.card_univ, Fintype.card_fin] at hcard
    exact lt_irrefl m hcard
  have hex : ∃ i₀ : Fin m, i₀ ∉ queriedIndices (allSingleX n m hn) prog := by
    by_contra hall
    push Not at hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  rcases hex with ⟨i₀, hi₀⟩
  have heval := eval_eq_of_eq_on_queried (P := allSingleX n m hn)
    (P' := flipToSingleZ n m hn i₀) prog fun j hj ↦ by
      have hne : j ≠ i₀ := fun h ↦ hi₀ (h ▸ hj)
      simp [flipToSingleZ, Function.update_of_ne hne]
  rw [hcorr _ (flipToSingleZ_isKLocal hn hk i₀), hcorr _ (allSingleX_isKLocal hn hk),
    allSingleX_anticommCount hn] at heval
  have hpos := flipToSingleZ_anticommCount_pos hn hm i₀
  omega

/-- **Sparse-input lower bound for commutation certification**: even deciding whether all `m`
`k`-local Pauli strings commute requires at least `m` queries (`n ≥ 1, k ≥ 1, m ≥ 2`). -/
theorem sparseInput_certification_query_lower_bound {n m k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hm : 2 ≤ m) (prog : FreeM (SparseInputQuery n m) Bool)
    (hcorr : ∀ P : Fin m → SparsePauliString n, (∀ i, (P i).toPauliString.IsKLocal k) →
      (prog.eval (sparseOracle P) = true ↔ PauliString.AllCommute (fun i ↦ (P i).toPauliString))) :
    m ≤ prog.countQueries (sparseOracle (allSingleX n m hn)) := by
  by_contra hlt
  push Not at hlt
  have hcard : (queriedIndices (allSingleX n m hn) prog).card < m :=
    lt_of_le_of_lt (card_queriedIndices_le _ prog) hlt
  have hne_univ : queriedIndices (allSingleX n m hn) prog ≠ Finset.univ := by
    intro heq
    rw [heq, Finset.card_univ, Fintype.card_fin] at hcard
    exact lt_irrefl m hcard
  have hex : ∃ i₀ : Fin m, i₀ ∉ queriedIndices (allSingleX n m hn) prog := by
    by_contra hall
    push Not at hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  rcases hex with ⟨i₀, hi₀⟩
  have heval := eval_eq_of_eq_on_queried (P := allSingleX n m hn)
    (P' := flipToSingleZ n m hn i₀) prog fun j hj ↦ by
      have hne : j ≠ i₀ := fun h ↦ hi₀ (h ▸ hj)
      simp [flipToSingleZ, Function.update_of_ne hne]
  have htrue : prog.eval (sparseOracle (allSingleX n m hn)) = true :=
    (hcorr _ (allSingleX_isKLocal hn hk)).mpr (allSingleX_allCommute hn)
  rw [htrue] at heval
  exact flipToSingleZ_not_allCommute hn hm i₀
    ((hcorr _ (flipToSingleZ_isKLocal hn hk i₀)).mp heval)

/-- **Las Vegas randomized sparse-input lower bound**: any zero-error randomized distribution over
correct `k`-local sparse-input query algorithms has expected query count at least `m` on
`allSingleX`. -/
theorem sparseInput_lasVegas_expected_lower_bound {n m k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hm : 2 ≤ m) (dist : PMF (FreeM (SparseInputQuery n m) ℕ))
    (hcorr : ∀ prog ∈ dist.support,
      ∀ P : Fin m → SparsePauliString n, (∀ i, (P i).toPauliString.IsKLocal k) →
        prog.eval (sparseOracle P) = PauliString.anticommCount (fun i ↦ (P i).toPauliString)) :
    (m : ℝ≥0∞) ≤
      expectedTime dist (fun prog ↦ prog.countQueries (sparseOracle (allSingleX n m hn))) := by
  calc (m : ℝ≥0∞) = expectedTime dist (fun _ ↦ m) := (expectedTime_const dist m).symm
    _ ≤ expectedTime dist (fun prog ↦ prog.countQueries (sparseOracle (allSingleX n m hn))) := by
        rw [expectedTime_eq_tsum, expectedTime_eq_tsum]
        refine tsum_le_tsum fun prog ↦ ?_
        by_cases hmem : prog ∈ dist.support
        · have hle : (m : ℝ≥0∞) ≤
              (prog.countQueries (sparseOracle (allSingleX n m hn)) : ℝ≥0∞) :=
            Nat.cast_le.mpr (sparseInput_counting_query_lower_bound hn hk hm prog (hcorr prog hmem))
          gcongr
        · have hzero : dist prog = 0 := (dist.apply_eq_zero_iff prog).mpr hmem
          simp [hzero]

/-- **Corollary 11 (optimality up to a `k`-dependent constant in the sparse-input model)**:
for every fixed `k ≥ 1` and hash constant `C`, there is a constant `c_k = 4 * C * k * 3^k`
depending only on `k` (and `C`) such that for all `n ≥ 1`, `m ≥ 2`, every `k`-local input `P`,
and every correct sparse-input query algorithm `prog`, the locality-zeta time on `P` is at most
`c_k` times the worst-case query count of `prog`. -/
theorem localityZeta_optimal_up_to_k_constant (k C : ℕ) (hk : 1 ≤ k) {opCost : ℕ → ℕ}
    (hop : ∀ r, opCost r ≤ C * (r + 1)) :
    ∃ c_k : ℕ, ∀ {n m : ℕ} (hn : 0 < n) (_hm : 2 ≤ m)
      (P : Fin m → PauliString n) (_hloc : ∀ i, (P i).IsKLocal k)
      (prog : FreeM (SparseInputQuery n m) ℕ)
      (_hcorr : ∀ Q : Fin m → SparsePauliString n, (∀ i, (Q i).toPauliString.IsKLocal k) →
        prog.eval (sparseOracle Q) = PauliString.anticommCount (fun i ↦ (Q i).toPauliString)),
      (countAllAnticommutingPairsM opCost P).time ≤
        c_k * prog.countQueries (sparseOracle (allSingleX n m hn)) := by
  refine ⟨4 * C * k * 3 ^ k, ?_⟩
  intro n m hn hm P hloc prog hcorr
  have hup := totalCountTime_le_kLocal hk hop P hloc
  have hlo := sparseInput_counting_query_lower_bound hn hk hm prog hcorr
  calc (countAllAnticommutingPairsM opCost P).time
      ≤ 4 * C * (m * k * 3 ^ k) := hup
    _ = (4 * C * k * 3 ^ k) * m := by ring
    _ ≤ (4 * C * k * 3 ^ k) * prog.countQueries (sparseOracle (allSingleX n m hn)) :=
        Nat.mul_le_mul_left _ hlo

/-- **Corollary 11 (`Θ(m)` asymptotic optimality for fixed `k`)**: for every fixed `k ≥ 1` and
`C ≥ 1`, the `k`-local worst-case time bound `4 * C * m * k * 3^k` is `Θ(m)` as `m → ∞`. -/
theorem kLocal_time_isTheta_linear (k C : ℕ) (hk : 1 ≤ k) (hC : 1 ≤ C) :
    (fun m : ℕ ↦ ((4 * C * (m * k * 3 ^ k) : ℕ) : ℝ)) =Θ[atTop] (fun m : ℕ ↦ (m : ℝ)) := by
  have hpos : 0 < 4 * C * k * 3 ^ k := by positivity
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨((4 * C * k * 3 ^ k : ℕ) : ℝ), Filter.Eventually.of_forall fun m ↦ ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hEq : 4 * C * (m * k * 3 ^ k) = (4 * C * k * 3 ^ k) * m := by ring
    rw [hEq, Nat.cast_mul]
  · rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.Eventually.of_forall fun m ↦ ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    have hle : m ≤ 4 * C * (m * k * 3 ^ k) := by
      have h1 : 1 ≤ 4 * C * k * 3 ^ k := hpos
      calc m = 1 * m := (one_mul m).symm
        _ ≤ (4 * C * k * 3 ^ k) * m := Nat.mul_le_mul_right m h1
        _ = 4 * C * (m * k * 3 ^ k) := by ring
    exact_mod_cast hle

/-! ### 2. Section 7 worked example and non-degenerate non-vacuity witnesses -/

/-- The Section 7 worked example: `P⁽¹⁾ = XY`, `P⁽²⁾ = YZ`, `P⁽³⁾ = YI` on `2` qubits. -/
def exampleStrings : Fin 3 → PauliString 2
  | ⟨0, _⟩ => ![PauliLetter.X, PauliLetter.Y]
  | ⟨1, _⟩ => ![PauliLetter.Y, PauliLetter.Z]
  | ⟨2, _⟩ => ![PauliLetter.Y, PauliLetter.I]

/-- Verification of every calculation in Section 7 (`main.tex:506-526`): conflict sets,
commutation/anticommutation pairs, `F_G(P⁽³⁾, ∅) = 2`, `F_G(P⁽³⁾, {0}) = 1`, `Z_G(P⁽³⁾) = 0`,
`anti_G(P⁽³⁾) = 1`, `countAllAnticommutingPairs = 1`, and `certifyWithWitness = some (0, 2)`. -/
theorem section7_example_verified :
    let G : Multiset (PauliString 2) := {exampleStrings 0, exampleStrings 1}
    PauliString.conflictSet (exampleStrings 0) (exampleStrings 1) = {0, 1} ∧
      PauliString.conflictSet (exampleStrings 0) (exampleStrings 2) = {0} ∧
      PauliString.conflictSet (exampleStrings 1) (exampleStrings 2) = ∅ ∧
      (exampleStrings 0).toMatrix * (exampleStrings 1).toMatrix =
        (exampleStrings 1).toMatrix * (exampleStrings 0).toMatrix ∧
      (exampleStrings 0).toMatrix * (exampleStrings 2).toMatrix =
        -((exampleStrings 2).toMatrix * (exampleStrings 0).toMatrix) ∧
      (exampleStrings 1).toMatrix * (exampleStrings 2).toMatrix =
        (exampleStrings 2).toMatrix * (exampleStrings 1).toMatrix ∧
      conflictPatternSumG G (exampleStrings 2) ∅ = 2 ∧
      conflictPatternSumG G (exampleStrings 2) {0} = 1 ∧
      zetaSumG G (exampleStrings 2) = 0 ∧
      antiCountQueryG G (exampleStrings 2) = 1 ∧
      countAllAnticommutingPairs exampleStrings = 1 ∧
      certifyWithWitness exampleStrings = some (0, 2) ∧
      certifyAllCommute exampleStrings = false := by
  intro G
  have hc01 : PauliString.conflictSet (exampleStrings 0) (exampleStrings 1) = {0, 1} := by
    ext j; fin_cases j <;> simp [exampleStrings]
  have hc02 : PauliString.conflictSet (exampleStrings 0) (exampleStrings 2) = {0} := by
    ext j; fin_cases j <;> simp [exampleStrings]
  have hc12 : PauliString.conflictSet (exampleStrings 1) (exampleStrings 2) = ∅ := by
    ext j; fin_cases j <;> simp [exampleStrings]
  have hcomm01 : (exampleStrings 0).toMatrix * (exampleStrings 1).toMatrix =
      (exampleStrings 1).toMatrix * (exampleStrings 0).toMatrix := by
    rw [PauliString.commute_toMatrix_iff, hc01]; decide
  have hanti02 : (exampleStrings 0).toMatrix * (exampleStrings 2).toMatrix =
      -((exampleStrings 2).toMatrix * (exampleStrings 0).toMatrix) := by
    rw [PauliString.anticommute_toMatrix_iff, hc02]; decide
  have hcomm12 : (exampleStrings 1).toMatrix * (exampleStrings 2).toMatrix =
      (exampleStrings 2).toMatrix * (exampleStrings 1).toMatrix := by
    rw [PauliString.commute_toMatrix_iff, hc12]; decide
  have hsupp2 : (exampleStrings 2).support = {0} := by
    ext j; fin_cases j <;> simp [exampleStrings]
  have hF0 : conflictPatternSumG G (exampleStrings 2) ∅ = 2 := by
    rw [conflictPatternSumG_eq_card_conflict_supset G (exampleStrings 2) (Finset.empty_subset _)]
    simp [G]
  have hF1 : conflictPatternSumG G (exampleStrings 2) {0} = 1 := by
    have hsub : ({0} : Finset (Fin 2)) ⊆ (exampleStrings 2).support := by rw [hsupp2]
    rw [conflictPatternSumG_eq_card_conflict_supset G (exampleStrings 2) hsub]
    have h0sub : ({0} : Finset (Fin 2)) ⊆
        PauliString.conflictSet (exampleStrings 2) (exampleStrings 0) := by
      rw [PauliString.conflictSet_comm, hc02]
    have h1nsub : ¬ ({0} : Finset (Fin 2)) ⊆
        PauliString.conflictSet (exampleStrings 2) (exampleStrings 1) := by
      rw [PauliString.conflictSet_comm, hc12]; decide
    have hG : G = exampleStrings 0 ::ₘ (exampleStrings 1 ::ₘ 0) := rfl
    rw [hG, Multiset.filter_cons, ite_eq_left h0sub, Multiset.filter_cons, ite_eq_right h1nsub,
      Multiset.filter_zero]
    simp
  have hZ : zetaSumG G (exampleStrings 2) = 0 := by
    rw [zetaSumG_eq_sum, hsupp2]
    have hpow : ({0} : Finset (Fin 2)).powerset = {∅, {0}} := by decide
    rw [hpow, Finset.sum_pair (by decide : (∅ : Finset (Fin 2)) ≠ {0})]
    simp [hF0, hF1]
  have hanti : antiCountQueryG G (exampleStrings 2) = 1 := by
    rw [antiCountQueryG_eq_div, hZ]
    have hGcard : G.card = 2 := by simp [G]
    rw [hGcard]
    norm_num
  have hcount : countAllAnticommutingPairs exampleStrings = 1 := by
    rw [countAllAnticommutingPairs_eq_anticommCount, PauliString.anticommCount_eq_card_anticommutes]
    have hset : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
        fun p ↦ p.1 < p.2 ∧ PauliString.Anticommutes (exampleStrings p.1) (exampleStrings p.2)) =
        {(0, 2)} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq,
        PauliString.anticommutes_iff_odd_conflict]
      fin_cases i <;> fin_cases j <;>
        simp [hc01, hc02, hc12, PauliString.conflictSet_comm (exampleStrings 1) (exampleStrings 0),
          PauliString.conflictSet_comm (exampleStrings 2) (exampleStrings 0),
          PauliString.conflictSet_comm (exampleStrings 2) (exampleStrings 1)]
    rw [hset, Finset.card_singleton]
  have hcert : certifyWithWitness exampleStrings = some (0, 2) := by
    have hnotall : ¬ PauliString.AllCommute exampleStrings := fun hall ↦
      PauliString.not_commute_and_anticommute (exampleStrings 0) (exampleStrings 2)
        ⟨(PauliString.allCommute_iff exampleStrings).mp hall 0 2, hanti02⟩
    cases hres : certifyWithWitness exampleStrings with
    | none => exact absurd ((certifyWithWitness_eq_none_iff exampleStrings).mp hres) hnotall
    | some p =>
      rcases p with ⟨i, j⟩
      obtain ⟨hij, ha⟩ := certifyWithWitness_eq_some_spec exampleStrings hres
      rw [PauliString.anticommute_toMatrix_iff] at ha
      have hpair : i = 0 ∧ j = 2 := by
        fin_cases i <;> fin_cases j
        · exact absurd hij (lt_irrefl _)
        · change Odd #((exampleStrings 0).conflictSet (exampleStrings 1)) at ha
          rw [hc01] at ha; exact absurd ha (by decide)
        · exact ⟨rfl, rfl⟩
        · exact absurd hij (by decide)
        · exact absurd hij (lt_irrefl _)
        · change Odd #((exampleStrings 1).conflictSet (exampleStrings 2)) at ha
          rw [hc12] at ha; exact absurd ha (by decide)
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · exact absurd hij (lt_irrefl _)
      rcases hpair with ⟨rfl, rfl⟩
      rfl
  refine ⟨hc01, hc02, hc12, hcomm01, hanti02, hcomm12, hF0, hF1, hZ, hanti, hcount, hcert, ?_⟩
  rw [certifyAllCommute_eq_isNone, hcert]
  rfl

/-- A non-degenerate pairwise-commuting `2`-local family on `2` qubits (`XX`, `YY`, `ZZ`) where
every distinct pair conflicts on both qubits (`|conf| = 2`, even). -/
def exampleCommutingStrings : Fin 3 → PauliString 2
  | ⟨0, _⟩ => ![PauliLetter.X, PauliLetter.X]
  | ⟨1, _⟩ => ![PauliLetter.Y, PauliLetter.Y]
  | ⟨2, _⟩ => ![PauliLetter.Z, PauliLetter.Z]

/-- Joint non-vacuity witness for the commuting branch (`AllCommute`, `count = 0`, `none`
certificate, `2`-local with `time ≤ 4 * 1 * (3 * 2 * 3^2)`). -/
theorem commuting_witness_verified :
    (∀ i : Fin 3, (exampleCommutingStrings i).IsKLocal 2) ∧
      PauliString.AllCommute exampleCommutingStrings ∧
      countAllAnticommutingPairs exampleCommutingStrings = 0 ∧
      certifyWithWitness exampleCommutingStrings = none ∧
      (countAllAnticommutingPairsM (fun r ↦ r + 1) exampleCommutingStrings).time ≤
        4 * 1 * (3 * 2 * 3 ^ 2) := by
  have hloc : ∀ i : Fin 3, (exampleCommutingStrings i).IsKLocal 2 := by
    intro i
    rw [PauliString.isKLocal_iff, PauliString.weight_eq_card_support]
    have hle : (exampleCommutingStrings i).support.card ≤ (Finset.univ : Finset (Fin 2)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simpa using hle
  have hc01 : PauliString.conflictSet (exampleCommutingStrings 0) (exampleCommutingStrings 1) =
      {0, 1} := by ext j; fin_cases j <;> simp [exampleCommutingStrings]
  have hc02 : PauliString.conflictSet (exampleCommutingStrings 0) (exampleCommutingStrings 2) =
      {0, 1} := by ext j; fin_cases j <;> simp [exampleCommutingStrings]
  have hc12 : PauliString.conflictSet (exampleCommutingStrings 1) (exampleCommutingStrings 2) =
      {0, 1} := by ext j; fin_cases j <;> simp [exampleCommutingStrings]
  have hall : PauliString.AllCommute exampleCommutingStrings := by
    rw [PauliString.allCommute_iff]
    intro i j
    rw [PauliString.commute_toMatrix_iff]
    fin_cases i <;> fin_cases j <;>
      simp [hc01, hc02, hc12,
        PauliString.conflictSet_comm (exampleCommutingStrings 1) (exampleCommutingStrings 0),
        PauliString.conflictSet_comm (exampleCommutingStrings 2) (exampleCommutingStrings 0),
        PauliString.conflictSet_comm (exampleCommutingStrings 2) (exampleCommutingStrings 1)]
  refine ⟨hloc, hall, ?_, ?_, ?_⟩
  · rw [countAllAnticommutingPairs_eq_anticommCount,
      (PauliString.anticommCount_eq_zero_iff_allCommute _).mpr hall]
  · exact (certifyWithWitness_eq_none_iff _).mpr hall
  · exact totalCountTime_le_kLocal (k := 2) (C := 1) (by omega)
      (fun r ↦ by omega) exampleCommutingStrings hloc

end Papers.arxiv_2605_11016
