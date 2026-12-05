module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Behtash, Syo Kamata,
   "Multi-Instantons and Exact-WKB Stokes Jumps in Multi-Well Quantum Mechanics",
   arXiv:2610.20006 (v1), https://arxiv.org/abs/2610.20006v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lateral Quantization Functions, Local Oscillations, and Interval Gas Expansion

This module formalizes the exact-WKB lateral quantization functions $Q_N^\pm$, the purely
perturbative factor $P_N = \prod_v (1 + A_v)$, the local perturbative oscillations $u_v^\pm$, the
normalized quantization functions $\mathcal{Z}_N^\pm = Q_N^\pm / P_N$, their two-vector chain
recurrence, and their hard-core nonoverlapping-interval activity decomposition from Sections 3.1
and 3.2 of Behtash and Kamata (`arXiv:2610.20006v1`).

## Main declarations

* `Papers.arxiv_2610_20006.Lateral`: lateral Borel resummation choice (`plus` / `minus`).
* `Papers.arxiv_2610_20006.wellBoundary`: the set $\partial S$ of wells incident on a subset $S$
  of barriers.
* `Papers.arxiv_2610_20006.lateralQuantFunc`: the lateral quantization functions $Q_N^\pm$.
* `Papers.arxiv_2610_20006.wellPertFactor`, `Papers.arxiv_2610_20006.totalPertFactor`:
  the perturbative factors $P_v = 1 + A_v$ and $P_N = \prod_v P_v$.
* `Papers.arxiv_2610_20006.localOsc`, `Papers.arxiv_2610_20006.normalizedQuantFunc`:
  the local perturbative oscillations $u_v^\pm$ and normalized quantization functions
  $\mathcal{Z}_N^\pm$.
* `Papers.arxiv_2610_20006.chainRecPair`: unified two-vector recurrence computing both
  $Q_N^\pm$ and $\mathcal{Z}_N^\pm$.
* `Papers.arxiv_2610_20006.BarrierInterval`, `Papers.arxiv_2610_20006.intervalActivity`:
  consecutive barrier intervals $I = [a, b]$ and their normalized activities $w_I^\pm$.

## Source correspondence

Corresponds to `arXiv:2610.20006v1`, `ddp_qmi_matching_final_v1.tex`:
- Section 3.1 (`subsec:lateralQC`), Eqs. `eq:endConvention`, `eq:Qplus`--`eq:normalizedZ`;
- Section 3.2 (`subsec:intervalCoefficient`), Eqs. `eq:uDef`--`eq:Z3example`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_20006

open Finset

/-- Lateral Borel resummation choice: `plus` corresponds to $\arg \hbar = 0_+$ and `minus`
corresponds to $\arg \hbar = 0_-$. -/
inductive Lateral : Type
  | plus : Lateral
  | minus : Lateral
  deriving DecidableEq, Repr

namespace Lateral

/-- Swap between the two lateral Borel resummation directions. -/
def flip : Lateral → Lateral
  | plus => minus
  | minus => plus

@[simp]
theorem flip_plus : flip .plus = .minus := rfl

@[simp]
theorem flip_minus : flip .minus = .plus := rfl

@[simp]
theorem flip_flip (σ : Lateral) : σ.flip.flip = σ := by
  cases σ <;> rfl

end Lateral

/-! ### Well indexing, parity, and boundary of barrier subsets -/

/-- Well parity sign $(-1)^v$ for the $1$-based well label $v = i + 1 \in \{1, \dots, N\}$. -/
def wellParitySign {N : ℕ} (v : Fin N) : ℤ :=
  (-1 : ℤ) ^ (v.val + 1)

theorem wellParitySign_def {N : ℕ} (v : Fin N) :
    wellParitySign v = (-1 : ℤ) ^ (v.val + 1) := rfl

/-- Predicate recording whether the $1$-based well label $v + 1$ is odd. -/
def isOddWell {N : ℕ} (v : Fin N) : Prop :=
  Odd (v.val + 1)

instance instDecidablePredIsOddWell {N : ℕ} : DecidablePred (@isOddWell N) :=
  fun v ↦ inferInstanceAs (Decidable (Odd (v.val + 1)))

/-- Predicate recording whether the $1$-based well label $v + 1$ matches the active parity of the
lateral choice `σ` (odd for `plus`, even for `minus`). -/
def lateralParityMatch {N : ℕ} (σ : Lateral) (v : Fin N) : Prop :=
  match σ with
  | .plus => Odd (v.val + 1)
  | .minus => Even (v.val + 1)

instance instDecidablePredLateralParityMatch {N : ℕ} (σ : Lateral) :
    DecidablePred (@lateralParityMatch N σ) := by
  intro v
  cases σ <;> dsimp [lateralParityMatch] <;> infer_instance

@[simp]
theorem lateralParityMatch_plus {N : ℕ} (v : Fin N) :
    lateralParityMatch .plus v ↔ Odd (v.val + 1) := Iff.rfl

@[simp]
theorem lateralParityMatch_minus {N : ℕ} (v : Fin N) :
    lateralParityMatch .minus v ↔ Even (v.val + 1) := Iff.rfl

@[simp]
theorem wellParitySign_of_odd {N : ℕ} {v : Fin N} (hv : Odd (v.val + 1)) :
    wellParitySign v = -1 := by
  rw [wellParitySign_def]
  exact hv.neg_one_pow

@[simp]
theorem wellParitySign_of_even {N : ℕ} {v : Fin N} (hv : Even (v.val + 1)) :
    wellParitySign v = 1 := by
  rw [wellParitySign_def]
  exact hv.neg_one_pow

/-- The set $\partial S$ of wells incident on at least one barrier $e \in S$. Barrier $e$
connects wells $e$ and $e + 1$ in $0$-based indexing. -/
def wellBoundary {N : ℕ} (S : Finset (Fin (N - 1))) : Finset (Fin N) :=
  Finset.univ.filter fun v : Fin N ↦
    ∃ e ∈ S, e.val = v.val ∨ e.val + 1 = v.val

theorem mem_wellBoundary_iff {N : ℕ} {S : Finset (Fin (N - 1))} {v : Fin N} :
    v ∈ wellBoundary S ↔ ∃ e ∈ S, e.val = v.val ∨ e.val + 1 = v.val := by
  simp [wellBoundary]

@[simp]
theorem wellBoundary_empty (N : ℕ) :
    wellBoundary (N := N) ∅ = ∅ := by
  ext v
  simp [wellBoundary]

/-- Boundary-extended barrier weight to the left of well $v$, encoding $B_0 = 0$. -/
def barrierLeft {N : ℕ} {R : Type*} [Zero R] (B : Fin (N - 1) → R) (v : Fin N) : R :=
  if h : 0 < v.val then B ⟨v.val - 1, by omega⟩ else 0

/-- Boundary-extended barrier weight to the right of well $v$, encoding $B_N = 0$. -/
def barrierRight {N : ℕ} {R : Type*} [Zero R] (B : Fin (N - 1) → R) (v : Fin N) : R :=
  if h : v.val < N - 1 then B ⟨v.val, h⟩ else 0

theorem barrierLeft_def {N : ℕ} {R : Type*} [Zero R] (B : Fin (N - 1) → R) (v : Fin N) :
    barrierLeft B v = if h : 0 < v.val then B ⟨v.val - 1, by omega⟩ else 0 := rfl

theorem barrierRight_def {N : ℕ} {R : Type*} [Zero R] (B : Fin (N - 1) → R) (v : Fin N) :
    barrierRight B v = if h : v.val < N - 1 then B ⟨v.val, h⟩ else 0 := rfl

@[simp]
theorem barrierLeft_zero {N : ℕ} [NeZero N] {R : Type*} [Zero R] (B : Fin (N - 1) → R) :
    barrierLeft B (0 : Fin N) = 0 := by
  simp [barrierLeft]

@[simp]
theorem barrierRight_last {N : ℕ} {R : Type*} [Zero R] (B : Fin (N - 1) → R)
    (v : Fin N) (hv : v.val + 1 = N) :
    barrierRight B v = 0 := by
  have hnot : ¬ v.val < N - 1 := by omega
  simp [barrierRight, hnot]

/-! ### Unified subset-sum chain recurrence -/

section CommSemiringDefs

variable {R : Type*} [CommSemiring R]

/-- Single-well perturbative factor $P_v = 1 + A_v$. -/
def wellPertFactor {N : ℕ} (A : Fin N → R) (v : Fin N) : R :=
  1 + A v

theorem wellPertFactor_def {N : ℕ} (A : Fin N → R) (v : Fin N) :
    wellPertFactor A v = 1 + A v := rfl

/-- Total purely perturbative quantization factor $P_N = \prod_{v=1}^N (1 + A_v)$. -/
def totalPertFactor {N : ℕ} (A : Fin N → R) : R :=
  ∏ v : Fin N, wellPertFactor A v

theorem totalPertFactor_def {N : ℕ} (A : Fin N → R) :
    totalPertFactor A = ∏ v : Fin N, (1 + A v) := rfl

/-- The touched-well factor in $Q_N^\pm$: $A_v$ when the parity of $v$ matches the lateral choice
and $1$ otherwise. -/
def lateralWellFactor {N : ℕ} (σ : Lateral) (A : Fin N → R) (v : Fin N) : R :=
  if lateralParityMatch σ v then A v else 1

theorem lateralWellFactor_def {N : ℕ} (σ : Lateral) (A : Fin N → R) (v : Fin N) :
    lateralWellFactor σ A v = if lateralParityMatch σ v then A v else 1 := rfl

/-- Lateral quantization function $Q_N^\pm$ of an $N$-well potential (Eqs. `eq:Qplus`,
`eq:QZInus`). -/
def lateralQuantFunc {N : ℕ} (σ : Lateral) (A : Fin N → R) (B : Fin (N - 1) → R) : R :=
  ∑ S : Finset (Fin (N - 1)),
    (∏ e ∈ S, B e) *
    (∏ v ∈ wellBoundary S, lateralWellFactor σ A v) *
    (∏ v ∈ (wellBoundary S)ᶜ, (1 + A v))

theorem lateralQuantFunc_def {N : ℕ} (σ : Lateral) (A : Fin N → R) (B : Fin (N - 1) → R) :
    lateralQuantFunc σ A B =
      ∑ S : Finset (Fin (N - 1)),
        (∏ e ∈ S, B e) *
        (∏ v ∈ wellBoundary S, lateralWellFactor σ A v) *
        (∏ v ∈ (wellBoundary S)ᶜ, (1 + A v)) := rfl

/-- Explicit formula for the double-well upper quantization function $Q_2^+$ (`eq:Q2example`). -/
theorem lateralQuantFunc_two_plus (A : Fin 2 → R) (B : Fin 1 → R) :
    lateralQuantFunc .plus A B = (1 + A 0) * (1 + A 1) + B 0 * A 0 := by
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  rw [lateralQuantFunc_def, huniv, Finset.sum_pair (by decide)]
  have hb0 : wellBoundary (N := 2) ({0} : Finset (Fin 1)) = Finset.univ := by decide
  rw [wellBoundary_empty, Finset.compl_empty, hb0, Finset.compl_univ]
  simp only [Finset.prod_empty, one_mul, mul_one, Finset.prod_singleton, Fin.prod_univ_two,
    lateralWellFactor, lateralParityMatch, Fin.val_zero, Fin.val_one]
  have h1 : Odd (0 + 1) := ⟨0, rfl⟩
  have h2 : ¬ Odd (1 + 1) := by decide
  simp only [h1, h2, ↓reduceIte, mul_one]

/-- Explicit formula for the double-well lower quantization function $Q_2^-$ (`eq:Q2example`). -/
theorem lateralQuantFunc_two_minus (A : Fin 2 → R) (B : Fin 1 → R) :
    lateralQuantFunc .minus A B = (1 + A 0) * (1 + A 1) + B 0 * A 1 := by
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  rw [lateralQuantFunc_def, huniv, Finset.sum_pair (by decide)]
  have hb0 : wellBoundary (N := 2) ({0} : Finset (Fin 1)) = Finset.univ := by decide
  rw [wellBoundary_empty, Finset.compl_empty, hb0, Finset.compl_univ]
  simp only [Finset.prod_empty, one_mul, mul_one, Finset.prod_singleton, Fin.prod_univ_two,
    lateralWellFactor, lateralParityMatch, Fin.val_zero, Fin.val_one]
  have h1 : ¬ Even (0 + 1) := by decide
  have h2 : Even (1 + 1) := ⟨1, rfl⟩
  simp only [h1, h2, ↓reduceIte, one_mul]

/-- Normalized quantization function $\mathcal{Z}_N(u, B)$ expressed directly in terms of local
well weights $u_v$ and barrier weights $B_e$. -/
def normalizedQuantFunc {N : ℕ} (u : Fin N → R) (B : Fin (N - 1) → R) : R :=
  ∑ S : Finset (Fin (N - 1)), (∏ e ∈ S, B e) * (∏ v ∈ wellBoundary S, u v)

theorem normalizedQuantFunc_def {N : ℕ} (u : Fin N → R) (B : Fin (N - 1) → R) :
    normalizedQuantFunc u B =
      ∑ S : Finset (Fin (N - 1)), (∏ e ∈ S, B e) * (∏ v ∈ wellBoundary S, u v) := rfl

/-- Explicit triple-well normalized quantization function $\mathcal{Z}_3$ (`eq:Z3example`). -/
theorem normalizedQuantFunc_three (u : Fin 3 → R) (B : Fin 2 → R) :
    normalizedQuantFunc u B =
      1 + B 0 * u 0 * u 1 + B 1 * u 1 * u 2 + B 0 * B 1 * u 0 * u 1 * u 2 := by
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  rw [normalizedQuantFunc_def, huniv]
  have h1 : wellBoundary (N := 3) ({0} : Finset (Fin 2)) = {0, 1} := by decide
  have h2 : wellBoundary (N := 3) ({1} : Finset (Fin 2)) = {1, 2} := by decide
  have h12 : wellBoundary (N := 3) ({0, 1} : Finset (Fin 2)) = {0, 1, 2} := by decide
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    wellBoundary_empty, h1, h2, h12]
  simp only [Finset.prod_empty, Finset.prod_singleton,
    Finset.prod_insert (show (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) by decide),
    Finset.prod_insert (show (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) by decide),
    Finset.prod_insert (show (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) by decide),
    Finset.prod_insert (show (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) by decide)]
  ring

/-- General two-vector chain recurrence with touched-well weight `c v` and untouched-well weight
`d v`. `chainRecPair c d B k hk` returns `(Z_{k+1}, Z̃_{k+1})` where the second component forces
well `k` to carry the touched weight `c k`. -/
def chainRecPair {N : ℕ} (c d : Fin N → R) (B : Fin (N - 1) → R) :
    (k : ℕ) → k < N → R × R
  | 0, hk => (d ⟨0, hk⟩, c ⟨0, hk⟩)
  | k + 1, hk =>
    let p := chainRecPair c d B k (by omega)
    let ck := c ⟨k + 1, hk⟩
    let dk := d ⟨k + 1, hk⟩
    let b := B ⟨k, by omega⟩
    (dk * p.1 + b * ck * p.2, ck * (p.1 + b * p.2))

theorem chainRecPair_zero {N : ℕ} (c d : Fin N → R) (B : Fin (N - 1) → R) (hk : 0 < N) :
    chainRecPair c d B 0 hk = (d ⟨0, hk⟩, c ⟨0, hk⟩) := rfl

theorem chainRecPair_succ {N : ℕ} (c d : Fin N → R) (B : Fin (N - 1) → R)
    (k : ℕ) (hk : k + 1 < N) :
    chainRecPair c d B (k + 1) hk =
      let p := chainRecPair c d B k (by omega)
      (d ⟨k + 1, hk⟩ * p.1 + B ⟨k, by omega⟩ * c ⟨k + 1, hk⟩ * p.2,
        c ⟨k + 1, hk⟩ * (p.1 + B ⟨k, by omega⟩ * p.2)) := rfl

/-- Split a sum over `Finset (Fin (k + 1))` by whether `Fin.last k` belongs to the subset. -/
private theorem sum_finset_fin_succ {k : ℕ} (F : Finset (Fin (k + 1)) → R) :
    (∑ S : Finset (Fin (k + 1)), F S) =
      (∑ T : Finset (Fin k), F (T.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩)) +
      (∑ T : Finset (Fin k),
        F (insert (Fin.last k) (T.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩))) := by
  let castS : Finset (Fin k) → Finset (Fin (k + 1)) :=
    fun T ↦ T.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩
  have hnotMem : ∀ T : Finset (Fin k), Fin.last k ∉ castS T := by
    intro T
    simp only [castS, Finset.mem_map, Function.Embedding.coeFn_mk]
    rintro ⟨e, _, he⟩
    exact Fin.castSucc_ne_last e he
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S ↦ Fin.last k ∉ S)]
  congr 1
  · symm
    refine Finset.sum_bij (fun T _ ↦ castS T) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro T _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotMem T⟩
    · intro T₁ _ T₂ _ h
      exact Finset.map_injective _ h
    · intro S hS
      have hnot : Fin.last k ∉ S := (Finset.mem_filter.mp hS).2
      refine ⟨S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn,
        Finset.mem_univ _, ?_⟩
      ext x
      simp only [castS, Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx
        have hne : x ≠ Fin.last k := fun h ↦ hnot (h ▸ hx)
        exact ⟨x.castPred hne, by simpa [Fin.castSucc_castPred x hne] using hx,
          Fin.castSucc_castPred x hne⟩
  · symm
    refine Finset.sum_bij (fun T _ ↦ insert (Fin.last k) (castS T)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro T _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mpr (Finset.mem_insert_self _ _)⟩
    · intro T₁ _ T₂ _ h
      have hEq : castS T₁ = castS T₂ := by
        ext x
        have hx := Finset.ext_iff.mp h x
        by_cases hxl : x = Fin.last k
        · subst hxl; simp [hnotMem T₁, hnotMem T₂]
        · simpa [Finset.mem_insert, hxl] using hx
      exact Finset.map_injective _ hEq
    · intro S hS
      have hmem : Fin.last k ∈ S := not_not.mp (Finset.mem_filter.mp hS).2
      refine ⟨(S.erase (Fin.last k)).preimage Fin.castSucc
        (Fin.castSucc_injective k).injOn, Finset.mem_univ _, ?_⟩
      ext x
      simp only [Finset.mem_insert, castS, Finset.mem_map, Finset.mem_preimage,
        Finset.mem_erase, Function.Embedding.coeFn_mk]
      constructor
      · rintro (rfl | ⟨y, ⟨_, hy⟩, rfl⟩)
        · exact hmem
        · exact hy
      · intro hx
        by_cases hxl : x = Fin.last k
        · exact Or.inl hxl
        · exact Or.inr ⟨x.castPred hxl,
            ⟨Fin.castSucc_ne_last _, by simpa [Fin.castSucc_castPred x hxl] using hx⟩,
            Fin.castSucc_castPred x hxl⟩

/-- Exact subset-sum characterization of `chainRecPair`. -/
theorem chainRecPair_eq_sums {N : ℕ} (c d : Fin N → R) (B : Fin (N - 1) → R)
    (k : ℕ) (hk : k < N) :
    chainRecPair c d B k hk =
      (∑ S : Finset (Fin k),
        (∏ e ∈ S, B ⟨e.val, by omega⟩) *
        (∏ v : Fin (k + 1),
          if ∃ e ∈ S, e.val = v.val ∨ e.val + 1 = v.val
          then c ⟨v.val, by omega⟩ else d ⟨v.val, by omega⟩),
       ∑ S : Finset (Fin k),
        (∏ e ∈ S, B ⟨e.val, by omega⟩) *
        (∏ v : Fin (k + 1),
          if v.val = k ∨ ∃ e ∈ S, e.val = v.val ∨ e.val + 1 = v.val
          then c ⟨v.val, by omega⟩ else d ⟨v.val, by omega⟩)) := by
  induction k with
  | zero =>
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
    have hfin1 : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    simp only [chainRecPair, huniv, Finset.sum_singleton, Finset.prod_empty, one_mul,
      Finset.notMem_empty, false_and, exists_false, ↓reduceIte, or_false]
    change (d ⟨0, hk⟩, c ⟨0, hk⟩) =
      (∏ v : Fin 1, d ⟨v.val, by omega⟩,
       ∏ v : Fin 1, if v.val = 0 then c ⟨v.val, by omega⟩ else d ⟨v.val, by omega⟩)
    rw [hfin1]
    simp
  | succ k ih =>
    have hprev := ih (by omega)
    dsimp [chainRecPair]
    rw [hprev]
    dsimp only
    let castS : Finset (Fin k) → Finset (Fin (k + 1)) :=
      fun T ↦ T.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩
    have hnotMem : ∀ T : Finset (Fin k), Fin.last k ∉ castS T := by
      intro T
      simp only [castS, Finset.mem_map, Function.Embedding.coeFn_mk]
      rintro ⟨e, _, he⟩; exact Fin.castSucc_ne_last e he
    have hprodCast : ∀ T : Finset (Fin k),
        (∏ e ∈ castS T, B ⟨e.val, by omega⟩) = ∏ e ∈ T, B ⟨e.val, by omega⟩ := by
      intro T
      simp [castS]
    have hprodIns : ∀ T : Finset (Fin k),
        (∏ e ∈ insert (Fin.last k) (castS T), B ⟨e.val, by omega⟩) =
          B ⟨k, by omega⟩ * ∏ e ∈ T, B ⟨e.val, by omega⟩ := by
      intro T
      rw [Finset.prod_insert (hnotMem T), hprodCast T]
      rfl
    have htouchCast : ∀ (T : Finset (Fin k)) (v : Fin (k + 1)),
        (∃ e ∈ castS T, e.val = v.val ∨ e.val + 1 = v.val) ↔
          (∃ e ∈ T, e.val = v.val ∨ e.val + 1 = v.val) := by
      intro T v
      simp only [castS, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨_, ⟨e, he, rfl⟩, h⟩ ↦ ⟨e, he, h⟩,
        fun ⟨e, he, h⟩ ↦ ⟨e.castSucc, ⟨e, he, rfl⟩, h⟩⟩
    have htouchCastLast : ∀ T : Finset (Fin k),
        ¬ (∃ e ∈ castS T, e.val = k + 1 ∨ e.val + 1 = k + 1) := by
      intro T; rintro ⟨e, he, h⟩
      simp only [castS, Finset.mem_map, Function.Embedding.coeFn_mk] at he
      rcases he with ⟨e', _, rfl⟩
      have := e'.isLt
      simp only [Fin.val_castSucc] at h
      omega
    have htouchIns : ∀ (T : Finset (Fin k)) (v : Fin (k + 1)),
        (∃ e ∈ insert (Fin.last k) (castS T), e.val = v.val ∨ e.val + 1 = v.val) ↔
          (v.val = k ∨ ∃ e ∈ T, e.val = v.val ∨ e.val + 1 = v.val) := by
      intro T v; simp only [Finset.mem_insert]
      constructor
      · rintro ⟨e, rfl | he, h⟩
        · left; simp only [Fin.val_last] at h; omega
        · right; exact (htouchCast T v).mp ⟨e, he, h⟩
      · rintro (hv | ⟨e, he, h⟩)
        · exact ⟨Fin.last k, Or.inl rfl, Or.inl (by simp [hv])⟩
        · obtain ⟨e', he', h'⟩ := (htouchCast T v).mpr ⟨e, he, h⟩
          exact ⟨e', Or.inr he', h'⟩
    have htouchInsLast : ∀ T : Finset (Fin k),
        ∃ e ∈ insert (Fin.last k) (castS T), e.val = k + 1 ∨ e.val + 1 = k + 1 := by
      intro T; exact ⟨Fin.last k, Finset.mem_insert_self _ _, Or.inr (by simp)⟩
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [sum_finset_fin_succ, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun T _ ↦ ?_
        change d ⟨k + 1, hk⟩ * ((∏ e ∈ T, B ⟨e.val, by omega⟩) *
            ∏ v : Fin (k + 1), if ∃ e ∈ T, e.val = v.val ∨ e.val + 1 = v.val
              then c ⟨v.val, by omega⟩ else d ⟨v.val, by omega⟩) =
          (∏ e ∈ castS T, B ⟨e.val, by omega⟩) *
            ∏ v : Fin (k + 2), if ∃ e ∈ castS T, e.val = v.val ∨ e.val + 1 = v.val
              then c ⟨v.val, by omega⟩ else d ⟨v.val, by omega⟩
        rw [hprodCast T, Fin.prod_univ_castSucc (n := k + 1)]
        have hlast : (if ∃ e ∈ castS T, e.val = (Fin.last (k + 1)).val ∨
              e.val + 1 = (Fin.last (k + 1)).val
            then c ⟨(Fin.last (k + 1)).val, hk⟩ else d ⟨(Fin.last (k + 1)).val, hk⟩) =
            d ⟨k + 1, hk⟩ := ite_eq_right_iff.mpr fun h ↦ absurd h (htouchCastLast T)
        rw [hlast]
        have hrest : (∏ v : Fin (k + 1),
            if ∃ e ∈ castS T, e.val = v.castSucc.val ∨ e.val + 1 = v.castSucc.val
            then c ⟨v.castSucc.val, by omega⟩ else d ⟨v.castSucc.val, by omega⟩) =
            ∏ v : Fin (k + 1),
            if ∃ e ∈ T, e.val = v.val ∨ e.val + 1 = v.val
            then c ⟨v.val, by omega⟩ else d ⟨v.val, by omega⟩ := by
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          simp only [Fin.val_castSucc, htouchCast T v]
        rw [hrest]; ring
      · refine Finset.sum_congr rfl fun T _ ↦ ?_
        change B ⟨k, by omega⟩ * c ⟨k + 1, hk⟩ * ((∏ e ∈ T, B ⟨e.val, by omega⟩) *
            ∏ v : Fin (k + 1), if v.val = k ∨ ∃ e ∈ T, e.val = v.val ∨ e.val + 1 = v.val
              then c ⟨v.val, by omega⟩ else d ⟨v.val, by omega⟩) =
          (∏ e ∈ insert (Fin.last k) (castS T), B ⟨e.val, by omega⟩) *
            ∏ v : Fin (k + 2),
              if ∃ e ∈ insert (Fin.last k) (castS T), e.val = v.val ∨ e.val + 1 = v.val
              then c ⟨v.val, by omega⟩ else d ⟨v.val, by omega⟩
        rw [hprodIns T, Fin.prod_univ_castSucc (n := k + 1)]
        have hlast : (if ∃ e ∈ insert (Fin.last k) (castS T),
              e.val = (Fin.last (k + 1)).val ∨ e.val + 1 = (Fin.last (k + 1)).val
            then c ⟨(Fin.last (k + 1)).val, hk⟩ else d ⟨(Fin.last (k + 1)).val, hk⟩) =
            c ⟨k + 1, hk⟩ := ite_eq_left_iff.mpr fun h ↦ absurd (htouchInsLast T) h
        rw [hlast]
        have hrest : (∏ v : Fin (k + 1),
            if ∃ e ∈ insert (Fin.last k) (castS T),
              e.val = v.castSucc.val ∨ e.val + 1 = v.castSucc.val
            then c ⟨v.castSucc.val, by omega⟩ else d ⟨v.castSucc.val, by omega⟩) =
            ∏ v : Fin (k + 1),
            if v.val = k ∨ ∃ e ∈ T, e.val = v.val ∨ e.val + 1 = v.val
            then c ⟨v.val, by omega⟩ else d ⟨v.val, by omega⟩ := by
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          simp only [Fin.val_castSucc, htouchIns T v]
        rw [hrest]; ring
    · dsimp only
      rw [sum_finset_fin_succ, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun T _ ↦ ?_
        change c ⟨k + 1, hk⟩ * ((∏ e ∈ T, B ⟨e.val, by omega⟩) *
            ∏ v : Fin (k + 1), if ∃ e ∈ T, e.val = v.val ∨ e.val + 1 = v.val
              then c ⟨v.val, by omega⟩ else d ⟨v.val, by omega⟩) =
          (∏ e ∈ castS T, B ⟨e.val, by omega⟩) *
            ∏ v : Fin (k + 2),
              if v.val = k + 1 ∨ ∃ e ∈ castS T, e.val = v.val ∨ e.val + 1 = v.val
              then c ⟨v.val, by omega⟩ else d ⟨v.val, by omega⟩
        rw [hprodCast T, Fin.prod_univ_castSucc (n := k + 1)]
        simp only [Fin.val_last, true_or, ↓reduceIte]
        have hrest : (∏ v : Fin (k + 1),
            if v.castSucc.val = k + 1 ∨
              ∃ e ∈ castS T, e.val = v.castSucc.val ∨ e.val + 1 = v.castSucc.val
            then c ⟨v.castSucc.val, by omega⟩ else d ⟨v.castSucc.val, by omega⟩) =
            ∏ v : Fin (k + 1),
            if ∃ e ∈ T, e.val = v.val ∨ e.val + 1 = v.val
            then c ⟨v.val, by omega⟩ else d ⟨v.val, by omega⟩ := by
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          have hv : v.val ≠ k + 1 := by omega
          simp only [Fin.val_castSucc, hv, false_or, htouchCast T v]
        rw [hrest]; ring
      · refine Finset.sum_congr rfl fun T _ ↦ ?_
        change c ⟨k + 1, hk⟩ * (B ⟨k, by omega⟩ * ((∏ e ∈ T, B ⟨e.val, by omega⟩) *
            ∏ v : Fin (k + 1), if v.val = k ∨ ∃ e ∈ T, e.val = v.val ∨ e.val + 1 = v.val
              then c ⟨v.val, by omega⟩ else d ⟨v.val, by omega⟩)) =
          (∏ e ∈ insert (Fin.last k) (castS T), B ⟨e.val, by omega⟩) *
            ∏ v : Fin (k + 2),
              if v.val = k + 1 ∨
                ∃ e ∈ insert (Fin.last k) (castS T), e.val = v.val ∨ e.val + 1 = v.val
              then c ⟨v.val, by omega⟩ else d ⟨v.val, by omega⟩
        rw [hprodIns T, Fin.prod_univ_castSucc (n := k + 1)]
        simp only [Fin.val_last, true_or, ↓reduceIte]
        have hrest : (∏ v : Fin (k + 1),
            if v.castSucc.val = k + 1 ∨
              ∃ e ∈ insert (Fin.last k) (castS T),
                e.val = v.castSucc.val ∨ e.val + 1 = v.castSucc.val
            then c ⟨v.castSucc.val, by omega⟩ else d ⟨v.castSucc.val, by omega⟩) =
            ∏ v : Fin (k + 1),
            if v.val = k ∨ ∃ e ∈ T, e.val = v.val ∨ e.val + 1 = v.val
            then c ⟨v.val, by omega⟩ else d ⟨v.val, by omega⟩ := by
          refine Finset.prod_congr rfl fun v _ ↦ ?_
          have hv : v.val ≠ k + 1 := by omega
          simp only [Fin.val_castSucc, hv, false_or, htouchIns T v]
        rw [hrest]; ring

/-- For any $N \ge 1$, the first component of `chainRecPair` specialized to `lateralWellFactor`
and `1 + A` equals `lateralQuantFunc`. -/
theorem chainRecPair_fst_eq_lateralQuantFunc {N : ℕ} (hN : 0 < N)
    (σ : Lateral) (A : Fin N → R) (B : Fin (N - 1) → R) :
    (chainRecPair (lateralWellFactor σ A) (fun v ↦ 1 + A v) B (N - 1) (by omega)).1 =
      lateralQuantFunc σ A B := by
  have hrec := congrArg Prod.fst
    (chainRecPair_eq_sums (lateralWellFactor σ A) (fun v ↦ 1 + A v) B (N - 1) (by omega))
  dsimp only at hrec
  rw [hrec, lateralQuantFunc_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [mul_assoc]
  congr 1
  have hpart : (∏ v ∈ wellBoundary S, lateralWellFactor σ A v) *
      (∏ v ∈ (wellBoundary S)ᶜ, (1 + A v)) =
      ∏ v : Fin N, if v ∈ wellBoundary S then lateralWellFactor σ A v else 1 + A v := by
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
    congr 1
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext v
    simp
  rw [hpart]
  refine Finset.prod_bij (fun (v : Fin (N - 1 + 1)) _ ↦ (⟨v.val, by omega⟩ : Fin N))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun v _ ↦ ⟨⟨v.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun v _ ↦ ?_)
  simp [mem_wellBoundary_iff]

/-- For any $N \ge 1$, the first component of `chainRecPair` specialized to `u` and `1` equals
`normalizedQuantFunc`. -/
theorem chainRecPair_fst_eq_normalizedQuantFunc {N : ℕ} (hN : 0 < N)
    (u : Fin N → R) (B : Fin (N - 1) → R) :
    (chainRecPair u (fun _ ↦ 1) B (N - 1) (by omega)).1 = normalizedQuantFunc u B := by
  have hrec := congrArg Prod.fst (chainRecPair_eq_sums u (fun _ ↦ 1) B (N - 1) (by omega))
  dsimp only at hrec
  rw [hrec, normalizedQuantFunc_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  have hpart : (∏ v ∈ wellBoundary S, u v) =
      ∏ v : Fin N, if v ∈ wellBoundary S then u v else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hpart]
  refine Finset.prod_bij (fun (v : Fin (N - 1 + 1)) _ ↦ (⟨v.val, by omega⟩ : Fin N))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun v _ ↦ ⟨⟨v.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun v _ ↦ ?_)
  simp [mem_wellBoundary_iff]

end CommSemiringDefs

/-! ### Local perturbative oscillations $u_v^\pm$ and $\mathcal{Z}_N^\pm = Q_N^\pm / P_N$ -/

section FieldOscillations

variable {K : Type*} [Field K]

/-- Local perturbative oscillation $u_v^\pm$ of well $v$ (`eq:uDef`). -/
def localOsc {N : ℕ} (σ : Lateral) (A : Fin N → K) (v : Fin N) : K :=
  lateralWellFactor σ A v / (1 + A v)

theorem localOsc_def {N : ℕ} (σ : Lateral) (A : Fin N → K) (v : Fin N) :
    localOsc σ A v = lateralWellFactor σ A v / (1 + A v) := rfl

/-- Complementary sum rule $u_v^+ + u_v^- = 1$ (`eq:uComplement`). -/
theorem localOsc_plus_add_minus {N : ℕ} {A : Fin N → K} {v : Fin N}
    (hP : 1 + A v ≠ 0) :
    localOsc .plus A v + localOsc .minus A v = 1 := by
  simp only [localOsc_def, lateralWellFactor, lateralParityMatch]
  by_cases hv : Odd (v.val + 1)
  · have hnot : ¬ Even (v.val + 1) := Nat.not_even_iff_odd.mpr hv
    simp only [hv, hnot, ↓reduceIte]
    field_simp [hP]
    ring
  · have hev : Even (v.val + 1) := Nat.not_odd_iff_even.mp hv
    simp only [hv, hev, ↓reduceIte]
    field_simp [hP]

/-- Complementary rule in subtraction form $u_v^- = 1 - u_v^+$ (`eq:uComplement`). -/
theorem localOsc_minus_eq_one_sub_plus {N : ℕ} {A : Fin N → K} {v : Fin N}
    (hP : 1 + A v ≠ 0) :
    localOsc .minus A v = 1 - localOsc .plus A v := by
  have h := localOsc_plus_add_minus (A := A) (v := v) hP
  linear_combination h

/-- Product identity $u_v^+ u_v^- = A_v / (1 + A_v)^2$ (`eq:uvproductA`). -/
theorem localOsc_plus_mul_minus {N : ℕ} {A : Fin N → K} {v : Fin N}
    (hP : 1 + A v ≠ 0) :
    localOsc .plus A v * localOsc .minus A v = A v / (1 + A v) ^ 2 := by
  simp only [localOsc_def, lateralWellFactor, lateralParityMatch]
  by_cases hv : Odd (v.val + 1)
  · have hnot : ¬ Even (v.val + 1) := Nat.not_even_iff_odd.mpr hv
    simp only [hv, hnot, ↓reduceIte]
    field_simp [hP]
  · have hev : Even (v.val + 1) := Nat.not_odd_iff_even.mp hv
    simp only [hv, hev, ↓reduceIte]
    field_simp [hP]

/-- Internal well factor $u_v^\pm (1 - u_v^\pm) = u_v^+ u_v^-$ (`eq:internalFactorDerivation`). -/
theorem localOsc_mul_one_sub {N : ℕ} (σ : Lateral) {A : Fin N → K} {v : Fin N}
    (hP : 1 + A v ≠ 0) :
    localOsc σ A v * (1 - localOsc σ A v) = localOsc .plus A v * localOsc .minus A v := by
  have hsum := localOsc_plus_add_minus (A := A) (v := v) hP
  cases σ
  · rw [show 1 - localOsc .plus A v = localOsc .minus A v by linear_combination -hsum]
  · rw [show 1 - localOsc .minus A v = localOsc .plus A v by linear_combination -hsum, mul_comm]

/-- Normalization identity $\mathcal{Z}_N^\pm = Q_N^\pm / P_N$ (`eq:normalizedZ`). -/
theorem lateralQuantFunc_div_totalPertFactor {N : ℕ} (σ : Lateral)
    {A : Fin N → K} (hP : ∀ v : Fin N, 1 + A v ≠ 0) (B : Fin (N - 1) → K) :
    lateralQuantFunc σ A B / totalPertFactor A =
      normalizedQuantFunc (localOsc σ A) B := by
  have hPN : totalPertFactor A ≠ 0 := by
    rw [totalPertFactor_def]
    exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ hP v
  rw [div_eq_iff hPN, lateralQuantFunc_def, normalizedQuantFunc_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsplit : totalPertFactor A =
      (∏ v ∈ wellBoundary S, (1 + A v)) * (∏ v ∈ (wellBoundary S)ᶜ, (1 + A v)) := by
    rw [totalPertFactor_def, ← Finset.prod_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit]
  have hcancel : (∏ v ∈ wellBoundary S, localOsc σ A v) *
      (∏ v ∈ wellBoundary S, (1 + A v)) =
      ∏ v ∈ wellBoundary S, lateralWellFactor σ A v := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [localOsc_def, div_mul_cancel₀ _ (hP v)]
  calc
    (∏ e ∈ S, B e) * (∏ v ∈ wellBoundary S, lateralWellFactor σ A v) *
        (∏ v ∈ (wellBoundary S)ᶜ, (1 + A v))
      = (∏ e ∈ S, B e) * ((∏ v ∈ wellBoundary S, localOsc σ A v) *
          (∏ v ∈ wellBoundary S, (1 + A v))) *
          (∏ v ∈ (wellBoundary S)ᶜ, (1 + A v)) := by rw [hcancel]
    _ = (∏ e ∈ S, B e) * (∏ v ∈ wellBoundary S, localOsc σ A v) *
          ((∏ v ∈ wellBoundary S, (1 + A v)) *
            (∏ v ∈ (wellBoundary S)ᶜ, (1 + A v))) := by ring

end FieldOscillations

/-! ### Hard-core interval activity decomposition (`eq:intervalActivity`) -/

section IntervalGas

variable {R : Type*} [CommSemiring R]

/-- A consecutive barrier interval $I = [a, b]$ with $a \le b < N - 1$. -/
structure BarrierInterval (N : ℕ) where
  /-- Leftmost barrier index $a$. -/
  left : Fin (N - 1)
  /-- Rightmost barrier index $b$. -/
  right : Fin (N - 1)
  /-- Ordering $a \le b$. -/
  le : left.val ≤ right.val
  deriving DecidableEq

/-- The set of barriers $\{a, a+1, \dots, b\}$ belonging to an interval $I = [a, b]$. -/
def BarrierInterval.barriers {N : ℕ} (I : BarrierInterval N) : Finset (Fin (N - 1)) :=
  Finset.univ.filter fun e : Fin (N - 1) ↦ I.left.val ≤ e.val ∧ e.val ≤ I.right.val

/-- The set of wells $V(I) = \{a, a+1, \dots, b+1\}$ touched by $I = [a, b]$. -/
def BarrierInterval.wells {N : ℕ} (I : BarrierInterval N) : Finset (Fin N) :=
  Finset.univ.filter fun v : Fin N ↦ I.left.val ≤ v.val ∧ v.val ≤ I.right.val + 1

/-- The boundary of `I.barriers` is precisely the consecutive well set `I.wells`. -/
theorem BarrierInterval.wellBoundary_barriers {N : ℕ} (I : BarrierInterval N) :
    wellBoundary I.barriers = I.wells := by
  ext v
  simp only [mem_wellBoundary_iff, BarrierInterval.barriers, BarrierInterval.wells,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, ⟨hle, hre⟩, h⟩
    rcases h with h | h <;> omega
  · rintro ⟨hlv, hrv⟩
    have hlt := I.right.isLt
    have hle := I.le
    by_cases h : v.val ≤ I.right.val
    · exact ⟨⟨v.val, by omega⟩, ⟨hlv, h⟩, Or.inl rfl⟩
    · refine ⟨⟨v.val - 1, by omega⟩, ⟨?_, ?_⟩, Or.inr ?_⟩ <;> dsimp only <;> omega

/-- Interval activity $w_I = (\prod_{e \in I} B_e)(\prod_{v \in V(I)} u_v)$
(`eq:intervalActivity`). -/
def intervalActivity {N : ℕ} (I : BarrierInterval N) (u : Fin N → R) (B : Fin (N - 1) → R) : R :=
  (∏ e ∈ I.barriers, B e) * (∏ v ∈ I.wells, u v)

/-- Two consecutive intervals are well-disjoint if their well sets do not intersect (meaning they
are separated by at least one gap barrier). -/
def BarrierInterval.WellDisjoint {N : ℕ} (I J : BarrierInterval N) : Prop :=
  Disjoint I.wells J.wells

/-- For a family of pairwise well-disjoint intervals covering a barrier subset $S$, the subset
contribution in $\mathcal{Z}_N$ factors as the product of interval activities
(`eq:intervalActivity`). -/
theorem prod_intervalActivity_of_pairwise_wellDisjoint {N : ℕ}
    (u : Fin N → R) (B : Fin (N - 1) → R)
    (𝒞 : Finset (BarrierInterval N))
    (hdisj : (𝒞 : Set (BarrierInterval N)).Pairwise BarrierInterval.WellDisjoint) :
    (∏ I ∈ 𝒞, intervalActivity I u B) =
      (∏ e ∈ 𝒞.biUnion BarrierInterval.barriers, B e) *
      (∏ v ∈ wellBoundary (𝒞.biUnion BarrierInterval.barriers), u v) := by
  have hbarDisj : (𝒞 : Set (BarrierInterval N)).PairwiseDisjoint BarrierInterval.barriers := by
    intro I hI J hJ hne
    change Disjoint I.barriers J.barriers
    rw [Finset.disjoint_left]
    intro e heI heJ
    have hvd := Finset.disjoint_left.mp (hdisj hI hJ hne)
    have heLt := e.isLt
    have hvI : (⟨e.val, by omega⟩ : Fin N) ∈ I.wells := by
      simp only [BarrierInterval.barriers, Finset.mem_filter, Finset.mem_univ, true_and] at heI
      simp only [BarrierInterval.wells, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hvJ : (⟨e.val, by omega⟩ : Fin N) ∈ J.wells := by
      simp only [BarrierInterval.barriers, Finset.mem_filter, Finset.mem_univ, true_and] at heJ
      simp only [BarrierInterval.wells, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    exact hvd hvI hvJ
  have hwellDisj : (𝒞 : Set (BarrierInterval N)).PairwiseDisjoint BarrierInterval.wells :=
    fun I hI J hJ hne ↦ hdisj hI hJ hne
  have hbdUnion : wellBoundary (𝒞.biUnion BarrierInterval.barriers) =
      𝒞.biUnion BarrierInterval.wells := by
    ext v
    simp only [mem_wellBoundary_iff, Finset.mem_biUnion]
    constructor
    · rintro ⟨e, ⟨I, hI, heI⟩, hv⟩
      refine ⟨I, hI, ?_⟩
      rw [← I.wellBoundary_barriers, mem_wellBoundary_iff]
      exact ⟨e, heI, hv⟩
    · rintro ⟨I, hI, hvI⟩
      rw [← I.wellBoundary_barriers, mem_wellBoundary_iff] at hvI
      rcases hvI with ⟨e, heI, hv⟩
      exact ⟨e, ⟨I, hI, heI⟩, hv⟩
  rw [hbdUnion, Finset.prod_biUnion hbarDisj, Finset.prod_biUnion hwellDisj,
    ← Finset.prod_mul_distrib]
  rfl

end IntervalGas

end Papers.arxiv_2610_20006
