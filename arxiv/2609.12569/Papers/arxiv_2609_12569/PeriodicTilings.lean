module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walid Abdelaidoum, El-Mehdi Mehiri, Hacène
   Belbachir, "Rotating-Memory Fibonacci Numbers and Periodic Tilings", arXiv:2609.12569,
   https://arxiv.org/abs/2609.12569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12569.Basic
public import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Endpoint-Periodic Tilings and Restricted Compositions (`arXiv:2609.12569`)

Combinatorial models for the rotating-memory Fibonacci sequences $R_n^{(k)}$ from Sections 5.1
and 5.2 of `main.tex` (`arXiv:2609.12569`).

Shifting the index by one via $A_n^{(k)} := R_{n+1}^{(k)}$ (and $A_m^{(k)} := 0$ for $m < 0$)
normalizes the initial value to $A_0^{(k)} = 1$ and produces the recurrence
$$A_n^{(k)} = \sum_{j=1}^{L_k(n)} A_{n-j}^{(k)} \qquad (n \ge 1),$$
where $L_k(n) = 2 + ((n + 1) \bmod k)$ is the largest tile length permitted at right endpoint $n$.
An RM-tiling of length $n$ and period $k$ is a tiling of a $1 \times n$ board by integer-length
tiles in which each tile of length $j$ ending at position $s$ satisfies $1 \le j \le L_k(s)$.
Equivalently, a $k$-rotating composition of $n$ is an integer composition
$(\lambda_1, \dots, \lambda_m)$ of $n$ whose parts satisfy $\lambda_i \le L_k(s_i)$ with respect
to the partial sums $s_i = \lambda_1 + \cdots + \lambda_i$.

## Main declarations

* `RotatingMemoryFib.shiftedRMFib`, `RotatingMemoryFib.shiftedRMFib_def`,
  `RotatingMemoryFib.shiftedRMFib_eq`, `RotatingMemoryFib.shiftedRMFib_zero`,
  `RotatingMemoryFib.shiftedRMFib_pos`, `RotatingMemoryFib.shiftedRMFibInt`,
  `RotatingMemoryFib.shiftedRMFibInt_ofNat`, `RotatingMemoryFib.shiftedRMFibInt_of_neg`,
  `RotatingMemoryFib.shiftedRMFib_eq_sum_Icc`, `RotatingMemoryFib.shiftedRMFibInt_eq_sum_Icc`:
  shifted sequence $A_n^{(k)} = R_{n+1}^{(k)}$, its zero-extended integer version, and its
  rotating recurrence.
* `RotatingMemoryFib.endpointMaxLen`, `RotatingMemoryFib.endpointMaxLen_def`,
  `RotatingMemoryFib.endpointMaxLen_eq`, `RotatingMemoryFib.endpointMaxLen_one`,
  `RotatingMemoryFib.two_le_endpointMaxLen`, `RotatingMemoryFib.endpointMaxLen_succ_eq`:
  endpoint maximum tile length $L_k(n) = 2 + (n + 1) \bmod k$.
* `RotatingMemoryFib.IsRMTiling`, `RotatingMemoryFib.isRMTiling_def`,
  `RotatingMemoryFib.isRMTiling_iff`, `RotatingMemoryFib.isRMTiling_ones`,
  `RotatingMemoryFib.RMTiling`, `RotatingMemoryFib.tileInterval`,
  `RotatingMemoryFib.card_tileInterval`, `RotatingMemoryFib.disjoint_tileInterval`,
  `RotatingMemoryFib.biUnion_tileInterval`: endpoint-periodic tilings and board interval geometry.
* `RotatingMemoryFib.RMTiling.lastLen`, `RotatingMemoryFib.RMTiling.dropLast`,
  `RotatingMemoryFib.RMTiling.appendLast`, `RotatingMemoryFib.rmTilingStepEquiv`:
  last-tile decomposition equivalence for $1 \le n$.
* `RotatingMemoryFib.card_rmTiling`, `RotatingMemoryFib.card_rmTiling_eq_rotatingMemoryFib`,
  `RotatingMemoryFib.rmTilingOneEquivDomino`, `RotatingMemoryFib.card_rmTiling_one`:
  enumeration of RM-tilings by $A_n^{(k)} = R_{n+1}^{(k)}$ and classical $k = 1$
  monomino--domino specialization.
* `RotatingMemoryFib.IsRotatingComposition`, `RotatingMemoryFib.RotatingComposition`,
  `RotatingMemoryFib.rmTilingEquivRotatingComposition`,
  `RotatingMemoryFib.card_rotatingComposition`: $k$-rotating compositions, their bijection with
  RM-tilings, and their enumeration by $R_{n+1}^{(k)}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.12569`, Sections 5.1–5.2):
* Shifted sequence and `\eqref{eq:A-recurrence}`: `RotatingMemoryFib.shiftedRMFib`,
  `RotatingMemoryFib.shiftedRMFibInt`, `RotatingMemoryFib.shiftedRMFib_eq_sum_Icc`,
  `RotatingMemoryFib.shiftedRMFibInt_eq_sum_Icc`.
* Endpoint bound and Definition `\label{def:periodic-tiling}` (`\eqref{eq:endpoint-condition}`):
  `RotatingMemoryFib.endpointMaxLen`, `RotatingMemoryFib.IsRMTiling`,
  `RotatingMemoryFib.RMTiling`, `RotatingMemoryFib.tileInterval`.
* Theorem `\label{thm:tiling-interpretation}` and $k = 1$ monomino--domino specialization:
  `RotatingMemoryFib.rmTilingStepEquiv`, `RotatingMemoryFib.card_rmTiling`,
  `RotatingMemoryFib.card_rmTiling_eq_rotatingMemoryFib`,
  `RotatingMemoryFib.rmTilingOneEquivDomino`, `RotatingMemoryFib.card_rmTiling_one`.
* Section 5.2 (`\eqref{eq:composition-condition}`) and Corollary
  `\label{cor:composition-interpretation}`: `RotatingMemoryFib.IsRotatingComposition`,
  `RotatingMemoryFib.RotatingComposition`,
  `RotatingMemoryFib.rmTilingEquivRotatingComposition`,
  `RotatingMemoryFib.card_rotatingComposition`.

-/

@[expose] public section

namespace Papers.arxiv_2609_12569.RotatingMemoryFib

/-! ### Shifted Sequence and Endpoint Maximum Tile Length -/

section ShiftedSequence

/-- The shifted rotating-memory Fibonacci sequence $A_n^{(k)} = R_{n+1}^{(k)}$. -/
def shiftedRMFib (k n : ℕ) : ℕ :=
  rotatingMemoryFib k (n + 1)

/-- Explicit formula for `shiftedRMFib`. -/
theorem shiftedRMFib_def (k n : ℕ) :
    shiftedRMFib k n = rotatingMemoryFib k (n + 1) :=
  rfl

/-- Simplification of `shiftedRMFib k n` to `rotatingMemoryFib k (n + 1)`. -/
@[simp, grind =]
theorem shiftedRMFib_eq (k n : ℕ) :
    shiftedRMFib k n = rotatingMemoryFib k (n + 1) :=
  rfl

/-- Base value of the shifted sequence: `shiftedRMFib k 0 = 1`. -/
theorem shiftedRMFib_zero (k : ℕ) : shiftedRMFib k 0 = 1 := by
  simp

/-- Every term `shiftedRMFib k n` is strictly positive. -/
theorem shiftedRMFib_pos (k n : ℕ) : 0 < shiftedRMFib k n := by
  rw [shiftedRMFib_eq]
  exact rotatingMemoryFib_pos k (Nat.succ_pos n)

/-- Every term `shiftedRMFib k n` is nonzero. -/
theorem shiftedRMFib_ne_zero (k n : ℕ) : shiftedRMFib k n ≠ 0 :=
  (shiftedRMFib_pos k n).ne'

/-- Integer-indexed shifted rotating-memory Fibonacci sequence, returning `0` on negative
indices. -/
def shiftedRMFibInt (k : ℕ) (m : ℤ) : ℕ :=
  rotatingMemoryFibInt k (m + 1)

/-- Explicit formula for `shiftedRMFibInt`. -/
theorem shiftedRMFibInt_def (k : ℕ) (m : ℤ) :
    shiftedRMFibInt k m = rotatingMemoryFibInt k (m + 1) :=
  rfl

/-- Simplification of `shiftedRMFibInt k m` to `rotatingMemoryFibInt k (m + 1)`. -/
@[simp, grind =]
theorem shiftedRMFibInt_eq (k : ℕ) (m : ℤ) :
    shiftedRMFibInt k m = rotatingMemoryFibInt k (m + 1) :=
  rfl

/-- On nonnegative integers `n : ℕ`, `shiftedRMFibInt k n` coincides with `shiftedRMFib k n`. -/
theorem shiftedRMFibInt_ofNat (k n : ℕ) :
    shiftedRMFibInt k (n : ℤ) = shiftedRMFib k n := by
  have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
  rw [shiftedRMFibInt_eq, ← hcast, rotatingMemoryFibInt_ofNat, shiftedRMFib_eq]

/-- On negative integers `m < 0`, `shiftedRMFibInt k m = 0`. -/
theorem shiftedRMFibInt_of_neg (k : ℕ) {m : ℤ} (hm : m < 0) :
    shiftedRMFibInt k m = 0 := by
  rw [shiftedRMFibInt_eq]
  have hm1 : m + 1 ≤ 0 := by omega
  rcases eq_or_lt_of_le hm1 with h0 | hlt
  · rw [h0]
    simpa using rotatingMemoryFibInt_ofNat k 0
  · exact rotatingMemoryFibInt_of_neg k hlt

/-- Endpoint maximum tile length $L_k(n) = 2 + (n + 1) \bmod k$ permitted for a tile whose right
endpoint is `n`. -/
def endpointMaxLen (k n : ℕ) : ℕ :=
  2 + (n + 1) % k

/-- Explicit formula for `endpointMaxLen`. -/
theorem endpointMaxLen_def (k n : ℕ) :
    endpointMaxLen k n = 2 + (n + 1) % k :=
  rfl

/-- Simplification of `endpointMaxLen k n` to `2 + (n + 1) % k`. -/
@[simp, grind =]
theorem endpointMaxLen_eq (k n : ℕ) :
    endpointMaxLen k n = 2 + (n + 1) % k :=
  rfl

/-- For period `k = 1`, the endpoint maximum tile length is constantly `2`. -/
theorem endpointMaxLen_one (n : ℕ) : endpointMaxLen 1 n = 2 := by
  simp [Nat.mod_one]

/-- The endpoint maximum tile length is always at least `2`. -/
theorem two_le_endpointMaxLen (k n : ℕ) : 2 ≤ endpointMaxLen k n := by
  simp [endpointMaxLen]

/-- For `1 ≤ k`, the endpoint maximum tile length is at most `k + 1`. -/
theorem endpointMaxLen_le_add_one {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    endpointMaxLen k n ≤ k + 1 := by
  have hmod : (n + 1) % k < k := Nat.mod_lt (n + 1) hk
  rw [endpointMaxLen_eq]
  omega

/-- Relation between `endpointMaxLen` and `rotatingMemoryLength`: `L_k(n) = ℓ_k(n + 1)`. -/
theorem endpointMaxLen_eq_rotatingMemoryLength (k n : ℕ) :
    endpointMaxLen k n = rotatingMemoryLength k (n + 1) := by
  rw [endpointMaxLen_eq, rotatingMemoryLength_eq]

/-- Step transition for `endpointMaxLen`: at `n + 1`, the bound resets to `2` when `k ∣ n + 2`
and otherwise increases by `1`. -/
theorem endpointMaxLen_succ_eq (k n : ℕ) :
    endpointMaxLen k (n + 1) =
      if (n + 2) % k = 0 then 2 else endpointMaxLen k n + 1 := by
  simp only [endpointMaxLen_eq]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.mod_zero]
    simp
    omega
  · have hmod : (n + 1) % k < k := Nat.mod_lt _ hk
    have hdiv : n + 1 = k * ((n + 1) / k) + (n + 1) % k := (Nat.div_add_mod _ _).symm
    split_ifs with h0
    · rw [show n + 1 + 1 = n + 2 from rfl, h0, add_zero]
    · have hlt : (n + 1) % k + 1 < k := by
        by_contra! hge
        have heq : (n + 1) % k + 1 = k := by omega
        have hsum : n + 2 = k * ((n + 1) / k + 1) := by
          rw [Nat.mul_add, mul_one]
          omega
        rw [hsum, Nat.mul_mod_right] at h0
        exact h0 rfl
      have hsum : n + 1 + 1 = k * ((n + 1) / k) + ((n + 1) % k + 1) := by omega
      rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      omega

/-- Away from resets (`(n + 2) % k ≠ 0`), `endpointMaxLen k (n + 1) = endpointMaxLen k n + 1`. -/
theorem endpointMaxLen_succ_of_mod_ne_zero {k n : ℕ} (hmod : (n + 2) % k ≠ 0) :
    endpointMaxLen k (n + 1) = endpointMaxLen k n + 1 := by
  rw [endpointMaxLen_succ_eq]
  split_ifs with h0
  · exact absurd h0 hmod
  · rfl

/-- At resets (`(n + 2) % k = 0`), `endpointMaxLen k (n + 1) = 2`. -/
theorem endpointMaxLen_succ_of_mod_eq_zero {k n : ℕ} (hmod : (n + 2) % k = 0) :
    endpointMaxLen k (n + 1) = 2 := by
  rw [endpointMaxLen_succ_eq]
  simp [hmod]

/-- Predecessor form away from resets: for `1 ≤ n` with `(n + 1) % k ≠ 0`,
`endpointMaxLen k n = endpointMaxLen k (n - 1) + 1`. -/
theorem endpointMaxLen_eq_pred_add_one {k n : ℕ} (hn : 1 ≤ n) (hmod : (n + 1) % k ≠ 0) :
    endpointMaxLen k n = endpointMaxLen k (n - 1) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact endpointMaxLen_succ_of_mod_ne_zero hmod

/-- For `1 ≤ n`, `shiftedRMFib k n` equals the sum of `shiftedRMFib k (n - j)` over
`1 ≤ j ≤ endpointMaxLen k n`, with terms `j > n` set to `0`. -/
theorem shiftedRMFib_eq_sum_Icc (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    shiftedRMFib k n =
      ∑ j ∈ Finset.Icc 1 (endpointMaxLen k n),
        if j ≤ n then shiftedRMFib k (n - j) else 0 := by
  rw [shiftedRMFib_eq, rotatingMemoryFib_eq_sum_Icc k (by omega), rotatingMemoryLength_eq,
    ← endpointMaxLen_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjn : j ≤ n
  · have hjn1 : j ≤ n + 1 := by omega
    have hsub : n + 1 - j = n - j + 1 := by omega
    simp [hjn, hjn1, hsub]
  · by_cases hjn1 : j ≤ n + 1
    · have heq : j = n + 1 := by omega
      subst heq
      simp
    · simp [hjn, hjn1]

/-- For `1 ≤ n`, `shiftedRMFib k n` sums `shiftedRMFib k (n - j)` over
`1 ≤ j ≤ min n (endpointMaxLen k n)`. -/
theorem shiftedRMFib_eq_sum_Icc_min (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    shiftedRMFib k n =
      ∑ j ∈ Finset.Icc 1 (min n (endpointMaxLen k n)), shiftedRMFib k (n - j) := by
  rw [shiftedRMFib_eq_sum_Icc k hn, ← Finset.sum_filter]
  have hfilt :
      (Finset.Icc 1 (endpointMaxLen k n)).filter (fun j ↦ j ≤ n) =
        Finset.Icc 1 (min n (endpointMaxLen k n)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    omega
  rw [hfilt]

/-- Integer-indexed recurrence for `1 ≤ n`: `shiftedRMFibInt k n` is the unclipped sum of
`shiftedRMFibInt k (n - j)` over `1 ≤ j ≤ endpointMaxLen k n`. -/
theorem shiftedRMFibInt_eq_sum_Icc (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    shiftedRMFibInt k (n : ℤ) =
      ∑ j ∈ Finset.Icc 1 (endpointMaxLen k n), shiftedRMFibInt k ((n : ℤ) - j) := by
  have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
  rw [shiftedRMFibInt_eq, ← hcast, rotatingMemoryFibInt_eq_sum_Icc k (by omega),
    rotatingMemoryLength_eq, ← endpointMaxLen_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [shiftedRMFibInt_eq]
  congr 2
  omega

end ShiftedSequence

/-! ### Endpoint-Periodic Tilings and Board Interval Geometry -/

section EndpointPeriodicTilings

/-- A set-based composition `c : CompositionAsSet n` is an *RM-tiling of length `n` and
period `k`* if every tile of length `c.blocksFun i` ending at position `s = c.boundary (i + 1)`
satisfies `c.blocksFun i ≤ endpointMaxLen k s`. -/
def IsRMTiling (k n : ℕ) (c : CompositionAsSet n) : Prop :=
  ∀ i : Fin c.length,
    c.blocksFun i ≤ endpointMaxLen k (c.boundary ⟨(i : ℕ) + 1, c.lt_length i⟩)

/-- Decidable predicate instance for `IsRMTiling k n`. -/
instance instDecidablePredIsRMTiling (k n : ℕ) : DecidablePred (IsRMTiling k n) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ _, _))

/-- Explicit definition of `IsRMTiling`. -/
theorem isRMTiling_def (k n : ℕ) (c : CompositionAsSet n) :
    IsRMTiling k n c =
      ∀ i : Fin c.length,
        c.blocksFun i ≤ endpointMaxLen k (c.boundary ⟨(i : ℕ) + 1, c.lt_length i⟩) :=
  rfl

/-- Characterization of `IsRMTiling k n c` via its endpoint tile-length inequalities. -/
@[simp, grind =]
theorem isRMTiling_iff (k n : ℕ) (c : CompositionAsSet n) :
    IsRMTiling k n c ↔
      ∀ i : Fin c.length,
        c.blocksFun i ≤ endpointMaxLen k (c.boundary ⟨(i : ℕ) + 1, c.lt_length i⟩) :=
  Iff.rfl

/-- The type of RM-tilings of length `n` and period `k`. -/
def RMTiling (k n : ℕ) : Type :=
  {c : CompositionAsSet n // IsRMTiling k n c}

/-- Decidable equality on `RMTiling k n`. -/
instance instDecidableEqRMTiling (k n : ℕ) : DecidableEq (RMTiling k n) :=
  inferInstanceAs (DecidableEq {c : CompositionAsSet n // IsRMTiling k n c})

/-- Finiteness of `RMTiling k n`. -/
instance instFintypeRMTiling (k n : ℕ) : Fintype (RMTiling k n) :=
  inferInstanceAs (Fintype {c : CompositionAsSet n // IsRMTiling k n c})

namespace RMTiling

/-- Underlying `CompositionAsSet n` of an RM-tiling. -/
def toCompositionAsSet {k n : ℕ} (t : RMTiling k n) : CompositionAsSet n :=
  t.1

/-- Endpoint admissibility proof carried by an RM-tiling. -/
theorem isRMTiling {k n : ℕ} (t : RMTiling k n) :
    IsRMTiling k n t.toCompositionAsSet :=
  t.2

/-- Construct an `RMTiling k n` from a `CompositionAsSet n` and an admissibility proof. -/
def mk {k n : ℕ} (c : CompositionAsSet n) (hc : IsRMTiling k n c) : RMTiling k n :=
  ⟨c, hc⟩

/-- Extensionality for `RMTiling k n`: two RM-tilings are equal iff their underlying
`CompositionAsSet n`s are equal. -/
@[ext]
theorem ext {k n : ℕ} {t₁ t₂ : RMTiling k n}
    (h : t₁.toCompositionAsSet = t₂.toCompositionAsSet) : t₁ = t₂ :=
  Subtype.ext h

/-- The underlying `CompositionAsSet n` of `RMTiling.mk c hc` is `c`. -/
@[simp, grind =]
theorem toCompositionAsSet_mk {k n : ℕ} (c : CompositionAsSet n) (hc : IsRMTiling k n c) :
    (mk c hc).toCompositionAsSet = c :=
  rfl

/-- Reconstructing `RMTiling.mk` from `t.toCompositionAsSet` and `t.isRMTiling` gives `t`. -/
@[simp]
theorem mk_toCompositionAsSet {k n : ℕ} (t : RMTiling k n) :
    mk t.toCompositionAsSet t.isRMTiling = t :=
  rfl

end RMTiling

/-- The discrete board interval `(aᵢ, bᵢ] ⊆ {1, ..., n}` occupied by the `i`-th tile of
`c : CompositionAsSet n`. -/
def tileInterval {n : ℕ} (c : CompositionAsSet n) (i : Fin c.length) : Finset ℕ :=
  Finset.Ioc (c.boundary ⟨i, c.lt_length' i⟩ : ℕ)
    (c.boundary ⟨(i : ℕ) + 1, c.lt_length i⟩ : ℕ)

/-- Explicit formula for `tileInterval`. -/
theorem tileInterval_def {n : ℕ} (c : CompositionAsSet n) (i : Fin c.length) :
    tileInterval c i =
      Finset.Ioc (c.boundary ⟨i, c.lt_length' i⟩ : ℕ)
        (c.boundary ⟨(i : ℕ) + 1, c.lt_length i⟩ : ℕ) :=
  rfl

/-- Membership in `tileInterval c i` is equivalent to lying strictly after the left boundary and
at most the right boundary of the `i`-th tile. -/
@[simp, grind =]
theorem mem_tileInterval {n : ℕ} {c : CompositionAsSet n} {i : Fin c.length} {x : ℕ} :
    x ∈ tileInterval c i ↔
      (c.boundary ⟨i, c.lt_length' i⟩ : ℕ) < x ∧
        x ≤ (c.boundary ⟨(i : ℕ) + 1, c.lt_length i⟩ : ℕ) := by
  simp [tileInterval]

/-- The cardinality of `tileInterval c i` equals the tile length `c.blocksFun i`. -/
@[simp, grind =]
theorem card_tileInterval {n : ℕ} (c : CompositionAsSet n) (i : Fin c.length) :
    (tileInterval c i).card = c.blocksFun i := by
  simp [tileInterval, Nat.card_Ioc, CompositionAsSet.blocksFun]

/-- Every tile interval `tileInterval c i` is nonempty. -/
theorem tileInterval_nonempty {n : ℕ} (c : CompositionAsSet n) (i : Fin c.length) :
    (tileInterval c i).Nonempty := by
  rw [← Finset.card_pos, card_tileInterval]
  exact c.blocksFun_pos i

/-- The maximum element of `tileInterval c i` is the right endpoint `c.boundary ⟨i + 1, _⟩`. -/
@[simp]
theorem max'_tileInterval {n : ℕ} (c : CompositionAsSet n) (i : Fin c.length) :
    (tileInterval c i).max' (tileInterval_nonempty c i) =
      (c.boundary ⟨(i : ℕ) + 1, c.lt_length i⟩ : ℕ) := by
  have hlt : (⟨i, c.lt_length' i⟩ : Fin c.boundaries.card) <
      ⟨(i : ℕ) + 1, c.lt_length i⟩ :=
    Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
  have hbd : (c.boundary ⟨i, c.lt_length' i⟩ : ℕ) <
      (c.boundary ⟨(i : ℕ) + 1, c.lt_length i⟩ : ℕ) :=
    Fin.mk_lt_mk.mp (c.boundary.strictMono hlt)
  rw [Finset.max'_eq_iff]
  refine ⟨mem_tileInterval.mpr ⟨hbd, le_rfl⟩, fun y hy ↦ (mem_tileInterval.mp hy).2⟩

/-- The right boundary of tile `i` equals its left boundary plus its length `c.blocksFun i`. -/
theorem boundary_succ_eq_boundary_add_blocksFun {n : ℕ} (c : CompositionAsSet n)
    (i : Fin c.length) :
    (c.boundary ⟨(i : ℕ) + 1, c.lt_length i⟩ : ℕ) =
      (c.boundary ⟨i, c.lt_length' i⟩ : ℕ) + c.blocksFun i := by
  have hlt : (⟨i, c.lt_length' i⟩ : Fin c.boundaries.card) <
      ⟨(i : ℕ) + 1, c.lt_length i⟩ :=
    Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
  have hbd : (c.boundary ⟨i, c.lt_length' i⟩ : ℕ) ≤
      (c.boundary ⟨(i : ℕ) + 1, c.lt_length i⟩ : ℕ) :=
    Fin.mk_le_mk.mp (c.boundary.monotone hlt.le)
  rw [CompositionAsSet.blocksFun]
  omega

/-- Distinct tiles of a composition occupy disjoint board intervals. -/
theorem disjoint_tileInterval {n : ℕ} {c : CompositionAsSet n} {i j : Fin c.length}
    (hij : i ≠ j) : Disjoint (tileInterval c i) (tileInterval c j) := by
  wlog hlt : i < j
  · exact (this hij.symm (hij.lt_or_gt.resolve_left hlt)).symm
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [mem_tileInterval] at hxi hxj
  have hle : (⟨(i : ℕ) + 1, c.lt_length i⟩ : Fin c.boundaries.card) ≤ ⟨j, c.lt_length' j⟩ :=
    Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt)
  have hbd : (c.boundary ⟨(i : ℕ) + 1, c.lt_length i⟩ : ℕ) ≤ c.boundary ⟨j, c.lt_length' j⟩ :=
    Fin.mk_le_mk.mp (c.boundary.monotone hle)
  omega

/-- The family `tileInterval c` is pairwise disjoint on `Fin c.length`. -/
theorem pairwiseDisjoint_tileInterval {n : ℕ} (c : CompositionAsSet n) :
    (Set.univ : Set (Fin c.length)).PairwiseDisjoint (tileInterval c) :=
  fun _ _ _ _ hij ↦ disjoint_tileInterval hij

/-- The tile intervals of `c : CompositionAsSet n` partition `Finset.Icc 1 n`. -/
theorem biUnion_tileInterval {n : ℕ} (c : CompositionAsSet n) :
    (Finset.univ : Finset (Fin c.length)).biUnion (tileInterval c) = Finset.Icc 1 n := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_tileInterval, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hlo, hhi⟩
    have h0 : (0 : ℕ) ≤ c.boundary ⟨i, c.lt_length' i⟩ := Nat.zero_le _
    have hle : (⟨(i : ℕ) + 1, c.lt_length i⟩ : Fin c.boundaries.card) ≤
        ⟨c.length, c.length_lt_card_boundaries⟩ :=
      Fin.mk_le_mk.mpr (Nat.succ_le_of_lt i.isLt)
    have hbd : (c.boundary ⟨(i : ℕ) + 1, c.lt_length i⟩ : ℕ) ≤
        c.boundary ⟨c.length, c.length_lt_card_boundaries⟩ :=
      Fin.mk_le_mk.mp (c.boundary.monotone hle)
    have hlast : (c.boundary ⟨c.length, c.length_lt_card_boundaries⟩ : ℕ) = n := by
      simp
    omega
  · rintro ⟨hx1, hxn⟩
    have hex : ∃ m : Fin c.boundaries.card, x ≤ (c.boundary m : ℕ) := by
      refine ⟨⟨c.length, c.length_lt_card_boundaries⟩, ?_⟩
      simpa using hxn
    let s : Finset (Fin c.boundaries.card) := Finset.univ.filter fun m ↦ x ≤ (c.boundary m : ℕ)
    have hs : s.Nonempty := by
      obtain ⟨m, hm⟩ := hex
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩
    let m := s.min' hs
    have hm_mem : x ≤ (c.boundary m : ℕ) := (Finset.mem_filter.mp (s.min'_mem hs)).2
    have hb0 : (c.boundary ⟨0, c.card_boundaries_pos⟩ : ℕ) = 0 := by
      simp [c.boundary_zero]
    have hm_pos : 0 < (m : ℕ) := by
      by_contra! hm0
      have hm_eq : m = ⟨0, c.card_boundaries_pos⟩ := Fin.ext (Nat.le_zero.mp hm0)
      rw [hm_eq, hb0] at hm_mem
      omega
    have hlt_len : (m : ℕ) - 1 < c.length := by
      have hm_lt : (m : ℕ) < c.boundaries.card := m.isLt
      have hcard := c.card_boundaries_eq_succ_length
      omega
    let i : Fin c.length := ⟨(m : ℕ) - 1, hlt_len⟩
    refine ⟨i, ?_, ?_⟩
    · have hprev_lt : (⟨i, c.lt_length' i⟩ : Fin c.boundaries.card) < m :=
        Fin.mk_lt_mk.mpr (by change (m : ℕ) - 1 < (m : ℕ); omega)
      by_contra! hle
      have hmem_s : (⟨i, c.lt_length' i⟩ : Fin c.boundaries.card) ∈ s :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      exact absurd (s.min'_le _ hmem_s) (not_le_of_gt hprev_lt)
    · have hm_eq : (⟨(i : ℕ) + 1, c.lt_length i⟩ : Fin c.boundaries.card) = m := by
        ext
        change (m : ℕ) - 1 + 1 = (m : ℕ)
        omega
      rwa [hm_eq]

end EndpointPeriodicTilings

/-! ### Restricted Compositions and Equivalence with RM-Tilings -/

section RestrictedCompositions

/-- A composition `c : Composition n` is a *`k`-rotating composition* if every part
`c.blocksFun i` satisfies `c.blocksFun i ≤ endpointMaxLen k (c.sizeUpTo (i + 1))`. -/
def IsRotatingComposition (k n : ℕ) (c : Composition n) : Prop :=
  ∀ i : Fin c.length, c.blocksFun i ≤ endpointMaxLen k (c.sizeUpTo ((i : ℕ) + 1))

/-- Decidable predicate instance for `IsRotatingComposition k n`. -/
instance instDecidablePredIsRotatingComposition (k n : ℕ) :
    DecidablePred (IsRotatingComposition k n) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ _, _))

/-- Explicit definition of `IsRotatingComposition`. -/
theorem isRotatingComposition_def (k n : ℕ) (c : Composition n) :
    IsRotatingComposition k n c =
      ∀ i : Fin c.length, c.blocksFun i ≤ endpointMaxLen k (c.sizeUpTo ((i : ℕ) + 1)) :=
  rfl

/-- Characterization of `IsRotatingComposition k n c` via partial-sum bounds on each part. -/
@[simp, grind =]
theorem isRotatingComposition_iff (k n : ℕ) (c : Composition n) :
    IsRotatingComposition k n c ↔
      ∀ i : Fin c.length, c.blocksFun i ≤ endpointMaxLen k (c.sizeUpTo ((i : ℕ) + 1)) :=
  Iff.rfl

/-- The all-ones composition `Composition.ones n` is a `k`-rotating composition for every `k`. -/
theorem isRotatingComposition_ones (k n : ℕ) :
    IsRotatingComposition k n (Composition.ones n) := by
  intro i
  simp only [Composition.ones_blocksFun]
  exact le_trans (by decide : 1 ≤ 2) (two_le_endpointMaxLen k _)

/-- For `k = 1`, `c : Composition n` is a `1`-rotating composition iff all parts are at most `2`. -/
theorem isRotatingComposition_one_iff (n : ℕ) (c : Composition n) :
    IsRotatingComposition 1 n c ↔ ∀ x ∈ c.blocks, x ≤ 2 := by
  rw [isRotatingComposition_iff]
  simp only [endpointMaxLen_one]
  constructor
  · intro h x hx
    rw [← c.ofFn_blocksFun, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact h i
  · intro h i
    exact h _ (c.blocksFun_mem_blocks i)

/-- The type of `k`-rotating compositions of `n`. -/
def RotatingComposition (k n : ℕ) : Type :=
  {c : Composition n // IsRotatingComposition k n c}

/-- Decidable equality on `RotatingComposition k n`. -/
instance instDecidableEqRotatingComposition (k n : ℕ) :
    DecidableEq (RotatingComposition k n) :=
  inferInstanceAs (DecidableEq {c : Composition n // IsRotatingComposition k n c})

/-- Finiteness of `RotatingComposition k n`. -/
instance instFintypeRotatingComposition (k n : ℕ) :
    Fintype (RotatingComposition k n) :=
  inferInstanceAs (Fintype {c : Composition n // IsRotatingComposition k n c})

namespace RotatingComposition

/-- Underlying `Composition n` of a `k`-rotating composition. -/
def toComposition {k n : ℕ} (c : RotatingComposition k n) : Composition n :=
  c.1

/-- Part-bound proof carried by a `k`-rotating composition. -/
theorem isRotatingComposition {k n : ℕ} (c : RotatingComposition k n) :
    IsRotatingComposition k n c.toComposition :=
  c.2

/-- Construct a `RotatingComposition k n` from a `Composition n` and its admissibility proof. -/
def mk {k n : ℕ} (c : Composition n) (hc : IsRotatingComposition k n c) :
    RotatingComposition k n :=
  ⟨c, hc⟩

/-- Extensionality for `RotatingComposition k n`: two rotating compositions are equal iff their
underlying `Composition n`s are equal. -/
@[ext]
theorem ext {k n : ℕ} {c₁ c₂ : RotatingComposition k n}
    (h : c₁.toComposition = c₂.toComposition) : c₁ = c₂ :=
  Subtype.ext h

/-- The underlying `Composition n` of `RotatingComposition.mk c hc` is `c`. -/
@[simp, grind =]
theorem toComposition_mk {k n : ℕ} (c : Composition n) (hc : IsRotatingComposition k n c) :
    (mk c hc).toComposition = c :=
  rfl

/-- Reconstructing `RotatingComposition.mk` from `c.toComposition` and
`c.isRotatingComposition` gives `c`. -/
@[simp]
theorem mk_toComposition {k n : ℕ} (c : RotatingComposition k n) :
    mk c.toComposition c.isRotatingComposition = c :=
  rfl

end RotatingComposition

/-- Default inhabitant of `RotatingComposition k n` given by `Composition.ones n`. -/
instance instInhabitedRotatingComposition (k n : ℕ) : Inhabited (RotatingComposition k n) :=
  ⟨⟨Composition.ones n, isRotatingComposition_ones k n⟩⟩

/-- Subsingleton instance for `RotatingComposition k 0`. -/
instance instSubsingletonRotatingCompositionZero (k : ℕ) :
    Subsingleton (RotatingComposition k 0) :=
  ⟨fun c₁ c₂ ↦ by
    apply RotatingComposition.ext
    ext1
    rw [c₁.toComposition.blocks_eq_nil.mpr rfl, c₂.toComposition.blocks_eq_nil.mpr rfl]⟩

/-- Unique instance for `RotatingComposition k 0`. -/
instance instUniqueRotatingCompositionZero (k : ℕ) : Unique (RotatingComposition k 0) :=
  Unique.mk' (RotatingComposition k 0)

private lemma compositionAsSet_blocksFun_eq {n : ℕ} (c : CompositionAsSet n) (i : Fin c.length) :
    c.blocksFun i = c.toComposition.blocksFun (i.cast c.toComposition_length.symm) := by
  have h1 : c.blocksFun i = c.blocks[(i : ℕ)]'(by simp [CompositionAsSet.blocks]) := by
    simp [CompositionAsSet.blocks]
  have h2 : c.toComposition.blocksFun (i.cast c.toComposition_length.symm) =
      c.toComposition.blocks[(i : ℕ)]'(by simp) := rfl
  rw [h1, h2]
  rfl

private lemma compositionAsSet_boundary_val {n : ℕ} (c : CompositionAsSet n) {m : ℕ}
    (hm : m < c.boundaries.card) :
    (c.boundary ⟨m, hm⟩ : ℕ) = c.toComposition.sizeUpTo m := by
  rw [← c.blocks_partial_sum hm, Composition.sizeUpTo, c.toComposition_blocks]

/-- A set-based composition `c : CompositionAsSet n` is an RM-tiling iff its associated
composition `c.toComposition` is a `k`-rotating composition. -/
theorem isRotatingComposition_toComposition_iff (k n : ℕ) (c : CompositionAsSet n) :
    IsRotatingComposition k n c.toComposition ↔ IsRMTiling k n c := by
  constructor
  · intro h i
    rw [compositionAsSet_blocksFun_eq, compositionAsSet_boundary_val]
    exact h (i.cast c.toComposition_length.symm)
  · intro h i
    have hi : (i : ℕ) < c.length := by
      simpa [CompositionAsSet.toComposition_length] using i.isLt
    have hj := h ⟨i, hi⟩
    rw [compositionAsSet_blocksFun_eq, compositionAsSet_boundary_val] at hj
    simpa using hj

/-- A composition `c : Composition n` is a `k`-rotating composition iff `c.toCompositionAsSet`
is an RM-tiling. -/
theorem isRMTiling_toCompositionAsSet_iff (k n : ℕ) (c : Composition n) :
    IsRMTiling k n c.toCompositionAsSet ↔ IsRotatingComposition k n c := by
  rw [← isRotatingComposition_toComposition_iff]
  have h : c.toCompositionAsSet.toComposition = c := (compositionEquiv n).left_inv c
  rw [h]

/-- The all-ones composition `(Composition.ones n).toCompositionAsSet` is an RM-tiling. -/
theorem isRMTiling_ones (k n : ℕ) :
    IsRMTiling k n (Composition.ones n).toCompositionAsSet :=
  (isRMTiling_toCompositionAsSet_iff k n (Composition.ones n)).mpr (isRotatingComposition_ones k n)

/-- Default inhabitant of `RMTiling k n` given by `(Composition.ones n).toCompositionAsSet`. -/
instance instInhabitedRMTiling (k n : ℕ) : Inhabited (RMTiling k n) :=
  ⟨⟨(Composition.ones n).toCompositionAsSet, isRMTiling_ones k n⟩⟩

/-- Subsingleton instance for `RMTiling k 0`. -/
instance instSubsingletonRMTilingZero (k : ℕ) : Subsingleton (RMTiling k 0) :=
  ⟨fun t₁ t₂ ↦ by
    apply RMTiling.ext
    ext ⟨x, hx⟩
    have hx0 : x = 0 := by omega
    subst hx0
    have h0 : (⟨0, hx⟩ : Fin 1) = 0 := rfl
    rw [h0]
    simp [CompositionAsSet.zero_mem]⟩

/-- Unique instance for `RMTiling k 0`. -/
instance instUniqueRMTilingZero (k : ℕ) : Unique (RMTiling k 0) :=
  Unique.mk' (RMTiling k 0)

/-- Explicit bijection between RM-tilings of length `n` and `k`-rotating compositions of `n`. -/
def rmTilingEquivRotatingComposition (k n : ℕ) :
    RMTiling k n ≃ RotatingComposition k n where
  toFun t := ⟨t.1.toComposition, (isRotatingComposition_toComposition_iff k n t.1).mpr t.2⟩
  invFun c := ⟨c.1.toCompositionAsSet, (isRMTiling_toCompositionAsSet_iff k n c.1).mpr c.2⟩
  left_inv t := Subtype.ext ((compositionEquiv n).right_inv t.1)
  right_inv c := Subtype.ext ((compositionEquiv n).left_inv c.1)

/-- Forward application of `rmTilingEquivRotatingComposition` recovers
`t.toCompositionAsSet.toComposition`. -/
@[simp]
theorem rmTilingEquivRotatingComposition_apply_toComposition (k n : ℕ) (t : RMTiling k n) :
    (rmTilingEquivRotatingComposition k n t).toComposition = t.toCompositionAsSet.toComposition :=
  rfl

/-- Inverse application of `rmTilingEquivRotatingComposition` recovers
`c.toComposition.toCompositionAsSet`. -/
@[simp]
theorem rmTilingEquivRotatingComposition_symm_apply_toCompositionAsSet (k n : ℕ)
    (c : RotatingComposition k n) :
    ((rmTilingEquivRotatingComposition k n).symm c).toCompositionAsSet =
      c.toComposition.toCompositionAsSet :=
  rfl

end RestrictedCompositions

/-! ### Last-Tile Decomposition and Step Equivalence -/

section StepDecomposition

private lemma compAppend_length {m j : ℕ} (c : Composition m) (hj : 0 < j) :
    (c.append (Composition.single j hj)).length = c.length + 1 := by
  simp [Composition.length]

private lemma compAppend_blocksFun_last {m j : ℕ} (c : Composition m) (hj : 0 < j) :
    (c.append (Composition.single j hj)).blocksFun
        ⟨c.length, by simp [Composition.length]⟩ = j := by
  simp [Composition.blocksFun]

namespace RotatingComposition

/-- Transport a `RotatingComposition` along an equality of board sizes. -/
def cast {k m n : ℕ} (h : m = n) : RotatingComposition k m ≃ RotatingComposition k n :=
  Equiv.cast (congrArg (RotatingComposition k) h)

/-- Casting a `RotatingComposition` along `rfl` is the identity. -/
@[simp]
theorem cast_rfl {k n : ℕ} (c : RotatingComposition k n) :
    cast (k := k) rfl c = c :=
  rfl

/-- Successive casts of a `RotatingComposition` compose along `Eq.trans`. -/
@[simp]
theorem cast_cast {k a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (x : RotatingComposition k a) :
    cast h₂ (cast h₁ x) = cast (h₁.trans h₂) x := by
  subst h₁
  subst h₂
  rfl

/-- The inverse of `RotatingComposition.cast h` is `RotatingComposition.cast h.symm`. -/
@[simp]
theorem cast_symm {k m n : ℕ} (h : m = n) :
    (cast (k := k) h).symm = cast h.symm := by
  subst h
  rfl

/-- Casting a `RotatingComposition` preserves the underlying `blocks` list. -/
theorem cast_toComposition_blocks {k m n : ℕ} (h : m = n) (c : RotatingComposition k m) :
    (cast h c).toComposition.blocks = c.toComposition.blocks := by
  subst h
  rfl

/-- Length of the final part of a nonempty `RotatingComposition k n` (`1 ≤ n`). -/
def lastBlock {k n : ℕ} (c : RotatingComposition k n) (hn : 1 ≤ n) : ℕ :=
  c.toComposition.blocksFun
    ⟨c.toComposition.length - 1, Nat.sub_lt (c.toComposition.length_pos_of_pos hn) Nat.zero_lt_one⟩

/-- The final part of a nonempty `RotatingComposition k n` is at least `1`. -/
theorem lastBlock_pos {k n : ℕ} (c : RotatingComposition k n) (hn : 1 ≤ n) :
    1 ≤ c.lastBlock hn :=
  c.toComposition.one_le_blocksFun _

/-- The final part of a nonempty `RotatingComposition k n` is at most `n`. -/
theorem lastBlock_le {k n : ℕ} (c : RotatingComposition k n) (hn : 1 ≤ n) :
    c.lastBlock hn ≤ n :=
  c.toComposition.blocksFun_le _

/-- The final part of a `RotatingComposition k n` is at most `endpointMaxLen k n`. -/
theorem lastBlock_le_endpointMaxLen {k n : ℕ} (c : RotatingComposition k n) (hn : 1 ≤ n) :
    c.lastBlock hn ≤ endpointMaxLen k n := by
  have hlast := c.isRotatingComposition
    ⟨c.toComposition.length - 1,
      Nat.sub_lt (c.toComposition.length_pos_of_pos hn) Nat.zero_lt_one⟩
  have hsz : c.toComposition.sizeUpTo (c.toComposition.length - 1 + 1) = n := by
    rw [Nat.sub_add_cancel (c.toComposition.length_pos_of_pos hn), c.toComposition.sizeUpTo_length]
  rwa [hsz] at hlast

/-- Combined upper bound on `c.lastBlock hn`: `c.lastBlock hn ≤ min n (endpointMaxLen k n)`. -/
theorem lastBlock_le_min {k n : ℕ} (c : RotatingComposition k n) (hn : 1 ≤ n) :
    c.lastBlock hn ≤ min n (endpointMaxLen k n) :=
  le_min (c.lastBlock_le hn) (c.lastBlock_le_endpointMaxLen hn)

/-- Remove the final part of a `RotatingComposition k n` (`1 ≤ n`). -/
def dropLast {k n : ℕ} (c : RotatingComposition k n) (hn : 1 ≤ n) :
    RotatingComposition k (n - c.lastBlock hn) :=
  have hsum_drop : c.toComposition.blocks.dropLast.sum = n - c.lastBlock hn := by
    have hlen : 0 < c.toComposition.blocks.length := c.toComposition.length_pos_of_pos hn
    have hne : c.toComposition.blocks ≠ [] := List.length_pos_iff.mp hlen
    have hlast : c.toComposition.blocks.getLast hne = c.lastBlock hn := by
      rw [List.getLast_eq_getElem]
      rfl
    have hsplit : c.toComposition.blocks.dropLast ++ [c.toComposition.blocks.getLast hne] =
        c.toComposition.blocks :=
      List.dropLast_append_getLast hne
    have hsum : c.toComposition.blocks.dropLast.sum + c.toComposition.blocks.getLast hne = n := by
      calc
        c.toComposition.blocks.dropLast.sum + c.toComposition.blocks.getLast hne =
            (c.toComposition.blocks.dropLast ++ [c.toComposition.blocks.getLast hne]).sum := by
          simp
        _ = c.toComposition.blocks.sum := by rw [hsplit]
        _ = n := c.toComposition.blocks_sum
    rw [hlast] at hsum
    omega
  ⟨{ blocks := c.toComposition.blocks.dropLast
     blocks_pos := fun hmem ↦ c.toComposition.blocks_pos (List.mem_of_mem_dropLast hmem)
     blocks_sum := hsum_drop }, by
    intro i
    have hlen : 0 < c.toComposition.length := c.toComposition.length_pos_of_pos hn
    have hi : (i : ℕ) < c.toComposition.length - 1 := by
      simpa [Composition.length] using i.isLt
    have hblk :
        ({ blocks := c.toComposition.blocks.dropLast
           blocks_pos := fun hmem ↦ c.toComposition.blocks_pos (List.mem_of_mem_dropLast hmem)
           blocks_sum := hsum_drop } : Composition (n - c.lastBlock hn)).blocksFun i =
          c.toComposition.blocksFun ⟨i, by omega⟩ := by
      rw [Composition.blocksFun, List.get_eq_getElem]
      simp [Composition.blocksFun]
    have hsz :
        ({ blocks := c.toComposition.blocks.dropLast
           blocks_pos := fun hmem ↦ c.toComposition.blocks_pos (List.mem_of_mem_dropLast hmem)
           blocks_sum := hsum_drop } : Composition (n - c.lastBlock hn)).sizeUpTo ((i : ℕ) + 1) =
          c.toComposition.sizeUpTo ((i : ℕ) + 1) := by
      simp [Composition.sizeUpTo, List.dropLast_eq_take, List.take_take,
        min_eq_left (by omega : (i : ℕ) + 1 ≤ c.toComposition.length - 1)]
    rw [hblk, hsz]
    exact c.isRotatingComposition ⟨i, by omega⟩⟩

/-- Append a final part of length `j` (`1 ≤ j ≤ endpointMaxLen k (m + j)`) to a
`RotatingComposition k m`. -/
def appendLast {k m j : ℕ} (c : RotatingComposition k m) (hj1 : 1 ≤ j)
    (hj2 : j ≤ endpointMaxLen k (m + j)) : RotatingComposition k (m + j) :=
  ⟨c.toComposition.append (Composition.single j hj1), by
    intro i
    have hi : (i : ℕ) ≤ c.toComposition.length := by
      have hilt : (i : ℕ) < c.toComposition.length + 1 := by
        simpa [Composition.length] using i.isLt
      omega
    rcases eq_or_lt_of_le hi with heq | hlt
    · have hieq : i = ⟨c.toComposition.length, by simp [Composition.length]⟩ := Fin.ext heq
      have hblk :
          (c.toComposition.append (Composition.single j hj1)).blocksFun i = j := by
        rw [hieq]
        simp [Composition.blocksFun]
      have hsz :
          (c.toComposition.append (Composition.single j hj1)).sizeUpTo ((i : ℕ) + 1) = m + j := by
        rw [heq]
        simpa [Composition.length] using
          (c.toComposition.append (Composition.single j hj1)).sizeUpTo_length
      rw [hblk, hsz]
      exact hj2
    · have hblk :
          (c.toComposition.append (Composition.single j hj1)).blocksFun i =
            c.toComposition.blocksFun ⟨i, hlt⟩ := by
        rw [Composition.blocksFun, List.get_eq_getElem]
        exact List.getElem_append_left (by simpa [Composition.length] using hlt)
      have hsz :
          (c.toComposition.append (Composition.single j hj1)).sizeUpTo ((i : ℕ) + 1) =
            c.toComposition.sizeUpTo ((i : ℕ) + 1) := by
        simp only [Composition.sizeUpTo, Composition.append_blocks]
        have hle_len : (i : ℕ) + 1 ≤ c.toComposition.blocks.length := by
          simpa [Composition.length] using (by omega : (i : ℕ) + 1 ≤ c.toComposition.length)
        rw [List.take_append_of_le_length hle_len]
      rw [hblk, hsz]
      exact c.isRotatingComposition ⟨i, hlt⟩⟩

/-- Appending a final part `j` yields `lastBlock = j`. -/
@[simp]
theorem lastBlock_appendLast {k m j : ℕ} (c : RotatingComposition k m) (hj1 : 1 ≤ j)
    (hj2 : j ≤ endpointMaxLen k (m + j)) :
    (c.appendLast hj1 hj2).lastBlock (by omega) = j := by
  dsimp [lastBlock, appendLast, toComposition]
  have heq :
      (⟨(c.1.append (Composition.single j hj1)).length - 1,
          Nat.sub_lt ((c.1.append (Composition.single j hj1)).length_pos_of_pos (by omega))
            Nat.zero_lt_one⟩ :
          Fin (c.1.append (Composition.single j hj1)).length) =
        ⟨c.1.length, by simp [Composition.length]⟩ := by
    ext
    dsimp
    rw [compAppend_length]
    omega
  rw [heq]
  exact compAppend_blocksFun_last c.1 hj1

/-- Dropping the final part after `appendLast` recovers `c` (up to `cast`). -/
theorem dropLast_appendLast {k m j : ℕ} (c : RotatingComposition k m) (hj1 : 1 ≤ j)
    (hj2 : j ≤ endpointMaxLen k (m + j)) :
    cast (by rw [lastBlock_appendLast]; omega)
      ((c.appendLast hj1 hj2).dropLast (by omega)) = c := by
  apply ext
  ext1
  rw [cast_toComposition_blocks]
  change (c.toComposition.blocks ++ [j]).dropLast = c.toComposition.blocks
  exact List.dropLast_concat

/-- Appending `c.lastBlock hn` back to `c.dropLast hn` recovers `c` (up to `cast`). -/
theorem appendLast_dropLast {k n : ℕ} (c : RotatingComposition k n) (hn : 1 ≤ n) :
    cast (Nat.sub_add_cancel (c.lastBlock_le hn))
      ((c.dropLast hn).appendLast (c.lastBlock_pos hn)
        (by rw [Nat.sub_add_cancel (c.lastBlock_le hn)]; exact c.lastBlock_le_endpointMaxLen hn)) =
      c := by
  apply ext
  ext1
  rw [cast_toComposition_blocks]
  change c.toComposition.blocks.dropLast ++ [c.lastBlock hn] = c.toComposition.blocks
  have hne : c.toComposition.blocks ≠ [] :=
    List.length_pos_iff.mp (c.toComposition.length_pos_of_pos hn)
  have hlast : c.lastBlock hn = c.toComposition.blocks.getLast hne := by
    rw [List.getLast_eq_getElem]
    rfl
  rw [hlast]
  exact List.dropLast_append_getLast hne

end RotatingComposition

private lemma rotatingComposition_cast_lastBlock {k n₁ n₂ : ℕ} (h : n₁ = n₂) (hm₁ : 1 ≤ n₁)
    (hm₂ : 1 ≤ n₂) (x : RotatingComposition k n₁) :
    (RotatingComposition.cast h x).lastBlock hm₂ = x.lastBlock hm₁ := by
  subst h
  rfl

private lemma rotatingComposition_cast_dropLast_heq {k n₁ n₂ : ℕ} (h : n₁ = n₂) (hm₁ : 1 ≤ n₁)
    (hm₂ : 1 ≤ n₂) (x : RotatingComposition k n₁) :
    (RotatingComposition.cast h x).dropLast hm₂ ≍ x.dropLast hm₁ := by
  subst h
  rfl

private lemma rotatingComposition_cast_heq {k n₁ n₂ : ℕ} (h : n₁ = n₂)
    (x : RotatingComposition k n₁) : RotatingComposition.cast h x ≍ x := by
  subst h
  rfl

/-- Last-tile decomposition equivalence for `k`-rotating compositions when `1 ≤ n`. -/
def rotatingCompositionStepEquiv {k n : ℕ} (hn : 1 ≤ n) :
    RotatingComposition k n ≃
      Σ j : {j : ℕ // 1 ≤ j ∧ j ≤ min n (endpointMaxLen k n)},
        RotatingComposition k (n - j.1) where
  toFun c :=
    ⟨⟨c.lastBlock hn, c.lastBlock_pos hn, c.lastBlock_le_min hn⟩, c.dropLast hn⟩
  invFun p :=
    RotatingComposition.cast (Nat.sub_add_cancel (p.1.2.2.trans (min_le_left _ _)))
      (p.2.appendLast p.1.2.1 (by
        rw [Nat.sub_add_cancel (p.1.2.2.trans (min_le_left _ _))]
        exact p.1.2.2.trans (min_le_right _ _)))
  left_inv c := c.appendLast_dropLast hn
  right_inv p := by
    rcases p with ⟨⟨j, hj1, hj2⟩, u⟩
    have hjn : j ≤ n := hj2.trans (min_le_left _ _)
    have hjmax : j ≤ endpointMaxLen k (n - j + j) := by
      rw [Nat.sub_add_cancel hjn]
      exact hj2.trans (min_le_right _ _)
    have hfst :
        (RotatingComposition.cast (Nat.sub_add_cancel hjn)
          (u.appendLast hj1 hjmax)).lastBlock hn = j := by
      rw [rotatingComposition_cast_lastBlock (Nat.sub_add_cancel hjn) (by omega) hn]
      exact u.lastBlock_appendLast hj1 hjmax
    refine Sigma.ext (Subtype.ext hfst) ?_
    refine (rotatingComposition_cast_dropLast_heq (Nat.sub_add_cancel hjn) (by omega) hn
      (u.appendLast hj1 hjmax)).trans ?_
    exact (rotatingComposition_cast_heq _ _).symm.trans
      (heq_of_eq (u.dropLast_appendLast hj1 hjmax))

/-- Definitional formula for `rotatingCompositionStepEquiv`. -/
theorem rotatingCompositionStepEquiv_def {k n : ℕ} (hn : 1 ≤ n) :
    rotatingCompositionStepEquiv (k := k) hn =
      { toFun := fun c ↦
          ⟨⟨c.lastBlock hn, c.lastBlock_pos hn, c.lastBlock_le_min hn⟩, c.dropLast hn⟩
        invFun := fun p ↦
          RotatingComposition.cast (Nat.sub_add_cancel (p.1.2.2.trans (min_le_left _ _)))
            (p.2.appendLast p.1.2.1 (by
              rw [Nat.sub_add_cancel (p.1.2.2.trans (min_le_left _ _))]
              exact p.1.2.2.trans (min_le_right _ _)))
        left_inv := (rotatingCompositionStepEquiv hn).left_inv
        right_inv := (rotatingCompositionStepEquiv hn).right_inv } := rfl

/-- First projection of `rotatingCompositionStepEquiv` extracts `c.lastBlock hn`. -/
@[grind =]
theorem rotatingCompositionStepEquiv_apply_fst_val {k n : ℕ} (hn : 1 ≤ n)
    (c : RotatingComposition k n) :
    (rotatingCompositionStepEquiv hn c).1.1 = c.lastBlock hn := rfl

/-- Second projection of `rotatingCompositionStepEquiv` extracts `c.dropLast hn`. -/
@[grind =]
theorem rotatingCompositionStepEquiv_apply_snd {k n : ℕ} (hn : 1 ≤ n)
    (c : RotatingComposition k n) :
    (rotatingCompositionStepEquiv hn c).2 = c.dropLast hn := rfl

/-- Inverse of `rotatingCompositionStepEquiv` appends a final part of length `j`. -/
@[grind =]
theorem rotatingCompositionStepEquiv_symm_apply {k n : ℕ} (hn : 1 ≤ n)
    (p : Σ j : {j : ℕ // 1 ≤ j ∧ j ≤ min n (endpointMaxLen k n)},
      RotatingComposition k (n - j.1)) :
    (rotatingCompositionStepEquiv hn).symm p =
      RotatingComposition.cast (Nat.sub_add_cancel (p.1.2.2.trans (min_le_left _ _)))
        (p.2.appendLast p.1.2.1 (by
          rw [Nat.sub_add_cancel (p.1.2.2.trans (min_le_left _ _))]
          exact p.1.2.2.trans (min_le_right _ _))) := rfl

namespace RMTiling

/-- Transport an `RMTiling` along an equality of board lengths. -/
def cast {k m n : ℕ} (h : m = n) : RMTiling k m ≃ RMTiling k n :=
  Equiv.cast (congrArg (RMTiling k) h)

/-- Casting an `RMTiling` along `rfl` is the identity. -/
@[simp]
theorem cast_rfl {k n : ℕ} (t : RMTiling k n) :
    cast (k := k) rfl t = t :=
  rfl

/-- Successive casts of an `RMTiling` compose along `Eq.trans`. -/
@[simp]
theorem cast_cast {k a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (t : RMTiling k a) :
    cast h₂ (cast h₁ t) = cast (h₁.trans h₂) t := by
  subst h₁
  subst h₂
  rfl

/-- The inverse of `RMTiling.cast h` is `RMTiling.cast h.symm`. -/
@[simp]
theorem cast_symm {k m n : ℕ} (h : m = n) :
    (cast (k := k) h).symm = cast h.symm := by
  subst h
  rfl

/-- Length of the final tile of a nonempty `RMTiling k n` (`1 ≤ n`). -/
def lastLen {k n : ℕ} (t : RMTiling k n) (hn : 1 ≤ n) : ℕ :=
  (rmTilingEquivRotatingComposition k n t).lastBlock hn

/-- `t.lastLen hn` equals the length of the final block in `t.toCompositionAsSet`. -/
theorem lastLen_eq_blocksFun {k n : ℕ} (t : RMTiling k n) (hn : 1 ≤ n) :
    t.lastLen hn =
      t.toCompositionAsSet.blocksFun ⟨t.toCompositionAsSet.length - 1,
        Nat.sub_lt (by
          rw [← t.toCompositionAsSet.toComposition_length]
          exact t.toCompositionAsSet.toComposition.length_pos_of_pos hn)
          Nat.zero_lt_one⟩ := by
  dsimp [lastLen, RotatingComposition.lastBlock, RotatingComposition.toComposition]
  rw [compositionAsSet_blocksFun_eq]
  congr 1
  ext
  simp

/-- The final tile length of a nonempty `RMTiling k n` is at least `1`. -/
theorem lastLen_pos {k n : ℕ} (t : RMTiling k n) (hn : 1 ≤ n) : 1 ≤ t.lastLen hn :=
  (rmTilingEquivRotatingComposition k n t).lastBlock_pos hn

/-- The final tile length of a nonempty `RMTiling k n` is at most `n`. -/
theorem lastLen_le {k n : ℕ} (t : RMTiling k n) (hn : 1 ≤ n) : t.lastLen hn ≤ n :=
  (rmTilingEquivRotatingComposition k n t).lastBlock_le hn

/-- The final tile length of an `RMTiling k n` is at most `endpointMaxLen k n`. -/
theorem lastLen_le_endpointMaxLen {k n : ℕ} (t : RMTiling k n) (hn : 1 ≤ n) :
    t.lastLen hn ≤ endpointMaxLen k n :=
  (rmTilingEquivRotatingComposition k n t).lastBlock_le_endpointMaxLen hn

/-- Combined upper bound `t.lastLen hn ≤ min n (endpointMaxLen k n)`. -/
theorem lastLen_le_min {k n : ℕ} (t : RMTiling k n) (hn : 1 ≤ n) :
    t.lastLen hn ≤ min n (endpointMaxLen k n) :=
  le_min (t.lastLen_le hn) (t.lastLen_le_endpointMaxLen hn)

/-- Casting an `RMTiling` preserves `lastLen`. -/
theorem lastLen_cast {k m n : ℕ} (h : m = n) (t : RMTiling k m) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (cast h t).lastLen hn = t.lastLen hm := by
  subst h
  rfl

/-- Remove the final tile of an `RMTiling k n` (`1 ≤ n`), yielding an `RMTiling` of length
`n - t.lastLen hn`. -/
def dropLast {k n : ℕ} (t : RMTiling k n) (hn : 1 ≤ n) :
    RMTiling k (n - t.lastLen hn) :=
  (rmTilingEquivRotatingComposition k (n - t.lastLen hn)).symm
    ((rmTilingEquivRotatingComposition k n t).dropLast hn)

/-- Append a final tile of length `j` (`1 ≤ j ≤ endpointMaxLen k (m + j)`) to an `RMTiling k m`. -/
def appendLast {k m j : ℕ} (t : RMTiling k m) (hj1 : 1 ≤ j)
    (hj2 : j ≤ endpointMaxLen k (m + j)) : RMTiling k (m + j) :=
  (rmTilingEquivRotatingComposition k (m + j)).symm
    ((rmTilingEquivRotatingComposition k m t).appendLast hj1 hj2)

/-- Appending a final tile of length `j` yields `lastLen = j`. -/
@[simp]
theorem lastLen_appendLast {k m j : ℕ} (t : RMTiling k m) (hj1 : 1 ≤ j)
    (hj2 : j ≤ endpointMaxLen k (m + j)) :
    (t.appendLast hj1 hj2).lastLen (by omega) = j := by
  dsimp [lastLen, appendLast]
  rw [(rmTilingEquivRotatingComposition k (m + j)).apply_symm_apply]
  exact RotatingComposition.lastBlock_appendLast _ hj1 hj2

private lemma equiv_cast {k n₁ n₂ : ℕ} (h : n₁ = n₂) (x : RMTiling k n₁) :
    rmTilingEquivRotatingComposition k n₂ (cast h x) =
      RotatingComposition.cast h (rmTilingEquivRotatingComposition k n₁ x) := by
  subst h
  rfl

/-- Dropping the final tile after `appendLast` recovers `t` (up to `cast`). -/
theorem dropLast_appendLast {k m j : ℕ} (t : RMTiling k m) (hj1 : 1 ≤ j)
    (hj2 : j ≤ endpointMaxLen k (m + j)) :
    cast (by rw [lastLen_appendLast]; omega)
      ((t.appendLast hj1 hj2).dropLast (by omega)) = t := by
  apply (rmTilingEquivRotatingComposition k m).injective
  rw [equiv_cast]
  apply RotatingComposition.ext
  ext1
  rw [RotatingComposition.cast_toComposition_blocks]
  have hdrop :
      (rmTilingEquivRotatingComposition k _ ((t.appendLast hj1 hj2).dropLast (by omega))) =
        (rmTilingEquivRotatingComposition k (m + j) (t.appendLast hj1 hj2)).dropLast
          (by omega) :=
    Equiv.apply_symm_apply _ _
  have happ :
      rmTilingEquivRotatingComposition k (m + j) (t.appendLast hj1 hj2) =
        (rmTilingEquivRotatingComposition k m t).appendLast hj1 hj2 :=
    Equiv.apply_symm_apply _ _
  change (rmTilingEquivRotatingComposition k _
      ((t.appendLast hj1 hj2).dropLast (by omega))).toComposition.blocks = _
  rw [hdrop]
  change (rmTilingEquivRotatingComposition k (m + j)
      (t.appendLast hj1 hj2)).toComposition.blocks.dropLast = _
  rw [happ]
  exact List.dropLast_concat

/-- Appending `t.lastLen hn` back to `t.dropLast hn` recovers `t` (up to `cast`). -/
theorem appendLast_dropLast {k n : ℕ} (t : RMTiling k n) (hn : 1 ≤ n) :
    cast (Nat.sub_add_cancel (t.lastLen_le hn))
      ((t.dropLast hn).appendLast (t.lastLen_pos hn)
        (by rw [Nat.sub_add_cancel (t.lastLen_le hn)]; exact t.lastLen_le_endpointMaxLen hn)) =
      t := by
  apply (rmTilingEquivRotatingComposition k n).injective
  rw [equiv_cast]
  apply RotatingComposition.ext
  ext1
  rw [RotatingComposition.cast_toComposition_blocks]
  have happ :
      rmTilingEquivRotatingComposition k (n - t.lastLen hn + t.lastLen hn)
          ((t.dropLast hn).appendLast (t.lastLen_pos hn)
            (by
              rw [Nat.sub_add_cancel (t.lastLen_le hn)]
              exact t.lastLen_le_endpointMaxLen hn)) =
        (rmTilingEquivRotatingComposition k (n - t.lastLen hn) (t.dropLast hn)).appendLast
          (t.lastLen_pos hn)
          (by
            rw [Nat.sub_add_cancel (t.lastLen_le hn)]
            exact t.lastLen_le_endpointMaxLen hn) :=
    Equiv.apply_symm_apply _ _
  have hdrop :
      rmTilingEquivRotatingComposition k (n - t.lastLen hn) (t.dropLast hn) =
        (rmTilingEquivRotatingComposition k n t).dropLast hn :=
    Equiv.apply_symm_apply _ _
  change (rmTilingEquivRotatingComposition k _ _).toComposition.blocks = _
  rw [happ]
  change (rmTilingEquivRotatingComposition k _ (t.dropLast hn)).toComposition.blocks ++
      [t.lastLen hn] = _
  rw [hdrop]
  change (rmTilingEquivRotatingComposition k n t).toComposition.blocks.dropLast ++
      [t.lastLen hn] = _
  have hne : (rmTilingEquivRotatingComposition k n t).toComposition.blocks ≠ [] :=
    List.length_pos_iff.mp
      ((rmTilingEquivRotatingComposition k n t).toComposition.length_pos_of_pos hn)
  have hlast :
      t.lastLen hn =
        (rmTilingEquivRotatingComposition k n t).toComposition.blocks.getLast hne := by
    rw [List.getLast_eq_getElem]
    rfl
  rw [hlast]
  exact List.dropLast_append_getLast hne

end RMTiling

/-- Last-tile decomposition equivalence for `RMTiling k n` when `1 ≤ n`. -/
def rmTilingStepEquiv {k n : ℕ} (hn : 1 ≤ n) :
    RMTiling k n ≃
      Σ j : {j : ℕ // 1 ≤ j ∧ j ≤ min n (endpointMaxLen k n)},
        RMTiling k (n - j.1) :=
  (rmTilingEquivRotatingComposition k n).trans
    ((rotatingCompositionStepEquiv hn).trans
      (Equiv.sigmaCongrRight fun j ↦
        (rmTilingEquivRotatingComposition k (n - j.1)).symm))

/-- Definitional formula for `rmTilingStepEquiv`. -/
theorem rmTilingStepEquiv_def {k n : ℕ} (hn : 1 ≤ n) :
    rmTilingStepEquiv (k := k) hn =
      (rmTilingEquivRotatingComposition k n).trans
        ((rotatingCompositionStepEquiv hn).trans
          (Equiv.sigmaCongrRight fun j ↦
            (rmTilingEquivRotatingComposition k (n - j.1)).symm)) :=
  rfl

/-- First projection of `rmTilingStepEquiv` extracts the final tile length `t.lastLen hn`. -/
@[grind =]
theorem rmTilingStepEquiv_apply_fst_val {k n : ℕ} (hn : 1 ≤ n) (t : RMTiling k n) :
    (rmTilingStepEquiv hn t).1.1 = t.lastLen hn :=
  rfl

/-- Second projection of `rmTilingStepEquiv` extracts the remaining tiling `t.dropLast hn`. -/
@[grind =]
theorem rmTilingStepEquiv_apply_snd {k n : ℕ} (hn : 1 ≤ n) (t : RMTiling k n) :
    (rmTilingStepEquiv hn t).2 = t.dropLast hn :=
  rfl

/-- Inverse of `rmTilingStepEquiv` appends a final tile of length `j` to the prefix tiling. -/
@[grind =]
theorem rmTilingStepEquiv_symm_apply {k n : ℕ} (hn : 1 ≤ n)
    (p : Σ j : {j : ℕ // 1 ≤ j ∧ j ≤ min n (endpointMaxLen k n)}, RMTiling k (n - j.1)) :
    (rmTilingStepEquiv hn).symm p =
      RMTiling.cast (Nat.sub_add_cancel (p.1.2.2.trans (min_le_left _ _)))
        (p.2.appendLast p.1.2.1 (by
          rw [Nat.sub_add_cancel (p.1.2.2.trans (min_le_left _ _))]
          exact p.1.2.2.trans (min_le_right _ _))) := by
  rcases p with ⟨⟨j, hj1, hj2⟩, u⟩
  apply (rmTilingEquivRotatingComposition k n).injective
  rw [RMTiling.equiv_cast]
  simp only [rmTilingStepEquiv, rotatingCompositionStepEquiv, RMTiling.appendLast,
    Equiv.symm_trans_apply, Equiv.sigmaCongrRight_symm, Equiv.symm_symm,
    Equiv.apply_symm_apply, Equiv.coe_fn_symm_mk]
  rfl

end StepDecomposition

/-! ### Tiling and Composition Enumeration Theorems -/

section Enumeration

/-- The number of RM-tilings of length `n` and period `k` equals `shiftedRMFib k n`. -/
theorem card_rmTiling (k n : ℕ) :
    Fintype.card (RMTiling k n) = shiftedRMFib k n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Fintype.card_unique, shiftedRMFib_zero]
    · let f : {j : ℕ // 1 ≤ j ∧ j ≤ min n (endpointMaxLen k n)} ≃
          ↥(Finset.Icc 1 (min n (endpointMaxLen k n))) :=
        Equiv.subtypeEquivRight fun j ↦ (Finset.mem_Icc (a := 1)).symm
      let e :
          RMTiling k n ≃
            Σ j : ↥(Finset.Icc 1 (min n (endpointMaxLen k n))), RMTiling k (n - j.1) :=
        (rmTilingStepEquiv (k := k) hn).trans
          (Equiv.sigmaCongr f fun j ↦ RMTiling.cast (congrArg (fun m ↦ n - m) rfl))
      rw [Fintype.card_congr e, Fintype.card_sigma]
      have hsum :
          ∑ j : ↥(Finset.Icc 1 (min n (endpointMaxLen k n))),
              Fintype.card (RMTiling k (n - j.1)) =
            ∑ j ∈ Finset.Icc 1 (min n (endpointMaxLen k n)), shiftedRMFib k (n - j) := by
        rw [← Finset.sum_attach (Finset.Icc 1 (min n (endpointMaxLen k n)))
          (fun j ↦ shiftedRMFib k (n - j))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj1 : 1 ≤ j.1 := (Finset.mem_Icc.mp j.2).1
        exact ih (n - j.1) (by omega)
      rw [hsum, ← shiftedRMFib_eq_sum_Icc_min k hn]

/-- The number of RM-tilings of length `n` and period `k` equals `rotatingMemoryFib k (n + 1)`. -/
theorem card_rmTiling_eq_rotatingMemoryFib (k n : ℕ) :
    Fintype.card (RMTiling k n) = rotatingMemoryFib k (n + 1) := by
  rw [card_rmTiling, shiftedRMFib_eq]

/-- For period `k = 1`, RM-tilings of length `n` are in explicit bijection with compositions of
`n` into parts of length `1` or `2` (monominoes and dominoes). -/
def rmTilingOneEquivDomino (n : ℕ) :
    RMTiling 1 n ≃ {c : Composition n // ∀ x ∈ c.blocks, x ≤ 2} :=
  (rmTilingEquivRotatingComposition 1 n).trans
    (Equiv.subtypeEquivRight (isRotatingComposition_one_iff n))

/-- Forward map of `rmTilingOneEquivDomino` extracts `t.toCompositionAsSet.toComposition`. -/
@[simp]
theorem rmTilingOneEquivDomino_apply_coe (n : ℕ) (t : RMTiling 1 n) :
    (rmTilingOneEquivDomino n t : Composition n) = t.toCompositionAsSet.toComposition :=
  rfl

/-- Inverse map of `rmTilingOneEquivDomino` converts a domino composition back into
`CompositionAsSet n`. -/
@[simp]
theorem rmTilingOneEquivDomino_symm_apply_coe (n : ℕ)
    (c : {c : Composition n // ∀ x ∈ c.blocks, x ≤ 2}) :
    ((rmTilingOneEquivDomino n).symm c).toCompositionAsSet = c.1.toCompositionAsSet :=
  rfl

/-- Classical `k = 1` specialization: the number of monomino--domino tilings of length `n` is
`Nat.fib (n + 1)`. -/
theorem card_rmTiling_one (n : ℕ) :
    Fintype.card (RMTiling 1 n) = Nat.fib (n + 1) := by
  rw [card_rmTiling_eq_rotatingMemoryFib, rotatingMemoryFib_one_eq_fib]

/-- Classical `k = 1` composition form: the number of compositions of `n` into parts at most `2`
is `Nat.fib (n + 1)`. -/
theorem card_dominoComposition (n : ℕ) :
    Fintype.card {c : Composition n // ∀ x ∈ c.blocks, x ≤ 2} = Nat.fib (n + 1) := by
  rw [← Fintype.card_congr (rmTilingOneEquivDomino n), card_rmTiling_one]

/-- The number of `k`-rotating compositions of `n` equals `shiftedRMFib k n`. -/
theorem card_rotatingComposition_eq_shiftedRMFib (k n : ℕ) :
    Fintype.card (RotatingComposition k n) = shiftedRMFib k n := by
  rw [← Fintype.card_congr (rmTilingEquivRotatingComposition k n), card_rmTiling]

/-- The number of `k`-rotating compositions of `n` equals `rotatingMemoryFib k (n + 1)`. -/
theorem card_rotatingComposition (k n : ℕ) :
    Fintype.card (RotatingComposition k n) = rotatingMemoryFib k (n + 1) := by
  rw [card_rotatingComposition_eq_shiftedRMFib, shiftedRMFib_eq]

end Enumeration

end Papers.arxiv_2609_12569.RotatingMemoryFib
