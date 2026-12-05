module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azem Adibelli and István Tomon, "Ramsey
   theory of low-degree semialgebraic relations", arXiv:2602.18316 (v1),
   https://arxiv.org/abs/2602.18316v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Computability.Primrec.KalmarElementary
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Semialgebraic and Quasi-Algebraic Hypergraphs, Ordered Tuples, and Base-`2` Towers

This module develops the foundational definitions, tuple combinatorics, base-`2` tower bounds,
semialgebraic and quasi-algebraic hypergraph classes, `D`-dependent tuple functions, intended-domain
geometric hypergraph examples, and degree-vs-uniformity counterexamples for the Lean 4
formalization of Azem Adibelli and István Tomon, *Ramsey theory of low-degree semialgebraic
relations* (`arXiv:2602.18316v1`), under standard Lean axioms.

## Main declarations

- **Base-`2` tower function and quantitative absorption**:
  - `towerNat`, `towerNat_def`, `towerNat_zero`, `towerNat_one`, `towerNat_succ_of_pos`,
    `towerNat_two`, `towerNat_towerNat`, `towerNat_pos_of_two_le`, `le_towerNat_self`,
    `towerNat_mono_right`, `towerNat_strictMono_right`, `towerNat_mono_left`, `mul_towerNat_le`,
    `towerNat_pow_le`, `exists_mul_le_two_pow`, `exists_pow_le_two_pow`.
- **Ordered tuples (`Fin k ↪o A`)**:
  - `subTuple`, `subTuple_def`, `subTuple_apply`, `subTuple_refl`, `subTuple_subTuple`,
    `finsetSubtypeEmb`, `restrictTupleFun`, `appendOrderEmb`, `consOrderEmb`, `snocOrderEmb`,
    `takeOrderEmb`, `dropOrderEmb`, `finsetCardEquivOrderEmb`.
- **Hypergraph cliques, homogeneity, and isomorphism invariance**:
  - `IsClique`, `IsClique.subset`, `isClique_of_card_lt`, `IsHomogeneous`,
    `IsHomogeneous.subset`, `isHomogeneous_of_card_le_one`, `Iso.isClique_map_iff`,
    `Iso.isStrongIndep_map_iff`, `Iso.isHomogeneous_map_iff`.
- **Semialgebraic and quasi-algebraic hypergraphs**:
  - `evalTuplePoly`, `semialgebraicHypergraph`, `IsSemialgebraicOfComplexity`,
    `IsSemialgebraicOfComplexity.of_embedding`, `Iso.isSemialgebraicOfComplexity_iff`,
    `IsDDependent`, `quasiAlgebraicHypergraph`, `IsQuasiAlgebraic`, `IsQuasiAlgebraic.of_model`,
    `Iso.isQuasiAlgebraic_iff`, `isDDependent_evalTuplePoly_of_totalDegree_le`,
    `IsSemialgebraicOfComplexity.isQuasiAlgebraic`,
    `IsSemialgebraicOfComplexity.isQuasiAlgebraic_min`.
- **Counterexamples for `r < D` and intended-domain geometric examples**:
  - `not_isDDependent_const_one_of_lt`, `exists_semialgebraic_not_isQuasiAlgebraic_of_lt`,
    `monotoneSeqGraph`, `isSemialgebraicOfComplexity_monotoneSeqGraph`, `planarOrient2D`,
    `cupHypergraph`, `isSemialgebraicOfComplexity_cupHypergraph`.

## Source correspondence

- `semialgebraic.tex`:
  - Section 1 (lines 74–76): geometric examples `G_mon` (`monotoneSeqGraph`,
    `isSemialgebraicOfComplexity_monotoneSeqGraph`) and `H_cup` (`cupHypergraph`,
    `isSemialgebraicOfComplexity_cupHypergraph`).
  - Section 2 (line 101): tower function `\mathrm{tw}_k(x)` and composition identity
    `\mathrm{tw}_k(\mathrm{tw}_\ell(x)) = \mathrm{tw}_{k+\ell-1}(x)` (`towerNat`,
    `towerNat_towerNat`).
  - Section 2 (lines 103–107): ordered `k`-tuples `A^{(k)}`, subtuple projections `a_I`, and tuple
    concatenation `(a, b)` (`subTuple`, `appendOrderEmb`, `consOrderEmb`, `snocOrderEmb`,
    `takeOrderEmb`, `dropOrderEmb`, `finsetCardEquivOrderEmb`).
  - Section 2.1, Definition 1 (lines 112–116): semialgebraic hypergraphs of description complexity
    `(d, D, m)` (`evalTuplePoly`, `semialgebraicHypergraph`, `IsSemialgebraicOfComplexity`).
  - Section 5.3 (`\label{sect:maintheorem}`, lines 546–575): `D`-dependent functions
    (`IsDDependent`), polynomial restriction (`isDDependent_evalTuplePoly_of_totalDegree_le`),
    and quasi-algebraic hypergraphs of complexity `(D, m)` (`quasiAlgebraicHypergraph`,
    `IsQuasiAlgebraic`, `IsSemialgebraicOfComplexity.isQuasiAlgebraic`,
    `IsSemialgebraicOfComplexity.isQuasiAlgebraic_min`).

## Formalization Notes

- In `arXiv:2602.18316v1`, Section 5.3 (lines 553–575), the claim that every polynomial
  `f : (ℝ^d)^r → ℝ` of total degree at most `D` restricts to a `D`-dependent function on `V^{(r)}`
  (and hence every `r`-uniform semialgebraic hypergraph of complexity `(d, D, m)` is
  quasi-algebraic of complexity `(D, m)`) implicitly uses `D ≤ r` when extending the active-variable
  set of a monomial to a `D`-element subset `I ∈ [r]^{(D)}`. When `r < D`, `Fin D ↪o Fin r` is
  empty, so every `D`-dependent function is identically `0`:
  `not_isDDependent_const_one_of_lt` refutes the claim at `(d, r, D) = (1, 2, 3)` on `2` points in
  `ℝ^1`, and `exists_semialgebraic_not_isQuasiAlgebraic_of_lt` exhibits a `1`-edge `2`-uniform
  semialgebraic hypergraph of complexity `(1, 3, 1)` on `3` points in `ℝ^1` that is not
  quasi-algebraic of complexity `(3, 1)`. The sharp repaired inclusion holds under `D ≤ r`
  (`IsSemialgebraicOfComplexity.isQuasiAlgebraic`) and unconditionally at complexity `(min D r, m)`
  (`IsSemialgebraicOfComplexity.isQuasiAlgebraic_min`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2602_18316

/-! ### Base-`2` tower function and quantitative absorption -/

section Tower

/-- The `1`-indexed base-`2` tower function `towerNat k x`, satisfying `towerNat 1 x = x` and
`towerNat (k + 1) x = 2 ^ towerNat k x` for `1 ≤ k` (with `towerNat 0 x = x`). -/
def towerNat (k x : ℕ) : ℕ := Nat.iterExpTwo (k - 1) x

/-- Definitional unfolding of `towerNat` in terms of `Nat.iterExpTwo`. -/
theorem towerNat_def (k x : ℕ) : towerNat k x = Nat.iterExpTwo (k - 1) x := by rfl

/-- At height `0`, `towerNat 0 x` evaluates to `x`. -/
@[simp, grind =]
theorem towerNat_zero (x : ℕ) : towerNat 0 x = x := by simp [towerNat_def]

/-- At height `1`, `towerNat 1 x` evaluates to `x`. -/
@[simp, grind =]
theorem towerNat_one (x : ℕ) : towerNat 1 x = x := by simp [towerNat_def]

/-- For `1 ≤ k`, `towerNat (k + 1) x = 2 ^ towerNat k x`. -/
theorem towerNat_succ_of_pos {k : ℕ} (hk : 1 ≤ k) (x : ℕ) :
    towerNat (k + 1) x = 2 ^ towerNat k x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [towerNat_def]

/-- At height `2`, `towerNat 2 x = 2 ^ x`. -/
@[simp]
theorem towerNat_two (x : ℕ) : towerNat 2 x = 2 ^ x := by
  simpa using towerNat_succ_of_pos (le_refl 1) x

/-- Tower composition identity: for `1 ≤ k` and `1 ≤ l`,
`towerNat k (towerNat l x) = towerNat (k + l - 1) x`. -/
theorem towerNat_towerNat {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (x : ℕ) :
    towerNat k (towerNat l x) = towerNat (k + l - 1) x := by
  rw [towerNat_def, towerNat_def, ← Nat.iterExpTwo_add, towerNat_def]
  congr 1
  omega

/-- For `2 ≤ k`, `towerNat k x` is always positive (`1 ≤ towerNat k x`). -/
theorem towerNat_pos_of_two_le {k : ℕ} (hk : 2 ≤ k) (x : ℕ) : 1 ≤ towerNat k x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hm1 : 1 ≤ m + 1 := by omega
  rw [show m + 2 = (m + 1) + 1 by omega, towerNat_succ_of_pos hm1 x]
  exact Nat.one_le_two_pow

private lemma le_iterExpTwo_self (d x : ℕ) : x ≤ Nat.iterExpTwo d x := by
  induction d with
  | zero => simp
  | succ d ih => exact ih.trans (Nat.lt_iterExpTwo_succ_self d x).le

/-- Every input `x` is bounded above by `towerNat k x`. -/
theorem le_towerNat_self (k x : ℕ) : x ≤ towerNat k x :=
  le_iterExpTwo_self (k - 1) x

/-- Monotonicity of `towerNat k` in its second argument. -/
theorem towerNat_mono_right {k x y : ℕ} (hxy : x ≤ y) : towerNat k x ≤ towerNat k y := by
  rw [towerNat_def, towerNat_def]
  exact Nat.monotone_iterExpTwo (k - 1) hxy

/-- Strict monotonicity of `towerNat k` in its second argument. -/
theorem towerNat_strictMono_right {k x y : ℕ} (hxy : x < y) : towerNat k x < towerNat k y := by
  rw [towerNat_def, towerNat_def]
  exact Nat.strictMono_iterExpTwo (k - 1) hxy

private lemma iterExpTwo_mono_left {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (x : ℕ) :
    Nat.iterExpTwo d₁ x ≤ Nat.iterExpTwo d₂ x := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction c with
  | zero => simp
  | succ c ih =>
    rw [← Nat.add_assoc]
    exact ih.trans (Nat.lt_iterExpTwo_succ_self (d₁ + c) x).le

/-- Monotonicity of `towerNat` in its height parameter `k`. -/
theorem towerNat_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x : ℕ) :
    towerNat k₁ x ≤ towerNat k₂ x := by
  rw [towerNat_def, towerNat_def]
  exact iterExpTwo_mono_left (by omega) x

private lemma add_two_pow_le_two_pow_add (C a : ℕ) : C + 2 ^ a ≤ 2 ^ (C + a) := by
  induction C with
  | zero => simp
  | succ C ih =>
    have hpos : 1 ≤ 2 ^ (C + a) := Nat.one_le_two_pow
    calc
      C + 1 + 2 ^ a = (C + 2 ^ a) + 1 := by omega
      _ ≤ 2 ^ (C + a) + 2 ^ (C + a) := Nat.add_le_add ih hpos
      _ = 2 ^ (C + 1 + a) := by rw [Nat.succ_add, pow_succ']; omega

private lemma add_towerNat_le_mul {l C x : ℕ} (hl : 1 ≤ l) (hx : 1 ≤ x) :
    C + towerNat l x ≤ towerNat l ((C + 1) * x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  clear hl
  induction m with
  | zero =>
    simp only [Nat.zero_add, towerNat_one]
    calc
      C + x ≤ C * x + x := Nat.add_le_add_right (Nat.le_mul_of_pos_right C hx) x
      _ = (C + 1) * x := (Nat.succ_mul C x).symm
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [towerNat_succ_of_pos hm1 x, towerNat_succ_of_pos hm1 ((C + 1) * x)]
    exact (add_two_pow_le_two_pow_add C (towerNat (m + 1) x)).trans
      (Nat.pow_le_pow_right (by omega) ih)

/-- Multiplicative factor absorption into the argument of a tower of height at least `2`: for
`2 ≤ k` and `1 ≤ x`, `C * towerNat k x ≤ towerNat k ((C + 1) * x)`. -/
theorem mul_towerNat_le {k C x : ℕ} (hk : 2 ≤ k) (hx : 1 ≤ x) :
    C * towerNat k x ≤ towerNat k ((C + 1) * x) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hl1 : 1 ≤ l + 1 := by omega
  rw [show l + 2 = (l + 1) + 1 by omega, towerNat_succ_of_pos hl1 x,
    towerNat_succ_of_pos hl1 ((C + 1) * x)]
  calc
    C * 2 ^ towerNat (l + 1) x ≤ 2 ^ C * 2 ^ towerNat (l + 1) x :=
      Nat.mul_le_mul_right _ C.lt_two_pow_self.le
    _ = 2 ^ (C + towerNat (l + 1) x) := (pow_add 2 C _).symm
    _ ≤ 2 ^ towerNat (l + 1) ((C + 1) * x) :=
      Nat.pow_le_pow_right (by omega) (add_towerNat_le_mul hl1 hx)

private lemma mul_two_pow_le_two_pow_mul {d x : ℕ} (hd : 1 ≤ d) (hx : 1 ≤ x) :
    d * 2 ^ x ≤ 2 ^ (d * x) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction c with
  | zero => simp
  | succ c ih =>
    have hx2 : 2 ≤ 2 ^ x := Nat.pow_le_pow_right (n := 2) (i := 1) (by omega) hx
    have hcx2 : 2 ≤ 2 ^ ((c + 1) * x) :=
      Nat.pow_le_pow_right (n := 2) (i := 1) (by omega)
        (hx.trans (Nat.le_mul_of_pos_left x (by omega)))
    calc
      (c + 1 + 1) * 2 ^ x = (c + 1) * 2 ^ x + 2 ^ x := Nat.succ_mul (c + 1) (2 ^ x)
      _ ≤ 2 ^ ((c + 1) * x) + 2 ^ x := Nat.add_le_add_right ih (2 ^ x)
      _ ≤ 2 ^ ((c + 1) * x) * 2 ^ x := by nlinarith
      _ = 2 ^ ((c + 1 + 1) * x) := by rw [← pow_add, ← Nat.succ_mul]

private lemma mul_towerNat_le_self {l d x : ℕ} (hl : 1 ≤ l) (hd : 1 ≤ d) (hx : 1 ≤ x) :
    d * towerNat l x ≤ towerNat l (d * x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  clear hl
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    rw [towerNat_succ_of_pos hm1 x, towerNat_succ_of_pos hm1 (d * x)]
    have hpos : 1 ≤ towerNat (m + 1) x := hx.trans (le_towerNat_self (m + 1) x)
    exact (mul_two_pow_le_two_pow_mul hd hpos).trans (Nat.pow_le_pow_right (by omega) ih)

/-- Power absorption into the argument of a tower of height at least `2`: for `2 ≤ k`, `1 ≤ d`,
and `1 ≤ x`, `(towerNat k x) ^ d ≤ towerNat k (d * x)`. -/
theorem towerNat_pow_le {k d x : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (hx : 1 ≤ x) :
    towerNat k x ^ d ≤ towerNat k (d * x) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hl1 : 1 ≤ l + 1 := by omega
  rw [show l + 2 = (l + 1) + 1 by omega, towerNat_succ_of_pos hl1 x,
    towerNat_succ_of_pos hl1 (d * x), ← pow_mul, mul_comm (towerNat (l + 1) x) d]
  exact Nat.pow_le_pow_right (by omega) (mul_towerNat_le_self hl1 hd hx)

private lemma two_mul_le_two_pow {k : ℕ} (hk : 1 ≤ k) : 2 * k ≤ 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : 2 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (n := 2) (i := 1) (by omega) (by omega)
    calc
      2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by omega
      _ ≤ 2 ^ (m + 1) + 2 ^ (m + 1) := Nat.add_le_add ih hpow
      _ = 2 ^ (m + 1 + 1) := by rw [pow_succ']; omega

/-- Linear-into-exponential absorption: for every constant `C : ℕ`, there exists `n₀ : ℕ` such
that `C * n ≤ 2 ^ n` for all `n ≥ n₀`. -/
theorem exists_mul_le_two_pow (C : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, C * n ≤ 2 ^ n := by
  refine ⟨2 * C + 1, fun n hn ↦ ?_⟩
  set k := n - C
  have hnk : n = C + k := by omega
  have hk1 : 1 ≤ k := by omega
  have hCk : C + k ≤ 2 * k := by omega
  rw [hnk, pow_add]
  exact Nat.mul_le_mul C.lt_two_pow_self.le (hCk.trans (two_mul_le_two_pow hk1))

private lemma exists_pow_le_two_pow_aux (d : ℕ) :
    ∀ C : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, C * n ^ d ≤ 2 ^ n := by
  induction d with
  | zero =>
    intro C
    exact ⟨C, fun n hn ↦ by simpa using hn.trans n.lt_two_pow_self.le⟩
  | succ d ih =>
    intro C
    obtain ⟨M₁, hM₁⟩ := ih (C * 3 ^ d)
    obtain ⟨M₂, hM₂⟩ := exists_mul_le_two_pow 3
    refine ⟨2 * max M₁ (max M₂ 1), fun n hn ↦ ?_⟩
    set m := n / 2
    set k := n - m
    have hm_ge : max M₁ (max M₂ 1) ≤ m := by omega
    have hm1 : M₁ ≤ m := (le_max_left _ _).trans hm_ge
    have hm_pos : 1 ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm_ge
    have hk2 : M₂ ≤ k :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans hm_ge).trans (by omega)
    have hn3m : n ≤ 3 * m := by omega
    have hn3k : n ≤ 3 * k := by omega
    have hmk : m + k = n := by omega
    have hleft : C * n ^ d ≤ 2 ^ m := by
      calc
        C * n ^ d ≤ C * (3 * m) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hn3m d)
        _ = C * 3 ^ d * m ^ d := by rw [mul_pow, mul_assoc]
        _ ≤ 2 ^ m := hM₁ m hm1
    have hright : n ≤ 2 ^ k := hn3k.trans (hM₂ k hk2)
    calc
      C * n ^ (d + 1) = (C * n ^ d) * n := by rw [pow_succ, mul_assoc]
      _ ≤ 2 ^ m * 2 ^ k := Nat.mul_le_mul hleft hright
      _ = 2 ^ n := by rw [← pow_add, hmk]

/-- Polynomial-into-exponential absorption: for all `C, d : ℕ`, there exists `n₀ : ℕ` such that
`C * n ^ d ≤ 2 ^ n` for all `n ≥ n₀`. -/
theorem exists_pow_le_two_pow (C d : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, C * n ^ d ≤ 2 ^ n :=
  exists_pow_le_two_pow_aux d C

end Tower

/-! ### Ordered tuples (`Fin k ↪o A`) -/

section OrderedTuples

/-- Extract the ordered `d`-subtuple `a_I` of `a : Fin k ↪o A` indexed by `I : Fin d ↪o Fin k`. -/
def subTuple {A : Type*} [LinearOrder A] {k d : ℕ} (a : Fin k ↪o A) (I : Fin d ↪o Fin k) :
    Fin d ↪o A :=
  I.trans a

/-- Definitional unfolding of `subTuple`. -/
theorem subTuple_def {A : Type*} [LinearOrder A] {k d : ℕ} (a : Fin k ↪o A)
    (I : Fin d ↪o Fin k) : subTuple a I = I.trans a := by rfl

@[simp, grind =]
theorem subTuple_apply {A : Type*} [LinearOrder A] {k d : ℕ} (a : Fin k ↪o A)
    (I : Fin d ↪o Fin k) (i : Fin d) : subTuple a I i = a (I i) := by rfl

@[simp]
theorem subTuple_refl {A : Type*} [LinearOrder A] {k : ℕ} (a : Fin k ↪o A) :
    subTuple a (RelEmbedding.refl _) = a := by ext i; rfl

@[simp]
theorem subTuple_subTuple {A : Type*} [LinearOrder A] {k d e : ℕ} (a : Fin k ↪o A)
    (I : Fin d ↪o Fin k) (J : Fin e ↪o Fin d) :
    subTuple (subTuple a I) J = subTuple a (subTuple I J) := by ext i; rfl

/-- Canonical order-embedding inclusion of a finite subset `S : Finset A` into `A`. -/
def finsetSubtypeEmb {A : Type*} [LinearOrder A] (S : Finset A) : S ↪o A :=
  OrderEmbedding.subtype (· ∈ S)

/-- Definitional unfolding of `finsetSubtypeEmb`. -/
theorem finsetSubtypeEmb_def {A : Type*} [LinearOrder A] (S : Finset A) :
    finsetSubtypeEmb S = OrderEmbedding.subtype (· ∈ S) := by rfl

@[simp]
theorem finsetSubtypeEmb_apply {A : Type*} [LinearOrder A] (S : Finset A) (x : S) :
    finsetSubtypeEmb S x = (x : A) := by rfl

/-- Restrict a function `φ : (Fin k ↪o A) → β` on ordered `k`-tuples in `A` to ordered `k`-tuples
in `S : Finset A`. -/
def restrictTupleFun {A β : Type*} [LinearOrder A] {k : ℕ} (φ : (Fin k ↪o A) → β)
    (S : Finset A) : (Fin k ↪o S) → β :=
  fun a ↦ φ (a.trans (finsetSubtypeEmb S))

/-- Definitional unfolding of `restrictTupleFun`. -/
theorem restrictTupleFun_def {A β : Type*} [LinearOrder A] {k : ℕ} (φ : (Fin k ↪o A) → β)
    (S : Finset A) :
    restrictTupleFun φ S = fun a ↦ φ (a.trans (finsetSubtypeEmb S)) := by rfl

@[simp, grind =]
theorem restrictTupleFun_apply {A β : Type*} [LinearOrder A] {k : ℕ} (φ : (Fin k ↪o A) → β)
    (S : Finset A) (a : Fin k ↪o S) :
    restrictTupleFun φ S a = φ (a.trans (finsetSubtypeEmb S)) := by rfl

/-- Concatenate an ordered `k`-tuple `a` and an ordered `m`-tuple `b` satisfying `a i < b j` for
all `i, j` into an ordered `(k + m)`-tuple. -/
def appendOrderEmb {A : Type*} [LinearOrder A] {k m : ℕ} (a : Fin k ↪o A) (b : Fin m ↪o A)
    (hab : ∀ (i : Fin k) (j : Fin m), a i < b j) : Fin (k + m) ↪o A :=
  OrderEmbedding.ofStrictMono (@Fin.addCases k m (fun _ ↦ A) a b) fun x y hxy ↦ by
    induction x using Fin.addCases with
    | left i₁ =>
      induction y using Fin.addCases with
      | left i₂ =>
        simp only [Fin.addCases_left]
        exact a.strictMono (by rw [Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd] at hxy; exact hxy)
      | right j₂ =>
        simp only [Fin.addCases_left, Fin.addCases_right]
        exact hab i₁ j₂
    | right j₁ =>
      induction y using Fin.addCases with
      | left i₂ =>
        simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hxy
        omega
      | right j₂ =>
        simp only [Fin.addCases_right]
        exact b.strictMono (by rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hxy; omega)

/-- Underlying function characterization of `appendOrderEmb` via `Fin.addCases`. -/
theorem appendOrderEmb_def {A : Type*} [LinearOrder A] {k m : ℕ} (a : Fin k ↪o A)
    (b : Fin m ↪o A) (hab : ∀ (i : Fin k) (j : Fin m), a i < b j) :
    (appendOrderEmb a b hab : Fin (k + m) → A) = @Fin.addCases k m (fun _ ↦ A) a b := by rfl

@[simp, grind =]
theorem appendOrderEmb_castAdd {A : Type*} [LinearOrder A] {k m : ℕ} (a : Fin k ↪o A)
    (b : Fin m ↪o A) (hab : ∀ (i : Fin k) (j : Fin m), a i < b j) (i : Fin k) :
    appendOrderEmb a b hab (Fin.castAdd m i) = a i := by
  change @Fin.addCases k m (fun _ ↦ A) a b (Fin.castAdd m i) = a i
  simp

@[simp, grind =]
theorem appendOrderEmb_natAdd {A : Type*} [LinearOrder A] {k m : ℕ} (a : Fin k ↪o A)
    (b : Fin m ↪o A) (hab : ∀ (i : Fin k) (j : Fin m), a i < b j) (j : Fin m) :
    appendOrderEmb a b hab (Fin.natAdd k j) = b j := by
  change @Fin.addCases k m (fun _ ↦ A) a b (Fin.natAdd k j) = b j
  simp

/-- Prepend an element `x : A` strictly smaller than every entry of `b : Fin m ↪o A` to form an
ordered `(m + 1)`-tuple. -/
def consOrderEmb {A : Type*} [LinearOrder A] {m : ℕ} (x : A) (b : Fin m ↪o A)
    (hxb : ∀ j : Fin m, x < b j) : Fin (m + 1) ↪o A :=
  OrderEmbedding.ofStrictMono (@Fin.cons m (fun _ ↦ A) x b) fun i₁ i₂ hlt ↦ by
    induction i₁ using Fin.cases with
    | zero =>
      induction i₂ using Fin.cases with
      | zero => exact absurd hlt (lt_irrefl 0)
      | succ j₂ => exact hxb j₂
    | succ j₁ =>
      induction i₂ using Fin.cases with
      | zero => exact absurd hlt (Fin.not_lt_zero _)
      | succ j₂ => exact b.strictMono (Fin.succ_lt_succ_iff.mp hlt)

/-- Underlying function characterization of `consOrderEmb` via `Fin.cons`. -/
theorem consOrderEmb_def {A : Type*} [LinearOrder A] {m : ℕ} (x : A) (b : Fin m ↪o A)
    (hxb : ∀ j : Fin m, x < b j) :
    (consOrderEmb x b hxb : Fin (m + 1) → A) = @Fin.cons m (fun _ ↦ A) x b := by rfl

@[simp, grind =]
theorem consOrderEmb_apply {A : Type*} [LinearOrder A] {m : ℕ} (x : A) (b : Fin m ↪o A)
    (hxb : ∀ j : Fin m, x < b j) (i : Fin (m + 1)) :
    consOrderEmb x b hxb i = @Fin.cons m (fun _ ↦ A) x b i := by rfl

/-- Evaluating `consOrderEmb x b hxb` at `0` recovers `x`. -/
theorem consOrderEmb_zero {A : Type*} [LinearOrder A] {m : ℕ} (x : A) (b : Fin m ↪o A)
    (hxb : ∀ j : Fin m, x < b j) : consOrderEmb x b hxb 0 = x := by rfl

/-- Evaluating `consOrderEmb x b hxb` at `j.succ` recovers `b j`. -/
theorem consOrderEmb_succ {A : Type*} [LinearOrder A] {m : ℕ} (x : A) (b : Fin m ↪o A)
    (hxb : ∀ j : Fin m, x < b j) (j : Fin m) : consOrderEmb x b hxb j.succ = b j := by rfl

/-- Append an element `x : A` strictly greater than every entry of `a : Fin k ↪o A` to form an
ordered `(k + 1)`-tuple. -/
def snocOrderEmb {A : Type*} [LinearOrder A] {k : ℕ} (a : Fin k ↪o A) (x : A)
    (hax : ∀ i : Fin k, a i < x) : Fin (k + 1) ↪o A :=
  OrderEmbedding.ofStrictMono (@Fin.snoc k (fun _ ↦ A) a x) fun i₁ i₂ hlt ↦ by
    induction i₁ using Fin.lastCases with
    | cast j₁ =>
      induction i₂ using Fin.lastCases with
      | cast j₂ =>
        simp only [Fin.snoc_castSucc]
        exact a.strictMono (Fin.castSucc_lt_castSucc_iff.mp hlt)
      | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact hax j₁
    | last =>
      induction i₂ using Fin.lastCases with
      | cast j₂ => exact absurd hlt (not_lt_of_ge (Fin.le_last _))
      | last => exact absurd hlt (lt_irrefl _)

/-- Underlying function characterization of `snocOrderEmb` via `Fin.snoc`. -/
theorem snocOrderEmb_def {A : Type*} [LinearOrder A] {k : ℕ} (a : Fin k ↪o A) (x : A)
    (hax : ∀ i : Fin k, a i < x) :
    (snocOrderEmb a x hax : Fin (k + 1) → A) = @Fin.snoc k (fun _ ↦ A) a x := by rfl

@[simp, grind =]
theorem snocOrderEmb_apply {A : Type*} [LinearOrder A] {k : ℕ} (a : Fin k ↪o A) (x : A)
    (hax : ∀ i : Fin k, a i < x) (i : Fin (k + 1)) :
    snocOrderEmb a x hax i = @Fin.snoc k (fun _ ↦ A) a x i := by rfl

/-- Evaluating `snocOrderEmb a x hax` at `i.castSucc` recovers `a i`. -/
theorem snocOrderEmb_castSucc {A : Type*} [LinearOrder A] {k : ℕ} (a : Fin k ↪o A) (x : A)
    (hax : ∀ i : Fin k, a i < x) (i : Fin k) : snocOrderEmb a x hax i.castSucc = a i := by simp

/-- Evaluating `snocOrderEmb a x hax` at `Fin.last k` recovers `x`. -/
theorem snocOrderEmb_last {A : Type*} [LinearOrder A] {k : ℕ} (a : Fin k ↪o A) (x : A)
    (hax : ∀ i : Fin k, a i < x) : snocOrderEmb a x hax (Fin.last k) = x := by simp

/-- Initial `k`-element prefix of an ordered `(k + m)`-tuple `a : Fin (k + m) ↪o A`. -/
def takeOrderEmb {A : Type*} [LinearOrder A] {k m : ℕ} (a : Fin (k + m) ↪o A) : Fin k ↪o A :=
  (Fin.castAddOrderEmb m).trans a

/-- Definitional unfolding of `takeOrderEmb`. -/
theorem takeOrderEmb_def {A : Type*} [LinearOrder A] {k m : ℕ} (a : Fin (k + m) ↪o A) :
    takeOrderEmb a = (Fin.castAddOrderEmb m).trans a := by rfl

@[simp, grind =]
theorem takeOrderEmb_apply {A : Type*} [LinearOrder A] {k m : ℕ} (a : Fin (k + m) ↪o A)
    (i : Fin k) : takeOrderEmb a i = a (Fin.castAdd m i) := by rfl

@[simp]
theorem takeOrderEmb_appendOrderEmb {A : Type*} [LinearOrder A] {k m : ℕ} (a : Fin k ↪o A)
    (b : Fin m ↪o A) (hab : ∀ (i : Fin k) (j : Fin m), a i < b j) :
    takeOrderEmb (appendOrderEmb a b hab) = a := by ext i; simp

/-- Final `m`-element suffix of an ordered `(k + m)`-tuple `a : Fin (k + m) ↪o A`. -/
def dropOrderEmb {A : Type*} [LinearOrder A] {k m : ℕ} (a : Fin (k + m) ↪o A) : Fin m ↪o A :=
  (Fin.natAddOrderEmb k).trans a

/-- Definitional unfolding of `dropOrderEmb`. -/
theorem dropOrderEmb_def {A : Type*} [LinearOrder A] {k m : ℕ} (a : Fin (k + m) ↪o A) :
    dropOrderEmb a = (Fin.natAddOrderEmb k).trans a := by rfl

@[simp, grind =]
theorem dropOrderEmb_apply {A : Type*} [LinearOrder A] {k m : ℕ} (a : Fin (k + m) ↪o A)
    (j : Fin m) : dropOrderEmb a j = a (Fin.natAdd k j) := by rfl

@[simp]
theorem dropOrderEmb_appendOrderEmb {A : Type*} [LinearOrder A] {k m : ℕ} (a : Fin k ↪o A)
    (b : Fin m ↪o A) (hab : ∀ (i : Fin k) (j : Fin m), a i < b j) :
    dropOrderEmb (appendOrderEmb a b hab) = b := by ext j; simp

/-- Canonical bijection between `r`-element finite subsets of a linearly ordered type `A` and
strictly increasing `r`-tuples `Fin r ↪o A`. -/
def finsetCardEquivOrderEmb (A : Type*) [LinearOrder A] (r : ℕ) :
    {e : Finset A // e.card = r} ≃ (Fin r ↪o A) where
  toFun e := e.1.orderEmbOfFin e.2
  invFun a := ⟨Finset.univ.map a.toEmbedding, by simp⟩
  left_inv e := Subtype.ext (Finset.map_orderEmbOfFin_univ e.1 e.2)
  right_inv a := (Finset.orderEmbOfFin_unique' (by simp) fun x ↦ by simp).symm

/-- Definitional unfolding of `finsetCardEquivOrderEmb`. -/
theorem finsetCardEquivOrderEmb_def (A : Type*) [LinearOrder A] (r : ℕ) :
    finsetCardEquivOrderEmb A r =
      { toFun := fun e ↦ e.1.orderEmbOfFin e.2
        invFun := fun a ↦ ⟨Finset.univ.map a.toEmbedding, by simp⟩
        left_inv := fun e ↦ Subtype.ext (Finset.map_orderEmbOfFin_univ e.1 e.2)
        right_inv := fun a ↦ (Finset.orderEmbOfFin_unique' (by simp) fun x ↦ by simp).symm } := by
  rfl

@[simp, grind =]
theorem finsetCardEquivOrderEmb_apply {A : Type*} [LinearOrder A] {r : ℕ}
    (e : {e : Finset A // e.card = r}) :
    finsetCardEquivOrderEmb A r e = e.1.orderEmbOfFin e.2 := by rfl

@[simp, grind =]
theorem finsetCardEquivOrderEmb_symm_apply {A : Type*} [LinearOrder A] {r : ℕ}
    (a : Fin r ↪o A) :
    (finsetCardEquivOrderEmb A r).symm a = ⟨Finset.univ.map a.toEmbedding, by simp⟩ := by rfl

end OrderedTuples

/-! ### Hypergraph cliques, homogeneity, and isomorphism transfer -/

section CliquesAndHomogeneity

/-- A finite vertex subset `S : Finset V` is a clique in an `r`-uniform hypergraph `H` if every
`r`-element subset `e ⊆ S` belongs to `H.edges`. -/
def IsClique {r : ℕ} {V : Type*} (H : TauCeti.UniformHypergraph r V) (S : Finset V) : Prop :=
  ∀ ⦃e : Finset V⦄, e.card = r → e ⊆ S → e ∈ H.edges

/-- Definitional unfolding of `IsClique`. -/
theorem isClique_def {r : ℕ} {V : Type*} (H : TauCeti.UniformHypergraph r V) (S : Finset V) :
    IsClique H S = (∀ ⦃e : Finset V⦄, e.card = r → e ⊆ S → e ∈ H.edges) := by rfl

@[simp, grind =]
theorem isClique_iff {r : ℕ} {V : Type*} {H : TauCeti.UniformHypergraph r V} {S : Finset V} :
    IsClique H S ↔ ∀ ⦃e : Finset V⦄, e.card = r → e ⊆ S → e ∈ H.edges := Iff.rfl

/-- Cliques in uniform hypergraphs are closed downwards under subset inclusion. -/
theorem IsClique.subset {r : ℕ} {V : Type*} {H : TauCeti.UniformHypergraph r V} {S T : Finset V}
    (hT : IsClique H T) (hST : S ⊆ T) : IsClique H S :=
  fun _ he heS ↦ hT he (heS.trans hST)

/-- Every vertex subset of cardinality strictly less than `r` is vacuously a clique of `H`. -/
theorem isClique_of_card_lt {r : ℕ} {V : Type*} (H : TauCeti.UniformHypergraph r V) {S : Finset V}
    (hS : S.card < r) : IsClique H S := by
  intro e he heS
  exact absurd ((Finset.card_le_card heS).trans_lt hS) (by omega)

/-- A finite vertex subset `S : Finset V` is homogeneous in an `r`-uniform hypergraph `H` if `S`
is either a clique (`IsClique H S`) or a strong independent set (`H.IsStrongIndep S`). -/
def IsHomogeneous {r : ℕ} {V : Type*} (H : TauCeti.UniformHypergraph r V) (S : Finset V) : Prop :=
  IsClique H S ∨ H.IsStrongIndep S

/-- Definitional unfolding of `IsHomogeneous`. -/
theorem isHomogeneous_def {r : ℕ} {V : Type*} (H : TauCeti.UniformHypergraph r V) (S : Finset V) :
    IsHomogeneous H S = (IsClique H S ∨ H.IsStrongIndep S) := by rfl

@[simp, grind =]
theorem isHomogeneous_iff {r : ℕ} {V : Type*} {H : TauCeti.UniformHypergraph r V} {S : Finset V} :
    IsHomogeneous H S ↔ IsClique H S ∨ H.IsStrongIndep S := Iff.rfl

/-- Homogeneous vertex subsets are closed downwards under subset inclusion. -/
theorem IsHomogeneous.subset {r : ℕ} {V : Type*} {H : TauCeti.UniformHypergraph r V}
    {S T : Finset V} (hT : IsHomogeneous H T) (hST : S ⊆ T) : IsHomogeneous H S := by
  rcases hT with h | h
  · exact Or.inl (h.subset hST)
  · exact Or.inr (h.subset hST)

/-- When `1 ≤ r`, every finite subset `S` with `S.card ≤ 1` is homogeneous in `H`. -/
theorem isHomogeneous_of_card_le_one {r : ℕ} {V : Type*} (H : TauCeti.UniformHypergraph r V)
    (hr : 1 ≤ r) {S : Finset V} (hS : S.card ≤ 1) : IsHomogeneous H S := by
  rcases Nat.eq_or_lt_of_le hr with rfl | hr2
  · rcases Nat.eq_or_lt_of_le hS with hcard1 | hcard0
    · by_cases hmem : S ∈ H.edges
      · refine Or.inl fun e he heS ↦ ?_
        have hEq : e = S := Finset.eq_of_subset_of_card_le heS (by omega)
        exact hEq ▸ hmem
      · refine Or.inr (TauCeti.UniformHypergraph.isStrongIndep_iff.mpr fun e he heS ↦ ?_)
        have he1 : e.card = 1 := H.edge_card e he
        have hEq : e = S := Finset.eq_of_subset_of_card_le heS (by omega)
        exact hmem (hEq ▸ he)
    · exact Or.inl (isClique_of_card_lt H hcard0)
  · exact Or.inl (isClique_of_card_lt H (hS.trans_lt hr2))

private lemma map_symm_subset_of_subset_map {U V : Type*} (ev : U ≃ V) {S : Finset U}
    {e' : Finset V} (he'S : e' ⊆ S.map ev.toEmbedding) :
    e'.map ev.symm.toEmbedding ⊆ S := by
  intro u hu
  rcases Finset.mem_map.mp hu with ⟨v, hv, rfl⟩
  rcases Finset.mem_map.mp (he'S hv) with ⟨u', hu'S, hvu'⟩
  have hEq : ev.symm v = u' := by rw [← hvu']; exact ev.symm_apply_apply u'
  exact hEq ▸ hu'S

/-- Hypergraph isomorphisms preserve and reflect cliques. -/
theorem Iso.isClique_map_iff {r : ℕ} {U V : Type*}
    {F : TauCeti.UniformHypergraph r U} {H : TauCeti.UniformHypergraph r V}
    (φ : F.Iso H) {S : Finset U} :
    IsClique H (S.map φ.toEquiv.toEmbedding) ↔ IsClique F S := by
  rw [isClique_iff, isClique_iff]
  refine ⟨fun hH e he heS ↦ ?_, fun hF e' he' he'S ↦ ?_⟩
  · exact φ.map_mem_edges_iff.mp (hH (by simpa using he) (Finset.map_subset_map.mpr heS))
  · set e : Finset U := e'.map φ.toEquiv.symm.toEmbedding
    have hmap : e.map φ.toEquiv.toEmbedding = e' := by ext v; simp [e]
    rw [← hmap, φ.map_mem_edges_iff]
    exact hF (by simpa [e] using he') (map_symm_subset_of_subset_map φ.toEquiv he'S)

/-- Hypergraph isomorphisms preserve and reflect strong independent sets. -/
theorem Iso.isStrongIndep_map_iff {r : ℕ} {U V : Type*}
    {F : TauCeti.UniformHypergraph r U} {H : TauCeti.UniformHypergraph r V}
    (φ : F.Iso H) {S : Finset U} :
    H.IsStrongIndep (S.map φ.toEquiv.toEmbedding) ↔ F.IsStrongIndep S := by
  rw [TauCeti.UniformHypergraph.isStrongIndep_iff, TauCeti.UniformHypergraph.isStrongIndep_iff]
  refine ⟨fun hH e he heS ↦ ?_, fun hF e' he' he'S ↦ ?_⟩
  · exact hH (e.map φ.toEquiv.toEmbedding) (φ.map_mem_edges_iff.mpr he)
      (Finset.map_subset_map.mpr heS)
  · set e : Finset U := e'.map φ.toEquiv.symm.toEmbedding
    have hmap : e.map φ.toEquiv.toEmbedding = e' := by ext v; simp [e]
    exact hF e (φ.map_mem_edges_iff.mp (hmap.symm ▸ he'))
      (map_symm_subset_of_subset_map φ.toEquiv he'S)

/-- Hypergraph isomorphisms preserve and reflect homogeneous subsets. -/
theorem Iso.isHomogeneous_map_iff {r : ℕ} {U V : Type*}
    {F : TauCeti.UniformHypergraph r U} {H : TauCeti.UniformHypergraph r V}
    (φ : F.Iso H) {S : Finset U} :
    IsHomogeneous H (S.map φ.toEquiv.toEmbedding) ↔ IsHomogeneous F S := by
  rw [isHomogeneous_iff, isHomogeneous_iff, Iso.isClique_map_iff φ, Iso.isStrongIndep_map_iff φ]

end CliquesAndHomogeneity

/-! ### Semialgebraic and quasi-algebraic hypergraphs -/

section SemialgebraicAndQuasiAlgebraic

/-- Evaluate a multivariate polynomial `p : MvPolynomial (Fin r × Fin d) ℝ` on an `r`-tuple of
points `x : Fin r → EuclideanSpace ℝ (Fin d)` in `ℝ^d`. -/
noncomputable def evalTuplePoly {r d : ℕ} (p : MvPolynomial (Fin r × Fin d) ℝ)
    (x : Fin r → EuclideanSpace ℝ (Fin d)) : ℝ :=
  MvPolynomial.eval (fun idx : Fin r × Fin d ↦ x idx.1 idx.2) p

/-- Definitional unfolding of `evalTuplePoly`. -/
theorem evalTuplePoly_def {r d : ℕ} (p : MvPolynomial (Fin r × Fin d) ℝ)
    (x : Fin r → EuclideanSpace ℝ (Fin d)) :
    evalTuplePoly p x = MvPolynomial.eval (fun idx : Fin r × Fin d ↦ x idx.1 idx.2) p := by rfl

@[simp, grind =]
theorem evalTuplePoly_C {r d : ℕ} (c : ℝ) (x : Fin r → EuclideanSpace ℝ (Fin d)) :
    evalTuplePoly (MvPolynomial.C c) x = c := by simp [evalTuplePoly_def]

@[simp]
theorem evalTuplePoly_zero {r d : ℕ} (x : Fin r → EuclideanSpace ℝ (Fin d)) :
    evalTuplePoly 0 x = 0 := by simp [evalTuplePoly_def]

@[simp]
theorem evalTuplePoly_one {r d : ℕ} (x : Fin r → EuclideanSpace ℝ (Fin d)) :
    evalTuplePoly 1 x = 1 := by simp [evalTuplePoly_def]

@[simp, grind =]
theorem evalTuplePoly_X {r d : ℕ} (idx : Fin r × Fin d) (x : Fin r → EuclideanSpace ℝ (Fin d)) :
    evalTuplePoly (MvPolynomial.X idx) x = x idx.1 idx.2 := by simp [evalTuplePoly_def]

@[simp, grind =]
theorem evalTuplePoly_add {r d : ℕ} (p q : MvPolynomial (Fin r × Fin d) ℝ)
    (x : Fin r → EuclideanSpace ℝ (Fin d)) :
    evalTuplePoly (p + q) x = evalTuplePoly p x + evalTuplePoly q x := by simp [evalTuplePoly_def]

@[simp, grind =]
theorem evalTuplePoly_mul {r d : ℕ} (p q : MvPolynomial (Fin r × Fin d) ℝ)
    (x : Fin r → EuclideanSpace ℝ (Fin d)) :
    evalTuplePoly (p * q) x = evalTuplePoly p x * evalTuplePoly q x := by simp [evalTuplePoly_def]

@[simp, grind =]
theorem evalTuplePoly_neg {r d : ℕ} (p : MvPolynomial (Fin r × Fin d) ℝ)
    (x : Fin r → EuclideanSpace ℝ (Fin d)) :
    evalTuplePoly (-p) x = -evalTuplePoly p x := by simp [evalTuplePoly_def]

@[simp, grind =]
theorem evalTuplePoly_sub {r d : ℕ} (p q : MvPolynomial (Fin r × Fin d) ℝ)
    (x : Fin r → EuclideanSpace ℝ (Fin d)) :
    evalTuplePoly (p - q) x = evalTuplePoly p x - evalTuplePoly q x := by simp [evalTuplePoly_def]

@[simp]
theorem evalTuplePoly_pow {r d : ℕ} (p : MvPolynomial (Fin r × Fin d) ℝ) (n : ℕ)
    (x : Fin r → EuclideanSpace ℝ (Fin d)) :
    evalTuplePoly (p ^ n) x = evalTuplePoly p x ^ n := by simp [evalTuplePoly_def]

@[simp]
theorem evalTuplePoly_finset_sum {r d : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin r × Fin d) ℝ) (x : Fin r → EuclideanSpace ℝ (Fin d)) :
    evalTuplePoly (∑ i ∈ s, g i) x = ∑ i ∈ s, evalTuplePoly (g i) x := by
  simp [evalTuplePoly_def]

@[simp]
theorem evalTuplePoly_monomial {r d : ℕ} (s : (Fin r × Fin d) →₀ ℕ) (c : ℝ)
    (x : Fin r → EuclideanSpace ℝ (Fin d)) :
    evalTuplePoly (MvPolynomial.monomial s c) x =
      c * s.prod fun idx k ↦ (x idx.1 idx.2) ^ k := by
  simp [evalTuplePoly_def, MvPolynomial.eval_monomial]

/-- The `r`-uniform semialgebraic hypergraph on a finite linearly ordered vertex type `V` embedded
into `EuclideanSpace ℝ (Fin d)` via `pts`, where an `r`-element subset `e ⊆ V` is an edge iff
`Γ` evaluates to `true` on the sign indicators `evalTuplePoly (f j) (pts ∘ e.orderEmbOfFin _) ≤ 0`.
-/
noncomputable def semialgebraicHypergraph {d r m : ℕ} (V : Type*) [Fintype V] [LinearOrder V]
    (pts : V ↪ EuclideanSpace ℝ (Fin d)) (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ)
    (Γ : (Fin m → Bool) → Bool) : TauCeti.UniformHypergraph r V where
  edges :=
    (((Finset.univ.powersetCard r).attach.filter fun e ↦
        Γ (fun j ↦
          decide (evalTuplePoly (f j) (pts ∘ e.1.orderEmbOfFin (Finset.mem_powersetCard.mp e.2).2)
            ≤ 0)) = true).map ⟨Subtype.val, Subtype.val_injective⟩)
  edge_card e he := by
    rcases Finset.mem_map.mp he with ⟨e', _, rfl⟩
    exact (Finset.mem_powersetCard.mp e'.2).2

/-- Definitional unfolding of `semialgebraicHypergraph`. -/
theorem semialgebraicHypergraph_def {d r m : ℕ} (V : Type*) [Fintype V] [LinearOrder V]
    (pts : V ↪ EuclideanSpace ℝ (Fin d)) (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ)
    (Γ : (Fin m → Bool) → Bool) :
    (semialgebraicHypergraph V pts f Γ).edges =
      (((Finset.univ.powersetCard r).attach.filter fun e ↦
          Γ (fun j ↦
            decide (evalTuplePoly (f j)
              (pts ∘ e.1.orderEmbOfFin (Finset.mem_powersetCard.mp e.2).2) ≤ 0)) = true).map
        ⟨Subtype.val, Subtype.val_injective⟩) := by rfl

@[simp, grind =]
theorem mem_edges_semialgebraicHypergraph_iff {d r m : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    {pts : V ↪ EuclideanSpace ℝ (Fin d)} {f : Fin m → MvPolynomial (Fin r × Fin d) ℝ}
    {Γ : (Fin m → Bool) → Bool} {e : Finset V} :
    e ∈ (semialgebraicHypergraph V pts f Γ).edges ↔
      ∃ he : e.card = r,
        Γ (fun j ↦ decide (evalTuplePoly (f j) (pts ∘ e.orderEmbOfFin he) ≤ 0)) = true := by
  rw [semialgebraicHypergraph_def, Finset.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨e', he'mem⟩, hfilt, rfl⟩
    exact ⟨(Finset.mem_powersetCard.mp he'mem).2, (Finset.mem_filter.mp hfilt).2⟩
  · rintro ⟨he, hΓ⟩
    have hmem : e ∈ (Finset.univ : Finset V).powersetCard r :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he⟩
    exact ⟨⟨e, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hΓ⟩, rfl⟩

/-- Ordered-tuple edge membership criterion for `semialgebraicHypergraph`. -/
theorem map_mem_edges_semialgebraicHypergraph_iff {d r m : ℕ} {V : Type*} [Fintype V]
    [LinearOrder V] {pts : V ↪ EuclideanSpace ℝ (Fin d)}
    {f : Fin m → MvPolynomial (Fin r × Fin d) ℝ} {Γ : (Fin m → Bool) → Bool} (a : Fin r ↪o V) :
    Finset.univ.map a.toEmbedding ∈ (semialgebraicHypergraph V pts f Γ).edges ↔
      Γ (fun j ↦ decide (evalTuplePoly (f j) (pts ∘ a) ≤ 0)) = true := by
  rw [mem_edges_semialgebraicHypergraph_iff]
  have hcard : (Finset.univ.map a.toEmbedding).card = r := by simp
  have huniq : ∀ h, (Finset.univ.map a.toEmbedding).orderEmbOfFin h = a := fun h ↦
    (Finset.orderEmbOfFin_unique' h fun x ↦ by simp).symm
  exact ⟨fun ⟨he, hΓ⟩ ↦ by rwa [huniq he] at hΓ, fun hΓ ↦ ⟨hcard, by rwa [huniq hcard]⟩⟩

/-- An `r`-uniform hypergraph `H` is semialgebraic of description complexity `(d, D, m)` if `H` is
isomorphic to `semialgebraicHypergraph V ⟨Subtype.val, Subtype.val_injective⟩ f Γ` for some finite
linearly ordered point set `V ⊆ EuclideanSpace ℝ (Fin d)` and `m` polynomials `f j` of total degree
at most `D`. -/
def IsSemialgebraicOfComplexity (d D m : ℕ) {r : ℕ} {W : Type*}
    (H : TauCeti.UniformHypergraph r W) : Prop :=
  ∃ (V : Set (EuclideanSpace ℝ (Fin d))) (_ : Fintype V) (_ : LinearOrder V)
    (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ) (Γ : (Fin m → Bool) → Bool),
    (∀ j, (f j).totalDegree ≤ D) ∧
      H.IsIso (semialgebraicHypergraph V ⟨Subtype.val, Subtype.val_injective⟩ f Γ)

/-- Definitional unfolding of `IsSemialgebraicOfComplexity`. -/
theorem isSemialgebraicOfComplexity_def (d D m : ℕ) {r : ℕ} {W : Type*}
    (H : TauCeti.UniformHypergraph r W) :
    IsSemialgebraicOfComplexity d D m H =
      ∃ (V : Set (EuclideanSpace ℝ (Fin d))) (_ : Fintype V) (_ : LinearOrder V)
        (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ) (Γ : (Fin m → Bool) → Bool),
        (∀ j, (f j).totalDegree ≤ D) ∧
          H.IsIso (semialgebraicHypergraph V ⟨Subtype.val, Subtype.val_injective⟩ f Γ) := by rfl

@[simp, grind =]
theorem isSemialgebraicOfComplexity_iff {d D m r : ℕ} {W : Type*}
    {H : TauCeti.UniformHypergraph r W} :
    IsSemialgebraicOfComplexity d D m H ↔
      ∃ (V : Set (EuclideanSpace ℝ (Fin d))) (_ : Fintype V) (_ : LinearOrder V)
        (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ) (Γ : (Fin m → Bool) → Bool),
        (∀ j, (f j).totalDegree ≤ D) ∧
          H.IsIso (semialgebraicHypergraph V ⟨Subtype.val, Subtype.val_injective⟩ f Γ) := Iff.rfl

private def semialgebraicHypergraphIsoOfOrderIso {d r m : ℕ} {U V : Type*}
    [Fintype U] [LinearOrder U] [Fintype V] [LinearOrder V] (eOrd : U ≃o V)
    (ptsU : U ↪ EuclideanSpace ℝ (Fin d)) (ptsV : V ↪ EuclideanSpace ℝ (Fin d))
    (hpts : ∀ u, ptsV (eOrd u) = ptsU u) (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ)
    (Γ : (Fin m → Bool) → Bool) :
    (semialgebraicHypergraph U ptsU f Γ).Iso (semialgebraicHypergraph V ptsV f Γ) where
  toEquiv := eOrd.toEquiv
  mem_edges_iff {e} he := by
    rw [mem_edges_semialgebraicHypergraph_iff, mem_edges_semialgebraicHypergraph_iff]
    have he' : (e.map eOrd.toEquiv.toEmbedding).card = r := by simpa using he
    have hcomp : ∀ (h₁ : (e.map eOrd.toEquiv.toEmbedding).card = r) (h₂ : e.card = r),
        (ptsV : V → EuclideanSpace ℝ (Fin d)) ∘
          (e.map eOrd.toEquiv.toEmbedding).orderEmbOfFin h₁ = ptsU ∘ e.orderEmbOfFin h₂ := by
      intro h₁ h₂
      have hEmb : (e.map eOrd.toEquiv.toEmbedding).orderEmbOfFin h₁ =
          (e.orderEmbOfFin h₂).trans eOrd.toOrderEmbedding :=
        (Finset.orderEmbOfFin_unique' h₁ fun i ↦
          Finset.mem_map.mpr ⟨e.orderEmbOfFin h₂ i, Finset.orderEmbOfFin_mem e h₂ i, rfl⟩).symm
      ext i j
      rw [Function.comp_apply, Function.comp_apply, hEmb]
      exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) (hpts _)
    exact ⟨fun ⟨h₂, hΓ⟩ ↦ ⟨he', by rwa [hcomp he' h₂]⟩,
      fun ⟨h₁, hΓ⟩ ↦ ⟨he, by rwa [← hcomp h₁ he]⟩⟩

/-- Construct `IsSemialgebraicOfComplexity d D m H` from any finite linearly ordered vertex type
`V` embedded into `EuclideanSpace ℝ (Fin d)` via `pts`. -/
theorem IsSemialgebraicOfComplexity.of_embedding {d D m r : ℕ} {W V : Type*} [Fintype V]
    [LinearOrder V] {H : TauCeti.UniformHypergraph r W} (pts : V ↪ EuclideanSpace ℝ (Fin d))
    (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ) (Γ : (Fin m → Bool) → Bool)
    (hf : ∀ j, (f j).totalDegree ≤ D)
    (hIso : H.IsIso (semialgebraicHypergraph V pts f Γ)) :
    IsSemialgebraicOfComplexity d D m H := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := Set.range pts
  let eVS : V ≃ S := Equiv.ofInjective pts pts.injective
  let hFinS : Fintype S := Fintype.ofEquiv V eVS
  let hOrdS : LinearOrder S := LinearOrder.lift' eVS.symm eVS.symm.injective
  let eOrd : @OrderIso V S _ hOrdS.toPartialOrder.toPreorder.toLE :=
    { eVS with
      map_rel_iff' := fun {x y} ↦ by
        change eVS.symm (eVS x) ≤ eVS.symm (eVS y) ↔ x ≤ y
        simp }
  let φ := @semialgebraicHypergraphIsoOfOrderIso d r m V S _ _ hFinS hOrdS eOrd pts
    ⟨Subtype.val, Subtype.val_injective⟩ (fun _ ↦ rfl) f Γ
  exact ⟨S, hFinS, hOrdS, f, Γ, hf, hIso.trans (TauCeti.UniformHypergraph.isIso_iff.mpr ⟨φ⟩)⟩

/-- Isomorphism invariance of `IsSemialgebraicOfComplexity`. -/
theorem Iso.isSemialgebraicOfComplexity_iff {d D m r : ℕ} {U V : Type*}
    {F : TauCeti.UniformHypergraph r U} {H : TauCeti.UniformHypergraph r V} (φ : F.Iso H) :
    IsSemialgebraicOfComplexity d D m F ↔ IsSemialgebraicOfComplexity d D m H := by
  refine ⟨fun ⟨S, hFin, hOrd, f, Γ, hf, hIso⟩ ↦
      ⟨S, hFin, hOrd, f, Γ, hf,
        (TauCeti.UniformHypergraph.isIso_iff.mpr ⟨φ.symm⟩).trans hIso⟩,
    fun ⟨S, hFin, hOrd, f, Γ, hf, hIso⟩ ↦
      ⟨S, hFin, hOrd, f, Γ, hf, (TauCeti.UniformHypergraph.isIso_iff.mpr ⟨φ⟩).trans hIso⟩⟩

/-- A function `f : (Fin r ↪o A) → ℝ` on ordered `r`-tuples is `D`-dependent if it decomposes as
`f a = ∑ I : Fin D ↪o Fin r, φ I (subTuple a I)` for some family of `D`-tuple functions `φ I`. -/
def IsDDependent {A : Type*} [LinearOrder A] {r : ℕ} (D : ℕ) (f : (Fin r ↪o A) → ℝ) : Prop :=
  ∃ φ : (Fin D ↪o Fin r) → (Fin D ↪o A) → ℝ,
    ∀ a : Fin r ↪o A, f a = ∑ I : Fin D ↪o Fin r, φ I (subTuple a I)

/-- Definitional unfolding of `IsDDependent`. -/
theorem isDDependent_def {A : Type*} [LinearOrder A] {r : ℕ} (D : ℕ) (f : (Fin r ↪o A) → ℝ) :
    IsDDependent D f =
      ∃ φ : (Fin D ↪o Fin r) → (Fin D ↪o A) → ℝ,
        ∀ a : Fin r ↪o A, f a = ∑ I : Fin D ↪o Fin r, φ I (subTuple a I) := by rfl

@[simp, grind =]
theorem isDDependent_iff {A : Type*} [LinearOrder A] {r D : ℕ} {f : (Fin r ↪o A) → ℝ} :
    IsDDependent D f ↔
      ∃ φ : (Fin D ↪o Fin r) → (Fin D ↪o A) → ℝ,
        ∀ a : Fin r ↪o A, f a = ∑ I : Fin D ↪o Fin r, φ I (subTuple a I) := Iff.rfl

/-- Every function on ordered `r`-tuples is `r`-dependent. -/
theorem isDDependent_self {A : Type*} [LinearOrder A] {r : ℕ} (f : (Fin r ↪o A) → ℝ) :
    IsDDependent r f :=
  ⟨fun I b ↦ if I = RelEmbedding.refl _ then f b else 0, fun a ↦ by simp⟩

/-- Precomposing a `D`-dependent function along an order embedding `B ↪o A` preserves
`D`-dependence. -/
theorem IsDDependent.comp_orderEmbedding {A B : Type*} [LinearOrder A] [LinearOrder B] {r D : ℕ}
    {f : (Fin r ↪o A) → ℝ} (hf : IsDDependent D f) (ι : B ↪o A) :
    IsDDependent D (fun b : Fin r ↪o B ↦ f (b.trans ι)) := by
  rcases hf with ⟨φ, hφ⟩
  refine ⟨fun I c ↦ φ I (c.trans ι), fun b ↦ ?_⟩
  dsimp only
  rw [hφ (b.trans ι)]
  rfl

/-- The `r`-uniform quasi-algebraic hypergraph on a finite linearly ordered vertex type `A`
determined by `m` tuple functions `f : Fin m → (Fin r ↪o A) → ℝ` and Boolean formula `Γ`. -/
noncomputable def quasiAlgebraicHypergraph (A : Type*) [Fintype A] [LinearOrder A] {r m : ℕ}
    (f : Fin m → (Fin r ↪o A) → ℝ) (Γ : (Fin m → Bool) → Bool) :
    TauCeti.UniformHypergraph r A where
  edges :=
    (((Finset.univ.powersetCard r).attach.filter fun e ↦
        Γ (fun j ↦ decide (f j (e.1.orderEmbOfFin (Finset.mem_powersetCard.mp e.2).2) ≤ 0)) =
          true).map ⟨Subtype.val, Subtype.val_injective⟩)
  edge_card e he := by
    rcases Finset.mem_map.mp he with ⟨e', _, rfl⟩
    exact (Finset.mem_powersetCard.mp e'.2).2

/-- Definitional unfolding of `quasiAlgebraicHypergraph`. -/
theorem quasiAlgebraicHypergraph_def (A : Type*) [Fintype A] [LinearOrder A] {r m : ℕ}
    (f : Fin m → (Fin r ↪o A) → ℝ) (Γ : (Fin m → Bool) → Bool) :
    (quasiAlgebraicHypergraph A f Γ).edges =
      (((Finset.univ.powersetCard r).attach.filter fun e ↦
          Γ (fun j ↦ decide (f j (e.1.orderEmbOfFin (Finset.mem_powersetCard.mp e.2).2) ≤ 0)) =
            true).map ⟨Subtype.val, Subtype.val_injective⟩) := by rfl

@[simp, grind =]
theorem mem_edges_quasiAlgebraicHypergraph_iff {A : Type*} [Fintype A] [LinearOrder A] {r m : ℕ}
    {f : Fin m → (Fin r ↪o A) → ℝ} {Γ : (Fin m → Bool) → Bool} {e : Finset A} :
    e ∈ (quasiAlgebraicHypergraph A f Γ).edges ↔
      ∃ he : e.card = r, Γ (fun j ↦ decide (f j (e.orderEmbOfFin he) ≤ 0)) = true := by
  rw [quasiAlgebraicHypergraph_def, Finset.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨e', he'mem⟩, hfilt, rfl⟩
    exact ⟨(Finset.mem_powersetCard.mp he'mem).2, (Finset.mem_filter.mp hfilt).2⟩
  · rintro ⟨he, hΓ⟩
    have hmem : e ∈ (Finset.univ : Finset A).powersetCard r :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he⟩
    exact ⟨⟨e, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hΓ⟩, rfl⟩

/-- Ordered-tuple edge membership criterion for `quasiAlgebraicHypergraph`. -/
theorem map_mem_edges_quasiAlgebraicHypergraph_iff {A : Type*} [Fintype A] [LinearOrder A]
    {r m : ℕ} {f : Fin m → (Fin r ↪o A) → ℝ} {Γ : (Fin m → Bool) → Bool} (a : Fin r ↪o A) :
    Finset.univ.map a.toEmbedding ∈ (quasiAlgebraicHypergraph A f Γ).edges ↔
      Γ (fun j ↦ decide (f j a ≤ 0)) = true := by
  rw [mem_edges_quasiAlgebraicHypergraph_iff]
  have hcard : (Finset.univ.map a.toEmbedding).card = r := by simp
  have huniq : ∀ h, (Finset.univ.map a.toEmbedding).orderEmbOfFin h = a := fun h ↦
    (Finset.orderEmbOfFin_unique' h fun x ↦ by simp).symm
  exact ⟨fun ⟨he, hΓ⟩ ↦ by rwa [huniq he] at hΓ, fun hΓ ↦ ⟨hcard, by rwa [huniq hcard]⟩⟩

/-- Every `semialgebraicHypergraph` is definitionally a `quasiAlgebraicHypergraph` with polynomial
evaluation functions. -/
theorem semialgebraicHypergraph_eq_quasiAlgebraicHypergraph {d r m : ℕ} (V : Type*) [Fintype V]
    [LinearOrder V] (pts : V ↪ EuclideanSpace ℝ (Fin d))
    (f : Fin m → MvPolynomial (Fin r × Fin d) ℝ) (Γ : (Fin m → Bool) → Bool) :
    semialgebraicHypergraph V pts f Γ =
      quasiAlgebraicHypergraph V (fun j a ↦ evalTuplePoly (f j) (pts ∘ a)) Γ := by rfl

/-- An `r`-uniform hypergraph `H` is quasi-algebraic of complexity `(D, m)` if `H` is isomorphic to
`quasiAlgebraicHypergraph A f Γ` for some finite linearly ordered type `A : Type`, `m` functions
`f j` that are `D`-dependent, and Boolean formula `Γ`. -/
def IsQuasiAlgebraic (D m : ℕ) {r : ℕ} {W : Type*} (H : TauCeti.UniformHypergraph r W) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : LinearOrder A) (f : Fin m → (Fin r ↪o A) → ℝ)
    (Γ : (Fin m → Bool) → Bool),
    (∀ j, IsDDependent D (f j)) ∧ H.IsIso (quasiAlgebraicHypergraph A f Γ)

/-- Definitional unfolding of `IsQuasiAlgebraic`. -/
theorem isQuasiAlgebraic_def (D m : ℕ) {r : ℕ} {W : Type*} (H : TauCeti.UniformHypergraph r W) :
    IsQuasiAlgebraic D m H =
      ∃ (A : Type) (_ : Fintype A) (_ : LinearOrder A) (f : Fin m → (Fin r ↪o A) → ℝ)
        (Γ : (Fin m → Bool) → Bool),
        (∀ j, IsDDependent D (f j)) ∧ H.IsIso (quasiAlgebraicHypergraph A f Γ) := by rfl

@[simp, grind =]
theorem isQuasiAlgebraic_iff {D m r : ℕ} {W : Type*} {H : TauCeti.UniformHypergraph r W} :
    IsQuasiAlgebraic D m H ↔
      ∃ (A : Type) (_ : Fintype A) (_ : LinearOrder A) (f : Fin m → (Fin r ↪o A) → ℝ)
        (Γ : (Fin m → Bool) → Bool),
        (∀ j, IsDDependent D (f j)) ∧ H.IsIso (quasiAlgebraicHypergraph A f Γ) := Iff.rfl

/-- Construct `IsQuasiAlgebraic D m H` from a model on any finite linearly ordered type `A : Type*`
by transporting along `Fintype.orderIsoFinOfCardEq` onto `Fin (Fintype.card A) : Type`. -/
theorem IsQuasiAlgebraic.of_model {D m r : ℕ} {W A : Type*} [Fintype A] [LinearOrder A]
    {H : TauCeti.UniformHypergraph r W} (f : Fin m → (Fin r ↪o A) → ℝ)
    (Γ : (Fin m → Bool) → Bool) (hf : ∀ j, IsDDependent D (f j))
    (hIso : H.IsIso (quasiAlgebraicHypergraph A f Γ)) :
    IsQuasiAlgebraic D m H := by
  let N := Fintype.card A
  let eFin : Fin N ≃o A := Fintype.orderIsoFinOfCardEq A rfl
  let f' : Fin m → (Fin r ↪o Fin N) → ℝ := fun j b ↦ f j (b.trans eFin.toOrderEmbedding)
  have hf' : ∀ j, IsDDependent D (f' j) := fun j ↦ (hf j).comp_orderEmbedding eFin.toOrderEmbedding
  let φ : (quasiAlgebraicHypergraph A f Γ).Iso (quasiAlgebraicHypergraph (Fin N) f' Γ) :=
    { toEquiv := eFin.symm.toEquiv
      mem_edges_iff := fun {e} he ↦ by
        rw [mem_edges_quasiAlgebraicHypergraph_iff, mem_edges_quasiAlgebraicHypergraph_iff]
        have he' : (e.map eFin.symm.toEquiv.toEmbedding).card = r := by simpa using he
        have htrans : ∀ (h₁ : (e.map eFin.symm.toEquiv.toEmbedding).card = r) (h₂ : e.card = r),
            ((e.map eFin.symm.toEquiv.toEmbedding).orderEmbOfFin h₁).trans eFin.toOrderEmbedding =
              e.orderEmbOfFin h₂ := by
          intro h₁ h₂
          have hEmb : (e.map eFin.symm.toEquiv.toEmbedding).orderEmbOfFin h₁ =
              (e.orderEmbOfFin h₂).trans eFin.symm.toOrderEmbedding :=
            (Finset.orderEmbOfFin_unique' h₁ fun i ↦
              Finset.mem_map.mpr ⟨e.orderEmbOfFin h₂ i, Finset.orderEmbOfFin_mem e h₂ i, rfl⟩).symm
          ext i
          rw [hEmb]
          simp
        exact ⟨fun ⟨h₂, hΓ⟩ ↦ ⟨he', by simp_rw [f', htrans he' h₂]; exact hΓ⟩,
          fun ⟨h₁, hΓ⟩ ↦ ⟨he, by simp_rw [f', htrans h₁ he] at hΓ; exact hΓ⟩⟩ }
  exact ⟨Fin N, inferInstance, inferInstance, f', Γ, hf',
    hIso.trans (TauCeti.UniformHypergraph.isIso_iff.mpr ⟨φ⟩)⟩

/-- Isomorphism invariance of `IsQuasiAlgebraic`. -/
theorem Iso.isQuasiAlgebraic_iff {D m r : ℕ} {U V : Type*}
    {F : TauCeti.UniformHypergraph r U} {H : TauCeti.UniformHypergraph r V} (φ : F.Iso H) :
    IsQuasiAlgebraic D m F ↔ IsQuasiAlgebraic D m H := by
  refine ⟨fun ⟨A, hFin, hOrd, f, Γ, hf, hIso⟩ ↦
      ⟨A, hFin, hOrd, f, Γ, hf,
        (TauCeti.UniformHypergraph.isIso_iff.mpr ⟨φ.symm⟩).trans hIso⟩,
    fun ⟨A, hFin, hOrd, f, Γ, hf, hIso⟩ ↦
      ⟨A, hFin, hOrd, f, Γ, hf, (TauCeti.UniformHypergraph.isIso_iff.mpr ⟨φ⟩).trans hIso⟩⟩

private lemma isDDependent_monomial_of_sum_le {A : Type*} [LinearOrder A] {r d D : ℕ}
    (hDr : D ≤ r) {s : (Fin r × Fin d) →₀ ℕ} (hs : (s.sum fun _ e ↦ e) ≤ D) (c : ℝ)
    (pts : A → EuclideanSpace ℝ (Fin d)) :
    IsDDependent D
      (fun a : Fin r ↪o A ↦ evalTuplePoly (MvPolynomial.monomial s c) (pts ∘ a)) := by
  let active : Finset (Fin r) := s.support.image Prod.fst
  have hcard_active : active.card ≤ D := by
    calc
      active.card ≤ s.support.card := Finset.card_image_le
      _ = ∑ _idx ∈ s.support, 1 := by simp
      _ ≤ ∑ idx ∈ s.support, s idx := Finset.sum_le_sum fun idx hidx ↦
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hidx)
      _ = (s.sum fun _ e ↦ e) := rfl
      _ ≤ D := hs
  obtain ⟨U, hactU, hUcard⟩ :=
    Finset.exists_superset_card_eq hcard_active (by simpa using hDr)
  let I₀ : Fin D ↪o Fin r := U.orderEmbOfFin hUcard
  have hmem : ∀ idx : s.support, ∃ t : Fin D, I₀ t = idx.1.1 := fun idx ↦ by
    have hinU : idx.1.1 ∈ (U : Set (Fin r)) :=
      hactU (Finset.mem_image.mpr ⟨idx.1, idx.2, rfl⟩)
    rwa [← Finset.range_orderEmbOfFin U hUcard] at hinU
  let ψ : (Fin D ↪o A) → ℝ := fun b ↦
    c * ∏ idx ∈ s.support.attach, (pts (b (hmem idx).choose) idx.1.2) ^ (s idx.1)
  refine ⟨fun I b ↦ if I = I₀ then ψ b else 0, fun a ↦ ?_⟩
  dsimp only
  rw [Finset.sum_ite_eq' Finset.univ I₀, ite_eq_left (Finset.mem_univ I₀), evalTuplePoly_monomial]
  change c * (∏ idx ∈ s.support, (pts (a idx.1) idx.2) ^ (s idx)) =
    c * ∏ idx ∈ s.support.attach, (pts (subTuple a I₀ (hmem idx).choose) idx.1.2) ^ (s idx.1)
  congr 1
  rw [← Finset.prod_attach s.support (fun idx ↦ (pts (a idx.1) idx.2) ^ (s idx))]
  refine Finset.prod_congr rfl fun idx _ ↦ ?_
  rw [subTuple_apply, (hmem idx).choose_spec]

/-- When `D ≤ r`, evaluating any polynomial `p : MvPolynomial (Fin r × Fin d) ℝ` of total degree at
most `D` on ordered `r`-tuples of points `pts : A → EuclideanSpace ℝ (Fin d)` yields a
`D`-dependent function on `Fin r ↪o A`. -/
theorem isDDependent_evalTuplePoly_of_totalDegree_le {A : Type*} [LinearOrder A] {r d D : ℕ}
    (hDr : D ≤ r) {p : MvPolynomial (Fin r × Fin d) ℝ} (hp : p.totalDegree ≤ D)
    (pts : A → EuclideanSpace ℝ (Fin d)) :
    IsDDependent D (fun a : Fin r ↪o A ↦ evalTuplePoly p (pts ∘ a)) := by
  have hterm : ∀ s ∈ p.support,
      IsDDependent D (fun a : Fin r ↪o A ↦
        evalTuplePoly (MvPolynomial.monomial s (p.coeff s)) (pts ∘ a)) :=
    fun s hs ↦ isDDependent_monomial_of_sum_le hDr ((MvPolynomial.le_totalDegree hs).trans hp)
      (p.coeff s) pts
  choose φ hφ using fun s : p.support ↦ hterm s.1 s.2
  refine ⟨fun I b ↦ ∑ s ∈ p.support.attach, φ s I b, fun a ↦ ?_⟩
  dsimp only
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [evalTuplePoly_finset_sum, ← Finset.sum_attach p.support]
  simp_rw [hφ]
  exact Finset.sum_comm

/-- When `D ≤ r`, every `r`-uniform semialgebraic hypergraph of complexity `(d, D, m)` is
quasi-algebraic of complexity `(D, m)`. -/
theorem IsSemialgebraicOfComplexity.isQuasiAlgebraic {d D m r : ℕ} {W : Type*}
    {H : TauCeti.UniformHypergraph r W} (hDr : D ≤ r)
    (hH : IsSemialgebraicOfComplexity d D m H) :
    IsQuasiAlgebraic D m H := by
  rcases hH with ⟨V, hFin, hOrd, f, Γ, hf, hIso⟩
  rw [@semialgebraicHypergraph_eq_quasiAlgebraicHypergraph d r m V hFin hOrd] at hIso
  exact @IsQuasiAlgebraic.of_model D m r W V hFin hOrd H
    (fun j a ↦ evalTuplePoly (f j) (Subtype.val ∘ a)) Γ
    (fun j ↦ @isDDependent_evalTuplePoly_of_totalDegree_le V hOrd r d D hDr (f j) (hf j)
      Subtype.val)
    hIso

/-- Unconditionally (for all `D` and `r`), every `r`-uniform semialgebraic hypergraph of complexity
`(d, D, m)` is quasi-algebraic of complexity `(min D r, m)`. -/
theorem IsSemialgebraicOfComplexity.isQuasiAlgebraic_min {d D m r : ℕ} {W : Type*}
    {H : TauCeti.UniformHypergraph r W} (hH : IsSemialgebraicOfComplexity d D m H) :
    IsQuasiAlgebraic (min D r) m H := by
  by_cases hDr : D ≤ r
  · rw [Nat.min_eq_left hDr]
    exact hH.isQuasiAlgebraic hDr
  · rw [Nat.min_eq_right (Nat.le_of_not_ge hDr)]
    rcases hH with ⟨V, hFin, hOrd, f, Γ, _, hIso⟩
    rw [@semialgebraicHypergraph_eq_quasiAlgebraicHypergraph d r m V hFin hOrd] at hIso
    exact @IsQuasiAlgebraic.of_model r m r W V hFin hOrd H
      (fun j a ↦ evalTuplePoly (f j) (Subtype.val ∘ a)) Γ
      (fun _ ↦ @isDDependent_self V hOrd r _)
      hIso

end SemialgebraicAndQuasiAlgebraic

/-! ### Counterexamples for `r < D` and intended-domain geometric examples -/

section CounterexamplesAndExamples

private noncomputable def pt1D (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 t

private lemma pt1D_apply (t : ℝ) : pt1D t 0 = t := by simp [pt1D]

private lemma pt1D_injective : Function.Injective pt1D := by
  intro x y hxy
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hxy
  simpa [pt1D_apply] using h0

private noncomputable def finPts1D (n : ℕ) : Fin n ↪ EuclideanSpace ℝ (Fin 1) :=
  ⟨fun i ↦ pt1D (i : ℝ), fun _ _ hij ↦ Fin.ext (Nat.cast_injective (pt1D_injective hij))⟩

private lemma totalDegree_X_sub_X_le {σ : Type*} (u v : σ) :
    (MvPolynomial.X u - MvPolynomial.X v : MvPolynomial σ ℝ).totalDegree ≤ 1 := by
  have hu : (MvPolynomial.X u : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_X _).le
  have hv : (-MvPolynomial.X v : MvPolynomial σ ℝ).totalDegree ≤ 1 := by
    have hsmul : ((-1 : ℝ) • MvPolynomial.X v : MvPolynomial σ ℝ).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_smul_le (-1 : ℝ) _).trans (MvPolynomial.totalDegree_X _).le
    simpa using hsmul
  rw [sub_eq_add_neg]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le hu hv)

/-- At `(d, r, D) = (1, 2, 3)` on a `2`-point ordered subset `V ⊆ EuclideanSpace ℝ (Fin 1)`, the
constant polynomial `1` has `totalDegree ≤ 3`, yet its restriction to ordered pairs in `V` is not
`3`-dependent. -/
theorem not_isDDependent_const_one_of_lt :
    ∃ (V : Set (EuclideanSpace ℝ (Fin 1))) (_ : Fintype V) (_ : LinearOrder V),
      Fintype.card V = 2 ∧
        (1 : MvPolynomial (Fin 2 × Fin 1) ℝ).totalDegree ≤ 3 ∧
        ¬ IsDDependent (A := V) (r := 2) 3 (fun a ↦
            evalTuplePoly (1 : MvPolynomial (Fin 2 × Fin 1) ℝ) (Subtype.val ∘ a)) := by
  let V : Set (EuclideanSpace ℝ (Fin 1)) := Set.range (finPts1D 2)
  let eFin : Fin 2 ≃ V := Equiv.ofInjective (finPts1D 2) (finPts1D 2).injective
  let hFin : Fintype V := Fintype.ofEquiv (Fin 2) eFin
  let hOrd : LinearOrder V := LinearOrder.lift' eFin.symm eFin.symm.injective
  have hcard : @Fintype.card V hFin = 2 := by rw [Fintype.card_congr eFin.symm, Fintype.card_fin]
  refine ⟨V, hFin, hOrd, hcard, by simp, ?_⟩
  rintro ⟨φ, hφ⟩
  have hmono : @StrictMono (Fin 2) V _ hOrd.toPartialOrder.toPreorder eFin := fun i j hij ↦ by
    change eFin.symm (eFin i) < eFin.symm (eFin j)
    simpa using hij
  let a₀ : @OrderEmbedding (Fin 2) V _ hOrd.toPartialOrder.toPreorder.toLE :=
    @OrderEmbedding.ofStrictMono (Fin 2) V _ hOrd.toPartialOrder.toPreorder eFin hmono
  have hempty : IsEmpty (Fin 3 ↪o Fin 2) :=
    ⟨fun I ↦ absurd (Fintype.card_le_of_injective I I.injective) (by decide)⟩
  have h10 : (1 : ℝ) = 0 := by simpa [evalTuplePoly_one] using hφ a₀
  norm_num at h10

/-- On `3` points in `EuclideanSpace ℝ (Fin 1)`, there exists a `1`-edge `2`-uniform semialgebraic
hypergraph of complexity `(1, 3, 1)` that is not quasi-algebraic of complexity `(3, 1)`. -/
theorem exists_semialgebraic_not_isQuasiAlgebraic_of_lt :
    ∃ (V : Set (EuclideanSpace ℝ (Fin 1))) (_ : Fintype V) (H : TauCeti.UniformHypergraph 2 V),
      Fintype.card V = 3 ∧ H.edges.card = 1 ∧
        IsSemialgebraicOfComplexity 1 3 1 H ∧ ¬ IsQuasiAlgebraic 3 1 H := by
  let V : Set (EuclideanSpace ℝ (Fin 1)) := Set.range (finPts1D 3)
  let eFin : Fin 3 ≃ V := Equiv.ofInjective (finPts1D 3) (finPts1D 3).injective
  let hFin : Fintype V := Fintype.ofEquiv (Fin 3) eFin
  let p : MvPolynomial (Fin 2 × Fin 1) ℝ := MvPolynomial.X (0, 0) + MvPolynomial.X (1, 0) - 1
  have hp_deg : p.totalDegree ≤ 3 := by
    have hsum : (MvPolynomial.X (0, 0) + MvPolynomial.X (1, 0) :
        MvPolynomial (Fin 2 × Fin 1) ℝ).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans
        (max_le (MvPolynomial.totalDegree_X _).le (MvPolynomial.totalDegree_X _).le)
    have hm1 : (-1 : MvPolynomial (Fin 2 × Fin 1) ℝ).totalDegree ≤ 1 := by
      rw [← MvPolynomial.C_1, ← map_neg, MvPolynomial.totalDegree_C]; omega
    have hp1 : p.totalDegree ≤ 1 := by
      dsimp only [p]; rw [sub_eq_add_neg]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le hsum hm1)
    omega
  let H₀ : TauCeti.UniformHypergraph 2 (Fin 3) :=
    semialgebraicHypergraph (Fin 3) (finPts1D 3) (fun _ ↦ p) (fun b : Fin 1 → Bool ↦ b 0)
  have hH₀_edges : H₀.edges = {{0, 1}} := by
    ext e
    rw [Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rw [mem_edges_semialgebraicHypergraph_iff]
      rintro ⟨he, hΓ⟩
      have hle : evalTuplePoly p ((finPts1D 3) ∘ e.orderEmbOfFin he) ≤ 0 :=
        decide_eq_true_eq.mp hΓ
      have h0lt1 : (e.orderEmbOfFin he 0 : ℕ) < (e.orderEmbOfFin he 1 : ℕ) :=
        (e.orderEmbOfFin he).strictMono (by decide)
      have heval : evalTuplePoly p ((finPts1D 3) ∘ e.orderEmbOfFin he) =
          ((e.orderEmbOfFin he 0 : ℕ) : ℝ) + ((e.orderEmbOfFin he 1 : ℕ) : ℝ) - 1 := by
        simp only [p, evalTuplePoly_sub, evalTuplePoly_add, evalTuplePoly_X, evalTuplePoly_one,
          Function.comp_apply]
        change pt1D ↑↑(e.orderEmbOfFin he 0) 0 + pt1D ↑↑(e.orderEmbOfFin he 1) 0 - 1 = _
        rw [pt1D_apply, pt1D_apply]
      rw [heval] at hle
      have hsum_le : (e.orderEmbOfFin he 0 : ℕ) + (e.orderEmbOfFin he 1 : ℕ) ≤ 1 := by
        exact_mod_cast (by linarith :
          ((e.orderEmbOfFin he 0 : ℕ) : ℝ) + ((e.orderEmbOfFin he 1 : ℕ) : ℝ) ≤ (1 : ℝ))
      have ha0 : e.orderEmbOfFin he 0 = 0 := Fin.ext (by omega)
      have ha1 : e.orderEmbOfFin he 1 = 1 := Fin.ext (by omega)
      rw [← Finset.image_orderEmbOfFin_univ e he]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all,
        fun hx ↦ hx.elim (fun h ↦ ⟨0, by simp [ha0, h]⟩) (fun h ↦ ⟨1, by simp [ha1, h]⟩)⟩
    · rintro rfl
      let a₀ : Fin 2 ↪o Fin 3 := Fin.castLEOrderEmb (by omega)
      have hmap : Finset.univ.map a₀.toEmbedding = ({0, 1} : Finset (Fin 3)) := by
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        refine ⟨?_, ?_⟩
        · rintro ⟨i, rfl⟩
          fin_cases i <;> simp [a₀]
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      rw [← hmap, map_mem_edges_semialgebraicHypergraph_iff, decide_eq_true_eq]
      simp only [p, evalTuplePoly_sub, evalTuplePoly_add, evalTuplePoly_X, evalTuplePoly_one,
        Function.comp_apply]
      change pt1D ↑↑(a₀ 0) 0 + pt1D ↑↑(a₀ 1) 0 - 1 ≤ 0
      rw [pt1D_apply, pt1D_apply]
      norm_num [a₀]
  let H : TauCeti.UniformHypergraph 2 V := H₀.mapEquiv eFin
  have hcardV : @Fintype.card V hFin = 3 := by rw [Fintype.card_congr eFin.symm, Fintype.card_fin]
  have hcardH : H.edges.card = 1 := by
    rw [TauCeti.UniformHypergraph.card_edges_mapEquiv, hH₀_edges]; decide
  have hSemi : IsSemialgebraicOfComplexity 1 3 1 H :=
    IsSemialgebraicOfComplexity.of_embedding (finPts1D 3) (fun _ ↦ p) (fun b : Fin 1 → Bool ↦ b 0)
      (fun _ ↦ hp_deg) (TauCeti.UniformHypergraph.isIso_iff.mpr ⟨(H₀.isoMapEquiv eFin).symm⟩)
  refine ⟨V, hFin, H, hcardV, hcardH, hSemi, ?_⟩
  rintro ⟨A, hFinA, hOrdA, g, Γ', hg, hIso⟩
  rcases TauCeti.UniformHypergraph.isIso_iff.mp hIso with ⟨φ⟩
  obtain ⟨ψ, hψ⟩ := hg 0
  have hempty : IsEmpty (Fin 3 ↪o Fin 2) :=
    ⟨fun I ↦ absurd (Fintype.card_le_of_injective I I.injective) (by decide)⟩
  have hg0 : ∀ a : Fin 2 ↪o A, g 0 a = 0 := fun a ↦ by simpa using hψ a
  have hcardA : Fintype.card A = 3 := by rw [← Fintype.card_congr φ.toEquiv, hcardV]
  have hcardG : (quasiAlgebraicHypergraph A g Γ').edges.card = H.edges.card :=
    φ.symm.card_edges_eq
  rw [hcardH] at hcardG
  let b₀ : Fin 1 → Bool := fun _ ↦ true
  have hb : ∀ a : Fin 2 ↪o A, (fun j : Fin 1 ↦ decide (g j a ≤ 0)) = b₀ := fun a ↦ by
    ext j; rw [Subsingleton.elim j 0, hg0 a]; simp [b₀]
  cases hΓ' : Γ' b₀
  · have hemptyG : (quasiAlgebraicHypergraph A g Γ').edges = ∅ := by
      ext e; rw [mem_edges_quasiAlgebraicHypergraph_iff]; simp [hb, hΓ']
    rw [hemptyG, Finset.card_empty] at hcardG; omega
  · have hfullG : (quasiAlgebraicHypergraph A g Γ').edges = Finset.univ.powersetCard 2 := by
      ext e; rw [mem_edges_quasiAlgebraicHypergraph_iff, Finset.mem_powersetCard]
      simp [Finset.subset_univ, hb, hΓ']
    rw [hfullG, Finset.card_powersetCard, Finset.card_univ, hcardA] at hcardG
    norm_num at hcardG

/-- The `2`-uniform monotone-subsequence graph `G_mon` of a finite real sequence `seq : Fin N → ℝ`
on vertex set `Fin N`, where `{i, j}` (`i < j`) is an edge iff `seq i < seq j`. -/
noncomputable def monotoneSeqGraph {N : ℕ} (seq : Fin N → ℝ) :
    TauCeti.UniformHypergraph 2 (Fin N) :=
  quasiAlgebraicHypergraph (Fin N) (fun _ a ↦ seq (a 1) - seq (a 0))
    (fun b : Fin 1 → Bool ↦ !(b 0))

/-- Definitional unfolding of `monotoneSeqGraph`. -/
theorem monotoneSeqGraph_def {N : ℕ} (seq : Fin N → ℝ) :
    monotoneSeqGraph seq =
      quasiAlgebraicHypergraph (Fin N) (fun _ a ↦ seq (a 1) - seq (a 0))
        (fun b : Fin 1 → Bool ↦ !(b 0)) := by rfl

@[simp, grind =]
theorem mem_edges_monotoneSeqGraph_iff {N : ℕ} {seq : Fin N → ℝ} {e : Finset (Fin N)} :
    e ∈ (monotoneSeqGraph seq).edges ↔
      ∃ he : e.card = 2, seq (e.orderEmbOfFin he 0) < seq (e.orderEmbOfFin he 1) := by
  rw [monotoneSeqGraph_def, mem_edges_quasiAlgebraicHypergraph_iff]
  refine exists_congr fun he ↦ ?_
  simp

/-- For every `N : ℕ` and every sequence `seq : Fin N → ℝ`, `monotoneSeqGraph seq` is
semialgebraic of description complexity `(1, 1, 1)`. -/
theorem isSemialgebraicOfComplexity_monotoneSeqGraph {N : ℕ} (seq : Fin N → ℝ) :
    IsSemialgebraicOfComplexity 1 1 1 (monotoneSeqGraph seq) := by
  classical
  let diffs : Finset ℝ :=
    ((Finset.univ ×ˢ Finset.univ).image fun p : Fin N × Fin N ↦ |seq p.1 - seq p.2|).filter
      (0 < ·)
  let δ : ℝ := if h : diffs.Nonempty then diffs.min' h / (N + 2 : ℝ) else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · have hmin_pos : 0 < diffs.min' h := (Finset.mem_filter.mp (Finset.min'_mem diffs h)).2
      positivity
    · norm_num
  have hδ_lt : ∀ {i j : Fin N}, seq i ≠ seq j → (N + 1 : ℝ) * δ < |seq i - seq j| := by
    intro i j hne
    have hmem : |seq i - seq j| ∈ diffs := Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩, abs_sub_pos.mpr hne⟩
    dsimp only [δ]
    split_ifs with h
    · have hmin_le : diffs.min' h ≤ |seq i - seq j| := Finset.min'_le diffs _ hmem
      have hmin_pos : 0 < diffs.min' h := (Finset.mem_filter.mp (Finset.min'_mem diffs h)).2
      have hN2 : (0 : ℝ) < (N + 2 : ℝ) := by positivity
      have hcancel : (diffs.min' h / (N + 2 : ℝ)) * (N + 2 : ℝ) = diffs.min' h :=
        div_mul_cancel₀ _ hN2.ne'
      nlinarith
    · exact absurd ⟨_, hmem⟩ h
  let pts : Fin N ↪ EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun i ↦ pt1D (seq i - δ * (i : ℕ))
      inj' := fun i j hij ↦ by
        by_contra hne_ij
        have hEq : seq i - δ * (i : ℕ) = seq j - δ * (j : ℕ) := pt1D_injective hij
        by_cases hseq : seq i = seq j
        · rw [hseq] at hEq
          have hmul : δ * ((i : ℕ) : ℝ) = δ * ((j : ℕ) : ℝ) := by linarith
          exact hne_ij (Fin.ext (Nat.cast_injective (mul_left_cancel₀ hδ_pos.ne' hmul)))
        · have habs : |seq i - seq j| = δ * |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
            have hsub : seq i - seq j = δ * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) := by linarith
            rw [hsub, abs_mul, abs_of_pos hδ_pos]
          have hij_le : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ≤ N := by
            have hiN : ((i : ℕ) : ℝ) ≤ N := by exact_mod_cast i.2.le
            have hjN : ((j : ℕ) : ℝ) ≤ N := by exact_mod_cast j.2.le
            have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
            have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
            rw [abs_le]; constructor <;> linarith
          have hleN : |seq i - seq j| ≤ (N : ℝ) * δ := by
            rw [habs, mul_comm]; exact mul_le_mul_of_nonneg_right hij_le hδ_pos.le
          linarith [hδ_lt hseq] }
  let q : MvPolynomial (Fin 2 × Fin 1) ℝ := MvPolynomial.X (1, 0) - MvPolynomial.X (0, 0)
  have hEqH : monotoneSeqGraph seq =
      semialgebraicHypergraph (Fin N) pts (fun _ ↦ q) (fun b : Fin 1 → Bool ↦ !(b 0)) := by
    ext e
    rw [mem_edges_monotoneSeqGraph_iff, mem_edges_semialgebraicHypergraph_iff]
    refine exists_congr fun he ↦ ?_
    set i := e.orderEmbOfFin he 0
    set j := e.orderEmbOfFin he 1
    have hij_real : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) :=
      Nat.cast_lt.mpr ((e.orderEmbOfFin he).strictMono (by decide))
    have hij_bound : ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) ≤ N := by
      have hjN : ((j : ℕ) : ℝ) ≤ N := by exact_mod_cast j.2.le
      have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have heval : evalTuplePoly q (pts ∘ e.orderEmbOfFin he) =
        (seq j - δ * (j : ℕ)) - (seq i - δ * (i : ℕ)) := by
      simp only [q, evalTuplePoly_sub, evalTuplePoly_X, Function.comp_apply]
      change pt1D (seq j - δ * ↑↑j) 0 - pt1D (seq i - δ * ↑↑i) 0 = _
      rw [pt1D_apply, pt1D_apply]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_le, heval]
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ by linarith [mul_pos hδ_pos (sub_pos.mpr hij_real)]⟩
    have hgt : (N + 1 : ℝ) * δ < |seq i - seq j| := hδ_lt hlt.ne
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hgt
    have hmul_le : δ * (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ≤ (N : ℝ) * δ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hij_bound hδ_pos.le
    linarith
  exact IsSemialgebraicOfComplexity.of_embedding pts (fun _ ↦ q) (fun b : Fin 1 → Bool ↦ !(b 0))
    (fun _ ↦ totalDegree_X_sub_X_le _ _) (hEqH ▸ TauCeti.UniformHypergraph.isIso_refl _)

/-- Twice the signed area `(p₁ 0 - p₀ 0)(p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1)(p₂ 0 - p₀ 0)` of the planar
triangle `(p₀, p₁, p₂)` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarOrient2D (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)

/-- Definitional unfolding of `planarOrient2D`. -/
theorem planarOrient2D_def (p₀ p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    planarOrient2D p₀ p₁ p₂ =
      (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) := by rfl

/-- The `3`-uniform cup hypergraph `H_cup` on a finite linearly ordered point set embedded into
`EuclideanSpace ℝ (Fin 2)` via `pts`, whose edges are the `3`-element subsets `e` whose ordered
triple `(v₀, v₁, v₂)` satisfies `0 < planarOrient2D (pts v₀) (pts v₁) (pts v₂)`. -/
noncomputable def cupHypergraph (V : Type*) [Fintype V] [LinearOrder V]
    (pts : V ↪ EuclideanSpace ℝ (Fin 2)) : TauCeti.UniformHypergraph 3 V :=
  quasiAlgebraicHypergraph V
    (fun _ a ↦ planarOrient2D (pts (a 0)) (pts (a 1)) (pts (a 2)))
    (fun b : Fin 1 → Bool ↦ !(b 0))

/-- Definitional unfolding of `cupHypergraph`. -/
theorem cupHypergraph_def (V : Type*) [Fintype V] [LinearOrder V]
    (pts : V ↪ EuclideanSpace ℝ (Fin 2)) :
    cupHypergraph V pts =
      quasiAlgebraicHypergraph V
        (fun _ a ↦ planarOrient2D (pts (a 0)) (pts (a 1)) (pts (a 2)))
        (fun b : Fin 1 → Bool ↦ !(b 0)) := by rfl

@[simp, grind =]
theorem mem_edges_cupHypergraph_iff {V : Type*} [Fintype V] [LinearOrder V]
    {pts : V ↪ EuclideanSpace ℝ (Fin 2)} {e : Finset V} :
    e ∈ (cupHypergraph V pts).edges ↔
      ∃ he : e.card = 3,
        0 < planarOrient2D (pts (e.orderEmbOfFin he 0)) (pts (e.orderEmbOfFin he 1))
          (pts (e.orderEmbOfFin he 2)) := by
  rw [cupHypergraph_def, mem_edges_quasiAlgebraicHypergraph_iff]
  refine exists_congr fun he ↦ ?_
  simp

/-- For every finite linearly ordered vertex type `V` and embedding
`pts : V ↪ EuclideanSpace ℝ (Fin 2)`, `cupHypergraph V pts` is semialgebraic of description
complexity `(2, 2, 1)`. -/
theorem isSemialgebraicOfComplexity_cupHypergraph (V : Type*) [Fintype V] [LinearOrder V]
    (pts : V ↪ EuclideanSpace ℝ (Fin 2)) :
    IsSemialgebraicOfComplexity 2 2 1 (cupHypergraph V pts) := by
  let L₁ : MvPolynomial (Fin 3 × Fin 2) ℝ := MvPolynomial.X (1, 0) - MvPolynomial.X (0, 0)
  let L₂ : MvPolynomial (Fin 3 × Fin 2) ℝ := MvPolynomial.X (2, 1) - MvPolynomial.X (0, 1)
  let L₃ : MvPolynomial (Fin 3 × Fin 2) ℝ := MvPolynomial.X (1, 1) - MvPolynomial.X (0, 1)
  let L₄ : MvPolynomial (Fin 3 × Fin 2) ℝ := MvPolynomial.X (2, 0) - MvPolynomial.X (0, 0)
  let q : MvPolynomial (Fin 3 × Fin 2) ℝ := L₁ * L₂ - L₃ * L₄
  have hdeg12 : (L₁ * L₂).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul L₁ L₂).trans
      (Nat.add_le_add (totalDegree_X_sub_X_le _ _) (totalDegree_X_sub_X_le _ _))
  have hdeg34 : (-(L₃ * L₄)).totalDegree ≤ 2 := by
    have hmul : (L₃ * L₄).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_mul L₃ L₄).trans
        (Nat.add_le_add (totalDegree_X_sub_X_le _ _) (totalDegree_X_sub_X_le _ _))
    have hsmul : ((-1 : ℝ) • (L₃ * L₄)).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_smul_le (-1 : ℝ) _).trans hmul
    simpa using hsmul
  have hq_deg : q.totalDegree ≤ 2 := by
    dsimp only [q]; rw [sub_eq_add_neg]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le hdeg12 hdeg34)
  have hEq : cupHypergraph V pts =
      semialgebraicHypergraph V pts (fun _ ↦ q) (fun b : Fin 1 → Bool ↦ !(b 0)) := by
    ext e
    rw [mem_edges_cupHypergraph_iff, mem_edges_semialgebraicHypergraph_iff]
    refine exists_congr fun he ↦ ?_
    have heval : evalTuplePoly q (pts ∘ e.orderEmbOfFin he) =
        planarOrient2D (pts (e.orderEmbOfFin he 0)) (pts (e.orderEmbOfFin he 1))
          (pts (e.orderEmbOfFin he 2)) := by
      simp [q, L₁, L₂, L₃, L₄, planarOrient2D_def]
    simp [heval]
  exact IsSemialgebraicOfComplexity.of_embedding pts (fun _ ↦ q) (fun b : Fin 1 → Bool ↦ !(b 0))
    (fun _ ↦ hq_deg) (hEq ▸ TauCeti.UniformHypergraph.isIso_refl _)

end CounterexamplesAndExamples

end Papers.arxiv_2602_18316
