module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Ding, Lingen Ding, "A common
   interleaver for two antichain polynomials on $[k]$$\times$ $P_{n,s}$", arXiv:2609.25717,
   https://arxiv.org/abs/2609.25717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.UpperLower.Antichain
public import PaperLib.Analysis.Interlacing.Basic
public import PaperLib.Analysis.PolyaSchur.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Definitions and Foundational API for Antichain Polynomials on `[k] × P_{n,s}`

Foundational definitions and basic API for the formalization of Jian Ding and Lingen Ding,
*"A common interleaver for two antichain polynomials on `[k] × P_{n,s}`"* (`arXiv:2609.25717`),
covering finite chains, finite antichain and lower-set enumerations, transfer polynomials,
two-row Ferrers ideals and posets, bivariate and diagonal antichain generating polynomials,
interlacing and common interleavers, extended binomial coefficients, the hypergeometric/integral
operators `H`, `J`, `T`, `Q`, and Pick functions on the upper half-plane.

## Main declarations

- `Chain`, `chainMk`: finite chain poset `[m] = {1, ..., m}` with coordinatewise order on products.
- `antichainFinset`, `lowerSetFinset`, `antichainPoly`: finite antichain/lower-set enumerations
  and the antichain generating polynomial `\mathcal{N}_P(x)`.
- `chainIdeals`, `transferWeight`, `transferPoly`: increasing chains of ideals in `Q` and the
  transfer polynomial `\mathcal{N}_I^k(x)`.
- `idealAB`, `ferrersIdeal`, `FerrersPoset`, `LPoly`, `RPoly`: ideals `I(a, b)` of `[2] × [n]`,
  the Ferrers shape `P_{n,s}`, `[k] × P_{n,s}`, and the boundary sums `\mathcal{L}^k_{n,s}` and
  `\mathcal{R}^k_{n,s}`.
- `bivarF`, `diagF`, `diagF_eq_antichainPoly`, `coeff_zero_diagF`: row-refined bivariate
  generating polynomial `\mathcal{F}^k_{n,s}(u, v)` and its diagonal specialization
  `f^k_{n,s}(x) = \mathcal{N}_{[k] \times P_{n,s}}(x)`.
- `Interlaces`, `IsCommonInterleaver`: interlacing `p \preceq q` and common interleavers.
- `chooseZ`: extended binomial coefficient vanishing for negative or out-of-range lower index.
- `HPoly`, `JOp`, `TOp`, `QPoly`, `derivative_X_mul_JOp`, `eval_JOp_eq_integral`: auxiliary
  polynomials and integral/differential operators on `ℝ[X]`.
- `IsPickFunction`: holomorphic self-maps of the open upper half-plane.

## Source correspondence

- In `arXiv:2609.25717`
  (`A-common-interleaver-for-two-antichain-polynomials-on-__k_____P__n,s_.tex`):
  - Section 1 (`\eqref{eq:Iab}`, `\eqref{eq:L-R}`): `Interlaces`, `IsCommonInterleaver`,
    `idealAB`, `LPoly`, `RPoly`.
  - Section 2 (`\eqref{eq:transfer}`, `\eqref{eq:Pns}`, `\eqref{eq:F-def}`, `\eqref{eq:f-def}`,
    `\eqref{eq:HJT}`, `\eqref{eq:J-coeff}`): `Chain`, `antichainPoly`, `chainIdeals`,
    `transferWeight`, `transferPoly`, `ferrersIdeal`, `FerrersPoset`, `bivarF`, `diagF`,
    `chooseZ`, `HPoly`, `JOp`, `TOp`.
  - Section 3 (`\eqref{eq:Q-def}`): `IsPickFunction`, `QPoly`.
-/

@[expose] public section

namespace Papers.arxiv_2609_25717

open Polynomial

/-! ### Finite Chains -/

/-- The finite chain `[m] = {1, ..., m}` as a subtype of `ℕ`. -/
abbrev Chain (m : ℕ) : Type := {i : ℕ // i ∈ Finset.Icc 1 m}

/-- Construct an element of `Chain m` from `i : ℕ` with bounds `1 ≤ i` and `i ≤ m`. -/
def chainMk {m : ℕ} (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ m) : Chain m :=
  ⟨i, Finset.mem_Icc.mpr ⟨h1, hm⟩⟩

/-- Definitional value of `chainMk`. -/
@[simp] lemma chainMk_val {m : ℕ} (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ m) :
    (chainMk i h1 hm).1 = i := rfl

/-- Order comparison on `chainMk` reduces to the underlying natural numbers. -/
@[simp] lemma chainMk_le_chainMk {m i j : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m)
    (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    chainMk i hi1 him ≤ chainMk j hj1 hjm ↔ i ≤ j := Iff.rfl

/-- Strict order comparison on `chainMk` reduces to the underlying natural numbers. -/
@[simp] lemma chainMk_lt_chainMk {m i j : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m)
    (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    chainMk i hi1 him < chainMk j hj1 hjm ↔ i < j := Iff.rfl

/-- Equality on `chainMk` reduces to the underlying natural numbers. -/
@[simp] lemma chainMk_eq_chainMk {m i j : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m)
    (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    chainMk i hi1 him = chainMk j hj1 hjm ↔ i = j := Subtype.ext_iff

/-- The empty chain `Chain 0` has no elements. -/
lemma chain_zero_isEmpty : IsEmpty (Chain 0) :=
  ⟨fun ⟨i, hi⟩ ↦ by simp at hi⟩

/-- Cardinality of `Chain m` equals `m`. -/
lemma card_chain (m : ℕ) : Fintype.card (Chain m) = m := by simp

/-- Every element of `Chain m` has underlying value at least `1`. -/
lemma chain_one_le {m : ℕ} (x : Chain m) : 1 ≤ x.1 :=
  (Finset.mem_Icc.mp x.2).1

/-- Every element of `Chain m` has underlying value at most `m`. -/
lemma chain_le {m : ℕ} (x : Chain m) : x.1 ≤ m :=
  (Finset.mem_Icc.mp x.2).2

/-- Every element of `Chain m` has strictly positive underlying value. -/
lemma chain_pos {m : ℕ} (x : Chain m) : 0 < x.1 :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (chain_one_le x)

/-- Every element of `Chain 2` has underlying value `1` or `2`. -/
lemma chain_two_cases (x : Chain 2) : x.1 = 1 ∨ x.1 = 2 := by
  have h1 := chain_one_le x
  have h2 := chain_le x
  omega

/-! ### Antichain and Lower-Set Generating Polynomials -/

/-- The finite set of all bundled antichains of a finite poset `P`. -/
noncomputable def antichainFinset (P : Type*) [PartialOrder P] [Fintype P] :
    Finset (Order.Antichain P) :=
  have : Finite (Order.Antichain P) := Finite.of_injective _ SetLike.coe_injective
  (Set.finite_univ (α := Order.Antichain P)).toFinset

/-- Every bundled antichain of a finite poset `P` belongs to `antichainFinset P`. -/
@[simp] lemma mem_antichainFinset {P : Type*} [PartialOrder P] [Fintype P]
    (A : Order.Antichain P) : A ∈ antichainFinset P := by
  simp [antichainFinset]

/-- The finite set of all lower sets (order ideals) of a finite poset `P`. -/
noncomputable def lowerSetFinset (P : Type*) [PartialOrder P] [Fintype P] :
    Finset (LowerSet P) :=
  have : Finite (LowerSet P) := Finite.of_injective _ SetLike.coe_injective
  (Set.finite_univ (α := LowerSet P)).toFinset

/-- Every lower set of a finite poset `P` belongs to `lowerSetFinset P`. -/
@[simp] lemma mem_lowerSetFinset {P : Type*} [PartialOrder P] [Fintype P]
    (I : LowerSet P) : I ∈ lowerSetFinset P := by
  simp [lowerSetFinset]

/-- The antichain generating polynomial `\mathcal{N}_P(x) = \sum_{A \in \mathrm{Ant}(P)} x^{|A|}`
of a finite poset `P`. -/
noncomputable def antichainPoly (P : Type*) [PartialOrder P] [Fintype P] : ℝ[X] :=
  ∑ A ∈ antichainFinset P, X ^ (A : Set P).ncard

/-- Definitional unfolding of `antichainPoly`. -/
lemma antichainPoly_def (P : Type*) [PartialOrder P] [Fintype P] :
    antichainPoly P = ∑ A ∈ antichainFinset P, X ^ (A : Set P).ncard := rfl

/-- The `m`-th coefficient of `antichainPoly P` counts the antichains of `P` of size `m`. -/
theorem coeff_antichainPoly (P : Type*) [PartialOrder P] [Fintype P] (m : ℕ) :
    (antichainPoly P).coeff m =
      (((antichainFinset P).filter fun A : Order.Antichain P ↦
        (A : Set P).ncard = m).card : ℝ) := by
  rw [antichainPoly_def, finsetSum_coeff]
  simp only [coeff_X_pow, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases h : (A : Set P).ncard = m
  · simp [h]
  · simp [h, Ne.symm h]

/-- The constant term of `antichainPoly P` is `1`, coming from the unique empty antichain. -/
theorem coeff_antichainPoly_zero (P : Type*) [PartialOrder P] [Fintype P] :
    (antichainPoly P).coeff 0 = 1 := by
  rw [coeff_antichainPoly]
  have huniq :
      ((antichainFinset P).filter fun A : Order.Antichain P ↦ (A : Set P).ncard = 0) = {⊥} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩
    · simp
    · intro A hA
      rw [Finset.mem_filter] at hA
      exact Order.Antichain.coe_eq_empty.mp ((Set.ncard_eq_zero (Set.toFinite _)).mp hA.2)
  rw [huniq, Finset.card_singleton, Nat.cast_one]

/-- Expressing `antichainPoly P` as a sum over lower sets via `I ↦ \max(I)`. -/
theorem antichainPoly_eq_sum_lowerSet (P : Type*) [PartialOrder P] [Fintype P] :
    antichainPoly P = ∑ I ∈ lowerSetFinset P, X ^ (I.maximalAntichain : Set P).ncard := by
  rw [antichainPoly_def]
  let e : Order.Antichain P ≃ LowerSet P :=
    (Order.Antichain.lowerClosureOrderIso (α := P)).toEquiv
  refine Finset.sum_bij (fun A _ ↦ e A) (fun _ _ ↦ mem_lowerSetFinset _) ?_ ?_ ?_
  · intro A₁ _ A₂ _ h
    exact e.injective h
  · intro I _
    exact ⟨e.symm I, mem_antichainFinset _, e.apply_symm_apply I⟩
  · intro A _
    have hmax : (e A).maximalAntichain = A := by
      simp [e]
    rw [hmax]

/-! ### Transfer Polynomials -/

/-- The finite set of monotone chains `c : Fin (k + 1) → LowerSet Q` with `c 0 = ⊥` and
`c (Fin.last k) = I`. -/
noncomputable def chainIdeals (Q : Type*) [PartialOrder Q] [Fintype Q]
    (k : ℕ) (I : LowerSet Q) : Finset (Fin (k + 1) → LowerSet Q) :=
  have : Finite (LowerSet Q) := Finite.of_injective _ SetLike.coe_injective
  (Set.toFinite {c : Fin (k + 1) → LowerSet Q |
    Monotone c ∧ c 0 = ⊥ ∧ c (Fin.last k) = I}).toFinset

/-- Membership characterization for `chainIdeals Q k I`. -/
@[simp] lemma mem_chainIdeals {Q : Type*} [PartialOrder Q] [Fintype Q] {k : ℕ}
    {I : LowerSet Q} {c : Fin (k + 1) → LowerSet Q} :
    c ∈ chainIdeals Q k I ↔ Monotone c ∧ c 0 = ⊥ ∧ c (Fin.last k) = I := by
  simp [chainIdeals]

/-- The transfer weight `\sum_{j=1}^k |\max(I_j) \setminus I_{j-1}|` of a chain of ideals `c`. -/
noncomputable def transferWeight {Q : Type*} [PartialOrder Q] {k : ℕ}
    (c : Fin (k + 1) → LowerSet Q) : ℕ :=
  ∑ j : Fin k, (((c j.succ).maximalAntichain : Set Q) \ (c j.castSucc : Set Q)).ncard

/-- Definitional unfolding of `transferWeight`. -/
lemma transferWeight_def {Q : Type*} [PartialOrder Q] {k : ℕ}
    (c : Fin (k + 1) → LowerSet Q) :
    transferWeight c =
      ∑ j : Fin k, (((c j.succ).maximalAntichain : Set Q) \ (c j.castSucc : Set Q)).ncard := rfl

/-- The transfer polynomial `\mathcal{N}_I^k(x)` of an ideal `I` of `Q`. -/
noncomputable def transferPoly (Q : Type*) [PartialOrder Q] [Fintype Q]
    (k : ℕ) (I : LowerSet Q) : ℝ[X] :=
  ∑ c ∈ chainIdeals Q k I, X ^ transferWeight c

/-- Definitional unfolding of `transferPoly`. -/
lemma transferPoly_def (Q : Type*) [PartialOrder Q] [Fintype Q] (k : ℕ) (I : LowerSet Q) :
    transferPoly Q k I = ∑ c ∈ chainIdeals Q k I, X ^ transferWeight c := rfl

/-! ### Ideals of `[2] × [n]`, Ferrers Shapes, and Boundary Sums -/

/-- The lower set `I(a, b) = ({1} × [b]) ∪ ({2} × [min a b])` inside `Chain 2 × Chain n`.
Using `min a b` ensures the lower-set property unconditionally for all `a, b : ℕ`. -/
def idealAB (n a b : ℕ) : LowerSet (Chain 2 × Chain n) where
  carrier := {x | (x.1.1 = 1 ∧ x.2.1 ≤ b) ∨ (x.1.1 = 2 ∧ x.2.1 ≤ min a b)}
  lower' x y hyx hx := by
    have h1 : y.1.1 ≤ x.1.1 := hyx.1
    have h2 : y.2.1 ≤ x.2.1 := hyx.2
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · have hy1 : y.1.1 = 1 := le_antisymm (h1.trans_eq hx1) (chain_one_le y.1)
      exact Or.inl ⟨hy1, h2.trans hx2⟩
    · rcases chain_two_cases y.1 with hy1 | hy1
      · exact Or.inl ⟨hy1, h2.trans (hx2.trans (min_le_right a b))⟩
      · exact Or.inr ⟨hy1, h2.trans hx2⟩

/-- Definitional carrier characterization of `idealAB`. -/
lemma idealAB_def (n a b : ℕ) :
    (idealAB n a b : Set (Chain 2 × Chain n)) =
      {x | (x.1.1 = 1 ∧ x.2.1 ≤ b) ∨ (x.1.1 = 2 ∧ x.2.1 ≤ min a b)} := rfl

/-- Decidability of membership in `idealAB n a b`. -/
instance instDecidableMemIdealAB (n a b : ℕ) (x : Chain 2 × Chain n) :
    Decidable (x ∈ idealAB n a b) :=
  inferInstanceAs (Decidable ((x.1.1 = 1 ∧ x.2.1 ≤ b) ∨ (x.1.1 = 2 ∧ x.2.1 ≤ min a b)))

/-- Membership criterion for `idealAB n a b` when `a ≤ b`. -/
theorem mem_idealAB_iff {n a b : ℕ} (hab : a ≤ b) (x : Chain 2 × Chain n) :
    x ∈ idealAB n a b ↔ (x.1.1 = 1 ∧ x.2.1 ≤ b) ∨ (x.1.1 = 2 ∧ x.2.1 ≤ a) := by
  change ((x.1.1 = 1 ∧ x.2.1 ≤ b) ∨ (x.1.1 = 2 ∧ x.2.1 ≤ min a b)) ↔ _
  rw [min_eq_left hab]

/-- The two-row Ferrers ideal `P_{n,s} = I(s, n)` in `Chain 2 × Chain n`. -/
def ferrersIdeal (n s : ℕ) : LowerSet (Chain 2 × Chain n) :=
  idealAB n s n

/-- Definitional unfolding of `ferrersIdeal`. -/
lemma ferrersIdeal_def (n s : ℕ) : ferrersIdeal n s = idealAB n s n := rfl

/-- Decidability of membership in `ferrersIdeal n s`. -/
instance instDecidableMemFerrersIdeal (n s : ℕ) (x : Chain 2 × Chain n) :
    Decidable (x ∈ ferrersIdeal n s) :=
  instDecidableMemIdealAB n s n x

/-- Membership criterion for `ferrersIdeal n s` when `s ≤ n`. -/
theorem mem_ferrersIdeal_iff {n s : ℕ} (hsn : s ≤ n) (x : Chain 2 × Chain n) :
    x ∈ ferrersIdeal n s ↔ x.1.1 = 1 ∨ (x.1.1 = 2 ∧ x.2.1 ≤ s) := by
  rw [ferrersIdeal_def, mem_idealAB_iff hsn]
  simp [chain_le x.2]

/-- The poset `[k] × P_{n,s}` modeled as a subtype of `Chain k × (Chain 2 × Chain n)`. -/
abbrev FerrersPoset (k n s : ℕ) : Type :=
  {x : Chain k × (Chain 2 × Chain n) // x.2 ∈ ferrersIdeal n s}

/-- Left boundary sum `\mathcal{L}^k_{n,s}(x) = \sum_{a=0}^s \sum_{b=a}^n \mathcal{N}^k_{(a,b)}(x)`.
-/
noncomputable def LPoly (k n s : ℕ) : ℝ[X] :=
  ∑ a ∈ Finset.Icc 0 s, ∑ b ∈ Finset.Icc a n,
    transferPoly (Chain 2 × Chain n) k (idealAB n a b)

/-- Definitional unfolding of `LPoly`. -/
lemma LPoly_def (k n s : ℕ) :
    LPoly k n s = ∑ a ∈ Finset.Icc 0 s, ∑ b ∈ Finset.Icc a n,
      transferPoly (Chain 2 × Chain n) k (idealAB n a b) := rfl

/-- Right boundary sum `\mathcal{R}^k_{n,s}(x) = \sum_{b=s+1}^n \mathcal{N}^k_{(s+1,b)}(x)`. -/
noncomputable def RPoly (k n s : ℕ) : ℝ[X] :=
  ∑ b ∈ Finset.Icc (s + 1) n, transferPoly (Chain 2 × Chain n) k (idealAB n (s + 1) b)

/-- Definitional unfolding of `RPoly`. -/
lemma RPoly_def (k n s : ℕ) :
    RPoly k n s = ∑ b ∈ Finset.Icc (s + 1) n,
      transferPoly (Chain 2 × Chain n) k (idealAB n (s + 1) b) := rfl

/-! ### Bivariate Row-Refined Polynomial and Diagonal Specialization -/

/-- The row-refined bivariate antichain generating polynomial `\mathcal{F}^k_{n,s}(u, v)`. -/
noncomputable def bivarF (k n s : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∑ A ∈ antichainFinset (FerrersPoset k n s),
    MvPolynomial.X 0 ^ ({x ∈ (A : Set (FerrersPoset k n s)) | x.1.2.1.1 = 1}).ncard *
      MvPolynomial.X 1 ^ ({x ∈ (A : Set (FerrersPoset k n s)) | x.1.2.1.1 = 2}).ncard

/-- Definitional unfolding of `bivarF`. -/
lemma bivarF_def (k n s : ℕ) :
    bivarF k n s = ∑ A ∈ antichainFinset (FerrersPoset k n s),
      MvPolynomial.X 0 ^ ({x ∈ (A : Set (FerrersPoset k n s)) | x.1.2.1.1 = 1}).ncard *
        MvPolynomial.X 1 ^ ({x ∈ (A : Set (FerrersPoset k n s)) | x.1.2.1.1 = 2}).ncard := rfl

/-- The diagonal specialization `f^k_{n,s}(x) = \mathcal{F}^k_{n,s}(x, x)`. -/
noncomputable def diagF (k n s : ℕ) : ℝ[X] :=
  MvPolynomial.eval₂ C (fun _ ↦ X) (bivarF k n s)

/-- Definitional unfolding of `diagF`. -/
lemma diagF_def (k n s : ℕ) :
    diagF k n s = MvPolynomial.eval₂ C (fun _ ↦ X) (bivarF k n s) := rfl

/-- Diagonal specialization `f^k_{n,s}(x)` equals the antichain polynomial of `[k] × P_{n,s}`. -/
theorem diagF_eq_antichainPoly (k n s : ℕ) :
    diagF k n s = antichainPoly (FerrersPoset k n s) := by
  rw [diagF_def, bivarF_def, antichainPoly_def, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, ← pow_add]
  congr 1
  let s1 : Set (FerrersPoset k n s) := {x ∈ (A : Set (FerrersPoset k n s)) | x.1.2.1.1 = 1}
  let s2 : Set (FerrersPoset k n s) := {x ∈ (A : Set (FerrersPoset k n s)) | x.1.2.1.1 = 2}
  have hdisj : Disjoint s1 s2 := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    have h1 : x.1.2.1.1 = 1 := hx1.2
    have h2 : x.1.2.1.1 = 2 := hx2.2
    omega
  have hunion : s1 ∪ s2 = (A : Set (FerrersPoset k n s)) := by
    ext x
    simp only [Set.mem_union, SetLike.mem_coe, s1, s2]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases chain_two_cases x.1.2.1 with h1 | h2
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h2⟩
  have hcard : s1.ncard + s2.ncard = (A : Set (FerrersPoset k n s)).ncard := by
    rw [← hunion, Set.ncard_union_eq hdisj (Set.toFinite s1) (Set.toFinite s2)]
  exact hcard

/-- The constant coefficient of `diagF k n s` is `1`. -/
theorem coeff_zero_diagF (k n s : ℕ) : (diagF k n s).coeff 0 = 1 := by
  rw [diagF_eq_antichainPoly, coeff_antichainPoly_zero]

/-! ### Interlacing and Common Interleavers -/

/-- Nonzero real-rooted interlacing `p \preceq q`: `p` and `q` are nonzero, split over `ℝ`, and
satisfy `p.HasInterlacingRoots q`. -/
def Interlaces (p q : ℝ[X]) : Prop :=
  p ≠ 0 ∧ q ≠ 0 ∧ p.Splits ∧ q.Splits ∧ p.HasInterlacingRoots q

/-- Definitional unfolding of `Interlaces`. -/
lemma interlaces_def (p q : ℝ[X]) :
    Interlaces p q = (p ≠ 0 ∧ q ≠ 0 ∧ p.Splits ∧ q.Splits ∧ p.HasInterlacingRoots q) := rfl

/-- Characterization of `Interlaces`. -/
@[simp, grind =] lemma interlaces_iff (p q : ℝ[X]) :
    Interlaces p q ↔ p ≠ 0 ∧ q ≠ 0 ∧ p.Splits ∧ q.Splits ∧ p.HasInterlacingRoots q := Iff.rfl

/-- Given nonzero splitting polynomials `p` and `q`, `Interlaces p q` reduces to
`p.HasInterlacingRoots q`. -/
theorem interlaces_iff_hasInterlacingRoots {p q : ℝ[X]} (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hp : p.Splits) (hq : q.Splits) : Interlaces p q ↔ p.HasInterlacingRoots q := by
  simp [hp0, hq0, hp, hq]

/-- A polynomial `h` is a common interleaver of `p` and `q` if `p \preceq h` and `q \preceq h`. -/
def IsCommonInterleaver (h p q : ℝ[X]) : Prop :=
  Interlaces p h ∧ Interlaces q h

/-- Definitional unfolding of `IsCommonInterleaver`. -/
lemma isCommonInterleaver_def (h p q : ℝ[X]) :
    IsCommonInterleaver h p q = (Interlaces p h ∧ Interlaces q h) := rfl

/-- Characterization of `IsCommonInterleaver`. -/
@[simp, grind =] lemma isCommonInterleaver_iff (h p q : ℝ[X]) :
    IsCommonInterleaver h p q ↔ Interlaces p h ∧ Interlaces q h := Iff.rfl

/-- Construct `IsCommonInterleaver h p q` from nonzero splitting hypotheses and
`HasInterlacingRoots`. -/
theorem isCommonInterleaver_of_hasInterlacingRoots {h p q : ℝ[X]}
    (hh0 : h ≠ 0) (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hh : h.Splits) (hp : p.Splits) (hq : q.Splits)
    (hph : p.HasInterlacingRoots h) (hqh : q.HasInterlacingRoots h) :
    IsCommonInterleaver h p q :=
  ⟨⟨hp0, hh0, hp, hh, hph⟩, ⟨hq0, hh0, hq, hh, hqh⟩⟩

/-! ### Extended Binomial Coefficients -/

/-- Binomial coefficient `\binom{n}{k}` extended to `k : ℤ`, equal to `0` when `k < 0` or `k > n`.
-/
def chooseZ (n : ℕ) (k : ℤ) : ℕ :=
  if 0 ≤ k then n.choose k.toNat else 0

/-- Definitional unfolding of `chooseZ`. -/
lemma chooseZ_def (n : ℕ) (k : ℤ) : chooseZ n k = if 0 ≤ k then n.choose k.toNat else 0 := rfl

/-- On natural numbers `k : ℕ`, `chooseZ n (k : ℤ)` equals `n.choose k`. -/
@[simp] lemma chooseZ_natCast (n k : ℕ) : chooseZ n (k : ℤ) = n.choose k := by
  simp [chooseZ]

/-- `chooseZ n k` vanishes when `k < 0`. -/
@[simp] lemma chooseZ_of_neg (n : ℕ) {k : ℤ} (hk : k < 0) : chooseZ n k = 0 := by
  simp [chooseZ, not_le.mpr hk]

/-- `chooseZ n k` vanishes when `(n : ℤ) < k`. -/
@[simp] lemma chooseZ_of_gt {n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) : chooseZ n k = 0 := by
  rw [chooseZ_def]
  split_ifs with h0
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · rfl

/-! ### Auxiliary Polynomials and Operators `H`, `J`, `T`, `Q` -/

/-- The polynomial `H_{a,k}(x) = \sum_{q \ge 0} \binom{a}{q} \binom{k}{q} x^q`. -/
noncomputable def HPoly (a k : ℕ) : ℝ[X] :=
  ∑ q ∈ Finset.range (min a k + 1),
    C ((a.choose q * k.choose q : ℕ) : ℝ) * X ^ q

/-- Definitional unfolding of `HPoly`. -/
lemma HPoly_def (a k : ℕ) :
    HPoly a k = ∑ q ∈ Finset.range (min a k + 1),
      C ((a.choose q * k.choose q : ℕ) : ℝ) * X ^ q := rfl

/-- Coefficient formula for `HPoly a k`. -/
theorem coeff_HPoly (a k q : ℕ) :
    (HPoly a k).coeff q = ((a.choose q * k.choose q : ℕ) : ℝ) := by
  rw [HPoly_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hq : q < min a k + 1
  · rw [Finset.sum_eq_single q]
    · simp
    · intro i _ hi
      simp [hi.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hq) hnot
  · have hsum : (∑ i ∈ Finset.range (min a k + 1),
        if q = i then ((a.choose i * k.choose i : ℕ) : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt : i < min a k + 1 := Finset.mem_range.mp hi
      have hne : q ≠ i := by omega
      simp [hne]
    rw [hsum]
    rcases min_lt_iff.mp (by omega : min a k < q) with _ | _
    · have ha : a < q := by omega
      simp [Nat.choose_eq_zero_of_lt ha]
    · have hk : k < q := by omega
      simp [Nat.choose_eq_zero_of_lt hk]

/-- Evaluation of `HPoly a k` at `0` equals `1`. -/
theorem HPoly_eval_zero (a k : ℕ) : (HPoly a k).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_HPoly]
  simp

private lemma coeff_jOpSum (p : ℝ[X]) (m : ℕ) :
    (∑ q ∈ Finset.range (p.natDegree + 1),
        C (p.coeff q / ((q : ℝ) + 1)) * X ^ q).coeff m =
      p.coeff m / ((m : ℝ) + 1) := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : m < p.natDegree + 1
  · rw [Finset.sum_eq_single m]
    · simp
    · intro i _ hi
      simp [hi.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hm) hnot
  · have hsum : (∑ i ∈ Finset.range (p.natDegree + 1),
        if m = i then p.coeff i / ((i : ℝ) + 1) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_lt : i < p.natDegree + 1 := Finset.mem_range.mp hi
      have hne : m ≠ i := by omega
      simp [hne]
    have hdeg : p.natDegree < m := by omega
    rw [hsum, coeff_eq_zero_of_natDegree_lt hdeg, zero_div]

/-- The linear operator `J` mapping `\sum_q p_q x^q` to `\sum_q \frac{p_q}{q + 1} x^q`. -/
noncomputable def JOp : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := ∑ q ∈ Finset.range (p.natDegree + 1), C (p.coeff q / ((q : ℝ) + 1)) * X ^ q
  map_add' p₁ p₂ := by
    ext m
    rw [coeff_add, coeff_jOpSum, coeff_jOpSum, coeff_jOpSum, coeff_add, add_div]
  map_smul' c p := by
    ext m
    rw [RingHom.id_apply, coeff_jOpSum, smul_eq_C_mul, smul_eq_C_mul, coeff_C_mul, coeff_C_mul,
      coeff_jOpSum, mul_div_assoc]

/-- Explicit summation formula for `JOp p`. -/
lemma JOp_apply (p : ℝ[X]) :
    JOp p = ∑ q ∈ Finset.range (p.natDegree + 1), C (p.coeff q / ((q : ℝ) + 1)) * X ^ q := rfl

/-- Coefficient formula for `JOp p`. -/
theorem coeff_JOp (p : ℝ[X]) (q : ℕ) : (JOp p).coeff q = p.coeff q / ((q : ℝ) + 1) :=
  coeff_jOpSum p q

/-- The linear operator `T = I - J` mapping `\sum_q p_q x^q` to
`\sum_q \frac{q}{q + 1} p_q x^q`. -/
noncomputable def TOp : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  LinearMap.id - JOp

/-- Definitional unfolding of `TOp`. -/
lemma TOp_def : TOp = LinearMap.id - JOp := rfl

/-- Evaluation formula for `TOp p`. -/
lemma TOp_apply (p : ℝ[X]) : TOp p = p - JOp p := rfl

/-- Coefficient formula for `TOp p`. -/
theorem coeff_TOp (p : ℝ[X]) (q : ℕ) :
    (TOp p).coeff q = (q : ℝ) / ((q : ℝ) + 1) * p.coeff q := by
  rw [TOp_apply, coeff_sub, coeff_JOp]
  have hne : (q : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The polynomial `Q_{a,k} = J(H_{a,k})`. -/
noncomputable def QPoly (a k : ℕ) : ℝ[X] :=
  JOp (HPoly a k)

/-- Definitional unfolding of `QPoly`. -/
lemma QPoly_def (a k : ℕ) : QPoly a k = JOp (HPoly a k) := rfl

/-- Coefficient formula for `QPoly a k`. -/
theorem coeff_QPoly (a k q : ℕ) :
    (QPoly a k).coeff q = ((a.choose q * k.choose q : ℕ) : ℝ) / ((q : ℝ) + 1) := by
  rw [QPoly_def, coeff_JOp, coeff_HPoly]

/-- Evaluation of `QPoly a k` at `0` equals `1`. -/
theorem QPoly_eval_zero (a k : ℕ) : (QPoly a k).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_QPoly]
  simp

/-- Algebraic identity `(X * JOp p)' = p`. -/
theorem derivative_X_mul_JOp (p : ℝ[X]) : (X * JOp p).derivative = p := by
  ext q
  rw [coeff_derivative, coeff_X_mul, coeff_JOp]
  exact div_mul_cancel₀ (p.coeff q) (by positivity)

/-- Integral representation `(JOp p).eval x = x⁻¹ * \int_0^x p(w) \, \mathrm{d}w` for `x ≠ 0`. -/
theorem eval_JOp_eq_integral (p : ℝ[X]) {x : ℝ} (hx : x ≠ 0) :
    (JOp p).eval x = x⁻¹ * ∫ w in (0 : ℝ)..x, p.eval w := by
  have hderiv : ∀ w ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun t : ℝ ↦ (X * JOp p).eval t) (p.eval w) w := fun w _ ↦ by
    have hw := (X * JOp p).hasDerivAt w
    rw [derivative_X_mul_JOp] at hw
    exact hw
  have hint : IntervalIntegrable (fun w : ℝ ↦ p.eval w) MeasureTheory.volume 0 x :=
    p.differentiable.continuous.intervalIntegrable 0 x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [eval_mul, eval_X, zero_mul, sub_zero] at hftc
  rw [hftc, inv_mul_cancel_left₀ hx]

/-! ### Pick Functions -/

/-- A function `f : ℂ → ℂ` is a Pick function if it is holomorphic on the open upper half-plane
`{z : ℂ | 0 < z.im}` and maps the open upper half-plane into itself. -/
def IsPickFunction (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f {z : ℂ | 0 < z.im} ∧ ∀ z : ℂ, 0 < z.im → 0 < (f z).im

/-- Definitional unfolding of `IsPickFunction`. -/
lemma isPickFunction_def (f : ℂ → ℂ) :
    IsPickFunction f =
      (DifferentiableOn ℂ f {z : ℂ | 0 < z.im} ∧ ∀ z : ℂ, 0 < z.im → 0 < (f z).im) := rfl

/-- Characterization of `IsPickFunction`. -/
@[simp, grind =] lemma isPickFunction_iff (f : ℂ → ℂ) :
    IsPickFunction f ↔
      DifferentiableOn ℂ f {z : ℂ | 0 < z.im} ∧ ∀ z : ℂ, 0 < z.im → 0 < (f z).im := Iff.rfl

/-- A Pick function is differentiable on the open upper half-plane. -/
lemma IsPickFunction.differentiableOn {f : ℂ → ℂ} (hf : IsPickFunction f) :
    DifferentiableOn ℂ f {z : ℂ | 0 < z.im} := hf.1

/-- A Pick function maps points of positive imaginary part to points of positive imaginary part. -/
lemma IsPickFunction.im_pos {f : ℂ → ℂ} (hf : IsPickFunction f) {z : ℂ} (hz : 0 < z.im) :
    0 < (f z).im := hf.2 z hz

/-- Non-vacuity witness: the identity function is a Pick function. -/
theorem isPickFunction_id : IsPickFunction id :=
  ⟨differentiableOn_id, fun _ hz ↦ hz⟩

/-- Non-tautology witness: the zero function is not a Pick function. -/
theorem not_isPickFunction_zero : ¬ IsPickFunction (fun _ : ℂ ↦ 0) :=
  fun h ↦ lt_irrefl (0 : ℝ) (h.im_pos (z := Complex.I) (by simp))

end Papers.arxiv_2609_25717
