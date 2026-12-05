module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patthadon Tantiameorn, Grittin Nuntasombat,
   Jittat Fakcharoenphol, "An Improved Linear Extractable Sketch Data Structure for Flow Count
   Statistics", arXiv:2607.20830, https://arxiv.org/abs/2607.20830, DOI:
   https://doi.org/10.1109/ICSEC67360.2025.11298010. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2607_20830.Extraction

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.2 Solvability Models, Assumption, and Counterexamples

Formalizes the probability models and Assumption of Section 4.2 (`main.tex` lines 295–348) of
Patthadon Tantiameorn, Grittin Nuntasombat, and Jittat Fakcharoenphol, *An Improved Linear
Extractable Sketch Data Structure for Flow Count Statistics* (`arXiv:2607.20830`), and proves
two compiling counterexamples under standard Lean axioms:

1. **Literal fixed-sets counterexample (`fixedSets_lemma_counterexample`)**: Under the literal
   statement of Section 4.2 (`main.tex:299`, `main.tex:306–309`), where disjoint `L`-element
   subsets `P_1, ..., P_k ⊆ ZMod p \ {0}` are fixed and row `r` entries are chosen uniformly
   from `P_r`, taking `k = 2`, `L = 2`, any prime `p ≥ 37`, and `P_1 = {1, 2}`, `P_2 = {3, 6}`
   satisfies all standing hypotheses and satisfies the Assumption vacuously with probability `0`,
   yet `Pr[M is full-rank] = 5 / 8 < 1 - C(2, 2) / 2^2 - 2^2 / (p - 2^2)`.
2. **Three-by-three two-constant-rows counterexample (`k3_L3_twoConstRows_counterexample`)**:
   For `k = 3`, `L = 3`, and every prime `p > 1467`, even when `P_1, P_2, P_3` are drawn
   uniformly at random as disjoint `3`-subsets of `(ZMod p)ˣ` (and likewise for every fixed
   valid choice of `P_1, P_2, P_3`), the two-constant-rows patterns yield `162` additional
   identically singular matrices beyond the `2133` equal-column matrices, giving
   `Pr[M is full-rank] ≤ 644 / 729 < 1 - C(3, 2) / 3^3 - 2^3 / (p - 3^2)` and showing that
   the Assumption event `HasAffineColDep` has probability at least `162 / 19683 = 2 / 243`
   independently of `p`.
-/

public section

namespace Papers.arxiv_2607_20830

/-! ## Section 4.2 Probability Spaces and Assumption -/

/-- Standing hypotheses on the row coefficient sets `P_1, ..., P_k ⊆ ZMod p \ {0}`
(`main.tex` Section 4.2, line 299): each `P r` has cardinality `L`, contains only nonzero
elements, and the sets `P r` are pairwise disjoint. -/
def ValidCoeffSets {p k : ℕ} (L : ℕ) (P : Fin k → Finset (ZMod p)) : Prop :=
  (∀ r : Fin k, (P r).card = L) ∧
  (∀ r : Fin k, ∀ x ∈ P r, x ≠ 0) ∧
  Pairwise fun r₁ r₂ ↦ Disjoint (P r₁) (P r₂)

/-- If `1 ≤ L` and `ValidCoeffSets L P`, then `candidateMatrices P` is nonempty. -/
theorem candidateMatrices_nonempty_of_valid {p k L : ℕ} {P : Fin k → Finset (ZMod p)}
    (hL : 1 ≤ L) (hP : ValidCoeffSets L P) : (candidateMatrices P).Nonempty := by
  rw [← Finset.card_pos, card_candidateMatrices P hP.1]
  exact Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))

/-- Uniform probability distribution on `candidateMatrices P` for fixed row sets `P`
(literal model of `main.tex` Section 4.2, line 299). -/
noncomputable def fixedSetsPMF {p k : ℕ} (P : Fin k → Finset (ZMod p))
    (hne : (candidateMatrices P).Nonempty) : PMF (Matrix (Fin k) (Fin k) (ZMod p)) :=
  Cslib.Probability.PMF.uniformOfFinset (candidateMatrices P) hne

/-- Sample space for the Random-Sets Model (`main.tex` Section 4.2, line 339): an index matrix
`U : Fin k × Fin k → Fin L` paired with an injection `φ : Fin k × Fin L ↪ (ZMod p)ˣ` defining
pairwise disjoint random `L`-element row sets `P_r = {φ (r, u) | u : Fin L}`. -/
abbrev RandomSetsSample (k L p : ℕ) : Type :=
  (Fin k × Fin k → Fin L) × (Fin k × Fin L ↪ (ZMod p)ˣ)

/-- Matrix `M(U, φ)` obtained by setting entry `(r, t)` to `φ (r, U (r, t))` in `ZMod p`. -/
def randomMatrix {k L p : ℕ} (U : Fin k × Fin k → Fin L)
    (φ : Fin k × Fin L ↪ (ZMod p)ˣ) : Matrix (Fin k) (Fin k) (ZMod p) :=
  Matrix.of fun r t ↦ (φ (r, U (r, t)) : ZMod p)

@[simp]
theorem randomMatrix_apply {k L p : ℕ} (U : Fin k × Fin k → Fin L)
    (φ : Fin k × Fin L ↪ (ZMod p)ˣ) (r t : Fin k) :
    randomMatrix U φ r t = (φ (r, U (r, t)) : ZMod p) := by
  simp [randomMatrix]

/-- Row coefficient sets `P_r = {φ (r, u) | u : Fin L}` induced by an injection `φ`. -/
def coeffSetsOfEmbedding {k L p : ℕ} (φ : Fin k × Fin L ↪ (ZMod p)ˣ) :
    Fin k → Finset (ZMod p) :=
  fun r ↦ Finset.univ.image fun u : Fin L ↦ (φ (r, u) : ZMod p)

/-- Every injection `φ : Fin k × Fin L ↪ (ZMod p)ˣ` induces valid disjoint nonzero row sets of
cardinality `L`. -/
theorem validCoeffSets_of_embedding {k L p : ℕ} [Fact p.Prime]
    (φ : Fin k × Fin L ↪ (ZMod p)ˣ) :
    ValidCoeffSets L (coeffSetsOfEmbedding φ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rw [coeffSetsOfEmbedding, Finset.card_image_of_injective]
    · simp
    · intro u₁ u₂ hu
      have hunit : φ (r, u₁) = φ (r, u₂) := Units.ext hu
      exact congrArg Prod.snd (φ.injective hunit)
  · intro r x hx
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    exact (φ (r, u)).ne_zero
  · intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨u₂, _, hxu⟩ := Finset.mem_image.mp hx₂
    have hunit : φ (r₂, u₂) = φ (r₁, u₁) := Units.ext hxu
    exact hne (congrArg Prod.fst (φ.injective hunit)).symm

/-- Nonemptiness of `RandomSetsSample k L p` whenever `1 ≤ L` and `k * L ≤ p - 1` for prime `p`. -/
theorem nonempty_randomSetsSample {k L p : ℕ} [Fact p.Prime]
    (hL : 1 ≤ L) (hkl : k * L ≤ p - 1) :
    Nonempty (RandomSetsSample k L p) := by
  have hcard : Fintype.card (Fin k × Fin L) ≤ Fintype.card (ZMod p)ˣ := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card_units]
    exact hkl
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨⟨fun _ ↦ ⟨0, by omega⟩, φ⟩⟩

/-- Uniform probability distribution on `RandomSetsSample k L p`. -/
noncomputable def randomSetsPMF (k L p : ℕ) [Fact p.Prime]
    [Nonempty (RandomSetsSample k L p)] :
    PMF (RandomSetsSample k L p) :=
  Cslib.Probability.PMF.uniformOfFintype (RandomSetsSample k L p)

/-- Characterization of `randomSetsPMF` as `Cslib.Probability.PMF.uniformOfFintype`. -/
theorem randomSetsPMF_eq_uniform (k L p : ℕ) [Fact p.Prime]
    [Nonempty (RandomSetsSample k L p)] :
    randomSetsPMF k L p = Cslib.Probability.PMF.uniformOfFintype (RandomSetsSample k L p) := by
  rfl

/-- The affine column-dependence event from the Assumption in `main.tex` Section 4.2 (line 304):
there exists a column index `i : Fin k` such that columns `0, ..., i - 1` are linearly
independent and column `i` is a linear combination `∑ j < i, α_j C_j` with (1) at least two
nonzero coefficients `α_{j₁}, α_{j₂}` and (2) `∑ j < i, α_j = 1` modulo `p`. -/
def HasAffineColDep {p k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod p)) : Prop :=
  ∃ (i : Fin k) (α : Fin i.1 → ZMod p),
    LinearIndependent (ZMod p) (fun j : Fin i.1 ↦ fun r : Fin k ↦ M r ⟨j.1, j.2.trans i.2⟩) ∧
    (∀ r : Fin k, (∑ j : Fin i.1, α j * M r ⟨j.1, j.2.trans i.2⟩) = M r i) ∧
    (∃ j₁ j₂ : Fin i.1, j₁ ≠ j₂ ∧ α j₁ ≠ 0 ∧ α j₂ ≠ 0) ∧
    (∑ j : Fin i.1, α j = 1)

/-- Characterization of `HasAffineColDep`. -/
theorem hasAffineColDep_iff {p k : ℕ} (M : Matrix (Fin k) (Fin k) (ZMod p)) :
    HasAffineColDep M ↔
      ∃ (i : Fin k) (α : Fin i.1 → ZMod p),
        LinearIndependent (ZMod p) (fun j : Fin i.1 ↦ fun r : Fin k ↦ M r ⟨j.1, j.2.trans i.2⟩) ∧
        (∀ r : Fin k, (∑ j : Fin i.1, α j * M r ⟨j.1, j.2.trans i.2⟩) = M r i) ∧
        (∃ j₁ j₂ : Fin i.1, j₁ ≠ j₂ ∧ α j₁ ≠ 0 ∧ α j₂ ≠ 0) ∧
        (∑ j : Fin i.1, α j = 1) := by
  rfl

/-- For `k = 2`, `HasAffineColDep` is identically false because every column index `i : Fin 2`
has at most one preceding column (`i.1 ≤ 1`), so two distinct nonzero coefficients `α_{j₁},
α_{j₂}` cannot exist. -/
theorem not_hasAffineColDep_two {p : ℕ} (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ¬ HasAffineColDep M := by
  rintro ⟨i, α, _, _, ⟨j₁, j₂, hne, _, _⟩, _⟩
  exact hne (Fin.ext (by omega))

/-- For `k = 2`, the Assumption event has probability `0` under any distribution on `2 × 2`
matrices over `ZMod p`. -/
theorem prob_hasAffineColDep_two_eq_zero {p : ℕ}
    (μ : PMF (Matrix (Fin 2) (Fin 2) (ZMod p))) :
    (μ.toOuterMeasure {M | HasAffineColDep M}).toReal = 0 := by
  have hempty : {M : Matrix (Fin 2) (Fin 2) (ZMod p) | HasAffineColDep M} = ∅ := by
    ext M
    simp [not_hasAffineColDep_two M]
  simp [hempty]

/-! ## Counterexample 1: Literal Fixed-Sets Lemma Fails at `k = 2, L = 2, p ≥ 37` -/

/-- Counterexample row coefficient sets `P_1 = {1, 2}` and `P_2 = {3, 6}` in `ZMod p`. -/
def counterexampleSetsTwo (p : ℕ) : Fin 2 → Finset (ZMod p) :=
  fun r ↦ if r = 0 then {(1 : ZMod p), 2} else {(3 : ZMod p), 6}

private theorem counterexampleSetsTwo_zero (p : ℕ) :
    counterexampleSetsTwo p 0 = {(1 : ZMod p), 2} := by
  simp [counterexampleSetsTwo]

private theorem counterexampleSetsTwo_one (p : ℕ) :
    counterexampleSetsTwo p 1 = {(3 : ZMod p), 6} := by
  simp [counterexampleSetsTwo]

private theorem natCast_ne_of_lt (p a b : ℕ) (ha : a < p) (hb : b < p) (hab : a ≠ b) :
    (a : ZMod p) ≠ (b : ZMod p) := by
  intro heq
  have : NeZero p := ⟨by omega⟩
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact hab hval

private theorem natCast_eq_iff_of_lt (p a b : ℕ) (ha : a < p) (hb : b < p) :
    (a : ZMod p) = (b : ZMod p) ↔ a = b := by
  constructor
  · intro h
    by_contra hne
    exact natCast_ne_of_lt p a b ha hb hne h
  · intro h
    rw [h]

/-- `counterexampleSetsTwo p` satisfies all standing hypotheses (`ValidCoeffSets 2`) for every
prime `p ≥ 7`. -/
theorem validCoeffSets_counterexampleSetsTwo {p : ℕ} (hp : 7 ≤ p) :
    ValidCoeffSets 2 (counterexampleSetsTwo p) := by
  have h12 : (1 : ZMod p) ≠ 2 := by
    simpa using natCast_ne_of_lt p 1 2 (by omega) (by omega) (by omega)
  have h36 : (3 : ZMod p) ≠ 6 := by
    simpa using natCast_ne_of_lt p 3 6 (by omega) (by omega) (by omega)
  have h10 : (1 : ZMod p) ≠ 0 := by
    simpa using natCast_ne_of_lt p 1 0 (by omega) (by omega) (by omega)
  have h20 : (2 : ZMod p) ≠ 0 := by
    simpa using natCast_ne_of_lt p 2 0 (by omega) (by omega) (by omega)
  have h30 : (3 : ZMod p) ≠ 0 := by
    simpa using natCast_ne_of_lt p 3 0 (by omega) (by omega) (by omega)
  have h60 : (6 : ZMod p) ≠ 0 := by
    simpa using natCast_ne_of_lt p 6 0 (by omega) (by omega) (by omega)
  have h13 : (1 : ZMod p) ≠ 3 := by
    simpa using natCast_ne_of_lt p 1 3 (by omega) (by omega) (by omega)
  have h16 : (1 : ZMod p) ≠ 6 := by
    simpa using natCast_ne_of_lt p 1 6 (by omega) (by omega) (by omega)
  have h23 : (2 : ZMod p) ≠ 3 := by
    simpa using natCast_ne_of_lt p 2 3 (by omega) (by omega) (by omega)
  have h26 : (2 : ZMod p) ≠ 6 := by
    simpa using natCast_ne_of_lt p 2 6 (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two]
    exact ⟨by rw [counterexampleSetsTwo_zero]; exact Finset.card_pair h12,
      by rw [counterexampleSetsTwo_one]; exact Finset.card_pair h36⟩
  · rw [Fin.forall_fin_two]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [counterexampleSetsTwo_zero, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [counterexampleSetsTwo_one, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  · intro r₁ r₂ hne
    have h01 : Disjoint (counterexampleSetsTwo p 0) (counterexampleSetsTwo p 1) := by
      rw [counterexampleSetsTwo_zero, counterexampleSetsTwo_one, Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
      · exact h13 h
      · exact h16 h
      · exact h23 h
      · exact h26 h
    have hfin2 : ∀ r : Fin 2, r = 0 ∨ r = 1 := fun r ↦ by
      rw [← Fin.val_eq_zero_iff]
      have := r.2
      by_cases h0 : r.1 = 0
      · exact Or.inl h0
      · exact Or.inr (Fin.ext (by omega))
    rcases hfin2 r₁ with rfl | rfl <;> rcases hfin2 r₂ with rfl | rfl
    · exact (hne rfl).elim
    · exact h01
    · exact h01.symm
    · exact (hne rfl).elim

private def bitToNatRow0 (b : Bool) : ℕ := if b then 2 else 1
private def bitToNatRow1 (b : Bool) : ℕ := if b then 6 else 3

private def bitsToMat (p : ℕ) (x : Bool × Bool × Bool × Bool) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.of fun r t ↦
    match r, t with
    | 0, 0 => (bitToNatRow0 x.1 : ZMod p)
    | 0, 1 => (bitToNatRow0 x.2.1 : ZMod p)
    | 1, 0 => (bitToNatRow1 x.2.2.1 : ZMod p)
    | 1, 1 => (bitToNatRow1 x.2.2.2 : ZMod p)

private theorem det_bitsToMat_ne_zero_iff {p : ℕ} (hp : 13 ≤ p)
    (x : Bool × Bool × Bool × Bool) :
    (bitsToMat p x).det ≠ 0 ↔
      bitToNatRow0 x.1 * bitToNatRow1 x.2.2.2 ≠
        bitToNatRow0 x.2.1 * bitToNatRow1 x.2.2.1 := by
  have hdet : (bitsToMat p x).det =
      ((bitToNatRow0 x.1 * bitToNatRow1 x.2.2.2 : ℕ) : ZMod p) -
      ((bitToNatRow0 x.2.1 * bitToNatRow1 x.2.2.1 : ℕ) : ZMod p) := by
    rw [Matrix.det_fin_two]
    simp [bitsToMat]
  have hlt1 : bitToNatRow0 x.1 * bitToNatRow1 x.2.2.2 < p := by
    have h0 : bitToNatRow0 x.1 ≤ 2 := by cases x.1 <;> simp [bitToNatRow0]
    have h1 : bitToNatRow1 x.2.2.2 ≤ 6 := by cases x.2.2.2 <;> simp [bitToNatRow1]
    nlinarith
  have hlt2 : bitToNatRow0 x.2.1 * bitToNatRow1 x.2.2.1 < p := by
    have h0 : bitToNatRow0 x.2.1 ≤ 2 := by cases x.2.1 <;> simp [bitToNatRow0]
    have h1 : bitToNatRow1 x.2.2.1 ≤ 6 := by cases x.2.2.1 <;> simp [bitToNatRow1]
    nlinarith
  rw [hdet, sub_ne_zero, not_iff_not]
  exact natCast_eq_iff_of_lt p _ _ hlt1 hlt2

/-- Disproof of the literal fixed-sets Lemma (`main.tex` Section 4.2, lines 299 and 306–309):
for `k = 2`, `L = 2`, every prime `p ≥ 37`, and `P = counterexampleSetsTwo p`, all standing
hypotheses hold, the Assumption event `HasAffineColDep` has probability `0`, yet the full-rank
probability equals `5 / 8`, which is strictly smaller than `1 - C(2, 2) / 2^2 - 2^2 / (p - 2^2)`.
-/
theorem fixedSets_lemma_counterexample {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) :
    let P := counterexampleSetsTwo p
    let hvalid := validCoeffSets_counterexampleSetsTwo (by omega : 7 ≤ p)
    let hne := candidateMatrices_nonempty_of_valid (by omega : 1 ≤ 2) hvalid
    ValidCoeffSets 2 P ∧
    ((fixedSetsPMF P hne).toOuterMeasure {M | HasAffineColDep M}).toReal = 0 ∧
    ((fixedSetsPMF P hne).toOuterMeasure {M | M.rank = 2}).toReal = 5 / 8 ∧
    ((fixedSetsPMF P hne).toOuterMeasure {M | M.rank = 2}).toReal <
      1 - (Nat.choose 2 2 : ℝ) / (2 : ℝ) ^ 2 - (2 : ℝ) ^ 2 / ((p : ℝ) - (2 : ℝ) ^ 2) := by
  classical
  intro P hvalid hne
  have h12 : (1 : ZMod p) ≠ 2 := by
    simpa using natCast_ne_of_lt p 1 2 (by omega) (by omega) (by omega)
  have h36 : (3 : ZMod p) ≠ 6 := by
    simpa using natCast_ne_of_lt p 3 6 (by omega) (by omega) (by omega)
  have hinj : Function.Injective (bitsToMat p) := by
    intro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ h
    have h00 : (bitToNatRow0 a1 : ZMod p) = bitToNatRow0 b1 := congrFun (congrFun h 0) 0
    have h01 : (bitToNatRow0 a2 : ZMod p) = bitToNatRow0 b2 := congrFun (congrFun h 0) 1
    have h10 : (bitToNatRow1 a3 : ZMod p) = bitToNatRow1 b3 := congrFun (congrFun h 1) 0
    have h11 : (bitToNatRow1 a4 : ZMod p) = bitToNatRow1 b4 := congrFun (congrFun h 1) 1
    have hb0 : ∀ u v, (bitToNatRow0 u : ZMod p) = bitToNatRow0 v → u = v := by
      intro u v huv
      cases u <;> cases v
      · rfl
      · exact (h12 (by simpa [bitToNatRow0] using huv)).elim
      · exact (h12 (by simpa [bitToNatRow0] using huv.symm)).elim
      · rfl
    have hb1 : ∀ u v, (bitToNatRow1 u : ZMod p) = bitToNatRow1 v → u = v := by
      intro u v huv
      cases u <;> cases v
      · rfl
      · exact (h36 (by simpa [bitToNatRow1] using huv)).elim
      · exact (h36 (by simpa [bitToNatRow1] using huv.symm)).elim
      · rfl
    exact Prod.ext (hb0 _ _ h00) (Prod.ext (hb0 _ _ h01) (Prod.ext (hb1 _ _ h10) (hb1 _ _ h11)))
  have himage : Finset.univ.image (bitsToMat p) = candidateMatrices P := by
    ext M
    rw [Finset.mem_image, mem_candidateMatrices]
    constructor
    · rintro ⟨⟨b00, b01, b10, b11⟩, _, rfl⟩
      rw [Fin.forall_fin_two]
      constructor <;> rw [Fin.forall_fin_two] <;> constructor
      · rw [show P 0 = {1, 2} from counterexampleSetsTwo_zero p]
        cases b00 <;> simp [bitsToMat, bitToNatRow0]
      · rw [show P 0 = {1, 2} from counterexampleSetsTwo_zero p]
        cases b01 <;> simp [bitsToMat, bitToNatRow0]
      · rw [show P 1 = {3, 6} from counterexampleSetsTwo_one p]
        cases b10 <;> simp [bitsToMat, bitToNatRow1]
      · rw [show P 1 = {3, 6} from counterexampleSetsTwo_one p]
        cases b11 <;> simp [bitsToMat, bitToNatRow1]
    · intro hM
      have h00 : M 0 0 = 1 ∨ M 0 0 = 2 := by
        have h := hM 0 0
        rw [show P 0 = {1, 2} from counterexampleSetsTwo_zero p,
          Finset.mem_insert, Finset.mem_singleton] at h
        exact h
      have h01 : M 0 1 = 1 ∨ M 0 1 = 2 := by
        have h := hM 0 1
        rw [show P 0 = {1, 2} from counterexampleSetsTwo_zero p,
          Finset.mem_insert, Finset.mem_singleton] at h
        exact h
      have h10 : M 1 0 = 3 ∨ M 1 0 = 6 := by
        have h := hM 1 0
        rw [show P 1 = {3, 6} from counterexampleSetsTwo_one p,
          Finset.mem_insert, Finset.mem_singleton] at h
        exact h
      have h11 : M 1 1 = 3 ∨ M 1 1 = 6 := by
        have h := hM 1 1
        rw [show P 1 = {3, 6} from counterexampleSetsTwo_one p,
          Finset.mem_insert, Finset.mem_singleton] at h
        exact h
      let x : Bool × Bool × Bool × Bool :=
        (decide (M 0 0 = 2), decide (M 0 1 = 2), decide (M 1 0 = 6), decide (M 1 1 = 6))
      refine ⟨x, Finset.mem_univ _, ?_⟩
      ext r t
      fin_cases r <;> fin_cases t
      · rcases h00 with h | h <;> simp [x, bitsToMat, bitToNatRow0, h, h12]
      · rcases h01 with h | h <;> simp [x, bitsToMat, bitToNatRow0, h, h12]
      · rcases h10 with h | h <;> simp [x, bitsToMat, bitToNatRow1, h, h36]
      · rcases h11 with h | h <;> simp [x, bitsToMat, bitToNatRow1, h, h36]
  have hcard_tot : (candidateMatrices P).card = 16 := by
    rw [card_candidateMatrices P hvalid.1]
    norm_num
  have hcard_full :
      ((candidateMatrices P).filter (fun M ↦ M.rank = 2)).card = 10 := by
    rw [← himage, Finset.filter_image, Finset.card_image_of_injective _ hinj]
    have hfilt :
        Finset.univ.filter (fun x : Bool × Bool × Bool × Bool ↦ (bitsToMat p x).rank = 2) =
        Finset.univ.filter (fun x : Bool × Bool × Bool × Bool ↦
          bitToNatRow0 x.1 * bitToNatRow1 x.2.2.2 ≠
            bitToNatRow0 x.2.1 * bitToNatRow1 x.2.2.1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        FlowSketch.fullRank_iff_det_ne_zero]
      exact det_bitsToMat_ne_zero_iff (by omega) x
    rw [hfilt]
    decide
  have hprob :
      ((fixedSetsPMF P hne).toOuterMeasure {M | M.rank = 2}).toReal = 5 / 8 := by
    rw [fixedSetsPMF, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
    have hf : ((candidateMatrices P).filter (· ∈ {M | M.rank = 2})).card = 10 := by
      simpa using hcard_full
    rw [hf, hcard_tot]
    norm_num
  have hlt : (5 : ℝ) / 8 <
      1 - (Nat.choose 2 2 : ℝ) / (2 : ℝ) ^ 2 - (2 : ℝ) ^ 2 / ((p : ℝ) - (2 : ℝ) ^ 2) := by
    have hpR : (37 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hden : (0 : ℝ) < (p : ℝ) - 4 := by linarith
    have hfrac : (4 : ℝ) / ((p : ℝ) - 4) < 1 / 8 := by
      rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 8)]
      linarith
    norm_num [Nat.choose]
    linarith
  exact ⟨hvalid, prob_hasAffineColDep_two_eq_zero _, hprob, hprob ▸ hlt⟩

/-- Concrete standing-hypothesis non-vacuity witness at `p = 37` for
`fixedSets_lemma_counterexample`. -/
theorem fixedSets_lemma_counterexample_p37 :
    have : Fact (Nat.Prime 37) := ⟨by decide⟩
    let P := counterexampleSetsTwo 37
    let hvalid := validCoeffSets_counterexampleSetsTwo (by omega : 7 ≤ 37)
    let hne := candidateMatrices_nonempty_of_valid (by omega : 1 ≤ 2) hvalid
    ValidCoeffSets 2 P ∧
    ((fixedSetsPMF P hne).toOuterMeasure {M | M.rank = 2}).toReal <
      1 - (Nat.choose 2 2 : ℝ) / (2 : ℝ) ^ 2 - (2 : ℝ) ^ 2 / ((37 : ℝ) - (2 : ℝ) ^ 2) := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  have h := fixedSets_lemma_counterexample (p := 37) (by omega)
  exact ⟨h.1, h.2.2.2⟩

/-! ## Counterexample 2: `k = 3, L = 3` Two-Constant-Rows Refutation -/

/-- Index matrix `U : Fin k × Fin k → Fin L` has two equal columns. -/
def HasEqualCols {k L : ℕ} (U : Fin k × Fin k → Fin L) : Prop :=
  ∃ t₁ t₂ : Fin k, t₁ ≠ t₂ ∧ ∀ r : Fin k, U (r, t₁) = U (r, t₂)

/-- Characterization of `HasEqualCols`. -/
theorem hasEqualCols_iff {k L : ℕ} (U : Fin k × Fin k → Fin L) :
    HasEqualCols U ↔ ∃ t₁ t₂ : Fin k, t₁ ≠ t₂ ∧ ∀ r : Fin k, U (r, t₁) = U (r, t₂) := by
  rfl

/-- Index matrix `U : Fin 3 × Fin 3 → Fin 3` with two constant rows and a permutation on the
remaining row `r₀`. -/
private def twoConstRowPattern (r₀ : Fin 3) (a b : Fin 3) (σ : Equiv.Perm (Fin 3)) :
    Fin 3 × Fin 3 → Fin 3 :=
  fun rc ↦
    match r₀ with
    | 0 => if rc.1 = 0 then σ rc.2 else if rc.1 = 1 then a else b
    | 1 => if rc.1 = 1 then σ rc.2 else if rc.1 = 0 then a else b
    | 2 => if rc.1 = 2 then σ rc.2 else if rc.1 = 0 then a else b

private theorem twoConstRowPattern_injective :
    Function.Injective (fun x : Fin 3 × Fin 3 × Fin 3 × Equiv.Perm (Fin 3) ↦
      twoConstRowPattern x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  intro ⟨r₁, a₁, b₁, σ₁⟩ ⟨r₂, a₂, b₂, σ₂⟩ h
  dsimp only at h
  have hrow_ne : ∀ r a b (σ : Equiv.Perm (Fin 3)),
      twoConstRowPattern r a b σ (r, 0) ≠ twoConstRowPattern r a b σ (r, 1) := by
    intro r a b σ heq
    fin_cases r <;> simp only [twoConstRowPattern] at heq <;>
      exact (by decide : (0 : Fin 3) ≠ 1) (σ.injective heq)
  have hrow_const : ∀ r a b (σ : Equiv.Perm (Fin 3)) (r' : Fin 3), r' ≠ r →
      twoConstRowPattern r a b σ (r', 0) = twoConstRowPattern r a b σ (r', 1) := by
    intro r a b σ r' hne
    fin_cases r <;> fin_cases r' <;> simp [twoConstRowPattern] at hne ⊢
  have hr : r₁ = r₂ := by
    by_contra hne
    have hc := hrow_const r₂ a₂ b₂ σ₂ r₁ hne
    rw [← congrFun h (r₁, 0), ← congrFun h (r₁, 1)] at hc
    exact hrow_ne r₁ a₁ b₁ σ₁ hc
  subst hr
  have hσ : σ₁ = σ₂ := by
    apply Equiv.ext
    intro t
    have ht := congrFun h (r₁, t)
    fin_cases r₁ <;> simpa [twoConstRowPattern] using ht
  subst hσ
  have hab : a₁ = a₂ ∧ b₁ = b₂ := by
    fin_cases r₁
    · exact ⟨by simpa [twoConstRowPattern] using congrFun h (1, 0),
        by simpa [twoConstRowPattern] using congrFun h (2, 0)⟩
    · exact ⟨by simpa [twoConstRowPattern] using congrFun h (0, 0),
        by simpa [twoConstRowPattern] using congrFun h (2, 0)⟩
    · exact ⟨by simpa [twoConstRowPattern] using congrFun h (0, 0),
        by simpa [twoConstRowPattern] using congrFun h (1, 0)⟩
  exact Prod.ext rfl (Prod.ext hab.1 (Prod.ext hab.2 rfl))

private theorem not_hasEqualCols_twoConstRowPattern (r₀ a b : Fin 3) (σ : Equiv.Perm (Fin 3)) :
    ¬ HasEqualCols (twoConstRowPattern r₀ a b σ) := by
  rintro ⟨t₁, t₂, hne, heq⟩
  have hr₀ := heq r₀
  fin_cases r₀ <;> simp only [twoConstRowPattern] at hr₀ <;>
    exact hne (σ.injective hr₀)

private theorem det_zero_of_twoConstRowPattern {p : ℕ} (f : Fin 3 → Fin 3 → ZMod p)
    (r₀ a b : Fin 3) (σ : Equiv.Perm (Fin 3)) :
    (Matrix.of fun r t ↦ f r (twoConstRowPattern r₀ a b σ (r, t))).det = 0 := by
  rw [Matrix.det_fin_three]
  fin_cases r₀
  · simp [twoConstRowPattern]
  · simp [twoConstRowPattern]; ring
  · simp [twoConstRowPattern]

private theorem det_zero_of_hasEqualCols {p k : ℕ} (f : Fin k → Fin k → ZMod p)
    {U : Fin k × Fin k → Fin k} (h : HasEqualCols U) :
    (Matrix.of fun r t ↦ f r (U (r, t))).det = 0 := by
  rcases h with ⟨t₁, t₂, hne, heq⟩
  refine Matrix.det_zero_of_column_eq hne fun r ↦ ?_
  simp [heq r]

private theorem hasAffineColDep_twoConstRowPattern {p : ℕ} [Fact p.Prime]
    (φ : Fin 3 × Fin 3 ↪ (ZMod p)ˣ) (r₀ a b : Fin 3) (σ : Equiv.Perm (Fin 3)) :
    HasAffineColDep (randomMatrix (twoConstRowPattern r₀ a b σ) φ) := by
  let U := twoConstRowPattern r₀ a b σ
  let M := randomMatrix U φ
  let x₀ : ZMod p := M r₀ 0
  let x₁ : ZMod p := M r₀ 1
  let x₂ : ZMod p := M r₀ 2
  have hUr₀ : ∀ t : Fin 3, U (r₀, t) = σ t := by
    intro t
    fin_cases r₀ <;> simp [U, twoConstRowPattern]
  have hx01 : x₀ - x₁ ≠ 0 := by
    rw [sub_ne_zero]
    intro heq
    have hu : φ (r₀, U (r₀, 0)) = φ (r₀, U (r₀, 1)) := Units.ext heq
    have hU : U (r₀, 0) = U (r₀, 1) := congrArg Prod.snd (φ.injective hu)
    rw [hUr₀ 0, hUr₀ 1] at hU
    exact (by decide : (0 : Fin 3) ≠ 1) (σ.injective hU)
  have hx21 : x₂ - x₁ ≠ 0 := by
    rw [sub_ne_zero]
    intro heq
    have hu : φ (r₀, U (r₀, 2)) = φ (r₀, U (r₀, 1)) := Units.ext heq
    have hU : U (r₀, 2) = U (r₀, 1) := congrArg Prod.snd (φ.injective hu)
    rw [hUr₀ 2, hUr₀ 1] at hU
    exact (by decide : (2 : Fin 3) ≠ 1) (σ.injective hU)
  have hx02 : x₀ - x₂ ≠ 0 := by
    rw [sub_ne_zero]
    intro heq
    have hu : φ (r₀, U (r₀, 0)) = φ (r₀, U (r₀, 2)) := Units.ext heq
    have hU : U (r₀, 0) = U (r₀, 2) := congrArg Prod.snd (φ.injective hu)
    rw [hUr₀ 0, hUr₀ 2] at hU
    exact (by decide : (0 : Fin 3) ≠ 2) (σ.injective hU)
  have hconst : ∀ r : Fin 3, r ≠ r₀ → ∀ t : Fin 3, M r t = M r 0 := by
    intro r hr t
    have hU : U (r, t) = U (r, 0) := by
      fin_cases r₀ <;> fin_cases r <;> simp [U, twoConstRowPattern] at hr ⊢
    simp [M, randomMatrix_apply, hU]
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : Fin 3, r₁ ≠ r₀ := by
    fin_cases r₀
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  let α : Fin 2 → ZMod p := ![(x₂ - x₁) / (x₀ - x₁), (x₀ - x₂) / (x₀ - x₁)]
  refine ⟨⟨2, by decide⟩, α, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hr1_eq := congrFun hg r₁
    have hr0_eq := congrFun hg r₀
    simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Fin.val_zero, Fin.val_one] at hr1_eq hr0_eq
    have hr1' : g 0 * M r₁ 0 + g 1 * M r₁ 1 = 0 := hr1_eq
    have hr0' : g 0 * x₀ + g 1 * x₁ = 0 := hr0_eq
    have hM1 : M r₁ 1 = M r₁ 0 := hconst r₁ hr₁ 1
    have hM1_ne : M r₁ 0 ≠ 0 := (φ (r₁, U (r₁, 0))).ne_zero
    rw [hM1, ← add_mul] at hr1'
    have hsum0 : g 0 + g 1 = 0 := (mul_eq_zero.mp hr1').resolve_right hM1_ne
    have hg1 : g 1 = -g 0 := eq_neg_of_add_eq_zero_right hsum0
    have hr0'' : g 0 * (x₀ - x₁) = 0 := by
      rw [hg1] at hr0'
      linear_combination hr0'
    have hg0 : g 0 = 0 := (mul_eq_zero.mp hr0'').resolve_right hx01
    fin_cases j
    · exact hg0
    · simp [hg1, hg0]
  · intro r
    change (∑ j : Fin 2, α j * M r ⟨j.1, j.2.trans (by decide : 2 < 3)⟩) = M r 2
    rw [Fin.sum_univ_two]
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change (x₂ - x₁) / (x₀ - x₁) * M r 0 + (x₀ - x₂) / (x₀ - x₁) * M r 1 = M r 2
    by_cases hrr : r = r₀
    · subst hrr
      change (x₂ - x₁) / (x₀ - x₁) * x₀ + (x₀ - x₂) / (x₀ - x₁) * x₁ = x₂
      field_simp [hx01]
      ring
    · rw [hconst r hrr 1, hconst r hrr 2, ← add_mul]
      have hsum : (x₂ - x₁) / (x₀ - x₁) + (x₀ - x₂) / (x₀ - x₁) = 1 := by
        field_simp [hx01]
        ring
      rw [hsum, one_mul]
  · refine ⟨0, 1, by decide, ?_, ?_⟩
    · simp [α, div_ne_zero hx21 hx01]
    · simp [α, div_ne_zero hx02 hx01]
  · change (∑ j : Fin 2, α j) = 1
    rw [Fin.sum_univ_two]
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hx01]
    ring

private theorem card_hasEqualCols_three [DecidablePred (HasEqualCols (k := 3) (L := 3))] :
    (Finset.univ.filter (fun U : Fin 3 × Fin 3 → Fin 3 ↦ HasEqualCols U)).card = 2133 := by
  let e : (Fin 3 × Fin 3 → Fin 3) ≃ (Fin 3 → (Fin 3 → Fin 3)) :=
    { toFun := fun U t r ↦ U (r, t)
      invFun := fun C rc ↦ C rc.2 rc.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcomp :
      (Finset.univ.filter (fun U : Fin 3 × Fin 3 → Fin 3 ↦ ¬ HasEqualCols U)).card = 17550 := by
    have hbij :
        (Finset.univ.filter (fun U : Fin 3 × Fin 3 → Fin 3 ↦ ¬ HasEqualCols U)).card =
        Fintype.card (Fin 3 ↪ (Fin 3 → Fin 3)) := by
      refine Finset.card_bij (fun U hU ↦ ⟨e U, ?_⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro t₁ t₂ ht
        by_contra hne
        exact (Finset.mem_filter.mp hU).2 ⟨t₁, t₂, hne, fun r ↦ congrFun ht r⟩
      · intro U₁ _ U₂ _ heq
        apply e.injective
        exact congrArg DFunLike.coe heq
      · intro g _
        refine ⟨e.symm g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rintro ⟨t₁, t₂, hne, heq⟩
          exact hne (g.injective (funext fun r ↦ heq r))
        · ext t r
          rfl
    rw [hbij, Fintype.card_embedding_eq]
    simp [Nat.descFactorial]
  have htot :
      (Finset.univ.filter (fun U : Fin 3 × Fin 3 → Fin 3 ↦ HasEqualCols U)).card +
      (Finset.univ.filter (fun U : Fin 3 × Fin 3 → Fin 3 ↦ ¬ HasEqualCols U)).card =
      Fintype.card (Fin 3 × Fin 3 → Fin 3) := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hcardU : Fintype.card (Fin 3 × Fin 3 → Fin 3) = 19683 := by
    simp [Fintype.card_prod, Fintype.card_fin]
  omega

private noncomputable def twoConstRowSet : Finset (Fin 3 × Fin 3 → Fin 3) := by
  classical
  exact Finset.univ.image fun x : Fin 3 × Fin 3 × Fin 3 × Equiv.Perm (Fin 3) ↦
    twoConstRowPattern x.1 x.2.1 x.2.2.1 x.2.2.2

private theorem mem_twoConstRowSet {U : Fin 3 × Fin 3 → Fin 3} :
    U ∈ twoConstRowSet ↔ ∃ r₀ a b σ, U = twoConstRowPattern r₀ a b σ := by
  classical
  simp only [twoConstRowSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨r₀, a, b, σ⟩, rfl⟩
    exact ⟨r₀, a, b, σ, rfl⟩
  · rintro ⟨r₀, a, b, σ, rfl⟩
    exact ⟨⟨r₀, a, b, σ⟩, rfl⟩

private theorem card_twoConstRowSet : twoConstRowSet.card = 162 := by
  classical
  rw [twoConstRowSet, Finset.card_image_of_injective _ twoConstRowPattern_injective,
    Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  decide

private theorem card_singular_patterns_three_ge
    (P : (Fin 3 × Fin 3 → Fin 3) → Prop) [DecidablePred P]
    (hP : ∀ U, HasEqualCols U ∨ (∃ r₀ a b σ, U = twoConstRowPattern r₀ a b σ) → P U) :
    2295 ≤ (Finset.univ.filter P).card := by
  classical
  let A := Finset.univ.filter (fun U : Fin 3 × Fin 3 → Fin 3 ↦ HasEqualCols U)
  have hdisj : Disjoint A twoConstRowSet := by
    rw [Finset.disjoint_left]
    intro U hA hB
    obtain ⟨r₀, a, b, σ, rfl⟩ := mem_twoConstRowSet.mp hB
    exact not_hasEqualCols_twoConstRowPattern r₀ a b σ (Finset.mem_filter.mp hA).2
  have hsub : A ∪ twoConstRowSet ⊆ Finset.univ.filter P := by
    intro U hU
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hP U ?_⟩
    rcases Finset.mem_union.mp hU with hA | hB
    · exact Or.inl (Finset.mem_filter.mp hA).2
    · exact Or.inr (mem_twoConstRowSet.mp hB)
  calc
    2295 = 2133 + 162 := by norm_num
    _ = A.card + twoConstRowSet.card := by rw [card_hasEqualCols_three, card_twoConstRowSet]
    _ = (A ∪ twoConstRowSet).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.univ.filter P).card := Finset.card_le_card hsub

private theorem k3_L3_hasAffineColDep_ge {p : ℕ} [Fact p.Prime] (hp : 1467 < p) :
    have : Nonempty (RandomSetsSample 3 3 p) :=
      nonempty_randomSetsSample (by omega) (by omega)
    (2 : ℝ) / 243 ≤ ((randomSetsPMF 3 3 p).toOuterMeasure
      {x | HasAffineColDep (randomMatrix x.1 x.2)}).toReal := by
  intro hneS
  have hcardU : Fintype.card (Fin 3 × Fin 3 → Fin 3) = 19683 := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hcard_emb_pos : (0 : ℝ) < (Fintype.card (Fin 3 × Fin 3 ↪ (ZMod p)ˣ) : ℝ) := by
    have : Nonempty (Fin 3 × Fin 3 ↪ (ZMod p)ˣ) := ⟨hneS.some.2⟩
    exact_mod_cast Fintype.card_pos (α := Fin 3 × Fin 3 ↪ (ZMod p)ˣ)
  have hcard_prod : (Fintype.card (RandomSetsSample 3 3 p) : ℝ) =
      19683 * (Fintype.card (Fin 3 × Fin 3 ↪ (ZMod p)ˣ) : ℝ) := by
    rw [Fintype.card_prod, hcardU]
    push_cast
    rfl
  have : DecidablePred (· ∈ {x : RandomSetsSample 3 3 p |
      HasAffineColDep (randomMatrix x.1 x.2)}) := Classical.decPred _
  rw [randomSetsPMF, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  let g : (Fin 3 × Fin 3 × Fin 3 × Equiv.Perm (Fin 3)) × (Fin 3 × Fin 3 ↪ (ZMod p)ˣ) →
      RandomSetsSample 3 3 p :=
    fun x ↦ (twoConstRowPattern x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2, x.2)
  have hc : 162 * Fintype.card (Fin 3 × Fin 3 ↪ (ZMod p)ˣ) ≤
      (Finset.univ.filter (fun x : RandomSetsSample 3 3 p ↦
        x ∈ {y | HasAffineColDep (randomMatrix y.1 y.2)})).card := by
    have hdom :
        Fintype.card ((Fin 3 × Fin 3 × Fin 3 × Equiv.Perm (Fin 3)) ×
          (Fin 3 × Fin 3 ↪ (ZMod p)ˣ)) =
        162 * Fintype.card (Fin 3 × Fin 3 ↪ (ZMod p)ˣ) := by
      rw [Fintype.card_prod]
      congr 1
    rw [← hdom, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn g ?_ ?_
    · rintro ⟨⟨r₀, a, b, σ⟩, φ⟩ _
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hasAffineColDep_twoConstRowPattern φ r₀ a b σ⟩)
    · rintro ⟨x₁, φ₁⟩ _ ⟨x₂, φ₂⟩ _ heq
      exact Prod.ext (twoConstRowPattern_injective (Prod.mk.inj heq).1) (Prod.mk.inj heq).2
  have hle : (162 : ℝ) * (Fintype.card (Fin 3 × Fin 3 ↪ (ZMod p)ˣ) : ℝ) ≤
      ((Finset.univ.filter (fun x : RandomSetsSample 3 3 p ↦
        x ∈ {y | HasAffineColDep (randomMatrix y.1 y.2)})).card : ℝ) := by
    exact_mod_cast hc
  rw [hcard_prod, le_div_iff₀ (by positivity)]
  linarith

private theorem k3_L3_randomSets_rank_le {p : ℕ} [Fact p.Prime] (hp : 1467 < p) :
    have : Nonempty (RandomSetsSample 3 3 p) :=
      nonempty_randomSetsSample (by omega) (by omega)
    ((randomSetsPMF 3 3 p).toOuterMeasure
      {x | (randomMatrix x.1 x.2).rank = 3}).toReal ≤ 644 / 729 := by
  intro hneS
  have hcardU : Fintype.card (Fin 3 × Fin 3 → Fin 3) = 19683 := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hcard_emb_pos : (0 : ℝ) < (Fintype.card (Fin 3 × Fin 3 ↪ (ZMod p)ˣ) : ℝ) := by
    have : Nonempty (Fin 3 × Fin 3 ↪ (ZMod p)ˣ) := ⟨hneS.some.2⟩
    exact_mod_cast Fintype.card_pos (α := Fin 3 × Fin 3 ↪ (ZMod p)ˣ)
  have hcard_prod : (Fintype.card (RandomSetsSample 3 3 p) : ℝ) =
      19683 * (Fintype.card (Fin 3 × Fin 3 ↪ (ZMod p)ˣ) : ℝ) := by
    rw [Fintype.card_prod, hcardU]
    push_cast
    rfl
  have : DecidablePred (· ∈ {x : RandomSetsSample 3 3 p |
      (randomMatrix x.1 x.2).rank = 3}) := Classical.decPred _
  rw [randomSetsPMF, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have : DecidablePred (fun U : Fin 3 × Fin 3 → Fin 3 ↦
      HasEqualCols U ∨ ∃ r₀ a b σ, U = twoConstRowPattern r₀ a b σ) := Classical.decPred _
  let S := Finset.univ.filter (fun U : Fin 3 × Fin 3 → Fin 3 ↦
    HasEqualCols U ∨ ∃ r₀ a b σ, U = twoConstRowPattern r₀ a b σ)
  have hsub :
      Finset.univ.filter (fun x : RandomSetsSample 3 3 p ↦
        x ∈ {y | (randomMatrix y.1 y.2).rank = 3}) ⊆
      (Finset.univ \ S) ×ˢ (Finset.univ : Finset (Fin 3 × Fin 3 ↪ (ZMod p)ˣ)) := by
    intro ⟨U, φ⟩ hmem
    have hdet : (randomMatrix U φ).det ≠ 0 :=
      (FlowSketch.fullRank_iff_det_ne_zero _).mp (Finset.mem_filter.mp hmem).2
    rw [Finset.mem_product]
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
    intro hS
    rcases (Finset.mem_filter.mp hS).2 with heq | ⟨r₀, a, b, σ, rfl⟩
    · exact hdet (det_zero_of_hasEqualCols (fun r u ↦ (φ (r, u) : ZMod p)) heq)
    · exact hdet (det_zero_of_twoConstRowPattern (fun r u ↦ (φ (r, u) : ZMod p)) r₀ a b σ)
  have hcard_sdiff : (Finset.univ \ S).card ≤ 17388 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardU]
    have hge : 2295 ≤ S.card := card_singular_patterns_three_ge _ fun _ h ↦ h
    omega
  have hle :
      ((Finset.univ.filter (fun x : RandomSetsSample 3 3 p ↦
        x ∈ {y | (randomMatrix y.1 y.2).rank = 3})).card : ℝ) ≤
      17388 * (Fintype.card (Fin 3 × Fin 3 ↪ (ZMod p)ˣ) : ℝ) := by
    have hc : (Finset.univ.filter (fun x : RandomSetsSample 3 3 p ↦
        x ∈ {y | (randomMatrix y.1 y.2).rank = 3})).card ≤
        17388 * Fintype.card (Fin 3 × Fin 3 ↪ (ZMod p)ˣ) := by
      calc
        _ ≤ ((Finset.univ \ S) ×ˢ (Finset.univ : Finset _)).card := Finset.card_le_card hsub
        _ = (Finset.univ \ S).card * Fintype.card (Fin 3 × Fin 3 ↪ (ZMod p)ˣ) := by
          rw [Finset.card_product, Finset.card_univ]
        _ ≤ 17388 * Fintype.card (Fin 3 × Fin 3 ↪ (ZMod p)ˣ) :=
          Nat.mul_le_mul_right _ hcard_sdiff
    exact_mod_cast hc
  rw [hcard_prod, div_le_iff₀ (by positivity)]
  linarith

private theorem k3_L3_fixedSets_rank_le {p : ℕ} [Fact p.Prime]
    (P : Fin 3 → Finset (ZMod p)) (hP : ValidCoeffSets 3 P) :
    let hne := candidateMatrices_nonempty_of_valid (by omega : 1 ≤ 3) hP
    ((fixedSetsPMF P hne).toOuterMeasure {M | M.rank = 3}).toReal ≤ 644 / 729 := by
  intro hne
  have hcardU : Fintype.card (Fin 3 × Fin 3 → Fin 3) = 19683 := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have : DecidablePred (· ∈ {M : Matrix (Fin 3) (Fin 3) (ZMod p) | M.rank = 3}) :=
    Classical.decPred _
  rw [fixedSetsPMF, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
  have hcardP : (candidateMatrices P).card = 19683 := by
    rw [card_candidateMatrices P hP.1]
    norm_num
  have hex : ∀ r : Fin 3, ∃ e : Fin 3 ≃ P r, True := fun r ↦
    ⟨(Fintype.equivFinOfCardEq (by simp [hP.1 r])).symm, trivial⟩
  choose e _ using hex
  let f : Fin 3 → Fin 3 → ZMod p := fun r u ↦ (e r u).1
  let toMat : (Fin 3 × Fin 3 → Fin 3) → Matrix (Fin 3) (Fin 3) (ZMod p) :=
    fun U ↦ Matrix.of fun r t ↦ f r (U (r, t))
  have hinj : Function.Injective toMat := by
    intro U₁ U₂ h
    funext ⟨r, t⟩
    have hrt : (e r (U₁ (r, t))).1 = (e r (U₂ (r, t))).1 := congrFun (congrFun h r) t
    exact (e r).injective (Subtype.ext hrt)
  have himg : Finset.univ.image toMat = candidateMatrices P := by
    ext M
    rw [Finset.mem_image, mem_candidateMatrices]
    constructor
    · rintro ⟨U, _, rfl⟩ r t
      exact (e r (U (r, t))).2
    · intro hM
      refine ⟨fun rc ↦ (e rc.1).symm ⟨M rc.1 rc.2, hM rc.1 rc.2⟩, Finset.mem_univ _, ?_⟩
      ext r t
      simp [toMat, f]
  have : DecidablePred (fun U : Fin 3 × Fin 3 → Fin 3 ↦
      HasEqualCols U ∨ ∃ r₀ a b σ, U = twoConstRowPattern r₀ a b σ) := Classical.decPred _
  let S := Finset.univ.filter (fun U : Fin 3 × Fin 3 → Fin 3 ↦
    HasEqualCols U ∨ ∃ r₀ a b σ, U = twoConstRowPattern r₀ a b σ)
  have hsub :
      Finset.univ.filter (fun U : Fin 3 × Fin 3 → Fin 3 ↦ (toMat U).rank = 3) ⊆
      Finset.univ \ S := by
    intro U hU
    have hdet : (toMat U).det ≠ 0 :=
      (FlowSketch.fullRank_iff_det_ne_zero _).mp (Finset.mem_filter.mp hU).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hS ↦ ?_⟩
    rcases (Finset.mem_filter.mp hS).2 with heq | ⟨r₀, a, b, σ, rfl⟩
    · exact hdet (det_zero_of_hasEqualCols f heq)
    · exact hdet (det_zero_of_twoConstRowPattern f r₀ a b σ)
  have hcard_full :
      ((candidateMatrices P).filter (· ∈ {M | M.rank = 3})).card ≤ 17388 := by
    rw [← himg, Finset.filter_image, Finset.card_image_of_injective _ hinj]
    calc
      _ ≤ (Finset.univ \ S).card := Finset.card_le_card hsub
      _ = 19683 - S.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardU]
      _ ≤ 17388 := by
        have hge : 2295 ≤ S.card := card_singular_patterns_three_ge _ fun _ h ↦ h
        omega
  rw [hcardP]
  have hle : (((candidateMatrices P).filter (· ∈ {M | M.rank = 3})).card : ℝ) ≤ 17388 := by
    exact_mod_cast hcard_full
  linarith

/-- Refutation of the `k = 3, L = 3` unadjusted bound and the negligible-Assumption claim in
BOTH the Random-Sets Model and every fixed-sets instance (`main.tex` Section 4.2, lines
303–309): for every prime `p > 1467`,
1. in the Random-Sets Model, `Pr[HasAffineColDep] ≥ 162 / 19683 = 2 / 243` (independent of `p`),
2. in the Random-Sets Model,
   `Pr[M is full-rank] ≤ 644 / 729 < 1 - C(3, 2) / 3^3 - 2^3 / (p - 3^2)`, and
3. for every fixed `P : Fin 3 → Finset (ZMod p)` satisfying `ValidCoeffSets 3 P`,
   `Pr[M is full-rank] ≤ 644 / 729 < 1 - C(3, 2) / 3^3 - 2^3 / (p - 3^2)`. -/
theorem k3_L3_twoConstRows_counterexample {p : ℕ} [Fact p.Prime] (hp : 1467 < p) :
    have : Nonempty (RandomSetsSample 3 3 p) :=
      nonempty_randomSetsSample (by omega) (by omega)
    let μ := randomSetsPMF 3 3 p
    (2 : ℝ) / 243 ≤ (μ.toOuterMeasure {x | HasAffineColDep (randomMatrix x.1 x.2)}).toReal ∧
    (μ.toOuterMeasure {x | (randomMatrix x.1 x.2).rank = 3}).toReal ≤ 644 / 729 ∧
    (644 : ℝ) / 729 <
      1 - (Nat.choose 3 2 : ℝ) / (3 : ℝ) ^ 3 - (2 : ℝ) ^ 3 / ((p : ℝ) - (3 : ℝ) ^ 2) ∧
    ∀ (P : Fin 3 → Finset (ZMod p)) (hP : ValidCoeffSets 3 P),
      let hne := candidateMatrices_nonempty_of_valid (by omega : 1 ≤ 3) hP
      ((fixedSetsPMF P hne).toOuterMeasure {M | M.rank = 3}).toReal ≤ 644 / 729 := by
  intro _ _
  have hlt : (644 : ℝ) / 729 <
      1 - (Nat.choose 3 2 : ℝ) / (3 : ℝ) ^ 3 - (2 : ℝ) ^ 3 / ((p : ℝ) - (3 : ℝ) ^ 2) := by
    have hpR : (1467 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hden : (0 : ℝ) < (p : ℝ) - 9 := by linarith
    have hfrac : (8 : ℝ) / ((p : ℝ) - 9) < 4 / 729 := by
      rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 729)]
      linarith
    norm_num [Nat.choose]
    linarith
  exact ⟨k3_L3_hasAffineColDep_ge hp, k3_L3_randomSets_rank_le hp, hlt,
    fun P hP ↦ k3_L3_fixedSets_rank_le P hP⟩

end Papers.arxiv_2607_20830

end
