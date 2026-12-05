module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Thomas Cass, Samuel Crew,
   "Topological Recursion and Quantum Path Signatures", arXiv:2608.02861 (v1),
   https://arxiv.org/abs/2608.02861. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorAlgebra.Shuffle
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Complex
public import TauCeti.RingTheory.WordSeries.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.FreeMonoid.Antidiagonal

/-!
# Non-Commutative Formal Power Series, Shuffle Product, and Exponential Growth

This module formalizes the formal tensor power series algebra
$\mathbb{C}\langle\langle\hat{x}_1,\dots,\hat{x}_d\rangle\rangle$ from Section 3
(`\label{sec:nc-laplace}`) of Aniceto, Cass, and Crew, "Topological Recursion and Quantum Path
Signatures" (`arXiv:2608.02861v1`), realized on `TauCeti.WordSeries (Fin d) ℂ`:

- Formal power series `NCSeries d` with inherited concatenation `Ring` and `Algebra ℂ` instances,
  `List (Fin d)`-indexed coefficient and constructor interface (`wordCoeff`, `ofWordCoeff`,
  `ncSeries_ext`, `mul_wordCoeff`), basis monomials `ncWord` and `ncVar`, and homogeneous degree
  components `homogPart`.
- Shuffle product `ncShuffle` via complementary Boolean subword masks (`sublistByMask`),
  commutativity (`ncShuffle_comm`), and equivalence with `List.shufSum` on basis words
  (`sum_ncShuffle_ncWord_eq_shufSum`).
- Exponential growth predicate `HasExpGrowth`, closure under ring, algebra, and shuffle
  operations, and the subalgebra `ncSeriesExpSubalgebra d` (`NCSeriesExp d`).
- Word duality pairing `wordPairing` (`\langle \hat{x}_I, \hat{x}_J \rangle = \delta_{IJ}`).

## Main declarations

- `Papers.«arxiv-2608.02861».NCSeries`, `Papers.«arxiv-2608.02861».wordCoeff`,
  `Papers.«arxiv-2608.02861».ofWordCoeff`, `Papers.«arxiv-2608.02861».ncSeries_ext`,
  `Papers.«arxiv-2608.02861».ncWord`, `Papers.«arxiv-2608.02861».ncVar`,
  `Papers.«arxiv-2608.02861».ncWord_mul`, `Papers.«arxiv-2608.02861».mul_wordCoeff`,
  `Papers.«arxiv-2608.02861».homogPart`
- `Papers.«arxiv-2608.02861».sublistByMask`, `Papers.«arxiv-2608.02861».ncShuffle`,
  `Papers.«arxiv-2608.02861».ncShuffle_comm`,
  `Papers.«arxiv-2608.02861».sum_ncShuffle_ncWord_eq_shufSum`
- `Papers.«arxiv-2608.02861».HasExpGrowth`, `Papers.«arxiv-2608.02861».ncSeriesExpSubalgebra`,
  `Papers.«arxiv-2608.02861».NCSeriesExp`, `Papers.«arxiv-2608.02861».ncWordExp`,
  `Papers.«arxiv-2608.02861».ncVarExp`
- `Papers.«arxiv-2608.02861».wordPairing`, `Papers.«arxiv-2608.02861».wordPairing_ncWord`
-/

@[expose] public section

open Filter Finset Real
open scoped BigOperators Topology

namespace Papers.arxiv_2608_02861

section NCSeriesAlgebra

/-- Left deconcatenation convolution with a scalar indicator at the empty word multiplies by that
scalar on the left. -/
lemma wordConv_ite_nil_left {α R : Type*} [Semiring R] (c : R) (f : List α → R)
    (w : List α) : List.wordConv (fun u ↦ if u = [] then c else 0) f w = c * f w := by
  rw [List.wordConv_def, List.sum_map_wordSplits, Finset.sum_eq_single (0 : Fin (w.length + 1))]
  · simp
  · intro i _ hi
    have : w.take i.1 ≠ [] := fun h ↦ hi (Fin.ext <| by
      simpa [List.length_take_of_le (Nat.lt_succ_iff.mp i.2)] using congrArg List.length h)
    simp [this]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- Right deconcatenation convolution with a scalar indicator at the empty word multiplies by that
scalar on the right. -/
lemma wordConv_ite_nil_right {α R : Type*} [Semiring R] (f : List α → R) (c : R)
    (w : List α) : List.wordConv f (fun v ↦ if v = [] then c else 0) w = f w * c := by
  rw [List.wordConv_def, List.sum_map_wordSplits, Finset.sum_eq_single (Fin.last w.length)]
  · simp
  · intro i _ hi
    have hne : i.1 ≠ w.length := fun h ↦ hi (Fin.ext h)
    have hdrop : w.drop i.1 ≠ [] := fun h ↦ by
      have hl := congrArg List.length h
      rw [List.length_drop, List.length_nil] at hl
      have hle : i.1 ≤ w.length := Nat.lt_succ_iff.mp i.2
      omega
    simp [hdrop]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- Non-commutative formal power series
$\mathbb{C}\langle\langle\hat{x}_1,\dots,\hat{x}_d\rangle\rangle$ on `Fin d` over `ℂ`. -/
abbrev NCSeries (d : ℕ) : Type := TauCeti.WordSeries (Fin d) ℂ

variable {d : ℕ}

/-- Coefficient of a list word `w : List (Fin d)` in a formal series `Ω : NCSeries d`. -/
def wordCoeff (Ω : NCSeries d) (w : List (Fin d)) : ℂ :=
  TauCeti.WordSeries.coeff (FreeMonoid.ofList w) Ω

/-- Unfolded `TauCeti.WordSeries.coeff` definition of `wordCoeff`. -/
theorem wordCoeff_def (Ω : NCSeries d) (w : List (Fin d)) :
    wordCoeff Ω w = TauCeti.WordSeries.coeff (FreeMonoid.ofList w) Ω := rfl

/-- Construct a formal power series in `NCSeries d` from a `List (Fin d)`-indexed coefficient
function. -/
def ofWordCoeff (f : List (Fin d) → ℂ) : NCSeries d :=
  TauCeti.WordSeries.mk (fun w ↦ f w.toList)

/-- Unfolded `TauCeti.WordSeries.mk` definition of `ofWordCoeff`. -/
theorem ofWordCoeff_def (f : List (Fin d) → ℂ) :
    ofWordCoeff f = TauCeti.WordSeries.mk (fun w ↦ f w.toList) := rfl

@[simp]
theorem wordCoeff_ofWordCoeff (f : List (Fin d) → ℂ) (w : List (Fin d)) :
    wordCoeff (ofWordCoeff f) w = f w := by
  simp [wordCoeff, ofWordCoeff]

/-- Two non-commutative formal power series are equal if all of their `List (Fin d)` word
coefficients agree. -/
@[scoped ext]
theorem ncSeries_ext {f g : NCSeries d} (h : ∀ w : List (Fin d), wordCoeff f w = wordCoeff g w) :
    f = g :=
  TauCeti.WordSeries.ext (FreeMonoid.forall.mpr h)

/-- Basis monomial $\hat{x}_I$ indexed by a word $I \in \{0, \dots, d-1\}^*$. -/
noncomputable abbrev ncWord (I : List (Fin d)) : NCSeries d :=
  TauCeti.WordSeries.monomial (FreeMonoid.ofList I) 1

/-- Indeterminate variable $\hat{x}_\mu$ for $\mu \in \mathrm{Fin}\,d$. -/
noncomputable abbrev ncVar (μ : Fin d) : NCSeries d :=
  TauCeti.WordSeries.X μ

private lemma ofList_eq_one_iff {α : Type*} (w : List α) :
    FreeMonoid.ofList w = 1 ↔ w = [] :=
  ⟨fun h ↦ congrArg FreeMonoid.toList h, fun h ↦ h ▸ rfl⟩

private lemma ofList_eq_of_iff {α : Type*} (w : List α) (a : α) :
    FreeMonoid.ofList w = FreeMonoid.of a ↔ w = [a] :=
  ⟨fun h ↦ congrArg FreeMonoid.toList h, fun h ↦ h ▸ rfl⟩

@[simp]
theorem zero_wordCoeff (w : List (Fin d)) : wordCoeff (0 : NCSeries d) w = 0 := by
  simp [wordCoeff]

@[simp]
theorem one_wordCoeff (w : List (Fin d)) :
    wordCoeff (1 : NCSeries d) w = if w = [] then 1 else 0 := by
  simp [wordCoeff, ofList_eq_one_iff]

@[simp]
theorem add_wordCoeff (f g : NCSeries d) (w : List (Fin d)) :
    wordCoeff (f + g) w = wordCoeff f w + wordCoeff g w := by
  simp [wordCoeff]

@[simp]
theorem neg_wordCoeff (f : NCSeries d) (w : List (Fin d)) :
    wordCoeff (-f) w = -wordCoeff f w := by
  simp [wordCoeff]

@[simp]
theorem sub_wordCoeff (f g : NCSeries d) (w : List (Fin d)) :
    wordCoeff (f - g) w = wordCoeff f w - wordCoeff g w := by
  simp [wordCoeff, sub_eq_add_neg]

@[simp]
theorem smul_wordCoeff (c : ℂ) (f : NCSeries d) (w : List (Fin d)) :
    wordCoeff (c • f) w = c * wordCoeff f w := by
  simp [wordCoeff]

@[simp]
theorem algebraMap_wordCoeff (c : ℂ) (w : List (Fin d)) :
    wordCoeff (algebraMap ℂ (NCSeries d) c) w = if w = [] then c else 0 := by
  simp [wordCoeff, ofList_eq_one_iff]

@[simp]
theorem natCast_wordCoeff (n : ℕ) (w : List (Fin d)) :
    wordCoeff (n : NCSeries d) w = if w = [] then (n : ℂ) else 0 := by
  rw [← map_natCast (algebraMap ℂ (NCSeries d)) n, algebraMap_wordCoeff]

@[simp]
theorem intCast_wordCoeff (z : ℤ) (w : List (Fin d)) :
    wordCoeff (z : NCSeries d) w = if w = [] then (z : ℂ) else 0 := by
  rw [← map_intCast (algebraMap ℂ (NCSeries d)) z, algebraMap_wordCoeff]

@[simp]
theorem finset_sum_wordCoeff {ι : Type*} (s : Finset ι) (f : ι → NCSeries d)
    (w : List (Fin d)) :
    wordCoeff (∑ i ∈ s, f i) w = ∑ i ∈ s, wordCoeff (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp]
theorem ncWord_wordCoeff (I w : List (Fin d)) :
    wordCoeff (ncWord I) w = if w = I then 1 else 0 := by
  simp [wordCoeff, ncWord]

@[simp]
theorem ncVar_wordCoeff (μ : Fin d) (w : List (Fin d)) :
    wordCoeff (ncVar μ) w = if w = [μ] then 1 else 0 := by
  simp [wordCoeff, ncVar, ofList_eq_of_iff]

/-- The indeterminate `ncVar μ` coincides with the length-1 basis word `ncWord [μ]`. -/
theorem ncVar_eq_ncWord (μ : Fin d) : (ncVar μ : NCSeries d) = ncWord [μ] := by
  ext w; simp

/-- The basis word of the empty list is the unit formal series `1`. -/
theorem ncWord_nil : ncWord ([] : List (Fin d)) = 1 := by
  ext w; simp

/-- Multiplication of basis words corresponds to word concatenation:
$\hat{x}_I \hat{x}_J = \hat{x}_{IJ}$. -/
theorem ncWord_mul (I J : List (Fin d)) :
    (ncWord I : NCSeries d) * ncWord J = ncWord (I ++ J) := by
  simp [ncWord, FreeMonoid.ofList_append]

/-- The constant coefficient of `Ω : NCSeries d` agrees with `wordCoeff Ω []`. -/
@[scoped simp]
theorem constantCoeff_eq_wordCoeff_nil (Ω : NCSeries d) :
    TauCeti.WordSeries.constantCoeff Ω = wordCoeff Ω [] := by
  rw [TauCeti.WordSeries.constantCoeff_apply, wordCoeff, FreeMonoid.ofList_nil]

/-- Concatenation product on `NCSeries d` acts on `wordCoeff` via `List.wordConv`. -/
theorem mul_wordCoeff (f g : NCSeries d) (w : List (Fin d)) :
    wordCoeff (f * g) w = List.wordConv (wordCoeff f) (wordCoeff g) w := by
  rw [wordCoeff, TauCeti.WordSeries.coeff_mul, FreeMonoid.sum_mulAntidiagonal,
    List.wordConv_def, List.sum_map_wordSplits,
    Fin.sum_univ_eq_sum_range (fun k ↦ wordCoeff f (w.take k) * wordCoeff g (w.drop k))]
  rfl

/-- Homogeneous degree-$n$ component $\Omega_{(n)}$ of a formal power series $\Omega$. -/
def homogPart (n : ℕ) (Ω : NCSeries d) : NCSeries d :=
  ofWordCoeff (fun w ↦ if w.length = n then wordCoeff Ω w else 0)

@[simp]
theorem homogPart_wordCoeff (n : ℕ) (Ω : NCSeries d) (w : List (Fin d)) :
    wordCoeff (homogPart n Ω) w = if w.length = n then wordCoeff Ω w else 0 := by
  simp [homogPart]

@[simp]
theorem homogPart_zero (n : ℕ) : homogPart n (0 : NCSeries d) = 0 := by
  ext w; simp

@[simp]
theorem homogPart_add (n : ℕ) (f g : NCSeries d) :
    homogPart n (f + g) = homogPart n f + homogPart n g := by
  ext w; simp only [homogPart_wordCoeff, add_wordCoeff]; split_ifs <;> simp

@[simp]
theorem homogPart_smul (n : ℕ) (c : ℂ) (f : NCSeries d) :
    homogPart n (c • f) = c • homogPart n f := by
  ext w; simp only [homogPart_wordCoeff, smul_wordCoeff]; split_ifs <;> simp

@[simp]
theorem homogPart_finset_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → NCSeries d) :
    homogPart n (∑ i ∈ s, f i) = ∑ i ∈ s, homogPart n (f i) := by
  ext w; simp only [homogPart_wordCoeff, finset_sum_wordCoeff]; split_ifs <;> simp

/-- Subword of `w` selected by a Boolean mask `m : Fin w.length → Bool`. -/
def sublistByMask {α : Type*} : (w : List α) → (Fin w.length → Bool) → List α
  | [], _ => []
  | a :: w, m =>
    let tail := sublistByMask w (fun i ↦ m i.succ)
    if m 0 then a :: tail else tail

@[simp]
theorem sublistByMask_nil {α : Type*} (m : Fin 0 → Bool) :
    sublistByMask ([] : List α) m = [] := rfl

@[simp]
theorem sublistByMask_cons {α : Type*} (a : α) (w : List α)
    (m : Fin (w.length + 1) → Bool) :
    sublistByMask (a :: w) m =
      if m 0 then a :: sublistByMask w (fun i ↦ m i.succ)
      else sublistByMask w (fun i ↦ m i.succ) := rfl

/-- Complementary Boolean masks partition the length of `w`. -/
lemma length_sublistByMask_add {α : Type*} (w : List α) (m : Fin w.length → Bool) :
    (sublistByMask w m).length + (sublistByMask w (fun i ↦ !(m i))).length = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [sublistByMask_cons, List.length_cons]
    have h := ih (fun i ↦ m i.succ); cases m 0 <;> simp <;> omega

/-- Shuffle product $f \shuffle g$ on `NCSeries d` defined via complementary Boolean subword
masks. -/
def ncShuffle (f g : NCSeries d) : NCSeries d :=
  ofWordCoeff fun w ↦ ∑ m : Fin w.length → Bool,
    wordCoeff f (sublistByMask w m) * wordCoeff g (sublistByMask w (fun i ↦ !(m i)))

/-- Coefficient of `w` in `ncShuffle f g` summed over Boolean subword masks. -/
@[simp]
theorem ncShuffle_wordCoeff (f g : NCSeries d) (w : List (Fin d)) :
    wordCoeff (ncShuffle f g) w = ∑ m : Fin w.length → Bool,
      wordCoeff f (sublistByMask w m) * wordCoeff g (sublistByMask w (fun i ↦ !(m i))) := by
  simp [ncShuffle]

private def boolNotEquiv : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

/-- Commutativity of the shuffle product on `NCSeries d`. -/
theorem ncShuffle_comm (f g : NCSeries d) : ncShuffle f g = ncShuffle g f := by
  ext w; simp only [ncShuffle_wordCoeff]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ boolNotEquiv) _ _ fun m ↦ ?_
  have hnot : (fun i : Fin w.length ↦
      !(Equiv.piCongrRight (fun _ ↦ boolNotEquiv) m i)) = m := by
    ext i; exact Bool.not_not (m i)
  have hev : (Equiv.piCongrRight fun _ ↦ boolNotEquiv) m = fun i ↦ !(m i) := rfl
  rw [hnot, hev, mul_comm]

private lemma count_map_cons {α : Type*} [DecidableEq α] (a c : α) (w : List α)
    (L : List (List α)) :
    (L.map (a :: ·)).count (c :: w) = if c = a then L.count w else 0 := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    by_cases hca : c = a
    · subst hca; simp
    · simp [hca, beq_false_of_ne fun h ↦ hca (List.cons.inj h).1.symm]

private lemma count_nil_map_cons {α : Type*} [DecidableEq α] (a : α) (L : List (List α)) :
    (L.map (a :: ·)).count [] = 0 := by
  induction L with
  | nil => simp
  | cons hd tl ih => simp [List.map_cons, ih]

private lemma maskCount_eq_count_shuffleWords {α : Type*} [DecidableEq α] (u v w : List α) :
    (∑ m : Fin w.length → Bool,
      if sublistByMask w m = u ∧ sublistByMask w (fun i ↦ !(m i)) = v then 1 else 0) =
      (List.shuffleWords u v).count w := by
  induction w generalizing u v with
  | nil =>
    cases u <;> cases v <;>
      simp [List.shuffleWords_cons_cons, List.count_append, count_nil_map_cons]
  | cons c w ih =>
    let eBool : (Fin (w.length + 1) → Bool) ≃ Bool × (Fin w.length → Bool) :=
      ⟨fun m ↦ (m 0, fun i ↦ m i.succ), fun p ↦ Fin.cases p.1 p.2,
        fun m ↦ by ext i; cases i using Fin.cases <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
    have hsum_eq : (∑ m : Fin (c :: w).length → Bool,
        if sublistByMask (c :: w) m = u ∧
          sublistByMask (c :: w) (fun i ↦ !(m i)) = v then (1 : ℕ) else 0) =
        ∑ p : Bool × (Fin w.length → Bool),
          if sublistByMask (c :: w) (Fin.cases p.1 p.2) = u ∧
            sublistByMask (c :: w) (fun i ↦ !(Fin.cases p.1 p.2 i)) = v then 1 else 0 :=
      Fintype.sum_equiv eBool _ _ fun m ↦ by
        have hm : eBool.symm (eBool m) = m := eBool.left_inv m
        change (if sublistByMask (c :: w) m = u ∧ _ then 1 else 0) =
          if sublistByMask (c :: w) (eBool.symm (eBool m)) = u ∧
            sublistByMask (c :: w) (fun i ↦ !(eBool.symm (eBool m) i)) = v then 1 else 0
        rw [hm]
    rw [hsum_eq, Fintype.sum_prod_type, Fintype.sum_bool]
    have ht : (∑ m : Fin w.length → Bool,
        if sublistByMask (c :: w) (Fin.cases true m) = u ∧
          sublistByMask (c :: w) (fun i ↦ !(Fin.cases true m i)) = v then 1 else 0) =
        match u with
        | [] => 0
        | a :: u' => if c = a then (List.shuffleWords u' v).count w else 0 := by
      cases u with
      | nil => simp
      | cons a u' =>
        by_cases hca : c = a
        · subst hca; simp [List.cons.injEq, ih u' v]
        · simp [hca, List.cons.injEq]
    have hf : (∑ m : Fin w.length → Bool,
        if sublistByMask (c :: w) (Fin.cases false m) = u ∧
          sublistByMask (c :: w) (fun i ↦ !(Fin.cases false m i)) = v then 1 else 0) =
        match v with
        | [] => 0
        | b :: v' => if c = b then (List.shuffleWords u v').count w else 0 := by
      cases v with
      | nil => simp
      | cons b v' =>
        by_cases hcb : c = b
        · subst hcb; simp [List.cons.injEq, ih u v']
        · simp [hcb, List.cons.injEq]
    rw [ht, hf]
    cases u with
    | nil =>
      cases v with
      | nil => simp
      | cons b v' =>
        simp only [List.shuffleWords_nil_left, List.count_cons, List.count_nil, zero_add]
        by_cases hcb : c = b
        · subst hcb; simp
        · simp [hcb, beq_false_of_ne fun h ↦ hcb (List.cons.inj h).1.symm]
    | cons a u' =>
      cases v with
      | nil =>
        simp only [List.shuffleWords_nil_right, List.count_cons, List.count_nil, zero_add]
        by_cases hca : c = a
        · subst hca; simp
        · simp [hca, beq_false_of_ne fun h ↦ hca (List.cons.inj h).1.symm]
      | cons b v' =>
        simp only [List.shuffleWords_cons_cons, List.count_append, count_map_cons]

/-- Word coefficient of `ncShuffle (ncWord u) (ncWord v)` counts occurrences in
`List.shuffleWords u v`. -/
theorem ncShuffle_ncWord_wordCoeff (u v w : List (Fin d)) :
    wordCoeff (ncShuffle (ncWord u) (ncWord v)) w = ((List.shuffleWords u v).count w : ℂ) := by
  rw [ncShuffle_wordCoeff, ← maskCount_eq_count_shuffleWords]; push_cast
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hu : sublistByMask w m = u <;>
    by_cases hv : sublistByMask w (fun i ↦ !(m i)) = v <;> simp [hu, hv]

/-- Summing `(L.count x : R) * f x` over all `x` recovers the list sum `(L.map f).sum`. -/
lemma tsum_list_count_mul {α R : Type*} [BEq α] [LawfulBEq α] [Semiring R] [TopologicalSpace R]
    [ContinuousAdd R] [T2Space R] (L : List α) (f : α → R) :
    (∑' x : α, (L.count x : R) * f x) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    classical
    have hsupp : ∀ x ∉ L.toFinset, (L.count x : R) * f x = 0 := fun x hx ↦ by
      rw [List.mem_toFinset] at hx; simp [List.count_eq_zero.mpr hx]
    have hite_sum : (∑' x : α, (if a == x then (1 : R) else 0) * f x) = f a := by
      rw [tsum_eq_single a (fun x hx ↦ by simp [beq_false_of_ne (Ne.symm hx)])]; simp
    simp_rw [List.count_cons, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul]
    rw [Summable.tsum_add (summable_of_ne_finset_zero hsupp)
      (summable_of_ne_finset_zero (s := {a}) fun x hx ↦ by
        rw [Finset.mem_singleton] at hx; simp [beq_false_of_ne (Ne.symm hx)]),
      ih, hite_sum, List.map_cons, List.sum_cons, add_comm]

/-- Basis-word shuffle identity: pairing a word functional `f : List (Fin d) → ℂ` against
`ncShuffle (ncWord u) (ncWord v)` equals the shuffle sum `List.shufSum f u v`. -/
theorem sum_ncShuffle_ncWord_eq_shufSum (u v : List (Fin d)) (f : List (Fin d) → ℂ) :
    ∑' w : List (Fin d), wordCoeff (ncShuffle (ncWord u) (ncWord v)) w * f w =
      List.shufSum f u v := by
  simp_rw [ncShuffle_ncWord_wordCoeff]
  exact (tsum_list_count_mul (List.shuffleWords u v) f).trans (List.shufSum_def f u v).symm

/-- Word duality pairing $\langle \Omega, \Psi \rangle = \sum_w \Omega_w \Psi_w$ on
`NCSeries d`. -/
noncomputable def wordPairing (Ω Ψ : NCSeries d) : ℂ :=
  ∑' w : List (Fin d), wordCoeff Ω w * wordCoeff Ψ w

/-- Unfolded series formula for `wordPairing`. -/
theorem wordPairing_def (Ω Ψ : NCSeries d) :
    wordPairing Ω Ψ = ∑' w : List (Fin d), wordCoeff Ω w * wordCoeff Ψ w := rfl

@[simp]
theorem wordPairing_ncWord (I J : List (Fin d)) :
    wordPairing (ncWord I : NCSeries d) (ncWord J) = if I = J then 1 else 0 := by
  simp only [wordPairing, ncWord_wordCoeff]
  by_cases h : I = J
  · subst h; rw [tsum_eq_single I (fun w hw ↦ by simp [hw])]; simp
  · rw [ite_eq_right_iff.mpr fun hIJ ↦ (h hIJ).elim,
      show (fun w : List (Fin d) ↦ (if w = I then (1 : ℂ) else 0) * (if w = J then 1 else 0)) =
        fun _ ↦ 0 from funext fun w ↦ by by_cases hw : w = I <;> simp [hw, h], tsum_zero]

end NCSeriesAlgebra

section ExpGrowth

variable {d : ℕ}

/-- Exponential growth condition on coefficients of a non-commutative formal power series:
$\|\Omega_w\| \le C r^{|w|}$ for some $C, r > 0$. -/
def HasExpGrowth (Ω : NCSeries d) : Prop :=
  ∃ C > (0 : ℝ), ∃ r > (0 : ℝ), ∀ w : List (Fin d), ‖wordCoeff Ω w‖ ≤ C * r ^ w.length

/-- The zero series has exponential growth. -/
theorem hasExpGrowth_zero : HasExpGrowth (0 : NCSeries d) :=
  ⟨1, zero_lt_one, 1, zero_lt_one, fun _ ↦ by simp⟩

/-- The unit series `1` has exponential growth. -/
theorem hasExpGrowth_one : HasExpGrowth (1 : NCSeries d) :=
  ⟨1, zero_lt_one, 1, zero_lt_one, fun w ↦ by
    rw [one_wordCoeff]; split_ifs <;> simp⟩

/-- Every basis monomial `ncWord I` has exponential growth. -/
theorem hasExpGrowth_ncWord (I : List (Fin d)) : HasExpGrowth (ncWord I : NCSeries d) :=
  ⟨1, zero_lt_one, 1, zero_lt_one, fun w ↦ by
    rw [ncWord_wordCoeff]; split_ifs <;> simp⟩

/-- Every indeterminate `ncVar μ` has exponential growth. -/
theorem hasExpGrowth_ncVar (μ : Fin d) : HasExpGrowth (ncVar μ : NCSeries d) :=
  ncVar_eq_ncWord μ ▸ hasExpGrowth_ncWord [μ]

/-- Closure of `HasExpGrowth` under negation. -/
theorem hasExpGrowth_neg {Ω : NCSeries d} (h : HasExpGrowth Ω) : HasExpGrowth (-Ω) := by
  rcases h with ⟨C, hC, r, hr, hb⟩; exact ⟨C, hC, r, hr, fun w ↦ by simpa using hb w⟩

/-- Closure of `HasExpGrowth` under complex scalar multiplication. -/
theorem hasExpGrowth_smul (c : ℂ) {Ω : NCSeries d} (h : HasExpGrowth Ω) :
    HasExpGrowth (c • Ω) := by
  rcases h with ⟨C, hC, r, hr, hb⟩
  refine ⟨(‖c‖ + 1) * C, mul_pos (by positivity) hC, r, hr, fun w ↦ ?_⟩
  rw [smul_wordCoeff, norm_mul]
  exact (mul_le_mul (by linarith : ‖c‖ ≤ ‖c‖ + 1) (hb w)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Closure of `HasExpGrowth` under addition. -/
theorem hasExpGrowth_add {f g : NCSeries d} (hf : HasExpGrowth f) (hg : HasExpGrowth g) :
    HasExpGrowth (f + g) := by
  rcases hf with ⟨C₁, hC₁, r₁, hr₁, hb₁⟩; rcases hg with ⟨C₂, hC₂, r₂, hr₂, hb₂⟩
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, max r₁ r₂, lt_max_of_lt_left hr₁, fun w ↦ ?_⟩
  have h1 : ‖wordCoeff f w‖ ≤ C₁ * max r₁ r₂ ^ w.length :=
    (hb₁ w).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁.le (le_max_left _ _) _) hC₁.le)
  have h2 : ‖wordCoeff g w‖ ≤ C₂ * max r₁ r₂ ^ w.length :=
    (hb₂ w).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₂.le (le_max_right _ _) _) hC₂.le)
  rw [add_wordCoeff]
  exact (norm_add_le _ _).trans (by linarith)

/-- Closure of `HasExpGrowth` under subtraction. -/
theorem hasExpGrowth_sub {f g : NCSeries d} (hf : HasExpGrowth f) (hg : HasExpGrowth g) :
    HasExpGrowth (f - g) := sub_eq_add_neg f g ▸ hasExpGrowth_add hf (hasExpGrowth_neg hg)

private lemma hasExpGrowth_of_split_sum {f g h : NCSeries d}
    (hf : HasExpGrowth f) (hg : HasExpGrowth g)
    (ι : List (Fin d) → Type*) [∀ w, Fintype (ι w)]
    (hcard : ∀ w, (Fintype.card (ι w) : ℝ) ≤ (2 : ℝ) ^ w.length)
    (u v : ∀ w, ι w → List (Fin d))
    (hlen : ∀ w i, (u w i).length + (v w i).length = w.length)
    (hcoeff : ∀ w, wordCoeff h w = ∑ i : ι w, wordCoeff f (u w i) * wordCoeff g (v w i)) :
    HasExpGrowth h := by
  rcases hf with ⟨C₁, hC₁, r₁, hr₁, hb₁⟩; rcases hg with ⟨C₂, hC₂, r₂, hr₂, hb₂⟩
  let M := max r₁ r₂; have hM : 0 < M := lt_max_of_lt_left hr₁
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, 2 * M, by positivity, fun w ↦ ?_⟩
  rw [hcoeff w]
  have hterm : ∀ i : ι w,
      ‖wordCoeff f (u w i) * wordCoeff g (v w i)‖ ≤ C₁ * C₂ * M ^ w.length := fun i ↦ by
    rw [norm_mul]
    have h1 : ‖wordCoeff f (u w i)‖ ≤ C₁ * M ^ (u w i).length :=
      (hb₁ (u w i)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr₁.le (le_max_left _ _) _) hC₁.le)
    have h2 : ‖wordCoeff g (v w i)‖ ≤ C₂ * M ^ (v w i).length :=
      (hb₂ (v w i)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr₂.le (le_max_right _ _) _) hC₂.le)
    calc ‖wordCoeff f (u w i)‖ * ‖wordCoeff g (v w i)‖
        ≤ (C₁ * M ^ (u w i).length) * (C₂ * M ^ (v w i).length) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = C₁ * C₂ * M ^ w.length := by rw [← hlen w i, pow_add]; ring
  calc ‖∑ i : ι w, wordCoeff f (u w i) * wordCoeff g (v w i)‖
      ≤ ∑ _i : ι w, C₁ * C₂ * M ^ w.length :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)
    _ ≤ (2 : ℝ) ^ w.length * (C₁ * C₂ * M ^ w.length) := by
        simpa using mul_le_mul_of_nonneg_right (hcard w) (by positivity)
    _ = C₁ * C₂ * (2 * M) ^ w.length := by rw [mul_pow]; ring

/-- Closure of `HasExpGrowth` under concatenation multiplication. -/
theorem hasExpGrowth_mul {f g : NCSeries d} (hf : HasExpGrowth f) (hg : HasExpGrowth g) :
    HasExpGrowth (f * g) :=
  hasExpGrowth_of_split_sum hf hg (fun w ↦ Fin (w.length + 1))
    (fun w ↦ by
      simpa using (by exact_mod_cast (Nat.lt_two_pow_self : w.length + 1 ≤ 2 ^ w.length) :
        ((w.length + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ w.length))
    (fun w i ↦ w.take i.1) (fun w i ↦ w.drop i.1)
    (fun w i ↦ by rw [← List.length_append, List.take_append_drop])
    (fun w ↦ by rw [mul_wordCoeff, List.wordConv_def, List.sum_map_wordSplits])

/-- Closure of `HasExpGrowth` under the shuffle product `ncShuffle`. -/
theorem hasExpGrowth_ncShuffle {f g : NCSeries d} (hf : HasExpGrowth f) (hg : HasExpGrowth g) :
    HasExpGrowth (ncShuffle f g) :=
  hasExpGrowth_of_split_sum hf hg (fun w ↦ Fin w.length → Bool)
    (fun w ↦ by simp) (fun w m ↦ sublistByMask w m) (fun w m ↦ sublistByMask w (fun i ↦ !(m i)))
    length_sublistByMask_add (ncShuffle_wordCoeff f g)

/-- Closure of `HasExpGrowth` under `ℕ`-scalar multiplication. -/
lemma hasExpGrowth_nsmul (n : ℕ) {Ω : NCSeries d} (h : HasExpGrowth Ω) :
    HasExpGrowth (n • Ω) := by
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  exact hasExpGrowth_smul (n : ℂ) h

/-- Closure of `HasExpGrowth` under `ℤ`-scalar multiplication. -/
lemma hasExpGrowth_zsmul (z : ℤ) {Ω : NCSeries d} (h : HasExpGrowth Ω) :
    HasExpGrowth (z • Ω) := by
  rw [← Int.cast_smul_eq_zsmul ℂ]
  exact hasExpGrowth_smul (z : ℂ) h

/-- $\mathbb{C}$-subalgebra of formal power series
$\mathbb{C}\langle\langle\hat{x}_1,\dots,\hat{x}_d\rangle\rangle$ whose coefficients satisfy an
exponential growth bound. -/
def ncSeriesExpSubalgebra (d : ℕ) : Subalgebra ℂ (NCSeries d) where
  carrier := {Ω : NCSeries d | HasExpGrowth Ω}
  add_mem' hf hg := hasExpGrowth_add hf hg
  mul_mem' hf hg := hasExpGrowth_mul hf hg
  algebraMap_mem' c :=
    Algebra.algebraMap_eq_smul_one (A := NCSeries d) c ▸ hasExpGrowth_smul c hasExpGrowth_one

@[simp]
theorem mem_ncSeriesExpSubalgebra {Ω : NCSeries d} :
    Ω ∈ ncSeriesExpSubalgebra d ↔ HasExpGrowth Ω := Iff.rfl

/-- Type of formal power series $\mathbb{C}\langle\langle\hat{x}_1,\dots,\hat{x}_d
\rangle\rangle_{\exp}$ with exponential coefficient growth, defined as the carrier subtype of
`ncSeriesExpSubalgebra d`. -/
abbrev NCSeriesExp (d : ℕ) : Type := ↥(ncSeriesExpSubalgebra d)

/-- Extensionality for `NCSeriesExp d` via coercion to `NCSeries d`. -/
theorem NCSeriesExp.ext {f g : NCSeriesExp d} (h : f.1 = g.1) : f = g := Subtype.ext h

/-- Coercion of `0 : NCSeriesExp d` to `NCSeries d`. -/
theorem NCSeriesExp.coe_zero : ((0 : NCSeriesExp d) : NCSeries d) = 0 := rfl

/-- Coercion of `1 : NCSeriesExp d` to `NCSeries d`. -/
theorem NCSeriesExp.coe_one : ((1 : NCSeriesExp d) : NCSeries d) = 1 := rfl

/-- Coercion of addition on `NCSeriesExp d` to `NCSeries d`. -/
theorem NCSeriesExp.coe_add (f g : NCSeriesExp d) :
    ((f + g : NCSeriesExp d) : NCSeries d) = f.1 + g.1 := rfl

/-- Coercion of negation on `NCSeriesExp d` to `NCSeries d`. -/
theorem NCSeriesExp.coe_neg (f : NCSeriesExp d) :
    ((-f : NCSeriesExp d) : NCSeries d) = -f.1 := rfl

/-- Coercion of subtraction on `NCSeriesExp d` to `NCSeries d`. -/
theorem NCSeriesExp.coe_sub (f g : NCSeriesExp d) :
    ((f - g : NCSeriesExp d) : NCSeries d) = f.1 - g.1 := rfl

/-- Coercion of scalar multiplication on `NCSeriesExp d` to `NCSeries d`. -/
theorem NCSeriesExp.coe_smul (c : ℂ) (f : NCSeriesExp d) :
    ((c • f : NCSeriesExp d) : NCSeries d) = c • f.1 := rfl

/-- Coercion of multiplication on `NCSeriesExp d` to `NCSeries d`. -/
theorem NCSeriesExp.coe_mul (f g : NCSeriesExp d) :
    ((f * g : NCSeriesExp d) : NCSeries d) = f.1 * g.1 := rfl

/-- Basis word $\hat{x}_I$ in `NCSeriesExp d`. -/
noncomputable def ncWordExp (I : List (Fin d)) : NCSeriesExp d := ⟨ncWord I, hasExpGrowth_ncWord I⟩

/-- Indeterminate $\hat{x}_\mu$ in `NCSeriesExp d`. -/
noncomputable def ncVarExp (μ : Fin d) : NCSeriesExp d := ⟨ncVar μ, hasExpGrowth_ncVar μ⟩

@[simp]
theorem ncWordExp_coe (I : List (Fin d)) :
    (ncWordExp I : NCSeries d) = ncWord I := rfl

@[simp]
theorem ncVarExp_coe (μ : Fin d) :
    (ncVarExp μ : NCSeries d) = ncVar μ := rfl

end ExpGrowth

end Papers.arxiv_2608_02861
