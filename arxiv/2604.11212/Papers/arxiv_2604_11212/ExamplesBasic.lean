module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie-Pierre Béal, Vincent Jugé, Eugene
   Gilburg, Jean Mairesse, Dominique Perrin, "Sofic measures", arXiv:2604.11212 (v2),
   https://arxiv.org/abs/2604.11212v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11212.LinearRepresentations
public import Papers.arxiv_2604_11212.RepresentationEquivalence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Examples of Sofic Measures and Linear Representations (Sections 3–4)

This module formalizes Examples 3.2, 4.1, 4.2, and 4.3 from Sections 3 and 4 of Marie-Pierre Béal,
Vincent Jugé, Eugene Gilburg, Jean Mairesse, and Dominique Perrin, *Sofic measures*
(`arXiv:2604.11212v2`), using the canonical `TauCeti.LinearRepresentation` carrier:
- **Example 3.2 (`\label{exampleBoylePetersen1}`, lines 392–442)**: the
  `3`-state `1`-step Markov chain `(example32Vec, example32Mat)` pushed forward by
  `example32Map : Fin 3 → Bool` to a sofic measure (`example32_isSoficMeasure`) with stochastic
  presentation `example32Rep`.
- **Example 4.1 (lines 463–480)**: proof that `example32Rep` is reduced (`IsReducedRep`).
- **Example 4.2 (`\label{figureExample2}`, lines 485–534)**: a `3`-state `1`-step Markov chain
  whose `3`-dimensional sofic representation `example42Rep` matches the `1`-block pushforward of
  `(example42Vec, example42Mat)` along `example32Map` and reduces via `example42Intertwiner` to
  `example42ReducedRep`.
- **Example 4.3 (lines 539–568)**: the `4`-parameter family `example43Rep p q r s` of non-negative
  `5`-dimensional representations whose equivalent `4`-dimensional representation
  `example43ReducedRep p q r s` fails non-negativity when `q < s * (r + q)` (witnessed at
  `p = 3/4, q = 1/4, r = 1/3, s = 2/3`), is reduced for `p ≠ r`, and collapses to a `1`-dimensional
  reduced Bernoulli representation realizing a Bernoulli measure when `p = r`.

## Source correspondence
* `soficMeasures.tex`:
  - Example 3.2 (`\label{exampleBoylePetersen1}`, lines 392–442):
    `example32Vec`, `example32Mat`, `example32Map`, `example32Rep`, `example32_isMarkovPair`,
    `example32_isStochasticPresentation`, `example32_wordFun`, `example32_isSoficMeasure`.
  - Example 4.1 (lines 463–480): `example41_isReduced`.
  - Example 4.2 (`\label{figureExample2}`, lines 485–534): `example42Vec`, `example42Mat`,
    `example42_isMarkovPair`, `example42Rep`, `example42_wordFun`, `example42Intertwiner`,
    `example42ReducedRep`, `example42_intertwine`, `example42_equivalent`, `example42_isReduced`.
  - Example 4.3 (lines 539–568): `example43Rep`, `example43ReducedRep`, `example43BernoulliRep`,
    `example43_isNonneg`, `example43_equivalent`, `example43_not_isNonneg`,
    `example43_witness_not_nonneg`, `example43_isReduced_of_ne`, `example43_bernoulli_of_eq`.
-/

public section

noncomputable section

open MeasureTheory SymbolicDynamics.FullShift

namespace Papers.arxiv_2604_11212

/-! ### Common Algebraic Helpers -/

section Helpers

private lemma equivalent_of_intertwine {A : Type*} {n₁ n₂ : ℕ}
    {rep₁ : TauCeti.LinearRepresentation A (Fin n₁) ℝ}
    {rep₂ : TauCeti.LinearRepresentation A (Fin n₂) ℝ}
    (L : Matrix (Fin n₂) (Fin n₁) ℝ)
    (hgam : rep₂.final = Matrix.mulVec L rep₁.final)
    (hlam : rep₁.init = Matrix.vecMul rep₂.init L)
    (hphi : ∀ a : A, rep₂.transition a * L = L * rep₁.transition a) :
    EquivalentRep rep₁ rep₂ := by
  ext w
  rw [eval_eq_dotProduct_colVec, eval_eq_dotProduct_colVec]
  have hcol : colVec rep₂ w = Matrix.mulVec L (colVec rep₁ w) := by
    induction w with
    | nil => rw [colVec_nil, colVec_nil, hgam]
    | cons a u ih =>
      rw [colVec_cons, colVec_cons, ih, Matrix.mulVec_mulVec, hphi a, ← Matrix.mulVec_mulVec]
  rw [hcol, Matrix.dotProduct_mulVec, ← hlam]

private lemma span_eq_top_of_single_mem {n : ℕ} (S : Submodule ℝ (Fin n → ℝ))
    (hsing : ∀ i : Fin n, Pi.single i (1 : ℝ) ∈ S) : S = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [hx]
  exact Submodule.sum_mem S fun i _ ↦ S.smul_mem (x i) (hsing i)

private lemma rowSpan_vecMul_mem {A : Type*} {n : ℕ}
    (rep : TauCeti.LinearRepresentation A (Fin n) ℝ) (a : A)
    {x : Fin n → ℝ} (hx : x ∈ Submodule.span ℝ (Set.range rep.evalVec)) :
    Matrix.vecMul x (rep.transition a) ∈ Submodule.span ℝ (Set.range rep.evalVec) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨w, rfl⟩
    have h1 : Matrix.vecMul (rep.evalVec w) (rep.transition a) = rep.evalVec (w ++ [a]) := by
      rw [evalVec_append_vecMul, TauCeti.LinearRepresentation.matrixWord_singleton]
    rw [h1]
    exact Submodule.subset_span ⟨w ++ [a], rfl⟩
  | zero => simp
  | add u v _ _ ihu ihv =>
    rw [Matrix.add_vecMul]
    exact (Submodule.span ℝ (Set.range rep.evalVec)).add_mem ihu ihv
  | smul c u _ ihu =>
    rw [Matrix.smul_vecMul]
    exact (Submodule.span ℝ (Set.range rep.evalVec)).smul_mem c ihu

private lemma getLastD_append_singleton {A : Type*} (l : List A) (d k : A) :
    (l ++ [k]).getLastD d = k := by
  induction l generalizing d with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => exact ih y

private lemma markovWordFun_append_two {A : Type*} (v : A → ℝ) (M : Matrix A A ℝ)
    (l : List A) (k j : A) :
    markovWordFun v M ((l ++ [k]) ++ [j]) = markovWordFun v M (l ++ [k]) * M k j := by
  cases l with
  | nil =>
    rw [List.nil_append, markovWordFun_append_singleton]
    rfl
  | cons a as =>
    rw [show ((a :: as) ++ [k]) ++ [j] = (a :: (as ++ [k])) ++ [j] by rfl,
      markovWordFun_append_singleton]
    dsimp only
    rw [show (a :: (as ++ [k])) = (a :: as) ++ [k] by rfl, getLastD_append_singleton]

private def listSnocEquiv {α β : Type*} (w : List α) (a : α) :
    (Fin w.length → β) × β ≃ (Fin (w ++ [a]).length → β) where
  toFun p i := if h : i.1 < w.length then p.1 ⟨i.1, h⟩ else p.2
  invFun u :=
    (fun i ↦ u ⟨i.1, by simp only [List.length_append, List.length_singleton]; omega⟩,
     u ⟨w.length, by simp only [List.length_append, List.length_singleton]; omega⟩)
  left_inv p := by
    ext i
    · simp [i.isLt]
    · simp
  right_inv u := by
    ext i
    by_cases h : i.1 < w.length
    · simp [h]
    · have hi : i.1 = w.length := by
        have := i.isLt
        simp only [List.length_append, List.length_singleton] at this
        omega
      simp only [h, ↓reduceDIte]
      congr 1
      exact Fin.ext hi.symm

private lemma ofFn_listSnocEquiv_eq {w : List Bool} {a : Bool}
    (u : Fin w.length → Fin 3) (k : Fin 3) :
    List.ofFn (listSnocEquiv w a (u, k)) = List.ofFn u ++ [k] := by
  refine List.ext_getElem (by simp) fun idx h₁ _ ↦ ?_
  rw [List.getElem_ofFn]
  by_cases hilt : idx < w.length
  · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hilt), List.getElem_ofFn]
    simp [listSnocEquiv, hilt]
  · have hidx : idx = w.length := by
      simp only [List.length_ofFn, List.length_append, List.length_singleton] at h₁
      omega
    subst hidx
    rw [List.getElem_append_right (by simp)]
    simp [listSnocEquiv]

private lemma ofFn_listSnocEquiv_map_eq (f : Fin 3 → Bool) {w : List Bool} {a : Bool}
    (u : Fin w.length → Fin 3) (k : Fin 3) :
    (List.ofFn (fun i ↦ f (listSnocEquiv w a (u, k) i)) = w ++ [a]) ↔
      (List.ofFn (fun i ↦ f (u i)) = w ∧ f k = a) := by
  have hmap :
      List.ofFn (fun i ↦ f (listSnocEquiv w a (u, k) i)) =
        List.ofFn (fun i ↦ f (u i)) ++ [f k] := by
    have h1 :
        (List.ofFn fun i ↦ f (listSnocEquiv w a (u, k) i)) =
          (List.ofFn (listSnocEquiv w a (u, k))).map f := by
      simp [List.map_ofFn, Function.comp_def]
    rw [h1, ofFn_listSnocEquiv_eq, List.map_append, List.map_singleton, List.map_ofFn]
    rfl
  rw [hmap]
  constructor
  · intro heq
    have hk : f k = a := List.singleton_inj.mp (List.append_inj_right' heq rfl)
    rw [hk] at heq
    exact ⟨List.append_cancel_right heq, hk⟩
  · rintro ⟨hw, hk⟩
    rw [hw, hk]

private lemma oneBlockBool_evalVec_append_eq
    (v : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (hp : IsMarkovPair v M)
    (f : Fin 3 → Bool) (rep : TauCeti.LinearRepresentation Bool (Fin 3) ℝ)
    (hlam : ∀ j, rep.init j = v j)
    (hphi : ∀ c i j, rep.transition c i j = if f j = c then M i j else 0)
    (w : List Bool) (a : Bool) (j : Fin 3) :
    rep.evalVec (w ++ [a]) j =
      if f j = a then
        ∑ u : Fin w.length → Fin 3,
          if List.ofFn (fun i ↦ f (u i)) = w then
            markovWordFun v M (List.ofFn u ++ [j])
          else 0
      else 0 := by
  induction w using List.reverseRecOn generalizing a j with
  | nil =>
    simp only [List.nil_append]
    rw [show [a] = [] ++ [a] from rfl, evalVec_append_vecMul,
      TauCeti.LinearRepresentation.matrixWord_singleton, TauCeti.LinearRepresentation.evalVec_nil]
    simp only [Matrix.vecMul, dotProduct, hlam, hphi, mul_ite, mul_zero]
    split_ifs with hfj
    · have : IsEmpty (Fin ([] : List Bool).length) := ⟨fun i ↦ Nat.not_lt_zero i.1 i.2⟩
      have : Unique (Fin ([] : List Bool).length → Fin 3) := Pi.uniqueOfIsEmpty _
      have hrhs :
          (∑ u : Fin ([] : List Bool).length → Fin 3,
            if List.ofFn (fun i ↦ f (u i)) = [] then
              markovWordFun v M (List.ofFn u ++ [j])
            else 0) = v j := by
        rw [Fintype.sum_unique]
        simp [markovWordFun_cons]
      rw [hrhs]
      simpa [Matrix.vecMul, dotProduct] using congrFun hp.stationary j
    · simp
  | append_singleton w b ih =>
    rw [evalVec_append_vecMul, TauCeti.LinearRepresentation.matrixWord_singleton]
    simp only [Matrix.vecMul, dotProduct, hphi, mul_ite, mul_zero]
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [ih b k]]
    split_ifs with hfj
    · have hpull : ∀ k : Fin 3,
          (if f k = b then
            ∑ u : Fin w.length → Fin 3,
              if List.ofFn (fun i ↦ f (u i)) = w then
                markovWordFun v M (List.ofFn u ++ [k])
              else 0
          else 0) * M k j =
          ∑ u : Fin w.length → Fin 3,
            if List.ofFn (fun i ↦ f (u i)) = w ∧ f k = b then
              markovWordFun v M ((List.ofFn u ++ [k]) ++ [j])
            else 0 := by
        intro k
        by_cases hk : f k = b
        · simp only [hk, ↓reduceIte, and_true, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          split_ifs
          · exact (markovWordFun_append_two v M (List.ofFn u) k j).symm
          · simp
        · simp [hk]
      rw [Finset.sum_congr rfl fun k _ ↦ hpull k, Finset.sum_comm]
      rw [← Fintype.sum_prod_type (f := fun p : (Fin w.length → Fin 3) × Fin 3 ↦
        if List.ofFn (fun i ↦ f (p.1 i)) = w ∧ f p.2 = b then
          markovWordFun v M ((List.ofFn p.1 ++ [p.2]) ++ [j])
        else 0)]
      refine Fintype.sum_equiv (listSnocEquiv w b)
        (fun p ↦ if List.ofFn (fun i ↦ f (p.1 i)) = w ∧ f p.2 = b then
          markovWordFun v M ((List.ofFn p.1 ++ [p.2]) ++ [j])
        else 0)
        (fun u' ↦ if List.ofFn (fun i ↦ f (u' i)) = w ++ [b] then
          markovWordFun v M (List.ofFn u' ++ [j])
        else 0)
        fun ⟨u, k⟩ ↦ ?_
      dsimp only
      simp only [ofFn_listSnocEquiv_eq, ofFn_listSnocEquiv_map_eq]
    · simp

private lemma oneBlockBool_eval_eq
    (v : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (hp : IsMarkovPair v M)
    (f : Fin 3 → Bool) (rep : TauCeti.LinearRepresentation Bool (Fin 3) ℝ)
    (hlam : ∀ j, rep.init j = v j)
    (hphi : ∀ c i j, rep.transition c i j = if f j = c then M i j else 0)
    (hgam : ∀ j, rep.final j = 1) (w : List Bool) :
    rep.eval w =
      ∑ u : Fin w.length → Fin 3,
        if List.ofFn (fun i ↦ f (u i)) = w then markovWordFun v M (List.ofFn u) else 0 := by
  rw [rep.eval_def]
  simp only [dotProduct, hgam, mul_one]
  cases w using List.reverseRecOn with
  | nil =>
    rw [TauCeti.LinearRepresentation.evalVec_nil]
    have : IsEmpty (Fin ([] : List Bool).length) := ⟨fun i ↦ Nat.not_lt_zero i.1 i.2⟩
    have : Unique (Fin ([] : List Bool).length → Fin 3) := Pi.uniqueOfIsEmpty _
    conv_rhs => rw [Fintype.sum_unique]
    simp only [hlam, List.ofFn_zero, ↓reduceIte, markovWordFun_nil]
    exact hp.probDist.sum_eq_one
  | append_singleton w a =>
    rw [Finset.sum_congr rfl fun j _ ↦
      oneBlockBool_evalVec_append_eq v M hp f rep hlam hphi w a j]
    have hpull :
        ∑ j : Fin 3,
          (if f j = a then
            ∑ u : Fin w.length → Fin 3,
              if List.ofFn (fun i ↦ f (u i)) = w then
                markovWordFun v M (List.ofFn u ++ [j])
              else 0
          else 0) =
        ∑ u : Fin w.length → Fin 3, ∑ j : Fin 3,
          if List.ofFn (fun i ↦ f (u i)) = w ∧ f j = a then
            markovWordFun v M (List.ofFn u ++ [j])
          else 0 := by
      trans ∑ j : Fin 3, ∑ u : Fin w.length → Fin 3,
        if List.ofFn (fun i ↦ f (u i)) = w ∧ f j = a then
          markovWordFun v M (List.ofFn u ++ [j])
        else 0
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hfj : f j = a
        · simp only [hfj, ↓reduceIte, and_true]
        · simp [hfj]
      · exact Finset.sum_comm
    rw [hpull, ← Fintype.sum_prod_type (f := fun p : (Fin w.length → Fin 3) × Fin 3 ↦
      if List.ofFn (fun i ↦ f (p.1 i)) = w ∧ f p.2 = a then
        markovWordFun v M (List.ofFn p.1 ++ [p.2])
      else 0)]
    refine Fintype.sum_equiv (listSnocEquiv w a)
      (fun p ↦ if List.ofFn (fun i ↦ f (p.1 i)) = w ∧ f p.2 = a then
        markovWordFun v M (List.ofFn p.1 ++ [p.2])
      else 0)
      (fun u' ↦ if List.ofFn (fun i ↦ f (u' i)) = w ++ [a] then
        markovWordFun v M (List.ofFn u')
      else 0)
      fun ⟨u, k⟩ ↦ ?_
    dsimp only
    simp only [ofFn_listSnocEquiv_eq, ofFn_listSnocEquiv_map_eq]

private lemma isMarkovPair_sym3 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    IsMarkovPair (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ)
      (Matrix.of ![![0, a, b], ![a, b, 0], ![b, 0, a]]) where
  probDist := ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩
  stochasticMat :=
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> linarith,
     fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_three] <;> linarith⟩
  stationary := by
    ext j
    fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> linarith
  irreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos]
    · intro i j
      fin_cases i <;> fin_cases j
      · refine ⟨2, by omega, ?_⟩
        simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
        nlinarith
      · refine ⟨1, Nat.one_pos, ?_⟩
        simp [ha]
      · refine ⟨1, Nat.one_pos, ?_⟩
        simp [hb]
      · refine ⟨1, Nat.one_pos, ?_⟩
        simp [ha]
      · refine ⟨1, Nat.one_pos, ?_⟩
        simp [hb]
      · refine ⟨2, by omega, ?_⟩
        simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
        nlinarith
      · refine ⟨1, Nat.one_pos, ?_⟩
        simp [hb]
      · refine ⟨2, by omega, ?_⟩
        simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
        nlinarith
      · refine ⟨1, Nat.one_pos, ?_⟩
        simp [ha]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp <;> linarith

end Helpers

/-! ### 1. Example 3.2 (`\label{exampleBoylePetersen1}`, lines 392–442) -/

section Example32

/-- Stationary initial distribution `v = [1/3, 1/3, 1/3]` of Example 3.2. -/
def example32Vec : Fin 3 → ℝ :=
  ![1 / 3, 1 / 3, 1 / 3]

/-- Definitional expansion of `example32Vec`. -/
theorem example32Vec_def : example32Vec = ![1 / 3, 1 / 3, 1 / 3] := by rfl

/-- Coordinate values of `example32Vec`. -/
@[simp]
theorem example32Vec_apply (i : Fin 3) : example32Vec i = (1 / 3 : ℝ) := by
  fin_cases i <;> simp [example32Vec]

/-- Stochastic transition matrix `M` of Example 3.2. -/
def example32Mat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 2 / 3, 1 / 3], ![2 / 3, 1 / 3, 0], ![1 / 3, 0, 2 / 3]]

/-- Definitional expansion of `example32Mat`. -/
theorem example32Mat_def :
    example32Mat =
      Matrix.of ![![0, 2 / 3, 1 / 3], ![2 / 3, 1 / 3, 0], ![1 / 3, 0, 2 / 3]] := by rfl

/-- `1`-block factor map `f : {0, 1, 2} → Bool` (`0 ↦ false` (`a`), `1, 2 ↦ true` (`b`)). -/
def example32Map : Fin 3 → Bool
  | 0 => false
  | 1 => true
  | 2 => true

/-- Definitional expansion of `example32Map`. -/
theorem example32Map_def (i : Fin 3) : example32Map i = decide (i ≠ 0) := by
  fin_cases i <;> rfl

/-- `3`-dimensional linear representation `(λ, φ, γ)` of Example 3.2 over `Bool`. -/
def example32Rep : TauCeti.LinearRepresentation Bool (Fin 3) ℝ where
  init := ![1 / 3, 1 / 3, 1 / 3]
  transition
    | false => Matrix.of ![![0, 0, 0], ![2 / 3, 0, 0], ![1 / 3, 0, 0]]
    | true => Matrix.of ![![0, 2 / 3, 1 / 3], ![0, 1 / 3, 0], ![0, 0, 2 / 3]]
  final := ![1, 1, 1]

/-- Initial vector of `example32Rep`. -/
@[simp]
theorem example32Rep_init : example32Rep.init = ![1 / 3, 1 / 3, 1 / 3] := by rfl

/-- Transition matrices of `example32Rep`. -/
@[simp]
theorem example32Rep_transition_false :
    example32Rep.transition false =
      Matrix.of ![![0, 0, 0], ![2 / 3, 0, 0], ![1 / 3, 0, 0]] := by rfl

/-- Transition matrix for `true` in `example32Rep`. -/
@[simp]
theorem example32Rep_transition_true :
    example32Rep.transition true =
      Matrix.of ![![0, 2 / 3, 1 / 3], ![0, 1 / 3, 0], ![0, 0, 2 / 3]] := by rfl

/-- Final vector of `example32Rep`. -/
@[simp]
theorem example32Rep_final : example32Rep.final = ![1, 1, 1] := by rfl

private lemma example32Rep_transition_apply (c : Bool) (i j : Fin 3) :
    example32Rep.transition c i j = if example32Map j = c then example32Mat i j else 0 := by
  cases c <;> fin_cases i <;> fin_cases j <;>
    simp [example32Rep, example32Map, example32Mat]

/-- `(example32Vec, example32Mat)` is an irreducible Markov pair. -/
theorem example32_isMarkovPair : IsMarkovPair example32Vec example32Mat :=
  isMarkovPair_sym3 (by norm_num) (by norm_num) (by norm_num)

/-- `example32Rep` is a stochastic linear presentation satisfying conditions (i)–(iii) of
Theorem 3.1. -/
theorem example32_isStochasticPresentation : IsStochasticPresentation example32Rep := by
  refine ⟨⟨fun i ↦ ?_, fun c i j ↦ ?_, fun j ↦ ?_⟩,
    ⟨fun i j ↦ ?_, fun i ↦ ?_⟩, ⟨fun i ↦ ?_, ?_⟩, fun j ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [example32Rep]
  · cases c <;> fin_cases i <;> fin_cases j <;> norm_num [example32Rep]
  · fin_cases j <;> norm_num [example32Rep]
  · simp only [Fintype.sum_bool, Matrix.add_apply]
    fin_cases i <;> fin_cases j <;> norm_num [example32Rep]
  · simp only [Fintype.sum_bool, Matrix.add_apply, Fin.sum_univ_three]
    fin_cases i <;> norm_num [example32Rep]
  · fin_cases i <;> norm_num [example32Rep]
  · norm_num [Fin.sum_univ_three, example32Rep]
  · fin_cases j <;> norm_num [example32Rep]
  · ext j
    simp only [Fintype.sum_bool, Matrix.vecMul, dotProduct, Matrix.add_apply, Fin.sum_univ_three]
    fin_cases j <;> norm_num [example32Rep]

/-- The word function of `example32Rep` equals the `1`-block pushforward of
`markovWordFun example32Vec example32Mat` along `example32Map`. -/
theorem example32_wordFun :
    ∀ w : List Bool,
      example32Rep.eval w =
        ∑ u : Fin w.length → Fin 3,
          if List.ofFn (fun i ↦ example32Map (u i)) = w then
            markovWordFun example32Vec example32Mat (List.ofFn u)
          else 0 :=
  oneBlockBool_eval_eq example32Vec example32Mat example32_isMarkovPair
    example32Map example32Rep
    (fun j ↦ by fin_cases j <;> rfl) example32Rep_transition_apply
    (fun j ↦ by fin_cases j <;> rfl)

/-- `example32Rep` realizes an honest sofic measure on the image subshift
`(markovSubshift example32Mat).imageOfMorphism (oneBlockCode example32Map)`. -/
theorem example32_isSoficMeasure :
    ∃ (Y : Subshift Bool ℤ) (ν : Measure Y),
      IsSoficMeasure Y ν ∧ ∀ w : List Bool, example32Rep.eval w = wordMeasure ν w := by
  let X : Subshift (Fin 3) ℤ := markovSubshift example32Mat
  obtain ⟨μ, hμ_inv, hμ_word⟩ :=
    exists_markovMeasure example32_isMarkovPair.toIsMarkovPairUnrestricted X le_rfl
  have hμ_markov : IsOneStepMarkovMeasure X μ :=
    ⟨hμ_inv, example32Vec, example32Mat, example32_isMarkovPair, le_rfl, hμ_word⟩
  let Φ : X → (ℤ → Bool) := fun x ↦ oneBlockCode example32Map x.1
  have hΦ_cont : Continuous Φ :=
    (continuous_oneBlockCode_of_discrete example32Map).comp continuous_subtype_val
  have hΦ_equiv : IsShiftEquivariant X Φ :=
    fun k x ↦ oneBlockCode_shift example32Map k x.1
  let Y : Subshift Bool ℤ := X.imageOfMorphism Φ hΦ_cont hΦ_equiv
  let ϕ : X → Y := Set.rangeFactorization Φ
  have hϕ_fac : X.IsFactorMap Y ϕ := X.isFactorMap_rangeFactorization Φ hΦ_cont hΦ_equiv
  refine ⟨Y, μ.map ϕ,
    ⟨Fin 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, X, μ, ϕ, isOfFiniteType_markovSubshift example32Mat, hμ_markov, hϕ_fac, rfl⟩,
    fun w ↦ ?_⟩
  rw [example32_wordFun w,
    wordMeasure_map_oneBlock hμ_inv example32Map hϕ_fac.1.1 (fun _ _ ↦ rfl) w]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  split_ifs
  · exact (hμ_word (List.ofFn u)).symm
  · rfl

end Example32

/-! ### 2. Example 4.1 (lines 463–480) -/

section Example41

/-- `example32Rep` is reduced: `evalVec []`, `evalVec [false]`, `evalVec [false, true]`
span `ℝ³`, and `colVec []`, `colVec [false]`, `colVec [true, false]` span `ℝ³`. -/
theorem example41_isReduced : IsReducedRep example32Rep := by
  refine ⟨span_eq_top_of_single_mem _ fun i ↦ ?_, span_eq_top_of_single_mem _ fun i ↦ ?_⟩
  · let S := Submodule.span ℝ (Set.range example32Rep.evalVec)
    have hr0 : example32Rep.evalVec [] ∈ S := Submodule.subset_span ⟨[], rfl⟩
    have hr1 : example32Rep.evalVec [false] ∈ S := Submodule.subset_span ⟨[false], rfl⟩
    have hr2 : example32Rep.evalVec [false, true] ∈ S :=
      Submodule.subset_span ⟨[false, true], rfl⟩
    have hv0 : example32Rep.evalVec [] = ![1 / 3, 1 / 3, 1 / 3] := by
      ext j
      rw [TauCeti.LinearRepresentation.evalVec_nil]
      fin_cases j <;> norm_num [example32Rep]
    have hv1 : example32Rep.evalVec [false] = ![1 / 3, 0, 0] := by
      ext j
      rw [show example32Rep.evalVec [false] =
        Matrix.vecMul (example32Rep.evalVec []) (example32Rep.transition false) by
          simpa using evalVec_append_vecMul example32Rep [] [false], hv0]
      fin_cases j <;> simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;>
        norm_num [example32Rep]
    have hv2 : example32Rep.evalVec [false, true] = ![0, 2 / 9, 1 / 9] := by
      ext j
      rw [show example32Rep.evalVec [false, true] =
        Matrix.vecMul (example32Rep.evalVec [false]) (example32Rep.transition true) by
          simpa using evalVec_append_vecMul example32Rep [false] [true], hv1]
      fin_cases j <;> simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;>
        norm_num [example32Rep]
    have he0 : Pi.single (0 : Fin 3) (1 : ℝ) = (3 : ℝ) • example32Rep.evalVec [false] := by
      rw [hv1]
      ext j
      fin_cases j <;> norm_num [Pi.single_apply]
    have he1 : Pi.single (1 : Fin 3) (1 : ℝ) = (9 : ℝ) • example32Rep.evalVec [false, true] -
        ((3 : ℝ) • example32Rep.evalVec [] - (3 : ℝ) • example32Rep.evalVec [false]) := by
      rw [hv0, hv1, hv2]
      ext j
      fin_cases j <;> norm_num [Pi.single_apply]
    have he2 : Pi.single (2 : Fin 3) (1 : ℝ) =
        (2 : ℝ) • ((3 : ℝ) • example32Rep.evalVec [] - (3 : ℝ) • example32Rep.evalVec [false]) -
          (9 : ℝ) • example32Rep.evalVec [false, true] := by
      rw [hv0, hv1, hv2]
      ext j
      fin_cases j <;> norm_num [Pi.single_apply]
    fin_cases i
    · change Pi.single (0 : Fin 3) (1 : ℝ) ∈ S
      rw [he0]
      exact S.smul_mem 3 hr1
    · change Pi.single (1 : Fin 3) (1 : ℝ) ∈ S
      rw [he1]
      exact S.sub_mem (S.smul_mem 9 hr2) (S.sub_mem (S.smul_mem 3 hr0) (S.smul_mem 3 hr1))
    · change Pi.single (2 : Fin 3) (1 : ℝ) ∈ S
      rw [he2]
      exact S.sub_mem (S.smul_mem 2 (S.sub_mem (S.smul_mem 3 hr0) (S.smul_mem 3 hr1)))
        (S.smul_mem 9 hr2)
  · let S := Submodule.span ℝ (Set.range (colVec example32Rep))
    have hc0 : colVec example32Rep [] ∈ S := Submodule.subset_span ⟨[], rfl⟩
    have hc1 : colVec example32Rep [false] ∈ S := Submodule.subset_span ⟨[false], rfl⟩
    have hc2 : colVec example32Rep [true, false] ∈ S :=
      Submodule.subset_span ⟨[true, false], rfl⟩
    have hv0 : colVec example32Rep [] = ![1, 1, 1] := by
      ext j
      rw [colVec_nil]
      fin_cases j <;> norm_num [example32Rep]
    have hv1 : colVec example32Rep [false] = ![0, 2 / 3, 1 / 3] := by
      ext j
      rw [colVec_cons, hv0]
      fin_cases j <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        norm_num [example32Rep]
    have hv2 : colVec example32Rep [true, false] = ![5 / 9, 2 / 9, 2 / 9] := by
      ext j
      rw [colVec_cons, hv1]
      fin_cases j <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        norm_num [example32Rep]
    have h011_mem : (![0, 1, 1] : Fin 3 → ℝ) ∈ S := by
      rw [show (![0, 1, 1] : Fin 3 → ℝ) = (-1 / 3 : ℝ) •
        ((9 : ℝ) • colVec example32Rep [true, false] - (5 : ℝ) • colVec example32Rep []) by
          rw [hv0, hv2]; ext j; fin_cases j <;> norm_num]
      exact S.smul_mem (-1 / 3) (S.sub_mem (S.smul_mem 9 hc2) (S.smul_mem 5 hc0))
    have he1 : Pi.single (1 : Fin 3) (1 : ℝ) =
        (3 : ℝ) • colVec example32Rep [false] - ![0, 1, 1] := by
      rw [hv1]
      ext j
      fin_cases j <;> norm_num [Pi.single_apply]
    fin_cases i
    · change Pi.single (0 : Fin 3) (1 : ℝ) ∈ S
      rw [show Pi.single (0 : Fin 3) (1 : ℝ) = colVec example32Rep [] - ![0, 1, 1] by
        rw [hv0]; ext j; fin_cases j <;> norm_num [Pi.single_apply]]
      exact S.sub_mem hc0 h011_mem
    · change Pi.single (1 : Fin 3) (1 : ℝ) ∈ S
      rw [he1]
      exact S.sub_mem (S.smul_mem 3 hc1) h011_mem
    · change Pi.single (2 : Fin 3) (1 : ℝ) ∈ S
      rw [show Pi.single (2 : Fin 3) (1 : ℝ) =
        (![0, 1, 1] : Fin 3 → ℝ) - Pi.single (1 : Fin 3) (1 : ℝ) by
          ext j; fin_cases j <;> norm_num [Pi.single_apply]]
      exact S.sub_mem h011_mem (by rw [he1]; exact S.sub_mem (S.smul_mem 3 hc1) h011_mem)

end Example41

/-! ### 3. Example 4.2 (`\label{figureExample2}`, lines 485–534) -/

section Example42

/-- Stationary distribution `v = [1/3, 1/3, 1/3]` of Example 4.2. -/
def example42Vec : Fin 3 → ℝ :=
  ![1 / 3, 1 / 3, 1 / 3]

/-- Definitional expansion of `example42Vec`. -/
theorem example42Vec_def : example42Vec = ![1 / 3, 1 / 3, 1 / 3] := by rfl

/-- Stochastic transition matrix `M` of Example 4.2. -/
def example42Mat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1 / 2, 1 / 2], ![1 / 2, 1 / 2, 0], ![1 / 2, 0, 1 / 2]]

/-- Definitional expansion of `example42Mat`. -/
theorem example42Mat_def :
    example42Mat =
      Matrix.of ![![0, 1 / 2, 1 / 2], ![1 / 2, 1 / 2, 0], ![1 / 2, 0, 1 / 2]] := by rfl

/-- `(example42Vec, example42Mat)` is an irreducible Markov pair. -/
theorem example42_isMarkovPair : IsMarkovPair example42Vec example42Mat :=
  isMarkovPair_sym3 (by norm_num) (by norm_num) (by norm_num)

/-- `3`-dimensional linear representation `(λ, φ, γ)` of Example 4.2. -/
def example42Rep : TauCeti.LinearRepresentation Bool (Fin 3) ℝ where
  init := ![1 / 3, 1 / 3, 1 / 3]
  transition
    | false => Matrix.of ![![0, 0, 0], ![1 / 2, 0, 0], ![1 / 2, 0, 0]]
    | true => Matrix.of ![![0, 1 / 2, 1 / 2], ![0, 1 / 2, 0], ![0, 0, 1 / 2]]
  final := ![1, 1, 1]

/-- Initial vector of `example42Rep`. -/
@[simp]
theorem example42Rep_init : example42Rep.init = ![1 / 3, 1 / 3, 1 / 3] := by rfl

/-- Transition matrix for `false` in `example42Rep`. -/
@[simp]
theorem example42Rep_transition_false :
    example42Rep.transition false =
      Matrix.of ![![0, 0, 0], ![1 / 2, 0, 0], ![1 / 2, 0, 0]] := by rfl

/-- Transition matrix for `true` in `example42Rep`. -/
@[simp]
theorem example42Rep_transition_true :
    example42Rep.transition true =
      Matrix.of ![![0, 1 / 2, 1 / 2], ![0, 1 / 2, 0], ![0, 0, 1 / 2]] := by rfl

/-- Final vector of `example42Rep`. -/
@[simp]
theorem example42Rep_final : example42Rep.final = ![1, 1, 1] := by rfl

private lemma example42Rep_transition_apply (c : Bool) (i j : Fin 3) :
    example42Rep.transition c i j = if example32Map j = c then example42Mat i j else 0 := by
  cases c <;> fin_cases i <;> fin_cases j <;>
    simp [example42Rep, example32Map, example42Mat]

/-- The word function of `example42Rep` equals the `1`-block pushforward of
`markovWordFun example42Vec example42Mat` along `example32Map`. -/
theorem example42_wordFun :
    ∀ w : List Bool,
      example42Rep.eval w =
        ∑ u : Fin w.length → Fin 3,
          if List.ofFn (fun i ↦ example32Map (u i)) = w then
            markovWordFun example42Vec example42Mat (List.ofFn u)
          else 0 :=
  oneBlockBool_eval_eq example42Vec example42Mat example42_isMarkovPair
    example32Map example42Rep
    (fun j ↦ by fin_cases j <;> rfl) example42Rep_transition_apply
    (fun j ↦ by fin_cases j <;> rfl)

/-- Intertwining matrix `L` of size `3 × 2` in Example 4.2. -/
def example42Intertwiner : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 1], ![0, 1]]

/-- Definitional expansion of `example42Intertwiner`. -/
theorem example42Intertwiner_def :
    example42Intertwiner = Matrix.of ![![1, 0], ![0, 1], ![0, 1]] := by rfl

/-- Reduced `2`-dimensional linear representation `(λ', φ', γ')` of Example 4.2. -/
def example42ReducedRep : TauCeti.LinearRepresentation Bool (Fin 2) ℝ where
  init := ![1 / 3, 2 / 3]
  transition
    | false => Matrix.of ![![0, 0], ![1 / 2, 0]]
    | true => Matrix.of ![![0, 1], ![0, 1 / 2]]
  final := ![1, 1]

/-- Initial vector of `example42ReducedRep`. -/
@[simp]
theorem example42ReducedRep_init : example42ReducedRep.init = ![1 / 3, 2 / 3] := by rfl

/-- Transition matrix for `false` in `example42ReducedRep`. -/
@[simp]
theorem example42ReducedRep_transition_false :
    example42ReducedRep.transition false = Matrix.of ![![0, 0], ![1 / 2, 0]] := by rfl

/-- Transition matrix for `true` in `example42ReducedRep`. -/
@[simp]
theorem example42ReducedRep_transition_true :
    example42ReducedRep.transition true = Matrix.of ![![0, 1], ![0, 1 / 2]] := by rfl

/-- Final vector of `example42ReducedRep`. -/
@[simp]
theorem example42ReducedRep_final : example42ReducedRep.final = ![1, 1] := by rfl

/-- Intertwining relations `γ = L γ'`, `λ' = λ L`, and `φ(x) L = L φ'(x)` for Example 4.2. -/
theorem example42_intertwine :
    example42Rep.final = Matrix.mulVec example42Intertwiner example42ReducedRep.final ∧
    example42ReducedRep.init = Matrix.vecMul example42Rep.init example42Intertwiner ∧
    ∀ x : Bool, example42Rep.transition x * example42Intertwiner =
      example42Intertwiner * example42ReducedRep.transition x := by
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · ext i
    fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num [example42Rep, example42Intertwiner, example42ReducedRep]
  · ext j
    fin_cases j <;> simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;>
      norm_num [example42Rep, example42Intertwiner, example42ReducedRep]
  · cases x <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;>
      norm_num [example42Rep, example42Intertwiner, example42ReducedRep]

/-- `example42ReducedRep` is equivalent to `example42Rep`. -/
theorem example42_equivalent : EquivalentRep example42ReducedRep example42Rep :=
  equivalent_of_intertwine example42Intertwiner
    example42_intertwine.1 example42_intertwine.2.1 example42_intertwine.2.2

/-- `example42ReducedRep` is reduced. -/
theorem example42_isReduced : IsReducedRep example42ReducedRep := by
  refine ⟨span_eq_top_of_single_mem _ fun i ↦ ?_, span_eq_top_of_single_mem _ fun i ↦ ?_⟩
  · let S := Submodule.span ℝ (Set.range example42ReducedRep.evalVec)
    have hr0 : example42ReducedRep.evalVec [] ∈ S := Submodule.subset_span ⟨[], rfl⟩
    have hr1 : example42ReducedRep.evalVec [false] ∈ S := Submodule.subset_span ⟨[false], rfl⟩
    have hv0 : example42ReducedRep.evalVec [] = ![1 / 3, 2 / 3] := by
      ext j
      rw [TauCeti.LinearRepresentation.evalVec_nil]
      fin_cases j <;> norm_num [example42ReducedRep]
    have hv1 : example42ReducedRep.evalVec [false] = ![1 / 3, 0] := by
      ext j
      rw [show example42ReducedRep.evalVec [false] =
        Matrix.vecMul (example42ReducedRep.evalVec []) (example42ReducedRep.transition false) by
          simpa using evalVec_append_vecMul example42ReducedRep [] [false], hv0]
      fin_cases j <;> simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
        norm_num [example42ReducedRep]
    fin_cases i
    · change Pi.single (0 : Fin 2) (1 : ℝ) ∈ S
      rw [show Pi.single (0 : Fin 2) (1 : ℝ) = (3 : ℝ) • example42ReducedRep.evalVec [false] by
        rw [hv1]; ext j; fin_cases j <;> norm_num [Pi.single_apply]]
      exact S.smul_mem 3 hr1
    · change Pi.single (1 : Fin 2) (1 : ℝ) ∈ S
      rw [show Pi.single (1 : Fin 2) (1 : ℝ) = (3 / 2 : ℝ) •
        (example42ReducedRep.evalVec [] - example42ReducedRep.evalVec [false]) by
          rw [hv0, hv1]; ext j; fin_cases j <;> norm_num [Pi.single_apply]]
      exact S.smul_mem (3 / 2) (S.sub_mem hr0 hr1)
  · let S := Submodule.span ℝ (Set.range (colVec example42ReducedRep))
    have hc0 : colVec example42ReducedRep [] ∈ S := Submodule.subset_span ⟨[], rfl⟩
    have hc1 : colVec example42ReducedRep [false] ∈ S := Submodule.subset_span ⟨[false], rfl⟩
    have hv0 : colVec example42ReducedRep [] = ![1, 1] := by
      ext j
      rw [colVec_nil]
      fin_cases j <;> norm_num [example42ReducedRep]
    have hv1 : colVec example42ReducedRep [false] = ![0, 1 / 2] := by
      ext j
      rw [colVec_cons, hv0]
      fin_cases j <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        norm_num [example42ReducedRep]
    fin_cases i
    · change Pi.single (0 : Fin 2) (1 : ℝ) ∈ S
      rw [show Pi.single (0 : Fin 2) (1 : ℝ) =
        colVec example42ReducedRep [] - (2 : ℝ) • colVec example42ReducedRep [false] by
          rw [hv0, hv1]; ext j; fin_cases j <;> norm_num [Pi.single_apply]]
      exact S.sub_mem hc0 (S.smul_mem 2 hc1)
    · change Pi.single (1 : Fin 2) (1 : ℝ) ∈ S
      rw [show Pi.single (1 : Fin 2) (1 : ℝ) = (2 : ℝ) • colVec example42ReducedRep [false] by
        rw [hv1]; ext j; fin_cases j <;> norm_num [Pi.single_apply]]
      exact S.smul_mem 2 hc1

end Example42

/-! ### 4. Example 4.3 (lines 539–568) -/

section Example43

/-- Parametric `5`-dimensional non-negative linear representation `(λ, φ, γ)` of Example 4.3,
with `σ = 2 + r + s * (r + q)`. -/
def example43Rep (p q r s : ℝ) : TauCeti.LinearRepresentation Bool (Fin 5) ℝ where
  init :=
    let σ := 2 + r + s * (r + q)
    ![1 / σ, p / σ, r / σ, q / σ, (s * (r + q)) / σ]
  transition
    | false => Matrix.of
      ![![0, p, 0, 0, 0], ![0, 0, r, 0, 0], ![r, 0, 0, 0, 0], ![0, 0, r, 0, 0], ![r, 0, 0, 0, 0]]
    | true => Matrix.of
      ![![0, 0, 0, q, 0], ![s, 0, 0, 0, 0], ![0, 0, 0, 0, s], ![0, 0, 0, 0, s], ![s, 0, 0, 0, 0]]
  final := ![1, 1, 1, 1, 1]

/-- Definitional expansion of `example43Rep`. -/
theorem example43Rep_def (p q r s : ℝ) :
    example43Rep p q r s =
      { init :=
          let σ := 2 + r + s * (r + q)
          ![1 / σ, p / σ, r / σ, q / σ, (s * (r + q)) / σ]
        transition := fun x ↦ match x with
          | false => Matrix.of
            ![![0, p, 0, 0, 0], ![0, 0, r, 0, 0], ![r, 0, 0, 0, 0],
              ![0, 0, r, 0, 0], ![r, 0, 0, 0, 0]]
          | true => Matrix.of
            ![![0, 0, 0, q, 0], ![s, 0, 0, 0, 0], ![0, 0, 0, 0, s],
              ![0, 0, 0, 0, s], ![s, 0, 0, 0, 0]]
        final := ![1, 1, 1, 1, 1] } := by rfl

/-- Equivalent `4`-dimensional linear representation `(λ', φ', γ')` of Example 4.3 obtained by
quotienting out the right kernel `ℝ (e₁ + e₂ - e₃ - e₄)`. -/
def example43ReducedRep (p q r s : ℝ) : TauCeti.LinearRepresentation Bool (Fin 4) ℝ where
  init :=
    let σ := 2 + r + s * (r + q)
    ![1 / σ, (p + s * (r + q)) / σ, (r + s * (r + q)) / σ, (q - s * (r + q)) / σ]
  transition
    | false => Matrix.of ![![0, p, 0, 0], ![0, 0, r, 0], ![r, 0, 0, 0], ![0, 0, r, 0]]
    | true => Matrix.of ![![0, 0, 0, q], ![s, 0, 0, 0], ![0, s, s, -s], ![0, s, s, -s]]
  final := ![1, 1, 1, 1]

/-- Definitional expansion of `example43ReducedRep`. -/
theorem example43ReducedRep_def (p q r s : ℝ) :
    example43ReducedRep p q r s =
      { init :=
          let σ := 2 + r + s * (r + q)
          ![1 / σ, (p + s * (r + q)) / σ, (r + s * (r + q)) / σ, (q - s * (r + q)) / σ]
        transition := fun x ↦ match x with
          | false => Matrix.of ![![0, p, 0, 0], ![0, 0, r, 0], ![r, 0, 0, 0], ![0, 0, r, 0]]
          | true => Matrix.of ![![0, 0, 0, q], ![s, 0, 0, 0], ![0, s, s, -s], ![0, s, s, -s]]
        final := ![1, 1, 1, 1] } := by rfl

/-- `1`-dimensional Bernoulli linear representation when `p = r` in Example 4.3. -/
def example43BernoulliRep (p q : ℝ) : TauCeti.LinearRepresentation Bool (Fin 1) ℝ where
  init := ![1]
  transition x := Matrix.of ![![if x then q else p]]
  final := ![1]

/-- Initial vector of `example43BernoulliRep`. -/
@[simp]
theorem example43BernoulliRep_init (p q : ℝ) : (example43BernoulliRep p q).init = ![1] := by rfl

/-- Transition matrix of `example43BernoulliRep`. -/
@[simp]
theorem example43BernoulliRep_transition (p q : ℝ) (x : Bool) :
    (example43BernoulliRep p q).transition x = Matrix.of ![![if x then q else p]] := by rfl

/-- Final vector of `example43BernoulliRep`. -/
@[simp]
theorem example43BernoulliRep_final (p q : ℝ) : (example43BernoulliRep p q).final = ![1] := by rfl

private def example43Intertwiner : Matrix (Fin 5) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 1, 1, -1]]

/-- `example43Rep p q r s` is non-negative for all `p, q, r, s > 0`. -/
theorem example43_isNonneg {p q r s : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    IsNonnegRep (example43Rep p q r s) := by
  have hσ : 0 < 2 + r + s * (r + q) := by positivity
  refine ⟨fun i ↦ ?_, fun x i j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · change 0 ≤ 1 / (2 + r + s * (r + q)); positivity
    · change 0 ≤ p / (2 + r + s * (r + q)); positivity
    · change 0 ≤ r / (2 + r + s * (r + q)); positivity
    · change 0 ≤ q / (2 + r + s * (r + q)); positivity
    · change 0 ≤ (s * (r + q)) / (2 + r + s * (r + q)); positivity
  · cases x <;> fin_cases i <;> fin_cases j <;>
      simp [example43Rep, hp.le, hq.le, hr.le, hs.le]
  · fin_cases j <;> norm_num [example43Rep]

/-- `example43ReducedRep p q r s` is equivalent to `example43Rep p q r s`. -/
theorem example43_equivalent (p q r s : ℝ) :
    EquivalentRep (example43ReducedRep p q r s) (example43Rep p q r s) := by
  refine equivalent_of_intertwine example43Intertwiner ?_ ?_ fun x ↦ ?_
  · ext i
    fin_cases i <;> simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      norm_num [example43Rep, example43ReducedRep, example43Intertwiner]
  · ext j
    fin_cases j
    all_goals
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_five,
        example43Rep, example43ReducedRep, example43Intertwiner]
    all_goals ring
  · cases x <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_five,
        example43Rep, example43ReducedRep, example43Intertwiner]

/-- When `q < s * (r + q)` (and `0 < q, r, s`), `example43ReducedRep p q r s` is not non-negative
(both `λ'_3 < 0` and `φ'(true)_{2, 3} = -s < 0`). -/
theorem example43_not_isNonneg {p q r s : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (hqs : q < s * (r + q)) :
    ¬ IsNonnegRep (example43ReducedRep p q r s) := by
  intro hnn
  have hlam3 := hnn.1 3
  dsimp [example43ReducedRep] at hlam3
  have hσ : 0 < 2 + r + s * (r + q) := by positivity
  have hnum : (q - s * (r + q)) / (2 + r + s * (r + q)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) hσ
  linarith

/-- Concrete witness `(p, q, r, s) = (3/4, 1/4, 1/3, 2/3)` where `example43Rep` is non-negative
while its reduced equivalent representation `example43ReducedRep` is not non-negative. -/
theorem example43_witness_not_nonneg :
    IsNonnegRep (example43Rep (3 / 4) (1 / 4) (1 / 3) (2 / 3)) ∧
    ¬ IsNonnegRep (example43ReducedRep (3 / 4) (1 / 4) (1 / 3) (2 / 3)) :=
  ⟨example43_isNonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    example43_not_isNonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- When `p ≠ r` (and `0 < p, q, r, s`, `p + q = 1`, `r + s = 1`), `example43ReducedRep p q r s`
is reduced. -/
theorem example43_isReduced_of_ne {p q r s : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hpq : p + q = 1) (hrs : r + s = 1) (hpr : p ≠ r) :
    IsReducedRep (example43ReducedRep p q r s) := by
  obtain rfl : q = 1 - p := by linarith
  obtain rfl : s = 1 - r := by linarith
  let rep' := example43ReducedRep p (1 - p) r (1 - r)
  have hσ_ne : 2 + r + (1 - r) * (r + (1 - p)) ≠ 0 := by
    have hpos : 0 < r + (1 - p) := by linarith
    positivity
  have hpr_ne : p - r ≠ 0 := sub_ne_zero.mpr hpr
  refine ⟨span_eq_top_of_single_mem _ fun i ↦ ?_, span_eq_top_of_single_mem _ fun i ↦ ?_⟩
  · let S := Submodule.span ℝ (Set.range rep'.evalVec)
    let σ := 2 + r + (1 - r) * (r + (1 - p))
    let v0 : Fin 4 → ℝ := σ • rep'.evalVec []
    have hv0_mem : v0 ∈ S := S.smul_mem σ (Submodule.subset_span ⟨[], rfl⟩)
    have hv0_eq :
        v0 = ![1, p + (1 - r) * (r + (1 - p)), r + (1 - r) * (r + (1 - p)),
          1 - p - (1 - r) * (r + (1 - p))] := by
      ext j
      rw [show v0 = σ • rep'.evalVec [] from rfl, TauCeti.LinearRepresentation.evalVec_nil]
      fin_cases j <;> simp [rep', example43ReducedRep, σ] <;> field_simp
    let va := Matrix.vecMul v0 (rep'.transition false)
    have hva_mem : va ∈ S := rowSpan_vecMul_mem rep' false hv0_mem
    have hva_eq : va = ![r * (p * r - p - r ^ 2 + r + 1), p, r, 0] := by
      ext j
      dsimp only [va]
      rw [hv0_eq]
      fin_cases j <;>
        simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, rep', example43ReducedRep] <;> ring
    let vaa := Matrix.vecMul va (rep'.transition false)
    have hvaa_mem : vaa ∈ S := rowSpan_vecMul_mem rep' false hva_mem
    have hvaa_eq : vaa = ![r ^ 2, p * r * (p * r - p - r ^ 2 + r + 1), p * r, 0] := by
      ext j
      dsimp only [vaa]
      rw [hva_eq]
      fin_cases j <;>
        simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, rep', example43ReducedRep] <;> ring
    let u1 : Fin 4 → ℝ := ![r * (1 - p + p * r), p * (1 + r - r ^ 2), 0, 0]
    have hu1_mem : u1 ∈ S := by
      have hcomb : p • va - vaa = (p - r) • u1 := by
        rw [hva_eq, hvaa_eq]
        ext j
        fin_cases j <;> simp [u1] <;> ring
      rw [show u1 = (p - r)⁻¹ • (p • va - vaa) by
        rw [hcomb, smul_smul, inv_mul_cancel₀ hpr_ne, one_smul]]
      exact S.smul_mem _ (S.sub_mem (S.smul_mem p hva_mem) hvaa_mem)
    let u2 : Fin 4 → ℝ := ![r * (2 - p + p * r - r ^ 2), p + r ^ 2 - 1, r ^ 2, -r ^ 2]
    have hu2_mem : u2 ∈ S := by
      have hcomb : r • v0 - (r + (1 - p)) • va = (p - r) • u2 := by
        rw [hv0_eq, hva_eq]
        ext j
        fin_cases j <;> simp [u2] <;> ring
      rw [show u2 = (p - r)⁻¹ • (r • v0 - (r + (1 - p)) • va) by
        rw [hcomb, smul_smul, inv_mul_cancel₀ hpr_ne, one_smul]]
      exact S.smul_mem _ (S.sub_mem (S.smul_mem r hv0_mem) (S.smul_mem (r + (1 - p)) hva_mem))
    let u1b := Matrix.vecMul u1 (rep'.transition true)
    have hu1b_mem : u1b ∈ S := rowSpan_vecMul_mem rep' true hu1_mem
    have hu1b_eq :
        u1b = ![p * (1 - r) * (1 + r - r ^ 2), 0, 0, (1 - p) * r * (1 - p + p * r)] := by
      ext j
      dsimp only [u1b]
      fin_cases j <;>
        simp [u1, Matrix.vecMul, dotProduct, Fin.sum_univ_four, rep', example43ReducedRep] <;>
        ring
    let u2b := Matrix.vecMul u2 (rep'.transition true)
    have hu2b_mem : u2b ∈ S := rowSpan_vecMul_mem rep' true hu2_mem
    have hu2b_eq :
        u2b = ![(1 - r) * (p + r ^ 2 - 1), 0, 0, (1 - p) * r * (2 - p + p * r - r ^ 2)] := by
      ext j
      dsimp only [u2b]
      fin_cases j <;>
        simp [u2, Matrix.vecMul, dotProduct, Fin.sum_univ_four, rep', example43ReducedRep] <;>
        ring
    let D : ℝ := u1b 0 * u2b 3 - u1b 3 * u2b 0
    have hD_eq :
        D = r * (1 - p) * (1 - r) ^ 2 *
          (r * (1 - p ^ 2 * (1 - r)) + p * r * (3 + r * (1 - r)) + 1) := by
      dsimp only [D]
      rw [hu1b_eq, hu2b_eq]
      simp
      ring
    have hD_pos : 0 < D := by
      have hp_lt : p < 1 := by linarith
      have hr_lt : r < 1 := by linarith
      have hp2_lt : p ^ 2 < 1 := by nlinarith
      have hp2 : p ^ 2 * (1 - r) < 1 := by nlinarith
      have h1 : 0 < r * (1 - p ^ 2 * (1 - r)) := mul_pos hr (by linarith)
      have h2 : 0 < p * r * (3 + r * (1 - r)) := mul_pos (mul_pos hp hr) (by nlinarith)
      have hfac : 0 < r * (1 - p ^ 2 * (1 - r)) + p * r * (3 + r * (1 - r)) + 1 := by linarith
      rw [hD_eq]
      positivity
    have he0_mem : Pi.single (0 : Fin 4) (1 : ℝ) ∈ S := by
      have hcomb : u2b 3 • u1b - u1b 3 • u2b = D • Pi.single (0 : Fin 4) (1 : ℝ) := by
        dsimp only [D]
        rw [hu1b_eq, hu2b_eq]
        ext j
        fin_cases j <;> simp <;> ring
      rw [show Pi.single (0 : Fin 4) (1 : ℝ) = D⁻¹ • (u2b 3 • u1b - u1b 3 • u2b) by
        rw [hcomb, smul_smul, inv_mul_cancel₀ (ne_of_gt hD_pos), one_smul]]
      exact S.smul_mem _ (S.sub_mem (S.smul_mem _ hu1b_mem) (S.smul_mem _ hu2b_mem))
    have he3_mem : Pi.single (3 : Fin 4) (1 : ℝ) ∈ S := by
      have hcomb : u1b 0 • u2b - u2b 0 • u1b = D • Pi.single (3 : Fin 4) (1 : ℝ) := by
        dsimp only [D]
        rw [hu1b_eq, hu2b_eq]
        ext j
        fin_cases j <;> simp <;> ring
      rw [show Pi.single (3 : Fin 4) (1 : ℝ) = D⁻¹ • (u1b 0 • u2b - u2b 0 • u1b) by
        rw [hcomb, smul_smul, inv_mul_cancel₀ (ne_of_gt hD_pos), one_smul]]
      exact S.smul_mem _ (S.sub_mem (S.smul_mem _ hu2b_mem) (S.smul_mem _ hu1b_mem))
    have he1_mem : Pi.single (1 : Fin 4) (1 : ℝ) ∈ S := by
      have h1r : 0 < 1 + r - r ^ 2 := by nlinarith [mul_pos hr hs]
      have hden_pos : 0 < p * (1 + r - r ^ 2) := mul_pos hp h1r
      have hcomb : u1 - (r * (1 - p + p * r)) • Pi.single (0 : Fin 4) (1 : ℝ) =
          (p * (1 + r - r ^ 2)) • Pi.single (1 : Fin 4) (1 : ℝ) := by
        ext j
        fin_cases j <;> simp [u1]
      rw [show Pi.single (1 : Fin 4) (1 : ℝ) =
        (p * (1 + r - r ^ 2))⁻¹ •
          (u1 - (r * (1 - p + p * r)) • Pi.single (0 : Fin 4) (1 : ℝ)) by
          rw [hcomb, smul_smul, inv_mul_cancel₀ (ne_of_gt hden_pos), one_smul]]
      exact S.smul_mem _ (S.sub_mem hu1_mem (S.smul_mem _ he0_mem))
    have he2_mem : Pi.single (2 : Fin 4) (1 : ℝ) ∈ S := by
      have hcomb :
          va - (r * (p * r - p - r ^ 2 + r + 1)) • Pi.single (0 : Fin 4) (1 : ℝ) -
            p • Pi.single (1 : Fin 4) (1 : ℝ) = r • Pi.single (2 : Fin 4) (1 : ℝ) := by
        rw [hva_eq]
        ext j
        simp_rw [Pi.sub_apply, Pi.smul_apply]
        fin_cases j <;> simp
      rw [show Pi.single (2 : Fin 4) (1 : ℝ) =
        r⁻¹ • (va - (r * (p * r - p - r ^ 2 + r + 1)) • Pi.single (0 : Fin 4) (1 : ℝ) -
          p • Pi.single (1 : Fin 4) (1 : ℝ)) by
          rw [hcomb, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]]
      exact S.smul_mem _ (S.sub_mem (S.sub_mem hva_mem (S.smul_mem _ he0_mem))
        (S.smul_mem _ he1_mem))
    fin_cases i
    · exact he0_mem
    · exact he1_mem
    · exact he2_mem
    · exact he3_mem
  · let S := Submodule.span ℝ (Set.range (colVec rep'))
    have hc0 : colVec rep' [] ∈ S := Submodule.subset_span ⟨[], rfl⟩
    have hca : colVec rep' [false] ∈ S := Submodule.subset_span ⟨[false], rfl⟩
    have hcaa : colVec rep' [false, false] ∈ S := Submodule.subset_span ⟨[false, false], rfl⟩
    have hcba : colVec rep' [true, false] ∈ S := Submodule.subset_span ⟨[true, false], rfl⟩
    have hv0 : colVec rep' [] = ![1, 1, 1, 1] := by
      ext j
      rw [colVec_nil]
      fin_cases j <;> norm_num [rep', example43ReducedRep]
    have hva : colVec rep' [false] = ![p, r, r, r] := by
      ext j
      rw [colVec_cons, hv0]
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, rep',
        example43ReducedRep]
    have hvaa : colVec rep' [false, false] = ![p * r, r ^ 2, p * r, r ^ 2] := by
      ext j
      rw [colVec_cons, hva]
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, rep',
        example43ReducedRep] <;> ring
    have hvba : colVec rep' [true, false] =
        ![(1 - p) * r, p * (1 - r), r * (1 - r), r * (1 - r)] := by
      ext j
      rw [colVec_cons, hva]
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, rep',
        example43ReducedRep] <;> ring
    have hdiff0 : colVec rep' [] - colVec rep' [false] = ![1 - p, 1 - r, 1 - r, 1 - r] := by
      rw [hv0, hva]
      ext j
      fin_cases j <;> simp
    have he1_mem : Pi.single (1 : Fin 4) (1 : ℝ) ∈ S := by
      have he1_vec : colVec rep' [true, false] -
          r • (colVec rep' [] - colVec rep' [false]) =
          ((p - r) * (1 - r)) • Pi.single (1 : Fin 4) (1 : ℝ) := by
        rw [hvba, hdiff0]
        ext j
        fin_cases j <;> simp <;> ring
      rw [show Pi.single (1 : Fin 4) (1 : ℝ) = ((p - r) * (1 - r))⁻¹ •
        (colVec rep' [true, false] - r • (colVec rep' [] - colVec rep' [false])) by
          rw [he1_vec, smul_smul, inv_mul_cancel₀ (mul_ne_zero hpr_ne (ne_of_gt hs)), one_smul]]
      exact S.smul_mem _ (S.sub_mem hcba (S.smul_mem r (S.sub_mem hc0 hca)))
    have he2_mem : Pi.single (2 : Fin 4) (1 : ℝ) ∈ S := by
      have he2_vec : colVec rep' [false, false] - r • colVec rep' [false] =
          ((p - r) * r) • Pi.single (2 : Fin 4) (1 : ℝ) := by
        rw [hvaa, hva]
        ext j
        fin_cases j <;> simp <;> ring
      rw [show Pi.single (2 : Fin 4) (1 : ℝ) = ((p - r) * r)⁻¹ •
        (colVec rep' [false, false] - r • colVec rep' [false]) by
          rw [he2_vec, smul_smul, inv_mul_cancel₀ (mul_ne_zero hpr_ne (ne_of_gt hr)), one_smul]]
      exact S.smul_mem _ (S.sub_mem hcaa (S.smul_mem r hca))
    let wqs : Fin 4 → ℝ := (colVec rep' [] - colVec rep' [false]) -
      (1 - r) • Pi.single (1 : Fin 4) (1 : ℝ) - (1 - r) • Pi.single (2 : Fin 4) (1 : ℝ)
    let wpr : Fin 4 → ℝ := colVec rep' [false] -
      r • Pi.single (1 : Fin 4) (1 : ℝ) - r • Pi.single (2 : Fin 4) (1 : ℝ)
    have he0_mem : Pi.single (0 : Fin 4) (1 : ℝ) ∈ S := by
      have he0_vec : r • wqs - (1 - r) • wpr = (r - p) • Pi.single (0 : Fin 4) (1 : ℝ) := by
        have hwqs : wqs = ![1 - p, 0, 0, 1 - r] := by
          dsimp only [wqs]
          rw [hdiff0]
          ext j
          simp_rw [Pi.sub_apply, Pi.smul_apply]
          fin_cases j <;> simp
        have hwpr : wpr = ![p, 0, 0, r] := by
          dsimp only [wpr]
          rw [hva]
          ext j
          simp_rw [Pi.sub_apply, Pi.smul_apply]
          fin_cases j <;> simp
        rw [hwqs, hwpr]
        ext j
        fin_cases j <;> simp <;> ring
      rw [show Pi.single (0 : Fin 4) (1 : ℝ) = (r - p)⁻¹ • (r • wqs - (1 - r) • wpr) by
        rw [he0_vec, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hpr)), one_smul]]
      exact S.smul_mem _ (S.sub_mem
        (S.smul_mem r (S.sub_mem (S.sub_mem (S.sub_mem hc0 hca) (S.smul_mem (1 - r) he1_mem))
          (S.smul_mem (1 - r) he2_mem)))
        (S.smul_mem (1 - r) (S.sub_mem (S.sub_mem hca (S.smul_mem r he1_mem))
          (S.smul_mem r he2_mem))))
    fin_cases i
    · exact he0_mem
    · exact he1_mem
    · exact he2_mem
    · change Pi.single (3 : Fin 4) (1 : ℝ) ∈ S
      rw [show Pi.single (3 : Fin 4) (1 : ℝ) = colVec rep' [] - Pi.single (0 : Fin 4) (1 : ℝ) -
        Pi.single (1 : Fin 4) (1 : ℝ) - Pi.single (2 : Fin 4) (1 : ℝ) by
          rw [hv0]
          ext j
          simp_rw [Pi.sub_apply]
          fin_cases j <;> simp]
      exact S.sub_mem (S.sub_mem (S.sub_mem hc0 he0_mem) he1_mem) he2_mem

/-- When `p = r` (and `0 < p, q, r, s`, `p + q = 1`, `r + s = 1`), the word function of
`example43Rep p q r s` is multiplicative (`eval (u ++ v) = eval u * eval v` and `eval [] = 1`),
admits a `1`-dimensional reduced equivalent representation, and realizes a Bernoulli measure on
`⊤ : Subshift Bool ℤ`. -/
theorem example43_bernoulli_of_eq {p q r s : ℝ}
    (hp : 0 < p) (hq : 0 < q) (_hr : 0 < r) (_hs : 0 < s)
    (hpq : p + q = 1) (hrs : r + s = 1) (hpr : p = r) :
    (example43Rep p q r s).eval [] = 1 ∧
    (∀ u v : List Bool, (example43Rep p q r s).eval (u ++ v) =
      (example43Rep p q r s).eval u * (example43Rep p q r s).eval v) ∧
    (∃ rep₁ : TauCeti.LinearRepresentation Bool (Fin 1) ℝ,
      IsReducedRep rep₁ ∧ EquivalentRep rep₁ (example43Rep p q r s)) ∧
    (∃ μ : Measure (⊤ : Subshift Bool ℤ),
      IsBernoulliMeasure (μ.map Subtype.val) ∧
      ∀ w : List Bool, (example43Rep p q r s).eval w = wordMeasure μ w) := by
  subst r
  have hqs : s = q := by linarith
  subst s
  obtain rfl : q = 1 - p := by linarith
  let rep' := example43ReducedRep p (1 - p) p (1 - p)
  have hσ_ne : 2 + p + (1 - p) * (p + (1 - p)) ≠ 0 := by
    have : 2 + p + (1 - p) * (p + (1 - p)) = 3 := by ring
    linarith
  have hlam'_eq : rep'.init = ![1 / 3, 1 / 3, 1 / 3, 0] := by
    ext j
    fin_cases j <;> simp [rep', example43ReducedRep] <;> field_simp <;> ring
  have heigen : ∀ x : Bool,
      Matrix.vecMul rep'.init (rep'.transition x) = (if x then 1 - p else p) • rep'.init := by
    intro x
    rw [hlam'_eq]
    cases x <;> ext j <;> fin_cases j <;>
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, rep', example43ReducedRep] <;> ring
  have hrow_prod : ∀ w : List Bool,
      rep'.evalVec w = (w.map (fun x ↦ if x then 1 - p else p)).prod • rep'.init := by
    intro w
    induction w using List.reverseRecOn with
    | nil => rw [TauCeti.LinearRepresentation.evalVec_nil]; simp
    | append_singleton w x ih =>
      rw [evalVec_append_vecMul, TauCeti.LinearRepresentation.matrixWord_singleton, ih,
        Matrix.smul_vecMul, heigen x, smul_smul, List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton, mul_comm]
  have hdot_gam : dotProduct rep'.init rep'.final = 1 := by
    rw [hlam'_eq]
    simp [dotProduct, Fin.sum_univ_four, rep', example43ReducedRep]
    norm_num
  have hword_formula : ∀ w : List Bool,
      (example43Rep p (1 - p) p (1 - p)).eval w =
        (w.map (fun x ↦ if x then 1 - p else p)).prod := by
    intro w
    rw [← congrFun (example43_equivalent p (1 - p) p (1 - p)) w,
      TauCeti.LinearRepresentation.eval_def, hrow_prod w, smul_dotProduct, hdot_gam,
      smul_eq_mul, mul_one]
  refine ⟨by rw [hword_formula]; simp,
    fun u v ↦ by simp only [hword_formula, List.map_append, List.prod_append],
    ⟨example43BernoulliRep p (1 - p), ?_, ?_⟩, ?_⟩
  · refine ⟨span_eq_top_of_single_mem _ fun i ↦ ?_, span_eq_top_of_single_mem _ fun i ↦ ?_⟩
    · fin_cases i
      change Pi.single (0 : Fin 1) (1 : ℝ) ∈
        Submodule.span ℝ (Set.range (example43BernoulliRep p (1 - p)).evalVec)
      rw [show Pi.single (0 : Fin 1) (1 : ℝ) = (example43BernoulliRep p (1 - p)).evalVec [] by
        ext j; fin_cases j; rw [TauCeti.LinearRepresentation.evalVec_nil]
        norm_num [example43BernoulliRep, Pi.single_apply]]
      exact Submodule.subset_span ⟨[], rfl⟩
    · fin_cases i
      change Pi.single (0 : Fin 1) (1 : ℝ) ∈
        Submodule.span ℝ (Set.range (colVec (example43BernoulliRep p (1 - p))))
      rw [show Pi.single (0 : Fin 1) (1 : ℝ) = colVec (example43BernoulliRep p (1 - p)) [] by
        ext j; fin_cases j; rw [colVec_nil]
        norm_num [example43BernoulliRep, Pi.single_apply]]
      exact Submodule.subset_span ⟨[], rfl⟩
  · ext w
    rw [hword_formula]
    induction w with
    | nil =>
      rw [TauCeti.LinearRepresentation.eval_def, TauCeti.LinearRepresentation.evalVec_nil]
      simp [dotProduct, example43BernoulliRep]
    | cons x w ih =>
      rw [eval_eq_dotProduct_colVec] at ih ⊢
      rw [colVec_cons]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue,
        example43BernoulliRep_init, example43BernoulliRep_transition,
        Matrix.of_apply, Matrix.cons_val_fin_one, one_mul] at ih ⊢
      rw [ih, List.map_cons, List.prod_cons]
  · let π : List Bool → ℝ := fun w ↦ (w.map (fun x ↦ if x then 1 - p else p)).prod
    have hπ : WordMeasureConditions π :=
      { nonneg := fun w ↦ List.prod_nonneg fun r hr ↦ by
          rcases List.mem_map.mp hr with ⟨b, _, rfl⟩
          split_ifs <;> linarith
        nil := rfl
        sum_append := fun w ↦ by
          simp only [π, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
            Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
          ring
        sum_prepend := fun w ↦ by
          simp only [π, List.map_cons, List.prod_cons, Fintype.sum_bool, ↓reduceIte,
            Bool.false_eq_true]
          ring }
    obtain ⟨μ₀, ⟨hμ₀_inv, hμ₀_cyl⟩, _⟩ := exists_unique_shiftInvariantMeasure_full hπ
    let toTop : (ℤ → Bool) → (⊤ : Subshift Bool ℤ) := fun x ↦ ⟨x, trivial⟩
    have htoTop_cont : Continuous toTop := continuous_id.subtype_mk _
    let μ : Measure (⊤ : Subshift Bool ℤ) := μ₀.map toTop
    have hmap_val : μ.map Subtype.val = μ₀ := by
      rw [Measure.map_map continuous_subtype_val.measurable htoTop_cont.measurable]
      exact Measure.map_id
    refine ⟨μ, ⟨hmap_val.symm ▸ hμ₀_inv, fun u v ↦ ?_⟩, fun w ↦ ?_⟩
    · rw [hmap_val, hμ₀_cyl (u ++ v), hμ₀_cyl u, hμ₀_cyl v]
      simp [π]
    · rw [hword_formula w, wordMeasure_def, measureReal_def,
        Measure.map_apply htoTop_cont.measurable (measurableSet_subshiftCylinder ⊤ w),
        ← measureReal_def]
      change π w = μ₀.real (fullCylinder w)
      exact (hμ₀_cyl w).symm

end Example43

end Papers.arxiv_2604_11212
