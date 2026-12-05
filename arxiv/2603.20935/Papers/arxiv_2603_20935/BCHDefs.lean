module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Periodic
   solutions of nonlinear control systems with switching: a Lie-algebraic and contraction
   approach", arXiv:2603.20935 (v3), https://arxiv.org/abs/2603.20935, DOI:
   https://doi.org/10.1109/LCSYS.2026.3712781. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20935.Defs
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.VectorField

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Data.List.OfFn

/-!
# Baker-Campbell-Hausdorff-Dynkin Series and Vector Field Brackets

Lie-algebraic and vector-field BCHD definitions and regularity API for `arXiv:2603.20935v3`
(`BCHD_periodic_preprint_revised.tex`):
* `iteratedLieBracketRight`, `dynkinWordList`, `dynkinTermCoeff`, `dynkinCompositions`,
  `bchDynkinHomog`, `bchDynkinTrunc`, `bchMultiStepLie`: algebraic Dynkin BCHD (`\eqref{Dynkin}`).
* `vectorFieldBracket_apply`, `vectorFieldBracket_euclidean_eq`, `vfIteratedBracketRight`,
  `contDiffOn_vfIteratedBracketRight`, `analyticOnNhd_vfIteratedBracketRight`: vector-field Lie
  brackets (`L157-161`) and `C^r` / `C^ω` regularity on open sets.
* `vfBchDynkinHomog`, `bchStepVF`, `bchMultiStepVF`, `bchSwitchedVF`, `repairedFGeneralOrder3`,
  `printedFGeneralOrder3`: BCHD vector-field truncations (`\eqref{F2}`, `\eqref{Fk}`), repaired
  order-`τ^3` switching expansion, and `\eqref{F_general}` (`L198-206`).

## Formalization notes
* `\eqref{F_general}` (`L198-206`) double-counts `1 ≤ i < j ≤ N` `[f_j, [f_i, f_j]]` and omits
  `(τ^3 / 12) ∑_{i < j < k} α_i α_j α_k ([f_i, [f_j, f_k]] + [f_j, [f_i, f_k]])`.
-/

public section

open Filter Set
open scoped ContDiff Matrix

namespace Papers.arxiv_2603_20935

/-! ### 1. Algebraic Iterated Brackets and Computable Dynkin Series -/

section DynkinAlgebra

/-- Right-nested iterated Lie bracket `[x₁, [x₂, ... [x_{k-1}, x_k]...]]` (`L167-173`). -/
def iteratedLieBracketRight {L : Type*} [LieRing L] : List L → L
  | [] => 0 | [x] => x | x :: y :: rest => ⁅x, iteratedLieBracketRight (y :: rest)⁆
/-- Definitional expansion of `iteratedLieBracketRight`. -/
theorem iteratedLieBracketRight_def {L : Type*} [LieRing L] (xs : List L) :
    iteratedLieBracketRight xs = match xs with
      | [] => 0 | [x] => x | x :: y :: rest => ⁅x, iteratedLieBracketRight (y :: rest)⁆ := by
  cases xs with | nil => rfl | cons _ rest => cases rest <;> rfl
@[simp] theorem iteratedLieBracketRight_nil {L : Type*} [LieRing L] :
    iteratedLieBracketRight ([] : List L) = 0 := by rfl
@[simp] theorem iteratedLieBracketRight_singleton {L : Type*} [LieRing L] (x : L) :
    iteratedLieBracketRight [x] = x := by rfl
@[simp] theorem iteratedLieBracketRight_cons_cons {L : Type*} [LieRing L]
    (x y : L) (rest : List L) :
    iteratedLieBracketRight (x :: y :: rest) =
      ⁅x, iteratedLieBracketRight (y :: rest)⁆ := by rfl
/-- Cons step for `iteratedLieBracketRight` with nonempty tail. -/
theorem iteratedLieBracketRight_cons_of_ne_nil {L : Type*} [LieRing L]
    (x : L) {rest : List L} (hrest : rest ≠ []) :
    iteratedLieBracketRight (x :: rest) = ⁅x, iteratedLieBracketRight rest⁆ := by
  cases rest with | nil => exact absurd rfl hrest | cons _ _ => rfl
/-- Lie algebra homomorphisms commute with `iteratedLieBracketRight`. -/
theorem map_iteratedLieBracketRight {R L₁ L₂ : Type*} [CommRing R]
    [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] (φ : L₁ →ₗ⁅R⁆ L₂) :
    ∀ xs : List L₁, φ (iteratedLieBracketRight xs) = iteratedLieBracketRight (xs.map φ)
  | [] => by simp
  | [x] => by simp
  | x :: y :: rest => by
    rw [iteratedLieBracketRight_cons_cons, LieHom.map_lie,
      map_iteratedLieBracketRight φ (y :: rest)]
    simp only [List.map_cons, iteratedLieBracketRight_cons_cons]

/-- Word `[X^{r₁}, Y^{s₁}, ..., X^{r_n}, Y^{s_n}]` attached to `rs` in `\eqref{Dynkin}`. -/
def dynkinWordList {L : Type*} (X Y : L) (rs : List (ℕ × ℕ)) : List L :=
  rs.flatMap fun p ↦ List.replicate p.1 X ++ List.replicate p.2 Y
/-- Definitional expansion of `dynkinWordList`. -/
theorem dynkinWordList_def {L : Type*} (X Y : L) (rs : List (ℕ × ℕ)) :
    dynkinWordList X Y rs = rs.flatMap fun p ↦ List.replicate p.1 X ++ List.replicate p.2 Y := by
  rfl
@[simp] theorem dynkinWordList_nil {L : Type*} (X Y : L) : dynkinWordList X Y [] = [] := by rfl
@[simp] theorem dynkinWordList_cons {L : Type*} (X Y : L) (p : ℕ × ℕ) (rs : List (ℕ × ℕ)) :
    dynkinWordList X Y (p :: rs) =
      List.replicate p.1 X ++ List.replicate p.2 Y ++ dynkinWordList X Y rs := by
  simp [dynkinWordList, List.append_assoc]
/-- Length of `dynkinWordList X Y rs` equals `∑ (r_j + s_j)`. -/
theorem dynkinWordList_length {L : Type*} (X Y : L) (rs : List (ℕ × ℕ)) :
    (dynkinWordList X Y rs).length = (rs.map fun p ↦ p.1 + p.2).sum := by
  induction rs with | nil => simp | cons _ _ ih => simp [dynkinWordList_cons, ih, Nat.add_assoc]
/-- Every entry of `dynkinWordList X Y rs` is either `X` or `Y`. -/
theorem mem_dynkinWordList {L : Type*} {X Y z : L} {rs : List (ℕ × ℕ)}
    (hz : z ∈ dynkinWordList X Y rs) : z = X ∨ z = Y := by
  simp only [dynkinWordList_def, List.mem_flatMap, List.mem_append, List.mem_replicate] at hz
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := hz; exacts [Or.inl rfl, Or.inr rfl]
/-- Mapping a function across `dynkinWordList` maps the two generators. -/
theorem map_dynkinWordList {L₁ L₂ : Type*} (f : L₁ → L₂) (X Y : L₁) (rs : List (ℕ × ℕ)) :
    (dynkinWordList X Y rs).map f = dynkinWordList (f X) (f Y) rs := by
  induction rs with
  | nil => simp
  | cons _ _ ih => simp [dynkinWordList_cons, List.map_append, List.map_replicate, ih]

/-- Rational Dynkin coefficient `((-1)^(n-1)/n) / ((∑ (r_j + s_j)) * ∏ r_i! s_i!)`
(`\eqref{Dynkin}`, `L163-166`), returning `0` on `[]`. -/
def dynkinTermCoeff (rs : List (ℕ × ℕ)) : ℚ :=
  if rs = [] then 0
  else ((-1 : ℚ) ^ (rs.length - 1) / (rs.length : ℚ)) /
    ((((rs.map fun p : ℕ × ℕ ↦ p.1 + p.2).sum : ℕ) : ℚ) *
      (rs.map fun p ↦ (p.1.factorial * p.2.factorial : ℚ)).prod)
/-- Definitional expansion of `dynkinTermCoeff`. -/
theorem dynkinTermCoeff_def (rs : List (ℕ × ℕ)) :
    dynkinTermCoeff rs = if rs = [] then 0
      else ((-1 : ℚ) ^ (rs.length - 1) / (rs.length : ℚ)) /
        ((((rs.map fun p : ℕ × ℕ ↦ p.1 + p.2).sum : ℕ) : ℚ) *
          (rs.map fun p ↦ (p.1.factorial * p.2.factorial : ℚ)).prod) := by rfl
@[simp] theorem dynkinTermCoeff_nil : dynkinTermCoeff [] = 0 := by rfl
/-- Evaluation of `dynkinTermCoeff` on `p :: rs`. -/
theorem dynkinTermCoeff_cons (p : ℕ × ℕ) (rs : List (ℕ × ℕ)) :
    dynkinTermCoeff (p :: rs) =
      ((-1 : ℚ) ^ rs.length / ((rs.length + 1 : ℕ) : ℚ)) /
        ((((p.1 + p.2 + (rs.map fun q : ℕ × ℕ ↦ q.1 + q.2).sum : ℕ) : ℚ)) *
          ((p.1.factorial * p.2.factorial : ℚ) *
            (rs.map fun q : ℕ × ℕ ↦ (q.1.factorial * q.2.factorial : ℚ)).prod)) := by
  simp only [dynkinTermCoeff, List.cons_ne_nil, ↓reduceIte, List.length_cons,
    Nat.add_sub_cancel, List.map_cons, List.sum_cons, List.prod_cons]

/-- All pairs `(r, s) : ℕ × ℕ` with `r + s = k`. -/
def pairsWithSum (k : ℕ) : List (ℕ × ℕ) := (List.range (k + 1)).map fun r ↦ (r, k - r)
/-- Definitional expansion of `pairsWithSum`. -/
theorem pairsWithSum_def (k : ℕ) :
    pairsWithSum k = (List.range (k + 1)).map fun r ↦ (r, k - r) := by rfl
/-- Membership characterization for `pairsWithSum k`. -/
theorem mem_pairsWithSum_iff (k : ℕ) (p : ℕ × ℕ) : p ∈ pairsWithSum k ↔ p.1 + p.2 = k := by
  simp only [pairsWithSum_def, List.mem_map, List.mem_range]
  exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ by omega, fun hp ↦ ⟨p.1, by omega, by ext <;> [rfl; omega]⟩⟩
/-- `pairsWithSum k` has no duplicates. -/
theorem pairsWithSum_nodup (k : ℕ) : (pairsWithSum k).Nodup :=
  pairsWithSum_def k ▸ List.nodup_range.map_on fun _ _ _ _ h ↦ congrArg Prod.fst h

/-- Computable list of all `rs : List (ℕ × ℕ)` with `∀ p ∈ rs, 0 < p.1 + p.2` and total degree
`∑ (p.1 + p.2) = d`. -/
def dynkinCompositions : ℕ → List (List (ℕ × ℕ))
  | 0 => [[]]
  | d + 1 => (List.range (d + 1)).flatMap fun j ↦
      (pairsWithSum (j + 1)).flatMap fun p ↦ (dynkinCompositions (d - j)).map (p :: ·)
@[simp] theorem dynkinCompositions_zero :
    dynkinCompositions 0 = [[]] := by rw [dynkinCompositions]
/-- Recursive expansion of `dynkinCompositions (d + 1)`. -/
theorem dynkinCompositions_succ (d : ℕ) :
    dynkinCompositions (d + 1) = (List.range (d + 1)).flatMap fun j ↦
      (pairsWithSum (j + 1)).flatMap fun p ↦ (dynkinCompositions (d - j)).map (p :: ·) := by
  rw [dynkinCompositions]
/-- Exact membership characterization for `dynkinCompositions d`. -/
theorem mem_dynkinCompositions_iff :
    ∀ (d : ℕ) (rs : List (ℕ × ℕ)), rs ∈ dynkinCompositions d ↔
      (∀ p ∈ rs, 0 < p.1 + p.2) ∧ (rs.map fun p ↦ p.1 + p.2).sum = d
  | 0, rs => by
    simp only [dynkinCompositions_zero, List.mem_singleton]
    refine ⟨fun h ↦ h ▸ by simp, fun ⟨hpos, hsum⟩ ↦ ?_⟩
    cases rs with
    | nil => rfl | cons p _ => have := hpos p List.mem_cons_self; simp at hsum; omega
  | d + 1, rs => by
    rw [dynkinCompositions_succ]
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, mem_pairsWithSum_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj, p, hp, tail, htail, rfl⟩
      have ih := (mem_dynkinCompositions_iff (d - j) tail).1 htail
      exact ⟨fun q hq ↦ (List.mem_cons.1 hq).elim (fun h ↦ h ▸ by omega) (ih.1 q),
        by simp only [List.map_cons, List.sum_cons, ih.2]; omega⟩
    · rintro ⟨hpos, hsum⟩
      cases rs with
      | nil => simp at hsum
      | cons p tail =>
        have hp := hpos p List.mem_cons_self; simp only [List.map_cons, List.sum_cons] at hsum
        exact ⟨p.1 + p.2 - 1, by omega, p, by omega, tail,
          (mem_dynkinCompositions_iff (d - (p.1 + p.2 - 1)) tail).2
            ⟨fun q hq ↦ hpos q (List.mem_cons_of_mem p hq), by omega⟩, rfl⟩
termination_by d _ => d
/-- `dynkinCompositions d` contains no duplicate exponent sequences. -/
theorem dynkinCompositions_nodup : ∀ d : ℕ, (dynkinCompositions d).Nodup
  | 0 => by rw [dynkinCompositions_zero]; exact List.nodup_singleton []
  | d + 1 => by
    rw [dynkinCompositions_succ]
    refine List.nodup_flatMap.2 ⟨fun j _ ↦ List.nodup_flatMap.2 ⟨fun p _ ↦
      (dynkinCompositions_nodup (d - j)).map (List.cons_injective (a := p)), ?_⟩, ?_⟩
    · refine (pairsWithSum_nodup (j + 1)).pairwise_of_forall_ne fun _ _ _ _ hne ↦ ?_
      rw [Function.onFun, List.disjoint_left]; intro _ h₁ h₂
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 h₁; obtain ⟨_, _, hEq⟩ := List.mem_map.1 h₂
      exact hne (List.cons.inj hEq).1.symm
    · refine List.nodup_range.pairwise_of_forall_ne fun _ _ _ _ hne ↦ ?_
      rw [Function.onFun, List.disjoint_left]; intro _ h₁ h₂
      simp only [List.mem_flatMap, List.mem_map, mem_pairsWithSum_iff] at h₁ h₂
      obtain ⟨p₁, _, _, _, rfl⟩ := h₁; obtain ⟨p₂, _, _, _, hEq⟩ := h₂
      have hpEq : p₁ = p₂ := (List.cons.inj hEq).1.symm; subst hpEq; omega
termination_by d => d
/-- Length of `dynkinWordList X Y rs` equals `d` when `rs ∈ dynkinCompositions d`. -/
theorem dynkinWordList_length_of_mem_dynkinCompositions {L : Type*} (X Y : L)
    {d : ℕ} {rs : List (ℕ × ℕ)} (hrs : rs ∈ dynkinCompositions d) :
    (dynkinWordList X Y rs).length = d := by
  rw [dynkinWordList_length]; exact ((mem_dynkinCompositions_iff d rs).1 hrs).2

/-- Homogeneous degree-`d` Dynkin term `\mathcal{B}_d(X, Y)` from `\eqref{Dynkin}`. -/
def bchDynkinHomog {L : Type*} [LieRing L] [Module ℚ L] (d : ℕ) (X Y : L) : L :=
  ((dynkinCompositions d).map fun rs ↦
    dynkinTermCoeff rs • iteratedLieBracketRight (dynkinWordList X Y rs)).sum
/-- Definitional expansion of `bchDynkinHomog`. -/
theorem bchDynkinHomog_def {L : Type*} [LieRing L] [Module ℚ L] (d : ℕ) (X Y : L) :
    bchDynkinHomog d X Y = ((dynkinCompositions d).map fun rs ↦
      dynkinTermCoeff rs • iteratedLieBracketRight (dynkinWordList X Y rs)).sum := by rfl
@[simp] theorem bchDynkinHomog_zero {L : Type*} [LieRing L] [Module ℚ L] (X Y : L) :
    bchDynkinHomog 0 X Y = 0 := by simp [bchDynkinHomog_def]

private lemma map_list_sum {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] (φ : L₁ →ₗ⁅R⁆ L₂) (xs : List L₁) :
    φ xs.sum = (xs.map φ).sum := by induction xs <;> simp [*]
private lemma map_rat_smul {R L₁ L₂ : Type*} [CommRing R] [Algebra ℚ R] [LieRing L₁]
    [LieAlgebra R L₁] [Module ℚ L₁] [IsScalarTower ℚ R L₁] [LieRing L₂] [LieAlgebra R L₂]
    [Module ℚ L₂] [IsScalarTower ℚ R L₂] (φ : L₁ →ₗ⁅R⁆ L₂) (q : ℚ) (x : L₁) :
    φ (q • x) = q • φ x := by rw [← algebraMap_smul R q x, map_smul, algebraMap_smul]
/-- Lie algebra homomorphisms preserve `bchDynkinHomog`. -/
theorem map_bchDynkinHomog {R L₁ L₂ : Type*} [CommRing R] [Algebra ℚ R]
    [LieRing L₁] [LieAlgebra R L₁] [Module ℚ L₁] [IsScalarTower ℚ R L₁]
    [LieRing L₂] [LieAlgebra R L₂] [Module ℚ L₂] [IsScalarTower ℚ R L₂]
    (φ : L₁ →ₗ⁅R⁆ L₂) (d : ℕ) (X Y : L₁) :
    φ (bchDynkinHomog d X Y) = bchDynkinHomog d (φ X) (φ Y) := by
  rw [bchDynkinHomog_def, bchDynkinHomog_def, map_list_sum]
  simp only [List.map_map, Function.comp_def, map_rat_smul, map_iteratedLieBracketRight,
    map_dynkinWordList]

private lemma dynkinCompositions_one : dynkinCompositions 1 = [[(0, 1)], [(1, 0)]] := by
  rw [dynkinCompositions_succ]; simp [pairsWithSum_def, List.range_succ]
private lemma dynkinCompositions_two :
    dynkinCompositions 2 = [[(0, 1), (0, 1)], [(0, 1), (1, 0)], [(1, 0), (0, 1)],
      [(1, 0), (1, 0)], [(0, 2)], [(1, 1)], [(2, 0)]] := by
  rw [dynkinCompositions_succ]; simp [pairsWithSum_def, List.range_succ, dynkinCompositions_one]
private lemma dynkinCompositions_three :
    dynkinCompositions 3 =
      ((pairsWithSum 1).flatMap fun p ↦ (dynkinCompositions 2).map (p :: ·)) ++
      ((pairsWithSum 2).flatMap fun p ↦ (dynkinCompositions 1).map (p :: ·)) ++
      ((pairsWithSum 3).flatMap fun p ↦ (dynkinCompositions 0).map (p :: ·)) := by
  rw [dynkinCompositions_succ, show List.range (2 + 1) = [0, 1, 2] from rfl]
  simp [List.flatMap_cons, List.append_assoc, show (1 + 1 : ℕ) = 2 from rfl,
    show (2 + 1 : ℕ) = 3 from rfl, show (2 - 1 : ℕ) = 1 from rfl]
/-- Degree-`1` Dynkin term equals `X + Y`. -/
theorem bchDynkinHomog_one {L : Type*} [LieRing L] [Module ℚ L] (X Y : L) :
    bchDynkinHomog 1 X Y = X + Y := by
  rw [bchDynkinHomog_def, dynkinCompositions_one]; simp [dynkinTermCoeff]; abel
/-- Degree-`2` Dynkin term equals `(1 / 2 : ℚ) • ⁅X, Y⁆`. -/
theorem bchDynkinHomog_two {L : Type*} [LieRing L] [Module ℚ L] (X Y : L) :
    bchDynkinHomog 2 X Y = (1 / 2 : ℚ) • ⁅X, Y⁆ := by
  have h : bchDynkinHomog 2 X Y =
      -((1 / 4 : ℚ) • ⁅Y, X⁆) + (-((1 / 4 : ℚ) • ⁅X, Y⁆) + (1 / 2 : ℚ) • ⁅X, Y⁆) := by
    rw [bchDynkinHomog_def, dynkinCompositions_two]; simp [dynkinTermCoeff]; module
  rw [h, (lie_skew Y X).symm]; simp only [smul_neg]; module

private lemma sum_dynkin3_block1 {L : Type*} [LieRing L] [Module ℚ L] (X Y : L) :
    (((pairsWithSum 1).flatMap fun p ↦ (dynkinCompositions 2).map (p :: ·)).map fun rs ↦
      dynkinTermCoeff rs • iteratedLieBracketRight (dynkinWordList X Y rs)).sum =
      (-1 / 6 : ℚ) • ⁅X, ⁅X, Y⁆⁆ + (-1 / 6 : ℚ) • ⁅Y, ⁅X, Y⁆⁆ := by
  rw [pairsWithSum_def, dynkinCompositions_two]
  simp only [Nat.reduceAdd, List.range_succ, List.range_zero, List.nil_append, List.append_nil,
    List.map_cons, List.map_nil, Nat.sub_zero, Nat.sub_self, List.flatMap_cons, List.flatMap_nil,
    List.sum_cons, List.sum_nil, dynkinWordList_cons, dynkinWordList_nil, List.replicate_succ,
    List.replicate_zero, List.cons_append, iteratedLieBracketRight_singleton,
    iteratedLieBracketRight_cons_cons, lie_self, lie_zero, smul_zero, zero_add, add_zero]
  simp only [(lie_skew Y X).symm, lie_neg, smul_neg, dynkinTermCoeff, List.cons_ne_nil,
    ↓reduceIte, List.length_cons, List.length_nil, Nat.add_sub_cancel, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil]
  norm_num [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two]; module

private lemma sum_dynkin3_block2 {L : Type*} [LieRing L] [Module ℚ L] (X Y : L) :
    (((pairsWithSum 2).flatMap fun p ↦ (dynkinCompositions 1).map (p :: ·)).map fun rs ↦
      dynkinTermCoeff rs • iteratedLieBracketRight (dynkinWordList X Y rs)).sum =
      (1 / 12 : ℚ) • ⁅X, ⁅X, Y⁆⁆ + (1 / 12 : ℚ) • ⁅Y, ⁅X, Y⁆⁆ := by
  have h : (((pairsWithSum 2).flatMap fun p ↦ (dynkinCompositions 1).map (p :: ·)).map
      fun rs ↦ dynkinTermCoeff rs • iteratedLieBracketRight (dynkinWordList X Y rs)).sum =
      -((1 / 12 : ℚ) • ⁅Y, ⁅Y, X⁆⁆) +
        (-((1 / 6 : ℚ) • ⁅X, ⁅Y, X⁆⁆) + -((1 / 12 : ℚ) • ⁅X, ⁅X, Y⁆⁆)) := by
    rw [pairsWithSum_def, dynkinCompositions_one]
    simp [List.range_succ, dynkinTermCoeff, Nat.factorial_two]; module
  rw [h, (lie_skew Y X).symm]; simp only [lie_neg, smul_neg]; module
private lemma sum_dynkin3_block3 {L : Type*} [LieRing L] [Module ℚ L] (X Y : L) :
    (((pairsWithSum 3).flatMap fun p ↦ (dynkinCompositions 0).map (p :: ·)).map fun rs ↦
      dynkinTermCoeff rs • iteratedLieBracketRight (dynkinWordList X Y rs)).sum =
      (1 / 6 : ℚ) • ⁅X, ⁅X, Y⁆⁆ := by
  rw [pairsWithSum_def, dynkinCompositions_zero]
  simp [List.range_succ, dynkinTermCoeff]; norm_num [Nat.factorial_two]
/-- Degree-`3` Dynkin term equals `(1 / 12 : ℚ) • ⁅X, ⁅X, Y⁆⁆ - (1 / 12 : ℚ) • ⁅Y, ⁅X, Y⁆⁆`. -/
theorem bchDynkinHomog_three {L : Type*} [LieRing L] [Module ℚ L] (X Y : L) :
    bchDynkinHomog 3 X Y = (1 / 12 : ℚ) • ⁅X, ⁅X, Y⁆⁆ - (1 / 12 : ℚ) • ⁅Y, ⁅X, Y⁆⁆ := by
  rw [bchDynkinHomog_def, dynkinCompositions_three, List.map_append, List.map_append,
    List.sum_append, List.sum_append, sum_dynkin3_block1, sum_dynkin3_block2, sum_dynkin3_block3]
  module

/-- Degree-`M` truncated Dynkin BCHD formula `\sum_{d=1}^M \mathcal{B}_d(X, Y)`. -/
def bchDynkinTrunc {L : Type*} [LieRing L] [Module ℚ L] (M : ℕ) (X Y : L) : L :=
  ∑ d ∈ Finset.Icc 1 M, bchDynkinHomog d X Y
/-- Definitional expansion of `bchDynkinTrunc`. -/
theorem bchDynkinTrunc_def {L : Type*} [LieRing L] [Module ℚ L] (M : ℕ) (X Y : L) :
    bchDynkinTrunc M X Y = ∑ d ∈ Finset.Icc 1 M, bchDynkinHomog d X Y := by rfl
@[simp] theorem bchDynkinTrunc_zero {L : Type*} [LieRing L] [Module ℚ L] (X Y : L) :
    bchDynkinTrunc 0 X Y = 0 := by simp [bchDynkinTrunc_def]
/-- Inductive step for `bchDynkinTrunc (M + 1)`. -/
theorem bchDynkinTrunc_succ {L : Type*} [LieRing L] [Module ℚ L] (M : ℕ) (X Y : L) :
    bchDynkinTrunc (M + 1) X Y = bchDynkinTrunc M X Y + bchDynkinHomog (M + 1) X Y := by
  rw [bchDynkinTrunc_def, bchDynkinTrunc_def,
    show Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) by ext d; simp; omega,
    Finset.sum_insert (by simp), add_comm]
/-- Lie algebra homomorphisms preserve `bchDynkinTrunc`. -/
theorem map_bchDynkinTrunc {R L₁ L₂ : Type*} [CommRing R] [Algebra ℚ R]
    [LieRing L₁] [LieAlgebra R L₁] [Module ℚ L₁] [IsScalarTower ℚ R L₁]
    [LieRing L₂] [LieAlgebra R L₂] [Module ℚ L₂] [IsScalarTower ℚ R L₂]
    (φ : L₁ →ₗ⁅R⁆ L₂) (M : ℕ) (X Y : L₁) :
    φ (bchDynkinTrunc M X Y) = bchDynkinTrunc M (φ X) (φ Y) := by
  simp only [bchDynkinTrunc_def, map_sum, map_bchDynkinHomog]

/-- Left-to-right iterated BCHD composition `\eqref{Fk}` at truncation order `M` on `List L`. -/
def bchMultiStepLie {L : Type*} [LieRing L] [Module ℚ L] (M : ℕ) (fs : List L) : L :=
  match fs with | [] => 0 | x :: xs => xs.foldl (bchDynkinTrunc M) x
/-- Definitional expansion of `bchMultiStepLie`. -/
theorem bchMultiStepLie_def {L : Type*} [LieRing L] [Module ℚ L] (M : ℕ) (fs : List L) :
    bchMultiStepLie M fs =
      match fs with | [] => 0 | x :: xs => xs.foldl (bchDynkinTrunc M) x := by rfl
@[simp] theorem bchMultiStepLie_nil {L : Type*} [LieRing L] [Module ℚ L] (M : ℕ) :
    bchMultiStepLie M ([] : List L) = 0 := by rfl
@[simp] theorem bchMultiStepLie_singleton {L : Type*} [LieRing L] [Module ℚ L] (M : ℕ) (x : L) :
    bchMultiStepLie M [x] = x := by rfl
@[simp] theorem bchMultiStepLie_cons_cons {L : Type*} [LieRing L] [Module ℚ L]
    (M : ℕ) (x y : L) (xs : List L) :
    bchMultiStepLie M (x :: y :: xs) = bchMultiStepLie M (bchDynkinTrunc M x y :: xs) := by rfl
/-- Lie algebra homomorphisms preserve `bchMultiStepLie`. -/
theorem map_bchMultiStepLie {R L₁ L₂ : Type*} [CommRing R] [Algebra ℚ R]
    [LieRing L₁] [LieAlgebra R L₁] [Module ℚ L₁] [IsScalarTower ℚ R L₁]
    [LieRing L₂] [LieAlgebra R L₂] [Module ℚ L₂] [IsScalarTower ℚ R L₂]
    (φ : L₁ →ₗ⁅R⁆ L₂) (M : ℕ) (fs : List L₁) :
    φ (bchMultiStepLie M fs) = bchMultiStepLie M (fs.map φ) := by
  cases fs with
  | nil => simp
  | cons x xs =>
    simp only [bchMultiStepLie_def, List.map_cons]
    induction xs generalizing x with
    | nil => simp
    | cons _ _ ih => simp only [List.foldl_cons, List.map_cons]; rw [ih, map_bchDynkinTrunc]

end DynkinAlgebra

noncomputable section

open VectorField (lieBracket)

private lemma analytic_of_cdω {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD : IsOpen D) {g : E → E} (hg : ContDiffOn ℝ ω g D) :
    AnalyticOnNhd ℝ g D := fun _ hx ↦ (hg.contDiffAt (hD.mem_nhds hx)).analyticAt

/-! ### 2. Vector Field Lie Brackets and Regularity -/

section VectorFieldBrackets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinate-free Lie bracket formula `[X, Y](x) = DY(x)(X(x)) - DX(x)(Y(x))`. -/
theorem vectorFieldBracket_apply (X Y : E → E) (x : E) :
    lieBracket ℝ X Y x = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := by rfl
private lemma fderiv_euclidean_eq_jacobianMatrix_mulVec {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x v : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ f x v).ofLp = jacobianMatrix f x *ᵥ v.ofLp := by
  have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [EuclideanSpace.single, Pi.single_apply]
  ext i; conv_lhs => rw [hv]
  simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul, jacobianMatrix_apply,
    Matrix.mulVec, dotProduct, mul_comm]
/-- Euclidean Jacobian formula `[X, Y](x) = (∂Y/∂x)(x) X(x) - (∂X/∂x)(x) Y(x)` (`L157-161`). -/
theorem vectorFieldBracket_euclidean_eq {n : ℕ}
    (X Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    (lieBracket ℝ X Y x).ofLp =
      jacobianMatrix Y x *ᵥ (X x).ofLp - jacobianMatrix X x *ᵥ (Y x).ofLp := by
  rw [vectorFieldBracket_apply]
  change (fderiv ℝ Y x (X x)).ofLp - (fderiv ℝ X x (Y x)).ofLp = _
  rw [fderiv_euclidean_eq_jacobianMatrix_mulVec, fderiv_euclidean_eq_jacobianMatrix_mulVec]

/-- Right-nested iterated Lie bracket of vector fields `[X₁, [X₂, ... [X_{k-1}, X_k]...]]`. -/
def vfIteratedBracketRight : List (E → E) → E → E
  | [] => 0 | [X] => X | X :: Y :: rest => lieBracket ℝ X (vfIteratedBracketRight (Y :: rest))
/-- Definitional expansion of `vfIteratedBracketRight`. -/
theorem vfIteratedBracketRight_def (fs : List (E → E)) :
    vfIteratedBracketRight fs = match fs with
      | [] => 0 | [X] => X
      | X :: Y :: rest => lieBracket ℝ X (vfIteratedBracketRight (Y :: rest)) := by
  cases fs with | nil => rfl | cons _ rest => cases rest <;> rfl
@[simp] theorem vfIteratedBracketRight_nil :
    vfIteratedBracketRight ([] : List (E → E)) = 0 := by rfl
@[simp] theorem vfIteratedBracketRight_singleton (X : E → E) :
    vfIteratedBracketRight [X] = X := by rfl
@[simp] theorem vfIteratedBracketRight_cons_cons (X Y : E → E) (rest : List (E → E)) :
    vfIteratedBracketRight (X :: Y :: rest) =
      lieBracket ℝ X (vfIteratedBracketRight (Y :: rest)) := by rfl
/-- Cons step for `vfIteratedBracketRight` with nonempty tail. -/
theorem vfIteratedBracketRight_cons_of_ne_nil (X : E → E) {rest : List (E → E)}
    (hrest : rest ≠ []) :
    vfIteratedBracketRight (X :: rest) = lieBracket ℝ X (vfIteratedBracketRight rest) := by
  cases rest with | nil => exact absurd rfl hrest | cons _ _ => rfl
/-- `C^m`-regularity of `vfIteratedBracketRight fs` on open `D` when `m + (fs.length - 1) ≤ r`. -/
theorem contDiffOn_vfIteratedBracketRight {D : Set E} (hD : IsOpen D) :
    ∀ {m r : ℕ∞ω} {fs : List (E → E)},
      (∀ f ∈ fs, ContDiffOn ℝ r f D) → m + ((fs.length - 1 : ℕ) : ℕ∞ω) ≤ r →
      ContDiffOn ℝ m (vfIteratedBracketRight fs) D
  | _, _, [], _, _ => by rw [vfIteratedBracketRight_nil]; exact contDiffOn_const
  | _, _, [X], hfs, hmr => (hfs X List.mem_cons_self).of_le (by simpa using hmr)
  | m, r, X :: Y :: rest, hfs, hmr => by
    simp only [vfIteratedBracketRight_cons_cons]
    have hmr' : (m + 1) + (((Y :: rest).length - 1 : ℕ) : ℕ∞ω) ≤ r := by
      have hlen : ((X :: Y :: rest).length - 1 : ℕ) = 1 + ((Y :: rest).length - 1) := by
        simp [Nat.add_comm]
      rwa [hlen, Nat.cast_add, Nat.cast_one, ← add_assoc] at hmr
    have hX := (hfs X List.mem_cons_self).of_le (le_trans le_self_add hmr')
    have htail := contDiffOn_vfIteratedBracketRight hD
      (fun f hf ↦ hfs f (List.mem_cons_of_mem X hf)) hmr'
    exact hD.contDiffOn_iff.2 fun _ hx ↦
      (hX.contDiffAt (hD.mem_nhds hx)).lieBracket_vectorField
        (htail.contDiffAt (hD.mem_nhds hx)) le_rfl
/-- Real-analyticity of `vfIteratedBracketRight fs` on open `D`. -/
theorem analyticOnNhd_vfIteratedBracketRight {D : Set E} (hD : IsOpen D)
    {fs : List (E → E)} (hfs : ∀ f ∈ fs, AnalyticOnNhd ℝ f D) :
    AnalyticOnNhd ℝ (vfIteratedBracketRight fs) D :=
  analytic_of_cdω hD <| contDiffOn_vfIteratedBracketRight hD
    (fun f hf ↦ (hfs f hf).contDiffOn hD.uniqueDiffOn) le_top

end VectorFieldBrackets

/-! ### 3. Vector Field BCHD Series and Order-3 General Switching Formula -/

section VectorFieldBCH

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Homogeneous degree-`d` Dynkin term evaluated on vector fields `X, Y : E → E`. -/
def vfBchDynkinHomog (d : ℕ) (X Y : E → E) (x : E) : E :=
  ((dynkinCompositions d).map fun rs ↦
    (dynkinTermCoeff rs : ℝ) • vfIteratedBracketRight (dynkinWordList X Y rs) x).sum
/-- Definitional expansion of `vfBchDynkinHomog`. -/
theorem vfBchDynkinHomog_def (d : ℕ) (X Y : E → E) :
    vfBchDynkinHomog d X Y = fun x ↦ ((dynkinCompositions d).map fun rs ↦
      (dynkinTermCoeff rs : ℝ) • vfIteratedBracketRight (dynkinWordList X Y rs) x).sum := by rfl
@[simp] theorem vfBchDynkinHomog_apply (d : ℕ) (X Y : E → E) (x : E) :
    vfBchDynkinHomog d X Y x = ((dynkinCompositions d).map fun rs ↦
      (dynkinTermCoeff rs : ℝ) • vfIteratedBracketRight (dynkinWordList X Y rs) x).sum := by rfl
/-- Degree-`0` vector-field Dynkin term vanishes. -/
theorem vfBchDynkinHomog_zero (X Y : E → E) (x : E) : vfBchDynkinHomog 0 X Y x = 0 := by simp
private lemma contDiffOn_list_sum {α : Type*} {D : Set E} {m : ℕ∞ω} {gs : List α}
    (F : α → E → E) (hF : ∀ a ∈ gs, ContDiffOn ℝ m (F a) D) :
    ContDiffOn ℝ m (fun x ↦ (gs.map fun a ↦ F a x).sum) D := by
  induction gs with
  | nil => simp only [List.map_nil, List.sum_nil]; exact contDiffOn_const
  | cons g _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hF g List.mem_cons_self).add (ih fun a ha ↦ hF a (List.mem_cons_of_mem g ha))
/-- `C^m`-regularity of `vfBchDynkinHomog d X Y` on open `D` when `m + (d - 1) ≤ r`. -/
theorem contDiffOn_vfBchDynkinHomog {D : Set E} (hD : IsOpen D) {m r : ℕ∞ω}
    {d : ℕ} {X Y : E → E} (hX : ContDiffOn ℝ r X D) (hY : ContDiffOn ℝ r Y D)
    (hmr : m + ((d - 1 : ℕ) : ℕ∞ω) ≤ r) : ContDiffOn ℝ m (vfBchDynkinHomog d X Y) D := by
  refine contDiffOn_list_sum _ fun rs hrs ↦ ?_
  refine (contDiffOn_vfIteratedBracketRight hD (r := r) ?_ ?_).const_smul _
  · intro _ hf; rcases mem_dynkinWordList hf with rfl | rfl <;> assumption
  · rwa [dynkinWordList_length_of_mem_dynkinCompositions X Y hrs]
/-- Real-analyticity of `vfBchDynkinHomog d X Y` on open `D`. -/
theorem analyticOnNhd_vfBchDynkinHomog {D : Set E} (hD : IsOpen D)
    (d : ℕ) {X Y : E → E} (hX : AnalyticOnNhd ℝ X D) (hY : AnalyticOnNhd ℝ Y D) :
    AnalyticOnNhd ℝ (vfBchDynkinHomog d X Y) D :=
  analytic_of_cdω hD <| contDiffOn_vfBchDynkinHomog hD
    (hX.contDiffOn hD.uniqueDiffOn) (hY.contDiffOn hD.uniqueDiffOn) le_top

/-- Truncated BCHD binary step `\sum_{d=1}^M \mathcal{B}_d(X, Y)` on vector fields. -/
def bchStepVF (M : ℕ) (X Y : E → E) (x : E) : E :=
  ∑ d ∈ Finset.Icc 1 M, vfBchDynkinHomog d X Y x
/-- Definitional expansion of `bchStepVF`. -/
theorem bchStepVF_def (M : ℕ) (X Y : E → E) :
    bchStepVF M X Y = fun x ↦ ∑ d ∈ Finset.Icc 1 M, vfBchDynkinHomog d X Y x := by rfl
@[simp] theorem bchStepVF_apply (M : ℕ) (X Y : E → E) (x : E) :
    bchStepVF M X Y x = ∑ d ∈ Finset.Icc 1 M, vfBchDynkinHomog d X Y x := by rfl
/-- Order-`0` truncation of `bchStepVF` vanishes. -/
theorem bchStepVF_zero (X Y : E → E) (x : E) : bchStepVF 0 X Y x = 0 := by simp
/-- Inductive step for `bchStepVF (M + 1)`. -/
theorem bchStepVF_succ (M : ℕ) (X Y : E → E) (x : E) :
    bchStepVF (M + 1) X Y x = bchStepVF M X Y x + vfBchDynkinHomog (M + 1) X Y x := by
  rw [bchStepVF_apply, bchStepVF_apply,
    show Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) by ext d; simp; omega,
    Finset.sum_insert (by simp), add_comm]
/-- `C^m`-regularity of `bchStepVF M X Y` on open `D` when `m + (M - 1) ≤ r`. -/
theorem contDiffOn_bchStepVF {D : Set E} (hD : IsOpen D) {m r : ℕ∞ω}
    {M : ℕ} {X Y : E → E} (hX : ContDiffOn ℝ r X D) (hY : ContDiffOn ℝ r Y D)
    (hmr : m + ((M - 1 : ℕ) : ℕ∞ω) ≤ r) : ContDiffOn ℝ m (bchStepVF M X Y) D := by
  rw [bchStepVF_def]
  refine ContDiffOn.sum fun d hd ↦ contDiffOn_vfBchDynkinHomog hD hX hY (le_trans ?_ hmr)
  exact add_le_add_right (Nat.cast_le.2 (Nat.sub_le_sub_right (Finset.mem_Icc.1 hd).2 1)) m
/-- Real-analyticity of `bchStepVF M X Y` on open `D`. -/
theorem analyticOnNhd_bchStepVF {D : Set E} (hD : IsOpen D)
    (M : ℕ) {X Y : E → E} (hX : AnalyticOnNhd ℝ X D) (hY : AnalyticOnNhd ℝ Y D) :
    AnalyticOnNhd ℝ (bchStepVF M X Y) D :=
  analytic_of_cdω hD <| contDiffOn_bchStepVF hD
    (hX.contDiffOn hD.uniqueDiffOn) (hY.contDiffOn hD.uniqueDiffOn) le_top

/-- Left-folded multi-step truncated BCHD vector field `\eqref{Fk}` on `List (E → E)`. -/
def bchMultiStepVF (M : ℕ) (fs : List (E → E)) : E → E :=
  match fs with | [] => 0 | X :: xs => xs.foldl (bchStepVF M) X
/-- Definitional expansion of `bchMultiStepVF`. -/
theorem bchMultiStepVF_def (M : ℕ) (fs : List (E → E)) :
    bchMultiStepVF M fs = match fs with
      | [] => 0 | X :: xs => xs.foldl (bchStepVF M) X := by rfl
@[simp] theorem bchMultiStepVF_nil (M : ℕ) : bchMultiStepVF M ([] : List (E → E)) = 0 := by rfl
@[simp] theorem bchMultiStepVF_singleton (M : ℕ) (X : E → E) : bchMultiStepVF M [X] = X := by rfl
@[simp] theorem bchMultiStepVF_cons_cons (M : ℕ) (X Y : E → E) (xs : List (E → E)) :
    bchMultiStepVF M (X :: Y :: xs) = bchMultiStepVF M (bchStepVF M X Y :: xs) := by rfl
private lemma contDiffOn_foldl_bchStepVF {D : Set E} (hD : IsOpen D) {M : ℕ} {r : ℕ∞ω} :
    ∀ (ys : List (E → E)) (acc : E → E) (m₀ : ℕ∞ω),
      ContDiffOn ℝ (m₀ + ((ys.length * (M - 1) : ℕ) : ℕ∞ω)) acc D →
      (∀ y ∈ ys, ContDiffOn ℝ r y D) → m₀ + ((ys.length * (M - 1) : ℕ) : ℕ∞ω) ≤ r →
      ContDiffOn ℝ m₀ (ys.foldl (bchStepVF M) acc) D
  | [], _, _, hacc, _, _ => by simpa using hacc
  | y :: ys, acc, m₀, hacc, hys, hmr => by
    rw [List.length_cons, Nat.succ_mul, Nat.cast_add, ← add_assoc] at hacc hmr
    exact contDiffOn_foldl_bchStepVF hD ys (bchStepVF M acc y) m₀
      (contDiffOn_bchStepVF hD hacc ((hys y List.mem_cons_self).of_le hmr) le_rfl)
      (fun z hz ↦ hys z (List.mem_cons_of_mem y hz)) (le_trans le_self_add hmr)
/-- `C^m`-regularity of `bchMultiStepVF M fs` on open `D` when
`m + (fs.length - 1) * (M - 1) ≤ r`. -/
theorem contDiffOn_bchMultiStepVF {D : Set E} (hD : IsOpen D) {m r : ℕ∞ω}
    {M : ℕ} {fs : List (E → E)} (hfs : ∀ f ∈ fs, ContDiffOn ℝ r f D)
    (hmr : m + (((fs.length - 1) * (M - 1) : ℕ) : ℕ∞ω) ≤ r) :
    ContDiffOn ℝ m (bchMultiStepVF M fs) D := by
  cases fs with
  | nil => rw [bchMultiStepVF_nil]; exact contDiffOn_const
  | cons X xs =>
    rw [bchMultiStepVF_def]; simp only [List.length_cons, Nat.succ_sub_one] at hmr
    exact contDiffOn_foldl_bchStepVF hD xs X m ((hfs X List.mem_cons_self).of_le hmr)
      (fun y hy ↦ hfs y (List.mem_cons_of_mem X hy)) hmr
/-- Real-analyticity of `bchMultiStepVF M fs` on open `D`. -/
theorem analyticOnNhd_bchMultiStepVF {D : Set E} (hD : IsOpen D)
    (M : ℕ) {fs : List (E → E)} (hfs : ∀ f ∈ fs, AnalyticOnNhd ℝ f D) :
    AnalyticOnNhd ℝ (bchMultiStepVF M fs) D :=
  analytic_of_cdω hD <| contDiffOn_bchMultiStepVF hD
    (fun f hf ↦ (hfs f hf).contDiffOn hD.uniqueDiffOn) le_top

/-- Order-`M` truncated BCHD vector field `F_N` (`\eqref{Fk}`) for `(α k * τ) • f k`. -/
def bchSwitchedVF (M : ℕ) {N : ℕ} (α : Fin N → ℝ) (τ : ℝ) (f : Fin N → E → E) : E → E :=
  bchMultiStepVF M (List.ofFn fun k : Fin N ↦ fun x ↦ (α k * τ) • f k x)
/-- Definitional expansion of `bchSwitchedVF`. -/
theorem bchSwitchedVF_def (M : ℕ) {N : ℕ} (α : Fin N → ℝ) (τ : ℝ) (f : Fin N → E → E) :
    bchSwitchedVF M α τ f =
      bchMultiStepVF M (List.ofFn fun k : Fin N ↦ fun x ↦ (α k * τ) • f k x) := by rfl
@[simp] theorem bchSwitchedVF_apply (M : ℕ) {N : ℕ} (α : Fin N → ℝ) (τ : ℝ)
    (f : Fin N → E → E) (x : E) :
    bchSwitchedVF M α τ f x =
      bchMultiStepVF M (List.ofFn fun k : Fin N ↦ fun y ↦ (α k * τ) • f k y) x := by rfl
/-- `C^m`-regularity of `bchSwitchedVF M α τ f` on open `D` when `m + (N - 1)*(M - 1) ≤ r`. -/
theorem contDiffOn_bchSwitchedVF {D : Set E} (hD : IsOpen D) {m r : ℕ∞ω}
    {M N : ℕ} (α : Fin N → ℝ) (τ : ℝ) {f : Fin N → E → E} (hf : ∀ k, ContDiffOn ℝ r (f k) D)
    (hmr : m + (((N - 1) * (M - 1) : ℕ) : ℕ∞ω) ≤ r) :
    ContDiffOn ℝ m (bchSwitchedVF M α τ f) D := by
  rw [bchSwitchedVF_def]
  refine contDiffOn_bchMultiStepVF hD (fun g hg ↦ ?_) (by simpa using hmr)
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hg; exact (hf k).const_smul (α k * τ)
/-- Real-analyticity of `bchSwitchedVF M α τ f` on open `D`. -/
theorem analyticOnNhd_bchSwitchedVF {D : Set E} (hD : IsOpen D)
    (M : ℕ) {N : ℕ} (α : Fin N → ℝ) (τ : ℝ) {f : Fin N → E → E}
    (hf : ∀ k, AnalyticOnNhd ℝ (f k) D) :
    AnalyticOnNhd ℝ (bchSwitchedVF M α τ f) D :=
  analytic_of_cdω hD <| contDiffOn_bchSwitchedVF hD α τ
    (fun k ↦ (hf k).contDiffOn hD.uniqueDiffOn) le_top

/-- Repaired order-`τ^3` general switching expansion correcting `\eqref{F_general}`
(`L198-206`). -/
def repairedFGeneralOrder3 {N : ℕ} (α : Fin N → ℝ) (τ : ℝ) (f : Fin N → E → E) (x : E) : E :=
  τ • (∑ i : Fin N, α i • f i x) + (τ ^ 2 / 2) •
    (∑ i, ∑ j, if i < j then (α i * α j) • lieBracket ℝ (f i) (f j) x else 0) +
    (τ ^ 3 / 12) • (∑ i, ∑ j, if i < j then (α i ^ 2 * α j) •
      lieBracket ℝ (f i) (lieBracket ℝ (f i) (f j)) x else 0) -
    (τ ^ 3 / 12) • (∑ i, ∑ j, if i < j then (α i * α j ^ 2) •
      lieBracket ℝ (f j) (lieBracket ℝ (f i) (f j)) x else 0) +
    (τ ^ 3 / 12) • (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then (α i * α j * α k) •
      (lieBracket ℝ (f i) (lieBracket ℝ (f j) (f k)) x +
        lieBracket ℝ (f j) (lieBracket ℝ (f i) (f k)) x) else 0) -
    (τ ^ 3 / 4) • (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then
      (α i * α j * α k) • lieBracket ℝ (f k) (lieBracket ℝ (f i) (f j)) x else 0)
/-- Definitional expansion of `repairedFGeneralOrder3`. -/
theorem repairedFGeneralOrder3_def {N : ℕ} (α : Fin N → ℝ) (τ : ℝ) (f : Fin N → E → E) :
    repairedFGeneralOrder3 α τ f = fun x ↦ τ • (∑ i : Fin N, α i • f i x) + (τ ^ 2 / 2) •
      (∑ i, ∑ j, if i < j then (α i * α j) • lieBracket ℝ (f i) (f j) x else 0) +
      (τ ^ 3 / 12) • (∑ i, ∑ j, if i < j then (α i ^ 2 * α j) •
        lieBracket ℝ (f i) (lieBracket ℝ (f i) (f j)) x else 0) -
      (τ ^ 3 / 12) • (∑ i, ∑ j, if i < j then (α i * α j ^ 2) •
        lieBracket ℝ (f j) (lieBracket ℝ (f i) (f j)) x else 0) +
      (τ ^ 3 / 12) • (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then (α i * α j * α k) •
        (lieBracket ℝ (f i) (lieBracket ℝ (f j) (f k)) x +
          lieBracket ℝ (f j) (lieBracket ℝ (f i) (f k)) x) else 0) -
      (τ ^ 3 / 4) • (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then
        (α i * α j * α k) • lieBracket ℝ (f k) (lieBracket ℝ (f i) (f j)) x else 0) := by rfl
@[simp] theorem repairedFGeneralOrder3_apply {N : ℕ} (α : Fin N → ℝ) (τ : ℝ)
    (f : Fin N → E → E) (x : E) :
    repairedFGeneralOrder3 α τ f x = τ • (∑ i : Fin N, α i • f i x) + (τ ^ 2 / 2) •
      (∑ i, ∑ j, if i < j then (α i * α j) • lieBracket ℝ (f i) (f j) x else 0) +
      (τ ^ 3 / 12) • (∑ i, ∑ j, if i < j then (α i ^ 2 * α j) •
        lieBracket ℝ (f i) (lieBracket ℝ (f i) (f j)) x else 0) -
      (τ ^ 3 / 12) • (∑ i, ∑ j, if i < j then (α i * α j ^ 2) •
        lieBracket ℝ (f j) (lieBracket ℝ (f i) (f j)) x else 0) +
      (τ ^ 3 / 12) • (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then (α i * α j * α k) •
        (lieBracket ℝ (f i) (lieBracket ℝ (f j) (f k)) x +
          lieBracket ℝ (f j) (lieBracket ℝ (f i) (f k)) x) else 0) -
      (τ ^ 3 / 4) • (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then
        (α i * α j * α k) • lieBracket ℝ (f k) (lieBracket ℝ (f i) (f j)) x else 0) := by rfl

/-- Order-`τ^3` expression printed verbatim in `\eqref{F_general}` (`L198-206`). -/
def printedFGeneralOrder3 {N : ℕ} (α : Fin N → ℝ) (τ : ℝ) (f : Fin N → E → E) (x : E) : E :=
  τ • (∑ i : Fin N, α i • f i x) + (τ ^ 2 / 2) •
    (∑ i, ∑ j, if i < j then (α i * α j) • lieBracket ℝ (f i) (f j) x else 0) +
    (τ ^ 3 / 12) • (∑ i, ∑ j, if i ≠ j then (α i ^ 2 * α j) •
      lieBracket ℝ (f i) (lieBracket ℝ (f i) (f j)) x else 0) -
    (τ ^ 3 / 12) • (∑ i, ∑ j, if i < j then (α i * α j ^ 2) •
      lieBracket ℝ (f j) (lieBracket ℝ (f i) (f j)) x else 0) -
    (τ ^ 3 / 4) • (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then
      (α i * α j * α k) • lieBracket ℝ (f k) (lieBracket ℝ (f i) (f j)) x else 0)
/-- Definitional expansion of `printedFGeneralOrder3`. -/
theorem printedFGeneralOrder3_def {N : ℕ} (α : Fin N → ℝ) (τ : ℝ) (f : Fin N → E → E) :
    printedFGeneralOrder3 α τ f = fun x ↦ τ • (∑ i : Fin N, α i • f i x) + (τ ^ 2 / 2) •
      (∑ i, ∑ j, if i < j then (α i * α j) • lieBracket ℝ (f i) (f j) x else 0) +
      (τ ^ 3 / 12) • (∑ i, ∑ j, if i ≠ j then (α i ^ 2 * α j) •
        lieBracket ℝ (f i) (lieBracket ℝ (f i) (f j)) x else 0) -
      (τ ^ 3 / 12) • (∑ i, ∑ j, if i < j then (α i * α j ^ 2) •
        lieBracket ℝ (f j) (lieBracket ℝ (f i) (f j)) x else 0) -
      (τ ^ 3 / 4) • (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then
        (α i * α j * α k) • lieBracket ℝ (f k) (lieBracket ℝ (f i) (f j)) x else 0) := by rfl
@[simp] theorem printedFGeneralOrder3_apply {N : ℕ} (α : Fin N → ℝ) (τ : ℝ)
    (f : Fin N → E → E) (x : E) :
    printedFGeneralOrder3 α τ f x = τ • (∑ i : Fin N, α i • f i x) + (τ ^ 2 / 2) •
      (∑ i, ∑ j, if i < j then (α i * α j) • lieBracket ℝ (f i) (f j) x else 0) +
      (τ ^ 3 / 12) • (∑ i, ∑ j, if i ≠ j then (α i ^ 2 * α j) •
        lieBracket ℝ (f i) (lieBracket ℝ (f i) (f j)) x else 0) -
      (τ ^ 3 / 12) • (∑ i, ∑ j, if i < j then (α i * α j ^ 2) •
        lieBracket ℝ (f j) (lieBracket ℝ (f i) (f j)) x else 0) -
      (τ ^ 3 / 4) • (∑ i, ∑ j, ∑ k, if i < j ∧ j < k then
        (α i * α j * α k) • lieBracket ℝ (f k) (lieBracket ℝ (f i) (f j)) x else 0) := by rfl

private lemma cd_lb2 {D : Set E} (hD : IsOpen D) {m r : ℕ∞ω} {X Y : E → E}
    (hX : ContDiffOn ℝ r X D) (hY : ContDiffOn ℝ r Y D) (hmr : m + 2 ≤ r) :
    ContDiffOn ℝ m (lieBracket ℝ X Y) D :=
  contDiffOn_vfIteratedBracketRight hD (fs := [X, Y])
    (fun _ hg ↦ by rcases List.mem_cons.1 hg with rfl | hg <;> simp_all)
    (le_trans (add_le_add_right (by norm_num) m) hmr)
private lemma cd_lb3 {D : Set E} (hD : IsOpen D) {m r : ℕ∞ω} {X Y Z : E → E}
    (hX : ContDiffOn ℝ r X D) (hY : ContDiffOn ℝ r Y D) (hZ : ContDiffOn ℝ r Z D)
    (hmr : m + 2 ≤ r) : ContDiffOn ℝ m (lieBracket ℝ X (lieBracket ℝ Y Z)) D :=
  contDiffOn_vfIteratedBracketRight hD (fs := [X, Y, Z]) (fun _ hg ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> assumption) hmr
private lemma cd_sum2 {D : Set E} {m : ℕ∞ω} {N : ℕ} (s : ℝ) (P : Fin N → Fin N → Prop)
    [DecidableRel P] (c : Fin N → Fin N → ℝ) (g : Fin N → Fin N → E → E)
    (hg : ∀ i j, ContDiffOn ℝ m (g i j) D) :
    ContDiffOn ℝ m (fun x ↦ s • ∑ i, ∑ j, if P i j then c i j • g i j x else 0) D :=
  (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ by
    split_ifs; exacts [(hg i j).const_smul _, contDiffOn_const]).const_smul s
private lemma cd_sum3 {D : Set E} {m : ℕ∞ω} {N : ℕ} (s : ℝ) (P : Fin N → Fin N → Fin N → Prop)
    [∀ i j k, Decidable (P i j k)] (c : Fin N → Fin N → Fin N → ℝ)
    (g : Fin N → Fin N → Fin N → E → E) (hg : ∀ i j k, ContDiffOn ℝ m (g i j k) D) :
    ContDiffOn ℝ m (fun x ↦ s • ∑ i, ∑ j, ∑ k, if P i j k then c i j k • g i j k x else 0)
      D :=
  (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun k _ ↦ by
    split_ifs; exacts [(hg i j k).const_smul _, contDiffOn_const]).const_smul s

/-- `C^m`-regularity of `repairedFGeneralOrder3` on open `D` when `m + 2 ≤ r`. -/
theorem contDiffOn_repairedFGeneralOrder3 {D : Set E} (hD : IsOpen D) {m r : ℕ∞ω}
    {N : ℕ} (α : Fin N → ℝ) (τ : ℝ) {f : Fin N → E → E}
    (hf : ∀ i, ContDiffOn ℝ r (f i) D) (hmr : m + 2 ≤ r) :
    ContDiffOn ℝ m (repairedFGeneralOrder3 α τ f) D := by
  rw [repairedFGeneralOrder3_def]
  have h1 : ContDiffOn ℝ m (fun x ↦ τ • ∑ i : Fin N, α i • f i x) D :=
    (ContDiffOn.sum fun i _ ↦ ((hf i).of_le (le_trans le_self_add hmr)).const_smul _).const_smul _
  exact (((((h1.add (cd_sum2 (τ ^ 2 / 2) (· < ·) (fun i j ↦ α i * α j)
    (fun i j ↦ lieBracket ℝ (f i) (f j)) fun i j ↦ cd_lb2 hD (hf i) (hf j) hmr)).add
    (cd_sum2 (τ ^ 3 / 12) (· < ·) (fun i j ↦ α i ^ 2 * α j)
      (fun i j ↦ lieBracket ℝ (f i) (lieBracket ℝ (f i) (f j)))
      fun i j ↦ cd_lb3 hD (hf i) (hf i) (hf j) hmr)).sub
    (cd_sum2 (τ ^ 3 / 12) (· < ·) (fun i j ↦ α i * α j ^ 2)
      (fun i j ↦ lieBracket ℝ (f j) (lieBracket ℝ (f i) (f j)))
      fun i j ↦ cd_lb3 hD (hf j) (hf i) (hf j) hmr)).add
    (cd_sum3 (τ ^ 3 / 12) (fun i j k ↦ i < j ∧ j < k) (fun i j k ↦ α i * α j * α k)
      (fun i j k x ↦ lieBracket ℝ (f i) (lieBracket ℝ (f j) (f k)) x +
        lieBracket ℝ (f j) (lieBracket ℝ (f i) (f k)) x)
      fun i j k ↦ (cd_lb3 hD (hf i) (hf j) (hf k) hmr).add
        (cd_lb3 hD (hf j) (hf i) (hf k) hmr))).sub
    (cd_sum3 (τ ^ 3 / 4) (fun i j k ↦ i < j ∧ j < k) (fun i j k ↦ α i * α j * α k)
      (fun i j k ↦ lieBracket ℝ (f k) (lieBracket ℝ (f i) (f j)))
      fun i j k ↦ cd_lb3 hD (hf k) (hf i) (hf j) hmr))
/-- Real-analyticity of `repairedFGeneralOrder3` on open `D`. -/
theorem analyticOnNhd_repairedFGeneralOrder3 {D : Set E} (hD : IsOpen D)
    {N : ℕ} (α : Fin N → ℝ) (τ : ℝ) {f : Fin N → E → E} (hf : ∀ i, AnalyticOnNhd ℝ (f i) D) :
    AnalyticOnNhd ℝ (repairedFGeneralOrder3 α τ f) D :=
  analytic_of_cdω hD <| contDiffOn_repairedFGeneralOrder3 hD α τ
    (fun i ↦ (hf i).contDiffOn hD.uniqueDiffOn) (le_top : ω + 2 ≤ ω)

/-- `C^m`-regularity of `printedFGeneralOrder3` on open `D` when `m + 2 ≤ r`. -/
theorem contDiffOn_printedFGeneralOrder3 {D : Set E} (hD : IsOpen D) {m r : ℕ∞ω}
    {N : ℕ} (α : Fin N → ℝ) (τ : ℝ) {f : Fin N → E → E}
    (hf : ∀ i, ContDiffOn ℝ r (f i) D) (hmr : m + 2 ≤ r) :
    ContDiffOn ℝ m (printedFGeneralOrder3 α τ f) D := by
  rw [printedFGeneralOrder3_def]
  have h1 : ContDiffOn ℝ m (fun x ↦ τ • ∑ i : Fin N, α i • f i x) D :=
    (ContDiffOn.sum fun i _ ↦ ((hf i).of_le (le_trans le_self_add hmr)).const_smul _).const_smul _
  exact ((((h1.add (cd_sum2 (τ ^ 2 / 2) (· < ·) (fun i j ↦ α i * α j)
    (fun i j ↦ lieBracket ℝ (f i) (f j)) fun i j ↦ cd_lb2 hD (hf i) (hf j) hmr)).add
    (cd_sum2 (τ ^ 3 / 12) (· ≠ ·) (fun i j ↦ α i ^ 2 * α j)
      (fun i j ↦ lieBracket ℝ (f i) (lieBracket ℝ (f i) (f j)))
      fun i j ↦ cd_lb3 hD (hf i) (hf i) (hf j) hmr)).sub
    (cd_sum2 (τ ^ 3 / 12) (· < ·) (fun i j ↦ α i * α j ^ 2)
      (fun i j ↦ lieBracket ℝ (f j) (lieBracket ℝ (f i) (f j)))
      fun i j ↦ cd_lb3 hD (hf j) (hf i) (hf j) hmr)).sub
    (cd_sum3 (τ ^ 3 / 4) (fun i j k ↦ i < j ∧ j < k) (fun i j k ↦ α i * α j * α k)
      (fun i j k ↦ lieBracket ℝ (f k) (lieBracket ℝ (f i) (f j)))
      fun i j k ↦ cd_lb3 hD (hf k) (hf i) (hf j) hmr))
/-- Real-analyticity of `printedFGeneralOrder3` on open `D`. -/
theorem analyticOnNhd_printedFGeneralOrder3 {D : Set E} (hD : IsOpen D)
    {N : ℕ} (α : Fin N → ℝ) (τ : ℝ) {f : Fin N → E → E} (hf : ∀ i, AnalyticOnNhd ℝ (f i) D) :
    AnalyticOnNhd ℝ (printedFGeneralOrder3 α τ f) D :=
  analytic_of_cdω hD <| contDiffOn_printedFGeneralOrder3 hD α τ
    (fun i ↦ (hf i).contDiffOn hD.uniqueDiffOn) (le_top : ω + 2 ≤ ω)

end VectorFieldBCH

end
end Papers.arxiv_2603_20935
