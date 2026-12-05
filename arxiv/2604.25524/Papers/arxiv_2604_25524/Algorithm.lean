module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: GunSik Min, Youshin Chung, Yujin Kang, Jun
   Heo, "Defect-Adaptive Lattice Surgery on Irregular Boundary Surface-Code Patches",
   arXiv:2604.25524, https://arxiv.org/abs/2604.25524. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25524.Synthesis

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Computable GF(2) Row-Space Solver and Algorithm 1

Constructive GF(2) Gaussian elimination with row-combination certificates and full formalization
of Algorithm 1 (`\label{alg:certified_seam_parity}`, `main.tex:376-400`) from
"Defect-Adaptive Lattice Surgery on Irregular Boundary Surface-Code Patches" (`arXiv:2604.25524`).

## Main definitions

* `Papers.arxiv_2604_25524.GF2Pivot`, `Papers.arxiv_2604_25524.gf2BuildBasis`,
  `Papers.arxiv_2604_25524.gf2SolveRowSpaceOn`, and `Papers.arxiv_2604_25524.gf2SolveRowSpace`:
  computable GF(2) Gaussian-elimination row-space membership solver returning explicit binary
  row-combination certificates.
* `Papers.arxiv_2604_25524.SynthesisOutput`: certified compiler output $(\bm{\alpha},
  \bm{\gamma}, \bm{\beta})$ together with `SynthesisOutput.evalParity`.
* `Papers.arxiv_2604_25524.certifiedSeamParitySynthesisOn` and
  `Papers.arxiv_2604_25524.certifiedSeamParitySynthesis`: computable implementation of
  Algorithm 1 (`main.tex:376-400`).

## Main results

* `Papers.arxiv_2604_25524.gf2SolveRowSpaceOn_sound` and
  `Papers.arxiv_2604_25524.gf2SolveRowSpaceOn_isSome_iff`: soundness and completeness of GF(2)
  Gaussian elimination for row-space membership (`main.tex:341-342`).
* `Papers.arxiv_2604_25524.certifiedSeamParitySynthesisOn_sound`,
  `Papers.arxiv_2604_25524.certifiedSeamParitySynthesisOn_isSome_iff_isSynthesizable`,
  `Papers.arxiv_2604_25524.certifiedSeamParitySynthesisOn_isSome_iff_isExecutable`, and
  `Papers.arxiv_2604_25524.certifiedSeamParitySynthesisOn_eq_none_iff`: full soundness,
  completeness, quantum code-subspace executability, and certified parity-synthesis failure
  semantics of Algorithm 1 (`main.tex:371-400`, Table 2).

## Source correspondence

* `main.tex`, Section 3.3 (`main.tex:341-342`), Section 3.4
  (`main.tex:350-375`), Algorithm 1 (`\label{alg:certified_seam_parity}`, `main.tex:376-400`),
  and Table 2 (`\label{tab:failure_semantics}`, `main.tex:457-472`).
-/

public section

namespace Papers.arxiv_2604_25524

open Matrix Submodule
open InformationTheory.Coding (CSSCode QubitHilbert)

section GF2GaussianElimination

/-- One pivot entry `(pivot, row, coeff)` in a GF(2) echelon basis for a binary matrix `A`. -/
@[ext]
structure GF2Pivot (m Q : Type*) where
  /-- Pivot column coordinate where `row pivot = 1`. -/
  pivot : Q
  /-- Reduced binary row vector. -/
  row : Q → ZMod 2
  /-- Row-combination certificate satisfying `coeff ᵥ* A = row`. -/
  coeff : m → ZMod 2

/-- Find the first coordinate in `cols` where a binary vector `v` takes the value `1`. -/
def findPivot {Q : Type*} (cols : List Q) (v : Q → ZMod 2) : Option Q :=
  cols.find? fun q ↦ decide (v q = 1)

/-- Reduce a `(vector, certificate)` pair against a GF(2) echelon basis `B`. -/
def reduceWithBasis {m Q : Type*} (B : List (GF2Pivot m Q))
    (v : Q → ZMod 2) (w : m → ZMod 2) : (Q → ZMod 2) × (m → ZMod 2) :=
  B.foldl (fun (curV, curW) e ↦
    if curV e.pivot = 1 then (curV + e.row, curW + e.coeff) else (curV, curW)) (v, w)

/-- Insert row `i` of `A` into a GF(2) echelon basis `B` if it is linearly independent of `B`. -/
def gf2InsertRow {m Q : Type*} [DecidableEq m] (cols : List Q)
    (A : Matrix m Q (ZMod 2)) (B : List (GF2Pivot m Q)) (i : m) :
    List (GF2Pivot m Q) :=
  match findPivot cols (reduceWithBasis B (A.row i) (Pi.single i 1)).1 with
  | some p =>
    B ++ [⟨p, (reduceWithBasis B (A.row i) (Pi.single i 1)).1,
      (reduceWithBasis B (A.row i) (Pi.single i 1)).2⟩]
  | none => B

/-- Build a GF(2) echelon basis with row-combination certificates from a matrix `A`. -/
def gf2BuildBasis {m Q : Type*} [DecidableEq m] (rows : List m) (cols : List Q)
    (A : Matrix m Q (ZMod 2)) : List (GF2Pivot m Q) :=
  rows.foldl (gf2InsertRow cols A) []

/-- Solve `c ᵥ* A = target` over `ZMod 2` using Gaussian elimination along `rows` and `cols`,
returning `some c` when solvable and `none` when `target ∉ A.generatedBy`. -/
def gf2SolveRowSpaceOn {m Q : Type*} [DecidableEq m] (rows : List m) (cols : List Q)
    (A : Matrix m Q (ZMod 2)) (target : Q → ZMod 2) : Option (m → ZMod 2) :=
  match findPivot cols (reduceWithBasis (gf2BuildBasis rows cols A) target 0).1 with
  | none => some (reduceWithBasis (gf2BuildBasis rows cols A) target 0).2
  | some _ => none

/-- Computable GF(2) row-space solver specialized to `Fin`-indexed matrices. -/
def gf2SolveRowSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (target : Fin n → ZMod 2) : Option (Fin m → ZMod 2) :=
  gf2SolveRowSpaceOn (List.finRange m) (List.finRange n) A target

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

private lemma fun_add_self {α : Type*} (v : α → ZMod 2) : v + v = 0 :=
  funext fun a ↦ zmod2_add_self (v a)

private lemma findPivot_some {Q : Type*} {cols : List Q} {v : Q → ZMod 2} {p : Q}
    (hp : findPivot cols v = some p) : v p = 1 := by
  have h := List.find?_some hp
  exact of_decide_eq_true h

private lemma eq_zero_of_findPivot_none {Q : Type*} {cols : List Q}
    (hcols : ∀ q : Q, q ∈ cols) {v : Q → ZMod 2} (hnone : findPivot cols v = none) :
    v = 0 := by
  ext q
  have h := List.find?_eq_none.mp hnone q (hcols q)
  have hne : v q ≠ 1 := fun h1 ↦ h (decide_eq_true h1)
  exact (zmod2_eq_zero_or_one (v q)).resolve_right hne

private structure IsGF2EchelonBasis {m Q : Type*} [Fintype m]
    (A : Matrix m Q (ZMod 2)) (B : List (GF2Pivot m Q)) : Prop where
  coeff_spec : ∀ e ∈ B, e.coeff ᵥ* A = e.row
  pivot_one : ∀ e ∈ B, e.row e.pivot = 1
  later_zero : B.Pairwise fun e₁ e₂ ↦ e₂.row e₁.pivot = 0

private lemma reduceWithBasis_nil {m Q : Type*} (v : Q → ZMod 2) (w : m → ZMod 2) :
    reduceWithBasis ([] : List (GF2Pivot m Q)) v w = (v, w) := rfl

private lemma reduceWithBasis_cons {m Q : Type*} (e : GF2Pivot m Q) (rest : List (GF2Pivot m Q))
    (v : Q → ZMod 2) (w : m → ZMod 2) :
    reduceWithBasis (e :: rest) v w =
      reduceWithBasis rest
        (if v e.pivot = 1 then v + e.row else v)
        (if v e.pivot = 1 then w + e.coeff else w) := by
  simp only [reduceWithBasis, List.foldl_cons]
  split_ifs <;> rfl

private lemma reduceWithBasis_preserves_zero_at {m Q : Type*} (B : List (GF2Pivot m Q))
    (q : Q) (hB : ∀ e ∈ B, e.row q = 0) (v : Q → ZMod 2) (w : m → ZMod 2) (hv : v q = 0) :
    (reduceWithBasis B v w).1 q = 0 := by
  induction B generalizing v w with
  | nil => exact hv
  | cons e rest ih =>
    rw [reduceWithBasis_cons]
    refine ih (fun e' he' ↦ hB e' (List.mem_cons_of_mem e he')) _ _ ?_
    split_ifs
    · simp [hv, hB e List.mem_cons_self]
    · exact hv

private lemma reduceWithBasis_invariant {m Q : Type*} [Fintype m]
    (A : Matrix m Q (ZMod 2)) (B : List (GF2Pivot m Q)) (hB : IsGF2EchelonBasis A B)
    (v : Q → ZMod 2) (w : m → ZMod 2) :
    (reduceWithBasis B v w).2 ᵥ* A + (reduceWithBasis B v w).1 = w ᵥ* A + v := by
  induction B generalizing v w with
  | nil => rfl
  | cons e rest ih =>
    have hrest : IsGF2EchelonBasis A rest :=
      ⟨fun e' he' ↦ hB.coeff_spec e' (List.mem_cons_of_mem e he'),
       fun e' he' ↦ hB.pivot_one e' (List.mem_cons_of_mem e he'),
       (List.pairwise_cons.mp hB.later_zero).2⟩
    rw [reduceWithBasis_cons]
    rw [ih hrest]
    split_ifs
    · rw [Matrix.add_vecMul, hB.coeff_spec e List.mem_cons_self]
      ext q
      simp only [Pi.add_apply]
      calc (w ᵥ* A) q + e.row q + (v q + e.row q)
          = (w ᵥ* A) q + v q + (e.row q + e.row q) := by ring
        _ = (w ᵥ* A) q + v q := by rw [zmod2_add_self, add_zero]
    · rfl

private lemma reduceWithBasis_pivot_zero {m Q : Type*} [Fintype m]
    (A : Matrix m Q (ZMod 2)) (B : List (GF2Pivot m Q)) (hB : IsGF2EchelonBasis A B)
    (v : Q → ZMod 2) (w : m → ZMod 2) :
    ∀ e ∈ B, (reduceWithBasis B v w).1 e.pivot = 0 := by
  induction B generalizing v w with
  | nil => intro e he; cases he
  | cons e rest ih =>
    have hpair := List.pairwise_cons.mp hB.later_zero
    have hrest : IsGF2EchelonBasis A rest :=
      ⟨fun e' he' ↦ hB.coeff_spec e' (List.mem_cons_of_mem e he'),
       fun e' he' ↦ hB.pivot_one e' (List.mem_cons_of_mem e he'),
       hpair.2⟩
    rw [reduceWithBasis_cons]
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | hmem
    · refine reduceWithBasis_preserves_zero_at rest e'.pivot hpair.1 _ _ ?_
      split_ifs with h1
      · simp [h1, hB.pivot_one e' List.mem_cons_self, zmod2_add_self]
      · exact (zmod2_eq_zero_or_one (v e'.pivot)).resolve_right h1
    · exact ih hrest _ _ e' hmem

private lemma reduceWithBasis_diff_mem_span {m Q : Type*} (B : List (GF2Pivot m Q))
    (S : Submodule (ZMod 2) (Q → ZMod 2)) (hS : ∀ e ∈ B, e.row ∈ S)
    (v : Q → ZMod 2) (w : m → ZMod 2) :
    (reduceWithBasis B v w).1 + v ∈ S := by
  induction B generalizing v w with
  | nil =>
    rw [reduceWithBasis_nil, fun_add_self]
    exact S.zero_mem
  | cons e rest ih =>
    rw [reduceWithBasis_cons]
    by_cases h1 : v e.pivot = 1
    · simp only [h1, ↓reduceIte]
      have hih := ih (fun e' he' ↦ hS e' (List.mem_cons_of_mem e he')) (v + e.row) (w + e.coeff)
      have hadd := S.add_mem hih (hS e List.mem_cons_self)
      convert hadd using 1
      ext q
      simp only [Pi.add_apply]
      calc (reduceWithBasis rest (v + e.row) (w + e.coeff)).1 q + v q
          = (reduceWithBasis rest (v + e.row) (w + e.coeff)).1 q + v q +
              (e.row q + e.row q) := by rw [zmod2_add_self, add_zero]
        _ = (reduceWithBasis rest (v + e.row) (w + e.coeff)).1 q + (v q + e.row q) +
              e.row q := by ring
    · simp only [h1, ↓reduceIte]
      exact ih (fun e' he' ↦ hS e' (List.mem_cons_of_mem e he')) v w

private def basisRowSpan {m Q : Type*} (B : List (GF2Pivot m Q)) :
    Submodule (ZMod 2) (Q → ZMod 2) :=
  Submodule.span (ZMod 2) ((fun e : GF2Pivot m Q ↦ e.row) '' {e | e ∈ B})

private lemma basisRowSpan_mono {m Q : Type*} {B₁ B₂ : List (GF2Pivot m Q)}
    (hsub : ∀ e ∈ B₁, e ∈ B₂) :
    basisRowSpan B₁ ≤ basisRowSpan B₂ := by
  refine Submodule.span_mono ?_
  rintro _ ⟨e, he, rfl⟩
  exact ⟨e, hsub e he, rfl⟩

private lemma eq_zero_of_mem_basisRowSpan_of_pivots_zero {m Q : Type*} [Fintype m]
    (A : Matrix m Q (ZMod 2)) (B : List (GF2Pivot m Q)) (hB : IsGF2EchelonBasis A B)
    {rem : Q → ZMod 2} (hmem : rem ∈ basisRowSpan B)
    (hzero : ∀ e ∈ B, rem e.pivot = 0) :
    rem = 0 := by
  induction B generalizing rem with
  | nil =>
    have hempty : ((fun e : GF2Pivot m Q ↦ e.row) '' {e | e ∈ ([] : List (GF2Pivot m Q))}) = ∅ := by
      ext x; simp
    rw [basisRowSpan, hempty, Submodule.span_empty, Submodule.mem_bot] at hmem
    exact hmem
  | cons e rest ih =>
    have hpair := List.pairwise_cons.mp hB.later_zero
    have hrest : IsGF2EchelonBasis A rest :=
      ⟨fun e' he' ↦ hB.coeff_spec e' (List.mem_cons_of_mem e he'),
       fun e' he' ↦ hB.pivot_one e' (List.mem_cons_of_mem e he'),
       hpair.2⟩
    have hset : ((fun x : GF2Pivot m Q ↦ x.row) '' {x | x ∈ e :: rest}) =
        insert e.row ((fun x : GF2Pivot m Q ↦ x.row) '' {x | x ∈ rest}) := by
      ext r
      simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff]
      constructor
      · rintro ⟨x, rfl | hx, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨x, hx, rfl⟩
      · rintro (rfl | ⟨x, hx, rfl⟩)
        · exact ⟨e, Or.inl rfl, rfl⟩
        · exact ⟨x, Or.inr hx, rfl⟩
    rw [basisRowSpan, hset, Submodule.mem_span_insert] at hmem
    obtain ⟨a, u, hu, hrem_eq⟩ := hmem
    have hu_zero : u e.pivot = 0 := by
      refine Submodule.span_induction ?_ rfl ?_ ?_ hu
      · rintro _ ⟨x, hx, rfl⟩
        exact hpair.1 x hx
      · intro x y _ _ hx hy
        simp [hx, hy]
      · intro c x _ hx
        simp [hx]
    have ha_zero : a = 0 := by
      have hp := congrFun hrem_eq e.pivot
      rw [hzero e List.mem_cons_self] at hp
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hB.pivot_one e List.mem_cons_self, mul_one, hu_zero, add_zero] at hp
      exact hp.symm
    have hrem_u : rem = u := by
      rw [hrem_eq, ha_zero, zero_smul, zero_add]
    exact ih hrest (hrem_u ▸ hu) (fun e' he' ↦ hzero e' (List.mem_cons_of_mem e he'))

private lemma gf2InsertRow_spec {m Q : Type*} [Fintype m] [DecidableEq m]
    (cols : List Q) (hcols : ∀ q : Q, q ∈ cols) (A : Matrix m Q (ZMod 2))
    (B : List (GF2Pivot m Q)) (hB : IsGF2EchelonBasis A B) (i : m) :
    IsGF2EchelonBasis A (gf2InsertRow cols A B i) ∧
      basisRowSpan B ≤ basisRowSpan (gf2InsertRow cols A B i) ∧
      A.row i ∈ basisRowSpan (gf2InsertRow cols A B i) := by
  have hsingle : (Pi.single i (1 : ZMod 2)) ᵥ* A = A.row i := by
    ext q
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  have hinv := reduceWithBasis_invariant A B hB (A.row i) (Pi.single i 1)
  have hpiv_zero := reduceWithBasis_pivot_zero A B hB (A.row i) (Pi.single i 1)
  have hdiff_B : (reduceWithBasis B (A.row i) (Pi.single i 1)).1 + A.row i ∈ basisRowSpan B :=
    reduceWithBasis_diff_mem_span B (basisRowSpan B)
      (fun e he ↦ Submodule.subset_span ⟨e, he, rfl⟩) (A.row i) (Pi.single i 1)
  unfold gf2InsertRow
  generalize hred : reduceWithBasis B (A.row i) (Pi.single i 1) = red at hinv hpiv_zero hdiff_B ⊢
  rcases red with ⟨v', c'⟩
  have hcoeff_eq : c' ᵥ* A = v' := by
    rw [hsingle, fun_add_self] at hinv
    ext q
    have hq := congrFun hinv q
    simp only [Pi.add_apply, Pi.zero_apply] at hq
    have hiff : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
    exact (hiff _ _).mp hq
  cases hfind : findPivot cols v' with
  | none =>
    have hv0 : v' = 0 := eq_zero_of_findPivot_none hcols hfind
    rw [hv0, zero_add] at hdiff_B
    exact ⟨hB, le_rfl, hdiff_B⟩
  | some p =>
    let B' : List (GF2Pivot m Q) := B ++ [⟨p, v', c'⟩]
    have hp1 : v' p = 1 := findPivot_some hfind
    have hB' : IsGF2EchelonBasis A B' := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with heB | heNew
        · exact hB.coeff_spec e heB
        · rcases List.mem_singleton.mp heNew with rfl
          exact hcoeff_eq
      · intro e he
        rcases List.mem_append.mp he with heB | heNew
        · exact hB.pivot_one e heB
        · rcases List.mem_singleton.mp heNew with rfl
          exact hp1
      · rw [List.pairwise_append]
        refine ⟨hB.later_zero, List.pairwise_singleton _ _, ?_⟩
        intro e₁ he₁ e₂ he₂
        rcases List.mem_singleton.mp he₂ with rfl
        exact hpiv_zero e₁ he₁
    have hmono : basisRowSpan B ≤ basisRowSpan B' :=
      basisRowSpan_mono fun e he ↦ List.mem_append_left _ he
    have hv'_mem : v' ∈ basisRowSpan B' :=
      Submodule.subset_span ⟨⟨p, v', c'⟩, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
    have hrow_mem : A.row i ∈ basisRowSpan B' := by
      have hdiff' : v' + A.row i ∈ basisRowSpan B' := hmono hdiff_B
      have hadd : v' + (v' + A.row i) ∈ basisRowSpan B' :=
        Submodule.add_mem (basisRowSpan B') hv'_mem hdiff'
      have heq : A.row i = v' + (v' + A.row i) := by
        ext q
        simp only [Pi.add_apply]
        calc A.row i q = (v' q + v' q) + A.row i q := by rw [zmod2_add_self, zero_add]
          _ = v' q + (v' q + A.row i q) := by ring
      rw [heq]
      exact hadd
    exact ⟨hB', hmono, hrow_mem⟩

private lemma gf2BuildBasis_spec {m Q : Type*} [Fintype m] [DecidableEq m]
    (rows : List m) (cols : List Q) (hcols : ∀ q : Q, q ∈ cols)
    (A : Matrix m Q (ZMod 2)) :
    IsGF2EchelonBasis A (gf2BuildBasis rows cols A) ∧
      ∀ i ∈ rows, A.row i ∈ basisRowSpan (gf2BuildBasis rows cols A) := by
  suffices h : ∀ (init : List (GF2Pivot m Q)), IsGF2EchelonBasis A init →
      IsGF2EchelonBasis A (rows.foldl (gf2InsertRow cols A) init) ∧
        basisRowSpan init ≤ basisRowSpan (rows.foldl (gf2InsertRow cols A) init) ∧
        ∀ i ∈ rows, A.row i ∈ basisRowSpan (rows.foldl (gf2InsertRow cols A) init) by
    have h0 : IsGF2EchelonBasis A ([] : List (GF2Pivot m Q)) :=
      { coeff_spec := fun _ h ↦ nomatch h
        pivot_one := fun _ h ↦ nomatch h
        later_zero := List.Pairwise.nil }
    have res := h [] h0
    exact ⟨res.1, res.2.2⟩
  induction rows with
  | nil =>
    intro init hinit
    exact ⟨hinit, le_rfl, fun _ h ↦ nomatch h⟩
  | cons r rs ih =>
    intro init hinit
    rw [List.foldl_cons]
    have hins := gf2InsertRow_spec cols hcols A init hinit r
    have hrec := ih (gf2InsertRow cols A init r) hins.1
    refine ⟨hrec.1, hins.2.1.trans hrec.2.1, fun i hi ↦ ?_⟩
    rcases List.mem_cons.mp hi with rfl | hrs
    · exact hrec.2.1 hins.2.2
    · exact hrec.2.2 i hrs

/-- **Soundness of GF(2) Gaussian elimination** (`main.tex:341-342`):
whenever `gf2SolveRowSpaceOn` returns `some c`, the returned selector satisfies
`c ᵥ* A = target`. -/
theorem gf2SolveRowSpaceOn_sound {m Q : Type*} [Fintype m] [DecidableEq m]
    (rows : List m) (cols : List Q) (hcols : ∀ q : Q, q ∈ cols)
    (A : Matrix m Q (ZMod 2)) (target : Q → ZMod 2) {c : m → ZMod 2}
    (hsol : gf2SolveRowSpaceOn rows cols A target = some c) :
    c ᵥ* A = target := by
  have hB := (gf2BuildBasis_spec rows cols hcols A).1
  unfold gf2SolveRowSpaceOn at hsol
  cases hfind : findPivot cols (reduceWithBasis (gf2BuildBasis rows cols A) target 0).1 with
  | some p =>
    rw [hfind] at hsol
    cases hsol
  | none =>
    rw [hfind] at hsol
    injection hsol with hc
    have hrem0 : (reduceWithBasis (gf2BuildBasis rows cols A) target 0).1 = 0 :=
      eq_zero_of_findPivot_none hcols hfind
    have hinv := reduceWithBasis_invariant A (gf2BuildBasis rows cols A) hB target 0
    rw [Matrix.zero_vecMul, zero_add, hrem0, add_zero, hc] at hinv
    exact hinv

/-- **Completeness of GF(2) Gaussian elimination** (`main.tex:341-342`):
when `rows` covers `m` and `cols` covers `Q`, `gf2SolveRowSpaceOn` returns `some _` if and only if
`target ∈ A.generatedBy` (equivalently `∃ c, c ᵥ* A = target`). -/
theorem gf2SolveRowSpaceOn_isSome_iff {m Q : Type*} [Fintype m] [DecidableEq m]
    (rows : List m) (hrows : ∀ i : m, i ∈ rows)
    (cols : List Q) (hcols : ∀ q : Q, q ∈ cols)
    (A : Matrix m Q (ZMod 2)) (target : Q → ZMod 2) :
    (gf2SolveRowSpaceOn rows cols A target).isSome ↔ target ∈ A.generatedBy := by
  constructor
  · intro hsome
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
    exact Matrix.mem_generatedBy_iff.mpr ⟨c, gf2SolveRowSpaceOn_sound rows cols hcols A target hc⟩
  · intro hmem
    have hspec := gf2BuildBasis_spec rows cols hcols A
    set B := gf2BuildBasis rows cols A
    have hA_le : A.generatedBy ≤ basisRowSpan B := by
      rw [Matrix.generatedBy_le_iff]
      intro i
      exact hspec.2 i (hrows i)
    have ht_mem : target ∈ basisRowSpan B := hA_le hmem
    have hdiff : (reduceWithBasis B target 0).1 + target ∈ basisRowSpan B :=
      reduceWithBasis_diff_mem_span B (basisRowSpan B)
        (fun e he ↦ Submodule.subset_span ⟨e, he, rfl⟩) target 0
    have hrem_mem : (reduceWithBasis B target 0).1 ∈ basisRowSpan B := by
      have hadd := (basisRowSpan B).add_mem hdiff ht_mem
      have heq : (reduceWithBasis B target 0).1 =
          ((reduceWithBasis B target 0).1 + target) + target := by
        ext q
        simp only [Pi.add_apply]
        calc (reduceWithBasis B target 0).1 q
            = (reduceWithBasis B target 0).1 q + (target q + target q) := by
                rw [zmod2_add_self, add_zero]
          _ = (reduceWithBasis B target 0).1 q + target q + target q := by ring
      rw [heq]
      exact hadd
    have hrem_zero : (reduceWithBasis B target 0).1 = 0 :=
      eq_zero_of_mem_basisRowSpan_of_pivots_zero A B hspec.1 hrem_mem
        (reduceWithBasis_pivot_zero A B hspec.1 target 0)
    have hfind : findPivot cols (reduceWithBasis B target 0).1 = none := by
      rw [hrem_zero, findPivot, List.find?_eq_none]
      intro q _
      simp only [Pi.zero_apply, decide_eq_true_eq]
      exact zero_ne_one
    unfold gf2SolveRowSpaceOn
    rw [show findPivot cols (reduceWithBasis (gf2BuildBasis rows cols A) target 0).1 = none
      from hfind]
    rfl

/-- Soundness of `gf2SolveRowSpace` on `Fin`-indexed binary matrices. -/
theorem gf2SolveRowSpace_sound {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (target : Fin n → ZMod 2) {c : Fin m → ZMod 2}
    (hsol : gf2SolveRowSpace A target = some c) :
    c ᵥ* A = target :=
  gf2SolveRowSpaceOn_sound (List.finRange m) (List.finRange n) List.mem_finRange A target hsol

/-- Completeness of `gf2SolveRowSpace` on `Fin`-indexed binary matrices. -/
theorem gf2SolveRowSpace_isSome_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (target : Fin n → ZMod 2) :
    (gf2SolveRowSpace A target).isSome ↔ target ∈ A.generatedBy :=
  gf2SolveRowSpaceOn_isSome_iff (List.finRange m) List.mem_finRange
    (List.finRange n) List.mem_finRange A target

end GF2GaussianElimination

section Algorithm1

/-- Certified output returned by Algorithm 1 (`\label{alg:certified_seam_parity}`,
`main.tex:376-400`) when parity synthesis succeeds: seam selector $\bm{\alpha}$, separated-state
constraint selector $\bm{\gamma}$, and raw gauge-outcome selector
$\bm{\beta} = \widetilde{O}_P^\top \bm{\alpha}$. -/
@[ext]
structure SynthesisOutput (mSeam mSep mRaw : Type*) [Fintype mRaw] where
  /-- Certified seam selector $\bm{\alpha}$. -/
  alpha : mSeam → ZMod 2
  /-- Separated-state same-type constraint selector $\bm{\gamma}$. -/
  gamma : mSep → ZMod 2
  /-- Induced raw gauge-outcome selector $\bm{\beta} = \widetilde{O}_P^\top \bm{\alpha}$. -/
  beta : mRaw → ZMod 2

/-- Executable parity-extraction rule $s_{\mathrm{parity}} = \bm{\beta}^\top \bm{s}_P^{[1:T]}$
constructed in Step 8 of Algorithm 1 (`main.tex:394-398`). -/
def SynthesisOutput.evalParity {mSeam mSep mRaw : Type*} [Fintype mRaw]
    (out : SynthesisOutput mSeam mSep mRaw) (sRaw : mRaw → ZMod 2) : ZMod 2 :=
  out.beta ⬝ᵥ sRaw

/-- Formula for `SynthesisOutput.evalParity`. -/
theorem SynthesisOutput.evalParity_eq {mSeam mSep mRaw : Type*} [Fintype mRaw]
    (out : SynthesisOutput mSeam mSep mRaw) (sRaw : mRaw → ZMod 2) :
    out.evalParity sRaw = out.beta ⬝ᵥ sRaw := by rfl

/-- **Algorithm 1 (Certified seam-parity synthesis and executable extraction)**
(`\label{alg:certified_seam_parity}`, `main.tex:376-400`) on an admissible `SeamGrammar` given
explicit enumerations of seam rows, separated-state constraint rows, and active qubits. -/
def certifiedSeamParitySynthesisOn {Q mSeam mSep mOpp mRaw : Type*}
    [Fintype Q] [Fintype mSeam] [Fintype mSep] [Fintype mOpp] [Fintype mRaw]
    [DecidableEq mSeam] [DecidableEq mSep]
    (seamRows : List mSeam) (sepRows : List mSep) (cols : List Q)
    (G : SeamGrammar Q mSeam mSep mOpp mRaw) (target : Q → ZMod 2) :
    Option (SynthesisOutput mSeam mSep mRaw) :=
  match gf2SolveRowSpaceOn (seamRows.map Sum.inl ++ sepRows.map Sum.inr) cols
      (Matrix.fromRows G.seamMatrix G.sepCheck) target with
  | none => none
  | some c => some ⟨c ∘ Sum.inl, c ∘ Sum.inr, G.rawSelector (c ∘ Sum.inl)⟩

/-- Computable Algorithm 1 specialized to `Fin`-indexed seam grammars. -/
def certifiedSeamParitySynthesis {nQ nSeam nSep nOpp nRaw : ℕ}
    (G : SeamGrammar (Fin nQ) (Fin nSeam) (Fin nSep) (Fin nOpp) (Fin nRaw))
    (target : Fin nQ → ZMod 2) :
    Option (SynthesisOutput (Fin nSeam) (Fin nSep) (Fin nRaw)) :=
  certifiedSeamParitySynthesisOn (List.finRange nSeam) (List.finRange nSep) (List.finRange nQ)
    G target

variable {Q mSeam mSep mOpp mRaw : Type*}
  [Fintype Q] [Fintype mSeam] [Fintype mSep] [Fintype mOpp] [Fintype mRaw]
  [DecidableEq mSeam] [DecidableEq mSep]

/-- **Soundness of Algorithm 1** (`\label{alg:certified_seam_parity}`, `main.tex:376-400`):
whenever `certifiedSeamParitySynthesisOn` returns `some out`, the selectors satisfy Eq. (1),
`out.beta = \widetilde{O}_P^\top *ᵥ out.alpha`, `out.evalParity` agrees with the seam-level
inferred parity, `out.beta ᵥ* G_P = out.alpha ᵥ* E_P`, and `out.alpha ᵥ* E_P` commutes with all
retained opposite-type effective constraints. -/
theorem certifiedSeamParitySynthesisOn_sound
    (seamRows : List mSeam) (sepRows : List mSep) (cols : List Q)
    (hcols : ∀ q : Q, q ∈ cols)
    (G : SeamGrammar Q mSeam mSep mOpp mRaw) (target : Q → ZMod 2)
    {out : SynthesisOutput mSeam mSep mRaw}
    (hres : certifiedSeamParitySynthesisOn seamRows sepRows cols G target = some out) :
    out.alpha ᵥ* G.seamMatrix + out.gamma ᵥ* G.sepCheck = target ∧
    out.beta = G.rawSelector out.alpha ∧
    (∀ sRaw : mRaw → ZMod 2,
      out.evalParity sRaw = out.alpha ⬝ᵥ G.inferredSeamOutcomes sRaw) ∧
    out.beta ᵥ* G.rawGaugeMatrix = out.alpha ᵥ* G.seamMatrix ∧
    G.oppCheck *ᵥ (out.alpha ᵥ* G.seamMatrix) = 0 := by
  unfold certifiedSeamParitySynthesisOn at hres
  cases hsol : gf2SolveRowSpaceOn (seamRows.map Sum.inl ++ sepRows.map Sum.inr) cols
      (Matrix.fromRows G.seamMatrix G.sepCheck) target with
  | none =>
    rw [hsol] at hres
    cases hres
  | some c =>
    rw [hsol] at hres
    injection hres with hout
    subst hout
    have hc := gf2SolveRowSpaceOn_sound _ cols hcols _ target hsol
    have hsplit : c = Sum.elim (c ∘ Sum.inl) (c ∘ Sum.inr) := by
      ext x; cases x <;> rfl
    rw [hsplit, Matrix.vecMul_fromRows] at hc
    refine ⟨hc, rfl, fun sRaw ↦ ?_, ?_, G.oppCheck_mulVec_seam_vecMul _⟩
    · rw [SynthesisOutput.evalParity_eq, ← G.executableParity_eq,
        G.executableParity_eq_seam_dotProduct]
    · exact G.rawSelector_vecMul_rawGaugeMatrix _

/-- **Completeness of Algorithm 1 for Eq. (1)**: Algorithm 1 returns `some _` if and only if the
target logical parity is synthesizable (`G.IsSynthesizable target`). -/
theorem certifiedSeamParitySynthesisOn_isSome_iff_isSynthesizable
    (seamRows : List mSeam) (hseam : ∀ i : mSeam, i ∈ seamRows)
    (sepRows : List mSep) (hsep : ∀ j : mSep, j ∈ sepRows)
    (cols : List Q) (hcols : ∀ q : Q, q ∈ cols)
    (G : SeamGrammar Q mSeam mSep mOpp mRaw) (target : Q → ZMod 2) :
    (certifiedSeamParitySynthesisOn seamRows sepRows cols G target).isSome ↔
      G.IsSynthesizable target := by
  have hrows : ∀ x : mSeam ⊕ mSep, x ∈ seamRows.map Sum.inl ++ sepRows.map Sum.inr := by
    intro x
    cases x with
    | inl i => exact List.mem_append_left _ (List.mem_map_of_mem (hseam i))
    | inr j => exact List.mem_append_right _ (List.mem_map_of_mem (hsep j))
  rw [G.isSynthesizable_iff_mem_fromRows,
    ← gf2SolveRowSpaceOn_isSome_iff _ hrows cols hcols (Matrix.fromRows G.seamMatrix G.sepCheck)]
  unfold certifiedSeamParitySynthesisOn
  cases hsol : gf2SolveRowSpaceOn (seamRows.map Sum.inl ++ sepRows.map Sum.inr) cols
      (Matrix.fromRows G.seamMatrix G.sepCheck) target <;> simp

/-- **End-to-end soundness and completeness of Algorithm 1 on a separated CSS code**
(Theorem 1 + Algorithm 1, `main.tex:321-400`): Algorithm 1 succeeds if and only if the target
joint logical parity is physically executable on `C_sep.toStabilizerCode.codeSubspace`. -/
theorem certifiedSeamParitySynthesisOn_isSome_iff_isExecutable {mX mZ : Type*}
    [Fintype mX] [Fintype mZ] [DecidableEq Q]
    (seamRows : List mSeam) (hseam : ∀ i : mSeam, i ∈ seamRows)
    (sepRows : List mSep) (hsep : ∀ j : mSep, j ∈ sepRows)
    (cols : List Q) (hcols : ∀ q : Q, q ∈ cols)
    (G : SeamGrammar Q mSeam mSep mOpp mRaw) (C_sep : CSSCode mX mZ Q)
    (hSep : cssPauliStabilizer C_sep G.pauliType = G.sepCheck.generatedBy)
    (target : Q → ZMod 2) :
    (certifiedSeamParitySynthesisOn seamRows sepRows cols G target).isSome ↔
      G.IsExecutable C_sep target := by
  rw [certifiedSeamParitySynthesisOn_isSome_iff_isSynthesizable seamRows hseam sepRows hsep cols
      hcols G target,
    ← G.certified_realizability C_sep hSep target]

/-- **Certified parity-synthesis failure semantics** (Section 3.4 & Table 2,
`main.tex:371-375, 457-472`): Algorithm 1 returns `none` if and only if no binary selectors satisfy
Eq. (1), certifying unavailability of the requested logical parity within the grammar. -/
theorem certifiedSeamParitySynthesisOn_eq_none_iff
    (seamRows : List mSeam) (hseam : ∀ i : mSeam, i ∈ seamRows)
    (sepRows : List mSep) (hsep : ∀ j : mSep, j ∈ sepRows)
    (cols : List Q) (hcols : ∀ q : Q, q ∈ cols)
    (G : SeamGrammar Q mSeam mSep mOpp mRaw) (target : Q → ZMod 2) :
    certifiedSeamParitySynthesisOn seamRows sepRows cols G target = none ↔
      ¬ G.IsSynthesizable target := by
  rw [← certifiedSeamParitySynthesisOn_isSome_iff_isSynthesizable seamRows hseam sepRows hsep cols
    hcols G target]
  cases certifiedSeamParitySynthesisOn seamRows sepRows cols G target <;> simp

/-- Soundness of `certifiedSeamParitySynthesis` on `Fin`-indexed seam grammars. -/
theorem certifiedSeamParitySynthesis_sound {nQ nSeam nSep nOpp nRaw : ℕ}
    (G : SeamGrammar (Fin nQ) (Fin nSeam) (Fin nSep) (Fin nOpp) (Fin nRaw))
    (target : Fin nQ → ZMod 2)
    {out : SynthesisOutput (Fin nSeam) (Fin nSep) (Fin nRaw)}
    (hres : certifiedSeamParitySynthesis G target = some out) :
    out.alpha ᵥ* G.seamMatrix + out.gamma ᵥ* G.sepCheck = target ∧
    out.beta = G.rawSelector out.alpha ∧
    (∀ sRaw : Fin nRaw → ZMod 2,
      out.evalParity sRaw = out.alpha ⬝ᵥ G.inferredSeamOutcomes sRaw) ∧
    out.beta ᵥ* G.rawGaugeMatrix = out.alpha ᵥ* G.seamMatrix ∧
    G.oppCheck *ᵥ (out.alpha ᵥ* G.seamMatrix) = 0 :=
  certifiedSeamParitySynthesisOn_sound (List.finRange nSeam) (List.finRange nSep)
    (List.finRange nQ) List.mem_finRange G target hres

/-- Completeness of `certifiedSeamParitySynthesis` on `Fin`-indexed seam grammars. -/
theorem certifiedSeamParitySynthesis_isSome_iff_isSynthesizable {nQ nSeam nSep nOpp nRaw : ℕ}
    (G : SeamGrammar (Fin nQ) (Fin nSeam) (Fin nSep) (Fin nOpp) (Fin nRaw))
    (target : Fin nQ → ZMod 2) :
    (certifiedSeamParitySynthesis G target).isSome ↔ G.IsSynthesizable target :=
  certifiedSeamParitySynthesisOn_isSome_iff_isSynthesizable (List.finRange nSeam)
    List.mem_finRange (List.finRange nSep) List.mem_finRange (List.finRange nQ)
    List.mem_finRange G target

/-- End-to-end soundness and completeness of `certifiedSeamParitySynthesis` on a separated CSS
code over `Fin nQ`. -/
theorem certifiedSeamParitySynthesis_isSome_iff_isExecutable {mX mZ : Type*}
    [Fintype mX] [Fintype mZ] {nQ nSeam nSep nOpp nRaw : ℕ}
    (G : SeamGrammar (Fin nQ) (Fin nSeam) (Fin nSep) (Fin nOpp) (Fin nRaw))
    (C_sep : CSSCode mX mZ (Fin nQ))
    (hSep : cssPauliStabilizer C_sep G.pauliType = G.sepCheck.generatedBy)
    (target : Fin nQ → ZMod 2) :
    (certifiedSeamParitySynthesis G target).isSome ↔ G.IsExecutable C_sep target :=
  certifiedSeamParitySynthesisOn_isSome_iff_isExecutable (List.finRange nSeam)
    List.mem_finRange (List.finRange nSep) List.mem_finRange (List.finRange nQ)
    List.mem_finRange G C_sep hSep target

/-- Certified parity-synthesis failure characterization for `certifiedSeamParitySynthesis`. -/
theorem certifiedSeamParitySynthesis_eq_none_iff {nQ nSeam nSep nOpp nRaw : ℕ}
    (G : SeamGrammar (Fin nQ) (Fin nSeam) (Fin nSep) (Fin nOpp) (Fin nRaw))
    (target : Fin nQ → ZMod 2) :
    certifiedSeamParitySynthesis G target = none ↔ ¬ G.IsSynthesizable target :=
  certifiedSeamParitySynthesisOn_eq_none_iff (List.finRange nSeam) List.mem_finRange
    (List.finRange nSep) List.mem_finRange (List.finRange nQ) List.mem_finRange G target

end Algorithm1

end Papers.arxiv_2604_25524
