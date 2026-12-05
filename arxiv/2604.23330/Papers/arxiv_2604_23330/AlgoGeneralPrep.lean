module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bertschinger, Henry Förster, Fabian
   Klute, Irene Parada, Patrick Schnider, Birgit Vogtenhuber, "Bowties and Hourglasses:
   Intersections of Double-Wedges (or Stabbing and Avoiding Line Segments)", arXiv:2604.23330,
   https://arxiv.org/abs/2604.23330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23330.LineArrDCEL

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Double-Wedge Arrangement Preprocessing and Dual-Graph BFS (`O(n²)`)

This module builds the reusable `O(n²)` double-wedge arrangement layer on top of `LineArrDCEL`
for Section 4.2 (Theorem 4.2) and Section 5 (Corollary 5.1) of `arXiv:2604.23330`:

* `dedupWedgeLinesM`: deduplicates the `2n` bounding lines of `n` double-wedges into a
  duplicate-free list `Ls` of length `m ≤ 2n` together with per-line user incidence lists
  `users : Array (List (WedgeLineUser R))` whose total length is `2n`, in `O(n²)` operations.
* `bbox_open_cell_witness_in_box`: every open cell of `𝒜(Ls)` meets `(-xm, xm) × (-ym, ym)`.
* `count_faces_on_arrLine_le`: for each line `i < m`, at most `2 * (m + 3)` faces of a `ValidDCEL`
  have a half-edge on `.arrLine i`.
* `validDCEL_dual_connected`: the dual graph of any `ValidDCEL` is connected.
* `computeFaceCountsM`: computes exact open-cell bowtie and hourglass containment counts for every
  face of `D` via dual-graph BFS in `O(n²)` operations (`eval_computeFaceCountsM`).
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

/-! ### Part 1: Deduplicating double-wedge bounding lines in `O(n²)` -/

/-- One incidence record attaching double-wedge index `w` (of kind `kind`) to a unique line ID,
storing the wedge's other bounding line `otherLine` for `O(1)` transition evaluation. -/
structure WedgeLineUser (R : Type) where
  /-- Index of the double-wedge in the input list. -/
  wedgeIdx : ℕ
  /-- Kind (bowtie or hourglass) of the double-wedge. -/
  kind : WedgeKind
  /-- The other bounding line of this double-wedge. -/
  otherLine : LineData R
  deriving DecidableEq

/-- Pure membership predicate for a double-wedge on an open cell with sign bits `(b₁, b₂)`. -/
@[expose] def wedgeSignSat (k : WedgeKind) (b₁ b₂ : Bool) : Bool :=
  match k with
  | .bowtie => b₁ != b₂
  | .hourglass => b₁ == b₂

@[simp] theorem wedgeSignSat_bowtie (b₁ b₂ : Bool) :
    wedgeSignSat .bowtie b₁ b₂ = (b₁ != b₂) := rfl
@[simp] theorem wedgeSignSat_hourglass (b₁ b₂ : Bool) :
    wedgeSignSat .hourglass b₁ b₂ = (b₁ == b₂) := rfl

theorem faceOpen_mem_doubleWedge_iff {Ls : List NonVerticalLine} {m : ℕ} {xm ym : ℝ}
    {σ : ℕ → Bool} {p : Pt} (hp : cellOpen Ls m xm ym σ p)
    {d : DoubleWedge} {i₁ i₂ : ℕ} (hi₁ : i₁ < m) (hi₂ : i₂ < m)
    (hl₁ : getLine Ls i₁ = d.line₁) (hl₂ : getLine Ls i₂ = d.line₂) :
    (p ∈ d.toSet ↔ wedgeSignSat d.kind (σ i₁) (σ i₂) = true) ∧
    (p ∈ d.toOpenSet ↔ wedgeSignSat d.kind (σ i₁) (σ i₂) = true) := by
  have hs₁ := hp (.arrLine i₁) hi₁
  have hs₂ := hp (.arrLine i₂) hi₂
  simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine, hl₁, hl₂,
        lineSat_iff_eval, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
          NonVerticalLine.toLine2D_c, Line2D.eval_coords] at hs₁ hs₂
  have h1 : (σ i₁ = true → p 1 < d.line₁.eval (p 0)) ∧
      (σ i₁ = false → d.line₁.eval (p 0) < p 1) := by
    cases hb : σ i₁ <;>
      simp only [hb, ↓reduceIte, Bool.false_eq_true, NonVerticalLine.eval_coords] at hs₁ ⊢
    · exact ⟨(fun h ↦ by cases h), fun _ ↦ by linarith⟩
    · exact ⟨fun _ ↦ by linarith, (fun h ↦ by cases h)⟩
  have h2 : (σ i₂ = true → p 1 < d.line₂.eval (p 0)) ∧
      (σ i₂ = false → d.line₂.eval (p 0) < p 1) := by
    cases hb : σ i₂ <;>
      simp only [hb, ↓reduceIte, Bool.false_eq_true, NonVerticalLine.eval_coords] at hs₂ ⊢
    · exact ⟨(fun h ↦ by cases h), fun _ ↦ by linarith⟩
    · exact ⟨fun _ ↦ by linarith, (fun h ↦ by cases h)⟩
  cases hk : d.kind with
  | bowtie =>
    rw [d.mem_toSet_bowtie_iff hk, d.mem_toOpenSet_bowtie_iff hk]
    simp only [wedgeSignSat, DoubleWedge.lowerVal_eq_min, DoubleWedge.upperVal_eq_max]
    cases hb1 : σ i₁ <;> cases hb2 : σ i₂ <;> simp only [hb1, hb2] at h1 h2 ⊢
    · have a := h1.2 trivial; have b := h2.2 trivial
      constructor <;> (constructor <;> intro h)
      · linarith [h.2, max_lt a b]
      · cases h
      · linarith [h.2, max_lt a b]
      · cases h
    · have a := h1.2 trivial; have b := h2.1 trivial
      constructor <;> (constructor <;> intro _)
      · rfl
      · exact ⟨(min_le_left _ _).trans a.le, b.le.trans (le_max_right _ _)⟩
      · rfl
      · exact ⟨lt_of_le_of_lt (min_le_left _ _) a, lt_of_lt_of_le b (le_max_right _ _)⟩
    · have a := h1.1 trivial; have b := h2.2 trivial
      constructor <;> (constructor <;> intro _)
      · rfl
      · exact ⟨(min_le_right _ _).trans b.le, a.le.trans (le_max_left _ _)⟩
      · rfl
      · exact ⟨lt_of_le_of_lt (min_le_right _ _) b, lt_of_lt_of_le a (le_max_left _ _)⟩
    · have a := h1.1 trivial; have b := h2.1 trivial
      constructor <;> (constructor <;> intro h)
      · have : p 1 < min (d.line₁.eval (p 0)) (d.line₂.eval (p 0)) := lt_min a b; linarith [h.1]
      · cases h
      · have : p 1 < min (d.line₁.eval (p 0)) (d.line₂.eval (p 0)) := lt_min a b; linarith [h.1]
      · cases h
  | hourglass =>
    rw [d.mem_toSet_hourglass_iff hk, d.mem_toOpenSet_hourglass_iff hk]
    simp only [wedgeSignSat, DoubleWedge.lowerVal_eq_min, DoubleWedge.upperVal_eq_max]
    cases hb1 : σ i₁ <;> cases hb2 : σ i₂ <;> simp only [hb1, hb2] at h1 h2 ⊢
    · have a := h1.2 trivial; have b := h2.2 trivial
      constructor <;> (constructor <;> intro _)
      · rfl
      · exact Or.inl (max_le a.le b.le)
      · rfl
      · exact Or.inl (max_lt a b)
    · have a := h1.2 trivial; have b := h2.1 trivial
      constructor <;> (constructor <;> intro h)
      · rcases h with h | h
        · linarith [le_max_right (d.line₁.eval (p 0)) (d.line₂.eval (p 0))]
        · linarith [min_le_left (d.line₁.eval (p 0)) (d.line₂.eval (p 0))]
      · cases h
      · rcases h with h | h
        · linarith [le_max_right (d.line₁.eval (p 0)) (d.line₂.eval (p 0))]
        · linarith [min_le_left (d.line₁.eval (p 0)) (d.line₂.eval (p 0))]
      · cases h
    · have a := h1.1 trivial; have b := h2.2 trivial
      constructor <;> (constructor <;> intro h)
      · rcases h with h | h
        · linarith [le_max_left (d.line₁.eval (p 0)) (d.line₂.eval (p 0))]
        · linarith [min_le_right (d.line₁.eval (p 0)) (d.line₂.eval (p 0))]
      · cases h
      · rcases h with h | h
        · linarith [le_max_left (d.line₁.eval (p 0)) (d.line₂.eval (p 0))]
        · linarith [min_le_right (d.line₁.eval (p 0)) (d.line₂.eval (p 0))]
      · cases h
    · have a := h1.1 trivial; have b := h2.1 trivial
      constructor <;> (constructor <;> intro _)
      · rfl
      · exact Or.inr (le_min a.le b.le)
      · rfl
      · exact Or.inr (lt_min a b)

/-- Closed-cell soundness: any point `p` satisfying the unbounded closed inequalities of `σ`
belongs to `d.toSet` whenever `wedgeSignSat d.kind (σ i₁) (σ i₂) = true`. -/
theorem faceClosed_mem_doubleWedge_of_sat {Ls : List NonVerticalLine} {m : ℕ}
    {σ : ℕ → Bool} {p : Pt}
    (hp : ∀ i, i < m → lineSatClosed (σ i) (getLine Ls i).toLine2D p)
    {d : DoubleWedge} {i₁ i₂ : ℕ} (hi₁ : i₁ < m) (hi₂ : i₂ < m)
    (hl₁ : getLine Ls i₁ = d.line₁) (hl₂ : getLine Ls i₂ = d.line₂)
    (hsat : wedgeSignSat d.kind (σ i₁) (σ i₂) = true) :
    p ∈ d.toSet := by
  have hs₁ := hp i₁ hi₁
  have hs₂ := hp i₂ hi₂
  rw [hl₁] at hs₁; rw [hl₂] at hs₂
  simp only [lineSatClosed_iff_eval, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
    NonVerticalLine.toLine2D_c, Line2D.eval_coords] at hs₁ hs₂
  cases hk : d.kind with
  | bowtie =>
    rw [d.mem_toSet_bowtie_iff hk]
    simp only [hk, wedgeSignSat] at hsat
    simp only [DoubleWedge.lowerVal_eq_min, DoubleWedge.upperVal_eq_max,
      NonVerticalLine.eval_coords]
    cases hb1 : σ i₁ <;> cases hb2 : σ i₂ <;> simp only [hb1, hb2, ↓reduceIte,
      Bool.false_eq_true] at hs₁ hs₂ hsat
    · cases hsat
    · exact ⟨(min_le_left _ _).trans (by linarith),
        (by linarith : p 1 ≤ _).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (by linarith),
        (by linarith : p 1 ≤ _).trans (le_max_left _ _)⟩
    · cases hsat
  | hourglass =>
    rw [d.mem_toSet_hourglass_iff hk]
    simp only [hk, wedgeSignSat] at hsat
    simp only [DoubleWedge.lowerVal_eq_min, DoubleWedge.upperVal_eq_max,
      NonVerticalLine.eval_coords]
    cases hb1 : σ i₁ <;> cases hb2 : σ i₂ <;> simp only [hb1, hb2, ↓reduceIte,
      Bool.false_eq_true] at hs₁ hs₂ hsat
    · exact Or.inl (max_le (by linarith) (by linarith))
    · cases hsat
    · cases hsat
    · exact Or.inr (le_min (by linarith) (by linarith))

/-- Linear scan for an equal `(slope, intercept)` line in `lines` starting from index `idx`. -/
def findLineIdxM {R : Type} (ld : LineData R) : ℕ → List (LineData R) → GeomM R (Option ℕ)
  | _, [] => pure none
  | idx, l :: rest => do
    gTick
    let eqA ← gEq l.slope ld.slope
    let eqB ← gEq l.intercept ld.intercept
    if eqA && eqB then pure (some idx)
    else findLineIdxM ld (idx + 1) rest

private theorem eval_findLineIdxM (ℓ : NonVerticalLine) (idx : ℕ) (Ls : List NonVerticalLine) :
    match (findLineIdxM ℓ.toData idx (Ls.map NonVerticalLine.toData)).eval realGeomOracle with
    | none => ℓ ∉ Ls
    | some j => idx ≤ j ∧ j - idx < Ls.length ∧ getLine Ls (j - idx) = ℓ := by
  induction Ls generalizing idx with
  | nil => simp [findLineIdxM]
  | cons a as ih =>
    simp only [List.map_cons, findLineIdxM, eval_bind]
    by_cases hEq : a = ℓ
    · have ha : (gEq a.slope ℓ.slope).eval realGeomOracle = true :=
        (eval_gEq_eq_true _ _).2 (congrArg NonVerticalLine.slope hEq)
      have hb : (gEq a.intercept ℓ.intercept).eval realGeomOracle = true :=
        (eval_gEq_eq_true _ _).2 (congrArg NonVerticalLine.intercept hEq)
      simp only [NonVerticalLine.toData_slope, NonVerticalLine.toData_intercept, ha, hb,
        Bool.and_self, ↓reduceIte, eval_pure]
      exact ⟨le_rfl, by simp, by simp [hEq]⟩
    · have hfalse : ((gEq a.slope ℓ.slope).eval realGeomOracle &&
          (gEq a.intercept ℓ.intercept).eval realGeomOracle) = false := by
        cases h1 : (gEq a.slope ℓ.slope).eval realGeomOracle
        · rfl
        · cases h2 : (gEq a.intercept ℓ.intercept).eval realGeomOracle
          · rfl
          · exfalso; apply hEq
            exact NonVerticalLine.ext ((eval_gEq_eq_true _ _).1 h1) ((eval_gEq_eq_true _ _).1 h2)
      have hfalse' : ((gEq a.toData.slope ℓ.toData.slope).eval realGeomOracle &&
          (gEq a.toData.intercept ℓ.toData.intercept).eval realGeomOracle) = false := hfalse
      simp only [hfalse', Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (idx + 1)
      cases hres : (findLineIdxM ℓ.toData (idx + 1) (as.map NonVerticalLine.toData)).eval
          realGeomOracle with
      | none =>
        rw [hres] at hrec
        intro hm
        rcases List.mem_cons.1 hm with rfl | hmem
        · exact hEq rfl
        · exact hrec hmem
      | some j =>
        rw [hres] at hrec
        obtain ⟨hj1, hj2, hj3⟩ := hrec
        refine ⟨by omega, by simp; omega, ?_⟩
        have hsub : j - idx = (j - (idx + 1)) + 1 := by omega
        rw [hsub]
        simpa using hj3

private theorem countQueries_findLineIdxM_le (ld : LineData ℝ) (idx : ℕ) (xs : List (LineData ℝ)) :
    (findLineIdxM ld idx xs).countQueries realGeomOracle ≤ 3 * xs.length := by
  induction xs generalizing idx with
  | nil => simp [findLineIdxM]
  | cons a as ih =>
    simp only [findLineIdxM, countQueries_bind, countQueries_gTick, countQueries_gEq,
      List.length_cons]
    split_ifs
    · simp only [countQueries_pure]; omega
    · have := ih (idx + 1); omega

/-- Register one incidence `(ld, u)` into `(lines, users)` (appending new unique lines at the end
so existing indices are never invalidated). -/
def registerLineUserM {R : Type} (lines : List (LineData R))
    (users : Array (List (WedgeLineUser R))) (ld : LineData R) (u : WedgeLineUser R) :
    GeomM R (List (LineData R) × Array (List (WedgeLineUser R))) := do
  match ← findLineIdxM ld 0 lines with
  | some i => pure (lines, users.set! i (u :: users[i]!))
  | none => pure (lines ++ [ld], users.push [u])

/-- Deduplicate all bounding lines of `D` and build per-line user incidence lists. -/
def dedupWedgeLinesAuxM {R : Type} (w : ℕ) (lines : List (LineData R))
    (users : Array (List (WedgeLineUser R))) :
    List (DoubleWedgeData R) → GeomM R (List (LineData R) × Array (List (WedgeLineUser R)))
  | [] => pure (lines, users)
  | d :: rest => do
    let l1 : LineData R := ⟨d.a₁, d.b₁⟩
    let l2 : LineData R := ⟨d.a₂, d.b₂⟩
    let (lines1, users1) ← registerLineUserM lines users l1 ⟨w, d.kind, l2⟩
    let (lines2, users2) ← registerLineUserM lines1 users1 l2 ⟨w, d.kind, l1⟩
    dedupWedgeLinesAuxM (w + 1) lines2 users2 rest

/-- Deduplicate the `2n` bounding lines of `D` into `(uniqueLines, users)` in `O(n²)` operations. -/
def dedupWedgeLinesM {R : Type} (D : List (DoubleWedgeData R)) :
    GeomM R (List (LineData R) × Array (List (WedgeLineUser R))) :=
  dedupWedgeLinesAuxM 0 [] #[] D

/-- Invariant describing valid deduplicated lines `Ls` and incidence array `users` for the first
`w` double-wedges of `Dw`. -/
structure DedupValid (Dw : List DoubleWedge) (w : ℕ) (Ls : List NonVerticalLine)
    (users : Array (List (WedgeLineUser ℝ))) : Prop where
  nodup : Ls.Nodup
  len_le : Ls.length ≤ 2 * w
  users_sz : users.size = Ls.length
  sum_len : (users.toList.map List.length).sum = 2 * w
  lines_mem : ∀ j, j < w → ∀ (hjD : j < Dw.length),
    (Dw[j]).line₁ ∈ Ls ∧ (Dw[j]).line₂ ∈ Ls
  users_nodup : ∀ i, i < Ls.length → ((users[i]!).map WedgeLineUser.wedgeIdx).Nodup
  users_iff : ∀ i, i < Ls.length → ∀ u : WedgeLineUser ℝ,
    u ∈ users[i]! ↔
      u.wedgeIdx < w ∧ ∃ (hD : u.wedgeIdx < Dw.length),
        u.kind = (Dw[u.wedgeIdx]).kind ∧
        (((Dw[u.wedgeIdx]).line₁ = getLine Ls i ∧ u.otherLine = (Dw[u.wedgeIdx]).line₂.toData) ∨
         ((Dw[u.wedgeIdx]).line₂ = getLine Ls i ∧ u.otherLine = (Dw[u.wedgeIdx]).line₁.toData))

private theorem array_toList_set!_sum_len {α : Type*} (A : Array (List α)) {i : ℕ}
    (hi : i < A.size) (x : α) :
    ((A.set! i (x :: A[i]!)).toList.map List.length).sum =
      (A.toList.map List.length).sum + 1 := by
  have h1 : (A.set! i (x :: A[i]!)).toList = A.toList.set i (x :: A[i]!) := by
    simp [Array.set!, hi]
  rw [h1]
  have hlen : i < A.toList.length := by simpa using hi
  have haux : ∀ (L : List (List α)) (k : ℕ), k < L.length →
      ((L.set k (x :: L[k]!)).map List.length).sum = (L.map List.length).sum + 1 := by
    intro L
    induction L with
    | nil => intro k hk; simp at hk
    | cons a as ih =>
      intro k hk
      cases k with
      | zero => simp; omega
      | succ k =>
        simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
        have hlt : k < as.length := by simp at hk; omega
        have hget : (a :: as)[k + 1]! = as[k]! := by
          rw [getElem!_pos _ (k + 1) hk, getElem!_pos _ k hlt]; rfl
        rw [hget, ih k hlt]; omega
  have hgetA : A.toList[i]! = A[i]! := by
    rw [getElem!_pos A.toList i hlen, getElem!_pos A i hi]; rfl
  rw [← hgetA]
  exact haux A.toList i hlen

private theorem array_toList_push_sum_len {α : Type*} (A : Array (List α)) (x : α) :
    ((A.push [x]).toList.map List.length).sum = (A.toList.map List.length).sum + 1 := by
  simp [Array.toList_push]

private theorem eval_registerLineUserM_spec (Ls : List NonVerticalLine)
    (users : Array (List (WedgeLineUser ℝ))) (ℓ : NonVerticalLine) (u : WedgeLineUser ℝ)
    (hnd : Ls.Nodup) (hsz : users.size = Ls.length) :
    let res := (registerLineUserM (Ls.map NonVerticalLine.toData) users ℓ.toData u).eval
      realGeomOracle
    ∃ Ls' : List NonVerticalLine,
      res.1 = Ls'.map NonVerticalLine.toData ∧
      Ls'.Nodup ∧
      Ls.length ≤ Ls'.length ∧
      Ls'.length ≤ Ls.length + 1 ∧
      res.2.size = Ls'.length ∧
      (res.2.toList.map List.length).sum = (users.toList.map List.length).sum + 1 ∧
      (∀ i, i < Ls.length → getLine Ls' i = getLine Ls i) ∧
      (∀ x, x ∈ Ls' ↔ x ∈ Ls ∨ x = ℓ) ∧
      (∀ i, i < Ls'.length →
        @ite _ (getLine Ls' i = ℓ) (Classical.propDecidable _)
          (res.2[i]! = u :: (if i < Ls.length then users[i]! else []))
          (i < Ls.length ∧ getLine Ls' i = getLine Ls i ∧ res.2[i]! = users[i]!)) := by
  classical
  intro res
  have hf := eval_findLineIdxM ℓ 0 Ls
  cases hres : (findLineIdxM ℓ.toData 0 (Ls.map NonVerticalLine.toData)).eval realGeomOracle with
  | some j =>
    rw [hres] at hf
    obtain ⟨_, hj_lt, hj_eq⟩ := hf
    simp only [Nat.sub_zero] at hj_lt hj_eq
    refine ⟨Ls, by simp [res, registerLineUserM, hres], hnd, le_rfl, by omega,
      by simp [res, registerLineUserM, hres, hsz], ?_, fun _ _ ↦ rfl, fun x ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [res, registerLineUserM, eval_bind, hres, eval_pure]
      exact array_toList_set!_sum_len users (by omega) u
    · constructor
      · exact Or.inl
      · rintro (hx | rfl)
        · exact hx
        · rw [← hj_eq, getLine_eq_getElem hj_lt]; exact List.getElem_mem hj_lt
    · simp only [res, registerLineUserM, eval_bind, hres, eval_pure]
      by_cases hij : i = j
      · subst hij
        simp only [hj_eq, hi, ↓reduceIte]
        have hltU : i < users.size := by omega
        simp [Array.set!, hltU]
      · have hne : getLine Ls i ≠ ℓ := by
          intro heq
          rw [getLine_eq_getElem hi] at heq; rw [getLine_eq_getElem hj_lt] at hj_eq
          exact hij ((List.Nodup.getElem_inj_iff hnd).1 (heq.trans hj_eq.symm))
        simp only [hne, ↓reduceIte]
        refine ⟨hi, trivial, ?_⟩
        have hltU : i < users.size := by omega
        have hltJ : j < users.size := by omega
        simp [Array.set!, hltU, hltJ, Ne.symm hij]
  | none =>
    rw [hres] at hf
    refine ⟨Ls ++ [ℓ], by simp [res, registerLineUserM, hres], ?_, by simp, by simp,
      by simp [res, registerLineUserM, hres, hsz], ?_, fun i hi ↦ ?_, fun x ↦ by simp,
      fun i hi ↦ ?_⟩
    · rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton _, fun a ha b hb hab ↦ by
        simp only [List.mem_singleton] at hb; subst hb; subst hab; exact hf ha⟩
    · simp only [res, registerLineUserM, eval_bind, hres, eval_pure]
      exact array_toList_push_sum_len users u
    · rw [getLine_eq_getElem (by simp; omega), List.getElem_append_left hi, getLine_eq_getElem hi]
    · simp only [res, registerLineUserM, eval_bind, hres, eval_pure]
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < Ls.length
      · have hget : getLine (Ls ++ [ℓ]) i = getLine Ls i := by
          rw [getLine_eq_getElem (by simp; omega), List.getElem_append_left hlt,
            getLine_eq_getElem hlt]
        have hne : getLine (Ls ++ [ℓ]) i ≠ ℓ := by
          rw [hget, getLine_eq_getElem hlt]; intro heq; exact hf (heq ▸ List.getElem_mem hlt)
        simp only [hne, ↓reduceIte]
        refine ⟨hlt, hget, ?_⟩
        have hltU : i < users.size := by omega
        rw [getElem!_pos _ i (by simp; omega), Array.getElem_push_lt hltU, getElem!_pos _ i hltU]
      · have hieq : i = Ls.length := by omega
        subst hieq
        have hget : getLine (Ls ++ [ℓ]) Ls.length = ℓ := by
          rw [getLine_eq_getElem (by simp), List.getElem_append_right le_rfl]; simp
        simp only [hget, Nat.lt_irrefl, ↓reduceIte]
        simp [← hsz]

private theorem countQueries_registerLineUserM_le (lines : List (LineData ℝ))
    (users : Array (List (WedgeLineUser ℝ))) (ld : LineData ℝ) (u : WedgeLineUser ℝ) :
    (registerLineUserM lines users ld u).countQueries realGeomOracle ≤ 3 * lines.length := by
  simp only [registerLineUserM, countQueries_bind]
  have h1 := countQueries_findLineIdxM_le ld 0 lines
  cases (findLineIdxM ld 0 lines).eval realGeomOracle <;> simp only [countQueries_pure] <;> omega

private theorem eval_dedupWedgeLinesAuxM (Dw : List DoubleWedge) :
    ∀ (w : ℕ), w ≤ Dw.length →
    ∀ (Ls : List NonVerticalLine) (users : Array (List (WedgeLineUser ℝ))),
      DedupValid Dw w Ls users →
      let tail := (Dw.drop w).map DoubleWedge.toData
      let res := (dedupWedgeLinesAuxM w (Ls.map NonVerticalLine.toData) users tail).eval
        realGeomOracle
      (∃ Ls' : List NonVerticalLine,
        res.1 = Ls'.map NonVerticalLine.toData ∧ DedupValid Dw Dw.length Ls' res.2) ∧
      (dedupWedgeLinesAuxM w (Ls.map NonVerticalLine.toData) users tail).countQueries
        realGeomOracle ≤ 12 * (Dw.length - w) * Dw.length := by
  intro w _
  generalize hn : Dw.length - w = rem
  induction rem generalizing w with
  | zero =>
    intro Ls users hV
    have hweq : w = Dw.length := by omega
    subst hweq
    exact ⟨⟨Ls, by simp [dedupWedgeLinesAuxM], by simpa [dedupWedgeLinesAuxM] using hV⟩,
      by simp [dedupWedgeLinesAuxM]⟩
  | succ rem ih =>
    intro Ls users hV
    have hw_lt : w < Dw.length := by omega
    have hdrop : Dw.drop w = Dw[w] :: Dw.drop (w + 1) := List.drop_eq_getElem_cons hw_lt
    set d := Dw[w]
    set u1 : WedgeLineUser ℝ := ⟨w, d.kind, d.line₂.toData⟩
    set u2 : WedgeLineUser ℝ := ⟨w, d.kind, d.line₁.toData⟩
    obtain ⟨Ls1, h1_map, h1_nd, h1_ge, h1_len, h1_sz, h1_sum, h1_pre, h1_mem, h1_usr⟩ :=
      eval_registerLineUserM_spec Ls users d.line₁ u1 hV.nodup hV.users_sz
    set res1 := (registerLineUserM (Ls.map NonVerticalLine.toData) users d.line₁.toData u1).eval
      realGeomOracle
    obtain ⟨Ls2, h2_map, h2_nd, h2_ge, h2_len, h2_sz, h2_sum, h2_pre, h2_mem, h2_usr⟩ :=
      eval_registerLineUserM_spec Ls1 res1.2 d.line₂ u2 h1_nd h1_sz
    set res2 := (registerLineUserM (Ls1.map NonVerticalLine.toData) res1.2 d.line₂.toData u2).eval
      realGeomOracle
    have hdl12 : d.line₁ ≠ d.line₂ := fun h ↦ d.hslope (congrArg NonVerticalLine.slope h)
    -- Helper: `users[i]!` only contains wedge indices `< w`.
    have hw_not_mem_old : ∀ i, i < Ls.length → w ∉ (users[i]!).map WedgeLineUser.wedgeIdx := by
      intro i hi hm
      obtain ⟨u, hu, heq⟩ := List.mem_map.1 hm
      obtain ⟨hlt, _⟩ := (hV.users_iff i hi u).1 hu
      omega
    have hV2 : DedupValid Dw (w + 1) Ls2 res2.2 := by
      refine ⟨h2_nd, by have := hV.len_le; omega, h2_sz, by have := hV.sum_len; omega,
        fun j hj hjD ↦ ?_, fun i hi ↦ ?_, fun i hi u ↦ ?_⟩
      · by_cases hjw : j < w
        · obtain ⟨ha, hb⟩ := hV.lines_mem j hjw hjD
          exact ⟨(h2_mem _).2 (Or.inl ((h1_mem _).2 (Or.inl ha))),
            (h2_mem _).2 (Or.inl ((h1_mem _).2 (Or.inl hb)))⟩
        · have hjeq : j = w := by omega
          subst hjeq
          exact ⟨(h2_mem _).2 (Or.inl ((h1_mem _).2 (Or.inr rfl))),
            (h2_mem _).2 (Or.inr rfl)⟩
      · have h2i := h2_usr i hi
        by_cases h2e : getLine Ls2 i = d.line₂
        · simp only [h2e, ↓reduceIte] at h2i; rw [h2i, List.map_cons, List.nodup_cons]
          by_cases hi1 : i < Ls1.length
          · simp only [hi1, ↓reduceIte]
            have h1i := h1_usr i hi1
            have h1ne : getLine Ls1 i ≠ d.line₁ := fun heq ↦
              hdl12 (heq.symm.trans ((h2_pre i hi1).symm.trans h2e))
            simp only [h1ne, ↓reduceIte] at h1i
            obtain ⟨hi0, _, h1u⟩ := h1i
            rw [h1u]; exact ⟨hw_not_mem_old i hi0, hV.users_nodup i hi0⟩
          · simp [hi1]
        · simp only [h2e, ↓reduceIte] at h2i
          obtain ⟨hi1, _, h2u⟩ := h2i
          rw [h2u]
          have h1i := h1_usr i hi1
          by_cases h1e : getLine Ls1 i = d.line₁
          · simp only [h1e, ↓reduceIte] at h1i; rw [h1i, List.map_cons, List.nodup_cons]
            by_cases hi0 : i < Ls.length
            · simp only [hi0, ↓reduceIte]; exact ⟨hw_not_mem_old i hi0, hV.users_nodup i hi0⟩
            · simp [hi0]
          · simp only [h1e, ↓reduceIte] at h1i
            obtain ⟨hi0, _, h1u⟩ := h1i
            rw [h1u]; exact hV.users_nodup i hi0
      · have h2i := h2_usr i hi
        by_cases h2e : getLine Ls2 i = d.line₂
        · simp only [h2e, ↓reduceIte] at h2i; rw [h2i, List.mem_cons]
          by_cases hi1 : i < Ls1.length
          · simp only [hi1, ↓reduceIte]
            have h1i := h1_usr i hi1
            have h1ne : getLine Ls1 i ≠ d.line₁ := fun heq ↦
              hdl12 (heq.symm.trans ((h2_pre i hi1).symm.trans h2e))
            simp only [h1ne, ↓reduceIte] at h1i
            obtain ⟨hi0, h1g, h1u⟩ := h1i
            rw [h1u, hV.users_iff i hi0 u, ← h1g, ← h2_pre i hi1]
            constructor
            · rintro (rfl | ⟨hw', hD', hk', hls⟩)
              · exact ⟨by dsimp only [u2]; omega, hw_lt, rfl, Or.inr ⟨h2e.symm, rfl⟩⟩
              · exact ⟨by omega, hD', hk', hls⟩
            · rintro ⟨hw', hD', hk', hls⟩
              by_cases hwe : u.wedgeIdx = w
              · left
                rcases hls with ⟨hl, ho⟩ | ⟨hl, ho⟩
                · exfalso; rw [h2e] at hl; apply hdl12
                  have : Dw[u.wedgeIdx] = d := by congr 1
                  rw [this] at hl; exact hl
                · have hd_eq : Dw[u.wedgeIdx] = d := by congr 1
                  rw [hd_eq] at hk' ho
                  cases u; dsimp only at hwe hk' ho; subst hwe hk' ho; rfl
              · exact Or.inr ⟨by omega, hD', hk', hls⟩
          · simp only [hi1, ↓reduceIte]; simp only [List.not_mem_nil, or_false]
            constructor
            · rintro rfl; exact ⟨by dsimp only [u2]; omega, hw_lt, rfl, Or.inr ⟨h2e.symm, rfl⟩⟩
            · rintro ⟨hw', hD', hk', hls⟩
              by_cases hwe : u.wedgeIdx = w
              · rcases hls with ⟨hl, ho⟩ | ⟨hl, ho⟩
                · exfalso; rw [h2e] at hl; apply hdl12
                  have : Dw[u.wedgeIdx] = d := by congr 1
                  rw [this] at hl; exact hl
                · have hd_eq : Dw[u.wedgeIdx] = d := by congr 1
                  rw [hd_eq] at hk' ho
                  cases u; dsimp only at hwe hk' ho; subst hwe hk' ho; rfl
              · exfalso
                obtain ⟨hm1, hm2⟩ := hV.lines_mem u.wedgeIdx (by omega) hD'
                have hd2_in : d.line₂ ∈ Ls1 := by
                  rcases hls with ⟨hl, _⟩ | ⟨hl, _⟩
                  · rw [h2e] at hl; rw [← hl]; exact (h1_mem _).2 (Or.inl hm1)
                  · rw [h2e] at hl; rw [← hl]; exact (h1_mem _).2 (Or.inl hm2)
                obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hd2_in
                have hget2 : getLine Ls2 j = d.line₂ := by
                  rw [h2_pre j hj, getLine_eq_getElem hj, hjeq]
                rw [getLine_eq_getElem hi] at h2e
                rw [getLine_eq_getElem (hj.trans_le h2_ge)] at hget2
                have := (List.Nodup.getElem_inj_iff h2_nd).1 (h2e.trans hget2.symm)
                omega
        · simp only [h2e, ↓reduceIte] at h2i
          obtain ⟨hi1, h2g, h2u⟩ := h2i
          rw [h2u]
          have h1i := h1_usr i hi1
          by_cases h1e : getLine Ls1 i = d.line₁
          · simp only [h1e, ↓reduceIte] at h1i; rw [h1i, List.mem_cons]
            have h2e1 : getLine Ls2 i = d.line₁ := h2g.trans h1e
            by_cases hi0 : i < Ls.length
            · simp only [hi0, hV.users_iff i hi0 u, ← h1_pre i hi0, ← h2g, ↓reduceIte]
              constructor
              · rintro (rfl | ⟨hw', hD', hk', hls⟩)
                · exact ⟨by dsimp only [u1]; omega, hw_lt, rfl, Or.inl ⟨h2e1.symm, rfl⟩⟩
                · exact ⟨by omega, hD', hk', hls⟩
              · rintro ⟨hw', hD', hk', hls⟩
                by_cases hwe : u.wedgeIdx = w
                · left
                  rcases hls with ⟨hl, ho⟩ | ⟨hl, ho⟩
                  · have hd_eq : Dw[u.wedgeIdx] = d := by congr 1
                    rw [hd_eq] at hk' ho
                    cases u; dsimp only at hwe hk' ho; subst hwe hk' ho; rfl
                  · exfalso; rw [h2e1] at hl; apply hdl12
                    have : Dw[u.wedgeIdx] = d := by congr 1
                    rw [this] at hl; exact hl.symm
                · exact Or.inr ⟨by omega, hD', hk', hls⟩
            · simp only [hi0, ↓reduceIte]; simp only [List.not_mem_nil, or_false]
              constructor
              · rintro rfl; exact ⟨by dsimp only [u1]; omega, hw_lt, rfl, Or.inl ⟨h2e1.symm, rfl⟩⟩
              · rintro ⟨hw', hD', hk', hls⟩
                by_cases hwe : u.wedgeIdx = w
                · rcases hls with ⟨hl, ho⟩ | ⟨hl, ho⟩
                  · have hd_eq : Dw[u.wedgeIdx] = d := by congr 1
                    rw [hd_eq] at hk' ho
                    cases u; dsimp only at hwe hk' ho; subst hwe hk' ho; rfl
                  · exfalso; rw [h2e1] at hl; apply hdl12
                    have : Dw[u.wedgeIdx] = d := by congr 1
                    rw [this] at hl; exact hl.symm
                · exfalso
                  obtain ⟨hm1, hm2⟩ := hV.lines_mem u.wedgeIdx (by omega) hD'
                  have hd1_in : d.line₁ ∈ Ls := by
                    rcases hls with ⟨hl, _⟩ | ⟨hl, _⟩
                    · rw [h2e1] at hl; rwa [← hl]
                    · rw [h2e1] at hl; rwa [← hl]
                  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hd1_in
                  have hget1 : getLine Ls1 j = d.line₁ := by
                    rw [h1_pre j hj, getLine_eq_getElem hj, hjeq]
                  rw [getLine_eq_getElem hi1] at h1e
                  rw [getLine_eq_getElem (hj.trans_le h1_ge)] at hget1
                  have := (List.Nodup.getElem_inj_iff h1_nd).1 (h1e.trans hget1.symm)
                  omega
          · simp only [h1e, ↓reduceIte] at h1i
            obtain ⟨hi0, h1g, h1u⟩ := h1i
            rw [h1u, hV.users_iff i hi0 u, ← h1g, ← h2g]
            constructor
            · rintro ⟨hw', hD', hk', hls⟩; exact ⟨by omega, hD', hk', hls⟩
            · rintro ⟨hw', hD', hk', hls⟩
              by_cases hwe : u.wedgeIdx = w
              · exfalso
                have hd_eq : Dw[u.wedgeIdx] = d := by congr 1
                rw [hd_eq] at hls
                rcases hls with ⟨hl, _⟩ | ⟨hl, _⟩
                · exact h1e (h2g.symm.trans hl.symm)
                · exact h2e hl.symm
              · exact ⟨by omega, hD', hk', hls⟩
    obtain ⟨hrec_ex, hrec_q⟩ := ih (w + 1) (by omega) (by omega) Ls2 res2.2 hV2
    have hstep_ev : (dedupWedgeLinesAuxM w (Ls.map NonVerticalLine.toData) users
        ((Dw.drop w).map DoubleWedge.toData)).eval realGeomOracle =
        (dedupWedgeLinesAuxM (w + 1) (Ls2.map NonVerticalLine.toData) res2.2
          ((Dw.drop (w + 1)).map DoubleWedge.toData)).eval realGeomOracle := by
      rw [hdrop, List.map_cons, dedupWedgeLinesAuxM, eval_bind]
      change (registerLineUserM res1.1 res1.2 d.line₂.toData u2 >>= fun p ↦
        dedupWedgeLinesAuxM (w + 1) p.1 p.2 ((Dw.drop (w + 1)).map DoubleWedge.toData)).eval
        realGeomOracle = _
      rw [h1_map, eval_bind]
      change (dedupWedgeLinesAuxM (w + 1) res2.1 res2.2
        ((Dw.drop (w + 1)).map DoubleWedge.toData)).eval realGeomOracle = _
      rw [h2_map]
    refine ⟨by rw [hstep_ev]; exact hrec_ex, ?_⟩
    rw [hdrop, List.map_cons, dedupWedgeLinesAuxM, countQueries_bind]
    have hq1 := countQueries_registerLineUserM_le (Ls.map NonVerticalLine.toData) users
      d.line₁.toData u1
    have hq2 := countQueries_registerLineUserM_le (Ls1.map NonVerticalLine.toData) res1.2
      d.line₂.toData u2
    rw [List.length_map] at hq1 hq2
    change (registerLineUserM (Ls.map NonVerticalLine.toData) users d.line₁.toData u1).countQueries
        realGeomOracle +
      (registerLineUserM res1.1 res1.2 d.line₂.toData u2 >>= fun p ↦
        dedupWedgeLinesAuxM (w + 1) p.1 p.2 ((Dw.drop (w + 1)).map DoubleWedge.toData)).countQueries
        realGeomOracle ≤ _
    rw [h1_map, countQueries_bind]
    change (registerLineUserM (Ls.map NonVerticalLine.toData) users d.line₁.toData u1).countQueries
        realGeomOracle +
      ((registerLineUserM (Ls1.map NonVerticalLine.toData) res1.2 d.line₂.toData u2).countQueries
          realGeomOracle +
        (dedupWedgeLinesAuxM (w + 1) res2.1 res2.2
          ((Dw.drop (w + 1)).map DoubleWedge.toData)).countQueries realGeomOracle) ≤ _
    rw [h2_map]
    have hlen_le := hV.len_le
    have hprod : 12 * (rem + 1) * Dw.length = 12 * Dw.length + 12 * rem * Dw.length := by ring
    have h12 : 3 * Ls.length + 3 * Ls1.length ≤ 12 * Dw.length := by omega
    nlinarith

/-- **Complete specification of `dedupWedgeLinesM`**: produces duplicate-free `Ls` (`≤ 2n` lines)
and per-line incidence array `users` of total length `2n` in `≤ 12 * n ^ 2` operations. -/
theorem eval_dedupWedgeLinesM (Dw : List DoubleWedge) :
    let res := (dedupWedgeLinesM (Dw.map DoubleWedge.toData)).eval realGeomOracle
    (∃ Ls : List NonVerticalLine,
      res.1 = Ls.map NonVerticalLine.toData ∧ DedupValid Dw Dw.length Ls res.2) ∧
    (dedupWedgeLinesM (Dw.map DoubleWedge.toData)).countQueries realGeomOracle ≤
      12 * Dw.length ^ 2 := by
  have hV0 : DedupValid Dw 0 [] #[] :=
    ⟨List.nodup_nil, by simp, rfl, rfl, fun _ h _ ↦ by omega,
      fun _ h ↦ by simp at h, fun _ h _ ↦ by simp at h⟩
  obtain ⟨hex, hq⟩ := eval_dedupWedgeLinesAuxM Dw 0 (Nat.zero_le _) [] #[] hV0
  simp only [List.map_nil, List.drop_zero, Nat.sub_zero] at hex hq
  exact ⟨hex, by simpa [dedupWedgeLinesM, sq, mul_assoc] using hq⟩

/-! ### Part 2: Arrangement combinatorics on `ValidDCEL` -/

/-- Every nonempty open cell of `𝒜(Ls)` has a witness strictly inside `(-xm, xm) × (-ym, ym)`. -/
theorem bbox_open_cell_witness_in_box {Ls : List NonVerticalLine} {xm ym : ℝ}
    (hB : BBoxValid Ls xm ym) {p : Pt} (hno : ∀ ℓ ∈ Ls, ℓ.toLine2D.eval p ≠ 0) :
    ∃ q : Pt, -xm < q 0 ∧ q 0 < xm ∧ -ym < q 1 ∧ q 1 < ym ∧
      (∀ ℓ ∈ Ls, ℓ.toLine2D.eval q ≠ 0) ∧
      ∀ ℓ ∈ Ls, (0 < ℓ.toLine2D.eval q ↔ 0 < ℓ.toLine2D.eval p) := by
  -- Find `0 ≤ M < xm` bounding all pairwise intersection x-coordinates.
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ M < xm ∧ ∀ ℓ₁ ∈ Ls, ∀ ℓ₂ ∈ Ls, ℓ₁.slope ≠ ℓ₂.slope →
      |(ℓ₂.intercept - ℓ₁.intercept) / (ℓ₁.slope - ℓ₂.slope)| ≤ M := by
    have haux : ∀ A B : List NonVerticalLine,
        (∀ ℓ₁ ∈ A, ℓ₁ ∈ Ls) → (∀ ℓ₂ ∈ B, ℓ₂ ∈ Ls) →
        ∃ M : ℝ, 0 ≤ M ∧ M < xm ∧ ∀ ℓ₁ ∈ A, ∀ ℓ₂ ∈ B, ℓ₁.slope ≠ ℓ₂.slope →
          |(ℓ₂.intercept - ℓ₁.intercept) / (ℓ₁.slope - ℓ₂.slope)| ≤ M := by
      intro A
      induction A with
      | nil => intro _ _ _; exact ⟨0, le_rfl, hB.1, fun _ h ↦ by cases h⟩
      | cons a as ih =>
        intro B hA hB_sub
        obtain ⟨M1, hM1_0, hM1_lt, hM1⟩ := ih B (fun x hx ↦ hA x (List.mem_cons_of_mem a hx)) hB_sub
        have hrow : ∀ C : List NonVerticalLine, (∀ ℓ₂ ∈ C, ℓ₂ ∈ Ls) →
            ∃ M2 : ℝ, 0 ≤ M2 ∧ M2 < xm ∧ ∀ ℓ₂ ∈ C, a.slope ≠ ℓ₂.slope →
              |(ℓ₂.intercept - a.intercept) / (a.slope - ℓ₂.slope)| ≤ M2 := by
          intro C
          induction C with
          | nil => intro _; exact ⟨0, le_rfl, hB.1, fun _ h ↦ by cases h⟩
          | cons b bs ihb =>
            intro hC
            obtain ⟨M3, hM3_0, hM3_lt, hM3⟩ := ihb fun x hx ↦ hC x (List.mem_cons_of_mem b hx)
            by_cases hsl : a.slope = b.slope
            · refine ⟨M3, hM3_0, hM3_lt, fun ℓ₂ hℓ₂ hne ↦ ?_⟩
              rcases List.mem_cons.1 hℓ₂ with rfl | hm
              · exact absurd hsl hne
              · exact hM3 ℓ₂ hm hne
            · have hlt := hB.2.2.1 a (hA a List.mem_cons_self) b (hC b List.mem_cons_self) hsl
              refine ⟨max M3 |(b.intercept - a.intercept) / (a.slope - b.slope)|,
                le_max_of_le_left hM3_0, max_lt hM3_lt hlt, fun ℓ₂ hℓ₂ hne ↦ ?_⟩
              rcases List.mem_cons.1 hℓ₂ with rfl | hm
              · exact le_max_right _ _
              · exact le_max_of_le_left (hM3 ℓ₂ hm hne)
        obtain ⟨M2, hM2_0, hM2_lt, hM2⟩ := hrow B hB_sub
        refine ⟨max M1 M2, le_max_of_le_left hM1_0, max_lt hM1_lt hM2_lt,
          fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne ↦ ?_⟩
        rcases List.mem_cons.1 hℓ₁ with rfl | hm
        · exact le_max_of_le_right (hM2 ℓ₂ hℓ₂ hne)
        · exact le_max_of_le_left (hM1 ℓ₁ hm ℓ₂ hℓ₂ hne)
    exact haux Ls Ls (fun _ h ↦ h) (fun _ h ↦ h)
  obtain ⟨M, hM0, hMlt, hM⟩ := hM_ex
  let x' : ℝ := if |p 0| < xm then p 0 else if 0 ≤ p 0 then (M + xm) / 2 else -((M + xm) / 2)
  have hx'_abs : |x'| < xm := by
    dsimp only [x']
    split_ifs with h1 h2
    · exact h1
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_neg, abs_of_pos (by linarith)]; linarith
  have horder : ∀ ℓ₁ ∈ Ls, ∀ ℓ₂ ∈ Ls, ℓ₁.eval (p 0) < ℓ₂.eval (p 0) →
      ℓ₁.eval x' < ℓ₂.eval x' := by
    intro ℓ₁ h1 ℓ₂ h2 hlt
    by_cases hsl : ℓ₁.slope = ℓ₂.slope
    · simp only [NonVerticalLine.eval_coords, hsl] at hlt ⊢; linarith
    · have hsub : ℓ₁.slope - ℓ₂.slope ≠ 0 := sub_ne_zero.2 hsl
      set xc := (ℓ₂.intercept - ℓ₁.intercept) / (ℓ₁.slope - ℓ₂.slope)
      have hxc : |xc| ≤ M := hM ℓ₁ h1 ℓ₂ h2 hsl
      have hdiff : ∀ x : ℝ, ℓ₂.eval x - ℓ₁.eval x = -(ℓ₁.slope - ℓ₂.slope) * (x - xc) := by
        intro x; simp only [NonVerticalLine.eval_coords, xc]; field_simp [hsub]; ring
      have hpos_p : 0 < -(ℓ₁.slope - ℓ₂.slope) * (p 0 - xc) := by rw [← hdiff]; linarith
      rw [← sub_pos, hdiff]
      dsimp only [x']
      split_ifs with ha hb
      · exact hpos_p
      · have hp_ge : xm ≤ p 0 := by rw [abs_of_nonneg hb] at ha; linarith
        have h1' : 0 < (M + xm) / 2 - xc := by linarith [(abs_le.1 hxc).2]
        have h2' : 0 < p 0 - xc := by linarith [(abs_le.1 hxc).2]
        have hneg : 0 < -(ℓ₁.slope - ℓ₂.slope) := pos_of_mul_pos_left hpos_p h2'.le
        exact mul_pos hneg h1'
      · push Not at hb
        have hp_le : p 0 ≤ -xm := by rw [abs_of_neg hb] at ha; linarith
        have h1' : -((M + xm) / 2) - xc < 0 := by linarith [(abs_le.1 hxc).1]
        have h2' : p 0 - xc < 0 := by linarith [(abs_le.1 hxc).1]
        have hneg : -(ℓ₁.slope - ℓ₂.slope) < 0 := neg_of_mul_pos_left hpos_p h2'.le
        exact mul_pos_of_neg_of_neg hneg h1'
  -- Bound `y'` between lines below `p` and lines above `p` at `x'`.
  have hy_ex : ∃ y' : ℝ, -ym < y' ∧ y' < ym ∧
      (∀ ℓ ∈ Ls, ℓ.eval (p 0) < p 1 → ℓ.eval x' < y') ∧
      (∀ ℓ ∈ Ls, p 1 < ℓ.eval (p 0) → y' < ℓ.eval x') := by
    have hlo_ex : ∃ yLo : ℝ, -ym ≤ yLo ∧ yLo < ym ∧
        (∀ ℓ ∈ Ls, ℓ.eval (p 0) < p 1 → ℓ.eval x' ≤ yLo) ∧
        (∀ ℓ ∈ Ls, p 1 < ℓ.eval (p 0) → yLo < ℓ.eval x') := by
      have haux : ∀ A : List NonVerticalLine, (∀ ℓ ∈ A, ℓ ∈ Ls) →
          ∃ yLo : ℝ, -ym ≤ yLo ∧ yLo < ym ∧
            (∀ ℓ ∈ A, ℓ.eval (p 0) < p 1 → ℓ.eval x' ≤ yLo) ∧
            (∀ ℓ ∈ Ls, p 1 < ℓ.eval (p 0) → yLo < ℓ.eval x') := by
        intro A
        induction A with
        | nil =>
          intro _
          refine ⟨-ym, le_rfl, by linarith [hB.2.1], (fun _ h ↦ by cases h), fun ℓ hℓ _ ↦ ?_⟩
          exact (abs_lt.1 (bbox_abs_eval_lt hB hℓ hx'_abs.le)).1
        | cons a as ih =>
          intro hA
          obtain ⟨yLo, h1, h2, h3, h4⟩ := ih fun x hx ↦ hA x (List.mem_cons_of_mem a hx)
          by_cases ha : a.eval (p 0) < p 1
          · have ha_mem := hA a List.mem_cons_self
            have ha_bd := abs_lt.1 (bbox_abs_eval_lt hB ha_mem hx'_abs.le)
            refine ⟨max yLo (a.eval x'), le_max_of_le_left h1, max_lt h2 ha_bd.2,
              fun ℓ hℓ hlt ↦ ?_, fun ℓ hℓ hgt ↦ ?_⟩
            · rcases List.mem_cons.1 hℓ with rfl | hm
              · exact le_max_right _ _
              · exact le_max_of_le_left (h3 ℓ hm hlt)
            · exact max_lt (h4 ℓ hℓ hgt) (horder a ha_mem ℓ hℓ (by linarith))
          · refine ⟨yLo, h1, h2, fun ℓ hℓ hlt ↦ ?_, h4⟩
            rcases List.mem_cons.1 hℓ with rfl | hm
            · exact absurd hlt ha
            · exact h3 ℓ hm hlt
      exact haux Ls fun _ h ↦ h
    obtain ⟨yLo, hlo1, hlo2, hlo3, hlo4⟩ := hlo_ex
    have hhi_ex : ∃ yHi : ℝ, yLo < yHi ∧ yHi ≤ ym ∧
        (∀ ℓ ∈ Ls, p 1 < ℓ.eval (p 0) → yHi ≤ ℓ.eval x') := by
      have haux : ∀ A : List NonVerticalLine, (∀ ℓ ∈ A, ℓ ∈ Ls) →
          ∃ yHi : ℝ, yLo < yHi ∧ yHi ≤ ym ∧
            (∀ ℓ ∈ A, p 1 < ℓ.eval (p 0) → yHi ≤ ℓ.eval x') := by
        intro A
        induction A with
        | nil => intro _; exact ⟨ym, hlo2, le_rfl, fun _ h ↦ by cases h⟩
        | cons a as ih =>
          intro hA
          obtain ⟨yHi, h1, h2, h3⟩ := ih fun x hx ↦ hA x (List.mem_cons_of_mem a hx)
          by_cases ha : p 1 < a.eval (p 0)
          · have ha_mem := hA a List.mem_cons_self
            refine ⟨min yHi (a.eval x'), lt_min h1 (hlo4 a ha_mem ha),
              (min_le_left _ _).trans h2, fun ℓ hℓ hgt ↦ ?_⟩
            rcases List.mem_cons.1 hℓ with rfl | hm
            · exact min_le_right _ _
            · exact (min_le_left _ _).trans (h3 ℓ hm hgt)
          · refine ⟨yHi, h1, h2, fun ℓ hℓ hgt ↦ ?_⟩
            rcases List.mem_cons.1 hℓ with rfl | hm
            · exact absurd hgt ha
            · exact h3 ℓ hm hgt
      exact haux Ls fun _ h ↦ h
    obtain ⟨yHi, hhi1, hhi2, hhi3⟩ := hhi_ex
    refine ⟨(yLo + yHi) / 2, by linarith, by linarith,
      fun ℓ hℓ hlt ↦ by linarith [hlo3 ℓ hℓ hlt],
      fun ℓ hℓ hgt ↦ by linarith [hhi3 ℓ hℓ hgt]⟩
  obtain ⟨y', hy1, hy2, hbelow, habove⟩ := hy_ex
  refine ⟨mkPt x' y', (abs_lt.1 hx'_abs).1, (abs_lt.1 hx'_abs).2, hy1, hy2, fun ℓ hℓ ↦ ?_,
    fun ℓ hℓ ↦ ?_⟩
  · have hne : ℓ.toLine2D.eval p ≠ 0 := hno ℓ hℓ
    simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
      Line2D.eval_coords, NonVerticalLine.eval_coords, mkPt_zero, mkPt_one] at hne hbelow habove ⊢
    rcases lt_or_gt_of_ne (show ℓ.slope * p 0 + ℓ.intercept ≠ p 1 by intro h; apply hne; linarith)
      with hlt | hgt
    · have := hbelow ℓ hℓ hlt; linarith
    · have := habove ℓ hℓ hgt; linarith
  · have hne : ℓ.toLine2D.eval p ≠ 0 := hno ℓ hℓ
    simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
      Line2D.eval_coords, NonVerticalLine.eval_coords, mkPt_zero, mkPt_one] at hne hbelow habove ⊢
    constructor
    · intro h
      by_contra hle; push Not at hle
      have hlt : ℓ.slope * p 0 + ℓ.intercept < p 1 := lt_of_le_of_ne (by linarith) (by
        intro heq; apply hne; linarith)
      linarith [hbelow ℓ hℓ hlt]
    · intro h
      linarith [habove ℓ hℓ (by linarith)]

/-- **Per-line half-edge bound**: for any `ValidDCEL Ls m D faceSign` and `i < m`, the number of
faces `f < D.faces.size` having a half-edge on `.arrLine i` is at most `2 * (m + 3)`. -/
theorem count_faces_on_arrLine_le {Ls : List NonVerticalLine} {m : ℕ} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls m D faceSign) {i : ℕ} (hi : i < m) :
    ((Finset.range D.faces.size).filter fun f ↦
      ∃ h ∈ D.faces[f]!, (D.hedges[h]!).supp = .arrLine i).card ≤ 2 * (m + 3) := by
  classical
  set ℓi := getLine Ls i
  let crossX : ℕ → Finset ℝ := fun j ↦
    let ℓj := getLine Ls j
    if ℓi.slope = ℓj.slope then ∅ else {(ℓj.intercept - ℓi.intercept) / (ℓi.slope - ℓj.slope)}
  set cuts : Finset ℝ := {-D.xm, D.xm} ∪ ((Finset.range m).erase i).biUnion crossX
  have hcuts_card : cuts.card ≤ m + 2 := by
    have h1 : ({-D.xm, D.xm} : Finset ℝ).card ≤ 2 := Finset.card_le_two
    have h2 : (((Finset.range m).erase i).biUnion crossX).card ≤ m := by
      calc (((Finset.range m).erase i).biUnion crossX).card
          ≤ ∑ j ∈ (Finset.range m).erase i, (crossX j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ (Finset.range m).erase i, 1 := Finset.sum_le_sum fun j _ ↦ by
            dsimp only [crossX]; split_ifs <;> simp
        _ = ((Finset.range m).erase i).card := by simp
        _ ≤ (Finset.range m).card := Finset.card_le_card (Finset.erase_subset _ _)
        _ = m := Finset.card_range m
    calc cuts.card ≤ ({-D.xm, D.xm} : Finset ℝ).card +
            (((Finset.range m).erase i).biUnion crossX).card := Finset.card_union_le _ _
      _ ≤ 2 + m := by omega
      _ = m + 2 := by omega
  let rank : ℝ → Fin (cuts.card + 1) := fun x ↦
    ⟨(cuts.filter (· < x)).card, Nat.lt_succ_of_le (Finset.card_filter_le _ _)⟩
  set S := (Finset.range D.faces.size).filter fun f ↦
    ∃ h ∈ D.faces[f]!, (D.hedges[h]!).supp = .arrLine i
  let emb : {f // f ∈ S} → Bool × Fin (cuts.card + 1) := fun ⟨f, hf⟩ ↦
    let h := Classical.choose (Finset.mem_filter.1 hf).2
    (faceSign f i, rank ((D.hedges[h]!).midPt 0))
  have hemb_inj : Function.Injective emb := by
    rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
    apply Subtype.ext; dsimp only
    have hf₁_lt : f₁ < D.faces.size := Finset.mem_range.1 (Finset.mem_filter.1 hf₁).1
    have hf₂_lt : f₂ < D.faces.size := Finset.mem_range.1 (Finset.mem_filter.1 hf₂).1
    set h₁ := Classical.choose (Finset.mem_filter.1 hf₁).2
    set h₂ := Classical.choose (Finset.mem_filter.1 hf₂).2
    have hh₁ := Classical.choose_spec (Finset.mem_filter.1 hf₁).2
    have hh₂ := Classical.choose_spec (Finset.mem_filter.1 hf₂).2
    have hsi : faceSign f₁ i = faceSign f₂ i := congrArg Prod.fst heq
    have hrk : (rank ((D.hedges[h₁]!).midPt 0)).val = (rank ((D.hedges[h₂]!).midPt 0)).val :=
      congrArg (fun z ↦ z.2.val) heq
    set p₁ := (D.hedges[h₁]!).midPt
    set p₂ := (D.hedges[h₂]!).midPt
    have hfv₁ := hV.face_valid f₁ hf₁_lt
    have hfv₂ := hV.face_valid f₂ hf₂_lt
    have hp_on : ∀ {f h} (hfv : FaceValid Ls m D f (faceSign f)),
        h ∈ D.faces[f]! → (D.hedges[h]!).supp = .arrLine i →
        (D.hedges[h]!).midPt 1 = ℓi.eval ((D.hedges[h]!).midPt 0) := by
      intro f h hfv hh hsu
      have hg := hfv.edge_geom h hh
      have hmid : (D.hedges[h]!).midPt =
          (1 - (1 / 2 : ℝ)) • (D.hedges[h]!).origPt + (1 / 2 : ℝ) • (D.hedges[h]!).dstPt := by
        apply pt_ext <;> simp [HalfEdge.midPt_eq, HalfEdge.origPt_eq, HalfEdge.dstPt_eq] <;> ring
      have hev : ℓi.toLine2D.eval (D.hedges[h]!).midPt = 0 := by
        rw [hmid, Line2D.eval_affine_comb]
        have h1 := hg.2.1; have h2 := hg.2.2.1
        rw [hsu] at h1 h2; simp only [EdgeSupport.toLine_arrLine] at h1 h2
        rw [h1, h2]; ring
      simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
        Line2D.eval_coords] at hev
      simp only [NonVerticalLine.eval_coords]; linarith
    have hp1_y : p₁ 1 = ℓi.eval (p₁ 0) := hp_on hfv₁ hh₁.1 hh₁.2
    have hp2_y : p₂ 1 = ℓi.eval (p₂ 0) := hp_on hfv₂ hh₂.1 hh₂.2
    -- No cut lies in `[min (p₁ 0) (p₂ 0), max (p₁ 0) (p₂ 0)]`.
    have hno_cut : ∀ c ∈ cuts, ¬(min (p₁ 0) (p₂ 0) ≤ c ∧ c ≤ max (p₁ 0) (p₂ 0)) := by
      intro c hc ⟨hlo, hhi⟩
      have hne_pt : ∀ {f h} (hfv : FaceValid Ls m D f (faceSign f)),
          h ∈ D.faces[f]! → (D.hedges[h]!).supp = .arrLine i →
          (D.hedges[h]!).midPt 1 = ℓi.eval ((D.hedges[h]!).midPt 0) →
          c ≠ (D.hedges[h]!).midPt 0 := by
        intro f h hfv hh hsu hy hce
        simp only [cuts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_biUnion, Finset.mem_erase, Finset.mem_range] at hc
        rcases hc with (rfl | rfl) | ⟨j, ⟨hjne, hjm⟩, hcj⟩
        · have hf1 := hfv.edge_facet h hh .boxLeft trivial (by rw [hsu]; intro h'; cases h')
          simp only [suppSign_boxLeft, EdgeSupport.toLine_boxLeft, lineSat_iff_eval,
            Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c,
                  Line2D.eval_coords, ↓reduceIte, one_mul, zero_mul, add_zero] at hf1
          linarith
        · have hf1 := hfv.edge_facet h hh .boxRight trivial (by rw [hsu]; intro h'; cases h')
          simp only [suppSign_boxRight, EdgeSupport.toLine_boxRight,
              lineSat_iff_eval, Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c,
                  Line2D.eval_coords, Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul,
                    add_zero] at hf1
          linarith
        · dsimp only [crossX] at hcj
          split_ifs at hcj with hsl
          · cases hcj
          · simp only [Finset.mem_singleton] at hcj
            have hf1 := hfv.edge_facet h hh (.arrLine j) hjm
              (by rw [hsu]; intro h'; cases h'; exact hjne rfl)
            have hsub : ℓi.slope - (getLine Ls j).slope ≠ 0 := sub_ne_zero.2 hsl
            have hev0 : (getLine Ls j).toLine2D.eval (D.hedges[h]!).midPt = 0 := by
              simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
                NonVerticalLine.toLine2D_c, Line2D.eval_coords, hy, NonVerticalLine.eval_coords,
                  ← hce, hcj]
              field_simp [hsub]; ring
            simp only [EdgeSupport.toLine_arrLine,
                lineSat_iff_eval, hev0] at hf1
            split_ifs at hf1 <;> linarith
      have hc_ne1 : c ≠ p₁ 0 := hne_pt hfv₁ hh₁.1 hh₁.2 hp1_y
      have hc_ne2 : c ≠ p₂ 0 := hne_pt hfv₂ hh₂.1 hh₂.2 hp2_y
      rcases le_total (p₁ 0) (p₂ 0) with hle | hle
      · rw [min_eq_left hle] at hlo; rw [max_eq_right hle] at hhi
        have hlt1 : p₁ 0 < c := lt_of_le_of_ne hlo hc_ne1.symm
        have hlt2 : c < p₂ 0 := lt_of_le_of_ne hhi hc_ne2
        have hss : cuts.filter (· < p₁ 0) ⊂ cuts.filter (· < p₂ 0) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx ↦ Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1,
            lt_of_lt_of_le (Finset.mem_filter.1 hx).2 hle⟩, fun heq' ↦ ?_⟩
          have hc_in : c ∈ cuts.filter (· < p₂ 0) := Finset.mem_filter.2 ⟨hc, hlt2⟩
          rw [← heq'] at hc_in; linarith [(Finset.mem_filter.1 hc_in).2]
        have := Finset.card_lt_card hss; dsimp only [rank, p₁, p₂] at hrk this; omega
      · rw [min_eq_right hle] at hlo; rw [max_eq_left hle] at hhi
        have hlt1 : p₂ 0 < c := lt_of_le_of_ne hlo hc_ne2.symm
        have hlt2 : c < p₁ 0 := lt_of_le_of_ne hhi hc_ne1
        have hss : cuts.filter (· < p₂ 0) ⊂ cuts.filter (· < p₁ 0) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx ↦ Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1,
            lt_of_lt_of_le (Finset.mem_filter.1 hx).2 hle⟩, fun heq' ↦ ?_⟩
          have hc_in : c ∈ cuts.filter (· < p₁ 0) := Finset.mem_filter.2 ⟨hc, hlt2⟩
          rw [← heq'] at hc_in; linarith [(Finset.mem_filter.1 hc_in).2]
        have := Finset.card_lt_card hss; dsimp only [rank, p₁, p₂] at hrk this; omega
    by_contra hne_f
    obtain ⟨j, hj, hfs_ne⟩ := hV.faces_disjoint f₁ f₂ hf₁_lt hf₂_lt hne_f
    have hjne : j ≠ i := fun h ↦ by subst h; exact hfs_ne hsi
    have hsat₁ := hfv₁.edge_facet h₁ hh₁.1 (.arrLine j) hj
      (by rw [hh₁.2]; intro h'; cases h'; exact hjne rfl)
    have hsat₂ := hfv₂.edge_facet h₂ hh₂.1 (.arrLine j) hj
      (by rw [hh₂.2]; intro h'; cases h'; exact hjne rfl)
    simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine,
          lineSat_iff_eval] at hsat₁ hsat₂
    have hev_eq : ∀ p : Pt, p 1 = ℓi.eval (p 0) →
        (getLine Ls j).toLine2D.eval p =
          ((getLine Ls j).slope - ℓi.slope) * p 0 + ((getLine Ls j).intercept - ℓi.intercept) := by
      intro p hy; simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
        NonVerticalLine.toLine2D_c, Line2D.eval_coords, hy, NonVerticalLine.eval_coords]; ring
    have he1 := hev_eq p₁ hp1_y
    have he2 := hev_eq p₂ hp2_y
    have hprod_neg : (getLine Ls j).toLine2D.eval p₁ * (getLine Ls j).toLine2D.eval p₂ < 0 := by
      cases hb1 : faceSign f₁ j <;> cases hb2 : faceSign f₂ j <;>
        simp only [hb1, hb2, ↓reduceIte, Bool.false_eq_true] at hsat₁ hsat₂ hfs_ne
      · exact absurd rfl hfs_ne
      · exact mul_neg_of_neg_of_pos hsat₁ hsat₂
      · exact mul_neg_of_pos_of_neg hsat₁ hsat₂
      · exact absurd rfl hfs_ne
    by_cases hsl : ℓi.slope = (getLine Ls j).slope
    · rw [he1, he2, hsl, sub_self, zero_mul, zero_add] at hprod_neg
      nlinarith [sq_nonneg ((getLine Ls j).intercept - ℓi.intercept)]
    · set xc := ((getLine Ls j).intercept - ℓi.intercept) / (ℓi.slope - (getLine Ls j).slope)
      have hxc_mem : xc ∈ cuts := by
        simp only [cuts, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_range]
        right; refine ⟨j, ⟨hjne, hj⟩, ?_⟩
        simp [crossX, hsl, xc]
      have hsub : ℓi.slope - (getLine Ls j).slope ≠ 0 := sub_ne_zero.2 hsl
      have hf1 : (getLine Ls j).toLine2D.eval p₁ =
          -(ℓi.slope - (getLine Ls j).slope) * (p₁ 0 - xc) := by
        rw [he1]; dsimp only [xc]; field_simp [hsub]; ring
      have hf2 : (getLine Ls j).toLine2D.eval p₂ =
          -(ℓi.slope - (getLine Ls j).slope) * (p₂ 0 - xc) := by
        rw [he2]; dsimp only [xc]; field_simp [hsub]; ring
      rw [hf1, hf2] at hprod_neg
      have hsq : 0 < (ℓi.slope - (getLine Ls j).slope) ^ 2 := sq_pos_of_ne_zero hsub
      have hmid_neg : (p₁ 0 - xc) * (p₂ 0 - xc) < 0 := by nlinarith
      apply hno_cut xc hxc_mem
      rcases le_total (p₁ 0) (p₂ 0) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
        constructor <;> nlinarith
      · rw [min_eq_right hle, max_eq_left hle]
        constructor <;> nlinarith
  calc S.card = S.attach.card := Finset.card_attach.symm
    _ = (S.attach.image emb).card := (Finset.card_image_of_injective _ hemb_inj).symm
    _ ≤ Fintype.card (Bool × Fin (cuts.card + 1)) := Finset.card_le_univ _
    _ = 2 * (cuts.card + 1) := by simp
    _ ≤ 2 * (m + 3) := by omega

/-- Single dual-graph adjacency step across an arrangement line half-edge. -/
@[expose] def DualAdj (m : ℕ) (D : LineArrDCEL ℝ) (f₁ f₂ : ℕ) : Prop :=
  f₁ < D.faces.size ∧ f₂ < D.faces.size ∧
  ∃ h ∈ D.faces[f₁]!, ∃ i < m, (D.hedges[h]!).supp = .arrLine i ∧
    ∃ h', (D.hedges[h]!).twin = some h' ∧ (D.hedges[h']!).face = f₂

/-- **Dual-graph connectivity**: every face `f < D.faces.size` of a `ValidDCEL` is reachable from
face `0` via twin half-edges on arrangement lines. -/
theorem validDCEL_dual_connected {Ls : List NonVerticalLine} {m : ℕ} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls m D faceSign) {f : ℕ} (hf : f < D.faces.size) :
    Relation.ReflTransGen (DualAdj m D) 0 f := by
  classical
  have h0_lt : 0 < D.faces.size := by omega
  obtain ⟨p₁, hp₁⟩ := (hV.face_valid 0 h0_lt).open_nonempty
  obtain ⟨p₂₀, hp₂₀⟩ := (hV.face_valid f hf).open_nonempty
  -- Perturb `p₂₀` slightly inside `cellOpen f` so the segment `(p₁, p₂)` avoids all vertices.
  have hex_p₂ : ∃ p₂ : Pt, cellOpen Ls m D.xm D.ym (faceSign f) p₂ ∧
      ∀ i j, i < m → j < m → i ≠ j → ∀ t : ℝ, 0 < t → t < 1 →
        ¬((getLine Ls i).toLine2D.eval ((1 - t) • p₁ + t • p₂) = 0 ∧
          (getLine Ls j).toLine2D.eval ((1 - t) • p₁ + t • p₂) = 0) := by
    by_cases h0f : 0 = f
    · subst h0f
      refine ⟨p₁, hp₁, fun i _ hi _ _ t _ _ ⟨h1, _⟩ ↦ ?_⟩
      have hs := hp₁ (.arrLine i) hi
      simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine,
            lineSat_iff_eval] at hs
      have hcomb : (1 - t) • p₁ + t • p₁ = p₁ := by
        apply pt_ext <;> simp [PiLp.add_apply, PiLp.smul_apply] <;> ring
      rw [hcomb] at h1; rw [h1] at hs; cases faceSign 0 i <;> simp at hs
    have hp_ne : p₁ ≠ p₂₀ := by
      intro heq; subst heq
      obtain ⟨i, hi, hne⟩ := hV.faces_disjoint 0 f h0_lt hf h0f
      have h1 := hp₁ (.arrLine i) hi; have h2 := hp₂₀ (.arrLine i) hi
      simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine,
            lineSat_iff_eval] at h1 h2
      cases hb1 : faceSign 0 i <;> cases hb2 : faceSign f i <;>
        simp only [hb1, hb2, ↓reduceIte, Bool.false_eq_true] at h1 h2 hne
      · exact absurd rfl hne
      · linarith
      · linarith
      · exact absurd rfl hne
    -- Open ball around `p₂₀` contained in `cellOpen f`.
    have hball : ∃ δ : ℝ, 0 < δ ∧ ∀ r : Pt, |r 0 - p₂₀ 0| < δ → |r 1 - p₂₀ 1| < δ →
        cellOpen Ls m D.xm D.ym (faceSign f) r := by
      have hbox := ((cellOpen_iff Ls m D.xm D.ym (faceSign f) p₂₀).1 hp₂₀).1
      set δB := min (min (p₂₀ 0 + D.xm) (D.xm - p₂₀ 0)) (min (p₂₀ 1 + D.ym) (D.ym - p₂₀ 1))
      have hδB : 0 < δB := lt_min (lt_min (by linarith) (by linarith))
        (lt_min (by linarith) (by linarith))
      have hlines : ∀ k, k ≤ m → ∃ δ : ℝ, 0 < δ ∧ ∀ r : Pt, |r 0 - p₂₀ 0| < δ → |r 1 - p₂₀ 1| < δ →
          ∀ i, i < k → lineSat (faceSign f i) (getLine Ls i).toLine2D r := by
        intro k
        induction k with
        | zero => intro _; exact ⟨1, one_pos, fun _ _ _ _ h ↦ by omega⟩
        | succ k ih =>
          intro hk
          obtain ⟨δ₁, hδ₁, h1⟩ := ih (by omega)
          have hqk := hp₂₀ (.arrLine k) (show k < m by omega)
          simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine] at hqk
          set ℓ := getLine Ls k
          set M := |ℓ.slope| + 2
          set δ₂ := |ℓ.toLine2D.eval p₂₀| / (2 * M)
          have hδ₂ : 0 < δ₂ := by
            apply div_pos _ (by positivity)
            rw [abs_pos]; rw [lineSat_iff_eval] at hqk; split_ifs at hqk <;> linarith
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr0 hr1 i hi ↦ ?_⟩
          by_cases hik : i < k
          · exact h1 r (lt_of_lt_of_le hr0 (min_le_left _ _))
              (lt_of_lt_of_le hr1 (min_le_left _ _)) i hik
          · have hieq : i = k := by omega
            subst hieq
            have hdiff : ℓ.toLine2D.eval r - ℓ.toLine2D.eval p₂₀ =
                ℓ.slope * (r 0 - p₂₀ 0) - (r 1 - p₂₀ 1) := by
              simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
                NonVerticalLine.toLine2D_c, Line2D.eval_coords]; ring
            have habs : |ℓ.toLine2D.eval r - ℓ.toLine2D.eval p₂₀| < |ℓ.toLine2D.eval p₂₀| := by
              rw [hdiff]
              have hM : 0 < M := by positivity
              have hpos_q : 0 < |ℓ.toLine2D.eval p₂₀| := by
                rw [abs_pos]; rw [lineSat_iff_eval] at hqk; split_ifs at hqk <;> linarith
              have hr0' : |r 0 - p₂₀ 0| < δ₂ := lt_of_lt_of_le hr0 (min_le_right _ _)
              have hr1' : |r 1 - p₂₀ 1| < δ₂ := lt_of_lt_of_le hr1 (min_le_right _ _)
              calc |ℓ.slope * (r 0 - p₂₀ 0) - (r 1 - p₂₀ 1)|
                  ≤ |ℓ.slope * (r 0 - p₂₀ 0)| + |r 1 - p₂₀ 1| := abs_sub _ _
                _ = |ℓ.slope| * |r 0 - p₂₀ 0| + |r 1 - p₂₀ 1| := by rw [abs_mul]
                _ ≤ |ℓ.slope| * δ₂ + δ₂ := by nlinarith [abs_nonneg ℓ.slope]
                _ < M * δ₂ := by dsimp [M]; nlinarith
                _ = |ℓ.toLine2D.eval p₂₀| / 2 := by dsimp only [δ₂]; field_simp [hM.ne']
                _ < |ℓ.toLine2D.eval p₂₀| := by linarith
            rw [lineSat_iff_eval] at hqk ⊢
            rcases abs_lt.1 habs with ⟨hl, hu⟩
            split_ifs at hqk ⊢
            · rw [abs_of_pos hqk] at hl; linarith
            · rw [abs_of_neg hqk] at hu; linarith
      obtain ⟨δL, hδL, hL⟩ := hlines m le_rfl
      refine ⟨min δB δL, lt_min hδB hδL, fun r hr0 hr1 ↦ ?_⟩
      rw [cellOpen_iff]
      have h0b : |r 0 - p₂₀ 0| < δB := lt_of_lt_of_le hr0 (min_le_left _ _)
      have h1b : |r 1 - p₂₀ 1| < δB := lt_of_lt_of_le hr1 (min_le_left _ _)
      have h0b1 := abs_lt.1 h0b; have h1b1 := abs_lt.1 h1b
      have hb1 : δB ≤ p₂₀ 0 + D.xm := (min_le_left _ _).trans (min_le_left _ _)
      have hb2 : δB ≤ D.xm - p₂₀ 0 := (min_le_left _ _).trans (min_le_right _ _)
      have hb3 : δB ≤ p₂₀ 1 + D.ym := (min_le_right _ _).trans (min_le_left _ _)
      have hb4 : δB ≤ D.ym - p₂₀ 1 := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
        fun i hi ↦ hL r (lt_of_lt_of_le hr0 (min_le_right _ _))
          (lt_of_lt_of_le hr1 (min_le_right _ _)) i hi⟩
    obtain ⟨δ, hδ, hrad⟩ := hball
    let u : Pt := if p₁ 1 ≠ p₂₀ 1 then mkPt 1 0 else mkPt 0 1
    let badFor : ℕ → ℕ → List ℝ := fun i j ↦
      let ℓ₁ := getLine Ls i; let ℓ₂ := getLine Ls j
      if ℓ₁.slope = ℓ₂.slope then [] else
        let vx := (ℓ₂.intercept - ℓ₁.intercept) / (ℓ₁.slope - ℓ₂.slope)
        let vy := ℓ₁.eval vx
        let denom := (vx - p₁ 0) * u 1 - (vy - p₁ 1) * u 0
        if denom = 0 then [] else
          [-((vx - p₁ 0) * (p₂₀ 1 - p₁ 1) - (vy - p₁ 1) * (p₂₀ 0 - p₁ 0)) / denom]
    let bad : List ℝ := (List.range m).flatMap fun i ↦ (List.range m).flatMap fun j ↦ badFor i j
    have hex_s : ∃ s : ℝ, |s| < δ ∧ s ∉ bad := by
      let g : Fin (bad.length + 1) → ℝ := fun k ↦ δ / ((k.val : ℝ) + 2)
      have hg_inj : Function.Injective g := by
        intro a b hab
        have ha : (0 : ℝ) < (a.val : ℝ) + 2 := by positivity
        have hb : (0 : ℝ) < (b.val : ℝ) + 2 := by positivity
        have h1 : (a.val : ℝ) = (b.val : ℝ) := by
          have := (div_eq_div_iff ha.ne' hb.ne').1 hab; nlinarith
        exact Fin.ext (by exact_mod_cast h1)
      have hex_k : ∃ k : Fin (bad.length + 1), g k ∉ bad := by
        by_contra hall; push Not at hall
        have hsub : (Finset.univ.image g) ⊆ bad.toFinset := by
          intro x hx; obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
          exact List.mem_toFinset.2 (hall k)
        have hc1 : (Finset.univ.image g).card = bad.length + 1 := by
          rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
        have hc2 : bad.toFinset.card ≤ bad.length := List.toFinset_card_le bad
        have hc3 := Finset.card_le_card hsub; omega
      obtain ⟨k, hk⟩ := hex_k
      have hkpos : (0 : ℝ) < (k.val : ℝ) + 2 := by positivity
      exact ⟨g k, by rw [abs_of_pos (div_pos hδ hkpos)]; exact (div_lt_iff₀ hkpos).2 (by nlinarith),
        hk⟩
    obtain ⟨s, hs_abs, hs_not⟩ := hex_s
    refine ⟨p₂₀ + s • u, hrad (p₂₀ + s • u) ?_ ?_, fun i j hi hj hne t ht0 ht1 ⟨he1, he2⟩ ↦ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
      have hu0 : |u 0| ≤ 1 := by dsimp only [u]; split_ifs <;> simp
      rw [abs_mul]; nlinarith [abs_nonneg s]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
      have hu1 : |u 1| ≤ 1 := by dsimp only [u]; split_ifs <;> simp
      rw [abs_mul]; nlinarith [abs_nonneg s]
    · set ℓ₁ := getLine Ls i; set ℓ₂ := getLine Ls j
      set r := (1 - t) • p₁ + t • (p₂₀ + s • u)
      have hsl : ℓ₁.slope ≠ ℓ₂.slope := by
        intro hseq
        simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
          NonVerticalLine.toLine2D_c, Line2D.eval_coords] at he1 he2
        rw [hseq] at he1
        have hleq : ℓ₁ = ℓ₂ := NonVerticalLine.ext hseq (by linarith)
        dsimp only [ℓ₁, ℓ₂] at hleq
        rw [getLine_eq_getElem (hi.trans_le hV.hk), getLine_eq_getElem (hj.trans_le hV.hk)] at hleq
        exact hne ((List.Nodup.getElem_inj_iff hV.hnodup).1 hleq)
      have hsub : ℓ₁.slope - ℓ₂.slope ≠ 0 := sub_ne_zero.2 hsl
      set vx := (ℓ₂.intercept - ℓ₁.intercept) / (ℓ₁.slope - ℓ₂.slope)
      set vy := ℓ₁.eval vx
      have hrx : r 0 = vx := by
        simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
          NonVerticalLine.toLine2D_c, Line2D.eval_coords] at he1 he2
        dsimp only [vx]; field_simp [hsub]; linarith
      have hry : r 1 = vy := by
        simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
          NonVerticalLine.toLine2D_c, Line2D.eval_coords] at he1
        simp only [vy, NonVerticalLine.eval_coords, ← hrx]; linarith
      have hdet0 : (vx - p₁ 0) * ((p₂₀ 1 + s * u 1) - p₁ 1) -
          (vy - p₁ 1) * ((p₂₀ 0 + s * u 0) - p₁ 0) = 0 := by
        have hx_eq : vx - p₁ 0 = t * (p₂₀ 0 + s * u 0 - p₁ 0) := by
          rw [← hrx]; simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hy_eq : vy - p₁ 1 = t * (p₂₀ 1 + s * u 1 - p₁ 1) := by
          rw [← hry]; simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hx_eq, hy_eq]; ring
      set denom := (vx - p₁ 0) * u 1 - (vy - p₁ 1) * u 0
      have hdenom : denom ≠ 0 := by
        intro hd0
        dsimp only [denom, u] at hd0
        split_ifs at hd0 with hp1
        · simp only [mkPt_zero, mkPt_one, mul_zero, mul_one, zero_sub, neg_eq_zero] at hd0
          have hu1 : u 1 = 0 := by simp [u, hp1]
          have hry' : vy = (1 - t) * p₁ 1 + t * p₂₀ 1 := by
            rw [← hry]; simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu1]
            ring
          have : t * (p₂₀ 1 - p₁ 1) = 0 := by linarith
          exact hp1 (by nlinarith)
        · push Not at hp1
          simp only [mkPt_zero, mkPt_one, mul_zero, mul_one, sub_zero] at hd0
          have hp0 : p₁ 0 ≠ p₂₀ 0 := fun h ↦ hp_ne (pt_ext h hp1)
          have hu0 : u 0 = 0 := by simp [u, hp1]
          have hrx' : vx = (1 - t) * p₁ 0 + t * p₂₀ 0 := by
            rw [← hrx]; simp only [r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu0]
            ring
          have : t * (p₂₀ 0 - p₁ 0) = 0 := by linarith
          exact hp0 (by nlinarith)
      have hs_eq : s = -((vx - p₁ 0) * (p₂₀ 1 - p₁ 1) - (vy - p₁ 1) * (p₂₀ 0 - p₁ 0)) / denom := by
        field_simp [hdenom]; dsimp only [denom]; linarith
      apply hs_not
      refine List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
        List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, ?_⟩⟩
      dsimp only [badFor]
      have hsl' : (getLine Ls i).slope ≠ (getLine Ls j).slope := hsl
      have hd' : (vx - p₁ 0) * u 1 - (vy - p₁ 1) * u 0 ≠ 0 := hdenom
      dsimp only [ℓ₁, ℓ₂, vx, vy, denom] at hd' hs_eq
      simp only [hsl', ↓reduceIte, hd', List.mem_singleton]
      exact hs_eq
  obtain ⟨p₂, hp₂, havoid⟩ := hex_p₂
  -- Induction on Hamming distance between `faceSign fCur` and `faceSign f` along `[pCur, p₂]`!
  suffices hstep : ∀ (d : ℕ) (fCur : ℕ) (hfCur : fCur < D.faces.size) (pCur : Pt),
      cellOpen Ls m D.xm D.ym (faceSign fCur) pCur →
      (∀ i j, i < m → j < m → i ≠ j → ∀ t : ℝ, 0 < t → t < 1 →
        ¬((getLine Ls i).toLine2D.eval ((1 - t) • pCur + t • p₂) = 0 ∧
          (getLine Ls j).toLine2D.eval ((1 - t) • pCur + t • p₂) = 0)) →
      ((Finset.range m).filter fun i ↦ faceSign fCur i ≠ faceSign f i).card = d →
      Relation.ReflTransGen (DualAdj m D) fCur f by
    exact hstep _ 0 h0_lt p₁ hp₁ havoid rfl
  intro d
  induction d with
  | zero =>
    intro fCur hfCur _ _ _ hcard
    have heq : fCur = f := by
      by_contra hne
      obtain ⟨i, hi, hdiff⟩ := hV.faces_disjoint fCur f hfCur hf hne
      have hmem : i ∈ (Finset.range m).filter fun i ↦ faceSign fCur i ≠ faceSign f i :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hdiff⟩
      have hpos := Finset.card_pos.2 ⟨i, hmem⟩; omega
    subst heq; exact .refl
  | succ d ih =>
    intro fCur hfCur pCur hpCur havCur hcard
    set S := (Finset.range m).filter fun i ↦ faceSign fCur i ≠ faceSign f i
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    let cParam : ℕ → ℝ := fun i ↦
      let e1 := (getLine Ls i).toLine2D.eval pCur
      let e2 := (getLine Ls i).toLine2D.eval p₂
      e1 / (e1 - e2)
    have hcP : ∀ i ∈ S, 0 < cParam i ∧ cParam i < 1 ∧
        (getLine Ls i).toLine2D.eval ((1 - cParam i) • pCur + cParam i • p₂) = 0 := by
      intro i hiS
      have hi : i < m := Finset.mem_range.1 (Finset.mem_filter.1 hiS).1
      have hdiff : faceSign fCur i ≠ faceSign f i := (Finset.mem_filter.1 hiS).2
      have h1 := hpCur (.arrLine i) hi; have h2 := hp₂ (.arrLine i) hi
      simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine,
            lineSat_iff_eval] at h1 h2
      dsimp only [cParam]
      cases hb1 : faceSign fCur i <;> cases hb2 : faceSign f i <;>
        simp only [hb1, hb2, ↓reduceIte, Bool.false_eq_true] at h1 h2 hdiff
      · exact absurd rfl hdiff
      · have hd : (getLine Ls i).toLine2D.eval pCur - (getLine Ls i).toLine2D.eval p₂ < 0 := by
          linarith
        refine ⟨div_pos_of_neg_of_neg h1 hd, (div_lt_one_of_neg hd).2 (by linarith), ?_⟩
        rw [Line2D.eval_affine_comb]; have hne := hd.ne; field_simp; ring
      · have hd : 0 < (getLine Ls i).toLine2D.eval pCur - (getLine Ls i).toLine2D.eval p₂ := by
          linarith
        refine ⟨div_pos h1 hd, (div_lt_one hd).2 (by linarith), ?_⟩
        rw [Line2D.eval_affine_comb]; field_simp [hd.ne']; ring
      · exact absurd rfl hdiff
    obtain ⟨iMin, hiMinS, hiMin_le⟩ := Finset.exists_min_image S cParam hSne
    have hiMin : iMin < m := Finset.mem_range.1 (Finset.mem_filter.1 hiMinS).1
    obtain ⟨ht0, ht1, ht_eq⟩ := hcP iMin hiMinS
    set t := cParam iMin
    set r := (1 - t) • pCur + t • p₂
    -- `r` is a facet witness of `.arrLine iMin` for face `fCur`!
    have hr_fac : ∀ s : EdgeSupport, ValidSupport m s → s ≠ .arrLine iMin →
        lineSat (suppSign (faceSign fCur) s) (s.toLine Ls D.xm D.ym) r := by
      intro s hs hne_s
      cases s with
      | boxLeft =>
        have h1 := ((cellOpen_iff Ls m D.xm D.ym (faceSign fCur) pCur).1 hpCur).1.1
        have h2 := ((cellOpen_iff Ls m D.xm D.ym (faceSign f) p₂).1 hp₂).1.1
        simp only [suppSign_boxLeft, EdgeSupport.toLine_boxLeft, lineSat_iff_eval,
          Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c,
                Line2D.eval_coords, ↓reduceIte, r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                  one_mul, zero_mul, add_zero]
        nlinarith
      | boxRight =>
        have h1 := ((cellOpen_iff Ls m D.xm D.ym (faceSign fCur) pCur).1 hpCur).1.2.1
        have h2 := ((cellOpen_iff Ls m D.xm D.ym (faceSign f) p₂).1 hp₂).1.2.1
        simp only [suppSign_boxRight, EdgeSupport.toLine_boxRight,
            lineSat_iff_eval, Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c,
                Line2D.eval_coords, Bool.false_eq_true, ↓reduceIte, r, PiLp.add_apply,
                  PiLp.smul_apply, smul_eq_mul, one_mul, zero_mul, add_zero]
        nlinarith
      | boxBottom =>
        have h1 := ((cellOpen_iff Ls m D.xm D.ym (faceSign fCur) pCur).1 hpCur).1.2.2.1
        have h2 := ((cellOpen_iff Ls m D.xm D.ym (faceSign f) p₂).1 hp₂).1.2.2.1
        simp only [suppSign_boxBottom, EdgeSupport.toLine_boxBottom, lineSat_iff_eval,
          Line2D.horizontal_a, Line2D.horizontal_b, Line2D.horizontal_c,
                Line2D.eval_coords, ↓reduceIte, r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                  one_mul, zero_mul, zero_add]
        nlinarith
      | boxTop =>
        have h1 := ((cellOpen_iff Ls m D.xm D.ym (faceSign fCur) pCur).1 hpCur).1.2.2.2
        have h2 := ((cellOpen_iff Ls m D.xm D.ym (faceSign f) p₂).1 hp₂).1.2.2.2
        simp only [suppSign_boxTop, EdgeSupport.toLine_boxTop, lineSat_iff_eval,
          Line2D.horizontal_a, Line2D.horizontal_b, Line2D.horizontal_c, Line2D.eval_coords,
          Bool.false_eq_true, ↓reduceIte, r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          one_mul, zero_mul, zero_add]
        nlinarith
      | arrLine j =>
        have hj : j < m := hs
        have hjne : j ≠ iMin := fun h ↦ hne_s (by rw [h])
        have h1 := hpCur (.arrLine j) hj; have h2 := hp₂ (.arrLine j) hj
        simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine] at h1 h2 ⊢
        by_cases hjS : j ∈ S
        · obtain ⟨ht'0, _, ht'_eq⟩ := hcP j hjS
          have hle := hiMin_le j hjS
          have hlt : t < cParam j := lt_of_le_of_ne hle fun heq ↦
            havCur j iMin hj hiMin hjne t ht0 ht1 ⟨by simpa [r, heq] using ht'_eq, ht_eq⟩
          have hev : (getLine Ls j).toLine2D.eval r =
              (1 - t / cParam j) * (getLine Ls j).toLine2D.eval pCur := by
            rw [Line2D.eval_affine_comb]; rw [Line2D.eval_affine_comb] at ht'_eq
            field_simp [ht'0.ne']; nlinarith
          have hfrac : 0 < 1 - t / cParam j := by rw [sub_pos, div_lt_one ht'0]; exact hlt
          rw [lineSat_iff_eval, hev]; rw [lineSat_iff_eval] at h1
          split_ifs at h1 ⊢
          · exact mul_pos hfrac h1
          · exact mul_neg_of_pos_of_neg hfrac h1
        · have hsame : faceSign fCur j = faceSign f j := by
            by_contra hne; exact hjS (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hne⟩)
          rw [← hsame] at h2
          rw [lineSat_iff_eval, Line2D.eval_affine_comb]; rw [lineSat_iff_eval] at h1 h2
          split_ifs at h1 h2 ⊢ <;> nlinarith
    obtain ⟨h, hh_mem, hh_supp⟩ := (hV.face_valid fCur hfCur).facet_covered (.arrLine iMin) hiMin
      ⟨r, ht_eq, hr_fac⟩
    have hts := hV.twin_symm fCur hfCur h hh_mem
    rw [hh_supp] at hts
    obtain ⟨h', htw', _, hf'_lt, hh'_mem, _, _, _, hsupp', hsign', _, hother⟩ := hts
    set f' := (D.hedges[h']!).face
    have hadj : DualAdj m D fCur f' :=
      ⟨hfCur, hf'_lt, h, hh_mem, iMin, hiMin, hh_supp, h', htw', rfl⟩
    have hflip : faceSign f' iMin = !(faceSign fCur iMin) := by
      have h1 := ((hV.face_valid fCur hfCur).supp_valid h hh_mem).2
      have h2 := ((hV.face_valid f' hf'_lt).supp_valid h' hh'_mem).2
      rw [hh_supp] at h1; rw [hsupp', hsign'] at h2
      simp only [suppSign_arrLine] at h1 h2; rw [← h2, ← h1]
    -- Choose `t' ∈ (t, 1)` closer to `t` than all other `cParam j` so `p' ∈ cellOpen f'`.
    have hex_t' : ∃ t' : ℝ, t < t' ∧ t' < 1 ∧
        ∀ j ∈ S, j ≠ iMin → t' < cParam j := by
      have haux : ∀ L : List ℕ, (∀ j ∈ L, j ∈ S ∧ j ≠ iMin) →
          ∃ t' : ℝ, t < t' ∧ t' < 1 ∧ ∀ j ∈ L, t' < cParam j := by
        intro L
        induction L with
        | nil => intro _; exact ⟨(t + 1) / 2, by linarith, by linarith, fun _ h ↦ by cases h⟩
        | cons j js ihL =>
          intro hL
          obtain ⟨t₁, ht1a, ht1b, hjs⟩ := ihL fun x hx ↦ hL x (List.mem_cons_of_mem j hx)
          obtain ⟨hjS, hjne⟩ := hL j List.mem_cons_self
          have hlt_j : t < cParam j := lt_of_le_of_ne (hiMin_le j hjS) fun heq ↦
            havCur j iMin (Finset.mem_range.1 (Finset.mem_filter.1 hjS).1) hiMin hjne t ht0 ht1
              ⟨by simpa [r, heq] using (hcP j hjS).2.2, ht_eq⟩
          refine ⟨(t + min t₁ (cParam j)) / 2, by linarith [lt_min ht1a hlt_j],
            by linarith [min_le_left t₁ (cParam j)], fun x hx ↦ ?_⟩
          rcases List.mem_cons.1 hx with hxj | hm
          · rw [hxj]; linarith [min_le_right t₁ (cParam j), lt_min ht1a hlt_j]
          · linarith [min_le_left t₁ (cParam j), hjs x hm]
      obtain ⟨t', ht'1, ht'2, hall⟩ := haux (S.erase iMin).toList fun j hj ↦ by
        have hm := Finset.mem_toList.1 hj
        exact ⟨(Finset.mem_erase.1 hm).2, (Finset.mem_erase.1 hm).1⟩
      exact ⟨t', ht'1, ht'2, fun j hjS hjne ↦
        hall j (Finset.mem_toList.2 (Finset.mem_erase.2 ⟨hjne, hjS⟩))⟩
    obtain ⟨t', ht'1, ht'2, ht'_lt⟩ := hex_t'
    set p' := (1 - t') • pCur + t' • p₂
    have hp'_open : cellOpen Ls m D.xm D.ym (faceSign f') p' := by
      rw [cellOpen_iff]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, fun j hj ↦ ?_⟩
      · have h1 := ((cellOpen_iff Ls m D.xm D.ym (faceSign fCur) pCur).1 hpCur).1.1
        have h2 := ((cellOpen_iff Ls m D.xm D.ym (faceSign f) p₂).1 hp₂).1.1
        simp only [p', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
      · have h1 := ((cellOpen_iff Ls m D.xm D.ym (faceSign fCur) pCur).1 hpCur).1.2.1
        have h2 := ((cellOpen_iff Ls m D.xm D.ym (faceSign f) p₂).1 hp₂).1.2.1
        simp only [p', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
      · have h1 := ((cellOpen_iff Ls m D.xm D.ym (faceSign fCur) pCur).1 hpCur).1.2.2.1
        have h2 := ((cellOpen_iff Ls m D.xm D.ym (faceSign f) p₂).1 hp₂).1.2.2.1
        simp only [p', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
      · have h1 := ((cellOpen_iff Ls m D.xm D.ym (faceSign fCur) pCur).1 hpCur).1.2.2.2
        have h2 := ((cellOpen_iff Ls m D.xm D.ym (faceSign f) p₂).1 hp₂).1.2.2.2
        simp only [p', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
      · by_cases hje : j = iMin
        · rw [hje]
          have h1 := hpCur (.arrLine iMin) hiMin; have h2 := hp₂ (.arrLine iMin) hiMin
          simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine] at h1 h2
          have hev : (getLine Ls iMin).toLine2D.eval p' =
              (1 - t' / t) * (getLine Ls iMin).toLine2D.eval pCur := by
            rw [Line2D.eval_affine_comb]; rw [Line2D.eval_affine_comb] at ht_eq
            field_simp [ht0.ne']; nlinarith
          have hneg : 1 - t' / t < 0 := by rw [sub_neg, one_lt_div ht0]; exact ht'1
          rw [hflip, lineSat_iff_eval, hev]; rw [lineSat_iff_eval] at h1
          cases hb : faceSign fCur iMin <;> simp only [hb, Bool.not_false, Bool.not_true,
            ↓reduceIte, Bool.false_eq_true] at h1 ⊢
          · exact mul_pos_of_neg_of_neg hneg h1
          · exact mul_neg_of_neg_of_pos hneg h1
        · rw [hother j hj hje]
          have h1 := hpCur (.arrLine j) hj; have h2 := hp₂ (.arrLine j) hj
          simp only [suppSign_arrLine, EdgeSupport.toLine_arrLine] at h1 h2
          by_cases hjS : j ∈ S
          · obtain ⟨ht'0, _, ht'_eq⟩ := hcP j hjS
            have hlt := ht'_lt j hjS hje
            have hev : (getLine Ls j).toLine2D.eval p' =
                (1 - t' / cParam j) * (getLine Ls j).toLine2D.eval pCur := by
              rw [Line2D.eval_affine_comb]; rw [Line2D.eval_affine_comb] at ht'_eq
              field_simp [ht'0.ne']; nlinarith
            have hfrac : 0 < 1 - t' / cParam j := by rw [sub_pos, div_lt_one ht'0]; exact hlt
            rw [lineSat_iff_eval, hev]; rw [lineSat_iff_eval] at h1
            split_ifs at h1 ⊢
            · exact mul_pos hfrac h1
            · exact mul_neg_of_pos_of_neg hfrac h1
          · have hsame : faceSign fCur j = faceSign f j := by
              by_contra hne; exact hjS (Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hne⟩)
            rw [← hsame] at h2
            rw [lineSat_iff_eval, Line2D.eval_affine_comb]; rw [lineSat_iff_eval] at h1 h2
            split_ifs at h1 h2 ⊢ <;> nlinarith
    have hav' : ∀ i j, i < m → j < m → i ≠ j → ∀ s : ℝ, 0 < s → s < 1 →
        ¬((getLine Ls i).toLine2D.eval ((1 - s) • p' + s • p₂) = 0 ∧
          (getLine Ls j).toLine2D.eval ((1 - s) • p' + s • p₂) = 0) := by
      intro i j hi hj hne s hs0 hs1
      have hcomb : (1 - s) • p' + s • p₂ =
          (1 - (t' + s * (1 - t'))) • pCur + (t' + s * (1 - t')) • p₂ := by
        apply pt_ext <;> simp only [p', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
      rw [hcomb]
      exact havCur i j hi hj hne (t' + s * (1 - t')) (by nlinarith) (by nlinarith)
    have hS' : ((Finset.range m).filter fun i ↦ faceSign f' i ≠ faceSign f i) = S.erase iMin := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      by_cases hje : j = iMin
      · subst hje
        have hdiff : faceSign fCur j ≠ faceSign f j := (Finset.mem_filter.1 hiMinS).2
        have hsame : faceSign f' j = faceSign f j := by
          rw [hflip]; cases hb1 : faceSign fCur j <;> cases hb2 : faceSign f j <;>
            simp [hb1, hb2] at hdiff ⊢
        simp [hsame]
      · constructor
        · rintro ⟨hj, hne⟩; exact ⟨hje, hj, by rwa [← hother j hj hje]⟩
        · rintro ⟨_, hj, hne⟩; exact ⟨hj, by rwa [hother j hj hje]⟩
    have hcard' : ((Finset.range m).filter fun i ↦ faceSign f' i ≠ faceSign f i).card = d := by
      rw [hS', Finset.card_erase_of_mem hiMinS, hcard]; omega
    exact Relation.ReflTransGen.head hadj (ih f' hf'_lt p' hp'_open hav' hcard')


end Papers.arxiv_2604_23330

end
