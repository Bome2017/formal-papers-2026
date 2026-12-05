module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grittin Nuntasombat, Nattawut Phetmak,
   Jittat Fakcharoenphol, "Robust Bichromatic Classification in 3D Using Planes and Slices",
   arXiv:2607.19754, https://arxiv.org/abs/2607.19754, DOI:
   https://doi.org/10.1109/ECTI-CON64996.2025.11100624. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19754.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Set.Card


/-!
# Edge Bound for the 3D Upper-Envelope Graph and 2D Polyhedron Dichotomy

This module develops the geometric foundations for the `O(n³)` halfplane algorithm (Section 4,
Theorem 4.1 of `arXiv:2607.19754`):

* **Upper-envelope graph edge bound (`card_upperEnvelopeGraph_edges_le`)**: for any finite set
  `B ⊆ ℝ³`, the strict faces `StrictFace B` of the dual upper envelope `U(B*)` form the vertices
  of a simple graph `upperEnvelopeGraph B` whose straight-line embedding `b ↦ (b₀, b₁) ∈ ℝ²` has
  non-crossing vertex-avoiding edges (with zero general-position assumptions). A self-contained
  sheared vertical sweep-line charging argument proves `|E(upperEnvelopeGraph B)| ≤ 3 * |B|`.
* **Full-dimensional face covering and boundary-ray existence**: every `(x, y) ∈ ℝ²` belongs to the
  closed cell of some `b₀ ∈ StrictFace B`, and every boundary point of that cell lies on the ray
  of an active edge `G.Adj b₀ b₁` of `upperEnvelopeGraph B`.
* **2D polyhedron extreme-point dichotomy**: any nonempty closed convex polyhedron in `ℝ²` defined
  by finitely many linear inequalities contains `(0, 0)`, contains an entire bounding line, or has a
  vertex where two non-parallel defining lines meet.
-/

namespace Papers.arxiv_2607_19754

open Set

/-! ## Strict Faces and the Upper-Envelope Graph -/

/-- A point `b ∈ B` defines a strict 2D face of the dual upper envelope `U(B*)` if there is some
`(x, y) ∈ ℝ²` where `b*(x, y)` strictly exceeds `w*(x, y)` for all other `w ∈ B`. -/
@[expose] public def IsStrictFace (B : Finset Point3) (b : Point3) : Prop :=
  b ∈ B ∧ ∃ x y : ℝ, ∀ w ∈ B, w ≠ b → dualPlaneEval w x y < dualPlaneEval b x y

/-- The subtype of strict upper-envelope faces of `B`. -/
public abbrev StrictFace (B : Finset Point3) : Type :=
  { b : Point3 // IsStrictFace B b }

/-- Distinct strict faces of `U(B*)` have distinct `(x, y)` slope pairs `(b₀, b₁)`. -/
public theorem strictFace_xy_ne {B : Finset Point3} {u v : StrictFace B} (hne : u ≠ v) :
    u.1 0 ≠ v.1 0 ∨ u.1 1 ≠ v.1 1 := by
  by_contra h
  push Not at h
  rcases h with ⟨h0, h1⟩
  have huv_ne : u.1 ≠ v.1 := fun heq ↦ hne (Subtype.ext heq)
  rcases u.2 with ⟨huB, xu, yu, hu⟩
  rcases v.2 with ⟨hvB, xv, yv, hv⟩
  have hlt1 := hu v.1 hvB huv_ne.symm
  have hlt2 := hv u.1 huB huv_ne
  simp only [dualPlaneEval_eq, h0, h1] at hlt1 hlt2
  linarith

/-- Two strict faces `u, v` are adjacent in `upperEnvelopeGraph B` if there is a point `(x, y)`
where `u*(x, y) = v*(x, y)` strictly beats every other strict face `w ∈ StrictFace B`. -/
@[expose] public def upperEnvelopeGraph (B : Finset Point3) : SimpleGraph (StrictFace B) where
  Adj u v :=
    u ≠ v ∧ ∃ x y : ℝ,
      dualPlaneEval u.1 x y = dualPlaneEval v.1 x y ∧
      ∀ w : StrictFace B, w ≠ u → w ≠ v → dualPlaneEval w.1 x y < dualPlaneEval u.1 x y
  symm := ⟨fun _ _ ⟨hne, x, y, heq, hlt⟩ ↦
    ⟨hne.symm, x, y, heq.symm, fun w hwu hwv ↦ heq ▸ hlt w hwv hwu⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-! ## Elementary Sweep-Line Proof of `|E(upperEnvelopeGraph B)| ≤ 3 * |B|` -/

private def AdjPair {α : Type*} (xs : List α) (a b : α) : Prop :=
  ∃ l₁ l₂, xs = l₁ ++ a :: b :: l₂

private theorem adjPair_mem {α : Type*} {xs : List α} {a b : α} (h : AdjPair xs a b) :
    a ∈ xs ∧ b ∈ xs := by
  rcases h with ⟨l₁, l₂, rfl⟩; simp

private theorem adjPair_append_iff {α : Type*} (xs ys : List α) (a b : α) :
    AdjPair (xs ++ ys) a b ↔
      AdjPair xs a b ∨ AdjPair ys a b ∨ (xs.getLast? = some a ∧ ys.head? = some b) := by
  induction xs with
  | nil => simp [AdjPair]
  | cons x xs ih =>
    constructor
    · rintro ⟨l₁, l₂, heq⟩
      cases l₁ with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, htl⟩
        cases xs with
        | nil =>
          right; right
          simp only [List.nil_append] at htl
          rw [htl]; simp
        | cons x2 xs' =>
          simp only [List.cons_append, List.cons.injEq] at htl
          rcases htl with ⟨rfl, _⟩
          left; exact ⟨[], xs', rfl⟩
      | cons y l₁' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, htl⟩
        rcases (ih.mp ⟨l₁', l₂, htl⟩) with ⟨u, v, huv⟩ | hy | ⟨hlast, hhead⟩
        · left; exact ⟨x :: u, v, by simp [huv]⟩
        · exact Or.inr (Or.inl hy)
        · right; right
          refine ⟨?_, hhead⟩
          cases xs with
          | nil => simp at hlast
          | cons _ _ => simpa [List.getLast?_cons_cons] using hlast
    · rintro (⟨l₁, l₂, h⟩ | ⟨l₁, l₂, h⟩ | ⟨hlast, hhead⟩)
      · exact ⟨l₁, l₂ ++ ys, by rw [h]; simp [List.append_assoc]⟩
      · exact ⟨x :: xs ++ l₁, l₂, by rw [h]; simp [List.append_assoc]⟩
      · cases ys with
        | nil => simp at hhead
        | cons y ys' =>
          simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
          have hne : (x :: xs) ≠ [] := List.cons_ne_nil _ _
          have hdl := List.dropLast_append_getLast hne
          have hgl : (x :: xs).getLast hne = a := by
            rw [List.getLast?_eq_some_getLast hne] at hlast
            exact Option.some.inj hlast
          rw [hgl] at hdl
          refine ⟨(x :: xs).dropLast, ys', ?_⟩
          conv_lhs => rw [← hdl]
          simp [List.append_assoc]

private theorem adjPair_splice_break {α : Type*} {P L R Q : List α} {a b : α}
    (hbefore : AdjPair (P ++ L ++ Q) a b) (hafter : ¬ AdjPair (P ++ R ++ Q) a b)
    (hnotL : ¬ (a ∈ L ∧ b ∈ L)) :
    (L = [] ∧ P.getLast? = some a ∧ Q.head? = some b) ∨
    (L ≠ [] ∧ P.getLast? = some a ∧ L.head? = some b) ∨
    (L ≠ [] ∧ L.getLast? = some a ∧ Q.head? = some b) := by
  have hnotP : ¬ AdjPair P a b := fun hP ↦
    hafter ((adjPair_append_iff (P ++ R) Q a b).mpr
      (Or.inl ((adjPair_append_iff P R a b).mpr (Or.inl hP))))
  have hnotQ : ¬ AdjPair Q a b := fun hQ ↦
    hafter ((adjPair_append_iff (P ++ R) Q a b).mpr (Or.inr (Or.inl hQ)))
  rcases (adjPair_append_iff (P ++ L) Q a b).mp hbefore with hPL | hQ | ⟨hlastPL, hheadQ⟩
  · rcases (adjPair_append_iff P L a b).mp hPL with hP | hL | ⟨hlastP, hheadL⟩
    · exact absurd hP hnotP
    · exact absurd (adjPair_mem hL) hnotL
    · have hLne : L ≠ [] := fun h ↦ by rw [h] at hheadL; simp at hheadL
      exact Or.inr (Or.inl ⟨hLne, hlastP, hheadL⟩)
  · exact absurd hQ hnotQ
  · cases hL : L with
    | nil =>
      rw [hL, List.append_nil] at hlastPL
      exact Or.inl ⟨rfl, hlastPL, hheadQ⟩
    | cons l ls =>
      rw [hL, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil l ls)] at hlastPL
      exact Or.inr (Or.inr ⟨List.cons_ne_nil l ls, hlastPL, hheadQ⟩)

private def consecPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: tl => (a, b) :: consecPairs (b :: tl)

private theorem length_le_consecPairs_add_one {α : Type*} (xs : List α) :
    xs.length ≤ (consecPairs xs).length + 1 := by
  match xs with
  | [] => simp [consecPairs]
  | [_] => simp [consecPairs]
  | a :: b :: tl =>
    have ih := length_le_consecPairs_add_one (b :: tl)
    simp only [consecPairs, List.length_cons] at ih ⊢; omega

private theorem mem_consecPairs_adjPair {α : Type*} {xs : List α} {a b : α}
    (h : (a, b) ∈ consecPairs xs) : AdjPair xs a b := by
  match xs with
  | [] => simp [consecPairs] at h
  | [_] => simp [consecPairs] at h
  | x :: y :: tl =>
    simp only [consecPairs, List.mem_cons] at h
    rcases h with heq | h'
    · cases heq; exact ⟨[], tl, rfl⟩
    · rcases mem_consecPairs_adjPair h' with ⟨l₁, l₂, htl⟩
      exact ⟨x :: l₁, l₂, by simp [htl]⟩

private theorem mem_consecPairs_mem {α : Type*} {xs : List α} {a b : α}
    (h : (a, b) ∈ consecPairs xs) : a ∈ xs ∧ b ∈ xs :=
  adjPair_mem (mem_consecPairs_adjPair h)

private theorem nodup_consecPairs_of_nodup {α : Type*} {xs : List α} (hnd : xs.Nodup) :
    (consecPairs xs).Nodup := by
  match xs with
  | [] => simp [consecPairs]
  | [_] => simp [consecPairs]
  | x :: y :: tl =>
    rcases List.nodup_cons.mp hnd with ⟨hx, hnd'⟩
    simp only [consecPairs, List.nodup_cons]
    refine ⟨fun hmem ↦ hx (mem_consecPairs_mem hmem).1, nodup_consecPairs_of_nodup hnd'⟩

private noncomputable def insSort {α : Type*} (key : α → ℝ) (a : α) : List α → List α
  | [] => [a]
  | b :: bs => by classical exact if key a ≤ key b then a :: b :: bs else b :: insSort key a bs

private noncomputable def sortByKey {α : Type*} (key : α → ℝ) : List α → List α
  | [] => []
  | a :: as => insSort key a (sortByKey key as)

private theorem insSort_perm {α : Type*} (key : α → ℝ) (a : α) (xs : List α) :
    (insSort key a xs).Perm (a :: xs) := by
  classical
  induction xs with
  | nil => exact List.Perm.refl _
  | cons b bs ih =>
    unfold insSort
    split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons b).trans (List.Perm.swap b a bs).symm

private theorem sortByKey_perm {α : Type*} (key : α → ℝ) (xs : List α) :
    (sortByKey key xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons a as ih => exact (insSort_perm key a _).trans (ih.cons a)

private theorem insSort_pairwise {α : Type*} (key : α → ℝ) (a : α) (xs : List α)
    (hpw : xs.Pairwise (fun x y ↦ key x ≤ key y)) :
    (insSort key a xs).Pairwise (fun x y ↦ key x ≤ key y) := by
  classical
  induction xs with
  | nil => simp [insSort]
  | cons b bs ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hb, hbs⟩
    unfold insSort
    split_ifs with hle
    · rw [List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨hb, hbs⟩⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hle
      · exact hle.trans (hb x hx')
    · rw [List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, ih hbs⟩
      have hx' := (insSort_perm key a bs).mem_iff.mp hx
      rcases List.mem_cons.mp hx' with rfl | hmem
      · exact (not_le.mp hle).le
      · exact hb x hmem

private theorem sortByKey_pairwise {α : Type*} (key : α → ℝ) (xs : List α) :
    (sortByKey key xs).Pairwise (fun x y ↦ key x ≤ key y) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a as ih => exact insSort_pairwise key a _ ih

private theorem eq_of_perm_pairwise_lt {α : Type*} {key : α → ℝ} {xs ys : List α}
    (hperm : xs.Perm ys) (hxs : xs.Pairwise (fun a b ↦ key a < key b))
    (hys : ys.Pairwise (fun a b ↦ key a < key b)) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.perm_nil.mp hperm.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact absurd (List.perm_nil.mp hperm) (List.cons_ne_nil _ _)
    | cons y ys =>
      rcases List.pairwise_cons.mp hxs with ⟨hx_lt, hxs_pw⟩
      rcases List.pairwise_cons.mp hys with ⟨hy_lt, hys_pw⟩
      have hxy : x = y := by
        by_contra hne
        have hx_in : x ∈ ys :=
          (List.mem_cons.mp (hperm.mem_iff.mp List.mem_cons_self)).resolve_left hne
        have hy_in : y ∈ xs :=
          (List.mem_cons.mp (hperm.symm.mem_iff.mp List.mem_cons_self)).resolve_left (Ne.symm hne)
        linarith [hx_lt y hy_in, hy_lt x hx_in]
      subst hxy
      exact congr_arg (x :: ·) (ih ((List.perm_cons x).mp hperm) hxs_pw hys_pw)

/-- Affine IVT on `[a, b]`: if affine `f, g` satisfy `f a < g a` and `g b ≤ f b` with `a < b`,
they meet at some `t ∈ (a, b]` (strictly in `(a, b)` if `g b < f b`). -/
private theorem affine_meet_point {m1 c1 m2 c2 a b : ℝ} (hab : a < b)
    (ha : m1 * a + c1 < m2 * a + c2) (hb : m2 * b + c2 ≤ m1 * b + c1) :
    ∃ t : ℝ, a < t ∧ t ≤ b ∧ (m2 * b + c2 < m1 * b + c1 → t < b) ∧
      m1 * t + c1 = m2 * t + c2 := by
  set dA := (m2 * a + c2) - (m1 * a + c1)
  set dB := (m1 * b + c1) - (m2 * b + c2)
  have hdA : 0 < dA := sub_pos.mpr ha
  have hdB : 0 ≤ dB := sub_nonneg.mpr hb
  have hsum : 0 < dA + dB := by linarith
  let lam := dA / (dA + dB)
  have hlam0 : 0 < lam := div_pos hdA hsum
  have hlam1 : lam ≤ 1 := (div_le_one hsum).mpr (by linarith)
  refine ⟨a + lam * (b - a), by nlinarith, by nlinarith, fun hstrict ↦ ?_, ?_⟩
  · have hdB_pos : 0 < dB := sub_pos.mpr hstrict
    have hlam_lt : lam < 1 := (div_lt_one hsum).mpr (by linarith)
    nlinarith
  · have hslope : (m1 - m2) * (b - a) = dA + dB := by dsimp only [dA, dB]; ring
    have hstep : (m1 - m2) * (lam * (b - a)) = dA := by
      rw [show (m1 - m2) * (lam * (b - a)) = lam * ((m1 - m2) * (b - a)) by ring, hslope]
      dsimp only [lam]; field_simp [hsum.ne']
    have hident : (m1 * (a + lam * (b - a)) + c1) - (m2 * (a + lam * (b - a)) + c2) =
        -dA + (m1 - m2) * (lam * (b - a)) := by dsimp only [dA]; ring
    linarith

private theorem pairwise_and_intro {α : Type*} {R S : α → α → Prop} {xs : List α}
    (hR : xs.Pairwise R) (hS : xs.Pairwise S) : xs.Pairwise (fun a b ↦ R a b ∧ S a b) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hR with ⟨hRx, hRxs⟩
    rcases List.pairwise_cons.mp hS with ⟨hSx, hSxs⟩
    exact List.pairwise_cons.mpr ⟨fun y hy ↦ ⟨hRx y hy, hSx y hy⟩, ih hRxs hSxs⟩

/-- Vertex-avoidance for sheared segments of `upperEnvelopeGraph B`. -/
private theorem strictFace_no_vert {B : Finset Point3} {m : ℝ} {u v w : Point3}
    (hu : IsStrictFace B u) (hv : IsStrictFace B v) (hw : IsStrictFace B w)
    (hadj : (upperEnvelopeGraph B).Adj ⟨u, hu⟩ ⟨v, hv⟩)
    (h1 : u 0 + m * u 1 < w 0 + m * w 1) (h2 : w 0 + m * w 1 < v 0 + m * v 1) :
    u 1 + (((w 0 + m * w 1) - (u 0 + m * u 1)) /
      ((v 0 + m * v 1) - (u 0 + m * u 1))) * (v 1 - u 1) ≠ w 1 := by
  intro hYeq
  let Xu := u 0 + m * u 1; let Xv := v 0 + m * v 1; let Xw := w 0 + m * w 1
  let lam := (Xw - Xu) / (Xv - Xu)
  have hden : 0 < Xv - Xu := sub_pos.mpr (h1.trans h2)
  have hlam0 : 0 < lam := div_pos (sub_pos.mpr h1) hden
  have hlam1 : lam < 1 := (div_lt_one hden).mpr (by dsimp only [Xu, Xv, Xw]; linarith)
  have hy_eq : w 1 = (1 - lam) * u 1 + lam * v 1 := by dsimp only [lam, Xu, Xv, Xw]; linarith
  have hx_X : Xw = (1 - lam) * Xu + lam * Xv := by
    dsimp only [lam]; field_simp [hden.ne']; ring
  have hx_eq : w 0 = (1 - lam) * u 0 + lam * v 0 := by
    dsimp only [Xu, Xv, Xw] at hx_X
    linear_combination hx_X - m * hy_eq
  have hwu : (⟨w, hw⟩ : StrictFace B) ≠ ⟨u, hu⟩ := fun h ↦ by
    have : w = u := congr_arg Subtype.val h; subst this; linarith
  have hwv : (⟨w, hw⟩ : StrictFace B) ≠ ⟨v, hv⟩ := fun h ↦ by
    have : w = v := congr_arg Subtype.val h; subst this; linarith
  rcases hadj with ⟨_, x₀, y₀, heq0, hlt0⟩
  have hw_lt0 := hlt0 ⟨w, hw⟩ hwu hwv
  have hcomb0 : (1 - lam) * dualPlaneEval u x₀ y₀ + lam * dualPlaneEval v x₀ y₀ =
      dualPlaneEval u x₀ y₀ := by rw [heq0]; ring
  simp only [dualPlaneEval_eq] at hw_lt0 hcomb0
  have hlin0 : (1 - lam) * (u 0 * x₀ + u 1 * y₀ - u 2) + lam * (v 0 * x₀ + v 1 * y₀ - v 2) -
      (w 0 * x₀ + w 1 * y₀ - w 2) = w 2 - ((1 - lam) * u 2 + lam * v 2) := by
    linear_combination -x₀ * hx_eq - y₀ * hy_eq
  have hz1 : (1 - lam) * u 2 + lam * v 2 < w 2 := by linarith
  rcases hw with ⟨_, xw, yw, hw_str⟩
  have hu_lt := hw_str u hu.1 (fun h ↦ hwu (Subtype.ext h.symm))
  have hv_lt := hw_str v hv.1 (fun h ↦ hwv (Subtype.ext h.symm))
  have hcombw : (1 - lam) * dualPlaneEval u xw yw + lam * dualPlaneEval v xw yw <
      dualPlaneEval w xw yw := by nlinarith
  simp only [dualPlaneEval_eq] at hcombw
  have hlinw : (w 0 * xw + w 1 * yw - w 2) -
      ((1 - lam) * (u 0 * xw + u 1 * yw - u 2) + lam * (v 0 * xw + v 1 * yw - v 2)) =
      ((1 - lam) * u 2 + lam * v 2) - w 2 := by
    linear_combination xw * hx_eq + yw * hy_eq
  linarith

/-- No-crossing for sheared segments of `upperEnvelopeGraph B`. -/
private theorem strictFace_no_cross {B : Finset Point3} {m : ℝ} {e₁ e₂ : Point3 × Point3}
    (hu1 : IsStrictFace B e₁.1) (hv1 : IsStrictFace B e₁.2)
    (hu2 : IsStrictFace B e₂.1) (hv2 : IsStrictFace B e₂.2)
    (hadj1 : (upperEnvelopeGraph B).Adj ⟨e₁.1, hu1⟩ ⟨e₁.2, hv1⟩)
    (hadj2 : (upperEnvelopeGraph B).Adj ⟨e₂.1, hu2⟩ ⟨e₂.2, hv2⟩)
    (hne_e : e₁ ≠ e₂) {t : ℝ}
    (h1a : e₁.1 0 + m * e₁.1 1 < t) (h1b : t < e₁.2 0 + m * e₁.2 1)
    (h2a : e₂.1 0 + m * e₂.1 1 < t) (h2b : t < e₂.2 0 + m * e₂.2 1) :
    e₁.1 1 + ((t - (e₁.1 0 + m * e₁.1 1)) /
      ((e₁.2 0 + m * e₁.2 1) - (e₁.1 0 + m * e₁.1 1))) * (e₁.2 1 - e₁.1 1) ≠
    e₂.1 1 + ((t - (e₂.1 0 + m * e₂.1 1)) /
      ((e₂.2 0 + m * e₂.2 1) - (e₂.1 0 + m * e₂.1 1))) * (e₂.2 1 - e₂.1 1) := by
  intro hYeq
  let X1a := e₁.1 0 + m * e₁.1 1; let X1b := e₁.2 0 + m * e₁.2 1
  let X2a := e₂.1 0 + m * e₂.1 1; let X2b := e₂.2 0 + m * e₂.2 1
  let lam1 := (t - X1a) / (X1b - X1a)
  let lam2 := (t - X2a) / (X2b - X2a)
  have hd1 : 0 < X1b - X1a := sub_pos.mpr (h1a.trans h1b)
  have hd2 : 0 < X2b - X2a := sub_pos.mpr (h2a.trans h2b)
  have hl10 : 0 < lam1 := div_pos (sub_pos.mpr h1a) hd1
  have hl11 : lam1 < 1 := (div_lt_one hd1).mpr (by dsimp only [X1a, X1b]; linarith)
  have hl20 : 0 < lam2 := div_pos (sub_pos.mpr h2a) hd2
  have hl21 : lam2 < 1 := (div_lt_one hd2).mpr (by dsimp only [X2a, X2b]; linarith)
  have hy_eq : (1 - lam1) * e₁.1 1 + lam1 * e₁.2 1 = (1 - lam2) * e₂.1 1 + lam2 * e₂.2 1 := by
    dsimp only [lam1, lam2, X1a, X1b, X2a, X2b]; linarith
  have hx_X1 : (1 - lam1) * X1a + lam1 * X1b = t := by
    dsimp only [lam1]; field_simp [hd1.ne']; ring
  have hx_X2 : (1 - lam2) * X2a + lam2 * X2b = t := by
    dsimp only [lam2]; field_simp [hd2.ne']; ring
  have hx_eq : (1 - lam1) * e₁.1 0 + lam1 * e₁.2 0 = (1 - lam2) * e₂.1 0 + lam2 * e₂.2 0 := by
    dsimp only [X1a, X1b, X2a, X2b] at hx_X1 hx_X2
    linear_combination hx_X1 - hx_X2 - m * hy_eq
  let u₁ : StrictFace B := ⟨e₁.1, hu1⟩; let v₁ : StrictFace B := ⟨e₁.2, hv1⟩
  let u₂ : StrictFace B := ⟨e₂.1, hu2⟩; let v₂ : StrictFace B := ⟨e₂.2, hv2⟩
  have hnot_both1 : (u₂ ≠ u₁ ∧ u₂ ≠ v₁) ∨ (v₂ ≠ u₁ ∧ v₂ ≠ v₁) := by
    by_contra h; push Not at h; rcases h with ⟨hA, hB⟩
    by_cases h1 : u₂ = u₁
    · by_cases h2 : v₂ = u₁
      · exact hadj2.1 (h1.trans h2.symm)
      · exact hne_e (Prod.ext (congr_arg Subtype.val h1.symm)
          (congr_arg Subtype.val (hB h2).symm))
    · have h1v : u₂ = v₁ := hA h1
      have : e₂.1 = e₁.2 := congr_arg Subtype.val h1v
      rw [this] at h2a; linarith
  have hnot_both2 : (u₁ ≠ u₂ ∧ u₁ ≠ v₂) ∨ (v₁ ≠ u₂ ∧ v₁ ≠ v₂) := by
    by_contra h; push Not at h; rcases h with ⟨hA, hB⟩
    by_cases h1 : u₁ = u₂
    · by_cases h2 : v₁ = u₂
      · exact hadj1.1 (h1.trans h2.symm)
      · exact hne_e (Prod.ext (congr_arg Subtype.val h1) (congr_arg Subtype.val (hB h2)))
    · have h1v : u₁ = v₂ := hA h1
      have : e₁.1 = e₂.2 := congr_arg Subtype.val h1v
      rw [this] at h1a; linarith
  rcases hadj1 with ⟨_, x₁, y₁, heq₁, hlt₁⟩
  rcases hadj2 with ⟨_, x₂, y₂, heq₂, hlt₂⟩
  have hle1 : ∀ w : StrictFace B, dualPlaneEval w.1 x₁ y₁ ≤ dualPlaneEval u₁.1 x₁ y₁ := fun w ↦ by
    by_cases h1 : w = u₁; · rw [h1]
    · by_cases h2 : w = v₁; · rw [h2, heq₁]
      · exact (hlt₁ w h1 h2).le
  have hle2 : ∀ w : StrictFace B, dualPlaneEval w.1 x₂ y₂ ≤ dualPlaneEval u₂.1 x₂ y₂ := fun w ↦ by
    by_cases h1 : w = u₂; · rw [h1]
    · by_cases h2 : w = v₂; · rw [h2, heq₂]
      · exact (hlt₂ w h1 h2).le
  have hs1 : (1 - lam2) * dualPlaneEval u₂.1 x₁ y₁ + lam2 * dualPlaneEval v₂.1 x₁ y₁ <
      (1 - lam1) * dualPlaneEval u₁.1 x₁ y₁ + lam1 * dualPlaneEval v₁.1 x₁ y₁ := by
    rw [← heq₁]
    rcases hnot_both1 with ⟨a, b⟩ | ⟨a, b⟩
    · have := hlt₁ u₂ a b; have := hle1 v₂; nlinarith
    · have := hle1 u₂; have := hlt₁ v₂ a b; nlinarith
  have hs2 : (1 - lam1) * dualPlaneEval u₁.1 x₂ y₂ + lam1 * dualPlaneEval v₁.1 x₂ y₂ <
      (1 - lam2) * dualPlaneEval u₂.1 x₂ y₂ + lam2 * dualPlaneEval v₂.1 x₂ y₂ := by
    rw [← heq₂]
    rcases hnot_both2 with ⟨a, b⟩ | ⟨a, b⟩
    · have := hlt₂ u₁ a b; have := hle2 v₁; nlinarith
    · have := hle2 u₁; have := hlt₂ v₁ a b; nlinarith
  simp only [dualPlaneEval_eq] at hs1 hs2
  have hlin1 : ((1 - lam1) * (e₁.1 0 * x₁ + e₁.1 1 * y₁ - e₁.1 2) +
        lam1 * (e₁.2 0 * x₁ + e₁.2 1 * y₁ - e₁.2 2)) -
      ((1 - lam2) * (e₂.1 0 * x₁ + e₂.1 1 * y₁ - e₂.1 2) +
        lam2 * (e₂.2 0 * x₁ + e₂.2 1 * y₁ - e₂.2 2)) =
      ((1 - lam2) * e₂.1 2 + lam2 * e₂.2 2) - ((1 - lam1) * e₁.1 2 + lam1 * e₁.2 2) := by
    linear_combination x₁ * hx_eq + y₁ * hy_eq
  have hlin2 : ((1 - lam2) * (e₂.1 0 * x₂ + e₂.1 1 * y₂ - e₂.1 2) +
        lam2 * (e₂.2 0 * x₂ + e₂.2 1 * y₂ - e₂.2 2)) -
      ((1 - lam1) * (e₁.1 0 * x₂ + e₁.1 1 * y₂ - e₁.1 2) +
        lam1 * (e₁.2 0 * x₂ + e₁.2 1 * y₂ - e₁.2 2)) =
      ((1 - lam1) * e₁.1 2 + lam1 * e₁.2 2) - ((1 - lam2) * e₂.1 2 + lam2 * e₂.2 2) := by
    linear_combination -x₂ * hx_eq - y₂ * hy_eq
  linarith

/-- The upper-envelope graph of any finite `B ⊆ ℝ³` has at most `3 * B.card` edges, proved
directly by a sheared vertical sweep-line charging argument (zero general-position assumptions). -/
public theorem card_upperEnvelopeGraph_edges_le (B : Finset Point3) :
    (upperEnvelopeGraph B).edgeSet.ncard ≤ 3 * B.card := by
  classical
  let G := upperEnvelopeGraph B
  let Vfin : Finset Point3 := B.filter (IsStrictFace B)
  have hVfin_le : Vfin.card ≤ B.card := Finset.card_filter_le B _
  -- Step 1: pick a shear slope `m : ℝ` making `X p = p 0 + m * p 1` injective on `Vfin`.
  let badM : Finset ℝ := (Vfin ×ˢ Vfin).image (fun pq ↦ -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))
  let m : ℝ := (if h : badM.Nonempty then badM.max' h else 0) + 1
  let X : Point3 → ℝ := fun p ↦ p 0 + m * p 1
  have hX_inj : ∀ u ∈ Vfin, ∀ v ∈ Vfin, u ≠ v → X u ≠ X v := by
    intro u hu v hv huv hXeq
    have hu_sf : IsStrictFace B u := (Finset.mem_filter.mp hu).2
    have hv_sf : IsStrictFace B v := (Finset.mem_filter.mp hv).2
    have hxy := strictFace_xy_ne (u := ⟨u, hu_sf⟩) (v := ⟨v, hv_sf⟩)
      (fun h ↦ huv (congr_arg Subtype.val h))
    by_cases h1 : u 1 - v 1 = 0
    · have h1' : u 1 = v 1 := sub_eq_zero.mp h1
      have h0 : u 0 = v 0 := by simp only [X, h1'] at hXeq; linarith
      rcases hxy with hx | hy
      · exact hx h0
      · exact hy h1'
    · have hm_eq : m = -(u 0 - v 0) / (u 1 - v 1) := by
        rw [eq_div_iff h1]; simp only [X] at hXeq; linarith
      have hmem : m ∈ badM := Finset.mem_image.mpr ⟨(u, v), Finset.mk_mem_product hu hv, hm_eq.symm⟩
      have hne_bad : badM.Nonempty := ⟨m, hmem⟩
      have hle := Finset.le_max' badM m hmem
      simp only [m, hne_bad, ↓reduceDIte] at hle; linarith
  -- Step 2: sort `Vfin` by strictly increasing `X`.
  let vs : List Point3 := sortByKey X Vfin.toList
  have hvs_perm : vs.Perm Vfin.toList := sortByKey_perm X Vfin.toList
  have hvs_nd : vs.Nodup := hvs_perm.nodup_iff.mpr Vfin.nodup_toList
  have hvs_mem : ∀ p, p ∈ vs ↔ p ∈ Vfin := fun p ↦ by
    rw [hvs_perm.mem_iff, Finset.mem_toList]
  have hvs_len : vs.length = Vfin.card := by
    rw [hvs_perm.length_eq, Finset.length_toList]
  have hvs_lt : vs.Pairwise (fun u v ↦ X u < X v) := by
    have hle := sortByKey_pairwise X Vfin.toList
    have hne_pw : vs.Pairwise (· ≠ ·) := hvs_nd
    exact (pairwise_and_intro hle hne_pw).imp_of_mem fun {u v} hu hv ⟨h1, h2⟩ ↦
      lt_of_le_of_ne h1 (hX_inj u ((hvs_mem u).mp hu) v ((hvs_mem v).mp hv) h2)
  set mV := vs.length
  -- Unique index `idx p` in `vs` for `p ∈ Vfin`.
  let idx : Point3 → ℕ := fun p ↦ vs.idxOf p
  have hidx_lt : ∀ p ∈ Vfin, idx p < mV := fun p hp ↦
    List.idxOf_lt_length_iff.mpr ((hvs_mem p).mpr hp)
  have hidx_get : ∀ p (hp : p ∈ Vfin), vs[idx p]'(hidx_lt p hp) = p :=
    fun p hp ↦ List.getElem_idxOf (hidx_lt p hp)
  have hget_idx : ∀ (i : ℕ) (hi : i < mV), idx (vs[i]'hi) = i := fun i hi ↦
    List.Nodup.idxOf_getElem hvs_nd i hi
  have hX_lt_iff_idx : ∀ u ∈ Vfin, ∀ v ∈ Vfin, X u < X v ↔ idx u < idx v := by
    intro u hu v hv
    have hiu := hidx_lt u hu; have hiv := hidx_lt v hv
    have hpw_get := List.pairwise_iff_getElem.mp hvs_lt
    constructor
    · intro hlt
      by_contra hge; push Not at hge
      rcases lt_or_eq_of_le hge with hlt' | heq
      · have := hpw_get (idx v) (idx u) hiv hiu hlt'
        rw [hidx_get v hv, hidx_get u hu] at this; linarith
      · have hvu : v = u := by
          rw [← hidx_get v hv, ← hidx_get u hu]; congr 1
        subst hvu; exact lt_irrefl _ hlt
    · intro hlt
      have := hpw_get (idx u) (idx v) hiu hiv hlt
      rwa [hidx_get u hu, hidx_get v hv] at this
  -- Step 3: oriented edge set `Eset` (`X e.1 < X e.2`) in bijection with `G.edgeSet`.
  let Eset : Finset (Point3 × Point3) :=
    (Vfin ×ˢ Vfin).filter (fun pq ↦
      X pq.1 < X pq.2 ∧
      ∃ (h1 : IsStrictFace B pq.1) (h2 : IsStrictFace B pq.2), G.Adj ⟨pq.1, h1⟩ ⟨pq.2, h2⟩)
  have hEset_card : G.edgeSet.ncard = Eset.card := by
    have hfinV : Finite (StrictFace B) :=
      Finite.of_injective (fun x : StrictFace B ↦ (⟨x.1, x.2.1⟩ : { p // p ∈ B }))
        (fun _ _ h ↦ Subtype.ext (congr_arg (fun y : { p // p ∈ B } ↦ y.1) h))
    have hfinE : G.edgeSet.Finite := Set.toFinite G.edgeSet
    have hfinE_sub : Finite { e // e ∈ G.edgeSet } := hfinE.to_subtype
    let φ : { e // e ∈ Eset } → { e // e ∈ G.edgeSet } := fun e ↦
      let hf := (Finset.mem_filter.mp e.2).2.2
      ⟨s(⟨e.1.1, hf.choose⟩, ⟨e.1.2, hf.choose_spec.choose⟩), hf.choose_spec.choose_spec⟩
    have hφ_bij : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨u₁, v₁⟩, h1⟩ ⟨⟨u₂, v₂⟩, h2⟩ hEq
        have hsym := congr_arg Subtype.val hEq
        dsimp only [φ] at hsym
        have hlt1 : X u₁ < X v₁ := (Finset.mem_filter.mp h1).2.1
        have hlt2 : X u₂ < X v₂ := (Finset.mem_filter.mp h2).2.1
        rcases Sym2.eq_iff.mp hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · apply Subtype.ext; exact Prod.ext (congr_arg Subtype.val ha) (congr_arg Subtype.val hb)
        · exfalso
          have ha' : u₁ = v₂ := congr_arg Subtype.val ha
          have hb' : v₁ = u₂ := congr_arg Subtype.val hb
          rw [ha', hb'] at hlt1; linarith
      · rintro ⟨e, he⟩
        refine Sym2.ind (fun u v huv ↦ ?_) e he
        have huV : u.1 ∈ Vfin := Finset.mem_filter.mpr ⟨u.2.1, u.2⟩
        have hvV : v.1 ∈ Vfin := Finset.mem_filter.mpr ⟨v.2.1, v.2⟩
        have hne_uv : u.1 ≠ v.1 := fun h ↦ huv.1 (Subtype.ext h)
        rcases lt_or_gt_of_ne (hX_inj u.1 huV v.1 hvV hne_uv) with hlt | hgt
        · refine ⟨⟨(u.1, v.1), Finset.mem_filter.mpr
            ⟨Finset.mk_mem_product huV hvV, hlt, u.2, v.2, huv⟩⟩, ?_⟩
          apply Subtype.ext; rfl
        · refine ⟨⟨(v.1, u.1), Finset.mem_filter.mpr
            ⟨Finset.mk_mem_product hvV huV, hgt, v.2, u.2, huv.symm⟩⟩, ?_⟩
          apply Subtype.ext; exact Sym2.eq_swap
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective φ hφ_bij),
      Nat.card_eq_fintype_card, Fintype.card_coe]
  -- Step 4: height function `Y e t` on edges `e ∈ Eset`, plus vertex-avoidance & no-crossing!
  let Y : (Point3 × Point3) → ℝ → ℝ := fun e t ↦
    e.1 1 + ((t - X e.1) / (X e.2 - X e.1)) * (e.2 1 - e.1 1)
  have hY_affine : ∀ e : Point3 × Point3, ∃ sl ic : ℝ, ∀ t : ℝ, Y e t = sl * t + ic := by
    intro e
    refine ⟨(e.2 1 - e.1 1) / (X e.2 - X e.1),
      e.1 1 - X e.1 * ((e.2 1 - e.1 1) / (X e.2 - X e.1)), fun t ↦ ?_⟩
    dsimp only [Y]; ring
  have hY_left : ∀ e ∈ Eset, Y e (X e.1) = e.1 1 := fun e _ ↦ by simp [Y]
  have hY_right : ∀ e ∈ Eset, Y e (X e.2) = e.2 1 := fun e he ↦ by
    have hlt : X e.1 < X e.2 := (Finset.mem_filter.mp he).2.1
    have hne : X e.2 - X e.1 ≠ 0 := (sub_pos.mpr hlt).ne'
    dsimp only [Y]; field_simp [hne]; ring
  -- Vertex-avoidance: for `e ∈ Eset` and `w ∈ Vfin` with `X e.1 < X w < X e.2`, `Y e (X w) ≠ w 1`.
  have hno_vert : ∀ e ∈ Eset, ∀ w ∈ Vfin, X e.1 < X w → X w < X e.2 → Y e (X w) ≠ w 1 := by
    intro e he w hw h1 h2
    rcases Finset.mem_filter.mp he with ⟨_, _, hu_sf, hv_sf, hadj⟩
    exact strictFace_no_vert hu_sf hv_sf (Finset.mem_filter.mp hw).2 hadj h1 h2
  -- No-crossing: distinct `e₁, e₂ ∈ Eset` never cross strictly inside their common span.
  have hno_cross : ∀ e₁ ∈ Eset, ∀ e₂ ∈ Eset, e₁ ≠ e₂ → ∀ t : ℝ,
      X e₁.1 < t → t < X e₁.2 → X e₂.1 < t → t < X e₂.2 → Y e₁ t ≠ Y e₂ t := by
    intro e₁ he₁ e₂ he₂ hne_e t h1a h1b h2a h2b
    rcases Finset.mem_filter.mp he₁ with ⟨_, _, hu1, hv1, hadj1⟩
    rcases Finset.mem_filter.mp he₂ with ⟨_, _, hu2, hv2, hadj2⟩
    exact strictFace_no_cross hu1 hv1 hu2 hv2 hadj1 hadj2 hne_e h1a h1b h2a h2b
  -- Step 5: slab midpoints `mid k` and sorted active-edge lists `S k` (`0 ≤ k ≤ mV`).
  let mid : ℕ → ℝ := fun k ↦
    if hk1 : 1 ≤ k then
      if hk2 : k < mV then (X (vs[k - 1]'(by omega)) + X (vs[k]'hk2)) / 2 else 0
    else 0
  have hmid_bounds : ∀ k (hk1 : 1 ≤ k) (hk2 : k < mV),
      X (vs[k - 1]'(by omega)) < mid k ∧ mid k < X (vs[k]'hk2) := by
    intro k hk1 hk2
    have hlt := (List.pairwise_iff_getElem.mp hvs_lt) (k - 1) k (by omega) hk2 (by omega)
    simp only [mid, hk1, hk2, ↓reduceDIte]
    constructor <;> linarith
  have hmid_edge : ∀ k, 1 ≤ k → k < mV → ∀ e ∈ Eset,
      idx e.1 < k → k ≤ idx e.2 → X e.1 < mid k ∧ mid k < X e.2 := by
    intro k hk1 hk2 e he h1 h2
    have he1V : e.1 ∈ Vfin := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    have he2V : e.2 ∈ Vfin := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
    have hm := hmid_bounds k hk1 hk2
    have hle1 : X e.1 ≤ X (vs[k - 1]'(by omega)) := by
      rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt h1) with hlt | heq
      · have hpw := (List.pairwise_iff_getElem.mp hvs_lt) (idx e.1) (k - 1)
          (hidx_lt e.1 he1V) (by omega) hlt
        rw [hidx_get e.1 he1V] at hpw; exact hpw.le
      · rw [← hidx_get e.1 he1V]; simp [heq]
    have hle2 : X (vs[k]'hk2) ≤ X e.2 := by
      rcases lt_or_eq_of_le h2 with hlt | heq
      · have hpw := (List.pairwise_iff_getElem.mp hvs_lt) k (idx e.2)
          hk2 (hidx_lt e.2 he2V) hlt
        rw [hidx_get e.2 he2V] at hpw; exact hpw.le
      · rw [← hidx_get e.2 he2V]; simp [heq]
    exact ⟨lt_of_le_of_lt hle1 hm.1, lt_of_lt_of_le hm.2 hle2⟩
  let A : ℕ → Finset (Point3 × Point3) := fun k ↦
    Eset.filter (fun e ↦ idx e.1 < k ∧ k ≤ idx e.2)
  let S : ℕ → List (Point3 × Point3) := fun k ↦
    sortByKey (fun e ↦ Y e (mid k)) (A k).toList
  have hS_nil_0 : S 0 = [] := by
    have hA0 : A 0 = ∅ := by ext e; simp [A]
    simp [S, hA0, sortByKey]
  have hS_nil_mV : S mV = [] := by
    have hAm : A mV = ∅ := by
      ext e; simp only [A, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro he _ hle
      have he2V : e.2 ∈ Vfin := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
      have := hidx_lt e.2 he2V; omega
    simp [S, hAm, sortByKey]
  have hS_mem : ∀ k e, e ∈ S k ↔ e ∈ Eset ∧ idx e.1 < k ∧ k ≤ idx e.2 := by
    intro k e
    simp only [S, (sortByKey_perm _ _).mem_iff, Finset.mem_toList, A, Finset.mem_filter]
  have hS_nd : ∀ k, (S k).Nodup := fun k ↦
    (sortByKey_perm _ _).nodup_iff.mpr (A k).nodup_toList
  have hS_pw : ∀ k, 1 ≤ k → k < mV → (S k).Pairwise (fun a b ↦ Y a (mid k) < Y b (mid k)) := by
    intro k hk1 hk2
    have hle := sortByKey_pairwise (fun e ↦ Y e (mid k)) (A k).toList
    exact (pairwise_and_intro hle (hS_nd k)).imp_of_mem fun {a b} ha hb ⟨h1, h2⟩ ↦ by
      rcases (hS_mem k a).mp ha with ⟨haE, ha1, ha2⟩
      rcases (hS_mem k b).mp hb with ⟨hbE, hb1, hb2⟩
      have hma := hmid_edge k hk1 hk2 a haE ha1 ha2
      have hmb := hmid_edge k hk1 hk2 b hbE hb1 hb2
      exact lt_of_le_of_ne h1 (hno_cross a haE b hbE h2 (mid k) hma.1 hma.2 hmb.1 hmb.2)
  -- Order transfer lemma: two distinct edges `e₁, e₂` cannot strictly reverse order across `[a, b]`
  -- inside their common closed x-span.
  have horder_le : ∀ e₁ ∈ Eset, ∀ e₂ ∈ Eset, e₁ ≠ e₂ → ∀ a b : ℝ, a < b →
      X e₁.1 ≤ a → b ≤ X e₁.2 → X e₂.1 ≤ a → b ≤ X e₂.2 →
      (Y e₁ a < Y e₂ a → Y e₁ b ≤ Y e₂ b) ∧ (Y e₁ b < Y e₂ b → Y e₁ a ≤ Y e₂ a) := by
    intro e₁ he₁ e₂ he₂ hne a b hab h1a h1b h2a h2b
    rcases hY_affine e₁ with ⟨m1, c1, hm1⟩
    rcases hY_affine e₂ with ⟨m2, c2, hm2⟩
    constructor
    · intro ha
      by_contra hgt; push Not at hgt
      rw [hm1, hm2] at ha hgt
      rcases affine_meet_point hab ha hgt.le with ⟨t, hta, _, hstrict, heq⟩
      have htb := hstrict hgt
      rw [← hm1, ← hm2] at heq
      exact hno_cross e₁ he₁ e₂ he₂ hne t (h1a.trans_lt hta) (htb.trans_le h1b)
        (h2a.trans_lt hta) (htb.trans_le h2b) heq
    · intro hb
      by_contra hgt; push Not at hgt
      rw [hm1, hm2] at hb hgt
      rcases affine_meet_point hab hgt hb.le with ⟨t, hta, _, hstrict, heq⟩
      have htb := hstrict hb
      rw [← hm1, ← hm2] at heq
      exact hno_cross e₂ he₂ e₁ he₁ hne.symm t (h2a.trans_lt hta) (htb.trans_le h2b)
        (h1a.trans_lt hta) (htb.trans_le h1b) heq
  -- Step 6: contiguous-splice decomposition at every vertex `k < mV`.
  let Plist : (k : ℕ) → k < mV → List (Point3 × Point3) := fun k hk ↦
    (S k).filter (fun e ↦ decide (idx e.2 ≠ k ∧ Y e (X (vs[k]'hk)) < (vs[k]'hk) 1))
  let Llist : ℕ → List (Point3 × Point3) := fun k ↦
    (S k).filter (fun e ↦ decide (idx e.2 = k))
  let Qlist : (k : ℕ) → k < mV → List (Point3 × Point3) := fun k hk ↦
    (S k).filter (fun e ↦ decide (idx e.2 ≠ k ∧ (vs[k]'hk) 1 < Y e (X (vs[k]'hk))))
  let Rlist : ℕ → List (Point3 × Point3) := fun k ↦
    (S (k + 1)).filter (fun e ↦ decide (idx e.1 = k))
  have hsplice : ∀ (k : ℕ) (hk : k < mV),
      S k = Plist k hk ++ Llist k ++ Qlist k hk ∧
      S (k + 1) = Plist k hk ++ Rlist k ++ Qlist k hk := by
    intro k hk
    set v := vs[k]'hk
    have hvV : v ∈ Vfin := (hvs_mem v).mp (List.getElem_mem hk)
    have hidx_v : idx v = k := hget_idx k hk
    -- Helper: any `e ∈ S k` with `idx e.2 ≠ k` strictly spans `X v` (`X e.1 < X v < X e.2`).
    have hspan_v : ∀ e ∈ S k, idx e.2 ≠ k → X e.1 < X v ∧ X v < X e.2 := by
      intro e he hne
      rcases (hS_mem k e).mp he with ⟨heE, h1, h2⟩
      have he1V : e.1 ∈ Vfin := (Finset.mem_product.mp (Finset.mem_filter.mp heE).1).1
      have he2V : e.2 ∈ Vfin := (Finset.mem_product.mp (Finset.mem_filter.mp heE).1).2
      exact ⟨(hX_lt_iff_idx e.1 he1V v hvV).mpr (by omega),
        (hX_lt_iff_idx v hvV e.2 he2V).mpr (by omega)⟩
    -- 1. Prove `S k = Plist k hk ++ Llist k ++ Qlist k hk`.
    have hSk_eq : S k = Plist k hk ++ Llist k ++ Qlist k hk := by
      by_cases hk0 : k = 0
      · subst hk0; simp [Plist, Llist, Qlist, hS_nil_0]
      · have hk1 : 1 ≤ k := by omega
        have hSk_pw := hS_pw k hk1 hk
        have hperm1 : (Plist k hk ++ Llist k ++ Qlist k hk).Perm (S k) := by
          rw [List.perm_ext_iff_of_nodup]
          · intro e
            simp only [Plist, Llist, Qlist, List.mem_append, List.mem_filter, decide_eq_true_eq]
            constructor
            · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
            · intro he
              by_cases h2 : idx e.2 = k
              · exact Or.inl (Or.inr ⟨he, h2⟩)
              · have hsp := hspan_v e he h2
                have hneY := hno_vert e ((hS_mem k e).mp he).1 v hvV hsp.1 hsp.2
                rcases lt_or_gt_of_ne hneY with hlt | hgt
                · exact Or.inl (Or.inl ⟨he, h2, hlt⟩)
                · exact Or.inr ⟨he, h2, hgt⟩
          · have hnd := hS_nd k
            refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd.filter _, hnd.filter _, ?_⟩,
              hnd.filter _, ?_⟩
            · intro a ha b hb hab; subst hab
              simp only [Plist, Llist, List.mem_filter, decide_eq_true_eq] at ha hb
              exact ha.2.1 hb.2
            · intro a ha b hb hab; subst hab
              simp only [Plist, Llist, Qlist, List.mem_append, List.mem_filter,
                decide_eq_true_eq] at ha hb
              rcases ha with ⟨_, _, hlt⟩ | ⟨_, heq⟩
              · linarith [hb.2.2]
              · exact hb.2.1 heq
          · exact hS_nd k
        have hPLQ_pw : (Plist k hk ++ Llist k ++ Qlist k hk).Pairwise
            (fun a b ↦ Y a (mid k) < Y b (mid k)) := by
          have hP_pw : (Plist k hk).Pairwise (fun a b ↦ Y a (mid k) < Y b (mid k)) :=
            hSk_pw.filter _
          have hL_pw : (Llist k).Pairwise (fun a b ↦ Y a (mid k) < Y b (mid k)) :=
            hSk_pw.filter _
          have hQ_pw : (Qlist k hk).Pairwise (fun a b ↦ Y a (mid k) < Y b (mid k)) :=
            hSk_pw.filter _
          have hcross_k : ∀ a ∈ S k, ∀ b ∈ S k, a ≠ b → Y a (X v) < Y b (X v) →
              Y a (mid k) < Y b (mid k) := by
            intro a ha b hb hab hlt_v
            rcases (hS_mem k a).mp ha with ⟨haE, ha1, ha2⟩
            rcases (hS_mem k b).mp hb with ⟨hbE, hb1, hb2⟩
            have hma := hmid_edge k hk1 hk a haE ha1 ha2
            have hmb := hmid_edge k hk1 hk b hbE hb1 hb2
            have hmv := (hmid_bounds k hk1 hk).2
            have hle_a : X v ≤ X a.2 := by
              have ha2V : a.2 ∈ Vfin := (Finset.mem_product.mp (Finset.mem_filter.mp haE).1).2
              rcases lt_or_eq_of_le ha2 with hlt | heq
              · exact ((hX_lt_iff_idx v hvV a.2 ha2V).mpr (by omega)).le
              · rw [← hidx_get a.2 ha2V]; simp [v, heq]
            have hle_b : X v ≤ X b.2 := by
              have hb2V : b.2 ∈ Vfin := (Finset.mem_product.mp (Finset.mem_filter.mp hbE).1).2
              rcases lt_or_eq_of_le hb2 with hlt | heq
              · exact ((hX_lt_iff_idx v hvV b.2 hb2V).mpr (by omega)).le
              · rw [← hidx_get b.2 hb2V]; simp [v, heq]
            have hle := (horder_le a haE b hbE hab (mid k) (X v) hmv
              hma.1.le hle_a hmb.1.le hle_b).2 hlt_v
            exact lt_of_le_of_ne hle (hno_cross a haE b hbE hab (mid k) hma.1 hma.2 hmb.1 hmb.2)
          have hLv : ∀ e ∈ Llist k, Y e (X v) = v 1 := by
            intro e he
            rcases List.mem_filter.mp he with ⟨heS, hek⟩
            have hek' : idx e.2 = k := decide_eq_true_eq.mp hek
            have heE := ((hS_mem k e).mp heS).1
            have he2V : e.2 ∈ Vfin := (Finset.mem_product.mp (Finset.mem_filter.mp heE).1).2
            have he2_eq : e.2 = v := by rw [← hidx_get e.2 he2V]; simp [v, hek']
            rw [← he2_eq]; exact hY_right e heE
          rw [List.pairwise_append, List.pairwise_append]
          refine ⟨⟨hP_pw, hL_pw, fun a ha b hb ↦ ?_⟩, hQ_pw, fun a ha b hb ↦ ?_⟩
          · rcases List.mem_filter.mp ha with ⟨haS, haP⟩
            rcases List.mem_filter.mp hb with ⟨hbS, hbL⟩
            have hne : a ≠ b := fun h ↦ by
              subst h; exact (decide_eq_true_eq.mp haP).1 (decide_eq_true_eq.mp hbL)
            exact hcross_k a haS b hbS hne (by rw [hLv b hb]; exact (decide_eq_true_eq.mp haP).2)
          · rcases List.mem_filter.mp hb with ⟨hbS, hbQ⟩
            rcases List.mem_append.mp ha with haP | haL
            · rcases List.mem_filter.mp haP with ⟨haS, haP'⟩
              have hlt1 := (decide_eq_true_eq.mp haP').2
              have hlt2 := (decide_eq_true_eq.mp hbQ).2
              have hne : a ≠ b := fun h ↦ by subst h; linarith
              exact hcross_k a haS b hbS hne (hlt1.trans hlt2)
            · rcases List.mem_filter.mp haL with ⟨haS, haL'⟩
              have hne : a ≠ b := fun h ↦ by
                subst h; exact (decide_eq_true_eq.mp hbQ).1 (decide_eq_true_eq.mp haL')
              exact hcross_k a haS b hbS hne (by rw [hLv a haL]; exact (decide_eq_true_eq.mp hbQ).2)
        exact (eq_of_perm_pairwise_lt hperm1 hPLQ_pw hSk_pw).symm
    -- 2. Prove `S (k + 1) = Plist k hk ++ Rlist k ++ Qlist k hk`.
    have hSk1_eq : S (k + 1) = Plist k hk ++ Rlist k ++ Qlist k hk := by
      by_cases hlast : k + 1 = mV
      · have hS0 : S (k + 1) = [] := by rw [hlast]; exact hS_nil_mV
        have hP0 : Plist k hk = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro e he; rcases List.mem_filter.mp he with ⟨heS, heP⟩
          rcases (hS_mem k e).mp heS with ⟨heE, _, h2⟩
          have he2V : e.2 ∈ Vfin := (Finset.mem_product.mp (Finset.mem_filter.mp heE).1).2
          have := hidx_lt e.2 he2V; have := (decide_eq_true_eq.mp heP).1; omega
        have hQ0 : Qlist k hk = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro e he; rcases List.mem_filter.mp he with ⟨heS, heQ⟩
          rcases (hS_mem k e).mp heS with ⟨heE, _, h2⟩
          have he2V : e.2 ∈ Vfin := (Finset.mem_product.mp (Finset.mem_filter.mp heE).1).2
          have := hidx_lt e.2 he2V; have := (decide_eq_true_eq.mp heQ).1; omega
        simp [hS0, hP0, hQ0, Rlist]
      · have hk1_lt : k + 1 < mV := by omega
        have hSk1_pw := hS_pw (k + 1) (by omega) hk1_lt
        have hperm2 : (Plist k hk ++ Rlist k ++ Qlist k hk).Perm (S (k + 1)) := by
          rw [List.perm_ext_iff_of_nodup]
          · intro e
            simp only [Plist, Rlist, Qlist, List.mem_append, List.mem_filter, decide_eq_true_eq,
              hS_mem]
            constructor
            · rintro ((⟨⟨heE, h1, h2⟩, hne, _⟩ | ⟨⟨heE, h1, h2⟩, _⟩) | ⟨⟨heE, h1, h2⟩, hne, _⟩)
              · exact ⟨heE, by omega, by omega⟩
              · exact ⟨heE, h1, h2⟩
              · exact ⟨heE, by omega, by omega⟩
            · rintro ⟨heE, h1, h2⟩
              by_cases he1 : idx e.1 = k
              · exact Or.inl (Or.inr ⟨⟨heE, h1, h2⟩, he1⟩)
              · have heS : e ∈ S k := (hS_mem k e).mpr ⟨heE, by omega, by omega⟩
                have hsp := hspan_v e heS (by omega)
                have hneY := hno_vert e heE v hvV hsp.1 hsp.2
                rcases lt_or_gt_of_ne hneY with hlt | hgt
                · exact Or.inl (Or.inl ⟨⟨heE, by omega, by omega⟩, by omega, hlt⟩)
                · exact Or.inr ⟨⟨heE, by omega, by omega⟩, by omega, hgt⟩
          · have hnd := hS_nd k; have hnd1 := hS_nd (k + 1)
            refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd.filter _, hnd1.filter _, ?_⟩,
              hnd.filter _, ?_⟩
            · intro a ha b hb hab; subst hab
              simp only [Plist, Rlist, List.mem_filter, decide_eq_true_eq, hS_mem] at ha hb
              omega
            · intro a ha b hb hab; subst hab
              simp only [Plist, Rlist, Qlist, List.mem_append, List.mem_filter,
                decide_eq_true_eq, hS_mem] at ha hb
              rcases ha with ⟨_, _, hlt⟩ | ⟨_, heq⟩
              · linarith [hb.2.2]
              · omega
          · exact hS_nd (k + 1)
        have hPRQ_pw : (Plist k hk ++ Rlist k ++ Qlist k hk).Pairwise
            (fun a b ↦ Y a (mid (k + 1)) < Y b (mid (k + 1))) := by
          have hcross_k1 : ∀ a ∈ S (k + 1), ∀ b ∈ S (k + 1), a ≠ b → Y a (X v) < Y b (X v) →
              Y a (mid (k + 1)) < Y b (mid (k + 1)) := by
            intro a ha b hb hab hlt_v
            rcases (hS_mem (k + 1) a).mp ha with ⟨haE, ha1, ha2⟩
            rcases (hS_mem (k + 1) b).mp hb with ⟨hbE, hb1, hb2⟩
            have hma := hmid_edge (k + 1) (by omega) hk1_lt a haE ha1 ha2
            have hmb := hmid_edge (k + 1) (by omega) hk1_lt b hbE hb1 hb2
            have hmv : X v < mid (k + 1) := by
              have h := (hmid_bounds (k + 1) (by omega) hk1_lt).1
              simpa [v] using h
            have hle_a : X a.1 ≤ X v := by
              have ha1V : a.1 ∈ Vfin := (Finset.mem_product.mp (Finset.mem_filter.mp haE).1).1
              rcases lt_or_eq_of_le (Nat.le_of_lt_succ ha1) with hlt | heq
              · exact ((hX_lt_iff_idx a.1 ha1V v hvV).mpr (by omega)).le
              · rw [← hidx_get a.1 ha1V]; simp [v, heq]
            have hle_b : X b.1 ≤ X v := by
              have hb1V : b.1 ∈ Vfin := (Finset.mem_product.mp (Finset.mem_filter.mp hbE).1).1
              rcases lt_or_eq_of_le (Nat.le_of_lt_succ hb1) with hlt | heq
              · exact ((hX_lt_iff_idx b.1 hb1V v hvV).mpr (by omega)).le
              · rw [← hidx_get b.1 hb1V]; simp [v, heq]
            have hle := (horder_le a haE b hbE hab (X v) (mid (k + 1)) hmv
              hle_a hma.2.le hle_b hmb.2.le).1 hlt_v
            exact lt_of_le_of_ne hle
              (hno_cross a haE b hbE hab (mid (k + 1)) hma.1 hma.2 hmb.1 hmb.2)
          have hRv : ∀ e ∈ Rlist k, Y e (X v) = v 1 := by
            intro e he
            rcases List.mem_filter.mp he with ⟨heS, hek⟩
            have hek' : idx e.1 = k := decide_eq_true_eq.mp hek
            have heE := ((hS_mem (k + 1) e).mp heS).1
            have he1V : e.1 ∈ Vfin := (Finset.mem_product.mp (Finset.mem_filter.mp heE).1).1
            have he1_eq : e.1 = v := by rw [← hidx_get e.1 he1V]; simp [v, hek']
            rw [← he1_eq]; exact hY_left e heE
          have hkeep_order : ∀ a ∈ S k, ∀ b ∈ S k, idx a.2 ≠ k → idx b.2 ≠ k →
              Y a (mid k) < Y b (mid k) → Y a (mid (k + 1)) < Y b (mid (k + 1)) := by
            intro a ha b hb hna hnb hlt_k
            have hk1 : 1 ≤ k := by
              rcases (hS_mem k a).mp ha with ⟨_, ha1, _⟩; omega
            rcases (hS_mem k a).mp ha with ⟨haE, ha1, ha2⟩
            rcases (hS_mem k b).mp hb with ⟨hbE, hb1, hb2⟩
            have hab : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hlt_k
            have hma := hmid_edge k hk1 hk a haE ha1 ha2
            have hmb := hmid_edge k hk1 hk b hbE hb1 hb2
            have hma1 := hmid_edge (k + 1) (by omega) hk1_lt a haE (by omega) (by omega)
            have hmb1 := hmid_edge (k + 1) (by omega) hk1_lt b hbE (by omega) (by omega)
            have hm_lt : mid k < mid (k + 1) := by
              have h1 := (hmid_bounds k hk1 hk).2
              have h2 := (hmid_bounds (k + 1) (by omega) hk1_lt).1
              exact h1.trans (by simpa using h2)
            have hle := (horder_le a haE b hbE hab (mid k) (mid (k + 1)) hm_lt
              hma.1.le hma1.2.le hmb.1.le hmb1.2.le).1 hlt_k
            exact lt_of_le_of_ne hle
              (hno_cross a haE b hbE hab (mid (k + 1)) hma1.1 hma1.2 hmb1.1 hmb1.2)
          have hP_pw : (Plist k hk).Pairwise (fun a b ↦ Y a (mid (k + 1)) < Y b (mid (k + 1))) := by
            by_cases hk0 : k = 0
            · subst hk0; simp [Plist, hS_nil_0]
            · exact ((hS_pw k (by omega) hk).filter _).imp_of_mem fun {a b} ha hb hlt ↦
                hkeep_order a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
                  (decide_eq_true_eq.mp (List.mem_filter.mp ha).2).1
                  (decide_eq_true_eq.mp (List.mem_filter.mp hb).2).1 hlt
          have hQ_pw : (Qlist k hk).Pairwise (fun a b ↦ Y a (mid (k + 1)) < Y b (mid (k + 1))) := by
            by_cases hk0 : k = 0
            · subst hk0; simp [Qlist, hS_nil_0]
            · exact ((hS_pw k (by omega) hk).filter _).imp_of_mem fun {a b} ha hb hlt ↦
                hkeep_order a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
                  (decide_eq_true_eq.mp (List.mem_filter.mp ha).2).1
                  (decide_eq_true_eq.mp (List.mem_filter.mp hb).2).1 hlt
          have hR_pw : (Rlist k).Pairwise (fun a b ↦ Y a (mid (k + 1)) < Y b (mid (k + 1))) :=
            hSk1_pw.filter _
          have hmemP_S1 : ∀ a ∈ Plist k hk, a ∈ S (k + 1) := fun a ha ↦
            hperm2.mem_iff.mp (List.mem_append_left _ (List.mem_append_left _ ha))
          have hmemQ_S1 : ∀ a ∈ Qlist k hk, a ∈ S (k + 1) := fun a ha ↦
            hperm2.mem_iff.mp (List.mem_append_right _ ha)
          rw [List.pairwise_append, List.pairwise_append]
          refine ⟨⟨hP_pw, hR_pw, fun a ha b hb ↦ ?_⟩, hQ_pw, fun a ha b hb ↦ ?_⟩
          · rcases List.mem_filter.mp ha with ⟨haS, haP⟩
            rcases List.mem_filter.mp hb with ⟨hbS1, hbR⟩
            have hne : a ≠ b := fun h ↦ by
              subst h; rcases (hS_mem k a).mp haS with ⟨_, ha1, _⟩
              have := decide_eq_true_eq.mp hbR; omega
            exact hcross_k1 a (hmemP_S1 a ha) b hbS1 hne
              (by rw [hRv b hb]; exact (decide_eq_true_eq.mp haP).2)
          · rcases List.mem_filter.mp hb with ⟨hbS, hbQ⟩
            rcases List.mem_append.mp ha with haP | haR
            · rcases List.mem_filter.mp haP with ⟨haS, haP'⟩
              have hlt1 := (decide_eq_true_eq.mp haP').2
              have hlt2 := (decide_eq_true_eq.mp hbQ).2
              have hne : a ≠ b := fun h ↦ by subst h; linarith
              exact hcross_k1 a (hmemP_S1 a haP) b (hmemQ_S1 b hb) hne (hlt1.trans hlt2)
            · rcases List.mem_filter.mp haR with ⟨haS1, haR'⟩
              have hne : a ≠ b := fun h ↦ by
                subst h; rcases (hS_mem k a).mp hbS with ⟨_, ha1, _⟩
                have := decide_eq_true_eq.mp haR'; omega
              exact hcross_k1 a haS1 b (hmemQ_S1 b hb) hne
                (by rw [hRv a haR]; exact (decide_eq_true_eq.mp hbQ).2)
        exact (eq_of_perm_pairwise_lt hperm2 hPRQ_pw hSk1_pw).symm
    exact ⟨hSk_eq, hSk1_eq⟩
  -- Step 7: count internal right-wedge pairs `W` and inject into `Fin mV × Bool`.
  let Wlist : List ((Point3 × Point3) × (Point3 × Point3)) :=
    (List.finRange mV).flatMap (fun i ↦ consecPairs (Rlist i.val))
  have hW_nd : Wlist.Nodup := by
    refine List.nodup_flatMap.mpr
      ⟨fun i _ ↦ nodup_consecPairs_of_nodup ((hS_nd (i.val + 1)).filter _), ?_⟩
    exact (List.nodup_finRange mV).imp_of_mem fun {i j} _ _ hij ↦ by
      intro ab ha hb
      have h1 : idx ab.1.1 = i.val :=
        decide_eq_true_eq.mp (List.mem_filter.mp (mem_consecPairs_mem ha).1).2
      have h2 : idx ab.1.1 = j.val :=
        decide_eq_true_eq.mp (List.mem_filter.mp (mem_consecPairs_mem hb).1).2
      exact hij (Fin.ext (h1.symm.trans h2))
  have hR_sum : ((List.finRange mV).map (fun i ↦ (Rlist i.val).length)).sum = Eset.card := by
    let flatR := (List.finRange mV).flatMap (fun i ↦ Rlist i.val)
    have hflat_len : flatR.length = ((List.finRange mV).map (fun i ↦ (Rlist i.val).length)).sum :=
      List.length_flatMap
    rw [← hflat_len]
    have hflat_nd : flatR.Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun i _ ↦ (hS_nd (i.val + 1)).filter _, ?_⟩
      exact (List.nodup_finRange mV).imp_of_mem fun {i j} _ _ hij ↦ by
        intro e he1 he2
        have h1 : idx e.1 = i.val := decide_eq_true_eq.mp (List.mem_filter.mp he1).2
        have h2 : idx e.1 = j.val := decide_eq_true_eq.mp (List.mem_filter.mp he2).2
        exact hij (Fin.ext (h1.symm.trans h2))
    have hflat_eq : flatR.toFinset = Eset := by
      ext e
      simp only [flatR, List.mem_toFinset, List.mem_flatMap, List.mem_finRange, true_and,
        Rlist, List.mem_filter, decide_eq_true_eq, hS_mem]
      constructor
      · rintro ⟨_, ⟨heE, _, _⟩, _⟩; exact heE
      · intro heE
        have he1V : e.1 ∈ Vfin := (Finset.mem_product.mp (Finset.mem_filter.mp heE).1).1
        have he2V : e.2 ∈ Vfin := (Finset.mem_product.mp (Finset.mem_filter.mp heE).1).2
        have hlt_idx : idx e.1 < idx e.2 :=
          (hX_lt_iff_idx e.1 he1V e.2 he2V).mp (Finset.mem_filter.mp heE).2.1
        exact ⟨⟨idx e.1, hidx_lt e.1 he1V⟩, ⟨heE, Nat.lt_succ_self _, hlt_idx⟩, rfl⟩
    rw [← hflat_eq, List.toFinset_card_of_nodup hflat_nd]
  have hE_le_W : Eset.card ≤ Wlist.length + mV := by
    rw [← hR_sum]
    have hW_len : Wlist.length =
        ((List.finRange mV).map (fun i ↦ (consecPairs (Rlist i.val)).length)).sum :=
      List.length_flatMap
    rw [hW_len]
    suffices h : ∀ (l : List (Fin mV)),
        (l.map (fun i ↦ (Rlist i.val).length)).sum ≤
          (l.map (fun i ↦ (consecPairs (Rlist i.val)).length)).sum + l.length by
      simpa [List.length_finRange] using h (List.finRange mV)
    intro l; induction l with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := length_le_consecPairs_add_one (Rlist i.val)
      omega
  -- Every `ab ∈ Wlist` has a breaking vertex `k : Fin mV` and side `Bool`, injectively!
  let breakProp : Fin mV → Bool → (Point3 × Point3) × (Point3 × Point3) → Prop := fun k side ab ↦
    let P := Plist k.val k.isLt
    let L := Llist k.val
    let Q := Qlist k.val k.isLt
    if side = false then
      (L = [] ∧ P.getLast? = some ab.1 ∧ Q.head? = some ab.2) ∨
      (L ≠ [] ∧ P.getLast? = some ab.1 ∧ L.head? = some ab.2)
    else
      (L ≠ [] ∧ L.getLast? = some ab.1 ∧ Q.head? = some ab.2)
  have hbreak_exists : ∀ ab ∈ Wlist, ∃ (k : Fin mV) (side : Bool), breakProp k side ab := by
    intro ab hab
    rcases List.mem_flatMap.mp hab with ⟨i, _, hab_i⟩
    have hadj_R : AdjPair (Rlist i.val) ab.1 ab.2 := mem_consecPairs_adjPair hab_i
    have hmem_R := mem_consecPairs_mem hab_i
    have hidx1 : idx ab.1.1 = i.val := decide_eq_true_eq.mp (List.mem_filter.mp hmem_R.1).2
    have hidx2 : idx ab.2.1 = i.val := decide_eq_true_eq.mp (List.mem_filter.mp hmem_R.2).2
    have hne_ab : ab.1 ≠ ab.2 := by
      rcases hadj_R with ⟨l1, l2, hR_eq⟩
      have hnd : (Rlist i.val).Nodup := (hS_nd (i.val + 1)).filter _
      rw [hR_eq] at hnd
      have hnd2 := (List.nodup_append.mp hnd).2.1
      exact fun heq ↦ (List.nodup_cons.mp hnd2).1 (by simp [heq])
    have hi1_lt : i.val + 1 < mV := by
      rcases (hS_mem (i.val + 1) ab.1).mp (List.mem_filter.mp hmem_R.1).1 with ⟨heE, _, hle2⟩
      have h2V : ab.1.2 ∈ Vfin := (Finset.mem_product.mp (Finset.mem_filter.mp heE).1).2
      have := hidx_lt ab.1.2 h2V
      omega
    have hadj_start : AdjPair (S (i.val + 1)) ab.1 ab.2 := by
      rw [(hsplice i.val i.isLt).2]
      exact (adjPair_append_iff _ _ _ _).mpr
        (Or.inl ((adjPair_append_iff _ _ _ _).mpr (Or.inr (Or.inl hadj_R))))
    have hnot_end : ¬ AdjPair (S mV) ab.1 ab.2 := by
      rw [hS_nil_mV]; rintro ⟨l1, l2, h⟩; cases l1 <;> simp at h
    have hex_break : ∃ k : ℕ, i.val + 1 ≤ k ∧ ¬ AdjPair (S (k + 1)) ab.1 ab.2 :=
      ⟨mV - 1, by omega, by rw [show mV - 1 + 1 = mV by omega]; exact hnot_end⟩
    set k := Nat.find hex_break
    have hk_spec : i.val + 1 ≤ k ∧ ¬ AdjPair (S (k + 1)) ab.1 ab.2 := Nat.find_spec hex_break
    have hk_lt : k < mV := by
      by_contra hge; push Not at hge
      have hle : k ≤ mV - 1 := Nat.find_min' hex_break
        ⟨by omega, by rw [show mV - 1 + 1 = mV by omega]; exact hnot_end⟩
      omega
    have hk_before : AdjPair (S k) ab.1 ab.2 := by
      rcases lt_or_eq_of_le hk_spec.1 with hlt | heq
      · by_contra hnot
        have hlt' : k - 1 < k := by omega
        have hmin := Nat.find_min hex_break hlt'
        exact hmin ⟨by omega, by rwa [show k - 1 + 1 = k by omega]⟩
      · rw [← heq]; exact hadj_start
    have hnotL : ¬ (ab.1 ∈ Llist k ∧ ab.2 ∈ Llist k) := by
      rintro ⟨h1, h2⟩
      have h1k : idx ab.1.2 = k := decide_eq_true_eq.mp (List.mem_filter.mp h1).2
      have h2k : idx ab.2.2 = k := decide_eq_true_eq.mp (List.mem_filter.mp h2).2
      have he1E := ((hS_mem k ab.1).mp (List.mem_filter.mp h1).1).1
      have he2E := ((hS_mem k ab.2).mp (List.mem_filter.mp h2).1).1
      have h11V : ab.1.1 ∈ Vfin := (Finset.mem_product.mp (Finset.mem_filter.mp he1E).1).1
      have h12V : ab.1.2 ∈ Vfin := (Finset.mem_product.mp (Finset.mem_filter.mp he1E).1).2
      have h21V : ab.2.1 ∈ Vfin := (Finset.mem_product.mp (Finset.mem_filter.mp he2E).1).1
      have h22V : ab.2.2 ∈ Vfin := (Finset.mem_product.mp (Finset.mem_filter.mp he2E).1).2
      have hf1 : ab.1.1 = ab.2.1 := by
        rw [← hidx_get ab.1.1 h11V, ← hidx_get ab.2.1 h21V]; congr 1; omega
      have hf2 : ab.1.2 = ab.2.2 := by
        rw [← hidx_get ab.1.2 h12V, ← hidx_get ab.2.2 h22V]; congr 1; omega
      exact hne_ab (Prod.ext hf1 hf2)
    have hsp_k := hsplice k hk_lt
    rw [hsp_k.1] at hk_before
    rw [hsp_k.2] at hk_spec
    rcases adjPair_splice_break hk_before hk_spec.2 hnotL with h1 | h2 | h3
    · exact ⟨⟨k, hk_lt⟩, false, Or.inl h1⟩
    · exact ⟨⟨k, hk_lt⟩, false, Or.inr h2⟩
    · exact ⟨⟨k, hk_lt⟩, true, h3⟩
  -- Injection `Wlist.toFinset → Fin mV × Bool` gives `Wlist.length ≤ 2 * mV`.
  let ψ : { ab // ab ∈ Wlist.toFinset } → Fin mV × Bool := fun x ↦
    let h := hbreak_exists x.1 (List.mem_toFinset.mp x.2)
    (h.choose, h.choose_spec.choose)
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hEq
    set ka := (hbreak_exists a (List.mem_toFinset.mp ha)).choose
    set kb := (hbreak_exists b (List.mem_toFinset.mp hb)).choose
    set sa := (hbreak_exists a (List.mem_toFinset.mp ha)).choose_spec.choose
    set sb := (hbreak_exists b (List.mem_toFinset.mp hb)).choose_spec.choose
    have hk_eq : ka = kb := congr_arg Prod.fst hEq
    have hs_eq : sa = sb := congr_arg Prod.snd hEq
    have ha_spec : breakProp ka sa a :=
      (hbreak_exists a (List.mem_toFinset.mp ha)).choose_spec.choose_spec
    have hb_spec : breakProp kb sb b :=
      (hbreak_exists b (List.mem_toFinset.mp hb)).choose_spec.choose_spec
    rw [← hk_eq, ← hs_eq] at hb_spec
    apply Subtype.ext
    dsimp only [breakProp] at ha_spec hb_spec
    cases hside : sa with
    | false =>
      simp only [hside, ↓reduceIte] at ha_spec hb_spec
      rcases ha_spec with ⟨hL0, h1a, h2a⟩ | ⟨hLne, h1a, h2a⟩
      · rcases hb_spec with ⟨_, h1b, h2b⟩ | ⟨hLne, _, _⟩
        · exact Prod.ext (Option.some.inj (h1a.symm.trans h1b))
            (Option.some.inj (h2a.symm.trans h2b))
        · exact absurd hL0 hLne
      · rcases hb_spec with ⟨hL0, _, _⟩ | ⟨_, h1b, h2b⟩
        · exact absurd hL0 hLne
        · exact Prod.ext (Option.some.inj (h1a.symm.trans h1b))
            (Option.some.inj (h2a.symm.trans h2b))
    | true =>
      simp only [hside, Bool.true_eq_false, ↓reduceIte] at ha_spec hb_spec
      exact Prod.ext (Option.some.inj (ha_spec.2.1.symm.trans hb_spec.2.1))
        (Option.some.inj (ha_spec.2.2.symm.trans hb_spec.2.2))
  have hW_le : Wlist.length ≤ 2 * mV := by
    have hcard := Nat.card_le_card_of_injective ψ hψ_inj
    have h1 : Nat.card { ab // ab ∈ Wlist.toFinset } = Wlist.length := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup hW_nd]
    have h2 : Nat.card (Fin mV × Bool) = 2 * mV := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      omega
    omega
  rw [hEset_card]
  omega

end Papers.arxiv_2607_19754
