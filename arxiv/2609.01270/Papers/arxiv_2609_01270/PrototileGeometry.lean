module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikihiro Fujiwara, "Farey Structure in
   Modulo Krinkle Tilings: Mediant Splicing and Generation of Prototiles from a Single Edge",
   arXiv:2609.01270, https://arxiv.org/abs/2609.01270. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_01270.TemplateSplicing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prototile Simplicity and Boundary Geometry

This module formalizes the geometric simplicity of the Modulo Krinkle $(2k + 2)$-gon prototile
for all reduced parameters $(m, k)$ with $k \ge 2$ and $t \ge 2$, the exact boundary
decomposition of `prototilePolygon t m k` as the union
of its lower and upper polygonal paths $L \cup U$, and the $t = 3$
non-permutation decoration-attachment instantiation from Mikihiro Fujiwara, *Farey Structure in
Modulo Krinkle Tilings: Mediant
Splicing and Generation of Prototiles from a Single Edge* (`arXiv:2609.01270`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_01270.isSimple_prototilePolygon`:
  simplicity of `prototilePolygon t m k` for every reduced $(m, k)$ with $k \ge 2$ and $t \ge 2$.
- `Papers.arxiv_2609_01270.mediant_splicing_isSimple`:
  simplicity inheritance for the mediant prototile `prototilePolygon t (m₁ + m₂) (k₁ + k₂)`.
- `Papers.arxiv_2609_01270.prototilePolygon_boundary_eq`:
  identification of `(prototilePolygon t m k).boundary ℝ` with the union of the affine segments
  of `lowerPath t m k` and `upperPath t m k`.
- `Papers.arxiv_2609_01270.threeZeroSumTemplate_separation`:
  instantiation of `separation_decoration_attachment` on `threeZeroSumLowerTemplate` and
  `threeZeroSumUpperTemplate` at $t = 3$.

## Source correspondence

- `main.tex`, `\label{sec:prelim}` (lines 179--186):
  `isSimple_prototilePolygon`, `prototilePolygon_boundary_eq`.
- `main.tex`, `\label{thm:splice}` (lines 312--315):
  `mediant_splicing_isSimple`.
- `main.tex`, `\label{thm:separation}` Part (2) and
  `\label{rem:alphabet}` (lines 542--591): `threeZeroSumTemplate_separation`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_01270

open EuclideanGeometry
open scoped EuclideanGeometry

/-! ### Boundary Decomposition of the Prototile Polygon -/

private theorem getElem_eq_of_eq {α : Type*} {xs ys : List α} (h : xs = ys) {i : ℕ}
    (hi1 : i < xs.length) (hi2 : i < ys.length) : xs[i]'hi1 = ys[i]'hi2 := by
  subst h; rfl

private theorem finRotate_eq_zero_of_val {N : ℕ} (x : Fin N) (hx : x.1 + 1 = N) :
    (finRotate N x).1 = 0 := by
  rcases N with _ | M
  · omega
  · have hlast : x = Fin.last M := Fin.ext (by simp; omega)
    rw [hlast, finRotate_last, Fin.val_zero]

private theorem sum_map_neg_list (xs : List (EuclideanSpace ℝ (Fin 2))) :
    (xs.map (- ·)).sum = -xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; abel

private theorem take_reverse_eq_reverse_drop {α : Type*} (l : List α) {s : ℕ}
    (hs : s ≤ l.length) :
    l.reverse.take (l.length - s) = (l.drop s).reverse := by
  induction l generalizing s with
  | nil => simp only [List.length_nil] at hs; obtain rfl := Nat.le_zero.mp hs; simp
  | cons x xs ih =>
    cases s with
    | zero => simp
    | succ s' =>
      simp only [List.length_cons, Nat.succ_sub_succ_eq_sub, List.reverse_cons, List.drop_succ_cons]
      have hs' : s' ≤ xs.length := by simpa using hs
      rw [List.take_append_of_le_length (by simp)]
      exact ih hs'

private theorem sum_take_reverse_map_neg (eU : List (EuclideanSpace ℝ (Fin 2))) {s : ℕ}
    (hs : s ≤ eU.length) :
    ((eU.reverse.map (- ·)).take (eU.length - s)).sum = (eU.take s).sum - eU.sum := by
  rw [← List.map_take, take_reverse_eq_reverse_drop eU hs, sum_map_neg_list, List.sum_reverse]
  have hsplit : (eU.take s).sum + (eU.drop s).sum = eU.sum := by
    rw [← List.sum_append, List.take_append_drop]
  rw [← hsplit]
  abel

private theorem lowerEdges_sum_eq_upperEdges_sum (t m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (lowerEdges t m k).sum = (upperEdges t m k).sum := by
  rw [lowerEdges_def, upperEdges_def]
  exact ((upperWord_perm_lowerWord hk).symm.map (dirVec (t * k))).sum_eq

private theorem take_prototileEdges_sum_lower (t m k r : ℕ) (hr : r ≤ k + 1) :
    ((lowerEdges t m k ++ (upperEdges t m k).reverse.map (- ·)).take r).sum =
      ((lowerEdges t m k).take r).sum := by
  have hlen : (lowerEdges t m k).length = k + 1 := by simp [lowerEdges_def]
  rw [List.take_append_of_le_length (by omega)]

private theorem take_prototileEdges_sum_upper (t m : ℕ) {k : ℕ} (hk : 1 ≤ k) {s : ℕ}
    (hs : s ≤ k + 1) :
    ((lowerEdges t m k ++ (upperEdges t m k).reverse.map (- ·)).take (2 * k + 2 - s)).sum =
      ((upperEdges t m k).take s).sum := by
  have hlenL : (lowerEdges t m k).length = k + 1 := by simp [lowerEdges_def]
  have hlenU : (upperEdges t m k).length = k + 1 := by simp [upperEdges_def]
  have htake : (lowerEdges t m k ++ (upperEdges t m k).reverse.map (- ·)).take (2 * k + 2 - s) =
      lowerEdges t m k ++ ((upperEdges t m k).reverse.map (- ·)).take (k + 1 - s) := by
    rw [List.take_append, List.take_of_length_le (by omega), hlenL]
    exact congr_arg (lowerEdges t m k ++ ·)
      (congr_arg ((upperEdges t m k).reverse.map (- ·)).take (by omega))
  have hsub : k + 1 - s = (upperEdges t m k).length - s := by rw [hlenU]
  have hs' : s ≤ (upperEdges t m k).length := by omega
  rw [htake, List.sum_append, hsub, sum_take_reverse_map_neg _ hs',
    lowerEdges_sum_eq_upperEdges_sum t m hk]
  abel

private theorem getElem_lowerPath_eq (t m k r : ℕ) (h1 : r < (lowerPath t m k).length) :
    (lowerPath t m k)[r]'h1 = ((lowerEdges t m k).take r).sum := by
  have hdef := lowerPath_def t m k
  have h2 : r < (edgePathVertices (lowerEdges t m k)).length := hdef ▸ h1
  have h3 : r < (lowerEdges t m k).length + 1 := by
    rwa [length_edgePathVertices] at h2
  rw [getElem_eq_of_eq hdef h1 h2]
  exact getElem_edgePathVertices (lowerEdges t m k) h3

private theorem getElem_upperPath_eq (t m k s : ℕ) (h1 : s < (upperPath t m k).length) :
    (upperPath t m k)[s]'h1 = ((upperEdges t m k).take s).sum := by
  have hdef := upperPath_def t m k
  have h2 : s < (edgePathVertices (upperEdges t m k)).length := hdef ▸ h1
  have h3 : s < (upperEdges t m k).length + 1 := by
    rwa [length_edgePathVertices] at h2
  rw [getElem_eq_of_eq hdef h1 h2]
  exact getElem_edgePathVertices (upperEdges t m k) h3

private theorem prototilePolygon_edgeSet_lower (t m k : ℕ) (i : Fin (k + 1))
    (hi_tot : i.1 < (lowerEdges t m k).length + (upperEdges t m k).length)
    (hL0 : i.1 < (lowerPath t m k).length)
    (hL1 : i.1 + 1 < (lowerPath t m k).length) :
    (prototilePolygon t m k).edgeSet ℝ ⟨i.1, hi_tot⟩ =
      affineSegment ℝ ((lowerPath t m k)[i.1]'hL0) ((lowerPath t m k)[i.1 + 1]'hL1) := by
  have hi := i.2
  have hlenL : (lowerEdges t m k).length = k + 1 := by simp [lowerEdges_def]
  have hlenU : (upperEdges t m k).length = k + 1 := by simp [upperEdges_def]
  have hrot : (finRotate ((lowerEdges t m k).length + (upperEdges t m k).length)
      ⟨i.1, hi_tot⟩).1 = i.1 + 1 :=
    Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)
  rw [Polygon.edgeSet, prototilePolygon_def, closedBoundaryPolygon_apply,
    closedBoundaryPolygon_apply, hrot,
    take_prototileEdges_sum_lower t m k i.1 (by omega),
    take_prototileEdges_sum_lower t m k (i.1 + 1) (by omega),
    getElem_lowerPath_eq t m k i.1 hL0,
    getElem_lowerPath_eq t m k (i.1 + 1) hL1]

private theorem prototilePolygon_edgeSet_upper (t m : ℕ) {k : ℕ} (hk : 1 ≤ k) (i : Fin (k + 1))
    (hi_tot : 2 * k + 1 - i.1 < (lowerEdges t m k).length + (upperEdges t m k).length)
    (hU0 : i.1 < (upperPath t m k).length)
    (hU1 : i.1 + 1 < (upperPath t m k).length) :
    (prototilePolygon t m k).edgeSet ℝ ⟨2 * k + 1 - i.1, hi_tot⟩ =
      affineSegment ℝ ((upperPath t m k)[i.1]'hU0) ((upperPath t m k)[i.1 + 1]'hU1) := by
  have hi := i.2
  have hlenL : (lowerEdges t m k).length = k + 1 := by simp [lowerEdges_def]
  have hlenU : (upperEdges t m k).length = k + 1 := by simp [upperEdges_def]
  have hrot : ((lowerEdges t m k ++ (upperEdges t m k).reverse.map (- ·)).take
      (finRotate ((lowerEdges t m k).length + (upperEdges t m k).length)
        ⟨2 * k + 1 - i.1, hi_tot⟩).1).sum =
      ((upperEdges t m k).take i.1).sum := by
    by_cases hi0 : i.1 = 0
    · have hrot0 : (finRotate ((lowerEdges t m k).length + (upperEdges t m k).length)
          ⟨2 * k + 1 - i.1, hi_tot⟩).1 = 0 :=
        finRotate_eq_zero_of_val _ (by dsimp; omega)
      rw [hrot0, hi0, List.take_zero, List.sum_nil, List.take_zero, List.sum_nil]
    · have hrot_pos : (finRotate ((lowerEdges t m k).length + (upperEdges t m k).length)
          ⟨2 * k + 1 - i.1, hi_tot⟩).1 = 2 * k + 2 - i.1 := by
        rw [Fin.coe_finRotate_of_add_one_lt (by dsimp; omega)]
        dsimp; omega
      rw [hrot_pos, take_prototileEdges_sum_upper t m hk (by omega)]
  rw [Polygon.edgeSet, prototilePolygon_def, closedBoundaryPolygon_apply,
    closedBoundaryPolygon_apply]
  have hleft : ((lowerEdges t m k ++ (upperEdges t m k).reverse.map (- ·)).take
      (2 * k + 1 - i.1)).sum = ((upperEdges t m k).take (i.1 + 1)).sum := by
    rw [show 2 * k + 1 - i.1 = 2 * k + 2 - (i.1 + 1) by omega,
      take_prototileEdges_sum_upper t m hk (by omega)]
  rw [hleft, hrot, getElem_upperPath_eq t m k (i.1 + 1) hU1,
    getElem_upperPath_eq t m k i.1 hU0, affineSegment_comm]

/-- The boundary of `prototilePolygon t m k` ($k \ge 1$) is the union of the affine segments of
its lower boundary path $L$ and its upper boundary path $U$ (`\label{sec:prelim}`, line 183). -/
theorem prototilePolygon_boundary_eq (t m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (prototilePolygon t m k).boundary ℝ =
      (⋃ i : Fin (k + 1), affineSegment ℝ
        ((lowerPath t m k)[i.1]'(by simp [lowerPath_def, lowerEdges_def]))
        ((lowerPath t m k)[i.1 + 1]'(by simp [lowerPath_def, lowerEdges_def]; omega))) ∪
      (⋃ i : Fin (k + 1), affineSegment ℝ
        ((upperPath t m k)[i.1]'(by simp [upperPath_def, upperEdges_def]))
        ((upperPath t m k)[i.1 + 1]'(by simp [upperPath_def, upperEdges_def]; omega))) := by
  have hlenL : (lowerEdges t m k).length = k + 1 := by simp [lowerEdges_def]
  have hlenU : (upperEdges t m k).length = k + 1 := by simp [upperEdges_def]
  have hlenLP : (lowerPath t m k).length = k + 2 := by simp [lowerPath_def, hlenL]
  have hlenUP : (upperPath t m k).length = k + 2 := by simp [upperPath_def, hlenU]
  ext x
  simp only [Polygon.boundary, Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨⟨ev, hev⟩, he⟩
    by_cases hle : ev < k + 1
    · refine Or.inl ⟨⟨ev, hle⟩, ?_⟩
      have hset := prototilePolygon_edgeSet_lower t m k ⟨ev, hle⟩ (by dsimp; omega)
        (by dsimp; rw [hlenLP]; omega) (by dsimp; rw [hlenLP]; omega)
      exact Eq.mp (congrArg (fun S : Set (EuclideanSpace ℝ (Fin 2)) ↦ x ∈ S) hset) he
    · have hs_lt : 2 * k + 1 - ev < k + 1 := by omega
      refine Or.inr ⟨⟨2 * k + 1 - ev, hs_lt⟩, ?_⟩
      have hsub : 2 * k + 1 - (⟨2 * k + 1 - ev, hs_lt⟩ : Fin (k + 1)).1 = ev := by
        dsimp; omega
      have hset := prototilePolygon_edgeSet_upper t m hk ⟨2 * k + 1 - ev, hs_lt⟩
        (by rw [hsub]; exact hev) (by dsimp; rw [hlenUP]; omega) (by dsimp; rw [hlenUP]; omega)
      have heq_fin : (⟨2 * k + 1 - (⟨2 * k + 1 - ev, hs_lt⟩ : Fin (k + 1)).1,
          (by rw [hsub]; exact hev)⟩ :
          Fin ((lowerEdges t m k).length + (upperEdges t m k).length)) = ⟨ev, hev⟩ := by
        ext; exact hsub
      rw [heq_fin] at hset
      exact Eq.mp (congrArg (fun S : Set (EuclideanSpace ℝ (Fin 2)) ↦ x ∈ S) hset) he
  · rintro (⟨⟨iv, hiv⟩, hi⟩ | ⟨⟨iv, hiv⟩, hi⟩)
    · have htot : iv < (lowerEdges t m k).length + (upperEdges t m k).length := by omega
      refine ⟨⟨iv, htot⟩, ?_⟩
      have hset := prototilePolygon_edgeSet_lower t m k ⟨iv, hiv⟩ htot
        (by dsimp; rw [hlenLP]; omega) (by dsimp; rw [hlenLP]; omega)
      exact Eq.mpr (congrArg (fun S : Set (EuclideanSpace ℝ (Fin 2)) ↦ x ∈ S) hset) hi
    · have htot : 2 * k + 1 - iv < (lowerEdges t m k).length + (upperEdges t m k).length := by
        omega
      refine ⟨⟨2 * k + 1 - iv, htot⟩, ?_⟩
      have hset := prototilePolygon_edgeSet_upper t m hk ⟨iv, hiv⟩ htot
        (by dsimp; rw [hlenUP]; omega) (by dsimp; rw [hlenUP]; omega)
      exact Eq.mpr (congrArg (fun S : Set (EuclideanSpace ℝ (Fin 2)) ↦ x ∈ S) hset) hi

/-! ### Simplicity of Prototile Polygons -/

private theorem isSimple_of_eq_cast {R V P : Type*} [Ring R] [PartialOrder R]
    [AddCommGroup V] [Module R V] [AddTorsor V P] {m n : ℕ} (h : m = n)
    {p : Polygon P m} {q : Polygon P n} (hpq : ∀ i : Fin m, p i = q (Fin.cast h i))
    (hq : q.IsSimple R) : p.IsSimple R := by
  subst h; have hp : p = q := Polygon.ext fun i ↦ hpq i; rwa [hp]

private theorem mem_edgeSet_coords {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {i : Fin n} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ poly.edgeSet ℝ i) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ x 0 = (1 - r) * poly i 0 + r * poly (finRotate n i) 0 ∧
      x 1 = (1 - r) * poly i 1 + r * poly (finRotate n i) 1 := by
  rw [Polygon.edgeSet_eq_image_edgePath] at hx; rcases hx with ⟨r, ⟨hr0, hr1⟩, rfl⟩
  refine ⟨r, hr0, hr1, ?_, ?_⟩ <;> simp [Polygon.edgePath, AffineMap.lineMap_apply_module,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private theorem dirIndex_core_bounds {m k j : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k)
    (hj1 : 1 ≤ j) (hj2 : j ≤ k - 1) :
    1 ≤ dirIndex m k j ∧ dirIndex m k j ≤ k - 1 := by
  rcases (isReducedParam_of_two_le_iff hk).mp h with ⟨_, _, hcop⟩
  rw [dirIndex_apply]
  have hlt : (j * m) % k < k := Nat.mod_lt _ (by omega)
  have hne : (j * m) % k ≠ 0 := by
    intro h0
    have hdvd : k ∣ j * m := Nat.dvd_of_mod_eq_zero h0
    have hle : k ≤ j := Nat.le_of_dvd (by omega) (hcop.symm.dvd_of_dvd_mul_right hdvd)
    omega
  omega

private theorem rot_dirVec_eq (t k d : ℕ) :
    planeRot (-(Real.pi / (t : ℝ))) (dirVec (t * k) d) =
      unitVec (2 * Real.pi * (d : ℝ) / ((t * k : ℕ) : ℝ) - Real.pi / (t : ℝ)) := by
  rw [dirVec_eq_unitVec, planeRot_unitVec, sub_eq_add_neg]

private noncomputable def rotEdgeX (t m k j : ℕ) : ℝ :=
  if j = 0 then Real.cos (-(Real.pi / (t : ℝ)))
  else if j < k then
    Real.cos (2 * Real.pi * (dirIndex m k j : ℝ) / ((t * k : ℕ) : ℝ) - Real.pi / (t : ℝ))
  else Real.cos (Real.pi / (t : ℝ))

private noncomputable def rotEdgeY (t m k j : ℕ) : ℝ :=
  if j = 0 then Real.sin (-(Real.pi / (t : ℝ)))
  else if j < k then
    Real.sin (2 * Real.pi * (dirIndex m k j : ℝ) / ((t * k : ℕ) : ℝ) - Real.pi / (t : ℝ))
  else Real.sin (Real.pi / (t : ℝ))

private noncomputable def rotCumX (t m k : ℕ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => rotCumX t m k r + rotEdgeX t m k r

private noncomputable def rotCumY (t m k : ℕ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => rotCumY t m k r + rotEdgeY t m k r

private noncomputable def upperY (t m k : ℕ) (r : ℕ) : ℝ :=
  if r = 0 ∨ r = k + 1 then rotCumY t m k r
  else rotCumY t m k r + 2 * Real.sin (Real.pi / (t : ℝ))

private theorem upperY_zero (t m k : ℕ) : upperY t m k 0 = 0 := by
  simp [upperY, rotCumY]

private theorem upperY_end (t m k : ℕ) : upperY t m k (k + 1) = rotCumY t m k (k + 1) := by
  simp [upperY]

private theorem upperY_core {t m k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    upperY t m k r = rotCumY t m k r + 2 * Real.sin (Real.pi / (t : ℝ)) :=
  ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))

private theorem upperY_ge_rotCumY {t m k r : ℕ} (hsin : 0 < Real.sin (Real.pi / (t : ℝ))) :
    rotCumY t m k r ≤ upperY t m k r := by
  by_cases h : r = 0 ∨ r = k + 1
  · simp [upperY, h]
  · simp only [upperY, h, ↓reduceIte, le_add_iff_nonneg_right]
    positivity

private theorem vec2_zero (a b : ℝ) : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 0 = a := rfl

private theorem vec2_one (a b : ℝ) : (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) 1 = b := rfl

private theorem unitVec_eq_vec2 (θ : ℝ) : unitVec θ = !₂[Real.cos θ, Real.sin θ] := by
  ext a; fin_cases a <;> simp [unitVec_apply_zero, unitVec_apply_one]

private theorem rot_lowerEdges_getElem {t m k : ℕ} (hk : 2 ≤ k) {j : ℕ}
    (hj1 : j < (lowerEdges t m k).length) (hj : j < k + 1) :
    planeRot (-(Real.pi / (t : ℝ))) ((lowerEdges t m k)[j]'hj1) =
      !₂[rotEdgeX t m k j, rotEdgeY t m k j] := by
  simp only [lowerEdges_def, List.getElem_map]
  have hdef := lowerWord_def m k
  have hj_app : j < (coreWord m k ++ [k]).length := hdef ▸ (by rw [length_lowerWord]; exact hj)
  have hget_app : (lowerWord m k)[j]'(by rw [length_lowerWord]; exact hj) =
      (coreWord m k ++ [k])[j]'hj_app :=
    getElem_eq_of_eq hdef _ hj_app
  by_cases hj0 : j = 0
  · have hcw : coreWord m k = 0 :: (coreWord m k).tail := coreWord_eq_zero_cons_tail (by omega)
    have hcons : coreWord m k ++ [k] = 0 :: ((coreWord m k).tail ++ [k]) := by
      conv_lhs => rw [hcw, List.cons_append]
    have hj_cons : j < (0 :: ((coreWord m k).tail ++ [k])).length := hcons ▸ hj_app
    have hget : (lowerWord m k)[j]'(by rw [length_lowerWord]; exact hj) = 0 := by
      rw [hget_app, getElem_eq_of_eq hcons hj_app hj_cons]
      simp [hj0]
    rw [hget, dirVec_zero, planeRot_unitVec, zero_add, unitVec_eq_vec2]
    simp only [rotEdgeX, rotEdgeY, hj0, ↓reduceIte]
  · by_cases hjk : j < k
    · have hlen : (coreWord m k).length = k := length_coreWord m k
      have hget : (lowerWord m k)[j]'(by rw [length_lowerWord]; exact hj) = dirIndex m k j := by
        rw [hget_app, List.getElem_append_left (by omega), getElem_coreWord m k hjk]
      rw [hget, rot_dirVec_eq t k, unitVec_eq_vec2]
      simp only [rotEdgeX, rotEdgeY, hj0, ↓reduceIte, hjk]
    · have hjk_eq : j = k := by omega
      have hlen : (coreWord m k).length = k := length_coreWord m k
      have hget : (lowerWord m k)[j]'(by rw [length_lowerWord]; exact hj) = k := by
        rw [hget_app, List.getElem_append_right (by omega)]
        simp [hjk_eq]
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      have hang : 2 * Real.pi * (k : ℝ) / ((t * k : ℕ) : ℝ) - Real.pi / (t : ℝ) =
          Real.pi / (t : ℝ) := by
        push_cast; field_simp; ring
      rw [hget, rot_dirVec_eq t k, hang, unitVec_eq_vec2]
      simp only [rotEdgeX, rotEdgeY, hj0, ↓reduceIte, hjk]

private theorem rot_take_lowerEdges_sum {t m k : ℕ} (hk : 2 ≤ k) {r : ℕ} (hr : r ≤ k + 1) :
    planeRot (-(Real.pi / (t : ℝ))) (((lowerEdges t m k).take r).sum) =
      !₂[rotCumX t m k r, rotCumY t m k r] := by
  induction r with
  | zero =>
    simp only [List.take_zero, List.sum_nil, map_zero, rotCumX, rotCumY]
    ext a; fin_cases a <;> rfl
  | succ r' ih =>
    have hr' : r' ≤ k + 1 := by omega
    have hr'_len : r' < (lowerEdges t m k).length := by simp [lowerEdges_def]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hr'_len, Option.toList_some, List.sum_append,
      List.sum_singleton, map_add, ih hr', rot_lowerEdges_getElem hk hr'_len (by omega),
      rotCumX, rotCumY]
    ext a; fin_cases a <;> simp

private theorem upperEdges_eq_cons_tail_append {t m k : ℕ} (hk : 2 ≤ k) :
    upperEdges t m k = [dirVec (t * k) k] ++ (coreEdges t m k).tail ++ [dirVec (t * k) 0] := by
  have htail : (coreEdges t m k).tail = (coreWord m k).tail.map (dirVec (t * k)) := by
    rw [coreEdges_def, List.map_tail]
  rw [upperEdges_def, upperWord_of_one_le (by omega), List.map_cons, List.map_append,
    List.map_singleton, htail]
  simp

private theorem lowerEdges_eq_cons_tail_append {t m k : ℕ} (hk : 2 ≤ k) :
    lowerEdges t m k = [dirVec (t * k) 0] ++ (coreEdges t m k).tail ++ [dirVec (t * k) k] := by
  have htail : (coreEdges t m k).tail = (coreWord m k).tail.map (dirVec (t * k)) := by
    rw [coreEdges_def, List.map_tail]
  rw [lowerEdges_def, lowerWord_def, coreWord_eq_zero_cons_tail (by omega), List.map_append,
    List.map_cons, List.map_singleton, htail]
  simp

private theorem take_upperEdges_eq_take_lowerEdges_add {t m k : ℕ} (hk : 2 ≤ k)
    {s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    ((upperEdges t m k).take s).sum =
      ((lowerEdges t m k).take s).sum + (dirVec (t * k) k - dirVec (t * k) 0) := by
  have htail_len : (coreEdges t m k).tail.length = k - 1 := by
    rw [List.length_tail, length_coreEdges]
  cases s with
  | zero => omega
  | succ s' =>
    have hle1 : s' + 1 ≤ ([dirVec (t * k) k] ++ (coreEdges t m k).tail).length := by
      simp [htail_len]; omega
    have hle2 : s' + 1 ≤ ([dirVec (t * k) 0] ++ (coreEdges t m k).tail).length := by
      simp [htail_len]; omega
    have h1 : ([dirVec (t * k) k] ++ (coreEdges t m k).tail ++ [dirVec (t * k) 0]).take
        (s' + 1) = dirVec (t * k) k :: (coreEdges t m k).tail.take s' := by
      rw [List.take_append_of_le_length hle1, List.singleton_append, List.take_succ_cons]
    have h2 : ([dirVec (t * k) 0] ++ (coreEdges t m k).tail ++ [dirVec (t * k) k]).take
        (s' + 1) = dirVec (t * k) 0 :: (coreEdges t m k).tail.take s' := by
      rw [List.take_append_of_le_length hle2, List.singleton_append, List.take_succ_cons]
    rw [upperEdges_eq_cons_tail_append hk, lowerEdges_eq_cons_tail_append hk, h1, h2,
      List.sum_cons, List.sum_cons]
    abel

private theorem rot_dirVec_k_sub_zero {t k : ℕ} (hk : 2 ≤ k) :
    planeRot (-(Real.pi / (t : ℝ))) (dirVec (t * k) k - dirVec (t * k) 0) =
      !₂[0, 2 * Real.sin (Real.pi / (t : ℝ))] := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hang : 2 * Real.pi * (k : ℝ) / ((t * k : ℕ) : ℝ) - Real.pi / (t : ℝ) =
      Real.pi / (t : ℝ) := by
    push_cast; field_simp; ring
  rw [map_sub, dirVec_zero, planeRot_unitVec, zero_add, rot_dirVec_eq t k, hang]
  ext a
  fin_cases a
  · simp [unitVec_apply_zero, Real.cos_neg]
  · simp [unitVec_apply_one, Real.sin_neg]; ring

private noncomputable def rotProtoPoly (t m k : ℕ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) (2 * k + 2) :=
  ⟨fun r ↦
    if r.1 ≤ k + 1 then !₂[rotCumX t m k r.1, rotCumY t m k r.1]
    else !₂[rotCumX t m k (2 * k + 2 - r.1), upperY t m k (2 * k + 2 - r.1)]⟩

private theorem rotProtoPoly_apply_le {t m k : ℕ} {r : Fin (2 * k + 2)} (hr : r.1 ≤ k + 1) :
    rotProtoPoly t m k r = !₂[rotCumX t m k r.1, rotCumY t m k r.1] :=
  ite_eq_left_iff.mpr (fun h ↦ False.elim (h hr))

private theorem rotProtoPoly_apply_gt {t m k : ℕ} {r : Fin (2 * k + 2)} (hr : k + 1 < r.1) :
    rotProtoPoly t m k r =
      !₂[rotCumX t m k (2 * k + 2 - r.1), upperY t m k (2 * k + 2 - r.1)] :=
  ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))

private theorem rotProtoPoly_apply_upper {t m k : ℕ} {r : Fin (2 * k + 2)} (hr : k + 1 ≤ r.1) :
    rotProtoPoly t m k r =
      !₂[rotCumX t m k (2 * k + 2 - r.1), upperY t m k (2 * k + 2 - r.1)] := by
  by_cases heq : r.1 = k + 1
  · rw [rotProtoPoly_apply_le (by omega), heq,
      show 2 * k + 2 - (k + 1) = k + 1 by omega, upperY_end]
  · exact rotProtoPoly_apply_gt (by omega)

private theorem rotProtoPoly_eq_map {t m k : ℕ} (hk : 2 ≤ k)
    (r : Fin ((lowerEdges t m k).length + (upperEdges t m k).length)) :
    (prototilePolygon t m k).map (planeRot (-(Real.pi / (t : ℝ)))).toLinearMap.toAffineMap r =
      rotProtoPoly t m k (Fin.cast (prototilePolygon_length t m k) r) := by
  have hlenL : (lowerEdges t m k).length = k + 1 := by simp [lowerEdges_def]
  have hlenU : (upperEdges t m k).length = k + 1 := by simp [upperEdges_def]
  have hr_lt := r.2
  rw [Polygon.map_apply]
  change planeRot (-(Real.pi / (t : ℝ))) (prototilePolygon t m k r) =
    rotProtoPoly t m k (Fin.cast (prototilePolygon_length t m k) r)
  rw [prototilePolygon_def, closedBoundaryPolygon_apply]
  by_cases hle : r.1 ≤ k + 1
  · rw [rotProtoPoly_apply_le (by simpa using hle),
      take_prototileEdges_sum_lower t m k r.1 hle, rot_take_lowerEdges_sum hk hle]
    rfl
  · rw [rotProtoPoly_apply_gt (by simpa using (by omega : k + 1 < r.1))]
    set s := 2 * k + 2 - r.1
    have hs1 : 1 ≤ s := by omega
    have hsk : s ≤ k := by omega
    have hr_eq : r.1 = 2 * k + 2 - s := by omega
    have hcast_eq : 2 * k + 2 - (Fin.cast (prototilePolygon_length t m k) r).1 = s := by
      simp [s]
    rw [hcast_eq, hr_eq, take_prototileEdges_sum_upper t m (by omega) (by omega),
      take_upperEdges_eq_take_lowerEdges_add hk hs1 hsk, map_add,
      rot_take_lowerEdges_sum hk (by omega), rot_dirVec_k_sub_zero hk,
      upperY_core hs1 hsk]
    ext a
    fin_cases a <;> simp

private theorem rotEdgeX_zero_nonneg {t m k : ℕ} (ht : 2 ≤ t) : 0 ≤ rotEdgeX t m k 0 := by
  simp only [rotEdgeX, ↓reduceIte, Real.cos_neg]
  refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
  · have : 0 < Real.pi / (t : ℝ) := by positivity
    linarith [Real.pi_pos]
  · have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ht2

private theorem rotEdgeX_k_nonneg {t m k : ℕ} (ht : 2 ≤ t) (hk : 2 ≤ k) :
    0 ≤ rotEdgeX t m k k := by
  have hk0 : k ≠ 0 := by omega
  simp only [rotEdgeX, hk0, ↓reduceIte, lt_irrefl]
  refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_
  · have : 0 < Real.pi / (t : ℝ) := by positivity
    linarith [Real.pi_pos]
  · have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ht2

private theorem rotEdgeX_core_pos {t m k j : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t)
    (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hj2 : j ≤ k - 1) :
    0 < rotEdgeX t m k j := by
  have hj0 : j ≠ 0 := by omega
  have hjk : j < k := by omega
  simp only [rotEdgeX, hj0, ↓reduceIte, hjk]
  obtain ⟨hd1, _⟩ := dirIndex_core_bounds h hk hj1 hj2
  set d := dirIndex m k j
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hd_pos : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hd_lt : (d : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : d < k)
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · have h1 : 0 < 2 * Real.pi * (d : ℝ) / ((t * k : ℕ) : ℝ) := by positivity
    have h2 : Real.pi / (t : ℝ) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ht2
    linarith
  · have hlt : 2 * Real.pi * (d : ℝ) / ((t * k : ℕ) : ℝ) - Real.pi / (t : ℝ) <
        Real.pi / (t : ℝ) := by
      push_cast
      have hdiv : 2 * Real.pi * (d : ℝ) / ((t : ℝ) * (k : ℝ)) < 2 * (Real.pi / (t : ℝ)) := by
        rw [show 2 * Real.pi * (d : ℝ) / ((t : ℝ) * (k : ℝ)) =
            (2 * (Real.pi / (t : ℝ))) * ((d : ℝ) / (k : ℝ)) by ring]
        exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one hk_pos).mpr hd_lt)
      linarith
    have h2 : Real.pi / (t : ℝ) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ht2
    linarith

private theorem rotCumX_mono {t m k a b : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t)
    (hk : 2 ≤ k) (hab : a ≤ b) (hb : b ≤ k + 1) :
    rotCumX t m k a ≤ rotCumX t m k b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact le_rfl
  | succ b' ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hadj : rotCumX t m k b' ≤ rotCumX t m k (b' + 1) := by
        rw [rotCumX, le_add_iff_nonneg_right]
        by_cases hb0 : b' = 0
        · subst hb0; exact rotEdgeX_zero_nonneg ht
        · by_cases hbk : b' < k
          · exact (rotEdgeX_core_pos h ht hk (by omega) (by omega)).le
          · have hbk_eq : b' = k := by omega
            subst hbk_eq; exact rotEdgeX_k_nonneg ht hk
      exact (ih (by omega) (by omega)).trans hadj

private theorem rotCumX_strictMono_core {t m k a b : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t)
    (hk : 2 ≤ k) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ k) :
    rotCumX t m k a < rotCumX t m k b := by
  induction b with
  | zero => omega
  | succ b' ih =>
    have hstep : rotCumX t m k b' < rotCumX t m k (b' + 1) := by
      rw [rotCumX, lt_add_iff_pos_right]
      exact rotEdgeX_core_pos h ht hk (by omega) (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
    · exact (ih hlt (by omega)).trans hstep
    · exact hstep

private theorem rotCumX_lt_of_ne_end {t m k a b : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t)
    (hk : 2 ≤ k) (hab : a < b) (hb : b ≤ k + 1)
    (h01 : ¬ (a = 0 ∧ b = 1)) (hkk1 : ¬ (a = k ∧ b = k + 1)) :
    rotCumX t m k a < rotCumX t m k b := by
  by_cases ha0 : a = 0
  · subst ha0
    have hb2 : 2 ≤ b := by omega
    exact lt_of_le_of_lt (rotCumX_mono h ht hk (by omega : 0 ≤ 1) (by omega))
      (lt_of_lt_of_le (rotCumX_strictMono_core h ht hk le_rfl (by omega : 1 < 2) hk)
        (rotCumX_mono h ht hk hb2 hb))
  · have hak : a < k := by omega
    have ha1 : a + 1 ≤ k := by omega
    exact lt_of_lt_of_le (rotCumX_strictMono_core h ht hk (by omega) (by omega : a < a + 1) ha1)
      (rotCumX_mono h ht hk (by omega) hb)

private theorem sin_phi_pos {t : ℕ} (ht : 2 ≤ t) :
    0 < Real.sin (Real.pi / (t : ℝ)) := by
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  exact div_lt_self Real.pi_pos (by linarith)

private theorem rotEdgeY_zero_eq {t m k : ℕ} :
    rotEdgeY t m k 0 = -Real.sin (Real.pi / (t : ℝ)) := by
  simp [rotEdgeY, Real.sin_neg]

private theorem rotEdgeY_k_eq {t m k : ℕ} (hk : 2 ≤ k) :
    rotEdgeY t m k k = Real.sin (Real.pi / (t : ℝ)) := by
  have hk0 : k ≠ 0 := by omega
  simp [rotEdgeY, hk0]

private theorem rotProtoPoly_hasNondegenerateEdges {t m k : ℕ} (h : IsReducedParam m k)
    (ht : 2 ≤ t) (hk : 2 ≤ k) :
    (rotProtoPoly t m k).HasNondegenerateEdges := by
  intro i heq
  have hi_lt := i.2
  have hsin := sin_phi_pos ht
  have hx := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  have hy := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  by_cases hlast : i.1 = 2 * k + 1
  · have hi_eq : i = Fin.last (2 * k + 1) := Fin.ext hlast
    have hrot : finRotate (2 * k + 2) i = 0 := by rw [hi_eq, finRotate_last]
    rw [hrot, rotProtoPoly_apply_gt (by omega), rotProtoPoly_apply_le (by simp)] at hy
    rw [vec2_one, vec2_one] at hy
    have hs : 2 * k + 2 - i.1 = 1 := by omega
    simp only [hs, Fin.val_zero] at hy
    have hy0 : rotCumY t m k 0 = 0 := rfl
    have hy1 : rotCumY t m k 1 = -Real.sin (Real.pi / (t : ℝ)) := by
      rw [rotCumY, rotCumY, zero_add, rotEdgeY_zero_eq]
    rw [upperY_core le_rfl (by omega), hy1, hy0] at hy
    linarith
  · have hrot : (finRotate (2 * k + 2) i).1 = i.1 + 1 :=
      Fin.coe_finRotate_of_add_one_lt (by omega)
    by_cases hi0 : i.1 = 0
    · rw [rotProtoPoly_apply_le (by omega), rotProtoPoly_apply_le (by omega)] at hy
      rw [vec2_one, vec2_one] at hy
      simp only [hi0, hrot, zero_add] at hy
      have hy0 : rotCumY t m k 0 = 0 := rfl
      rw [hy0, rotCumY, hy0, rotEdgeY_zero_eq] at hy
      linarith
    · by_cases hik : i.1 < k
      · rw [rotProtoPoly_apply_le (by omega), rotProtoPoly_apply_le (by omega)] at hx
        rw [vec2_zero, vec2_zero, hrot] at hx
        have hlt := rotCumX_lt_of_ne_end h ht hk (by omega : i.1 < i.1 + 1) (by omega)
          (by omega) (by omega)
        linarith
      · by_cases hik_eq : i.1 = k
        · rw [rotProtoPoly_apply_le (by omega), rotProtoPoly_apply_le (by omega)] at hy
          rw [vec2_one, vec2_one] at hy
          simp only [hik_eq, hrot] at hy
          rw [rotCumY, rotEdgeY_k_eq hk] at hy
          linarith
        · by_cases hik1 : i.1 = k + 1
          · rw [rotProtoPoly_apply_le (by omega), rotProtoPoly_apply_gt (by omega)] at hy
            rw [vec2_one, vec2_one] at hy
            simp only [hik1, hrot] at hy
            have hs : 2 * k + 2 - (k + 1 + 1) = k := by omega
            rw [hs, upperY_core (by omega) le_rfl, rotCumY, rotEdgeY_k_eq hk] at hy
            linarith
          · rw [rotProtoPoly_apply_gt (by omega), rotProtoPoly_apply_gt (by omega)] at hx
            rw [vec2_zero, vec2_zero, hrot] at hx
            have hlt := rotCumX_lt_of_ne_end h ht hk
              (by omega : 2 * k + 2 - (i.1 + 1) < 2 * k + 2 - i.1) (by omega)
              (by omega) (by omega)
            linarith

private theorem rotProtoPoly_lower_edge_coords {t m k : ℕ} {i : Fin (2 * k + 2)} (hi : i.1 ≤ k)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (rotProtoPoly t m k).edgeSet ℝ i) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      x 0 = (1 - r) * rotCumX t m k i.1 + r * rotCumX t m k (i.1 + 1) ∧
      x 1 = (1 - r) * rotCumY t m k i.1 + r * rotCumY t m k (i.1 + 1) := by
  rcases mem_edgeSet_coords hx with ⟨r, hr0, hr1, hx0, hx1⟩
  have hrot : (finRotate (2 * k + 2) i).1 = i.1 + 1 :=
    Fin.coe_finRotate_of_add_one_lt (by omega)
  rw [rotProtoPoly_apply_le (by omega), rotProtoPoly_apply_le (by omega)] at hx0 hx1
  rw [vec2_zero, vec2_zero, hrot] at hx0
  rw [vec2_one, vec2_one, hrot] at hx1
  exact ⟨r, hr0, hr1, hx0, hx1⟩

private theorem rotProtoPoly_upper_edge_coords {t m k : ℕ} {j : Fin (2 * k + 2)}
    (hj : k + 1 ≤ j.1) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (rotProtoPoly t m k).edgeSet ℝ j) :
    let s := 2 * k + 1 - j.1
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      x 0 = (1 - r) * rotCumX t m k (s + 1) + r * rotCumX t m k s ∧
      x 1 = (1 - r) * upperY t m k (s + 1) + r * upperY t m k s := by
  intro s
  have hj_lt := j.2
  rcases mem_edgeSet_coords hx with ⟨r, hr0, hr1, hx0, hx1⟩
  have h1_eq : 2 * k + 2 - j.1 = s + 1 := by omega
  rw [rotProtoPoly_apply_upper hj] at hx0 hx1
  by_cases hlast : j.1 = 2 * k + 1
  · have hj_last : j = Fin.last (2 * k + 1) := Fin.ext hlast
    have hrot0 : finRotate (2 * k + 2) j = 0 := by rw [hj_last, finRotate_last]
    rw [hrot0, rotProtoPoly_apply_le (by simp)] at hx0 hx1
    rw [vec2_zero, vec2_zero] at hx0
    rw [vec2_one, vec2_one] at hx1
    simp only [Fin.val_zero] at hx0 hx1
    have hs0 : s = 0 := by omega
    rw [h1_eq] at hx0 hx1
    have hy0 : rotCumY t m k 0 = 0 := rfl
    refine ⟨r, hr0, hr1, ?_, ?_⟩
    · rw [hx0, hs0]
    · rw [hx1, hs0, upperY_zero, hy0]
  · have hrot_val : (finRotate (2 * k + 2) j).1 = j.1 + 1 :=
      Fin.coe_finRotate_of_add_one_lt (by omega)
    have hrot_lt : (finRotate (2 * k + 2) j).1 < 2 * k + 2 := (finRotate (2 * k + 2) j).2
    have h2_eq : 2 * k + 2 - (finRotate (2 * k + 2) j).1 = s := by omega
    rw [rotProtoPoly_apply_upper (by omega)] at hx0 hx1
    rw [vec2_zero, vec2_zero, h1_eq, h2_eq] at hx0
    rw [vec2_one, vec2_one, h1_eq, h2_eq] at hx1
    exact ⟨r, hr0, hr1, hx0, hx1⟩

private theorem rotProtoPoly_lower_x_range {t m k : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t)
    (hk : 2 ≤ k) {i : Fin (2 * k + 2)} (hi : i.1 ≤ k) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (rotProtoPoly t m k).edgeSet ℝ i) :
    rotCumX t m k i.1 ≤ x 0 ∧ x 0 ≤ rotCumX t m k (i.1 + 1) := by
  rcases rotProtoPoly_lower_edge_coords hi hx with ⟨r, hr0, hr1, hx0, _⟩
  have hmono := rotCumX_mono h ht hk (by omega : i.1 ≤ i.1 + 1) (by omega)
  exact ⟨by nlinarith, by nlinarith⟩

private theorem rotProtoPoly_upper_x_range {t m k : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t)
    (hk : 2 ≤ k) {j : Fin (2 * k + 2)} (hj : k + 1 ≤ j.1) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (rotProtoPoly t m k).edgeSet ℝ j) :
    let s := 2 * k + 1 - j.1
    rotCumX t m k s ≤ x 0 ∧ x 0 ≤ rotCumX t m k (s + 1) := by
  intro s
  have hj_lt := j.2
  rcases rotProtoPoly_upper_edge_coords hj hx with ⟨r, hr0, hr1, hx0, _⟩
  have hmono := rotCumX_mono h ht hk (by omega : s ≤ s + 1) (by omega)
  exact ⟨by nlinarith, by nlinarith⟩

private theorem rotProtoPoly_lower_at_zero {t m k : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t)
    (hk : 2 ≤ k) {i : Fin (2 * k + 2)} (hi : i.1 ≤ k) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (rotProtoPoly t m k).edgeSet ℝ i) (hx0 : x 0 = 0) :
    x 1 ≤ 0 ∧ (x 1 = 0 → i.1 = 0 ∧ x = rotProtoPoly t m k 0) := by
  have hsin := sin_phi_pos ht
  rcases rotProtoPoly_lower_edge_coords hi hx with ⟨r, hr0, hr1, hx0_eq, hx1_eq⟩
  have hy0 : rotCumY t m k 0 = 0 := rfl
  have hy1 : rotCumY t m k 1 = -Real.sin (Real.pi / (t : ℝ)) := by
    rw [rotCumY, rotCumY, zero_add, rotEdgeY_zero_eq]
  by_cases hi0 : i.1 = 0
  · rw [hi0, hy0, hy1] at hx1_eq
    have hx1_val : x 1 = -r * Real.sin (Real.pi / (t : ℝ)) := by linarith
    refine ⟨by nlinarith, fun hx1_zero ↦ ?_⟩
    have hr0' : r = 0 := by
      have : r * Real.sin (Real.pi / (t : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.mp this with rfl | hsin0
      · rfl
      · linarith
    refine ⟨hi0, ?_⟩
    rw [rotProtoPoly_apply_le (by simp)]
    ext a; fin_cases a
    · simp [hx0]; rfl
    · simp [hx1_zero, hy0]
  · by_cases hi1 : i.1 = 1
    · rw [hi1] at hx0_eq hx1_eq
      have h12 : rotCumX t m k 1 < rotCumX t m k 2 :=
        rotCumX_lt_of_ne_end h ht hk (by omega : 1 < 2) (by omega) (by omega) (by omega)
      have hx1_nonneg : 0 ≤ rotCumX t m k 1 :=
        rotCumX_mono h ht hk (by omega : 0 ≤ 1) (by omega)
      have hr0' : r = 0 := by nlinarith
      rw [hr0', hy1] at hx1_eq
      have hx1_neg : x 1 < 0 := by linarith
      exact ⟨hx1_neg.le, fun h ↦ False.elim (by linarith)⟩
    · exfalso
      have h2i : rotCumX t m k 2 ≤ rotCumX t m k i.1 :=
        rotCumX_mono h ht hk (by omega) (by omega)
      have h02 : rotCumX t m k 0 < rotCumX t m k 2 :=
        rotCumX_lt_of_ne_end h ht hk (by omega : 0 < 2) (by omega) (by omega) (by omega)
      have hx0_pos : 0 < rotCumX t m k 2 := by simpa [rotCumX] using h02
      have hmono := rotCumX_mono h ht hk (by omega : i.1 ≤ i.1 + 1) (by omega)
      nlinarith

private theorem rotProtoPoly_upper_at_zero {t m k : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t)
    (hk : 2 ≤ k) {j : Fin (2 * k + 2)} (hj : k + 1 ≤ j.1) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (rotProtoPoly t m k).edgeSet ℝ j) (hx0 : x 0 = 0) :
    0 ≤ x 1 ∧ (x 1 = 0 → j.1 = 2 * k + 1 ∧ x = rotProtoPoly t m k 0) := by
  have hj_lt := j.2
  have hsin := sin_phi_pos ht
  rcases rotProtoPoly_upper_edge_coords hj hx with ⟨r, hr0, hr1, hx0_eq, hx1_eq⟩
  set s := 2 * k + 1 - j.1
  have hy0 : rotCumY t m k 0 = 0 := rfl
  have hy1 : rotCumY t m k 1 = -Real.sin (Real.pi / (t : ℝ)) := by
    rw [rotCumY, rotCumY, zero_add, rotEdgeY_zero_eq]
  by_cases hs0 : s = 0
  · have hj_last : j.1 = 2 * k + 1 := by omega
    rw [hs0, upperY_zero, upperY_core le_rfl (by omega), hy1] at hx1_eq
    have hx1_val : x 1 = (1 - r) * Real.sin (Real.pi / (t : ℝ)) := by linarith
    refine ⟨by nlinarith, fun hx1_zero ↦ ?_⟩
    have hr1' : r = 1 := by
      have : (1 - r) * Real.sin (Real.pi / (t : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1r | hsin0
      · linarith
      · linarith
    refine ⟨hj_last, ?_⟩
    rw [rotProtoPoly_apply_le (by simp)]
    ext a; fin_cases a
    · simp [hx0]; rfl
    · simp [hx1_zero, hy0]
  · by_cases hs1 : s = 1
    · rw [hs1] at hx0_eq hx1_eq
      rw [upperY_core le_rfl (by omega), hy1] at hx1_eq
      have h12 : rotCumX t m k 1 < rotCumX t m k 2 :=
        rotCumX_lt_of_ne_end h ht hk (by omega : 1 < 2) (by omega) (by omega) (by omega)
      have hx1_nonneg : 0 ≤ rotCumX t m k 1 :=
        rotCumX_mono h ht hk (by omega : 0 ≤ 1) (by omega)
      have hr1' : r = 1 := by nlinarith
      rw [hr1'] at hx1_eq
      have hx1_pos : 0 < x 1 := by linarith
      exact ⟨hx1_pos.le, fun h ↦ False.elim (by linarith)⟩
    · exfalso
      have h2s : rotCumX t m k 2 ≤ rotCumX t m k s :=
        rotCumX_mono h ht hk (by omega) (by omega)
      have h02 : rotCumX t m k 0 < rotCumX t m k 2 :=
        rotCumX_lt_of_ne_end h ht hk (by omega : 0 < 2) (by omega) (by omega) (by omega)
      have hx0_pos : 0 < rotCumX t m k 2 := by simpa [rotCumX] using h02
      have hmono := rotCumX_mono h ht hk (by omega : s ≤ s + 1) (by omega)
      nlinarith

private theorem rotProtoPoly_lower_at_end {t m k : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t)
    (hk : 2 ≤ k) {i : Fin (2 * k + 2)} (hi : i.1 ≤ k) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (rotProtoPoly t m k).edgeSet ℝ i) (hx0 : x 0 = rotCumX t m k (k + 1)) :
    x 1 ≤ rotCumY t m k (k + 1) ∧
      (x 1 = rotCumY t m k (k + 1) → i.1 = k ∧ x = rotProtoPoly t m k ⟨k + 1, by omega⟩) := by
  have hsin := sin_phi_pos ht
  rcases rotProtoPoly_lower_edge_coords hi hx with ⟨r, hr0, hr1, hx0_eq, hx1_eq⟩
  have hyk1 : rotCumY t m k (k + 1) = rotCumY t m k k + Real.sin (Real.pi / (t : ℝ)) := by
    rw [rotCumY, rotEdgeY_k_eq hk]
  by_cases hik : i.1 = k
  · rw [hik, hyk1] at hx1_eq
    have hx1_val : x 1 = rotCumY t m k (k + 1) - (1 - r) * Real.sin (Real.pi / (t : ℝ)) := by
      linarith
    refine ⟨by nlinarith, fun hx1_end ↦ ?_⟩
    have hr1' : r = 1 := by
      have : (1 - r) * Real.sin (Real.pi / (t : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1r | hsin0
      · linarith
      · linarith
    refine ⟨hik, ?_⟩
    rw [rotProtoPoly_apply_le (by dsimp; omega)]
    ext a; fin_cases a
    · exact hx0
    · exact hx1_end
  · by_cases hik1 : i.1 = k - 1
    · have hi_succ : k - 1 + 1 = k := by omega
      rw [hik1, hi_succ] at hx0_eq hx1_eq
      have hkm1_k : rotCumX t m k (k - 1) < rotCumX t m k k :=
        rotCumX_lt_of_ne_end h ht hk (by omega : k - 1 < k) (by omega) (by omega) (by omega)
      have hkk1 : rotCumX t m k k ≤ rotCumX t m k (k + 1) :=
        rotCumX_mono h ht hk (by omega : k ≤ k + 1) le_rfl
      have hr1' : r = 1 := by nlinarith
      rw [hr1'] at hx1_eq
      have hx1_lt : x 1 < rotCumY t m k (k + 1) := by linarith
      exact ⟨hx1_lt.le, fun h1 ↦ False.elim (by linarith)⟩
    · exfalso
      have hi1_km1 : rotCumX t m k (i.1 + 1) ≤ rotCumX t m k (k - 1) :=
        rotCumX_mono h ht hk (by omega) (by omega)
      have hkm1_k1 : rotCumX t m k (k - 1) < rotCumX t m k (k + 1) :=
        rotCumX_lt_of_ne_end h ht hk (by omega : k - 1 < k + 1) le_rfl (by omega) (by omega)
      have hmono := rotCumX_mono h ht hk (by omega : i.1 ≤ i.1 + 1) (by omega)
      nlinarith

private theorem rotProtoPoly_upper_at_end {t m k : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t)
    (hk : 2 ≤ k) {j : Fin (2 * k + 2)} (hj : k + 1 ≤ j.1) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (rotProtoPoly t m k).edgeSet ℝ j) (hx0 : x 0 = rotCumX t m k (k + 1)) :
    rotCumY t m k (k + 1) ≤ x 1 ∧
      (x 1 = rotCumY t m k (k + 1) → j.1 = k + 1 ∧ x = rotProtoPoly t m k ⟨k + 1, by omega⟩) := by
  have hj_lt := j.2
  have hsin := sin_phi_pos ht
  rcases rotProtoPoly_upper_edge_coords hj hx with ⟨r, hr0, hr1, hx0_eq, hx1_eq⟩
  set s := 2 * k + 1 - j.1
  have hyk1 : rotCumY t m k (k + 1) = rotCumY t m k k + Real.sin (Real.pi / (t : ℝ)) := by
    rw [rotCumY, rotEdgeY_k_eq hk]
  by_cases hsk : s = k
  · have hj_eq : j.1 = k + 1 := by omega
    rw [hsk, upperY_end, upperY_core (by omega) le_rfl, hyk1] at hx1_eq
    have hx1_val : x 1 = rotCumY t m k (k + 1) + r * Real.sin (Real.pi / (t : ℝ)) := by linarith
    refine ⟨by nlinarith, fun hx1_end ↦ ?_⟩
    have hr0' : r = 0 := by
      have : r * Real.sin (Real.pi / (t : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.mp this with rfl | hsin0
      · rfl
      · linarith
    refine ⟨hj_eq, ?_⟩
    rw [rotProtoPoly_apply_le (by dsimp; omega)]
    ext a; fin_cases a
    · exact hx0
    · exact hx1_end
  · by_cases hsk1 : s = k - 1
    · have hs_succ : k - 1 + 1 = k := by omega
      rw [hsk1, hs_succ] at hx0_eq hx1_eq
      rw [upperY_core (by omega) le_rfl] at hx1_eq
      have hkm1_k : rotCumX t m k (k - 1) < rotCumX t m k k :=
        rotCumX_lt_of_ne_end h ht hk (by omega : k - 1 < k) (by omega) (by omega) (by omega)
      have hkk1 : rotCumX t m k k ≤ rotCumX t m k (k + 1) :=
        rotCumX_mono h ht hk (by omega : k ≤ k + 1) le_rfl
      have hr0' : r = 0 := by nlinarith
      rw [hr0'] at hx1_eq
      have hx1_gt : rotCumY t m k (k + 1) < x 1 := by linarith
      exact ⟨hx1_gt.le, fun h1 ↦ False.elim (by linarith)⟩
    · exfalso
      have hs1_km1 : rotCumX t m k (s + 1) ≤ rotCumX t m k (k - 1) :=
        rotCumX_mono h ht hk (by omega) (by omega)
      have hkm1_k1 : rotCumX t m k (k - 1) < rotCumX t m k (k + 1) :=
        rotCumX_lt_of_ne_end h ht hk (by omega : k - 1 < k + 1) le_rfl (by omega) (by omega)
      have hmono := rotCumX_mono h ht hk (by omega : s ≤ s + 1) (by omega)
      nlinarith

private theorem rotProtoPoly_lower_interior_lt {t m k : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t)
    (hk : 2 ≤ k) {i : Fin (2 * k + 2)} (hi : i.1 ≤ k) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (rotProtoPoly t m k).edgeSet ℝ i)
    (hx0_pos : 0 < x 0) (hx0_lt : x 0 < rotCumX t m k (k + 1)) :
    rotCumX t m k i.1 < rotCumX t m k (i.1 + 1) := by
  rcases rotProtoPoly_lower_x_range h ht hk hi hx with ⟨hlo, hhi⟩
  by_contra hnot
  have hmono := rotCumX_mono h ht hk (by omega : i.1 ≤ i.1 + 1) (by omega)
  have heq : rotCumX t m k i.1 = rotCumX t m k (i.1 + 1) := by linarith
  by_cases hi0 : i.1 = 0
  · have h0 : rotCumX t m k 0 = 0 := rfl
    rw [hi0, h0] at heq
    rw [hi0] at hhi
    linarith
  · by_cases hik : i.1 = k
    · rw [hik] at heq hlo
      linarith
    · have hlt := rotCumX_lt_of_ne_end h ht hk (by omega : i.1 < i.1 + 1) (by omega)
        (by omega) (by omega)
      linarith

private theorem rotProtoPoly_upper_interior_lt {t m k : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t)
    (hk : 2 ≤ k) {j : Fin (2 * k + 2)} (hj : k + 1 ≤ j.1) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (rotProtoPoly t m k).edgeSet ℝ j)
    (hx0_pos : 0 < x 0) (hx0_lt : x 0 < rotCumX t m k (k + 1)) :
    let s := 2 * k + 1 - j.1
    rotCumX t m k s < rotCumX t m k (s + 1) := by
  intro s
  have hj_lt := j.2
  rcases rotProtoPoly_upper_x_range h ht hk hj hx with ⟨hlo, hhi⟩
  change rotCumX t m k s ≤ x 0 at hlo
  change x 0 ≤ rotCumX t m k (s + 1) at hhi
  by_contra hnot
  have hmono := rotCumX_mono h ht hk (by omega : s ≤ s + 1) (by omega)
  have heq : rotCumX t m k s = rotCumX t m k (s + 1) := by linarith
  by_cases hs0 : s = 0
  · have h0 : rotCumX t m k 0 = 0 := rfl
    rw [hs0, h0] at heq
    rw [hs0] at hhi
    linarith
  · by_cases hsk : s = k
    · rw [hsk] at heq hlo
      linarith
    · have hlt := rotCumX_lt_of_ne_end h ht hk (by omega : s < s + 1) (by omega)
        (by omega) (by omega)
      linarith

private theorem rotProtoPoly_lower_y_lt_upper_y {t m k : ℕ} (h : IsReducedParam m k)
    (ht : 2 ≤ t) (hk : 2 ≤ k) {i j : Fin (2 * k + 2)} (hi : i.1 ≤ k) (hj : k + 1 ≤ j.1)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hxi : x ∈ (rotProtoPoly t m k).edgeSet ℝ i)
    (hxj : x ∈ (rotProtoPoly t m k).edgeSet ℝ j) :
    (j = finRotate (2 * k + 2) i ∧ x = rotProtoPoly t m k j) ∨
      (i = finRotate (2 * k + 2) j ∧ x = rotProtoPoly t m k i) := by
  have hj_lt := j.2
  have hsin := sin_phi_pos ht
  rcases rotProtoPoly_lower_x_range h ht hk hi hxi with ⟨hxi_lo, hxi_hi⟩
  have h0_le_xi : 0 ≤ rotCumX t m k i.1 := by
    simpa [rotCumX] using rotCumX_mono h ht hk (by omega : 0 ≤ i.1) (by omega)
  have hxi1_le_end : rotCumX t m k (i.1 + 1) ≤ rotCumX t m k (k + 1) :=
    rotCumX_mono h ht hk (by omega : i.1 + 1 ≤ k + 1) le_rfl
  by_cases hx0_zero : x 0 = 0
  · rcases rotProtoPoly_lower_at_zero h ht hk hi hxi hx0_zero with ⟨hxi1_le, hxi1_eq⟩
    rcases rotProtoPoly_upper_at_zero h ht hk hj hxj hx0_zero with ⟨hxj1_ge, hxj1_eq⟩
    have hx1_zero : x 1 = 0 := by linarith
    rcases hxi1_eq hx1_zero with ⟨hi0, hx_eq⟩
    rcases hxj1_eq hx1_zero with ⟨hj_last, _⟩
    have hi_zero : i = 0 := Fin.ext hi0
    have hj_fin : j = Fin.last (2 * k + 1) := Fin.ext hj_last
    have hrot : i = finRotate (2 * k + 2) j := by rw [hj_fin, finRotate_last, hi_zero]
    exact Or.inr ⟨hrot, by rw [hi_zero]; exact hx_eq⟩
  · by_cases hx0_end : x 0 = rotCumX t m k (k + 1)
    · rcases rotProtoPoly_lower_at_end h ht hk hi hxi hx0_end with ⟨hxi1_le, hxi1_eq⟩
      rcases rotProtoPoly_upper_at_end h ht hk hj hxj hx0_end with ⟨hxj1_ge, hxj1_eq⟩
      have hx1_end : x 1 = rotCumY t m k (k + 1) := by linarith
      rcases hxi1_eq hx1_end with ⟨hik, _⟩
      rcases hxj1_eq hx1_end with ⟨hj_k1, hx_eq⟩
      have hrot : j = finRotate (2 * k + 2) i := by
        ext
        rw [Fin.coe_finRotate_of_add_one_lt (by omega)]
        omega
      have hj_fin : j = ⟨k + 1, by omega⟩ := Fin.ext hj_k1
      exact Or.inl ⟨hrot, by rw [hj_fin]; exact hx_eq⟩
    · exfalso
      have hx0_pos : 0 < x 0 := lt_of_le_of_ne (by linarith) (Ne.symm hx0_zero)
      have hx0_lt : x 0 < rotCumX t m k (k + 1) := lt_of_le_of_ne (by linarith) hx0_end
      have hi_lt_x := rotProtoPoly_lower_interior_lt h ht hk hi hxi hx0_pos hx0_lt
      have hj_lt_x := rotProtoPoly_upper_interior_lt h ht hk hj hxj hx0_pos hx0_lt
      set s := 2 * k + 1 - j.1
      change rotCumX t m k s < rotCumX t m k (s + 1) at hj_lt_x
      rcases rotProtoPoly_lower_edge_coords hi hxi with ⟨ri, hri0, hri1, hxi0, hxi1⟩
      rcases rotProtoPoly_upper_edge_coords hj hxj with ⟨rj, hrj0, hrj1, hxj0, hxj1⟩
      change x 0 = (1 - rj) * rotCumX t m k (s + 1) + rj * rotCumX t m k s at hxj0
      change x 1 = (1 - rj) * upperY t m k (s + 1) + rj * upperY t m k s at hxj1
      rcases rotProtoPoly_upper_x_range h ht hk hj hxj with ⟨hxj_lo, hxj_hi⟩
      change rotCumX t m k s ≤ x 0 at hxj_lo
      change x 0 ≤ rotCumX t m k (s + 1) at hxj_hi
      have hsi_eq : s = i.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hstep : rotCumX t m k (s + 1) ≤ rotCumX t m k i.1 :=
            rotCumX_mono h ht hk (by omega) (by omega)
          have hx_eq : x 0 = rotCumX t m k i.1 := by linarith
          have hri0' : ri = 0 := by nlinarith
          have hs_eq : s + 1 = i.1 := by
            by_contra hne2
            have hlt2 := rotCumX_lt_of_ne_end h ht hk (by omega : s + 1 < i.1) (by omega)
              (by omega) (by omega)
            linarith
          have hrj0' : rj = 0 := by nlinarith
          rw [hri0'] at hxi1
          rw [hrj0', hs_eq, upperY_core (by omega) hi] at hxj1
          linarith
        · have hstep : rotCumX t m k (i.1 + 1) ≤ rotCumX t m k s :=
            rotCumX_mono h ht hk (by omega) (by omega)
          have hx_eq : x 0 = rotCumX t m k s := by linarith
          have hrj1' : rj = 1 := by nlinarith
          have his_eq : i.1 + 1 = s := by
            by_contra hne2
            have hlt2 := rotCumX_lt_of_ne_end h ht hk (by omega : i.1 + 1 < s) (by omega)
              (by omega) (by omega)
            linarith
          have hri1' : ri = 1 := by nlinarith
          have hs_pos : 1 ≤ s := by omega
          have hs_le : s ≤ k := by omega
          rw [hri1', his_eq] at hxi1
          rw [hrj1', upperY_core hs_pos hs_le] at hxj1
          linarith
      rw [hsi_eq] at hxj0 hxj1
      have hri_rj : ri = 1 - rj := by nlinarith
      rw [hri_rj] at hxi1
      by_cases hi0 : i.1 = 0
      · rw [hi0, upperY_zero, upperY_core le_rfl (by omega)] at hxj1
        rw [hi0] at hxj0
        have hrj1_lt : rj < 1 := by
          by_contra hge
          have hrj_eq : rj = 1 := by linarith
          have h0 : rotCumX t m k 0 = 0 := rfl
          rw [hrj_eq, h0] at hxj0
          linarith
        have h1rj_pos : 0 < 1 - rj := by linarith
        have h2sin_pos : 0 < (1 - rj) * (2 * Real.sin (Real.pi / (t : ℝ))) := by positivity
        have hy0 : rotCumY t m k 0 = 0 := rfl
        rw [hi0, hy0] at hxi1
        linarith
      · by_cases hik : i.1 = k
        · rw [hik, upperY_end, upperY_core (by omega) le_rfl] at hxj1
          rw [hik] at hxj0
          have hrj0_pos : 0 < rj := by
            by_contra hle
            have hrj_eq : rj = 0 := by linarith
            rw [hrj_eq] at hxj0
            linarith
          have h2sin_pos : 0 < rj * (2 * Real.sin (Real.pi / (t : ℝ))) := by positivity
          rw [hik] at hxi1
          linarith
        · rw [upperY_core (by omega) hi, upperY_core (by omega) (by omega)] at hxj1
          linarith

private theorem rotProtoPoly_eq_vertex_of_lt {t m k : ℕ} (h : IsReducedParam m k)
    (ht : 2 ≤ t) (hk : 2 ≤ k) {i j : Fin (2 * k + 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hij : i < j)
    (hxi : x ∈ (rotProtoPoly t m k).edgeSet ℝ i)
    (hxj : x ∈ (rotProtoPoly t m k).edgeSet ℝ j) :
    (j = finRotate (2 * k + 2) i ∧ x = rotProtoPoly t m k j) ∨
      (i = finRotate (2 * k + 2) j ∧ x = rotProtoPoly t m k i) := by
  have hj_lt := j.2
  by_cases hj_low : j.1 ≤ k
  · have hi_low : i.1 ≤ k := by omega
    rcases rotProtoPoly_lower_x_range h ht hk hi_low hxi with ⟨_, hxi_hi⟩
    rcases rotProtoPoly_lower_x_range h ht hk hj_low hxj with ⟨hxj_lo, _⟩
    have hij_succ : i.1 + 1 = j.1 := by
      by_contra hne
      have hlt := rotCumX_lt_of_ne_end h ht hk (by omega : i.1 + 1 < j.1) (by omega)
        (by omega) (by omega)
      linarith
    have hrot : j = finRotate (2 * k + 2) i := by
      ext; rw [Fin.coe_finRotate_of_add_one_lt (by omega)]; exact hij_succ.symm
    have hx0 : x 0 = rotCumX t m k j.1 := by
      rw [← hij_succ] at hxj_lo ⊢
      linarith
    rcases rotProtoPoly_lower_edge_coords hi_low hxi with ⟨ri, hri0, hri1, hxi0, hxi1⟩
    rcases rotProtoPoly_lower_edge_coords hj_low hxj with ⟨rj, hrj0, hrj1, hxj0, hxj1⟩
    have hx1 : x 1 = rotCumY t m k j.1 := by
      by_cases hi0 : i.1 = 0
      · have hj1_eq : j.1 = 1 := by omega
        have hlt_j := rotCumX_lt_of_ne_end h ht hk (by omega : j.1 < j.1 + 1) (by omega)
          (by omega) (by omega)
        have hrj0' : rj = 0 := by nlinarith
        rw [hrj0'] at hxj1
        linarith
      · have hlt_i := rotCumX_lt_of_ne_end h ht hk (by omega : i.1 < i.1 + 1) (by omega)
          (by omega) (by omega)
        have hri1' : ri = 1 := by rw [← hij_succ] at hx0; nlinarith
        rw [hri1', hij_succ] at hxi1
        linarith
    refine Or.inl ⟨hrot, ?_⟩
    rw [rotProtoPoly_apply_le (by omega)]
    ext a; fin_cases a
    · exact hx0
    · exact hx1
  · by_cases hi_low : i.1 ≤ k
    · exact rotProtoPoly_lower_y_lt_upper_y h ht hk hi_low (by omega) hxi hxj
    · have hi_up : k + 1 ≤ i.1 := by omega
      have hj_up : k + 1 ≤ j.1 := by omega
      set si := 2 * k + 1 - i.1
      set sj := 2 * k + 1 - j.1
      rcases rotProtoPoly_upper_x_range h ht hk hi_up hxi with ⟨hxi_lo, _⟩
      rcases rotProtoPoly_upper_x_range h ht hk hj_up hxj with ⟨_, hxj_hi⟩
      change rotCumX t m k si ≤ x 0 at hxi_lo
      change x 0 ≤ rotCumX t m k (sj + 1) at hxj_hi
      have hsj_succ : sj + 1 = si := by
        by_contra hne
        have hlt := rotCumX_lt_of_ne_end h ht hk (by omega : sj + 1 < si) (by omega)
          (by omega) (by omega)
        linarith
      have hij_succ : i.1 + 1 = j.1 := by omega
      have hrot : j = finRotate (2 * k + 2) i := by
        ext; rw [Fin.coe_finRotate_of_add_one_lt (by omega)]; exact hij_succ.symm
      have heq_j : 2 * k + 2 - j.1 = si := by omega
      have hx0 : x 0 = rotCumX t m k (2 * k + 2 - j.1) := by
        rw [heq_j]
        rw [← hsj_succ] at hxi_lo ⊢
        linarith
      rcases rotProtoPoly_upper_edge_coords hi_up hxi with ⟨ri, hri0, hri1, hxi0, hxi1⟩
      rcases rotProtoPoly_upper_edge_coords hj_up hxj with ⟨rj, hrj0, hrj1, hxj0, hxj1⟩
      change x 0 = (1 - ri) * rotCumX t m k (si + 1) + ri * rotCumX t m k si at hxi0
      change x 1 = (1 - ri) * upperY t m k (si + 1) + ri * upperY t m k si at hxi1
      change x 0 = (1 - rj) * rotCumX t m k (sj + 1) + rj * rotCumX t m k sj at hxj0
      change x 1 = (1 - rj) * upperY t m k (sj + 1) + rj * upperY t m k sj at hxj1
      have hx1 : x 1 = upperY t m k (2 * k + 2 - j.1) := by
        by_cases hsj0 : sj = 0
        · have hlt_i := rotCumX_lt_of_ne_end h ht hk (by omega : si < si + 1) (by omega)
            (by omega) (by omega)
          have hri1' : ri = 1 := by rw [heq_j] at hx0; nlinarith
          rw [hri1', ← heq_j] at hxi1
          linarith
        · have hlt_j := rotCumX_lt_of_ne_end h ht hk (by omega : sj < sj + 1) (by omega)
            (by omega) (by omega)
          have hrj0' : rj = 0 := by rw [heq_j, ← hsj_succ] at hx0; nlinarith
          rw [hrj0', hsj_succ, ← heq_j] at hxj1
          linarith
      refine Or.inl ⟨hrot, ?_⟩
      rw [rotProtoPoly_apply_gt (by omega)]
      ext a; fin_cases a
      · exact hx0
      · exact hx1

private theorem rotProtoPoly_isSimple {t m k : ℕ} (h : IsReducedParam m k) (ht : 2 ≤ t)
    (hk : 2 ≤ k) : (rotProtoPoly t m k).IsSimple ℝ := by
  refine ⟨rotProtoPoly_hasNondegenerateEdges h ht hk, fun i j x hne hxi hxj ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact rotProtoPoly_eq_vertex_of_lt h ht hk hlt hxi hxj
  · exact (rotProtoPoly_eq_vertex_of_lt h ht hk hgt hxj hxi).symm

/-- For every reduced parameter `(m, k)` with $k \ge 2$ and every integer $t \ge 2$, the
$(2k + 2)$-gon prototile `prototilePolygon t m k` is a simple polygon (`\label{sec:prelim}`,
line 184). -/
theorem isSimple_prototilePolygon {t m k : ℕ} (h : IsReducedParam m k) (hk : 2 ≤ k)
    (ht : 2 ≤ t) : (prototilePolygon t m k).IsSimple ℝ := by
  let rot := planeRot (-(Real.pi / (t : ℝ)))
  let f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    rot.toLinearMap.toAffineMap
  rw [← Polygon.isSimple_map_iff (f := f) rot.injective]
  exact isSimple_of_eq_cast (prototilePolygon_length t m k)
    (fun r ↦ rotProtoPoly_eq_map hk r) (rotProtoPoly_isSimple h ht hk)

/-- Mediant splicing preserves prototile simplicity (`\label{thm:splice}`, lines 312--315): for
any Farey-adjacent parameters `(m₁, k₁)` and `(m₂, k₂)` and common $t \ge 2$, the mediant
prototile `prototilePolygon t (m₁ + m₂) (k₁ + k₂)` is a simple polygon. -/
theorem mediant_splicing_isSimple {t m₁ k₁ m₂ k₂ : ℕ} (h : AreFareyAdjacent m₁ k₁ m₂ k₂)
    (ht : 2 ≤ t) :
    (prototilePolygon t (m₁ + m₂) (k₁ + k₂)).IsSimple ℝ := by
  have hk₁ : 1 ≤ k₁ := (isReducedParam_iff.mp (areFareyAdjacent_iff.mp h).1).1
  have hk₂ : 1 ≤ k₂ := (isReducedParam_iff.mp (areFareyAdjacent_iff.mp h).2.1).1
  exact isSimple_prototilePolygon h.mediant_isReducedParam (by omega) ht

/-! ### Decoration Attachment Instantiation at $t = 3$ -/

/-- Instantiation of Theorem 6.1 Part (2) (`separation_decoration_attachment`) on the $t = 3$
zero-sum decoration templates `threeZeroSumLowerTemplate` and `threeZeroSumUpperTemplate`. -/
theorem threeZeroSumTemplate_separation {m₁ k₁ m₂ k₂ : ℕ}
    (h : AreFareyAdjacent m₁ k₁ m₂ k₂) :
    threeZeroSumLowerTemplate.splicePath 3 m₁ k₁ m₂ k₂ =
        threeZeroSumLowerTemplate.evalPath 3 (m₁ + m₂) (k₁ + k₂) ∧
      threeZeroSumUpperTemplate.splicePath 3 m₁ k₁ m₂ k₂ =
        threeZeroSumUpperTemplate.evalPath 3 (m₁ + m₂) (k₁ + k₂) ∧
      (threeZeroSumLowerTemplate.splicePath 3 m₁ k₁ m₂ k₂).getLast
          (threeZeroSumLowerTemplate.splicePath_ne_nil 3 m₁ k₁ m₂ k₂) =
        (threeZeroSumUpperTemplate.splicePath 3 m₁ k₁ m₂ k₂).getLast
          (threeZeroSumUpperTemplate.splicePath_ne_nil 3 m₁ k₁ m₂ k₂) ∧
      (threeZeroSumLowerTemplate.evalPath 3 (m₁ + m₂) (k₁ + k₂)).getLast
          (threeZeroSumLowerTemplate.evalPath_ne_nil 3 (m₁ + m₂) (k₁ + k₂)) =
        (threeZeroSumUpperTemplate.evalPath 3 (m₁ + m₂) (k₁ + k₂)).getLast
          (threeZeroSumUpperTemplate.evalPath_ne_nil 3 (m₁ + m₂) (k₁ + k₂)) :=
  separation_decoration_attachment h (by omega : 2 ≤ 3) threeZeroSumTemplate_closed_not_perm.2.2.1

end Papers.arxiv_2609_01270
