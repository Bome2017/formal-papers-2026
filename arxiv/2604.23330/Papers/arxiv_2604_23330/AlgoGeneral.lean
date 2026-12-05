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


public import Papers.arxiv_2604_23330.AlgoGeneralEmit
public import Papers.arxiv_2604_23330.AlgoGeneralVertexSweep

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-Setting `O(n²)` Algorithm (Section 4.2 & Corollary 5.1)

Combines `dedupWedgeLinesM`, `buildLineArrDCELM`, `computeFaceCountsM`, `emitFacesAndEdgesM`, and
`emitVerticesM` to prove:

* **General `(b, h)`-threshold remark** (`main.tex:451`): `algoGeneralThresholdM` computes the
  exact union of cells contained in at least `b` bowties and `h` hourglasses in `O(n²)` operations
  (and simultaneously decides the mixed closed-bowtie / open-hourglass threshold).
* **Theorem 4.2** (`thm_algoGeneralCase`, `main.tex:446-448`): `algoGeneralCaseM` computes the
  exact intersection of any `n` double-wedges in `O(n²)` operations.
* **Corollary 5.1** (`cor_complexity`, `main.tex:476-478`): `O(n²)` decision algorithms for
  `DoubleWedgeIntersection` (closed), `DoubleWedgeIntersectionMixed` (mixed), and
  `StabbingAvoidingSegments` (handling both vertical and non-vertical segments/lines via two
  invertible shears and projective duality).
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

/-! ### Part 1: General `(b, h)`-threshold and Theorem 4.2 (`O(n²)`) -/

/-- Count bowties in concrete `DoubleWedgeData` input. -/
@[expose] def countBowtiesData {R : Type} (Dw : List (DoubleWedgeData R)) : ℕ :=
  (Dw.filter fun d ↦ d.kind == .bowtie).length

/-- Count hourglasses in concrete `DoubleWedgeData` input. -/
@[expose] def countHourglassesData {R : Type} (Dw : List (DoubleWedgeData R)) : ℕ :=
  (Dw.filter fun d ↦ d.kind == .hourglass).length

private theorem countBowtiesData_map (Dw : List DoubleWedge) :
    countBowtiesData (Dw.map DoubleWedge.toData) = countBowties Dw := by
  induction Dw with
  | nil => rfl
  | cons d ds ih =>
    simp only [countBowtiesData, countBowties_cons, List.map_cons, List.filter_cons] at ih ⊢
    cases hk : d.kind <;> simp [hk, ih]; omega

private theorem countHourglassesData_map (Dw : List DoubleWedge) :
    countHourglassesData (Dw.map DoubleWedge.toData) = countHourglasses Dw := by
  induction Dw with
  | nil => rfl
  | cons d ds ih =>
    simp only [countHourglassesData, countHourglasses_cons, List.map_cons, List.filter_cons] at ih ⊢
    cases hk : d.kind <;> simp [hk, ih]; omega

/-- General `(b, h)`-threshold algorithm (`main.tex:451`): in `O(n²)` operations, emits a list of
nonempty closed convex regions whose union equals `{ p | pointBowCountClosed Dw p ≥ b ∧
pointHourCountClosed Dw p ≥ h }`, together with a Boolean deciding whether there exists a point
meeting mixed threshold `(bMix, hMix)` (closed bowties, open hourglasses). -/
def algoGeneralThresholdM {R : Type} [Inhabited R] (Dw : List (DoubleWedgeData R))
    (b h bMix hMix : ℕ) : GeomM R (PlanarRegionData R × Bool) := do
  let (Ls, users) ← dedupWedgeLinesM Dw
  let D ← buildLineArrDCELM Ls
  let (bowArr, hourArr) ← computeFaceCountsM Dw D users
  let LsArr := Ls.toArray
  let (regs1, mix1) ← emitFacesAndEdgesM LsArr D users bowArr hourArr b h bMix hMix
  let (regs2, mix2) ← emitVerticesM Dw D users bowArr hourArr b h bMix hMix
  pure (regs1 ++ regs2, mix1 || mix2)

/-- **General `(b, h)`-threshold theorem (`main.tex:451`)**: exact correctness, nonemptiness of
every emitted convex piece, exact mixed-threshold decision, and `O(n²)` query complexity. -/
theorem thm_algoGeneralThreshold (Dw : List DoubleWedge) (b h bMix hMix : ℕ) :
    let res := (algoGeneralThresholdM (Dw.map DoubleWedge.toData) b h bMix hMix).eval
      realGeomOracle
    res.1.toSet = {p : Pt | pointBowCountClosed Dw p ≥ b ∧ pointHourCountClosed Dw p ≥ h} ∧
    (∀ P ∈ res.1, P.toSet.Nonempty) ∧
    (res.2 = true ↔ ∃ p : Pt, pointBowCountClosed Dw p ≥ bMix ∧ pointHourCountOpen Dw p ≥ hMix) ∧
    (algoGeneralThresholdM (Dw.map DoubleWedge.toData) b h bMix hMix).countQueries
      realGeomOracle ≤ 2572 * Dw.length ^ 2 + 6425 * Dw.length + 2763 := by
  obtain ⟨⟨Ls, hLs_eq, hD⟩, hqDedup⟩ := eval_dedupWedgeLinesM Dw
  set dRes := (dedupWedgeLinesM (Dw.map DoubleWedge.toData)).eval realGeomOracle
  obtain ⟨⟨faceSign, hV⟩, hqDCEL⟩ := eval_buildLineArrDCELM hD.nodup
  set D := (buildLineArrDCELM (Ls.map NonVerticalLine.toData)).eval realGeomOracle
  obtain ⟨_, _, hcnt, hqBFS⟩ := eval_computeFaceCountsM hD hV
  set cRes := (computeFaceCountsM (Dw.map DoubleWedge.toData) D dRes.2).eval realGeomOracle
  obtain ⟨e1ne, e1sound, e1cov2D, e1cov1D, e1mix, hqEmit1⟩ :=
    eval_emitFacesAndEdgesM hD hV hcnt b h bMix hMix
  set r1 := (emitFacesAndEdgesM (Ls.map NonVerticalLine.toData).toArray D dRes.2 cRes.1 cRes.2
    b h bMix hMix).eval realGeomOracle
  obtain ⟨e2ne, e2sound, e2cov0D, e2mix, hqEmit2⟩ :=
    eval_emitVerticesM hD hV hcnt b h bMix hMix
  set r2 := (emitVerticesM (Dw.map DoubleWedge.toData) D dRes.2 cRes.1 cRes.2
    b h bMix hMix).eval realGeomOracle
  have hdRes_eq : (dedupWedgeLinesM (Dw.map DoubleWedge.toData)).eval realGeomOracle =
      (Ls.map NonVerticalLine.toData, dRes.2) := Prod.ext hLs_eq rfl
  have hev : (algoGeneralThresholdM (Dw.map DoubleWedge.toData) b h bMix hMix).eval
      realGeomOracle = (r1.1 ++ r2.1, r1.2 || r2.2) := by
    simp only [algoGeneralThresholdM, eval_bind, eval_pure, hdRes_eq]; rfl
  have hqTot : (algoGeneralThresholdM (Dw.map DoubleWedge.toData) b h bMix hMix).countQueries
      realGeomOracle =
      (dedupWedgeLinesM (Dw.map DoubleWedge.toData)).countQueries realGeomOracle +
      (buildLineArrDCELM (Ls.map NonVerticalLine.toData)).countQueries realGeomOracle +
      (computeFaceCountsM (Dw.map DoubleWedge.toData) D dRes.2).countQueries realGeomOracle +
      (emitFacesAndEdgesM (Ls.map NonVerticalLine.toData).toArray D dRes.2 cRes.1 cRes.2
        b h bMix hMix).countQueries realGeomOracle +
      (emitVerticesM (Dw.map DoubleWedge.toData) D dRes.2 cRes.1 cRes.2
        b h bMix hMix).countQueries realGeomOracle := by
    simp only [algoGeneralThresholdM, countQueries_bind, countQueries_pure, add_zero, hdRes_eq]
    dsimp only [D, cRes, r1, r2]; omega
  -- Helper: trichotomy on how many lines of `Ls` contain `p`.
  have htrich : ∀ p : Pt,
      (∀ i < Ls.length, (getLine Ls i).toLine2D.eval p ≠ 0) ∨
      (∃ i < Ls.length, (getLine Ls i).toLine2D.eval p = 0 ∧
        ∀ j < Ls.length, j ≠ i → (getLine Ls j).toLine2D.eval p ≠ 0) ∨
      (∃ i₁ < Ls.length, ∃ i₂ < Ls.length, i₁ ≠ i₂ ∧
        (getLine Ls i₁).toLine2D.eval p = 0 ∧ (getLine Ls i₂).toLine2D.eval p = 0) := by
    intro p
    by_cases h0 : ∀ i < Ls.length, (getLine Ls i).toLine2D.eval p ≠ 0
    · exact Or.inl h0
    · push Not at h0
      obtain ⟨i₁, hi₁, hv1⟩ := h0
      by_cases h1 : ∀ j < Ls.length, j ≠ i₁ → (getLine Ls j).toLine2D.eval p ≠ 0
      · exact Or.inr (Or.inl ⟨i₁, hi₁, hv1, h1⟩)
      · push Not at h1
        obtain ⟨i₂, hi₂, hne, hv2⟩ := h1
        exact Or.inr (Or.inr ⟨i₁, hi₁, i₂, hi₂, hne.symm, hv1, hv2⟩)
  have happ_toSet : (r1.1 ++ r2.1).toSet = r1.1.toSet ∪ r2.1.toSet := by
    ext p; simp only [mem_planarRegionData_toSet, List.mem_append, Set.mem_union]
    constructor
    · rintro ⟨P, hP | hP, hp⟩
      · exact Or.inl ⟨P, hP, hp⟩
      · exact Or.inr ⟨P, hP, hp⟩
    · rintro (⟨P, hP, hp⟩ | ⟨P, hP, hp⟩)
      · exact ⟨P, Or.inl hP, hp⟩
      · exact ⟨P, Or.inr hP, hp⟩
  dsimp only
  rw [hev, hqTot]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext p
    rw [happ_toSet, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (hp1 | hp2)
      · exact e1sound p hp1
      · exact e2sound p hp2
    · intro hge
      rcases htrich p with h0 | ⟨i, hi, hvi, hoth⟩ | ⟨i₁, hi₁, i₂, hi₂, hne, hv1, hv2⟩
      · exact Or.inl ((e1cov2D p h0).1 hge)
      · exact Or.inl ((e1cov1D i hi p hvi hoth).1 hge)
      · exact Or.inr ((e2cov0D i₁ hi₁ i₂ hi₂ hne p hv1 hv2).1 hge)
  · intro P hP
    rcases List.mem_append.1 hP with h1 | h2
    · exact e1ne P h1
    · exact e2ne P h2
  · constructor
    · intro hm
      rcases Bool.or_eq_true_iff.1 hm with h1 | h2
      · exact e1mix h1
      · exact e2mix h2
    · rintro ⟨p, hbM, hhM⟩
      rw [Bool.or_eq_true]
      rcases htrich p with h0 | ⟨i, hi, hvi, hoth⟩ | ⟨i₁, hi₁, i₂, hi₂, hne, hv1, hv2⟩
      · exact Or.inl ((e1cov2D p h0).2 ⟨hbM, hhM⟩)
      · exact Or.inl ((e1cov1D i hi p hvi hoth).2 ⟨hbM, hhM⟩)
      · exact Or.inr ((e2cov0D i₁ hi₁ i₂ hi₂ hne p hv1 hv2).2 ⟨hbM, hhM⟩)
  · have hm_le : Ls.length ≤ 2 * Dw.length := hD.len_le
    have hm_sq : Ls.length ^ 2 ≤ 4 * Dw.length ^ 2 := by nlinarith
    have hm4_sq : (Ls.length + 4) ^ 2 ≤ 4 * Dw.length ^ 2 + 16 * Dw.length + 16 := by nlinarith
    have hm28 : 28 * (Ls.length + 3) * Dw.length ≤ 56 * Dw.length ^ 2 + 84 * Dw.length := by
      nlinarith
    have hm56 : 56 * (Ls.length + 3) * Dw.length ≤ 112 * Dw.length ^ 2 + 168 * Dw.length := by
      nlinarith
    dsimp only [dRes, D, cRes, r1, r2] at hqDedup hqDCEL hqBFS hqEmit1 hqEmit2 hqTot ⊢
    omega

/-- **Algorithm for Theorem 4.2** (`main.tex:446-448`): computes the exact intersection of an
arbitrary arrangement of `n` closed double-wedges in `O(n²)` geometric operations. -/
def algoGeneralCaseM {R : Type} [Inhabited R] (Dw : List (DoubleWedgeData R)) :
    GeomM R (PlanarRegionData R) := do
  let b := countBowtiesData Dw
  let h := countHourglassesData Dw
  let (regs, _) ← algoGeneralThresholdM Dw b h b h
  pure regs

/-- **Theorem 4.2 (`thm:algoGeneralCase`, `main.tex:446-448`)**:
given any arrangement `D` of `n` double-wedges, `algoGeneralCaseM` computes the exact intersection
`⋂ d ∈ D, d.toSet` as a list of nonempty closed convex polygonal regions in `O(n²)` geometric
operations. -/
theorem thm_algoGeneralCase (D : List DoubleWedge) :
    let out := (algoGeneralCaseM (D.map DoubleWedge.toData)).eval realGeomOracle
    out.toSet = (⋂ d ∈ D, d.toSet) ∧
    (∀ P ∈ out, P.toSet.Nonempty) ∧
    (algoGeneralCaseM (D.map DoubleWedge.toData)).countQueries realGeomOracle ≤
      2572 * D.length ^ 2 + 6425 * D.length + 2763 := by
  have hth := thm_algoGeneralThreshold D (countBowties D) (countHourglasses D)
    (countBowties D) (countHourglasses D)
  simp only [algoGeneralCaseM, countBowtiesData_map, countHourglassesData_map, eval_bind,
    eval_pure, countQueries_bind, countQueries_pure, add_zero]
  refine ⟨?_, hth.2.1, hth.2.2.2⟩
  rw [hth.1]
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  exact pointCountsClosed_ge_all_iff D p

/-! ### Part 2: Corollary 5.1 (`O(n²)` decision algorithms) -/

/-- `O(n²)` decision algorithm for closed `DoubleWedgeIntersection`. -/
def decideDoubleWedgeIntersectionM {R : Type} [Inhabited R] (Dw : List (DoubleWedgeData R)) :
    GeomM R Bool := do
  let regs ← algoGeneralCaseM Dw
  pure (!regs.isEmpty)

/-- **Corollary 5.1(a) (`cor:complexity`, `main.tex:476-478`)**: closed `DoubleWedgeIntersection`
is decided exactly in `O(n²)` geometric operations. -/
theorem cor_complexity_doubleWedge (D : List DoubleWedge) :
    ((decideDoubleWedgeIntersectionM (D.map DoubleWedge.toData)).eval realGeomOracle = true ↔
      DoubleWedgeIntersection D) ∧
    (decideDoubleWedgeIntersectionM (D.map DoubleWedge.toData)).countQueries realGeomOracle ≤
      2572 * D.length ^ 2 + 6425 * D.length + 2763 := by
  obtain ⟨hset, hne, hq⟩ := thm_algoGeneralCase D
  simp only [decideDoubleWedgeIntersectionM, eval_bind, eval_pure, countQueries_bind,
    countQueries_pure, add_zero]
  refine ⟨?_, hq⟩
  set regs := (algoGeneralCaseM (D.map DoubleWedge.toData)).eval realGeomOracle
  constructor
  · intro hne_b
    have hcons : regs ≠ [] := by intro h; simp [h] at hne_b
    obtain ⟨P, Ps, hEq⟩ := List.exists_cons_of_ne_nil hcons
    obtain ⟨p, hp⟩ := hne P (by rw [hEq]; exact List.mem_cons_self)
    have hp_reg : p ∈ regs.toSet := Set.mem_iUnion₂.2 ⟨P, by rw [hEq]; exact List.mem_cons_self, hp⟩
    rw [hset] at hp_reg
    exact ⟨p, Set.mem_iInter₂.1 hp_reg⟩
  · rintro ⟨p, hp⟩
    have hp_reg : p ∈ regs.toSet := by rw [hset]; exact Set.mem_iInter₂.2 hp
    obtain ⟨P, hP, _⟩ := Set.mem_iUnion₂.1 hp_reg
    cases hEq : regs with
    | nil => rw [hEq] at hP; cases hP
    | cons _ _ => rfl

/-- `O(n²)` decision algorithm for mixed `DoubleWedgeIntersectionMixed` (closed bowties, open
hourglasses). -/
def decideDoubleWedgeIntersectionMixedM {R : Type} [Inhabited R] (Dw : List (DoubleWedgeData R)) :
    GeomM R Bool := do
  let b := countBowtiesData Dw
  let h := countHourglassesData Dw
  let (_, mixHit) ← algoGeneralThresholdM Dw b h b h
  pure mixHit

/-- **Corollary 5.1(b) (`cor:complexity`, `main.tex:476-478`)**: mixed
`DoubleWedgeIntersectionMixed` is decided exactly in `O(n²)` geometric operations. -/
theorem cor_complexity_doubleWedgeMixed (D : List DoubleWedge) :
    ((decideDoubleWedgeIntersectionMixedM (D.map DoubleWedge.toData)).eval realGeomOracle = true ↔
      DoubleWedgeIntersectionMixed D) ∧
    (decideDoubleWedgeIntersectionMixedM (D.map DoubleWedge.toData)).countQueries realGeomOracle ≤
      2572 * D.length ^ 2 + 6425 * D.length + 2763 := by
  have hth := thm_algoGeneralThreshold D (countBowties D) (countHourglasses D)
    (countBowties D) (countHourglasses D)
  simp only [decideDoubleWedgeIntersectionMixedM, countBowtiesData_map, countHourglassesData_map,
    eval_bind, eval_pure, countQueries_bind, countQueries_pure, add_zero]
  refine ⟨?_, hth.2.2.2⟩
  rw [hth.2.2.1, doubleWedgeIntersectionMixed_iff]
  exact exists_congr fun p ↦ pointCountsMixed_ge_all_iff D p

/-! ### Part 3: Two-shear projective reduction for `StabbingAvoidingSegments` -/

/-- Horizontal shear `Φ_λ(x, y) = (x + λ * y, y)` (invertible affine bijection of determinant 1). -/
private def hShearPt (lam : ℝ) (p : Pt) : Pt := mkPt (p 0 + lam * p 1) (p 1)

private theorem hShearPt_inv (lam : ℝ) (p : Pt) : hShearPt (-lam) (hShearPt lam p) = p := by
  apply pt_ext <;> simp [hShearPt]

private theorem hShearPt_inj (lam : ℝ) : Function.Injective (hShearPt lam) := fun p q h ↦ by
  have := congrArg (hShearPt (-lam)) h; rwa [hShearPt_inv, hShearPt_inv] at this

/-- Image of a `Segment2D` under horizontal shear `Φ_λ`. -/
private def hShearSeg (lam : ℝ) (s : Segment2D) : Segment2D where
  p := hShearPt lam s.p
  q := hShearPt lam s.q
  hne := fun h ↦ s.hne (hShearPt_inj lam h)

/-- Image of a `Line2D` `a x + b y = c` under `Φ_λ`: `a u + (b - a λ) v = c`. -/
private def hShearLine (lam : ℝ) (ℓ : Line2D) : Line2D where
  a := ℓ.a
  b := ℓ.b - ℓ.a * lam
  c := ℓ.c
  nondegenerate := by
    rcases ℓ.nondegenerate with ha | hb
    · exact Or.inl ha
    · by_cases ha0 : ℓ.a = 0
      · right; simpa [ha0] using hb
      · exact Or.inl ha0

private theorem hShearLine_eval (lam : ℝ) (ℓ : Line2D) (p : Pt) :
    (hShearLine lam ℓ).eval (hShearPt lam p) = ℓ.eval p := by
  simp only [hShearLine, hShearPt, Line2D.eval_coords, mkPt_zero, mkPt_one]; ring

private theorem hShearLine_pierces_iff (lam : ℝ) (ℓ : Line2D) (s : Segment2D) :
    (hShearLine lam ℓ).Pierces (hShearSeg lam s).toClosedSet ↔ ℓ.Pierces s.toClosedSet := by
  rw [Segment2D.toClosedSet_eq_segment, Segment2D.toClosedSet_eq_segment,
    Line2D.pierces_segment_iff,
    Line2D.pierces_segment_iff]
  simp only [hShearSeg, hShearLine_eval]

private theorem hShearLine_disjoint_iff (lam : ℝ) (ℓ : Line2D) (s : Segment2D) :
    Disjoint (hShearLine lam ℓ).toSet (hShearSeg lam s).toClosedSet ↔
      Disjoint ℓ.toSet s.toClosedSet := by
  have h1 : ∀ (L : Line2D) (T : Set Pt), Disjoint L.toSet T ↔ ¬L.Pierces T := fun L T ↦ by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
      Line2D.pierces_iff_nonempty]
  rw [h1, h1, hShearLine_pierces_iff]

/-- Every non-vertical `Line2D` (`ℓ.b ≠ 0`) has the same point set as `(dualLine p).toLine2D` for
an explicit dual point `p`. -/
private theorem exists_dualPoint_of_nonVertical (ℓ : Line2D) (hb : ℓ.b ≠ 0) :
    ∃ p : Pt, (dualLine p).toLine2D.toSet = ℓ.toSet := by
  let nv : NonVerticalLine := ⟨-ℓ.a / ℓ.b, ℓ.c / ℓ.b⟩
  refine ⟨dualPoint nv, ?_⟩
  rw [dualLine_dualPoint]
  ext q
  simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
    Line2D.mem_toSet_iff, nv]
  constructor <;> intro h
  · have hmul : (-ℓ.a / ℓ.b * q 0 + -1 * q 1) * ℓ.b = -(ℓ.c / ℓ.b) * ℓ.b := congrArg (· * ℓ.b) h
    field_simp [hb] at hmul
    linarith
  · have hdiv : (-ℓ.a / ℓ.b) * q 0 + -1 * q 1 = -(ℓ.c / ℓ.b) := by
      field_simp [hb]; linarith
    exact hdiv

/-- Compute `max(acc, max_{s ∈ ss, py ≠ qy} |(qx - px) / (py - qy)|)` in `O(|ss|)`. -/
def maxSegShearSlopeM {R : Type} : List (SegmentData R) → R → GeomM R R
  | [], acc => pure acc
  | s :: rest, acc => do
    gTick
    let dy ← gSub s.py s.qy
    let z ← gConst 0
    let isHoriz ← gEq dy z
    if isHoriz then
      maxSegShearSlopeM rest acc
    else
      let dx ← gSub s.qx s.px
      let r ← gDiv dx dy
      let ar ← gAbs r
      let acc' ← gMax acc ar
      maxSegShearSlopeM rest acc'

private theorem eval_maxSegShearSlopeM :
    ∀ (ss : List Segment2D) (acc : ℝ),
      let res := (maxSegShearSlopeM (ss.map Segment2D.toData) acc).eval realGeomOracle
      acc ≤ res ∧
      (∀ s ∈ ss, s.p 1 ≠ s.q 1 → |(s.q 0 - s.p 0) / (s.p 1 - s.q 1)| ≤ res) ∧
      (maxSegShearSlopeM (ss.map Segment2D.toData) acc).countQueries realGeomOracle ≤
        10 * ss.length := by
  intro ss
  induction ss with
  | nil =>
    intro acc
    simp only [List.map_nil, maxSegShearSlopeM, eval_pure, countQueries_pure, List.length_nil]
    exact ⟨le_rfl, (fun _ h _ ↦ by cases h), le_rfl⟩
  | cons s rest ih =>
    intro acc
    simp only [List.map_cons, maxSegShearSlopeM, eval_bind, countQueries_bind, countQueries_gTick,
      eval_gSub, eval_gConst, Rat.cast_zero, countQueries_gSub, countQueries_gConst,
      countQueries_gEq, List.length_cons, Segment2D.toData_px, Segment2D.toData_py,
      Segment2D.toData_qx, Segment2D.toData_qy]
    by_cases hdy : s.p 1 - s.q 1 = 0
    · have heq : (gEq (s.p 1 - s.q 1) (0 : ℝ)).eval realGeomOracle = true :=
        (eval_gEq_eq_true _ _).2 hdy
      simp only [heq, ↓reduceIte]
      obtain ⟨h1, h2, hq⟩ := ih acc
      refine ⟨h1, fun x hx hne ↦ ?_, by omega⟩
      rcases List.mem_cons.1 hx with rfl | hm
      · exact absurd (sub_eq_zero.1 hdy) hne
      · exact h2 x hm hne
    · have hneq : (gEq (s.p 1 - s.q 1) (0 : ℝ)).eval realGeomOracle = false :=
        (eval_gEq_eq_false _ _).2 hdy
      simp only [hneq, Bool.false_eq_true, ↓reduceIte, eval_bind, countQueries_bind,
        eval_gSub, eval_gDiv, eval_gAbs, eval_gMax, countQueries_gSub, countQueries_gDiv,
        countQueries_gMax]
      set r := (s.q 0 - s.p 0) / (s.p 1 - s.q 1)
      have hqAbs := countQueries_gAbs_le r
      obtain ⟨h1, h2, hq⟩ := ih (max acc |r|)
      refine ⟨(le_max_left _ _).trans h1, fun x hx hne ↦ ?_, by omega⟩
      rcases List.mem_cons.1 hx with rfl | hm
      · exact (le_max_right acc |r|).trans h1
      · exact h2 x hm hne

/-- Apply shear `lam` and projective duality to a list of segments, producing bowties (`kd =
.bowtie`) or hourglasses (`kd = .hourglass`) in `O(|ss|)`. -/
def shearSegDualM {R : Type} (lam : R) (kd : WedgeKind) :
    List (SegmentData R) → GeomM R (List (DoubleWedgeData R))
  | [] => pure []
  | s :: rest => do
    gTick
    let t1 ← gMul lam s.py
    let px' ← gAdd s.px t1
    let t2 ← gMul lam s.qy
    let qx' ← gAdd s.qx t2
    let npy ← gNeg s.py
    let nqy ← gNeg s.qy
    let rest' ← shearSegDualM lam kd rest
    pure (⟨px', npy, qx', nqy, kd⟩ :: rest')

private theorem hShearSeg_nonVertical {lam : ℝ} {s : Segment2D}
    (hgt : s.p 1 ≠ s.q 1 → |(s.q 0 - s.p 0) / (s.p 1 - s.q 1)| < lam) :
    (hShearSeg lam s).p 0 ≠ (hShearSeg lam s).q 0 := by
  simp only [hShearSeg, hShearPt, mkPt_zero]
  intro heq
  by_cases hy : s.p 1 = s.q 1
  · apply s.hne; apply pt_ext
    · rw [hy] at heq; linarith
    · exact hy
  · have hsub : s.p 1 - s.q 1 ≠ 0 := sub_ne_zero.2 hy
    have hlam : lam = (s.q 0 - s.p 0) / (s.p 1 - s.q 1) := by
      rw [eq_div_iff hsub]; linarith
    have hlt := hgt hy
    linarith [le_abs_self ((s.q 0 - s.p 0) / (s.p 1 - s.q 1))]

private def shearSegDualObj (lam : ℝ) (kd : WedgeKind) (s : Segment2D)
    (hnv : (hShearSeg lam s).p 0 ≠ (hShearSeg lam s).q 0) : DoubleWedge :=
  match kd with
  | .bowtie => (hShearSeg lam s).dualBowtie hnv
  | .hourglass => (hShearSeg lam s).dualHourglass hnv

private theorem shearSegDualObj_toData (lam : ℝ) (kd : WedgeKind) (s : Segment2D)
    (hnv : (hShearSeg lam s).p 0 ≠ (hShearSeg lam s).q 0) :
    (shearSegDualObj lam kd s hnv).toData =
      ⟨s.p 0 + lam * s.p 1, -s.p 1, s.q 0 + lam * s.q 1, -s.q 1, kd⟩ := by
  cases h : (shearSegDualObj lam kd s hnv).toData
  have ha1 := congrArg DoubleWedgeData.a₁ h
  have hb1 := congrArg DoubleWedgeData.b₁ h
  have ha2 := congrArg DoubleWedgeData.a₂ h
  have hb2 := congrArg DoubleWedgeData.b₂ h
  have hk := congrArg DoubleWedgeData.kind h
  cases kd with
  | bowtie =>
    simp only [shearSegDualObj, DoubleWedge.toData_a₁, DoubleWedge.toData_b₁,
      DoubleWedge.toData_a₂, DoubleWedge.toData_b₂, DoubleWedge.toData_kind,
      Segment2D.dualBowtie_line₁, Segment2D.dualBowtie_line₂, Segment2D.dualBowtie_kind,
      dualLine_slope, dualLine_intercept, hShearSeg, hShearPt, mkPt_zero, mkPt_one]
      at ha1 hb1 ha2 hb2 hk
    simp only [← ha1, ← hb1, ← ha2, ← hb2, ← hk]
  | hourglass =>
    simp only [shearSegDualObj, DoubleWedge.toData_a₁, DoubleWedge.toData_b₁,
      DoubleWedge.toData_a₂, DoubleWedge.toData_b₂, DoubleWedge.toData_kind,
      Segment2D.dualHourglass_line₁, Segment2D.dualHourglass_line₂, Segment2D.dualHourglass_kind,
      dualLine_slope, dualLine_intercept, hShearSeg, hShearPt, mkPt_zero, mkPt_one]
      at ha1 hb1 ha2 hb2 hk
    simp only [← ha1, ← hb1, ← ha2, ← hb2, ← hk]

private theorem shearSegDualObj_mem_iff (lam : ℝ) (kd : WedgeKind) (s : Segment2D)
    (hnv : (hShearSeg lam s).p 0 ≠ (hShearSeg lam s).q 0) (p : Pt) :
    p ∈ (shearSegDualObj lam kd s hnv).toMixedSet ↔
      match kd with
      | .bowtie => (dualLine p).toLine2D.Pierces (hShearSeg lam s).toClosedSet
      | .hourglass => Disjoint (dualLine p).toLine2D.toSet (hShearSeg lam s).toClosedSet := by
  cases kd with
  | bowtie =>
    simp only [shearSegDualObj,
      DoubleWedge.toMixedSet_bowtie (Segment2D.dualBowtie_kind _ _)]
    exact (hShearSeg lam s).mem_dualBowtie_iff_pierces hnv p
  | hourglass =>
    simp only [shearSegDualObj,
      DoubleWedge.toMixedSet_hourglass (Segment2D.dualHourglass_kind _ _)]
    exact (hShearSeg lam s).mem_dualHourglass_open_iff_avoids hnv p

private theorem eval_shearSegDualM (lam : ℝ) (kd : WedgeKind) :
    ∀ (ss : List Segment2D),
      (∀ s ∈ ss, s.p 1 ≠ s.q 1 → |(s.q 0 - s.p 0) / (s.p 1 - s.q 1)| < lam) →
      (∃ Dw : List DoubleWedge,
        (shearSegDualM lam kd (ss.map Segment2D.toData)).eval realGeomOracle =
          Dw.map DoubleWedge.toData ∧
        Dw.length = ss.length ∧
        (∀ p : Pt, (∀ d ∈ Dw, p ∈ d.toMixedSet) ↔
          ∀ s ∈ ss, match kd with
            | .bowtie => (dualLine p).toLine2D.Pierces (hShearSeg lam s).toClosedSet
            | .hourglass => Disjoint (dualLine p).toLine2D.toSet (hShearSeg lam s).toClosedSet)) ∧
      (shearSegDualM lam kd (ss.map Segment2D.toData)).countQueries realGeomOracle ≤
        7 * ss.length := by
  intro ss
  induction ss with
  | nil =>
    intro _
    simp only [List.map_nil, shearSegDualM, eval_pure, countQueries_pure, List.length_nil]
    exact ⟨⟨[], rfl, rfl, fun _ ↦ by simp⟩, le_rfl⟩
  | cons s rest ih =>
    intro hgt
    have hgs := hgt s List.mem_cons_self
    have hnv : (hShearSeg lam s).p 0 ≠ (hShearSeg lam s).q 0 := hShearSeg_nonVertical hgs
    obtain ⟨⟨DwR, hDwR_eq, hDwR_len, hDwR_iff⟩, hqR⟩ :=
      ih fun x hx ↦ hgt x (List.mem_cons_of_mem s hx)
    simp only [List.map_cons, shearSegDualM, eval_bind, eval_pure, countQueries_bind,
      countQueries_gTick, countQueries_pure, eval_gMul, eval_gAdd, eval_gNeg,
      countQueries_gMul, countQueries_gAdd, countQueries_gNeg, Segment2D.toData_px,
      Segment2D.toData_py, Segment2D.toData_qx, Segment2D.toData_qy, List.length_cons]
    refine ⟨⟨shearSegDualObj lam kd s hnv :: DwR, ?_, by simp [hDwR_len], fun p ↦ ?_⟩, by omega⟩
    · rw [List.map_cons, shearSegDualObj_toData, hDwR_eq]
    · simp only [List.mem_cons, forall_eq_or_imp, shearSegDualObj_mem_iff, hDwR_iff]

/-- `O((|S| + |A|)²)` decision algorithm for `StabbingAvoidingSegments` via two invertible shears
and projective duality to `DoubleWedgeIntersectionMixed`. -/
def decideStabbingAvoidingSegmentsM {R : Type} [Inhabited R]
    (S A : List (SegmentData R)) : GeomM R Bool := do
  let z ← gConst 0
  let m1 ← maxSegShearSlopeM S z
  let m2 ← maxSegShearSlopeM A m1
  let one ← gConst 1
  let lam1 ← gAdd m2 one
  let lam2 ← gAdd lam1 one
  let b1 ← shearSegDualM lam1 .bowtie S
  let h1 ← shearSegDualM lam1 .hourglass A
  let hit1 ← decideDoubleWedgeIntersectionMixedM (b1 ++ h1)
  if hit1 then
    pure true
  else
    let b2 ← shearSegDualM lam2 .bowtie S
    let h2 ← shearSegDualM lam2 .hourglass A
    decideDoubleWedgeIntersectionMixedM (b2 ++ h2)

/-- **Corollary 5.1(c) (`cor:complexity`, `main.tex:476-478`)**: `StabbingAvoidingSegments` is
decided exactly in `O((|S| + |A|)²)` geometric operations. -/
theorem cor_complexity_stabbingAvoiding (S A : List Segment2D) :
    ((decideStabbingAvoidingSegmentsM (S.map Segment2D.toData) (A.map Segment2D.toData)).eval
        realGeomOracle = true ↔
      StabbingAvoidingSegments S A) ∧
    (decideStabbingAvoidingSegmentsM (S.map Segment2D.toData) (A.map Segment2D.toData)).countQueries
      realGeomOracle ≤
      5144 * (S.length + A.length) ^ 2 + 12874 * (S.length + A.length) + 5530 := by
  obtain ⟨hm1_0, hm1_S, hqM1⟩ := eval_maxSegShearSlopeM S 0
  set m1 := (maxSegShearSlopeM (S.map Segment2D.toData) 0).eval realGeomOracle
  obtain ⟨hm2_1, hm2_A, hqM2⟩ := eval_maxSegShearSlopeM A m1
  set m2 := (maxSegShearSlopeM (A.map Segment2D.toData) m1).eval realGeomOracle
  set lam1 : ℝ := m2 + 1
  set lam2 : ℝ := lam1 + 1
  have hgtS1 : ∀ s ∈ S, s.p 1 ≠ s.q 1 → |(s.q 0 - s.p 0) / (s.p 1 - s.q 1)| < lam1 :=
    fun s hs hne ↦ lt_of_le_of_lt ((hm1_S s hs hne).trans hm2_1) (by dsimp [lam1]; linarith)
  have hgtA1 : ∀ a ∈ A, a.p 1 ≠ a.q 1 → |(a.q 0 - a.p 0) / (a.p 1 - a.q 1)| < lam1 :=
    fun a ha hne ↦ lt_of_le_of_lt (hm2_A a ha hne) (by dsimp [lam1]; linarith)
  have hgtS2 : ∀ s ∈ S, s.p 1 ≠ s.q 1 → |(s.q 0 - s.p 0) / (s.p 1 - s.q 1)| < lam2 :=
    fun s hs hne ↦ (hgtS1 s hs hne).trans (by dsimp [lam2]; linarith)
  have hgtA2 : ∀ a ∈ A, a.p 1 ≠ a.q 1 → |(a.q 0 - a.p 0) / (a.p 1 - a.q 1)| < lam2 :=
    fun a ha hne ↦ (hgtA1 a ha hne).trans (by dsimp [lam2]; linarith)
  obtain ⟨⟨B1, hB1_eq, hB1_len, hB1_iff⟩, hqB1⟩ := eval_shearSegDualM lam1 .bowtie S hgtS1
  obtain ⟨⟨H1, hH1_eq, hH1_len, hH1_iff⟩, hqH1⟩ := eval_shearSegDualM lam1 .hourglass A hgtA1
  obtain ⟨⟨B2, hB2_eq, hB2_len, hB2_iff⟩, hqB2⟩ := eval_shearSegDualM lam2 .bowtie S hgtS2
  obtain ⟨⟨H2, hH2_eq, hH2_len, hH2_iff⟩, hqH2⟩ := eval_shearSegDualM lam2 .hourglass A hgtA2
  obtain ⟨hdec1, hqDec1⟩ := cor_complexity_doubleWedgeMixed (B1 ++ H1)
  obtain ⟨hdec2, hqDec2⟩ := cor_complexity_doubleWedgeMixed (B2 ++ H2)
  have hlen1 : (B1 ++ H1).length = S.length + A.length := by simp [hB1_len, hH1_len]
  have hlen2 : (B2 ++ H2).length = S.length + A.length := by simp [hB2_len, hH2_len]
  rw [hlen1] at hqDec1; rw [hlen2] at hqDec2
  -- Soundness: any mixed double-wedge solution under shear `lam` pulls back to a valid line.
  have hsound : ∀ (lam : ℝ) (B H : List DoubleWedge),
      (∀ p : Pt, (∀ d ∈ B, p ∈ d.toMixedSet) ↔
        ∀ s ∈ S, (dualLine p).toLine2D.Pierces (hShearSeg lam s).toClosedSet) →
      (∀ p : Pt, (∀ d ∈ H, p ∈ d.toMixedSet) ↔
        ∀ a ∈ A, Disjoint (dualLine p).toLine2D.toSet (hShearSeg lam a).toClosedSet) →
      DoubleWedgeIntersectionMixed (B ++ H) → StabbingAvoidingSegments S A := by
    intro lam B H hBiff hHiff ⟨p, hp⟩
    have hpB : ∀ s ∈ S, (dualLine p).toLine2D.Pierces (hShearSeg lam s).toClosedSet :=
      (hBiff p).1 fun d hd ↦ hp d (List.mem_append_left _ hd)
    have hpH : ∀ a ∈ A, Disjoint (dualLine p).toLine2D.toSet (hShearSeg lam a).toClosedSet :=
      (hHiff p).1 fun d hd ↦ hp d (List.mem_append_right _ hd)
    refine ⟨hShearLine (-lam) (dualLine p).toLine2D, fun s hs ↦ ?_, fun a ha ↦ ?_⟩
    · have h1 :=
        (hShearLine_pierces_iff (-lam) (dualLine p).toLine2D (hShearSeg lam s)).2 (hpB s hs)
      have hseg_eq : hShearSeg (-lam) (hShearSeg lam s) = s := by
        ext <;> simp [hShearSeg, hShearPt_inv]
      rwa [hseg_eq] at h1
    · have h1 := (hShearLine_disjoint_iff (-lam) (dualLine p).toLine2D (hShearSeg lam a)).2
        (hpH a ha)
      have hseg_eq : hShearSeg (-lam) (hShearSeg lam a) = a := by
        ext <;> simp [hShearSeg, hShearPt_inv]
      rwa [hseg_eq] at h1
  -- Completeness: any stabbing-avoiding line `ℓ` is non-vertical under `lam1` OR under `lam2`.
  have hcomp : StabbingAvoidingSegments S A →
      DoubleWedgeIntersectionMixed (B1 ++ H1) ∨ DoubleWedgeIntersectionMixed (B2 ++ H2) := by
    rintro ⟨ℓ, hS, hA⟩
    have hnonvert : (hShearLine lam1 ℓ).b ≠ 0 ∨ (hShearLine lam2 ℓ).b ≠ 0 := by
      by_contra hboth; push Not at hboth
      obtain ⟨h1, h2⟩ := hboth
      simp only [hShearLine, lam2] at h1 h2
      have ha0 : ℓ.a = 0 := by linarith
      have hb0 : ℓ.b = 0 := by rw [ha0] at h1; linarith
      exact ℓ.nondegenerate.elim (fun h ↦ h ha0) (fun h ↦ h hb0)
    rcases hnonvert with hnv1 | hnv2
    · left
      obtain ⟨p, hp_set⟩ := exists_dualPoint_of_nonVertical (hShearLine lam1 ℓ) hnv1
      refine ⟨p, fun d hd ↦ ?_⟩
      rcases List.mem_append.1 hd with hdB | hdH
      · refine ((hB1_iff p).2 fun s hs ↦ ?_) d hdB
        have hpierce := (hShearLine_pierces_iff lam1 ℓ s).2 (hS s hs)
        rwa [Line2D.pierces_iff_nonempty, hp_set, ← Line2D.pierces_iff_nonempty]
      · refine ((hH1_iff p).2 fun a ha ↦ ?_) d hdH
        have hdisj := (hShearLine_disjoint_iff lam1 ℓ a).2 (hA a ha)
        rwa [hp_set]
    · right
      obtain ⟨p, hp_set⟩ := exists_dualPoint_of_nonVertical (hShearLine lam2 ℓ) hnv2
      refine ⟨p, fun d hd ↦ ?_⟩
      rcases List.mem_append.1 hd with hdB | hdH
      · refine ((hB2_iff p).2 fun s hs ↦ ?_) d hdB
        have hpierce := (hShearLine_pierces_iff lam2 ℓ s).2 (hS s hs)
        rwa [Line2D.pierces_iff_nonempty, hp_set, ← Line2D.pierces_iff_nonempty]
      · refine ((hH2_iff p).2 fun a ha ↦ ?_) d hdH
        have hdisj := (hShearLine_disjoint_iff lam2 ℓ a).2 (hA a ha)
        rwa [hp_set]
  have h1_map : (B1.map DoubleWedge.toData ++ H1.map DoubleWedge.toData) =
      (B1 ++ H1).map DoubleWedge.toData := by simp
  have h2_map : (B2.map DoubleWedge.toData ++ H2.map DoubleWedge.toData) =
      (B2 ++ H2).map DoubleWedge.toData := by simp
  simp only [decideStabbingAvoidingSegmentsM, eval_bind, countQueries_bind, eval_gConst,
    eval_gAdd, Rat.cast_zero, Rat.cast_one, countQueries_gConst, countQueries_gAdd]
  change ((if (decideDoubleWedgeIntersectionMixedM
        ((shearSegDualM lam1 .bowtie (S.map Segment2D.toData)).eval realGeomOracle ++
         (shearSegDualM lam1 .hourglass (A.map Segment2D.toData)).eval realGeomOracle)).eval
        realGeomOracle = true then
      pure true
    else do
      let b2 ← shearSegDualM lam2 .bowtie (S.map Segment2D.toData)
      let h2 ← shearSegDualM lam2 .hourglass (A.map Segment2D.toData)
      decideDoubleWedgeIntersectionMixedM (b2 ++ h2)).eval realGeomOracle = true ↔
      StabbingAvoidingSegments S A) ∧ _
  rw [hB1_eq, hH1_eq, h1_map]
  by_cases hhit1 : (decideDoubleWedgeIntersectionMixedM ((B1 ++ H1).map DoubleWedge.toData)).eval
      realGeomOracle = true
  · simp only [hhit1, ↓reduceIte, eval_pure, countQueries_pure]
    refine ⟨⟨fun _ ↦ hsound lam1 B1 H1 hB1_iff hH1_iff (hdec1.1 hhit1), fun _ ↦ trivial⟩, ?_⟩
    change 1 + ((maxSegShearSlopeM (S.map Segment2D.toData) 0).countQueries realGeomOracle +
      ((maxSegShearSlopeM (A.map Segment2D.toData) m1).countQueries realGeomOracle +
        (1 + (1 + (1 + ((shearSegDualM lam1 .bowtie (S.map Segment2D.toData)).countQueries
            realGeomOracle +
          ((shearSegDualM lam1 .hourglass (A.map Segment2D.toData)).countQueries realGeomOracle +
            ((decideDoubleWedgeIntersectionMixedM
              ((B1 ++ H1).map DoubleWedge.toData)).countQueries realGeomOracle + 0)))))))) ≤ _
    omega
  · have hhit1f : (decideDoubleWedgeIntersectionMixedM ((B1 ++ H1).map DoubleWedge.toData)).eval
        realGeomOracle = false := Bool.eq_false_iff.2 hhit1
    simp only [hhit1f, Bool.false_eq_true, ↓reduceIte, eval_bind, countQueries_bind]
    have hstep2 : (decideDoubleWedgeIntersectionMixedM
        ((shearSegDualM lam2 .bowtie (S.map Segment2D.toData)).eval realGeomOracle ++
         (shearSegDualM lam2 .hourglass (A.map Segment2D.toData)).eval realGeomOracle)) =
        decideDoubleWedgeIntersectionMixedM ((B2 ++ H2).map DoubleWedge.toData) := by
      rw [hB2_eq, hH2_eq, h2_map]
    refine ⟨?_, ?_⟩
    · rw [hstep2, hdec2]
      exact ⟨hsound lam2 B2 H2 hB2_iff hH2_iff,
        fun hSA ↦ (hcomp hSA).elim (fun h1 ↦ absurd (hdec1.2 h1) hhit1) id⟩
    · change 1 + ((maxSegShearSlopeM (S.map Segment2D.toData) 0).countQueries realGeomOracle +
        ((maxSegShearSlopeM (A.map Segment2D.toData) m1).countQueries realGeomOracle +
          (1 + (1 + (1 + ((shearSegDualM lam1 .bowtie (S.map Segment2D.toData)).countQueries
              realGeomOracle +
            ((shearSegDualM lam1 .hourglass (A.map Segment2D.toData)).countQueries realGeomOracle +
              ((decideDoubleWedgeIntersectionMixedM
                  ((B1 ++ H1).map DoubleWedge.toData)).countQueries realGeomOracle +
                ((shearSegDualM lam2 .bowtie (S.map Segment2D.toData)).countQueries realGeomOracle +
                  ((shearSegDualM lam2 .hourglass (A.map Segment2D.toData)).countQueries
                      realGeomOracle +
                    (decideDoubleWedgeIntersectionMixedM
                      ((shearSegDualM lam2 .bowtie (S.map Segment2D.toData)).eval realGeomOracle ++
                       (shearSegDualM lam2 .hourglass (A.map Segment2D.toData)).eval
                         realGeomOracle)).countQueries realGeomOracle)))))))))) ≤ _
      rw [hstep2]; omega

/-- **Corollary 5.1 (`cor:complexity`, `main.tex:476-478`)**, combined statement:
there exist `O(n²)`-time algorithms for both `DoubleWedgeIntersection` (closed and mixed) and
`StabbingAvoidingSegments`. -/
theorem cor_complexity :
    (∀ D : List DoubleWedge,
      ((decideDoubleWedgeIntersectionM (D.map DoubleWedge.toData)).eval realGeomOracle = true ↔
        DoubleWedgeIntersection D) ∧
      (decideDoubleWedgeIntersectionM (D.map DoubleWedge.toData)).countQueries realGeomOracle ≤
        2572 * D.length ^ 2 + 6425 * D.length + 2763) ∧
    (∀ D : List DoubleWedge,
      ((decideDoubleWedgeIntersectionMixedM (D.map DoubleWedge.toData)).eval
          realGeomOracle = true ↔
        DoubleWedgeIntersectionMixed D) ∧
      (decideDoubleWedgeIntersectionMixedM (D.map DoubleWedge.toData)).countQueries
          realGeomOracle ≤
        2572 * D.length ^ 2 + 6425 * D.length + 2763) ∧
    (∀ S A : List Segment2D,
      ((decideStabbingAvoidingSegmentsM (S.map Segment2D.toData) (A.map Segment2D.toData)).eval
          realGeomOracle = true ↔
        StabbingAvoidingSegments S A) ∧
      (decideStabbingAvoidingSegmentsM (S.map Segment2D.toData)
          (A.map Segment2D.toData)).countQueries realGeomOracle ≤
        5144 * (S.length + A.length) ^ 2 + 12874 * (S.length + A.length) + 5530) :=
  ⟨cor_complexity_doubleWedge, cor_complexity_doubleWedgeMixed, cor_complexity_stabbingAvoiding⟩

end Papers.arxiv_2604_23330

end
