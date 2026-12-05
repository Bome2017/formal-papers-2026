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


public import Papers.arxiv_2604_23330.Defs
public import Papers.arxiv_2604_23330.AlgoGeneralRegion

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric Correctness of Section 5 3SUM-Hardness Reductions (`ThreeSumGeom`)

Proves the pure mathematical equivalences underlying Section 5 (`main.tex:482-584`):

* **Integer 3SUM → GeomBase** (`geomBase_threeSumToGeomBase_iff`, Theorem 5.3): maps
  `a ∈ A` to `(2a + 2M, 0), (2M - a, 1), (2a + 2M, 2)` with `M = 1 + max |a|`.
* **GeomBase → Stabbing and Avoiding Segments** (`stabAvoid_iff_geomBase`, Theorem 5.4) with
  a single stabbing segment `s* = [(1/4, 1/2), (X + 3/4, 1/2)]` and `≤ n + 5` avoiding segments
  using gap radius `ε = 1/4` (and open-interior variant `stabAvoidOpen_iff_geomBase` for
  `ε = 1/8`).
* **Shear + Projective Duality → Double-Wedge Intersection** (`doubleWedgeMixed_iff_geomBase` and
  `doubleWedgeClosed_iff_geomBase`, Corollary 5.5 + single-bowtie remark `main.tex:582-583`):
  both mixed and closed `DoubleWedgeIntersection` with exactly 1 bowtie and `≤ n + 5` hourglasses.
* **Subquadratic asymptotic composition lemma** (`subquad_compose_bound`).
-/

public section

namespace Papers.arxiv_2604_23330

/-! ### Part 1: Integer 3SUM → GeomBase (`main.tex:508-510`) -/

/-- Maximum absolute value of an integer list `A`. -/
@[expose] def threeSumMaxAbs (A : List ℤ) : ℕ :=
  A.foldr (fun a acc ↦ max a.natAbs acc) 0

private theorem natAbs_le_threeSumMaxAbs : ∀ (A : List ℤ) (a : ℤ),
    a ∈ A → a.natAbs ≤ threeSumMaxAbs A
  | [], _, h => by cases h
  | x :: xs, a, h => by
    simp only [threeSumMaxAbs, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | hm
    · exact le_max_left _ _
    · exact (natAbs_le_threeSumMaxAbs xs a hm).trans (le_max_right _ _)

/-- Positive shift `M = 1 + max_{a ∈ A} |a|`. -/
@[expose] def threeSumShift (A : List ℤ) : ℕ := 1 + threeSumMaxAbs A

@[simp] theorem threeSumMaxAbs_nil : threeSumMaxAbs [] = 0 := rfl
@[simp] theorem threeSumMaxAbs_cons (a : ℤ) (xs : List ℤ) :
    threeSumMaxAbs (a :: xs) = max a.natAbs (threeSumMaxAbs xs) := rfl
theorem threeSumShift_eq (A : List ℤ) : threeSumShift A = 1 + threeSumMaxAbs A := rfl

/-- Gajentaan–Overmars linear reduction `ThreeSumInt → GeomBase`: each `a ∈ A` generates three
grid points `(2a + 2M, 0), (2M - a, 1), (2a + 2M, 2)` in `ℕ × Fin 3`. -/
@[expose] def threeSumToGeomBase (A : List ℤ) : List (ℕ × Fin 3) :=
  let M : ℤ := (threeSumShift A : ℤ)
  A.flatMap fun a ↦
    [((2 * a + 2 * M).toNat, 0), ((2 * M - a).toNat, 1), ((2 * a + 2 * M).toNat, 2)]

theorem threeSumToGeomBase_length (A : List ℤ) :
    (threeSumToGeomBase A).length = 3 * A.length := by
  simp only [threeSumToGeomBase, List.length_flatMap]
  have hmap : ∀ L : List ℤ, (L.map fun _ ↦ 3).sum = 3 * L.length := by
    intro L; induction L with
    | nil => simp
    | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  simpa using hmap A

/-- Exact equivalence for the Gajentaan–Overmars reduction `ThreeSumInt → GeomBase`. -/
theorem geomBase_threeSumToGeomBase_iff (A : List ℤ) :
    GeomBase (threeSumToGeomBase A) ↔ ThreeSumInt A := by
  rw [geomBase_iff_arith]
  set M : ℤ := (threeSumShift A : ℤ)
  have hM_pos : 0 < M := by simp only [M, threeSumShift]; omega
  have hbd : ∀ a ∈ A, -M < a ∧ a < M := by
    intro a ha
    have h1 := natAbs_le_threeSumMaxAbs A a ha
    have hM : M = 1 + (threeSumMaxAbs A : ℤ) := by
      simp [M, threeSumShift]
    have h2 : |a| ≤ (threeSumMaxAbs A : ℤ) := by
      have : (a.natAbs : ℤ) = |a| := Int.natCast_natAbs a
      omega
    exact ⟨by linarith [(abs_le.1 h2).1], by linarith [(abs_le.1 h2).2]⟩
  constructor
  · rintro ⟨x0, x1, x2, h0, h1, h2, hsum⟩
    simp only [threeSumToGeomBase, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      at h0 h1 h2
    obtain ⟨a, ha, ha_eq⟩ := h0
    obtain ⟨b, hb, hb_eq⟩ := h1
    obtain ⟨c, hc, hc_eq⟩ := h2
    have hx0 : x0 = (2 * a + 2 * M).toNat := by
      rcases ha_eq with h | h | h
      · exact (Prod.mk.inj h).1
      · exact absurd (Prod.mk.inj h).2 (by decide)
      · exact absurd (Prod.mk.inj h).2 (by decide)
    have hx1 : x1 = (2 * M - b).toNat := by
      rcases hb_eq with h | h | h
      · exact absurd (Prod.mk.inj h).2 (by decide)
      · exact (Prod.mk.inj h).1
      · exact absurd (Prod.mk.inj h).2 (by decide)
    have hx2 : x2 = (2 * c + 2 * M).toNat := by
      rcases hc_eq with h | h | h
      · exact absurd (Prod.mk.inj h).2 (by decide)
      · exact absurd (Prod.mk.inj h).2 (by decide)
      · exact (Prod.mk.inj h).1
    have ha_nn : 0 ≤ 2 * a + 2 * M := by linarith [(hbd a ha).1]
    have hb_nn : 0 ≤ 2 * M - b := by linarith [(hbd b hb).2]
    have hc_nn : 0 ≤ 2 * c + 2 * M := by linarith [(hbd c hc).1]
    have hz : (x0 : ℤ) + (x2 : ℤ) = 2 * (x1 : ℤ) := by exact_mod_cast hsum
    rw [hx0, hx1, hx2, Int.toNat_of_nonneg ha_nn, Int.toNat_of_nonneg hb_nn,
      Int.toNat_of_nonneg hc_nn] at hz
    exact ⟨a, ha, b, hb, c, hc, by linarith⟩
  · rintro ⟨a, ha, b, hb, c, hc, habc⟩
    have ha_nn : 0 ≤ 2 * a + 2 * M := by linarith [(hbd a ha).1]
    have hb_nn : 0 ≤ 2 * M - b := by linarith [(hbd b hb).2]
    have hc_nn : 0 ≤ 2 * c + 2 * M := by linarith [(hbd c hc).1]
    refine ⟨(2 * a + 2 * M).toNat, (2 * M - b).toNat, (2 * c + 2 * M).toNat, ?_, ?_, ?_, ?_⟩
    · simp only [threeSumToGeomBase, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨a, ha, Or.inl rfl⟩
    · simp only [threeSumToGeomBase, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨b, hb, Or.inr (Or.inl rfl)⟩
    · simp only [threeSumToGeomBase, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨c, hc, Or.inr (Or.inr rfl)⟩
    · zify; rw [Int.toNat_of_nonneg ha_nn, Int.toNat_of_nonneg hb_nn, Int.toNat_of_nonneg hc_nn]
      linarith

/-! ### Part 2: GeomBase → Stabbing and Avoiding Segments (`main.tex:513-573`) -/

/-- Valid deduplicated, strictly sorted, `+1`-shifted rows for a `GeomBase` instance `U`. -/
structure ValidGeomRows (U : List (ℕ × Fin 3)) (X : ℕ) (R₀ R₁ R₂ : List ℕ) : Prop where
  X_ge_one : 1 ≤ X
  sorted₀ : R₀.Pairwise (· < ·)
  sorted₁ : R₁.Pairwise (· < ·)
  sorted₂ : R₂.Pairwise (· < ·)
  mem₀ : ∀ x, x ∈ R₀ ↔ ∃ a, (a, 0) ∈ U ∧ x = a + 1
  mem₁ : ∀ x, x ∈ R₁ ↔ ∃ b, (b, 1) ∈ U ∧ x = b + 1
  mem₂ : ∀ x, x ∈ R₂ ↔ ∃ c, (c, 2) ∈ U ∧ x = c + 1
  bd₀ : ∀ x ∈ R₀, 1 ≤ x ∧ x ≤ X
  bd₁ : ∀ x ∈ R₁, 1 ≤ x ∧ x ≤ X
  bd₂ : ∀ x ∈ R₂, 1 ≤ x ∧ x ≤ X
  len_le : R₀.length + R₁.length + R₂.length ≤ U.length

/-- Helper to build a horizontal segment `[(x₁, y), (x₂, y)]` with `x₁ < x₂`. -/
@[expose] def mkHorizSeg (x₁ x₂ y : ℝ) (hlt : x₁ < x₂) : Segment2D where
  p := mkPt x₁ y
  q := mkPt x₂ y
  hne := fun h ↦ hlt.ne (mkPt_inj.1 h).1

@[simp] theorem mkHorizSeg_p (x₁ x₂ y : ℝ) (hlt : x₁ < x₂) :
    (mkHorizSeg x₁ x₂ y hlt).p = mkPt x₁ y := rfl
@[simp] theorem mkHorizSeg_q (x₁ x₂ y : ℝ) (hlt : x₁ < x₂) :
    (mkHorizSeg x₁ x₂ y hlt).q = mkPt x₂ y := rfl

/-- The single stabbing segment `s* = [(1/4, 1/2), (X + 3/4, 1/2)]`. -/
@[expose] noncomputable def geomBaseStabSeg (X : ℕ) : Segment2D :=
  mkHorizSeg (1 / 4) ((X : ℝ) + 3 / 4) (1 / 2) (by linarith [Nat.cast_nonneg (α := ℝ) X])

@[simp] theorem geomBaseStabSeg_p (X : ℕ) : (geomBaseStabSeg X).p = mkPt (1 / 4) (1 / 2) := rfl
@[simp] theorem geomBaseStabSeg_q (X : ℕ) :
    (geomBaseStabSeg X).q = mkPt ((X : ℝ) + 3 / 4) (1 / 2) := rfl

/-- Left vertical wall `[(0, 0), (0, 2)]` of the rectangle `R`. -/
@[expose] def geomBaseLeftWall : Segment2D where
  p := mkPt 0 0
  q := mkPt 0 2
  hne := by intro h; simp [mkPt_inj] at h

@[simp] theorem geomBaseLeftWall_p : geomBaseLeftWall.p = mkPt 0 0 := rfl
@[simp] theorem geomBaseLeftWall_q : geomBaseLeftWall.q = mkPt 0 2 := rfl

/-- Right vertical wall `[(X + 1, 0), (X + 1, 2)]` of the rectangle `R`. -/
@[expose] def geomBaseRightWall (X : ℕ) : Segment2D where
  p := mkPt ((X : ℝ) + 1) 0
  q := mkPt ((X : ℝ) + 1) 2
  hne := by intro h; simp [mkPt_inj] at h

@[simp] theorem geomBaseRightWall_p (X : ℕ) :
    (geomBaseRightWall X).p = mkPt ((X : ℝ) + 1) 0 := rfl
@[simp] theorem geomBaseRightWall_q (X : ℕ) :
    (geomBaseRightWall X).q = mkPt ((X : ℝ) + 1) 2 := rfl

/-- Avoiding segments between consecutive sorted integer points `prev :: rest` on row `y`,
ending at `(X + 2, y)`. -/
@[expose] def rowGapSegs (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (X : ℕ) (y : ℝ) :
    (prev : ℕ) → (rest : List ℕ) →
    (prev :: rest).Pairwise (· < ·) → (∀ x ∈ prev :: rest, x ≤ X) → List Segment2D
  | prev, [], _, hB =>
      [mkHorizSeg ((prev : ℝ) + ε) ((X : ℝ) + 2) y (by
        have h1 : (prev : ℝ) ≤ (X : ℝ) := Nat.cast_le.2 (hB prev List.mem_cons_self)
        linarith)]
  | prev, nxt :: tail, hpw, hB =>
      have hlt : prev < nxt := (List.pairwise_cons.1 hpw).1 nxt List.mem_cons_self
      have hltR : (prev : ℝ) + 1 ≤ (nxt : ℝ) := by exact_mod_cast hlt
      mkHorizSeg ((prev : ℝ) + ε) ((nxt : ℝ) - ε) y (by linarith) ::
        rowGapSegs ε hε0 hε4 X y nxt tail (List.pairwise_cons.1 hpw).2
          (fun x hx ↦ hB x (List.mem_cons_of_mem prev hx))

/-- All avoiding segments on horizontal row `y` for a strictly sorted integer list `R` in `[1, X]`,
with outer endpoints extended to `-1` and `X + 2` so that no line escapes via rectangle corners. -/
@[expose] def rowAvoidSegs (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (X : ℕ) (y : ℝ) :
    (R : List ℕ) → R.Pairwise (· < ·) → (∀ x ∈ R, 1 ≤ x ∧ x ≤ X) → List Segment2D
  | [], _, _ => [mkHorizSeg (-1) ((X : ℝ) + 2) y (by linarith [Nat.cast_nonneg (α := ℝ) X])]
  | x₀ :: rest, hpw, hB =>
      have hx0 : (1 : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast (hB x₀ List.mem_cons_self).1
      mkHorizSeg (-1) ((x₀ : ℝ) - ε) y (by linarith) ::
        rowGapSegs ε hε0 hε4 X y x₀ rest hpw (fun x hx ↦ (hB x hx).2)

private theorem rowGapSegs_length (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (X : ℕ) (y : ℝ) :
    ∀ (prev : ℕ) (rest : List ℕ) (hpw : (prev :: rest).Pairwise (· < ·))
      (hB : ∀ x ∈ prev :: rest, x ≤ X),
      (rowGapSegs ε hε0 hε4 X y prev rest hpw hB).length = rest.length + 1
  | _, [], _, _ => rfl
  | prev, nxt :: tail, hpw, hB => by
    simp only [rowGapSegs, List.length_cons]
    rw [rowGapSegs_length ε hε0 hε4 X y nxt tail]

theorem rowAvoidSegs_length (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (X : ℕ) (y : ℝ)
    (R : List ℕ) (hpw : R.Pairwise (· < ·)) (hB : ∀ x ∈ R, 1 ≤ x ∧ x ≤ X) :
    (rowAvoidSegs ε hε0 hε4 X y R hpw hB).length = R.length + 1 := by
  cases R with
  | nil => rfl
  | cons x₀ rest => simp [rowAvoidSegs, rowGapSegs_length]

/-- Full avoiding-segment list for a `GeomBase` instance given valid rows `R₀, R₁, R₂`. -/
@[expose] def geomBaseAvoidSegs (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) {U : List (ℕ × Fin 3)}
    {X : ℕ} {R₀ R₁ R₂ : List ℕ} (hR : ValidGeomRows U X R₀ R₁ R₂) : List Segment2D :=
  [geomBaseLeftWall, geomBaseRightWall X] ++
    rowAvoidSegs ε hε0 hε4 X 0 R₀ hR.sorted₀ hR.bd₀ ++
    rowAvoidSegs ε hε0 hε4 X 1 R₁ hR.sorted₁ hR.bd₁ ++
    rowAvoidSegs ε hε0 hε4 X 2 R₂ hR.sorted₂ hR.bd₂

theorem geomBaseAvoidSegs_eq (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) {U : List (ℕ × Fin 3)}
    {X : ℕ} {R₀ R₁ R₂ : List ℕ} (hR : ValidGeomRows U X R₀ R₁ R₂) :
    geomBaseAvoidSegs ε hε0 hε4 hR =
      [geomBaseLeftWall, geomBaseRightWall X] ++
        rowAvoidSegs ε hε0 hε4 X 0 R₀ hR.sorted₀ hR.bd₀ ++
        rowAvoidSegs ε hε0 hε4 X 1 R₁ hR.sorted₁ hR.bd₁ ++
        rowAvoidSegs ε hε0 hε4 X 2 R₂ hR.sorted₂ hR.bd₂ := rfl

theorem rowGapSegs_nil (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (X : ℕ) (y : ℝ)
    (prev : ℕ) (hpw : [prev].Pairwise (· < ·)) (hB : ∀ x ∈ [prev], x ≤ X) :
    rowGapSegs ε hε0 hε4 X y prev [] hpw hB =
      [mkHorizSeg ((prev : ℝ) + ε) ((X : ℝ) + 2) y (by
        have h1 : (prev : ℝ) ≤ (X : ℝ) := Nat.cast_le.2 (hB prev List.mem_cons_self)
        linarith)] := rfl

theorem rowGapSegs_cons (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (X : ℕ) (y : ℝ)
    (prev nxt : ℕ) (tail : List ℕ) (hpw : (prev :: nxt :: tail).Pairwise (· < ·))
    (hB : ∀ x ∈ prev :: nxt :: tail, x ≤ X) :
    rowGapSegs ε hε0 hε4 X y prev (nxt :: tail) hpw hB =
      mkHorizSeg ((prev : ℝ) + ε) ((nxt : ℝ) - ε) y (by
        have hlt : prev < nxt := (List.pairwise_cons.1 hpw).1 nxt List.mem_cons_self
        have hltR : (prev : ℝ) + 1 ≤ (nxt : ℝ) := by exact_mod_cast hlt
        linarith) ::
        rowGapSegs ε hε0 hε4 X y nxt tail (List.pairwise_cons.1 hpw).2
          (fun x hx ↦ hB x (List.mem_cons_of_mem prev hx)) := rfl

theorem rowAvoidSegs_nil (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (X : ℕ) (y : ℝ)
    (hpw : ([] : List ℕ).Pairwise (· < ·)) (hB : ∀ x ∈ ([] : List ℕ), 1 ≤ x ∧ x ≤ X) :
    rowAvoidSegs ε hε0 hε4 X y [] hpw hB =
      [mkHorizSeg (-1) ((X : ℝ) + 2) y (by linarith [Nat.cast_nonneg (α := ℝ) X])] := rfl

theorem rowAvoidSegs_cons (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (X : ℕ) (y : ℝ)
    (x₀ : ℕ) (rest : List ℕ) (hpw : (x₀ :: rest).Pairwise (· < ·))
    (hB : ∀ x ∈ x₀ :: rest, 1 ≤ x ∧ x ≤ X) :
    rowAvoidSegs ε hε0 hε4 X y (x₀ :: rest) hpw hB =
      mkHorizSeg (-1) ((x₀ : ℝ) - ε) y (by
        have hx0 : (1 : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast (hB x₀ List.mem_cons_self).1
        linarith) ::
        rowGapSegs ε hε0 hε4 X y x₀ rest hpw (fun x hx ↦ (hB x hx).2) := rfl

theorem geomBaseAvoidSegs_length (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) {U : List (ℕ × Fin 3)}
    {X : ℕ} {R₀ R₁ R₂ : List ℕ} (hR : ValidGeomRows U X R₀ R₁ R₂) :
    (geomBaseAvoidSegs ε hε0 hε4 hR).length = R₀.length + R₁.length + R₂.length + 5 := by
  simp only [geomBaseAvoidSegs, List.length_append, List.length_cons, List.length_nil,
    rowAvoidSegs_length]
  omega

private theorem mem_mkHorizSeg_closed_iff {x₁ x₂ y : ℝ} (hlt : x₁ < x₂) (p : Pt) :
    p ∈ (mkHorizSeg x₁ x₂ y hlt).toClosedSet ↔ x₁ ≤ p 0 ∧ p 0 ≤ x₂ ∧ p 1 = y := by
  simp only [Segment2D.toClosedSet_eq_segment, mkHorizSeg, segment, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]
    have ha' : a = 1 - b := by linarith
    rw [ha']
    exact ⟨by nlinarith, by nlinarith, by ring⟩
  · rintro ⟨h1, h2, hy⟩
    set t := (p 0 - x₁) / (x₂ - x₁)
    have hne : x₂ - x₁ ≠ 0 := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    apply pt_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, t]
      field_simp [hne]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one, hy]; ring

private theorem mem_mkHorizSeg_open_iff {x₁ x₂ y : ℝ} (hlt : x₁ < x₂) (p : Pt) :
    p ∈ (mkHorizSeg x₁ x₂ y hlt).toOpenSet ↔ x₁ < p 0 ∧ p 0 < x₂ ∧ p 1 = y := by
  simp only [Segment2D.toOpenSet_eq_openSegment, mkHorizSeg, openSegment, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]
    have ha' : a = 1 - b := by linarith
    rw [ha']
    exact ⟨by nlinarith, by nlinarith, by ring⟩
  · rintro ⟨h1, h2, hy⟩
    set t := (p 0 - x₁) / (x₂ - x₁)
    have hne : x₂ - x₁ ≠ 0 := by linarith
    have ht0 : 0 < t := div_pos (by linarith) (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).2 (by linarith)
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    apply pt_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, t]
      field_simp [hne]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one, hy]; ring

private theorem mem_vertWall_closed_iff {x₀ : ℝ} {s : Segment2D}
    (hp : s.p = mkPt x₀ 0) (hq : s.q = mkPt x₀ 2) (p : Pt) :
    p ∈ s.toClosedSet ↔ p 0 = x₀ ∧ 0 ≤ p 1 ∧ p 1 ≤ 2 := by
  simp only [Segment2D.toClosedSet_eq_segment, hp, hq, segment, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]
    have ha' : a = 1 - b := by linarith
    rw [ha']
    exact ⟨by ring, by linarith, by linarith⟩
  · rintro ⟨hx, h0, h2⟩
    refine ⟨1 - p 1 / 2, p 1 / 2, by linarith, by linarith, by ring, ?_⟩
    apply pt_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one,
      hx] <;> ring

private theorem mem_vertWall_open_iff {x₀ : ℝ} {s : Segment2D}
    (hp : s.p = mkPt x₀ 0) (hq : s.q = mkPt x₀ 2) (p : Pt) :
    p ∈ s.toOpenSet ↔ p 0 = x₀ ∧ 0 < p 1 ∧ p 1 < 2 := by
  simp only [Segment2D.toOpenSet_eq_openSegment, hp, hq, openSegment, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]
    have ha' : a = 1 - b := by linarith
    rw [ha']
    exact ⟨by ring, by linarith, by linarith⟩
  · rintro ⟨hx, h0, h2⟩
    refine ⟨1 - p 1 / 2, p 1 / 2, by linarith, by linarith, by ring, ?_⟩
    apply pt_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one,
      hx] <;> ring

private theorem rowGapSegs_point_props (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (X : ℕ) (y : ℝ) :
    ∀ (prev : ℕ) (rest : List ℕ) (hpw : (prev :: rest).Pairwise (· < ·))
      (hB : ∀ x ∈ prev :: rest, x ≤ X),
      (∀ s ∈ rowGapSegs ε hε0 hε4 X y prev rest hpw hB,
        s.p 1 = y ∧ s.q 1 = y ∧ (prev : ℝ) + ε ≤ s.p 0 ∧ s.p 0 < s.q 0 ∧
        ∀ x ∈ prev :: rest, (x : ℝ) ≤ s.p 0 - ε ∨ s.q 0 + ε ≤ (x : ℝ)) ∧
      (∀ t : ℝ, (prev : ℝ) + ε < t → t ≤ (X : ℝ) + 1 →
        (∃ x ∈ rest, |t - (x : ℝ)| ≤ ε) ∨
        ∃ s ∈ rowGapSegs ε hε0 hε4 X y prev rest hpw hB, mkPt t y ∈ s.toOpenSet) ∧
      (∀ t : ℝ, (prev : ℝ) + ε ≤ t → t ≤ (X : ℝ) + 1 →
        (∃ x ∈ rest, |t - (x : ℝ)| < ε) ∨
        ∃ s ∈ rowGapSegs ε hε0 hε4 X y prev rest hpw hB, mkPt t y ∈ s.toClosedSet) := by
  intro prev rest
  induction rest generalizing prev with
  | nil =>
    intro hpw hB
    refine ⟨fun s hs ↦ ?_, fun t ht1 ht2 ↦ ?_, fun t ht1 ht2 ↦ ?_⟩
    · simp only [rowGapSegs, List.mem_singleton] at hs; subst hs
      have h1 : (prev : ℝ) ≤ (X : ℝ) := Nat.cast_le.2 (hB prev List.mem_cons_self)
      refine ⟨by simp [mkHorizSeg], by simp [mkHorizSeg], by simp [mkHorizSeg],
        by simp [mkHorizSeg]; linarith, fun x hx ↦ ?_⟩
      simp only [List.mem_singleton] at hx; subst hx
      left; simp [mkHorizSeg]
    · right; refine ⟨_, List.mem_cons_self, (mem_mkHorizSeg_open_iff _ _).2 ?_⟩
      simp only [mkPt_zero, mkPt_one, and_true]; exact ⟨ht1, by linarith⟩
    · right; refine ⟨_, List.mem_cons_self, (mem_mkHorizSeg_closed_iff _ _).2 ?_⟩
      simp only [mkPt_zero, mkPt_one, and_true]; exact ⟨ht1, by linarith⟩
  | cons nxt tail ih =>
    intro hpw hB
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.1 hpw
    have hpn : prev < nxt := hhead nxt List.mem_cons_self
    have hpnR : (prev : ℝ) + 1 ≤ (nxt : ℝ) := by exact_mod_cast hpn
    obtain ⟨h1, h2, h3⟩ := ih nxt htail (fun x hx ↦ hB x (List.mem_cons_of_mem prev hx))
    refine ⟨fun s hs ↦ ?_, fun t ht1 ht2 ↦ ?_, fun t ht1 ht2 ↦ ?_⟩
    · rcases List.mem_cons.1 hs with rfl | hm
      · refine ⟨by simp [mkHorizSeg], by simp [mkHorizSeg], by simp [mkHorizSeg],
          by simp [mkHorizSeg]; linarith, fun x hx ↦ ?_⟩
        rcases List.mem_cons.1 hx with rfl | hxm
        · left; simp [mkHorizSeg]
        · right; simp only [mkHorizSeg, mkPt_zero]
          rcases List.mem_cons.1 hxm with rfl | hxt
          · linarith
          · have : nxt < x := (List.pairwise_cons.1 htail).1 x hxt
            have : (nxt : ℝ) ≤ (x : ℝ) := by exact_mod_cast this.le
            linarith
      · obtain ⟨hy1, hy2, hge, hlt, hfor⟩ := h1 s hm
        refine ⟨hy1, hy2, by linarith, hlt, fun x hx ↦ ?_⟩
        rcases List.mem_cons.1 hx with rfl | hxm
        · left; linarith
        · exact hfor x hxm
    · by_cases hlt1 : t < (nxt : ℝ) - ε
      · right; refine ⟨_, List.mem_cons_self, (mem_mkHorizSeg_open_iff _ _).2 ?_⟩
        simp only [mkPt_zero, mkPt_one, and_true]; exact ⟨ht1, hlt1⟩
      · by_cases hle2 : t ≤ (nxt : ℝ) + ε
        · left; refine ⟨nxt, List.mem_cons_self, abs_le.2 ⟨by linarith, by linarith⟩⟩
        · rcases h2 t (not_le.1 hle2) ht2 with ⟨x, hx, hax⟩ | ⟨s, hs, hms⟩
          · exact Or.inl ⟨x, List.mem_cons_of_mem nxt hx, hax⟩
          · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hms⟩
    · by_cases hle : t ≤ (nxt : ℝ) - ε
      · right; refine ⟨_, List.mem_cons_self, (mem_mkHorizSeg_closed_iff _ _).2 ?_⟩
        simp only [mkPt_zero, mkPt_one, and_true]; exact ⟨ht1, hle⟩
      · by_cases hlt2 : t < (nxt : ℝ) + ε
        · left; refine ⟨nxt, List.mem_cons_self, abs_lt.2 ⟨by linarith, by linarith⟩⟩
        · rcases h3 t (not_lt.1 hlt2) ht2 with ⟨x, hx, hax⟩ | ⟨s, hs, hms⟩
          · exact Or.inl ⟨x, List.mem_cons_of_mem nxt hx, hax⟩
          · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hms⟩

private theorem rowAvoidSegs_point_props (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (X : ℕ) (y : ℝ)
    (R : List ℕ) (hpw : R.Pairwise (· < ·)) (hB : ∀ x ∈ R, 1 ≤ x ∧ x ≤ X) :
    (∀ s ∈ rowAvoidSegs ε hε0 hε4 X y R hpw hB,
      s.p 1 = y ∧ s.q 1 = y ∧ s.p 0 < s.q 0 ∧
      ∀ x ∈ R, (x : ℝ) ≤ s.p 0 - ε ∨ s.q 0 + ε ≤ (x : ℝ)) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ (X : ℝ) + 1 →
      (∃ x ∈ R, |t - (x : ℝ)| ≤ ε) ∨
      ∃ s ∈ rowAvoidSegs ε hε0 hε4 X y R hpw hB, mkPt t y ∈ s.toOpenSet) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ (X : ℝ) + 1 →
      (∃ x ∈ R, |t - (x : ℝ)| < ε) ∨
      ∃ s ∈ rowAvoidSegs ε hε0 hε4 X y R hpw hB, mkPt t y ∈ s.toClosedSet) := by
  cases R with
  | nil =>
    refine ⟨fun s hs ↦ ?_, fun t ht1 ht2 ↦ ?_, fun t ht1 ht2 ↦ ?_⟩
    · simp only [rowAvoidSegs, List.mem_singleton] at hs; subst hs
      exact ⟨by simp [mkHorizSeg], by simp [mkHorizSeg],
        by simp [mkHorizSeg]; linarith [Nat.cast_nonneg (α := ℝ) X], fun _ h ↦ by cases h⟩
    · right; refine ⟨_, List.mem_cons_self, (mem_mkHorizSeg_open_iff _ _).2 ?_⟩
      simp only [mkPt_zero, mkPt_one, and_true]; exact ⟨by linarith, by linarith⟩
    · right; refine ⟨_, List.mem_cons_self, (mem_mkHorizSeg_closed_iff _ _).2 ?_⟩
      simp only [mkPt_zero, mkPt_one, and_true]; exact ⟨by linarith, by linarith⟩
  | cons x₀ rest =>
    have hx0 : (1 : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast (hB x₀ List.mem_cons_self).1
    obtain ⟨h1, h2, h3⟩ := rowGapSegs_point_props ε hε0 hε4 X y x₀ rest hpw (fun x hx ↦ (hB x hx).2)
    refine ⟨fun s hs ↦ ?_, fun t ht1 ht2 ↦ ?_, fun t ht1 ht2 ↦ ?_⟩
    · rcases List.mem_cons.1 hs with rfl | hm
      · refine ⟨by simp [mkHorizSeg], by simp [mkHorizSeg], by simp [mkHorizSeg]; linarith,
          fun x hx ↦ ?_⟩
        right; simp only [mkHorizSeg, mkPt_zero]
        rcases List.mem_cons.1 hx with rfl | hxt
        · linarith
        · have : x₀ < x := (List.pairwise_cons.1 hpw).1 x hxt
          have : (x₀ : ℝ) ≤ (x : ℝ) := by exact_mod_cast this.le
          linarith
      · obtain ⟨hy1, hy2, _, hlt, hfor⟩ := h1 s hm
        exact ⟨hy1, hy2, hlt, hfor⟩
    · by_cases hlt1 : t < (x₀ : ℝ) - ε
      · right; refine ⟨_, List.mem_cons_self, (mem_mkHorizSeg_open_iff _ _).2 ?_⟩
        simp only [mkPt_zero, mkPt_one, and_true]; exact ⟨by linarith, hlt1⟩
      · by_cases hle2 : t ≤ (x₀ : ℝ) + ε
        · left; refine ⟨x₀, List.mem_cons_self, abs_le.2 ⟨by linarith, by linarith⟩⟩
        · rcases h2 t (not_le.1 hle2) ht2 with ⟨x, hx, hax⟩ | ⟨s, hs, hms⟩
          · exact Or.inl ⟨x, List.mem_cons_of_mem x₀ hx, hax⟩
          · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hms⟩
    · by_cases hle : t ≤ (x₀ : ℝ) - ε
      · right; refine ⟨_, List.mem_cons_self, (mem_mkHorizSeg_closed_iff _ _).2 ?_⟩
        simp only [mkPt_zero, mkPt_one, and_true]; exact ⟨by linarith, hle⟩
      · by_cases hlt2 : t < (x₀ : ℝ) + ε
        · left; refine ⟨x₀, List.mem_cons_self, abs_lt.2 ⟨by linarith, by linarith⟩⟩
        · rcases h3 t (not_lt.1 hlt2) ht2 with ⟨x, hx, hax⟩ | ⟨s, hs, hms⟩
          · exact Or.inl ⟨x, List.mem_cons_of_mem x₀ hx, hax⟩
          · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hms⟩

private theorem horizSeg_mem_closed_bounds {s : Segment2D} {y : ℝ}
    (hy1 : s.p 1 = y) (hy2 : s.q 1 = y) (hlt : s.p 0 < s.q 0) {p : Pt}
    (hp : p ∈ s.toClosedSet) : s.p 0 ≤ p 0 ∧ p 0 ≤ s.q 0 ∧ p 1 = y := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hy1, hy2]
  have ha' : a = 1 - b := by linarith
  rw [ha']
  exact ⟨by nlinarith, by nlinarith, by ring⟩

/-- Forward direction shared by closed and open avoiding segments: any positive `GeomBase`
instance yields a non-horizontal line piercing `s*` and strictly avoiding all closed segments in
`geomBaseAvoidSegs ε`. -/
private theorem geomBase_to_line_witness {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    {U : List (ℕ × Fin 3)} {X : ℕ} {R₀ R₁ R₂ : List ℕ} (hR : ValidGeomRows U X R₀ R₁ R₂)
    (hG : GeomBase U) :
    ∃ a' b' : ℕ, 1 ≤ a' ∧ a' ≤ X ∧ 1 ≤ b' ∧ b' ≤ X ∧
      let ℓ : Line2D := ⟨1, (a' : ℝ) - (b' : ℝ), (a' : ℝ), Or.inl one_ne_zero⟩
      ℓ.Pierces (geomBaseStabSeg X).toClosedSet ∧
      ∀ s ∈ geomBaseAvoidSegs ε hε0 hε4 hR, Disjoint ℓ.toSet s.toClosedSet := by
  obtain ⟨a, b, c, haU, hbU, hcU, habc⟩ := (geomBase_iff_arith U).1 hG
  set a' := a + 1; set b' := b + 1; set c' := c + 1
  have haR : a' ∈ R₀ := (hR.mem₀ a').2 ⟨a, haU, rfl⟩
  have hbR : b' ∈ R₁ := (hR.mem₁ b').2 ⟨b, hbU, rfl⟩
  have hcR : c' ∈ R₂ := (hR.mem₂ c').2 ⟨c, hcU, rfl⟩
  have haB := hR.bd₀ a' haR
  have hbB := hR.bd₁ b' hbR
  have hcB := hR.bd₂ c' hcR
  have ha'R : (1 : ℝ) ≤ (a' : ℝ) ∧ (a' : ℝ) ≤ (X : ℝ) :=
    ⟨by exact_mod_cast haB.1, by exact_mod_cast haB.2⟩
  have hb'R : (1 : ℝ) ≤ (b' : ℝ) ∧ (b' : ℝ) ≤ (X : ℝ) :=
    ⟨by exact_mod_cast hbB.1, by exact_mod_cast hbB.2⟩
  have hc'R : (1 : ℝ) ≤ (c' : ℝ) ∧ (c' : ℝ) ≤ (X : ℝ) :=
    ⟨by exact_mod_cast hcB.1, by exact_mod_cast hcB.2⟩
  have hsumR : (a' : ℝ) + (c' : ℝ) = 2 * (b' : ℝ) := by
    have : a' + c' = 2 * b' := by omega
    exact_mod_cast this
  refine ⟨a', b', haB.1, haB.2, hbB.1, hbB.2, ?_, ?_⟩
  · refine ⟨mkPt (((a' : ℝ) + (b' : ℝ)) / 2) (1 / 2), ?_, ?_⟩
    · simp only [Line2D.mem_toSet_iff, mkPt_zero, mkPt_one]; ring
    · rw [geomBaseStabSeg, mem_mkHorizSeg_closed_iff]
      simp only [mkPt_zero, mkPt_one, and_true]
      exact ⟨by linarith, by linarith⟩
  · intro s hs
    rw [Set.disjoint_left]
    intro p hpL hpS
    simp only [Line2D.mem_toSet_iff] at hpL
    have hpx : p 0 = (a' : ℝ) + ((b' : ℝ) - (a' : ℝ)) * p 1 := by linarith
    simp only [geomBaseAvoidSegs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with (((rfl | rfl) | h0) | h1) | h2
    · obtain ⟨hx, hy0, hy2⟩ := (mem_vertWall_closed_iff (x₀ := 0) rfl rfl p).1 hpS
      have hmin : (a' : ℝ) + ((b' : ℝ) - (a' : ℝ)) * p 1 ≥ min (a' : ℝ) (c' : ℝ) := by
        have : (b' : ℝ) - (a' : ℝ) = ((c' : ℝ) - (a' : ℝ)) / 2 := by linarith
        rw [this]
        rcases le_total (a' : ℝ) (c' : ℝ) with h | h
        · rw [min_eq_left h]; nlinarith
        · rw [min_eq_right h]; nlinarith
      have hge1 : (1 : ℝ) ≤ min (a' : ℝ) (c' : ℝ) := le_min ha'R.1 hc'R.1
      linarith
    · obtain ⟨hx, hy0, hy2⟩ := (mem_vertWall_closed_iff (x₀ := (X : ℝ) + 1) rfl rfl p).1 hpS
      have hmax : (a' : ℝ) + ((b' : ℝ) - (a' : ℝ)) * p 1 ≤ max (a' : ℝ) (c' : ℝ) := by
        have : (b' : ℝ) - (a' : ℝ) = ((c' : ℝ) - (a' : ℝ)) / 2 := by linarith
        rw [this]
        rcases le_total (a' : ℝ) (c' : ℝ) with h | h
        · rw [max_eq_right h]; nlinarith
        · rw [max_eq_left h]; nlinarith
      have hleX : max (a' : ℝ) (c' : ℝ) ≤ (X : ℝ) := max_le ha'R.2 hc'R.2
      linarith
    · obtain ⟨hy1, hy2, hlt, hfor⟩ :=
      (rowAvoidSegs_point_props ε hε0 hε4 X 0 R₀ hR.sorted₀ hR.bd₀).1 s h0
      obtain ⟨hsp, hsq, hpy⟩ := horizSeg_mem_closed_bounds hy1 hy2 hlt hpS
      rw [hpy] at hpx
      rcases hfor a' haR with hL | hR' <;> linarith
    · obtain ⟨hy1, hy2, hlt, hfor⟩ :=
      (rowAvoidSegs_point_props ε hε0 hε4 X 1 R₁ hR.sorted₁ hR.bd₁).1 s h1
      obtain ⟨hsp, hsq, hpy⟩ := horizSeg_mem_closed_bounds hy1 hy2 hlt hpS
      rw [hpy] at hpx
      rcases hfor b' hbR with hL | hR' <;> linarith
    · obtain ⟨hy1, hy2, hlt, hfor⟩ :=
      (rowAvoidSegs_point_props ε hε0 hε4 X 2 R₂ hR.sorted₂ hR.bd₂).1 s h2
      obtain ⟨hsp, hsq, hpy⟩ := horizSeg_mem_closed_bounds hy1 hy2 hlt hpS
      rw [hpy] at hpx
      rcases hfor c' hcR with hL | hR' <;> linarith

/-- Backward geometric lemma: any line `ℓ` piercing `s*` and avoiding the OPEN interiors of all
segments in `geomBaseAvoidSegs ε` must be non-horizontal and intersect `y = 0, 1, 2` at
`x₀, x₁, x₂ ∈ (0, X + 1)` satisfying `x₀ + x₂ = 2 x₁`. -/
private theorem line_piercing_avoiding_open_coords {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    {U : List (ℕ × Fin 3)} {X : ℕ} {R₀ R₁ R₂ : List ℕ} (hR : ValidGeomRows U X R₀ R₁ R₂)
    {ℓ : Line2D} (hStab : ℓ.Pierces (geomBaseStabSeg X).toClosedSet)
    (hAvoid : ∀ s ∈ geomBaseAvoidSegs ε hε0 hε4 hR, Disjoint ℓ.toSet s.toOpenSet) :
    ∃ x₀ x₁ x₂ : ℝ,
      0 < x₀ ∧ x₀ < (X : ℝ) + 1 ∧ 0 < x₁ ∧ x₁ < (X : ℝ) + 1 ∧ 0 < x₂ ∧ x₂ < (X : ℝ) + 1 ∧
      x₀ + x₂ = 2 * x₁ ∧
      mkPt x₀ 0 ∈ ℓ.toSet ∧ mkPt x₁ 1 ∈ ℓ.toSet ∧ mkPt x₂ 2 ∈ ℓ.toSet := by
  obtain ⟨q, hqL, hqS⟩ := hStab
  obtain ⟨hq0L, hq0R, hq1⟩ := (mem_mkHorizSeg_closed_iff _ q).1 hqS
  simp only [Line2D.mem_toSet_iff] at hqL
  have hLWall : Disjoint ℓ.toSet geomBaseLeftWall.toOpenSet :=
    hAvoid _ (by simp [geomBaseAvoidSegs])
  have hRWall : Disjoint ℓ.toSet (geomBaseRightWall X).toOpenSet :=
    hAvoid _ (by simp [geomBaseAvoidSegs])
  have ha_ne : ℓ.a ≠ 0 := by
    intro ha0
    have hmem : mkPt 0 (1 / 2) ∈ ℓ.toSet := by
      simp only [Line2D.mem_toSet_iff, mkPt_zero, mkPt_one]
      rw [ha0, hq1] at hqL; linarith
    have hwall : mkPt 0 (1 / 2) ∈ geomBaseLeftWall.toOpenSet :=
      (mem_vertWall_open_iff (x₀ := 0) rfl rfl _).2 ⟨rfl, by norm_num, by norm_num⟩
    exact Set.disjoint_left.1 hLWall hmem hwall
  set x₀ := (ℓ.c - 0 * ℓ.b) / ℓ.a
  set x₁ := (ℓ.c - 1 * ℓ.b) / ℓ.a
  set x₂ := (ℓ.c - 2 * ℓ.b) / ℓ.a
  have hm0 : mkPt x₀ 0 ∈ ℓ.toSet := by
    simp only [Line2D.mem_toSet_iff, mkPt_zero, mkPt_one, x₀]; field_simp [ha_ne]; ring
  have hm1 : mkPt x₁ 1 ∈ ℓ.toSet := by
    simp only [Line2D.mem_toSet_iff, mkPt_zero, mkPt_one, x₁]; field_simp [ha_ne]; ring
  have hm2 : mkPt x₂ 2 ∈ ℓ.toSet := by
    simp only [Line2D.mem_toSet_iff, mkPt_zero, mkPt_one, x₂]; field_simp [ha_ne]; ring
  have hsum : x₀ + x₂ = 2 * x₁ := by dsimp only [x₀, x₁, x₂]; field_simp [ha_ne]; ring
  have hq0_eq : q 0 = (3 * x₀ + x₂) / 4 := by
    have hq' : ℓ.a * q 0 = ℓ.c - (1 / 2) * ℓ.b := by rw [hq1] at hqL; linarith
    dsimp only [x₀, x₂]; field_simp [ha_ne] at hq' ⊢; linarith
  -- No line point at `y ∈ {0, 2}` can have `x = 0` or `x = X + 1` (interior of extended row ends).
  have hnot_zero_or_end : ∀ (y : ℝ) (R : List ℕ) (hpw : R.Pairwise (· < ·))
      (hB : ∀ x ∈ R, 1 ≤ x ∧ x ≤ X),
      (∀ s ∈ rowAvoidSegs ε hε0 hε4 X y R hpw hB, Disjoint ℓ.toSet s.toOpenSet) →
      mkPt 0 y ∉ ℓ.toSet ∧ mkPt ((X : ℝ) + 1) y ∉ ℓ.toSet := by
    intro y R hpw hB hAv
    have hrow := (rowAvoidSegs_point_props ε hε0 hε4 X y R hpw hB).2.1
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
    · rcases hrow 0 le_rfl (by positivity) with ⟨x, hx, hax⟩ | ⟨s, hs, hms⟩
      · have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (hB x hx).1
        linarith [(abs_le.1 hax).1]
      · exact Set.disjoint_left.1 (hAv s hs) hmem hms
    · rcases hrow ((X : ℝ) + 1) (by positivity) le_rfl with ⟨x, hx, hax⟩ | ⟨s, hs, hms⟩
      · have hxX : (x : ℝ) ≤ (X : ℝ) := Nat.cast_le.2 (hB x hx).2
        linarith [(abs_le.1 hax).2]
      · exact Set.disjoint_left.1 (hAv s hs) hmem hms
  have hAv0 : ∀ s ∈ rowAvoidSegs ε hε0 hε4 X 0 R₀ hR.sorted₀ hR.bd₀, Disjoint ℓ.toSet s.toOpenSet :=
    fun s hs ↦ hAvoid s (by simp only [geomBaseAvoidSegs, List.mem_append, hs, true_or, or_true])
  have hAv2 : ∀ s ∈ rowAvoidSegs ε hε0 hε4 X 2 R₂ hR.sorted₂ hR.bd₂, Disjoint ℓ.toSet s.toOpenSet :=
    fun s hs ↦ hAvoid s (by simp only [geomBaseAvoidSegs, List.mem_append, hs, or_true])
  have hno0 := hnot_zero_or_end 0 R₀ hR.sorted₀ hR.bd₀ hAv0
  have hno2 := hnot_zero_or_end 2 R₂ hR.sorted₂ hR.bd₂ hAv2
  have hx0_pos : 0 < x₀ := by
    by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · set t := (-x₀) / (q 0 - x₀)
      have hden : 0 < q 0 - x₀ := by linarith
      have ht0 : 0 < t := div_pos (by linarith) hden
      have ht1 : t < 1 := (div_lt_one hden).2 (by linarith)
      have hmem : mkPt 0 (t / 2) ∈ ℓ.toSet := by
        simp only [Line2D.mem_toSet_iff, mkPt_zero, mkPt_one]
        have h1 : ℓ.a * x₀ = ℓ.c := by
          simp only [Line2D.mem_toSet_iff, mkPt_zero, mkPt_one] at hm0; linarith
        have h2 : ℓ.a * q 0 + (1 / 2) * ℓ.b = ℓ.c := by rw [hq1] at hqL; linarith
        have ht_mul : t * (q 0 - x₀) = -x₀ := div_mul_cancel₀ _ hden.ne'
        have hsub : ℓ.a * (q 0 - x₀) = -(1 / 2) * ℓ.b := by linarith
        have hmul : ℓ.a * (t * (q 0 - x₀)) = -(t / 2) * ℓ.b := by
          calc ℓ.a * (t * (q 0 - x₀)) = t * (ℓ.a * (q 0 - x₀)) := by ring
            _ = t * (-(1 / 2) * ℓ.b) := by rw [hsub]
            _ = -(t / 2) * ℓ.b := by ring
        rw [ht_mul] at hmul; linarith
      exact Set.disjoint_left.1 hLWall hmem
        ((mem_vertWall_open_iff (x₀ := 0) rfl rfl _).2
          (by simp only [mkPt_zero, mkPt_one, true_and]; exact ⟨by linarith, by linarith⟩))
    · exact hno0.1 (heq ▸ hm0)
  have hx0_lt : x₀ < (X : ℝ) + 1 := by
    by_contra hge; push Not at hge
    rcases lt_or_eq_of_le hge with hgt | heq
    · set t := (x₀ - ((X : ℝ) + 1)) / (x₀ - q 0)
      have hden : 0 < x₀ - q 0 := by linarith
      have ht0 : 0 < t := div_pos (by linarith) hden
      have ht1 : t < 1 := (div_lt_one hden).2 (by linarith)
      have hmem : mkPt ((X : ℝ) + 1) (t / 2) ∈ ℓ.toSet := by
        simp only [Line2D.mem_toSet_iff, mkPt_zero, mkPt_one]
        have h1 : ℓ.a * x₀ = ℓ.c := by
          simp only [Line2D.mem_toSet_iff, mkPt_zero, mkPt_one] at hm0; linarith
        have h2 : ℓ.a * q 0 + (1 / 2) * ℓ.b = ℓ.c := by rw [hq1] at hqL; linarith
        have ht_mul : t * (x₀ - q 0) = x₀ - ((X : ℝ) + 1) := div_mul_cancel₀ _ hden.ne'
        have hsub : ℓ.a * (x₀ - q 0) = (1 / 2) * ℓ.b := by linarith
        have hmul : ℓ.a * (t * (x₀ - q 0)) = (t / 2) * ℓ.b := by
          calc ℓ.a * (t * (x₀ - q 0)) = t * (ℓ.a * (x₀ - q 0)) := by ring
            _ = t * ((1 / 2) * ℓ.b) := by rw [hsub]
            _ = (t / 2) * ℓ.b := by ring
        rw [ht_mul] at hmul; linarith
      exact Set.disjoint_left.1 hRWall hmem
        ((mem_vertWall_open_iff (x₀ := (X : ℝ) + 1) rfl rfl _).2
          (by simp only [mkPt_zero, mkPt_one, true_and]; exact ⟨by linarith, by linarith⟩))
    · exact hno0.2 (heq ▸ hm0)
  have hx2_pos : 0 < x₂ := by
    by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · set t := (-x₂) / (q 0 - x₂)
      have hden : 0 < q 0 - x₂ := by linarith
      have ht0 : 0 < t := div_pos (by linarith) hden
      have ht1 : t < 1 := (div_lt_one hden).2 (by linarith)
      have hmem : mkPt 0 (2 - (3 / 2) * t) ∈ ℓ.toSet := by
        simp only [Line2D.mem_toSet_iff, mkPt_zero, mkPt_one]
        have h1 : ℓ.a * x₂ + 2 * ℓ.b = ℓ.c := by
          simp only [Line2D.mem_toSet_iff, mkPt_zero, mkPt_one] at hm2; linarith
        have h2 : ℓ.a * q 0 + (1 / 2) * ℓ.b = ℓ.c := by rw [hq1] at hqL; linarith
        have ht_mul : t * (q 0 - x₂) = -x₂ := div_mul_cancel₀ _ hden.ne'
        have hsub : ℓ.a * (q 0 - x₂) = (3 / 2) * ℓ.b := by linarith
        have hmul : ℓ.a * (t * (q 0 - x₂)) = (3 / 2) * t * ℓ.b := by
          calc ℓ.a * (t * (q 0 - x₂)) = t * (ℓ.a * (q 0 - x₂)) := by ring
            _ = t * ((3 / 2) * ℓ.b) := by rw [hsub]
            _ = (3 / 2) * t * ℓ.b := by ring
        rw [ht_mul] at hmul; linarith
      exact Set.disjoint_left.1 hLWall hmem
        ((mem_vertWall_open_iff (x₀ := 0) rfl rfl _).2
          (by simp only [mkPt_zero, mkPt_one, true_and]; exact ⟨by linarith, by linarith⟩))
    · exact hno2.1 (heq ▸ hm2)
  have hx2_lt : x₂ < (X : ℝ) + 1 := by
    by_contra hge; push Not at hge
    rcases lt_or_eq_of_le hge with hgt | heq
    · set t := (x₂ - ((X : ℝ) + 1)) / (x₂ - q 0)
      have hden : 0 < x₂ - q 0 := by linarith
      have ht0 : 0 < t := div_pos (by linarith) hden
      have ht1 : t < 1 := (div_lt_one hden).2 (by linarith)
      have hmem : mkPt ((X : ℝ) + 1) (2 - (3 / 2) * t) ∈ ℓ.toSet := by
        simp only [Line2D.mem_toSet_iff, mkPt_zero, mkPt_one]
        have h1 : ℓ.a * x₂ + 2 * ℓ.b = ℓ.c := by
          simp only [Line2D.mem_toSet_iff, mkPt_zero, mkPt_one] at hm2; linarith
        have h2 : ℓ.a * q 0 + (1 / 2) * ℓ.b = ℓ.c := by rw [hq1] at hqL; linarith
        have ht_mul : t * (x₂ - q 0) = x₂ - ((X : ℝ) + 1) := div_mul_cancel₀ _ hden.ne'
        have hsub : ℓ.a * (x₂ - q 0) = -(3 / 2) * ℓ.b := by linarith
        have hmul : ℓ.a * (t * (x₂ - q 0)) = -(3 / 2) * t * ℓ.b := by
          calc ℓ.a * (t * (x₂ - q 0)) = t * (ℓ.a * (x₂ - q 0)) := by ring
            _ = t * (-(3 / 2) * ℓ.b) := by rw [hsub]
            _ = -(3 / 2) * t * ℓ.b := by ring
        rw [ht_mul] at hmul; linarith
      exact Set.disjoint_left.1 hRWall hmem
        ((mem_vertWall_open_iff (x₀ := (X : ℝ) + 1) rfl rfl _).2
          (by simp only [mkPt_zero, mkPt_one, true_and]; exact ⟨by linarith, by linarith⟩))
    · exact hno2.2 (heq ▸ hm2)
  exact ⟨x₀, x₁, x₂, hx0_pos, hx0_lt, by linarith, by linarith, hx2_pos, hx2_lt, hsum, hm0, hm1,
    hm2⟩

/-- Exact equivalence for **Theorem 5.4** (`main.tex:513-573`): with gap radius `ε = 1/4`, the
constructed `StabbingAvoidingSegments` instance (1 stabbing segment `s*`, `≤ n + 5` avoiding
segments) is positive iff `GeomBase U` holds. -/
theorem stabAvoid_iff_geomBase {U : List (ℕ × Fin 3)} {X : ℕ} {R₀ R₁ R₂ : List ℕ}
    (hR : ValidGeomRows U X R₀ R₁ R₂) :
    StabbingAvoidingSegments [geomBaseStabSeg X]
      (geomBaseAvoidSegs (1 / 4) (by norm_num) le_rfl hR) ↔ GeomBase U := by
  constructor
  · rintro ⟨ℓ, hS, hA⟩
    have hStab : ℓ.Pierces (geomBaseStabSeg X).toClosedSet := hS _ List.mem_cons_self
    have hAvOpen : ∀ s ∈ geomBaseAvoidSegs (1 / 4) (by norm_num) le_rfl hR,
        Disjoint ℓ.toSet s.toOpenSet :=
      fun s hs ↦ (hA s hs).mono_right s.toOpenSet_subset_toClosedSet
    obtain ⟨x₀, x₁, x₂, hx0L, hx0R, hx1L, hx1R, hx2L, hx2R, hsum, hm0, hm1, hm2⟩ :=
      line_piercing_avoiding_open_coords (by norm_num) le_rfl hR hStab hAvOpen
    have hpick0 : ∃ a' ∈ R₀, |x₀ - (a' : ℝ)| < 1 / 4 := by
      rcases (rowAvoidSegs_point_props (1 / 4) (by norm_num) le_rfl X 0 R₀ hR.sorted₀ hR.bd₀).2.2
          x₀ hx0L.le hx0R.le with h | ⟨s, hs, hms⟩
      · exact h
      · exact absurd hms (Set.disjoint_left.1
          (hA s (by simp only [geomBaseAvoidSegs, List.mem_append, hs, true_or, or_true])) hm0)
    have hpick1 : ∃ b' ∈ R₁, |x₁ - (b' : ℝ)| < 1 / 4 := by
      rcases (rowAvoidSegs_point_props (1 / 4) (by norm_num) le_rfl X 1 R₁ hR.sorted₁ hR.bd₁).2.2
          x₁ hx1L.le hx1R.le with h | ⟨s, hs, hms⟩
      · exact h
      · exact absurd hms (Set.disjoint_left.1
          (hA s (by simp only [geomBaseAvoidSegs, List.mem_append, hs, true_or, or_true])) hm1)
    have hpick2 : ∃ c' ∈ R₂, |x₂ - (c' : ℝ)| < 1 / 4 := by
      rcases (rowAvoidSegs_point_props (1 / 4) (by norm_num) le_rfl X 2 R₂ hR.sorted₂ hR.bd₂).2.2
          x₂ hx2L.le hx2R.le with h | ⟨s, hs, hms⟩
      · exact h
      · exact absurd hms (Set.disjoint_left.1
          (hA s (by simp only [geomBaseAvoidSegs, List.mem_append, hs, or_true])) hm2)
    obtain ⟨a', ha', ha_err⟩ := hpick0
    obtain ⟨b', hb', hb_err⟩ := hpick1
    obtain ⟨c', hc', hc_err⟩ := hpick2
    have hdiff : |(a' : ℝ) + (c' : ℝ) - 2 * (b' : ℝ)| < 1 := by
      have ha1 := abs_lt.1 ha_err; have hb1 := abs_lt.1 hb_err; have hc1 := abs_lt.1 hc_err
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    have heq : a' + c' = 2 * b' := by
      have hZ : |((a' : ℤ) + (c' : ℤ) - 2 * (b' : ℤ) : ℝ)| < 1 := by exact_mod_cast hdiff
      have hZ' : ((a' : ℤ) + (c' : ℤ) - 2 * (b' : ℤ)) = 0 := by
        have h1 := abs_lt.1 hZ
        have hlt1 : (a' : ℤ) + (c' : ℤ) - 2 * (b' : ℤ) < 1 := by exact_mod_cast h1.2
        have hgt1 : (-1 : ℤ) < (a' : ℤ) + (c' : ℤ) - 2 * (b' : ℤ) := by exact_mod_cast h1.1
        omega
      omega
    obtain ⟨a, haU, rfl⟩ := (hR.mem₀ a').1 ha'
    obtain ⟨b, hbU, rfl⟩ := (hR.mem₁ b').1 hb'
    obtain ⟨c, hcU, rfl⟩ := (hR.mem₂ c').1 hc'
    exact (geomBase_iff_arith U).2 ⟨a, b, c, haU, hbU, hcU, by omega⟩
  · intro hG
    obtain ⟨a', b', _, _, _, _, hS, hA⟩ := geomBase_to_line_witness (by norm_num) le_rfl hR hG
    exact ⟨⟨1, (a' : ℝ) - (b' : ℝ), (a' : ℝ), Or.inl one_ne_zero⟩,
      fun s hs ↦ by simp only [List.mem_singleton] at hs; subst hs; exact hS, hA⟩

/-- Open-interior avoiding variant for `ε = 1/8` (used for closed `DoubleWedgeIntersection` in
Corollary 5.5): avoiding the open interiors of `geomBaseAvoidSegs (1/8)` already enforces
`|a' + c' - 2b'| ≤ 1/2 < 1`, hence `GeomBase U`. -/
theorem stabAvoidOpen_imp_geomBase {U : List (ℕ × Fin 3)} {X : ℕ} {R₀ R₁ R₂ : List ℕ}
    (hR : ValidGeomRows U X R₀ R₁ R₂) {ℓ : Line2D}
    (hStab : ℓ.Pierces (geomBaseStabSeg X).toClosedSet)
    (hAvOpen : ∀ s ∈ geomBaseAvoidSegs (1 / 8) (by norm_num) (by norm_num) hR,
      Disjoint ℓ.toSet s.toOpenSet) : GeomBase U := by
  obtain ⟨x₀, x₁, x₂, hx0L, hx0R, hx1L, hx1R, hx2L, hx2R, hsum, hm0, hm1, hm2⟩ :=
    line_piercing_avoiding_open_coords (by norm_num) (by norm_num) hR hStab hAvOpen
  have hpick0 : ∃ a' ∈ R₀, |x₀ - (a' : ℝ)| ≤ 1 / 8 := by
    rcases (rowAvoidSegs_point_props (1 / 8) (by norm_num) (by norm_num) X 0 R₀ hR.sorted₀
        hR.bd₀).2.1 x₀ hx0L.le hx0R.le with h | ⟨s, hs, hms⟩
    · exact h
    · exact absurd hms (Set.disjoint_left.1
        (hAvOpen s (by simp only [geomBaseAvoidSegs, List.mem_append, hs, true_or, or_true])) hm0)
  have hpick1 : ∃ b' ∈ R₁, |x₁ - (b' : ℝ)| ≤ 1 / 8 := by
    rcases (rowAvoidSegs_point_props (1 / 8) (by norm_num) (by norm_num) X 1 R₁ hR.sorted₁
        hR.bd₁).2.1 x₁ hx1L.le hx1R.le with h | ⟨s, hs, hms⟩
    · exact h
    · exact absurd hms (Set.disjoint_left.1
        (hAvOpen s (by simp only [geomBaseAvoidSegs, List.mem_append, hs, true_or, or_true])) hm1)
  have hpick2 : ∃ c' ∈ R₂, |x₂ - (c' : ℝ)| ≤ 1 / 8 := by
    rcases (rowAvoidSegs_point_props (1 / 8) (by norm_num) (by norm_num) X 2 R₂ hR.sorted₂
        hR.bd₂).2.1 x₂ hx2L.le hx2R.le with h | ⟨s, hs, hms⟩
    · exact h
    · exact absurd hms (Set.disjoint_left.1
        (hAvOpen s (by simp only [geomBaseAvoidSegs, List.mem_append, hs, or_true])) hm2)
  obtain ⟨a', ha', ha_err⟩ := hpick0
  obtain ⟨b', hb', hb_err⟩ := hpick1
  obtain ⟨c', hc', hc_err⟩ := hpick2
  have hdiff : |(a' : ℝ) + (c' : ℝ) - 2 * (b' : ℝ)| < 1 := by
    have ha1 := abs_le.1 ha_err; have hb1 := abs_le.1 hb_err; have hc1 := abs_le.1 hc_err
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have heq : a' + c' = 2 * b' := by
    have hZ : |((a' : ℤ) + (c' : ℤ) - 2 * (b' : ℤ) : ℝ)| < 1 := by exact_mod_cast hdiff
    have hZ' : ((a' : ℤ) + (c' : ℤ) - 2 * (b' : ℤ)) = 0 := by
      have h1 := abs_lt.1 hZ
      have hlt1 : (a' : ℤ) + (c' : ℤ) - 2 * (b' : ℤ) < 1 := by exact_mod_cast h1.2
      have hgt1 : (-1 : ℤ) < (a' : ℤ) + (c' : ℤ) - 2 * (b' : ℤ) := by exact_mod_cast h1.1
      omega
    omega
  obtain ⟨a, haU, rfl⟩ := (hR.mem₀ a').1 ha'
  obtain ⟨b, hbU, rfl⟩ := (hR.mem₁ b').1 hb'
  obtain ⟨c, hcU, rfl⟩ := (hR.mem₂ c').1 hc'
  exact (geomBase_iff_arith U).2 ⟨a, b, c, haU, hbU, hcU, by omega⟩

/-! ### Part 3: Horizontal Shear + Projective Duality → Double-Wedges (Corollary 5.5) -/

/-- Horizontal shear `S_lam(x, y) = (x + lam * y, y)` eliminating vertical segments and vertical
solution lines in the projective-duality step of Corollary 5.5. -/
@[expose] def horizShearPt (lam : ℝ) (p : Pt) : Pt := mkPt (p 0 + lam * p 1) (p 1)

@[simp] theorem horizShearPt_coord0 (lam : ℝ) (p : Pt) :
    horizShearPt lam p 0 = p 0 + lam * p 1 := mkPt_zero _ _
@[simp] theorem horizShearPt_coord1 (lam : ℝ) (p : Pt) :
    horizShearPt lam p 1 = p 1 := mkPt_one _ _

theorem horizShearPt_inj (lam : ℝ) : Function.Injective (horizShearPt lam) := by
  intro p q h
  have h0 := congrArg (fun r : Pt ↦ r 0) h
  have h1 := congrArg (fun r : Pt ↦ r 1) h
  simp only [horizShearPt, mkPt_zero, mkPt_one] at h0 h1
  rw [h1] at h0
  exact pt_ext (by linarith) h1

/-- Image of a segment under `horizShearPt lam`. -/
@[expose] def horizShearSeg (lam : ℝ) (s : Segment2D) : Segment2D where
  p := horizShearPt lam s.p
  q := horizShearPt lam s.q
  hne := fun h ↦ s.hne (horizShearPt_inj lam h)

@[simp] theorem horizShearSeg_p (lam : ℝ) (s : Segment2D) :
    (horizShearSeg lam s).p = horizShearPt lam s.p := rfl
@[simp] theorem horizShearSeg_q (lam : ℝ) (s : Segment2D) :
    (horizShearSeg lam s).q = horizShearPt lam s.q := rfl

private theorem horizShearPt_lin (lam : ℝ) (u v : Pt) (a b : ℝ) :
    horizShearPt lam (a • u + b • v) = a • horizShearPt lam u + b • horizShearPt lam v := by
  apply pt_ext
  · simp only [horizShearPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero]; ring
  · simp only [horizShearPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one]

private theorem horizShearPt_mem_closed_iff (lam : ℝ) (s : Segment2D) (p : Pt) :
    horizShearPt lam p ∈ (horizShearSeg lam s).toClosedSet ↔ p ∈ s.toClosedSet := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, h⟩
    refine ⟨a, b, ha, hb, hab, horizShearPt_inj lam ?_⟩
    rw [horizShearPt_lin]; exact h
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨a, b, ha, hb, hab, (horizShearPt_lin lam s.p s.q a b).symm⟩

private theorem horizShearPt_mem_open_iff (lam : ℝ) (s : Segment2D) (p : Pt) :
    horizShearPt lam p ∈ (horizShearSeg lam s).toOpenSet ↔ p ∈ s.toOpenSet := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, h⟩
    refine ⟨a, b, ha, hb, hab, horizShearPt_inj lam ?_⟩
    rw [horizShearPt_lin]; exact h
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨a, b, ha, hb, hab, (horizShearPt_lin lam s.p s.q a b).symm⟩

/-- Pull a line `ℓ'` back along the horizontal shear `horizShearPt lam`. -/
@[expose] def horizUnshearLine (lam : ℝ) (ℓ' : Line2D) : Line2D where
  a := ℓ'.a
  b := ℓ'.a * lam + ℓ'.b
  c := ℓ'.c
  nondegenerate := by
    rcases ℓ'.nondegenerate with ha | hb
    · exact Or.inl ha
    · by_cases ha : ℓ'.a = 0
      · right; simp [ha, hb]
      · exact Or.inl ha

private theorem mem_horizUnshearLine_iff (lam : ℝ) (ℓ' : Line2D) (p : Pt) :
    p ∈ (horizUnshearLine lam ℓ').toSet ↔ horizShearPt lam p ∈ ℓ'.toSet := by
  simp only [Line2D.mem_toSet_iff, horizUnshearLine, horizShearPt, mkPt_zero, mkPt_one]
  constructor <;> intro h <;> linarith

theorem horizShearSeg_nonvert_of_avoid {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    {U : List (ℕ × Fin 3)} {X : ℕ} {R₀ R₁ R₂ : List ℕ} (hR : ValidGeomRows U X R₀ R₁ R₂)
    {s : Segment2D} (hs : s ∈ geomBaseAvoidSegs ε hε0 hε4 hR) :
    (horizShearSeg ((X : ℝ) + 3) s).p 0 ≠ (horizShearSeg ((X : ℝ) + 3) s).q 0 := by
  simp only [horizShearSeg, horizShearPt, mkPt_zero]
  simp only [geomBaseAvoidSegs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with (((rfl | rfl) | h0) | h1) | h2
  · simp only [geomBaseLeftWall, mkPt_zero, mkPt_one]
    linarith [Nat.cast_nonneg (α := ℝ) X]
  · simp only [geomBaseRightWall, mkPt_zero, mkPt_one]
    linarith [Nat.cast_nonneg (α := ℝ) X]
  · obtain ⟨hy1, hy2, hlt, _⟩ :=
    (rowAvoidSegs_point_props ε hε0 hε4 X 0 R₀ hR.sorted₀ hR.bd₀).1 s h0
    rw [hy1, hy2]; linarith
  · obtain ⟨hy1, hy2, hlt, _⟩ :=
    (rowAvoidSegs_point_props ε hε0 hε4 X 1 R₁ hR.sorted₁ hR.bd₁).1 s h1
    rw [hy1, hy2]; linarith
  · obtain ⟨hy1, hy2, hlt, _⟩ :=
    (rowAvoidSegs_point_props ε hε0 hε4 X 2 R₂ hR.sorted₂ hR.bd₂).1 s h2
    rw [hy1, hy2]; linarith

theorem horizShearSeg_nonvert_stab (X : ℕ) :
    (horizShearSeg ((X : ℝ) + 3) (geomBaseStabSeg X)).p 0 ≠
      (horizShearSeg ((X : ℝ) + 3) (geomBaseStabSeg X)).q 0 := by
  simp only [horizShearSeg, horizShearPt, geomBaseStabSeg, mkHorizSeg, mkPt_zero, mkPt_one]
  linarith [Nat.cast_nonneg (α := ℝ) X]

/-- Closed-hourglass geometric duality: if `p ∈ (s.dualHourglass hnv).toSet`, then either the dual
line `p*` is disjoint from the open interior `s.toOpenSet` or `p*` is the supporting line of `s`. -/
private theorem mem_dualHourglass_closed_imp (s : Segment2D) (hnv : s.p 0 ≠ s.q 0) {p : Pt}
    (hp : p ∈ (s.dualHourglass hnv).toSet) :
    Disjoint (dualLine p).toLine2D.toSet s.toOpenSet ∨
      (s.p ∈ (dualLine p).toLine2D.toSet ∧ s.q ∈ (dualLine p).toLine2D.toSet) := by
  rw [DoubleWedge.mem_toSet_hourglass_iff _ rfl] at hp
  set ep := (dualLine p).toLine2D.eval s.p
  set eq := (dualLine p).toLine2D.eval s.q
  have hep : ep = s.p 0 * p 0 - s.p 1 - p 1 := by
    simp only [ep, NonVerticalLine.eval_toLine2D, dualLine_slope, dualLine_intercept]; ring
  have heq : eq = s.q 0 * p 0 - s.q 1 - p 1 := by
    simp only [eq, NonVerticalLine.eval_toLine2D, dualLine_slope, dualLine_intercept]; ring
  have hprod : 0 ≤ ep * eq := by
    simp only [DoubleWedge.upperVal_eq_max, DoubleWedge.lowerVal_eq_min,
      Segment2D.dualHourglass_line₁, Segment2D.dualHourglass_line₂, dualLine_eval] at hp
    rcases hp with hge | hle
    · have h1 : s.p 0 * p 0 - s.p 1 ≤ p 1 := le_trans (le_max_left _ _) hge
      have h2 : s.q 0 * p 0 - s.q 1 ≤ p 1 := le_trans (le_max_right _ _) hge
      rw [hep, heq]; nlinarith
    · have h1 : p 1 ≤ s.p 0 * p 0 - s.p 1 := le_trans hle (min_le_left _ _)
      have h2 : p 1 ≤ s.q 0 * p 0 - s.q 1 := le_trans hle (min_le_right _ _)
      rw [hep, heq]; nlinarith
  by_cases hboth : ep = 0 ∧ eq = 0
  · right
    exact ⟨(Line2D.mem_toSet_iff_eval _ _).2 hboth.1, (Line2D.mem_toSet_iff_eval _ _).2 hboth.2⟩
  · left
    rw [Set.disjoint_left]
    intro r hrL hrO
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hrO
    have hev0 : (dualLine p).toLine2D.eval (a • s.p + b • s.q) = 0 :=
      (Line2D.mem_toSet_iff_eval _ _).1 hrL
    have hev_lin : (dualLine p).toLine2D.eval (a • s.p + b • s.q) = a * ep + b * eq := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]; exact Line2D.eval_affine_comb _ s.p s.q b
    rw [hev_lin] at hev0
    rcases lt_trichotomy ep 0 with hpNeg | hpZero | hpPos
    · have hqLe : eq ≤ 0 := by nlinarith
      nlinarith
    · have hqNe : eq ≠ 0 := fun h ↦ hboth ⟨hpZero, h⟩
      rw [hpZero, mul_zero, zero_add] at hev0
      exact (mul_ne_zero hb.ne' hqNe) hev0
    · have hqGe : 0 ≤ eq := by nlinarith
      nlinarith

/-- Build the sheared dual double-wedge list for a `GeomBase` instance (1 bowtie from `s*` and
`R₀.length + R₁.length + R₂.length + 5` hourglasses from `geomBaseAvoidSegs ε`). -/
@[expose] noncomputable def geomBaseDoubleWedges (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    {U : List (ℕ × Fin 3)} {X : ℕ} {R₀ R₁ R₂ : List ℕ} (hR : ValidGeomRows U X R₀ R₁ R₂) :
    List DoubleWedge :=
  let lam : ℝ := (X : ℝ) + 3
  (horizShearSeg lam (geomBaseStabSeg X)).dualBowtie (horizShearSeg_nonvert_stab X) ::
    (geomBaseAvoidSegs ε hε0 hε4 hR).attach.map fun ⟨s, hs⟩ ↦
      (horizShearSeg lam s).dualHourglass (horizShearSeg_nonvert_of_avoid hε0 hε4 hR hs)

theorem geomBaseDoubleWedges_getElem_zero (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    {U : List (ℕ × Fin 3)} {X : ℕ} {R₀ R₁ R₂ : List ℕ} (hR : ValidGeomRows U X R₀ R₁ R₂)
    (h0 : 0 < (geomBaseDoubleWedges ε hε0 hε4 hR).length) :
    (geomBaseDoubleWedges ε hε0 hε4 hR)[0]'h0 =
      (horizShearSeg ((X : ℝ) + 3) (geomBaseStabSeg X)).dualBowtie
        (horizShearSeg_nonvert_stab X) := rfl

theorem geomBaseDoubleWedges_getElem_succ (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    {U : List (ℕ × Fin 3)} {X : ℕ} {R₀ R₁ R₂ : List ℕ} (hR : ValidGeomRows U X R₀ R₁ R₂)
    {k : ℕ} (hk : k < (geomBaseAvoidSegs ε hε0 hε4 hR).length)
    (hk' : k + 1 < (geomBaseDoubleWedges ε hε0 hε4 hR).length) :
    (geomBaseDoubleWedges ε hε0 hε4 hR)[k + 1]'hk' =
      (horizShearSeg ((X : ℝ) + 3) ((geomBaseAvoidSegs ε hε0 hε4 hR)[k]'hk)).dualHourglass
        (horizShearSeg_nonvert_of_avoid hε0 hε4 hR (List.getElem_mem hk)) := by
  simp [geomBaseDoubleWedges]

theorem geomBaseDoubleWedges_length (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    {U : List (ℕ × Fin 3)} {X : ℕ} {R₀ R₁ R₂ : List ℕ} (hR : ValidGeomRows U X R₀ R₁ R₂) :
    (geomBaseDoubleWedges ε hε0 hε4 hR).length = R₀.length + R₁.length + R₂.length + 6 := by
  simp only [geomBaseDoubleWedges, List.length_cons, List.length_map, List.length_attach,
    geomBaseAvoidSegs_length]

theorem geomBaseDoubleWedges_countBowties (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    {U : List (ℕ × Fin 3)} {X : ℕ} {R₀ R₁ R₂ : List ℕ} (hR : ValidGeomRows U X R₀ R₁ R₂) :
    countBowties (geomBaseDoubleWedges ε hε0 hε4 hR) = 1 := by
  have hnil : ((geomBaseAvoidSegs ε hε0 hε4 hR).attach.map fun ⟨s, hs⟩ ↦
      (horizShearSeg ((X : ℝ) +
        3) s).dualHourglass (horizShearSeg_nonvert_of_avoid hε0 hε4 hR hs)).filter
      (fun d ↦ d.kind == WedgeKind.bowtie) = [] := by
    rw [List.filter_eq_nil_iff]
    intro d hd
    obtain ⟨⟨s, hs⟩, _, rfl⟩ := List.mem_map.1 hd
    simp
  simp only [geomBaseDoubleWedges, countBowties_cons, Segment2D.dualBowtie_kind, beq_self_eq_true,
    ↓reduceIte]
  have hzero : countBowties ((geomBaseAvoidSegs ε hε0 hε4 hR).attach.map fun x ↦
      (horizShearSeg ((X : ℝ) + 3) x.1).dualHourglass
        (horizShearSeg_nonvert_of_avoid hε0 hε4 hR x.2)) = 0 := by
    rw [countBowties_eq_filter]; exact congrArg List.length hnil
  rw [hzero]

/-- Forward direction for both mixed and closed `DoubleWedgeIntersection` (`Corollary 5.5`). -/
private theorem geomBase_imp_doubleWedgeMixed {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    {U : List (ℕ × Fin 3)} {X : ℕ} {R₀ R₁ R₂ : List ℕ} (hR : ValidGeomRows U X R₀ R₁ R₂)
    (hG : GeomBase U) :
    DoubleWedgeIntersectionMixed (geomBaseDoubleWedges ε hε0 hε4 hR) := by
  obtain ⟨a', b', ha1, haX, hb1, hbX, hS, hA⟩ := geomBase_to_line_witness hε0 hε4 hR hG
  set lam : ℝ := (X : ℝ) + 3
  set d : ℝ := lam + (b' : ℝ) - (a' : ℝ)
  have hd_pos : 0 < d := by
    have : (1 : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hb1
    have : (a' : ℝ) ≤ (X : ℝ) := by exact_mod_cast haX
    dsimp only [d, lam]; linarith
  set ℓnv : NonVerticalLine := ⟨1 / d, -(a' : ℝ) / d⟩
  set p : Pt := dualPoint ℓnv
  have hunshear : ∀ q : Pt, q ∈ (horizUnshearLine lam (dualLine p).toLine2D).toSet ↔
      q ∈ (⟨1, (a' : ℝ) - (b' : ℝ), (a' : ℝ), Or.inl one_ne_zero⟩ : Line2D).toSet := by
    intro q
    rw [mem_horizUnshearLine_iff, dualLine_dualPoint]
    simp only [Line2D.mem_toSet_iff, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
      NonVerticalLine.toLine2D_c, horizShearPt, mkPt_zero, mkPt_one, ℓnv]
    have hd_ne : d ≠ 0 := hd_pos.ne'
    constructor <;> intro h
    · have h1 : d * ((1 / d) * (q 0 + lam * q 1) + -1 * q 1) = d * -(-(a' : ℝ) / d) :=
        congrArg (d * ·) h
      field_simp [hd_ne] at h1
      dsimp only [d] at h1; linarith
    · field_simp [hd_ne]
      dsimp only [d]; linarith
  refine ⟨p, fun w hw ↦ ?_⟩
  simp only [geomBaseDoubleWedges, List.mem_cons, List.mem_map, List.mem_attach, true_and,
    Subtype.exists] at hw
  rcases hw with rfl | ⟨s, hs, rfl⟩
  · change p ∈ ((horizShearSeg lam (geomBaseStabSeg X)).dualBowtie
      (horizShearSeg_nonvert_stab X)).toSet
    rw [Segment2D.mem_dualBowtie_iff_pierces]
    obtain ⟨q, hqL, hqS⟩ := hS
    exact ⟨horizShearPt lam q, (mem_horizUnshearLine_iff lam _ q).1 ((hunshear q).2 hqL),
      (horizShearPt_mem_closed_iff lam _ q).2 hqS⟩
  · change p ∈ ((horizShearSeg lam s).dualHourglass
      (horizShearSeg_nonvert_of_avoid hε0 hε4 hR hs)).toOpenSet
    rw [Segment2D.mem_dualHourglass_open_iff_avoids, Set.disjoint_left]
    intro r hrL hrS
    set q : Pt := mkPt (r 0 - lam * r 1) (r 1)
    have hqr : horizShearPt lam q = r := by
      apply pt_ext
      · simp only [horizShearPt, q, mkPt_zero, mkPt_one]; ring
      · simp only [horizShearPt, q, mkPt_one]
    rw [← hqr] at hrL hrS
    have hqL : q ∈ (⟨1, (a' : ℝ) - (b' : ℝ), (a' : ℝ), Or.inl one_ne_zero⟩ : Line2D).toSet :=
      (hunshear q).1 ((mem_horizUnshearLine_iff lam _ q).2 hrL)
    have hqS : q ∈ s.toClosedSet := (horizShearPt_mem_closed_iff lam s q).1 hrS
    exact Set.disjoint_left.1 (hA s hs) hqL hqS

/-- Exact equivalence for **Corollary 5.5 (mixed formulation)**: with `ε = 1/4`, the 1-bowtie
sheared dual double-wedge arrangement has a common point in `DoubleWedgeIntersectionMixed` iff
`GeomBase U` holds. -/
theorem doubleWedgeMixed_iff_geomBase {U : List (ℕ × Fin 3)} {X : ℕ} {R₀ R₁ R₂ : List ℕ}
    (hR : ValidGeomRows U X R₀ R₁ R₂) :
    DoubleWedgeIntersectionMixed (geomBaseDoubleWedges (1 / 4) (by norm_num) le_rfl hR) ↔
      GeomBase U := by
  constructor
  · rintro ⟨p, hp⟩
    set lam : ℝ := (X : ℝ) + 3
    set ℓ : Line2D := horizUnshearLine lam (dualLine p).toLine2D
    have hStab : ℓ.Pierces (geomBaseStabSeg X).toClosedSet := by
      have hpB : p ∈ ((horizShearSeg lam (geomBaseStabSeg X)).dualBowtie
          (horizShearSeg_nonvert_stab X)).toSet := hp _ List.mem_cons_self
      obtain ⟨r, hrL, hrS⟩ := (Segment2D.mem_dualBowtie_iff_pierces _ _ p).1 hpB
      set q : Pt := mkPt (r 0 - lam * r 1) (r 1)
      have hqr : horizShearPt lam q = r := by
        apply pt_ext
        · simp only [horizShearPt, q, mkPt_zero, mkPt_one]; ring
        · simp only [horizShearPt, q, mkPt_one]
      rw [← hqr] at hrL hrS
      exact ⟨q, (mem_horizUnshearLine_iff lam _ q).2 hrL,
        (horizShearPt_mem_closed_iff lam _ q).1 hrS⟩
    have hAv : ∀ s ∈ geomBaseAvoidSegs (1 / 4) (by norm_num) le_rfl hR,
        Disjoint ℓ.toSet s.toClosedSet := by
      intro s hs
      have hpH : p ∈ ((horizShearSeg lam s).dualHourglass
          (horizShearSeg_nonvert_of_avoid (by norm_num) le_rfl hR hs)).toOpenSet := by
        have hmem : (horizShearSeg lam s).dualHourglass
            (horizShearSeg_nonvert_of_avoid (by norm_num) le_rfl hR hs) ∈
            geomBaseDoubleWedges (1 / 4) (by norm_num) le_rfl hR := by
          simp only [geomBaseDoubleWedges, List.mem_cons, List.mem_map, List.mem_attach, true_and,
            Subtype.exists]
          exact Or.inr ⟨s, hs, rfl⟩
        simpa [DoubleWedge.toMixedSet_hourglass (Segment2D.dualHourglass_kind _ _)] using
          hp _ hmem
      have hdisj := (Segment2D.mem_dualHourglass_open_iff_avoids _ _ p).1 hpH
      rw [Set.disjoint_left]
      intro q hqL hqS
      exact Set.disjoint_left.1 hdisj ((mem_horizUnshearLine_iff lam _ q).1 hqL)
        ((horizShearPt_mem_closed_iff lam s q).2 hqS)
    exact (stabAvoid_iff_geomBase hR).1 ⟨ℓ, fun s hs ↦ by
      simp only [List.mem_singleton] at hs; subst hs; exact hStab, hAv⟩
  · exact geomBase_imp_doubleWedgeMixed (by norm_num) le_rfl hR

/-- Exact equivalence for **Corollary 5.5 (closed formulation)**: with `ε = 1/8`, the 1-bowtie
sheared dual double-wedge arrangement has a common point in `DoubleWedgeIntersection` iff
`GeomBase U` holds. -/
theorem doubleWedgeClosed_iff_geomBase {U : List (ℕ × Fin 3)} {X : ℕ} {R₀ R₁ R₂ : List ℕ}
    (hR : ValidGeomRows U X R₀ R₁ R₂) :
    DoubleWedgeIntersection (geomBaseDoubleWedges (1 / 8) (by norm_num) (by norm_num) hR) ↔
      GeomBase U := by
  constructor
  · rintro ⟨p, hp⟩
    set lam : ℝ := (X : ℝ) + 3
    set ℓ : Line2D := horizUnshearLine lam (dualLine p).toLine2D
    have hStab : ℓ.Pierces (geomBaseStabSeg X).toClosedSet := by
      have hpB := hp _ List.mem_cons_self
      obtain ⟨r, hrL, hrS⟩ := (Segment2D.mem_dualBowtie_iff_pierces _ _ p).1 hpB
      set q : Pt := mkPt (r 0 - lam * r 1) (r 1)
      have hqr : horizShearPt lam q = r := by
        apply pt_ext
        · simp only [horizShearPt, q, mkPt_zero, mkPt_one]; ring
        · simp only [horizShearPt, q, mkPt_one]
      rw [← hqr] at hrL hrS
      exact ⟨q, (mem_horizUnshearLine_iff lam _ q).2 hrL,
        (horizShearPt_mem_closed_iff lam _ q).1 hrS⟩
    obtain ⟨qs, hqsL, hqsS⟩ := hStab
    have hqsL' : ℓ.a * qs 0 + ℓ.b * qs 1 = ℓ.c := (Line2D.mem_toSet_iff _ _).1 hqsL
    obtain ⟨hqs0L, hqs0R, hqs1⟩ := (mem_mkHorizSeg_closed_iff _ qs).1 hqsS
    have hAvOpen : ∀ s ∈ geomBaseAvoidSegs (1 / 8) (by norm_num) (by norm_num) hR,
        Disjoint ℓ.toSet s.toOpenSet := by
      intro s hs
      have hpH : p ∈ ((horizShearSeg lam s).dualHourglass
          (horizShearSeg_nonvert_of_avoid (by norm_num) (by norm_num) hR hs)).toSet := by
        have hmem : (horizShearSeg lam s).dualHourglass
            (horizShearSeg_nonvert_of_avoid (by norm_num) (by norm_num) hR hs) ∈
            geomBaseDoubleWedges (1 / 8) (by norm_num) (by norm_num) hR := by
          simp only [geomBaseDoubleWedges, List.mem_cons, List.mem_map, List.mem_attach, true_and,
            Subtype.exists]
          exact Or.inr ⟨s, hs, rfl⟩
        exact hp _ hmem
      rcases mem_dualHourglass_closed_imp _ _ hpH with hdisj | ⟨hpS, hqS⟩
      · rw [Set.disjoint_left]
        intro q hqL hqO
        exact Set.disjoint_left.1 hdisj ((mem_horizUnshearLine_iff lam _ q).1 hqL)
          ((horizShearPt_mem_open_iff lam s q).2 hqO)
      · exfalso
        have hsp : s.p ∈ ℓ.toSet := (mem_horizUnshearLine_iff lam _ s.p).2 hpS
        have hsq : s.q ∈ ℓ.toSet := (mem_horizUnshearLine_iff lam _ s.q).2 hqS
        simp only [Line2D.mem_toSet_iff] at hsp hsq
        simp only [geomBaseAvoidSegs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          at hs
        rcases hs with (((rfl | rfl) | h0) | h1) | h2
        · simp only [geomBaseLeftWall, mkPt_zero, mkPt_one] at hsp hsq
          have hb0 : ℓ.b = 0 := by linarith
          have ha_ne : ℓ.a ≠ 0 := ℓ.nondegenerate.resolve_right (not_not.2 hb0)
          have hq0 : ℓ.a * qs 0 = 0 := by rw [hb0] at hsp hqsL'; linarith
          exact absurd (mul_eq_zero.1 hq0 |>.resolve_left ha_ne) (by linarith)
        · simp only [geomBaseRightWall, mkPt_zero, mkPt_one] at hsp hsq
          have hb0 : ℓ.b = 0 := by linarith
          have ha_ne : ℓ.a ≠ 0 := ℓ.nondegenerate.resolve_right (not_not.2 hb0)
          have hq0 : ℓ.a * (qs 0 - ((X : ℝ) + 1)) = 0 := by rw [hb0] at hsp hqsL'; linarith
          exact absurd (mul_eq_zero.1 hq0 |>.resolve_left ha_ne) (by linarith)
        · obtain ⟨hy1, hy2, hlt, _⟩ := (rowAvoidSegs_point_props (1 / 8) (by norm_num) (by norm_num)
            X 0 R₀ hR.sorted₀ hR.bd₀).1 s h0
          rw [hy1] at hsp; rw [hy2] at hsq
          have ha0 : ℓ.a = 0 := by
            have : ℓ.a * (s.q 0 - s.p 0) = 0 := by linarith
            exact (mul_eq_zero.1 this).resolve_right (by linarith)
          have hb_ne : ℓ.b ≠ 0 := ℓ.nondegenerate.resolve_left (not_not.2 ha0)
          have : ℓ.b * (1 / 2) = 0 := by rw [ha0, hqs1] at hqsL'; rw [ha0] at hsp; linarith
          exact hb_ne (by linarith)
        · obtain ⟨hy1, hy2, hlt, _⟩ := (rowAvoidSegs_point_props (1 / 8) (by norm_num) (by norm_num)
            X 1 R₁ hR.sorted₁ hR.bd₁).1 s h1
          rw [hy1] at hsp; rw [hy2] at hsq
          have ha0 : ℓ.a = 0 := by
            have : ℓ.a * (s.q 0 - s.p 0) = 0 := by linarith
            exact (mul_eq_zero.1 this).resolve_right (by linarith)
          have hb_ne : ℓ.b ≠ 0 := ℓ.nondegenerate.resolve_left (not_not.2 ha0)
          have : ℓ.b * (1 / 2) = 0 := by rw [ha0, hqs1] at hqsL'; rw [ha0] at hsp; linarith
          exact hb_ne (by linarith)
        · obtain ⟨hy1, hy2, hlt, _⟩ := (rowAvoidSegs_point_props (1 / 8) (by norm_num) (by norm_num)
            X 2 R₂ hR.sorted₂ hR.bd₂).1 s h2
          rw [hy1] at hsp; rw [hy2] at hsq
          have ha0 : ℓ.a = 0 := by
            have : ℓ.a * (s.q 0 - s.p 0) = 0 := by linarith
            exact (mul_eq_zero.1 this).resolve_right (by linarith)
          have hb_ne : ℓ.b ≠ 0 := ℓ.nondegenerate.resolve_left (not_not.2 ha0)
          have : ℓ.b * (3 / 2) = 0 := by rw [ha0, hqs1] at hqsL'; rw [ha0] at hsp; linarith
          exact hb_ne (by linarith)
    exact stabAvoidOpen_imp_geomBase hR ⟨qs, hqsL, hqsS⟩ hAvOpen
  · intro hG
    obtain ⟨p, hp⟩ := geomBase_imp_doubleWedgeMixed (ε := 1 / 8) (by norm_num) (by norm_num) hR hG
    refine ⟨p, fun d hd ↦ ?_⟩
    have h1 := hp d hd
    cases hk : d.kind with
    | bowtie => simpa [DoubleWedge.toMixedSet_bowtie hk] using h1
    | hourglass =>
      have hopen : p ∈ d.toOpenSet := by simpa [DoubleWedge.toMixedSet_hourglass hk] using h1
      rw [DoubleWedge.mem_toOpenSet_hourglass_iff d hk] at hopen
      rw [DoubleWedge.mem_toSet_hourglass_iff d hk]
      rcases hopen with h | h
      · exact Or.inl h.le
      · exact Or.inr h.le

/-! ### Part 4: Elementary Subquadratic Asymptotic Composition Bound -/

private theorem sq_le_sixteen_mul_two_pow : ∀ k : ℕ, 1 ≤ k → k ^ 2 ≤ 16 * 2 ^ (k - 1) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    rcases k with _ | _ | _ | k
    · norm_num
    · norm_num
    · norm_num
    · have hih : (k + 3) ^ 2 ≤ 16 * 2 ^ (k + 2) := by
        simpa [Nat.add_assoc] using ih (by omega)
      have hpow : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [pow_succ, mul_comm]
      have hstep : (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := by nlinarith
      calc (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := hstep
        _ ≤ 2 * (16 * 2 ^ (k + 2)) := by omega
        _ = 16 * 2 ^ (k + 3) := by rw [hpow]; ring

/-- Elementary bound `Nat.clog 2 (n + 2) ≤ 7 * n ^ (1 / 2)` for all `n ≥ 1`. -/
theorem clog_le_seven_sqrt (n : ℕ) (hn : 1 ≤ n) :
    (Nat.clog 2 (n + 2) : ℝ) ≤ 7 * (n : ℝ) ^ (1 / 2 : ℝ) := by
  set k := Nat.clog 2 (n + 2)
  have hk1 : 1 ≤ k := by
    by_contra h0; push Not at h0
    have hk0 : k = 0 := by omega
    have hle : n + 2 ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    rw [hk0] at hle; omega
  have hpow_lt : 2 ^ (k - 1) < n + 2 := by
    by_contra hge; push Not at hge
    have hcl : k ≤ k - 1 := Nat.clog_le_of_le_pow hge
    omega
  have hsq : k ^ 2 ≤ 48 * n := by
    have h1 := sq_le_sixteen_mul_two_pow k hk1
    have h2 : 2 ^ (k - 1) ≤ 3 * n := by omega
    calc k ^ 2 ≤ 16 * 2 ^ (k - 1) := h1
      _ ≤ 16 * (3 * n) := Nat.mul_le_mul_left 16 h2
      _ = 48 * n := by ring
  have hsqR : ((k : ℝ)) ^ 2 ≤ (7 * (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hrpow : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
    have h48 : ((k : ℝ)) ^ 2 ≤ 48 * (n : ℝ) := by exact_mod_cast hsq
    calc ((k : ℝ)) ^ 2 ≤ 48 * (n : ℝ) := h48
      _ ≤ 49 * (n : ℝ) := by linarith
      _ = (7 * (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by rw [mul_pow, hrpow]; ring
  nlinarith [sq_nonneg ((k : ℝ) - 7 * (n : ℝ) ^ (1 / 2 : ℝ)),
    Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 2 : ℝ)]

/-- Composing an `O(n log n)` reduction (mapping size `n` to size `≤ C₃ * n + C₄`) with an
`O(m ^ (2 - ε))` target algorithm yields an `O(n ^ (2 - δ))` source algorithm with
`δ = min ε (1 / 2) > 0`. -/
theorem subquad_compose_bound {ε : ℝ} (hε : 0 < ε) (C₁ C₂ C₃ C₄ : ℝ)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) :
    ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧
      ∀ (n m : ℕ), 1 ≤ n → (m : ℝ) ≤ C₃ * (n : ℝ) + C₄ →
        C₁ * (n : ℝ) * (Nat.clog 2 (n + 2) : ℝ) + C₂ * (m : ℝ) ^ (2 - ε) + C₁ ≤
          C * (n : ℝ) ^ (2 - δ) + C := by
  set δ : ℝ := min ε (1 / 2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  set K : ℝ := (C₃ + C₄ + 1) ^ (2 : ℝ)
  set C : ℝ := 7 * C₁ + 2 * C₂ * K + C₁ + 1
  have hK1 : 1 ≤ K := Real.one_le_rpow (by linarith) (by norm_num)
  have hK_nn : 0 ≤ K := by linarith
  refine ⟨δ, C, hδ, by positivity, fun n m hn hm ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by linarith
  have h1_le_pow : (1 : ℝ) ≤ (n : ℝ) ^ (2 - δ) := Real.one_le_rpow hn1 (by linarith)
  have hCKp_nn : 0 ≤ C₂ * K * (n : ℝ) ^ (2 - δ) := mul_nonneg (mul_nonneg hC₂ hK_nn) (by linarith)
  have hC2_le : C₂ ≤ C₂ * K * (n : ℝ) ^ (2 - δ) := by
    have h1 : 1 ≤ K * (n : ℝ) ^ (2 - δ) := by nlinarith
    have h2 : C₂ * 1 ≤ C₂ * (K * (n : ℝ) ^ (2 - δ)) := mul_le_mul_of_nonneg_left h1 hC₂
    linarith
  have hterm1 : C₁ * (n : ℝ) * (Nat.clog 2 (n + 2) : ℝ) ≤ 7 * C₁ * (n : ℝ) ^ (2 - δ) := by
    have hcl := clog_le_seven_sqrt n hn
    have hpow1 : (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
      calc (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) + (1 / 2 : ℝ)) :=
            (Real.rpow_add (by linarith : (0 : ℝ) < (n : ℝ)) (1 : ℝ) (1 / 2 : ℝ)).symm
        _ = (n : ℝ) ^ (3 / 2 : ℝ) := by norm_num
    have hpow2 : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ (2 - δ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    calc C₁ * (n : ℝ) * (Nat.clog 2 (n + 2) : ℝ)
        ≤ C₁ * (n : ℝ) * (7 * (n : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
      _ = 7 * C₁ * ((n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = 7 * C₁ * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [hpow1]
      _ ≤ 7 * C₁ * (n : ℝ) ^ (2 - δ) := by gcongr
  have hterm2 : C₂ * (m : ℝ) ^ (2 - ε) ≤ 2 * C₂ * K * (n : ℝ) ^ (2 - δ) := by
    by_cases he2 : 2 - ε ≤ 0
    · by_cases hm0 : m = 0
      · subst hm0
        have h0le1 : (0 : ℝ) ^ (2 - ε) ≤ 1 := by
          rcases lt_or_eq_of_le he2 with hlt | heq
          · rw [Real.zero_rpow hlt.ne]; norm_num
          · rw [heq, Real.rpow_zero]
        have hstep : C₂ * (0 : ℝ) ^ (2 - ε) ≤ C₂ := by
          simpa using mul_le_mul_of_nonneg_left h0le1 hC₂
        simp only [Nat.cast_zero]; linarith
      · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
        have hle1 : (m : ℝ) ^ (2 - ε) ≤ 1 := by
          calc (m : ℝ) ^ (2 - ε) ≤ (m : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 he2
            _ = 1 := Real.rpow_zero _
        have hstep : C₂ * (m : ℝ) ^ (2 - ε) ≤ C₂ := by
          simpa using mul_le_mul_of_nonneg_left hle1 hC₂
        linarith
    · push Not at he2
      have hm_le : (m : ℝ) ≤ (C₃ + C₄ + 1) * (n : ℝ) := by nlinarith
      have hbase_nn : 0 ≤ C₃ + C₄ + 1 := by linarith
      have h1 : (m : ℝ) ^ (2 - ε) ≤ ((C₃ + C₄ + 1) * (n : ℝ)) ^ (2 - ε) :=
        Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le he2.le
      rw [Real.mul_rpow hbase_nn hn0] at h1
      have h2 : (C₃ + C₄ + 1) ^ (2 - ε) ≤ K :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h3 : (n : ℝ) ^ (2 - ε) ≤ (n : ℝ) ^ (2 - δ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have h4 : (m : ℝ) ^ (2 - ε) ≤ K * (n : ℝ) ^ (2 - δ) := by
        calc (m : ℝ) ^ (2 - ε) ≤ (C₃ + C₄ + 1) ^ (2 - ε) * (n : ℝ) ^ (2 - ε) := h1
          _ ≤ K * (n : ℝ) ^ (2 - δ) :=
            mul_le_mul h2 h3 (Real.rpow_nonneg hn0 _) hK_nn
      have h5 : C₂ * (m : ℝ) ^ (2 - ε) ≤ C₂ * (K * (n : ℝ) ^ (2 - δ)) :=
        mul_le_mul_of_nonneg_left h4 hC₂
      linarith
  have hC1_le : C₁ ≤ C := by dsimp only [C]; linarith [mul_nonneg hC₂ hK_nn]
  have h1_nn : 0 ≤ (C₁ + 1) * (n : ℝ) ^ (2 - δ) := by positivity
  calc C₁ * (n : ℝ) * (Nat.clog 2 (n + 2) : ℝ) + C₂ * (m : ℝ) ^ (2 - ε) + C₁
      ≤ 7 * C₁ * (n : ℝ) ^ (2 - δ) + 2 * C₂ * K * (n : ℝ) ^ (2 - δ) + C := by linarith
    _ ≤ (7 * C₁ + 2 * C₂ * K + C₁ + 1) * (n : ℝ) ^ (2 - δ) + C := by linarith
    _ = C * (n : ℝ) ^ (2 - δ) + C := rfl

end Papers.arxiv_2604_23330

end
