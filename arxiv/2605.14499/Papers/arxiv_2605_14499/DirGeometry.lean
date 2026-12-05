module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajiv Raman, Siddhartha Sarkar, Jatin
   Yadav, "Hitting Axis-Parallel Segments with Weighted Points", arXiv:2605.14499,
   https://arxiv.org/abs/2605.14499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14499.StochasticDom

/-!
# Oriented 2D Segment Geometry and Multi-Orientation Instances (Section 4)

Formalizes 2D orientation vectors, oriented line segments, `d`-orientation Hitting Set instances,
oriented line orderings, and single-orientation systematic rounding used in Section 4 of
Rajiv Raman, Siddhartha Sarkar, and Jatin Yadav, "Hitting Axis-Parallel Segments with Weighted
Points" (`arXiv:2605.14499`).

## Main definitions

- `Dir2D`, `DirSeg`: nonzero 2D direction vectors and closed segments along an orientation.
- `DOrientInstance`: weighted Hitting Set instance for `d ≥ 2` distinct orientations.
- `dirOffsets`, `dirLinePts`, `dirRoundSelect`: oriented line decomposition and rounding.

## Main results

- `Dir2D.eq_of_perp_eq_of_nonparallel`: non-parallel lines meet in at most one point.
- `DOrientInstance.exists_lpOpt`, `DOrientInstance.lpOpt_le_optCost`: LP attainment & lower bound.
- `dirRoundSelect_hits_seg`: deterministic coverage of all segments along orientation `d`.
-/

public section

namespace Papers.arxiv_2605_14499

open scoped BigOperators
open Set

/-! ### 1. Oriented 2D Geometry & `d`-Orientation Instances -/

/-- A nonzero direction vector `(dx, dy)` in `ℝ²` defining an orientation `θ`. -/
@[ext]
structure Dir2D where
  /-- Horizontal component of the direction vector. -/
  dx : ℝ
  /-- Vertical component of the direction vector. -/
  dy : ℝ
  /-- The direction vector is nonzero. -/
  ne_zero : dx ≠ 0 ∨ dy ≠ 0

/-- Squared Euclidean norm `dx² + dy²` of a direction vector. -/
def Dir2D.normSq (d : Dir2D) : ℝ := d.dx ^ 2 + d.dy ^ 2

theorem Dir2D.normSq_pos (d : Dir2D) : 0 < d.normSq := by
  unfold Dir2D.normSq
  rcases d.ne_zero with h | h
  · have : 0 < d.dx ^ 2 := sq_pos_of_ne_zero h
    linarith [sq_nonneg d.dy]
  · have : 0 < d.dy ^ 2 := sq_pos_of_ne_zero h
    linarith [sq_nonneg d.dx]

/-- Coordinate of `p` parallel to direction `d`: `p.1 * d.dx + p.2 * d.dy`. -/
def Dir2D.para (d : Dir2D) (p : ℝ × ℝ) : ℝ := p.1 * d.dx + p.2 * d.dy

/-- Coordinate of `p` perpendicular to direction `d`: `-p.1 * d.dy + p.2 * d.dx`.
Points on the same line of orientation `d` have equal `perp d`. -/
def Dir2D.perp (d : Dir2D) (p : ℝ × ℝ) : ℝ := -p.1 * d.dy + p.2 * d.dx

/-- Inverse orthogonal-frame map recovering a point in `ℝ²` from `(perp, para)` coordinates. -/
noncomputable def Dir2D.fromFrame (d : Dir2D) (c t : ℝ) : ℝ × ℝ :=
  ((t * d.dx - c * d.dy) / d.normSq, (t * d.dy + c * d.dx) / d.normSq)

theorem Dir2D.fromFrame_perp_para (d : Dir2D) (p : ℝ × ℝ) :
    d.fromFrame (d.perp p) (d.para p) = p := by
  have hpos : d.normSq ≠ 0 := ne_of_gt d.normSq_pos
  unfold Dir2D.fromFrame Dir2D.perp Dir2D.para Dir2D.normSq at *
  ext
  · field_simp [hpos]; ring
  · field_simp [hpos]; ring

theorem Dir2D.perp_fromFrame (d : Dir2D) (c t : ℝ) : d.perp (d.fromFrame c t) = c := by
  have hpos : d.normSq ≠ 0 := ne_of_gt d.normSq_pos
  unfold Dir2D.fromFrame Dir2D.perp Dir2D.normSq at *
  field_simp [hpos]; ring

theorem Dir2D.para_fromFrame (d : Dir2D) (c t : ℝ) : d.para (d.fromFrame c t) = t := by
  have hpos : d.normSq ≠ 0 := ne_of_gt d.normSq_pos
  unfold Dir2D.fromFrame Dir2D.para Dir2D.normSq at *
  field_simp [hpos]; ring

/-- Two non-parallel lines intersect in at most one point (`main.tex:779-781`). -/
theorem Dir2D.eq_of_perp_eq_of_nonparallel {d₁ d₂ : Dir2D}
    (hnp : d₁.dx * d₂.dy ≠ d₁.dy * d₂.dx) {p q : ℝ × ℝ}
    (h1 : d₁.perp p = d₁.perp q) (h2 : d₂.perp p = d₂.perp q) : p = q := by
  unfold Dir2D.perp at h1 h2
  have hdet : d₁.dx * d₂.dy - d₁.dy * d₂.dx ≠ 0 := sub_ne_zero.mpr hnp
  have hx : (p.1 - q.1) * (d₁.dx * d₂.dy - d₁.dy * d₂.dx) = 0 := by
    have eq1 : -(p.1 - q.1) * d₁.dy + (p.2 - q.2) * d₁.dx = 0 := by linarith
    have eq2 : -(p.1 - q.1) * d₂.dy + (p.2 - q.2) * d₂.dx = 0 := by linarith
    linear_combination d₂.dx * eq1 - d₁.dx * eq2
  have hy : (p.2 - q.2) * (d₁.dx * d₂.dy - d₁.dy * d₂.dx) = 0 := by
    have eq1 : -(p.1 - q.1) * d₁.dy + (p.2 - q.2) * d₁.dx = 0 := by linarith
    have eq2 : -(p.1 - q.1) * d₂.dy + (p.2 - q.2) * d₂.dx = 0 := by linarith
    linear_combination d₂.dy * eq1 - d₁.dy * eq2
  have hpx : p.1 = q.1 := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right hdet)
  have hpy : p.2 = q.2 := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right hdet)
  exact Prod.ext hpx hpy

/-- A closed line segment along orientation `dir`, on line `perp dir p = offset`, with parallel
coordinate in `[lo, hi]`. -/
@[ext]
structure DirSeg where
  /-- Orientation of the segment. -/
  dir : Dir2D
  /-- Perpendicular offset identifying the supporting line. -/
  offset : ℝ
  /-- Lower endpoint in the parallel coordinate. -/
  lo : ℝ
  /-- Upper endpoint in the parallel coordinate. -/
  hi : ℝ
  /-- Validity `lo ≤ hi`. -/
  le : lo ≤ hi

/-- Point-segment incidence for an oriented segment `s`. -/
def DirSeg.contains (s : DirSeg) (p : ℝ × ℝ) : Prop :=
  s.dir.perp p = s.offset ∧ s.lo ≤ s.dir.para p ∧ s.dir.para p ≤ s.hi

/-- Characterization of `DirSeg.contains`. -/
theorem DirSeg.contains_iff (s : DirSeg) (p : ℝ × ℝ) :
    s.contains p ↔ s.dir.perp p = s.offset ∧ s.lo ≤ s.dir.para p ∧ s.dir.para p ≤ s.hi := Iff.rfl

/-- Weighted Hitting Set instance for segments of `d ≥ 2` distinct orientations
(`main.tex`, Section 4). -/
structure DOrientInstance where
  /-- Number of distinct orientations (`d ≥ 2`). -/
  d : ℕ
  /-- At least two orientations. -/
  hd : 2 ≤ d
  /-- The `d` orientation vectors `θ_1, ..., θ_d`. -/
  dirs : Fin d → Dir2D
  /-- Distinct orientations are pairwise non-parallel. -/
  dirs_nonparallel : ∀ i j : Fin d, i ≠ j →
    (dirs i).dx * (dirs j).dy ≠ (dirs i).dy * (dirs j).dx
  /-- Finite candidate point set `P ⊆ ℝ²`. -/
  points : Finset (ℝ × ℝ)
  /-- Point weights `w : ℝ² → ℝ`. -/
  weight : (ℝ × ℝ) → ℝ
  /-- Weights are nonnegative on `P`. -/
  weight_nonneg : ∀ p ∈ points, 0 ≤ weight p
  /-- Family `S^{(r)}` of segments of orientation `θ_r`. -/
  segs : Fin d → Finset DirSeg
  /-- Every segment in `S^{(r)}` has orientation `θ_r`. -/
  segs_dir : ∀ r : Fin d, ∀ s ∈ segs r, s.dir = dirs r
  /-- Every segment contains at least one candidate point of `P`. -/
  segs_nonempty : ∀ r : Fin d, ∀ s ∈ segs r, ∃ p ∈ points, s.contains p

namespace DOrientInstance

/-- Validity of a hitting set `Q` for a `d`-orientation instance. -/
def IsHittingSet (inst : DOrientInstance) (Q : Finset (ℝ × ℝ)) : Prop :=
  Q ⊆ inst.points ∧ ∀ r : Fin inst.d, ∀ s ∈ inst.segs r, ∃ p ∈ Q, s.contains p

theorem isHittingSet_iff (inst : DOrientInstance) (Q : Finset (ℝ × ℝ)) :
    inst.IsHittingSet Q ↔
      Q ⊆ inst.points ∧ ∀ r : Fin inst.d, ∀ s ∈ inst.segs r, ∃ p ∈ Q, s.contains p := Iff.rfl

/-- Total weight of a point subset `Q`. -/
def setWeight (inst : DOrientInstance) (Q : Finset (ℝ × ℝ)) : ℝ :=
  ∑ p ∈ Q, inst.weight p

theorem setWeight_eq (inst : DOrientInstance) (Q : Finset (ℝ × ℝ)) :
    inst.setWeight Q = ∑ p ∈ Q, inst.weight p := by
  rfl

theorem setWeight_nonneg (inst : DOrientInstance) {Q : Finset (ℝ × ℝ)} (hQ : Q ⊆ inst.points) :
    0 ≤ inst.setWeight Q :=
  Finset.sum_nonneg fun p hp => inst.weight_nonneg p (hQ hp)

theorem setWeight_mono (inst : DOrientInstance) {Q₁ Q₂ : Finset (ℝ × ℝ)}
    (hsub : Q₁ ⊆ Q₂) (hQ₂ : Q₂ ⊆ inst.points) :
    inst.setWeight Q₁ ≤ inst.setWeight Q₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => inst.weight_nonneg p (hQ₂ hp)

theorem setWeight_union_le (inst : DOrientInstance) {Q₁ Q₂ : Finset (ℝ × ℝ)}
    (h₁ : Q₁ ⊆ inst.points) :
    inst.setWeight (Q₁ ∪ Q₂) ≤ inst.setWeight Q₁ + inst.setWeight Q₂ := by
  classical
  have hu := Finset.sum_union_inter (s₁ := Q₁) (s₂ := Q₂) (f := inst.weight)
  have hinter : 0 ≤ ∑ p ∈ Q₁ ∩ Q₂, inst.weight p :=
    Finset.sum_nonneg fun p hp => inst.weight_nonneg p (h₁ (Finset.mem_of_mem_inter_left hp))
  simp only [setWeight_eq]
  linarith

/-- Optimal integral hitting-set weight `OPT`. -/
noncomputable def optCost (inst : DOrientInstance) : ℝ :=
  sInf (inst.setWeight '' {Q : Finset (ℝ × ℝ) | inst.IsHittingSet Q})

theorem exists_optHittingSet (inst : DOrientInstance) :
    ∃ Q : Finset (ℝ × ℝ), inst.IsHittingSet Q ∧ inst.setWeight Q = inst.optCost := by
  classical
  let S := inst.points.powerset.filter fun Q => inst.IsHittingSet Q
  have hSne : S.Nonempty := ⟨inst.points, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), ⟨Finset.Subset.refl _, inst.segs_nonempty⟩⟩⟩
  obtain ⟨Q₀, hQ₀S, hmin⟩ := S.exists_min_image inst.setWeight hSne
  have hQ₀ : inst.IsHittingSet Q₀ := (Finset.mem_filter.mp hQ₀S).2
  refine ⟨Q₀, hQ₀, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨inst.setWeight Q₀, Q₀, hQ₀, rfl⟩ ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact hmin Q (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQ.1, hQ⟩)
  · exact csInf_le ⟨0, by rintro _ ⟨Q, hQ, rfl⟩; exact inst.setWeight_nonneg hQ.1⟩ ⟨Q₀, hQ₀, rfl⟩

/-- Feasibility for the natural LP relaxation (`main.tex:750-754`). -/
def IsLPFeasible (inst : DOrientInstance) (x : (ℝ × ℝ) → ℝ) : Prop :=
  (∀ p ∈ inst.points, 0 ≤ x p ∧ x p ≤ 1) ∧
    ∀ r : Fin inst.d, ∀ s ∈ inst.segs r, 1 ≤ segSum inst.points s.contains x

theorem isLPFeasible_iff (inst : DOrientInstance) (x : (ℝ × ℝ) → ℝ) :
    inst.IsLPFeasible x ↔
      (∀ p ∈ inst.points, 0 ≤ x p ∧ x p ≤ 1) ∧
        ∀ r : Fin inst.d, ∀ s ∈ inst.segs r, 1 ≤ segSum inst.points s.contains x := Iff.rfl

/-- LP objective value `∑_{p ∈ P} w(p) x_p`. -/
def lpValue (inst : DOrientInstance) (x : (ℝ × ℝ) → ℝ) : ℝ :=
  ∑ p ∈ inst.points, inst.weight p * x p

theorem lpValue_eq (inst : DOrientInstance) (x : (ℝ × ℝ) → ℝ) :
    inst.lpValue x = ∑ p ∈ inst.points, inst.weight p * x p := by
  rfl

theorem isLPFeasible_indicator (inst : DOrientInstance) {Q : Finset (ℝ × ℝ)}
    (hQ : inst.IsHittingSet Q) :
    inst.IsLPFeasible (fun p => if p ∈ Q then 1 else 0) := by
  classical
  refine ⟨fun _ _ => by dsimp only; split_ifs <;> norm_num, fun r s hs => ?_⟩
  rw [segSum_eq_sum_filter]
  obtain ⟨p₀, hp₀Q, hp₀s⟩ := hQ.2 r s hs
  have hmem : p₀ ∈ inst.points.filter (fun p => s.contains p) :=
    Finset.mem_filter.mpr ⟨hQ.1 hp₀Q, hp₀s⟩
  calc (1 : ℝ) = if p₀ ∈ Q then 1 else 0 := by simp [hp₀Q]
    _ ≤ ∑ p ∈ inst.points with s.contains p, if p ∈ Q then 1 else 0 :=
        Finset.single_le_sum (f := fun p => if p ∈ Q then (1 : ℝ) else 0)
          (fun p _ => by split_ifs <;> norm_num) hmem

/-- Optimal LP value `LP`. -/
noncomputable def lpOpt (inst : DOrientInstance) : ℝ :=
  sInf (inst.lpValue '' {x : (ℝ × ℝ) → ℝ | inst.IsLPFeasible x})

/-- Attainment of `lpOpt` via compactness of `[0, 1]^P`. -/
theorem exists_lpOpt (inst : DOrientInstance) :
    ∃ x : (ℝ × ℝ) → ℝ, inst.IsLPFeasible x ∧ inst.lpValue x = inst.lpOpt := by
  classical
  let K : Set (inst.points → ℝ) :=
    Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) ∩
      ⋂ (r : Fin inst.d), ⋂ s ∈ inst.segs r,
        {v : inst.points → ℝ |
          1 ≤ ∑ p : inst.points, if s.contains p.1 then v p else 0}
  have hK_compact : IsCompact K := by
    refine (isCompact_univ_pi fun _ => isCompact_Icc).inter_right ?_
    refine isClosed_iInter fun r => isClosed_biInter fun s _ => ?_
    have hcont : Continuous (fun v : inst.points → ℝ =>
        ∑ p : inst.points, if s.contains p.1 then v p else 0) := by
      have heq : (fun v : inst.points → ℝ =>
          ∑ p : inst.points, if s.contains p.1 then v p else 0) =
          fun v => ∑ p ∈ Finset.univ.filter (fun p : inst.points => s.contains p.1), v p := by
        funext v; rw [Finset.sum_filter]
      rw [heq]; fun_prop
    exact isClosed_le continuous_const hcont
  have hK_ne : K.Nonempty := by
    refine ⟨fun _ => 1, Set.mem_inter (fun _ _ => ⟨zero_le_one, le_rfl⟩) ?_⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro r s hs
    obtain ⟨p₀, hp₀P, hp₀s⟩ := inst.segs_nonempty r s hs
    calc (1 : ℝ) = if s.contains p₀ then 1 else 0 := by simp [hp₀s]
      _ ≤ ∑ p : inst.points, if s.contains p.1 then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun p : inst.points => if s.contains p.1 then (1 : ℝ) else 0)
            (fun p _ => by split_ifs <;> norm_num) (Finset.mem_univ ⟨p₀, hp₀P⟩)
  let obj : (inst.points → ℝ) → ℝ := fun v => ∑ p : inst.points, inst.weight p.1 * v p
  have hobj_cont : Continuous obj := by fun_prop
  obtain ⟨v₀, hv₀K, hv₀min⟩ := hK_compact.exists_isMinOn hK_ne hobj_cont.continuousOn
  let extFn : (inst.points → ℝ) → (ℝ × ℝ) → ℝ :=
    fun v p => if h : p ∈ inst.points then v ⟨p, h⟩ else 0
  have hseg_sum_eq (v : inst.points → ℝ) (P : (ℝ × ℝ) → Prop) :
      segSum inst.points P (extFn v) = ∑ p : inst.points, if P p.1 then v p else 0 := by
    rw [segSum_eq_sum_ite, ← Finset.sum_attach inst.points]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [extFn, p.2]
  have hobj_eq (v : inst.points → ℝ) : inst.lpValue (extFn v) = obj v := by
    rw [lpValue_eq, ← Finset.sum_attach inst.points]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [extFn, p.2]
  have hfeas0 : inst.IsLPFeasible (extFn v₀) := by
    refine ⟨fun p hp => ?_, fun r s hs => ?_⟩
    · simp only [extFn, dite_eq_left hp]
      exact hv₀K.1 ⟨p, hp⟩ (Set.mem_univ _)
    · rw [hseg_sum_eq]
      have h := hv₀K.2
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at h
      exact h r s hs
  refine ⟨extFn v₀, hfeas0, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨inst.lpValue (extFn v₀), extFn v₀, hfeas0, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    let vx : inst.points → ℝ := fun p => x p.1
    have hvxK : vx ∈ K := by
      refine Set.mem_inter (fun p _ => hx.1 p.1 p.2) ?_
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro r s hs
      have h := hx.2 r s hs
      rw [segSum_eq_sum_ite, ← Finset.sum_attach inst.points] at h
      exact h
    have hval_eq : inst.lpValue x = obj vx := by
      rw [lpValue_eq, ← Finset.sum_attach inst.points]; rfl
    rw [hobj_eq, hval_eq]
    exact hv₀min hvxK
  · exact csInf_le ⟨0, by
      rintro _ ⟨x, hx, rfl⟩
      exact Finset.sum_nonneg fun p hp => mul_nonneg (inst.weight_nonneg p hp) (hx.1 p hp).1⟩
      ⟨extFn v₀, hfeas0, rfl⟩

theorem lpOpt_le_optCost (inst : DOrientInstance) : inst.lpOpt ≤ inst.optCost := by
  classical
  obtain ⟨Q, hQ, hQval⟩ := inst.exists_optHittingSet
  have hfeas := inst.isLPFeasible_indicator hQ
  have hval_eq : inst.lpValue (fun p => if p ∈ Q then 1 else 0) = inst.setWeight Q := by
    rw [lpValue_eq, setWeight_eq]
    have h1 : ∑ p ∈ inst.points, inst.weight p * (if p ∈ Q then (1 : ℝ) else 0) =
        ∑ p ∈ inst.points with p ∈ Q, inst.weight p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    rw [h1]
    congr 1; ext p; simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hQ.1 h, h⟩⟩
  have hle : inst.lpOpt ≤ inst.lpValue (fun p => if p ∈ Q then 1 else 0) :=
    csInf_le ⟨0, by
      rintro _ ⟨x, hx, rfl⟩
      exact Finset.sum_nonneg fun p hp => mul_nonneg (inst.weight_nonneg p hp) (hx.1 p hp).1⟩
      ⟨_, hfeas, rfl⟩
  linarith

end DOrientInstance

/-! ### 2. Oriented Line Orderings & Primary-Orientation Rounding -/

/-- Distinct line offsets `perp d p` for points `p ∈ P`. -/
noncomputable def dirOffsets (d : Dir2D) (P : Finset (ℝ × ℝ)) : Finset ℝ := by
  classical
  exact P.image d.perp

theorem mem_dirOffsets {d : Dir2D} {P : Finset (ℝ × ℝ)} {c : ℝ} :
    c ∈ dirOffsets d P ↔ ∃ p ∈ P, d.perp p = c := by
  classical
  unfold dirOffsets; simp

theorem mem_dirOffsets_of_mem {d : Dir2D} {P : Finset (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ P) :
    d.perp p ∈ dirOffsets d P :=
  mem_dirOffsets.mpr ⟨p, hp, rfl⟩

/-- Fiberwise summation over line offsets `dirOffsets d P`. -/
theorem sum_dirOffsets_fiberwise (d : Dir2D) (P : Finset (ℝ × ℝ)) (f : (ℝ × ℝ) → ℝ) :
    ∑ c ∈ dirOffsets d P, ∑ p ∈ P with d.perp p = c, f p = ∑ p ∈ P, f p := by
  classical
  unfold dirOffsets
  exact Finset.sum_fiberwise_of_maps_to (fun _ hp => Finset.mem_image_of_mem _ hp) _

/-- Points of `P` on the `d`-line with perpendicular offset `c`, sorted by `d.para`. -/
noncomputable def dirLinePts (d : Dir2D) (P : Finset (ℝ × ℝ)) (c : ℝ) : List (ℝ × ℝ) := by
  classical
  exact (((P.filter fun p => d.perp p = c).image d.para).sort (· ≤ ·)).map fun t => d.fromFrame c t

theorem mem_dirLinePts {d : Dir2D} {P : Finset (ℝ × ℝ)} {c : ℝ} {p : ℝ × ℝ} :
    p ∈ dirLinePts d P c ↔ p ∈ P ∧ d.perp p = c := by
  classical
  unfold dirLinePts
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨t, ⟨q, ⟨hqP, hqc⟩, rfl⟩, rfl⟩
    have hqeq : d.fromFrame c (d.para q) = q := by rw [← hqc, d.fromFrame_perp_para]
    exact ⟨by rw [hqeq]; exact hqP, d.perp_fromFrame c (d.para q)⟩
  · rintro ⟨hpP, hpc⟩
    exact ⟨d.para p, ⟨p, ⟨hpP, hpc⟩, rfl⟩, by rw [← hpc, d.fromFrame_perp_para]⟩

theorem nodup_dirLinePts (d : Dir2D) (P : Finset (ℝ × ℝ)) (c : ℝ) :
    (dirLinePts d P c).Nodup := by
  classical
  unfold dirLinePts
  exact (Finset.sort_nodup _ _).map fun t₁ t₂ h => by
    have := congrArg d.para h
    rwa [d.para_fromFrame, d.para_fromFrame] at this

theorem dirLinePts_sorted (d : Dir2D) (P : Finset (ℝ × ℝ)) (c : ℝ) :
    (dirLinePts d P c).Pairwise (fun p q => d.para p ≤ d.para q) := by
  classical
  unfold dirLinePts
  refine List.pairwise_map.mpr ?_
  have hs := Finset.pairwise_sort
    ((P.filter fun p => d.perp p = c).image d.para) (· ≤ ·)
  exact hs.imp fun h => by rwa [d.para_fromFrame, d.para_fromFrame]

theorem dirLinePts_para_mono {d : Dir2D} {P : Finset (ℝ × ℝ)} {c : ℝ}
    {i j : Fin (dirLinePts d P c).length} (hij : i ≤ j) :
    d.para (dirLinePts d P c)[i] ≤ d.para (dirLinePts d P c)[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (dirLinePts_sorted d P c) i.val j.val i.isLt j.isLt hlt

/-- LP values restricted to `dirLinePts d P c`. -/
noncomputable def dirLineX (d : Dir2D) (P : Finset (ℝ × ℝ)) (x : (ℝ × ℝ) → ℝ) (c : ℝ) :
    Fin (dirLinePts d P c).length → ℝ :=
  fun i => x (dirLinePts d P c)[i]

/-- Evaluation of `dirLineX`. -/
theorem dirLineX_apply (d : Dir2D) (P : Finset (ℝ × ℝ)) (x : (ℝ × ℝ) → ℝ) (c : ℝ)
    (i : Fin (dirLinePts d P c).length) : dirLineX d P x c i = x (dirLinePts d P c)[i] := by
  rfl

/-- Points selected on a single `d`-line of offset `c` under shift `u`. -/
noncomputable def dirLineSelected (d : Dir2D) (P : Finset (ℝ × ℝ)) (x : (ℝ × ℝ) → ℝ)
    (c u : ℝ) : Finset (ℝ × ℝ) := by
  classical
  exact (lineSelect (dirLineX d P x c) u).image fun i => (dirLinePts d P c)[i]

/-- Points selected across all lines of orientation `d` given shift vector
`ω : dirOffsets d P → ℝ`. -/
noncomputable def dirRoundSelect (d : Dir2D) (P : Finset (ℝ × ℝ)) (x : (ℝ × ℝ) → ℝ)
    (ω : dirOffsets d P → ℝ) : Finset (ℝ × ℝ) := by
  classical
  exact Finset.univ.biUnion fun c : dirOffsets d P => dirLineSelected d P x c.1 (ω c)

theorem dirRoundSelect_subset (d : Dir2D) (P : Finset (ℝ × ℝ)) (x : (ℝ × ℝ) → ℝ)
    (ω : dirOffsets d P → ℝ) : dirRoundSelect d P x ω ⊆ P := by
  classical
  intro p hp
  simp only [dirRoundSelect, Finset.mem_biUnion, Finset.mem_univ, true_and, dirLineSelected,
    Finset.mem_image] at hp
  obtain ⟨_, i, _, rfl⟩ := hp
  exact (mem_dirLinePts.mp (List.getElem_mem i.isLt)).1

theorem mem_dirRoundSelect_iff (d : Dir2D) (P : Finset (ℝ × ℝ)) (x : (ℝ × ℝ) → ℝ)
    (ω : dirOffsets d P → ℝ) {p : ℝ × ℝ} (hp : p ∈ P) :
    p ∈ dirRoundSelect d P x ω ↔
      ∃ i : Fin (dirLinePts d P (d.perp p)).length,
        (dirLinePts d P (d.perp p))[i] = p ∧
        i ∈ lineSelect (dirLineX d P x (d.perp p)) (ω ⟨d.perp p, mem_dirOffsets_of_mem hp⟩) := by
  classical
  simp only [dirRoundSelect, Finset.mem_biUnion, Finset.mem_univ, true_and, dirLineSelected,
    Finset.mem_image]
  constructor
  · rintro ⟨⟨c, hc⟩, i, hi, heq⟩
    have hpc : d.perp p = c := by
      rw [← heq]
      exact (mem_dirLinePts.mp (List.getElem_mem i.isLt)).2
    subst hpc
    exact ⟨i, heq, hi⟩
  · rintro ⟨i, heq, hi⟩
    exact ⟨⟨d.perp p, mem_dirOffsets_of_mem hp⟩, i, hi, heq⟩

/-- Every segment of orientation `d` with LP mass `≥ 1` is hit deterministically by
`dirRoundSelect d P x ω`. -/
theorem dirRoundSelect_hits_seg (d : Dir2D) (P : Finset (ℝ × ℝ)) {x : (ℝ × ℝ) → ℝ}
    {s : DirSeg} (hdir : s.dir = d) (hs_ne : ∃ p ∈ P, s.contains p)
    (hs_lp : 1 ≤ segSum P s.contains x) (ω : dirOffsets d P → ℝ) :
    ∃ p ∈ dirRoundSelect d P x ω, s.contains p := by
  classical
  let L := dirLinePts d P s.offset
  let S : Finset (Fin L.length) := Finset.univ.filter fun i => s.contains L[i]
  have hSne : S.Nonempty := by
    obtain ⟨p₀, hp₀P, hp₀s⟩ := hs_ne
    have hmem : p₀ ∈ L := mem_dirLinePts.mpr ⟨hp₀P, hdir ▸ hp₀s.1⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀s⟩⟩
  let l := S.min' hSne
  let r := S.max' hSne
  have hlr : l ≤ r := Finset.min'_le S r (Finset.max'_mem S hSne)
  have hIcc : Finset.Icc l r = S := by
    ext i
    simp only [Finset.mem_Icc, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hli, hir⟩
      have hls := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hrs := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have hip : d.perp L[i] = s.offset := (mem_dirLinePts.mp (List.getElem_mem i.isLt)).2
      refine ⟨hdir.symm ▸ hip, ?_, ?_⟩
      · have h1 := hls.2.1; rw [hdir] at h1 ⊢
        exact le_trans h1 (dirLinePts_para_mono hli)
      · have h2 := hrs.2.2; rw [hdir] at h2 ⊢
        exact le_trans (dirLinePts_para_mono hir) h2
    · intro his
      exact ⟨Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩),
        Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩)⟩
  have hsum_eq : ∑ i ∈ Finset.Icc l r, dirLineX d P x s.offset i = segSum P s.contains x := by
    rw [hIcc, segSum_eq_sum_filter]
    have himg : S.image (fun i : Fin L.length => L[i]) = P.filter (fun p => s.contains p) := by
      ext p
      simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(mem_dirLinePts.mp (List.getElem_mem i.isLt)).1, hi⟩
      · rintro ⟨hpP, hps⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (mem_dirLinePts.mpr ⟨hpP, hdir ▸ hps.1⟩)
        exact ⟨⟨i, hi⟩, hps, rfl⟩
    rw [← himg]
    exact (Finset.sum_image (f := x) (g := fun i : Fin L.length => L[i]) fun i _ j _ hij =>
      Fin.ext ((List.Nodup.getElem_inj_iff (nodup_dirLinePts d P s.offset)).mp hij)).symm
  obtain ⟨p₀, hp₀P, hp₀s⟩ := hs_ne
  have hc_mem : s.offset ∈ dirOffsets d P := (hdir ▸ hp₀s.1) ▸ mem_dirOffsets_of_mem hp₀P
  obtain ⟨j, hj_sel, hlj, hjr⟩ :=
    lineSelect_hits_interval hlr (by linarith [hsum_eq]) (ω ⟨s.offset, hc_mem⟩)
  have hjS : j ∈ S := hIcc ▸ Finset.mem_Icc.mpr ⟨hlj, hjr⟩
  refine ⟨L[j], ?_, (Finset.mem_filter.mp hjS).2⟩
  simp only [dirRoundSelect, Finset.mem_biUnion, Finset.mem_univ, true_and, dirLineSelected,
    Finset.mem_image]
  exact ⟨⟨s.offset, hc_mem⟩, j, hj_sel, rfl⟩

end Papers.arxiv_2605_14499
