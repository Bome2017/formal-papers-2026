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
public import Papers.arxiv_2607_19754.PlaneTightening
public import Papers.arxiv_2607_19754.OptimalClassifiers
public import Papers.arxiv_2607_19754.GeneralAlgorithm
public import Papers.arxiv_2607_19754.HalfplaneAlgorithm
public import Papers.arxiv_2607_19754.SliceRedAlgorithm
public import Papers.arxiv_2607_19754.SliceBothAlgorithm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Section 5.2 Case-2 Refutations and Non-Vacuity Witnesses

This module proves three explicit, `sorry`-free refutations under standard Lean axioms of the
algorithm and complexity analysis in Section 5.2 (*Slice Classifier: Blue Outliers*,
`main.tex:887-925`, `arXiv:2607.19754`), together with unconditional non-degenerate joint-hypothesis
non-vacuity witnesses for all headline theorems in the formalization.

## Main definitions

- `IsArrangementVertex`: a point `v ∈ ℝ³` that is the unique intersection of three dual planes
  from a finite point set `P ⊆ ℝ³` (`main.tex:896-903`).

## Main results

- `section5_2_vertex_sweep_insufficient`: concrete 6-point non-degenerate instance where `k_B = 0`
  is achievable by a slice, yet every 3-plane arrangement vertex `v` of `A(R* ∪ B*)` satisfies
  `|v 0| ≥ 31 / 101` while every optimal slice lies in `|x*| ≤ 11 / 101`, so NO slice on any
  vertex sweep plane `x* = v 0` is optimal (refuting the vertex-only `x*`-sweep of
  `main.tex:896-903`).
- `section5_2_red_cells_cubic_lower_bound`: for every `m : ℕ`, a red set `R` of `3m` points whose
  dual arrangement `A(R*)` has at least `(m + 1)³` distinct open 3D cells (refuting the `O(n²)`
  face count in `main.tex:920`).
- `section5_2_blue_cell_incidences_cubic_lower_bound`: for every `m : ℕ`, disjoint `R` (`3m`
  points) and `B` (`m` points) with at least `m * (m + 1)²` distinct `(open red cell, blue plane)`
  interior incidences (refuting the `O(n²)`-faces sweep update analysis of `main.tex:917-920`).
- `nonvacuity_headline_theorems`: joint-hypothesis non-vacuity on non-degenerate 3D point clouds
  for all structural lemmas and algorithmic theorems in the package.
-/

public section

namespace Papers.arxiv_2607_19754

/-! ## Section 5.2 Refutation 1: Insufficiency of 3-Plane Arrangement Vertex Sweep Planes -/

/-- A point `v ∈ ℝ³` is a vertex of the 3D dual plane arrangement `A(P*)` (`main.tex:896-903`) if
there exist three points `p₁, p₂, p₃ ∈ P` whose dual planes `p₁*, p₂*, p₃*` intersect uniquely
at `v`. -/
@[expose] public def IsArrangementVertex (P : Finset Point3) (v : Point3) : Prop :=
  ∃ p₁ ∈ P, ∃ p₂ ∈ P, ∃ p₃ ∈ P,
    ∀ q : Point3,
      (dualPlaneEval p₁ (q 0) (q 1) = q 2 ∧
       dualPlaneEval p₂ (q 0) (q 1) = q 2 ∧
       dualPlaneEval p₃ (q 0) (q 1) = q 2) ↔ q = v

/-- Two dual planes in `ℝ³` cannot intersect in a unique point. -/
private theorem two_dualPlanes_not_unique (p₁ p₂ v : Point3)
    (huniq : ∀ q : Point3,
      (dualPlaneEval p₁ (q 0) (q 1) = q 2 ∧ dualPlaneEval p₂ (q 0) (q 1) = q 2) ↔ q = v) :
    False := by
  have hv := (huniq v).mpr rfl
  by_cases hpar : p₁ 0 = p₂ 0 ∧ p₁ 1 = p₂ 1
  · let q : Point3 := mkPoint3 (v 0 + 1) (v 1) (v 2 + p₁ 0)
    have hq : dualPlaneEval p₁ (q 0) (q 1) = q 2 ∧ dualPlaneEval p₂ (q 0) (q 1) = q 2 := by
      simp only [dualPlaneEval_eq, q, mkPoint3_zero, mkPoint3_one, mkPoint3_two] at hv ⊢
      constructor <;> linarith [hpar.1, hpar.2]
    have heq := (huniq q).mp hq
    have h0 := congr_arg (fun x : Point3 ↦ x 0) heq
    simp only [q, mkPoint3_zero] at h0
    linarith
  · let dx : ℝ := p₁ 1 - p₂ 1
    let dy : ℝ := -(p₁ 0 - p₂ 0)
    let dz : ℝ := p₁ 0 * dx + p₁ 1 * dy
    let q : Point3 := mkPoint3 (v 0 + dx) (v 1 + dy) (v 2 + dz)
    have hq : dualPlaneEval p₁ (q 0) (q 1) = q 2 ∧ dualPlaneEval p₂ (q 0) (q 1) = q 2 := by
      simp only [dualPlaneEval_eq, q, mkPoint3_zero, mkPoint3_one, mkPoint3_two] at hv ⊢
      constructor
      · dsimp only [dx, dy, dz]; linarith
      · have hdiff : p₂ 0 * dx + p₂ 1 * dy = dz := by dsimp only [dx, dy, dz]; ring
        linarith
    have heq := (huniq q).mp hq
    have h0 := congr_arg (fun x : Point3 ↦ x 0) heq
    have h1 := congr_arg (fun x : Point3 ↦ x 1) heq
    simp only [q, mkPoint3_zero, mkPoint3_one] at h0 h1
    apply hpar
    dsimp only [dx, dy] at h0 h1
    exact ⟨by linarith, by linarith⟩

/-- Any arrangement vertex is determined by three pairwise distinct points of `P`. -/
private theorem isArrangementVertex_distinct {P : Finset Point3} {v : Point3}
    (hv : IsArrangementVertex P v) :
    ∃ p₁ ∈ P, ∃ p₂ ∈ P, ∃ p₃ ∈ P,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      dualPlaneEval p₁ (v 0) (v 1) = v 2 ∧
      dualPlaneEval p₂ (v 0) (v 1) = v 2 ∧
      dualPlaneEval p₃ (v 0) (v 1) = v 2 := by
  rcases hv with ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, huniq⟩
  have h12 : p₁ ≠ p₂ := by
    rintro rfl
    exact two_dualPlanes_not_unique p₁ p₃ v (fun q ↦ by
      have h := huniq q; tauto)
  have h13 : p₁ ≠ p₃ := by
    rintro rfl
    exact two_dualPlanes_not_unique p₁ p₂ v (fun q ↦ by
      have h := huniq q; tauto)
  have h23 : p₂ ≠ p₃ := by
    rintro rfl
    exact two_dualPlanes_not_unique p₁ p₂ v (fun q ↦ by
      have h := huniq q; tauto)
  have hvv := (huniq v).mpr rfl
  exact ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hvv.1, hvv.2.1, hvv.2.2⟩

/-- **Case-2 Refutation 1 of Section 5.2** (`main.tex:896-903`, `arXiv:2607.19754`):
There exists a concrete 6-point non-degenerate bichromatic instance `(R, B)` (`|R| = 2`,
`|B| = 4`, `Disjoint R B`) such that:
1. There exists an optimal slice `s₀` with `k_R = 0` and `k_B = 0`.
2. The dual arrangement `A(R* ∪ B*)` has at least one 3-plane vertex `v`.
3. Every 3-plane vertex `v` of `A(R* ∪ B*)` satisfies `31 / 101 ≤ |v 0|`, whereas every feasible
   slice with `k_B = 0` has `|x*| ≤ 11 / 101`.
4. Consequently, at EVERY 3-plane vertex `v` of `A(R* ∪ B*)`, EVERY non-vertical slice lying on
   the sweeping plane `x* = v 0` that has `k_R = 0` incurs `k_B ≥ 1` and is strictly suboptimal. -/
public theorem section5_2_vertex_sweep_insufficient :
    ∃ (R B : Finset Point3),
      R.card = 2 ∧ B.card = 4 ∧ Disjoint R B ∧
      (∃ s₀ : SliceClassifier,
        IsOptimalClassifier SliceClassifier.region .blue R B s₀ ∧
        redOutliers R s₀.region = 0 ∧ blueOutliers B s₀.region = 0) ∧
      (∃ v : Point3, IsArrangementVertex (R ∪ B) v) ∧
      (∀ v : Point3, IsArrangementVertex (R ∪ B) v → 31 / 101 ≤ |v 0|) ∧
      (∀ v : Point3, IsArrangementVertex (R ∪ B) v →
        ∀ (y z_lo z_hi : ℝ) (hz : z_lo ≤ z_hi),
          let s := sliceOfDualSegment (v 0) y z_lo z_hi hz
          (redOutliers R s.region = 0 → 1 ≤ blueOutliers B s.region) ∧
          ¬ IsOptimalClassifier SliceClassifier.region .blue R B s) := by
  let r₁ : Point3 := mkPoint3 0 0 (-1)
  let r₂ : Point3 := mkPoint3 0 0 41
  let b₁ : Point3 := mkPoint3 10 1 0
  let b₂ : Point3 := mkPoint3 (-10) (-1) 0
  let b₃ : Point3 := mkPoint3 (-1) 10 40
  let b₄ : Point3 := mkPoint3 1 (-10) 40
  let R : Finset Point3 := {r₁, r₂}
  let B : Finset Point3 := {b₁, b₂, b₃, b₄}
  have hr12 : r₁ ≠ r₂ := by
    intro h; have := congr_arg (fun p : Point3 ↦ p 2) h; simp [r₁, r₂] at this; norm_num at this
  have hb12 : b₁ ≠ b₂ := by
    intro h; have := congr_arg (fun p : Point3 ↦ p 0) h; simp [b₁, b₂] at this; norm_num at this
  have hb13 : b₁ ≠ b₃ := by
    intro h; have := congr_arg (fun p : Point3 ↦ p 2) h; simp [b₁, b₃] at this
  have hb14 : b₁ ≠ b₄ := by
    intro h; have := congr_arg (fun p : Point3 ↦ p 2) h; simp [b₁, b₄] at this
  have hb23 : b₂ ≠ b₃ := by
    intro h; have := congr_arg (fun p : Point3 ↦ p 2) h; simp [b₂, b₃] at this
  have hb24 : b₂ ≠ b₄ := by
    intro h; have := congr_arg (fun p : Point3 ↦ p 2) h; simp [b₂, b₄] at this
  have hb34 : b₃ ≠ b₄ := by
    intro h; have := congr_arg (fun p : Point3 ↦ p 0) h; simp [b₃, b₄] at this; norm_num at this
  have hRcard : R.card = 2 := by
    simp [R, hr12]
  have hBcard : B.card = 4 := by
    simp [B, hb12, hb13, hb14, hb23, hb24, hb34]
  have hdisj : Disjoint R B := by
    rw [Finset.disjoint_left]
    intro x hxR hxB
    simp only [R, B, Finset.mem_insert, Finset.mem_singleton] at hxR hxB
    rcases hxR with rfl | rfl <;> rcases hxB with h | h | h | h <;>
      (have := congr_arg (fun p : Point3 ↦ p 2) h
       simp only [r₁, r₂, b₁, b₂, b₃, b₄, mkPoint3_two] at this
       norm_num at this)
  -- 1. Optimal zero-outlier slice `s₀` at `(x*, y*) = (0, 0)`, `z ∈ [-40, 0]`.
  let s₀ : SliceClassifier := sliceOfDualSegment 0 0 (-40) 0 (by norm_num)
  have hs₀_red : redOutliers R s₀.region = 0 := by
    rw [redOutliers_eq_zero_iff]
    intro r hr hint
    rw [mem_interior_sliceOfDualSegment_iff] at hint
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;>
      (simp only [r₁, r₂, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one, mkPoint3_two] at hint
       linarith)
  have hs₀_blue : blueOutliers B s₀.region = 0 := by
    rw [blueOutliers_eq_zero_iff]
    intro b hb
    rw [mem_sliceOfDualSegment_iff]
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl <;>
      (simp only [b₁, b₂, b₃, b₄, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one, mkPoint3_two]
       norm_num)
  have hs₀_opt : IsOptimalClassifier SliceClassifier.region .blue R B s₀ :=
    isOptimalClassifier_iff.mpr ⟨(isFeasibleFor_blue R B s₀.region).mpr hs₀_red,
      fun s' _ ↦ by rw [outlierScore_blue, outlierScore_blue, hs₀_blue]; exact Nat.zero_le _⟩
  -- 2. Non-vacuity witness for `IsArrangementVertex (R ∪ B)`: `b₁* ∩ b₃* ∩ r₁*`.
  have hv_ex : ∃ v : Point3, IsArrangementVertex (R ∪ B) v := by
    refine ⟨mkPoint3 (-31 / 101) (411 / 101) 1,
      b₁, Finset.mem_union_right R (by simp [B]),
      b₃, Finset.mem_union_right R (by simp [B]),
      r₁, Finset.mem_union_left B (by simp [R]), ?_⟩
    intro q
    simp only [b₁, b₃, r₁, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one, mkPoint3_two]
    constructor
    · rintro ⟨h1, h2, h3⟩
      apply point3_ext
      · simp only [mkPoint3_zero]; linarith
      · simp only [mkPoint3_one]; linarith
      · simp only [mkPoint3_two]; linarith
    · rintro rfl
      simp only [mkPoint3_zero, mkPoint3_one, mkPoint3_two]
      norm_num
  -- 3. Every 3-plane vertex `v` of `A(R* ∪ B*)` satisfies `31 / 101 ≤ |v 0|`.
  have hv_bound : ∀ v : Point3, IsArrangementVertex (R ∪ B) v → 31 / 101 ≤ |v 0| := by
    intro v hv
    rcases isArrangementVertex_distinct hv with
      ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, heq1, heq2, heq3⟩
    let E : Finset Point3 := {p₁, p₂, p₃}
    have hEcard : E.card = 3 := by simp [E, h12, h13, h23]
    have hEsub : ∀ p ∈ E, p = r₁ ∨ p = r₂ ∨ p = b₁ ∨ p = b₂ ∨ p = b₃ ∨ p = b₄ := by
      intro p hp
      have hmem : p ∈ R ∪ B := by
        simp only [E, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      simp only [R, B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hmem
      tauto
    have hEeq : ∀ p ∈ E, dualPlaneEval p (v 0) (v 1) = v 2 := by
      intro p hp
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    have hgoal : 31 ≤ |101 * v 0| → 31 / 101 ≤ |v 0| := by
      intro h
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 101)] at h
      linarith
    apply hgoal
    have hr1_eq : r₁ ∈ E → v 2 = 1 := fun h ↦ by
      have := hEeq r₁ h
      simp only [r₁, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one, mkPoint3_two] at this
      linarith
    have hr2_eq : r₂ ∈ E → v 2 = -41 := fun h ↦ by
      have := hEeq r₂ h
      simp only [r₂, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one, mkPoint3_two] at this
      linarith
    have hb1_eq : b₁ ∈ E → 10 * v 0 + v 1 = v 2 := fun h ↦ by
      have := hEeq b₁ h
      simp only [b₁, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one, mkPoint3_two] at this
      linarith
    have hb2_eq : b₂ ∈ E → -(10 * v 0 + v 1) = v 2 := fun h ↦ by
      have := hEeq b₂ h
      simp only [b₂, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one, mkPoint3_two] at this
      linarith
    have hb3_eq : b₃ ∈ E → -v 0 + 10 * v 1 - 40 = v 2 := fun h ↦ by
      have := hEeq b₃ h
      simp only [b₃, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one, mkPoint3_two] at this
      linarith
    have hb4_eq : b₄ ∈ E → v 0 - 10 * v 1 - 40 = v 2 := fun h ↦ by
      have := hEeq b₄ h
      simp only [b₄, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one, mkPoint3_two] at this
      linarith
    by_cases hrr : r₁ ∈ E ∧ r₂ ∈ E
    · linarith [hr1_eq hrr.1, hr2_eq hrr.2]
    · by_cases hb12E : b₁ ∈ E ∧ b₂ ∈ E
      · have h2le : ({b₁, b₂} : Finset Point3).card < E.card := by
          have : ({b₁, b₂} : Finset Point3).card ≤ 2 := Finset.card_le_two
          omega
        rcases Finset.exists_mem_notMem_of_card_lt_card h2le with ⟨p, hpE, hpnot⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpnot
        have h1 := hb1_eq hb12E.1
        have h2 := hb2_eq hb12E.2
        rcases hEsub p hpE with rfl | rfl | rfl | rfl | rfl | rfl
        · linarith [hr1_eq hpE]
        · linarith [hr2_eq hpE]
        · exact absurd rfl hpnot.1
        · exact absurd rfl hpnot.2
        · have h3 := hb3_eq hpE
          rw [show 101 * v 0 = -40 by linarith]; norm_num
        · have h4 := hb4_eq hpE
          rw [show 101 * v 0 = 40 by linarith]; norm_num
      · by_cases hb34E : b₃ ∈ E ∧ b₄ ∈ E
        · have h2le : ({b₃, b₄} : Finset Point3).card < E.card := by
            have : ({b₃, b₄} : Finset Point3).card ≤ 2 := Finset.card_le_two
            omega
          rcases Finset.exists_mem_notMem_of_card_lt_card h2le with ⟨p, hpE, hpnot⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpnot
          have h3 := hb3_eq hb34E.1
          have h4 := hb4_eq hb34E.2
          rcases hEsub p hpE with rfl | rfl | rfl | rfl | rfl | rfl
          · linarith [hr1_eq hpE]
          · linarith [hr2_eq hpE]
          · have h1 := hb1_eq hpE
            rw [show 101 * v 0 = -400 by linarith]; norm_num
          · have h2 := hb2_eq hpE
            rw [show 101 * v 0 = 400 by linarith]; norm_num
          · exact absurd rfl hpnot.1
          · exact absurd rfl hpnot.2
        · -- `E` has at most 1 element from each of `{r₁, r₂}`, `{b₁, b₂}`, `{b₃, b₄}`,
          -- so since `E.card = 3`, it has exactly 1 from each pair!
          have hER : r₁ ∈ E ∨ r₂ ∈ E := by
            by_contra hno; push Not at hno
            have hsub : E ⊆ {b₁, b₂, b₃, b₄} := fun p hp ↦ by
              rcases hEsub p hp with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hp hno.1
              · exact absurd hp hno.2
              · simp
              · simp
              · simp
              · simp
            have hle1 : (E.filter (fun p ↦ p = b₁ ∨ p = b₂)).card ≤ 1 := by
              by_cases h1 : b₁ ∈ E
              · have h2 : b₂ ∉ E := fun h2 ↦ hb12E ⟨h1, h2⟩
                have hf : E.filter (fun p ↦ p = b₁ ∨ p = b₂) ⊆ {b₁} := fun p hp ↦ by
                  rcases (Finset.mem_filter.mp hp).2 with rfl | rfl
                  · simp
                  · exact absurd (Finset.mem_filter.mp hp).1 h2
                exact (Finset.card_le_card hf).trans (by simp)
              · have hf : E.filter (fun p ↦ p = b₁ ∨ p = b₂) ⊆ {b₂} := fun p hp ↦ by
                  rcases (Finset.mem_filter.mp hp).2 with rfl | rfl
                  · exact absurd (Finset.mem_filter.mp hp).1 h1
                  · simp
                exact (Finset.card_le_card hf).trans (by simp)
            have hle2 : (E.filter (fun p ↦ ¬ (p = b₁ ∨ p = b₂))).card ≤ 1 := by
              by_cases h3 : b₃ ∈ E
              · have h4 : b₄ ∉ E := fun h4 ↦ hb34E ⟨h3, h4⟩
                have hf : E.filter (fun p ↦ ¬ (p = b₁ ∨ p = b₂)) ⊆ {b₃} := fun p hp ↦ by
                  have h1 := hsub (Finset.mem_filter.mp hp).1
                  have h2 := (Finset.mem_filter.mp hp).2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h1
                  rcases h1 with rfl | rfl | rfl | rfl
                  · exact absurd (Or.inl rfl) h2
                  · exact absurd (Or.inr rfl) h2
                  · simp
                  · exact absurd (Finset.mem_filter.mp hp).1 h4
                exact (Finset.card_le_card hf).trans (by simp)
              · have hf : E.filter (fun p ↦ ¬ (p = b₁ ∨ p = b₂)) ⊆ {b₄} := fun p hp ↦ by
                  have h1 := hsub (Finset.mem_filter.mp hp).1
                  have h2 := (Finset.mem_filter.mp hp).2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h1
                  rcases h1 with rfl | rfl | rfl | rfl
                  · exact absurd (Or.inl rfl) h2
                  · exact absurd (Or.inr rfl) h2
                  · exact absurd (Finset.mem_filter.mp hp).1 h3
                  · simp
                exact (Finset.card_le_card hf).trans (by simp)
            have htot := Finset.card_filter_add_card_filter_not
              (s := E) (p := fun p ↦ p = b₁ ∨ p = b₂)
            omega
          have hEA : b₁ ∈ E ∨ b₂ ∈ E := by
            by_contra hno; push Not at hno
            have hsub : E ⊆ {r₁, r₂, b₃, b₄} := fun p hp ↦ by
              rcases hEsub p hp with rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · exact absurd hp hno.1
              · exact absurd hp hno.2
              · simp
              · simp
            have hle1 : (E.filter (fun p ↦ p = r₁ ∨ p = r₂)).card ≤ 1 := by
              by_cases h1 : r₁ ∈ E
              · have h2 : r₂ ∉ E := fun h2 ↦ hrr ⟨h1, h2⟩
                have hf : E.filter (fun p ↦ p = r₁ ∨ p = r₂) ⊆ {r₁} := fun p hp ↦ by
                  rcases (Finset.mem_filter.mp hp).2 with rfl | rfl
                  · simp
                  · exact absurd (Finset.mem_filter.mp hp).1 h2
                exact (Finset.card_le_card hf).trans (by simp)
              · have hf : E.filter (fun p ↦ p = r₁ ∨ p = r₂) ⊆ {r₂} := fun p hp ↦ by
                  rcases (Finset.mem_filter.mp hp).2 with rfl | rfl
                  · exact absurd (Finset.mem_filter.mp hp).1 h1
                  · simp
                exact (Finset.card_le_card hf).trans (by simp)
            have hle2 : (E.filter (fun p ↦ ¬ (p = r₁ ∨ p = r₂))).card ≤ 1 := by
              by_cases h3 : b₃ ∈ E
              · have h4 : b₄ ∉ E := fun h4 ↦ hb34E ⟨h3, h4⟩
                have hf : E.filter (fun p ↦ ¬ (p = r₁ ∨ p = r₂)) ⊆ {b₃} := fun p hp ↦ by
                  have h1 := hsub (Finset.mem_filter.mp hp).1
                  have h2 := (Finset.mem_filter.mp hp).2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h1
                  rcases h1 with rfl | rfl | rfl | rfl
                  · exact absurd (Or.inl rfl) h2
                  · exact absurd (Or.inr rfl) h2
                  · simp
                  · exact absurd (Finset.mem_filter.mp hp).1 h4
                exact (Finset.card_le_card hf).trans (by simp)
              · have hf : E.filter (fun p ↦ ¬ (p = r₁ ∨ p = r₂)) ⊆ {b₄} := fun p hp ↦ by
                  have h1 := hsub (Finset.mem_filter.mp hp).1
                  have h2 := (Finset.mem_filter.mp hp).2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at h1
                  rcases h1 with rfl | rfl | rfl | rfl
                  · exact absurd (Or.inl rfl) h2
                  · exact absurd (Or.inr rfl) h2
                  · exact absurd (Finset.mem_filter.mp hp).1 h3
                  · simp
                exact (Finset.card_le_card hf).trans (by simp)
            have htot := Finset.card_filter_add_card_filter_not
              (s := E) (p := fun p ↦ p = r₁ ∨ p = r₂)
            omega
          have hEB : b₃ ∈ E ∨ b₄ ∈ E := by
            by_contra hno; push Not at hno
            have hsub : E ⊆ {r₁, r₂, b₁, b₂} := fun p hp ↦ by
              rcases hEsub p hp with rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · simp
              · simp
              · exact absurd hp hno.1
              · exact absurd hp hno.2
            have hle1 : (E.filter (fun p ↦ p = r₁ ∨ p = r₂)).card ≤ 1 := by
              by_cases h1 : r₁ ∈ E
              · have h2 : r₂ ∉ E := fun h2 ↦ hrr ⟨h1, h2⟩
                have hf : E.filter (fun p ↦ p = r₁ ∨ p = r₂) ⊆ {r₁} := fun p hp ↦ by
                  rcases (Finset.mem_filter.mp hp).2 with rfl | rfl
                  · simp
                  · exact absurd (Finset.mem_filter.mp hp).1 h2
                exact (Finset.card_le_card hf).trans (by simp)
              · have hf : E.filter (fun p ↦ p = r₁ ∨ p = r₂) ⊆ {r₂} := fun p hp ↦ by
                  rcases (Finset.mem_filter.mp hp).2 with rfl | rfl
                  · exact absurd (Finset.mem_filter.mp hp).1 h1
                  · simp
                exact (Finset.card_le_card hf).trans (by simp)
            have hle2 : (E.filter (fun p ↦ ¬ (p = r₁ ∨ p = r₂))).card ≤ 1 := by
              by_cases h1 : b₁ ∈ E
              · have h2 : b₂ ∉ E := fun h2 ↦ hb12E ⟨h1, h2⟩
                have hf : E.filter (fun p ↦ ¬ (p = r₁ ∨ p = r₂)) ⊆ {b₁} := fun p hp ↦ by
                  have ha := hsub (Finset.mem_filter.mp hp).1
                  have hb := (Finset.mem_filter.mp hp).2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                  rcases ha with rfl | rfl | rfl | rfl
                  · exact absurd (Or.inl rfl) hb
                  · exact absurd (Or.inr rfl) hb
                  · simp
                  · exact absurd (Finset.mem_filter.mp hp).1 h2
                exact (Finset.card_le_card hf).trans (by simp)
              · have hf : E.filter (fun p ↦ ¬ (p = r₁ ∨ p = r₂)) ⊆ {b₂} := fun p hp ↦ by
                  have ha := hsub (Finset.mem_filter.mp hp).1
                  have hb := (Finset.mem_filter.mp hp).2
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                  rcases ha with rfl | rfl | rfl | rfl
                  · exact absurd (Or.inl rfl) hb
                  · exact absurd (Or.inr rfl) hb
                  · exact absurd (Finset.mem_filter.mp hp).1 h1
                  · simp
                exact (Finset.card_le_card hf).trans (by simp)
            have htot := Finset.card_filter_add_card_filter_not
              (s := E) (p := fun p ↦ p = r₁ ∨ p = r₂)
            omega
          -- 8 exact arithmetic cases!
          rcases hER with hR1 | hR2 <;> rcases hEA with hA1 | hA2 <;> rcases hEB with hB3 | hB4
          · have := hr1_eq hR1; have := hb1_eq hA1; have := hb3_eq hB3
            rw [show 101 * v 0 = -31 by linarith]; norm_num
          · have := hr1_eq hR1; have := hb1_eq hA1; have := hb4_eq hB4
            rw [show 101 * v 0 = 51 by linarith]; norm_num
          · have := hr1_eq hR1; have := hb2_eq hA2; have := hb3_eq hB3
            rw [show 101 * v 0 = -51 by linarith]; norm_num
          · have := hr1_eq hR1; have := hb2_eq hA2; have := hb4_eq hB4
            rw [show 101 * v 0 = 31 by linarith]; norm_num
          · have := hr2_eq hR2; have := hb1_eq hA1; have := hb3_eq hB3
            rw [show 101 * v 0 = -409 by linarith]; norm_num
          · have := hr2_eq hR2; have := hb1_eq hA1; have := hb4_eq hB4
            rw [show 101 * v 0 = -411 by linarith]; norm_num
          · have := hr2_eq hR2; have := hb2_eq hA2; have := hb3_eq hB3
            rw [show 101 * v 0 = 411 by linarith]; norm_num
          · have := hr2_eq hR2; have := hb2_eq hA2; have := hb4_eq hB4
            rw [show 101 * v 0 = 409 by linarith]; norm_num
  -- 4. Any feasible zero-blue-outlier slice has `|x| ≤ 11 / 101`, ruling out every vertex `x*`.
  refine ⟨R, B, hRcard, hBcard, hdisj, ⟨s₀, hs₀_opt, hs₀_red, hs₀_blue⟩, hv_ex, hv_bound, ?_⟩
  intro v hv y z_lo z_hi hz
  let s := sliceOfDualSegment (v 0) y z_lo z_hi hz
  have hge1 : redOutliers R s.region = 0 → 1 ≤ blueOutliers B s.region := by
    intro hred0
    by_contra hlt
    have hblue0 : blueOutliers B s.region = 0 := by omega
    rw [blueOutliers_eq_zero_iff] at hblue0
    rw [redOutliers_eq_zero_iff] at hred0
    have hb1m := (mem_sliceOfDualSegment_iff hz b₁).mp (hblue0 b₁ (by simp [B]))
    have hb2m := (mem_sliceOfDualSegment_iff hz b₂).mp (hblue0 b₂ (by simp [B]))
    have hb3m := (mem_sliceOfDualSegment_iff hz b₃).mp (hblue0 b₃ (by simp [B]))
    have hb4m := (mem_sliceOfDualSegment_iff hz b₄).mp (hblue0 b₄ (by simp [B]))
    have hr1m := hred0 r₁ (by simp [R])
    have hr2m := hred0 r₂ (by simp [R])
    rw [mem_interior_sliceOfDualSegment_iff] at hr1m hr2m
    simp only [b₁, b₂, b₃, b₄, r₁, r₂, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one,
      mkPoint3_two] at hb1m hb2m hb3m hb4m hr1m hr2m
    have hzhi_le : z_hi ≤ 1 := by by_contra h; exact hr1m ⟨by linarith, by linarith⟩
    have hzlo_ge : -41 ≤ z_lo := by by_contra h; exact hr2m ⟨by linarith, by linarith⟩
    have hbd := hv_bound v hv
    rcases le_or_gt 0 (v 0) with hnn | hneg
    · rw [abs_of_nonneg hnn] at hbd; linarith
    · rw [abs_of_neg hneg] at hbd; linarith
  refine ⟨hge1, ?_⟩
  intro hopt
  have hred0 : redOutliers R s.region = 0 := (isFeasibleFor_blue R B s.region).mp hopt.feasible
  have h1 := hge1 hred0
  have hle := hopt.le_of_feasible s₀ hs₀_opt.feasible
  rw [outlierScore_blue, outlierScore_blue, hs₀_blue] at hle
  change blueOutliers B s.region ≤ 0 at hle
  omega

/-! ## Section 5.2 Refutations 2 & 3: Cubic Red Cells and `(Red Cell, Blue Plane)` Incidences -/

/-- Auxiliary 3D red grid family of `3m` points whose dual planes are the three orthogonal families
`z = t`, `z - x = t`, `z - y = t` for `t = 0, ..., m - 1`. -/
private noncomputable def redGridFinset (m : ℕ) : Finset Point3 :=
  (Finset.univ.image (fun t : Fin m ↦ mkPoint3 0 0 (-(t : ℝ)))) ∪
  (Finset.univ.image (fun t : Fin m ↦ mkPoint3 1 0 (-(t : ℝ)))) ∪
  (Finset.univ.image (fun t : Fin m ↦ mkPoint3 0 1 (-(t : ℝ))))

private theorem card_redGridFinset (m : ℕ) : (redGridFinset m).card = 3 * m := by
  let sA := Finset.univ.image (fun t : Fin m ↦ mkPoint3 0 0 (-(t : ℝ)))
  let sB := Finset.univ.image (fun t : Fin m ↦ mkPoint3 1 0 (-(t : ℝ)))
  let sC := Finset.univ.image (fun t : Fin m ↦ mkPoint3 0 1 (-(t : ℝ)))
  have hcA : sA.card = m := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      have h2 := congr_arg (fun p : Point3 ↦ p 2) hij
      simp only [mkPoint3_two, neg_inj, Nat.cast_inj] at h2
      exact Fin.ext h2
  have hcB : sB.card = m := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      have h2 := congr_arg (fun p : Point3 ↦ p 2) hij
      simp only [mkPoint3_two, neg_inj, Nat.cast_inj] at h2
      exact Fin.ext h2
  have hcC : sC.card = m := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      have h2 := congr_arg (fun p : Point3 ↦ p 2) hij
      simp only [mkPoint3_two, neg_inj, Nat.cast_inj] at h2
      exact Fin.ext h2
  have hdAB : Disjoint sA sB := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    rcases Finset.mem_image.mp hpA with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hpB with ⟨j, _, hj⟩
    have h0 := congr_arg (fun x : Point3 ↦ x 0) hj
    simp only [mkPoint3_zero] at h0; norm_num at h0
  have hdABC : Disjoint (sA ∪ sB) sC := by
    rw [Finset.disjoint_left]
    intro p hpAB hpC
    rcases Finset.mem_image.mp hpC with ⟨k, _, rfl⟩
    rcases Finset.mem_union.mp hpAB with hpA | hpB
    · rcases Finset.mem_image.mp hpA with ⟨i, _, hi⟩
      have h1 := congr_arg (fun x : Point3 ↦ x 1) hi
      simp only [mkPoint3_one] at h1; norm_num at h1
    · rcases Finset.mem_image.mp hpB with ⟨j, _, hj⟩
      have h1 := congr_arg (fun x : Point3 ↦ x 1) hj
      simp only [mkPoint3_one] at h1; norm_num at h1
  change ((sA ∪ sB) ∪ sC).card = 3 * m
  rw [Finset.card_union_of_disjoint hdABC, Finset.card_union_of_disjoint hdAB, hcA, hcB, hcC]
  omega

/-- Sample point strictly inside cell `(i, j, k)` of the `3m`-plane red grid arrangement. -/
private noncomputable def redGridSample {m : ℕ}
    (idx : Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) : Point3 :=
  let u : ℝ := (idx.1 : ℝ) - 1 / 2
  let v : ℝ := (idx.2.1 : ℝ) - 1 / 2
  let w : ℝ := (idx.2.2 : ℝ) - 1 / 2
  mkPoint3 (u - v) (u - w) u

private theorem nat_sub_half_ne_nat (a b : ℕ) : (a : ℝ) - 1 / 2 ≠ (b : ℝ) := by
  intro h
  have h2 : (2 * a : ℝ) - 1 = (2 * b : ℝ) := by linarith
  have h2' : ((2 * a : ℕ) : ℝ) = ((2 * b + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hnat : 2 * a = 2 * b + 1 := Nat.cast_injective h2'
  omega

private theorem not_onRedPlane_redGridSample (m : ℕ)
    (idx : Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) :
    ¬ OnRedPlane (redGridFinset m) (redGridSample idx) := by
  rw [onRedPlane_iff]
  rintro ⟨r, hr, heq⟩
  simp only [redGridFinset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hr
  rcases hr with (⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩
  · simp only [redGridSample, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one, mkPoint3_two] at heq
    exact nat_sub_half_ne_nat idx.1.val t.val (by linarith)
  · simp only [redGridSample, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one, mkPoint3_two] at heq
    exact nat_sub_half_ne_nat idx.2.1.val t.val (by linarith)
  · simp only [redGridSample, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one, mkPoint3_two] at heq
    exact nat_sub_half_ne_nat idx.2.2.val t.val (by linarith)

private theorem not_inRedCell_redGridSample_of_ne (m : ℕ)
    {a b : Fin (m + 1) × Fin (m + 1) × Fin (m + 1)} (hne : a ≠ b) :
    ¬ InRedCell (redGridFinset m) (redGridSample a) (redGridSample b) := by
  intro hin
  rw [inRedCell_iff] at hin
  have hsep : ∀ (x y : Fin (m + 1)), x ≠ y →
      ∃ t : Fin m,
        (((x : ℝ) - 1 / 2 < (t : ℝ) ∧ (t : ℝ) < (y : ℝ) - 1 / 2) ∨
         ((y : ℝ) - 1 / 2 < (t : ℝ) ∧ (t : ℝ) < (x : ℝ) - 1 / 2)) := by
    intro x y hxy
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hgt
    · refine ⟨⟨x.val, by omega⟩, Or.inl ⟨by norm_num, ?_⟩⟩
      have h1 : (x.val + 1 : ℕ) ≤ y.val := hlt
      have h2 : (x.val : ℝ) + 1 ≤ (y.val : ℝ) := by exact_mod_cast h1
      linarith
    · refine ⟨⟨y.val, by omega⟩, Or.inr ⟨by norm_num, ?_⟩⟩
      have h1 : (y.val + 1 : ℕ) ≤ x.val := hgt
      have h2 : (y.val : ℝ) + 1 ≤ (x.val : ℝ) := by exact_mod_cast h1
      linarith
  by_cases h1 : a.1 ≠ b.1
  · rcases hsep a.1 b.1 h1 with ⟨t, ⟨hl, hr⟩ | ⟨hl, hr⟩⟩
    · have hmem : mkPoint3 0 0 (-(t : ℝ)) ∈ redGridFinset m :=
        Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
      rcases hin _ hmem with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
        (simp only [redGridSample, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one,
          mkPoint3_two] at hA hB; linarith)
    · have hmem : mkPoint3 0 0 (-(t : ℝ)) ∈ redGridFinset m :=
        Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
      rcases hin _ hmem with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
        (simp only [redGridSample, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one,
          mkPoint3_two] at hA hB; linarith)
  · push Not at h1
    by_cases h2 : a.2.1 ≠ b.2.1
    · rcases hsep a.2.1 b.2.1 h2 with ⟨t, ⟨hl, hr⟩ | ⟨hl, hr⟩⟩
      · have hmem : mkPoint3 1 0 (-(t : ℝ)) ∈ redGridFinset m :=
          Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
        rcases hin _ hmem with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
          (simp only [redGridSample, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one,
            mkPoint3_two] at hA hB; linarith)
      · have hmem : mkPoint3 1 0 (-(t : ℝ)) ∈ redGridFinset m :=
          Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
        rcases hin _ hmem with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
          (simp only [redGridSample, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one,
            mkPoint3_two] at hA hB; linarith)
    · push Not at h2
      have h3 : a.2.2 ≠ b.2.2 := by
        intro h3; apply hne
        exact Prod.ext h1 (Prod.ext h2 h3)
      rcases hsep a.2.2 b.2.2 h3 with ⟨t, ⟨hl, hr⟩ | ⟨hl, hr⟩⟩
      · have hmem : mkPoint3 0 1 (-(t : ℝ)) ∈ redGridFinset m :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
        rcases hin _ hmem with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
          (simp only [redGridSample, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one,
            mkPoint3_two] at hA hB; linarith)
      · have hmem : mkPoint3 0 1 (-(t : ℝ)) ∈ redGridFinset m :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
        rcases hin _ hmem with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
          (simp only [redGridSample, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one,
            mkPoint3_two] at hA hB; linarith)

/-- **Case-2 Refutation 2 of Section 5.2** (`main.tex:920`, `arXiv:2607.19754`):
For every `m : ℕ`, there exists a red point set `R ⊆ ℝ³` of size `3m` whose dual arrangement
`A(R*)` contains at least `(m + 1)³` pairwise distinct open 3D cells (witnessed by `(m + 1)³`
points off all red dual planes, no two in the same cell of `A(R*)`), refuting the `O(n²)` total
face bound used in the complexity proof of Section 5.2 (`main.tex:920`). -/
public theorem section5_2_red_cells_cubic_lower_bound (m : ℕ) :
    ∃ (R : Finset Point3) (q : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) → Point3),
      R.card = 3 * m ∧
      (∀ a, ¬ OnRedPlane R (q a)) ∧
      (∀ a b, a ≠ b → ¬ InRedCell R (q a) (q b)) :=
  ⟨redGridFinset m, redGridSample, card_redGridFinset m,
    not_onRedPlane_redGridSample m, fun _ _ hne ↦ not_inRedCell_redGridSample_of_ne m hne⟩

/-- **Case-2 Refutation 3 of Section 5.2** (`main.tex:917-920`, `arXiv:2607.19754`):
For every `m : ℕ`, there exist disjoint `R, B ⊆ ℝ³` with `|R| = 3m` and `|B| = m`, together with
`m * (m + 1)²` witness points `w(s, j, k)` (`s : Fin m`, `j, k : Fin (m + 1)`) such that:
1. Each `w(s, j, k)` lies strictly inside an open 3D cell of `A(R*)` (`¬ OnRedPlane R (w ...)`).
2. Each `w(s, j, k)` lies on the blue dual plane `(b s)*`, with `b s ∈ B` (`b` injective).
3. Distinct index triples `(s₁, j₁, k₁) ≠ (s₂, j₂, k₂)` lie in strictly distinct cells of `A(R*)`.
Thus `A(R* ∪ B*)` exhibits `Ω(n³)` distinct `(open red cell, blue plane)` interior incidences
(with each blue plane piercing `(m + 1)²` distinct open red cells). -/
public theorem section5_2_blue_cell_incidences_cubic_lower_bound (m : ℕ) :
    ∃ (R B : Finset Point3) (b : Fin m → Point3)
      (w : Fin m × Fin (m + 1) × Fin (m + 1) → Point3),
      R.card = 3 * m ∧ B.card = m ∧ Disjoint R B ∧
      Function.Injective b ∧
      (∀ s, b s ∈ B) ∧
      (∀ idx, ¬ OnRedPlane R (w idx)) ∧
      (∀ idx, dualPlaneEval (b idx.1) ((w idx) 0) ((w idx) 1) = (w idx) 2) ∧
      (∀ idx₁ idx₂, idx₁ ≠ idx₂ → ¬ InRedCell R (w idx₁) (w idx₂)) := by
  let b : Fin m → Point3 := fun s ↦ mkPoint3 0 0 (-((s : ℝ) + 1 / 2))
  let B : Finset Point3 := Finset.univ.image b
  have hb_inj : Function.Injective b := by
    intro i j hij
    have h2 := congr_arg (fun p : Point3 ↦ p 2) hij
    simp only [b, mkPoint3_two] at h2
    have : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective this)
  have hBcard : B.card = m := by
    rw [Finset.card_image_of_injective _ hb_inj]; simp
  have hdisj : Disjoint (redGridFinset m) B := by
    rw [Finset.disjoint_left]
    intro p hpR hpB
    rcases Finset.mem_image.mp hpB with ⟨s, _, rfl⟩
    simp only [redGridFinset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hpR
    rcases hpR with (⟨t, ht⟩ | ⟨t, ht⟩) | ⟨t, ht⟩
    · have h2 := congr_arg (fun x : Point3 ↦ x 2) ht
      simp only [b, mkPoint3_two] at h2
      exact nat_sub_half_ne_nat (s.val + 1) t.val (by push_cast; linarith)
    · have h0 := congr_arg (fun x : Point3 ↦ x 0) ht
      simp only [b, mkPoint3_zero] at h0; norm_num at h0
    · have h1 := congr_arg (fun x : Point3 ↦ x 1) ht
      simp only [b, mkPoint3_one] at h1; norm_num at h1
  let w : Fin m × Fin (m + 1) × Fin (m + 1) → Point3 :=
    fun idx ↦ redGridSample (idx.1.succ, idx.2.1, idx.2.2)
  refine ⟨redGridFinset m, B, b, w, card_redGridFinset m, hBcard, hdisj, hb_inj,
    fun s ↦ Finset.mem_image_of_mem b (Finset.mem_univ s),
    fun idx ↦ not_onRedPlane_redGridSample m _, ?_, ?_⟩
  · intro idx
    simp only [w, b, redGridSample, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one, mkPoint3_two,
      Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  · intro idx₁ idx₂ hne
    apply not_inRedCell_redGridSample_of_ne m
    intro heq
    apply hne
    have h1 : idx₁.1.succ = idx₂.1.succ := congr_arg Prod.fst heq
    have h2 : idx₁.2.1 = idx₂.2.1 := congr_arg (fun x ↦ x.2.1) heq
    have h3 : idx₁.2.2 = idx₂.2.2 := congr_arg (fun x ↦ x.2.2) heq
    exact Prod.ext (Fin.ext (Nat.succ.inj (congr_arg Fin.val h1))) (Prod.ext h2 h3)

/-! ## Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-degenerate joint-hypothesis non-vacuity witness for all structural lemmas (Lemmas 3.1–3.5)
and all algorithmic theorems (Theorems 3.6, 4.1, 5.1, 5.3, and the repaired `O(n⁵)` Section 5.2
solver), constructed on genuinely 3D non-coplanar disjoint point sets (`|B| = 4`, `|R| = 2` or
`|R| = 3`, zero degeneracy). -/
public theorem nonvacuity_headline_theorems :
    ∃ (R_list B_list R_hp_list : List Point3),
      R_list.Nodup ∧ B_list.Nodup ∧ R_hp_list.Nodup ∧
      R_list.length = 2 ∧ B_list.length = 4 ∧ R_hp_list.length = 3 ∧
      Disjoint R_list.toFinset B_list.toFinset ∧
      Disjoint R_hp_list.toFinset B_list.toFinset ∧
      4 ≤ (R_list.toFinset ∪ B_list.toFinset).card ∧
      3 ≤ (R_hp_list.toFinset ∪ B_list.toFinset).card ∧
      B_list.toFinset.Nonempty ∧
      (∀ mode : OutlierMode,
        ∃ s : SliceClassifier,
          IsOptimalClassifier SliceClassifier.region mode R_list.toFinset B_list.toFinset s) ∧
      (∀ mode : OutlierMode,
        ∃ h : Plane3,
          IsOptimalClassifier Plane3.closedHalfspace mode R_hp_list.toFinset B_list.toFinset h) ∧
      (∀ mode : OutlierMode,
        ∃ w : WedgeClassifier,
          IsOptimalClassifier WedgeClassifier.region mode R_list.toFinset B_list.toFinset w) ∧
      (∀ mode : OutlierMode,
        ∃ d : DiwedgeClassifier,
          IsOptimalClassifier DiwedgeClassifier.region mode R_list.toFinset B_list.toFinset d) ∧
      (∃ (a b z_lo z_hi : ℝ) (hz : z_lo ≤ z_hi),
        IsOptimalClassifier SliceClassifier.region .blue R_list.toFinset B_list.toFinset
          (sliceOfDualSegment a b z_lo z_hi hz) ∧
        IsOptimalClassifier SliceClassifier.region .red R_list.toFinset B_list.toFinset
          (sliceOfDualSegment a b z_lo z_hi hz)) ∧
      (∃ h : NonVerticalPlane,
        IsOptimalClassifier Plane3.closedHalfspace .red R_hp_list.toFinset B_list.toFinset
          h.toPlane3Above) ∧
      (∃ h₁ h₂ : NonVerticalPlane,
        IsOptimalClassifier WedgeClassifier.region .red R_list.toFinset B_list.toFinset
          ⟨h₁.toPlane3Above, h₂.toPlane3Below⟩) := by
  let b₀ : Point3 := mkPoint3 0 0 0
  let b₁ : Point3 := mkPoint3 1 0 0
  let b₂ : Point3 := mkPoint3 0 1 0
  let b₃ : Point3 := mkPoint3 0 0 1
  let r₀ : Point3 := mkPoint3 0 0 (-2)
  let r₁ : Point3 := mkPoint3 0 0 3
  let r₂ : Point3 := mkPoint3 1 0 (-2)
  let r₃ : Point3 := mkPoint3 0 1 (-2)
  let R_list : List Point3 := [r₀, r₁]
  let B_list : List Point3 := [b₀, b₁, b₂, b₃]
  let R_hp_list : List Point3 := [r₀, r₂, r₃]
  have hR_nd : R_list.Nodup := by
    simp only [R_list, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, and_true, not_false_eq_true]
    intro h; have := congr_arg (fun p : Point3 ↦ p 2) h; simp [r₀, r₁] at this; norm_num at this
  have hB_nd : B_list.Nodup := by
    simp only [B_list, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_or, not_false_eq_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro h; have := congr_arg (fun p : Point3 ↦ p 0) h; simp [b₀, b₁] at this
    · intro h; have := congr_arg (fun p : Point3 ↦ p 1) h; simp [b₀, b₂] at this
    · intro h; have := congr_arg (fun p : Point3 ↦ p 2) h; simp [b₀, b₃] at this
    · intro h; have := congr_arg (fun p : Point3 ↦ p 0) h; simp [b₁, b₂] at this
    · intro h; have := congr_arg (fun p : Point3 ↦ p 0) h; simp [b₁, b₃] at this
    · intro h; have := congr_arg (fun p : Point3 ↦ p 1) h; simp [b₂, b₃] at this
  have hRhp_nd : R_hp_list.Nodup := by
    simp only [R_hp_list, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, and_true, not_or, not_false_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro h; have := congr_arg (fun p : Point3 ↦ p 0) h; simp [r₀, r₂] at this
    · intro h; have := congr_arg (fun p : Point3 ↦ p 1) h; simp [r₀, r₃] at this
    · intro h; have := congr_arg (fun p : Point3 ↦ p 0) h; simp [r₂, r₃] at this
  have hdisj1 : Disjoint R_list.toFinset B_list.toFinset := by
    rw [Finset.disjoint_left]
    intro x hxR hxB
    simp only [R_list, B_list, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hxR hxB
    rcases hxR with rfl | rfl <;> rcases hxB with h | h | h | h <;>
      (have := congr_arg (fun p : Point3 ↦ p 2) h
       simp only [r₀, r₁, b₀, b₁, b₂, b₃, mkPoint3_two] at this; norm_num at this)
  have hdisj2 : Disjoint R_hp_list.toFinset B_list.toFinset := by
    rw [Finset.disjoint_left]
    intro x hxR hxB
    simp only [R_hp_list, B_list, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hxR hxB
    rcases hxR with rfl | rfl | rfl <;> rcases hxB with h | h | h | h <;>
      (have := congr_arg (fun p : Point3 ↦ p 2) h
       simp only [r₀, r₂, r₃, b₀, b₁, b₂, b₃, mkPoint3_two] at this; norm_num at this)
  have hBcard : B_list.toFinset.card = 4 := by rw [List.toFinset_card_of_nodup hB_nd]; rfl
  have h4 : 4 ≤ (R_list.toFinset ∪ B_list.toFinset).card := by
    have := Finset.card_le_card (Finset.subset_union_right (s₁ := R_list.toFinset)
      (s₂ := B_list.toFinset))
    omega
  have h3 : 3 ≤ (R_hp_list.toFinset ∪ B_list.toFinset).card := by
    have := Finset.card_le_card (Finset.subset_union_right (s₁ := R_hp_list.toFinset)
      (s₂ := B_list.toFinset))
    omega
  -- Zero-outlier slice `z ∈ [0, 1]` = `sliceOfDualSegment 0 0 (-1) 0`.
  let s₀ : SliceClassifier := sliceOfDualSegment 0 0 (-1) 0 (by norm_num)
  have hs₀_red : redOutliers R_list.toFinset s₀.region = 0 := by
    rw [redOutliers_eq_zero_iff]
    intro r hr hint
    rw [mem_interior_sliceOfDualSegment_iff] at hint
    simp only [R_list, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hr
    rcases hr with rfl | rfl <;>
      (simp only [r₀, r₁, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one, mkPoint3_two] at hint
       linarith)
  have hs₀_blue : blueOutliers B_list.toFinset s₀.region = 0 := by
    rw [blueOutliers_eq_zero_iff]
    intro b hb
    rw [mem_sliceOfDualSegment_iff]
    simp only [B_list, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;>
      (simp only [b₀, b₁, b₂, b₃, dualPlaneEval_eq, mkPoint3_zero, mkPoint3_one, mkPoint3_two]
       norm_num)
  have hs₀_opt : ∀ mode,
      IsOptimalClassifier SliceClassifier.region mode R_list.toFinset B_list.toFinset s₀ := by
    intro mode
    rw [isOptimalClassifier_iff]
    refine ⟨by cases mode <;> simp [hs₀_red, hs₀_blue], fun s' _ ↦ ?_⟩
    cases mode <;> simp [totalOutliers_eq_add, hs₀_red, hs₀_blue]
  -- Zero-outlier halfplane `z ≥ 0` on `(R_hp_list, B_list)`.
  let h₀_nv : NonVerticalPlane := ⟨0, 0, 0⟩
  have hh₀_red : redOutliers R_hp_list.toFinset h₀_nv.toPlane3Above.closedHalfspace = 0 := by
    rw [redOutliers_eq_zero_iff]
    intro r hr hint
    rw [Plane3.interior_closedHalfspace, NonVerticalPlane.mem_toPlane3Above_openHalfspace,
      NonVerticalPlane.eval_eq] at hint
    simp only [R_hp_list, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      (simp only [h₀_nv, r₀, r₂, r₃, mkPoint3_zero, mkPoint3_one, mkPoint3_two] at hint; linarith)
  have hh₀_blue : blueOutliers B_list.toFinset h₀_nv.toPlane3Above.closedHalfspace = 0 := by
    rw [blueOutliers_eq_zero_iff]
    intro b hb
    rw [NonVerticalPlane.mem_toPlane3Above_closedHalfspace, NonVerticalPlane.eval_eq]
    simp only [B_list, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;>
      (simp only [h₀_nv, b₀, b₁, b₂, b₃, mkPoint3_zero, mkPoint3_one, mkPoint3_two]; norm_num)
  have hh₀_opt : ∀ mode,
      IsOptimalClassifier Plane3.closedHalfspace mode R_hp_list.toFinset B_list.toFinset
        h₀_nv.toPlane3Above := by
    intro mode
    rw [isOptimalClassifier_iff]
    refine ⟨by cases mode <;> simp [hh₀_red, hh₀_blue], fun h' _ ↦ ?_⟩
    cases mode <;> simp [totalOutliers_eq_add, hh₀_red, hh₀_blue]
  -- Zero-outlier wedge `z ≥ 0 ∧ z ≤ 1` on `(R_list, B_list)`.
  let h₁_nv : NonVerticalPlane := ⟨0, 0, 0⟩
  let h₂_nv : NonVerticalPlane := ⟨0, 0, 1⟩
  let w₀ : WedgeClassifier := ⟨h₁_nv.toPlane3Above, h₂_nv.toPlane3Below⟩
  have hw₀_red : redOutliers R_list.toFinset w₀.region = 0 := by
    rw [redOutliers_eq_zero_iff]
    intro r hr hint
    rw [WedgeClassifier.interior_region] at hint
    rcases hint with ⟨ha, hb⟩
    rw [NonVerticalPlane.mem_toPlane3Above_openHalfspace, NonVerticalPlane.eval_eq] at ha
    rw [NonVerticalPlane.mem_toPlane3Below_openHalfspace, NonVerticalPlane.eval_eq] at hb
    simp only [R_list, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hr
    rcases hr with rfl | rfl <;>
      (simp only [h₁_nv, h₂_nv, r₀, r₁, mkPoint3_zero, mkPoint3_one, mkPoint3_two] at ha hb
       linarith)
  have hw₀_blue : blueOutliers B_list.toFinset w₀.region = 0 := by
    rw [blueOutliers_eq_zero_iff]
    intro b hb
    rw [WedgeClassifier.mem_region]
    have ha : b ∈ h₁_nv.toPlane3Above.closedHalfspace := by
      rw [NonVerticalPlane.mem_toPlane3Above_closedHalfspace, NonVerticalPlane.eval_eq]
      simp only [B_list, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;>
        (simp only [h₁_nv, b₀, b₁, b₂, b₃, mkPoint3_zero, mkPoint3_one, mkPoint3_two]; norm_num)
    have hbl : b ∈ h₂_nv.toPlane3Below.closedHalfspace := by
      rw [NonVerticalPlane.mem_toPlane3Below_closedHalfspace, NonVerticalPlane.eval_eq]
      simp only [B_list, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;>
        (simp only [h₂_nv, b₀, b₁, b₂, b₃, mkPoint3_zero, mkPoint3_one, mkPoint3_two]; norm_num)
    exact ⟨Plane3.mem_closedHalfspace.mp ha, Plane3.mem_closedHalfspace.mp hbl⟩
  have hw₀_opt : ∀ mode,
      IsOptimalClassifier WedgeClassifier.region mode R_list.toFinset B_list.toFinset w₀ := by
    intro mode
    rw [isOptimalClassifier_iff]
    refine ⟨by cases mode <;> simp [hw₀_red, hw₀_blue], fun w' _ ↦ ?_⟩
    cases mode <;> simp [totalOutliers_eq_add, hw₀_red, hw₀_blue]
  -- Zero-outlier diwedge with genuinely intersecting non-parallel planes `z ≥ 0` and `x + z ≤ 2`.
  let d₁ : Plane3 :=
    ⟨mkPoint3 0 0 1, 0, (mkPoint3_ne_zero_iff _ _ _).mpr (Or.inr (Or.inr one_ne_zero))⟩
  let d₂ : Plane3 :=
    ⟨mkPoint3 (-1) 0 (-1), -2, (mkPoint3_ne_zero_iff _ _ _).mpr (Or.inl (by norm_num))⟩
  have hd_ne : d₁.closedHalfspace ≠ d₂.closedHalfspace := by
    intro heq
    have h1 : mkPoint3 0 0 3 ∈ d₁.closedHalfspace := by
      rw [Plane3.mem_closedHalfspace]; simp [d₁, inner_mkPoint3]
    rw [heq, Plane3.mem_closedHalfspace] at h1
    simp [d₂, inner_mkPoint3] at h1
    norm_num at h1
  let d₀ : DiwedgeClassifier := ⟨d₁, d₂, hd_ne⟩
  have hd₀_red : redOutliers R_list.toFinset d₀.region = 0 := by
    rw [redOutliers_eq_zero_iff]
    intro r hr hint
    rw [DiwedgeClassifier.mem_interior_region] at hint
    simp only [R_list, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hr
    rcases hr with rfl | rfl <;> rcases hint with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (simp only [d₀, d₁, d₂, r₀, r₁, inner_mkPoint3, mkPoint3_zero, mkPoint3_one,
        mkPoint3_two] at h1 h2; linarith)
  have hd₀_blue : blueOutliers B_list.toFinset d₀.region = 0 := by
    rw [blueOutliers_eq_zero_iff]
    intro b hb
    rw [DiwedgeClassifier.mem_region]
    left
    simp only [B_list, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
      Finset.notMem_empty, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;>
      (simp only [d₀, d₁, d₂, b₀, b₁, b₂, b₃, inner_mkPoint3]; norm_num)
  have hd₀_opt : ∀ mode,
      IsOptimalClassifier DiwedgeClassifier.region mode R_list.toFinset B_list.toFinset d₀ := by
    intro mode
    rw [isOptimalClassifier_iff]
    refine ⟨by cases mode <;> simp [hd₀_red, hd₀_blue], fun d' _ ↦ ?_⟩
    cases mode <;> simp [totalOutliers_eq_add, hd₀_red, hd₀_blue]
  exact ⟨R_list, B_list, R_hp_list, hR_nd, hB_nd, hRhp_nd, rfl, rfl, rfl,
    hdisj1, hdisj2, h4, h3, ⟨b₀, by simp [B_list]⟩,
    fun mode ↦ ⟨s₀, hs₀_opt mode⟩,
    fun mode ↦ ⟨h₀_nv.toPlane3Above, hh₀_opt mode⟩,
    fun mode ↦ ⟨w₀, hw₀_opt mode⟩,
    fun mode ↦ ⟨d₀, hd₀_opt mode⟩,
    ⟨0, 0, -1, 0, by norm_num, hs₀_opt .blue, hs₀_opt .red⟩,
    ⟨h₀_nv, hh₀_opt .red⟩,
    ⟨h₁_nv, h₂_nv, hw₀_opt .red⟩⟩

end Papers.arxiv_2607_19754
