module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadley Black, Geelon So, "Learning
   Nearest-Neighbor Maps from Adaptive Queries", arXiv:2608.07352,
   https://arxiv.org/abs/2608.07352. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07352.Defs
public import Papers.arxiv_2608_07352.UpperBound
public import Papers.arxiv_2608_07352.WorstCaseLowerBound
public import Papers.arxiv_2608_07352.SphericalCap
public import Papers.arxiv_2608_07352.EuclideanBallLowerBound
public import Papers.arxiv_2608_07352.EuclideanConeHelper
public import Papers.arxiv_2608_07352.EuclideanConeLowerBound
public import Papers.arxiv_2608_07352.SphereRandomTest
public import Papers.arxiv_2608_07352.SphereDimReduction

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Main Results and Joint Non-Vacuity Witnesses (`arXiv:2608.07352`)

This module combines the two halves of Theorem `thm:characterization` (`characterization`) and
provides unconditional, non-degenerate joint-hypothesis non-vacuity witnesses on `ℝ³` (`d = 3`,
`n = 4`) for the core carriers and theorem preconditions across Sections 2–4:

* `characterization` (Theorem `thm:characterization`): combined minimax upper and lower bounds in
  arbitrary nontrivial finite-dimensional real normed spaces.
* `nonvacuity_ball_and_voronoi`: concrete 4-point hidden set and nearest-neighbor oracle on the
  closed Euclidean unit ball in `ℝ³`, together with a measurable query-bounded randomized learner.
* `nonvacuity_cone`: concrete 4-point hidden set and nearest-neighbor oracle on the compact
  Euclidean cone `C_3^1 ⊆ ℝ³`.
* `nonvacuity_sphere_dim_reduction`: concrete rank-2, 4-point hidden set and nearest-neighbor
  oracle on the unit sphere `S² ⊆ ℝ³`, jointly inhabiting the preconditions of
  `dim_reduction_sphere` and `sphere_specialized_alg`.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2608_07352

/-- **Theorem `thm:characterization` (A minimax-optimal learner)**:
In any nontrivial finite-dimensional real normed space `E` with kissing number `κ`:
1. For every nonempty compact domain `K ⊆ E`, there exists a single deterministic adaptive
   algorithm (independent of `n`) that recovers every `n`-point hidden set `H ⊆ K` (`n ≥ 2`)
   within `2n` rounds and at most `2nκ` nearest-neighbor queries.
2. For every `n ≥ 2`, there exists a nonempty compact domain `K ⊆ E` on which any randomized
   adaptive algorithm that almost surely recovers every `n`-point hidden set `H ⊆ K` within `M`
   queries must satisfy `(n / 2) * (κ - 1) ≤ M`. -/
theorem characterization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] :
    (∀ (K : Set E), IsCompact K → K.Nonempty →
      ∃ alg : AdaptiveQueryAlg K E (FinSeq E),
        ∀ (n : ℕ), 2 ≤ n → ∀ (H : Finset E), H.card = n → (H : Set E) ⊆ K →
          ∀ (f : K → E), IsNearestNeighborMap K (H : Set E) f →
            ∃ out : FinSeq E, out.toSet = (H : Set E) ∧
              alg.TerminatesWith f (2 * n) (2 * n * kissingNumber E) out) ∧
    (∀ (n : ℕ), 2 ≤ n →
      ∃ K : Set E, K.Nonempty ∧ IsCompact K ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] (R : RandomizedQueryAlg Ω K E (FinSeq E)) (M : ℕ),
          (∀ (H : Set E) (o : K → E), H ⊆ K → H.Finite → H.ncard = n →
            IsNearestNeighborMap K H o →
            R.QueryBound o M ∧
            ∀ᵐ ω ∂R.prob, ∃ out : FinSeq E, (R.alg ω).Outputs o out ∧ out.toSet = H) →
          (n / 2) * (kissingNumber E - 1) ≤ M) :=
  ⟨characterization_upper_bound, fun _ hn ↦ characterization_lower_bound hn⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-degenerate witness on the closed Euclidean unit ball in `ℝ³` (`d = 3`, `n = 4`):
there exist a 4-point hidden set `H ⊆ closedBall 0 1`, a nearest-neighbor oracle `f` for `H`,
and a measurable constant-query randomized algorithm `R`, jointly inhabiting the hypotheses of
`characterization`, `voronoiCoveringAlg_terminates`, and the ball lower bounds. -/
theorem nonvacuity_ball_and_voronoi :
    let K : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 1
    ∃ (H : Finset (EuclideanSpace ℝ (Fin 3))) (f : K → EuclideanSpace ℝ (Fin 3))
      (R : RandomizedQueryAlg Unit K (EuclideanSpace ℝ (Fin 3))
        (FinSeq (EuclideanSpace ℝ (Fin 3)))),
      H.card = 4 ∧
      (H : Set (EuclideanSpace ℝ (Fin 3))) ⊆ K ∧
      IsNearestNeighborMap K (H : Set (EuclideanSpace ℝ (Fin 3))) f ∧
      R.IsMeasurable ∧
      R.QueryBound f 1 ∧
      ∃ out : FinSeq (EuclideanSpace ℝ (Fin 3)),
        out.toSet = (H : Set (EuclideanSpace ℝ (Fin 3))) ∧
        (voronoiCoveringAlg K (isCompact_closedBall 0 1)
          ⟨0, mem_closedBall_self zero_le_one⟩).TerminatesWith f 8
          (1 + 7 * euclideanKissingNumber 3) out := by
  classical
  let K : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 1
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have horth : Orthonormal ℝ e := EuclideanSpace.orthonormal_single
  have he_norm : ∀ i : Fin 3, ‖e i‖ = 1 := horth.1
  have he_ne_zero : ∀ i : Fin 3, e i ≠ 0 := fun i h ↦ by
    have := he_norm i; rw [h, norm_zero] at this; norm_num at this
  have he_inj : Function.Injective e := horth.linearIndependent.injective
  let pts : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![0, e 0, e 1, e 2]
  have hpts_inj : Function.Injective pts := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [pts] at hij
    all_goals try rfl
    all_goals exfalso
    · exact he_ne_zero 0 hij.symm
    · exact he_ne_zero 1 hij.symm
    · exact he_ne_zero 2 hij.symm
    · exact he_ne_zero 0 hij
    · exact absurd (he_inj hij) (by decide)
    · exact absurd (he_inj hij) (by decide)
    · exact he_ne_zero 1 hij
    · exact absurd (he_inj hij) (by decide)
    · exact absurd (he_inj hij) (by decide)
    · exact he_ne_zero 2 hij
    · exact absurd (he_inj hij) (by decide)
    · exact absurd (he_inj hij) (by decide)
  let H : Finset (EuclideanSpace ℝ (Fin 3)) := Finset.univ.image pts
  have hHcard : H.card = 4 := by
    rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_fin]
  have hHK : (H : Set (EuclideanSpace ℝ (Fin 3))) ⊆ K := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    fin_cases i
    · simp [K, pts]
    · simp [K, pts, he_norm 0]
    · simp [K, pts, he_norm 1]
    · simp [K, pts, he_norm 2]
  let f : K → EuclideanSpace ℝ (Fin 3) := fun q ↦ nearestOfFin (by omega : 0 < 4) pts q.1
  have hf : IsNearestNeighborMap K (H : Set (EuclideanSpace ℝ (Fin 3))) f := by
    refine isNearestNeighborMap_iff_norm.mpr fun q ↦ ⟨?_, fun h hh ↦ ?_⟩
    · obtain ⟨i, hi⟩ := nearestOfFin_mem (by omega : 0 < 4) pts q.1
      rw [show f q = nearestOfFin (by omega : 0 < 4) pts q.1 from rfl, ← hi]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · rcases Finset.mem_image.mp hh with ⟨i, _, rfl⟩
      exact nearestOfFin_le (by omega : 0 < 4) pts q.1 i
  -- Constant 0-query measurable randomized algorithm returning `FinSeq.ofFinset H` immediately.
  let R : RandomizedQueryAlg Unit K (EuclideanSpace ℝ (Fin 3))
      (FinSeq (EuclideanSpace ℝ (Fin 3))) :=
    { prob := Measure.dirac ()
      isProbabilityMeasure := Measure.dirac.isProbabilityMeasure
      step := fun _ _ ↦ Sum.inl (FinSeq.ofFinset H) }
  have hR_meas : R.IsMeasurable := by
    rw [RandomizedQueryAlg.isMeasurable_iff]
    exact measurable_const
  have hR_qb : R.QueryBound f 1 := by
    rw [RandomizedQueryAlg.queryBound_iff]
    intro _
    rw [AdaptiveQueryAlg.queryBound_iff]
    intro t
    have h0 : ((R.alg ()).run f 0).2.2 = some (FinSeq.ofFinset H) := by
      rw [AdaptiveQueryAlg.run_zero, RandomizedQueryAlg.alg_step]
    rw [AdaptiveQueryAlg.run_eq_of_isSome_le h0 (Nat.zero_le t), AdaptiveQueryAlg.run_zero,
      RandomizedQueryAlg.alg_step]
    simp [R, FinSeq.empty_fst]
  have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨out, hout_eq, hterm⟩ := voronoiCoveringAlg_terminates (isCompact_closedBall 0 1)
    ⟨0, mem_closedBall_self zero_le_one⟩ hHne hHK hf
  obtain ⟨t, ht_out, ht_r, ht_q⟩ := AdaptiveQueryAlg.terminatesWith_iff.mp hterm
  refine ⟨H, f, R, hHcard, hHK, hf, hR_meas, hR_qb, out, hout_eq,
    AdaptiveQueryAlg.terminatesWith_iff.mpr ⟨t, ht_out, by omega, ?_⟩⟩
  change ((voronoiCoveringAlg (closedBall 0 1) (isCompact_closedBall 0 1)
    ⟨0, mem_closedBall_self zero_le_one⟩).run f t).1.1 ≤
    1 + 7 * kissingNumber (EuclideanSpace ℝ (Fin 3))
  rw [hHcard] at ht_q
  omega

/-- Concrete non-degenerate witness on the compact Euclidean cone `C_3^1 ⊆ ℝ³` (`d = 3`, `n = 4`):
`euclideanCone 3 (1 : ℝ)` is compact and nonempty, and admits a 4-point hidden set with a valid
nearest-neighbor oracle. -/
theorem nonvacuity_cone :
    let K : Set (EuclideanSpace ℝ (Fin 3)) := euclideanCone 3 (1 : ℝ)
    IsCompact K ∧ K.Nonempty ∧
      ∃ (H : Finset (EuclideanSpace ℝ (Fin 3))) (f : K → EuclideanSpace ℝ (Fin 3)),
        H.card = 4 ∧
        (H : Set (EuclideanSpace ℝ (Fin 3))) ⊆ K ∧
        IsNearestNeighborMap K (H : Set (EuclideanSpace ℝ (Fin 3))) f := by
  classical
  let K : Set (EuclideanSpace ℝ (Fin 3)) := euclideanCone 3 (1 : ℝ)
  let u0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hu0_norm : ‖u0‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  let p0 : EuclideanSpace ℝ (Fin 3) := coneVec 0 0
  let p1 : EuclideanSpace ℝ (Fin 3) := coneVec (1 / 2) 0
  let p2 : EuclideanSpace ℝ (Fin 3) := coneVec 1 0
  let p3 : EuclideanSpace ℝ (Fin 3) := coneVec 1 ((1 / 2 : ℝ) • u0)
  have hp2_ne_p3 : p2 ≠ p3 := fun h ↦ by
    have ht := congrArg coneTail h
    simp only [p2, p3, coneTail_coneVec] at ht
    have hn := congrArg (‖·‖) ht
    rw [norm_zero, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      hu0_norm, mul_one] at hn
    norm_num at hn
  let pts : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦
    match i.val with
    | 0 => p0
    | 1 => p1
    | 2 => p2
    | _ => p3
  have hpts_inj : Function.Injective pts := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [pts] at hij
    all_goals try rfl
    all_goals exfalso
    all_goals first
      | exact hp2_ne_p3 hij
      | exact hp2_ne_p3 hij.symm
      | (have h := congrArg coneHeight hij
         simp only [p0, p1, p2, p3, coneHeight_coneVec (by omega : 1 ≤ 3)] at h
         norm_num at h)
  let H : Finset (EuclideanSpace ℝ (Fin 3)) := Finset.univ.image pts
  have hHcard : H.card = 4 := by
    rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_fin]
  have hHK : (H : Set (EuclideanSpace ℝ (Fin 3))) ⊆ K := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    fin_cases i
    · change p0 ∈ euclideanCone 3 (1 : ℝ)
      rw [mem_euclideanCone]
      refine ⟨by simp [p0, coneHeight_coneVec (by omega : 1 ≤ 3)],
        by rw [show p0 = coneVec 0 0 from rfl, coneHeight_coneVec (by omega : 1 ≤ 3)]
           exact WithTop.coe_le_coe.mpr zero_le_one,
        by simp [p0, coneHeight_coneVec (by omega : 1 ≤ 3), coneTail_coneVec]⟩
    · change p1 ∈ euclideanCone 3 (1 : ℝ)
      rw [mem_euclideanCone]
      refine ⟨by simp [p1, coneHeight_coneVec (by omega : 1 ≤ 3)],
        by rw [show p1 = coneVec (1 / 2) 0 from rfl, coneHeight_coneVec (by omega : 1 ≤ 3)]
           exact WithTop.coe_le_coe.mpr (by norm_num),
        by simp [p1, coneHeight_coneVec (by omega : 1 ≤ 3), coneTail_coneVec]⟩
    · change p2 ∈ euclideanCone 3 (1 : ℝ)
      rw [mem_euclideanCone]
      refine ⟨by simp [p2, coneHeight_coneVec (by omega : 1 ≤ 3)],
        by rw [show p2 = coneVec 1 0 from rfl, coneHeight_coneVec (by omega : 1 ≤ 3)],
        by simp [p2, coneHeight_coneVec (by omega : 1 ≤ 3), coneTail_coneVec]⟩
    · change p3 ∈ euclideanCone 3 (1 : ℝ)
      rw [mem_euclideanCone]
      refine ⟨by simp [p3, coneHeight_coneVec (by omega : 1 ≤ 3)],
        by rw [show p3 = coneVec 1 ((1 / 2 : ℝ) • u0) from rfl,
             coneHeight_coneVec (by omega : 1 ≤ 3)], ?_⟩
      simp only [p3, coneHeight_coneVec (by omega : 1 ≤ 3), coneTail_coneVec, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hu0_norm, mul_one]
      norm_num
  let f : K → EuclideanSpace ℝ (Fin 3) := fun q ↦ nearestOfFin (by omega : 0 < 4) pts q.1
  have hf : IsNearestNeighborMap K (H : Set (EuclideanSpace ℝ (Fin 3))) f := by
    refine isNearestNeighborMap_iff_norm.mpr fun q ↦ ⟨?_, fun h hh ↦ ?_⟩
    · obtain ⟨i, hi⟩ := nearestOfFin_mem (by omega : 0 < 4) pts q.1
      rw [show f q = nearestOfFin (by omega : 0 < 4) pts q.1 from rfl, ← hi]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · rcases Finset.mem_image.mp hh with ⟨i, _, rfl⟩
      exact nearestOfFin_le (by omega : 0 < 4) pts q.1 i
  refine ⟨isCompact_euclideanCone (by norm_num : (0 : ℝ) ≤ 1),
    ⟨p0, hHK (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)⟩, H, f, hHcard, hHK, hf⟩

/-- Concrete non-degenerate witness on the Euclidean unit sphere `S² ⊆ ℝ³` (`d = 3`, `n = 4`):
there exist a 4-point hidden set `H ⊆ S²` of affine rank `2` and a nearest-neighbor oracle `f`
jointly inhabiting the preconditions of `dim_reduction_sphere` and `sphere_specialized_alg`. -/
theorem nonvacuity_sphere_dim_reduction :
    let S : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1
    ∃ (H : Finset (EuclideanSpace ℝ (Fin 3))) (f : S → EuclideanSpace ℝ (Fin 3)),
      H.card = 4 ∧
      (H : Set (EuclideanSpace ℝ (Fin 3))) ⊆ S ∧
      Module.finrank ℝ (vectorSpan ℝ (H : Set (EuclideanSpace ℝ (Fin 3)))) = 2 ∧
      IsNearestNeighborMap S (H : Set (EuclideanSpace ℝ (Fin 3))) f := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have horth : Orthonormal ℝ e := EuclideanSpace.orthonormal_single
  have he0_norm : ‖e 0‖ = 1 := horth.1 0
  have he1_norm : ‖e 1‖ = 1 := horth.1 1
  have hinner01 : ⟪e 0, e 1⟫ = 0 := horth.2 (by decide)
  have hinner00 : ⟪e 0, e 0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he0_norm]; norm_num
  have hinner11 : ⟪e 1, e 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he1_norm]; norm_num
  let pts : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦
    match i.val with
    | 0 => e 0
    | 1 => -e 0
    | 2 => e 1
    | _ => -e 1
  have hpts_inj : Function.Injective pts := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [pts] at hij
    all_goals try rfl
    all_goals exfalso
    all_goals first
      | (have h := congrArg (fun v ↦ ⟪e 0, v⟫) hij
         simp only [inner_neg_right, hinner00, hinner01, neg_zero] at h
         norm_num at h
         done)
      | (have h := congrArg (fun v ↦ ⟪e 1, v⟫) hij
         simp only [inner_neg_right, hinner11] at h
         norm_num at h)
  let H : Finset (EuclideanSpace ℝ (Fin 3)) := Finset.univ.image pts
  have hHcard : H.card = 4 := by
    rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_fin]
  have hHS : (H : Set (EuclideanSpace ℝ (Fin 3))) ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    fin_cases i
    · simp [S, pts, he0_norm]
    · simp [S, pts, he0_norm]
    · simp [S, pts, he1_norm]
    · simp [S, pts, he1_norm]
  have hspan_eq : vectorSpan ℝ (H : Set (EuclideanSpace ℝ (Fin 3))) =
      Submodule.span ℝ ({e 0, e 1} : Set (EuclideanSpace ℝ (Fin 3))) := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨x, hx, y, hy, rfl⟩
      have hmem : ∀ z ∈ H, z ∈ Submodule.span ℝ ({e 0, e 1} : Set (EuclideanSpace ℝ (Fin 3))) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
        fin_cases i
        · exact Submodule.subset_span (by simp [pts])
        · exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
        · exact Submodule.subset_span (by simp [pts])
        · exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
      exact Submodule.sub_mem _ (hmem x hx) (hmem y hy)
    · rw [Submodule.span_le]
      intro v hv
      have h2e0 : e 0 - (-e 0) ∈ vectorSpan ℝ (H : Set (EuclideanSpace ℝ (Fin 3))) :=
        vsub_mem_vectorSpan ℝ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩)
      have h2e1 : e 1 - (-e 1) ∈ vectorSpan ℝ (H : Set (EuclideanSpace ℝ (Fin 3))) :=
        vsub_mem_vectorSpan ℝ (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩)
          (Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩)
      rcases hv with rfl | rfl
      · have : e 0 = (1 / 2 : ℝ) • (e 0 - (-e 0)) := by module
        rw [this]
        exact Submodule.smul_mem _ _ h2e0
      · have : e 1 = (1 / 2 : ℝ) • (e 1 - (-e 1)) := by module
        rw [this]
        exact Submodule.smul_mem _ _ h2e1
  have hrank : Module.finrank ℝ (vectorSpan ℝ (H : Set (EuclideanSpace ℝ (Fin 3)))) = 2 := by
    rw [hspan_eq]
    let emb : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 0 else 1
    have hemb_inj : Function.Injective emb := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [emb]
    have hli : LinearIndependent ℝ ![e 0, e 1] := by
      have h := horth.linearIndependent.comp emb hemb_inj
      have heq : (e ∘ emb) = ![e 0, e 1] := by
        funext i; fin_cases i <;> rfl
      rwa [heq] at h
    have hrange : ({e 0, e 1} : Set (EuclideanSpace ℝ (Fin 3))) = Set.range ![e 0, e 1] := by
      ext x
      simp only [mem_insert_iff, mem_singleton_iff, mem_range, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      tauto
    rw [hrange, finrank_span_eq_card hli, Fintype.card_fin]
  let f : S → EuclideanSpace ℝ (Fin 3) := fun q ↦ nearestOfFin (by omega : 0 < 4) pts q.1
  have hf : IsNearestNeighborMap S (H : Set (EuclideanSpace ℝ (Fin 3))) f := by
    refine isNearestNeighborMap_iff_norm.mpr fun q ↦ ⟨?_, fun h hh ↦ ?_⟩
    · obtain ⟨i, hi⟩ := nearestOfFin_mem (by omega : 0 < 4) pts q.1
      rw [show f q = nearestOfFin (by omega : 0 < 4) pts q.1 from rfl, ← hi]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · rcases Finset.mem_image.mp hh with ⟨i, _, rfl⟩
      exact nearestOfFin_le (by omega : 0 < 4) pts q.1 i
  exact ⟨H, f, hHcard, hHS, hrank, hf⟩

end NonVacuity

end Papers.arxiv_2608_07352
