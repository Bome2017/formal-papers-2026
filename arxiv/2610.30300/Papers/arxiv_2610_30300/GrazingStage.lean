module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel P. Langlois, Akwum Onwunta,
   Jérôme Darbon, "Continuous-time analysis and algorithms for linear and convex quadratic
   programs via exactly solvable differential inclusions", arXiv:2610.30300,
   https://arxiv.org/abs/2610.30300. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30300.LocalDynamics

import PaperLib.Optimization.Convex.PolyhedralErrorBound

/-!
# Grazing-Constraint Stage Recursion and Final-Set Identity

Formalization of the iterative grazing-constraint stage selection (Step 2) and the Final-Set
Identity from Appendix B.1 of
Gabriel P. Langlois, Akwum Onwunta, and Jérôme Darbon, *"Continuous-time analysis and algorithms
for linear and convex quadratic programs via exactly solvable differential inclusions"*
(`arXiv:2610.30300`).

## Main declarations

- **Stage cone, projection, and multipliers**: `grazingStageCone`, `grazingStageProj`,
  `grazingStageMultipliers`, `nonempty_grazingStageMultipliers`, `stage_complementarity`,
  `convex_grazingStageMultipliers`, `grazingStepCommit`, `grazingStepDrop`, `grazingStepEta`.
- **Stage recursion and stabilization**: `grazingDir`, `grazingLocked`, `grazingUndecided`,
  `grazingStageZ`, `grazingStageH`, `grazingCommit`, `grazingDrop`, `grazingEta`,
  `eq_undecided`, `exists_stabilizing_stage`, `grazingStopStage`, `grazingActiveSet`,
  `grazingRidingSet`, `grazingStage_stabilizes`, `exists_commitStage_of_mem_sdiff`,
  `exists_dropStage_of_mem_sdiff`.
- **Final-Set Identity**: `lem_final_set`,
  `grazingDir_eq_pow_neg_nullProj_mul`.

## Source correspondence

Read against `sections/B_appendix_proofs.tex`
(`arXiv:2610.30300`, lines 24–52):
- Step 2 cone `K_r`, projection `z_r`, multiplier set `H_r`, and complementarity
  `\label{eq:stage_complementarity}`: `grazingStageCone`, `grazingStageProj`,
  `grazingStageMultipliers`, `nonempty_grazingStageMultipliers`, `stage_complementarity`,
  `convex_grazingStageMultipliers`.
- Commit/drop sets `U_r^+`, `D_r`, canonical multiplier `η^(r)`, undecided equations
  `\label{eq:undecided}`, stabilizing stage `s̄`, final active set `K = L_{s̄+1}`, and riding
  set `R = U_{s̄+1}`: `grazingCommit`, `grazingDrop`, `grazingEta`, `eq_undecided`,
  `exists_stabilizing_stage`, `grazingStopStage`, `grazingActiveSet`, `grazingRidingSet`,
  `grazingStage_stabilizes`.
- Lemma: `lem_final_set`, `grazingDir_eq_pow_neg_nullProj_mul`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2610_30300

open Filter InnerProductSpace Metric Set
open scoped BigOperators Matrix RealInnerProductSpace

section StageStep
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
  {L U : Finset (Fin m)} {d : EuclideanSpace ℝ (Fin n)}

/-- Stage polyhedral cone `K(L, U) = {s ∈ ker A_L : [A s]_U ≤ 0}`. -/
def grazingStageCone (A : Matrix (Fin m) (Fin n) ℝ) (L U : Finset (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {s | (∀ i ∈ L, (A *ᵥ s.ofLp) i = 0) ∧ ∀ i ∈ U, (A *ᵥ s.ofLp) i ≤ 0}

theorem grazingStageCone_def (A : Matrix (Fin m) (Fin n) ℝ) (L U : Finset (Fin m)) :
    grazingStageCone A L U =
      {s | (∀ i ∈ L, (A *ᵥ s.ofLp) i = 0) ∧ ∀ i ∈ U, (A *ᵥ s.ofLp) i ≤ 0} := by rfl

@[simp, grind =] theorem mem_grazingStageCone_iff {s : EuclideanSpace ℝ (Fin n)} :
    s ∈ grazingStageCone A L U ↔
      (∀ i ∈ L, (A *ᵥ s.ofLp) i = 0) ∧ ∀ i ∈ U, (A *ᵥ s.ofLp) i ≤ 0 := by rfl

private def stageHalfspaceVec (A : Matrix (Fin m) (Fin n) ℝ) (L U : Finset (Fin m)) :
    (L ⊕ L) ⊕ U → EuclideanSpace ℝ (Fin n)
  | Sum.inl (Sum.inl i) => rowVec A i.1
  | Sum.inl (Sum.inr i) => -rowVec A i.1
  | Sum.inr i => rowVec A i.1

private lemma mem_grazingStageCone_iff_halfspace {s : EuclideanSpace ℝ (Fin n)} :
    s ∈ grazingStageCone A L U ↔ ∀ k, ⟪stageHalfspaceVec A L U k, s⟫_ℝ ≤ 0 := by
  rw [mem_grazingStageCone_iff]
  refine ⟨fun ⟨hL, hU⟩ k ↦ ?_, fun hk ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · rcases k with (i | i) | i
    · simp [stageHalfspaceVec, hL i.1 i.2]
    · simp [stageHalfspaceVec, hL i.1 i.2]
    · simpa [stageHalfspaceVec] using hU i.1 i.2
  · have h1 : (A *ᵥ s.ofLp) i ≤ 0 := by
      simpa [stageHalfspaceVec] using hk (Sum.inl (Sum.inl ⟨i, hi⟩))
    have h2 : -(A *ᵥ s.ofLp) i ≤ 0 := by
      simpa [stageHalfspaceVec] using hk (Sum.inl (Sum.inr ⟨i, hi⟩))
    linarith
  · simpa [stageHalfspaceVec] using hk (Sum.inr ⟨i, hi⟩)

theorem zero_mem_grazingStageCone (A : Matrix (Fin m) (Fin n) ℝ) (L U : Finset (Fin m)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ grazingStageCone A L U := by
  simp [mem_grazingStageCone_iff]

theorem isClosed_grazingStageCone (A : Matrix (Fin m) (Fin n) ℝ) (L U : Finset (Fin m)) :
    IsClosed (grazingStageCone A L U) := by
  have heq : grazingStageCone A L U = {s | ∀ k, ⟪stageHalfspaceVec A L U k, s⟫_ℝ ≤ 0} := by
    ext s; exact mem_grazingStageCone_iff_halfspace
  rw [heq]
  exact (isClosed_and_convex_of_isConvexPolyhedron
    (TauCeti.isConvexPolyhedron_halfspaceInter (stageHalfspaceVec A L U) 0)).1

theorem convex_grazingStageCone (A : Matrix (Fin m) (Fin n) ℝ) (L U : Finset (Fin m)) :
    Convex ℝ (grazingStageCone A L U) := by
  have heq : grazingStageCone A L U = {s | ∀ k, ⟪stageHalfspaceVec A L U k, s⟫_ℝ ≤ 0} := by
    ext s; exact mem_grazingStageCone_iff_halfspace
  rw [heq]
  exact (isClosed_and_convex_of_isConvexPolyhedron
    (TauCeti.isConvexPolyhedron_halfspaceInter (stageHalfspaceVec A L U) 0)).2

theorem add_mem_grazingStageCone {s₁ s₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : s₁ ∈ grazingStageCone A L U) (h₂ : s₂ ∈ grazingStageCone A L U) :
    s₁ + s₂ ∈ grazingStageCone A L U := by
  rw [mem_grazingStageCone_iff] at h₁ h₂ ⊢
  exact ⟨fun i hi ↦ by simp [Matrix.mulVec_add, h₁.1 i hi, h₂.1 i hi],
    fun i hi ↦ by simpa [Matrix.mulVec_add] using add_nonpos (h₁.2 i hi) (h₂.2 i hi)⟩

/-- Stage projection `z = proj_{K(L, U)}(-Q d)`. -/
def grazingStageProj (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (L U : Finset (Fin m)) (d : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Optimization.metricProj (grazingStageCone A L U) (-Q.toEuclideanLin d)

theorem grazingStageProj_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (L U : Finset (Fin m)) (d : EuclideanSpace ℝ (Fin n)) :
    grazingStageProj Q A L U d =
      Optimization.metricProj (grazingStageCone A L U) (-Q.toEuclideanLin d) := by rfl

theorem grazingStageProj_mem (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (L U : Finset (Fin m)) (d : EuclideanSpace ℝ (Fin n)) :
    grazingStageProj Q A L U d ∈ grazingStageCone A L U :=
  Optimization.metricProj_mem ⟨0, zero_mem_grazingStageCone A L U⟩
    (isClosed_grazingStageCone A L U) (convex_grazingStageCone A L U) (-Q.toEuclideanLin d)

theorem inner_sub_grazingStageProj_le_zero (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (L U : Finset (Fin m)) (d : EuclideanSpace ℝ (Fin n))
    {s : EuclideanSpace ℝ (Fin n)} (hs : s ∈ grazingStageCone A L U) :
    ⟪-Q.toEuclideanLin d - grazingStageProj Q A L U d, s⟫_ℝ ≤ 0 := by
  have hmem := add_mem_grazingStageCone hs (grazingStageProj_mem Q A L U d)
  have hle := Optimization.inner_sub_metricProj_le_zero ⟨0, zero_mem_grazingStageCone A L U⟩
    (isClosed_grazingStageCone A L U) (convex_grazingStageCone A L U) (-Q.toEuclideanLin d) hmem
  simpa [grazingStageProj_def] using hle

theorem inner_grazingStageProj_residual_eq_zero (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (L U : Finset (Fin m)) (d : EuclideanSpace ℝ (Fin n)) :
    ⟪grazingStageProj Q A L U d, -Q.toEuclideanLin d - grazingStageProj Q A L U d⟫_ℝ = 0 := by
  have hle₁ := inner_sub_grazingStageProj_le_zero Q A L U d (grazingStageProj_mem Q A L U d)
  have hle₂ := Optimization.inner_sub_metricProj_le_zero ⟨0, zero_mem_grazingStageCone A L U⟩
    (isClosed_grazingStageCone A L U) (convex_grazingStageCone A L U) (-Q.toEuclideanLin d)
    (zero_mem_grazingStageCone A L U)
  rw [zero_sub, inner_neg_right, ← grazingStageProj_def] at hle₂
  rw [real_inner_comm]; linarith

/-- Stage multiplier set `H(L, U, d)` of vectors `η` representing `-Q d - z = Aᵀ η`. -/
def grazingStageMultipliers (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (L U : Finset (Fin m)) (d : EuclideanSpace ℝ (Fin n)) : Set (Fin m → ℝ) :=
  {η | (∀ i ∉ L ∪ U, η i = 0) ∧ (∀ i ∈ U, 0 ≤ η i) ∧
    Aᵀ.toEuclideanLin (WithLp.toLp 2 η) = -Q.toEuclideanLin d - grazingStageProj Q A L U d ∧
    ⟪grazingStageProj Q A L U d, Aᵀ.toEuclideanLin (WithLp.toLp 2 η)⟫_ℝ = 0}

theorem grazingStageMultipliers_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (L U : Finset (Fin m)) (d : EuclideanSpace ℝ (Fin n)) :
    grazingStageMultipliers Q A L U d =
      {η | (∀ i ∉ L ∪ U, η i = 0) ∧ (∀ i ∈ U, 0 ≤ η i) ∧
        Aᵀ.toEuclideanLin (WithLp.toLp 2 η) = -Q.toEuclideanLin d - grazingStageProj Q A L U d ∧
        ⟪grazingStageProj Q A L U d, Aᵀ.toEuclideanLin (WithLp.toLp 2 η)⟫_ℝ = 0} := by rfl

@[simp, grind =] theorem mem_grazingStageMultipliers_iff {η : Fin m → ℝ} :
    η ∈ grazingStageMultipliers Q A L U d ↔
      (∀ i ∉ L ∪ U, η i = 0) ∧ (∀ i ∈ U, 0 ≤ η i) ∧
        Aᵀ.toEuclideanLin (WithLp.toLp 2 η) = -Q.toEuclideanLin d - grazingStageProj Q A L U d ∧
        ⟪grazingStageProj Q A L U d, Aᵀ.toEuclideanLin (WithLp.toLp 2 η)⟫_ℝ = 0 := by rfl

/-- Existence of a stage multiplier in `H(L, U, d)` whenever `Disjoint L U`. -/
theorem nonempty_grazingStageMultipliers (hLU : Disjoint L U) (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    (grazingStageMultipliers Q A L U d).Nonempty := by
  classical
  set z := grazingStageProj Q A L U d
  set v := -Q.toEuclideanLin d - z
  have hv_le : ∀ y : EuclideanSpace ℝ (Fin n),
      (∀ k, ⟪stageHalfspaceVec A L U k, y⟫_ℝ ≤ (0 : (L ⊕ L) ⊕ U → ℝ) k) →
      ⟪v, y - 0⟫_ℝ ≤ 0 := fun y hy ↦ by
    rw [sub_zero]
    exact inner_sub_grazingStageProj_le_zero Q A L U d (mem_grazingStageCone_iff_halfspace.mpr hy)
  obtain ⟨c, hc0, -, hv_sum⟩ := TauCeti.mem_active_cone_of_forall_inner_le_zero
    (stageHalfspaceVec A L U) 0 (fun _ ↦ by simp) hv_le
  let η : Fin m → ℝ := fun i ↦
    if hiL : i ∈ L then c (Sum.inl (Sum.inl ⟨i, hiL⟩)) - c (Sum.inl (Sum.inr ⟨i, hiL⟩))
    else if hiU : i ∈ U then c (Sum.inr ⟨i, hiU⟩) else 0
  have hAη : Aᵀ.toEuclideanLin (WithLp.toLp 2 η) = v := by
    rw [transpose_toEuclideanLin_toLp, hv_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hLsum : ∑ i ∈ L, η i • rowVec A i =
        (∑ x : L, c (Sum.inl (Sum.inl x)) • stageHalfspaceVec A L U (Sum.inl (Sum.inl x))) +
        ∑ x : L, c (Sum.inl (Sum.inr x)) • stageHalfspaceVec A L U (Sum.inl (Sum.inr x)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_coe_sort L]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [η, x.2, ↓reduceDIte, stageHalfspaceVec, sub_eq_add_neg, add_smul, neg_smul,
        smul_neg, Subtype.coe_eta]
    have hUsum : ∑ i ∈ U, η i • rowVec A i =
        ∑ x : U, c (Sum.inr x) • stageHalfspaceVec A L U (Sum.inr x) := by
      rw [← Finset.sum_coe_sort U]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [η, Finset.disjoint_right.mp hLU x.2, x.2, stageHalfspaceVec]
    have hsub : ∑ i : Fin m, η i • rowVec A i = ∑ i ∈ L ∪ U, η i • rowVec A i :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        have hiL : i ∉ L := fun h ↦ hi (Finset.mem_union_left U h)
        have hiU : i ∉ U := fun h ↦ hi (Finset.mem_union_right L h)
        simp [η, hiL, hiU]).symm
    rw [hsub, Finset.sum_union hLU, hLsum, hUsum]
  refine ⟨η, fun i hi ↦ ?_, fun i hi ↦ ?_, hAη, ?_⟩
  · have hiL : i ∉ L := fun h ↦ hi (Finset.mem_union_left U h)
    have hiU : i ∉ U := fun h ↦ hi (Finset.mem_union_right L h)
    simp [η, hiL, hiU]
  · simpa [η, Finset.disjoint_right.mp hLU hi, hi] using hc0 (Sum.inr ⟨i, hi⟩)
  · rw [hAη]; exact inner_grazingStageProj_residual_eq_zero Q A L U d

/-- **Stage complementarity**: every `η ∈ H(L, U, d)`
satisfies `η_i * [A z]_i = 0` for every `i : Fin m`. -/
theorem stage_complementarity {η : Fin m → ℝ} (hη : η ∈ grazingStageMultipliers Q A L U d)
    (i : Fin m) :
    η i * (A *ᵥ (grazingStageProj Q A L U d).ofLp) i = 0 := by
  obtain ⟨hsupp, hnonneg, -, horth⟩ := mem_grazingStageMultipliers_iff.mp hη
  have hz := mem_grazingStageCone_iff.mp (grazingStageProj_mem Q A L U d)
  have hsum0 : ∑ j : Fin m, η j * (A *ᵥ (grazingStageProj Q A L U d).ofLp) j = 0 := by
    calc ∑ j : Fin m, η j * (A *ᵥ (grazingStageProj Q A L U d).ofLp) j
        = ⟪WithLp.toLp 2 η, A.toEuclideanLin (grazingStageProj Q A L U d)⟫_ℝ := by
          simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
      _ = ⟪Aᵀ.toEuclideanLin (WithLp.toLp 2 η), grazingStageProj Q A L U d⟫_ℝ :=
          (inner_transpose_toEuclideanLin A _ _).symm
      _ = 0 := by rw [real_inner_comm, horth]
  have hnonpos : ∀ j ∈ Finset.univ, η j * (A *ᵥ (grazingStageProj Q A L U d).ofLp) j ≤ 0 :=
    fun j _ ↦ by
      by_cases hjL : j ∈ L
      · simp [hz.1 j hjL]
      · by_cases hjU : j ∈ U
        · exact mul_nonpos_of_nonneg_of_nonpos (hnonneg j hjU) (hz.2 j hjU)
        · simp [hsupp j (by simp [hjL, hjU])]
  exact (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsum0 i (Finset.mem_univ i)

/-- The stage multiplier set `H(L, U, d)` is convex. -/
theorem convex_grazingStageMultipliers (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (L U : Finset (Fin m)) (d : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (grazingStageMultipliers Q A L U d) := by
  intro η₁ h₁ η₂ h₂ a b ha hb hab
  obtain ⟨hs₁, hn₁, he₁, ho₁⟩ := mem_grazingStageMultipliers_iff.mp h₁
  obtain ⟨hs₂, hn₂, he₂, ho₂⟩ := mem_grazingStageMultipliers_iff.mp h₂
  have hlin : Aᵀ.toEuclideanLin (WithLp.toLp 2 (a • η₁ + b • η₂)) =
      a • Aᵀ.toEuclideanLin (WithLp.toLp 2 η₁) + b • Aᵀ.toEuclideanLin (WithLp.toLp 2 η₂) := by
    rw [transpose_toEuclideanLin_toLp, transpose_toEuclideanLin_toLp, transpose_toEuclideanLin_toLp,
      Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [add_smul, smul_smul]
  rw [mem_grazingStageMultipliers_iff]
  refine ⟨fun i hi ↦ by simp [hs₁ i hi, hs₂ i hi],
    fun i hi ↦ add_nonneg (mul_nonneg ha (hn₁ i hi)) (mul_nonneg hb (hn₂ i hi)),
    by rw [hlin, he₁, he₂, ← add_smul, hab, one_smul],
    by rw [hlin, inner_add_right, inner_smul_right, inner_smul_right, ho₁, ho₂,
      mul_zero, mul_zero, add_zero]⟩

/-- Committed subset `U⁺ = {i ∈ U : ∃ η ∈ H(L, U, d), 0 < η i}`. -/
def grazingStepCommit (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (L U : Finset (Fin m)) (d : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) :=
  @Finset.filter (Fin m) (fun i ↦ ∃ η ∈ grazingStageMultipliers Q A L U d, 0 < η i)
    (Classical.decPred _) U

theorem grazingStepCommit_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (L U : Finset (Fin m)) (d : EuclideanSpace ℝ (Fin n)) :
    grazingStepCommit Q A L U d =
      @Finset.filter (Fin m) (fun i ↦ ∃ η ∈ grazingStageMultipliers Q A L U d, 0 < η i)
        (Classical.decPred _) U := by rfl

@[simp, grind =] theorem mem_grazingStepCommit_iff {i : Fin m} :
    i ∈ grazingStepCommit Q A L U d ↔
      i ∈ U ∧ ∃ η ∈ grazingStageMultipliers Q A L U d, 0 < η i := by
  simp [grazingStepCommit_def]

/-- Dropped subset `D = {i ∈ U : [A z]_i < 0}`. -/
def grazingStepDrop (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (L U : Finset (Fin m)) (d : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) :=
  U.filter (fun i ↦ (A *ᵥ (grazingStageProj Q A L U d).ofLp) i < 0)

theorem grazingStepDrop_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (L U : Finset (Fin m)) (d : EuclideanSpace ℝ (Fin n)) :
    grazingStepDrop Q A L U d =
      U.filter (fun i ↦ (A *ᵥ (grazingStageProj Q A L U d).ofLp) i < 0) := by rfl

@[simp, grind =] theorem mem_grazingStepDrop_iff {i : Fin m} :
    i ∈ grazingStepDrop Q A L U d ↔
      i ∈ U ∧ (A *ᵥ (grazingStageProj Q A L U d).ofLp) i < 0 := by
  simp [grazingStepDrop_def]

/-- `grazingStepCommit` and `grazingStepDrop` are disjoint by stage complementarity. -/
theorem disjoint_grazingStepCommit_grazingStepDrop (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (L U : Finset (Fin m)) (d : EuclideanSpace ℝ (Fin n)) :
    Disjoint (grazingStepCommit Q A L U d) (grazingStepDrop Q A L U d) := by
  rw [Finset.disjoint_left]
  intro i hiC hiD
  obtain ⟨-, η, hη, hηi⟩ := mem_grazingStepCommit_iff.mp hiC
  obtain ⟨-, hzi⟩ := mem_grazingStepDrop_iff.mp hiD
  exact (mul_neg_of_pos_of_neg hηi hzi).ne (stage_complementarity hη i)

/-- Existence of a stage multiplier simultaneously positive on all of `grazingStepCommit`. -/
theorem exists_strictPos_grazingStageMultipliers (hLU : Disjoint L U)
    (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    ∃ η ∈ grazingStageMultipliers Q A L U d,
      ∀ i ∈ grazingStepCommit Q A L U d, 0 < η i := by
  classical
  set S := grazingStepCommit Q A L U d
  by_cases hS : S.Nonempty
  · have hex : ∀ j : Fin m, ∃ η : Fin m → ℝ,
        j ∈ S → η ∈ grazingStageMultipliers Q A L U d ∧ 0 < η j := fun j ↦ by
      by_cases hj : j ∈ S
      · obtain ⟨-, η, hη, hpos⟩ := mem_grazingStepCommit_iff.mp hj
        exact ⟨η, fun _ ↦ ⟨hη, hpos⟩⟩
      · exact ⟨0, fun h ↦ absurd h hj⟩
    choose ηf hηf using hex
    have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
    have hw_sum : ∑ j ∈ S, (1 : ℝ) = S.card := by simp
    let η : Fin m → ℝ := S.centerMass (fun _ ↦ (1 : ℝ)) ηf
    have hη_mem : η ∈ grazingStageMultipliers Q A L U d :=
      (convex_grazingStageMultipliers Q A L U d).centerMass_mem
        (fun _ _ ↦ zero_le_one) (by rw [hw_sum]; exact hcard_pos)
        fun j hj ↦ (hηf j hj).1
    refine ⟨η, hη_mem, fun i hi ↦ ?_⟩
    have hval : η i = (S.card : ℝ)⁻¹ * ∑ j ∈ S, ηf j i := by simp [η, Finset.centerMass, hw_sum]
    rw [hval]
    refine mul_pos (inv_pos.mpr hcard_pos) (Finset.sum_pos' (fun j hj ↦ ?_) ⟨i, hi, (hηf i hi).2⟩)
    exact (mem_grazingStageMultipliers_iff.mp (hηf j hj).1).2.1 i
      (mem_grazingStepCommit_iff.mp hi).1
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    obtain ⟨η, hη⟩ := nonempty_grazingStageMultipliers hLU Q A d
    exact ⟨η, hη, fun i hi ↦ absurd (hS ▸ hi) (Finset.notMem_empty i)⟩

/-- Canonical one-step multiplier `η` strictly positive on `grazingStepCommit`. -/
def grazingStepEta (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (L U : Finset (Fin m)) (d : EuclideanSpace ℝ (Fin n)) : Fin m → ℝ :=
  @dite (Fin m → ℝ)
    (∃ η ∈ grazingStageMultipliers Q A L U d, ∀ i ∈ grazingStepCommit Q A L U d, 0 < η i)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

theorem grazingStepEta_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (L U : Finset (Fin m)) (d : EuclideanSpace ℝ (Fin n)) :
    grazingStepEta Q A L U d =
      @dite (Fin m → ℝ)
        (∃ η ∈ grazingStageMultipliers Q A L U d, ∀ i ∈ grazingStepCommit Q A L U d, 0 < η i)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

theorem grazingStepEta_mem (hLU : Disjoint L U) (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    grazingStepEta Q A L U d ∈ grazingStageMultipliers Q A L U d := by
  have hex := exists_strictPos_grazingStageMultipliers hLU Q A d
  rw [grazingStepEta_def, dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec.1

theorem grazingStepEta_pos_of_mem_commit (hLU : Disjoint L U) (Q : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n))
    {i : Fin m} (hi : i ∈ grazingStepCommit Q A L U d) :
    0 < grazingStepEta Q A L U d i := by
  have hex := exists_strictPos_grazingStageMultipliers hLU Q A d
  rw [grazingStepEta_def, dite_eq_left_of_eq_true (eq_true hex)]; exact hex.choose_spec.2 i hi

end StageStep

/-! ### Stage Recursion, Stabilization, and Final-Set Identity -/

section StageRecursion
variable {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
  {d₀ : EuclideanSpace ℝ (Fin n)} {J G : Finset (Fin m)}

private noncomputable def grazingRec (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) :
    ℕ → Finset (Fin m) × Finset (Fin m) × EuclideanSpace ℝ (Fin n)
  | 0 => (J, G, d₀)
  | k + 1 =>
    let st := grazingRec Q A d₀ J G k
    (st.1 ∪ grazingStepCommit Q A st.1 st.2.1 st.2.2,
      st.2.1 \ (grazingStepCommit Q A st.1 st.2.1 st.2.2 ∪ grazingStepDrop Q A st.1 st.2.1 st.2.2),
      grazingStageProj Q A st.1 st.2.1 st.2.2)

/-- Stage direction vector `d_r` (`0`-indexed: `d_0 = d₀`, `d_r = z_r` for `r ≥ 1`). -/
def grazingDir (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) (r : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (grazingRec Q A d₀ J G r).2.2

/-- Running locked active set `L_r` (`1`-indexed: `L_1 = J`, `L_{r+1} = L_r ∪ U_r⁺`). -/
def grazingLocked (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) (r : ℕ) : Finset (Fin m) :=
  (grazingRec Q A d₀ J G (r - 1)).1

/-- Running undecided set `U_r` (`1`-indexed: `U_1 = G`, `U_{r+1} = U_r \ (U_r⁺ ∪ D_r)`). -/
def grazingUndecided (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) (r : ℕ) : Finset (Fin m) :=
  (grazingRec Q A d₀ J G (r - 1)).2.1

/-- Stage projection `z_r = proj_{K_r}(-Q d_{r-1})` for `r ≥ 1`. -/
def grazingStageZ (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) (r : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  grazingStageProj Q A (grazingLocked Q A d₀ J G r) (grazingUndecided Q A d₀ J G r)
    (grazingDir Q A d₀ J G (r - 1))

/-- Stage multiplier set `H_r` for `r ≥ 1`. -/
def grazingStageH (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) (r : ℕ) : Set (Fin m → ℝ) :=
  grazingStageMultipliers Q A (grazingLocked Q A d₀ J G r) (grazingUndecided Q A d₀ J G r)
    (grazingDir Q A d₀ J G (r - 1))

/-- Committed grazing constraints `U_r⁺` at stage `r ≥ 1`. -/
def grazingCommit (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) (r : ℕ) : Finset (Fin m) :=
  grazingStepCommit Q A (grazingLocked Q A d₀ J G r) (grazingUndecided Q A d₀ J G r)
    (grazingDir Q A d₀ J G (r - 1))

/-- Dropped grazing constraints `D_r` at stage `r ≥ 1`. -/
def grazingDrop (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) (r : ℕ) : Finset (Fin m) :=
  grazingStepDrop Q A (grazingLocked Q A d₀ J G r) (grazingUndecided Q A d₀ J G r)
    (grazingDir Q A d₀ J G (r - 1))

/-- Canonical stage multiplier `η^(r) ∈ H_r` with `η^(r)_i > 0` for all `i ∈ U_r⁺`. -/
def grazingEta (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) (r : ℕ) : Fin m → ℝ :=
  grazingStepEta Q A (grazingLocked Q A d₀ J G r) (grazingUndecided Q A d₀ J G r)
    (grazingDir Q A d₀ J G (r - 1))

theorem grazingStageZ_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) (r : ℕ) :
    grazingStageZ Q A d₀ J G r = grazingStageProj Q A (grazingLocked Q A d₀ J G r)
      (grazingUndecided Q A d₀ J G r) (grazingDir Q A d₀ J G (r - 1)) := by rfl

theorem grazingStageH_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) (r : ℕ) :
    grazingStageH Q A d₀ J G r = grazingStageMultipliers Q A (grazingLocked Q A d₀ J G r)
      (grazingUndecided Q A d₀ J G r) (grazingDir Q A d₀ J G (r - 1)) := by rfl

theorem grazingCommit_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) (r : ℕ) :
    grazingCommit Q A d₀ J G r = grazingStepCommit Q A (grazingLocked Q A d₀ J G r)
      (grazingUndecided Q A d₀ J G r) (grazingDir Q A d₀ J G (r - 1)) := by rfl

theorem grazingDrop_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) (r : ℕ) :
    grazingDrop Q A d₀ J G r = grazingStepDrop Q A (grazingLocked Q A d₀ J G r)
      (grazingUndecided Q A d₀ J G r) (grazingDir Q A d₀ J G (r - 1)) := by rfl

theorem grazingEta_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) (r : ℕ) :
    grazingEta Q A d₀ J G r = grazingStepEta Q A (grazingLocked Q A d₀ J G r)
      (grazingUndecided Q A d₀ J G r) (grazingDir Q A d₀ J G (r - 1)) := by rfl

@[simp] theorem grazingDir_zero (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) :
    grazingDir Q A d₀ J G 0 = d₀ := by rfl

@[simp] theorem grazingLocked_one (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) :
    grazingLocked Q A d₀ J G 1 = J := by rfl

@[simp] theorem grazingUndecided_one (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) :
    grazingUndecided Q A d₀ J G 1 = G := by rfl

theorem grazingDir_succ (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) (r : ℕ) :
    grazingDir Q A d₀ J G (r + 1) = grazingStageZ Q A d₀ J G (r + 1) := by rfl

theorem grazingLocked_succ {r : ℕ} (hr : 1 ≤ r) :
    grazingLocked Q A d₀ J G (r + 1) =
      grazingLocked Q A d₀ J G r ∪ grazingCommit Q A d₀ J G r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr); rfl

theorem grazingUndecided_succ {r : ℕ} (hr : 1 ≤ r) :
    grazingUndecided Q A d₀ J G (r + 1) =
      grazingUndecided Q A d₀ J G r \
        (grazingCommit Q A d₀ J G r ∪ grazingDrop Q A d₀ J G r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr); rfl

theorem grazingCommit_subset_undecided (r : ℕ) :
    grazingCommit Q A d₀ J G r ⊆ grazingUndecided Q A d₀ J G r := fun _ hi ↦
  (mem_grazingStepCommit_iff.mp hi).1

theorem grazingDrop_subset_undecided (r : ℕ) :
    grazingDrop Q A d₀ J G r ⊆ grazingUndecided Q A d₀ J G r := fun _ hi ↦
  (mem_grazingStepDrop_iff.mp hi).1

theorem disjoint_grazingLocked_grazingUndecided (hJG : Disjoint J G) (r : ℕ) :
    Disjoint (grazingLocked Q A d₀ J G r) (grazingUndecided Q A d₀ J G r) := by
  have hrec : ∀ k : ℕ, Disjoint (grazingRec Q A d₀ J G k).1 (grazingRec Q A d₀ J G k).2.1 := by
    intro k
    induction k with
    | zero => exact hJG
    | succ k ih =>
      rw [Finset.disjoint_left]
      intro i hiL hiU
      simp only [grazingRec, Finset.mem_union, Finset.mem_sdiff] at hiL hiU
      rcases hiL with hiL | hiC
      · exact Finset.disjoint_left.mp ih hiL hiU.1
      · exact hiU.2 (Or.inl hiC)
  exact hrec (r - 1)

theorem grazingEta_mem (hJG : Disjoint J G) (r : ℕ) :
    grazingEta Q A d₀ J G r ∈ grazingStageH Q A d₀ J G r :=
  grazingStepEta_mem (disjoint_grazingLocked_grazingUndecided hJG r) Q A _

theorem grazingEta_pos_of_mem_commit (hJG : Disjoint J G) (r : ℕ) {i : Fin m}
    (hi : i ∈ grazingCommit Q A d₀ J G r) :
    0 < grazingEta Q A d₀ J G r i :=
  grazingStepEta_pos_of_mem_commit (disjoint_grazingLocked_grazingUndecided hJG r) Q A _ hi

theorem grazingLocked_mono {r₁ r₂ : ℕ} (h1 : 1 ≤ r₁) (h12 : r₁ ≤ r₂) :
    grazingLocked Q A d₀ J G r₁ ⊆ grazingLocked Q A d₀ J G r₂ := by
  induction h12 with
  | refl => exact Finset.Subset.rfl
  | step hle ih => rw [grazingLocked_succ (h1.trans hle)]; exact ih.trans Finset.subset_union_left

theorem grazingUndecided_antitone {r₁ r₂ : ℕ} (h1 : 1 ≤ r₁) (h12 : r₁ ≤ r₂) :
    grazingUndecided Q A d₀ J G r₂ ⊆ grazingUndecided Q A d₀ J G r₁ := by
  induction h12 with
  | refl => exact Finset.Subset.rfl
  | step hle ih => rw [grazingUndecided_succ (h1.trans hle)]; exact Finset.sdiff_subset.trans ih

theorem grazingLocked_subset_union_prev {r₁ r₂ : ℕ} (h1 : 1 ≤ r₁) (h12 : r₁ ≤ r₂) :
    grazingLocked Q A d₀ J G r₂ ⊆
      grazingLocked Q A d₀ J G r₁ ∪ grazingUndecided Q A d₀ J G r₁ := by
  induction h12 with
  | refl => exact Finset.subset_union_left
  | step hle ih =>
    rename_i k
    rw [grazingLocked_succ (h1.trans hle)]
    exact Finset.union_subset ih
      (((grazingCommit_subset_undecided k).trans (grazingUndecided_antitone h1 hle)).trans
        Finset.subset_union_right)

/-- **Undecided-constraint equations**: for every `r ≥ 1` and every
`i ∈ U_{r+1}`, `η i = 0` for every `η ∈ H_r`, and `[A z_r]_i = 0`. -/
theorem eq_undecided {r : ℕ} (hr : 1 ≤ r) {i : Fin m}
    (hi : i ∈ grazingUndecided Q A d₀ J G (r + 1)) :
    (∀ η ∈ grazingStageH Q A d₀ J G r, η i = 0) ∧
      (A *ᵥ (grazingStageZ Q A d₀ J G r).ofLp) i = 0 := by
  rw [grazingUndecided_succ hr, Finset.mem_sdiff, Finset.mem_union] at hi
  obtain ⟨hiU, hnot⟩ := hi
  push Not at hnot
  obtain ⟨hnotC, hnotD⟩ := hnot
  refine ⟨fun η hη ↦ ?_, ?_⟩
  · have hnonneg := (mem_grazingStageMultipliers_iff.mp hη).2.1 i hiU
    have hnotpos : ¬ 0 < η i := fun hpos ↦ hnotC (mem_grazingStepCommit_iff.mpr ⟨hiU, η, hη, hpos⟩)
    linarith
  · have hz_mem := grazingStageProj_mem Q A (grazingLocked Q A d₀ J G r)
      (grazingUndecided Q A d₀ J G r) (grazingDir Q A d₀ J G (r - 1))
    have hnonpos : (A *ᵥ (grazingStageZ Q A d₀ J G r).ofLp) i ≤ 0 :=
      (mem_grazingStageCone_iff.mp hz_mem).2 i hiU
    have hnotneg : ¬ (A *ᵥ (grazingStageZ Q A d₀ J G r).ofLp) i < 0 := fun hneg ↦
      hnotD (mem_grazingStepDrop_iff.mpr ⟨hiU, hneg⟩)
    linarith

/-- Set of active stages `r ≥ 1` where at least one constraint is committed or dropped. -/
def grazingActiveStages (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) : Set ℕ :=
  {r : ℕ | 1 ≤ r ∧ (grazingCommit Q A d₀ J G r ∪ grazingDrop Q A d₀ J G r).Nonempty}

theorem grazingActiveStages_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) :
    grazingActiveStages Q A d₀ J G =
      {r : ℕ | 1 ≤ r ∧ (grazingCommit Q A d₀ J G r ∪ grazingDrop Q A d₀ J G r).Nonempty} := by rfl

private lemma card_activeStages_Icc_add_undecided_le (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun r ↦
      (grazingCommit Q A d₀ J G r ∪ grazingDrop Q A d₀ J G r).Nonempty)).card +
      (grazingUndecided Q A d₀ J G (N + 1)).card ≤ G.card := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsub : grazingCommit Q A d₀ J G (N + 1) ∪ grazingDrop Q A d₀ J G (N + 1) ⊆
        grazingUndecided Q A d₀ J G (N + 1) :=
      Finset.union_subset (grazingCommit_subset_undecided _) (grazingDrop_subset_undecided _)
    have hcard_next : (grazingUndecided Q A d₀ J G (N + 2)).card =
        (grazingUndecided Q A d₀ J G (N + 1)).card -
          (grazingCommit Q A d₀ J G (N + 1) ∪ grazingDrop Q A d₀ J G (N + 1)).card := by
      rw [grazingUndecided_succ (Nat.succ_pos N), Finset.card_sdiff_of_subset hsub]
    rw [hIcc, Finset.filter_insert]
    split_ifs with hne
    · rw [Finset.card_insert_of_notMem (fun h ↦ by simp at h)]
      have hpos : 1 ≤ (grazingCommit Q A d₀ J G (N + 1) ∪ grazingDrop Q A d₀ J G (N + 1)).card :=
        hne.card_pos
      have hle_u := Finset.card_le_card hsub
      rw [hcard_next]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hcard_next, hne, Finset.card_empty, Nat.sub_zero]; exact ih

/-- At most `|G|` stages commit or drop a grazing constraint, so `grazingActiveStages` is finite. -/
theorem finite_grazingActiveStages (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) :
    (grazingActiveStages Q A d₀ J G).Finite := by
  by_contra hinf
  obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (G.card + 1)
  let N := F.sup id
  have hF_in : F ⊆ (Finset.Icc 1 N).filter (fun r ↦
      (grazingCommit Q A d₀ J G r ∪ grazingDrop Q A d₀ J G r).Nonempty) := by
    intro r hr; obtain ⟨hr1, hne⟩ := hFsub hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, Finset.le_sup (f := id) hr⟩, hne⟩
  have hle := (Finset.card_le_card hF_in).trans
    (Nat.le_trans (Nat.le_add_right _ _) (card_activeStages_Icc_add_undecided_le N))
  omega

/-- Last active stage `s̄` (`0` if no stage commits or drops any constraint). -/
def grazingStopStage (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) : ℕ :=
  sSup (grazingActiveStages Q A d₀ J G)

theorem grazingStopStage_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) :
    grazingStopStage Q A d₀ J G = sSup (grazingActiveStages Q A d₀ J G) := by rfl

/-- Every stage strictly after `grazingStopStage` commits and drops nothing. -/
theorem exists_stabilizing_stage (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) :
    ∀ r, grazingStopStage Q A d₀ J G < r →
      grazingCommit Q A d₀ J G r = ∅ ∧ grazingDrop Q A d₀ J G r = ∅ := by
  intro r hr
  have hbdd : BddAbove (grazingActiveStages Q A d₀ J G) :=
    (finite_grazingActiveStages Q A d₀ J G).bddAbove
  have hnot_ne : ¬ (grazingCommit Q A d₀ J G r ∪ grazingDrop Q A d₀ J G r).Nonempty := fun hne ↦
    hr.not_ge (le_csSup hbdd ⟨Nat.one_le_of_lt hr, hne⟩)
  rwa [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hnot_ne

/-- Final committed active set `K = L_{s̄ + 1}` (paper's `J⁺_*(x₀)`). -/
def grazingActiveSet (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) : Finset (Fin m) :=
  grazingLocked Q A d₀ J G (grazingStopStage Q A d₀ J G + 1)

theorem grazingActiveSet_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) :
    grazingActiveSet Q A d₀ J G =
      grazingLocked Q A d₀ J G (grazingStopStage Q A d₀ J G + 1) := by rfl

/-- Final undecided (riding) set `R = U_{s̄ + 1}`. -/
def grazingRidingSet (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) : Finset (Fin m) :=
  grazingUndecided Q A d₀ J G (grazingStopStage Q A d₀ J G + 1)

theorem grazingRidingSet_def (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) :
    grazingRidingSet Q A d₀ J G =
      grazingUndecided Q A d₀ J G (grazingStopStage Q A d₀ J G + 1) := by rfl

/-- Both `L_r` and `U_r` stabilize at `grazingActiveSet` and `grazingRidingSet` for `r > s̄`. -/
theorem grazingStage_stabilizes {r : ℕ} (hr : grazingStopStage Q A d₀ J G < r) :
    grazingLocked Q A d₀ J G r = grazingActiveSet Q A d₀ J G ∧
      grazingUndecided Q A d₀ J G r = grazingRidingSet Q A d₀ J G := by
  have hle : grazingStopStage Q A d₀ J G + 1 ≤ r := hr
  clear hr
  induction hle with
  | refl => exact ⟨rfl, rfl⟩
  | step hstep ih =>
    rename_i k
    obtain ⟨hC, hD⟩ := exists_stabilizing_stage Q A d₀ J G k hstep
    rw [grazingLocked_succ (Nat.one_le_of_lt hstep),
      grazingUndecided_succ (Nat.one_le_of_lt hstep), hC, hD]
    simpa using ih

theorem subset_grazingActiveSet (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) :
    J ⊆ grazingActiveSet Q A d₀ J G := by
  rw [grazingActiveSet_def, ← grazingLocked_one Q A d₀ J G]
  exact grazingLocked_mono le_rfl (Nat.succ_pos _)

theorem grazingActiveSet_subset (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) :
    grazingActiveSet Q A d₀ J G ⊆ J ∪ G := by
  rw [grazingActiveSet_def]
  simpa only [grazingLocked_one, grazingUndecided_one] using
    grazingLocked_subset_union_prev (Q := Q) (A := A) (d₀ := d₀) (J := J) (G := G)
      le_rfl (Nat.succ_pos _)

theorem grazingRidingSet_subset (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J G : Finset (Fin m)) :
    grazingRidingSet Q A d₀ J G ⊆ G := by
  rw [grazingRidingSet_def, ← grazingUndecided_one Q A d₀ J G]
  exact grazingUndecided_antitone le_rfl (Nat.succ_pos _)

theorem disjoint_grazingActiveSet_grazingRidingSet (hJG : Disjoint J G)
    (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) :
    Disjoint (grazingActiveSet Q A d₀ J G) (grazingRidingSet Q A d₀ J G) :=
  disjoint_grazingLocked_grazingUndecided hJG _

theorem grazingLocked_subset_grazingActiveSet {r : ℕ} (hr : 1 ≤ r) :
    grazingLocked Q A d₀ J G r ⊆ grazingActiveSet Q A d₀ J G := by
  rcases le_or_gt r (grazingStopStage Q A d₀ J G + 1) with hle | hgt
  · exact grazingLocked_mono hr hle
  · rw [(grazingStage_stabilizes (Nat.lt_of_succ_lt hgt)).1]

theorem grazingRidingSet_subset_grazingUndecided {r : ℕ} (hr : 1 ≤ r) :
    grazingRidingSet Q A d₀ J G ⊆ grazingUndecided Q A d₀ J G r := by
  rcases le_or_gt r (grazingStopStage Q A d₀ J G + 1) with hle | hgt
  · exact grazingUndecided_antitone hr hle
  · rw [(grazingStage_stabilizes (Nat.lt_of_succ_lt hgt)).2]

/-- When `G = ∅`, the stage recursion terminates immediately at `s̄ = 0`, `K = J`, `R = ∅`. -/
theorem grazingStopStage_empty (Q : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (d₀ : EuclideanSpace ℝ (Fin n)) (J : Finset (Fin m)) :
    grazingStopStage Q A d₀ J ∅ = 0 ∧
      grazingActiveSet Q A d₀ J ∅ = J ∧
      grazingRidingSet Q A d₀ J ∅ = ∅ := by
  have hempty : grazingActiveStages Q A d₀ J ∅ = ∅ := by
    ext r; simp only [grazingActiveStages_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hr hne
    have hsub : grazingCommit Q A d₀ J ∅ r ∪ grazingDrop Q A d₀ J ∅ r ⊆
        grazingUndecided Q A d₀ J ∅ r :=
      Finset.union_subset (grazingCommit_subset_undecided _) (grazingDrop_subset_undecided _)
    have hU : grazingUndecided Q A d₀ J ∅ r ⊆ ∅ := by
      simpa only [grazingUndecided_one] using
        grazingUndecided_antitone (Q := Q) (A := A) (d₀ := d₀) (J := J) (G := ∅) le_rfl hr
    obtain ⟨i, hi⟩ := hne
    exact Finset.notMem_empty i (hU (hsub hi))
  have hs : grazingStopStage Q A d₀ J ∅ = 0 := by
    rw [grazingStopStage_def, hempty, csSup_empty]; rfl
  exact ⟨hs, by simp [grazingActiveSet_def, hs], by simp [grazingRidingSet_def, hs]⟩

/-- Every `i ∈ K \ J` is committed at a stage `r ∈ [1, s̄]` and stays undecided before stage `r`. -/
theorem exists_commitStage_of_mem_sdiff {i : Fin m}
    (hi : i ∈ grazingActiveSet Q A d₀ J G \ J) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ grazingStopStage Q A d₀ J G ∧
      i ∈ grazingCommit Q A d₀ J G r ∧
      ∀ j : ℕ, 1 ≤ j → j < r → i ∈ grazingUndecided Q A d₀ J G (j + 1) := by
  obtain ⟨hiK, hiJ⟩ := Finset.mem_sdiff.mp hi
  have hbase : ∀ k : ℕ, i ∈ grazingLocked Q A d₀ J G (k + 1) →
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧ i ∈ grazingCommit Q A d₀ J G r ∧
        ∀ j : ℕ, 1 ≤ j → j < r → i ∈ grazingUndecided Q A d₀ J G (j + 1) := by
    intro k
    induction k with
    | zero => intro h; exact absurd (by simpa using h) hiJ
    | succ k ih =>
      intro hk
      rw [grazingLocked_succ (Nat.succ_pos k), Finset.mem_union] at hk
      rcases hk with hkL | hkC
      · obtain ⟨r, hr1, hrk, hrc, hru⟩ := ih hkL
        exact ⟨r, hr1, hrk.trans (Nat.le_succ k), hrc, hru⟩
      · refine ⟨k + 1, Nat.succ_pos k, le_rfl, hkC, fun j _ hjk ↦ ?_⟩
        exact grazingUndecided_antitone (Nat.succ_pos j) hjk (grazingCommit_subset_undecided _ hkC)
  exact hbase (grazingStopStage Q A d₀ J G) hiK

/-- Every `i ∈ G \ (K ∪ R)` is dropped at a stage `r ∈ [1, s̄]` and stays undecided before `r`. -/
theorem exists_dropStage_of_mem_sdiff {i : Fin m}
    (hi : i ∈ G \ (grazingActiveSet Q A d₀ J G ∪ grazingRidingSet Q A d₀ J G)) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ grazingStopStage Q A d₀ J G ∧
      i ∈ grazingDrop Q A d₀ J G r ∧
      ∀ j : ℕ, 1 ≤ j → j < r → i ∈ grazingUndecided Q A d₀ J G (j + 1) := by
  obtain ⟨hiG, hiKR⟩ := Finset.mem_sdiff.mp hi
  rw [Finset.mem_union] at hiKR; push Not at hiKR
  obtain ⟨hiK, hiR⟩ := hiKR
  have hbase : ∀ k : ℕ, i ∉ grazingUndecided Q A d₀ J G (k + 1) →
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧ i ∈ grazingDrop Q A d₀ J G r ∧
        ∀ j : ℕ, 1 ≤ j → j < r → i ∈ grazingUndecided Q A d₀ J G (j + 1) := by
    intro k
    induction k with
    | zero => intro h; exact absurd hiG (by simpa using h)
    | succ k ih =>
      intro hk
      by_cases hprev : i ∈ grazingUndecided Q A d₀ J G (k + 1)
      · rw [grazingUndecided_succ (Nat.succ_pos k), Finset.mem_sdiff, Finset.mem_union] at hk
        push Not at hk
        rcases hk hprev with hiC | hiD
        · exfalso; apply hiK
          have hmem : i ∈ grazingLocked Q A d₀ J G (k + 2) := by
            rw [grazingLocked_succ (Nat.succ_pos k)]; exact Finset.mem_union_right _ hiC
          exact grazingLocked_subset_grazingActiveSet (Nat.succ_pos _) hmem
        · exact ⟨k + 1, Nat.succ_pos k, le_rfl, hiD, fun j _ hjk ↦
            grazingUndecided_antitone (Nat.succ_pos j) hjk hprev⟩
      · obtain ⟨r, hr1, hrk, hrd, hru⟩ := ih hprev
        exact ⟨r, hr1, hrk.trans (Nat.le_succ k), hrd, hru⟩
  exact hbase (grazingStopStage Q A d₀ J G) hiR

/-- **Final-set identity**: for `Disjoint J G` and every `r ≥ 1`,
every `η ∈ H_r` is supported on `L_{r+1} ⊆ K`, `z_r ∈ ker A_K`,
`-Q d_{r-1} = z_r + A_Kᵀ η_K`, and `d_r = z_r = -P^⊥_K Q d_{r-1} = (-P^⊥_K Q)^r d₀`. -/
theorem lem_final_set (hJG : Disjoint J G) {r : ℕ} (hr : 1 ≤ r) :
    let K := grazingActiveSet Q A d₀ J G
    grazingLocked Q A d₀ J G (r + 1) ⊆ K ∧
      (∀ η ∈ grazingStageH Q A d₀ J G r,
        ∀ i ∉ grazingLocked Q A d₀ J G (r + 1), η i = 0) ∧
      (∀ i ∈ K, (A *ᵥ (grazingStageZ Q A d₀ J G r).ofLp) i = 0) ∧
      (∀ η ∈ grazingStageH Q A d₀ J G r,
        -Q.toEuclideanLin (grazingDir Q A d₀ J G (r - 1)) =
          grazingStageZ Q A d₀ J G r +
            (submatrixRows A K)ᵀ.toEuclideanLin (WithLp.toLp 2 (fun j : K ↦ η j.1))) ∧
      grazingDir Q A d₀ J G r = grazingStageZ Q A d₀ J G r ∧
      grazingStageZ Q A d₀ J G r =
        -(nullProj A K * Q).toEuclideanLin (grazingDir Q A d₀ J G (r - 1)) := by
  intro K
  have hsubK : grazingLocked Q A d₀ J G (r + 1) ⊆ K :=
    grazingLocked_subset_grazingActiveSet (Nat.succ_pos r)
  have hsupp : ∀ η ∈ grazingStageH Q A d₀ J G r,
      ∀ i ∉ grazingLocked Q A d₀ J G (r + 1), η i = 0 := by
    intro η hη i hi
    rw [grazingLocked_succ hr, Finset.mem_union] at hi; push Not at hi
    obtain ⟨hiL, hiC⟩ := hi
    by_cases hiU : i ∈ grazingUndecided Q A d₀ J G r
    · by_cases hiD : i ∈ grazingDrop Q A d₀ J G r
      · exact (mul_eq_zero.mp (stage_complementarity hη i)).resolve_right
          (mem_grazingStepDrop_iff.mp hiD).2.ne
      · exact (eq_undecided hr (by
          rw [grazingUndecided_succ hr, Finset.mem_sdiff, Finset.mem_union]
          exact ⟨hiU, not_or.mpr ⟨hiC, hiD⟩⟩)).1 η hη
    · exact (mem_grazingStageMultipliers_iff.mp hη).1 i (by simp [hiL, hiU])
  have hkerK : ∀ i ∈ K, (A *ᵥ (grazingStageZ Q A d₀ J G r).ofLp) i = 0 := by
    intro i hiK
    have hiLU : i ∈ grazingLocked Q A d₀ J G (r + 1) ∪ grazingUndecided Q A d₀ J G (r + 1) := by
      rcases le_or_gt (r + 1) (grazingStopStage Q A d₀ J G + 1) with hle | hgt
      · exact grazingLocked_subset_union_prev (Nat.succ_pos r) hle hiK
      · rw [(grazingStage_stabilizes (Nat.lt_of_succ_lt hgt)).1]
        exact Finset.mem_union_left _ hiK
    rw [Finset.mem_union, grazingLocked_succ hr, Finset.mem_union] at hiLU
    rcases hiLU with (hiL | hiC) | hiU'
    · exact (mem_grazingStageCone_iff.mp (grazingStageProj_mem Q A _ _ _)).1 i hiL
    · have hη := grazingEta_mem (Q := Q) (A := A) (d₀ := d₀) hJG r
      have hpos := grazingEta_pos_of_mem_commit (Q := Q) (A := A) (d₀ := d₀) hJG r hiC
      exact (mul_eq_zero.mp (stage_complementarity hη i)).resolve_left hpos.ne'
    · exact (eq_undecided hr hiU').2
  have hdecomp : ∀ η ∈ grazingStageH Q A d₀ J G r,
      -Q.toEuclideanLin (grazingDir Q A d₀ J G (r - 1)) =
        grazingStageZ Q A d₀ J G r +
          (submatrixRows A K)ᵀ.toEuclideanLin (WithLp.toLp 2 (fun j : K ↦ η j.1)) := by
    intro η hη
    have hT : Aᵀ.toEuclideanLin (WithLp.toLp 2 η) =
        (submatrixRows A K)ᵀ.toEuclideanLin (WithLp.toLp 2 (fun j : K ↦ η j.1)) :=
      transpose_toEuclideanLin_eq_submatrixRows A K η fun i hi ↦
        hsupp η hη i fun h ↦ hi (hsubK h)
    have hres := (mem_grazingStageMultipliers_iff.mp hη).2.2.1
    rw [hT, ← grazingStageZ_def] at hres
    calc -Q.toEuclideanLin (grazingDir Q A d₀ J G (r - 1))
        = grazingStageZ Q A d₀ J G r +
            (-Q.toEuclideanLin (grazingDir Q A d₀ J G (r - 1)) -
              grazingStageZ Q A d₀ J G r) := by abel
      _ = grazingStageZ Q A d₀ J G r +
            (submatrixRows A K)ᵀ.toEuclideanLin (WithLp.toLp 2 (fun j : K ↦ η j.1)) := by
          rw [← hres]
  have hdir_eq : grazingDir Q A d₀ J G r = grazingStageZ Q A d₀ J G r := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hr); rfl
  have hz_proj : grazingStageZ Q A d₀ J G r =
      -(nullProj A K * Q).toEuclideanLin (grazingDir Q A d₀ J G (r - 1)) := by
    have hη := grazingEta_mem (Q := Q) (A := A) (d₀ := d₀) hJG r
    have h1 := congrArg (nullProj A K).toEuclideanLin (hdecomp _ hη)
    have hnull_T : (nullProj A K).toEuclideanLin
        ((submatrixRows A K)ᵀ.toEuclideanLin
          (WithLp.toLp 2 (fun j : K ↦ grazingEta Q A d₀ J G r j.1))) = 0 := by
      apply WithLp.ofLp_injective 2
      change nullProj A K *ᵥ ((submatrixRows A K)ᵀ *ᵥ fun j : K ↦ grazingEta Q A d₀ J G r j.1) = 0
      rw [Matrix.mulVec_mulVec, nullProj_mul_transpose_submatrixRows, Matrix.zero_mulVec]
    rw [map_neg, map_add, nullProj_apply_eq_self hkerK, hnull_T, add_zero] at h1
    rw [← h1]; apply WithLp.ofLp_injective 2; simp [Matrix.mulVec_mulVec]
  exact ⟨hsubK, hsupp, hkerK, hdecomp, hdir_eq, hz_proj⟩

/-- Power formula `d_r = (-P^⊥_K Q)^r d₀` for all `r : ℕ`
(consequence of `\label{lem:final_set}`). -/
theorem grazingDir_eq_pow_neg_nullProj_mul (hJG : Disjoint J G) (r : ℕ) :
    grazingDir Q A d₀ J G r =
      ((-(nullProj A (grazingActiveSet Q A d₀ J G) * Q)) ^ r).toEuclideanLin d₀ := by
  set K := grazingActiveSet Q A d₀ J G
  induction r with
  | zero => apply WithLp.ofLp_injective 2; simp
  | succ r ih =>
    have hlem := lem_final_set (Q := Q) (A := A) (d₀ := d₀) hJG (Nat.succ_pos r)
    rw [hlem.2.2.2.2.1, hlem.2.2.2.2.2, Nat.succ_sub_one, ih]
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_neg, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord,
      toEuclideanLin_apply_coord, Matrix.mulVec_mulVec, pow_succ', Matrix.neg_mul,
      Matrix.neg_mulVec]

end StageRecursion

end Papers.arxiv_2610_30300
