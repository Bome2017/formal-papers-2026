module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam N. Elmachtoub, Tianyi Lin, Wenxuan
   Liu, "Preventing Model Extraction in Contextual Linear Optimization", arXiv:2610.29918 (v1),
   https://arxiv.org/abs/2610.29918. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29918.PolytopeGeometry

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Loss Calibration, Vulnerability Identification, and Restricted Identifiability

Formalization of `sec/attacker.tex` (L5–L35), `sec/app.tex` (L1–L31, L255–L259), and
`sec/app-proof.tex` (L11–L61, L166–L175, L222–L226) of `arXiv:2610.29918v1`.

## Main declarations

- `invFeasibleSet`, `IsInvFeasibilityLoss`, `singleContextLoss`, `CalibratesPredLoss`,
  `globalConsistentSet`, `globalZeroPredSet`, `lem_invariant_calibration_equiv`,
  `lem_invariant_calibration_all_or_none`, `lem_invariant_calibration_hypercube_witness`,
  `lem_invariant_calibration_hypercube`
- `HasDependentFacetNormalsOn`, `HasDependentFacetNormals`, `exists_preimage_of_rank_eq`,
  `exists_matrix_mul_eq_of_ker_le`, `thm_loss_cali_cond`, `thm_loss_cali_cond_calibrates`,
  `prop_edge_sample`, `candidateSpace`, `prop_one_dim_suff_condition`,
  `coro_calibrate_condition_DM`, `mem_candidateSpace_iff_proj_mul_eq_zero`,
  `lem_restricted_identifiability`

## Formalization notes

None.
-/

public section

open Set Filter Topology
open scoped InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2610_29918

variable {n m d : ℕ}

/-- The inverse feasible set $\mathcal{P}_{\mathrm{inv}}(S, D)$ (`sec/attacker.tex`). -/
noncomputable def invFeasibleSet (S : Set (EuclideanSpace ℝ (Fin n)))
    (D : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))) :
    Set (Matrix (Fin n) (Fin d) ℝ) :=
  {P | P ≠ 0 ∧ ∀ p ∈ D, p.2 ∈ optSet S (P.toEuclideanLin p.1)}

theorem invFeasibleSet_def (S D) : invFeasibleSet (n := n) (d := d) S D =
    {P | P ≠ 0 ∧ ∀ p ∈ D, p.2 ∈ optSet S (P.toEuclideanLin p.1)} := (rfl)

@[simp, grind =]
theorem mem_invFeasibleSet_iff {S : Set (EuclideanSpace ℝ (Fin n))}
    {D : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))}
    {P : Matrix (Fin n) (Fin d) ℝ} :
    P ∈ invFeasibleSet S D ↔ P ≠ 0 ∧ ∀ p ∈ D, p.2 ∈ optSet S (P.toEuclideanLin p.1) := Iff.rfl

/-- An inverse feasibility loss $L(P^a, P^{DM}; D)$ on query-response datasets of vertex
decisions $w_i \in V$ (`sec/model.tex:7,15`, `sec/attacker.tex:10-12`, `sec/app.tex:87`). -/
def IsInvFeasibilityLoss {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    (L : Matrix (Fin n) (Fin d) ℝ → Matrix (Fin n) (Fin d) ℝ →
      List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) → ℝ) : Prop :=
  ∀ P_DM D, (∀ p ∈ D, p.2 ∈ (hP.vertices : Set (EuclideanSpace ℝ (Fin n)))) →
    ∀ P_a ≠ 0, 0 ≤ L P_a P_DM D ∧ (L P_a P_DM D = 0 ↔ P_a ∈ invFeasibleSet P.carrier {p | p ∈ D})

theorem isInvFeasibilityLoss_def {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    (L) : IsInvFeasibilityLoss (d := d) hP L = (∀ P_DM D, (∀ p ∈ D, p.2 ∈ (hP.vertices : Set _)) →
      ∀ P_a ≠ 0, 0 ≤ L P_a P_DM D ∧
        (L P_a P_DM D = 0 ↔ P_a ∈ invFeasibleSet P.carrier {p | p ∈ D})) := (rfl)

/-- Single-context evaluation $L(P^a, P^{DM}; [(x, w^\star(P^{DM} x))])$ (`sec/attacker.tex`). -/
noncomputable def singleContextLoss
    (L : Matrix (Fin n) (Fin d) ℝ → Matrix (Fin n) (Fin d) ℝ →
      List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) → ℝ)
    (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P_a P_DM : Matrix (Fin n) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  L P_a P_DM [(x, wStar (P_DM.toEuclideanLin x))]

theorem singleContextLoss_def (L wStar P_a P_DM x) :
    singleContextLoss (n := n) (d := d) L wStar P_a P_DM x =
      L P_a P_DM [(x, wStar (P_DM.toEuclideanLin x))] := (rfl)

theorem singleContextLoss_eq_zero_iff {P : LinearPolytope n m}
    {hP : IsIrredundantCompactPolytope P}
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar)
    {L : Matrix (Fin n) (Fin d) ℝ → Matrix (Fin n) (Fin d) ℝ →
      List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) → ℝ}
    (hL : IsInvFeasibilityLoss hP L) {P_a P_DM : Matrix (Fin n) (Fin d) ℝ}
    (hPa : P_a ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    singleContextLoss L wStar P_a P_DM x = 0 ↔
      wStar (P_DM.toEuclideanLin x) ∈ optSet P.carrier (P_a.toEuclideanLin x) := by
  have hmem : ∀ p ∈ [(x, wStar (P_DM.toEuclideanLin x))], p.2 ∈ (hP.vertices : Set _) := by
    rintro p hp; rw [List.mem_singleton.mp hp, Finset.mem_coe, hP.mem_vertices_iff]
    exact ((isOptimalVertexSelector_iff.mp hwStar) _).2
  rw [singleContextLoss_def, (hL P_DM _ hmem P_a hPa).2, mem_invFeasibleSet_iff]
  simp only [Set.mem_ofPred_eq, List.mem_singleton]
  exact ⟨fun h ↦ h.2 _ rfl, fun h ↦ ⟨hPa, fun p hp ↦ hp ▸ h⟩⟩

/-- Calibration condition (`def:vulnerable-condition`). -/
def CalibratesPredLoss {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P_DM : Matrix (Fin n) (Fin d) ℝ)
    (L : Matrix (Fin n) (Fin d) ℝ → Matrix (Fin n) (Fin d) ℝ →
      List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) → ℝ) : Prop :=
  IsInvFeasibilityLoss hP L ∧ ∀ P_a : Matrix (Fin n) (Fin d) ℝ, P_a ≠ 0 →
    ((∀ x, P_DM.toEuclideanLin x ≠ 0 → singleContextLoss L wStar P_a P_DM x = 0) ↔
      (∀ x, P_DM.toEuclideanLin x ≠ 0 → predLoss P_a P_DM x = 0))

theorem calibratesPredLoss_def {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    (wStar P_DM L) : CalibratesPredLoss (d := d) hP wStar P_DM L = (IsInvFeasibilityLoss hP L ∧
      ∀ P_a : Matrix (Fin n) (Fin d) ℝ, P_a ≠ 0 →
        ((∀ x, P_DM.toEuclideanLin x ≠ 0 → singleContextLoss L wStar P_a P_DM x = 0) ↔
          (∀ x, P_DM.toEuclideanLin x ≠ 0 → predLoss P_a P_DM x = 0))) := (rfl)

/-- The set $\mathcal{F}$ of globally decision-consistent matrices (`sec/app-proof.tex`). -/
noncomputable def globalConsistentSet (S : Set (EuclideanSpace ℝ (Fin n)))
    (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P_DM : Matrix (Fin n) (Fin d) ℝ) : Set (Matrix (Fin n) (Fin d) ℝ) :=
  {P_a | P_a ≠ 0 ∧ ∀ x, P_DM.toEuclideanLin x ≠ 0 →
    wStar (P_DM.toEuclideanLin x) ∈ optSet S (P_a.toEuclideanLin x)}

theorem globalConsistentSet_def (S wStar P_DM) :
    globalConsistentSet (n := n) (d := d) S wStar P_DM = {P_a | P_a ≠ 0 ∧ ∀ x,
      P_DM.toEuclideanLin x ≠ 0 →
        wStar (P_DM.toEuclideanLin x) ∈ optSet S (P_a.toEuclideanLin x)} := (rfl)

@[simp, grind =]
theorem mem_globalConsistentSet_iff {S : Set (EuclideanSpace ℝ (Fin n))}
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {P_DM P_a : Matrix (Fin n) (Fin d) ℝ} :
    P_a ∈ globalConsistentSet S wStar P_DM ↔ P_a ≠ 0 ∧ ∀ x, P_DM.toEuclideanLin x ≠ 0 →
      wStar (P_DM.toEuclideanLin x) ∈ optSet S (P_a.toEuclideanLin x) := Iff.rfl

/-- The set $\mathcal{G}$ of matrices with globally vanishing `predLoss` (`sec/app-proof.tex`).
-/
noncomputable def globalZeroPredSet (P_DM : Matrix (Fin n) (Fin d) ℝ) :
    Set (Matrix (Fin n) (Fin d) ℝ) :=
  {P_a | P_a ≠ 0 ∧ ∀ x, P_DM.toEuclideanLin x ≠ 0 → predLoss P_a P_DM x = 0}

theorem globalZeroPredSet_def (P_DM) : globalZeroPredSet (n := n) (d := d) P_DM =
    {P_a | P_a ≠ 0 ∧ ∀ x, P_DM.toEuclideanLin x ≠ 0 → predLoss P_a P_DM x = 0} := (rfl)

@[simp, grind =]
theorem mem_globalZeroPredSet_iff {P_DM P_a : Matrix (Fin n) (Fin d) ℝ} :
    P_a ∈ globalZeroPredSet P_DM ↔
      P_a ≠ 0 ∧ ∀ x, P_DM.toEuclideanLin x ≠ 0 → predLoss P_a P_DM x = 0 := Iff.rfl

/-- `globalZeroPredSet P_DM ⊆ globalConsistentSet S wStar P_DM` (`sec/app-proof.tex`). -/
theorem globalZeroPredSet_subset_globalConsistentSet {S : Set (EuclideanSpace ℝ (Fin n))}
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : ∀ c, wStar c ∈ optSet S c) (P_DM : Matrix (Fin n) (Fin d) ℝ) :
    globalZeroPredSet P_DM ⊆ globalConsistentSet S wStar P_DM := fun P_a hPa ↦ by
  refine ⟨hPa.1, fun x hx ↦ ?_⟩
  obtain ⟨γ, hγ, hsmul⟩ :=
    (extAngle_eq_zero_of_ne_zero_right hx).mp (predLoss_def P_a P_DM x ▸ hPa.2 x hx)
  rw [hsmul, optSet_smul_pos S hγ]; exact hwStar _

/-- **Loss-calibration equivalence (`lem:invariant-calibration`, part 1)**. -/
theorem lem_invariant_calibration_equiv {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) {P_DM : Matrix (Fin n) (Fin d) ℝ}
    {L : Matrix (Fin n) (Fin d) ℝ → Matrix (Fin n) (Fin d) ℝ →
      List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) → ℝ}
    (hL : IsInvFeasibilityLoss hP L) :
    CalibratesPredLoss hP wStar P_DM L ↔
      globalConsistentSet P.carrier wStar P_DM = globalZeroPredSet P_DM := by
  refine ⟨fun ⟨_, hcal⟩ ↦ Subset.antisymm
    (fun P_a hPa ↦ ⟨hPa.1, (hcal P_a hPa.1).mp fun x hx ↦
      (singleContextLoss_eq_zero_iff hwStar hL hPa.1 x).mpr (hPa.2 x hx)⟩)
    (globalZeroPredSet_subset_globalConsistentSet
      (fun c ↦ ((isOptimalVertexSelector_iff.mp hwStar) c).1) P_DM),
    fun heq ↦ ⟨hL, fun P_a hPa ↦ ?_⟩⟩
  have hmem := congrArg (P_a ∈ ·) heq
  simp only [mem_globalConsistentSet_iff, mem_globalZeroPredSet_iff] at hmem
  exact Iff.trans (forall₂_congr fun x _ ↦ singleContextLoss_eq_zero_iff hwStar hL hPa x)
    ⟨fun h ↦ (hmem.mp ⟨hPa, h⟩).2, fun h ↦ (hmem.mpr ⟨hPa, h⟩).2⟩

/-- **Calibration invariance (`lem:invariant-calibration`, part 1)**. -/
theorem lem_invariant_calibration_all_or_none {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) (P_DM : Matrix (Fin n) (Fin d) ℝ) :
    (∀ L, IsInvFeasibilityLoss hP L → CalibratesPredLoss hP wStar P_DM L) ∨
      (∀ L, IsInvFeasibilityLoss hP L → ¬ CalibratesPredLoss hP wStar P_DM L) := by
  by_cases hfg : globalConsistentSet P.carrier wStar P_DM = globalZeroPredSet P_DM
  · exact Or.inl fun L hL ↦ (lem_invariant_calibration_equiv hP hwStar hL).mpr hfg
  · exact Or.inr fun L hL ↦ mt (lem_invariant_calibration_equiv hP hwStar hL).mp hfg

private lemma range_toEuclideanLin_eq_top_of_rank_eq {M : Matrix (Fin n) (Fin d) ℝ}
    (hrank : M.rank = n) : LinearMap.range M.toEuclideanLin = ⊤ :=
  Submodule.eq_top_of_finrank_eq
    (by rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hrank, finrank_euclideanSpace_fin])

/-- Every vector `c : EuclideanSpace ℝ (Fin n)` has a preimage when `M.rank = n`. -/
theorem exists_preimage_of_rank_eq {M : Matrix (Fin n) (Fin d) ℝ} (hrank : M.rank = n)
    (c : EuclideanSpace ℝ (Fin n)) : ∃ x : EuclideanSpace ℝ (Fin d), M.toEuclideanLin x = c :=
  LinearMap.range_eq_top.mp (range_toEuclideanLin_eq_top_of_rank_eq hrank) c

/-- If `P_DM.rank = n` and `ker P_DM.toEuclideanLin ≤ ker P_a.toEuclideanLin`, then
`P_a = B * P_DM` for some `B : Matrix (Fin n) (Fin n) ℝ`. -/
theorem exists_matrix_mul_eq_of_ker_le {P_DM P_a : Matrix (Fin n) (Fin d) ℝ}
    (hrank : P_DM.rank = n)
    (hker : LinearMap.ker P_DM.toEuclideanLin ≤ LinearMap.ker P_a.toEuclideanLin) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, P_a = B * P_DM := by
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective
    P_DM.toEuclideanLin (range_toEuclideanLin_eq_top_of_rank_eq hrank)
  refine ⟨Matrix.toEuclideanLin.symm (P_a.toEuclideanLin ∘ₗ R),
    Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ ?_)⟩
  have hsub0 : P_a.toEuclideanLin (x - R (P_DM.toEuclideanLin x)) = 0 := hker <| by
    rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply (f := P_DM.toEuclideanLin), hR,
      LinearMap.id_apply, sub_self]
  rw [map_sub, sub_eq_zero] at hsub0; simp [Matrix.toLpLin_mul_same, ← hsub0]

private lemma toEuclideanLin_transpose_mul_self {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪U.toEuclideanLin u, U.toEuclideanLin v⟫_ℝ = ⟪u, v⟫_ℝ := by
  have hadj : Uᵀ.toEuclideanLin = U.toEuclideanLin.adjoint := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint U
  rw [← LinearMap.adjoint_inner_right, ← hadj, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, hU, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma norm_toEuclideanLin_of_orth {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ * U = 1) (u : EuclideanSpace ℝ (Fin n)) : ‖U.toEuclideanLin u‖ = ‖u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simpa [real_inner_self_eq_norm_sq] using toEuclideanLin_transpose_mul_self hU u u

private lemma mem_optSet_hypercube_iff {S : Set (EuclideanSpace ℝ (Fin n))}
    {w0 : EuclideanSpace ℝ (Fin n)} {ℓ : ℝ} (hℓ : 0 < ℓ) {U : Matrix (Fin n) (Fin n) ℝ}
    (hcube : S = {w : EuclideanSpace ℝ (Fin n) | ∃ z : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n, z i ∈ Set.Icc (0 : ℝ) 1) ∧ w = w0 + ℓ • WithLp.toLp 2 (U *ᵥ z.ofLp)})
    {c z : EuclideanSpace ℝ (Fin n)} (hz : ∀ i : Fin n, z i ∈ Set.Icc (0 : ℝ) 1) :
    w0 + ℓ • WithLp.toLp 2 (U *ᵥ z.ofLp) ∈ optSet S c ↔
      ∀ i, (0 < (Uᵀ.toEuclideanLin c) i → z i = 0) ∧
        ((Uᵀ.toEuclideanLin c) i < 0 → z i = 1) := by
  have hadj : Uᵀ.toEuclideanLin = U.toEuclideanLin.adjoint := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint U
  have hdiff : ∀ z' : EuclideanSpace ℝ (Fin n),
      ⟪c, w0 + ℓ • WithLp.toLp 2 (U *ᵥ z'.ofLp)⟫_ℝ -
        ⟪c, w0 + ℓ • WithLp.toLp 2 (U *ᵥ z.ofLp)⟫_ℝ =
        ℓ * ∑ i : Fin n, (Uᵀ.toEuclideanLin c) i * (z' i - z i) := fun z' ↦ by
    change ⟪c, w0 + ℓ • U.toEuclideanLin z'⟫_ℝ - ⟪c, w0 + ℓ • U.toEuclideanLin z⟫_ℝ = _
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      ← LinearMap.adjoint_inner_left, ← LinearMap.adjoint_inner_left, ← hadj]
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Finset.mul_sum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [mem_optSet_iff]
  refine ⟨fun ⟨_, hmin⟩ i ↦ ?_, fun hcoord ↦ ⟨by rw [hcube]; exact ⟨z, hz, rfl⟩, fun y hy ↦ ?_⟩⟩
  · have hstep : ∀ val ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (Uᵀ.toEuclideanLin c) i * (val - z i) :=
        fun val hval ↦ by
      let z' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ if j = i then val else z j)
      have hle := sub_nonneg.mpr (hmin _ (by rw [hcube]; exact ⟨z', fun j ↦ by
        by_cases hj : j = i <;> simp [z', hj, hval, hz j], rfl⟩))
      rw [hdiff z', Finset.sum_eq_single i (fun j _ hj ↦ by simp [z', hj]) (by simp)] at hle
      simpa [z'] using nonneg_of_mul_nonneg_right hle hℓ
    exact ⟨fun hp ↦ (mul_eq_zero.mp (le_antisymm (by linarith [hstep 0 ⟨le_rfl, zero_le_one⟩])
        (mul_nonneg hp.le (hz i).1))).resolve_left hp.ne',
      fun hn ↦ by linarith [(mul_eq_zero.mp (le_antisymm (mul_nonpos_of_nonpos_of_nonneg hn.le
        (sub_nonneg.mpr (hz i).2)) (hstep 1 ⟨zero_le_one, le_rfl⟩))).resolve_left hn.ne]⟩
  · rw [hcube] at hy; obtain ⟨z', hz', rfl⟩ := hy; rw [← sub_nonneg, hdiff z']
    refine mul_nonneg hℓ.le (Finset.sum_nonneg fun i _ ↦ ?_)
    rcases lt_trichotomy ((Uᵀ.toEuclideanLin c) i) 0 with hlt | heq | hgt
    · rw [(hcoord i).2 hlt]
      exact mul_nonneg_of_nonpos_of_nonpos hlt.le (sub_nonpos.mpr (hz' i).2)
    · simp [heq]
    · rw [(hcoord i).1 hgt, sub_zero]; exact mul_nonneg hgt.le (hz' i).1

/-- **Hypercube counterexample witness (`lem:invariant-calibration`, part 2)**. -/
theorem lem_invariant_calibration_hypercube_witness (hn2 : 2 ≤ n)
    (S : Set (EuclideanSpace ℝ (Fin n))) (w0 : EuclideanSpace ℝ (Fin n))
    {ℓ : ℝ} (hℓ : 0 < ℓ) {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (hcube : S = {w : EuclideanSpace ℝ (Fin n) | ∃ z : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n, z i ∈ Set.Icc (0 : ℝ) 1) ∧ w = w0 + ℓ • WithLp.toLp 2 (U *ᵥ z.ofLp)})
    {P_DM : Matrix (Fin n) (Fin d) ℝ} (hrank : P_DM.rank = n) :
    let D : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal (fun i : Fin n ↦ if i.val + 1 = n then 2 else 1)
    let P_a := U * D * Uᵀ * P_DM
    P_a ≠ 0 ∧ (∀ x, optSet S (P_a.toEuclideanLin x) = optSet S (P_DM.toEuclideanLin x)) ∧
      ∃ x0, P_DM.toEuclideanLin x0 ≠ 0 ∧
        predLoss P_a P_DM x0 = Real.arccos (3 / Real.sqrt 10) ∧ 0 < predLoss P_a P_DM x0 := by
  intro D P_a
  have hcoord : ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin n),
      (Uᵀ.toEuclideanLin (P_a.toEuclideanLin x)) i =
        (if i.val + 1 = n then (2 : ℝ) else 1) * (Uᵀ.toEuclideanLin (P_DM.toEuclideanLin x)) i :=
    fun x i ↦ by
      have hUT : Uᵀ.toEuclideanLin (P_a.toEuclideanLin x) =
          D.toEuclideanLin (Uᵀ.toEuclideanLin (P_DM.toEuclideanLin x)) := by
        rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
        simp only [P_a, ← Matrix.mul_assoc, hU, Matrix.one_mul]
        simp [Matrix.mul_assoc, Matrix.toLpLin_mul_same]
      rw [hUT, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec_diagonal]
  have hopt : ∀ x, optSet S (P_a.toEuclideanLin x) = optSet S (P_DM.toEuclideanLin x) :=
    fun x ↦ by
      ext w; constructor <;> intro hw <;> obtain ⟨z, hz, rfl⟩ := hcube ▸ optSet_subset _ hw <;>
          rw [mem_optSet_hypercube_iff hℓ hcube hz] at hw ⊢ <;> intro i <;>
          have hdi : (0 : ℝ) < if i.val + 1 = n then 2 else 1 := by split_ifs <;> norm_num
      · exact ⟨fun h ↦ (hw i).1 (hcoord x i ▸ mul_pos hdi h),
          fun h ↦ (hw i).2 (hcoord x i ▸ mul_neg_of_pos_of_neg hdi h)⟩
      · exact ⟨fun h ↦ (hw i).1 (pos_of_mul_pos_right (hcoord x i ▸ h) hdi.le),
          fun h ↦ (hw i).2 (neg_of_mul_neg_right (hcoord x i ▸ h) hdi.le)⟩
  let b : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single ⟨0, by omega⟩ 1 + EuclideanSpace.single ⟨n - 1, by omega⟩ 1
  let a : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single ⟨0, by omega⟩ 1 + (2 : ℝ) • EuclideanSpace.single ⟨n - 1, by omega⟩ 1
  obtain ⟨x0, hx0⟩ := exists_preimage_of_rank_eq hrank (U.toEuclideanLin b)
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
  have hsum : ∀ α1 α2 β1 β2 : ℝ,
      ⟪α1 • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ) +
        α2 • EuclideanSpace.single (⟨n - 1, by omega⟩ : Fin n) 1,
       β1 • EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1 +
        β2 • EuclideanSpace.single (⟨n - 1, by omega⟩ : Fin n) 1⟫_ℝ = α1 * β1 + α2 * β2 := by
    intro α1 α2 β1 β2; rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_left,
      starRingEnd_apply, star_trivial, one_mul, PiLp.single_apply, h01, h01.symm, ↓reduceIte]
    ring
  have hab : ⟪a, b⟫_ℝ = 3 ∧ ⟪a, a⟫_ℝ = 5 ∧ ⟪b, b⟫_ℝ = 2 :=
    ⟨by have := hsum 1 2 1 1; simp only [one_smul] at this; linarith,
     by have := hsum 1 2 1 2; simp only [one_smul] at this; linarith,
     by have := hsum 1 1 1 1; simp only [one_smul] at this; linarith⟩
  have hPa_x0 : P_a.toEuclideanLin x0 = U.toEuclideanLin a := by
    have hDa : D.toEuclideanLin b = a := by
      ext k; simp only [D, b, a, map_add, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.ofLp_single,
        Pi.single_apply]
      by_cases hk0 : k = ⟨0, by omega⟩ <;> by_cases hk1 : k = ⟨n - 1, by omega⟩ <;>
        simp_all <;> omega
    dsimp only [P_a]; simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hx0]
    rw [← LinearMap.comp_apply (f := Uᵀ.toEuclideanLin), ← Matrix.toLpLin_mul_same, hU,
      Matrix.toLpLin_one, LinearMap.id_apply, hDa]
  have hDM_ne0 : P_DM.toEuclideanLin x0 ≠ 0 :=
    fun h0 ↦ (fun hb0 : b = 0 ↦ by simp [hb0] at hab) <|
      norm_eq_zero.mp (by rw [← norm_toEuclideanLin_of_orth hU, ← hx0, h0, norm_zero])
  have hPa_ne0 : P_a ≠ 0 := fun h0 ↦ (fun ha0 : a = 0 ↦ by simp [ha0] at hab) <|
    norm_eq_zero.mp (by simp [← norm_toEuclideanLin_of_orth hU, ← hPa_x0, h0])
  have hpred_eq : predLoss P_a P_DM x0 = Real.arccos (3 / Real.sqrt 10) := by
    rw [predLoss_def, extAngle_of_ne_zero_right hDM_ne0, hPa_x0, hx0, InnerProductGeometry.angle,
      toEuclideanLin_transpose_mul_self hU, norm_toEuclideanLin_of_orth hU,
      norm_toEuclideanLin_of_orth hU, ← Real.sqrt_sq (norm_nonneg a),
      ← Real.sqrt_sq (norm_nonneg b), ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hab.1, hab.2.1, hab.2.2, ← Real.sqrt_mul (by norm_num)]
    norm_num
  refine ⟨hPa_ne0, hopt, x0, hDM_ne0, hpred_eq, ?_⟩
  rw [hpred_eq, Real.arccos_pos, div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- **Hypercube impossibility (`lem:invariant-calibration`, part 2)**. -/
theorem lem_invariant_calibration_hypercube (hn2 : 2 ≤ n) {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) (w0 : EuclideanSpace ℝ (Fin n))
    {ℓ : ℝ} (hℓ : 0 < ℓ) {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    (hcube : P.carrier = {w : EuclideanSpace ℝ (Fin n) | ∃ z : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n, z i ∈ Set.Icc (0 : ℝ) 1) ∧ w = w0 + ℓ • WithLp.toLp 2 (U *ᵥ z.ofLp)})
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar)
    {P_DM : Matrix (Fin n) (Fin d) ℝ} (hrank : P_DM.rank = n) :
    ∀ L, IsInvFeasibilityLoss hP L → ¬ CalibratesPredLoss hP wStar P_DM L := by
  obtain ⟨hPa_ne0, hopt, x0, hDM_ne0, _, _⟩ :=
    lem_invariant_calibration_hypercube_witness hn2 P.carrier w0 hℓ hU hcube hrank
  let P_a := U * Matrix.diagonal (fun i : Fin n ↦ if i.val + 1 = n then 2 else 1) * Uᵀ * P_DM
  intro L hL hcal
  have hPa_zero : P_a ∈ globalZeroPredSet P_DM :=
    ((lem_invariant_calibration_equiv hP hwStar hL).mp hcal) ▸ mem_globalConsistentSet_iff.mpr
      ⟨hPa_ne0, fun x _ ↦ hopt x ▸ ((isOptimalVertexSelector_iff.mp hwStar) _).1⟩
  linarith [hPa_zero.2 x0 hDM_ne0]

/-- Linear-dependence condition of `assumption:main` restricted to `J`. -/
def HasDependentFacetNormalsOn (P : LinearPolytope n m) (J : Finset (Fin m)) : Prop :=
  ∃ (idx : Fin n → Fin m) (k : Fin m) (β : Fin n → ℝ),
    (∀ i, idx i ∈ J) ∧ k ∈ J ∧ k ∉ Set.range idx ∧
      LinearIndependent ℝ (fun i ↦ P.rowVec (idx i)) ∧
      (∀ i, β i ≠ 0) ∧ P.rowVec k = ∑ i, β i • P.rowVec (idx i)

theorem hasDependentFacetNormalsOn_def (P J) : HasDependentFacetNormalsOn (n := n) (m := m) P J =
    ∃ (idx : Fin n → Fin m) (k : Fin m) (β : Fin n → ℝ),
      (∀ i, idx i ∈ J) ∧ k ∈ J ∧ k ∉ Set.range idx ∧
        LinearIndependent ℝ (fun i ↦ P.rowVec (idx i)) ∧
        (∀ i, β i ≠ 0) ∧ P.rowVec k = ∑ i, β i • P.rowVec (idx i) := (rfl)

/-- **Dependent facet-normal assumption (`assumption:main`)**. -/
def HasDependentFacetNormals (P : LinearPolytope n m) : Prop :=
  HasDependentFacetNormalsOn P Finset.univ

theorem hasDependentFacetNormals_def (P : LinearPolytope n m) :
    HasDependentFacetNormals P = HasDependentFacetNormalsOn P Finset.univ := (rfl)

private lemma zero_not_mem_interior_normalConeVertex {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) (hn : 1 ≤ n)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    (0 : EuclideanSpace ℝ (Fin n)) ∉ interior (normalConeVertex P.carrier w) := fun h0 ↦ by
  rw [mem_interior_normalConeVertex_iff hP hw, optSet_zero] at h0
  obtain ⟨v, hv, hvw⟩ := exists_ne_vertex hP hn w
  exact hvw (mem_singleton_iff.mp (h0 ▸ hP.vertices_subset_carrier hv))

private lemma eq_zero_of_mem_span_inwardNormal_two_le {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) (hn2 : 2 ≤ n) {idx : Fin n → Fin m}
    (hlin : LinearIndependent ℝ (fun i : Fin n ↦ P.rowVec (idx i)))
    {v : EuclideanSpace ℝ (Fin n)}
    (hv : ∀ j : Fin n, v ∈
      Submodule.span ℝ ({P.inwardNormal (idx j)} : Set (EuclideanSpace ℝ (Fin n)))) :
    v = 0 := by
  let u : Fin n → ℝˣ := fun i ↦ Units.mk0 (-(‖P.rowVec (idx i)‖)⁻¹)
    (neg_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (hP.row_ne_zero (idx i)))))
  have hlin_r : LinearIndependent ℝ (fun i : Fin n ↦ P.inwardNormal (idx i)) := by
    convert hlin.units_smul u using 1; ext i : 1; simp [u, LinearPolytope.inwardNormal_def]
  have hdisj := hlin_r.disjoint_span_image (Set.disjoint_singleton.mpr
    (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩))
  simp only [Set.image_singleton] at hdisj
  exact hdisj.le_bot ⟨hv ⟨0, by omega⟩, hv ⟨1, by omega⟩⟩

private lemma exists_smul_one_of_inwardNormal_eig {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) {J : Finset (Fin m)}
    (hdep : HasDependentFacetNormalsOn P J) (B : Matrix (Fin n) (Fin n) ℝ)
    (heig : ∀ i ∈ J, ∃ μ : ℝ, B.toEuclideanLin (P.inwardNormal i) = μ • P.inwardNormal i) :
    ∃ γ : ℝ, B = γ • 1 := by
  obtain ⟨idx, k, β, hidxJ, hkJ, _, hlin, hβ, hsum⟩ := hdep
  have heig_row : ∀ i ∈ J, ∃ μ : ℝ, B.toEuclideanLin (P.rowVec i) = μ • P.rowVec i := by
    intro i hi; obtain ⟨μ, hμ⟩ := heig i hi
    have hrow : P.rowVec i = (-‖P.rowVec i‖) • P.inwardNormal i := by
      rw [P.inwardNormal_def, neg_smul, neg_smul, smul_neg, neg_neg, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hP.row_ne_zero i)), one_smul]
    exact ⟨μ, by rw [hrow, map_smul, hμ, smul_comm]⟩
  choose μ hμ using fun i ↦ heig_row (idx i) (hidxJ i); obtain ⟨γ, hγ⟩ := heig_row k hkJ
  have hcomb : ∑ i : Fin n, (β i * (μ i - γ)) • P.rowVec (idx i) = 0 := by
    have h1 : B.toEuclideanLin (∑ i, β i • P.rowVec (idx i)) -
        γ • ∑ i, β i • P.rowVec (idx i) = 0 := by rw [← hsum, hγ, sub_self]
    rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h1
    refine h1 ▸ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hμ i, smul_smul, smul_smul, mul_comm γ (β i), ← sub_smul, ← mul_sub]
  have hμ_eq : ∀ i : Fin n, μ i = γ := fun i ↦ sub_eq_zero.mp
    ((mul_eq_zero.mp ((Fintype.linearIndependent_iff.mp hlin) _ hcomb i)).resolve_left (hβ i))
  have hspan : Submodule.span ℝ (Set.range fun i : Fin n ↦ P.rowVec (idx i)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hlin, Fintype.card_fin, finrank_euclideanSpace_fin])
  have hB_eq : B.toEuclideanLin = γ • LinearMap.id := LinearMap.ext fun v ↦
    Submodule.span_induction (p := fun u _ ↦ B.toEuclideanLin u = γ • u)
      (by rintro _ ⟨i, rfl⟩; simp [hμ i, hμ_eq i]) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, smul_add])
      (fun r _ _ ha ↦ by rw [map_smul, ha, smul_comm]) (hspan ▸ Submodule.mem_top)
  exact ⟨γ, Matrix.toEuclideanLin.injective (by rw [hB_eq, map_smul, Matrix.toLpLin_one])⟩

private lemma exists_pos_smul_of_mul_of_inwardNormal_eig {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) {J : Finset (Fin m)}
    (hdep : HasDependentFacetNormalsOn P J) {P_DM P_a : Matrix (Fin n) (Fin d) ℝ}
    (hPa : P_a ≠ 0) {B : Matrix (Fin n) (Fin n) ℝ} (hB_mul : P_a = B * P_DM)
    (heig : ∀ i ∈ J, ∃ μ : ℝ, 0 ≤ μ ∧
      B.toEuclideanLin (P.inwardNormal i) = μ • P.inwardNormal i) :
    ∃ γ : ℝ, 0 < γ ∧ P_a = γ • P_DM := by
  have hdep' := hdep; obtain ⟨_, k, _, _, hkJ, _⟩ := hdep'
  obtain ⟨γ, hB_eq⟩ := exists_smul_one_of_inwardNormal_eig hP hdep B fun i hi ↦
    let ⟨μ, _, hμ⟩ := heig i hi; ⟨μ, hμ⟩
  obtain ⟨μk, hμk_nn, hμk_eq⟩ := heig k hkJ
  have hPa_eq : P_a = γ • P_DM := by rw [hB_mul, hB_eq, Matrix.smul_mul, Matrix.one_mul]
  have hγ_eq : γ = μk := sub_eq_zero.mp ((smul_eq_zero.mp
    (by rw [sub_smul, show γ • P.inwardNormal k = B.toEuclideanLin (P.inwardNormal k) by
      simp [hB_eq], hμk_eq, sub_self])).resolve_right (P.inwardNormal_ne_zero (hP.row_ne_zero k)))
  exact ⟨γ, lt_of_le_of_ne (hγ_eq ▸ hμk_nn) (Ne.symm fun h0 ↦ hPa (by simp [hPa_eq, h0])), hPa_eq⟩

private lemma exists_matrix_mul_eq_and_inwardNormal_eig {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) (hn : 1 ≤ n)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar)
    {P_DM P_a : Matrix (Fin n) (Fin d) ℝ} (hrank : P_DM.rank = n)
    (hcons : ∀ x, P_DM.toEuclideanLin x ≠ 0 →
      wStar (P_DM.toEuclideanLin x) ∈ optSet P.carrier (P_a.toEuclideanLin x)) :
    ∃ (B : Matrix (Fin n) (Fin n) ℝ) (μ : Fin m → ℝ), P_a = B * P_DM ∧
      ∀ i, 0 ≤ μ i ∧ B.toEuclideanLin (P.inwardNormal i) = μ i • P.inwardNormal i := by
  have hker : LinearMap.ker P_DM.toEuclideanLin ≤ LinearMap.ker P_a.toEuclideanLin := by
    intro z hz; rw [LinearMap.mem_ker] at hz ⊢
    obtain ⟨w, hw⟩ := hP.vertices_nonempty
    obtain ⟨c0, hc0⟩ := interior_normalConeVertex_nonempty hP hw
    obtain ⟨x0, hx0⟩ := exists_preimage_of_rank_eq hrank c0
    have hray : ∀ t : ℝ, P_a.toEuclideanLin x0 + t • P_a.toEuclideanLin z ∈
        normalConeVertex P.carrier w := fun t ↦ by
      have hDM_t : P_DM.toEuclideanLin (x0 + t • z) = c0 := by simp [hx0, hz]
      have hw_opt := hcons (x0 + t • z) (hDM_t.symm ▸ fun h0 ↦
        zero_not_mem_interior_normalConeVertex hP hn hw (h0 ▸ hc0))
      rw [hDM_t, wStar_eq_of_mem_interior_normalConeVertex hP hw hc0 hwStar] at hw_opt
      rwa [← mem_normalConeVertex_iff, map_add, map_smul] at hw_opt
    have hsign : ∀ ε : ℝ, ε • P_a.toEuclideanLin z ∈ normalConeVertex P.carrier w := fun ε ↦ by
      have hcont : Continuous
          (fun s : ℝ ↦ s • P_a.toEuclideanLin x0 + ε • P_a.toEuclideanLin z) :=
        (continuous_id.smul continuous_const).add continuous_const
      refine (normalConeVertex_isClosed P.carrier w).mem_of_tendsto
        ((by simp : (0 : ℝ) • P_a.toEuclideanLin x0 + ε • P_a.toEuclideanLin z =
          ε • P_a.toEuclideanLin z) ▸ (hcont.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi 0))) ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [show s • P_a.toEuclideanLin x0 + ε • P_a.toEuclideanLin z =
        s • (P_a.toEuclideanLin x0 + (ε * s⁻¹) • P_a.toEuclideanLin z) by
          rw [smul_add, smul_smul, mul_left_comm, mul_inv_cancel₀ hs.ne', mul_one]]
      exact smul_mem_normalConeVertex hs.le (hray (ε * s⁻¹))
    exact mem_singleton_iff.mp (normalConeVertex_inter_neg_eq_singleton_zero hP hw ▸
      ⟨by simpa using hsign 1, Set.mem_neg.mpr (by simpa using hsign (-1))⟩)
  obtain ⟨B, hB⟩ := exists_matrix_mul_eq_of_ker_le hrank hker
  have hcone_inv : ∀ w ∈ hP.vertices,
      B.toEuclideanLin '' normalConeVertex P.carrier w ⊆ normalConeVertex P.carrier w := by
    intro w hw; nth_rw 1 [← closure_interior_normalConeVertex hP hw]
    refine (image_closure_subset_closure_image
      (LinearMap.continuous_of_finiteDimensional B.toEuclideanLin)).trans
      ((normalConeVertex_isClosed P.carrier w).closure_subset_iff.mpr ?_)
    rintro _ ⟨c, hc, rfl⟩; obtain ⟨x, hx⟩ := exists_preimage_of_rank_eq hrank c
    have hopt := hcons x (hx.symm ▸ fun h0 ↦
      zero_not_mem_interior_normalConeVertex hP hn hw (h0 ▸ hc))
    rw [hx, wStar_eq_of_mem_interior_normalConeVertex hP hw hc hwStar, hB,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply, hx] at hopt
    exact mem_normalConeVertex_iff.mpr hopt
  have heig : ∀ i : Fin m, ∃ μ : ℝ, 0 ≤ μ ∧
      B.toEuclideanLin (P.inwardNormal i) = μ • P.inwardNormal i := fun i ↦ by
    change B.toEuclideanLin (P.inwardNormal i) ∈ {c | ∃ μ, 0 ≤ μ ∧ c = μ • P.inwardNormal i}
    rw [← iInter_normalConeVertex_facetVertices hP i, mem_iInter₂]
    intro w hw; have hwi := (mem_facetVertices_iff hP).mp hw
    exact hcone_inv w hwi.1 ⟨P.inwardNormal i,
      inwardNormal_mem_normalConeVertex (hP.vertices_subset_carrier hwi.1) hwi.2, rfl⟩
  choose μ hμ_nn hμ_eq using heig; exact ⟨B, μ, hB, fun i ↦ ⟨hμ_nn i, hμ_eq i⟩⟩

private lemma calibratesPredLoss_of_forall_consistent_eq_pos_smul {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) {P_DM : Matrix (Fin n) (Fin d) ℝ}
    {L : Matrix (Fin n) (Fin d) ℝ → Matrix (Fin n) (Fin d) ℝ →
      List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) → ℝ}
    (hL : IsInvFeasibilityLoss hP L)
    (hrec : ∀ P_a ≠ 0, (∀ x, P_DM.toEuclideanLin x ≠ 0 →
        wStar (P_DM.toEuclideanLin x) ∈ optSet P.carrier (P_a.toEuclideanLin x)) →
      ∃ γ : ℝ, 0 < γ ∧ P_a = γ • P_DM) :
    CalibratesPredLoss hP wStar P_DM L := by
  rw [lem_invariant_calibration_equiv hP hwStar hL]
  refine Subset.antisymm (fun P_a hPa ↦ ?_) (globalZeroPredSet_subset_globalConsistentSet
    (fun c ↦ ((isOptimalVertexSelector_iff.mp hwStar) c).1) P_DM)
  obtain ⟨γ, hγ, rfl⟩ := hrec P_a hPa.1 hPa.2
  exact ⟨hPa.1, fun x _ ↦ predLoss_smul_pos hγ P_DM x⟩

/-- **Loss calibration sufficiency (`thm:loss-cali-cond`)**. -/
theorem thm_loss_cali_cond {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    (hdep : HasDependentFacetNormals P)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar)
    {P_DM P_a : Matrix (Fin n) (Fin d) ℝ} (hrank : P_DM.rank = n) (hPa : P_a ≠ 0)
    (hcons : ∀ x, P_DM.toEuclideanLin x ≠ 0 →
      wStar (P_DM.toEuclideanLin x) ∈ optSet P.carrier (P_a.toEuclideanLin x)) :
    ∃ γ : ℝ, 0 < γ ∧ P_a = γ • P_DM := by
  have hdep' := hdep; obtain ⟨_, k, _⟩ := hdep'
  have hn : 1 ≤ n := by
    by_contra h; obtain rfl : n = 0 := by omega
    exact hP.row_ne_zero k (by ext j; exact Fin.elim0 j)
  obtain ⟨B, μ, hB_mul, hμ⟩ :=
    exists_matrix_mul_eq_and_inwardNormal_eig hP hn hwStar hrank hcons
  exact exists_pos_smul_of_mul_of_inwardNormal_eig hP hdep hPa hB_mul fun i _ ↦ ⟨μ i, hμ i⟩

/-- **Loss calibration corollary (`thm:loss-cali-cond`)**. -/
theorem thm_loss_cali_cond_calibrates {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) (hdep : HasDependentFacetNormals P)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar)
    {P_DM : Matrix (Fin n) (Fin d) ℝ} (hrank : P_DM.rank = n)
    {L : Matrix (Fin n) (Fin d) ℝ → Matrix (Fin n) (Fin d) ℝ →
      List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) → ℝ}
    (hL : IsInvFeasibilityLoss hP L) :
    CalibratesPredLoss hP wStar P_DM L :=
  calibratesPredLoss_of_forall_consistent_eq_pos_smul hP hwStar hL fun _ hPa hcons ↦
    thm_loss_cali_cond hP hdep hwStar hrank hPa hcons

/-- **Boundary context alignment (`prop:edge-sample`)**. -/
theorem prop_edge_sample {P : LinearPolytope n m} (hP : IsIrredundantCompactPolytope P)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar) {P_DM P_a : Matrix (Fin n) (Fin d) ℝ}
    (hrank_a : P_a.rank = n) (hrank_DM : P_DM.rank = n)
    (hcons : ∀ x, P_DM.toEuclideanLin x ≠ 0 →
      wStar (P_DM.toEuclideanLin x) ∈ optSet P.carrier (P_a.toEuclideanLin x))
    {x_bar : EuclideanSpace ℝ (Fin d)} {i : Fin m} {α : ℝ}
    (hα : 0 < α) (hbnd : P_a.toEuclideanLin x_bar = α • P.inwardNormal i) :
    predLoss P_a P_DM x_bar = 0 ∧
      ∃ γ : ℝ, 0 < γ ∧ P_DM.toEuclideanLin x_bar = γ • P_a.toEuclideanLin x_bar := by
  have hn : 1 ≤ n := by
    by_contra h; obtain rfl : n = 0 := by omega
    exact hP.row_ne_zero i (by ext j; exact Fin.elim0 j)
  obtain ⟨B, μ, hB_mul, hμ⟩ :=
    exists_matrix_mul_eq_and_inwardNormal_eig hP hn hwStar hrank_DM hcons
  have hB_inj : Function.Injective B.toEuclideanLin :=
    LinearMap.injective_iff_surjective.mpr fun y ↦ by
      obtain ⟨x, hx⟩ := exists_preimage_of_rank_eq hrank_a y
      refine ⟨P_DM.toEuclideanLin x, ?_⟩
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← hB_mul, hx]
  have hμi_pos : 0 < μ i := lt_of_le_of_ne (hμ i).1 fun h0 ↦
    P.inwardNormal_ne_zero (hP.row_ne_zero i) <| hB_inj (by simp [(hμ i).2, ← h0])
  have hDM_eq : P_DM.toEuclideanLin x_bar = (μ i)⁻¹ • P_a.toEuclideanLin x_bar := by
    apply hB_inj
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← hB_mul, map_smul, hbnd, map_smul,
      (hμ i).2, smul_smul, smul_smul, show (μ i)⁻¹ * α * μ i = α by field_simp]
  have hPa_ne0 : P_a.toEuclideanLin x_bar ≠ 0 :=
    hbnd.symm ▸ smul_ne_zero hα.ne' (P.inwardNormal_ne_zero (hP.row_ne_zero i))
  exact ⟨by rw [predLoss_def, hDM_eq, extAngle_smul_right_of_pos _ _ (inv_pos.mpr hμi_pos),
    extAngle_of_ne_zero_left hPa_ne0, InnerProductGeometry.angle_self hPa_ne0],
    (μ i)⁻¹, inv_pos.mpr hμi_pos, hDM_eq⟩

/-- The candidate space $\mathcal{P}_c(P^a) = \{Q : Q \bar{x} \in \mathrm{span}\{r_i\}
\text{ whenever } P^a \bar{x} = r_i\}$ (`sec/app.tex`). -/
noncomputable def candidateSpace (P : LinearPolytope n m)
    (P_a : Matrix (Fin n) (Fin d) ℝ) : Submodule ℝ (Matrix (Fin n) (Fin d) ℝ) where
  carrier := {Q | ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)),
    P_a.toEuclideanLin x = P.inwardNormal i → Q.toEuclideanLin x ∈
      Submodule.span ℝ ({P.inwardNormal i} : Set (EuclideanSpace ℝ (Fin n)))}
  zero_mem' _ _ _ := by simp
  add_mem' h1 h2 i x hx := by
    rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ (h1 i x hx) (h2 i x hx)
  smul_mem' c _ hQ i x hx := by
    rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c (hQ i x hx)

theorem candidateSpace_def (P P_a) :
    (candidateSpace (n := n) (m := m) (d := d) P P_a : Set (Matrix (Fin n) (Fin d) ℝ)) =
      {Q | ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)),
        P_a.toEuclideanLin x = P.inwardNormal i → Q.toEuclideanLin x ∈
          Submodule.span ℝ ({P.inwardNormal i} : Set (EuclideanSpace ℝ (Fin n)))} := (rfl)

@[simp, grind =]
theorem mem_candidateSpace_iff {P : LinearPolytope n m} {P_a Q : Matrix (Fin n) (Fin d) ℝ} :
    Q ∈ candidateSpace P P_a ↔
      ∀ (i : Fin m) (x : EuclideanSpace ℝ (Fin d)), P_a.toEuclideanLin x = P.inwardNormal i →
        Q.toEuclideanLin x ∈
          Submodule.span ℝ ({P.inwardNormal i} : Set (EuclideanSpace ℝ (Fin n))) := Iff.rfl

/-- **Candidate space one-dimensionality (`prop:1-dim-suff-condition`)**. -/
theorem prop_one_dim_suff_condition (hn2 : 2 ≤ n) {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) (hdep : HasDependentFacetNormals P)
    {P_a : Matrix (Fin n) (Fin d) ℝ} (hrank : P_a.rank = n) :
    candidateSpace P P_a = Submodule.span ℝ ({P_a} : Set (Matrix (Fin n) (Fin d) ℝ)) ∧
      Module.finrank ℝ (candidateSpace P P_a) = 1 := by
  have hPa_ne0 : P_a ≠ 0 := fun h0 ↦ by rw [h0, Matrix.rank_zero] at hrank; omega
  have hspace : candidateSpace P P_a =
      Submodule.span ℝ ({P_a} : Set (Matrix (Fin n) (Fin d) ℝ)) := by
    refine le_antisymm (fun Q hQ ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      fun i x hx ↦ hx ▸ Submodule.subset_span (Set.mem_singleton _)))
    have hdep' := hdep; obtain ⟨idx, _, _, _, _, _, hlin, _, _⟩ := hdep'
    have hker : LinearMap.ker P_a.toEuclideanLin ≤ LinearMap.ker Q.toEuclideanLin := fun z hz ↦ by
      rw [LinearMap.mem_ker] at hz ⊢
      refine eq_zero_of_mem_span_inwardNormal_two_le hP hn2 hlin fun j ↦ ?_
      obtain ⟨xi, hxi⟩ := exists_preimage_of_rank_eq hrank (P.inwardNormal (idx j))
      simpa [map_add] using Submodule.sub_mem _
        (hQ (idx j) (xi + z) (by rw [map_add, hxi, hz, add_zero])) (hQ (idx j) xi hxi)
    obtain ⟨B, hB_mul⟩ := exists_matrix_mul_eq_of_ker_le hrank hker
    obtain ⟨γ, hB_eq⟩ := exists_smul_one_of_inwardNormal_eig hP hdep B fun i _ ↦ by
      obtain ⟨xi, hxi⟩ := exists_preimage_of_rank_eq hrank (P.inwardNormal i)
      have hBi : B.toEuclideanLin (P.inwardNormal i) = Q.toEuclideanLin xi := by
        rw [← hxi, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← hB_mul]
      obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp (hBi ▸ hQ i xi hxi); exact ⟨μ, hμ.symm⟩
    rw [show Q = γ • P_a by simp [hB_mul, hB_eq]]
    exact Submodule.smul_mem _ γ (Submodule.subset_span (Set.mem_singleton P_a))
  exact ⟨hspace, by rw [hspace, finrank_span_singleton hPa_ne0]⟩

/-- **Decision-maker calibration diagnostic (`coro:calibrate-condition-DM`)**. -/
theorem coro_calibrate_condition_DM {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P)
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar)
    {P_DM : Matrix (Fin n) (Fin d) ℝ} (hrank : P_DM.rank = n)
    (hdim : Module.finrank ℝ (candidateSpace P P_DM) = 1)
    {L : Matrix (Fin n) (Fin d) ℝ → Matrix (Fin n) (Fin d) ℝ →
      List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)) → ℝ}
    (hL : IsInvFeasibilityLoss hP L) :
    CalibratesPredLoss hP wStar P_DM L := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show candidateSpace P P_DM = ⊥ from
      Submodule.ext fun Q ↦ by simp [Subsingleton.elim Q 0], finrank_bot] at hdim; omega
  have hDM_ne0 : P_DM ≠ 0 := fun h0 ↦ by rw [h0, Matrix.rank_zero] at hrank; omega
  have hspace : candidateSpace P P_DM =
      Submodule.span ℝ ({P_DM} : Set (Matrix (Fin n) (Fin d) ℝ)) :=
    (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      fun i x hx ↦ hx ▸ Submodule.subset_span (Set.mem_singleton _)))
      (by rw [finrank_span_singleton hDM_ne0, hdim])).symm
  have hm_ne : Nonempty (Fin m) := by
    by_contra h; rw [not_nonempty_iff] at h
    have huniv : P.carrier = Set.univ := by ext w; simp [LinearPolytope.mem_carrier_iff]
    obtain ⟨C, hC⟩ := (Metric.isCompact_iff_isClosed_bounded.mp
      (huniv ▸ hP.isCompact)).2.subset_closedBall 0
    have hball := Metric.mem_closedBall.mp
      (hC (Set.mem_univ ((|C| + 1) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ))))
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      PiLp.norm_single, norm_one, mul_one] at hball; linarith [le_abs_self C]
  obtain ⟨i0⟩ := hm_ne
  refine calibratesPredLoss_of_forall_consistent_eq_pos_smul hP hwStar hL fun P_a hPa hcons ↦ ?_
  obtain ⟨B, μ, hB_mul, hμ⟩ :=
    exists_matrix_mul_eq_and_inwardNormal_eig hP hn hwStar hrank hcons
  have hPa_cand : P_a ∈ candidateSpace P P_DM := fun i x hx ↦ by
    simp only [hB_mul, Matrix.toLpLin_mul_same, LinearMap.comp_apply, hx, (hμ i).2]
    exact Submodule.smul_mem _ (μ i) (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨γ, hγ⟩ := Submodule.mem_span_singleton.mp (hspace ▸ hPa_cand)
  have hPa_eq : P_a = γ • P_DM := hγ.symm
  obtain ⟨x0, hx0⟩ := exists_preimage_of_rank_eq hrank (P.inwardNormal i0)
  have h12 : γ • P.inwardNormal i0 = μ i0 • P.inwardNormal i0 := by
    rw [← show P_a.toEuclideanLin x0 = γ • P.inwardNormal i0 by simp [hPa_eq, hx0]]
    simp [hB_mul, Matrix.toLpLin_mul_same, hx0, (hμ i0).2]
  have hγ_eq : γ = μ i0 := sub_eq_zero.mp ((smul_eq_zero.mp
    (by rw [sub_smul, h12, sub_self])).resolve_right (P.inwardNormal_ne_zero (hP.row_ne_zero i0)))
  exact ⟨γ, lt_of_le_of_ne (hγ_eq ▸ (hμ i0).1)
    (Ne.symm fun h0 ↦ hPa (by simp [hPa_eq, h0])), hPa_eq⟩

/-- **Linear-system characterization of `candidateSpace` (`sec/app.tex:25-30`)**. -/
theorem mem_candidateSpace_iff_proj_mul_eq_zero {r : ℕ} {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P)
    {P_DM : Matrix (Fin n) (Fin d) ℝ} (hrank : P_DM.rank = n)
    (X : Fin m → Matrix (Fin d) (Fin r) ℝ)
    (hspan : ∀ i : Fin m,
      Submodule.span ℝ (Set.range fun j : Fin r ↦ WithLp.toLp 2 ((X i).col j)) =
        Submodule.comap P_DM.toEuclideanLin
          (Submodule.span ℝ ({P.inwardNormal i} : Set (EuclideanSpace ℝ (Fin n)))))
    (Q : Matrix (Fin n) (Fin d) ℝ) :
    Q ∈ candidateSpace P P_DM ↔ ∀ i : Fin m,
      (1 - Matrix.vecMulVec (P.inwardNormal i).ofLp (P.inwardNormal i).ofLp) * Q * X i = 0 := by
  have hproj_iff : ∀ (i : Fin m) (y : EuclideanSpace ℝ (Fin n)),
      (1 - Matrix.vecMulVec (P.inwardNormal i).ofLp
        (P.inwardNormal i).ofLp).toEuclideanLin y = 0 ↔
        y ∈ Submodule.span ℝ ({P.inwardNormal i} : Set (EuclideanSpace ℝ (Fin n))) := fun i y ↦ by
    have happly : (1 - Matrix.vecMulVec (P.inwardNormal i).ofLp
        (P.inwardNormal i).ofLp).toEuclideanLin y =
        y - ⟪P.inwardNormal i, y⟫_ℝ • P.inwardNormal i := by
      ext k; simp only [map_sub, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply,
        Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul]
      rw [show (P.inwardNormal i).ofLp ⬝ᵥ y.ofLp = ⟪P.inwardNormal i, y⟫_ℝ by
        simp [dotProduct, PiLp.inner_apply, mul_comm], mul_comm]; rfl
    rw [happly, sub_eq_zero, Submodule.mem_span_singleton]
    refine ⟨fun heq ↦ ⟨⟪P.inwardNormal i, y⟫_ℝ, heq.symm⟩, fun ⟨t, ht⟩ ↦ ?_⟩
    rw [← ht, real_inner_smul_right, real_inner_self_eq_norm_sq,
      P.norm_inwardNormal (hP.row_ne_zero i), one_pow, mul_one]
  have hcol_span : ∀ i : Fin m, LinearMap.range (X i).toEuclideanLin =
      Submodule.comap P_DM.toEuclideanLin
        (Submodule.span ℝ ({P.inwardNormal i} : Set (EuclideanSpace ℝ (Fin n)))) := fun i ↦ by
    rw [← hspan i, LinearMap.range_eq_map,
      ← (EuclideanSpace.basisFun (Fin r) ℝ).toBasis.span_eq, Submodule.map_span, ← Set.range_comp]
    congr 2; ext j k
    simp [Function.comp_apply, EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply,
      EuclideanSpace.single]
  rw [mem_candidateSpace_iff]
  refine ⟨fun hQ i ↦ Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_),
    fun hmat i x hx ↦ ?_⟩
  · have hv : (X i).toEuclideanLin v ∈ LinearMap.range (X i).toEuclideanLin := ⟨v, rfl⟩
    rw [hcol_span i, Submodule.mem_comap, Submodule.mem_span_singleton] at hv
    obtain ⟨α, hα⟩ := hv
    have hQ_mem : Q.toEuclideanLin ((X i).toEuclideanLin v) ∈
        Submodule.span ℝ ({P.inwardNormal i} : Set (EuclideanSpace ℝ (Fin n))) := by
      by_cases hα0 : α = 0
      · obtain ⟨y, hy⟩ := exists_preimage_of_rank_eq hrank (P.inwardNormal i)
        simpa [map_add] using Submodule.sub_mem _
          (hQ i (y + (X i).toEuclideanLin v) (by simp [hy, ← hα, hα0])) (hQ i y hy)
      · have hq := hQ i _ (by rw [map_smul, ← hα, smul_smul, inv_mul_cancel₀ hα0, one_smul])
        rw [map_smul] at hq
        simpa [smul_smul, mul_inv_cancel₀ hα0] using Submodule.smul_mem _ α hq
    simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, map_zero, LinearMap.zero_apply]
    exact (hproj_iff i _).mpr hQ_mem
  · have hx_range : x ∈ LinearMap.range (X i).toEuclideanLin := by
      rw [hcol_span i, Submodule.mem_comap, hx]; exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨v, rfl⟩ := hx_range; rw [← hproj_iff i]
    simpa [Matrix.toLpLin_mul_same] using
      congrArg (fun M : Matrix (Fin n) (Fin r) ℝ ↦ M.toEuclideanLin v) (hmat i)

private lemma add_smul_mem_interior_of_ball {X : Set (EuclideanSpace ℝ (Fin d))}
    {x z : EuclideanSpace ℝ (Fin d)} {δ t : ℝ} (hδ : 0 < δ)
    (hball : Metric.ball x δ ⊆ interior X) (ht0 : 0 ≤ t) (htδ : t * (‖z‖ + 1) ≤ δ / 2) :
    x + t • z ∈ interior X := hball <| by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
  nlinarith [norm_nonneg z]

private lemma mem_inwardNormal_ray_of_interior_region {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) (hn : 1 ≤ n) {X : Set (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar)
    {P_DM P_a : Matrix (Fin n) (Fin d) ℝ} (hrank : P_DM.rank = n)
    (hcons : ∀ x ∈ X, P_DM.toEuclideanLin x ≠ 0 →
      wStar (P_DM.toEuclideanLin x) ∈ optSet P.carrier (P_a.toEuclideanLin x))
    {i : Fin m} {x : EuclideanSpace ℝ (Fin d)} (hx_int : x ∈ interior X)
    {α : ℝ} (hα : 0 < α) (hx_DM : P_DM.toEuclideanLin x = α • P.inwardNormal i) :
    ∃ β : ℝ, 0 ≤ β ∧ P_a.toEuclideanLin x = β • P.inwardNormal i := by
  change P_a.toEuclideanLin x ∈ {c | ∃ β, 0 ≤ β ∧ c = β • P.inwardNormal i}
  rw [← iInter_normalConeVertex_facetVertices hP i, mem_iInter₂]; intro w hw
  obtain ⟨hw_vert, hi_act⟩ := (mem_facetVertices_iff hP).mp hw
  obtain ⟨c_w, hc_w⟩ := interior_normalConeVertex_nonempty hP hw_vert
  obtain ⟨h_w, hh_w⟩ := exists_preimage_of_rank_eq hrank c_w
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
  have hcont : Continuous (fun s : ℝ ↦ P_a.toEuclideanLin (x + s • h_w)) :=
    (LinearMap.continuous_of_finiteDimensional P_a.toEuclideanLin).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  refine (normalConeVertex_isClosed P.carrier w).mem_of_tendsto
    ((by simp : P_a.toEuclideanLin (x + (0 : ℝ) • h_w) = P_a.toEuclideanLin x) ▸
      (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ (by positivity : 0 < 2 * (‖h_w‖ + 1)))] with s hs
  have hs_bound : s * (‖h_w‖ + 1) ≤ δ / 2 := by
    have h1 : s * (2 * (‖h_w‖ + 1)) ≤ δ :=
      (le_div_iff₀ (by positivity : 0 < 2 * (‖h_w‖ + 1))).mp hs.2.le
    linarith
  have hDM_int : P_DM.toEuclideanLin (x + s • h_w) ∈ interior (normalConeVertex P.carrier w) := by
    rw [map_add, map_smul, hx_DM, hh_w, add_comm]
    exact add_smul_mem_interior_normalConeVertex_of_mem_interior hP hw_vert hc_w
      (inwardNormal_mem_normalConeVertex (hP.vertices_subset_carrier hw_vert) hi_act) hs.1 hα.le
  have hopt := hcons (x + s • h_w)
    (interior_subset (add_smul_mem_interior_of_ball hδ hball hs.1.le hs_bound))
    (fun h0 ↦ zero_not_mem_interior_normalConeVertex hP hn hw_vert (h0 ▸ hDM_int))
  rw [wStar_eq_of_mem_interior_normalConeVertex hP hw_vert hDM_int hwStar] at hopt
  exact mem_normalConeVertex_iff.mpr hopt

/-- **Restricted-region identifiability (`lem:1-dim-suff-condition-restrict-region`)**. -/
theorem lem_restricted_identifiability (hn2 : 2 ≤ n) {P : LinearPolytope n m}
    (hP : IsIrredundantCompactPolytope P) {J : Finset (Fin m)}
    (hdep : HasDependentFacetNormalsOn P J) {X : Set (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hwStar : IsOptimalVertexSelector P.carrier wStar)
    {P_DM P_a : Matrix (Fin n) (Fin d) ℝ} (hrank : P_DM.rank = n)
    (hJ : ∀ i ∈ J, ∃ x_bar ∈ interior X, ∃ α : ℝ,
      0 < α ∧ P_DM.toEuclideanLin x_bar = α • P.inwardNormal i)
    (hPa : P_a ≠ 0)
    (hcons : ∀ x ∈ X, P_DM.toEuclideanLin x ≠ 0 →
      wStar (P_DM.toEuclideanLin x) ∈ optSet P.carrier (P_a.toEuclideanLin x)) :
    ∃ γ : ℝ, 0 < γ ∧ P_a = γ • P_DM := by
  have hn : 1 ≤ n := by omega
  have hdep' := hdep; obtain ⟨idx, _, _, hidxJ, _, _, hlin, _, _⟩ := hdep'
  have hker : LinearMap.ker P_DM.toEuclideanLin ≤ LinearMap.ker P_a.toEuclideanLin := by
    intro z hz; rw [LinearMap.mem_ker] at hz ⊢
    refine eq_zero_of_mem_span_inwardNormal_two_le hP hn2 hlin fun j ↦ ?_
    obtain ⟨x_bar, hx_int, α, hα, hx_DM⟩ := hJ (idx j) (hidxJ j)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x_bar hx_int
    let t : ℝ := δ / (2 * (‖z‖ + 1))
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have hx_t_int : x_bar + t • z ∈ interior X := add_smul_mem_interior_of_ball hδ hball
      ht_pos.le (le_of_eq (by dsimp [t]; field_simp))
    obtain ⟨β1, _, hβ1⟩ :=
      mem_inwardNormal_ray_of_interior_region hP hn hwStar hrank hcons hx_int hα hx_DM
    obtain ⟨β2, _, hβ2⟩ := mem_inwardNormal_ray_of_interior_region (i := idx j)
      hP hn hwStar hrank hcons hx_t_int hα (by simp [hx_DM, hz])
    have htz : t • P_a.toEuclideanLin z = (β2 - β1) • P.inwardNormal (idx j) := by
      rw [← map_smul, ← add_sub_cancel_left (P_a.toEuclideanLin x_bar)
        (P_a.toEuclideanLin (t • z)), ← map_add, hβ2, hβ1, sub_smul]
    rw [show P_a.toEuclideanLin z = t⁻¹ • (t • P_a.toEuclideanLin z) by
      rw [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul], htz, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨B, hB_mul⟩ := exists_matrix_mul_eq_of_ker_le hrank hker
  refine exists_pos_smul_of_mul_of_inwardNormal_eig hP hdep hPa hB_mul fun i hi ↦ ?_
  obtain ⟨x_bar, hx_int, α, hα, hx_DM⟩ := hJ i hi
  obtain ⟨β, hβ_nn, hβ_eq⟩ :=
    mem_inwardNormal_ray_of_interior_region hP hn hwStar hrank hcons hx_int hα hx_DM
  refine ⟨β / α, div_nonneg hβ_nn hα.le, ?_⟩
  have h1 : α • B.toEuclideanLin (P.inwardNormal i) = P_a.toEuclideanLin x_bar := by
    rw [← map_smul, ← hx_DM, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← hB_mul]
  rw [show B.toEuclideanLin (P.inwardNormal i) = α⁻¹ • P_a.toEuclideanLin x_bar by
    rw [← h1, smul_smul, inv_mul_cancel₀ hα.ne', one_smul], hβ_eq, smul_smul, div_eq_inv_mul]

end Papers.arxiv_2610_29918
