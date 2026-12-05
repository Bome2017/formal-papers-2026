module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae Won Yoon, Chul Woo Lee, Jae won Lee,
   "Intrinsic Finite-Step Characterizations of Discrete General Helices", arXiv:2609.00673,
   https://arxiv.org/abs/2609.00673. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00673.FiniteStepAndPhase
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Planar Branch, Axis Dichotomy, and Branch Overlap of Discrete General Helices

Formalization of the orthogonal-axis characterization, the non-orthogonal/planar dichotomy for
discrete general helices, and the complete equivalence characterizing the alternating two-tangent
overlap locus (Section 5 of `arXiv:2609.00673`).

## Main declarations

- `Papers.«arxiv-2609.00673».inner_unitEdgeTangent_eq_zero_iff`,
  `Papers.«arxiv-2609.00673».orthogonal_axis_iff_planar`,
  `Papers.«arxiv-2609.00673».orthogonal_axis_iff_exists_base`,
  `Papers.«arxiv-2609.00673».orthogonal_axis_iff_mem_affinePlane`,
  `Papers.«arxiv-2609.00673».hasHelicalDirection_zero_iff_planar`,
  `Papers.«arxiv-2609.00673».isDiscreteGeneralHelix_zero_iff_planar`,
  `Papers.«arxiv-2609.00673».isDiscreteGeneralHelix_zero_iff_mem_affinePlane`:
  characterization of orthogonal helical directions ($T_k \cdot U = 0$) by planarity of the
  polygon in an affine plane orthogonal to $U$, independently of Frenet nondegeneracy.
- `Papers.«arxiv-2609.00673».discreteGeneralHelix_dichotomy_of_direction`,
  `Papers.«arxiv-2609.00673».discreteGeneralHelix_dichotomy_of_hasHelicalDirection`,
  `Papers.«arxiv-2609.00673».isDiscreteGeneralHelix_dichotomy`:
  non-orthogonal/planar dichotomy for discrete general helices.
- `Papers.«arxiv-2609.00673».orthogonal_and_nonorthogonal_helicalDirections_of_alternating`,
  `Papers.«arxiv-2609.00673».hasHelicalDirection_of_alternating_iff`,
  `Papers.«arxiv-2609.00673».branch_overlap_tfae`,
  `Papers.«arxiv-2609.00673».branch_overlap_iff`,
  `Papers.«arxiv-2609.00673».branch_overlap_iff_all_torsionAngle_eq_pi_and_const_turningAngle`,
  `Papers.«arxiv-2609.00673».branch_overlap_iff_isNonOrthogonal_and_all_torsionAngle_eq_pi`,
  `Papers.«arxiv-2609.00673».branch_overlap_iff_alternating_tangents`,
  `Papers.«arxiv-2609.00673».branch_overlap_iff_ncard_range_unitEdgeTangent`,
  `Papers.«arxiv-2609.00673».branch_overlap_iff_range_unitEdgeTangent_eq_pair`,
  `Papers.«arxiv-2609.00673».branch_overlap_iff_exists_two_positive_helicalDirections`,
  `Papers.«arxiv-2609.00673».branch_overlap_infinite_helicalDirections_and_planar`:
  full characterization of the overlap between the orthogonal and non-orthogonal branches as the
  alternating two-direction locus ($\phi_j = \pi$ and $\theta_i$ constant), matching the
  nonuniqueness locus of the phase characterization.

## Source correspondence

- Section 5 (`arXiv:2609.00673`):
  - `\label{prop:orthogonal-axis}`: `inner_unitEdgeTangent_eq_zero_iff`,
    `orthogonal_axis_iff_planar`, `orthogonal_axis_iff_exists_base`,
    `orthogonal_axis_iff_mem_affinePlane`, `hasHelicalDirection_zero_iff_planar`,
    `isDiscreteGeneralHelix_zero_iff_planar`, `isDiscreteGeneralHelix_zero_iff_mem_affinePlane`
  - `\label{cor:dichotomy}`: `discreteGeneralHelix_dichotomy_of_direction`,
    `discreteGeneralHelix_dichotomy_of_hasHelicalDirection`, `isDiscreteGeneralHelix_dichotomy`
  - `\label{rem:branch-overlap}`: `unitEdgeTangent_zero_ne_one`,
    `orthogonal_and_nonorthogonal_helicalDirections_of_alternating`,
    `hasHelicalDirection_of_alternating_iff`, `branch_overlap_tfae`, `branch_overlap_iff`,
    `branch_overlap_iff_all_torsionAngle_eq_pi_and_const_turningAngle`,
    `branch_overlap_iff_isNonOrthogonal_and_all_torsionAngle_eq_pi`,
    `branch_overlap_iff_alternating_tangents`,
    `branch_overlap_iff_ncard_range_unitEdgeTangent`,
    `branch_overlap_iff_range_unitEdgeTangent_eq_pair`,
    `branch_overlap_iff_exists_two_positive_helicalDirections`,
    `branch_overlap_infinite_helicalDirections_and_planar`

-/

@[expose] public section

open scoped EuclideanSpace Real RealInnerProductSpace

namespace Papers.arxiv_2609_00673

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section OrthogonalAxisAndPlanar

/-- A unit edge tangent is orthogonal to $U$ if and only if the edge vector $P_{k+1} - P_k$ is
orthogonal to $U$. -/
lemma inner_unitEdgeTangent_eq_zero_iff {n : ℕ} (P : Fin (n + 1) → ℝ³) (U : ℝ³) (k : Fin n) :
    ⟪unitEdgeTangent P k, U⟫ = 0 ↔ ⟪edgeVec P k, U⟫ = 0 := by
  constructor
  · intro h
    rw [edgeVec_eq_edgeLength_smul_unitEdgeTangent P k, real_inner_smul_left, h, mul_zero]
  · intro h
    rw [unitEdgeTangent_def, real_inner_smul_left, h, mul_zero]

private lemma inner_sub_zero_of_forall_edgeVec {n : ℕ} {P : Fin (n + 1) → ℝ³} {U : ℝ³}
    (h : ∀ k : Fin n, ⟪edgeVec P k, U⟫ = 0) (k : Fin (n + 1)) :
    ⟪P k - P 0, U⟫ = 0 := by
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero =>
    have h0 : (⟨0, hm⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0, sub_self, inner_zero_left]
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt_succ hm
    have hm1 : m < n + 1 := Nat.lt_succ_of_lt hm'
    let idx : Fin n := ⟨m, hm'⟩
    have hsucc : (⟨m + 1, hm⟩ : Fin (n + 1)) = idx.succ := rfl
    have hcast : (⟨m, hm1⟩ : Fin (n + 1)) = idx.castSucc := rfl
    have hdecomp : P idx.succ - P 0 = edgeVec P idx + (P idx.castSucc - P 0) := by
      rw [edgeVec_def]
      abel
    rw [hsucc, hdecomp, inner_add_left, h idx, ← hcast, ih hm1, zero_add]

private lemma inner_edgeVec_zero_of_forall_sub {n : ℕ} {P : Fin (n + 1) → ℝ³} {U : ℝ³}
    {p₀ : ℝ³} (h : ∀ k : Fin (n + 1), ⟪P k - p₀, U⟫ = 0) (k : Fin n) :
    ⟪edgeVec P k, U⟫ = 0 := by
  have hdecomp : edgeVec P k = (P k.succ - p₀) - (P k.castSucc - p₀) := by
    rw [edgeVec_def]
    abel
  rw [hdecomp, inner_sub_left, h k.succ, h k.castSucc, sub_self]

/-- **Orthogonal-axis characterization (anchored at $P_0$)**: independently of Frenet
nondegeneracy, all edge tangents are orthogonal to $U$ if and only if all vertices satisfy
$\langle P_k - P_0, U \rangle = 0$ (i.e., $P_k \in P_0 + U^\perp$). -/
theorem orthogonal_axis_iff_planar {n : ℕ} (P : Fin (n + 1) → ℝ³) (U : ℝ³) :
    (∀ k : Fin n, ⟪unitEdgeTangent P k, U⟫ = 0) ↔
      (∀ k : Fin (n + 1), ⟪P k - P 0, U⟫ = 0) := by
  simp_rw [inner_unitEdgeTangent_eq_zero_iff]
  exact ⟨inner_sub_zero_of_forall_edgeVec, inner_edgeVec_zero_of_forall_sub⟩

/-- **Orthogonal-axis characterization (general affine hyperplane form)**: all edge tangents are
orthogonal to $U$ if and only if all vertices lie in a common affine hyperplane
$\{X : \langle X - p_0, U \rangle = 0\}$. -/
theorem orthogonal_axis_iff_exists_base {n : ℕ} (P : Fin (n + 1) → ℝ³) (U : ℝ³) :
    (∀ k : Fin n, ⟪unitEdgeTangent P k, U⟫ = 0) ↔
      ∃ p₀ : ℝ³, ∀ k : Fin (n + 1), ⟪P k - p₀, U⟫ = 0 := by
  constructor
  · intro h
    exact ⟨P 0, (orthogonal_axis_iff_planar P U).mp h⟩
  · rintro ⟨p₀, hp₀⟩ k
    exact (inner_unitEdgeTangent_eq_zero_iff P U k).mpr (inner_edgeVec_zero_of_forall_sub hp₀ k)

/-- **Orthogonal-axis characterization (affine plane in $\mathbb{R}^3$)**: for any nonzero vector
$U \neq 0$, every edge tangent is orthogonal to $U$ if and only if all vertices lie in a
$2$-dimensional affine plane orthogonal to $U$. -/
theorem orthogonal_axis_iff_mem_affinePlane {n : ℕ} (P : Fin (n + 1) → ℝ³) {U : ℝ³}
    (hU : U ≠ 0) :
    (∀ k : Fin n, ⟪unitEdgeTangent P k, U⟫ = 0) ↔
      ∃ A : AffineSubspace ℝ ℝ³,
        A.direction = (Submodule.span ℝ {U})ᗮ ∧
          Module.finrank ℝ A.direction = 2 ∧
          ∀ k : Fin (n + 1), P k ∈ A := by
  constructor
  · intro h
    have hsub := (orthogonal_axis_iff_planar P U).mp h
    let A : AffineSubspace ℝ ℝ³ := AffineSubspace.mk' (P 0) (Submodule.span ℝ {U})ᗮ
    have hdir : A.direction = (Submodule.span ℝ {U})ᗮ := AffineSubspace.direction_mk' _ _
    have hfin : Module.finrank ℝ A.direction = 2 := by
      rw [hdir]
      have hspan : Module.finrank ℝ (Submodule.span ℝ {U}) = 1 := finrank_span_singleton hU
      have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {U})
      have hdim : Module.finrank ℝ ℝ³ = 3 := by simp
      omega
    refine ⟨A, hdir, hfin, fun k => ?_⟩
    rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact hsub k
  · rintro ⟨A, hdir, -, hmem⟩
    rw [orthogonal_axis_iff_planar]
    intro k
    have hv : P k - P 0 ∈ (Submodule.span ℝ {U})ᗮ := by
      rw [← hdir, ← vsub_eq_sub]
      exact (AffineSubspace.vsub_right_mem_direction_iff_mem (hmem 0) (P k)).mpr (hmem k)
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hv

/-- Characterization of an orthogonal helical direction $(U, 0)$ for a fixed unit vector $U$. -/
theorem hasHelicalDirection_zero_iff_planar {n : ℕ} (P : Fin (n + 1) → ℝ³) (U : ℝ³) :
    (‖U‖ = 1 ∧ ∀ k : Fin n, ⟪unitEdgeTangent P k, U⟫ = 0) ↔
      (‖U‖ = 1 ∧ ∀ k : Fin (n + 1), ⟪P k - P 0, U⟫ = 0) :=
  and_congr_right fun _ => orthogonal_axis_iff_planar P U

/-- A polygon admits an orthogonal helical direction $(U, 0)$ if and only if there exists a unit
normal $U$ such that all vertices lie in $P_0 + U^\perp$. -/
theorem isDiscreteGeneralHelix_zero_iff_planar {n : ℕ} (P : Fin (n + 1) → ℝ³) :
    (∃ U : ℝ³, ‖U‖ = 1 ∧ ∀ k : Fin n, ⟪unitEdgeTangent P k, U⟫ = 0) ↔
      (∃ U : ℝ³, ‖U‖ = 1 ∧ ∀ k : Fin (n + 1), ⟪P k - P 0, U⟫ = 0) :=
  exists_congr fun U => hasHelicalDirection_zero_iff_planar P U

/-- A polygon admits an orthogonal helical direction $(U, 0)$ if and only if all of its vertices
lie in a $2$-dimensional affine plane in $\mathbb{R}^3$. -/
theorem isDiscreteGeneralHelix_zero_iff_mem_affinePlane {n : ℕ} (P : Fin (n + 1) → ℝ³) :
    (∃ U : ℝ³, ‖U‖ = 1 ∧ ∀ k : Fin n, ⟪unitEdgeTangent P k, U⟫ = 0) ↔
      ∃ A : AffineSubspace ℝ ℝ³,
        Module.finrank ℝ A.direction = 2 ∧ ∀ k : Fin (n + 1), P k ∈ A := by
  constructor
  · rintro ⟨U, hU, h⟩
    have hUne : U ≠ 0 := norm_ne_zero_iff.mp (by rw [hU]; exact one_ne_zero)
    obtain ⟨A, -, hfin, hmem⟩ := (orthogonal_axis_iff_mem_affinePlane P hUne).mp h
    exact ⟨A, hfin, hmem⟩
  · rintro ⟨A, hfin, hmem⟩
    have hadd := Submodule.finrank_add_finrank_orthogonal A.direction
    have hdim : Module.finrank ℝ ℝ³ = 3 := by simp
    have hfin_orth : 0 < Module.finrank ℝ A.directionᗮ := by omega
    have hne_bot : A.directionᗮ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hfin_orth
      exact lt_irrefl 0 hfin_orth
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    let U : ℝ³ := ‖v‖⁻¹ • v
    have hU_norm : ‖U‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    have hU_orth : U ∈ A.directionᗮ := A.directionᗮ.smul_mem _ hv_mem
    refine ⟨U, hU_norm, ?_⟩
    rw [orthogonal_axis_iff_planar]
    intro k
    have hpk : P k - P 0 ∈ A.direction := by
      rw [← vsub_eq_sub]
      exact (AffineSubspace.vsub_right_mem_direction_iff_mem (hmem 0) (P k)).mpr (hmem k)
    exact hU_orth (P k - P 0) hpk

end OrthogonalAxisAndPlanar

section NonOrthogonalPlanarDichotomy

/-- **Non-orthogonal/planar dichotomy (given direction $(U, c)$)**: for a Frenet polygonal curve
with $n \ge 3$ and helical direction $(U, c)$, if $c \neq 0$ then $P$ is a non-orthogonal discrete
general helix admitting a phase parametrization; if $c = 0$ then all vertices of $P$ lie in the
affine plane $P_0 + U^\perp$. -/
theorem discreteGeneralHelix_dichotomy_of_direction {n : ℕ} (hn : 3 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P) {U : ℝ³} (hU : ‖U‖ = 1) {c : ℝ}
    (hc : ∀ k : Fin n, ⟪unitEdgeTangent P k, U⟫ = c) :
    (c ≠ 0 → IsNonOrthogonalDiscreteGeneralHelix P ∧
      ∃ α ψ, IsPhaseParametrization (turningAngle P) (torsionAngle P) α ψ) ∧
    (c = 0 → ∀ k : Fin (n + 1), ⟪P k - P 0, U⟫ = 0) := by
  refine ⟨fun hc0 => ?_, fun hc0 => ?_⟩
  · have hnon : IsNonOrthogonalDiscreteGeneralHelix P := ⟨U, hU, c, hc0, hc⟩
    exact ⟨hnon,
      (isNonOrthogonalDiscreteGeneralHelix_iff_exists_phaseParametrization hn hP).mp hnon⟩
  · rw [hc0] at hc
    exact (orthogonal_axis_iff_planar P U).mp hc

/-- **Non-orthogonal/planar dichotomy (`HasHelicalDirection` form)**: for any Frenet polygonal
curve with $n \ge 3$ and any chosen helical direction $U$, either $P$ is a non-orthogonal discrete
general helix admitting a phase parametrization, or $U$ is an orthogonal helical direction and all
vertices of $P$ lie in $P_0 + U^\perp$. -/
theorem discreteGeneralHelix_dichotomy_of_hasHelicalDirection {n : ℕ} (hn : 3 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P) {U : ℝ³}
    (hhel : HasHelicalDirection P U) :
    (IsNonOrthogonalDiscreteGeneralHelix P ∧
      ∃ α ψ, IsPhaseParametrization (turningAngle P) (torsionAngle P) α ψ) ∨
    ((∀ k : Fin n, ⟪unitEdgeTangent P k, U⟫ = 0) ∧
      ∀ k : Fin (n + 1), ⟪P k - P 0, U⟫ = 0) := by
  rcases hhel with ⟨hU, c, hc⟩
  by_cases hc0 : c = 0
  · refine Or.inr ⟨?_, (discreteGeneralHelix_dichotomy_of_direction hn hP hU hc).2 hc0⟩
    simpa [hc0] using hc
  · exact Or.inl ((discreteGeneralHelix_dichotomy_of_direction hn hP hU hc).1 hc0)

/-- **Non-orthogonal/planar dichotomy**: every Frenet discrete general helix with $n \ge 3$ either
is a non-orthogonal discrete general helix admitting a phase parametrization, or admits a unit
normal $U$ with all vertices in $P_0 + U^\perp$. -/
theorem isDiscreteGeneralHelix_dichotomy {n : ℕ} (hn : 3 ≤ n) {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) (hhel : IsDiscreteGeneralHelix P) :
    (IsNonOrthogonalDiscreteGeneralHelix P ∧
      ∃ α ψ, IsPhaseParametrization (turningAngle P) (torsionAngle P) α ψ) ∨
    ∃ U : ℝ³, ‖U‖ = 1 ∧ ∀ k : Fin (n + 1), ⟪P k - P 0, U⟫ = 0 := by
  rcases hhel with ⟨U, hU, c, hc⟩
  rcases discreteGeneralHelix_dichotomy_of_hasHelicalDirection hn hP ⟨hU, c, hc⟩ with h | h
  · exact Or.inl h
  · exact Or.inr ⟨U, hU, h.2⟩

end NonOrthogonalPlanarDichotomy

section BranchOverlap

/-- In any Frenet polygonal curve with $n \ge 2$, the first two unit edge tangents $T_0$ and $T_1$
are distinct. -/
theorem unitEdgeTangent_zero_ne_one {n : ℕ} (hn : 2 ≤ n) {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) :
    unitEdgeTangent P ⟨0, by omega⟩ ≠ unitEdgeTangent P ⟨1, by omega⟩ := by
  let i0 : Fin (n - 1) := ⟨0, Nat.sub_pos_of_lt hn⟩
  exact (((isFrenetPolygonalCurve_iff_not_parallel P).mp hP).2 i0).1.symm

/-- Explicit construction of both an orthogonal helical direction (`discreteBinormal P 0`) and a
positive non-orthogonal helical direction (normalization of $T_0 + T_1$) on an alternating
two-direction Frenet polygonal curve. -/
theorem orthogonal_and_nonorthogonal_helicalDirections_of_alternating {n : ℕ} (hn : 2 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P)
    (halt : ∀ k : Fin n, unitEdgeTangent P k =
      if Even k.1 then unitEdgeTangent P ⟨0, by omega⟩ else unitEdgeTangent P ⟨1, by omega⟩) :
    let i0 : Fin (n - 1) := ⟨0, Nat.sub_pos_of_lt hn⟩
    let U₀ : ℝ³ := discreteBinormal P i0
    let T₀ : ℝ³ := unitEdgeTangent P ⟨0, by omega⟩
    let T₁ : ℝ³ := unitEdgeTangent P ⟨1, by omega⟩
    let W : ℝ³ := T₀ + T₁
    let U₁ : ℝ³ := ‖W‖⁻¹ • W
    let c₁ : ℝ := (1 + ⟪T₀, T₁⟫) / ‖W‖
    ‖U₀‖ = 1 ∧ (∀ k : Fin n, ⟪unitEdgeTangent P k, U₀⟫ = 0) ∧
      (∀ k : Fin (n + 1), ⟪P k - P 0, U₀⟫ = 0) ∧
      ‖U₁‖ = 1 ∧ 0 < c₁ ∧ ∀ k : Fin n, ⟪unitEdgeTangent P k, U₁⟫ = c₁ := by
  intro i0 U₀ T₀ T₁ W U₁ c₁
  have hU₀_norm : ‖U₀‖ = 1 := norm_discreteBinormal hP i0
  have hT₀_orth : ⟪T₀, U₀⟫ = 0 := inner_prevEdgeTangent_discreteBinormal P i0
  have hT₁_orth : ⟪T₁, U₀⟫ = 0 := inner_currEdgeTangent_discreteBinormal P i0
  have hU₀_orth : ∀ k : Fin n, ⟪unitEdgeTangent P k, U₀⟫ = 0 := fun k => by
    rw [halt k]
    split_ifs
    · exact hT₀_orth
    · exact hT₁_orth
  have hU₀_planar : ∀ k : Fin (n + 1), ⟪P k - P 0, U₀⟫ = 0 :=
    (orthogonal_axis_iff_planar P U₀).mp hU₀_orth
  have hnot_para := ((isFrenetPolygonalCurve_iff_not_parallel P).mp hP).2 i0
  have hT_ne_neg : T₁ ≠ -T₀ := hnot_para.2
  have hW_ne : W ≠ 0 := fun h => hT_ne_neg (eq_neg_of_add_eq_zero_right h)
  have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW_ne
  have hU₁_norm : ‖U₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hW_pos.ne']
  have habs_lt : |⟪T₀, T₁⟫| < 1 := ((isFrenetPolygonalCurve_iff_abs_inner_lt_one P).mp hP).2 i0
  have hnum_pos : 0 < 1 + ⟪T₀, T₁⟫ := by linarith [(abs_lt.mp habs_lt).1]
  have hc₁_pos : 0 < c₁ := div_pos hnum_pos hW_pos
  have hT₀_self : ⟪T₀, T₀⟫ = 1 := inner_self_unitEdgeTangent hP.hasNonzeroEdges ⟨0, by omega⟩
  have hT₁_self : ⟪T₁, T₁⟫ = 1 := inner_self_unitEdgeTangent hP.hasNonzeroEdges ⟨1, by omega⟩
  have hT₀_U₁ : ⟪T₀, U₁⟫ = c₁ := by
    dsimp [U₁, W, c₁]
    rw [real_inner_smul_right, inner_add_right, hT₀_self, div_eq_inv_mul]
  have hT₁_U₁ : ⟪T₁, U₁⟫ = c₁ := by
    dsimp [U₁, c₁]
    rw [real_inner_smul_right, inner_add_right, hT₁_self, real_inner_comm T₁ T₀, div_eq_inv_mul,
      add_comm 1]
  have hU₁_const : ∀ k : Fin n, ⟪unitEdgeTangent P k, U₁⟫ = c₁ := fun k => by
    rw [halt k]
    split_ifs
    · exact hT₀_U₁
    · exact hT₁_U₁
  exact ⟨hU₀_norm, hU₀_orth, hU₀_planar, hU₁_norm, hc₁_pos, hU₁_const⟩

/-- On an alternating two-direction polygonal curve, a unit vector $U$ is a helical direction if
and only if $U \in (T_1 - T_0)^\perp$. -/
theorem hasHelicalDirection_of_alternating_iff {n : ℕ} (hn : 2 ≤ n) {P : Fin (n + 1) → ℝ³}
    (halt : ∀ k : Fin n, unitEdgeTangent P k =
      if Even k.1 then unitEdgeTangent P ⟨0, by omega⟩ else unitEdgeTangent P ⟨1, by omega⟩)
    (U : ℝ³) :
    HasHelicalDirection P U ↔
      ‖U‖ = 1 ∧ ⟪unitEdgeTangent P ⟨1, by omega⟩ - unitEdgeTangent P ⟨0, by omega⟩, U⟫ = 0 := by
  constructor
  · rintro ⟨hU, c, hc⟩
    refine ⟨hU, ?_⟩
    rw [inner_sub_left, hc ⟨1, by omega⟩, hc ⟨0, by omega⟩, sub_self]
  · rintro ⟨hU, hperp⟩
    refine ⟨hU, ⟪unitEdgeTangent P ⟨0, by omega⟩, U⟫, fun k => ?_⟩
    rw [inner_sub_left, sub_eq_zero] at hperp
    rw [halt k]
    split_ifs
    · rfl
    · exact hperp

private lemma range_unitEdgeTangent_eq_pair_of_overlap {n : ℕ} (hn : 2 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P)
    (horth : ∃ U₀ : ℝ³, ‖U₀‖ = 1 ∧ ∀ k : Fin n, ⟪unitEdgeTangent P k, U₀⟫ = 0)
    (hnon : IsNonOrthogonalDiscreteGeneralHelix P) :
    ∃ A B : ℝ³, A ≠ B ∧ Set.range (unitEdgeTangent P) = {A, B} := by
  rcases horth with ⟨U₀, hU₀, hT_U₀⟩
  rcases hnon with ⟨U, -, c, hc0, hT_U⟩
  let V : ℝ³ := U - ⟪U, U₀⟫ • U₀
  have hU₀_self : ⟪U₀, U₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hU₀, one_pow]
  have hU₀V : ⟪U₀, V⟫ = 0 := by
    dsimp [V]
    rw [inner_sub_right, real_inner_smul_right, hU₀_self, mul_one, real_inner_comm, sub_self]
  have hV_ne : V ≠ 0 := by
    intro hV0
    have hU_eq : U = ⟪U, U₀⟫ • U₀ := sub_eq_zero.mp hV0
    have hk0 : Fin n := ⟨0, by omega⟩
    have hc_eq := hT_U hk0
    rw [hU_eq, real_inner_smul_right, hT_U₀ hk0, mul_zero] at hc_eq
    exact hc0 hc_eq.symm
  have hV_norm : ‖V‖ ≠ 0 := norm_ne_zero_iff.mpr hV_ne
  let e₂ : ℝ³ := ‖V‖⁻¹ • V
  let e₃ : ℝ³ := InnerProductGeometry.cross3 U₀ e₂
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hV_norm]
  have hU₀e₂ : ⟪U₀, e₂⟫ = 0 := by
    rw [real_inner_smul_right, hU₀V, mul_zero]
  have hf : InnerProductGeometry.IsRightHandedFrame3 U₀ e₂ e₃ :=
    (InnerProductGeometry.isRightHandedFrame3_iff U₀ e₂ e₃).mpr
      ⟨hU₀, he₂_norm, hU₀e₂, rfl⟩
  have hU_decomp : U = ⟪U, U₀⟫ • U₀ + ‖V‖ • e₂ := by
    dsimp [e₂, V]
    rw [smul_smul, mul_inv_cancel₀ hV_norm, one_smul]
    abel
  have hT_coord : ∀ k : Fin n,
      unitEdgeTangent P k =
        (c / ‖V‖) • e₂ + ⟪e₃, unitEdgeTangent P k⟫ • e₃ := fun k => by
    have hexp := hf.eq_inner_smul_add (unitEdgeTangent P k)
    have h0 : ⟪U₀, unitEdgeTangent P k⟫ = 0 := by rw [real_inner_comm]; exact hT_U₀ k
    have h2 : ⟪e₂, unitEdgeTangent P k⟫ = c / ‖V‖ := by
      have hku := hT_U k
      rw [hU_decomp, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hT_U₀ k, mul_zero, zero_add] at hku
      rw [real_inner_comm]
      exact (eq_div_iff hV_norm).mpr (by linarith)
    rw [h0, h2, zero_smul, zero_add] at hexp
    exact hexp
  let hk0 : Fin n := ⟨0, by omega⟩
  let s : ℝ := ⟪e₃, unitEdgeTangent P hk0⟫
  have hs_sq : ∀ k : Fin n, ⟪e₃, unitEdgeTangent P k⟫ ^ 2 = 1 - (c / ‖V‖) ^ 2 := fun k => by
    have hnorm : ‖unitEdgeTangent P k‖ ^ 2 = 1 := by
      rw [norm_unitEdgeTangent hP.hasNonzeroEdges k, one_pow]
    conv_lhs at hnorm => rw [hT_coord k, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hf.inner_n_n, hf.inner_n_b, hf.inner_b_n, hf.inner_b_b] at hnorm
    linarith
  let A : ℝ³ := (c / ‖V‖) • e₂ + s • e₃
  let B : ℝ³ := (c / ‖V‖) • e₂ + (-s) • e₃
  have hmem : ∀ k : Fin n, unitEdgeTangent P k = A ∨ unitEdgeTangent P k = B := fun k => by
    have hsq : ⟪e₃, unitEdgeTangent P k⟫ ^ 2 = s ^ 2 := by
      rw [hs_sq k, hs_sq hk0]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
    · left; rw [hT_coord k, heq]
    · right; rw [hT_coord k, heq]
  have hT0_eq : unitEdgeTangent P hk0 = A := hT_coord hk0
  have hT1_ne : unitEdgeTangent P ⟨1, by omega⟩ ≠ A := by
    rw [← hT0_eq]
    exact (unitEdgeTangent_zero_ne_one hn hP).symm
  have hT1_eq : unitEdgeTangent P ⟨1, by omega⟩ = B := (hmem ⟨1, by omega⟩).resolve_left hT1_ne
  refine ⟨A, B, fun hAB => hT1_ne (hT1_eq.trans hAB.symm), ?_⟩
  ext X
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact hmem k
  · rintro (rfl | rfl)
    · exact ⟨hk0, hT0_eq⟩
    · exact ⟨⟨1, by omega⟩, hT1_eq⟩

private lemma alternating_tangents_of_range_eq_pair {n : ℕ} (hn : 2 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P)
    (hpair : ∃ A B : ℝ³, A ≠ B ∧ Set.range (unitEdgeTangent P) = {A, B}) :
    ∀ k : Fin n, unitEdgeTangent P k =
      if Even k.1 then unitEdgeTangent P ⟨0, by omega⟩ else unitEdgeTangent P ⟨1, by omega⟩ := by
  rcases hpair with ⟨A, B, -, hrange⟩
  have hne : unitEdgeTangent P ⟨0, by omega⟩ ≠ unitEdgeTangent P ⟨1, by omega⟩ :=
    unitEdgeTangent_zero_ne_one hn hP
  have hmem : ∀ k : Fin n,
      unitEdgeTangent P k = unitEdgeTangent P ⟨0, by omega⟩ ∨
        unitEdgeTangent P k = unitEdgeTangent P ⟨1, by omega⟩ := by
    have h0_mem : unitEdgeTangent P ⟨0, by omega⟩ ∈ ({A, B} : Set ℝ³) := by
      rw [← hrange]
      exact ⟨_, rfl⟩
    have h1_mem : unitEdgeTangent P ⟨1, by omega⟩ ∈ ({A, B} : Set ℝ³) := by
      rw [← hrange]
      exact ⟨_, rfl⟩
    intro k
    have hk_mem : unitEdgeTangent P k ∈ ({A, B} : Set ℝ³) := by
      rw [← hrange]
      exact ⟨k, rfl⟩
    rcases h0_mem with h0 | h0 <;> rcases h1_mem with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 hk_mem
      rcases hk_mem with hk | hk
      · exact Or.inl (hk.trans h0.symm)
      · exact Or.inr (hk.trans h1.symm)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 hk_mem
      rcases hk_mem with hk | hk
      · exact Or.inr (hk.trans h1.symm)
      · exact Or.inl (hk.trans h0.symm)
    · exact absurd (h0.trans h1.symm) hne
  intro k
  obtain ⟨m, hm⟩ := k
  induction m with
  | zero =>
    change unitEdgeTangent P ⟨0, hm⟩ =
      if Even 0 then unitEdgeTangent P ⟨0, by omega⟩ else unitEdgeTangent P ⟨1, by omega⟩
    rw [ite_eq_left_iff.mpr fun h => absurd Even.zero h]
  | succ m ih =>
    have hm' : m < n := Nat.lt_of_succ_lt hm
    let idx : Fin (n - 1) := ⟨m, by omega⟩
    have hprev : prevEdgeIdx idx = ⟨m, hm'⟩ := rfl
    have hcurr : currEdgeIdx idx = ⟨m + 1, hm⟩ := rfl
    have hdiff : unitEdgeTangent P (currEdgeIdx idx) ≠ unitEdgeTangent P (prevEdgeIdx idx) :=
      (((isFrenetPolygonalCurve_iff_not_parallel P).mp hP).2 idx).1
    rw [hcurr, hprev, ih hm'] at hdiff
    change unitEdgeTangent P ⟨m + 1, hm⟩ =
      if Even (m + 1) then unitEdgeTangent P ⟨0, by omega⟩ else unitEdgeTangent P ⟨1, by omega⟩
    by_cases hev : Even m
    · have hev1 : ¬ Even (m + 1) := Nat.even_add_one.not.mpr (not_not.mpr hev)
      rw [ite_eq_left_iff.mpr fun h => absurd hev h] at hdiff
      rw [ite_eq_right_iff.mpr fun h => absurd h hev1]
      exact (hmem ⟨m + 1, hm⟩).resolve_left hdiff
    · have hev1 : Even (m + 1) := Nat.even_add_one.mpr hev
      rw [ite_eq_right_iff.mpr fun h => absurd h hev] at hdiff
      rw [ite_eq_left_iff.mpr fun h => absurd hev1 h]
      exact (hmem ⟨m + 1, hm⟩).resolve_right hdiff

private lemma torsionAngle_eq_pi_and_turningAngle_const_of_alternating {n : ℕ} (hn : 2 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P)
    (halt : ∀ k : Fin n, unitEdgeTangent P k =
      if Even k.1 then unitEdgeTangent P ⟨0, by omega⟩ else unitEdgeTangent P ⟨1, by omega⟩) :
    (∀ j : Fin (n - 2), torsionAngle P j = π) ∧
      ∀ i : Fin (n - 1), turningAngle P i = turningAngle P ⟨0, Nat.sub_pos_of_lt hn⟩ := by
  refine ⟨fun j => ?_, fun i => ?_⟩
  · rw [torsionAngle_eq_pi_iff_discreteBinormal_eq_neg hP j]
    have hT_eq : unitEdgeTangent P (currEdgeIdx (currFrameIdx j)) =
        unitEdgeTangent P (prevEdgeIdx (prevFrameIdx j)) := by
      have hev : Even (j.1 + 2) ↔ Even j.1 := by rw [Nat.even_add]; simp
      have hidx1 : (currEdgeIdx (currFrameIdx j)).1 = j.1 + 2 := by
        rw [currEdgeIdx_val, currFrameIdx_val, Nat.add_assoc]
      have hidx0 : (prevEdgeIdx (prevFrameIdx j)).1 = j.1 := by
        rw [prevEdgeIdx_val, prevFrameIdx_val]
      rw [halt (currEdgeIdx (currFrameIdx j)), halt (prevEdgeIdx (prevFrameIdx j))]
      by_cases h : Even j.1
      · have h1 : Even (currEdgeIdx (currFrameIdx j)).1 := by rw [hidx1]; exact hev.mpr h
        have h2 : Even (prevEdgeIdx (prevFrameIdx j)).1 := by rw [hidx0]; exact h
        rw [ite_eq_left_iff.mpr fun hnc => absurd h1 hnc,
          ite_eq_left_iff.mpr fun hnc => absurd h2 hnc]
      · have h1 : ¬Even (currEdgeIdx (currFrameIdx j)).1 := by
          rw [hidx1]; exact fun hc => h (hev.mp hc)
        have h2 : ¬Even (prevEdgeIdx (prevFrameIdx j)).1 := by rw [hidx0]; exact h
        rw [ite_eq_right_iff.mpr fun hc => absurd hc h1,
          ite_eq_right_iff.mpr fun hc => absurd hc h2]
    have hcr : InnerProductGeometry.cross3
        (unitEdgeTangent P (prevEdgeIdx (currFrameIdx j)))
        (unitEdgeTangent P (currEdgeIdx (currFrameIdx j))) =
        -InnerProductGeometry.cross3
          (unitEdgeTangent P (prevEdgeIdx (prevFrameIdx j)))
          (unitEdgeTangent P (currEdgeIdx (prevFrameIdx j))) := by
      rw [prevEdgeIdx_currFrameIdx j, hT_eq, InnerProductGeometry.cross3_anticomm]
    rw [discreteBinormal_def, discreteBinormal_def, hcr, norm_neg, smul_neg]
  · have hcos_eq : ⟪unitEdgeTangent P (prevEdgeIdx i), unitEdgeTangent P (currEdgeIdx i)⟫ =
        ⟪unitEdgeTangent P ⟨0, by omega⟩, unitEdgeTangent P ⟨1, by omega⟩⟫ := by
      rw [halt (prevEdgeIdx i), halt (currEdgeIdx i)]
      by_cases h : Even i.1
      · have h1 : Even (prevEdgeIdx i).1 := by rw [prevEdgeIdx_val]; exact h
        have h2 : ¬Even (currEdgeIdx i).1 := by
          rw [currEdgeIdx_val]; exact Nat.even_add_one.not.mpr (not_not.mpr h)
        rw [ite_eq_left_iff.mpr fun hnc => absurd h1 hnc,
          ite_eq_right_iff.mpr fun hc => absurd hc h2]
      · have h1 : ¬Even (prevEdgeIdx i).1 := by rw [prevEdgeIdx_val]; exact h
        have h2 : Even (currEdgeIdx i).1 := by
          rw [currEdgeIdx_val]; exact Nat.even_add_one.mpr h
        rw [ite_eq_right_iff.mpr fun hc => absurd hc h1,
          ite_eq_left_iff.mpr fun hnc => absurd h2 hnc, real_inner_comm]
    have h0 : prevEdgeIdx ⟨0, Nat.sub_pos_of_lt hn⟩ = ⟨0, by omega⟩ := rfl
    have h1 : currEdgeIdx ⟨0, Nat.sub_pos_of_lt hn⟩ = ⟨1, by omega⟩ := rfl
    rw [turningAngle_def, turningAngle_def, h0, h1, hcos_eq]

private lemma alternating_tangents_of_torsion_and_turning {n : ℕ} (hn : 2 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P)
    (hpi : ∀ j : Fin (n - 2), torsionAngle P j = π)
    (htheta : ∀ i : Fin (n - 1), turningAngle P i = turningAngle P ⟨0, Nat.sub_pos_of_lt hn⟩) :
    ∀ k : Fin n, unitEdgeTangent P k =
      if Even k.1 then unitEdgeTangent P ⟨0, by omega⟩ else unitEdgeTangent P ⟨1, by omega⟩ := by
  have hstep : ∀ j : Fin (n - 2),
      unitEdgeTangent P (currEdgeIdx (currFrameIdx j)) =
        unitEdgeTangent P (prevEdgeIdx (prevFrameIdx j)) := fun j =>
    curr_unitEdgeTangent_succ_eq_prev_of_torsionAngle_eq_pi hP j (hpi j)
      ((htheta (currFrameIdx j)).trans (htheta (prevFrameIdx j)).symm)
  intro k
  obtain ⟨m, hm⟩ := k
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp
    · simp
    · let j : Fin (n - 2) := ⟨m, by omega⟩
      have hcurr : (⟨m + 2, hm⟩ : Fin n) = currEdgeIdx (currFrameIdx j) := by
        ext; simp [j]
      have hprev : prevEdgeIdx (prevFrameIdx j) = ⟨m, by omega⟩ := rfl
      have hm_lt : m < m + 2 := by omega
      have hev : Even (m + 2) ↔ Even m := by rw [Nat.even_add]; simp
      have hidx : (currEdgeIdx (currFrameIdx j)).1 = m + 2 := by
        rw [currEdgeIdx_val, currFrameIdx_val, Nat.add_assoc]
      rw [hcurr, hstep j, hprev, ih m hm_lt (by omega)]
      by_cases h : Even m
      · have h2 : Even (currEdgeIdx (currFrameIdx j)).1 := by rw [hidx]; exact hev.mpr h
        rw [ite_eq_left_iff.mpr fun hnc => absurd h hnc,
          ite_eq_left_iff.mpr fun hnc => absurd h2 hnc]
      · have h2 : ¬Even (currEdgeIdx (currFrameIdx j)).1 := by
          rw [hidx]; exact fun hc => h (hev.mp hc)
        rw [ite_eq_right_iff.mpr fun hc => absurd hc h,
          ite_eq_right_iff.mpr fun hc => absurd hc h2]

/-- **Branch-overlap characterization (TFAE)**: for a Frenet polygonal curve with $n \ge 3$,
the following seven conditions are pairwise equivalent:
1. $P$ admits both an orthogonal helical direction and a non-orthogonal helical direction;
2. every torsion angle equals $\pi$ and all turning angles are equal;
3. $P$ is a non-orthogonal discrete general helix with every torsion angle equal to $\pi$;
4. the unit edge tangents alternate between $T_0$ and $T_1$;
5. the tangent indicatrix image consists of two distinct vectors;
6. the cardinality of the tangent indicatrix image equals $2$;
7. $P$ admits at least two distinct positive oriented helical directions. -/
theorem branch_overlap_tfae {n : ℕ} (hn : 3 ≤ n) {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) :
    List.TFAE
      [ (∃ U₀ : ℝ³, ‖U₀‖ = 1 ∧ ∀ k : Fin n, ⟪unitEdgeTangent P k, U₀⟫ = 0) ∧
          IsNonOrthogonalDiscreteGeneralHelix P,
        (∀ j : Fin (n - 2), torsionAngle P j = π) ∧
          ∀ i : Fin (n - 1), turningAngle P i = turningAngle P ⟨0, by omega⟩,
        IsNonOrthogonalDiscreteGeneralHelix P ∧
          ∀ j : Fin (n - 2), torsionAngle P j = π,
        ∀ k : Fin n, unitEdgeTangent P k =
          if Even k.1 then unitEdgeTangent P ⟨0, by omega⟩
          else unitEdgeTangent P ⟨1, by omega⟩,
        ∃ A B : ℝ³, A ≠ B ∧ Set.range (unitEdgeTangent P) = {A, B},
        (Set.range (unitEdgeTangent P)).ncard = 2,
        ∃ U₁ U₂ : ℝ³, U₁ ≠ U₂ ∧ ‖U₁‖ = 1 ∧ ‖U₂‖ = 1 ∧
          (∃ c₁ > 0, ∀ k : Fin n, ⟪unitEdgeTangent P k, U₁⟫ = c₁) ∧
          (∃ c₂ > 0, ∀ k : Fin n, ⟪unitEdgeTangent P k, U₂⟫ = c₂) ] := by
  have hn2 : 2 ≤ n := by omega
  tfae_have 1 → 5 := fun ⟨horth, hnon⟩ =>
    range_unitEdgeTangent_eq_pair_of_overlap hn2 hP horth hnon
  tfae_have 5 ↔ 6 := Set.ncard_eq_two.symm
  tfae_have 5 → 4 := alternating_tangents_of_range_eq_pair hn2 hP
  tfae_have 4 → 2 := torsionAngle_eq_pi_and_turningAngle_const_of_alternating hn2 hP
  tfae_have 2 → 4 := fun ⟨hpi, htheta⟩ =>
    alternating_tangents_of_torsion_and_turning hn2 hP hpi htheta
  tfae_have 4 → 1 := fun halt => by
    obtain ⟨hU₀, hU₀_orth, -, hU₁, hc₁, hU₁_const⟩ :=
      orthogonal_and_nonorthogonal_helicalDirections_of_alternating hn2 hP halt
    exact ⟨⟨_, hU₀, hU₀_orth⟩, _, hU₁, _, hc₁.ne', hU₁_const⟩
  tfae_have 2 → 3 := fun ⟨hpi, htheta⟩ => by
    have halt := alternating_tangents_of_torsion_and_turning hn2 hP hpi htheta
    obtain ⟨-, -, -, hU₁, hc₁, hU₁_const⟩ :=
      orthogonal_and_nonorthogonal_helicalDirections_of_alternating hn2 hP halt
    exact ⟨⟨_, hU₁, _, hc₁.ne', hU₁_const⟩, hpi⟩
  tfae_have 3 → 2 := fun ⟨hnon, hpi⟩ => by
    refine ⟨hpi, fun i => ?_⟩
    obtain ⟨y, hy⟩ := (isNonOrthogonalDiscreteGeneralHelix_iff_isCompatibleBinormalCoeffs hn2 hP).mp
      hnon
    obtain ⟨m, hm⟩ := i
    induction m with
    | zero => rfl
    | succ m ih =>
      have hm0 : m < n - 1 := Nat.lt_of_succ_lt hm
      let j : Fin (n - 2) := ⟨m, by omega⟩
      have hsucc := turningAngle_const_of_isCompatibleBinormalCoeffs_of_all_pi hP hpi hy j
      have hcurr : (⟨m + 1, hm⟩ : Fin (n - 1)) = currFrameIdx j := rfl
      have hprev : prevFrameIdx j = ⟨m, hm0⟩ := rfl
      rw [hcurr, hsucc, hprev]
      exact ih hm0
  tfae_have 3 → 7 := fun ⟨hnon, hpi⟩ => by
    obtain ⟨f, hf_inj⟩ := helicalDirections_infinite_of_all_torsionAngle_eq_pi hn2 hP hpi hnon
    have hne : (f 0).1 ≠ (f 1).1 := fun h =>
      zero_ne_one (hf_inj (Subtype.ext h))
    exact ⟨(f 0).1, (f 1).1, hne, (f 0).2.1, (f 1).2.1, (f 0).2.2, (f 1).2.2⟩
  tfae_have 7 → 3 := by
    rintro ⟨U₁, U₂, hne, hU₁, hU₂, ⟨c₁, hc₁_pos, hc₁⟩, ⟨c₂, hc₂_pos, hc₂⟩⟩
    refine ⟨⟨U₁, hU₁, c₁, hc₁_pos.ne', hc₁⟩, fun j => ?_⟩
    by_contra hphi
    exact hne (helicalDirection_unique_of_torsionAngle_ne_pi hn2 hP hphi hU₁ hU₂ hc₁_pos hc₂_pos
      hc₁ hc₂).1
  tfae_finish

/-- **Branch-overlap equivalence (summary)**: for a Frenet polygonal curve with $n \ge 3$,
admitting both an orthogonal and a non-orthogonal helical direction is equivalent to having all
torsion angles equal to $\pi$ with constant turning angle, to being a non-orthogonal helix with all
torsion angles $\pi$, to having alternating tangents, and to having tangent set of cardinality
$2$. -/
theorem branch_overlap_iff {n : ℕ} (hn : 3 ≤ n) {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) :
    (((∃ U₀ : ℝ³, ‖U₀‖ = 1 ∧ ∀ k : Fin n, ⟪unitEdgeTangent P k, U₀⟫ = 0) ∧
        IsNonOrthogonalDiscreteGeneralHelix P) ↔
      ((∀ j : Fin (n - 2), torsionAngle P j = π) ∧
        ∀ i : Fin (n - 1), turningAngle P i = turningAngle P ⟨0, by omega⟩)) ∧
    (((∃ U₀ : ℝ³, ‖U₀‖ = 1 ∧ ∀ k : Fin n, ⟪unitEdgeTangent P k, U₀⟫ = 0) ∧
        IsNonOrthogonalDiscreteGeneralHelix P) ↔
      (IsNonOrthogonalDiscreteGeneralHelix P ∧
        ∀ j : Fin (n - 2), torsionAngle P j = π)) ∧
    (((∃ U₀ : ℝ³, ‖U₀‖ = 1 ∧ ∀ k : Fin n, ⟪unitEdgeTangent P k, U₀⟫ = 0) ∧
        IsNonOrthogonalDiscreteGeneralHelix P) ↔
      (∀ k : Fin n, unitEdgeTangent P k =
        if Even k.1 then unitEdgeTangent P ⟨0, by omega⟩
        else unitEdgeTangent P ⟨1, by omega⟩)) ∧
    (((∃ U₀ : ℝ³, ‖U₀‖ = 1 ∧ ∀ k : Fin n, ⟪unitEdgeTangent P k, U₀⟫ = 0) ∧
        IsNonOrthogonalDiscreteGeneralHelix P) ↔
      (Set.range (unitEdgeTangent P)).ncard = 2) := by
  have htfae := branch_overlap_tfae hn hP
  exact ⟨htfae.out 1 2, htfae.out 1 3, htfae.out 1 4, htfae.out 1 6⟩

/-- Projection of `branch_overlap_iff` onto $\phi_j = \pi$ and constant turning angle. -/
theorem branch_overlap_iff_all_torsionAngle_eq_pi_and_const_turningAngle {n : ℕ} (hn : 3 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P) :
    ((∃ U₀ : ℝ³, ‖U₀‖ = 1 ∧ ∀ k : Fin n, ⟪unitEdgeTangent P k, U₀⟫ = 0) ∧
        IsNonOrthogonalDiscreteGeneralHelix P) ↔
      ((∀ j : Fin (n - 2), torsionAngle P j = π) ∧
        ∀ i : Fin (n - 1), turningAngle P i = turningAngle P ⟨0, by omega⟩) :=
  (branch_overlap_tfae hn hP).out 1 2

/-- Projection of `branch_overlap_iff` onto non-orthogonal helicity with all torsion angles
equal to $\pi$. -/
theorem branch_overlap_iff_isNonOrthogonal_and_all_torsionAngle_eq_pi {n : ℕ} (hn : 3 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P) :
    ((∃ U₀ : ℝ³, ‖U₀‖ = 1 ∧ ∀ k : Fin n, ⟪unitEdgeTangent P k, U₀⟫ = 0) ∧
        IsNonOrthogonalDiscreteGeneralHelix P) ↔
      (IsNonOrthogonalDiscreteGeneralHelix P ∧
        ∀ j : Fin (n - 2), torsionAngle P j = π) :=
  (branch_overlap_tfae hn hP).out 1 3

/-- Projection of `branch_overlap_iff` onto alternating two-direction tangents. -/
theorem branch_overlap_iff_alternating_tangents {n : ℕ} (hn : 3 ≤ n) {P : Fin (n + 1) → ℝ³}
    (hP : IsFrenetPolygonalCurve P) :
    ((∃ U₀ : ℝ³, ‖U₀‖ = 1 ∧ ∀ k : Fin n, ⟪unitEdgeTangent P k, U₀⟫ = 0) ∧
        IsNonOrthogonalDiscreteGeneralHelix P) ↔
      (∀ k : Fin n, unitEdgeTangent P k =
        if Even k.1 then unitEdgeTangent P ⟨0, by omega⟩
        else unitEdgeTangent P ⟨1, by omega⟩) :=
  (branch_overlap_tfae hn hP).out 1 4

/-- Projection of `branch_overlap_iff` onto a two-element tangent set `{A, B}` with $A \neq B$. -/
theorem branch_overlap_iff_range_unitEdgeTangent_eq_pair {n : ℕ} (hn : 3 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P) :
    ((∃ U₀ : ℝ³, ‖U₀‖ = 1 ∧ ∀ k : Fin n, ⟪unitEdgeTangent P k, U₀⟫ = 0) ∧
        IsNonOrthogonalDiscreteGeneralHelix P) ↔
      (∃ A B : ℝ³, A ≠ B ∧ Set.range (unitEdgeTangent P) = {A, B}) :=
  (branch_overlap_tfae hn hP).out 1 5

/-- Projection of `branch_overlap_iff` onto tangent-set cardinality equal to $2$. -/
theorem branch_overlap_iff_ncard_range_unitEdgeTangent {n : ℕ} (hn : 3 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P) :
    ((∃ U₀ : ℝ³, ‖U₀‖ = 1 ∧ ∀ k : Fin n, ⟪unitEdgeTangent P k, U₀⟫ = 0) ∧
        IsNonOrthogonalDiscreteGeneralHelix P) ↔
      (Set.range (unitEdgeTangent P)).ncard = 2 :=
  (branch_overlap_tfae hn hP).out 1 6

/-- The overlap locus coincides exactly with the nonuniqueness locus of positive oriented helical
directions in the phase characterization. -/
theorem branch_overlap_iff_exists_two_positive_helicalDirections {n : ℕ} (hn : 3 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P) :
    ((∃ U₀ : ℝ³, ‖U₀‖ = 1 ∧ ∀ k : Fin n, ⟪unitEdgeTangent P k, U₀⟫ = 0) ∧
        IsNonOrthogonalDiscreteGeneralHelix P) ↔
      ∃ U₁ U₂ : ℝ³, U₁ ≠ U₂ ∧ ‖U₁‖ = 1 ∧ ‖U₂‖ = 1 ∧
        (∃ c₁ > 0, ∀ k : Fin n, ⟪unitEdgeTangent P k, U₁⟫ = c₁) ∧
        (∃ c₂ > 0, ∀ k : Fin n, ⟪unitEdgeTangent P k, U₂⟫ = c₂) :=
  (branch_overlap_tfae hn hP).out 1 7

/-- Every polygon on the overlap locus lies in an affine plane, admits a zero-phase
parametrization with $\alpha = \theta_0 / 2$ and $\psi_i = 0$, and admits a one-parameter family
of distinct positive oriented helical directions. -/
theorem branch_overlap_infinite_helicalDirections_and_planar {n : ℕ} (hn : 3 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P)
    (hover : (∃ U₀ : ℝ³, ‖U₀‖ = 1 ∧ ∀ k : Fin n, ⟪unitEdgeTangent P k, U₀⟫ = 0) ∧
      IsNonOrthogonalDiscreteGeneralHelix P) :
    (∃ A : AffineSubspace ℝ ℝ³,
        Module.finrank ℝ A.direction = 2 ∧ ∀ k : Fin (n + 1), P k ∈ A) ∧
      IsPhaseParametrization (turningAngle P) (torsionAngle P)
        (turningAngle P ⟨0, by omega⟩ / 2) (fun _ => 0) ∧
      ∃ f : ℝ → {U : ℝ³ // ‖U‖ = 1 ∧ ∃ c > 0, ∀ k : Fin n, ⟪unitEdgeTangent P k, U⟫ = c},
        Function.Injective f := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨hpi, htheta⟩ :=
    (branch_overlap_iff_all_torsionAngle_eq_pi_and_const_turningAngle hn hP).mp hover
  have hplanar : ∃ A : AffineSubspace ℝ ℝ³,
      Module.finrank ℝ A.direction = 2 ∧ ∀ k : Fin (n + 1), P k ∈ A :=
    (isDiscreteGeneralHelix_zero_iff_mem_affinePlane P).mp hover.1
  have hθ0 := turningAngle_mem_Ioo hP ⟨0, by omega⟩
  have hphase : IsPhaseParametrization (turningAngle P) (torsionAngle P)
      (turningAngle P ⟨0, by omega⟩ / 2) (fun _ => 0) := by
    refine ⟨⟨half_pos hθ0.1, div_lt_div_of_pos_right hθ0.2 two_pos⟩,
      fun _ => ⟨neg_lt_zero.mpr (div_pos Real.pi_pos two_pos), div_pos Real.pi_pos two_pos⟩,
      fun i => ?_, fun j => ?_⟩
    · rw [htheta i, Real.cos_zero, mul_one]
    · rw [hpi j, sub_zero, sub_zero]
  have hinf := helicalDirections_infinite_of_all_torsionAngle_eq_pi hn2 hP hpi hover.2
  exact ⟨hplanar, hphase, hinf⟩

end BranchOverlap

end Papers.arxiv_2609_00673
