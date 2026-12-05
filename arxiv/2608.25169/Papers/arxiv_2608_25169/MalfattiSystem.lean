module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazushi Ahara, "ChatGPT solved the dynamic
   construction problem of Malfatti circles", arXiv:2608.25169,
   https://arxiv.org/abs/2608.25169. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25169.MalfattiCircles
public import Papers.arxiv_2608_25169.MalfattiLike

/-!
# Nine-Module Malfatti Dynamical System and Local Asymptotic Stability

This module formalizes the simultaneous nine-module Line–Circle (LC) and Circle–Circle (CC)
discrete-time dynamical system for the Malfatti circles of an arbitrary nondegenerate planar
triangle `T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))` on the nine-dimensional state space
`EuclideanSpace ℝ (Fin 9)`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_25169.malfattiLCList`, `Papers.arxiv_2608_25169.malfattiCCList`,
  `Papers.arxiv_2608_25169.malfattiConfig`, `Papers.arxiv_2608_25169.malfattiUpdate`,
  `Papers.arxiv_2608_25169.malfattiRegularSet`:
  the six LC constraints, three CC constraints, canonical Malfatti configuration in `ℝ⁹`,
  simultaneous Markov update map `T_q`, open regular configuration domain, and exact bridge
  between `malfattiConfig` and `IsMalfattiCircles`.
* `Papers.arxiv_2608_25169.malfattiLCError`, `Papers.arxiv_2608_25169.malfattiCCError`,
  `Papers.arxiv_2608_25169.malfattiEnergyF`, `Papers.arxiv_2608_25169.malfattiEnergyEq`,
  `Papers.arxiv_2608_25169.malfattiGradF`:
  the nine indexed contact errors, unweighted and step-weighted squared-error functionals `F` and
  `E_q` (including the `1/40` and `1/80` formula at `q = 9/10`), global minimum characterization,
  smoothness, and gradient-descent representation `T_q(X) = X - (1 - q) ∇F(X) = X - ∇E_q(X)`.
* `Papers.arxiv_2608_25169.malfattiMatrixM`, `Papers.arxiv_2608_25169.malfattiHessianH`,
  `Papers.arxiv_2608_25169.malfattiLambdaMax`, `Papers.arxiv_2608_25169.posDef_malfattiMatrixM`,
  `Papers.arxiv_2608_25169.posDef_malfattiHessianH`:
  the `9 × 9` constraint Gram matrix `M`, the `q = 9/10` Hessian `H = (1/10) M`, strict positive
  definiteness at the Malfatti configuration, and exact Fréchet linearization `I - (1 - q) M`.
* `Papers.arxiv_2608_25169.inner_toEuclideanLin_malfattiMatrixM_le`,
  `Papers.arxiv_2608_25169.malfattiLambdaMax_le_four`,
  `Papers.arxiv_2608_25169.two_le_malfattiLambdaMax`:
  sharp Rayleigh bounds `2 ≤ λ_max(M) ≤ 4` and threshold bounds `0 ≤ 1 - 2 / λ_max(M) ≤ 1 / 2`.
* `Papers.arxiv_2608_25169.malfatti_hasLocalGeometricConvergence_nine_tenths`,
  `Papers.arxiv_2608_25169.malfatti_isLocallyAsymptoticallyStable_nine_tenths`:
  unconditional local geometric convergence and local asymptotic stability for `q = 9 / 10`.
* `Papers.arxiv_2608_25169.malfatti_hasLocalGeometricConvergence_of_gt_threshold`,
  `Papers.arxiv_2608_25169.malfatti_isLocallyAsymptoticallyStable_of_gt_threshold`,
  `Papers.arxiv_2608_25169.malfatti_not_isLocallyAsymptoticallyStable_of_lt_threshold`,
  `Papers.arxiv_2608_25169.malfatti_hasLocalGeometricConvergence_of_gt_half`,
  `Papers.arxiv_2608_25169.malfatti_isLocallyAsymptoticallyStable_of_gt_half`:
  exact triangle-dependent stability range `1 - 2 / λ_max(M) < q < 1` (with instability below the
  threshold) and uniform triangle-independent stability range `1 / 2 < q < 1`.

## Source correspondence

* Nine-module Markov process for Malfatti circles, state vector `X ∈ ℝ⁹`, and fixed-point property
  of `X_Mal`: Section 1.6 (`malfatti_2026.tex`, lines 185–217) of `arXiv:2608.25169`.
* Theorem 1 (`q = 0.9` local geometric convergence and asymptotic stability), gradient-descent
  energy `E_q`, Hessian `H`, positive definiteness via Jacobian nonsingularity, and operator-norm
  contraction: Section 2.1 (`malfatti_2026.tex`, lines 220–521) of `arXiv:2608.25169`.
* Theorem 2 (exact stability range `1 - 2 / λ_max(M) < q < 1` and uniform range `1 / 2 < q < 1`),
  Rayleigh upper bound `vᵀ M v ≤ 4 ‖v‖²`, and eigenvalue bound `λ_max(M) ≤ 4`:
  Section 2.2 (`malfatti_2026.tex`, lines 524–807) of `arXiv:2608.25169`.
-/

public section

noncomputable section

open EuclideanGeometry
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2608_25169

variable (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))

/-! ### 1. Nine-Module Malfatti Markov Process and Geometric Fixed-Point Characterization -/

/-- The affine side line spanned by vertices `0` and `2` of `T` coincides with `lineCA T`. -/
theorem affineSpan_points_zero_two_eq_lineCA :
    affineSpan ℝ ({T.points 0, T.points 2} : Set (EuclideanSpace ℝ (Fin 2))) = lineCA T := by
  rw [lineCA_def, Set.pair_comm]

/-- Six line-circle constraints of the Malfatti iteration on a planar triangle `T`, pairing
circle `0` with sides `AB` and `CA`, circle `1` with sides `AB` and `BC`, and circle `2` with
sides `BC` and `CA`. -/
def malfattiLCList : List (Fin 3 × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
  [(0, lineAB T), (0, lineCA T), (1, lineAB T), (1, lineBC T), (2, lineBC T), (2, lineCA T)]

lemma malfattiLCList_def :
    malfattiLCList T =
      [(0, lineAB T), (0, lineCA T), (1, lineAB T),
       (1, lineBC T), (2, lineBC T), (2, lineCA T)] := by rfl

/-- Three external circle-circle tangency constraints `(0, 1)`, `(1, 2)`, `(0, 2)` of the
three-circle Malfatti system. -/
def malfattiCCList : List (Fin 3 × Fin 3) :=
  [(0, 1), (1, 2), (0, 2)]

lemma malfattiCCList_def :
    malfattiCCList = ([(0, 1), (1, 2), (0, 2)] : List (Fin 3 × Fin 3)) := by rfl

/-- Canonical nine-dimensional Malfatti configuration vector `(P₁, r₁, P₂, r₂, P₃, r₃)` in
`EuclideanSpace ℝ (Fin 9)` associated with a planar triangle `T`. -/
def malfattiConfig : EuclideanSpace ℝ (Fin 9) :=
  mkCircleSystemState (N := 3) (malfattiCenter T) (malfattiRadius T)

lemma malfattiConfig_def :
    malfattiConfig T = mkCircleSystemState (N := 3) (malfattiCenter T) (malfattiRadius T) := by
  rfl

/-- Center projection of `malfattiConfig T` at index `i` recovers `malfattiCenter T i`. -/
@[simp]
theorem circleCenterProj_malfattiConfig (i : Fin 3) :
    circleCenterProj 3 i (malfattiConfig T) = malfattiCenter T i := by
  rw [malfattiConfig_def]
  exact circleCenterProj_mkCircleSystemState (malfattiCenter T) (malfattiRadius T) i

/-- Radius projection of `malfattiConfig T` at index `i` recovers `malfattiRadius T i`. -/
@[simp]
theorem circleRadiusProj_malfattiConfig (i : Fin 3) :
    circleRadiusProj 3 i (malfattiConfig T) = malfattiRadius T i := by
  rw [malfattiConfig_def]
  exact circleRadiusProj_mkCircleSystemState (malfattiCenter T) (malfattiRadius T) i

/-- Simultaneous nine-module Malfatti Markov update map `T_q : ℝ⁹ → ℝ⁹` with contraction
parameter `q`. -/
def malfattiUpdate (q : ℝ) :
    EuclideanSpace ℝ (Fin 9) → EuclideanSpace ℝ (Fin 9) :=
  lcccUpdate (malfattiLCList T) malfattiCCList q

lemma malfattiUpdate_def (q : ℝ) :
    malfattiUpdate T q = lcccUpdate (malfattiLCList T) malfattiCCList q := by rfl

@[simp]
lemma malfattiUpdate_apply_eq (q : ℝ) (X : EuclideanSpace ℝ (Fin 9)) :
    lcccUpdate (malfattiLCList T) malfattiCCList q X = malfattiUpdate T q X := by rfl

/-- Open regular configuration set in `EuclideanSpace ℝ (Fin 9)` where each circle center avoids
its two constrained side lines of `T` and all three circle centers are pairwise distinct. -/
def malfattiRegularSet : Set (EuclideanSpace ℝ (Fin 9)) :=
  lcccRegularSet (malfattiLCList T) malfattiCCList

lemma malfattiRegularSet_def :
    malfattiRegularSet T = lcccRegularSet (malfattiLCList T) malfattiCCList := by rfl

/-- Indexed signed line-circle contact errors `l₀, …, l₅` of the Malfatti system on `ℝ⁹`. -/
def malfattiLCError (k : Fin 6) (X : EuclideanSpace ℝ (Fin 9)) : ℝ :=
  match k with
  | 0 => sysLCError (N := 3) (0, lineAB T) X
  | 1 => sysLCError (N := 3) (0, lineCA T) X
  | 2 => sysLCError (N := 3) (1, lineAB T) X
  | 3 => sysLCError (N := 3) (1, lineBC T) X
  | 4 => sysLCError (N := 3) (2, lineBC T) X
  | 5 => sysLCError (N := 3) (2, lineCA T) X

lemma malfattiLCError_def (k : Fin 6) (X : EuclideanSpace ℝ (Fin 9)) :
    malfattiLCError T k X =
      match k with
      | 0 => sysLCError (N := 3) (0, lineAB T) X
      | 1 => sysLCError (N := 3) (0, lineCA T) X
      | 2 => sysLCError (N := 3) (1, lineAB T) X
      | 3 => sysLCError (N := 3) (1, lineBC T) X
      | 4 => sysLCError (N := 3) (2, lineBC T) X
      | 5 => sysLCError (N := 3) (2, lineCA T) X := by rfl

@[simp] lemma malfattiLCError_zero (X : EuclideanSpace ℝ (Fin 9)) :
    malfattiLCError T 0 X = sysLCError (N := 3) (0, lineAB T) X := by rfl
@[simp] lemma malfattiLCError_one (X : EuclideanSpace ℝ (Fin 9)) :
    malfattiLCError T 1 X = sysLCError (N := 3) (0, lineCA T) X := by rfl
@[simp] lemma malfattiLCError_two (X : EuclideanSpace ℝ (Fin 9)) :
    malfattiLCError T 2 X = sysLCError (N := 3) (1, lineAB T) X := by rfl
@[simp] lemma malfattiLCError_three (X : EuclideanSpace ℝ (Fin 9)) :
    malfattiLCError T 3 X = sysLCError (N := 3) (1, lineBC T) X := by rfl
@[simp] lemma malfattiLCError_four (X : EuclideanSpace ℝ (Fin 9)) :
    malfattiLCError T 4 X = sysLCError (N := 3) (2, lineBC T) X := by rfl
@[simp] lemma malfattiLCError_five (X : EuclideanSpace ℝ (Fin 9)) :
    malfattiLCError T 5 X = sysLCError (N := 3) (2, lineCA T) X := by rfl

/-- Indexed signed circle-circle contact errors `c₀₁, c₁₂, c₀₂` of the three-circle Malfatti
system on `ℝ⁹`. -/
def malfattiCCError (m : Fin 3) (X : EuclideanSpace ℝ (Fin 9)) : ℝ :=
  match m with
  | 0 => sysCCError (N := 3) (0, 1) X
  | 1 => sysCCError (N := 3) (1, 2) X
  | 2 => sysCCError (N := 3) (0, 2) X

lemma malfattiCCError_def (m : Fin 3) (X : EuclideanSpace ℝ (Fin 9)) :
    malfattiCCError m X =
      match m with
      | 0 => sysCCError (N := 3) (0, 1) X
      | 1 => sysCCError (N := 3) (1, 2) X
      | 2 => sysCCError (N := 3) (0, 2) X := by rfl

@[simp] lemma malfattiCCError_zero (X : EuclideanSpace ℝ (Fin 9)) :
    malfattiCCError 0 X = sysCCError (N := 3) (0, 1) X := by rfl
@[simp] lemma malfattiCCError_one (X : EuclideanSpace ℝ (Fin 9)) :
    malfattiCCError 1 X = sysCCError (N := 3) (1, 2) X := by rfl
@[simp] lemma malfattiCCError_two (X : EuclideanSpace ℝ (Fin 9)) :
    malfattiCCError 2 X = sysCCError (N := 3) (0, 2) X := by rfl

/-- Every affine side line appearing in `malfattiLCList T` is nonempty. -/
theorem malfattiLCList_nonempty :
    ∀ e ∈ malfattiLCList T, (e.2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
  rw [malfattiLCList_def]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨lineAB_nonempty T, lineCA_nonempty T, lineAB_nonempty T,
    lineBC_nonempty T, lineBC_nonempty T, lineCA_nonempty T⟩

/-- The regular configuration domain `malfattiRegularSet T` is open in
`EuclideanSpace ℝ (Fin 9)`. -/
theorem isOpen_malfattiRegularSet : IsOpen (malfattiRegularSet T) := by
  rw [malfattiRegularSet_def]
  exact isOpen_lcccRegularSet (malfattiLCList T) malfattiCCList

private lemma points_zero_mem_lineAB : T.points 0 ∈ lineAB T := by
  rw [lineAB_def]; exact mem_affineSpan ℝ (by simp)
private lemma points_one_mem_lineAB : T.points 1 ∈ lineAB T := by
  rw [lineAB_def]; exact mem_affineSpan ℝ (by simp)
private lemma points_one_mem_lineBC : T.points 1 ∈ lineBC T := by
  rw [lineBC_def]; exact mem_affineSpan ℝ (by simp)
private lemma points_two_mem_lineBC : T.points 2 ∈ lineBC T := by
  rw [lineBC_def]; exact mem_affineSpan ℝ (by simp)
private lemma points_zero_mem_lineCA : T.points 0 ∈ lineCA T := by
  rw [lineCA_def]; exact mem_affineSpan ℝ (by simp)
private lemma points_two_mem_lineCA : T.points 2 ∈ lineCA T := by
  rw [lineCA_def]; exact mem_affineSpan ℝ (by simp)

private lemma dist_normal_notMem_of_inner_eq
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {P q u : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hq : q ∈ L) (hu_norm : ‖u‖ = 1) (hu_orth : u ∈ L.directionᗮ)
    (hdim : Module.finrank ℝ L.direction = 1) (hinner : ⟪u, P - q⟫ = r) (hr : 0 < r) :
    linePointDist L P = r ∧ lineUnitNormal L P = u ∧ P ∉ L := by
  have hpos : 0 < ⟪u, P - q⟫ := hinner ▸ hr
  have hd : linePointDist L P = r :=
    (linePointDist_eq_inner_of_pos hq hu_norm hu_orth hdim hpos).trans hinner
  have hn : lineUnitNormal L P = u :=
    lineUnitNormal_eq_of_inner_pos hq hu_norm hu_orth hdim hpos
  have hnot : P ∉ L := (linePointDist_pos_iff ⟨q, hq⟩).mp (hd ▸ hr)
  exact ⟨hd, hn, hnot⟩

private lemma zero_AB_data :
    linePointDist (lineAB T) (malfattiCenter T 0) = malfattiRadius T 0 ∧
      lineUnitNormal (lineAB T) (malfattiCenter T 0) = inwardNormalAB T ∧
      malfattiCenter T 0 ∉ lineAB T :=
  dist_normal_notMem_of_inner_eq (points_zero_mem_lineAB T) (norm_inwardNormalAB T)
    (inwardNormalAB_mem_direction_orthogonal T) (finrank_direction_lineAB T)
    (inner_inwardNormalAB_malfattiCenter_zero T) (malfattiRadius_pos T 0)

private lemma zero_CA_data :
    linePointDist (lineCA T) (malfattiCenter T 0) = malfattiRadius T 0 ∧
      lineUnitNormal (lineCA T) (malfattiCenter T 0) = inwardNormalCA T ∧
      malfattiCenter T 0 ∉ lineCA T :=
  dist_normal_notMem_of_inner_eq (points_zero_mem_lineCA T) (norm_inwardNormalCA T)
    (inwardNormalCA_mem_direction_orthogonal T) (finrank_direction_lineCA T)
    (inner_inwardNormalCA_malfattiCenter_zero T) (malfattiRadius_pos T 0)

private lemma one_AB_data :
    linePointDist (lineAB T) (malfattiCenter T 1) = malfattiRadius T 1 ∧
      lineUnitNormal (lineAB T) (malfattiCenter T 1) = inwardNormalAB T ∧
      malfattiCenter T 1 ∉ lineAB T :=
  dist_normal_notMem_of_inner_eq (points_one_mem_lineAB T) (norm_inwardNormalAB T)
    (inwardNormalAB_mem_direction_orthogonal T) (finrank_direction_lineAB T)
    (inner_inwardNormalAB_malfattiCenter_one T) (malfattiRadius_pos T 1)

private lemma one_BC_data :
    linePointDist (lineBC T) (malfattiCenter T 1) = malfattiRadius T 1 ∧
      lineUnitNormal (lineBC T) (malfattiCenter T 1) = inwardNormalBC T ∧
      malfattiCenter T 1 ∉ lineBC T :=
  dist_normal_notMem_of_inner_eq (points_one_mem_lineBC T) (norm_inwardNormalBC T)
    (inwardNormalBC_mem_direction_orthogonal T) (finrank_direction_lineBC T)
    (inner_inwardNormalBC_malfattiCenter_one T) (malfattiRadius_pos T 1)

private lemma two_BC_data :
    linePointDist (lineBC T) (malfattiCenter T 2) = malfattiRadius T 2 ∧
      lineUnitNormal (lineBC T) (malfattiCenter T 2) = inwardNormalBC T ∧
      malfattiCenter T 2 ∉ lineBC T :=
  dist_normal_notMem_of_inner_eq (points_two_mem_lineBC T) (norm_inwardNormalBC T)
    (inwardNormalBC_mem_direction_orthogonal T) (finrank_direction_lineBC T)
    (inner_inwardNormalBC_malfattiCenter_two T) (malfattiRadius_pos T 2)

private lemma two_CA_data :
    linePointDist (lineCA T) (malfattiCenter T 2) = malfattiRadius T 2 ∧
      lineUnitNormal (lineCA T) (malfattiCenter T 2) = inwardNormalCA T ∧
      malfattiCenter T 2 ∉ lineCA T :=
  dist_normal_notMem_of_inner_eq (points_two_mem_lineCA T) (norm_inwardNormalCA T)
    (inwardNormalCA_mem_direction_orthogonal T) (finrank_direction_lineCA T)
    (inner_inwardNormalCA_malfattiCenter_two T) (malfattiRadius_pos T 2)

/-- Distance from `malfattiCenter T 0` to side `AB` equals `malfattiRadius T 0`. -/
@[simp] theorem linePointDist_lineAB_malfattiCenter_zero :
    linePointDist (lineAB T) (malfattiCenter T 0) = malfattiRadius T 0 := (zero_AB_data T).1

/-- Unit normal from side `AB` toward `malfattiCenter T 0` equals `inwardNormalAB T`. -/
@[simp] theorem lineUnitNormal_lineAB_malfattiCenter_zero :
    lineUnitNormal (lineAB T) (malfattiCenter T 0) = inwardNormalAB T := (zero_AB_data T).2.1

/-- Distance from `malfattiCenter T 0` to side `CA` equals `malfattiRadius T 0`. -/
@[simp] theorem linePointDist_lineCA_malfattiCenter_zero :
    linePointDist (lineCA T) (malfattiCenter T 0) = malfattiRadius T 0 := (zero_CA_data T).1

/-- Unit normal from side `CA` toward `malfattiCenter T 0` equals `inwardNormalCA T`. -/
@[simp] theorem lineUnitNormal_lineCA_malfattiCenter_zero :
    lineUnitNormal (lineCA T) (malfattiCenter T 0) = inwardNormalCA T := (zero_CA_data T).2.1

/-- Distance from `malfattiCenter T 1` to side `AB` equals `malfattiRadius T 1`. -/
@[simp] theorem linePointDist_lineAB_malfattiCenter_one :
    linePointDist (lineAB T) (malfattiCenter T 1) = malfattiRadius T 1 := (one_AB_data T).1

/-- Unit normal from side `AB` toward `malfattiCenter T 1` equals `inwardNormalAB T`. -/
@[simp] theorem lineUnitNormal_lineAB_malfattiCenter_one :
    lineUnitNormal (lineAB T) (malfattiCenter T 1) = inwardNormalAB T := (one_AB_data T).2.1

/-- Distance from `malfattiCenter T 1` to side `BC` equals `malfattiRadius T 1`. -/
@[simp] theorem linePointDist_lineBC_malfattiCenter_one :
    linePointDist (lineBC T) (malfattiCenter T 1) = malfattiRadius T 1 := (one_BC_data T).1

/-- Unit normal from side `BC` toward `malfattiCenter T 1` equals `inwardNormalBC T`. -/
@[simp] theorem lineUnitNormal_lineBC_malfattiCenter_one :
    lineUnitNormal (lineBC T) (malfattiCenter T 1) = inwardNormalBC T := (one_BC_data T).2.1

/-- Distance from `malfattiCenter T 2` to side `BC` equals `malfattiRadius T 2`. -/
@[simp] theorem linePointDist_lineBC_malfattiCenter_two :
    linePointDist (lineBC T) (malfattiCenter T 2) = malfattiRadius T 2 := (two_BC_data T).1

/-- Unit normal from side `BC` toward `malfattiCenter T 2` equals `inwardNormalBC T`. -/
@[simp] theorem lineUnitNormal_lineBC_malfattiCenter_two :
    lineUnitNormal (lineBC T) (malfattiCenter T 2) = inwardNormalBC T := (two_BC_data T).2.1

/-- Distance from `malfattiCenter T 2` to side `CA` equals `malfattiRadius T 2`. -/
@[simp] theorem linePointDist_lineCA_malfattiCenter_two :
    linePointDist (lineCA T) (malfattiCenter T 2) = malfattiRadius T 2 := (two_CA_data T).1

/-- Unit normal from side `CA` toward `malfattiCenter T 2` equals `inwardNormalCA T`. -/
@[simp] theorem lineUnitNormal_lineCA_malfattiCenter_two :
    lineUnitNormal (lineCA T) (malfattiCenter T 2) = inwardNormalCA T := (two_CA_data T).2.1

/-- The canonical Malfatti configuration lies in the open regular set `malfattiRegularSet T`. -/
theorem malfattiConfig_mem_malfattiRegularSet : malfattiConfig T ∈ malfattiRegularSet T := by
  rw [malfattiRegularSet_def, mem_lcccRegularSet_iff, malfattiLCList_def, malfattiCCList_def]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    circleCenterProj_malfattiConfig]
  exact ⟨⟨(zero_AB_data T).2.2, (zero_CA_data T).2.2, (one_AB_data T).2.2,
    (one_BC_data T).2.2, (two_BC_data T).2.2, (two_CA_data T).2.2⟩,
    malfattiCenter_ne T (by decide), malfattiCenter_ne T (by decide),
    malfattiCenter_ne T (by decide)⟩

/-- Every line-circle contact error in `malfattiLCList T` vanishes at `malfattiConfig T`. -/
theorem sysLCError_malfattiConfig_eq_zero :
    ∀ e ∈ malfattiLCList T, sysLCError e (malfattiConfig T) = 0 := by
  rw [malfattiLCList_def]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    sysLCError_def, lcContactError_def, circleCenterProj_malfattiConfig,
    circleRadiusProj_malfattiConfig, linePointDist_lineAB_malfattiCenter_zero,
    linePointDist_lineCA_malfattiCenter_zero, linePointDist_lineAB_malfattiCenter_one,
    linePointDist_lineBC_malfattiCenter_one, linePointDist_lineBC_malfattiCenter_two,
    linePointDist_lineCA_malfattiCenter_two, sub_self, and_self]

/-- Every indexed line-circle contact error `malfattiLCError T k` vanishes at `malfattiConfig T`. -/
@[simp]
theorem malfattiLCError_malfattiConfig (k : Fin 6) :
    malfattiLCError T k (malfattiConfig T) = 0 := by
  have h := sysLCError_malfattiConfig_eq_zero T
  rw [malfattiLCList_def] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  fin_cases k <;> assumption

/-- Every circle-circle contact error in `malfattiCCList` vanishes at `malfattiConfig T`. -/
theorem sysCCError_malfattiConfig_eq_zero :
    ∀ e ∈ malfattiCCList, sysCCError e (malfattiConfig T) = 0 := by
  rw [malfattiCCList_def]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    sysCCError_def, ccContactError_def, circleCenterProj_malfattiConfig,
    circleRadiusProj_malfattiConfig]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [norm_malfattiCenter_sub_eq T (by decide)]
    ring

/-- Every indexed circle-circle contact error `malfattiCCError m` vanishes at `malfattiConfig T`. -/
@[simp]
theorem malfattiCCError_malfattiConfig (m : Fin 3) :
    malfattiCCError m (malfattiConfig T) = 0 := by
  have h := sysCCError_malfattiConfig_eq_zero T
  rw [malfattiCCList_def] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  rcases h with ⟨h0, h1, h2⟩
  fin_cases m <;> assumption

/-- The canonical Malfatti configuration `malfattiConfig T` is a fixed point of `malfattiUpdate T q`
for every parameter `q : ℝ`. -/
theorem malfattiUpdate_isFixedPt_malfattiConfig (q : ℝ) :
    Function.IsFixedPt (malfattiUpdate T q) (malfattiConfig T) := by
  rw [malfattiUpdate_def]
  exact lcccUpdate_isFixedPt_of_zero_error
    (sysLCError_malfattiConfig_eq_zero T) (sysCCError_malfattiConfig_eq_zero T) q

/-- Applying `malfattiUpdate T q` to `malfattiConfig T` returns `malfattiConfig T`. -/
@[simp]
theorem malfattiUpdate_malfattiConfig (q : ℝ) :
    malfattiUpdate T q (malfattiConfig T) = malfattiConfig T :=
  (malfattiUpdate_isFixedPt_malfattiConfig T q).eq

/-- The three circles extracted from `malfattiConfig T` satisfy `IsMalfattiCircles T`. -/
theorem isMalfattiCircles_malfattiConfig :
    IsMalfattiCircles T
      (EuclideanGeometry.Sphere.mk (circleCenterProj 3 0 (malfattiConfig T))
        (circleRadiusProj 3 0 (malfattiConfig T)))
      (EuclideanGeometry.Sphere.mk (circleCenterProj 3 1 (malfattiConfig T))
        (circleRadiusProj 3 1 (malfattiConfig T)))
      (EuclideanGeometry.Sphere.mk (circleCenterProj 3 2 (malfattiConfig T))
        (circleRadiusProj 3 2 (malfattiConfig T))) := by
  simp only [circleCenterProj_malfattiConfig, circleRadiusProj_malfattiConfig,
    ← malfattiSphere_def]
  exact isMalfattiCircles_malfattiSphere T

/-- Any state `X : EuclideanSpace ℝ (Fin 9)` whose three associated circles satisfy
`IsMalfattiCircles T` coincides with `malfattiConfig T`. -/
theorem eq_malfattiConfig_of_isMalfattiCircles {X : EuclideanSpace ℝ (Fin 9)}
    (h : IsMalfattiCircles T
      (EuclideanGeometry.Sphere.mk (circleCenterProj 3 0 X) (circleRadiusProj 3 0 X))
      (EuclideanGeometry.Sphere.mk (circleCenterProj 3 1 X) (circleRadiusProj 3 1 X))
      (EuclideanGeometry.Sphere.mk (circleCenterProj 3 2 X) (circleRadiusProj 3 2 X))) :
    X = malfattiConfig T := by
  obtain ⟨h0, h1, h2⟩ := eq_malfattiSphere_of_isMalfattiCircles T h
  rw [malfattiSphere_def] at h0 h1 h2
  rw [circleSystem_ext_iff (N := 3)]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [circleCenterProj_malfattiConfig]
    fin_cases i <;> [exact congrArg EuclideanGeometry.Sphere.center h0;
      exact congrArg EuclideanGeometry.Sphere.center h1;
      exact congrArg EuclideanGeometry.Sphere.center h2]
  · rw [circleRadiusProj_malfattiConfig]
    fin_cases i <;> [exact congrArg EuclideanGeometry.Sphere.radius h0;
      exact congrArg EuclideanGeometry.Sphere.radius h1;
      exact congrArg EuclideanGeometry.Sphere.radius h2]

/-- A nine-dimensional circle-system state `X` realizes `IsMalfattiCircles T` if and only if
`X = malfattiConfig T`. -/
theorem isMalfattiCircles_iff_eq_malfattiConfig (X : EuclideanSpace ℝ (Fin 9)) :
    IsMalfattiCircles T
      (EuclideanGeometry.Sphere.mk (circleCenterProj 3 0 X) (circleRadiusProj 3 0 X))
      (EuclideanGeometry.Sphere.mk (circleCenterProj 3 1 X) (circleRadiusProj 3 1 X))
      (EuclideanGeometry.Sphere.mk (circleCenterProj 3 2 X) (circleRadiusProj 3 2 X)) ↔
      X = malfattiConfig T :=
  ⟨eq_malfattiConfig_of_isMalfattiCircles T, fun h ↦ h ▸ isMalfattiCircles_malfattiConfig T⟩

/-! ### 2. Contact-Error Energy Functionals, Gradient Descent, and Positive Definiteness -/

/-- Unweighted squared contact-error functional `F : ℝ⁹ → ℝ` of the Malfatti system,
equal to `(1/4) ∑ l_k(X)² + (1/8) ∑ c_{ij}(X)²`. -/
def malfattiEnergyF : EuclideanSpace ℝ (Fin 9) → ℝ :=
  lcccEnergyF (malfattiLCList T) malfattiCCList

lemma malfattiEnergyF_def :
    malfattiEnergyF T = lcccEnergyF (malfattiLCList T) malfattiCCList := by rfl

/-- Step-weighted squared contact-error functional `E_q(X) = (1 - q) F(X)` of the Malfatti
system. -/
def malfattiEnergyEq (q : ℝ) : EuclideanSpace ℝ (Fin 9) → ℝ :=
  lcccEnergyEq (malfattiLCList T) malfattiCCList q

lemma malfattiEnergyEq_def (q : ℝ) :
    malfattiEnergyEq T q = lcccEnergyEq (malfattiLCList T) malfattiCCList q := by rfl

/-- Explicit state-space gradient vector field `∇F` of `malfattiEnergyF T` on `ℝ⁹`. -/
def malfattiGradF : EuclideanSpace ℝ (Fin 9) → EuclideanSpace ℝ (Fin 9) :=
  lcccGradF (malfattiLCList T) malfattiCCList

lemma malfattiGradF_def :
    malfattiGradF T = lcccGradF (malfattiLCList T) malfattiCCList := by rfl

private lemma malfattiLCList_sum_sq_eq (X : EuclideanSpace ℝ (Fin 9)) :
    ((malfattiLCList T).map (fun e ↦ sysLCError e X ^ 2)).sum =
      ∑ k : Fin 6, malfattiLCError T k X ^ 2 := by
  rw [malfattiLCList_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.sum_univ_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  change sysLCError (N := 3) (0, lineAB T) X ^ 2 + (sysLCError (N := 3) (0, lineCA T) X ^ 2 +
      (sysLCError (N := 3) (1, lineAB T) X ^ 2 + (sysLCError (N := 3) (1, lineBC T) X ^ 2 +
      (sysLCError (N := 3) (2, lineBC T) X ^ 2 + (sysLCError (N := 3) (2, lineCA T) X ^ 2 + 0))))) =
    malfattiLCError T 0 X ^ 2 + (malfattiLCError T 1 X ^ 2 + (malfattiLCError T 2 X ^ 2 +
      (malfattiLCError T 3 X ^ 2 + (malfattiLCError T 4 X ^ 2 + (malfattiLCError T 5 X ^ 2 + 0)))))
  simp only [malfattiLCError_zero, malfattiLCError_one, malfattiLCError_two,
    malfattiLCError_three, malfattiLCError_four, malfattiLCError_five]

private lemma malfattiCCList_sum_sq_eq (X : EuclideanSpace ℝ (Fin 9)) :
    (malfattiCCList.map (fun e ↦ sysCCError e X ^ 2)).sum =
      ∑ m : Fin 3, malfattiCCError m X ^ 2 := by
  rw [malfattiCCList_def, Fin.sum_univ_three]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    malfattiCCError_zero, malfattiCCError_one, malfattiCCError_two]
  ring

private lemma forall_malfattiLCList_iff (X : EuclideanSpace ℝ (Fin 9)) :
    (∀ e ∈ malfattiLCList T, sysLCError e X = 0) ↔ ∀ k : Fin 6, malfattiLCError T k X = 0 := by
  rw [malfattiLCList_def]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨fun ⟨h0, h1, h2, h3, h4, h5⟩ k ↦ ?_, fun h ↦
    ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩⟩
  fin_cases k <;> assumption

private lemma forall_malfattiCCList_iff (X : EuclideanSpace ℝ (Fin 9)) :
    (∀ e ∈ malfattiCCList, sysCCError e X = 0) ↔ ∀ m : Fin 3, malfattiCCError m X = 0 := by
  rw [malfattiCCList_def]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨fun ⟨h0, h1, h2⟩ m ↦ ?_, fun h ↦ ⟨h 0, h 1, h 2⟩⟩
  fin_cases m <;> assumption

/-- Explicit indexed sum formula for the unweighted Malfatti energy functional `F`. -/
theorem malfattiEnergyF_eq_sum (X : EuclideanSpace ℝ (Fin 9)) :
    malfattiEnergyF T X =
      (1 / 4 : ℝ) * ∑ k : Fin 6, malfattiLCError T k X ^ 2 +
      (1 / 8 : ℝ) * ∑ m : Fin 3, malfattiCCError m X ^ 2 := by
  rw [malfattiEnergyF_def, lcccEnergyF_def, malfattiLCList_sum_sq_eq, malfattiCCList_sum_sq_eq]

/-- Explicit indexed sum formula for the step-weighted Malfatti energy functional at `q = 9 / 10`,
with weights `1 / 40` on the six LC squared errors and `1 / 80` on the three CC squared errors. -/
theorem malfattiEnergyEq_nine_tenths_eq (X : EuclideanSpace ℝ (Fin 9)) :
    malfattiEnergyEq T (9 / 10) X =
      (1 / 40 : ℝ) * ∑ k : Fin 6, malfattiLCError T k X ^ 2 +
      (1 / 80 : ℝ) * ∑ m : Fin 3, malfattiCCError m X ^ 2 := by
  rw [malfattiEnergyEq_def, lcccEnergyEq_def, ← malfattiEnergyF_def, malfattiEnergyF_eq_sum]
  ring

/-- The unweighted Malfatti energy functional `malfattiEnergyF T` is nonnegative everywhere. -/
theorem malfattiEnergyF_nonneg (X : EuclideanSpace ℝ (Fin 9)) :
    0 ≤ malfattiEnergyF T X := by
  rw [malfattiEnergyF_def]
  exact lcccEnergyF_nonneg (malfattiLCList T) malfattiCCList X

/-- For `q ≤ 1`, the step-weighted Malfatti energy functional `malfattiEnergyEq T q` is nonnegative
everywhere. -/
theorem malfattiEnergyEq_nonneg {q : ℝ} (hq : q ≤ 1) (X : EuclideanSpace ℝ (Fin 9)) :
    0 ≤ malfattiEnergyEq T q X := by
  rw [malfattiEnergyEq_def]
  exact lcccEnergyEq_nonneg (malfattiLCList T) malfattiCCList hq X

/-- The `q = 9 / 10` Malfatti energy functional is nonnegative everywhere on `ℝ⁹`. -/
theorem malfattiEnergyEq_nine_tenths_nonneg (X : EuclideanSpace ℝ (Fin 9)) :
    0 ≤ malfattiEnergyEq T (9 / 10) X :=
  malfattiEnergyEq_nonneg T (by norm_num) X

/-- `malfattiEnergyF T X = 0` if and only if all six LC contact errors and all three CC contact
errors vanish at `X`. -/
theorem malfattiEnergyF_eq_zero_iff (X : EuclideanSpace ℝ (Fin 9)) :
    malfattiEnergyF T X = 0 ↔
      (∀ k : Fin 6, malfattiLCError T k X = 0) ∧
      (∀ m : Fin 3, malfattiCCError m X = 0) := by
  rw [malfattiEnergyF_def, lcccEnergyF_eq_zero_iff, forall_malfattiLCList_iff,
    forall_malfattiCCList_iff]

/-- For `q ≠ 1`, `malfattiEnergyEq T q X = 0` if and only if all six LC contact errors and all
three CC contact errors vanish at `X`. -/
theorem malfattiEnergyEq_eq_zero_iff {q : ℝ} (hq : q ≠ 1) (X : EuclideanSpace ℝ (Fin 9)) :
    malfattiEnergyEq T q X = 0 ↔
      (∀ k : Fin 6, malfattiLCError T k X = 0) ∧
      (∀ m : Fin 3, malfattiCCError m X = 0) := by
  rw [malfattiEnergyEq_def, lcccEnergyEq_def, mul_eq_zero,
    or_iff_right (sub_ne_zero.mpr hq.symm), ← malfattiEnergyF_def, malfattiEnergyF_eq_zero_iff]

/-- At `q = 9 / 10`, `malfattiEnergyEq T (9 / 10) X = 0` if and only if all six LC contact errors
and all three CC contact errors vanish simultaneously at `X`. -/
theorem malfattiEnergyEq_nine_tenths_eq_zero_iff (X : EuclideanSpace ℝ (Fin 9)) :
    malfattiEnergyEq T (9 / 10) X = 0 ↔
      (∀ k : Fin 6, malfattiLCError T k X = 0) ∧
      (∀ m : Fin 3, malfattiCCError m X = 0) :=
  malfattiEnergyEq_eq_zero_iff T (by norm_num) X

/-- `malfattiEnergyF T` vanishes at the canonical Malfatti configuration `malfattiConfig T`. -/
@[simp]
theorem malfattiEnergyF_malfattiConfig : malfattiEnergyF T (malfattiConfig T) = 0 :=
  (malfattiEnergyF_eq_zero_iff T (malfattiConfig T)).mpr
    ⟨malfattiLCError_malfattiConfig T, malfattiCCError_malfattiConfig T⟩

/-- `malfattiEnergyEq T q` vanishes at the canonical Malfatti configuration for every `q : ℝ`. -/
@[simp]
theorem malfattiEnergyEq_malfattiConfig (q : ℝ) : malfattiEnergyEq T q (malfattiConfig T) = 0 := by
  rw [malfattiEnergyEq_def, lcccEnergyEq_def, ← malfattiEnergyF_def,
    malfattiEnergyF_malfattiConfig, mul_zero]

/-- The canonical Malfatti configuration `malfattiConfig T` is a global minimizer of
`malfattiEnergyF T` on `EuclideanSpace ℝ (Fin 9)`. -/
theorem isMinOn_malfattiEnergyF_univ :
    IsMinOn (malfattiEnergyF T) Set.univ (malfattiConfig T) := by
  intro X _
  rw [malfattiEnergyF_malfattiConfig]
  exact malfattiEnergyF_nonneg T X

/-- For `q ≤ 1`, the canonical Malfatti configuration `malfattiConfig T` is a global minimizer of
`malfattiEnergyEq T q` on `EuclideanSpace ℝ (Fin 9)`. -/
theorem isMinOn_malfattiEnergyEq_univ {q : ℝ} (hq : q ≤ 1) :
    IsMinOn (malfattiEnergyEq T q) Set.univ (malfattiConfig T) := by
  intro X _
  rw [malfattiEnergyEq_malfattiConfig]
  exact malfattiEnergyEq_nonneg T hq X

/-- The Malfatti update map `malfattiUpdate T q` is smooth (`C^∞`) on `malfattiRegularSet T`. -/
theorem contDiffOn_malfattiUpdate (q : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (malfattiUpdate T q) (malfattiRegularSet T) := by
  rw [malfattiUpdate_def, malfattiRegularSet_def]
  exact contDiffOn_lcccUpdate (malfattiLCList T) malfattiCCList (malfattiLCList_nonempty T) q

/-- On `malfattiRegularSet T`, `malfattiEnergyF T` has Euclidean gradient `malfattiGradF T X`. -/
theorem hasGradientAt_malfattiEnergyF {X : EuclideanSpace ℝ (Fin 9)}
    (hX : X ∈ malfattiRegularSet T) :
    HasGradientAt (malfattiEnergyF T) (malfattiGradF T X) X := by
  rw [malfattiEnergyF_def, malfattiGradF_def]
  exact hasGradientAt_lcccEnergyF (malfattiLCList_nonempty T) hX

/-- On `malfattiRegularSet T`, `gradient (malfattiEnergyF T) X` equals `malfattiGradF T X`. -/
theorem gradient_malfattiEnergyF {X : EuclideanSpace ℝ (Fin 9)}
    (hX : X ∈ malfattiRegularSet T) :
    gradient (malfattiEnergyF T) X = malfattiGradF T X :=
  (hasGradientAt_malfattiEnergyF T hX).gradient

/-- On `malfattiRegularSet T`, `malfattiEnergyEq T q` has Euclidean gradient
`(1 - q) • malfattiGradF T X`. -/
theorem hasGradientAt_malfattiEnergyEq (q : ℝ) {X : EuclideanSpace ℝ (Fin 9)}
    (hX : X ∈ malfattiRegularSet T) :
    HasGradientAt (malfattiEnergyEq T q) ((1 - q) • malfattiGradF T X) X := by
  rw [malfattiEnergyEq_def, malfattiGradF_def]
  exact hasGradientAt_lcccEnergyEq (malfattiLCList_nonempty T) q hX

/-- Algebraic gradient-descent form `T_q(X) = X - (1 - q) • malfattiGradF T X` holding for every
state `X : EuclideanSpace ℝ (Fin 9)`. -/
theorem malfattiUpdate_eq_sub_smul_malfattiGradF (q : ℝ) (X : EuclideanSpace ℝ (Fin 9)) :
    malfattiUpdate T q X = X - (1 - q) • malfattiGradF T X := by
  rw [malfattiUpdate_def, malfattiGradF_def]
  exact lcccUpdate_eq_sub_smul_lcccGradF (malfattiLCList T) malfattiCCList q X

/-- Gradient-descent representation of `malfattiUpdate T q` with step size `1 - q` for the
unweighted contact-error functional `malfattiEnergyF T` on `malfattiRegularSet T`. -/
theorem malfattiUpdate_eq_sub_smul_gradient (q : ℝ) {X : EuclideanSpace ℝ (Fin 9)}
    (hX : X ∈ malfattiRegularSet T) :
    malfattiUpdate T q X = X - (1 - q) • gradient (malfattiEnergyF T) X := by
  rw [malfattiUpdate_def, malfattiEnergyF_def]
  exact lcccUpdate_eq_sub_smul_gradient (malfattiLCList_nonempty T) q hX

/-- Unit-step gradient-descent representation `T_q(X) = X - ∇E_q(X)` of `malfattiUpdate T q` on
`malfattiRegularSet T`. -/
theorem malfattiUpdate_eq_sub_gradient_Eq (q : ℝ) {X : EuclideanSpace ℝ (Fin 9)}
    (hX : X ∈ malfattiRegularSet T) :
    malfattiUpdate T q X = X - gradient (malfattiEnergyEq T q) X := by
  rw [malfattiUpdate_def, malfattiEnergyEq_def]
  exact lcccUpdate_eq_sub_gradient_Eq (malfattiLCList_nonempty T) q hX

/-- At `q = 9 / 10`, the Malfatti iteration is unit-step gradient descent
`T_{9/10}(X) = X - ∇E_{9/10}(X)` on `malfattiRegularSet T`. -/
theorem malfattiUpdate_nine_tenths_eq_sub_gradient {X : EuclideanSpace ℝ (Fin 9)}
    (hX : X ∈ malfattiRegularSet T) :
    malfattiUpdate T (9 / 10) X = X - gradient (malfattiEnergyEq T (9 / 10)) X :=
  malfattiUpdate_eq_sub_gradient_Eq T (9 / 10) hX

/-- The `9 × 9` constraint-gradient Gram matrix `M` of the Malfatti system evaluated at the
canonical Malfatti configuration `malfattiConfig T`. -/
def malfattiMatrixM : Matrix (Fin 9) (Fin 9) ℝ :=
  lcccMatrixM (malfattiLCList T) malfattiCCList (malfattiConfig T)

lemma malfattiMatrixM_def :
    malfattiMatrixM T = lcccMatrixM (malfattiLCList T) malfattiCCList (malfattiConfig T) := by rfl

/-- The Malfatti Gram matrix `malfattiMatrixM T` is real symmetric (`IsHermitian`). -/
theorem isHermitian_malfattiMatrixM : (malfattiMatrixM T).IsHermitian := by
  rw [malfattiMatrixM_def]
  exact isHermitian_lcccMatrixM (malfattiLCList T) malfattiCCList (malfattiConfig T)

/-- The `9 × 9` Hessian matrix `H = (1 / 10) • M` of `malfattiEnergyEq T (9 / 10)` at the
canonical Malfatti configuration `malfattiConfig T`. -/
def malfattiHessianH : Matrix (Fin 9) (Fin 9) ℝ :=
  (1 / 10 : ℝ) • malfattiMatrixM T

lemma malfattiHessianH_def :
    malfattiHessianH T = (1 / 10 : ℝ) • malfattiMatrixM T := by rfl

/-- Explicit rank-one sum expansion of `malfattiHessianH T` with weights `1 / 20` on the six LC
constraint gradients and `1 / 40` on the three CC constraint gradients. -/
theorem malfattiHessianH_eq_sum :
    malfattiHessianH T =
      (1 / 20 : ℝ) • ((malfattiLCList T).map (fun e ↦
        Matrix.vecMulVec (sysLCGradVec e (malfattiConfig T)).ofLp
          (sysLCGradVec e (malfattiConfig T)).ofLp)).sum +
      (1 / 40 : ℝ) • (malfattiCCList.map (fun e ↦
        Matrix.vecMulVec (sysCCGradVec e (malfattiConfig T)).ofLp
          (sysCCGradVec e (malfattiConfig T)).ofLp)).sum := by
  rw [malfattiHessianH_def, malfattiMatrixM_def, lcccMatrixM_def, smul_add, smul_smul, smul_smul]
  norm_num

/-- The Malfatti Hessian matrix `malfattiHessianH T` is real symmetric (`IsHermitian`). -/
theorem isHermitian_malfattiHessianH : (malfattiHessianH T).IsHermitian := by
  rw [malfattiHessianH_def]
  exact (isHermitian_malfattiMatrixM T).smul (IsSelfAdjoint.all (1 / 10 : ℝ))

/-- Largest eigenvalue `λ_max(M)` of the Malfatti Gram matrix `malfattiMatrixM T`. -/
def malfattiLambdaMax : ℝ :=
  symmMaxEigenvalue (malfattiMatrixM T) (isHermitian_malfattiMatrixM T)

lemma malfattiLambdaMax_def :
    malfattiLambdaMax T =
      symmMaxEigenvalue (malfattiMatrixM T) (isHermitian_malfattiMatrixM T) := by rfl

/-- The Malfatti Gram matrix `malfattiMatrixM T` is strictly positive definite for every
nondegenerate planar triangle `T`. -/
theorem posDef_malfattiMatrixM : (malfattiMatrixM T).PosDef := by
  rw [malfattiMatrixM_def, posDef_lcccMatrixM_iff]
  intro v hlc hcc
  rw [malfattiLCList_def] at hlc
  rw [malfattiCCList_def] at hcc
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hlc hcc
  rcases hlc with ⟨hl0, hl1, hl2, hl3, hl4, hl5⟩
  rcases hcc with ⟨hc01, hc12, hc02⟩
  simp only [inner_sysLCGradVec, circleCenterProj_malfattiConfig,
    lineUnitNormal_lineAB_malfattiCenter_zero, lineUnitNormal_lineCA_malfattiCenter_zero,
    lineUnitNormal_lineAB_malfattiCenter_one, lineUnitNormal_lineBC_malfattiCenter_one,
    lineUnitNormal_lineBC_malfattiCenter_two, lineUnitNormal_lineCA_malfattiCenter_two]
    at hl0 hl1 hl2 hl3 hl4 hl5
  simp only [inner_sysCCGradVec, circleCenterProj_malfattiConfig, ccUnitDir_def]
    at hc01 hc12 hc02
  obtain ⟨hp, hs⟩ := eq_zero_of_malfatti_linearized_constraints T
    (p := fun i ↦ circleCenterProj 3 i v) (s := fun i ↦ circleRadiusProj 3 i v)
    hl0 hl1 hl2 hl3 hl4 hl5 hc01 hc12 hc02
  rw [circleSystem_ext_iff (N := 3)]
  exact ⟨fun i ↦ by simpa using congrFun hp i, fun i ↦ by simpa using congrFun hs i⟩

/-- The `q = 9 / 10` Malfatti Hessian matrix `malfattiHessianH T` is strictly positive definite
for every nondegenerate planar triangle `T`. -/
theorem posDef_malfattiHessianH : (malfattiHessianH T).PosDef := by
  rw [malfattiHessianH_def, Matrix.posDef_iff_dotProduct_mulVec]
  have hM := (Matrix.posDef_iff_dotProduct_mulVec.mp (posDef_malfattiMatrixM T)).2
  refine ⟨(isHermitian_malfattiMatrixM T).smul (IsSelfAdjoint.all (1 / 10 : ℝ)), fun x hx ↦ ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos (by norm_num) (hM hx)

/-- The smallest eigenvalue of `malfattiHessianH T` is strictly positive. -/
theorem symmMinEigenvalue_malfattiHessianH_pos :
    0 < symmMinEigenvalue (malfattiHessianH T) (isHermitian_malfattiHessianH T) :=
  symmMinEigenvalue_pos_of_posDef
    (malfattiHessianH T) (isHermitian_malfattiHessianH T) (posDef_malfattiHessianH T)

/-- The largest eigenvalue `malfattiLambdaMax T` of `malfattiMatrixM T` is strictly positive. -/
theorem malfattiLambdaMax_pos : 0 < malfattiLambdaMax T := by
  rw [malfattiLambdaMax_def]
  exact symmMaxEigenvalue_pos_of_posDef
    (malfattiMatrixM T) (isHermitian_malfattiMatrixM T) (posDef_malfattiMatrixM T)

/-- Exact Fréchet derivative `I - (1 - q) M` of `malfattiUpdate T q` at `malfattiConfig T`. -/
theorem hasFDerivAt_malfattiUpdate_malfattiConfig (q : ℝ) :
    HasFDerivAt (malfattiUpdate T q)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 9)) -
        (1 - q) • (malfattiMatrixM T).toEuclideanLin.toContinuousLinearMap)
      (malfattiConfig T) := by
  rw [malfattiUpdate_def, malfattiMatrixM_def]
  exact hasFDerivAt_lcccUpdate_of_zero_error (malfattiLCList_nonempty T)
    (malfattiConfig_mem_malfattiRegularSet T) (sysLCError_malfattiConfig_eq_zero T)
    (sysCCError_malfattiConfig_eq_zero T) q

/-- Exact Fréchet derivative `I - H` of `malfattiUpdate T (9 / 10)` at `malfattiConfig T`. -/
theorem hasFDerivAt_malfattiUpdate_nine_tenths_malfattiConfig :
    HasFDerivAt (malfattiUpdate T (9 / 10))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 9)) -
        (malfattiHessianH T).toEuclideanLin.toContinuousLinearMap)
      (malfattiConfig T) := by
  refine (hasFDerivAt_malfattiUpdate_malfattiConfig T (9 / 10)).congr_fderiv ?_
  ext v i
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
    FunLike.coe_smul, Pi.smul_apply, LinearMap.coe_toContinuousLinearMap',
    malfattiHessianH_def, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ### 3. Rayleigh Quotient Eigenvalue Bounds and Main Local Stability Theorems -/

private lemma lc_rayleigh_term_le
    {e : Fin 3 × AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : (e.2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hreg : circleCenterProj 3 e.1 (malfattiConfig T) ∉ e.2)
    (v : EuclideanSpace ℝ (Fin 9)) :
    (1 / 2 : ℝ) * ⟪sysLCGradVec e (malfattiConfig T), v⟫ ^ 2 ≤
      ‖circleCenterProj 3 e.1 v‖ ^ 2 + (circleRadiusProj 3 e.1 v) ^ 2 := by
  set n := lineUnitNormal e.2 (circleCenterProj 3 e.1 (malfattiConfig T))
  set p := circleCenterProj 3 e.1 v
  set s := circleRadiusProj 3 e.1 v
  have hn : ‖n‖ = 1 := norm_lineUnitNormal hL hreg
  have hcs : |⟪n, p⟫| ≤ ‖p‖ := by simpa [hn] using abs_real_inner_le_norm n p
  have hcs_sq : ⟪n, p⟫ ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [← sq_abs ⟪n, p⟫]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [inner_sysLCGradVec]
  change (1 / 2 : ℝ) * (s - ⟪n, p⟫) ^ 2 ≤ ‖p‖ ^ 2 + s ^ 2
  nlinarith [sq_nonneg (s + ⟪n, p⟫)]

private lemma cc_rayleigh_term_le {e : Fin 3 × Fin 3}
    (hreg : circleCenterProj 3 e.1 (malfattiConfig T) ≠
      circleCenterProj 3 e.2 (malfattiConfig T))
    (v : EuclideanSpace ℝ (Fin 9)) :
    (1 / 4 : ℝ) * ⟪sysCCGradVec e (malfattiConfig T), v⟫ ^ 2 ≤
      (‖circleCenterProj 3 e.1 v‖ ^ 2 + (circleRadiusProj 3 e.1 v) ^ 2) +
      (‖circleCenterProj 3 e.2 v‖ ^ 2 + (circleRadiusProj 3 e.2 v) ^ 2) := by
  set u := ccUnitDir (circleCenterProj 3 e.1 (malfattiConfig T))
    (circleCenterProj 3 e.2 (malfattiConfig T))
  set p₁ := circleCenterProj 3 e.1 v; set p₂ := circleCenterProj 3 e.2 v
  set s₁ := circleRadiusProj 3 e.1 v; set s₂ := circleRadiusProj 3 e.2 v
  have hu : ‖u‖ = 1 := norm_ccUnitDir hreg
  have hcs₁ : ⟪u, p₁⟫ ^ 2 ≤ ‖p₁‖ ^ 2 := by
    rw [← sq_abs ⟪u, p₁⟫]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [hu] using abs_real_inner_le_norm u p₁) 2
  have hcs₂ : ⟪u, p₂⟫ ^ 2 ≤ ‖p₂‖ ^ 2 := by
    rw [← sq_abs ⟪u, p₂⟫]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [hu] using abs_real_inner_le_norm u p₂) 2
  rw [inner_sysCCGradVec]
  change (1 / 4 : ℝ) * (⟪u, p₂ - p₁⟫ - s₁ - s₂) ^ 2 ≤
    (‖p₁‖ ^ 2 + s₁ ^ 2) + (‖p₂‖ ^ 2 + s₂ ^ 2)
  rw [inner_sub_right]
  nlinarith [sq_nonneg (⟪u, p₁⟫ + ⟪u, p₂⟫), sq_nonneg (⟪u, p₁⟫ - s₁),
    sq_nonneg (⟪u, p₁⟫ - s₂), sq_nonneg (⟪u, p₂⟫ + s₁),
    sq_nonneg (⟪u, p₂⟫ + s₂), sq_nonneg (s₁ - s₂)]

/-- Uniform quadratic-form bound `⟪v, M v⟫ ≤ 4 ‖v‖²` for the Malfatti Gram matrix across all
perturbation vectors `v ∈ ℝ⁹` and all nondegenerate planar triangles `T`. -/
theorem inner_toEuclideanLin_malfattiMatrixM_le (v : EuclideanSpace ℝ (Fin 9)) :
    ⟪v, (malfattiMatrixM T).toEuclideanLin v⟫ ≤ 4 * ‖v‖ ^ 2 := by
  have hreg := (mem_lcccRegularSet_iff _ _ _).mp (malfattiConfig_mem_malfattiRegularSet T)
  have hne := malfattiLCList_nonempty T
  have h0_AB := lc_rayleigh_term_le T (hne (0, lineAB T) (by simp [malfattiLCList_def]))
    (hreg.1 (0, lineAB T) (by simp [malfattiLCList_def])) v
  have h0_CA := lc_rayleigh_term_le T (hne (0, lineCA T) (by simp [malfattiLCList_def]))
    (hreg.1 (0, lineCA T) (by simp [malfattiLCList_def])) v
  have h1_AB := lc_rayleigh_term_le T (hne (1, lineAB T) (by simp [malfattiLCList_def]))
    (hreg.1 (1, lineAB T) (by simp [malfattiLCList_def])) v
  have h1_BC := lc_rayleigh_term_le T (hne (1, lineBC T) (by simp [malfattiLCList_def]))
    (hreg.1 (1, lineBC T) (by simp [malfattiLCList_def])) v
  have h2_BC := lc_rayleigh_term_le T (hne (2, lineBC T) (by simp [malfattiLCList_def]))
    (hreg.1 (2, lineBC T) (by simp [malfattiLCList_def])) v
  have h2_CA := lc_rayleigh_term_le T (hne (2, lineCA T) (by simp [malfattiLCList_def]))
    (hreg.1 (2, lineCA T) (by simp [malfattiLCList_def])) v
  have h01 := cc_rayleigh_term_le T (hreg.2 (0, 1) (by simp [malfattiCCList_def])) v
  have h12 := cc_rayleigh_term_le T (hreg.2 (1, 2) (by simp [malfattiCCList_def])) v
  have h02 := cc_rayleigh_term_le T (hreg.2 (0, 2) (by simp [malfattiCCList_def])) v
  have hnorm := norm_sq_circleSystem_eq_sum (N := 3) v
  rw [Fin.sum_univ_three] at hnorm
  have hquad := inner_toEuclideanLin_lcccMatrixM (malfattiLCList T) malfattiCCList
    (malfattiConfig T) v
  rw [malfattiMatrixM_def, hquad, malfattiLCList_def, malfattiCCList_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  linarith

/-- Uniform triangle-independent upper bound `λ_max(M) ≤ 4` on the largest eigenvalue of the
Malfatti Gram matrix. -/
theorem malfattiLambdaMax_le_four : malfattiLambdaMax T ≤ 4 := by
  rw [malfattiLambdaMax_def, symmMaxEigenvalue_le_iff]
  exact inner_toEuclideanLin_malfattiMatrixM_le T

/-- Uniform upper bound `λ_max(H) ≤ 4 / 10` on the largest eigenvalue of the `q = 9 / 10` Malfatti
Hessian matrix `malfattiHessianH T`. -/
theorem symmMaxEigenvalue_malfattiHessianH_le :
    symmMaxEigenvalue (malfattiHessianH T) (isHermitian_malfattiHessianH T) ≤ 4 / 10 := by
  rw [symmMaxEigenvalue_le_iff]
  intro v
  have h := inner_toEuclideanLin_malfattiMatrixM_le T v
  have hlin : (malfattiHessianH T).toEuclideanLin v =
      (1 / 10 : ℝ) • (malfattiMatrixM T).toEuclideanLin v := by
    rw [malfattiHessianH_def, map_smul, LinearMap.smul_apply]
  rw [hlin, real_inner_smul_right]
  linarith

/-- Subadditivity-level upper bound `λ_max(H) ≤ 9 / 10` on the largest eigenvalue of the
`q = 9 / 10` Malfatti Hessian matrix `malfattiHessianH T`. -/
theorem symmMaxEigenvalue_malfattiHessianH_le_nine_tenths :
    symmMaxEigenvalue (malfattiHessianH T) (isHermitian_malfattiHessianH T) ≤ 9 / 10 :=
  (symmMaxEigenvalue_malfattiHessianH_le T).trans (by norm_num)

/-- Uniform Rayleigh lower bound `2 ≤ λ_max(M)` on the largest eigenvalue of the Malfatti Gram
matrix, witnessed by simultaneous equal-radius inflation `v = (0, 1, 0, 1, 0, 1)`. -/
theorem two_le_malfattiLambdaMax : 2 ≤ malfattiLambdaMax T := by
  let v : EuclideanSpace ℝ (Fin 9) :=
    mkCircleSystemState (N := 3) (fun _ ↦ 0) (fun _ ↦ 1)
  have hc : ∀ i : Fin 3, circleCenterProj 3 i v = 0 :=
    circleCenterProj_mkCircleSystemState (fun _ ↦ 0) (fun _ ↦ 1)
  have hr : ∀ i : Fin 3, circleRadiusProj 3 i v = 1 :=
    circleRadiusProj_mkCircleSystemState (fun _ ↦ 0) (fun _ ↦ 1)
  have hnorm_sq : ‖v‖ ^ 2 = 3 := by
    have h := norm_sq_circleSystem_eq_sum (N := 3) v
    rw [Fin.sum_univ_three] at h
    simp only [hc, hr, norm_zero] at h
    norm_num at h
    exact h
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_sq
    norm_num at hnorm_sq
  have hquad : ⟪v, (malfattiMatrixM T).toEuclideanLin v⟫ = 6 := by
    have hq0 := inner_toEuclideanLin_lcccMatrixM (malfattiLCList T) malfattiCCList
      (malfattiConfig T) v
    rw [malfattiMatrixM_def, hq0, malfattiLCList_def, malfattiCCList_def]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      inner_sysLCGradVec, inner_sysCCGradVec, hc, hr, inner_zero_right, sub_self]
    norm_num
  rw [malfattiLambdaMax_def]
  exact le_symmMaxEigenvalue_of_rayleigh
    (malfattiMatrixM T) (isHermitian_malfattiMatrixM T) hv_ne (by linarith)

/-- The lower stability threshold `1 - 2 / malfattiLambdaMax T` is nonnegative for every
nondegenerate planar triangle `T`. -/
theorem malfattiThreshold_nonneg : 0 ≤ 1 - 2 / malfattiLambdaMax T := by
  have hpos := malfattiLambdaMax_pos T
  have hge := two_le_malfattiLambdaMax T
  have hdiv : 2 / malfattiLambdaMax T ≤ 1 := (div_le_one hpos).mpr hge
  linarith

/-- The lower stability threshold `1 - 2 / malfattiLambdaMax T` never exceeds `1 / 2` for any
nondegenerate planar triangle `T`. -/
theorem malfattiThreshold_le_half : 1 - 2 / malfattiLambdaMax T ≤ 1 / 2 := by
  have hdiv : (2 : ℝ) / 4 ≤ 2 / malfattiLambdaMax T :=
    div_le_div_of_nonneg_left (by norm_num) (malfattiLambdaMax_pos T) (malfattiLambdaMax_le_four T)
  linarith

/-- Whenever `1 - 2 / malfattiLambdaMax T < q` and `q < 1`, the Fréchet derivative of
`malfattiUpdate T q` at `malfattiConfig T` has Euclidean operator norm strictly less than `1`. -/
theorem norm_fderiv_malfattiUpdate_lt_one {q : ℝ}
    (hq_low : 1 - 2 / malfattiLambdaMax T < q) (hq_high : q < 1) :
    ‖fderiv ℝ (malfattiUpdate T q) (malfattiConfig T)‖ < 1 := by
  rw [(hasFDerivAt_malfattiUpdate_malfattiConfig T q).fderiv]
  exact norm_id_sub_smul_toEuclideanLin_lt_one
    (malfattiMatrixM T) (isHermitian_malfattiMatrixM T) (posDef_malfattiMatrixM T) hq_low hq_high

/-- At `q = 9 / 10`, the Fréchet derivative of `malfattiUpdate T (9 / 10)` at `malfattiConfig T`
has Euclidean operator norm strictly less than `1`. -/
theorem norm_fderiv_malfattiUpdate_nine_tenths_lt_one :
    ‖fderiv ℝ (malfattiUpdate T (9 / 10)) (malfattiConfig T)‖ < 1 :=
  norm_fderiv_malfattiUpdate_lt_one T
    ((malfattiThreshold_le_half T).trans_lt (by norm_num)) (by norm_num)

/-- Local geometric convergence of the nine-module Malfatti iteration `malfattiUpdate T q` toward
`malfattiConfig T` throughout the exact triangle-dependent parameter range
`1 - 2 / malfattiLambdaMax T < q < 1`. -/
theorem malfatti_hasLocalGeometricConvergence_of_gt_threshold {q : ℝ}
    (hq_low : 1 - 2 / malfattiLambdaMax T < q) (hq_high : q < 1) :
    HasLocalGeometricConvergence (malfattiUpdate T q) (malfattiConfig T) := by
  rw [malfattiUpdate_def]
  exact (lccc_localGeometricConvergence_of_posDef
    (malfattiLCList_nonempty T) (malfattiConfig_mem_malfattiRegularSet T)
    (sysLCError_malfattiConfig_eq_zero T) (sysCCError_malfattiConfig_eq_zero T)
    (posDef_malfattiMatrixM T) hq_low hq_high).1

/-- Local asymptotic stability of `malfattiConfig T` under `malfattiUpdate T q` throughout the
exact triangle-dependent parameter range `1 - 2 / malfattiLambdaMax T < q < 1`. -/
theorem malfatti_isLocallyAsymptoticallyStable_of_gt_threshold {q : ℝ}
    (hq_low : 1 - 2 / malfattiLambdaMax T < q) (hq_high : q < 1) :
    IsLocallyAsymptoticallyStableFixedPt (malfattiUpdate T q) (malfattiConfig T) :=
  (malfatti_hasLocalGeometricConvergence_of_gt_threshold T hq_low
    hq_high).isLocallyAsymptoticallyStableFixedPt

/-- In an open neighborhood of `malfattiConfig T`, `malfattiConfig T` is the unique fixed point of
`malfattiUpdate T q` whenever `1 - 2 / malfattiLambdaMax T < q < 1`. -/
theorem malfatti_isolatedFixedPt_of_gt_threshold {q : ℝ}
    (hq_low : 1 - 2 / malfattiLambdaMax T < q) (hq_high : q < 1) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 9)),
      IsOpen U ∧ malfattiConfig T ∈ U ∧
      ∀ X ∈ U, Function.IsFixedPt (malfattiUpdate T q) X → X = malfattiConfig T := by
  rw [malfattiUpdate_def]
  exact (lccc_localGeometricConvergence_of_posDef
    (malfattiLCList_nonempty T) (malfattiConfig_mem_malfattiRegularSet T)
    (sysLCError_malfattiConfig_eq_zero T) (sysCCError_malfattiConfig_eq_zero T)
    (posDef_malfattiMatrixM T) hq_low hq_high).2.2

/-- Sharpness of the lower contraction-parameter threshold: whenever
`q < 1 - 2 / malfattiLambdaMax T`, the canonical Malfatti configuration `malfattiConfig T` is not
locally asymptotically stable under `malfattiUpdate T q`. -/
theorem malfatti_not_isLocallyAsymptoticallyStable_of_lt_threshold {q : ℝ}
    (hq : q < 1 - 2 / malfattiLambdaMax T) :
    ¬ IsLocallyAsymptoticallyStableFixedPt (malfattiUpdate T q) (malfattiConfig T) := by
  rw [malfattiUpdate_def]
  exact lccc_not_isLocallyAsymptoticallyStable_of_lt_threshold
    (malfattiLCList_nonempty T) (malfattiConfig_mem_malfattiRegularSet T)
    (sysLCError_malfattiConfig_eq_zero T) (sysCCError_malfattiConfig_eq_zero T)
    (posDef_malfattiMatrixM T) hq

/-- Uniform triangle-independent local geometric convergence of `malfattiUpdate T q` toward
`malfattiConfig T` for every parameter `q` satisfying `1 / 2 < q < 1`. -/
theorem malfatti_hasLocalGeometricConvergence_of_gt_half {q : ℝ}
    (hq_low : 1 / 2 < q) (hq_high : q < 1) :
    HasLocalGeometricConvergence (malfattiUpdate T q) (malfattiConfig T) :=
  malfatti_hasLocalGeometricConvergence_of_gt_threshold T
    ((malfattiThreshold_le_half T).trans_lt hq_low) hq_high

/-- Uniform triangle-independent local asymptotic stability of `malfattiConfig T` under
`malfattiUpdate T q` for every parameter `q` satisfying `1 / 2 < q < 1`. -/
theorem malfatti_isLocallyAsymptoticallyStable_of_gt_half {q : ℝ}
    (hq_low : 1 / 2 < q) (hq_high : q < 1) :
    IsLocallyAsymptoticallyStableFixedPt (malfattiUpdate T q) (malfattiConfig T) :=
  (malfatti_hasLocalGeometricConvergence_of_gt_half T hq_low
    hq_high).isLocallyAsymptoticallyStableFixedPt

/-- Local geometric convergence of the nine-module Malfatti iteration `malfattiUpdate T (9 / 10)`
to the canonical Malfatti configuration `malfattiConfig T` for every nondegenerate planar
triangle `T`. -/
theorem malfatti_hasLocalGeometricConvergence_nine_tenths :
    HasLocalGeometricConvergence (malfattiUpdate T (9 / 10)) (malfattiConfig T) :=
  malfatti_hasLocalGeometricConvergence_of_gt_half T (by norm_num) (by norm_num)

/-- Local asymptotic stability of the canonical Malfatti configuration `malfattiConfig T` under
the nine-module Malfatti iteration `malfattiUpdate T (9 / 10)` for every nondegenerate planar
triangle `T`. -/
theorem malfatti_isLocallyAsymptoticallyStable_nine_tenths :
    IsLocallyAsymptoticallyStableFixedPt (malfattiUpdate T (9 / 10)) (malfattiConfig T) :=
  (malfatti_hasLocalGeometricConvergence_nine_tenths T).isLocallyAsymptoticallyStableFixedPt

end Papers.arxiv_2608_25169
