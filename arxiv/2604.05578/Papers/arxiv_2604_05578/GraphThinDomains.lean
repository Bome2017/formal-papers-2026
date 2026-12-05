/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Ariela Briani, Hitoshi
   Ishii, "Fully nonlinear elliptic PDEs in thin domains with oblique-Dirichlet mixed boundary
   conditions", arXiv:2604.05578v1, https://arxiv.org/abs/2604.05578v1, DOI:
   https://doi.org/10.3934/dcds.2026137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05578.DomainAndProblem

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Graph-Bounded Thin Domains, Smooth Separation, and Ellipticity Potential Rescaling

Formalizes the geometric and analytic preliminaries for Section 6, Step 1 and Remark
`\ref{after Step1}` of `arXiv:2604.05578`: general graph-bounded thin domains
`\{(x, y) ∈ Ω × ℝ | g_ε⁻(x) < y < g_ε⁺(x)\}` and their boundary strata, global `C^∞` strict
separation between `g⁻` and `g⁺` on `closure Ω` via finite smooth cutoff partitions, and the
quantitative rescaling and nonnegativity shift `\eqref{positive**}` of the ellipticity potential
`s` when `γ₀ = 0` on `closure Ω`.

## Main declarations

* `Papers.«arxiv-2604.05578».graphThinDomain`,
  `Papers.«arxiv-2604.05578».graphTopBoundary`,
  `Papers.«arxiv-2604.05578».graphBottomBoundary`,
  `Papers.«arxiv-2604.05578».graphLateralBoundary`: thin domains bounded by general upper and lower
  graph profiles and their boundary strata.
* `Papers.«arxiv-2604.05578».closure_graphThinDomain_eq`: characterization of the closure of a
  graph-bounded thin domain.
* `Papers.«arxiv-2604.05578».exists_contDiff_between_of_isHeightRegularity`: existence of a globally
  `C^∞` strict separator `h` between `g⁻` and `g⁺` on `closure Ω`.
* `Papers.«arxiv-2604.05578».exists_scaled_potential_of_gammaZero_eq_zero`: quantitative rescaling
  and nonnegativity shift `\eqref{positive**}` of `s` when `γ₀ = 0` on `closure Ω`.

## Source correspondence

Corresponds to `Ver20bliqueDirchletJanuary2026DCDS.tex`:
* Section 6, Step 1 (`\label{gamma00}`, `\label{positive**}`): potential rescaling and shift.
* Section 6, Remark `\ref{after Step1}`: general graph-bounded thin domains and smooth height
  separation.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### Section 1: Graph-Bounded Thin Domains and Boundary Strata -/

section GraphThinDomains

/-- Thin domain bounded by general lower and upper height profiles `gEpsMinus < gEpsPlus`:
`{(x, y) ∈ Ω × ℝ | gEpsMinus x < y < gEpsPlus x}`. -/
def graphThinDomain {N : ℕ} (Ω : Set (SpatialVec N))
    (gEpsMinus gEpsPlus : SpatialVec N → ℝ) : Set (ThinVec N) :=
  {z : ThinVec N | z.fst ∈ Ω ∧ gEpsMinus z.fst < z.snd ∧ z.snd < gEpsPlus z.fst}

/-- Top boundary `{(x, y) | x ∈ closure Ω, y = gEpsPlus x}` of a graph thin domain. -/
def graphTopBoundary {N : ℕ} (Ω : Set (SpatialVec N))
    (gEpsPlus : SpatialVec N → ℝ) : Set (ThinVec N) :=
  {z : ThinVec N | z.fst ∈ closure Ω ∧ z.snd = gEpsPlus z.fst}

/-- Bottom boundary `{(x, y) | x ∈ closure Ω, y = gEpsMinus x}` of a graph thin domain. -/
def graphBottomBoundary {N : ℕ} (Ω : Set (SpatialVec N))
    (gEpsMinus : SpatialVec N → ℝ) : Set (ThinVec N) :=
  {z : ThinVec N | z.fst ∈ closure Ω ∧ z.snd = gEpsMinus z.fst}

/-- Lateral boundary `{(x, y) | x ∈ frontier Ω, gEpsMinus x ≤ y ≤ gEpsPlus x}` of a graph thin
domain. -/
def graphLateralBoundary {N : ℕ} (Ω : Set (SpatialVec N))
    (gEpsMinus gEpsPlus : SpatialVec N → ℝ) : Set (ThinVec N) :=
  {z : ThinVec N | z.fst ∈ frontier Ω ∧ gEpsMinus z.fst ≤ z.snd ∧ z.snd ≤ gEpsPlus z.fst}

/-- Unfolding equality for `graphThinDomain`. -/
theorem graphThinDomain_def {N : ℕ} (Ω : Set (SpatialVec N))
    (gEpsMinus gEpsPlus : SpatialVec N → ℝ) :
    graphThinDomain Ω gEpsMinus gEpsPlus =
      {z : ThinVec N | z.fst ∈ Ω ∧ gEpsMinus z.fst < z.snd ∧ z.snd < gEpsPlus z.fst} := by
  rw [graphThinDomain]

/-- Unfolding equality for `graphTopBoundary`. -/
theorem graphTopBoundary_def {N : ℕ} (Ω : Set (SpatialVec N))
    (gEpsPlus : SpatialVec N → ℝ) :
    graphTopBoundary Ω gEpsPlus = {z : ThinVec N | z.fst ∈ closure Ω ∧ z.snd = gEpsPlus z.fst} := by
  rw [graphTopBoundary]

/-- Unfolding equality for `graphBottomBoundary`. -/
theorem graphBottomBoundary_def {N : ℕ} (Ω : Set (SpatialVec N))
    (gEpsMinus : SpatialVec N → ℝ) :
    graphBottomBoundary Ω gEpsMinus =
      {z : ThinVec N | z.fst ∈ closure Ω ∧ z.snd = gEpsMinus z.fst} := by
  rw [graphBottomBoundary]

/-- Unfolding equality for `graphLateralBoundary`. -/
theorem graphLateralBoundary_def {N : ℕ} (Ω : Set (SpatialVec N))
    (gEpsMinus gEpsPlus : SpatialVec N → ℝ) :
    graphLateralBoundary Ω gEpsMinus gEpsPlus = {z : ThinVec N |
      z.fst ∈ frontier Ω ∧ gEpsMinus z.fst ≤ z.snd ∧ z.snd ≤ gEpsPlus z.fst} := by
  rw [graphLateralBoundary]

@[simp, grind =]
theorem mem_graphThinDomain_iff {N : ℕ} {Ω : Set (SpatialVec N)}
    {gEpsMinus gEpsPlus : SpatialVec N → ℝ} {z : ThinVec N} :
    z ∈ graphThinDomain Ω gEpsMinus gEpsPlus ↔
      z.fst ∈ Ω ∧ gEpsMinus z.fst < z.snd ∧ z.snd < gEpsPlus z.fst := by
  rw [graphThinDomain_def]; rfl

@[simp, grind =]
theorem mem_graphTopBoundary_iff {N : ℕ} {Ω : Set (SpatialVec N)}
    {gEpsPlus : SpatialVec N → ℝ} {z : ThinVec N} :
    z ∈ graphTopBoundary Ω gEpsPlus ↔ z.fst ∈ closure Ω ∧ z.snd = gEpsPlus z.fst := by
  rw [graphTopBoundary_def]; rfl

@[simp, grind =]
theorem mem_graphBottomBoundary_iff {N : ℕ} {Ω : Set (SpatialVec N)}
    {gEpsMinus : SpatialVec N → ℝ} {z : ThinVec N} :
    z ∈ graphBottomBoundary Ω gEpsMinus ↔ z.fst ∈ closure Ω ∧ z.snd = gEpsMinus z.fst := by
  rw [graphBottomBoundary_def]; rfl

@[simp, grind =]
theorem mem_graphLateralBoundary_iff {N : ℕ} {Ω : Set (SpatialVec N)}
    {gEpsMinus gEpsPlus : SpatialVec N → ℝ} {z : ThinVec N} :
    z ∈ graphLateralBoundary Ω gEpsMinus gEpsPlus ↔
      z.fst ∈ frontier Ω ∧ gEpsMinus z.fst ≤ z.snd ∧ z.snd ≤ gEpsPlus z.fst := by
  rw [graphLateralBoundary_def]; rfl

@[simp]
theorem graphThinDomain_mul {N : ℕ} (Ω : Set (SpatialVec N))
    (gMinus gPlus : SpatialVec N → ℝ) (ε : ℝ) :
    graphThinDomain Ω (fun x ↦ ε * gMinus x) (fun x ↦ ε * gPlus x) =
      thinDomain Ω gMinus gPlus ε := by
  ext z; simp

@[simp]
theorem graphTopBoundary_mul {N : ℕ} (Ω : Set (SpatialVec N))
    (gPlus : SpatialVec N → ℝ) (ε : ℝ) :
    graphTopBoundary Ω (fun x ↦ ε * gPlus x) = topBoundary Ω gPlus ε := by
  ext z; simp

@[simp]
theorem graphBottomBoundary_mul {N : ℕ} (Ω : Set (SpatialVec N))
    (gMinus : SpatialVec N → ℝ) (ε : ℝ) :
    graphBottomBoundary Ω (fun x ↦ ε * gMinus x) = bottomBoundary Ω gMinus ε := by
  ext z; simp

@[simp]
theorem graphLateralBoundary_mul {N : ℕ} (Ω : Set (SpatialVec N))
    (gMinus gPlus : SpatialVec N → ℝ) (ε : ℝ) :
    graphLateralBoundary Ω (fun x ↦ ε * gMinus x) (fun x ↦ ε * gPlus x) =
      lateralBoundary Ω gMinus gPlus ε := by
  ext z; simp

private lemma isClosed_preimage_snd_sub_graph {N : ℕ} {B : Set (SpatialVec N)}
    (hB : IsClosed B) {g : SpatialVec N → ℝ} (hg : ContinuousOn g B)
    {T : Set ℝ} (hT : IsClosed T) :
    IsClosed {z : ThinVec N | z.fst ∈ B ∧ (z.snd - g z.fst) ∈ T} := by
  let S : Set (ThinVec N) := (WithLp.fstL 2 ℝ (SpatialVec N) ℝ) ⁻¹' B
  have hS : IsClosed S := hB.preimage (WithLp.fstL 2 ℝ (SpatialVec N) ℝ).continuous
  have hcont : ContinuousOn (fun z : ThinVec N ↦ z.snd - g z.fst) S :=
    (WithLp.sndL 2 ℝ (SpatialVec N) ℝ).continuous.continuousOn.sub
      (hg.comp (WithLp.fstL 2 ℝ (SpatialVec N) ℝ).continuous.continuousOn fun _ hz ↦ hz)
  exact hcont.preimage_isClosed_of_isClosed hS hT

/-- Exact characterization of `closure (graphThinDomain Ω gEpsMinus gEpsPlus)` when
`gEpsMinus < gEpsPlus` are continuous on `closure Ω`. -/
theorem closure_graphThinDomain_eq {N : ℕ} {Ω : Set (SpatialVec N)}
    {gEpsMinus gEpsPlus : SpatialVec N → ℝ}
    (hgM : ContinuousOn gEpsMinus (closure Ω)) (hgP : ContinuousOn gEpsPlus (closure Ω))
    (hlt : ∀ x ∈ closure Ω, gEpsMinus x < gEpsPlus x) :
    closure (graphThinDomain Ω gEpsMinus gEpsPlus) =
      {z : ThinVec N | z.fst ∈ closure Ω ∧ gEpsMinus z.fst ≤ z.snd ∧ z.snd ≤ gEpsPlus z.fst} := by
  let K : Set (ThinVec N) :=
    {z : ThinVec N | z.fst ∈ closure Ω ∧ gEpsMinus z.fst ≤ z.snd ∧ z.snd ≤ gEpsPlus z.fst}
  have hK_closed : IsClosed K := by
    have h1 := isClosed_preimage_snd_sub_graph isClosed_closure hgM (isClosed_Ici (a := (0 : ℝ)))
    have h2 := isClosed_preimage_snd_sub_graph isClosed_closure hgP (isClosed_Iic (a := (0 : ℝ)))
    convert h1.inter h2 using 1
    ext z; simp only [K, mem_inter_iff, mem_ofPred_eq, mem_Ici, mem_Iic, sub_nonneg, sub_nonpos]
    tauto
  refine Subset.antisymm (closure_minimal (fun z hz ↦ ?_) hK_closed) ?_
  · rw [mem_graphThinDomain_iff] at hz; exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  · rintro z ⟨hxcl, hlow, hhigh⟩
    rw [Metric.mem_closure_iff]; intro δ hδ
    let yMid : ℝ := (gEpsMinus z.fst + gEpsPlus z.fst) / 2
    have hgap : gEpsMinus z.fst < yMid ∧ yMid < gEpsPlus z.fst := by
      have := hlt z.fst hxcl; constructor <;> dsimp [yMid] <;> linarith
    let t : ℝ := min (1 / 2 : ℝ) (δ / (2 * (|yMid - z.snd| + 1)))
    have ht : 0 < t ∧ t < 1 := ⟨lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num)⟩
    let y' : ℝ := (1 - t) * z.snd + t * yMid
    have hy'_dist : |y' - z.snd| < δ / 2 := by
      have hid : y' - z.snd = t * (yMid - z.snd) := by dsimp [y']; ring
      have hp : |yMid - z.snd| + 1 ≠ 0 := by positivity
      rw [hid, abs_mul, abs_of_pos ht.1]
      calc t * |yMid - z.snd| ≤ (δ / (2 * (|yMid - z.snd| + 1))) * |yMid - z.snd| :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
        _ < (δ / (2 * (|yMid - z.snd| + 1))) * (|yMid - z.snd| + 1) := by gcongr; linarith
        _ = (δ * (|yMid - z.snd| + 1)) / ((|yMid - z.snd| + 1) * 2) := by ring
        _ = δ / 2 := by rw [← div_div, mul_div_cancel_right₀ _ hp]
    have hy'_bounds : gEpsMinus z.fst < y' ∧ y' < gEpsPlus z.fst := by
      constructor <;> dsimp [y'] <;> nlinarith [ht.1, ht.2, hgap.1, hgap.2]
    have hnhds : ∀ᶠ x' in 𝓝[closure Ω] z.fst, gEpsMinus x' < y' ∧ y' < gEpsPlus x' :=
      ((hgM z.fst hxcl).eventually (Iio_mem_nhds hy'_bounds.1)).and
        ((hgP z.fst hxcl).eventually (Ioi_mem_nhds hy'_bounds.2))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hnhds)
    obtain ⟨x', hx'Ω, hx'dist⟩ := Metric.mem_closure_iff.mp hxcl (min r (δ / 2))
      (lt_min hr_pos (half_pos hδ))
    have hx'bounds := hr_sub (by rw [dist_comm]; exact hx'dist.trans_le (min_le_left _ _))
      (subset_closure hx'Ω)
    have hmem : rowVecToThin x' y' ∈ graphThinDomain Ω gEpsMinus gEpsPlus := by
      rw [mem_graphThinDomain_iff]; simp only [rowVecToThin_apply]
      exact ⟨hx'Ω, hx'bounds.1, hx'bounds.2⟩
    refine ⟨rowVecToThin x' y', hmem, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖z - rowVecToThin x' y'‖ ^ 2 = ‖z.fst - x'‖ ^ 2 + (z.snd - y') ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [rowVecToThin_apply, Real.norm_eq_abs]
    have hdx : ‖z.fst - x'‖ < δ / 2 :=
      dist_eq_norm z.fst x' ▸ hx'dist.trans_le (min_le_right _ _)
    have hdy : |z.snd - y'| < δ / 2 := by rwa [abs_sub_comm]
    have h1 : ‖z.fst - x'‖ ^ 2 < (δ / 2) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (z.fst - x')]) hdx
    have h2 : (z.snd - y') ^ 2 < (δ / 2) ^ 2 := by
      rw [← sq_abs (z.snd - y')]; exact sq_lt_sq' (by linarith [abs_nonneg (z.snd - y')]) hdy
    nlinarith [norm_nonneg (z - rowVecToThin x' y'), sq_nonneg δ]

end GraphThinDomains

/-! ### Section 2: Smooth Separation via Finite Smooth Cutoff Partitions -/

section SmoothSeparation

private lemma prod_one_sub_bounds {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    0 ≤ (∏ i ∈ s, (1 - a i)) ∧ (∏ i ∈ s, (1 - a i)) ≤ 1 ∧
      1 ≤ (∏ i ∈ s, (1 - a i)) + ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hxs : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    obtain ⟨hP0, hP1, hih⟩ := ih hxs
    have hax := ha x (Finset.mem_insert_self x s)
    refine ⟨mul_nonneg (sub_nonneg.mpr hax.2) hP0, ?_, ?_⟩
    · nlinarith
    · nlinarith

/-- Existence of a globally `C^∞` strict separator `h` between `gMinus` and `gPlus` on `closure Ω`
for bounded `Ω` with `IsHeightRegularity Ω gMinus gPlus`. -/
theorem exists_contDiff_between_of_isHeightRegularity {N : ℕ} {Ω : Set (SpatialVec N)}
    {gMinus gPlus : SpatialVec N → ℝ} (hbdd : Bornology.IsBounded Ω)
    (hh : IsHeightRegularity Ω gMinus gPlus) :
    ∃ h : SpatialVec N → ℝ, ContDiff ℝ (⊤ : ℕ∞) h ∧
      ∀ x ∈ closure Ω, gMinus x < h x ∧ h x < gPlus x := by
  classical
  rcases (closure Ω).eq_empty_or_nonempty with hempty | hne
  · exact ⟨fun _ ↦ 0, contDiff_const, fun x hx ↦ (hempty ▸ hx).elim⟩
  obtain ⟨hgM_cd, hgP_cd, hlt⟩ := isHeightRegularity_iff.mp hh
  have hgM : ContinuousOn gMinus (closure Ω) := hgM_cd.continuousOn
  have hgP : ContinuousOn gPlus (closure Ω) := hgP_cd.continuousOn
  obtain ⟨x₀, hx₀, hmin⟩ := hbdd.isCompact_closure.exists_isMinOn hne (hgP.sub hgM)
  let δ : ℝ := gPlus x₀ - gMinus x₀
  have hδ : 0 < δ := sub_pos.mpr (hlt x₀ hx₀)
  let cMid : SpatialVec N → ℝ := fun x ↦ (gMinus x + gPlus x) / 2
  have hloc : ∀ x ∈ closure Ω, ∃ r > 0,
      ∀ y ∈ closure Ω ∩ Metric.closedBall x r, gMinus y < cMid x ∧ cMid x < gPlus y := by
    intro x hx
    obtain ⟨r₁, hr₁, hM_ball⟩ := Metric.continuousWithinAt_iff.mp (hgM x hx) (δ / 4) (by positivity)
    obtain ⟨r₂, hr₂, hP_ball⟩ := Metric.continuousWithinAt_iff.mp (hgP x hx) (δ / 4) (by positivity)
    refine ⟨min (r₁ / 2) (r₂ / 2), lt_min (half_pos hr₁) (half_pos hr₂), fun y ⟨hy, hyb⟩ ↦ ?_⟩
    have hyd : dist y x ≤ min (r₁ / 2) (r₂ / 2) := Metric.mem_closedBall.mp hyb
    have hM_lt := hM_ball hy (hyd.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁)))
    have hP_lt := hP_ball hy (hyd.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₂)))
    rw [Real.dist_eq, abs_lt] at hM_lt hP_lt
    have hgap : δ ≤ gPlus x - gMinus x := hmin hx
    dsimp [cMid]
    constructor <;> linarith
  choose! r_x hr_pos hball using hloc
  obtain ⟨s, hsc, hcov⟩ := hbdd.isCompact_closure.elim_nhds_subcover
    (fun x ↦ Metric.ball x (r_x x / 2)) (fun x hx ↦ Metric.ball_mem_nhds x (half_pos (hr_pos x hx)))
  obtain ⟨_, _, hcutoff⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := SpatialVec N)
  have hcut_ex : ∀ x ∈ s, ∃ φ : SpatialVec N → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧
      (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧ EqOn φ 1 (Metric.closedBall x (r_x x / 2)) ∧
      ∀ y, y ∉ Metric.closedBall x (r_x x) → φ y = 0 := by
    intro x hxs
    obtain ⟨φ, hφ_cd, hφ_rng, hφ_one, hφ_supp, _, _⟩ :=
      hcutoff x (r := r_x x / 2) (R := r_x x) (half_pos (hr_pos x (hsc x hxs))).le
        (half_lt_self (hr_pos x (hsc x hxs)))
    refine ⟨φ, hφ_cd, fun y ↦ hφ_rng ⟨y, rfl⟩, hφ_one, fun y hy ↦ ?_⟩
    by_contra hne0
    exact hy (hφ_supp (subset_tsupport φ hne0))
  choose! φ hφ_cd hφ_rng hφ_one hφ_zero using hcut_ex
  let w : SpatialVec N → ℝ := fun y ↦ ∏ x ∈ s, (1 - φ x y)
  let denom : SpatialVec N → ℝ := fun y ↦ w y + ∑ x ∈ s, φ x y
  have hdenom_ge : ∀ y : SpatialVec N, 1 ≤ denom y := fun y ↦
    (prod_one_sub_bounds s fun x hxs ↦ hφ_rng x hxs y).2.2
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) w := by
    dsimp [w]
    have hprod_cd : ∀ t : Finset (SpatialVec N), (∀ x ∈ t, ContDiff ℝ (⊤ : ℕ∞) (φ x)) →
        ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ ∏ x ∈ t, (1 - φ x y)) := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simpa using contDiff_const
      | @insert x t hx ih =>
        intro ht
        simp_rw [Finset.prod_insert hx]
        exact (contDiff_const.sub (ht x (Finset.mem_insert_self x t))).mul
          (ih fun z hz ↦ ht z (Finset.mem_insert_of_mem hz))
    exact hprod_cd s hφ_cd
  have hdenom_cd : ContDiff ℝ (⊤ : ℕ∞) denom :=
    hw_cd.add (ContDiff.sum fun x hxs ↦ hφ_cd x hxs)
  have hnum_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ ∑ x ∈ s, cMid x * φ x y) :=
    ContDiff.sum fun x hxs ↦ contDiff_const.mul (hφ_cd x hxs)
  refine ⟨fun y ↦ (∑ x ∈ s, cMid x * φ x y) / denom y,
    hnum_cd.div hdenom_cd fun y ↦ by linarith [hdenom_ge y], fun y hy ↦ ?_⟩
  obtain ⟨x₁, hx₁s, hy_ball⟩ := mem_iUnion₂.mp (hcov hy)
  have hy_cb : y ∈ Metric.closedBall x₁ (r_x x₁ / 2) := Metric.ball_subset_closedBall hy_ball
  have hφ1 : φ x₁ y = 1 := hφ_one x₁ hx₁s hy_cb
  have hw0 : w y = 0 := Finset.prod_eq_zero hx₁s (by simp [hφ1])
  have hD_eq : denom y = ∑ x ∈ s, φ x y := by dsimp [denom]; rw [hw0, zero_add]
  have hD_pos : 0 < denom y := lt_of_lt_of_le zero_lt_one (hdenom_ge y)
  have hlow_sum : ∑ x ∈ s, gMinus y * φ x y < ∑ x ∈ s, cMid x * φ x y := by
    refine Finset.sum_lt_sum (fun x hxs ↦ ?_) ⟨x₁, hx₁s, ?_⟩
    · by_cases h0 : φ x y = 0
      · simp [h0]
      · have hy_supp : y ∈ Metric.closedBall x (r_x x) := by
          by_contra hnot; exact h0 (hφ_zero x hxs y hnot)
        exact mul_le_mul_of_nonneg_right (hball x (hsc x hxs) y ⟨hy, hy_supp⟩).1.le
          (hφ_rng x hxs y).1
    · rw [hφ1, mul_one, mul_one]
      exact (hball x₁ (hsc x₁ hx₁s) y ⟨hy, Metric.closedBall_subset_closedBall
        (half_le_self (hr_pos x₁ (hsc x₁ hx₁s)).le) hy_cb⟩).1
  have hhigh_sum : ∑ x ∈ s, cMid x * φ x y < ∑ x ∈ s, gPlus y * φ x y := by
    refine Finset.sum_lt_sum (fun x hxs ↦ ?_) ⟨x₁, hx₁s, ?_⟩
    · by_cases h0 : φ x y = 0
      · simp [h0]
      · have hy_supp : y ∈ Metric.closedBall x (r_x x) := by
          by_contra hnot; exact h0 (hφ_zero x hxs y hnot)
        exact mul_le_mul_of_nonneg_right (hball x (hsc x hxs) y ⟨hy, hy_supp⟩).2.le
          (hφ_rng x hxs y).1
    · rw [hφ1, mul_one, mul_one]
      exact (hball x₁ (hsc x₁ hx₁s) y ⟨hy, Metric.closedBall_subset_closedBall
        (half_le_self (hr_pos x₁ (hsc x₁ hx₁s)).le) hy_cb⟩).2
  rw [← Finset.mul_sum, ← hD_eq] at hlow_sum hhigh_sum
  exact ⟨(lt_div_iff₀ hD_pos).mpr (by linarith), (div_lt_iff₀ hD_pos).mpr (by linarith)⟩

end SmoothSeparation

/-! ### Section 3: Quantitative Rescaling and Shifting of the Ellipticity Potential -/

section PotentialScaling

private lemma norm_sq_toEuclideanLin_eq_inner_transpose_mul {m n : ℕ}
    (S : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin S v‖ ^ 2 = ⟪Matrix.toEuclideanLin (Sᵀ * S) v, v⟫_ℝ := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint S
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  have hcomp : Matrix.toEuclideanLin (Sᵀ * S) v =
      Matrix.toEuclideanLin Sᵀ (Matrix.toEuclideanLin S v) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hcomp, hadj, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

private lemma norm_toEuclideanLin_le_frobenius_mul {m n : ℕ}
    (S : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin S v‖ ≤ ‖S‖ * ‖v‖ := by
  have hsq : ‖Matrix.toEuclideanLin S v‖ ^ 2 ≤ (‖S‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : Fin m, ‖(Matrix.toEuclideanLin S v) i‖ ^ 2 ≤
        (∑ j : Fin n, |S i j| ^ 2) * ‖v‖ ^ 2 := fun i ↦ by
      have happ : (Matrix.toEuclideanLin S v) i = ∑ j : Fin n, S i j * v j := by
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      rw [Real.norm_eq_abs, happ]
      calc |∑ j : Fin n, S i j * v j| ^ 2
          ≤ (∑ j : Fin n, |S i j * v j|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2
        _ ≤ (∑ j : Fin n, |S i j| ^ 2) * (∑ j : Fin n, |v j| ^ 2) := by
            simpa only [abs_mul] using
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |S i j|) (fun j ↦ |v j|)
        _ = (∑ j : Fin n, |S i j| ^ 2) * ‖v‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖S i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    have hS_sq : ‖S‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, |S i j| ^ 2 := by
      rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
      simp [Real.norm_eq_abs]
    calc ∑ i : Fin m, ‖(Matrix.toEuclideanLin S v) i‖ ^ 2
        ≤ ∑ i : Fin m, (∑ j : Fin n, |S i j| ^ 2) * ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (∑ i : Fin m, ∑ j : Fin n, |S i j| ^ 2) * ‖v‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ = (‖S‖ * ‖v‖) ^ 2 := by rw [← hS_sq]; ring
  nlinarith [norm_nonneg (Matrix.toEuclideanLin S v), mul_nonneg (norm_nonneg S) (norm_nonneg v)]

private lemma norm_transpose_mul_self_le_frobenius_mul {m n : ℕ}
    (S : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (Sᵀ * S)ᵀ v‖ ≤ ‖S‖ * ‖Matrix.toEuclideanLin S v‖ := by
  have hsym : (Sᵀ * S)ᵀ = Sᵀ * S := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hcomp : Matrix.toEuclideanLin (Sᵀ * S) v =
      Matrix.toEuclideanLin Sᵀ (Matrix.toEuclideanLin S v) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hsym, hcomp]
  exact (norm_toEuclideanLin_le_frobenius_mul Sᵀ _).trans_eq
    (by rw [Matrix.frobenius_norm_transpose])

private lemma exists_uniform_factor_elliptic_of_gammaZero_eq_zero {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)} (hbdd : Bornology.IsBounded Ω)
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {C_F : ℝ} (hCF : 0 < C_F)
    (hσ_bdd : ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M), ‖σ lam mu (rowVecToThin x 0)‖ ≤ C_F)
    (hσ_lip : ∀ x ∈ closure Ω, ∀ x' ∈ closure Ω, ∀ (lam : L) (mu : M),
      ‖σ lam mu (rowVecToThin x 0) - σ lam mu (rowVecToThin x' 0)‖ ≤ C_F * ‖x - x'‖)
    {γ₀ : SpatialVec N → SpatialVec N} {s : SpatialVec N → ℝ}
    (hglob : IsGlobalEllipticWith Ω σ γ₀ s) (hγ₀ : ∀ x ∈ closure Ω, γ₀ x = 0) :
    ∃ c₀ > 0, ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M),
      let v := (thinSplitEquiv N).symm (rowVecToThin (∇ s x) 0)
      c₀ ≤ ‖Matrix.toEuclideanLin (σ lam mu (rowVecToThin x 0)) v‖ ^ 2 := by
  rcases (closure Ω).eq_empty_or_nonempty with hempty | hne
  · exact ⟨1, zero_lt_one, fun x hx ↦ (hempty ▸ hx).elim⟩
  obtain ⟨hs_cd, hpt⟩ := isGlobalEllipticWith_iff.mp hglob
  let vFun : SpatialVec N → EuclideanSpace ℝ (Fin (N + 1)) :=
    fun x ↦ (thinSplitEquiv N).symm (rowVecToThin (∇ s x) 0)
  have hv_cont : ContinuousOn vFun (closure Ω) := by
    obtain ⟨U, hU_open, hsubU, hsU⟩ := isContDiffOnClosure_iff.mp hs_cd
    have hgrad_cont : ContinuousOn (∇ s) (closure Ω) := fun x hx ↦
      ((hsU.contDiffAt (hU_open.mem_nhds (hsubU hx))).gradient_right (m := 1)
        (by norm_num)).continuousAt.continuousWithinAt
    exact (thinSplitEquiv N).symm.continuous.comp_continuousOn
      (continuous_rowVecToThin.comp_continuousOn (hgrad_cont.prodMk continuousOn_const))
  have hopen_cover : ∀ x ∈ closure Ω, ∃ c_x > 0, ∃ r_x > 0,
      ∀ y ∈ closure Ω, dist y x < r_x → ∀ (lam : L) (mu : M),
        c_x ≤ ‖Matrix.toEuclideanLin (σ lam mu (rowVecToThin y 0)) (vFun y)‖ ^ 2 := by
    intro x hx; obtain ⟨c₀, hc₀, hb⟩ := hpt x hx
    let δ : ℝ := (c₀ / C_F) / 2
    have hδ : 0 < δ := half_pos (div_pos hc₀ hCF)
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousWithinAt_iff.mp (hv_cont x hx)
      (δ / (2 * C_F)) (div_pos hδ (by positivity))
    let r_x : ℝ := min r₁ (δ / (2 * C_F * (‖vFun x‖ + 1)))
    refine ⟨δ ^ 2, sq_pos_of_pos hδ, r_x, lt_min hr₁_pos (by positivity), fun y hy hd lam mu ↦ ?_⟩
    have hd2 : ‖y - x‖ < δ / (2 * C_F * (‖vFun x‖ + 1)) :=
      dist_eq_norm y x ▸ lt_of_lt_of_le hd (min_le_right _ _)
    have hv_diff : ‖vFun y - vFun x‖ < δ / (2 * C_F) :=
      dist_eq_norm (vFun y) (vFun x) ▸ hr₁ hy (lt_of_lt_of_le hd (min_le_left _ _))
    let Sx := σ lam mu (rowVecToThin x 0); let Sy := σ lam mu (rowVecToThin y 0)
    have hlow_x : 2 * δ ≤ ‖Matrix.toEuclideanLin Sx (vFun x)‖ := by
      have h1 := hb lam mu
      simp only [hγ₀ x hx, inner_zero_right, neg_zero] at h1
      have h2 : c₀ / C_F ≤ ‖Matrix.toEuclideanLin Sx (vFun x)‖ :=
        (div_le_iff₀' hCF).mpr (h1.trans ((norm_transpose_mul_self_le_frobenius_mul _ _).trans
          (mul_le_mul_of_nonneg_right (hσ_bdd x hx lam mu) (norm_nonneg _))))
      dsimp [δ]; linarith
    have herr1 : ‖Matrix.toEuclideanLin (Sx - Sy) (vFun x)‖ ≤ δ / 2 := by
      have hlip_xy : ‖Sx - Sy‖ ≤ C_F * ‖y - x‖ :=
        norm_sub_rev Sx Sy ▸ hσ_lip y hy x hx lam mu
      have hp : C_F * (‖vFun x‖ + 1) ≠ 0 := by positivity
      calc ‖Matrix.toEuclideanLin (Sx - Sy) (vFun x)‖
          ≤ ‖Sx - Sy‖ * ‖vFun x‖ := norm_toEuclideanLin_le_frobenius_mul _ _
        _ ≤ (C_F * ‖y - x‖) * (‖vFun x‖ + 1) :=
            mul_le_mul hlip_xy (by linarith) (norm_nonneg _) (by positivity)
        _ = (C_F * (‖vFun x‖ + 1)) * ‖y - x‖ := by ring
        _ ≤ (C_F * (‖vFun x‖ + 1)) * (δ / (2 * C_F * (‖vFun x‖ + 1))) :=
            mul_le_mul_of_nonneg_left hd2.le (by positivity)
        _ = (δ * (C_F * (‖vFun x‖ + 1))) / ((C_F * (‖vFun x‖ + 1)) * 2) := by ring
        _ = δ / 2 := by rw [← div_div, mul_div_cancel_right₀ _ hp]
    have herr2 : ‖Matrix.toEuclideanLin Sy (vFun x - vFun y)‖ ≤ δ / 2 := by
      calc ‖Matrix.toEuclideanLin Sy (vFun x - vFun y)‖
          ≤ ‖Sy‖ * ‖vFun x - vFun y‖ := norm_toEuclideanLin_le_frobenius_mul _ _
        _ ≤ C_F * (δ / (2 * C_F)) := by
            rw [norm_sub_rev (vFun x) (vFun y)]
            exact mul_le_mul (hσ_bdd y hy lam mu) hv_diff.le (norm_nonneg _) hCF.le
        _ = δ / 2 := by field_simp [hCF.ne']
    have hsplit : Matrix.toEuclideanLin Sx (vFun x) = Matrix.toEuclideanLin Sy (vFun y) +
        Matrix.toEuclideanLin (Sx - Sy) (vFun x) + Matrix.toEuclideanLin Sy (vFun x - vFun y) := by
      simp only [map_sub, LinearMap.sub_apply]; abel
    have htri : ‖Matrix.toEuclideanLin Sx (vFun x)‖ ≤ ‖Matrix.toEuclideanLin Sy (vFun y)‖ +
        ‖Matrix.toEuclideanLin (Sx - Sy) (vFun x)‖ +
        ‖Matrix.toEuclideanLin Sy (vFun x - vFun y)‖ := by
      have hn1 := norm_add_le (Matrix.toEuclideanLin Sy (vFun y) +
        Matrix.toEuclideanLin (Sx - Sy) (vFun x)) (Matrix.toEuclideanLin Sy (vFun x - vFun y))
      have hn2 := norm_add_le (Matrix.toEuclideanLin Sy (vFun y))
        (Matrix.toEuclideanLin (Sx - Sy) (vFun x))
      rw [hsplit]; linarith
    exact pow_le_pow_left₀ hδ.le (by linarith) 2
  choose! c_x hc_pos r_x hr_pos hball using hopen_cover
  obtain ⟨t, hts, hcov⟩ := hbdd.isCompact_closure.elim_nhds_subcover
    (fun x ↦ Metric.ball x (r_x x)) (fun x hx ↦ Metric.ball_mem_nhds x (hr_pos x hx))
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨x₁, hx₁t, _⟩ := mem_iUnion₂.mp (hcov hx₀); exact ⟨x₁, hx₁t⟩
  refine ⟨t.inf' ht_ne c_x, (Finset.lt_inf'_iff ht_ne).mpr fun x hxt ↦ hc_pos x (hts x hxt),
    fun y hy lam mu ↦ ?_⟩
  obtain ⟨x₁, hx₁t, hy_ball⟩ := mem_iUnion₂.mp (hcov hy)
  exact (Finset.inf'_le c_x hx₁t).trans (hball x₁ (hts x₁ hx₁t) y hy (mem_ball.mp hy_ball) lam mu)

/-- Quantitative rescaling and nonnegativity shift `\eqref{positive**}` of the ellipticity
potential `s` when `γ₀ = 0` on `closure Ω`. -/
theorem exists_scaled_potential_of_gammaZero_eq_zero {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)} (hbdd : Bornology.IsBounded Ω)
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    {γ₀ : SpatialVec N → SpatialVec N} {s : SpatialVec N → ℝ}
    (hglob : IsGlobalEllipticWith Ω σ γ₀ s) (hγ₀ : ∀ x ∈ closure Ω, γ₀ x = 0) :
    ∃ s₁ : SpatialVec N → ℝ, ∃ r₁ ∈ Ioo (0 : ℝ) 1,
      IsContDiffOnClosure 2 s₁ (closure Ω) ∧
      (∀ x ∈ closure Ω, 0 ≤ s₁ x) ∧
      (∀ x ∈ closure Ω, ∀ y ∈ Icc (-r₁) r₁, ∀ (lam : L) (mu : M),
        let v := (thinSplitEquiv N).symm (rowVecToThin (∇ s₁ x) 0)
        1 ≤ ⟪Matrix.toEuclideanLin
          ((σ lam mu (rowVecToThin x y))ᵀ * σ lam mu (rowVecToThin x y)) v, v⟫_ℝ) := by
  rcases (closure Ω).eq_empty_or_nonempty with hempty | _
  · refine ⟨fun _ ↦ 0, 1 / 2, ⟨by norm_num, by norm_num⟩,
      isContDiffOnClosure_of_contDiff contDiff_const _,
      fun x hx ↦ (hempty ▸ hx).elim, fun x hx ↦ (hempty ▸ hx).elim⟩
  obtain ⟨hCF, _, _, hbdd_coeff, hlip_coeff⟩ := isBellmanIsaacsRegular_iff.mp hreg
  have hmem0 : ∀ x ∈ closure Ω, rowVecToThin x 0 ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1) :=
    fun x hx ↦ by rw [mem_thinProd_iff]; simp only [rowVecToThin_apply]; exact ⟨hx, by norm_num⟩
  obtain ⟨c₀, hc₀, hquad0⟩ := exists_uniform_factor_elliptic_of_gammaZero_eq_zero hbdd hCF
    (fun x hx lam mu ↦ (hbdd_coeff _ (hmem0 x hx) lam mu).1)
    (fun x hx x' hx' lam mu ↦ by
      have hdist_x : ‖rowVecToThin x 0 - rowVecToThin x' 0‖ = ‖x - x'‖ := by
        have hsq : ‖rowVecToThin x 0 - rowVecToThin x' 0‖ ^ 2 = ‖x - x'‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; simp [rowVecToThin_apply]
        nlinarith [norm_nonneg (rowVecToThin x 0 - rowVecToThin x' 0), norm_nonneg (x - x')]
      simpa only [hdist_x] using (hlip_coeff _ (hmem0 x hx) _ (hmem0 x' hx') lam mu).1) hglob hγ₀
  obtain ⟨hs_cd, _⟩ := isGlobalEllipticWith_iff.mp hglob
  obtain ⟨U, hU_open, hsubU, hsU⟩ := isContDiffOnClosure_iff.mp hs_cd
  let v₀ : SpatialVec N → EuclideanSpace ℝ (Fin (N + 1)) :=
    fun x ↦ (thinSplitEquiv N).symm (rowVecToThin (∇ s x) 0)
  have hv₀_cont : ContinuousOn v₀ (closure Ω) := by
    have hgrad_cont : ContinuousOn (∇ s) (closure Ω) := fun x hx ↦
      ((hsU.contDiffAt (hU_open.mem_nhds (hsubU hx))).gradient_right (m := 1)
        (by norm_num)).continuousAt.continuousWithinAt
    exact (thinSplitEquiv N).symm.continuous.comp_continuousOn
      (continuous_rowVecToThin.comp_continuousOn (hgrad_cont.prodMk continuousOn_const))
  obtain ⟨M_v0, hMv0⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hv₀_cont
  let M_v : ℝ := max M_v0 1
  have hMv_pos : 0 < M_v := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨M_s0, hMs0⟩ :=
    hbdd.isCompact_closure.exists_bound_of_continuousOn (hsU.continuousOn.mono hsubU)
  let M_s : ℝ := max M_s0 0
  have hMs_nn : 0 ≤ M_s := le_max_right _ _
  let δ₀ : ℝ := Real.sqrt c₀ / 2
  have hδ₀ : 0 < δ₀ := half_pos (Real.sqrt_pos.mpr hc₀)
  let r₁ : ℝ := min (1 / 2 : ℝ) (δ₀ / (C_F * M_v))
  have hr₁_mem : r₁ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
  let κ : ℝ := 2 / Real.sqrt c₀
  have hκ : 0 < κ := div_pos zero_lt_two (Real.sqrt_pos.mpr hc₀)
  let s₁ : SpatialVec N → ℝ := fun x ↦ κ * (s x + M_s)
  have hs₁_cd : IsContDiffOnClosure 2 s₁ (closure Ω) :=
    isContDiffOnClosure_iff.mpr ⟨U, hU_open, hsubU, (hsU.add contDiffOn_const).const_smul κ⟩
  refine ⟨s₁, r₁, hr₁_mem, hs₁_cd, fun x hx ↦ ?_, fun x hx y hy lam mu ↦ ?_⟩
  · have habs : |s x| ≤ M_s :=
      (Real.norm_eq_abs _ ▸ hMs0 x hx).trans (le_max_left _ _)
    exact mul_nonneg hκ.le (by linarith [(abs_le.mp habs).1])
  · have hy1 : y ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [hr₁_mem.2, hy.1], by linarith [hr₁_mem.2, hy.2]⟩
    have hmemy : rowVecToThin x y ∈ thinProd (closure Ω) (Icc (-1 : ℝ) 1) := by
      rw [mem_thinProd_iff]; simp only [rowVecToThin_apply]; exact ⟨hx, hy1⟩
    have hdist_y : ‖rowVecToThin x y - rowVecToThin x 0‖ = |y| := by
      have hsq : ‖rowVecToThin x y - rowVecToThin x 0‖ ^ 2 = |y| ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp [rowVecToThin_apply, Real.norm_eq_abs]
      nlinarith [norm_nonneg (rowVecToThin x y - rowVecToThin x 0), abs_nonneg y]
    have hlip_y : ‖σ lam mu (rowVecToThin x y) - σ lam mu (rowVecToThin x 0)‖ ≤ C_F * |y| := by
      simpa only [hdist_y] using (hlip_coeff _ hmemy _ (hmem0 x hx) lam mu).1
    have herr : ‖Matrix.toEuclideanLin (σ lam mu (rowVecToThin x y)) (v₀ x) -
        Matrix.toEuclideanLin (σ lam mu (rowVecToThin x 0)) (v₀ x)‖ ≤ δ₀ := by
      rw [← LinearMap.sub_apply, ← map_sub]
      have hp : C_F * M_v ≠ 0 := by positivity
      calc ‖Matrix.toEuclideanLin (σ lam mu (rowVecToThin x y) -
              σ lam mu (rowVecToThin x 0)) (v₀ x)‖
          ≤ ‖σ lam mu (rowVecToThin x y) - σ lam mu (rowVecToThin x 0)‖ * ‖v₀ x‖ :=
            norm_toEuclideanLin_le_frobenius_mul _ _
        _ ≤ (C_F * |y|) * M_v :=
            mul_le_mul hlip_y ((hMv0 x hx).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
        _ = (C_F * M_v) * |y| := by ring
        _ ≤ (C_F * M_v) * (δ₀ / (C_F * M_v)) :=
            mul_le_mul_of_nonneg_left ((abs_le.mpr hy).trans (min_le_right _ _)) (by positivity)
        _ = δ₀ := mul_div_cancel₀ _ hp
    have hlow0 : 2 * δ₀ ≤ ‖Matrix.toEuclideanLin (σ lam mu (rowVecToThin x 0)) (v₀ x)‖ := by
      have hsq := hquad0 x hx lam mu; dsimp only at hsq
      have h2 := Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq⟩; dsimp [δ₀]; linarith
    have hlowy : δ₀ ≤ ‖Matrix.toEuclideanLin (σ lam mu (rowVecToThin x y)) (v₀ x)‖ := by
      have htri := norm_add_le (Matrix.toEuclideanLin (σ lam mu (rowVecToThin x y)) (v₀ x))
        (Matrix.toEuclideanLin (σ lam mu (rowVecToThin x 0)) (v₀ x) -
          Matrix.toEuclideanLin (σ lam mu (rowVecToThin x y)) (v₀ x))
      rw [add_sub_cancel, norm_sub_rev] at htri; linarith
    have hgrad_s1 : ∇ s₁ x = κ • ∇ s x := by
      have hdiff_s : DifferentiableAt ℝ s x :=
        (hsU.contDiffAt (hU_open.mem_nhds (hsubU hx))).differentiableAt (by norm_num)
      have hs1_eq : s₁ = κ • s + fun _ ↦ κ * M_s := by ext z; dsimp [s₁]; ring
      rw [hs1_eq, TauCeti.gradient_add (hdiff_s.const_smul κ) (differentiableAt_const _),
        TauCeti.gradient_const_smul, RCLike.conj_to_real,
        (hasGradientAt_const x (κ * M_s)).gradient, add_zero]
    have hv_eq : (thinSplitEquiv N).symm (rowVecToThin (∇ s₁ x) 0) = κ • v₀ x := by
      apply WithLp.ofLp_injective 2; ext j
      rw [thinSplitEquiv_rowVecToThin_symm, hgrad_s1]
      refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [v₀]
    dsimp only
    rw [hv_eq, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      ← norm_sq_toEuclideanLin_eq_inner_transpose_mul]
    have hsq_y : c₀ / 4 ≤ ‖Matrix.toEuclideanLin (σ lam mu (rowVecToThin x y)) (v₀ x)‖ ^ 2 := by
      have h1 : δ₀ ^ 2 = c₀ / 4 := by
        dsimp [δ₀]; rw [div_pow, Real.sq_sqrt hc₀.le]; norm_num
      nlinarith [pow_le_pow_left₀ hδ₀.le hlowy 2]
    have hκ_sq : κ ^ 2 * (c₀ / 4) = 1 := by
      dsimp [κ]; rw [div_pow, Real.sq_sqrt hc₀.le]; field_simp [hc₀.ne']; norm_num
    nlinarith [sq_nonneg κ]

end PotentialScaling

end Papers.arxiv_2604_05578
