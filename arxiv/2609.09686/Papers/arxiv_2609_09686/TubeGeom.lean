module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Diao, "Counterexamples for BFGS-type
   methods under arbitrary strong Wolfe constants", arXiv:2609.09686,
   https://arxiv.org/abs/2609.09686v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09686.Orbit
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Fermi Coordinates and Tubular Neighborhood Geometry

Formalization of Fermi coordinate frames, vertex disks, segment strips, meeting collars, and the
quantitative separation and corner-overlap properties of the tubular neighborhood `tubeDomain δ`
(`\label{sec:orbit-tube}`, Section 3.4, plus boundary wedge refinement lines 1010–1012) of
Rui Diao, *Counterexamples for BFGS-type methods under arbitrary strong Wolfe constants*
(`main.tex`, `arXiv:2609.09686`).

## Main declarations

- **Fermi coordinates**: `fermiTau`, `fermiN`, `fromFermi`, `contDiff_fermiTau`,
  `contDiff_fermiN`, `hasGradientAt_fermiTau`, `hasGradientAt_fermiN`,
  `norm_sq_sub_orbitPt_eq`, `norm_sq_sub_orbitPt_succ_eq`.
- **Tubular pieces**: `vertexDisk`, `segStrip`, `openSegStrip`, `meetingCollar`, `tubeDomain`,
  `tubeDomain_eq_open_cover`, `isOpen_tubeDomain`, `orbitPolyline_subset_tubeDomain`.
- **Closure separation & local finiteness**: `disjoint_closure_segStrip`,
  `disjoint_closure_vertexDisk_segStrip`, `disjoint_closure_vertexDisk`,
  `ball_meets_at_most_two_strips_one_disk`, `exists_ball_meets_only_containing_closures`.
- **Corner-collar containment**: `vertexDisk_subset_corner_wedge`,
  `segStrip_inter_succ_subset_corner_wedge`, `meetingCollar_inter_segStrip_pred`,
  `meetingCollar_inter_segStrip`, `closure_segStrip_inter_succ_not_mem_tubeDomain_subset_wedge`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.09686`, Section 3.4
`\label{sec:orbit-tube}`, lines 379–496, and lines 1010–1012):
- `\label{eq:delta}`, `\label{eq:Ckrest}`:
  `fermiTau`, `fermiN`, `fromFermi`, `vertexDisk`, `segStrip`, `openSegStrip`, `meetingCollar`,
  `tubeDomain`, `dist_ge_of_mem_closure_segStrip`, `dist_ge_of_mem_closure_vertexDisk_segStrip`,
  `dist_ge_of_mem_closure_vertexDisk`, `ball_meets_at_most_two_strips_one_disk`,
  `exists_ball_meets_only_containing_closures`, `vertexDisk_subset_corner_wedge`,
  `segStrip_inter_succ_subset_corner_wedge`, `meetingCollar_inter_segStrip_pred`,
  `meetingCollar_inter_segStrip`, `closure_segStrip_inter_succ_not_mem_tubeDomain_subset_wedge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09686

noncomputable section

open Filter Set
open scoped ContDiff Topology

/-! ### 1. Fermi Coordinates -/

/-- Axial Fermi coordinate `τ_k(x) = ⟨x - x_k, s_k⟩` along segment `k`. -/
def fermiTau (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  inner ℝ (x - orbitPt k) (stepDir k)

/-- Definitional unfolding of `fermiTau`. -/
theorem fermiTau_def (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    fermiTau k x = inner ℝ (x - orbitPt k) (stepDir k) := by rw [fermiTau]

/-- Transverse Fermi coordinate `n_k(x) = ⟨x - x_k, ν_k⟩` along segment `k`. -/
def fermiN (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  inner ℝ (x - orbitPt k) (normalDir k)

/-- Definitional unfolding of `fermiN`. -/
theorem fermiN_def (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    fermiN k x = inner ℝ (x - orbitPt k) (normalDir k) := by rw [fermiN]

/-- Reconstruct a point in `EuclideanSpace ℝ (Fin 2)` from its Fermi coordinates `(τ, n)`
along segment `k`: `x_k + τ s_k + n ν_k`. -/
def fromFermi (k : ℕ) (τ n : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  orbitPt k + τ • stepDir k + n • normalDir k

/-- Definitional unfolding of `fromFermi`. -/
theorem fromFermi_def (k : ℕ) (τ n : ℝ) :
    fromFermi k τ n = orbitPt k + τ • stepDir k + n • normalDir k := by rw [fromFermi]

/-- Fermi coordinate reconstruction identity `x_k + τ_k(x) s_k + n_k(x) ν_k = x`. -/
theorem fromFermi_fermiTau_fermiN (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    fromFermi k (fermiTau k x) (fermiN k x) = x := by
  have hortho : ∀ u : EuclideanSpace ℝ (Fin 2),
      inner ℝ u (stepDir k) • stepDir k + inner ℝ u (normalDir k) • normalDir k = u := by
    intro u
    ext i
    have hcs := Real.cos_sq_add_sin_sq (headingAngle k)
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, inner_vec2, stepDir_def, normalDir_def, quarterTurn_mkVec2, mkVec2_zero,
        mkVec2_one]
    · linear_combination (u 0) * hcs
    · linear_combination (u 1) * hcs
  rw [fromFermi_def, fermiTau_def, fermiN_def, add_assoc, hortho (x - orbitPt k), add_sub_cancel]

@[simp]
theorem fermiTau_fromFermi (k : ℕ) (τ n : ℝ) : fermiTau k (fromFermi k τ n) = τ := by
  rw [fermiTau_def, fromFermi_def, add_assoc, add_sub_cancel_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_stepDir,
    one_pow, mul_one, inner_normalDir_stepDir, mul_zero, add_zero]

@[simp]
theorem fermiN_fromFermi (k : ℕ) (τ n : ℝ) : fermiN k (fromFermi k τ n) = n := by
  rw [fermiN_def, fromFermi_def, add_assoc, add_sub_cancel_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, inner_stepDir_normalDir, mul_zero, zero_add,
    real_inner_self_eq_norm_sq, norm_normalDir, one_pow, mul_one]

@[simp] theorem fermiTau_orbitPt (k : ℕ) : fermiTau k (orbitPt k) = 0 := by
  rw [fermiTau_def, sub_self, inner_zero_left]

@[simp] theorem fermiN_orbitPt (k : ℕ) : fermiN k (orbitPt k) = 0 := by
  rw [fermiN_def, sub_self, inner_zero_left]

/-- Axial Fermi coordinate at `x_{k+1}` along segment `k` is `1`. -/
theorem fermiTau_orbitPt_succ (k : ℕ) : fermiTau k (orbitPt (k + 1)) = 1 := by
  rw [fermiTau_def, orbitPt_succ, add_sub_cancel_left, real_inner_self_eq_norm_sq, norm_stepDir,
    one_pow]

/-- Transverse Fermi coordinate at `x_{k+1}` along segment `k` is `0`. -/
theorem fermiN_orbitPt_succ (k : ℕ) : fermiN k (orbitPt (k + 1)) = 0 := by
  rw [fermiN_def, orbitPt_succ, add_sub_cancel_left, inner_stepDir_normalDir]

private lemma norm_sq_lincomb_frame (k : ℕ) (a b : ℝ) :
    ‖a • stepDir k + b • normalDir k‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_stepDir_normalDir,
    inner_normalDir_stepDir, mul_zero, add_zero, zero_add]
  simp only [real_inner_self_eq_norm_sq, norm_stepDir, norm_normalDir]
  ring

/-- Squared Euclidean distance to `x_k` in Fermi coordinates: `‖x - x_k‖² = τ_k(x)² + n_k(x)²`. -/
theorem norm_sq_sub_orbitPt_eq (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x - orbitPt k‖ ^ 2 = fermiTau k x ^ 2 + fermiN k x ^ 2 := by
  have hx : x - orbitPt k = fermiTau k x • stepDir k + fermiN k x • normalDir k := by
    conv_lhs => rw [← fromFermi_fermiTau_fermiN k x]
    rw [fromFermi_def, add_assoc, add_sub_cancel_left]
  rw [hx, norm_sq_lincomb_frame]

/-- Squared Euclidean distance to `x_{k+1}` in Fermi coordinates of segment `k`:
`‖x - x_{k+1}‖² = (τ_k(x) - 1)² + n_k(x)²`. -/
theorem norm_sq_sub_orbitPt_succ_eq (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x - orbitPt (k + 1)‖ ^ 2 = (fermiTau k x - 1) ^ 2 + fermiN k x ^ 2 := by
  have hx : x - orbitPt (k + 1) =
      (fermiTau k x - 1) • stepDir k + fermiN k x • normalDir k := by
    rw [orbitPt_succ]
    conv_lhs => lhs; rw [← fromFermi_fermiTau_fermiN k x]
    rw [fromFermi_def, sub_smul, one_smul]; abel
  rw [hx, norm_sq_lincomb_frame]

private lemma contDiff_inner_sub_const {n : WithTop ℕ∞} (c v : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ (x - c) v) :=
  (contDiff_id.sub contDiff_const).inner ℝ contDiff_const

private lemma hasGradientAt_inner_sub_const (c v x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ (y - c) v) v x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) v
  have hL : (fun y : EuclideanSpace ℝ (Fin 2) ↦ inner ℝ (y - c) v) = fun y ↦ L (y - c) := by
    ext y; simp [L, real_inner_comm]
  rw [hL]
  have hcomp : HasFDerivAt (fun y ↦ L (y - c)) (L.comp (ContinuousLinearMap.id ℝ _)) x :=
    (L.hasFDerivAt (x := x - c)).comp x ((hasFDerivAt_id x).sub_const c)
  simpa [L, ContinuousLinearMap.comp_id] using hcomp

/-- Smoothness (`ContDiff ℝ n`) of `fermiTau k`. -/
theorem contDiff_fermiTau (k : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (fermiTau k) := by
  have heq : fermiTau k = fun x ↦ inner ℝ (x - orbitPt k) (stepDir k) :=
    funext fun x ↦ fermiTau_def k x
  rw [heq]
  exact contDiff_inner_sub_const (orbitPt k) (stepDir k)

/-- Smoothness (`ContDiff ℝ n`) of `fermiN k`. -/
theorem contDiff_fermiN (k : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (fermiN k) := by
  have heq : fermiN k = fun x ↦ inner ℝ (x - orbitPt k) (normalDir k) :=
    funext fun x ↦ fermiN_def k x
  rw [heq]
  exact contDiff_inner_sub_const (orbitPt k) (normalDir k)

/-- Continuity of `fermiTau k`. -/
theorem continuous_fermiTau (k : ℕ) : Continuous (fermiTau k) :=
  (contDiff_fermiTau k (n := 1)).continuous

/-- Continuity of `fermiN k`. -/
theorem continuous_fermiN (k : ℕ) : Continuous (fermiN k) :=
  (contDiff_fermiN k (n := 1)).continuous

/-- The gradient of `fermiTau k` at every `x` is `stepDir k`. -/
theorem hasGradientAt_fermiTau (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fermiTau k) (stepDir k) x :=
  hasGradientAt_inner_sub_const (orbitPt k) (stepDir k) x

/-- The gradient of `fermiN k` at every `x` is `normalDir k`. -/
theorem hasGradientAt_fermiN (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fermiN k) (normalDir k) x :=
  hasGradientAt_inner_sub_const (orbitPt k) (normalDir k) x

/-! ### 2. Tubular Pieces and Open Cover -/

/-- Open vertex disk `B_k = B(x_k, δ)` around `x_k`. -/
def vertexDisk (δ : ℝ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball (orbitPt k) δ

/-- Definitional unfolding of `vertexDisk`. -/
theorem vertexDisk_def (δ : ℝ) (k : ℕ) : vertexDisk δ k = Metric.ball (orbitPt k) δ := by
  rw [vertexDisk]

/-- Membership characterization for `vertexDisk`. -/
theorem mem_vertexDisk_iff (δ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ vertexDisk δ k ↔ ‖x - orbitPt k‖ < δ := by
  rw [vertexDisk_def, Metric.mem_ball, dist_eq_norm]

/-- Segment strip `S_k` of half-width `δ` (`S_0` extends backward to `-δ`). -/
def segStrip (δ : ℝ) : ℕ → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {x | fermiTau 0 x ∈ Set.Ioc (-δ) 1 ∧ |fermiN 0 x| < δ}
  | k + 1 => {x | fermiTau (k + 1) x ∈ Set.Icc 0 1 ∧ |fermiN (k + 1) x| < δ}

/-- Definitional unfolding of `segStrip δ 0`. -/
theorem segStrip_zero_def (δ : ℝ) :
    segStrip δ 0 = {x | fermiTau 0 x ∈ Set.Ioc (-δ) 1 ∧ |fermiN 0 x| < δ} := by
  rw [segStrip]

/-- Definitional unfolding of `segStrip δ (k + 1)`. -/
theorem segStrip_succ_def (δ : ℝ) (k : ℕ) :
    segStrip δ (k + 1) = {x | fermiTau (k + 1) x ∈ Set.Icc 0 1 ∧ |fermiN (k + 1) x| < δ} := by
  rw [segStrip]

/-- Membership characterization for `segStrip δ 0`. -/
theorem mem_segStrip_zero_iff (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ segStrip δ 0 ↔ fermiTau 0 x ∈ Set.Ioc (-δ) 1 ∧ |fermiN 0 x| < δ := by
  rw [segStrip_zero_def]; rfl

/-- Membership characterization for `segStrip δ (k + 1)`. -/
theorem mem_segStrip_succ_iff (δ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ segStrip δ (k + 1) ↔ fermiTau (k + 1) x ∈ Set.Icc 0 1 ∧ |fermiN (k + 1) x| < δ := by
  rw [segStrip_succ_def]; rfl

/-- Open interior strip `S_k^∘` obtained by replacing closed axial endpoints with open ones. -/
def openSegStrip (δ : ℝ) : ℕ → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {x | fermiTau 0 x ∈ Set.Ioo (-δ) 1 ∧ |fermiN 0 x| < δ}
  | k + 1 => {x | fermiTau (k + 1) x ∈ Set.Ioo 0 1 ∧ |fermiN (k + 1) x| < δ}

/-- Definitional unfolding of `openSegStrip δ 0`. -/
theorem openSegStrip_zero_def (δ : ℝ) :
    openSegStrip δ 0 = {x | fermiTau 0 x ∈ Set.Ioo (-δ) 1 ∧ |fermiN 0 x| < δ} := by
  rw [openSegStrip]

/-- Definitional unfolding of `openSegStrip δ (k + 1)`. -/
theorem openSegStrip_succ_def (δ : ℝ) (k : ℕ) :
    openSegStrip δ (k + 1) = {x | fermiTau (k + 1) x ∈ Set.Ioo 0 1 ∧ |fermiN (k + 1) x| < δ} := by
  rw [openSegStrip]

/-- Membership characterization for `openSegStrip δ 0`. -/
theorem mem_openSegStrip_zero_iff (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ openSegStrip δ 0 ↔ fermiTau 0 x ∈ Set.Ioo (-δ) 1 ∧ |fermiN 0 x| < δ := by
  rw [openSegStrip_zero_def]; rfl

/-- Membership characterization for `openSegStrip δ (k + 1)`. -/
theorem mem_openSegStrip_succ_iff (δ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ openSegStrip δ (k + 1) ↔ fermiTau (k + 1) x ∈ Set.Ioo 0 1 ∧ |fermiN (k + 1) x| < δ := by
  rw [openSegStrip_succ_def]; rfl

/-- Meeting collar region `C_k` around vertex `x_k` (`k ≥ 1`). -/
def meetingCollar (δ : ℝ) (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p ∈ segStrip δ (k - 1) | 1 - δ ≤ fermiTau (k - 1) p} ∪
    {p ∈ segStrip δ k | fermiTau k p ≤ δ}

/-- Definitional unfolding of `meetingCollar`. -/
theorem meetingCollar_def (δ : ℝ) (k : ℕ) :
    meetingCollar δ k =
      {p ∈ segStrip δ (k - 1) | 1 - δ ≤ fermiTau (k - 1) p} ∪
        {p ∈ segStrip δ k | fermiTau k p ≤ δ} := by rw [meetingCollar]

/-- Total tubular neighborhood `U = (⋃_{k ≥ 1} B_k) ∪ (⋃_{k ≥ 0} S_k)`. -/
def tubeDomain (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (⋃ k ≥ 1, vertexDisk δ k) ∪ (⋃ k : ℕ, segStrip δ k)

/-- Definitional unfolding of `tubeDomain`. -/
theorem tubeDomain_def (δ : ℝ) :
    tubeDomain δ = (⋃ k ≥ 1, vertexDisk δ k) ∪ (⋃ k : ℕ, segStrip δ k) := by rw [tubeDomain]

/-- Every vertex disk `B_k` with `k ≥ 1` is contained in `tubeDomain δ`. -/
theorem vertexDisk_subset_tubeDomain {δ : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    vertexDisk δ k ⊆ tubeDomain δ :=
  fun _ hx ↦ Or.inl (Set.mem_iUnion₂.mpr ⟨k, hk, hx⟩)

/-- Every segment strip `S_k` is contained in `tubeDomain δ`. -/
theorem segStrip_subset_tubeDomain (δ : ℝ) (k : ℕ) : segStrip δ k ⊆ tubeDomain δ :=
  fun _ hx ↦ Or.inr (Set.mem_iUnion.mpr ⟨k, hx⟩)

/-- Every open interior strip `openSegStrip δ k` is contained in `segStrip δ k`. -/
theorem openSegStrip_subset_segStrip (δ : ℝ) (k : ℕ) : openSegStrip δ k ⊆ segStrip δ k := by
  cases k with
  | zero => exact fun x hx ↦ ⟨⟨hx.1.1, hx.1.2.le⟩, hx.2⟩
  | succ m => exact fun x hx ↦ ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2⟩

private lemma add_smul_stepDir_mem_segStrip {δ τ : ℝ} (hδ : 0 < δ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (j : ℕ) : orbitPt j + τ • stepDir j ∈ segStrip δ j := by
  have hN0 : fermiN j (orbitPt j + τ • stepDir j) = 0 := by
    rw [fermiN_def, add_sub_cancel_left, real_inner_smul_left, inner_stepDir_normalDir, mul_zero]
  have htau : fermiTau j (orbitPt j + τ • stepDir j) = τ := by
    rw [fermiTau_def, add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_stepDir, one_pow, mul_one]
  cases j with
  | zero => rw [mem_segStrip_zero_iff, htau, hN0, abs_zero]; exact ⟨⟨by linarith, hτ1⟩, hδ⟩
  | succ m => rw [mem_segStrip_succ_iff, htau, hN0, abs_zero]; exact ⟨⟨hτ0, hτ1⟩, hδ⟩

/-- Every open interior strip `openSegStrip δ k` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_openSegStrip (δ : ℝ) (k : ℕ) : IsOpen (openSegStrip δ k) := by
  have hN : IsOpen {x : EuclideanSpace ℝ (Fin 2) | |fermiN k x| < δ} := by
    have heq : {x : EuclideanSpace ℝ (Fin 2) | |fermiN k x| < δ} =
        fermiN k ⁻¹' Set.Ioo (-δ) δ := by ext x; simp [abs_lt]
    rw [heq]; exact isOpen_Ioo.preimage (continuous_fermiN k)
  cases k with
  | zero => rw [openSegStrip_zero_def]; exact (isOpen_Ioo.preimage (continuous_fermiTau 0)).inter hN
  | succ m =>
    rw [openSegStrip_succ_def]
    exact (isOpen_Ioo.preimage (continuous_fermiTau (m + 1))).inter hN

private lemma abs_lt_sq_lt {x δ : ℝ} (hx : |x| < δ) : x ^ 2 < δ ^ 2 :=
  sq_lt_sq' (abs_lt.mp hx).1 (abs_lt.mp hx).2

/-- Open cover representation of `tubeDomain δ` for `0 < δ`: replacing `segStrip` by
`openSegStrip` leaves the union with the vertex disks unchanged. -/
theorem tubeDomain_eq_open_cover {δ : ℝ} (hδ : 0 < δ) :
    tubeDomain δ = (⋃ k ≥ 1, vertexDisk δ k) ∪ (⋃ k : ℕ, openSegStrip δ k) := by
  apply Set.Subset.antisymm
  · rintro x (hx | hx)
    · exact Or.inl hx
    · rw [Set.mem_iUnion] at hx; rcases hx with ⟨k, hk⟩
      cases k with
      | zero =>
        rw [mem_segStrip_zero_iff] at hk
        rcases lt_or_eq_of_le hk.1.2 with hlt | heq
        · exact Or.inr (Set.mem_iUnion.mpr ⟨0, ⟨hk.1.1, hlt⟩, hk.2⟩)
        · left; refine Set.mem_iUnion₂.mpr ⟨1, le_rfl, ?_⟩
          rw [mem_vertexDisk_iff, ← sq_lt_sq₀ (norm_nonneg _) hδ.le,
            norm_sq_sub_orbitPt_succ_eq 0 x, heq, sub_self, zero_pow two_ne_zero, zero_add]
          exact abs_lt_sq_lt hk.2
      | succ m =>
        rw [mem_segStrip_succ_iff] at hk
        rcases eq_or_lt_of_le hk.1.1 with heq0 | hgt0
        · left; refine Set.mem_iUnion₂.mpr ⟨m + 1, Nat.succ_pos m, ?_⟩
          rw [mem_vertexDisk_iff, ← sq_lt_sq₀ (norm_nonneg _) hδ.le,
            norm_sq_sub_orbitPt_eq (m + 1) x, ← heq0, zero_pow two_ne_zero, zero_add]
          exact abs_lt_sq_lt hk.2
        · rcases lt_or_eq_of_le hk.1.2 with hlt1 | heq1
          · exact Or.inr (Set.mem_iUnion.mpr ⟨m + 1, ⟨hgt0, hlt1⟩, hk.2⟩)
          · left; refine Set.mem_iUnion₂.mpr ⟨m + 2, by omega, ?_⟩
            rw [mem_vertexDisk_iff, ← sq_lt_sq₀ (norm_nonneg _) hδ.le,
              norm_sq_sub_orbitPt_succ_eq (m + 1) x, heq1, sub_self, zero_pow two_ne_zero,
              zero_add]
            exact abs_lt_sq_lt hk.2
  · rintro x (hx | hx)
    · exact Or.inl hx
    · rw [Set.mem_iUnion] at hx; rcases hx with ⟨k, hk⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, openSegStrip_subset_segStrip δ k hk⟩)

/-- The tubular domain `tubeDomain δ` is open. -/
theorem isOpen_tubeDomain (δ : ℝ) : IsOpen (tubeDomain δ) := by
  by_cases hδ : 0 < δ
  · rw [tubeDomain_eq_open_cover hδ]
    exact (isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball).union
      (isOpen_iUnion fun k ↦ isOpen_openSegStrip δ k)
  · have hempty : tubeDomain δ = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      rintro (hx | hx)
      · rcases Set.mem_iUnion₂.mp hx with ⟨k, _, hk⟩
        rw [mem_vertexDisk_iff] at hk; linarith [norm_nonneg (x - orbitPt k)]
      · rcases Set.mem_iUnion.mp hx with ⟨k, hk⟩
        cases k with
        | zero => linarith [abs_nonneg (fermiN 0 x), (mem_segStrip_zero_iff δ x).mp hk |>.2]
        | succ m => linarith [abs_nonneg (fermiN (m + 1) x),
            (mem_segStrip_succ_iff δ m x).mp hk |>.2]
    rw [hempty]; exact isOpen_empty

/-- The orbit polyline `P` is contained in `tubeDomain δ` whenever `0 < δ`. -/
theorem orbitPolyline_subset_tubeDomain {δ : ℝ} (hδ : 0 < δ) : orbitPolyline ⊆ tubeDomain δ := by
  intro x hx
  rw [mem_orbitPolyline_iff] at hx
  rcases hx with ⟨k, hk⟩
  rw [mem_orbitSegment_iff] at hk
  rcases hk with ⟨τ, hτ, rfl⟩
  exact segStrip_subset_tubeDomain δ k (add_smul_stepDir_mem_segStrip hδ hτ.1 hτ.2 k)

/-! ### 3. Separation of Closures and Local Finiteness -/

private lemma two_mul_sqrt_two_le_three : 2 * Real.sqrt 2 ≤ 3 := by
  rw [← sq_le_sq₀ (by positivity) (by norm_num)]; norm_num [mul_pow]

private lemma le_sqrt_two_mul {δ x : ℝ} (hδ : 0 ≤ δ) (hx : x ≤ δ) : x ≤ Real.sqrt 2 * δ := by
  have h1 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  exact hx.trans (by simpa using mul_le_mul_of_nonneg_right h1 hδ)

/-- Closed-strip coordinate bounds satisfied by any point in `closure (segStrip δ j)`. -/
theorem closure_segStrip_bounds {δ : ℝ} {j : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure (segStrip δ j)) :
    (j = 0 → -δ ≤ fermiTau 0 x) ∧ (1 ≤ j → 0 ≤ fermiTau j x) ∧
      fermiTau j x ≤ 1 ∧ |fermiN j x| ≤ δ := by
  have hclosed_N : IsClosed {y : EuclideanSpace ℝ (Fin 2) | |fermiN j y| ≤ δ} := by
    have heq : {y : EuclideanSpace ℝ (Fin 2) | |fermiN j y| ≤ δ} =
        fermiN j ⁻¹' Set.Icc (-δ) δ := by ext y; simp [abs_le]
    rw [heq]; exact isClosed_Icc.preimage (continuous_fermiN j)
  cases j with
  | zero =>
    have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin 2) |
        fermiTau 0 y ∈ Set.Icc (-δ) 1 ∧ |fermiN 0 y| ≤ δ} :=
      (isClosed_Icc.preimage (continuous_fermiTau 0)).inter hclosed_N
    have hsub : segStrip δ 0 ⊆
        {y : EuclideanSpace ℝ (Fin 2) | fermiTau 0 y ∈ Set.Icc (-δ) 1 ∧ |fermiN 0 y| ≤ δ} :=
      fun y hy ↦ by
        rw [mem_segStrip_zero_iff] at hy
        exact ⟨⟨hy.1.1.le, hy.1.2⟩, hy.2.le⟩
    have hmem := closure_minimal hsub hclosed hx
    exact ⟨fun _ ↦ hmem.1.1, fun h0 ↦ absurd h0 (by omega), hmem.1.2, hmem.2⟩
  | succ m =>
    have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin 2) |
        fermiTau (m + 1) y ∈ Set.Icc 0 1 ∧ |fermiN (m + 1) y| ≤ δ} :=
      (isClosed_Icc.preimage (continuous_fermiTau (m + 1))).inter hclosed_N
    have hsub : segStrip δ (m + 1) ⊆
        {y | fermiTau (m + 1) y ∈ Set.Icc 0 1 ∧ |fermiN (m + 1) y| ≤ δ} :=
      fun y hy ↦ by
        rw [mem_segStrip_succ_iff] at hy
        exact ⟨hy.1, hy.2.le⟩
    have hmem := closure_minimal hsub hclosed hx
    exact ⟨fun h0 ↦ absurd h0 (by omega), fun _ ↦ hmem.1.1, hmem.1.2, hmem.2⟩

/-- Closed-disk radius bound `‖x - orbitPt k‖ ≤ δ` for `x ∈ closure (vertexDisk δ k)`. -/
theorem norm_sub_orbitPt_le_of_mem_closure_vertexDisk {δ : ℝ} {k : ℕ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure (vertexDisk δ k)) :
    ‖x - orbitPt k‖ ≤ δ := by
  rw [vertexDisk_def] at hx
  have hmem := Metric.closure_ball_subset_closedBall hx
  rwa [Metric.mem_closedBall, dist_eq_norm] at hmem

private lemma exists_generator_closure_segStrip {δ : ℝ} {j : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure (segStrip δ j)) :
    ∃ z ∈ orbitSegment j, ‖x - z‖ ≤ Real.sqrt 2 * δ := by
  obtain ⟨h0, h1, hle1, hN⟩ := closure_segStrip_bounds hx
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hN
  cases j with
  | zero =>
    by_cases hτ : 0 ≤ fermiTau 0 x
    · refine ⟨orbitPt 0 + fermiTau 0 x • stepDir 0,
        (mem_orbitSegment_iff 0 _).mpr ⟨fermiTau 0 x, ⟨hτ, hle1⟩, rfl⟩, ?_⟩
      have hdiff : x - (orbitPt 0 + fermiTau 0 x • stepDir 0) = fermiN 0 x • normalDir 0 := by
        conv_lhs => lhs; rw [← fromFermi_fermiTau_fermiN 0 x]
        rw [fromFermi_def]; abel
      rw [hdiff, norm_smul, norm_normalDir, mul_one, Real.norm_eq_abs]
      exact le_sqrt_two_mul hδ0 hN
    · refine ⟨orbitPt 0, orbitPt_mem_orbitSegment 0, ?_⟩
      have hlt0 : fermiTau 0 x < 0 := not_le.mp hτ
      have hneg : -δ ≤ fermiTau 0 x := h0 rfl
      have hsq : ‖x - orbitPt 0‖ ^ 2 ≤ (Real.sqrt 2 * δ) ^ 2 := by
        rw [norm_sq_sub_orbitPt_eq, mul_pow, Real.sq_sqrt (by norm_num)]
        have hτ_sq : fermiTau 0 x ^ 2 ≤ δ ^ 2 := by nlinarith
        have hN_sq : fermiN 0 x ^ 2 ≤ δ ^ 2 := by nlinarith [abs_le.mp hN]
        linarith
      rwa [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  | succ m =>
    refine ⟨orbitPt (m + 1) + fermiTau (m + 1) x • stepDir (m + 1),
      (mem_orbitSegment_iff (m + 1) _).mpr
        ⟨fermiTau (m + 1) x, ⟨h1 (Nat.succ_pos m), hle1⟩, rfl⟩,
      ?_⟩
    have hdiff : x - (orbitPt (m + 1) + fermiTau (m + 1) x • stepDir (m + 1)) =
        fermiN (m + 1) x • normalDir (m + 1) := by
      conv_lhs => lhs; rw [← fromFermi_fermiTau_fermiN (m + 1) x]
      rw [fromFermi_def]; abel
    rw [hdiff, norm_smul, norm_normalDir, mul_one, Real.norm_eq_abs]
    exact le_sqrt_two_mul hδ0 hN

private lemma dist_ge_of_generators {δ : ℝ} {x y z₁ z₂ : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x - z₁‖ ≤ Real.sqrt 2 * δ) (hy : ‖y - z₂‖ ≤ Real.sqrt 2 * δ)
    (hsep : 1 ≤ ‖z₂ - z₁‖) :
    1 - 3 * δ ≤ ‖x - y‖ := by
  have hδ0 : 0 ≤ δ :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hx) (Real.sqrt_pos.mpr (by norm_num))
  have htri : ‖z₂ - z₁‖ ≤ ‖y - z₂‖ + ‖x - y‖ + ‖x - z₁‖ := by
    have heq : z₂ - z₁ = (z₂ - y) + (y - x) + (x - z₁) := by abel
    calc
      ‖z₂ - z₁‖ = ‖(z₂ - y) + (y - x) + (x - z₁)‖ := by rw [heq]
      _ ≤ ‖(z₂ - y) + (y - x)‖ + ‖x - z₁‖ := norm_add_le _ _
      _ ≤ (‖z₂ - y‖ + ‖y - x‖) + ‖x - z₁‖ := by gcongr; exact norm_add_le _ _
      _ = ‖y - z₂‖ + ‖x - y‖ + ‖x - z₁‖ := by rw [norm_sub_rev z₂ y, norm_sub_rev y x]
  have h3 : 2 * Real.sqrt 2 * δ ≤ 3 * δ :=
    mul_le_mul_of_nonneg_right two_mul_sqrt_two_le_three hδ0
  linarith

/-- Quantitative separation `1 - 3δ ≤ ‖x - y‖` for non-adjacent closed strips `|i - j| ≥ 2`. -/
theorem dist_ge_of_mem_closure_segStrip {δ : ℝ} {i j : ℕ}
    (hij : 2 ≤ Int.natAbs ((i : ℤ) - j)) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure (segStrip δ i)) (hy : y ∈ closure (segStrip δ j)) :
    1 - 3 * δ ≤ ‖x - y‖ := by
  obtain ⟨z₁, hz₁, hx₁⟩ := exists_generator_closure_segStrip hx
  obtain ⟨z₂, hz₂, hy₂⟩ := exists_generator_closure_segStrip hy
  exact dist_ge_of_generators hx₁ hy₂ (segment_separation hij hz₁ hz₂)

/-- Quantitative separation `1 - 3δ ≤ ‖x - y‖` for non-adjacent open strips `|i - j| ≥ 2`. -/
theorem dist_ge_of_mem_segStrip {δ : ℝ} {i j : ℕ}
    (hij : 2 ≤ Int.natAbs ((i : ℤ) - j)) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ segStrip δ i) (hy : y ∈ segStrip δ j) : 1 - 3 * δ ≤ ‖x - y‖ :=
  dist_ge_of_mem_closure_segStrip hij (subset_closure hx) (subset_closure hy)

/-- Quantitative separation `1 - 3δ ≤ ‖x - y‖` between `closure (B_k)` (`k ≥ 1`) and any
non-adjacent closed strip `closure (S_j)` (`j ∉ {k - 1, k}`). -/
theorem dist_ge_of_mem_closure_vertexDisk_segStrip {δ : ℝ} {k j : ℕ} (hk : 1 ≤ k)
    (hjk₁ : j ≠ k - 1) (hjk₂ : j ≠ k) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure (vertexDisk δ k)) (hy : y ∈ closure (segStrip δ j)) :
    1 - 3 * δ ≤ ‖x - y‖ := by
  have hx_le := norm_sub_orbitPt_le_of_mem_closure_vertexDisk hx
  have hx_rt := le_sqrt_two_mul ((norm_nonneg _).trans hx_le) hx_le
  obtain ⟨z₂, hz₂, hy₂⟩ := exists_generator_closure_segStrip hy
  rcases lt_or_gt_of_ne hjk₂ with hlt | hgt
  · exact dist_ge_of_generators hx_rt hy₂
      (segment_separation (by omega) (orbitPt_mem_orbitSegment k) hz₂)
  · have hmem : orbitPt k ∈ orbitSegment (k - 1) := by
      have hk1 : (k - 1) + 1 = k := by omega
      rw [← hk1]; exact orbitPt_succ_mem_orbitSegment (k - 1)
    exact dist_ge_of_generators hx_rt hy₂ (segment_separation (by omega) hmem hz₂)

/-- Quantitative separation `1 - 3δ ≤ ‖x - y‖` between `B_k` (`k ≥ 1`) and `S_j`
(`j ∉ {k - 1, k}`). -/
theorem dist_ge_of_mem_vertexDisk_segStrip {δ : ℝ} {k j : ℕ} (hk : 1 ≤ k)
    (hjk₁ : j ≠ k - 1) (hjk₂ : j ≠ k) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ vertexDisk δ k) (hy : y ∈ segStrip δ j) : 1 - 3 * δ ≤ ‖x - y‖ :=
  dist_ge_of_mem_closure_vertexDisk_segStrip hk hjk₁ hjk₂ (subset_closure hx) (subset_closure hy)

/-- Quantitative separation `1 - 3δ ≤ ‖x - y‖` between distinct closed vertex disks
`closure (B_k)` and `closure (B_j)` (`k ≠ j`). -/
theorem dist_ge_of_mem_closure_vertexDisk {δ : ℝ} {k j : ℕ} (hkj : k ≠ j)
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure (vertexDisk δ k)) (hy : y ∈ closure (vertexDisk δ j)) :
    1 - 3 * δ ≤ ‖x - y‖ := by
  have hx_le := norm_sub_orbitPt_le_of_mem_closure_vertexDisk hx
  have hy_le := norm_sub_orbitPt_le_of_mem_closure_vertexDisk hy
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hx_le
  exact dist_ge_of_generators (le_sqrt_two_mul hδ0 hx_le) (le_sqrt_two_mul hδ0 hy_le)
    (norm_orbitPt_sub_ge_one hkj)

/-- Quantitative separation `1 - 3δ ≤ ‖x - y‖` between distinct vertex disks `B_k` and `B_j`
(`k ≠ j`). -/
theorem dist_ge_of_mem_vertexDisk {δ : ℝ} {k j : ℕ} (hkj : k ≠ j)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ vertexDisk δ k) (hy : y ∈ vertexDisk δ j) :
    1 - 3 * δ ≤ ‖x - y‖ :=
  dist_ge_of_mem_closure_vertexDisk hkj (subset_closure hx) (subset_closure hy)

/-- Disjointness of non-adjacent closed strips `closure (S_i)` and `closure (S_j)` (`|i - j| ≥ 2`)
when `δ ≤ 1 / 20`. -/
theorem disjoint_closure_segStrip {δ : ℝ} (hδ : δ ≤ 1 / 20) {i j : ℕ}
    (hij : 2 ≤ Int.natAbs ((i : ℤ) - j)) :
    Disjoint (closure (segStrip δ i)) (closure (segStrip δ j)) := by
  rw [Set.disjoint_left]; intro x hxi hxj
  have hsep := dist_ge_of_mem_closure_segStrip hij hxi hxj
  rw [sub_self, norm_zero] at hsep; linarith

/-- Disjointness of `closure (B_k)` (`k ≥ 1`) and `closure (S_j)` (`j ∉ {k - 1, k}`) when
`δ ≤ 1 / 20`. -/
theorem disjoint_closure_vertexDisk_segStrip {δ : ℝ} (hδ : δ ≤ 1 / 20) {k j : ℕ} (hk : 1 ≤ k)
    (hjk₁ : j ≠ k - 1) (hjk₂ : j ≠ k) :
    Disjoint (closure (vertexDisk δ k)) (closure (segStrip δ j)) := by
  rw [Set.disjoint_left]; intro x hxk hxj
  have hsep := dist_ge_of_mem_closure_vertexDisk_segStrip hk hjk₁ hjk₂ hxk hxj
  rw [sub_self, norm_zero] at hsep; linarith

/-- Disjointness of distinct closed vertex disks `closure (B_k)` and `closure (B_j)` (`k ≠ j`)
when `δ ≤ 1 / 20`. -/
theorem disjoint_closure_vertexDisk {δ : ℝ} (hδ : δ ≤ 1 / 20) {k j : ℕ} (hkj : k ≠ j) :
    Disjoint (closure (vertexDisk δ k)) (closure (vertexDisk δ j)) := by
  rw [Set.disjoint_left]; intro x hxk hxj
  have hsep := dist_ge_of_mem_closure_vertexDisk hkj hxk hxj
  rw [sub_self, norm_zero] at hsep; linarith

private lemma dist_lt_of_mem_ball {p x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hx : x ∈ Metric.ball p r) (hy : y ∈ Metric.ball p r) : ‖x - y‖ < 2 * r := by
  rw [Metric.mem_ball, dist_eq_norm] at hx hy
  calc
    ‖x - y‖ = ‖(x - p) + (p - y)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖x - p‖ + ‖p - y‖ := norm_add_le _ _
    _ = ‖x - p‖ + ‖y - p‖ := by rw [norm_sub_rev p y]
    _ < r + r := add_lt_add hx hy
    _ = 2 * r := by ring

/-- Explicit neighborhood meeting bound: on `B(p, (1 - 3δ)/2)`, any two closed strips meeting the
ball have index gap at most `1`, at most one closed vertex disk meets the ball, and any strip
meeting the ball alongside `closure (B_k)` (`k ≥ 1`) must be `k - 1` or `k`. -/
theorem ball_meets_at_most_two_strips_one_disk {δ : ℝ} (p : EuclideanSpace ℝ (Fin 2)) :
    (∀ {i j : ℕ},
      (Metric.ball p ((1 - 3 * δ) / 2) ∩ closure (segStrip δ i)).Nonempty →
      (Metric.ball p ((1 - 3 * δ) / 2) ∩ closure (segStrip δ j)).Nonempty →
      Int.natAbs ((i : ℤ) - j) ≤ 1) ∧
    (∀ {k j : ℕ},
      (Metric.ball p ((1 - 3 * δ) / 2) ∩ closure (vertexDisk δ k)).Nonempty →
      (Metric.ball p ((1 - 3 * δ) / 2) ∩ closure (vertexDisk δ j)).Nonempty →
      k = j) ∧
    (∀ {k j : ℕ}, 1 ≤ k →
      (Metric.ball p ((1 - 3 * δ) / 2) ∩ closure (vertexDisk δ k)).Nonempty →
      (Metric.ball p ((1 - 3 * δ) / 2) ∩ closure (segStrip δ j)).Nonempty →
      j = k - 1 ∨ j = k) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro i j ⟨x, hxp, hxi⟩ ⟨y, hyp, hyj⟩; by_contra hgap
    have hsep := dist_ge_of_mem_closure_segStrip (by omega) hxi hyj
    have hlt := dist_lt_of_mem_ball hxp hyp; linarith
  · rintro k j ⟨x, hxp, hxk⟩ ⟨y, hyp, hyj⟩; by_contra hne
    have hsep := dist_ge_of_mem_closure_vertexDisk hne hxk hyj
    have hlt := dist_lt_of_mem_ball hxp hyp; linarith
  · rintro k j hk ⟨x, hxp, hxk⟩ ⟨y, hyp, hyj⟩; by_contra hnot; push Not at hnot
    have hsep := dist_ge_of_mem_closure_vertexDisk_segStrip hk hnot.1 hnot.2 hxk hyj
    have hlt := dist_lt_of_mem_ball hxp hyp; linarith

private lemma exists_radius_disjoint_of_not_mem_closed {p : EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsClosed C) :
    ∃ r > 0, p ∉ C → Disjoint (Metric.ball p r) C := by
  by_cases hp : p ∈ C
  · exact ⟨1, one_pos, fun hnp ↦ absurd hp hnp⟩
  · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hC.isOpen_compl p hp
    exact ⟨r, hr, fun _ ↦ Set.disjoint_left.mpr fun _ hy ↦ hsub hy⟩

private lemma mem_closure_of_ball_subset_inter {p : EuclideanSpace ℝ (Fin 2)}
    {C : Set (EuclideanSpace ℝ (Fin 2))} {r rC : ℝ} (hle : r ≤ rC)
    (hdisj : p ∉ C → Disjoint (Metric.ball p rC) C)
    (hne : (Metric.ball p r ∩ C).Nonempty) : p ∈ C := by
  by_contra hnp
  exact Set.not_disjoint_iff_nonempty_inter.mpr
    (hne.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball hle))) (hdisj hnp)

/-- Local finiteness refinement: for `δ ≤ 1 / 20`, every point `p` has a ball `B(p, r)` (`r > 0`)
that meets `closure (S_j)` only if `p ∈ closure (S_j)`, and meets `closure (B_k)` (`k ≥ 1`) only if
`p ∈ closure (B_k)`. -/
theorem exists_ball_meets_only_containing_closures {δ : ℝ} (hδ : δ ≤ 1 / 20)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ r > 0,
      (∀ j : ℕ, (Metric.ball p r ∩ closure (segStrip δ j)).Nonempty →
        p ∈ closure (segStrip δ j)) ∧
      (∀ k : ℕ, 1 ≤ k → (Metric.ball p r ∩ closure (vertexDisk δ k)).Nonempty →
        p ∈ closure (vertexDisk δ k)) := by
  classical
  let r₀ : ℝ := (1 - 3 * δ) / 2
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  obtain ⟨hS_gap, hB_uniq, _⟩ := ball_meets_at_most_two_strips_one_disk (δ := δ) p
  have hstrip : ∃ i₀ : ℕ, ∀ j : ℕ,
      (Metric.ball p r₀ ∩ closure (segStrip δ j)).Nonempty → j = i₀ ∨ j = i₀ + 1 := by
    by_cases hex : ∃ i : ℕ, (Metric.ball p r₀ ∩ closure (segStrip δ i)).Nonempty
    · let i₀ := Nat.find hex
      refine ⟨i₀, fun j hj ↦ ?_⟩
      have hle : i₀ ≤ j := Nat.find_min' hex hj
      have hgap := hS_gap (Nat.find_spec hex) hj; omega
    · exact ⟨0, fun j hj ↦ absurd ⟨j, hj⟩ hex⟩
  have hdisk : ∃ k₀ : ℕ, ∀ k : ℕ,
      (Metric.ball p r₀ ∩ closure (vertexDisk δ k)).Nonempty → k = k₀ := by
    by_cases hex : ∃ k : ℕ, (Metric.ball p r₀ ∩ closure (vertexDisk δ k)).Nonempty
    · rcases hex with ⟨k₀, hk₀⟩; exact ⟨k₀, fun k hk ↦ hB_uniq hk hk₀⟩
    · exact ⟨0, fun k hk ↦ absurd ⟨k, hk⟩ hex⟩
  rcases hstrip with ⟨i₀, hi₀⟩; rcases hdisk with ⟨k₀, hk₀⟩
  obtain ⟨r₁, hr₁, h₁⟩ := exists_radius_disjoint_of_not_mem_closed
    (p := p) (isClosed_closure (s := segStrip δ i₀))
  obtain ⟨r₂, hr₂, h₂⟩ := exists_radius_disjoint_of_not_mem_closed
    (p := p) (isClosed_closure (s := segStrip δ (i₀ + 1)))
  obtain ⟨r₃, hr₃, h₃⟩ := exists_radius_disjoint_of_not_mem_closed
    (p := p) (isClosed_closure (s := vertexDisk δ k₀))
  let r : ℝ := min r₀ (min r₁ (min r₂ r₃))
  refine ⟨r, lt_min hr₀ (lt_min hr₁ (lt_min hr₂ hr₃)), ?_, ?_⟩
  · intro j hj
    have hj₀ := hj.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball (min_le_left _ _)))
    rcases hi₀ j hj₀ with rfl | rfl
    · exact mem_closure_of_ball_subset_inter
        ((min_le_right _ _).trans (min_le_left _ _)) h₁ hj
    · exact mem_closure_of_ball_subset_inter
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) h₂ hj
  · intro k _ hk
    obtain rfl := hk₀ k
      (hk.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball (min_le_left _ _))))
    exact mem_closure_of_ball_subset_inter
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) h₃ hk

/-! ### 4. Corner-Wedge Containment and Collar Restrictions -/

private lemma fermiTau_of_mem_segStrip_pred_expand {k : ℕ} (hk : 1 ≤ k)
    (p : EuclideanSpace ℝ (Fin 2)) :
    fermiTau k p =
      fermiN (k - 1) p * inner ℝ (normalDir (k - 1)) (stepDir k) -
        (1 - fermiTau (k - 1) p) * inner ℝ (stepDir (k - 1)) (stepDir k) := by
  have hk1 : (k - 1) + 1 = k := by omega
  have hp : p - orbitPt k =
      (fermiTau (k - 1) p - 1) • stepDir (k - 1) + fermiN (k - 1) p • normalDir (k - 1) := by
    have hsub : p - orbitPt k = (p - orbitPt (k - 1)) - stepDir (k - 1) := by
      conv_lhs => rw [← hk1, orbitPt_succ]
      abel
    rw [hsub]
    conv_lhs => lhs; rw [← fromFermi_fermiTau_fermiN (k - 1) p]
    rw [fromFermi_def, sub_smul, one_smul]; abel
  rw [fermiTau_def, hp, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring

private lemma one_sub_fermiTau_pred_eq_inner {k : ℕ} (hk : 1 ≤ k)
    (p : EuclideanSpace ℝ (Fin 2)) :
    1 - fermiTau (k - 1) p = inner ℝ (orbitPt k - p) (stepDir (k - 1)) := by
  have hk1 : (k - 1) + 1 = k := by omega
  have hpt : orbitPt k - p = stepDir (k - 1) - (p - orbitPt (k - 1)) := by
    conv_lhs => rw [← hk1, orbitPt_succ]
    abel
  rw [hpt, inner_sub_left, real_inner_self_eq_norm_sq, norm_stepDir, one_pow, ← fermiTau_def]

private lemma one_sub_fermiTau_pred_expand {k : ℕ} (hk : 1 ≤ k)
    (p : EuclideanSpace ℝ (Fin 2)) :
    1 - fermiTau (k - 1) p =
      -(fermiN k p * inner ℝ (normalDir k) (stepDir (k - 1))) -
        fermiTau k p * inner ℝ (stepDir k) (stepDir (k - 1)) := by
  have hp : orbitPt k - p = -(fermiTau k p • stepDir k + fermiN k p • normalDir k) := by
    conv_lhs => rhs; rw [← fromFermi_fermiTau_fermiN k p]
    rw [fromFermi_def]; abel
  rw [one_sub_fermiTau_pred_eq_inner hk p, hp, inner_neg_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left]
  ring

private lemma inner_normalDir_mul_le_abs (a : ℝ) (j i : ℕ) :
    a * inner ℝ (normalDir j) (stepDir i) ≤ |a| := by
  have h1 := real_inner_le_norm (a • normalDir j) (stepDir i)
  rwa [real_inner_smul_left, norm_smul, norm_normalDir, norm_stepDir, mul_one, mul_one,
    Real.norm_eq_abs] at h1

private lemma neg_inner_normalDir_mul_le_abs (a : ℝ) (j i : ℕ) :
    -(a * inner ℝ (normalDir j) (stepDir i)) ≤ |a| := by
  simpa [neg_mul] using inner_normalDir_mul_le_abs (-a) j i

/-- Points in `S_{k-1}` satisfy `τ_k(p) < δ` for `k ≥ 1`. -/
theorem fermiTau_lt_of_mem_segStrip_pred {δ : ℝ} {k : ℕ} (hk : 1 ≤ k)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ segStrip δ (k - 1)) : fermiTau k p < δ := by
  have hbounds : fermiTau (k - 1) p ≤ 1 ∧ |fermiN (k - 1) p| < δ := by
    cases hkm : k - 1 with
    | zero =>
      rw [hkm] at hp
      rw [mem_segStrip_zero_iff] at hp
      exact ⟨hp.1.2, hp.2⟩
    | succ m =>
      rw [hkm] at hp
      rw [mem_segStrip_succ_iff] at hp
      exact ⟨hp.1.2, hp.2⟩
  have hnonneg : 0 ≤ (1 - fermiTau (k - 1) p) * inner ℝ (stepDir (k - 1)) (stepDir k) :=
    mul_nonneg (sub_nonneg.mpr hbounds.1)
      ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (inner_stepDir_ge_half (k - 1) k))
  rw [fermiTau_of_mem_segStrip_pred_expand hk]
  linarith [inner_normalDir_mul_le_abs (fermiN (k - 1) p) (k - 1) k, hbounds.2]

/-- Points in `S_k` satisfy `1 - δ < τ_{k-1}(p)` for `k ≥ 1`. -/
theorem fermiTau_pred_gt_of_mem_segStrip {δ : ℝ} {k : ℕ} (hk : 1 ≤ k)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ segStrip δ k) : 1 - δ < fermiTau (k - 1) p := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [mem_segStrip_succ_iff] at hp
  have hnonneg : 0 ≤ fermiTau (m + 1) p * inner ℝ (stepDir (m + 1)) (stepDir (m + 1 - 1)) :=
    mul_nonneg hp.1.1
      ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (inner_stepDir_ge_half (m + 1) (m + 1 - 1)))
  have hlt := one_sub_fermiTau_pred_expand hk p
  linarith [neg_inner_normalDir_mul_le_abs (fermiN (m + 1) p) (m + 1) (m + 1 - 1), hp.2]

/-- Every vertex disk `B_k` (`k ≥ 1`) lies in the open Fermi wedge
`{τ_{k-1} > 1 - δ} ∩ {τ_k < δ}`. -/
theorem vertexDisk_subset_corner_wedge {δ : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    vertexDisk δ k ⊆ {p | 1 - δ < fermiTau (k - 1) p ∧ fermiTau k p < δ} := by
  intro p hp; rw [mem_vertexDisk_iff] at hp
  have h1 : 1 - fermiTau (k - 1) p < δ := by
    rw [one_sub_fermiTau_pred_eq_inner hk p]
    have hcs := real_inner_le_norm (orbitPt k - p) (stepDir (k - 1))
    rw [norm_stepDir, mul_one, norm_sub_rev] at hcs; exact hcs.trans_lt hp
  have h2 : fermiTau k p < δ := by
    rw [fermiTau_def]
    have hcs := real_inner_le_norm (p - orbitPt k) (stepDir k)
    rw [norm_stepDir, mul_one] at hcs; exact hcs.trans_lt hp
  exact ⟨by linarith, h2⟩

/-- Overlapping adjacent strips `S_{k-1} ∩ S_k` (`k ≥ 1`) lie in the open Fermi wedge
`{τ_{k-1} > 1 - δ} ∩ {τ_k < δ}`. -/
theorem segStrip_inter_succ_subset_corner_wedge {δ : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    segStrip δ (k - 1) ∩ segStrip δ k ⊆
      {p | 1 - δ < fermiTau (k - 1) p ∧ fermiTau k p < δ} :=
  fun _ ⟨hp₁, hp₂⟩ ↦ ⟨fermiTau_pred_gt_of_mem_segStrip hk hp₂,
    fermiTau_lt_of_mem_segStrip_pred hk hp₁⟩

/-- Restricting the meeting collar `C_k` to `S_{k-1}` recovers the right collar of `S_{k-1}`. -/
theorem meetingCollar_inter_segStrip_pred {δ : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    meetingCollar δ k ∩ segStrip δ (k - 1) =
      {p ∈ segStrip δ (k - 1) | 1 - δ ≤ fermiTau (k - 1) p} := by
  ext p; constructor
  · rintro ⟨hpC | hpC, hpS⟩
    · exact hpC
    · exact ⟨hpS, (fermiTau_pred_gt_of_mem_segStrip hk hpC.1).le⟩
  · intro hp
    rw [meetingCollar_def]
    exact ⟨Or.inl hp, hp.1⟩

/-- Restricting the meeting collar `C_k` to `S_k` recovers the left collar of `S_k`. -/
theorem meetingCollar_inter_segStrip {δ : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    meetingCollar δ k ∩ segStrip δ k = {p ∈ segStrip δ k | fermiTau k p ≤ δ} := by
  ext p; constructor
  · rintro ⟨hpC | hpC, hpS⟩
    · exact ⟨hpS, (fermiTau_lt_of_mem_segStrip_pred hk hpC.1).le⟩
    · exact hpC
  · intro hp
    rw [meetingCollar_def]
    exact ⟨Or.inr hp, hp.1⟩

private lemma eq_smul_of_norm_sq_le_inner_eq {u v : EuclideanSpace ℝ (Fin 2)} {δ : ℝ}
    (hv : ‖v‖ = 1) (hu : ‖u‖ ^ 2 ≤ δ ^ 2) (huv : inner ℝ u v = δ) : u = δ • v := by
  have hdiff_sq : ‖u - δ • v‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm u v, huv, real_inner_self_eq_norm_sq u, real_inner_self_eq_norm_sq v, hv]
    linarith
  have h0 : ‖u - δ • v‖ = 0 := by nlinarith [sq_nonneg ‖u - δ • v‖, norm_nonneg (u - δ • v)]
  rwa [norm_eq_zero, sub_eq_zero] at h0

/-- Boundary corner refinement: if `0 < δ ≤ 1 / 20`, `1 ≤ k`, and
`p ∈ closure (S_{k-1}) ∩ closure (S_k)` lies outside `tubeDomain δ`, then `p` still belongs to the
open Fermi wedge `{τ_{k-1} > 1 - δ} ∩ {τ_k < δ}`. -/
theorem closure_segStrip_inter_succ_not_mem_tubeDomain_subset_wedge
    {δ : ℝ} (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20) {k : ℕ} (hk : 1 ≤ k)
    {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ closure (segStrip δ (k - 1)) ∩ closure (segStrip δ k))
    (hpU : p ∉ tubeDomain δ) :
    1 - δ < fermiTau (k - 1) p ∧ fermiTau k p < δ := by
  have hk1 : (k - 1) + 1 = k := by omega
  obtain ⟨_, _, htau_pred_le, hN_pred_le⟩ := closure_segStrip_bounds hp.1
  obtain ⟨_, htau_k_ge, _, hN_k_le⟩ := closure_segStrip_bounds hp.2
  have htau_k_ge0 : 0 ≤ fermiTau k p := htau_k_ge hk
  have hpos_inner : 0 < inner ℝ (stepDir (k - 1)) (stepDir k) :=
    lt_of_lt_of_le (by norm_num) (inner_stepDir_ge_half (k - 1) k)
  have hterm_pred : 0 ≤ (1 - fermiTau (k - 1) p) * inner ℝ (stepDir (k - 1)) (stepDir k) :=
    mul_nonneg (sub_nonneg.mpr htau_pred_le) hpos_inner.le
  have htau_k_le : fermiTau k p ≤ δ := by
    rw [fermiTau_of_mem_segStrip_pred_expand hk]
    linarith [inner_normalDir_mul_le_abs (fermiN (k - 1) p) (k - 1) k]
  have htau_k_lt : fermiTau k p < δ := by
    refine lt_of_le_of_ne htau_k_le fun heq ↦ hpU ?_
    have hexp := fermiTau_of_mem_segStrip_pred_expand hk p
    have hcs_pred := inner_normalDir_mul_le_abs (fermiN (k - 1) p) (k - 1) k
    have hterm0 : (1 - fermiTau (k - 1) p) * inner ℝ (stepDir (k - 1)) (stepDir k) = 0 := by
      linarith
    have htau1 : fermiTau (k - 1) p = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_right hpos_inner.ne') |>.symm
    have hnorm_sq : ‖p - orbitPt k‖ ^ 2 ≤ δ ^ 2 := by
      have hsq_eq : ‖p - orbitPt k‖ ^ 2 = (fermiTau (k - 1) p - 1) ^ 2 + fermiN (k - 1) p ^ 2 := by
        have h := norm_sq_sub_orbitPt_succ_eq (k - 1) p; rwa [hk1] at h
      rw [hsq_eq, htau1, sub_self, zero_pow two_ne_zero, zero_add]
      nlinarith [abs_le.mp hN_pred_le]
    have hp_eq : p = orbitPt k + δ • stepDir k := by
      have hsub := eq_smul_of_norm_sq_le_inner_eq (norm_stepDir k) hnorm_sq
        (by rw [← fermiTau_def, heq])
      rw [← hsub]; abel
    rw [hp_eq]
    exact segStrip_subset_tubeDomain δ k (add_smul_stepDir_mem_segStrip hδ0 hδ0.le (by linarith) k)
  have hpos_inner' : 0 < inner ℝ (stepDir k) (stepDir (k - 1)) := by
    rw [real_inner_comm]; exact hpos_inner
  have hterm_k : 0 ≤ fermiTau k p * inner ℝ (stepDir k) (stepDir (k - 1)) :=
    mul_nonneg htau_k_ge0 hpos_inner'.le
  have h1sub_le : 1 - fermiTau (k - 1) p ≤ δ := by
    rw [one_sub_fermiTau_pred_expand hk]
    linarith [neg_inner_normalDir_mul_le_abs (fermiN k p) k (k - 1)]
  have h1sub_lt : 1 - fermiTau (k - 1) p < δ := by
    refine lt_of_le_of_ne h1sub_le fun heq ↦ hpU ?_
    have hexp := one_sub_fermiTau_pred_expand hk p
    have hcs_k := neg_inner_normalDir_mul_le_abs (fermiN k p) k (k - 1)
    have hterm0 : fermiTau k p * inner ℝ (stepDir k) (stepDir (k - 1)) = 0 := by linarith
    have htau0 : fermiTau k p = 0 := (mul_eq_zero.mp hterm0).resolve_right hpos_inner'.ne'
    have hnorm_sq : ‖orbitPt k - p‖ ^ 2 ≤ δ ^ 2 := by
      rw [norm_sub_rev, norm_sq_sub_orbitPt_eq, htau0, zero_pow two_ne_zero, zero_add]
      nlinarith [abs_le.mp hN_k_le]
    have hp_eq : p = orbitPt (k - 1) + (1 - δ) • stepDir (k - 1) := by
      have hsub := eq_smul_of_norm_sq_le_inner_eq (norm_stepDir (k - 1)) hnorm_sq
        (by rw [← one_sub_fermiTau_pred_eq_inner hk p, heq])
      have hpt : p = orbitPt k - δ • stepDir (k - 1) := by rw [← hsub]; abel
      have hsucc : orbitPt k = orbitPt (k - 1) + stepDir (k - 1) := by
        conv_lhs => rw [← hk1, orbitPt_succ]
      rw [hpt, hsucc]; module
    rw [hp_eq]
    exact segStrip_subset_tubeDomain δ (k - 1)
      (add_smul_stepDir_mem_segStrip hδ0 (by linarith [hδ20]) (by linarith) (k - 1))
  exact ⟨by linarith, htau_k_lt⟩

end

end Papers.arxiv_2609_09686
