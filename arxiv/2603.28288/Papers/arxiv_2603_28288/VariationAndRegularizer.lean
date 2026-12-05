module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnankan Landry Regis N'guessan, "FI-KAN:
   Fractal Interpolation Kolmogorov-Arnold Networks", arXiv:2603.28288 (v1),
   https://arxiv.org/abs/2603.28288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2603_28288.FIF
public import Papers.arxiv_2603_28288.TruncationAndArchitecture

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Basic

/-!
# Total Variation Dichotomy, Smooth Approximation Obstruction, and Regularizer Analysis

Formalization of Sections 4.3 and 4.6 of `arXiv:2603.28288v1` under standard Lean axioms:

* **Domain Variation Helpers**: `eVariationOn_projIcc_eq_univ`,
  `boundedVariationOn_projIcc_iff_univ`.
* **Definition 4.5 & Theorem 4.6 (`thm:variation`)**: Total variation dichotomy for FIF basis
  functions `φ_j(·; d)` on `[a, b]`: finite variation when `∑ i, |d i| < 1`
  (`boundedVariationOn_fif_of_sum_lt_one`, `boundedVariationOn_fifBasis_of_sum_lt_one`) with exact
  values `2` and `1` at `d = 0` (`eVariationOn_fifBasis_zero_eq_two`,
  `eVariationOn_fifBasis_zero_endpoints`), Takagi boundary counterexample at `∑ i, |d i| = 1`
  (`eVariationOn_takagiBasis_eq_top`), and `eVariationOn ... = ⊤` when `1 < ∑ i, |d i|`
  (`eVariationOn_fifBasis_eq_top_of_sum_gt_one`).
* **Corollary 4.7 (`cor:smooth-obstruction`)**: Non-collinear FIFs with `1 < ∑ i, |d i|` have
  infinite variation (`eVariationOn_fif_eq_top_of_not_collinear`), while finite-variation FIFs
  collapse to an affine segment (`fif_eq_linearBoundaryMap_of_boundedVariationOn`), yielding
  uniform approximation obstructions (`smooth_approximation_obstruction`,
  `smooth_approximation_obstruction_of_contDiffOn_two`).
* **Proposition 4.12 (`prop:reg-properties`)**: Properties of `edgeFractalReg N d`: zero
  locus (`edgeFractalReg_eq_zero_iff`), smoothness/differentiability
  (`contDiffAt_edgeFractalReg_of_sum_lt_one`, `differentiableAt_edgeFractalReg_of_sum_gt_one`),
  Lipschitz continuity (`lipschitzWith_edgeFractalReg`,
  `lipschitzWith_edgeFractalReg_contractionVec`), zero-coordinate non-differentiability
  (`not_differentiableAt_edgeFractalReg_zero_coord`), partial derivative
  (`hasDerivAt_edgeFractalReg_coord`), convexity (`convex_minimizerSet_edgeFractalReg`,
  `fderiv_edgeFractalReg_eq_zero_of_sum_lt_one`, `convexOn_edgeFractalReg_sublevel`), and
  annulus non-convexity (`not_convex_annulus_edgeFractalReg`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_28288

open scoped NNReal ENNReal Topology
open Filter

section VariationHelpers

/-- Total variation of `f ∘ Set.projIcc a b hab.le` on `Set.Icc a b` coincides with
`eVariationOn f Set.univ` on the subtype `Set.Icc a b`. -/
theorem eVariationOn_projIcc_eq_univ {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ)) :
    eVariationOn (fun x : ℝ ↦ f (Set.projIcc a b hab.le x)) (Set.Icc a b) =
      eVariationOn f Set.univ := by
  have hmono : MonotoneOn (Subtype.val : Set.Icc a b → ℝ) Set.univ := fun _ _ _ _ h ↦ h
  have himg : (Subtype.val : Set.Icc a b → ℝ) '' Set.univ = Set.Icc a b := by ext x; simp
  have hcomp : ((fun x : ℝ ↦ f (Set.projIcc a b hab.le x)) ∘ (Subtype.val : Set.Icc a b → ℝ)) =
      (⇑f) := by ext x; simp
  have h1 := eVariationOn.comp_eq_of_monotoneOn
    (fun x : ℝ ↦ f (Set.projIcc a b hab.le x)) (Subtype.val : Set.Icc a b → ℝ) hmono
  rw [hcomp, himg] at h1; exact h1.symm

/-- Equivalence of `BoundedVariationOn` on `Set.Icc a b` (via `Set.projIcc`) and on
`Set.univ : Set (Set.Icc a b)`. -/
theorem boundedVariationOn_projIcc_iff_univ {a b : ℝ} (hab : a < b) (f : C(Set.Icc a b, ℝ)) :
    BoundedVariationOn (fun x : ℝ ↦ f (Set.projIcc a b hab.le x)) (Set.Icc a b) ↔
      BoundedVariationOn f Set.univ := by
  unfold BoundedVariationOn; rw [eVariationOn_projIcc_eq_univ hab f]

/-- Total variation of an affine boundary interpolant on `[a, b]` equals `|yN - y₀|`. -/
theorem eVariationOn_linearBoundaryMap {a b : ℝ} (hab : a < b) (y₀ yN : ℝ) :
    eVariationOn (linearBoundaryMap hab y₀ yN).1 Set.univ = ENNReal.ofReal |yN - y₀| := by
  let ptA : Set.Icc a b := ⟨a, Set.left_mem_Icc.2 hab.le⟩
  let ptB : Set.Icc a b := ⟨b, Set.right_mem_Icc.2 hab.le⟩
  have hba : 0 < b - a := sub_pos.2 hab
  have huniv : (Set.univ : Set (Set.Icc a b)) ∩ Set.Icc ptA ptB = Set.univ := by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨trivial, x.2.1, x.2.2⟩⟩
  have heq : (linearBoundaryMap hab y₀ yN).1 ptB - (linearBoundaryMap hab y₀ yN).1 ptA =
      yN - y₀ := by
    have hA : (linearBoundaryMap hab y₀ yN).1 ptA = y₀ := by simp [linearBoundaryMap_apply, ptA]
    have hB : (linearBoundaryMap hab y₀ yN).1 ptB = yN := by
      simp only [linearBoundaryMap_apply, ptB]; rw [mul_div_cancel_right₀ _ hba.ne']; ring
    rw [hA, hB]
  rcases le_total y₀ yN with hle | hge
  · have hmono : MonotoneOn (linearBoundaryMap hab y₀ yN).1 Set.univ := fun x _ z _ hxz ↦ by
      simp only [linearBoundaryMap_apply]; have := sub_nonneg.2 hle; gcongr
    have hv := hmono.eVariationOn_eq (Set.mem_univ ptA) (Set.mem_univ ptB)
    rw [huniv, heq] at hv; rwa [abs_of_nonneg (sub_nonneg.2 hle)]
  · have hneg_mono : MonotoneOn (fun x : Set.Icc a b ↦ -(linearBoundaryMap hab y₀ yN).1 x)
        Set.univ := fun x _ z _ hxz ↦ by
      simp only [linearBoundaryMap_apply]; have hsub : 0 ≤ y₀ - yN := sub_nonneg.2 hge
      have h1 : (y₀ - yN) * (x.1 - a) / (b - a) ≤ (y₀ - yN) * (z.1 - a) / (b - a) := by gcongr
      linarith [show (yN - y₀) * (x.1 - a) / (b - a) = -((y₀ - yN) * (x.1 - a) / (b - a)) by ring,
        show (yN - y₀) * (z.1 - a) / (b - a) = -((y₀ - yN) * (z.1 - a) / (b - a)) by ring]
    have hvar_neg : eVariationOn (fun x : Set.Icc a b ↦ -(linearBoundaryMap hab y₀ yN).1 x)
        Set.univ = eVariationOn (linearBoundaryMap hab y₀ yN).1 Set.univ := by
      simp only [eVariationOn, edist_dist, Real.dist_eq, neg_sub_neg, abs_sub_comm]
    have hv := hneg_mono.eVariationOn_eq (Set.mem_univ ptA) (Set.mem_univ ptB)
    rw [huniv, hvar_neg] at hv; rw [hv, abs_of_nonpos (sub_nonpos.2 hge)]; congr 1; linarith [heq]

private def subIccMap {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (i : Fin N)
    (x : Set.Icc a b) : Set.Icc a b :=
  ⟨affineSubMap a b N i x.1, affineSubMap_mem_Icc hab.le hN i x.2⟩

private theorem subIccMap_monotone {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (i : Fin N) :
    Monotone (subIccMap hab hN i) := fun x z hxz ↦ by
  change affineSubMap a b N i x.1 ≤ affineSubMap a b N i z.1
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  simp only [affineSubMap_def]; gcongr

private theorem subIccMap_range {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) (i : Fin N) :
    subIccMap hab hN i '' Set.univ =
      Set.Icc ⟨uniformGrid a b N i.castSucc, uniformGrid_mem_Icc hab.le hN i.castSucc⟩
        ⟨uniformGrid a b N i.succ, uniformGrid_mem_Icc hab.le hN i.succ⟩ := by
  ext z; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Icc]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ affineSubMap_mem_subIcc hN i x.2,
    fun hz ↦ ⟨⟨affineSubMapInv a b N i z.1, affineSubMapInv_mem_Icc hN hz⟩,
      Subtype.ext (affineSubMap_affineSubMapInv hN i z.1)⟩⟩

private theorem rbOp_branch_eVariationOn_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ)
    (g : BoundaryFixedCMap hab (y 0) (y (Fin.last N))) (i : Fin N) :
    eVariationOn (rbOp hab hN y d g).1
        (Set.Icc ⟨uniformGrid a b N i.castSucc, uniformGrid_mem_Icc hab.le hN i.castSucc⟩
          ⟨uniformGrid a b N i.succ, uniformGrid_mem_Icc hab.le hN i.succ⟩) ≤
      ENNReal.ofReal (|fifShear a b y d i| * (b - a)) +
        ENNReal.ofReal |d i| * eVariationOn g.1 Set.univ := by
  have hcomp_var := eVariationOn.comp_eq_of_monotoneOn (rbOp hab hN y d g).1
    (subIccMap hab hN i) ((subIccMap_monotone hab hN i).monotoneOn Set.univ)
  rw [← subIccMap_range hab hN i, ← hcomp_var]
  apply iSup_le; rintro ⟨n, u, hu, _⟩
  let c := fifShear a b y d i
  have hterm : ∀ k ∈ Finset.range n,
      edist (((rbOp hab hN y d g).1 ∘ subIccMap hab hN i) (u (k + 1)))
        (((rbOp hab hN y d g).1 ∘ subIccMap hab hN i) (u k)) ≤
      ENNReal.ofReal (|c| * ((u (k + 1)).1 - (u k).1)) +
        ENNReal.ofReal |d i| * edist (g.1 (u (k + 1))) (g.1 (u k)) := by
    intro k _
    simp only [Function.comp_apply, subIccMap, rbOp_apply_affineSubMap hab hN y d g i,
      edist_dist, Real.dist_eq]
    have hmono_u : 0 ≤ (u (k + 1)).1 - (u k).1 := sub_nonneg.2 (hu (Nat.le_succ k))
    have habs : |(c * (u (k + 1)).1 + d i * g.1 (u (k + 1)) + fifShift a b y d i) -
        (c * (u k).1 + d i * g.1 (u k) + fifShift a b y d i)| ≤
        |c| * ((u (k + 1)).1 - (u k).1) + |d i| * |g.1 (u (k + 1)) - g.1 (u k)| := by
      rw [show (c * (u (k + 1)).1 + d i * g.1 (u (k + 1)) + fifShift a b y d i) -
            (c * (u k).1 + d i * g.1 (u k) + fifShift a b y d i) =
          c * ((u (k + 1)).1 - (u k).1) + d i * (g.1 (u (k + 1)) - g.1 (u k)) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hmono_u])
    exact (ENNReal.ofReal_le_ofReal habs).trans_eq (by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (abs_nonneg _),
        ENNReal.ofReal_mul (abs_nonneg _)])
  calc ∑ k ∈ Finset.range n,
        edist (((rbOp hab hN y d g).1 ∘ subIccMap hab hN i) (u (k + 1)))
          (((rbOp hab hN y d g).1 ∘ subIccMap hab hN i) (u k))
      ≤ ∑ k ∈ Finset.range n, (ENNReal.ofReal (|c| * ((u (k + 1)).1 - (u k).1)) +
          ENNReal.ofReal |d i| * edist (g.1 (u (k + 1))) (g.1 (u k))) := Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.range n, ENNReal.ofReal (|c| * ((u (k + 1)).1 - (u k).1))) +
          ENNReal.ofReal |d i| * ∑ k ∈ Finset.range n, edist (g.1 (u (k + 1))) (g.1 (u k)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ENNReal.ofReal (|c| * (b - a)) + ENNReal.ofReal |d i| * eVariationOn g.1 Set.univ := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left
          (eVariationOn.sum_le hu fun _ ↦ Set.mem_univ _) zero_le)
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
          mul_nonneg (abs_nonneg _) (sub_nonneg.2 (hu (Nat.le_succ k))), ← Finset.mul_sum,
          Finset.sum_range_sub fun k ↦ (u k).1]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (by linarith [(u n).2.2, (u 0).2.1]) (abs_nonneg _))

private theorem rbOp_eVariationOn_le {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ)
    (g : BoundaryFixedCMap hab (y 0) (y (Fin.last N))) :
    eVariationOn (rbOp hab hN y d g).1 Set.univ ≤
      ENNReal.ofReal (∑ i : Fin N, |fifShear a b y d i| * (b - a)) +
        ENNReal.ofReal (∑ i : Fin N, |d i|) * eVariationOn g.1 Set.univ := by
  let gridPt : ℕ → Set.Icc a b := fun k ↦
    ⟨uniformGrid a b N ⟨min k N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
      uniformGrid_mem_Icc hab.le hN _⟩
  have hgrid_mono : Monotone gridPt := fun _ _ hmn ↦
    uniformGrid_mono hab.le hN (Fin.mk_le_mk.2 (by omega))
  have hgrid0 : (gridPt 0).1 = a := by simp [gridPt]
  have hgridN : (gridPt N).1 = b := by
    have hmin : (⟨min N N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (N + 1)) =
        Fin.last N := by ext; simp
    change uniformGrid a b N ⟨min N N, _⟩ = b; rw [hmin, uniformGrid_last hN]
  have huniv_eq : Set.Icc (gridPt 0) (gridPt N) = (Set.univ : Set (Set.Icc a b)) := by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨by change (gridPt 0).1 ≤ x.1; rw [hgrid0]; exact x.2.1,
      by change x.1 ≤ (gridPt N).1; rw [hgridN]; exact x.2.2⟩⟩
  have hfin_eq : (∑ i : Fin N, eVariationOn (rbOp hab hN y d g).1
      (Set.Icc ⟨uniformGrid a b N i.castSucc, uniformGrid_mem_Icc hab.le hN i.castSucc⟩
        ⟨uniformGrid a b N i.succ, uniformGrid_mem_Icc hab.le hN i.succ⟩)) =
      ∑ k ∈ Finset.range N, eVariationOn (rbOp hab hN y d g).1
        (Set.Icc (gridPt k) (gridPt (k + 1))) := by
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h0 : (⟨uniformGrid a b N i.castSucc, uniformGrid_mem_Icc hab.le hN i.castSucc⟩ :
        Set.Icc a b) = gridPt i.val :=
      Subtype.ext (congrArg (uniformGrid a b N) (Fin.ext (Nat.min_eq_left i.isLt.le).symm))
    have h1 : (⟨uniformGrid a b N i.succ, uniformGrid_mem_Icc hab.le hN i.succ⟩ :
        Set.Icc a b) = gridPt (i.val + 1) := Subtype.ext
        (congrArg (uniformGrid a b N) (Fin.ext (Nat.min_eq_left (Nat.succ_le_of_lt i.isLt)).symm))
    rw [h0, h1]
  rw [← huniv_eq, ← eVariationOn.sum' (rbOp hab hN y d g).1 hgrid_mono (n := N),
    ← hfin_eq, huniv_eq]
  calc ∑ i : Fin N, eVariationOn (rbOp hab hN y d g).1 _
      ≤ ∑ i : Fin N, (ENNReal.ofReal (|fifShear a b y d i| * (b - a)) +
          ENNReal.ofReal |d i| * eVariationOn g.1 Set.univ) :=
        Finset.sum_le_sum fun i _ ↦ rbOp_branch_eVariationOn_le hab hN y d g i
    _ = ENNReal.ofReal (∑ i : Fin N, |fifShear a b y d i| * (b - a)) +
          ENNReal.ofReal (∑ i : Fin N, |d i|) * eVariationOn g.1 Set.univ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul,
          ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity,
          ENNReal.ofReal_sum_of_nonneg fun i _ ↦ abs_nonneg _]

end VariationHelpers

section VariationDichotomy

private theorem fifBasis_eq_fif {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (j : Fin (N + 1)) :
    fifBasis hab hN d hd j = fif hab hN (kroneckerOrd N j) d hd := by
  ext x; simp [fif_eq_sum_fifBasis, kroneckerOrd_def]

/-- **Theorem 4.6(i)** (general FIF version): whenever `∑ i, |d i| < 1`, the fractal interpolation
function has bounded total variation on `[a, b]`. -/
theorem boundedVariationOn_fif_of_sum_lt_one {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1)
    (hsum : ∑ i : Fin N, |d i| < 1) :
    BoundedVariationOn (fif hab hN y d hd) Set.univ := by
  let S : ℝ := ∑ i : Fin N, |d i|; let Cgrid : ℝ := ∑ i : Fin N, |fifShear a b y d i| * (b - a)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have h1S : 0 < 1 - S := sub_pos.2 hsum
  have hC0 : 0 ≤ Cgrid := Finset.sum_nonneg fun i _ ↦ by positivity
  let B : ℝ := Cgrid / (1 - S) + |y (Fin.last N) - y 0|; have hB0 : 0 ≤ B := by positivity
  let T : BoundaryFixedCMap hab (y 0) (y (Fin.last N)) →
      BoundaryFixedCMap hab (y 0) (y (Fin.last N)) := rbOp hab hN y d
  let g₀ : BoundaryFixedCMap hab (y 0) (y (Fin.last N)) :=
    linearBoundaryMap hab (y 0) (y (Fin.last N))
  have hiter_bound : ∀ K : ℕ, eVariationOn (T^[K] g₀).1 Set.univ ≤ ENNReal.ofReal B := by
    intro K; induction K with
    | zero =>
      rw [Function.iterate_zero, id_eq, eVariationOn_linearBoundaryMap]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))
    | succ K ih =>
      rw [Function.iterate_succ_apply']
      calc eVariationOn (T (T^[K] g₀)).1 Set.univ
          ≤ ENNReal.ofReal Cgrid + ENNReal.ofReal S * eVariationOn (T^[K] g₀).1 Set.univ :=
            rbOp_eVariationOn_le hab hN y d (T^[K] g₀)
        _ ≤ ENNReal.ofReal Cgrid + ENNReal.ofReal S * ENNReal.ofReal B :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left ih zero_le)
        _ = ENNReal.ofReal (Cgrid + S * B) := by
            rw [← ENNReal.ofReal_mul hS0, ← ENNReal.ofReal_add hC0 (mul_nonneg hS0 hB0)]
        _ ≤ ENNReal.ofReal B := by
            apply ENNReal.ofReal_le_ofReal
            have hCS : Cgrid + S * (Cgrid / (1 - S)) = Cgrid / (1 - S) := by
              field_simp [h1S.ne']; ring
            dsimp only [B]; rw [mul_add, ← add_assoc, hCS]
            nlinarith [abs_nonneg (y (Fin.last N) - y 0)]
  have hlim : ∀ x ∈ (Set.univ : Set (Set.Icc a b)),
      Tendsto (fun K : ℕ ↦ (T^[K] g₀).1 x) atTop (𝓝 (fif hab hN y d hd x)) := by
    intro x _
    let _ : Nonempty (BoundaryFixedCMap hab (y 0) (y (Fin.last N))) := ⟨g₀⟩
    let _ : CompleteSpace (BoundaryFixedCMap hab (y 0) (y (Fin.last N))) := inferInstance
    have hc : ContractingWith (maxContraction d) T := contractingWith_rbOp hab hN y hd
    have hfp_eq : (hc.fixedPoint T).1 = fif hab hN y d hd := by
      refine eq_fif_of_rb_eq hab hN y d hd fun i z ↦ ?_
      have hfix : (T (hc.fixedPoint T)).1
          ⟨affineSubMap a b N i z.1, affineSubMap_mem_Icc hab.le hN i z.2⟩ = (hc.fixedPoint T).1
          ⟨affineSubMap a b N i z.1, affineSubMap_mem_Icc hab.le hN i z.2⟩ :=
        congrArg (fun g ↦ g.1 ⟨affineSubMap a b N i z.1, affineSubMap_mem_Icc hab.le hN i z.2⟩)
          hc.fixedPoint_isFixedPt
      rw [← hfix]; exact rbOp_apply_affineSubMap hab hN y d (hc.fixedPoint T) i z
    rw [← hfp_eq]
    exact (((continuous_eval_const x).comp continuous_subtype_val).tendsto
      (hc.fixedPoint T)).comp (hc.tendsto_iterate_fixedPoint g₀)
  have hvar_le : eVariationOn (fif hab hN y d hd) Set.univ ≤ ENNReal.ofReal B := by
    by_contra! hgt
    obtain ⟨K, hK⟩ := ((eVariationOn.lowerSemicontinuous_aux hlim hgt).and
      (Filter.Eventually.of_forall hiter_bound)).exists
    exact not_lt_of_ge hK.2 hK.1
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvar_le

/-- **Theorem 4.6(i)**: every FIF basis function `φ_j(·; d)` has finite total variation
on `[a, b]` whenever `∑ i, |d i| < 1`. -/
theorem boundedVariationOn_fifBasis_of_sum_lt_one {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (hsum : ∑ i : Fin N, |d i| < 1)
    (j : Fin (N + 1)) :
    BoundedVariationOn (fifBasis hab hN d hd j) Set.univ := by
  rw [fifBasis_eq_fif]
  exact boundedVariationOn_fif_of_sum_lt_one hab hN (kroneckerOrd N j) d hd hsum

private theorem eVariationOn_hatBasis_zero_left {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (j : Fin (N + 1)) (p u : Set.Icc a b) (hu : (b - a) / N ≤ uniformGrid a b N j - u.1) :
    eVariationOn (hatBasis hab hN j) (Set.Icc p u) = 0 := by
  have hh : 0 < (b - a) / N := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hN)
  refine eVariationOn.constant_on ?_; rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
  have h0 : ∀ w ∈ Set.Icc p u, hatBasis hab hN j w = 0 := fun w hw ↦ by
    have hwu : w.1 ≤ u.1 := hw.2
    rw [hatBasis_apply, max_eq_left_iff, sub_nonpos, one_le_div hh, abs_of_nonpos (by linarith)]
    linarith
  rw [h0 x hx, h0 z hz]

private theorem eVariationOn_hatBasis_zero_right {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (j : Fin (N + 1)) (u q : Set.Icc a b) (hu : (b - a) / N ≤ u.1 - uniformGrid a b N j) :
    eVariationOn (hatBasis hab hN j) (Set.Icc u q) = 0 := by
  have hh : 0 < (b - a) / N := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hN)
  refine eVariationOn.constant_on ?_; rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
  have h0 : ∀ w ∈ Set.Icc u q, hatBasis hab hN j w = 0 := fun w hw ↦ by
    have huw : u.1 ≤ w.1 := hw.1
    rw [hatBasis_apply, max_eq_left_iff, sub_nonpos, one_le_div hh, abs_of_nonneg (by linarith)]
    linarith
  rw [h0 x hx, h0 z hz]

private theorem eVariationOn_hatBasis_rise {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (j : Fin (N + 1)) (u v : Set.Icc a b)
    (hu : uniformGrid a b N j - u.1 = (b - a) / N) (hv : v.1 = uniformGrid a b N j) :
    eVariationOn (hatBasis hab hN j) (Set.Icc u v) = 1 := by
  have hh : 0 < (b - a) / N := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hN)
  have huv : u ≤ v := show u.1 ≤ v.1 by linarith
  have hmono : MonotoneOn (hatBasis hab hN j) (Set.Icc u v) := fun x hx z hz hxz ↦ by
    have hxv : x.1 ≤ v.1 := hx.2; have hzv : z.1 ≤ v.1 := hz.2
    rw [hatBasis_apply, hatBasis_apply, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    have : x.1 ≤ z.1 := hxz; exact max_le_max_left 0 (by gcongr)
  have hres := hmono.eVariationOn_eq (Set.left_mem_Icc.2 huv) (Set.right_mem_Icc.2 huv)
  have hval_u : hatBasis hab hN j u = 0 := by
    rw [hatBasis_apply, show u.1 - uniformGrid a b N j = -(uniformGrid a b N j - u.1) by ring,
      abs_neg, hu, abs_of_nonneg hh.le, div_self hh.ne']; simp
  have hval_v : hatBasis hab hN j v = 1 := by simp [hatBasis_apply, hv]
  rwa [Set.inter_self, hval_v, hval_u, sub_zero, ENNReal.ofReal_one] at hres

private theorem eVariationOn_hatBasis_fall {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (j : Fin (N + 1)) (u v : Set.Icc a b)
    (hu : u.1 = uniformGrid a b N j) (hv : v.1 - uniformGrid a b N j = (b - a) / N) :
    eVariationOn (hatBasis hab hN j) (Set.Icc u v) = 1 := by
  have hh : 0 < (b - a) / N := div_pos (sub_pos.2 hab) (Nat.cast_pos.2 hN)
  have huv : u ≤ v := show u.1 ≤ v.1 by linarith
  have hneg_mono : MonotoneOn (fun x : Set.Icc a b ↦ -hatBasis hab hN j x) (Set.Icc u v) :=
    fun x hx z hz hxz ↦ by
      have hux : u.1 ≤ x.1 := hx.1; have huz : u.1 ≤ z.1 := hz.1
      simp only [hatBasis_apply]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      have : x.1 ≤ z.1 := hxz; exact neg_le_neg (max_le_max_left 0 (by gcongr))
  have hvar_neg : eVariationOn (fun x : Set.Icc a b ↦ -hatBasis hab hN j x) (Set.Icc u v) =
      eVariationOn (hatBasis hab hN j) (Set.Icc u v) := by
    simp only [eVariationOn, edist_dist, Real.dist_eq, neg_sub_neg, abs_sub_comm]
  have hres := hneg_mono.eVariationOn_eq (Set.left_mem_Icc.2 huv) (Set.right_mem_Icc.2 huv)
  have hval_u : hatBasis hab hN j u = 1 := by simp [hatBasis_apply, hu]
  have hval_v : hatBasis hab hN j v = 0 := by
    rw [hatBasis_apply, hv, abs_of_nonneg hh.le, div_self hh.ne']; simp
  rwa [Set.inter_self, hvar_neg, hval_v, hval_u, neg_zero, zero_sub, neg_neg,
    ENNReal.ofReal_one] at hres

/-- **Theorem 4.6(i)** (zero-contraction specialization for interior nodes): at `d = 0`, every
interior FIF basis function `φ_j` (`0 < j < N`) has total variation `2`. -/
theorem eVariationOn_fifBasis_zero_eq_two {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (hd0 : ∀ i : Fin N, |(0 : Fin N → ℝ) i| < 1) (j : Fin (N + 1))
    (hj0 : 0 < j.val) (hjN : j.val < N) :
    eVariationOn (fifBasis hab hN 0 hd0 j) Set.univ = 2 := by
  rw [fifBasis_zero_eq_hat]
  let ptA : Set.Icc a b := ⟨a, Set.left_mem_Icc.2 hab.le⟩
  let ptB : Set.Icc a b := ⟨b, Set.right_mem_Icc.2 hab.le⟩
  let xm1 : Set.Icc a b :=
    ⟨uniformGrid a b N ⟨j.val - 1, by omega⟩, uniformGrid_mem_Icc hab.le hN _⟩
  let xj : Set.Icc a b := ⟨uniformGrid a b N j, uniformGrid_mem_Icc hab.le hN j⟩
  let xp1 : Set.Icc a b :=
    ⟨uniformGrid a b N ⟨j.val + 1, by omega⟩, uniformGrid_mem_Icc hab.le hN _⟩
  have h1 : ptA ≤ xm1 := by
    change a ≤ uniformGrid a b N _; conv_lhs => rw [← uniformGrid_zero a b N]
    exact uniformGrid_mono hab.le hN (Fin.zero_le _)
  have h2 : xm1 ≤ xj := uniformGrid_mono hab.le hN (Fin.mk_le_mk.2 (by omega))
  have h3 : xj ≤ xp1 := uniformGrid_mono hab.le hN (Fin.mk_le_mk.2 (by omega))
  have h4 : xp1 ≤ ptB := by
    change uniformGrid a b N _ ≤ b; conv_rhs => rw [← uniformGrid_last (a := a) (b := b) hN]
    exact uniformGrid_mono hab.le hN (Fin.le_last _)
  have huniv : (Set.univ : Set (Set.Icc a b)) ∩ Set.Icc ptA ptB = Set.univ := by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨trivial, x.2.1, x.2.2⟩⟩
  have hsplit : eVariationOn (hatBasis hab hN j) Set.univ =
      eVariationOn (hatBasis hab hN j) (Set.Icc ptA xm1) +
        eVariationOn (hatBasis hab hN j) (Set.Icc xm1 xj) +
        eVariationOn (hatBasis hab hN j) (Set.Icc xj xp1) +
        eVariationOn (hatBasis hab hN j) (Set.Icc xp1 ptB) := by
    rw [← huniv, ← eVariationOn.Icc_add_Icc _ (h1.trans (h2.trans h3)) h4 (Set.mem_univ xp1),
      ← eVariationOn.Icc_add_Icc _ (h1.trans h2) h3 (Set.mem_univ xj),
      ← eVariationOn.Icc_add_Icc _ h1 h2 (Set.mem_univ xm1)]
    simp
  have hstep_left : uniformGrid a b N j - xm1.1 = (b - a) / N := by
    simp only [xm1, uniformGrid_def]
    have hcast : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by
      simpa using Nat.cast_sub (Nat.succ_le_of_lt hj0)
    rw [hcast]; ring
  have hstep_right : xp1.1 - uniformGrid a b N j = (b - a) / N := by
    simp only [xp1, uniformGrid_def, Nat.cast_add, Nat.cast_one]; ring
  rw [hsplit, eVariationOn_hatBasis_zero_left hab hN j ptA xm1 hstep_left.ge,
    eVariationOn_hatBasis_rise hab hN j xm1 xj hstep_left rfl,
    eVariationOn_hatBasis_fall hab hN j xj xp1 rfl hstep_right,
    eVariationOn_hatBasis_zero_right hab hN j xp1 ptB hstep_right.ge]
  norm_num

/-- **Theorem 4.6(i)** (zero-contraction specialization for endpoint nodes): at `d = 0`, the
boundary FIF basis functions `φ_0` and `φ_N` have total variation `1`. -/
theorem eVariationOn_fifBasis_zero_endpoints {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (hd0 : ∀ i : Fin N, |(0 : Fin N → ℝ) i| < 1) {j : Fin (N + 1)}
    (hj : j = 0 ∨ j = Fin.last N) :
    eVariationOn (fifBasis hab hN 0 hd0 j) Set.univ = 1 := by
  rw [fifBasis_zero_eq_hat]
  let ptA : Set.Icc a b := ⟨a, Set.left_mem_Icc.2 hab.le⟩
  let ptB : Set.Icc a b := ⟨b, Set.right_mem_Icc.2 hab.le⟩
  have hptA : ptA = ⟨uniformGrid a b N 0, uniformGrid_mem_Icc hab.le hN 0⟩ :=
    Subtype.ext (uniformGrid_zero a b N).symm
  have hptB : ptB = ⟨uniformGrid a b N (Fin.last N), uniformGrid_mem_Icc hab.le hN (Fin.last N)⟩ :=
    Subtype.ext (uniformGrid_last hN).symm
  have huniv : (Set.univ : Set (Set.Icc a b)) ∩ Set.Icc ptA ptB = Set.univ := by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨trivial, x.2.1, x.2.2⟩⟩
  rcases hj with rfl | rfl
  · let x1 : Set.Icc a b := ⟨uniformGrid a b N ⟨1, by omega⟩, uniformGrid_mem_Icc hab.le hN _⟩
    have hstep : x1.1 - uniformGrid a b N 0 = (b - a) / N := by simp [x1, uniformGrid_def]
    have hle1 : ptA ≤ x1 := by rw [hptA]; exact uniformGrid_mono hab.le hN (Fin.zero_le _)
    have hle2 : x1 ≤ ptB := by rw [hptB]; exact uniformGrid_mono hab.le hN (Fin.le_last _)
    rw [← huniv, ← eVariationOn.Icc_add_Icc _ hle1 hle2 (Set.mem_univ x1), Set.univ_inter,
      Set.univ_inter, eVariationOn_hatBasis_fall hab hN 0 ptA x1 (uniformGrid_zero a b N).symm
      hstep, eVariationOn_hatBasis_zero_right hab hN 0 x1 ptB hstep.ge, add_zero]
  · let xm1 : Set.Icc a b := ⟨uniformGrid a b N ⟨N - 1, by omega⟩, uniformGrid_mem_Icc hab.le hN _⟩
    have hstep : uniformGrid a b N (Fin.last N) - xm1.1 = (b - a) / N := by
      simp only [xm1, uniformGrid_def, Fin.val_last]
      rw [show ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 by simpa using Nat.cast_sub (Nat.succ_le_of_lt hN)]
      field_simp [(Nat.cast_pos.2 hN).ne']; ring
    have hle1 : ptA ≤ xm1 := by rw [hptA]; exact uniformGrid_mono hab.le hN (Fin.zero_le _)
    have hle2 : xm1 ≤ ptB := by rw [hptB]; exact uniformGrid_mono hab.le hN (Fin.le_last _)
    rw [← huniv, ← eVariationOn.Icc_add_Icc _ hle1 hle2 (Set.mem_univ xm1), Set.univ_inter,
      Set.univ_inter, eVariationOn_hatBasis_zero_left hab hN (Fin.last N) ptA xm1 hstep.ge,
      eVariationOn_hatBasis_rise hab hN (Fin.last N) xm1 ptB hstep (uniformGrid_last hN).symm,
      zero_add]

/-! ### Boundary Counterexample at `∑ i, |d i| = 1` (Takagi Function) -/

private def takagiWalk : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n + 1, k => if k < 2 ^ n then takagiWalk n k + 1 else takagiWalk n (k - 2 ^ n) - 1

private theorem takagiWalk_parity : ∀ n k, k < 2 ^ n → takagiWalk n k % 2 = (n : ℤ) % 2
  | 0, _, _ => by simp [takagiWalk]
  | n + 1, k, hk => by
    simp only [takagiWalk, Nat.cast_add, Nat.cast_one]
    split_ifs with hlt
    · have ih := takagiWalk_parity n k hlt; omega
    · have ih := takagiWalk_parity n (k - 2 ^ n) (by rw [pow_succ'] at hk; omega); omega

private theorem abs_takagi_step (z : ℤ) :
    |z + 1| + |z - 1| = 2 * |z| + if z = 0 then 2 else 0 := by
  rcases lt_trichotomy z 0 with hneg | rfl | hpos
  · rw [abs_of_nonpos (by omega : z + 1 ≤ 0), abs_of_neg (by omega : z - 1 < 0), abs_of_neg hneg]
    simp only [show z ≠ 0 by omega, ↓reduceIte]; omega
  · norm_num
  · rw [abs_of_pos (by omega : 0 < z + 1), abs_of_nonneg (by omega : 0 ≤ z - 1), abs_of_pos hpos]
    simp only [show z ≠ 0 by omega, ↓reduceIte]; omega

private theorem sum_abs_takagiWalk_succ (n : ℕ) :
    ∑ k ∈ Finset.range (2 ^ (n + 1)), |takagiWalk (n + 1) k| =
      2 * (∑ k ∈ Finset.range (2 ^ n), |takagiWalk n k|) +
        2 * ((Finset.range (2 ^ n)).filter fun k ↦ takagiWalk n k = 0).card := by
  rw [pow_succ', two_mul, Finset.sum_range_add]
  have h1 : ∑ k ∈ Finset.range (2 ^ n), |takagiWalk (n + 1) k| =
      ∑ k ∈ Finset.range (2 ^ n), |takagiWalk n k + 1| :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_range] at hk; simp [takagiWalk, hk]
  have h2 : ∑ k ∈ Finset.range (2 ^ n), |takagiWalk (n + 1) (2 ^ n + k)| =
      ∑ k ∈ Finset.range (2 ^ n), |takagiWalk n k - 1| :=
    Finset.sum_congr rfl fun k _ ↦ by simp [takagiWalk]
  rw [h1, h2, ← Finset.sum_add_distrib]; simp_rw [abs_takagi_step]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem card_takagiWalk_eq (n : ℕ) (r : ℤ) :
    ((Finset.range (2 ^ n)).filter fun k ↦ takagiWalk n k = r).card =
      if 0 ≤ (n : ℤ) - r ∧ ((n : ℤ) - r) % 2 = 0 then
        Nat.choose n (((n : ℤ) - r).toNat / 2)
      else 0 := by
  induction n generalizing r with
  | zero =>
    simp only [pow_zero, Finset.range_one, Finset.filter_singleton, takagiWalk, Nat.cast_zero,
      zero_sub]
    split_ifs with hr hcond
    · subst hr; simp
    · exfalso; exact hcond ⟨by omega, by omega⟩
    · exact (Nat.choose_eq_zero_of_lt (by omega : 1 ≤ (-r).toNat / 2)).symm
    · rfl
  | succ n ih =>
    have hsplit : ((Finset.range (2 ^ (n + 1))).filter fun k ↦ takagiWalk (n + 1) k = r).card =
        ((Finset.range (2 ^ n)).filter fun k ↦ takagiWalk n k = r - 1).card +
          ((Finset.range (2 ^ n)).filter fun k ↦ takagiWalk n k = r + 1).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, pow_succ', two_mul,
        Finset.sum_range_add]; congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [takagiWalk, Finset.mem_range.1 hk, ↓reduceIte,
          show takagiWalk n k + 1 = r ↔ takagiWalk n k = r - 1 by omega]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [takagiWalk, show ¬ (2 ^ n + k < 2 ^ n) by omega, ↓reduceIte,
          Nat.add_sub_cancel_left, show takagiWalk n k - 1 = r ↔ takagiWalk n k = r + 1 by omega]
    rw [hsplit, ih (r - 1), ih (r + 1)]
    by_cases h0 : 0 ≤ (n : ℤ) - (r - 1) ∧ ((n : ℤ) - (r - 1)) % 2 = 0 <;>
      by_cases h1 : 0 ≤ (n : ℤ) - (r + 1) ∧ ((n : ℤ) - (r + 1)) % 2 = 0 <;>
      by_cases h2 : 0 ≤ ((n + 1 : ℕ) : ℤ) - r ∧ (((n + 1 : ℕ) : ℤ) - r) % 2 = 0 <;>
      simp only [h0, h1, h2, and_self, ↓reduceIte]
    · set s := (((n + 1 : ℕ) : ℤ) - r).toNat / 2
      rw [show ((n : ℤ) - (r - 1)).toNat / 2 = s by dsimp [s]; omega,
        show ((n : ℤ) - (r + 1)).toNat / 2 = s - 1 by dsimp [s]; omega,
        show s = (s - 1) + 1 by dsimp [s]; omega]
      simp only [Nat.add_sub_cancel]; rw [add_comm, Nat.choose_succ_succ]
    · exfalso; omega
    · rw [show ((n : ℤ) - (r - 1)).toNat / 2 = 0 by omega,
        show (((n + 1 : ℕ) : ℤ) - r).toNat / 2 = 0 by omega,
        Nat.choose_zero_right, Nat.choose_zero_right, add_zero]
    all_goals exfalso; omega

private theorem two_pow_two_mul_le_mul_choose (m : ℕ) :
    2 ^ (2 * m) ≤ (2 * m + 1) * Nat.choose (2 * m) m := by
  calc 2 ^ (2 * m) = ∑ i ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) i :=
        (Nat.sum_range_choose (2 * m)).symm
    _ ≤ ∑ _i ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) m := Finset.sum_le_sum fun i _ ↦
          (Nat.choose_le_middle i (2 * m)).trans_eq (by rw [Nat.mul_div_right m zero_lt_two])
    _ = (2 * m + 1) * Nat.choose (2 * m) m := by simp

private def dyadicUnitPt (n k : ℕ) (hk : k ≤ 2 ^ n) : Set.Icc (0 : ℝ) 1 :=
  ⟨(k : ℝ) / (2 ^ n : ℝ), ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hk)⟩⟩

private theorem takagi_dyadic_diff (d : Fin 2 → ℝ) (hd_eq : d = ![1 / 2, 1 / 2])
    (hd : ∀ i, |d i| < 1) :
    let φ := fif zero_lt_one Nat.two_pos (kroneckerOrd 2 ⟨1, by omega⟩) d hd
    ∀ n k (hk : k < 2 ^ n),
      φ (dyadicUnitPt n (k + 1) (Nat.succ_le_of_lt hk)) - φ (dyadicUnitPt n k hk.le) =
        2 * (takagiWalk n k : ℝ) / (2 ^ n : ℝ) := by
  intro φ
  have hrb0 : ∀ x : Set.Icc (0 : ℝ) 1,
      φ ⟨x.1 / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩ = x.1 + (1 / 2 : ℝ) * φ x := by
    intro x
    have h := fif_rb_eq zero_lt_one Nat.two_pos (kroneckerOrd 2 ⟨1, by omega⟩) d hd 0 x
    have hpt : (⟨affineSubMap 0 1 2 0 x.1, affineSubMap_mem_Icc zero_le_one Nat.two_pos 0 x.2⟩ :
        Set.Icc (0 : ℝ) 1) = ⟨x.1 / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩ := by
      ext; simp [affineSubMap_def]
    rw [hpt] at h; simpa [φ, fifShear_def, fifShift_def, kroneckerOrd_def, hd_eq] using h
  have hrb1 : ∀ x : Set.Icc (0 : ℝ) 1,
      φ ⟨1 / 2 + x.1 / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩ =
        1 - x.1 + (1 / 2 : ℝ) * φ x := by
    intro x
    have h := fif_rb_eq zero_lt_one Nat.two_pos (kroneckerOrd 2 ⟨1, by omega⟩) d hd 1 x
    have hpt : (⟨affineSubMap 0 1 2 1 x.1, affineSubMap_mem_Icc zero_le_one Nat.two_pos 1 x.2⟩ :
        Set.Icc (0 : ℝ) 1) = ⟨1 / 2 + x.1 / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩ := by
      ext; simp [affineSubMap_def, uniformGrid_def]
    rw [hpt] at h
    have hlin : fifShear 0 1 (kroneckerOrd 2 ⟨1, by omega⟩) d 1 * x.1 +
        d 1 * φ x + fifShift 0 1 (kroneckerOrd 2 ⟨1, by omega⟩) d 1 =
        1 - x.1 + (1 / 2 : ℝ) * φ x := by
      simp only [fifShear_def, fifShift_def, kroneckerOrd_def, hd_eq, Matrix.cons_val_one,
        Matrix.cons_val_zero, Fin.isValue]; norm_num; ring
    dsimp only [φ]; rw [h]; exact hlin
  intro n; induction n with
  | zero =>
    intro k hk; have hk0 : k = 0 := (by simpa using hk); simp only [hk0]
    have h0 : dyadicUnitPt 0 0 (by simp) =
        ⟨uniformGrid 0 1 2 0, uniformGrid_mem_Icc zero_le_one Nat.two_pos 0⟩ := by
      ext; simp [dyadicUnitPt]
    have h1 : dyadicUnitPt 0 1 (by simp) = ⟨uniformGrid 0 1 2 (Fin.last 2),
        uniformGrid_mem_Icc zero_le_one Nat.two_pos (Fin.last 2)⟩ := by
      ext; simp [dyadicUnitPt, uniformGrid_def]
    rw [h0, h1, fif_apply_grid, fif_apply_grid]; simp [takagiWalk, kroneckerOrd_def]
  | succ n ih =>
    intro k hk; simp only [takagiWalk]
    split_ifs with hlt
    · have hpt : ∀ j (hj : j ≤ 2 ^ n), dyadicUnitPt (n + 1) j (by rw [pow_succ']; omega) =
          ⟨(dyadicUnitPt n j hj).1 / 2,
            ⟨by linarith [(dyadicUnitPt n j hj).2.1],
              by linarith [(dyadicUnitPt n j hj).2.2]⟩⟩ := by
        intro j hj; ext; simp [dyadicUnitPt, pow_succ']; ring
      rw [hpt k hlt.le, hpt (k + 1) (Nat.succ_le_of_lt hlt), hrb0, hrb0]
      set x₀ := (dyadicUnitPt n k hlt.le).1
      set x₁ := (dyadicUnitPt n (k + 1) (Nat.succ_le_of_lt hlt)).1
      rw [show (x₁ + (1 / 2 : ℝ) * φ (dyadicUnitPt n (k + 1) (Nat.succ_le_of_lt hlt))) -
            (x₀ + (1 / 2 : ℝ) * φ (dyadicUnitPt n k hlt.le)) =
          (x₁ - x₀) + (1 / 2 : ℝ) * (φ (dyadicUnitPt n (k + 1) (Nat.succ_le_of_lt hlt)) -
            φ (dyadicUnitPt n k hlt.le)) by ring, ih k hlt]
      simp only [x₀, x₁, dyadicUnitPt, Int.cast_add, Int.cast_one, Nat.cast_add, Nat.cast_one,
        pow_succ']
      field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]; ring
    · set r := k - 2 ^ n
      have hr : r < 2 ^ n := by rw [pow_succ'] at hk; omega
      have hk_eq : k = 2 ^ n + r := (by omega); have hk1_eq : k + 1 = 2 ^ n + (r + 1) := by omega
      have hpt0 : dyadicUnitPt (n + 1) k hk.le = ⟨1 / 2 + (dyadicUnitPt n r hr.le).1 / 2,
            ⟨by linarith [(dyadicUnitPt n r hr.le).2.1],
              by linarith [(dyadicUnitPt n r hr.le).2.2]⟩⟩ := by
        ext; simp only [dyadicUnitPt, hk_eq, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_succ']
        field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]
      have hpt1 : dyadicUnitPt (n + 1) (k + 1) (Nat.succ_le_of_lt hk) =
          ⟨1 / 2 + (dyadicUnitPt n (r + 1) (Nat.succ_le_of_lt hr)).1 / 2,
            ⟨by linarith [(dyadicUnitPt n (r + 1) (Nat.succ_le_of_lt hr)).2.1],
              by linarith [(dyadicUnitPt n (r + 1) (Nat.succ_le_of_lt hr)).2.2]⟩⟩ := by
        ext
        simp only [dyadicUnitPt, hk1_eq, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_succ']
        field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]
      rw [hpt0, hpt1, hrb1, hrb1]
      set x₀ := (dyadicUnitPt n r hr.le).1
      set x₁ := (dyadicUnitPt n (r + 1) (Nat.succ_le_of_lt hr)).1
      rw [show (1 - x₁ + (1 / 2 : ℝ) * φ (dyadicUnitPt n (r + 1) (Nat.succ_le_of_lt hr))) -
            (1 - x₀ + (1 / 2 : ℝ) * φ (dyadicUnitPt n r hr.le)) =
          -(x₁ - x₀) + (1 / 2 : ℝ) * (φ (dyadicUnitPt n (r + 1) (Nat.succ_le_of_lt hr)) -
            φ (dyadicUnitPt n r hr.le)) by ring, ih r hr]
      simp only [x₀, x₁, dyadicUnitPt, Int.cast_sub, Int.cast_one, Nat.cast_add, Nat.cast_one,
        pow_succ']
      field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]; ring

/-- **Boundary Counterexample at `∑ i, |d i| = 1` (Takagi function)**: for `N = 2`,
`d = ![1 / 2, 1 / 2]`, and `j = 1`, we have `∑ i, |d i| = 1`, yet `φ_1` is the Takagi function
whose total variation on `[0, 1]` is `⊤`. -/
theorem eVariationOn_takagiBasis_eq_top (d : Fin 2 → ℝ) (hd_eq : d = ![1 / 2, 1 / 2])
    (hd : ∀ i, |d i| < 1) : ∑ i : Fin 2, |d i| = 1 ∧
      eVariationOn (fifBasis zero_lt_one Nat.two_pos d hd ⟨1, by omega⟩) Set.univ = ⊤ := by
  refine ⟨by subst hd_eq; simp [Fin.sum_univ_two]; norm_num, ?_⟩
  rw [fifBasis_eq_fif]
  set φ := fif zero_lt_one Nat.two_pos (kroneckerOrd 2 ⟨1, by omega⟩) d hd
  let S : ℕ → ℤ := fun n ↦ ∑ k ∈ Finset.range (2 ^ n), |takagiWalk n k|
  let V : ℕ → ℝ := fun n ↦ 2 * (S n : ℝ) / (2 ^ n : ℝ)
  have hV_le : ∀ n : ℕ, ENNReal.ofReal (V n) ≤ eVariationOn φ Set.univ := by
    intro n
    let u : ℕ → Set.Icc (0 : ℝ) 1 := fun k ↦ dyadicUnitPt n (min k (2 ^ n)) (Nat.min_le_right _ _)
    have hu : Monotone u := fun p q hpq ↦ by
      change (dyadicUnitPt n (min p (2 ^ n)) _).1 ≤ (dyadicUnitPt n (min q (2 ^ n)) _).1
      dsimp only [dyadicUnitPt]
      have : ((min p (2 ^ n) : ℕ) : ℝ) ≤ ((min q (2 ^ n) : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
      gcongr
    have hsum_eq : ∑ k ∈ Finset.range (2 ^ n), edist (φ (u (k + 1))) (φ (u k)) =
        ENNReal.ofReal (V n) := by
      have hterm : ∀ k ∈ Finset.range (2 ^ n), edist (φ (u (k + 1))) (φ (u k)) =
          ENNReal.ofReal (2 * |(takagiWalk n k : ℝ)| / (2 ^ n : ℝ)) := by
        intro k hk; rw [Finset.mem_range] at hk
        have h1 : u k = dyadicUnitPt n k hk.le := by
          dsimp only [u]; simp only [Nat.min_eq_left hk.le]
        have h2 : u (k + 1) = dyadicUnitPt n (k + 1) (Nat.succ_le_of_lt hk) := by
          dsimp only [u]; simp only [Nat.min_eq_left (Nat.succ_le_of_lt hk)]
        rw [h1, h2, edist_dist, Real.dist_eq, takagi_dyadic_diff d hd_eq hd n k hk, abs_div,
          abs_mul, abs_of_pos zero_lt_two, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
      rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      congr 1; dsimp only [V, S]
      simp_rw [← Int.cast_abs, ← Finset.sum_div, ← Finset.mul_sum, Int.cast_sum]
    rw [← hsum_eq]; exact eVariationOn.sum_le hu fun _ ↦ Set.mem_univ _
  have hV_odd : ∀ m : ℕ, V (2 * m + 2) = V (2 * m + 1) := fun m ↦ by
    have hzero : ((Finset.range (2 ^ (2 * m + 1))).filter
        fun k ↦ takagiWalk (2 * m + 1) k = 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro k hk h0
      rw [Finset.mem_range] at hk; have := takagiWalk_parity (2 * m + 1) k hk; omega
    have hS : S (2 * m + 2) = 2 * S (2 * m + 1) := by
      dsimp only [S]; rw [sum_abs_takagiWalk_succ (2 * m + 1), hzero]; ring
    dsimp only [V]; rw [hS, Int.cast_mul, Int.cast_ofNat, pow_succ' (2 : ℝ) (2 * m + 1)]; ring
  have hV_even : ∀ m : ℕ, V (2 * m) + 1 / ((m : ℝ) + 1) ≤ V (2 * m + 1) := fun m ↦ by
    have hS : S (2 * m + 1) = 2 * S (2 * m) + 2 * (Nat.choose (2 * m) m : ℤ) := by
      dsimp only [S]; rw [sum_abs_takagiWalk_succ (2 * m), card_takagiWalk_eq]; simp; congr 2; omega
    have hch_ge : (2 : ℝ) ^ (2 * m) ≤ ((2 * m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by
      exact_mod_cast two_pow_two_mul_le_mul_choose m
    have hdiv_ge : 1 / ((2 * m : ℝ) + 1) ≤ (Nat.choose (2 * m) m : ℝ) / (2 ^ (2 * m) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hhalf_ge : 1 / ((m : ℝ) + 1) ≤ 2 * (1 / ((2 * m : ℝ) + 1)) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    dsimp only [V]; rw [hS, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, pow_succ' (2 : ℝ) (2 * m)]
    have hstep_eq : 2 * (2 * (S (2 * m) : ℝ) + 2 * (Nat.choose (2 * m) m : ℝ)) /
        (2 * (2 ^ (2 * m) : ℝ)) = 2 * (S (2 * m) : ℝ) / (2 ^ (2 * m) : ℝ) +
          2 * ((Nat.choose (2 * m) m : ℝ) / (2 ^ (2 * m) : ℝ)) := by
      field_simp [show (2 : ℝ) ^ (2 * m) ≠ 0 by positivity]
    linarith [hdiv_ge, hhalf_ge, hstep_eq]
  have hV_lower : ∀ M : ℕ, ∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1) ≤ V (2 * M) := fun M ↦ by
    induction M with
    | zero => simp [V, S]
    | succ M ih =>
      rw [Finset.sum_range_succ, show 2 * (M + 1) = 2 * M + 2 by omega]
      linarith [hV_odd M, hV_even M]
  have hharm : ∀ K : ℕ, (K : ℝ) / 2 ≤ ∑ m ∈ Finset.range (2 ^ K), 1 / ((m : ℝ) + 1) := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [pow_succ', two_mul, Finset.sum_range_add, Nat.cast_add, Nat.cast_one]
      have hblock : (1 / 2 : ℝ) ≤ ∑ m ∈ Finset.range (2 ^ K), 1 / (((2 ^ K + m : ℕ) : ℝ) + 1) := by
        calc (1 / 2 : ℝ) = ∑ _m ∈ Finset.range (2 ^ K), (1 / (2 ^ (K + 1) : ℝ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ', Nat.cast_pow,
                Nat.cast_ofNat]; field_simp [show (2 : ℝ) ^ K ≠ 0 by positivity]
          _ ≤ ∑ m ∈ Finset.range (2 ^ K), 1 / (((2 ^ K + m : ℕ) : ℝ) + 1) :=
              Finset.sum_le_sum fun m hm ↦ one_div_le_one_div_of_le (by positivity)
                (by rw [Finset.mem_range] at hm; exact_mod_cast (by rw [pow_succ']; omega :
                  2 ^ K + m + 1 ≤ 2 ^ (K + 1)))
      linarith
  by_contra hnot_top; obtain ⟨K, hK⟩ := exists_nat_gt (2 * (eVariationOn φ Set.univ).toReal)
  have hle_real : V (2 * (2 ^ K)) ≤ (eVariationOn φ Set.univ).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hnot_top).1 (hV_le (2 * (2 ^ K)))
  linarith [hV_lower (2 ^ K), hharm K]

/-! ### Second-Difference Grid Growth and Infinite Variation for `1 < ∑ i, |d i|` -/

private def refinedGridPt {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (n m : ℕ) (hm : m ≤ N ^ n) : Set.Icc a b := ⟨a + (m : ℝ) * (b - a) / (N ^ n : ℝ),
    ⟨by have hba : 0 ≤ b - a := sub_nonneg.2 hab.le; have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have hpow : (0 : ℝ) < N ^ n := pow_pos (Nat.cast_pos.2 hN) n
        exact le_add_of_nonneg_right (by positivity),
     by have hba : 0 < b - a := sub_pos.2 hab
        have hpow : (0 : ℝ) < N ^ n := pow_pos (Nat.cast_pos.2 hN) n
        have hm' : (m : ℝ) ≤ (N ^ n : ℝ) := by exact_mod_cast hm
        have : (m : ℝ) * (b - a) / (N ^ n : ℝ) ≤ b - a := by rw [div_le_iff₀ hpow]; nlinarith
        linarith⟩⟩

private theorem affineSubMap_refinedGridPt {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (i : Fin N) (n m : ℕ) (hm : m ≤ N ^ n) : subIccMap hab hN i (refinedGridPt hab hN n m hm) =
      refinedGridPt hab hN (n + 1) (i.val * N ^ n + m)
        (by rw [pow_succ']; nlinarith [i.isLt]) := by
  ext; have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  have hpow_ne : (N : ℝ) ^ n ≠ 0 := pow_ne_zero n hN_ne
  simp only [subIccMap, refinedGridPt, affineSubMap_def, uniformGrid_def, Fin.val_castSucc,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_succ']
  field_simp [hN_ne, hpow_ne]; ring

private def gridSecondDiffSum {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (g : Set.Icc a b → ℝ) (n : ℕ) : ℝ := ∑ m ∈ Finset.range (N ^ n - 1),
    |g (refinedGridPt hab hN n (min (m + 2) (N ^ n)) (Nat.min_le_right _ _)) -
      2 * g (refinedGridPt hab hN n (min (m + 1) (N ^ n)) (Nat.min_le_right _ _)) +
      g (refinedGridPt hab hN n (min m (N ^ n)) (Nat.min_le_right _ _))|

private theorem gridSecondDiffSum_le_two_eVariationOn {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (g : Set.Icc a b → ℝ) (n : ℕ) :
    ENNReal.ofReal (gridSecondDiffSum hab hN g n) ≤ 2 * eVariationOn g Set.univ := by
  have hpow1 : 1 ≤ N ^ n := Nat.one_le_pow n N hN
  let u : ℕ → Set.Icc a b := fun k ↦ refinedGridPt hab hN n (min k (N ^ n)) (Nat.min_le_right _ _)
  have hu : Monotone u := fun p q hpq ↦ by
    change (refinedGridPt hab hN n (min p (N ^ n)) _).1 ≤
      (refinedGridPt hab hN n (min q (N ^ n)) _).1
    dsimp only [refinedGridPt]
    have := sub_nonneg.2 hab.le; have : (0 : ℝ) < N ^ n := pow_pos (Nat.cast_pos.2 hN) n
    have : ((min p (N ^ n) : ℕ) : ℝ) ≤ ((min q (N ^ n) : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
    gcongr
  let V : ℝ := ∑ k ∈ Finset.range (N ^ n), |g (u (k + 1)) - g (u k)|
  have hV_var : ENNReal.ofReal V ≤ eVariationOn g Set.univ := by
    have hsum : ∑ k ∈ Finset.range (N ^ n), edist (g (u (k + 1))) (g (u k)) = ENNReal.ofReal V := by
      simp_rw [edist_dist, Real.dist_eq]; rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    rw [← hsum]; exact eVariationOn.sum_le hu fun _ ↦ Set.mem_univ _
  have hW_le : gridSecondDiffSum hab hN g n ≤ 2 * V := by
    dsimp only [gridSecondDiffSum]
    have hsub1 : ∑ m ∈ Finset.range (N ^ n - 1), |g (u (m + 1)) - g (u m)| ≤ V :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
        fun _ _ _ ↦ abs_nonneg _
    have hsub2 : ∑ m ∈ Finset.range (N ^ n - 1), |g (u (m + 1 + 1)) - g (u (m + 1))| ≤ V := by
      have h1 : 1 + (N ^ n - 1) = N ^ n := by omega
      have hV_split : V = (∑ k ∈ Finset.range 1, |g (u (k + 1)) - g (u k)|) +
          ∑ k ∈ Finset.Ico 1 (N ^ n), |g (u (k + 1)) - g (u k)| :=
        (Finset.sum_range_add_sum_Ico _ hpow1).symm
      have hshift : ∑ m ∈ Finset.range (N ^ n - 1), |g (u (m + 1 + 1)) - g (u (m + 1))| =
          ∑ k ∈ Finset.Ico 1 (N ^ n), |g (u (k + 1)) - g (u k)| := by
        let F : ℕ → ℝ := fun k ↦ |g (u (k + 1)) - g (u k)|
        rw [Finset.range_eq_Ico]
        have hsub : ∀ x : ℕ, |g (u (x + 1 + 1)) - g (u (x + 1))| = F (1 + x) := fun x ↦ by
          dsimp [F]; simp only [Nat.add_comm 1 x]
        simp_rw [hsub]; rw [Finset.sum_Ico_add, zero_add, Nat.add_comm (N ^ n - 1) 1, h1]
      rw [hshift]; linarith [hV_split, Finset.sum_nonneg (s := Finset.range 1) fun k _ ↦
        abs_nonneg (g (u (k + 1)) - g (u k))]
    calc ∑ m ∈ Finset.range (N ^ n - 1), |g (u (m + 2)) - 2 * g (u (m + 1)) + g (u m)|
        ≤ ∑ m ∈ Finset.range (N ^ n - 1),
            (|g (u (m + 1 + 1)) - g (u (m + 1))| + |g (u (m + 1)) - g (u m)|) :=
          Finset.sum_le_sum fun m _ ↦ by
            rw [show g (u (m + 2)) - 2 * g (u (m + 1)) + g (u m) =
              (g (u (m + 1 + 1)) - g (u (m + 1))) - (g (u (m + 1)) - g (u m)) by ring]
            exact abs_sub _ _
      _ = (∑ m ∈ Finset.range (N ^ n - 1), |g (u (m + 1 + 1)) - g (u (m + 1))|) +
            (∑ m ∈ Finset.range (N ^ n - 1), |g (u (m + 1)) - g (u m)|) := Finset.sum_add_distrib
      _ ≤ 2 * V := by linarith
  calc ENNReal.ofReal (gridSecondDiffSum hab hN g n)
      ≤ ENNReal.ofReal (2 * V) := ENNReal.ofReal_le_ofReal hW_le
    _ = 2 * ENNReal.ofReal V := by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    _ ≤ 2 * eVariationOn g Set.univ := mul_le_mul_of_nonneg_left hV_var zero_le_two

private theorem gridSecondDiffSum_fif_succ {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (n : ℕ) :
    (∑ i : Fin N, |d i|) * gridSecondDiffSum hab hN (fif hab hN y d hd) n ≤
      gridSecondDiffSum hab hN (fif hab hN y d hd) (n + 1) := by
  have hpow1 : 1 ≤ N ^ n := Nat.one_le_pow n N hN
  have hpow1' : 1 ≤ N ^ (n + 1) := Nat.one_le_pow (n + 1) N hN
  let f := fif hab hN y d hd
  let term : ℕ → ℝ := fun k ↦ if hk : k < N ^ (n + 1) - 1 then
      |f (refinedGridPt hab hN (n + 1) (k + 2) (by omega)) -
        2 * f (refinedGridPt hab hN (n + 1) (k + 1) (by omega)) +
        f (refinedGridPt hab hN (n + 1) k (by omega))|
    else 0
  have hW_succ : gridSecondDiffSum hab hN f (n + 1) =
      ∑ k ∈ Finset.range (N ^ (n + 1) - 1), term k := by
    dsimp only [gridSecondDiffSum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp only [term, hk, ↓reduceDIte, Nat.min_eq_left (by omega : k + 2 ≤ N ^ (n + 1)),
      Nat.min_eq_left (by omega : k + 1 ≤ N ^ (n + 1)),
      Nat.min_eq_left (by omega : k ≤ N ^ (n + 1))]
  let emb : Fin N × ℕ → ℕ := fun p ↦ p.1.val * N ^ n + p.2
  have hemb_lt : ∀ (i : Fin N) (m : ℕ), m < N ^ n - 1 → emb (i, m) < N ^ (n + 1) - 1 := by
    intro i m hm; dsimp only [emb]
    have hi1 : (i.val + 1) * N ^ n ≤ N ^ (n + 1) := by
      rw [pow_succ']; exact Nat.mul_le_mul_right _ i.isLt
    have hadd : (i.val + 1) * N ^ n = i.val * N ^ n + N ^ n := (by ring); omega
  have hemb_inj : Set.InjOn emb ↑((Finset.univ : Finset (Fin N)) ×ˢ Finset.range (N ^ n - 1)) := by
    rw [Finset.coe_product]; rintro ⟨i₁, m₁⟩ hp₁ ⟨i₂, m₂⟩ hp₂ heq
    simp only [Set.mem_prod, Finset.mem_coe, Finset.mem_univ, Finset.mem_range, true_and] at hp₁ hp₂
    dsimp only [emb] at heq
    have hdiv1 : (i₁.val * N ^ n + m₁) / N ^ n = i₁.val := by
      rw [mul_comm i₁.val, Nat.mul_add_div (pow_pos hN n), Nat.div_eq_of_lt (by omega), add_zero]
    have hdiv2 : (i₂.val * N ^ n + m₂) / N ^ n = i₂.val := by
      rw [mul_comm i₂.val, Nat.mul_add_div (pow_pos hN n), Nat.div_eq_of_lt (by omega), add_zero]
    have hi : i₁ = i₂ := Fin.ext (by rw [← hdiv1, heq, hdiv2])
    subst hi; exact Prod.ext rfl (by omega)
  have hemb_maps : Set.MapsTo emb ↑((Finset.univ : Finset (Fin N)) ×ˢ Finset.range (N ^ n - 1))
        ↑(Finset.range (N ^ (n + 1) - 1)) := by
    rw [Finset.coe_product]; rintro ⟨i, m⟩ hp
    simp only [Set.mem_prod, Finset.mem_coe, Finset.mem_univ, Finset.mem_range, true_and] at hp ⊢
    exact hemb_lt i m hp
  have hsum_le : ∑ p ∈ (Finset.univ : Finset (Fin N)) ×ˢ Finset.range (N ^ n - 1), term (emb p) ≤
      ∑ k ∈ Finset.range (N ^ (n + 1) - 1), term k :=
    Finset.sum_le_sum_of_injOn emb hemb_inj
      (fun _ hp ↦ by
        rcases Finset.mem_image.1 hp with ⟨p, hp', rfl⟩
        exact Finset.mem_coe.1 (hemb_maps (Finset.mem_coe.2 hp')))
      (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by dsimp only [term]; split_ifs <;> positivity)
  have hterm_emb : ∀ (i : Fin N) (m : ℕ) (hm : m < N ^ n - 1),
      term (emb (i, m)) =
        |d i| * |f (refinedGridPt hab hN n (m + 2) (by omega)) -
          2 * f (refinedGridPt hab hN n (m + 1) (by omega)) +
          f (refinedGridPt hab hN n m (by omega))| := by
    intro i m hm; have hk_lt : emb (i, m) < N ^ (n + 1) - 1 := hemb_lt i m hm
    simp only [term, hk_lt, ↓reduceDIte]
    have hpt0 : refinedGridPt hab hN (n + 1) (emb (i, m)) (by omega) =
        subIccMap hab hN i (refinedGridPt hab hN n m (by omega)) :=
      (affineSubMap_refinedGridPt hab hN i n m (by omega)).symm
    have hpt : ∀ r (hr : r ≤ 2),
        refinedGridPt hab hN (n + 1) (emb (i, m) + r) (by omega) =
          subIccMap hab hN i (refinedGridPt hab hN n (m + r) (by omega)) := by
      intro r hr; have hidx : emb (i, m) + r = i.val * N ^ n + (m + r) := by dsimp [emb]; omega
      simp_rw [hidx]; exact (affineSubMap_refinedGridPt hab hN i n (m + r) (by omega)).symm
    rw [hpt0, hpt 1 (by omega), hpt 2 (by omega)]; dsimp only [subIccMap, f]
    rw [fif_rb_eq hab hN y d hd i, fif_rb_eq hab hN y d hd i, fif_rb_eq hab hN y d hd i]
    have hlin_cancel :
        (fifShear a b y d i * (refinedGridPt hab hN n (m + 2) (by omega)).1 +
          d i * fif hab hN y d hd (refinedGridPt hab hN n (m + 2) (by omega)) +
          fifShift a b y d i) -
        2 * (fifShear a b y d i * (refinedGridPt hab hN n (m + 1) (by omega)).1 +
          d i * fif hab hN y d hd (refinedGridPt hab hN n (m + 1) (by omega)) +
          fifShift a b y d i) +
        (fifShear a b y d i * (refinedGridPt hab hN n m (by omega)).1 +
          d i * fif hab hN y d hd (refinedGridPt hab hN n m (by omega)) +
          fifShift a b y d i) =
        d i * (fif hab hN y d hd (refinedGridPt hab hN n (m + 2) (by omega)) -
          2 * fif hab hN y d hd (refinedGridPt hab hN n (m + 1) (by omega)) +
          fif hab hN y d hd (refinedGridPt hab hN n m (by omega))) := by
      simp only [refinedGridPt, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; ring
    rw [hlin_cancel, abs_mul]
  rw [hW_succ]
  calc (∑ i : Fin N, |d i|) * gridSecondDiffSum hab hN f n
      = ∑ i : Fin N, ∑ m ∈ Finset.range (N ^ n - 1),
          |d i| * |f (refinedGridPt hab hN n (min (m + 2) (N ^ n)) (Nat.min_le_right _ _)) -
            2 * f (refinedGridPt hab hN n (min (m + 1) (N ^ n)) (Nat.min_le_right _ _)) +
            f (refinedGridPt hab hN n (min m (N ^ n)) (Nat.min_le_right _ _))| := by
        dsimp only [gridSecondDiffSum]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    _ = ∑ p ∈ (Finset.univ : Finset (Fin N)) ×ˢ Finset.range (N ^ n - 1), term (emb p) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        simp only [Nat.min_eq_left (by omega : m + 2 ≤ N ^ n),
          Nat.min_eq_left (by omega : m + 1 ≤ N ^ n), Nat.min_eq_left (by omega : m ≤ N ^ n)]
        exact (hterm_emb i m hm).symm
    _ ≤ ∑ k ∈ Finset.range (N ^ (n + 1) - 1), term k := hsum_le

private theorem gridSecondDiffSum_one_eq {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) :
    gridSecondDiffSum hab hN (fif hab hN y d hd) 1 =
      ∑ m ∈ (Finset.range (N - 1)).attach,
        have hm : m.1 < N - 1 := Finset.mem_range.1 m.2
        |y ⟨m.1 + 2, by omega⟩ - 2 * y ⟨m.1 + 1, by omega⟩ + y ⟨m.1, by omega⟩| := by
  dsimp only [gridSecondDiffSum]; simp only [pow_one]; rw [← Finset.sum_attach]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm : m.1 < N - 1 := Finset.mem_range.1 m.2
  have hpt : ∀ k (hk : k ≤ N),
      refinedGridPt hab hN 1 k (by simpa using hk) =
        ⟨uniformGrid a b N ⟨k, Nat.lt_succ_of_le hk⟩, uniformGrid_mem_Icc hab.le hN _⟩ := by
    intro k hk; ext; simp [refinedGridPt, uniformGrid_def]
  congr 1
  simp only [Nat.min_eq_left (by omega : m.1 + 2 ≤ N),
    Nat.min_eq_left (by omega : m.1 + 1 ≤ N), Nat.min_eq_left (by omega : m.1 ≤ N)]
  rw [hpt _ (by omega), hpt _ (by omega), hpt _ (by omega),
    fif_apply_grid, fif_apply_grid, fif_apply_grid]

/-- **Corollary 4.7 (non-collinear infinite variation)**: whenever `2 ≤ N`, `1 < ∑ i, |d i|`, and
the interpolation ordinates `y` are not collinear, the FIF has infinite total variation. -/
theorem eVariationOn_fif_eq_top_of_not_collinear {a b : ℝ} (hab : a < b) {N : ℕ} (hN2 : 2 ≤ N)
    (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1)
    (hsum : 1 < ∑ i : Fin N, |d i|)
    (hnc : ∃ j : Fin (N - 1),
      y ⟨j.val + 2, by omega⟩ - 2 * y ⟨j.val + 1, by omega⟩ + y ⟨j.val, by omega⟩ ≠ 0) :
    let hN : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_two hN2
    eVariationOn (fif hab hN y d hd) Set.univ = ⊤ := by
  intro hN; rcases hnc with ⟨j₀, hj₀⟩
  let S : ℝ := ∑ i : Fin N, |d i|; have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  let W₁ : ℝ := gridSecondDiffSum hab hN (fif hab hN y d hd) 1
  have hW₁_pos : 0 < W₁ := by
    dsimp only [W₁]; rw [gridSecondDiffSum_one_eq]
    have hle : |y ⟨j₀.val + 2, by omega⟩ - 2 * y ⟨j₀.val + 1, by omega⟩ + y ⟨j₀.val, by omega⟩| ≤
        ∑ m ∈ (Finset.range (N - 1)).attach,
          have hm : m.1 < N - 1 := Finset.mem_range.1 m.2
          |y ⟨m.1 + 2, by omega⟩ - 2 * y ⟨m.1 + 1, by omega⟩ + y ⟨m.1, by omega⟩| :=
      Finset.single_le_sum (f := fun m : {x // x ∈ Finset.range (N - 1)} ↦
          have hm : m.1 < N - 1 := Finset.mem_range.1 m.2
          |y ⟨m.1 + 2, by omega⟩ - 2 * y ⟨m.1 + 1, by omega⟩ + y ⟨m.1, by omega⟩|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_attach _ ⟨j₀.val, Finset.mem_range.2 j₀.isLt⟩)
    exact lt_of_lt_of_le (abs_pos.2 hj₀) hle
  have hW_grow : ∀ k : ℕ, S ^ k * W₁ ≤ gridSecondDiffSum hab hN (fif hab hN y d hd) (1 + k) := by
    intro k; induction k with
    | zero => simp [W₁]
    | succ k ih =>
      rw [pow_succ', mul_assoc, show 1 + (k + 1) = (1 + k) + 1 by omega]
      calc S * (S ^ k * W₁) ≤ S * gridSecondDiffSum hab hN (fif hab hN y d hd) (1 + k) :=
            mul_le_mul_of_nonneg_left ih hS0
        _ ≤ gridSecondDiffSum hab hN (fif hab hN y d hd) ((1 + k) + 1) :=
            gridSecondDiffSum_fif_succ hab hN y d hd (1 + k)
  by_contra hnot_top
  have hfin : 2 * eVariationOn (fif hab hN y d hd) Set.univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top hnot_top
  have ht : Tendsto (fun k : ℕ ↦ S ^ k * W₁) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hW₁_pos (tendsto_pow_atTop_atTop_of_one_lt hsum)
  obtain ⟨k, hk⟩ :=
    (ht.eventually_gt_atTop (2 * eVariationOn (fif hab hN y d hd) Set.univ).toReal).exists
  have hle_real : gridSecondDiffSum hab hN (fif hab hN y d hd) (1 + k) ≤
      (2 * eVariationOn (fif hab hN y d hd) Set.univ).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).1
      (gridSecondDiffSum_le_two_eVariationOn hab hN (fif hab hN y d hd) (1 + k))
  linarith [hW_grow k]

/-- Every FIF basis function `φ_j(·; d)` (`j : Fin (N + 1)`) has infinite total variation on
`[a, b]` whenever `0 < N`, `∀ i, |d i| < 1`, and `1 < ∑ i, |d i|`. -/
theorem eVariationOn_fifBasis_eq_top_of_sum_gt_one {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1) (hsum : 1 < ∑ i : Fin N, |d i|) (j : Fin (N + 1)) :
    eVariationOn (fifBasis hab hN d hd j) Set.univ = ⊤ := by
  have hN2 : 2 ≤ N := by
    by_contra hlt; have hN1 : N = 1 := by omega
    subst hN1; rw [Fin.sum_univ_one] at hsum; linarith [hd 0]
  rw [fifBasis_eq_fif]
  refine eVariationOn_fif_eq_top_of_not_collinear hab hN2 (kroneckerOrd N j) d hd hsum ?_
  rcases eq_or_ne j.val 0 with hj0 | hj0
  · refine ⟨⟨0, by omega⟩, ?_⟩
    simp [kroneckerOrd_def, show (⟨0, by omega⟩ : Fin (N + 1)) = j by ext; simp [hj0],
      show (⟨1, by omega⟩ : Fin (N + 1)) ≠ j by simp [Fin.ext_iff, hj0],
      show (⟨2, by omega⟩ : Fin (N + 1)) ≠ j by simp [Fin.ext_iff, hj0]]
  · rcases eq_or_ne j.val N with hjN | hjN
    · refine ⟨⟨N - 2, by omega⟩, ?_⟩
      simp [kroneckerOrd_def, show (⟨N - 2, by omega⟩ : Fin (N + 1)) ≠ j by
          simp [Fin.ext_iff]; omega,
        show (⟨N - 2 + 1, by omega⟩ : Fin (N + 1)) ≠ j by simp [Fin.ext_iff]; omega,
        show (⟨N - 2 + 2, by omega⟩ : Fin (N + 1)) = j by ext; simp; omega]
    · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
      simp [kroneckerOrd_def, show (⟨j.val - 1, by omega⟩ : Fin (N + 1)) ≠ j by
          simp [Fin.ext_iff]; omega,
        show (⟨j.val - 1 + 1, by omega⟩ : Fin (N + 1)) = j by ext; simp; omega,
        show (⟨j.val - 1 + 2, by omega⟩ : Fin (N + 1)) ≠ j by simp [Fin.ext_iff]; omega]

/-- **Corollary 4.7 (affine collapse under finite variation)**: in the fractal regime
`1 < ∑ i, |d i|`, any FIF with finite total variation collapses identically to the single affine
segment connecting `(a, y₀)` to `(b, yN)`. -/
theorem fif_eq_linearBoundaryMap_of_boundedVariationOn {a b : ℝ} (hab : a < b) {N : ℕ}
    (hN2 : 2 ≤ N) (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1)
    (hsum : 1 < ∑ i : Fin N, |d i|)
    (hbv : BoundedVariationOn
      (fif hab (Nat.lt_of_lt_of_le Nat.zero_lt_two hN2) y d hd) Set.univ) :
    let hN : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_two hN2
    fif hab hN y d hd = (linearBoundaryMap hab (y 0) (y (Fin.last N))).1 := by
  intro hN
  have hcol : ∀ m (hm : m < N - 1),
      y ⟨m + 2, by omega⟩ - 2 * y ⟨m + 1, by omega⟩ + y ⟨m, by omega⟩ = 0 := fun m hm ↦ by
    by_contra hne
    exact hbv (eVariationOn_fif_eq_top_of_not_collinear hab hN2 y d hd hsum ⟨⟨m, hm⟩, hne⟩)
  have harith : ∀ k (hk : k ≤ N),
      y ⟨k, Nat.lt_succ_of_le hk⟩ = y 0 + (k : ℝ) * (y ⟨1, by omega⟩ - y 0) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · rcases eq_or_ne k 1 with rfl | hk1
        · simp
        · have hstep := hcol (k - 2) (by omega)
          have hidx1 : (⟨k - 2 + 1, by omega⟩ : Fin (N + 1)) =
              ⟨k - 1, Nat.lt_succ_of_le (by omega)⟩ := by ext; simp; omega
          have hidx2 : (⟨k - 2 + 2, by omega⟩ : Fin (N + 1)) =
              ⟨k, Nat.lt_succ_of_le hk⟩ := by ext; simp; omega
          rw [hidx1, hidx2] at hstep
          have heq1 := ih (k - 1) (by omega) (by omega)
          have heq2 := ih (k - 2) (by omega) (by omega)
          have hcast1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            simpa using Nat.cast_sub (by omega : 1 ≤ k)
          have hcast2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
            simpa using Nat.cast_sub (by omega : 2 ≤ k)
          rw [hcast1] at heq1; rw [hcast2] at heq2; linarith
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 hN).ne'
  have hslope : y ⟨1, by omega⟩ - y 0 = (y (Fin.last N) - y 0) / N := by
    have h := harith N le_rfl; change y (Fin.last N) = _ at h; rw [eq_div_iff hN_ne]; linarith
  have hy_val : ∀ k : Fin (N + 1),
      y k = y 0 + (k : ℝ) * ((y (Fin.last N) - y 0) / N) := fun k ↦ by
    rw [harith k.val (Nat.le_of_lt_succ k.isLt), hslope]
  symm; apply eq_fif_of_rb_eq hab hN y d hd; intro i x
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  simp only [linearBoundaryMap_apply, affineSubMap_def, uniformGrid_def, fifShift_def,
    fifShear_def, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
    hy_val i.castSucc, hy_val i.succ]
  field_simp [hN_ne, hba]; ring

/-- **Corollary 4.7 (Smooth Approximation Obstruction)**: for any non-affine continuous function
`f` on `[a, b]`, there exists `ε > 0` such that in the fractal regime `1 < ∑ i, |d i|` no
finite-variation FIF can approximate `f` within `ε`, and every FIF approximating `f` within `ε`
has infinite total variation. -/
theorem smooth_approximation_obstruction {a b : ℝ} (hab : a < b) {N : ℕ} (hN2 : 2 ≤ N)
    (f : C(Set.Icc a b, ℝ))
    (hne : f ≠ (linearBoundaryMap hab
      (f ⟨a, Set.left_mem_Icc.2 hab.le⟩) (f ⟨b, Set.right_mem_Icc.2 hab.le⟩)).1) :
    let hN : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_two hN2
    ∃ ε > 0, ∀ (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1),
      1 < ∑ i : Fin N, |d i| →
      ‖f - fif hab hN y d hd‖ < ε →
      ¬ BoundedVariationOn (fif hab hN y d hd) Set.univ ∧
        eVariationOn (fif hab hN y d hd) Set.univ = ⊤ := by
  intro hN
  let ptA : Set.Icc a b := ⟨a, Set.left_mem_Icc.2 hab.le⟩
  let ptB : Set.Icc a b := ⟨b, Set.right_mem_Icc.2 hab.le⟩
  let Lf := (linearBoundaryMap hab (f ptA) (f ptB)).1
  have hnorm_pos : 0 < ‖f - Lf‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  refine ⟨‖f - Lf‖ / 2, half_pos hnorm_pos, fun y d hd hsum happrox ↦ ?_⟩
  suffices hnot_bv : ¬ BoundedVariationOn (fif hab hN y d hd) Set.univ from
    ⟨hnot_bv, by by_contra hne_top; exact hnot_bv hne_top⟩
  intro hbv; have hfif_eq := fif_eq_linearBoundaryMap_of_boundedVariationOn hab hN2 y d hd hsum hbv
  let Ly := (linearBoundaryMap hab (y 0) (y (Fin.last N))).1; have hba : 0 < b - a := sub_pos.2 hab
  have ha_err : |y 0 - f ptA| ≤ ‖f - Ly‖ := by
    rw [← (linearBoundaryMap hab (y 0) (y (Fin.last N))).2.1, abs_sub_comm]
    simpa [Real.norm_eq_abs] using (f - Ly).norm_coe_le_norm ptA
  have hb_err : |y (Fin.last N) - f ptB| ≤ ‖f - Ly‖ := by
    rw [← (linearBoundaryMap hab (y 0) (y (Fin.last N))).2.2, abs_sub_comm]
    simpa [Real.norm_eq_abs] using (f - Ly).norm_coe_le_norm ptB
  have hline_norm : ‖Ly - Lf‖ ≤ ‖f - Ly‖ := by
    rw [(Ly - Lf).norm_le (norm_nonneg _)]; intro x
    let t : ℝ := (x.1 - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 x.2.1) hba.le
    have ht1 : t ≤ 1 := (div_le_one hba).2 (by linarith [x.2.2])
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply,
      show Ly x - Lf x = (1 - t) * (y 0 - f ptA) + t * (y (Fin.last N) - f ptB) by
        simp only [Ly, Lf, linearBoundaryMap_apply, t]; ring]
    calc |(1 - t) * (y 0 - f ptA) + t * (y (Fin.last N) - f ptB)|
        ≤ |(1 - t) * (y 0 - f ptA)| + |t * (y (Fin.last N) - f ptB)| := abs_add_le _ _
      _ = (1 - t) * |y 0 - f ptA| + t * |y (Fin.last N) - f ptB| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht1), abs_of_nonneg ht0]
      _ ≤ (1 - t) * ‖f - Ly‖ + t * ‖f - Ly‖ :=
          add_le_add (mul_le_mul_of_nonneg_left ha_err (sub_nonneg.2 ht1))
            (mul_le_mul_of_nonneg_left hb_err ht0)
      _ = ‖f - Ly‖ := by ring
  have htri : ‖f - Lf‖ ≤ ‖f - Ly‖ + ‖Ly - Lf‖ := by simpa using norm_add_le (f - Ly) (Ly - Lf)
  rw [hfif_eq] at happrox; linarith

/-- **Corollary 4.7 (`C^2` specialization)**: any `C^2` function on `[a, b]` whose second
derivative is not identically zero on `(a, b)` satisfies the smooth approximation obstruction. -/
theorem smooth_approximation_obstruction_of_contDiffOn_two {a b : ℝ} (hab : a < b) {N : ℕ}
    (hN2 : 2 ≤ N) (g : ℝ → ℝ) (hg : ContDiffOn ℝ 2 g (Set.Icc a b))
    (hcurv : ∃ x ∈ Set.Ioo a b, deriv (deriv g) x ≠ 0) :
    let hN : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_two hN2
    let f : C(Set.Icc a b, ℝ) := ⟨fun x ↦ g x.1, hg.continuousOn.domRestrict⟩
    ∃ ε > 0, ∀ (y : Fin (N + 1) → ℝ) (d : Fin N → ℝ) (hd : ∀ i, |d i| < 1),
      1 < ∑ i : Fin N, |d i| →
      ‖f - fif hab hN y d hd‖ < ε →
      ¬ BoundedVariationOn (fif hab hN y d hd) Set.univ ∧
        eVariationOn (fif hab hN y d hd) Set.univ = ⊤ := by
  intro hN f; refine smooth_approximation_obstruction hab hN2 f fun heq ↦ ?_
  rcases hcurv with ⟨x₀, hx₀, hne0⟩
  let m : ℝ := (f ⟨b, Set.right_mem_Icc.2 hab.le⟩ - f ⟨a, Set.left_mem_Icc.2 hab.le⟩) / (b - a)
  let c₀ : ℝ := f ⟨a, Set.left_mem_Icc.2 hab.le⟩ - m * a
  have hlin_eq : Set.EqOn g (fun t ↦ m * t + c₀) (Set.Ioo a b) := fun t ht ↦ by
    have hval := congrArg (fun h : C(Set.Icc a b, ℝ) ↦ h ⟨t, Set.Ioo_subset_Icc_self ht⟩) heq
    simp only [linearBoundaryMap_apply] at hval
    change g t = g a + (g b - g a) * (t - a) / (b - a) at hval
    rw [hval]; dsimp only [f, m, c₀]
    change g a + (g b - g a) * (t - a) / (b - a) =
      ((g b - g a) / (b - a)) * t + (g a - ((g b - g a) / (b - a)) * a)
    ring
  have hd1 : Set.EqOn (deriv g) (fun _ ↦ m) (Set.Ioo a b) := fun t ht ↦ by
    rw [Filter.EventuallyEq.deriv_eq
      (Filter.eventuallyEq_of_mem (IsOpen.mem_nhds isOpen_Ioo ht) hlin_eq)]; simp
  rw [Filter.EventuallyEq.deriv_eq
    (Filter.eventuallyEq_of_mem (IsOpen.mem_nhds isOpen_Ioo hx₀) hd1)] at hne0
  simp at hne0

end VariationDichotomy

section RegularizerProperties

private theorem edgeFractalReg_eq_sq_div {N : ℕ} (d : Fin N → ℝ) :
    edgeFractalReg N d = (max (Real.log (∑ i : Fin N, |d i|)) 0 / Real.log N) ^ 2 := by
  rw [edgeFractalReg_def, fractalDimFormula_def, add_sub_cancel_left]

/-- **Proposition 4.12(i)**: for `2 ≤ N`, the per-edge fractal regularizer vanishes if and only if
`∑ i, |d i| ≤ 1`. -/
theorem edgeFractalReg_eq_zero_iff {N : ℕ} (hN2 : 2 ≤ N) (d : Fin N → ℝ) :
    edgeFractalReg N d = 0 ↔ ∑ i : Fin N, |d i| ≤ 1 := by
  refine ⟨fun h0 ↦ ?_, edgeFractalReg_eq_zero_of_sum_le_one⟩
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [edgeFractalReg_eq_sq_div] at h0
  simp only [sq_eq_zero_iff, div_eq_zero_iff, hlogN.ne', or_false, max_eq_right_iff] at h0
  by_contra! hgt; exact not_lt_of_ge h0 (Real.log_pos hgt)

/-- **Proposition 4.12(ii)** (sub-fractal region): `edgeFractalReg N` is `C^∞` on the open
region `∑ i, |d i| < 1`. -/
theorem contDiffAt_edgeFractalReg_of_sum_lt_one {N : ℕ} (hN2 : 2 ≤ N) {d : Fin N → ℝ}
    (hsum : ∑ i : Fin N, |d i| < 1) :
    ContDiffAt ℝ ⊤ (edgeFractalReg N) d := by
  have hopen : IsOpen {x : Fin N → ℝ | ∑ i : Fin N, |x i| < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hev : edgeFractalReg N =ᶠ[𝓝 d] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hsum] with x hx; exact (edgeFractalReg_eq_zero_iff hN2 x).2 hx.le
  exact contDiffAt_const.congr_of_eventuallyEq hev

/-- **Proposition 4.12(ii)** (active region away from coordinate hyperplanes): when `2 ≤ N`,
`1 < ∑ i, |d i|`, and `d i ≠ 0` for all `i`, `edgeFractalReg N` is differentiable at `d`. -/
theorem differentiableAt_edgeFractalReg_of_sum_gt_one {N : ℕ} (_hN2 : 2 ≤ N) {d : Fin N → ℝ}
    (hsum : 1 < ∑ i : Fin N, |d i|) (hne : ∀ i : Fin N, d i ≠ 0) :
    DifferentiableAt ℝ (edgeFractalReg N) d := by
  have hS_diff : DifferentiableAt ℝ (fun x : Fin N → ℝ ↦ ∑ i : Fin N, |x i|) d := by
    refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    have hcoord : DifferentiableAt ℝ (fun x : Fin N → ℝ ↦ x i) d :=
      differentiableAt_pi.1 differentiableAt_id i
    have habs : DifferentiableAt ℝ (fun t : ℝ ↦ |t|) (d i) := by
      rcases lt_or_gt_of_ne (hne i) with hneg | hpos
      · exact ((differentiableAt_id (x := d i)).neg).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Iio_mem_nhds hneg) fun t ht ↦ abs_of_neg ht)
      · exact (differentiableAt_id (x := d i)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hpos) fun t ht ↦ abs_of_pos ht)
    exact habs.comp d hcoord
  have hS_ne : (∑ i : Fin N, |d i|) ≠ 0 := (by linarith)
  have hlog1 : DifferentiableAt ℝ
      (fun x : Fin N → ℝ ↦ Real.log (∑ i : Fin N, |x i|) / Real.log N) d := by
    simpa [div_eq_mul_inv] using (hS_diff.log hS_ne).mul_const (Real.log N)⁻¹
  have hopen : IsOpen {x : Fin N → ℝ | 1 < ∑ i : Fin N, |x i|} :=
    isOpen_lt continuous_const (by fun_prop)
  have hev : edgeFractalReg N =ᶠ[𝓝 d]
      fun x : Fin N → ℝ ↦ (Real.log (∑ i : Fin N, |x i|) / Real.log N) ^ 2 := by
    filter_upwards [hopen.mem_nhds hsum] with x hx
    rw [edgeFractalReg_eq_sq_div, max_eq_left (Real.log_pos hx).le]
  exact (hlog1.pow 2).congr_of_eventuallyEq hev

private theorem l1Norm_convex_le {N : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (d₁ d₂ : Fin N → ℝ) :
    ∑ i : Fin N, |(a • d₁ + b • d₂) i| ≤
      a * (∑ i : Fin N, |d₁ i|) + b * (∑ i : Fin N, |d₂ i|) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ i : Fin N, |a * d₁ i + b * d₂ i|
      ≤ ∑ i : Fin N, (a * |d₁ i| + b * |d₂ i|) :=
        Finset.sum_le_sum fun i _ ↦ (abs_add_le _ _).trans_eq
          (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    _ = a * (∑ i : Fin N, |d₁ i|) + b * (∑ i : Fin N, |d₂ i|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private theorem convex_l1Ball (N : ℕ) (R : ℝ) :
    Convex ℝ {d : Fin N → ℝ | ∑ i : Fin N, |d i| ≤ R} := by
  intro d₁ hd₁ d₂ hd₂ a b ha hb hab; simp only [Set.mem_ofPred_eq] at hd₁ hd₂ ⊢
  calc ∑ i : Fin N, |(a • d₁ + b • d₂) i|
      ≤ a * (∑ i : Fin N, |d₁ i|) + b * (∑ i : Fin N, |d₂ i|) := l1Norm_convex_le ha hb d₁ d₂
    _ ≤ a * R + b * R :=
        add_le_add (mul_le_mul_of_nonneg_left hd₁ ha) (mul_le_mul_of_nonneg_left hd₂ hb)
    _ = R := by linear_combination R * hab

private theorem hasDerivAt_log_sq_div {N : ℕ} (hN2 : 2 ≤ N) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ ↦ (Real.log t / Real.log N) ^ 2)
      (2 * Real.log s / (s * (Real.log N) ^ 2)) s := by
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.log t / Real.log N) (s⁻¹ / Real.log N) s :=
    (Real.hasDerivAt_log hs.ne').div_const (Real.log N)
  convert h1.pow 2 using 1; norm_num; field_simp [hs.ne', hlogN.ne']

/-- **Proposition 4.12(ii)** (global Lipschitz continuity): `edgeFractalReg N` is globally
Lipschitz on `Fin N → ℝ` with Lipschitz constant `2 * N / (log N)^2`. -/
theorem lipschitzWith_edgeFractalReg {N : ℕ} (hN2 : 2 ≤ N) :
    LipschitzWith ⟨2 * (N : ℝ) / (Real.log N) ^ 2, by positivity⟩ (edgeFractalReg N) := by
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let g : ℝ → ℝ := fun s ↦ (Real.log s / Real.log N) ^ 2
  let L : ℝ := 2 / (Real.log N) ^ 2; have hL0 : 0 ≤ L := by positivity
  have hg_lip_ge1 : ∀ {s₁ s₂ : ℝ}, 1 ≤ s₁ → s₁ ≤ s₂ → |g s₂ - g s₁| ≤ L * (s₂ - s₁) := by
    intro s₁ s₂ hs₁ hle; rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    have hcont : ContinuousOn g (Set.Icc s₁ s₂) := fun x hx ↦
      (hasDerivAt_log_sq_div hN2
        (lt_of_lt_of_le zero_lt_one (hs₁.trans hx.1))).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo s₁ s₂,
        HasDerivAt g (2 * Real.log x / (x * (Real.log N) ^ 2)) x :=
      fun x hx ↦ hasDerivAt_log_sq_div hN2 (lt_of_lt_of_le zero_lt_one (hs₁.trans hx.1.le))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt hcont hderiv
    have hc1 : 1 < c := lt_of_le_of_lt hs₁ hc.1
    have hlogc_nn : 0 ≤ Real.log c := (Real.log_pos hc1).le
    have hlogc_le : Real.log c ≤ c :=
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans hc1)).trans (by linarith)
    have hbound : 2 * Real.log c / (c * (Real.log N) ^ 2) ≤ L := by
      dsimp only [L]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hlogN]
    have hdiff_eq : g s₂ - g s₁ = (2 * Real.log c / (c * (Real.log N) ^ 2)) * (s₂ - s₁) := by
      rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne')]
    rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (sub_nonneg.2 hlt.le)]
    exact mul_le_mul_of_nonneg_right hbound (sub_nonneg.2 hlt.le)
  have hreg_eq : ∀ d : Fin N → ℝ, edgeFractalReg N d = g (max (∑ i : Fin N, |d i|) 1) := by
    intro d; rcases le_total (∑ i : Fin N, |d i|) 1 with hle | hge
    · rw [max_eq_right hle, edgeFractalReg_eq_zero_of_sum_le_one hle]; simp [g]
    · rw [max_eq_left hge, edgeFractalReg_eq_sq_div, max_eq_left (Real.log_nonneg hge)]
  refine LipschitzWith.of_dist_le_mul fun d₁ d₂ ↦ ?_
  rw [Real.dist_eq, hreg_eq d₁, hreg_eq d₂]
  set s₁ := max (∑ i : Fin N, |d₁ i|) 1; set s₂ := max (∑ i : Fin N, |d₂ i|) 1
  have hg_abs : |g s₁ - g s₂| ≤ L * |s₁ - s₂| := by
    rcases le_total s₁ s₂ with hle | hge
    · rw [abs_sub_comm (g s₁), abs_sub_comm s₁, abs_of_nonneg (sub_nonneg.2 hle)]
      exact hg_lip_ge1 (le_max_right _ _) hle
    · rw [abs_of_nonneg (sub_nonneg.2 hge)]; exact hg_lip_ge1 (le_max_right _ _) hge
  have hsum_diff : |(∑ i : Fin N, |d₁ i|) - (∑ i : Fin N, |d₂ i|)| ≤ (N : ℝ) * dist d₁ d₂ := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin N, (|d₁ i| - |d₂ i|)|
        ≤ ∑ i : Fin N, |(|d₁ i|) - (|d₂ i|)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, |d₁ i - d₂ i| := Finset.sum_le_sum fun i _ ↦ abs_abs_sub_abs_le _ _
      _ ≤ ∑ _i : Fin N, dist d₁ d₂ := Finset.sum_le_sum fun i _ ↦ by
          rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using norm_le_pi_norm (d₁ - d₂) i
      _ = (N : ℝ) * dist d₁ d₂ := by simp
  change |g s₁ - g s₂| ≤ (2 * (N : ℝ) / (Real.log N) ^ 2) * dist d₁ d₂
  calc |g s₁ - g s₂| ≤ L * |s₁ - s₂| := hg_abs
    _ ≤ L * ((N : ℝ) * dist d₁ d₂) :=
        mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_abs _ _ 1).trans hsum_diff) hL0
    _ = (2 * (N : ℝ) / (Real.log N) ^ 2) * dist d₁ d₂ := by dsimp only [L]; ring

/-- **Proposition 4.12(ii)** (Lipschitz continuity on `ContractionVec N`): `edgeFractalReg N` is
Lipschitz on the open contraction hypercube `(-1, 1)^N`. -/
theorem lipschitzWith_edgeFractalReg_contractionVec {N : ℕ} (hN2 : 2 ≤ N) :
    LipschitzWith ⟨2 * (N : ℝ) / (Real.log N) ^ 2, by positivity⟩
      (fun d : ContractionVec N ↦ edgeFractalReg N d.1) := by
  rw [← mul_one (⟨2 * (N : ℝ) / (Real.log N) ^ 2, by positivity⟩ : NNReal)]
  exact (lipschitzWith_edgeFractalReg hN2).comp
    (LipschitzWith.subtype_val {d : Fin N → ℝ | ∀ i, |d i| < 1})

/-- **Counterexample to Differentiability Away from `∑ |d_i| = 1`**: for `N = 3` and
`d = ![3 / 4, 3 / 4, 0]`, `d ∈ (-1, 1)^3` and `∑ i, |d i| = 3 / 2 ≠ 1`, yet `edgeFractalReg 3` is
not differentiable at `d` because the third coordinate vanishes. -/
theorem not_differentiableAt_edgeFractalReg_zero_coord :
    let d : Fin 3 → ℝ := ![3 / 4, 3 / 4, 0]
    (∀ i, |d i| < 1) ∧ ∑ i : Fin 3, |d i| ≠ 1 ∧ ¬ DifferentiableAt ℝ (edgeFractalReg 3) d := by
  intro d
  have hd_lt : ∀ i, |d i| < 1 := by intro i; fin_cases i <;> simp [d] <;> norm_num
  have hd_sum : ∑ i : Fin 3, |d i| = 3 / 2 := by simp [d, Fin.sum_univ_three]; norm_num
  refine ⟨hd_lt, by linarith, fun hdiff ↦ ?_⟩
  let γ : ℝ → Fin 3 → ℝ := fun t ↦ ![3 / 4, 3 / 4, t]
  have hγ_diff : DifferentiableAt ℝ γ 0 := by
    rw [differentiableAt_pi]; intro i; fin_cases i <;> dsimp [γ] <;> fun_prop
  have hγ0 : γ 0 = d := by ext i; fin_cases i <;> rfl
  have hcomp : DifferentiableAt ℝ (edgeFractalReg 3 ∘ γ) 0 := (hγ0.symm ▸ hdiff).comp 0 hγ_diff
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let c : ℝ := 2 * Real.log (3 / 2) / ((3 / 2) * (Real.log 3) ^ 2)
  have hc_pos : 0 < c := by have : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num); positivity
  have hbase := hasDerivAt_log_sq_div (by omega : 2 ≤ 3) (by norm_num : (0 : ℝ) < 3 / 2)
  have hpos_branch : HasDerivAt (fun t : ℝ ↦ (Real.log (3 / 2 + t) / Real.log 3) ^ 2) c 0 := by
    rw [show (fun t : ℝ ↦ (Real.log (3 / 2 + t) / Real.log 3) ^ 2) =
      (fun t : ℝ ↦ (Real.log t / Real.log 3) ^ 2) ∘ (fun t : ℝ ↦ 3 / 2 + t) from rfl]
    convert (by simpa [c] using hbase : HasDerivAt (fun t : ℝ ↦ (Real.log t / Real.log 3) ^ 2)
      c (3 / 2 + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (3 / 2)) using 1; ring
  have hneg_branch : HasDerivAt (fun t : ℝ ↦ (Real.log (3 / 2 - t) / Real.log 3) ^ 2) (-c) 0 := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 3 / 2 - t) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (3 / 2)
    rw [show (fun t : ℝ ↦ (Real.log (3 / 2 - t) / Real.log 3) ^ 2) =
      (fun t : ℝ ↦ (Real.log t / Real.log 3) ^ 2) ∘ (fun t : ℝ ↦ 3 / 2 - t) from rfl]
    convert (by simpa [c] using hbase : HasDerivAt (fun t : ℝ ↦ (Real.log t / Real.log 3) ^ 2)
      c (3 / 2 - 0)).comp (0 : ℝ) hsub using 1; ring
  have hev_right : (edgeFractalReg 3 ∘ γ) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ (Real.log (3 / 2 + t) / Real.log 3) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht; rw [Set.mem_Ioi] at ht
    have hsum_t : ∑ i : Fin 3, |γ t i| = 3 / 2 + t := by
      rw [Fin.sum_univ_three]
      have h0 : γ t 0 = 3 / 4 := rfl; have h1 : γ t 1 = 3 / 4 := rfl; have h2 : γ t 2 = t := rfl
      rw [h0, h1, h2, abs_of_pos (by norm_num), abs_of_pos ht]; norm_num
    simp only [Function.comp_apply]
    rw [edgeFractalReg_eq_sq_div, hsum_t, max_eq_left (Real.log_pos (by linarith)).le]; norm_num
  have hev_left : (edgeFractalReg 3 ∘ γ) =ᶠ[𝓝[<] (0 : ℝ)]
      fun t : ℝ ↦ (Real.log (3 / 2 - t) / Real.log 3) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht; rw [Set.mem_Iio] at ht
    have hsum_t : ∑ i : Fin 3, |γ t i| = 3 / 2 - t := by
      rw [Fin.sum_univ_three]
      have h0 : γ t 0 = 3 / 4 := rfl; have h1 : γ t 1 = 3 / 4 := rfl; have h2 : γ t 2 = t := rfl
      rw [h0, h1, h2, abs_of_pos (by norm_num), abs_of_neg ht]; norm_num; ring
    simp only [Function.comp_apply]
    rw [edgeFractalReg_eq_sq_div, hsum_t, max_eq_left (Real.log_pos (by linarith)).le]; norm_num
  have hval0 : (edgeFractalReg 3 ∘ γ) 0 = (Real.log (3 / 2) / Real.log 3) ^ 2 := by
    simp only [Function.comp_apply, hγ0]
    rw [edgeFractalReg_eq_sq_div, hd_sum, max_eq_left (Real.log_pos (by norm_num)).le]; norm_num
  have hc1 : c = deriv (edgeFractalReg 3 ∘ γ) 0 := by
    simpa using congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) ((uniqueDiffWithinAt_Ioi (0 : ℝ)).eq
      (hpos_branch.hasDerivWithinAt.congr_of_eventuallyEq hev_right (by simpa using hval0))
      hcomp.hasDerivAt.hasDerivWithinAt)
  have hc2 : -c = deriv (edgeFractalReg 3 ∘ γ) 0 := by
    simpa using congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) ((uniqueDiffWithinAt_Iio (0 : ℝ)).eq
      (hneg_branch.hasDerivWithinAt.congr_of_eventuallyEq hev_left (by simpa using hval0))
      hcomp.hasDerivAt.hasDerivWithinAt)
  linarith

/-- **Proposition 4.12(iii)**: in the active region `1 < ∑ j, |d j|`, for any coordinate `i` with
`d i ≠ 0`, the partial derivative of `edgeFractalReg N` with respect to `d i` equals
`(2 * (fractalDimFormula N d - 1) / log N) * (sign (d i) / ∑ j, |d j|)`. -/
theorem hasDerivAt_edgeFractalReg_coord {N : ℕ} (hN2 : 2 ≤ N) {d : Fin N → ℝ}
    (hsum : 1 < ∑ j : Fin N, |d j|) {i : Fin N} (hdi : d i ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ edgeFractalReg N (Function.update d i t))
      ((2 * (fractalDimFormula N d - 1) / Real.log N) *
        (Real.sign (d i) / ∑ j : Fin N, |d j|)) (d i) := by
  have habs_deriv : HasDerivAt (fun t : ℝ ↦ |t|) (Real.sign (d i)) (d i) := by
    rcases lt_trichotomy (d i) 0 with hneg | heq0 | hpos
    · rw [Real.sign_of_neg hneg]
      exact ((hasDerivAt_id (d i)).neg).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds hneg) fun t ht ↦ abs_of_neg ht)
    · exact False.elim (hdi heq0)
    · rw [Real.sign_of_pos hpos]
      exact (hasDerivAt_id (d i)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hpos) fun t ht ↦ abs_of_pos ht)
  let rest : ℝ := ∑ j ∈ Finset.univ.erase i, |d j|
  have hS_eq : ∀ t : ℝ, ∑ j : Fin N, |Function.update d i t j| = rest + |t| := by
    intro t
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, add_comm]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_erase] at hj; simp [Function.update_of_ne hj.1]
  have hS_deriv : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin N, |Function.update d i t j|)
      (Real.sign (d i)) (d i) := by
    convert habs_deriv.const_add rest using 1; ext t; exact hS_eq t
  have hS_pos : 0 < ∑ j : Fin N, |Function.update d i (d i) j| := by
    rw [Function.update_eq_self]; linarith
  have hcomp_deriv : HasDerivAt
      ((fun u : ℝ ↦ (Real.log u / Real.log N) ^ 2) ∘
        (fun t : ℝ ↦ ∑ j : Fin N, |Function.update d i t j|))
      ((2 * (fractalDimFormula N d - 1) / Real.log N) *
        (Real.sign (d i) / ∑ j : Fin N, |d j|)) (d i) := by
    convert (hasDerivAt_log_sq_div hN2 hS_pos).comp (d i) hS_deriv using 1
    rw [Function.update_eq_self, fractalDimFormula_def]
    have hpos : 0 ≤ Real.log (∑ j : Fin N, |d j|) := (Real.log_pos hsum).le
    simp only [add_sub_cancel_left, max_eq_left hpos]; ring
  have hcont : Continuous (fun t : ℝ ↦ ∑ j : Fin N, |Function.update d i t j|) := by
    simp_rw [hS_eq]; fun_prop
  have hopen : IsOpen {t : ℝ | 1 < ∑ j : Fin N, |Function.update d i t j|} :=
    isOpen_lt continuous_const hcont
  have hd_mem : d i ∈ {t : ℝ | 1 < ∑ j : Fin N, |Function.update d i t j|} := by
    simpa [Function.update_eq_self] using hsum
  have hev : (fun t : ℝ ↦ edgeFractalReg N (Function.update d i t)) =ᶠ[𝓝 (d i)]
      fun t : ℝ ↦ (Real.log (∑ j : Fin N, |Function.update d i t j|) / Real.log N) ^ 2 := by
    filter_upwards [hopen.mem_nhds hd_mem] with t ht
    rw [edgeFractalReg_eq_sq_div, max_eq_left (Real.log_pos ht).le]
  exact hcomp_deriv.congr_of_eventuallyEq hev

/-- **Proposition 4.12(iv)** (convexity of the global minimizer set): for `2 ≤ N`, the set of
global minimizers `{d | edgeFractalReg N d = 0}` is convex. -/
theorem convex_minimizerSet_edgeFractalReg {N : ℕ} (hN2 : 2 ≤ N) :
    Convex ℝ {d : Fin N → ℝ | edgeFractalReg N d = 0} := by
  have heq : {d : Fin N → ℝ | edgeFractalReg N d = 0} =
      {d : Fin N → ℝ | ∑ i : Fin N, |d i| ≤ 1} := by ext d; exact edgeFractalReg_eq_zero_iff hN2 d
  rw [heq]; exact convex_l1Ball N 1

/-- **Proposition 4.12(iv)** (vanishing gradient in the interior): in the interior
`∑ i, |d i| < 1` of the minimizing set, `fderiv ℝ (edgeFractalReg N) d = 0`. -/
theorem fderiv_edgeFractalReg_eq_zero_of_sum_lt_one {N : ℕ} (hN2 : 2 ≤ N) {d : Fin N → ℝ}
    (hsum : ∑ i : Fin N, |d i| < 1) :
    fderiv ℝ (edgeFractalReg N) d = 0 := by
  have hopen : IsOpen {x : Fin N → ℝ | ∑ i : Fin N, |x i| < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  have hev : edgeFractalReg N =ᶠ[𝓝 d] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hsum] with x hx; exact (edgeFractalReg_eq_zero_iff hN2 x).2 hx.le
  simp [hev.fderiv_eq]

/-- **Proposition 4.12(v)** (local convexity on the sublevel ball `{∑ |d_i| ≤ e}`): for `2 ≤ N`,
`edgeFractalReg N` is convex on `{d : Fin N → ℝ | ∑ i, |d i| ≤ Real.exp 1}`, which contains an
open neighborhood of the transition surface `{∑ |d_i| = 1}`. -/
theorem convexOn_edgeFractalReg_sublevel {N : ℕ} (hN2 : 2 ≤ N) :
    ConvexOn ℝ {d : Fin N → ℝ | ∑ i : Fin N, |d i| ≤ Real.exp 1} (edgeFractalReg N) := by
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let φ : ℝ → ℝ := fun s ↦ (max (Real.log s) 0 / Real.log N) ^ 2
  let g : ℝ → ℝ := fun s ↦ (Real.log s / Real.log N) ^ 2
  have hg_conv : ConvexOn ℝ (Set.Icc (1 : ℝ) (Real.exp 1)) g := by
    let g'' : ℝ → ℝ := fun s ↦ 2 * (1 - Real.log s) / (s ^ 2 * (Real.log N) ^ 2)
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 1 (Real.exp 1))
      (f' := fun s ↦ 2 * Real.log s / (s * (Real.log N) ^ 2)) (f'' := g'') ?_ ?_ ?_ ?_
    · intro x hx; have hx0 : x ≠ 0 := (lt_of_lt_of_le zero_lt_one hx.1).ne'
      exact (((Real.continuousAt_log hx0).div_const _).pow 2).continuousWithinAt
    · intro x hx; rw [interior_Icc] at hx
      exact (hasDerivAt_log_sq_div hN2 (lt_of_lt_of_le zero_lt_one hx.1.le)).hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1.le
      have hnum : HasDerivAt (fun t : ℝ ↦ 2 * Real.log t) (2 * x⁻¹) x :=
        (Real.hasDerivAt_log hx0.ne').const_mul 2
      have hden : HasDerivAt (fun t : ℝ ↦ t * (Real.log N) ^ 2) ((Real.log N) ^ 2) x := by
        simpa using (hasDerivAt_id x).mul_const ((Real.log N) ^ 2)
      convert (hnum.div hden (by positivity)).hasDerivWithinAt using 1
      dsimp only [g'']; field_simp [hx0.ne', hlogN.ne']
    · intro x hx; rw [interior_Icc] at hx
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1.le
      have hlog_lt : Real.log x < 1 := by simpa using Real.log_lt_log hx0 hx.2
      dsimp only [g'']; have hnum : 0 ≤ 2 * (1 - Real.log x) := (by linarith); positivity
  have hφ_eq_g : ∀ {s : ℝ}, 1 ≤ s → φ s = g s := fun hs ↦ by
    simp [φ, g, max_eq_left (Real.log_nonneg hs)]
  have hφ_zero : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → φ s = 0 := fun hs0 hs1 ↦ by
    rcases eq_or_lt_of_le hs0 with rfl | hgt0
    · simp [φ]
    · simp [φ, max_eq_right (Real.log_nonpos hgt0.le hs1)]
  have he_ge1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hφ_mono : MonotoneOn φ (Set.Icc (0 : ℝ) (Real.exp 1)) := by
    intro s₁ hs₁ s₂ hs₂ hle
    rcases le_total s₂ 1 with hs2_le | hs2_ge
    · rw [hφ_zero hs₁.1 (hle.trans hs2_le), hφ_zero hs₂.1 hs2_le]
    · rcases le_total s₁ 1 with hs1_le | hs1_ge
      · rw [hφ_zero hs₁.1 hs1_le]; exact sq_nonneg _
      · rw [hφ_eq_g hs1_ge, hφ_eq_g hs2_ge]
        have h1 : 0 ≤ Real.log s₁ / Real.log N := div_nonneg (Real.log_nonneg hs1_ge) hlogN.le
        have h2 : Real.log s₁ / Real.log N ≤ Real.log s₂ / Real.log N :=
          div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans_le hs1_ge) hle) hlogN.le
        nlinarith
  have hφ_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) (Real.exp 1)) φ := by
    refine ⟨convex_Icc 0 (Real.exp 1), fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
    set s := a * s₁ + b * s₂
    have hs_mem : s ∈ Set.Icc (0 : ℝ) (Real.exp 1) := (convex_Icc 0 (Real.exp 1)) hs₁ hs₂ ha hb hab
    rcases le_total s 1 with hs_le | hs_ge
    · simp only [smul_eq_mul]; rw [hφ_zero hs_mem.1 hs_le]
      exact add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _))
    · have hm1 : max s₁ 1 ∈ Set.Icc (1 : ℝ) (Real.exp 1) := ⟨le_max_right _ _, max_le hs₁.2 he_ge1⟩
      have hm2 : max s₂ 1 ∈ Set.Icc (1 : ℝ) (Real.exp 1) := ⟨le_max_right _ _, max_le hs₂.2 he_ge1⟩
      have hm_comb : a * max s₁ 1 + b * max s₂ 1 ∈ Set.Icc (0 : ℝ) (Real.exp 1) :=
        (convex_Icc 0 (Real.exp 1)) ⟨zero_le_one.trans hm1.1, hm1.2⟩
          ⟨zero_le_one.trans hm2.1, hm2.2⟩ ha hb hab
      have hs_le_m : s ≤ a * max s₁ 1 + b * max s₂ 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
      have hφ_max : ∀ {t : ℝ}, 0 ≤ t → φ (max t 1) = φ t := by
        intro t ht0; rcases le_total t 1 with hle | hge
        · rw [max_eq_right hle, hφ_zero zero_le_one le_rfl, hφ_zero ht0 hle]
        · rw [max_eq_left hge]
      calc φ s ≤ φ (a * max s₁ 1 + b * max s₂ 1) := hφ_mono hs_mem hm_comb hs_le_m
        _ = g (a * max s₁ 1 + b * max s₂ 1) :=
            hφ_eq_g (by nlinarith [le_max_right s₁ 1, le_max_right s₂ 1])
        _ ≤ a * g (max s₁ 1) + b * g (max s₂ 1) := hg_conv.2 hm1 hm2 ha hb hab
        _ = a * φ s₁ + b * φ s₂ := by
            rw [← hφ_eq_g (le_max_right _ _), ← hφ_eq_g (le_max_right _ _),
              hφ_max hs₁.1, hφ_max hs₂.1]
  refine ⟨convex_l1Ball N (Real.exp 1), fun d₁ hd₁ d₂ hd₂ a b ha hb hab ↦ ?_⟩
  let S : (Fin N → ℝ) → ℝ := fun d ↦ ∑ i : Fin N, |d i|
  have hS0 : ∀ d : Fin N → ℝ, 0 ≤ S d := fun d ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hs1_mem : S d₁ ∈ Set.Icc (0 : ℝ) (Real.exp 1) := ⟨hS0 d₁, hd₁⟩
  have hs2_mem : S d₂ ∈ Set.Icc (0 : ℝ) (Real.exp 1) := ⟨hS0 d₂, hd₂⟩
  have hs_mem : S (a • d₁ + b • d₂) ∈ Set.Icc (0 : ℝ) (Real.exp 1) :=
    ⟨hS0 _, convex_l1Ball N (Real.exp 1) hd₁ hd₂ ha hb hab⟩
  have hcomb_mem : a * S d₁ + b * S d₂ ∈ Set.Icc (0 : ℝ) (Real.exp 1) :=
    (convex_Icc 0 (Real.exp 1)) hs1_mem hs2_mem ha hb hab
  have hreg_φ : ∀ d : Fin N → ℝ, edgeFractalReg N d = φ (S d) := fun d ↦ edgeFractalReg_eq_sq_div d
  rw [hreg_φ, hreg_φ, hreg_φ]
  exact (hφ_mono hs_mem hcomb_mem (l1Norm_convex_le ha hb d₁ d₂)).trans
    (hφ_conv.2 hs1_mem hs2_mem ha hb hab)

/-- **Counterexample to Convexity of the Annulus `{1 ≤ ∑ |d_i| ≤ e}`**: for `N = 2`, the
annular region `{d : Fin 2 → ℝ | 1 ≤ ∑ i, |d i| ∧ ∑ i, |d i| ≤ Real.exp 1}` is not convex. -/
theorem not_convex_annulus_edgeFractalReg :
    ¬ Convex ℝ {d : Fin 2 → ℝ | 1 ≤ ∑ i : Fin 2, |d i| ∧ ∑ i : Fin 2, |d i| ≤ Real.exp 1} := by
  intro hconv
  let d₁ : Fin 2 → ℝ := ![3 / 4, 3 / 4]; let d₂ : Fin 2 → ℝ := ![-3 / 4, -3 / 4]
  have he_gt : (2 : ℝ) ≤ Real.exp 1 := (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hd₁ : d₁ ∈ {d : Fin 2 → ℝ | 1 ≤ ∑ i : Fin 2, |d i| ∧ ∑ i : Fin 2, |d i| ≤ Real.exp 1} := by
    simp only [Set.mem_ofPred_eq, d₁, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; linarith
  have hd₂ : d₂ ∈ {d : Fin 2 → ℝ | 1 ≤ ∑ i : Fin 2, |d i| ∧ ∑ i : Fin 2, |d i| ≤ Real.exp 1} := by
    simp only [Set.mem_ofPred_eq, d₂, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; linarith
  have hmid := hconv (a := 1 / 2) (b := 1 / 2) hd₁ hd₂ (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂ = 0 by
    ext i; fin_cases i <;> simp [d₁, d₂] <;> norm_num] at hmid
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, abs_zero, Finset.sum_const_zero] at hmid; linarith
end RegularizerProperties
end Papers.arxiv_2603_28288
end
