module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Periodic
   solutions of nonlinear control systems with switching: a Lie-algebraic and contraction
   approach", arXiv:2603.20935 (v3), https://arxiv.org/abs/2603.20935, DOI:
   https://doi.org/10.1109/LCSYS.2026.3712781. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20935.Defs
public import Papers.arxiv_2603_20935.BCHDefs
public import Papers.arxiv_2603_20935.ContractionPeriodic
public import Papers.arxiv_2603_20935.FinslerDefs
public import Papers.arxiv_2603_20935.CaseStudies
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Bernoulli

import PaperLib.RingTheory.Polynomial.TruncatedPolynomial.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2603_20935.DynkinUniversal
import Papers.arxiv_2603_20935.PlanarBendixson
import Papers.arxiv_2603_20935.VectorFieldBCH
import TauCeti.Algebra.Lie.Rat
import TauCeti.Algebra.Lie.UniversalEnveloping.Augmentation.Basic
import TauCeti.RingTheory.Nilpotent.Log
import TauCeti.RingTheory.PowerSeries.CharacteristicSeries

/-!
# Counterexamples and Exact Witnesses for Remaining `v3` Source Discrepancies

Formal witnesses for the six mathematical discrepancies remaining in `arXiv:2603.20935v3`
(`BCHD_periodic_preprint_revised.tex`; `Erratum 1` and
`Erratum 6` from `v1` were fixed by the authors in `v3` at `L94` and Table 1 `L545`):
`erratum2` (increasing breakpoints vs weights and flows, `L100-105` vs `L136`, `L198-206`,
`L523`, `L542-545`, `L570`),
`erratum3` (`\eqref{F_general}` `N = 2, 3`, `L198-206`),
`erratum4` (`cstr2PrintedDrift 0 ≠ 0`, `L457-460` vs Table 1 row `M = 1` at `L542`),
`erratum5` (CBHD divergence for all `τ > 0`, `L236-237`),
`erratum7` (Theorem 2 `\label{thm2}`, `L342-358`, without forward invariance of `D` or
convexity of `D₀`, plus nonconvex Remark 3 quadratic LMI specialization (`\label{rem3}`,
`\eqref{LMI_f0}`)),
`erratum8` (Section 4.2 LMI `\eqref{LMI_f0}` failure on `cstr3PaperD0`, `L663`, for printed `Q`
and every `(Q, β)`).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Matrix MatrixOrder Topology

namespace Papers.arxiv_2603_20935

noncomputable section

local notation "VLB" => VectorField.lieBracket ℝ

/-! ### 1. Private Vector-Field Germ Transfer and Calculus Helpers -/

private abbrev En (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev E2 := En 2
private abbrev E3 := En 3
private abbrev pj {n : ℕ} (i : Fin n) := EuclideanSpace.proj (𝕜 := ℝ) i
private abbrev eVec {n : ℕ} (i : Fin n) : En n := EuclideanSpace.single i 1
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private abbrev VFLoc (D : Set E) := { f : E → E // ContDiffOn ℝ ∞ f D }
private def smoothVFSub (D : Set E) : Submodule ℝ (D → E) where
  carrier := { g | ∃ f : VFLoc D, ∀ x : D, f.1 x = g x }
  zero_mem' := ⟨⟨0, contDiffOn_const⟩, fun _ ↦ rfl⟩
  add_mem' := fun ⟨f, hf⟩ ⟨g, hg⟩ ↦ ⟨⟨_, f.2.add g.2⟩, fun x ↦ by simp [hf x, hg x]⟩
  smul_mem' := fun c _ ⟨f, hf⟩ ↦ ⟨⟨_, f.2.const_smul c⟩, fun x ↦ by simp [hf x]⟩
private abbrev SmoothVFLocGerm {D : Set E} (_hD : IsOpen D) := ↥(smoothVFSub D)
section GermOps
variable {D : Set E} {hD : IsOpen D}
private instance : Module ℚ (SmoothVFLocGerm hD) := Module.compHom _ (algebraMap ℚ ℝ)
private lemma infty_le : ∀ k : ℕ, (∞ : ℕ∞ω) + (k : ℕ∞ω) ≤ ∞
  | 0 => by simp
  | k + 1 => by rw [Nat.cast_succ, ← add_assoc, le_antisymm (infty_le k) le_self_add]; rfl
private def mkG (hD : IsOpen D) (f : VFLoc D) : SmoothVFLocGerm hD := ⟨_, f, fun _ ↦ rfl⟩
private def evalG {x : E} (hx : x ∈ D) : SmoothVFLocGerm hD →ₗ[ℝ] E where
  toFun u := u.1 ⟨x, hx⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl
private lemma germExt {u v : SmoothVFLocGerm hD}
    (h : ∀ ⦃x⦄ (hx : x ∈ D), evalG (hD := hD) hx u = evalG (hD := hD) hx v) : u = v :=
  Subtype.ext <| funext fun ⟨_, hx⟩ ↦ h hx
private lemma evalG_mk {x : E} (hx : x ∈ D) (f : VFLoc D) : evalG hx (mkG hD f) = f.1 x := rfl
private lemma germ_qsmul (q : ℚ) (v : SmoothVFLocGerm hD) : q • v = (q : ℝ) • v := rfl
private lemma vfDiff (hD : IsOpen D) (f : VFLoc D) {x : E} (hx : x ∈ D) :
    DifferentiableAt ℝ f.1 x := (f.2.contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)
private def cdLB (f g : VFLoc D) (hD : IsOpen D) : VFLoc D :=
  ⟨VLB f.1 g.1, fun _ hx ↦ ((f.2.contDiffAt (hD.mem_nhds hx)).lieBracket_vectorField
    (g.2.contDiffAt (hD.mem_nhds hx)) (by simp)).contDiffWithinAt⟩
private def repG (u : SmoothVFLocGerm hD) : VFLoc D := Classical.choose u.2
private lemma repG_eq (u : SmoothVFLocGerm hD) {x : E} (hx : x ∈ D) :
    (repG u).1 x = evalG (hD := hD) hx u := Classical.choose_spec u.2 ⟨x, hx⟩
private lemma repG_mk (f : VFLoc D) : EqOn (repG (mkG hD f)).1 f.1 D := fun _ hy ↦ repG_eq _ hy
private lemma lb_eq (hD : IsOpen D) {f₁ f₂ g₁ g₂ : VFLoc D} (hf : EqOn f₁.1 f₂.1 D)
    (hg : EqOn g₁.1 g₂.1 D) {x : E} (hx : x ∈ D) : VLB f₁.1 g₁.1 x = VLB f₂.1 g₂.1 x :=
  (eventuallyEq_of_mem (hD.mem_nhds hx) hf).lieBracket_vectorField_eq
    (eventuallyEq_of_mem (hD.mem_nhds hx) hg)
private lemma repG_add (u v : SmoothVFLocGerm hD) :
    EqOn (repG (u + v)).1 ((repG u).1 + (repG v).1) D := fun _ hy ↦ by
  rw [repG_eq _ hy, map_add, ← repG_eq _ hy, ← repG_eq _ hy]; rfl
private instance : LieRing (SmoothVFLocGerm hD) where
  bracket u v := mkG hD (cdLB (repG u) (repG v) hD)
  add_lie u v w := germExt fun x hx ↦ by
    simp only [map_add, evalG_mk, cdLB]
    rw [lb_eq hD (f₂ := ⟨_, (repG u).2.add (repG v).2⟩) (repG_add u v) (fun _ _ ↦ rfl) hx]
    exact VectorField.lieBracket_add_left (vfDiff hD _ hx) (vfDiff hD _ hx)
  lie_add u v w := germExt fun x hx ↦ by
    simp only [map_add, evalG_mk, cdLB]
    rw [lb_eq hD (g₂ := ⟨_, (repG v).2.add (repG w).2⟩) (fun _ _ ↦ rfl) (repG_add v w) hx]
    exact VectorField.lieBracket_add_right (vfDiff hD _ hx) (vfDiff hD _ hx)
  lie_self u := germExt fun _ _ ↦ by
    rw [evalG_mk, map_zero]; dsimp only [cdLB]; rw [VectorField.lieBracket_self]; rfl
  leibniz_lie u v w := germExt fun x hx ↦ by
    have hc (z : SmoothVFLocGerm hD) := (repG z).2.contDiffAt (hD.mem_nhds hx)
    simp only [map_add, evalG_mk, cdLB]
    rw [lb_eq hD (fun _ _ ↦ rfl) (repG_mk _) hx, lb_eq hD (repG_mk _) (fun _ _ ↦ rfl) hx,
      lb_eq hD (fun _ _ ↦ rfl) (repG_mk _) hx]
    exact VectorField.leibniz_identity_lieBracket (by simp) (hc u) (hc v) (hc w)
private instance : LieAlgebra ℝ (SmoothVFLocGerm hD) where
  lie_smul c u v := germExt fun x hx ↦ by
    rw [map_smul]; exact (lb_eq hD (g₂ := ⟨_, (repG v).2.const_smul c⟩) (fun _ _ ↦ rfl)
      (fun _ hy ↦ by rw [repG_eq _ hy, map_smul, ← repG_eq _ hy]) hx).trans
      (VectorField.lieBracket_const_smul_right (vfDiff hD _ hx))
private lemma bracket_mk (f g : VFLoc D) : ⁅mkG hD f, mkG hD g⁆ = mkG hD (cdLB f g hD) :=
  germExt fun _ hx ↦ lb_eq hD (repG_mk f) (repG_mk g) hx
private lemma iteratedLieBracketRight_vfGerm : ∀ fs : List (VFLoc D),
    iteratedLieBracketRight (fs.map (mkG hD)) = mkG hD ⟨vfIteratedBracketRight
      (fs.map Subtype.val), contDiffOn_vfIteratedBracketRight hD (fun g hg ↦ by
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp hg; exact f.2) (infty_le _)⟩
  | [] | [_] => germExt fun _ _ ↦ by simp [evalG_mk]
  | _ :: y :: rest => by
    rw [List.map_cons, List.map_cons, iteratedLieBracketRight_cons_cons,
      show mkG hD y :: List.map (mkG hD) rest = List.map (mkG hD) (y :: rest) from rfl,
      iteratedLieBracketRight_vfGerm (y :: rest), bracket_mk]
    simp only [cdLB, List.map_cons, vfIteratedBracketRight_cons_cons]
private lemma bchDynkinHomog_vfGerm (d : ℕ) (X Y : VFLoc D) :
    bchDynkinHomog d (mkG hD X) (mkG hD Y) = mkG hD ⟨vfBchDynkinHomog d X.1 Y.1,
      contDiffOn_vfBchDynkinHomog hD X.2 Y.2 (infty_le _)⟩ := germExt fun x hx ↦ by
  rw [bchDynkinHomog_def, map_list_sum, evalG_mk]; dsimp only; rw [vfBchDynkinHomog_apply]
  congr 1; simp only [List.map_map, Function.comp_def]; refine List.map_congr_left fun rs _ ↦ ?_
  rw [germ_qsmul, map_smul, ← map_dynkinWordList (mkG hD) X Y rs,
    iteratedLieBracketRight_vfGerm, evalG_mk]; dsimp only; rw [map_dynkinWordList]
private lemma bchStepVF_three_smul (hD : IsOpen D) (c₁ c₂ : ℝ) {X Y : E → E}
    (hX : ContDiffOn ℝ ∞ X D) (hY : ContDiffOn ℝ ∞ Y D) {x : E} (hx : x ∈ D) :
    bchStepVF 3 (fun y ↦ c₁ • X y) (fun y ↦ c₂ • Y y) x = c₁ • X x + c₂ • Y x +
      (1 / 2 * (c₁ * c₂)) • VLB X Y x + (1 / 12 * (c₁ ^ 2 * c₂)) • VLB X (VLB X Y) x -
      (1 / 12 * (c₁ * c₂ ^ 2)) • VLB Y (VLB X Y) x := by
  have hs : evalG (hD := hD) hx (bchDynkinTrunc 3 (c₁ • mkG hD ⟨X, hX⟩)
      (c₂ • mkG hD ⟨Y, hY⟩)) = bchStepVF 3 (fun y ↦ c₁ • X y) (fun y ↦ c₂ • Y y) x := by
    rw [bchDynkinTrunc_def, bchStepVF_apply, map_sum]; exact Finset.sum_congr rfl fun d _ ↦
      (congrArg (evalG hx) (bchDynkinHomog_vfGerm (hD := hD) d ⟨_, hX.const_smul c₁⟩
        ⟨_, hY.const_smul c₂⟩)).trans rfl
  rw [← hs, bchDynkinTrunc_def, show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert
    (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, bchDynkinHomog_one,
    bchDynkinHomog_two, bchDynkinHomog_three]
  simp only [germ_qsmul, lie_smul, smul_lie, bracket_mk, map_add, map_sub, map_smul,
    evalG_mk, cdLB]; norm_num; module
private lemma bchStepVF_three (hD : IsOpen D) {X Y : E → E} (hX : ContDiffOn ℝ ∞ X D)
    (hY : ContDiffOn ℝ ∞ Y D) {x : E} (hx : x ∈ D) : bchStepVF 3 X Y x = X x + Y x +
      (1 / 2 : ℝ) • VLB X Y x + (1 / 12 : ℝ) • (VLB X (VLB X Y) x - VLB Y (VLB X Y) x) := by
  simpa [smul_sub, add_sub_assoc] using bchStepVF_three_smul hD 1 1 hX hY hx
end GermOps
section VFHelpers
variable {n : ℕ}
private lemma bchSwitchedVF_diff_succ (M : ℕ) (α : Fin 2 → ℝ) (τ : ℝ) (f : Fin 2 → E → E)
    (x : E) : bchSwitchedVF (M + 1) α τ f x - bchSwitchedVF M α τ f x =
      vfBchDynkinHomog (M + 1) (fun y ↦ (α 0 * τ) • f 0 y) (fun y ↦ (α 1 * τ) • f 1 y) x := by
  simp only [bchSwitchedVF_apply, List.ofFn_succ, List.ofFn_zero, bchMultiStepVF_cons_cons,
    bchMultiStepVF_singleton, bchStepVF_succ, add_sub_cancel_left]; rfl
private lemma vf_lb_skew (X Y : E → E) : VLB X Y = -VLB Y X := by
  ext; simp [vectorFieldBracket_apply]
private lemma vf_lb_neg_r (X Y : E → E) : VLB X (-Y) = -VLB X Y := by
  ext; simp only [Pi.neg_apply, vectorFieldBracket_apply, fderiv_neg, neg_apply, map_neg]; abel
private lemma vf_lb_zero_r (X : E → E) : VLB X 0 = 0 := by ext; simp [vectorFieldBracket_apply]
private lemma vf_lb_cc (u v : E) : VLB (fun _ ↦ u) (fun _ ↦ v) = 0 := by
  ext; simp [vectorFieldBracket_apply]
private lemma fd_aff (k : Fin n) (a b : ℝ) (v x : En n) : fderiv ℝ
    (fun y : En n ↦ (a * y k + b) • v) x = (a • pj k).smulRight v := (((pj k).hasFDerivAt
  (x := x)).const_mul a |>.add_const b |>.smul_const v).congr_fderiv (by ext; simp) |>.fderiv
private lemma vf_lb_ca (k : Fin n) (a b : ℝ) (u v : En n) : VLB (fun _ ↦ u)
    (fun x ↦ (a * x k + b) • v) = fun _ ↦ (a * u k) • v := by
  ext; rw [vectorFieldBracket_apply, fd_aff]; simp
private lemma vf_lb_ac (j : Fin n) (a b : ℝ) (u v : En n) : VLB (fun x ↦ (a * x j + b) • u)
    (fun _ ↦ v) = fun _ ↦ (-(a * v j)) • u := by rw [vf_lb_skew, vf_lb_ca]; ext; simp
private lemma vf_lb_aa (j k : Fin n) (a₁ b₁ a₂ b₂ : ℝ) (u v : En n) :
    VLB (fun x ↦ (a₁ * x j + b₁) • u) (fun x ↦ (a₂ * x k + b₂) • v) = fun x ↦ (a₂ *
      ((a₁ * x j + b₁) * u k)) • v - (a₁ * ((a₂ * x k + b₂) * v j)) • u := by
  ext; rw [vectorFieldBracket_apply, fd_aff, fd_aff]; simp; ring
private lemma cd_aff (k : Fin n) (a b : ℝ) (v : En n) :
    ContDiffOn ℝ ∞ (fun y : En n ↦ (a * y k + b) • v) univ :=
  ((contDiffOn_const.mul (pj k).contDiff.contDiffOn).add contDiffOn_const).smul contDiffOn_const
end VFHelpers
end

/-! ### 2. Erratum 2: Increasing Breakpoints vs Weights and Flow Mismatch -/

section Erratum2

/-- **Erratum 2a (`L100-105` of `BCHD_periodic_preprint_revised.tex`, `arXiv:2603.20935v3`)**:
Any strictly increasing breakpoint sequence `0 < α 0 < ⋯ < α (N - 1) = 1` with `2 ≤ N` satisfies
`1 < ∑ k, α k`. -/
theorem erratum2_strictMono_sum_gt_one {N : ℕ} (hN : 2 ≤ N) {α : Fin N → ℝ}
    (h0 : 0 < α ⟨0, by omega⟩) (hmono : StrictMono α)
    (hlast : α ⟨N - 1, by omega⟩ = 1) : 1 < ∑ k : Fin N, α k := by
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := α)
    (Finset.subset_univ {⟨0, by omega⟩, ⟨N - 1, by omega⟩})
    fun k _ _ ↦ h0.le.trans (hmono.monotone (Nat.zero_le k.val))
  rw [Finset.sum_pair fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega] at hle
  linarith

private lemma const_hasDerivWithin_Icc_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) (c : E) {γ : ℝ → E}
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt γ c (Icc a b) t) {t : ℝ} (ht : t ∈ Icc a b) :
    γ t = γ a + (t - a) • c := by
  have hg s (hs : s ∈ Icc a b) : HasDerivWithinAt (fun r ↦ γ r - (r - a) • c) 0 (Icc a b) s :=
    by simpa using (hd s hs).fun_sub (((hasDerivWithinAt_id s _).sub_const a).smul_const c)
  have hc := (convex_Icc a b).is_const_of_fderivWithin_eq_zero (f := fun r ↦ γ r - (r - a) • c)
    (fun s hs ↦ (hg s hs).differentiableWithinAt) (fun s hs ↦ by
      rw [(hasDerivWithinAt_iff_hasFDerivWithinAt.mp (hg s hs)).fderivWithin
        (uniqueDiffOn_Icc hab s hs), ContinuousLinearMap.toSpanSingleton_zero])
    ht (left_mem_Icc.mpr hab.le)
  simpa using eq_add_of_sub_eq hc

/-- **Erratum 2b (`L100-105` vs `L136`, `L198-206`, `L523`, `L542-545`, `L570`, `\eqref{flows}`)**:
For `α = ![1 / 4, 1]`, `τ = 1`, `f₁ ≡ (1, 0)`, `f₂ ≡ (0, 1)`, any trajectory solving `x' = f₁` on
`[0, 1/4]` and `x' = f₂` on `[1/4, 1]` from `x 0 = 0` arrives at `x 1 = (1/4, 3/4)` (and such a
trajectory exists), whereas `HasSwitchedFlow univ α 1 ![f₁, f₂] 0 y ↔ y = (1/4, 1)`, and
`(1/4, 3/4) ≠ (1/4, 1)`. -/
theorem erratum2_flow_mismatch_at_breakpoints :
    let α : Fin 2 → ℝ := ![1 / 4, 1]
    let f₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single 0 1
    let f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single 1 1
    (∃ x : ℝ → EuclideanSpace ℝ (Fin 2), ContinuousOn x (Icc 0 1) ∧ x 0 = 0 ∧
      (∀ t ∈ Icc 0 (1 / 4), HasDerivWithinAt x (f₁ (x t)) (Icc 0 (1 / 4)) t) ∧
      (∀ t ∈ Icc (1 / 4) 1, HasDerivWithinAt x (f₂ (x t)) (Icc (1 / 4) 1) t)) ∧
    (∀ x : ℝ → EuclideanSpace ℝ (Fin 2), ContinuousOn x (Icc 0 1) → x 0 = 0 →
      (∀ t ∈ Icc 0 (1 / 4), HasDerivWithinAt x (f₁ (x t)) (Icc 0 (1 / 4)) t) →
      (∀ t ∈ Icc (1 / 4) 1, HasDerivWithinAt x (f₂ (x t)) (Icc (1 / 4) 1) t) →
      x 1 = WithLp.toLp 2 ![1 / 4, 3 / 4]) ∧
    (∀ y : EuclideanSpace ℝ (Fin 2),
      HasSwitchedFlow Set.univ α 1 ![f₁, f₂] 0 y ↔ y = WithLp.toLp 2 ![1 / 4, 1]) ∧
    (WithLp.toLp 2 ![1 / 4, 3 / 4] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![1 / 4, 1] := by
  intro α f₁ f₂; let e₀ : E2 := eVec 0; let e₁ : E2 := eVec 1
  let xW : ℝ → E2 := fun t ↦ min t (1 / 4) • e₀ + max (t - 1 / 4) 0 • e₁
  have hx1 : EqOn xW (fun t ↦ t • e₀) (Icc 0 (1 / 4)) := fun _ ht ↦ by
    dsimp [xW]; rw [min_eq_left ht.2, max_eq_right (sub_nonpos.mpr ht.2)]; simp
  have hx2 : EqOn xW (fun t ↦ (1 / 4 : ℝ) • e₀ + (t - 1 / 4) • e₁) (Icc (1 / 4) 1) :=
    fun _ ht ↦ by dsimp [xW]; rw [min_eq_right ht.1, max_eq_left (sub_nonneg.mpr ht.1)]
  refine ⟨⟨xW, (((continuous_id.min continuous_const).smul continuous_const).add
      (((continuous_id.sub continuous_const).max continuous_const).smul
        continuous_const)).continuousOn,
    (by dsimp [xW]; rw [min_eq_left (by norm_num), max_eq_right (by norm_num)]; simp),
    fun t ht ↦ by
      simpa [f₁, e₀] using ((hasDerivAt_id t).smul_const e₀).hasDerivWithinAt.congr
        (fun _ hs ↦ hx1 hs) (hx1 ht),
    fun t ht ↦ by
      simpa [f₂, e₁] using ((hasDerivAt_const t ((1 / 4 : ℝ) • e₀)).add
        (((hasDerivAt_id t).sub_const (1 / 4 : ℝ)).smul_const e₁)).hasDerivWithinAt.congr
        (fun _ hs ↦ hx2 hs) (hx2 ht)⟩,
    ?_, ?_, fun h ↦ by have h1 := congrArg (fun z : E2 ↦ z 1) h; norm_num at h1⟩
  · intro x _ hx0 hd1 hd2; rw [const_hasDerivWithin_Icc_eq (by norm_num) e₁ hd2
      ⟨by norm_num, le_rfl⟩, const_hasDerivWithin_Icc_eq (by norm_num) e₀ hd1
      ⟨by norm_num, le_rfl⟩, hx0]; ext i; fin_cases i <;> simp [e₀, e₁]; norm_num
  · intro y; rw [hasSwitchedFlow_def]; refine ⟨fun ⟨w, hw0, hw2, hflow⟩ ↦ ?_, ?_⟩
    · have hfeq {c v : E2} {t x₁} (ht : 0 < t) (hf : HasFlowValue univ (fun _ ↦ v) t c x₁) :
          x₁ = c + t • v := by
        obtain ⟨-, γ, h0, he, -, -, hd⟩ := (hasFlowValue_def _ _ _ _ _).mp hf
        rw [← he, const_hasDerivWithin_Icc_eq ht v hd ⟨ht.le, le_rfl⟩, h0, sub_zero]
      rw [← hw2, show (Fin.last 2 : Fin 3) = (1 : Fin 2).succ from rfl,
        hfeq (by dsimp [α]; norm_num) (hflow 1), show (1 : Fin 2).castSucc = (0 : Fin 2).succ
        from rfl, hfeq (by dsimp [α]; norm_num) (hflow 0), Fin.castSucc_zero, hw0]
      ext i; fin_cases i <;> simp [α]
    · rintro rfl
      have hmk (c v : E2) t (ht : 0 ≤ t) : HasFlowValue univ (fun _ ↦ v) t c (c + t • v) :=
        (hasFlowValue_def _ _ _ _ _).mpr ⟨ht, fun s ↦ c + s • v, by simp, rfl,
          (continuous_const.add (continuous_id.smul continuous_const)).continuousOn,
          fun _ _ ↦ trivial, fun s _ ↦ by
            simpa using ((hasDerivAt_id s).smul_const v).hasDerivWithinAt⟩
      refine ⟨![0, (1 / 4 : ℝ) • e₀, (1 / 4 : ℝ) • e₀ + e₁], rfl,
        by ext i; fin_cases i <;> simp [e₀, e₁], fun k ↦ ?_⟩
      fin_cases k <;> [simpa [α, f₁, e₀] using hmk 0 e₀ (1 / 4) (by norm_num);
        (dsimp [α]; simpa [f₂, e₁] using hmk ((1 / 4 : ℝ) • e₀) e₁ 1 (by norm_num))]

end Erratum2

/-! ### 3. Erratum 3: Double-Counting and Missing Cross-Terms in `\eqref{F_general}` -/

section Erratum3

/-- **Erratum 3a (`\eqref{F_general}`, `L198-206`, `N = 2`)**: With `f₁(x) = (0, x₀²)`,
`f₂(x) = (1, 0)` on `ℝ²`, `α = ![1/2, 1/2]`, `τ = 1`, `printedFGeneralOrder3` (`(1/2, 1/24)`)
disagrees with `repairedFGeneralOrder3` (`(1/2, 1/48)`), whereas
`bchSwitchedVF 3 α 1 ![f₁, f₂] 0 = repairedFGeneralOrder3 α 1 ![f₁, f₂] 0`. -/
theorem erratum3_N2_witness :
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let f₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![0, x 0 ^ 2]
    let f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single 0 1
    printedFGeneralOrder3 α 1 ![f₁, f₂] 0 ≠ repairedFGeneralOrder3 α 1 ![f₁, f₂] 0 ∧
      bchSwitchedVF 3 α 1 ![f₁, f₂] 0 = repairedFGeneralOrder3 α 1 ![f₁, f₂] 0 := by
  intro α f₁ f₂; let e₁ : E2 := eVec 1
  have hf1_eq : f₁ = fun y : E2 ↦ (y 0 ^ 2) • e₁ := by ext y i; fin_cases i <;> simp [f₁, e₁]
  have hf1_d x : fderiv ℝ f₁ x = ((2 * x 0) • pj (0 : Fin 2)).smulRight e₁ := hf1_eq ▸
    (((pj 0).hasFDerivAt (x := x)).pow 2 |>.smul_const e₁ |>.congr_fderiv (by ext; simp)).fderiv
  have h12 : VLB f₁ f₂ = fun x ↦ (-2 * x 0 + 0) • e₁ := by
    ext x i; rw [vectorFieldBracket_apply, hf1_d]; fin_cases i <;> simp [e₁, f₂]
  have h112 : VLB f₁ (VLB f₁ f₂) = 0 := by
    rw [h12]; ext x i; rw [vectorFieldBracket_apply, fd_aff, hf1_d]; fin_cases i <;> simp [f₁, e₁]
  have h212 : VLB f₂ (VLB f₁ f₂) = fun _ ↦ (-2 : ℝ) • e₁ := by rw [h12, vf_lb_ca]; ext; simp [e₁]
  have hf10 : f₁ 0 = 0 := by ext i; fin_cases i <;> simp [f₁]
  have hpr : printedFGeneralOrder3 α 1 ![f₁, f₂] 0 = WithLp.toLp 2 ![1 / 2, 1 / 24] := by
    rw [printedFGeneralOrder3_apply]
    simp only [Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, one_smul, one_pow, one_div,
      not_lt_zero, ↓reduceIte, Fin.lt_one_iff, Nat.reduceAdd, zero_add, Finset.sum_ite_eq',
      Finset.mem_univ, ne_eq, ite_not, zero_ne_one, one_ne_zero, add_zero, and_false, and_true,
      Finset.sum_const_zero, smul_zero, sub_zero, Nat.succ_eq_add_one]
    rw [vf_lb_skew f₂ f₁, vf_lb_neg_r, h112, h212, h12, hf10]
    ext i; fin_cases i <;> simp [α, f₂, e₁]; norm_num
  have hrep : repairedFGeneralOrder3 α 1 ![f₁, f₂] 0 = WithLp.toLp 2 ![1 / 2, 1 / 48] := by
    rw [repairedFGeneralOrder3_apply]
    simp only [Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, one_smul, one_pow, one_div,
      not_lt_zero, ↓reduceIte, Fin.lt_one_iff, Nat.reduceAdd, zero_add, Finset.sum_ite_eq',
      Finset.mem_univ, and_false, and_true, one_ne_zero, add_zero, Finset.sum_const_zero,
      smul_zero, sub_zero, Nat.succ_eq_add_one]
    rw [h112, h212, h12, hf10]
    ext i; fin_cases i <;> simp [α, f₂, e₁]; norm_num
  have hbch : bchSwitchedVF 3 α 1 ![f₁, f₂] 0 = WithLp.toLp 2 ![1 / 2, 1 / 48] := by
    rw [bchSwitchedVF_def, show (List.ofFn fun k : Fin 2 ↦ fun y ↦ (α k * 1) • ![f₁, f₂] k y) =
        [fun y ↦ (1 / 2 : ℝ) • f₁ y, fun y ↦ (1 / 2 : ℝ) • f₂ y] by simp [List.ofFn_succ, α],
      bchMultiStepVF_cons_cons, bchMultiStepVF_singleton, bchStepVF_three_smul isOpen_univ
        (1 / 2) (1 / 2) (hf1_eq ▸ (((pj (0 : Fin 2)).contDiff.pow 2).smul
          contDiff_const).contDiffOn) contDiffOn_const (mem_univ 0), h112, h212, h12, hf10]
    ext i; fin_cases i <;> simp [e₁]; norm_num
  refine ⟨fun h ↦ ?_, hbch.trans hrep.symm⟩
  rw [hpr, hrep] at h; have h1 := congrArg (fun z : E2 ↦ z 1) h; norm_num at h1

private lemma erratum3_chain_bch {n : ℕ} (j₀ j₁ j₂ : Fin n) (h01 : j₀ ≠ j₁) (h02 : j₀ ≠ j₂) :
    let e₀ : En n := eVec j₀; let e₁ : En n := eVec j₁; let e₂ : En n := eVec j₂
    bchSwitchedVF 3 ![1 / 3, 1 / 3, 1 / 3] 1
      ![fun _ ↦ e₀, fun x ↦ x j₀ • e₁, fun x ↦ x j₁ • e₂] 0 =
      (1 / 3 : ℝ) • e₀ + (1 / 18 : ℝ) • e₁ + (1 / 81 + (1 / 1944 : ℝ) * e₂ j₁) • e₂ := by
  intro e₀ e₁ e₂; let X₁ : En n → En n := fun _ ↦ (1 / 3 : ℝ) • e₀
  let X₂ : En n → En n := fun x ↦ (1 / 3 * x j₀ + 0) • e₁
  let X₃ : En n → En n := fun x ↦ (1 / 3 * x j₁ + 0) • e₂; let S₁ := bchStepVF 3 X₁ X₂
  have hX12 : VLB X₁ X₂ = fun _ ↦ (1 / 9 : ℝ) • e₁ := by rw [vf_lb_ca]; ext; simp [e₀]; norm_num
  have hS1 : S₁ = fun x ↦ (1 / 3 : ℝ) • e₀ + (1 / 3 * x j₀ + 1 / 18) • e₁ := by
    have h2 : VLB X₂ (VLB X₁ X₂) = 0 := by rw [hX12, vf_lb_ac]; ext; simp [e₁, h01]
    ext y i; rw [show S₁ = bchStepVF 3 X₁ X₂ from rfl, bchStepVF_three isOpen_univ
      (contDiffOn_const : ContDiffOn ℝ ∞ X₁ univ) (cd_aff j₀ (1 / 3) 0 e₁) (mem_univ y),
      h2, hX12, vf_lb_cc]; simp; ring
  have hXY : VLB S₁ X₃ = fun x ↦ (1 / 9 * x j₀ + 1 / 54) • e₂ := by
    ext y i; rw [vectorFieldBracket_apply, fd_aff, hS1, fderiv_const_add, fd_aff, ← sub_eq_zero]
    simp [X₃, e₀, e₁, e₂, h01.symm, h02]; ring
  have hXXY : VLB S₁ (VLB S₁ X₃) = fun _ ↦ (1 / 27 : ℝ) • e₂ := by
    rw [hXY]; ext y i; rw [vectorFieldBracket_apply, fd_aff, hS1, fderiv_const_add, fd_aff,
      ← sub_eq_zero]; simp [e₀, e₁, e₂, h01, h02]; ring
  have hYXY : VLB X₃ (VLB S₁ X₃) = fun x ↦ (-(1 / 27) * e₂ j₁ * x j₀ - 1 / 162 * e₂ j₁) • e₂ := by
    rw [hXY, vf_lb_aa]; ext y i
    by_cases h12 : j₁ = j₂ <;> by_cases hi2 : i = j₂ <;> simp [e₂, h12, hi2, h02]; ring
  rw [bchSwitchedVF_def, show (List.ofFn fun k : Fin 3 ↦ fun y ↦ ((![1 / 3, 1 / 3, 1 / 3] :
      Fin 3 → ℝ) k * 1) • ![fun _ ↦ e₀, fun x ↦ x j₀ • e₁, fun x ↦ x j₁ • e₂] k y) =
    [X₁, X₂, X₃] by simp [List.ofFn_succ, X₁, X₂, X₃, smul_smul], bchMultiStepVF_cons_cons,
    bchMultiStepVF_cons_cons, bchMultiStepVF_singleton, show bchStepVF 3 (bchStepVF 3 X₁ X₂) X₃ =
    bchStepVF 3 S₁ X₃ from rfl, bchStepVF_three isOpen_univ (hS1 ▸ contDiffOn_const.add
      (cd_aff j₀ (1 / 3) (1 / 18) e₁)) (cd_aff j₁ (1 / 3) 0 e₂) (mem_univ 0),
    hXXY, hYXY, hXY, hS1]; ext; simp; ring

private lemma printedF3_third {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f₀ f₁ f₂ : E → E) (x : E) : printedFGeneralOrder3 ![1 / 3, 1 / 3, 1 / 3] 1 ![f₀, f₁, f₂] x =
      (1 / 3 : ℝ) • (f₀ x + f₁ x + f₂ x) + (1 / 18 : ℝ) • (VLB f₀ f₁ x + VLB f₀ f₂ x +
        VLB f₁ f₂ x) + (1 / 324 : ℝ) • (VLB f₀ (VLB f₀ f₁) x + VLB f₀ (VLB f₀ f₂) x +
        VLB f₁ (VLB f₁ f₀) x + VLB f₁ (VLB f₁ f₂) x + VLB f₂ (VLB f₂ f₀) x +
        VLB f₂ (VLB f₂ f₁) x - (VLB f₁ (VLB f₀ f₁) x + VLB f₂ (VLB f₀ f₂) x +
        VLB f₂ (VLB f₁ f₂) x)) - (1 / 108 : ℝ) • VLB f₂ (VLB f₀ f₁) x := by
  rw [printedFGeneralOrder3_apply]; simp [Fin.sum_univ_three]; norm_num; module

private lemma repairedF3_third {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f₀ f₁ f₂ : E → E) (x : E) : repairedFGeneralOrder3 ![1 / 3, 1 / 3, 1 / 3] 1 ![f₀, f₁, f₂] x =
      (1 / 3 : ℝ) • (f₀ x + f₁ x + f₂ x) + (1 / 18 : ℝ) • (VLB f₀ f₁ x + VLB f₀ f₂ x +
        VLB f₁ f₂ x) + (1 / 324 : ℝ) • (VLB f₀ (VLB f₀ f₁) x + VLB f₀ (VLB f₀ f₂) x +
        VLB f₁ (VLB f₁ f₂) x - (VLB f₁ (VLB f₀ f₁) x + VLB f₂ (VLB f₀ f₂) x +
        VLB f₂ (VLB f₁ f₂) x) + (VLB f₀ (VLB f₁ f₂) x + VLB f₁ (VLB f₀ f₂) x)) -
      (1 / 108 : ℝ) • VLB f₂ (VLB f₀ f₁) x := by
  rw [repairedFGeneralOrder3_apply]; simp [Fin.sum_univ_three]; norm_num; module

/-- **Erratum 3b (`\eqref{F_general}`, `L198-206`, `N = 3`, literal equality witness on `ℝ³`)**:
For `g₁(x) = (1, 0, 0)`, `g₂(x) = (0, x₀, 0)`, `g₃(x) = (0, 0, x₁)` on `ℝ³`, ALL
`[gᵢ, [gᵢ, gⱼ]] = 0`, isolating the omitted `i < j < k` cross-terms:
`printedFGeneralOrder3 α 1 ![g₁, g₂, g₃] 0 ≠ repairedFGeneralOrder3 α 1 ![g₁, g₂, g₃] 0`
while `bchSwitchedVF 3 α 1 ![g₁, g₂, g₃] 0 = repairedFGeneralOrder3 α 1 ![g₁, g₂, g₃] 0`. -/
theorem erratum3_N3_witness :
    let α : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let g₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun _ ↦ EuclideanSpace.single 0 1
    let g₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ x 0 • EuclideanSpace.single 1 1
    let g₃ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ x 1 • EuclideanSpace.single 2 1
    (∀ i j : Fin 3, VectorField.lieBracket ℝ (![g₁, g₂, g₃] i)
      (VectorField.lieBracket ℝ (![g₁, g₂, g₃] i) (![g₁, g₂, g₃] j)) = 0) ∧
    printedFGeneralOrder3 α 1 ![g₁, g₂, g₃] 0 ≠ repairedFGeneralOrder3 α 1 ![g₁, g₂, g₃] 0 ∧
    bchSwitchedVF 3 α 1 ![g₁, g₂, g₃] 0 = repairedFGeneralOrder3 α 1 ![g₁, g₂, g₃] 0 := by
  intro α g₁ g₂ g₃; let e₀ : E3 := eVec 0; let e₁ : E3 := eVec 1; let e₂ : E3 := eVec 2
  have hg2 : g₂ = fun x ↦ (1 * x 0 + 0) • e₁ := by ext; simp [g₂, e₁]
  have hg3 : g₃ = fun x ↦ (1 * x 1 + 0) • e₂ := by ext; simp [g₃, e₂]
  have hx0 : (fun x : E3 ↦ x 0 • e₂) = fun x ↦ (1 * x 0 + 0) • e₂ := by ext; simp
  have h12 : VLB g₁ g₂ = fun _ ↦ e₁ := by rw [hg2, vf_lb_ca (u := e₀)]; ext; simp [e₀, e₁]
  have h13 : VLB g₁ g₃ = 0 := by rw [hg3, vf_lb_ca (u := e₀)]; ext; simp [e₀]
  have h23 : VLB g₂ g₃ = fun x ↦ x 0 • e₂ := by rw [hg2, hg3, vf_lb_aa]; ext; simp [e₁, e₂]
  have h123 : VLB g₁ (VLB g₂ g₃) = fun _ ↦ e₂ := by
    rw [h23, hx0, vf_lb_ca (u := e₀)]; ext; simp [e₀, e₂]
  have h312 : VLB g₃ (VLB g₁ g₂) = fun _ ↦ -e₂ := by rw [h12, hg3, vf_lb_ac]; ext; simp [e₁, e₂]
  have h212 : VLB g₂ (VLB g₁ g₂) = 0 := by rw [h12, hg2, vf_lb_ac]; ext; simp [e₁]
  have h223 : VLB g₂ (VLB g₂ g₃) = 0 := by rw [h23, hg2, hx0, vf_lb_aa]; ext; simp [e₁, e₂]
  have h323 : VLB g₃ (VLB g₂ g₃) = 0 := by rw [h23, hg3, hx0, vf_lb_aa]; ext; simp [e₂]
  have hdiag i j : VLB (![g₁, g₂, g₃] i) (VLB (![g₁, g₂, g₃] i) (![g₁, g₂, g₃] j)) = 0 := by
    fin_cases i <;> fin_cases j <;> dsimp <;> first
      | rw [VectorField.lieBracket_self, vf_lb_zero_r] | (rw [h12]; exact vf_lb_cc _ _)
      | rw [h13, vf_lb_zero_r] | rw [vf_lb_skew g₂ g₁, vf_lb_neg_r, h212, neg_zero] | exact h223
      | rw [vf_lb_skew g₃ g₁, vf_lb_neg_r, h13, vf_lb_zero_r, neg_zero]
      | rw [vf_lb_skew g₃ g₂, vf_lb_neg_r, h323, neg_zero]
  have hpr : printedFGeneralOrder3 α 1 ![g₁, g₂, g₃] 0 =
      WithLp.toLp 2 ![1 / 3, 1 / 18, 1 / 108] := by
    rw [printedF3_third, vf_lb_skew g₂ g₁, vf_lb_skew g₃ g₁, vf_lb_skew g₃ g₂, vf_lb_neg_r,
      vf_lb_neg_r, vf_lb_neg_r, h212, h223, h323, h312, h12, h13, h23, vf_lb_cc, vf_lb_zero_r,
      vf_lb_zero_r, neg_zero]; ext k; fin_cases k <;> simp [g₁, g₂, g₃, e₁, e₂]
  have hrep : repairedFGeneralOrder3 α 1 ![g₁, g₂, g₃] 0 =
      WithLp.toLp 2 ![1 / 3, 1 / 18, 1 / 81] := by
    rw [repairedF3_third, h223, h212, h323, h123, h312, h12, h13, h23, vf_lb_cc, vf_lb_zero_r,
      vf_lb_zero_r, vf_lb_zero_r]; ext k; fin_cases k <;> simp [g₁, g₂, g₃, e₁, e₂]; norm_num
  have hbch : bchSwitchedVF 3 α 1 ![g₁, g₂, g₃] 0 = WithLp.toLp 2 ![1 / 3, 1 / 18, 1 / 81] := by
    rw [erratum3_chain_bch (0 : Fin 3) 1 2 (by decide) (by decide)]; ext k; fin_cases k <;> simp
  refine ⟨hdiag, fun h ↦ ?_, hbch.trans hrep.symm⟩
  rw [hpr, hrep] at h; have h2' := congrArg (fun z : E3 ↦ z 2) h; norm_num at h2'

/-- **Erratum 3c (`\eqref{F_general}`, `L198-206`, `N = 3`, planar `ℝ²` fields)**: On `ℝ²` with
`f₁(x) = (1, 0)`, `f₂(x) = (0, x₀)`, `f₃(x) = (0, x₁)` and `α = ![1/3, 1/3, 1/3]`,
`printedFGeneralOrder3` differs from `repairedFGeneralOrder3` at `τ = 1`, `bchSwitchedVF 3` and
`repairedFGeneralOrder3` agree up to `τ³`, and at `τ = 1` differ by `(1 / 1944) • e₁`. -/
theorem erratum3_N3_planar_witness :
    let α : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let f₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single 0 1
    let f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ x 0 • EuclideanSpace.single 1 1
    let f₃ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ x 1 • EuclideanSpace.single 1 1
    printedFGeneralOrder3 α 1 ![f₁, f₂, f₃] 0 ≠ repairedFGeneralOrder3 α 1 ![f₁, f₂, f₃] 0 ∧
    (∀ j ≤ 3, iteratedDeriv j (fun τ : ℝ ↦ bchSwitchedVF 3 α τ ![f₁, f₂, f₃] 0 -
      repairedFGeneralOrder3 α τ ![f₁, f₂, f₃] 0) 0 = 0) ∧
    bchSwitchedVF 3 α 1 ![f₁, f₂, f₃] 0 - repairedFGeneralOrder3 α 1 ![f₁, f₂, f₃] 0 =
      (1 / 1944 : ℝ) • EuclideanSpace.single 1 1 := by
  intro α f₁ f₂ f₃; let e₀ : E2 := eVec 0; let e₁ : E2 := eVec 1
  have hf2 : f₂ = fun x ↦ (1 * x 0 + 0) • e₁ := by ext; simp [f₂, e₁]
  have hf3 : f₃ = fun x ↦ (1 * x 1 + 0) • e₁ := by ext; simp [f₃, e₁]
  have h12 : VLB f₁ f₂ = fun _ ↦ e₁ := by rw [hf2, vf_lb_ca (u := e₀)]; ext; simp [e₀, e₁]
  have h13 : VLB f₁ f₃ = 0 := by rw [hf3, vf_lb_ca (u := e₀)]; ext; simp [e₀]
  have h23 : VLB f₂ f₃ = f₂ := by rw [hf2, hf3, vf_lb_aa]; ext; simp [e₁]
  have h112 : VLB f₁ (VLB f₁ f₂) = 0 := by rw [h12, vf_lb_cc]
  have h212 : VLB f₂ (VLB f₁ f₂) = 0 := by rw [h12, hf2, vf_lb_ac]; ext; simp [e₁]
  have h312 : VLB f₃ (VLB f₁ f₂) = fun _ ↦ -e₁ := by rw [h12, hf3, vf_lb_ac]; ext; simp [e₁]
  have h13_z X : VLB X (VLB f₁ f₃) = 0 := by rw [h13, vf_lb_zero_r]
  have h223 : VLB f₂ (VLB f₂ f₃) = 0 := by rw [h23, VectorField.lieBracket_self]
  have h323 : VLB f₃ (VLB f₂ f₃) = -f₂ := by rw [h23, vf_lb_skew f₃ f₂, h23]
  have h_an (i : Fin 3) : AnalyticOnNhd ℝ (![f₁, f₂, f₃] i) univ := fun x _ ↦ by
    fin_cases i <;> [exact analyticAt_const; exact ((pj (0 : Fin 2)).analyticAt x).smul
      analyticAt_const; exact ((pj (1 : Fin 2)).analyticAt x).smul analyticAt_const]
  have hpr : printedFGeneralOrder3 α 1 ![f₁, f₂, f₃] 0 = WithLp.toLp 2 ![1 / 3, 7 / 108] := by
    rw [printedF3_third, vf_lb_skew f₂ f₁, vf_lb_skew f₃ f₁, vf_lb_skew f₃ f₂, vf_lb_neg_r,
      vf_lb_neg_r, vf_lb_neg_r, h112, h13_z f₁, h212, h13_z f₃, h223, h323, h312, h12, h13, h23]
    ext k; fin_cases k <;> simp [f₁, f₂, f₃, e₁]; norm_num
  have hrep : repairedFGeneralOrder3 α 1 ![f₁, f₂, f₃] 0 = WithLp.toLp 2 ![1 / 3, 11 / 162] := by
    rw [repairedF3_third, h112, h13_z f₁, h223, h212, h13_z f₃, h323, h13_z f₂, h312, h23, h12,
      h13]; ext k; fin_cases k <;> simp [f₁, f₂, f₃, e₁]; norm_num
  have hbch : bchSwitchedVF 3 α 1 ![f₁, f₂, f₃] 0 = WithLp.toLp 2 ![1 / 3, 133 / 1944] := by
    rw [erratum3_chain_bch (0 : Fin 2) 1 1 (by decide) (by decide)]
    ext k; fin_cases k <;> simp; norm_num
  refine ⟨fun h ↦ ?_, fun j hj ↦ bchSwitchedVF_order3_derivs isOpen_univ le_rfl α h_an
      (mem_univ 0) hj, by rw [hbch, hrep]; ext k; fin_cases k <;> simp; norm_num⟩
  rw [hpr, hrep] at h; have h1' := congrArg (fun z : E2 ↦ z 1) h; norm_num at h1'

end Erratum3

/-! ### 4. Erratum 4: Missing Parentheses in `\eqref{CSTR_affine}` (`L457-460`) -/

section Erratum4

/-- **Erratum 4 (`\eqref{CSTR_affine}`, `L457-460` vs Table 1 row `M = 1` at `L542`)**:
`cstr2PrintedDrift 0 ≠ 0` whereas `cstr2Drift 0 = 0` (`cstr2Drift_zero`). -/
theorem erratum4_cstr2_printed_drift_nonzero : cstr2PrintedDrift 0 ≠ 0 ∧ cstr2Drift 0 = 0 := by
  refine ⟨fun h0 ↦ ?_, cstr2Drift_zero⟩
  have h00 := congrArg (fun x : E2 ↦ x 0) h0; simp at h00
  linarith [Real.exp_pos (-(1777 / 100 : ℝ))]

end Erratum4

/-! ### 5. Erratum 5: Divergence of BCHD on Analytic Vector Fields for All `τ > 0` -/

section Erratum5

/-- Open strip `D = {x ∈ ℝ² | |x₀| < 1}` for Erratum 5 (`L236-237`). -/
def erratum5D : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| < 1}
theorem erratum5D_def : erratum5D = {x : EuclideanSpace ℝ (Fin 2) | |x 0| < 1} := by rfl
@[simp] theorem mem_erratum5D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ erratum5D ↔ |x 0| < 1 := by rfl
/-- Constant analytic vector field `f₁(x) = (1, 0)ᵀ` on `erratum5D`. -/
def erratum5F1 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ EuclideanSpace.single 0 1
theorem erratum5F1_def :
    erratum5F1 = fun _ : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.single 0 (1 : ℝ) := by rfl
/-- Analytic vector field `f₂(x) = (0, (1 - x₀)⁻¹)ᵀ` on `erratum5D`. -/
def erratum5F2 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, (1 - x 0)⁻¹]
theorem erratum5F2_def :
    erratum5F2 = fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![0, (1 - x 0)⁻¹] := by rfl
theorem erratum5D_isOpen : IsOpen erratum5D := (show erratum5D = (fun x : E2 ↦ x 0) ⁻¹' Ioo (-1) 1
  by ext x; simp [abs_lt]) ▸ isOpen_Ioo.preimage (pj (0 : Fin 2)).continuous
theorem zero_mem_erratum5D : (0 : EuclideanSpace ℝ (Fin 2)) ∈ erratum5D := by simp
theorem erratum5F1_analyticOnNhd : AnalyticOnNhd ℝ erratum5F1 erratum5D :=
  fun _ _ ↦ analyticAt_const
theorem erratum5F2_analyticOnNhd : AnalyticOnNhd ℝ erratum5F2 erratum5D := fun x hx ↦ by
  rw [show erratum5F2 = fun y ↦ (1 - y 0)⁻¹ • eVec (n := 2) 1 by
    ext y i; fin_cases i <;> simp [erratum5F2]]
  exact (((analyticAt_const (v := (1 : ℝ))).sub ((pj (0 : Fin 2)).analyticAt x)).inv
    (sub_ne_zero.mpr (abs_lt.mp (mem_erratum5D_iff.mp hx)).2.ne')).smul analyticAt_const

private def wordBoolSign : List Bool → ℤ
  | [] | [false] | [true, true] | true :: _ :: _ :: _ => 0
  | [true] => 1 | [true, false] => -1 | false :: y :: rest => wordBoolSign (y :: rest)
private def dynkinAdCoeff (k : ℕ) : ℚ := ((dynkinCompositions (k + 1)).map fun rs ↦
  dynkinTermCoeff rs * (wordBoolSign (dynkinWordList false true rs) : ℚ)).sum
private lemma iteratedLieBracketRight_boolWord {L : Type*} [LieRing L] [Module ℚ L]
    (X Y : L) (hY : ∀ n : ℕ, ⁅Y, Nat.iterate (fun z ↦ ⁅X, z⁆) n Y⁆ = 0) : ∀ bs : List Bool,
    2 ≤ bs.length → iteratedLieBracketRight (bs.map fun b ↦ if b then Y else X) =
      (wordBoolSign bs : ℚ) • Nat.iterate (fun z ↦ ⁅X, z⁆) (bs.length - 1) Y
  | [], h | [_], h => by simp at h
  | [false, false], _ | [false, true], _ | [true, true], _ => by simp [wordBoolSign]
  | [true, false], _ => by simp [wordBoolSign, lie_skew Y X]
  | false :: y :: z :: r, _ => by
    have hm : (y :: z :: r).map (fun b ↦ if b then Y else X) =
        (if y then Y else X) :: (z :: r).map (fun b ↦ if b then Y else X) := rfl
    rw [List.map_cons, hm, iteratedLieBracketRight_cons_cons, ← hm,
      iteratedLieBracketRight_boolWord X Y hY (y :: z :: r) (by simp), TauCeti.lie_rat_smul,
      wordBoolSign, show (if false then Y else X) = X from rfl,
      show (false :: y :: z :: r).length - 1 = ((y :: z :: r).length - 1) + 1 by simp,
      Function.iterate_succ_apply']
  | true :: y :: z :: r, _ => by
    have hm : (y :: z :: r).map (fun b ↦ if b then Y else X) =
        (if y then Y else X) :: (z :: r).map (fun b ↦ if b then Y else X) := rfl
    rw [List.map_cons, hm, iteratedLieBracketRight_cons_cons, ← hm,
      iteratedLieBracketRight_boolWord X Y hY (y :: z :: r) (by simp), TauCeti.lie_rat_smul,
      show (if true then Y else X) = Y from rfl, hY _, smul_zero, wordBoolSign, Int.cast_zero,
      zero_smul]
private lemma bchDynkinHomog_eq_dynkinAdCoeff {L : Type*} [LieRing L] [Module ℚ L]
    (X Y : L) (hY : ∀ n : ℕ, ⁅Y, Nat.iterate (fun z ↦ ⁅X, z⁆) n Y⁆ = 0) {k : ℕ} (_ : 1 ≤ k) :
    bchDynkinHomog (k + 1) X Y = dynkinAdCoeff k • Nat.iterate (fun z ↦ ⁅X, z⁆) k Y := by
  have hsm (l : List ℚ) (v : L) : (l.map (· • v)).sum = l.sum • v := by
    induction l <;> simp [*, add_smul]
  rw [bchDynkinHomog_def, dynkinAdCoeff, ← hsm, List.map_map]; congr 1
  exact List.map_congr_left fun rs hrs ↦ by
    have hl := dynkinWordList_length_of_mem_dynkinCompositions false true hrs
    rw [Function.comp_apply, show dynkinWordList X Y rs = (dynkinWordList false true rs).map
        fun b ↦ if b then Y else X by rw [map_dynkinWordList]; rfl,
      iteratedLieBracketRight_boolWord X Y hY _ (by omega), hl, Nat.add_sub_cancel, smul_smul]

section BernoulliMatrixModel
open PaperLib PaperLib.TruncatedPolynomial TauCeti
attribute [local instance 100] LieRing.ofAssociativeRing
private abbrev TPoly (k : ℕ) := TruncatedPolynomial ℚ (k + 1)
private abbrev Mat2 (k : ℕ) := Matrix (Fin 2) (Fin 2) (TPoly k)
private abbrev UEA := _root_.UniversalEnvelopingAlgebra
private abbrev m2 {R : Type*} [Zero R] (a b : R) := Matrix.of ![![a, b], ![0, 0]]
private lemma m2_zero {R : Type*} [Zero R] : m2 (0 : R) 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma m2_mul {R : Type*} [CommRing R] (a b c d : R) : m2 a b * m2 c d =
    m2 (a * c) (a * d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private def nilpSubalg (k : ℕ) : LieSubalgebra ℚ (Mat2 k) where
  carrier := {M | (∃ u : TPoly k, M 0 0 = eps ℚ (k + 1) * u) ∧ M 1 0 = 0 ∧ M 1 1 = 0}
  zero_mem' := ⟨⟨0, (mul_zero _).symm⟩, rfl, rfl⟩
  add_mem' := fun ⟨⟨u, hu⟩, h10, h11⟩ ⟨⟨v, hv⟩, g10, g11⟩ ↦
    ⟨⟨u + v, by rw [Matrix.add_apply, hu, hv, mul_add]⟩, by simp [h10, g10], by simp [h11, g11]⟩
  smul_mem' c _ := fun ⟨⟨u, hu⟩, h10, h11⟩ ↦
    ⟨⟨c • u, by rw [Matrix.smul_apply, hu, mul_smul_comm]⟩, by simp [h10], by simp [h11]⟩
  lie_mem' {a b} ha hb := ⟨⟨0, by change (a * b - b * a) 0 0 = _; simp [Matrix.mul_apply,
      Fin.sum_univ_two, ha.2.1, hb.2.1, mul_comm]⟩,
    by change (a * b - b * a) 1 0 = 0; simp [Matrix.mul_apply, Fin.sum_univ_two, ha.2.1, hb.2.1],
    by change (a * b - b * a) 1 1 = 0; simp [Matrix.mul_apply, Fin.sum_univ_two,
      ha.2.1, hb.2.1, ha.2.2, hb.2.2]⟩
private lemma nilpSubalg_eq {k : ℕ} (z : nilpSubalg k) {u : TPoly k}
    (hu : z.1 0 0 = eps ℚ (k + 1) * u) : (z : Mat2 k) = m2 (eps ℚ (k + 1) * u) (z.1 0 1) := by
  have h := z.2.2; ext i j; fin_cases i <;> fin_cases j <;> simp [hu, h.1, h.2]
private lemma nilpMat_list_prod {k : ℕ} : ∀ l : List (nilpSubalg k), l ≠ [] →
    ∃ u v : TPoly k, (l.map Subtype.val).prod =
      m2 (eps ℚ (k + 1) ^ l.length * u) (eps ℚ (k + 1) ^ (l.length - 1) * v)
  | [], h => absurd rfl h
  | [a], _ => let ⟨u, hu⟩ := a.2.1; ⟨u, a.1 0 1, by simpa using nilpSubalg_eq a hu⟩
  | a :: b :: r, _ => by
    obtain ⟨u₁, hu₁⟩ := a.2.1; obtain ⟨u, v, huv⟩ := nilpMat_list_prod (b :: r) (by simp)
    refine ⟨u₁ * u, u₁ * v, ?_⟩
    rw [List.map_cons, List.prod_cons, nilpSubalg_eq a hu₁, huv, m2_mul]
    simp only [List.length_cons, Nat.add_sub_cancel]; congr 1 <;> ring
private lemma nilpMat_prod_eq_zero {k : ℕ} (g : Fin (k + 3) → nilpSubalg k) :
    (List.ofFn fun i ↦ (g i : Mat2 k)).prod = 0 := by
  obtain ⟨_, _, hp⟩ := nilpMat_list_prod (List.ofFn g) (by simp)
  rw [show (List.ofFn fun i ↦ (g i : Mat2 k)) = (List.ofFn g).map Subtype.val by
      rw [List.map_ofFn]; rfl, hp, List.length_ofFn, show k + 3 - 1 = k + 2 by omega,
    eps_pow_eq_zero_of_lt (by omega : k + 1 < k + 3), eps_pow_succ_eq_zero, zero_mul, zero_mul]
  exact m2_zero
private lemma upperTri_pow {R : Type*} [CommRing R] (x y : R) : ∀ m : ℕ, 1 ≤ m →
    (m2 x y) ^ m = m2 (x ^ m) (x ^ (m - 1) * y) := fun m hm ↦ by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ _ _ ih => rw [pow_succ, ih, m2_mul, ← pow_succ, Nat.add_sub_cancel]

private def truncQuotHom (k : ℕ) : PowerSeries ℚ →+* TPoly k where
  toFun f := ofCoeff (fun i : Fin (k + 2) ↦ PowerSeries.coeff (i : ℕ) f)
  map_one' := by
    ext j hj; rw [coeff_ofCoeff, dite_eq_left hj, coeff_one, PowerSeries.coeff_one]
  map_mul' f g := by
    ext j hj; rw [coeff_ofCoeff, dite_eq_left hj, coeff_mul_of_le hj, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hpq
    rw [coeff_ofCoeff, dite_eq_left (by omega), coeff_ofCoeff, dite_eq_left (by omega)]
  map_zero' := by ext j hj; simp [coeff_ofCoeff, hj]
  map_add' f g := by ext j hj; simp [coeff_ofCoeff, hj]
private lemma coeff_truncQuotHom_of_le {k j : ℕ} (hj : j ≤ k + 1) (f : PowerSeries ℚ) :
    coeff j (truncQuotHom k f) = PowerSeries.coeff j f := by
  change coeff j (ofCoeff (fun i : Fin (k + 2) ↦ PowerSeries.coeff (i : ℕ) f)) = _
  rw [coeff_ofCoeff, dite_eq_left hj]
private lemma truncQuotHom_X (k : ℕ) : truncQuotHom k PowerSeries.X = eps ℚ (k + 1) := by
  ext j hj; rw [coeff_truncQuotHom_of_le hj, PowerSeries.coeff_X, coeff_eps]; simp [hj]

private lemma log_expAB_entry_eq_bernoulli (k : ℕ) :
    let e : TPoly k := eps ℚ (k + 1); let A : Mat2 k := m2 e 0; let B : Mat2 k := m2 0 1
    coeff k (IsNilpotent.log (IsNilpotent.exp A * IsNilpotent.exp B) 0 1) =
      bernoulli' k / (k.factorial : ℚ) := by
  intro e A B; have he_pow : e ^ (k + 2) = 0 := eps_pow_succ_eq_zero ℚ (k + 1)
  let expE : TPoly k := IsNilpotent.exp e; let u : TPoly k := expE - 1
  have hu_nil : u ^ (k + 2) = 0 := IsNilpotent.pow_exp_sub_one_eq_zero he_pow
  have hexpA : IsNilpotent.exp A = Matrix.of ![![expE, 0], ![0, 1]] := by
    dsimp only [expE]
    rw [IsNilpotent.exp_eq_sum (show A ^ (k + 2) = 0 from by
        rw [upperTri_pow e 0 (k + 2) (by omega), he_pow, mul_zero]; exact m2_zero),
      IsNilpotent.exp_eq_sum he_pow]; ext i j
    rw [Matrix.sum_apply, Finset.sum_range_succ', Finset.sum_congr rfl fun m _ ↦ by
      rw [Matrix.smul_apply, upperTri_pow e 0 (m + 1) (Nat.succ_pos m)]]
    (conv_rhs => rw [Finset.sum_range_succ']); fin_cases i <;> fin_cases j <;> simp [e]
  have hexpB : IsNilpotent.exp B = Matrix.of ![![1, 1], ![0, 1]] := by
    rw [IsNilpotent.exp_eq_sum (by rw [sq, m2_mul, zero_mul, zero_mul]; exact m2_zero),
      Finset.sum_range_succ, Finset.sum_range_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hU_eq : IsNilpotent.exp A * IsNilpotent.exp B - 1 = m2 u expE := by
    rw [hexpA, hexpB]; ext i j; fin_cases i <;> fin_cases j <;> simp [u, expE]
  have hU_pow0 : (IsNilpotent.exp A * IsNilpotent.exp B - 1) ^ (k + 3) = 0 := by
    rw [hU_eq, upperTri_pow u expE (k + 3) (by omega), show k + 3 - 1 = k + 2 by omega,
      pow_succ u (k + 2), hu_nil, zero_mul, zero_mul]; exact m2_zero
  let L₀ : TPoly k :=
    ∑ m ∈ Finset.range (k + 2), ((-1 : ℚ) ^ (m + 1 + 1) / ((m + 1 : ℕ) : ℚ)) • (u ^ m * expE)
  have hL₀_entry : IsNilpotent.log (IsNilpotent.exp A * IsNilpotent.exp B) 0 1 = L₀ := by
    rw [IsNilpotent.log_eq_sum hU_pow0, Matrix.sum_apply, Finset.sum_range_succ']
    simp only [Nat.cast_zero, div_zero, zero_smul, Matrix.zero_apply, add_zero]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Matrix.smul_apply, hU_eq, upperTri_pow _ _ (m + 1) (Nat.succ_pos m)]; rfl
  have hL₀_eq : L₀ * u = e * expE := by
    rw [← (IsNilpotent.log_exp (isNilpotent_eps ℚ (k + 1)) : IsNilpotent.log expE = e),
      IsNilpotent.log_eq_sum (by rw [pow_succ u (k + 2), hu_nil, zero_mul]),
      Finset.sum_range_succ']; simp only [Nat.cast_zero, div_zero, zero_smul, add_zero, L₀,
      Finset.sum_mul, smul_mul_assoc]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [mul_assoc, mul_comm expE u, ← mul_assoc, ← pow_succ]
  let B_k : TPoly k := truncQuotHom k (bernoulli'PowerSeries ℚ)
  have hB_eq : B_k * u = e * expE := by
    have ht : truncQuotHom k (PowerSeries.exp ℚ) = expE := by
      ext j hj; dsimp only [expE]
      rw [coeff_truncQuotHom_of_le hj, PowerSeries.coeff_exp, IsNilpotent.exp_eq_sum he_pow,
        coeff_sum]; dsimp only [e]; simp_rw [coeff_smul, coeff_eps_pow]
      rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h.symm])
        (fun hc ↦ absurd (Finset.mem_range.mpr (by omega)) hc)]; simp [hj, one_div]
    have hb := congrArg (truncQuotHom k) (bernoulli'PowerSeries_mul_exp_sub_one ℚ)
    rwa [map_mul, map_sub, map_one, map_mul, truncQuotHom_X, ht] at hb
  let W : TPoly k := ∑ i ∈ Finset.range (k + 1), (((i + 1).factorial : ℚ)⁻¹) • e ^ i
  have hu_factor : u = e * W := by
    dsimp only [u, expE, W]; rw [IsNilpotent.exp_eq_sum he_pow, Finset.sum_range_succ',
      Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_right,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, ← pow_succ']
  obtain ⟨w, hw⟩ : IsUnit W := (isUnit_iff_isUnit_coeff_zero W).mpr (by
    rw [show coeff 0 W = 1 from by
      simp only [W, e, coeff_sum, coeff_smul, coeff_eps_pow]
      rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [hi.symm]) (by simp)]; simp]
    exact isUnit_one)
  have hc := congrArg (coeff (k + 1)) (show rightShift 1 (B_k - L₀) = 0 by
    rw [rightShift_def, pow_one, mul_comm]; simpa [mul_assoc] using congrArg
      (· * (↑w⁻¹ : TPoly k)) (show (B_k - L₀) * e * ↑w = 0 by
        rw [mul_assoc, hw, ← hu_factor, sub_mul, hB_eq, hL₀_eq, sub_self]))
  rw [coeff_rightShift, ite_eq_left ⟨by omega, le_rfl⟩, Nat.add_sub_cancel, coeff_zero,
    coeff_sub, sub_eq_zero] at hc
  rw [hL₀_entry, ← hc, coeff_truncQuotHom_of_le (Nat.le_succ k), coeff_bernoulli'PowerSeries]; rfl

private lemma adCoeff_eq_bernoulli_div_factorial {k : ℕ} (hk : 1 ≤ k) :
    dynkinAdCoeff k = bernoulli' k / (k.factorial : ℚ) := by
  let e : TPoly k := eps ℚ (k + 1); let A : Mat2 k := m2 e 0; let B : Mat2 k := m2 0 1
  let a₀ : nilpSubalg k := ⟨A, ⟨⟨1, by simp [A, e]⟩, rfl, rfl⟩⟩
  let b₀ : nilpSubalg k := ⟨B, ⟨⟨0, by simp [B]⟩, rfl, rfl⟩⟩
  have had (m : ℕ) : (Nat.iterate (fun z ↦ ⁅a₀, z⁆) m b₀).val = m2 0 (e ^ m) := by
    induction m with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [b₀, B]
    | succ m ih =>
      rw [Function.iterate_succ_apply']; change A * _ - _ * A = _; rw [ih]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, pow_succ']
  have hY0 m : ⁅b₀, Nat.iterate (fun z ↦ ⁅a₀, z⁆) m b₀⁆ = 0 := Subtype.ext <| by
    change B * _ - _ * B = 0; rw [had m]; ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have htrunc_bch : ((bchDynkinTrunc (k + 2) a₀ b₀ : nilpSubalg k) : Mat2 k) = A + B +
      ∑ m ∈ Finset.Icc 1 (k + 1), dynkinAdCoeff m • m2 0 (e ^ m) := by
    rw [bchDynkinTrunc_def, show Finset.Icc 1 (k + 2) = insert 1 ((Finset.Icc 1 (k + 1)).image
      (· + 1)) by ext d; simp; omega, Finset.sum_insert (by simp), Finset.sum_image
      (fun _ _ _ _ h ↦ by omega), bchDynkinHomog_one, Finset.sum_congr rfl fun m hm ↦
      bchDynkinHomog_eq_dynkinAdCoeff a₀ b₀ hY0 (Finset.mem_Icc.mp hm).1]
    push_cast; exact congrArg (A + B + ·) (Finset.sum_congr rfl fun m _ ↦ by rw [← had m])
  let φ : UEA ℚ (nilpSubalg k) →ₐ[ℚ] Mat2 k :=
    _root_.UniversalEnvelopingAlgebra.lift ℚ (nilpSubalg k).incl
  have hker : (envelopingAugIdeal ℚ (nilpSubalg k)) ^ (k + 2 + 1) ≤ RingHom.ker φ.toRingHom := by
    rw [envelopingAugIdeal_def,
      TauCeti.UniversalEnvelopingAlgebra.augmentation_toIdeal_pow_eq_span_range_ι_pow,
      Ideal.span_le]
    intro u hu; obtain ⟨f, rfl⟩ := Set.mem_pow.mp hu
    choose g hg using fun i : Fin (k + 2 + 1) ↦ (f i).property
    have hprod : (List.ofFn fun i ↦ φ (UniversalEnvelopingAlgebra.ι ℚ (g i))).prod = 0 := by
      have h1 : (List.ofFn fun i ↦ φ (UniversalEnvelopingAlgebra.ι ℚ (g i))) =
          List.ofFn fun i ↦ (g i : Mat2 k) := by
        congr 1; funext i; dsimp only [φ]
        rw [_root_.UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
      rw [h1]; exact nilpMat_prod_eq_zero g
    simpa only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_list_prod, List.map_ofFn, Function.comp_def, ← hg] using hprod
  let lift := truncatedEnvelopingLift ℚ (nilpSubalg k) φ hker
  have hlift_lie z : lift (truncatedEnvelopingLieHom ℚ (nilpSubalg k) (k + 2 + 1) z) =
      (z : Mat2 k) := by
    rw [truncatedEnvelopingLift_lieHom, _root_.UniversalEnvelopingAlgebra.lift_ι_apply]; rfl
  have hlog_eq : ((bchDynkinTrunc (k + 2) a₀ b₀ : nilpSubalg k) : Mat2 k) =
      IsNilpotent.log (IsNilpotent.exp A * IsNilpotent.exp B) := by
    have hU := truncatedEnvelopingLieHom_bchDynkinTrunc ℚ (k + 2) a₀ b₀; dsimp only at hU
    rw [show @bchDynkinTrunc (nilpSubalg k) _ (Module.compHom (nilpSubalg k) (algebraMap ℚ ℚ))
      (k + 2) a₀ b₀ = bchDynkinTrunc (k + 2) a₀ b₀ from congrArg (fun m ↦
      @bchDynkinTrunc (nilpSubalg k) _ m (k + 2) a₀ b₀) (Subsingleton.elim _ _)] at hU
    have hU' := congrArg lift hU
    rwa [hlift_lie, IsNilpotent.map_log (isNilpotent_exp_mul_exp_sub_one_truncatedEnvelopingLieHom
      ℚ _ (k + 2 + 1) a₀ b₀) lift, map_mul, IsNilpotent.map_exp
      (isNilpotent_truncatedEnvelopingLieHom ℚ _ (k + 2 + 1) a₀) lift, IsNilpotent.map_exp
      (isNilpotent_truncatedEnvelopingLieHom ℚ _ (k + 2 + 1) b₀) lift, hlift_lie, hlift_lie]
      at hU'
  have hcoeff_bch : coeff k (((bchDynkinTrunc (k + 2) a₀ b₀ : nilpSubalg k) : Mat2 k) 0 1) =
      dynkinAdCoeff k := by
    rw [show ((bchDynkinTrunc (k + 2) a₀ b₀ : nilpSubalg k) : Mat2 k) 0 1 = 1 + ∑ m ∈ Finset.Icc 1
        (k + 1), dynkinAdCoeff m • e ^ m by rw [htrunc_bch]; simp [A, B, Matrix.sum_apply],
      coeff_add, coeff_one, ite_eq_right (by omega), zero_add, coeff_sum, Finset.sum_eq_single k
        (fun m _ hmk ↦ by rw [coeff_smul, coeff_eps_pow, ite_eq_right fun h ↦ hmk h.1.symm,
          mul_zero]) (fun hc ↦ absurd (Finset.mem_Icc.mpr ⟨hk, Nat.le_succ k⟩) hc),
      coeff_smul, coeff_eps_pow_self (Nat.le_succ k), mul_one]
  rw [← hcoeff_bch, hlog_eq]; exact log_expAB_entry_eq_bernoulli k
end BernoulliMatrixModel

/-- **Erratum 5a (Exact Bernoulli-number Dynkin coefficient)**: In any `[LieRing L] [Module ℚ L]`,
if `⁅Y, ad_X^n Y⁆ = 0` for all `n : ℕ`, then for every `k ≥ 1`,
`bchDynkinHomog (k + 1) X Y = (bernoulli' k / k!) • ad_X^k Y`. -/
theorem erratum5_bchDynkinHomog_ad_coeff {L : Type*} [LieRing L] [Module ℚ L]
    (X Y : L) (hY : ∀ n : ℕ, ⁅Y, Nat.iterate (fun z ↦ ⁅X, z⁆) n Y⁆ = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    bchDynkinHomog (k + 1) X Y =
      (bernoulli' k / (k.factorial : ℚ)) • Nat.iterate (fun z ↦ ⁅X, z⁆) k Y := by
  rw [bchDynkinHomog_eq_dynkinAdCoeff X Y hY hk, adCoeff_eq_bernoulli_div_factorial hk]

private def erratum5Mode (m : ℕ) (x : E2) : E2 :=
  ((m.factorial : ℝ) * ((1 - x 0) ^ (m + 1))⁻¹) • eVec 1
private lemma erratum5Mode_hasFDerivAt (m : ℕ) {x : E2} (hx : x ∈ erratum5D) :
    HasFDerivAt (erratum5Mode m) (((((m + 1).factorial : ℝ) * ((1 - x 0) ^ (m + 2))⁻¹) •
      pj (0 : Fin 2)).smulRight (eVec (n := 2) 1)) x := by
  have hne : 1 - x 0 ≠ 0 := sub_ne_zero.mpr (abs_lt.mp (mem_erratum5D_iff.mp hx)).2.ne'
  refine (((((hasDerivAt_const (x 0) (1 : ℝ)).fun_sub (hasDerivAt_id (x 0))).fun_pow
    (m + 1)).inv (pow_ne_zero _ hne) |>.const_mul (m.factorial : ℝ)).congr_deriv ?_
    |>.comp_hasFDerivAt x (pj (0 : Fin 2)).hasFDerivAt).smul_const (eVec (n := 2) 1)
  simp only [id_eq, Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; field_simp [hne]; ring

private lemma erratum5_vf_scaled {k : ℕ} (hk : 1 ≤ k) (c₁ c₂ : ℝ) :
    vfBchDynkinHomog (k + 1) (fun x ↦ c₁ • erratum5F1 x) (fun x ↦ c₂ • erratum5F2 x) 0 =
      (c₁ ^ k * c₂ * (bernoulli' k : ℝ)) • eVec (n := 2) 1 := by
  have hm_cd (m : ℕ) : ContDiffOn ℝ ∞ (erratum5Mode m) erratum5D := (contDiffOn_const.mul
    (((contDiffOn_const.sub (pj (0 : Fin 2)).contDiff.contDiffOn).pow _).inv fun _ hy ↦
      pow_ne_zero _ (sub_ne_zero.mpr (abs_lt.mp (mem_erratum5D_iff.mp hy)).2.ne'))).smul
    contDiffOn_const
  have hf2_eq : erratum5F2 = erratum5Mode 0 := by
    ext y i; fin_cases i <;> simp [erratum5F2, erratum5Mode]
  let G₀ := mkG erratum5D_isOpen ⟨erratum5F1, contDiffOn_const⟩
  let G₁ := mkG erratum5D_isOpen ⟨fun x ↦ c₁ • erratum5F1 x, contDiffOn_const.const_smul c₁⟩
  let G₂ := mkG erratum5D_isOpen ⟨fun x ↦ c₂ • erratum5F2 x, (hf2_eq ▸ hm_cd 0).const_smul c₂⟩
  let M (m : ℕ) := mkG erratum5D_isOpen ⟨erratum5Mode m, hm_cd m⟩
  have hG2_eq : G₂ = c₂ • M 0 := germExt fun y _ ↦ by simp [G₂, M, evalG_mk, hf2_eq]
  have had (m : ℕ) : Nat.iterate (fun z ↦ ⁅G₁, z⁆) m G₂ = (c₁ ^ m * c₂) • M m := by
    induction m with
    | zero => simp [hG2_eq]
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, show G₁ = c₁ • G₀ from rfl, lie_smul, smul_lie,
        smul_smul, show ⁅G₀, M m⁆ = M (m + 1) from germExt fun y hy ↦ by
          dsimp only [M, G₀]; rw [bracket_mk, evalG_mk, evalG_mk]
          change VLB erratum5F1 (erratum5Mode m) y = erratum5Mode (m + 1) y
          rw [vectorFieldBracket_apply, (erratum5Mode_hasFDerivAt m hy).fderiv, erratum5F1_def]
          simp [erratum5Mode]]; congr 1; ring
  have hY0 (m : ℕ) : ⁅G₂, Nat.iterate (fun z ↦ ⁅G₁, z⁆) m G₂⁆ = 0 := by
    rw [had m, hG2_eq, lie_smul, smul_lie, smul_smul, show ⁅M 0, M m⁆ = 0 from germExt fun y hy ↦
      by dsimp only [M]; rw [bracket_mk, evalG_mk, map_zero]
         change VLB (erratum5Mode 0) (erratum5Mode m) y = 0
         rw [vectorFieldBracket_apply, (erratum5Mode_hasFDerivAt 0 hy).fderiv,
           (erratum5Mode_hasFDerivAt m hy).fderiv]; simp [erratum5Mode], smul_zero]
  have heval := congrArg (evalG (hD := erratum5D_isOpen) zero_mem_erratum5D)
    (erratum5_bchDynkinHomog_ad_coeff G₁ G₂ hY0 hk)
  rw [bchDynkinHomog_vfGerm, evalG_mk, had k, germ_qsmul, map_smul, map_smul, evalG_mk,
    smul_smul] at heval; dsimp only at heval
  rw [heval, show erratum5Mode k 0 = (k.factorial : ℝ) • eVec (n := 2) 1 by simp [erratum5Mode],
    smul_smul]; congr 1; push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

/-- **Erratum 5b (`L236-237`)**: Exact evaluation
`vfBchDynkinHomog (k + 1) erratum5F1 erratum5F2 0 = (bernoulli' k : ℝ) • e₁` for `1 ≤ k`. -/
theorem erratum5_vfBchDynkinHomog_eval {k : ℕ} (hk : 1 ≤ k) :
    vfBchDynkinHomog (k + 1) erratum5F1 erratum5F2 0 =
      (bernoulli' k : ℝ) • EuclideanSpace.single 1 (1 : ℝ) := by
  simpa using erratum5_vf_scaled hk 1 1

/-- **Erratum 5c (`L236-237`, CBHD divergence)**: For EVERY `α₁ > 0`, `α₂ > 0`, `τ > 0`:
1. Every even-order term `2 * m + 2` (`m ≥ 1`) vanishes at `0`;
2. Every odd-order term `2 * m + 1` (`m ≥ 1`) has norm at least
   `2 * (α₂ * τ) * (2 * m)! * (α₁ * τ / (2 * π)) ^ (2 * m)`;
3. `‖bchSwitchedVF M ![α₁, α₂] τ ![erratum5F1, erratum5F2] 0‖` is unbounded above as `M → ∞`
   and hence does not converge to any limit. -/
theorem erratum5_cbhd_diverges_all_pos_tau {α₁ α₂ τ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hτ : 0 < τ) :
    (∀ {m : ℕ}, 1 ≤ m →
      vfBchDynkinHomog (2 * m + 2)
        (fun x ↦ (α₁ * τ) • erratum5F1 x) (fun x ↦ (α₂ * τ) • erratum5F2 x) 0 = 0) ∧
    (∀ {m : ℕ}, 1 ≤ m →
      2 * (α₂ * τ) * ((2 * m).factorial : ℝ) * (α₁ * τ / (2 * Real.pi)) ^ (2 * m) ≤
        ‖vfBchDynkinHomog (2 * m + 1)
          (fun x ↦ (α₁ * τ) • erratum5F1 x) (fun x ↦ (α₂ * τ) • erratum5F2 x) 0‖) ∧
    ¬ BddAbove (Set.range fun M : ℕ ↦
      ‖bchSwitchedVF M ![α₁, α₂] τ ![erratum5F1, erratum5F2] 0‖) ∧
    ¬ ∃ l : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun M : ℕ ↦
        bchSwitchedVF M ![α₁, α₂] τ ![erratum5F1, erratum5F2] 0) atTop (𝓝 l) := by
  let F₁ := fun x ↦ (α₁ * τ) • erratum5F1 x; let F₂ := fun x ↦ (α₂ * τ) • erratum5F2 x
  have heven {m : ℕ} (hm : 1 ≤ m) : vfBchDynkinHomog (2 * m + 2) F₁ F₂ 0 = 0 := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, erratum5_vf_scaled (by omega),
      bernoulli'_eq_zero_of_odd ⟨m, rfl⟩ (by omega)]; simp
  have hzeta_lb {m : ℕ} (hm : 1 ≤ m) : 2 * ((2 * m).factorial : ℝ) / (2 * Real.pi) ^ (2 * m) ≤
      |((bernoulli' (2 * m) : ℚ) : ℝ)| := by
    have h2 := ((le_div_iff₀ (by positivity : (0 : ℝ) < ((2 * m).factorial : ℝ))).mp (by
      rw [← bernoulli_eq_bernoulli'_of_ne_one (by omega)]
      simpa using le_hasSum (hasSum_zeta_nat (k := m) (by omega)) 1 fun _ _ ↦ by positivity :
      (1 : ℝ) ≤ (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
        ((bernoulli' (2 * m) : ℚ) : ℝ) / ((2 * m).factorial : ℝ))).trans (le_abs_self _)
    rw [one_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h2
    rw [div_le_iff₀ (by positivity), mul_pow, show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m - 1) * 2
      by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    linarith [mul_le_mul_of_nonneg_left h2 zero_le_two]
  have hodd {m : ℕ} (hm : 1 ≤ m) : 2 * (α₂ * τ) * ((2 * m).factorial : ℝ) *
      (α₁ * τ / (2 * Real.pi)) ^ (2 * m) ≤ ‖vfBchDynkinHomog (2 * m + 1) F₁ F₂ 0‖ := by
    rw [erratum5_vf_scaled (by omega), norm_smul, show ‖eVec (n := 2) 1‖ = 1 by simp, mul_one,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos (mul_pos hα₁ hτ) (2 * m)),
      abs_of_pos (mul_pos hα₂ hτ)]
    exact (le_of_eq (by rw [div_pow]; ring)).trans (mul_le_mul_of_nonneg_left (hzeta_lb hm)
      (mul_nonneg (pow_pos (mul_pos hα₁ hτ) (2 * m)).le (mul_pos hα₂ hτ).le))
  have hnobdd : ¬ BddAbove (Set.range fun M : ℕ ↦
      ‖bchSwitchedVF M ![α₁, α₂] τ ![erratum5F1, erratum5F2] 0‖) := by
    rintro ⟨B, hB⟩; let r := α₁ * τ / (2 * Real.pi); have hr : 0 < r := by positivity
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 / r); let a (n : ℕ) := (n.factorial : ℝ) * r ^ n
    have hstep (j : ℕ) : (2 : ℝ) ^ j * a N₀ ≤ a (N₀ + j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hm := mul_le_mul ((div_le_iff₀ hr).mp (hN₀.trans (Nat.cast_le.mpr
          (by omega : N₀ ≤ N₀ + j + 1)))) ih (by positivity) (by positivity)
        rw [← mul_assoc, ← pow_succ'] at hm; refine hm.trans_eq ?_
        dsimp [a]; rw [← add_assoc, Nat.factorial_succ, pow_succ]; push_cast; ring
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge ((2 * max B 0 + 1) / (2 * (α₂ * τ) * a N₀))
    let m := max 1 (N₀ + M₀)
    have h1 : (M₀ : ℝ) * (2 * (α₂ * τ) * a N₀) ≤ (2 * (α₂ * τ)) * a (2 * m) := by
      rw [mul_left_comm, show 2 * m = N₀ + (2 * m - N₀) by omega]
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right ?_ (by positivity)).trans
        (hstep _)) (by positivity)
      exact_mod_cast (by omega : M₀ ≤ 2 * m - N₀).trans Nat.lt_two_pow_self.le
    have h2 := hodd (le_max_left 1 (N₀ + M₀)); rw [mul_assoc (2 * (α₂ * τ))] at h2
    have hM' := (div_le_iff₀ (by positivity : 0 < 2 * (α₂ * τ) * a N₀)).mp hM₀
    dsimp only [a, r] at hM' h1
    have htri : ‖vfBchDynkinHomog (2 * m + 1) F₁ F₂ 0‖ ≤ 2 * max B 0 := by
      have hd : vfBchDynkinHomog (2 * m + 1) F₁ F₂ 0 =
          bchSwitchedVF (2 * m + 1) ![α₁, α₂] τ ![erratum5F1, erratum5F2] 0 -
            bchSwitchedVF (2 * m) ![α₁, α₂] τ ![erratum5F1, erratum5F2] 0 :=
        (bchSwitchedVF_diff_succ (2 * m) ![α₁, α₂] τ ![erratum5F1, erratum5F2] 0).symm
      rw [hd]
      exact (norm_sub_le _ _).trans <| by
        linarith [hB ⟨2 * m + 1, rfl⟩, hB ⟨2 * m, rfl⟩, le_max_left B 0]
    linarith [hM'.trans (h1.trans h2), htri]
  exact ⟨heven, hodd, hnobdd, fun ⟨l, hl⟩ ↦ hnobdd hl.norm.bddAbove_range⟩

end Erratum5

/-! ### 6. Erratum 7: Theorem 2 (`\label{thm2}`, `L342-358`) Without Forward Invariance of `D` -/

section Erratum7
/-- Constant `C = 10 (1 + exp(-10))` balancing the double-well equilibria at `(10, ±2)`. -/
def erratum7C : ℝ := 10 * (1 + Real.exp (-10))
theorem erratum7C_def : erratum7C = 10 * (1 + Real.exp (-10)) := by rfl
/-- Analytic drift `f₀(x)` on `ℝ²` for the nonconvex contraction counterexample. -/
def erratum7F0 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-2 * (x 0 - 10),
    -2 * x 1 + erratum7C * (1 + Real.exp (-x 0))⁻¹ * (x 1 / (1 + x 1 ^ 2))]
theorem erratum7F0_def : erratum7F0 = fun x : EuclideanSpace ℝ (Fin 2) ↦
    WithLp.toLp 2 ![-2 * (x 0 - 10),
      -2 * x 1 + erratum7C * (1 + Real.exp (-x 0))⁻¹ * (x 1 / (1 + x 1 ^ 2))] := by rfl
/-- Zero control vector field `g₁ ≡ 0` for the nonconvex counterexample. -/
def erratum7G : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := ![fun _ ↦ 0]
theorem erratum7G_def :
    erratum7G = ![fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2))] := by rfl
/-- Singleton admissible control set `U = {0}` for the nonconvex counterexample. -/
def erratum7U : Set (Fin 1 → ℝ) := {0}
theorem erratum7U_def : erratum7U = ({0} : Set (Fin 1 → ℝ)) := by rfl
/-- C-shaped domain `D₀ = ([-10,11]×[3/2,3]) ∪ ([-10,-8]×[-3,3]) ∪ ([-10,11]×[-3,-3/2])`. -/
def erratum7D0 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (-10) 11 ∧ x 1 ∈ Icc (3 / 2) 3} ∪
  {x | x 0 ∈ Icc (-10) (-8) ∧ x 1 ∈ Icc (-3) 3} ∪
  {x | x 0 ∈ Icc (-10) 11 ∧ x 1 ∈ Icc (-3) (-(3 / 2))}
theorem erratum7D0_def : erratum7D0 =
    ({x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-10) 11 ∧ x 1 ∈ Icc (3 / 2) 3} ∪
     {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-10) (-8) ∧ x 1 ∈ Icc (-3) 3} ∪
     {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-10) 11 ∧ x 1 ∈ Icc (-3) (-(3 / 2))}) := by rfl
/-- Open connected C-shaped domain `D ⊇ D₀` on which `erratum7F0` is contractive without `D`
being forward invariant (`arXiv:2603.20935v3`, Theorem 2 `\label{thm2}`, `L342-358`). -/
def erratum7OpenD : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Ioo (-11) 12 ∧ x 1 ∈ Ioo (5 / 4) 4} ∪
  {x | x 0 ∈ Ioo (-11) (-7) ∧ x 1 ∈ Ioo (-4) 4} ∪
  {x | x 0 ∈ Ioo (-11) 12 ∧ x 1 ∈ Ioo (-4) (-(5 / 4))}
theorem erratum7OpenD_def : erratum7OpenD =
    ({x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ioo (-11) 12 ∧ x 1 ∈ Ioo (5 / 4) 4} ∪
     {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ioo (-11) (-7) ∧ x 1 ∈ Ioo (-4) 4} ∪
     {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ioo (-11) 12 ∧ x 1 ∈ Ioo (-4) (-(5 / 4))}) := by rfl
private def boxSet (a b c d : ℝ) : Set E2 := {x | x 0 ∈ Icc a b ∧ x 1 ∈ Icc c d}
private def openBoxSet (a b c d : ℝ) : Set E2 := {x | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d}
private def euclid2Homeo : E2 ≃ₜ ℝ × ℝ :=
  (euclideanTwoEquivComplex.trans Complex.equivRealProdCLM).toHomeomorph
private lemma boxSet_eq (a b c d : ℝ) : boxSet a b c d = euclid2Homeo ⁻¹' (Icc a b ×ˢ Icc c d) :=
  by ext x; simp [boxSet, euclid2Homeo]; tauto
private lemma openBoxSet_eq (a b c d : ℝ) :
    openBoxSet a b c d = euclid2Homeo ⁻¹' (Ioo a b ×ˢ Ioo c d) := by
  ext x; simp [openBoxSet, euclid2Homeo]
theorem erratum7OpenD_isOpen : IsOpen erratum7OpenD :=
  have ho a b c d : IsOpen (openBoxSet a b c d) := (openBoxSet_eq a b c d).symm ▸
    (isOpen_Ioo.prod isOpen_Ioo).preimage euclid2Homeo.continuous
  ((ho _ _ _ _).union (ho _ _ _ _)).union (ho _ _ _ _)
theorem erratum7OpenD_isConnected : IsConnected erratum7OpenD := by
  let p : E2 := WithLp.toLp 2 ![-9, 2]; let q : E2 := WithLp.toLp 2 ![-9, -2]
  have bc {a b c d : ℝ} : IsPreconnected (openBoxSet a b c d) :=
    (openBoxSet_eq a b c d).symm ▸ euclid2Homeo.isPreconnected_preimage.mpr
      (isPreconnected_Ioo.prod isPreconnected_Ioo)
  have hp : p ∈ openBoxSet (-11) 12 (5 / 4) 4 ∩ openBoxSet (-11) (-7) (-4) 4 := by
    simp [openBoxSet, p]; norm_num
  have hq : q ∈ openBoxSet (-11) (-7) (-4) 4 ∩ openBoxSet (-11) 12 (-4) (-(5 / 4)) := by
    simp [openBoxSet, q]; norm_num
  exact ⟨⟨p, Or.inl (Or.inl hp.1)⟩, ((bc.union' ⟨p, hp⟩ bc).union' ⟨q, Or.inr hq.1, hq.2⟩ bc)⟩
theorem erratum7D0_subset_erratum7OpenD : erratum7D0 ⊆ erratum7OpenD := fun _ hx ↦ by
  rcases hx with (⟨h0, h1⟩ | ⟨h0, h1⟩) | ⟨h0, h1⟩
  · exact Or.inl (Or.inl ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩,
      ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩)
  · exact Or.inl (Or.inr ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩,
      ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩)
  · exact Or.inr ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩,
      ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩
theorem erratum7D0_isCompact : IsCompact erratum7D0 :=
  have hk a b c d : IsCompact (boxSet a b c d) := (boxSet_eq a b c d).symm ▸
    euclid2Homeo.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)
  ((hk _ _ _ _).union (hk _ _ _ _)).union (hk _ _ _ _)
theorem erratum7D0_isClosed : IsClosed erratum7D0 := erratum7D0_isCompact.isClosed
theorem erratum7D0_isConnected : IsConnected erratum7D0 := by
  let p : E2 := WithLp.toLp 2 ![-9, 2]; let q : E2 := WithLp.toLp 2 ![-9, -2]
  have bc {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) : IsPreconnected (boxSet a b c d) :=
    (boxSet_eq a b c d).symm ▸ euclid2Homeo.isPreconnected_preimage.mpr
      ((isConnected_Icc h1).prod (isConnected_Icc h2)).isPreconnected
  have hp : p ∈ boxSet (-10) 11 (3 / 2) 3 ∩ boxSet (-10) (-8) (-3) 3 := by
    simp [boxSet, p]; norm_num
  have hq : q ∈ boxSet (-10) (-8) (-3) 3 ∩ boxSet (-10) 11 (-3) (-(3 / 2)) := by
    simp [boxSet, q]; norm_num
  exact ⟨⟨p, Or.inl (Or.inl hp.1)⟩, ((bc (by norm_num) (by norm_num)).union' ⟨p, hp⟩
    (bc (by norm_num) (by norm_num))).union' ⟨q, Or.inr hq.1, hq.2⟩
    (bc (by norm_num) (by norm_num))⟩
theorem erratum7D0_regular_closed :
    closure (interior erratum7D0) = erratum7D0 ∧ (interior erratum7D0).Nonempty := by
  have hs {a b c d : ℝ} (h1 : a < b) (h2 : c < d) (h : boxSet a b c d ⊆ erratum7D0) :
      boxSet a b c d ⊆ closure (interior erratum7D0) :=
    (show closure (interior (boxSet a b c d)) = boxSet a b c d by
      rw [boxSet_eq, ← euclid2Homeo.preimage_interior, ← euclid2Homeo.preimage_closure,
        interior_prod_eq, closure_prod_eq, interior_Icc, interior_Icc, closure_Ioo h1.ne,
        closure_Ioo h2.ne]) ▸ closure_mono (interior_mono h)
  have hsub : boxSet (-10) (-8) (-3) 3 ⊆ erratum7D0 := subset_union_right.trans subset_union_left
  refine ⟨le_antisymm (closure_minimal interior_subset erratum7D0_isClosed) (Set.union_subset
    (Set.union_subset (hs (by norm_num) (by norm_num) (subset_union_left.trans subset_union_left))
      (hs (by norm_num) (by norm_num) hsub)) (hs (by norm_num) (by norm_num) subset_union_right)),
    ⟨WithLp.toLp 2 ![-9, 2], interior_mono hsub ?_⟩⟩
  rw [boxSet_eq, ← euclid2Homeo.preimage_interior, interior_prod_eq, interior_Icc, interior_Icc]
  simp [euclid2Homeo]; norm_num
theorem erratum7D0_not_convex : ¬ Convex ℝ erratum7D0 := fun hconv ↦ by
  rcases hconv (Or.inl (Or.inl (by simp; norm_num)) : (WithLp.toLp 2 ![10, 2] : E2) ∈
    erratum7D0) (Or.inr (by simp; norm_num) : (WithLp.toLp 2 ![10, -2] : E2) ∈ erratum7D0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) with
    (⟨_, h⟩ | ⟨h, _⟩) | ⟨_, h⟩ <;> simp at h <;> linarith
private lemma erratum7F0_eq_sum : erratum7F0 = fun y : E2 ↦
    (-2 * (pj (0 : Fin 2) y - 10)) • eVec (n := 2) 0 + (-2 * pj (1 : Fin 2) y +
      erratum7C * (1 + Real.exp (-pj (0 : Fin 2) y))⁻¹ *
        (pj (1 : Fin 2) y / (1 + pj (1 : Fin 2) y ^ 2))) • eVec (n := 2) 1 :=
  by ext y i; fin_cases i <;> simp [erratum7F0]
theorem erratum7F0_analyticOnNhd : AnalyticOnNhd ℝ erratum7F0 univ := fun x _ ↦ by
  have hp0 := (pj (0 : Fin 2)).analyticAt x; have hp1 := (pj (1 : Fin 2)).analyticAt x
  rw [erratum7F0_eq_sum]
  exact ((analyticAt_const.fun_mul (hp0.fun_sub analyticAt_const)).fun_smul
    analyticAt_const).fun_add (((analyticAt_const.fun_mul hp1).fun_add ((analyticAt_const.fun_mul
      ((analyticAt_const.fun_add hp0.fun_neg.rexp).inv (ne_of_gt (by dsimp; positivity)))).fun_mul
        (hp1.fun_div (analyticAt_const.fun_add (hp1.fun_pow 2))
          (ne_of_gt (by dsimp; positivity))))).fun_smul analyticAt_const)
private lemma erratum7_lmi_on_openD :
    IsLyapunovLMI (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 erratum7OpenD erratum7F0 := by
  rw [isLyapunovLMI_iff]; refine ⟨Matrix.PosDef.one, zero_lt_one, fun x hx ↦ ?_⟩
  set s := (1 + Real.exp (-x 0))⁻¹; set ds := Real.exp (-x 0) * s ^ 2
  set p := x 1 / (1 + x 1 ^ 2); set dp := (1 - x 1 ^ 2) / (1 + x 1 ^ 2) ^ 2
  have hQp : 0 < 1 + x 1 ^ 2 := by positivity
  let p0 := pj (0 : Fin 2); let p1 := pj (1 : Fin 2)
  have hf_d : HasFDerivAt erratum7F0 (((-2 : ℝ) • p0).smulRight (eVec (n := 2) 0) +
      ((erratum7C * ds * p) • p0 + (-2 + erratum7C * s * dp) • p1).smulRight
        (eVec (n := 2) 1)) x := by
    have hs_d : HasFDerivAt (fun y : E2 ↦ (1 + Real.exp (-p0 y))⁻¹) (ds • p0) x := by
      simpa [Function.comp_def] using ((((hasDerivAt_const (x 0) (1 : ℝ)).fun_add
        (hasDerivAt_neg (x 0)).exp).inv (by positivity)).congr_deriv (by
          dsimp [ds, s]; simp; field_simp)).comp_hasFDerivAt x p0.hasFDerivAt
    have hp_d : HasFDerivAt (fun y : E2 ↦ p1 y / (1 + p1 y ^ 2)) (dp • p1) x := by
      simpa [Function.comp_def] using (((hasDerivAt_id (x 1)).div ((hasDerivAt_const _
        (1 : ℝ)).fun_add ((hasDerivAt_id _).fun_pow 2)) hQp.ne').congr_deriv (by
          dsimp [dp]; simp; ring)).comp_hasFDerivAt x p1.hasFDerivAt
    rw [erratum7F0_eq_sum]
    exact ((((p0.hasFDerivAt.fun_sub (hasFDerivAt_const 10 x)).const_mul (-2 : ℝ)).smul_const
      (eVec (n := 2) 0)).fun_add (((p1.hasFDerivAt.const_mul (-2 : ℝ)).fun_add
      ((hs_d.const_mul erratum7C).fun_mul hp_d)).smul_const (eVec (n := 2) 1))).congr_fderiv
      (by ext v i; dsimp [s, p]; fin_cases i <;> [simp [p0, p1]; (simp [p0, p1]; ring)])
  rw [le_neg_iff_add_nonpos_right, Matrix.le_iff, zero_sub]
  let J10 := erratum7C * ds * p; let B := 3 - 2 * erratum7C * s * dp
  suffices hPSD : (Matrix.of ![![3, -J10], ![-J10, B]]).PosSemidef by
    convert hPSD using 1; ext i j; simp only [Matrix.neg_apply, Matrix.add_apply, one_mul,
      mul_one, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, jacobianMatrix_apply,
      hf_d.fderiv]
    fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single, J10, B, p0, p1] <;> ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> rfl, fun v ↦ ?_⟩
  rw [show star v ⬝ᵥ (Matrix.of ![![3, -J10], ![-J10, B]]) *ᵥ v = 3 * v 0 ^ 2 - 2 * J10 * v 0 *
      v 1 + B * v 1 ^ 2 by simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
  have hds_eq : ds = s * (1 - s) := by dsimp [ds, s]; field_simp; ring
  have hp2 : p ^ 2 ≤ 1 / 4 := by
    dsimp [p]; rw [div_pow, div_le_iff₀ (pow_pos hQp 2)]; nlinarith only [sq_nonneg (1 - x 1 ^ 2)]
  have hC_pos : 0 < erratum7C := by dsimp [erratum7C]; positivity
  have hC_lt : erratum7C < 11 := by
    have := Real.add_one_le_exp (10 : ℝ); dsimp [erratum7C]; rw [Real.exp_neg]
    linarith [inv_anti₀ (by norm_num) (by linarith : (11 : ℝ) ≤ Real.exp 10)]
  have hJ2 {u : ℝ} (hu : 0 ≤ u) (hdu : ds ≤ u) : J10 ^ 2 ≤ 121 / 4 * u ^ 2 := by
    have h1 : (erratum7C * ds) ^ 2 ≤ (11 * u) ^ 2 := sq_le_sq'
      (by nlinarith only [hC_pos, hu, show (0 : ℝ) ≤ ds by positivity])
      (by nlinarith only [hC_pos, hC_lt, hdu, show (0 : ℝ) ≤ ds by positivity])
    nlinarith only [mul_le_mul h1 hp2 (sq_nonneg p) (by positivity),
      show J10 ^ 2 = (erratum7C * ds) ^ 2 * p ^ 2 by dsimp [J10]; ring]
  have harm (h : 1 ≤ x 1 ^ 2) : J10 ^ 2 ≤ 3 * B := by
    have : 2 * erratum7C * s * dp ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    linarith only [hJ2 (u := 1 / 4) (by norm_num) (by nlinarith only [sq_nonneg (s - 1 / 2),
      hds_eq]), show (3 : ℝ) ≤ B by dsimp [B]; linarith]
  have hdisc : J10 ^ 2 ≤ 3 * B := by
    rcases hx with (⟨_, hx1⟩ | ⟨hx0, _⟩) | ⟨_, hx1⟩
    · exact harm (by nlinarith only [hx1.1])
    · have hs_ub : s ≤ 1 / 10 := by
        have h72 : (9 / 2 : ℝ) ≤ Real.exp (7 / 2) := by
          linarith [Real.add_one_le_exp (7 / 2 : ℝ)]
        have h7 : (20 : ℝ) ≤ Real.exp 7 := by
          rw [show (7 : ℝ) = 7 / 2 + 7 / 2 by norm_num, Real.exp_add]; nlinarith
        have := h7.trans (Real.exp_le_exp.mpr (by linarith [hx0.2] : 7 ≤ -x 0))
        rw [one_div]; exact inv_anti₀ (by norm_num) (by dsimp [s]; linarith)
      have hdp : dp ≤ 1 := div_le_one_of_le₀ (by nlinarith only [sq_nonneg (x 1)]) (by positivity)
      have := mul_le_mul_of_nonneg_left hdp (show 0 ≤ 2 * erratum7C * s by positivity)
      have hB : 4 / 5 ≤ B := by
        dsimp [B]; nlinarith only [this, hC_pos, hC_lt, hs_ub, show 0 < s by positivity]
      linarith only [hJ2 (u := 1 / 10) (by norm_num) ((by nlinarith only [sq_nonneg s,
        hds_eq] : ds ≤ s).trans hs_ub), hB]
    · exact harm (by nlinarith only [hx1.2])
  linarith only [add_nonneg (sq_nonneg (3 * v 0 - J10 * v 1))
    (mul_nonneg (sub_nonneg.mpr hdisc) (sq_nonneg (v 1)))]
private lemma erratum7_lmi_on_D0 :
    IsLyapunovLMI (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 erratum7D0 erratum7F0 := by
  obtain ⟨hM, hβ, hmat⟩ := (isLyapunovLMI_iff _ _ _ _).mp erratum7_lmi_on_openD
  exact (isLyapunovLMI_iff _ _ _ _).mpr
    ⟨hM, hβ, fun x hx ↦ hmat x (erratum7D0_subset_erratum7OpenD hx)⟩
private lemma erratum7_periodic_pair :
    let xPlusVal : E2 := WithLp.toLp 2 ![10, 2]; let xMinusVal : E2 := WithLp.toLp 2 ![10, -2]
    let xPlus : ℝ → E2 := fun _ ↦ xPlusVal; let xMinus : ℝ → E2 := fun _ ↦ xMinusVal
    let uStar : ℝ → Fin 1 → ℝ := fun _ ↦ 0
    xPlusVal ∈ erratum7D0 ∧ xMinusVal ∈ erratum7D0 ∧
    IsCaratheodoryControlSolution erratum7D0 erratum7U erratum7F0 erratum7G uStar xPlus ∧
    IsCaratheodoryControlSolution erratum7D0 erratum7U erratum7F0 erratum7G uStar xMinus ∧
    (∀ t : ℝ, ‖xPlus t - xMinus t‖ = 4) ∧ ¬ ∃ xStar : ℝ → E2, ∀ y : ℝ → E2,
      IsCaratheodoryControlSolution erratum7D0 erratum7U erratum7F0 erratum7G uStar y →
      Function.Periodic y 1 → ∀ t ≥ 0, y t = xStar t := by
  intro xPlusVal xMinusVal xPlus xMinus uStar
  have hsol v (hv : v ∈ erratum7D0)
      (h0 : ODE.controlAffineField erratum7F0 erratum7G 0 v = 0) :
      IsCaratheodoryControlSolution erratum7D0 erratum7U erratum7F0 erratum7G uStar fun _ ↦ v :=
    (isCaratheodoryControlSolution_iff _ _ _ _ _ _).mpr ⟨fun _ _ ↦ hv, Eventually.of_forall
      fun _ ↦ rfl, fun _ _ ↦ contDiffOn_const.absolutelyContinuousOnInterval,
      Eventually.of_forall fun t ↦ h0 ▸ hasDerivAt_const t v⟩
  have heq y (hy : y = 2 ∨ y = -2) :
      ODE.controlAffineField erratum7F0 erratum7G 0 (WithLp.toLp 2 ![10, y]) = 0 := by
    have hexp : 1 + Real.exp (-10) ≠ 0 := by positivity
    ext i; fin_cases i <;> [simp [ODE.controlAffineField_apply, erratum7F0];
      (rcases hy with rfl | rfl <;>
        (simp [ODE.controlAffineField_apply, erratum7F0, erratum7C]; field_simp [hexp]; ring))]
  have hp_mem : xPlusVal ∈ erratum7D0 := Or.inl (Or.inl (by simp [xPlusVal]; norm_num))
  have hm_mem : xMinusVal ∈ erratum7D0 := Or.inr (by simp [xMinusVal]; norm_num)
  have hp_sol := hsol xPlusVal hp_mem (heq 2 (Or.inl rfl))
  have hm_sol := hsol xMinusVal hm_mem (heq (-2) (Or.inr rfl))
  have hdist (t : ℝ) : ‖xPlus t - xMinus t‖ = 4 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [xPlus, xMinus, xPlusVal, xMinusVal]; norm_num
  refine ⟨hp_mem, hm_mem, hp_sol, hm_sol, hdist, fun ⟨xStar, hxStar⟩ ↦ ?_⟩
  linarith [hdist 0, show ‖xPlus 0 - xMinus 0‖ = 0 by
    rw [hxStar xPlus hp_sol (fun _ ↦ rfl) 0 le_rfl,
      hxStar xMinus hm_sol (fun _ ↦ rfl) 0 le_rfl, sub_self, norm_zero]]

open scoped Matrix.Norms.L2Operator in
/-- **Erratum 7a (`arXiv:2603.20935v3`, Theorem 2 `\label{thm2}`, `L342-358`, without forward
invariance of `D`)**: On the open connected C-shaped domain `erratum7OpenD ⊇ erratum7D0`,
`erratum7F0` is smooth and satisfies `IsFinslerLyapunov` (`V(x, δx) = ‖δx‖²`, `b₁ = b₂ = 1`,
`p = 2`) and `IsFinslerLyapunovControlDecay` (`θ = id`) on `erratum7OpenD`, while `erratum7D0` is
compact, closed, connected, regular-closed, and nonconvex; yet `(10, 2)` and `(10, -2)` are two
distinct `1`-periodic Carathéodory solutions in `erratum7D0` at distance `4`, refuting printed
Theorem 2 when forward invariance of `D` is omitted. -/
theorem erratum7_thm2_finsler_counterexample :
    IsOpen erratum7OpenD ∧ IsConnected erratum7OpenD ∧ erratum7D0 ⊆ erratum7OpenD ∧
      IsCompact erratum7D0 ∧ IsClosed erratum7D0 ∧ IsConnected erratum7D0 ∧
      closure (interior erratum7D0) = erratum7D0 ∧ ¬ Convex ℝ erratum7D0 ∧
      ContDiffOn ℝ 2 erratum7F0 erratum7OpenD ∧
      ContDiffOn ℝ 1 (quadFinslerLyapunov (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (erratum7OpenD ×ˢ univ) ∧
      IsFinslerLyapunov erratum7OpenD (quadFinslerLyapunov (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 2 ∧
      IsFinslerLyapunovControlDecay erratum7OpenD
        (quadFinslerLyapunov (1 : Matrix (Fin 2) (Fin 2) ℝ)) erratum7F0 erratum7G
        (fun _ ↦ 0) (fun r ↦ r) ∧
      IsCaratheodoryControlSolution erratum7D0 erratum7U erratum7F0 erratum7G
        (fun _ ↦ 0) (fun _ ↦ WithLp.toLp 2 ![10, 2]) ∧
      IsCaratheodoryControlSolution erratum7D0 erratum7U erratum7F0 erratum7G
        (fun _ ↦ 0) (fun _ ↦ WithLp.toLp 2 ![10, -2]) ∧
      (∀ _t : ℝ, ‖(WithLp.toLp 2 ![10, 2] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![10, -2]‖ = 4) ∧
      ¬ ∃ xStar : ℝ → EuclideanSpace ℝ (Fin 2),
        ∀ y, IsCaratheodoryControlSolution erratum7D0 erratum7U erratum7F0 erratum7G (fun _ ↦ 0) y →
          Function.Periodic y 1 → ∀ t ≥ 0, y t = xStar t := by
  have hnorm1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal_pos fun _ ↦ zero_le_one,
      Finset.sup'_const]
  have hfl : IsFinslerLyapunov erratum7OpenD
      (quadFinslerLyapunov (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 2 := by
    simpa only [Matrix.minEig_one, hnorm1] using
      quadFinslerLyapunov_isFinslerLyapunov (by norm_num) Matrix.PosDef.one erratum7OpenD
  have hdec : IsFinslerLyapunovControlDecay erratum7OpenD
      (quadFinslerLyapunov (1 : Matrix (Fin 2) (Fin 2) ℝ)) erratum7F0 erratum7G
      (fun _ ↦ 0) (fun r ↦ r) := by
    simpa only [hnorm1, div_one, one_mul] using
      quadFinslerLyapunov_controlDecay_of_const_lmi (n := 2) (m := 1) (by norm_num)
        (c := fun _ ↦ 0) (fun j _ ↦ by fin_cases j; rfl) erratum7_lmi_on_openD (fun _ ↦ 0)
  obtain ⟨_, _, hp_sol, hm_sol, hdist, hnot⟩ := erratum7_periodic_pair
  exact ⟨erratum7OpenD_isOpen, erratum7OpenD_isConnected, erratum7D0_subset_erratum7OpenD,
    erratum7D0_isCompact, erratum7D0_isClosed, erratum7D0_isConnected, erratum7D0_regular_closed.1,
    erratum7D0_not_convex, ((erratum7F0_analyticOnNhd.mono (subset_univ _)).contDiffOn
      erratum7OpenD_isOpen.uniqueDiffOn).of_le le_top,
    ((quadFinslerLyapunov_contDiff _).contDiffOn).of_le (by simp),
    hfl, hdec, hp_sol, hm_sol, hdist, hnot⟩

/-- **Erratum 7b (Remark 3 `\label{rem3}`, `\eqref{Lyapunov_LMI}`, `\eqref{LMI_f0}`, `L426-436` +
Theorem 2 `\label{thm2}`, `L342-358`, quadratic LMI specialization without convexity of `D₀`)**:
On the compact, connected, regular-closed, nonconvex C-shaped domain `erratum7D0` with analytic
`erratum7F0` satisfying `IsLyapunovLMI 1 1 erratum7D0 erratum7F0` and
`IsLyapunovLMI 1 1 erratum7D0 (ODE.controlAffineField erratum7F0 erratum7G w)` for all `w`, the
two constant curves `x₊ ≡ (10, 2)` and `x₋ ≡ (10, -2)` are distinct `1`-periodic Carathéodory
solutions in `erratum7D0` for `u* ≡ 0` staying at constant separation `‖x₊ t - x₋ t‖ = 4`,
refuting uniqueness and attraction of a `1`-periodic solution. -/
theorem erratum7_rem3_nonconvex_counterexample :
    let xPlusVal : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 2]
    let xMinusVal : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, -2]
    let xPlus : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ xPlusVal
    let xMinus : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ xMinusVal
    let uStar : ℝ → Fin 1 → ℝ := fun _ ↦ 0
    IsCompact erratum7D0 ∧ IsConnected erratum7D0 ∧
      closure (interior erratum7D0) = erratum7D0 ∧ ¬ Convex ℝ erratum7D0 ∧
      AnalyticOnNhd ℝ erratum7F0 univ ∧
      IsLyapunovLMI (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 erratum7D0 erratum7F0 ∧
      (∀ w : Fin 1 → ℝ, IsLyapunovLMI (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 erratum7D0
        (ODE.controlAffineField erratum7F0 erratum7G w)) ∧
      xPlusVal ∈ erratum7D0 ∧ xMinusVal ∈ erratum7D0 ∧
      IsCaratheodoryControlSolution erratum7D0 erratum7U erratum7F0 erratum7G uStar xPlus ∧
      IsCaratheodoryControlSolution erratum7D0 erratum7U erratum7F0 erratum7G uStar xMinus ∧
      Function.Periodic xPlus 1 ∧ Function.Periodic xMinus 1 ∧
      (∀ t : ℝ, ‖xPlus t - xMinus t‖ = 4) ∧
      ¬ ∃ xStar : ℝ → EuclideanSpace ℝ (Fin 2),
        ∀ y : ℝ → EuclideanSpace ℝ (Fin 2),
          IsCaratheodoryControlSolution erratum7D0 erratum7U erratum7F0 erratum7G uStar y →
          Function.Periodic y 1 → ∀ t ≥ 0, y t = xStar t := by
  obtain ⟨hp_mem, hm_mem, hp_sol, hm_sol, hdist, hnot⟩ := erratum7_periodic_pair
  exact ⟨erratum7D0_isCompact, erratum7D0_isConnected, erratum7D0_regular_closed.1,
    erratum7D0_not_convex, erratum7F0_analyticOnNhd, erratum7_lmi_on_D0,
    fun w ↦ (rem3_isLyapunovLMI_controlAffineField_of_const (g := erratum7G)
      (c := fun _ ↦ 0) (fun j _ ↦ by fin_cases j; rfl) w).mpr erratum7_lmi_on_D0,
    hp_mem, hm_mem, hp_sol, hm_sol, fun _ ↦ rfl, fun _ ↦ rfl, hdist, hnot⟩

end Erratum7

/-! ### 7. Erratum 8: Failure of LMI and Contraction on Section 4.2 Box `D₀` (`L663`) -/

section Erratum8

private lemma erratum8_rate_ge {A E T lo : ℝ} (k : ℕ) (r : ℝ) (hlo : 0 < lo) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (harg : E / ((8314 / 1000 : ℝ) * T) ≤ k + r)
    (hnum : lo * ((271829 / 100000 : ℝ) ^ k * ((∑ m ∈ Finset.range 7, r ^ m / m.factorial) +
      r ^ 7 * 8 / ((Nat.factorial 7 : ℝ) * 7))) ≤ A) :
    lo ≤ A * Real.exp (-E / ((8314 / 1000 : ℝ) * T)) := by
  have hexp : Real.exp (E / ((8314 / 1000 : ℝ) * T)) ≤ A / lo := by
    have h1 := Real.exp_le_exp.mpr harg
    have h2 : Real.exp ((k : ℝ) + r) = (Real.exp 1) ^ k * Real.exp r := by
      rw [Real.exp_add, ← Real.exp_nat_mul, mul_one]
    have hexp1 : Real.exp 1 ≤ (271829 / 100000 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hk := pow_le_pow_left₀ (Real.exp_nonneg 1) hexp1 k
    have hr := Real.exp_bound' hr0 hr1 (n := 7) (by norm_num)
    exact (h1.trans (h2 ▸ mul_le_mul hk hr (Real.exp_nonneg r) (by positivity))).trans
      ((le_div_iff₀ hlo).mpr (by linarith))
  rw [show -E / ((8314 / 1000 : ℝ) * T) = -(E / ((8314 / 1000 : ℝ) * T)) by ring, Real.exp_neg,
    ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  have := mul_le_mul_of_nonneg_left hexp hlo.le
  rwa [mul_div_cancel₀ _ hlo.ne'] at this

private lemma not_hurwitz_of_det_pos_fin_three {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : 0 < M.det) :
    ¬ (∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → z.re < 0) := by
  intro hH
  have hdeg : 0 < M.charpoly.degree := by rw [Matrix.charpoly_degree_eq_dim]; norm_num
  have htop := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg
    (M.charpoly_monic ▸ zero_le_one)
  obtain ⟨R, hRval, hR0⟩ := ((tendsto_atTop.mp htop 0).and (eventually_gt_atTop (0 : ℝ))).exists
  have h0 : M.charpoly.eval 0 < 0 := by
    rw [Matrix.eval_charpoly, map_zero, zero_sub, Matrix.det_neg, Fintype.card_fin]; linarith
  obtain ⟨r, hr, hr_root⟩ :=
    intermediate_value_Icc hR0.le M.charpoly.continuous.continuousOn ⟨h0.le, hRval⟩
  have hr_pos : 0 < r :=
    lt_of_le_of_ne hr.1 fun h ↦ by rw [← h] at hr_root; linarith
  have haeval : Polynomial.aeval (r : ℂ) M.charpoly = 0 := by
    rw [show (r : ℂ) = algebraMap ℝ ℂ r from rfl,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
      show M.charpoly.eval r = 0 from hr_root, map_zero]
  have hre := hH (r : ℂ) haeval
  simp only [Complex.ofReal_re] at hre; linarith

/-- **Erratum 8a (Printed `cstr3MPaper`, `Q` at `L655-660`, `β = 0.1` LMI failure on `cstr3PaperD0`,
`L663` of `BCHD_periodic_preprint_revised.tex`, `arXiv:2603.20935v3`)**:
For every equilibrium candidate `xBar ∈ cstr3CertifiedBox`, `q = (0.3683, 0.6189, 360)` lies in
`cstr3PaperD0 xBar ∩ cstr3Domain`, makes entry `(0, 0)` of `Q J(q) + J(q)ᵀ Q + 0.1 I` strictly
positive, and refutes `IsLyapunovLMI cstr3MPaper (1 / 10) (cstr3PaperD0 xBar) cstr3Drift`. -/
theorem erratum8_lmi_counterexample :
    ∀ xBar ∈ cstr3CertifiedBox,
      let q : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3683 / 10000, 6189 / 10000, 360]
      q ∈ cstr3PaperD0 xBar ∧ q ∈ cstr3Domain ∧
        0 < (cstr3MPaper * jacobianMatrix cstr3Drift q +
          (jacobianMatrix cstr3Drift q)ᵀ * cstr3MPaper + (1 / 10 : ℝ) • 1) 0 0 ∧
        ¬ IsLyapunovLMI cstr3MPaper (1 / 10) (cstr3PaperD0 xBar) cstr3Drift := by
  intro xBar hxBar q
  obtain ⟨hb0, hb1, hb2⟩ := mem_cstr3CertifiedBox_iff.mp hxBar
  have hq0 : q 0 = 3683 / 10000 := rfl; have hq1 : q 1 = 6189 / 10000 := rfl
  have hq2 : q 2 = 360 := rfl
  have hqBox : q ∈ cstr3PaperD0 xBar := by
    refine mem_cstr3PaperD0_iff.mpr ⟨abs_sub_le_iff.mpr ⟨?_, ?_⟩,
      abs_sub_le_iff.mpr ⟨?_, ?_⟩, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩ <;>
      linarith [hb0.1, hb0.2, hb1.1, hb1.2, hb2.1, hb2.2]
  have hqD : q ∈ cstr3Domain := by rw [mem_cstr3Domain_iff, hq2]; norm_num
  let r₁ := (72000000000 : ℝ) * Real.exp (-72750 / ((8314 / 1000 : ℝ) * q 2))
  have hr1 : (19 / 10 : ℝ) ≤ r₁ := by
    simpa [r₁, hq2] using erratum8_rate_ge 24 (3064 / 10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hid : (cstr3MPaper * jacobianMatrix cstr3Drift q +
      (jacobianMatrix cstr3Drift q)ᵀ * cstr3MPaper + (1 / 10 : ℝ) • 1) 0 0 =
      2 * (-321045 / 10000 + (-321045 / 10000 + 13812 / 10000 +
        (41283 / 10000 : ℝ) * (250 / 21)) * r₁) + 1 / 10 := by
    rw [cstr3Drift_jacobianMatrix hqD, cstr3MPaper_def]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three, ↓reduceIte, mul_one]
    dsimp only [Matrix.of_apply, Function.comp_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.vecHead,
      Matrix.vecTail, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, r₁]
    ring
  have hentry : 0 < (cstr3MPaper * jacobianMatrix cstr3Drift q +
      (jacobianMatrix cstr3Drift q)ᵀ * cstr3MPaper + (1 / 10 : ℝ) • 1) 0 0 := by
    rw [hid]; linarith only [hr1]
  refine ⟨hqBox, hqD, hentry, fun hlmi ↦ ?_⟩
  obtain ⟨-, -, hmat⟩ := (isLyapunovLMI_iff _ _ _ _).mp hlmi
  have hpsd : (-(cstr3MPaper * jacobianMatrix cstr3Drift q +
      (jacobianMatrix cstr3Drift q)ᵀ * cstr3MPaper + (1 / 10 : ℝ) • 1)).PosSemidef := by
    simpa [Matrix.le_iff, add_comm, add_left_comm, add_assoc] using
      le_neg_iff_add_nonpos_right.mp (hmat q hqBox)
  have h0 := hpsd.dotProduct_mulVec_nonneg (Pi.single 0 (1 : ℝ))
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
    mul_one] at hentry
  simp [star_trivial, dotProduct, Matrix.mulVec, Pi.single_apply] at h0; linarith

/-- **Erratum 8b (Failure of Hurwitz stability and `\eqref{LMI_f0}` on `cstr3PaperD0`,
Section 4.2 `L663` and Remark 3 `\eqref{LMI_f0}` `L435-437` of
`BCHD_periodic_preprint_revised.tex`, `arXiv:2603.20935v3`)**:
For every equilibrium candidate `xBar ∈ cstr3CertifiedBox`, `cstr3PaperD0 xBar` is closed and
convex inside `cstr3Domain` and contains `p = (0.47, 1, 500)`, yet
`0 < (jacobianMatrix cstr3Drift p).det`, so `jacobianMatrix cstr3Drift p` has a strictly positive
real eigenvalue (refuting Hurwitz stability) and no `(Q, β)` can satisfy
`IsLyapunovLMI Q β (cstr3PaperD0 xBar) cstr3Drift` on `cstr3PaperD0 xBar`. -/
theorem erratum8_lmi_f0_impossible :
    ∀ xBar ∈ cstr3CertifiedBox,
      let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![47 / 100, 1, 500]
      cstr3PaperD0 xBar ⊆ cstr3Domain ∧ IsClosed (cstr3PaperD0 xBar) ∧
        Convex ℝ (cstr3PaperD0 xBar) ∧ p ∈ cstr3PaperD0 xBar ∧ p ∈ cstr3Domain ∧
        0 < (jacobianMatrix cstr3Drift p).det ∧
        ¬ (∀ z : ℂ, Polynomial.aeval z (jacobianMatrix cstr3Drift p).charpoly = 0 → z.re < 0) ∧
        ¬ ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (β : ℝ),
          IsLyapunovLMI Q β (cstr3PaperD0 xBar) cstr3Drift := by
  intro xBar hxBar p
  have hxBarD : xBar ∈ cstr3Domain := cstr3CertifiedBox_subset_domain hxBar
  obtain ⟨hb0, hb1, hb2⟩ := mem_cstr3CertifiedBox_iff.mp hxBar
  have hp0 : p 0 = 47 / 100 := rfl; have hp1 : p 1 = 1 := rfl; have hp2 : p 2 = 500 := rfl
  have hpBox : p ∈ cstr3PaperD0 xBar := by
    refine mem_cstr3PaperD0_iff.mpr ⟨abs_sub_le_iff.mpr ⟨?_, ?_⟩,
      abs_sub_le_iff.mpr ⟨?_, ?_⟩, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩ <;>
      linarith [hb0.1, hb0.2, hb1.1, hb1.2, hb2.1, hb2.2]
  have hpD : p ∈ cstr3Domain := by rw [mem_cstr3Domain_iff, hp2]; norm_num
  let r₁ := (72000000000 : ℝ) * Real.exp (-72750 / ((8314 / 1000 : ℝ) * p 2))
  let r₂ := (10000000000 : ℝ) * Real.exp (-80000 / ((8314 / 1000 : ℝ) * p 2))
  have hr1 : (1800 : ℝ) ≤ r₁ := by
    simpa [r₁, hp2] using erratum8_rate_ge 17 (5007 / 10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hr2 : (43 : ℝ) ≤ r₂ := by
    simpa [r₂, hp2] using erratum8_rate_ge 19 (2447 / 10000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  let a₁ : ℝ := (47 / 100 : ℝ) * 72750 / ((8314 / 1000 : ℝ) * 500 ^ 2)
  let a₂ : ℝ := (80000 : ℝ) / ((8314 / 1000 : ℝ) * 500 ^ 2)
  let c₀ : ℝ := ((250 / 21 : ℝ) + 50 / 3) * a₁ + (50 / 3 : ℝ) * a₂ - 1
  let c₁ : ℝ := (250 / 21 : ℝ) * a₁ - 1; let c₂ : ℝ := (50 / 3 : ℝ) * a₂ - 1
  have hc0 : 0 < c₀ := by norm_num [c₀, a₁, a₂]
  have hc1 : 0 < c₁ + 10 * c₀ := by norm_num [c₀, c₁, a₁, a₂]
  have hc2 : 0 < c₂ + 10 * c₀ := by norm_num [c₀, c₂, a₁, a₂]
  have hdet_eq : (jacobianMatrix cstr3Drift p).det =
      c₀ * (r₁ - 10) * (r₂ - 10) + (c₁ + 10 * c₀) * r₁ + (c₂ + 10 * c₀) * r₂ -
        (1 + 100 * c₀) := by
    rw [cstr3Drift_jacobianMatrix hpD, Matrix.det_fin_three]
    dsimp only [Matrix.of_apply, Function.comp_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.vecHead,
      Matrix.vecTail, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [show p 0 * r₁ * 72750 / ((8314 / 1000 : ℝ) * p 2 ^ 2) = a₁ * r₁ by
        dsimp [a₁]; rw [hp0, hp2]; ring,
      show p 1 * r₂ * 80000 / ((8314 / 1000 : ℝ) * p 2 ^ 2) = a₂ * r₂ by
        dsimp [a₂]; rw [hp1, hp2]; ring]
    dsimp only [c₀, c₁, c₂]; ring
  have hmul : (1790 : ℝ) * 33 ≤ (r₁ - 10) * (r₂ - 10) := by nlinarith only [hr1, hr2]
  have ht0 : c₀ * (1790 * 33) ≤ c₀ * (r₁ - 10) * (r₂ - 10) := by nlinarith only [hc0, hmul]
  have ht1 : (c₁ + 10 * c₀) * 1800 ≤ (c₁ + 10 * c₀) * r₁ := by nlinarith only [hc1, hr1]
  have ht2 : (c₂ + 10 * c₀) * 43 ≤ (c₂ + 10 * c₀) * r₂ := by nlinarith only [hc2, hr2]
  have hbase : (0 : ℝ) < c₀ * (1790 * 33) + (c₁ + 10 * c₀) * 1800 + (c₂ + 10 * c₀) * 43 -
      (1 + 100 * c₀) := by norm_num [c₀, c₁, c₂, a₁, a₂]
  have hdet_pos : 0 < (jacobianMatrix cstr3Drift p).det := by
    rw [hdet_eq]; linarith only [ht0, ht1, ht2, hbase]
  have hnotH : ¬ (∀ z : ℂ, Polynomial.aeval z (jacobianMatrix cstr3Drift p).charpoly = 0 →
      z.re < 0) :=
    not_hurwitz_of_det_pos_fin_three hdet_pos
  exact ⟨cstr3PaperD0_subset_domain (mem_cstr3Domain_iff.mp hxBarD),
    cstr3PaperD0_isClosed xBar, cstr3PaperD0_convex xBar, hpBox, hpD, hdet_pos, hnotH,
    fun ⟨Q, β, hLMI⟩ ↦ hnotH (rem3_lmi_implies_hurwitz hLMI hpBox)⟩

/-- Non-vacuous Erratum 8 realization at a certified equilibrium `xBar ∈ cstr3CertifiedBox`. -/
theorem erratum8_at_equil :
    ∃ xBar ∈ cstr3CertifiedBox,
      ODE.controlAffineField cstr3Drift cstr3G ![1, 350] xBar = 0 ∧
      ¬ IsLyapunovLMI cstr3MPaper (1 / 10) (cstr3PaperD0 xBar) cstr3Drift ∧
      ¬ ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (β : ℝ),
        IsLyapunovLMI Q β (cstr3PaperD0 xBar) cstr3Drift := by
  obtain ⟨xBar, hxBox, -, -, -, hxEq⟩ := exists_cstr3Equil
  exact ⟨xBar, hxBox, hxEq, (erratum8_lmi_counterexample xBar hxBox).2.2.2,
    (erratum8_lmi_f0_impossible xBar hxBox).2.2.2.2.2.2.2⟩

end Erratum8

end

end Papers.arxiv_2603_20935
