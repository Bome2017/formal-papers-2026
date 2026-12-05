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

public import Papers.arxiv_2610_29918.LossCalibration
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Inverse Optimization Loss Formulations and ADMM Algorithm

Formalization of inverse optimization surrogate losses and optimization procedures from
`sec/attacker.tex:58-66` (`eq:subopt-reform`) and `sec/app.tex:32-146` (`sec:app-io-loss-opt`):
suboptimality loss (`isInvFeasibilityLoss_empSuboptLoss`), LP duality, entry-sum scale
normalization, distance loss (`isInvFeasibilityLoss_empDistLoss`) and $\epsilon$-optimality-gap
relaxation (duality, antitonicity, Lipschitz continuity, $\epsilon \downarrow 0$ limit,
cluster-point optimality), and CaVE loss (`isInvFeasibilityLoss_empCaveLoss`, zero-loss
characterization, active-facet sphere reformulation, consensus equivalence, augmented Lagrangian,
ADMM steps, and Fréchet gradients).

## Source correspondence

- `sec/attacker.tex` (L58–L66, `\label{eq:subopt-reform}`):
  `arXiv:2610.29918v1`.
- `sec/app.tex` (L32–L146, `\label{sec:app-io-loss-opt}`,
  `\label{eq:dist-loss}`, `\label{eq:loss}`, `\label{eq:loss-reformulation1}`,
  `\label{eq:loss-reformulation2}`, `\label{algo:ADMM}`).

## Formalization notes

None.
-/

public section

open Set Filter Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_29918

section Helpers
private lemma list_map_sum_eq_fin_sum {α : Type*} (L : List α) (f : α → ℝ) :
    (L.map f).sum = ∑ i : Fin L.length, f L[i] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih,
      show (∑ i : Fin (a :: L).length, f (a :: L)[i]) =
        ∑ i : Fin (L.length + 1), f (a :: L)[i] from rfl,
      Fin.sum_univ_succ]
    simp
private lemma list_map_sum_nonneg {α : Type*} {L : List α} {f : α → ℝ}
    (hf : ∀ a ∈ L, 0 ≤ f a) : 0 ≤ (L.map f).sum := by
  rw [list_map_sum_eq_fin_sum]; exact Finset.sum_nonneg fun i _ ↦ hf L[i] (List.getElem_mem ..)
private lemma list_map_sum_eq_zero_iff {α : Type*} {L : List α} {f : α → ℝ}
    (hf : ∀ a ∈ L, 0 ≤ f a) : (L.map f).sum = 0 ↔ ∀ a ∈ L, f a = 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    have hL := list_map_sum_nonneg fun b hb ↦ hf b (.tail _ hb)
    have ih' := ih fun b hb ↦ hf b (.tail _ hb)
    exact ⟨fun h ↦ ⟨by linarith [hf a (.head _)], ih'.mp (by linarith [hf a (.head _)])⟩,
      fun ⟨h1, h2⟩ ↦ by rw [h1, ih'.mpr h2, add_zero]⟩
private lemma tendsto_fin_sum {ι α : Type*} [Fintype ι] {f : ι → α → ℝ} {l : Filter α}
    {g : ι → ℝ} (hf : ∀ i, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i : ι, f i x) l (𝓝 (∑ i : ι, g i)) := by
  classical
  suffices h : ∀ s : Finset ι, Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) from
    h Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hf a).add ih
private lemma lp_primal_iff {n m : ℕ} (P_poly : LinearPolytope n m)
    (u : EuclideanSpace ℝ (Fin n)) : u ∈ P_poly.carrier ↔
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-P_poly.A) (-P_poly.b) u.ofLp := by
  rw [P_poly.mem_carrier_iff_mulVec, LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
  exact forall_congr' fun j ↦ by simp [Matrix.neg_mulVec]
private lemma lp_dual_iff {n m : ℕ} (P_poly : LinearPolytope n m)
    (c : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) :
    LinearProgramming.IsUnrestrictedIneqDualFeasible (-P_poly.A) c.ofLp (-lam) ↔
      P_poly.Aᵀ *ᵥ lam = c.ofLp ∧ ∀ j, lam j ≤ 0 := by
  rw [LinearProgramming.isUnrestrictedIneqDualFeasible_iff, Matrix.transpose_neg,
    Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]
  exact and_congr_right fun _ ↦ forall_congr' fun j ↦ by simp [Pi.neg_apply]
private lemma lp_weak_bound {n m : ℕ} {P_poly : LinearPolytope n m}
    {c u : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} (hu : u ∈ P_poly.carrier)
    (hA : P_poly.Aᵀ *ᵥ lam = c.ofLp) (hlam : ∀ j, lam j ≤ 0) :
    ∑ j, P_poly.b j * lam j ≤ ⟪c, u⟫_ℝ := by
  simpa [dotProduct, PiLp.inner_apply, mul_comm] using
    LinearProgramming.unrestrictedIneq_weak_duality
      ((lp_primal_iff P_poly u).mp hu) ((lp_dual_iff P_poly c lam).mpr ⟨hA, hlam⟩)
private lemma lp_exists_dual_eq_opt {n m : ℕ} {P_poly : LinearPolytope n m}
    {c u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ optSet P_poly.carrier c) :
    ∃ lam : Fin m → ℝ, P_poly.Aᵀ *ᵥ lam = c.ofLp ∧ (∀ j, lam j ≤ 0) ∧
      ∑ j, P_poly.b j * lam j = ⟪c, u⟫_ℝ := by
  rw [mem_optSet_iff] at hu
  obtain ⟨y, hy, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualFeasible_of_isUnrestrictedIneqPrimalOptimal
      (LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff.mpr
        ⟨(lp_primal_iff P_poly u).mp hu.1, fun x' hx' ↦ by
          simpa [dotProduct, PiLp.inner_apply, mul_comm] using
            hu.2 (WithLp.toLp 2 x') ((lp_primal_iff P_poly _).mpr hx')⟩)
  have hy' := (lp_dual_iff P_poly c (-y)).mp (by simpa using hy)
  exact ⟨-y, hy'.1, hy'.2, by simpa [dotProduct, PiLp.inner_apply, mul_comm] using hEq⟩
private lemma frob_norm_sq {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin d, M i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [Real.norm_eq_abs, sq_abs]
private lemma norm_toEuclideanLin_le_frobenius {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    frob_norm_sq]
  have hx : ‖x‖ ^ 2 = ∑ j : Fin d, x j ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  have hMx : ‖M.toEuclideanLin x‖ ^ 2 = ∑ i : Fin n, (∑ j : Fin d, M i j * x j) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  rw [hMx, hx, Finset.sum_mul]; exact Finset.sum_le_sum fun i _ ↦ by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ x j)
private noncomputable def evalMatrixCLM {n d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) := LinearMap.toContinuousLinearMap
  { toFun := fun M ↦ M.toEuclideanLin x, map_add' := fun _ _ ↦ by simp,
    map_smul' := fun _ _ ↦ by simp }
private noncomputable def evalEntryCLM {n d : ℕ} (i : Fin n) (j : Fin d) :
    Matrix (Fin n) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
end Helpers

/-! ### Section 1: Suboptimality loss, LP duality, and entry-sum scaling -/

section SuboptimalityLoss
variable {n d m : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} {P_poly : LinearPolytope n m}
  {wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {P : Matrix (Fin n) (Fin d) ℝ}
  {x : EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin n)}
  {D : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))}

/-- Single-sample suboptimality loss $(Px)^\top(w - w^\star(Px))$ (`sec/attacker.tex:58`). -/
noncomputable def suboptLoss (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin n)) : ℝ := ⟪P.toEuclideanLin x, w - wStar (P.toEuclideanLin x)⟫_ℝ
theorem suboptLoss_def :
    suboptLoss wStar P x w = ⟪P.toEuclideanLin x, w - wStar (P.toEuclideanLin x)⟫_ℝ := (rfl)
/-- Empirical suboptimality loss $L_{\mathrm{SO}}(P, w^\star; D)$ (`sec/attacker.tex:58`). -/
noncomputable def empSuboptLoss (wStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin d) ℝ)
    (D : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))) : ℝ :=
  (D.map (fun p ↦ suboptLoss wStar P p.1 p.2)).sum
theorem empSuboptLoss_def :
    empSuboptLoss wStar P D = (D.map (fun p ↦ suboptLoss wStar P p.1 p.2)).sum := (rfl)
/-- Nonnegativity of `suboptLoss` when `w ∈ S` and `wStar (P x) ∈ optSet S (P x)`. -/
theorem suboptLoss_nonneg (hwS : w ∈ S)
    (hwStar : wStar (P.toEuclideanLin x) ∈ optSet S (P.toEuclideanLin x)) :
    0 ≤ suboptLoss wStar P x w := by
  rw [suboptLoss_def, inner_sub_right]; linarith [(mem_optSet_iff.mp hwStar).2 w hwS]
/-- Zero-loss characterization for `suboptLoss`. -/
theorem suboptLoss_eq_zero_iff (hwS : w ∈ S)
    (hwStar : wStar (P.toEuclideanLin x) ∈ optSet S (P.toEuclideanLin x)) :
    suboptLoss wStar P x w = 0 ↔ w ∈ optSet S (P.toEuclideanLin x) := by
  rw [suboptLoss_def, inner_sub_right, sub_eq_zero, mem_optSet_iff]; rw [mem_optSet_iff] at hwStar
  exact ⟨fun h ↦ ⟨hwS, fun y hy ↦ by linarith [hwStar.2 y hy]⟩,
    fun ⟨_, hmin⟩ ↦ le_antisymm (hmin _ hwStar.1) (hwStar.2 w hwS)⟩
/-- Nonnegativity of `empSuboptLoss` on feasible datasets `D`. -/
theorem empSuboptLoss_nonneg (hwStar : IsOptimalVertexSelector P_poly.carrier wStar)
    (hD : ∀ p ∈ D, p.2 ∈ P_poly.carrier) : 0 ≤ empSuboptLoss wStar P D :=
  list_map_sum_nonneg fun p hp ↦
    suboptLoss_nonneg (hD p hp) ((isOptimalVertexSelector_iff.mp hwStar) _).1
/-- Zero-loss characterization for `empSuboptLoss` (`sec/attacker.tex:58`). -/
theorem empSuboptLoss_eq_zero_iff (hwStar : IsOptimalVertexSelector P_poly.carrier wStar)
    (hD : ∀ p ∈ D, p.2 ∈ P_poly.carrier) : empSuboptLoss wStar P D = 0 ↔
      ∀ p ∈ D, p.2 ∈ optSet P_poly.carrier (P.toEuclideanLin p.1) := by
  rw [empSuboptLoss_def, list_map_sum_eq_zero_iff fun p hp ↦
    suboptLoss_nonneg (hD p hp) ((isOptimalVertexSelector_iff.mp hwStar) _).1]
  exact forall₂_congr fun p hp ↦
    suboptLoss_eq_zero_iff (hD p hp) ((isOptimalVertexSelector_iff.mp hwStar) _).1
/-- Empirical suboptimality loss is an inverse feasibility loss (`sec/attacker.tex:58`). -/
theorem isInvFeasibilityLoss_empSuboptLoss (hP : IsIrredundantCompactPolytope P_poly)
    (hwStar : IsOptimalVertexSelector P_poly.carrier wStar) :
    IsInvFeasibilityLoss (d := d) hP (fun P_a _ D ↦ empSuboptLoss wStar P_a D) := by
  rw [isInvFeasibilityLoss_def]
  intro _ D hD P_a hPa
  have hD_car : ∀ p ∈ D, p.2 ∈ P_poly.carrier := fun p hp ↦
    hP.vertices_subset_carrier (hD p hp)
  refine ⟨empSuboptLoss_nonneg hwStar hD_car, ?_⟩
  rw [empSuboptLoss_eq_zero_iff hwStar hD_car, mem_invFeasibleSet_iff]
  exact ⟨fun h ↦ ⟨hPa, fun p hp ↦ h p hp⟩, fun h p hp ↦ h.2 p hp⟩
/-- Positive scaling homogeneity of `suboptLoss`, independent of tie-breaking in `wStar`. -/
theorem suboptLoss_smul_pos {γ : ℝ} (hγ : 0 < γ)
    (hwStar : wStar (P.toEuclideanLin x) ∈ optSet S (P.toEuclideanLin x))
    (hwStar_smul : wStar ((γ • P).toEuclideanLin x) ∈ optSet S ((γ • P).toEuclideanLin x)) :
    suboptLoss wStar (γ • P) x w = γ * suboptLoss wStar P x w := by
  have hlin : (γ • P).toEuclideanLin x = γ • P.toEuclideanLin x := by
    rw [map_smul, LinearMap.smul_apply]
  rw [hlin] at hwStar_smul; rw [suboptLoss_def, suboptLoss_def, hlin, inner_sub_right,
    inner_sub_right, real_inner_smul_left, real_inner_smul_left, ← mul_sub]
  congr 1; congr 1; rw [mem_optSet_iff] at hwStar hwStar_smul
  exact le_antisymm ((mul_le_mul_iff_right₀ hγ).mp <| by
    simpa [real_inner_smul_left] using hwStar_smul.2 _ hwStar.1) (hwStar.2 _ hwStar_smul.1)
private lemma subopt_dual_le {lam : Fin m → ℝ} (hw : w ∈ P_poly.carrier)
    (hwStar : wStar (P.toEuclideanLin x) ∈ optSet P_poly.carrier (P.toEuclideanLin x))
    (hA : P_poly.Aᵀ *ᵥ lam = (P.toEuclideanLin x).ofLp) (hlam : ∀ j, lam j ≤ 0) :
    suboptLoss wStar P x w ≤ |⟪P.toEuclideanLin x, w⟫_ℝ - ∑ j, P_poly.b j * lam j| := by
  have hw1 := lp_weak_bound (mem_optSet_iff.mp hwStar).1 hA hlam
  have hw2 := lp_weak_bound hw hA hlam
  rw [suboptLoss_def, inner_sub_right, abs_of_nonneg (sub_nonneg.mpr hw2)]; linarith
/-- **LP dual reformulation (`eq:subopt-reform`, `sec/attacker.tex:59-64`)**. -/
theorem suboptLoss_eq_sInf_dual (hw : w ∈ P_poly.carrier)
    (hwStar : wStar (P.toEuclideanLin x) ∈ optSet P_poly.carrier (P.toEuclideanLin x)) :
    suboptLoss wStar P x w = sInf {v : ℝ | ∃ lam : Fin m → ℝ,
      P_poly.Aᵀ *ᵥ lam = (P.toEuclideanLin x).ofLp ∧ (∀ j, lam j ≤ 0) ∧
        v = |⟪P.toEuclideanLin x, w⟫_ℝ - ∑ j, P_poly.b j * lam j|} := by
  obtain ⟨lamStar, hAStar, hlamStar, hEqStar⟩ := lp_exists_dual_eq_opt hwStar
  refine le_antisymm (le_csInf ⟨_, lamStar, hAStar, hlamStar, rfl⟩
      fun _ ⟨lam, hA, hlam, h⟩ ↦ h ▸ subopt_dual_le hw hwStar hA hlam)
    (csInf_le ⟨0, fun _ ⟨_, _, _, h⟩ ↦ h ▸ abs_nonneg _⟩ ⟨lamStar, hAStar, hlamStar, by
      rw [suboptLoss_def, inner_sub_right, hEqStar,
        abs_of_nonneg (sub_nonneg.mpr ((mem_optSet_iff.mp hwStar).2 w hw))]⟩)
/-- **Empirical LP dual reformulation (`eq:subopt-reform`, `sec/attacker.tex:59-64`)**. -/
theorem empSuboptLoss_eq_sInf_dual (hwStar : IsOptimalVertexSelector P_poly.carrier wStar)
    (hD : ∀ p ∈ D, p.2 ∈ P_poly.carrier) :
    empSuboptLoss wStar P D = sInf {v : ℝ | ∃ lam : Fin D.length → Fin m → ℝ,
      (∀ i : Fin D.length, P_poly.Aᵀ *ᵥ lam i = (P.toEuclideanLin D[i].1).ofLp ∧
        ∀ j, lam i j ≤ 0) ∧ v = ∑ i : Fin D.length,
          |⟪P.toEuclideanLin D[i].1, D[i].2⟫_ℝ - ∑ j, P_poly.b j * lam i j|} := by
  choose lamStar hlamStar using fun i : Fin D.length ↦
    lp_exists_dual_eq_opt ((isOptimalVertexSelector_iff.mp hwStar) (P.toEuclideanLin D[i].1)).1
  refine le_antisymm (le_csInf ⟨_, lamStar, fun i ↦ ⟨(hlamStar i).1, (hlamStar i).2.1⟩, rfl⟩ ?_)
    (csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
      ⟨lamStar, fun i ↦ ⟨(hlamStar i).1, (hlamStar i).2.1⟩, ?_⟩)
  · rintro _ ⟨lam, hlam, rfl⟩; rw [empSuboptLoss_def, list_map_sum_eq_fin_sum]
    exact Finset.sum_le_sum fun i _ ↦ subopt_dual_le (hD D[i] (List.getElem_mem ..))
      ((isOptimalVertexSelector_iff.mp hwStar) _).1 (hlam i).1 (hlam i).2
  · rw [empSuboptLoss_def, list_map_sum_eq_fin_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := ((isOptimalVertexSelector_iff.mp hwStar) (P.toEuclideanLin D[i].1)).1
    rw [suboptLoss_def, inner_sub_right, (hlamStar i).2.2, abs_of_nonneg
      (sub_nonneg.mpr ((mem_optSet_iff.mp hi).2 D[i].2 (hD D[i] (List.getElem_mem ..))))]
/-- **Entry-sum scale normalization (`sec/app.tex:35-39`)**. -/
theorem exists_pos_smul_sum_entries_ge_one_or_le_neg_one
    (hsum : ∑ i : Fin n, ∑ j : Fin d, P i j ≠ 0) :
    ∃ γ : ℝ, 0 < γ ∧ (1 ≤ ∑ i : Fin n, ∑ j : Fin d, (γ • P) i j ∨
      ∑ i : Fin n, ∑ j : Fin d, (γ • P) i j ≤ -1) := by
  let s : ℝ := ∑ i : Fin n, ∑ j : Fin d, P i j
  refine ⟨|s|⁻¹, inv_pos.mpr (abs_pos.mpr hsum), ?_⟩
  rw [show ∑ i : Fin n, ∑ j : Fin d, (|s|⁻¹ • P) i j = |s|⁻¹ * s by
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, s]]
  rcases lt_or_gt_of_ne hsum with hlt | hgt
  · right; rw [abs_of_neg hlt, inv_neg, neg_mul, inv_mul_cancel₀ hlt.ne]
  · left; rw [abs_of_pos hgt, inv_mul_cancel₀ hgt.ne']
/-- Matrices satisfying `∑ i, ∑ j, P i j ≥ 1` or `≤ -1` are nonzero (`sec/app.tex:39`). -/
theorem ne_zero_of_sum_entries_ge_one_or_le_neg_one
    (h : 1 ≤ ∑ i : Fin n, ∑ j : Fin d, P i j ∨ ∑ i : Fin n, ∑ j : Fin d, P i j ≤ -1) :
    P ≠ 0 := by
  rintro rfl; simp only [Matrix.zero_apply, Finset.sum_const_zero] at h
  rcases h with h | h <;> linarith
/-- Positive scaling of `P` preserves `optSet S (P x)` (`sec/app.tex:39`). -/
theorem optSet_smul_pos_matrix {γ : ℝ} (hγ : 0 < γ) :
    optSet S ((γ • P).toEuclideanLin x) = optSet S (P.toEuclideanLin x) := by
  rw [map_smul, LinearMap.smul_apply]; exact optSet_smul_pos S hγ (P.toEuclideanLin x)
end SuboptimalityLoss

/-! ### Section 2: Distance loss and ε-optimality-gap relaxation -/

section DistanceLoss
variable {n d m : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} {P_poly : LinearPolytope n m}
  {P P₁ P₂ : Matrix (Fin n) (Fin d) ℝ} {x : EuclideanSpace ℝ (Fin d)}
  {w : EuclideanSpace ℝ (Fin n)}
  {D : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))} {ε : ℝ}

/-- Pointwise distance loss $L_d(P, x, w)$ (`eq:dist-loss`, `sec/app.tex:43-45`). -/
noncomputable def distLoss (S : Set (EuclideanSpace ℝ (Fin n))) (P : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {δ : ℝ | ∃ u ∈ optSet S (P.toEuclideanLin x), δ = ‖u - w‖}
theorem distLoss_def :
    distLoss S P x w = sInf {δ : ℝ | ∃ u ∈ optSet S (P.toEuclideanLin x), δ = ‖u - w‖} := (rfl)
/-- Empirical distance loss $\hat{L}_d(P; D)$ (`sec/app.tex:48`). -/
noncomputable def empDistLoss (S : Set (EuclideanSpace ℝ (Fin n))) (P : Matrix (Fin n) (Fin d) ℝ)
    (D : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))) : ℝ :=
  (D.map (fun p ↦ distLoss S P p.1 p.2)).sum
theorem empDistLoss_def :
    empDistLoss S P D = (D.map (fun p ↦ distLoss S P p.1 p.2)).sum := (rfl)
/-- Nonnegativity of `distLoss`. -/
theorem distLoss_nonneg : 0 ≤ distLoss S P x w := by
  rw [distLoss_def]; exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
/-- Attainment of `distLoss` on nonempty compact `S` (`sec/app.tex:50`). -/
theorem distLoss_attained (hSne : S.Nonempty) (hS : IsCompact S) :
    ∃ u ∈ optSet S (P.toEuclideanLin x), distLoss S P x w = ‖u - w‖ := by
  obtain ⟨u, hu, hu_min⟩ := (isCompact_optSet hS (P.toEuclideanLin x)).exists_isMinOn
    (optSet_nonempty hSne hS _) (continuous_id.sub continuous_const).norm.continuousOn
  rw [distLoss_def]
  exact ⟨u, hu, IsLeast.csInf_eq ⟨⟨u, hu, rfl⟩, fun _ ⟨v, hv, h⟩ ↦ h ▸ hu_min hv⟩⟩
/-- Zero-loss characterization of `distLoss` (`sec/app.tex:50`). -/
theorem distLoss_eq_zero_iff (hSne : S.Nonempty) (hS : IsCompact S) :
    distLoss S P x w = 0 ↔ w ∈ optSet S (P.toEuclideanLin x) := by
  refine ⟨fun h0 ↦ ?_, fun hw ↦ le_antisymm ?_ distLoss_nonneg⟩
  · obtain ⟨u, hu, heq⟩ := distLoss_attained hSne hS (P := P) (x := x) (w := w)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (h0 ▸ heq).symm)) ▸ hu
  · rw [distLoss_def]; exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨w, hw, by simp⟩
/-- Nonnegativity of `empDistLoss`. -/
theorem empDistLoss_nonneg : 0 ≤ empDistLoss S P D :=
  list_map_sum_nonneg fun _ _ ↦ distLoss_nonneg
/-- Zero-loss characterization of `empDistLoss` (`sec/app.tex:50`). -/
theorem empDistLoss_eq_zero_iff (hSne : S.Nonempty) (hS : IsCompact S) :
    empDistLoss S P D = 0 ↔ ∀ p ∈ D, p.2 ∈ optSet S (P.toEuclideanLin p.1) := by
  rw [empDistLoss_def, list_map_sum_eq_zero_iff fun _ _ ↦ distLoss_nonneg]
  exact forall₂_congr fun _ _ ↦ distLoss_eq_zero_iff hSne hS
/-- Empirical distance loss is an inverse feasibility loss (`eq:dist-loss`, `sec/app.tex:48-50`). -/
theorem isInvFeasibilityLoss_empDistLoss (hP : IsIrredundantCompactPolytope P_poly) :
    IsInvFeasibilityLoss (d := d) hP (fun P_a _ D ↦ empDistLoss P_poly.carrier P_a D) := by
  rw [isInvFeasibilityLoss_def]
  intro _ D _ P_a hPa
  refine ⟨empDistLoss_nonneg, ?_⟩
  rw [empDistLoss_eq_zero_iff hP.carrier_nonempty hP.isCompact, mem_invFeasibleSet_iff]
  exact ⟨fun h ↦ ⟨hPa, fun p hp ↦ h p hp⟩, fun h p hp ↦ h.2 p hp⟩
/-- Single-sample $\epsilon$-relaxed distance loss (`sec/app.tex:54-62`). -/
noncomputable def relaxedDistLoss (P_poly : LinearPolytope n m) (P : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : ℝ :=
  sInf {δ : ℝ | ∃ (w' : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ), w' ∈ P_poly.carrier ∧
    P_poly.Aᵀ *ᵥ lam = (P.toEuclideanLin x).ofLp ∧ (∀ j, lam j ≤ 0) ∧
      ⟪P.toEuclideanLin x, w'⟫_ℝ - P_poly.b ⬝ᵥ lam ≤ ε ∧ δ = ‖w - w'‖}
theorem relaxedDistLoss_def :
    relaxedDistLoss P_poly P x w ε = sInf {δ : ℝ | ∃ (w' : EuclideanSpace ℝ (Fin n))
      (lam : Fin m → ℝ), w' ∈ P_poly.carrier ∧ P_poly.Aᵀ *ᵥ lam = (P.toEuclideanLin x).ofLp ∧
      (∀ j, lam j ≤ 0) ∧ ⟪P.toEuclideanLin x, w'⟫_ℝ - P_poly.b ⬝ᵥ lam ≤ ε ∧ δ = ‖w - w'‖} := (rfl)
/-- Empirical $\epsilon$-relaxed distance loss $\hat{L}_d(P; D, \epsilon)$ (`sec/app.tex:54-62`). -/
noncomputable def relaxedEmpDistLoss (P_poly : LinearPolytope n m)
    (D : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)))
    (P : Matrix (Fin n) (Fin d) ℝ) (ε : ℝ) : ℝ :=
  sInf {δ : ℝ | ∃ (w' : Fin D.length → EuclideanSpace ℝ (Fin n)) (lam : Fin D.length → Fin m → ℝ),
    (∀ i, w' i ∈ P_poly.carrier ∧ P_poly.Aᵀ *ᵥ lam i = (P.toEuclideanLin D[i].1).ofLp ∧
      (∀ j, lam i j ≤ 0) ∧ ⟪P.toEuclideanLin D[i].1, w' i⟫_ℝ - P_poly.b ⬝ᵥ lam i ≤ ε) ∧
    δ = ∑ i : Fin D.length, ‖D[i].2 - w' i‖}
theorem relaxedEmpDistLoss_def :
    relaxedEmpDistLoss P_poly D P ε = sInf {δ : ℝ | ∃ (w' : Fin D.length →
        EuclideanSpace ℝ (Fin n)) (lam : Fin D.length → Fin m → ℝ),
      (∀ i, w' i ∈ P_poly.carrier ∧ P_poly.Aᵀ *ᵥ lam i = (P.toEuclideanLin D[i].1).ofLp ∧
        (∀ j, lam i j ≤ 0) ∧ ⟪P.toEuclideanLin D[i].1, w' i⟫_ℝ - P_poly.b ⬝ᵥ lam i ≤ ε) ∧
      δ = ∑ i : Fin D.length, ‖D[i].2 - w' i‖} := (rfl)
private lemma relaxed_dual_iff_optVal (hSne : P_poly.carrier.Nonempty)
    (hScomp : IsCompact P_poly.carrier) (c w' : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    (∃ lam : Fin m → ℝ, P_poly.Aᵀ *ᵥ lam = c.ofLp ∧ (∀ j, lam j ≤ 0) ∧
        ⟪c, w'⟫_ℝ - P_poly.b ⬝ᵥ lam ≤ ε) ↔ ⟪c, w'⟫_ℝ - optVal P_poly.carrier c ≤ ε := by
  obtain ⟨uStar, huStar⟩ := optSet_nonempty hSne hScomp c
  have hoptVal := ((mem_optSet_iff_optVal hSne hScomp).mp huStar).2
  refine ⟨fun ⟨lam, hA, hlam, hgap⟩ ↦ ?_, fun hgap ↦ ?_⟩
  · have hw := lp_weak_bound (mem_optSet_iff.mp huStar).1 hA hlam
    rw [dotProduct] at hgap; linarith
  · obtain ⟨lamStar, hAStar, hlamStar, hEqStar⟩ := lp_exists_dual_eq_opt huStar
    exact ⟨lamStar, hAStar, hlamStar, by rw [dotProduct]; linarith⟩
/-- **Primal optimality-gap equivalence (`sec/app.tex:63`)**. -/
theorem relaxedDistLoss_eq_primal (hSne : P_poly.carrier.Nonempty)
    (hScomp : IsCompact P_poly.carrier) :
    relaxedDistLoss P_poly P x w ε = sInf {δ : ℝ | ∃ w' ∈ P_poly.carrier,
      ⟪P.toEuclideanLin x, w'⟫_ℝ - optVal P_poly.carrier (P.toEuclideanLin x) ≤ ε ∧
        δ = ‖w' - w‖} := by
  rw [relaxedDistLoss_def]; congr 1; ext δ
  exact ⟨fun ⟨w', lam, hw', hA, hlam, hgap, hδ⟩ ↦ ⟨w', hw',
      (relaxed_dual_iff_optVal hSne hScomp _ w' ε).mp ⟨lam, hA, hlam, hgap⟩,
      hδ.trans (norm_sub_rev w w')⟩,
    fun ⟨w', hw', hgap, hδ⟩ ↦ let ⟨lam, hA, hlam, hgap'⟩ :=
      (relaxed_dual_iff_optVal hSne hScomp _ w' ε).mpr hgap
      ⟨w', lam, hw', hA, hlam, hgap', hδ.trans (norm_sub_rev w' w)⟩⟩
/-- Nonnegativity of `relaxedDistLoss`. -/
theorem relaxedDistLoss_nonneg : 0 ≤ relaxedDistLoss P_poly P x w ε := by
  rw [relaxedDistLoss_def]; exact Real.sInf_nonneg fun _ ⟨_, _, _, _, _, _, h⟩ ↦ h ▸ norm_nonneg _
/-- Attainment of `relaxedDistLoss` when `P_poly.carrier` is nonempty and compact and `0 ≤ ε`. -/
theorem relaxedDistLoss_attained (hSne : P_poly.carrier.Nonempty)
    (hScomp : IsCompact P_poly.carrier) (hε : 0 ≤ ε) :
    ∃ w' ∈ P_poly.carrier, ⟪P.toEuclideanLin x, w'⟫_ℝ -
      optVal P_poly.carrier (P.toEuclideanLin x) ≤ ε ∧
      relaxedDistLoss P_poly P x w ε = ‖w' - w‖ := by
  rw [relaxedDistLoss_eq_primal hSne hScomp]; let c := P.toEuclideanLin x
  have hF_comp : IsCompact (P_poly.carrier ∩ {w' | ⟪c, w'⟫_ℝ - optVal P_poly.carrier c ≤ ε}) :=
    hScomp.of_isClosed_subset (P_poly.isClosed_carrier.inter (isClosed_le
      ((continuous_const.inner continuous_id).sub continuous_const) continuous_const))
      Set.inter_subset_left
  obtain ⟨uStar, huStar⟩ := optSet_nonempty hSne hScomp c
  obtain ⟨w', hw'_F, hw'_min⟩ := hF_comp.exists_isMinOn ⟨uStar, (mem_optSet_iff.mp huStar).1, by
    change ⟪c, uStar⟫_ℝ - optVal P_poly.carrier c ≤ ε
    rw [((mem_optSet_iff_optVal hSne hScomp).mp huStar).2, sub_self]; exact hε⟩
    (continuous_id.sub continuous_const).norm.continuousOn
  exact ⟨w', hw'_F.1, hw'_F.2, IsLeast.csInf_eq ⟨⟨w', hw'_F.1, hw'_F.2, rfl⟩,
    fun _ ⟨y, hy1, hy2, heq⟩ ↦ heq ▸ hw'_min ⟨hy1, hy2⟩⟩⟩
/-- Decomposition of `relaxedEmpDistLoss` as the sum of single-sample `relaxedDistLoss`. -/
theorem relaxedEmpDistLoss_eq_sum_relaxedDistLoss (hSne : P_poly.carrier.Nonempty)
    (hScomp : IsCompact P_poly.carrier) (hε : 0 ≤ ε) : relaxedEmpDistLoss P_poly D P ε =
      (D.map (fun p ↦ relaxedDistLoss P_poly P p.1 p.2 ε)).sum := by
  have hex : ∀ i : Fin D.length, ∃ (w'_i : EuclideanSpace ℝ (Fin n)) (lam_i : Fin m → ℝ),
      w'_i ∈ P_poly.carrier ∧ P_poly.Aᵀ *ᵥ lam_i = (P.toEuclideanLin D[i].1).ofLp ∧
      (∀ j, lam_i j ≤ 0) ∧ ⟪P.toEuclideanLin D[i].1, w'_i⟫_ℝ - P_poly.b ⬝ᵥ lam_i ≤ ε ∧
      relaxedDistLoss P_poly P D[i].1 D[i].2 ε = ‖D[i].2 - w'_i‖ := fun i ↦ by
    obtain ⟨w'_i, hw'_i, hgap, heq⟩ :=
      relaxedDistLoss_attained hSne hScomp (P := P) (x := D[i].1) (w := D[i].2) hε
    obtain ⟨lam_i, hA, hlam, hgap'⟩ := (relaxed_dual_iff_optVal hSne hScomp _ w'_i ε).mpr hgap
    exact ⟨w'_i, lam_i, hw'_i, hA, hlam, hgap', heq.trans (norm_sub_rev w'_i D[i].2)⟩
  choose w' lam hw' hA hlam hgap heq using hex
  rw [relaxedEmpDistLoss_def, list_map_sum_eq_fin_sum]
  refine le_antisymm (csInf_le ⟨0, fun _ ⟨_, _, _, h⟩ ↦ h ▸ Finset.sum_nonneg fun _ _ ↦
      norm_nonneg _⟩ ⟨w', lam, fun i ↦ ⟨hw' i, hA i, hlam i, hgap i⟩,
      Finset.sum_congr rfl fun i _ ↦ heq i⟩)
    (le_csInf ⟨_, w', lam, fun i ↦ ⟨hw' i, hA i, hlam i, hgap i⟩, rfl⟩ ?_)
  rintro _ ⟨w'', lam'', hfeas, rfl⟩; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [relaxedDistLoss_def]; exact csInf_le ⟨0, fun _ ⟨_, _, _, _, _, _, h⟩ ↦ h ▸ norm_nonneg _⟩
    ⟨w'' i, lam'' i, (hfeas i).1, (hfeas i).2.1, (hfeas i).2.2.1, (hfeas i).2.2.2, rfl⟩
private lemma relaxedDistLoss_zero (hSne : P_poly.carrier.Nonempty)
    (hScomp : IsCompact P_poly.carrier) (P : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin n)) :
    relaxedDistLoss P_poly P x w 0 = distLoss P_poly.carrier P x w := by
  rw [relaxedDistLoss_eq_primal hSne hScomp, distLoss_def]; congr 1; ext δ
  refine exists_congr fun u ↦ ?_; rw [mem_optSet_iff_optVal hSne hScomp]
  exact ⟨fun ⟨hu, hle, heq⟩ ↦ ⟨⟨hu, le_antisymm (by linarith)
    (optVal_le_of_mem hScomp _ hu)⟩, heq⟩, fun ⟨⟨hu, heq'⟩, heq⟩ ↦ ⟨hu, by linarith, heq⟩⟩
/-- **Exactness at $\epsilon = 0$ (`sec/app.tex:63`)**: $\hat{L}_d(P; D, 0) = \hat{L}_d(P; D)$. -/
theorem relaxedEmpDistLoss_zero (hSne : P_poly.carrier.Nonempty)
    (hScomp : IsCompact P_poly.carrier) :
    relaxedEmpDistLoss P_poly D P 0 = empDistLoss P_poly.carrier P D := by
  rw [relaxedEmpDistLoss_eq_sum_relaxedDistLoss hSne hScomp le_rfl, empDistLoss_def]
  exact congrArg List.sum
    (List.map_congr_left fun p _ ↦ relaxedDistLoss_zero hSne hScomp P p.1 p.2)
/-- Antitonicity of `relaxedDistLoss` in $\epsilon \ge 0$. -/
theorem relaxedDistLoss_antitone (hSne : P_poly.carrier.Nonempty)
    (hScomp : IsCompact P_poly.carrier) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (h₁₂ : ε₁ ≤ ε₂) :
    relaxedDistLoss P_poly P x w ε₂ ≤ relaxedDistLoss P_poly P x w ε₁ := by
  obtain ⟨w', hw', hgap, heq⟩ :=
    relaxedDistLoss_attained hSne hScomp (P := P) (x := x) (w := w) hε₁
  rw [heq, relaxedDistLoss_eq_primal hSne hScomp]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨w', hw', hgap.trans h₁₂, rfl⟩
/-- Antitonicity of `relaxedEmpDistLoss` in $\epsilon \ge 0$ (`sec/app.tex:65`). -/
theorem relaxedEmpDistLoss_antitone (hSne : P_poly.carrier.Nonempty)
    (hScomp : IsCompact P_poly.carrier) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (h₁₂ : ε₁ ≤ ε₂) :
    relaxedEmpDistLoss P_poly D P ε₂ ≤ relaxedEmpDistLoss P_poly D P ε₁ := by
  rw [relaxedEmpDistLoss_eq_sum_relaxedDistLoss hSne hScomp (hε₁.trans h₁₂),
    relaxedEmpDistLoss_eq_sum_relaxedDistLoss hSne hScomp hε₁,
    list_map_sum_eq_fin_sum, list_map_sum_eq_fin_sum]
  exact Finset.sum_le_sum fun i _ ↦ relaxedDistLoss_antitone hSne hScomp hε₁ h₁₂
private lemma relaxedDistLoss_sub_le_aux (hSne : P_poly.carrier.Nonempty)
    (hScomp : IsCompact P_poly.carrier) (P₁ P₂ : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin n)) (hε : 0 < ε) :
    relaxedDistLoss P_poly P₂ x w ε - relaxedDistLoss P_poly P₁ x w ε ≤
      (Metric.diam P_poly.carrier ^ 2 / ε) * ‖x‖ * ‖P₁ - P₂‖ := by
  let c₁ := P₁.toEuclideanLin x; let c₂ := P₂.toEuclideanLin x
  let D_S := Metric.diam P_poly.carrier; have hD_nn : 0 ≤ D_S := Metric.diam_nonneg
  obtain ⟨w₁, hw₁, hgap₁, heq₁⟩ :=
    relaxedDistLoss_attained hSne hScomp (P := P₁) (x := x) (w := w) hε.le
  change ⟪c₁, w₁⟫_ℝ - optVal P_poly.carrier c₁ ≤ ε at hgap₁
  obtain ⟨w₂, hw₂⟩ := optSet_nonempty hSne hScomp c₂
  obtain ⟨u₁, hu₁⟩ := optSet_nonempty hSne hScomp c₁
  have hw₂_val := ((mem_optSet_iff_optVal hSne hScomp).mp hw₂).2
  have hu₁_val := ((mem_optSet_iff_optVal hSne hScomp).mp hu₁).2
  have hdiam : ‖w₁ - w₂‖ ≤ D_S :=
    dist_eq_norm w₁ w₂ ▸ Metric.dist_le_diam_of_mem hScomp.isBounded hw₁ (optSet_subset c₂ hw₂)
  have hgap₂ : ⟪c₂, w₁⟫_ℝ - optVal P_poly.carrier c₂ ≤ D_S * ‖c₁ - c₂‖ + ε := by
    have hc₁_w₂ := (mem_optSet_iff.mp hu₁).2 w₂ (optSet_subset c₂ hw₂)
    have hc_diff : ⟪c₂ - c₁, w₁ - w₂⟫_ℝ ≤ D_S * ‖c₁ - c₂‖ := (real_inner_le_norm _ _).trans <| by
      rw [norm_sub_rev c₂ c₁, mul_comm]; exact mul_le_mul_of_nonneg_right hdiam (norm_nonneg _)
    rw [show ⟪c₂, w₁⟫_ℝ - optVal P_poly.carrier c₂ =
        ⟪c₂ - c₁, w₁ - w₂⟫_ℝ + (⟪c₁, w₁⟫_ℝ - ⟪c₁, w₂⟫_ℝ) by
      rw [← hw₂_val, inner_sub_left, inner_sub_right, inner_sub_right]; ring]
    linarith
  let denom : ℝ := ε + D_S * ‖c₁ - c₂‖; have hdenom_pos : 0 < denom := by positivity
  let t : ℝ := (D_S * ‖c₁ - c₂‖) / denom; have ht_nn : 0 ≤ t := by positivity
  let w' : EuclideanSpace ℝ (Fin n) := (1 - t) • w₁ + t • w₂
  have hw'_mem : w' ∈ P_poly.carrier := P_poly.convex_carrier hw₁ (optSet_subset c₂ hw₂)
    (sub_nonneg.mpr ((div_le_one hdenom_pos).mpr (by linarith))) ht_nn (by ring)
  have hw'_gap : ⟪c₂, w'⟫_ℝ - optVal P_poly.carrier c₂ ≤ ε := by
    have h1mt : 1 - t = ε / denom := by dsimp [t, denom]; field_simp [hdenom_pos.ne']; ring
    rw [show ⟪c₂, w'⟫_ℝ - optVal P_poly.carrier c₂ =
        (ε / denom) * (⟪c₂, w₁⟫_ℝ - optVal P_poly.carrier c₂) by
      rw [← h1mt]; dsimp [w']; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        hw₂_val]; ring, div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]; nlinarith [hgap₂, hε.le]
  have hw'_dist : ‖w' - w₁‖ ≤ (D_S ^ 2 / ε) * ‖c₁ - c₂‖ := by
    rw [show w' - w₁ = t • (w₂ - w₁) by dsimp [w']; rw [sub_smul, one_smul, smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg ht_nn, norm_sub_rev w₂ w₁]
    exact (mul_le_mul (div_le_div_of_nonneg_left (by positivity) hε
      (by linarith [mul_nonneg hD_nn (norm_nonneg (c₁ - c₂))])) hdiam (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hle_P₂ : relaxedDistLoss P_poly P₂ x w ε ≤ ‖w' - w‖ := by
    rw [relaxedDistLoss_eq_primal hSne hScomp]
    exact csInf_le ⟨0, fun _ ⟨_, _, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨w', hw'_mem, hw'_gap, rfl⟩
  have htri : ‖w' - w‖ ≤ ‖w' - w₁‖ + ‖w₁ - w‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (w' - w₁) (w₁ - w)
  have hc_bound : ‖c₁ - c₂‖ ≤ ‖x‖ * ‖P₁ - P₂‖ := by
    rw [show c₁ - c₂ = (P₁ - P₂).toEuclideanLin x by simp [c₁, c₂, map_sub], mul_comm]
    exact norm_toEuclideanLin_le_frobenius (P₁ - P₂) x
  have hscale := mul_le_mul_of_nonneg_left hc_bound (by positivity : 0 ≤ D_S ^ 2 / ε)
  rw [← mul_assoc] at hscale; linarith
/-- **Global Lipschitz bound on `relaxedDistLoss` in `P` for `ε > 0` (`sec/app.tex:63`)**. -/
theorem abs_relaxedDistLoss_sub_le (hSne : P_poly.carrier.Nonempty)
    (hScomp : IsCompact P_poly.carrier) (hε : 0 < ε) :
    |relaxedDistLoss P_poly P₁ x w ε - relaxedDistLoss P_poly P₂ x w ε| ≤
      (Metric.diam P_poly.carrier ^ 2 / ε) * ‖x‖ * ‖P₁ - P₂‖ :=
  abs_sub_le_iff.mpr ⟨norm_sub_rev P₁ P₂ ▸ relaxedDistLoss_sub_le_aux hSne hScomp P₂ P₁ x w hε,
    relaxedDistLoss_sub_le_aux hSne hScomp P₁ P₂ x w hε⟩
/-- **Global Lipschitz bound on `relaxedEmpDistLoss` in `P` for `ε > 0`**. -/
theorem abs_relaxedEmpDistLoss_sub_le (hSne : P_poly.carrier.Nonempty)
    (hScomp : IsCompact P_poly.carrier) (hε : 0 < ε) :
    |relaxedEmpDistLoss P_poly D P₁ ε - relaxedEmpDistLoss P_poly D P₂ ε| ≤
      ((Metric.diam P_poly.carrier ^ 2 / ε) * ∑ i : Fin D.length, ‖D[i].1‖) * ‖P₁ - P₂‖ := by
  rw [relaxedEmpDistLoss_eq_sum_relaxedDistLoss hSne hScomp hε.le,
    relaxedEmpDistLoss_eq_sum_relaxedDistLoss hSne hScomp hε.le,
    list_map_sum_eq_fin_sum, list_map_sum_eq_fin_sum, ← Finset.sum_sub_distrib]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ abs_relaxedDistLoss_sub_le hSne hScomp hε)).trans_eq <| by
      simp only [Finset.mul_sum, ← Finset.sum_mul]
/-- **Continuity of `relaxedEmpDistLoss` in `P` for `ε > 0` (`sec/app.tex:63`)**. -/
theorem continuous_relaxedEmpDistLoss (hSne : P_poly.carrier.Nonempty)
    (hScomp : IsCompact P_poly.carrier) (hε : 0 < ε) :
    Continuous (fun P : Matrix (Fin n) (Fin d) ℝ ↦ relaxedEmpDistLoss P_poly D P ε) := by
  rw [continuous_iff_continuousAt]; intro P₀
  let C : ℝ := (Metric.diam P_poly.carrier ^ 2 / ε) * ∑ i : Fin D.length, ‖D[i].1‖
  have hsq : Tendsto (fun P : Matrix (Fin n) (Fin d) ℝ ↦
      ∑ i : Fin n, ∑ j : Fin d, (P i j - P₀ i j) ^ 2) (𝓝 P₀) (𝓝 0) := by
    have hentry : ∀ (i : Fin n) (j : Fin d),
        Tendsto (fun P : Matrix (Fin n) (Fin d) ℝ ↦ (P i j - P₀ i j) ^ 2) (𝓝 P₀) (𝓝 0) :=
      fun i j ↦ by
        have hc : Continuous (fun P : Matrix (Fin n) (Fin d) ℝ ↦ (P i j - P₀ i j) ^ 2) :=
          (((evalEntryCLM i j).continuous.sub (continuous_const (y := P₀ i j))).pow 2)
        simpa using hc.tendsto P₀
    simpa using tendsto_fin_sum fun i ↦ tendsto_fin_sum fun j ↦ hentry i j
  have hnorm_t : Tendsto (fun P : Matrix (Fin n) (Fin d) ℝ ↦ C * ‖P - P₀‖) (𝓝 P₀) (𝓝 0) := by
    have hnorm_eq : ∀ A : Matrix (Fin n) (Fin d) ℝ,
        ‖A‖ = √(∑ i : Fin n, ∑ j : Fin d, A i j ^ 2) := fun A ↦ by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; simp [Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm_eq, Matrix.sub_apply]; simpa using (tendsto_const_nhds (x := C)).mul hsq.sqrt
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  filter_upwards [(Metric.tendsto_nhds.mp hnorm_t) δ hδ] with P hP
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (norm_nonneg _))] at hP
  exact (abs_relaxedEmpDistLoss_sub_le hSne hScomp hε).trans_lt hP
/-- Single-sample $\epsilon \downarrow 0$ convergence of `relaxedDistLoss` to `distLoss`. -/
theorem tendsto_relaxedDistLoss_at_zero (hSne : P_poly.carrier.Nonempty)
    (hScomp : IsCompact P_poly.carrier) :
    Tendsto (fun ε ↦ relaxedDistLoss P_poly P x w ε) (𝓝[>] 0)
      (𝓝 (distLoss P_poly.carrier P x w)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro δ hδ; by_contra hnot; push Not at hnot
  have hex : ∀ k : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < (k + 1 : ℝ)⁻¹ ∧
      relaxedDistLoss P_poly P x w ε ≤ distLoss P_poly.carrier P x w - δ := fun k ↦ by
    obtain ⟨ε, hε_pos, hε_lt, hε_ge⟩ := hnot (k + 1 : ℝ)⁻¹ (by positivity)
    have hε0 : 0 < ε := mem_Ioi.mp hε_pos
    have hle := (relaxedDistLoss_antitone hSne hScomp le_rfl hε0.le).trans_eq
      (relaxedDistLoss_zero hSne hScomp P x w)
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hε_lt
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hε_ge
    exact ⟨ε, hε0, hε_lt, by linarith⟩
  choose ε hε_pos hε_lt hε_gap using hex
  choose wk hwk_mem hwk_gap hwk_eq using
    fun k ↦ relaxedDistLoss_attained hSne hScomp (P := P) (x := x) (w := w) (hε_pos k).le
  obtain ⟨w_lim, hw_lim_mem, φ, hφ_mono, hφ_tendsto⟩ := hScomp.tendsto_subseq hwk_mem
  have hε_tendsto : Tendsto (ε ∘ φ) atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      hφ_mono.tendsto_atTop |>.atTop_add tendsto_const_nhds))
    (Eventually.of_forall fun k ↦ (hε_pos (φ k)).le)
    (Eventually.of_forall fun k ↦ (hε_lt (φ k)).le)
  have hgap_lim := le_of_tendsto_of_tendsto (((continuous_const.inner continuous_id).sub
    continuous_const).continuousAt.tendsto.comp hφ_tendsto) hε_tendsto
    (Eventually.of_forall fun k ↦ hwk_gap (φ k))
  dsimp only [Pi.sub_apply, id_eq] at hgap_lim
  have hw_opt : w_lim ∈ optSet P_poly.carrier (P.toEuclideanLin x) :=
    (mem_optSet_iff_optVal hSne hScomp).mpr
      ⟨hw_lim_mem, le_antisymm (by linarith) (optVal_le_of_mem hScomp _ hw_lim_mem)⟩
  have hnorm_lim := le_of_tendsto ((continuous_id.sub continuous_const).norm.continuousAt.tendsto
    |>.comp hφ_tendsto) (Eventually.of_forall fun k ↦ (hwk_eq (φ k)).symm.trans_le (hε_gap (φ k)))
  dsimp only [Pi.sub_apply, id_eq] at hnorm_lim
  have hdist_le : distLoss P_poly.carrier P x w ≤ ‖w_lim - w‖ := by
    rw [distLoss_def]
    exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨w_lim, hw_opt, rfl⟩
  linarith
/-- Monotone $\epsilon \downarrow 0$ convergence of `relaxedEmpDistLoss` (`sec/app.tex:65`). -/
theorem tendsto_relaxedEmpDistLoss_at_zero (hSne : P_poly.carrier.Nonempty)
    (hScomp : IsCompact P_poly.carrier) :
    Tendsto (fun ε ↦ relaxedEmpDistLoss P_poly D P ε) (𝓝[>] 0)
      (𝓝 (empDistLoss P_poly.carrier P D)) := by
  have hev : (fun ε ↦ relaxedEmpDistLoss P_poly D P ε) =ᶠ[𝓝[>] 0]
      (fun ε ↦ ∑ i : Fin D.length, relaxedDistLoss P_poly P D[i].1 D[i].2 ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [relaxedEmpDistLoss_eq_sum_relaxedDistLoss hSne hScomp (mem_Ioi.mp hε).le,
      list_map_sum_eq_fin_sum]
  rw [tendsto_congr' hev, empDistLoss_def, list_map_sum_eq_fin_sum]
  exact tendsto_fin_sum fun i ↦ tendsto_relaxedDistLoss_at_zero hSne hScomp
private lemma continuous_optVal_of_isCompact (hSne : S.Nonempty) (hS : IsCompact S) :
    Continuous (optVal S) := by
  obtain ⟨R, hR⟩ := hS.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hR_norm : ∀ u ∈ S, ‖u‖ ≤ R := fun u hu ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hu
  have hR0 : 0 ≤ R := let ⟨u, hu⟩ := hSne; (norm_nonneg u).trans (hR_norm u hu)
  have haux : ∀ a b : EuclideanSpace ℝ (Fin n), optVal S a - optVal S b ≤ R * ‖a - b‖ := by
    intro a b; obtain ⟨u, hu⟩ := optSet_nonempty hSne hS b
    have hdiff : ⟪a - b, u⟫_ℝ ≤ R * ‖a - b‖ := (real_inner_le_norm _ _).trans <| by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hR_norm u (optSet_subset b hu)) (norm_nonneg _)
    rw [inner_sub_left] at hdiff; have ha := optVal_le_of_mem hS a (optSet_subset b hu)
    have hb := ((mem_optSet_iff_optVal hSne hS).mp hu).2; linarith
  rw [Metric.continuous_iff]; intro c₀ δ hδ
  refine ⟨δ / (R + 1), div_pos hδ (by positivity), fun c hc ↦ ?_⟩
  rw [Real.dist_eq]; rw [dist_eq_norm] at hc
  have habs : |optVal S c - optVal S c₀| ≤ R * ‖c - c₀‖ :=
    abs_sub_le_iff.mpr ⟨haux c c₀, norm_sub_rev c c₀ ▸ haux c₀ c⟩
  exact (habs.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))).trans_lt
    ((mul_lt_mul_of_pos_left hc (by positivity)).trans_eq (mul_div_cancel₀ δ (by positivity)))
/-- **Accumulation point of relaxed minimizers (`sec/app.tex:66-67`)**. -/
theorem clusterPoint_minimizers_relaxedEmpDistLoss (hSne : P_poly.carrier.Nonempty)
    (hScomp : IsCompact P_poly.carrier) {K : Set (Matrix (Fin n) (Fin d) ℝ)} (hK : IsCompact K)
    {ε : ℕ → ℝ} (hε_nonneg : ∀ k, 0 ≤ ε k) (hε_tendsto : Tendsto ε atTop (𝓝 0))
    {P_seq : ℕ → Matrix (Fin n) (Fin d) ℝ} {P_lim : Matrix (Fin n) (Fin d) ℝ}
    (hP_mem : ∀ k, P_seq k ∈ K)
    (hP_min : ∀ k, IsMinOn (fun Q ↦ relaxedEmpDistLoss P_poly D Q (ε k)) K (P_seq k))
    (hP_lim : Tendsto P_seq atTop (𝓝 P_lim)) :
    P_lim ∈ K ∧ IsMinOn (fun Q ↦ empDistLoss P_poly.carrier Q D) K P_lim := by
  refine ⟨hK.isClosed.mem_of_tendsto hP_lim (Eventually.of_forall hP_mem), fun Q hQ ↦ ?_⟩
  choose wk hwk_mem hwk_gap hwk_eq using fun (k : ℕ) (i : Fin D.length) ↦
    relaxedDistLoss_attained hSne hScomp (P := P_seq k) (x := D[i].1) (w := D[i].2) (hε_nonneg k)
  obtain ⟨w_lim, hw_lim_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_univ_pi fun _ : Fin D.length ↦ hScomp).tendsto_subseq fun k i _ ↦ hwk_mem k i
  have hoptVal_cont := continuous_optVal_of_isCompact hSne hScomp
  have hw_opt : ∀ i : Fin D.length,
      w_lim i ∈ optSet P_poly.carrier (P_lim.toEuclideanLin D[i].1) := fun i ↦ by
    have hPi := (evalMatrixCLM D[i].1).continuous.continuousAt.tendsto.comp
      (hP_lim.comp hφ_mono.tendsto_atTop)
    have hwi := (continuous_apply i).continuousAt.tendsto.comp hφ_tendsto
    have hgap_le := le_of_tendsto_of_tendsto
      ((hPi.inner hwi).sub (hoptVal_cont.continuousAt.tendsto.comp hPi))
      (hε_tendsto.comp hφ_mono.tendsto_atTop) (Eventually.of_forall fun k ↦ hwk_gap (φ k) i)
    change ⟪P_lim.toEuclideanLin D[i].1, w_lim i⟫_ℝ -
      optVal P_poly.carrier (P_lim.toEuclideanLin D[i].1) ≤ 0 at hgap_le
    exact (mem_optSet_iff_optVal hSne hScomp).mpr ⟨hw_lim_mem i (Set.mem_univ i),
      le_antisymm (by linarith) (optVal_le_of_mem hScomp _ (hw_lim_mem i (Set.mem_univ i)))⟩
  have hsum_lim : Tendsto (fun k ↦ relaxedEmpDistLoss P_poly D (P_seq (φ k)) (ε (φ k))) atTop
      (𝓝 (∑ i : Fin D.length, ‖w_lim i - D[i].2‖)) := by
    have heq_fn : (fun k ↦ relaxedEmpDistLoss P_poly D (P_seq (φ k)) (ε (φ k))) =
        fun k ↦ ∑ i : Fin D.length, ‖wk (φ k) i - D[i].2‖ := by
      ext k; rw [relaxedEmpDistLoss_eq_sum_relaxedDistLoss hSne hScomp (hε_nonneg (φ k)),
        list_map_sum_eq_fin_sum]; exact Finset.sum_congr rfl fun i _ ↦ hwk_eq (φ k) i
    rw [heq_fn]; exact tendsto_fin_sum fun i ↦ (continuous_id.sub continuous_const).norm
      |>.continuousAt.tendsto.comp ((continuous_apply i).continuousAt.tendsto.comp hφ_tendsto)
  have hlim_le := le_of_tendsto hsum_lim (Eventually.of_forall fun k ↦
    (hP_min (φ k) hQ).trans ((relaxedEmpDistLoss_antitone hSne hScomp le_rfl
      (hε_nonneg (φ k))).trans_eq (relaxedEmpDistLoss_zero hSne hScomp)))
  have hPlim_le : empDistLoss P_poly.carrier P_lim D ≤
      ∑ i : Fin D.length, ‖w_lim i - D[i].2‖ := by
    rw [empDistLoss_def, list_map_sum_eq_fin_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [distLoss_def]
    exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨w_lim i, hw_opt i, rfl⟩
  exact hPlim_le.trans hlim_le
end DistanceLoss

/-! ### Section 3: CaVE loss, sphere reformulation, consensus, ADMM, and gradients -/

section CaveLoss
variable {n d m : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} {P_poly : LinearPolytope n m}
  {P : Matrix (Fin n) (Fin d) ℝ} {x : EuclideanSpace ℝ (Fin d)} {w : EuclideanSpace ℝ (Fin n)}
  {D : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))}

/-- Pointwise CaVE loss (`eq:loss`, `sec/app.tex:70-76`). -/
noncomputable def caveLoss (S : Set (EuclideanSpace ℝ (Fin n))) (P : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if P.toEuclideanLin x = 0 then 0
  else 1 - Real.cos (angularDistToCone (P.toEuclideanLin x) (normalConeVertex S w))
theorem caveLoss_def : caveLoss S P x w = if P.toEuclideanLin x = 0 then 0
    else 1 - Real.cos (angularDistToCone (P.toEuclideanLin x) (normalConeVertex S w)) := (rfl)
/-- Empirical CaVE loss $L_C(P; D) = \frac{1}{|D|} \sum_{(x_i, w_i) \in D} L_C(P, x_i, w_i)$
(`sec/app.tex:78-80`). -/
noncomputable def empCaveLoss (S : Set (EuclideanSpace ℝ (Fin n))) (P : Matrix (Fin n) (Fin d) ℝ)
    (D : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))) : ℝ :=
  (D.length : ℝ)⁻¹ * (D.map (fun p ↦ caveLoss S P p.1 p.2)).sum
theorem empCaveLoss_def :
    empCaveLoss S P D = (D.length : ℝ)⁻¹ * (D.map (fun p ↦ caveLoss S P p.1 p.2)).sum := (rfl)
/-- Nonnegativity of `caveLoss`. -/
theorem caveLoss_nonneg : 0 ≤ caveLoss S P x w := by
  rw [caveLoss_def]; split_ifs
  · exact le_rfl
  · linarith [Real.cos_le_one (angularDistToCone (P.toEuclideanLin x) (normalConeVertex S w))]
/-- Nonnegativity of `empCaveLoss`. -/
theorem empCaveLoss_nonneg : 0 ≤ empCaveLoss S P D :=
  mul_nonneg (by positivity) (list_map_sum_nonneg fun _ _ ↦ caveLoss_nonneg)
/-- Weighted sum of active outward facet normals $\sum_{i \in I_w} \lambda_i a_i$ at `w`. -/
noncomputable def activeRowSum (P_poly : LinearPolytope n m) (w : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  ∑ i ∈ activeFacets P_poly w, lam i • P_poly.rowVec i
theorem activeRowSum_def {lam : EuclideanSpace ℝ (Fin m)} :
    activeRowSum P_poly w lam = ∑ i ∈ activeFacets P_poly w, lam i • P_poly.rowVec i := (rfl)
/-- Dual sphere constraint set $\Lambda(w)$ (`sec/app.tex:118`). -/
def activeNormalWeights (P_poly : LinearPolytope n m) (w : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {lam | (∀ i, 0 ≤ lam i) ∧ (∀ i ∉ activeFacets P_poly w, lam i = 0) ∧
    ‖activeRowSum P_poly w lam‖ = 1}
theorem activeNormalWeights_def : activeNormalWeights P_poly w = {lam | (∀ i, 0 ≤ lam i) ∧
    (∀ i ∉ activeFacets P_poly w, lam i = 0) ∧ ‖activeRowSum P_poly w lam‖ = 1} := (rfl)
@[simp, grind =]
theorem mem_activeNormalWeights_iff {lam : EuclideanSpace ℝ (Fin m)} :
    lam ∈ activeNormalWeights P_poly w ↔ (∀ i, 0 ≤ lam i) ∧
      (∀ i ∉ activeFacets P_poly w, lam i = 0) ∧ ‖activeRowSum P_poly w lam‖ = 1 := Iff.rfl
/-- Single-sample CaVE objective summand (`sec/app.tex:89, 100`), zeroed when `P x = 0`. -/
noncomputable def caveAngularTerm (P_poly : LinearPolytope n m) (w : EuclideanSpace ℝ (Fin n))
    (P : Matrix (Fin n) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d))
    (lam : EuclideanSpace ℝ (Fin m)) : ℝ := if P.toEuclideanLin x = 0 then 0
  else 1 + ⟪activeRowSum P_poly w lam, P.toEuclideanLin x⟫_ℝ / ‖P.toEuclideanLin x‖
theorem caveAngularTerm_def {lam : EuclideanSpace ℝ (Fin m)} :
    caveAngularTerm P_poly w P x lam = if P.toEuclideanLin x = 0 then 0
      else 1 + ⟪activeRowSum P_poly w lam, P.toEuclideanLin x⟫_ℝ / ‖P.toEuclideanLin x‖ := (rfl)
/-- Admissible normalized bounded predictor set $\{P : \sum_{i,j} P_{ij} = 1,\; |P_{ij}| \le C\}$
(`sec/app.tex:96-97`). -/
def caveMatrixConstraint (n d : ℕ) (C : ℝ) : Set (Matrix (Fin n) (Fin d) ℝ) :=
  {P | (∑ i : Fin n, ∑ j : Fin d, P i j = 1) ∧ ∀ (i : Fin n) (j : Fin d), |P i j| ≤ C}
theorem caveMatrixConstraint_def {C : ℝ} : caveMatrixConstraint n d C =
    {P | (∑ i : Fin n, ∑ j : Fin d, P i j = 1) ∧ ∀ (i : Fin n) (j : Fin d), |P i j| ≤ C} := (rfl)
@[simp, grind =]
theorem mem_caveMatrixConstraint_iff {C : ℝ} : P ∈ caveMatrixConstraint n d C ↔
    (∑ i : Fin n, ∑ j : Fin d, P i j = 1) ∧ ∀ (i : Fin n) (j : Fin d), |P i j| ≤ C := Iff.rfl
/-- Single-matrix CaVE objective (`eq:loss-reformulation1`, `sec/app.tex:94`). -/
noncomputable def caveSingleObj (P_poly : LinearPolytope n m)
    (D : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)))
    (P : Matrix (Fin n) (Fin d) ℝ) (lam : Fin D.length → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (D.length : ℝ)⁻¹ * ∑ i : Fin D.length, caveAngularTerm P_poly D[i].2 P D[i].1 (lam i)
theorem caveSingleObj_def {lam : Fin D.length → EuclideanSpace ℝ (Fin m)} :
    caveSingleObj P_poly D P lam = (D.length : ℝ)⁻¹ *
      ∑ i : Fin D.length, caveAngularTerm P_poly D[i].2 P D[i].1 (lam i) := (rfl)
/-- Consensus CaVE objective with local matrices `P_loc` (`eq:loss-reformulation2`). -/
noncomputable def caveConsensusObj (P_poly : LinearPolytope n m)
    (D : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n)))
    (P_loc : Fin D.length → Matrix (Fin n) (Fin d) ℝ)
    (lam : Fin D.length → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (D.length : ℝ)⁻¹ * ∑ i : Fin D.length, caveAngularTerm P_poly D[i].2 (P_loc i) D[i].1 (lam i)
theorem caveConsensusObj_def {P_loc : Fin D.length → Matrix (Fin n) (Fin d) ℝ}
    {lam : Fin D.length → EuclideanSpace ℝ (Fin m)} :
    caveConsensusObj P_poly D P_loc lam = (D.length : ℝ)⁻¹ *
      ∑ i : Fin D.length, caveAngularTerm P_poly D[i].2 (P_loc i) D[i].1 (lam i) := (rfl)
/-- Single-observation augmented Lagrangian summand (`sec/app.tex:114-118`). -/
noncomputable def caveAugLagSummand (P_poly : LinearPolytope n m) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (P_i : Matrix (Fin n) (Fin d) ℝ) (lam_i : EuclideanSpace ℝ (Fin m))
    (P_a μ_i : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  (N : ℝ)⁻¹ * caveAngularTerm P_poly w P_i x lam_i +
    ⟪μ_i, P_i - P_a⟫_ℝ + (ρ / 2) * ‖P_i - P_a‖ ^ 2
theorem caveAugLagSummand_def {N : ℕ} {ρ : ℝ} {P_i P_a μ_i : Matrix (Fin n) (Fin d) ℝ}
    {lam_i : EuclideanSpace ℝ (Fin m)} : caveAugLagSummand P_poly N x w ρ P_i lam_i P_a μ_i =
      (N : ℝ)⁻¹ * caveAngularTerm P_poly w P_i x lam_i +
        ⟪μ_i, P_i - P_a⟫_ℝ + (ρ / 2) * ‖P_i - P_a‖ ^ 2 := (rfl)
/-- Full augmented Lagrangian $L_\rho(\{P_i\}, \{\lambda_i\}, P^a, \{\mu_i\})$
(`sec/app.tex:114-116`). -/
noncomputable def caveAugLag (P_poly : LinearPolytope n m)
    (D : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))) (ρ : ℝ)
    (P_loc : Fin D.length → Matrix (Fin n) (Fin d) ℝ)
    (lam : Fin D.length → EuclideanSpace ℝ (Fin m))
    (P_a : Matrix (Fin n) (Fin d) ℝ) (μ : Fin D.length → Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin D.length,
    caveAugLagSummand P_poly D.length D[i].1 D[i].2 ρ (P_loc i) (lam i) P_a (μ i)
theorem caveAugLag_def {ρ : ℝ} {P_loc μ : Fin D.length → Matrix (Fin n) (Fin d) ℝ}
    {lam : Fin D.length → EuclideanSpace ℝ (Fin m)} {P_a : Matrix (Fin n) (Fin d) ℝ} :
    caveAugLag P_poly D ρ P_loc lam P_a μ = ∑ i : Fin D.length,
      caveAugLagSummand P_poly D.length D[i].1 D[i].2 ρ (P_loc i) (lam i) P_a (μ i) := (rfl)
/-- Active-facet matrix-vector product $A_{I_w} u$ embedded into `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def caveActiveMatVec (P_poly : LinearPolytope n m)
    (w u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j : Fin m ↦ if j ∈ activeFacets P_poly w then ⟪P_poly.rowVec j, u⟫_ℝ else 0)
theorem caveActiveMatVec_def {u : EuclideanSpace ℝ (Fin n)} :
    caveActiveMatVec P_poly w u = WithLp.toLp 2
      (fun j : Fin m ↦ if j ∈ activeFacets P_poly w then ⟪P_poly.rowVec j, u⟫_ℝ else 0) := (rfl)
/-- One exact ADMM iteration (`algo:ADMM`, `sec/app.tex:125-131`). -/
def IsADMMStep (P_poly : LinearPolytope n m)
    (D : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))) (C ρ : ℝ)
    (P_loc P_loc' : Fin D.length → Matrix (Fin n) (Fin d) ℝ)
    (lam lam' : Fin D.length → EuclideanSpace ℝ (Fin m))
    (μ μ' : Fin D.length → Matrix (Fin n) (Fin d) ℝ) (P_a' : Matrix (Fin n) (Fin d) ℝ) : Prop :=
  P_a' ∈ caveMatrixConstraint n d C ∧
  IsMinOn (fun P ↦ caveAugLag P_poly D ρ P_loc lam P μ) (caveMatrixConstraint n d C) P_a' ∧
  ∀ i : Fin D.length, lam' i ∈ activeNormalWeights P_poly D[i].2 ∧
    IsMinOn (fun l ↦ caveAugLagSummand P_poly D.length D[i].1 D[i].2 ρ (P_loc i) l P_a' (μ i))
      (activeNormalWeights P_poly D[i].2) (lam' i) ∧
    (∀ Q, caveAugLagSummand P_poly D.length D[i].1 D[i].2 ρ (P_loc' i) (lam' i) P_a' (μ i) ≤
      caveAugLagSummand P_poly D.length D[i].1 D[i].2 ρ Q (lam' i) P_a' (μ i)) ∧
    μ' i = μ i + ρ • (P_loc' i - P_a')
theorem isADMMStep_def {C ρ : ℝ} {P_loc P_loc' μ μ' : Fin D.length → Matrix (Fin n) (Fin d) ℝ}
    {lam lam' : Fin D.length → EuclideanSpace ℝ (Fin m)} {P_a' : Matrix (Fin n) (Fin d) ℝ} :
    IsADMMStep P_poly D C ρ P_loc P_loc' lam lam' μ μ' P_a' =
      (P_a' ∈ caveMatrixConstraint n d C ∧
      IsMinOn (fun P ↦ caveAugLag P_poly D ρ P_loc lam P μ) (caveMatrixConstraint n d C) P_a' ∧
      ∀ i : Fin D.length, lam' i ∈ activeNormalWeights P_poly D[i].2 ∧
        IsMinOn (fun l ↦ caveAugLagSummand P_poly D.length D[i].1 D[i].2 ρ
          (P_loc i) l P_a' (μ i)) (activeNormalWeights P_poly D[i].2) (lam' i) ∧
        (∀ Q, caveAugLagSummand P_poly D.length D[i].1 D[i].2 ρ (P_loc' i) (lam' i) P_a' (μ i) ≤
          caveAugLagSummand P_poly D.length D[i].1 D[i].2 ρ Q (lam' i) P_a' (μ i)) ∧
        μ' i = μ i + ρ • (P_loc' i - P_a')) := (rfl)
/-- First-order projected-gradient ADMM update (`sec/app.tex:138-146`). -/
def IsADMMGradStep (P_poly : LinearPolytope n m)
    (D : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin n))) (C ρ α β : ℝ)
    (P_loc P_loc' : Fin D.length → Matrix (Fin n) (Fin d) ℝ)
    (lam lam' : Fin D.length → EuclideanSpace ℝ (Fin m))
    (μ μ' : Fin D.length → Matrix (Fin n) (Fin d) ℝ) (P_a' : Matrix (Fin n) (Fin d) ℝ) : Prop :=
  P_a' ∈ caveMatrixConstraint n d C ∧
  IsMinOn (fun P ↦ caveAugLag P_poly D ρ P_loc lam P μ) (caveMatrixConstraint n d C) P_a' ∧
  ∀ i : Fin D.length,
    let u := (P_loc i).toEuclideanLin D[i].1; let v := activeRowSum P_poly D[i].2 (lam' i)
    let g_lam := (α / (D.length : ℝ)) • ‖u‖⁻¹ • caveActiveMatVec P_poly D[i].2 u
    let g_P := Matrix.vecMulVec (((1 / (D.length : ℝ)) • ((1 / ‖u‖) • v -
      (⟪v, u⟫_ℝ / ‖u‖ ^ 3) • u)).ofLp) D[i].1.ofLp + μ i + ρ • (P_loc i - P_a')
    u ≠ 0 ∧ lam' i ∈ activeNormalWeights P_poly D[i].2 ∧
    IsMinOn (fun l ↦ ‖(lam i - g_lam) - l‖) (activeNormalWeights P_poly D[i].2) (lam' i) ∧
    P_loc' i = P_loc i - β • g_P ∧ μ' i = μ i + ρ • (P_loc' i - P_a')
theorem isADMMGradStep_def {C ρ α β : ℝ}
    {P_loc P_loc' μ μ' : Fin D.length → Matrix (Fin n) (Fin d) ℝ}
    {lam lam' : Fin D.length → EuclideanSpace ℝ (Fin m)} {P_a' : Matrix (Fin n) (Fin d) ℝ} :
    IsADMMGradStep P_poly D C ρ α β P_loc P_loc' lam lam' μ μ' P_a' =
      (P_a' ∈ caveMatrixConstraint n d C ∧
      IsMinOn (fun P ↦ caveAugLag P_poly D ρ P_loc lam P μ) (caveMatrixConstraint n d C) P_a' ∧
      ∀ i : Fin D.length,
        let u := (P_loc i).toEuclideanLin D[i].1; let v := activeRowSum P_poly D[i].2 (lam' i)
        let g_lam := (α / (D.length : ℝ)) • ‖u‖⁻¹ • caveActiveMatVec P_poly D[i].2 u
        let g_P := Matrix.vecMulVec (((1 / (D.length : ℝ)) • ((1 / ‖u‖) • v -
          (⟪v, u⟫_ℝ / ‖u‖ ^ 3) • u)).ofLp) D[i].1.ofLp + μ i + ρ • (P_loc i - P_a')
        u ≠ 0 ∧ lam' i ∈ activeNormalWeights P_poly D[i].2 ∧
        IsMinOn (fun l ↦ ‖(lam i - g_lam) - l‖) (activeNormalWeights P_poly D[i].2) (lam' i) ∧
        P_loc' i = P_loc i - β • g_P ∧ μ' i = μ i + ρ • (P_loc' i - P_a')) := (rfl)
/-- Continuous linear functional `B ↦ ⟪A, B⟫_ℝ` under the Frobenius inner product. -/
noncomputable def frobInnerCLM (A : Matrix (Fin n) (Fin d) ℝ) :
    Matrix (Fin n) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun B ↦ ⟪A, B⟫_ℝ, map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib],
    map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_assoc] }
theorem frobInnerCLM_def {A : Matrix (Fin n) (Fin d) ℝ} :
    frobInnerCLM A = LinearMap.toContinuousLinearMap
      { toFun := fun B ↦ ⟪A, B⟫_ℝ,
        map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib],
        map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_assoc] } := (rfl)
@[simp]
theorem frobInnerCLM_apply (A B : Matrix (Fin n) (Fin d) ℝ) : frobInnerCLM A B = ⟪A, B⟫_ℝ := by
  rw [frobInnerCLM_def]; rfl
private lemma neg_sum_rowVec_mem_cone (hw : w ∈ P_poly.carrier) (μ : Fin m → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) : -(∑ i ∈ activeFacets P_poly w, μ i • P_poly.rowVec i) ∈
      normalConeVertex P_poly.carrier w := by
  rw [mem_normalConeVertex_iff, mem_optSet_iff]; refine ⟨hw, fun y hy ↦ ?_⟩
  simp only [inner_neg_left, sum_inner, real_inner_smul_left, neg_le_neg_iff]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
    ((mem_activeFacets_iff.mp hi).symm ▸ P_poly.mem_carrier_iff.mp hy i) (hμ i)
private lemma exists_unit_normalConeVertex_min_angle (hP : IsIrredundantCompactPolytope P_poly)
    (hn : 1 ≤ n) {w c : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    ∃ uStar ∈ normalConeVertex P_poly.carrier w ∩ Metric.sphere 0 1,
      (∀ u ∈ normalConeVertex P_poly.carrier w ∩ Metric.sphere 0 1,
        1 - ⟪c, uStar⟫_ℝ / ‖c‖ ≤ 1 - ⟪c, u⟫_ℝ / ‖c‖) ∧
      angularDistToCone c (normalConeVertex P_poly.carrier w) =
        InnerProductGeometry.angle c uStar := by
  let u₀ : EuclideanSpace ℝ (Fin n) := ∑ i ∈ activeFacets P_poly w, P_poly.inwardNormal i
  have hu₀_cone : u₀ ∈ normalConeVertex P_poly.carrier w := by
    have heq : u₀ = -(∑ i ∈ activeFacets P_poly w, ‖P_poly.rowVec i‖⁻¹ • P_poly.rowVec i) := by
      dsimp [u₀]; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [P_poly.inwardNormal_def, neg_smul]
    exact heq ▸ neg_sum_rowVec_mem_cone (hP.vertices_subset_carrier hw) _
      fun _ ↦ inv_nonneg.mpr (norm_nonneg _)
  have hne : (normalConeVertex P_poly.carrier w ∩ Metric.sphere 0 1).Nonempty :=
    ⟨‖u₀‖⁻¹ • u₀, smul_mem_normalConeVertex (inv_nonneg.mpr (norm_nonneg _)) hu₀_cone, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
        (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr
        (sum_inwardNormal_activeFacets_ne_zero hP hn hw))]⟩
  have hcomp : IsCompact (normalConeVertex P_poly.carrier w ∩ Metric.sphere 0 1) :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).of_isClosed_subset
      ((normalConeVertex_isClosed P_poly.carrier w).inter Metric.isClosed_sphere)
      Set.inter_subset_right
  have hf_cont : ContinuousOn (fun u ↦ 1 - ⟪c, u⟫_ℝ / ‖c‖)
      (normalConeVertex P_poly.carrier w ∩ Metric.sphere 0 1) :=
    ((continuous_const (y := (1 : ℝ))).sub
      (((continuous_const (y := c)).inner continuous_id).div_const ‖c‖)).continuousOn
  obtain ⟨uStar, huStar_mem, huStar_min⟩ := hcomp.exists_isMinOn hne hf_cont
  have huStar_norm : ‖uStar‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using huStar_mem.2
  have huStar_ne : uStar ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at huStar_norm; norm_num at huStar_norm
  have hle_ang : ∀ u ∈ normalConeVertex P_poly.carrier w, u ≠ 0 →
      InnerProductGeometry.angle c uStar ≤ InnerProductGeometry.angle c u := fun u hu hu_ne ↦ by
    let u' : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • u
    have hu'_mem : u' ∈ normalConeVertex P_poly.carrier w ∩ Metric.sphere 0 1 :=
      ⟨smul_mem_normalConeVertex (inv_nonneg.mpr (norm_nonneg _)) hu, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
          (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]⟩
    have hmin0 : 1 - ⟪c, uStar⟫_ℝ / ‖c‖ ≤ 1 - ⟪c, u'⟫_ℝ / ‖c‖ := huStar_min hu'_mem
    have hmin' : 1 - ⟪c, uStar⟫_ℝ / ‖c‖ ≤ 1 - ⟪c, u⟫_ℝ / (‖c‖ * ‖u‖) := by
      simpa only [u', real_inner_smul_right, inv_mul_eq_div, div_div, mul_comm ‖u‖ ‖c‖] using hmin0
    exact (Real.strictAntiOn_cos.le_iff_ge
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩).mp <| by
        rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle, huStar_norm, mul_one]
        linarith
  refine ⟨uStar, huStar_mem, fun u hu ↦ huStar_min hu, le_antisymm
    (angularDistToCone_le_angle huStar_mem.1 huStar_ne) ?_⟩
  rw [angularDistToCone_def]; exact le_csInf ⟨_, uStar, huStar_mem.1, huStar_ne, rfl⟩
    fun _ ⟨u, hu, hu_ne, heq⟩ ↦ heq ▸ hle_ang u hu hu_ne
/-- Zero-loss characterization for `caveLoss` at a vertex `w ∈ hP.vertices` (`sec/app.tex:81`). -/
theorem caveLoss_eq_zero_iff (hP : IsIrredundantCompactPolytope P_poly)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    caveLoss P_poly.carrier P x w = 0 ↔ w ∈ optSet P_poly.carrier (P.toEuclideanLin x) := by
  rw [caveLoss_def]; by_cases hc : P.toEuclideanLin x = 0
  · simp only [hc, ↓reduceIte, optSet_zero, true_iff]; exact hP.vertices_subset_carrier hw
  · simp only [hc, ↓reduceIte]
    have hn : 1 ≤ n := by
      by_contra hlt
      obtain rfl : n = 0 := by omega
      exact hc (by ext j; exact Fin.elim0 j)
    obtain ⟨uStar, huStar_mem, _, hang⟩ :=
      exists_unit_normalConeVertex_min_angle hP hn (c := P.toEuclideanLin x) hw
    rw [hang, sub_eq_zero, eq_comm, ← mem_normalConeVertex_iff]
    refine ⟨fun hcos ↦ ?_, fun hcone ↦ ?_⟩
    · have hang0 : InnerProductGeometry.angle (P.toEuclideanLin x) uStar = 0 :=
        Real.strictAntiOn_cos.injOn ⟨InnerProductGeometry.angle_nonneg _ _,
          InnerProductGeometry.angle_le_pi _ _⟩ ⟨le_rfl, Real.pi_nonneg⟩
          (hcos.trans Real.cos_zero.symm)
      obtain ⟨_, r, hr, hr_eq⟩ := (InnerProductGeometry.angle_eq_zero_iff).mp hang0
      exact (show P.toEuclideanLin x = r⁻¹ • uStar by
        rw [hr_eq, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]) ▸
        smul_mem_normalConeVertex (inv_pos.mpr hr).le huStar_mem.1
    · have hle := angularDistToCone_le_angle (c := P.toEuclideanLin x) hcone hc
      rw [hang, InnerProductGeometry.angle_self hc] at hle
      rw [le_antisymm hle (InnerProductGeometry.angle_nonneg _ _), Real.cos_zero]
/-- Zero-loss characterization for `empCaveLoss` on vertices (`sec/app.tex:82-84`). -/
theorem empCaveLoss_eq_zero_iff (hP : IsIrredundantCompactPolytope P_poly)
    (hD : ∀ p ∈ D, p.2 ∈ hP.vertices) : empCaveLoss P_poly.carrier P D = 0 ↔
      ∀ p ∈ D, p.2 ∈ optSet P_poly.carrier (P.toEuclideanLin p.1) := by
  by_cases hnil : D = []
  · subst hnil; simp [empCaveLoss_def]
  · have hlen : (D.length : ℝ)⁻¹ ≠ 0 := by have := List.length_pos_of_ne_nil hnil; positivity
    rw [empCaveLoss_def, mul_eq_zero, or_iff_right hlen,
      list_map_sum_eq_zero_iff fun _ _ ↦ caveLoss_nonneg]
    exact forall₂_congr fun p hp ↦ caveLoss_eq_zero_iff hP (hD p hp)
/-- Empirical CaVE loss is an inverse feasibility loss (`eq:loss`, `sec/app.tex:82-85`). -/
theorem isInvFeasibilityLoss_empCaveLoss (hP : IsIrredundantCompactPolytope P_poly) :
    IsInvFeasibilityLoss (d := d) hP (fun P_a _ D ↦ empCaveLoss P_poly.carrier P_a D) := by
  rw [isInvFeasibilityLoss_def]
  intro _ D hD P_a hPa
  have hD_vert : ∀ p ∈ D, p.2 ∈ hP.vertices := fun p hp ↦ Finset.mem_coe.mp (hD p hp)
  refine ⟨empCaveLoss_nonneg, ?_⟩
  rw [empCaveLoss_eq_zero_iff hP hD_vert, mem_invFeasibleSet_iff]
  exact ⟨fun h ↦ ⟨hPa, fun p hp ↦ h p hp⟩, fun h p hp ↦ h.2 p hp⟩
private lemma unit_normalConeVertex_iff_activeRowSum (hP : IsIrredundantCompactPolytope P_poly)
    {w u : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) :
    u ∈ normalConeVertex P_poly.carrier w ∧ ‖u‖ = 1 ↔ ∃ μ : Fin m → ℝ, (∀ i, 0 ≤ μ i) ∧
        ‖∑ i ∈ activeFacets P_poly w, μ i • P_poly.rowVec i‖ = 1 ∧
        u = -(∑ i ∈ activeFacets P_poly w, μ i • P_poly.rowVec i) := by
  refine ⟨fun ⟨hu_cone, hu_norm⟩ ↦ ?_, fun ⟨μ, hμ_nn, hμ_norm, h_eq⟩ ↦ h_eq ▸
      ⟨neg_sum_rowVec_mem_cone (hP.vertices_subset_carrier hw) μ hμ_nn,
        by rw [norm_neg, hμ_norm]⟩⟩
  rw [normalConeVertex_eq_polycone hP (hP.vertices_subset_carrier hw)] at hu_cone
  obtain ⟨ν, hν_nn, hν_supp, rfl⟩ := hu_cone
  have hsum_neg : ∑ i ∈ activeFacets P_poly w,
      (if i ∈ activeFacets P_poly w then ν i / ‖P_poly.rowVec i‖ else 0) • P_poly.rowVec i =
      -(∑ i : Fin m, ν i • P_poly.inwardNormal i) := by
    rw [← Finset.sum_neg_distrib]
    exact (Finset.sum_congr rfl fun i hi ↦ by
      simp only [hi, ↓reduceIte, P_poly.inwardNormal_def, smul_neg, neg_smul, smul_smul, neg_neg,
        div_eq_mul_inv]).trans (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      simp [hν_supp i hi])
  refine ⟨fun i ↦ if i ∈ activeFacets P_poly w then ν i / ‖P_poly.rowVec i‖ else 0,
    fun i ↦ ?_, by rw [hsum_neg, norm_neg, hu_norm], by rw [hsum_neg, neg_neg]⟩
  dsimp only; split_ifs; exacts [div_nonneg (hν_nn i) (norm_nonneg _), le_rfl]
/-- **Sphere-constrained active-normal reformulation of CaVE loss (`sec/app.tex:87-90`)**. -/
theorem caveLoss_eq_sInf_activeNormals (hP : IsIrredundantCompactPolytope P_poly)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ hP.vertices) (hc : P.toEuclideanLin x ≠ 0) :
    caveLoss P_poly.carrier P x w = sInf {v : ℝ | ∃ μ : Fin m → ℝ, (∀ i, 0 ≤ μ i) ∧
        ‖∑ i ∈ activeFacets P_poly w, μ i • P_poly.rowVec i‖ = 1 ∧
        v = 1 + ⟪∑ i ∈ activeFacets P_poly w, μ i • P_poly.rowVec i,
          P.toEuclideanLin x⟫_ℝ / ‖P.toEuclideanLin x‖} := by
  have hn : 1 ≤ n := by
    by_contra hlt
    obtain rfl : n = 0 := by omega
    exact hc (by ext j; exact Fin.elim0 j)
  let c := P.toEuclideanLin x
  obtain ⟨uStar, huStar_mem, huStar_min, hang_eq⟩ :=
    exists_unit_normalConeVertex_min_angle hP hn (c := c) hw
  have huStar_norm : ‖uStar‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using huStar_mem.2
  have hcave_eq : caveLoss P_poly.carrier P x w = 1 - ⟪c, uStar⟫_ℝ / ‖c‖ := by
    rw [caveLoss_def]; simp only [c, hc, ↓reduceIte] at hang_eq ⊢
    rw [hang_eq, InnerProductGeometry.cos_angle, huStar_norm, mul_one]
  obtain ⟨μStar, hμStar_nn, hμStar_norm, huStar_eq⟩ :=
    (unit_normalConeVertex_iff_activeRowSum hP hw).mp ⟨huStar_mem.1, huStar_norm⟩
  have huStar_inner : 1 - ⟪c, uStar⟫_ℝ / ‖c‖ =
      1 + ⟪∑ i ∈ activeFacets P_poly w, μStar i • P_poly.rowVec i, c⟫_ℝ / ‖c‖ := by
    rw [huStar_eq, inner_neg_right, real_inner_comm]; ring
  rw [hcave_eq, huStar_inner]; symm
  refine IsLeast.csInf_eq ⟨⟨μStar, hμStar_nn, hμStar_norm, rfl⟩, ?_⟩
  rintro _ ⟨μ, hμ_nn, hμ_norm, rfl⟩
  let u := -(∑ i ∈ activeFacets P_poly w, μ i • P_poly.rowVec i)
  have hmin := huStar_min u ⟨((unit_normalConeVertex_iff_activeRowSum hP hw).mpr
    ⟨μ, hμ_nn, hμ_norm, rfl⟩).1, by rw [Metric.mem_sphere, dist_zero_right, norm_neg, hμ_norm]⟩
  have hu_inner : 1 - ⟪c, u⟫_ℝ / ‖c‖ =
      1 + ⟪∑ i ∈ activeFacets P_poly w, μ i • P_poly.rowVec i, c⟫_ℝ / ‖c‖ := by
    dsimp [u]; rw [inner_neg_right, real_inner_comm]; ring
  dsimp only [c] at hmin hu_inner huStar_inner ⊢; linarith
/-- On consensus (`P_loc i = P_a`), `caveConsensusObj` equals `caveSingleObj`. -/
theorem caveConsensusObj_const_eq (P_a : Matrix (Fin n) (Fin d) ℝ)
    (lam : Fin D.length → EuclideanSpace ℝ (Fin m)) :
    caveConsensusObj P_poly D (fun _ ↦ P_a) lam = caveSingleObj P_poly D P_a lam := by
  rw [caveConsensusObj_def, caveSingleObj_def]
/-- **Equivalence of `eq:loss-reformulation1` and `eq:loss-reformulation2`
(`sec/app.tex:92-111`)**. -/
theorem caveSingle_eq_caveConsensus_iff (C : ℝ) (P_a : Matrix (Fin n) (Fin d) ℝ)
    (lam : Fin D.length → EuclideanSpace ℝ (Fin m)) :
    ((P_a ∈ caveMatrixConstraint n d C ∧ ∀ i, lam i ∈ activeNormalWeights P_poly D[i].2) ∧
      ∀ P' lam', P' ∈ caveMatrixConstraint n d C →
        (∀ i, lam' i ∈ activeNormalWeights P_poly D[i].2) →
        caveSingleObj P_poly D P_a lam ≤ caveSingleObj P_poly D P' lam') ↔
    ((P_a ∈ caveMatrixConstraint n d C ∧ (∀ i : Fin D.length, (fun _ ↦ P_a) i = P_a) ∧
        ∀ i, lam i ∈ activeNormalWeights P_poly D[i].2) ∧
      ∀ P' P_loc' lam', P' ∈ caveMatrixConstraint n d C → (∀ i, P_loc' i = P') →
        (∀ i, lam' i ∈ activeNormalWeights P_poly D[i].2) →
        caveConsensusObj P_poly D (fun _ ↦ P_a) lam ≤
          caveConsensusObj P_poly D P_loc' lam') := by
  refine ⟨fun ⟨⟨hP, hlam⟩, hmin⟩ ↦ ⟨⟨hP, fun _ ↦ rfl, hlam⟩,
      fun P' P_loc' lam' hP' hcons hlam' ↦ ?_⟩,
    fun ⟨⟨hP, _, hlam⟩, hmin⟩ ↦ ⟨⟨hP, hlam⟩, fun P' lam' hP' hlam' ↦
      hmin P' (fun _ ↦ P') lam' hP' (fun _ ↦ rfl) hlam'⟩⟩
  have hPloc : P_loc' = fun _ ↦ P' := funext hcons; subst hPloc; exact hmin P' lam' hP' hlam'
/-- On consensus (`P_loc i = P_a`), `caveAugLag` reduces to `caveSingleObj`. -/
theorem caveAugLag_const_eq (ρ : ℝ) (lam : Fin D.length → EuclideanSpace ℝ (Fin m))
    (P_a : Matrix (Fin n) (Fin d) ℝ) (μ : Fin D.length → Matrix (Fin n) (Fin d) ℝ) :
    caveAugLag P_poly D ρ (fun _ ↦ P_a) lam P_a μ = caveSingleObj P_poly D P_a lam := by
  simp [caveAugLag_def, caveAugLagSummand_def, caveSingleObj_def, Finset.mul_sum]
private lemma hasFDerivAt_quad_sub (ρ : ℝ) (P_i P_a : Matrix (Fin n) (Fin d) ℝ) :
    HasFDerivAt (fun M : Matrix (Fin n) (Fin d) ℝ ↦ (ρ / 2) * ‖M - P_a‖ ^ 2)
      (frobInnerCLM (ρ • (P_i - P_a))) P_i := by
  have hterm : ∀ (i : Fin n) (j : Fin d),
      HasFDerivAt (fun M : Matrix (Fin n) (Fin d) ℝ ↦ (ρ / 2) * (M i j - P_a i j) ^ 2)
        ((ρ * (P_i i j - P_a i j)) • evalEntryCLM i j) P_i := fun i j ↦ by
    have h1 := ((evalEntryCLM i j).hasFDerivAt (x := P_i)).sub_const (P_a i j)
    refine (((h1.mul h1).const_mul (ρ / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun M ↦ by
        change (ρ / 2) * (M i j - P_a i j) ^ 2 =
          (ρ / 2) * ((evalEntryCLM i j M - P_a i j) * (evalEntryCLM i j M - P_a i j))
        rw [sq]; rfl)).congr_fderiv ?_
    ext H; change (ρ / 2) * ((P_i i j - P_a i j) * H i j + (P_i i j - P_a i j) * H i j) =
      (ρ * (P_i i j - P_a i j)) * H i j; ring
  have hsum : HasFDerivAt (fun M : Matrix (Fin n) (Fin d) ℝ ↦
      ∑ i : Fin n, ∑ j : Fin d, (ρ / 2) * (M i j - P_a i j) ^ 2)
      (∑ i : Fin n, ∑ j : Fin d, (ρ * (P_i i j - P_a i j)) • evalEntryCLM i j) P_i :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hterm i j
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun M ↦ ?_)).congr_fderiv ?_
  · rw [frob_norm_sq, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.sub_apply]
  · ext H; simp only [sum_apply, smul_apply, smul_eq_mul, frobInnerCLM_apply]
    change (∑ i : Fin n, ∑ j : Fin d, (ρ * (P_i i j - P_a i j)) * H i j) = ⟪ρ • (P_i - P_a), H⟫_ℝ
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [Matrix.smul_apply, Matrix.sub_apply]
/-- **Exact gradient of `caveAugLagSummand` with respect to `P_i` (`sec/app.tex:143`)**. -/
theorem hasFDerivAt_caveSummand (N : ℕ) (ρ : ℝ) (P_i : Matrix (Fin n) (Fin d) ℝ)
    (lam_i : EuclideanSpace ℝ (Fin m)) (P_a μ_i : Matrix (Fin n) (Fin d) ℝ)
    (hu : P_i.toEuclideanLin x ≠ 0) :
    HasFDerivAt (fun M ↦ caveAugLagSummand P_poly N x w ρ M lam_i P_a μ_i)
      (frobInnerCLM (Matrix.vecMulVec (((1 / (N : ℝ)) • ((1 / ‖P_i.toEuclideanLin x‖) •
        activeRowSum P_poly w lam_i - (⟪activeRowSum P_poly w lam_i,
          P_i.toEuclideanLin x⟫_ℝ / ‖P_i.toEuclideanLin x‖ ^ 3) •
          P_i.toEuclideanLin x)).ofLp) x.ofLp + μ_i + ρ • (P_i - P_a))) P_i := by
  let u := P_i.toEuclideanLin x; let v := activeRowSum P_poly w lam_i
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (‖u‖⁻¹ • innerSL ℝ u) u := by
    have hsqrt := (hasStrictFDerivAt_norm_sq u).hasFDerivAt.sqrt (pow_ne_zero 2 hu_pos.ne')
    rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.sqrt (‖y‖ ^ 2)) = norm from
      funext fun y ↦ Real.sqrt_sq (norm_nonneg y)] at hsqrt
    refine hsqrt.congr_fderiv ?_
    ext h; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Real.sqrt_sq hu_pos.le]
    field_simp [hu_pos.ne']; rw [two_nsmul]; ring
  have hdiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 + ⟪v, y⟫_ℝ * ‖y‖⁻¹)
      (innerSL ℝ ((1 / ‖u‖) • v - (⟪v, u⟫_ℝ / ‖u‖ ^ 3) • u)) u := by
    refine ((((innerSL ℝ v).hasFDerivAt (x := u)).mul
      ((hasFDerivAt_inv hu_pos.ne').comp u hnorm)).const_add 1).congr_fderiv ?_
    ext h; simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, Function.comp_apply,
      smul_eq_mul, inner_sub_left, real_inner_smul_left]
    field_simp [hu_pos.ne']; ring
  have hterm : HasFDerivAt (fun M : Matrix (Fin n) (Fin d) ℝ ↦
      (N : ℝ)⁻¹ * (1 + ⟪v, M.toEuclideanLin x⟫_ℝ * ‖M.toEuclideanLin x‖⁻¹))
      (frobInnerCLM (Matrix.vecMulVec
        (((1 / (N : ℝ)) • ((1 / ‖u‖) • v - (⟪v, u⟫_ℝ / ‖u‖ ^ 3) • u)).ofLp) x.ofLp)) P_i := by
    refine ((hdiv.comp P_i (evalMatrixCLM x).hasFDerivAt).const_mul (N : ℝ)⁻¹).congr_fderiv ?_
    ext H; change (N : ℝ)⁻¹ * ⟪(1 / ‖u‖) • v - (⟪v, u⟫_ℝ / ‖u‖ ^ 3) • u, H.toEuclideanLin x⟫_ℝ =
      ⟪Matrix.vecMulVec (((1 / (N : ℝ)) • ((1 / ‖u‖) • v -
        (⟪v, u⟫_ℝ / ‖u‖ ^ 3) • u)).ofLp) x.ofLp, H⟫_ℝ
    rw [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul, one_div,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hlin : HasFDerivAt (fun M : Matrix (Fin n) (Fin d) ℝ ↦ ⟪μ_i, M - P_a⟫_ℝ)
      (frobInnerCLM μ_i) P_i :=
    ((frobInnerCLM μ_i).hasFDerivAt (x := P_i)).sub_const ⟪μ_i, P_a⟫_ℝ |>.congr_of_eventuallyEq
      (Eventually.of_forall fun M ↦ by simp [inner_sub_right])
  have htot : HasFDerivAt _ (frobInnerCLM (Matrix.vecMulVec (((1 / (N : ℝ)) • ((1 / ‖u‖) • v -
      (⟪v, u⟫_ℝ / ‖u‖ ^ 3) • u)).ofLp) x.ofLp + μ_i + ρ • (P_i - P_a))) P_i :=
    ((hterm.add hlin).add (hasFDerivAt_quad_sub ρ P_i P_a)).congr_fderiv (by
      ext H; change (frobInnerCLM _ H + frobInnerCLM μ_i H) + frobInnerCLM _ H =
        frobInnerCLM _ H; simp only [frobInnerCLM_apply, inner_add_left])
  refine htot.congr_of_eventuallyEq ?_
  filter_upwards [(evalMatrixCLM x).continuous.continuousAt.eventually_ne hu] with M hM
  have hM' : M.toEuclideanLin x ≠ 0 := hM
  simp [caveAugLagSummand_def, caveAngularTerm_def, hM', v, div_eq_mul_inv]
/-- **Gradient of `caveAugLagSummand` with respect to `λ_i` (`sec/app.tex:141`)**. -/
theorem hasFDerivAt_caveSummand_lam (N : ℕ) (ρ : ℝ) (P_i : Matrix (Fin n) (Fin d) ℝ)
    (lam_i : EuclideanSpace ℝ (Fin m)) (P_a μ_i : Matrix (Fin n) (Fin d) ℝ)
    (hu : P_i.toEuclideanLin x ≠ 0) :
    HasFDerivAt (fun l ↦ caveAugLagSummand P_poly N x w ρ P_i l P_a μ_i)
      (innerSL ℝ ((1 / (N : ℝ)) • (1 / ‖P_i.toEuclideanLin x‖) •
        caveActiveMatVec P_poly w (P_i.toEuclideanLin x))) lam_i := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := innerSL ℝ ((1 / (N : ℝ)) •
    (1 / ‖P_i.toEuclideanLin x‖) • caveActiveMatVec P_poly w (P_i.toEuclideanLin x))
  have heq : (fun l ↦ caveAugLagSummand P_poly N x w ρ P_i l P_a μ_i) =
      fun l ↦ L l + ((N : ℝ)⁻¹ + ⟪μ_i, P_i - P_a⟫_ℝ + (ρ / 2) * ‖P_i - P_a‖ ^ 2) := by
    ext l
    have hinner : ⟪caveActiveMatVec P_poly w (P_i.toEuclideanLin x), l⟫_ℝ =
        ⟪activeRowSum P_poly w l, P_i.toEuclideanLin x⟫_ℝ := by
      rw [caveActiveMatVec_def, activeRowSum_def, sum_inner, PiLp.inner_apply]
      simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, real_inner_smul_left]
      exact ((Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by simp [hj]).symm).trans
        (Finset.sum_congr rfl fun j hj ↦ by simp [hj])
    change _ = ⟪(1 / (N : ℝ)) • (1 / ‖P_i.toEuclideanLin x‖) •
      caveActiveMatVec P_poly w (P_i.toEuclideanLin x), l⟫_ℝ + _
    simp only [real_inner_smul_left, hinner, caveAugLagSummand_def, caveAngularTerm_def, hu,
      ↓reduceIte, one_div]; ring
  rw [heq]; exact (L.hasFDerivAt (x := lam_i)).add_const _
end CaveLoss

end Papers.arxiv_2610_29918
