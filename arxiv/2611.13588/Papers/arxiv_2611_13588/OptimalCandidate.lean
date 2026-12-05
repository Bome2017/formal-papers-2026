module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Shen, Zuodong Wang, "Two nodally
   bound-preserving and mass-conservative discontinuous Galerkin methods for reaction-diffusion
   problems", arXiv:2611.13588 (v1), https://arxiv.org/abs/2611.13588v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialSobolevEstimate
public import Papers.arxiv_2611_13588.Defs
public import Papers.arxiv_2611_13588.OptimalCandidateLinfty
public import TauCeti.Analysis.Sobolev.Wkp.Classical

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Optimal Bound-Preserving and Mass-Conservative Discrete Candidate

Formalizes Lemma 1 (mean-free polynomial $L^\infty$ min/max bound) and Lemma 2 (construction,
admissibility, $L^\infty$ comparison, optimal $W^{p+1,\infty}$ and $H^k$ approximation rates,
and minimal-regularity convergence as $h \to 0$) from Section 3.1 of the source paper, built on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Mean-Free Polynomial $L^\infty$ Min/Max Bound -/

section MeanFreePoly

variable {d : ℕ} [NeZero d]

/-- **Mean-free polynomial $L^\infty$ min/max bound**: there exists `C > 0` depending only on `d`
and `p` such that every degree-`≤ p` polynomial `q` with `∫_T q = 0` satisfies both
`‖q‖_{L^\infty(T)} ≤ C max_{T} q` and `‖q‖_{L^\infty(T)} ≤ C (-min_{T} q)`. -/
theorem exists_poly_supNorm_le_max_min (p : ℕ) :
    ∃ C > 0, ∀ (T : MeshSimplex[d]) {q : Euc[d] → ℝ},
      q ∈ Module.polyFunSubmodule Euc[d] p →
      ∫ x in T.closedInterior, q x = 0 →
      supNormOn T.closedInterior q ≤ C * sSup (q '' T.closedInterior) ∧
      supNormOn T.closedInterior q ≤ C * (-sInf (q '' T.closedInterior)) := by
  obtain ⟨C₁, hC₁, hmax⟩ := exists_supNormOn_le_mul_sSup_of_integral_zero (d := d) p
  obtain ⟨C₂, hC₂, hmin⟩ := exists_supNormOn_le_mul_neg_sInf_of_integral_zero (d := d) p
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂),
    fun T {q} hq hmean ↦ ?_⟩
  have h1 := hmax T hq hmean
  have h2 := hmin T hq hmean
  have hs1 : 0 ≤ sSup (q '' T.closedInterior) :=
    nonneg_of_mul_nonneg_right ((supNormOn_nonneg q).trans h1) hC₁
  have hs2 : 0 ≤ -sInf (q '' T.closedInterior) :=
    nonneg_of_mul_nonneg_right ((supNormOn_nonneg q).trans h2) hC₂
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs1),
    h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs2)⟩

end MeanFreePoly

/-! ### 2. Optimal Bound-Preserving and Mass-Conservative Candidate -/

section OptimalCandidateDef

variable {d : ℕ} [NeZero d]

/-- Upper limiting factor `θ_T^+` on simplex `T` for upper bound `b`. -/
def thetaPlus (T : MeshSimplex[d]) (p : ℕ) (b : ℝ) (v : Euc[d] → ℝ) : ℝ :=
  let M_T := sSup ((simplexL2Proj T p v).1 '' T.closedInterior)
  let vBar := cellMeanValue T v
  if b < M_T then (b - vBar) / (M_T - vBar) else 1

/-- Lower limiting factor `θ_T^-` on simplex `T` for lower bound `a`. -/
def thetaMinus (T : MeshSimplex[d]) (p : ℕ) (a : ℝ) (v : Euc[d] → ℝ) : ℝ :=
  let m_T := sInf ((simplexL2Proj T p v).1 '' T.closedInterior)
  let vBar := cellMeanValue T v
  if m_T < a then (vBar - a) / (vBar - m_T) else 1

/-- Cellwise convex-combination limiting parameter `θ_T = min(1, θ_T^+, θ_T^-)`. -/
def thetaCell (T : MeshSimplex[d]) (p : ℕ) (a b : ℝ) (v : Euc[d] → ℝ) : ℝ :=
  min 1 (min (thetaPlus T p b v) (thetaMinus T p a v))

/-- Cellwise optimal bound-preserving and mass-conservative polynomial `Π_T v ∈ ℙ_p(T)`. -/
def optimalCandidateCellPoly (T : MeshSimplex[d]) (p : ℕ) (a b : ℝ) (v : Euc[d] → ℝ) :
    Module.polyFunSubmodule Euc[d] p :=
  ⟨fun _ ↦ cellMeanValue T v, const_mem_polyFunSubmodule p _⟩ +
    thetaCell T p a b v •
      (simplexL2Proj T p v - ⟨fun _ ↦ cellMeanValue T v, const_mem_polyFunSubmodule p _⟩)

theorem optimalCandidateCellPoly_apply (T : MeshSimplex[d]) (p : ℕ) (a b : ℝ)
    (v : Euc[d] → ℝ) (x : Euc[d]) :
    (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x =
      cellMeanValue T v +
        thetaCell T p a b v * ((simplexL2Proj T p v).1 x - cellMeanValue T v) := rfl

/-- Global structure-preserving candidate `Π_h v ∈ BrokenDGSpace hmesh p`. -/
def optimalCandidate {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (a b : ℝ) (v : Euc[d] → ℝ) :
    BrokenDGSpace hmesh p where
  cellPoly T := optimalCandidateCellPoly T.1 p a b v

@[simp, grind =]
theorem optimalCandidate_cellPoly {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (a b : ℝ) (v : Euc[d] → ℝ)
    (T : {S // S ∈ mesh}) :
    (optimalCandidate hmesh p a b v).cellPoly T =
      optimalCandidateCellPoly T.1 p a b v := rfl

theorem simplexL2Proj_congr_ae (T : MeshSimplex[d]) (p : ℕ) {f g : Euc[d] → ℝ}
    (hfg : f =ᵐ[volume.restrict (simplexOpen T)] g) :
    simplexL2Proj T p f = simplexL2Proj T p g := by
  have hfg_int : f =ᵐ[volume.restrict (interior T.closedInterior)] g := by
    rwa [← coe_simplexOpen T]
  have hfg' : f =ᵐ[volume.restrict T.closedInterior] g := by
    rwa [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior T)]
  have hint_iff : IntegrableOn f T.closedInterior volume ↔
      IntegrableOn g T.closedInterior volume := integrableOn_congr_fun_ae hfg'
  by_cases hf : IntegrableOn f T.closedInterior volume
  · have hg := hint_iff.mp hf
    refine (simplexL2Proj_eq_of_var T p hf fun v ↦ ?_).symm
    rw [setIntegral_simplexL2Proj_mul T p hg v]
    exact integral_congr_ae (hfg'.mono fun x hx ↦ by dsimp only; rw [hx])
  · have hg : ¬ IntegrableOn g T.closedInterior volume := fun h ↦ hf (hint_iff.mpr h)
    classical
    change (if _ : IntegrableOn f T.closedInterior volume then _ else 0) =
      (if _ : IntegrableOn g T.closedInterior volume then _ else 0)
    split_ifs; rfl

theorem simplexL2Proj_sub (T : MeshSimplex[d]) (p : ℕ) {v w : Euc[d] → ℝ}
    (hv : IntegrableOn v T.closedInterior volume)
    (hw : IntegrableOn w T.closedInterior volume) :
    simplexL2Proj T p v - simplexL2Proj T p w = simplexL2Proj T p (fun y ↦ v y - w y) := by
  have hcomp : IsCompact T.closedInterior := isCompact_closedInterior T
  refine simplexL2Proj_eq_of_var T p (hv.sub hw) fun z ↦ ?_
  have hz_cont : Continuous z.1 :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule z.2).1.continuous
  obtain ⟨Mz, hMz⟩ := hcomp.exists_bound_of_continuousOn hz_cont.continuousOn
  have hmul_int : ∀ {f : Euc[d] → ℝ}, IntegrableOn f T.closedInterior volume →
      IntegrableOn (fun y ↦ f y * z.1 y) T.closedInterior volume := fun {f} hf ↦ by
    have hmul : IntegrableOn (fun y ↦ z.1 y * f y) T.closedInterior volume :=
      hf.bdd_mul (hz_cont.continuousOn.aestronglyMeasurable
        (isClosed_closedInterior T).measurableSet) (ae_restrict_of_forall_mem
        (isClosed_closedInterior T).measurableSet fun y hy ↦ by
          simpa [Real.norm_eq_abs] using hMz y hy)
    exact hmul.congr_fun (fun y _ ↦ mul_comm _ _) (isClosed_closedInterior T).measurableSet
  have hπ_int : ∀ g : Euc[d] → ℝ, IntegrableOn (fun y ↦ (simplexL2Proj T p g).1 y * z.1 y)
      T.closedInterior volume := fun g ↦
    ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (simplexL2Proj T p g).2).1.continuous.mul hz_cont).continuousOn.integrableOn_compact hcomp
  have hl : (fun y ↦ (simplexL2Proj T p v - simplexL2Proj T p w).1 y * z.1 y) =
      fun y ↦ (simplexL2Proj T p v).1 y * z.1 y - (simplexL2Proj T p w).1 y * z.1 y := by
    ext y; simp [sub_mul]
  have hr : (fun y ↦ ((fun y' ↦ v y' - w y') y) * z.1 y) =
      fun y ↦ v y * z.1 y - w y * z.1 y := by
    ext y; simp [sub_mul]
  change ∫ y in T.closedInterior, (simplexL2Proj T p v - simplexL2Proj T p w).1 y * z.1 y =
    ∫ y in T.closedInterior, ((fun y' ↦ v y' - w y') y) * z.1 y
  rw [hl, hr, integral_sub (hπ_int v) (hπ_int w), integral_sub (hmul_int hv) (hmul_int hw),
    setIntegral_simplexL2Proj_mul T p hv z, setIntegral_simplexL2Proj_mul T p hw z]

theorem simplexL2Proj_sub_poly (T : MeshSimplex[d]) (p : ℕ) {v q : Euc[d] → ℝ}
    (hv : IntegrableOn v T.closedInterior volume)
    (hq : q ∈ Module.polyFunSubmodule Euc[d] p) :
    simplexL2Proj T p v - ⟨q, hq⟩ = simplexL2Proj T p (fun y ↦ v y - q y) := by
  have hq_int : IntegrableOn q T.closedInterior volume :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      hq).1.continuous.continuousOn.integrableOn_compact (isCompact_closedInterior T)
  rw [← simplexL2Proj_sub T p hv hq_int, simplexL2Proj_of_mem T p hq]

omit [NeZero d] in
theorem cellMeanValue_def (T : MeshSimplex[d]) (v : Euc[d] → ℝ) :
    cellMeanValue T v = (volume.real T.closedInterior)⁻¹ * ∫ x in T.closedInterior, v x := rfl

omit [NeZero d] in
theorem cellMeanValue_eq_average (T : MeshSimplex[d]) (v : Euc[d] → ℝ) :
    cellMeanValue T v = ⨍ x in T.closedInterior, v x := by
  rw [cellMeanValue_def, setAverage_eq, smul_eq_mul]

theorem cellMeanValue_mem_Icc (T : MeshSimplex[d]) {a b : ℝ} {v : Euc[d] → ℝ}
    (hv : IntegrableOn v T.closedInterior volume)
    (hbdd : ∀ x ∈ T.closedInterior, v x ∈ Set.Icc a b) :
    cellMeanValue T v ∈ Set.Icc a b := by
  have hvol : 0 < volume.real T.closedInterior := volume_closedInterior_pos T
  have hc : ∀ c : ℝ, IntegrableOn (fun _ : Euc[d] ↦ c) T.closedInterior volume := fun c ↦
    integrableOn_const (isCompact_closedInterior T).measure_lt_top.ne
  have hlo : a * volume.real T.closedInterior ≤ ∫ x in T.closedInterior, v x := by
    have h := setIntegral_mono_on (hc a) hv (isClosed_closedInterior T).measurableSet
      fun x hx ↦ (hbdd x hx).1
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using h
  have hhi : ∫ x in T.closedInterior, v x ≤ b * volume.real T.closedInterior := by
    have h := setIntegral_mono_on hv (hc b) (isClosed_closedInterior T).measurableSet
      fun x hx ↦ (hbdd x hx).2
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using h
  refine ⟨?_, ?_⟩
  · rw [cellMeanValue_def, ← div_eq_inv_mul, le_div_iff₀ hvol]
    exact hlo
  · rw [cellMeanValue_def, ← div_eq_inv_mul, div_le_iff₀ hvol]
    exact hhi

theorem continuous_simplexL2Proj (T : MeshSimplex[d]) (p : ℕ) (v : Euc[d] → ℝ) :
    Continuous (simplexL2Proj T p v).1 :=
  (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
    (simplexL2Proj T p v).2).1.continuous

theorem nonempty_closedInterior (T : MeshSimplex[d]) :
    T.closedInterior.Nonempty :=
  (nonempty_interior_closedInterior T).mono interior_subset

theorem sInf_le_cellMeanValue_and_le_sSup (T : MeshSimplex[d]) (p : ℕ) {v : Euc[d] → ℝ}
    (hv : IntegrableOn v T.closedInterior volume) :
    sInf ((simplexL2Proj T p v).1 '' T.closedInterior) ≤ cellMeanValue T v ∧
      cellMeanValue T v ≤ sSup ((simplexL2Proj T p v).1 '' T.closedInterior) := by
  let vTilde := (simplexL2Proj T p v).1
  have hcont : Continuous vTilde := continuous_simplexL2Proj T p v
  have hcomp : IsCompact T.closedInterior := isCompact_closedInterior T
  have hvol : 0 < volume.real T.closedInterior := volume_closedInterior_pos T
  have hint_vt : IntegrableOn vTilde T.closedInterior volume :=
    hcont.continuousOn.integrableOn_compact hcomp
  have hc : ∀ c : ℝ, IntegrableOn (fun _ : Euc[d] ↦ c) T.closedInterior volume := fun c ↦
    integrableOn_const hcomp.measure_lt_top.ne
  have hmean : ∫ x in T.closedInterior, vTilde x =
      cellMeanValue T v * volume.real T.closedInterior := by
    rw [setIntegral_simplexL2Proj_eq T p hv, cellMeanValue_def, mul_assoc,
      mul_comm (∫ x in T.closedInterior, v x), ← mul_assoc, inv_mul_cancel₀ hvol.ne', one_mul]
  have hm : sInf (vTilde '' T.closedInterior) ≤ cellMeanValue T v := by
    have hbdd : BddBelow (vTilde '' T.closedInterior) := (hcomp.image hcont).bddBelow
    have hle : sInf (vTilde '' T.closedInterior) * volume.real T.closedInterior ≤
        ∫ x in T.closedInterior, vTilde x := by
      have h := setIntegral_mono_on (hc _) hint_vt (isClosed_closedInterior T).measurableSet
        fun x hx ↦ csInf_le hbdd ⟨x, hx, rfl⟩
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using h
    rw [hmean] at hle
    exact le_of_mul_le_mul_right hle hvol
  have hM : cellMeanValue T v ≤ sSup (vTilde '' T.closedInterior) := by
    have hbdd : BddAbove (vTilde '' T.closedInterior) := (hcomp.image hcont).bddAbove
    have hle : ∫ x in T.closedInterior, vTilde x ≤
        sSup (vTilde '' T.closedInterior) * volume.real T.closedInterior := by
      have h := setIntegral_mono_on hint_vt (hc _) (isClosed_closedInterior T).measurableSet
        fun x hx ↦ le_csSup hbdd ⟨x, hx, rfl⟩
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using h
    rw [hmean] at hle
    exact le_of_mul_le_mul_right hle hvol
  exact ⟨hm, hM⟩

theorem thetaCell_nonneg (T : MeshSimplex[d]) (p : ℕ) {a b : ℝ} {v : Euc[d] → ℝ}
    (hv : IntegrableOn v T.closedInterior volume)
    (hbdd : ∀ x ∈ T.closedInterior, v x ∈ Set.Icc a b) :
    0 ≤ thetaCell T p a b v := by
  have hmean := cellMeanValue_mem_Icc T hv hbdd
  have hp_nn : 0 ≤ thetaPlus T p b v := by
    dsimp only [thetaPlus]
    split_ifs with h
    · exact div_nonneg (sub_nonneg.mpr hmean.2) (sub_pos.mpr (hmean.2.trans_lt h)).le
    · exact zero_le_one
  have hm_nn : 0 ≤ thetaMinus T p a v := by
    dsimp only [thetaMinus]
    split_ifs with h
    · exact div_nonneg (sub_nonneg.mpr hmean.1) (sub_pos.mpr (h.trans_le hmean.1)).le
    · exact zero_le_one
  exact le_min zero_le_one (le_min hp_nn hm_nn)

theorem thetaCell_le_one (T : MeshSimplex[d]) (p : ℕ) (a b : ℝ) (v : Euc[d] → ℝ) :
    thetaCell T p a b v ≤ 1 := min_le_left _ _

theorem thetaCell_lt_one_imp (T : MeshSimplex[d]) (p : ℕ) {a b : ℝ} {v : Euc[d] → ℝ}
    (h : thetaCell T p a b v < 1) :
    b < sSup ((simplexL2Proj T p v).1 '' T.closedInterior) ∨
      sInf ((simplexL2Proj T p v).1 '' T.closedInterior) < a := by
  have hmin : min (thetaPlus T p b v) (thetaMinus T p a v) < 1 := by
    simpa only [thetaCell, inf_lt_iff, lt_self_iff_false, false_or] using h
  rcases min_lt_iff.mp hmin with hp | hm
  · refine Or.inl ?_
    by_contra hnot
    dsimp only [thetaPlus] at hp
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hnot] at hp
    exact lt_irrefl _ hp
  · refine Or.inr ?_
    by_contra hnot
    dsimp only [thetaMinus] at hm
    rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hnot] at hm
    exact lt_irrefl _ hm

theorem optimalCandidateCellPoly_mem_Icc (T : MeshSimplex[d]) (p : ℕ) {a b : ℝ}
    {v : Euc[d] → ℝ} (hv : IntegrableOn v T.closedInterior volume)
    (hbdd : ∀ x ∈ T.closedInterior, v x ∈ Set.Icc a b)
    {x : Euc[d]} (hx : x ∈ T.closedInterior) :
    (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x ∈ Set.Icc a b := by
  have hmean := cellMeanValue_mem_Icc T hv hbdd
  have hbounds := sInf_le_cellMeanValue_and_le_sSup T p hv
  have hθ0 := thetaCell_nonneg T p hv hbdd
  have hθ1 : thetaCell T p a b v ≤ 1 := thetaCell_le_one T p a b v
  have hcont : Continuous (simplexL2Proj T p v).1 := continuous_simplexL2Proj T p v
  have hcomp : IsCompact T.closedInterior := isCompact_closedInterior T
  set M_T := sSup ((simplexL2Proj T p v).1 '' T.closedInterior)
  set m_T := sInf ((simplexL2Proj T p v).1 '' T.closedInterior)
  set vBar := cellMeanValue T v
  set θ := thetaCell T p a b v
  have hx_le : (simplexL2Proj T p v).1 x ≤ M_T :=
    le_csSup (hcomp.image hcont).bddAbove ⟨x, hx, rfl⟩
  have hle_x : m_T ≤ (simplexL2Proj T p v).1 x :=
    csInf_le (hcomp.image hcont).bddBelow ⟨x, hx, rfl⟩
  have hθp : θ ≤ thetaPlus T p b v := (min_le_right _ _).trans (min_le_left _ _)
  have hθm : θ ≤ thetaMinus T p a v := (min_le_right _ _).trans (min_le_right _ _)
  rw [optimalCandidateCellPoly_apply]
  refine ⟨?_, ?_⟩
  · have hstep : θ * (vBar - m_T) ≤ vBar - a := by
      dsimp only [thetaMinus] at hθm
      split_ifs at hθm with hm
      · have hpos : 0 < vBar - m_T := sub_pos.mpr (hm.trans_le hmean.1)
        exact (le_div_iff₀ hpos).mp hθm
      · push Not at hm
        calc θ * (vBar - m_T) ≤ 1 * (vBar - m_T) :=
              mul_le_mul_of_nonneg_right hθ1 (sub_nonneg.mpr hbounds.1)
          _ ≤ vBar - a := by linarith
    have hlow : vBar + θ * (m_T - vBar) ≤ vBar + θ * ((simplexL2Proj T p v).1 x - vBar) := by
      gcongr
    linarith
  · have hstep : θ * (M_T - vBar) ≤ b - vBar := by
      dsimp only [thetaPlus] at hθp
      split_ifs at hθp with hM
      · have hpos : 0 < M_T - vBar := sub_pos.mpr (hmean.2.trans_lt hM)
        exact (le_div_iff₀ hpos).mp hθp
      · push Not at hM
        calc θ * (M_T - vBar) ≤ 1 * (M_T - vBar) :=
              mul_le_mul_of_nonneg_right hθ1 (sub_nonneg.mpr hbounds.2)
          _ ≤ b - vBar := by linarith
    have hhi : vBar + θ * ((simplexL2Proj T p v).1 x - vBar) ≤ vBar + θ * (M_T - vBar) := by
      gcongr
    linarith

theorem setIntegral_optimalCandidateCellPoly (T : MeshSimplex[d]) (p : ℕ) (a b : ℝ)
    {v : Euc[d] → ℝ} (hv : IntegrableOn v T.closedInterior volume) :
    ∫ x in T.closedInterior, (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x =
      ∫ x in T.closedInterior, v x := by
  have hcomp : IsCompact T.closedInterior := isCompact_closedInterior T
  have hvol : 0 < volume.real T.closedInterior := volume_closedInterior_pos T
  have hcont : Continuous (simplexL2Proj T p v).1 := continuous_simplexL2Proj T p v
  have hc : IntegrableOn (fun _ : Euc[d] ↦ cellMeanValue T v) T.closedInterior volume :=
    integrableOn_const hcomp.measure_lt_top.ne
  have hvt : IntegrableOn (simplexL2Proj T p v).1 T.closedInterior volume :=
    hcont.continuousOn.integrableOn_compact hcomp
  have hdiff_int : IntegrableOn (fun x ↦ thetaCell T p a b v *
      ((simplexL2Proj T p v).1 x - cellMeanValue T v)) T.closedInterior volume :=
    (hvt.sub hc).const_mul _
  simp_rw [optimalCandidateCellPoly_apply]
  rw [integral_add hc hdiff_int, integral_const_mul, integral_sub hvt hc,
    setIntegral_simplexL2Proj_eq T p hv, setIntegral_const, smul_eq_mul, cellMeanValue_def]
  field_simp [hvol.ne']; ring

theorem optimalCandidate_mem_admissibleBoundSet {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (p : ℕ) {a b : ℝ} {v : Euc[d] → ℝ}
    (hv_int : ∀ T ∈ mesh, IntegrableOn v T.closedInterior volume)
    (hv_bdd : ∀ x ∈ closure Ω, v x ∈ Set.Icc a b) :
    optimalCandidate hmesh p a b v ∈ admissibleBoundSet hmesh p a b := by
  intro i
  rw [BrokenDGSpace.dofEval_def, optimalCandidate_cellPoly]
  exact optimalCandidateCellPoly_mem_Icc i.1.1 p (hv_int i.1.1 i.1.2)
    (fun x hx ↦ hv_bdd x (hmesh.closedInterior_subset_closure i.1.2 hx))
    (i.1.1.principalNode_mem_closedInterior i.2)

theorem totalMass_optimalCandidate {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (a b : ℝ) {v : Euc[d] → ℝ}
    (hv_int : IntegrableOn v Ω volume) :
    totalMass hmesh p (optimalCandidate hmesh p a b v) = ∫ x in Ω, v x := by
  have hv_cl : IntegrableOn v (closure Ω) volume :=
    (integrableOn_congr_set_ae hmesh.ae_eq_closure).mp hv_int
  change (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior,
    ((optimalCandidate hmesh p a b v).cellPoly T : Euc[d] → ℝ) x) = ∫ x in Ω, v x
  simp_rw [optimalCandidate_cellPoly]
  rw [Finset.sum_attach mesh fun T ↦
    ∫ x in T.closedInterior, (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x]
  rw [Finset.sum_congr rfl fun T hT ↦ setIntegral_optimalCandidateCellPoly T p a b
    (hv_cl.mono_set (hmesh.closedInterior_subset_closure hT))]
  exact (hmesh.setIntegral_eq_sum_closedInterior hv_int).symm

theorem optimalCandidate_mem_admissibleBoundMassSet {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (p : ℕ) {a b : ℝ} {v : Euc[d] → ℝ}
    (hv_int : IntegrableOn v Ω volume) (hv_bdd : ∀ x ∈ closure Ω, v x ∈ Set.Icc a b) :
    optimalCandidate hmesh p a b v ∈
      admissibleBoundMassSet hmesh p a b (∫ x in Ω, v x) := by
  refine ⟨optimalCandidate_mem_admissibleBoundSet hmesh p (fun T hT ↦ ?_) hv_bdd,
    totalMass_optimalCandidate hmesh p a b hv_int⟩
  exact ((integrableOn_congr_set_ae hmesh.ae_eq_closure).mp hv_int).mono_set
    (hmesh.closedInterior_subset_closure hT)

end OptimalCandidateDef

/-! ### 3. $L^\infty$ Comparison, $W^{p+1,\infty}$, and $H^k$ Approximation Rates -/

section OptimalRates

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private lemma bddAbove_abs_sub_poly (T : MeshSimplex[d]) {a b : ℝ} {v q : Euc[d] → ℝ}
    (hbdd : ∀ x ∈ T.closedInterior, v x ∈ Set.Icc a b) (hq : Continuous q) :
    BddAbove ((fun x ↦ |v x - q x|) '' T.closedInterior) := by
  obtain ⟨M, hM⟩ := (isCompact_closedInterior T).exists_bound_of_continuousOn hq.continuousOn
  refine ⟨max |a| |b| + M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hv_abs : |v x| ≤ max |a| |b| := by
    have h1 := (hbdd x hx).1
    have h2 := (hbdd x hx).2
    rcases le_or_gt 0 (v x) with h0 | h0
    · rw [abs_of_nonneg h0]; exact (h2.trans (le_abs_self b)).trans (le_max_right _ _)
    · rw [abs_of_neg h0]; exact (neg_le_neg h1 |>.trans (neg_le_abs a)).trans (le_max_left _ _)
  exact (abs_sub (v x) (q x)).trans (add_le_add hv_abs (by simpa [Real.norm_eq_abs] using hM x hx))

/-- **Cellwise $L^\infty$ comparison bound**:
`‖Π_T v - Π_T^{L^2} v‖_{L^\infty(T)} ≤ C ‖v - Π_T^{L^2} v‖_{L^\infty(T)}` and
`‖v - Π_T v‖_{L^\infty(T)} ≤ C ‖v - Π_T^{L^2} v‖_{L^\infty(T)}` with `C` depending
only on `d` and `p`. -/
theorem exists_optimalCandidate_linfty_sub_l2Proj (p : ℕ) :
    ∃ C > 0, ∀ (T : MeshSimplex[d]) {a b : ℝ} {v : Euc[d] → ℝ},
      IntegrableOn v T.closedInterior volume →
      (∀ x ∈ T.closedInterior, v x ∈ Set.Icc a b) →
      supNormOn T.closedInterior (fun x ↦
          (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x - (simplexL2Proj T p v).1 x) ≤
        C * supNormOn T.closedInterior (fun x ↦ v x - (simplexL2Proj T p v).1 x) ∧
      supNormOn T.closedInterior (fun x ↦
          v x - (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x) ≤
        C * supNormOn T.closedInterior (fun x ↦ v x - (simplexL2Proj T p v).1 x) := by
  obtain ⟨C₀, hC₀, hmf⟩ := exists_poly_supNorm_le_max_min (d := d) p
  refine ⟨1 + C₀, by linarith, fun T {a b v} hv hbdd ↦ ?_⟩
  have hcomp : IsCompact T.closedInterior := isCompact_closedInterior T
  have hne : T.closedInterior.Nonempty := nonempty_closedInterior T
  have hcont : Continuous (simplexL2Proj T p v).1 := continuous_simplexL2Proj T p v
  set vTilde := (simplexL2Proj T p v).1
  set vBar := cellMeanValue T v
  set θ := thetaCell T p a b v
  set q : Euc[d] → ℝ := fun x ↦ vTilde x - vBar
  have hq_mem : q ∈ Module.polyFunSubmodule Euc[d] p :=
    Submodule.sub_mem _ (simplexL2Proj T p v).2 (const_mem_polyFunSubmodule p vBar)
  have hq_int : ∫ x in T.closedInterior, q x = 0 := by
    have hvol : 0 < volume.real T.closedInterior := volume_closedInterior_pos T
    have hc : IntegrableOn (fun _ : Euc[d] ↦ vBar) T.closedInterior volume :=
      integrableOn_const hcomp.measure_lt_top.ne
    have hvt : IntegrableOn vTilde T.closedInterior volume :=
      hcont.continuousOn.integrableOn_compact hcomp
    rw [integral_sub hvt hc, setIntegral_simplexL2Proj_eq T p hv, setIntegral_const, smul_eq_mul,
      show vBar = cellMeanValue T v from rfl, cellMeanValue_def]
    field_simp [hvol.ne']; ring
  obtain ⟨hm_max, hm_min⟩ := hmf T hq_mem hq_int
  have hθ0 := thetaCell_nonneg T p hv hbdd
  have hθ1 : θ ≤ 1 := thetaCell_le_one T p a b v
  have hmean := cellMeanValue_mem_Icc T hv hbdd
  have hbdd_err : BddAbove ((fun x ↦ |v x - vTilde x|) '' T.closedInterior) :=
    bddAbove_abs_sub_poly T hbdd hcont
  have hsup_nn : 0 ≤ supNormOn T.closedInterior (fun x ↦ v x - vTilde x) :=
    supNormOn_nonneg _
  have hdiff_eq : (fun x ↦ (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x - vTilde x) =
      (θ - 1) • q := by
    ext x; simp [optimalCandidateCellPoly_apply, q]; ring
  have h_opt_vt : supNormOn T.closedInterior (fun x ↦
      (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x - vTilde x) ≤
      C₀ * supNormOn T.closedInterior (fun x ↦ v x - vTilde x) := by
    rw [hdiff_eq, supNormOn_smul, abs_of_nonpos (sub_nonpos.mpr hθ1), neg_sub]
    by_cases h1 : θ = 1
    · rw [h1, sub_self, zero_mul]; exact mul_nonneg hC₀.le hsup_nn
    · have hθ_lt : θ < 1 := lt_of_le_of_ne hθ1 h1
      have hmin_lt : min (thetaPlus T p b v) (thetaMinus T p a v) < 1 := by
        simpa [θ, thetaCell, hθ_lt.ne] using hθ_lt
      rcases le_total (thetaPlus T p b v) (thetaMinus T p a v) with hpm | hmp
      · have hθeq : θ = thetaPlus T p b v := by
          dsimp only [θ, thetaCell]
          rw [min_eq_left hpm, min_eq_right ((min_eq_left hpm ▸ hmin_lt).le)]
        have hp_lt : thetaPlus T p b v < 1 := min_eq_left hpm ▸ hmin_lt
        dsimp only [thetaPlus] at hθeq hp_lt
        have hbM : b < sSup (vTilde '' T.closedInterior) := by
          by_contra hnot
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at hp_lt
          exact lt_irrefl _ hp_lt
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbM h)] at hθeq
        have hpos : 0 < sSup (vTilde '' T.closedInterior) - vBar :=
          sub_pos.mpr (hmean.2.trans_lt hbM)
        have h1θ : 1 - θ = (sSup (vTilde '' T.closedInterior) - b) /
            (sSup (vTilde '' T.closedInterior) - vBar) := by
          rw [hθeq, one_sub_div hpos.ne']; ring
        have hq_sSup : sSup (q '' T.closedInterior) = sSup (vTilde '' T.closedInterior) - vBar := by
          have hbdd_v : BddAbove (vTilde '' T.closedInterior) := (hcomp.image hcont).bddAbove
          have hbdd_q : BddAbove (q '' T.closedInterior) :=
            (hcomp.image (hcont.sub continuous_const)).bddAbove
          have hne_v : (vTilde '' T.closedInterior).Nonempty := hne.image vTilde
          have hne_q : (q '' T.closedInterior).Nonempty := hne.image q
          refine le_antisymm ?_ ?_
          · refine csSup_le hne_q ?_
            rintro _ ⟨x, hx, rfl⟩
            exact sub_le_sub_right (le_csSup hbdd_v ⟨x, hx, rfl⟩) vBar
          · rw [sub_le_iff_le_add]
            refine csSup_le hne_v ?_
            rintro _ ⟨x, hx, rfl⟩
            linarith [le_csSup hbdd_q ⟨x, hx, rfl⟩]
        rw [hq_sSup] at hm_max
        obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
        have hy₀_eq : vTilde y₀ = sSup (vTilde '' T.closedInterior) :=
          le_antisymm (le_csSup (hcomp.image hcont).bddAbove ⟨y₀, hy₀_mem, rfl⟩)
            (csSup_le (hne.image vTilde) fun _ ⟨z, hz, hzy⟩ ↦ hzy ▸ hy₀_max hz)
        have hMb_le : sSup (vTilde '' T.closedInterior) - b ≤
            supNormOn T.closedInterior (fun x ↦ v x - vTilde x) := by
          have hvy : v y₀ ≤ b := (hbdd y₀ hy₀_mem).2
          calc sSup (vTilde '' T.closedInterior) - b
              = vTilde y₀ - b := by rw [hy₀_eq]
            _ ≤ vTilde y₀ - v y₀ := by linarith
            _ ≤ |v y₀ - vTilde y₀| := by rw [abs_sub_comm]; exact le_abs_self _
            _ ≤ supNormOn T.closedInterior (fun x ↦ v x - vTilde x) :=
                abs_apply_le_supNormOn hbdd_err hy₀_mem
        calc (1 - θ) * supNormOn T.closedInterior q
            ≤ (1 - θ) * (C₀ * (sSup (vTilde '' T.closedInterior) - vBar)) :=
              mul_le_mul_of_nonneg_left hm_max (sub_nonneg.mpr hθ1)
          _ = C₀ * (sSup (vTilde '' T.closedInterior) - b) := by
              rw [h1θ]; field_simp [hpos.ne']
          _ ≤ C₀ * supNormOn T.closedInterior (fun x ↦ v x - vTilde x) :=
              mul_le_mul_of_nonneg_left hMb_le hC₀.le
      · have hθeq : θ = thetaMinus T p a v := by
          dsimp only [θ, thetaCell]
          rw [min_eq_right hmp, min_eq_right (min_eq_right hmp ▸ hmin_lt.le)]
        have hm_lt : thetaMinus T p a v < 1 := min_eq_right hmp ▸ hmin_lt
        dsimp only [thetaMinus] at hθeq hm_lt
        have hm_a : sInf (vTilde '' T.closedInterior) < a := by
          by_contra hnot
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at hm_lt
          exact lt_irrefl _ hm_lt
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm_a h)] at hθeq
        have hpos : 0 < vBar - sInf (vTilde '' T.closedInterior) :=
          sub_pos.mpr (hm_a.trans_le hmean.1)
        have h1θ : 1 - θ = (a - sInf (vTilde '' T.closedInterior)) /
            (vBar - sInf (vTilde '' T.closedInterior)) := by
          rw [hθeq, one_sub_div hpos.ne']; ring
        have hq_sInf : -sInf (q '' T.closedInterior) =
            vBar - sInf (vTilde '' T.closedInterior) := by
          have hbdd_v : BddBelow (vTilde '' T.closedInterior) := (hcomp.image hcont).bddBelow
          have hbdd_q : BddBelow (q '' T.closedInterior) :=
            (hcomp.image (hcont.sub continuous_const)).bddBelow
          have hne_v : (vTilde '' T.closedInterior).Nonempty := hne.image vTilde
          have hne_q : (q '' T.closedInterior).Nonempty := hne.image q
          have hs : sInf (q '' T.closedInterior) = sInf (vTilde '' T.closedInterior) - vBar := by
            refine le_antisymm ?_ ?_
            · rw [le_sub_iff_add_le]
              refine le_csInf hne_v ?_
              rintro _ ⟨x, hx, rfl⟩
              linarith [csInf_le hbdd_q ⟨x, hx, rfl⟩]
            · refine le_csInf hne_q ?_
              rintro _ ⟨x, hx, rfl⟩
              exact sub_le_sub_right (csInf_le hbdd_v ⟨x, hx, rfl⟩) vBar
          rw [hs]; ring
        rw [hq_sInf] at hm_min
        obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
        have hy₀_eq : vTilde y₀ = sInf (vTilde '' T.closedInterior) :=
          le_antisymm (le_csInf (hne.image vTilde) fun _ ⟨z, hz, hzy⟩ ↦ hzy ▸ hy₀_min hz)
            (csInf_le (hcomp.image hcont).bddBelow ⟨y₀, hy₀_mem, rfl⟩)
        have ham_le : a - sInf (vTilde '' T.closedInterior) ≤
            supNormOn T.closedInterior (fun x ↦ v x - vTilde x) := by
          have hvy : a ≤ v y₀ := (hbdd y₀ hy₀_mem).1
          calc a - sInf (vTilde '' T.closedInterior)
              = a - vTilde y₀ := by rw [hy₀_eq]
            _ ≤ v y₀ - vTilde y₀ := by linarith
            _ ≤ |v y₀ - vTilde y₀| := le_abs_self _
            _ ≤ supNormOn T.closedInterior (fun x ↦ v x - vTilde x) :=
                abs_apply_le_supNormOn hbdd_err hy₀_mem
        calc (1 - θ) * supNormOn T.closedInterior q
            ≤ (1 - θ) * (C₀ * (vBar - sInf (vTilde '' T.closedInterior))) :=
              mul_le_mul_of_nonneg_left hm_min (sub_nonneg.mpr hθ1)
          _ = C₀ * (a - sInf (vTilde '' T.closedInterior)) := by
              rw [h1θ]; field_simp [hpos.ne']
          _ ≤ C₀ * supNormOn T.closedInterior (fun x ↦ v x - vTilde x) :=
              mul_le_mul_of_nonneg_left ham_le hC₀.le
  refine ⟨h_opt_vt.trans (mul_le_mul_of_nonneg_right (by linarith) hsup_nn), ?_⟩
  have hbdd_ov : BddAbove ((fun x ↦
      |(optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x - vTilde x|) '' T.closedInterior) :=
    (hcomp.image (continuous_abs.comp
      ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (optimalCandidateCellPoly T p a b v).2).1.continuous.sub hcont))).bddAbove
  refine supNormOn_le_of_forall hne fun x hx ↦ ?_
  calc |v x - (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x|
      ≤ |v x - vTilde x| +
          |(optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x - vTilde x| := by
        rw [abs_sub_comm ((optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x) (vTilde x)]
        exact abs_sub_le _ _ _
    _ ≤ supNormOn T.closedInterior (fun y ↦ v y - vTilde y) +
          C₀ * supNormOn T.closedInterior (fun y ↦ v y - vTilde y) :=
        add_le_add (abs_apply_le_supNormOn hbdd_err hx)
          ((abs_apply_le_supNormOn hbdd_ov hx).trans h_opt_vt)
    _ = (1 + C₀) * supNormOn T.closedInterior (fun y ↦ v y - vTilde y) := by ring

/-- **Optimal $W^{p+1,\infty}(T)$ approximation estimate** for `optimalCandidateCellPoly` on a
simplex `T` for functions in `W^{p+1,\infty}(\mathring{T}) ∩ C(T)`. -/
theorem exists_optimalCandidate_linfty_approx (p : ℕ) :
    ∃ C > 0, ∀ (T : MeshSimplex[d]) {a b : ℝ} {v : Euc[d] → ℝ},
      ContinuousOn v T.closedInterior →
      (∀ x ∈ T.closedInterior, v x ∈ Set.Icc a b) →
      ∀ (u : TauCeti.Wkp volume (simplexOpens T) ⊤ (p + 1)),
        (TauCeti.Wkp.value (p + 1) u : Euc[d] → ℝ)
          =ᵐ[volume.restrict (simplexOpens T)] v →
        supNormOn T.closedInterior
            (fun x ↦ v x - (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x) ≤
          C * (Metric.diam T.closedInterior) ^ (p + 1) *
            ‖TauCeti.Wkp.iteratedGradient p u‖ := by
  obtain ⟨C₁, hC₁, hcmp⟩ := exists_optimalCandidate_linfty_sub_l2Proj (d := d) p
  obtain ⟨C₂, hC₂, happrox⟩ := exists_supNormOn_sub_simplexL2Proj_wkp_infty (d := d) p
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun T {a b v} hv_cont hv_bdd u hu_ae ↦ ?_⟩
  have hv_int : IntegrableOn v T.closedInterior volume :=
    hv_cont.integrableOn_compact (isCompact_closedInterior T)
  calc supNormOn T.closedInterior
          (fun x ↦ v x - (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x)
      ≤ C₁ * supNormOn T.closedInterior (fun x ↦ v x - (simplexL2Proj T p v).1 x) :=
        (hcmp T hv_int hv_bdd).2
    _ ≤ C₁ * (C₂ * (Metric.diam T.closedInterior) ^ (p + 1) *
          ‖TauCeti.Wkp.iteratedGradient p u‖) :=
        mul_le_mul_of_nonneg_left (happrox T hv_cont u hu_ae) hC₁.le
    _ = (C₁ * C₂) * (Metric.diam T.closedInterior) ^ (p + 1) *
          ‖TauCeti.Wkp.iteratedGradient p u‖ := by ring

/-- **Optimal $C^{p+1}(T)$ approximation estimate** for `optimalCandidateCellPoly`. -/
theorem exists_optimalCandidate_linfty_approx_contDiffOn (p : ℕ) :
    ∃ C > 0, ∀ (T : MeshSimplex[d]) {a b : ℝ} {v : Euc[d] → ℝ},
      ContDiffOn ℝ (p + 1) v T.closedInterior →
      (∀ x ∈ T.closedInterior, v x ∈ Set.Icc a b) →
      supNormOn T.closedInterior
          (fun x ↦ v x - (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x) ≤
        C * (Metric.diam T.closedInterior) ^ (p + 1) *
          supNormOn T.closedInterior
            (fun x ↦ ‖iteratedFDerivWithin ℝ (p + 1) v T.closedInterior x‖) := by
  obtain ⟨C₁, hC₁, hcmp⟩ := exists_optimalCandidate_linfty_sub_l2Proj (d := d) p
  obtain ⟨C₂, hC₂, happrox⟩ :=
    exists_supNormOn_sub_simplexL2Proj_le_iteratedFDeriv (d := d) p
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun T {a b v} hv_cd hv_bdd ↦ ?_⟩
  have hv_int : IntegrableOn v T.closedInterior volume :=
    hv_cd.continuousOn.integrableOn_compact (isCompact_closedInterior T)
  calc supNormOn T.closedInterior
          (fun x ↦ v x - (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x)
      ≤ C₁ * supNormOn T.closedInterior (fun x ↦ v x - (simplexL2Proj T p v).1 x) :=
        (hcmp T hv_int hv_bdd).2
    _ ≤ C₁ * (C₂ * (Metric.diam T.closedInterior) ^ (p + 1) *
          supNormOn T.closedInterior
            (fun x ↦ ‖iteratedFDerivWithin ℝ (p + 1) v T.closedInterior x‖)) :=
        mul_le_mul_of_nonneg_left (happrox T hv_cd) hC₁.le
    _ = (C₁ * C₂) * (Metric.diam T.closedInterior) ^ (p + 1) *
          supNormOn T.closedInterior
            (fun x ↦ ‖iteratedFDerivWithin ℝ (p + 1) v T.closedInterior x‖) := by ring

/-- Canonical embedding of a degree-`≤ k` polynomial into `W^{m,2}(simplexOpens T)`. -/
def polyToCellWkp (T : MeshSimplex[d]) (m k : ℕ)
    (q : Module.polyFunSubmodule Euc[d] k) :
    TauCeti.Wkp volume (simplexOpens T) 2 m :=
  (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact m isOpen_univ
    ((analyticOnNhd_of_mem_polyFunSubmodule q.2).contDiff.of_le le_top).contDiffOn
    (isBounded_simplexOpens T).isCompact_closure subset_closure (subset_univ _)).choose

theorem value_polyToCellWkp_ae (T : MeshSimplex[d]) (m k : ℕ)
    (q : Module.polyFunSubmodule Euc[d] k) :
    (TauCeti.Wkp.value m (polyToCellWkp T m k q) : Euc[d] → ℝ)
      =ᵐ[volume.restrict (simplexOpens T)] q.1 :=
  (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact m isOpen_univ
    ((analyticOnNhd_of_mem_polyFunSubmodule q.2).contDiff.of_le le_top).contDiffOn
    (isBounded_simplexOpens T).isCompact_closure subset_closure (subset_univ _)).choose_spec

theorem lpNorm_two_eq_sqrt_setIntegral {E : Type*} [NormedAddCommGroup E]
    (f : Euc[d] → E) (T : MeshSimplex[d])
    (hf : ContinuousOn f T.closedInterior) :
    lpNorm f 2 (volume.restrict (simplexOpens T : Set Euc[d])) =
      Real.sqrt (∫ x in T.closedInterior, ‖f x‖ ^ 2) := by
  have hsub : (simplexOpens T : Set Euc[d]) ⊆ T.closedInterior := by
    rw [coe_simplexOpens]; exact interior_subset
  have hmem : MemLp f 2 (volume.restrict (simplexOpens T : Set Euc[d])) :=
    hf.memLp_restrict_of_subset_isCompact
      (isCompact_closedInterior T) (simplexOpens T).isOpen.measurableSet hsub 2
  have hLp : lpNorm f 2 (volume.restrict (simplexOpens T : Set Euc[d])) = ‖hmem.toLp f‖ := by
    simp only [lpNorm, Lp.norm_def]
    congr 1; exact (eLpNorm_congr_ae hmem.coeFn_toLp).symm
  rw [hLp, ← Real.sqrt_sq (norm_nonneg _), ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
    ← setIntegral_congr_set (ae_eq_volume_simplexOpens T)]
  congr 1
  exact integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])

omit [NeZero d] in
private lemma wkp_value_sub_ae (T : MeshSimplex[d]) (m : ℕ)
    {u₁ u₂ : TauCeti.Wkp volume (simplexOpens T) 2 m} {f₁ f₂ : Euc[d] → ℝ}
    (h1 : (TauCeti.Wkp.value m u₁ : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpens T)] f₁)
    (h2 : (TauCeti.Wkp.value m u₂ : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpens T)] f₂) :
    (TauCeti.Wkp.value m (u₁ - u₂) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpens T)]
      fun x ↦ f₁ x - f₂ x := by
  have hs : TauCeti.Wkp.value m (u₁ - u₂) =
      TauCeti.Wkp.value m u₁ - TauCeti.Wkp.value m u₂ := by
    simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL m) u₁ u₂
  rw [hs]
  filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value m u₁) (TauCeti.Wkp.value m u₂), h1, h2]
    with x hx ha hb
  rw [hx, Pi.sub_apply, ha, hb]

private lemma poly_diff_sobolevSeminorm_le (T : MeshSimplex[d]) (p k : ℕ) (hk : k ≤ p + 1)
    {C_inv : ℝ}
    (hinv_le : ∀ {q : Euc[d] → ℝ}, q ∈ Module.polyFunSubmodule Euc[d] p →
      Real.sqrt (∫ x in T.closedInterior, ‖iteratedFDeriv ℝ k q x‖ ^ 2) ≤
        C_inv * ((Metric.diam T.closedInterior)⁻¹) ^ k *
          Real.sqrt (∫ x in T.closedInterior, q x ^ 2))
    {u₁ u₂ : TauCeti.Wkp volume (simplexOpens T) 2 (p + 1)} {q₁ q₂ : Euc[d] → ℝ}
    (hq₁ : q₁ ∈ Module.polyFunSubmodule Euc[d] p)
    (hq₂ : q₂ ∈ Module.polyFunSubmodule Euc[d] p)
    (hu₁ : (TauCeti.Wkp.value (p + 1) u₁ : Euc[d] → ℝ)
      =ᵐ[volume.restrict (simplexOpens T)] q₁)
    (hu₂ : (TauCeti.Wkp.value (p + 1) u₂ : Euc[d] → ℝ)
      =ᵐ[volume.restrict (simplexOpens T)] q₂) :
    sobolevSeminorm (simplexOpens T) k (p + 1) hk (u₁ - u₂) ≤
      C_inv * ((Metric.diam T.closedInterior)⁻¹) ^ k *
        Real.sqrt (∫ x in T.closedInterior, (q₂ x - q₁ x) ^ 2) := by
  let diff : Euc[d] → ℝ := fun x ↦ q₁ x - q₂ x
  have hmem : diff ∈ Module.polyFunSubmodule Euc[d] p := Submodule.sub_mem _ hq₁ hq₂
  have hcd : ContDiffOn ℝ (p + 1) diff (simplexOpens T) :=
    ((analyticOnNhd_of_mem_polyFunSubmodule hmem).contDiff.of_le le_top).contDiffOn
  rw [sobolevSeminorm_of_contDiffOn (simplexOpens T) k (p + 1) hk (u₁ - u₂) hcd
      (wkp_value_sub_ae T (p + 1) hu₁ hu₂),
    lpNorm_two_eq_sqrt_setIntegral _ T
      ((analyticOnNhd_of_mem_polyFunSubmodule hmem).contDiff.continuous_iteratedFDeriv
        (m := k) le_top).continuousOn]
  have hsq : ∫ x in T.closedInterior, (diff x) ^ 2 =
      ∫ x in T.closedInterior, (q₂ x - q₁ x) ^ 2 := by
    congr 1; ext x; dsimp only [diff]; ring
  rw [← hsq]
  exact hinv_le hmem

/-- **Optimal $H^k(T)$ approximation estimate** (`0 ≤ k ≤ p + 1`, `1 ≤ d ≤ 3`, `1 ≤ p`)
for `optimalCandidateCellPoly` on shape-regular `d`-simplices. The constant `C > 0` depends
only on `d`, `p`, and `σ` (independent of `T`, `k`, `Ω`, `mesh`, and `Q`). -/
theorem exists_optimalCandidate_sobolev_approx (hd : d ≤ 3) {p : ℕ} (hp : 1 ≤ p) (σ : ℝ) :
    ∃ C > 0, ∀ (T : MeshSimplex[d]), IsShapeRegularSimplex T σ →
      ∀ {a b : ℝ} {v : Euc[d] → ℝ},
        ContinuousOn v T.closedInterior →
        (∀ x ∈ T.closedInterior, v x ∈ Set.Icc a b) →
        ∀ (u : TauCeti.Wkp volume (simplexOpens T) 2 (p + 1)),
          (TauCeti.Wkp.value (p + 1) u : Euc[d] → ℝ)
            =ᵐ[volume.restrict (simplexOpens T)] v →
          ∀ (k : ℕ) (hk : k ≤ p + 1),
            sobolevSeminorm (simplexOpens T) k (p + 1) hk
                (u - polyToCellWkp T (p + 1) p (optimalCandidateCellPoly T p a b v)) ≤
              C * (Metric.diam T.closedInterior) ^ (p + 1 - k) *
                sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u := by
  obtain ⟨C_linf, hClinf, hlinf⟩ := exists_linfty_sobolev_approx_simplex (d := d) hd hp σ
  obtain ⟨C_proj, hCproj, hproj_linf⟩ := exists_supNormOn_simplexL2Proj_le (d := d) p
  obtain ⟨C_cmp, hCcmp, hcmp⟩ := exists_optimalCandidate_linfty_sub_l2Proj (d := d) p
  obtain ⟨C_bh, hCbh, hbh⟩ := exists_sobolev_approx_simplex (d := d) p σ
  choose C_inv hCinv_pos hCinv_le using fun k : Fin (p + 2) ↦
    exists_simplicial_poly_iteratedFDeriv_l2_inverse (d := d) p k.1 σ
  let C_inv_max : ℝ := (Finset.univ : Finset (Fin (p + 2))).sup' Finset.univ_nonempty C_inv
  have hCinv_max_pos : 0 < C_inv_max :=
    (hCinv_pos 0).trans_le (Finset.le_sup' C_inv (Finset.mem_univ 0))
  let C_vol : ℝ := Real.sqrt (volume.real (Metric.closedBall (0 : Euc[d]) 1))
  have hCvol_pos : 0 < C_vol := Real.sqrt_pos.mpr <| ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume (0 : Euc[d]) zero_lt_one).ne'
    measure_closedBall_lt_top.ne
  let C : ℝ := C_bh + C_inv_max * C_bh + C_inv_max * C_vol * (C_cmp * (1 + C_proj) * C_linf)
  refine ⟨C, by positivity, fun T hσ {a b v} hv_cont hv_bdd u hu_ae k hk ↦ ?_⟩
  have hdiam_pos : 0 < Metric.diam T.closedInterior := diam_closedInterior_pos T
  have hv_int : IntegrableOn v T.closedInterior volume :=
    hv_cont.integrableOn_compact (isCompact_closedInterior T)
  have hsem_nn : 0 ≤ sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u :=
    sobolevSeminorm_nonneg _ _ _ _ _
  -- Step 1: `L^∞` bound on `Π_T v - Π_T^{L^2} v`
  obtain ⟨q₁, hq₁_mem, w₁, hw₁_cont, hw₁_ae, hw₁_est⟩ := hlinf T hσ u
  have hw₁_eq_v : ∀ x ∈ T.closedInterior, v x = w₁ x := by
    have hae_int : v =ᵐ[volume.restrict (interior T.closedInterior)] w₁ := by
      rw [← coe_simplexOpens T]
      exact hu_ae.symm.trans hw₁_ae
    have heq_int : EqOn v w₁ (interior T.closedInterior) :=
      Measure.eqOn_open_of_ae_eq hae_int isOpen_interior
        (hv_cont.mono interior_subset) (hw₁_cont.mono interior_subset)
    intro x hx
    have hx_cl : x ∈ closure (interior T.closedInterior) := by
      rwa [closure_interior_closedInterior T]
    have hnb : (𝓝[interior T.closedInterior] x).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hx_cl
    exact @tendsto_nhds_unique ℝ Euc[d] _ _ v (𝓝[interior T.closedInterior] x)
      (v x) (w₁ x) hnb
      ((hv_cont x hx).mono_left (nhdsWithin_mono _ interior_subset))
      (((hw₁_cont x hx).mono_left (nhdsWithin_mono _ interior_subset)).congr'
        (eventually_mem_nhdsWithin.mono fun _ hy ↦ (heq_int hy).symm))
  have hsub_q₁ : ∀ x ∈ T.closedInterior, v x - (simplexL2Proj T p v).1 x =
      (v x - q₁ x) - (simplexL2Proj T p (fun y ↦ v y - q₁ y)).1 x := by
    have hproj_sub := simplexL2Proj_sub_poly T p hv_int hq₁_mem
    intro x _
    have h := congrArg (fun q : Module.polyFunSubmodule Euc[d] p ↦ q.1 x) hproj_sub
    change (simplexL2Proj T p v).1 x - q₁ x =
      (simplexL2Proj T p (fun y ↦ v y - q₁ y)).1 x at h
    linarith
  have hv_q₁_sup : supNormOn T.closedInterior (fun x ↦ v x - q₁ x) =
      supNormOn T.closedInterior (fun x ↦ w₁ x - q₁ x) := by
    simp only [supNormOn_def]
    congr 1; ext r; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by dsimp only; rw [hw₁_eq_v x hx]⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by dsimp only; rw [hw₁_eq_v x hx]⟩
  have hM₁ : supNormOn T.closedInterior (fun x ↦ v x - (simplexL2Proj T p v).1 x) ≤
      (1 + C_proj) * C_linf * (Metric.diam T.closedInterior) ^ ((p + 1 : ℝ) - (d : ℝ) / 2) *
        sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u := by
    have hq₁_cont : Continuous q₁ :=
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq₁_mem).1.continuous
    have hsub_cont : ContinuousOn (fun x ↦ v x - q₁ x) T.closedInterior :=
      hv_cont.sub hq₁_cont.continuousOn
    have hsub_int : IntegrableOn (fun x ↦ v x - q₁ x) T.closedInterior volume :=
      hsub_cont.integrableOn_compact (isCompact_closedInterior T)
    have hbdd_vq : BddAbove ((fun x ↦ |v x - q₁ x|) '' T.closedInterior) :=
      ((isCompact_closedInterior T).image_of_continuousOn hsub_cont.abs).bddAbove
    have hproj_b := hproj_linf T (supNormOn_nonneg (fun x ↦ v x - q₁ x)) hsub_int
      fun x hx ↦ abs_apply_le_supNormOn hbdd_vq hx
    have hbdd_p : BddAbove
        ((fun x ↦ |(simplexL2Proj T p (fun y ↦ v y - q₁ y)).1 x|) '' T.closedInterior) :=
      ((isCompact_closedInterior T).image
        (continuous_simplexL2Proj T p (fun y ↦ v y - q₁ y)).abs).bddAbove
    have hle_sup : supNormOn T.closedInterior (fun x ↦ v x - (simplexL2Proj T p v).1 x) ≤
        (1 + C_proj) * supNormOn T.closedInterior (fun x ↦ v x - q₁ x) := by
      refine supNormOn_le_of_forall (nonempty_closedInterior T) fun x hx ↦ ?_
      rw [hsub_q₁ x hx]
      calc |(v x - q₁ x) - (simplexL2Proj T p (fun y ↦ v y - q₁ y)).1 x|
          ≤ |v x - q₁ x| + |(simplexL2Proj T p (fun y ↦ v y - q₁ y)).1 x| := abs_sub _ _
        _ ≤ supNormOn T.closedInterior (fun y ↦ v y - q₁ y) +
              C_proj * supNormOn T.closedInterior (fun y ↦ v y - q₁ y) :=
            add_le_add (abs_apply_le_supNormOn hbdd_vq hx)
              ((abs_apply_le_supNormOn hbdd_p hx).trans hproj_b)
        _ = (1 + C_proj) * supNormOn T.closedInterior (fun y ↦ v y - q₁ y) := by ring
    calc supNormOn T.closedInterior (fun x ↦ v x - (simplexL2Proj T p v).1 x)
        ≤ (1 + C_proj) * supNormOn T.closedInterior (fun x ↦ w₁ x - q₁ x) := by
          rwa [← hv_q₁_sup]
      _ ≤ (1 + C_proj) * (C_linf *
            (Metric.diam T.closedInterior) ^ ((p + 1 : ℝ) - (d : ℝ) / 2) *
            sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u) :=
          mul_le_mul_of_nonneg_left hw₁_est (by positivity)
      _ = (1 + C_proj) * C_linf *
            (Metric.diam T.closedInterior) ^ ((p + 1 : ℝ) - (d : ℝ) / 2) *
            sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u := by ring
  have hopt_l2_diff : Real.sqrt (∫ x in T.closedInterior,
      ((optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x - (simplexL2Proj T p v).1 x) ^ 2) ≤
      C_vol * (C_cmp * (1 + C_proj) * C_linf) * (Metric.diam T.closedInterior) ^ (p + 1) *
        sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u := by
    have hlinf_diff := ((hcmp T hv_int hv_bdd).1).trans
      (mul_le_mul_of_nonneg_left hM₁ hCcmp.le)
    have hcont_diff : Continuous (fun x ↦
        (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x - (simplexL2Proj T p v).1 x) :=
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (optimalCandidateCellPoly T p a b v).2).1.continuous.sub
        (continuous_simplexL2Proj T p v)
    have hbdd_diff : BddAbove ((fun x ↦
        |(optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x -
          (simplexL2Proj T p v).1 x|) '' T.closedInterior) :=
      ((isCompact_closedInterior T).image hcont_diff.abs).bddAbove
    set S_sup := supNormOn T.closedInterior (fun x ↦
      (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x - (simplexL2Proj T p v).1 x)
    have hint_le : ∫ x in T.closedInterior,
        ((optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x -
          (simplexL2Proj T p v).1 x) ^ 2 ≤
        volume.real T.closedInterior * S_sup ^ 2 := by
      calc ∫ x in T.closedInterior,
              ((optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x -
                (simplexL2Proj T p v).1 x) ^ 2
          ≤ ∫ _x in T.closedInterior, S_sup ^ 2 :=
            setIntegral_mono_on
              ((hcont_diff.pow 2).continuousOn.integrableOn_compact (isCompact_closedInterior T))
              (integrableOn_const (isCompact_closedInterior T).measure_lt_top.ne)
              (isClosed_closedInterior T).measurableSet fun x hx ↦ by
                have h := abs_apply_le_supNormOn hbdd_diff hx
                simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = volume.real T.closedInterior * S_sup ^ 2 := by rw [setIntegral_const, smul_eq_mul]
    have hvol_sqrt : Real.sqrt (volume.real T.closedInterior) ≤
        C_vol * (Metric.diam T.closedInterior) ^ ((d : ℝ) / 2) := by
      have hvle := volume_real_closedInterior_le T
      have hsq : Real.sqrt ((Metric.diam T.closedInterior) ^ d *
          volume.real (Metric.closedBall (0 : Euc[d]) 1)) =
          C_vol * (Metric.diam T.closedInterior) ^ ((d : ℝ) / 2) := by
        rw [Real.sqrt_mul (pow_nonneg Metric.diam_nonneg d), Real.sqrt_eq_rpow,
          ← Real.rpow_natCast (Metric.diam T.closedInterior) d,
          ← Real.rpow_mul Metric.diam_nonneg]
        change (Metric.diam T.closedInterior) ^ ((d : ℝ) * (1 / 2)) * C_vol = _
        ring_nf
      exact (Real.sqrt_le_sqrt hvle).trans_eq hsq
    have hpow_comb : (Metric.diam T.closedInterior) ^ ((d : ℝ) / 2) *
        (Metric.diam T.closedInterior) ^ ((p + 1 : ℝ) - (d : ℝ) / 2) =
        (Metric.diam T.closedInterior) ^ (p + 1) := by
      rw [← Real.rpow_add hdiam_pos, ← Real.rpow_natCast]
      congr 1; push_cast; ring
    calc Real.sqrt (∫ x in T.closedInterior,
            ((optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x -
              (simplexL2Proj T p v).1 x) ^ 2)
        ≤ Real.sqrt (volume.real T.closedInterior * S_sup ^ 2) := Real.sqrt_le_sqrt hint_le
      _ = Real.sqrt (volume.real T.closedInterior) * S_sup := by
          rw [Real.sqrt_mul measureReal_nonneg, Real.sqrt_sq (supNormOn_nonneg _)]
      _ ≤ (C_vol * (Metric.diam T.closedInterior) ^ ((d : ℝ) / 2)) *
            (C_cmp * ((1 + C_proj) * C_linf *
              (Metric.diam T.closedInterior) ^ ((p + 1 : ℝ) - (d : ℝ) / 2) *
              sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u)) :=
          mul_le_mul hvol_sqrt hlinf_diff (supNormOn_nonneg _) (by positivity)
      _ = C_vol * (C_cmp * (1 + C_proj) * C_linf) *
            ((Metric.diam T.closedInterior) ^ ((d : ℝ) / 2) *
              (Metric.diam T.closedInterior) ^ ((p + 1 : ℝ) - (d : ℝ) / 2)) *
            sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u := by ring
      _ = _ := by rw [hpow_comb]
  -- Step 2: `H^k` Bramble-Hilbert polynomial `q₂` and triangle decomposition
  obtain ⟨q₂, hq₂_mem, q₂Wkp, hq₂_ae, hq₂_est⟩ := hbh T hσ u
  let vTildeWkp := polyToCellWkp T (p + 1) p (simplexL2Proj T p v)
  let optWkp := polyToCellWkp T (p + 1) p (optimalCandidateCellPoly T p a b v)
  have hpow_sub : (Metric.diam T.closedInterior)⁻¹ ^ k *
      (Metric.diam T.closedInterior) ^ (p + 1) = (Metric.diam T.closedInterior) ^ (p + 1 - k) := by
    have hpow : (Metric.diam T.closedInterior) ^ (p + 1) =
        (Metric.diam T.closedInterior) ^ k * (Metric.diam T.closedInterior) ^ (p + 1 - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [inv_pow, hpow, inv_mul_cancel_left₀ (pow_ne_zero k hdiam_pos.ne')]
  have hCinv_k : C_inv ⟨k, Nat.lt_succ_of_le hk⟩ ≤ C_inv_max :=
    Finset.le_sup' C_inv (Finset.mem_univ _)
  have h_opt_vt_Hk : sobolevSeminorm (simplexOpens T) k (p + 1) hk (vTildeWkp - optWkp) ≤
      (C_inv_max * C_vol * (C_cmp * (1 + C_proj) * C_linf)) *
        (Metric.diam T.closedInterior) ^ (p + 1 - k) *
        sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u := by
    have hpd := poly_diff_sobolevSeminorm_le T p k hk
      (hCinv_le ⟨k, Nat.lt_succ_of_le hk⟩ T hσ) (simplexL2Proj T p v).2
      (optimalCandidateCellPoly T p a b v).2
      (value_polyToCellWkp_ae T (p + 1) p (simplexL2Proj T p v))
      (value_polyToCellWkp_ae T (p + 1) p (optimalCandidateCellPoly T p a b v))
    calc sobolevSeminorm (simplexOpens T) k (p + 1) hk (vTildeWkp - optWkp)
        ≤ C_inv ⟨k, Nat.lt_succ_of_le hk⟩ * ((Metric.diam T.closedInterior)⁻¹) ^ k *
            Real.sqrt (∫ x in T.closedInterior,
              ((optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x -
                (simplexL2Proj T p v).1 x) ^ 2) := hpd
      _ ≤ C_inv_max * ((Metric.diam T.closedInterior)⁻¹) ^ k *
            (C_vol * (C_cmp * (1 + C_proj) * C_linf) * (Metric.diam T.closedInterior) ^ (p + 1) *
              sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hCinv_k (by positivity)) hopt_l2_diff
            (Real.sqrt_nonneg _) (by positivity)
      _ = (C_inv_max * C_vol * (C_cmp * (1 + C_proj) * C_linf)) *
            (((Metric.diam T.closedInterior)⁻¹) ^ k * (Metric.diam T.closedInterior) ^ (p + 1)) *
            sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u := by ring
      _ = _ := by rw [hpow_sub]
  have h_vt_q₂_L2 : Real.sqrt (∫ x in T.closedInterior,
      ((simplexL2Proj T p v).1 x - q₂ x) ^ 2) ≤
      C_bh * (Metric.diam T.closedInterior) ^ (p + 1) *
        sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u := by
    have hproj_sub := simplexL2Proj_sub_poly T p hv_int hq₂_mem
    have hmem_sub : MemLp (fun y ↦ v y - q₂ y) 2 (volume.restrict T.closedInterior) :=
      (hv_cont.sub (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        hq₂_mem).1.continuous.continuousOn).memLp_restrict_of_subset_isCompact
        (isCompact_closedInterior T) (isClosed_closedInterior T).measurableSet subset_rfl 2
    have hstab := sqrt_setIntegral_simplexL2Proj_sq_le T p hmem_sub
    have heq_sub : ∀ x, (simplexL2Proj T p v).1 x - q₂ x =
        (simplexL2Proj T p (fun y ↦ v y - q₂ y)).1 x := fun x ↦
      congrArg (fun q : Module.polyFunSubmodule Euc[d] p ↦ q.1 x) hproj_sub
    have hL2_uq₂ : Real.sqrt (∫ x in T.closedInterior, (v x - q₂ x) ^ 2) =
        sobolevSeminorm (simplexOpens T) 0 (p + 1) (Nat.zero_le _) (u - q₂Wkp) := by
      rw [sobolevSeminorm_zero_order, ← Real.sqrt_sq (norm_nonneg _),
        ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
        ← setIntegral_congr_set (ae_eq_volume_simplexOpens T)]
      congr 1; refine integral_congr_ae
        ((wkp_value_sub_ae T (p + 1) hu_ae hq₂_ae).symm.mono fun x hx ↦ ?_)
      dsimp only; rw [← hx, Real.norm_eq_abs, sq_abs]
    simp_rw [heq_sub]
    calc Real.sqrt (∫ x in T.closedInterior,
            ((simplexL2Proj T p (fun y ↦ v y - q₂ y)).1 x) ^ 2)
        ≤ Real.sqrt (∫ x in T.closedInterior, (v x - q₂ x) ^ 2) := hstab
      _ = sobolevSeminorm (simplexOpens T) 0 (p + 1) (Nat.zero_le _) (u - q₂Wkp) := hL2_uq₂
      _ ≤ C_bh * (Metric.diam T.closedInterior) ^ (p + 1 - 0) *
            sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u :=
          hq₂_est 0 (Nat.zero_le _)
      _ = C_bh * (Metric.diam T.closedInterior) ^ (p + 1) *
            sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u := by simp
  have h_q₂_vt_Hk : sobolevSeminorm (simplexOpens T) k (p + 1) hk (q₂Wkp - vTildeWkp) ≤
      (C_inv_max * C_bh) * (Metric.diam T.closedInterior) ^ (p + 1 - k) *
        sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u := by
    have hpd := poly_diff_sobolevSeminorm_le T p k hk
      (hCinv_le ⟨k, Nat.lt_succ_of_le hk⟩ T hσ) hq₂_mem (simplexL2Proj T p v).2 hq₂_ae
      (value_polyToCellWkp_ae T (p + 1) p (simplexL2Proj T p v))
    calc sobolevSeminorm (simplexOpens T) k (p + 1) hk (q₂Wkp - vTildeWkp)
        ≤ C_inv ⟨k, Nat.lt_succ_of_le hk⟩ * ((Metric.diam T.closedInterior)⁻¹) ^ k *
            Real.sqrt (∫ x in T.closedInterior, ((simplexL2Proj T p v).1 x - q₂ x) ^ 2) :=
          hpd
      _ ≤ C_inv_max * ((Metric.diam T.closedInterior)⁻¹) ^ k *
            (C_bh * (Metric.diam T.closedInterior) ^ (p + 1) *
              sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hCinv_k (by positivity)) h_vt_q₂_L2
            (Real.sqrt_nonneg _) (by positivity)
      _ = (C_inv_max * C_bh) *
            (((Metric.diam T.closedInterior)⁻¹) ^ k * (Metric.diam T.closedInterior) ^ (p + 1)) *
            sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u := by ring
      _ = _ := by rw [hpow_sub]
  have hsplit : u - optWkp = (u - q₂Wkp) + ((q₂Wkp - vTildeWkp) + (vTildeWkp - optWkp)) := by
    abel
  rw [hsplit]
  calc sobolevSeminorm (simplexOpens T) k (p + 1) hk
          ((u - q₂Wkp) + ((q₂Wkp - vTildeWkp) + (vTildeWkp - optWkp)))
      ≤ sobolevSeminorm (simplexOpens T) k (p + 1) hk (u - q₂Wkp) +
          sobolevSeminorm (simplexOpens T) k (p + 1) hk
            ((q₂Wkp - vTildeWkp) + (vTildeWkp - optWkp)) :=
        sobolevSeminorm_add_le _ _ _ _ _ _
    _ ≤ sobolevSeminorm (simplexOpens T) k (p + 1) hk (u - q₂Wkp) +
          (sobolevSeminorm (simplexOpens T) k (p + 1) hk (q₂Wkp - vTildeWkp) +
            sobolevSeminorm (simplexOpens T) k (p + 1) hk (vTildeWkp - optWkp)) :=
        add_le_add le_rfl (sobolevSeminorm_add_le _ _ _ _ _ _)
    _ ≤ C_bh * (Metric.diam T.closedInterior) ^ (p + 1 - k) *
            sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u +
          ((C_inv_max * C_bh) * (Metric.diam T.closedInterior) ^ (p + 1 - k) *
              sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u +
            (C_inv_max * C_vol * (C_cmp * (1 + C_proj) * C_linf)) *
              (Metric.diam T.closedInterior) ^ (p + 1 - k) *
              sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u) :=
        add_le_add (hq₂_est k hk) (add_le_add h_q₂_vt_Hk h_opt_vt_Hk)
    _ = C * (Metric.diam T.closedInterior) ^ (p + 1 - k) *
          sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u := by
        dsimp only [C]; ring

end OptimalRates

/-! ### 4. Minimal-Regularity Convergence as `h → 0` and `L^2`/`H^1` Corollaries -/

section Convergence

variable {d : ℕ} [NeZero d]

/-- Explicit `L^2(T)` and `H^1(T)` corollaries of
`exists_optimalCandidate_sobolev_approx`. -/
theorem exists_optimalCandidate_l2_and_h1_approx (hd : d ≤ 3) {p : ℕ} (hp : 1 ≤ p)
    (σ : ℝ) :
    ∃ C > 0, ∀ (T : MeshSimplex[d]), IsShapeRegularSimplex T σ →
      ∀ {a b : ℝ} {v : Euc[d] → ℝ},
        ContinuousOn v T.closedInterior →
        (∀ x ∈ T.closedInterior, v x ∈ Set.Icc a b) →
        ∀ (u : TauCeti.Wkp volume (simplexOpens T) 2 (p + 1)),
          (TauCeti.Wkp.value (p + 1) u : Euc[d] → ℝ)
            =ᵐ[volume.restrict (simplexOpens T)] v →
          Real.sqrt (∫ x in T.closedInterior,
              (v x - (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x) ^ 2) ≤
            C * (Metric.diam T.closedInterior) ^ (p + 1) *
              sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u ∧
          Real.sqrt (∫ x in interior T.closedInterior,
              ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder p u) x -
                gradient (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x‖ ^ 2) ≤
            C * (Metric.diam T.closedInterior) ^ p *
              sobolevSeminorm (simplexOpens T) (p + 1) (p + 1) le_rfl u := by
  obtain ⟨C, hC, hsob⟩ := exists_optimalCandidate_sobolev_approx (d := d) hd hp σ
  refine ⟨C, hC, fun T hσ {a b v} hv_cont hv_bdd u hu_ae ↦ ?_⟩
  let opt := optimalCandidateCellPoly T p a b v
  let optWkp := polyToCellWkp T (p + 1) p opt
  have h0 := hsob T hσ hv_cont hv_bdd u hu_ae 0 (Nat.zero_le _)
  have h1 := hsob T hσ hv_cont hv_bdd u hu_ae 1 (by omega)
  have hL2 : Real.sqrt (∫ x in T.closedInterior, (v x - (opt : Euc[d] → ℝ) x) ^ 2) =
      sobolevSeminorm (simplexOpens T) 0 (p + 1) (Nat.zero_le _) (u - optWkp) := by
    rw [sobolevSeminorm_zero_order, ← Real.sqrt_sq (norm_nonneg _),
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
      ← setIntegral_congr_set (ae_eq_volume_simplexOpens T)]
    congr 1; refine integral_congr_ae
      ((wkp_value_sub_ae T (p + 1) hu_ae (value_polyToCellWkp_ae T (p + 1) p opt)).symm.mono
        fun x hx ↦ ?_)
    dsimp only; rw [← hx, Real.norm_eq_abs, sq_abs]
  have hH1 : Real.sqrt (∫ x in interior T.closedInterior,
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder p u) x -
          gradient (opt : Euc[d] → ℝ) x‖ ^ 2) =
      sobolevSeminorm (simplexOpens T) 1 (p + 1) (by omega) (u - optWkp) := by
    rw [sobolevSeminorm_succ_order]
    have hfo_lo : ∀ w : TauCeti.Wkp volume (simplexOpens T) 2 (p + 1),
        TauCeti.Wkp.firstOrder p w = lowerOrderN (simplexOpens T) (by omega : 1 ≤ p + 1) w :=
      fun w ↦ TauCeti.Wkp.ext 1 ((TauCeti.Wkp.value_one _).trans
        ((TauCeti.Wkp.value_firstOrder p w).trans
          (value_lowerOrderN (simplexOpens T) (by omega : 1 ≤ p + 1) w).symm))
    have hcoe : (simplexOpens T : Set Euc[d]) = (simplexOpen T : Set Euc[d]) := by
      rw [coe_simplexOpens, coe_simplexOpen]
    have hmem1 : MemLp (opt : Euc[d] → ℝ) 2
        (volume.restrict (simplexOpens T : Set Euc[d])) := by
      rw [hcoe]; exact memLp_poly_simplexOpen T opt
    have hmem2 : MemLp (gradient (opt : Euc[d] → ℝ)) 2
        (volume.restrict (simplexOpens T : Set Euc[d])) := by
      rw [hcoe]; exact memLp_polyGrad_simplexOpen T opt
    have hopt_cd : ContDiffOn ℝ 1 (opt : Euc[d] → ℝ) (simplexOpens T) :=
      ((analyticOnNhd_of_mem_polyFunSubmodule opt.2).contDiff.of_le le_top).contDiffOn
    have hopt_w1p : TauCeti.Wkp.firstOrder p optWkp =
        TauCeti.W1p.mk (hmem1.toLp (opt : Euc[d] → ℝ))
          (hmem2.toLp (gradient (opt : Euc[d] → ℝ)))
          (by
            have h := ((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hopt_cd).congr_ae
              hmem1.coeFn_toLp.symm).congr_ae_deriv
              (by filter_upwards [hmem2.coeFn_toLp]
                    with x hx; exact congrArg (innerSL ℝ) hx.symm)
            exact h) := by
      apply TauCeti.W1p.ext_value; apply Lp.ext
      rw [TauCeti.W1p.value_mk]
      exact (TauCeti.Wkp.value_firstOrder p optWkp).symm ▸
        (value_polyToCellWkp_ae T (p + 1) p opt).trans hmem1.coeFn_toLp.symm
    have hgrad_sub : TauCeti.Wkp.iteratedGradient 0
        (lowerOrderN (simplexOpens T) (by omega : 1 ≤ p + 1) (u - optWkp)) =
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder p u) -
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder p optWkp) := by
      have hsub_fo : TauCeti.Wkp.firstOrder p (u - optWkp) =
          TauCeti.Wkp.firstOrder p u - TauCeti.Wkp.firstOrder p optWkp := by
        simpa only [← TauCeti.Wkp.firstOrderL_apply] using
          map_sub (TauCeti.Wkp.firstOrderL p) u optWkp
      rw [TauCeti.Wkp.iteratedGradient_zero, ← hfo_lo (u - optWkp), hsub_fo,
        TauCeti.W1p.gradient_sub]
    rw [hgrad_sub, ← Real.sqrt_sq (norm_nonneg _),
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq, ← coe_simplexOpens T]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder p u))
        (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder p optWkp)),
      hmem2.coeFn_toLp] with x hx hpoly
    rw [hx, Pi.sub_apply, hopt_w1p, TauCeti.W1p.gradient_mk, hpoly]
  exact ⟨hL2 ▸ by simpa using h0, hH1 ▸ by simpa using h1⟩

/-- **$H^1$ stability of `simplexL2Proj T p`** for `W^{1,2}(simplexOpens T)` functions on
shape-regular `d`-simplices. The constant `C > 0` depends only on `d`, `p`, and `σ`. -/
theorem exists_h1_stability_simplexL2Proj (p : ℕ) (σ : ℝ) :
    ∃ C > 0, ∀ (T : MeshSimplex[d]), IsShapeRegularSimplex T σ →
      ∀ (u : TauCeti.W1p volume (simplexOpens T) 2),
        Real.sqrt (∫ x in T.closedInterior,
            ‖fderiv ℝ (simplexL2Proj T p (TauCeti.W1p.value u)).1 x‖ ^ 2) ≤
          C * ‖TauCeti.W1p.gradient u‖ := by
  obtain ⟨C_inv, hCinv_pos, hCinv⟩ := exists_simplicial_poly_fderiv_l2_inverse (d := d) p σ
  refine ⟨C_inv * max σ 2 ^ d,
    mul_pos hCinv_pos (pow_pos (by positivity) d), fun T hσ u ↦ ?_⟩
  have hdiam_pos : 0 < Metric.diam T.closedInterior := diam_closedInterior_pos T
  have hσ_pos : 0 < σ := by linarith [two_le_of_isShapeRegularSimplex hσ]
  have hσ_le : σ ≤ max σ 2 := le_max_left σ 2
  have hσ_reg : IsShapeRegularSimplex T (max σ 2) :=
    le_trans hσ (mul_le_mul_of_nonneg_right hσ_le (simplexInradius_pos T).le)
  let f : Euc[d] → ℝ := (TauCeti.W1p.value u : Euc[d] → ℝ)
  have hf_mem_open : MemLp f 2 (volume.restrict (simplexOpens T : Set Euc[d])) := Lp.memLp _
  have hf_mem : MemLp f 2 (volume.restrict T.closedInterior) := by
    rwa [← Measure.restrict_congr_set (ae_eq_volume_simplexOpens T)]
  have : IsFiniteMeasure (volume.restrict T.closedInterior) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedInterior T).measure_lt_top⟩
  have hf_int : IntegrableOn f T.closedInterior volume := hf_mem.integrable one_le_two
  let c : ℝ := ⨍ y in T.closedInterior, f y
  let g : Euc[d] → ℝ := fun x ↦ f x - c
  have hg_mem : MemLp g 2 (volume.restrict T.closedInterior) :=
    hf_mem.sub (memLp_closedInterior_continuous continuous_const)
  have hfd_eq : fderiv ℝ (simplexL2Proj T p f).1 = fderiv ℝ (simplexL2Proj T p g).1 := by
    ext x v
    have hsub := simplexL2Proj_sub_const T p hf_int c
    rw [show g = fun y ↦ f y - c from rfl, hsub]
    have hdiff := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (simplexL2Proj T p f).2).1 x
    have hfd_sub : fderiv ℝ (fun y ↦ (simplexL2Proj T p f).1 y - c) x =
        fderiv ℝ (simplexL2Proj T p f).1 x := by
      simpa [Pi.sub_def] using fderiv_sub hdiff (differentiableAt_const c)
    rw [hfd_sub]
  have h1 :
      Real.sqrt (∫ x in T.closedInterior, ‖fderiv ℝ (simplexL2Proj T p g).1 x‖ ^ 2) ≤
      C_inv * (Metric.diam T.closedInterior)⁻¹ *
        Real.sqrt (∫ x in T.closedInterior, ((simplexL2Proj T p g).1 x) ^ 2) :=
    hCinv T hσ (simplexL2Proj T p g).2
  have h2 : Real.sqrt (∫ x in T.closedInterior, ((simplexL2Proj T p g).1 x) ^ 2) ≤
      Real.sqrt (∫ x in T.closedInterior, (g x) ^ 2) :=
    sqrt_setIntegral_simplexL2Proj_sq_le T p hg_mem
  have h3 : Real.sqrt (∫ x in T.closedInterior, (g x) ^ 2) ≤
      max σ 2 ^ d * Metric.diam T.closedInterior * ‖TauCeti.W1p.gradient u‖ :=
    sqrt_setIntegral_sub_setAverage_sq_le_simplex hσ_reg u
  rw [hfd_eq]
  calc Real.sqrt (∫ x in T.closedInterior, ‖fderiv ℝ (simplexL2Proj T p g).1 x‖ ^ 2)
      ≤ C_inv * (Metric.diam T.closedInterior)⁻¹ *
          Real.sqrt (∫ x in T.closedInterior, ((simplexL2Proj T p g).1 x) ^ 2) := h1
    _ ≤ C_inv * (Metric.diam T.closedInterior)⁻¹ *
          Real.sqrt (∫ x in T.closedInterior, (g x) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ C_inv * (Metric.diam T.closedInterior)⁻¹ *
          (max σ 2 ^ d * Metric.diam T.closedInterior * ‖TauCeti.W1p.gradient u‖) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = C_inv * max σ 2 ^ d * ‖TauCeti.W1p.gradient u‖ := by
        field_simp [hdiam_pos.ne']

/-- **Minimal-regularity `L^∞` convergence**: for `v ∈ C(\bar{Ω}; [a, b])`,
`max_{T ∈ mesh} ‖v - Π_T v‖_{L^∞(T)} → 0` as `simplexMeshDiam mesh → 0`, uniformly
across shape-regularities `σ` and quasi-uniformity ratios `Q`. -/
theorem optimalCandidate_linfty_tendsto_zero (p : ℕ) {Ω : Set Euc[d]}
    (hΩ_bdd : IsBounded Ω) {a b : ℝ} {v : Euc[d] → ℝ}
    (hv_cont : ContinuousOn v (closure Ω))
    (hv_bdd : ∀ x ∈ closure Ω, v x ∈ Set.Icc a b) :
    ∀ ε > 0, ∃ h₀ > 0, ∀ {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q),
      simplexMeshDiam mesh < h₀ →
      ∀ T : {S // S ∈ mesh},
        supNormOn T.1.closedInterior
          (fun x ↦ v x -
            ((optimalCandidate hmesh p a b v).cellPoly T : Euc[d] → ℝ) x) < ε := by
  obtain ⟨C_cmp, hCcmp, hcmp⟩ := exists_optimalCandidate_linfty_sub_l2Proj (d := d) p
  obtain ⟨C_proj, hCproj, hproj⟩ := exists_supNormOn_simplexL2Proj_le (d := d) p
  have huc : UniformContinuousOn v (closure Ω) :=
    hΩ_bdd.isCompact_closure.uniformContinuousOn_of_continuous hv_cont
  intro ε hε
  let η : ℝ := ε / (2 * C_cmp * (1 + C_proj))
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨δ, hδ, fun {mesh σ Q} hmesh hdiam T ↦ ?_⟩
  have hT_diam : Metric.diam T.1.closedInterior < δ :=
    (FiniteElement.le_simplexMeshDiam T.2).trans_lt hdiam
  have hT_sub : T.1.closedInterior ⊆ closure Ω := hmesh.closedInterior_subset_closure T.2
  have hv_cont_T : ContinuousOn v T.1.closedInterior := hv_cont.mono hT_sub
  have hv_int_T : IntegrableOn v T.1.closedInterior volume :=
    hv_cont_T.integrableOn_compact (isCompact_closedInterior T.1)
  let x₀ : Euc[d] := T.1.points 0
  have hx₀ : x₀ ∈ T.1.closedInterior := T.1.point_mem_closedInterior 0
  let c : ℝ := v x₀
  have hc_mem : (fun _ : Euc[d] ↦ c) ∈ Module.polyFunSubmodule Euc[d] p :=
    const_mem_polyFunSubmodule p c
  have hsub_c : ∀ x ∈ T.1.closedInterior, v x - (simplexL2Proj T.1 p v).1 x =
      (v x - c) - (simplexL2Proj T.1 p (fun y ↦ v y - c)).1 x := by
    have hps := simplexL2Proj_sub_poly T.1 p hv_int_T hc_mem
    intro x _
    have h := congrArg (fun q : Module.polyFunSubmodule Euc[d] p ↦ q.1 x) hps
    change (simplexL2Proj T.1 p v).1 x - c = (simplexL2Proj T.1 p (fun y ↦ v y - c)).1 x at h
    linarith
  have hdiff_bdd : ∀ x ∈ T.1.closedInterior, |v x - c| ≤ η := fun x hx ↦ by
    have hdist : dist x x₀ < δ :=
      (Metric.dist_le_diam_of_mem (isBounded_closedInterior T.1) hx hx₀).trans_lt hT_diam
    exact (hδ_unif x (hT_sub hx) x₀ (hT_sub hx₀) hdist).le
  have hvc_int : IntegrableOn (fun y ↦ v y - c) T.1.closedInterior volume :=
    (hv_cont_T.sub continuousOn_const).integrableOn_compact (isCompact_closedInterior T.1)
  have hproj_b := hproj T.1 hη.le hvc_int hdiff_bdd
  have hbdd_p : BddAbove
      ((fun x ↦ |(simplexL2Proj T.1 p (fun y ↦ v y - c)).1 x|) '' T.1.closedInterior) :=
    ((isCompact_closedInterior T.1).image
      (continuous_simplexL2Proj T.1 p (fun y ↦ v y - c)).abs).bddAbove
  have hvt_err : supNormOn T.1.closedInterior (fun x ↦ v x - (simplexL2Proj T.1 p v).1 x) ≤
      (1 + C_proj) * η := by
    refine supNormOn_le_of_forall (nonempty_closedInterior T.1) fun x hx ↦ ?_
    rw [hsub_c x hx]
    calc |(v x - c) - (simplexL2Proj T.1 p (fun y ↦ v y - c)).1 x|
        ≤ |v x - c| + |(simplexL2Proj T.1 p (fun y ↦ v y - c)).1 x| := abs_sub _ _
      _ ≤ η + C_proj * η :=
          add_le_add (hdiff_bdd x hx) ((abs_apply_le_supNormOn hbdd_p hx).trans hproj_b)
      _ = (1 + C_proj) * η := by ring
  rw [optimalCandidate_cellPoly]
  calc supNormOn T.1.closedInterior
          (fun x ↦ v x - (optimalCandidateCellPoly T.1 p a b v : Euc[d] → ℝ) x)
      ≤ C_cmp * supNormOn T.1.closedInterior (fun x ↦ v x - (simplexL2Proj T.1 p v).1 x) :=
        (hcmp T.1 hv_int_T fun x hx ↦ hv_bdd x (hT_sub hx)).2
    _ ≤ C_cmp * ((1 + C_proj) * η) := mul_le_mul_of_nonneg_left hvt_err hCcmp.le
    _ = ε / 2 := by dsimp only [η]; field_simp [hCcmp.ne']
    _ < ε := half_lt_self hε

/-- **Minimal-regularity `L^2(Ω)` convergence**: for `v ∈ C(\bar{Ω}; [a, b])`,
`‖v - Π_h v‖_{L^2(Ω)} → 0` as `simplexMeshDiam mesh → 0`. -/
theorem optimalCandidate_l2_tendsto_zero (p : ℕ) {Ω : Set Euc[d]}
    (hΩ_bdd : IsBounded Ω) {a b : ℝ} {v : Euc[d] → ℝ}
    (hv_cont : ContinuousOn v (closure Ω))
    (hv_bdd : ∀ x ∈ closure Ω, v x ∈ Set.Icc a b) :
    ∀ ε > 0, ∃ h₀ > 0, ∀ {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q),
      simplexMeshDiam mesh < h₀ →
      Real.sqrt (∫ x in Ω, (v x - (optimalCandidate hmesh p a b v) x) ^ 2) < ε := by
  intro ε hε
  let M_vol : ℝ := Real.sqrt (volume.real (closure Ω)) + 1
  have hM_pos : 0 < M_vol := by positivity
  obtain ⟨h₀, hh₀, hlinf⟩ := optimalCandidate_linfty_tendsto_zero p hΩ_bdd hv_cont hv_bdd
    (ε / M_vol) (div_pos hε hM_pos)
  refine ⟨h₀, hh₀, fun {mesh σ Q} hmesh hdiam ↦ ?_⟩
  let opt := optimalCandidate hmesh p a b v
  have hv_cont_T : ∀ T ∈ mesh, ContinuousOn v T.closedInterior := fun T hT ↦
    hv_cont.mono (hmesh.closedInterior_subset_closure hT)
  have hcell_int :
      ∀ T ∈ mesh, IntegrableOn (fun x ↦ (v x - opt x) ^ 2) T.closedInterior volume :=
    fun T hT ↦ by
      have hsub : IntegrableOn (fun x ↦
          (v x - ((opt.cellPoly ⟨T, hT⟩ : Euc[d] → ℝ) x)) ^ 2) T.closedInterior volume := by
        have hpc : Continuous (opt.cellPoly ⟨T, hT⟩ : Euc[d] → ℝ) :=
          (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
            (opt.cellPoly ⟨T, hT⟩).2).1.continuous
        exact (((hv_cont_T T hT).sub hpc.continuousOn).pow 2).integrableOn_compact
          (isCompact_closedInterior T)
      refine hsub.congr_fun_ae ?_
      filter_upwards [opt.ae_eq_cellPoly ⟨T, hT⟩] with x hx
      rw [hx]
  have hint_dom : IntegrableOn (fun x ↦ (v x - opt x) ^ 2) Ω volume := by
    rw [integrableOn_congr_set_ae hmesh.ae_eq_closure, ← hmesh.iUnion_closedInterior,
      integrableOn_finset_iUnion]
    exact hcell_int
  have hvol_eq : volume.real Ω = ∑ T ∈ mesh, volume.real T.closedInterior := by
    have h1 := hmesh.setIntegral_eq_sum_closedInterior
      (integrableOn_const (hΩ_bdd.measure_lt_top.ne) :
        IntegrableOn (fun _ : Euc[d] ↦ (1 : ℝ)) Ω volume)
    simpa [setIntegral_const, smul_eq_mul] using h1
  have hsum_le :
      ∫ x in Ω, (v x - opt x) ^ 2 ≤ volume.real (closure Ω) * (ε / M_vol) ^ 2 := by
    rw [hmesh.setIntegral_eq_sum_closedInterior hint_dom]
    have hcell_le : ∀ T ∈ mesh, ∫ x in T.closedInterior, (v x - opt x) ^ 2 ≤
        volume.real T.closedInterior * (ε / M_vol) ^ 2 := fun T hT ↦ by
      have hpc : Continuous (opt.cellPoly ⟨T, hT⟩ : Euc[d] → ℝ) :=
        (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
          (opt.cellPoly ⟨T, hT⟩).2).1.continuous
      have hbdd : BddAbove ((fun x ↦ |v x - (opt.cellPoly ⟨T, hT⟩ : Euc[d] → ℝ) x|) ''
          T.closedInterior) :=
        ((isCompact_closedInterior T).image_of_continuousOn
          ((hv_cont_T T hT).sub hpc.continuousOn).abs).bddAbove
      have heq_ae : (fun x ↦ (v x - opt x) ^ 2) =ᵐ[volume.restrict T.closedInterior]
          fun x ↦ (v x - (opt.cellPoly ⟨T, hT⟩ : Euc[d] → ℝ) x) ^ 2 := by
        filter_upwards [opt.ae_eq_cellPoly ⟨T, hT⟩] with x hx
        rw [hx]
      rw [integral_congr_ae heq_ae]
      calc ∫ x in T.closedInterior, (v x - (opt.cellPoly ⟨T, hT⟩ : Euc[d] → ℝ) x) ^ 2
          ≤ ∫ _x in T.closedInterior, (ε / M_vol) ^ 2 := by
            refine setIntegral_mono_on
              ((((hv_cont_T T hT).sub hpc.continuousOn).pow 2).integrableOn_compact
                (isCompact_closedInterior T))
              (integrableOn_const (isCompact_closedInterior T).measure_lt_top.ne)
              (isClosed_closedInterior T).measurableSet fun x hx ↦ ?_
            have hle := (abs_apply_le_supNormOn hbdd hx).trans (hlinf hmesh hdiam ⟨T, hT⟩).le
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
        _ = volume.real T.closedInterior * (ε / M_vol) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul]
    calc ∑ T ∈ mesh, ∫ x in T.closedInterior, (v x - opt x) ^ 2
        ≤ ∑ T ∈ mesh, volume.real T.closedInterior * (ε / M_vol) ^ 2 :=
          Finset.sum_le_sum hcell_le
      _ = (∑ T ∈ mesh, volume.real T.closedInterior) * (ε / M_vol) ^ 2 :=
          (Finset.sum_mul _ _ _).symm
      _ = volume.real Ω * (ε / M_vol) ^ 2 := by rw [hvol_eq]
      _ ≤ volume.real (closure Ω) * (ε / M_vol) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (measureReal_mono subset_closure hΩ_bdd.isCompact_closure.measure_lt_top.ne)
            (sq_nonneg _)
  calc Real.sqrt (∫ x in Ω, (v x - opt x) ^ 2)
      ≤ Real.sqrt (volume.real (closure Ω) * (ε / M_vol) ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = Real.sqrt (volume.real (closure Ω)) * (ε / M_vol) := by
        rw [Real.sqrt_mul measureReal_nonneg, Real.sqrt_sq (div_pos hε hM_pos).le]
    _ < M_vol * (ε / M_vol) := by
        gcongr
        linarith
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'


end Convergence

end Papers.arxiv_2611_13588
end
