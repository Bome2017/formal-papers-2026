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

public import Papers.arxiv_2611_13588.AprioriCea
public import Papers.arxiv_2611_13588.OptimalCandidate

import Papers.arxiv_2611_13588.AposterioriHelpers
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# A Priori Energy Error Estimates for Prediction and dG-Energy Correction

Formalizes Section 3.2 of the source paper under standard Lean axioms:
1. `lemma_dG_convergence`: optimal `O(h^p)` convergence `\eqref{eq_pre_H1_bound}` of the
   prediction solution `ubar` in the dG energy norm for `u ∈ H^{p+1}(\mathcal{T}_h)`.
2. `lemma_optimization_convergence`: Lemma 4 (`‖u_h - \bar{u}_h‖_{dG} ≤ C (inf_{v_h ∈ X_h}
   ‖u - v_h‖_{dG} + ‖u - \bar{u}_h‖_{dG})`) for the dG energy correction step.
3. `thm_apriori_energy`: Theorem 1, optimal `O(h^p)` convergence of `u_h` in the dG energy
   norm for both `X_h^{a,b}` and `X_h^{a,b,m}` using `optimalCandidate`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section AprioriEnergyHelpers

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}

private lemma cellGradBoundaryNormSq_eq' (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (T : {S // S ∈ mesh}) (z : TauCeti.Wkp volume (simplexOpen T.1) 2 2) :
    cellGradBoundaryNormSq data T z =
      ∑ i : Fin (d + 1), ∫ x in simplexFace T.1 i,
        ⟪data.cellK T.1 (cellGradFacetTrace T.1 i z x),
          cellGradFacetTrace T.1 i z x⟫ ∂μHE[d - 1] := rfl

private lemma cellGradFacetTrace_eq' (T : MeshSimplex[d]) (i : Fin (d + 1))
    (z : TauCeti.Wkp volume (simplexOpen T) 2 2) (x : Euc[d]) :
    cellGradFacetTrace T i z x =
      ∑ l : Fin d, (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (isBounded_simplexOpen T) i (cellGradInnerW1p T z (EuclideanSpace.single l 1)) :
        Euc[d] → ℝ) x • EuclideanSpace.single l 1 := rfl

omit [NeZero d] in
private lemma wkpOpensToOpen_firstOrder_value {T : MeshSimplex[d]} {p : ℕ}
    (u : TauCeti.Wkp volume (simplexOpens T) 2 (p + 1)) :
    (TauCeti.W1p.value (wkpOpensToOpen T 1 (TauCeti.Wkp.firstOrder p u)) : Euc[d] → ℝ) =
      (TauCeti.Wkp.value (p + 1) u : Euc[d] → ℝ) := by
  have h1 : wkpOpensToOpen T 1 (TauCeti.Wkp.firstOrder p u) =
      (simplexOpen_eq_simplexOpens T).symm ▸ TauCeti.Wkp.firstOrder p u := rfl
  cases simplexOpen_eq_simplexOpens T
  exact congrArg (fun f : Lp ℝ 2 (volume.restrict (simplexOpens T : Set Euc[d])) ↦
    (f : Euc[d] → ℝ)) (TauCeti.Wkp.value_firstOrder p u)

omit [NeZero d] in
private lemma norm_wkpOpensToOpen_value {T : MeshSimplex[d]} (m : ℕ)
    (u : TauCeti.Wkp volume (simplexOpens T) 2 m) :
    ‖TauCeti.Wkp.value m (wkpOpensToOpen T m u)‖ = ‖TauCeti.Wkp.value m u‖ := by
  cases simplexOpen_eq_simplexOpens T; rfl

omit [NeZero d] in
private lemma norm_wkpOpensToOpen_w1p_gradient {T : MeshSimplex[d]}
    (u : TauCeti.W1p volume (simplexOpens T) 2) :
    ‖TauCeti.W1p.gradient (wkpOpensToOpen T 1 u)‖ = ‖TauCeti.W1p.gradient u‖ := by
  cases simplexOpen_eq_simplexOpens T; rfl

omit [NeZero d] in
private lemma norm_wkpOpensToOpen_iteratedGradient {T : MeshSimplex[d]}
    (u : TauCeti.Wkp volume (simplexOpens T) 2 2) :
    ‖TauCeti.Wkp.iteratedGradient 1 (wkpOpensToOpen T 2 u)‖ =
      ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  cases simplexOpen_eq_simplexOpens T; rfl

omit [NeZero d] in
private lemma wkpOpensToOpen_lowerOrder_two {T : MeshSimplex[d]}
    (u : TauCeti.Wkp volume (simplexOpens T) 2 2) :
    (TauCeti.Wkp.lowerOrder 1 (wkpOpensToOpen T 2 u) :
        TauCeti.W1p volume (simplexOpen T) 2) =
      wkpOpensToOpen T 1 (TauCeti.Wkp.lowerOrder 1 u) := by
  cases simplexOpen_eq_simplexOpens T; rfl

omit [NeZero d] in
private lemma firstOrder_eq_lowerOrderN {T : MeshSimplex[d]} {p : ℕ} (hp : 1 ≤ p)
    (w : TauCeti.Wkp volume (simplexOpens T) 2 (p + 1)) :
    TauCeti.Wkp.firstOrder p w = lowerOrderN (simplexOpens T) (by omega : 1 ≤ p + 1) w :=
  TauCeti.Wkp.ext 1 ((TauCeti.Wkp.value_one _).trans
    ((TauCeti.Wkp.value_firstOrder p w).trans
      (value_lowerOrderN (simplexOpens T) (by omega : 1 ≤ p + 1) w).symm))

omit [NeZero d] in
private lemma lowerOrder_two_lowerOrderN {T : MeshSimplex[d]} {p : ℕ} (hp : 1 ≤ p)
    (w : TauCeti.Wkp volume (simplexOpens T) 2 (p + 1)) :
    (TauCeti.Wkp.lowerOrder 1 (lowerOrderN (simplexOpens T) (by omega : 2 ≤ p + 1) w) :
        TauCeti.W1p volume (simplexOpens T) 2) =
      TauCeti.Wkp.firstOrder p w := by
  apply TauCeti.W1p.ext_value
  exact (TauCeti.Wkp.value_lowerOrder_one _).trans
    ((value_lowerOrderN (simplexOpens T) (by omega : 2 ≤ p + 1) w).trans
      (TauCeti.Wkp.value_firstOrder p w).symm)

omit [NeZero d] in
private lemma integrable_finset_sum_local {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [NeZero d] in
private lemma integral_finset_sum_local {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_local s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

omit [NeZero d] in
private lemma norm_cellGradInnerW1p_value_le (T : MeshSimplex[d])
    (z : TauCeti.Wkp volume (simplexOpen T) 2 2) (w : Euc[d]) :
    ‖TauCeti.W1p.value (cellGradInnerW1p T z w)‖ ≤
      ‖w‖ * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 z :
        TauCeti.W1p volume (simplexOpen T) 2)‖ := by
  let g := TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 z :
    TauCeti.W1p volume (simplexOpen T) 2)
  have hsq : ‖TauCeti.W1p.value (cellGradInnerW1p T z w)‖ ^ 2 ≤ (‖w‖ * ‖g‖) ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.value (cellGradInnerW1p T z w)),
      mul_pow, ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq g, ← integral_const_mul]
    refine integral_mono_ae
      ((Lp.memLp (TauCeti.W1p.value (cellGradInnerW1p T z w))).norm.integrable_sq)
      ((Lp.memLp g).norm.integrable_sq.const_mul _) ?_
    filter_upwards [value_cellGradInnerW1p_ae T z w] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
    have hcs := abs_real_inner_le_norm (g x) w
    have hsq1 : |⟪g x, w⟫| ^ 2 ≤ (‖g x‖ * ‖w‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs] at hsq1
    exact hsq1.trans_eq (by ring)
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))

omit [NeZero d] in
private lemma norm_cellGradInnerW1p_gradient_le (T : MeshSimplex[d])
    (z : TauCeti.Wkp volume (simplexOpen T) 2 2) (w : Euc[d]) :
    ‖TauCeti.W1p.gradient (cellGradInnerW1p T z w)‖ ≤
      Real.sqrt d * ‖w‖ * ‖TauCeti.Wkp.iteratedGradient 1 z‖ := by
  let g := TauCeti.W1p.gradient (cellGradInnerW1p T z w)
  let A := TauCeti.Wkp.iteratedGradient 1 z
  let e : Fin d → Euc[d] := fun m ↦ EuclideanSpace.single m 1
  have hall := ae_all_iff.mpr fun m : Fin d ↦ gradient_cellGradInnerW1p_ae T z w (e m)
  have hsq : ‖g‖ ^ 2 ≤ (Real.sqrt d * ‖w‖ * ‖A‖) ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq g, mul_pow, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg d),
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq A, ← integral_const_mul]
    refine integral_mono_ae ((Lp.memLp g).norm.integrable_sq)
      ((Lp.memLp A).norm.integrable_sq.const_mul _) ?_
    filter_upwards [hall] with x hx
    have hnorm_sq : ‖g x‖ ^ 2 = ∑ m : Fin d, ⟪e m, g x⟫ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [e, Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_single_left]
    rw [hnorm_sq]
    have hterm : ∀ m : Fin d, ⟪e m, g x⟫ ^ 2 ≤ ‖w‖ ^ 2 * ‖A x‖ ^ 2 := fun m ↦ by
      rw [hx m]
      have h1 : |⟪A x (e m), w⟫| ≤ ‖A x (e m)‖ * ‖w‖ := abs_real_inner_le_norm _ _
      have h2 : ‖A x (e m)‖ ≤ ‖A x‖ * ‖e m‖ := ContinuousLinearMap.le_opNorm _ _
      have he1 : ‖e m‖ = 1 := by simp [e, PiLp.norm_single]
      rw [he1, mul_one] at h2
      have h3 : |⟪A x (e m), w⟫| ≤ ‖w‖ * ‖A x‖ :=
        h1.trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans_eq (mul_comm _ _))
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rwa [sq_abs, mul_pow] at h4
    calc ∑ m : Fin d, ⟪e m, g x⟫ ^ 2 ≤ ∑ _m : Fin d, ‖w‖ ^ 2 * ‖A x‖ ^ 2 :=
          Finset.sum_le_sum fun m _ ↦ hterm m
      _ = (d : ℝ) * ‖w‖ ^ 2 * ‖A x‖ ^ 2 := by
          simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (norm_nonneg _))

private lemma cellGradBoundaryNormSq_le_sobolev (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (T : {S // S ∈ mesh})
    (z : TauCeti.Wkp volume (simplexOpen T.1) 2 2) :
    cellGradBoundaryNormSq data T z ≤
      ((d : ℝ) + 1) * (d : ℝ) * (Real.sqrt d + 1) * max σ 2 * max (d : ℝ) 2 *
        data.kMaxCell T.1 *
        (‖TauCeti.Wkp.iteratedGradient 1 z‖ +
          (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 z :
            TauCeti.W1p volume (simplexOpen T.1) 2)‖) *
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 z :
          TauCeti.W1p volume (simplexOpen T.1) 2)‖ := by
  have hσ := hmesh.isShapeRegularSimplex T.2
  have hσ₀ : IsShapeRegularSimplex T.1 (max σ 2) :=
    le_trans hσ (mul_le_mul_of_nonneg_right (le_max_left σ 2) (simplexInradius_pos T.1).le)
  let e : Fin d → Euc[d] := fun l ↦ EuclideanSpace.single l 1
  have he_norm : ∀ l : Fin d, ‖e l‖ = 1 := fun l ↦ by simp [e, PiLp.norm_single]
  have hdim : Module.finrank ℝ Euc[d] = d := finrank_euclideanSpace_fin
  let G1 := ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 z :
    TauCeti.W1p volume (simplexOpen T.1) 2)‖
  let G2 := ‖TauCeti.Wkp.iteratedGradient 1 z‖
  have hG1_nn : 0 ≤ G1 := norm_nonneg _
  have hG2_nn : 0 ≤ G2 := norm_nonneg _
  have hface_le : ∀ i : Fin (d + 1),
      ∫ x in simplexFace T.1 i, ⟪data.cellK T.1 (cellGradFacetTrace T.1 i z x),
          cellGradFacetTrace T.1 i z x⟫ ∂μHE[d - 1] ≤
        (d : ℝ) * (Real.sqrt d + 1) * max σ 2 * max (d : ℝ) 2 * data.kMaxCell T.1 *
          (G2 + (cellDiam T.1)⁻¹ * G1) * G1 := fun i ↦ by
    have hK_le : ∫ x in simplexFace T.1 i, ⟪data.cellK T.1 (cellGradFacetTrace T.1 i z x),
          cellGradFacetTrace T.1 i z x⟫ ∂μHE[d - 1] ≤
        data.kMaxCell T.1 * ∑ l : Fin d,
          ∫ x in simplexFace T.1 i,
            (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
              (isBounded_simplexOpen T.1) i (cellGradInnerW1p T.1 z (e l)) :
              Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] := by
      have hint_l : ∀ l : Fin d, IntegrableOn (fun x ↦
            (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
              (isBounded_simplexOpen T.1) i (cellGradInnerW1p T.1 z (e l)) :
              Euc[d] → ℝ) x ^ 2) (simplexFace T.1 i) μHE[d - 1] := fun l ↦ by
        rw [IntegrableOn, ← BrokenH1Fun.measure_facet_eq T.1 i]
        exact (Lp.memLp _).integrable_sq
      have hsum_int : IntegrableOn (fun x ↦ data.kMaxCell T.1 * ∑ l : Fin d,
            (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
              (isBounded_simplexOpen T.1) i (cellGradInnerW1p T.1 z (e l)) :
              Euc[d] → ℝ) x ^ 2) (simplexFace T.1 i) μHE[d - 1] :=
        (integrable_finset_sum_local Finset.univ fun l _ ↦ hint_l l).const_mul _
      calc ∫ x in simplexFace T.1 i, ⟪data.cellK T.1 (cellGradFacetTrace T.1 i z x),
            cellGradFacetTrace T.1 i z x⟫ ∂μHE[d - 1]
          ≤ ∫ x in simplexFace T.1 i, data.kMaxCell T.1 * ∑ l : Fin d,
              (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
                (isBounded_simplexOpen T.1) i (cellGradInnerW1p T.1 z (e l)) :
                Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] := by
            refine setIntegral_mono_on (integrableOn_cellGradFacetTrace_K data T i z) hsum_int
              (isClosed_simplexFace T.1 i).measurableSet fun x _ ↦ ?_
            have hk := (data.hk_bounds T.1 T.2 (cellGradFacetTrace T.1 i z x)).2
            have hnsq : ‖cellGradFacetTrace T.1 i z x‖ ^ 2 = ∑ l : Fin d,
                (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
                  (isBounded_simplexOpen T.1) i (cellGradInnerW1p T.1 z (e l)) :
                  Euc[d] → ℝ) x ^ 2 := by
              rw [cellGradFacetTrace_eq', EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              simp [e, EuclideanSpace.single, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply,
                Real.norm_eq_abs, sq_abs]
            rwa [hnsq] at hk
        _ = _ := by
            rw [integral_const_mul]
            exact congrArg (data.kMaxCell T.1 * ·)
              (integral_finset_sum_local Finset.univ fun l _ ↦ hint_l l)
    have hl_le : ∀ l : Fin d,
        ∫ x in simplexFace T.1 i,
          (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_simplexOpen T.1) i (cellGradInnerW1p T.1 z (e l)) :
            Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] ≤
          (Real.sqrt d + 1) * max σ 2 * max (d : ℝ) 2 * (G2 + (cellDiam T.1)⁻¹ * G1) * G1 :=
      fun l ↦ by
      let tr := TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (isBounded_simplexOpen T.1) i (cellGradInnerW1p T.1 z (e l))
      have hnorm_eq : ∫ x in simplexFace T.1 i, (tr : Euc[d] → ℝ) x ^ 2 ∂μHE[d - 1] =
          ‖tr‖ ^ 2 := by
        rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq tr]
        have hmf : (μHE[d - 1]).restrict (simplexFace T.1 i) =
            (μHE[Module.finrank ℝ Euc[d] - 1]).restrict
              (TauCeti.polyhedronFacet (simplexOutwardNormal T.1)
                (simplexFacetThreshold T.1) i) := by
          rw [← BrokenH1Fun.measure_facet_eq T.1 i, hdim]
        rw [hmf]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, sq_abs]
      rw [hnorm_eq]
      have htr := norm_polyhedronFacetTrace_sq_le_simplex hσ₀ i (cellGradInnerW1p T.1 z (e l))
      have hv_le : ‖TauCeti.W1p.value (cellGradInnerW1p T.1 z (e l))‖ ≤ G1 := by
        simpa [he_norm l] using norm_cellGradInnerW1p_value_le T.1 z (e l)
      have hg_le : ‖TauCeti.W1p.gradient (cellGradInnerW1p T.1 z (e l))‖ ≤
          (Real.sqrt d + 1) * G2 := by
        have h1 : ‖TauCeti.W1p.gradient (cellGradInnerW1p T.1 z (e l))‖ ≤ Real.sqrt d * G2 := by
          simpa [he_norm l] using norm_cellGradInnerW1p_gradient_le T.1 z (e l)
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hG2_nn)
      have hcd_eq : Metric.diam T.1.closedInterior = cellDiam T.1 := rfl
      have hsum_le : ‖TauCeti.W1p.gradient (cellGradInnerW1p T.1 z (e l))‖ +
            (Metric.diam T.1.closedInterior)⁻¹ *
              ‖TauCeti.W1p.value (cellGradInnerW1p T.1 z (e l))‖ ≤
          (Real.sqrt d + 1) * (G2 + (cellDiam T.1)⁻¹ * G1) := by
        rw [hcd_eq]
        have h1 : (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.value (cellGradInnerW1p T.1 z (e l))‖ ≤
            (Real.sqrt d + 1) * ((cellDiam T.1)⁻¹ * G1) := by
          refine (mul_le_mul_of_nonneg_left hv_le
            (inv_nonneg.mpr (diam_closedInterior_pos T.1).le)).trans ?_
          exact le_mul_of_one_le_left (mul_nonneg (inv_nonneg.mpr (diam_closedInterior_pos T.1).le)
            hG1_nn) (by linarith [Real.sqrt_nonneg d])
        linarith
      have hmaxσ : 0 ≤ max σ 2 := le_trans zero_le_two (le_max_right σ 2)
      have hmaxd : 0 ≤ max (d : ℝ) 2 := le_trans zero_le_two (le_max_right _ _)
      have hcd_nn : 0 ≤ cellDiam T.1 := (diam_closedInterior_pos T.1).le
      calc ‖tr‖ ^ 2
          ≤ max σ 2 * max (d : ℝ) 2 *
              (‖TauCeti.W1p.gradient (cellGradInnerW1p T.1 z (e l))‖ +
                (Metric.diam T.1.closedInterior)⁻¹ *
                  ‖TauCeti.W1p.value (cellGradInnerW1p T.1 z (e l))‖) *
              ‖TauCeti.W1p.value (cellGradInnerW1p T.1 z (e l))‖ := htr
        _ ≤ max σ 2 * max (d : ℝ) 2 *
              ((Real.sqrt d + 1) * (G2 + (cellDiam T.1)⁻¹ * G1)) * G1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hmaxσ hmaxd)) hv_le
              (norm_nonneg _) (mul_nonneg (mul_nonneg hmaxσ hmaxd)
                (mul_nonneg (by linarith [Real.sqrt_nonneg d])
                  (add_nonneg hG2_nn (mul_nonneg (inv_nonneg.mpr hcd_nn) hG1_nn))))
        _ = _ := by ring
    have hsum_l := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hl_le l
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_l
    calc ∫ x in simplexFace T.1 i, ⟪data.cellK T.1 (cellGradFacetTrace T.1 i z x),
          cellGradFacetTrace T.1 i z x⟫ ∂μHE[d - 1]
        ≤ data.kMaxCell T.1 * ∑ l : Fin d, _ := hK_le
      _ ≤ data.kMaxCell T.1 * ((d : ℝ) *
            ((Real.sqrt d + 1) * max σ 2 * max (d : ℝ) 2 * (G2 + (cellDiam T.1)⁻¹ * G1) * G1)) :=
          mul_le_mul_of_nonneg_left hsum_l ((data.hkMin_pos T.1 T.2).le.trans
            (data.kMinCell_le_kMaxCell T.2))
      _ = _ := by ring
  rw [cellGradBoundaryNormSq_eq']
  calc ∑ i : Fin (d + 1), _ ≤ ∑ _i : Fin (d + 1),
        (d : ℝ) * (Real.sqrt d + 1) * max σ 2 * max (d : ℝ) 2 * data.kMaxCell T.1 *
          (G2 + (cellDiam T.1)⁻¹ * G1) * G1 := Finset.sum_le_sum fun i _ ↦ hface_le i
    _ = _ := by simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma dgEnergyNormSq_w1p_sub_brokenDG_le (hd : 2 ≤ d)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {p : ℕ} (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (v : BrokenDGSpace hmesh p) :
    let e_u := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v
    dgEnergyNormSq data hmesh Γ_D e_u ≤
      ∑ T ∈ mesh.attach,
        (data.μ * ‖TauCeti.W1p.value (e_u.cell T)‖ ^ 2 +
          data.kMaxCell T.1 * ‖TauCeti.W1p.gradient (e_u.cell T)‖ ^ 2 +
          ((d : ℝ) + 1) * 4 * σ * max σ 2 * max (d : ℝ) 2 * data.kMaxCell T.1 *
            (cellDiam T.1)⁻¹ *
            (‖TauCeti.W1p.gradient (e_u.cell T)‖ +
              (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.value (e_u.cell T)‖) *
            ‖TauCeti.W1p.value (e_u.cell T)‖) := by
  classical
  intro e_u
  have hσ₀_pos : 0 ≤ max σ 2 := by positivity
  have hfacet_trace : ∀ (T : {S // S ∈ mesh}) (i : Fin (d + 1)),
      ∫ x in simplexFace T.1 i, (e_u.facetTrace T i x) ^ 2 ∂μHE[d - 1] ≤
        max σ 2 * max (d : ℝ) 2 * (‖TauCeti.W1p.gradient (e_u.cell T)‖ +
          (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.value (e_u.cell T)‖) *
          ‖TauCeti.W1p.value (e_u.cell T)‖ := fun T i ↦ by
    have hσ := hmesh.isShapeRegularSimplex T.2
    have hσ₀ : IsShapeRegularSimplex T.1 (max σ 2) :=
      le_trans hσ (mul_le_mul_of_nonneg_right (le_max_left σ 2) (simplexInradius_pos T.1).le)
    have hdim : Module.finrank ℝ Euc[d] = d := finrank_euclideanSpace_fin
    let tr := TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
      (isBounded_simplexOpen T.1) i (e_u.cell T)
    have hnorm_eq : ∫ x in simplexFace T.1 i, (e_u.facetTrace T i x) ^ 2 ∂μHE[d - 1] =
        ‖tr‖ ^ 2 := by
      rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq tr]
      have hmf : (μHE[d - 1]).restrict (simplexFace T.1 i) =
          (μHE[Module.finrank ℝ Euc[d] - 1]).restrict
            (TauCeti.polyhedronFacet (simplexOutwardNormal T.1)
              (simplexFacetThreshold T.1) i) := by
        rw [← BrokenH1Fun.measure_facet_eq T.1 i, hdim]
      rw [hmf]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      change (e_u.facetTrace T i x) ^ 2 = ‖tr x‖ ^ 2
      rw [Real.norm_eq_abs, sq_abs]; rfl
    rw [hnorm_eq]
    exact (norm_polyhedronFacetTrace_sq_le_simplex hσ₀ i (e_u.cell T)).trans_eq rfl
  let trBound : MeshSimplex[d] × Fin (d + 1) → ℝ := fun F ↦
    if hT : F.1 ∈ mesh then
      let T : {S // S ∈ mesh} := ⟨F.1, hT⟩
      4 * σ * max σ 2 * max (d : ℝ) 2 * data.kMaxCell T.1 * (cellDiam T.1)⁻¹ *
        (‖TauCeti.W1p.gradient (e_u.cell T)‖ +
          (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.value (e_u.cell T)‖) *
        ‖TauCeti.W1p.value (e_u.cell T)‖
    else 0
  have htr_nn : ∀ F, 0 ≤ trBound F := fun F ↦ by
    dsimp only [trBound]
    by_cases hT : F.1 ∈ mesh
    · rw [dite_eq_left hT]
      have hσ := hmesh.isShapeRegularSimplex hT
      have h2σ := two_le_of_isShapeRegularSimplex hσ
      have hσ_nn : 0 ≤ σ := by linarith
      have hk := (data.hkMin_pos F.1 hT).le.trans (data.kMinCell_le_kMaxCell hT)
      have hcd_nn : 0 ≤ cellDiam F.1 := (diam_closedInterior_pos F.1).le
      positivity
    · rw [dite_eq_right hT]
  have hface_cell_bd : ∀ (T : {S // S ∈ mesh}) (i : Fin (d + 1)),
      (data.kMaxCell T.1 / faceDiam (T.1, i)) *
          ∫ x in simplexFace T.1 i, (e_u.facetTrace T i x) ^ 2 ∂μHE[d - 1] ≤
        (1 / 2 : ℝ) * trBound (T.1, i) := fun T i ↦ by
    have hσ := hmesh.isShapeRegularSimplex T.2
    have hdiam : cellDiam T.1 ≤ 2 * σ * faceDiam (T.1, i) := cellDiam_le_mul_faceDiam hd hσ i
    have hfd_pos := faceDiam_pos hd (T.1, i)
    have hcd_pos := diam_closedInterior_pos T.1
    have hinv_le : (faceDiam (T.1, i))⁻¹ ≤ 2 * σ * (cellDiam T.1)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hfd_pos]
      calc (1 : ℝ) = cellDiam T.1 * (cellDiam T.1)⁻¹ := (mul_inv_cancel₀ hcd_pos.ne').symm
        _ ≤ (2 * σ * faceDiam (T.1, i)) * (cellDiam T.1)⁻¹ :=
            mul_le_mul_of_nonneg_right hdiam (inv_nonneg.mpr hcd_pos.le)
        _ = (2 * σ * (cellDiam T.1)⁻¹) * faceDiam (T.1, i) := by ring
    have hk := (data.hkMin_pos T.1 T.2).le.trans (data.kMinCell_le_kMaxCell T.2)
    have hft := hfacet_trace T i
    have h1 : data.kMaxCell T.1 / faceDiam (T.1, i) ≤
        2 * σ * data.kMaxCell T.1 * (cellDiam T.1)⁻¹ := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left hinv_le hk).trans_eq (by ring)
    have h2 := mul_le_mul h1 hft (integral_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg (mul_nonneg (by linarith [two_le_of_isShapeRegularSimplex hσ]) hk)
        (inv_nonneg.mpr hcd_pos.le))
    refine h2.trans_eq ?_
    dsimp only [trBound]; rw [dite_eq_left T.2]; ring
  have hint_le : ∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (e_u.facetJump F x) ^ 2 ∂μHE[d - 1] ≤
      ∑ F ∈ orientedInteriorFacets hmesh, (trBound F + trBound (hmesh.interiorPartner F)) := by
    refine Finset.sum_le_sum fun F hF' ↦ ?_
    have hF := orientedInteriorFacets_subset hmesh hF'
    have hFp := (hmesh.interiorPartner_spec hF).1
    let T1 : {S // S ∈ mesh} := ⟨F.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
    let T2 : {S // S ∈ mesh} := ⟨(hmesh.interiorPartner F).1,
      (mem_interiorMeshFacets_iff.mp hFp).1⟩
    have hj_ae : e_u.facetJump F =ᵐ[(μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1 F.2)]
        fun x ↦ e_u.facetTrace T1 F.2 x -
          e_u.facetTrace T2 (hmesh.interiorPartner F).2 x :=
      .of_forall fun x ↦ by rw [facetJump_def', dite_eq_left hF]
    have hsq_le : ∫ x in simplexFace F.1 F.2, (e_u.facetJump F x) ^ 2 ∂μHE[d - 1] ≤
        2 * (∫ x in simplexFace F.1 F.2, (e_u.facetTrace T1 F.2 x) ^ 2 ∂μHE[d - 1]) +
          2 * (∫ x in simplexFace (hmesh.interiorPartner F).1 (hmesh.interiorPartner F).2,
            (e_u.facetTrace T2 (hmesh.interiorPartner F).2 x) ^ 2 ∂μHE[d - 1]) := by
      have hm1 := (e_u.memLp_facetTrace T1 F.2).integrable_sq
      have hm2 := (e_u.memLp_facetTrace T2 (hmesh.interiorPartner F).2).integrable_sq
      rw [← (hmesh.interiorPartner_spec hF).2.1] at hm2 ⊢
      have hpt : ∫ x in simplexFace F.1 F.2, (e_u.facetJump F x) ^ 2 ∂μHE[d - 1] =
          ∫ x in simplexFace F.1 F.2,
            (e_u.facetTrace T1 F.2 x - e_u.facetTrace T2 (hmesh.interiorPartner F).2 x) ^ 2
              ∂μHE[d - 1] :=
        integral_congr_ae (hj_ae.mono fun x hx ↦ congrArg (· ^ 2) hx)
      rw [hpt, ← integral_const_mul 2, ← integral_const_mul 2,
        ← integral_add (hm1.const_mul 2) (hm2.const_mul 2)]
      refine setIntegral_mono_on (((e_u.memLp_facetTrace T1 F.2).sub
          (by have h := e_u.memLp_facetTrace T2 (hmesh.interiorPartner F).2
              rwa [← (hmesh.interiorPartner_spec hF).2.1] at h)).integrable_sq)
        ((hm1.const_mul 2).add (hm2.const_mul 2)) (isClosed_simplexFace F.1 F.2).measurableSet
        fun x _ ↦ ?_
      nlinarith [sq_nonneg (e_u.facetTrace T1 F.2 x +
        e_u.facetTrace T2 (hmesh.interiorPartner F).2 x)]
    have hfd_pos := faceDiam_pos hd F
    have hsf_pos := div_pos (data.sigmaF_pos hmesh T1.2) hfd_pos
    have h1 := mul_le_mul_of_nonneg_left hsq_le hsf_pos.le
    have hsf1 : data.sigmaF hmesh F / faceDiam F ≤ data.kMaxCell T1.1 / faceDiam (T1.1, F.2) :=
      div_le_div_of_nonneg_right
        (data.sigmaF_le_kMaxCell hmesh (mem_interiorMeshFacets_iff.mp hF).1) hfd_pos.le
    have hsf2 : data.sigmaF hmesh F / faceDiam F ≤
        data.kMaxCell T2.1 / faceDiam (T2.1, (hmesh.interiorPartner F).2) := by
      rw [← data.sigmaF_partner hmesh hF, ← faceDiam_partner hmesh hF]
      exact div_le_div_of_nonneg_right
        (data.sigmaF_le_kMaxCell hmesh (mem_interiorMeshFacets_iff.mp hFp).1)
        (faceDiam_pos hd (hmesh.interiorPartner F)).le
    have htr1_nn : 0 ≤ ∫ x in simplexFace F.1 F.2, (e_u.facetTrace T1 F.2 x) ^ 2 ∂μHE[d - 1] :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have htr2_nn : 0 ≤ ∫ x in simplexFace (hmesh.interiorPartner F).1
        (hmesh.interiorPartner F).2,
        (e_u.facetTrace T2 (hmesh.interiorPartner F).2 x) ^ 2 ∂μHE[d - 1] :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hb1 := mul_le_mul_of_nonneg_right hsf1 htr1_nn
    have hb2 := mul_le_mul_of_nonneg_right hsf2 htr2_nn
    have hc1 := hface_cell_bd T1 F.2
    have hc2 := hface_cell_bd T2 (hmesh.interiorPartner F).2
    calc (data.sigmaF hmesh F / faceDiam F) *
            ∫ x in simplexFace F.1 F.2, (e_u.facetJump F x) ^ 2 ∂μHE[d - 1]
        ≤ 2 * ((data.sigmaF hmesh F / faceDiam F) *
              ∫ x in simplexFace F.1 F.2, (e_u.facetTrace T1 F.2 x) ^ 2 ∂μHE[d - 1]) +
            2 * ((data.sigmaF hmesh F / faceDiam F) *
              ∫ x in simplexFace (hmesh.interiorPartner F).1 (hmesh.interiorPartner F).2,
                (e_u.facetTrace T2 (hmesh.interiorPartner F).2 x) ^ 2 ∂μHE[d - 1]) := by
          linarith
      _ ≤ 2 * ((1 / 2 : ℝ) * trBound (T1.1, F.2)) +
            2 * ((1 / 2 : ℝ) * trBound (T2.1, (hmesh.interiorPartner F).2)) := by
          exact add_le_add (mul_le_mul_of_nonneg_left (hb1.trans hc1) (by norm_num))
            (mul_le_mul_of_nonneg_left (hb2.trans hc2) (by norm_num))
      _ = trBound (T1.1, F.2) + trBound (T2.1, (hmesh.interiorPartner F).2) := by ring
      _ = trBound F + trBound (hmesh.interiorPartner F) := rfl
  have hdir_le : ∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
        ∫ x in simplexFace F.1 F.2, (e_u.facetJump F x) ^ 2 ∂μHE[d - 1] ≤
      ∑ F ∈ Γ_D, trBound F := by
    refine Finset.sum_le_sum fun F hF ↦ ?_
    have hFb := hpart.subset_dirichlet hF
    let T1 : {S // S ∈ mesh} := ⟨F.1, (mem_boundaryMeshFacets_iff.mp hFb).1⟩
    have hnotint : F ∉ interiorMeshFacets Ω mesh :=
      Finset.disjoint_left.mp (disjoint_boundaryMeshFacets_interiorMeshFacets Ω mesh) hFb
    have hj_ae : e_u.facetJump F =ᵐ[(μHE[d - 1] : Measure Euc[d]).restrict (simplexFace F.1 F.2)]
        fun x ↦ e_u.facetTrace T1 F.2 x :=
      .of_forall fun x ↦ by rw [facetJump_def', dite_eq_right hnotint, dite_eq_left hFb]
    have hfd_pos := faceDiam_pos hd F
    have hsf1 : data.sigmaF hmesh F / faceDiam F ≤ data.kMaxCell T1.1 / faceDiam (T1.1, F.2) :=
      div_le_div_of_nonneg_right
        (data.sigmaF_le_kMaxCell hmesh (mem_boundaryMeshFacets_iff.mp hFb).1) hfd_pos.le
    have hpt : ∫ x in simplexFace F.1 F.2, (e_u.facetJump F x) ^ 2 ∂μHE[d - 1] =
        ∫ x in simplexFace F.1 F.2, (e_u.facetTrace T1 F.2 x) ^ 2 ∂μHE[d - 1] :=
      integral_congr_ae (hj_ae.mono fun x hx ↦ congrArg (· ^ 2) hx)
    rw [hpt]
    have htr1_nn : 0 ≤ ∫ x in simplexFace F.1 F.2, (e_u.facetTrace T1 F.2 x) ^ 2 ∂μHE[d - 1] :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hb1 := mul_le_mul_of_nonneg_right hsf1 htr1_nn
    have hc1 := hface_cell_bd T1 F.2
    have hhalf : (1 / 2 : ℝ) * trBound F ≤ trBound F := by
      have hnn := htr_nn F
      exact mul_le_of_le_one_left hnn (by norm_num)
    exact (hb1.trans hc1).trans hhalf
  have hvol_le : brokenEnergyNormSq data hmesh e_u ≤
      ∑ T ∈ mesh.attach, (data.μ * ‖TauCeti.W1p.value (e_u.cell T)‖ ^ 2 +
        data.kMaxCell T.1 * ‖TauCeti.W1p.gradient (e_u.cell T)‖ ^ 2) := by
    rw [brokenEnergyNormSq_def'', brokenContBilinear_def'']
    refine Finset.sum_le_sum fun T _ ↦ ?_
    have h1 : ∫ x in interior T.1.closedInterior,
          data.μ * (TauCeti.W1p.value (e_u.cell T) x * TauCeti.W1p.value (e_u.cell T) x) =
        data.μ * ‖TauCeti.W1p.value (e_u.cell T)‖ ^ 2 := by
      have hμ_int : (∫ x in interior T.1.closedInterior,
            data.μ * (TauCeti.W1p.value (e_u.cell T) x * TauCeti.W1p.value (e_u.cell T) x)) =
          data.μ * ∫ x in interior T.1.closedInterior,
            ‖TauCeti.W1p.value (e_u.cell T) x‖ ^ 2 := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, sq_abs, sq]
      rw [hμ_int, ← coe_simplexOpen T.1,
        MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.value (e_u.cell T))]
    have h2 : ∫ x in interior T.1.closedInterior,
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (e_u.cell T) x),
            TauCeti.W1p.gradient (e_u.cell T) x⟫ ≤
        data.kMaxCell T.1 * ‖TauCeti.W1p.gradient (e_u.cell T)‖ ^ 2 := by
      rw [← coe_simplexOpen T.1,
        ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.gradient (e_u.cell T)),
        ← integral_const_mul]
      have hint_l : Integrable (fun x ↦ ⟪data.cellK T.1 (TauCeti.W1p.gradient (e_u.cell T) x),
          TauCeti.W1p.gradient (e_u.cell T) x⟫)
          (volume.restrict (simplexOpen T.1 : Set Euc[d])) := by
        have hK := lpCompCLM_coeFn (data.cellK T.1) (TauCeti.W1p.gradient (e_u.cell T))
        refine (L2.integrable_inner (lpCompCLM (data.cellK T.1)
          (TauCeti.W1p.gradient (e_u.cell T))) (TauCeti.W1p.gradient (e_u.cell T))).congr ?_
        filter_upwards [hK] with x hx; rw [hx]
      refine integral_mono_ae hint_l
        ((Lp.memLp (TauCeti.W1p.gradient (e_u.cell T))).norm.integrable_sq.const_mul
          (data.kMaxCell T.1))
        (.of_forall fun x ↦ ?_)
      exact (data.hk_bounds T.1 T.2 _).2
    have hi1 : Integrable (fun x ↦ data.μ * (TauCeti.W1p.value (e_u.cell T) x *
        TauCeti.W1p.value (e_u.cell T) x)) (volume.restrict (interior T.1.closedInterior)) := by
      rw [← coe_simplexOpen T.1]
      exact ((Lp.memLp _).integrable_mul (Lp.memLp _)).const_mul data.μ
    have hi2' : Integrable (fun x ↦ ⟪data.cellK T.1 (TauCeti.W1p.gradient (e_u.cell T) x),
        TauCeti.W1p.gradient (e_u.cell T) x⟫) (volume.restrict (simplexOpen T.1 : Set Euc[d])) := by
      have hK := lpCompCLM_coeFn (data.cellK T.1) (TauCeti.W1p.gradient (e_u.cell T))
      refine (L2.integrable_inner (lpCompCLM (data.cellK T.1)
        (TauCeti.W1p.gradient (e_u.cell T))) (TauCeti.W1p.gradient (e_u.cell T))).congr ?_
      filter_upwards [hK] with x hx; rw [hx]
    have hi2 : Integrable (fun x ↦ ⟪data.cellK T.1 (TauCeti.W1p.gradient (e_u.cell T) x),
        TauCeti.W1p.gradient (e_u.cell T) x⟫) (volume.restrict (interior T.1.closedInterior)) := by
      simpa only [coe_simplexOpen T.1] using hi2'
    rw [integral_add hi1 hi2]
    exact add_le_add h1.le h2
  have htr_sum := sum_interior_partner_add_dirichlet_face_le hmesh hpart trBound htr_nn
  have htr_cell : (∑ T ∈ mesh.attach, ∑ i : Fin (d + 1), trBound (T.1, i)) =
      ∑ T ∈ mesh.attach,
        ((d : ℝ) + 1) * 4 * σ * max σ 2 * max (d : ℝ) 2 * data.kMaxCell T.1 *
          (cellDiam T.1)⁻¹ *
          (‖TauCeti.W1p.gradient (e_u.cell T)‖ +
            (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.value (e_u.cell T)‖) *
          ‖TauCeti.W1p.value (e_u.cell T)‖ := by
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hconst : ∀ _i : Fin (d + 1), trBound (T.1, _i) =
        4 * σ * max σ 2 * max (d : ℝ) 2 * data.kMaxCell T.1 * (cellDiam T.1)⁻¹ *
          (‖TauCeti.W1p.gradient (e_u.cell T)‖ +
            (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.value (e_u.cell T)‖) *
          ‖TauCeti.W1p.value (e_u.cell T)‖ := fun _ ↦ by
      dsimp only [trBound]; rw [dite_eq_left T.2]
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    ring
  rw [dgEnergyNormSq_def'']
  calc brokenEnergyNormSq data hmesh e_u +
        (∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2, (e_u.facetJump F x) ^ 2 ∂μHE[d - 1]) +
        (∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
          ∫ x in simplexFace F.1 F.2, (e_u.facetJump F x) ^ 2 ∂μHE[d - 1])
      ≤ ∑ T ∈ mesh.attach, (data.μ * ‖TauCeti.W1p.value (e_u.cell T)‖ ^ 2 +
            data.kMaxCell T.1 * ‖TauCeti.W1p.gradient (e_u.cell T)‖ ^ 2) +
          (∑ F ∈ orientedInteriorFacets hmesh, (trBound F + trBound (hmesh.interiorPartner F)) +
            ∑ F ∈ Γ_D, trBound F) :=
        (add_le_add (add_le_add hvol_le hint_le) hdir_le).trans_eq (add_assoc _ _ _)
    _ ≤ ∑ T ∈ mesh.attach, (data.μ * ‖TauCeti.W1p.value (e_u.cell T)‖ ^ 2 +
            data.kMaxCell T.1 * ‖TauCeti.W1p.gradient (e_u.cell T)‖ ^ 2) +
          ∑ T ∈ mesh.attach, ∑ i : Fin (d + 1), trBound (T.1, i) := add_le_add le_rfl htr_sum
    _ = _ := by rw [htr_cell, ← Finset.sum_add_distrib]

omit [NeZero d] in
private lemma norm_value_wkpOpensToOpen_firstOrder {T : MeshSimplex[d]} {p : ℕ}
    (w : TauCeti.Wkp volume (simplexOpens T) 2 (p + 1)) :
    ‖TauCeti.W1p.value (wkpOpensToOpen T 1 (TauCeti.Wkp.firstOrder p w))‖ =
      sobolevSeminorm (simplexOpens T) 0 (p + 1) (Nat.zero_le _) w := by
  rw [sobolevSeminorm_zero_order]
  have h1 : ‖TauCeti.W1p.value (wkpOpensToOpen T 1 (TauCeti.Wkp.firstOrder p w))‖ =
      ‖TauCeti.W1p.value (TauCeti.Wkp.firstOrder p w)‖ := by
    cases simplexOpen_eq_simplexOpens T; rfl
  rw [h1, TauCeti.Wkp.value_firstOrder p w]

private lemma w1p_sub_brokenDG_cell_eq {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q) {p : ℕ}
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (v : BrokenDGSpace hmesh p)
    (T : {S // S ∈ mesh}) (uCell qWkp : TauCeti.Wkp volume (simplexOpens T.1) 2 (p + 1))
    (hu_ae : (TauCeti.Wkp.value (p + 1) uCell : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpens T.1)]
      (TauCeti.W1p.value u : Euc[d] → ℝ))
    (hq_ae : (TauCeti.Wkp.value (p + 1) qWkp : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpens T.1)]
      (v.cellPoly T : Euc[d] → ℝ)) :
    (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v).cell T =
      wkpOpensToOpen T.1 1 (TauCeti.Wkp.firstOrder p (uCell - qWkp)) := by
  apply TauCeti.W1p.ext_value; apply Lp.ext
  have hsub_ae : (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u -
      brokenDGToBrokenH1 hmesh p v).cell T) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (simplexOpen T.1)]
      fun x ↦ TauCeti.W1p.value u x - (v.cellPoly T : Euc[d] → ℝ) x := by
    have hcell_sub : (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v).cell T =
        (w1pToBrokenH1 hmesh u).cell T - (brokenDGToBrokenH1 hmesh p v).cell T := rfl
    have hvs : TauCeti.W1p.value ((w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v).cell T) =
        TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) -
        TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p v).cell T) := by
      rw [hcell_sub, ← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply]
    have h2 : (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (simplexOpen T.1)] (TauCeti.W1p.value u : Euc[d] → ℝ) := by
      rw [w1pToBrokenH1_cell]
      exact TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh T.2) u
    have h3 : (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p v).cell T) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (simplexOpen T.1)] (v.cellPoly T : Euc[d] → ℝ) := by
      simpa only [coe_simplexOpen T.1] using value_brokenDGToBrokenH1_ae v T
    rw [hvs]
    filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T))
        (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p v).cell T)), h2, h3]
      with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3]
  have hrhs_ae : (TauCeti.W1p.value (wkpOpensToOpen T.1 1
      (TauCeti.Wkp.firstOrder p (uCell - qWkp))) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (simplexOpen T.1)]
      fun x ↦ TauCeti.W1p.value u x - (v.cellPoly T : Euc[d] → ℝ) x := by
    rw [wkpOpensToOpen_firstOrder_value, simplexOpen_eq_simplexOpens T.1]
    have hs : TauCeti.Wkp.value (p + 1) (uCell - qWkp) =
        TauCeti.Wkp.value (p + 1) uCell - TauCeti.Wkp.value (p + 1) qWkp := by
      simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL (p + 1)) _ _
    rw [hs]
    filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value (p + 1) uCell)
      (TauCeti.Wkp.value (p + 1) qWkp), hu_ae, hq_ae] with x hxs hxu hxq
    rw [hxs, Pi.sub_apply, hxu, hxq]
  exact hsub_ae.trans hrhs_ae.symm

private lemma cell_norm_terms_le_of_sobolev {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]}
    {σ Q : ℝ} {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (_hmesh : IsConformingMesh Ω mesh σ Q) (T : {S // S ∈ mesh}) {p : ℕ}
    (e_cell : TauCeti.W1p volume (simplexOpen T.1) 2) (C0 C_tr C_ex S : ℝ)
    (hC0 : 0 ≤ C0) (hCtr : 0 ≤ C_tr) (hCex : 0 ≤ C_ex) (hS : 0 ≤ S)
    (hCtr_eq : ((d : ℝ) + 1) * 4 * σ * max σ 2 * max (d : ℝ) 2 = C_tr)
    (hn0 : ‖TauCeti.W1p.value e_cell‖ ≤ C0 * cellDiam T.1 ^ (p + 1) * S)
    (hn1 : ‖TauCeti.W1p.gradient e_cell‖ ≤ C0 * cellDiam T.1 ^ p * S) :
    data.μ * ‖TauCeti.W1p.value e_cell‖ ^ 2 +
        data.kMaxCell T.1 * ‖TauCeti.W1p.gradient e_cell‖ ^ 2 +
        ((d : ℝ) + 1) * 4 * σ * max σ 2 * max (d : ℝ) 2 * data.kMaxCell T.1 *
          (cellDiam T.1)⁻¹ *
          (‖TauCeti.W1p.gradient e_cell‖ + (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.value e_cell‖) *
          ‖TauCeti.W1p.value e_cell‖ ≤
      (C0 ^ 2 * (1 + C_tr * 2 + C_ex * 2)) *
        ((data.μ * cellDiam T.1 ^ 2 + data.kMaxCell T.1) * cellDiam T.1 ^ (2 * p) * S ^ 2) := by
  have hdiam_pos := diam_closedInterior_pos T.1
  have hmu := data.hμ.le
  have hk := (data.hkMin_pos T.1 T.2).le.trans (data.kMinCell_le_kMaxCell T.2)
  have hpow : (cellDiam T.1 ^ p) ^ 2 = cellDiam T.1 ^ (2 * p) := by
    rw [← pow_mul, mul_comm p 2]
  have h0sq : ‖TauCeti.W1p.value e_cell‖ ^ 2 ≤
      C0 ^ 2 * cellDiam T.1 ^ 2 * cellDiam T.1 ^ (2 * p) * S ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hn0 2
    refine h.trans_eq ?_
    rw [mul_pow, mul_pow, pow_add, pow_one, mul_pow, hpow]; ring
  have h1sq : ‖TauCeti.W1p.gradient e_cell‖ ^ 2 ≤
      C0 ^ 2 * cellDiam T.1 ^ (2 * p) * S ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hn1 2
    refine h.trans_eq ?_
    rw [mul_pow, mul_pow, hpow]
  have hinv0 : (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.value e_cell‖ ≤ C0 * cellDiam T.1 ^ p * S := by
    have hcd_eq : Metric.diam T.1.closedInterior = cellDiam T.1 := rfl
    have h := mul_le_mul_of_nonneg_left hn0 (inv_nonneg.mpr hdiam_pos.le)
    rw [hcd_eq] at h
    refine h.trans_eq ?_
    have hcd_ne : cellDiam T.1 ≠ 0 := hdiam_pos.ne'
    rw [pow_succ]; field_simp [hcd_ne]
  have hsum_le : ‖TauCeti.W1p.gradient e_cell‖ + (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.value e_cell‖ ≤
      2 * (C0 * cellDiam T.1 ^ p * S) := by linarith
  have hprod_le : (‖TauCeti.W1p.gradient e_cell‖ +
        (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.value e_cell‖) *
      ((cellDiam T.1)⁻¹ * ‖TauCeti.W1p.value e_cell‖) ≤
      2 * C0 ^ 2 * cellDiam T.1 ^ (2 * p) * S ^ 2 := by
    have h1 := mul_le_mul hsum_le hinv0
      (mul_nonneg (inv_nonneg.mpr hdiam_pos.le) (norm_nonneg _))
      (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hC0 (pow_nonneg hdiam_pos.le p)) hS))
    refine h1.trans_eq ?_
    calc 2 * (C0 * cellDiam T.1 ^ p * S) * (C0 * cellDiam T.1 ^ p * S)
        = 2 * C0 ^ 2 * (cellDiam T.1 ^ p) ^ 2 * S ^ 2 := by ring
      _ = 2 * C0 ^ 2 * cellDiam T.1 ^ (2 * p) * S ^ 2 := by rw [hpow]
  have htr_term : ((d : ℝ) + 1) * 4 * σ * max σ 2 * max (d : ℝ) 2 * data.kMaxCell T.1 *
        (cellDiam T.1)⁻¹ *
        (‖TauCeti.W1p.gradient e_cell‖ + (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.value e_cell‖) *
        ‖TauCeti.W1p.value e_cell‖ ≤
      C_tr * 2 * C0 ^ 2 * data.kMaxCell T.1 * cellDiam T.1 ^ (2 * p) * S ^ 2 := by
    calc ((d : ℝ) + 1) * 4 * σ * max σ 2 * max (d : ℝ) 2 * data.kMaxCell T.1 *
            (cellDiam T.1)⁻¹ *
            (‖TauCeti.W1p.gradient e_cell‖ + (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.value e_cell‖) *
            ‖TauCeti.W1p.value e_cell‖
        = C_tr * data.kMaxCell T.1 *
            ((‖TauCeti.W1p.gradient e_cell‖ + (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.value e_cell‖) *
              ((cellDiam T.1)⁻¹ * ‖TauCeti.W1p.value e_cell‖)) := by
            rw [← hCtr_eq]; ring
      _ ≤ C_tr * data.kMaxCell T.1 * (2 * C0 ^ 2 * cellDiam T.1 ^ (2 * p) * S ^ 2) :=
            mul_le_mul_of_nonneg_left hprod_le (mul_nonneg hCtr hk)
      _ = _ := by ring
  have hmu_le : data.μ * ‖TauCeti.W1p.value e_cell‖ ^ 2 ≤
      C0 ^ 2 * (data.μ * cellDiam T.1 ^ 2) * cellDiam T.1 ^ (2 * p) * S ^ 2 :=
    (mul_le_mul_of_nonneg_left h0sq hmu).trans_eq (by ring)
  have hk_le : data.kMaxCell T.1 * ‖TauCeti.W1p.gradient e_cell‖ ^ 2 ≤
      C0 ^ 2 * data.kMaxCell T.1 * cellDiam T.1 ^ (2 * p) * S ^ 2 :=
    (mul_le_mul_of_nonneg_left h1sq hk).trans_eq (by ring)
  have hmu_k_nn : 0 ≤ cellDiam T.1 ^ (2 * p) * S ^ 2 :=
    mul_nonneg (pow_nonneg hdiam_pos.le _) (sq_nonneg _)
  have hk_le_sum : data.kMaxCell T.1 ≤ data.μ * cellDiam T.1 ^ 2 + data.kMaxCell T.1 :=
    le_add_of_nonneg_left (mul_nonneg hmu (sq_nonneg _))
  have h_tr_ex : C_tr * 2 * C0 ^ 2 * data.kMaxCell T.1 * cellDiam T.1 ^ (2 * p) * S ^ 2 ≤
      (C_tr * 2 + C_ex * 2) * C0 ^ 2 * (data.μ * cellDiam T.1 ^ 2 + data.kMaxCell T.1) *
        cellDiam T.1 ^ (2 * p) * S ^ 2 := by
    have h1 : C_tr * 2 ≤ C_tr * 2 + C_ex * 2 := le_add_of_nonneg_right (by positivity)
    have h2 : C_tr * 2 * C0 ^ 2 * data.kMaxCell T.1 ≤
        (C_tr * 2 + C_ex * 2) * C0 ^ 2 * (data.μ * cellDiam T.1 ^ 2 + data.kMaxCell T.1) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) hk_le_sum hk
        (mul_nonneg (add_nonneg (mul_nonneg hCtr (by norm_num)) (mul_nonneg hCex (by norm_num)))
          (sq_nonneg C0))
    exact (mul_le_mul_of_nonneg_right h2 hmu_k_nn).trans_eq' (by ring) |>.trans_eq (by ring)
  calc data.μ * ‖TauCeti.W1p.value e_cell‖ ^ 2 +
          data.kMaxCell T.1 * ‖TauCeti.W1p.gradient e_cell‖ ^ 2 +
          ((d : ℝ) + 1) * 4 * σ * max σ 2 * max (d : ℝ) 2 * data.kMaxCell T.1 *
            (cellDiam T.1)⁻¹ *
            (‖TauCeti.W1p.gradient e_cell‖ + (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.value e_cell‖) *
            ‖TauCeti.W1p.value e_cell‖
      ≤ C0 ^ 2 * (data.μ * cellDiam T.1 ^ 2) * cellDiam T.1 ^ (2 * p) * S ^ 2 +
          C0 ^ 2 * data.kMaxCell T.1 * cellDiam T.1 ^ (2 * p) * S ^ 2 +
          (C_tr * 2 + C_ex * 2) * C0 ^ 2 * (data.μ * cellDiam T.1 ^ 2 + data.kMaxCell T.1) *
            cellDiam T.1 ^ (2 * p) * S ^ 2 :=
        add_le_add (add_le_add hmu_le hk_le) (htr_term.trans h_tr_ex)
    _ = _ := by ring

private lemma dgEnergyNorm_eq_zero_of_mesh_empty {Ω : Set Euc[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hmesh : IsConformingMesh Ω ∅ σ Q) (hpart : IsBoundaryFacetPartition Ω ∅ Γ_D Γ_N)
    (data : ReactionDiffusionData Ω ∅ Γ_D Γ_N) (e : BrokenH1Fun hmesh) :
    dgEnergyNorm data hmesh Γ_D e = 0 := by
  have hGD : Γ_D = ∅ := Finset.eq_empty_of_forall_notMem fun F hF ↦ by
    have h1 := (mem_boundaryMeshFacets_iff.mp (hpart.subset_dirichlet hF)).1
    simp at h1
  have hOI : orientedInteriorFacets hmesh = ∅ := Finset.eq_empty_of_forall_notMem fun F hF ↦ by
    have h1 := (mem_interiorMeshFacets_iff.mp (orientedInteriorFacets_subset hmesh hF)).1
    simp at h1
  have hs1 : ∑ F ∈ Γ_D, (data.sigmaF hmesh F / faceDiam F) *
      ∫ x in simplexFace F.1 F.2, (e.facetJump F x) ^ 2 ∂μHE[d - 1] = 0 :=
    Finset.sum_eq_zero fun F hF ↦ False.elim (by rw [hGD] at hF; simp at hF)
  have hs2 : ∑ F ∈ orientedInteriorFacets hmesh, (data.sigmaF hmesh F / faceDiam F) *
      ∫ x in simplexFace F.1 F.2, (e.facetJump F x) ^ 2 ∂μHE[d - 1] = 0 :=
    Finset.sum_eq_zero fun F hF ↦ False.elim (by rw [hOI] at hF; simp at hF)
  rw [dgEnergyNorm_def'', dgEnergyNormSq_def'', brokenEnergyNormSq_def'',
    brokenContBilinear_def'', hs1, hs2, Finset.attach_empty]
  simp

end AprioriEnergyHelpers

/-! ### 4. Main A Priori Prediction and dG-Energy Correction Estimates -/

section MainAprioriEnergy

/-- **Lemma 3 (Part 2, optimal prediction estimate `\eqref{eq_pre_H1_bound}`)**:
For `2 ≤ d`, `1 ≤ p`, and `γ₀ ≥ γ_min`, the Step-1 prediction solution `ubar` satisfies
`‖u - \bar{u}_h‖_{dG} ≤ C (∑_T (μ h_T^2 + K_{max,T}) h_T^{2p} |u|_{H^{p+1}(T)}^2)^{1/2}`
with `C` depending only on `(d, p, σ, γ₀)`. -/
theorem lemma_dG_convergence (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (hp : 1 ≤ p) (σ : ℝ) :
    ∃ γ_min > (0 : ℝ), ∀ γ₀ ≥ γ_min, ∃ C > (0 : ℝ),
      ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
        {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
        (hmesh : IsConformingMesh Ω mesh σ Q), IsFaceToFaceMesh mesh →
        ∀ (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
          (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
          {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2},
          IsWeakSolution data hmesh hpart u →
          ∀ (uCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpens T.1) 2 (p + 1)),
          (∀ T : {S // S ∈ mesh},
            (TauCeti.Wkp.value (p + 1) (uCells T) : Euc[d] → ℝ) =ᵐ[
              volume.restrict (simplexOpens T.1)] (TauCeti.W1p.value u : Euc[d] → ℝ)) →
          ∀ {ubar : BrokenDGSpace hmesh p}, IsPredictionSol data hmesh hpart γ₀ p ubar →
          dgEnergyNorm data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) ≤
            C * Real.sqrt (∑ T ∈ mesh.attach,
              (data.μ * cellDiam T.1 ^ 2 + data.kMaxCell T.1) * cellDiam T.1 ^ (2 * p) *
                sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) := by
  obtain ⟨γ_min, hγ_pos, hcea⟩ := lemma_dG_convergence_cea d p hd σ
  obtain ⟨C_bh, hCbh_pos, hbh⟩ := exists_sobolev_approx_simplex (d := d) p σ
  refine ⟨γ_min, hγ_pos, fun γ₀ hγ₀ ↦ ?_⟩
  obtain ⟨C_cea, hCcea_pos, hcea_bd⟩ := hcea γ₀ hγ₀
  let C_tr : ℝ := ((d : ℝ) + 1) * 4 * σ * max σ 2 * max (d : ℝ) 2
  let C_g : ℝ := ((d : ℝ) + 1) * (d : ℝ) * (Real.sqrt d + 1) * max σ 2 * max (d : ℝ) 2
  let C_fac : ℝ := C_bh ^ 2 * (1 + C_tr * 2 + C_g * 2)
  refine ⟨C_cea * (Real.sqrt C_fac + Real.sqrt (C_g * 2 * C_bh ^ 2)), by positivity,
    fun {Ω mesh Q Γ_D Γ_N} hmesh hface hpart data {u} hu uCells huCells {ubar} hubar ↦ ?_⟩
  have hσ₀_ge2 : ∀ T ∈ mesh, 2 ≤ σ := fun T hT ↦
    two_le_of_isShapeRegularSimplex (hmesh.isShapeRegularSimplex hT)
  let uCells2 : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpen T.1) 2 2 :=
    fun T ↦ wkpOpensToOpen T.1 2 (lowerOrderN (simplexOpens T.1) (by omega : 2 ≤ p + 1)
      (uCells T))
  have huCells2 : ∀ T : {S // S ∈ mesh},
      (TauCeti.Wkp.value 2 (uCells2 T) : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T.1)]
        (TauCeti.W1p.value u : Euc[d] → ℝ) := fun T ↦ by
    have h1 : (TauCeti.Wkp.value 2 (uCells2 T) : Euc[d] → ℝ) =
        (TauCeti.Wkp.value (p + 1) (uCells T) : Euc[d] → ℝ) := by
      rw [value_wkpOpensToOpen, value_lowerOrderN]
    rw [h1, simplexOpen_eq_simplexOpens T.1]
    exact huCells T
  choose q hq_mem qWkp hqWkp_ae hqWkp_est using fun T : {S // S ∈ mesh} ↦
    hbh T.1 (hmesh.isShapeRegularSimplex T.2) (uCells T)
  let v : BrokenDGSpace hmesh p := ⟨fun T ↦ ⟨q T, hq_mem T⟩⟩
  have hcea_v := hcea_bd hmesh hface hpart data hu uCells2 huCells2 hubar v
  let e_u := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v
  have hcell_eq : ∀ T : {S // S ∈ mesh},
      e_u.cell T = wkpOpensToOpen T.1 1 (TauCeti.Wkp.firstOrder p (uCells T - qWkp T)) :=
    fun T ↦ w1p_sub_brokenDG_cell_eq hmesh u v T (uCells T) (qWkp T) (huCells T) (hqWkp_ae T)
  have hcell_w2 : ∀ T : {S // S ∈ mesh},
      uCells2 T - dgCellW2p v T =
        wkpOpensToOpen T.1 2 (lowerOrderN (simplexOpens T.1) (by omega : 2 ≤ p + 1)
          (uCells T - qWkp T)) := fun T ↦ by
    apply TauCeti.Wkp.ext 2
    have hlhs : TauCeti.Wkp.value 2 (uCells2 T - dgCellW2p v T) =
        TauCeti.Wkp.value 2 (uCells2 T) - TauCeti.Wkp.value 2 (dgCellW2p v T) := by
      simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL 2) _ _
    rw [hlhs]
    apply Lp.ext
    have h1 : (TauCeti.Wkp.value 2 (uCells2 T) : Euc[d] → ℝ) =
        (TauCeti.Wkp.value (p + 1) (uCells T) : Euc[d] → ℝ) := by
      rw [value_wkpOpensToOpen, value_lowerOrderN]
    have h2 : (TauCeti.Wkp.value 2 (dgCellW2p v T) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (simplexOpen T.1)] q T := by
      simpa [v] using value_dgCellW2p_ae v T
    have hrhs : (TauCeti.Wkp.value 2 (wkpOpensToOpen T.1 2 (lowerOrderN (simplexOpens T.1)
        (by omega : 2 ≤ p + 1) (uCells T - qWkp T))) : Euc[d] → ℝ) =
        (TauCeti.Wkp.value (p + 1) (uCells T - qWkp T) : Euc[d] → ℝ) := by
      rw [value_wkpOpensToOpen, value_lowerOrderN]
    have hsub_val : TauCeti.Wkp.value (p + 1) (uCells T - qWkp T) =
        TauCeti.Wkp.value (p + 1) (uCells T) - TauCeti.Wkp.value (p + 1) (qWkp T) := by
      simpa only [← TauCeti.Wkp.valueL_apply] using map_sub (TauCeti.Wkp.valueL (p + 1)) _ _
    have hq_ae' : (TauCeti.Wkp.value (p + 1) (qWkp T) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (simplexOpen T.1)] q T := by
      rw [simplexOpen_eq_simplexOpens T.1]; exact hqWkp_ae T
    filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value 2 (uCells2 T))
        (TauCeti.Wkp.value 2 (dgCellW2p v T)), h2,
      Lp.coeFn_sub (TauCeti.Wkp.value (p + 1) (uCells T))
        (TauCeti.Wkp.value (p + 1) (qWkp T)), hq_ae'] with x hxs1 hx2 hxs2 hxq
    rw [hxs1, Pi.sub_apply, congrFun h1 x, hx2, congrFun hrhs x, hsub_val, hxs2, Pi.sub_apply, hxq]
  have hnorm_bounds : ∀ T : {S // S ∈ mesh},
      let S_p1 := sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T)
      ‖TauCeti.W1p.value (e_u.cell T)‖ ≤ C_bh * cellDiam T.1 ^ (p + 1) * S_p1 ∧
      ‖TauCeti.W1p.gradient (e_u.cell T)‖ ≤ C_bh * cellDiam T.1 ^ p * S_p1 ∧
      ‖TauCeti.Wkp.iteratedGradient 1 (uCells2 T - dgCellW2p v T)‖ ≤
        C_bh * cellDiam T.1 ^ (p - 1) * S_p1 := fun T ↦ by
    have h0 := hqWkp_est T 0 (Nat.zero_le _)
    have h1 := hqWkp_est T 1 (by omega)
    have h2 := hqWkp_est T 2 (by omega)
    have hcd_eq : Metric.diam T.1.closedInterior = cellDiam T.1 := rfl
    rw [Nat.sub_zero, hcd_eq] at h0
    rw [show p + 1 - 1 = p by omega, hcd_eq] at h1
    rw [show p + 1 - 2 = p - 1 by omega, hcd_eq] at h2
    refine ⟨?_, ?_, ?_⟩
    · have hv : ‖TauCeti.W1p.value (e_u.cell T)‖ =
          sobolevSeminorm (simplexOpens T.1) 0 (p + 1) (Nat.zero_le _) (uCells T - qWkp T) := by
        rw [hcell_eq T]; exact norm_value_wkpOpensToOpen_firstOrder (uCells T - qWkp T)
      exact hv ▸ h0
    · have hg : ‖TauCeti.W1p.gradient (e_u.cell T)‖ =
          sobolevSeminorm (simplexOpens T.1) 1 (p + 1) (by omega) (uCells T - qWkp T) := by
        rw [hcell_eq T, norm_wkpOpensToOpen_w1p_gradient, firstOrder_eq_lowerOrderN hp,
          sobolevSeminorm_succ_order, TauCeti.Wkp.iteratedGradient_zero]
      exact hg ▸ h1
    · have h2' : ‖TauCeti.Wkp.iteratedGradient 1 (uCells2 T - dgCellW2p v T)‖ =
          sobolevSeminorm (simplexOpens T.1) 2 (p + 1) (by omega) (uCells T - qWkp T) := by
        rw [hcell_w2 T, norm_wkpOpensToOpen_iteratedGradient, sobolevSeminorm_succ_order]
      exact h2' ▸ h2
  have hlo_grad : ∀ T : {S // S ∈ mesh},
      TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (uCells2 T - dgCellW2p v T) :
        TauCeti.W1p volume (simplexOpen T.1) 2) =
      TauCeti.W1p.gradient (e_u.cell T) := fun T ↦ by
    rw [hcell_eq T, hcell_w2 T, wkpOpensToOpen_lowerOrder_two, lowerOrder_two_lowerOrderN hp]
  have hdgn_le : dgEnergyNorm data hmesh Γ_D e_u ≤
      Real.sqrt C_fac * Real.sqrt (∑ T ∈ mesh.attach,
        (data.μ * cellDiam T.1 ^ 2 + data.kMaxCell T.1) * cellDiam T.1 ^ (2 * p) *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) := by
    rcases mesh.eq_empty_or_nonempty with rfl | ⟨T0, hT0⟩
    · rw [dgEnergyNorm_eq_zero_of_mesh_empty hmesh hpart data e_u]
      simp
    have hσ_nn : 0 ≤ σ := by linarith [hσ₀_ge2 T0 hT0]
    have hCtr_nn : 0 ≤ C_tr := by dsimp only [C_tr]; positivity
    have hCg_nn : 0 ≤ C_g := by dsimp only [C_g]; positivity
    have hCfac_nn : 0 ≤ C_fac := by dsimp only [C_fac]; positivity
    rw [dgEnergyNorm_def'', ← Real.sqrt_mul hCfac_nn]
    refine Real.sqrt_le_sqrt ((dgEnergyNormSq_w1p_sub_brokenDG_le hd data hmesh hpart u v).trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ ↦ ?_
    obtain ⟨hn0, hn1, _⟩ := hnorm_bounds T
    exact cell_norm_terms_le_of_sobolev data hmesh T (e_u.cell T) C_bh C_tr C_g
      (sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T))
      hCbh_pos.le hCtr_nn hCg_nn (sobolevSeminorm_nonneg _ _ _ _ _)
      rfl hn0 hn1
  have hbd_le : Real.sqrt (∑ T ∈ mesh.attach,
        cellDiam T.1 * cellGradBoundaryNormSq data T (uCells2 T - dgCellW2p v T)) ≤
      Real.sqrt (C_g * 2 * C_bh ^ 2) * Real.sqrt (∑ T ∈ mesh.attach,
        (data.μ * cellDiam T.1 ^ 2 + data.kMaxCell T.1) * cellDiam T.1 ^ (2 * p) *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) := by
    rcases mesh.eq_empty_or_nonempty with rfl | ⟨T0, hT0⟩
    · simp
    have hσ_nn : 0 ≤ σ := by linarith [hσ₀_ge2 T0 hT0]
    have hCg_nn : 0 ≤ C_g := by dsimp only [C_g]; positivity
    have hCgbh_nn : 0 ≤ C_g * 2 * C_bh ^ 2 := by positivity
    rw [← Real.sqrt_mul hCgbh_nn]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ ↦ ?_
    obtain ⟨_, hn1, hn2⟩ := hnorm_bounds T
    have hdiam_pos := diam_closedInterior_pos T.1
    have hcd_eq : Metric.diam T.1.closedInterior = cellDiam T.1 := rfl
    have hcd_ne : cellDiam T.1 ≠ 0 := hdiam_pos.ne'
    have hmu := data.hμ.le
    have hk := (data.hkMin_pos T.1 T.2).le.trans (data.kMinCell_le_kMaxCell T.2)
    let S := sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T)
    have hS_nn : 0 ≤ S := sobolevSeminorm_nonneg _ _ _ _ _
    have hcell := cellGradBoundaryNormSq_le_sobolev data hmesh T (uCells2 T - dgCellW2p v T)
    rw [hlo_grad T] at hcell
    have hinv1 : (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.gradient (e_u.cell T)‖ ≤
        C_bh * cellDiam T.1 ^ (p - 1) * S := by
      have h := mul_le_mul_of_nonneg_left hn1 (inv_nonneg.mpr hdiam_pos.le)
      rw [hcd_eq] at h
      refine h.trans_eq ?_
      have hp_eq : cellDiam T.1 ^ p = cellDiam T.1 * cellDiam T.1 ^ (p - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [hp_eq]; dsimp only [S]; field_simp [hcd_ne]
    have hsum2 : ‖TauCeti.Wkp.iteratedGradient 1 (uCells2 T - dgCellW2p v T)‖ +
          (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.gradient (e_u.cell T)‖ ≤
        2 * (C_bh * cellDiam T.1 ^ (p - 1) * S) := by linarith
    have hprod : (‖TauCeti.Wkp.iteratedGradient 1 (uCells2 T - dgCellW2p v T)‖ +
            (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.gradient (e_u.cell T)‖) *
          ‖TauCeti.W1p.gradient (e_u.cell T)‖ ≤
        2 * C_bh ^ 2 * cellDiam T.1 ^ (p - 1) * cellDiam T.1 ^ p * S ^ 2 := by
      have h1 := mul_le_mul hsum2 hn1 (norm_nonneg _)
        (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hCbh_pos.le
          (pow_nonneg hdiam_pos.le (p - 1))) hS_nn))
      exact h1.trans_eq (by ring)
    have hpow_tot : cellDiam T.1 * (cellDiam T.1 ^ (p - 1) * cellDiam T.1 ^ p) =
        cellDiam T.1 ^ (2 * p) := by
      calc cellDiam T.1 * (cellDiam T.1 ^ (p - 1) * cellDiam T.1 ^ p)
          = (cellDiam T.1 ^ (p - 1) * cellDiam T.1) * cellDiam T.1 ^ p := by ring
        _ = cellDiam T.1 ^ p * cellDiam T.1 ^ p := by
            rw [← pow_succ, show p - 1 + 1 = p by omega]
        _ = cellDiam T.1 ^ (2 * p) := by rw [← pow_add, show p + p = 2 * p by omega]
    have hk_le_sum : data.kMaxCell T.1 ≤ data.μ * cellDiam T.1 ^ 2 + data.kMaxCell T.1 :=
      le_add_of_nonneg_left (mul_nonneg hmu (sq_nonneg _))
    calc cellDiam T.1 * cellGradBoundaryNormSq data T (uCells2 T - dgCellW2p v T)
        ≤ cellDiam T.1 * (C_g * data.kMaxCell T.1 *
            ((‖TauCeti.Wkp.iteratedGradient 1 (uCells2 T - dgCellW2p v T)‖ +
              (cellDiam T.1)⁻¹ * ‖TauCeti.W1p.gradient (e_u.cell T)‖) *
              ‖TauCeti.W1p.gradient (e_u.cell T)‖)) := by
            refine mul_le_mul_of_nonneg_left (hcell.trans_eq ?_) hdiam_pos.le
            dsimp only [C_g]; ring
      _ ≤ cellDiam T.1 * (C_g * data.kMaxCell T.1 *
            (2 * C_bh ^ 2 * cellDiam T.1 ^ (p - 1) * cellDiam T.1 ^ p * S ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod
              (mul_nonneg hCg_nn hk)) hdiam_pos.le
      _ = C_g * 2 * C_bh ^ 2 * data.kMaxCell T.1 *
            (cellDiam T.1 * (cellDiam T.1 ^ (p - 1) * cellDiam T.1 ^ p)) * S ^ 2 := by ring
      _ = C_g * 2 * C_bh ^ 2 * data.kMaxCell T.1 * cellDiam T.1 ^ (2 * p) * S ^ 2 := by
            rw [hpow_tot]
      _ ≤ C_g * 2 * C_bh ^ 2 * ((data.μ * cellDiam T.1 ^ 2 + data.kMaxCell T.1) *
            cellDiam T.1 ^ (2 * p) * S ^ 2) := by
            have hm := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hk_le_sum hCgbh_nn)
                (pow_nonneg hdiam_pos.le (2 * p)))
              (sq_nonneg S)
            rw [hcd_eq] at hm
            exact hm.trans_eq' (by ring) |>.trans_eq (by ring)
  let S_tot := Real.sqrt (∑ T ∈ mesh.attach,
    (data.μ * cellDiam T.1 ^ 2 + data.kMaxCell T.1) * cellDiam T.1 ^ (2 * p) *
      sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2)
  calc dgEnergyNorm data hmesh Γ_D
        (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar)
      ≤ C_cea * (dgEnergyNorm data hmesh Γ_D e_u +
          Real.sqrt (∑ T ∈ mesh.attach,
            cellDiam T.1 * cellGradBoundaryNormSq data T (uCells2 T - dgCellW2p v T))) := hcea_v
    _ ≤ C_cea * (Real.sqrt C_fac * S_tot + Real.sqrt (C_g * 2 * C_bh ^ 2) * S_tot) :=
        mul_le_mul_of_nonneg_left (add_le_add hdgn_le hbd_le) hCcea_pos.le
    _ = C_cea * (Real.sqrt C_fac + Real.sqrt (C_g * 2 * C_bh ^ 2)) * S_tot := by ring

/-- **Lemma 4 (Correction error estimate `\eqref{lemma_optimization_convergence}`)**:
For sufficiently large `γ₀ ≥ γ_min`, any minimizer `u_h ∈ X_h` of the dG energy correction step
satisfies `‖u_h - \bar{u}_h‖_{dG} ≤ C (‖u - v_h‖_{dG} + ‖u - \bar{u}_h‖_{dG})` for every
`v_h ∈ X_h`, with `C` depending only on `(d, p, σ, γ₀)`. -/
theorem lemma_optimization_convergence (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (σ : ℝ) :
    ∃ γ_min > (0 : ℝ), ∀ γ₀ ≥ γ_min, ∃ C > (0 : ℝ),
      ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
        {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
        (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
        (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
        {X_h : Set (BrokenDGSpace hmesh p)} {ubar u_h : BrokenDGSpace hmesh p},
        IsDGEnergyCorrectionSol data hmesh hpart γ₀ p X_h ubar u_h →
        ∀ (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (v_h : BrokenDGSpace hmesh p),
          v_h ∈ X_h →
          dgEnergyNorm data hmesh Γ_D
              (brokenDGToBrokenH1 hmesh p u_h - brokenDGToBrokenH1 hmesh p ubar) ≤
            C * (dgEnergyNorm data hmesh Γ_D
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
              dgEnergyNorm data hmesh Γ_D
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar)) := by
  obtain ⟨γ_min, hγ_pos, c_coer, hc_pos, hcb⟩ := exists_dgBilinear_coercive_bounded d p hd σ
  refine ⟨γ_min, hγ_pos, fun γ₀ hγ₀ ↦ ?_⟩
  obtain ⟨C_bnd, hCbnd_pos, hcb_bnd⟩ := hcb γ₀ hγ₀
  refine ⟨Real.sqrt (C_bnd / c_coer), Real.sqrt_pos.mpr (div_pos hCbnd_pos hc_pos),
    fun {Ω mesh Q Γ_D Γ_N} hmesh hpart data {X_h ubar u_h} hu_h u v_h hv_h ↦ ?_⟩
  obtain ⟨hcoer, hbound⟩ := hcb_bnd hmesh hpart data
  have hopt := hu_h.2 v_h hv_h
  have hcoer_u := hcoer (u_h - ubar)
  have hbd_v := hbound (v_h - ubar) (v_h - ubar)
  have hsq : dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (u_h - ubar)) ^ 2 ≤
      (C_bnd / c_coer) * dgEnergyNorm data hmesh Γ_D
        (brokenDGToBrokenH1 hmesh p (v_h - ubar)) ^ 2 := by
    have h1 : c_coer * dgEnergyNorm data hmesh Γ_D
          (brokenDGToBrokenH1 hmesh p (u_h - ubar)) ^ 2 ≤
        C_bnd * dgEnergyNorm data hmesh Γ_D
          (brokenDGToBrokenH1 hmesh p (v_h - ubar)) ^ 2 := by
      rw [dgEnergyNorm_sq data hmesh hpart (brokenDGToBrokenH1 hmesh p (u_h - ubar)), sq]
      exact hcoer_u.trans (hopt.trans ((le_abs_self _).trans (hbd_v.trans_eq (by ring))))
    rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]; linarith
  have hlin_u : brokenDGToBrokenH1 hmesh p (u_h - ubar) =
      brokenDGToBrokenH1 hmesh p u_h - brokenDGToBrokenH1 hmesh p ubar :=
    map_sub (brokenDGToBrokenH1 hmesh p) u_h ubar
  have hlin_v : brokenDGToBrokenH1 hmesh p (v_h - ubar) =
      brokenDGToBrokenH1 hmesh p v_h - brokenDGToBrokenH1 hmesh p ubar :=
    map_sub (brokenDGToBrokenH1 hmesh p) v_h ubar
  have hnorm_le : dgEnergyNorm data hmesh Γ_D
        (brokenDGToBrokenH1 hmesh p u_h - brokenDGToBrokenH1 hmesh p ubar) ≤
      Real.sqrt (C_bnd / c_coer) * dgEnergyNorm data hmesh Γ_D
        (brokenDGToBrokenH1 hmesh p v_h - brokenDGToBrokenH1 hmesh p ubar) := by
    rw [← hlin_u, ← hlin_v]
    have h0 : dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (u_h - ubar)) ^ 2 ≤
        (Real.sqrt (C_bnd / c_coer) *
          dgEnergyNorm data hmesh Γ_D (brokenDGToBrokenH1 hmesh p (v_h - ubar))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hCbnd_pos.le hc_pos.le)]
      exact hsq
    exact le_of_sq_le_sq h0
      (mul_nonneg (Real.sqrt_nonneg _) (dgEnergyNorm_nonneg data hmesh _))
  have htri : dgEnergyNorm data hmesh Γ_D
        (brokenDGToBrokenH1 hmesh p v_h - brokenDGToBrokenH1 hmesh p ubar) ≤
      dgEnergyNorm data hmesh Γ_D (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_h) +
        dgEnergyNorm data hmesh Γ_D (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) := by
    calc dgEnergyNorm data hmesh Γ_D
          (brokenDGToBrokenH1 hmesh p v_h - brokenDGToBrokenH1 hmesh p ubar)
        ≤ dgEnergyNorm data hmesh Γ_D
            (brokenDGToBrokenH1 hmesh p v_h - w1pToBrokenH1 hmesh u) +
          dgEnergyNorm data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) :=
          dgEnergyNorm_sub_le data hmesh hpart _ _ _
      _ = _ := by rw [dgEnergyNorm_sub_comm data hmesh (brokenDGToBrokenH1 hmesh p v_h)]
  exact hnorm_le.trans (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _))

/-- **Theorem 1 (A priori dG energy error estimate `\eqref{thm_apriori_energy}`)**:
For `2 ≤ d ≤ 3`, `1 ≤ p`, `γ₀ ≥ γ_min`, `u ∈ C(\bar Ω; [a, b]) ∩ H^{p+1}(\mathcal{T}_h)`,
and `X_h ∈ {X_h^{a,b,m}, X_h^{a,b}}`, the dG-energy correction solution `u_h` satisfies the
optimal convergence rate
`‖u - u_h‖_{dG}^2 ≤ C ∑_{T ∈ \mathcal{T}_h} h_T^{2p} (h_T^2 μ + K_{max,T}) |u|_{H^{p+1}(T)}^2`
with `C` depending only on `(d, p, σ, γ₀)`. -/
theorem thm_apriori_energy (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (hd3 : d ≤ 3) (hp : 1 ≤ p)
    (σ : ℝ) :
    ∃ γ_min > (0 : ℝ), ∀ γ₀ ≥ γ_min, ∃ C > (0 : ℝ),
      ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
        {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
        (hmesh : IsConformingMesh Ω mesh σ Q), IsFaceToFaceMesh mesh →
        ∀ (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
          (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
          {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2},
          IsWeakSolution data hmesh hpart u →
          ∀ (uCells : ∀ T : {S // S ∈ mesh}, TauCeti.Wkp volume (simplexOpens T.1) 2 (p + 1)),
          (∀ T : {S // S ∈ mesh},
            (TauCeti.Wkp.value (p + 1) (uCells T) : Euc[d] → ℝ) =ᵐ[
              volume.restrict (simplexOpens T.1)] (TauCeti.W1p.value u : Euc[d] → ℝ)) →
          ∀ {a b : ℝ} {v : Euc[d] → ℝ},
          ContinuousOn v (closure Ω) →
          (∀ x ∈ closure Ω, v x ∈ Set.Icc a b) →
          (v =ᵐ[volume.restrict Ω] (TauCeti.W1p.value u : Euc[d] → ℝ)) →
          ∀ {X_h : Set (BrokenDGSpace hmesh p)},
          (X_h = admissibleBoundSet hmesh p a b ∨
            X_h = admissibleBoundMassSet hmesh p a b (∫ x in Ω, v x)) →
          ∀ {ubar u_h : BrokenDGSpace hmesh p},
          IsPredictionSol data hmesh hpart γ₀ p ubar →
          IsDGEnergyCorrectionSol data hmesh hpart γ₀ p X_h ubar u_h →
          dgEnergyNormSq data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p u_h) ≤
            C * ∑ T ∈ mesh.attach,
              cellDiam T.1 ^ (2 * p) * (cellDiam T.1 ^ 2 * data.μ + data.kMaxCell T.1) *
                sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 := by
  obtain ⟨γ₁, hγ₁, hpre⟩ := lemma_dG_convergence d p hd hp σ
  obtain ⟨γ₂, hγ₂, hopt⟩ := lemma_optimization_convergence d p hd σ
  obtain ⟨C_opt, hCopt_pos, hopt_ap⟩ := exists_optimalCandidate_sobolev_approx (d := d) hd3 hp σ
  refine ⟨max γ₁ γ₂, lt_of_lt_of_le hγ₁ (le_max_left _ _), fun γ₀ hγ₀ ↦ ?_⟩
  obtain ⟨C_pre, hCpre_pos, hpre_bd⟩ := hpre γ₀ ((le_max_left γ₁ γ₂).trans hγ₀)
  obtain ⟨C_cor, hCcor_pos, hcor_bd⟩ := hopt γ₀ ((le_max_right γ₁ γ₂).trans hγ₀)
  let C_tr : ℝ := ((d : ℝ) + 1) * 4 * σ * max σ 2 * max (d : ℝ) 2
  let C_cand : ℝ := C_opt ^ 2 * (1 + C_tr * 2 + 0 * 2)
  let C_tot : ℝ := ((1 + C_cor) * C_pre + C_cor * Real.sqrt C_cand) ^ 2
  refine ⟨max C_tot 1, by positivity,
    fun {Ω mesh Q Γ_D Γ_N} hmesh hface hpart data {u} hu uCells huCells {a b v}
      hv_cont hv_bdd hv_ae {X_h} hX {ubar u_h} hubar hu_h ↦ ?_⟩
  have hv_int : IntegrableOn v Ω volume :=
    (hv_cont.integrableOn_compact hmesh.isBounded.isCompact_closure).mono_set subset_closure
  let v_opt := optimalCandidate hmesh p a b v
  have hv_opt_mem : v_opt ∈ X_h := by
    rcases hX with rfl | rfl
    · exact optimalCandidate_mem_admissibleBoundSet hmesh p
        (fun T hT ↦ (hv_int.mono_set (hmesh.interior_subset hT)).congr_set_ae
          (ae_eq_volume_interior_closedInterior T).symm)
        hv_bdd
    · exact optimalCandidate_mem_admissibleBoundMassSet hmesh p hv_int hv_bdd
  have hpre_e := hpre_bd hmesh hface hpart data hu uCells huCells hubar
  have hcor_e := hcor_bd hmesh hpart data hu_h u v_opt hv_opt_mem
  have hv_opt_err : dgEnergyNorm data hmesh Γ_D
        (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_opt) ≤
      Real.sqrt C_cand * Real.sqrt (∑ T ∈ mesh.attach,
        (data.μ * cellDiam T.1 ^ 2 + data.kMaxCell T.1) * cellDiam T.1 ^ (2 * p) *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) := by
    rcases mesh.eq_empty_or_nonempty with rfl | ⟨T0, hT0⟩
    · rw [dgEnergyNorm_eq_zero_of_mesh_empty hmesh hpart data _]
      simp
    have hσ_nn : 0 ≤ σ := by
      linarith [two_le_of_isShapeRegularSimplex (hmesh.isShapeRegularSimplex hT0)]
    have hCtr_nn : 0 ≤ C_tr := by dsimp only [C_tr]; positivity
    have hCcand_nn : 0 ≤ C_cand := by dsimp only [C_cand]; positivity
    let e_v := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_opt
    have hcell_eq : ∀ T : {S // S ∈ mesh},
        e_v.cell T = wkpOpensToOpen T.1 1 (TauCeti.Wkp.firstOrder p
          (uCells T - polyToCellWkp T.1 (p + 1) p (optimalCandidateCellPoly T.1 p a b v))) :=
      fun T ↦ w1p_sub_brokenDG_cell_eq hmesh u v_opt T (uCells T)
        (polyToCellWkp T.1 (p + 1) p (optimalCandidateCellPoly T.1 p a b v))
        (huCells T) ((value_polyToCellWkp_ae T.1 (p + 1) p
          (optimalCandidateCellPoly T.1 p a b v)).trans
            (.of_forall fun x ↦ by rw [optimalCandidate_cellPoly]))
    rw [dgEnergyNorm_def'', ← Real.sqrt_mul hCcand_nn]
    refine Real.sqrt_le_sqrt ((dgEnergyNormSq_w1p_sub_brokenDG_le hd data hmesh hpart u v_opt).trans
      ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ ↦ ?_
    have hv_T_cont : ContinuousOn v T.1.closedInterior :=
      hv_cont.mono (hmesh.closedInterior_subset_closure T.2)
    have hv_T_bdd : ∀ x ∈ T.1.closedInterior, v x ∈ Set.Icc a b :=
      fun x hx ↦ hv_bdd x (hmesh.closedInterior_subset_closure T.2 hx)
    have hu_ae_v : (TauCeti.Wkp.value (p + 1) (uCells T) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (simplexOpens T.1)] v := by
      have hv_res :
          (TauCeti.W1p.value u : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpens T.1)] v := by
        rw [coe_simplexOpens T.1]
        exact ae_mono (Measure.restrict_mono (hmesh.interior_subset T.2) le_rfl) hv_ae.symm
      exact (huCells T).trans hv_res
    have hopt_T := hopt_ap T.1 (hmesh.isShapeRegularSimplex T.2) hv_T_cont hv_T_bdd (uCells T)
      hu_ae_v
    have h0 := hopt_T 0 (Nat.zero_le _)
    have h1 := hopt_T 1 (by omega)
    have hcd_eq : Metric.diam T.1.closedInterior = cellDiam T.1 := rfl
    rw [Nat.sub_zero, hcd_eq] at h0
    rw [show p + 1 - 1 = p by omega, hcd_eq] at h1
    have hn0 : ‖TauCeti.W1p.value (e_v.cell T)‖ ≤
        C_opt * cellDiam T.1 ^ (p + 1) *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) := by
      have hv : ‖TauCeti.W1p.value (e_v.cell T)‖ =
          sobolevSeminorm (simplexOpens T.1) 0 (p + 1) (Nat.zero_le _)
            (uCells T - polyToCellWkp T.1 (p + 1) p (optimalCandidateCellPoly T.1 p a b v)) := by
        rw [hcell_eq T]; exact norm_value_wkpOpensToOpen_firstOrder _
      exact hv ▸ h0
    have hn1 : ‖TauCeti.W1p.gradient (e_v.cell T)‖ ≤
        C_opt * cellDiam T.1 ^ p *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) := by
      have hg : ‖TauCeti.W1p.gradient (e_v.cell T)‖ =
          sobolevSeminorm (simplexOpens T.1) 1 (p + 1) (by omega)
            (uCells T - polyToCellWkp T.1 (p + 1) p (optimalCandidateCellPoly T.1 p a b v)) := by
        rw [hcell_eq T, norm_wkpOpensToOpen_w1p_gradient, firstOrder_eq_lowerOrderN hp,
          sobolevSeminorm_succ_order, TauCeti.Wkp.iteratedGradient_zero]
      exact hg ▸ h1
    exact cell_norm_terms_le_of_sobolev data hmesh T (e_v.cell T) C_opt C_tr 0
      (sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T))
      hCopt_pos.le hCtr_nn le_rfl (sobolevSeminorm_nonneg _ _ _ _ _)
      rfl hn0 hn1
  let S_tot := Real.sqrt (∑ T ∈ mesh.attach,
    (data.μ * cellDiam T.1 ^ 2 + data.kMaxCell T.1) * cellDiam T.1 ^ (2 * p) *
      sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2)
  have htri : dgEnergyNorm data hmesh Γ_D
        (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p u_h) ≤
      ((1 + C_cor) * C_pre + C_cor * Real.sqrt C_cand) * S_tot := by
    have h1 : dgEnergyNorm data hmesh Γ_D
          (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p u_h) ≤
        dgEnergyNorm data hmesh Γ_D
          (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
        dgEnergyNorm data hmesh Γ_D
          (brokenDGToBrokenH1 hmesh p u_h - brokenDGToBrokenH1 hmesh p ubar) := by
      calc dgEnergyNorm data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p u_h)
          ≤ dgEnergyNorm data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
            dgEnergyNorm data hmesh Γ_D
              (brokenDGToBrokenH1 hmesh p ubar - brokenDGToBrokenH1 hmesh p u_h) :=
            dgEnergyNorm_sub_le data hmesh hpart _ _ _
        _ = _ := by rw [dgEnergyNorm_sub_comm data hmesh (brokenDGToBrokenH1 hmesh p ubar)]
    have h2 : dgEnergyNorm data hmesh Γ_D
          (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
        dgEnergyNorm data hmesh Γ_D
          (brokenDGToBrokenH1 hmesh p u_h - brokenDGToBrokenH1 hmesh p ubar) ≤
        (1 + C_cor) * dgEnergyNorm data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
          C_cor * dgEnergyNorm data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_opt) := by
      calc dgEnergyNorm data hmesh Γ_D
            (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
          dgEnergyNorm data hmesh Γ_D
            (brokenDGToBrokenH1 hmesh p u_h - brokenDGToBrokenH1 hmesh p ubar)
          ≤ dgEnergyNorm data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
            C_cor * (dgEnergyNorm data hmesh Γ_D
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_opt) +
              dgEnergyNorm data hmesh Γ_D
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar)) :=
            add_le_add le_rfl hcor_e
        _ = _ := by ring
    calc dgEnergyNorm data hmesh Γ_D
          (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p u_h)
        ≤ (1 + C_cor) * dgEnergyNorm data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p ubar) +
            C_cor * dgEnergyNorm data hmesh Γ_D
              (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v_opt) := h1.trans h2
      _ ≤ (1 + C_cor) * (C_pre * S_tot) + C_cor * (Real.sqrt C_cand * S_tot) :=
          add_le_add (mul_le_mul_of_nonneg_left hpre_e (by positivity))
            (mul_le_mul_of_nonneg_left hv_opt_err hCcor_pos.le)
      _ = ((1 + C_cor) * C_pre + C_cor * Real.sqrt C_cand) * S_tot := by ring
  rw [← dgEnergyNorm_sq data hmesh hpart]
  have hsq_le := pow_le_pow_left₀ (dgEnergyNorm_nonneg data hmesh _) htri 2
  have hsum_nn : 0 ≤ ∑ T ∈ mesh.attach,
      (data.μ * cellDiam T.1 ^ 2 + data.kMaxCell T.1) * cellDiam T.1 ^ (2 * p) *
        sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 :=
    Finset.sum_nonneg fun T _ ↦ mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg data.hμ.le
      (sq_nonneg _)) ((data.hkMin_pos T.1 T.2).le.trans (data.kMinCell_le_kMaxCell T.2)))
      (pow_nonneg (diam_closedInterior_pos T.1).le _)) (sq_nonneg _)
  have hS_sq : S_tot ^ 2 = ∑ T ∈ mesh.attach,
      (data.μ * cellDiam T.1 ^ 2 + data.kMaxCell T.1) * cellDiam T.1 ^ (2 * p) *
        sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 :=
    Real.sq_sqrt hsum_nn
  rw [mul_pow, hS_sq] at hsq_le
  have hsum_eq : (∑ T ∈ mesh.attach,
        (data.μ * cellDiam T.1 ^ 2 + data.kMaxCell T.1) * cellDiam T.1 ^ (2 * p) *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2) =
      ∑ T ∈ mesh.attach,
        cellDiam T.1 ^ (2 * p) * (cellDiam T.1 ^ 2 * data.μ + data.kMaxCell T.1) *
          sobolevSeminorm (simplexOpens T.1) (p + 1) (p + 1) le_rfl (uCells T) ^ 2 :=
    Finset.sum_congr rfl fun T _ ↦ by ring
  rw [hsum_eq] at hsq_le
  exact hsq_le.trans (mul_le_mul_of_nonneg_right (le_max_left C_tot 1)
    (hsum_eq ▸ hsum_nn))

end MainAprioriEnergy

end Papers.arxiv_2611_13588
