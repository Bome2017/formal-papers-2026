module

/- Source paper attribution (adapted work):
Title: Efficient generation of Gaussian random fields on metric graphs via domain decomposition
and mass matrix lumping
Authors: Mihály Kovács, Gyula Molnár, Máté András Száraz
Source: arXiv:2605.02670v1 (2026-05-04), https://arxiv.org/abs/2605.02670v1
Copyright: Copyright (c) 2026 Mihály Kovács, Gyula Molnár, Máté András Száraz
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Analysis.MetricGraph.Schrodinger
public import PaperLib.Analysis.MetricGraph.SchrodingerDomain
public import PaperLib.Analysis.MetricGraph.SchrodingerStability

/-!
# Metric-Graph Neumann--Kirchhoff Laplacian and Matérn Bilinear Form

Formalization of Section 2.1--2.2 and Section 2.4 of `arXiv:2605.02670`:

1. Constant potential $q \equiv \kappa^2$ in $L^2(\Gamma)$ (`maternPotential`).
2. Continuous symmetric coercive Matérn bilinear form $\mathfrak{a}_\kappa$ (`maternForm`),
   shifted form (`shiftedMaternForm`), and weighted quadrature-step form (`weightedMaternForm`)
   on $H^1(\Gamma) = G.\mathrm{FormDomain}\;\emptyset$.
3. Neumann--Kirchhoff vertex flux condition (`maternOperator_kirchhoff`), strong edge differential
   action (`maternOperator_action_ae_eq`), integration by parts, and weak/strong equivalence
   (`maternForm_eq_inner_iff_exists_operatorDomain`).

## Main declarations

- `Papers.arxiv_2605_02670.MetricGraph.maternPotential`
- `Papers.arxiv_2605_02670.MetricGraph.maternForm`,
  `Papers.arxiv_2605_02670.MetricGraph.isCoercive_maternForm`
- `Papers.arxiv_2605_02670.MetricGraph.shiftedMaternForm`,
  `Papers.arxiv_2605_02670.MetricGraph.isCoercive_shiftedMaternForm`
- `Papers.arxiv_2605_02670.MetricGraph.weightedMaternForm`,
  `Papers.arxiv_2605_02670.MetricGraph.isCoercive_weightedMaternForm`
- `Papers.arxiv_2605_02670.MetricGraph.maternOperator_kirchhoff`,
  `Papers.arxiv_2605_02670.MetricGraph.maternForm_eq_inner_iff_exists_operatorDomain`

## Source correspondence

- `main.tex`:
  - Section 2.1 (Section 2, lines 132–138, Metric Graphs and Function Spaces).
  - Section 2.2 (Eq. (1), line 142, Matérn operator $L = \kappa^2 - \Delta$).
  - Section 2.4 (continuous quadrature step operator $c_I^{(l)} I + c_L^{(l)} L$, line 170).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_02670.MetricGraph

open MeasureTheory Set InnerProductSpace _root_.MetricGraph
open scoped InnerProductSpace

/-- Normed additive commutative group structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
@[nolint defsWithUnderscore]
noncomputable local instance instNormedAddCommGroupFormDomain
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    NormedAddCommGroup (G.FormDomain D) :=
  @Submodule.normedAddCommGroup ℝ G.GraphH1 _ _ _ (G.formDomainSubmodule D)

/-- Real inner-product space structure on `G.FormDomain D` inherited from `G.GraphH1`. -/
@[nolint defsWithUnderscore]
noncomputable local instance instInnerProductSpaceFormDomain
    {V BEdge : Type*} [Fintype BEdge] {G : MetricGraph V BEdge Empty} {D : Set V} :
    InnerProductSpace ℝ (G.FormDomain D) :=
  @Submodule.innerProductSpace ℝ G.GraphH1 _ _ _ (G.formDomainSubmodule D)

section MaternFormAndOperator

variable {V BEdge : Type*} [Fintype BEdge]

omit [Fintype BEdge] in
/-- Constant potential $q \equiv \kappa^2$ in `G.GraphL2` for the Matérn operator
$L = \kappa^2 - \Delta$. -/
@[expose, nolint defsWithUnderscore]
def maternPotential (G : MetricGraph V BEdge Empty) (κ : ℝ) : G.GraphL2 :=
  G.constGraphL2 (κ ^ 2)

omit [Fintype BEdge] in
lemma maternPotential_def (G : MetricGraph V BEdge Empty) (κ : ℝ) :
    maternPotential G κ = G.constGraphL2 (κ ^ 2) := rfl

omit [Fintype BEdge] in
lemma maternPotential_ae_eq (G : MetricGraph V BEdge Empty) (κ : ℝ) (e : BEdge) :
    (maternPotential G κ e : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (G.edgeLen e))]
      fun _ ↦ κ ^ 2 :=
  G.constGraphL2_ae_eq (κ ^ 2) e

/-- Continuous symmetric bilinear Matérn form on $H^1(\Gamma) = G.\mathrm{FormDomain}\;\emptyset$:
$\mathfrak{a}_\kappa(u, w) = \langle u', w'\rangle_{L^2(\Gamma)} +
\kappa^2 \langle u, w\rangle_{L^2(\Gamma)}$. -/
@[expose, nolint defsWithUnderscore]
def maternForm [Finite V] (G : MetricGraph V BEdge Empty) (κ : ℝ) :
    G.FormDomain ∅ →L[ℝ] G.FormDomain ∅ →L[ℝ] ℝ :=
  G.schrodingerForm ∅ (fun _ ↦ 0) (maternPotential G κ)

lemma maternForm_def [Finite V] (G : MetricGraph V BEdge Empty) (κ : ℝ) :
    maternForm G κ = G.schrodingerForm ∅ (fun _ ↦ 0) (maternPotential G κ) := rfl

/-- Evaluation formula for `maternForm G κ u w` as gradient pairing plus $\kappa^2$ times the
$L^2(\Gamma)$ pairing. -/
@[simp, grind =]
theorem maternForm_apply [Finite V] (G : MetricGraph V BEdge Empty) (κ : ℝ)
    (u w : G.FormDomain ∅) :
    maternForm G κ u w =
      ⟪FormDomain.toDerivL2 u, FormDomain.toDerivL2 w⟫_ℝ +
        κ ^ 2 * ⟪FormDomain.toL2 u, FormDomain.toL2 w⟫_ℝ := by
  classical
  let _ := Fintype.ofFinite V
  rw [maternForm_def, G.schrodingerForm_apply]
  simp only [zero_mul, Finset.sum_const_zero, add_zero, G.inner_graphL2_eq_sum,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [maternPotential_ae_eq G κ e, FormDomain.toL2_ae_eq_edgeRep u e,
    FormDomain.toL2_ae_eq_edgeRep w e] with x hq hu hw
  rw [hq, hu, hw, mul_assoc]

theorem maternForm_symm [Finite V] (G : MetricGraph V BEdge Empty) (κ : ℝ)
    (u w : G.FormDomain ∅) : maternForm G κ u w = maternForm G κ w u :=
  G.schrodingerForm_symm ∅ (fun _ ↦ 0) (maternPotential G κ) u w

/-- Diagonal identity for the Matérn bilinear form:
`maternForm G κ u u = ‖toDerivL2 u‖^2 + κ^2 * ‖toL2 u‖^2`. -/
theorem maternForm_self [Finite V] (G : MetricGraph V BEdge Empty) (κ : ℝ)
    (u : G.FormDomain ∅) :
    maternForm G κ u u = ‖FormDomain.toDerivL2 u‖ ^ 2 + κ ^ 2 * ‖FormDomain.toL2 u‖ ^ 2 := by
  rw [maternForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Coercivity of `maternForm G κ` for every nonzero $\kappa \ne 0$, with coercivity constant
$\min(1, \kappa^2) > 0$. -/
theorem isCoercive_maternForm [Finite V] (G : MetricGraph V BEdge Empty) {κ : ℝ} (hκ : κ ≠ 0) :
    IsCoercive (maternForm G κ) := by
  have hc : 0 < min 1 (κ ^ 2) := lt_min zero_lt_one (sq_pos_iff.mpr hκ)
  refine ⟨min 1 (κ ^ 2), hc, fun u ↦ ?_⟩
  have hsq : min 1 (κ ^ 2) * ‖u‖ ^ 2 ≤ maternForm G κ u u := by
    rw [maternForm_self, FormDomain.norm_sq_eq_add, mul_add,
      add_comm (‖FormDomain.toDerivL2 u‖ ^ 2)]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (min_le_right 1 (κ ^ 2)) (sq_nonneg _))
      ((mul_le_mul_of_nonneg_right (min_le_left 1 (κ ^ 2)) (sq_nonneg _)).trans_eq (one_mul _))
  simpa only [sq, mul_assoc] using hsq

/-- Shifted Matérn bilinear form $b_{\kappa, s}(u, w) = \mathfrak{a}_\kappa(u, w) +
s \langle u, w\rangle_{L^2(\Gamma)}$ corresponding to $L + s I$. -/
@[expose, nolint defsWithUnderscore]
def shiftedMaternForm [Finite V] (G : MetricGraph V BEdge Empty) (κ s : ℝ) :
    G.FormDomain ∅ →L[ℝ] G.FormDomain ∅ →L[ℝ] ℝ :=
  G.shiftedSchrodingerForm ∅ (fun _ ↦ 0) (maternPotential G κ) s

lemma shiftedMaternForm_def [Finite V] (G : MetricGraph V BEdge Empty) (κ s : ℝ) :
    shiftedMaternForm G κ s =
      G.shiftedSchrodingerForm ∅ (fun _ ↦ 0) (maternPotential G κ) s := rfl

@[simp, grind =]
lemma shiftedMaternForm_apply [Finite V] (G : MetricGraph V BEdge Empty) (κ s : ℝ)
    (u w : G.FormDomain ∅) :
    shiftedMaternForm G κ s u w =
      maternForm G κ u w + s * ⟪FormDomain.toL2 u, FormDomain.toL2 w⟫_ℝ :=
  G.shiftedSchrodingerForm_apply ∅ (fun _ ↦ 0) (maternPotential G κ) s u w

theorem shiftedMaternForm_symm [Finite V] (G : MetricGraph V BEdge Empty) (κ s : ℝ)
    (u w : G.FormDomain ∅) : shiftedMaternForm G κ s u w = shiftedMaternForm G κ s w u :=
  G.shiftedSchrodingerForm_symm ∅ (fun _ ↦ 0) (maternPotential G κ) s u w

theorem isCoercive_shiftedMaternForm [Finite V] (G : MetricGraph V BEdge Empty) {κ s : ℝ}
    (hκ : κ ≠ 0) (hs : 0 ≤ s) : IsCoercive (shiftedMaternForm G κ s) := by
  have hc : 0 < min 1 (κ ^ 2) := lt_min zero_lt_one (sq_pos_iff.mpr hκ)
  refine ⟨min 1 (κ ^ 2), hc, fun u ↦ ?_⟩
  have hsq : min 1 (κ ^ 2) * ‖u‖ ^ 2 ≤ shiftedMaternForm G κ s u u := by
    rw [shiftedMaternForm_apply, maternForm_self, real_inner_self_eq_norm_sq,
      FormDomain.norm_sq_eq_add, mul_add]
    have hL2 : min 1 (κ ^ 2) * ‖FormDomain.toL2 u‖ ^ 2 ≤
        κ ^ 2 * ‖FormDomain.toL2 u‖ ^ 2 + s * ‖FormDomain.toL2 u‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right (min_le_right 1 (κ ^ 2))
        (sq_nonneg ‖FormDomain.toL2 u‖)
      have h2 : 0 ≤ s * ‖FormDomain.toL2 u‖ ^ 2 := mul_nonneg hs (sq_nonneg _)
      linarith
    have hD2 : min 1 (κ ^ 2) * ‖FormDomain.toDerivL2 u‖ ^ 2 ≤ ‖FormDomain.toDerivL2 u‖ ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left 1 (κ ^ 2))
        (sq_nonneg ‖FormDomain.toDerivL2 u‖)
    linarith
  simpa only [sq, mul_assoc] using hsq

/-- Weighted Matérn quadrature-step bilinear form
$(c_I, c_L) \mapsto c_I \langle u, w\rangle_{L^2} + c_L \mathfrak{a}_\kappa(u, w)$
representing the continuous operator $c_I I + c_L L$ in Section 2.4 of arXiv:2605.02670. -/
@[expose, nolint defsWithUnderscore]
def weightedMaternForm [Finite V] (G : MetricGraph V BEdge Empty) (κ cI cL : ℝ) :
    G.FormDomain ∅ →L[ℝ] G.FormDomain ∅ →L[ℝ] ℝ :=
  cI • ((innerSL ℝ (E := G.GraphL2)).bilinearComp
      (FormDomain.toL2 (G := G) (D := ∅)) (FormDomain.toL2 (G := G) (D := ∅)) :
      G.FormDomain ∅ →L[ℝ] G.FormDomain ∅ →L[ℝ] ℝ) +
    cL • maternForm G κ

lemma weightedMaternForm_def [Finite V] (G : MetricGraph V BEdge Empty) (κ cI cL : ℝ) :
    weightedMaternForm G κ cI cL =
      cI • ((innerSL ℝ (E := G.GraphL2)).bilinearComp
          (FormDomain.toL2 (G := G) (D := ∅)) (FormDomain.toL2 (G := G) (D := ∅)) :
          G.FormDomain ∅ →L[ℝ] G.FormDomain ∅ →L[ℝ] ℝ) +
        cL • maternForm G κ := rfl

@[simp, grind =]
theorem weightedMaternForm_apply [Finite V] (G : MetricGraph V BEdge Empty) (κ cI cL : ℝ)
    (u w : G.FormDomain ∅) :
    weightedMaternForm G κ cI cL u w =
      cI * ⟪FormDomain.toL2 u, FormDomain.toL2 w⟫_ℝ + cL * maternForm G κ u w := by
  rw [weightedMaternForm_def]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply]

theorem weightedMaternForm_symm [Finite V] (G : MetricGraph V BEdge Empty) (κ cI cL : ℝ)
    (u w : G.FormDomain ∅) :
    weightedMaternForm G κ cI cL u w = weightedMaternForm G κ cI cL w u := by
  rw [weightedMaternForm_apply, weightedMaternForm_apply, real_inner_comm, maternForm_symm G]

/-- Relation between `weightedMaternForm` and `shiftedMaternForm`:
$c_I \langle u, w\rangle + c_L \mathfrak{a}_\kappa(u, w) =
c_L b_{\kappa, c_I / c_L}(u, w)$ for $c_L \ne 0$. -/
theorem weightedMaternForm_eq_smul_shiftedMaternForm [Finite V]
    (G : MetricGraph V BEdge Empty) (κ cI : ℝ) {cL : ℝ} (hcL : cL ≠ 0) :
    weightedMaternForm G κ cI cL = cL • shiftedMaternForm G κ (cI / cL) := by
  ext u w
  rw [weightedMaternForm_apply, smul_apply, smul_apply, smul_eq_mul, shiftedMaternForm_apply]
  field_simp [hcL]
  ring

/-- Coercivity of `weightedMaternForm G κ cI cL` whenever $c_I > 0$ and $c_L > 0$. -/
theorem isCoercive_weightedMaternForm [Finite V] (G : MetricGraph V BEdge Empty) (κ : ℝ)
    {cI cL : ℝ} (hcI : 0 < cI) (hcL : 0 < cL) :
    IsCoercive (weightedMaternForm G κ cI cL) := by
  refine ⟨min cI cL, lt_min hcI hcL, fun u ↦ ?_⟩
  have hsq : min cI cL * ‖u‖ ^ 2 ≤ weightedMaternForm G κ cI cL u u := by
    rw [weightedMaternForm_apply, real_inner_self_eq_norm_sq, maternForm_self,
      FormDomain.norm_sq_eq_add, mul_add]
    have h1 : min cI cL * ‖FormDomain.toL2 u‖ ^ 2 ≤ cI * ‖FormDomain.toL2 u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left cI cL) (sq_nonneg _)
    have h2 : min cI cL * ‖FormDomain.toDerivL2 u‖ ^ 2 ≤ cL * ‖FormDomain.toDerivL2 u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right cI cL) (sq_nonneg _)
    have h3 : 0 ≤ cL * (κ ^ 2 * ‖FormDomain.toL2 u‖ ^ 2) := by positivity
    linarith
  simpa only [sq, mul_assoc] using hsq

/-- **Neumann--Kirchhoff vertex flux condition**:
every $U \in G.\mathrm{OperatorDomain}\;\emptyset\;0$ satisfies
$\sum_{h \in \mathcal{H}(v)} \partial_h U = 0$ at every vertex $v \in V$. -/
theorem maternOperator_kirchhoff (G : MetricGraph V BEdge Empty)
    (U : G.OperatorDomain ∅ (fun _ ↦ 0)) (v : V) [Fintype (G.IncidHalfEdge v)] :
    ∑ h : G.IncidHalfEdge v, G.halfEdgeNormalDerivL h U.1 = 0 := by
  have h := OperatorDomain.sum_halfEdgeNormalDerivL_eq U (v := v) (Set.notMem_empty v)
  simpa only [zero_mul] using h

/-- Almost-everywhere strong Matérn differential action on each edge $e$:
$(\kappa^2 - \Delta) U_e = -U_e'' + \kappa^2 U_e$. -/
theorem maternOperator_action_ae_eq (G : MetricGraph V BEdge Empty) (κ : ℝ)
    (U : G.OperatorDomain ∅ (fun _ ↦ 0)) (e : BEdge) :
    (OperatorDomain.schrodingerAction (maternPotential G κ) U e : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo 0 (G.edgeLen e))]
      fun x ↦ -edgeH2SecondDeriv U.1 e x + κ ^ 2 * edgeH2Val U.1 e x := by
  filter_upwards [OperatorDomain.schrodingerAction_ae_eq (maternPotential G κ) U e,
    maternPotential_ae_eq G κ e] with x h1 h2
  rw [h1, h2]

/-- Integration by parts for the Matérn operator on $G.\mathrm{OperatorDomain}\;\emptyset\;0$. -/
theorem maternForm_eq_inner_schrodingerAction [Finite V] (G : MetricGraph V BEdge Empty) (κ : ℝ)
    (U : G.OperatorDomain ∅ (fun _ ↦ 0)) (w : G.FormDomain ∅) :
    maternForm G κ (OperatorDomain.toFormDomain U) w =
      ⟪OperatorDomain.schrodingerAction (maternPotential G κ) U, FormDomain.toL2 w⟫_ℝ :=
  OperatorDomain.schrodingerForm_eq_inner (maternPotential G κ) U w

/-- Equivalence between the weak Matérn equation $\mathfrak{a}_\kappa(u, w) = \langle f, w\rangle$
and the strong $H^2(\Gamma)$ Neumann--Kirchhoff operator equation $(\kappa^2 - \Delta) U = f$. -/
theorem maternForm_eq_inner_iff_exists_operatorDomain [Finite V] (G : MetricGraph V BEdge Empty)
    (κ : ℝ) (f : G.GraphL2) (u : G.FormDomain ∅) :
    (∀ w : G.FormDomain ∅, maternForm G κ u w = ⟪f, FormDomain.toL2 w⟫_ℝ) ↔
      ∃ U : G.OperatorDomain ∅ (fun _ ↦ 0),
        OperatorDomain.toFormDomain U = u ∧
          OperatorDomain.schrodingerAction (maternPotential G κ) U = f :=
  G.schrodingerForm_eq_inner_iff_exists_operatorDomain ∅ (fun _ ↦ 0) (maternPotential G κ) f u

end MaternFormAndOperator

end Papers.arxiv_2605_02670.MetricGraph

end
