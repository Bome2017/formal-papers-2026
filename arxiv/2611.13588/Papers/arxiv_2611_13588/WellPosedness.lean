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

public import Papers.arxiv_2611_13588.PredictionWellPosedness

/-!
# Admissible Sets, Correction Well-Posedness, and Variational Inequalities

This module re-exports `PredictionWellPosedness` (Sections 2.4.1–2.4.3: discrete/continuous trace
and inverse inequalities, coercivity/boundedness, and prediction well-posedness) and formalizes
the correction-step well-posedness, variational inequalities, KKT multipliers, and metric lifting
in Section 2.4 under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient Matrix RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d
/-! ### 4. Admissible Sets and Well-Posedness of Correction Steps -/

section CorrectionWellPosedness

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}

omit [NeZero d] in
private lemma totalMass_apply {p : ℕ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (v : BrokenDGSpace hmesh p) :
    totalMass hmesh p v =
      ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, (v.cellPoly T : Euc[d] → ℝ) x := rfl

omit [NeZero d] in
private lemma mem_admissibleBoundSet_iff {p : ℕ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (a b : ℝ) (v : BrokenDGSpace hmesh p) :
    v ∈ admissibleBoundSet hmesh p a b ↔
      ∀ i : BrokenDGSpace.BrokenDGDoF mesh p, BrokenDGSpace.dofEval v i ∈ Set.Icc a b := Iff.rfl

omit [NeZero d] in
private lemma mem_admissibleBoundMassSet_iff {p : ℕ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (a b m : ℝ) (v : BrokenDGSpace hmesh p) :
    v ∈ admissibleBoundMassSet hmesh p a b m ↔
      v ∈ admissibleBoundSet hmesh p a b ∧ totalMass hmesh p v = m := Iff.rfl

/-- Constant function `c` embedded in `BrokenDGSpace hmesh p`. -/
def constDG (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (c : ℝ) : BrokenDGSpace hmesh p where
  cellPoly _ := ⟨fun _ ↦ c, by
    refine (Module.mem_polyFunSubmodule_iff_of_linearEquiv
      ((Module.finBasis ℝ Euc[d]).equivFun)).mpr ⟨MvPolynomial.C c, ?_, fun _ ↦ by simp⟩
    rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_C]; exact Nat.zero_le p⟩

omit [NeZero d] in
@[simp, grind =]
theorem constDG_cellPoly (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (c : ℝ)
    (T : {S // S ∈ mesh}) (x : Euc[d]) :
    ((constDG hmesh p c).cellPoly T : Euc[d] → ℝ) x = c := rfl

omit [NeZero d] in
@[simp, grind =]
theorem dofEval_constDG (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (c : ℝ)
    (i : BrokenDGSpace.BrokenDGDoF mesh p) : BrokenDGSpace.dofEval (constDG hmesh p c) i = c := rfl

/-- Total mass `totalMass` packaged as a linear functional on `BrokenDGSpace hmesh p`. -/
def totalMassLM (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) :
    BrokenDGSpace hmesh p →ₗ[ℝ] ℝ where
  toFun v := totalMass hmesh p v
  map_add' u v := by
    rw [totalMass_apply, totalMass_apply, totalMass_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← integral_add (integrableOn_closedInterior_continuous (T := T.1) (dg_poly_cont u T))
      (integrableOn_closedInterior_continuous (T := T.1) (dg_poly_cont v T))]; congr 1
  map_smul' r v := by
    rw [totalMass_apply, totalMass_apply]; simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_; rw [← integral_const_mul]; congr 1

omit [NeZero d] in
@[simp, grind =]
theorem totalMassLM_apply (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    (v : BrokenDGSpace hmesh p) : totalMassLM hmesh p v = totalMass hmesh p v := rfl

theorem inner_constDG (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (c : ℝ)
    (v : BrokenDGSpace hmesh p) : ⟪constDG hmesh p c, v⟫ = c * totalMass hmesh p v := by
  rw [BrokenDGSpace.inner_def, totalMass_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_; rw [← integral_const_mul]; rfl

theorem volume_real_domain_eq_sum (hmesh : IsConformingMesh Ω mesh σ Q) :
    volume.real Ω = ∑ T ∈ mesh.attach, volume.real T.1.closedInterior := by
  have hint : IntegrableOn (fun _ : Euc[d] ↦ (1 : ℝ)) Ω volume := integrableOn_const (ne_of_lt
    (by rw [measure_congr hmesh.ae_eq_closure]; exact hmesh.isCompact_closure.measure_lt_top))
  have h1 := hmesh.setIntegral_eq_sum_closedInterior hint
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [h1, Finset.sum_attach mesh fun T ↦ volume.real T.closedInterior]

theorem volume_real_domain_pos (hmesh : IsConformingMesh Ω mesh σ Q) : 0 < volume.real Ω := by
  obtain ⟨T, hT⟩ := hmesh.nonempty; rw [volume_real_domain_eq_sum hmesh]
  exact Finset.sum_pos' (fun S _ ↦ measureReal_nonneg)
    ⟨⟨T, hT⟩, Finset.mem_attach _ _, volume_closedInterior_pos T⟩

theorem totalMass_constDG (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (c : ℝ) :
    totalMass hmesh p (constDG hmesh p c) = c * volume.real Ω := by
  rw [totalMass_apply, volume_real_domain_eq_sum hmesh, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ ↦ by
    simp only [constDG_cellPoly, setIntegral_const, smul_eq_mul, mul_comm]

omit [NeZero d] in
theorem convex_admissibleBoundSet (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (a b : ℝ) :
    Convex ℝ (admissibleBoundSet hmesh p a b) := by
  have hpre : admissibleBoundSet hmesh p a b =
      (BrokenDGSpace.dofCoordsEquiv hmesh p) ⁻¹' Set.pi Set.univ (fun _ ↦ Set.Icc a b) := by
    ext v; simp only [mem_admissibleBoundSet_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, BrokenDGSpace.dofCoordsEquiv_apply]
  rw [hpre]; exact (convex_pi fun _ _ ↦ convex_Icc a b).linear_preimage
    (BrokenDGSpace.dofCoordsEquiv hmesh p).toLinearMap

theorem isCompact_admissibleBoundSet (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (a b : ℝ) :
    IsCompact (admissibleBoundSet hmesh p a b) := by
  let e := (BrokenDGSpace.dofCoordsEquiv hmesh p).toContinuousLinearEquiv
  rw [show admissibleBoundSet hmesh p a b = e.symm '' Set.pi Set.univ (fun _ ↦ Set.Icc a b) from by
    ext v; simp only [mem_admissibleBoundSet_iff, Set.mem_image, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    refine ⟨fun hv ↦ ⟨BrokenDGSpace.dofCoordsEquiv hmesh p v, hv,
      (BrokenDGSpace.dofCoordsEquiv hmesh p).symm_apply_apply v⟩, fun ⟨c, hc, hce⟩ i ↦ ?_⟩
    rw [← hce]; change BrokenDGSpace.dofCoordsEquiv hmesh p
      ((BrokenDGSpace.dofCoordsEquiv hmesh p).symm c) i ∈ _
    rw [(BrokenDGSpace.dofCoordsEquiv hmesh p).apply_symm_apply]; exact hc i]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.symm.continuous

theorem isClosed_admissibleBoundSet (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (a b : ℝ) :
    IsClosed (admissibleBoundSet hmesh p a b) := (isCompact_admissibleBoundSet hmesh p a b).isClosed

theorem isBounded_admissibleBoundSet (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (a b : ℝ) :
    IsBounded (admissibleBoundSet hmesh p a b) :=
  (isCompact_admissibleBoundSet hmesh p a b).isBounded

omit [NeZero d] in
theorem nonempty_admissibleBoundSet (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) {a b : ℝ}
    (hab : a ≤ b) : (admissibleBoundSet hmesh p a b).Nonempty :=
  ⟨constDG hmesh p a, fun _ ↦ ⟨le_rfl, hab⟩⟩

omit [NeZero d] in
theorem convex_admissibleBoundMassSet (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ) (a b m : ℝ) :
    Convex ℝ (admissibleBoundMassSet hmesh p a b m) := by
  rw [show admissibleBoundMassSet hmesh p a b m =
    admissibleBoundSet hmesh p a b ∩ (totalMassLM hmesh p) ⁻¹' {m} from by
    ext v; simp [mem_admissibleBoundMassSet_iff]]
  exact (convex_admissibleBoundSet hmesh p a b).inter
    ((convex_singleton m).linear_preimage (totalMassLM hmesh p))

theorem isClosed_admissibleBoundMassSet (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    (a b m : ℝ) : IsClosed (admissibleBoundMassSet hmesh p a b m) := by
  rw [show admissibleBoundMassSet hmesh p a b m =
    admissibleBoundSet hmesh p a b ∩ (totalMassLM hmesh p) ⁻¹' {m} from by
    ext v; simp [mem_admissibleBoundMassSet_iff]]
  exact (isClosed_admissibleBoundSet hmesh p a b).inter
    (isClosed_singleton.preimage (totalMassLM hmesh p).continuous_of_finiteDimensional)

theorem isCompact_admissibleBoundMassSet (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    (a b m : ℝ) : IsCompact (admissibleBoundMassSet hmesh p a b m) :=
  (isCompact_admissibleBoundSet hmesh p a b).of_isClosed_subset
    (isClosed_admissibleBoundMassSet hmesh p a b m) fun _ h ↦ h.1

theorem isBounded_admissibleBoundMassSet (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    (a b m : ℝ) : IsBounded (admissibleBoundMassSet hmesh p a b m) :=
  (isCompact_admissibleBoundMassSet hmesh p a b m).isBounded

theorem nonempty_admissibleBoundMassSet (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    {a b m : ℝ} (hm : m / volume.real Ω ∈ Set.Icc a b) :
    (admissibleBoundMassSet hmesh p a b m).Nonempty :=
  ⟨constDG hmesh p (m / volume.real Ω), fun _ ↦ hm,
    by rw [totalMass_constDG, div_mul_cancel₀ _ (volume_real_domain_pos hmesh).ne']⟩

omit [NeZero d] in
private lemma existsUnique_strictlyConvex_quad_min
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB_pos : ∀ z, z ≠ 0 → 0 < B z z)
    {X : Set E} (hne : X.Nonempty) (hcpt : IsCompact X) (hconv : Convex ℝ X) (ubar : E) :
    ∃! u : E, u ∈ X ∧ ∀ v ∈ X, B (u - ubar) (u - ubar) ≤ B (v - ubar) (v - ubar) := by
  let f : E → ℝ := fun v ↦ B (v - ubar) (v - ubar)
  have hf_cont : Continuous f := by
    let B_clm : E →L[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ (B x).toContinuousLinearMap
        map_add' := fun x y ↦ by ext z; simp
        map_smul' := fun r x ↦ by ext z; simp }
    exact (B_clm.continuous.clm_apply continuous_id).comp (continuous_id.sub continuous_const)
  obtain ⟨u, huX, hu_min⟩ := hcpt.exists_isMinOn hne hf_cont.continuousOn
  refine ⟨u, ⟨huX, fun v hv ↦ hu_min hv⟩, fun u' ⟨hu'X, hu'_min⟩ ↦ ?_⟩; by_contra hne_u
  have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u' ∈ X :=
    hconv huX hu'X (by norm_num) (by norm_num) (by norm_num)
  have hid : f ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u') =
      (1 / 2 : ℝ) * f u + (1 / 2 : ℝ) * f u' - (1 / 4 : ℝ) * B (u - u') (u - u') := by
    change B (((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u') - ubar)
      (((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u') - ubar) = _
    rw [show ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u') - ubar =
      (1 / 2 : ℝ) • (u - ubar) + (1 / 2 : ℝ) • (u' - ubar) by module,
      ← show (u - ubar) - (u' - ubar) = u - u' by abel]
    simp only [f, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul]; ring
  have hle := hu_min hmid; change f u ≤ f ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u') at hle
  rw [hid] at hle; have hfu : f u ≤ f u' := hu_min hu'X; have hfu' : f u' ≤ f u := hu'_min u huX
  linarith [hB_pos (u - u') (sub_ne_zero.mpr (Ne.symm hne_u))]

/-- Well-posedness of the dG energy correction step (`\eqref{eq_scheme_step2}`) from any positive
coercivity constant. -/
theorem existsUnique_dgEnergyCorrectionSol_of_coercive
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) {γ₀ c_coer : ℝ} (hc : 0 < c_coer)
    (p : ℕ)
    (hcoer : ∀ v : BrokenDGSpace hmesh p,
      c_coer * dgEnergyNormSq data hmesh Γ_D (brokenDGToBrokenH1 hmesh p v) ≤
        dgBilinear data hmesh hpart γ₀ p v v)
    {X_h : Set (BrokenDGSpace hmesh p)} (hne : X_h.Nonempty) (hcpt : IsCompact X_h)
    (hconv : Convex ℝ X_h) (ubar : BrokenDGSpace hmesh p) :
    ∃! u_h : BrokenDGSpace hmesh p,
      IsDGEnergyCorrectionSol data hmesh hpart γ₀ p X_h ubar u_h :=
  existsUnique_strictlyConvex_quad_min (dgBilinear data hmesh hpart γ₀ p)
    (fun z hz ↦ lt_of_lt_of_le
      (mul_pos hc (dgEnergyNormSq_pos_of_ne_zero data hmesh hpart hz)) (hcoer z))
    hne hcpt hconv ubar

private def innerBilinLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun u := (innerSL ℝ u).toLinearMap
  map_add' u v := by ext w; simp
  map_smul' r u := by ext w; simp

/-- Well-posedness of the `L^2` correction step (`\eqref{eq_scheme_step2_L2}`) on any nonempty,
compact, convex subset `X_h ⊆ V_h^p`. -/
theorem existsUnique_l2CorrectionSol (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    {X_h : Set (BrokenDGSpace hmesh p)} (hne : X_h.Nonempty) (hcpt : IsCompact X_h)
    (hconv : Convex ℝ X_h) (ubar : BrokenDGSpace hmesh p) :
    ∃! u_l2 : BrokenDGSpace hmesh p, IsL2CorrectionSol hmesh p X_h ubar u_l2 := by
  let B := innerBilinLM (BrokenDGSpace hmesh p)
  have heq : ∀ z : BrokenDGSpace hmesh p, B z z = ‖z‖ ^ 2 := fun z ↦ real_inner_self_eq_norm_sq z
  simp_rw [show ∀ u_l2 : BrokenDGSpace hmesh p, IsL2CorrectionSol hmesh p X_h ubar u_l2 ↔
    u_l2 ∈ X_h ∧ ∀ v ∈ X_h, B (u_l2 - ubar) (u_l2 - ubar) ≤ B (v - ubar) (v - ubar) from
    fun u_l2 ↦ by simp only [heq]; rfl]
  exact existsUnique_strictlyConvex_quad_min B
    (fun z hz ↦ by rw [heq z]; exact sq_pos_of_pos (norm_pos_iff.mpr hz)) hne hcpt hconv ubar

end CorrectionWellPosedness

section CorrectionExplicitD

/-- Well-posedness of the dG energy correction step (`\eqref{eq_scheme_step2}`) on any nonempty,
compact, convex subset `X_h ⊆ V_h^p` for `γ₀ ≥ γ_min`. -/
theorem existsUnique_dgEnergyCorrectionSol (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (σ : ℝ) :
    ∃ γ_min > (0 : ℝ), ∀ γ₀ ≥ γ_min,
      ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
        {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
        (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
        (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) {X_h : Set (BrokenDGSpace hmesh p)},
        X_h.Nonempty → IsCompact X_h → Convex ℝ X_h → ∀ ubar : BrokenDGSpace hmesh p,
        ∃! u_h : BrokenDGSpace hmesh p,
          IsDGEnergyCorrectionSol data hmesh hpart γ₀ p X_h ubar u_h := by
  obtain ⟨γ_min, hγ_pos, c_coer, hc_pos, hcb⟩ := exists_dgBilinear_coercive_bounded d p hd σ
  refine ⟨γ_min, hγ_pos, fun γ₀ hγ₀ {Ω mesh Q Γ_D Γ_N} hmesh hpart data {X_h}
      hne hcpt hconv ubar ↦ ?_⟩
  obtain ⟨_, _, hcoer⟩ := hcb γ₀ hγ₀
  exact existsUnique_dgEnergyCorrectionSol_of_coercive data hmesh hpart hc_pos p
    (hcoer hmesh hpart data).1 hne hcpt hconv ubar

end CorrectionExplicitD

/-! ### 5. Variational Inequality, KKT Multipliers, and Metric Lifting -/

section VariationalInequalityAndKKT

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
  {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))} {p : ℕ}

omit [NeZero d] in
private lemma quad_min_iff_vi {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB_symm : ∀ u v, B u v = B v u)
    (hB_psd : ∀ z, 0 ≤ B z z) {X : Set E} (hconv : Convex ℝ X) (ubar u : E) :
    (u ∈ X ∧ ∀ v ∈ X, B (u - ubar) (u - ubar) ≤ B (v - ubar) (v - ubar)) ↔
      u ∈ X ∧ ∀ v ∈ X, 0 ≤ B (u - ubar) (v - u) := by
  refine ⟨fun ⟨huX, hmin⟩ ↦ ⟨huX, fun v hvX ↦ ?_⟩, fun ⟨huX, hvi⟩ ↦ ⟨huX, fun v hvX ↦ ?_⟩⟩
  · by_contra hneg; push Not at hneg
    set a := B (u - ubar) (v - u); set b := B (v - u) (v - u); have hb_nn := hB_psd (v - u)
    have hexist : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 2 * a + t * b < 0 := by
      by_cases hb0 : b = 0
      · exact ⟨1, zero_lt_one, le_rfl, by rw [hb0, mul_zero, add_zero]; linarith⟩
      · have hb_pos := lt_of_le_of_ne hb_nn (Ne.symm hb0)
        refine ⟨min 1 (-a / b), lt_min zero_lt_one (div_pos (neg_pos.mpr hneg) hb_pos),
          min_le_left _ _, ?_⟩
        linarith [(mul_le_mul_of_nonneg_right (min_le_right 1 (-a / b)) hb_pos.le).trans_eq
          (div_mul_cancel₀ _ hb_pos.ne')]
    obtain ⟨t, ht0, ht1, htneg⟩ := hexist
    have hle := hmin _ (hconv huX hvX (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t))
    rw [show ((1 - t) • u + t • v) - ubar = (u - ubar) + t • (v - u) by module] at hle
    have hexp : B ((u - ubar) + t • (v - u)) ((u - ubar) + t • (v - u)) =
        B (u - ubar) (u - ubar) + t * (2 * a + t * b) := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hB_symm (v - u) (u - ubar), a, b]; ring
    rw [hexp] at hle; nlinarith
  · have hexp : B ((u - ubar) + (v - u)) ((u - ubar) + (v - u)) =
        B (u - ubar) (u - ubar) + 2 * B (u - ubar) (v - u) + B (v - u) (v - u) := by
      simp only [map_add, LinearMap.add_apply, hB_symm (v - u) (u - ubar)]; ring
    rw [show v - ubar = (u - ubar) + (v - u) by abel, hexp]
    linarith [hvi v hvX, hB_psd (v - u)]

/-- Variational inequality equivalence (`\eqref{eq_VI}`) for the dG energy correction step. -/
theorem isDGEnergyCorrectionSol_iff_vi (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {γ₀ : ℝ} (hpsd : ∀ z : BrokenDGSpace hmesh p, 0 ≤ dgBilinear data hmesh hpart γ₀ p z z)
    {X_h : Set (BrokenDGSpace hmesh p)} (hconv : Convex ℝ X_h)
    {ubar u_h : BrokenDGSpace hmesh p}
    (hpred : IsPredictionSol data hmesh hpart γ₀ p ubar) :
    IsDGEnergyCorrectionSol data hmesh hpart γ₀ p X_h ubar u_h ↔
      u_h ∈ X_h ∧ ∀ v ∈ X_h,
        dgLinearForm data hmesh hpart γ₀ p (v - u_h) ≤
          dgBilinear data hmesh hpart γ₀ p u_h (v - u_h) := by
  refine (quad_min_iff_vi (dgBilinear data hmesh hpart γ₀ p) (dgBilinear_symm data hmesh hpart γ₀ p)
    hpsd hconv ubar u_h).trans (and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_)
  rw [LinearMap.map_sub (dgBilinear data hmesh hpart γ₀ p) u_h ubar, LinearMap.sub_apply,
    hpred (v - u_h), sub_nonneg]

/-- Variational inequality equivalence for the `L^2` correction step. -/
theorem isL2CorrectionSol_iff_vi (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    {X_h : Set (BrokenDGSpace hmesh p)} (hconv : Convex ℝ X_h)
    (ubar u_l2 : BrokenDGSpace hmesh p) :
    IsL2CorrectionSol hmesh p X_h ubar u_l2 ↔
      u_l2 ∈ X_h ∧ ∀ v ∈ X_h, 0 ≤ ⟪u_l2 - ubar, v - u_l2⟫ := by
  let B := innerBilinLM (BrokenDGSpace hmesh p)
  have heq : ∀ z : BrokenDGSpace hmesh p, B z z = ‖z‖ ^ 2 := fun z ↦ real_inner_self_eq_norm_sq z
  rw [show IsL2CorrectionSol hmesh p X_h ubar u_l2 ↔
    u_l2 ∈ X_h ∧ ∀ v ∈ X_h, B (u_l2 - ubar) (u_l2 - ubar) ≤ B (v - ubar) (v - ubar) by
    simp only [heq]; rfl]
  exact quad_min_iff_vi B (fun u v ↦ real_inner_comm v u)
    (fun z ↦ by rw [heq z]; exact sq_nonneg _) hconv ubar u_l2

omit [NeZero d] in
private lemma dofEval_add (hmesh : IsConformingMesh Ω mesh σ Q) (u v : BrokenDGSpace hmesh p)
    (i : BrokenDGSpace.BrokenDGDoF mesh p) :
    BrokenDGSpace.dofEval (u + v) i = BrokenDGSpace.dofEval u i + BrokenDGSpace.dofEval v i := by
  rw [← BrokenDGSpace.dofCoordsEquiv_apply, map_add, Pi.add_apply,
    BrokenDGSpace.dofCoordsEquiv_apply, BrokenDGSpace.dofCoordsEquiv_apply]

omit [NeZero d] in
private lemma dofEval_smul (hmesh : IsConformingMesh Ω mesh σ Q) (r : ℝ)
    (u : BrokenDGSpace hmesh p) (i : BrokenDGSpace.BrokenDGDoF mesh p) :
    BrokenDGSpace.dofEval (r • u) i = r * BrokenDGSpace.dofEval u i := by
  rw [← BrokenDGSpace.dofCoordsEquiv_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    BrokenDGSpace.dofCoordsEquiv_apply]

private def rieszRepOfCoords (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    (μ : BrokenDGSpace.BrokenDGDoF mesh p → ℝ) : BrokenDGSpace hmesh p :=
  (InnerProductSpace.toDual ℝ (BrokenDGSpace hmesh p)).symm
    ({ toFun := fun v ↦ ∑ i : BrokenDGSpace.BrokenDGDoF mesh p, μ i * BrokenDGSpace.dofEval v i
       map_add' := fun u v ↦ by
         simp only [← Finset.sum_add_distrib]
         exact Finset.sum_congr rfl fun i _ ↦ by rw [dofEval_add, mul_add]
       map_smul' := fun r v ↦ by
         simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
         exact Finset.sum_congr rfl fun i _ ↦ by rw [dofEval_smul]; ring } :
      BrokenDGSpace hmesh p →ₗ[ℝ] ℝ).toContinuousLinearMap

private lemma inner_rieszRepOfCoords (hmesh : IsConformingMesh Ω mesh σ Q) (p : ℕ)
    (μ : BrokenDGSpace.BrokenDGDoF mesh p → ℝ) (v : BrokenDGSpace hmesh p) :
    ⟪rieszRepOfCoords hmesh p μ, v⟫ =
      ∑ i : BrokenDGSpace.BrokenDGDoF mesh p, μ i * BrokenDGSpace.dofEval v i := by
  dsimp only [rieszRepOfCoords]
  rw [InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap']; rfl

private lemma dgResidual_eq_sum_dofEval (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) (u_h v : BrokenDGSpace hmesh p) :
    dgBilinear data hmesh hpart γ₀ p u_h v - dgLinearForm data hmesh hpart γ₀ p v =
      ∑ i : BrokenDGSpace.BrokenDGDoF mesh p,
        (dgBilinear data hmesh hpart γ₀ p u_h (BrokenDGSpace.nodalBasis hmesh p i) -
          dgLinearForm data hmesh hpart γ₀ p (BrokenDGSpace.nodalBasis hmesh p i)) *
          BrokenDGSpace.dofEval v i := by
  conv_lhs => rw [← BrokenDGSpace.sum_dofEval_smul_nodalBasis v]
  simp only [map_sum, map_smul, smul_eq_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [NeZero d] in
private lemma mem_admissibleBoundSet_add_smul {hmesh : IsConformingMesh Ω mesh σ Q} {a b : ℝ}
    {u : BrokenDGSpace hmesh p} (hu : u ∈ admissibleBoundSet hmesh p a b)
    {i : BrokenDGSpace.BrokenDGDoF mesh p} {c : ℝ}
    (hc : BrokenDGSpace.dofEval u i + c ∈ Set.Icc a b) :
    u + c • BrokenDGSpace.nodalBasis hmesh p i ∈ admissibleBoundSet hmesh p a b := fun j ↦ by
  rw [dofEval_add, dofEval_smul]; by_cases hij : j = i
  · subst hij; rw [BrokenDGSpace.nodalBasis_kronecker_eq, mul_one]; exact hc
  · rw [BrokenDGSpace.nodalBasis_kronecker_ne hmesh p hij, mul_zero, add_zero]; exact hu j

omit [NeZero d] in
private lemma kkt_multipliers_of_bounds {hmesh : IsConformingMesh Ω mesh σ Q} {a b : ℝ}
    {u_h : BrokenDGSpace hmesh p} (hu : u_h ∈ admissibleBoundSet hmesh p a b)
    (r : BrokenDGSpace.BrokenDGDoF mesh p → ℝ)
    (hr_hi : ∀ i, BrokenDGSpace.dofEval u_h i < b → 0 ≤ r i)
    (hr_lo : ∀ i, a < BrokenDGSpace.dofEval u_h i → r i ≤ 0) :
    let μ_a : BrokenDGSpace.BrokenDGDoF mesh p → ℝ := fun i ↦ max (r i) 0
    let μ_b : BrokenDGSpace.BrokenDGDoF mesh p → ℝ := fun i ↦ max (-r i) 0
    (∀ i, 0 ≤ μ_a i ∧ 0 ≤ μ_b i) ∧ (∀ i, μ_a i * (a - BrokenDGSpace.dofEval u_h i) = 0) ∧
    (∀ i, μ_b i * (BrokenDGSpace.dofEval u_h i - b) = 0) ∧ (∀ i, μ_a i - μ_b i = r i) := by
  refine ⟨fun i ↦ ⟨le_max_right _ _, le_max_right _ _⟩, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rcases lt_or_eq_of_le (hu i).1 with hlt | heq
    · dsimp only; rw [max_eq_right (hr_lo i hlt), zero_mul]
    · rw [heq, sub_self, mul_zero]
  · rcases lt_or_eq_of_le (hu i).2 with hlt | heq
    · dsimp only; rw [max_eq_right (neg_nonpos.mpr (hr_hi i hlt)), zero_mul]
    · rw [heq, sub_self, mul_zero]
  · rcases le_total (r i) 0 with h | h <;> dsimp only
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring

/-- KKT Lagrange multiplier representation (`\eqref{eq_LM}` and `\eqref{eq_sigma_h}`) for the
bound-preserving correction set `X_h^{a,b}`. -/
theorem exists_kkt_admissibleBoundSet (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {γ₀ : ℝ} (hpsd : ∀ z : BrokenDGSpace hmesh p, 0 ≤ dgBilinear data hmesh hpart γ₀ p z z)
    {a b : ℝ} {ubar u_h : BrokenDGSpace hmesh p}
    (hpred : IsPredictionSol data hmesh hpart γ₀ p ubar)
    (hsol : IsDGEnergyCorrectionSol data hmesh hpart γ₀ p
      (admissibleBoundSet hmesh p a b) ubar u_h) :
    ∃ (μ_a μ_b : BrokenDGSpace.BrokenDGDoF mesh p → ℝ) (lamA lamB : BrokenDGSpace hmesh p),
      (∀ i, 0 ≤ μ_a i ∧ 0 ≤ μ_b i) ∧
      (∀ i, μ_a i * (a - BrokenDGSpace.dofEval u_h i) = 0) ∧
      (∀ i, μ_b i * (BrokenDGSpace.dofEval u_h i - b) = 0) ∧
      (∀ v, ⟪lamA, v⟫ = ∑ i, μ_a i * BrokenDGSpace.dofEval v i) ∧
      (∀ v, ⟪lamB, v⟫ = ∑ i, μ_b i * BrokenDGSpace.dofEval v i) ∧
      (∀ v, dgBilinear data hmesh hpart γ₀ p u_h v =
        dgLinearForm data hmesh hpart γ₀ p v + ⟪lamA - lamB, v⟫) := by
  have hvi := ((isDGEnergyCorrectionSol_iff_vi data hmesh hpart hpsd
    (convex_admissibleBoundSet hmesh p a b) hpred).mp hsol).2
  have hu_mem := hsol.1; let e := BrokenDGSpace.nodalBasis hmesh p
  let g : BrokenDGSpace.BrokenDGDoF mesh p → ℝ := fun i ↦
    dgBilinear data hmesh hpart γ₀ p u_h (e i) - dgLinearForm data hmesh hpart γ₀ p (e i)
  have hg_hi : ∀ i, BrokenDGSpace.dofEval u_h i < b → 0 ≤ g i := fun i hlt ↦ by
    have h1 := hvi (u_h + (b - BrokenDGSpace.dofEval u_h i) • e i)
      (mem_admissibleBoundSet_add_smul hu_mem ⟨by linarith [(hu_mem i).1], by linarith⟩)
    rw [show (u_h + (b - BrokenDGSpace.dofEval u_h i) • e i) - u_h =
      (b - BrokenDGSpace.dofEval u_h i) • e i by abel,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    exact nonneg_of_mul_nonneg_right (by linarith) (sub_pos.mpr hlt)
  have hg_lo : ∀ i, a < BrokenDGSpace.dofEval u_h i → g i ≤ 0 := fun i hlt ↦ by
    have h1 := hvi (u_h + (-(BrokenDGSpace.dofEval u_h i - a)) • e i)
      (mem_admissibleBoundSet_add_smul hu_mem ⟨by linarith, by linarith [(hu_mem i).2]⟩)
    rw [show (u_h + (-(BrokenDGSpace.dofEval u_h i - a)) • e i) - u_h =
      (-(BrokenDGSpace.dofEval u_h i - a)) • e i by abel,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    linarith [nonneg_of_mul_nonneg_right
      (show 0 ≤ (BrokenDGSpace.dofEval u_h i - a) * (-g i) by linarith) (sub_pos.mpr hlt)]
  obtain ⟨hnn, hca, hcb, hdiff⟩ := kkt_multipliers_of_bounds hu_mem g hg_hi hg_lo
  let μ_a : BrokenDGSpace.BrokenDGDoF mesh p → ℝ := fun i ↦ max (g i) 0
  let μ_b : BrokenDGSpace.BrokenDGDoF mesh p → ℝ := fun i ↦ max (-g i) 0
  let lamA := rieszRepOfCoords hmesh p μ_a; let lamB := rieszRepOfCoords hmesh p μ_b
  refine ⟨μ_a, μ_b, lamA, lamB, hnn, hca, hcb, fun v ↦ inner_rieszRepOfCoords hmesh p μ_a v,
    fun v ↦ inner_rieszRepOfCoords hmesh p μ_b v, fun v ↦ ?_⟩
  have hinner : ⟪lamA - lamB, v⟫ = ∑ i, g i * BrokenDGSpace.dofEval v i := by
    rw [inner_sub_left, inner_rieszRepOfCoords, inner_rieszRepOfCoords, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← sub_mul, hdiff i]
  linarith [dgResidual_eq_sum_dofEval data hmesh hpart γ₀ p u_h v]

/-- KKT Lagrange multiplier representation (`\eqref{eq_LM}` and `\eqref{eq_sigma_h}`) for the
bound-preserving and mass-conservative correction set `X_h^{a,b,m}`. -/
theorem exists_kkt_admissibleBoundMassSet (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {γ₀ : ℝ} (hpsd : ∀ z : BrokenDGSpace hmesh p, 0 ≤ dgBilinear data hmesh hpart γ₀ p z z)
    {a b m : ℝ} {ubar u_h : BrokenDGSpace hmesh p}
    (hpred : IsPredictionSol data hmesh hpart γ₀ p ubar)
    (hsol : IsDGEnergyCorrectionSol data hmesh hpart γ₀ p
      (admissibleBoundMassSet hmesh p a b m) ubar u_h) :
    ∃ (μ_a μ_b : BrokenDGSpace.BrokenDGDoF mesh p → ℝ)
      (lamA lamB : BrokenDGSpace hmesh p) (ξ_h : ℝ),
      (∀ i, 0 ≤ μ_a i ∧ 0 ≤ μ_b i) ∧
      (∀ i, μ_a i * (a - BrokenDGSpace.dofEval u_h i) = 0) ∧
      (∀ i, μ_b i * (BrokenDGSpace.dofEval u_h i - b) = 0) ∧
      (∀ v, ⟪lamA, v⟫ = ∑ i, μ_a i * BrokenDGSpace.dofEval v i) ∧
      (∀ v, ⟪lamB, v⟫ = ∑ i, μ_b i * BrokenDGSpace.dofEval v i) ∧
      (∀ v, dgBilinear data hmesh hpart γ₀ p u_h v =
        dgLinearForm data hmesh hpart γ₀ p v + ⟪lamA - lamB - constDG hmesh p ξ_h, v⟫) := by
  classical
  have hvi := ((isDGEnergyCorrectionSol_iff_vi data hmesh hpart hpsd
    (convex_admissibleBoundMassSet hmesh p a b m) hpred).mp hsol).2
  have hu_bound := hsol.1.1; have hu_mass := hsol.1.2
  let N := BrokenDGSpace.BrokenDGDoF mesh p; let e := BrokenDGSpace.nodalBasis hmesh p
  let U : N → ℝ := fun i ↦ BrokenDGSpace.dofEval u_h i
  let mVec : N → ℝ := fun i ↦ totalMass hmesh p (e i)
  let g : N → ℝ := fun i ↦
    dgBilinear data hmesh hpart γ₀ p u_h (e i) - dgLinearForm data hmesh hpart γ₀ p (e i)
  have hmass_sum : ∀ v : BrokenDGSpace hmesh p,
      totalMass hmesh p v = ∑ i : N, mVec i * BrokenDGSpace.dofEval v i := fun v ↦ by
    rw [← totalMassLM_apply]; conv_lhs => rw [← BrokenDGSpace.sum_dofEval_smul_nodalBasis v]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, smul_eq_mul, totalMassLM_apply]; dsimp only [mVec, e]; ring
  let S : Finset (N × ℝ) := Finset.univ.product ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ)
  let valid : N × ℝ → Prop := fun q ↦ (q.2 = 1 ∧ U q.1 < b) ∨ (q.2 = -1 ∧ a < U q.1)
  have hroom : ∀ r : N × ℝ, valid r → ∃ c > (0 : ℝ), U r.1 + c * r.2 ∈ Set.Icc a b := by
    rintro ⟨i', _⟩ (⟨rfl, hlt⟩ | ⟨rfl, hlt⟩)
    · exact ⟨b - U i', sub_pos.mpr hlt, by linarith [(hu_bound i').1], by linarith⟩
    · exact ⟨U i' - a, sub_pos.mpr hlt, by linarith, by linarith [(hu_bound i').2]⟩
  have hm0 : ∀ q : N × ℝ, valid q → mVec q.1 = 0 → 0 ≤ q.2 * g q.1 := fun q hv hm_z ↦ by
    obtain ⟨c, hc_pos, hc_mem⟩ := hroom q hv
    have hv_m : totalMass hmesh p (u_h + (c * q.2) • e q.1) = m := by
      change totalMassLM hmesh p (u_h + (c * q.2) • e q.1) = m
      rw [map_add, map_smul, smul_eq_mul, totalMassLM_apply, totalMassLM_apply, hu_mass]
      change m + c * q.2 * mVec q.1 = m; rw [hm_z, mul_zero, add_zero]
    have h1 := hvi (u_h + (c * q.2) • e q.1) ⟨mem_admissibleBoundSet_add_smul hu_bound hc_mem, hv_m⟩
    rw [show (u_h + (c * q.2) • e q.1) - u_h = (c * q.2) • e q.1 by abel,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
    exact nonneg_of_mul_nonneg_right (by linarith) hc_pos
  have hpair : ∀ q₁ q₂ : N × ℝ, valid q₁ → valid q₂ →
      0 < q₁.2 * mVec q₁.1 → q₂.2 * mVec q₂.1 < 0 →
      -(q₁.2 * g q₁.1) / (q₁.2 * mVec q₁.1) ≤ (q₂.2 * g q₂.1) / (-(q₂.2 * mVec q₂.1)) := by
    intro ⟨i, si⟩ ⟨j, sj⟩ hvp hvq hmp hmq
    by_cases hij : i = j
    · subst hij; have hopp : si = -sj := by
        rcases hvp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hvq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linarith
      rw [hopp]; ring_nf; rfl
    · obtain ⟨ci, hci_pos, hci_mem⟩ := hroom (i, si) hvp
      obtain ⟨cj, hcj_pos, hcj_mem⟩ := hroom (j, sj) hvq
      let α := -(sj * mVec j); let β := si * mVec i
      have hα_pos : 0 < α := neg_pos.mpr hmq; have hβ_pos : 0 < β := hmp
      let t := min (ci / α) (cj / β)
      have ht_pos : 0 < t := lt_min (div_pos hci_pos hα_pos) (div_pos hcj_pos hβ_pos)
      let v := u_h + (t * α * si) • e i + (t * β * sj) • e j
      have hv_b : v ∈ admissibleBoundSet hmesh p a b := fun k ↦ by
        rw [dofEval_add, dofEval_add, dofEval_smul, dofEval_smul]
        have hta := (mul_le_mul_of_nonneg_right (min_le_left (ci / α) (cj / β))
          hα_pos.le).trans_eq (div_mul_cancel₀ _ hα_pos.ne')
        have htb := (mul_le_mul_of_nonneg_right (min_le_right (ci / α) (cj / β))
          hβ_pos.le).trans_eq (div_mul_cancel₀ _ hβ_pos.ne')
        have hta_nn := mul_nonneg ht_pos.le hα_pos.le; have htb_nn := mul_nonneg ht_pos.le hβ_pos.le
        dsimp only [U] at hci_mem hcj_mem
        by_cases hki : k = i
        · subst hki; rw [BrokenDGSpace.nodalBasis_kronecker_eq,
            BrokenDGSpace.nodalBasis_kronecker_ne hmesh p hij, mul_one, mul_zero, add_zero]
          rcases hvp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            exact ⟨by linarith [(hu_bound k).1, hci_mem.1], by linarith [(hu_bound k).2, hci_mem.2]⟩
        · by_cases hkj : k = j
          · subst hkj; rw [BrokenDGSpace.nodalBasis_kronecker_ne hmesh p hki,
              BrokenDGSpace.nodalBasis_kronecker_eq, mul_zero, add_zero, mul_one]
            rcases hvq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
              exact ⟨by linarith [(hu_bound k).1, hcj_mem.1],
                by linarith [(hu_bound k).2, hcj_mem.2]⟩
          · rw [BrokenDGSpace.nodalBasis_kronecker_ne hmesh p hki,
              BrokenDGSpace.nodalBasis_kronecker_ne hmesh p hkj, mul_zero, mul_zero, add_zero,
              add_zero]; exact hu_bound k
      have hv_m : totalMass hmesh p v = m := by
        change totalMassLM hmesh p (u_h + (t * α * si) • e i + (t * β * sj) • e j) = m
        rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, totalMassLM_apply,
          totalMassLM_apply, totalMassLM_apply, hu_mass]
        change m + t * α * si * mVec i + t * β * sj * mVec j = m; dsimp only [α, β]; ring
      have h1 := hvi v ⟨hv_b, hv_m⟩
      rw [show v - u_h = (t * α * si) • e i + (t * β * sj) • e j by simp only [v]; abel,
        map_add, map_add, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul] at h1
      have hsum_nn : 0 ≤ α * (si * g i) + β * (sj * g j) :=
        nonneg_of_mul_nonneg_left (by linarith) ht_pos
      have hdiv : 0 ≤ (si * g i) / β + (sj * g j) / α := by
        have hmul := div_nonneg hsum_nn (mul_pos hα_pos hβ_pos).le
        rw [show (α * (si * g i) + β * (sj * g j)) / (α * β) =
          (si * g i) / β + (sj * g j) / α by field_simp [hα_pos.ne', hβ_pos.ne']] at hmul
        exact hmul
      dsimp only [α, β] at hdiv; rw [neg_div]; linarith
  let L_set := S.filter fun q ↦ valid q ∧ 0 < q.2 * mVec q.1
  let U_set := S.filter fun q ↦ valid q ∧ q.2 * mVec q.1 < 0
  let lowFn : N × ℝ → ℝ := fun q ↦ -(q.2 * g q.1) / (q.2 * mVec q.1)
  let upFn : N × ℝ → ℝ := fun q ↦ (q.2 * g q.1) / (-(q.2 * mVec q.1))
  have hex_xi : ∃ ξ_h : ℝ, (∀ q ∈ L_set, lowFn q ≤ ξ_h) ∧ (∀ q ∈ U_set, ξ_h ≤ upFn q) := by
    by_cases hL : L_set.Nonempty
    · exact ⟨L_set.sup' hL lowFn, fun q hq ↦ Finset.le_sup' lowFn hq, fun q₂ hq₂ ↦
        Finset.sup'_le hL _ fun q₁ hq₁ ↦ hpair q₁ q₂ (Finset.mem_filter.mp hq₁).2.1
          (Finset.mem_filter.mp hq₂).2.1 (Finset.mem_filter.mp hq₁).2.2
          (Finset.mem_filter.mp hq₂).2.2⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hL; by_cases hU : U_set.Nonempty
      · exact ⟨U_set.inf' hU upFn, fun q hq ↦ by simp [hL] at hq, fun q hq ↦ Finset.inf'_le upFn hq⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hU
        exact ⟨0, fun q hq ↦ by simp [hL] at hq, fun q hq ↦ by simp [hU] at hq⟩
  obtain ⟨ξ_h, hξ_low, hξ_up⟩ := hex_xi
  have hr_sign : ∀ i (s : ℝ), (s = 1 ∧ U i < b) ∨ (s = -1 ∧ a < U i) →
      0 ≤ s * (g i + ξ_h * mVec i) := fun i s hs ↦ by
    have hmem : (i, s) ∈ S := Finset.mem_product.mpr ⟨Finset.mem_univ _, by
      rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp⟩
    rcases lt_trichotomy (s * mVec i) 0 with hneg | hz | hpos
    · have h1 := (le_div_iff₀ (neg_pos.mpr hneg)).mp (hξ_up (i, s)
        (Finset.mem_filter.mpr ⟨hmem, hs, hneg⟩))
      linarith [show s * (g i + ξ_h * mVec i) = s * g i + ξ_h * (s * mVec i) by ring]
    · have hm_z : mVec i = 0 := by rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linarith
      rw [hm_z, mul_zero, add_zero]; exact hm0 (i, s) hs hm_z
    · have h1 := (div_le_iff₀ hpos).mp (hξ_low (i, s) (Finset.mem_filter.mpr ⟨hmem, hs, hpos⟩))
      linarith [show s * (g i + ξ_h * mVec i) = s * g i + ξ_h * (s * mVec i) by ring]
  let r : N → ℝ := fun i ↦ g i + ξ_h * mVec i
  obtain ⟨hnn, hca, hcb, hdiff⟩ := kkt_multipliers_of_bounds hu_bound r
    (fun i hlt ↦ by simpa using hr_sign i 1 (Or.inl ⟨rfl, hlt⟩))
    (fun i hlt ↦ by linarith [hr_sign i (-1) (Or.inr ⟨rfl, hlt⟩)])
  let μ_a : N → ℝ := fun i ↦ max (r i) 0; let μ_b : N → ℝ := fun i ↦ max (-r i) 0
  let lamA := rieszRepOfCoords hmesh p μ_a; let lamB := rieszRepOfCoords hmesh p μ_b
  refine ⟨μ_a, μ_b, lamA, lamB, ξ_h, hnn, hca, hcb, fun v ↦ inner_rieszRepOfCoords hmesh p μ_a v,
    fun v ↦ inner_rieszRepOfCoords hmesh p μ_b v, fun v ↦ ?_⟩
  have hinner : ⟪lamA - lamB - constDG hmesh p ξ_h, v⟫ = ∑ i, g i * BrokenDGSpace.dofEval v i := by
    rw [inner_sub_left, inner_sub_left, inner_rieszRepOfCoords, inner_rieszRepOfCoords,
      inner_constDG, hmass_sum v, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have hsum_eq : (∑ i : N, (μ_a i * BrokenDGSpace.dofEval v i -
          μ_b i * BrokenDGSpace.dofEval v i)) = (∑ i : N, g i * BrokenDGSpace.dofEval v i) +
          ∑ i : N, ξ_h * (mVec i * BrokenDGSpace.dofEval v i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← sub_mul, hdiff i]; dsimp only [r]; ring
    linarith
  linarith [dgResidual_eq_sum_dofEval data hmesh hpart γ₀ p u_h v]

/-- Lagrange multiplier equation (`\eqref{eq_scheme_L2_LM}`) for the `L^2`-metric correction
step via `metricLifting`. -/
theorem l2Correction_lagrange_eq (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) {ubar : BrokenDGSpace hmesh p}
    (hpred : IsPredictionSol data hmesh hpart γ₀ p ubar) (u_l2 : BrokenDGSpace hmesh p) :
    let σ_h0 := u_l2 - ubar
    ∀ v : BrokenDGSpace hmesh p, dgBilinear data hmesh hpart γ₀ p u_l2 v =
      dgLinearForm data hmesh hpart γ₀ p v + ⟪metricLifting data hmesh hpart γ₀ p σ_h0, v⟫ := by
  intro σ_h0 v; rw [inner_metricLifting]
  conv_lhs => rw [show u_l2 = ubar + σ_h0 by simp [σ_h0]]
  rw [map_add, LinearMap.add_apply, hpred v]

/-- Combined variational inequality and lifted Lagrange multiplier equation for
`IsL2CorrectionSol`. -/
theorem exists_l2Correction_lagrange_multiplier (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    (hmesh : IsConformingMesh Ω mesh σ Q) (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (γ₀ : ℝ) (p : ℕ) {X_h : Set (BrokenDGSpace hmesh p)} (hconv : Convex ℝ X_h)
    {ubar u_l2 : BrokenDGSpace hmesh p} (hpred : IsPredictionSol data hmesh hpart γ₀ p ubar)
    (hsol : IsL2CorrectionSol hmesh p X_h ubar u_l2) :
    ∃ σ_h0 : BrokenDGSpace hmesh p, u_l2 ∈ X_h ∧ (∀ w ∈ X_h, 0 ≤ ⟪σ_h0, w - u_l2⟫) ∧
      (∀ v : BrokenDGSpace hmesh p, dgBilinear data hmesh hpart γ₀ p u_l2 v =
        dgLinearForm data hmesh hpart γ₀ p v + ⟪metricLifting data hmesh hpart γ₀ p σ_h0, v⟫) :=
  let hvi := (isL2CorrectionSol_iff_vi hmesh p hconv ubar u_l2).mp hsol
  ⟨u_l2 - ubar, hvi.1, hvi.2, l2Correction_lagrange_eq data hmesh hpart γ₀ p hpred u_l2⟩

end VariationalInequalityAndKKT

end Papers.arxiv_2611_13588

end
