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

public import Papers.arxiv_2611_13588.FaceBubbleHelpers

/-!
# Interior Normal-Flux Jump Efficiency (`etaJCellSq`)

Proves the interior normal-flux jump residual efficiency bound `etaJCellSq_efficiency_arbitrary`
(Eq. (4.16)) using interior face-bubble test functions and `FaceBubbleHelpers`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement NumericalAnalysis.DiscontinuousGalerkin
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Interior Normal-Flux Jump Efficiency (`etaJCellSq`) -/

section InteriorFaceEfficiency

private lemma etaJCellSq_def' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (p : ℕ) (v : BrokenDGSpace hmesh p) (T : {S // S ∈ mesh}) :
    etaJCellSq data hmesh p v T =
      (alpha3Cell data T.1 ^ 2 / 2) * ∑ F ∈ (cellOrientedInteriorFacets hmesh T.1).attach,
        let hFor := (mem_cellOrientedInteriorFacets_iff hmesh).mp F.2
        let hF := orientedInteriorFacets_subset hmesh hFor.1
        let hF' := (hmesh.interiorPartner_spec hF).1
        ∫ x in simplexFace F.1.1 F.1.2,
          ⟪data.cellK F.1.1 (v.cellGrad ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩ x) -
            data.cellK (hmesh.interiorPartner F.1).1
              (v.cellGrad ⟨(hmesh.interiorPartner F.1).1,
                (mem_interiorMeshFacets_iff.mp hF').1⟩ x),
            simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1] := rfl

private lemma contRhs_def' {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) (v : BrokenH1Fun hmesh) :
    contRhs data hmesh hpart v =
      (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
          data.f x * TauCeti.W1p.value (v.cell T) x) +
        ∑ F ∈ Γ_N.attach, ∫ x in simplexFace F.1.1 F.1.2,
          data.gN x * v.facetTrace ⟨F.1.1,
            (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann F.2)).1⟩ F.1.2 x
            ∂μHE[d - 1] :=
  rfl

private lemma brokenContBilinear_def_afe {d : ℕ} {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (v w : BrokenH1Fun hmesh) :
    brokenContBilinear data hmesh v w =
      ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        data.μ * (TauCeti.W1p.value (v.cell T) x * TauCeti.W1p.value (w.cell T) x) +
          ⟪data.cellK T.1 (TauCeti.W1p.gradient (v.cell T) x),
            TauCeti.W1p.gradient (w.cell T) x⟫ := rfl

private lemma real_mul_sq_cancel {c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : c * a ^ 2 ≤ b * a) : c * a ≤ b := by
  by_cases h0 : a = 0
  · subst h0; simpa using hb
  · exact le_of_mul_le_mul_right (by rw [mul_assoc, ← sq]; exact h)
      (lt_of_le_of_ne ha (Ne.symm h0))

private lemma etaJ_face_id_alg {S S1 S2 A1 A2 V1 V2 B1 B2 R1 R2 E1 E2 C1 C2 : ℝ}
    (hS : S = S1 + S2) (hW : A1 + A2 = R1 + R2)
    (hI1 : V1 = B1 + S1) (hI2 : V2 = B2 + S2)
    (hD1 : A1 - V1 = E1) (hD2 : A2 - V2 = E2)
    (hC1 : C1 = R1 - B1) (hC2 : C2 = R2 - B2) :
    S = -((E1 - C1) + (E2 - C2)) := by linarith

private lemma integrable_cell_inner {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (w : BrokenH1Fun hmesh) (T : {S // S ∈ mesh}) {g : Euc[d] → ℝ}
    (hg : MemLp g 2 (volume.restrict T.1.closedInterior))
    (hgg : MemLp (gradient g) 2 (volume.restrict T.1.closedInterior)) :
    Integrable (fun x ↦
      data.μ * (TauCeti.W1p.value (w.cell T) x * g x) +
        ⟪data.cellK T.1 (TauCeti.W1p.gradient (w.cell T) x), gradient g x⟫)
      (volume.restrict (interior T.1.closedInterior)) := by
  have hv1 : MemLp (TauCeti.W1p.value (w.cell T) : Euc[d] → ℝ) 2
      (volume.restrict (interior T.1.closedInterior)) := by
    rw [← coe_simplexOpen T.1]; exact Lp.memLp _
  have hg1 : MemLp (TauCeti.W1p.gradient (w.cell T) : Euc[d] → Euc[d]) 2
      (volume.restrict (interior T.1.closedInterior)) := by
    rw [← coe_simplexOpen T.1]; exact Lp.memLp _
  have hsub := Measure.restrict_mono (interior_subset (s := T.1.closedInterior)) (le_refl volume)
  exact ((hv1.integrable_mul (hg.mono_measure hsub)).const_mul _).add
    (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1
      ((data.cellK T.1).comp_memLp' hg1) (hgg.mono_measure hsub)))

private lemma etaJ_lhs_split {d : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (u ψ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    {T₁ T₂ : {S // S ∈ mesh}} (hTne : T₂ ≠ T₁) (g1 g2 : Euc[d] → ℝ)
    (h0 : ∀ S : {S // S ∈ mesh}, S ≠ T₁ → S ≠ T₂ →
      (TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell S) : Euc[d] → ℝ) =ᵐ[
          volume.restrict (interior S.1.closedInterior)] 0 ∧
        (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh ψ).cell S) : Euc[d] → Euc[d]) =ᵐ[
          volume.restrict (interior S.1.closedInterior)] 0)
    (h1v : (TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell T₁) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (interior T₁.1.closedInterior)] g1)
    (h1g : (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh ψ).cell T₁) : Euc[d] → Euc[d]) =ᵐ[
        volume.restrict (interior T₁.1.closedInterior)] gradient g1)
    (h2v : (TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell T₂) : Euc[d] → ℝ) =ᵐ[
        volume.restrict (interior T₂.1.closedInterior)] g2)
    (h2g : (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh ψ).cell T₂) : Euc[d] → Euc[d]) =ᵐ[
        volume.restrict (interior T₂.1.closedInterior)] gradient g2) :
    contBilinear data hmesh u ψ =
      (∫ x in interior T₁.1.closedInterior,
          data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T₁) x * g1 x) +
            ⟪data.cellK T₁.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T₁) x),
              gradient g1 x⟫) +
        (∫ x in interior T₂.1.closedInterior,
          data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T₂) x * g2 x) +
            ⟪data.cellK T₂.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T₂) x),
              gradient g2 x⟫) := by
  classical
  change brokenContBilinear data hmesh (w1pToBrokenH1 hmesh u) (w1pToBrokenH1 hmesh ψ) = _
  rw [brokenContBilinear_def_afe,
    ← Finset.add_sum_erase _ _ (Finset.mem_attach _ T₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hTne, Finset.mem_attach _ T₂⟩)]
  have hrest : ∑ S ∈ (mesh.attach.erase T₁).erase T₂,
      ∫ x in interior S.1.closedInterior,
        data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell S) x *
            TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell S) x) +
          ⟪data.cellK S.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell S) x),
            TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh ψ).cell S) x⟫ = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ integral_eq_zero_of_ae ?_
    obtain ⟨hv, hg⟩ := h0 S (Finset.mem_erase.mp (Finset.mem_erase.mp hS).2).1
      (Finset.mem_erase.mp hS).1
    filter_upwards [hv, hg] with x hxv hxg
    have hx0 : TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell S) x = 0 := hxv.trans rfl
    have hg0 : TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh ψ).cell S) x = 0 := hxg.trans rfl
    rw [hx0, hg0, mul_zero, mul_zero, inner_zero_right, add_zero]; rfl
  rw [hrest, add_zero]
  refine congrArg₂ (· + ·) (integral_congr_ae ?_) (integral_congr_ae ?_)
  · filter_upwards [h1v, h1g] with x hxv hxg
    exact congrArg₂ (· + ·) (congrArg (data.μ * ·) (congrArg (_ * ·) hxv)) (congrArg _ hxg)
  · filter_upwards [h2v, h2g] with x hxv hxg
    exact congrArg₂ (· + ·) (congrArg (data.μ * ·) (congrArg (_ * ·) hxv)) (congrArg _ hxg)

private lemma sq_add_le_two_mul_sq (x y : ℝ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  nlinarith [sq_nonneg (x - y)]

private lemma one_add_sqrt_sq_le (C : ℝ) (hC : 0 ≤ C) :
    (1 + Real.sqrt C) ^ 2 ≤ 4 * max 1 C := by
  have hle := sq_add_le_two_mul_sq 1 (Real.sqrt C)
  rw [one_pow, Real.sq_sqrt hC] at hle
  linarith [le_max_left (1 : ℝ) C, le_max_right (1 : ℝ) C]

private lemma etaJ_algebraic_finish
    {c_f C_f C_r σ chiK mu_kmin diam_Ω a3 R_norm E1 E2 B I1 I2 : ℝ}
    (hcf_pos : 0 < c_f) (_hCf_pos : 0 < C_f) (hCr_pos : 0 < C_r)
    (hσ : 2 ≤ σ) (hchi : 1 ≤ chiK) (hmu : 0 ≤ mu_kmin) (_hdiam : 0 ≤ diam_Ω)
    (ha3 : 0 ≤ a3) (hR : 0 ≤ R_norm) (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2)
    (_hI1 : 0 ≤ I1) (_hI2 : 0 ≤ I2)
    (hcoerc : c_f * R_norm ^ 2 ≤ B) (hB : B ≤ I1 + I2)
    (hp1 : a3 * I1 ≤ C_f * (1 + Real.sqrt C_r) * Real.sqrt chiK *
      ((2 * Real.sqrt (σ / 2) + 1) * (Real.sqrt chiK + Real.sqrt mu_kmin * diam_Ω)) *
      Real.sqrt E1 * R_norm)
    (hp2 : a3 * I2 ≤ C_f * (1 + Real.sqrt C_r) * Real.sqrt chiK *
      ((2 * Real.sqrt (σ / 2) + 1) * (Real.sqrt chiK + Real.sqrt mu_kmin * diam_Ω)) *
      Real.sqrt E2 * R_norm) :
    a3 ^ 2 * R_norm ^ 2 ≤
      (C_f / c_f) ^ 2 * (2 * Real.sqrt (2 * σ) + 1) ^ 2 * 16 * max 1 C_r *
        chiK * (chiK + mu_kmin * diam_Ω ^ 2) * (E1 + E2) := by
  have hchi_nn : 0 ≤ chiK := zero_le_one.trans hchi
  have hsqrt_le : c_f * (a3 * R_norm) ^ 2 ≤
      C_f * (1 + Real.sqrt C_r) * Real.sqrt chiK *
        ((2 * Real.sqrt (σ / 2) + 1) * (Real.sqrt chiK + Real.sqrt mu_kmin * diam_Ω)) *
        (Real.sqrt E1 + Real.sqrt E2) * (a3 * R_norm) := by
    calc c_f * (a3 * R_norm) ^ 2 = a3 ^ 2 * (c_f * R_norm ^ 2) := by ring
      _ ≤ a3 ^ 2 * B := mul_le_mul_of_nonneg_left hcoerc (sq_nonneg _)
      _ ≤ a3 * (a3 * (I1 + I2)) := by
          rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB ha3) ha3
      _ = a3 * (a3 * I1 + a3 * I2) := by ring
      _ ≤ a3 * (C_f * (1 + Real.sqrt C_r) * Real.sqrt chiK *
            ((2 * Real.sqrt (σ / 2) + 1) * (Real.sqrt chiK + Real.sqrt mu_kmin * diam_Ω)) *
            Real.sqrt E1 * R_norm +
          C_f * (1 + Real.sqrt C_r) * Real.sqrt chiK *
            ((2 * Real.sqrt (σ / 2) + 1) * (Real.sqrt chiK + Real.sqrt mu_kmin * diam_Ω)) *
            Real.sqrt E2 * R_norm) :=
          mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) ha3
      _ = _ := by ring
  have hlin : c_f * (a3 * R_norm) ≤
      C_f * (1 + Real.sqrt C_r) * Real.sqrt chiK *
        ((2 * Real.sqrt (σ / 2) + 1) * (Real.sqrt chiK + Real.sqrt mu_kmin * diam_Ω)) *
        (Real.sqrt E1 + Real.sqrt E2) :=
    real_mul_sq_cancel (mul_nonneg ha3 hR) (by positivity) hsqrt_le
  have hdiv : a3 * R_norm ≤
      (C_f / c_f) * (1 + Real.sqrt C_r) * Real.sqrt chiK *
        ((2 * Real.sqrt (σ / 2) + 1) * (Real.sqrt chiK + Real.sqrt mu_kmin * diam_Ω)) *
        (Real.sqrt E1 + Real.sqrt E2) := by
    have h1 : a3 * R_norm ≤ _ / c_f := (le_div_iff₀' hcf_pos).mpr hlin
    refine h1.trans_eq ?_; ring
  have hsq1 := pow_le_pow_left₀ (mul_nonneg ha3 hR) hdiv 2
  have hE_sq : (Real.sqrt E1 + Real.sqrt E2) ^ 2 ≤ 2 * (E1 + E2) :=
    (sq_add_le_two_mul_sq _ _).trans_eq (by rw [Real.sq_sqrt hE1, Real.sq_sqrt hE2])
  have hM_sq : (Real.sqrt chiK + Real.sqrt mu_kmin * diam_Ω) ^ 2 ≤
      2 * (chiK + mu_kmin * diam_Ω ^ 2) :=
    (sq_add_le_two_mul_sq _ _).trans_eq (by rw [Real.sq_sqrt hchi_nn, mul_pow, Real.sq_sqrt hmu])
  have hC1 : (1 + Real.sqrt C_r) ^ 2 ≤ 4 * max 1 C_r := one_add_sqrt_sq_le C_r hCr_pos.le
  have hσ_le : (2 * Real.sqrt (σ / 2) + 1) ^ 2 ≤ (2 * Real.sqrt (2 * σ) + 1) ^ 2 := by
    have hσ_half : σ / 2 ≤ 2 * σ := by linarith
    gcongr
  calc a3 ^ 2 * R_norm ^ 2 = (a3 * R_norm) ^ 2 := by ring
    _ ≤ ((C_f / c_f) * (1 + Real.sqrt C_r) * Real.sqrt chiK *
          ((2 * Real.sqrt (σ / 2) + 1) * (Real.sqrt chiK + Real.sqrt mu_kmin * diam_Ω)) *
          (Real.sqrt E1 + Real.sqrt E2)) ^ 2 := hsq1
    _ = (C_f / c_f) ^ 2 * (1 + Real.sqrt C_r) ^ 2 * (Real.sqrt chiK) ^ 2 *
          (2 * Real.sqrt (σ / 2) + 1) ^ 2 *
          (Real.sqrt chiK + Real.sqrt mu_kmin * diam_Ω) ^ 2 *
          (Real.sqrt E1 + Real.sqrt E2) ^ 2 := by ring
    _ ≤ (C_f / c_f) ^ 2 * (4 * max 1 C_r) * chiK *
          (2 * Real.sqrt (2 * σ) + 1) ^ 2 *
          (2 * (chiK + mu_kmin * diam_Ω ^ 2)) * (2 * (E1 + E2)) := by
        rw [Real.sq_sqrt hchi_nn]; gcongr
    _ = _ := by ring

private lemma etaJ_r_mem {d p : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (v : BrokenDGSpace hmesh p) {F : MeshSimplex[d] × Fin (d + 1)}
    (hF : F ∈ interiorMeshFacets Ω mesh) :
    let F' := hmesh.interiorPartner F
    let T₁ : {S // S ∈ mesh} := ⟨F.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
    let T₂ : {S // S ∈ mesh} :=
      ⟨F'.1, (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
    (fun x ↦ ⟪data.cellK F.1 (v.cellGrad T₁ x) - data.cellK F'.1 (v.cellGrad T₂ x),
      simplexOutwardNormal F.1 F.2⟫) ∈ Module.polyFunSubmodule Euc[d] p := by
  intro F' T₁ T₂
  have hgrad_coord : ∀ (S : {S // S ∈ mesh}) (m : Fin d),
      (fun y ↦ (v.cellGrad S y).ofLp m) ∈ Module.polyFunSubmodule Euc[d] p := fun S m ↦ by
    have heq : (fun y ↦ (v.cellGrad S y).ofLp m) =
        fun y ↦
          ⟪gradient (v.cellPoly S : Euc[d] → ℝ) y, EuclideanSpace.single m 1⟫ := by
      ext y; rw [BrokenDGSpace.cellGrad_def, EuclideanSpace.inner_single_right]; simp
    rw [heq]; exact poly_inner_grad_mem (v.cellPoly S) (EuclideanSpace.single m 1)
  have hK_poly : ∀ (S : {S // S ∈ mesh}) (w : Euc[d]),
      (fun y ↦ ⟪data.cellK S.1 (v.cellGrad S y), w⟫) ∈ Module.polyFunSubmodule Euc[d] p :=
    fun S w ↦ by
      have hexp : (fun y ↦ ⟪data.cellK S.1 (v.cellGrad S y), w⟫) =
          ∑ m : Fin d, ⟪data.cellK S.1 (EuclideanSpace.single m 1), w⟫ •
            (fun y ↦ (v.cellGrad S y).ofLp m) := by
        ext y; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hvec : v.cellGrad S y = ∑ m : Fin d, (v.cellGrad S y).ofLp m •
            (EuclideanSpace.single m (1 : ℝ) : Euc[d]) := by
          ext k; simp [WithLp.ofLp_sum, Pi.single_apply]
        conv_lhs => rw [hvec, map_sum]; simp only [inner_sum, sum_inner]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [map_smul, inner_smul_left, real_inner_comm]; simp [mul_comm]
      rw [hexp]; exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (hgrad_coord S m)
  have hsub :
      (fun x ↦ ⟪data.cellK F.1 (v.cellGrad T₁ x) - data.cellK F'.1 (v.cellGrad T₂ x),
        simplexOutwardNormal F.1 F.2⟫) =
      (fun y ↦ ⟪data.cellK T₁.1 (v.cellGrad T₁ y), simplexOutwardNormal F.1 F.2⟫) -
        (fun y ↦ ⟪data.cellK T₂.1 (v.cellGrad T₂ y), simplexOutwardNormal F.1 F.2⟫) := by
    ext y; dsimp only [Pi.sub_apply]; rw [inner_sub_left]
  rw [hsub]
  exact Submodule.sub_mem _ (hK_poly T₁ _) (hK_poly T₂ _)

private lemma etaJ_err_diff {d p : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) (hmesh : IsConformingMesh Ω mesh σ Q)
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (v : BrokenDGSpace hmesh p)
    (S : {S // S ∈ mesh}) {g : Euc[d] → ℝ}
    (hg_mem : g ∈ Module.polyFunSubmodule Euc[d] (d + p)) :
    let err : BrokenH1Fun hmesh := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v
    (∫ x in interior S.1.closedInterior,
        data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell S) x * g x) +
          ⟪data.cellK S.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell S) x),
            gradient g x⟫) -
      (∫ x in interior S.1.closedInterior,
        data.μ * (TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p v).cell S) x * g x) +
          ⟪data.cellK S.1 (TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p v).cell S) x),
            gradient g x⟫) =
      ∫ x in interior S.1.closedInterior,
        data.μ * (TauCeti.W1p.value (err.cell S) x * g x) +
          ⟪data.cellK S.1 (TauCeti.W1p.gradient (err.cell S) x), gradient g x⟫ := by
  intro err
  have hg_cont : Continuous g :=
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hg_mem).1.continuous
  have hgg_cont : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hg_mem).2
  have hiu := integrable_cell_inner data hmesh (w1pToBrokenH1 hmesh u) S
    (memLp_closedInterior_continuous hg_cont) (memLp_closedInterior_continuous hgg_cont)
  have hiv := integrable_cell_inner data hmesh (brokenDGToBrokenH1 hmesh p v) S
    (memLp_closedInterior_continuous hg_cont) (memLp_closedInterior_continuous hgg_cont)
  rw [← integral_sub hiu hiv]
  refine integral_congr_ae ?_
  have hce : err.cell S = (w1pToBrokenH1 hmesh u).cell S -
      (brokenDGToBrokenH1 hmesh p v).cell S := rfl
  have hv : (TauCeti.W1p.value (err.cell S) : Euc[d] → ℝ) =ᵐ[
      volume.restrict (interior S.1.closedInterior)]
      fun x ↦ TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell S) x -
        TauCeti.W1p.value ((brokenDGToBrokenH1 hmesh p v).cell S) x := by
    rw [← coe_simplexOpen S.1, hce]; exact TauCeti.W1p.value_sub_ae _ _
  have hg : (TauCeti.W1p.gradient (err.cell S) : Euc[d] → Euc[d]) =ᵐ[
      volume.restrict (interior S.1.closedInterior)]
      fun x ↦ TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell S) x -
        TauCeti.W1p.gradient ((brokenDGToBrokenH1 hmesh p v).cell S) x := by
    rw [← coe_simplexOpen S.1, hce, TauCeti.W1p.gradient_sub]
    exact Lp.coeFn_sub _ _
  filter_upwards [hv, hg] with x hxv hxg
  rw [hxv, hxg, map_sub, inner_sub_left]; ring

private lemma etaJ_face_identity {d p : ℕ} [NeZero d] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (hface : IsFaceToFaceMesh mesh)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    (data : ReactionDiffusionData Ω mesh Γ_D Γ_N)
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} (hu : IsWeakSolution data hmesh hpart u)
    (v : BrokenDGSpace hmesh p)
    {F : MeshSimplex[d] × Fin (d + 1)} (hF : F ∈ interiorMeshFacets Ω mesh) :
    let F' := hmesh.interiorPartner F
    let T₁ : {S // S ∈ mesh} := ⟨F.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
    let T₂ : {S // S ∈ mesh} :=
      ⟨F'.1, (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
    let r : Euc[d] → ℝ := fun x ↦
      ⟪data.cellK F.1 (v.cellGrad T₁ x) - data.cellK F'.1 (v.cellGrad T₂ x),
        simplexOutwardNormal F.1 F.2⟫
    let g1 : Euc[d] → ℝ :=
      fun x ↦ simplexFaceBubble F.1 F.2 x * faceNormalExtend F.1 F.2 r x
    let g2 : Euc[d] → ℝ :=
      fun x ↦ simplexFaceBubble F'.1 F'.2 x * faceNormalExtend F'.1 F'.2 r x
    let err : BrokenH1Fun hmesh := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v
    ∫ x in simplexFace F.1 F.2, simplexFaceBubble F.1 F.2 x * r x ^ 2 ∂μHE[d - 1] =
      -(((∫ x in interior T₁.1.closedInterior,
          data.μ * (TauCeti.W1p.value (err.cell T₁) x * g1 x) +
            ⟪data.cellK T₁.1 (TauCeti.W1p.gradient (err.cell T₁) x), gradient g1 x⟫) -
        ∫ x in T₁.1.closedInterior, cellResidual data v T₁ x * g1 x) +
      ((∫ x in interior T₂.1.closedInterior,
          data.μ * (TauCeti.W1p.value (err.cell T₂) x * g2 x) +
            ⟪data.cellK T₂.1 (TauCeti.W1p.gradient (err.cell T₂) x), gradient g2 x⟫) -
        ∫ x in T₂.1.closedInterior, cellResidual data v T₂ x * g2 x)) := by
  classical
  let F' := hmesh.interiorPartner F
  have hF' := (hmesh.interiorPartner_spec hF).1
  have hfeq : simplexFace F.1 F.2 = simplexFace F'.1 F'.2 := (hmesh.interiorPartner_spec hF).2.1
  have hneg := (hmesh.interiorPartner_spec hF).2.2
  have hTne_coe : F.1 ≠ F'.1 := fun h ↦ interiorPartner_fst_ne hmesh hF h.symm
  let T₁ : {S // S ∈ mesh} := ⟨F.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
  let T₂ : {S // S ∈ mesh} := ⟨F'.1, (mem_interiorMeshFacets_iff.mp hF').1⟩
  have hTne : T₂ ≠ T₁ := fun h ↦ hTne_coe (congrArg Subtype.val h).symm
  let r : Euc[d] → ℝ := fun x ↦
    ⟪data.cellK F.1 (v.cellGrad T₁ x) - data.cellK F'.1 (v.cellGrad T₂ x),
      simplexOutwardNormal F.1 F.2⟫
  have hr_mem : r ∈ Module.polyFunSubmodule Euc[d] p := etaJ_r_mem data hmesh v hF
  let ψ_fun : Euc[d] → ℝ := fun x ↦
    if x ∈ F.1.closedInterior then
      simplexFaceBubble F.1 F.2 x * faceNormalExtend F.1 F.2 r x
    else if x ∈ F'.1.closedInterior then
      simplexFaceBubble F'.1 F'.2 x * faceNormalExtend F'.1 F'.2 r x
    else 0
  have hψ_mem : ψ_fun ∈ lagrangeSimplexSubmodule Ω mesh (d + p) :=
    interiorFaceBubble_mem_lagrange hmesh hface hF hr_mem
  let ψ_fe : ConformingScalarFE hmesh (d + p) := toConformingScalarFE hmesh ⟨ψ_fun, hψ_mem⟩
  let ψ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2 := scalarFEToW1p hmesh ψ_fe
  let g1 : Euc[d] → ℝ := fun x ↦ simplexFaceBubble F.1 F.2 x * faceNormalExtend F.1 F.2 r x
  let g2 : Euc[d] → ℝ :=
    fun x ↦ simplexFaceBubble F'.1 F'.2 x * faceNormalExtend F'.1 F'.2 r x
  have hg1_mem : g1 ∈ Module.polyFunSubmodule Euc[d] (d + p) :=
    mul_mem_polyFunSubmodule (simplexFaceBubble_mem_polyFunSubmodule F.1 F.2)
      (faceNormalExtend_mem_polyFunSubmodule F.1 F.2 hr_mem)
  have hg2_mem : g2 ∈ Module.polyFunSubmodule Euc[d] (d + p) :=
    mul_mem_polyFunSubmodule (simplexFaceBubble_mem_polyFunSubmodule F'.1 F'.2)
      (faceNormalExtend_mem_polyFunSubmodule F'.1 F'.2 hr_mem)
  let r_cell : {S // S ∈ mesh} → Euc[d] → ℝ := fun S ↦
    if S = T₁ then g1 else if S = T₂ then g2 else 0
  have hr_cell_mem : ∀ S, r_cell S ∈ Module.polyFunSubmodule Euc[d] (d + p) := fun S ↦ by
    dsimp only [r_cell]; split_ifs
    · exact hg1_mem
    · exact hg2_mem
    · exact Submodule.zero_mem _
  have hr_cell_eq : ∀ S, EqOn (ψ_fe : Euc[d] → ℝ) (r_cell S) S.1.closedInterior :=
      fun S x hx ↦ by
    change toConformingScalarFE hmesh ⟨ψ_fun, hψ_mem⟩ x = _
    rw [toConformingScalarFE_apply_of_mem_closure hmesh ⟨ψ_fun, hψ_mem⟩
      (hmesh.closedInterior_subset_closure S.2 hx)]
    dsimp only [r_cell, ψ_fun]
    by_cases h1 : S = T₁
    · subst h1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      by_cases h2 : S = T₂
      · subst h2
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        by_cases hx1 : x ∈ F.1.closedInterior
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h]
          have hnot_v : F.1.points F.2 ∉ Set.range F'.1.points := by
            intro hmem
            have hsub1 : Set.range F.1.points ⊆ Set.range F'.1.points := by
              intro v ⟨j, hj⟩; rw [← hj]
              by_cases hj' : j = F.2
              · subst hj'; exact hmem
              · have : F.1.points j ∈
                    F.1.points '' (Finset.univ.erase F.2 : Set (Fin (d + 1))) :=
                  ⟨j, Finset.mem_erase.mpr ⟨hj', Finset.mem_univ _⟩, rfl⟩
                rw [image_erase_points_eq_of_simplexFace_eq hfeq] at this
                obtain ⟨m, _, hm⟩ := this; exact ⟨m, hm⟩
            have hsub_cl : F.1.closedInterior ⊆ F'.1.closedInterior := by
              rw [← F.1.convexHull_eq_closedInterior]
              exact (F'.1.convexHull_eq_closedInterior ▸
                convex_convexHull ℝ _).convexHull_subset_iff.mpr
                  (hsub1.trans (F'.1.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _))
            obtain ⟨y, hy⟩ := nonempty_interior_closedInterior F.1
            exact Set.disjoint_left.mp (hmesh.disjoint_interior T₁.2 T₂.2 hTne_coe)
              hy (interior_mono hsub_cl hy)
          have hxf : x ∈ simplexFace F.1 F.2 :=
            ⟨hx1, barycentricCoord_eq_zero_of_not_mem_range hface T₁.2 T₂.2 hx1 hx hnot_v⟩
          dsimp only [g1, g2]
          rw [simplexFaceBubble_eq_of_simplexFace_eq hfeq hxf,
            faceNormalExtend_eqOn_simplexFace F.1 F.2 r hxf,
            faceNormalExtend_eqOn_simplexFace F'.1 F'.2 r (hfeq ▸ hxf)]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx1,
            ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        have hnot_v1 := interiorPartner_not_all_face_vertices hmesh hface hF S.2
          (fun h ↦ h1 (Subtype.ext h)) (fun h ↦ h2 (Subtype.ext h))
        have hnot_v2 := interiorPartner_not_all_face_vertices hmesh hface hF' S.2
          (fun h ↦ h2 (Subtype.ext h))
          (by rw [hmesh.interiorPartner_interiorPartner hF]; exact fun h ↦ h1 (Subtype.ext h))
        by_cases hx1 : x ∈ F.1.closedInterior
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h]
          rw [simplexFaceBubble_eq_zero_of_not_all_face_vertices hface
            T₁.2 S.2 F.2 hnot_v1 hx1 hx, zero_mul]; rfl
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx1]
          by_cases hx2 : x ∈ F'.1.closedInterior
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx2 h]
            rw [simplexFaceBubble_eq_zero_of_not_all_face_vertices hface
              T₂.2 S.2 F'.2 hnot_v2 hx2 hx, zero_mul]; rfl
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx2]; rfl
  obtain ⟨hψ_val, hψ_grad, hψ_tr⟩ :=
    scalarFEToW1p_cell_test_eq hmesh ψ_fe r_cell hr_cell_mem hr_cell_eq
  have hψ_bnd_face : ∀ S : {S // S ∈ mesh}, ∀ j : Fin (d + 1),
      (S = T₁ → j ≠ F.2 → EqOn (ψ_fe : Euc[d] → ℝ) 0 (simplexFace S.1 j)) ∧
      (S = T₂ → j ≠ F'.2 → EqOn (ψ_fe : Euc[d] → ℝ) 0 (simplexFace S.1 j)) ∧
      (S ≠ T₁ → S ≠ T₂ → EqOn (ψ_fe : Euc[d] → ℝ) 0 (simplexFace S.1 j)) :=
      fun S j ↦
    ⟨fun hS hj x hx ↦ (hr_cell_eq S hx.1).trans (by
      dsimp only [r_cell, g1]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hS h,
        simplexFaceBubble_eq_zero_of_mem_simplexFace_of_ne (T := F.1) (i := F.2) hj
          ((show S.1 = F.1 from congrArg Subtype.val hS) ▸ hx),
        zero_mul]; rfl),
     fun hS hj x hx ↦ (hr_cell_eq S hx.1).trans (by
      dsimp only [r_cell, g2]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (hS.symm.trans h) hTne,
        ite_eq_left_iff.mpr fun h ↦ absurd hS h,
        simplexFaceBubble_eq_zero_of_mem_simplexFace_of_ne (T := F'.1) (i := F'.2) hj
          ((show S.1 = F'.1 from congrArg Subtype.val hS) ▸ hx),
        zero_mul]; rfl),
     fun h1 h2 x hx ↦ (hr_cell_eq S hx.1).trans (by
      dsimp only [r_cell]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2])⟩
  have hψ_bnd_zero : ∀ b ∈ boundaryMeshFacets Ω mesh,
      EqOn (ψ_fe : Euc[d] → ℝ) 0 (simplexFace b.1 b.2) := fun b hb x hx ↦ by
    let Sb : {S // S ∈ mesh} := ⟨b.1, (mem_boundaryMeshFacets_iff.mp hb).1⟩
    by_cases h1 : Sb = T₁
    · have hne_j : b.2 ≠ F.2 := fun hj ↦ by
        have hbeq : b = F := Prod.ext (congrArg Subtype.val h1) hj
        exact (mem_interiorMeshFacets_iff.mp hF).2
          (by rw [← hbeq]; exact (mem_boundaryMeshFacets_iff.mp hb).2)
      exact (hψ_bnd_face Sb b.2).1 h1 hne_j hx
    · by_cases h2 : Sb = T₂
      · have hne_j : b.2 ≠ F'.2 := fun hj ↦ by
          have hbeq : b = F' := Prod.ext (congrArg Subtype.val h2) hj
          exact (mem_interiorMeshFacets_iff.mp hF').2
            (by dsimp only [F'] at hbeq; rw [← hbeq]; exact (mem_boundaryMeshFacets_iff.mp hb).2)
        exact (hψ_bnd_face Sb b.2).2.1 h2 hne_j hx
      · exact (hψ_bnd_face Sb b.2).2.2 h1 h2 hx
  have hψ_dir : ψ ∈ dirichletZeroSubmodule hmesh hpart :=
    scalarFEToW1p_mem_dirichletZero hmesh hpart fun b hb ↦
      hψ_bnd_zero b (hpart.subset_dirichlet hb)
  have hweak := hu.2 ψ hψ_dir
  have hN0 : ∑ b ∈ Γ_N.attach, ∫ x in simplexFace b.1.1 b.1.2,
      data.gN x * (w1pToBrokenH1 hmesh ψ).facetTrace
        ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp (hpart.subset_neumann b.2)).1⟩ b.1.2 x
        ∂μHE[d - 1] = 0 := by
    refine Finset.sum_eq_zero fun b _ ↦ integral_eq_zero_of_ae ?_
    have hbnd := hpart.subset_neumann b.2
    let Sb : {S // S ∈ mesh} := ⟨b.1.1, (mem_boundaryMeshFacets_iff.mp hbnd).1⟩
    filter_upwards [hψ_tr Sb b.1.2,
      ae_restrict_mem (isClosed_simplexFace b.1.1 b.1.2).measurableSet] with x htx hfx
    rw [htx, hψ_bnd_zero b.1 hbnd hfx, Pi.zero_apply, mul_zero]
  have hrhs_split : contRhs data hmesh hpart (w1pToBrokenH1 hmesh ψ) =
      (∫ x in T₁.1.closedInterior, data.f x * g1 x) +
        (∫ x in T₂.1.closedInterior, data.f x * g2 x) := by
    rw [contRhs_def', hN0, add_zero, ← Finset.add_sum_erase _ _ (Finset.mem_attach _ T₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hTne, Finset.mem_attach _ T₂⟩)]
    have hrest : ∑ S ∈ (mesh.attach.erase T₁).erase T₂,
        ∫ x in interior S.1.closedInterior,
          data.f x * TauCeti.W1p.value ((w1pToBrokenH1 hmesh ψ).cell S) x = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ integral_eq_zero_of_ae ?_
      have hS1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hS).2).1
      have hS2 := (Finset.mem_erase.mp hS).1
      filter_upwards [hψ_val S] with x hx
      rw [hx]; dsimp only [r_cell]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hS2, Pi.zero_apply, mul_zero]
    rw [hrest, add_zero]
    congr 1
    · rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T₁.1)]
      refine integral_congr_ae ?_
      filter_upwards [hψ_val T₁] with x hx
      rw [hx]; dsimp only [r_cell]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior T₂.1)]
      refine integral_congr_ae ?_
      filter_upwards [hψ_val T₂] with x hx
      rw [hx]; dsimp only [r_cell]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hTne, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hlhs_split : contBilinear data hmesh u ψ =
      (∫ x in interior T₁.1.closedInterior,
          data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T₁) x * g1 x) +
            ⟪data.cellK T₁.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T₁) x),
              gradient g1 x⟫) +
        (∫ x in interior T₂.1.closedInterior,
          data.μ * (TauCeti.W1p.value ((w1pToBrokenH1 hmesh u).cell T₂) x * g2 x) +
            ⟪data.cellK T₂.1 (TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T₂) x),
              gradient g2 x⟫) :=
    etaJ_lhs_split data hmesh u ψ hTne g1 g2
      (fun S hS1 hS2 ↦ by
        have hr0 : r_cell S = 0 := by
          ext y; dsimp only [r_cell]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hS2]
        refine ⟨?_, ?_⟩
        · filter_upwards [hψ_val S] with x hx; rw [hx, hr0]
        · filter_upwards [hψ_grad S] with x hx; rw [hx, hr0]; simp)
      (by filter_upwards [hψ_val T₁] with x hx
          rw [hx]; dsimp only [r_cell]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h])
      (by filter_upwards [hψ_grad T₁] with x hx
          rw [hx]; dsimp only [r_cell]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h])
      (by filter_upwards [hψ_val T₂] with x hx
          rw [hx]; dsimp only [r_cell]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hTne,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h])
      (by filter_upwards [hψ_grad T₂] with x hx
          rw [hx]; dsimp only [r_cell]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hTne,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h])
  have hv_ibp1 := cell_brokenDG_ibp_single_face data v T₁ F.2 hg1_mem
    ((w1pToBrokenH1 hmesh ψ).cell T₁)
    (by filter_upwards [hψ_val T₁] with x hx
        rw [hx]; dsimp only [r_cell]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h])
    (by filter_upwards [hψ_grad T₁] with x hx
        rw [hx]; dsimp only [r_cell]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h])
    (by change (w1pToBrokenH1 hmesh ψ).facetTrace T₁ F.2 =ᵐ[
            μHE[d - 1].restrict (simplexFace T₁.1 F.2)] g1
        filter_upwards [hψ_tr T₁ F.2,
          ae_restrict_mem (isClosed_simplexFace F.1 F.2).measurableSet] with x hx hfx
        exact hx.trans ((hr_cell_eq T₁ hfx.1).trans (by
          dsimp only [r_cell]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h])))
    (fun j hj ↦ by
      change (w1pToBrokenH1 hmesh ψ).facetTrace T₁ j =ᵐ[
          μHE[d - 1].restrict (simplexFace T₁.1 j)] 0
      filter_upwards [hψ_tr T₁ j,
        ae_restrict_mem (isClosed_simplexFace F.1 j).measurableSet] with x hx hfx
      exact hx.trans ((hψ_bnd_face T₁ j).1 rfl hj hfx))
  have hv_ibp2 := cell_brokenDG_ibp_single_face data v T₂ F'.2 hg2_mem
    ((w1pToBrokenH1 hmesh ψ).cell T₂)
    (by filter_upwards [hψ_val T₂] with x hx
        rw [hx]; dsimp only [r_cell]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hTne,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h])
    (by filter_upwards [hψ_grad T₂] with x hx
        rw [hx]; dsimp only [r_cell]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hTne,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h])
    (by change (w1pToBrokenH1 hmesh ψ).facetTrace T₂ F'.2 =ᵐ[
            μHE[d - 1].restrict (simplexFace T₂.1 F'.2)] g2
        filter_upwards [hψ_tr T₂ F'.2,
          ae_restrict_mem (isClosed_simplexFace F'.1 F'.2).measurableSet] with x hx hfx
        exact hx.trans ((hr_cell_eq T₂ hfx.1).trans
          (by dsimp only [r_cell]
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hTne,
                ite_eq_left_iff.mpr fun h ↦ absurd rfl h])))
    (fun j hj ↦ by
      change (w1pToBrokenH1 hmesh ψ).facetTrace T₂ j =ᵐ[
          μHE[d - 1].restrict (simplexFace T₂.1 j)] 0
      filter_upwards [hψ_tr T₂ j,
        ae_restrict_mem (isClosed_simplexFace F'.1 j).measurableSet] with x hx hfx
      exact hx.trans ((hψ_bnd_face T₂ j).2.1 rfl hj hfx))
  let err : BrokenH1Fun hmesh := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v
  have hsurf_eq :
      ∫ x in simplexFace F.1 F.2, simplexFaceBubble F.1 F.2 x * r x ^ 2 ∂μHE[d - 1] =
      (∫ x in simplexFace F.1 F.2,
        ⟪data.cellK F.1 (v.cellGrad T₁ x),
          simplexOutwardNormal F.1 F.2⟫ * g1 x ∂μHE[d - 1]) +
      (∫ x in simplexFace F'.1 F'.2,
        ⟪data.cellK F'.1 (v.cellGrad T₂ x),
          simplexOutwardNormal F'.1 F'.2⟫ * g2 x ∂μHE[d - 1]) := by
    rw [← hfeq]
    have : Fact (d - 1 ≤ d) := ⟨Nat.sub_le d 1⟩
    have h1_int : IntegrableOn (fun x ↦
        ⟪data.cellK F.1 (v.cellGrad T₁ x), simplexOutwardNormal F.1 F.2⟫ * g1 x)
        (simplexFace F.1 F.2) μHE[d - 1] :=
      integrableOn_face_continuous
        ((((data.cellK F.1).continuous.comp (dg_grad_cont v T₁)).inner continuous_const).mul
          (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hg1_mem).1.continuous)
    have h2_int : IntegrableOn (fun x ↦
        ⟪data.cellK F'.1 (v.cellGrad T₂ x), simplexOutwardNormal F'.1 F'.2⟫ * g2 x)
        (simplexFace F.1 F.2) μHE[d - 1] :=
      integrableOn_face_continuous
        ((((data.cellK F'.1).continuous.comp (dg_grad_cont v T₂)).inner continuous_const).mul
          (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hg2_mem).1.continuous)
    rw [← integral_add h1_int h2_int]
    refine setIntegral_congr_fun (isClosed_simplexFace F.1 F.2).measurableSet fun x hx ↦ ?_
    dsimp only [g1, g2]
    rw [simplexFaceBubble_eq_of_simplexFace_eq hfeq hx,
      faceNormalExtend_eqOn_simplexFace F.1 F.2 r hx,
      faceNormalExtend_eqOn_simplexFace F'.1 F'.2 r (hfeq ▸ hx),
      hneg, inner_neg_right,
      show r x = ⟪data.cellK F.1 (v.cellGrad T₁ x), simplexOutwardNormal F.1 F.2⟫ -
        ⟪data.cellK F'.1 (v.cellGrad T₂ x), simplexOutwardNormal F.1 F.2⟫ from
        inner_sub_left _ _ _]
    ring
  have hres_split : ∀ (S : {S // S ∈ mesh}) (g : Euc[d] → ℝ),
      g ∈ Module.polyFunSubmodule Euc[d] (d + p) →
      ∫ x in S.1.closedInterior, cellResidual data v S x * g x =
        (∫ x in S.1.closedInterior, data.f x * g x) -
          ∫ x in S.1.closedInterior,
            (data.μ * (v.cellPoly S : Euc[d] → ℝ) x -
              BrokenDGSpace.cellDivKGrad (data.cellK S.1) v S x) * g x := fun S g hg_mem ↦ by
    have hg_cont : Continuous g :=
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hg_mem).1.continuous
    have hf_S : MemLp data.f 2 (volume.restrict S.1.closedInterior) := by
      rw [← Measure.restrict_congr_set (ae_eq_volume_interior_closedInterior S.1)]
      exact data.hf.mono_measure (Measure.restrict_mono (hmesh.interior_subset S.2) le_rfl)
    have hfg : IntegrableOn (fun x ↦ data.f x * g x) S.1.closedInterior :=
      hf_S.integrable_mul (memLp_closedInterior_continuous hg_cont)
    have hvg : IntegrableOn (fun x ↦ (data.μ * (v.cellPoly S : Euc[d] → ℝ) x -
        BrokenDGSpace.cellDivKGrad (data.cellK S.1) v S x) * g x) S.1.closedInterior :=
      integrableOn_closedInterior_continuous
        ((((continuous_const.mul (dg_poly_cont v S)).sub
          (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
            (cellDivKGrad_mem_polyFunSubmodule (data.cellK S.1) v S)).1.continuous)).mul
          hg_cont)
    rw [← integral_sub hfg hvg]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change (data.f x + BrokenDGSpace.cellDivKGrad (data.cellK S.1) v S x -
      data.μ * (v.cellPoly S : Euc[d] → ℝ) x) * g x = _
    ring
  have hweak' := hweak
  rw [hlhs_split, hrhs_split] at hweak'
  have hibp1 := hv_ibp1; have hibp2 := hv_ibp2
  have hd1 := etaJ_err_diff data hmesh u v T₁ hg1_mem
  have hd2 := etaJ_err_diff data hmesh u v T₂ hg2_mem
  have hr1 := hres_split T₁ g1 hg1_mem; have hr2 := hres_split T₂ g2 hg2_mem
  dsimp only [T₁, T₂] at hsurf_eq hibp1 hibp2 hd1 hd2 hr1 hr2 hweak'
  dsimp only [T₁, T₂]
  exact etaJ_face_id_alg hsurf_eq hweak' hibp1 hibp2 hd1 hd2 hr1 hr2

private lemma etaJ_single_facet_bound (d p : ℕ) [NeZero d] (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q), IsFaceToFaceMesh mesh →
      {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))} →
      (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) →
      (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) →
      {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} → IsWeakSolution data hmesh hpart u →
      (v : BrokenDGSpace hmesh p) → (T : {S // S ∈ mesh}) →
      {F : MeshSimplex[d] × Fin (d + 1)} → (hF : F ∈ interiorMeshFacets Ω mesh) →
      cellDiam T.1 ≤ (σ / 2) * faceDiam F →
      let F' := hmesh.interiorPartner F
      let T₁ : {S // S ∈ mesh} := ⟨F.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
      let T₂ : {S // S ∈ mesh} :=
        ⟨F'.1, (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩
      alpha3Cell data T.1 ^ 2 * ∫ x in simplexFace F.1 F.2,
          ⟪data.cellK F.1 (v.cellGrad T₁ x) - data.cellK F'.1 (v.cellGrad T₂ x),
            simplexOutwardNormal F.1 F.2⟫ ^ 2 ∂μHE[d - 1] ≤
        C * data.chiK hmesh *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          ((cellEnergyNormSq data hmesh T₁
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v) +
              dataOscCellSq data hmesh p T₁) +
            (cellEnergyNormSq data hmesh T₂
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v) +
              dataOscCellSq data hmesh p T₂)) := by
  obtain ⟨c_f, hcf_pos, hcf⟩ := exists_faceBubble_l2_coercive d p
  obtain ⟨C_f, hCf_pos, hCf⟩ := exists_faceBubble_bulk_bound d p σ
  obtain ⟨C_r, hCr_pos, hCr⟩ := alpha1_cellResidual_sq_le d p σ
  let C_geom : ℝ := (C_f / c_f) ^ 2 * (2 * Real.sqrt (2 * σ) + 1) ^ 2 * 16 * max 1 C_r
  refine ⟨C_geom, by positivity, fun {Ω mesh Q} hmesh hface {Γ_D Γ_N} hpart data {u} hu v T
      {F} hF hTF ↦ ?_⟩
  let F' := hmesh.interiorPartner F
  have hF' := (hmesh.interiorPartner_spec hF).1
  have hfeq : simplexFace F.1 F.2 = simplexFace F'.1 F'.2 := (hmesh.interiorPartner_spec hF).2.1
  let T₁ : {S // S ∈ mesh} := ⟨F.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
  let T₂ : {S // S ∈ mesh} := ⟨F'.1, (mem_interiorMeshFacets_iff.mp hF').1⟩
  let r : Euc[d] → ℝ := fun x ↦
    ⟪data.cellK F.1 (v.cellGrad T₁ x) - data.cellK F'.1 (v.cellGrad T₂ x),
      simplexOutwardNormal F.1 F.2⟫
  have hr_mem : r ∈ Module.polyFunSubmodule Euc[d] p := etaJ_r_mem data hmesh v hF
  let g1 : Euc[d] → ℝ :=
    fun x ↦ simplexFaceBubble F.1 F.2 x * faceNormalExtend F.1 F.2 r x
  let g2 : Euc[d] → ℝ :=
    fun x ↦ simplexFaceBubble F'.1 F'.2 x * faceNormalExtend F'.1 F'.2 r x
  let err : BrokenH1Fun hmesh := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v
  have hface_id := etaJ_face_identity hmesh hface hpart data hu v hF
  dsimp only at hface_id
  have hcoerc := hcf F.1 F.2 r hr_mem
  have hpair1 := cell_faceBubble_pairing_le data hmesh v err T T₁ F hTF
    (Metric.diam_mono (fun _ h ↦ h.1) (isCompact_closedInterior F.1).isBounded)
    hCf_pos hCr_pos (fun hS i r hr ↦ hCf (hmesh.isShapeRegularSimplex hS) i r hr)
    (hCr hmesh hpart data hu v T₁) F.2 hr_mem
  have hpair2 := cell_faceBubble_pairing_le data hmesh v err T T₂ F hTF
    (by change Metric.diam (simplexFace F.1 F.2) ≤ Metric.diam F'.1.closedInterior
        rw [hfeq]
        exact Metric.diam_mono (fun _ h ↦ h.1) (isCompact_closedInterior F'.1).isBounded)
    hCf_pos hCr_pos (fun hS i r hr ↦ hCf (hmesh.isShapeRegularSimplex hS) i r hr)
    (hCr hmesh hpart data hu v T₂) F'.2 hr_mem
  have hr_eq_face : ∫ x in simplexFace F'.1 F'.2, (r x) ^ 2 ∂μHE[d - 1] =
      ∫ x in simplexFace F.1 F.2, (r x) ^ 2 ∂μHE[d - 1] := by rw [← hfeq]
  dsimp only at hpair1 hpair2
  rw [hr_eq_face] at hpair2
  let R_norm := Real.sqrt (∫ x in simplexFace F.1 F.2, (r x) ^ 2 ∂μHE[d - 1])
  let E1 := cellEnergyNormSq data hmesh T₁ err + dataOscCellSq data hmesh p T₁
  let E2 := cellEnergyNormSq data hmesh T₂ err + dataOscCellSq data hmesh p T₂
  have hE1_nn : 0 ≤ E1 := add_nonneg (cellEnergyNormSq_nonneg data hmesh T₁ err)
    (dataOscCellSq_nonneg data hmesh p T₁)
  have hE2_nn : 0 ≤ E2 := add_nonneg (cellEnergyNormSq_nonneg data hmesh T₂ err)
    (dataOscCellSq_nonneg data hmesh p T₂)
  have ha3_nn : 0 ≤ alpha3Cell data T.1 := by
    change 0 ≤ min _ _
    exact le_min (Real.sqrt_nonneg _) (one_div_nonneg.mpr (Real.sqrt_nonneg _))
  have hcoerc_sq : c_f * R_norm ^ 2 ≤
      ∫ x in simplexFace F.1 F.2, simplexFaceBubble F.1 F.2 x * r x ^ 2 ∂μHE[d - 1] := by
    dsimp only [R_norm]
    rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hB_le : ∫ x in simplexFace F.1 F.2,
        simplexFaceBubble F.1 F.2 x * r x ^ 2 ∂μHE[d - 1] ≤
      |(∫ x in interior T₁.1.closedInterior,
          data.μ * (TauCeti.W1p.value (err.cell T₁) x * g1 x) +
            ⟪data.cellK T₁.1 (TauCeti.W1p.gradient (err.cell T₁) x), gradient g1 x⟫) -
        ∫ x in T₁.1.closedInterior, cellResidual data v T₁ x * g1 x| +
      |(∫ x in interior T₂.1.closedInterior,
          data.μ * (TauCeti.W1p.value (err.cell T₂) x * g2 x) +
            ⟪data.cellK T₂.1 (TauCeti.W1p.gradient (err.cell T₂) x), gradient g2 x⟫) -
        ∫ x in T₂.1.closedInterior, cellResidual data v T₂ x * g2 x| := by
    refine (le_abs_self _).trans ?_
    rw [hface_id, abs_neg]
    exact abs_add_le _ _
  have hLHS : alpha3Cell data T.1 ^ 2 * ∫ x in simplexFace F.1 F.2, (r x) ^ 2 ∂μHE[d - 1] =
      alpha3Cell data T.1 ^ 2 * R_norm ^ 2 := by
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  dsimp only
  change alpha3Cell data T.1 ^ 2 * ∫ x in simplexFace F.1 F.2, (r x) ^ 2 ∂μHE[d - 1] ≤ _
  rw [hLHS]
  exact (etaJ_algebraic_finish hcf_pos hCf_pos hCr_pos hmesh.two_le_σ (data.one_le_chiK hmesh)
    (div_nonneg data.hμ.le (data.kMin_pos hmesh).le) Metric.diam_nonneg ha3_nn
    (Real.sqrt_nonneg _) hE1_nn hE2_nn (abs_nonneg _) (abs_nonneg _) hcoerc_sq hB_le
    hpair1 hpair2).trans_eq (by dsimp only [C_geom, E1, E2])

/-- Local interior normal-flux jump residual efficiency bound (Eq. (4.16)):
for `d ≥ 2`, `v ∈ BrokenDGSpace hmesh p`, and `T : {S // S ∈ mesh}`,
`etaJCellSq data hmesh p v T ≤ C * χ_K * (χ_K + (μ / k_min) diam(Ω)^2) *
∑_{T' ∈ \calT_T} (‖u - v‖_{E,T'}^2 + osc_{T'}(f)^2)`. -/
theorem etaJCellSq_efficiency_arbitrary (d p : ℕ) [NeZero d] (hd : 2 ≤ d) (σ : ℝ) :
    ∃ C > (0 : ℝ), ∀ {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q), IsFaceToFaceMesh mesh →
      {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))} →
      (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N) →
      (data : ReactionDiffusionData Ω mesh Γ_D Γ_N) →
      {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} → IsWeakSolution data hmesh hpart u →
      (v : BrokenDGSpace hmesh p) → (T : {S // S ∈ mesh}) →
      etaJCellSq data hmesh p v T ≤
        C * data.chiK hmesh *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          ∑ T' ∈ cellFacePatch hmesh T,
            (cellEnergyNormSq data hmesh T'
                (w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v) +
              dataOscCellSq data hmesh p T') := by
  obtain ⟨C_J, hCJ_pos, hCJ⟩ := etaJ_single_facet_bound d p σ
  refine ⟨(d + 1 : ℝ) * C_J, by positivity,
    fun {Ω mesh Q} hmesh hface {Γ_D Γ_N} hpart data {u} hu v T ↦ ?_⟩
  classical
  let err := w1pToBrokenH1 hmesh u - brokenDGToBrokenH1 hmesh p v
  let φ : {S // S ∈ mesh} → ℝ := fun T' ↦
    cellEnergyNormSq data hmesh T' err + dataOscCellSq data hmesh p T'
  have hφ_nn : ∀ T', 0 ≤ φ T' := fun T' ↦
    add_nonneg (cellEnergyNormSq_nonneg data hmesh T' err) (dataOscCellSq_nonneg data hmesh p T')
  have hcard : (cellOrientedInteriorFacets hmesh T.1).card ≤ d + 1 := by
    let mapFace : (MeshSimplex[d] × Fin (d + 1)) → Fin (d + 1) := fun F ↦
      if F.1 = T.1 then F.2 else (hmesh.interiorPartner F).2
    refine (Finset.card_le_card_of_injOn mapFace (fun _ _ ↦ Finset.mem_univ _) ?_).trans_eq
      (Finset.card_fin _)
    intro F1 hF1 F2 hF2 hEq
    have h1 := (mem_cellOrientedInteriorFacets_iff hmesh).mp hF1
    have h2 := (mem_cellOrientedInteriorFacets_iff hmesh).mp hF2
    rcases h1.2 with h1a | h1b <;> rcases h2.2 with h2a | h2b
    · simp only [mapFace, ite_eq_left_iff.mpr fun h ↦ absurd h1a h,
        ite_eq_left_iff.mpr fun h ↦ absurd h2a h] at hEq
      exact Prod.ext (h1a.trans h2a.symm) hEq
    · have hne2 : F2.1 ≠ T.1 := fun h ↦
        interiorPartner_fst_ne hmesh (orientedInteriorFacets_subset hmesh h2.1) (h2b.trans h.symm)
      simp only [mapFace, ite_eq_left_iff.mpr fun h ↦ absurd h1a h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne2] at hEq
      have hF2' := orientedInteriorFacets_subset hmesh h2.1
      have hpeq : F1 = hmesh.interiorPartner F2 := Prod.ext (h1a.trans h2b.symm) hEq
      exfalso
      exact (mem_orientedInteriorFacets_iff_partner_notMem hmesh hF2').mp h2.1 (hpeq ▸ h1.1)
    · have hne1 : F1.1 ≠ T.1 := fun h ↦
        interiorPartner_fst_ne hmesh (orientedInteriorFacets_subset hmesh h1.1) (h1b.trans h.symm)
      simp only [mapFace, ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
        ite_eq_left_iff.mpr fun h ↦ absurd h2a h] at hEq
      have hF1' := orientedInteriorFacets_subset hmesh h1.1
      have hpeq : F2 = hmesh.interiorPartner F1 := Prod.ext (h2a.trans h1b.symm) hEq.symm
      exfalso
      exact (mem_orientedInteriorFacets_iff_partner_notMem hmesh hF1').mp h1.1 (hpeq ▸ h2.1)
    · have hne1 : F1.1 ≠ T.1 := fun h ↦
        interiorPartner_fst_ne hmesh (orientedInteriorFacets_subset hmesh h1.1) (h1b.trans h.symm)
      have hne2 : F2.1 ≠ T.1 := fun h ↦
        interiorPartner_fst_ne hmesh (orientedInteriorFacets_subset hmesh h2.1) (h2b.trans h.symm)
      simp only [mapFace, ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne2] at hEq
      have hpeq : hmesh.interiorPartner F1 = hmesh.interiorPartner F2 :=
        Prod.ext (h1b.trans h2b.symm) hEq
      have := congrArg hmesh.interiorPartner hpeq
      rwa [hmesh.interiorPartner_interiorPartner (orientedInteriorFacets_subset hmesh h1.1),
        hmesh.interiorPartner_interiorPartner (orientedInteriorFacets_subset hmesh h2.1)] at this
  have hterm : ∀ F ∈ (cellOrientedInteriorFacets hmesh T.1).attach,
      (1 / 2 : ℝ) * (alpha3Cell data T.1 ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
        ⟪data.cellK F.1.1 (v.cellGrad ⟨F.1.1, (mem_interiorMeshFacets_iff.mp
            (orientedInteriorFacets_subset hmesh
              ((mem_cellOrientedInteriorFacets_iff hmesh).mp F.2).1)).1⟩ x) -
          data.cellK (hmesh.interiorPartner F.1).1 (v.cellGrad ⟨(hmesh.interiorPartner F.1).1,
            (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec
              (orientedInteriorFacets_subset hmesh
                ((mem_cellOrientedInteriorFacets_iff hmesh).mp F.2).1)).1).1⟩ x),
          simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1]) ≤
      C_J * data.chiK hmesh *
        (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
        ∑ T' ∈ cellFacePatch hmesh T, φ T' := fun F _ ↦ by
    have hFc := (mem_cellOrientedInteriorFacets_iff hmesh).mp F.2
    have hF := orientedInteriorFacets_subset hmesh hFc.1
    have hF' := (hmesh.interiorPartner_spec hF).1
    let T₁ : {S // S ∈ mesh} := ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩
    let T₂ : {S // S ∈ mesh} :=
      ⟨(hmesh.interiorPartner F.1).1, (mem_interiorMeshFacets_iff.mp hF').1⟩
    have hTF : cellDiam T.1 ≤ (σ / 2) * faceDiam F.1 := by
      rcases hFc.2 with ha | hb
      · have hcd := cellDiam_le_shapeReg_faceDiam hd (hmesh.isShapeRegularSimplex T₁.2) F.1.2
        change cellDiam F.1.1 ≤ (σ / 2) * faceDiam F.1 at hcd
        rwa [ha] at hcd
      · have hcd := cellDiam_le_shapeReg_faceDiam hd (hmesh.isShapeRegularSimplex T₂.2)
          (hmesh.interiorPartner F.1).2
        change cellDiam (hmesh.interiorPartner F.1).1 ≤
          (σ / 2) * faceDiam (hmesh.interiorPartner F.1) at hcd
        rwa [hb, faceDiam_partner hmesh hF] at hcd
    have hbd := hCJ hmesh hface hpart data hu v T hF hTF
    have hT₁_patch : T₁ ∈ cellFacePatch hmesh T := by
      rw [mem_cellFacePatch_iff]
      rcases hFc.2 with ha | hb
      · exact Or.inl (Subtype.ext ha)
      · exact Or.inr ⟨(hmesh.interiorPartner F.1).2, F.1.2,
          (congrArg (fun S ↦ simplexFace S (hmesh.interiorPartner F.1).2) hb.symm).trans
            (hmesh.interiorPartner_spec hF).2.1.symm⟩
    have hT₂_patch : T₂ ∈ cellFacePatch hmesh T := by
      rw [mem_cellFacePatch_iff]
      rcases hFc.2 with ha | hb
      · exact Or.inr ⟨F.1.2, (hmesh.interiorPartner F.1).2,
          (congrArg (fun S ↦ simplexFace S F.1.2) ha.symm).trans
            (hmesh.interiorPartner_spec hF).2.1⟩
      · exact Or.inl (Subtype.ext hb)
    have hTne : T₁ ≠ T₂ :=
      fun h ↦ interiorPartner_fst_ne hmesh hF (congrArg Subtype.val h).symm
    have hsum_le : φ T₁ + φ T₂ ≤ ∑ T' ∈ cellFacePatch hmesh T, φ T' := by
      classical
      have h1 : φ T₁ ≤ ∑ T' ∈ (cellFacePatch hmesh T).erase T₂, φ T' :=
        Finset.single_le_sum (fun S _ ↦ hφ_nn S) (Finset.mem_erase.mpr ⟨hTne, hT₁_patch⟩)
      have h2 := Finset.add_sum_erase (cellFacePatch hmesh T) φ hT₂_patch
      linarith
    have h12 : (1 / 2 : ℝ) * (alpha3Cell data T.1 ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          ⟪data.cellK F.1.1 (v.cellGrad T₁ x) -
            data.cellK (hmesh.interiorPartner F.1).1 (v.cellGrad T₂ x),
            simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1]) ≤
        1 * (C_J * data.chiK hmesh *
          (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
          (φ T₁ + φ T₂)) :=
      mul_le_mul (by norm_num) hbd
        (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) zero_le_one
    rw [one_mul] at h12
    have hchi_nn : 0 ≤ data.chiK hmesh := zero_le_one.trans (data.one_le_chiK hmesh)
    have hM_nn : 0 ≤ data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2 :=
      add_nonneg hchi_nn
        (mul_nonneg (div_nonneg data.hμ.le (data.kMin_pos hmesh).le) (sq_nonneg _))
    exact h12.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
  have hetaJ_eq : etaJCellSq data hmesh p v T = (alpha3Cell data T.1 ^ 2 / 2) *
      ∑ F ∈ (cellOrientedInteriorFacets hmesh T.1).attach,
        let hF := orientedInteriorFacets_subset hmesh
          (Iff.mp (mem_cellOrientedInteriorFacets_iff hmesh) F.2).1
        ∫ x in simplexFace F.1.1 F.1.2,
          ⟪data.cellK F.1.1 (v.cellGrad ⟨F.1.1, (mem_interiorMeshFacets_iff.mp hF).1⟩ x) -
            data.cellK (hmesh.interiorPartner F.1).1 (v.cellGrad ⟨(hmesh.interiorPartner F.1).1,
              (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hF).1).1⟩ x),
            simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1] := rfl
  rw [hetaJ_eq, div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹, mul_assoc,
    Finset.mul_sum, Finset.mul_sum]
  calc ∑ F ∈ (cellOrientedInteriorFacets hmesh T.1).attach,
        (2 : ℝ)⁻¹ * (alpha3Cell data T.1 ^ 2 * ∫ x in simplexFace F.1.1 F.1.2,
          ⟪data.cellK F.1.1 (v.cellGrad ⟨F.1.1, (mem_interiorMeshFacets_iff.mp
              (orientedInteriorFacets_subset hmesh
                ((mem_cellOrientedInteriorFacets_iff hmesh).mp F.2).1)).1⟩ x) -
            data.cellK (hmesh.interiorPartner F.1).1 (v.cellGrad ⟨(hmesh.interiorPartner F.1).1,
              (mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec
                (orientedInteriorFacets_subset hmesh
                  ((mem_cellOrientedInteriorFacets_iff hmesh).mp F.2).1)).1).1⟩ x),
            simplexOutwardNormal F.1.1 F.1.2⟫ ^ 2 ∂μHE[d - 1])
      ≤ ∑ _ ∈ (cellOrientedInteriorFacets hmesh T.1).attach,
          (C_J * data.chiK hmesh *
            (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
            ∑ T' ∈ cellFacePatch hmesh T, φ T') :=
        Finset.sum_le_sum fun F hF ↦ by simpa [one_div] using hterm F hF
    _ = ((cellOrientedInteriorFacets hmesh T.1).card : ℝ) *
          (C_J * data.chiK hmesh *
            (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
            ∑ T' ∈ cellFacePatch hmesh T, φ T') := by
        rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
    _ ≤ (d + 1 : ℝ) *
          (C_J * data.chiK hmesh *
            (data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2) *
            ∑ T' ∈ cellFacePatch hmesh T, φ T') := by
        have hchi_nn : 0 ≤ data.chiK hmesh := zero_le_one.trans (data.one_le_chiK hmesh)
        have hM_nn : 0 ≤ data.chiK hmesh + (data.μ / data.kMin hmesh) * Metric.diam Ω ^ 2 :=
          add_nonneg hchi_nn (mul_nonneg (div_nonneg data.hμ.le (data.kMin_pos hmesh).le)
            (sq_nonneg _))
        have hS_nn : 0 ≤ ∑ T' ∈ cellFacePatch hmesh T, φ T' :=
          Finset.sum_nonneg fun T' _ ↦ hφ_nn T'
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

end InteriorFaceEfficiency

end Papers.arxiv_2611_13588
