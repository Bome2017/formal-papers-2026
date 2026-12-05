module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Fischer, Kaja Krhač, Timo Reis,
   Alexander Wierzba, "Analysis of a coupled magneto-quasistatic--mechanical model of an eddy
   current brake", arXiv:2608.05606, https://arxiv.org/abs/2608.05606. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05606.FunctionSpaces
public import TauCeti.Analysis.InnerProductSpace.GelfandTriple
import PaperLib.Analysis.Sobolev.Duality.Basic

/-!
# Magnetic Energy Space $X_B$, Finite-Dissipation Space $V_B$, and Faraday Test Space $\mathcal W$

Formalizes Section 2.3 (including Lemma `lem:finite_dissipation_representatives_unique`, the
Gelfand triple $V_B \hookrightarrow X_B \hookrightarrow V_B'$, and the Faraday test space
$\mathcal W$) and the bounded embedding $\mathcal W \toL V_B$ from Section 4.1 of
`paper_weak.tex` (`arXiv:2608.05606`). Source discrepancies: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2608_05606
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Preliminary Finite-Dissipation Class $\mathcal D_{\mathrm{fd}}$ and
Magnetic Energy Space $X_B$ -/
section MagneticEnergy
namespace BrakeGeometry
variable (g : BrakeGeometry)
/-- `g.domainOpens` inherits bounded Lipschitz regularity from `g.domain`. -/
lemma isBoundedLipschitz_domainOpens : IsBoundedLipschitzDomain (g.domainOpens : Set Euclid3) :=
  g.coe_domainOpens.symm ▸ g.isBoundedLipschitz_domain
private def l2Cast {S T : Set Euclid3} (e : S = T) : L2On S ≃ₗᵢ[ℝ] L2On T :=
  e ▸ LinearIsometryEquiv.refl ℝ (L2On S)
private def l2SurfCast {S T : Set Euclid3} (e : S = T) :
    Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure S) ≃ₗᵢ[ℝ]
      Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure T) :=
  e ▸ LinearIsometryEquiv.refl ℝ _
/-- Canonical isometry identifying `L2On g.domain` with `L2On (g.domainOpens : Set Euclid3)`. -/
def l2DomainToOpensL : L2On g.domain ≃ₗᵢ[ℝ] L2On (g.domainOpens : Set Euclid3) :=
  l2Cast g.coe_domainOpens.symm
/-- Canonical isometry identifying boundary $L^2$ on `g.domain` and on `g.domainOpens`. -/
def l2SurfToOpensL :
    Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure g.domain) ≃ₗᵢ[ℝ]
      Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure (g.domainOpens : Set Euclid3)) :=
  l2SurfCast g.coe_domainOpens.symm
/-- Underlying-function equality for `l2DomainToOpensL`. -/
lemma l2DomainToOpensL_coe_eq (u : L2On g.domain) :
    (g.l2DomainToOpensL u : Euclid3 → Euclid3) = (u : Euclid3 → Euclid3) :=
  (show ∀ {S T : Set Euclid3} (e : S = T) (v : L2On S),
    (l2Cast e v : Euclid3 → Euclid3) = (v : Euclid3 → Euclid3) by rintro S _ rfl v; rfl)
    g.coe_domainOpens.symm u
/-- Underlying-function equality for `l2DomainToOpensL.symm`. -/
lemma l2DomainToOpensL_symm_coe_eq (u : L2On (g.domainOpens : Set Euclid3)) :
    (g.l2DomainToOpensL.symm u : Euclid3 → Euclid3) = (u : Euclid3 → Euclid3) := by
  have h := g.l2DomainToOpensL_coe_eq (g.l2DomainToOpensL.symm u)
  rw [g.l2DomainToOpensL.apply_symm_apply] at h; exact h.symm
/-- Underlying-function equality for `l2SurfToOpensL`. -/
lemma l2SurfToOpensL_coe_eq
    (u : Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure g.domain)) :
    (g.l2SurfToOpensL u : Euclid3 → Euclid3) = (u : Euclid3 → Euclid3) :=
  (show ∀ {S T : Set Euclid3} (e : S = T)
      (v : Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure S)),
    (l2SurfCast e v : Euclid3 → Euclid3) = (v : Euclid3 → Euclid3) by rintro S _ rfl v; rfl)
    g.coe_domainOpens.symm u
/-- Underlying-function equality for `l2SurfToOpensL.symm`. -/
lemma l2SurfToOpensL_symm_coe_eq
    (u : Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure (g.domainOpens : Set Euclid3))) :
    (g.l2SurfToOpensL.symm u : Euclid3 → Euclid3) = (u : Euclid3 → Euclid3) := by
  have h := g.l2SurfToOpensL_coe_eq (g.l2SurfToOpensL.symm u)
  rw [g.l2SurfToOpensL.apply_symm_apply] at h; exact h.symm
/-- Value evaluation $H^1(\Omega;\mathbb{R}^3) \toL L^2(\Omega;\mathbb{R}^3)$ on `g.domain`. -/
def h1ValueDomL : TauCeti.PDE.SobolevH1Vec g.domainOpens →L[ℝ] L2On g.domain :=
  g.l2DomainToOpensL.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (sobolevH1VecValueEuclidL g.domainOpens)
/-- Evaluation formula for `h1ValueDomL`. -/
lemma h1ValueDomL_apply (u : TauCeti.PDE.SobolevH1Vec g.domainOpens) :
    g.h1ValueDomL u = g.l2DomainToOpensL.symm (sobolevH1VecValueEuclidL g.domainOpens u) := by rfl
/-- Weak curl $H^1(\Omega;\mathbb{R}^3) \toL L^2(\Omega;\mathbb{R}^3)$ on `g.domain`. -/
def h1CurlDomL : TauCeti.PDE.SobolevH1Vec g.domainOpens →L[ℝ] L2On g.domain :=
  g.l2DomainToOpensL.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (sobolevH1VecCurlL g.domainOpens)
/-- Evaluation formula for `h1CurlDomL`. -/
lemma h1CurlDomL_apply (u : TauCeti.PDE.SobolevH1Vec g.domainOpens) :
    g.h1CurlDomL u = g.l2DomainToOpensL.symm (sobolevH1VecCurlL g.domainOpens u) := by rfl
/-- Boundary trace $H^1(\Omega;\mathbb{R}^3) \toL L^2(\partial\Omega;\mathbb{R}^3)$. -/
def h1TraceSurfL :
    TauCeti.PDE.SobolevH1Vec g.domainOpens →L[ℝ]
      Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure g.domain) :=
  g.l2SurfToOpensL.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (vecEuclidFrontierTraceL (by omega) g.isBoundedLipschitz_domainOpens)
/-- Evaluation formula for `h1TraceSurfL`. -/
lemma h1TraceSurfL_apply (u : TauCeti.PDE.SobolevH1Vec g.domainOpens) :
    g.h1TraceSurfL u =
      g.l2SurfToOpensL.symm
        (vecEuclidFrontierTraceL (by omega) g.isBoundedLipschitz_domainOpens u) := by rfl
end BrakeGeometry

namespace EddyCurrentBrake
variable {m : ℕ} (b : EddyCurrentBrake m)
/-- Preliminary finite-dissipation class $\mathcal D_{\mathrm{fd}} \subset L^2(\Omega;\mathbb{R}^3)$
of fields $B$ whose $\nu B$ has an $L^2$ weak curl $c$ vanishing a.e. on $\Omega_0$ and a weak
tangential trace $h \in L^2_t(\partial\Omega)$. -/
def FiniteDissipationDomain : Submodule ℝ (L2On b.geom.domain) where
  carrier := { B | ∃ (c : L2On b.geom.domain) (h : b.TangentialL2),
    HasWeakTangentialTrace b.geom.domainOpens b.geom.isBoundedLipschitz_domainOpens
      (b.geom.l2DomainToOpensL (lpMulMatrixL b.reluctivity_posDef.memLp B))
      (b.geom.l2DomainToOpensL c) (b.geom.l2SurfToOpensL h.1) ∧
    ∀ᵐ x ∂volume.restrict b.geom.nonconducting, c x = 0 }
  zero_mem' := ⟨0, 0, by
    simpa only [Submodule.coe_zero, map_zero] using HasWeakTangentialTrace.zero,
    Filter.Eventually.mono
      (ae_mono (Measure.restrict_mono b.geom.nonconducting_subset_domain le_rfl)
        (Lp.coeFn_zero Euclid3 2 (volume.restrict b.geom.domain)))
      fun _ hx ↦ by simpa [Pi.zero_apply] using hx⟩
  add_mem' := fun {B₁ B₂} ⟨c₁, h₁, ht₁, hz₁⟩ ⟨c₂, h₂, ht₂, hz₂⟩ ↦
    ⟨c₁ + c₂, h₁ + h₂, by simpa only [map_add, Submodule.coe_add] using ht₁.add ht₂, by
      filter_upwards [ae_mono (Measure.restrict_mono b.geom.nonconducting_subset_domain le_rfl)
        (Lp.coeFn_add c₁ c₂), hz₁, hz₂] with _ hadd h1 h2
      rw [hadd, Pi.add_apply, h1, h2, add_zero]⟩
  smul_mem' := fun r {B} ⟨c, h, ht, hz⟩ ↦
    ⟨r • c, r • h, by simpa only [map_smul, SetLike.val_smul] using ht.smul r, by
      filter_upwards [ae_mono (Measure.restrict_mono b.geom.nonconducting_subset_domain le_rfl)
        (Lp.coeFn_smul r c), hz] with _ hsm hc; rw [hsm, Pi.smul_apply, hc, smul_zero]⟩
/-- Distributional characterization of membership in $\mathcal D_{\mathrm{fd}}$:
a.e. vanishing of $\mathrm{curl}(\nu B)$ on $\Omega_0$ is equivalent to
$\int_{\Omega_0} \langle \nu B, \mathrm{curl}\,\Phi \rangle = 0$ for all
$\Phi \in C_c^\infty(\Omega_0; \mathbb{R}^3)$. -/
theorem mem_finiteDissipationDomain_iff_distributional (B : L2On b.geom.domain) :
    B ∈ b.FiniteDissipationDomain ↔
      ∃ (c : L2On b.geom.domain) (h : b.TangentialL2),
        HasWeakTangentialTrace b.geom.domainOpens b.geom.isBoundedLipschitz_domainOpens
          (b.geom.l2DomainToOpensL (lpMulMatrixL b.reluctivity_posDef.memLp B))
          (b.geom.l2DomainToOpensL c) (b.geom.l2SurfToOpensL h.1) ∧
        ∀ Φ : Euclid3 → Euclid3, IsSmoothCompactRealVec3TestOn b.geom.nonconducting Φ →
          ∫ x in b.geom.nonconducting,
            ⟪(lpMulMatrixL b.reluctivity_posDef.memLp B : Euclid3 → Euclid3) x,
              classicalCurlReal Φ x⟫_ℝ = 0 := by
  have hsub : b.geom.nonconducting ⊆ (b.geom.domainOpens : Set Euclid3) :=
    b.geom.coe_domainOpens.symm ▸ b.geom.nonconducting_subset_domain
  refine ⟨fun ⟨c, h, ht, hz⟩ ↦ ⟨c, h, ht, ?_⟩, fun ⟨c, h, ht, hd⟩ ↦ ⟨c, h, ht, ?_⟩⟩
  · have hiff := hasRealWeakCurlOn_zero_iff_ae_zero ht.hasRealWeakCurlOn
      b.geom.isOpen_nonconducting hsub
    rw [b.geom.l2DomainToOpensL_coe_eq, b.geom.l2DomainToOpensL_coe_eq] at hiff; exact hiff.mpr hz
  · have hiff := hasRealWeakCurlOn_zero_iff_ae_zero ht.hasRealWeakCurlOn
      b.geom.isOpen_nonconducting hsub
    rw [b.geom.l2DomainToOpensL_coe_eq, b.geom.l2DomainToOpensL_coe_eq] at hiff; exact hiff.mp hd
private def fdCurlVal (B : b.FiniteDissipationDomain) : L2On b.geom.domain := Classical.choose B.2
private def fdTraceVal (B : b.FiniteDissipationDomain) : b.TangentialL2 :=
  Classical.choose (Classical.choose_spec B.2)
private lemma fdVal_spec (B : b.FiniteDissipationDomain) :
    HasWeakTangentialTrace b.geom.domainOpens b.geom.isBoundedLipschitz_domainOpens
      (b.geom.l2DomainToOpensL (lpMulMatrixL b.reluctivity_posDef.memLp B.1))
      (b.geom.l2DomainToOpensL (b.fdCurlVal B)) (b.geom.l2SurfToOpensL (b.fdTraceVal B).1) ∧
    ∀ᵐ x ∂volume.restrict b.geom.nonconducting, b.fdCurlVal B x = 0 :=
  Classical.choose_spec (Classical.choose_spec B.2)
/-- Linear weak-curl map $B \mapsto \mathrm{curl}(\nu B)$ on $\mathcal D_{\mathrm{fd}}$. -/
def finiteDissipationCurl : b.FiniteDissipationDomain →ₗ[ℝ] L2On b.geom.domain where
  toFun := b.fdCurlVal
  map_add' B₁ B₂ := b.geom.l2DomainToOpensL.injective <| by
    rw [map_add]; exact (b.fdVal_spec (B₁ + B₂)).1.unique_curl <| by
      simpa only [Submodule.coe_add, map_add] using (b.fdVal_spec B₁).1.add (b.fdVal_spec B₂).1
  map_smul' r B := b.geom.l2DomainToOpensL.injective <| by
    rw [RingHom.id_apply, map_smul]; exact (b.fdVal_spec (r • B)).1.unique_curl <| by
      simpa only [SetLike.val_smul, map_smul] using (b.fdVal_spec B).1.smul r
/-- Linear tangential-trace map $B \mapsto \gamma_T(\nu B)$ on $\mathcal D_{\mathrm{fd}}$. -/
def finiteDissipationTrace : b.FiniteDissipationDomain →ₗ[ℝ] b.TangentialL2 where
  toFun := b.fdTraceVal
  map_add' B₁ B₂ := Subtype.ext <| b.geom.l2SurfToOpensL.injective <| by
    rw [Submodule.coe_add, map_add]; exact (b.fdVal_spec (B₁ + B₂)).1.unique_trace <| by
      simpa only [Submodule.coe_add, map_add] using (b.fdVal_spec B₁).1.add (b.fdVal_spec B₂).1
  map_smul' r B := Subtype.ext <| b.geom.l2SurfToOpensL.injective <| by
    rw [RingHom.id_apply, SetLike.val_smul, map_smul]
    exact (b.fdVal_spec (r • B)).1.unique_trace <| by
      simpa only [SetLike.val_smul, map_smul] using (b.fdVal_spec B).1.smul r
/-- Every $B \in \mathcal D_{\mathrm{fd}}$ satisfies `HasWeakTangentialTrace`. -/
theorem finiteDissipation_hasWeakTangentialTrace (B : b.FiniteDissipationDomain) :
    HasWeakTangentialTrace b.geom.domainOpens b.geom.isBoundedLipschitz_domainOpens
      (b.geom.l2DomainToOpensL (lpMulMatrixL b.reluctivity_posDef.memLp B.1))
      (b.geom.l2DomainToOpensL (b.finiteDissipationCurl B))
      (b.geom.l2SurfToOpensL (b.finiteDissipationTrace B).1) := (b.fdVal_spec B).1
/-- For every $B \in \mathcal D_{\mathrm{fd}}$, $\mathrm{curl}(\nu B) = 0$ a.e. on $\Omega_0$. -/
theorem finiteDissipationCurl_zero_nonconducting (B : b.FiniteDissipationDomain) :
    ∀ᵐ x ∂volume.restrict b.geom.nonconducting, b.finiteDissipationCurl B x = 0 :=
  (b.fdVal_spec B).2
/-- Closed magnetic subspace $\overline{\mathcal D_{\mathrm{fd}}}$ in $L^2(\Omega;\mathbb{R}^3)$.
-/
def magneticEnergySubspace : Submodule ℝ (L2On b.geom.domain) :=
  b.FiniteDissipationDomain.topologicalClosure
lemma isClosed_magneticEnergySubspace :
    IsClosed (b.magneticEnergySubspace : Set (L2On b.geom.domain)) :=
  b.FiniteDissipationDomain.isClosed_topologicalClosure
end EddyCurrentBrake

/-- Magnetic energy Hilbert space $X_B = \overline{\mathcal D_{\mathrm{fd}}}^{L^2(\Omega)}$
with weighted inner product $\langle B, C \rangle_{X_B} = \langle \nu B, C \rangle_{L^2}$. -/
@[ext]
structure MagneticEnergySpace {m : ℕ} (b : EddyCurrentBrake m) where
  /-- Underlying $L^2(\Omega; \mathbb{R}^3)$ magnetic flux density. -/
  val : L2On b.geom.domain
  /-- Membership in the $L^2$-closure of $\mathcal D_{\mathrm{fd}}$. -/
  mem : val ∈ b.magneticEnergySubspace

namespace MagneticEnergySpace
variable {m : ℕ} {b : EddyCurrentBrake m}
instance instNormedAddCommGroupMagneticEnergySpace :
    NormedAddCommGroup (MagneticEnergySpace b) where
  add B C := ⟨B.val + C.val, b.magneticEnergySubspace.add_mem B.mem C.mem⟩
  zero := ⟨0, b.magneticEnergySubspace.zero_mem⟩
  neg B := ⟨-B.val, b.magneticEnergySubspace.neg_mem B.mem⟩
  sub B C := ⟨B.val - C.val, b.magneticEnergySubspace.sub_mem B.mem C.mem⟩
  nsmul n B := ⟨n • B.val, b.magneticEnergySubspace.nsmul_mem B.mem n⟩
  zsmul n B := ⟨n • B.val, b.magneticEnergySubspace.toAddSubgroup.zsmul_mem B.mem n⟩
  add_assoc A B C := MagneticEnergySpace.ext (add_assoc A.val B.val C.val)
  zero_add A := MagneticEnergySpace.ext (zero_add A.val)
  add_zero A := MagneticEnergySpace.ext (add_zero A.val)
  nsmul_zero A := MagneticEnergySpace.ext (zero_nsmul A.val)
  nsmul_succ n A := MagneticEnergySpace.ext (succ_nsmul A.val n)
  zsmul_zero' A := MagneticEnergySpace.ext (zero_zsmul A.val)
  zsmul_succ' n A := MagneticEnergySpace.ext (SubNegMonoid.zsmul_succ' n A.val)
  zsmul_neg' n A := MagneticEnergySpace.ext (SubNegMonoid.zsmul_neg' n A.val)
  neg_add_cancel A := MagneticEnergySpace.ext (neg_add_cancel A.val)
  add_comm A B := MagneticEnergySpace.ext (add_comm A.val B.val)
  sub_eq_add_neg A B := MagneticEnergySpace.ext (sub_eq_add_neg A.val B.val)
  norm B := ‖lpMulMatrixL b.reluctivity_posDef.uniformPosDefField_sqrt.memLp B.val‖
  dist B C :=
    dist (lpMulMatrixL b.reluctivity_posDef.uniformPosDefField_sqrt.memLp B.val)
      (lpMulMatrixL b.reluctivity_posDef.uniformPosDefField_sqrt.memLp C.val)
  dist_self B := dist_self _
  dist_comm B C := dist_comm _ _
  dist_triangle A B C := dist_triangle _ _ _
  dist_eq B C := by
    rw [dist_comm, dist_eq_norm, ← map_sub, sub_eq_add_neg, add_comm]
    rfl
  eq_of_dist_eq_zero {B C} h := by
    have hEq := eq_of_dist_eq_zero h
    exact MagneticEnergySpace.ext <|
      (lpMulMatrixEquiv b.reluctivity_posDef.uniformPosDefField_sqrt).injective <| by
        rw [lpMulMatrixEquiv_apply, lpMulMatrixEquiv_apply]; exact hEq
@[simp] lemma zero_val : (0 : MagneticEnergySpace b).val = 0 := by rfl
@[simp] lemma add_val (B C : MagneticEnergySpace b) : (B + C).val = B.val + C.val := by rfl
@[simp] lemma neg_val (B : MagneticEnergySpace b) : (-B).val = -B.val := by rfl
@[simp] lemma sub_val (B C : MagneticEnergySpace b) : (B - C).val = B.val - C.val := by rfl
instance instInnerProductSpaceMagneticEnergySpace :
    InnerProductSpace ℝ (MagneticEnergySpace b) where
  smul r B := ⟨r • B.val, b.magneticEnergySubspace.smul_mem r B.mem⟩
  one_smul A := MagneticEnergySpace.ext (one_smul ℝ A.val)
  mul_smul r s A := MagneticEnergySpace.ext (mul_smul r s A.val)
  smul_zero r := MagneticEnergySpace.ext (smul_zero r)
  smul_add r A B := MagneticEnergySpace.ext (smul_add r A.val B.val)
  add_smul r s A := MagneticEnergySpace.ext (add_smul r s A.val)
  zero_smul A := MagneticEnergySpace.ext (zero_smul ℝ A.val)
  norm_smul_le r B := by
    change ‖lpMulMatrixL b.reluctivity_posDef.uniformPosDefField_sqrt.memLp (r • B.val)‖ ≤
      ‖r‖ * ‖lpMulMatrixL b.reluctivity_posDef.uniformPosDefField_sqrt.memLp B.val‖
    rw [map_smul]; exact norm_smul_le r _
  inner B C := ⟪lpMulMatrixL b.reluctivity_posDef.memLp B.val, C.val⟫_ℝ
  norm_sq_eq_re_inner B := by
    change ‖lpMulMatrixL b.reluctivity_posDef.uniformPosDefField_sqrt.memLp B.val‖ ^ 2 =
      RCLike.re ⟪lpMulMatrixL b.reluctivity_posDef.memLp B.val, B.val⟫_ℝ
    rw [RCLike.re_to_real, lpMulMatrixL_inner_eq_norm_sqrt_sq b.reluctivity_posDef]
  conj_inner_symm B C := by
    simp only [starRingEnd_apply, star_trivial]
    rw [lpMulMatrixL_symm_inner b.reluctivity_posDef.memLp b.reluctivity_posDef.isSymm_ae,
      real_inner_comm]
  add_left B₁ B₂ C := by
    change ⟪lpMulMatrixL b.reluctivity_posDef.memLp (B₁.val + B₂.val), C.val⟫_ℝ = _
    rw [map_add, inner_add_left]
  smul_left B C r := by
    change ⟪lpMulMatrixL b.reluctivity_posDef.memLp (r • B.val), C.val⟫_ℝ = _
    simp only [map_smul, real_inner_smul_left, starRingEnd_apply, star_trivial]
@[simp] lemma smul_val (r : ℝ) (B : MagneticEnergySpace b) : (r • B).val = r • B.val := by rfl
/-- Definitional inner-product formula on $X_B$. -/
theorem inner_eq (B C : MagneticEnergySpace b) :
    ⟪B, C⟫_ℝ = ⟪lpMulMatrixL b.reluctivity_posDef.memLp B.val, C.val⟫_ℝ := by rfl
/-- Integral representation $\langle B, C \rangle_{X_B} = \int_\Omega \langle \nu B, C \rangle$. -/
theorem magneticEnergySpace_inner_eq_integral (B C : MagneticEnergySpace b) :
    ⟪B, C⟫_ℝ = ∫ ξ in b.geom.domain, ⟪matAct (b.reluctivity ξ) (B.val ξ), C.val ξ⟫_ℝ := by
  rw [inner_eq, L2.inner_def]
  exact integral_congr_ae <|
    (lpMulMatrixL_apply_ae b.reluctivity_posDef.memLp B.val).mono fun _ h ↦ by dsimp only; rw [h]
/-- Energy norm squared identity $\|B\|_{X_B}^2 = \|\nu^{1/2} B\|_{L^2(\Omega)}^2$. -/
theorem magneticEnergySpace_norm_sq (B : MagneticEnergySpace b) :
    ‖B‖ ^ 2 = ‖lpMulMatrixL b.reluctivity_posDef.uniformPosDefField_sqrt.memLp B.val‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq,
    lpMulMatrixL_inner_eq_norm_sqrt_sq b.reluctivity_posDef]
/-- Two-sided norm equivalence between $X_B$ and $L^2(\Omega; \mathbb{R}^3)$. -/
theorem exists_norm_equiv (b : EddyCurrentBrake m) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ B : MagneticEnergySpace b,
      c * ‖B.val‖ ≤ ‖B‖ ∧ ‖B‖ ≤ C * ‖B.val‖ := by
  obtain ⟨c₀, C₀, hc₀, hcC₀, hbd⟩ := b.reluctivity_posDef.exists_lp_coercive
  refine ⟨Real.sqrt c₀, Real.sqrt C₀, Real.sqrt_pos.mpr hc₀, Real.sqrt_le_sqrt hcC₀, fun B ↦ ?_⟩
  have hsq : ‖B‖ ^ 2 = ⟪lpMulMatrixL b.reluctivity_posDef.memLp B.val, B.val⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, inner_eq]
  have h2 : ⟪lpMulMatrixL b.reluctivity_posDef.memLp B.val, B.val⟫_ℝ ≤ C₀ * ‖B.val‖ ^ 2 := by
    calc ⟪lpMulMatrixL b.reluctivity_posDef.memLp B.val, B.val⟫_ℝ
        ≤ ‖lpMulMatrixL b.reluctivity_posDef.memLp B.val‖ * ‖B.val‖ := real_inner_le_norm _ _
      _ ≤ (C₀ * ‖B.val‖) * ‖B.val‖ := mul_le_mul_of_nonneg_right (hbd B.val).2 (norm_nonneg _)
      _ = C₀ * ‖B.val‖ ^ 2 := by ring
  exact ⟨by rw [← sq_le_sq₀ (by positivity) (norm_nonneg B), mul_pow, Real.sq_sqrt hc₀.le, hsq]
            exact (hbd B.val).1,
         by rw [← sq_le_sq₀ (norm_nonneg B) (by positivity), mul_pow,
                Real.sq_sqrt (hc₀.le.trans hcC₀), hsq]; exact h2⟩
/-- Bounded linear inclusion $X_B \toL L^2(\Omega; \mathbb{R}^3)$. -/
def toL2DomL (b : EddyCurrentBrake m) : MagneticEnergySpace b →L[ℝ] L2On b.geom.domain :=
  let c := Classical.choose (exists_norm_equiv b)
  let hspec := Classical.choose_spec (Classical.choose_spec (exists_norm_equiv b))
  LinearMap.mkContinuous
    { toFun := fun B ↦ B.val, map_add' := add_val, map_smul' := fun r B ↦ smul_val r B }
    c⁻¹ fun B ↦ (le_inv_mul_iff₀ hspec.1).mpr (hspec.2.2 B).1
@[simp] lemma toL2DomL_apply (b : EddyCurrentBrake m) (B : MagneticEnergySpace b) :
    toL2DomL b B = B.val := by rfl
private def toSubspaceEquiv (b : EddyCurrentBrake m) :
    MagneticEnergySpace b ≃L[ℝ] b.magneticEnergySubspace :=
  let f := (toL2DomL b).codRestrict b.magneticEnergySubspace fun B ↦ B.mem
  let C := Classical.choose (Classical.choose_spec (exists_norm_equiv b))
  let hspec := Classical.choose_spec (Classical.choose_spec (exists_norm_equiv b))
  let g : b.magneticEnergySubspace →L[ℝ] MagneticEnergySpace b :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        map_add' := fun _ _ ↦ MagneticEnergySpace.ext rfl
        map_smul' := fun _ _ ↦ MagneticEnergySpace.ext rfl } C fun x ↦ (hspec.2.2 ⟨x.1, x.2⟩).2
  ContinuousLinearEquiv.equivOfInverse f g (fun _ ↦ MagneticEnergySpace.ext rfl)
    (fun _ ↦ Subtype.ext rfl)
instance instCompleteSpaceMagneticEnergySpace : CompleteSpace (MagneticEnergySpace b) :=
  ((toSubspaceEquiv b).isUniformEmbedding.isUniformInducing.completeSpace_congr
    (toSubspaceEquiv b).surjective).mpr b.isClosed_magneticEnergySubspace.completeSpace_coe
instance instSecondCountableTopologyMagneticEnergySpace :
    SecondCountableTopology (MagneticEnergySpace b) := by
  have := secondCountableTopology_lp_euclid3 (volume.restrict b.geom.domain)
  have : SecondCountableTopology b.magneticEnergySubspace :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact (toSubspaceEquiv b).toHomeomorph.secondCountableTopology
instance instSeparableSpaceMagneticEnergySpace : SeparableSpace (MagneticEnergySpace b) :=
  inferInstance
/-- Every $B \in X_B$ satisfies $\mathrm{curl}(\nu B) = 0$ distributionally on $\Omega_0$. -/
theorem curl_reluctivity_zero_nonconducting (B : MagneticEnergySpace b)
    (Φ : Euclid3 → Euclid3) (hΦ : IsSmoothCompactRealVec3TestOn b.geom.nonconducting Φ) :
    ∫ ξ in b.geom.nonconducting,
      ⟪matAct (b.reluctivity ξ) (B.val ξ), classicalCurlReal Φ ξ⟫_ℝ = 0 := by
  let curlΦ : L2On b.geom.nonconducting :=
    (memLp_classicalCurlReal_of_isSmoothCompactRealVec3TestOn hΦ).toLp _
  let L : L2On b.geom.domain →L[ℝ] ℝ := (innerSL ℝ curlΦ).comp
    ((lpRestrictL b.geom.nonconducting_subset_domain).comp
      (lpMulMatrixL b.reluctivity_posDef.memLp))
  have hL_eq (u : L2On b.geom.domain) : L u =
      ∫ ξ in b.geom.nonconducting, ⟪matAct (b.reluctivity ξ) (u ξ), classicalCurlReal Φ ξ⟫_ℝ := by
    change ⟪curlΦ, lpRestrictL b.geom.nonconducting_subset_domain
      (lpMulMatrixL b.reluctivity_posDef.memLp u)⟫_ℝ = _
    rw [real_inner_comm, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [lpRestrictL_apply_ae b.geom.nonconducting_subset_domain
        (lpMulMatrixL b.reluctivity_posDef.memLp u),
      ae_mono (Measure.restrict_mono b.geom.nonconducting_subset_domain le_rfl)
        (lpMulMatrixL_apply_ae b.reluctivity_posDef.memLp u),
      (memLp_classicalCurlReal_of_isSmoothCompactRealVec3TestOn hΦ).coeFn_toLp]
      with _ h1 h2 h3; rw [h1, h2, h3]
  have hL_fd : (b.FiniteDissipationDomain : Set (L2On b.geom.domain)) ⊆ L ⁻¹' {0} := by
    intro u hu; change L u = 0; rw [hL_eq u]
    obtain ⟨_, _, _, hdist⟩ := (b.mem_finiteDissipationDomain_iff_distributional u).mp hu
    rw [← hdist Φ hΦ]; refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono b.geom.nonconducting_subset_domain le_rfl)
      (lpMulMatrixL_apply_ae b.reluctivity_posDef.memLp u)] with _ hx; rw [hx]
  rw [← hL_eq B.val]
  exact closure_minimal hL_fd (isClosed_singleton.preimage L.continuous)
    (b.FiniteDissipationDomain.topologicalClosure_coe ▸ B.mem)
end MagneticEnergySpace
end MagneticEnergy

/-! ### 2. Finite-Dissipation Space $V_B$, Lemma `lem:finite_dissipation_representatives_unique`,
and Gelfand Triple $V_B \hookrightarrow X_B \hookrightarrow V_B'$ -/
section FiniteDissipationSpaceSection
/-- Dissipation output Hilbert space
$Y = L^2(\Omega_{\mathrm c}; \mathbb{R}^3) \times L^2_t(\partial\Omega, \zeta\,\mathrm{d}S)$. -/
abbrev DissipationOutputSpace {m : ℕ} (b : EddyCurrentBrake m) :=
  WithLp 2 (L2On b.geom.conducting × b.WeightedTangentialL2)
/-- Ambient product Hilbert space $X_B \times Y$. -/
abbrev FiniteDissipationAmbient {m : ℕ} (b : EddyCurrentBrake m) :=
  WithLp 2 (MagneticEnergySpace b × DissipationOutputSpace b)

namespace EddyCurrentBrake
variable {m : ℕ} (b : EddyCurrentBrake m)
/-- Linear embedding $\mathcal D_{\mathrm{fd}} \to X_B \times Y$ mapping
$B \mapsto (B, \sigma^{-1/2}\mathrm{curl}(\nu B)|_{\Omega_{\mathrm c}}, \gamma_T(\nu B))$. -/
def finiteDissipationTripleMap : b.FiniteDissipationDomain →ₗ[ℝ] FiniteDissipationAmbient b where
  toFun B := WithLp.toLp 2 (⟨B.1, b.FiniteDissipationDomain.le_topologicalClosure B.2⟩,
    WithLp.toLp 2 (lpMulMatrixL b.conductivityInvSqrt_posDef.memLp
      (lpRestrictL b.geom.conducting_subset_domain (b.finiteDissipationCurl B)),
      b.tangentialToWeightedL (b.finiteDissipationTrace B)))
  map_add' B₁ B₂ := by
    apply WithLp.ofLp_injective 2; ext1
    · exact MagneticEnergySpace.ext rfl
    · apply WithLp.ofLp_injective 2; ext1 <;> simp [map_add]
  map_smul' r B := by
    apply WithLp.ofLp_injective 2; ext1
    · exact MagneticEnergySpace.ext rfl
    · apply WithLp.ofLp_injective 2; ext1 <;> simp [map_smul]
/-- Pre-Hilbert image $\mathcal V_B^0 \subseteq X_B \times Y$ of $\mathcal D_{\mathrm{fd}}$. -/
def finiteDissipationPreSpace : Submodule ℝ (FiniteDissipationAmbient b) :=
  LinearMap.range b.finiteDissipationTripleMap
/-- Definitional characterization of `finiteDissipationPreSpace`. -/
lemma finiteDissipationPreSpace_def :
    b.finiteDissipationPreSpace = LinearMap.range b.finiteDissipationTripleMap := by rfl
/-- Field component of `finiteDissipationTripleMap B`. -/
lemma finiteDissipationTripleMap_field_val (B : b.FiniteDissipationDomain) :
    ((b.finiteDissipationTripleMap B).ofLp.1).val = B.1 := by rfl
/-- Current component of `finiteDissipationTripleMap B`. -/
lemma finiteDissipationTripleMap_current (B : b.FiniteDissipationDomain) :
    (b.finiteDissipationTripleMap B).ofLp.2.ofLp.1 =
      lpMulMatrixL b.conductivityInvSqrt_posDef.memLp
        (lpRestrictL b.geom.conducting_subset_domain (b.finiteDissipationCurl B)) := by rfl
/-- Boundary-field component of `finiteDissipationTripleMap B`. -/
lemma finiteDissipationTripleMap_bdryField (B : b.FiniteDissipationDomain) :
    (b.finiteDissipationTripleMap B).ofLp.2.ofLp.2 =
      b.tangentialToWeightedL (b.finiteDissipationTrace B) := by rfl
end EddyCurrentBrake

/-- Finite-dissipation Hilbert space $V_B = \overline{\mathcal V_B^0} \subseteq X_B \times Y$. -/
@[ext]
structure FiniteDissipationSpace {m : ℕ} (b : EddyCurrentBrake m) where
  /-- Underlying triple $(B, q, h)$ in $X_B \times Y$. -/
  val : FiniteDissipationAmbient b
  /-- Membership in the closure of $\mathcal V_B^0$. -/
  mem : val ∈ b.finiteDissipationPreSpace.topologicalClosure

namespace FiniteDissipationSpace
variable {m : ℕ} (b : EddyCurrentBrake m)
instance instNormedAddCommGroupFiniteDissipationSpace :
    NormedAddCommGroup (FiniteDissipationSpace b) where
  add u v := ⟨u.val + v.val, b.finiteDissipationPreSpace.topologicalClosure.add_mem u.mem v.mem⟩
  zero := ⟨0, b.finiteDissipationPreSpace.topologicalClosure.zero_mem⟩
  neg u := ⟨-u.val, b.finiteDissipationPreSpace.topologicalClosure.neg_mem u.mem⟩
  sub u v := ⟨u.val - v.val, b.finiteDissipationPreSpace.topologicalClosure.sub_mem u.mem v.mem⟩
  nsmul n u := ⟨n • u.val, b.finiteDissipationPreSpace.topologicalClosure.nsmul_mem u.mem n⟩
  zsmul n u :=
    ⟨n • u.val, b.finiteDissipationPreSpace.topologicalClosure.toAddSubgroup.zsmul_mem u.mem n⟩
  add_assoc u v w := FiniteDissipationSpace.ext (add_assoc u.val v.val w.val)
  zero_add u := FiniteDissipationSpace.ext (zero_add u.val)
  add_zero u := FiniteDissipationSpace.ext (add_zero u.val)
  nsmul_zero u := FiniteDissipationSpace.ext (zero_nsmul u.val)
  nsmul_succ n u := FiniteDissipationSpace.ext (succ_nsmul u.val n)
  zsmul_zero' u := FiniteDissipationSpace.ext (zero_zsmul u.val)
  zsmul_succ' n u := FiniteDissipationSpace.ext (SubNegMonoid.zsmul_succ' n u.val)
  zsmul_neg' n u := FiniteDissipationSpace.ext (SubNegMonoid.zsmul_neg' n u.val)
  neg_add_cancel u := FiniteDissipationSpace.ext (neg_add_cancel u.val)
  add_comm u v := FiniteDissipationSpace.ext (add_comm u.val v.val)
  sub_eq_add_neg u v := FiniteDissipationSpace.ext (sub_eq_add_neg u.val v.val)
  norm u := ‖u.val‖
  dist u v := dist u.val v.val
  dist_self u := dist_self u.val
  dist_comm u v := dist_comm u.val v.val
  dist_triangle u v w := dist_triangle u.val v.val w.val
  dist_eq u v := by
    rw [dist_comm, dist_eq_norm, sub_eq_add_neg, add_comm]
    rfl
  eq_of_dist_eq_zero {u v} h := FiniteDissipationSpace.ext (eq_of_dist_eq_zero h)
@[simp] lemma zero_val : (0 : FiniteDissipationSpace b).val = 0 := by rfl
@[simp] lemma add_val (u v : FiniteDissipationSpace b) : (u + v).val = u.val + v.val := by rfl
@[simp] lemma neg_val (u : FiniteDissipationSpace b) : (-u).val = -u.val := by rfl
@[simp] lemma sub_val (u v : FiniteDissipationSpace b) : (u - v).val = u.val - v.val := by rfl
instance instInnerProductSpaceFiniteDissipationSpace :
    InnerProductSpace ℝ (FiniteDissipationSpace b) where
  smul r u := ⟨r • u.val, b.finiteDissipationPreSpace.topologicalClosure.smul_mem r u.mem⟩
  one_smul u := FiniteDissipationSpace.ext (one_smul ℝ u.val)
  mul_smul r s u := FiniteDissipationSpace.ext (mul_smul r s u.val)
  smul_zero r := FiniteDissipationSpace.ext (smul_zero r)
  smul_add r u v := FiniteDissipationSpace.ext (smul_add r u.val v.val)
  add_smul r s u := FiniteDissipationSpace.ext (add_smul r s u.val)
  zero_smul u := FiniteDissipationSpace.ext (zero_smul ℝ u.val)
  norm_smul_le r u := norm_smul_le r u.val
  inner u v := ⟪u.val, v.val⟫_ℝ
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner (𝕜 := ℝ) u.val
  conj_inner_symm u v := by simp only [starRingEnd_apply, star_trivial, real_inner_comm]
  add_left u v w := inner_add_left u.val v.val w.val
  smul_left u v r := inner_smul_left u.val v.val r
@[simp] lemma smul_val (r : ℝ) (u : FiniteDissipationSpace b) : (r • u).val = r • u.val := by rfl
private def toAmbientLI : FiniteDissipationSpace b →ₗᵢ[ℝ] FiniteDissipationAmbient b where
  toFun u := u.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl
/-- Canonical isometric inclusion $V_B \toL X_B \times Y$. -/
def toAmbientL : FiniteDissipationSpace b →L[ℝ] FiniteDissipationAmbient b :=
  (toAmbientLI b).toContinuousLinearMap
@[simp] lemma toAmbientL_apply (u : FiniteDissipationSpace b) : toAmbientL b u = u.val := by rfl
private def toClosureEquiv :
    FiniteDissipationSpace b ≃ₗᵢ[ℝ] b.finiteDissipationPreSpace.topologicalClosure where
  toFun u := ⟨u.val, u.mem⟩
  invFun u := ⟨u.1, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl
instance instCompleteSpaceFiniteDissipationSpace : CompleteSpace (FiniteDissipationSpace b) :=
  ((toClosureEquiv b).isometry.isUniformInducing.completeSpace_congr
    (toClosureEquiv b).surjective).mpr
    b.finiteDissipationPreSpace.isClosed_topologicalClosure.completeSpace_coe
instance instSecondCountableTopologyFiniteDissipationSpace :
    SecondCountableTopology (FiniteDissipationSpace b) := by
  have := secondCountableTopology_lp_euclid3 (volume.restrict b.geom.conducting)
  have : SecondCountableTopology (DissipationOutputSpace b) :=
    (WithLp.homeomorphProd 2 (L2On b.geom.conducting)
      b.WeightedTangentialL2).secondCountableTopology
  have : SecondCountableTopology (FiniteDissipationAmbient b) :=
    (WithLp.homeomorphProd 2 (MagneticEnergySpace b)
      (DissipationOutputSpace b)).secondCountableTopology
  exact (toAmbientLI b).isometry.isUniformInducing.isInducing.secondCountableTopology
instance instSeparableSpaceFiniteDissipationSpace : SeparableSpace (FiniteDissipationSpace b) :=
  inferInstance
private def ambientFieldL : FiniteDissipationAmbient b →L[ℝ] MagneticEnergySpace b :=
  (ContinuousLinearMap.fst ℝ (MagneticEnergySpace b) (DissipationOutputSpace b)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (MagneticEnergySpace b)
      (DissipationOutputSpace b)).toContinuousLinearMap
private def ambientOutputL : FiniteDissipationAmbient b →L[ℝ] DissipationOutputSpace b :=
  (ContinuousLinearMap.snd ℝ (MagneticEnergySpace b) (DissipationOutputSpace b)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (MagneticEnergySpace b)
      (DissipationOutputSpace b)).toContinuousLinearMap
private def ambientCurrentL : FiniteDissipationAmbient b →L[ℝ] L2On b.geom.conducting :=
  (ContinuousLinearMap.fst ℝ (L2On b.geom.conducting) b.WeightedTangentialL2).comp <|
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L2On b.geom.conducting)
      b.WeightedTangentialL2).toContinuousLinearMap.comp (ambientOutputL b)
private def ambientBdryFieldL : FiniteDissipationAmbient b →L[ℝ] b.WeightedTangentialL2 :=
  (ContinuousLinearMap.snd ℝ (L2On b.geom.conducting) b.WeightedTangentialL2).comp <|
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L2On b.geom.conducting)
      b.WeightedTangentialL2).toContinuousLinearMap.comp (ambientOutputL b)
/-- Bounded linear projection $V_B \toL X_B$ onto the magnetic flux density. -/
def fieldL : FiniteDissipationSpace b →L[ℝ] MagneticEnergySpace b :=
  (ambientFieldL b).comp (toAmbientL b)
/-- Bounded linear projection $V_B \toL Y$ onto the dissipation output pair $(q, h)$. -/
def outputL : FiniteDissipationSpace b →L[ℝ] DissipationOutputSpace b :=
  (ambientOutputL b).comp (toAmbientL b)
/-- Bounded linear projection $V_B \toL L^2(\Omega_{\mathrm c};\mathbb{R}^3)$ onto the
scaled eddy-current representative $q = \sigma^{-1/2}\mathrm{curl}(\nu B)|_{\Omega_{\mathrm c}}$. -/
def currentL : FiniteDissipationSpace b →L[ℝ] L2On b.geom.conducting :=
  (ambientCurrentL b).comp (toAmbientL b)
/-- Bounded linear projection $V_B \toL L^2_t(\partial\Omega, \zeta\,\mathrm{d}S)$ onto the
boundary tangential field representative $h = \gamma_T(\nu B)$. -/
def bdryFieldL : FiniteDissipationSpace b →L[ℝ] b.WeightedTangentialL2 :=
  (ambientBdryFieldL b).comp (toAmbientL b)
/-- Underlying pair decomposition of an element of $V_B$. -/
lemma ofLp_val (B : FiniteDissipationSpace b) : B.val.ofLp = (fieldL b B, outputL b B) := by rfl
/-- Component pair decomposition of `outputL b B`. -/
lemma outputL_ofLp (B : FiniteDissipationSpace b) :
    (outputL b B).ofLp = (currentL b B, bdryFieldL b B) := by rfl
/-- Inner-product decomposition of `outputL` into current and boundary components. -/
theorem outputL_inner_eq (B C : FiniteDissipationSpace b) :
    ⟪outputL b B, outputL b C⟫_ℝ =
      ⟪currentL b B, currentL b C⟫_ℝ + ⟪bdryFieldL b B, bdryFieldL b C⟫_ℝ :=
  WithLp.prod_inner_apply (outputL b B) (outputL b C)
/-- Squared-norm decomposition of `outputL` into current and boundary components. -/
theorem outputL_norm_sq_eq (B : FiniteDissipationSpace b) :
    ‖outputL b B‖ ^ 2 = ‖currentL b B‖ ^ 2 + ‖bdryFieldL b B‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]; exact outputL_inner_eq b B B
/-- Extensionality for `FiniteDissipationSpace` via `fieldL` and `outputL`. -/
theorem ext_field_output {B C : FiniteDissipationSpace b} (h1 : fieldL b B = fieldL b C)
    (h2 : outputL b B = outputL b C) : B = C :=
  FiniteDissipationSpace.ext <| WithLp.ofLp_injective 2 <| Prod.ext h1 h2
private lemma ambient_inner_eq (x y : FiniteDissipationAmbient b) :
    ⟪x, y⟫_ℝ = ⟪ambientFieldL b x, ambientFieldL b y⟫_ℝ +
      ⟪ambientCurrentL b x, ambientCurrentL b y⟫_ℝ +
      ⟪ambientBdryFieldL b x, ambientBdryFieldL b y⟫_ℝ := by
  have h1 : ⟪x, y⟫_ℝ = ⟪x.ofLp.1, y.ofLp.1⟫_ℝ + ⟪x.ofLp.2, y.ofLp.2⟫_ℝ :=
    WithLp.prod_inner_apply x y
  have h2 : ⟪x.ofLp.2, y.ofLp.2⟫_ℝ =
      ⟪x.ofLp.2.ofLp.1, y.ofLp.2.ofLp.1⟫_ℝ + ⟪x.ofLp.2.ofLp.2, y.ofLp.2.ofLp.2⟫_ℝ :=
    WithLp.prod_inner_apply x.ofLp.2 y.ofLp.2
  rw [h1, h2, ← add_assoc]; rfl
/-- Exact inner-product decomposition on $V_B$. -/
theorem inner_eq (B C : FiniteDissipationSpace b) :
    ⟪B, C⟫_ℝ = ⟪fieldL b B, fieldL b C⟫_ℝ + ⟪currentL b B, currentL b C⟫_ℝ +
      ⟪bdryFieldL b B, bdryFieldL b C⟫_ℝ := ambient_inner_eq b B.val C.val
/-- Exact squared-norm decomposition on $V_B$. -/
theorem norm_sq_eq (B : FiniteDissipationSpace b) :
    ‖B‖ ^ 2 = ‖fieldL b B‖ ^ 2 + ‖currentL b B‖ ^ 2 + ‖bdryFieldL b B‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]; exact inner_eq b B B
/-- The canonical embedding `fieldL : V_B →L X_B` is a contraction. -/
theorem norm_fieldL_le : ‖fieldL b‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq b B]
  nlinarith [sq_nonneg ‖currentL b B‖, sq_nonneg ‖bdryFieldL b B‖]
end FiniteDissipationSpace

private lemma conductivitySqrt_mul_invSqrt_L2 {m : ℕ} (b : EddyCurrentBrake m)
    (v : L2On b.geom.conducting) :
    lpMulMatrixL b.conductivitySqrt_posDef.memLp
      (lpMulMatrixL b.conductivityInvSqrt_posDef.memLp v) = v := by
  have h1 : lpMulMatrixL b.conductivityInvSqrt_posDef.memLp v =
      (lpMulMatrixEquiv b.conductivitySqrt_posDef).symm v := by
    rw [lpMulMatrixEquiv_symm_apply]
    exact congrFun (congrArg DFunLike.coe <|
      lpMulMatrixL_congr_ae b.conductivityInvSqrt_posDef.memLp b.conductivitySqrt_posDef.memLp_inv
        (Eventually.of_forall fun _ ↦ b.conductivityInvSqrt_def _)) v
  rw [h1, ← lpMulMatrixEquiv_apply b.conductivitySqrt_posDef]
  exact (lpMulMatrixEquiv b.conductivitySqrt_posDef).apply_symm_apply v

private lemma tendsto_inner_left_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : ℕ → E} {x y : E} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n ↦ ⟪u n, y⟫_ℝ) atTop (𝓝 ⟪x, y⟫_ℝ) := by
  have ht : Tendsto (fun n ↦ ⟪y, u n⟫_ℝ) atTop (𝓝 ⟪y, x⟫_ℝ) :=
    ((innerSL ℝ y).continuous.tendsto x).comp hu
  rw [real_inner_comm x y] at ht; exact ht.congr fun n ↦ real_inner_comm (u n) y

private lemma fd_reps_unique_current {m : ℕ} {b : EddyCurrentBrake m}
    {Bn : ℕ → b.FiniteDissipationDomain} {q : L2On b.geom.conducting}
    (hHn : Tendsto (fun n ↦ lpMulMatrixL b.reluctivity_posDef.memLp (Bn n).1) atTop (𝓝 0))
    (hcn_cond : Tendsto
      (fun n ↦ lpRestrictL b.geom.conducting_subset_domain (b.finiteDissipationCurl (Bn n)))
      atTop (𝓝 (lpMulMatrixL b.conductivitySqrt_posDef.memLp q))) : q = 0 := by
  let Hn (n : ℕ) := lpMulMatrixL b.reluctivity_posDef.memLp (Bn n).1
  let cn (n : ℕ) := b.finiteDissipationCurl (Bn n)
  have hsq_q_zero : lpMulMatrixL b.conductivitySqrt_posDef.memLp q = 0 := by
    have hae := ae_eq_zero_of_integral_inner_test_eq_zero b.geom.isOpen_conducting (Lp.memLp _)
      fun Φ hΦ ↦ by
        let ΦL2 : L2On b.geom.conducting := (memLp_of_isSmoothCompactRealVec3TestOn hΦ).toLp Φ
        let curlΦL2 : L2On b.geom.conducting :=
          (memLp_classicalCurlReal_of_isSmoothCompactRealVec3TestOn hΦ).toLp _
        have hI_lim := tendsto_inner_left_of_tendsto (y := ΦL2) hcn_cond
        have hI_zero : Tendsto (fun n ↦ ⟪lpRestrictL b.geom.conducting_subset_domain (cn n), ΦL2⟫_ℝ)
            atTop (𝓝 0) := by
          have hH_res : Tendsto (fun n ↦ lpRestrictL b.geom.conducting_subset_domain (Hn n))
              atTop (𝓝 0) := by
            have h0 := ((lpRestrictL b.geom.conducting_subset_domain).continuous.tendsto 0).comp hHn
            rw [map_zero] at h0; exact h0
          have hH_cond : Tendsto (fun n ↦ ⟪lpRestrictL b.geom.conducting_subset_domain (Hn n),
              curlΦL2⟫_ℝ) atTop (𝓝 0) := by
            have h0 := tendsto_inner_left_of_tendsto (y := curlΦL2) hH_res
            rw [inner_zero_left] at h0; exact h0
          refine hH_cond.congr fun n ↦ ?_
          rw [L2.inner_def, L2.inner_def]
          have hsub : b.geom.conducting ⊆ (b.geom.domainOpens : Set Euclid3) :=
            b.geom.coe_domainOpens.symm ▸ b.geom.conducting_subset_domain
          have hwc := ((b.finiteDissipation_hasWeakTangentialTrace (Bn n)).hasRealWeakCurlOn_subset
            hsub).2.2 Φ hΦ
          rw [b.geom.l2DomainToOpensL_coe_eq, b.geom.l2DomainToOpensL_coe_eq] at hwc
          calc ∫ x in b.geom.conducting,
                ⟪lpRestrictL b.geom.conducting_subset_domain (Hn n) x, curlΦL2 x⟫_ℝ
              = ∫ x in b.geom.conducting, ⟪Hn n x, classicalCurlReal Φ x⟫_ℝ := by
                refine integral_congr_ae ?_
                filter_upwards [lpRestrictL_apply_ae b.geom.conducting_subset_domain (Hn n),
                  (memLp_classicalCurlReal_of_isSmoothCompactRealVec3TestOn hΦ).coeFn_toLp]
                  with _ h1 h2; rw [h1, h2]
            _ = ∫ x in b.geom.conducting, ⟪cn n x, Φ x⟫_ℝ := hwc
            _ = ∫ x in b.geom.conducting,
                  ⟪lpRestrictL b.geom.conducting_subset_domain (cn n) x, ΦL2 x⟫_ℝ := by
                refine integral_congr_ae ?_
                filter_upwards [lpRestrictL_apply_ae b.geom.conducting_subset_domain (cn n),
                  (memLp_of_isSmoothCompactRealVec3TestOn hΦ).coeFn_toLp]
                  with _ h1 h2; rw [h1, h2]
        rw [← tendsto_nhds_unique hI_lim hI_zero, L2.inner_def]
        exact integral_congr_ae <| (memLp_of_isSmoothCompactRealVec3TestOn hΦ).coeFn_toLp.mono
          fun _ hx ↦ by dsimp only; rw [hx]
    apply Lp.ext; filter_upwards [hae, Lp.coeFn_zero Euclid3 2 _] with _ hx hz
    rw [hx, hz, Pi.zero_apply]
  exact (lpMulMatrixEquiv b.conductivitySqrt_posDef).injective <| by
    rw [lpMulMatrixEquiv_apply, hsq_q_zero, map_zero]

private lemma fd_reps_unique_bdry_cross {m : ℕ} {b : EddyCurrentBrake m}
    {Bn : ℕ → b.FiniteDissipationDomain} {h : b.WeightedTangentialL2}
    (hHn : Tendsto (fun n ↦ lpMulMatrixL b.reluctivity_posDef.memLp (Bn n).1) atTop (𝓝 0))
    (hcn_zero : Tendsto (fun n ↦ b.finiteDissipationCurl (Bn n)) atTop (𝓝 0))
    (hhn : Tendsto (fun n ↦ b.tangentialToWeightedL (b.finiteDissipationTrace (Bn n)))
      atTop (𝓝 h)) :
    ∀ᵐ y ∂b.surfaceMeasure, b.absorption y •
      vecCross ((h : Lp Euclid3 2 b.absorptionMeasure) y)
        (lipschitzOutwardNormal b.geom.domain y) = 0 := by
  let Hn (n : ℕ) := lpMulMatrixL b.reluctivity_posDef.memLp (Bn n).1
  let cn (n : ℕ) := b.finiteDissipationCurl (Bn n)
  let hn (n : ℕ) := b.finiteDissipationTrace (Bn n)
  have : IsFiniteMeasure b.surfaceMeasure := isFiniteMeasure_surfaceMeasure b.geom
  have : IsFiniteMeasure b.absorptionMeasure := b.isFiniteMeasure_absorptionMeasure
  let gCross : Euclid3 → Euclid3 := fun y ↦
    vecCross ((h : Lp Euclid3 2 b.absorptionMeasure) y) (lipschitzOutwardNormal b.geom.domain y)
  have hgCross_memLp : MemLp gCross 2 b.absorptionMeasure :=
    (Lp.memLp (h : Lp Euclid3 2 b.absorptionMeasure)).of_le
      (continuous_vecCross.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable _).prodMk
        (measurable_lipschitzOutwardNormal b.geom.domain).aestronglyMeasurable))
      (Eventually.of_forall fun y ↦ (norm_vecCross_le _ _).trans <| by
        simpa [mul_one] using mul_le_mul_of_nonneg_left
          (norm_lipschitzOutwardNormal_le_one b.geom.domain y) (norm_nonneg _))
  have hf_int : Integrable (fun y ↦ b.absorption y • gCross y) b.surfaceMeasure := by
    have hg_int : Integrable gCross
        (b.surfaceMeasure.withDensity fun y ↦ ENNReal.ofReal (b.absorption y)) := by
      rw [← b.absorptionMeasure_def]; exact hgCross_memLp.integrable one_le_two
    have hsmul := (integrable_withDensity_iff_integrable_smul₀'
      (ENNReal.measurable_ofReal.comp_aemeasurable
        b.absorption_memLp_top.aestronglyMeasurable.aemeasurable)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hg_int
    exact hsmul.congr (b.absorption_nonneg.mono fun _ hy ↦ by
      dsimp only [Function.comp_def]; rw [ENNReal.toReal_ofReal hy])
  refine ae_eq_zero_of_integral_inner_contDiff_eq_zero hf_int fun Φ hΦ_cd hΦ_cs ↦ ?_
  obtain ⟨ζ₀, hζ₀_lip, hζ₀_ae⟩ := b.absorption_lipschitz
  have hζ₀_lip' : ∃ L : ℝ≥0, LipschitzOnWith L ζ₀ (frontier (b.geom.domainOpens : Set Euclid3)) :=
    b.geom.coe_domainOpens.symm ▸ hζ₀_lip
  obtain ⟨Ψ, hΨ_tr⟩ :=
    b.geom.isBoundedLipschitz_domainOpens.exists_sobolevH1Vec_trace_smul_lipschitz
      hζ₀_lip' hΦ_cd hΦ_cs
  have hco : (b.geom.domainOpens : Set Euclid3) = b.geom.domain := b.geom.coe_domainOpens
  have hm_eq : TauCeti.PDE.euclideanSurfaceMeasure (b.geom.domainOpens : Set Euclid3) =
      b.surfaceMeasure := congrArg TauCeti.PDE.euclideanSurfaceMeasure hco
  have hΨ_abs : (vecEuclidFrontierTraceL (by omega) b.geom.isBoundedLipschitz_domainOpens Ψ :
      Euclid3 → Euclid3) =ᵐ[b.surfaceMeasure] fun y ↦ b.absorption y • Φ y := by
    have hΨ_tr' : (vecEuclidFrontierTraceL (by omega) b.geom.isBoundedLipschitz_domainOpens Ψ :
        Euclid3 → Euclid3) =ᵐ[b.surfaceMeasure] fun y ↦ ζ₀ y • Φ y := by
      rw [← hm_eq]; exact hΨ_tr
    filter_upwards [hΨ_tr', hζ₀_ae] with y hy hζ; rw [hy, hζ]
  let valΨ := b.geom.h1ValueDomL Ψ; let curlΨ := b.geom.h1CurlDomL Ψ
  have hlhs_zero : Tendsto (fun n ↦ ⟪cn n, valΨ⟫_ℝ - ⟪Hn n, curlΨ⟫_ℝ) atTop (𝓝 0) := by
    have hcL := tendsto_inner_left_of_tendsto (y := valΨ) hcn_zero
    have hHL := tendsto_inner_left_of_tendsto (y := curlΨ) hHn
    rw [inner_zero_left] at hcL hHL; simpa only [sub_self] using hcL.sub hHL
  let kFn : Euclid3 → Euclid3 := fun y ↦ vecCross (lipschitzOutwardNormal b.geom.domain y) (Φ y)
  have hk_memLp : MemLp kFn 2 b.absorptionMeasure := by
    obtain ⟨CΦ, hCΦ⟩ := hΦ_cd.continuous.bounded_above_of_compact_support hΦ_cs
    refine MemLp.of_bound (continuous_vecCross.comp_aestronglyMeasurable
      ((measurable_lipschitzOutwardNormal b.geom.domain).aestronglyMeasurable.prodMk
        hΦ_cd.continuous.aestronglyMeasurable)) CΦ
      (Eventually.of_forall fun y ↦ (norm_vecCross_le _ _).trans <|
        (mul_le_mul (norm_lipschitzOutwardNormal_le_one b.geom.domain y) (hCΦ y)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul CΦ))
  let kL2 : Lp Euclid3 2 b.absorptionMeasure := hk_memLp.toLp kFn
  have hrhs_eq (n : ℕ) : ⟪cn n, valΨ⟫_ℝ - ⟪Hn n, curlΨ⟫_ℝ =
      -⟪(b.tangentialToWeightedL (hn n) : Lp Euclid3 2 b.absorptionMeasure), kL2⟫_ℝ := by
    have hibp := (b.finiteDissipation_hasWeakTangentialTrace (Bn n)).ibp_eq Ψ
    have hlhs : ⟪cn n, valΨ⟫_ℝ - ⟪Hn n, curlΨ⟫_ℝ =
        ∫ x in (b.geom.domainOpens : Set Euclid3),
          (⟪(b.geom.l2DomainToOpensL (cn n)) x, sobolevH1VecValueEuclidL b.geom.domainOpens Ψ x⟫_ℝ -
            ⟪(b.geom.l2DomainToOpensL (Hn n)) x, sobolevH1VecCurlL b.geom.domainOpens Ψ x⟫_ℝ) := by
      rw [integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _),
        ← L2.inner_def, ← L2.inner_def]
      have hv : b.geom.l2DomainToOpensL valΨ = sobolevH1VecValueEuclidL b.geom.domainOpens Ψ :=
        b.geom.l2DomainToOpensL.apply_symm_apply _
      have hc : b.geom.l2DomainToOpensL curlΨ = sobolevH1VecCurlL b.geom.domainOpens Ψ :=
        b.geom.l2DomainToOpensL.apply_symm_apply _
      rw [← hv, b.geom.l2DomainToOpensL.inner_map_map, ← hc, b.geom.l2DomainToOpensL.inner_map_map]
    rw [hlhs, hibp]; congr 1
    have hsurf_eq : ∫ y, ⟪vecCross ((b.geom.l2SurfToOpensL (hn n).1) y)
          (lipschitzOutwardNormal (b.geom.domainOpens : Set Euclid3) y),
          vecEuclidFrontierTraceL (by omega) b.geom.isBoundedLipschitz_domainOpens Ψ y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure (b.geom.domainOpens : Set Euclid3) =
        ∫ y, b.absorption y • ⟪(hn n : Lp Euclid3 2 b.surfaceMeasure) y, kFn y⟫_ℝ
        ∂b.surfaceMeasure := by
      have htr_id : vecEuclidFrontierTraceL (by omega) b.geom.isBoundedLipschitz_domainOpens Ψ =
          b.geom.l2SurfToOpensL (b.geom.h1TraceSurfL Ψ) :=
        (b.geom.l2SurfToOpensL.apply_symm_apply _).symm
      have hn_eq : lipschitzOutwardNormal (b.geom.domainOpens : Set Euclid3) =
          lipschitzOutwardNormal b.geom.domain := congrArg lipschitzOutwardNormal hco
      rw [htr_id, b.geom.l2SurfToOpensL_coe_eq, b.geom.l2SurfToOpensL_coe_eq, hn_eq, hm_eq]
      have hΨ_abs' : (b.geom.h1TraceSurfL Ψ : Euclid3 → Euclid3) =ᵐ[b.surfaceMeasure]
          fun y ↦ b.absorption y • Φ y := by
        simpa only [htr_id, b.geom.l2SurfToOpensL_coe_eq] using hΨ_abs
      refine integral_congr_ae <| hΨ_abs'.mono fun y hy ↦ by
        dsimp only [kFn]; rw [hy, real_inner_smul_right, smul_eq_mul, ← inner_vecCross_left]
    rw [hsurf_eq, ← b.integral_absorptionMeasure_eq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [b.tangentialToWeightedL_apply_ae (hn n), hk_memLp.coeFn_toLp] with _ h1 h2
    rw [h1, h2]
  have hrhs_lim : Tendsto (fun n ↦
      -⟪(b.tangentialToWeightedL (hn n) : Lp Euclid3 2 b.absorptionMeasure), kL2⟫_ℝ)
      atTop (𝓝 (-⟪(h : Lp Euclid3 2 b.absorptionMeasure), kL2⟫_ℝ)) :=
    (tendsto_inner_left_of_tendsto (y := kL2)
      ((b.WeightedTangentialL2.subtypeL.continuous.tendsto h).comp hhn)).neg
  have hinner_zero : ⟪(h : Lp Euclid3 2 b.absorptionMeasure), kL2⟫_ℝ = 0 :=
    neg_eq_zero.mp <| (tendsto_nhds_unique (hlhs_zero.congr hrhs_eq) hrhs_lim).symm
  calc ∫ y, ⟪b.absorption y • gCross y, Φ y⟫_ℝ ∂b.surfaceMeasure
      = ∫ y, b.absorption y •
          ⟪(h : Lp Euclid3 2 b.absorptionMeasure) y, kFn y⟫_ℝ ∂b.surfaceMeasure :=
        integral_congr_ae <| Eventually.of_forall fun y ↦ by
          dsimp only [gCross, kFn]; rw [real_inner_smul_left, smul_eq_mul, ← inner_vecCross_left]
    _ = ∫ y, ⟪(h : Lp Euclid3 2 b.absorptionMeasure) y, kFn y⟫_ℝ ∂b.absorptionMeasure :=
        (b.integral_absorptionMeasure_eq _).symm
    _ = ⟪(h : Lp Euclid3 2 b.absorptionMeasure), kL2⟫_ℝ := by
        rw [L2.inner_def]
        exact integral_congr_ae <| hk_memLp.coeFn_toLp.mono fun _ hy ↦ by dsimp only; rw [hy]
    _ = 0 := hinner_zero

private lemma norm_curl_eq_restrict_conducting {m : ℕ} (b : EddyCurrentBrake m)
    (B : b.FiniteDissipationDomain) :
    ‖b.finiteDissipationCurl B‖ =
      ‖lpRestrictL b.geom.conducting_subset_domain (b.finiteDissipationCurl B)‖ := by
  have hnc : lpRestrictL b.geom.nonconducting_subset_domain (b.finiteDissipationCurl B) = 0 :=
    (lpRestrictL_eq_zero_iff_ae_zero b.geom.nonconducting_subset_domain _).mpr
      (b.finiteDissipationCurl_zero_nonconducting B)
  have hsq := norm_sq_domain_eq_add b.geom (b.finiteDissipationCurl B)
  rw [hnc, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Lemma `lem:finite_dissipation_representatives_unique`** (`paper_weak.tex`, lines 726–790):
if the magnetic flux density component of $(B, q, h) \in V_B$ vanishes in $X_B$, then $q = 0$,
$\zeta h = 0$ $\mathrm{d}S$-a.e. on $\partial\Omega$, and $h = 0$ in
$L^2_t(\partial\Omega, \zeta\,\mathrm{d}S)$. -/
theorem finite_dissipation_representatives_unique {m : ℕ} {b : EddyCurrentBrake m}
    (B : FiniteDissipationSpace b) (hB : FiniteDissipationSpace.fieldL b B = 0) :
    FiniteDissipationSpace.currentL b B = 0 ∧
    (∀ᵐ y ∂b.surfaceMeasure,
      b.absorption y •
        ((FiniteDissipationSpace.bdryFieldL b B : Lp Euclid3 2 b.absorptionMeasure) y) = 0) ∧
    FiniteDissipationSpace.bdryFieldL b B = 0 := by
  have hmem : B.val ∈ closure (b.finiteDissipationPreSpace : Set (FiniteDissipationAmbient b)) :=
    b.finiteDissipationPreSpace.topologicalClosure_coe ▸ B.mem
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hmem
  choose Bn hBn using hu_mem
  let q := FiniteDissipationSpace.currentL b B; let h := FiniteDissipationSpace.bdryFieldL b B
  have hBn_val : Tendsto (fun n ↦ (Bn n).1) atTop (𝓝 (0 : L2On b.geom.domain)) := by
    have h1 := ((MagneticEnergySpace.toL2DomL b).comp
      (FiniteDissipationSpace.ambientFieldL b)).continuous.tendsto B.val |>.comp hu_tend
    change Tendsto _ atTop (𝓝 (MagneticEnergySpace.toL2DomL b (FiniteDissipationSpace.fieldL b B)))
      at h1
    rw [hB, map_zero] at h1
    exact h1.congr fun n ↦ by dsimp [Function.comp]; rw [← hBn n]; rfl
  have hHn : Tendsto (fun n ↦ lpMulMatrixL b.reluctivity_posDef.memLp (Bn n).1) atTop (𝓝 0) := by
    have h1 := (lpMulMatrixL b.reluctivity_posDef.memLp).continuous.tendsto 0 |>.comp hBn_val
    rw [map_zero] at h1; exact h1
  have hqn : Tendsto (fun n ↦ lpMulMatrixL b.conductivityInvSqrt_posDef.memLp
      (lpRestrictL b.geom.conducting_subset_domain (b.finiteDissipationCurl (Bn n))))
      atTop (𝓝 q) := by
    have h1 := (FiniteDissipationSpace.ambientCurrentL b).continuous.tendsto B.val |>.comp hu_tend
    exact h1.congr fun n ↦ by dsimp [Function.comp]; rw [← hBn n]; rfl
  have hhn : Tendsto (fun n ↦ b.tangentialToWeightedL (b.finiteDissipationTrace (Bn n)))
      atTop (𝓝 h) := by
    have h1 := (FiniteDissipationSpace.ambientBdryFieldL b).continuous.tendsto B.val |>.comp hu_tend
    exact h1.congr fun n ↦ by dsimp [Function.comp]; rw [← hBn n]; rfl
  have hcn_cond : Tendsto
      (fun n ↦ lpRestrictL b.geom.conducting_subset_domain (b.finiteDissipationCurl (Bn n)))
      atTop (𝓝 (lpMulMatrixL b.conductivitySqrt_posDef.memLp q)) :=
    ((lpMulMatrixL b.conductivitySqrt_posDef.memLp).continuous.tendsto q |>.comp hqn).congr
      fun n ↦ conductivitySqrt_mul_invSqrt_L2 b _
  have hq0 : q = 0 := fd_reps_unique_current hHn hcn_cond
  have hcn_zero : Tendsto (fun n ↦ b.finiteDissipationCurl (Bn n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hcond0 : Tendsto (fun n ↦
        ‖lpRestrictL b.geom.conducting_subset_domain (b.finiteDissipationCurl (Bn n))‖)
        atTop (𝓝 0) := by
      rw [hq0, map_zero] at hcn_cond; exact tendsto_zero_iff_norm_tendsto_zero.mp hcn_cond
    exact hcond0.congr fun n ↦ (norm_curl_eq_restrict_conducting b (Bn n)).symm
  have hcross_zero := fd_reps_unique_bdry_cross hHn hcn_zero hhn
  have h_abs_zero : ∀ᵐ y ∂b.surfaceMeasure,
      b.absorption y • ((h : Lp Euclid3 2 b.absorptionMeasure) y) = 0 := by
    have horth_surf : ∀ᵐ y ∂b.surfaceMeasure, b.absorption y •
        ⟪(h : Lp Euclid3 2 b.absorptionMeasure) y, lipschitzOutwardNormal b.geom.domain y⟫_ℝ = 0 :=
      (b.ae_mul_absorption_eq_zero_iff _).mpr ((b.mem_weightedTangentialL2_iff h.1).mp h.2)
    filter_upwards [hcross_zero, horth_surf,
      b.geom.isBoundedLipschitz_domain.norm_lipschitzOutwardNormal_ae] with y hcr horth hn
    by_cases hζ : b.absorption y = 0
    · simp [hζ]
    · have hy0 : (h : Lp Euclid3 2 b.absorptionMeasure) y = 0 := by
        rw [← vecCross_double_right_of_orthogonal hn ((smul_eq_zero.mp horth).resolve_left hζ),
          (smul_eq_zero.mp hcr).resolve_left hζ, vecCross_zero_right]
      rw [hy0, smul_zero]
  have hh0 : h = 0 := Subtype.ext <| Lp.ext <| by
    rw [Submodule.coe_zero]
    filter_upwards [(b.ae_mul_absorption_eq_zero_iff _).mp h_abs_zero,
      Lp.coeFn_zero Euclid3 2 b.absorptionMeasure] with _ hx hz
    rw [hx, hz, Pi.zero_apply]
  exact ⟨hq0, h_abs_zero, hh0⟩

namespace FiniteDissipationSpace
variable {m : ℕ} (b : EddyCurrentBrake m)
/-- Injectivity of the canonical inclusion $V_B \toL X_B$. -/
theorem fieldL_injective : Function.Injective (fieldL b) := by
  rw [injective_iff_map_eq_zero]; intro B hB
  obtain ⟨hq, _, hh⟩ := finite_dissipation_representatives_unique B hB
  have h0 : ‖B‖ ^ 2 = 0 := by rw [norm_sq_eq b B, hB, hq, hh]; simp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
/-- The canonical inclusion $V_B \toL X_B$ has dense range in $X_B$. -/
theorem fieldL_denseRange : DenseRange (fieldL b) := by
  rw [DenseRange, dense_iff_closure_eq]; ext B; simp only [Set.mem_univ, iff_true]
  have hmem : B.val ∈ closure (b.FiniteDissipationDomain : Set (L2On b.geom.domain)) :=
    b.FiniteDissipationDomain.topologicalClosure_coe ▸ B.mem
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hmem
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun n ↦ fieldL b ⟨b.finiteDissipationTripleMap ⟨u n, hu_mem n⟩,
    b.finiteDissipationPreSpace.le_topologicalClosure ⟨⟨u n, hu_mem n⟩, rfl⟩⟩,
    fun _ ↦ ⟨_, rfl⟩, ?_⟩
  have hsub : Tendsto (fun n ↦ (⟨u n, b.FiniteDissipationDomain.le_topologicalClosure (hu_mem n)⟩ :
      b.magneticEnergySubspace)) atTop (𝓝 ⟨B.val, B.mem⟩) := tendsto_subtype_rng.mpr hu_tend
  exact ((MagneticEnergySpace.toSubspaceEquiv b).symm.continuous.tendsto _ |>.comp hsub).congr
    fun _ ↦ rfl
/-- Canonical Gelfand-triple dual embedding $X_B \toL V_B'$. -/
def gelfandEmbedL : MagneticEnergySpace b →L[ℝ] StrongDual ℝ (FiniteDissipationSpace b) :=
  (fieldL b).gelfandDual
/-- Evaluation formula for `gelfandEmbedL`. -/
theorem gelfandEmbedL_apply (x : MagneticEnergySpace b) (v : FiniteDissipationSpace b) :
    gelfandEmbedL b x v = ⟪x, fieldL b v⟫_ℝ :=
  ContinuousLinearMap.gelfandDual_apply (fieldL b) x v
/-- Injectivity of the Gelfand-triple dual embedding $X_B \hookrightarrow V_B'$. -/
theorem gelfandEmbedL_injective : Function.Injective (gelfandEmbedL b) :=
  ContinuousLinearMap.gelfandDual_injective (fieldL b) (fieldL_denseRange b)
end FiniteDissipationSpace
end FiniteDissipationSpaceSection

/-! ### 3. Faraday Test Space $\mathcal W$, Bounded Embedding $\mathcal W \toL V_B$,
and Non-Vacuity -/
section FaradayTestSpaceSection
/-- Faraday test space $\mathcal W = \{\varphi \in H^1(\Omega; \mathbb{R}^3) \mid
\mathrm{curl}\,\varphi = 0 \text{ on } \Omega_0\}$. -/
def FaradayTestSpace {m : ℕ} (b : EddyCurrentBrake m) :
    Submodule ℝ (TauCeti.PDE.SobolevH1Vec b.geom.domainOpens) :=
  LinearMap.ker
    ((lpRestrictL b.geom.nonconducting_subset_domain).comp b.geom.h1CurlDomL).toLinearMap
/-- Membership characterization for `FaradayTestSpace`. -/
@[simp] theorem mem_faradayTestSpace_iff {m : ℕ} (b : EddyCurrentBrake m)
    (φ : TauCeti.PDE.SobolevH1Vec b.geom.domainOpens) :
    φ ∈ FaradayTestSpace b ↔
      lpRestrictL b.geom.nonconducting_subset_domain (b.geom.h1CurlDomL φ) = 0 := by rfl
/-- `FaradayTestSpace b` is closed in $H^1(\Omega; \mathbb{R}^3)$. -/
theorem isClosed_faradayTestSpace {m : ℕ} (b : EddyCurrentBrake m) :
    IsClosed (FaradayTestSpace b : Set (TauCeti.PDE.SobolevH1Vec b.geom.domainOpens)) :=
  isClosed_singleton.preimage
    ((lpRestrictL b.geom.nonconducting_subset_domain).comp b.geom.h1CurlDomL).continuous
instance instCompleteSpaceFaradayTestSpace {m : ℕ} (b : EddyCurrentBrake m) :
    CompleteSpace (FaradayTestSpace b) := (isClosed_faradayTestSpace b).completeSpace_coe
instance instSecondCountableTopologyFaradayTestSpace {m : ℕ} (b : EddyCurrentBrake m) :
    SecondCountableTopology (FaradayTestSpace b) := by
  have : SecondCountableTopology (TauCeti.W1p volume b.geom.domainOpens 2) :=
    TauCeti.W1p.secondCountableTopology (by simp)
  have : SecondCountableTopology (TauCeti.PDE.SobolevH1Vec b.geom.domainOpens) :=
    (PiLp.homeomorph 2 _).secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology
instance instSeparableSpaceFaradayTestSpace {m : ℕ} (b : EddyCurrentBrake m) :
    SeparableSpace (FaradayTestSpace b) := inferInstance
private lemma faradayTest_hasWeakTangentialTrace {m : ℕ} (b : EddyCurrentBrake m)
    (φ : TauCeti.PDE.SobolevH1Vec b.geom.domainOpens) :
    HasWeakTangentialTrace b.geom.domainOpens b.geom.isBoundedLipschitz_domainOpens
      (b.geom.l2DomainToOpensL
        (lpMulMatrixL b.reluctivity_posDef.memLp
          (lpMulMatrixL b.reluctivity_posDef.uniformPosDefField_inv.memLp (b.geom.h1ValueDomL φ))))
      (b.geom.l2DomainToOpensL (b.geom.h1CurlDomL φ))
      (b.geom.l2SurfToOpensL (b.tangentialProjL (b.geom.h1TraceSurfL φ)).1) := by
  have hcomp : lpMulMatrixL b.reluctivity_posDef.memLp
      (lpMulMatrixL b.reluctivity_posDef.uniformPosDefField_inv.memLp (b.geom.h1ValueDomL φ)) =
      b.geom.h1ValueDomL φ := by
    rw [← lpMulMatrixEquiv_symm_apply b.reluctivity_posDef, ← lpMulMatrixEquiv_apply]
    exact (lpMulMatrixEquiv b.reluctivity_posDef).apply_symm_apply _
  have hval : b.geom.l2DomainToOpensL (b.geom.h1ValueDomL φ) =
      sobolevH1VecValueEuclidL b.geom.domainOpens φ := b.geom.l2DomainToOpensL.apply_symm_apply _
  have hcurl : b.geom.l2DomainToOpensL (b.geom.h1CurlDomL φ) =
      sobolevH1VecCurlL b.geom.domainOpens φ := b.geom.l2DomainToOpensL.apply_symm_apply _
  have htr : b.geom.l2SurfToOpensL (b.tangentialProjL (b.geom.h1TraceSurfL φ)).1 =
      tangentialProjOnL (b.geom.domainOpens : Set Euclid3)
        (vecEuclidFrontierTraceL (by omega) b.geom.isBoundedLipschitz_domainOpens φ) := by
    rw [b.tangentialProjL_val]
    have htr_eq : ∀ {S T : Set Euclid3} (e : S = T)
        (u : Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure T)),
        BrakeGeometry.l2SurfCast e (tangentialProjOnL S ((BrakeGeometry.l2SurfCast e).symm u)) =
          tangentialProjOnL T u := by rintro S _ rfl u; rfl
    exact htr_eq b.geom.coe_domainOpens.symm _
  rw [hcomp, hval, hcurl, htr]; exact HasWeakTangentialTrace.of_sobolevH1Vec φ
private lemma faradayTest_mem_finiteDissipationDomain {m : ℕ} (b : EddyCurrentBrake m)
    (φ : FaradayTestSpace b) :
    lpMulMatrixL b.reluctivity_posDef.uniformPosDefField_inv.memLp (b.geom.h1ValueDomL φ.1) ∈
      b.FiniteDissipationDomain :=
  ⟨b.geom.h1CurlDomL φ.1, b.tangentialProjL (b.geom.h1TraceSurfL φ.1),
    faradayTest_hasWeakTangentialTrace b φ.1,
    (lpRestrictL_eq_zero_iff_ae_zero b.geom.nonconducting_subset_domain _).mp
      ((mem_faradayTestSpace_iff b φ.1).mp φ.2)⟩
private def faradayTestToAmbientL {m : ℕ} (b : EddyCurrentBrake m) :
    FaradayTestSpace b →L[ℝ] FiniteDissipationAmbient b :=
  let toField : FaradayTestSpace b →L[ℝ] MagneticEnergySpace b :=
    (MagneticEnergySpace.toSubspaceEquiv b).symm.toContinuousLinearMap.comp <|
      ((lpMulMatrixL b.reluctivity_posDef.uniformPosDefField_inv.memLp).comp
        (b.geom.h1ValueDomL.comp (FaradayTestSpace b).subtypeL)).codRestrict
        b.magneticEnergySubspace fun φ ↦
          b.FiniteDissipationDomain.le_topologicalClosure
            (faradayTest_mem_finiteDissipationDomain b φ)
  let toCurr : FaradayTestSpace b →L[ℝ] L2On b.geom.conducting :=
    (lpMulMatrixL b.conductivityInvSqrt_posDef.memLp).comp <|
      (lpRestrictL b.geom.conducting_subset_domain).comp <|
        b.geom.h1CurlDomL.comp (FaradayTestSpace b).subtypeL
  let toBdry : FaradayTestSpace b →L[ℝ] b.WeightedTangentialL2 :=
    b.tangentialToWeightedL.comp <| b.tangentialProjL.comp <|
      b.geom.h1TraceSurfL.comp (FaradayTestSpace b).subtypeL
  let toOut : FaradayTestSpace b →L[ℝ] DissipationOutputSpace b :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L2On b.geom.conducting)
      b.WeightedTangentialL2).symm.toContinuousLinearMap.comp (toCurr.prod toBdry)
  (WithLp.prodContinuousLinearEquiv 2 ℝ (MagneticEnergySpace b)
    (DissipationOutputSpace b)).symm.toContinuousLinearMap.comp (toField.prod toOut)
private lemma faradayTestToAmbientL_eq_tripleMap {m : ℕ} (b : EddyCurrentBrake m)
    (φ : FaradayTestSpace b) :
    faradayTestToAmbientL b φ = b.finiteDissipationTripleMap
      ⟨lpMulMatrixL b.reluctivity_posDef.uniformPosDefField_inv.memLp (b.geom.h1ValueDomL φ.1),
       faradayTest_mem_finiteDissipationDomain b φ⟩ := by
  let Bφ : b.FiniteDissipationDomain :=
    ⟨lpMulMatrixL b.reluctivity_posDef.uniformPosDefField_inv.memLp (b.geom.h1ValueDomL φ.1),
     faradayTest_mem_finiteDissipationDomain b φ⟩
  have hwt1 := b.finiteDissipation_hasWeakTangentialTrace Bφ
  have hwt2 := faradayTest_hasWeakTangentialTrace b φ.1
  have hcurl : b.finiteDissipationCurl Bφ = b.geom.h1CurlDomL φ.1 :=
    b.geom.l2DomainToOpensL.injective (hwt1.unique_curl hwt2)
  have htr : b.finiteDissipationTrace Bφ = b.tangentialProjL (b.geom.h1TraceSurfL φ.1) :=
    Subtype.ext <| b.geom.l2SurfToOpensL.injective (hwt1.unique_trace hwt2)
  apply WithLp.ofLp_injective 2; ext1
  · exact MagneticEnergySpace.ext rfl
  · apply WithLp.ofLp_injective 2; ext1
    · change lpMulMatrixL b.conductivityInvSqrt_posDef.memLp
          (lpRestrictL b.geom.conducting_subset_domain (b.geom.h1CurlDomL φ.1)) =
        lpMulMatrixL b.conductivityInvSqrt_posDef.memLp
          (lpRestrictL b.geom.conducting_subset_domain (b.finiteDissipationCurl Bφ))
      rw [hcurl]
    · change b.tangentialToWeightedL (b.tangentialProjL (b.geom.h1TraceSurfL φ.1)) =
        b.tangentialToWeightedL (b.finiteDissipationTrace Bφ)
      rw [htr]
/-- Bounded linear embedding $\mathcal W \toL V_B$,
$\varphi \mapsto (\nu^{-1}\varphi, \sigma^{-1/2}(\mathrm{curl}\,\varphi)|_{\Omega_{\mathrm c}},
\gamma_T \varphi)$ (Section 4.1, lines 2121–2144). -/
def faradayTestToFiniteDissipationL {m : ℕ} (b : EddyCurrentBrake m) :
    FaradayTestSpace b →L[ℝ] FiniteDissipationSpace b :=
  (FiniteDissipationSpace.toClosureEquiv b).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((faradayTestToAmbientL b).codRestrict b.finiteDissipationPreSpace.topologicalClosure fun φ ↦
      b.finiteDissipationPreSpace.le_topologicalClosure
        ⟨_, (faradayTestToAmbientL_eq_tripleMap b φ).symm⟩)
/-- Every image of `faradayTestToFiniteDissipationL` lies in the pre-space $\mathcal V_B^0$. -/
theorem faradayTestToFiniteDissipationL_mem_preSpace {m : ℕ} (b : EddyCurrentBrake m)
    (φ : FaradayTestSpace b) :
    (faradayTestToFiniteDissipationL b φ).val ∈ b.finiteDissipationPreSpace :=
  ⟨_, (faradayTestToAmbientL_eq_tripleMap b φ).symm⟩
/-- Field component formula for `faradayTestToFiniteDissipationL`. -/
theorem faradayTestToFiniteDissipationL_field_val {m : ℕ} (b : EddyCurrentBrake m)
    (φ : FaradayTestSpace b) :
    (FiniteDissipationSpace.fieldL b (faradayTestToFiniteDissipationL b φ)).val =
      lpMulMatrixL b.reluctivity_posDef.uniformPosDefField_inv.memLp (b.geom.h1ValueDomL φ.1) := by
  rfl
/-- Current component formula for `faradayTestToFiniteDissipationL`. -/
theorem faradayTestToFiniteDissipationL_current {m : ℕ} (b : EddyCurrentBrake m)
    (φ : FaradayTestSpace b) :
    FiniteDissipationSpace.currentL b (faradayTestToFiniteDissipationL b φ) =
      lpMulMatrixL b.conductivityInvSqrt_posDef.memLp
        (lpRestrictL b.geom.conducting_subset_domain (b.geom.h1CurlDomL φ.1)) := by rfl
/-- Boundary field component formula for `faradayTestToFiniteDissipationL`. -/
theorem faradayTestToFiniteDissipationL_bdryField {m : ℕ} (b : EddyCurrentBrake m)
    (φ : FaradayTestSpace b) :
    FiniteDissipationSpace.bdryFieldL b (faradayTestToFiniteDissipationL b φ) =
      b.tangentialToWeightedL (b.tangentialProjL (b.geom.h1TraceSurfL φ.1)) := by rfl
private lemma volume_domainOpens_lt_top {m : ℕ} (b : EddyCurrentBrake m) :
    volume (b.geom.domainOpens : Set Euclid3) < ⊤ :=
  b.geom.coe_domainOpens.symm ▸ b.geom.isBounded_domain.measure_lt_top
private def constTestField {m : ℕ} (b : EddyCurrentBrake m) : FaradayTestSpace b :=
  ⟨TauCeti.PDE.constW1pVec (volume_domainOpens_lt_top b) unitAxisX, by
    rw [mem_faradayTestSpace_iff]
    have hcurl0 : sobolevH1VecCurlL b.geom.domainOpens
        (TauCeti.PDE.constW1pVec (volume_domainOpens_lt_top b) unitAxisX) = 0 := by
      apply Lp.ext
      have hpd (i j : Fin 3) : TauCeti.PDE.w1pPartialDerivL j
          (TauCeti.PDE.constW1pVec (volume_domainOpens_lt_top b) unitAxisX i) = 0 := by
        rw [TauCeti.PDE.constW1pVec_apply]; exact TauCeti.PDE.w1pPartialDerivL_constW1p _ _ _
      filter_upwards [sobolevH1VecCurlL_apply_zero_ae _ _, sobolevH1VecCurlL_apply_one_ae _ _,
        sobolevH1VecCurlL_apply_two_ae _ _, Lp.coeFn_zero Euclid3 2 _,
        Lp.coeFn_zero ℝ 2 (volume.restrict (b.geom.domainOpens : Set Euclid3))]
        with x hc0 hc1 hc2 hz hzr
      rw [hz, Pi.zero_apply]
      ext k; match k with
      | 0 => change sobolevH1VecCurlL _ _ x 0 = 0; rw [hc0, hpd 2 1, hpd 1 2, hzr]; simp
      | 1 => change sobolevH1VecCurlL _ _ x 1 = 0; rw [hc1, hpd 0 2, hpd 2 0, hzr]; simp
      | 2 => change sobolevH1VecCurlL _ _ x 2 = 0; rw [hc2, hpd 1 0, hpd 0 1, hzr]; simp
    have hcd : b.geom.h1CurlDomL
        (TauCeti.PDE.constW1pVec (volume_domainOpens_lt_top b) unitAxisX) = 0 := by
      dsimp only [BrakeGeometry.h1CurlDomL, ContinuousLinearMap.comp_apply]
      rw [hcurl0, map_zero]
    rw [hcd, map_zero]⟩
private lemma constTestField_value_ne_zero {m : ℕ} (b : EddyCurrentBrake m) :
    b.geom.h1ValueDomL (constTestField b).1 ≠ 0 := by
  intro h0
  have hval0 : sobolevH1VecValueEuclidL b.geom.domainOpens (constTestField b).1 = 0 :=
    b.geom.l2DomainToOpensL.symm.injective (by simpa [BrakeGeometry.h1ValueDomL] using h0)
  have hae : ∀ᵐ x ∂volume.restrict (b.geom.domainOpens : Set Euclid3), unitAxisX = 0 := by
    filter_upwards [sobolevH1VecValueEuclidL_apply_ae _ (constTestField b).1,
      Lp.coeFn_zero Euclid3 2 _,
      ae_all_iff.mpr fun i ↦ TauCeti.PDE.value_constW1p_ae (volume_domainOpens_lt_top b)
        (unitAxisX i)] with x hval hz hconst
    have hEq : (sobolevH1VecValueEuclidL b.geom.domainOpens
        (constTestField b).1 : Euclid3 → Euclid3) x = unitAxisX := by
      rw [hval]; ext i
      simpa [constTestField, TauCeti.PDE.constW1pVec_apply] using hconst i
    rw [hval0, hz, Pi.zero_apply] at hEq; exact hEq.symm
  have hne_dom : b.geom.domain.Nonempty := by
    obtain ⟨x, hx⟩ := b.geom.isConnected_nonconducting.nonempty; exact ⟨x, hx.1⟩
  have hpos : volume (b.geom.domainOpens : Set Euclid3) ≠ 0 :=
    b.geom.coe_domainOpens.symm ▸ (b.geom.isOpen_domain.measure_pos volume hne_dom).ne'
  have hne : unitAxisX ≠ 0 := by
    intro h; have := norm_unitAxisX; rw [h, norm_zero] at this; norm_num at this
  have hnull : volume.restrict (b.geom.domainOpens : Set Euclid3) Set.univ = 0 := by
    rw [ae_iff] at hae; convert hae using 2; ext x; simp [hne]
  rw [Measure.restrict_apply_univ] at hnull; exact hpos hnull
/-- Non-vacuity: the Faraday test space $\mathcal W$ of `twoBallBrake` is nontrivial. -/
theorem nontrivial_faradayTestSpace_twoBallBrake : Nontrivial (FaradayTestSpace twoBallBrake) :=
  ⟨⟨constTestField twoBallBrake, 0,
    fun h ↦ constTestField_value_ne_zero twoBallBrake (by rw [h]; simp)⟩⟩
/-- Non-vacuity: the finite-dissipation space $V_B$ of `twoBallBrake` is nontrivial. -/
theorem nontrivial_finiteDissipationSpace_twoBallBrake :
    Nontrivial (FiniteDissipationSpace twoBallBrake) := by
  refine ⟨⟨faradayTestToFiniteDissipationL twoBallBrake (constTestField twoBallBrake), 0,
    fun h ↦ ?_⟩⟩
  have hf := congrArg (fun x ↦ (FiniteDissipationSpace.fieldL twoBallBrake x).val) h
  rw [faradayTestToFiniteDissipationL_field_val, map_zero, MagneticEnergySpace.zero_val] at hf
  have hval : (lpMulMatrixEquiv twoBallBrake.reluctivity_posDef).symm
      (twoBallBrake.geom.h1ValueDomL (constTestField twoBallBrake).1) = 0 := by
    rw [lpMulMatrixEquiv_symm_apply]; exact hf
  exact constTestField_value_ne_zero twoBallBrake <|
    (lpMulMatrixEquiv twoBallBrake.reluctivity_posDef).symm.injective (by rw [hval, map_zero])
/-- Non-vacuity: the magnetic energy space $X_B$ of `twoBallBrake` is nontrivial. -/
theorem nontrivial_magneticEnergySpace_twoBallBrake :
    Nontrivial (MagneticEnergySpace twoBallBrake) := by
  obtain ⟨u, v, huv⟩ := nontrivial_finiteDissipationSpace_twoBallBrake
  exact ⟨⟨FiniteDissipationSpace.fieldL twoBallBrake u,
    FiniteDissipationSpace.fieldL twoBallBrake v,
    fun h ↦ huv (FiniteDissipationSpace.fieldL_injective twoBallBrake h)⟩⟩
end FaradayTestSpaceSection
end Papers.arxiv_2608_05606
end
