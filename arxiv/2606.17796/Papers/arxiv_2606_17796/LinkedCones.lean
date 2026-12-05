module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Anju, P. G. Romeo, "Cross-connections of
   the normed algebra of finite rank bounded operators on a Hilbert space", arXiv:2606.17796,
   https://arxiv.org/abs/2606.17796. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17796.CrossConnections
public import PaperLib.GroupTheory.Semigroup.NormalCrossConnection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Duality $\chi_C$, Linked Cones $\tilde{S}\Gamma_C$, and Isometric Isomorphism

Formalization of Sections 3.3–3.4 (`sn-article.tex:294–348`) of Anju–Romeo
(`arXiv:2606.17796`):

1. **Bifunctor calculus and natural isomorphism $\chi_C$** (`sn-article.tex:294–317`):
   explicit characterizations of `(crossConnectionBifunctor (gammaCrossConnection C))` and
   `(dualCrossConnectionBifunctor (deltaCrossConnection C))`, and the natural isomorphism
   `chiTransform C : crossConnectionBifunctor (gammaCrossConnection C) ≅
   dualCrossConnectionBifunctor (deltaCrossConnection C)`.
2. **Cross-connection duality** (`sn-article.tex:318–320`): $\mathcal{M}$-set reciprocity
   `gammaCrossConnection_mSet_iff_deltaCrossConnection_mSet`, `mem_linkedCones_chiTransform_iff`,
   and `isCrossConnectionDuality_gamma_delta`.
3. **Cross-connection algebra $\tilde{S}\Gamma_C$** (`sn-article.tex:321–340`):
   `LinkedConeSubalgebra C`, regular semigroup and `NonUnitalNormedRing`/`NormedSpace` instances
   with $\lVert (\gamma, \tau) \rVert = \max \{\lVert\gamma\rVert, \lVert\tau\rVert\}$, and
   isomorphisms `etaMulEquiv`, `etaLinearEquiv`, and `etaNonUnitalAlgEquiv`.
4. **Unitary isometric isomorphism** (`sn-article.tex:340–348`): when $C$ is unitary,
   `etaUnitaryLinearIsometryEquiv` and `isometry_etaNonUnitalAlgEquiv_of_mem_unitary` establish
   that $\tilde{S}\Gamma_C \cong \mathcal{S}^{\mathrm{op}}$ as normed algebras.

## Main declarations

- `Papers.arxiv_2606_17796.mem_gammaCrossConnection_carrier_iff`,
  `Papers.arxiv_2606_17796.mem_deltaCrossConnection_carrier_iff`,
  `Papers.arxiv_2606_17796.chiTransform`,
  `Papers.arxiv_2606_17796.chiTransform_hom_app_coneOfFiniteRankOp`,
  `Papers.arxiv_2606_17796.chiTransform_inv_app_dualConeOfOp`.
- `Papers.arxiv_2606_17796.gammaCrossConnection_mSet_iff_deltaCrossConnection_mSet`,
  `Papers.arxiv_2606_17796.mem_linkedCones_chiTransform_iff`,
  `Papers.arxiv_2606_17796.isCrossConnectionDuality_gamma_delta`.
- `Papers.arxiv_2606_17796.LinkedConeSubalgebra`,
  `Papers.arxiv_2606_17796.etaLinked`,
  `Papers.arxiv_2606_17796.linkedConeOp`,
  `Papers.arxiv_2606_17796.norm_linkedConeSubalgebra_eq_max_iSup`,
  `Papers.arxiv_2606_17796.etaMulEquiv`,
  `Papers.arxiv_2606_17796.etaLinearEquiv`,
  `Papers.arxiv_2606_17796.etaNonUnitalAlgEquiv`.
- `Papers.arxiv_2606_17796.etaUnitaryLinearIsometryEquiv`,
  `Papers.arxiv_2606_17796.isometry_etaNonUnitalAlgEquiv_of_mem_unitary`.

## Source correspondence

- `sn-article.tex`, Section 3, lines 294–348 (`arXiv:2606.17796`).

## Formalization Notes

None in this module (source composition order `A B` corresponds to `MulOpposite` multiplication).
-/

public section

namespace Papers.arxiv_2606_17796

open CategoryTheory Semigroup
open FinDimSubspaceCat (hom hom_ext eqToHom_apply_coe incl_apply_coe)
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right adjoint_comp opNorm_le_bound)
open InnerProductSpace (toDual)
open scoped InnerProduct

attribute [local instance] FinDimSubspaceCat.finiteDimensional
universe u v

/-! ### 1. Carrier Calculus and Natural Isomorphism $\chi_C$ (`sn-article.tex:294–317`) -/

section ChiTransformSection

variable {𝕜 : Type u} {H : Type (max u v)} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

private noncomputable def liftFinDimToSubalgebra {P : finiteRankSubalgebra 𝕜 H}
    {M : FinDimSubspaceCat 𝕜 H} (A : projSubspace (toFiniteRankLinearOp P) ⟶ M) :
    finiteRankSubalgebra 𝕜 H :=
  let lin := liftFinDimHom (toFiniteRankLinearOp P) M A
  let A_CLM := (hom A).toContinuousLinearMap
  let α : ℝ := ‖A_CLM‖ * ‖(P : H →L[𝕜] H)‖
  ⟨lin.toLinearMap.mkContinuous α fun x ↦ by
    calc ‖(hom A ⟨(P : H →L[𝕜] H) x, ⟨x, rfl⟩⟩ : H)‖
        ≤ ‖A_CLM‖ * ‖(P : H →L[𝕜] H) x‖ := A_CLM.le_opNorm _
      _ ≤ ‖A_CLM‖ * (‖(P : H →L[𝕜] H)‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((P : H →L[𝕜] H).le_opNorm x) (norm_nonneg _)
      _ = α * ‖x‖ := (mul_assoc _ _ _).symm,
    mem_finiteRankSubalgebra_iff.mpr lin.hasFiniteRange⟩

omit [CompleteSpace H] in
private lemma toFiniteRankLinearOp_liftFinDimToSubalgebra {P : finiteRankSubalgebra 𝕜 H}
    {M : FinDimSubspaceCat 𝕜 H} (A : projSubspace (toFiniteRankLinearOp P) ⟶ M) :
    toFiniteRankLinearOp (liftFinDimToSubalgebra A) =
      liftFinDimHom (toFiniteRankLinearOp P) M A := rfl

/-- Characterization of cones in $\Gamma_C(M, K) = H(\gamma^{Q_{C^{-1}(N)}}, M)$
(`sn-article.tex:296–297`). -/
theorem mem_gammaCrossConnection_carrier_iff (C : H ≃L[𝕜] H) (M : FinDimSubspaceCat 𝕜 H)
    (K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) (γ : Cone (FinDimSubspaceCat 𝕜 H)) :
    γ ∈ ((gammaCrossConnection C).obj K).carrier M ↔
      ∃ T : finiteRankSubalgebra 𝕜 H,
        γ = coneOfFiniteRankOp (toFiniteRankLinearOp T) ∧
        T * conjStarProj C (preDualSubspace K) = T ∧
        starProjSubalgebra M * T = T := by
  let N := preDualSubspace K
  have hQ_idem := isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N)
  rw [gammaCrossConnection_obj]
  constructor
  · intro hmem
    obtain ⟨A, rfl⟩ := (mem_normalDual_mkObj_iff_eq_coneOfFiniteRankOp hQ_idem).mp hmem
    let T := liftFinDimToSubalgebra A
    refine ⟨T, by rw [toFiniteRankLinearOp_liftFinDimToSubalgebra], ?_, ?_⟩
    · apply toFiniteRankLinearOp_injective
      rw [toFiniteRankLinearOp_mul, toFiniteRankLinearOp_liftFinDimToSubalgebra]
      exact liftFinDimHom_mul_of_isIdempotentElem hQ_idem M A
    · apply Subtype.ext; ext x
      change M.toSubmodule.starProjection ((T : H →L[𝕜] H) x) = (T : H →L[𝕜] H) x
      exact M.toSubmodule.starProjection_eq_self_iff.mpr (hom A _).2
  · rintro ⟨T, rfl, hTQ, hMT⟩
    have hR : GreenRLE (coneOfFiniteRankOp (toFiniteRankLinearOp T))
        (coneOfFiniteRankOp (toFiniteRankLinearOp (conjStarProj C N))) := by
      have hmul : coneOfFiniteRankOp (toFiniteRankLinearOp (conjStarProj C N)) *
          coneOfFiniteRankOp (toFiniteRankLinearOp T) =
          coneOfFiniteRankOp (toFiniteRankLinearOp T) := by
        rw [coneOfFiniteRankOp_mul, ← toFiniteRankLinearOp_mul, hTQ]
      exact hmul ▸ greenRLE_mul_right _ _
    have hv : subLE (coneOfFiniteRankOp (toFiniteRankLinearOp T)).vertex M := by
      rintro _ ⟨x, rfl⟩
      change (T : H →L[𝕜] H) x ∈ M.toSubmodule
      have hMTx := congrArg (fun φ : finiteRankSubalgebra 𝕜 H ↦ (φ : H →L[𝕜] H) x) hMT
      change M.toSubmodule.starProjection ((T : H →L[𝕜] H) x) = (T : H →L[𝕜] H) x at hMTx
      rw [← hMTx]
      exact M.toSubmodule.starProjection_apply_mem _
    rw [NormalDual.mkObj_carrier, Set.mem_ofPred_eq]
    exact ⟨hR, hv⟩

/-- Characterization of cones in $\Delta_C(M, K) = H(\tau^{P_{C(M)}}, K)$
(`sn-article.tex:300–301`). -/
theorem mem_deltaCrossConnection_carrier_iff (C : H ≃L[𝕜] H) (M : FinDimSubspaceCat 𝕜 H)
    (K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))
    (τ : Cone (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))) :
    τ ∈ ((deltaCrossConnection C).obj M).carrier K ↔
      ∃ S : finiteRankSubalgebra 𝕜 H,
        τ = dualConeOfOp S ∧
        S * starProjSubalgebra (preDualSubspace K) = S ∧
        starProjSubalgebra (conjSubspaceC C M) * S = S := by
  let N := preDualSubspace K
  have hK : K = dualSubspace N := (dualSubspace_preDualSubspace K).symm
  rw [deltaCrossConnection_obj]
  constructor
  · intro hmem
    have hmem' : τ ∈ (NormalDual.mkObj ((isIdempotentElem_dualConeOfOp_iff
        (starProjSubalgebra (conjSubspaceC C M))).mpr
        (isIdempotentElem_starProjSubalgebra _))).carrier (dualSubspace N) := by
      simpa [← hK] using hmem
    obtain ⟨B, rfl⟩ := (mem_normalDual_tau_iff (conjSubspaceC C M) N).mp hmem'
    exact ⟨liftDualFinDimHom N (conjSubspaceC C M) B, rfl,
      liftDualFinDimHom_mul_starProjSubalgebra N (conjSubspaceC C M) B,
      starProjSubalgebra_mul_liftDualFinDimHom N (conjSubspaceC C M) B⟩
  · rintro ⟨S, rfl, hSN, hMS⟩
    let B : N ⟶ conjSubspaceC C M :=
      { toFun := fun n ↦ ⟨(S : H →L[𝕜] H) n.1, by
          have hMSn := congrArg (fun φ : finiteRankSubalgebra 𝕜 H ↦ (φ : H →L[𝕜] H) n.1) hMS
          change (conjSubspaceC C M).toSubmodule.starProjection ((S : H →L[𝕜] H) n.1) =
            (S : H →L[𝕜] H) n.1 at hMSn
          rw [← hMSn]
          exact (conjSubspaceC C M).toSubmodule.starProjection_apply_mem _⟩
        map_add' := fun _ _ ↦ Subtype.ext ((S : H →L[𝕜] H).map_add _ _)
        map_smul' := fun _ _ ↦ Subtype.ext ((S : H →L[𝕜] H).map_smul _ _) }
    have hS_eq : S = liftDualFinDimHom N (conjSubspaceC C M) B := by
      apply Subtype.ext; ext x
      have hSNx := congrArg (fun φ : finiteRankSubalgebra 𝕜 H ↦ (φ : H →L[𝕜] H) x) hSN
      change (S : H →L[𝕜] H) (N.toSubmodule.starProjection x) = (S : H →L[𝕜] H) x at hSNx
      rw [← hSNx, liftDualFinDimHom_apply]
      change (S : H →L[𝕜] H) (N.toSubmodule.starProjection x) =
        (S : H →L[𝕜] H) (N.toSubmodule.orthogonalProjectionOnto x : H)
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
    rw [hK, hS_eq]
    exact dualConeOfOp_liftDualFinDimHom_mem N (conjSubspaceC C M) B

/-- Extract the bounded finite-rank operator $T \in \mathcal{S}$ representing
`γ ∈ ((gammaCrossConnection C).obj K).carrier M`. -/
private noncomputable def gammaCarrierOp {C : H ≃L[𝕜] H} {M : FinDimSubspaceCat 𝕜 H}
    {K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)}
    (x : ((gammaCrossConnection C).obj K).carrier M) : finiteRankSubalgebra 𝕜 H :=
  Classical.choose ((mem_gammaCrossConnection_carrier_iff C M K x.1).mp x.2)

private lemma gammaCarrierOp_spec {C : H ≃L[𝕜] H} {M : FinDimSubspaceCat 𝕜 H}
    {K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)}
    (x : ((gammaCrossConnection C).obj K).carrier M) :
    x.1 = coneOfFiniteRankOp (toFiniteRankLinearOp (gammaCarrierOp x)) ∧
      gammaCarrierOp x * conjStarProj C (preDualSubspace K) = gammaCarrierOp x ∧
      starProjSubalgebra M * gammaCarrierOp x = gammaCarrierOp x :=
  Classical.choose_spec ((mem_gammaCrossConnection_carrier_iff C M K x.1).mp x.2)

private lemma gammaCarrierOp_eq_of {C : H ≃L[𝕜] H} {M : FinDimSubspaceCat 𝕜 H}
    {K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)}
    (x : ((gammaCrossConnection C).obj K).carrier M) {T : finiteRankSubalgebra 𝕜 H}
    (hx : x.1 = coneOfFiniteRankOp (toFiniteRankLinearOp T)) :
    gammaCarrierOp x = T :=
  toFiniteRankLinearOp_injective <| coneOfFiniteRankOp_injective <|
    (gammaCarrierOp_spec x).1.symm.trans hx

/-- Extract the bounded finite-rank operator $S \in \mathcal{S}$ representing
`τ ∈ ((deltaCrossConnection C).obj M).carrier K`. -/
private noncomputable def deltaCarrierOp {C : H ≃L[𝕜] H} {M : FinDimSubspaceCat 𝕜 H}
    {K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)}
    (y : ((deltaCrossConnection C).obj M).carrier K) : finiteRankSubalgebra 𝕜 H :=
  Classical.choose ((mem_deltaCrossConnection_carrier_iff C M K y.1).mp y.2)

private lemma deltaCarrierOp_spec {C : H ≃L[𝕜] H} {M : FinDimSubspaceCat 𝕜 H}
    {K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)}
    (y : ((deltaCrossConnection C).obj M).carrier K) :
    y.1 = dualConeOfOp (deltaCarrierOp y) ∧
      deltaCarrierOp y * starProjSubalgebra (preDualSubspace K) = deltaCarrierOp y ∧
      starProjSubalgebra (conjSubspaceC C M) * deltaCarrierOp y = deltaCarrierOp y :=
  Classical.choose_spec ((mem_deltaCrossConnection_carrier_iff C M K y.1).mp y.2)

private lemma deltaCarrierOp_eq_of {C : H ≃L[𝕜] H} {M : FinDimSubspaceCat 𝕜 H}
    {K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)}
    (y : ((deltaCrossConnection C).obj M).carrier K) {S : finiteRankSubalgebra 𝕜 H}
    (hy : y.1 = dualConeOfOp S) :
    deltaCarrierOp y = S :=
  dualConeOfOp_injective <| (deltaCarrierOp_spec y).1.symm.trans hy

private lemma conjOp_gammaCarrierOp_mem (C : H ≃L[𝕜] H) {M : FinDimSubspaceCat 𝕜 H}
    {K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)}
    (x : ((gammaCrossConnection C).obj K).carrier M) :
    dualConeOfOp (conjOp C (gammaCarrierOp x)) ∈ ((deltaCrossConnection C).obj M).carrier K := by
  obtain ⟨_, hTQ, hMT⟩ := gammaCarrierOp_spec x
  refine (mem_deltaCrossConnection_carrier_iff C M K _).mpr
    ⟨conjOp C (gammaCarrierOp x), rfl, ?_, ?_⟩
  · rw [← conjOp_conjStarProj C (preDualSubspace K), ← conjOp_mul, hTQ]
  · apply Subtype.ext; ext y
    have hMTy := congrArg (fun φ : finiteRankSubalgebra 𝕜 H ↦ (φ : H →L[𝕜] H) (C.symm y)) hMT
    change M.toSubmodule.starProjection ((gammaCarrierOp x : H →L[𝕜] H) (C.symm y)) =
      (gammaCarrierOp x : H →L[𝕜] H) (C.symm y) at hMTy
    have hmem : (conjOp C (gammaCarrierOp x) : H →L[𝕜] H) y ∈ (conjSubspaceC C M).toSubmodule := by
      rw [conjOp_apply, mem_conjSubspaceC_iff, C.symm_apply_apply, ← hMTy]
      exact M.toSubmodule.starProjection_apply_mem _
    exact (conjSubspaceC C M).toSubmodule.starProjection_eq_self_iff.mpr hmem

private lemma invConjOp_deltaCarrierOp_mem (C : H ≃L[𝕜] H) {M : FinDimSubspaceCat 𝕜 H}
    {K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)}
    (y : ((deltaCrossConnection C).obj M).carrier K) :
    coneOfFiniteRankOp (toFiniteRankLinearOp (invConjOp C (deltaCarrierOp y))) ∈
      ((gammaCrossConnection C).obj K).carrier M := by
  obtain ⟨_, hSN, hMS⟩ := deltaCarrierOp_spec y
  refine (mem_gammaCrossConnection_carrier_iff C M K _).mpr
    ⟨invConjOp C (deltaCarrierOp y), rfl, ?_, ?_⟩
  · rw [conjStarProj_def, ← invConjOp_mul, hSN]
  · apply Subtype.ext; ext x
    have hMSx := congrArg (fun φ : finiteRankSubalgebra 𝕜 H ↦ (φ : H →L[𝕜] H) (C x)) hMS
    change (conjSubspaceC C M).toSubmodule.starProjection ((deltaCarrierOp y : H →L[𝕜] H) (C x)) =
      (deltaCarrierOp y : H →L[𝕜] H) (C x) at hMSx
    have hmem : (invConjOp C (deltaCarrierOp y) : H →L[𝕜] H) x ∈ M.toSubmodule := by
      rw [invConjOp_apply, ← mem_conjSubspaceC_iff C M, ← hMSx]
      exact (conjSubspaceC C M).toSubmodule.starProjection_apply_mem _
    exact M.toSubmodule.starProjection_eq_self_iff.mpr hmem

private lemma gammaCrossConnection_map_op (C : H ≃L[𝕜] H)
    {M₁ M₂ : FinDimSubspaceCat 𝕜 H} {K₁ K₂ : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)}
    (S : M₁ ⟶ M₂) (φ : K₁ ⟶ K₂) (x : ((gammaCrossConnection C).obj K₁).carrier M₁) :
    let R : preDualSubspace K₂ ⟶ preDualSubspace K₁ := LinearMap.adjoint (hom (preDualHomOfMap φ))
    ((crossConnectionBifunctor (gammaCrossConnection C)).map
      ((S, φ) : (M₁, K₁) ⟶ (M₂, K₂)) x).1 =
      coneOfFiniteRankOp (toFiniteRankLinearOp
        (liftDualFinDimHom M₁ M₂ S * gammaCarrierOp x *
          invConjOp C (liftDualFinDimHom (preDualSubspace K₂) (preDualSubspace K₁) R))) := by
  intro R
  let N₁ := preDualSubspace K₁
  let N₂ := preDualSubspace K₂
  have hx := gammaCarrierOp_spec x
  let A₀ : projSubspace (toFiniteRankLinearOp (conjStarProj C N₁)) ⟶ M₁ :=
    { toFun := fun z ↦ ⟨(gammaCarrierOp x : H →L[𝕜] H) z.1, by
        have hMTz := congrArg (fun u : finiteRankSubalgebra 𝕜 H ↦ (u : H →L[𝕜] H) z.1) hx.2.2
        change M₁.toSubmodule.starProjection ((gammaCarrierOp x : H →L[𝕜] H) z.1) = _ at hMTz
        rw [← hMTz]; exact M₁.toSubmodule.starProjection_apply_mem _⟩
      map_add' := fun _ _ ↦ Subtype.ext ((gammaCarrierOp x : H →L[𝕜] H).map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext ((gammaCarrierOp x : H →L[𝕜] H).map_smul _ _) }
  have hxA₀ : x.1 = coneOfFiniteRankOp (liftFinDimHom (toFiniteRankLinearOp
      (conjStarProj C N₁)) M₁ A₀) := by
    rw [hx.1]; congr 1; ext w
    have hTQw := congrArg (fun u : finiteRankSubalgebra 𝕜 H ↦ (u : H →L[𝕜] H) w) hx.2.1
    exact hTQw.symm
  have hQ₁ := isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N₁)
  have hQ₂ := isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N₂)
  rw [crossConnectionBifunctor_map_coe]
  let y₁ : (NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff _).mpr hQ₁)).carrier
      M₁ := ⟨coneOfFiniteRankOp (liftFinDimHom _ M₁ A₀), coneOfFiniteRankOp_liftFinDimHom_mem
      hQ₁ M₁ A₀⟩
  let y₁' : ((gammaCrossConnection C).obj K₁).carrier M₁ := ⟨y₁.1, by
    simpa [gammaCrossConnection_obj] using y₁.2⟩
  have hx_eq : x = y₁' := Subtype.ext hxA₀
  have hmapS : (((gammaCrossConnection C).obj K₁).toFunctor.map S x).1 =
      coneOfFiniteRankOp (liftFinDimHom (toFiniteRankLinearOp (conjStarProj C N₁))
        M₂ (A₀ ≫ S)) := by
    have hobj : (gammaCrossConnection C).obj K₁ =
        NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff _).mpr hQ₁) :=
      gammaCrossConnection_obj C K₁
    have hobj_map : ∀ {F : NormalDual (FinDimSubspaceCat 𝕜 H)}
        (hF : F = NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff _).mpr hQ₁))
        (x' : F.carrier M₁), x'.1 = y₁.1 → (F.toFunctor.map S x').1 =
          ((NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff _).mpr hQ₁)).toFunctor.map
            S y₁).1 := by
      rintro F rfl x' hx'
      exact congrArg (fun z ↦ (((NormalDual.mkObj _).toFunctor.map S z).1)) (Subtype.ext hx')
    rw [hobj_map hobj x hxA₀, normalDual_mkObj_map_coneOfFiniteRankOp hQ₁]
  rw [gammaCrossConnection_map]
  let z₂ : (NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff _).mpr hQ₁)).carrier
      M₂ := ⟨coneOfFiniteRankOp (liftFinDimHom _ M₂ (A₀ ≫ S)),
      coneOfFiniteRankOp_liftFinDimHom_mem hQ₁ M₂ (A₀ ≫ S)⟩
  let w₂ : ((gammaCrossConnection C).obj K₁).carrier M₂ := ⟨z₂.1, by
    simpa [gammaCrossConnection_obj] using z₂.2⟩
  have hw₂ : ((gammaCrossConnection C).obj K₁).toFunctor.map S x = w₂ := Subtype.ext hmapS
  rw [hw₂, NormalDual.eqToHom_comp_hom_comp_eqToHom_apply_coe, muTransform_apply_coe]
  congr 1; ext v
  rw [liftFinDimHom_apply, toFiniteRankLinearOp_mul, toFiniteRankLinearOp_mul,
    FiniteRankLinearOp.mul_apply, FiniteRankLinearOp.mul_apply]
  change (hom ((eqToHom (projSubspace_conjStarProj C N₂) ≫ invConjMapC C R ≫
      eqToHom (projSubspace_conjStarProj C N₁).symm) ≫ (A₀ ≫ S))
      ⟨(conjStarProj C N₂ : H →L[𝕜] H) v, ⟨v, rfl⟩⟩ : H) =
    (liftDualFinDimHom M₁ M₂ S : H →L[𝕜] H) ((gammaCarrierOp x : H →L[𝕜] H)
      ((invConjOp C (liftDualFinDimHom N₂ N₁ R) : H →L[𝕜] H) v))
  rw [liftDualFinDimHom_apply, invConjOp_apply, liftDualFinDimHom_apply]
  have hu₀ (z : (projSubspace (toFiniteRankLinearOp (conjStarProj C N₂))).toSubmodule)
      (hz : (z : H) = (conjStarProj C N₂ : H →L[𝕜] H) v) :
      (hom (eqToHom (projSubspace_conjStarProj C N₂) ≫ invConjMapC C R ≫
          eqToHom (projSubspace_conjStarProj C N₁).symm) z : H) =
      C.symm (hom R (N₂.toSubmodule.orthogonalProjectionOnto (C v)) : H) := by
    rw [FinDimSubspaceCat.comp_apply, FinDimSubspaceCat.comp_apply, eqToHom_apply_coe,
      invConjMapC_apply_coe]
    congr 1; refine congrArg (fun u : N₂.toSubmodule ↦ (hom R u : H)) (Subtype.ext ?_)
    dsimp only
    rw [eqToHom_apply_coe, hz, conjStarProj_apply, C.apply_symm_apply,
      Submodule.coe_orthogonalProjectionOnto_apply]
  rw [FinDimSubspaceCat.comp_apply, FinDimSubspaceCat.comp_apply]
  congr 2; apply Subtype.ext
  have hM₁m : M₁.toSubmodule.starProjection ((gammaCarrierOp x : H →L[𝕜] H)
      (C.symm (hom R (N₂.toSubmodule.orthogonalProjectionOnto (C v)) : H))) =
      (gammaCarrierOp x : H →L[𝕜] H)
        (C.symm (hom R (N₂.toSubmodule.orthogonalProjectionOnto (C v)) : H)) :=
    congrArg (fun u : finiteRankSubalgebra 𝕜 H ↦ (u : H →L[𝕜] H)
      (C.symm (hom R (N₂.toSubmodule.orthogonalProjectionOnto (C v)) : H))) hx.2.2
  change (gammaCarrierOp x : H →L[𝕜] H) (hom (eqToHom (projSubspace_conjStarProj C N₂) ≫
      invConjMapC C R ≫ eqToHom (projSubspace_conjStarProj C N₁).symm) _ : H) =
    (M₁.toSubmodule.orthogonalProjectionOnto ((gammaCarrierOp x : H →L[𝕜] H)
      (C.symm (hom R (N₂.toSubmodule.orthogonalProjectionOnto (C v)) : H))) : H)
  rw [hu₀ _ rfl, Submodule.coe_orthogonalProjectionOnto_apply]
  exact hM₁m.symm

private lemma deltaCrossConnection_map_op (C : H ≃L[𝕜] H)
    {M₁ M₂ : FinDimSubspaceCat 𝕜 H} {K₁ K₂ : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)}
    (S : M₁ ⟶ M₂) (φ : K₁ ⟶ K₂) (y : ((deltaCrossConnection C).obj M₁).carrier K₁) :
    let R : preDualSubspace K₂ ⟶ preDualSubspace K₁ := LinearMap.adjoint (hom (preDualHomOfMap φ))
    ((dualCrossConnectionBifunctor (deltaCrossConnection C)).map
      ((S, φ) : (M₁, K₁) ⟶ (M₂, K₂)) y).1 =
      dualConeOfOp (liftDualFinDimHom (conjSubspaceC C M₁) (conjSubspaceC C M₂) (conjMapC C S) *
        deltaCarrierOp y * liftDualFinDimHom (preDualSubspace K₂) (preDualSubspace K₁) R) := by
  intro R
  let N₁ := preDualSubspace K₁
  let N₂ := preDualSubspace K₂
  have hy := deltaCarrierOp_spec y
  let B₀ : N₁ ⟶ conjSubspaceC C M₁ :=
    { toFun := fun n ↦ ⟨(deltaCarrierOp y : H →L[𝕜] H) n.1, by
        have hMSn := congrArg (fun u : finiteRankSubalgebra 𝕜 H ↦ (u : H →L[𝕜] H) n.1) hy.2.2
        change (conjSubspaceC C M₁).toSubmodule.starProjection
          ((deltaCarrierOp y : H →L[𝕜] H) n.1) = _ at hMSn
        rw [← hMSn]; exact (conjSubspaceC C M₁).toSubmodule.starProjection_apply_mem _⟩
      map_add' := fun _ _ ↦ Subtype.ext ((deltaCarrierOp y : H →L[𝕜] H).map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext ((deltaCarrierOp y : H →L[𝕜] H).map_smul _ _) }
  have hS_eq : deltaCarrierOp y = liftDualFinDimHom N₁ (conjSubspaceC C M₁) B₀ := by
    apply Subtype.ext; ext x
    have hSNx := congrArg (fun u : finiteRankSubalgebra 𝕜 H ↦ (u : H →L[𝕜] H) x) hy.2.1
    change (deltaCarrierOp y : H →L[𝕜] H) (N₁.toSubmodule.starProjection x) =
      (deltaCarrierOp y : H →L[𝕜] H) x at hSNx
    rw [← hSNx, liftDualFinDimHom_apply]
    change (deltaCarrierOp y : H →L[𝕜] H) (N₁.toSubmodule.starProjection x) =
      (deltaCarrierOp y : H →L[𝕜] H) (N₁.toSubmodule.orthogonalProjectionOnto x : H)
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
  have hK₁ : K₁ = dualSubspace N₁ := (dualSubspace_preDualSubspace K₁).symm
  have hK₂ : K₂ = dualSubspace N₂ := (dualSubspace_preDualSubspace K₂).symm
  have hφ : φ = eqToHom hK₁ ≫ dualMapOfHom R ≫ eqToHom hK₂.symm := hom_ext fun f ↦
    Subtype.ext <| by
      simp only [FinDimSubspaceCat.comp_apply, eqToHom_apply_coe, dualMapOfHom_def,
        dualHomOfMap_apply_coe]
      rw [← (toDual 𝕜 H).apply_symm_apply (hom φ f : StrongDual 𝕜 H)]
      refine congrArg (toDual 𝕜 H) ?_
      have hRR : LinearMap.adjoint (hom R) = hom (preDualHomOfMap φ) :=
        LinearMap.adjoint_adjoint _
      rw [hRR]
      exact (preDualHomOfMap_apply_toDual_symm φ f).symm
  rw [dualCrossConnectionBifunctor_map_coe]
  let F₁ := NormalDual.mkObj ((isIdempotentElem_dualConeOfOp_iff
    (starProjSubalgebra (conjSubspaceC C M₁))).mpr (isIdempotentElem_starProjSubalgebra _))
  have hobj₁ : (deltaCrossConnection C).obj M₁ = F₁ := deltaCrossConnection_obj C M₁
  have hmap_phi : (((deltaCrossConnection C).obj M₁).toFunctor.map φ y).1 =
      dualConeOfOp (liftDualFinDimHom N₂ (conjSubspaceC C M₁) (R ≫ B₀)) := by
    have hy1 : y.1 = dualConeOfOp (liftDualFinDimHom N₁ (conjSubspaceC C M₁) B₀) := by
      rw [hy.1, hS_eq]
    have hstep : ∀ {A₁ A₂ : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)}
        (e₁ : A₁ = dualSubspace N₁) (e₂ : A₂ = dualSubspace N₂)
        (ψ : A₁ ⟶ A₂) (yA : F₁.carrier A₁),
        ψ = eqToHom e₁ ≫ dualMapOfHom R ≫ eqToHom e₂.symm →
        yA.1 = dualConeOfOp (liftDualFinDimHom N₁ (conjSubspaceC C M₁) B₀) →
        (F₁.toFunctor.map ψ yA).1 =
          dualConeOfOp (liftDualFinDimHom N₂ (conjSubspaceC C M₁) (R ≫ B₀)) := by
      rintro A₁ A₂ rfl rfl ψ yA rfl hyA
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      have hyA' : yA = ⟨dualConeOfOp (liftDualFinDimHom N₁ (conjSubspaceC C M₁) B₀),
          dualConeOfOp_liftDualFinDimHom_mem N₁ (conjSubspaceC C M₁) B₀⟩ := Subtype.ext hyA
      rw [hyA']
      exact normalDual_tau_map (N := conjSubspaceC C M₁) R B₀
    have hobj_map : ∀ {F : NormalDual (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))}
        (e : (deltaCrossConnection C).obj M₁ = F) (z : F.carrier K₁),
        y.1 = z.1 → (((deltaCrossConnection C).obj M₁).toFunctor.map φ y).1 =
          (F.toFunctor.map φ z).1 := by
      rintro F rfl z hz
      exact congrArg (fun u ↦ (((deltaCrossConnection C).obj M₁).toFunctor.map φ u).1)
        (Subtype.ext hz)
    let yA : F₁.carrier K₁ := ⟨y.1, hobj₁ ▸ y.2⟩
    exact (hobj_map hobj₁ yA rfl).trans (hstep hK₁ hK₂ φ yA hφ hy1)
  rw [deltaCrossConnection_map]
  let w₁ : F₁.carrier (dualSubspace N₂) := ⟨dualConeOfOp (liftDualFinDimHom N₂
      (conjSubspaceC C M₁) (R ≫ B₀)),
    dualConeOfOp_liftDualFinDimHom_mem N₂ (conjSubspaceC C M₁) (R ≫ B₀)⟩
  let w₁' : ((deltaCrossConnection C).obj M₁).carrier K₂ :=
    ⟨w₁.1, by rw [deltaCrossConnection_obj, hK₂]; exact w₁.2⟩
  have hw₁' : ((deltaCrossConnection C).obj M₁).toFunctor.map φ y = w₁' := Subtype.ext hmap_phi
  rw [hw₁', NormalDual.eqToHom_comp_hom_comp_eqToHom_apply_coe]
  have hphi_eval : ∀ {A₂ : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)} (e₂ : A₂ = dualSubspace N₂)
      (z : F₁.carrier A₂),
      z.1 = dualConeOfOp (liftDualFinDimHom N₂ (conjSubspaceC C M₁) (R ≫ B₀)) →
      ((phiTransform (conjMapC C S)).app A₂ z).1 =
        dualConeOfOp (liftDualFinDimHom N₂ (conjSubspaceC C M₂) ((R ≫ B₀) ≫ conjMapC C S)) := by
    rintro A₂ rfl z hz
    have hz' : z = w₁ := Subtype.ext hz
    rw [hz']
    exact phiTransform_apply_coe (conjMapC C S) N₂ (R ≫ B₀)
  rw [hphi_eval hK₂ _ rfl]
  congr 1; apply Subtype.ext; ext x
  simp only [NonUnitalSubalgebra.coe_mul, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, liftDualFinDimHom_apply, FinDimSubspaceCat.comp_apply, hS_eq]
  change (hom (conjMapC C S) (hom B₀ (hom R (N₂.toSubmodule.orthogonalProjectionOnto x))) : H) =
    (hom (conjMapC C S) ((conjSubspaceC C M₁).toSubmodule.orthogonalProjectionOnto
      (hom B₀ (N₁.toSubmodule.orthogonalProjectionOnto
        (hom R (N₂.toSubmodule.orthogonalProjectionOnto x) : H)))) : H)
  have hproj1 : N₁.toSubmodule.orthogonalProjectionOnto
      (hom R (N₂.toSubmodule.orthogonalProjectionOnto x) : H) =
      hom R (N₂.toSubmodule.orthogonalProjectionOnto x) :=
    Subtype.ext (by
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact N₁.toSubmodule.starProjection_eq_self_iff.mpr (hom R _).2)
  rw [hproj1]
  have hproj2 : (conjSubspaceC C M₁).toSubmodule.orthogonalProjectionOnto
      (hom B₀ (hom R (N₂.toSubmodule.orthogonalProjectionOnto x)) : H) =
      hom B₀ (hom R (N₂.toSubmodule.orthogonalProjectionOnto x)) :=
    Subtype.ext (by
      rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact (conjSubspaceC C M₁).toSubmodule.starProjection_eq_self_iff.mpr (hom B₀ _).2)
  rw [hproj2]

/-- Explicit component map of the duality $\chi_C$ (`sn-article.tex:305–309`):
$\gamma^{Q_{C^{-1}(N_1)} A P_{M_1}} \mapsto \tau^{P_{N_1} C^{-1} A C P_{C(M_1)}}$
(`dualConeOfOp (conjOp C T)`). -/
noncomputable def chiApp (C : H ≃L[𝕜] H)
    (p : FinDimSubspaceCat 𝕜 H × FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))
    (x : ((gammaCrossConnection C).obj p.2).carrier p.1) :
    ((deltaCrossConnection C).obj p.1).carrier p.2 :=
  ⟨dualConeOfOp (conjOp C (gammaCarrierOp x)), conjOp_gammaCarrierOp_mem C x⟩

/-- Inverse component map of $\chi_C$ (`sn-article.tex:317`). -/
noncomputable def chiInvApp (C : H ≃L[𝕜] H)
    (p : FinDimSubspaceCat 𝕜 H × FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))
    (y : ((deltaCrossConnection C).obj p.1).carrier p.2) :
    ((gammaCrossConnection C).obj p.2).carrier p.1 :=
  ⟨coneOfFiniteRankOp (toFiniteRankLinearOp (invConjOp C (deltaCarrierOp y))),
    invConjOp_deltaCarrierOp_mem C y⟩

private lemma chiInvApp_chiApp (C : H ≃L[𝕜] H)
    (p : FinDimSubspaceCat 𝕜 H × FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))
    (x : ((gammaCrossConnection C).obj p.2).carrier p.1) :
    chiInvApp C p (chiApp C p x) = x := by
  apply Subtype.ext
  have hS : deltaCarrierOp (chiApp C p x) = conjOp C (gammaCarrierOp x) :=
    deltaCarrierOp_eq_of (chiApp C p x) rfl
  change coneOfFiniteRankOp (toFiniteRankLinearOp (invConjOp C (deltaCarrierOp (chiApp C p x)))) =
    x.1
  rw [hS, invConjOp_conjOp, ← (gammaCarrierOp_spec x).1]

private lemma chiApp_chiInvApp (C : H ≃L[𝕜] H)
    (p : FinDimSubspaceCat 𝕜 H × FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H))
    (y : ((deltaCrossConnection C).obj p.1).carrier p.2) :
    chiApp C p (chiInvApp C p y) = y := by
  apply Subtype.ext
  have hT : gammaCarrierOp (chiInvApp C p y) = invConjOp C (deltaCarrierOp y) :=
    gammaCarrierOp_eq_of (chiInvApp C p y) rfl
  change dualConeOfOp (conjOp C (gammaCarrierOp (chiInvApp C p y))) = y.1
  rw [hT, conjOp_invConjOp, ← (deltaCarrierOp_spec y).1]

private lemma chiApp_naturality (C : H ≃L[𝕜] H)
    {p q : FinDimSubspaceCat 𝕜 H × FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)} (f : p ⟶ q)
    (x : ((gammaCrossConnection C).obj p.2).carrier p.1) :
    chiApp C q ((crossConnectionBifunctor (gammaCrossConnection C)).map f x) =
      (dualCrossConnectionBifunctor (deltaCrossConnection C)).map f (chiApp C p x) := by
  rcases f with ⟨S, φ⟩
  let R : preDualSubspace q.2 ⟶ preDualSubspace p.2 := LinearMap.adjoint (hom (preDualHomOfMap φ))
  have hx := gammaCarrierOp_spec x
  have hL : gammaCarrierOp ((crossConnectionBifunctor (gammaCrossConnection C)).map
      ((S, φ) : (p.1, p.2) ⟶ (q.1, q.2)) x) =
      liftDualFinDimHom p.1 q.1 S * gammaCarrierOp x *
        invConjOp C (liftDualFinDimHom (preDualSubspace q.2) (preDualSubspace p.2) R) :=
    gammaCarrierOp_eq_of _ (gammaCrossConnection_map_op C S φ x)
  have hR_op : deltaCarrierOp (chiApp C p x) = conjOp C (gammaCarrierOp x) :=
    deltaCarrierOp_eq_of (chiApp C p x) rfl
  apply Subtype.ext
  change dualConeOfOp (conjOp C (gammaCarrierOp
      ((crossConnectionBifunctor (gammaCrossConnection C)).map
        ((S, φ) : (p.1, p.2) ⟶ (q.1, q.2)) x))) = _
  rw [hL]
  have hdelta := deltaCrossConnection_map_op C S φ (chiApp C p x)
  change _ = ((dualCrossConnectionBifunctor (deltaCrossConnection C)).map
    ((S, φ) : (p.1, p.2) ⟶ (q.1, q.2)) (chiApp C p x)).1
  rw [hdelta, hR_op]
  congr 1
  rw [conjOp_mul, conjOp_mul, conjOp_invConjOp]
  congr 1; apply Subtype.ext; ext v
  simp only [NonUnitalSubalgebra.coe_mul, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, conjOp_apply, liftDualFinDimHom_apply]
  have hp1 : p.1.toSubmodule.starProjection ((gammaCarrierOp x : H →L[𝕜] H) (C.symm v)) =
      (gammaCarrierOp x : H →L[𝕜] H) (C.symm v) :=
    congrArg (fun u : finiteRankSubalgebra 𝕜 H ↦ (u : H →L[𝕜] H) (C.symm v)) hx.2.2
  have hmem1 : (gammaCarrierOp x : H →L[𝕜] H) (C.symm v) ∈ p.1.toSubmodule := by
    rw [← hp1]; exact p.1.toSubmodule.starProjection_apply_mem _
  have hc1 : C ((gammaCarrierOp x : H →L[𝕜] H) (C.symm v)) ∈ (conjSubspaceC C p.1).toSubmodule :=
    apply_mem_conjSubspaceC C hmem1
  have hproj1 : (conjSubspaceC C p.1).toSubmodule.orthogonalProjectionOnto
      (C ((gammaCarrierOp x : H →L[𝕜] H) (C.symm v))) =
      ⟨C ((gammaCarrierOp x : H →L[𝕜] H) (C.symm v)), hc1⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    exact (conjSubspaceC C p.1).toSubmodule.starProjection_eq_self_iff.mpr hc1
  rw [hproj1, conjMapC_apply_coe]
  refine congrArg (fun u : p.1.toSubmodule ↦ C (hom S u : H)) (Subtype.ext ?_)
  dsimp only
  rw [C.symm_apply_apply, Submodule.coe_orthogonalProjectionOnto_apply, hp1]

/-- Natural isomorphism $\chi_C : \Gamma_C(-, -) \cong \Delta_C(-, -)$ (`sn-article.tex:305–320`).
-/
noncomputable def chiTransform (C : H ≃L[𝕜] H) :
    crossConnectionBifunctor (gammaCrossConnection C) ≅
      dualCrossConnectionBifunctor (deltaCrossConnection C) where
  hom :=
    { app := fun p ↦ TypeCat.ofHom (chiApp C p)
      naturality := fun _ _ f ↦ by
        apply ConcreteCategory.hom_ext
        intro x
        dsimp only [CategoryTheory.types_comp_apply, TypeCat.hom_ofHom]
        exact chiApp_naturality C f x }
  inv :=
    { app := fun p ↦ TypeCat.ofHom (chiInvApp C p)
      naturality := fun p q f ↦ by
        apply ConcreteCategory.hom_ext
        intro y
        dsimp only [CategoryTheory.types_comp_apply, TypeCat.hom_ofHom]
        have hnat := chiApp_naturality C f (chiInvApp C p y)
        rw [chiApp_chiInvApp C p y] at hnat
        exact (congrArg (chiInvApp C q) hnat).symm.trans
          (chiInvApp_chiApp C q ((crossConnectionBifunctor (gammaCrossConnection C)).map f
            (chiInvApp C p y))) }
  hom_inv_id := by
    apply NatTrans.ext
    funext p
    apply ConcreteCategory.hom_ext
    intro x
    dsimp only [NatTrans.comp_app, NatTrans.id_app, CategoryTheory.types_comp_apply,
      CategoryTheory.types_id_apply, TypeCat.hom_ofHom]
    exact chiInvApp_chiApp C p x
  inv_hom_id := by
    apply NatTrans.ext
    funext p
    apply ConcreteCategory.hom_ext
    intro y
    dsimp only [NatTrans.comp_app, NatTrans.id_app, CategoryTheory.types_comp_apply,
      CategoryTheory.types_id_apply, TypeCat.hom_ofHom]
    exact chiApp_chiInvApp C p y

theorem chiTransform_hom_app_coneOfFiniteRankOp (C : H ≃L[𝕜] H) {M : FinDimSubspaceCat 𝕜 H}
    {K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)} {T : finiteRankSubalgebra 𝕜 H}
    (hx : coneOfFiniteRankOp (toFiniteRankLinearOp T) ∈
      ((gammaCrossConnection C).obj K).carrier M) :
    ((chiTransform C).hom.app (M, K) ⟨coneOfFiniteRankOp (toFiniteRankLinearOp T), hx⟩).1 =
      dualConeOfOp (conjOp C T) := by
  change dualConeOfOp (conjOp C (gammaCarrierOp
    ⟨coneOfFiniteRankOp (toFiniteRankLinearOp T), hx⟩)) = dualConeOfOp (conjOp C T)
  rw [gammaCarrierOp_eq_of ⟨coneOfFiniteRankOp (toFiniteRankLinearOp T), hx⟩ rfl]

theorem chiTransform_inv_app_dualConeOfOp (C : H ≃L[𝕜] H) {M : FinDimSubspaceCat 𝕜 H}
    {K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)} {S : finiteRankSubalgebra 𝕜 H}
    (hy : dualConeOfOp S ∈ ((deltaCrossConnection C).obj M).carrier K) :
    ((chiTransform C).inv.app (M, K) ⟨dualConeOfOp S, hy⟩).1 =
      coneOfFiniteRankOp (toFiniteRankLinearOp (invConjOp C S)) := by
  change coneOfFiniteRankOp (toFiniteRankLinearOp (invConjOp C
    (deltaCarrierOp ⟨dualConeOfOp S, hy⟩))) = _
  rw [deltaCarrierOp_eq_of ⟨dualConeOfOp S, hy⟩ rfl]

end ChiTransformSection

/-! ### 2. $\mathcal{M}$-Set Reciprocity, Linked Cones, and Cross-Connection Duality (Thm @ 318–320)
-/

section DualitySection

variable {𝕜 : Type u} {H : Type (max u v)} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma isIso_finDim_adjoint_iff {A B : FinDimSubspaceCat 𝕜 H} (f : A ⟶ B) :
    IsIso f ↔ IsIso (show B ⟶ A from LinearMap.adjoint (hom f)) := by
  have helper : ∀ {X Y : FinDimSubspaceCat 𝕜 H} (g : X ⟶ Y),
      IsIso g → IsIso (show Y ⟶ X from LinearMap.adjoint (hom g)) := by
    intro X Y g _
    refine ⟨⟨LinearMap.adjoint (hom (CategoryTheory.inv g)), ?_, ?_⟩⟩
    · change (LinearMap.adjoint (hom (CategoryTheory.inv g))).comp (LinearMap.adjoint (hom g)) =
        LinearMap.id
      rw [← LinearMap.adjoint_comp]
      change LinearMap.adjoint (hom (CategoryTheory.inv g ≫ g)) = LinearMap.id
      rw [IsIso.inv_hom_id]
      exact LinearMap.adjoint_id
    · change (LinearMap.adjoint (hom g)).comp (LinearMap.adjoint (hom (CategoryTheory.inv g))) =
        LinearMap.id
      rw [← LinearMap.adjoint_comp]
      change LinearMap.adjoint (hom (g ≫ CategoryTheory.inv g)) = LinearMap.id
      rw [IsIso.hom_inv_id]
      exact LinearMap.adjoint_id
  exact ⟨helper f, fun h ↦ by simpa [LinearMap.adjoint_adjoint] using helper _ h⟩

private lemma isIso_finDim_iff_bijective {𝕜' E : Type*} [DivisionRing 𝕜'] [AddCommGroup E]
    [Module 𝕜' E] {A B : FinDimSubspaceCat 𝕜' E} (f : A ⟶ B) :
    IsIso f ↔ Function.Bijective (hom f) := by
  refine ⟨fun _ ↦ ⟨fun a₁ a₂ h ↦ ?_, fun b ↦ ?_⟩, fun hbij ↦ ?_⟩
  · have h1 := congrArg (hom (CategoryTheory.inv f)) h
    simpa only [← FinDimSubspaceCat.comp_apply, IsIso.hom_inv_id, FinDimSubspaceCat.id_apply]
      using h1
  · refine ⟨hom (CategoryTheory.inv f) b, ?_⟩
    have h1 : hom (CategoryTheory.inv f ≫ f) b = hom (𝟙 B) b := by rw [IsIso.inv_hom_id]
    simpa only [FinDimSubspaceCat.comp_apply, FinDimSubspaceCat.id_apply] using h1
  · let e := LinearEquiv.ofBijective (hom f) hbij
    exact ⟨⟨e.symm.toLinearMap, LinearMap.ext e.left_inv, LinearMap.ext e.right_inv⟩⟩

private noncomputable def equivConjSubspaceC (C : H ≃L[𝕜] H) (M : FinDimSubspaceCat 𝕜 H) :
    M.toSubmodule ≃ (conjSubspaceC C M).toSubmodule where
  toFun m := ⟨C m.1, apply_mem_conjSubspaceC C m.2⟩
  invFun y := ⟨C.symm y.1, (mem_conjSubspaceC_iff C M y.1).mp y.2⟩
  left_inv m := Subtype.ext (C.symm_apply_apply m.1)
  right_inv y := Subtype.ext (C.apply_symm_apply y.1)

private noncomputable def equivInvConjSubspaceC (C : H ≃L[𝕜] H) (N : FinDimSubspaceCat 𝕜 H) :
    N.toSubmodule ≃ (invConjSubspaceC C N).toSubmodule where
  toFun n := ⟨C.symm n.1, symm_apply_mem_invConjSubspaceC C n.2⟩
  invFun x := ⟨C x.1, (mem_invConjSubspaceC_iff C N x.1).mp x.2⟩
  left_inv n := Subtype.ext (C.apply_symm_apply n.1)
  right_inv x := Subtype.ext (C.symm_apply_apply x.1)

private noncomputable def equivDualSubspace (N : FinDimSubspaceCat 𝕜 H) :
    N.toSubmodule ≃ (dualSubspace N).toSubmodule where
  toFun n := ⟨toDual 𝕜 H n.1, toDual_mem_dualSubspace n.2⟩
  invFun f := ⟨(toDual 𝕜 H).symm f.1, (mem_dualSubspace_iff N f.1).mp f.2⟩
  left_inv n := Subtype.ext ((toDual 𝕜 H).symm_apply_apply n.1)
  right_inv f := Subtype.ext ((toDual 𝕜 H).apply_symm_apply f.1)

/-- $\mathcal{M}$-set reciprocity for $\Gamma_C$ and $\Delta_C$ (`sn-article.tex:318–320`):
$M \in \mathcal{M}\Gamma_C(K) \iff K \in \mathcal{M}\Delta_C(M)$. -/
theorem gammaCrossConnection_mSet_iff_deltaCrossConnection_mSet (C : H ≃L[𝕜] H)
    (M : FinDimSubspaceCat 𝕜 H) (K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) :
    M ∈ ((gammaCrossConnection C).obj K).mSet ↔
      K ∈ ((deltaCrossConnection C).obj M).mSet := by
  let N := preDualSubspace K
  have hK : K = dualSubspace N := (dualSubspace_preDualSubspace K).symm
  rw [gammaCrossConnection_obj, deltaCrossConnection_obj, NormalDual.mem_mSet_mkObj_iff,
    NormalDual.mem_mSet_mkObj_iff]
  let f : conjSubspaceC C M ⟶ N :=
    { toFun := fun y ↦ ⟨N.toSubmodule.starProjection y.1, N.toSubmodule.starProjection_apply_mem _⟩
      map_add' := fun _ _ ↦ Subtype.ext (N.toSubmodule.starProjection.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (N.toSubmodule.starProjection.map_smul _ _) }
  let g : N ⟶ conjSubspaceC C M :=
    { toFun := fun n ↦ ⟨(conjSubspaceC C M).toSubmodule.starProjection n.1,
        (conjSubspaceC C M).toSubmodule.starProjection_apply_mem _⟩
      map_add' := fun _ _ ↦
        Subtype.ext ((conjSubspaceC C M).toSubmodule.starProjection.map_add _ _)
      map_smul' := fun _ _ ↦
        Subtype.ext ((conjSubspaceC C M).toSubmodule.starProjection.map_smul _ _) }
  have hfg : LinearMap.adjoint (hom f) = hom g := by
    rw [eq_comm, LinearMap.eq_adjoint_iff]
    intro n y
    change inner 𝕜 ((conjSubspaceC C M).toSubmodule.starProjection n.1) y.1 =
      inner 𝕜 n.1 (N.toSubmodule.starProjection y.1)
    rw [← ContinuousLinearMap.adjoint_inner_right (conjSubspaceC C M).toSubmodule.starProjection,
      (isSelfAdjoint_starProjection _).adjoint_eq,
      (conjSubspaceC C M).toSubmodule.starProjection_eq_self_iff.mpr y.2,
      ← ContinuousLinearMap.adjoint_inner_left N.toSubmodule.starProjection,
      (isSelfAdjoint_starProjection _).adjoint_eq,
      N.toSubmodule.starProjection_eq_self_iff.mpr n.2]
  have hgamma : IsIso ((coneOfFiniteRankOp (toFiniteRankLinearOp (conjStarProj C N))).app M) ↔
      IsIso f := by
    have hV : (coneOfFiniteRankOp (toFiniteRankLinearOp (conjStarProj C N))).vertex =
        invConjSubspaceC C N := by
      rw [coneOfFiniteRankOp_vertex, projSubspace_conjStarProj]
    have hisoV : IsIso ((coneOfFiniteRankOp (toFiniteRankLinearOp (conjStarProj C N))).app M) ↔
        IsIso ((coneOfFiniteRankOp (toFiniteRankLinearOp (conjStarProj C N))).app M ≫
          eqToHom hV) :=
      ⟨fun _ ↦ inferInstance, fun h ↦ by
        let _ := h
        have h' : IsIso (((coneOfFiniteRankOp (toFiniteRankLinearOp
            (conjStarProj C N))).app M ≫ eqToHom hV) ≫ eqToHom hV.symm) := inferInstance
        rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
        exact h'⟩
    rw [hisoV, isIso_finDim_iff_bijective, isIso_finDim_iff_bijective]
    have hcomp : (equivInvConjSubspaceC C N) ∘ (hom f) =
        (hom ((coneOfFiniteRankOp (toFiniteRankLinearOp (conjStarProj C N))).app M ≫
          eqToHom hV)) ∘ (equivConjSubspaceC C M).symm := by
      ext y
      change C.symm (N.toSubmodule.starProjection y.1) =
        (hom (eqToHom hV) (hom ((coneOfFiniteRankOp (toFiniteRankLinearOp
          (conjStarProj C N))).app M) ⟨C.symm y.1, _⟩) : H)
      rw [eqToHom_apply_coe, coneOfFiniteRankOp_app_apply_coe]
      change C.symm (N.toSubmodule.starProjection y.1) = (conjStarProj C N : H →L[𝕜] H) (C.symm y.1)
      rw [conjStarProj_apply, C.apply_symm_apply]
    have hbij : Function.Bijective ((equivInvConjSubspaceC C N) ∘ (hom f)) ↔
        Function.Bijective (hom f) := (equivInvConjSubspaceC C N).bijective.of_comp_iff' _
    have hbij' : Function.Bijective ((hom ((coneOfFiniteRankOp
          (toFiniteRankLinearOp (conjStarProj C N))).app M ≫ eqToHom hV)) ∘
          (equivConjSubspaceC C M).symm) ↔
        Function.Bijective (hom ((coneOfFiniteRankOp
          (toFiniteRankLinearOp (conjStarProj C N))).app M ≫ eqToHom hV)) :=
      (equivConjSubspaceC C M).symm.bijective.of_comp_iff _
    have heq := congrArg Function.Bijective hcomp
    simpa [hbij, hbij'] using heq.symm
  have hdelta : IsIso ((dualConeOfOp (starProjSubalgebra (conjSubspaceC C M))).app K) ↔
      IsIso g := by
    have hW_proj : projSubspace (toFiniteRankLinearOp (starProjSubalgebra (conjSubspaceC C M))) =
        conjSubspaceC C M := FinDimSubspaceCat.ext <| by
      ext x
      refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ (conjSubspaceC C M).toSubmodule.starProjection_apply_mem z,
        fun hx ↦ ⟨x, (conjSubspaceC C M).toSubmodule.starProjection_eq_self_iff.mpr hx⟩⟩
    have hW : (dualConeOfOp (starProjSubalgebra (conjSubspaceC C M))).vertex =
        dualSubspace (conjSubspaceC C M) := by
      rw [dualConeOfOp_vertex, adjointFinRankOp_starProjSubalgebra, hW_proj]
    have hisoW : IsIso ((dualConeOfOp (starProjSubalgebra (conjSubspaceC C M))).app
          (dualSubspace N)) ↔
        IsIso ((dualConeOfOp (starProjSubalgebra (conjSubspaceC C M))).app (dualSubspace N) ≫
          eqToHom hW) :=
      ⟨fun _ ↦ inferInstance, fun h ↦ by
        let _ := h
        have h' : IsIso (((dualConeOfOp (starProjSubalgebra
            (conjSubspaceC C M))).app (dualSubspace N) ≫ eqToHom hW) ≫ eqToHom hW.symm) :=
          inferInstance
        rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h'
        exact h'⟩
    have hK' : ∀ {A : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)} (hA : A = dualSubspace N),
        IsIso ((dualConeOfOp (starProjSubalgebra (conjSubspaceC C M))).app A) ↔
        Function.Bijective (hom ((dualConeOfOp (starProjSubalgebra (conjSubspaceC C M))).app
          (dualSubspace N) ≫ eqToHom hW)) := by
      rintro A rfl
      exact hisoW.trans (isIso_finDim_iff_bijective _)
    rw [hK' hK, isIso_finDim_iff_bijective]
    have hcomp : (equivDualSubspace (conjSubspaceC C M)) ∘ (hom g) =
        (hom ((dualConeOfOp (starProjSubalgebra (conjSubspaceC C M))).app
          (dualSubspace N) ≫ eqToHom hW)) ∘ (equivDualSubspace N) := by
      funext n
      apply Subtype.ext
      change toDual 𝕜 H ((conjSubspaceC C M).toSubmodule.starProjection n.1) =
        (hom (eqToHom hW) (hom ((dualConeOfOp (starProjSubalgebra
          (conjSubspaceC C M))).app (dualSubspace N))
          ⟨toDual 𝕜 H n.1, toDual_mem_dualSubspace n.2⟩) : StrongDual 𝕜 H)
      rw [eqToHom_apply_coe, dualConeOfOp_app_toDual, coe_starProjSubalgebra,
        (isSelfAdjoint_starProjection _).adjoint_eq]
    have hbijL : Function.Bijective ((equivDualSubspace (conjSubspaceC C M)) ∘ (hom g)) ↔
        Function.Bijective (hom g) :=
      (equivDualSubspace (conjSubspaceC C M)).bijective.of_comp_iff' _
    have hbijR : Function.Bijective ((hom ((dualConeOfOp
          (starProjSubalgebra (conjSubspaceC C M))).app (dualSubspace N) ≫ eqToHom hW)) ∘
          (equivDualSubspace N)) ↔
        Function.Bijective (hom ((dualConeOfOp
          (starProjSubalgebra (conjSubspaceC C M))).app (dualSubspace N) ≫ eqToHom hW)) :=
      (equivDualSubspace N).bijective.of_comp_iff _
    have heq := congrArg Function.Bijective hcomp
    simpa [hbijL, hbijR] using heq.symm
  have hf_g : IsIso f ↔ IsIso g := by
    rw [isIso_finDim_adjoint_iff f]
    exact eq_iff_iff.mp (congrArg (IsIso (C := FinDimSubspaceCat 𝕜 H)) hfg)
  exact hgamma.trans (hf_g.trans hdelta.symm)

/-- Characterization of pairs of linked cones $\tilde{S}\Gamma_C$ (`sn-article.tex:321–322`):
$(γ, \mathrm{op}\;τ) \in \tilde{S}\Gamma_C$ iff $(γ, \mathrm{op}\;τ) =
(\gamma^T, \mathrm{op}\;\tau^{C^{-1} T C})$ for some $T \in \mathcal{S}$. -/
theorem mem_linkedCones_chiTransform_iff (C : H ≃L[𝕜] H)
    {p : Cone (FinDimSubspaceCat 𝕜 H) × (Cone (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)))ᵐᵒᵖ} :
    p ∈ LinkedCones (chiTransform C) ↔
      ∃ T : finiteRankSubalgebra 𝕜 H,
        p = (coneOfFiniteRankOp (toFiniteRankLinearOp T),
          MulOpposite.op (dualConeOfOp (conjOp C T))) := by
  constructor
  · rw [mem_linkedCones_iff]
    rintro ⟨M, K, hc, hchi⟩
    let x : ((gammaCrossConnection C).obj K).carrier M := ⟨p.1, hc⟩
    refine ⟨gammaCarrierOp x, Prod.ext (gammaCarrierOp_spec x).1 ?_⟩
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_op, ← hchi]
    change dualConeOfOp (conjOp C (gammaCarrierOp x)) =
      dualConeOfOp (conjOp C (gammaCarrierOp x))
    rfl
  · rintro ⟨T, rfl⟩
    let M : FinDimSubspaceCat 𝕜 H := projSubspace (toFiniteRankLinearOp T)
    let N : FinDimSubspaceCat 𝕜 H := kerOrthSubspace (conjOp C T)
    let K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H) := dualSubspace N
    have hTQ : T * conjStarProj C (preDualSubspace K) = T := by
      rw [preDualSubspace_dualSubspace]
      apply Subtype.ext; ext x
      have hmul := congrArg (fun φ : finiteRankSubalgebra 𝕜 H ↦ (φ : H →L[𝕜] H) (C x))
        (mul_starProjSubalgebra_kerOrth (conjOp C T))
      change (conjOp C T : H →L[𝕜] H) (N.toSubmodule.starProjection (C x)) =
        (conjOp C T : H →L[𝕜] H) (C x) at hmul
      rw [conjOp_apply, conjOp_apply, C.symm_apply_apply] at hmul
      simpa [NonUnitalSubalgebra.coe_mul, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, conjStarProj_apply] using C.injective hmul
    have hMT : starProjSubalgebra M * T = T := by
      apply Subtype.ext; ext x
      exact M.toSubmodule.starProjection_eq_self_iff.mpr ⟨x, rfl⟩
    have hc : coneOfFiniteRankOp (toFiniteRankLinearOp T) ∈
        ((gammaCrossConnection C).obj K).carrier M :=
      (mem_gammaCrossConnection_carrier_iff C M K _).mpr ⟨T, rfl, hTQ, hMT⟩
    exact (mem_linkedCones_iff _).mpr
      ⟨M, K, hc, (chiTransform_hom_app_coneOfFiniteRankOp C hc).trans rfl⟩

/-- **Theorem (`sn-article.tex:318–320`)**: for every invertible bounded operator `C` on `H`,
$(\Delta_C, \chi_C)$ is the cross-connection duality associated to $\Gamma_C$. -/
theorem isCrossConnectionDuality_gamma_delta (C : H ≃L[𝕜] H) :
    Semigroup.IsCrossConnectionDuality (gammaCrossConnection C) (deltaCrossConnection C)
      (chiTransform C) where
  isCrossConnection_left := isCrossConnection_gammaCrossConnection C
  isCrossConnection_right := isCrossConnection_deltaCrossConnection C
  mSet_iff M K := gammaCrossConnection_mSet_iff_deltaCrossConnection_mSet C M K
  mul_mem {p q} hp hq := by
    obtain ⟨T₁, rfl⟩ := (mem_linkedCones_chiTransform_iff C).mp hp
    obtain ⟨T₂, rfl⟩ := (mem_linkedCones_chiTransform_iff C).mp hq
    refine (mem_linkedCones_chiTransform_iff C).mpr ⟨T₂ * T₁, Prod.ext ?_ ?_⟩
    · rw [Prod.fst_mul, coneOfFiniteRankOp_mul, toFiniteRankLinearOp_mul]
    · apply MulOpposite.unop_injective
      rw [Prod.snd_mul, MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op,
        MulOpposite.unop_op, dualConeOfOp_mul, conjOp_mul]
  exists_inv_mem {p} hp := by
    obtain ⟨T, rfl⟩ := (mem_linkedCones_chiTransform_iff C).mp hp
    obtain ⟨U, hU⟩ := IsRegularSemigroup.isRegular T
    refine ⟨(coneOfFiniteRankOp (toFiniteRankLinearOp U),
      MulOpposite.op (dualConeOfOp (conjOp C U))),
      (mem_linkedCones_chiTransform_iff C).mpr ⟨U, rfl⟩, ?_⟩
    rw [isInnerInverse_iff]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_mul, Prod.fst_mul, coneOfFiniteRankOp_mul, coneOfFiniteRankOp_mul,
        ← toFiniteRankLinearOp_mul, ← toFiniteRankLinearOp_mul, ← mul_assoc, hU.eq]
    · apply MulOpposite.unop_injective
      simp only [Prod.snd_mul, MulOpposite.unop_mul, MulOpposite.unop_op, dualConeOfOp_mul,
        ← conjOp_mul, ← mul_assoc]
      rw [hU.eq]

end DualitySection

/-! ### 3. Cross-Connection Algebra $\tilde{S}\Gamma_C$, $\eta$, and Normed Algebra Structure
(`sn-article.tex:321–340`) -/

/-- The cross-connection semigroup and normed algebra $\tilde{S}\Gamma_C$ of pairs of linked
cones determined by $\Gamma_C$ (`sn-article.tex:321–340`). -/
@[ext]
structure LinkedConeSubalgebra {𝕜 : Type u} {H : Type (max u v)} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (C : H ≃L[𝕜] H) where
  /-- Underlying pair `(γ, MulOpposite.op τ)` in `Cone C' × (Cone D')ᵐᵒᵖ`. -/
  toPair : Cone (FinDimSubspaceCat 𝕜 H) × (Cone (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)))ᵐᵒᵖ
  /-- Membership witness in `Semigroup.LinkedCones (chiTransform C)`. -/
  mem_linkedCones : toPair ∈ LinkedCones (chiTransform C)

section LinkedConeSubalgebraAPI

variable {𝕜 : Type u} {H : Type (max u v)} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Embedding $\eta(T) = (\gamma^T, \tau^{C^{-1} T C}) \in \tilde{S}\Gamma_C$ for
$T \in \mathcal{S}$ (`sn-article.tex:321–322`). -/
noncomputable def etaLinked (C : H ≃L[𝕜] H) (T : finiteRankSubalgebra 𝕜 H) :
    LinkedConeSubalgebra C where
  toPair := (coneOfFiniteRankOp (toFiniteRankLinearOp T),
    MulOpposite.op (dualConeOfOp (conjOp C T)))
  mem_linkedCones := (mem_linkedCones_chiTransform_iff C).mpr ⟨T, rfl⟩

theorem etaLinked_def (C : H ≃L[𝕜] H) (T : finiteRankSubalgebra 𝕜 H) :
    etaLinked C T = ⟨(coneOfFiniteRankOp (toFiniteRankLinearOp T),
      MulOpposite.op (dualConeOfOp (conjOp C T))),
      (mem_linkedCones_chiTransform_iff C).mpr ⟨T, rfl⟩⟩ := by rfl

@[simp, grind =]
theorem etaLinked_toPair_fst (C : H ≃L[𝕜] H) (T : finiteRankSubalgebra 𝕜 H) :
    (etaLinked C T).toPair.1 = coneOfFiniteRankOp (toFiniteRankLinearOp T) := by rfl

@[simp, grind =]
theorem etaLinked_toPair_snd (C : H ≃L[𝕜] H) (T : finiteRankSubalgebra 𝕜 H) :
    (etaLinked C T).toPair.2.unop = dualConeOfOp (conjOp C T) := by rfl

theorem etaLinked_injective (C : H ≃L[𝕜] H) : Function.Injective (etaLinked C) :=
  fun _ _ h ↦ toFiniteRankLinearOp_injective <| coneOfFiniteRankOp_injective <|
    congrArg (fun p : LinkedConeSubalgebra C ↦ p.toPair.1) h

/-- Recover the unique $T \in \mathcal{S}$ corresponding to a linked cone pair
$p \in \tilde{S}\Gamma_C$. -/
noncomputable def linkedConeOp (C : H ≃L[𝕜] H) (p : LinkedConeSubalgebra C) :
    finiteRankSubalgebra 𝕜 H :=
  Classical.choose ((mem_linkedCones_chiTransform_iff C).mp p.mem_linkedCones)

theorem linkedConeOp_spec (C : H ≃L[𝕜] H) (p : LinkedConeSubalgebra C) :
    p.toPair = (coneOfFiniteRankOp (toFiniteRankLinearOp (linkedConeOp C p)),
      MulOpposite.op (dualConeOfOp (conjOp C (linkedConeOp C p)))) :=
  Classical.choose_spec ((mem_linkedCones_chiTransform_iff C).mp p.mem_linkedCones)

@[simp]
theorem etaLinked_linkedConeOp (C : H ≃L[𝕜] H) (p : LinkedConeSubalgebra C) :
    etaLinked C (linkedConeOp C p) = p :=
  LinkedConeSubalgebra.ext (linkedConeOp_spec C p).symm

@[simp]
theorem linkedConeOp_etaLinked (C : H ≃L[𝕜] H) (T : finiteRankSubalgebra 𝕜 H) :
    linkedConeOp C (etaLinked C T) = T :=
  etaLinked_injective C (etaLinked_linkedConeOp C (etaLinked C T))

theorem linkedConeOp_injective (C : H ≃L[𝕜] H) : Function.Injective (linkedConeOp C) :=
  fun p₁ p₂ h ↦ by rw [← etaLinked_linkedConeOp C p₁, ← etaLinked_linkedConeOp C p₂, h]

/-- Project a linked cone pair `(γ, τ) ∈ \tilde{S}\Gamma_C` to its first bounded cone `γ`. -/
noncomputable def LinkedConeSubalgebra.toBoundedCone {C : H ≃L[𝕜] H} (p : LinkedConeSubalgebra C) :
    BoundedCone 𝕜 H :=
  ⟨p.toPair.1, by
    rw [linkedConeOp_spec C p]
    simpa only [boundedConeOfOp_toCone] using (boundedConeOfOp (linkedConeOp C p)).isBounded⟩

@[simp, grind =]
theorem LinkedConeSubalgebra.toBoundedCone_etaLinked (C : H ≃L[𝕜] H)
    (T : finiteRankSubalgebra 𝕜 H) :
    (etaLinked C T).toBoundedCone = boundedConeOfOp T :=
  BoundedCone.ext ((etaLinked_toPair_fst C T).trans (boundedConeOfOp_toCone T).symm)

/-- Project a linked cone pair `(γ, τ) ∈ \tilde{S}\Gamma_C` to its dual bounded cone `τ`. -/
noncomputable def LinkedConeSubalgebra.toDualBoundedCone {C : H ≃L[𝕜] H}
    (p : LinkedConeSubalgebra C) : DualBoundedCone 𝕜 H :=
  ⟨p.toPair.2.unop, by
    rw [linkedConeOp_spec C p]
    simpa only [MulOpposite.unop_op, dualBoundedConeOfOp_toCone] using
      (dualBoundedConeOfOp (conjOp C (linkedConeOp C p))).isDualBounded⟩

@[simp, grind =]
theorem LinkedConeSubalgebra.toDualBoundedCone_etaLinked (C : H ≃L[𝕜] H)
    (T : finiteRankSubalgebra 𝕜 H) :
    (etaLinked C T).toDualBoundedCone = dualBoundedConeOfOp (conjOp C T) :=
  DualBoundedCone.ext ((etaLinked_toPair_snd C T).trans (dualBoundedConeOfOp_toCone _).symm)

namespace LinkedConeSubalgebra

noncomputable instance instMul {C : H ≃L[𝕜] H} : Mul (LinkedConeSubalgebra C) where
  mul p q := ⟨p.toPair * q.toPair,
    (isCrossConnectionDuality_gamma_delta C).mul_mem p.mem_linkedCones q.mem_linkedCones⟩

@[simp, grind =]
theorem mul_toPair {C : H ≃L[𝕜] H} (p q : LinkedConeSubalgebra C) :
    (p * q).toPair = p.toPair * q.toPair := by rfl

noncomputable instance instZero {C : H ≃L[𝕜] H} : Zero (LinkedConeSubalgebra C) :=
  ⟨etaLinked C 0⟩

noncomputable instance instAdd {C : H ≃L[𝕜] H} : Add (LinkedConeSubalgebra C) where
  add p q := etaLinked C (linkedConeOp C p + linkedConeOp C q)

noncomputable instance instNeg {C : H ≃L[𝕜] H} : Neg (LinkedConeSubalgebra C) where
  neg p := etaLinked C (-linkedConeOp C p)

noncomputable instance instSub {C : H ≃L[𝕜] H} : Sub (LinkedConeSubalgebra C) where
  sub p q := etaLinked C (linkedConeOp C p - linkedConeOp C q)

noncomputable instance instSMulNat {C : H ≃L[𝕜] H} : SMul ℕ (LinkedConeSubalgebra C) where
  smul n p := etaLinked C (n • linkedConeOp C p)

noncomputable instance instSMulInt {C : H ≃L[𝕜] H} : SMul ℤ (LinkedConeSubalgebra C) where
  smul z p := etaLinked C (z • linkedConeOp C p)

noncomputable instance instSMul {C : H ≃L[𝕜] H} : SMul 𝕜 (LinkedConeSubalgebra C) where
  smul k p := etaLinked C (k • linkedConeOp C p)

end LinkedConeSubalgebra

@[simp, grind =]
theorem linkedConeOp_zero (C : H ≃L[𝕜] H) :
    linkedConeOp C (0 : LinkedConeSubalgebra C) = 0 :=
  linkedConeOp_etaLinked C 0

@[simp, grind =]
theorem linkedConeOp_add (C : H ≃L[𝕜] H) (p q : LinkedConeSubalgebra C) :
    linkedConeOp C (p + q) = linkedConeOp C p + linkedConeOp C q :=
  linkedConeOp_etaLinked C _

@[simp, grind =]
theorem linkedConeOp_neg (C : H ≃L[𝕜] H) (p : LinkedConeSubalgebra C) :
    linkedConeOp C (-p) = -linkedConeOp C p :=
  linkedConeOp_etaLinked C _

@[simp, grind =]
theorem linkedConeOp_sub (C : H ≃L[𝕜] H) (p q : LinkedConeSubalgebra C) :
    linkedConeOp C (p - q) = linkedConeOp C p - linkedConeOp C q :=
  linkedConeOp_etaLinked C _

@[simp]
theorem linkedConeOp_nsmul (C : H ≃L[𝕜] H) (n : ℕ) (p : LinkedConeSubalgebra C) :
    linkedConeOp C (n • p) = n • linkedConeOp C p :=
  linkedConeOp_etaLinked C _

@[simp]
theorem linkedConeOp_zsmul (C : H ≃L[𝕜] H) (z : ℤ) (p : LinkedConeSubalgebra C) :
    linkedConeOp C (z • p) = z • linkedConeOp C p :=
  linkedConeOp_etaLinked C _

@[simp, grind =]
theorem linkedConeOp_smul (C : H ≃L[𝕜] H) (k : 𝕜) (p : LinkedConeSubalgebra C) :
    linkedConeOp C (k • p) = k • linkedConeOp C p :=
  linkedConeOp_etaLinked C _

@[simp, grind =]
theorem linkedConeOp_mul (C : H ≃L[𝕜] H) (p q : LinkedConeSubalgebra C) :
    linkedConeOp C (p * q) = linkedConeOp C q * linkedConeOp C p := by
  apply etaLinked_injective C
  apply LinkedConeSubalgebra.ext
  rw [etaLinked_linkedConeOp, LinkedConeSubalgebra.mul_toPair]
  conv_lhs => rw [linkedConeOp_spec C p, linkedConeOp_spec C q]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_mul, coneOfFiniteRankOp_mul, etaLinked_toPair_fst, toFiniteRankLinearOp_mul]
  · apply MulOpposite.unop_injective
    rw [Prod.snd_mul, MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op,
      dualConeOfOp_mul, etaLinked_toPair_snd, conjOp_mul]

@[simp, grind =]
theorem etaLinked_zero (C : H ≃L[𝕜] H) : etaLinked C 0 = 0 := by rfl

@[simp, grind =]
theorem etaLinked_add (C : H ≃L[𝕜] H) (T₁ T₂ : finiteRankSubalgebra 𝕜 H) :
    etaLinked C (T₁ + T₂) = etaLinked C T₁ + etaLinked C T₂ :=
  linkedConeOp_injective C (by simp)

@[simp, grind =]
theorem etaLinked_neg (C : H ≃L[𝕜] H) (T : finiteRankSubalgebra 𝕜 H) :
    etaLinked C (-T) = -etaLinked C T :=
  linkedConeOp_injective C (by simp)

@[simp, grind =]
theorem etaLinked_sub (C : H ≃L[𝕜] H) (T₁ T₂ : finiteRankSubalgebra 𝕜 H) :
    etaLinked C (T₁ - T₂) = etaLinked C T₁ - etaLinked C T₂ :=
  linkedConeOp_injective C (by simp)

@[simp, grind =]
theorem etaLinked_smul (C : H ≃L[𝕜] H) (k : 𝕜) (T : finiteRankSubalgebra 𝕜 H) :
    etaLinked C (k • T) = k • etaLinked C T :=
  linkedConeOp_injective C (by simp)

@[simp, grind =]
theorem etaLinked_mul (C : H ≃L[𝕜] H) (T₁ T₂ : finiteRankSubalgebra 𝕜 H) :
    etaLinked C T₁ * etaLinked C T₂ = etaLinked C (T₂ * T₁) :=
  linkedConeOp_injective C (by simp)

namespace LinkedConeSubalgebra

noncomputable instance instNonUnitalRing {C : H ≃L[𝕜] H} :
    NonUnitalRing (LinkedConeSubalgebra C) :=
  Function.Injective.nonUnitalRing (fun p ↦ MulOpposite.op (linkedConeOp C p))
    (MulOpposite.op_injective.comp (linkedConeOp_injective C)) (by simp) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by rw [linkedConeOp_mul, MulOpposite.op_mul]) (fun _ ↦ by simp)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

noncomputable instance instModule {C : H ≃L[𝕜] H} : Module 𝕜 (LinkedConeSubalgebra C) :=
  Function.Injective.module 𝕜 ⟨⟨linkedConeOp C, linkedConeOp_zero C⟩, linkedConeOp_add C⟩
    (linkedConeOp_injective C) (linkedConeOp_smul C)

noncomputable instance instSMulCommClass {C : H ≃L[𝕜] H} :
    SMulCommClass 𝕜 (LinkedConeSubalgebra C) (LinkedConeSubalgebra C) :=
  ⟨fun k p q ↦ linkedConeOp_injective C (by
    change linkedConeOp C (k • (p * q)) = linkedConeOp C (p * (k • q))
    rw [linkedConeOp_smul, linkedConeOp_mul, linkedConeOp_mul, linkedConeOp_smul,
      smul_mul_assoc])⟩

noncomputable instance instIsScalarTower {C : H ≃L[𝕜] H} :
    IsScalarTower 𝕜 (LinkedConeSubalgebra C) (LinkedConeSubalgebra C) :=
  ⟨fun k p q ↦ linkedConeOp_injective C (by
    change linkedConeOp C ((k • p) * q) = linkedConeOp C (k • (p * q))
    rw [linkedConeOp_smul, linkedConeOp_mul, linkedConeOp_mul, linkedConeOp_smul,
      mul_smul_comm])⟩

noncomputable instance instIsRegularSemigroup {C : H ≃L[𝕜] H} :
    IsRegularSemigroup (LinkedConeSubalgebra C) where
  isRegular p := by
    obtain ⟨U, hU⟩ := IsRegularSemigroup.isRegular (linkedConeOp C p)
    exact ⟨etaLinked C U, linkedConeOp_injective C (by simpa [← mul_assoc] using hU)⟩

/-- Norm $\lVert (\gamma, \tau) \rVert = \max \{\lVert \gamma \rVert, \lVert \tau \rVert\}$ on
`LinkedConeSubalgebra C` (`sn-article.tex:339`). -/
noncomputable instance instNorm {C : H ≃L[𝕜] H} : Norm (LinkedConeSubalgebra C) :=
  ⟨fun p ↦ max ‖p.toBoundedCone‖ ‖p.toDualBoundedCone‖⟩

theorem norm_def {C : H ≃L[𝕜] H} (p : LinkedConeSubalgebra C) :
    ‖p‖ = max ‖p.toBoundedCone‖ ‖p.toDualBoundedCone‖ := by rfl

theorem norm_eq_max_norm_op {C : H ≃L[𝕜] H} (p : LinkedConeSubalgebra C) :
    ‖p‖ = max ‖linkedConeOp C p‖ ‖conjOp C (linkedConeOp C p)‖ := by
  have hp : p = etaLinked C (linkedConeOp C p) := (etaLinked_linkedConeOp C p).symm
  conv_lhs => rw [hp]
  rw [norm_def, toBoundedCone_etaLinked, toDualBoundedCone_etaLinked,
    BoundedCone.norm_boundedCone_eq, DualBoundedCone.norm_dualBoundedCone_eq,
    boundedConeOp_boundedConeOfOp, dualBoundedConeOp_dualBoundedConeOfOp]

private lemma norm_zero_eq {C : H ≃L[𝕜] H} : ‖(0 : LinkedConeSubalgebra C)‖ = 0 := by
  rw [norm_eq_max_norm_op, linkedConeOp_zero, conjOp_zero, norm_zero, max_self]

private lemma norm_eq_max_op_sub {C : H ≃L[𝕜] H} (p q : LinkedConeSubalgebra C) :
    ‖p - q‖ = max ‖linkedConeOp C p - linkedConeOp C q‖
      ‖conjOp C (linkedConeOp C p) - conjOp C (linkedConeOp C q)‖ := by
  rw [norm_eq_max_norm_op, linkedConeOp_sub, conjOp_sub]

noncomputable instance instNonUnitalNormedRing {C : H ≃L[𝕜] H} :
    NonUnitalNormedRing (LinkedConeSubalgebra C) where
  dist p q := ‖p - q‖
  dist_self p := by simp [norm_zero_eq]
  dist_comm p q := by simp only [norm_eq_max_op_sub, norm_sub_rev]
  dist_triangle p q r := by
    simp only [norm_eq_max_op_sub]
    refine max_le ?_ ?_
    · exact (norm_sub_le_norm_sub_add_norm_sub _ (linkedConeOp C q) _).trans
        (add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact (norm_sub_le_norm_sub_add_norm_sub _ (conjOp C (linkedConeOp C q)) _).trans
        (add_le_add (le_max_right _ _) (le_max_right _ _))
  eq_of_dist_eq_zero {p q} h := by
    rw [norm_eq_max_op_sub] at h
    have hle : ‖linkedConeOp C p - linkedConeOp C q‖ ≤ 0 := h ▸ le_max_left _ _
    exact linkedConeOp_injective C
      (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))))
  dist_eq p q := by
    rw [norm_eq_max_op_sub, norm_eq_max_norm_op, linkedConeOp_add, linkedConeOp_neg,
      conjOp_add, conjOp_neg, neg_add_eq_sub, neg_add_eq_sub, norm_sub_rev,
      norm_sub_rev (conjOp C (linkedConeOp C q))]
  norm_mul_le p q := by
    rw [norm_eq_max_norm_op, norm_eq_max_norm_op, norm_eq_max_norm_op, linkedConeOp_mul, conjOp_mul]
    refine max_le ?_ ?_
    · refine (norm_mul_le _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _)
        (le_trans (norm_nonneg _) (le_max_left _ _))
    · refine (norm_mul_le _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _)
        (le_trans (norm_nonneg _) (le_max_left _ _))

noncomputable instance instNormedSpace {C : H ≃L[𝕜] H} :
    NormedSpace 𝕜 (LinkedConeSubalgebra C) where
  toModule := instModule
  norm_smul_le k p := by
    rw [norm_eq_max_norm_op, norm_eq_max_norm_op, linkedConeOp_smul, conjOp_smul, norm_smul,
      norm_smul, mul_max_of_nonneg _ _ (norm_nonneg k)]

end LinkedConeSubalgebra

/-- Norm identity $\lVert (\gamma, \tau) \rVert = \max \{ \sup_M \lVert\gamma(M)\rVert,
\sup_{K'} \lVert\tau(K')\rVert \}$ (`sn-article.tex:339`). -/
theorem norm_linkedConeSubalgebra_eq_max_iSup {C : H ≃L[𝕜] H} (p : LinkedConeSubalgebra C) :
    ‖p‖ = max (⨆ M : FinDimSubspaceCat 𝕜 H,
        ‖(hom (p.toBoundedCone.toCone.app M)).toContinuousLinearMap‖)
      (⨆ K' : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H),
        ContinuousLinearMap.opNorm (𝕜 := 𝕜) (𝕜₂ := 𝕜)
          (E := K'.toSubmodule) (F := p.toDualBoundedCone.toCone.vertex.toSubmodule)
          ((hom (p.toDualBoundedCone.toCone.app K')).toContinuousLinearMap)) := by
  rw [LinkedConeSubalgebra.norm_def, norm_boundedCone_eq_iSup]
  congr 1
  exact norm_dualBoundedCone_eq_iSup p.toDualBoundedCone

@[simp, grind =]
theorem norm_etaLinked (C : H ≃L[𝕜] H) (T : finiteRankSubalgebra 𝕜 H) :
    ‖etaLinked C T‖ = max ‖(T : H →L[𝕜] H)‖ ‖(conjOp C T : H →L[𝕜] H)‖ := by
  rw [LinkedConeSubalgebra.norm_eq_max_norm_op, linkedConeOp_etaLinked]; rfl

theorem norm_etaLinked_bounds (C : H ≃L[𝕜] H) (T : finiteRankSubalgebra 𝕜 H) :
    ‖(T : H →L[𝕜] H)‖ ≤ ‖etaLinked C T‖ ∧
      ‖etaLinked C T‖ ≤
        max 1 (‖(C : H →L[𝕜] H)‖ * ‖(C.symm : H →L[𝕜] H)‖) * ‖(T : H →L[𝕜] H)‖ := by
  rw [norm_etaLinked]
  refine ⟨le_max_left _ _, max_le ?_ ?_⟩
  · exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
  · have hconj : ‖(conjOp C T : H →L[𝕜] H)‖ ≤
        ‖(C : H →L[𝕜] H)‖ * ‖(C.symm : H →L[𝕜] H)‖ * ‖(T : H →L[𝕜] H)‖ := by
      rw [conjOp_def]
      calc ‖(C : H →L[𝕜] H).comp ((T : H →L[𝕜] H).comp (C.symm : H →L[𝕜] H))‖
          ≤ ‖(C : H →L[𝕜] H)‖ * ‖(T : H →L[𝕜] H).comp (C.symm : H →L[𝕜] H)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖(C : H →L[𝕜] H)‖ * (‖(T : H →L[𝕜] H)‖ * ‖(C.symm : H →L[𝕜] H)‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ = ‖(C : H →L[𝕜] H)‖ * ‖(C.symm : H →L[𝕜] H)‖ * ‖(T : H →L[𝕜] H)‖ := by ring
    exact hconj.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Semigroup isomorphism $\tilde{S}\Gamma_C \simeq^* \mathcal{S}^{\mathrm{op}}$
(`sn-article.tex:324–326`). -/
noncomputable def etaMulEquiv (C : H ≃L[𝕜] H) :
    LinkedConeSubalgebra C ≃* (finiteRankSubalgebra 𝕜 H)ᵐᵒᵖ where
  toFun p := MulOpposite.op (linkedConeOp C p)
  invFun T := etaLinked C T.unop
  left_inv := etaLinked_linkedConeOp C
  right_inv T := MulOpposite.unop_injective (linkedConeOp_etaLinked C T.unop)
  map_mul' p q := by rw [linkedConeOp_mul, MulOpposite.op_mul]

@[simp, grind =]
theorem etaMulEquiv_apply (C : H ≃L[𝕜] H) (p : LinkedConeSubalgebra C) :
    etaMulEquiv C p = MulOpposite.op (linkedConeOp C p) := by rfl

@[simp, grind =]
theorem etaMulEquiv_symm_apply (C : H ≃L[𝕜] H) (T : (finiteRankSubalgebra 𝕜 H)ᵐᵒᵖ) :
    (etaMulEquiv C).symm T = etaLinked C T.unop := by rfl

/-- Vector space isomorphism $\tilde{S}\Gamma_C \simeq_l \mathcal{S}$
(`sn-article.tex:327–337`, Proposition at lines 334–337). -/
noncomputable def etaLinearEquiv (C : H ≃L[𝕜] H) :
    LinkedConeSubalgebra C ≃ₗ[𝕜] finiteRankSubalgebra 𝕜 H where
  toFun := linkedConeOp C
  invFun := etaLinked C
  left_inv := etaLinked_linkedConeOp C
  right_inv := linkedConeOp_etaLinked C
  map_add' := linkedConeOp_add C
  map_smul' := linkedConeOp_smul C

@[simp, grind =]
theorem etaLinearEquiv_apply (C : H ≃L[𝕜] H) (p : LinkedConeSubalgebra C) :
    etaLinearEquiv C p = linkedConeOp C p := by rfl

@[simp, grind =]
theorem etaLinearEquiv_symm_apply (C : H ≃L[𝕜] H) (T : finiteRankSubalgebra 𝕜 H) :
    (etaLinearEquiv C).symm T = etaLinked C T := by rfl

/-- **Proposition (`sn-article.tex:334–337`)**: non-unital $\mathbf{K}$-algebra isomorphism
$\tilde{S}\Gamma_C \simeq_{\mathrm{na}} \mathcal{S}^{\mathrm{op}}$ (combining the regular semigroup
and vector-space isomorphisms induced by $\eta$). -/
noncomputable def etaNonUnitalAlgEquiv (C : H ≃L[𝕜] H) :
    LinkedConeSubalgebra C ≃ₙₐ[𝕜] (finiteRankSubalgebra 𝕜 H)ᵐᵒᵖ where
  toFun p := MulOpposite.op (linkedConeOp C p)
  invFun T := etaLinked C T.unop
  left_inv := etaLinked_linkedConeOp C
  right_inv T := MulOpposite.unop_injective (linkedConeOp_etaLinked C T.unop)
  map_mul' p q := by rw [linkedConeOp_mul, MulOpposite.op_mul]
  map_add' p q := by rw [linkedConeOp_add, MulOpposite.op_add]
  map_smul' k p := by rw [linkedConeOp_smul, MulOpposite.op_smul]

@[simp, grind =]
theorem etaNonUnitalAlgEquiv_apply (C : H ≃L[𝕜] H) (p : LinkedConeSubalgebra C) :
    etaNonUnitalAlgEquiv C p = MulOpposite.op (linkedConeOp C p) := by rfl

@[simp, grind =]
theorem etaNonUnitalAlgEquiv_symm_apply (C : H ≃L[𝕜] H) (T : (finiteRankSubalgebra 𝕜 H)ᵐᵒᵖ) :
    (etaNonUnitalAlgEquiv C).symm T = etaLinked C T.unop := by rfl

end LinkedConeSubalgebraAPI

/-! ### 4. Unitary Operators and Normed Algebra Isometric Isomorphism (Thm @ 346–348) -/

section UnitaryIsometrySection

variable {𝕜 : Type u} {H : Type (max u v)} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

private lemma adjoint_eq_symm_of_mem_unitary {C : H ≃L[𝕜] H}
    (hU : (C : H →L[𝕜] H) ∈ unitary (H →L[𝕜] H)) :
    (C : H →L[𝕜] H)† = (C.symm : H →L[𝕜] H) := by
  let u : unitary (H →L[𝕜] H) := ⟨(C : H →L[𝕜] H), hU⟩
  have hL : (C : H →L[𝕜] H)† * (C : H →L[𝕜] H) = 1 := by
    simpa [ContinuousLinearMap.star_eq_adjoint] using u.property.1
  have hCS : (C : H →L[𝕜] H) * (C.symm : H →L[𝕜] H) = 1 := ContinuousLinearMap.ext fun x ↦ by
    change C (C.symm x) = x; simp
  calc (C : H →L[𝕜] H)† = (C : H →L[𝕜] H)† * 1 := (mul_one _).symm
    _ = (C : H →L[𝕜] H)† * ((C : H →L[𝕜] H) * (C.symm : H →L[𝕜] H)) := by rw [hCS]
    _ = ((C : H →L[𝕜] H)† * (C : H →L[𝕜] H)) * (C.symm : H →L[𝕜] H) := (mul_assoc _ _ _).symm
    _ = 1 * (C.symm : H →L[𝕜] H) := by rw [hL]
    _ = (C.symm : H →L[𝕜] H) := one_mul _

/-- When `(C : H →L[𝕜] H) ∈ unitary (H →L[𝕜] H)`, conjugation `conjOp C T` equals
$C \circ T \circ C^*$ (`sn-article.tex:343`). -/
theorem conjOp_eq_comp_adjoint_of_mem_unitary {C : H ≃L[𝕜] H}
    (hU : (C : H →L[𝕜] H) ∈ unitary (H →L[𝕜] H)) (T : finiteRankSubalgebra 𝕜 H) :
    (conjOp C T : H →L[𝕜] H) =
      (C : H →L[𝕜] H).comp ((T : H →L[𝕜] H).comp ((C : H →L[𝕜] H)†)) := by
  rw [conjOp_def, adjoint_eq_symm_of_mem_unitary hU]

/-- Conjugation by a unitary operator preserves the operator norm:
$\lVert \tau^{C^* T C} \rVert = \lVert C^* T C \rVert = \lVert T \rVert$ (`sn-article.tex:343`). -/
theorem norm_conjOp_eq_of_mem_unitary {C : H ≃L[𝕜] H}
    (hU : (C : H →L[𝕜] H) ∈ unitary (H →L[𝕜] H)) (T : finiteRankSubalgebra 𝕜 H) :
    ‖(conjOp C T : H →L[𝕜] H)‖ = ‖(T : H →L[𝕜] H)‖ := by
  let U : H ≃ₗᵢ[𝕜] H := Unitary.linearIsometryEquiv ⟨(C : H →L[𝕜] H), hU⟩
  have hC : ∀ x : H, C x = U x := fun _ ↦ rfl
  have hCs : ∀ x : H, C.symm x = U.symm x := fun x ↦ by
    apply C.injective
    rw [C.apply_symm_apply, hC, U.apply_symm_apply]
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
    (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
  · rw [conjOp_apply, hC, U.norm_map, hCs]
    exact ((T : H →L[𝕜] H).le_opNorm (U.symm x)).trans_eq (by rw [U.symm.norm_map])
  · calc ‖(T : H →L[𝕜] H) x‖ = ‖C ((T : H →L[𝕜] H) (C.symm (C x)))‖ := by
          rw [C.symm_apply_apply, hC, U.norm_map]
      _ = ‖(conjOp C T : H →L[𝕜] H) (C x)‖ := by rw [conjOp_apply]
      _ ≤ ‖(conjOp C T : H →L[𝕜] H)‖ * ‖C x‖ := (conjOp C T : H →L[𝕜] H).le_opNorm (C x)
      _ = ‖(conjOp C T : H →L[𝕜] H)‖ * ‖x‖ := by rw [hC, U.norm_map]

/-- Norm identity $\lVert \eta(T) \rVert = \lVert T \rVert$ for unitary $C$
(`sn-article.tex:345`). -/
theorem norm_etaLinked_of_mem_unitary {C : H ≃L[𝕜] H}
    (hU : (C : H →L[𝕜] H) ∈ unitary (H →L[𝕜] H)) (T : finiteRankSubalgebra 𝕜 H) :
    ‖etaLinked C T‖ = ‖(T : H →L[𝕜] H)‖ := by
  rw [norm_etaLinked, norm_conjOp_eq_of_mem_unitary hU T, max_self]

/-- **Theorem (`sn-article.tex:346–348`)**: when `C` is unitary, `etaNonUnitalAlgEquiv C` is an
isometry (isometric normed algebra isomorphism $\tilde{S}\Gamma_C \cong \mathcal{S}^{\mathrm{op}}$).
-/
theorem isometry_etaNonUnitalAlgEquiv_of_mem_unitary {C : H ≃L[𝕜] H}
    (hU : (C : H →L[𝕜] H) ∈ unitary (H →L[𝕜] H)) :
    Isometry (etaNonUnitalAlgEquiv C) := by
  refine Isometry.of_dist_eq fun p q ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, etaNonUnitalAlgEquiv_apply, MulOpposite.norm_op]
  have hpq : p - q = etaLinked C (linkedConeOp C (p - q)) := (etaLinked_linkedConeOp C (p - q)).symm
  calc ‖(linkedConeOp C (p - q) : H →L[𝕜] H)‖
      = ‖etaLinked C (linkedConeOp C (p - q))‖ := (norm_etaLinked_of_mem_unitary hU _).symm
    _ = ‖p - q‖ := congrArg norm hpq.symm

/-- Linear isometric equivalence $\tilde{S}\Gamma_C \simeq_{\mathrm{li}} \mathcal{S}^{\mathrm{op}}$
for a unitary operator `C` (`sn-article.tex:346–348`). -/
noncomputable def etaUnitaryLinearIsometryEquiv {C : H ≃L[𝕜] H}
    (hU : (C : H →L[𝕜] H) ∈ unitary (H →L[𝕜] H)) :
    LinkedConeSubalgebra C ≃ₗᵢ[𝕜] (finiteRankSubalgebra 𝕜 H)ᵐᵒᵖ where
  toFun p := MulOpposite.op (linkedConeOp C p)
  invFun T := etaLinked C T.unop
  left_inv := etaLinked_linkedConeOp C
  right_inv T := MulOpposite.unop_injective (linkedConeOp_etaLinked C T.unop)
  map_add' p q := MulOpposite.unop_injective (by simp [linkedConeOp_add])
  map_smul' k p := MulOpposite.unop_injective (by simp [linkedConeOp_smul])
  norm_map' p := by
    have hp : p = etaLinked C (linkedConeOp C p) := (etaLinked_linkedConeOp C p).symm
    conv_rhs => rw [hp]
    rw [norm_etaLinked_of_mem_unitary hU]
    rfl

@[simp, grind =]
theorem etaUnitaryLinearIsometryEquiv_apply {C : H ≃L[𝕜] H}
    (hU : (C : H →L[𝕜] H) ∈ unitary (H →L[𝕜] H)) (p : LinkedConeSubalgebra C) :
    etaUnitaryLinearIsometryEquiv hU p = MulOpposite.op (linkedConeOp C p) := by rfl

/-- Unitary `LinearIsometryEquiv` version of Theorem (`sn-article.tex:346–348`): for any
`U : H ≃ₗᵢ[𝕜] H`, `etaNonUnitalAlgEquiv U.toContinuousLinearEquiv` is an isometric normed algebra
isomorphism. -/
theorem isometry_etaNonUnitalAlgEquiv_of_linearIsometryEquiv (U : H ≃ₗᵢ[𝕜] H) :
    Isometry (etaNonUnitalAlgEquiv U.toContinuousLinearEquiv) :=
  isometry_etaNonUnitalAlgEquiv_of_mem_unitary
    (Unitary.linearIsometryEquiv.symm U).property

/-- Linear isometric equivalence $\tilde{S}\Gamma_U \simeq_{\mathrm{li}} \mathcal{S}^{\mathrm{op}}$
for `U : H ≃ₗᵢ[𝕜] H` (`sn-article.tex:346–348`). -/
noncomputable def etaLinearIsometryEquiv (U : H ≃ₗᵢ[𝕜] H) :
    LinkedConeSubalgebra U.toContinuousLinearEquiv ≃ₗᵢ[𝕜] (finiteRankSubalgebra 𝕜 H)ᵐᵒᵖ :=
  etaUnitaryLinearIsometryEquiv (Unitary.linearIsometryEquiv.symm U).property

end UnitaryIsometrySection

end Papers.arxiv_2606_17796
