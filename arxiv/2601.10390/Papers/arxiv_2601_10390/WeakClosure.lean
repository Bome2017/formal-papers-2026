module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Khanh, V. V. H. Khoa, T. H. Mo,
   "Algebraic Farkas Lemma and Strong Duality for Perturbed Conic Linear Programming",
   arXiv:2601.10390, https://arxiv.org/abs/2601.10390. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_10390/README.md.
-/

public import PaperLib.Analysis.LocallyConvex.ConeBipolar
public import Papers.arxiv_2601_10390.Duality

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Topological Characterizations of `(D)` and `(D^*)` (`arXiv:2601.10390v1`, Section 6)

This module formalizes Section 6 of `arXiv:2601.10390v1` under standard Lean axioms: weak and
Mackey topologies on separated dual pairs and product spaces, existence, uniqueness, and weak
continuity of adjoint operators, weak semicontinuity of `v_{\mathcal{D}}` and
`v_{\mathcal{P}}`, weak closedness of `\mathcal{N}` and `\mathcal{M}`, compatible-topology closure
invariance of `\mathcal{H}` and `\mathcal{K}`, and the closure identities
`\overline{\mathcal{H}} = \mathcal{N}` and `\overline{\mathcal{K}} = \mathcal{M}` with
closedness characterizations of Conditions `(D)` and `(D^*)`.

## Main declarations

* `Papers.arxiv_2601_10390.SeparatedDualPair.weakTopology`, `t2Space_weakTopology`,
  `isCompatibleTopology_weakTopology`, `isCompatibleTopology_mackeyTopology`,
  `isCompatibleTopology_iff`, `weakTopology_prod_eq`, `realSeparatedDualPair_weakTopology_eq`,
  `ConicLP.zwReal_weakTopology_eq`, `ConicLP.yxReal_weakTopology_eq`.
* `Papers.arxiv_2601_10390.existsUnique_weak_adjoint`, `continuous_weak_iff_exists_adjoint`,
  `ConicLP.continuous_weak_A`, `ConicLP.continuous_weak_A_adj`.
* `Papers.arxiv_2601_10390.ConicLP.lowerSemicontinuous_weak_perturbedDualVal`,
  `isClosed_weak_perturbedDualVal_le`, `upperSemicontinuous_weak_perturbedPrimalVal`,
  `isClosed_weak_le_perturbedPrimalVal`, `isClosed_weak_epigraphN`, `isClosed_weak_hypographM`.
* `Papers.arxiv_2601_10390.ConicLP.closure_primalEpigraphH_eq_of_isCompatibleTopology`,
  `closure_mackey_primalEpigraphH_eq_weak`, `closure_dualHypographK_eq_of_isCompatibleTopology`,
  `closure_mackey_dualHypographK_eq_weak`.
* `Papers.arxiv_2601_10390.ConicLP.closure_weak_primalEpigraphH_eq_epigraphN`,
  `closure_primalEpigraphH_eq_epigraphN_of_isCompatibleTopology`,
  `closure_mackey_primalEpigraphH_eq_epigraphN`, `conditionD_iff_isClosed_weak_primalEpigraphH`,
  `conditionD_iff_isClosed_of_isCompatibleTopology`, `closure_weak_dualHypographK_eq_hypographM`,
  `closure_dualHypographK_eq_hypographM_of_isCompatibleTopology`,
  `closure_mackey_dualHypographK_eq_hypographM`,
  `conditionDStar_iff_isClosed_weak_dualHypographK`,
  `conditionDStar_iff_isClosed_of_isCompatibleTopology`.

## Source correspondence

`add-motivation-N.tex` (Section 6):
* Weak/Mackey topologies and products: `SeparatedDualPair.weakTopology`,
  `SeparatedDualPair.isCompatibleTopology_iff`, `SeparatedDualPair.weakTopology_prod_eq`,
  `realSeparatedDualPair_weakTopology_eq`.
* `\label{adjoint}`: `ConicLP.continuous_weak_A`, `ConicLP.continuous_weak_A_adj`,
  `existsUnique_weak_adjoint`, `continuous_weak_iff_exists_adjoint`.
* Semicontinuity and epigraph/hypograph closedness:
  `ConicLP.lowerSemicontinuous_weak_perturbedDualVal`,
  `ConicLP.upperSemicontinuous_weak_perturbedPrimalVal`, `ConicLP.isClosed_weak_epigraphN`,
  `ConicLP.isClosed_weak_hypographM`.
* `\label{lemmathesetHN}` and Condition `(D)`/`(D^*)` characterizations:
  `ConicLP.closure_primalEpigraphH_eq_of_isCompatibleTopology`,
  `ConicLP.closure_weak_primalEpigraphH_eq_epigraphN`,
  `ConicLP.conditionD_iff_isClosed_of_isCompatibleTopology`,
  `ConicLP.closure_dualHypographK_eq_of_isCompatibleTopology`,
  `ConicLP.closure_weak_dualHypographK_eq_hypographM`,
  `ConicLP.conditionDStar_iff_isClosed_of_isCompatibleTopology`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2601_10390

/-! ### Weak topologies on separated dual pairs and product spaces -/

section WeakTopologies

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  (sdp : SeparatedDualPair E F)

/-- The weak topology `σ(E, F)` on the left space `E` of a separated dual pair `(E, F)`, induced
by the bilinear pairing `sdp.pairing`. The dual weak topology `σ(F, E)` on `F` is
`sdp.flip.weakTopology`. -/
@[expose, instance_reducible]
def SeparatedDualPair.weakTopology : TopologicalSpace E :=
  WeakBilin.instTopologicalSpace sdp.pairing

/-- Definitional unfolding of `SeparatedDualPair.weakTopology`. -/
lemma SeparatedDualPair.weakTopology_def :
    sdp.weakTopology = WeakBilin.instTopologicalSpace sdp.pairing := rfl

/-- In any separated dual pair `(E, F)`, the weak topology `σ(E, F)` is Hausdorff (`T2Space`). -/
theorem SeparatedDualPair.t2Space_weakTopology : @T2Space E sdp.weakTopology :=
  (WeakBilin.isEmbedding (B := sdp.pairing) fun _ _ h ↦ sub_eq_zero.mp <|
    sdp.eq_zero_of_forall_right fun y ↦ by
      rw [map_sub, LinearMap.sub_apply, DFunLike.congr_fun h y, sub_self]).t2Space

/-- The weak topology `σ(E, F)` is compatible with `sdp.pairing`. -/
theorem SeparatedDualPair.isCompatibleTopology_weakTopology :
    sdp.pairing.IsCompatibleTopology sdp.weakTopology :=
  LinearMap.isCompatibleTopology_weakBilin sdp.pairing

/-- The Mackey topology `μ(E, F)` (`sdp.pairing.mackeyTopology`) is compatible with
`sdp.pairing`. -/
theorem SeparatedDualPair.isCompatibleTopology_mackeyTopology :
    sdp.pairing.IsCompatibleTopology sdp.pairing.mackeyTopology :=
  LinearMap.isCompatibleTopology_mackeyTopology sdp.pairing

/-- Mackey–Arens characterization of locally convex topologies on `E` compatible with a separated
dual pair `(E, F)`: compatibility holds if and only if `(E, τ)` is a locally convex real
topological vector space between the Mackey topology (finest) and the weak topology (coarsest). -/
theorem SeparatedDualPair.isCompatibleTopology_iff (τ : TopologicalSpace E) :
    sdp.pairing.IsCompatibleTopology τ ↔
      @IsTopologicalAddGroup E τ _ ∧ @ContinuousSMul ℝ E _ _ τ ∧
        @LocallyConvexSpace ℝ E _ _ _ _ τ ∧
        sdp.pairing.mackeyTopology ≤ τ ∧ τ ≤ sdp.weakTopology :=
  LinearMap.isCompatibleTopology_iff_mackeyTopology_le_and_le_weakBilin sdp.pairing τ

end WeakTopologies

/-- On the scalar separated dual pair `(ℝ, ℝ)` paired by multiplication, the weak topology
`σ(ℝ, ℝ)` coincides with the standard Euclidean topology on `ℝ`. -/
theorem realSeparatedDualPair_weakTopology_eq :
    realSeparatedDualPair.weakTopology = (inferInstance : TopologicalSpace ℝ) := by
  let B := realSeparatedDualPair.pairing
  refine le_antisymm
    ((@continuous_id_iff_le ℝ realSeparatedDualPair.weakTopology inferInstance).mp ?_)
    ((@continuous_id_iff_le ℝ inferInstance realSeparatedDualPair.weakTopology).mp <|
      WeakBilin.continuous_of_continuous_eval B fun _ ↦ continuous_id.mul continuous_const)
  have hcont : Continuous (fun r : WeakBilin B ↦ B ((toWeakBilin B).symm r) 1) :=
    WeakBilin.eval_continuous B 1
  have hfun : (fun r : WeakBilin B ↦ B ((toWeakBilin B).symm r) 1) =
      fun r : WeakBilin B ↦ (toWeakBilin B).symm r :=
    funext fun r ↦ mul_one ((toWeakBilin B).symm r)
  rw [hfun] at hcont
  exact hcont

/-- The weak topology `σ(E₁ × E₂, F₁ × F₂)` of the product of two separated dual pairs coincides
with the product topology `σ(E₁, F₁) × σ(E₂, F₂)`. -/
theorem SeparatedDualPair.weakTopology_prod_eq {E₁ F₁ E₂ F₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup F₁] [Module ℝ F₁]
    [AddCommGroup E₂] [Module ℝ E₂] [AddCommGroup F₂] [Module ℝ F₂]
    (s₁ : SeparatedDualPair E₁ F₁) (s₂ : SeparatedDualPair E₂ F₂) :
    (s₁.prod s₂).weakTopology =
      @instTopologicalSpaceProd E₁ E₂ s₁.weakTopology s₂.weakTopology := by
  let B := (s₁.prod s₂).pairing
  let τprod : TopologicalSpace (E₁ × E₂) :=
    @instTopologicalSpaceProd E₁ E₂ s₁.weakTopology s₂.weakTopology
  refine le_antisymm
    ((@continuous_id_iff_le (E₁ × E₂) (s₁.prod s₂).weakTopology τprod).mp ?_)
    ((@continuous_id_iff_le (E₁ × E₂) τprod (s₁.prod s₂).weakTopology).mp ?_)
  · have hcont : Continuous (fun x : WeakBilin B ↦
        (toWeakBilin s₁.pairing ((toWeakBilin B).symm x).1,
         toWeakBilin s₂.pairing ((toWeakBilin B).symm x).2)) := by
      refine Continuous.prodMk
        (WeakBilin.continuous_of_continuous_eval s₁.pairing fun y₁ ↦ ?_)
        (WeakBilin.continuous_of_continuous_eval s₂.pairing fun y₂ ↦ ?_)
      · have hfun : (fun x : WeakBilin B ↦ B ((toWeakBilin B).symm x) (y₁, 0)) =
            fun x ↦ s₁.pairing ((toWeakBilin B).symm x).1 y₁ := funext fun _ ↦ by simp [B]
        exact hfun ▸ WeakBilin.eval_continuous B (y₁, 0)
      · have hfun : (fun x : WeakBilin B ↦ B ((toWeakBilin B).symm x) (0, y₂)) =
            fun x ↦ s₂.pairing ((toWeakBilin B).symm x).2 y₂ := funext fun _ ↦ by simp [B]
        exact hfun ▸ WeakBilin.eval_continuous B (0, y₂)
    exact hcont
  · have hcont : Continuous (fun x : WeakBilin s₁.pairing × WeakBilin s₂.pairing ↦
        toWeakBilin B ((toWeakBilin s₁.pairing).symm x.1, (toWeakBilin s₂.pairing).symm x.2)) :=
      WeakBilin.continuous_of_continuous_eval B fun y ↦
        ((WeakBilin.eval_continuous s₁.pairing y.1).comp continuous_fst).add
          ((WeakBilin.eval_continuous s₂.pairing y.2).comp continuous_snd)
    exact hcont

/-! ### Adjoint existence, uniqueness, and weak continuity -/

section AdjointWeakContinuity

variable {X Y Z W : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Z] [Module ℝ Z] [AddCommGroup W] [Module ℝ W]
  (xy : SeparatedDualPair X Y) (zw : SeparatedDualPair Z W) (A : X →ₗ[ℝ] Z)

/-- For separated dual pairs `(X, Y)` and `(Z, W)`, any `σ(X, Y)`–`σ(Z, W)` continuous linear map
`A : X →ₗ[ℝ] Z` admits a unique adjoint linear map `A_adj : W →ₗ[ℝ] Y` satisfying
`⟨x, A_adj w⟩ = ⟨A x, w⟩` for all `x ∈ X` and `w ∈ W`. -/
theorem existsUnique_weak_adjoint (hA : @Continuous X Z xy.weakTopology zw.weakTopology A) :
    ∃! A_adj : W →ₗ[ℝ] Y,
      ∀ (x : X) (w : W), xy.pairing x (A_adj w) = zw.pairing (A x) w := by
  have hex : ∀ w : W, ∃ y : Y, ∀ x : X, xy.pairing x y = zw.pairing (A x) w := fun w ↦ by
    let φ : StrongDual ℝ (WeakBilin xy.pairing) :=
      { toLinearMap := (zw.pairing.flip w).comp (A.comp (toWeakBilin xy.pairing).symm.toLinearMap)
        cont := (WeakBilin.eval_continuous zw.pairing w).comp hA }
    obtain ⟨y, hy⟩ := LinearMap.dualEmbedding_surjective xy.pairing φ
    exact ⟨y, fun x ↦ DFunLike.congr_fun hy (toWeakBilin xy.pairing x)⟩
  choose f hf using hex
  let A_adj : W →ₗ[ℝ] Y :=
    { toFun := f
      map_add' := fun w₁ w₂ ↦ sub_eq_zero.mp <| xy.eq_zero_of_forall_left fun x ↦ by
        rw [map_sub, map_add, hf, hf, hf, map_add, sub_self]
      map_smul' := fun r w ↦ sub_eq_zero.mp <| xy.eq_zero_of_forall_left fun x ↦ by
        rw [map_sub, map_smul, hf, hf, map_smul, RingHom.id_apply, sub_self] }
  refine ⟨A_adj, fun x w ↦ hf w x, fun B hB ↦ LinearMap.ext fun w ↦ ?_⟩
  refine sub_eq_zero.mp (xy.eq_zero_of_forall_left fun x ↦ ?_)
  change xy.pairing x (B w - f w) = 0
  rw [map_sub, hB x w, hf w x, sub_self]

/-- A linear map `A : X →ₗ[ℝ] Z` between separated dual pairs `(X, Y)` and `(Z, W)` is
`σ(X, Y)`–`σ(Z, W)` continuous if and only if it possesses an algebraic adjoint `A_adj : W →ₗ[ℝ] Y`
satisfying `⟨x, A_adj w⟩ = ⟨A x, w⟩`. -/
theorem continuous_weak_iff_exists_adjoint :
    @Continuous X Z xy.weakTopology zw.weakTopology A ↔
      ∃ A_adj : W →ₗ[ℝ] Y,
        ∀ (x : X) (w : W), xy.pairing x (A_adj w) = zw.pairing (A x) w := by
  refine ⟨fun hA ↦ (existsUnique_weak_adjoint xy zw A hA).exists, fun ⟨A_adj, hadj⟩ ↦ ?_⟩
  have hcont : Continuous (fun x : WeakBilin xy.pairing ↦
      toWeakBilin zw.pairing (A ((toWeakBilin xy.pairing).symm x))) := by
    refine WeakBilin.continuous_of_continuous_eval zw.pairing fun w ↦ ?_
    have hfun : (fun x : WeakBilin xy.pairing ↦
          zw.pairing (A ((toWeakBilin xy.pairing).symm x)) w) =
        fun x : WeakBilin xy.pairing ↦ xy.pairing ((toWeakBilin xy.pairing).symm x) (A_adj w) :=
      funext fun x ↦ (hadj ((toWeakBilin xy.pairing).symm x) w).symm
    exact hfun ▸ WeakBilin.eval_continuous xy.pairing (A_adj w)
  exact hcont

end AdjointWeakContinuity

namespace ConicLP

section TopologicalCharacterizations

variable {X Y Z W : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup Z] [Module ℝ Z] [AddCommGroup W] [Module ℝ W]
  (lp : ConicLP X Y Z W)

/-! ### Product weak topologies and operator continuity in `ConicLP` -/

/-- The weak topology `σ(Z × ℝ, W × ℝ)` on `Z × ℝ` coincides with `σ(Z, W) × τ_ℝ`. -/
theorem zwReal_weakTopology_eq :
    lp.zwReal.weakTopology = @instTopologicalSpaceProd Z ℝ lp.zw.weakTopology inferInstance :=
  (lp.zw.weakTopology_prod_eq realSeparatedDualPair).trans
    (by rw [realSeparatedDualPair_weakTopology_eq])

/-- The weak topology `σ(Y × ℝ, X × ℝ)` on `Y × ℝ` coincides with `σ(Y, X) × τ_ℝ`. -/
theorem yxReal_weakTopology_eq :
    lp.yxReal.weakTopology =
      @instTopologicalSpaceProd Y ℝ lp.xy.flip.weakTopology inferInstance :=
  (lp.xy.flip.weakTopology_prod_eq realSeparatedDualPair).trans
    (by rw [realSeparatedDualPair_weakTopology_eq])

/-- In any conic linear program, `A : X →ₗ[ℝ] Z` is `σ(X, Y)`–`σ(Z, W)` continuous. -/
theorem continuous_weak_A : @Continuous X Z lp.xy.weakTopology lp.zw.weakTopology lp.A :=
  (continuous_weak_iff_exists_adjoint lp.xy lp.zw lp.A).mpr ⟨lp.A_adj, lp.adjoint_spec⟩

/-- In any conic linear program, `A_adj : W →ₗ[ℝ] Y` is `σ(W, Z)`–`σ(Y, X)` continuous. -/
theorem continuous_weak_A_adj :
    @Continuous W Y lp.zw.flip.weakTopology lp.xy.flip.weakTopology lp.A_adj :=
  (continuous_weak_iff_exists_adjoint lp.zw.flip lp.xy.flip lp.A_adj).mpr
    ⟨lp.A, fun w x ↦ (lp.adjoint_spec x w).symm⟩

/-! ### Weak semicontinuity of `v_D`, `v_P` and weak closedness of `\mathcal{N}`, `\mathcal{M}` -/

private lemma exists_real_between_of_coe_lt {r : ℝ} {x : EReal} (h : (r : EReal) < x) :
    ∃ q : ℝ, r < q ∧ (q : EReal) < x := by
  rcases eq_or_ne x ⊤ with rfl | htop
  · exact ⟨r + 1, by linarith, EReal.coe_lt_top (r + 1)⟩
  · have hbot : x ≠ ⊥ := fun hb ↦ absurd (hb ▸ h) (not_lt_of_ge bot_le)
    let t : ℝ := x.toReal
    have hx : x = (t : EReal) := (EReal.coe_toReal htop hbot).symm
    have hr : r < t := EReal.coe_lt_coe_iff.mp (hx ▸ h)
    exact ⟨(r + t) / 2, by linarith, hx ▸ EReal.coe_lt_coe_iff.mpr (by linarith)⟩

private lemma exists_real_between_of_lt_coe {x : EReal} {r : ℝ} (h : x < (r : EReal)) :
    ∃ q : ℝ, x < (q : EReal) ∧ q < r := by
  rcases eq_or_ne x ⊥ with rfl | hbot
  · exact ⟨r - 1, EReal.bot_lt_coe (r - 1), by linarith⟩
  · have htop : x ≠ ⊤ := fun ht ↦ absurd (ht ▸ h) (not_lt_of_ge le_top)
    let t : ℝ := x.toReal
    have hx : x = (t : EReal) := (EReal.coe_toReal htop hbot).symm
    have hr : t < r := EReal.coe_lt_coe_iff.mp (hx ▸ h)
    exact ⟨(t + r) / 2, hx ▸ EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩

/-- `v_{\mathcal{D}} : Z → EReal` is lower semicontinuous with respect to `σ(Z, W)`. -/
theorem lowerSemicontinuous_weak_perturbedDualVal :
    @LowerSemicontinuous Z EReal lp.zw.weakTopology _ lp.perturbedDualVal := by
  let e := toWeakBilin lp.zw.pairing
  have hlsc : LowerSemicontinuous (fun z : WeakBilin lp.zw.pairing ↦
      lp.perturbedDualVal (e.symm z)) := by
    rw [show (fun z : WeakBilin lp.zw.pairing ↦ lp.perturbedDualVal (e.symm z)) =
        fun z ↦ ⨆ w : lp.dualFeasible, (lp.zw.pairing (lp.b + e.symm z) w.1 : EReal) from
      funext fun _ ↦ by rw [perturbedDualVal_def, sSup_image']]
    refine lowerSemicontinuous_iSup fun w ↦ (EReal.continuous_coe_iff.mpr ?_).lowerSemicontinuous
    rw [show (fun z : WeakBilin lp.zw.pairing ↦ lp.zw.pairing (lp.b + e.symm z) w.1) =
        fun z ↦ lp.zw.pairing lp.b w.1 + lp.zw.pairing (e.symm z) w.1 from
      funext fun _ ↦ by rw [map_add, LinearMap.add_apply]]
    exact continuous_const.add (WeakBilin.eval_continuous lp.zw.pairing w.1)
  exact hlsc

/-- Every real sublevel set `{z ∈ Z | v_{\mathcal{D}}(z) ≤ α}` is closed in `σ(Z, W)`. -/
theorem isClosed_weak_perturbedDualVal_le (α : ℝ) :
    @IsClosed Z lp.zw.weakTopology {z : Z | lp.perturbedDualVal z ≤ (α : EReal)} :=
  let hlsc : LowerSemicontinuous (fun z : WeakBilin lp.zw.pairing ↦
    lp.perturbedDualVal ((toWeakBilin lp.zw.pairing).symm z)) :=
    lp.lowerSemicontinuous_weak_perturbedDualVal
  hlsc.isClosed_preimage (α : EReal)

/-- `v_{\mathcal{P}} : Y → EReal` is upper semicontinuous with respect to `σ(Y, X)`. -/
theorem upperSemicontinuous_weak_perturbedPrimalVal :
    @UpperSemicontinuous Y EReal lp.xy.flip.weakTopology _ lp.perturbedPrimalVal := by
  let e := toWeakBilin lp.xy.pairing.flip
  have husc : UpperSemicontinuous (fun y : WeakBilin lp.xy.pairing.flip ↦
      lp.perturbedPrimalVal (e.symm y)) := by
    rw [show (fun y : WeakBilin lp.xy.pairing.flip ↦ lp.perturbedPrimalVal (e.symm y)) =
        fun y ↦ ⨅ x : lp.primalFeasible, (lp.xy.pairing x.1 (lp.c - e.symm y) : EReal) from
      funext fun _ ↦ by rw [perturbedPrimalVal_def, sInf_image']]
    refine upperSemicontinuous_iInf fun x ↦ (EReal.continuous_coe_iff.mpr ?_).upperSemicontinuous
    rw [show (fun y : WeakBilin lp.xy.pairing.flip ↦ lp.xy.pairing x.1 (lp.c - e.symm y)) =
        fun y ↦ lp.xy.pairing x.1 lp.c - lp.xy.pairing.flip (e.symm y) x.1 from
      funext fun _ ↦ by rw [map_sub]; rfl]
    exact continuous_const.sub (WeakBilin.eval_continuous lp.xy.pairing.flip x.1)
  exact husc

/-- Every real superlevel set `{y ∈ Y | α ≤ v_{\mathcal{P}}(y)}` is closed in `σ(Y, X)`. -/
theorem isClosed_weak_le_perturbedPrimalVal (α : ℝ) :
    @IsClosed Y lp.xy.flip.weakTopology {y : Y | (α : EReal) ≤ lp.perturbedPrimalVal y} :=
  let husc : UpperSemicontinuous (fun y : WeakBilin lp.xy.pairing.flip ↦
    lp.perturbedPrimalVal ((toWeakBilin lp.xy.pairing.flip).symm y)) :=
    lp.upperSemicontinuous_weak_perturbedPrimalVal
  husc.isClosed_preimage (α : EReal)

/-- `\mathcal{N} = epi(v_{\mathcal{D}})` is closed in `σ(Z × ℝ, W × ℝ)`. -/
theorem isClosed_weak_epigraphN : @IsClosed (Z × ℝ) lp.zwReal.weakTopology lp.epigraphN := by
  rw [lp.zwReal_weakTopology_eq]
  let e := toWeakBilin lp.zw.pairing
  have hlsc : LowerSemicontinuous (fun z : WeakBilin lp.zw.pairing ↦
      lp.perturbedDualVal (e.symm z)) := lp.lowerSemicontinuous_weak_perturbedDualVal
  have hclosed : IsClosed
      {p : WeakBilin lp.zw.pairing × ℝ | lp.perturbedDualVal (e.symm p.1) ≤ (p.2 : EReal)} := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    rintro ⟨z₀, r₀⟩ hnot
    obtain ⟨q, hrq, hqz⟩ := exists_real_between_of_coe_lt (not_le.mp hnot)
    exact ⟨{z : WeakBilin lp.zw.pairing | (q : EReal) < lp.perturbedDualVal (e.symm z)} ×ˢ Iio q,
      fun ⟨_, _⟩ ⟨hz, hr⟩ hmem ↦ not_lt_of_ge hmem ((EReal.coe_lt_coe_iff.mpr hr).trans hz),
      (hlsc.isOpen_preimage (q : EReal)).prod isOpen_Iio, ⟨hqz, hrq⟩⟩
  exact hclosed

/-- `\mathcal{M} = hypo(v_{\mathcal{P}})` is closed in `σ(Y × ℝ, X × ℝ)`. -/
theorem isClosed_weak_hypographM : @IsClosed (Y × ℝ) lp.yxReal.weakTopology lp.hypographM := by
  rw [lp.yxReal_weakTopology_eq]
  let e := toWeakBilin lp.xy.pairing.flip
  have husc : UpperSemicontinuous (fun y : WeakBilin lp.xy.pairing.flip ↦
      lp.perturbedPrimalVal (e.symm y)) := lp.upperSemicontinuous_weak_perturbedPrimalVal
  have hclosed : IsClosed {p : WeakBilin lp.xy.pairing.flip × ℝ |
      (p.2 : EReal) ≤ lp.perturbedPrimalVal (e.symm p.1)} := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    rintro ⟨y₀, r₀⟩ hnot
    obtain ⟨q, hyq, hqr⟩ := exists_real_between_of_lt_coe (not_le.mp hnot)
    exact ⟨{y : WeakBilin lp.xy.pairing.flip |
        lp.perturbedPrimalVal (e.symm y) < (q : EReal)} ×ˢ Ioi q,
      fun ⟨_, _⟩ ⟨hy, hr⟩ hmem ↦ not_lt_of_ge hmem (hy.trans (EReal.coe_lt_coe_iff.mpr hr)),
      (husc.isOpen_preimage (q : EReal)).prod isOpen_Ioi, ⟨hyq, hqr⟩⟩
  exact hclosed

/-! ### Closure invariance across compatible locally convex topologies -/

/-- Because `\mathcal{H}` is convex, its closure in any locally convex topology `τ` compatible
with `(Z × ℝ, W × ℝ)` equals its weak closure in `σ(Z × ℝ, W × ℝ)`. -/
theorem closure_primalEpigraphH_eq_of_isCompatibleTopology {τ : TopologicalSpace (Z × ℝ)}
    (hτ : lp.zwReal.pairing.IsCompatibleTopology τ) :
    @closure (Z × ℝ) τ lp.primalEpigraphH =
      @closure (Z × ℝ) lp.zwReal.weakTopology lp.primalEpigraphH :=
  hτ.closure_eq_of_convex lp.zwReal.isCompatibleTopology_weakTopology lp.convex_primalEpigraphH

/-- The Mackey closure of `\mathcal{H}` equals its weak closure in `σ(Z × ℝ, W × ℝ)`. -/
theorem closure_mackey_primalEpigraphH_eq_weak :
    @closure (Z × ℝ) lp.zwReal.pairing.mackeyTopology lp.primalEpigraphH =
      @closure (Z × ℝ) lp.zwReal.weakTopology lp.primalEpigraphH :=
  lp.closure_primalEpigraphH_eq_of_isCompatibleTopology
    lp.zwReal.isCompatibleTopology_mackeyTopology

/-- Because `\mathcal{K}` is convex, its closure in any locally convex topology `τ` compatible
with `(Y × ℝ, X × ℝ)` equals its weak closure in `σ(Y × ℝ, X × ℝ)`. -/
theorem closure_dualHypographK_eq_of_isCompatibleTopology {τ : TopologicalSpace (Y × ℝ)}
    (hτ : lp.yxReal.pairing.IsCompatibleTopology τ) :
    @closure (Y × ℝ) τ lp.dualHypographK =
      @closure (Y × ℝ) lp.yxReal.weakTopology lp.dualHypographK :=
  hτ.closure_eq_of_convex lp.yxReal.isCompatibleTopology_weakTopology lp.convex_dualHypographK

/-- The Mackey closure of `\mathcal{K}` equals its weak closure in `σ(Y × ℝ, X × ℝ)`. -/
theorem closure_mackey_dualHypographK_eq_weak :
    @closure (Y × ℝ) lp.yxReal.pairing.mackeyTopology lp.dualHypographK =
      @closure (Y × ℝ) lp.yxReal.weakTopology lp.dualHypographK :=
  lp.closure_dualHypographK_eq_of_isCompatibleTopology
    lp.yxReal.isCompatibleTopology_mackeyTopology

/-! ### Weak closure identities `\overline{\mathcal{H}} = \mathcal{N}` and
`\overline{\mathcal{K}} = \mathcal{M}` and Condition `(D)` / `(D^*)` characterizations -/

/-- Under dual consistency `F(\mathcal{D}).Nonempty`, the `σ(Z × ℝ, W × ℝ)`-closure of
`\mathcal{H}` equals `\mathcal{N}`. -/
theorem closure_weak_primalEpigraphH_eq_epigraphN (hD : lp.dualFeasible.Nonempty) :
    @closure (Z × ℝ) lp.zwReal.weakTopology lp.primalEpigraphH = lp.epigraphN := by
  refine Subset.antisymm
    (@closure_minimal (Z × ℝ) lp.zwReal.weakTopology _ _
      lp.primalEpigraphH_subset_epigraphN lp.isClosed_weak_epigraphN) (fun ⟨z, r⟩ hN ↦ ?_)
  by_contra hnot
  let S : Set (WeakBilin lp.zwReal.pairing) :=
    toWeakBilin lp.zwReal.pairing '' lp.primalEpigraphH
  have hcl_conv : Convex ℝ (closure S) :=
    (lp.convex_primalEpigraphH.linear_image (toWeakBilin lp.zwReal.pairing).toLinearMap).closure
  have hx_not : toWeakBilin lp.zwReal.pairing (z, r) ∉ closure S := by
    rwa [show S = lp.primalEpigraphH by dsimp [S]; rw [toWeakBilin_def]; exact Set.image_id _]
  obtain ⟨f, γ, hfS, hγx⟩ :=
    geometric_hahn_banach_closed_point hcl_conv isClosed_closure hx_not
  obtain ⟨⟨w, β⟩, hwβ⟩ := LinearMap.dualEmbedding_surjective lp.zwReal.pairing f
  have hfeval : ∀ p : Z × ℝ,
      f (toWeakBilin lp.zwReal.pairing p) = lp.zw.pairing p.1 w + p.2 * β := fun p ↦
    (DFunLike.congr_fun hwβ (toWeakBilin lp.zwReal.pairing p)).symm
  exact (lp.notMem_epigraphN_iff_exists_sep hD z r).mpr
    ⟨w, β, γ, fun z' r' hz' ↦ (hfeval (z', r') ▸ hfS (toWeakBilin lp.zwReal.pairing (z', r'))
      (subset_closure ⟨(z', r'), hz', rfl⟩)).le, hfeval (z, r) ▸ hγx⟩ hN

/-- Under dual consistency `F(\mathcal{D}).Nonempty`, the closure of `\mathcal{H}` in any locally
convex topology `τ` compatible with `(Z × ℝ, W × ℝ)` equals `\mathcal{N}`. -/
theorem closure_primalEpigraphH_eq_epigraphN_of_isCompatibleTopology
    (hD : lp.dualFeasible.Nonempty) {τ : TopologicalSpace (Z × ℝ)}
    (hτ : lp.zwReal.pairing.IsCompatibleTopology τ) :
    @closure (Z × ℝ) τ lp.primalEpigraphH = lp.epigraphN :=
  (lp.closure_primalEpigraphH_eq_of_isCompatibleTopology hτ).trans
    (lp.closure_weak_primalEpigraphH_eq_epigraphN hD)

/-- Under dual consistency `F(\mathcal{D}).Nonempty`, the Mackey closure of `\mathcal{H}` equals
`\mathcal{N}`. -/
theorem closure_mackey_primalEpigraphH_eq_epigraphN (hD : lp.dualFeasible.Nonempty) :
    @closure (Z × ℝ) lp.zwReal.pairing.mackeyTopology lp.primalEpigraphH = lp.epigraphN :=
  lp.closure_primalEpigraphH_eq_epigraphN_of_isCompatibleTopology hD
    lp.zwReal.isCompatibleTopology_mackeyTopology

/-- Under dual consistency `F(\mathcal{D}).Nonempty`, Condition `(D)` holds if and only if
`\mathcal{H}` is closed in `σ(Z × ℝ, W × ℝ)`. -/
theorem conditionD_iff_isClosed_weak_primalEpigraphH (hD : lp.dualFeasible.Nonempty) :
    lp.ConditionD ↔ @IsClosed (Z × ℝ) lp.zwReal.weakTopology lp.primalEpigraphH := by
  rw [conditionD_iff, ← lp.closure_weak_primalEpigraphH_eq_epigraphN hD, eq_comm,
    @closure_eq_iff_isClosed (Z × ℝ) lp.zwReal.weakTopology]

/-- Under dual consistency `F(\mathcal{D}).Nonempty`, for any compatible topology `τ` on `Z × ℝ`,
Condition `(D)` holds if and only if `\mathcal{H}` is `τ`-closed. -/
theorem conditionD_iff_isClosed_of_isCompatibleTopology (hD : lp.dualFeasible.Nonempty)
    {τ : TopologicalSpace (Z × ℝ)} (hτ : lp.zwReal.pairing.IsCompatibleTopology τ) :
    lp.ConditionD ↔ @IsClosed (Z × ℝ) τ lp.primalEpigraphH :=
  (lp.conditionD_iff_isClosed_weak_primalEpigraphH hD).trans
    (lp.zwReal.isCompatibleTopology_weakTopology.isClosed_iff_of_convex hτ
      lp.convex_primalEpigraphH)

/-- Under primal consistency `F(\mathcal{P}).Nonempty`, if `P` and `Q` are closed in `σ(X, Y)` and
`σ(Z, W)`, then the `σ(Y × ℝ, X × ℝ)`-closure of `\mathcal{K}` equals `\mathcal{M}`. -/
theorem closure_weak_dualHypographK_eq_hypographM (hP : lp.primalFeasible.Nonempty)
    (hPclosed : @IsClosed X lp.xy.weakTopology (lp.P : Set X))
    (hQclosed : @IsClosed Z lp.zw.weakTopology (lp.Q : Set Z)) :
    @closure (Y × ℝ) lp.yxReal.weakTopology lp.dualHypographK = lp.hypographM := by
  have hPbidual : (lp.bidualConeP : Set X) = (lp.P : Set X) :=
    PointedCone.dual_flip_dual_eq_of_isClosed_weakBilin lp.xy.pairing lp.P hPclosed
  have hQbidual : (lp.bidualConeQ : Set Z) = (lp.Q : Set Z) :=
    PointedCone.dual_flip_dual_eq_of_isClosed_weakBilin lp.zw.pairing lp.Q hQclosed
  refine Subset.antisymm
    (@closure_minimal (Y × ℝ) lp.yxReal.weakTopology _ _
      lp.dualHypographK_subset_hypographM lp.isClosed_weak_hypographM) (fun ⟨y, r⟩ hM ↦ ?_)
  by_contra hnot
  let S : Set (WeakBilin lp.yxReal.pairing) :=
    toWeakBilin lp.yxReal.pairing '' lp.dualHypographK
  have hcl_conv : Convex ℝ (closure S) :=
    (lp.convex_dualHypographK.linear_image (toWeakBilin lp.yxReal.pairing).toLinearMap).closure
  have hx_not : toWeakBilin lp.yxReal.pairing (y, r) ∉ closure S := by
    rwa [show S = lp.dualHypographK by dsimp [S]; rw [toWeakBilin_def]; exact Set.image_id _]
  obtain ⟨f, γ, hfS, hγx⟩ :=
    geometric_hahn_banach_closed_point hcl_conv isClosed_closure hx_not
  obtain ⟨⟨x, β⟩, hxβ⟩ := LinearMap.dualEmbedding_surjective lp.yxReal.pairing f
  have hfeval : ∀ p : Y × ℝ,
      f (toWeakBilin lp.yxReal.pairing p) = lp.xy.pairing x p.1 + β * p.2 := fun p ↦ by
    have h := (DFunLike.congr_fun hxβ (toWeakBilin lp.yxReal.pairing p)).symm
    change f (toWeakBilin lp.yxReal.pairing p) = lp.yxReal.pairing p (x, β) at h
    rw [h, lp.yxReal_pairing_apply, mul_comm p.2 β]
  exact (lp.notMem_hypographM_iff_exists_sep hP hPbidual hQbidual y r).mpr
    ⟨x, β, γ, fun y' r' hy' ↦ (hfeval (y', r') ▸ hfS (toWeakBilin lp.yxReal.pairing (y', r'))
      (subset_closure ⟨(y', r'), hy', rfl⟩)).le, hfeval (y, r) ▸ hγx⟩ hM

/-- Under primal consistency `F(\mathcal{P}).Nonempty` and closedness of `P` and `Q` in compatible
topologies on `X` and `Z`, the closure of `\mathcal{K}` in any compatible topology on `Y × ℝ`
equals `\mathcal{M}`. -/
theorem closure_dualHypographK_eq_hypographM_of_isCompatibleTopology
    (hP : lp.primalFeasible.Nonempty)
    {τX : TopologicalSpace X} (hτX : lp.xy.pairing.IsCompatibleTopology τX)
    {τZ : TopologicalSpace Z} (hτZ : lp.zw.pairing.IsCompatibleTopology τZ)
    {τYR : TopologicalSpace (Y × ℝ)} (hτYR : lp.yxReal.pairing.IsCompatibleTopology τYR)
    (hPclosed : @IsClosed X τX (lp.P : Set X)) (hQclosed : @IsClosed Z τZ (lp.Q : Set Z)) :
    @closure (Y × ℝ) τYR lp.dualHypographK = lp.hypographM :=
  (lp.closure_dualHypographK_eq_of_isCompatibleTopology hτYR).trans
    (lp.closure_weak_dualHypographK_eq_hypographM hP
      ((lp.xy.isCompatibleTopology_weakTopology.isClosed_iff_of_convex hτX lp.P.convex).mpr
        hPclosed)
      ((lp.zw.isCompatibleTopology_weakTopology.isClosed_iff_of_convex hτZ lp.Q.convex).mpr
        hQclosed))

/-- Mackey-topology specialization of `\overline{\mathcal{K}} = \mathcal{M}` under primal
consistency and Mackey-closedness of `P` and `Q`. -/
theorem closure_mackey_dualHypographK_eq_hypographM (hP : lp.primalFeasible.Nonempty)
    (hPclosed : @IsClosed X lp.xy.pairing.mackeyTopology (lp.P : Set X))
    (hQclosed : @IsClosed Z lp.zw.pairing.mackeyTopology (lp.Q : Set Z)) :
    @closure (Y × ℝ) lp.yxReal.pairing.mackeyTopology lp.dualHypographK = lp.hypographM :=
  lp.closure_dualHypographK_eq_hypographM_of_isCompatibleTopology hP
    lp.xy.isCompatibleTopology_mackeyTopology lp.zw.isCompatibleTopology_mackeyTopology
    lp.yxReal.isCompatibleTopology_mackeyTopology hPclosed hQclosed

/-- Under primal consistency `F(\mathcal{P}).Nonempty` and weak closedness of `P` and `Q`,
Condition `(D^*)` holds if and only if `\mathcal{K}` is closed in `σ(Y × ℝ, X × ℝ)`. -/
theorem conditionDStar_iff_isClosed_weak_dualHypographK (hP : lp.primalFeasible.Nonempty)
    (hPclosed : @IsClosed X lp.xy.weakTopology (lp.P : Set X))
    (hQclosed : @IsClosed Z lp.zw.weakTopology (lp.Q : Set Z)) :
    lp.ConditionDStar ↔ @IsClosed (Y × ℝ) lp.yxReal.weakTopology lp.dualHypographK := by
  rw [conditionDStar_iff, ← lp.closure_weak_dualHypographK_eq_hypographM hP hPclosed hQclosed,
    eq_comm, @closure_eq_iff_isClosed (Y × ℝ) lp.yxReal.weakTopology]

/-- Under primal consistency `F(\mathcal{P}).Nonempty` and closedness of `P` and `Q` in compatible
topologies, Condition `(D^*)` holds iff `\mathcal{K}` is `τYR`-closed. -/
theorem conditionDStar_iff_isClosed_of_isCompatibleTopology (hP : lp.primalFeasible.Nonempty)
    {τX : TopologicalSpace X} (hτX : lp.xy.pairing.IsCompatibleTopology τX)
    {τZ : TopologicalSpace Z} (hτZ : lp.zw.pairing.IsCompatibleTopology τZ)
    {τYR : TopologicalSpace (Y × ℝ)} (hτYR : lp.yxReal.pairing.IsCompatibleTopology τYR)
    (hPclosed : @IsClosed X τX (lp.P : Set X)) (hQclosed : @IsClosed Z τZ (lp.Q : Set Z)) :
    lp.ConditionDStar ↔ @IsClosed (Y × ℝ) τYR lp.dualHypographK :=
  (lp.conditionDStar_iff_isClosed_weak_dualHypographK hP
    ((lp.xy.isCompatibleTopology_weakTopology.isClosed_iff_of_convex hτX lp.P.convex).mpr
      hPclosed)
    ((lp.zw.isCompatibleTopology_weakTopology.isClosed_iff_of_convex hτZ lp.Q.convex).mpr
      hQclosed)).trans
    (lp.yxReal.isCompatibleTopology_weakTopology.isClosed_iff_of_convex hτYR
      lp.convex_dualHypographK)

end TopologicalCharacterizations
end ConicLP
end Papers.arxiv_2601_10390
end
