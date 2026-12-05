module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.PUnit
public import Papers.arxiv_2601_21645.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.NormNum

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Shahverdi, Giovanni Luca Marchetti,
   Georg Bökman, Kathlén Kohn, "Identifiable Equivariant Networks are Layerwise Equivariant",
   arXiv:2601.21645 (v2), https://arxiv.org/abs/2601.21645. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Main Theorem: Weak Identifiability and End-to-End Equivariance Imply Layerwise Equivariance

This module formalizes Section 4 and Appendix A of
*Identifiable Equivariant Networks are Layerwise Equivariant* (`arXiv:2601.21645v2`), together with
the generalized layerwise adjunction extension,
the factorization through intermediate latent symmetry groups (`i = 1, ..., L - 1`), a
counterexample clarifying Remark 4.2 at the output index `i = L`, and the Deep Sets architectural
counterexample from Remark 4.3.

## Main declarations

- `Papers.arxiv_2601_21645.combinedMulAction`: combines commuting base and symmetry actions via
  a homomorphism `φ : G →* K`.
- `Papers.arxiv_2601_21645.mainTheorem_generalized_of_identifiable`,
  `Papers.arxiv_2601_21645.mainTheorem_generalized`: layerwise equivariance under generalized
  layerwise adjunction.
- `Papers.arxiv_2601_21645.mainTheorem_hom`, `Papers.arxiv_2601_21645.mainTheorem`,
  `Papers.arxiv_2601_21645.mainTheorem_of_identifiable`: Theorem 4.1,
  showing that weak identifiability (within adjunction-compatible submodels) and end-to-end
  `G`-equivariance yield layerwise `G`-equivariance, with intermediate latent actions induced by
  group homomorphisms `G →* KM.K i` for `0 < i.val < L`.
- `Papers.arxiv_2601_21645.remark_hom_last_layer_counterexample`: genuine depth-2 identifiable
  equivariant model witnessing joint non-vacuity of Theorem 4.1 and refuting Remark 4.2's `i = L`
  endpoint claim (since `KM.K (Fin.last L)` is trivial while `actOut` is nontrivial).
- `Papers.arxiv_2601_21645.generalized_adjunction_nonvacuous`: genuine depth-2 identifiable
  equivariant model with nontrivial intermediate base action witnessing joint non-vacuity of
  `mainTheorem_generalized`.
- `Papers.arxiv_2601_21645.deepSetsLinearModel`,
  `Papers.arxiv_2601_21645.deepSetsLinearSymm`,
  `Papers.arxiv_2601_21645.deepSetsPermAction`,
  `Papers.arxiv_2601_21645.deepSets_perm_hasLayerwiseAdjunction`,
  `Papers.arxiv_2601_21645.deepSetsScaleAction`,
  `Papers.arxiv_2601_21645.deepSets_scale_not_hasLayerwiseAdjunction`: Remark 4.3 Deep Sets
  architectural counterexample (`Main_icml_camera_ready.tex:417`) showing that generalized
  layerwise adjunction holds for token permutations `Equiv.Perm (Fin 2)` but fails for
  non-permutation diagonal scaling `Kˣ` when `(2 : K) ≠ 0` and `(3 : K) ≠ 0`.

## Source correspondence

From `Main_icml_camera_ready.tex` (`arXiv:2601.21645v2`):

- `\label{thm:mainthm}`, `\label{app:proof}`: `mainTheorem`, `mainTheorem_hom`,
  `mainTheorem_of_identifiable`.
- Remark 4.2 (`Main_icml_camera_ready.tex:404-406`): `mainTheorem_hom` (for `i = 1, ..., L-1`)
  and `remark_hom_last_layer_counterexample` (sharpness counterexample at `i = L`).
- `\label{rem:adjunct}`, `\label{eq:adjunct_all}`: `mainTheorem_generalized_of_identifiable`,
  `mainTheorem_generalized`, `generalized_adjunction_nonvacuous`, and for the Deep Sets
  architectural boundary in Remark 4.3 (`Main_icml_camera_ready.tex:417`),
  `deepSetsLinearModel`, `deepSets_perm_hasLayerwiseAdjunction`, and
  `deepSets_scale_not_hasLayerwiseAdjunction`.

## Formalization notes

- Remark 4.2 (`Main_icml_camera_ready.tex:404-406`) writes that for `i = 1, ..., L`, the
  `G`-action on `V_i` is induced by a homomorphism `G → K_i`. Because `K_L` is assumed trivial in
  Section 3.2 while `V_L` carries the prescribed output action `actOut`, this factorization holds
  for `i = 1, ..., L - 1` (`mainTheorem_hom`) and fails in general at `i = L` when `actOut` is
  nontrivial (`remark_hom_last_layer_counterexample`).
- When `L = 1` in the endpoint adjunction proof (`\label{app:proof}`, lines `1803-1815`), layer
  `1` coincides with layer `L`; the `L = 1` case reduces directly to end-to-end equivariance
  without shifting parameters.
-/

public section

namespace Papers.arxiv_2601_21645

universe u v w

section ActionCombinators

/-- Combine a base action `actBase : MulAction G X` with a commuting action `actK : MulAction K X`
pulled back along a homomorphism `φ : G →* K`. -/
@[instance_reducible]
def combinedMulAction {G K X : Type*} [Group G] [Group K]
    (actBase : MulAction G X) (actK : MulAction K X)
    (hcomm : ∀ (g : G) (k : K) (x : X),
      actSmul actBase g (actSmul actK k x) = actSmul actK k (actSmul actBase g x))
    (φ : G →* K) : MulAction G X where
  smul g x := actSmul actBase g (actSmul actK (φ g) x)
  one_smul x := by
    change actSmul actBase 1 (actSmul actK (φ 1) x) = x
    rw [map_one, actSmul_one, actSmul_one]
  mul_smul g h x := by
    change actSmul actBase (g * h) (actSmul actK (φ (g * h)) x) =
      actSmul actBase g (actSmul actK (φ g) (actSmul actBase h (actSmul actK (φ h) x)))
    rw [map_mul, actSmul_mul, actSmul_mul, hcomm h (φ g)]

@[simp]
lemma actSmul_combinedMulAction {G K X : Type*} [Group G] [Group K]
    (actBase : MulAction G X) (actK : MulAction K X)
    (hcomm : ∀ (g : G) (k : K) (x : X),
      actSmul actBase g (actSmul actK k x) = actSmul actK k (actSmul actBase g x))
    (φ : G →* K) (g : G) (x : X) :
    actSmul (combinedMulAction actBase actK hcomm φ) g x =
      actSmul actBase g (actSmul actK (φ g) x) := by
  rw [actSmul_def]
  rfl

end ActionCombinators

section GeneralizedProof

private lemma evalUpTo_equiv_shift {L : ℕ} {M : DeepModel.{u, v} L} {G : Type*} [Group G]
    (actBase : (i : Fin (L + 1)) → MulAction G (M.V i))
    (actTheta : (i : Fin L) → MulAction G (M.Theta i))
    (hadj : ∀ (i : Fin L) (g : G) (x : M.V i.castSucc) (θᵢ : M.Theta i),
      actSmul (actBase i.succ) g⁻¹ (M.layer i (actSmul (actBase i.castSucc) g x) θᵢ) =
        M.layer i x (actSmul (actTheta i) g⁻¹ θᵢ))
    (θ : M.Param) (g : G) :
    ∀ (k : ℕ) (hk : k ≤ L) (x : M.V 0),
      M.evalUpTo (fun i ↦ actSmul (actTheta i) g⁻¹ (θ i)) k hk x =
        actSmul (actBase ⟨k, Nat.lt_succ_of_le hk⟩) g⁻¹
          (M.evalUpTo θ k hk (actSmul (actBase 0) g x))
  | 0, _, x => by
    simp only [DeepModel.evalUpTo_zero]
    exact (actSmul_inv_smul (actBase 0) g x).symm
  | k + 1, hk, x => by
    rw [DeepModel.evalUpTo_succ, DeepModel.evalUpTo_succ]
    rw [evalUpTo_equiv_shift actBase actTheta hadj θ g k (Nat.le_of_succ_le hk) x]
    have hstep := (hadj (⟨k, hk⟩ : Fin L) g
      (actSmul (actBase (⟨k, hk⟩ : Fin L).castSucc) g⁻¹
        (M.evalUpTo θ k (Nat.le_of_succ_le hk) (actSmul (actBase 0) g x)))
      (θ (⟨k, hk⟩ : Fin L))).symm
    rw [actSmul_smul_inv] at hstep
    exact hstep

private lemma identifiable_generalized_hom {L : ℕ} {M : DeepModel.{u, v} L}
    (KM : LatentSymmetry.{u, v, w} M) {G : Type*} [Group G]
    (actBase : (i : Fin (L + 1)) → MulAction G (M.V i))
    (hAdj : HasLayerwiseAdjunction KM G actBase)
    {θ : M.Param} (hId : IsIdentifiable KM θ)
    (hEq : IsEquivariant M G (actBase 0) (actBase (Fin.last L)) θ) :
    ∃ ρ : (i : Fin (L + 1)) → (G →* KM.K i),
      ∀ (i : Fin L) (g : G) (x : M.V i.castSucc),
        M.layer i (actSmul (combinedMulAction (actBase i.castSucc) (KM.actionK i.castSucc)
          (((hasLayerwiseAdjunction_iff KM G actBase).mp hAdj).1 i.castSucc)
          (ρ i.castSucc)) g x) (θ i) =
          actSmul (combinedMulAction (actBase i.succ) (KM.actionK i.succ)
            (((hasLayerwiseAdjunction_iff KM G actBase).mp hAdj).1 i.succ)
            (ρ i.succ)) g (M.layer i x (θ i)) := by
  classical
  rw [hasLayerwiseAdjunction_iff] at hAdj
  rw [isEquivariant_iff] at hEq
  rw [isIdentifiable_iff] at hId
  rcases hAdj with ⟨hcomm, actTheta, hadj⟩
  have hSymmEq : ∀ g : G,
      ∃! k : (i : Fin (L + 1)) → KM.K i,
        ∀ (i : Fin L) (x : M.V i.castSucc),
          M.layer i x (actSmul (actTheta i) g⁻¹ (θ i)) =
            actSmul (KM.actionK i.succ) (k i.succ)
              (M.layer i (actSmul (KM.actionK i.castSucc) (k i.castSucc)⁻¹ x) (θ i)) := by
    intro g
    refine hId (fun i ↦ actSmul (actTheta i) g⁻¹ (θ i)) fun x ↦ ?_
    rw [DeepModel.eval_def, DeepModel.eval_def,
      evalUpTo_equiv_shift actBase actTheta hadj θ g L (Nat.le_refl L) x]
    have hEq' := hEq g x
    rw [DeepModel.eval_def, DeepModel.eval_def] at hEq'
    change M.evalUpTo θ L (Nat.le_refl L) x =
      actSmul (actBase (Fin.last L)) g⁻¹
        (M.evalUpTo θ L (Nat.le_refl L) (actSmul (actBase 0) g x))
    rw [hEq', actSmul_inv_smul]
  choose k hk_eq hk_uniq using hSymmEq
  have hstep : ∀ (g : G) (i : Fin L) (z : M.V i.castSucc),
      M.layer i (actSmul (actBase i.castSucc) g
        (actSmul (KM.actionK i.castSucc) (k g i.castSucc) z)) (θ i) =
      actSmul (actBase i.succ) g
        (actSmul (KM.actionK i.succ) (k g i.succ) (M.layer i z (θ i))) := by
    intro g i z
    have hadj_i := hadj i g (actSmul (KM.actionK i.castSucc) (k g i.castSucc) z) (θ i)
    have hkeq := hk_eq g i (actSmul (KM.actionK i.castSucc) (k g i.castSucc) z)
    rw [actSmul_inv_smul] at hkeq
    rw [hkeq] at hadj_i
    have hres := congrArg (actSmul (actBase i.succ) g) hadj_i
    rw [actSmul_smul_inv] at hres
    exact hres
  have hk_mul : ∀ (g h : G) (i : Fin (L + 1)), k (g * h) i = k g i * k h i := by
    intro g h
    have hm : k (g * h) = fun i ↦ k g i * k h i := by
      refine (hk_uniq (g * h) (fun i ↦ k g i * k h i) ?_).symm
      intro i x
      set u : M.V i.castSucc :=
        actSmul (KM.actionK i.castSucc) (k g i.castSucc * k h i.castSucc)⁻¹ x
      have hgh_step : M.layer i (actSmul (actBase i.castSucc) (g * h) x) (θ i) =
          actSmul (actBase i.succ) (g * h)
            (actSmul (KM.actionK i.succ) (k g i.succ * k h i.succ) (M.layer i u (θ i))) := by
        have hx_u : x = actSmul (KM.actionK i.castSucc) (k g i.castSucc * k h i.castSucc) u :=
          (actSmul_smul_inv _ _ x).symm
        calc
          M.layer i (actSmul (actBase i.castSucc) (g * h) x) (θ i)
              = M.layer i (actSmul (actBase i.castSucc) g
                  (actSmul (KM.actionK i.castSucc) (k g i.castSucc)
                    (actSmul (actBase i.castSucc) h
                      (actSmul (KM.actionK i.castSucc) (k h i.castSucc) u)))) (θ i) := by
                refine congrArg (fun z ↦ M.layer i z (θ i)) ?_
                rw [hx_u, actSmul_mul, actSmul_mul, hcomm i.castSucc h (k g i.castSucc)]
          _ = actSmul (actBase i.succ) g
                (actSmul (KM.actionK i.succ) (k g i.succ)
                  (M.layer i (actSmul (actBase i.castSucc) h
                    (actSmul (KM.actionK i.castSucc) (k h i.castSucc) u)) (θ i))) :=
                hstep g i _
          _ = actSmul (actBase i.succ) g
                (actSmul (KM.actionK i.succ) (k g i.succ)
                  (actSmul (actBase i.succ) h
                    (actSmul (KM.actionK i.succ) (k h i.succ) (M.layer i u (θ i))))) := by
                rw [hstep h i u]
          _ = actSmul (actBase i.succ) (g * h)
                (actSmul (KM.actionK i.succ) (k g i.succ * k h i.succ) (M.layer i u (θ i))) := by
                rw [actSmul_mul, actSmul_mul, hcomm i.succ h (k g i.succ)]
      have hadj_gh := (hadj i (g * h) x (θ i)).symm
      rw [hgh_step, actSmul_inv_smul] at hadj_gh
      exact hadj_gh
    exact congrFun hm
  refine ⟨fun i ↦ { toFun := fun g ↦ k g i, map_one' := ?_, map_mul' := ?_ }, ?_⟩
  · exact (mul_left_cancel (a := k 1 i) (by rw [← hk_mul 1 1 i, one_mul, mul_one])).symm
  · exact fun g h ↦ hk_mul g h i
  · intro i g x
    simp only [actSmul_combinedMulAction, MonoidHom.coe_mk, OneHom.coe_mk]
    exact hstep g i x

private lemma layerwise_transfer_to_ambient {L : ℕ} {M : DeepModel.{u, v} L}
    {KM : LatentSymmetry.{u, v, w} M} (S : SymmSubmodel KM)
    {G : Type*} [Group G] (actBase : (i : Fin (L + 1)) → MulAction G (M.V i))
    (actSubBase : (i : Fin (L + 1)) → MulAction G (S.toSubmodel.sub.V i))
    (hcomm : ∀ (i : Fin (L + 1)) (g : G) (k : KM.K i) (x : M.V i),
      actSmul (actBase i) g (actSmul (KM.actionK i) k x) =
        actSmul (KM.actionK i) k (actSmul (actBase i) g x))
    (hcommSub : ∀ (i : Fin (L + 1)) (g : G) (k : S.subSymm.K i) (x : S.toSubmodel.sub.V i),
      actSmul (actSubBase i) g (actSmul (S.subSymm.actionK i) k x) =
        actSmul (S.subSymm.actionK i) k (actSmul (actSubBase i) g x))
    (hAlpha : ∀ (i : Fin (L + 1)) (g : G) (x : S.toSubmodel.sub.V i),
      S.toSubmodel.alpha i (actSmul (actSubBase i) g x) =
        actSmul (actBase i) g (S.toSubmodel.alpha i x))
    (hAlphaStar : ∀ (i : Fin (L + 1)) (g : G) (x : M.V i),
      actSmul (actSubBase i) g (S.toSubmodel.alphaStar i x) =
        S.toSubmodel.alphaStar i (actSmul (actBase i) g x))
    (ρSub : (i : Fin (L + 1)) → (G →* S.subSymm.K i))
    {θSub : S.toSubmodel.sub.Param}
    (hSubEq : ∀ (i : Fin L) (g : G) (x : S.toSubmodel.sub.V i.castSucc),
      S.toSubmodel.sub.layer i
        (actSmul (combinedMulAction (actSubBase i.castSucc) (S.subSymm.actionK i.castSucc)
          (hcommSub i.castSucc) (ρSub i.castSucc)) g x) (θSub i) =
        actSmul (combinedMulAction (actSubBase i.succ) (S.subSymm.actionK i.succ)
          (hcommSub i.succ) (ρSub i.succ)) g (S.toSubmodel.sub.layer i x (θSub i))) :
    ∀ (i : Fin L) (g : G) (x : M.V i.castSucc),
      M.layer i
        (actSmul (combinedMulAction (actBase i.castSucc) (KM.actionK i.castSucc)
          (hcomm i.castSucc) ((S.gamma i.castSucc).comp (ρSub i.castSucc))) g x)
        (S.toSubmodel.liftParam θSub i) =
      actSmul (combinedMulAction (actBase i.succ) (KM.actionK i.succ)
        (hcomm i.succ) ((S.gamma i.succ).comp (ρSub i.succ))) g
        (M.layer i x (S.toSubmodel.liftParam θSub i)) := by
  intro i g x
  rw [Submodel.liftParam_apply, S.toSubmodel.comm, S.toSubmodel.comm]
  simp only [actSmul_combinedMulAction, MonoidHom.coe_comp, Function.comp_apply]
  rw [← hAlphaStar i.castSucc g, ← S.alphaStar_smul i.castSucc]
  have hsub := hSubEq i g (S.toSubmodel.alphaStar i.castSucc x)
  simp only [actSmul_combinedMulAction] at hsub
  rw [hsub, hAlpha i.succ g, S.alpha_smul i.succ]

/-- **Generalized Theorem 4.1 (`\label{rem:adjunct}`, identifiable case)**: under generalized
layerwise adjunction (`HasLayerwiseAdjunction`), an identifiable `G`-equivariant parameter yields
homomorphisms `ρᵢ : G →* KM.K i` making every layer `G`-equivariant with respect to the combined
actions `(g, x) ↦ g •_base (ρᵢ(g) •_K x)`. At endpoints `0` and `Fin.last L`, the combined
actions coincide with `actBase 0` and `actBase (Fin.last L)`. -/
theorem mainTheorem_generalized_of_identifiable {L : ℕ} {M : DeepModel.{u, v} L}
    (KM : LatentSymmetry.{u, v, w} M) {G : Type*} [Group G]
    (actBase : (i : Fin (L + 1)) → MulAction G (M.V i))
    (hAdj : HasLayerwiseAdjunction KM G actBase)
    {θ : M.Param} (hId : IsIdentifiable KM θ)
    (hEq : IsEquivariant M G (actBase 0) (actBase (Fin.last L)) θ) :
    ∃ ρ : (i : Fin (L + 1)) → (G →* KM.K i),
      let actLatent : (i : Fin (L + 1)) → MulAction G (M.V i) :=
        fun i ↦ combinedMulAction (actBase i) (KM.actionK i)
          (((hasLayerwiseAdjunction_iff KM G actBase).mp hAdj).1 i) (ρ i)
      (∀ g x, actSmul (actLatent 0) g x = actSmul (actBase 0) g x) ∧
      (∀ g x, actSmul (actLatent (Fin.last L)) g x = actSmul (actBase (Fin.last L)) g x) ∧
      (∀ i : Fin L, IsLayerEquivariant M i (actLatent i.castSucc) (actLatent i.succ) (θ i)) := by
  obtain ⟨ρ, hlayer⟩ := identifiable_generalized_hom KM actBase hAdj hId hEq
  refine ⟨ρ, ?_, ?_, fun i ↦ (isLayerEquivariant_iff M i _ _ (θ i)).mpr (hlayer i)⟩
  · intro g x
    have : Subsingleton (KM.K 0) := KM.trivial_zero
    simp [actSmul_combinedMulAction, Subsingleton.elim (ρ 0 g) 1, actSmul_one]
  · intro g x
    have : Subsingleton (KM.K (Fin.last L)) := KM.trivial_last
    simp [actSmul_combinedMulAction, Subsingleton.elim (ρ (Fin.last L) g) 1, actSmul_one]

/-- **Generalized Theorem 4.1**: if `θ` is
weakly identifiable within symmetric submodels satisfying generalized layerwise adjunction
(`SubmodelHasLayerwiseAdjunction`), `actBase` commutes with `KM.actionK`, and `M` is
`G`-equivariant at `θ`, then there exist homomorphisms `ρᵢ : G →* KM.K i` such that every layer
is `G`-equivariant under the combined actions `(g, x) ↦ g •_base (ρᵢ(g) •_K x)` (which agree with
`actBase` at the input and output endpoints). -/
theorem mainTheorem_generalized {L : ℕ} {M : DeepModel.{u, v} L}
    (KM : LatentSymmetry.{u, v, w} M) {G : Type*} [Group G]
    (actBase : (i : Fin (L + 1)) → MulAction G (M.V i))
    (hcomm : ∀ (i : Fin (L + 1)) (g : G) (k : KM.K i) (x : M.V i),
      actSmul (actBase i) g (actSmul (KM.actionK i) k x) =
        actSmul (KM.actionK i) k (actSmul (actBase i) g x))
    {θ : M.Param}
    (hWeak : IsWeaklyIdentifiableIn KM (SubmodelHasLayerwiseAdjunction G actBase) θ)
    (hEq : IsEquivariant M G (actBase 0) (actBase (Fin.last L)) θ) :
    ∃ ρ : (i : Fin (L + 1)) → (G →* KM.K i),
      let actLatent : (i : Fin (L + 1)) → MulAction G (M.V i) :=
        fun i ↦ combinedMulAction (actBase i) (KM.actionK i) (hcomm i) (ρ i)
      (∀ g x, actSmul (actLatent 0) g x = actSmul (actBase 0) g x) ∧
      (∀ g x, actSmul (actLatent (Fin.last L)) g x = actSmul (actBase (Fin.last L)) g x) ∧
      (∀ i : Fin L, IsLayerEquivariant M i (actLatent i.castSucc) (actLatent i.succ) (θ i)) := by
  rw [isWeaklyIdentifiableIn_iff] at hWeak
  rw [isEquivariant_iff] at hEq
  rcases hWeak with ⟨S, θSub, hSubLW, hIdSub, rfl⟩
  rw [submodelHasLayerwiseAdjunction_iff] at hSubLW
  rcases hSubLW with ⟨actSubBase, hSubAdj, hAlpha, hAlphaStar⟩
  have hSubAdj' := (hasLayerwiseAdjunction_iff S.subSymm G actSubBase).mp hSubAdj
  have hSubEq : IsEquivariant S.toSubmodel.sub G (actSubBase 0) (actSubBase (Fin.last L)) θSub := by
    rw [isEquivariant_iff]
    intro g x
    have h1 : S.toSubmodel.sub.eval θSub (actSmul (actSubBase 0) g x) =
        S.toSubmodel.alphaStar (Fin.last L)
          (M.eval (S.toSubmodel.liftParam θSub)
            (S.toSubmodel.alpha 0 (actSmul (actSubBase 0) g x))) := by
      rw [S.toSubmodel.eval_liftParam, S.toSubmodel.left_inv, S.toSubmodel.left_inv]
    rw [h1, hAlpha 0 g x, hEq g (S.toSubmodel.alpha 0 x), ← hAlphaStar (Fin.last L) g]
    rw [S.toSubmodel.eval_liftParam, S.toSubmodel.left_inv, S.toSubmodel.left_inv]
  obtain ⟨ρSub, hSubLayer⟩ :=
    identifiable_generalized_hom S.subSymm actSubBase hSubAdj hIdSub hSubEq
  refine ⟨fun i ↦ (S.gamma i).comp (ρSub i), ?_, ?_, fun i ↦ ?_⟩
  · intro g x
    have : Subsingleton (KM.K 0) := KM.trivial_zero
    simp [actSmul_combinedMulAction, Subsingleton.elim (S.gamma 0 (ρSub 0 g)) 1, actSmul_one]
  · intro g x
    have : Subsingleton (KM.K (Fin.last L)) := KM.trivial_last
    simp [actSmul_combinedMulAction,
      Subsingleton.elim (S.gamma (Fin.last L) (ρSub (Fin.last L) g)) 1, actSmul_one]
  · exact (isLayerEquivariant_iff M i _ _ _).mpr
      (layerwise_transfer_to_ambient S actBase actSubBase hcomm hSubAdj'.1 hAlpha hAlphaStar
        ρSub hSubLayer i)

end GeneralizedProof

section MainTheorem

@[instance_reducible]
private noncomputable def endpointBaseAction {L : ℕ} (M : DeepModel.{u, v} L) {G : Type*} [Group G]
    (actIn : MulAction G (M.V 0)) (actOut : MulAction G (M.V (Fin.last L))) :
    (i : Fin (L + 1)) → MulAction G (M.V i) := fun i ↦
  if h0 : i = 0 then h0 ▸ actIn
  else if hL : i = Fin.last L then hL ▸ actOut
  else trivialMulAction G (M.V i)

private lemma endpointBaseAction_zero {L : ℕ} (M : DeepModel.{u, v} L)
    {G : Type*} [Group G] (actIn : MulAction G (M.V 0)) (actOut : MulAction G (M.V (Fin.last L))) :
    endpointBaseAction M actIn actOut 0 = actIn := by
  simp [endpointBaseAction]

private lemma endpointBaseAction_last {L : ℕ} (hL : 1 ≤ L) (M : DeepModel.{u, v} L)
    {G : Type*} [Group G] (actIn : MulAction G (M.V 0)) (actOut : MulAction G (M.V (Fin.last L))) :
    endpointBaseAction M actIn actOut (Fin.last L) = actOut := by
  have hne : (Fin.last L : Fin (L + 1)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_last, Fin.val_zero] at hv
    omega
  simp [endpointBaseAction, hne]

private lemma endpointBaseAction_mid {L : ℕ} (M : DeepModel.{u, v} L) {G : Type*} [Group G]
    (actIn : MulAction G (M.V 0)) (actOut : MulAction G (M.V (Fin.last L)))
    {i : Fin (L + 1)} (hi0 : 0 < i.val) (hiL : i.val < L) :
    endpointBaseAction M actIn actOut i = trivialMulAction G (M.V i) := by
  have hne0 : i ≠ 0 := fun h ↦ by subst h; simp at hi0
  have hneL : i ≠ Fin.last L := fun h ↦ by subst h; simp at hiL
  simp [endpointBaseAction, hne0, hneL]

private lemma endpointBaseAction_comm {L : ℕ} {M : DeepModel.{u, v} L}
    (KM : LatentSymmetry.{u, v, w} M) {G : Type*} [Group G]
    (actIn : MulAction G (M.V 0)) (actOut : MulAction G (M.V (Fin.last L)))
    (i : Fin (L + 1)) (g : G) (k : KM.K i) (x : M.V i) :
    actSmul (endpointBaseAction M actIn actOut i) g (actSmul (KM.actionK i) k x) =
      actSmul (KM.actionK i) k (actSmul (endpointBaseAction M actIn actOut i) g x) := by
  rcases eq_or_ne i 0 with rfl | h0
  · have : Subsingleton (KM.K 0) := KM.trivial_zero
    rw [Subsingleton.elim k 1, actSmul_one, actSmul_one]
  · rcases eq_or_ne i (Fin.last L) with rfl | hL'
    · have : Subsingleton (KM.K (Fin.last L)) := KM.trivial_last
      rw [Subsingleton.elim k 1, actSmul_one, actSmul_one]
    · have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h ↦ h0 (Fin.ext h))
      have hiL : i.val < L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
        (fun h ↦ hL' (Fin.ext h))
      rw [endpointBaseAction_mid M actIn actOut hi0 hiL]
      simp

private lemma actSmul_endpointBaseAction_zero {L : ℕ} (M : DeepModel.{u, v} L)
    {G : Type*} [Group G] (actIn : MulAction G (M.V 0))
    (actOut : MulAction G (M.V (Fin.last L))) {i : Fin (L + 1)} (hi : i = 0)
    (g : G) (x : M.V i) :
    actSmul (endpointBaseAction M actIn actOut i) g x =
      cast (congrArg M.V hi).symm (actSmul actIn g (cast (congrArg M.V hi) x)) := by
  subst hi
  rw [endpointBaseAction_zero]
  rfl

private lemma actSmul_endpointBaseAction_eq_last {L : ℕ} (hL : 1 ≤ L) (M : DeepModel.{u, v} L)
    {G : Type*} [Group G] (actIn : MulAction G (M.V 0))
    (actOut : MulAction G (M.V (Fin.last L))) {i : Fin (L + 1)} (hi : i = Fin.last L)
    (g : G) (x : M.V i) :
    actSmul (endpointBaseAction M actIn actOut i) g x =
      cast (congrArg M.V hi).symm (actSmul actOut g (cast (congrArg M.V hi) x)) := by
  subst hi
  rw [endpointBaseAction_last hL]
  rfl

private lemma hasLayerwiseAdjunction_of_endpoint {L : ℕ} (hL : 2 ≤ L) {M : DeepModel.{u, v} L}
    (KM : LatentSymmetry.{u, v, w} M) {G : Type*} [Group G]
    {actIn : MulAction G (M.V 0)} {actOut : MulAction G (M.V (Fin.last L))}
    (hAdj : HasEndpointAdjunction (Nat.le_trans (by decide : 1 ≤ 2) hL) M G actIn actOut) :
    HasLayerwiseAdjunction KM G (endpointBaseAction M actIn actOut) := by
  have hL1 : 1 ≤ L := Nat.le_trans (by decide : 1 ≤ 2) hL
  rw [hasLayerwiseAdjunction_iff]
  refine ⟨endpointBaseAction_comm KM actIn actOut, ?_⟩
  rw [hasEndpointAdjunction_iff] at hAdj
  rcases hAdj with ⟨⟨actFirst, hFirst⟩, ⟨actLast, hLast⟩⟩
  let actTheta : (i : Fin L) → MulAction G (M.Theta i) := fun i ↦
    if h0 : i = ⟨0, hL1⟩ then h0 ▸ actFirst
    else if hlast : i = lastLayerIdx hL1 then hlast ▸ actLast
    else trivialMulAction G (M.Theta i)
  refine ⟨actTheta, fun i g x θᵢ ↦ ?_⟩
  rcases eq_or_ne i ⟨0, hL1⟩ with rfl | h0
  · have hsucc0 : 0 < ((⟨0, hL1⟩ : Fin L).succ).val := by simp
    have hsuccL : ((⟨0, hL1⟩ : Fin L).succ).val < L := by simp; omega
    rw [actSmul_endpointBaseAction_zero M actIn actOut (i := (⟨0, hL1⟩ : Fin L).castSucc) rfl,
      endpointBaseAction_mid M actIn actOut hsucc0 hsuccL]
    simp only [actSmul_trivialMulAction]
    have hθ : actTheta ⟨0, hL1⟩ = actFirst := by simp [actTheta]
    rw [hθ]
    exact hFirst g x θᵢ
  · rcases eq_or_ne i (lastLayerIdx hL1) with rfl | hlast
    · have hcast0 : 0 < ((lastLayerIdx hL1).castSucc).val := by
        simp; omega
      have hcastL : ((lastLayerIdx hL1).castSucc).val < L := by
        simp; omega
      rw [endpointBaseAction_mid M actIn actOut hcast0 hcastL, actSmul_trivialMulAction]
      have hne0' : lastLayerIdx hL1 ≠ ⟨0, hL1⟩ := h0
      have hθ : actTheta (lastLayerIdx hL1) = actLast := by
        simp [actTheta, hne0']
      rw [hθ]
      have hcast := hLast g⁻¹ x θᵢ
      rw [actSmul_endpointBaseAction_eq_last hL1 M actIn actOut (lastLayerIdx_succ hL1) g⁻¹
        (M.layer (lastLayerIdx hL1) x θᵢ), hcast]
      simp
    · have hcast0 : 0 < (i.castSucc).val := by
        simp only [Fin.val_castSucc]
        exact Nat.pos_of_ne_zero fun hv ↦ h0 (Fin.ext hv)
      have hcastL : (i.castSucc).val < L := by
        simp only [Fin.val_castSucc]
        exact i.isLt
      have hsucc0 : 0 < (i.succ).val := by simp
      have hsuccL : (i.succ).val < L := by
        have hne_last : i.val ≠ L - 1 := fun hv ↦ hlast (Fin.ext hv)
        have := i.isLt
        simp only [Fin.val_succ]
        omega
      rw [endpointBaseAction_mid M actIn actOut hcast0 hcastL,
        endpointBaseAction_mid M actIn actOut hsucc0 hsuccL]
      have hθ : actTheta i = trivialMulAction G (M.Theta i) := by
        simp [actTheta, h0, hlast]
      rw [hθ]
      simp

private lemma submodelEndpoint_implies_layerwise {L : ℕ} (hL : 2 ≤ L) {M : DeepModel.{u, v} L}
    {KM : LatentSymmetry.{u, v, w} M} {G : Type*} [Group G]
    {actIn : MulAction G (M.V 0)} {actOut : MulAction G (M.V (Fin.last L))}
    {S : SymmSubmodel KM} (hSub : SubmodelHasEndpointAdjunction
      (Nat.le_trans (by decide : 1 ≤ 2) hL) G actIn actOut S) :
    SubmodelHasLayerwiseAdjunction G (endpointBaseAction M actIn actOut) S := by
  have hL1 : 1 ≤ L := Nat.le_trans (by decide : 1 ≤ 2) hL
  rw [submodelHasEndpointAdjunction_iff] at hSub
  rw [submodelHasLayerwiseAdjunction_iff]
  refine ⟨endpointBaseAction S.toSubmodel.sub (S.toSubmodel.pullInAction actIn)
      (S.toSubmodel.pullOutAction actOut),
    hasLayerwiseAdjunction_of_endpoint hL S.subSymm hSub, ?_, ?_⟩
  · intro i g x
    rcases eq_or_ne i 0 with rfl | h0
    · rw [endpointBaseAction_zero, endpointBaseAction_zero]
      exact S.toSubmodel.alpha_zero_pullInAction actIn g x
    · rcases eq_or_ne i (Fin.last L) with rfl | hL'
      · rw [endpointBaseAction_last hL1, endpointBaseAction_last hL1]
        exact S.toSubmodel.alpha_last_pullOutAction actOut g x
      · have hi0 : 0 < i.val := Nat.pos_of_ne_zero fun hv ↦ h0 (Fin.ext hv)
        have hiL : i.val < L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
          fun hv ↦ hL' (Fin.ext hv)
        rw [endpointBaseAction_mid _ _ _ hi0 hiL, endpointBaseAction_mid _ _ _ hi0 hiL]
        simp
  · intro i g x
    rcases eq_or_ne i 0 with rfl | h0
    · rw [endpointBaseAction_zero, endpointBaseAction_zero]
      exact S.toSubmodel.alphaStar_zero_pullInAction actIn g x
    · rcases eq_or_ne i (Fin.last L) with rfl | hL'
      · rw [endpointBaseAction_last hL1, endpointBaseAction_last hL1]
        exact S.toSubmodel.alphaStar_last_pullOutAction actOut g x
      · have hi0 : 0 < i.val := Nat.pos_of_ne_zero fun hv ↦ h0 (Fin.ext hv)
        have hiL : i.val < L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
          fun hv ↦ hL' (Fin.ext hv)
        rw [endpointBaseAction_mid _ _ _ hi0 hiL, endpointBaseAction_mid _ _ _ hi0 hiL]
        simp

/-- **Theorem 4.1 with Remark 4.2 homomorphism factorization**: for a
depth-`L` (`1 ≤ L`) deep model `M` with latent symmetries `KM`, if `θ` is weakly identifiable within
symmetric submodels satisfying the endpoint adjunction property (`SubmodelHasEndpointAdjunction`)
and `M` is end-to-end `G`-equivariant at `θ`, then there exist group homomorphisms
`ρᵢ : G →* KM.K i` for intermediate layers `i = 1, ..., L - 1` (captured cleanly for all
`i : Fin (L + 1)` with `0 < i.val < L`) inducing `G`-actions on `M.V i` such that every layer
`M.layer i` is `G`-equivariant at `θ i`. -/
theorem mainTheorem_hom {L : ℕ} (hL : 1 ≤ L) {M : DeepModel.{u, v} L}
    (KM : LatentSymmetry.{u, v, w} M) {G : Type*} [Group G]
    (actIn : MulAction G (M.V 0)) (actOut : MulAction G (M.V (Fin.last L)))
    {θ : M.Param}
    (hWeak : IsWeaklyIdentifiableIn KM (SubmodelHasEndpointAdjunction hL G actIn actOut) θ)
    (hEq : IsEquivariant M G actIn actOut θ) :
    ∃ ρ : (i : Fin (L + 1)) → (G →* KM.K i),
      let actLatent : (i : Fin (L + 1)) → MulAction G (M.V i) := fun i ↦
        if h0 : i = 0 then h0 ▸ actIn
        else if hlast : i = Fin.last L then hlast ▸ actOut
        else pullMulActionHom (KM.actionK i) (ρ i)
      (∀ i : Fin L, IsLayerEquivariant M i (actLatent i.castSucc) (actLatent i.succ) (θ i)) := by
  classical
  rcases Nat.eq_or_lt_of_le hL with rfl | hL2
  · refine ⟨fun _ ↦ 1, fun i ↦ ?_⟩
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    have hc0 : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
    have hs0 : (0 : Fin 1).succ = Fin.last 1 := rfl
    have hne : (Fin.last 1 : Fin 2) ≠ 0 := by decide
    rw [isLayerEquivariant_iff]
    intro g x
    simp only [hc0, hs0, ↓reduceDIte, hne]
    simpa [DeepModel.eval_one] using (isEquivariant_iff M G actIn actOut θ).mp hEq g x
  · have hWeakGen : IsWeaklyIdentifiableIn KM
        (SubmodelHasLayerwiseAdjunction G (endpointBaseAction M actIn actOut)) θ := by
      rw [isWeaklyIdentifiableIn_iff] at hWeak ⊢
      rcases hWeak with ⟨S, θSub, hSub, hIdSub, hLift⟩
      exact ⟨S, θSub, submodelEndpoint_implies_layerwise hL2 hSub, hIdSub, hLift⟩
    have hEq' : IsEquivariant M G (endpointBaseAction M actIn actOut 0)
        (endpointBaseAction M actIn actOut (Fin.last L)) θ := by
      rw [endpointBaseAction_zero, endpointBaseAction_last hL]
      exact hEq
    obtain ⟨ρ, h0, hlast, hlayer⟩ := mainTheorem_generalized KM (endpointBaseAction M actIn actOut)
      (endpointBaseAction_comm KM actIn actOut) hWeakGen hEq'
    refine ⟨ρ, fun i ↦ ?_⟩
    rw [isLayerEquivariant_iff]
    intro g x
    have hsame : ∀ (j : Fin (L + 1)) (g : G) (y : M.V j),
        actSmul (if hj0 : j = 0 then hj0 ▸ actIn
          else if hjL : j = Fin.last L then hjL ▸ actOut
          else pullMulActionHom (KM.actionK j) (ρ j)) g y =
        actSmul (combinedMulAction (endpointBaseAction M actIn actOut j) (KM.actionK j)
          (endpointBaseAction_comm KM actIn actOut j) (ρ j)) g y := by
      intro j g y
      rcases eq_or_ne j 0 with rfl | hj0
      · simp only [↓reduceDIte]
        rw [← endpointBaseAction_zero M actIn actOut]
        exact (h0 g y).symm
      · rcases eq_or_ne j (Fin.last L) with rfl | hjL
        · simp only [hj0, ↓reduceDIte]
          conv_lhs => rw [← endpointBaseAction_last hL M actIn actOut]
          exact (hlast g y).symm
        · have hj0' : 0 < j.val := Nat.pos_of_ne_zero fun hv ↦ hj0 (Fin.ext hv)
          have hjL' : j.val < L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
            fun hv ↦ hjL (Fin.ext hv)
          simp only [hj0, hjL, ↓reduceDIte, actSmul_combinedMulAction, actSmul_pullMulActionHom]
          rw [endpointBaseAction_mid M actIn actOut hj0' hjL', actSmul_trivialMulAction]
    rw [hsame i.castSucc, hsame i.succ]
    exact (isLayerEquivariant_iff M i _ _ (θ i)).mp (hlayer i) g x

/-- **Theorem 4.1**: under weak identifiability and end-to-end
`G`-equivariance, there exist group actions of `G` on the intermediate latent spaces
`V₁, ..., V_{L-1}` (extending `actIn` on `V₀` and `actOut` on `V_L`) making every layer
`G`-equivariant at `θᵢ`. -/
theorem mainTheorem {L : ℕ} (hL : 1 ≤ L) {M : DeepModel.{u, v} L}
    (KM : LatentSymmetry.{u, v, w} M) {G : Type*} [Group G]
    (actIn : MulAction G (M.V 0)) (actOut : MulAction G (M.V (Fin.last L)))
    {θ : M.Param}
    (hWeak : IsWeaklyIdentifiableIn KM (SubmodelHasEndpointAdjunction hL G actIn actOut) θ)
    (hEq : IsEquivariant M G actIn actOut θ) :
    ∃ actMid : (i : Fin (L + 1)) → MulAction G (M.V i),
      (∀ g x, actSmul (actMid 0) g x = actSmul actIn g x) ∧
      (∀ g x, actSmul (actMid (Fin.last L)) g x = actSmul actOut g x) ∧
      (∀ i : Fin L, IsLayerEquivariant M i (actMid i.castSucc) (actMid i.succ) (θ i)) := by
  classical
  obtain ⟨ρ, hlayer⟩ := mainTheorem_hom hL KM actIn actOut hWeak hEq
  refine ⟨fun i ↦ if h0 : i = 0 then h0 ▸ actIn
      else if hlast : i = Fin.last L then hlast ▸ actOut
      else pullMulActionHom (KM.actionK i) (ρ i), ?_, ?_, hlayer⟩
  · intro g x
    simp
  · intro g x
    have hne : (Fin.last L : Fin (L + 1)) ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_last, Fin.val_zero] at hv
      omega
    simp [hne]

/-- **Identifiable specialization of Theorem 4.1**: an identifiable parameter `θ` of a model
satisfying `HasEndpointAdjunction` and end-to-end `G`-equivariance is layerwise equivariant, with
intermediate latent actions factoring through homomorphisms `G →* KM.K i`. -/
theorem mainTheorem_of_identifiable {L : ℕ} (hL : 1 ≤ L) {M : DeepModel.{u, v} L}
    (KM : LatentSymmetry.{u, v, w} M) {G : Type*} [Group G]
    (actIn : MulAction G (M.V 0)) (actOut : MulAction G (M.V (Fin.last L)))
    (hAdj : HasEndpointAdjunction hL M G actIn actOut)
    {θ : M.Param} (hId : IsIdentifiable KM θ)
    (hEq : IsEquivariant M G actIn actOut θ) :
    ∃ ρ : (i : Fin (L + 1)) → (G →* KM.K i),
      let actLatent : (i : Fin (L + 1)) → MulAction G (M.V i) := fun i ↦
        if h0 : i = 0 then h0 ▸ actIn
        else if hlast : i = Fin.last L then hlast ▸ actOut
        else pullMulActionHom (KM.actionK i) (ρ i)
      (∀ i : Fin L, IsLayerEquivariant M i (actLatent i.castSucc) (actLatent i.succ) (θ i)) := by
  have hSubAdj : SubmodelHasEndpointAdjunction hL G actIn actOut (SymmSubmodel.refl KM) :=
    (submodelHasEndpointAdjunction_refl hL KM G actIn actOut).mpr hAdj
  exact mainTheorem_hom hL KM actIn actOut (hId.isWeaklyIdentifiableIn hSubAdj) hEq

end MainTheorem

section CounterexampleAndNonVacuity

private lemma eval_two {M : DeepModel.{u, v} 2} (θ : M.Param) (x : M.V 0) :
    M.eval θ x = M.layer 1 (M.layer 0 x (θ 0)) (θ 1) := by
  rw [DeepModel.eval_def, DeepModel.evalUpTo_succ, DeepModel.evalUpTo_succ,
    DeepModel.evalUpTo_zero]
  rfl

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  rcases i with ⟨n, hn⟩
  match n with
  | 0 => exact h0
  | 1 => exact h1

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  rcases i with ⟨n, hn⟩
  match n with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

@[instance_reducible]
private def permBoolAction : MulAction (Equiv.Perm Bool) Bool where
  smul p b := p b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private def natPermK : ℕ → Type
  | 0 => PUnit
  | 1 => Equiv.Perm Bool
  | _ + 2 => PUnit

@[instance_reducible]
private def natPermGroupK : ∀ n : ℕ, Group (natPermK n)
  | 0 => inferInstanceAs (Group PUnit)
  | 1 => inferInstanceAs (Group (Equiv.Perm Bool))
  | _ + 2 => inferInstanceAs (Group PUnit)

@[instance_reducible]
private def natPermActionK {X : Type} (actMid : MulAction (Equiv.Perm Bool) X) :
    ∀ n : ℕ, @MulAction (natPermK n) X (natPermGroupK n).toMonoid
  | 0 => trivialMulAction PUnit X
  | 1 => actMid
  | _ + 2 => trivialMulAction PUnit X

private abbrev constModel (X : Type) (step : X → Equiv.Perm Bool → X) : DeepModel.{0, 0} 2 where
  V := fun _ ↦ X
  Theta := fun _ ↦ Equiv.Perm Bool
  layer _ := step

private lemma constModel_eval (X : Type) (step : X → Equiv.Perm Bool → X)
    (θ : (constModel X step).Param) (x : X) :
    (constModel X step).eval θ x = step (step x (θ 0)) (θ 1) := by
  rw [eval_two]

private def constSymm (X : Type) (step : X → Equiv.Perm Bool → X)
    (actMid : MulAction (Equiv.Perm Bool) X) :
    LatentSymmetry.{0, 0, 0} (constModel X step) where
  K i := natPermK i.val
  groupK i := natPermGroupK i.val
  actionK i := natPermActionK actMid i.val
  trivial_zero := inferInstanceAs (Subsingleton PUnit)
  trivial_last := inferInstanceAs (Subsingleton PUnit)

private lemma constSymm_act0 (X : Type) (step : X → Equiv.Perm Bool → X)
    (actMid : MulAction (Equiv.Perm Bool) X) (k : (constSymm X step actMid).K 0) (x : X) :
    actSmul ((constSymm X step actMid).actionK 0) k x = x :=
  actSmul_trivialMulAction k x

private lemma constSymm_act1 (X : Type) (step : X → Equiv.Perm Bool → X)
    (actMid : MulAction (Equiv.Perm Bool) X) (k : (constSymm X step actMid).K 1) (x : X) :
    actSmul ((constSymm X step actMid).actionK 1) k x = actMid.smul k x := by
  rw [actSmul_def]
  rfl

private lemma constSymm_act2 (X : Type) (step : X → Equiv.Perm Bool → X)
    (actMid : MulAction (Equiv.Perm Bool) X) (k : (constSymm X step actMid).K 2) (x : X) :
    actSmul ((constSymm X step actMid).actionK 2) k x = x :=
  actSmul_trivialMulAction k x

private lemma constSymm_act_last (X : Type) (step : X → Equiv.Perm Bool → X)
    (actMid : MulAction (Equiv.Perm Bool) X)
    (k : (constSymm X step actMid).K (Fin.last 2)) (x : X) :
    actSmul ((constSymm X step actMid).actionK (Fin.last 2)) k x = x :=
  actSmul_trivialMulAction k x

/-- **Remark 4.2 sharpness counterexample (`Main_icml_camera_ready.tex:404-406`) and Theorem 4.1
joint non-vacuity**: there exists a depth-2 deep model `M` with latent symmetries `KM`, an
identifiable parameter `θ`, a nontrivial group `G = Equiv.Perm Bool` satisfying
`HasEndpointAdjunction` and end-to-end `G`-equivariance, such that (1) every layer is
`G`-equivariant with intermediate homomorphism `G →* KM.K 1`, yet (2) no group homomorphism
`φ : G →* KM.K (Fin.last 2)` induces the output action on `M.V (Fin.last 2)`, because
`KM.K (Fin.last 2)` is trivial while `actOut` is nontrivial. -/
theorem remark_hom_last_layer_counterexample :
    ∃ (M : DeepModel.{0, 0} 2) (KM : LatentSymmetry.{0, 0, 0} M)
      (G : Type) (_ : Group G)
      (actIn : MulAction G (M.V 0)) (actOut : MulAction G (M.V (Fin.last 2)))
      (θ : M.Param),
      HasEndpointAdjunction (by decide : 1 ≤ 2) M G actIn actOut ∧
      IsIdentifiable KM θ ∧
      IsEquivariant M G actIn actOut θ ∧
      (¬ ∃ φ : G →* KM.K (Fin.last 2),
        ∀ (g : G) (x : M.V (Fin.last 2)),
          actSmul (pullMulActionHom (KM.actionK (Fin.last 2)) φ) g x =
            actSmul actOut g x) := by
  let step : Bool → Equiv.Perm Bool → Bool := fun x p ↦ p x
  let M := constModel Bool step
  let KM := constSymm Bool step permBoolAction
  let actFirst : MulAction (Equiv.Perm Bool) (Equiv.Perm Bool) :=
    { smul := fun g p ↦ p * g⁻¹
      one_smul := fun p ↦ by
        change p * (1 : Equiv.Perm Bool)⁻¹ = p
        simp
      mul_smul := fun g h p ↦ by
        change p * (g * h)⁻¹ = (p * h⁻¹) * g⁻¹
        simp [mul_assoc] }
  let actLast : MulAction (Equiv.Perm Bool) (Equiv.Perm Bool) :=
    { smul := fun g p ↦ g * p
      one_smul := fun p ↦ by
        change (1 : Equiv.Perm Bool) * p = p
        simp
      mul_smul := fun g h p ↦ by
        change (g * h) * p = g * (h * p)
        simp [mul_assoc] }
  have hAdj : HasEndpointAdjunction (by decide : 1 ≤ 2) M (Equiv.Perm Bool)
      permBoolAction permBoolAction := by
    rw [hasEndpointAdjunction_iff]
    refine ⟨⟨actFirst, fun g x θ₁ ↦ ?_⟩, ⟨actLast, fun g x θ₂ ↦ ?_⟩⟩
    · simp only [actSmul_def]
      change θ₁ (g x) = (θ₁ * (g⁻¹)⁻¹) x
      rw [inv_inv, Equiv.Perm.mul_apply]
    · simp only [actSmul_def]
      change g (θ₂ x) = (g * θ₂) x
      rw [Equiv.Perm.mul_apply]
  have hId : IsIdentifiable KM (fun _ : Fin 2 ↦ (1 : Equiv.Perm Bool)) := by
    rw [isIdentifiable_iff]
    intro θ' hEq
    have heval : ∀ x : Bool, θ' 1 (θ' 0 x) = x := fun x ↦ by
      have hx := (hEq x).symm
      rw [constModel_eval, constModel_eval] at hx
      exact hx
    have hinv : θ' 1 = (θ' 0)⁻¹ := by
      ext x
      have hx := heval ((θ' 0 : Equiv.Perm Bool)⁻¹ x)
      have hcancel : (θ' 0 : Equiv.Perm Bool) ((θ' 0 : Equiv.Perm Bool)⁻¹ x) = x := by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      rw [hcancel] at hx
      exact hx
    let k0 : (i : Fin 3) → KM.K i
      | 0 => PUnit.unit
      | 1 => θ' 0
      | 2 => PUnit.unit
    refine ⟨k0, ?_, ?_⟩
    · refine fin2_cases ?_ ?_
      · intro x
        change θ' 0 x = actSmul (KM.actionK 1) (k0 1)
          (step (actSmul (KM.actionK 0) (k0 0)⁻¹ x) 1)
        rw [constSymm_act0, constSymm_act1]
        rfl
      · intro x
        change θ' 1 x = actSmul (KM.actionK 2) (k0 2)
          (step (actSmul (KM.actionK 1) (k0 1)⁻¹ x) 1)
        rw [constSymm_act2, constSymm_act1]
        change θ' 1 x = (θ' 0 : Equiv.Perm Bool)⁻¹ x
        rw [hinv]
    · intro k' hk'
      ext i
      revert i
      refine fin3_cases ?_ ?_ ?_
      · exact @Subsingleton.elim (KM.K 0) KM.trivial_zero _ _
      · exact Equiv.ext fun b ↦ by
          have hb := hk' 0 b
          change θ' 0 b = actSmul (KM.actionK 1) (k' 1)
            (step (actSmul (KM.actionK 0) (k' 0)⁻¹ b) 1) at hb
          rw [constSymm_act0, constSymm_act1] at hb
          exact hb.symm
      · exact @Subsingleton.elim (KM.K 2) KM.trivial_last _ _
  refine ⟨M, KM, Equiv.Perm Bool, inferInstance, permBoolAction, permBoolAction,
    (fun _ ↦ 1), hAdj, hId, ?_, ?_⟩
  · rw [isEquivariant_iff]
    intro g x
    rw [constModel_eval, constModel_eval]
    rfl
  · rintro ⟨φ, hφ⟩
    have hsw := hφ (Equiv.swap false true) false
    rw [actSmul_pullMulActionHom, constSymm_act_last, actSmul_def] at hsw
    change false = Equiv.swap false true false at hsw
    simp at hsw

/-- **Joint non-vacuity for generalized layerwise adjunction**: there
exists a depth-2 deep model with nontrivial intermediate base action commuting with `KM.K 1`,
satisfying `HasLayerwiseAdjunction`, `IsIdentifiable`, and `IsEquivariant`, to which
`mainTheorem_generalized_of_identifiable` applies. -/
theorem generalized_adjunction_nonvacuous :
    ∃ (M : DeepModel.{0, 0} 2) (KM : LatentSymmetry.{0, 0, 0} M)
      (G : Type) (_ : Group G)
      (actBase : (i : Fin 3) → MulAction G (M.V i)) (θ : M.Param),
      HasLayerwiseAdjunction KM G actBase ∧
      IsIdentifiable KM θ ∧
      IsEquivariant M G (actBase 0) (actBase (Fin.last 2)) θ ∧
      (∃ (g : G) (x : M.V 1), actSmul (actBase 1) g x ≠ x) := by
  let step : Bool × Bool → Equiv.Perm Bool → Bool × Bool := fun x p ↦ (x.1, p x.2)
  let M := constModel (Bool × Bool) step
  let actSnd : MulAction (Equiv.Perm Bool) (Bool × Bool) :=
    { smul := fun k x ↦ (x.1, k x.2)
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  let KM := constSymm (Bool × Bool) step actSnd
  let actBase : (i : Fin 3) → MulAction (Equiv.Perm Bool) (Bool × Bool) := fun _ ↦
    { smul := fun g x ↦ (g x.1, x.2)
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  let actTheta : (i : Fin 2) → MulAction (Equiv.Perm Bool) (Equiv.Perm Bool) :=
    fun _ ↦ trivialMulAction (Equiv.Perm Bool) (Equiv.Perm Bool)
  have hAdj : HasLayerwiseAdjunction KM (Equiv.Perm Bool) actBase := by
    rw [hasLayerwiseAdjunction_iff]
    refine ⟨?_, actTheta, fun i g x θᵢ ↦ ?_⟩
    · refine fin3_cases ?_ ?_ ?_ <;> intro g k x
      · rw [constSymm_act0, constSymm_act0]
      · rw [constSymm_act1, constSymm_act1, actSmul_def, actSmul_def]
        rfl
      · rw [constSymm_act2, constSymm_act2]
    · rw [actSmul_trivialMulAction]
      simp only [actSmul_def]
      change (g⁻¹ (g x.1), θᵢ x.2) = (x.1, θᵢ x.2)
      simp
  have hId : IsIdentifiable KM (fun _ : Fin 2 ↦ (1 : Equiv.Perm Bool)) := by
    rw [isIdentifiable_iff]
    intro θ' hEq
    have hinv : θ' 1 = (θ' 0)⁻¹ := by
      ext b
      have hx := congrArg Prod.snd (hEq (false, (θ' 0 : Equiv.Perm Bool)⁻¹ b))
      rw [constModel_eval, constModel_eval] at hx
      change (θ' 0 : Equiv.Perm Bool)⁻¹ b = θ' 1 (θ' 0 ((θ' 0 : Equiv.Perm Bool)⁻¹ b)) at hx
      have hcancel : (θ' 0 : Equiv.Perm Bool) ((θ' 0 : Equiv.Perm Bool)⁻¹ b) = b := by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      rw [hcancel] at hx
      exact hx.symm
    let k0 : (i : Fin 3) → KM.K i
      | 0 => PUnit.unit
      | 1 => θ' 0
      | 2 => PUnit.unit
    refine ⟨k0, ?_, ?_⟩
    · refine fin2_cases ?_ ?_
      · intro x
        change (x.1, θ' 0 x.2) = actSmul (KM.actionK 1) (k0 1)
          (step (actSmul (KM.actionK 0) (k0 0)⁻¹ x) 1)
        rw [constSymm_act0, constSymm_act1]
        rfl
      · intro x
        change (x.1, θ' 1 x.2) = actSmul (KM.actionK 2) (k0 2)
          (step (actSmul (KM.actionK 1) (k0 1)⁻¹ x) 1)
        rw [constSymm_act2, constSymm_act1]
        change (x.1, θ' 1 x.2) = (x.1, (θ' 0 : Equiv.Perm Bool)⁻¹ x.2)
        rw [hinv]
    · intro k' hk'
      ext i
      revert i
      refine fin3_cases ?_ ?_ ?_
      · exact @Subsingleton.elim (KM.K 0) KM.trivial_zero _ _
      · exact Equiv.ext fun b ↦ by
          have hb := congrArg Prod.snd (hk' 0 (false, b))
          change (θ' 0) b = (actSmul (KM.actionK 1) (k' 1)
            (step (actSmul (KM.actionK 0) (k' 0)⁻¹ (false, b)) 1)).2 at hb
          rw [constSymm_act0, constSymm_act1] at hb
          exact hb.symm
      · exact @Subsingleton.elim (KM.K 2) KM.trivial_last _ _
  refine ⟨M, KM, Equiv.Perm Bool, inferInstance, actBase, (fun _ ↦ 1), hAdj, hId, ?_, ?_⟩
  · rw [isEquivariant_iff]
    intro g x
    rw [constModel_eval, constModel_eval]
    rfl
  · refine ⟨Equiv.swap false true, (false, false), ?_⟩
    rw [actSmul_def]
    decide

end CounterexampleAndNonVacuity

section DeepSetsCounterexample

/-- Two-token Deep Sets equivariant linear layer `f(x; (a, b))ᵢ = a xᵢ + b (x₀ + x₁)` as a
depth-`1` deep model over a commutative semiring `K`. -/
@[expose] def deepSetsLinearModel (K : Type u) [CommSemiring K] : DeepModel.{u, u} 1 where
  V _ := Fin 2 → K
  Theta _ := K × K
  layer _ x ab i := ab.1 * x i + ab.2 * (x 0 + x 1)

/-- Trivial latent symmetry structure on `deepSetsLinearModel K` (since depth `L = 1` has only
the input and output endpoint spaces, `K₀` and `K₁` are trivial `PUnit`). -/
@[expose] def deepSetsLinearSymm (K : Type u) [CommSemiring K] :
    LatentSymmetry.{u, u, 0} (deepSetsLinearModel K) where
  K _ := PUnit
  groupK _ := inferInstance
  actionK _ := trivialMulAction PUnit (Fin 2 → K)
  trivial_zero := inferInstance
  trivial_last := inferInstance

/-- Left coordinate-permutation action of `Equiv.Perm (Fin 2)` on `Fin 2 → K` given by
`(g • x) i = x (g⁻¹ i)`. -/
@[instance_reducible]
def deepSetsPermAction (K : Type u) :
    MulAction (Equiv.Perm (Fin 2)) (Fin 2 → K) where
  smul g x i := x (g⁻¹ i)
  one_smul x := rfl
  mul_smul g h x := by
    funext i
    change x ((g * h)⁻¹ i) = x (h⁻¹ (g⁻¹ i))
    rw [mul_inv_rev, Equiv.Perm.mul_apply]

/-- Pointwise evaluation of `deepSetsPermAction`. -/
@[simp]
lemma actSmul_deepSetsPermAction (K : Type u) (g : Equiv.Perm (Fin 2))
    (x : Fin 2 → K) (i : Fin 2) :
    actSmul (deepSetsPermAction K) g x i = x (g⁻¹ i) := by
  rw [actSmul_def]
  rfl

private lemma perm_fin2_sum {K : Type u} [CommSemiring K] (p : Equiv.Perm (Fin 2))
    (x : Fin 2 → K) :
    x (p 0) + x (p 1) = x 0 + x 1 := by
  have h0 : p 0 = 0 ∨ p 0 = 1 :=
    fin2_cases (P := fun i ↦ i = 0 ∨ i = 1) (Or.inl rfl) (Or.inr rfl) (p 0)
  have h1 : p 1 = 0 ∨ p 1 = 1 :=
    fin2_cases (P := fun i ↦ i = 0 ∨ i = 1) (Or.inl rfl) (Or.inr rfl) (p 1)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (p.injective (h0.trans h1.symm)) (by decide)
  · rw [h0, h1]
  · rw [h0, h1, add_comm]
  · exact absurd (p.injective (h0.trans h1.symm)) (by decide)

/-- For the two-token Deep Sets linear layer, generalized layerwise adjunction
(`\label{rem:adjunct}`, `\eqref{eq:adjunct_all}`) holds for token permutations
`Equiv.Perm (Fin 2)` with the trivial parameter action. -/
theorem deepSets_perm_hasLayerwiseAdjunction (K : Type u) [CommSemiring K] :
    HasLayerwiseAdjunction (deepSetsLinearSymm K) (Equiv.Perm (Fin 2))
      (fun _ ↦ deepSetsPermAction K) := by
  have hcomm : ∀ (g : Equiv.Perm (Fin 2)) (k : PUnit) (x : Fin 2 → K),
      actSmul (deepSetsPermAction K) g (actSmul (trivialMulAction PUnit (Fin 2 → K)) k x) =
        actSmul (trivialMulAction PUnit (Fin 2 → K)) k (actSmul (deepSetsPermAction K) g x) := by
    intro g k x
    rw [actSmul_trivialMulAction, actSmul_trivialMulAction]
  have hadj : ∀ (g : Equiv.Perm (Fin 2)) (x : Fin 2 → K) (ab : K × K),
      actSmul (deepSetsPermAction K) g⁻¹
          (fun j ↦ ab.1 * actSmul (deepSetsPermAction K) g x j +
            ab.2 * (actSmul (deepSetsPermAction K) g x 0 +
              actSmul (deepSetsPermAction K) g x 1)) =
        fun j ↦ (actSmul (trivialMulAction (Equiv.Perm (Fin 2)) (K × K)) g⁻¹ ab).1 * x j +
          (actSmul (trivialMulAction (Equiv.Perm (Fin 2)) (K × K)) g⁻¹ ab).2 * (x 0 + x 1) := by
    intro g x ab
    funext j
    rw [actSmul_trivialMulAction, actSmul_deepSetsPermAction, inv_inv,
      actSmul_deepSetsPermAction, actSmul_deepSetsPermAction, actSmul_deepSetsPermAction,
      perm_fin2_sum, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  refine (hasLayerwiseAdjunction_iff (deepSetsLinearSymm K) (Equiv.Perm (Fin 2))
    (fun _ ↦ deepSetsPermAction K)).mpr
    ⟨fun _ g k x ↦ hcomm g k x,
     fun _ ↦ trivialMulAction (Equiv.Perm (Fin 2)) (K × K),
     fun _ g x ab ↦ hadj g x ab⟩

/-- Diagonal linear scaling action of `Kˣ` on `Fin 2 → K` scaling coordinate `0` and fixing
coordinate `1`: `(g • x) 0 = g * x 0` and `(g • x) 1 = x 1`. -/
@[instance_reducible]
def deepSetsScaleAction (K : Type u) [Field K] : MulAction Kˣ (Fin 2 → K) where
  smul g x i := if i = 0 then (g : K) * x 0 else x 1
  one_smul x := by
    funext i
    revert i
    refine fin2_cases ?_ ?_
    · change (if (0 : Fin 2) = 0 then ((1 : Kˣ) : K) * x 0 else x 1) = x 0
      simp only [ite_true, Units.val_one, one_mul]
    · change (if (1 : Fin 2) = 0 then ((1 : Kˣ) : K) * x 0 else x 1) = x 1
      simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ite_false]
  mul_smul g h x := by
    funext i
    revert i
    refine fin2_cases ?_ ?_
    · change (if (0 : Fin 2) = 0 then ((g * h : Kˣ) : K) * x 0 else x 1) =
        if (0 : Fin 2) = 0 then (g : K) * (if (0 : Fin 2) = 0 then (h : K) * x 0 else x 1)
        else x 1
      simp only [ite_true, Units.val_mul, mul_assoc]
    · change (if (1 : Fin 2) = 0 then ((g * h : Kˣ) : K) * x 0 else x 1) =
        if (1 : Fin 2) = 0 then (g : K) * (if (0 : Fin 2) = 0 then (h : K) * x 0 else x 1)
        else (if (1 : Fin 2) = 0 then (h : K) * x 0 else x 1)
      simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ite_false]

/-- Pointwise evaluation of `deepSetsScaleAction`. -/
@[simp]
lemma actSmul_deepSetsScaleAction (K : Type u) [Field K] (g : Kˣ) (x : Fin 2 → K) (i : Fin 2) :
    actSmul (deepSetsScaleAction K) g x i = if i = 0 then (g : K) * x 0 else x 1 := by
  rw [actSmul_def]
  rfl

/-- **Remark 4.3 Deep Sets counterexample**: for any field `K` with
`(2 : K) ≠ 0` and `(3 : K) ≠ 0`, generalized layerwise adjunction (`\eqref{eq:adjunct_all}`)
fails for the two-token Deep Sets linear layer `deepSetsLinearModel K` under the non-permutation
diagonal scaling action `deepSetsScaleAction K`. -/
theorem deepSets_scale_not_hasLayerwiseAdjunction (K : Type u) [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    ¬ HasLayerwiseAdjunction (deepSetsLinearSymm K) Kˣ (fun _ ↦ deepSetsScaleAction K) := by
  intro hAdj
  obtain ⟨_, actTheta, hadj⟩ := (hasLayerwiseAdjunction_iff (deepSetsLinearSymm K) Kˣ
    (fun _ ↦ deepSetsScaleAction K)).mp hAdj
  let g : Kˣ := Units.mk0 (2 : K) h2
  let θ : (deepSetsLinearModel K).Theta 0 := ((0 : K), (1 : K))
  let ab' := actSmul (actTheta 0) g⁻¹ θ
  have h1 := congrFun (hadj 0 g (fun i ↦ if i = 0 then (1 : K) else 0) θ) 1
  have h0 := congrFun (hadj 0 g (fun i ↦ if i = 0 then (0 : K) else 1) θ) 0
  have hb1 : (2 : K) = ab'.2 := by
    change actSmul (deepSetsScaleAction K) g⁻¹
        (fun l ↦ (0 : K) * actSmul (deepSetsScaleAction K) g
            (fun i ↦ if i = 0 then (1 : K) else 0) l +
          (1 : K) * (actSmul (deepSetsScaleAction K) g
              (fun i ↦ if i = 0 then (1 : K) else 0) 0 +
            actSmul (deepSetsScaleAction K) g (fun i ↦ if i = 0 then (1 : K) else 0) 1)) 1 =
      ab'.1 * (if (1 : Fin 2) = 0 then (1 : K) else 0) +
        ab'.2 * ((if (0 : Fin 2) = 0 then (1 : K) else 0) +
          (if (1 : Fin 2) = 0 then (1 : K) else 0)) at h1
    simp only [actSmul_deepSetsScaleAction, g, Units.val_mk0, zero_mul, one_mul, zero_add,
      add_zero, mul_zero, mul_one, ite_true, Fin.one_eq_zero_iff, Nat.succ_ne_self,
      ite_false] at h1
    exact h1
  have hb0 : (2 : K)⁻¹ = ab'.2 := by
    change actSmul (deepSetsScaleAction K) g⁻¹
        (fun l ↦ (0 : K) * actSmul (deepSetsScaleAction K) g
            (fun i ↦ if i = 0 then (0 : K) else 1) l +
          (1 : K) * (actSmul (deepSetsScaleAction K) g
              (fun i ↦ if i = 0 then (0 : K) else 1) 0 +
            actSmul (deepSetsScaleAction K) g (fun i ↦ if i = 0 then (0 : K) else 1) 1)) 0 =
      ab'.1 * (if (0 : Fin 2) = 0 then (0 : K) else 1) +
        ab'.2 * ((if (0 : Fin 2) = 0 then (0 : K) else 1) +
          (if (1 : Fin 2) = 0 then (0 : K) else 1)) at h0
    simp only [actSmul_deepSetsScaleAction, g, Units.val_inv_eq_inv_val, Units.val_mk0,
      zero_mul, mul_zero, zero_add, mul_one, ite_true, Fin.one_eq_zero_iff, Nat.succ_ne_self,
      ite_false] at h0
    exact h0
  have hinv : (2 : K)⁻¹ = 2 := hb0.trans hb1.symm
  have hmul : (2 : K) * (2 : K)⁻¹ = 2 * 2 := congrArg ((2 : K) * ·) hinv
  rw [mul_inv_cancel₀ h2] at hmul
  have hthree : (3 : K) = 0 := by
    have h4 : (1 : K) + 3 = 1 + 0 := by
      calc (1 : K) + 3 = 2 * 2 := by norm_num
        _ = 1 := hmul.symm
        _ = 1 + 0 := (add_zero 1).symm
    exact add_left_cancel h4
  exact h3 hthree

end DeepSetsCounterexample

end Papers.arxiv_2601_21645
