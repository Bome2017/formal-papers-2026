module

public import Papers.arxiv_2605_09380.GroupBimodules

/-!
# Robinson–Benson–Webb Reciprocity for Finite Group Algebras

This module specializes Koshitani's reciprocity theorem (`Theorem 1.1`, `koshitani_reciprocity`) to
group algebras over an algebraically closed field $k$ (**Corollary 1.2**, `\label{Rob89}` /
`\label{Robinson}`):

1. Identifications $S \otimes_{kG} M \simeq_{(kH)^{\mathrm{op}}} S{\downarrow}_H$ and
   $T \otimes_{kH} M^* \simeq_{(kG)^{\mathrm{op}}} T{\uparrow}^G$ for
   $M = (kG){\downarrow}^{G \times G}_{G \times H}$, via the canonical group-algebra trace
   $\varphi(x) = x(1)$ showing $M^* \simeq kG$ as $(kH, kG)$-bimodules.
2. **Corollary 1.2 (`robinson_benson_webb_reciprocity`)**:
   $$[P(T) \mid S{\downarrow}_H]^{kH} = [P(S) \mid T{\uparrow}^G]^{kG}.$$

## Main declarations

- `Papers.arxiv_2605_09380.tensorGroupRestrictionEquivRes`: right $kH$-linear isomorphism
  $S \otimes_{kG} (kG){\downarrow}^{G \times G}_{G \times H} \simeq_{(kH)^{\mathrm{op}}}
  S{\downarrow}_H$.
- `Papers.arxiv_2605_09380.groupAlgebraTrace` and
  `Papers.arxiv_2605_09380.groupAlgebraTrace_isSymmetricFrobeniusFunctional`: the trace
  functional $\varphi(x) = x(1)$ on $kG$.
- `Papers.arxiv_2605_09380.groupInductionEquivBimoduleDual` and
  `Papers.arxiv_2605_09380.tensorBimoduleDualEquivInd`: $(kH, kG)$-bimodule equivalence
  $kG \simeq M^*$ and induced-module isomorphism
  $T \otimes_{kH} M^* \simeq_{(kG)^{\mathrm{op}}} T{\uparrow}^G$.
- `Papers.arxiv_2605_09380.robinson_benson_webb_reciprocity`: **Corollary 1.2**
  (`\label{Rob89}` / `\label{Robinson}`).

## Source correspondence

- `Robinson-Benson-Webb-arXiv.tex`, Section 1, Corollary 1.2
  (`\label{Rob89}` / `\label{Robinson}`, lines 335--352).
-/

public section

namespace Papers.arxiv_2605_09380

open MulOpposite TauCeti

universe u v u₁ u₁' u₂ u₂'

/-! ### Bimodule Identifications for Restriction and Induction -/

section GroupIdentifications

variable {k : Type u} [Field k] {G : Type v} [Group G] (H : Subgroup G)

private noncomputable def tensorGroupRestrictionEquivResAux
    (S : Type u₁) [AddCommGroup S] [Module k S]
    [Module (MonoidAlgebra k G)ᵐᵒᵖ S] [IsScalarTower k (MonoidAlgebra k G)ᵐᵒᵖ S] :
    BalancedTensorProduct k (MonoidAlgebra k G) S (GroupRestrictionBimodule k H) ≃ₗ[k]
      ResRightModule k H S :=
  (BalancedTensorProduct.congr (LinearEquiv.refl k S)
    { toFun := GroupRestrictionBimodule.toAlgebra
      invFun := GroupRestrictionBimodule.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).trans
    ((BalancedTensorProduct.rid k (MonoidAlgebra k G) S).trans
      (ResRightModule.toLinearEquiv k H S).symm)

private lemma tensorGroupRestrictionEquivResAux_tmul
    (S : Type u₁) [AddCommGroup S] [Module k S]
    [Module (MonoidAlgebra k G)ᵐᵒᵖ S] [IsScalarTower k (MonoidAlgebra k G)ᵐᵒᵖ S]
    (s : S) (m : GroupRestrictionBimodule k H) :
    (tensorGroupRestrictionEquivResAux H S
      (BalancedTensorProduct.tmul k (MonoidAlgebra k G) s m)).val =
      op m.toAlgebra • s := by
  rw [tensorGroupRestrictionEquivResAux, LinearEquiv.trans_apply]
  have h1 :
      (BalancedTensorProduct.congr (LinearEquiv.refl k S)
        { toFun := GroupRestrictionBimodule.toAlgebra
          invFun := GroupRestrictionBimodule.mk
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
        (BalancedTensorProduct.tmul k (MonoidAlgebra k G) s m) =
      BalancedTensorProduct.tmul k (MonoidAlgebra k G) s m.toAlgebra :=
    BalancedTensorProduct.congr_tmul _ _ _ _ s m
  rw [h1, LinearEquiv.trans_apply, BalancedTensorProduct.rid_tmul]
  simp

/-- $S \otimes_{kG} (kG){\downarrow}^{G \times G}_{G \times H} \simeq_{(kH)^{\mathrm{op}}}
S{\downarrow}_H$. -/
noncomputable def tensorGroupRestrictionEquivRes
    (S : Type u₁) [AddCommGroup S] [Module k S]
    [Module (MonoidAlgebra k G)ᵐᵒᵖ S] [IsScalarTower k (MonoidAlgebra k G)ᵐᵒᵖ S] :
    let _ := BalancedTensorProduct.rightModule (k := k) (A := MonoidAlgebra k G)
      (M := S) (N := GroupRestrictionBimodule k H) (MonoidAlgebra k H)ᵐᵒᵖ
    BalancedTensorProduct k (MonoidAlgebra k G) S (GroupRestrictionBimodule k H)
      ≃ₗ[(MonoidAlgebra k H)ᵐᵒᵖ] ResRightModule k H S :=
  let _ := BalancedTensorProduct.rightModule (k := k) (A := MonoidAlgebra k G)
    (M := S) (N := GroupRestrictionBimodule k H) (MonoidAlgebra k H)ᵐᵒᵖ
  let e0 := tensorGroupRestrictionEquivResAux H S
  { toFun := e0
    invFun := e0.symm
    left_inv := e0.left_inv
    right_inv := e0.right_inv
    map_add' := e0.map_add
    map_smul' := fun b z ↦ by
      rw [RingHom.id_apply]
      induction z using BalancedTensorProduct.induction_on with
      | ht s m =>
        apply ResRightModule.ext
        rw [BalancedTensorProduct.smul_tmul_right]
        change (tensorGroupRestrictionEquivResAux H S
            (BalancedTensorProduct.tmul k (MonoidAlgebra k G) s (b • m))).val =
          op (MonoidAlgebra.mapDomainRingHom k H.subtype b.unop) •
            (tensorGroupRestrictionEquivResAux H S
              (BalancedTensorProduct.tmul k (MonoidAlgebra k G) s m)).val
        rw [tensorGroupRestrictionEquivResAux_tmul, tensorGroupRestrictionEquivResAux_tmul]
        change op (m.toAlgebra * MonoidAlgebra.mapDomainRingHom k H.subtype b.unop) • s =
          op (MonoidAlgebra.mapDomainRingHom k H.subtype b.unop) • (op m.toAlgebra • s)
        rw [op_mul, mul_smul]
      | ha x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy] }

end GroupIdentifications

section GroupTrace

/-- Trace functional $\varphi(x) = x(1)$ on the group algebra $kG$. -/
def groupAlgebraTrace (k : Type u) [Field k] (G : Type v) [Group G] :
    MonoidAlgebra k G →ₗ[k] k where
  toFun x := x.coeff 1
  map_add' x y := DFunLike.congr_fun (MonoidAlgebra.coeff_add x y) 1
  map_smul' c x := DFunLike.congr_fun (MonoidAlgebra.coeff_smul c x) 1

lemma groupAlgebraTrace_isSymmetricFrobeniusFunctional
    {k : Type u} [Field k] {G : Type v} [Group G] [Finite G] :
    (groupAlgebraTrace k G).IsSymmetricFrobeniusFunctional := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hmul (x y : MonoidAlgebra k G) :
      groupAlgebraTrace k G (x * y) =
        x.coeff.sum fun a r ↦ y.coeff.sum fun b s ↦ if a * b = 1 then r * s else 0 :=
    MonoidAlgebra.coeff_mul x y 1
  have hcomm (x y : MonoidAlgebra k G) :
      groupAlgebraTrace k G (x * y) = groupAlgebraTrace k G (y * x) := by
    rw [hmul, hmul, Finsupp.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases hgh : g * h = 1
    · have hhg : h * g = 1 := by rw [eq_inv_of_mul_eq_one_right hgh, inv_mul_cancel]
      simp [hgh, hhg, mul_comm]
    · have hhg : h * g ≠ 1 := fun h1 ↦ hgh (by rw [eq_inv_of_mul_eq_one_right h1, inv_mul_cancel])
      simp [hgh, hhg]
  have hleft : ∀ x : MonoidAlgebra k G, (∀ y, groupAlgebraTrace k G (x * y) = 0) → x = 0 :=
    fun x hx ↦ by
      refine MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_)
      have h1 := hx (MonoidAlgebra.single g⁻¹ 1)
      rw [hmul] at h1
      simp only [MonoidAlgebra.coeff_single, Finsupp.sum] at h1
      rw [Finset.sum_eq_single g] at h1
      · simpa using h1
      · intro h _ hne
        have hne1 : h * g⁻¹ ≠ 1 := fun heq ↦ hne (eq_of_mul_inv_eq_one heq)
        simp [hne1]
      · intro hg
        simp [Finsupp.notMem_support_iff.mp hg]
  exact ⟨LinearMap.IsFrobeniusFunctional.of_left hleft, hcomm⟩

end GroupTrace

section GroupDualIdentifications

variable {k : Type u} [Field k] {G : Type v} [Group G] (H : Subgroup G)

private def groupInductionToAlgebraLinearEquiv :
    GroupInductionBimodule k H ≃ₗ[k] MonoidAlgebra k G where
  toFun := GroupInductionBimodule.toAlgebra
  invFun := GroupInductionBimodule.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def groupRestrictionToAlgebraLinearEquiv :
    GroupRestrictionBimodule k H ≃ₗ[k] MonoidAlgebra k G where
  toFun := GroupRestrictionBimodule.toAlgebra
  invFun := GroupRestrictionBimodule.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- $(kH, kG)$-bimodule equivalence $kG \simeq M^*$ for
$M = (kG){\downarrow}^{G \times G}_{G \times H}$. -/
noncomputable def groupInductionEquivBimoduleDual [Finite G] :
    GroupInductionBimodule k H ≃ₗ[k]
      BimoduleDual k (MonoidAlgebra k G) (MonoidAlgebra k H) (GroupRestrictionBimodule k H) :=
  ((groupInductionToAlgebraLinearEquiv H).trans
    ((groupAlgebraTrace_isSymmetricFrobeniusFunctional
      (k := k) (G := G)).isFrobeniusFunctional.toDualEquiv)).trans
    ((LinearEquiv.congrLeft k k (groupRestrictionToAlgebraLinearEquiv H)).symm.trans
      (BimoduleDual.toDualLinearEquiv k (MonoidAlgebra k G) (MonoidAlgebra k H)
        (GroupRestrictionBimodule k H)).symm)

private lemma groupInductionEquivBimoduleDual_apply [Finite G]
    (y : GroupInductionBimodule k H) (m : GroupRestrictionBimodule k H) :
    (groupInductionEquivBimoduleDual H y).toLinearMap m =
      groupAlgebraTrace k G (y.toAlgebra * m.toAlgebra) := by
  simp [groupInductionEquivBimoduleDual, groupInductionToAlgebraLinearEquiv,
    groupRestrictionToAlgebraLinearEquiv,
    LinearMap.IsFrobeniusFunctional.toDualEquiv_apply_apply,
    BimoduleDual.toDualLinearEquiv_symm_apply]

private lemma groupInductionEquivBimoduleDual_smul_left [Finite G]
    (h : MonoidAlgebra k H) (y : GroupInductionBimodule k H) :
    groupInductionEquivBimoduleDual H (h • y) = h • groupInductionEquivBimoduleDual H y := by
  ext m
  rw [groupInductionEquivBimoduleDual_apply]
  change groupAlgebraTrace k G
      ((MonoidAlgebra.mapDomainRingHom k H.subtype h * y.toAlgebra) * m.toAlgebra) =
    (groupInductionEquivBimoduleDual H y).toLinearMap (op h • m)
  rw [groupInductionEquivBimoduleDual_apply]
  change groupAlgebraTrace k G
      ((MonoidAlgebra.mapDomainRingHom k H.subtype h * y.toAlgebra) * m.toAlgebra) =
    groupAlgebraTrace k G
      (y.toAlgebra * (m.toAlgebra * MonoidAlgebra.mapDomainRingHom k H.subtype h))
  have hφ := groupAlgebraTrace_isSymmetricFrobeniusFunctional (k := k) (G := G)
  rw [mul_assoc, hφ.apply_mul_comm (MonoidAlgebra.mapDomainRingHom k H.subtype h), ← mul_assoc]

private lemma groupInductionEquivBimoduleDual_smul_right [Finite G]
    (g : (MonoidAlgebra k G)ᵐᵒᵖ) (y : GroupInductionBimodule k H) :
    groupInductionEquivBimoduleDual H (g • y) = g • groupInductionEquivBimoduleDual H y := by
  ext m
  rw [groupInductionEquivBimoduleDual_apply]
  change groupAlgebraTrace k G ((y.toAlgebra * g.unop) * m.toAlgebra) =
    (groupInductionEquivBimoduleDual H y).toLinearMap (g.unop • m)
  rw [groupInductionEquivBimoduleDual_apply]
  change groupAlgebraTrace k G ((y.toAlgebra * g.unop) * m.toAlgebra) =
    groupAlgebraTrace k G (y.toAlgebra * (g.unop * m.toAlgebra))
  rw [mul_assoc]

private noncomputable def tensorBimoduleDualEquivIndAux [Finite G]
    (T : Type u₂) [AddCommGroup T] [Module k T]
    [Module (MonoidAlgebra k H)ᵐᵒᵖ T] [IsScalarTower k (MonoidAlgebra k H)ᵐᵒᵖ T] :
    BalancedTensorProduct k (MonoidAlgebra k H) T
        (BimoduleDual k (MonoidAlgebra k G) (MonoidAlgebra k H) (GroupRestrictionBimodule k H))
      ≃ₗ[k] IndRightModule k H T :=
  (BalancedTensorProduct.congr (LinearEquiv.refl k T) (groupInductionEquivBimoduleDual H).symm
    (fun _ _ ↦ rfl)
    (fun h f ↦ by
      apply (groupInductionEquivBimoduleDual H).injective
      rw [LinearEquiv.apply_symm_apply, groupInductionEquivBimoduleDual_smul_left,
        LinearEquiv.apply_symm_apply])).trans
    { toFun := IndRightModule.mk
      invFun := IndRightModule.toTensor
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma tensorBimoduleDualEquivIndAux_tmul [Finite G]
    (T : Type u₂) [AddCommGroup T] [Module k T]
    [Module (MonoidAlgebra k H)ᵐᵒᵖ T] [IsScalarTower k (MonoidAlgebra k H)ᵐᵒᵖ T]
    (t : T)
    (f : BimoduleDual k (MonoidAlgebra k G) (MonoidAlgebra k H) (GroupRestrictionBimodule k H)) :
    (tensorBimoduleDualEquivIndAux H T
      (BalancedTensorProduct.tmul k (MonoidAlgebra k H) t f)).toTensor =
      BalancedTensorProduct.tmul k (MonoidAlgebra k H) t
        ((groupInductionEquivBimoduleDual H).symm f) := by
  rw [tensorBimoduleDualEquivIndAux, LinearEquiv.trans_apply]
  have h1 :
      (BalancedTensorProduct.congr (LinearEquiv.refl k T) (groupInductionEquivBimoduleDual H).symm
        (fun _ _ ↦ rfl)
        (fun h f ↦ by
          apply (groupInductionEquivBimoduleDual H).injective
          rw [LinearEquiv.apply_symm_apply, groupInductionEquivBimoduleDual_smul_left,
            LinearEquiv.apply_symm_apply]))
        (BalancedTensorProduct.tmul k (MonoidAlgebra k H) t f) =
      BalancedTensorProduct.tmul k (MonoidAlgebra k H) t
        ((groupInductionEquivBimoduleDual H).symm f) :=
    BalancedTensorProduct.congr_tmul _ _ _ _ t f
  rw [h1]
  rfl

/-- $T \otimes_{kH} M^* \simeq_{(kG)^{\mathrm{op}}} T{\uparrow}^G$ for any right $kH$-module $T$. -/
noncomputable def tensorBimoduleDualEquivInd [Finite G]
    (T : Type u₂) [AddCommGroup T] [Module k T]
    [Module (MonoidAlgebra k H)ᵐᵒᵖ T] [IsScalarTower k (MonoidAlgebra k H)ᵐᵒᵖ T] :
    let _ := BalancedTensorProduct.rightModule (k := k) (A := MonoidAlgebra k H)
      (M := T) (N := BimoduleDual k (MonoidAlgebra k G) (MonoidAlgebra k H)
        (GroupRestrictionBimodule k H)) (MonoidAlgebra k G)ᵐᵒᵖ
    BalancedTensorProduct k (MonoidAlgebra k H) T
        (BimoduleDual k (MonoidAlgebra k G) (MonoidAlgebra k H) (GroupRestrictionBimodule k H))
      ≃ₗ[(MonoidAlgebra k G)ᵐᵒᵖ] IndRightModule k H T :=
  let _ := BalancedTensorProduct.rightModule (k := k) (A := MonoidAlgebra k H)
    (M := T) (N := BimoduleDual k (MonoidAlgebra k G) (MonoidAlgebra k H)
      (GroupRestrictionBimodule k H)) (MonoidAlgebra k G)ᵐᵒᵖ
  let e0 := tensorBimoduleDualEquivIndAux H T
  { toFun := e0
    invFun := e0.symm
    left_inv := e0.left_inv
    right_inv := e0.right_inv
    map_add' := e0.map_add
    map_smul' := fun g z ↦ by
      let _ := BalancedTensorProduct.rightModule (k := k) (A := MonoidAlgebra k H)
        (M := T) (N := GroupInductionBimodule k H) (MonoidAlgebra k G)ᵐᵒᵖ
      rw [RingHom.id_apply]
      induction z using BalancedTensorProduct.induction_on with
      | ht t f =>
        apply IndRightModule.ext
        rw [BalancedTensorProduct.smul_tmul_right]
        have hR : (groupInductionEquivBimoduleDual H).symm (g • f) =
            g • (groupInductionEquivBimoduleDual H).symm f := by
          apply (groupInductionEquivBimoduleDual H).injective
          rw [LinearEquiv.apply_symm_apply, groupInductionEquivBimoduleDual_smul_right,
            LinearEquiv.apply_symm_apply]
        change (tensorBimoduleDualEquivIndAux H T
            (BalancedTensorProduct.tmul k (MonoidAlgebra k H) t (g • f))).toTensor =
          g • (tensorBimoduleDualEquivIndAux H T
            (BalancedTensorProduct.tmul k (MonoidAlgebra k H) t f)).toTensor
        rw [tensorBimoduleDualEquivIndAux_tmul, tensorBimoduleDualEquivIndAux_tmul, hR,
          BalancedTensorProduct.smul_tmul_right]
      | ha x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy] }

end GroupDualIdentifications

/-! ### Corollary 1.2: Robinson–Benson–Webb Reciprocity -/

section CorollaryRobinson

/-- **Corollary 1.2 (`\label{Rob89}` / `\label{Robinson}`, `robinson_benson_webb_reciprocity`)**:
let $H$ be a subgroup of a finite group $G$ over an algebraically closed field $k$, and let $S$
and $T$ be a simple right $kG$-module and a simple right $kH$-module with projective covers $P(S)$
and $P(T)$, respectively. Then
$$[P(T) \mid S{\downarrow}_H]^{kH} = [P(S) \mid T{\uparrow}^G]^{kG}.$$ -/
theorem robinson_benson_webb_reciprocity
    {k : Type u} [Field k] [IsAlgClosed k]
    {G : Type v} [Group G] [Finite G] (H : Subgroup G)
    {S : Type u₁} [AddCommGroup S] [Module k S]
    [Module (MonoidAlgebra k G)ᵐᵒᵖ S] [IsScalarTower k (MonoidAlgebra k G)ᵐᵒᵖ S]
    [IsSimpleModule (MonoidAlgebra k G)ᵐᵒᵖ S]
    {P_S : Type u₁'} [AddCommGroup P_S] [Module (MonoidAlgebra k G)ᵐᵒᵖ P_S]
    {fS : P_S →ₗ[(MonoidAlgebra k G)ᵐᵒᵖ] S} (hfS : TauCeti.IsProjectiveCover fS)
    {T : Type u₂} [AddCommGroup T] [Module k T]
    [Module (MonoidAlgebra k H)ᵐᵒᵖ T] [IsScalarTower k (MonoidAlgebra k H)ᵐᵒᵖ T]
    [IsSimpleModule (MonoidAlgebra k H)ᵐᵒᵖ T]
    {P_T : Type u₂'} [AddCommGroup P_T] [Module (MonoidAlgebra k H)ᵐᵒᵖ P_T]
    {fT : P_T →ₗ[(MonoidAlgebra k H)ᵐᵒᵖ] T} (hfT : TauCeti.IsProjectiveCover fT)
    [hNoethS : IsNoetherian (MonoidAlgebra k H)ᵐᵒᵖ (ResRightModule k H S)]
    [hArtS : IsArtinian (MonoidAlgebra k H)ᵐᵒᵖ (ResRightModule k H S)]
    [hNoethT : IsNoetherian (MonoidAlgebra k G)ᵐᵒᵖ (IndRightModule k H T)]
    [hArtT : IsArtinian (MonoidAlgebra k G)ᵐᵒᵖ (IndRightModule k H T)] :
    TauCeti.indecomposableMultiplicity (MonoidAlgebra k H)ᵐᵒᵖ (ResRightModule k H S) P_T =
      TauCeti.indecomposableMultiplicity (MonoidAlgebra k G)ᵐᵒᵖ (IndRightModule k H T) P_S := by
  let _ := BalancedTensorProduct.rightModule (k := k) (A := MonoidAlgebra k G)
    (M := S) (N := GroupRestrictionBimodule k H) (MonoidAlgebra k H)ᵐᵒᵖ
  let _ := BalancedTensorProduct.rightModule (k := k) (A := MonoidAlgebra k H)
    (M := T) (N := BimoduleDual k (MonoidAlgebra k G) (MonoidAlgebra k H)
      (GroupRestrictionBimodule k H)) (MonoidAlgebra k G)ᵐᵒᵖ
  let e1 := Submodule.orderIsoMapComap (tensorGroupRestrictionEquivRes (k := k) H S)
  let e2 := Submodule.orderIsoMapComap (tensorBimoduleDualEquivInd (k := k) H T)
  have hNoeth1 : IsNoetherian (MonoidAlgebra k H)ᵐᵒᵖ
      (BalancedTensorProduct k (MonoidAlgebra k G) S (GroupRestrictionBimodule k H)) :=
    isNoetherian_of_linearEquiv (tensorGroupRestrictionEquivRes (k := k) H S).symm
  have hArt1 : IsArtinian (MonoidAlgebra k H)ᵐᵒᵖ
      (BalancedTensorProduct k (MonoidAlgebra k G) S (GroupRestrictionBimodule k H)) :=
    RelEmbedding.wellFounded ⟨⟨e1, e1.injective⟩, e1.lt_iff_lt⟩ hArtS
  have hNoeth2 : IsNoetherian (MonoidAlgebra k G)ᵐᵒᵖ
      (BalancedTensorProduct k (MonoidAlgebra k H) T
        (BimoduleDual k (MonoidAlgebra k G) (MonoidAlgebra k H)
          (GroupRestrictionBimodule k H))) :=
    isNoetherian_of_linearEquiv (tensorBimoduleDualEquivInd (k := k) H T).symm
  have hArt2 : IsArtinian (MonoidAlgebra k G)ᵐᵒᵖ
      (BalancedTensorProduct k (MonoidAlgebra k H) T
        (BimoduleDual k (MonoidAlgebra k G) (MonoidAlgebra k H)
          (GroupRestrictionBimodule k H))) :=
    RelEmbedding.wellFounded ⟨⟨e2, e2.injective⟩, e2.lt_iff_lt⟩ hArtT
  have _ := hNoeth1
  have _ := hArt1
  have _ := hNoeth2
  have _ := hArt2
  have hMain := koshitani_reciprocity
    (k := k)
    (A := MonoidAlgebra k G) (isSymmetricAlgebra_monoidAlgebra G)
    (B := MonoidAlgebra k H) (isSymmetricAlgebra_monoidAlgebra H)
    (M := GroupRestrictionBimodule k H)
    (S := S) (T := T)
    hfS hfT
  have hL :
      TauCeti.indecomposableMultiplicity (MonoidAlgebra k H)ᵐᵒᵖ
          (BalancedTensorProduct k (MonoidAlgebra k G) S (GroupRestrictionBimodule k H)) P_T =
        TauCeti.indecomposableMultiplicity (MonoidAlgebra k H)ᵐᵒᵖ (ResRightModule k H S) P_T :=
    TauCeti.indecomposableMultiplicity_eq_of_linearEquiv
      (tensorGroupRestrictionEquivRes (k := k) H S)
  have hR :
      TauCeti.indecomposableMultiplicity (MonoidAlgebra k G)ᵐᵒᵖ
          (BalancedTensorProduct k (MonoidAlgebra k H) T
            (BimoduleDual k (MonoidAlgebra k G) (MonoidAlgebra k H)
              (GroupRestrictionBimodule k H))) P_S =
        TauCeti.indecomposableMultiplicity (MonoidAlgebra k G)ᵐᵒᵖ (IndRightModule k H T) P_S :=
    TauCeti.indecomposableMultiplicity_eq_of_linearEquiv
      (tensorBimoduleDualEquivInd (k := k) H T)
  rw [← hL, ← hR]
  exact hMain

end CorollaryRobinson

end Papers.arxiv_2605_09380
