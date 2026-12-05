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

public import Papers.arxiv_2606_17796.FinDimSubspaces
public import Papers.arxiv_2606_17796.BoundedNormalDual
public import Papers.arxiv_2606_17796.DualCones
public import PaperLib.GroupTheory.Semigroup.NormalCrossConnection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Cross-Connections $\Gamma_C$ and $\Delta_C$ (`arXiv:2606.17796`, Section 3)

Formalization of Sections 3.1–3.2 (`sn-article.tex:211–293`) of Anju–Romeo (`arXiv:2606.17796`):

1. **Idempotent $Q_{C^{-1}(N)}$ and subspace conjugation**: `conjSubspaceC`, `invConjSubspaceC`,
   `conjMapC`, `invConjMapC`, `conjOp`, `invConjOp`, and `conjStarProj C N` ($Q_{C^{-1}(N)}$)
   with range $C^{-1}(N)$ and kernel $C^{-1}(N^\perp)$.
2. **Cross-connection $\Gamma_C : \mathscr{F}(H') \to N^*\mathscr{F}(H)$**
   (`sn-article.tex:221–238`): `gammaCrossConnection`, local isomorphism,
   $\mathcal{M}$-set covering, and `isCrossConnection_gammaCrossConnection`.
3. **Dual cross-connection $\Delta_C : \mathscr{F}(H) \to N^*\mathscr{F}(H')$**
   (`sn-article.tex:276–293`): `deltaCrossConnection`, local isomorphism, $\mathcal{M}$-set
   covering, and `isCrossConnection_deltaCrossConnection`.

(Duality $\chi_C$, linked cones $\tilde{S}\Gamma_C$, and normed algebra isomorphisms are in
`Papers.arxiv_2606_17796.LinkedCones`.)

## Main declarations

- `Papers.arxiv_2606_17796.conjSubspaceC`, `Papers.arxiv_2606_17796.invConjSubspaceC`,
  `Papers.arxiv_2606_17796.conjMapC`, `Papers.arxiv_2606_17796.invConjMapC`,
  `Papers.arxiv_2606_17796.conjOp`, `Papers.arxiv_2606_17796.invConjOp`,
  `Papers.arxiv_2606_17796.conjStarProj`.
- `Papers.arxiv_2606_17796.gammaCrossConnection`,
  `Papers.arxiv_2606_17796.isCrossConnection_gammaCrossConnection`.
- `Papers.arxiv_2606_17796.deltaCrossConnection`,
  `Papers.arxiv_2606_17796.isCrossConnection_deltaCrossConnection`.

## Source correspondence

- `sn-article.tex`, Section 3, lines 211–293 (`arXiv:2606.17796`).

## Formalization Notes

None in this module (`invConjOp` / `conjOp` match paper left-to-right conjugation conventions).
-/

public section

namespace Papers.arxiv_2606_17796

open CategoryTheory Semigroup
open FinDimSubspaceCat (hom hom_ext eqToHom_apply_coe incl_apply_coe)
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right adjoint_comp opNorm_le_bound)
open InnerProductSpace (toDual)
open scoped InnerProduct

attribute [local instance] FinDimSubspaceCat.finiteDimensional
/-! ### 1. Conjugated Subspaces, Morphisms, and Idempotent $Q_{C^{-1}(N)}$ -/

section SubspaceConjugation

variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Forward image $C(M) \in \mathscr{F}(H)$ of a finite-dimensional subspace $M$ under
$C : H \simeq_L H$. -/
noncomputable def conjSubspaceC (C : H ≃L[𝕜] H) (M : FinDimSubspaceCat 𝕜 H) :
    FinDimSubspaceCat 𝕜 H :=
  ⟨M.toSubmodule.map C.toLinearMap,
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp M.finiteDimensional).map _)⟩

theorem conjSubspaceC_def (C : H ≃L[𝕜] H) (M : FinDimSubspaceCat 𝕜 H) :
    (conjSubspaceC C M).toSubmodule = M.toSubmodule.map C.toLinearMap := by rfl

@[simp, grind =]
theorem mem_conjSubspaceC_iff (C : H ≃L[𝕜] H) (M : FinDimSubspaceCat 𝕜 H) (y : H) :
    y ∈ (conjSubspaceC C M).toSubmodule ↔ C.symm y ∈ M.toSubmodule := by
  refine Submodule.mem_map.trans ⟨?_, fun hy ↦ ⟨C.symm y, hy, by simp⟩⟩
  rintro ⟨x, hx, rfl⟩
  simpa using hx

theorem apply_mem_conjSubspaceC (C : H ≃L[𝕜] H) {M : FinDimSubspaceCat 𝕜 H} {m : H}
    (hm : m ∈ M.toSubmodule) : C m ∈ (conjSubspaceC C M).toSubmodule := by
  simp [hm]

private lemma invConjSubspaceC_finite (C : H ≃L[𝕜] H) (N : FinDimSubspaceCat 𝕜 H) :
    FiniteDimensional 𝕜 (N.toSubmodule.comap C.toLinearMap) := by
  let f : N.toSubmodule.comap C.toLinearMap →ₗ[𝕜] N.toSubmodule :=
    { toFun := fun x ↦ ⟨C x.1, x.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (C.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (C.map_smul _ _) }
  exact Module.Finite.of_injective f fun x y h ↦
    Subtype.ext (C.injective (congrArg Subtype.val h))

/-- Preimage $C^{-1}(N) \in \mathscr{F}(H)$ of a finite-dimensional subspace $N$ under
$C : H \simeq_L H$. -/
noncomputable def invConjSubspaceC (C : H ≃L[𝕜] H) (N : FinDimSubspaceCat 𝕜 H) :
    FinDimSubspaceCat 𝕜 H :=
  ⟨N.toSubmodule.comap C.toLinearMap, invConjSubspaceC_finite C N⟩

theorem invConjSubspaceC_def (C : H ≃L[𝕜] H) (N : FinDimSubspaceCat 𝕜 H) :
    (invConjSubspaceC C N).toSubmodule = N.toSubmodule.comap C.toLinearMap := by rfl

@[simp, grind =]
theorem mem_invConjSubspaceC_iff (C : H ≃L[𝕜] H) (N : FinDimSubspaceCat 𝕜 H) (x : H) :
    x ∈ (invConjSubspaceC C N).toSubmodule ↔ C x ∈ N.toSubmodule := by rfl

theorem symm_apply_mem_invConjSubspaceC (C : H ≃L[𝕜] H) {N : FinDimSubspaceCat 𝕜 H} {n : H}
    (hn : n ∈ N.toSubmodule) : C.symm n ∈ (invConjSubspaceC C N).toSubmodule := by
  simp [hn]

@[simp]
theorem invConjSubspaceC_conjSubspaceC (C : H ≃L[𝕜] H) (M : FinDimSubspaceCat 𝕜 H) :
    invConjSubspaceC C (conjSubspaceC C M) = M :=
  FinDimSubspaceCat.ext <| by ext x; simp

@[simp]
theorem conjSubspaceC_invConjSubspaceC (C : H ≃L[𝕜] H) (N : FinDimSubspaceCat 𝕜 H) :
    conjSubspaceC C (invConjSubspaceC C N) = N :=
  FinDimSubspaceCat.ext <| by ext y; simp

theorem conjSubspaceC_le_iff (C : H ≃L[𝕜] H) (M₁ M₂ : FinDimSubspaceCat 𝕜 H) :
    subLE (conjSubspaceC C M₁) (conjSubspaceC C M₂) ↔ subLE M₁ M₂ :=
  ⟨fun h x hx ↦ by simpa using h (apply_mem_conjSubspaceC C hx),
    fun h y hy ↦ (mem_conjSubspaceC_iff C M₂ y).mpr (h ((mem_conjSubspaceC_iff C M₁ y).mp hy))⟩

theorem invConjSubspaceC_le_iff (C : H ≃L[𝕜] H) (N₁ N₂ : FinDimSubspaceCat 𝕜 H) :
    subLE (invConjSubspaceC C N₁) (invConjSubspaceC C N₂) ↔ subLE N₁ N₂ := by
  rw [← conjSubspaceC_le_iff C, conjSubspaceC_invConjSubspaceC, conjSubspaceC_invConjSubspaceC]

theorem conjSubspaceC_le_iff_le_invConjSubspaceC (C : H ≃L[𝕜] H) (M N : FinDimSubspaceCat 𝕜 H) :
    subLE (conjSubspaceC C M) N ↔ subLE M (invConjSubspaceC C N) := by
  rw [← invConjSubspaceC_le_iff C, invConjSubspaceC_conjSubspaceC]

/-- Conjugated morphism $(C^{-1} S C)|_{C(M_1)} : C(M_1) \to C(M_2)$ (standard composition
$C \circ S \circ C^{-1}$) for $S : M_1 \to M_2$. -/
noncomputable def conjMapC (C : H ≃L[𝕜] H) {M₁ M₂ : FinDimSubspaceCat 𝕜 H} (S : M₁ ⟶ M₂) :
    conjSubspaceC C M₁ ⟶ conjSubspaceC C M₂ where
  toFun y := ⟨C (hom S ⟨C.symm y.1, (mem_conjSubspaceC_iff C M₁ y.1).mp y.2⟩ : H),
    apply_mem_conjSubspaceC C (hom S _).2⟩
  map_add' y₁ y₂ := Subtype.ext <| by
    change C (hom S ⟨C.symm (y₁.1 + y₂.1), _⟩ : H) =
      C (hom S ⟨C.symm y₁.1, _⟩ : H) + C (hom S ⟨C.symm y₂.1, _⟩ : H)
    rw [show (⟨C.symm (y₁.1 + y₂.1), _⟩ : M₁.toSubmodule) = ⟨C.symm y₁.1,
      (mem_conjSubspaceC_iff C M₁ y₁.1).mp y₁.2⟩ + ⟨C.symm y₂.1,
      (mem_conjSubspaceC_iff C M₁ y₂.1).mp y₂.2⟩ from Subtype.ext (C.symm.map_add _ _),
      map_add, Submodule.coe_add, C.map_add]
  map_smul' c y := Subtype.ext <| by
    change C (hom S ⟨C.symm (c • y.1), _⟩ : H) = c • C (hom S ⟨C.symm y.1, _⟩ : H)
    rw [show (⟨C.symm (c • y.1), _⟩ : M₁.toSubmodule) = c • ⟨C.symm y.1,
      (mem_conjSubspaceC_iff C M₁ y.1).mp y.2⟩ from Subtype.ext (C.symm.map_smul _ _),
      map_smul, Submodule.coe_smul, C.map_smul]

theorem conjMapC_def (C : H ≃L[𝕜] H) {M₁ M₂ : FinDimSubspaceCat 𝕜 H} (S : M₁ ⟶ M₂)
    (y : (conjSubspaceC C M₁).toSubmodule) :
    (hom (conjMapC C S) y : H) =
      C (hom S ⟨C.symm y.1, (mem_conjSubspaceC_iff C M₁ y.1).mp y.2⟩ : H) := by rfl

@[simp, grind =]
theorem conjMapC_apply_coe (C : H ≃L[𝕜] H) {M₁ M₂ : FinDimSubspaceCat 𝕜 H} (S : M₁ ⟶ M₂)
    (y : (conjSubspaceC C M₁).toSubmodule) :
    (hom (conjMapC C S) y : H) =
      C (hom S ⟨C.symm y.1, (mem_conjSubspaceC_iff C M₁ y.1).mp y.2⟩ : H) := by rfl

@[simp]
theorem conjMapC_id (C : H ≃L[𝕜] H) (M : FinDimSubspaceCat 𝕜 H) :
    conjMapC C (𝟙 M) = 𝟙 (conjSubspaceC C M) :=
  hom_ext fun _ ↦ Subtype.ext (by simp)

@[simp]
theorem conjMapC_comp (C : H ≃L[𝕜] H) {M₁ M₂ M₃ : FinDimSubspaceCat 𝕜 H}
    (S₁ : M₁ ⟶ M₂) (S₂ : M₂ ⟶ M₃) :
    conjMapC C (S₁ ≫ S₂) = conjMapC C S₁ ≫ conjMapC C S₂ :=
  hom_ext fun _ ↦ Subtype.ext (by simp)

@[simp]
theorem conjMapC_incl (C : H ≃L[𝕜] H) {M₁ M₂ : FinDimSubspaceCat 𝕜 H} (h : subLE M₁ M₂) :
    conjMapC C (incl h : M₁ ⟶ M₂) = incl ((conjSubspaceC_le_iff C M₁ M₂).mpr h) :=
  hom_ext fun _ ↦ Subtype.ext (by simp)

theorem conjMapC_injective (C : H ≃L[𝕜] H) {M₁ M₂ : FinDimSubspaceCat 𝕜 H} :
    Function.Injective (conjMapC C (M₁ := M₁) (M₂ := M₂)) := fun S₁ S₂ h ↦
  hom_ext fun m ↦ Subtype.ext <| C.injective <| by
    simpa [conjMapC_apply_coe] using congrArg
      (fun φ : conjSubspaceC C M₁ ⟶ conjSubspaceC C M₂ ↦
        (hom φ ⟨C m.1, apply_mem_conjSubspaceC C m.2⟩ : H)) h

/-- Inverse-conjugated morphism $(C T C^{-1})|_{C^{-1}(N_1)} : C^{-1}(N_1) \to C^{-1}(N_2)$
(standard composition $C^{-1} \circ T \circ C$) for $T : N_1 \to N_2$. -/
noncomputable def invConjMapC (C : H ≃L[𝕜] H) {N₁ N₂ : FinDimSubspaceCat 𝕜 H} (T : N₁ ⟶ N₂) :
    invConjSubspaceC C N₁ ⟶ invConjSubspaceC C N₂ where
  toFun x := ⟨C.symm (hom T ⟨C x.1, (mem_invConjSubspaceC_iff C N₁ x.1).mp x.2⟩ : H),
    symm_apply_mem_invConjSubspaceC C (hom T _).2⟩
  map_add' x₁ x₂ := Subtype.ext <| by
    change C.symm (hom T ⟨C (x₁.1 + x₂.1), _⟩ : H) =
      C.symm (hom T ⟨C x₁.1, _⟩ : H) + C.symm (hom T ⟨C x₂.1, _⟩ : H)
    rw [show (⟨C (x₁.1 + x₂.1), _⟩ : N₁.toSubmodule) = ⟨C x₁.1, x₁.2⟩ + ⟨C x₂.1, x₂.2⟩
      from Subtype.ext (C.map_add _ _), map_add, Submodule.coe_add, C.symm.map_add]
  map_smul' c x := Subtype.ext <| by
    change C.symm (hom T ⟨C (c • x.1), _⟩ : H) = c • C.symm (hom T ⟨C x.1, _⟩ : H)
    rw [show (⟨C (c • x.1), _⟩ : N₁.toSubmodule) = c • ⟨C x.1, x.2⟩
      from Subtype.ext (C.map_smul _ _), map_smul, Submodule.coe_smul, C.symm.map_smul]

theorem invConjMapC_def (C : H ≃L[𝕜] H) {N₁ N₂ : FinDimSubspaceCat 𝕜 H} (T : N₁ ⟶ N₂)
    (x : (invConjSubspaceC C N₁).toSubmodule) :
    (hom (invConjMapC C T) x : H) =
      C.symm (hom T ⟨C x.1, (mem_invConjSubspaceC_iff C N₁ x.1).mp x.2⟩ : H) := by rfl

@[simp, grind =]
theorem invConjMapC_apply_coe (C : H ≃L[𝕜] H) {N₁ N₂ : FinDimSubspaceCat 𝕜 H} (T : N₁ ⟶ N₂)
    (x : (invConjSubspaceC C N₁).toSubmodule) :
    (hom (invConjMapC C T) x : H) =
      C.symm (hom T ⟨C x.1, (mem_invConjSubspaceC_iff C N₁ x.1).mp x.2⟩ : H) := by rfl

@[simp]
theorem invConjMapC_id (C : H ≃L[𝕜] H) (N : FinDimSubspaceCat 𝕜 H) :
    invConjMapC C (𝟙 N) = 𝟙 (invConjSubspaceC C N) :=
  hom_ext fun _ ↦ Subtype.ext (by simp)

@[simp]
theorem invConjMapC_comp (C : H ≃L[𝕜] H) {N₁ N₂ N₃ : FinDimSubspaceCat 𝕜 H}
    (T₁ : N₁ ⟶ N₂) (T₂ : N₂ ⟶ N₃) :
    invConjMapC C (T₁ ≫ T₂) = invConjMapC C T₁ ≫ invConjMapC C T₂ :=
  hom_ext fun _ ↦ Subtype.ext (by simp)

@[simp]
theorem invConjMapC_incl (C : H ≃L[𝕜] H) {N₁ N₂ : FinDimSubspaceCat 𝕜 H} (h : subLE N₁ N₂) :
    invConjMapC C (incl h : N₁ ⟶ N₂) = incl ((invConjSubspaceC_le_iff C N₁ N₂).mpr h) :=
  hom_ext fun _ ↦ Subtype.ext (by simp)

/-- Operator conjugation `C ∘L T ∘L C.symm` inside `finiteRankSubalgebra 𝕜 H` (paper left-to-right
`C⁻¹ T C`). -/
noncomputable def conjOp (C : H ≃L[𝕜] H) (T : finiteRankSubalgebra 𝕜 H) :
    finiteRankSubalgebra 𝕜 H :=
  ⟨C.toContinuousLinearMap.comp ((T : H →L[𝕜] H).comp C.symm.toContinuousLinearMap), by
    rw [mem_finiteRankSubalgebra_iff]
    exact ((mem_finiteRankSubalgebra_iff.mp T.2).comp_right _).comp_left _⟩

theorem conjOp_def (C : H ≃L[𝕜] H) (T : finiteRankSubalgebra 𝕜 H) :
    (conjOp C T : H →L[𝕜] H) =
      C.toContinuousLinearMap.comp ((T : H →L[𝕜] H).comp C.symm.toContinuousLinearMap) := by
  rfl

@[simp, grind =]
theorem conjOp_apply (C : H ≃L[𝕜] H) (T : finiteRankSubalgebra 𝕜 H) (x : H) :
    (conjOp C T : H →L[𝕜] H) x = C ((T : H →L[𝕜] H) (C.symm x)) := by rfl

@[simp]
theorem conjOp_zero (C : H ≃L[𝕜] H) : conjOp C 0 = 0 := Subtype.ext (by ext; simp)

@[simp]
theorem conjOp_add (C : H ≃L[𝕜] H) (T₁ T₂ : finiteRankSubalgebra 𝕜 H) :
    conjOp C (T₁ + T₂) = conjOp C T₁ + conjOp C T₂ := Subtype.ext (by ext; simp)

@[simp]
theorem conjOp_neg (C : H ≃L[𝕜] H) (T : finiteRankSubalgebra 𝕜 H) :
    conjOp C (-T) = -conjOp C T := Subtype.ext (by ext; simp)

@[simp]
theorem conjOp_sub (C : H ≃L[𝕜] H) (T₁ T₂ : finiteRankSubalgebra 𝕜 H) :
    conjOp C (T₁ - T₂) = conjOp C T₁ - conjOp C T₂ := Subtype.ext (by ext; simp)

@[simp]
theorem conjOp_smul (C : H ≃L[𝕜] H) (k : 𝕜) (T : finiteRankSubalgebra 𝕜 H) :
    conjOp C (k • T) = k • conjOp C T := Subtype.ext (by ext; simp)

@[simp]
theorem conjOp_mul (C : H ≃L[𝕜] H) (T₁ T₂ : finiteRankSubalgebra 𝕜 H) :
    conjOp C (T₁ * T₂) = conjOp C T₁ * conjOp C T₂ := Subtype.ext (by ext; simp)

/-- Inverse operator conjugation `C.symm ∘L S ∘L C` inside `finiteRankSubalgebra 𝕜 H` (paper
left-to-right `C S C⁻¹`). -/
noncomputable def invConjOp (C : H ≃L[𝕜] H) (S : finiteRankSubalgebra 𝕜 H) :
    finiteRankSubalgebra 𝕜 H :=
  ⟨C.symm.toContinuousLinearMap.comp ((S : H →L[𝕜] H).comp C.toContinuousLinearMap), by
    rw [mem_finiteRankSubalgebra_iff]
    exact ((mem_finiteRankSubalgebra_iff.mp S.2).comp_right _).comp_left _⟩

theorem invConjOp_def (C : H ≃L[𝕜] H) (S : finiteRankSubalgebra 𝕜 H) :
    (invConjOp C S : H →L[𝕜] H) =
      C.symm.toContinuousLinearMap.comp ((S : H →L[𝕜] H).comp C.toContinuousLinearMap) := by
  rfl

@[simp, grind =]
theorem invConjOp_apply (C : H ≃L[𝕜] H) (S : finiteRankSubalgebra 𝕜 H) (x : H) :
    (invConjOp C S : H →L[𝕜] H) x = C.symm ((S : H →L[𝕜] H) (C x)) := by rfl

@[simp]
theorem invConjOp_zero (C : H ≃L[𝕜] H) : invConjOp C 0 = 0 := Subtype.ext (by ext; simp)

@[simp]
theorem invConjOp_add (C : H ≃L[𝕜] H) (S₁ S₂ : finiteRankSubalgebra 𝕜 H) :
    invConjOp C (S₁ + S₂) = invConjOp C S₁ + invConjOp C S₂ := Subtype.ext (by ext; simp)

@[simp]
theorem invConjOp_neg (C : H ≃L[𝕜] H) (S : finiteRankSubalgebra 𝕜 H) :
    invConjOp C (-S) = -invConjOp C S := Subtype.ext (by ext; simp)

@[simp]
theorem invConjOp_sub (C : H ≃L[𝕜] H) (S₁ S₂ : finiteRankSubalgebra 𝕜 H) :
    invConjOp C (S₁ - S₂) = invConjOp C S₁ - invConjOp C S₂ := Subtype.ext (by ext; simp)

@[simp]
theorem invConjOp_smul (C : H ≃L[𝕜] H) (k : 𝕜) (S : finiteRankSubalgebra 𝕜 H) :
    invConjOp C (k • S) = k • invConjOp C S := Subtype.ext (by ext; simp)

@[simp]
theorem invConjOp_mul (C : H ≃L[𝕜] H) (S₁ S₂ : finiteRankSubalgebra 𝕜 H) :
    invConjOp C (S₁ * S₂) = invConjOp C S₁ * invConjOp C S₂ := Subtype.ext (by ext; simp)

@[simp]
theorem conjOp_invConjOp (C : H ≃L[𝕜] H) (S : finiteRankSubalgebra 𝕜 H) :
    conjOp C (invConjOp C S) = S := Subtype.ext (by ext; simp)

@[simp]
theorem invConjOp_conjOp (C : H ≃L[𝕜] H) (T : finiteRankSubalgebra 𝕜 H) :
    invConjOp C (conjOp C T) = T := Subtype.ext (by ext; simp)

theorem conjOp_injective (C : H ≃L[𝕜] H) : Function.Injective (conjOp C) :=
  fun _ _ h ↦ by simpa using congrArg (invConjOp C) h

theorem invConjOp_injective (C : H ≃L[𝕜] H) : Function.Injective (invConjOp C) :=
  fun _ _ h ↦ by simpa using congrArg (conjOp C) h

/-- Bounded finite-rank idempotent $Q_{C^{-1}(N)} = C^{-1} P_N C$ with range $C^{-1}(N)$ and
kernel $C^{-1}(N^\perp)$ (`sn-article.tex:221`). -/
noncomputable def conjStarProj (C : H ≃L[𝕜] H) (N : FinDimSubspaceCat 𝕜 H) :
    finiteRankSubalgebra 𝕜 H :=
  invConjOp C (starProjSubalgebra N)

theorem conjStarProj_def (C : H ≃L[𝕜] H) (N : FinDimSubspaceCat 𝕜 H) :
    conjStarProj C N = invConjOp C (starProjSubalgebra N) := by rfl

@[simp, grind =]
theorem conjStarProj_apply (C : H ≃L[𝕜] H) (N : FinDimSubspaceCat 𝕜 H) (x : H) :
    (conjStarProj C N : H →L[𝕜] H) x = C.symm (N.toSubmodule.starProjection (C x)) := by rfl

theorem isIdempotentElem_conjStarProj (C : H ≃L[𝕜] H) (N : FinDimSubspaceCat 𝕜 H) :
    IsIdempotentElem (conjStarProj C N) := by
  rw [conjStarProj_def]
  change invConjOp C (starProjSubalgebra N) * invConjOp C (starProjSubalgebra N) = _
  rw [← invConjOp_mul, (isIdempotentElem_starProjSubalgebra N).eq]

@[simp]
theorem conjOp_conjStarProj (C : H ≃L[𝕜] H) (N : FinDimSubspaceCat 𝕜 H) :
    conjOp C (conjStarProj C N) = starProjSubalgebra N := by
  rw [conjStarProj_def, conjOp_invConjOp]

theorem range_conjStarProj (C : H ≃L[𝕜] H) (N : FinDimSubspaceCat 𝕜 H) :
    LinearMap.range ((conjStarProj C N : H →L[𝕜] H) : H →ₗ[𝕜] H) =
      (invConjSubspaceC C N).toSubmodule := by
  ext x; constructor
  · rintro ⟨y, rfl⟩
    change C ((conjStarProj C N : H →L[𝕜] H) y) ∈ N.toSubmodule
    rw [conjStarProj_apply, C.apply_symm_apply]
    exact N.toSubmodule.starProjection_apply_mem _
  · intro hx
    refine ⟨x, ?_⟩
    change C.symm (N.toSubmodule.starProjection (C x)) = x
    rw [N.toSubmodule.starProjection_eq_self_iff.mpr ((mem_invConjSubspaceC_iff C N x).mp hx),
      C.symm_apply_apply]

@[simp]
theorem projSubspace_conjStarProj (C : H ≃L[𝕜] H) (N : FinDimSubspaceCat 𝕜 H) :
    projSubspace (toFiniteRankLinearOp (conjStarProj C N)) = invConjSubspaceC C N :=
  FinDimSubspaceCat.ext (range_conjStarProj C N)

theorem ker_conjStarProj (C : H ≃L[𝕜] H) (N : FinDimSubspaceCat 𝕜 H) :
    LinearMap.ker ((conjStarProj C N : H →L[𝕜] H) : H →ₗ[𝕜] H) =
      N.toSubmoduleᗮ.comap C.toLinearMap := by
  ext x
  change C.symm (N.toSubmodule.starProjection (C x)) = 0 ↔ C x ∈ N.toSubmoduleᗮ
  rw [← map_zero C.symm, EmbeddingLike.apply_eq_iff_eq, N.toSubmodule.starProjection_apply,
    ZeroMemClass.coe_eq_zero, Submodule.orthogonalProjectionOnto_eq_zero_iff]

theorem conjStarProj_apply_mem (C : H ≃L[𝕜] H) {N : FinDimSubspaceCat 𝕜 H}
    (x : (invConjSubspaceC C N).toSubmodule) :
    (conjStarProj C N : H →L[𝕜] H) x.1 = x.1 := by
  rw [conjStarProj_apply,
    N.toSubmodule.starProjection_eq_self_iff.mpr ((mem_invConjSubspaceC_iff C N x.1).mp x.2),
    C.symm_apply_apply]

theorem conjStarProj_mul_of_le (C : H ≃L[𝕜] H) {N₁ N₂ : FinDimSubspaceCat 𝕜 H}
    (h : subLE N₁ N₂) :
    conjStarProj C N₁ * conjStarProj C N₂ = conjStarProj C N₁ := by
  apply Subtype.ext; ext x
  change C.symm (N₁.toSubmodule.starProjection (C (C.symm (N₂.toSubmodule.starProjection
    (C x))))) = C.symm (N₁.toSubmodule.starProjection (C x))
  rw [C.apply_symm_apply]
  congr 1
  rw [N₁.toSubmodule.starProjection_apply, N₁.toSubmodule.starProjection_apply,
    Submodule.orthogonalProjectionOnto_starProjection_of_le h]

end SubspaceConjugation

/-! ### 2. Cross-Connection $\Gamma_C : \mathscr{F}(H') \to N^*\mathscr{F}(H)$ (Thm @ 236–238) -/

section GammaCrossConnection

variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private noncomputable def gammaObj (C : H ≃L[𝕜] H)
    (K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) : NormalDual (FinDimSubspaceCat 𝕜 H) :=
  NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff _).mpr
    (isIdempotentElem_toFiniteRankLinearOp
      (isIdempotentElem_conjStarProj C (preDualSubspace K))))

private noncomputable def gammaMor (C : H ≃L[𝕜] H)
    {K₁ K₂ : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)} (φ : K₁ ⟶ K₂) :
    gammaObj C K₁ ⟶ gammaObj C K₂ :=
  let N₁ := preDualSubspace K₁
  let N₂ := preDualSubspace K₂
  let T : N₂ ⟶ N₁ := LinearMap.adjoint (hom (preDualHomOfMap φ))
  muTransform (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N₁))
    (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N₂))
    (eqToHom (projSubspace_conjStarProj C N₂) ≫ invConjMapC C T ≫
      eqToHom (projSubspace_conjStarProj C N₁).symm)

/-- Cross-connection functor $\Gamma_C : \mathscr{F}(H') \to N^*\mathscr{F}(H)$ associated to an
invertible operator $C : H \simeq_L H$ (`sn-article.tex:221–231`). -/
noncomputable def gammaCrossConnection (C : H ≃L[𝕜] H) :
    FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H) ⥤ NormalDual (FinDimSubspaceCat 𝕜 H) where
  obj K := gammaObj C K
  map φ := gammaMor C φ
  map_id K := by
    have hid : LinearMap.adjoint (hom (preDualHomOfMap (𝟙 K))) = 𝟙 (preDualSubspace K) := by
      rw [preDualHomOfMap_id]; exact LinearMap.adjoint_id
    change muTransform _ _ (eqToHom _ ≫ invConjMapC C _ ≫ eqToHom _) = 𝟙 _
    rw [hid, invConjMapC_id, Category.id_comp, eqToHom_trans, eqToHom_refl, muTransform_id]
  map_comp {K₁ K₂ K₃} φ₁ φ₂ := by
    let adj {A B : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)} (φ : A ⟶ B) :
        preDualSubspace B ⟶ preDualSubspace A := LinearMap.adjoint (hom (preDualHomOfMap φ))
    have hcomp : adj (φ₁ ≫ φ₂) = adj φ₂ ≫ adj φ₁ := by
      change LinearMap.adjoint (hom (preDualHomOfMap (φ₁ ≫ φ₂))) = (adj φ₁).comp (adj φ₂)
      rw [preDualHomOfMap_comp]; exact LinearMap.adjoint_comp _ _
    change muTransform _ _ (eqToHom _ ≫ invConjMapC C (adj (φ₁ ≫ φ₂)) ≫ eqToHom _) =
      muTransform _ _ (eqToHom _ ≫ invConjMapC C (adj φ₁) ≫ eqToHom _) ≫
        muTransform _ _ (eqToHom _ ≫ invConjMapC C (adj φ₂) ≫ eqToHom _)
    rw [hcomp, invConjMapC_comp, muTransform_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

theorem gammaCrossConnection_obj (C : H ≃L[𝕜] H) (K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) :
    (gammaCrossConnection C).obj K = NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff
      _).mpr (isIdempotentElem_toFiniteRankLinearOp
        (isIdempotentElem_conjStarProj C (preDualSubspace K)))) := by rfl

theorem gammaCrossConnection_obj_dualSubspace (C : H ≃L[𝕜] H) (N : FinDimSubspaceCat 𝕜 H) :
    (gammaCrossConnection C).obj (dualSubspace N) =
      NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff _).mpr
        (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N))) := by
  rw [gammaCrossConnection_obj, preDualSubspace_dualSubspace]

theorem gammaCrossConnection_map (C : H ≃L[𝕜] H)
    {K₁ K₂ : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)} (φ : K₁ ⟶ K₂) :
    (gammaCrossConnection C).map φ =
      eqToHom (gammaCrossConnection_obj C K₁) ≫
        muTransform (isIdempotentElem_toFiniteRankLinearOp
            (isIdempotentElem_conjStarProj C (preDualSubspace K₁)))
          (isIdempotentElem_toFiniteRankLinearOp
            (isIdempotentElem_conjStarProj C (preDualSubspace K₂)))
          (eqToHom (projSubspace_conjStarProj C (preDualSubspace K₂)) ≫
            invConjMapC C (LinearMap.adjoint (hom (preDualHomOfMap φ))) ≫
            eqToHom (projSubspace_conjStarProj C (preDualSubspace K₁)).symm) ≫
        eqToHom (gammaCrossConnection_obj C K₂).symm := by
  apply NormalDual.hom_ext_val
  intro M x
  simp only [NormalDual.eqToHom_comp_hom_comp_eqToHom_apply_coe]
  rfl

theorem gammaCrossConnection_map_dualMapOfHom (C : H ≃L[𝕜] H)
    {N₁ N₂ : FinDimSubspaceCat 𝕜 H} (T : N₂ ⟶ N₁) :
    (gammaCrossConnection C).map (dualMapOfHom T) =
      eqToHom (gammaCrossConnection_obj_dualSubspace C N₁) ≫
        muTransform (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N₁))
          (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N₂))
          (eqToHom (projSubspace_conjStarProj C N₂) ≫ invConjMapC C T ≫
            eqToHom (projSubspace_conjStarProj C N₁).symm) ≫
        eqToHom (gammaCrossConnection_obj_dualSubspace C N₂).symm := by
  have hM₁ := preDualSubspace_dualSubspace N₁
  have hM₂ := preDualSubspace_dualSubspace N₂
  have hpre : preDualHomOfMap (dualMapOfHom T) =
      eqToHom hM₁ ≫ LinearMap.adjoint (hom T) ≫ eqToHom hM₂.symm := hom_ext fun _ ↦
    Subtype.ext <| by
      simp only [FinDimSubspaceCat.comp_apply, eqToHom_apply_coe, preDualHomOfMap_apply_coe,
        dualMapOfHom_def, dualHomOfMap_apply_coe, LinearIsometryEquiv.symm_apply_apply]
      exact congrArg (fun u : N₁.toSubmodule ↦ (LinearMap.adjoint (hom T) u : H))
        (Subtype.ext (eqToHom_apply_coe hM₁ _).symm)
  let L (M₁ M₂ : FinDimSubspaceCat 𝕜 H) (A : M₂ ⟶ M₁) :=
    muTransform (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C M₁))
      (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C M₂))
      (eqToHom (projSubspace_conjStarProj C M₂) ≫ invConjMapC C A ≫
        eqToHom (projSubspace_conjStarProj C M₁).symm)
  have hMain : ∀ {M₁ M₂} (e₁ : M₁ = N₁) (e₂ : M₂ = N₂) (B : M₁ ⟶ M₂),
      B = eqToHom e₁ ≫ LinearMap.adjoint (hom T) ≫ eqToHom e₂.symm →
      ∀ {F₁ F₂} (p₁ : F₁ = _) (p₂ : _ = F₂) (q₁ : F₁ = _) (q₂ : _ = F₂),
        eqToHom p₁ ≫ L M₁ M₂ (LinearMap.adjoint (hom B)) ≫ eqToHom p₂ =
          eqToHom q₁ ≫ L N₁ N₂ T ≫ eqToHom q₂ := by
    rintro M₁ M₂ rfl rfl B rfl F₁ F₂ p₁ p₂ q₁ q₂
    simp [L, LinearMap.adjoint_adjoint]
  rw [gammaCrossConnection_map]
  exact hMain hM₁ hM₂ _ hpre _ _ _ _

private lemma gammaCrossConnection_map_incl (C : H ≃L[𝕜] H)
    {K₁ K₂ : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)} (hK : subLE K₁ K₂) :
    subLE ((gammaCrossConnection C).obj K₁) ((gammaCrossConnection C).obj K₂) ∧
      (gammaCrossConnection C).map (incl hK) = incl (by
        rw [gammaCrossConnection_obj, gammaCrossConnection_obj, NormalDual.subLE_mkObj_iff]
        have hN : subLE (preDualSubspace K₁) (preDualSubspace K₂) :=
          (preDualSubspace_le_iff K₁ K₂).mpr hK
        have hmul : coneOfFiniteRankOp (toFiniteRankLinearOp
            (conjStarProj C (preDualSubspace K₂))) *
            coneOfFiniteRankOp (toFiniteRankLinearOp (conjStarProj C (preDualSubspace K₁))) =
            coneOfFiniteRankOp (toFiniteRankLinearOp (conjStarProj C (preDualSubspace K₁))) := by
          rw [coneOfFiniteRankOp_mul, ← toFiniteRankLinearOp_mul, conjStarProj_mul_of_le C hN]
        exact hmul ▸ greenRLE_mul_right _ _) := by
  let N₁ := preDualSubspace K₁; let N₂ := preDualSubspace K₂
  have hN : N₁.toSubmodule ≤ N₂.toSubmodule := (preDualSubspace_le_iff K₁ K₂).mpr hK
  have hle : subLE ((gammaCrossConnection C).obj K₁) ((gammaCrossConnection C).obj K₂) := by
    rw [gammaCrossConnection_obj, gammaCrossConnection_obj, NormalDual.subLE_mkObj_iff]
    have hmul : coneOfFiniteRankOp (toFiniteRankLinearOp (conjStarProj C N₂)) *
        coneOfFiniteRankOp (toFiniteRankLinearOp (conjStarProj C N₁)) =
        coneOfFiniteRankOp (toFiniteRankLinearOp (conjStarProj C N₁)) := by
      rw [coneOfFiniteRankOp_mul, ← toFiniteRankLinearOp_mul, conjStarProj_mul_of_le C hN]
    exact hmul ▸ greenRLE_mul_right _ _
  refine ⟨hle, ?_⟩
  rw [gammaCrossConnection_map]
  refine NormalDual.hom_ext_val fun M ⟨γ, hγ⟩ ↦ ?_
  have hγ' : γ ∈ (NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff _).mpr
      (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N₁)))).carrier
      M := by
    simpa [gammaCrossConnection_obj] using hγ
  obtain ⟨A, rfl⟩ := (mem_normalDual_mkObj_iff_eq_coneOfFiniteRankOp
    (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N₁))).mp hγ'
  have hAdj : LinearMap.adjoint (hom (preDualHomOfMap (incl hK))) =
      N₁.toSubmodule.orthogonalProjectionOnto.toLinearMap.comp N₂.toSubmodule.subtype := by
    rw [preDualHomOfMap_incl hK, eq_comm, LinearMap.eq_adjoint_iff]
    intro n₂ n₁
    simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
      Submodule.coe_subtype, Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply]
    rw [← ContinuousLinearMap.adjoint_inner_right N₁.toSubmodule.starProjection,
      (isSelfAdjoint_starProjection N₁.toSubmodule).adjoint_eq,
      Submodule.starProjection_eq_self_iff.mpr n₁.2, incl_apply_coe]
  rw [NormalDual.eqToHom_comp_hom_comp_eqToHom_apply_coe, muTransform_apply_coe,
    NormalDual.incl_app_apply_coe]
  congr 1; ext x
  rw [liftFinDimHom_apply, liftFinDimHom_apply, FinDimSubspaceCat.comp_apply]
  refine congrArg (fun w : (projSubspace (toFiniteRankLinearOp
      (conjStarProj C N₁))).toSubmodule ↦ (hom A w : H)) (Subtype.ext ?_)
  rw [FinDimSubspaceCat.comp_apply, FinDimSubspaceCat.comp_apply, eqToHom_apply_coe,
    invConjMapC_apply_coe]
  change C.symm (hom (LinearMap.adjoint (hom (preDualHomOfMap (incl hK)))) _ : H) =
    (conjStarProj C N₁ : H →L[𝕜] H) x
  simp only [hAdj, LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
    Submodule.coe_subtype, Submodule.coe_orthogonalProjectionOnto_apply, eqToHom_apply_coe]
  change C.symm (N₁.toSubmodule.starProjection (C ((conjStarProj C N₂ : H →L[𝕜] H) x))) =
    C.symm (N₁.toSubmodule.starProjection (C x))
  rw [conjStarProj_apply, C.apply_symm_apply, N₁.toSubmodule.starProjection_apply,
    N₁.toSubmodule.starProjection_apply, Submodule.orthogonalProjectionOnto_starProjection_of_le hN]

noncomputable instance instIsInclusionPreservingGammaCrossConnection (C : H ≃L[𝕜] H) :
    IsInclusionPreserving (gammaCrossConnection C) where
  map_incl h := ⟨(gammaCrossConnection_map_incl C h).1, (gammaCrossConnection_map_incl C h).2⟩

noncomputable instance instFullGammaCrossConnection (C : H ≃L[𝕜] H) :
    (gammaCrossConnection C).Full where
  map_surjective {K₁ K₂} μ := by
    let N₁ := preDualSubspace K₁; let N₂ := preDualSubspace K₂
    let μ' : NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff _).mpr
          (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N₁))) ⟶
        NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff _).mpr
          (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N₂))) :=
      eqToHom (gammaCrossConnection_obj C K₁).symm ≫ μ ≫
        eqToHom (gammaCrossConnection_obj C K₂)
    obtain ⟨S', hS', -⟩ := existsUnique_muTransform
      (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N₁))
      (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N₂)) μ'
    let S : invConjSubspaceC C N₂ ⟶ invConjSubspaceC C N₁ :=
      eqToHom (projSubspace_conjStarProj C N₂).symm ≫ S' ≫
        eqToHom (projSubspace_conjStarProj C N₁)
    let T : N₂ ⟶ N₁ := eqToHom (conjSubspaceC_invConjSubspaceC C N₂).symm ≫ conjMapC C S ≫
      eqToHom (conjSubspaceC_invConjSubspaceC C N₁)
    let φ : K₁ ⟶ K₂ := eqToHom (dualSubspace_preDualSubspace K₁).symm ≫
      dualHomOfMap (LinearMap.adjoint (hom T)) ≫ eqToHom (dualSubspace_preDualSubspace K₂)
    have hpre : preDualHomOfMap φ = LinearMap.adjoint (hom T) :=
      hom_ext fun _ ↦ Subtype.ext (by simp [φ, eqToHom_apply_coe])
    refine ⟨φ, ?_⟩
    rw [gammaCrossConnection_map]
    have hinv : invConjMapC C (LinearMap.adjoint (hom (preDualHomOfMap φ))) = S := by
      rw [hpre, LinearMap.adjoint_adjoint]
      exact hom_ext fun x ↦ Subtype.ext <| by
        simp [T, invConjMapC_apply_coe, conjMapC_apply_coe, eqToHom_apply_coe]
    rw [hinv, show eqToHom (projSubspace_conjStarProj C N₂) ≫ S ≫
        eqToHom (projSubspace_conjStarProj C N₁).symm = S' by simp [S, Category.assoc], ← hS']
    simp [μ', Category.assoc]

noncomputable instance instFaithfulGammaCrossConnection (C : H ≃L[𝕜] H) :
    (gammaCrossConnection C).Faithful where
  map_injective {K₁ K₂ φ₁ φ₂} hEq := by
    let N₁ := preDualSubspace K₁; let N₂ := preDualSubspace K₂
    rw [gammaCrossConnection_map, gammaCrossConnection_map] at hEq
    have hEq' := congrArg (fun f ↦
      eqToHom (gammaCrossConnection_obj C K₁).symm ≫ f ≫
        eqToHom (gammaCrossConnection_obj C K₂)) hEq
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hEq'
    have hEq'' : muTransform (isIdempotentElem_toFiniteRankLinearOp
            (isIdempotentElem_conjStarProj C N₁))
          (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N₂))
          (eqToHom (projSubspace_conjStarProj C N₂) ≫
            invConjMapC C (LinearMap.adjoint (hom (preDualHomOfMap φ₁))) ≫
            eqToHom (projSubspace_conjStarProj C N₁).symm) =
        muTransform (isIdempotentElem_toFiniteRankLinearOp
            (isIdempotentElem_conjStarProj C N₁))
          (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N₂))
          (eqToHom (projSubspace_conjStarProj C N₂) ≫
            invConjMapC C (LinearMap.adjoint (hom (preDualHomOfMap φ₂))) ≫
            eqToHom (projSubspace_conjStarProj C N₁).symm) := by
      simpa [Category.assoc] using hEq'
    have hS : invConjMapC C (LinearMap.adjoint (hom (preDualHomOfMap φ₁))) =
        invConjMapC C (LinearMap.adjoint (hom (preDualHomOfMap φ₂))) := by
      simpa [Category.assoc] using congrArg (fun f ↦
        eqToHom (projSubspace_conjStarProj C N₂).symm ≫ f ≫
          eqToHom (projSubspace_conjStarProj C N₁))
        (muTransform_injective
          (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N₁))
          (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N₂)) hEq'')
    have hAdj : LinearMap.adjoint (hom (preDualHomOfMap φ₁)) =
        LinearMap.adjoint (hom (preDualHomOfMap φ₂)) := hom_ext fun n ↦ Subtype.ext <|
      C.injective <| by
        simpa [invConjMapC_apply_coe] using congrArg
          (fun ψ : invConjSubspaceC C N₂ ⟶ invConjSubspaceC C N₁ ↦
            C (hom ψ ⟨C.symm n.1, symm_apply_mem_invConjSubspaceC C n.2⟩ : H)) hS
    have hpre : preDualHomOfMap φ₁ = preDualHomOfMap φ₂ := by
      simpa only [LinearMap.adjoint_adjoint] using congrArg LinearMap.adjoint hAdj
    exact hom_ext fun f ↦ Subtype.ext <| (toDual 𝕜 H).symm.injective <| by
      simpa only [preDualHomOfMap_apply_toDual_symm] using congrArg
        (fun ψ : preDualSubspace K₁ ⟶ preDualSubspace K₂ ↦
          (hom ψ ⟨(toDual 𝕜 H).symm f.1, toDual_symm_mem_preDualSubspace f.2⟩ : H)) hpre

private lemma gammaCrossConnection_reflect_subLE (C : H ≃L[𝕜] H)
    {K₁ K₂ : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)}
    (h : subLE ((gammaCrossConnection C).obj K₁) ((gammaCrossConnection C).obj K₂)) :
    subLE K₁ K₂ := by
  let N₁ := preDualSubspace K₁; let N₂ := preDualSubspace K₂
  rw [gammaCrossConnection_obj, gammaCrossConnection_obj, NormalDual.subLE_mkObj_iff] at h
  have hmul : coneOfFiniteRankOp (toFiniteRankLinearOp (conjStarProj C N₂)) *
      coneOfFiniteRankOp (toFiniteRankLinearOp (conjStarProj C N₁)) =
      coneOfFiniteRankOp (toFiniteRankLinearOp (conjStarProj C N₁)) :=
    ((isIdempotentElem_coneOfFiniteRankOp_iff _).mpr
      (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N₂)))
      |>.mul_eq_right_of_greenRLE h
  have hop : conjStarProj C N₁ * conjStarProj C N₂ = conjStarProj C N₁ := by
    rw [coneOfFiniteRankOp_mul, ← toFiniteRankLinearOp_mul] at hmul
    exact toFiniteRankLinearOp_injective (coneOfFiniteRankOp_injective hmul)
  have hker : N₂.toSubmoduleᗮ ≤ N₁.toSubmoduleᗮ := fun y hy ↦ by
    have hmem : C.symm y ∈ LinearMap.ker ((conjStarProj C N₂ : H →L[𝕜] H) : H →ₗ[𝕜] H) := by
      rw [ker_conjStarProj]; simpa using hy
    have hq2 : (conjStarProj C N₂ : H →L[𝕜] H) (C.symm y) = 0 := LinearMap.mem_ker.mp hmem
    have hq1 : (conjStarProj C N₁ : H →L[𝕜] H) (C.symm y) = 0 := by
      have := congrArg (fun φ : finiteRankSubalgebra 𝕜 H ↦ (φ : H →L[𝕜] H) (C.symm y)) hop
      change (conjStarProj C N₁ : H →L[𝕜] H) ((conjStarProj C N₂ : H →L[𝕜] H) (C.symm y)) = _
        at this
      rw [hq2, map_zero] at this
      exact this.symm
    have hmem1 : C.symm y ∈ LinearMap.ker ((conjStarProj C N₁ : H →L[𝕜] H) : H →ₗ[𝕜] H) :=
      LinearMap.mem_ker.mpr hq1
    rw [ker_conjStarProj] at hmem1
    simpa using hmem1
  rw [← preDualSubspace_le_iff K₁ K₂]
  exact Submodule.orthogonal_le_orthogonal_iff.mp hker

private noncomputable def liftConjStarProjCLM (C : H ≃L[𝕜] H) (N M : FinDimSubspaceCat 𝕜 H)
    (A : invConjSubspaceC C N ⟶ M) : finiteRankSubalgebra 𝕜 H :=
  let P := toFiniteRankLinearOp (conjStarProj C N)
  let A' : projSubspace P ⟶ M := eqToHom (projSubspace_conjStarProj C N) ≫ A
  let lin := liftFinDimHom P M A'
  let α : ℝ := ‖(hom A').toContinuousLinearMap‖ * ‖(conjStarProj C N : H →L[𝕜] H)‖
  ⟨lin.toLinearMap.mkContinuous α fun x ↦ by
    calc ‖(hom A' ⟨(conjStarProj C N : H →L[𝕜] H) x, ⟨x, rfl⟩⟩ : H)‖
        ≤ ‖(hom A').toContinuousLinearMap‖ * ‖(conjStarProj C N : H →L[𝕜] H) x‖ :=
          (hom A').toContinuousLinearMap.le_opNorm _
      _ ≤ ‖(hom A').toContinuousLinearMap‖ * (‖(conjStarProj C N : H →L[𝕜] H)‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((conjStarProj C N : H →L[𝕜] H).le_opNorm x) (norm_nonneg _)
      _ = α * ‖x‖ := (mul_assoc _ _ _).symm,
    mem_finiteRankSubalgebra_iff.mpr lin.hasFiniteRange⟩

omit [CompleteSpace H] in
private lemma toFiniteRankLinearOp_liftConjStarProjCLM (C : H ≃L[𝕜] H)
    (N M : FinDimSubspaceCat 𝕜 H) (A : invConjSubspaceC C N ⟶ M) :
    toFiniteRankLinearOp (liftConjStarProjCLM C N M A) =
      liftFinDimHom (toFiniteRankLinearOp (conjStarProj C N)) M
        (eqToHom (projSubspace_conjStarProj C N) ≫ A) := rfl

private lemma gammaCrossConnection_surj_principalIdeal (C : H ≃L[𝕜] H)
    (K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) (F : NormalDual (FinDimSubspaceCat 𝕜 H))
    (hF : subLE F ((gammaCrossConnection C).obj K)) :
    ∃ K' : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H),
      subLE K' K ∧ (gammaCrossConnection C).obj K' = F := by
  let N := preDualSubspace K
  have hR : GreenRLE F.gen
      (coneOfFiniteRankOp (toFiniteRankLinearOp (conjStarProj C N))) := by
    rw [← NormalDual.subLE_mkObj_iff F.isIdempotentElem_gen
      ((isIdempotentElem_coneOfFiniteRankOp_iff _).mpr
        (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N))),
      F.mkObj_gen]
    exact hF
  have hmem : F.gen ∈ (NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff _).mpr
      (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N)))).carrier
      F.gen.vertex := ⟨hR, le_rfl⟩
  obtain ⟨A, hA_eq⟩ := (mem_normalDual_mkObj_iff_eq_coneOfFiniteRankOp
    (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N))).mp hmem
  let A₀ : invConjSubspaceC C N ⟶ F.gen.vertex :=
    eqToHom (projSubspace_conjStarProj C N).symm ≫ A
  let P₀ : finiteRankSubalgebra 𝕜 H := liftConjStarProjCLM C N F.gen.vertex A₀
  have hP₀_cone : coneOfFiniteRankOp (toFiniteRankLinearOp P₀) = F.gen := by
    rw [toFiniteRankLinearOp_liftConjStarProjCLM, show eqToHom (projSubspace_conjStarProj C N) ≫
      A₀ = A by simp [A₀], ← hA_eq]
  have hP₀_idem : IsIdempotentElem P₀ := toFiniteRankLinearOp_injective <|
    coneOfFiniteRankOp_injective <| by
      rw [toFiniteRankLinearOp_mul, ← coneOfFiniteRankOp_mul, hP₀_cone,
        F.isIdempotentElem_gen.eq]
  have hP₀_mul : P₀ * conjStarProj C N = P₀ := by
    apply toFiniteRankLinearOp_injective
    rw [toFiniteRankLinearOp_mul, toFiniteRankLinearOp_liftConjStarProjCLM]
    exact liftFinDimHom_mul_of_isIdempotentElem
      (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C N)) _ _
  let kerComp : Submodule 𝕜 H :=
    LinearMap.ker (((P₀ : H →L[𝕜] H).comp C.symm.toContinuousLinearMap) : H →ₗ[𝕜] H)
  have hker_le : N.toSubmoduleᗮ ≤ kerComp := fun y hy ↦ by
    rw [LinearMap.mem_ker]
    change (P₀ : H →L[𝕜] H) (C.symm y) = 0
    have hq : (conjStarProj C N : H →L[𝕜] H) (C.symm y) = 0 :=
      LinearMap.mem_ker.mp ((ker_conjStarProj C N).symm ▸ by simpa using hy)
    have hpm := congrArg (fun φ : finiteRankSubalgebra 𝕜 H ↦ (φ : H →L[𝕜] H) (C.symm y)) hP₀_mul
    change (P₀ : H →L[𝕜] H) ((conjStarProj C N : H →L[𝕜] H) (C.symm y)) =
      (P₀ : H →L[𝕜] H) (C.symm y) at hpm
    rw [hq, map_zero] at hpm
    exact hpm.symm
  have hM_le : kerCompᗮ ≤ N.toSubmodule :=
    Submodule.orthogonal_le_orthogonal_iff.mp
      (hker_le.trans (Submodule.le_orthogonal_orthogonal kerComp))
  let M : FinDimSubspaceCat 𝕜 H :=
    ⟨kerCompᗮ, let _ := N.finiteDimensional; Submodule.finiteDimensional_of_le hM_le⟩
  have hM_orth : M.toSubmoduleᗮ = kerComp := by
    change kerCompᗮᗮ = kerComp
    rw [Submodule.orthogonal_orthogonal_eq_closure]
    exact (isClosed_singleton.preimage
      ((P₀ : H →L[𝕜] H).comp C.symm.toContinuousLinearMap).continuous
      ).submodule_topologicalClosure_eq
  have hker_eq : LinearMap.ker ((conjStarProj C M : H →L[𝕜] H) : H →ₗ[𝕜] H) =
      LinearMap.ker ((P₀ : H →L[𝕜] H) : H →ₗ[𝕜] H) := by
    rw [ker_conjStarProj, hM_orth]
    ext x
    change (P₀ : H →L[𝕜] H) (C.symm (C x)) = 0 ↔ (P₀ : H →L[𝕜] H) x = 0
    simp
  have hPQ : P₀ * conjStarProj C M = P₀ := by
    apply Subtype.ext; ext x
    have hmem_k : x - (conjStarProj C M : H →L[𝕜] H) x ∈
        LinearMap.ker ((P₀ : H →L[𝕜] H) : H →ₗ[𝕜] H) := by
      rw [← hker_eq, LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr (congrArg (fun φ : finiteRankSubalgebra 𝕜 H ↦
        (φ : H →L[𝕜] H) x) (isIdempotentElem_conjStarProj C M).eq).symm
    exact (sub_eq_zero.mp (map_sub (P₀ : H →L[𝕜] H) x _ ▸ hmem_k)).symm
  have hQP : conjStarProj C M * P₀ = conjStarProj C M := by
    apply Subtype.ext; ext x
    have hmem_k : x - (P₀ : H →L[𝕜] H) x ∈
        LinearMap.ker ((conjStarProj C M : H →L[𝕜] H) : H →ₗ[𝕜] H) := by
      rw [hker_eq, LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr (congrArg (fun φ : finiteRankSubalgebra 𝕜 H ↦
        (φ : H →L[𝕜] H) x) hP₀_idem.eq).symm
    exact (sub_eq_zero.mp (map_sub (conjStarProj C M : H →L[𝕜] H) x _ ▸ hmem_k)).symm
  refine ⟨dualSubspace M, (preDualSubspace_le_iff _ _).mp (by simpa [N] using hM_le), ?_⟩
  rw [gammaCrossConnection_obj]
  have hGreen : GreenR (coneOfFiniteRankOp (toFiniteRankLinearOp (conjStarProj C M))) F.gen := by
    rw [← hP₀_cone]; constructor
    · rw [← hQP, toFiniteRankLinearOp_mul, ← coneOfFiniteRankOp_mul]
      exact greenRLE_mul_right _ _
    · rw [← hPQ, toFiniteRankLinearOp_mul, ← coneOfFiniteRankOp_mul]
      exact greenRLE_mul_right _ _
  have hmk : NormalDual.mkObj ((isIdempotentElem_coneOfFiniteRankOp_iff _).mpr
      (isIdempotentElem_toFiniteRankLinearOp (isIdempotentElem_conjStarProj C M))) =
      NormalDual.mkObj F.isIdempotentElem_gen :=
    (NormalDual.mkObj_eq_mkObj_iff _ _).mpr hGreen
  simpa [preDualSubspace_dualSubspace, F.mkObj_gen] using hmk

private lemma gammaCrossConnection_exists_mem_mSet (C : H ≃L[𝕜] H) (N : FinDimSubspaceCat 𝕜 H) :
    ∃ K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H), N ∈ ((gammaCrossConnection C).obj K).mSet := by
  let K := dualSubspace (conjSubspaceC C N)
  refine ⟨K, ?_⟩
  rw [gammaCrossConnection_obj, NormalDual.mem_mSet_mkObj_iff]
  have hpre : preDualSubspace K = conjSubspaceC C N := preDualSubspace_dualSubspace _
  have hv : (coneOfFiniteRankOp (toFiniteRankLinearOp
      (conjStarProj C (preDualSubspace K)))).vertex = N := by
    rw [coneOfFiniteRankOp_vertex, hpre, projSubspace_conjStarProj, invConjSubspaceC_conjSubspaceC]
  have happ : (coneOfFiniteRankOp (toFiniteRankLinearOp
      (conjStarProj C (preDualSubspace K)))).app N = eqToHom hv.symm :=
    hom_ext fun x ↦ Subtype.ext <| by
      rw [coneOfFiniteRankOp_app_apply_coe, eqToHom_apply_coe, toFiniteRankLinearOp_toLinearMap]
      change (conjStarProj C (preDualSubspace K) : H →L[𝕜] H) x.1 = x.1
      rw [hpre, conjStarProj_apply, (conjSubspaceC C N).toSubmodule.starProjection_eq_self_iff.mpr
        (apply_mem_conjSubspaceC C x.2), C.symm_apply_apply]
  rw [happ]; infer_instance

/-- **Theorem (`sn-article.tex:236–238`)**: for every invertible bounded operator `C` on `H`,
$(\mathscr{F}(H'), \mathscr{F}(H); \Gamma_C)$ is a Nambooripad cross-connection. -/
theorem isCrossConnection_gammaCrossConnection (C : H ≃L[𝕜] H) :
    Semigroup.IsCrossConnection (gammaCrossConnection C) where
  isLocalIso := Semigroup.IsLocalIso.of_reflect_subLE
    (instIsInclusionPreservingGammaCrossConnection C)
    (instFullGammaCrossConnection C)
    (instFaithfulGammaCrossConnection C)
    (fun K F hF ↦ gammaCrossConnection_surj_principalIdeal C K F hF)
    (fun h ↦ gammaCrossConnection_reflect_subLE C h)
  exists_mem_mSet := gammaCrossConnection_exists_mem_mSet C

end GammaCrossConnection

/-! ### 3. Dual Cross-Connection $\Delta_C : \mathscr{F}(H) \to N^*\mathscr{F}(H')$
(Theorem at lines 291–293) -/

section DeltaCrossConnection

variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private noncomputable def deltaObj (C : H ≃L[𝕜] H) (M : FinDimSubspaceCat 𝕜 H) :
    NormalDual (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) :=
  NormalDual.mkObj ((isIdempotentElem_dualConeOfOp_iff
    (starProjSubalgebra (conjSubspaceC C M))).mpr (isIdempotentElem_starProjSubalgebra _))

/-- Dual cross-connection functor $\Delta_C : \mathscr{F}(H) \to N^*\mathscr{F}(H')$ associated
to an invertible operator $C : H \simeq_L H$ (`sn-article.tex:276–285`). -/
noncomputable def deltaCrossConnection (C : H ≃L[𝕜] H) :
    FinDimSubspaceCat 𝕜 H ⥤ NormalDual (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) where
  obj M := deltaObj C M
  map S := phiTransform (conjMapC C S)
  map_id M := by
    change phiTransform (conjMapC C (𝟙 M)) = 𝟙 _
    rw [conjMapC_id, phiTransform_id]
  map_comp S₁ S₂ := by
    change phiTransform (conjMapC C (S₁ ≫ S₂)) = phiTransform (conjMapC C S₁) ≫
      phiTransform (conjMapC C S₂)
    rw [conjMapC_comp, phiTransform_comp]

theorem deltaCrossConnection_obj (C : H ≃L[𝕜] H) (M : FinDimSubspaceCat 𝕜 H) :
    (deltaCrossConnection C).obj M = NormalDual.mkObj ((isIdempotentElem_dualConeOfOp_iff
      (starProjSubalgebra (conjSubspaceC C M))).mpr (isIdempotentElem_starProjSubalgebra _)) := by
  rfl

theorem deltaCrossConnection_map (C : H ≃L[𝕜] H) {M₁ M₂ : FinDimSubspaceCat 𝕜 H} (S : M₁ ⟶ M₂) :
    (deltaCrossConnection C).map S =
      eqToHom (deltaCrossConnection_obj C M₁) ≫ phiTransform (conjMapC C S) ≫
        eqToHom (deltaCrossConnection_obj C M₂).symm := by
  apply NormalDual.hom_ext_val
  intro K' x
  simp only [NormalDual.eqToHom_comp_hom_comp_eqToHom_apply_coe]
  rfl

private lemma deltaCrossConnection_map_incl (C : H ≃L[𝕜] H)
    {M₁ M₂ : FinDimSubspaceCat 𝕜 H} (h : subLE M₁ M₂) :
    subLE ((deltaCrossConnection C).obj M₁) ((deltaCrossConnection C).obj M₂) ∧
      (deltaCrossConnection C).map (incl h) = incl (by
        rw [deltaCrossConnection_obj, deltaCrossConnection_obj, NormalDual.subLE_mkObj_iff]
        have hC := (conjSubspaceC_le_iff C M₁ M₂).mpr h
        have hmul : dualConeOfOp (starProjSubalgebra (conjSubspaceC C M₂)) *
            dualConeOfOp (starProjSubalgebra (conjSubspaceC C M₁)) =
            dualConeOfOp (starProjSubalgebra (conjSubspaceC C M₁)) := by
          rw [dualConeOfOp_mul]
          congr 1; apply Subtype.ext; ext x
          change (conjSubspaceC C M₂).toSubmodule.starProjection
            ((conjSubspaceC C M₁).toSubmodule.starProjection x) =
            (conjSubspaceC C M₁).toSubmodule.starProjection x
          exact (conjSubspaceC C M₂).toSubmodule.starProjection_eq_self_iff.mpr
            (hC ((conjSubspaceC C M₁).toSubmodule.starProjection_apply_mem x))
        exact hmul ▸ greenRLE_mul_right _ _) := by
  have hC := (conjSubspaceC_le_iff C M₁ M₂).mpr h
  have hle : subLE ((deltaCrossConnection C).obj M₁) ((deltaCrossConnection C).obj M₂) := by
    rw [deltaCrossConnection_obj, deltaCrossConnection_obj, NormalDual.subLE_mkObj_iff]
    have hmul : dualConeOfOp (starProjSubalgebra (conjSubspaceC C M₂)) *
        dualConeOfOp (starProjSubalgebra (conjSubspaceC C M₁)) =
        dualConeOfOp (starProjSubalgebra (conjSubspaceC C M₁)) := by
      rw [dualConeOfOp_mul]
      congr 1; apply Subtype.ext; ext x
      change (conjSubspaceC C M₂).toSubmodule.starProjection
        ((conjSubspaceC C M₁).toSubmodule.starProjection x) =
        (conjSubspaceC C M₁).toSubmodule.starProjection x
      exact (conjSubspaceC C M₂).toSubmodule.starProjection_eq_self_iff.mpr
        (hC ((conjSubspaceC C M₁).toSubmodule.starProjection_apply_mem x))
    exact hmul ▸ greenRLE_mul_right _ _
  refine ⟨hle, ?_⟩
  rw [deltaCrossConnection_map, conjMapC_incl, phiTransform_incl]
  exact NormalDual.hom_ext_val fun K' x ↦ by
    simp only [NormalDual.eqToHom_comp_hom_comp_eqToHom_apply_coe, NormalDual.incl_app_apply_coe]

noncomputable instance instIsInclusionPreservingDeltaCrossConnection (C : H ≃L[𝕜] H) :
    IsInclusionPreserving (deltaCrossConnection C) where
  map_incl h := ⟨(deltaCrossConnection_map_incl C h).1, (deltaCrossConnection_map_incl C h).2⟩

noncomputable instance instFullDeltaCrossConnection (C : H ≃L[𝕜] H) :
    (deltaCrossConnection C).Full where
  map_surjective {M₁ M₂} φ := by
    let φ' : NormalDual.mkObj ((isIdempotentElem_dualConeOfOp_iff
          (starProjSubalgebra (conjSubspaceC C M₁))).mpr (isIdempotentElem_starProjSubalgebra _)) ⟶
        NormalDual.mkObj ((isIdempotentElem_dualConeOfOp_iff
          (starProjSubalgebra (conjSubspaceC C M₂))).mpr (isIdempotentElem_starProjSubalgebra _)) :=
      eqToHom (deltaCrossConnection_obj C M₁).symm ≫ φ ≫
        eqToHom (deltaCrossConnection_obj C M₂)
    obtain ⟨T, hT, -⟩ := existsUnique_phiTransform φ'
    let S : M₁ ⟶ M₂ := eqToHom (invConjSubspaceC_conjSubspaceC C M₁).symm ≫ invConjMapC C T ≫
      eqToHom (invConjSubspaceC_conjSubspaceC C M₂)
    refine ⟨S, ?_⟩
    rw [deltaCrossConnection_map, show conjMapC C S = T from hom_ext fun x ↦ Subtype.ext <| by
      simp [S, conjMapC_apply_coe, invConjMapC_apply_coe, eqToHom_apply_coe], ← hT]
    simp [φ', Category.assoc]

noncomputable instance instFaithfulDeltaCrossConnection (C : H ≃L[𝕜] H) :
    (deltaCrossConnection C).Faithful where
  map_injective {_ _ _ _} hEq := by
    rw [deltaCrossConnection_map, deltaCrossConnection_map] at hEq
    have hEq' := congrArg (fun f ↦
      eqToHom (deltaCrossConnection_obj C _).symm ≫ f ≫
        eqToHom (deltaCrossConnection_obj C _)) hEq
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      eqToHom_trans, Category.comp_id] at hEq'
    exact conjMapC_injective C (phiTransform_injective hEq')

private lemma deltaCrossConnection_reflect_subLE (C : H ≃L[𝕜] H)
    {M₁ M₂ : FinDimSubspaceCat 𝕜 H}
    (h : subLE ((deltaCrossConnection C).obj M₁) ((deltaCrossConnection C).obj M₂)) :
    subLE M₁ M₂ := by
  rw [deltaCrossConnection_obj, deltaCrossConnection_obj, NormalDual.subLE_mkObj_iff] at h
  have hmul : dualConeOfOp (starProjSubalgebra (conjSubspaceC C M₂)) *
      dualConeOfOp (starProjSubalgebra (conjSubspaceC C M₁)) =
      dualConeOfOp (starProjSubalgebra (conjSubspaceC C M₁)) :=
    ((isIdempotentElem_dualConeOfOp_iff _).mpr
      (isIdempotentElem_starProjSubalgebra _)).mul_eq_right_of_greenRLE h
  rw [dualConeOfOp_mul] at hmul
  have hop := dualConeOfOp_injective hmul
  rw [← conjSubspaceC_le_iff C]
  intro y hy
  have h21 := congrArg (fun φ : finiteRankSubalgebra 𝕜 H ↦ (φ : H →L[𝕜] H) y) hop
  change (conjSubspaceC C M₂).toSubmodule.starProjection
    ((conjSubspaceC C M₁).toSubmodule.starProjection y) =
    (conjSubspaceC C M₁).toSubmodule.starProjection y at h21
  rw [(conjSubspaceC C M₁).toSubmodule.starProjection_eq_self_iff.mpr hy] at h21
  rw [← h21]
  exact (conjSubspaceC C M₂).toSubmodule.starProjection_apply_mem _

private lemma deltaCrossConnection_surj_principalIdeal (C : H ≃L[𝕜] H)
    (M : FinDimSubspaceCat 𝕜 H) (G : NormalDual (FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)))
    (hG : subLE G ((deltaCrossConnection C).obj M)) :
    ∃ M' : FinDimSubspaceCat 𝕜 H, subLE M' M ∧ (deltaCrossConnection C).obj M' = G := by
  have hR : GreenRLE G.gen (dualConeOfOp (starProjSubalgebra (conjSubspaceC C M))) := by
    rw [← NormalDual.subLE_mkObj_iff G.isIdempotentElem_gen
      ((isIdempotentElem_dualConeOfOp_iff _).mpr (isIdempotentElem_starProjSubalgebra _)),
      G.mkObj_gen]
    exact hG
  have hbdd : IsDualBoundedCone G.gen := by
    obtain ⟨f, _, hτ⟩ := cone_greenRLE_iff.mp hR
    let fCLM := (hom f).toContinuousLinearMap
    rw [hτ, isDualBoundedCone_iff]
    refine ⟨‖fCLM‖, fun K' ↦ opNorm_le_bound _ (norm_nonneg _) fun g ↦ ?_⟩
    change ‖(hom ((dualConeOfOp (starProjSubalgebra (conjSubspaceC C M))).app K' ≫ f) g :
      StrongDual 𝕜 H)‖ ≤ _
    rw [FinDimSubspaceCat.comp_apply]
    refine (fCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    change ‖(hom ((dualConeOfOp (starProjSubalgebra (conjSubspaceC C M))).app K') g :
      StrongDual 𝕜 H)‖ ≤ ‖g.1‖
    rw [dualConeOfOp_app_apply_coe, (toDual 𝕜 H).norm_map, coe_starProjSubalgebra,
      (isSelfAdjoint_starProjection _).adjoint_eq]
    exact ((conjSubspaceC C M).toSubmodule.norm_starProjection_apply_le _).trans
      ((toDual 𝕜 H).symm.norm_map g.1).le
  obtain ⟨P, hP_cone⟩ := isDualBoundedCone_iff_exists_finiteRankSubalgebra.mp hbdd
  have hP_idem : IsIdempotentElem P := (isIdempotentElem_dualConeOfOp_iff P).mp
    (hP_cone ▸ G.isIdempotentElem_gen)
  have hmul : starProjSubalgebra (conjSubspaceC C M) * P = P := dualConeOfOp_injective <| by
    rw [← dualConeOfOp_mul, ← hP_cone]
    exact ((isIdempotentElem_dualConeOfOp_iff _).mpr (isIdempotentElem_starProjSubalgebra _))
      |>.mul_eq_right_of_greenRLE (hP_cone ▸ hR)
  let M₁ := projSubspace (toFiniteRankLinearOp P)
  have hM₁_le : subLE M₁ (conjSubspaceC C M) := by
    rintro _ ⟨x, rfl⟩
    change (P : H →L[𝕜] H) x ∈ (conjSubspaceC C M).toSubmodule
    rw [← congrArg (fun φ : finiteRankSubalgebra 𝕜 H ↦ (φ : H →L[𝕜] H) x) hmul]
    exact (conjSubspaceC C M).toSubmodule.starProjection_apply_mem _
  refine ⟨invConjSubspaceC C M₁, (conjSubspaceC_le_iff C (invConjSubspaceC C M₁) M).mp
    ((conjSubspaceC_invConjSubspaceC C M₁).symm ▸ hM₁_le), ?_⟩
  rw [deltaCrossConnection_obj, conjSubspaceC_invConjSubspaceC]
  have hG_eq : G = NormalDual.mkObj ((isIdempotentElem_dualConeOfOp_iff P).mpr hP_idem) := by
    rw [← G.mkObj_gen]
    exact (NormalDual.mkObj_eq_mkObj_iff _ _).mpr ⟨hP_cone ▸ GreenRLE.refl _,
      hP_cone ▸ GreenRLE.refl _⟩
  rw [hG_eq]
  exact (mkObj_dualConeOfOp_eq_starProj hP_idem).symm

private lemma deltaCrossConnection_exists_mem_mSet (C : H ≃L[𝕜] H)
    (K : FinDimSubspaceCat 𝕜 (StrongDual 𝕜 H)) :
    ∃ M : FinDimSubspaceCat 𝕜 H, K ∈ ((deltaCrossConnection C).obj M).mSet := by
  let N := preDualSubspace K
  let M := invConjSubspaceC C N
  refine ⟨M, ?_⟩
  rw [deltaCrossConnection_obj, NormalDual.mem_mSet_mkObj_iff, conjSubspaceC_invConjSubspaceC]
  have hv : (dualConeOfOp (starProjSubalgebra N)).vertex = K := by
    rw [dualConeOfOp_vertex, adjointFinRankOp_starProjSubalgebra,
      show toFiniteRankLinearOp (starProjSubalgebra N) = starProjLinearOp N from rfl,
      projSubspace_starProjLinearOp, dualSubspace_preDualSubspace]
  have happ : (dualConeOfOp (starProjSubalgebra N)).app K = eqToHom hv.symm :=
    hom_ext fun f ↦ Subtype.ext <| by
      rw [dualConeOfOp_app_apply_coe, eqToHom_apply_coe, coe_starProjSubalgebra,
        (isSelfAdjoint_starProjection N.toSubmodule).adjoint_eq,
        N.toSubmodule.starProjection_eq_self_iff.mpr (toDual_symm_mem_preDualSubspace f.2),
        (toDual 𝕜 H).apply_symm_apply]
  rw [happ]; infer_instance

/-- **Theorem (`sn-article.tex:291–293`)**: for every invertible bounded operator `C` on `H`,
$(\mathscr{F}(H), \mathscr{F}(H'); \Delta_C)$ is a Nambooripad cross-connection. -/
theorem isCrossConnection_deltaCrossConnection (C : H ≃L[𝕜] H) :
    Semigroup.IsCrossConnection (deltaCrossConnection C) where
  isLocalIso := Semigroup.IsLocalIso.of_reflect_subLE
    (instIsInclusionPreservingDeltaCrossConnection C)
    (instFullDeltaCrossConnection C)
    (instFaithfulDeltaCrossConnection C)
    (fun M G hG ↦ deltaCrossConnection_surj_principalIdeal C M G hG)
    (fun h ↦ deltaCrossConnection_reflect_subLE C h)
  exists_mem_mSet := deltaCrossConnection_exists_mem_mSet C

end DeltaCrossConnection

end Papers.arxiv_2606_17796
