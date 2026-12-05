module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hridoyananda Saikia, "Choquet-Type
   Relations and a State Space Level Amendment of Arveson's Hyperrigidity Conjecture",
   arXiv:2608.17868, https://arxiv.org/abs/2608.17868. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.CompletelyPositive
public import PaperLib.Analysis.OperatorSpace.OperatorSystem
public import PaperLib.Analysis.VonNeumannAlgebra.ProjectionGeneration
public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2608_17868.DilationOrder
public import TauCeti.Analysis.CStarAlgebra.State.Space

import PaperLib.Analysis.CStarAlgebra.PureState
import PaperLib.Analysis.CStarAlgebra.Stinespring
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Strong Dilation Relation and Unique Tight Extension Property

This module formalizes the strong dilation relation associated with an operator subsystem and its
relationship to the unique tight extension property (UTEP) from Hridoyananda Saikia,
"Choquet-Type Relations and a State Space Level Amendment of Arveson's Hyperrigidity Conjecture"
(`arXiv:2608.17868`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_17868.StrongDilationLe`,
  `Papers.arxiv_2608_17868.strongDilationLe_def`,
  `Papers.arxiv_2608_17868.strongDilationLe_refl`,
  `Papers.arxiv_2608_17868.strongDilationLe_imp_dilationLe`,
  `Papers.arxiv_2608_17868.strongDilationLe_antisymm`: the strong dilation relation
  $\preceq_{\mathrm{S}}$ on `TauCeti.stateSpace A`, reflexivity, domination of `DilationLe`,
  and antisymmetry when `S.cstarClosure = ⊤`.
- `Papers.arxiv_2608_17868.hasUTEP_directSumRep_iff`: direct-sum preservation of the unique tight
  extension property `HasUTEP`.
- `Papers.arxiv_2608_17868.isMaximal_strongDilationLe_iff_hasUTEP`: characterization of
  $\preceq_{\mathrm{S}}$-maximal states via UTEP of their GNS representations.
- `Papers.arxiv_2608_17868.pure_state_maximality_tfae`,
  `Papers.arxiv_2608_17868.isMaximal_dilationLe_iff_isMaximal_strongDilationLe_of_pure`,
  `Papers.arxiv_2608_17868.isMaximal_strongDilationLe_iff_isBoundaryRep_of_pure`: equivalence of
  $\preceq_{\mathrm{D}}$-maximality, $\preceq_{\mathrm{S}}$-maximality, and boundary
  representations for pure states.
- `Papers.arxiv_2608_17868.exists_toeplitzFinTwo_strongDilation_witness`: concrete non-vacuity
  witness on the $2 \times 2$ Toeplitz operator subsystem inside $M_2(\mathbb{C})$.

## Source correspondence

- `main.tex`:
  - Strong dilation relation: `StrongDilationLe`, `strongDilationLe_def`, `strongDilationLe_refl`,
    `strongDilationLe_imp_dilationLe`, `strongDilationLe_antisymm`.
  - Direct sum preservation of UTEP: `hasUTEP_directSumRep_iff`.
  - Characterization of strong-dilation maximality via UTEP:
    `isMaximal_strongDilationLe_iff_hasUTEP`.
  - Pure-state maximality equivalence: `pure_state_maximality_tfae`,
    `isMaximal_dilationLe_iff_isMaximal_strongDilationLe_of_pure`,
    `isMaximal_strongDilationLe_iff_isBoundaryRep_of_pure`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder InnerProductSpace

namespace Papers.arxiv_2608_17868

section PrivateHelpers

private lemma clm_mul_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T₁ T₂ : E →L[ℂ] E) (x : E) : (T₁ * T₂) x = T₁ (T₂ x) := rfl

private noncomputable def cpAdd {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B]
    (Φ₁ Φ₂ : A →CP B) : A →CP B where
  toLinearMap := Φ₁.toLinearMap + Φ₂.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have h : M.map (Φ₁.toLinearMap + Φ₂.toLinearMap) = M.map Φ₁ + M.map Φ₂ := by
      ext i j; rfl
    rw [h]
    exact add_nonneg (Φ₁.map_cstarMatrix_nonneg' k M hM) (Φ₂.map_cstarMatrix_nonneg' k M hM)

@[simp]
private lemma cpAdd_apply {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B]
    (Φ₁ Φ₂ : A →CP B) (a : A) : cpAdd Φ₁ Φ₂ a = Φ₁ a + Φ₂ a := rfl

private noncomputable def compressCP {A H K : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Φ : A →CP (K →L[ℂ] K)) (V : H →L[ℂ] K) : A →CP (H →L[ℂ] H) :=
  CStarAlgebra.compressionCP Φ.stinespringRep.toNonUnitalStarAlgHom (Φ.stinespringOp.comp V)

@[simp]
private lemma compressCP_apply {A H K : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Φ : A →CP (K →L[ℂ] K)) (V : H →L[ℂ] K) (a : A) :
    compressCP Φ V a = V.adjoint.comp ((Φ a).comp V) := by
  rw [compressCP, CStarAlgebra.compressionCP_apply, ContinuousLinearMap.adjoint_comp]
  change V.adjoint.comp ((Φ.stinespringOp.adjoint.comp ((Φ.stinespringRep a).comp
    Φ.stinespringOp)).comp V) = V.adjoint.comp ((Φ a).comp V)
  rw [Φ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp a]

private lemma compressionCP_one {A H : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (a : A) :
    CStarAlgebra.compressionCP π 1 a = π a := by
  ext x
  rw [CStarAlgebra.compressionCP_apply_apply, ContinuousLinearMap.adjoint_one]
  rfl

private lemma mem_vonNeumannAlgebra_iff_mem_adjoin
    {A K : Type*} [CStarAlgebra A]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    T ∈ ρ.toNonUnitalStarAlgHom.vonNeumannAlgebra ↔
      T ∈ VonNeumannAlgebra.adjoin (Set.range ρ) := by
  rw [NonUnitalStarAlgHom.vonNeumannAlgebra_def]
  rfl

end PrivateHelpers

/-! ### Strong Dilation Relation -/

section StrongDilationDefs

/-- The **strong dilation relation** `φ ≤_S ψ` on `TauCeti.stateSpace A` relative to an operator
subsystem `S : OperatorSubsystem A`: there exists a UCP map
`Φ : A →CP (gnsSpace φ.1 φ.2 →L[ℂ] gnsSpace φ.1 φ.2)` taking values in the von Neumann algebra
generated by `gnsRep φ.1 φ.2`, extending `gnsRep φ.1 φ.2` on `S`, and recovering `ψ` as the vector
state at `gnsVec φ.1 φ.2`. -/
def StrongDilationLe {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : OperatorSubsystem A) (φ ψ : TauCeti.stateSpace A) : Prop :=
  ∃ Φ : A →CP (gnsSpace φ.1 φ.2 →L[ℂ] gnsSpace φ.1 φ.2),
    Φ 1 = 1 ∧
      (∀ a : A, Φ a ∈ (gnsRep φ.1 φ.2).toNonUnitalStarAlgHom.vonNeumannAlgebra) ∧
      (∀ s ∈ S, Φ s = gnsRep φ.1 φ.2 s) ∧
      ∀ a : A, ⟪gnsVec φ.1 φ.2, Φ a (gnsVec φ.1 φ.2)⟫_ℂ = ψ.1 a

/-- Definitional unfolding of `StrongDilationLe`. -/
theorem strongDilationLe_def {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : OperatorSubsystem A) (φ ψ : TauCeti.stateSpace A) :
    StrongDilationLe S φ ψ =
      (∃ Φ : A →CP (gnsSpace φ.1 φ.2 →L[ℂ] gnsSpace φ.1 φ.2),
        Φ 1 = 1 ∧
          (∀ a : A, Φ a ∈ (gnsRep φ.1 φ.2).toNonUnitalStarAlgHom.vonNeumannAlgebra) ∧
          (∀ s ∈ S, Φ s = gnsRep φ.1 φ.2 s) ∧
          ∀ a : A, ⟪gnsVec φ.1 φ.2, Φ a (gnsVec φ.1 φ.2)⟫_ℂ = ψ.1 a) := rfl

/-- **Reflexivity of the strong dilation relation**: `φ ≤_S φ` for every state
`φ ∈ TauCeti.stateSpace A`. -/
theorem strongDilationLe_refl {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : OperatorSubsystem A) (φ : TauCeti.stateSpace A) :
    StrongDilationLe S φ φ := by
  refine ⟨CStarAlgebra.compressionCP (gnsRep φ.1 φ.2).toNonUnitalStarAlgHom 1, ?_, ?_, ?_, ?_⟩
  · rw [compressionCP_one]
    exact map_one (gnsRep φ.1 φ.2)
  · intro a
    rw [compressionCP_one]
    exact (gnsRep φ.1 φ.2).toNonUnitalStarAlgHom.apply_mem_vonNeumannAlgebra a
  · intro s _
    rw [compressionCP_one]
    rfl
  · intro a
    rw [compressionCP_one]
    exact inner_gnsVec_gnsRep φ.1 φ.2 a

/-- **Strong dilation implies ordinary dilation**: `φ ≤_S ψ → φ ≤_D ψ`. -/
theorem strongDilationLe_imp_dilationLe
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : OperatorSubsystem A} {φ ψ : TauCeti.stateSpace A}
    (h : StrongDilationLe S φ ψ) :
    DilationLe S φ ψ := by
  obtain ⟨Φ, hΦ1, -, hΦS, hΦvec⟩ := h
  exact ⟨Φ, hΦ1, hΦS, hΦvec⟩

/-- **Antisymmetry of the strong dilation relation**: when `S.cstarClosure = ⊤`, `φ ≤_S ψ` and
`ψ ≤_S φ` imply `φ = ψ`. -/
theorem strongDilationLe_antisymm
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : OperatorSubsystem A} (hS : S.cstarClosure = ⊤) {φ ψ : TauCeti.stateSpace A}
    (hφψ : StrongDilationLe S φ ψ) (hψφ : StrongDilationLe S ψ φ) :
    φ = ψ :=
  dilationLe_antisymm hS (strongDilationLe_imp_dilationLe hφψ)
    (strongDilationLe_imp_dilationLe hψφ)

end StrongDilationDefs

/-! ### Direct Sum Preservation of UTEP -/

section DirectSumUTEP

/-- **Direct-sum preservation of the unique tight extension property**: the Hilbert direct sum
`VonNeumannAlgebra.directSumRep π` has UTEP with respect to `S` if and only if each summand
representation `π i` has UTEP with respect to `S`. -/
theorem hasUTEP_directSumRep_iff
    {A ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)]
    (S : OperatorSubsystem A) (π : ∀ i, A →⋆ₐ[ℂ] (H i →L[ℂ] H i)) :
    HasUTEP S (VonNeumannAlgebra.directSumRep π) ↔ ∀ i, HasUTEP S (π i) := by
  refine ⟨fun hUTEP i Φ_i hΦi1 hΦi_mem hΦiS ↦ ?_, fun hUTEP_i Φ hΦ1 hΦ_mem hΦS a ↦ ?_⟩
  · let Mi := VonNeumannAlgebra.adjoin (Set.range (π i))
    let M := VonNeumannAlgebra.adjoin (Set.range (VonNeumannAlgebra.directSumRep π))
    let V_i := VonNeumannAlgebra.summandIsometry H i
    have hΦi_adjoin : ∀ a : A, Φ_i a ∈ Mi := fun a ↦
      (mem_vonNeumannAlgebra_iff_mem_adjoin (π i) (Φ_i a)).mp (hΦi_mem a)
    obtain ⟨hZ_mem, Ψ, hΨ_mem, hΨ1, hΨ_rep, hΨ_comp⟩ :=
      VonNeumannAlgebra.exists_directSumCentralLift π i
    set Z : lp H 2 →L[ℂ] lp H 2 := Ψ 1
    rw [← hΨ1] at hZ_mem hΨ_rep
    have hZZ : Z * Z = Z := by
      calc Z * Z = Ψ 1 * Ψ 1 := rfl
        _ = Ψ (1 * 1) := (map_mul Ψ 1 1).symm
        _ = Ψ 1 := by rw [mul_one]
    have hZstar : star Z = Z := by
      calc star Z = star (Ψ 1) := rfl
        _ = Ψ (star 1) := (map_star Ψ 1).symm
        _ = Ψ 1 := by rw [star_one]
    have h1Z_sq : (1 - Z) * (1 - Z) = 1 - Z := by
      rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, hZZ]
      abel
    have h1Z_star : star (1 - Z) = 1 - Z := by
      rw [star_sub, star_one, hZstar]
    have h1Z_adj : (1 - Z).adjoint = 1 - Z :=
      (ContinuousLinearMap.star_eq_adjoint (1 - Z)) ▸ h1Z_star
    have hΨ_Z : ∀ X : Mi.toStarSubalgebra, Ψ X * Z = Ψ X := fun X ↦ by
      calc Ψ X * Z = Ψ X * Ψ 1 := rfl
        _ = Ψ (X * 1) := (map_mul Ψ X 1).symm
        _ = Ψ X := by rw [mul_one]
    have hZ_right : ∀ b : A,
        Z * VonNeumannAlgebra.directSumRep π b =
          Z * VonNeumannAlgebra.directSumRep π b * Z := fun b ↦ by
      have hb := hΨ_rep b
      change Ψ ⟨π i b, VonNeumannAlgebra.subset_adjoin (Set.range (π i)) ⟨b, rfl⟩⟩ =
        Z * VonNeumannAlgebra.directSumRep π b at hb
      calc Z * VonNeumannAlgebra.directSumRep π b
        _ = Ψ ⟨π i b, VonNeumannAlgebra.subset_adjoin (Set.range (π i)) ⟨b, rfl⟩⟩ := hb.symm
        _ = Ψ ⟨π i b, VonNeumannAlgebra.subset_adjoin (Set.range (π i)) ⟨b, rfl⟩⟩ * Z :=
            (hΨ_Z _).symm
        _ = Z * VonNeumannAlgebra.directSumRep π b * Z := by rw [hb]
    have hZ_comm : ∀ a : A,
        Z * VonNeumannAlgebra.directSumRep π a =
          VonNeumannAlgebra.directSumRep π a * Z := fun a ↦ by
      have hstar := congrArg star (hZ_right (star a))
      simp_rw [star_mul, hZstar, ← map_star, star_star] at hstar
      rw [← mul_assoc, ← hZ_right a] at hstar
      exact hstar.symm
    let _ : PartialOrder Mi.toStarSubalgebra := CStarAlgebra.spectralOrder _
    have _ : StarOrderedRing Mi.toStarSubalgebra := CStarAlgebra.spectralOrderedRing _
    let Φ₁ : A →CP (lp H 2 →L[ℂ] lp H 2) :=
      { toFun := fun a ↦ Ψ ⟨Φ_i a, hΦi_adjoin a⟩
        map_add' := fun a b ↦ by
          have h : (⟨Φ_i (a + b), hΦi_adjoin (a + b)⟩ : Mi.toStarSubalgebra) =
              ⟨Φ_i a, hΦi_adjoin a⟩ + ⟨Φ_i b, hΦi_adjoin b⟩ := Subtype.ext (map_add Φ_i a b)
          rw [h, map_add]
        map_smul' := fun c a ↦ by
          have h : (⟨Φ_i (c • a), hΦi_adjoin (c • a)⟩ : Mi.toStarSubalgebra) =
              c • ⟨Φ_i a, hΦi_adjoin a⟩ := Subtype.ext (map_smul Φ_i c a)
          rw [h, map_smul, RingHom.id_apply]
        map_cstarMatrix_nonneg' := fun k X hX ↦ by
          let ιMi : Mi.toStarSubalgebra →⋆ₙₐ[ℂ] (H i →L[ℂ] H i) :=
            Mi.toStarSubalgebra.subtype.toNonUnitalStarAlgHom
          have hinj : Function.Injective (CStarMatrix.mapₙₐ (n := Fin k) ιMi) := fun A₁ A₂ h ↦
            CStarMatrix.ext fun r s ↦ Subtype.ext (CStarMatrix.ext_iff.mpr h r s)
          let XMi : CStarMatrix (Fin k) (Fin k) Mi.toStarSubalgebra :=
            CStarMatrix.ofMatrix (Matrix.of fun r s ↦ ⟨Φ_i (X r s), hΦi_adjoin (X r s)⟩)
          have hXMi_eq : CStarMatrix.mapₙₐ ιMi XMi = X.map Φ_i := CStarMatrix.ext fun r s ↦ rfl
          have h0 : (CStarMatrix.mapₙₐ (n := Fin k) ιMi) 0 = 0 := map_zero _
          have hXMi : 0 ≤ XMi := by
            refine (NonUnitalStarAlgHom.map_le_map_iff (CStarMatrix.mapₙₐ ιMi) hinj).mp ?_
            rw [h0, hXMi_eq]
            exact Φ_i.map_cstarMatrix_nonneg X hX
          have hmap : X.map (fun a ↦ Ψ ⟨Φ_i a, hΦi_adjoin a⟩) = CStarMatrix.mapₙₐ Ψ XMi :=
            CStarMatrix.ext fun r s ↦ rfl
          change 0 ≤ X.map (fun a ↦ Ψ ⟨Φ_i a, hΦi_adjoin a⟩)
          rw [hmap]
          exact map_nonneg (CStarMatrix.mapₙₐ Ψ) hXMi }
    let Φ₂ : A →CP (lp H 2 →L[ℂ] lp H 2) :=
      CStarAlgebra.compressionCP
        (VonNeumannAlgebra.directSumRep π).toNonUnitalStarAlgHom (1 - Z)
    let Φ : A →CP (lp H 2 →L[ℂ] lp H 2) := cpAdd Φ₁ Φ₂
    have hΦ₁_apply : ∀ a : A, Φ₁ a = Ψ ⟨Φ_i a, hΦi_adjoin a⟩ := fun _ ↦ rfl
    have hΦ₂_apply : ∀ a : A,
        Φ₂ a = (1 - Z) * VonNeumannAlgebra.directSumRep π a * (1 - Z) := fun a ↦ by
      rw [CStarAlgebra.compressionCP_apply, h1Z_adj]
      rfl
    have hΦ1 : Φ 1 = 1 := by
      rw [cpAdd_apply, hΦ₁_apply 1, hΦ₂_apply 1]
      have h1_sub : (⟨Φ_i 1, hΦi_adjoin 1⟩ : Mi.toStarSubalgebra) = 1 := Subtype.ext hΦi1
      rw [h1_sub]
      change Z + (1 - Z) * VonNeumannAlgebra.directSumRep π 1 * (1 - Z) = 1
      rw [map_one (VonNeumannAlgebra.directSumRep π), mul_one, h1Z_sq, add_comm]
      exact sub_add_cancel 1 Z
    have hΦ_mem : ∀ a : A,
        Φ a ∈ (VonNeumannAlgebra.directSumRep π).toNonUnitalStarAlgHom.vonNeumannAlgebra := by
      intro a
      rw [mem_vonNeumannAlgebra_iff_mem_adjoin, cpAdd_apply, hΦ₁_apply, hΦ₂_apply]
      refine add_mem (hΨ_mem _) (mul_mem (mul_mem (sub_mem (one_mem M) hZ_mem) ?_)
        (sub_mem (one_mem M) hZ_mem))
      exact VonNeumannAlgebra.subset_adjoin (Set.range (VonNeumannAlgebra.directSumRep π)) ⟨a, rfl⟩
    have hΦS : ∀ s ∈ S, Φ s = VonNeumannAlgebra.directSumRep π s := by
      intro s hs
      rw [cpAdd_apply, hΦ₁_apply s, hΦ₂_apply s]
      have hs_sub : (⟨Φ_i s, hΦi_adjoin s⟩ : Mi.toStarSubalgebra) =
          ⟨π i s, VonNeumannAlgebra.subset_adjoin (Set.range (π i)) ⟨s, rfl⟩⟩ :=
        Subtype.ext (hΦiS s hs)
      have h1s : Ψ ⟨Φ_i s, hΦi_adjoin s⟩ = Z * VonNeumannAlgebra.directSumRep π s := by
        rw [hs_sub]
        exact hΨ_rep s
      have h2s : (1 - Z) * VonNeumannAlgebra.directSumRep π s * (1 - Z) =
          VonNeumannAlgebra.directSumRep π s - Z * VonNeumannAlgebra.directSumRep π s := by
        calc (1 - Z) * VonNeumannAlgebra.directSumRep π s * (1 - Z)
          _ = (VonNeumannAlgebra.directSumRep π s -
                Z * VonNeumannAlgebra.directSumRep π s) * (1 - Z) := by
              rw [sub_mul, one_mul]
          _ = (VonNeumannAlgebra.directSumRep π s -
                VonNeumannAlgebra.directSumRep π s * Z) * (1 - Z) := by
              rw [hZ_comm s]
          _ = VonNeumannAlgebra.directSumRep π s * ((1 - Z) * (1 - Z)) := by
              noncomm_ring
          _ = VonNeumannAlgebra.directSumRep π s * (1 - Z) := by rw [h1Z_sq]
          _ = VonNeumannAlgebra.directSumRep π s -
                VonNeumannAlgebra.directSumRep π s * Z := by
              rw [mul_sub, mul_one]
          _ = VonNeumannAlgebra.directSumRep π s -
                Z * VonNeumannAlgebra.directSumRep π s := by
              rw [hZ_comm s]
      rw [h1s, h2s, add_comm]
      exact sub_add_cancel _ _
    have hΦ_eq : ∀ a : A, Φ a = VonNeumannAlgebra.directSumRep π a :=
      hUTEP Φ hΦ1 hΦ_mem hΦS
    have hV1Z : V_i.adjoint ∘L (1 - Z) ∘L V_i = 0 := by
      have hZ_comp : V_i.adjoint ∘L Z ∘L V_i = 1 := hΨ_comp 1
      calc V_i.adjoint ∘L (1 - Z) ∘L V_i
        _ = V_i.adjoint ∘L (V_i - Z ∘L V_i) := by
            rw [ContinuousLinearMap.sub_comp]
            rfl
        _ = V_i.adjoint ∘L V_i - V_i.adjoint ∘L Z ∘L V_i := by
            rw [ContinuousLinearMap.comp_sub]
        _ = 1 - 1 := by
            rw [VonNeumannAlgebra.adjoint_summandIsometry_comp_self, hZ_comp]
            rfl
        _ = 0 := sub_self 1
    have h1Z_V : (1 - Z) ∘L V_i = 0 := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      rw [ContinuousLinearMap.comp_apply, zero_apply, ← norm_eq_zero,
        ← sq_eq_zero_iff, ← Complex.ofReal_inj, Complex.ofReal_zero]
      have hnorm : ((‖(1 - Z) (V_i x)‖ ^ 2 : ℝ) : ℂ) =
          ⟪(1 - Z) (V_i x), (1 - Z) (V_i x)⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [hnorm, ← ContinuousLinearMap.adjoint_inner_right, h1Z_adj,
        ← clm_mul_apply, h1Z_sq, ← ContinuousLinearMap.adjoint_inner_right]
      have h0 : V_i.adjoint ((1 - Z) (V_i x)) = 0 := DFunLike.congr_fun hV1Z x
      rw [h0, inner_zero_right]
    intro a
    have hcomp_eq : V_i.adjoint ∘L Φ a ∘L V_i =
        V_i.adjoint ∘L VonNeumannAlgebra.directSumRep π a ∘L V_i := by
      rw [hΦ_eq a]
    have hlhs : V_i.adjoint ∘L Φ a ∘L V_i = Φ_i a := by
      have hΦa : Φ a = Φ₁ a + Φ₂ a := rfl
      have hΦ₂V : Φ₂ a ∘L V_i = 0 := by
        change ((1 - Z).adjoint ∘L VonNeumannAlgebra.directSumRep π a ∘L (1 - Z)) ∘L V_i = 0
        simp only [ContinuousLinearMap.comp_assoc, h1Z_V, ContinuousLinearMap.comp_zero]
      rw [hΦa, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hΦ₂V,
        ContinuousLinearMap.comp_zero, add_zero]
      exact hΨ_comp ⟨Φ_i a, hΦi_adjoin a⟩
    have hrhs : V_i.adjoint ∘L VonNeumannAlgebra.directSumRep π a ∘L V_i = π i a := by
      rw [VonNeumannAlgebra.directSumRep_comp_summandIsometry,
        ← ContinuousLinearMap.comp_assoc,
        VonNeumannAlgebra.adjoint_summandIsometry_comp_self,
        ContinuousLinearMap.id_comp]
    exact hlhs.symm.trans (hcomp_eq.trans hrhs)
  · have hΦ_adjoin : ∀ b : A,
        Φ b ∈ VonNeumannAlgebra.adjoin (Set.range (VonNeumannAlgebra.directSumRep π)) := fun b ↦
      (mem_vonNeumannAlgebra_iff_mem_adjoin (VonNeumannAlgebra.directSumRep π) (Φ b)).mp
        (hΦ_mem b)
    have hcomp_eq : ∀ i : ι,
        (VonNeumannAlgebra.summandIsometry H i).adjoint ∘L Φ a ∘L
          VonNeumannAlgebra.summandIsometry H i = π i a := by
      intro i
      let V_i := VonNeumannAlgebra.summandIsometry H i
      let Φ_i := compressCP Φ V_i
      have hΦi1 : Φ_i 1 = 1 := by
        rw [compressCP_apply, hΦ1]
        change V_i.adjoint ∘L V_i = 1
        rw [VonNeumannAlgebra.adjoint_summandIsometry_comp_self]
        rfl
      have hΦi_mem : ∀ b : A, Φ_i b ∈ (π i).toNonUnitalStarAlgHom.vonNeumannAlgebra := fun b ↦ by
        rw [compressCP_apply, mem_vonNeumannAlgebra_iff_mem_adjoin]
        exact VonNeumannAlgebra.summand_compression_mem_adjoin π (hΦ_adjoin b) i
      have hΦiS : ∀ s ∈ S, Φ_i s = π i s := fun s hs ↦ by
        rw [compressCP_apply, hΦS s hs, VonNeumannAlgebra.directSumRep_comp_summandIsometry,
          ← ContinuousLinearMap.comp_assoc,
          VonNeumannAlgebra.adjoint_summandIsometry_comp_self,
          ContinuousLinearMap.id_comp]
      exact (compressCP_apply Φ V_i a).symm.trans (hUTEP_i i Φ_i hΦi1 hΦi_mem hΦiS a)
    have hY_mem : Φ a - VonNeumannAlgebra.directSumRep π a ∈
        VonNeumannAlgebra.adjoin (Set.range (VonNeumannAlgebra.directSumRep π)) :=
      sub_mem (hΦ_adjoin a)
        (VonNeumannAlgebra.subset_adjoin (Set.range (VonNeumannAlgebra.directSumRep π)) ⟨a, rfl⟩)
    have hY_comp : ∀ i : ι,
        (VonNeumannAlgebra.summandIsometry H i).adjoint ∘L
          (Φ a - VonNeumannAlgebra.directSumRep π a) ∘L
          VonNeumannAlgebra.summandIsometry H i = 0 := fun i ↦ by
      let V_i := VonNeumannAlgebra.summandIsometry H i
      have hrhs : V_i.adjoint ∘L VonNeumannAlgebra.directSumRep π a ∘L V_i = π i a := by
        rw [VonNeumannAlgebra.directSumRep_comp_summandIsometry,
          ← ContinuousLinearMap.comp_assoc,
          VonNeumannAlgebra.adjoint_summandIsometry_comp_self,
          ContinuousLinearMap.id_comp]
      calc V_i.adjoint ∘L (Φ a - VonNeumannAlgebra.directSumRep π a) ∘L V_i
        _ = V_i.adjoint ∘L (Φ a ∘L V_i - VonNeumannAlgebra.directSumRep π a ∘L V_i) := by
            rw [ContinuousLinearMap.sub_comp]
        _ = V_i.adjoint ∘L Φ a ∘L V_i -
              V_i.adjoint ∘L VonNeumannAlgebra.directSumRep π a ∘L V_i := by
            rw [ContinuousLinearMap.comp_sub]
        _ = π i a - π i a := by rw [hcomp_eq i, hrhs]
        _ = 0 := sub_self _
    exact sub_eq_zero.mp
      (VonNeumannAlgebra.eq_zero_of_forall_summand_compression_eq_zero π hY_mem hY_comp)

end DirectSumUTEP

/-! ### Strong-Dilation Maximality and UTEP Characterization -/

section MaximalityAndPureStates

/-- **Characterization of $\preceq_{\mathrm{S}}$-maximal states via UTEP**: when
`S.cstarClosure = ⊤`, a state `φ ∈ TauCeti.stateSpace A` is maximal in `StrongDilationLe S` if and
only if its GNS representation `gnsRep φ.1 φ.2` has the unique tight extension property with
respect to `S`. -/
theorem isMaximal_strongDilationLe_iff_hasUTEP
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : OperatorSubsystem A} (hS : S.cstarClosure = ⊤) (φ : TauCeti.stateSpace A) :
    IsMaximal (StrongDilationLe S) φ ↔ HasUTEP S (gnsRep φ.1 φ.2) := by
  refine ⟨fun hmax Φ hΦ1 hΦ_mem hΦS a ↦ ?_, fun hutep ψ hSD ↦ ?_⟩
  · let ψ_val := vectorFunctional Φ (gnsVec φ.1 φ.2)
    have hψ_mem : ψ_val ∈ TauCeti.stateSpace A :=
      vectorFunctional_mem_stateSpace Φ (gnsVec φ.1 φ.2) hΦ1 (norm_gnsVec φ.1 φ.2)
    have hSD : StrongDilationLe S φ ⟨ψ_val, hψ_mem⟩ :=
      ⟨Φ, hΦ1, hΦ_mem, hΦS, fun b ↦ rfl⟩
    have hψ_eq : (⟨ψ_val, hψ_mem⟩ : TauCeti.stateSpace A) = φ := hmax ⟨ψ_val, hψ_mem⟩ hSD
    have hvec : ∀ b : A, ⟪gnsVec φ.1 φ.2, Φ b (gnsVec φ.1 φ.2)⟫_ℂ =
        ⟪gnsVec φ.1 φ.2, gnsRep φ.1 φ.2 b (gnsVec φ.1 φ.2)⟫_ℂ := fun b ↦ by
      have hb := DFunLike.congr_fun (congrArg Subtype.val hψ_eq) b
      rw [inner_gnsVec_gnsRep]
      exact hb
    exact eq_rep_of_ucp_eq_on_cstarClosure_eq_top hS (gnsRep φ.1 φ.2) (gnsVec φ.1 φ.2)
      (denseRange_gnsRep_gnsVec φ.1 φ.2) Φ hΦ1 hΦS hvec a
  · obtain ⟨Φ, hΦ1, hΦ_mem, hΦS, hΦvec⟩ := hSD
    have hΦ_eq : ∀ a : A, Φ a = gnsRep φ.1 φ.2 a := hutep Φ hΦ1 hΦ_mem hΦS
    refine Subtype.ext (DFunLike.ext _ _ fun a ↦ ?_)
    rw [← hΦvec a, hΦ_eq a, inner_gnsVec_gnsRep]

/-- **Pure-state maximality equivalence (`List.TFAE`)**: when `S.cstarClosure = ⊤` and `φ` is a
pure state, maximality in `DilationLe S`, maximality in `StrongDilationLe S`, and
`IsBoundaryRep S (gnsRep φ.1 φ.2)` are all equivalent. -/
theorem pure_state_maximality_tfae
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : OperatorSubsystem A} (hS : S.cstarClosure = ⊤)
    {φ : TauCeti.stateSpace A} (hφ : φ.1 ∈ Set.extremePoints ℝ (TauCeti.stateSpace A)) :
    List.TFAE
      [IsMaximal (DilationLe S) φ,
       IsMaximal (StrongDilationLe S) φ,
       IsBoundaryRep S (gnsRep φ.1 φ.2)] := by
  have hirr : (gnsRep φ.1 φ.2).IsIrreducible :=
    (TauCeti.mem_extremePoints_stateSpace_iff_isIrreducible φ.2).mp hφ
  tfae_have 1 ↔ 2 := by
    rw [isMaximal_dilationLe_iff_hasUEP hS φ, isMaximal_strongDilationLe_iff_hasUTEP hS φ,
      hasUTEP_iff_hasUEP_of_isIrreducible hirr]
  tfae_have 1 ↔ 3 := by
    rw [isMaximal_dilationLe_iff_hasUEP hS φ, isBoundaryRep_iff, and_iff_right hirr]
  tfae_finish

/-- For a pure state `φ`, maximality in `DilationLe S` is equivalent to maximality in
`StrongDilationLe S`. -/
theorem isMaximal_dilationLe_iff_isMaximal_strongDilationLe_of_pure
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : OperatorSubsystem A} (hS : S.cstarClosure = ⊤)
    {φ : TauCeti.stateSpace A} (hφ : φ.1 ∈ Set.extremePoints ℝ (TauCeti.stateSpace A)) :
    IsMaximal (DilationLe S) φ ↔ IsMaximal (StrongDilationLe S) φ :=
  (pure_state_maximality_tfae hS hφ).out 1 2

/-- For a pure state `φ`, maximality in `StrongDilationLe S` is equivalent to `gnsRep φ.1 φ.2`
being a boundary representation for `S`. -/
theorem isMaximal_strongDilationLe_iff_isBoundaryRep_of_pure
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : OperatorSubsystem A} (hS : S.cstarClosure = ⊤)
    {φ : TauCeti.stateSpace A} (hφ : φ.1 ∈ Set.extremePoints ℝ (TauCeti.stateSpace A)) :
    IsMaximal (StrongDilationLe S) φ ↔ IsBoundaryRep S (gnsRep φ.1 φ.2) :=
  (pure_state_maximality_tfae hS hφ).out 2 3

end MaximalityAndPureStates

/-! ### Concrete Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete non-vacuity witness on `CStarMatrix (Fin 2) (Fin 2) ℂ` and the $2 \times 2$ Toeplitz
operator subsystem `OperatorSubsystem.toeplitzFinTwo`: the $(0, 0)$ coordinate state `φ₀` is a
pure state that is maximal in `StrongDilationLe OperatorSubsystem.toeplitzFinTwo`, and its GNS
representation has UTEP for `OperatorSubsystem.toeplitzFinTwo`. -/
theorem exists_toeplitzFinTwo_strongDilation_witness :
    ∃ (φ₀ : WeakDual ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ))
      (hφ₀ : φ₀ ∈ TauCeti.stateSpace (CStarMatrix (Fin 2) (Fin 2) ℂ)),
      (∀ M : CStarMatrix (Fin 2) (Fin 2) ℂ, φ₀ M = M 0 0) ∧
      φ₀ ∈ Set.extremePoints ℝ (TauCeti.stateSpace (CStarMatrix (Fin 2) (Fin 2) ℂ)) ∧
      IsMaximal (StrongDilationLe OperatorSubsystem.toeplitzFinTwo) ⟨φ₀, hφ₀⟩ ∧
      HasUTEP OperatorSubsystem.toeplitzFinTwo (gnsRep φ₀ hφ₀) := by
  obtain ⟨φ₀, hφ₀, heval, hpure, hmaxD, huep, _⟩ := exists_toeplitzFinTwo_boundaryRep_witness
  have hT₂ : (OperatorSubsystem.toeplitzFinTwo).cstarClosure = ⊤ :=
    OperatorSubsystem.cstarClosure_eq_top_of_adjoin_eq_top
      (OperatorSubsystem.adjoin_eq_top_of_spanMul_eq_top
        OperatorSubsystem.spanMul_two_toeplitzFinTwo)
  have hmaxSD : IsMaximal (StrongDilationLe OperatorSubsystem.toeplitzFinTwo) ⟨φ₀, hφ₀⟩ :=
    (isMaximal_dilationLe_iff_isMaximal_strongDilationLe_of_pure hT₂ hpure).mp hmaxD
  exact ⟨φ₀, hφ₀, heval, hpure, hmaxSD, huep.hasUTEP⟩

end NonVacuityWitness

end Papers.arxiv_2608_17868
