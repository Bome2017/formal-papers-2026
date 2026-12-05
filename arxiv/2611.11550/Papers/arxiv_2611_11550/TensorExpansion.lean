module

public import Papers.arxiv_2611_11550.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.Basic

/-!
# Expansion Under Tensor Amplification and Tensor Products

This file formalizes Section 3 of `arXiv:2611.11550v1`
(*Linear bound for commuting matrix algebra II* by Caihua Luo, Xu Song, and Yilin Zeng).
All results are proved under standard Lean axioms.

## Main Results

* `matSpaceImage_congr`, `minExpansion_congr`, `isRatioBalanced_congr`:
  transport of matrix-space images, minimum expansion, and ratio-balance along linear
  equivalences.
* `minExpansion_tensorMatSpace_id` & `minExpansion_id_tensorMatSpace`:
  expansion invariance under tensoring with an identity matrix space (`lem:amplification`).
* `minExpansion_tensorMatSpace` & `IsRatioBalanced.tensorMatSpace`:
  multiplicativity of minimum expansion under tensor products (`prop:tensorexpansion`).
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11550

open scoped TensorProduct

section LinearEquivTransport

variable {F U W U' W' : Type*} [Field F]
variable [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
variable [AddCommGroup U'] [Module F U'] [AddCommGroup W'] [Module F W']

private theorem nontrivial_submodule_of_ne_bot {X : Submodule F U} (hX : X ≠ ⊥) :
    Nontrivial X := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX
  exact ⟨⟨⟨x, hx⟩, 0, by simp [hx0]⟩⟩

theorem matSpaceImage_induction {S : Submodule F (U →ₗ[F] W)} {X : Submodule F U}
    {P : W → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (a : F) x, P x → P (a • x))
    (hmem : ∀ s ∈ S, ∀ x ∈ X, P (s x)) {w : W} (hw : w ∈ matSpaceImage S X) : P w := by
  rw [mem_matSpaceImage_span] at hw
  refine Submodule.span_induction ?_ h0 (fun x y _ _ hx hy ↦ hadd x y hx hy)
    (fun a x _ hx ↦ hsmul a x hx) hw
  rintro _ ⟨s, hs, x, hx, rfl⟩
  exact hmem s hs x hx

theorem matSpaceImage_congr (eU : U ≃ₗ[F] U') (eW : W ≃ₗ[F] W')
    (S : Submodule F (U →ₗ[F] W)) (X : Submodule F U) :
    matSpaceImage (S.map (eU.arrowCongr eW).toLinearMap) (X.map eU.toLinearMap) =
      (matSpaceImage S X).map eW.toLinearMap := by
  apply le_antisymm
  · rw [matSpaceImage_def, iSup₂_le_iff]
    rintro s' ⟨s, hs, rfl⟩
    rw [Submodule.map_le_iff_le_comap]
    rintro u' ⟨u, hu, rfl⟩
    change eW (s (eU.symm (eU u))) ∈ (matSpaceImage S X).map eW.toLinearMap
    rw [eU.symm_apply_apply]
    exact ⟨s u, apply_mem_matSpaceImage hs hu, rfl⟩
  · rw [Submodule.map_le_iff_le_comap]
    intro w hw
    refine matSpaceImage_induction
      (P := fun y ↦
        eW y ∈ matSpaceImage (S.map (eU.arrowCongr eW).toLinearMap) (X.map eU.toLinearMap))
      (by simp) (fun x y hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun a x hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ a hx) (fun s hs x hx ↦ ?_) hw
    have heq : (eU.arrowCongr eW s) (eU x) = eW (s x) := by simp
    rw [← heq]
    exact apply_mem_matSpaceImage
      (⟨s, hs, rfl⟩ : eU.arrowCongr eW s ∈ S.map (eU.arrowCongr eW).toLinearMap) ⟨x, hx, rfl⟩

theorem minExpansion_congr (eU : U ≃ₗ[F] U') (eW : W ≃ₗ[F] W')
    (S : Submodule F (U →ₗ[F] W)) :
    minExpansion (S.map (eU.arrowCongr eW).toLinearMap) = minExpansion S := by
  have hset :
      { (Module.finrank F (matSpaceImage (S.map (eU.arrowCongr eW).toLinearMap) X') : ℝ) /
          (Module.finrank F X' : ℝ) | (X' : Submodule F U') (_ : X' ≠ ⊥) } =
        { (Module.finrank F (matSpaceImage S X) : ℝ) / (Module.finrank F X : ℝ) |
          (X : Submodule F U) (_ : X ≠ ⊥) } := by
    ext r; simp only [Set.mem_ofPred_eq]; constructor
    · rintro ⟨X', hX', rfl⟩
      have hmap : (X'.comap eU.toLinearMap).map eU.toLinearMap = X' :=
        Submodule.map_comap_eq_of_surjective eU.surjective X'
      refine ⟨X'.comap eU.toLinearMap, fun hbot ↦ hX' (by rw [← hmap, hbot, Submodule.map_bot]), ?_⟩
      have h1 : Module.finrank F X' = Module.finrank F (X'.comap eU.toLinearMap) := by
        conv_lhs => rw [← hmap]; exact (eU.submoduleMap _).finrank_eq.symm
      have h2 : Module.finrank F (matSpaceImage (S.map (eU.arrowCongr eW).toLinearMap) X') =
          Module.finrank F (matSpaceImage S (X'.comap eU.toLinearMap)) := by
        conv_lhs => rw [← hmap, matSpaceImage_congr eU eW S _]
        exact (eW.submoduleMap _).finrank_eq.symm
      rw [h1, h2]
    · rintro ⟨X, hX, rfl⟩
      refine ⟨X.map eU.toLinearMap, fun hbot ↦ hX ((Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_), ?_⟩
      · have hx' : eU x ∈ X.map eU.toLinearMap := ⟨x, hx, rfl⟩
        rw [hbot, Submodule.mem_bot] at hx'; exact eU.injective (by simpa using hx')
      · rw [matSpaceImage_congr eU eW S X, ← (eU.submoduleMap X).finrank_eq,
          ← (eW.submoduleMap _).finrank_eq]
  rw [minExpansion_def, minExpansion_def, hset]

theorem isRatioBalanced_congr (eU : U ≃ₗ[F] U') (eW : W ≃ₗ[F] W')
    {S : Submodule F (U →ₗ[F] W)} (hS : IsRatioBalanced S) :
    IsRatioBalanced (S.map (eU.arrowCongr eW).toLinearMap) := by
  rw [isRatioBalanced_def]
  refine ⟨eU.finrank_eq ▸ hS.finrank_domain_pos,
    eW.finrank_eq ▸ hS.finrank_codomain_pos, fun X' ↦ ?_⟩
  let X := X'.comap eU.toLinearMap
  have hmap : X.map eU.toLinearMap = X' := Submodule.map_comap_eq_of_surjective eU.surjective X'
  have hX' : Module.finrank F X' = Module.finrank F X := by
    rw [← hmap, ← (eU.submoduleMap X).finrank_eq]
  have hImg : Module.finrank F (matSpaceImage (S.map (eU.arrowCongr eW).toLinearMap) X') =
      Module.finrank F (matSpaceImage S X) := by
    conv_lhs => rw [← hmap, matSpaceImage_congr eU eW S X]
    exact (eW.submoduleMap _).finrank_eq.symm
  rw [← eU.finrank_eq, ← eW.finrank_eq, hX', hImg]; exact hS.finrank_image_ge X

end LinearEquivTransport

section Amplification

variable {F U W E : Type*} [Field F]
variable [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
variable [AddCommGroup E] [Module F E]

private theorem mem_tensorMatSpace_id_iff (S : Submodule F (U →ₗ[F] W))
    (f : U ⊗[F] E →ₗ[F] W ⊗[F] E) :
    f ∈ tensorMatSpace S (Submodule.span F {(LinearMap.id : E →ₗ[F] E)}) ↔
      ∃ s ∈ S, TensorProduct.map s (LinearMap.id : E →ₗ[F] E) = f := by
  constructor
  · intro hf
    refine tensorMatSpace_induction (P := fun g ↦ ∃ s ∈ S, TensorProduct.map s LinearMap.id = g)
      ⟨0, S.zero_mem, by ext u e; simp⟩
      (by rintro _ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
          exact ⟨s₁ + s₂, S.add_mem hs₁ hs₂, by ext u e; simp [TensorProduct.add_tmul]⟩)
      (by rintro c _ ⟨s, hs, rfl⟩
          exact ⟨c • s, S.smul_mem c hs, by ext u e; simp [TensorProduct.smul_tmul]⟩)
      (fun s hs t ht ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ht
        exact ⟨c • s, S.smul_mem c hs, by
          ext u e; simp [TensorProduct.smul_tmul, TensorProduct.tmul_smul]⟩) hf
  · rintro ⟨s, hs, rfl⟩; exact map_mem_tensorMatSpace hs (Submodule.subset_span rfl)

private theorem finrank_prod_submodule {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
    [FiniteDimensional F V₁] [FiniteDimensional F V₂] (Z : Submodule F (V₁ × V₂)) :
    Module.finrank F Z =
      Module.finrank F (Z.comap (LinearMap.inl F V₁ V₂)) +
        Module.finrank F (Z.map (LinearMap.snd F V₁ V₂)) := by
  let f : Z →ₗ[F] V₂ := (LinearMap.snd F V₁ V₂).comp Z.subtype
  have hrange : LinearMap.range f = Z.map (LinearMap.snd F V₁ V₂) := by ext v; simp [f]
  have hker : LinearMap.ker f ≃ₗ[F] Z.comap (LinearMap.inl F V₁ V₂) :=
    { toFun := fun ⟨⟨⟨v₁, v₂⟩, hz⟩, hker⟩ ↦ ⟨v₁, by have h0 : v₂ = 0 := hker; subst h0; exact hz⟩
      map_add' := by rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; rfl
      map_smul' := by rintro _ ⟨⟨_, _⟩, _⟩; rfl
      invFun := fun ⟨v₁, hv₁⟩ ↦ ⟨⟨(v₁, 0), hv₁⟩, rfl⟩
      left_inv := by rintro ⟨⟨⟨v₁, v₂⟩, hz⟩, hker⟩; have : v₂ = 0 := hker; subst this; rfl
      right_inv := by intro ⟨_, _⟩; rfl }
  have hr := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker.finrank_eq, add_comm] at hr; exact hr.symm

private theorem le_minExpansion_prodMap {U₁ U₂ W₁ W₂ : Type*}
    [AddCommGroup U₁] [Module F U₁] [AddCommGroup U₂] [Module F U₂]
    [AddCommGroup W₁] [Module F W₁] [AddCommGroup W₂] [Module F W₂]
    [FiniteDimensional F U₁] [FiniteDimensional F U₂]
    [FiniteDimensional F W₁] [FiniteDimensional F W₂]
    {S : Submodule F (U →ₗ[F] W)} (Φ : S →ₗ[F] (U₁ →ₗ[F] W₁)) (Ψ : S →ₗ[F] (U₂ →ₗ[F] W₂))
    (Sprod : Submodule F (U₁ × U₂ →ₗ[F] W₁ × W₂)) (hprod : ∀ s : S, (Φ s).prodMap (Ψ s) ∈ Sprod)
    {c : ℝ} (hc1 : c ≤ minExpansion (LinearMap.range Φ))
    (hc2 : c ≤ minExpansion (LinearMap.range Ψ)) (hU12 : Nontrivial (U₁ × U₂)) :
    c ≤ minExpansion Sprod := by
  refine le_minExpansion hU12 fun X hX ↦ ?_
  let X₁ := X.comap (LinearMap.inl F U₁ U₂); let X₂ := X.map (LinearMap.snd F U₁ U₂)
  let Y := matSpaceImage Sprod X
  let Y₁ := Y.comap (LinearMap.inl F W₁ W₂); let Y₂ := Y.map (LinearMap.snd F W₁ W₂)
  have hY1 : matSpaceImage (LinearMap.range Φ) X₁ ≤ Y₁ := by
    rw [matSpaceImage_def, iSup₂_le_iff]; rintro _ ⟨s, rfl⟩ w ⟨u₁, hu₁, rfl⟩
    simpa [Y₁] using apply_mem_matSpaceImage (hprod s) hu₁
  have hY2 : matSpaceImage (LinearMap.range Ψ) X₂ ≤ Y₂ := by
    rw [matSpaceImage_def, iSup₂_le_iff]; rintro _ ⟨s, rfl⟩ w ⟨u₂, ⟨⟨u₁, u₂'⟩, hu, rfl⟩, rfl⟩
    exact ⟨((Φ s).prodMap (Ψ s)) (u₁, u₂'), apply_mem_matSpaceImage (hprod s) hu, rfl⟩
  have hle1 : c * (Module.finrank F X₁ : ℝ) ≤ (Module.finrank F Y₁ : ℝ) :=
    (mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg _)).trans
      ((minExpansion_mul_finrank_le _ _).trans (Nat.cast_le.mpr (Submodule.finrank_mono hY1)))
  have hle2 : c * (Module.finrank F X₂ : ℝ) ≤ (Module.finrank F Y₂ : ℝ) :=
    (mul_le_mul_of_nonneg_right hc2 (Nat.cast_nonneg _)).trans
      ((minExpansion_mul_finrank_le _ _).trans (Nat.cast_le.mpr (Submodule.finrank_mono hY2)))
  have : Nontrivial X := nontrivial_submodule_of_ne_bot hX
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Module.finrank_pos_iff.mpr inferInstance))]
  calc c * (Module.finrank F X : ℝ)
      = c * (Module.finrank F X₁ : ℝ) + c * (Module.finrank F X₂ : ℝ) := by
          rw [finrank_prod_submodule X, Nat.cast_add, mul_add]
    _ ≤ (Module.finrank F Y₁ : ℝ) + (Module.finrank F Y₂ : ℝ) := add_le_add hle1 hle2
    _ = (Module.finrank F Y : ℝ) := by rw [finrank_prod_submodule Y, Nat.cast_add]

private theorem minExpansion_le_tensorMatSpace_id_aux [FiniteDimensional F U]
    [FiniteDimensional F W] (hU : 0 < Module.finrank F U) (S : Submodule F (U →ₗ[F] W)) :
    ∀ (d : ℕ) (E : Type*) [AddCommGroup E] [Module F E] [FiniteDimensional F E],
      Module.finrank F E = d → 0 < d →
      minExpansion S ≤
        minExpansion (tensorMatSpace S (Submodule.span F {(LinearMap.id : E →ₗ[F] E)})) := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro E _ _ _ hd hdpos
      have : Nontrivial E := Module.nontrivial_of_finrank_pos (hd ▸ hdpos)
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      by_cases hd1 : d = 1
      · subst hd1
        have hspan : Submodule.span F {v} = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv, hd])
        let eE : E ≃ₗ[F] F :=
          (Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ _ hspan.symm)).trans
            (LinearEquiv.toSpanNonzeroSingleton F E v hv).symm
        let eU := (TensorProduct.congr (LinearEquiv.refl F U) eE).trans (TensorProduct.rid F U)
        let eW := (TensorProduct.congr (LinearEquiv.refl F W) eE).trans (TensorProduct.rid F W)
        have hmap : (tensorMatSpace S (Submodule.span F {(LinearMap.id : E →ₗ[F] E)})).map
            (eU.arrowCongr eW).toLinearMap = S := by
          ext f; simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_tensorMatSpace_id_iff]
          constructor
          · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
            simpa [show eU.arrowCongr eW (TensorProduct.map s LinearMap.id) = s by
              ext u; simp [eU, eW]] using hs
          · intro hf
            exact ⟨TensorProduct.map f LinearMap.id, ⟨f, hf, rfl⟩, by ext u; simp [eU, eW]⟩
        rw [← minExpansion_congr eU eW, hmap]
      · let L := Submodule.span F {v}
        obtain ⟨E', hcompl⟩ := Submodule.exists_isCompl L
        have hdimsum := Submodule.finrank_add_eq_of_isCompl hcompl
        have hL1 : Module.finrank F L = 1 := finrank_span_singleton hv
        have hIH := ih (d - 1) (by omega) E' (by omega) (by omega)
        let eE : E ≃ₗ[F] F × E' := (Submodule.prodEquivOfIsCompl L E' hcompl).symm.trans
          (LinearEquiv.prodCongr (LinearEquiv.toSpanNonzeroSingleton F E v hv).symm
            (LinearEquiv.refl F E'))
        let eU : U ⊗[F] E ≃ₗ[F] U × (U ⊗[F] E') :=
          (TensorProduct.congr (LinearEquiv.refl F U) eE).trans
            ((TensorProduct.prodRight F F U F E').trans
              (LinearEquiv.prodCongr (TensorProduct.rid F U) (LinearEquiv.refl F _)))
        let eW : W ⊗[F] E ≃ₗ[F] W × (W ⊗[F] E') :=
          (TensorProduct.congr (LinearEquiv.refl F W) eE).trans
            ((TensorProduct.prodRight F F W F E').trans
              (LinearEquiv.prodCongr (TensorProduct.rid F W) (LinearEquiv.refl F _)))
        let Sprod := (tensorMatSpace S (Submodule.span F {(LinearMap.id : E →ₗ[F] E)})).map
          (eU.arrowCongr eW).toLinearMap
        let Φ : S →ₗ[F] (U →ₗ[F] W) := S.subtype
        let Ψ : S →ₗ[F] (U ⊗[F] E' →ₗ[F] W ⊗[F] E') :=
          { toFun := fun s ↦ TensorProduct.map s.1 (LinearMap.id : E' →ₗ[F] E')
            map_add' := fun _ _ ↦ by ext u x; simp [TensorProduct.add_tmul]
            map_smul' := fun _ _ ↦ by ext u x; simp [TensorProduct.smul_tmul] }
        have hrangeΨ : LinearMap.range Ψ =
            tensorMatSpace S (Submodule.span F {(LinearMap.id : E' →ₗ[F] E')}) := by
          ext f; simp only [LinearMap.mem_range, Subtype.exists, mem_tensorMatSpace_id_iff]
          exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨s, hs, h⟩, fun ⟨s, hs, h⟩ ↦ ⟨s, hs, h⟩⟩
        have hprod : ∀ s : S, (Φ s).prodMap (Ψ s) ∈ Sprod := fun s ↦ by
          refine ⟨TensorProduct.map s.1 LinearMap.id,
            (mem_tensorMatSpace_id_iff S _).mpr ⟨s.1, s.2, rfl⟩, ?_⟩
          apply LinearMap.ext; intro p; obtain ⟨x, rfl⟩ := eU.surjective p
          simp only [LinearEquiv.coe_coe, LinearEquiv.arrowCongr_apply,
            LinearEquiv.symm_apply_apply]
          induction x using TensorProduct.inductionOn with
          | tmul u e => rw [← eE.symm_apply_apply e]; simp [eU, eW, Φ, Ψ]
          | add x y hx hy => simp only [map_add, hx, hy]
        have : Nontrivial U := Module.nontrivial_of_finrank_pos hU
        obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
        rw [← minExpansion_congr eU eW]
        exact le_minExpansion_prodMap Φ Ψ Sprod hprod (by rw [Submodule.range_subtype])
          (by rw [hrangeΨ]; exact hIH) ⟨⟨(u₀, 0), (0, 0), by simp [hu₀]⟩⟩

theorem minExpansion_tensorMatSpace_id [FiniteDimensional F U] [FiniteDimensional F W]
    [FiniteDimensional F E] (hU : 0 < Module.finrank F U) (hE : 0 < Module.finrank F E)
    (S : Submodule F (U →ₗ[F] W)) :
    minExpansion (tensorMatSpace S (Submodule.span F {(LinearMap.id : E →ₗ[F] E)})) =
      minExpansion S := by
  apply le_antisymm
  · obtain ⟨X₀, hX₀, hmin⟩ := exists_minimizer_submodule S hU
    have : Nontrivial E := Module.nontrivial_of_finrank_pos hE
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have : Module.Free F E := Module.Free.of_divisionRing F E
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero F hv
    let ιU : U →ₗ[F] U ⊗[F] E := (TensorProduct.mk F U E).flip v
    let ιW : W →ₗ[F] W ⊗[F] E := (TensorProduct.mk F W E).flip v
    let πU : U ⊗[F] E →ₗ[F] U :=
      (TensorProduct.rid F U).toLinearMap.comp (LinearMap.lTensor U ((φ v)⁻¹ • φ))
    have hinjU : Function.Injective ιU := fun u₁ u₂ heq ↦ by
      have h := congr_arg πU heq
      simp only [πU, ιU, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
        TensorProduct.rid_tmul, LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.smul_apply,
        smul_eq_mul] at h
      rwa [inv_mul_cancel₀ hφ, one_smul, one_smul] at h
    let X : Submodule F (U ⊗[F] E) := X₀.map ιU
    have hX : X ≠ ⊥ := fun hbot ↦ hX₀ ((Submodule.eq_bot_iff _).mpr fun u hu ↦ hinjU (by
      have h : ιU u ∈ X := ⟨u, hu, rfl⟩; rw [hbot, Submodule.mem_bot] at h; simpa using h))
    have hImg : matSpaceImage (tensorMatSpace S (Submodule.span F {(LinearMap.id : E →ₗ[F] E)})) X ≤
        (matSpaceImage S X₀).map ιW := by
      rw [matSpaceImage_def, iSup₂_le_iff]; intro f hf
      obtain ⟨s, hs, rfl⟩ := (mem_tensorMatSpace_id_iff S f).mp hf
      rw [Submodule.map_le_iff_le_comap]; rintro _ ⟨u, hu, rfl⟩
      exact ⟨s u, apply_mem_matSpaceImage hs hu, by simp [ιU, ιW]⟩
    calc minExpansion (tensorMatSpace S (Submodule.span F {(LinearMap.id : E →ₗ[F] E)}))
        ≤ (Module.finrank F (matSpaceImage
            (tensorMatSpace S (Submodule.span F {(LinearMap.id : E →ₗ[F] E)})) X) : ℝ) /
            (Module.finrank F X : ℝ) := minExpansion_le _ hX
      _ ≤ (Module.finrank F (matSpaceImage S X₀) : ℝ) / (Module.finrank F X₀ : ℝ) := by
          rw [← (Submodule.equivMapOfInjective ιU hinjU X₀).finrank_eq]
          exact div_le_div_of_nonneg_right
            (Nat.cast_le.mpr ((Submodule.finrank_mono hImg).trans (Submodule.finrank_map_le ιW _)))
            (Nat.cast_nonneg _)
      _ = minExpansion S := hmin
  · exact minExpansion_le_tensorMatSpace_id_aux hU S (Module.finrank F E) E rfl hE

theorem minExpansion_id_tensorMatSpace [FiniteDimensional F U] [FiniteDimensional F W]
    [FiniteDimensional F E] (hE : 0 < Module.finrank F E) (hU : 0 < Module.finrank F U)
    (S : Submodule F (U →ₗ[F] W)) :
    minExpansion (tensorMatSpace (Submodule.span F {(LinearMap.id : E →ₗ[F] E)}) S) =
      minExpansion S := by
  let eU := TensorProduct.comm F E U; let eW := TensorProduct.comm F E W
  have hmap : (tensorMatSpace (Submodule.span F {(LinearMap.id : E →ₗ[F] E)}) S).map
      (eU.arrowCongr eW).toLinearMap =
      tensorMatSpace S (Submodule.span F {(LinearMap.id : E →ₗ[F] E)}) := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]; intro f hf
      refine tensorMatSpace_induction (P := fun g ↦
          eU.arrowCongr eW g ∈ tensorMatSpace S (Submodule.span F {(LinearMap.id : E →ₗ[F] E)}))
        (by simp) (fun x y hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun c x hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx)
        (fun t ht s hs ↦ by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ht
          have heq : eU.arrowCongr eW (TensorProduct.map (c • LinearMap.id) s) =
              TensorProduct.map (c • s) LinearMap.id := by
            ext u e; simp [eU, eW, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
          rw [heq]; exact map_mem_tensorMatSpace (S.smul_mem c hs) (Submodule.subset_span rfl)) hf
    · intro f hf; obtain ⟨s, hs, rfl⟩ := (mem_tensorMatSpace_id_iff S f).mp hf
      exact ⟨TensorProduct.map LinearMap.id s,
        map_mem_tensorMatSpace (Submodule.subset_span rfl) hs, by ext u e; simp [eU, eW]⟩
  rw [← minExpansion_congr eU eW, hmap]; exact minExpansion_tensorMatSpace_id hU hE S

end Amplification

section TensorExpansion

variable {F U W U' W' : Type*} [Field F]
variable [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
variable [AddCommGroup U'] [Module F U'] [AddCommGroup W'] [Module F W']

private theorem minExpansion_eq_zero_of_finrank_codomain_eq_zero
    [FiniteDimensional F W] (hU : 0 < Module.finrank F U)
    (hW : Module.finrank F W = 0) (S : Submodule F (U →ₗ[F] W)) :
    minExpansion S = 0 := by
  have : Subsingleton W := Module.finrank_zero_iff.mp hW
  have : Nontrivial U := Module.nontrivial_of_finrank_pos hU
  apply le_antisymm _ (minExpansion_nonneg S)
  have hle := minExpansion_le S (top_ne_bot : (⊤ : Submodule F U) ≠ ⊥)
  have hbot : matSpaceImage S ⊤ = ⊥ := Subsingleton.elim _ _
  rwa [hbot, finrank_bot, Nat.cast_zero, zero_div] at hle

theorem minExpansion_tensorMatSpace [FiniteDimensional F U] [FiniteDimensional F W]
    [FiniteDimensional F U'] [FiniteDimensional F W']
    (hU : 0 < Module.finrank F U) (hU' : 0 < Module.finrank F U')
    (S : Submodule F (U →ₗ[F] W)) (T : Submodule F (U' →ₗ[F] W')) :
    minExpansion (tensorMatSpace S T) = minExpansion S * minExpansion T := by
  have : Module.Free F U := Module.Free.of_divisionRing F U
  have : Module.Free F U' := Module.Free.of_divisionRing F U'
  have : Module.Free F W := Module.Free.of_divisionRing F W
  have : Module.Free F W' := Module.Free.of_divisionRing F W'
  have hUU' : 0 < Module.finrank F (U ⊗[F] U') := by
    rw [Module.finrank_tensorProduct]; exact Nat.mul_pos hU hU'
  by_cases hW : Module.finrank F W = 0
  · rw [minExpansion_eq_zero_of_finrank_codomain_eq_zero hUU'
        (by rw [Module.finrank_tensorProduct, hW, zero_mul]),
      minExpansion_eq_zero_of_finrank_codomain_eq_zero hU hW, zero_mul]
  by_cases hW' : Module.finrank F W' = 0
  · rw [minExpansion_eq_zero_of_finrank_codomain_eq_zero hUU'
        (by rw [Module.finrank_tensorProduct, hW', mul_zero]),
      minExpansion_eq_zero_of_finrank_codomain_eq_zero hU' hW', mul_zero]
  have hWpos : 0 < Module.finrank F W := Nat.pos_of_ne_zero hW
  apply le_antisymm
  · obtain ⟨X₀, hX₀, hminS⟩ := exists_minimizer_submodule S hU
    obtain ⟨X₀', hX₀', hminT⟩ := exists_minimizer_submodule T hU'
    have : Module.Flat F U := Module.Flat.of_free
    have : Module.Flat F X₀' := Module.Flat.of_free
    have hinj : Function.Injective (TensorProduct.map X₀.subtype X₀'.subtype) :=
      TensorProduct.map_injective_of_flat_flat X₀.subtype X₀'.subtype
        (Submodule.subtype_injective X₀) (Submodule.subtype_injective X₀')
    let X := LinearMap.range (TensorProduct.map X₀.subtype X₀'.subtype)
    have : Module.Free F X₀ := Module.Free.of_divisionRing F X₀
    have : Module.Free F X₀' := Module.Free.of_divisionRing F X₀'
    have hfinX : Module.finrank F X = Module.finrank F X₀ * Module.finrank F X₀' := by
      rw [← (LinearEquiv.ofInjective _ hinj).finrank_eq, Module.finrank_tensorProduct]
    have : Nontrivial X₀ := nontrivial_submodule_of_ne_bot hX₀
    have : Nontrivial X₀' := nontrivial_submodule_of_ne_bot hX₀'
    have hX : X ≠ ⊥ := fun hbot ↦ (Nat.mul_pos (Module.finrank_pos_iff.mpr inferInstance)
      (Module.finrank_pos_iff.mpr inferInstance)).ne' (by rw [← hfinX, hbot, finrank_bot])
    let Ytarget := LinearMap.range
      (TensorProduct.map (matSpaceImage S X₀).subtype (matSpaceImage T X₀').subtype)
    have hImg : matSpaceImage (tensorMatSpace S T) X ≤ Ytarget := by
      rw [matSpaceImage_def, iSup₂_le_iff]; intro f hf
      rw [Submodule.map_le_iff_le_comap]; rintro _ ⟨z, rfl⟩
      refine tensorMatSpace_induction
        (P := fun g ↦ g (TensorProduct.map X₀.subtype X₀'.subtype z) ∈ Ytarget) (by simp)
        (fun a b ha hb ↦ by simp only [LinearMap.add_apply]; exact Submodule.add_mem _ ha hb)
        (fun c a ha ↦ by simp only [LinearMap.smul_apply]; exact Submodule.smul_mem _ c ha)
        (fun s hs t ht ↦ by
          induction z using TensorProduct.inductionOn with
          | tmul u u' =>
              exact ⟨⟨s u.1, apply_mem_matSpaceImage hs u.2⟩ ⊗ₜ[F]
                ⟨t u'.1, apply_mem_matSpaceImage ht u'.2⟩, by simp⟩
          | add x y hx hy => simp only [map_add] at hx hy ⊢; exact Submodule.add_mem _ hx hy) hf
    have : Module.Free F (matSpaceImage S X₀) := Module.Free.of_divisionRing F _
    have : Module.Free F (matSpaceImage T X₀') := Module.Free.of_divisionRing F _
    have hfinImg : Module.finrank F (matSpaceImage (tensorMatSpace S T) X) ≤
        Module.finrank F (matSpaceImage S X₀) * Module.finrank F (matSpaceImage T X₀') :=
      (Submodule.finrank_mono hImg).trans
        ((LinearMap.finrank_range_le _).trans Module.finrank_tensorProduct.le)
    calc minExpansion (tensorMatSpace S T)
        ≤ (Module.finrank F (matSpaceImage (tensorMatSpace S T) X) : ℝ) /
            (Module.finrank F X : ℝ) := minExpansion_le _ hX
      _ ≤ ((Module.finrank F (matSpaceImage S X₀) *
              Module.finrank F (matSpaceImage T X₀') : ℕ) : ℝ) /
            ((Module.finrank F X₀ * Module.finrank F X₀' : ℕ) : ℝ) := by
          rw [hfinX]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hfinImg) (Nat.cast_nonneg _)
      _ = ((Module.finrank F (matSpaceImage S X₀) : ℝ) / (Module.finrank F X₀ : ℝ)) *
            ((Module.finrank F (matSpaceImage T X₀') : ℝ) / (Module.finrank F X₀' : ℝ)) := by
          push_cast; ring
      _ = minExpansion S * minExpansion T := by rw [hminS, hminT]
  · have : Nontrivial (U ⊗[F] U') := Module.nontrivial_of_finrank_pos hUU'
    refine le_minExpansion inferInstance fun X hX ↦ ?_
    let SId := tensorMatSpace S (Submodule.span F {(LinearMap.id : U' →ₗ[F] U')})
    let IdT := tensorMatSpace (Submodule.span F {(LinearMap.id : W →ₗ[F] W)}) T
    let Y : Submodule F (W ⊗[F] U') := matSpaceImage SId X
    have hIdT : matSpaceImage IdT Y ≤ matSpaceImage (tensorMatSpace S T) X := by
      rw [matSpaceImage_def, iSup₂_le_iff]; intro g hg; rw [Submodule.map_le_iff_le_comap]
      intro y hy
      refine matSpaceImage_induction (P := fun z ↦ g z ∈ matSpaceImage (tensorMatSpace S T) X)
        (by simp) (fun a b ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c a ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha)
        (fun f hf x hx ↦ ?_) hy
      obtain ⟨s, hs, rfl⟩ := (mem_tensorMatSpace_id_iff S f).mp hf
      suffices h : ∀ g' ∈ IdT, g' (TensorProduct.map s LinearMap.id x) ∈
          matSpaceImage (tensorMatSpace S T) X from h g hg
      intro g' hg'
      refine tensorMatSpace_induction
        (P := fun g' ↦ g' (TensorProduct.map s LinearMap.id x) ∈
          matSpaceImage (tensorMatSpace S T) X)
        (by simp)
        (fun a b ha hb ↦ by simp only [LinearMap.add_apply]; exact Submodule.add_mem _ ha hb)
        (fun c a ha ↦ by simp only [LinearMap.smul_apply]; exact Submodule.smul_mem _ c ha)
        (fun w hw t ht ↦ by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
          have heq : TensorProduct.map (c • (LinearMap.id : W →ₗ[F] W)) t ∘ₗ
              TensorProduct.map s (LinearMap.id : U' →ₗ[F] U') =
                TensorProduct.map (c • s) t := by
            ext u u'; simp [TensorProduct.smul_tmul]
          change (TensorProduct.map (c • (LinearMap.id : W →ₗ[F] W)) t ∘ₗ
            TensorProduct.map s (LinearMap.id : U' →ₗ[F] U')) x ∈
              matSpaceImage (tensorMatSpace S T) X
          rw [heq]; exact apply_mem_matSpaceImage (map_mem_tensorMatSpace (S.smul_mem c hs) ht) hx)
        hg'
    have hSId : minExpansion S * (Module.finrank F X : ℝ) ≤ (Module.finrank F Y : ℝ) := by
      rw [← minExpansion_tensorMatSpace_id hU hU' S]; exact minExpansion_mul_finrank_le SId X
    have hIdT_le : minExpansion T * (Module.finrank F Y : ℝ) ≤
        (Module.finrank F (matSpaceImage IdT Y) : ℝ) := by
      rw [← minExpansion_id_tensorMatSpace hWpos hU' T]; exact minExpansion_mul_finrank_le IdT Y
    have : Nontrivial X := nontrivial_submodule_of_ne_bot hX
    rw [le_div_iff₀ (Nat.cast_pos.mpr (Module.finrank_pos_iff.mpr inferInstance))]
    calc minExpansion S * minExpansion T * (Module.finrank F X : ℝ)
        = minExpansion T * (minExpansion S * (Module.finrank F X : ℝ)) := by ring
      _ ≤ minExpansion T * (Module.finrank F Y : ℝ) :=
          mul_le_mul_of_nonneg_left hSId (minExpansion_nonneg T)
      _ ≤ (Module.finrank F (matSpaceImage IdT Y) : ℝ) := hIdT_le
      _ ≤ (Module.finrank F (matSpaceImage (tensorMatSpace S T) X) : ℝ) :=
          Nat.cast_le.mpr (Submodule.finrank_mono hIdT)

theorem IsRatioBalanced.tensorMatSpace [FiniteDimensional F U] [FiniteDimensional F W]
    [FiniteDimensional F U'] [FiniteDimensional F W']
    {S : Submodule F (U →ₗ[F] W)} {T : Submodule F (U' →ₗ[F] W')}
    (hS : IsRatioBalanced S) (hT : IsRatioBalanced T) :
    IsRatioBalanced (arxiv_2611_11550.tensorMatSpace S T) := by
  have : Module.Free F U := Module.Free.of_divisionRing F U
  have : Module.Free F U' := Module.Free.of_divisionRing F U'
  have : Module.Free F W := Module.Free.of_divisionRing F W
  have : Module.Free F W' := Module.Free.of_divisionRing F W'
  rw [isRatioBalanced_def]
  refine ⟨by rw [Module.finrank_tensorProduct]
             exact Nat.mul_pos hS.finrank_domain_pos hT.finrank_domain_pos,
    by rw [Module.finrank_tensorProduct]
       exact Nat.mul_pos hS.finrank_codomain_pos hT.finrank_codomain_pos,
    fun X ↦ ?_⟩
  have hmin : minExpansion (arxiv_2611_11550.tensorMatSpace S T) =
      (Module.finrank F (W ⊗[F] W') : ℝ) / (Module.finrank F (U ⊗[F] U') : ℝ) := by
    rw [minExpansion_tensorMatSpace hS.finrank_domain_pos hT.finrank_domain_pos S T,
      hS.minExpansion_eq, hT.minExpansion_eq,
      Module.finrank_tensorProduct, Module.finrank_tensorProduct]
    push_cast; ring
  rw [← hmin]; exact minExpansion_mul_finrank_le _ X

end TensorExpansion

end Papers.arxiv_2611_11550
