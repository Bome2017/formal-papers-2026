module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Deutsch, Samuele Riccò, "A regularity
   result for $BV^{\mathcal{A}}(Ω)$", arXiv:2605.19504, https://arxiv.org/abs/2605.19504.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19504.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Rank-One Condition, Mixing Equivalence, and 2D Polarization

This module formalizes Section 3 results from Deutsch–Riccò (`arXiv:2605.19504`):

- Identity (3.3): characterization of `directionalSpectrum` as the pullback image of
  `rankOneVectors`.
- Lemma 3.2 (`lem:injectivity_of_pullback_and_2d_property`):
  (i) injectivity of the pullback map `g_𝒜` on `(W_𝒜)^*`;
  (ii) preservation of the rank-one property under restriction to subspaces `Π ≤ E` and `V' ≤ V`
  (in particular, 2-dimensional subspaces).
- Lemma 3.3: equivalence of the rank-one property and the algebraic mixing condition `(m)` for
  first-order operators between finite-dimensional spaces.
- Positive 2D Polarization Theorem: for `dim E = 2`, `dim V = 2`, an `ℝ`-elliptic rank-one
  operator satisfies the polarization property for every pair in `nondegenerateDirectionalSpectrum`.

All proofs rely solely on standard Lean axioms.
-/

public section

noncomputable section

open scoped RealInnerProductSpace TensorProduct

namespace Papers.arxiv_2605_19504

namespace FirstOrderPDO

/-! ### Rank-One Tensors and Identity (3.3) -/

section RankOneTensor

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The rank-one linear functional on `E ⊗[ℝ] V` sending `η ⊗ₜ v` to `⟪ξ, η⟫ * v' v`. -/
def rankOneTensor (ξ : E) (v' : StrongDual ℝ V) : Module.Dual ℝ (E ⊗[ℝ] V) :=
  TensorProduct.lift <| LinearMap.mk₂ ℝ (fun η v => ⟪ξ, η⟫ * v' v)
    (fun η₁ η₂ v => by rw [inner_add_right, add_mul])
    (fun c η v => by rw [inner_smul_right, smul_eq_mul, mul_assoc])
    (fun η v₁ v₂ => by rw [map_add, mul_add])
    (fun c η v => by rw [map_smul, smul_eq_mul, smul_eq_mul]; ring)

@[simp]
theorem rankOneTensor_tmul (ξ : E) (v' : StrongDual ℝ V) (η : E) (v : V) :
    rankOneTensor ξ v' (η ⊗ₜ[ℝ] v) = ⟪ξ, η⟫ * v' v := by
  simp [rankOneTensor]

theorem rankOneTensor_add_left (ξ₁ ξ₂ : E) (v' : StrongDual ℝ V) :
    rankOneTensor (ξ₁ + ξ₂) v' = rankOneTensor ξ₁ v' + rankOneTensor ξ₂ v' := by
  apply TensorProduct.ext'
  intro η v
  simp [inner_add_left, add_mul]

theorem rankOneTensor_add_right (ξ : E) (v₁' v₂' : StrongDual ℝ V) :
    rankOneTensor ξ (v₁' + v₂') = rankOneTensor ξ v₁' + rankOneTensor ξ v₂' := by
  apply TensorProduct.ext'
  intro η v
  simp [mul_add]

theorem rankOneTensor_smul_left (c : ℝ) (ξ : E) (v' : StrongDual ℝ V) :
    rankOneTensor (c • ξ) v' = c • rankOneTensor ξ v' := by
  apply TensorProduct.ext'
  intro η v
  simp [inner_smul_left, mul_assoc]

theorem rankOneTensor_smul_right (c : ℝ) (ξ : E) (v' : StrongDual ℝ V) :
    rankOneTensor ξ (c • v') = c • rankOneTensor ξ v' := by
  apply TensorProduct.ext'
  intro η v
  simp only [rankOneTensor_tmul, LinearMap.smul_apply, smul_eq_mul, smul_apply]
  ring

/-- Identity (3.3): `(ξ, v')` lies in `directionalSpectrum` if and only if `rankOneTensor ξ v'`
is the pullback of some rank-one vector `w' ∈ A.rankOneVectors`. -/
theorem mem_directionalSpectrum_iff_exists_rankOne (A : FirstOrderPDO E V W)
    (ξ : E) (v' : StrongDual ℝ V) :
    (ξ, v') ∈ A.directionalSpectrum ↔
      ∃ w' ∈ A.rankOneVectors, A.pullback w'.toLinearMap = rankOneTensor ξ v' := by
  rw [mem_directionalSpectrum_iff]
  constructor
  · rintro ⟨w', hw'⟩
    refine ⟨w', (mem_rankOneVectors_iff A w').mpr ⟨ξ, v', hw'⟩, ?_⟩
    apply TensorProduct.ext'
    intro η v
    simpa [pullback_apply_tmul] using hw' η v
  · rintro ⟨w', _, hpb⟩
    refine ⟨w', fun η v => ?_⟩
    have := LinearMap.congr_fun hpb (η ⊗ₜ[ℝ] v)
    simpa [pullback_apply_tmul] using this

/-- Set-image form of Identity (3.3): `rankOneTensor ξ v'` lies in `g_𝒜(𝒜_1^⊗)` iff
`(ξ, v') ∈ ∂σ(𝒜)`. -/
theorem mem_directionalSpectrum_iff_mem_pullback_rankOneVectors (A : FirstOrderPDO E V W)
    (ξ : E) (v' : StrongDual ℝ V) :
    (ξ, v') ∈ A.directionalSpectrum ↔
      rankOneTensor ξ v' ∈ (fun w' : StrongDual ℝ W => A.pullback w'.toLinearMap) ''
        A.rankOneVectors :=
  A.mem_directionalSpectrum_iff_exists_rankOne ξ v'

end RankOneTensor

/-! ### Lemma 3.2(i): Injectivity of the Pullback Map on `(W_𝒜)^*` -/

section PullbackInjective

variable {E V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Tensor lift `\overline{f_𝒜}` codomain-restricted to the active target subspace
`A.imageSubspace`. -/
def tensorLiftToImage (A : FirstOrderPDO E V W) : E ⊗[ℝ] V →ₗ[ℝ] A.imageSubspace :=
  A.tensorLift.codRestrict A.imageSubspace fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul ξ v =>
      rw [A.tensorLift_tmul]
      exact A.symbol_mem_imageSubspace ξ v
    | add x y hx hy =>
      rw [map_add]
      exact A.imageSubspace.add_mem hx hy

@[simp]
theorem tensorLiftToImage_tmul (A : FirstOrderPDO E V W) (ξ : E) (v : V) :
    (A.tensorLiftToImage (ξ ⊗ₜ[ℝ] v) : W) = A.symbol ξ v := by
  simp [tensorLiftToImage]

/-- Induced pullback map `g_𝒜 : (W_𝒜)^* →ₗ[ℝ] (E ⊗[ℝ] V)^*` on the dual of `A.imageSubspace`. -/
def pullbackFromImage (A : FirstOrderPDO E V W) :
    Module.Dual ℝ A.imageSubspace →ₗ[ℝ] Module.Dual ℝ (E ⊗[ℝ] V) :=
  A.tensorLiftToImage.dualMap

@[simp]
theorem pullbackFromImage_apply_tmul (A : FirstOrderPDO E V W)
    (g : Module.Dual ℝ A.imageSubspace) (ξ : E) (v : V) :
    A.pullbackFromImage g (ξ ⊗ₜ[ℝ] v) = g ⟨A.symbol ξ v, A.symbol_mem_imageSubspace ξ v⟩ := by
  simp only [pullbackFromImage, LinearMap.dualMap_apply]
  congr 1
  exact Subtype.ext (A.tensorLiftToImage_tmul ξ v)

/-- Compatibility of `pullbackFromImage` with `restrictToImageDual` and `pullback`. -/
theorem pullbackFromImage_restrictToImageDual (A : FirstOrderPDO E V W) (w' : StrongDual ℝ W) :
    A.pullbackFromImage (A.restrictToImageDual w').toLinearMap = A.pullback w'.toLinearMap := by
  apply TensorProduct.ext'
  intro ξ v
  simp [pullbackFromImage_apply_tmul, restrictToImageDual_apply, pullback_apply_tmul]

/-- Lemma 3.2(i): two linear functionals on `W` with equal pullbacks agree on `A.imageSubspace`. -/
theorem pullback_injective_on_imageSubspace (A : FirstOrderPDO E V W)
    {w₁' w₂' : Module.Dual ℝ W} (h : A.pullback w₁' = A.pullback w₂') :
    ∀ w ∈ A.imageSubspace, w₁' w = w₂' w := by
  intro w hw
  rw [A.imageSubspace_eq_span_all] at hw
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨ξ, v, rfl⟩
    have := LinearMap.congr_fun h (ξ ⊗ₜ[ℝ] v)
    simpa [pullback_apply_tmul] using this
  · simp
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro c x _ hx
    simp [hx]

/-- Lemma 3.2(i) (functional form): `A.pullbackFromImage` is injective on
`Module.Dual ℝ A.imageSubspace`. -/
theorem pullbackFromImage_injective (A : FirstOrderPDO E V W) :
    Function.Injective A.pullbackFromImage := by
  intro g₁ g₂ h
  ext ⟨w, hw⟩
  rw [A.imageSubspace_eq_span_all] at hw
  let P : (x : W) → x ∈ A.imageSubspace → Prop :=
    fun x hx => g₁ ⟨x, hx⟩ = g₂ ⟨x, hx⟩
  change P w (by rwa [A.imageSubspace_eq_span_all])
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨ξ, v, rfl⟩
    have htmul := LinearMap.congr_fun h (ξ ⊗ₜ[ℝ] v)
    simpa [pullbackFromImage_apply_tmul] using htmul
  · change g₁ 0 = g₂ 0
    simp
  · intro x y hx hy hPx hPy
    have hx' : x ∈ A.imageSubspace := by rwa [A.imageSubspace_eq_span_all]
    have hy' : y ∈ A.imageSubspace := by rwa [A.imageSubspace_eq_span_all]
    have hadd : (⟨x + y, A.imageSubspace.add_mem hx' hy'⟩ : A.imageSubspace) =
        ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
    change g₁ ⟨x + y, _⟩ = g₂ ⟨x + y, _⟩
    rw [hadd, map_add, map_add, hPx, hPy]
  · intro c x hx hPx
    have hx' : x ∈ A.imageSubspace := by rwa [A.imageSubspace_eq_span_all]
    have hsmul : (⟨c • x, A.imageSubspace.smul_mem c hx'⟩ : A.imageSubspace) =
        c • ⟨x, hx'⟩ := rfl
    change g₁ ⟨c • x, _⟩ = g₂ ⟨c • x, _⟩
    rw [hsmul, map_smul, map_smul, hPx]

end PullbackInjective

/-! ### Lemma 3.2(ii): Subspace Restriction Preserves the Rank-One Property -/

section RestrictSubspaces

variable {E V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Restriction of a `FirstOrderPDO` to subspaces `E' ≤ E` and `V' ≤ V`, with principal symbol
`ξ ↦ A.symbol ξ.1 ∘ V'.subtypeL`. -/
def restrictSubspaces (A : FirstOrderPDO E V W) (E' : Submodule ℝ E) (V' : Submodule ℝ V) :
    FirstOrderPDO E' V' W where
  symbol :=
    ((ContinuousLinearMap.compL ℝ V' V W).flip V'.subtypeL).comp
      (A.symbol.comp E'.subtypeL)

@[simp]
theorem restrictSubspaces_symbol_apply (A : FirstOrderPDO E V W)
    (E' : Submodule ℝ E) (V' : Submodule ℝ V) (ξ : E') (v : V') :
    (A.restrictSubspaces E' V').symbol ξ v = A.symbol ξ.1 v.1 := by
  simp [restrictSubspaces]

/-- The active target subspace of a restricted operator is contained in the original active
target subspace. -/
theorem imageSubspace_restrictSubspaces_le (A : FirstOrderPDO E V W)
    (E' : Submodule ℝ E) (V' : Submodule ℝ V) :
    (A.restrictSubspaces E' V').imageSubspace ≤ A.imageSubspace := by
  rw [imageSubspace_eq_span_all, Submodule.span_le]
  rintro w ⟨ξ, v, rfl⟩
  exact A.symbol_mem_imageSubspace ξ.1 v.1

end RestrictSubspaces

section RestrictSubspacesRankOne

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Lemma 3.2(ii) (general subspaces): if `A` satisfies the rank-one property and `E' ≤ E` is a
complete subspace (in particular any subspace when `E` is finite-dimensional), then
`A.restrictSubspaces E' V'` also satisfies the rank-one property. -/
theorem isRankOne_restrictSubspaces (A : FirstOrderPDO E V W)
    (E' : Submodule ℝ E) [CompleteSpace E'] (V' : Submodule ℝ V)
    (hR1 : A.IsRankOne) : (A.restrictSubspaces E' V').IsRankOne := by
  set B := A.restrictSubspaces E' V'
  have hle : B.imageSubspace ≤ A.imageSubspace := A.imageSubspace_restrictSubspaces_le E' V'
  let incl : B.imageSubspace →L[ℝ] A.imageSubspace :=
    (Submodule.inclusion hle).mkContinuous 1 fun x => by
      rw [one_mul]
      exact le_refl ‖(x : W)‖
  let res : StrongDual ℝ A.imageSubspace →ₗ[ℝ] StrongDual ℝ B.imageSubspace :=
    { toFun := fun g => g.comp incl
      map_add' := fun g₁ g₂ => by ext x; simp
      map_smul' := fun c g => by ext x; simp }
  rw [isRankOne_def, eq_top_iff]
  intro f _
  -- Extend `f : StrongDual ℝ B.imageSubspace` to `g : StrongDual ℝ A.imageSubspace`.
  let S : Submodule ℝ A.imageSubspace := B.imageSubspace.comap A.imageSubspace.subtype
  let fS : StrongDual ℝ S :=
    { toLinearMap :=
        { toFun := fun x => f ⟨x.1.1, x.2⟩
          map_add' := fun x y => by
            change f (⟨x.1.1, x.2⟩ + ⟨y.1.1, y.2⟩) = f ⟨x.1.1, x.2⟩ + f ⟨y.1.1, y.2⟩
            exact map_add f _ _
          map_smul' := fun c x => by
            change f (c • ⟨x.1.1, x.2⟩) = c • f ⟨x.1.1, x.2⟩
            exact map_smul f c _ }
      cont := by
        have hcont : Continuous (fun x : S => (⟨x.1.1, x.2⟩ : B.imageSubspace)) :=
          Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
        exact f.continuous.comp hcont }
  obtain ⟨g, hg_ext, _⟩ := exists_extension_norm_eq S fS
  have hres_g : res g = f := by
    ext x
    have hxS : (⟨x.1, hle x.2⟩ : A.imageSubspace) ∈ S := x.2
    exact hg_ext ⟨⟨x.1, hle x.2⟩, hxS⟩
  rw [← hres_g]
  rw [isRankOne_def] at hR1
  have hg_mem : g ∈ Submodule.span ℝ (A.restrictToImageDual '' A.rankOneVectors) := by
    rw [hR1]; trivial
  have himg_mem : res g ∈ Submodule.map res
      (Submodule.span ℝ (A.restrictToImageDual '' A.rankOneVectors)) :=
    Submodule.mem_map_of_mem hg_mem
  rw [Submodule.map_span] at himg_mem
  refine Submodule.span_mono ?_ himg_mem
  rintro _ ⟨_, ⟨w', hw', rfl⟩, rfl⟩
  refine ⟨w', ?_, ?_⟩
  · rw [mem_rankOneVectors_iff] at hw' ⊢
    rcases hw' with ⟨η, v', hηv'⟩
    refine ⟨E'.orthogonalProjectionOnto η, v'.comp V'.subtypeL, fun ξ v => ?_⟩
    change w' (A.symbol ξ.1 v.1) = ⟪E'.orthogonalProjectionOnto η, ξ⟫ * v' v.1
    rw [hηv' ξ.1 v.1]
    have hproj : ⟪(E'.orthogonalProjectionOnto η : E), (ξ : E)⟫ = ⟪η, (ξ : E)⟫ := by
      have horth : ⟪η - E'.starProjection η, (ξ : E)⟫ = 0 :=
        Submodule.inner_left_of_mem_orthogonal ξ.2
          (Submodule.sub_starProjection_mem_orthogonal η)
      rw [inner_sub_left] at horth
      have hstar : E'.starProjection η = (E'.orthogonalProjectionOnto η : E) := rfl
      rw [hstar] at horth
      linarith
    have hcoe : ⟪E'.orthogonalProjectionOnto η, ξ⟫ =
        ⟪(E'.orthogonalProjectionOnto η : E), (ξ : E)⟫ := rfl
    rw [hcoe, hproj]
  · ext x
    simp [res, incl, restrictToImageDual_apply]

end RestrictSubspacesRankOne

/-! ### Lemma 3.3: Equivalence of the Rank-One Property and Algebraic Mixing -/

section MixingEquivalence

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

private def hyperplaneImage (A : FirstOrderPDO E V W) (π : Submodule ℝ E) : Submodule ℝ W :=
  Submodule.span ℝ {w : W | ∃ η ∈ π, ∃ v : V, A.symbol η v = w}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
private lemma hyperplaneImage_le_imageSubspace (A : FirstOrderPDO E V W) (π : Submodule ℝ E) :
    A.hyperplaneImage π ≤ A.imageSubspace := by
  rw [hyperplaneImage, Submodule.span_le]
  rintro w ⟨η, _, v, rfl⟩
  exact A.symbol_mem_imageSubspace η v

private lemma exists_nonzero_vanishing_of_ne_top {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {R : Submodule ℝ (StrongDual ℝ X)} (hR : R ≠ ⊤) :
    ∃ x : X, x ≠ 0 ∧ ∀ f ∈ R, f x = 0 := by
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : StrongDual ℝ X, f₀ ∉ R := by
    by_contra h
    push Not at h
    exact hR (eq_top_iff.mpr fun f _ => h f)
  obtain ⟨Φ, hΦf₀, hΦR⟩ := Submodule.exists_le_ker_of_notMem hf₀
  let ev : X →ₗ[ℝ] Module.Dual ℝ (StrongDual ℝ X) :=
    { toFun := fun x =>
        { toFun := fun f => f x
          map_add' := fun f g => rfl
          map_smul' := fun c f => rfl }
      map_add' := fun x y => by ext f; simp
      map_smul' := fun c x => by ext f; simp }
  have hev_inj : Function.Injective ev := by
    intro x y hxy
    by_contra hne
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨f, _, hfnorm⟩ := exists_dual_vector ℝ (x - y) (norm_ne_zero_iff.mpr hsub)
    have h0 : f (x - y) = 0 := by
      have hfx : f x = f y := LinearMap.congr_fun hxy f
      rw [map_sub, hfx, sub_self]
    rw [h0] at hfnorm
    exact (norm_ne_zero_iff.mpr hsub) hfnorm.symm
  have hfin_eq : Module.finrank ℝ (Module.Dual ℝ (StrongDual ℝ X)) = Module.finrank ℝ X := by
    rw [Subspace.dual_finrank_eq]
    let e : Module.Dual ℝ X ≃ₗ[ℝ] StrongDual ℝ X :=
      { toFun := LinearMap.toContinuousLinearMap
        invFun := ContinuousLinearMap.toLinearMap
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [← e.finrank_eq, Subspace.dual_finrank_eq]
  have hev_surj : Function.Surjective ev :=
    LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq.symm |>.mp hev_inj
  obtain ⟨x, hx⟩ := hev_surj Φ
  refine ⟨x, ?_, fun f hf => ?_⟩
  · intro hx0
    apply hΦf₀
    rw [← hx, hx0, map_zero]
    rfl
  · have hmem : f ∈ LinearMap.ker Φ := hΦR hf
    rw [LinearMap.mem_ker, ← hx] at hmem
    exact hmem

/-- Lemma 3.3: For a first-order operator between finite-dimensional spaces, the rank-one
property is equivalent to the algebraic mixing condition `(m)`. -/
theorem isRankOne_iff_satisfiesMixing (A : FirstOrderPDO E V W) :
    A.IsRankOne ↔ A.SatisfiesMixing := by
  by_cases hn0 : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hn0
    have hR1 : A.IsRankOne := by
      have himg : A.imageSubspace = ⊥ := by
        rw [A.imageSubspace_eq_span_all, eq_bot_iff, Submodule.span_le]
        rintro w ⟨ξ, v, rfl⟩
        have hξ : ξ = 0 := Subsingleton.elim ξ 0
        simp [hξ]
      have : Subsingleton A.imageSubspace := by
        refine ⟨fun x y => Subtype.ext ?_⟩
        have hx : x.1 = 0 := by
          rw [← Submodule.mem_bot (R := ℝ), ← himg]; exact x.2
        have hy : y.1 = 0 := by
          rw [← Submodule.mem_bot (R := ℝ), ← himg]; exact y.2
        exact hx.trans hy.symm
      rw [isRankOne_def, eq_top_iff]
      intro f _
      have hf : f = 0 := Subsingleton.elim f 0
      rw [hf]
      exact Submodule.zero_mem _
    have hMix : A.SatisfiesMixing := by
      rw [satisfiesMixing_def, eq_bot_iff]
      refine le_trans (iInf₂_le (⊥ : Submodule ℝ E) (by simp [hn0])) ?_
      rw [Submodule.span_le]
      rintro w ⟨η, hη, v, rfl⟩
      rw [Submodule.mem_bot] at hη
      simp [hη]
    exact ⟨fun _ => hMix, fun _ => hR1⟩
  · have hnpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hn0
    have : Nontrivial E := Module.nontrivial_of_finrank_pos hnpos
    constructor
    · -- (i) → (ii): `IsRankOne → SatisfiesMixing`
      intro hR1
      rw [satisfiesMixing_def, eq_bot_iff]
      intro w hw
      rw [Submodule.mem_bot]
      -- First show `w ∈ A.imageSubspace` using any hyperplane `(ℝ ∙ ξ₀)ᗮ`.
      obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : E)
      let π₀ : Submodule ℝ E := (Submodule.span ℝ ({ξ₀} : Set E))ᗮ
      have hπ₀_dim : Module.finrank ℝ π₀ = Module.finrank ℝ E - 1 := by
        have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({ξ₀} : Set E))
        have h1 : Module.finrank ℝ (Submodule.span ℝ ({ξ₀} : Set E)) = 1 :=
          finrank_span_singleton hξ₀
        change Module.finrank ℝ (Submodule.span ℝ ({ξ₀} : Set E))ᗮ = Module.finrank ℝ E - 1
        omega
      have hw_img : w ∈ A.imageSubspace := by
        have hwπ₀ : w ∈ A.hyperplaneImage π₀ := by
          rw [Submodule.mem_iInf] at hw
          have := hw π₀
          rw [Submodule.mem_iInf] at this
          exact this hπ₀_dim
        exact A.hyperplaneImage_le_imageSubspace π₀ hwπ₀
      -- Show every `f : StrongDual ℝ A.imageSubspace` annihilates `⟨w, hw_img⟩`.
      have hvanish : ∀ f : StrongDual ℝ A.imageSubspace, f ⟨w, hw_img⟩ = 0 := by
        intro f
        rw [isRankOne_def] at hR1
        have hf : f ∈ Submodule.span ℝ (A.restrictToImageDual '' A.rankOneVectors) := by
          rw [hR1]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
        · rintro _ ⟨w', hw'_r1, rfl⟩
          rw [mem_rankOneVectors_iff] at hw'_r1
          rcases hw'_r1 with ⟨ξ, v', hξv'⟩
          rw [restrictToImageDual_apply]
          change w' w = 0
          by_cases hξ : ξ = 0
          · have hw_span := hw_img
            rw [A.imageSubspace_eq_span_all] at hw_span
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hw_span
            · rintro _ ⟨η, v, rfl⟩
              rw [hξv', hξ, inner_zero_left, zero_mul]
            · simp
            · intro x y _ _ hx hy; simp [hx, hy]
            · intro c x _ hx; simp [hx]
          · let π : Submodule ℝ E := (Submodule.span ℝ ({ξ} : Set E))ᗮ
            have hπ_dim : Module.finrank ℝ π = Module.finrank ℝ E - 1 := by
              have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({ξ} : Set E))
              have h1 : Module.finrank ℝ (Submodule.span ℝ ({ξ} : Set E)) = 1 :=
                finrank_span_singleton hξ
              change Module.finrank ℝ (Submodule.span ℝ ({ξ} : Set E))ᗮ = Module.finrank ℝ E - 1
              omega
            have hwπ : w ∈ A.hyperplaneImage π := by
              rw [Submodule.mem_iInf] at hw
              have := hw π
              rw [Submodule.mem_iInf] at this
              exact this hπ_dim
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hwπ
            · rintro _ ⟨η, hηπ, v, rfl⟩
              rw [hξv']
              have horth : ⟪ξ, η⟫ = 0 :=
                Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self ξ) hηπ
              rw [horth, zero_mul]
            · simp
            · intro x y _ _ hx hy; simp [hx, hy]
            · intro c x _ hx; simp [hx]
        · simp
        · intro f₁ f₂ _ _ hf₁ hf₂; simp [hf₁, hf₂]
        · intro c f₁ _ hf₁; simp [hf₁]
      by_contra hw0
      have hxne : (⟨w, hw_img⟩ : A.imageSubspace) ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
      obtain ⟨f, _, hfnorm⟩ :=
        exists_dual_vector ℝ (⟨w, hw_img⟩ : A.imageSubspace) (norm_ne_zero_iff.mpr hxne)
      rw [hvanish f] at hfnorm
      exact (norm_ne_zero_iff.mpr hxne) hfnorm.symm
    · -- (ii) → (i): `SatisfiesMixing → IsRankOne`
      intro hMix
      rw [isRankOne_def]
      by_contra hne
      obtain ⟨x, hx_ne, hx_van⟩ := exists_nonzero_vanishing_of_ne_top hne
      have hx_mix : x.1 ∈ ⨅ (π : Submodule ℝ E)
          (_ : Module.finrank ℝ π = Module.finrank ℝ E - 1),
          A.hyperplaneImage π := by
        rw [Submodule.mem_iInf]
        intro π
        rw [Submodule.mem_iInf]
        intro hπ
        by_contra hx_nmem
        obtain ⟨φ, hφx, hφπ⟩ := Submodule.exists_le_ker_of_notMem hx_nmem
        let w' : StrongDual ℝ W := φ.toContinuousLinearMap
        have hw'π : ∀ z ∈ A.hyperplaneImage π, w' z = 0 := fun z hz => hφπ hz
        have hπ_orth_dim : Module.finrank ℝ (πᗮ : Submodule ℝ E) = 1 := by
          have hadd := Submodule.finrank_add_finrank_orthogonal π
          omega
        have hπ_orth_ne : (πᗮ : Submodule ℝ E) ≠ ⊥ := by
          intro hbot
          rw [hbot, finrank_bot] at hπ_orth_dim
          omega
        obtain ⟨ξ₀, hξ₀_mem, hξ₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hπ_orth_ne
        let ξ : E := ‖ξ₀‖⁻¹ • ξ₀
        have hξ_mem : ξ ∈ πᗮ := Submodule.smul_mem _ _ hξ₀_mem
        have hξ_norm : ‖ξ‖ = 1 := by
          have hpos : 0 < ‖ξ₀‖ := norm_pos_iff.mpr hξ₀_ne
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
        have hξ_ne : ξ ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hξ_norm; norm_num at hξ_norm
        have hspan_orth : Submodule.span ℝ ({ξ} : Set E) = πᗮ := by
          refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
          · rw [Submodule.span_singleton_le_iff_mem]; exact hξ_mem
          · rw [finrank_span_singleton hξ_ne, hπ_orth_dim]
        -- Show `w' ∈ A.rankOneVectors` with direction `ξ` and functional `w' ∘ A.symbol ξ`.
        have hw'_r1 : w' ∈ A.rankOneVectors := by
          rw [mem_rankOneVectors_iff]
          refine ⟨ξ, w'.comp (A.symbol ξ), fun η v => ?_⟩
          have hdecomp : η - ⟪ξ, η⟫ • ξ ∈ π := by
            have hmem_orth : η - ⟪ξ, η⟫ • ξ ∈ (πᗮ)ᗮ := by
              rw [← hspan_orth, Submodule.mem_orthogonal]
              intro u hu
              rw [Submodule.mem_span_singleton] at hu
              rcases hu with ⟨c, rfl⟩
              rw [inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
                hξ_norm, one_pow, mul_one, sub_self, mul_zero]
            rwa [Submodule.orthogonal_orthogonal] at hmem_orth
          have h0 : w' (A.symbol (η - ⟪ξ, η⟫ • ξ) v) = 0 :=
            hw'π _ (Submodule.subset_span ⟨η - ⟪ξ, η⟫ • ξ, hdecomp, v, rfl⟩)
          simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, sub_eq_zero] at h0
          simpa using h0
        have hvan : A.restrictToImageDual w' x = 0 :=
          hx_van _ (Submodule.subset_span ⟨w', hw'_r1, rfl⟩)
        rw [restrictToImageDual_apply] at hvan
        exact hφx hvan
      rw [satisfiesMixing_def] at hMix
      change x.1 ∈ ⨅ (π : Submodule ℝ E) (_ : Module.finrank ℝ π = Module.finrank ℝ E - 1),
        Submodule.span ℝ {w : W | ∃ η ∈ π, ∃ v : V, A.symbol η v = w} at hx_mix
      rw [hMix, Submodule.mem_bot] at hx_mix
      exact hx_ne (Subtype.ext hx_mix)

end MixingEquivalence

/-! ### Positive 2D Polarization Theorem (2D Scope of Lemma 3.4) -/

section Polarization2D

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
private lemma mem_directionalSpectrum_of_mem_range_pullbackFromImage
    (A : FirstOrderPDO E V W) (ξ : E) (v' : StrongDual ℝ V)
    (hmem : rankOneTensor ξ v' ∈ LinearMap.range A.pullbackFromImage) :
    (ξ, v') ∈ A.directionalSpectrum := by
  rw [mem_directionalSpectrum_iff]
  obtain ⟨g, hg⟩ := hmem
  let gCont : StrongDual ℝ A.imageSubspace := g.toContinuousLinearMap
  obtain ⟨w', hw'_ext, _⟩ := exists_extension_norm_eq A.imageSubspace gCont
  refine ⟨w', fun η v => ?_⟩
  have h1 : w' (A.symbol η v) = g ⟨A.symbol η v, A.symbol_mem_imageSubspace η v⟩ :=
    hw'_ext ⟨A.symbol η v, A.symbol_mem_imageSubspace η v⟩
  rw [h1]
  have h2 := LinearMap.congr_fun hg (η ⊗ₜ[ℝ] v)
  simpa [pullbackFromImage_apply_tmul] using h2

private lemma exists_dual_pair_inner {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {x₁ x₂ : X} (hli : LinearIndependent ℝ ![x₁, x₂]) (hdim : Module.finrank ℝ X = 2) :
    ∃ y₁ y₂ : X, ⟪x₁, y₁⟫ = 1 ∧ ⟪x₁, y₂⟫ = 0 ∧ ⟪x₂, y₁⟫ = 0 ∧ ⟪x₂, y₂⟫ = 1 := by
  let b : Module.Basis (Fin 2) ℝ X :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  let φ₁ : StrongDual ℝ X := (b.coord 0).toContinuousLinearMap
  let φ₂ : StrongDual ℝ X := (b.coord 1).toContinuousLinearMap
  let y₁ : X := (InnerProductSpace.toDual ℝ X).symm φ₁
  let y₂ : X := (InnerProductSpace.toDual ℝ X).symm φ₂
  have hy₁ : ∀ z : X, ⟪y₁, z⟫ = b.coord 0 z := fun z => by
    change InnerProductSpace.toDual ℝ X y₁ z = _
    simp [y₁, φ₁]
  have hy₂ : ∀ z : X, ⟪y₂, z⟫ = b.coord 1 z := fun z => by
    change InnerProductSpace.toDual ℝ X y₂ z = _
    simp [y₂, φ₂]
  have hb0 : b 0 = x₁ := by simp [b]
  have hb1 : b 1 = x₂ := by simp [b]
  refine ⟨y₁, y₂, ?_, ?_, ?_, ?_⟩
  · rw [real_inner_comm, hy₁, ← hb0]; simp
  · rw [real_inner_comm, hy₂, ← hb0]; simp
  · rw [real_inner_comm, hy₁, ← hb1]; simp
  · rw [real_inner_comm, hy₂, ← hb1]; simp

private lemma exists_dual_pair_strongDual {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {e f : StrongDual ℝ X} (hli : LinearIndependent ℝ ![e, f]) (hdim : Module.finrank ℝ X = 2) :
    ∃ v₁ v₂ : X, e v₁ = 1 ∧ e v₂ = 0 ∧ f v₁ = 0 ∧ f v₂ = 1 := by
  let eqv : Module.Dual ℝ X ≃ₗ[ℝ] StrongDual ℝ X :=
    { toFun := LinearMap.toContinuousLinearMap
      invFun := ContinuousLinearMap.toLinearMap
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hdimD : Module.finrank ℝ (StrongDual ℝ X) = 2 := by
    rw [← eqv.finrank_eq, Subspace.dual_finrank_eq, hdim]
  let b : Module.Basis (Fin 2) ℝ (StrongDual ℝ X) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdimD])
  let ev : X →ₗ[ℝ] Module.Dual ℝ (StrongDual ℝ X) :=
    { toFun := fun x =>
        { toFun := fun g => g x
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_add' := fun x y => by ext g; simp
      map_smul' := fun c x => by ext g; simp }
  have hev_inj : Function.Injective ev := by
    intro x y hxy
    by_contra hne
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨g, _, hgnorm⟩ := exists_dual_vector ℝ (x - y) (norm_ne_zero_iff.mpr hsub)
    have h0 : g (x - y) = 0 := by
      have hgx : g x = g y := LinearMap.congr_fun hxy g
      rw [map_sub, hgx, sub_self]
    rw [h0] at hgnorm
    exact (norm_ne_zero_iff.mpr hsub) hgnorm.symm
  have hfin_eq : Module.finrank ℝ (Module.Dual ℝ (StrongDual ℝ X)) = Module.finrank ℝ X := by
    rw [Subspace.dual_finrank_eq, hdimD, hdim]
  have hev_surj : Function.Surjective ev :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq.symm).mp hev_inj
  obtain ⟨v₁, hv₁⟩ := hev_surj (b.coord 0)
  obtain ⟨v₂, hv₂⟩ := hev_surj (b.coord 1)
  have hb0 : b 0 = e := by simp [b]
  have hb1 : b 1 = f := by simp [b]
  refine ⟨v₁, v₂, ?_, ?_, ?_, ?_⟩
  · have := LinearMap.congr_fun hv₁ e; simpa [ev, ← hb0] using this
  · have := LinearMap.congr_fun hv₂ e; simpa [ev, ← hb0] using this
  · have := LinearMap.congr_fun hv₁ f; simpa [ev, ← hb1] using this
  · have := LinearMap.congr_fun hv₂ f; simpa [ev, ← hb1] using this

/-- Positive 2D Polarization Theorem: when `dim E = 2` and `dim V = 2`, if `A` is `ℝ`-elliptic
and satisfies the rank-one property, then for any
`(ξ, e), (η, f) ∈ A.nondegenerateDirectionalSpectrum`, there exists `γ ≠ 0` such that
`(ξ + λ η, e + γ λ f) ∈ A.directionalSpectrum` for all `λ ∈ ℝ`. -/
theorem polarization_of_finrank_two (A : FirstOrderPDO E V W)
    (hE : Module.finrank ℝ E = 2) (hV : Module.finrank ℝ V = 2)
    (hEll : A.IsRealElliptic) (hR1 : A.IsRankOne)
    {ξ η : E} {e f : StrongDual ℝ V}
    (h1 : (ξ, e) ∈ A.nondegenerateDirectionalSpectrum)
    (h2 : (η, f) ∈ A.nondegenerateDirectionalSpectrum) :
    ∃ γ : ℝ, γ ≠ 0 ∧ ∀ lam : ℝ, (ξ + lam • η, e + (γ * lam) • f) ∈ A.directionalSpectrum := by
  rw [mem_nondegenerateDirectionalSpectrum_iff, mem_directionalSpectrum_iff] at h1 h2
  rcases h1 with ⟨⟨w₁', hw₁'⟩, hξ0, he0⟩
  rcases h2 with ⟨⟨w₂', hw₂'⟩, hη0, hf0⟩
  -- Handle linearly dependent `ξ, η` or linearly dependent `e, f` directly.
  by_cases hliE : LinearIndependent ℝ ![ξ, η]
  · by_cases hliV : LinearIndependent ℝ ![e, f]
    · -- Core 2D case: `{ξ, η}` is a basis of `E` and `{e, f}` is a basis of `StrongDual ℝ V`.
      obtain ⟨ξ', η', hξξ', hξη', hηξ', hηη'⟩ := exists_dual_pair_inner hliE hE
      obtain ⟨v₁, v₂, hev₁, hev₂, hfv₁, hfv₂⟩ := exists_dual_pair_strongDual hliV hV
      set b₁ : Module.Dual ℝ (E ⊗[ℝ] V) := rankOneTensor ξ e
      set b₂ : Module.Dual ℝ (E ⊗[ℝ] V) := rankOneTensor η f
      set b₃ : Module.Dual ℝ (E ⊗[ℝ] V) := rankOneTensor ξ f
      set b₄ : Module.Dual ℝ (E ⊗[ℝ] V) := rankOneTensor η e
      set M : Submodule ℝ (Module.Dual ℝ (E ⊗[ℝ] V)) := LinearMap.range A.pullbackFromImage
      -- `b₁, b₂ ∈ M`.
      have hb₁M : b₁ ∈ M := by
        refine ⟨(A.restrictToImageDual w₁').toLinearMap, ?_⟩
        apply TensorProduct.ext'
        intro x v
        simpa [b₁] using hw₁' x v
      have hb₂M : b₂ ∈ M := by
        refine ⟨(A.restrictToImageDual w₂').toLinearMap, ?_⟩
        apply TensorProduct.ext'
        intro x v
        simpa [b₂] using hw₂' x v
      -- `b₁, b₂, b₃, b₄` are linearly independent in the 4-dimensional space `(E ⊗ V)^*`.
      have hb_li : LinearIndependent ℝ ![b₁, b₂, b₃, b₄] := by
        rw [Fintype.linearIndependent_iff]
        intro c hsum
        have h11 := LinearMap.congr_fun hsum (ξ' ⊗ₜ[ℝ] v₁)
        have h22 := LinearMap.congr_fun hsum (η' ⊗ₜ[ℝ] v₂)
        have h12 := LinearMap.congr_fun hsum (ξ' ⊗ₜ[ℝ] v₂)
        have h21 := LinearMap.congr_fun hsum (η' ⊗ₜ[ℝ] v₁)
        simp only [Fin.sum_univ_four, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, smul_eq_mul, b₁, b₂, b₃, b₄, rankOneTensor_tmul,
          hξξ', hξη', hηξ', hηη', hev₁, hev₂, hfv₁, hfv₂,
          mul_zero, mul_one, add_zero, zero_add] at h11 h22 h12 h21
        intro i
        fin_cases i
        · exact h11
        · exact h22
        · exact h12
        · exact h21
      have hdim_dual_tens : Module.finrank ℝ (Module.Dual ℝ (E ⊗[ℝ] V)) = 4 := by
        rw [Subspace.dual_finrank_eq, Module.finrank_tensorProduct, hE, hV]
      have : FiniteDimensional ℝ (Module.Dual ℝ (E ⊗[ℝ] V)) :=
        Module.finite_of_finrank_pos (by omega : 0 < Module.finrank ℝ (Module.Dual ℝ (E ⊗[ℝ] V)))
      have hM_dim : Module.finrank ℝ M = Module.finrank ℝ A.imageSubspace := by
        rw [LinearMap.finrank_range_of_inj A.pullbackFromImage_injective, Subspace.dual_finrank_eq]
      have hM_le4 : Module.finrank ℝ M ≤ 4 := by
        rw [← hdim_dual_tens]
        exact Submodule.finrank_le M
      -- Show `3 ≤ finrank ℝ M` using `IsRealElliptic` and `SatisfiesMixing`.
      have hMix : A.SatisfiesMixing := A.isRankOne_iff_satisfiesMixing.mp hR1
      have hM_ge3 : 3 ≤ Module.finrank ℝ M := by
        rw [hM_dim]
        -- First `2 ≤ finrank ℝ A.imageSubspace` since `A.symbol ξ` is injective.
        have hξ_inj : Function.Injective (A.symbol ξ).toLinearMap := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro v hv
          exact (isRealElliptic_iff A).mp hEll ξ hξ0 v hv
        have hRξ_le : LinearMap.range (A.symbol ξ).toLinearMap ≤ A.imageSubspace := by
          rintro w ⟨v, rfl⟩
          exact A.symbol_mem_imageSubspace ξ v
        have hdim_ge2 : 2 ≤ Module.finrank ℝ A.imageSubspace := by
          calc 2 = Module.finrank ℝ V := hV.symm
            _ = Module.finrank ℝ (LinearMap.range (A.symbol ξ).toLinearMap) :=
                (LinearMap.finrank_range_of_inj hξ_inj).symm
            _ ≤ Module.finrank ℝ A.imageSubspace := Submodule.finrank_mono hRξ_le
        by_contra hlt
        have hdim2 : Module.finrank ℝ A.imageSubspace = 2 := by omega
        -- Every 1D hyperplane `π` then has `hyperplaneImage π = A.imageSubspace`.
        have hImg_le_inf : A.imageSubspace ≤ ⨅ (π : Submodule ℝ E)
            (_ : Module.finrank ℝ π = Module.finrank ℝ E - 1),
            Submodule.span ℝ {w : W | ∃ x ∈ π, ∃ v : V, A.symbol x v = w} := by
          rw [le_iInf_iff]
          intro π
          rw [le_iInf_iff]
          intro hπ
          have hπ1 : Module.finrank ℝ π = 1 := by omega
          have hπne : π ≠ ⊥ := by
            intro hbot; rw [hbot, finrank_bot] at hπ1; omega
          obtain ⟨x, hxπ, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hπne
          have hx_inj : Function.Injective (A.symbol x).toLinearMap := by
            rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
            intro v hv
            exact (isRealElliptic_iff A).mp hEll x hx0 v hv
          have hRx_le_S : LinearMap.range (A.symbol x).toLinearMap ≤
              Submodule.span ℝ {w : W | ∃ y ∈ π, ∃ v : V, A.symbol y v = w} := by
            rintro w ⟨v, rfl⟩
            exact Submodule.subset_span ⟨x, hxπ, v, rfl⟩
          have hRx_le_Img : LinearMap.range (A.symbol x).toLinearMap ≤ A.imageSubspace := by
            rintro w ⟨v, rfl⟩
            exact A.symbol_mem_imageSubspace x v
          have hRx_eq_Img : LinearMap.range (A.symbol x).toLinearMap = A.imageSubspace := by
            refine Submodule.eq_of_le_of_finrank_eq hRx_le_Img ?_
            rw [LinearMap.finrank_range_of_inj hx_inj, hV, hdim2]
          rwa [← hRx_eq_Img]
        rw [satisfiesMixing_def] at hMix
        rw [hMix, le_bot_iff] at hImg_le_inf
        rw [hImg_le_inf, finrank_bot] at hdim2
        omega
      -- Split on `finrank ℝ M = 4` vs `finrank ℝ M = 3`.
      by_cases hM4 : Module.finrank ℝ M = 4
      · have hMtop : M = ⊤ := Submodule.eq_top_of_finrank_eq (hM4.trans hdim_dual_tens.symm)
        refine ⟨1, one_ne_zero, fun lam => ?_⟩
        apply A.mem_directionalSpectrum_of_mem_range_pullbackFromImage
        change rankOneTensor (ξ + lam • η) (e + (1 * lam) • f) ∈ M
        rw [hMtop]
        trivial
      · have hM3 : Module.finrank ℝ M = 3 := by omega
        -- Intersect `M` with `N = span {b₃, b₄}`.
        set N : Submodule ℝ (Module.Dual ℝ (E ⊗[ℝ] V)) :=
          Submodule.span ℝ (Set.range ![b₃, b₄])
        have hb34_li : LinearIndependent ℝ ![b₃, b₄] := by
          have hcomp : ![b₃, b₄] = ![b₁, b₂, b₃, b₄] ∘ ![2, 3] := by
            ext i; fin_cases i <;> rfl
          rw [hcomp]
          exact hb_li.comp ![2, 3] (by decide)
        have hN_dim : Module.finrank ℝ N = 2 := by
          rw [finrank_span_eq_card hb34_li, Fintype.card_fin]
        have hdim_sup_inf := Submodule.finrank_sup_add_finrank_inf_eq M N
        have hsup_le : Module.finrank ℝ (M ⊔ N : Submodule ℝ (Module.Dual ℝ (E ⊗[ℝ] V))) ≤ 4 := by
          rw [← hdim_dual_tens]
          exact Submodule.finrank_le (M ⊔ N)
        have hinf_pos : 0 < Module.finrank ℝ (M ⊓ N : Submodule ℝ (Module.Dual ℝ (E ⊗[ℝ] V))) := by
          omega
        have hinf_ne : (M ⊓ N : Submodule ℝ (Module.Dual ℝ (E ⊗[ℝ] V))) ≠ ⊥ := by
          intro hbot; rw [hbot, finrank_bot] at hinf_pos; omega
        obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
        obtain ⟨hzM, hzN⟩ := Submodule.mem_inf.mp hz_mem
        have hrangeN : Set.range ![b₃, b₄] = {b₃, b₄} := by
          ext x; simp [or_comm]
        change z ∈ Submodule.span ℝ (Set.range ![b₃, b₄]) at hzN
        rw [hrangeN, Submodule.mem_span_pair] at hzN
        obtain ⟨α, β, hz_eq⟩ := hzN
        -- Prove `α ≠ 0` and `β ≠ 0` using `ℝ`-ellipticity.
        have hα_ne : α ≠ 0 := by
          intro hα0
          have hβ_ne : β ≠ 0 := by
            intro hβ0; apply hz_ne; rw [← hz_eq, hα0, hβ0]; simp
          have hb₄M : b₄ ∈ M := by
            have h1 : β • b₄ ∈ M := by
              rw [hα0, zero_smul, zero_add] at hz_eq
              rwa [hz_eq]
            have h2 := M.smul_mem β⁻¹ h1
            rwa [inv_smul_smul₀ hβ_ne] at h2
          -- Then `M = span {b₁, b₂, b₄}`, so every element of `M` vanishes on `ξ' ⊗ₜ v₂`.
          set K := Submodule.span ℝ (Set.range ![b₁, b₂, b₄])
          have hK_li : LinearIndependent ℝ ![b₁, b₂, b₄] := by
            have hcomp : ![b₁, b₂, b₄] = ![b₁, b₂, b₃, b₄] ∘ ![0, 1, 3] := by
              ext i; fin_cases i <;> rfl
            rw [hcomp]
            exact hb_li.comp ![0, 1, 3] (by decide)
          have hK_le : K ≤ M := by
            rw [Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            fin_cases i
            · exact hb₁M
            · exact hb₂M
            · exact hb₄M
          have hK_eq : K = M := by
            refine Submodule.eq_of_le_of_finrank_eq hK_le ?_
            rw [finrank_span_eq_card hK_li, Fintype.card_fin, hM3]
          have hvan_all : ∀ φ ∈ M, φ (ξ' ⊗ₜ[ℝ] v₂) = 0 := by
            intro φ hφ
            rw [← hK_eq] at hφ
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
            · rintro _ ⟨i, rfl⟩
              fin_cases i <;>
                simp [b₁, b₂, b₄, hξξ', hηξ', hev₂, hfv₂]
            · simp
            · intro x y _ _ hx hy; simp [hx, hy]
            · intro c x _ hx; simp [hx]
          have hsym0 : A.symbol ξ' v₂ = 0 := by
            by_contra hne
            have hxne : (⟨A.symbol ξ' v₂, A.symbol_mem_imageSubspace ξ' v₂⟩ :
                A.imageSubspace) ≠ 0 := fun h => hne (congrArg Subtype.val h)
            obtain ⟨g, _, hgnorm⟩ := exists_dual_vector ℝ
              (⟨A.symbol ξ' v₂, A.symbol_mem_imageSubspace ξ' v₂⟩ : A.imageSubspace)
              (norm_ne_zero_iff.mpr hxne)
            have h0 := hvan_all (A.pullbackFromImage g.toLinearMap) ⟨g.toLinearMap, rfl⟩
            rw [pullbackFromImage_apply_tmul] at h0
            change g ⟨A.symbol ξ' v₂, A.symbol_mem_imageSubspace ξ' v₂⟩ = 0 at h0
            rw [h0] at hgnorm
            exact (norm_ne_zero_iff.mpr hxne) hgnorm.symm
          have hξ'_ne : ξ' ≠ 0 := by
            intro h0; rw [h0, inner_zero_right] at hξξ'; norm_num at hξξ'
          have hv₂_ne : v₂ ≠ 0 := by
            intro h0; rw [h0, map_zero] at hfv₂; norm_num at hfv₂
          rw [isRealElliptic_iff] at hEll
          exact hv₂_ne (hEll ξ' hξ'_ne v₂ hsym0)
        have hβ_ne : β ≠ 0 := by
          intro hβ0
          have hb₃M : b₃ ∈ M := by
            have h1 : α • b₃ ∈ M := by
              rw [hβ0, zero_smul, add_zero] at hz_eq
              rwa [hz_eq]
            have h2 := M.smul_mem α⁻¹ h1
            rwa [inv_smul_smul₀ hα_ne] at h2
          set K := Submodule.span ℝ (Set.range ![b₁, b₂, b₃])
          have hK_li : LinearIndependent ℝ ![b₁, b₂, b₃] := by
            have hcomp : ![b₁, b₂, b₃] = ![b₁, b₂, b₃, b₄] ∘ ![0, 1, 2] := by
              ext i; fin_cases i <;> rfl
            rw [hcomp]
            exact hb_li.comp ![0, 1, 2] (by decide)
          have hK_le : K ≤ M := by
            rw [Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            fin_cases i
            · exact hb₁M
            · exact hb₂M
            · exact hb₃M
          have hK_eq : K = M := by
            refine Submodule.eq_of_le_of_finrank_eq hK_le ?_
            rw [finrank_span_eq_card hK_li, Fintype.card_fin, hM3]
          have hvan_all : ∀ φ ∈ M, φ (η' ⊗ₜ[ℝ] v₁) = 0 := by
            intro φ hφ
            rw [← hK_eq] at hφ
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hφ
            · rintro _ ⟨i, rfl⟩
              fin_cases i <;>
                simp [b₁, b₂, b₃, hξη', hηη', hev₁, hfv₁]
            · simp
            · intro x y _ _ hx hy; simp [hx, hy]
            · intro c x _ hx; simp [hx]
          have hsym0 : A.symbol η' v₁ = 0 := by
            by_contra hne
            have hxne : (⟨A.symbol η' v₁, A.symbol_mem_imageSubspace η' v₁⟩ :
                A.imageSubspace) ≠ 0 := fun h => hne (congrArg Subtype.val h)
            obtain ⟨g, _, hgnorm⟩ := exists_dual_vector ℝ
              (⟨A.symbol η' v₁, A.symbol_mem_imageSubspace η' v₁⟩ : A.imageSubspace)
              (norm_ne_zero_iff.mpr hxne)
            have h0 := hvan_all (A.pullbackFromImage g.toLinearMap) ⟨g.toLinearMap, rfl⟩
            rw [pullbackFromImage_apply_tmul] at h0
            change g ⟨A.symbol η' v₁, A.symbol_mem_imageSubspace η' v₁⟩ = 0 at h0
            rw [h0] at hgnorm
            exact (norm_ne_zero_iff.mpr hxne) hgnorm.symm
          have hη'_ne : η' ≠ 0 := by
            intro h0; rw [h0, inner_zero_right] at hηη'; norm_num at hηη'
          have hv₁_ne : v₁ ≠ 0 := by
            intro h0; rw [h0, map_zero] at hev₁; norm_num at hev₁
          rw [isRealElliptic_iff] at hEll
          exact hv₁_ne (hEll η' hη'_ne v₁ hsym0)
        -- Set `γ = α / β ≠ 0` and verify `(ξ + lam • η) ⊗ (e + (γ * lam) • f) ∈ M`.
        refine ⟨α / β, div_ne_zero hα_ne hβ_ne, fun lam => ?_⟩
        apply A.mem_directionalSpectrum_of_mem_range_pullbackFromImage
        have hexpand : rankOneTensor (ξ + lam • η) (e + (α / β * lam) • f) =
            b₁ + (α / β * lam ^ 2) • b₂ + (lam / β) • z := by
          rw [← hz_eq]
          rw [rankOneTensor_add_left, rankOneTensor_add_right, rankOneTensor_add_right,
            rankOneTensor_smul_left, rankOneTensor_smul_left,
            rankOneTensor_smul_right, rankOneTensor_smul_right]
          have h1 : lam / β * α = α / β * lam := by field_simp [hβ_ne]
          have h2 : lam / β * β = lam := by field_simp [hβ_ne]
          have h3 : lam * (α / β * lam) = α / β * lam ^ 2 := by ring
          simp only [smul_add, smul_smul, h1, h2, h3, b₁, b₂, b₃, b₄]
          abel
        change rankOneTensor (ξ + lam • η) (e + (α / β * lam) • f) ∈ M
        rw [hexpand]
        exact M.add_mem (M.add_mem hb₁M (M.smul_mem _ hb₂M)) (M.smul_mem _ hzM)
    · -- `e, f` are linearly dependent: `f = c • e` for some `c ≠ 0`.
      rw [Fintype.not_linearIndependent_iff] at hliV
      obtain ⟨c, hsum, hc⟩ := hliV
      rw [Fin.sum_univ_two] at hsum
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsum
      have hc1 : c 1 ≠ 0 := by
        intro h1
        rw [h1, zero_smul, add_zero] at hsum
        rcases smul_eq_zero.mp hsum with hc0 | he0'
        · obtain ⟨i, hi⟩ := hc
          fin_cases i
          · exact hi hc0
          · exact hi h1
        · exact he0 he0'
      have hf_eq : f = (-(c 0 / c 1)) • e := by
        have h1 : c 1 • f = -(c 0 • e) := eq_neg_of_add_eq_zero_right hsum
        calc f = (c 1)⁻¹ • (c 1 • f) := (inv_smul_smul₀ hc1 _).symm
          _ = (c 1)⁻¹ • (-(c 0 • e)) := by rw [h1]
          _ = (-(c 0 / c 1)) • e := by
            rw [smul_neg, smul_smul, ← neg_smul]
            congr 1
            ring
      set a : ℝ := -(c 0 / c 1)
      have ha : a ≠ 0 := by
        intro ha0; apply hf0; rw [hf_eq, ha0, zero_smul]
      refine ⟨1, one_ne_zero, fun lam => ?_⟩
      rw [mem_directionalSpectrum_iff]
      refine ⟨(1 + lam * a) • (w₁' + (lam * a⁻¹) • w₂'), fun x v => ?_⟩
      simp only [smul_apply, add_apply, smul_eq_mul,
        hw₁', hw₂', hf_eq, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
        one_mul]
      field_simp [ha]
  · -- `ξ, η` are linearly dependent: `η = c • ξ` for some `c ≠ 0`.
    rw [Fintype.not_linearIndependent_iff] at hliE
    obtain ⟨c, hsum, hc⟩ := hliE
    rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsum
    have hc1 : c 1 ≠ 0 := by
      intro h1
      rw [h1, zero_smul, add_zero] at hsum
      rcases smul_eq_zero.mp hsum with hc0 | hξ0'
      · obtain ⟨i, hi⟩ := hc
        fin_cases i
        · exact hi hc0
        · exact hi h1
      · exact hξ0 hξ0'
    have hη_eq : η = (-(c 0 / c 1)) • ξ := by
      have h1 : c 1 • η = -(c 0 • ξ) := eq_neg_of_add_eq_zero_right hsum
      calc η = (c 1)⁻¹ • (c 1 • η) := (inv_smul_smul₀ hc1 _).symm
        _ = (c 1)⁻¹ • (-(c 0 • ξ)) := by rw [h1]
        _ = (-(c 0 / c 1)) • ξ := by
          rw [smul_neg, smul_smul, ← neg_smul]
          congr 1
          ring
    set a : ℝ := -(c 0 / c 1)
    have ha : a ≠ 0 := by
      intro ha0; apply hη0; rw [hη_eq, ha0, zero_smul]
    refine ⟨1, one_ne_zero, fun lam => ?_⟩
    rw [mem_directionalSpectrum_iff]
    refine ⟨(1 + lam * a) • (w₁' + (lam * a⁻¹) • w₂'), fun x v => ?_⟩
    simp only [smul_apply, add_apply, smul_eq_mul,
      hw₁', hw₂', hη_eq, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
      one_mul]
    field_simp [ha]

end Polarization2D

end FirstOrderPDO

end Papers.arxiv_2605_19504
