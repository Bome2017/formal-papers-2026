module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Hung Le, "Breaking ACDGV MinRank
   Gabidulin encryption schemes over matrix codes", arXiv:2608.03328 (v2),
   https://arxiv.org/abs/2608.03328v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03328.HybridModeling
public import PaperLib.RingTheory.Nullstellensatz.ZeroDimensionalExt

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.AdjoinRoot

/-!
# Hybrid Distinguisher: Phases 2–4 (Kernel Extension, Minors, Extraction, Factorization)

Formalizes Section 3.1 Phases 2–4 (`article_asiacrypt.tex:530-822`) of `arXiv:2608.03328v2`:
kernel scalar extension, `2 × 2` minors & rank-1 equivalence, `DimKerMConjecture`, Frobenius
stability, Theorem 1 (Finiteness Theorem), Theorem 2 (Eigenvalue Theorem), eigenvalue recovery,
FGLM affine reduction, concrete `F₂` witness, and Phase 4 factorization.

## Main declarations

* `kerSystemF`, `kerSystemE`, `kerSystemTensorEquiv`, `finrank_kerSystemE_of_fullRowRank`,
  `kernelBasisMat`, `kernelMatrixCombo`, `kerSystemParamEquiv`,
  `mem_kerSystemE_iff_existsUnique_kernelMatrixCombo`.
* `twoByTwoMinor`, `rank_le_one_iff_twoByTwoMinor_eq_zero`, `rank_le_one_iff_twoByTwoMinor_lt`,
  `card_strict_minor_pairs`, `rank_eq_one_iff_vecMulVec`, `minorPoly`, `chartSubst`,
  `affineMinorIdeal`, `mem_zeroLocus_affineMinorIdeal_iff`,
  `rank_kernelMatrixCombo_eq_one_of_mem_zeroLocus`.
* `DimKerMConjecture`, `map_algebraMap_mulVec_frobPowVec`, `kerSystemE_frobPow_mem`,
  `zeroLocus_affineMinorIdeal_frobPow`, `finiteness_theorem`, `finiteness_theorem_ideal`,
  `eigenvalue_theorem`, `eigenvalue_theorem_ideal`, `finite_zeroLocus_affineMinorIdeal`,
  `exists_zeroLocus_of_distinct_eigenvalues`, `affineParam`, `fglmIdeal`,
  `exists_affineParam_of_degreeOneMap`, `dimKerMConjecture_toyBasisF2`,
  `exists_rankOne_witness_toyBasisF2`.
* `factorRankOneMatrix`, `vecMulVec_factorRankOneMatrix`, `rowCompOfVec`,
  `rowCompOfVec_fullRank_iff`, `phase2_phase4_soundness`, `phase3_phase4_soundness`.
-/

open scoped Matrix Finset TensorProduct

public section

namespace Papers.arxiv_2608_03328

section KernelScalarExtension

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Base-field right kernel `ker_F(A(V))` of `systemMatrix c V`
(`article_asiacrypt.tex:530-544`). -/
noncomputable def kerSystemF {m n k ℓ₁ ℓ₂ : ℕ}
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) : Submodule F (Fin ((k + 1) * (m + ℓ₁)) → F) :=
  LinearMap.ker (Matrix.mulVecLin (systemMatrix c V))

@[simp] theorem mem_kerSystemF_iff {m n k ℓ₁ ℓ₂ : ℕ}
    {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F}
    {V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F} {w : Fin ((k + 1) * (m + ℓ₁)) → F} :
    w ∈ kerSystemF c V ↔ systemMatrix c V *ᵥ w = 0 := Iff.rfl

/-- Extension-field right kernel `ker_E(A(V))` of `systemMatrix c V`
(`article_asiacrypt.tex:530-544`). -/
noncomputable def kerSystemE {m n k ℓ₁ ℓ₂ : ℕ}
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) : Submodule E (Fin ((k + 1) * (m + ℓ₁)) → E) :=
  LinearMap.ker (Matrix.mulVecLin ((systemMatrix c V).map (algebraMap F E)))

@[simp] theorem mem_kerSystemE_iff {m n k ℓ₁ ℓ₂ : ℕ}
    {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F}
    {V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F} {w : Fin ((k + 1) * (m + ℓ₁)) → E} :
    w ∈ kerSystemE (E := E) c V ↔ ((systemMatrix c V).map (algebraMap F E)) *ᵥ w = 0 := Iff.rfl

private noncomputable def kerSystemEmbed {m n k ℓ₁ ℓ₂ : ℕ}
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) :
    kerSystemF c V →ₗ[F] (Fin ((k + 1) * (m + ℓ₁)) → E) where
  toFun x col := algebraMap F E (x.1 col)
  map_add' x y := by ext col; simp
  map_smul' a x := by ext col; simp [Algebra.smul_def]

/-- Canonical scalar-extension map `E ⊗[F] ker_F(A(V)) →ₗ[E] ker_E(A(V))`
(`article_asiacrypt.tex:530-537`). -/
noncomputable def kerSystemTensorMap {m n k ℓ₁ ℓ₂ : ℕ}
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) :
    (E ⊗[F] kerSystemF c V) →ₗ[E] kerSystemE (E := E) c V :=
  ((kerSystemEmbed (E := E) c V).liftBaseChange E).codRestrict (kerSystemE (E := E) c V) fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul α x =>
      rw [LinearMap.liftBaseChange_tmul, mem_kerSystemE_iff, Matrix.mulVec_smul]
      have hmap : ((systemMatrix c V).map (algebraMap F E)) *ᵥ
          (kerSystemEmbed (E := E) c V x) = 0 := by
        ext i; simpa [Matrix.mulVec, dotProduct, kerSystemEmbed, map_sum, map_mul] using
          congrArg (algebraMap F E) (congrFun ((mem_kerSystemF_iff).mp x.2) i)
      rw [hmap, smul_zero]
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

@[simp] theorem kerSystemTensorMap_tmul {m n k ℓ₁ ℓ₂ : ℕ}
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) (α : E) (x : kerSystemF c V) :
    ((kerSystemTensorMap (E := E) c V) (α ⊗ₜ[F] x) : Fin ((k + 1) * (m + ℓ₁)) → E) =
      fun col ↦ α * algebraMap F E (x.1 col) := by
  ext col; simp [kerSystemTensorMap, kerSystemEmbed, smul_eq_mul]

/-- `dim_E ker_E(A(V)) = dim_F ker_F(A(V))` (`article_asiacrypt.tex:530-537`). -/
theorem finrank_kerSystemE_eq {m n k ℓ₁ ℓ₂ : ℕ}
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) :
    Module.finrank E (kerSystemE (E := E) c V) = Module.finrank F (kerSystemF c V) := by
  have hF := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (systemMatrix c V))
  have hE := LinearMap.finrank_range_add_finrank_ker
    (Matrix.mulVecLin ((systemMatrix c V).map (algebraMap F E)))
  rw [Module.finrank_pi, Fintype.card_fin] at hF hE
  change (systemMatrix c V).rank + Module.finrank F (kerSystemF c V) = _ at hF
  change ((systemMatrix c V).map (algebraMap F E)).rank +
    Module.finrank E (kerSystemE (E := E) c V) = _ at hE
  rw [RankMetric.rank_map_ringHom] at hE; omega

/-- Scalar-extension isomorphism `(E ⊗[F] ker_F(A(V))) ≃ₗ[E] ker_E(A(V))`
(`article_asiacrypt.tex:530-537`). -/
noncomputable def kerSystemTensorEquiv {m n k ℓ₁ ℓ₂ : ℕ}
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) :
    (E ⊗[F] kerSystemF c V) ≃ₗ[E] kerSystemE (E := E) c V := by
  classical
  let b := Module.finBasis F (kerSystemF c V)
  have hli_F : LinearIndependent F (fun i ↦ (b i).1) :=
    b.linearIndependent.map' (kerSystemF c V).subtype (Submodule.ker_subtype _)
  have hli_E : LinearIndependent E (fun i ↦ kerSystemEmbed (E := E) c V (b i)) := by
    simpa [kerSystemEmbed, Function.comp_def] using
      (linearIndependent_algebraMap_comp_iff (R := F) (S := E) (v := fun i ↦ (b i).1)).mpr hli_F
  have hinj : Function.Injective (kerSystemTensorMap (E := E) c V) := fun x y hxy ↦
    ((LinearMap.liftBaseChange_injective_iff _ b).mpr hli_E) (congrArg Subtype.val hxy)
  have hfin : Module.finrank E (E ⊗[F] kerSystemF c V) =
      Module.finrank E (kerSystemE (E := E) c V) := by
    rw [Module.finrank_eq_card_basis (b.baseChange E), Fintype.card_fin, finrank_kerSystemE_eq]
  have hsurj : Function.Surjective (kerSystemTensorMap (E := E) c V) := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq
      ((LinearEquiv.finrank_eq (LinearEquiv.ofInjective _ hinj)).symm.trans hfin)
  exact LinearEquiv.ofBijective (kerSystemTensorMap (E := E) c V) ⟨hinj, hsurj⟩

@[simp] theorem kerSystemTensorEquiv_apply_tmul {m n k ℓ₁ ℓ₂ : ℕ}
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) (α : E) (x : kerSystemF c V) :
    ((kerSystemTensorEquiv (E := E) c V) (α ⊗ₜ[F] x) : Fin ((k + 1) * (m + ℓ₁)) → E) =
      fun col ↦ α * algebraMap F E (x.1 col) := kerSystemTensorMap_tmul c V α x

/-- Kernel dimension `ρ = m + (k + 1) * ℓ₁` when `A(V)` has full row rank `m * k`
(`article_asiacrypt.tex:533-537`). -/
theorem finrank_kerSystemE_of_fullRowRank {m n k ℓ₁ ℓ₂ : ℕ}
    {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F}
    {V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F} (hrank : (systemMatrix c V).rank = m * k) :
    Module.finrank E (kerSystemE (E := E) c V) = m + (k + 1) * ℓ₁ := by
  have hF := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (systemMatrix c V))
  rw [Module.finrank_pi, Fintype.card_fin] at hF
  change (systemMatrix c V).rank + Module.finrank F (kerSystemF c V) = _ at hF
  rw [← finrank_kerSystemE_eq (E := E), hrank] at hF
  have harith : (k + 1) * (m + ℓ₁) = m * k + (m + (k + 1) * ℓ₁) := by ring
  omega

/-- Reshaped kernel basis matrices `K_t = mat_{k+1, m+ℓ₁}(b_t)`
(`article_asiacrypt.tex:538-544`). -/
noncomputable def kernelBasisMat {k m ℓ₁ ρ : ℕ}
    (b : Fin ρ → (Fin ((k + 1) * (m + ℓ₁)) → F)) (t : Fin ρ) :
    Matrix (Fin (k + 1)) (Fin (m + ℓ₁)) F := matVec (k + 1) (m + ℓ₁) (b t)

@[simp] theorem kernelBasisMat_apply {k m ℓ₁ ρ : ℕ}
    (b : Fin ρ → (Fin ((k + 1) * (m + ℓ₁)) → F)) (t : Fin ρ) (r : Fin (k + 1)) (s : Fin (m + ℓ₁)) :
    kernelBasisMat b t r s = b t (finProdFinEquiv (r, s)) := by rw [kernelBasisMat, matVec_apply]

/-- Extension-field matrix combination `W(α) = ∑ t, α t • K_t`
(`article_asiacrypt.tex:547-552`). -/
noncomputable def kernelMatrixCombo {a b ρ : ℕ}
    (K : Fin ρ → Matrix (Fin a) (Fin b) F) (α : Fin ρ → E) : Matrix (Fin a) (Fin b) E :=
  ∑ t : Fin ρ, α t • (K t).map (algebraMap F E)

@[simp] theorem kernelMatrixCombo_apply {a b ρ : ℕ} (K : Fin ρ → Matrix (Fin a) (Fin b) F)
    (α : Fin ρ → E) (r : Fin a) (s : Fin b) :
    kernelMatrixCombo K α r s = ∑ t : Fin ρ, α t * algebraMap F E (K t r s) := by
  simp [kernelMatrixCombo, Matrix.sum_apply, smul_eq_mul]

/-- Bijective `E`-linear parameterization `(Fin ρ → E) ≃ₗ[E] ker_E(A(V))`
(`article_asiacrypt.tex:547-552`). -/
noncomputable def kerSystemParamEquiv {m n k ℓ₁ ℓ₂ ρ : ℕ}
    {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F}
    {V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F}
    (b : Module.Basis (Fin ρ) F (kerSystemF c V)) : (Fin ρ → E) ≃ₗ[E] kerSystemE (E := E) c V :=
  (Finsupp.linearEquivFunOnFinite E E (Fin ρ)).symm.trans
    ((b.baseChange E).repr.symm.trans (kerSystemTensorEquiv c V))

@[simp] theorem kerSystemParamEquiv_apply {m n k ℓ₁ ℓ₂ ρ : ℕ}
    {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F}
    {V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F}
    (b : Module.Basis (Fin ρ) F (kerSystemF c V)) (α : Fin ρ → E) :
    (kerSystemParamEquiv (E := E) b α : Fin ((k + 1) * (m + ℓ₁)) → E) =
      vecMat (k + 1) (m + ℓ₁) (kernelMatrixCombo (kernelBasisMat (fun t ↦ (b t).1)) α) := by
  ext col
  have hrepr : (b.baseChange E).repr.symm ((Finsupp.linearEquivFunOnFinite E E (Fin ρ)).symm α) =
      ∑ t : Fin ρ, α t • (1 ⊗ₜ[F] b t) := by
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [Module.Basis.baseChange_apply]; rfl
  simp only [kerSystemParamEquiv, LinearEquiv.trans_apply, hrepr, map_sum, Submodule.coe_sum,
    Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul,
    kerSystemTensorEquiv_apply_tmul, one_mul, vecMat_def, kernelMatrixCombo_apply]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [kernelBasisMat_apply, finProdFinEquiv.apply_symm_apply]

/-- Unique `W(α)` representation of elements in `kerSystemE c V`
(`article_asiacrypt.tex:547-552`). -/
theorem mem_kerSystemE_iff_existsUnique_kernelMatrixCombo {m n k ℓ₁ ℓ₂ ρ : ℕ}
    {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F}
    {V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F}
    (b : Module.Basis (Fin ρ) F (kerSystemF c V)) (w : Fin ((k + 1) * (m + ℓ₁)) → E) :
    w ∈ kerSystemE (E := E) c V ↔
      ∃! α : Fin ρ → E,
        matVec (k + 1) (m + ℓ₁) w = kernelMatrixCombo (kernelBasisMat (fun t ↦ (b t).1)) α := by
  constructor
  · intro hw
    refine ⟨(kerSystemParamEquiv (E := E) b).symm ⟨w, hw⟩, ?_, fun α hα ↦
      (kerSystemParamEquiv (E := E) b).eq_symm_apply.mpr
        (Subtype.ext (by rw [kerSystemParamEquiv_apply, ← hα, vecMat_matVec]))⟩
    have happly := congrArg Subtype.val ((kerSystemParamEquiv (E := E) b).apply_symm_apply ⟨w, hw⟩)
    rw [kerSystemParamEquiv_apply] at happly
    exact (congrArg (matVec (k + 1) (m + ℓ₁)) happly).symm.trans (matVec_vecMat _ _ _)
  · rintro ⟨α, hα, -⟩
    rw [show w = (kerSystemParamEquiv (E := E) b α : Fin ((k + 1) * (m + ℓ₁)) → E) by
      rw [kerSystemParamEquiv_apply, ← hα, vecMat_matVec]]
    exact (kerSystemParamEquiv (E := E) b α).2

end KernelScalarExtension

section RankOneAndMinors

/-- The `2 × 2` minor `W r₁ c₁ * W r₂ c₂ - W r₁ c₂ * W r₂ c₁`
(`article_asiacrypt.tex:560-566`). -/
def twoByTwoMinor {K μ ν : Type*} [CommRing K] (W : Matrix μ ν K) (r₁ r₂ : μ) (c₁ c₂ : ν) : K :=
  W r₁ c₁ * W r₂ c₂ - W r₁ c₂ * W r₂ c₁

@[simp] theorem twoByTwoMinor_def {K μ ν : Type*} [CommRing K] (W : Matrix μ ν K)
    (r₁ r₂ : μ) (c₁ c₂ : ν) :
    twoByTwoMinor W r₁ r₂ c₁ c₂ = W r₁ c₁ * W r₂ c₂ - W r₁ c₂ * W r₂ c₁ := by rfl

theorem twoByTwoMinor_self_row {K μ ν : Type*} [CommRing K] (W : Matrix μ ν K) (r : μ)
    (c₁ c₂ : ν) : twoByTwoMinor W r r c₁ c₂ = 0 := by simp [mul_comm]

theorem twoByTwoMinor_self_col {K μ ν : Type*} [CommRing K] (W : Matrix μ ν K) (r₁ r₂ : μ)
    (c : ν) : twoByTwoMinor W r₁ r₂ c c = 0 := by simp

theorem twoByTwoMinor_swap_row {K μ ν : Type*} [CommRing K] (W : Matrix μ ν K)
    (r₁ r₂ : μ) (c₁ c₂ : ν) :
    twoByTwoMinor W r₂ r₁ c₁ c₂ = -twoByTwoMinor W r₁ r₂ c₁ c₂ := by simp; ring

theorem twoByTwoMinor_swap_col {K μ ν : Type*} [CommRing K] (W : Matrix μ ν K)
    (r₁ r₂ : μ) (c₁ c₂ : ν) :
    twoByTwoMinor W r₁ r₂ c₂ c₁ = -twoByTwoMinor W r₁ r₂ c₁ c₂ := by simp

private lemma one_le_rank_of_ne_zero {K μ ν : Type*} [Field K] [Fintype ν]
    {W : Matrix μ ν K} (hW : W ≠ 0) : 1 ≤ W.rank := by
  by_contra hlt; have hr0 : W.rank = 0 := by omega
  apply hW; ext r c; classical
  have hcol : W.mulVec (Pi.single c (1 : K)) = 0 :=
    (Submodule.mem_bot K).mp ((Submodule.finrank_eq_zero.mp hr0) ▸ ⟨Pi.single c (1 : K), rfl⟩)
  simpa [Matrix.mulVec_single] using congrFun hcol r

private lemma vecMulVec_of_pivot {K μ ν : Type*} [Field K] {W : Matrix μ ν K} {r₀ : μ} {c₀ : ν}
    (hr₀c₀ : W r₀ c₀ ≠ 0) (hmin : ∀ r₁ r₂ c₁ c₂, twoByTwoMinor W r₁ r₂ c₁ c₂ = 0) :
    Matrix.vecMulVec (fun r ↦ W r c₀ / W r₀ c₀) (fun c ↦ W r₀ c) = W := by
  ext r c; rw [Matrix.vecMulVec_apply]
  have hm := sub_eq_zero.mp (hmin r₀ r c₀ c)
  calc (W r c₀ / W r₀ c₀) * W r₀ c = (W r₀ c * W r c₀) / W r₀ c₀ := by ring
    _ = (W r₀ c₀ * W r c) / W r₀ c₀ := by rw [← hm]
    _ = W r c := mul_div_cancel_left₀ _ hr₀c₀

/-- Matrix over a field has rank `≤ 1` iff all `2 × 2` minors vanish
(`article_asiacrypt.tex:560-566`). -/
theorem rank_le_one_iff_twoByTwoMinor_eq_zero {K μ ν : Type*} [Field K] [Fintype ν]
    (W : Matrix μ ν K) : W.rank ≤ 1 ↔ ∀ r₁ r₂ c₁ c₂, twoByTwoMinor W r₁ r₂ c₁ c₂ = 0 := by
  classical
  constructor
  · intro hr r₁ r₂ c₁ c₂
    by_cases h0 : W = 0
    · simp [h0]
    · obtain ⟨c₀, hc₀⟩ : ∃ c₀, W.col c₀ ≠ 0 := by
        by_contra h; push Not at h; exact h0 (Matrix.ext fun r c ↦ congrFun (h c) r)
      have hsub_le : Submodule.span K {W.col c₀} ≤ Submodule.span K (Set.range W.col) :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨c₀, rfl⟩))
      have _ : Module.Finite K (Submodule.span K (Set.range W.col)) :=
        Module.Finite.span_of_finite K (Set.finite_range _)
      have hfin₁ : Module.finrank K (Submodule.span K {W.col c₀}) = 1 := finrank_span_singleton hc₀
      have hfin_sp : Module.finrank K (Submodule.span K (Set.range W.col)) = 1 := le_antisymm
        (by rwa [← Matrix.rank_eq_finrank_span_cols]) (hfin₁ ▸ Submodule.finrank_mono hsub_le)
      have heq_sp := Submodule.eq_of_le_of_finrank_eq hsub_le (hfin₁.trans hfin_sp.symm)
      choose a ha using fun c ↦ Submodule.mem_span_singleton.mp
        (heq_sp ▸ Submodule.subset_span (Set.mem_range_self c))
      have hW : ∀ r c, W r c = a c * W r c₀ := fun r c ↦ by
        simpa [Matrix.col, smul_eq_mul] using (congrFun (ha c) r).symm
      rw [twoByTwoMinor_def, hW r₁ c₁, hW r₂ c₂, hW r₁ c₂, hW r₂ c₁]; ring
  · intro hmin
    by_cases h0 : W = 0
    · simp [h0, Matrix.rank_zero]
    · obtain ⟨r₀, c₀, hr₀c₀⟩ : ∃ r₀ c₀, W r₀ c₀ ≠ 0 := by
        by_contra h; push Not at h; exact h0 (Matrix.ext h)
      rw [← vecMulVec_of_pivot hr₀c₀ hmin]; exact Matrix.rank_vecMulVec_le _ _

/-- Strict-index `2 × 2` minor criterion (`article_asiacrypt.tex:560-566`). -/
theorem rank_le_one_iff_twoByTwoMinor_lt {K : Type*} [Field K] {a b : ℕ}
    (W : Matrix (Fin a) (Fin b) K) : W.rank ≤ 1 ↔
      ∀ r₁ r₂ : Fin a, r₁ < r₂ → ∀ c₁ c₂ : Fin b, c₁ < c₂ → twoByTwoMinor W r₁ r₂ c₁ c₂ = 0 := by
  rw [rank_le_one_iff_twoByTwoMinor_eq_zero]
  refine ⟨fun h r₁ r₂ _ c₁ c₂ _ ↦ h r₁ r₂ c₁ c₂, fun h r₁ r₂ c₁ c₂ ↦ ?_⟩
  rcases lt_trichotomy r₁ r₂ with hr | rfl | hr <;> rcases lt_trichotomy c₁ c₂ with hc | rfl | hc
  · exact h r₁ r₂ hr c₁ c₂ hc
  · exact twoByTwoMinor_self_col W r₁ r₂ c₁
  · rw [← neg_neg (twoByTwoMinor W r₁ r₂ c₁ c₂), ← twoByTwoMinor_swap_col,
      h r₁ r₂ hr c₂ c₁ hc, neg_zero]
  · exact twoByTwoMinor_self_row W r₁ c₁ c₂
  · exact twoByTwoMinor_self_row W r₁ c₁ c₁
  · exact twoByTwoMinor_self_row W r₁ c₁ c₂
  · rw [← neg_neg (twoByTwoMinor W r₁ r₂ c₁ c₂), ← twoByTwoMinor_swap_row,
      h r₂ r₁ hr c₁ c₂ hc, neg_zero]
  · exact twoByTwoMinor_self_col W r₁ r₂ c₁
  · rw [← neg_neg (twoByTwoMinor W r₁ r₂ c₁ c₂), ← twoByTwoMinor_swap_row,
      twoByTwoMinor_swap_col, h r₂ r₁ hr c₂ c₁ hc, neg_zero, neg_zero]

private lemma card_lt_pairs (a : ℕ) :
    Fintype.card {p : Fin a × Fin a // p.1 < p.2} = Nat.choose a 2 := by
  classical
  induction a with
  | zero => simp
  | succ a ih =>
    let e : {p : Fin (a + 1) × Fin (a + 1) // p.1 < p.2} ≃
        {p : Fin a × Fin a // p.1 < p.2} ⊕ Fin a :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦ if h : j.1 < a then
          Sum.inl ⟨⟨⟨i.1, by change i.1 < j.1 at hij; omega⟩, ⟨j.1, h⟩⟩, hij⟩
          else Sum.inr ⟨i.1, by have := j.isLt; change i.1 < j.1 at hij; omega⟩
        invFun := Sum.elim (fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨⟨i.castSucc, j.castSucc⟩, hij⟩)
          (fun i ↦ ⟨⟨i.castSucc, Fin.last a⟩, i.isLt⟩)
        left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
          by_cases h : j.1 < a; · simp [h]
          · have hj : j = Fin.last a := Fin.ext (by simp [Fin.val_last]; have := j.isLt; omega)
            simp [hj]
        right_inv := fun x ↦ by cases x with | inl p => simp [p.1.2.isLt] | inr i => simp }
    rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin, Nat.choose_succ_succ,
      Nat.choose_one_right, add_comm]

/-- Exact count `C(a, 2) * C(b, 2)` of strict `2 × 2` minor equations
(`article_asiacrypt.tex:560-566`). -/
theorem card_strict_minor_pairs (a b : ℕ) :
    Fintype.card ({p : Fin a × Fin a // p.1 < p.2} × {q : Fin b × Fin b // q.1 < q.2}) =
      Nat.choose a 2 * Nat.choose b 2 := by rw [Fintype.card_prod, card_lt_pairs, card_lt_pairs]

/-- Rank-1 matrix characterization `W.rank = 1 ↔ ∃ h u, h ≠ 0 ∧ u ≠ 0 ∧ W = vecMulVec h u`
(`article_asiacrypt.tex:553-568, 815-818`). -/
theorem rank_eq_one_iff_vecMulVec {K μ ν : Type*} [Field K] [Fintype ν] (W : Matrix μ ν K) :
    W.rank = 1 ↔ ∃ (h : μ → K) (u : ν → K), h ≠ 0 ∧ u ≠ 0 ∧ W = Matrix.vecMulVec h u := by
  constructor
  · intro hr
    have hne : W ≠ 0 := fun h0 ↦ Nat.zero_ne_one (by simp [h0, Matrix.rank_zero] at hr)
    obtain ⟨r₀, c₀, hr₀c₀⟩ : ∃ r₀ c₀, W r₀ c₀ ≠ 0 := by
      by_contra h; push Not at h; exact hne (Matrix.ext h)
    refine ⟨fun r ↦ W r c₀ / W r₀ c₀, fun c ↦ W r₀ c, fun h0 ↦ ?_,
      fun u0 ↦ hr₀c₀ (congrFun u0 c₀),
      (vecMulVec_of_pivot hr₀c₀ ((rank_le_one_iff_twoByTwoMinor_eq_zero W).mp hr.le)).symm⟩
    have := congrFun h0 r₀; simp [div_self hr₀c₀] at this
  · rintro ⟨h, u, hh, hu, rfl⟩
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hh; obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hu
    have hne : Matrix.vecMulVec h u ≠ 0 := fun h0 ↦
      mul_ne_zero hr₀ hc₀ (by simpa [Matrix.vecMulVec_apply] using congrFun (congrFun h0 r₀) c₀)
    exact le_antisymm (Matrix.rank_vecMulVec_le h u) (one_le_rank_of_ne_zero hne)

/-- Homogeneous quadratic `2 × 2` minor polynomial of `W(α)`
(`article_asiacrypt.tex:560-566`). -/
noncomputable def minorPoly {F : Type*} [CommRing F] {a b ρ : ℕ}
    (K : Fin ρ → Matrix (Fin a) (Fin b) F) (r₁ r₂ : Fin a) (c₁ c₂ : Fin b) :
    MvPolynomial (Fin ρ) F :=
  (∑ t : Fin ρ, MvPolynomial.C (K t r₁ c₁) * MvPolynomial.X t) *
    (∑ t : Fin ρ, MvPolynomial.C (K t r₂ c₂) * MvPolynomial.X t) -
  (∑ t : Fin ρ, MvPolynomial.C (K t r₁ c₂) * MvPolynomial.X t) *
    (∑ t : Fin ρ, MvPolynomial.C (K t r₂ c₁) * MvPolynomial.X t)

@[simp] theorem aeval_minorPoly {F E : Type*} [Field F] [Field E] [Algebra F E] {a b ρ : ℕ}
    (K : Fin ρ → Matrix (Fin a) (Fin b) F) (α : Fin ρ → E) (r₁ r₂ : Fin a) (c₁ c₂ : Fin b) :
    MvPolynomial.aeval α (minorPoly K r₁ r₂ c₁ c₂) =
      twoByTwoMinor (kernelMatrixCombo K α) r₁ r₂ c₁ c₂ := by
  simp [minorPoly, twoByTwoMinor_def, mul_comm]

/-- Coordinate embedding `Fin (ρ - 1) ↪ Fin ρ` omitting index `t₀`
(`article_asiacrypt.tex:595-598`). -/
def chartEmb {ρ : ℕ} (t₀ : Fin ρ) : Fin (ρ - 1) ↪ Fin ρ where
  toFun i := ⟨if i.1 < t₀.1 then i.1 else i.1 + 1, by
    have := i.isLt; have := t₀.isLt; split_ifs <;> omega⟩
  inj' i j h := by ext; simp only [Fin.ext_iff] at h; split_ifs at h <;> omega

private lemma chartEmb_val {ρ : ℕ} (t₀ : Fin ρ) (i : Fin (ρ - 1)) :
    (chartEmb t₀ i).1 = if i.1 < t₀.1 then i.1 else i.1 + 1 := rfl

@[simp] theorem chartEmb_ne {ρ : ℕ} (t₀ : Fin ρ) (i : Fin (ρ - 1)) : chartEmb t₀ i ≠ t₀ := by
  intro h; have hv := congrArg Fin.val h; rw [chartEmb_val] at hv; split_ifs at hv <;> omega

/-- Insert chart value `v` at coordinate `t₀` into `p : Fin (ρ - 1) → α`
(`article_asiacrypt.tex:595-598`). -/
def insertChart {α : Type*} {ρ : ℕ} (t₀ : Fin ρ) (v : α) (p : Fin (ρ - 1) → α) : Fin ρ → α :=
  fun t ↦ if h : t = t₀ then v else p ⟨if t.1 < t₀.1 then t.1 else t.1 - 1, by
    have ht : t.1 ≠ t₀.1 := fun he ↦ h (Fin.ext he)
    have := t.isLt; have := t₀.isLt; split_ifs <;> omega⟩

@[simp] theorem insertChart_apply_same {α : Type*} {ρ : ℕ} (t₀ : Fin ρ) (v : α)
    (p : Fin (ρ - 1) → α) : insertChart t₀ v p t₀ = v := by simp [insertChart]

@[simp] theorem insertChart_apply_chartEmb {α : Type*} {ρ : ℕ} (t₀ : Fin ρ) (v : α)
    (p : Fin (ρ - 1) → α) (i : Fin (ρ - 1)) : insertChart t₀ v p (chartEmb t₀ i) = p i := by
  simp only [insertChart, chartEmb_ne, ↓reduceDIte]
  congr 1; ext; dsimp only; rw [chartEmb_val]; split_ifs <;> omega

theorem insertChart_map {α β : Type*} {ρ : ℕ} (g : α → β) (t₀ : Fin ρ) (v : α)
    (p : Fin (ρ - 1) → α) :
    (fun t ↦ g (insertChart t₀ v p t)) = insertChart t₀ (g v) (g ∘ p) := by
  ext t; simp only [insertChart]; split_ifs <;> rfl

/-- Specialization homomorphism setting coordinate `t₀` to `1`
(`article_asiacrypt.tex:595-598`). -/
noncomputable def chartSubst (F : Type*) [CommSemiring F] {ρ : ℕ} (t₀ : Fin ρ) :
    MvPolynomial (Fin ρ) F →ₐ[F] MvPolynomial (Fin (ρ - 1)) F :=
  MvPolynomial.aeval (insertChart t₀ (1 : MvPolynomial (Fin (ρ - 1)) F) MvPolynomial.X)

@[simp] theorem aeval_chartSubst {F E : Type*} [CommSemiring F] [CommRing E] [Algebra F E] {ρ : ℕ}
    (t₀ : Fin ρ) (p : Fin (ρ - 1) → E) (f : MvPolynomial (Fin ρ) F) :
    MvPolynomial.aeval p (chartSubst F t₀ f) = MvPolynomial.aeval (insertChart t₀ (1 : E) p) f := by
  have h : (MvPolynomial.aeval p).comp (chartSubst F t₀) =
      MvPolynomial.aeval (insertChart t₀ (1 : E) p) := by
    apply MvPolynomial.algHom_ext; intro t
    rw [AlgHom.comp_apply, chartSubst, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    simpa [Function.comp_def] using congrFun (insertChart_map (MvPolynomial.aeval p) t₀
      (1 : MvPolynomial (Fin (ρ - 1)) F) MvPolynomial.X) t
  exact DFunLike.congr_fun h f

/-- Affine chart `2 × 2` minor polynomial obtained by setting `α[t₀] = 1`
(`article_asiacrypt.tex:595-610`). -/
noncomputable def affineMinorPoly {F : Type*} [CommRing F] {a b ρ : ℕ}
    (K : Fin ρ → Matrix (Fin a) (Fin b) F) (t₀ : Fin ρ) (r₁ r₂ : Fin a) (c₁ c₂ : Fin b) :
    MvPolynomial (Fin (ρ - 1)) F := chartSubst F t₀ (minorPoly K r₁ r₂ c₁ c₂)

@[simp] theorem aeval_affineMinorPoly {F E : Type*} [Field F] [Field E] [Algebra F E] {a b ρ : ℕ}
    (K : Fin ρ → Matrix (Fin a) (Fin b) F) (t₀ : Fin ρ) (p : Fin (ρ - 1) → E)
    (r₁ r₂ : Fin a) (c₁ c₂ : Fin b) :
    MvPolynomial.aeval p (affineMinorPoly K t₀ r₁ r₂ c₁ c₂) =
      twoByTwoMinor (kernelMatrixCombo K (insertChart t₀ (1 : E) p)) r₁ r₂ c₁ c₂ := by
  rw [affineMinorPoly, aeval_chartSubst, aeval_minorPoly]

/-- Affine ideal `I ⊆ F[α₁, ..., α_{ρ-1}]` generated by the `2 × 2` minors on chart `t₀ = 1`
(`article_asiacrypt.tex:602-610`). -/
noncomputable def affineMinorIdeal {F : Type*} [CommRing F] {a b ρ : ℕ}
    (K : Fin ρ → Matrix (Fin a) (Fin b) F) (t₀ : Fin ρ) : Ideal (MvPolynomial (Fin (ρ - 1)) F) :=
  Ideal.span (Set.range fun q : Fin a × Fin a × Fin b × Fin b ↦
    affineMinorPoly K t₀ q.1 q.2.1 q.2.2.1 q.2.2.2)

/-- Zero-locus points of `affineMinorIdeal K t₀` correspond to rank `≤ 1` chart matrices
(`article_asiacrypt.tex:560-610`). -/
theorem mem_zeroLocus_affineMinorIdeal_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {a b ρ : ℕ} (K : Fin ρ → Matrix (Fin a) (Fin b) F) (t₀ : Fin ρ) (p : Fin (ρ - 1) → E) :
    p ∈ MvPolynomial.zeroLocus E (affineMinorIdeal K t₀) ↔
      (kernelMatrixCombo K (insertChart t₀ (1 : E) p)).rank ≤ 1 := by
  rw [affineMinorIdeal, MvPolynomial.zeroLocus_span, rank_le_one_iff_twoByTwoMinor_eq_zero]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_range, Prod.forall, aeval_affineMinorPoly]

/-- When `K` is `F`-linearly independent, every `E`-zero of `affineMinorIdeal K t₀` yields rank `1`
(`article_asiacrypt.tex:553-610`). -/
theorem rank_kernelMatrixCombo_eq_one_of_mem_zeroLocus {F E : Type*} [Field F] [Field E]
    [Algebra F E] {a b ρ : ℕ} {K : Fin ρ → Matrix (Fin a) (Fin b) F}
    (hK : LinearIndependent F K) {t₀ : Fin ρ} {p : Fin (ρ - 1) → E}
    (hp : p ∈ MvPolynomial.zeroLocus E (affineMinorIdeal K t₀)) :
    (kernelMatrixCombo K (insertChart t₀ (1 : E) p)).rank = 1 := by
  have hle := (mem_zeroLocus_affineMinorIdeal_iff K t₀ p).mp hp
  have hK_E : LinearIndependent E (fun t ↦ vecMat a b ((K t).map (algebraMap F E))) := by
    have hK_E' := (linearIndependent_algebraMap_comp_iff (R := F) (S := E)
      (v := fun t ↦ vecMat a b (K t))).mpr (hK.map' (vecMat a b).toLinearMap (LinearEquiv.ker _))
    convert hK_E' using 1
    ext t idx; rw [Function.comp_apply, vecMat_def, vecMat_def, Matrix.map_apply]
  have hne : kernelMatrixCombo K (insertChart t₀ (1 : E) p) ≠ 0 := fun h0 ↦ by
    have hsum : ∑ t : Fin ρ, insertChart t₀ (1 : E) p t •
        vecMat a b ((K t).map (algebraMap F E)) = 0 := by
      have h0' := congrArg (vecMat a b) h0; rw [kernelMatrixCombo, map_sum, map_zero] at h0'
      simpa [map_smul] using h0'
    simpa using Fintype.linearIndependent_iff.mp hK_E (insertChart t₀ (1 : E) p) hsum t₀
  exact le_antisymm hle (one_le_rank_of_ne_zero hne)

end RankOneAndMinors

section Phase3Extraction

/-- **Macaulay Quotient-Dimension Conjecture** (`conj:dim_ker_m`, `article_asiacrypt.tex:602-610`):
on the affine chart `t₀`, `F[α₁, ..., α_{ρ-1}] / I` is finite-dimensional of `F`-dimension `m`. -/
def DimKerMConjecture {F : Type*} [Field F] {a b ρ : ℕ} (m : ℕ)
    (K : Fin ρ → Matrix (Fin a) (Fin b) F) (t₀ : Fin ρ) : Prop :=
  FiniteDimensional F (MvPolynomial (Fin (ρ - 1)) F ⧸ affineMinorIdeal K t₀) ∧
    Module.finrank F (MvPolynomial (Fin (ρ - 1)) F ⧸ affineMinorIdeal K t₀) = m

theorem dimKerMConjecture_def {F : Type*} [Field F] {a b ρ : ℕ} (m : ℕ)
    (K : Fin ρ → Matrix (Fin a) (Fin b) F) (t₀ : Fin ρ) :
    DimKerMConjecture m K t₀ ↔
      FiniteDimensional F (MvPolynomial (Fin (ρ - 1)) F ⧸ affineMinorIdeal K t₀) ∧
        Module.finrank F (MvPolynomial (Fin (ρ - 1)) F ⧸ affineMinorIdeal K t₀) = m := Iff.rfl

theorem DimKerMConjecture.finiteDimensional {F : Type*} [Field F] {a b ρ m : ℕ}
    {K : Fin ρ → Matrix (Fin a) (Fin b) F} {t₀ : Fin ρ} (hdim : DimKerMConjecture m K t₀) :
    FiniteDimensional F (MvPolynomial (Fin (ρ - 1)) F ⧸ affineMinorIdeal K t₀) := hdim.1

theorem DimKerMConjecture.finrank_eq {F : Type*} [Field F] {a b ρ m : ℕ}
    {K : Fin ρ → Matrix (Fin a) (Fin b) F} {t₀ : Fin ρ} (hdim : DimKerMConjecture m K t₀) :
    Module.finrank F (MvPolynomial (Fin (ρ - 1)) F ⧸ affineMinorIdeal K t₀) = m := hdim.2

section FrobeniusStability

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]

/-- Base-field matrix multiplication commutes with entrywise Frobenius
(`article_asiacrypt.tex:619-622`). -/
theorem map_algebraMap_mulVec_frobPowVec {μ ν : Type*} [Fintype ν] (A : Matrix μ ν F)
    (i : ℕ) (w : ν → E) :
    (A.map (algebraMap F E)) *ᵥ frobPowVec F i w =
      frobPowVec F i ((A.map (algebraMap F E)) *ᵥ w) := by
  ext r; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, frobPowVec_def, map_sum, map_mul]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [(FiniteField.frobeniusAlgHom F E ^ i).commutes (A r s)]

/-- Frobenius commutation for `systemMatrix c V` (`article_asiacrypt.tex:619-622`). -/
theorem systemMatrix_frobPowVec {m n k ℓ₁ ℓ₂ : ℕ}
    (c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) (i : ℕ) (w : Fin ((k + 1) * (m + ℓ₁)) → E) :
    ((systemMatrix c V).map (algebraMap F E)) *ᵥ frobPowVec F i w =
      frobPowVec F i (((systemMatrix c V).map (algebraMap F E)) *ᵥ w) :=
  map_algebraMap_mulVec_frobPowVec (systemMatrix c V) i w

/-- `kerSystemE c V` is stable under `frobPowVec F i` (`article_asiacrypt.tex:623`). -/
theorem kerSystemE_frobPow_mem {m n k ℓ₁ ℓ₂ : ℕ}
    {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F}
    {V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F} {i : ℕ}
    {w : Fin ((k + 1) * (m + ℓ₁)) → E} (hw : w ∈ kerSystemE (E := E) c V) :
    frobPowVec F i w ∈ kerSystemE (E := E) c V := by
  rw [mem_kerSystemE_iff, systemMatrix_frobPowVec, (mem_kerSystemE_iff).mp hw]; ext r; simp

theorem kernelMatrixCombo_frobPowVec {a b ρ : ℕ}
    (K : Fin ρ → Matrix (Fin a) (Fin b) F) (i : ℕ) (α : Fin ρ → E) :
    frobPowMat F i (kernelMatrixCombo K α) = kernelMatrixCombo K (frobPowVec F i α) := by
  ext r s
  simp only [frobPowMat_def, Matrix.map_apply, kernelMatrixCombo_apply, map_sum, map_mul,
    frobPowVec_def]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [(FiniteField.frobeniusAlgHom F E ^ i).commutes (K t r s)]

/-- Any `F`-ideal zero locus in `E^σ` is stable under `frobPowVec F i`. -/
theorem mem_zeroLocus_frobPowVec {σ : Type*} (I : Ideal (MvPolynomial σ F)) (i : ℕ)
    {p : σ → E} (hp : p ∈ MvPolynomial.zeroLocus E I) :
    frobPowVec F i p ∈ MvPolynomial.zeroLocus E I := by
  intro f hf
  have hcomp : MvPolynomial.aeval (frobPowVec F i p) =
      (FiniteField.frobeniusAlgHom F E ^ i : E →ₐ[F] E).comp (MvPolynomial.aeval p) := by
    ext s; simp [frobPowVec_def]
  rw [hcomp, AlgHom.comp_apply, hp f hf, map_zero]

/-- Frobenius stability of `zeroLocus E (affineMinorIdeal K t₀)`
(`article_asiacrypt.tex:623-635`). -/
theorem zeroLocus_affineMinorIdeal_frobPow {a b ρ : ℕ}
    (K : Fin ρ → Matrix (Fin a) (Fin b) F) (t₀ : Fin ρ) (i : ℕ)
    {p : Fin (ρ - 1) → E} (hp : p ∈ MvPolynomial.zeroLocus E (affineMinorIdeal K t₀)) :
    frobPowVec F i p ∈ MvPolynomial.zeroLocus E (affineMinorIdeal K t₀) :=
  mem_zeroLocus_frobPowVec (affineMinorIdeal K t₀) i hp

end FrobeniusStability

section FinitenessAndEigenvalue

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- **Theorem 1 (Finiteness Theorem)** (`theo:finiteness`, `article_asiacrypt.tex:639-652`):
for a field `F`, algebraically closed extension `Kbar / F`, and polynomials
`f : Fin s → MvPolynomial (Fin n) F`, the common zero set over `Kbar` is finite if and only if
`F[x₁, ..., xₙ] ⧸ ⟨f₁, ..., fₛ⟩` is finite-dimensional over `F`. -/
theorem finiteness_theorem {Kbar : Type*} [Field Kbar] [IsAlgClosed Kbar] [Algebra F Kbar]
    {n s : ℕ} (f : Fin s → MvPolynomial (Fin n) F) :
    {x : Fin n → Kbar | ∀ i : Fin s, MvPolynomial.aeval x (f i) = 0}.Finite ↔
      FiniteDimensional F (MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range f)) := by
  have hset : {x : Fin n → Kbar | ∀ i : Fin s, MvPolynomial.aeval x (f i) = 0} =
      {x : Fin n → Kbar | ∀ p ∈ Set.range f, MvPolynomial.aeval x p = 0} := by
    ext x
    exact ⟨fun hx _ ⟨i, hi⟩ ↦ hi ▸ hx i, fun hx i ↦ hx (f i) ⟨i, rfl⟩⟩
  rw [hset]
  exact (MvPolynomial.finiteDimensional_quotient_span_iff_finite_zeroLocus
    (K := Kbar) (Set.range f)).symm

/-- **Theorem 1 (Finiteness Theorem, ideal form)** (`theo:finiteness`,
`article_asiacrypt.tex:639-652`): for any ideal `I ⊆ F[σ]` (`σ` finite) and algebraically closed
extension `Kbar / F`, `zeroLocus Kbar I` is finite if and only if `F[σ] ⧸ I` is
finite-dimensional over `F`. -/
theorem finiteness_theorem_ideal {Kbar σ : Type*} [Field Kbar] [IsAlgClosed Kbar]
    [Algebra F Kbar] [Finite σ] (I : Ideal (MvPolynomial σ F)) :
    (MvPolynomial.zeroLocus Kbar I).Finite ↔ FiniteDimensional F (MvPolynomial σ F ⧸ I) :=
  (MvPolynomial.finiteDimensional_quotient_iff_finite_zeroLocus (K := Kbar) I).symm

/-- **Theorem 2 (Eigenvalue Theorem)** (`theo:ETbasic`, `article_asiacrypt.tex:654-661`):
for a finite-dimensional quotient `A = F[x₁, ..., xₙ] ⧸ ⟨g₁, ..., gₛ⟩` and any algebraically
closed extension `Kbar / F`, the eigenvalues of the base-changed multiplication map `M_f` in
`Kbar` are precisely the evaluations `aeval x f` at common zeros `x` of `g` over `Kbar`. -/
theorem eigenvalue_theorem {Kbar : Type*} [Field Kbar] [IsAlgClosed Kbar] [Algebra F Kbar]
    {n s : ℕ} (g : Fin s → MvPolynomial (Fin n) F)
    [FiniteDimensional F (MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range g))]
    (f : MvPolynomial (Fin n) F) (lam : Kbar) :
    Module.End.HasEigenvalue
        ((Algebra.lmul F (MvPolynomial (Fin n) F ⧸ Ideal.span (Set.range g))
          (Ideal.Quotient.mk (Ideal.span (Set.range g)) f)).baseChange Kbar) lam ↔
      ∃ x ∈ {x : Fin n → Kbar | ∀ i : Fin s, MvPolynomial.aeval x (g i) = 0},
        MvPolynomial.aeval x f = lam := by
  have hset : MvPolynomial.zeroLocus Kbar (Ideal.span (Set.range g)) =
      {x : Fin n → Kbar | ∀ i : Fin s, MvPolynomial.aeval x (g i) = 0} := by
    rw [MvPolynomial.zeroLocus_span]
    ext x
    exact ⟨fun hx i ↦ hx (g i) ⟨i, rfl⟩, fun hx _ ⟨i, hi⟩ ↦ hi ▸ hx i⟩
  rw [MvPolynomial.hasEigenvalue_baseChange_lmul_iff (K := Kbar) (Ideal.span (Set.range g)) f lam,
    hset]

/-- **Theorem 2 (Eigenvalue Theorem, ideal form)** (`theo:ETbasic`,
`article_asiacrypt.tex:654-661`): for any ideal `I ⊆ F[σ]` (`σ` finite) with
`FiniteDimensional F (F[σ] ⧸ I)` and any algebraically closed extension `Kbar / F`, the
eigenvalues of the base-changed multiplication map `M_f` in `Kbar` are precisely the evaluations
`aeval x f` at points `x ∈ zeroLocus Kbar I`. -/
theorem eigenvalue_theorem_ideal {Kbar σ : Type*} [Field Kbar] [IsAlgClosed Kbar]
    [Algebra F Kbar] [Finite σ] (I : Ideal (MvPolynomial σ F))
    [FiniteDimensional F (MvPolynomial σ F ⧸ I)] (f : MvPolynomial σ F) (lam : Kbar) :
    Module.End.HasEigenvalue
        ((Algebra.lmul F (MvPolynomial σ F ⧸ I) (Ideal.Quotient.mk I f)).baseChange Kbar) lam ↔
      ∃ x ∈ MvPolynomial.zeroLocus Kbar I, MvPolynomial.aeval x f = lam :=
  MvPolynomial.hasEigenvalue_baseChange_lmul_iff (K := Kbar) I f lam

/-- Under `DimKerMConjecture m K t₀`, the quotient algebra is finite-dimensional. -/
theorem finiteDimensional_quotient_affineMinorIdeal {a b ρ m : ℕ}
    {K : Fin ρ → Matrix (Fin a) (Fin b) F} {t₀ : Fin ρ}
    (hdim : DimKerMConjecture m K t₀) :
    FiniteDimensional F (MvPolynomial (Fin (ρ - 1)) F ⧸ affineMinorIdeal K t₀) :=
  hdim.1

/-- Specialization of `finiteness_theorem_ideal` (`theo:finiteness`,
`article_asiacrypt.tex:639-652, 664-676`) to `affineMinorIdeal K t₀`: under
`DimKerMConjecture m K t₀`, `zeroLocus Kbar (affineMinorIdeal K t₀)` is finite over any
algebraically closed `Kbar / F`. -/
theorem finite_zeroLocus_affineMinorIdeal {Kbar : Type*} [Field Kbar] [IsAlgClosed Kbar]
    [Algebra F Kbar] {a b ρ m : ℕ} {K : Fin ρ → Matrix (Fin a) (Fin b) F} {t₀ : Fin ρ}
    (hdim : DimKerMConjecture m K t₀) :
    (MvPolynomial.zeroLocus Kbar (affineMinorIdeal K t₀)).Finite :=
  (finiteness_theorem_ideal (Kbar := Kbar) (affineMinorIdeal K t₀)).mpr hdim.1

private lemma hasEigenvalue_baseChange_lmul_of_transpose {Kbar σ : Type*} [Field Kbar]
    [Algebra F Kbar] {m : ℕ} (I : Ideal (MvPolynomial σ F))
    (b : Module.Basis (Fin m) F (MvPolynomial σ F ⧸ I)) (f : MvPolynomial σ F) {lam : Kbar}
    {v : Fin m → Kbar} (hv_ne : v ≠ 0)
    (hv_eig : ((LinearMap.toMatrix b b (Algebra.lmul F (MvPolynomial σ F ⧸ I)
      (Ideal.Quotient.mk I f))).map (algebraMap F Kbar))ᵀ *ᵥ v = lam • v) :
    Module.End.HasEigenvalue
      ((Algebra.lmul F (MvPolynomial σ F ⧸ I) (Ideal.Quotient.mk I f)).baseChange Kbar) lam := by
  classical
  let Ms := Algebra.lmul F (MvPolynomial σ F ⧸ I) (Ideal.Quotient.mk I f)
  let Af := LinearMap.toMatrix b b Ms; let AK := Af.map (algebraMap F Kbar)
  have hmul0 : (AKᵀ - lam • (1 : Matrix (Fin m) (Fin m) Kbar)) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_eig, sub_self]
  have hdet : (AK - lam • (1 : Matrix (Fin m) (Fin m) Kbar)).det = 0 := by
    rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
    exact (Matrix.exists_mulVec_eq_zero_iff).mp ⟨v, hv_ne, hmul0⟩
  obtain ⟨u, hu_ne, hu_mul⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
  have hu_eig : AK *ᵥ u = lam • u :=
    sub_eq_zero.mp (by rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hu_mul)
  let z : Kbar ⊗[F] (MvPolynomial σ F ⧸ I) := ∑ j : Fin m, u j • ((1 : Kbar) ⊗ₜ b j)
  have hz_ne : z ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu_ne; intro hz0
    exact hj₀ (Fintype.linearIndependent_iff.mp (b.baseChange Kbar).linearIndependent u
      (by simpa [z, Module.Basis.baseChange_apply] using hz0) j₀)
  have hMb : ∀ j : Fin m, Ms (b j) = ∑ i : Fin m, Af i j • b i := fun j ↦ by
    conv_lhs => rw [← b.sum_repr (Ms (b j))]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [Af]; rw [LinearMap.toMatrix_apply]
  have hz_eig : (Ms.baseChange Kbar) z = lam • z := calc
    (Ms.baseChange Kbar) z
        = ∑ j : Fin m, u j • ((1 : Kbar) ⊗ₜ Ms (b j)) := by simp [z, map_sum, map_smul]
    _ = ∑ j : Fin m, u j • ∑ i : Fin m, algebraMap F Kbar (Af i j) • ((1 : Kbar) ⊗ₜ b i) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [hMb j, TensorProduct.tmul_sum]
          exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
            rw [TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul])
    _ = ∑ i : Fin m, (AK *ᵥ u) i • ((1 : Kbar) ⊗ₜ b i) := by
        simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_smul]; congr 1; simp [AK, Matrix.mulVec, dotProduct, mul_comm]
    _ = lam • z := by
        simp only [hu_eig, Pi.smul_apply, smul_eq_mul, z, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ (smul_smul _ _ _).symm
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hz_eig, hz_ne⟩

/-- **Eigenvalue extraction and coordinate recovery** (`article_asiacrypt.tex:654-692`):
under `DimKerMConjecture m K t₀`, `m` distinct eigenvalues `lam` of `M_{X s}ᵀ` with
eigenvectors `w` over `E` recover `m` distinct zeros `p j ∈ zeroLocus E (affineMinorIdeal K t₀)`. -/
theorem exists_zeroLocus_of_distinct_eigenvalues {a b0 ρ m : ℕ}
    (K : Fin ρ → Matrix (Fin a) (Fin b0) F) (t₀ : Fin ρ)
    (hdim : DimKerMConjecture m K t₀)
    (b : Module.Basis (Fin m) F (MvPolynomial (Fin (ρ - 1)) F ⧸ affineMinorIdeal K t₀))
    (s : Fin (ρ - 1)) {lam : Fin m → E} (hlam_inj : Function.Injective lam)
    {w : Fin m → (Fin m → E)}
    (hw : ∀ j : Fin m, w j ≠ 0 ∧
      ((LinearMap.toMatrix b b (Algebra.lmul F _
        (Ideal.Quotient.mk (affineMinorIdeal K t₀) (MvPolynomial.X s)))).map
          (algebraMap F E))ᵀ *ᵥ w j = lam j • w j) :
    ∃ p : Fin m → (Fin (ρ - 1) → E), Function.Injective p ∧
      (∀ j : Fin m, p j ∈ MvPolynomial.zeroLocus E (affineMinorIdeal K t₀) ∧ p j s = lam j ∧
        (kernelMatrixCombo K (insertChart t₀ (1 : E) (p j))).rank ≤ 1) := by
  classical
  let I := affineMinorIdeal K t₀; let A := MvPolynomial (Fin (ρ - 1)) F ⧸ I
  let _ : FiniteDimensional F A := hdim.1
  let Kbar := AlgebraicClosure E
  let Xs : MvPolynomial (Fin (ρ - 1)) F := MvPolynomial.X s
  let Af := LinearMap.toMatrix b b (Algebra.lmul F A (Ideal.Quotient.mk I Xs))
  let AfK := Af.map (algebraMap F Kbar)
  have hmap_eig : ∀ j : Fin m, AfKᵀ *ᵥ (algebraMap E Kbar ∘ w j) =
      algebraMap E Kbar (lam j) • (algebraMap E Kbar ∘ w j) := fun j ↦ by
    ext i; have hi := congrArg (algebraMap E Kbar) (congrFun (hw j).2 i)
    dsimp only [AfK, Af, Xs]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
      ← IsScalarTower.algebraMap_apply F E Kbar] at hi ⊢
    exact hi
  have hwK_ne : ∀ j : Fin m, (algebraMap E Kbar ∘ w j) ≠ 0 := fun j h0 ↦
    (hw j).1 (funext fun i ↦ (algebraMap E Kbar).injective (by simpa using congrFun h0 i))
  have hex_x : ∀ j : Fin m, ∃ x ∈ MvPolynomial.zeroLocus Kbar I,
      MvPolynomial.aeval x Xs = algebraMap E Kbar (lam j) := fun j ↦
    (MvPolynomial.hasEigenvalue_baseChange_lmul_iff (K := Kbar) I Xs
      (algebraMap E Kbar (lam j))).mp
      (hasEigenvalue_baseChange_lmul_of_transpose I b Xs (hwK_ne j) (hmap_eig j))
  choose x hx_mem hx_s using hex_x
  have hlamK_inj : Function.Injective (algebraMap E Kbar ∘ lam) :=
    (algebraMap E Kbar).injective.comp hlam_inj
  let TK : Module.End Kbar (Fin m → Kbar) := Matrix.mulVecLin AfKᵀ
  have hwK_li : LinearIndependent Kbar (fun j ↦ algebraMap E Kbar ∘ w j) :=
    Module.End.eigenvectors_linearIndependent' TK (algebraMap E Kbar ∘ lam) hlamK_inj
      (fun j ↦ algebraMap E Kbar ∘ w j) fun j ↦
      ⟨Module.End.mem_eigenspace_iff.mpr (hmap_eig j), hwK_ne j⟩
  have hwK_span : Submodule.span Kbar (Set.range (fun j ↦ algebraMap E Kbar ∘ w j)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hwK_li, Module.finrank_pi])
  have hev_vec : ∀ j : Fin m,
      (fun i ↦ (MvPolynomial.algHomQuotientEquivZeroLocus (K := Kbar) (I := I)).symm
        ⟨x j, hx_mem j⟩ (b i)) = MvPolynomial.basisEvalVec I b (hx_mem j) := fun j ↦ by
    let ev := (MvPolynomial.algHomQuotientEquivZeroLocus (K := Kbar) (I := I)).symm
      ⟨x j, hx_mem j⟩
    refine MvPolynomial.eq_evalVec_of_eigenvector_transpose I b Xs (hx_mem j) rfl hlamK_inj
      (fun r ↦ ⟨algebraMap E Kbar ∘ w r, hwK_ne r, hmap_eig r⟩) ?_ ?_
    · ext l
      rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      have hcol : Algebra.lmul F A (Ideal.Quotient.mk I Xs) (b l) =
          ∑ i : Fin m, Af i l • b i := by
        conv_lhs => rw [← b.sum_repr (Algebra.lmul F A (Ideal.Quotient.mk I Xs) (b l))]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [Af]; rw [LinearMap.toMatrix_apply]
      have hev_col := congrArg ev hcol
      have hlhs : ev (Algebra.lmul F A (Ideal.Quotient.mk I Xs) (b l)) =
          MvPolynomial.aeval (x j) Xs * ev (b l) := by
        change ev (Ideal.Quotient.mk I Xs * b l) = _
        rw [map_mul]
        rfl
      rw [hlhs, map_sum] at hev_col
      rw [hev_col]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.transpose_apply, Matrix.map_apply, map_smul, Algebra.smul_def]
    · have h1 := congrArg ev (b.sum_repr 1).symm
      rw [map_one, map_sum] at h1
      rw [h1]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Algebra.smul_def]
  let normC : Fin m → E := fun j ↦ ∑ i : Fin m, algebraMap F E (b.repr 1 i) * w j i
  have hnormC_ne : ∀ j : Fin m, normC j ≠ 0 := fun j hj0 ↦ by
    obtain ⟨_, hvx_eig⟩ := MvPolynomial.eigenvector_transpose_toMatrix_lmul I b Xs (hx_mem j)
    let vx := MvPolynomial.basisEvalVec I b (hx_mem j)
    have hvx_mem : vx ∈ Submodule.span Kbar (Set.range (fun j ↦ algebraMap E Kbar ∘ w j)) :=
      hwK_span ▸ Submodule.mem_top
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun Kbar).mp hvx_mem
    have hdiff0 : ∑ r : Fin m, (d r * (algebraMap E Kbar (lam r) -
        MvPolynomial.aeval (x j) Xs)) • (algebraMap E Kbar ∘ w r) = 0 := by
      have h1 : TK vx = MvPolynomial.aeval (x j) Xs • vx := hvx_eig
      rw [← hd, map_sum, Finset.smul_sum] at h1
      have h2 : ∑ r : Fin m, d r • (algebraMap E Kbar (lam r) • (algebraMap E Kbar ∘ w r)) =
          ∑ r : Fin m, d r • (MvPolynomial.aeval (x j) Xs • (algebraMap E Kbar ∘ w r)) :=
        (Finset.sum_congr rfl fun r _ ↦ by
          rw [map_smul, Matrix.mulVecLin_apply, hmap_eig r]).symm.trans
          (h1.trans (Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _))
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, smul_smul, ← sub_smul, mul_sub]
    have hd_coeff := Fintype.linearIndependent_iff.mp hwK_li _ hdiff0
    have hvx_eq : vx = d j • (algebraMap E Kbar ∘ w j) := by
      rw [← hd, Finset.sum_eq_single j (fun r _ hr ↦ by
          have hne : algebraMap E Kbar (lam r) - MvPolynomial.aeval (x j) Xs ≠ 0 := by
            rw [hx_s j, sub_ne_zero]; exact fun h ↦ hr (hlamK_inj h)
          simp [(mul_eq_zero.mp (hd_coeff r)).resolve_right hne])
        (fun hm ↦ (hm (Finset.mem_univ j)).elim)]
    have hvx_norm : ∑ i : Fin m, algebraMap F Kbar (b.repr 1 i) * vx i = 1 := by
      let ev := (MvPolynomial.algHomQuotientEquivZeroLocus (K := Kbar) (I := I)).symm
        ⟨x j, hx_mem j⟩
      have h1 := congrArg ev (b.sum_repr 1).symm; rw [map_one, map_sum] at h1; rw [h1]
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [vx]; rw [← hev_vec j, map_smul, Algebra.smul_def]
    have hzero : ∑ i : Fin m, algebraMap F Kbar (b.repr 1 i) * vx i = 0 := by
      rw [hvx_eq]
      calc ∑ i : Fin m, algebraMap F Kbar (b.repr 1 i) * (d j * algebraMap E Kbar (w j i))
          = d j * algebraMap E Kbar (normC j) := by
            simp only [normC, map_sum, map_mul, Finset.mul_sum,
              ← IsScalarTower.algebraMap_apply F E Kbar]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by rw [hj0, map_zero, mul_zero]
    exact one_ne_zero (hvx_norm.symm.trans hzero)
  let v : Fin m → (Fin m → E) := fun j ↦ (normC j)⁻¹ • w j
  have hv_eq : ∀ j : Fin m, algebraMap E Kbar ∘ v j = MvPolynomial.basisEvalVec I b (hx_mem j) :=
    fun j ↦ MvPolynomial.eq_evalVec_of_eigenvector_transpose I b Xs (hx_mem j)
      rfl hlamK_inj (fun r ↦ ⟨algebraMap E Kbar ∘ w r, hwK_ne r, hmap_eig r⟩)
      (by
        ext i; have hvj := congrArg (algebraMap E Kbar) (congrFun (hw j).2 i)
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
          Function.comp_apply, v, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_inv₀,
          ← IsScalarTower.algebraMap_apply F E Kbar] at hvj ⊢
        simp_rw [mul_left_comm _ ((algebraMap E Kbar (normC j))⁻¹), ← Finset.mul_sum]
        rw [hvj, hx_s j])
      (by
        calc ∑ i : Fin m, algebraMap F Kbar (b.repr 1 i) * (algebraMap E Kbar ∘ v j) i
            = algebraMap E Kbar ((normC j)⁻¹ * normC j) := by
              simp only [normC, v, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul,
                map_inv₀, map_sum, Finset.mul_sum, ← IsScalarTower.algebraMap_apply F E Kbar]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 1 := by rw [inv_mul_cancel₀ (hnormC_ne j), map_one])
  let p : Fin m → (Fin (ρ - 1) → E) := fun j t ↦
    ∑ i : Fin m, algebraMap F E (b.repr (Ideal.Quotient.mk I (MvPolynomial.X t)) i) * v j i
  have hp_map : ∀ j : Fin m, algebraMap E Kbar ∘ p j = x j := fun j ↦ by
    ext t
    let ev := (MvPolynomial.algHomQuotientEquivZeroLocus (K := Kbar) (I := I)).symm ⟨x j, hx_mem j⟩
    have hrep := congrArg ev (b.sum_repr (Ideal.Quotient.mk I (MvPolynomial.X t))).symm
    have hev_t : ev (Ideal.Quotient.mk I (MvPolynomial.X t)) = x j t := by simp [ev]
    rw [hev_t, map_sum] at hrep; rw [Function.comp_apply, hrep]; simp only [p, map_sum, map_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← IsScalarTower.algebraMap_apply F E Kbar, map_smul, Algebra.smul_def]
      change algebraMap F Kbar _ * (algebraMap E Kbar ∘ v j) i = _
      rw [congrFun (hv_eq j) i, ← congrFun (hev_vec j) i]
  have hp_zero : ∀ j : Fin m, p j ∈ MvPolynomial.zeroLocus E I := fun j g hg ↦
    (algebraMap E Kbar).injective <| by
      have hcomp : (IsScalarTower.toAlgHom F E Kbar).comp (MvPolynomial.aeval (p j)) =
          MvPolynomial.aeval (algebraMap E Kbar ∘ p j) := by
        apply MvPolynomial.algHom_ext; intro t; simp
      simpa [hp_map j, hx_mem j g hg] using DFunLike.congr_fun hcomp g
  have hp_s : ∀ j : Fin m, p j s = lam j := fun j ↦ (algebraMap E Kbar).injective <|
    (congrFun (hp_map j) s).trans (by simpa [Xs] using hx_s j)
  refine ⟨p, fun j₁ j₂ h12 ↦ hlam_inj (by rw [← hp_s j₁, ← hp_s j₂, h12]),
    fun j ↦ ⟨hp_zero j, hp_s j, (mem_zeroLocus_affineMinorIdeal_iff K t₀ (p j)).mp (hp_zero j)⟩⟩

end FinitenessAndEigenvalue

section FGLMAffineReduction

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- FGLM degree-1 affine parameterization `p = α₀ + ∑ i, c i • αBasis i`
(`remark:fglm`, `article_asiacrypt.tex:701-718`). -/
noncomputable def affineParam {n d : ℕ} (α₀ : Fin n → F) (αBasis : Fin d → (Fin n → F))
    (c : Fin d → E) : Fin n → E :=
  fun t ↦ algebraMap F E (α₀ t) + ∑ i : Fin d, c i * algebraMap F E (αBasis i t)

@[simp] theorem affineParam_apply {n d : ℕ} (α₀ : Fin n → F) (αBasis : Fin d → (Fin n → F))
    (c : Fin d → E) (t : Fin n) : affineParam (E := E) α₀ αBasis c t =
      algebraMap F E (α₀ t) + ∑ i : Fin d, c i * algebraMap F E (αBasis i t) := by rfl

/-- Polynomial substitution `X t ↦ α₀ t + ∑ i, αBasis i t * X i` into `d` FGLM parameters. -/
noncomputable def fglmSubst {n d : ℕ} (α₀ : Fin n → F) (αBasis : Fin d → (Fin n → F)) :
    MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin d) F := MvPolynomial.aeval fun t ↦
  MvPolynomial.C (α₀ t) + ∑ i : Fin d, MvPolynomial.C (αBasis i t) * MvPolynomial.X i

@[simp] theorem aeval_fglmSubst {n d : ℕ} (α₀ : Fin n → F) (αBasis : Fin d → (Fin n → F))
    (c : Fin d → E) (f : MvPolynomial (Fin n) F) : MvPolynomial.aeval c (fglmSubst α₀ αBasis f) =
      MvPolynomial.aeval (affineParam (E := E) α₀ αBasis c) f := by
  have h : (MvPolynomial.aeval c).comp (fglmSubst α₀ αBasis) =
      MvPolynomial.aeval (affineParam (E := E) α₀ αBasis c) := by
    apply MvPolynomial.algHom_ext; intro t; simp [fglmSubst, mul_comm]
  exact DFunLike.congr_fun h f

/-- Residual FGLM quadratic ideal `J ⊆ F[c₁, ..., c_d]` (`article_asiacrypt.tex:712-718`). -/
noncomputable def fglmIdeal {a b ρ d : ℕ} (K : Fin ρ → Matrix (Fin a) (Fin b) F) (t₀ : Fin ρ)
    (α₀ : Fin (ρ - 1) → F) (αBasis : Fin d → (Fin (ρ - 1) → F)) : Ideal (MvPolynomial (Fin d) F) :=
  (affineMinorIdeal K t₀).map (fglmSubst α₀ αBasis).toRingHom

theorem mem_zeroLocus_fglmIdeal_iff {a b ρ d : ℕ} (K : Fin ρ → Matrix (Fin a) (Fin b) F)
    (t₀ : Fin ρ) (α₀ : Fin (ρ - 1) → F) (αBasis : Fin d → (Fin (ρ - 1) → F)) (c : Fin d → E) :
    c ∈ MvPolynomial.zeroLocus E (fglmIdeal K t₀ α₀ αBasis) ↔
      affineParam (E := E) α₀ αBasis c ∈ MvPolynomial.zeroLocus E (affineMinorIdeal K t₀) := by
  rw [fglmIdeal]; constructor
  · intro hc f hf
    simpa only [aeval_fglmSubst] using hc (fglmSubst α₀ αBasis f) (Ideal.mem_map_of_mem _ hf)
  · intro hp g hg
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
      (fun r u _ hu ↦ by rw [smul_eq_mul, map_mul, hu, mul_zero]) hg
    rintro _ ⟨f, hf, rfl⟩
    change MvPolynomial.aeval c (fglmSubst α₀ αBasis f) = 0
    simpa only [aeval_fglmSubst] using hp f hf

/-- Evaluation of affine-linear polynomials `(a₀, a) ↦ a₀ + ∑ t, a t * X t` in `F[α] ⧸ I`. -/
noncomputable def degreeOneMap {n : ℕ} (I : Ideal (MvPolynomial (Fin n) F)) :
    (F × (Fin n → F)) →ₗ[F] (MvPolynomial (Fin n) F ⧸ I) where
  toFun p := Ideal.Quotient.mk I
    (MvPolynomial.C p.1 + ∑ t : Fin n, MvPolynomial.C (p.2 t) * MvPolynomial.X t)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib,
      ← Ideal.Quotient.mkₐ_eq_mk F I]; abel
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Pi.smul_apply, map_mul,
      ← Ideal.Quotient.mkₐ_eq_mk F I, RingHom.id_apply]
    rw [← map_smul (Ideal.Quotient.mkₐ F I)]; congr 1
    simp only [← MvPolynomial.smul_eq_C_mul, smul_add, Finset.smul_sum, smul_mul_assoc]

/-- Rank of degree-1 Macaulay relations `(ρ - 1) - (m - 1)` under `DimKerMConjecture`
(`remark:fglm`, `article_asiacrypt.tex:703-707`). -/
theorem finrank_ker_degreeOneMap_of_surjective {a b ρ m : ℕ}
    {K : Fin ρ → Matrix (Fin a) (Fin b) F} {t₀ : Fin ρ} (hm_pos : 0 < m)
    (hdim : DimKerMConjecture m K t₀)
    (hsurj : Function.Surjective (degreeOneMap (affineMinorIdeal K t₀))) :
    m ≤ ρ ∧
      Module.finrank F (LinearMap.ker (degreeOneMap (affineMinorIdeal K t₀))) =
        (ρ - 1) - (m - 1) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (degreeOneMap (affineMinorIdeal K t₀))
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hdim.2, Module.finrank_prod,
    Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hrn
  have hρ : 1 ≤ ρ := Nat.zero_lt_of_lt t₀.isLt; omega

/-- FGLM affine reduction (`remark:fglm`, `article_asiacrypt.tex:701-718`): under
`DimKerMConjecture` and degree-1 spanning, every zero in `zeroLocus E (affineMinorIdeal K t₀)`
lies in an `(m - 1)`-dimensional affine family `affineParam α₀ αBasis c` with `F`-coefficients
and `F`-linearly independent directions. -/
theorem exists_affineParam_of_degreeOneMap {a b ρ m : ℕ}
    (K : Fin ρ → Matrix (Fin a) (Fin b) F) (t₀ : Fin ρ) (hm_pos : 0 < m)
    (hdim : DimKerMConjecture m K t₀)
    (hsurj : Function.Surjective (degreeOneMap (affineMinorIdeal K t₀))) :
    ∃ (α₀ : Fin (ρ - 1) → F) (αBasis : Fin (m - 1) → (Fin (ρ - 1) → F)),
      LinearIndependent F αBasis ∧ ∀ p ∈ MvPolynomial.zeroLocus E (affineMinorIdeal K t₀),
        ∃! c : Fin (m - 1) → E, p = affineParam (E := E) α₀ αBasis c := by
  classical
  let I := affineMinorIdeal K t₀; let L := LinearMap.ker (degreeOneMap I)
  obtain ⟨hmρ, hker_dim⟩ := finrank_ker_degreeOneMap_of_surjective hm_pos hdim hsurj
  have hρ : 1 ≤ ρ := Nat.zero_lt_of_lt t₀.isLt
  have h1_notMem : ((1 : F), (0 : Fin (ρ - 1) → F)) ∉ L := fun hmem ↦ by
    have hmk : (Ideal.Quotient.mk I 1 : MvPolynomial (Fin (ρ - 1)) F ⧸ I) = 0 := by
      simpa [L, degreeOneMap, LinearMap.mem_ker] using hmem
    have _ : Nontrivial (MvPolynomial (Fin (ρ - 1)) F ⧸ I) :=
      Module.nontrivial_of_finrank_pos (hdim.2 ▸ hm_pos)
    rw [map_one] at hmk; exact one_ne_zero hmk
  let proj : (F × (Fin (ρ - 1) → F)) →ₗ[F] (Fin (ρ - 1) → F) :=
    LinearMap.snd F F (Fin (ρ - 1) → F)
  have hproj_inj : Function.Injective (proj.domRestrict L) := by
    rw [injective_iff_map_eq_zero]; rintro ⟨⟨a₀, v⟩, hv⟩ h0
    have hv0 : v = 0 := h0; subst hv0
    by_cases ha0 : a₀ = 0
    · subst ha0; rfl
    · exfalso; exact h1_notMem (by simpa [ha0] using L.smul_mem a₀⁻¹ hv)
  let S := LinearMap.range (proj.domRestrict L)
  let eqL : L ≃ₗ[F] S := LinearEquiv.ofInjective (proj.domRestrict L) hproj_inj
  have hS_dim : Module.finrank F S = (ρ - 1) - (m - 1) := by rw [← eqL.finrank_eq]; exact hker_dim
  obtain ⟨G, hG⟩ := LinearMap.exists_extend
    ((-LinearMap.fst F F (Fin (ρ - 1) → F)).comp (L.subtype.comp eqL.symm.toLinearMap))
  let α₀ : Fin (ρ - 1) → F := fun t ↦ G (Pi.single t 1)
  have hα₀_rel : ∀ p ∈ L, p.1 + ∑ t : Fin (ρ - 1), p.2 t * α₀ t = 0 := fun p hp ↦ by
    have hpS : proj.domRestrict L ⟨p, hp⟩ ∈ S := LinearMap.mem_range_self _ _
    have hG_val : G p.2 = -p.1 := by
      have h1 := congrArg (fun f ↦ f ⟨p.2, hpS⟩) hG
      change G p.2 = -((eqL.symm ⟨p.2, hpS⟩ : L).1.1) at h1
      rwa [show eqL.symm ⟨p.2, hpS⟩ = ⟨p, hp⟩ from eqL.symm_apply_apply ⟨p, hp⟩] at h1
    have hsum_p : p.2 = ∑ t : Fin (ρ - 1), p.2 t • Pi.single (M := fun _ ↦ F) t (1 : F) := by
      ext t; simp [Finset.sum_apply, Pi.single_apply]
    have hGp : G p.2 = ∑ t : Fin (ρ - 1), p.2 t * α₀ t := by
      conv_lhs => rw [hsum_p, map_sum]; simp [α₀, smul_eq_mul]
    rw [← hGp, hG_val, add_neg_cancel]
  let bs := Module.finBasisOfFinrankEq F S hS_dim
  let B : Matrix (Fin ((ρ - 1) - (m - 1))) (Fin (ρ - 1)) F := Matrix.of fun j t ↦ (bs j).1 t
  have hB_li : LinearIndependent F B.row := by
    change LinearIndependent F (fun j ↦ (bs j).1)
    exact bs.linearIndependent.map' S.subtype (Submodule.ker_subtype _)
  have hB_rank : B.rank = (ρ - 1) - (m - 1) := by rw [hB_li.rank_matrix, Fintype.card_fin]
  have hkerF : Module.finrank F (LinearMap.ker B.mulVecLin) = m - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change B.rank + Module.finrank F (LinearMap.ker B.mulVecLin) = ρ - 1 at hrn
    rw [hB_rank] at hrn; omega
  let bf := Module.finBasisOfFinrankEq F (LinearMap.ker B.mulVecLin) hkerF
  let αBasis : Fin (m - 1) → (Fin (ρ - 1) → F) := fun i ↦ (bf i).1
  have hα_li : LinearIndependent F αBasis :=
    bf.linearIndependent.map' (LinearMap.ker B.mulVecLin).subtype (Submodule.ker_subtype _)
  have hαE_li : LinearIndependent E (fun i ↦ algebraMap F E ∘ αBasis i) :=
    (linearIndependent_algebraMap_comp_iff (R := F) (S := E) (v := αBasis)).mpr hα_li
  have hαE_mem : ∀ i : Fin (m - 1),
      (algebraMap F E ∘ αBasis i) ∈ LinearMap.ker (B.map (algebraMap F E)).mulVecLin := fun i ↦ by
    rw [LinearMap.mem_ker]; ext j; rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    simp_rw [Matrix.map_apply, Function.comp_apply, ← map_mul, ← map_sum]
    rw [show ∑ t, B j t * αBasis i t = 0 from congrFun (bf i).2 j, map_zero]; rfl
  have hkerE : Module.finrank E (LinearMap.ker (B.map (algebraMap F E)).mulVecLin) = m - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (B.map (algebraMap F E)).mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hrn
    change (B.map (algebraMap F E)).rank + _ = ρ - 1 at hrn
    rw [RankMetric.rank_map_ringHom, hB_rank] at hrn; omega
  have hspanE : Submodule.span E (Set.range (fun i ↦ (⟨algebraMap F E ∘ αBasis i, hαE_mem i⟩ :
      LinearMap.ker (B.map (algebraMap F E)).mulVecLin))) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hli' : LinearIndependent E (fun i ↦ (⟨algebraMap F E ∘ αBasis i, hαE_mem i⟩ :
        LinearMap.ker (B.map (algebraMap F E)).mulVecLin)) := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hc' := congrArg Subtype.val hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero] at hc'
      exact Fintype.linearIndependent_iff.mp hαE_li c hc'
    rw [finrank_span_eq_card hli', Fintype.card_fin, hkerE]
  refine ⟨α₀, αBasis, hα_li, fun p hp ↦ ?_⟩
  have hdiff_ker : p - (fun t ↦ algebraMap F E (α₀ t)) ∈
      LinearMap.ker (B.map (algebraMap F E)).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext j
    obtain ⟨⟨⟨a₀, v⟩, hvL⟩, hv_eq⟩ := (bs j).2
    have hv_eq' : v = (bs j).1 := hv_eq; subst hv_eq'
    have hrel_p : algebraMap F E a₀ +
        ∑ t : Fin (ρ - 1), algebraMap F E ((bs j).1 t) * p t = 0 := by
      simpa using hp _ ((Ideal.Quotient.eq_zero_iff_mem).mp hvL)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, B, Matrix.of_apply, Pi.sub_apply,
      Pi.zero_apply]
    have hsub_sum : ∑ t, algebraMap F E ((bs j).1 t) * (p t - algebraMap F E (α₀ t)) =
        (algebraMap F E a₀ + ∑ t, algebraMap F E ((bs j).1 t) * p t) -
          algebraMap F E (a₀ + ∑ t, (bs j).1 t * α₀ t) := by
      simp only [mul_sub, Finset.sum_sub_distrib, map_add, map_sum, map_mul]; ring
    rw [hsub_sum, hrel_p, hα₀_rel (a₀, (bs j).1) hvL, map_zero, sub_zero]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp
    (hspanE ▸ Submodule.mem_top :
      (⟨p - (fun t ↦ algebraMap F E (α₀ t)), hdiff_ker⟩ :
        LinearMap.ker (B.map (algebraMap F E)).mulVecLin) ∈ Submodule.span E _)
  have hc_sum : ∑ i : Fin (m - 1), c i • (algebraMap F E ∘ αBasis i) =
      p - (fun t ↦ algebraMap F E (α₀ t)) := by
    simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hc
  refine ⟨c, ?_, fun c' hc' ↦ ?_⟩
  · ext t; have ht := congrFun hc_sum t
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
      Pi.sub_apply] at ht
    rw [affineParam_apply, ht]; ring
  · have hdiff0 : ∑ i : Fin (m - 1), (c' i - c i) • (algebraMap F E ∘ αBasis i) = 0 := by
      ext t; have h1 := congrFun hc' t; have h2 := congrFun hc_sum t
      simp only [affineParam_apply, Finset.sum_apply, Pi.smul_apply, Function.comp_apply,
        smul_eq_mul, Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr ((eq_sub_of_add_eq' h1.symm).trans h2.symm)
    ext i
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hαE_li (fun i ↦ c' i - c i) hdiff0 i)

end FGLMAffineReduction

section ConcreteWitnessF2

/-- Concrete `F₂` matrix basis family `K₀ 0 = I₂`, `K₀ 1 = [[0, 1], [1, 1]]` yielding
`W(a) = [[1, a], [a, a + 1]]`. -/
def toyBasisF2 : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | 0 => Matrix.of fun r c ↦ if r = c then 1 else 0
  | 1 => Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then 0 else 1

private lemma linearIndependent_toyBasisF2 : LinearIndependent (ZMod 2) toyBasisF2 := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h00 := congrFun (congrFun hc 0) 0; have h01 := congrFun (congrFun hc 0) 1
  simp only [Fin.sum_univ_two, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, toyBasisF2,
    Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero,
    and_self, and_false, zero_add, Matrix.zero_apply] at h00 h01
  fin_cases i <;> assumption

private lemma affineMinorPoly_toyBasisF2_01 :
    affineMinorPoly toyBasisF2 0 0 1 0 1 =
      (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2 + MvPolynomial.X 0 + 1 := by
  have h1_ins : insertChart (0 : Fin 2) (1 : MvPolynomial (Fin 1) (ZMod 2)) MvPolynomial.X 1 =
      MvPolynomial.X 0 := by
    rw [← show chartEmb (0 : Fin 2) 0 = 1 from Fin.ext rfl, insertChart_apply_chartEmb]
  simp only [affineMinorPoly, minorPoly, chartSubst, Fin.sum_univ_two, toyBasisF2, Matrix.of_apply,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, map_zero, zero_mul, map_one, one_mul,
    MvPolynomial.aeval_X, insertChart_apply_same, h1_ins, and_self, and_false, false_and, zero_add,
    add_zero, map_sub, map_mul, map_add]
  have h2 : (2 : MvPolynomial (Fin 1) (ZMod 2)) = 0 := by
    simpa using CharP.cast_eq_zero (MvPolynomial (Fin 1) (ZMod 2)) 2
  have hneg : -(MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2 = MvPolynomial.X 0 ^ 2 :=
    neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, h2, zero_mul])
  rw [← pow_two, sub_eq_add_neg, hneg]; ring

private lemma affineMinorPoly_toyBasisF2_mem (r₁ r₂ c₁ c₂ : Fin 2) :
    affineMinorPoly toyBasisF2 0 r₁ r₂ c₁ c₂ ∈
      Ideal.span
        {(MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 + 1 : MvPolynomial (Fin 1) (ZMod 2))} := by
  let g : MvPolynomial (Fin 1) (ZMod 2) := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 + 1
  let S := Ideal.span {g}
  have hgen : affineMinorPoly toyBasisF2 0 0 1 0 1 ∈ S := by
    rw [affineMinorPoly_toyBasisF2_01]; exact Ideal.subset_span (Set.mem_singleton g)
  have hself_r : ∀ r x y, affineMinorPoly toyBasisF2 0 r r x y = 0 := fun r x y ↦ by
    simp only [affineMinorPoly, minorPoly, map_sub, map_mul]; ring
  have hself_c : ∀ x y c, affineMinorPoly toyBasisF2 0 x y c c = 0 := fun x y c ↦ by
    simp only [affineMinorPoly, minorPoly, map_sub, map_mul]; ring
  have hswap_r : ∀ x y z w, affineMinorPoly toyBasisF2 0 y x z w =
      -affineMinorPoly toyBasisF2 0 x y z w := fun x y z w ↦ by
    simp only [affineMinorPoly, minorPoly, map_sub, map_mul]; ring
  have hswap_c : ∀ x y z w, affineMinorPoly toyBasisF2 0 x y w z =
      -affineMinorPoly toyBasisF2 0 x y z w := fun x y z w ↦ by
    simp only [affineMinorPoly, minorPoly, map_sub, map_mul]; ring
  fin_cases r₁ <;> fin_cases r₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
    first | (rw [hself_r]; exact S.zero_mem) | (rw [hself_c]; exact S.zero_mem) | exact hgen |
      (rw [hswap_c]; exact S.neg_mem hgen) | (rw [hswap_r]; exact S.neg_mem hgen) |
      (rw [hswap_r, hswap_c]; exact S.neg_mem (S.neg_mem hgen))

/-- Unconditional concrete witness for `DimKerMConjecture`: `affineMinorIdeal toyBasisF2 0`
equals `⟨X 0 ^ 2 + X 0 + 1⟩` in `(ZMod 2)[X₀]`, so its quotient is finite-dimensional of
`ZMod 2`-dimension `2`. -/
theorem dimKerMConjecture_toyBasisF2 : DimKerMConjecture 2 toyBasisF2 0 := by
  let g : MvPolynomial (Fin 1) (ZMod 2) := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 + 1
  have hfinrank :
      Module.finrank (ZMod 2)
        (MvPolynomial (Fin (2 - 1)) (ZMod 2) ⧸ affineMinorIdeal toyBasisF2 0) = 2 := by
    rw [affineMinorIdeal]
    have hid : Ideal.span (Set.range fun q : Fin 2 × Fin 2 × Fin 2 × Fin 2 ↦
        affineMinorPoly toyBasisF2 0 q.1 q.2.1 q.2.2.1 q.2.2.2) = Ideal.span {g} := by
      refine le_antisymm (Ideal.span_le.mpr ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
      · rintro _ ⟨⟨r₁, r₂, c₁, c₂⟩, rfl⟩; exact affineMinorPoly_toyBasisF2_mem r₁ r₂ c₁ c₂
      · dsimp only [g]; rw [← affineMinorPoly_toyBasisF2_01]
        exact Ideal.subset_span ⟨(0, 1, 0, 1), rfl⟩
    rw [hid]
    let e : MvPolynomial (Fin 1) (ZMod 2) ≃ₐ[ZMod 2] Polynomial (ZMod 2) :=
      (MvPolynomial.finSuccEquiv (ZMod 2) 0).trans
        (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv (ZMod 2) (Fin 0)))
    have hid_map : (Ideal.span {g}).map e.toRingHom =
        Ideal.span {Polynomial.X ^ 2 + Polynomial.X + 1} := by
      rw [Ideal.map_span, Set.image_singleton]; simp [g, e, MvPolynomial.finSuccEquiv_X_zero]
    let qeqv := Ideal.quotientEquivAlg (Ideal.span {g})
      (Ideal.span {Polynomial.X ^ 2 + Polynomial.X + 1}) e hid_map.symm
    rw [qeqv.toLinearEquiv.finrank_eq, finrank_quotient_span_eq_natDegree]; compute_degree!
  exact ⟨Module.finite_of_finrank_pos (by omega), hfinrank⟩

/-- Concrete non-vacuity witness over `F = ZMod 2`, `E = GaloisField 2 2`: `toyBasisF2` is
`F₂`-linearly independent, satisfies `DimKerMConjecture 2 toyBasisF2 0`, and yields two distinct
Frobenius-conjugate rank-`1` solutions `[[1, ω], [ω, ω + 1]]`. -/
theorem exists_rankOne_witness_toyBasisF2 :
    LinearIndependent (ZMod 2) toyBasisF2 ∧ DimKerMConjecture 2 toyBasisF2 0 ∧
    ∃ ω : GaloisField 2 2, ω ^ 2 + ω + 1 = 0 ∧ ω ≠ ω ^ 2 ∧
      (kernelMatrixCombo (E := GaloisField 2 2) toyBasisF2 (insertChart 0 1 (fun _ ↦ ω))).rank = 1 ∧
      (kernelMatrixCombo (E := GaloisField 2 2) toyBasisF2
        (insertChart 0 1 (fun _ ↦ ω ^ 2))).rank = 1 := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card]; exact (GaloisField.card 2 2 (by decide)).trans (by decide)
  obtain ⟨ω, hω⟩ : ∃ ω : GaloisField 2 2, ω ≠ 0 ∧ ω ≠ 1 := by
    by_contra h; push Not at h
    have hle : Fintype.card (GaloisField 2 2) ≤ ({0, 1} : Finset (GaloisField 2 2)).card :=
      Finset.card_le_card fun x _ ↦ by by_cases hx : x = 0 <;> simp [hx, h x]
    have h2 : ({0, 1} : Finset (GaloisField 2 2)).card ≤ 2 := Finset.card_le_two; omega
  have hpow4 : ω ^ 4 = ω := by simpa [hcard] using FiniteField.pow_card ω
  have hfac : ω * (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
    calc ω * (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 4 - ω := by ring
      _ = 0 := by rw [hpow4, sub_self]
  have hroot : ω ^ 2 + ω + 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hω.1 (sub_ne_zero.mpr hω.2))
  have hne_sq : ω ≠ ω ^ 2 := fun h ↦ by
    rcases mul_eq_zero.mp (show ω * (ω - 1) = 0 by linear_combination -h) with h0 | h1
    · exact hω.1 h0
    · exact hω.2 (sub_eq_zero.mp h1)
  have hroot2 : (ω ^ 2) ^ 2 + ω ^ 2 + 1 = 0 := by
    calc (ω ^ 2) ^ 2 + ω ^ 2 + 1 = ω ^ 4 + ω ^ 2 + 1 := by ring
      _ = ω ^ 2 + ω + 1 := by rw [hpow4]; ring
      _ = 0 := hroot
  have h2 : (2 : GaloisField 2 2) = 0 := by simpa using CharP.cast_eq_zero (GaloisField 2 2) 2
  have hmem : ∀ a : GaloisField 2 2, a ^ 2 + a + 1 = 0 →
      (fun _ : Fin 1 ↦ a) ∈ MvPolynomial.zeroLocus (GaloisField 2 2)
        (affineMinorIdeal toyBasisF2 0) := fun a ha ↦ by
    rw [mem_zeroLocus_affineMinorIdeal_iff, rank_le_one_iff_twoByTwoMinor_lt]
    intro r₁ r₂ hr c₁ c₂ hc
    have : r₁ = 0 := Fin.ext (by omega); have : r₂ = 1 := Fin.ext (by omega)
    have : c₁ = 0 := Fin.ext (by omega); have : c₂ = 1 := Fin.ext (by omega)
    subst_vars
    have h1_ins : insertChart (0 : Fin 2) (1 : GaloisField 2 2) (fun _ : Fin 1 ↦ a) 1 = a := by
      rw [← show chartEmb (0 : Fin 2) 0 = 1 from Fin.ext rfl, insertChart_apply_chartEmb]
    simp only [twoByTwoMinor_def, kernelMatrixCombo_apply, Fin.sum_univ_two, toyBasisF2,
      Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, map_zero, mul_zero, map_one,
      mul_one, insertChart_apply_same, h1_ins, and_self, and_false, false_and, zero_add, add_zero]
    linear_combination ha - a ^ 2 * h2
  exact ⟨linearIndependent_toyBasisF2, dimKerMConjecture_toyBasisF2, ω, hroot, hne_sq,
    rank_kernelMatrixCombo_eq_one_of_mem_zeroLocus linearIndependent_toyBasisF2 (hmem ω hroot),
    rank_kernelMatrixCombo_eq_one_of_mem_zeroLocus linearIndependent_toyBasisF2 (hmem _ hroot2)⟩

end ConcreteWitnessF2

end Phase3Extraction

section Phase4Factorization

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Explicit rank-1 matrix factorization `(h, u)` anchored at nonzero pivot `(r₀, c₀)`
(`article_asiacrypt.tex:815-818`). -/
noncomputable def factorRankOneMatrix {K μ ν : Type*} [Field K] (W : Matrix μ ν K)
    (r₀ : μ) (c₀ : ν) : (μ → K) × (ν → K) := (fun r ↦ W r c₀ / W r₀ c₀, fun c ↦ W r₀ c)

@[simp] theorem factorRankOneMatrix_fst {K μ ν : Type*} [Field K] (W : Matrix μ ν K)
    (r₀ : μ) (c₀ : ν) (r : μ) : (factorRankOneMatrix W r₀ c₀).1 r = W r c₀ / W r₀ c₀ := by rfl

@[simp] theorem factorRankOneMatrix_snd {K μ ν : Type*} [Field K] (W : Matrix μ ν K)
    (r₀ : μ) (c₀ : ν) (c : ν) : (factorRankOneMatrix W r₀ c₀).2 c = W r₀ c := by rfl

/-- Correctness of `factorRankOneMatrix` when all `2 × 2` minors vanish and `W r₀ c₀ ≠ 0`
(`article_asiacrypt.tex:815-818`). -/
theorem vecMulVec_factorRankOneMatrix {K μ ν : Type*} [Field K] {W : Matrix μ ν K}
    {r₀ : μ} {c₀ : ν} (hr₀c₀ : W r₀ c₀ ≠ 0)
    (hmin : ∀ r₁ r₂ c₁ c₂, twoByTwoMinor W r₁ r₂ c₁ c₂ = 0) :
    Matrix.vecMulVec (factorRankOneMatrix W r₀ c₀).1 (factorRankOneMatrix W r₀ c₀).2 = W :=
  vecMulVec_of_pivot hr₀c₀ hmin

/-- Candidate row-compression matrix `U(u) ∈ F^{m × b}` (`article_asiacrypt.tex:819`). -/
noncomputable def rowCompOfVec {m b : ℕ} (γ : Module.Basis (Fin m) F E) (u : Fin b → E) :
    Matrix (Fin m) (Fin b) F := RankMetric.basisCoordMatrix γ u

@[simp] theorem rowCompOfVec_apply {m b : ℕ} (γ : Module.Basis (Fin m) F E) (u : Fin b → E)
    (r : Fin m) (s : Fin b) : rowCompOfVec γ u r s = γ.repr (u s) r := by
  rw [rowCompOfVec, RankMetric.basisCoordMatrix_apply]

@[simp] theorem colExpand_rowCompOfVec {m b : ℕ} (γ : Module.Basis (Fin m) F E) (u : Fin b → E) :
    colExpand γ (rowCompOfVec γ u) = u := by rw [rowCompOfVec, colExpand_basisCoordMatrix]

/-- Full-rank check (`article_asiacrypt.tex:820`): `U(u)` has rank `m` iff the entries of `u`
span `E`. -/
theorem rowCompOfVec_fullRank_iff {m b : ℕ} (γ : Module.Basis (Fin m) F E) (u : Fin b → E) :
    (rowCompOfVec γ u).rank = m ↔ Submodule.span F (Set.range u) = ⊤ := by
  have _ : FiniteDimensional F E := Module.Finite.of_basis γ
  have hm : Module.finrank F E = m := by rw [Module.finrank_eq_card_basis γ, Fintype.card_fin]
  rw [rowCompOfVec, RankMetric.rank_basisCoordMatrix, RankMetric.vectorRankWeight_def]
  exact ⟨fun hr ↦ Submodule.eq_top_of_finrank_eq (hr.trans hm.symm),
    fun htop ↦ by rw [htop, finrank_top, hm]⟩

/-- **End-to-end Phase 2 + Phase 4 soundness** (`article_asiacrypt.tex:547-568, 800-822`):
any nonzero kernel matrix `W = W(α) ∈ ker_E(A(V))` whose `2 × 2` minors vanish and whose right
factor `u` produces a full-rank `U = U(u)` recovers `U.rank = m` and a nonzero hyperplane normal
`h` annihilating `colExpand γ (U * M * V)` for every `M ∈ C`. -/
theorem phase2_phase4_soundness {m n k ℓ₁ ℓ₂ ρ : ℕ}
    {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)}
    {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F}
    (hC : C ≤ Submodule.span F (Set.range c))
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) (γ : Module.Basis (Fin m) F E)
    (K : Fin ρ → Matrix (Fin (k + 1)) (Fin (m + ℓ₁)) F) (α : Fin ρ → E)
    {r₀ : Fin (k + 1)} {c₀ : Fin (m + ℓ₁)}
    (hW_ker : vecMat (k + 1) (m + ℓ₁) (kernelMatrixCombo K α) ∈ kerSystemE (E := E) c V)
    (hW_nz : kernelMatrixCombo K α r₀ c₀ ≠ 0)
    (hW_minors : ∀ r₁ r₂ c₁ c₂, twoByTwoMinor (kernelMatrixCombo K α) r₁ r₂ c₁ c₂ = 0)
    (hU_rank : (rowCompOfVec γ (factorRankOneMatrix (kernelMatrixCombo K α) r₀ c₀).2).rank = m) :
    let h := (factorRankOneMatrix (kernelMatrixCombo K α) r₀ c₀).1
    let U := rowCompOfVec γ (factorRankOneMatrix (kernelMatrixCombo K α) r₀ c₀).2
    U.rank = m ∧ h ≠ 0 ∧ ∀ M ∈ C, h ⬝ᵥ colExpand γ (U * M * V) = 0 := by
  classical
  let W := kernelMatrixCombo K α; let h := (factorRankOneMatrix W r₀ c₀).1
  let U := rowCompOfVec γ (factorRankOneMatrix W r₀ c₀).2
  have hh_ne : h ≠ 0 := fun hh0 ↦ by
    have hr := congrFun hh0 r₀; simp only [h, factorRankOneMatrix_fst, Pi.zero_apply] at hr
    exact one_ne_zero ((div_self hW_nz).symm.trans hr)
  have hvec_eq : Matrix.vecMulVec h (colExpand γ U) = W := by
    simpa [U, colExpand_rowCompOfVec] using vecMulVec_factorRankOneMatrix hW_nz hW_minors
  have hci : ∀ i : Fin (m * k), h ⬝ᵥ colExpand γ (U * c i * V) = 0 :=
    (hyperplane_eq_systemMatrix_iff γ c U V h).mpr
      (by rw [hvec_eq]; exact (mem_kerSystemE_iff).mp hW_ker)
  refine ⟨hU_rank, hh_ne, fun M hM ↦ ?_⟩
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (hC hM)
  have hcomp : colExpand γ (U * M * V) = ∑ i : Fin (m * k), a i • colExpand γ (U * c i * V) := by
    rw [← ha, Matrix.mul_sum, Matrix.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, map_smul]
  rw [hcomp, dotProduct_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [← algebraMap_smul E (a i), dotProduct_smul, hci i, smul_zero]

/-- **End-to-end Phase 3 + Phase 4 soundness**: combining an affine zero `p` from Phase 3 with
a full-rank `U` check in Phase 4 recovers `U.rank = m` and `h ≠ 0` annihilating
`colExpand γ (U * M * V)` for all `M ∈ C`. -/
theorem phase3_phase4_soundness {m n k ℓ₁ ℓ₂ ρ : ℕ}
    {C : Submodule F (Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F)}
    {c : Fin (m * k) → Matrix (Fin (m + ℓ₁)) (Fin (n + ℓ₂)) F}
    (hC : C ≤ Submodule.span F (Set.range c))
    (V : Matrix (Fin (n + ℓ₂)) (Fin (k + 1)) F) (γ : Module.Basis (Fin m) F E)
    (b : Module.Basis (Fin ρ) F (kerSystemF c V)) {t₀ : Fin ρ} {p : Fin (ρ - 1) → E}
    (hp : p ∈ MvPolynomial.zeroLocus E (affineMinorIdeal (kernelBasisMat (fun t ↦ (b t).1)) t₀))
    {r₀ : Fin (k + 1)} {c₀ : Fin (m + ℓ₁)}
    (hW_nz : kernelMatrixCombo (kernelBasisMat (fun t ↦ (b t).1))
      (insertChart t₀ (1 : E) p) r₀ c₀ ≠ 0)
    (hU_rank : (rowCompOfVec γ (factorRankOneMatrix (kernelMatrixCombo
      (kernelBasisMat (fun t ↦ (b t).1)) (insertChart t₀ (1 : E) p)) r₀ c₀).2).rank = m) :
    let W := kernelMatrixCombo (kernelBasisMat (fun t ↦ (b t).1)) (insertChart t₀ (1 : E) p)
    let h := (factorRankOneMatrix W r₀ c₀).1
    let U := rowCompOfVec γ (factorRankOneMatrix W r₀ c₀).2
    U.rank = m ∧ h ≠ 0 ∧ ∀ M ∈ C, h ⬝ᵥ colExpand γ (U * M * V) = 0 := by
  let K := kernelBasisMat (fun t ↦ (b t).1); let α := insertChart t₀ (1 : E) p
  have hW_ker : vecMat (k + 1) (m + ℓ₁) (kernelMatrixCombo K α) ∈ kerSystemE (E := E) c V := by
    rw [← kerSystemParamEquiv_apply b α]; exact (kerSystemParamEquiv b α).2
  have hW_minors : ∀ r₁ r₂ c₁ c₂, twoByTwoMinor (kernelMatrixCombo K α) r₁ r₂ c₁ c₂ = 0 :=
    (rank_le_one_iff_twoByTwoMinor_eq_zero _).mp ((mem_zeroLocus_affineMinorIdeal_iff K t₀ p).mp hp)
  exact phase2_phase4_soundness hC V γ K α hW_ker hW_nz hW_minors hU_rank

end Phase4Factorization

end Papers.arxiv_2608_03328
