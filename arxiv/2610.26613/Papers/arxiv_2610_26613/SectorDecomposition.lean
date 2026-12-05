module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "The two-step spectral
   locus of the octonionic structure operator", arXiv:2610.26613,
   https://arxiv.org/abs/2610.26613v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Octonion.CompactG2Stabilizers
public import Mathlib.LinearAlgebra.Determinant
public import Papers.arxiv_2610_26613.TwoStepPencil

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# $\mathrm{SU}(2)$ Sector Decomposition of the Octonionic Tensor Space

Four-block tensor splitting $W = (\mathbb{H}\otimes A) \oplus (\mathbb{H}\otimes B) \oplus
(\hat{B}\otimes A) \oplus (\hat{B}\otimes B)$, quaternion sum identities, basis-independent
tensors $\varepsilon_\gamma$ and $w_{X,\gamma}$, the $K = \mathrm{SU}(2)$ branching into
orthogonal isotypic sectors $W = W_{\mathbf{1}} \oplus W_{\mathbf{3}} \oplus W_{\mathbf{4}}$ of
real dimensions $16, 12, 28$, and invariance under $P_{\mathbf{a}}$ and $\Gamma$, proved under
standard Lean axioms.
Source: `sections/03-two-step-pencil.tex` (`arXiv:2610.26613v1`,
Subsection 3.2: `eq:epsilon`, `thm:sectors` (a)–(c)) and
`sections/A-branching-and-conventions.tex` (`eq:quaternion-sums`, `eq:frame-stabilizer-action`,
`lem:su2-branching`). Source discrepancies: None.
-/

public section

open scoped InnerProductSpace Matrix Quaternion TensorProduct
open DivisionOctonionReal
open TauCeti
open TauCeti.DivisionOctonionReal hiding stabPair mem_stabPair_iff sp1ToStabPair
  sp1ToStabPair_apply imQuat mem_imQuat_iff pairStabDer mem_pairStabDer_iff imQuatToDer
  imQuatToDer_apply imQuatToDer_ad_equivariant

namespace Papers.arxiv_2610_26613

local notation "𝕆" => DivisionOctonionReal
local notation "Im𝕆" => Subtype (fun x : 𝕆 ↦ x ∈ (CayleyDickson.imaginary ℝ : Submodule ℝ 𝕆))

/-! ### Remaining quaternion sum identities (`eq:quaternion-sums`) -/

/-- Quaternion sum identity $\sum_{k=0}^3 \hat\rho_k r \overline{\hat\rho_k} = 4\mathrm{Re}(r)$. -/
theorem sum_qBasis_mul_mul_star (r : ℍ[ℝ]) :
    ∑ k : Fin 4, qBasis k * r * star (qBasis k) = ((4 * r.re : ℝ) : ℍ[ℝ]) := by
  ext <;> simp [Fin.sum_univ_four, qBasis_def, qi_def, qj_def, qk_def]; ring
/-- Quaternion sum identity $\sum_{k=0}^3 \overline{\hat\rho_k} r \overline{\hat\rho_k} = -2\bar r$.
-/
theorem sum_star_qBasis_mul_mul_star (r : ℍ[ℝ]) :
    ∑ k : Fin 4, star (qBasis k) * r * star (qBasis k) = (-2 : ℝ) • star r := by
  ext <;> simp [Fin.sum_univ_four, qBasis_def, qi_def, qj_def, qk_def] <;> ring
/-- Quaternion sum identity $\sum_{k=0}^3 \overline{\hat\rho_k} r \hat\rho_k = 4\mathrm{Re}(r)$. -/
theorem sum_star_qBasis_mul_mul (r : ℍ[ℝ]) :
    ∑ k : Fin 4, star (qBasis k) * r * qBasis k = ((4 * r.re : ℝ) : ℍ[ℝ]) := by
  ext <;> simp [Fin.sum_univ_four, qBasis_def, qi_def, qj_def, qk_def]; ring

private lemma inner_qBasis (i j : Fin 4) : ⟪qBasis i, qBasis j⟫_ℝ = if i = j then 1 else 0 := by
  rw [Quaternion.inner_def]
  fin_cases i <;> fin_cases j <;> simp [qBasis_def, qi_def, qj_def, qk_def]
private lemma inner_qImagBasis (i j : Fin 3) :
    ⟪qImagBasis i, qImagBasis j⟫_ℝ = if i = j then 1 else 0 := by
  rw [Quaternion.inner_def]
  fin_cases i <;> fin_cases j <;> simp [qImagBasis_def, qi_def, qj_def, qk_def]

/-! ### Four tensor subspaces of $W = \mathbb{O} \otimes_{\mathbb{R}} V$ -/

section TensorSubspaces
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "W" => 𝕆 ⊗[ℝ] V

private lemma inner_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S T : Submodule ℝ E} (h : S ≤ Tᗮ) {x y : E} (hx : x ∈ S) (hy : y ∈ T) : ⟪x, y⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact (Submodule.mem_orthogonal T x).mp (h hx) y hy
private lemma orth_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S T : Submodule ℝ E} (h : S ≤ Tᗮ) : T ≤ Sᗮ := fun _ hx ↦
  (Submodule.mem_orthogonal S _).mpr fun _ hy ↦ inner_orth h hy hx
private lemma le_orth_sup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S A B : Submodule ℝ E} (hA : S ≤ Aᗮ) (hB : S ≤ Bᗮ) : S ≤ (A ⊔ B)ᗮ := fun x hx ↦
  (Submodule.mem_orthogonal (A ⊔ B) x).mpr fun _ hy ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    rw [inner_add_left, real_inner_comm x a, inner_orth hA hx ha, real_inner_comm x b,
      inner_orth hB hx hb, add_zero]
private lemma inf_eq_bot_of_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S T : Submodule ℝ E} (h : S ≤ Tᗮ) : S ⊓ T = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ ⟨hS, hT⟩ ↦ inner_self_eq_zero.mp (inner_orth h hS hT)

private noncomputable def tensorSub (S : Submodule ℝ 𝕆) (T : Submodule ℝ V) : Submodule ℝ W :=
  LinearMap.range (TensorProduct.map S.subtype T.subtype)
private lemma tensorSub_orth {S₁ S₂ : Submodule ℝ 𝕆} {T₁ T₂ : Submodule ℝ V}
    (h : S₁ ≤ S₂ᗮ ∨ T₁ ≤ T₂ᗮ) : tensorSub S₁ T₁ ≤ (tensorSub S₂ T₂)ᗮ := by
  rintro _ ⟨z₁, rfl⟩; rw [Submodule.mem_orthogonal]; rintro _ ⟨z₂, rfl⟩
  induction z₂ using TensorProduct.inductionOn with
  | tmul p₂ x₂ => induction z₁ using TensorProduct.inductionOn with
    | tmul p₁ x₁ =>
      simp only [TensorProduct.map_tmul, Submodule.coe_subtype, TensorProduct.inner_tmul]
      rcases h with hS | hT
      · rw [real_inner_comm p₁.1 p₂.1, inner_orth hS p₁.2 p₂.2, zero_mul]
      · rw [real_inner_comm x₁.1 x₂.1, inner_orth hT x₁.2 x₂.2, mul_zero]
    | add _ _ h₁ h₂ => rw [map_add, inner_add_right, h₁, h₂, add_zero]
  | add _ _ h₁ h₂ => rw [map_add, inner_add_left, h₁, h₂, add_zero]
private lemma finrank_tensorSub [FiniteDimensional ℝ V] (S : Submodule ℝ 𝕆) (T : Submodule ℝ V) :
    Module.finrank ℝ (tensorSub S T) = Module.finrank ℝ S * Module.finrank ℝ T := by
  refine (LinearMap.finrank_range_of_inj <| Function.LeftInverse.injective
    (g := TensorProduct.map S.orthogonalProjectionOnto.toLinearMap
      T.orthogonalProjectionOnto.toLinearMap) fun z ↦ ?_).trans Module.finrank_tensorProduct
  induction z using TensorProduct.inductionOn with
  | tmul p x =>
    simp only [TensorProduct.map_tmul, Submodule.coe_subtype, ContinuousLinearMap.coe_coe]
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self p,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
private lemma tensorSub_sup_right [FiniteDimensional ℝ V] (S : Submodule ℝ 𝕆) (T : Submodule ℝ V) :
    tensorSub S T ⊔ tensorSub S Tᗮ = LinearMap.range (S.subtype.rTensor V) := by
  have hle (U : Submodule ℝ V) : tensorSub S U ≤ LinearMap.range (S.subtype.rTensor V) := by
    rintro _ ⟨z, rfl⟩; induction z using TensorProduct.inductionOn with
    | tmul p x => exact ⟨p ⊗ₜ[ℝ] x.1, rfl⟩
    | add _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  refine le_antisymm (sup_le (hle T) (hle Tᗮ)) ?_
  rintro _ ⟨z, rfl⟩; induction z using TensorProduct.inductionOn with
  | tmul p x =>
    rw [LinearMap.rTensor_tmul, Submodule.coe_subtype,
      ← Submodule.starProjection_add_starProjection_orthogonal (K := T) x, TensorProduct.tmul_add]
    exact Submodule.add_mem_sup ⟨p ⊗ₜ[ℝ] ⟨_, Submodule.starProjection_apply_mem T x⟩, rfl⟩
      ⟨p ⊗ₜ[ℝ] ⟨_, Submodule.starProjection_apply_mem Tᗮ x⟩, rfl⟩
  | add _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂

variable (ι : V ≃ₗᵢ[ℝ] Im𝕆) (u v : 𝕆)

/-- Tensor block $\mathbb{H} \otimes_{\mathbb{R}} A \subset W$. -/
noncomputable def subHA : Submodule ℝ W := tensorSub (quatH u v) (subA ι u v)
/-- Defining formula for `subHA`. -/
theorem subHA_def :
    subHA ι u v =
      LinearMap.range (TensorProduct.map (quatH u v).subtype (subA ι u v).subtype) := by rfl
/-- Tensor block $\mathbb{H} \otimes_{\mathbb{R}} B \subset W$. -/
noncomputable def subHB : Submodule ℝ W := tensorSub (quatH u v) (subB ι u v)
/-- Defining formula for `subHB`. -/
theorem subHB_def :
    subHB ι u v =
      LinearMap.range (TensorProduct.map (quatH u v).subtype (subB ι u v).subtype) := by rfl
/-- Tensor block $\hat{B} \otimes_{\mathbb{R}} A \subset W$. -/
noncomputable def subBA : Submodule ℝ W := tensorSub (hatB u v) (subA ι u v)
/-- Defining formula for `subBA`. -/
theorem subBA_def :
    subBA ι u v =
      LinearMap.range (TensorProduct.map (hatB u v).subtype (subA ι u v).subtype) := by rfl
/-- Tensor block $\hat{B} \otimes_{\mathbb{R}} B \subset W$. -/
noncomputable def subBB : Submodule ℝ W := tensorSub (hatB u v) (subB ι u v)
/-- Defining formula for `subBB`. -/
theorem subBB_def :
    subBB ι u v =
      LinearMap.range (TensorProduct.map (hatB u v).subtype (subB ι u v).subtype) := by rfl
/-- Pure tensor membership in `subHA`. -/
theorem tmul_mem_subHA {u v p : 𝕆} {x : V} (hp : p ∈ quatH u v) (hx : x ∈ subA ι u v) :
    p ⊗ₜ[ℝ] x ∈ subHA ι u v := by exact ⟨⟨p, hp⟩ ⊗ₜ[ℝ] ⟨x, hx⟩, rfl⟩
/-- Pure tensor membership in `subHB`. -/
theorem tmul_mem_subHB {u v p : 𝕆} {x : V} (hp : p ∈ quatH u v) (hx : x ∈ subB ι u v) :
    p ⊗ₜ[ℝ] x ∈ subHB ι u v := by exact ⟨⟨p, hp⟩ ⊗ₜ[ℝ] ⟨x, hx⟩, rfl⟩
/-- Pure tensor membership in `subBA`. -/
theorem tmul_mem_subBA {u v p : 𝕆} {x : V} (hp : p ∈ hatB u v) (hx : x ∈ subA ι u v) :
    p ⊗ₜ[ℝ] x ∈ subBA ι u v := by exact ⟨⟨p, hp⟩ ⊗ₜ[ℝ] ⟨x, hx⟩, rfl⟩
/-- Pure tensor membership in `subBB`. -/
theorem tmul_mem_subBB {u v p : 𝕆} {x : V} (hp : p ∈ hatB u v) (hx : x ∈ subB ι u v) :
    p ⊗ₜ[ℝ] x ∈ subBB ι u v := by exact ⟨⟨p, hp⟩ ⊗ₜ[ℝ] ⟨x, hx⟩, rfl⟩
/-- Orthogonality $\mathbb{H} \otimes A \perp \hat{B} \otimes A$. -/
theorem subHA_le_orthogonal_subBA : subHA ι u v ≤ (subBA ι u v)ᗮ :=
  tensorSub_orth <| Or.inl (by rw [hatB_def, Submodule.orthogonal_orthogonal])
/-- Orthogonality $\mathbb{H} \otimes A \perp \hat{B} \otimes B$. -/
theorem subHA_le_orthogonal_subBB : subHA ι u v ≤ (subBB ι u v)ᗮ :=
  tensorSub_orth <| Or.inl (by rw [hatB_def, Submodule.orthogonal_orthogonal])
/-- Orthogonality $\mathbb{H} \otimes B \perp \hat{B} \otimes A$. -/
theorem subHB_le_orthogonal_subBA : subHB ι u v ≤ (subBA ι u v)ᗮ :=
  tensorSub_orth <| Or.inl (by rw [hatB_def, Submodule.orthogonal_orthogonal])
/-- Orthogonality $\mathbb{H} \otimes B \perp \hat{B} \otimes B$. -/
theorem subHB_le_orthogonal_subBB : subHB ι u v ≤ (subBB ι u v)ᗮ :=
  tensorSub_orth <| Or.inl (by rw [hatB_def, Submodule.orthogonal_orthogonal])

section TensorBlockProps
variable {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
include huv
/-- Orthogonality $\mathbb{H} \otimes A \perp \mathbb{H} \otimes B$. -/
theorem subHA_le_orthogonal_subHB : subHA ι u v ≤ (subHB ι u v)ᗮ := by
  have := finiteDimensional_of_iso ι
  exact tensorSub_orth <| Or.inr (by
    rw [subB_eq_orthogonal_subA ι huv, Submodule.orthogonal_orthogonal])
/-- Orthogonality $\hat{B} \otimes A \perp \hat{B} \otimes B$. -/
theorem subBA_le_orthogonal_subBB : subBA ι u v ≤ (subBB ι u v)ᗮ := by
  have := finiteDimensional_of_iso ι
  exact tensorSub_orth <| Or.inr (by
    rw [subB_eq_orthogonal_subA ι huv, Submodule.orthogonal_orthogonal])
/-- Plus half splitting $W_+ = (\mathbb{H} \otimes A) \oplus (\mathbb{H} \otimes B)$. -/
theorem subHA_sup_subHB_eq_halfPlus : subHA ι u v ⊔ subHB ι u v = halfPlus V u v := by
  have := finiteDimensional_of_iso ι
  rw [subHA, subHB, subB_eq_orthogonal_subA ι huv, tensorSub_sup_right, halfPlus_def]
/-- Minus half splitting $W_- = (\hat{B} \otimes A) \oplus (\hat{B} \otimes B)$. -/
theorem subBA_sup_subBB_eq_halfMinus : subBA ι u v ⊔ subBB ι u v = halfMinus V u v := by
  have := finiteDimensional_of_iso ι
  rw [subBA, subBB, subB_eq_orthogonal_subA ι huv, tensorSub_sup_right, halfMinus_def]
/-- Four-block spanning decomposition of $W$. -/
theorem subHA_sup_subHB_sup_subBA_sup_subBB :
    subHA ι u v ⊔ subHB ι u v ⊔ subBA ι u v ⊔ subBB ι u v = ⊤ := by
  rw [sup_assoc (subHA ι u v ⊔ subHB ι u v), subHA_sup_subHB_eq_halfPlus ι huv,
    subBA_sup_subBB_eq_halfMinus ι huv, (isCompl_halfPlus_halfMinus (V := V) u v).sup_eq_top]
/-- Real dimension $\dim_{\mathbb{R}} (\mathbb{H} \otimes A) = 12$. -/
theorem finrank_subHA : Module.finrank ℝ (subHA ι u v) = 12 := by
  have := finiteDimensional_of_iso ι
  rw [subHA, finrank_tensorSub, finrank_quatH huv, finrank_subA ι huv]
/-- Real dimension $\dim_{\mathbb{R}} (\mathbb{H} \otimes B) = 16$. -/
theorem finrank_subHB : Module.finrank ℝ (subHB ι u v) = 16 := by
  have := finiteDimensional_of_iso ι
  rw [subHB, finrank_tensorSub, finrank_quatH huv, finrank_subB ι huv]
/-- Real dimension $\dim_{\mathbb{R}} (\hat{B} \otimes A) = 12$. -/
theorem finrank_subBA : Module.finrank ℝ (subBA ι u v) = 12 := by
  have := finiteDimensional_of_iso ι
  rw [subBA, finrank_tensorSub, finrank_hatB huv, finrank_subA ι huv]
/-- Real dimension $\dim_{\mathbb{R}} (\hat{B} \otimes B) = 16$. -/
theorem finrank_subBB : Module.finrank ℝ (subBB ι u v) = 16 := by
  have := finiteDimensional_of_iso ι
  rw [subBB, finrank_tensorSub, finrank_hatB huv, finrank_subB ι huv]
end TensorBlockProps
end TensorSubspaces

/-! ### Stabilizer actions, adjoint action, and quaternionic coordinates on $\hat{B}$ -/

section StabilizerAction

private def octOfQuat (u v : 𝕆) : ℍ[ℝ] →ₗ[ℝ] 𝕆 where
  toFun γ := γ.re • (1 : 𝕆) + γ.imI • u + γ.imJ • v + γ.imK • (u * v)
  map_add' _ _ := by
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      add_smul]; module
  map_smul' _ _ := by
    simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
private lemma octOfQuat_mem_quatH (u v : 𝕆) (γ : ℍ[ℝ]) : octOfQuat u v γ ∈ quatH u v := by
  rw [quatH_eq_span]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  all_goals exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
private lemma exists_quatEmbed_mem_quatH {u v p : 𝕆} (huv : IsOrthonormalImagPair u v)
    (hp : p ∈ quatH u v) : ∃ q : ℍ[ℝ], quatEmbed huv q = p := by
  have hr : quatH u v ≤ LinearMap.range (quatLinearIsometry huv).toLinearMap := by
    rw [quatH_eq_span, Submodule.span_le]; rintro y (rfl | rfl | rfl | rfl)
    exacts [⟨1, by simp [quatEmbed_apply]⟩, ⟨qi, by simp [quatEmbed_apply, qi_def]⟩,
      ⟨qj, by simp [quatEmbed_apply, qj_def]⟩, ⟨qk, by simp [quatEmbed_apply, qk_def]⟩]
  obtain ⟨q, hq⟩ := hr hp; exact ⟨q, (quatLinearIsometry_apply huv q).symm.trans hq⟩
private lemma triple_quatEmbed_eq {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l) (q : ℍ[ℝ]) :
    ht.quatEmbed q = quatEmbed ht.isOrthonormalImagPair q := by
  rw [← frameEquiv_inl ht, inl_eq_sum, quatEmbed_apply]
  simp only [map_add, map_smul_real, map_one, frameEquiv_stdI, frameEquiv_stdJ, frameEquiv_stdK]

/-- Every element of $K = \mathrm{Stab}_{G_2}(u, v)$ belongs to $\Gamma = \mathrm{planeStab}(u, v)$.
-/
theorem stabPair_le_planeStab {u v : 𝕆} {k : RingAut 𝕆} (hk : k ∈ stabPair u v) :
    k ∈ planeStab u v := by
  obtain ⟨hku, hkv⟩ := mem_stabPair_iff.mp hk; rw [mem_planeStab_iff, planeE_def, hku, hkv]
  exact ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
/-- Every element of $K = \mathrm{Stab}_{G_2}(u, v)$ fixes $\mathbb{H}$ pointwise. -/
theorem stabPair_fix_quatH {u v p : 𝕆} {k : RingAut 𝕆} (hk : k ∈ stabPair u v)
    (hp : p ∈ quatH u v) : k p = p := by
  obtain ⟨hku, hkv⟩ := mem_stabPair_iff.mp hk; rw [quatH_eq_span] at hp
  refine Submodule.span_induction (p := fun x _ ↦ k x = x) ?_ (map_zero k)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb]) (fun _ _ _ ha ↦ by rw [map_smul_real, ha]) hp
  rintro x (rfl | rfl | rfl | rfl); exacts [map_one k, hku, hkv, by rw [map_mul, hku, hkv]]
/-- Every element of $K = \mathrm{Stab}_{G_2}(u, v)$ preserves $\hat{B} = \mathbb{H}^\perp$. -/
theorem stabPair_mem_hatB {u v ξ : 𝕆} {k : RingAut 𝕆} (hk : k ∈ stabPair u v)
    (hξ : ξ ∈ hatB u v) : k ξ ∈ hatB u v := by
  rw [hatB_def, Submodule.mem_orthogonal] at hξ ⊢
  intro p hp; rw [← stabPair_fix_quatH hk hp, map_inner]; exact hξ p hp

private lemma planeStab_mem_quatH {u v p : 𝕆} (huv : IsOrthonormalImagPair u v)
    {g : RingAut 𝕆} (hg : g ∈ planeStab u v) (hp : p ∈ quatH u v) : g p ∈ quatH u v := by
  obtain ⟨hgu, hgv⟩ := mem_planeStab_iff.mp hg
  have hle : planeE u v ≤ quatH u v := by
    rw [planeE_def, quatH_eq_span]
    exact Submodule.span_mono fun _ h ↦ by rcases h with rfl | rfl <;> simp
  obtain ⟨q₁, hq₁⟩ := exists_quatEmbed_mem_quatH huv (hle hgu)
  obtain ⟨q₂, hq₂⟩ := exists_quatEmbed_mem_quatH huv (hle hgv)
  rw [quatH_eq_span] at hp
  refine Submodule.span_induction (p := fun x _ ↦ g x ∈ quatH u v) ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun _ _ _ ha ↦ by rw [map_smul_real]; exact Submodule.smul_mem _ _ ha) hp
  rintro x (rfl | rfl | rfl | rfl)
  · rw [map_one, quatH_eq_span]; exact Submodule.subset_span (by simp)
  · exact hle hgu
  · exact hle hgv
  · rw [map_mul, ← hq₁, ← hq₂, ← map_mul, quatEmbed_apply]; exact octOfQuat_mem_quatH u v _
private lemma planeStab_mem_hatB {u v ξ : 𝕆} (huv : IsOrthonormalImagPair u v)
    {g : RingAut 𝕆} (hg : g ∈ planeStab u v) (hξ : ξ ∈ hatB u v) : g ξ ∈ hatB u v := by
  rw [hatB_def, Submodule.mem_orthogonal] at hξ ⊢; intro p hp
  rw [← map_inner g⁻¹, show g⁻¹ (g ξ) = ξ from g.symm_apply_apply ξ]
  exact hξ _ (planeStab_mem_quatH huv ((planeStab u v).inv_mem hg) hp)
private lemma planeStab_conj_stabPair {u v : 𝕆} {g k : RingAut 𝕆}
    (hg : g ∈ planeStab u v) (hk : k ∈ stabPair u v) : g⁻¹ * k * g ∈ stabPair u v := by
  obtain ⟨hgu, hgv⟩ := mem_planeStab_iff.mp hg; obtain ⟨hku, hkv⟩ := mem_stabPair_iff.mp hk
  have hfix : ∀ x ∈ planeE u v, k x = x := fun _ hx ↦
    Submodule.span_induction (p := fun z _ ↦ k z = z) (by rintro z (rfl | rfl); exacts [hku, hkv])
      (map_zero k) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb])
      (fun _ _ _ ha ↦ by rw [map_smul_real, ha]) (planeE_def u v ▸ hx)
  rw [mem_stabPair_iff]
  exact ⟨by change g⁻¹ (k (g u)) = u; rw [hfix _ hgu]; exact g.symm_apply_apply u,
    by change g⁻¹ (k (g v)) = v; rw [hfix _ hgv]; exact g.symm_apply_apply v⟩

/-- Orthogonal $K$-action on $\hat{B} = \mathbb{H}^\perp$. -/
noncomputable def hatBAct {u v : 𝕆} (k : stabPair u v) : hatB u v ≃ₗᵢ[ℝ] hatB u v where
  toFun x := ⟨k.1 x.1, stabPair_mem_hatB k.2 x.2⟩
  invFun x := ⟨k.1⁻¹ x.1, stabPair_mem_hatB ((stabPair u v).inv_mem k.2) x.2⟩
  map_add' _ _ := Subtype.ext (map_add k.1 _ _)
  map_smul' _ _ := Subtype.ext (map_smul_real k.1 _ _)
  left_inv _ := Subtype.ext (k.1.symm_apply_apply _)
  right_inv _ := Subtype.ext (k.1.apply_symm_apply _)
  norm_map' x := map_norm k.1 x.1
/-- Underlying octonion value of `hatBAct`. -/
@[simp, grind =] theorem hatBAct_apply_coe {u v : 𝕆} (k : stabPair u v) (x : hatB u v) :
    (hatBAct k x : 𝕆) = k.1 x.1 := (rfl)

/-- Adjoint action $\mathrm{Ad}_k(X) = k \circ X \circ k^{-1}$ on `pairStabDer u v`. -/
noncomputable def pairStabAd {u v : 𝕆} (k : stabPair u v) (X : pairStabDer u v) :
    pairStabDer u v :=
  ⟨(toLinearIsometryEquiv k.1).toLinearEquiv.conj X.1, by
    obtain ⟨hku, hkv⟩ := mem_stabPair_iff.mp k.2
    obtain ⟨hder, hXu, hXv⟩ := mem_pairStabDer_iff.mp X.2
    rw [mem_pairStabDer_iff]; refine ⟨fun _ _ ↦ ?_, ?_, ?_⟩
    · simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, LinearIsometryEquiv.coe_toLinearEquiv, toLinearIsometryEquiv_apply,
        toLinearIsometryEquiv_toLinearEquiv_symm, map_mul, hder, map_add, k.1.apply_symm_apply]
    · have h : k.1.symm u = u := by simpa using congrArg k.1.symm hku.symm
      simp [LinearEquiv.conj_apply, toLinearIsometryEquiv_apply, h, hXu]
    · have h : k.1.symm v = v := by simpa using congrArg k.1.symm hkv.symm
      simp [LinearEquiv.conj_apply, toLinearIsometryEquiv_apply, h, hXv]⟩
/-- Pointwise formula for `pairStabAd`. -/
@[simp, grind =] theorem pairStabAd_apply {u v : 𝕆} (k : stabPair u v) (X : pairStabDer u v)
    (p : 𝕆) : (pairStabAd k X : Module.End ℝ 𝕆) p = k.1 (X.1 (k.1⁻¹ p)) := by
  simp [pairStabAd, LinearEquiv.conj_apply, toLinearIsometryEquiv_apply]
/-- Adjoint action `pairStabAd k` as a linear equivalence of `pairStabDer u v`. -/
noncomputable def pairStabAdEquiv {u v : 𝕆} (k : stabPair u v) :
    pairStabDer u v ≃ₗ[ℝ] pairStabDer u v where
  toFun := pairStabAd k; invFun := pairStabAd k⁻¹
  map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ by simp [pairStabAd_apply, map_add]
  map_smul' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ by simp [pairStabAd_apply, map_smul_real]
  left_inv _ := Subtype.ext <| LinearMap.ext fun _ ↦ by simp [pairStabAd_apply]
  right_inv _ := Subtype.ext <| LinearMap.ext fun _ ↦ by simp [pairStabAd_apply]
/-- Pointwise evaluation of `pairStabAdEquiv`. -/
@[simp, grind =] theorem pairStabAdEquiv_apply {u v : 𝕆} (k : stabPair u v) (X : pairStabDer u v) :
    pairStabAdEquiv k X = pairStabAd k X := (rfl)

/-- Every embedded quaternion lies in $\mathbb{H} = \mathrm{span}\{1, u, v, uv\}$. -/
theorem quatEmbed_mem_quatH {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (γ : ℍ[ℝ]) :
    quatEmbed huv γ ∈ quatH u v := by
  rw [quatEmbed_apply]; exact octOfQuat_mem_quatH u v γ

/-- Left multiplication by $\mathrm{quatEmbed}\,\gamma$ preserves $\hat{B} = \mathbb{H}^\perp$. -/
theorem quatEmbed_mul_mem_hatB {u v ξ : 𝕆} (huv : IsOrthonormalImagPair u v)
    (hξ : ξ ∈ hatB u v) (γ : ℍ[ℝ]) : quatEmbed huv γ * ξ ∈ hatB u v := by
  rw [hatB_def, Submodule.mem_orthogonal] at hξ ⊢; intro p hp
  rw [real_inner_comm, inner_mul_left, real_inner_comm]; apply hξ
  obtain ⟨q, rfl⟩ := exists_quatEmbed_mem_quatH huv hp
  rw [← quatEmbed_map_star huv, ← map_mul, quatEmbed_apply]; exact octOfQuat_mem_quatH u v _
/-- Right multiplication by $\mathrm{quatEmbed}\,\gamma$ preserves $\hat{B} = \mathbb{H}^\perp$. -/
theorem mul_quatEmbed_mem_hatB {u v ξ : 𝕆} (huv : IsOrthonormalImagPair u v)
    (hξ : ξ ∈ hatB u v) (γ : ℍ[ℝ]) : ξ * quatEmbed huv γ ∈ hatB u v := by
  have hξ' : ξ ∈ (quatSubspace u v)ᗮ := by rwa [hatB_def, quatH_def] at hξ
  have h := quatEmbed_mul_perp huv hξ' (star γ); rw [star_star] at h
  exact h ▸ quatEmbed_mul_mem_hatB huv hξ (star γ)

/-- Group isomorphism $\mathrm{Sp}(1) \simeq_* K = \mathrm{Stab}_{G_2}(u, v)$ induced by a
Cayley--Dickson triple $(u, v, \ell)$. -/
noncomputable def tripleSp1 {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l) :
    unitary ℍ[ℝ] ≃* stabPair u v where
  toFun q := ⟨frameEquiv ht * (sp1ToStabPair q).1 * (frameEquiv ht)⁻¹, by
    obtain ⟨hI, hJ⟩ := mem_stabPair_iff.mp (sp1ToStabPair q).2; rw [mem_stabPair_iff]
    exact ⟨by change frameEquiv ht ((sp1ToStabPair q).1 ((frameEquiv ht).symm u)) = u
              rw [frameEquiv_symm_u ht, hI, frameEquiv_stdI ht],
           by change frameEquiv ht ((sp1ToStabPair q).1 ((frameEquiv ht).symm v)) = v
              rw [frameEquiv_symm_v ht, hJ, frameEquiv_stdJ ht]⟩⟩
  invFun k := sp1ToStabPair.symm ⟨(frameEquiv ht)⁻¹ * k.1 * frameEquiv ht, by
    obtain ⟨hku, hkv⟩ := mem_stabPair_iff.mp k.2; rw [mem_stabPair_iff]
    exact ⟨by change (frameEquiv ht).symm (k.1 (frameEquiv ht stdI)) = stdI
              rw [frameEquiv_stdI ht, hku, frameEquiv_symm_u ht],
           by change (frameEquiv ht).symm (k.1 (frameEquiv ht stdJ)) = stdJ
              rw [frameEquiv_stdJ ht, hkv, frameEquiv_symm_v ht]⟩⟩
  left_inv q := by apply sp1ToStabPair.injective; apply Subtype.ext; simp [mul_assoc]
  right_inv k := by
    apply Subtype.ext
    change frameEquiv ht * (sp1ToStabPair (sp1ToStabPair.symm _)).1 * (frameEquiv ht)⁻¹ = k.1
    rw [MulEquiv.apply_symm_apply]; simp [mul_assoc]
  map_mul' _ _ := by apply Subtype.ext; simp [mul_assoc]

private noncomputable def tripleImQuatDer {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l) :
    imQuat ≃ₗ[ℝ] pairStabDer u v where
  toFun x := ⟨(toLinearIsometryEquiv (frameEquiv ht)).toLinearEquiv.conj (imQuatToDer x).1, by
    obtain ⟨hder, hI, hJ⟩ := mem_pairStabDer_iff.mp (imQuatToDer x).2; rw [mem_pairStabDer_iff]
    exact ⟨fun _ _ ↦ by simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, LinearIsometryEquiv.coe_toLinearEquiv, toLinearIsometryEquiv_apply,
        toLinearIsometryEquiv_toLinearEquiv_symm, map_mul, hder, map_add,
        (frameEquiv ht).apply_symm_apply],
      by simp [LinearEquiv.conj_apply, toLinearIsometryEquiv_apply, frameEquiv_symm_u ht, hI],
      by simp [LinearEquiv.conj_apply, toLinearIsometryEquiv_apply, frameEquiv_symm_v ht, hJ]⟩⟩
  invFun D := imQuatToDer.symm ⟨(toLinearIsometryEquiv (frameEquiv ht)).toLinearEquiv.symm.conj D.1,
    by obtain ⟨hder, hu, hv⟩ := mem_pairStabDer_iff.mp D.2; rw [mem_pairStabDer_iff]
       exact ⟨fun _ _ ↦ by simp only [LinearEquiv.conj_apply, LinearMap.coe_comp,
           LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_symm,
           LinearIsometryEquiv.coe_toLinearEquiv, toLinearIsometryEquiv_apply,
           toLinearIsometryEquiv_toLinearEquiv_symm, map_mul, hder, map_add,
           (frameEquiv ht).symm_apply_apply],
         by simp [LinearEquiv.conj_apply, toLinearIsometryEquiv_apply, frameEquiv_stdI ht, hu],
         by simp [LinearEquiv.conj_apply, toLinearIsometryEquiv_apply, frameEquiv_stdJ ht, hv]⟩⟩
  map_add' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ by simp [LinearEquiv.conj_apply, map_add]
  map_smul' _ _ := Subtype.ext <| LinearMap.ext fun _ ↦ by simp [LinearEquiv.conj_apply, map_smul]
  left_inv _ := by
    apply imQuatToDer.injective; apply Subtype.ext; ext1 _; simp [LinearEquiv.conj_apply]
  right_inv D := by
    apply Subtype.ext; ext1 p
    change (toLinearIsometryEquiv (frameEquiv ht)).toLinearEquiv.conj
      (imQuatToDer (imQuatToDer.symm _)).1 p = D.1 p
    rw [LinearEquiv.apply_symm_apply]; simp [LinearEquiv.conj_apply]

private lemma tripleImQuatDer_apply {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l)
    (x : imQuat) (p : 𝕆) : (tripleImQuatDer ht x : Module.End ℝ 𝕆) p =
      frameEquiv ht ((imQuatToDer x : Module.End ℝ 𝕆) ((frameEquiv ht).symm p)) := by
  simp [tripleImQuatDer, LinearEquiv.conj_apply, toLinearIsometryEquiv_apply]

private lemma frameEquiv_symm_mem_hatB_std {u v l ξ : 𝕆} (ht : IsCayleyDicksonTriple u v l)
    (hξ : ξ ∈ hatB u v) : ((frameEquiv ht).symm ξ).fst = 0 := by
  obtain ⟨hIm, hu, hv, huv⟩ := mem_hatB_iff.mp hξ; set y := (frameEquiv ht).symm ξ
  have hre : y.fst.re = 0 :=
    CayleyDickson.mem_imaginary_iff_re.mp ((map_mem_imaginary_iff (frameEquiv ht).symm ξ).mpr hIm)
  have hi (a : 𝕆) (h : ⟪a, y⟫_ℝ = 0) : (y * star a).fst.re = 0 := by
    rw [← CayleyDickson.real_inner_eq_re_mul_star, real_inner_comm]; exact h
  have h1 := hi stdI (by rw [← frameEquiv_symm_u ht, map_inner]; exact hu)
  have h2 := hi stdJ (by rw [← frameEquiv_symm_v ht, map_inner]; exact hv)
  have h3 := hi stdK (by rw [← stdI_mul_stdJ, ← frameEquiv_symm_u ht, ← frameEquiv_symm_v ht,
    ← map_mul, map_inner]; exact huv)
  simp only [stdI_def, stdJ_def, stdK_def, CayleyDickson.inl_def] at h1 h2 h3
  ext <;> simp [hre] at h1 h2 h3 ⊢ <;> linarith

private lemma quatEmbed_mul_l_mem_hatB {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l)
    (r : ℍ[ℝ]) : ht.quatEmbed r * l ∈ hatB u v := by
  rw [triple_quatEmbed_eq ht]
  exact quatEmbed_mul_mem_hatB ht.isOrthonormalImagPair
    (by rw [hatB_def, quatH_def]; exact ht.mem_quatSubspace_orthogonal) r

/-- Quaternionic coordinate isomorphism $\hat{B} \simeq_{\mathbb{R}} \mathbb{H}$ sending
$r \ell \leftrightarrow r$. -/
noncomputable def hatBEquivQuat {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l) :
    hatB u v ≃ₗ[ℝ] ℍ[ℝ] where
  toFun x := ((frameEquiv ht).symm x.1).snd
  invFun r := ⟨ht.quatEmbed r * l, quatEmbed_mul_l_mem_hatB ht r⟩
  map_add' _ _ := by simp [map_add]
  map_smul' _ _ := by simp [map_smul_real]
  left_inv x := Subtype.ext <| by
    have h := frameEquiv_apply ht ((frameEquiv ht).symm x.1)
    rw [(frameEquiv ht).apply_symm_apply, frameEquiv_symm_mem_hatB_std ht x.2, map_zero,
      zero_add] at h; exact h.symm
  right_inv r := by
    have h : frameEquiv ht ⟨0, r⟩ = ht.quatEmbed r * l := by rw [frameEquiv_apply]; simp
    simpa [h] using congrArg CayleyDickson.snd ((frameEquiv ht).symm_apply_apply ⟨0, r⟩)
/-- Inverse evaluation of `hatBEquivQuat`. -/
@[simp, grind =] theorem hatBEquivQuat_symm_apply {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l)
    (r : ℍ[ℝ]) : ((hatBEquivQuat ht).symm r : 𝕆) = ht.quatEmbed r * l := by rfl
/-- `hatBEquivQuat` preserves the real inner product. -/
theorem hatBEquivQuat_inner {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l) (x y : hatB u v) :
    ⟪(x : 𝕆), (y : 𝕆)⟫_ℝ = ⟪hatBEquivQuat ht x, hatBEquivQuat ht y⟫_ℝ := by
  have hx := frameEquiv_symm_mem_hatB_std ht x.2; have hy := frameEquiv_symm_mem_hatB_std ht y.2
  rw [← map_inner (frameEquiv ht).symm x.1 y.1, CayleyDickson.real_inner_eq_re_mul_star]
  simp [hatBEquivQuat, hx, hy, Quaternion.inner_def]; ring

/-- The $\mathrm{Sp}(1) \simeq K$ action on $\hat{B}$ corresponds to left multiplication by
$q \in \mathrm{Sp}(1)$ under `hatBEquivQuat ht`. -/
theorem hatBEquivQuat_tripleSp1 {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l)
    (q : unitary ℍ[ℝ]) (x : hatB u v) :
    hatBEquivQuat ht (hatBAct (tripleSp1 ht q) x) = q.1 * hatBEquivQuat ht x := by
  have h : (frameEquiv ht).symm ((tripleSp1 ht q : RingAut 𝕆) x.1) =
      (sp1ToStabPair q : RingAut 𝕆) ((frameEquiv ht).symm x.1) := by
    change (frameEquiv ht).symm
      (frameEquiv ht ((sp1ToStabPair q).1 ((frameEquiv ht).symm x.1))) = _
    rw [(frameEquiv ht).symm_apply_apply]
  change ((frameEquiv ht).symm ((tripleSp1 ht q : RingAut 𝕆) x.1)).snd = _
  rw [h, sp1ToStabPair_apply]; rfl

/-- Left octonion multiplication by $\gamma \in \mathbb{H}$ on $\hat{B}$ corresponds to
$r \mapsto r \gamma$ under `hatBEquivQuat ht`. -/
theorem hatBEquivQuat_leftMul {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l) (γ : ℍ[ℝ])
    (x : hatB u v) :
    hatBEquivQuat ht ⟨quatEmbed ht.isOrthonormalImagPair γ * x.1,
      quatEmbed_mul_mem_hatB ht.isOrthonormalImagPair x.2 γ⟩ = hatBEquivQuat ht x * γ := by
  have hx : x.1 = ht.quatEmbed (hatBEquivQuat ht x) * l :=
    congrArg Subtype.val ((hatBEquivQuat ht).symm_apply_apply x).symm
  rw [show (⟨quatEmbed ht.isOrthonormalImagPair γ * x.1, _⟩ : hatB u v) =
      (hatBEquivQuat ht).symm (hatBEquivQuat ht x * γ) from Subtype.ext <| by
        change quatEmbed ht.isOrthonormalImagPair γ * x.1 = _
        rw [← triple_quatEmbed_eq ht, hx, ht.quatEmbed_mul_quatEmbed_mul_l,
          hatBEquivQuat_symm_apply],
    (hatBEquivQuat ht).apply_symm_apply]

/-- Right octonion multiplication by $\gamma \in \mathbb{H}$ on $\hat{B}$ corresponds to
$r \mapsto r \bar{\gamma}$ under `hatBEquivQuat ht`. -/
theorem hatBEquivQuat_rightMul {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l) (γ : ℍ[ℝ])
    (x : hatB u v) :
    hatBEquivQuat ht ⟨x.1 * quatEmbed ht.isOrthonormalImagPair γ,
      mul_quatEmbed_mem_hatB ht.isOrthonormalImagPair x.2 γ⟩ = hatBEquivQuat ht x * star γ := by
  have hx : x.1 = ht.quatEmbed (hatBEquivQuat ht x) * l :=
    congrArg Subtype.val ((hatBEquivQuat ht).symm_apply_apply x).symm
  rw [show (⟨x.1 * quatEmbed ht.isOrthonormalImagPair γ, _⟩ : hatB u v) =
      (hatBEquivQuat ht).symm (hatBEquivQuat ht x * star γ) from Subtype.ext <| by
        change x.1 * quatEmbed ht.isOrthonormalImagPair γ = _
        rw [← triple_quatEmbed_eq ht, hx, ht.quatEmbed_mul_l_mul_quatEmbed,
          hatBEquivQuat_symm_apply],
    (hatBEquivQuat ht).apply_symm_apply]

/-- Every derivation in `pairStabDer u v` preserves $\hat{B} = \mathbb{H}^\perp$. -/
theorem pairStabDer_mem_hatB {u v ξ : 𝕆} (huv : IsOrthonormalImagPair u v)
    (X : pairStabDer u v) (_hξ : ξ ∈ hatB u v) : X.1 ξ ∈ hatB u v := by
  obtain ⟨l, ht⟩ := exists_cdTriple_of_orthonormal_pair huv
  rw [show X = tripleImQuatDer ht ((tripleImQuatDer ht).symm X) from
      ((tripleImQuatDer ht).apply_symm_apply X).symm,
    tripleImQuatDer_apply, imQuatToDer_apply, frameEquiv_apply]
  simp only [map_zero, zero_add]; exact quatEmbed_mul_l_mem_hatB ht _

private lemma hatBEquivQuat_tripleImQuatDer {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l)
    (x : imQuat) (y : hatB u v) :
    hatBEquivQuat ht ⟨(tripleImQuatDer ht x : Module.End ℝ 𝕆) y.1,
      pairStabDer_mem_hatB ht.isOrthonormalImagPair _ y.2⟩ = x.1 * hatBEquivQuat ht y := by
  change ((frameEquiv ht).symm ((tripleImQuatDer ht x : Module.End ℝ 𝕆) y.1)).snd = _
  rw [tripleImQuatDer_apply, imQuatToDer_apply, (frameEquiv ht).symm_apply_apply]; rfl

private lemma pairStabAd_tripleImQuatDer {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l)
    (q : unitary ℍ[ℝ]) (x : imQuat) :
    pairStabAd (tripleSp1 ht q) (tripleImQuatDer ht x) =
      tripleImQuatDer ht ⟨q.1 * x.1 * star q.1, by
        rw [mem_imQuat_iff]; simp [mem_imQuat_iff.mp x.2]; ring⟩ := by
  apply Subtype.ext; ext1 p
  have h := congrArg (frameEquiv ht)
    (LinearMap.congr_fun (imQuatToDer_ad_equivariant q x) ((frameEquiv ht).symm p))
  have hinv : (tripleSp1 ht q).1⁻¹ p =
      frameEquiv ht ((sp1ToStabPair q).1⁻¹ ((frameEquiv ht).symm p)) := by
    change ((frameEquiv ht * (sp1ToStabPair q).1 * (frameEquiv ht)⁻¹)⁻¹) p = _; simp [mul_assoc]
  rw [pairStabAd_apply, tripleImQuatDer_apply, tripleImQuatDer_apply, hinv,
    (frameEquiv ht).symm_apply_apply]
  change frameEquiv ht ((sp1ToStabPair q).1 ((frameEquiv ht).symm (frameEquiv ht
    ((imQuatToDer x).1 ((sp1ToStabPair q).1⁻¹ ((frameEquiv ht).symm p)))))) = _
  rw [(frameEquiv ht).symm_apply_apply]
  simpa [LinearEquiv.conj_apply, toLinearIsometryEquiv_apply,
    toLinearIsometryEquiv_toLinearEquiv_symm] using h

end StabilizerAction

/-! ### Basis-independent tensors $\varepsilon_\gamma$ and $w_{X,\gamma}$ (`eq:epsilon`) -/

section EpsilonAndW
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "W" => 𝕆 ⊗[ℝ] V

private lemma sum_bilin_hatB {κ κ' E : Type*} [Fintype κ] [Fintype κ'] [AddCommGroup E]
    [Module ℝ E] {u v : 𝕆} (e : OrthonormalBasis κ ℝ (hatB u v))
    (f : OrthonormalBasis κ' ℝ (hatB u v)) (Φ : hatB u v →ₗ[ℝ] hatB u v →ₗ[ℝ] E) :
    ∑ i : κ, Φ (e i) (e i) = ∑ k : κ', Φ (f k) (f k) := by
  classical
  have hexp (i : κ) : Φ (e i) (e i) =
      ∑ k : κ', ∑ l : κ', (⟪f k, e i⟫_ℝ * ⟪e i, f l⟫_ℝ) • Φ (f k) (f l) := by
    conv_lhs => rw [← f.sum_repr' (e i)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul, real_inner_comm (e i)]
    rw [Finset.sum_comm]; simp only [mul_comm]
  calc ∑ i : κ, Φ (e i) (e i)
    _ = ∑ k, ∑ l, (∑ i, ⟪f k, e i⟫_ℝ * ⟪e i, f l⟫_ℝ) • Φ (f k) (f l) := by
      simp_rw [hexp]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
    _ = ∑ k, Φ (f k) (f k) := by
      simp_rw [e.sum_inner_mul_inner, orthonormal_iff_ite.mp f.orthonormal]; simp

private noncomputable def hatBToV (ι : V ≃ₗᵢ[ℝ] Im𝕆) (u v : 𝕆) : hatB u v →ₗ[ℝ] V where
  toFun ξ := ι.symm ⟨ξ.1, hatB_le_imaginary u v ξ.2⟩
  map_add' _ _ := by simp [← map_add]
  map_smul' _ _ := by simp [← map_smul]
private lemma g2ActV_hatBToV (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (k : stabPair u v) (ξ : hatB u v) :
    g2ActV ι k.1 (hatBToV ι u v ξ) = hatBToV ι u v (hatBAct k ξ) :=
  ι.injective (Subtype.ext (by simp [hatBToV, DivisionOctonionReal.imaginaryIsometry_apply]))

private noncomputable def hatBBasisOfTriple {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l) :
    OrthonormalBasis (Fin 4) ℝ (hatB u v) := by
  let f : Fin 4 → hatB u v := fun α ↦ (hatBEquivQuat ht).symm (qBasis α)
  have horth : Orthonormal ℝ f := orthonormal_iff_ite.mpr fun i j ↦ by
    change ⟪(f i : 𝕆), (f j : 𝕆)⟫_ℝ = _
    rw [hatBEquivQuat_inner ht, (hatBEquivQuat ht).apply_symm_apply,
      (hatBEquivQuat ht).apply_symm_apply, inner_qBasis]
  exact (basisOfOrthonormalOfCardEqFinrank horth
    (by simp [finrank_hatB ht.isOrthonormalImagPair])).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact horth)
private lemma hatBBasisOfTriple_apply {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l) (α : Fin 4) :
    hatBBasisOfTriple ht α = (hatBEquivQuat ht).symm (qBasis α) := by
  simp [hatBBasisOfTriple, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfOrthonormalOfCardEqFinrank]

private lemma inner_sum_tmul_hatB (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} {κ : Type*} [Fintype κ]
    (e : OrthonormalBasis κ ℝ (hatB u v)) (f g : κ → 𝕆) :
    ⟪∑ α : κ, f α ⊗ₜ[ℝ] hatBToV ι u v (e α), ∑ β : κ, g β ⊗ₜ[ℝ] hatBToV ι u v (e β)⟫_ℝ =
      ∑ α : κ, ⟪f α, g α⟫_ℝ := by
  classical
  rw [sum_inner]; refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [inner_sum]
  have hinner (β : κ) : ⟪hatBToV ι u v (e α), hatBToV ι u v (e β)⟫_ℝ = if α = β then 1 else 0 := by
    change ⟪ι.symm _, ι.symm _⟫_ℝ = _
    rw [ι.symm.inner_map_map]; exact orthonormal_iff_ite.mp e.orthonormal α β
  simp_rw [TensorProduct.inner_tmul, hinner, mul_ite, mul_one, mul_zero]; simp

private lemma re_sum_fin4 (f : Fin 4 → ℍ[ℝ]) : (∑ α : Fin 4, f α).re = ∑ α : Fin 4, (f α).re := by
  simp [Fin.sum_univ_four]
private lemma sum_inner_quat_mul_qBasis (a₁ a₂ b₁ b₂ : ℍ[ℝ]) :
    ∑ α : Fin 4, ⟪a₁ * qBasis α * b₁, a₂ * qBasis α * b₂⟫_ℝ =
      4 * ⟪a₁, a₂⟫_ℝ * ⟪b₁, b₂⟫_ℝ := by
  have hterm (α : Fin 4) : ⟪a₁ * qBasis α * b₁, a₂ * qBasis α * b₂⟫_ℝ =
      (star a₂ * a₁ * (qBasis α * (b₁ * star b₂) * star (qBasis α))).re := by
    rw [Quaternion.inner_def]; simp; ring
  simp_rw [hterm]
  rw [← re_sum_fin4, ← Finset.mul_sum, sum_qBasis_mul_mul_star,
    Quaternion.inner_def, Quaternion.inner_def]; simp; ring

variable (ι : V ≃ₗᵢ[ℝ] Im𝕆) (u v : 𝕆)

/-- Basis-independent tensor $\varepsilon_\gamma = \sum_\alpha (\gamma \hat\xi_\alpha) \otimes
\xi_\alpha$ (`eq:epsilon`). -/
noncomputable def epsilonElem (γ : ℍ[ℝ]) : W :=
  let e := stdOrthonormalBasis ℝ (hatB u v)
  ∑ α, (octOfQuat u v γ * (e α).1) ⊗ₜ[ℝ] hatBToV ι u v (e α)
/-- `epsilonElem` as an $\mathbb{R}$-linear map $\mathbb{H} \to W$. -/
noncomputable def epsilonElemLinear : ℍ[ℝ] →ₗ[ℝ] W where
  toFun := epsilonElem ι u v
  map_add' _ _ := by
    simp only [epsilonElem, map_add, add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [epsilonElem, map_smul, smul_mul_assoc, TensorProduct.smul_tmul',
      Finset.smul_sum, RingHom.id_apply]
/-- Evaluation of `epsilonElemLinear`. -/
@[simp, grind =] theorem epsilonElemLinear_apply (γ : ℍ[ℝ]) :
    epsilonElemLinear ι u v γ = epsilonElem ι u v γ := (rfl)

/-- Basis-independent formula for $\varepsilon_\gamma$ in any orthonormal basis of $\hat{B}$. -/
theorem epsilonElem_eq_sum {u v : 𝕆} (huv : IsOrthonormalImagPair u v) {κ : Type*} [Fintype κ]
    (e : OrthonormalBasis κ ℝ (hatB u v)) (γ : ℍ[ℝ]) :
    epsilonElem ι u v γ =
      ∑ α : κ, (quatEmbed huv γ * (e α).1) ⊗ₜ[ℝ] ι.symm ⟨(e α).1, hatB_le_imaginary u v (e α).2⟩ :=
  by
  simp_rw [quatEmbed_apply]
  exact sum_bilin_hatB (stdOrthonormalBasis ℝ (hatB u v)) e <|
    LinearMap.mk₂ ℝ (fun x y ↦ (octOfQuat u v γ * x.1) ⊗ₜ[ℝ] hatBToV ι u v y)
      (fun _ _ _ ↦ by simp [mul_add, TensorProduct.add_tmul])
      (fun _ _ _ ↦ by simp [mul_smul_comm, TensorProduct.smul_tmul'])
      (fun _ _ _ ↦ by simp [map_add, TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [map_smul, TensorProduct.tmul_smul])

/-- $\varepsilon_\gamma \in \hat{B} \otimes B$ for all $\gamma \in \mathbb{H}$. -/
theorem epsilonElem_mem_subBB {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (γ : ℍ[ℝ]) :
    epsilonElem ι u v γ ∈ subBB ι u v := by
  rw [epsilonElem_eq_sum ι huv (stdOrthonormalBasis ℝ (hatB u v))]
  exact Submodule.sum_mem _ fun α _ ↦ tmul_mem_subBB ι
    (quatEmbed_mul_mem_hatB huv (stdOrthonormalBasis ℝ (hatB u v) α).2 γ)
    (by simp [(stdOrthonormalBasis ℝ (hatB u v) α).2])

/-- $K$-invariance of $\varepsilon_\gamma$: every $k \in \mathrm{Stab}_{G_2}(u, v)$ fixes
$\varepsilon_\gamma$. -/
theorem g2Act_epsilonElem {u v : 𝕆} (huv : IsOrthonormalImagPair u v) {k : RingAut 𝕆}
    (hk : k ∈ stabPair u v) (γ : ℍ[ℝ]) :
    g2Act ι k (epsilonElem ι u v γ) = epsilonElem ι u v γ := by
  let e := stdOrthonormalBasis ℝ (hatB u v)
  conv_lhs => rw [epsilonElem_eq_sum ι huv e]
  conv_rhs => rw [epsilonElem_eq_sum ι huv (e.map (hatBAct ⟨k, hk⟩))]
  rw [map_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hfix : k (quatEmbed huv γ) = quatEmbed huv γ :=
    stabPair_fix_quatH hk (by rw [quatEmbed_apply]; exact octOfQuat_mem_quatH u v γ)
  simp only [g2Act_tmul, map_mul, hfix, OrthonormalBasis.map_apply, hatBAct_apply_coe]
  exact congrArg _ (g2ActV_hatBToV ι ⟨k, hk⟩ (e α))

/-- Inner product formula $\langle \varepsilon_{\gamma_1}, \varepsilon_{\gamma_2} \rangle_W =
4 \langle \gamma_1, \gamma_2 \rangle_{\mathbb{H}}$. -/
theorem inner_epsilonElem {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (γ₁ γ₂ : ℍ[ℝ]) :
    ⟪epsilonElem ι u v γ₁, epsilonElem ι u v γ₂⟫_ℝ = 4 * ⟪γ₁, γ₂⟫_ℝ := by
  obtain ⟨l, ht⟩ := exists_cdTriple_of_orthonormal_pair huv; let e := hatBBasisOfTriple ht
  rw [epsilonElem_eq_sum ι huv e γ₁, epsilonElem_eq_sum ι huv e γ₂]
  change ⟪∑ α, _ ⊗ₜ[ℝ] hatBToV ι u v (e α), ∑ β, _ ⊗ₜ[ℝ] hatBToV ι u v (e β)⟫_ℝ = _
  rw [inner_sum_tmul_hatB]
  have hterm (α : Fin 4) : ⟪quatEmbed huv γ₁ * (e α).1, quatEmbed huv γ₂ * (e α).1⟫_ℝ =
      ⟪1 * qBasis α * γ₁, 1 * qBasis α * γ₂⟫_ℝ := by
    have h1 := hatBEquivQuat_inner ht
      ⟨quatEmbed huv γ₁ * (e α).1, quatEmbed_mul_mem_hatB huv (e α).2 γ₁⟩
      ⟨quatEmbed huv γ₂ * (e α).1, quatEmbed_mul_mem_hatB huv (e α).2 γ₂⟩
    rw [hatBEquivQuat_leftMul ht γ₁ (e α), hatBEquivQuat_leftMul ht γ₂ (e α)] at h1
    simpa [e, hatBBasisOfTriple_apply] using h1
  simp_rw [hterm, sum_inner_quat_mul_qBasis]; rw [Quaternion.inner_def]; simp

/-- Norm-squared formula $\|\varepsilon_\gamma\|_W^2 = 4 |\gamma|^2$. -/
theorem norm_sq_epsilonElem {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (γ : ℍ[ℝ]) :
    ‖epsilonElem ι u v γ‖ ^ 2 = 4 * Quaternion.normSq γ := by
  rw [← real_inner_self_eq_norm_sq, inner_epsilonElem ι huv, Quaternion.inner_self]

/-- Injectivity of `epsilonElemLinear`. -/
theorem epsilonElemLinear_injective {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    Function.Injective (epsilonElemLinear ι u v) := by
  rw [injective_iff_map_eq_zero]; intro γ hγ
  have h0 : ‖epsilonElem ι u v γ‖ ^ 2 = 0 := by rw [← epsilonElemLinear_apply, hγ]; simp
  rw [norm_sq_epsilonElem ι huv] at h0; exact Quaternion.normSq_eq_zero.mp (by linarith)

/-- Basis-independent tensor $w_{X,\gamma} = \sum_\alpha ((X \hat\xi_\alpha) \gamma) \otimes
\xi_\alpha$ (`eq:epsilon`). -/
noncomputable def wElem (X : pairStabDer u v) (γ : ℍ[ℝ]) : W :=
  let e := stdOrthonormalBasis ℝ (hatB u v)
  ∑ α, (X.1 (e α).1 * octOfQuat u v γ) ⊗ₜ[ℝ] hatBToV ι u v (e α)
/-- `wElem` as a bilinear map $\mathfrak{su}(2) \to \mathbb{H} \to W$. -/
noncomputable def wElemBilin : pairStabDer u v →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] W :=
  LinearMap.mk₂ ℝ (wElem ι u v)
    (fun X₁ X₂ γ ↦ by
      simp only [wElem, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      change ((X₁.1 + X₂.1) _ * octOfQuat u v γ) ⊗ₜ[ℝ] _ = _
      rw [LinearMap.add_apply, add_mul, TensorProduct.add_tmul])
    (fun r X γ ↦ by
      simp only [wElem, Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      change ((r • X.1) _ * octOfQuat u v γ) ⊗ₜ[ℝ] _ = _
      rw [LinearMap.smul_apply, smul_mul_assoc, TensorProduct.smul_tmul'])
    (fun _ _ _ ↦ by
      simp only [wElem, map_add, mul_add, TensorProduct.add_tmul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [wElem, map_smul, mul_smul_comm, TensorProduct.smul_tmul', Finset.smul_sum])
/-- Evaluation of `wElemBilin`. -/
@[simp, grind =] theorem wElemBilin_apply (X : pairStabDer u v) (γ : ℍ[ℝ]) :
    wElemBilin ι u v X γ = wElem ι u v X γ := (rfl)

/-- Basis-independent formula for $w_{X,\gamma}$ in any orthonormal basis of $\hat{B}$. -/
theorem wElem_eq_sum {u v : 𝕆} (huv : IsOrthonormalImagPair u v) {κ : Type*} [Fintype κ]
    (e : OrthonormalBasis κ ℝ (hatB u v)) (X : pairStabDer u v) (γ : ℍ[ℝ]) :
    wElem ι u v X γ = ∑ α : κ, (X.1 (e α).1 * quatEmbed huv γ) ⊗ₜ[ℝ]
      ι.symm ⟨(e α).1, hatB_le_imaginary u v (e α).2⟩ := by
  simp_rw [quatEmbed_apply]
  exact sum_bilin_hatB (stdOrthonormalBasis ℝ (hatB u v)) e <|
    LinearMap.mk₂ ℝ (fun x y ↦ (X.1 x.1 * octOfQuat u v γ) ⊗ₜ[ℝ] hatBToV ι u v y)
      (fun _ _ _ ↦ by simp [map_add, add_mul, TensorProduct.add_tmul])
      (fun _ _ _ ↦ by simp [map_smul, smul_mul_assoc, TensorProduct.smul_tmul'])
      (fun _ _ _ ↦ by simp [map_add, TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [map_smul, TensorProduct.tmul_smul])

/-- $w_{X,\gamma} \in \hat{B} \otimes B$ for all $X \in \mathrm{pairStabDer}\,u\,v$ and
$\gamma \in \mathbb{H}$. -/
theorem wElem_mem_subBB {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (X : pairStabDer u v)
    (γ : ℍ[ℝ]) : wElem ι u v X γ ∈ subBB ι u v := by
  rw [wElem_eq_sum ι huv (stdOrthonormalBasis ℝ (hatB u v))]
  exact Submodule.sum_mem _ fun α _ ↦ tmul_mem_subBB ι
    (mul_quatEmbed_mem_hatB huv (pairStabDer_mem_hatB huv X
      (stdOrthonormalBasis ℝ (hatB u v) α).2) γ) (by simp [(stdOrthonormalBasis ℝ (hatB u v) α).2])

/-- $K$-equivariance of $w_{X,\gamma}$: $k \cdot w_{X,\gamma} = w_{\mathrm{Ad}_k X,\gamma}$. -/
theorem g2Act_wElem {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (k : stabPair u v)
    (X : pairStabDer u v) (γ : ℍ[ℝ]) :
    g2Act ι k.1 (wElem ι u v X γ) = wElem ι u v (pairStabAd k X) γ := by
  let e := stdOrthonormalBasis ℝ (hatB u v)
  conv_lhs => rw [wElem_eq_sum ι huv e X γ]
  conv_rhs => rw [wElem_eq_sum ι huv (e.map (hatBAct k)) (pairStabAd k X) γ]
  rw [map_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hfix : k.1 (quatEmbed huv γ) = quatEmbed huv γ :=
    stabPair_fix_quatH k.2 (by rw [quatEmbed_apply]; exact octOfQuat_mem_quatH u v γ)
  have hX : (pairStabAd k X : Module.End ℝ 𝕆) (k.1 (e α).1) = k.1 (X.1 (e α).1) := by
    simp [pairStabAd_apply]
  simp only [g2Act_tmul, map_mul, hfix, OrthonormalBasis.map_apply, hatBAct_apply_coe, hX]
  exact congrArg _ (g2ActV_hatBToV ι k (e α))

private lemma hatBEquivQuat_wTerm {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l) (x : imQuat)
    (γ : ℍ[ℝ]) (α : Fin 4) :
    let e := hatBBasisOfTriple ht
    hatBEquivQuat ht ⟨(tripleImQuatDer ht x : Module.End ℝ 𝕆) (e α).1 *
      quatEmbed ht.isOrthonormalImagPair γ,
      mul_quatEmbed_mem_hatB ht.isOrthonormalImagPair
        (pairStabDer_mem_hatB ht.isOrthonormalImagPair (tripleImQuatDer ht x) (e α).2) γ⟩ =
      x.1 * qBasis α * star γ := by
  intro e
  rw [hatBEquivQuat_rightMul ht γ
      ⟨_, pairStabDer_mem_hatB ht.isOrthonormalImagPair (tripleImQuatDer ht x) (e α).2⟩,
    hatBEquivQuat_tripleImQuatDer ht x (e α)]
  simp [e, hatBBasisOfTriple_apply]

/-- Orthogonality $\langle \varepsilon_{\gamma_1}, w_{X,\gamma_2} \rangle_W = 0$. -/
theorem inner_epsilonElem_wElem {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (γ₁ γ₂ : ℍ[ℝ])
    (X : pairStabDer u v) : ⟪epsilonElem ι u v γ₁, wElem ι u v X γ₂⟫_ℝ = 0 := by
  obtain ⟨l, ht⟩ := exists_cdTriple_of_orthonormal_pair huv
  set x := (tripleImQuatDer ht).symm X; let e := hatBBasisOfTriple ht
  rw [show X = tripleImQuatDer ht x from ((tripleImQuatDer ht).apply_symm_apply X).symm,
    epsilonElem_eq_sum ι huv e γ₁, wElem_eq_sum ι huv e _ γ₂]
  change ⟪∑ α, _ ⊗ₜ[ℝ] hatBToV ι u v (e α), ∑ β, _ ⊗ₜ[ℝ] hatBToV ι u v (e β)⟫_ℝ = _
  rw [inner_sum_tmul_hatB]
  have hterm (α : Fin 4) : ⟪quatEmbed huv γ₁ * (e α).1,
      (tripleImQuatDer ht x : Module.End ℝ 𝕆) (e α).1 * quatEmbed huv γ₂⟫_ℝ =
      ⟪1 * qBasis α * γ₁, x.1 * qBasis α * star γ₂⟫_ℝ := by
    have h1 := hatBEquivQuat_inner ht
      ⟨quatEmbed huv γ₁ * (e α).1, quatEmbed_mul_mem_hatB huv (e α).2 γ₁⟩
      ⟨(tripleImQuatDer ht x : Module.End ℝ 𝕆) (e α).1 * quatEmbed huv γ₂,
        mul_quatEmbed_mem_hatB huv (pairStabDer_mem_hatB huv (tripleImQuatDer ht x) (e α).2) γ₂⟩
    rw [hatBEquivQuat_leftMul ht γ₁ (e α), hatBEquivQuat_wTerm ht x γ₂ α] at h1
    simpa [e, hatBBasisOfTriple_apply] using h1
  simp_rw [hterm, sum_inner_quat_mul_qBasis]
  rw [Quaternion.inner_def]; simp [mem_imQuat_iff.mp x.2]

private lemma inner_wElem_tripleImQuatDer {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l)
    (x₁ x₂ : imQuat) (γ₁ γ₂ : ℍ[ℝ]) :
    ⟪wElem ι u v (tripleImQuatDer ht x₁) γ₁, wElem ι u v (tripleImQuatDer ht x₂) γ₂⟫_ℝ =
      4 * ⟪x₁.1, x₂.1⟫_ℝ * ⟪γ₁, γ₂⟫_ℝ := by
  have huv := ht.isOrthonormalImagPair; let e := hatBBasisOfTriple ht
  rw [wElem_eq_sum ι huv e _ γ₁, wElem_eq_sum ι huv e _ γ₂]
  change ⟪∑ α, _ ⊗ₜ[ℝ] hatBToV ι u v (e α), ∑ β, _ ⊗ₜ[ℝ] hatBToV ι u v (e β)⟫_ℝ = _
  rw [inner_sum_tmul_hatB]
  have hterm (α : Fin 4) :
      ⟪(tripleImQuatDer ht x₁ : Module.End ℝ 𝕆) (e α).1 * quatEmbed huv γ₁,
        (tripleImQuatDer ht x₂ : Module.End ℝ 𝕆) (e α).1 * quatEmbed huv γ₂⟫_ℝ =
      ⟪x₁.1 * qBasis α * star γ₁, x₂.1 * qBasis α * star γ₂⟫_ℝ := by
    have h1 := hatBEquivQuat_inner ht
      ⟨(tripleImQuatDer ht x₁ : Module.End ℝ 𝕆) (e α).1 * quatEmbed huv γ₁,
        mul_quatEmbed_mem_hatB huv (pairStabDer_mem_hatB huv (tripleImQuatDer ht x₁) (e α).2) γ₁⟩
      ⟨(tripleImQuatDer ht x₂ : Module.End ℝ 𝕆) (e α).1 * quatEmbed huv γ₂,
        mul_quatEmbed_mem_hatB huv (pairStabDer_mem_hatB huv (tripleImQuatDer ht x₂) (e α).2) γ₂⟩
    rw [hatBEquivQuat_wTerm ht x₁ γ₁ α, hatBEquivQuat_wTerm ht x₂ γ₂ α] at h1; exact h1
  simp_rw [hterm, sum_inner_quat_mul_qBasis]
  rw [show ⟪star γ₁, star γ₂⟫_ℝ = ⟪γ₁, γ₂⟫_ℝ by
    rw [Quaternion.inner_def, Quaternion.inner_def]; simp]

end EpsilonAndW

/-! ### Isotypic sectors $W_{\mathbf{1}}, W_{\mathbf{3}}, W_{\mathbf{4}}$ (`lem:su2-branching`,
`thm:sectors` (a)–(c)) -/

section Sectors
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "W" => 𝕆 ⊗[ℝ] V
variable (ι : V ≃ₗᵢ[ℝ] Im𝕆) (u v : 𝕆)

/-- Fixed sector $W_{\mathbf{1}} = W^K = \{w \in W : \forall k \in K,\; k \cdot w = w\}$. -/
def sectorW1 : Submodule ℝ W where
  carrier := {w : W | ∀ k ∈ stabPair u v, g2Act ι k w = w}
  zero_mem' _ _ := map_zero _
  add_mem' h₁ h₂ k hk := by rw [map_add, h₁ k hk, h₂ k hk]
  smul_mem' _ _ hw k hk := by rw [map_smul, hw k hk]
/-- Membership criterion in `sectorW1`. -/
@[simp, grind =] theorem mem_sectorW1_iff {u v : 𝕆} {w : W} :
    w ∈ sectorW1 ι u v ↔ ∀ k ∈ stabPair u v, g2Act ι k w = w := Iff.rfl
/-- Three-sector $W_{\mathbf{3}} = \mathrm{range}(X \otimes \gamma \mapsto w_{X,\gamma})$. -/
noncomputable def sectorW3 : Submodule ℝ W :=
  LinearMap.range (TensorProduct.lift (wElemBilin ι u v))
/-- Defining formula for `sectorW3`. -/
theorem sectorW3_def :
    sectorW3 ι u v = LinearMap.range (TensorProduct.lift (wElemBilin ι u v)) := (rfl)
/-- Every $w_{X,\gamma}$ belongs to `sectorW3`. -/
theorem wElem_mem_sectorW3 (X : pairStabDer u v) (γ : ℍ[ℝ]) :
    wElem ι u v X γ ∈ sectorW3 ι u v := ⟨X ⊗ₜ[ℝ] γ, rfl⟩
/-- Four-sector $W_{\mathbf{4}} = (\mathbb{H} \otimes B) \oplus (\hat{B} \otimes A)$. -/
noncomputable def sectorW4 : Submodule ℝ W := subHB ι u v ⊔ subBA ι u v
/-- Defining formula for `sectorW4`. -/
theorem sectorW4_def : sectorW4 ι u v = subHB ι u v ⊔ subBA ι u v := (rfl)

private noncomputable def imQuatBasis : Module.Basis (Fin 3) ℝ imQuat := by
  let vec : Fin 3 → imQuat := fun i ↦ ⟨qImagBasis i, by
    rw [mem_imQuat_iff]; fin_cases i <;> simp [qImagBasis_def, qi_def, qj_def, qk_def]⟩
  have hli : LinearIndependent ℝ vec := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have hc' := congrArg Subtype.val hc
    simp only [Fin.sum_univ_three, ZeroMemClass.coe_zero, Submodule.coe_add,
      SetLike.val_smul] at hc'
    fin_cases i
    · simpa [vec, qImagBasis_def, qi_def, qj_def, qk_def] using congrArg QuaternionAlgebra.imI hc'
    · simpa [vec, qImagBasis_def, qi_def, qj_def, qk_def] using congrArg QuaternionAlgebra.imJ hc'
    · simpa [vec, qImagBasis_def, qi_def, qj_def, qk_def] using congrArg QuaternionAlgebra.imK hc'
  refine Module.Basis.mk hli fun x _ ↦ ?_
  have hx : x = x.1.imI • vec 0 + x.1.imJ • vec 1 + x.1.imK • vec 2 := Subtype.ext <| by
    ext <;> simp [vec, qImagBasis_def, qi_def, qj_def, qk_def, mem_imQuat_iff.mp x.2]
  rw [hx]; refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

private def qBasisUnitary (c : Fin 4) : unitary ℍ[ℝ] :=
  ⟨qBasis c, by rw [Unitary.mem_iff]; fin_cases c <;>
    exact ⟨by ext <;> simp [qBasis_def, qi_def, qj_def, qk_def],
      by ext <;> simp [qBasis_def, qi_def, qj_def, qk_def]⟩⟩

/-- Any $K$-commuting endomorphism of $W$ preserves $W_{\mathbf{1}}$. -/
theorem mapsTo_sectorW1_of_comm_stabPair {u v : 𝕆} {T : Module.End ℝ W}
    (hT : ∀ k ∈ stabPair u v, ∀ w : W, T (g2Act ι k w) = g2Act ι k (T w)) :
    ∀ w ∈ sectorW1 ι u v, T w ∈ sectorW1 ι u v := fun w hw k hk ↦ by rw [← hT k hk w, hw k hk]
/-- `structureOp ι` preserves $W_{\mathbf{1}}$. -/
theorem structureOp_mapsTo_sectorW1 : ∀ w ∈ sectorW1 ι u v, structureOp ι w ∈ sectorW1 ι u v :=
  mapsTo_sectorW1_of_comm_stabPair ι fun k _ ↦ structureOp_g2Act ι k
/-- `octRightMul V p` ($p \in \mathbb{H}$) preserves $W_{\mathbf{1}}$. -/
theorem octRightMul_mapsTo_sectorW1 {u v p : 𝕆} (hp : p ∈ quatH u v) :
    ∀ w ∈ sectorW1 ι u v, octRightMul V p w ∈ sectorW1 ι u v :=
  mapsTo_sectorW1_of_comm_stabPair ι fun _ hk _ ↦ by
    rw [g2Act_octRightMul, stabPair_fix_quatH hk hp]
/-- `twoStepPencil ι u v a` preserves $W_{\mathbf{1}}$. -/
theorem twoStepPencil_mapsTo_sectorW1 (a : Fin 4 → ℝ) :
    ∀ w ∈ sectorW1 ι u v, twoStepPencil ι u v a w ∈ sectorW1 ι u v :=
  mapsTo_sectorW1_of_comm_stabPair ι fun _ hk _ ↦ by
    obtain ⟨hku, hkv⟩ := mem_stabPair_iff.mp hk; rw [g2Act_twoStepPencil, hku, hkv]
/-- The plane stabilizer $\Gamma$ preserves $W_{\mathbf{1}}$. -/
theorem g2Act_mapsTo_sectorW1 {u v : 𝕆} {g : RingAut 𝕆} (hg : g ∈ planeStab u v) :
    ∀ w ∈ sectorW1 ι u v, g2Act ι g w ∈ sectorW1 ι u v := fun w hw k hk ↦ by
  have heq : g2Act ι k (g2Act ι g w) = g2Act ι g (g2Act ι (g⁻¹ * k * g) w) := by
    have h1 := LinearIsometryEquiv.congr_fun (g2Act_mul ι k g) w
    have h2 := LinearIsometryEquiv.congr_fun (g2Act_mul ι g (g⁻¹ * k * g)) w
    rw [show k * g = g * (g⁻¹ * k * g) by group] at h1; exact h1.symm.trans h2
  rw [heq, hw _ (planeStab_conj_stabPair hg hk)]

private lemma g2Act_mapsTo_tensorSub_aux {S : Submodule ℝ 𝕆} {T : Submodule ℝ V} {g : RingAut 𝕆}
    (hS : ∀ p ∈ S, g p ∈ S) (hT : ∀ x ∈ T, g2ActV ι g x ∈ T) :
    ∀ w ∈ tensorSub S T, g2Act ι g w ∈ tensorSub S T := by
  rintro _ ⟨z, rfl⟩; induction z using TensorProduct.inductionOn with
  | tmul p x =>
    rw [TensorProduct.map_tmul, Submodule.coe_subtype, Submodule.coe_subtype, g2Act_tmul]
    exact ⟨⟨g p.1, hS p.1 p.2⟩ ⊗ₜ[ℝ] ⟨g2ActV ι g x.1, hT x.1 x.2⟩, rfl⟩
  | add _ _ h₁ h₂ => rw [map_add, map_add]; exact Submodule.add_mem _ h₁ h₂

section SectorStructure
variable {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
include huv

private lemma lift_wElemBilin_injective :
    Function.Injective (TensorProduct.lift (wElemBilin ι u v)) := by
  obtain ⟨l, ht⟩ := exists_cdTriple_of_orthonormal_pair huv
  let bDer := imQuatBasis.map (tripleImQuatDer ht); let bTen := bDer.tensorProduct qRealBasis
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz
  have hcoord (p : Fin 3 × Fin 4) : bTen.repr z p = 0 := by
    have hinner : ⟪TensorProduct.lift (wElemBilin ι u v) z,
        wElem ι u v (bDer p.1) (qBasis p.2)⟫_ℝ = 0 := by
      rw [LinearMap.mem_ker.mp hz, inner_zero_left]
    conv_lhs at hinner => rw [← bTen.sum_repr z]
    simp only [map_sum, map_smul, sum_inner] at hinner
    have hterm (q : Fin 3 × Fin 4) :
        ⟪bTen.repr z q • TensorProduct.lift (wElemBilin ι u v) (bTen q),
          wElem ι u v (bDer p.1) (qBasis p.2)⟫_ℝ = if q = p then bTen.repr z q * 4 else 0 := by
      rw [inner_smul_left, RCLike.conj_to_real]; rcases q with ⟨q1, q2⟩
      rw [show TensorProduct.lift (wElemBilin ι u v) (bTen (q1, q2)) =
        wElem ι u v (bDer q1) (qBasis q2) by simp [bTen, Module.Basis.tensorProduct_apply]]
      change bTen.repr z (q1, q2) *
        ⟪wElem ι u v (tripleImQuatDer ht (imQuatBasis q1)) (qBasis q2),
          wElem ι u v (tripleImQuatDer ht (imQuatBasis p.1)) (qBasis p.2)⟫_ℝ = _
      rw [inner_wElem_tripleImQuatDer ι ht,
        show ⟪(imQuatBasis q1 : ℍ[ℝ]), (imQuatBasis p.1 : ℍ[ℝ])⟫_ℝ = if q1 = p.1 then 1 else 0
          by simp [imQuatBasis, inner_qImagBasis], inner_qBasis]
      by_cases hqp : (q1, q2) = p
      · subst hqp; simp
      · rcases (by by_contra h; push Not at h; exact hqp (Prod.ext h.1 h.2) :
          q1 ≠ p.1 ∨ q2 ≠ p.2) with hne | hne <;> simp [hqp, hne]
    simp_rw [hterm] at hinner
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hinner; linarith
  rw [← bTen.sum_repr z]; simp [hcoord]

/-- $K$-equivariant isomorphism $\mathfrak{su}(2) \otimes_{\mathbb{R}} \mathbb{H} \simeq
W_{\mathbf{3}}$ sending $X \otimes \gamma \mapsto w_{X,\gamma}$ (`thm:sectors` (b)). -/
noncomputable def sectorW3Equiv : pairStabDer u v ⊗[ℝ] ℍ[ℝ] ≃ₗ[ℝ] sectorW3 ι u v :=
  LinearEquiv.ofInjective (TensorProduct.lift (wElemBilin ι u v)) (lift_wElemBilin_injective ι huv)
/-- Action of `sectorW3Equiv` on pure tensors. -/
@[simp, grind =] theorem sectorW3Equiv_tmul (X : pairStabDer u v) (γ : ℍ[ℝ]) :
    (sectorW3Equiv ι huv (X ⊗ₜ[ℝ] γ) : W) = wElem ι u v X γ := (rfl)
/-- $K$-equivariance of `sectorW3Equiv`. -/
theorem sectorW3Equiv_g2Act (k : stabPair u v) (z : pairStabDer u v ⊗[ℝ] ℍ[ℝ]) :
    g2Act ι k.1 (sectorW3Equiv ι huv z).1 =
      (sectorW3Equiv ι huv ((pairStabAdEquiv k).toLinearMap.rTensor ℍ[ℝ] z)).1 := by
  induction z using TensorProduct.inductionOn with
  | tmul X γ => simp [g2Act_wElem ι huv]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
/-- $W_{\mathbf{3}} \subset \hat{B} \otimes B$ (`thm:sectors` (b)). -/
theorem sectorW3_le_subBB : sectorW3 ι u v ≤ subBB ι u v := by
  rintro _ ⟨z, rfl⟩; induction z using TensorProduct.inductionOn with
  | tmul X γ => exact wElem_mem_subBB ι huv X γ
  | add _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
/-- $W_{\mathbf{3}} \subset W_-$ (`thm:sectors` (b)). -/
theorem sectorW3_le_halfMinus : sectorW3 ι u v ≤ halfMinus V u v :=
  (sectorW3_le_subBB ι huv).trans (subBA_sup_subBB_eq_halfMinus ι huv ▸ le_sup_right)
/-- Real dimension $\dim_{\mathbb{R}} W_{\mathbf{3}} = 12$ (`thm:sectors` (b)). -/
theorem finrank_sectorW3 : Module.finrank ℝ (sectorW3 ι u v) = 12 := by
  obtain ⟨l, ht⟩ := exists_cdTriple_of_orthonormal_pair huv
  rw [← (sectorW3Equiv ι huv).finrank_eq, Module.finrank_tensorProduct,
    (tripleImQuatDer ht).symm.finrank_eq, Module.finrank_eq_card_basis imQuatBasis,
    Module.finrank_eq_card_basis qRealBasis]; norm_num
/-- Orthogonality $\mathrm{range}(\varepsilon) \perp W_{\mathbf{3}}$. -/
theorem range_epsilonElem_le_orthogonal_sectorW3 :
    LinearMap.range (epsilonElemLinear ι u v) ≤ (sectorW3 ι u v)ᗮ := by
  rintro _ ⟨γ, rfl⟩; rw [Submodule.mem_orthogonal]; rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul X γ₂ => rw [real_inner_comm]; exact inner_epsilonElem_wElem ι huv γ γ₂ X
  | add _ _ h₁ h₂ => rw [map_add, inner_add_left, h₁, h₂, add_zero]
/-- Orthogonal splitting $\hat{B} \otimes B = \mathrm{range}(\varepsilon) \oplus W_{\mathbf{3}}$. -/
theorem range_epsilonElem_sup_sectorW3_eq_subBB :
    LinearMap.range (epsilonElemLinear ι u v) ⊔ sectorW3 ι u v = subBB ι u v := by
  have := finiteDimensional_of_iso ι
  have hle : LinearMap.range (epsilonElemLinear ι u v) ⊔ sectorW3 ι u v ≤ subBB ι u v :=
    sup_le (by rintro _ ⟨γ, rfl⟩; exact epsilonElem_mem_subBB ι huv γ) (sectorW3_le_subBB ι huv)
  have hfin : Module.finrank ℝ (LinearMap.range (epsilonElemLinear ι u v)) = 4 := by
    rw [LinearMap.finrank_range_of_inj (epsilonElemLinear_injective ι huv),
      Module.finrank_eq_card_basis qRealBasis]; norm_num
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range (epsilonElemLinear ι u v)) (sectorW3 ι u v)
  rw [hfin, finrank_sectorW3 ι huv,
    inf_eq_bot_of_orth (range_epsilonElem_le_orthogonal_sectorW3 ι huv), finrank_bot, add_zero]
    at hsum
  exact Submodule.eq_of_le_of_finrank_eq hle (hsum.trans (finrank_subBB ι huv).symm)
/-- Real dimension $\dim_{\mathbb{R}} W_{\mathbf{4}} = 28$ (`thm:sectors` (c)). -/
theorem finrank_sectorW4 : Module.finrank ℝ (sectorW4 ι u v) = 28 := by
  have := finiteDimensional_of_iso ι
  have h := Submodule.finrank_sup_add_finrank_inf_eq (subHB ι u v) (subBA ι u v)
  rw [← sectorW4_def, inf_eq_bot_of_orth (subHB_le_orthogonal_subBA ι u v), finrank_bot, add_zero,
    finrank_subHB ι huv, finrank_subBA ι huv] at h; exact h
/-- Every $k \in K$ acts trivially on $\mathbb{H} \otimes A$. -/
theorem g2Act_of_mem_subHA {k : RingAut 𝕆} (hk : k ∈ stabPair u v) {w : W}
    (hw : w ∈ subHA ι u v) : g2Act ι k w = w := by
  obtain ⟨z, rfl⟩ := hw; induction z using TensorProduct.inductionOn with
  | tmul p x =>
    have hx : g2ActV ι k x.1 = x.1 := ι.injective <| Subtype.ext <| by
      rw [coe_apply_g2ActV]; have hxA := (mem_subA_iff ι).mp x.2
      rw [hatA_eq_quatH_inf_imaginary huv] at hxA; exact stabPair_fix_quatH hk hxA.1
    simp [TensorProduct.map_tmul, stabPair_fix_quatH hk p.2, hx]
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

private lemma sector_eigenspace_specs {l : 𝕆} (ht : IsCayleyDicksonTriple u v l) :
    let k₀ := tripleSp1 ht (-1 : unitary ℍ[ℝ])
    let avg : W → W := fun w ↦ ∑ c : Fin 4, g2Act ι (tripleSp1 ht (qBasisUnitary c)).1 w
    (∀ w ∈ subHA ι u v ⊔ LinearMap.range (epsilonElemLinear ι u v),
      g2Act ι k₀.1 w = w ∧ avg w = (4 : ℝ) • w) ∧
    (∀ w ∈ sectorW3 ι u v, g2Act ι k₀.1 w = w ∧ avg w = 0) ∧
    (∀ w ∈ sectorW4 ι u v, g2Act ι k₀.1 w = -w) := by
  intro k₀ avg
  have hkB (ξ : 𝕆) (hξ : ξ ∈ hatB u v) : k₀.1 ξ = -ξ := by
    have h := hatBEquivQuat_tripleSp1 ht (-1 : unitary ℍ[ℝ]) ⟨ξ, hξ⟩
    exact congrArg Subtype.val ((hatBEquivQuat ht).injective <|
      show hatBEquivQuat ht (hatBAct k₀ ⟨ξ, hξ⟩) = hatBEquivQuat ht (-⟨ξ, hξ⟩) by
        rw [h, map_neg]; change (-1 : ℍ[ℝ]) * _ = _; simp)
  have hksubB (x : V) (hx : x ∈ subB ι u v) : g2ActV ι k₀.1 x = -x :=
    ι.injective <| Subtype.ext <| by
      rw [coe_apply_g2ActV, map_neg, Submodule.coe_neg]; exact hkB _ ((mem_subB_iff ι).mp hx)
  have hksubA (x : V) (hx : x ∈ subA ι u v) : g2ActV ι k₀.1 x = x :=
    ι.injective <| Subtype.ext <| by
      rw [coe_apply_g2ActV]; have hxA := (mem_subA_iff ι).mp hx
      rw [hatA_eq_quatH_inf_imaginary huv] at hxA; exact stabPair_fix_quatH k₀.2 hxA.1
  have hBB (w : W) (hw : w ∈ subBB ι u v) : g2Act ι k₀.1 w = w := by
    obtain ⟨z, rfl⟩ := hw; induction z using TensorProduct.inductionOn with
    | tmul p x => simp [TensorProduct.map_tmul, hkB p.1 p.2, hksubB x.1 x.2,
        TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  have hW4 (w : W) (hw : w ∈ sectorW4 ι u v) : g2Act ι k₀.1 w = -w := by
    obtain ⟨_, ⟨z₁, rfl⟩, _, ⟨z₂, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hw
    clear hw; rw [map_add, neg_add]; congr 1
    · induction z₁ using TensorProduct.inductionOn with
      | tmul p x => simp [TensorProduct.map_tmul, stabPair_fix_quatH k₀.2 p.2, hksubB x.1 x.2,
          TensorProduct.tmul_neg]
      | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, neg_add]
    · induction z₂ using TensorProduct.inductionOn with
      | tmul p x => simp [TensorProduct.map_tmul, hkB p.1 p.2, hksubA x.1 x.2,
          TensorProduct.neg_tmul]
      | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, neg_add]
  have hW1 (w : W) (hw : w ∈ subHA ι u v ⊔ LinearMap.range (epsilonElemLinear ι u v)) :
      ∀ k ∈ stabPair u v, g2Act ι k w = w := fun k hk ↦ by
    obtain ⟨a, ha, _, ⟨γ, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add, g2Act_of_mem_subHA ι huv hk ha, epsilonElemLinear_apply,
      g2Act_epsilonElem ι huv hk]
  refine ⟨fun w hw ↦ ⟨hW1 w hw k₀.1 k₀.2, by
      have ht' (c : Fin 4) := hW1 w hw _ (tripleSp1 ht (qBasisUnitary c)).2
      simp only [avg, ht', Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ]; norm_num⟩,
    fun w hw ↦ ⟨hBB w (sectorW3_le_subBB ι huv hw), ?_⟩, hW4⟩
  obtain ⟨z, rfl⟩ := hw; induction z using TensorProduct.inductionOn with
  | tmul X γ =>
    set x := (tripleImQuatDer ht).symm X
    have hX : X = tripleImQuatDer ht x := ((tripleImQuatDer ht).apply_symm_apply X).symm
    rw [TensorProduct.lift.tmul, wElemBilin_apply]
    simp only [avg]; simp_rw [g2Act_wElem ι huv, hX, pairStabAd_tripleImQuatDer ht]
    let f : Fin 4 → imQuat := fun c ↦ ⟨(qBasisUnitary c).1 * x.1 * star (qBasisUnitary c).1, by
      rw [mem_imQuat_iff]; simp [mem_imQuat_iff.mp x.2]; ring⟩
    have hsum : ∑ c : Fin 4, f c = 0 := Subtype.ext <| by
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      change ∑ c : Fin 4, qBasis c * x.1 * star (qBasis c) = 0
      rw [sum_qBasis_mul_mul_star]; simp [mem_imQuat_iff.mp x.2]
    calc ∑ c : Fin 4, wElem ι u v (tripleImQuatDer ht (f c)) γ
      _ = (wElemBilin ι u v).flip γ (tripleImQuatDer ht (∑ c : Fin 4, f c)) := by simp [map_sum]
      _ = 0 := by rw [hsum, map_zero, map_zero]
  | add _ _ h₁ h₂ => simp only [avg, map_add, Finset.sum_add_distrib, h₁, h₂, add_zero]

private lemma decomp_W_tri (w : W) :
    ∃ w₁ ∈ subHA ι u v ⊔ LinearMap.range (epsilonElemLinear ι u v),
    ∃ w₃ ∈ sectorW3 ι u v, ∃ w₄ ∈ sectorW4 ι u v, w = w₁ + w₃ + w₄ := by
  have hspan : (subHA ι u v ⊔ LinearMap.range (epsilonElemLinear ι u v)) ⊔
      sectorW3 ι u v ⊔ sectorW4 ι u v = ⊤ := by
    rw [sup_assoc (subHA ι u v), range_epsilonElem_sup_sectorW3_eq_subBB ι huv, sectorW4_def,
      ← subHA_sup_subHB_sup_subBA_sup_subBB ι huv]; ac_rfl
  obtain ⟨w₁₃, hw₁₃, w₄, hw₄, hw⟩ := Submodule.mem_sup.mp (hspan.symm ▸ Submodule.mem_top)
  obtain ⟨w₁, hw₁, w₃, hw₃, hw₁₃eq⟩ := Submodule.mem_sup.mp hw₁₃
  exact ⟨w₁, hw₁, w₃, hw₃, w₄, hw₄, (hw₁₃eq ▸ hw).symm⟩

omit huv in
private lemma eq_zero_of_sub_neg {a b : W} (h : a + -b = a + b) : b = 0 :=
  (smul_eq_zero.mp (show (2 : ℝ) • b = 0 by
    have := congrArg (fun x ↦ (a + b) - x) h
    calc (2 : ℝ) • b = (a + b) - (a + -b) := by module
      _ = 0 := by rw [this, sub_self])).resolve_left two_ne_zero

/-- Explicit description $W_{\mathbf{1}} = (\mathbb{H}\otimes A) \oplus \mathrm{range}(\varepsilon)$
(`thm:sectors` (a)). -/
theorem sectorW1_eq_subHA_sup_range_epsilonElem :
    sectorW1 ι u v = subHA ι u v ⊔ LinearMap.range (epsilonElemLinear ι u v) := by
  refine le_antisymm ?_ (sup_le (fun w hw k hk ↦ g2Act_of_mem_subHA ι huv hk hw)
    (by rintro _ ⟨γ, rfl⟩ k hk; exact g2Act_epsilonElem ι huv hk γ))
  obtain ⟨l, ht⟩ := exists_cdTriple_of_orthonormal_pair huv
  obtain ⟨h1, h3, h4⟩ := sector_eigenspace_specs ι huv ht
  intro w hw; obtain ⟨w₁, hw₁, w₃, hw₃, w₄, hw₄, rfl⟩ := decomp_W_tri ι huv w
  have hk0 := hw _ (tripleSp1 ht (-1 : unitary ℍ[ℝ])).2
  rw [map_add, map_add, (h1 w₁ hw₁).1, (h3 w₃ hw₃).1, h4 w₄ hw₄] at hk0
  rw [eq_zero_of_sub_neg hk0, add_zero] at hw ⊢
  have havg1 : ∑ c : Fin 4, g2Act ι (tripleSp1 ht (qBasisUnitary c)).1 (w₁ + w₃) =
      (4 : ℝ) • (w₁ + w₃) := by
    have ht' (c : Fin 4) := hw _ (tripleSp1 ht (qBasisUnitary c)).2
    simp only [ht', Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ]; norm_num
  have havg2 : ∑ c : Fin 4, g2Act ι (tripleSp1 ht (qBasisUnitary c)).1 (w₁ + w₃) =
      (4 : ℝ) • w₁ := by
    simp only [map_add, Finset.sum_add_distrib, (h1 w₁ hw₁).2, (h3 w₃ hw₃).2, add_zero]
  have hw3 : w₃ = 0 := (smul_eq_zero.mp (show (4 : ℝ) • w₃ = 0 by
    have := havg1.symm.trans havg2; rw [smul_add] at this
    exact add_left_cancel (this.trans (add_zero _).symm))).resolve_left (by norm_num)
  rw [hw3, add_zero]; exact hw₁

/-- Orthogonality $\mathbb{H} \otimes A \perp \mathrm{range}(\varepsilon)$. -/
theorem subHA_le_orthogonal_range_epsilonElem :
    subHA ι u v ≤ (LinearMap.range (epsilonElemLinear ι u v))ᗮ :=
  (subHA_le_orthogonal_subBB ι u v).trans
    (Submodule.orthogonal_le (by rintro _ ⟨γ, rfl⟩; exact epsilonElem_mem_subBB ι huv γ))
/-- Real dimension $\dim_{\mathbb{R}} W_{\mathbf{1}} = 16$ (`thm:sectors` (a)). -/
theorem finrank_sectorW1 : Module.finrank ℝ (sectorW1 ι u v) = 16 := by
  have := finiteDimensional_of_iso ι; rw [sectorW1_eq_subHA_sup_range_epsilonElem ι huv]
  have hfin : Module.finrank ℝ (LinearMap.range (epsilonElemLinear ι u v)) = 4 := by
    rw [LinearMap.finrank_range_of_inj (epsilonElemLinear_injective ι huv),
      Module.finrank_eq_card_basis qRealBasis]; norm_num
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (subHA ι u v) (LinearMap.range (epsilonElemLinear ι u v))
  rw [finrank_subHA ι huv, hfin, inf_eq_bot_of_orth (subHA_le_orthogonal_range_epsilonElem ι huv),
    finrank_bot, add_zero] at h; exact h
/-- Orthogonality $W_{\mathbf{1}} \perp W_{\mathbf{3}}$. -/
theorem sectorW1_le_orthogonal_sectorW3 : sectorW1 ι u v ≤ (sectorW3 ι u v)ᗮ := by
  rw [sectorW1_eq_subHA_sup_range_epsilonElem ι huv]
  exact sup_le
    ((subHA_le_orthogonal_subBB ι u v).trans (Submodule.orthogonal_le (sectorW3_le_subBB ι huv)))
    (range_epsilonElem_le_orthogonal_sectorW3 ι huv)
/-- Orthogonality $W_{\mathbf{1}} \perp W_{\mathbf{4}}$. -/
theorem sectorW1_le_orthogonal_sectorW4 : sectorW1 ι u v ≤ (sectorW4 ι u v)ᗮ := by
  rw [sectorW1_eq_subHA_sup_range_epsilonElem ι huv, sectorW4_def]
  exact sup_le (le_orth_sup (subHA_le_orthogonal_subHB ι huv) (subHA_le_orthogonal_subBA ι u v))
    ((by rintro _ ⟨γ, rfl⟩; exact epsilonElem_mem_subBB ι huv γ :
        LinearMap.range (epsilonElemLinear ι u v) ≤ subBB ι u v).trans
      (le_orth_sup (orth_symm (subHB_le_orthogonal_subBB ι u v))
        (orth_symm (subBA_le_orthogonal_subBB ι huv))))
/-- Orthogonality $W_{\mathbf{3}} \perp W_{\mathbf{4}}$. -/
theorem sectorW3_le_orthogonal_sectorW4 : sectorW3 ι u v ≤ (sectorW4 ι u v)ᗮ :=
  sectorW4_def ι u v ▸ (sectorW3_le_subBB ι huv).trans
    (le_orth_sup (orth_symm (subHB_le_orthogonal_subBB ι u v))
      (orth_symm (subBA_le_orthogonal_subBB ι huv)))
/-- Characterization $W_{\mathbf{3}} = (\hat{B} \otimes B) \cap W_{\mathbf{1}}^\perp$. -/
theorem sectorW3_eq_subBB_inf_orthogonal_sectorW1 :
    sectorW3 ι u v = subBB ι u v ⊓ (sectorW1 ι u v)ᗮ := by
  refine le_antisymm (le_inf (sectorW3_le_subBB ι huv)
    (orth_symm (sectorW1_le_orthogonal_sectorW3 ι huv))) fun w ⟨hwBB, hw1⟩ ↦ ?_
  obtain ⟨e, he, w₃, hw₃, rfl⟩ :=
    Submodule.mem_sup.mp (range_epsilonElem_sup_sectorW3_eq_subBB ι huv ▸ hwBB)
  have h0 : ⟪e, e⟫_ℝ = 0 := by
    have h1 := (Submodule.mem_orthogonal _ _).mp hw1 e
      (sectorW1_eq_subHA_sup_range_epsilonElem ι huv ▸ Submodule.mem_sup_right he)
    rw [inner_add_right, inner_orth (range_epsilonElem_le_orthogonal_sectorW3 ι huv) he hw₃,
      add_zero] at h1; exact h1
  rw [inner_self_eq_zero.mp h0, zero_add]; exact hw₃
/-- Spanning decomposition $W = W_{\mathbf{1}} \oplus W_{\mathbf{3}} \oplus W_{\mathbf{4}}$. -/
theorem sectorW1_sup_sectorW3_sup_sectorW4 :
    sectorW1 ι u v ⊔ sectorW3 ι u v ⊔ sectorW4 ι u v = ⊤ := by
  rw [sectorW1_eq_subHA_sup_range_epsilonElem ι huv, sup_assoc (subHA ι u v),
    range_epsilonElem_sup_sectorW3_eq_subBB ι huv, sectorW4_def,
    ← subHA_sup_subHB_sup_subBA_sup_subBB ι huv]; ac_rfl

/-- Direct-sum linear equivalence
$W_{\mathbf{1}} \times W_{\mathbf{3}} \times W_{\mathbf{4}} \simeq_{\mathbb{R}} W$. -/
noncomputable def sectorsEquiv :
    (sectorW1 ι u v × sectorW3 ι u v × sectorW4 ι u v) ≃ₗ[ℝ] W :=
  LinearEquiv.ofBijective
    { toFun := fun x ↦ x.1.1 + x.2.1.1 + x.2.2.1
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel
      map_smul' := fun _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul,
        RingHom.id_apply, smul_add] }
    ⟨by
      rw [injective_iff_map_eq_zero]; rintro ⟨w₁, w₃, w₄⟩ h0
      change w₁.1 + w₃.1 + w₄.1 = 0 at h0
      have h13 := inner_orth (sectorW1_le_orthogonal_sectorW3 ι huv) w₁.2 w₃.2
      have h14 := inner_orth (sectorW1_le_orthogonal_sectorW4 ι huv) w₁.2 w₄.2
      have h34 := inner_orth (sectorW3_le_orthogonal_sectorW4 ι huv) w₃.2 w₄.2
      refine Prod.ext (Subtype.ext ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_))
        (Prod.ext (Subtype.ext ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_))
          (Subtype.ext ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)))
      · have h := congrArg (⟪w₁.1, ·⟫_ℝ) h0
        simp only [inner_add_right, h13, h14, add_zero, inner_zero_right] at h; exact h
      · have h := congrArg (⟪w₃.1, ·⟫_ℝ) h0
        rw [inner_add_right, inner_add_right, real_inner_comm w₁.1 w₃.1, h13, zero_add, h34,
          add_zero, inner_zero_right] at h; exact h
      · have h := congrArg (⟪w₄.1, ·⟫_ℝ) h0
        rw [inner_add_right, inner_add_right, real_inner_comm w₁.1 w₄.1, h14,
          real_inner_comm w₃.1 w₄.1, h34, zero_add, zero_add, inner_zero_right] at h; exact h,
    fun w ↦ by
      obtain ⟨w₁, hw₁, w₃, hw₃, w₄, hw₄, rfl⟩ := decomp_W_tri ι huv w
      exact ⟨(⟨w₁, sectorW1_eq_subHA_sup_range_epsilonElem ι huv ▸ hw₁⟩, ⟨w₃, hw₃⟩, ⟨w₄, hw₄⟩),
        rfl⟩⟩
/-- Evaluation of `sectorsEquiv`. -/
@[simp, grind =] theorem sectorsEquiv_apply (w₁ : sectorW1 ι u v) (w₃ : sectorW3 ι u v)
    (w₄ : sectorW4 ι u v) : sectorsEquiv ι huv (w₁, w₃, w₄) = w₁.1 + w₃.1 + w₄.1 := (rfl)

/-- Determinant multiplicativity across $W = W_{\mathbf{1}} \oplus W_{\mathbf{3}} \oplus
W_{\mathbf{4}}$. -/
theorem det_eq_mul_sectors (T : Module.End ℝ W)
    (h1 : ∀ w ∈ sectorW1 ι u v, T w ∈ sectorW1 ι u v)
    (h3 : ∀ w ∈ sectorW3 ι u v, T w ∈ sectorW3 ι u v)
    (h4 : ∀ w ∈ sectorW4 ι u v, T w ∈ sectorW4 ι u v) :
    LinearMap.det T =
      LinearMap.det (T.restrict h1 : Module.End ℝ (sectorW1 ι u v)) *
      LinearMap.det (T.restrict h3 : Module.End ℝ (sectorW3 ι u v)) *
      LinearMap.det (T.restrict h4 : Module.End ℝ (sectorW4 ι u v)) := by
  have := finiteDimensional_of_iso ι; let e := sectorsEquiv ι huv
  let Tblk : Module.End ℝ (sectorW1 ι u v × sectorW3 ι u v × sectorW4 ι u v) :=
    (T.restrict h1).prodMap ((T.restrict h3).prodMap (T.restrict h4))
  have hconj : T = e.toLinearMap ∘ₗ Tblk ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext; intro w; obtain ⟨⟨w₁, w₃, w₄⟩, rfl⟩ := e.surjective w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    simp [e, Tblk, map_add, LinearMap.restrict_apply]
  conv_lhs => rw [hconj]
  rw [LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_prodMap, mul_assoc]

/-- Any $K$-commuting endomorphism of $W$ preserves $W_{\mathbf{4}}$. -/
theorem mapsTo_sectorW4_of_comm_stabPair {T : Module.End ℝ W}
    (hT : ∀ k ∈ stabPair u v, ∀ w : W, T (g2Act ι k w) = g2Act ι k (T w)) :
    ∀ w ∈ sectorW4 ι u v, T w ∈ sectorW4 ι u v := fun w hw ↦ by
  obtain ⟨l, ht⟩ := exists_cdTriple_of_orthonormal_pair huv
  obtain ⟨h1, h3, h4⟩ := sector_eigenspace_specs ι huv ht
  obtain ⟨w₁, hw₁, w₃, hw₃, w₄, hw₄, hdec⟩ := decomp_W_tri ι huv (T w)
  have hTw : g2Act ι (tripleSp1 ht (-1 : unitary ℍ[ℝ])).1 (T w) = -T w := by
    rw [← hT _ (tripleSp1 ht (-1 : unitary ℍ[ℝ])).2 w, h4 w hw, map_neg]
  rw [hdec, map_add, map_add, (h1 w₁ hw₁).1, (h3 w₃ hw₃).1, h4 w₄ hw₄] at hTw
  have h0 : w₁ + w₃ = 0 := (smul_eq_zero.mp (show (2 : ℝ) • (w₁ + w₃) = 0 by
    have h := congrArg (fun x ↦ x + (w₁ + w₃ + w₄)) hTw
    calc (2 : ℝ) • (w₁ + w₃) = w₁ + w₃ + -w₄ + (w₁ + w₃ + w₄) := by module
      _ = 0 := by rw [h, neg_add_cancel])).resolve_left two_ne_zero
  rw [hdec, h0, zero_add]; exact hw₄

/-- Any $K$-commuting endomorphism of $W$ preserves $W_{\mathbf{3}}$. -/
theorem mapsTo_sectorW3_of_comm_stabPair {T : Module.End ℝ W}
    (hT : ∀ k ∈ stabPair u v, ∀ w : W, T (g2Act ι k w) = g2Act ι k (T w)) :
    ∀ w ∈ sectorW3 ι u v, T w ∈ sectorW3 ι u v := fun w hw ↦ by
  obtain ⟨l, ht⟩ := exists_cdTriple_of_orthonormal_pair huv
  obtain ⟨h1, h3, h4⟩ := sector_eigenspace_specs ι huv ht
  obtain ⟨w₁, hw₁, w₃, hw₃, w₄, hw₄, hdec⟩ := decomp_W_tri ι huv (T w)
  have hTw : g2Act ι (tripleSp1 ht (-1 : unitary ℍ[ℝ])).1 (T w) = T w := by
    rw [← hT _ (tripleSp1 ht (-1 : unitary ℍ[ℝ])).2 w, (h3 w hw).1]
  rw [hdec, map_add, map_add, (h1 w₁ hw₁).1, (h3 w₃ hw₃).1, h4 w₄ hw₄] at hTw
  rw [eq_zero_of_sub_neg hTw, add_zero] at hdec
  have havg : ∑ c : Fin 4, g2Act ι (tripleSp1 ht (qBasisUnitary c)).1 (T w) = 0 := by
    simp_rw [← hT _ (tripleSp1 ht (qBasisUnitary _)).2 w, ← map_sum T, (h3 w hw).2, map_zero]
  rw [hdec] at havg
  simp only [map_add, Finset.sum_add_distrib, (h1 w₁ hw₁).2, (h3 w₃ hw₃).2, add_zero] at havg
  rw [hdec, (smul_eq_zero.mp havg).resolve_left (by norm_num), zero_add]; exact hw₃

/-- `structureOp ι` preserves $W_{\mathbf{3}}$. -/
theorem structureOp_mapsTo_sectorW3 : ∀ w ∈ sectorW3 ι u v, structureOp ι w ∈ sectorW3 ι u v :=
  mapsTo_sectorW3_of_comm_stabPair ι huv fun k _ ↦ structureOp_g2Act ι k
/-- `structureOp ι` preserves $W_{\mathbf{4}}$. -/
theorem structureOp_mapsTo_sectorW4 : ∀ w ∈ sectorW4 ι u v, structureOp ι w ∈ sectorW4 ι u v :=
  mapsTo_sectorW4_of_comm_stabPair ι huv fun k _ ↦ structureOp_g2Act ι k
/-- `octRightMul V p` ($p \in \mathbb{H}$) preserves $W_{\mathbf{3}}$. -/
theorem octRightMul_mapsTo_sectorW3 {p : 𝕆} (hp : p ∈ quatH u v) :
    ∀ w ∈ sectorW3 ι u v, octRightMul V p w ∈ sectorW3 ι u v :=
  mapsTo_sectorW3_of_comm_stabPair ι huv fun _ hk _ ↦ by
    rw [g2Act_octRightMul, stabPair_fix_quatH hk hp]
/-- `octRightMul V p` ($p \in \mathbb{H}$) preserves $W_{\mathbf{4}}$. -/
theorem octRightMul_mapsTo_sectorW4 {p : 𝕆} (hp : p ∈ quatH u v) :
    ∀ w ∈ sectorW4 ι u v, octRightMul V p w ∈ sectorW4 ι u v :=
  mapsTo_sectorW4_of_comm_stabPair ι huv fun _ hk _ ↦ by
    rw [g2Act_octRightMul, stabPair_fix_quatH hk hp]
/-- `twoStepPencil ι u v a` preserves $W_{\mathbf{3}}$. -/
theorem twoStepPencil_mapsTo_sectorW3 (a : Fin 4 → ℝ) :
    ∀ w ∈ sectorW3 ι u v, twoStepPencil ι u v a w ∈ sectorW3 ι u v :=
  mapsTo_sectorW3_of_comm_stabPair ι huv fun _ hk _ ↦ by
    obtain ⟨hku, hkv⟩ := mem_stabPair_iff.mp hk; rw [g2Act_twoStepPencil, hku, hkv]
/-- `twoStepPencil ι u v a` preserves $W_{\mathbf{4}}$. -/
theorem twoStepPencil_mapsTo_sectorW4 (a : Fin 4 → ℝ) :
    ∀ w ∈ sectorW4 ι u v, twoStepPencil ι u v a w ∈ sectorW4 ι u v :=
  mapsTo_sectorW4_of_comm_stabPair ι huv fun _ hk _ ↦ by
    obtain ⟨hku, hkv⟩ := mem_stabPair_iff.mp hk; rw [g2Act_twoStepPencil, hku, hkv]
/-- The plane stabilizer $\Gamma$ preserves $W_{\mathbf{4}}$. -/
theorem g2Act_mapsTo_sectorW4 {g : RingAut 𝕆} (hg : g ∈ planeStab u v) :
    ∀ w ∈ sectorW4 ι u v, g2Act ι g w ∈ sectorW4 ι u v := by
  have hA : ∀ x ∈ subA ι u v, g2ActV ι g x ∈ subA ι u v := fun x hx ↦ by
    rw [mem_subA_iff, coe_apply_g2ActV, hatA_eq_quatH_inf_imaginary huv]
    have h := (hatA_eq_quatH_inf_imaginary huv ▸ (mem_subA_iff ι).mp hx)
    exact ⟨planeStab_mem_quatH huv hg h.1, (map_mem_imaginary_iff g _).mpr h.2⟩
  have hB : ∀ x ∈ subB ι u v, g2ActV ι g x ∈ subB ι u v := fun x hx ↦ by
    rw [mem_subB_iff, coe_apply_g2ActV]; exact planeStab_mem_hatB huv hg ((mem_subB_iff ι).mp hx)
  intro w hw; obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hw; rw [map_add]
  exact Submodule.add_mem_sup
    (g2Act_mapsTo_tensorSub_aux ι (fun _ ↦ planeStab_mem_quatH huv hg) hB w₁ hw₁)
    (g2Act_mapsTo_tensorSub_aux ι (fun _ ↦ planeStab_mem_hatB huv hg) hA w₂ hw₂)
/-- The plane stabilizer $\Gamma$ preserves $W_{\mathbf{3}}$. -/
theorem g2Act_mapsTo_sectorW3 {g : RingAut 𝕆} (hg : g ∈ planeStab u v) :
    ∀ w ∈ sectorW3 ι u v, g2Act ι g w ∈ sectorW3 ι u v := fun w hw ↦ by
  rw [sectorW3_eq_subBB_inf_orthogonal_sectorW1 ι huv] at hw ⊢
  have hB : ∀ x ∈ subB ι u v, g2ActV ι g x ∈ subB ι u v := fun x hx ↦ by
    rw [mem_subB_iff, coe_apply_g2ActV]; exact planeStab_mem_hatB huv hg ((mem_subB_iff ι).mp hx)
  refine ⟨g2Act_mapsTo_tensorSub_aux ι (fun _ ↦ planeStab_mem_hatB huv hg) hB w hw.1,
    (Submodule.mem_orthogonal _ _).mpr fun w₁ hw₁ ↦ ?_⟩
  have hinv := g2Act_mapsTo_sectorW1 ι ((planeStab u v).inv_mem hg) w₁ hw₁
  rw [g2Act_inv] at hinv
  rw [← (g2Act ι g⁻¹).inner_map_map, g2Act_inv, LinearIsometryEquiv.symm_apply_apply]
  exact (Submodule.mem_orthogonal _ _).mp hw.2 _ hinv

end SectorStructure
end Sectors

end Papers.arxiv_2610_26613
