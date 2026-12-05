module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj,
   "Distributional Quantum Query Complexity", arXiv:2610.06835,
   https://arxiv.org/abs/2610.06835. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Papers.arxiv_2610_06835.MatrixAnalysis

/-!
# Coherent Quantum Query Model, Agreement Matrices, and One-Query Decomposition

This module formalizes the coherent quantum query model and Gram-matrix preliminaries of
Ben-David and Ebtehaj, *Distributional Quantum Query Complexity* (`arXiv:2610.06835`):

* Matrix action on `EuclideanSpace` (`applyMat`, `inner_eq_star_dotProduct_left`), Gram matrix
  realization (`exists_gram_vectors`), and Gram unitary equivalence
  (`exists_unitary_of_same_gram`, corresponding to `cor:gram-unitary-equivalence`).
* Input and function agreement, disagreement, and sign matrices (`disagreeMat`, `signMat`,
  `funcDisagreeMat`, `funcAgreeMat`, `decSignMat`) and Hadamard norm contraction.
* The coherent oracle `coherentOracleMat`, `T`-query quantum algorithms (`QueryAlgorithm`),
  ancilla relabelling (`ofEquiv`), padding (`pad`), reversal (`reverse`), and composition
  (`compose`).
* State-conversion query complexity (`CanConvert`, `stateConvQueryComplexity`,
  `gramQueryComplexity`), projective measurements (`ProjMeas`), and distributional query
  complexity (`ComputesWithError`, `distQueryComplexity`, `def:distributional-query-complexity`).
* The one-query decomposition (`one_query_decomposition`, `lem:one-query-decomposition`).
-/

public section

namespace Papers.arxiv_2610_06835

open scoped Matrix ComplexOrder MatrixOrder BigOperators InnerProductSpace
open Matrix

/-! ### Matrix action on `EuclideanSpace` -/

section ApplyMat

/-- Apply a matrix `M` to a vector in `EuclideanSpace ℂ α`. -/
@[expose]
noncomputable def applyMat {α : Type*} [Fintype α] (M : Matrix α α ℂ) (v : EuclideanSpace ℂ α) :
    EuclideanSpace ℂ α :=
  (EuclideanSpace.equiv α ℂ).symm (M *ᵥ (v : α → ℂ))

lemma applyMat_apply {α : Type*} [Fintype α] (M : Matrix α α ℂ) (v : EuclideanSpace ℂ α) (i : α) :
    (applyMat M v : α → ℂ) i = (M *ᵥ (v : α → ℂ)) i := rfl

lemma applyMat_mul {α : Type*} [Fintype α] (A B : Matrix α α ℂ) (v : EuclideanSpace ℂ α) :
    applyMat (A * B) v = applyMat A (applyMat B v) :=
  (EuclideanSpace.equiv α ℂ).injective <| by simp [applyMat, Matrix.mulVec_mulVec]
lemma applyMat_one {α : Type*} [Fintype α] [DecidableEq α] (v : EuclideanSpace ℂ α) :
    applyMat (1 : Matrix α α ℂ) v = v :=
  (EuclideanSpace.equiv α ℂ).injective <| by simp [applyMat]
lemma applyMat_add {α : Type*} [Fintype α] (M : Matrix α α ℂ) (u v : EuclideanSpace ℂ α) :
    applyMat M (u + v) = applyMat M u + applyMat M v :=
  (EuclideanSpace.equiv α ℂ).injective <| by simp [applyMat, Matrix.mulVec_add]
lemma applyMat_smul {α : Type*} [Fintype α] (M : Matrix α α ℂ) (c : ℂ) (u : EuclideanSpace ℂ α) :
    applyMat M (c • u) = c • applyMat M u :=
  (EuclideanSpace.equiv α ℂ).injective <| by simp [applyMat, Matrix.mulVec_smul]

lemma inner_eq_star_dotProduct_left {α : Type*} [Fintype α] (u v : EuclideanSpace ℂ α) :
    inner ℂ u v = star (u : α → ℂ) ⬝ᵥ (v : α → ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

lemma inner_applyMat_unitary {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M ∈ Matrix.unitaryGroup α ℂ) (u v : EuclideanSpace ℂ α) :
    inner ℂ (applyMat M u) (applyMat M v) = inner ℂ u v := by
  rw [inner_eq_star_dotProduct_left, inner_eq_star_dotProduct_left]
  change star (M *ᵥ (u : α → ℂ)) ⬝ᵥ (M *ᵥ (v : α → ℂ)) = star (u : α → ℂ) ⬝ᵥ (v : α → ℂ)
  have hMu : Mᴴ * M = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hM
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hMu, Matrix.vecMul_one]

lemma norm_applyMat_unitary {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℂ} (hM : M ∈ Matrix.unitaryGroup α ℂ) (u : EuclideanSpace ℂ α) :
    ‖applyMat M u‖ = ‖u‖ := by
  have h1 : ‖applyMat M u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      inner_applyMat_unitary hM]
  nlinarith [norm_nonneg (applyMat M u), norm_nonneg u]

/-- Pythagoras in a complex inner product space: if `⟪a, b⟫_ℂ = 0`, then
`‖a + b‖^2 = ‖a‖^2 + ‖b‖^2`. -/
lemma norm_add_sq_of_inner_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a b : E} (h : inner ℂ a b = 0) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have hba : inner ℂ b a = 0 := by
    rw [← inner_conj_symm, h, map_zero]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [inner_add_left, inner_add_right, inner_add_right, h, hba, add_zero, zero_add, map_add]

end ApplyMat

/-! ### Gram realization and unitary equivalence (`cor:gram-unitary-equivalence`) -/

section GramUnitary

/-- Realization of any PSD matrix `G` as the Gram matrix of vectors in `EuclideanSpace ℂ Dom`. -/
theorem exists_gram_vectors {Dom : Type*} [Fintype Dom] {G : Matrix Dom Dom ℂ}
    (hG : G.PosSemidef) :
    ∃ v : Dom → EuclideanSpace ℂ Dom, ∀ x y : Dom, inner ℂ (v x) (v y) = G x y := by
  classical
  let R : Matrix Dom Dom ℂ := CFC.sqrt G
  have hR : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hR2 : Rᴴ * R = G := by
    rw [hR.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self G (Matrix.nonneg_iff_posSemidef.mpr hG)
  refine ⟨fun x => (EuclideanSpace.equiv Dom ℂ).symm fun k => R k x, fun x y => ?_⟩
  rw [inner_eq_star_dotProduct_left]
  have hxy := congrFun (congrFun hR2 x) y
  simpa [dotProduct, Matrix.mul_apply, conjTranspose_apply] using hxy

/-- Matrix representation of a `LinearIsometryEquiv` on `EuclideanSpace ℂ α` is unitary. -/
theorem linearIsometryEquiv_toMatrix_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    LinearMap.toMatrix (EuclideanSpace.basisFun α ℂ).toBasis
      (EuclideanSpace.basisFun α ℂ).toBasis U.toLinearMap ∈ Matrix.unitaryGroup α ℂ := by
  let M := LinearMap.toMatrix (EuclideanSpace.basisFun α ℂ).toBasis
    (EuclideanSpace.basisFun α ℂ).toBasis U.toLinearMap
  have hrepr : ∀ v : EuclideanSpace ℂ α,
      ⇑((EuclideanSpace.basisFun α ℂ).toBasis.repr v) = (v : α → ℂ) := fun v => by
    ext i; simp [EuclideanSpace.basisFun_repr]
  have hMmul : ∀ v : EuclideanSpace ℂ α, applyMat M v = U v := by
    intro v
    apply (EuclideanSpace.equiv α ℂ).injective
    ext i
    have h1 := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun α ℂ).toBasis
      (EuclideanSpace.basisFun α ℂ).toBasis U.toLinearMap v
    have h2 := congrFun h1 i
    rw [hrepr v, hrepr (U.toLinearMap v)] at h2
    exact h2
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  have hinner := U.inner_map_map (EuclideanSpace.single i (1 : ℂ))
    (EuclideanSpace.single j (1 : ℂ))
  rw [← hMmul, ← hMmul, inner_eq_star_dotProduct_left, inner_eq_star_dotProduct_left] at hinner
  have hsingle : ∀ (k l : α), (EuclideanSpace.single k (1 : ℂ) : α → ℂ) l =
      if l = k then 1 else 0 := fun k l => by
    simp [EuclideanSpace.single, PiLp.single_apply, eq_comm]
  have hL : star (applyMat M (EuclideanSpace.single i (1 : ℂ)) : α → ℂ) ⬝ᵥ
      (applyMat M (EuclideanSpace.single j (1 : ℂ)) : α → ℂ) = (Mᴴ * M) i j := by
    change ∑ k : α, star (∑ l : α, M k l * (EuclideanSpace.single i (1 : ℂ) : α → ℂ) l) *
        (∑ l : α, M k l * (EuclideanSpace.single j (1 : ℂ) : α → ℂ) l) =
      ∑ k : α, star (M k i) * M k j
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [hsingle]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hR : star (EuclideanSpace.single i (1 : ℂ) : α → ℂ) ⬝ᵥ
      (EuclideanSpace.single j (1 : ℂ) : α → ℂ) = (1 : Matrix α α ℂ) i j := by
    simp only [dotProduct, Pi.star_apply, hsingle, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij]
    · intro k _ hki; simp [hki]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  change (Mᴴ * M) i j = (1 : Matrix α α ℂ) i j
  rw [← hL, ← hR]
  exact hinner

/-- Corollary (`cor:gram-unitary-equivalence`): two families of vectors in `EuclideanSpace ℂ α`
with the same Gram matrix are related by an input-independent unitary matrix on `α`. -/
theorem exists_unitary_of_same_gram {Dom α : Type*} [Finite Dom] [Fintype α] [DecidableEq α]
    (u v : Dom → EuclideanSpace ℂ α)
    (hgram : ∀ x y : Dom, inner ℂ (u x) (u y) = inner ℂ (v x) (v y)) :
    ∃ U : Matrix α α ℂ, U ∈ Matrix.unitaryGroup α ℂ ∧
      ∀ x : Dom, applyMat U (u x) = v x := by
  classical
  let : Fintype Dom := Fintype.ofFinite Dom
  let E := EuclideanSpace ℂ α
  let S₁ : Submodule ℂ E := Submodule.span ℂ (Set.range u)
  let S₂ : Submodule ℂ E := Submodule.span ℂ (Set.range v)
  have hnorm_eq : ∀ c : Dom → ℂ, ‖∑ x : Dom, c x • u x‖ = ‖∑ x : Dom, c x • v x‖ := fun c => by
    have hsq : ∀ w : Dom → E, ‖∑ x : Dom, c x • w x‖ ^ 2 =
        (∑ x : Dom, ∑ y : Dom, star (c x) * c y * inner ℂ (w x) (w y)).re := fun w => by
      have h3 : inner ℂ (∑ x : Dom, c x • w x) (∑ y : Dom, c y • w y) =
          ∑ x : Dom, ∑ y : Dom, star (c x) * c y * inner ℂ (w x) (w y) := by
        simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        simp only [starRingEnd_apply]
        ring
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h3]
      rfl
    have hsq_eq : ‖∑ x : Dom, c x • u x‖ ^ 2 = ‖∑ x : Dom, c x • v x‖ ^ 2 := by
      rw [hsq u, hsq v]
      congr 1
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hgram x y]
    nlinarith [norm_nonneg (∑ x : Dom, c x • u x), norm_nonneg (∑ x : Dom, c x • v x)]
  have hmem_span : ∀ w : Dom → E, ∀ z ∈ Submodule.span ℂ (Set.range w),
      ∃ c : Dom → ℂ, ∑ x : Dom, c x • w x = z := fun w z hz => by
    rw [Submodule.mem_span_range_iff_exists_fun] at hz
    exact hz
  have hzero : ∀ c : Dom → ℂ, ∑ x : Dom, c x • u x = 0 → ∑ x : Dom, c x • v x = 0 := fun c hc => by
    have hn := hnorm_eq c
    rw [hc, norm_zero] at hn
    exact norm_eq_zero.mp hn.symm
  let chooseCoeff : S₁ → (Dom → ℂ) := fun z => Classical.choose (hmem_span u z.1 z.2)
  have hchoose : ∀ z : S₁, ∑ x : Dom, chooseCoeff z x • u x = z.1 :=
    fun z => Classical.choose_spec (hmem_span u z.1 z.2)
  have hval_indep : ∀ (c₁ c₂ : Dom → ℂ), ∑ x : Dom, c₁ x • u x = ∑ x : Dom, c₂ x • u x →
      ∑ x : Dom, c₁ x • v x = ∑ x : Dom, c₂ x • v x := fun c₁ c₂ heq => by
    have hdiff : ∑ x : Dom, (c₁ x - c₂ x) • u x = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, heq, sub_self]
    have hdiff_v := hzero (fun x => c₁ x - c₂ x) hdiff
    simp only [sub_smul, Finset.sum_sub_distrib] at hdiff_v
    exact sub_eq_zero.mp hdiff_v
  let fFun : S₁ → S₂ := fun z =>
    ⟨∑ x : Dom, chooseCoeff z x • v x,
      Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)⟩
  have hf_eq : ∀ (z : S₁) (c : Dom → ℂ), ∑ x : Dom, c x • u x = z.1 →
      (fFun z : E) = ∑ x : Dom, c x • v x := fun z c hc =>
    hval_indep (chooseCoeff z) c ((hchoose z).trans hc.symm)
  let fLin : S₁ →ₗ[ℂ] S₂ :=
    { toFun := fFun
      map_add' := fun z₁ z₂ => by
        apply Subtype.ext
        have h12 : ∑ x : Dom, (chooseCoeff z₁ x + chooseCoeff z₂ x) • u x = (z₁ + z₂ : S₁).1 := by
          simp only [add_smul, Finset.sum_add_distrib, hchoose, Submodule.coe_add]
        rw [hf_eq (z₁ + z₂) _ h12]
        simp only [add_smul, Finset.sum_add_distrib, Submodule.coe_add, fFun]
      map_smul' := fun a z => by
        apply Subtype.ext
        have haz : ∑ x : Dom, (a * chooseCoeff z x) • u x = (a • z : S₁).1 := by
          simp only [mul_smul, ← Finset.smul_sum, hchoose, SetLike.val_smul]
        rw [hf_eq (a • z) _ haz]
        simp only [mul_smul, ← Finset.smul_sum, RingHom.id_apply, SetLike.val_smul, fFun] }
  let fIso : S₁ →ₗᵢ[ℂ] S₂ :=
    { toLinearMap := fLin
      norm_map' := fun z => by
        change ‖∑ x : Dom, chooseCoeff z x • v x‖ = ‖z.1‖
        rw [← hchoose z, hnorm_eq] }
  have hf_surj : Function.Surjective fIso := fun y => by
    obtain ⟨c, hc⟩ := hmem_span v y.1 y.2
    let z : S₁ := ⟨∑ x : Dom, c x • u x,
      Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)⟩
    refine ⟨z, Subtype.ext ?_⟩
    exact (hf_eq z c rfl).trans hc
  let fEquiv : S₁ ≃ₗᵢ[ℂ] S₂ := LinearIsometryEquiv.ofSurjective fIso hf_surj
  have hfin_eq : Module.finrank ℂ S₁ = Module.finrank ℂ S₂ := fEquiv.toLinearEquiv.finrank_eq
  have hfin_orth : Module.finrank ℂ (S₁ᗮ : Submodule ℂ E) =
      Module.finrank ℂ (S₂ᗮ : Submodule ℂ E) := by
    have h1 := Submodule.finrank_add_finrank_orthogonal S₁
    have h2 := Submodule.finrank_add_finrank_orthogonal S₂
    omega
  let b₁ := stdOrthonormalBasis ℂ (S₁ᗮ : Submodule ℂ E)
  let b₂ := stdOrthonormalBasis ℂ (S₂ᗮ : Submodule ℂ E)
  let eFin : Fin (Module.finrank ℂ (S₁ᗮ : Submodule ℂ E)) ≃
      Fin (Module.finrank ℂ (S₂ᗮ : Submodule ℂ E)) := finCongr hfin_orth
  let gEquiv : (S₁ᗮ : Submodule ℂ E) ≃ₗᵢ[ℂ] (S₂ᗮ : Submodule ℂ E) :=
    (b₁.repr.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eFin)).trans b₂.repr.symm
  let P₁ := S₁.orthogonalProjectionOnto
  let Q₁ : E →ₗ[ℂ] (S₁ᗮ : Submodule ℂ E) :=
    { toFun := fun z => ⟨z - (P₁ z : E), Submodule.sub_starProjection_mem_orthogonal z⟩
      map_add' := fun a b => by apply Subtype.ext; simp [P₁]; abel
      map_smul' := fun c a => by apply Subtype.ext; simp [P₁, smul_sub] }
  let Ulin : E →ₗ[ℂ] E :=
    (S₂.subtype.comp (fEquiv.toLinearMap.comp P₁.toLinearMap)) +
    ((S₂ᗮ : Submodule ℂ E).subtype.comp (gEquiv.toLinearMap.comp Q₁))
  have hUnorm : ∀ z : E, ‖Ulin z‖ = ‖z‖ := fun z => by
    have horth : inner ℂ ((fEquiv (P₁ z) : S₂) : E) ((gEquiv (Q₁ z) : S₂ᗮ) : E) = 0 :=
      (gEquiv (Q₁ z)).2 _ (fEquiv (P₁ z)).2
    have hsq1 : ‖Ulin z‖ ^ 2 = ‖((fEquiv (P₁ z) : S₂) : E)‖ ^ 2 +
        ‖((gEquiv (Q₁ z) : S₂ᗮ) : E)‖ ^ 2 :=
      norm_add_sq_of_inner_zero horth
    have hnorm_f : ‖((fEquiv (P₁ z) : S₂) : E)‖ = ‖(P₁ z : E)‖ := fEquiv.norm_map (P₁ z)
    have hnorm_g : ‖((gEquiv (Q₁ z) : S₂ᗮ) : E)‖ = ‖(Q₁ z : E)‖ := gEquiv.norm_map (Q₁ z)
    have hdecomp : (P₁ z : E) + (Q₁ z : E) = z := by
      change (P₁ z : E) + (z - (P₁ z : E)) = z; abel
    have horth₁ : inner ℂ (P₁ z : E) (Q₁ z : E) = 0 := (Q₁ z).2 _ (P₁ z).2
    have hsq2 : ‖z‖ ^ 2 = ‖(P₁ z : E)‖ ^ 2 + ‖(Q₁ z : E)‖ ^ 2 := by
      conv_lhs => rw [← hdecomp]
      exact norm_add_sq_of_inner_zero horth₁
    have hsq_eq : ‖Ulin z‖ ^ 2 = ‖z‖ ^ 2 := by rw [hsq1, hnorm_f, hnorm_g, hsq2]
    nlinarith [norm_nonneg (Ulin z), norm_nonneg z]
  let Uiso : E →ₗᵢ[ℂ] E := { toLinearMap := Ulin, norm_map' := hUnorm }
  have hUsurj : Function.Surjective Uiso :=
    LinearMap.injective_iff_surjective.mp Uiso.injective
  let Uequiv : E ≃ₗᵢ[ℂ] E := LinearIsometryEquiv.ofSurjective Uiso hUsurj
  let M := LinearMap.toMatrix (EuclideanSpace.basisFun α ℂ).toBasis
    (EuclideanSpace.basisFun α ℂ).toBasis Uequiv.toLinearMap
  have hrepr : ∀ z : EuclideanSpace ℂ α,
      ⇑((EuclideanSpace.basisFun α ℂ).toBasis.repr z) = (z : α → ℂ) := fun z => by
    ext i; simp [EuclideanSpace.basisFun_repr]
  refine ⟨M, linearIsometryEquiv_toMatrix_mem_unitaryGroup Uequiv, fun x => ?_⟩
  have hMmul : applyMat M (u x) = Uequiv (u x) := by
    apply (EuclideanSpace.equiv α ℂ).injective
    ext i
    have h1 := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun α ℂ).toBasis
      (EuclideanSpace.basisFun α ℂ).toBasis Uequiv.toLinearMap (u x)
    have h2 := congrFun h1 i
    rw [hrepr (u x), hrepr (Uequiv.toLinearMap (u x))] at h2
    exact h2
  rw [hMmul]
  have hux_mem : u x ∈ S₁ := Submodule.subset_span ⟨x, rfl⟩
  have hP₁ : P₁ (u x) = ⟨u x, hux_mem⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u x, hux_mem⟩
  have hQ₁ : Q₁ (u x) = 0 := by
    apply Subtype.ext
    change u x - (P₁ (u x) : E) = 0
    rw [hP₁, sub_self]
  have hfx : (fEquiv ⟨u x, hux_mem⟩ : E) = v x := by
    have hc : ∑ y : Dom, (if y = x then (1 : ℂ) else 0) • u y = u x := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; simp [hyx]
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    have hval := hf_eq ⟨u x, hux_mem⟩ (fun y => if y = x then 1 else 0) hc
    have hv_sum : ∑ y : Dom, (if y = x then (1 : ℂ) else 0) • v y = v x := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; simp [hyx]
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    simpa [fEquiv, fIso, fLin, hv_sum] using hval
  change ((fEquiv (P₁ (u x)) : S₂) : E) + ((gEquiv (Q₁ (u x)) : S₂ᗮ) : E) = v x
  rw [hP₁, hQ₁, map_zero, Submodule.coe_zero, add_zero, hfx]

/-- Any two unit vectors in `EuclideanSpace ℂ α` are mapped to each other by a unitary matrix. -/
theorem exists_unitary_mapping_unit_vec {α : Type*} [Fintype α] [DecidableEq α]
    {a b : EuclideanSpace ℂ α} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ U : Matrix α α ℂ, U ∈ Matrix.unitaryGroup α ℂ ∧ applyMat U a = b := by
  obtain ⟨U, hU, hmap⟩ := exists_unitary_of_same_gram (fun _ : Unit => a) (fun _ : Unit => b)
    (fun _ _ => by simp [inner_self_eq_norm_sq_to_K, ha, hb])
  exact ⟨U, hU, hmap ()⟩

end GramUnitary

/-! ### Agreement, disagreement, and sign matrices (`sec:prelim-agreement`) -/

section AgreementMatrices

variable {Dom ι Ω : Type*}

/-- Input disagreement matrix `Δ_i(x, y) = 1[x_i ≠ y_i]`. -/
@[expose] def disagreeMat (inp : Dom → ι → Bool) (i : ι) : Matrix Dom Dom ℂ :=
  Matrix.of fun x y => if inp x i ≠ inp y i then 1 else 0

/-- Input sign matrix `S_i(x, y) = (-1)^(x_i + y_i)`. -/
@[expose] def signMat (inp : Dom → ι → Bool) (i : ι) : Matrix Dom Dom ℂ :=
  Matrix.of fun x y => if inp x i = inp y i then 1 else -1

/-- Function disagreement matrix `Δ_f(x, y) = 1[f(x) ≠ f(y)]`. -/
@[expose] def funcDisagreeMat [DecidableEq Ω] (f : Dom → Ω) : Matrix Dom Dom ℂ :=
  Matrix.of fun x y => if f x ≠ f y then 1 else 0

/-- Function agreement matrix `A_f(x, y) = 1[f(x) = f(y)]`. -/
@[expose] def funcAgreeMat [DecidableEq Ω] (f : Dom → Ω) : Matrix Dom Dom ℂ :=
  Matrix.of fun x y => if f x = f y then 1 else 0

/-- Decision sign matrix `S_g(x, y) = (-1)^(g(x) + g(y))`. -/
@[expose] def decSignMat (g : Dom → Bool) : Matrix Dom Dom ℂ :=
  Matrix.of fun x y => if g x = g y then 1 else -1

lemma disagreeMat_apply (inp : Dom → ι → Bool) (i : ι) (x y : Dom) :
    disagreeMat inp i x y = if inp x i ≠ inp y i then 1 else 0 := rfl
lemma signMat_apply (inp : Dom → ι → Bool) (i : ι) (x y : Dom) :
    signMat inp i x y = if inp x i = inp y i then 1 else -1 := rfl
lemma funcDisagreeMat_apply [DecidableEq Ω] (f : Dom → Ω) (x y : Dom) :
    funcDisagreeMat f x y = if f x ≠ f y then 1 else 0 := rfl
lemma funcAgreeMat_apply [DecidableEq Ω] (f : Dom → Ω) (x y : Dom) :
    funcAgreeMat f x y = if f x = f y then 1 else 0 := rfl
lemma decSignMat_apply (g : Dom → Bool) (x y : Dom) :
    decSignMat g x y = if g x = g y then 1 else -1 := rfl

lemma disagreeMat_isHermitian (inp : Dom → ι → Bool) (i : ι) :
    (disagreeMat inp i).IsHermitian := by
  ext x y; simp only [conjTranspose_apply, disagreeMat_apply]; by_cases h : inp x i = inp y i <;>
    simp [h, eq_comm]

lemma disagreeMat_transpose (inp : Dom → ι → Bool) (i : ι) :
    (disagreeMat inp i)ᵀ = disagreeMat inp i := by
  ext x y; simp only [transpose_apply, disagreeMat_apply]; by_cases h : inp x i = inp y i <;>
    simp [h, eq_comm]

lemma disagreeMat_diag (inp : Dom → ι → Bool) (i : ι) (x : Dom) :
    disagreeMat inp i x x = 0 := by simp [disagreeMat_apply]

lemma signMat_eq (inp : Dom → ι → Bool) (i : ι) :
    signMat inp i = allOnes Dom - (2 : ℂ) • disagreeMat inp i := by
  ext x y
  simp only [signMat_apply, allOnes_apply, disagreeMat_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]
  by_cases h : inp x i = inp y i <;> simp [h]; ring

lemma funcAgreeMat_add_funcDisagreeMat [DecidableEq Ω] (f : Dom → Ω) :
    funcAgreeMat f + funcDisagreeMat f = allOnes Dom := by
  ext x y
  simp only [funcAgreeMat_apply, funcDisagreeMat_apply, allOnes_apply, Matrix.add_apply]
  by_cases h : f x = f y <;> simp [h]

lemma funcDisagreeMat_eq [DecidableEq Ω] (f : Dom → Ω) :
    funcDisagreeMat f = allOnes Dom - funcAgreeMat f := by
  rw [← funcAgreeMat_add_funcDisagreeMat f]; abel

lemma decSignMat_eq (g : Dom → Bool) :
    decSignMat g = allOnes Dom - (2 : ℂ) • funcDisagreeMat g := by
  ext x y
  simp only [decSignMat_apply, allOnes_apply, funcDisagreeMat_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  by_cases h : g x = g y <;> simp [h]; ring

lemma funcDisagreeMat_isHermitian [DecidableEq Ω] (f : Dom → Ω) :
    (funcDisagreeMat f).IsHermitian := by
  ext x y; simp only [conjTranspose_apply, funcDisagreeMat_apply]; by_cases h : f x = f y <;>
    simp [h, eq_comm]

lemma funcAgreeMat_isHermitian [DecidableEq Ω] (f : Dom → Ω) :
    (funcAgreeMat f).IsHermitian := by
  ext x y; simp only [conjTranspose_apply, funcAgreeMat_apply]; by_cases h : f x = f y <;>
    simp [h, eq_comm]

lemma funcAgreeMat_isGramMatrix [Finite Dom] [DecidableEq Ω] (f : Dom → Ω) :
    IsGramMatrix (funcAgreeMat f) := by
  classical
  let : Fintype Dom := Fintype.ofFinite Dom
  refine ⟨?_, fun x => by simp [funcAgreeMat]⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨funcAgreeMat_isHermitian f, fun z => ?_⟩
  have hsum : star z ⬝ᵥ (funcAgreeMat f *ᵥ z) =
      ∑ s ∈ Finset.univ.image f,
        star (∑ x : Dom, if f x = s then z x else 0) * (∑ y : Dom, if f y = s then z y else 0) := by
    have hswap : ∀ x y : Dom,
        star (z x) * ((if f x = f y then (1 : ℂ) else 0) * z y) =
        ∑ s ∈ Finset.univ.image f,
          star (if f x = s then z x else 0) * (if f y = s then z y else 0) := fun x y => by
      rw [Finset.sum_eq_single (f x)]
      · by_cases hxy : f x = f y <;> simp [hxy, eq_comm]
      · intro s _ hs; simp [Ne.symm hs]
      · intro h; exact (h (Finset.mem_image_of_mem f (Finset.mem_univ x))).elim
    calc star z ⬝ᵥ (funcAgreeMat f *ᵥ z)
        = ∑ x : Dom, ∑ y : Dom, star (z x) * ((if f x = f y then (1 : ℂ) else 0) * z y) := by
          simp [dotProduct, Matrix.mulVec, funcAgreeMat, Finset.mul_sum]
      _ = ∑ x : Dom, ∑ y : Dom, ∑ s ∈ Finset.univ.image f,
            star (if f x = s then z x else 0) * (if f y = s then z y else 0) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hswap x y
      _ = ∑ x : Dom, ∑ s ∈ Finset.univ.image f, ∑ y : Dom,
            star (if f x = s then z x else 0) * (if f y = s then z y else 0) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ s ∈ Finset.univ.image f, ∑ x : Dom, ∑ y : Dom,
            star (if f x = s then z x else 0) * (if f y = s then z y else 0) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
  rw [hsum]
  exact Finset.sum_nonneg fun s _ => star_mul_self_nonneg _

lemma decSignMat_isGramMatrix [Finite Dom] (g : Dom → Bool) :
    IsGramMatrix (decSignMat g) := by
  let : Fintype Dom := Fintype.ofFinite Dom
  refine ⟨?_, fun x => by simp [decSignMat]⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext x y; simp only [conjTranspose_apply, decSignMat, Matrix.of_apply]
             by_cases h : g x = g y <;> simp [h, eq_comm], fun z => ?_⟩
  let s : Dom → ℂ := fun x => if g x then -1 else 1
  have hdec : ∀ x y : Dom, decSignMat g x y = star (s x) * s y := fun x y => by
    simp only [decSignMat, Matrix.of_apply, s]
    cases g x <;> cases g y <;> simp
  have hquad : star z ⬝ᵥ (decSignMat g *ᵥ z) =
      star (∑ x : Dom, s x * z x) * (∑ y : Dom, s y * z y) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
      Finset.mul_sum, Finset.sum_mul, hdec]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [hquad]
  exact star_mul_self_nonneg _

lemma signMat_isGramMatrix [Finite Dom] (inp : Dom → ι → Bool) (i : ι) :
    IsGramMatrix (signMat inp i) :=
  decSignMat_isGramMatrix (fun x => inp x i)

/-- Hadamard multiplication by any Gram matrix contracts trace norm on Hermitian matrices. -/
theorem traceNorm_hadamard_le_of_isGramMatrix [Fintype Dom] [DecidableEq Dom]
    {X G : Matrix Dom Dom ℂ} (hX : X.IsHermitian) (hG : IsGramMatrix G) :
    (X ⊙ G).traceNorm ≤ X.traceNorm := by
  have hGt : IsGramMatrix Gᵀ := by
    refine ⟨?_, fun x => by simpa using hG.2 x⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext x y; simp [conjTranspose_apply, hG.1.isHermitian.apply], fun z => ?_⟩
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hG.1).2 (star z)
    have heq : star z ⬝ᵥ (Gᵀ *ᵥ z) = star (star z) ⬝ᵥ (G *ᵥ star z) := by
      simp only [dotProduct, Matrix.mulVec, transpose_apply, Pi.star_apply, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [heq]
    exact h1
  obtain ⟨E, hE⟩ := hadamardChannel_exists_kraus hGt
  have hEq : E.apply X = X ⊙ G := by simpa [Matrix.transpose_transpose] using hE X
  rw [← hEq]
  exact (channel_norm_contraction E).1 X hX

/-- Hadamard multiplication by `G` contracts operator norm on Hermitian matrices for Gram `G`. -/
theorem opNorm_hadamard_le_of_isGramMatrix [Fintype Dom] [DecidableEq Dom]
    {X G : Matrix Dom Dom ℂ} (hX : X.IsHermitian) (hG : IsGramMatrix G) :
    opNorm (X ⊙ G) ≤ opNorm X := by
  obtain ⟨E, hE⟩ := hadamardChannel_exists_kraus hG
  have hadj : E.adjoint X = X ⊙ G := by
    apply Matrix.ext; intro i j
    have htest : ∀ A : Matrix Dom Dom ℂ, hsInner (E.adjoint X) A = hsInner (X ⊙ G) A := fun A => by
      rw [E.hsInner_adjoint, hE A, hsInner_eq_sum, hsInner_eq_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [Matrix.hadamard_apply, transpose_apply]
      have hGxy : star (G x y) = G y x := by
        have := congrFun (congrFun hG.1.isHermitian.eq y) x
        simpa [conjTranspose_apply] using this
      rw [star_mul', hGxy]; ring
    have h1 := htest (Matrix.single i j 1)
    simp only [hsInner_eq_sum, Matrix.single_apply] at h1
    have heval : ∀ M : Matrix Dom Dom ℂ,
        (∑ x : Dom, ∑ y : Dom, star (M x y) * (if i = x ∧ j = y then (1 : ℂ) else 0)) =
        star (M i j) := fun M => by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro y _ hyj; simp [Ne.symm hyj]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · intro x _ hxi; refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hxi]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [heval, heval] at h1
    exact star_injective h1
  rw [← hadj]
  exact (channel_norm_contraction E).2 X hX

end AgreementMatrices

/-! ### Coherent oracle and quantum query algorithms (`sec:prelim-query`) -/

section QueryAlgorithms

variable {Dom ι Ω : Type*}

/-- Phase applied by the coherent oracle on index `k : Option ι` for input `x : Dom`.
`none` represents the dummy index `0` (phase `+1`), and `some i` represents index `i`
(phase `(-1)^(x_i)`). -/
@[expose] def oraclePhase (inp : Dom → ι → Bool) (x : Dom) : Option ι → ℂ
  | none => 1
  | some i => if inp x i then -1 else 1

lemma oraclePhase_none (inp : Dom → ι → Bool) (x : Dom) : oraclePhase inp x none = 1 := rfl
lemma oraclePhase_some (inp : Dom → ι → Bool) (x : Dom) (i : ι) :
    oraclePhase inp x (some i) = if inp x i then -1 else 1 := rfl

lemma oraclePhase_mul_self (inp : Dom → ι → Bool) (x : Dom) (k : Option ι) :
    oraclePhase inp x k * oraclePhase inp x k = 1 := by
  cases k with
  | none => simp [oraclePhase]
  | some i => cases h : inp x i <;> simp [oraclePhase, h]

lemma star_oraclePhase (inp : Dom → ι → Bool) (x : Dom) (k : Option ι) :
    star (oraclePhase inp x k) = oraclePhase inp x k := by
  cases k with
  | none => simp [oraclePhase]
  | some i => cases h : inp x i <;> simp [oraclePhase, h]

lemma star_oraclePhase_mul (inp : Dom → ι → Bool) (x y : Dom) (k : Option ι) :
    star (oraclePhase inp x k) * oraclePhase inp y k =
      match k with
      | none => 1
      | some i => if inp x i = inp y i then 1 else -1 := by
  cases k with
  | none => simp [oraclePhase]
  | some i => cases hx : inp x i <;> cases hy : inp y i <;> simp [oraclePhase, hx, hy]

/-- Coherent oracle matrix `O^x ⊗ I_α` on `Option ι × α` for any ancilla type `α`. -/
@[expose] def coherentOracleOn [DecidableEq ι] {α : Type*} [DecidableEq α]
    (inp : Dom → ι → Bool) (x : Dom) : Matrix (Option ι × α) (Option ι × α) ℂ :=
  Matrix.diagonal fun p => oraclePhase inp x p.1

lemma coherentOracleOn_def [DecidableEq ι] {α : Type*} [DecidableEq α]
    (inp : Dom → ι → Bool) (x : Dom) :
    coherentOracleOn (α := α) inp x = Matrix.diagonal fun p => oraclePhase inp x p.1 := rfl
lemma coherentOracleOn_apply [DecidableEq ι] {α : Type*} [DecidableEq α]
    (inp : Dom → ι → Bool) (x : Dom) (p q : Option ι × α) :
    coherentOracleOn inp x p q = if p = q then oraclePhase inp x p.1 else 0 := by
  simp [coherentOracleOn, Matrix.diagonal_apply]
lemma coherentOracleOn_isHermitian [DecidableEq ι] {α : Type*} [DecidableEq α]
    (inp : Dom → ι → Bool) (x : Dom) : (coherentOracleOn (α := α) inp x).IsHermitian := by
  ext p q; simp only [conjTranspose_apply, coherentOracleOn, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq; simp [star_oraclePhase]
  · simp [hpq, Ne.symm hpq]
lemma coherentOracleOn_mem_unitaryGroup [Fintype ι] [DecidableEq ι]
    {α : Type*} [Fintype α] [DecidableEq α] (inp : Dom → ι → Bool) (x : Dom) :
    coherentOracleOn (α := α) inp x ∈ Matrix.unitaryGroup (Option ι × α) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    (coherentOracleOn_isHermitian (α := α) inp x).eq]
  ext p q; simp only [coherentOracleOn, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply, oraclePhase_mul_self]

/-- Coherent oracle matrix `O^x ⊗ I_A` on the canonical work register `Option ι × Fin (d + 1)`. -/
@[expose] def coherentOracleMat [DecidableEq ι] (inp : Dom → ι → Bool) (x : Dom) (d : ℕ) :
    Matrix (Option ι × Fin (d + 1)) (Option ι × Fin (d + 1)) ℂ := coherentOracleOn inp x

/-- A `T`-query quantum algorithm in the coherent oracle model over inputs `inp : Dom → ι → Bool`
with ancilla register `Fin (d + 1)`. The work register is `Option ι × Fin (d + 1)` where `Option ι`
is the query-index register (`none` = dummy index `0`). -/
structure QueryAlgorithm [Fintype ι] [DecidableEq ι] (inp : Dom → ι → Bool) (T d : ℕ) where
  /-- The `T + 1` input-independent unitaries `U_0, ..., U_T` on the work register. -/
  unitaries : Fin (T + 1) →
    Matrix (Option ι × Fin (d + 1)) (Option ι × Fin (d + 1)) ℂ
  /-- Each `U_t` is unitary. -/
  unitary_mem : ∀ t : Fin (T + 1),
    unitaries t ∈ Matrix.unitaryGroup (Option ι × Fin (d + 1)) ℂ

namespace QueryAlgorithm

variable [Fintype ι] [DecidableEq ι] {inp : Dom → ι → Bool} {T d : ℕ}

/-- Recursive execution on an arbitrary ancilla type `α`. -/
@[expose] def execOn {α : Type*} [Fintype α] [DecidableEq α]
    (inp : Dom → ι → Bool) (U : Fin (T + 1) → Matrix (Option ι × α) (Option ι × α) ℂ) (x : Dom) :
    (t : ℕ) → t ≤ T → Matrix (Option ι × α) (Option ι × α) ℂ
  | 0, _ => U 0
  | t + 1, ht =>
    U ⟨t + 1, Nat.lt_succ_of_le ht⟩ * coherentOracleOn inp x *
      execOn inp U x t (Nat.le_of_succ_le ht)

lemma execOn_zero {α : Type*} [Fintype α] [DecidableEq α] (inp : Dom → ι → Bool)
    (U : Fin (T + 1) → Matrix (Option ι × α) (Option ι × α) ℂ) (x : Dom) (h0 : 0 ≤ T) :
    execOn inp U x 0 h0 = U 0 := rfl
lemma execOn_succ {α : Type*} [Fintype α] [DecidableEq α] (inp : Dom → ι → Bool)
    (U : Fin (T + 1) → Matrix (Option ι × α) (Option ι × α) ℂ) (x : Dom) (t : ℕ) (ht : t + 1 ≤ T) :
    execOn inp U x (t + 1) ht =
      U ⟨t + 1, Nat.lt_succ_of_le ht⟩ * coherentOracleOn inp x *
        execOn inp U x t (Nat.le_of_succ_le ht) := rfl

/-- Unitary `U_t O^x U_{t-1} ... O^x U_0` implemented by the first `t` queries of `alg`. -/
@[expose] def execUpTo (alg : QueryAlgorithm inp T d) (x : Dom) (t : ℕ) (ht : t ≤ T) :
    Matrix (Option ι × Fin (d + 1)) (Option ι × Fin (d + 1)) ℂ :=
  execOn inp alg.unitaries x t ht

lemma execUpTo_def (alg : QueryAlgorithm inp T d) (x : Dom) (t : ℕ) (ht : t ≤ T) :
    alg.execUpTo x t ht = execOn inp alg.unitaries x t ht := rfl

lemma execUpTo_mem_unitaryGroup (alg : QueryAlgorithm inp T d) (x : Dom) :
    ∀ (t : ℕ) (ht : t ≤ T),
      alg.execUpTo x t ht ∈ Matrix.unitaryGroup (Option ι × Fin (d + 1)) ℂ
  | 0, _ => alg.unitary_mem 0
  | t + 1, ht => by
    simp only [execUpTo, execOn]
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (alg.unitary_mem ⟨t + 1, Nat.lt_succ_of_le ht⟩)
        (coherentOracleOn_mem_unitaryGroup inp x))
      (alg.execUpTo_mem_unitaryGroup x t (Nat.le_of_succ_le ht))

/-- The total unitary `U_Q^x` implemented by `alg` on input `x`. -/
@[expose] def totalUnitary (alg : QueryAlgorithm inp T d) (x : Dom) :
    Matrix (Option ι × Fin (d + 1)) (Option ι × Fin (d + 1)) ℂ :=
  alg.execUpTo x T le_rfl

lemma totalUnitary_def (alg : QueryAlgorithm inp T d) (x : Dom) :
    alg.totalUnitary x = alg.execUpTo x T le_rfl := rfl

lemma totalUnitary_mem_unitaryGroup (alg : QueryAlgorithm inp T d) (x : Dom) :
    alg.totalUnitary x ∈ Matrix.unitaryGroup (Option ι × Fin (d + 1)) ℂ :=
  alg.execUpTo_mem_unitaryGroup x T le_rfl

/-- Initial computational basis state `|0⟩_W = |none, 0⟩`. -/
@[expose] noncomputable def initVec (α : Type*) [DecidableEq α] (d : ℕ) :
    EuclideanSpace ℂ (Option α × Fin (d + 1)) :=
  EuclideanSpace.single (none, (0 : Fin (d + 1))) (1 : ℂ)

lemma initVec_def (α : Type*) [DecidableEq α] (d : ℕ) :
    initVec α d = EuclideanSpace.single (none, (0 : Fin (d + 1))) (1 : ℂ) := rfl

lemma norm_initVec (d : ℕ) : ‖initVec ι d‖ = 1 := by
  simp [initVec]

/-- State of `alg` on input `x` after `t` queries (`0 ≤ t ≤ T`). -/
@[expose] noncomputable def stateAt (alg : QueryAlgorithm inp T d) (x : Dom) (t : ℕ) (ht : t ≤ T) :
    EuclideanSpace ℂ (Option ι × Fin (d + 1)) :=
  applyMat (alg.execUpTo x t ht) (initVec ι d)

lemma stateAt_def (alg : QueryAlgorithm inp T d) (x : Dom) (t : ℕ) (ht : t ≤ T) :
    alg.stateAt x t ht = applyMat (alg.execUpTo x t ht) (initVec ι d) := rfl

/-- Final state `|ψ_x⟩_W` of `alg` on input `x`. -/
@[expose] noncomputable def finalState (alg : QueryAlgorithm inp T d) (x : Dom) :
    EuclideanSpace ℂ (Option ι × Fin (d + 1)) :=
  alg.stateAt x T le_rfl

lemma finalState_def (alg : QueryAlgorithm inp T d) (x : Dom) :
    alg.finalState x = alg.stateAt x T le_rfl := rfl

lemma norm_stateAt (alg : QueryAlgorithm inp T d) (x : Dom) (t : ℕ) (ht : t ≤ T) :
    ‖alg.stateAt x t ht‖ = 1 := by
  rw [stateAt, norm_applyMat_unitary (alg.execUpTo_mem_unitaryGroup x t ht), norm_initVec]

lemma norm_finalState (alg : QueryAlgorithm inp T d) (x : Dom) :
    ‖alg.finalState x‖ = 1 :=
  alg.norm_stateAt x T le_rfl

/-- Gram matrix `Ψ^t` of `alg` after `t` queries. -/
@[expose] noncomputable def gramMatAt (alg : QueryAlgorithm inp T d) (t : ℕ) (ht : t ≤ T) :
    Matrix Dom Dom ℂ :=
  Matrix.of fun x y => inner ℂ (alg.stateAt x t ht) (alg.stateAt y t ht)

lemma gramMatAt_apply (alg : QueryAlgorithm inp T d) (t : ℕ) (ht : t ≤ T) (x y : Dom) :
    alg.gramMatAt t ht x y = inner ℂ (alg.stateAt x t ht) (alg.stateAt y t ht) := rfl

/-- Final Gram matrix `Ψ_Q` generated by `alg`. -/
@[expose] noncomputable def gramMat (alg : QueryAlgorithm inp T d) : Matrix Dom Dom ℂ :=
  alg.gramMatAt T le_rfl

lemma gramMat_def (alg : QueryAlgorithm inp T d) : alg.gramMat = alg.gramMatAt T le_rfl := rfl

lemma gramMatAt_zero (alg : QueryAlgorithm inp T d) :
    alg.gramMatAt 0 (Nat.zero_le T) = allOnes Dom := by
  ext x y
  simp only [gramMatAt, stateAt, execUpTo, execOn, allOnes_apply, Matrix.of_apply]
  rw [inner_applyMat_unitary (alg.unitary_mem 0), inner_self_eq_norm_sq_to_K, norm_initVec]
  norm_num

lemma gramMatAt_isGramMatrix [Finite Dom] (alg : QueryAlgorithm inp T d) (t : ℕ) (ht : t ≤ T) :
    IsGramMatrix (alg.gramMatAt t ht) := by
  let : Fintype Dom := Fintype.ofFinite Dom
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext x y; simp [conjTranspose_apply, gramMatAt, inner_conj_symm], fun z => ?_⟩
    have hsum : star z ⬝ᵥ (alg.gramMatAt t ht *ᵥ z) =
        inner ℂ (∑ x : Dom, z x • alg.stateAt x t ht) (∑ y : Dom, z y • alg.stateAt y t ht) := by
      simp only [dotProduct, Matrix.mulVec, gramMatAt, Matrix.of_apply, Pi.star_apply,
        sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [starRingEnd_apply]; ring
    rw [hsum, Complex.nonneg_iff]
    refine ⟨?_, ?_⟩
    · have hre := inner_self_eq_norm_sq (𝕜 := ℂ) (∑ x : Dom, z x • alg.stateAt x t ht)
      change 0 ≤ RCLike.re (inner ℂ _ _)
      rw [hre]; positivity
    · exact (inner_self_im (𝕜 := ℂ) (∑ x : Dom, z x • alg.stateAt x t ht)).symm
  · simp only [gramMatAt, Matrix.of_apply, inner_self_eq_norm_sq_to_K, alg.norm_stateAt x t ht]
    norm_num

lemma gramMat_isGramMatrix [Finite Dom] (alg : QueryAlgorithm inp T d) :
    IsGramMatrix alg.gramMat :=
  alg.gramMatAt_isGramMatrix T le_rfl

/-- Convert a sequence of `T + 1` unitaries on `Option ι × α` into a `QueryAlgorithm` via an
equivalence `e : α ≃ Fin (d + 1)`. -/
@[expose] def ofEquiv {α : Type*} [Fintype α] [DecidableEq α] (e : α ≃ Fin (d + 1))
    (U : Fin (T + 1) → Matrix (Option ι × α) (Option ι × α) ℂ)
    (hU : ∀ t, U t ∈ Matrix.unitaryGroup (Option ι × α) ℂ) :
    QueryAlgorithm inp T d where
  unitaries := fun t => (U t).submatrix (Prod.map id e.symm) (Prod.map id e.symm)
  unitary_mem := fun t => by
    let σ : Option ι × Fin (d + 1) ≃ Option ι × α := Equiv.prodCongr (Equiv.refl _) e.symm
    change (U t).submatrix σ σ ∈ Matrix.unitaryGroup _ ℂ
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
    have hUt : (U t)ᴴ * U t = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp (hU t)
    rw [hUt, Matrix.submatrix_one_equiv]

lemma execUpTo_ofEquiv {α : Type*} [Fintype α] [DecidableEq α] (e : α ≃ Fin (d + 1))
    (U : Fin (T + 1) → Matrix (Option ι × α) (Option ι × α) ℂ)
    (hU : ∀ t, U t ∈ Matrix.unitaryGroup (Option ι × α) ℂ)
    (x : Dom) : ∀ (t : ℕ) (ht : t ≤ T),
      (ofEquiv (inp := inp) e U hU).execUpTo x t ht =
        (execOn inp U x t ht).submatrix (Prod.map id e.symm) (Prod.map id e.symm)
  | 0, _ => rfl
  | t + 1, ht => by
    let σ : Option ι × Fin (d + 1) ≃ Option ι × α := Equiv.prodCongr (Equiv.refl _) e.symm
    have hO : coherentOracleOn (α := Fin (d + 1)) inp x =
        (coherentOracleOn (α := α) inp x).submatrix σ σ := by
      ext p q
      simp only [coherentOracleOn, Matrix.submatrix_apply, Matrix.diagonal_apply]
      by_cases hpq : p = q
      · subst hpq; simp [σ]
      · have hne : σ p ≠ σ q := fun h => hpq (σ.injective h)
        simp [hpq, hne]
    change (U ⟨t + 1, _⟩).submatrix σ σ * coherentOracleOn (α := Fin (d + 1)) inp x *
        (ofEquiv (inp := inp) e U hU).execUpTo x t (Nat.le_of_succ_le ht) = _
    rw [execUpTo_ofEquiv e U hU x t (Nat.le_of_succ_le ht)]
    change (U ⟨t + 1, _⟩).submatrix σ σ * coherentOracleOn (α := Fin (d + 1)) inp x *
        (execOn inp U x t _).submatrix σ σ = _
    rw [hO, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rfl

/-- Left-compose the final unitary `U_T` of `alg` with an input-independent unitary `V`. -/
@[expose] def compFinal (alg : QueryAlgorithm inp T d)
    (V : Matrix (Option ι × Fin (d + 1)) (Option ι × Fin (d + 1)) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Option ι × Fin (d + 1)) ℂ) :
    QueryAlgorithm inp T d where
  unitaries := fun t => if t.1 = T then V * alg.unitaries t else alg.unitaries t
  unitary_mem := fun t => by
    split_ifs
    · exact Submonoid.mul_mem _ hV (alg.unitary_mem t)
    · exact alg.unitary_mem t

lemma execUpTo_compFinal_lt (alg : QueryAlgorithm inp T d)
    (V : Matrix (Option ι × Fin (d + 1)) (Option ι × Fin (d + 1)) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Option ι × Fin (d + 1)) ℂ)
    (x : Dom) : ∀ (t : ℕ) (ht : t < T),
      (alg.compFinal V hV).execUpTo x t (Nat.le_of_lt ht) =
        alg.execUpTo x t (Nat.le_of_lt ht)
  | 0, ht => by simp [execUpTo, execOn, compFinal, Nat.ne_of_lt ht]
  | t + 1, ht => by
    change (alg.compFinal V hV).unitaries ⟨t + 1, _⟩ * coherentOracleOn inp x *
        (alg.compFinal V hV).execUpTo x t (Nat.le_of_lt (Nat.lt_of_succ_lt ht)) =
      alg.unitaries ⟨t + 1, _⟩ * coherentOracleOn inp x *
        alg.execUpTo x t (Nat.le_of_lt (Nat.lt_of_succ_lt ht))
    rw [execUpTo_compFinal_lt alg V hV x t (Nat.lt_of_succ_lt ht)]
    simp [compFinal, Nat.ne_of_lt ht]

lemma totalUnitary_compFinal (alg : QueryAlgorithm inp T d)
    (V : Matrix (Option ι × Fin (d + 1)) (Option ι × Fin (d + 1)) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Option ι × Fin (d + 1)) ℂ) (x : Dom) :
    (alg.compFinal V hV).totalUnitary x = V * alg.totalUnitary x := by
  cases T with
  | zero => simp [totalUnitary, execUpTo, execOn, compFinal]
  | succ n =>
    change (alg.compFinal V hV).unitaries ⟨n + 1, _⟩ * coherentOracleOn inp x *
        (alg.compFinal V hV).execUpTo x n (Nat.le_succ n) =
      V * (alg.unitaries ⟨n + 1, _⟩ * coherentOracleOn inp x *
        alg.execUpTo x n (Nat.le_succ n))
    rw [execUpTo_compFinal_lt alg V hV x n (Nat.lt_succ_self n)]
    simp [compFinal, Matrix.mul_assoc]

/-- Right-compose the initial unitary `U_0` of `alg` with an input-independent unitary `V`. -/
@[expose] def compInit (alg : QueryAlgorithm inp T d)
    (V : Matrix (Option ι × Fin (d + 1)) (Option ι × Fin (d + 1)) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Option ι × Fin (d + 1)) ℂ) :
    QueryAlgorithm inp T d where
  unitaries := fun t => if t.1 = 0 then alg.unitaries t * V else alg.unitaries t
  unitary_mem := fun t => by
    split_ifs
    · exact Submonoid.mul_mem _ (alg.unitary_mem t) hV
    · exact alg.unitary_mem t

lemma execUpTo_compInit (alg : QueryAlgorithm inp T d)
    (V : Matrix (Option ι × Fin (d + 1)) (Option ι × Fin (d + 1)) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Option ι × Fin (d + 1)) ℂ) (x : Dom) :
    ∀ (t : ℕ) (ht : t ≤ T),
      (alg.compInit V hV).execUpTo x t ht = alg.execUpTo x t ht * V
  | 0, _ => by simp [execUpTo, execOn, compInit]
  | t + 1, ht => by
    change (alg.compInit V hV).unitaries ⟨t + 1, _⟩ * coherentOracleOn inp x *
        (alg.compInit V hV).execUpTo x t (Nat.le_of_succ_le ht) =
      alg.unitaries ⟨t + 1, _⟩ * coherentOracleOn inp x *
        alg.execUpTo x t (Nat.le_of_succ_le ht) * V
    rw [execUpTo_compInit alg V hV x t (Nat.le_of_succ_le ht)]
    simp [compInit, Matrix.mul_assoc]

lemma totalUnitary_compInit (alg : QueryAlgorithm inp T d)
    (V : Matrix (Option ι × Fin (d + 1)) (Option ι × Fin (d + 1)) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Option ι × Fin (d + 1)) ℂ) (x : Dom) :
    (alg.compInit V hV).totalUnitary x = alg.totalUnitary x * V :=
  alg.execUpTo_compInit V hV x T le_rfl

/-- Reverse (adjoint) a `T`-query algorithm to implement `(U_Q^x)ᴴ` in `T` queries. -/
@[expose] def reverse (alg : QueryAlgorithm inp T d) : QueryAlgorithm inp T d where
  unitaries := fun t => (alg.unitaries ⟨T - t.1, by omega⟩)ᴴ
  unitary_mem := fun t => by
    have hU := (Matrix.mem_unitaryGroup_iff).mp (alg.unitary_mem ⟨T - t.1, by omega⟩)
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    simpa [Matrix.star_eq_conjTranspose] using hU

private lemma execOn_congr {α : Type*} [Fintype α] [DecidableEq α]
    {T : ℕ} (U V : Fin (T + 1) → Matrix (Option ι × α) (Option ι × α) ℂ)
    (x : Dom) (t : ℕ) (ht : t ≤ T) (hUV : ∀ k : Fin (T + 1), k.1 ≤ t → U k = V k) :
    execOn inp U x t ht = execOn inp V x t ht := by
  induction t with
  | zero => exact hUV 0 (Nat.zero_le 0)
  | succ k ih =>
    simp only [execOn]
    rw [hUV ⟨k + 1, Nat.lt_succ_of_le ht⟩ le_rfl,
      ih (Nat.le_of_succ_le ht) (fun j hj => hUV j (Nat.le_succ_of_le hj))]

private lemma execOn_cast {α : Type*} [Fintype α] [DecidableEq α]
    {T : ℕ} (U : Fin (T + 2) → Matrix (Option ι × α) (Option ι × α) ℂ) (x : Dom) :
    ∀ (t : ℕ) (ht : t ≤ T),
      execOn inp U x t (Nat.le_succ_of_le ht) =
        execOn inp (fun k : Fin (T + 1) => U k.castSucc) x t ht
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [execOn]
    rw [execOn_cast U x k (Nat.le_of_succ_le hk)]
    rfl

private lemma execOn_succ_right {α : Type*} [Fintype α] [DecidableEq α] (x : Dom) :
    ∀ (T : ℕ) (U : Fin (T + 2) → Matrix (Option ι × α) (Option ι × α) ℂ),
      execOn inp U x (T + 1) le_rfl =
        execOn inp (fun k : Fin (T + 1) => U k.succ) x T le_rfl *
          coherentOracleOn inp x * U 0
  | 0, U => by simp [execOn]
  | n + 1, U => by
    let U' : Fin (n + 2) → Matrix (Option ι × α) (Option ι × α) ℂ := fun k => U k.castSucc
    have h1 : execOn inp U x (n + 1) (Nat.le_succ (n + 1)) = execOn inp U' x (n + 1) le_rfl :=
      execOn_cast U x (n + 1) le_rfl
    have h2 : execOn inp (fun k : Fin (n + 2) => U k.succ) x n (Nat.le_succ n) =
        execOn inp (fun k : Fin (n + 1) => U' k.succ) x n le_rfl :=
      execOn_cast (fun k : Fin (n + 2) => U k.succ) x n le_rfl
    change U ⟨n + 2, Nat.lt_succ_self _⟩ * coherentOracleOn inp x *
        execOn inp U x (n + 1) (Nat.le_succ (n + 1)) =
      U ⟨n + 2, Nat.lt_succ_self _⟩ * coherentOracleOn inp x *
        execOn inp (fun k : Fin (n + 2) => U k.succ) x n (Nat.le_succ n) *
        coherentOracleOn inp x * U 0
    rw [h1, h2, execOn_succ_right x n U']
    simp only [U', Fin.castSucc_zero, Matrix.mul_assoc]

private lemma execOn_reverse {α : Type*} [Fintype α] [DecidableEq α] (x : Dom) :
    ∀ (T : ℕ) (U : Fin (T + 1) → Matrix (Option ι × α) (Option ι × α) ℂ),
      execOn inp (fun t : Fin (T + 1) => (U ⟨T - t.1, by omega⟩)ᴴ) x T le_rfl =
        (execOn inp U x T le_rfl)ᴴ
  | 0, U => by simp [execOn]
  | n + 1, U => by
    let Urev : Fin (n + 2) → Matrix (Option ι × α) (Option ι × α) ℂ :=
      fun t => (U ⟨n + 1 - t.1, by omega⟩)ᴴ
    let U' : Fin (n + 1) → Matrix (Option ι × α) (Option ι × α) ℂ := fun k => U k.succ
    have hprefix : execOn inp Urev x n (Nat.le_succ n) =
        execOn inp (fun t : Fin (n + 1) => (U' ⟨n - t.1, by omega⟩)ᴴ) x n le_rfl := by
      rw [execOn_cast Urev x n le_rfl]
      refine execOn_congr _ _ x n le_rfl fun k _ => ?_
      have hidx : (⟨n + 1 - k.1, by omega⟩ : Fin (n + 2)) =
          (⟨n - k.1, by omega⟩ : Fin (n + 1)).succ := by
        apply Fin.ext; simp [Fin.succ]; omega
      simp [Urev, U', hidx]
    change Urev ⟨n + 1, Nat.lt_succ_self _⟩ * coherentOracleOn inp x *
        execOn inp Urev x n (Nat.le_succ n) =
      (execOn inp U x (n + 1) le_rfl)ᴴ
    rw [hprefix, execOn_reverse x n U', execOn_succ_right x n U]
    simp only [Urev, Nat.sub_self, Matrix.conjTranspose_mul,
      (coherentOracleOn_isHermitian (α := α) inp x).eq, Matrix.mul_assoc]
    rfl

lemma totalUnitary_reverse (alg : QueryAlgorithm inp T d) (x : Dom) :
    alg.reverse.totalUnitary x = (alg.totalUnitary x)ᴴ :=
  execOn_reverse x T alg.unitaries

/-- Compose two algorithms with the same ancilla dimension `d`: `alg₁` followed by `alg₂`, using
`T₁ + T₂` queries. -/
@[expose]
def compose {T₁ T₂ : ℕ} (alg₁ : QueryAlgorithm inp T₁ d) (alg₂ : QueryAlgorithm inp T₂ d) :
    QueryAlgorithm inp (T₁ + T₂) d where
  unitaries := fun t =>
    if hlt : t.1 < T₁ then alg₁.unitaries ⟨t.1, Nat.lt_succ_of_lt hlt⟩
    else if t.1 = T₁ then
      alg₂.unitaries 0 * alg₁.unitaries ⟨T₁, Nat.lt_succ_self T₁⟩
    else alg₂.unitaries ⟨t.1 - T₁, by omega⟩
  unitary_mem := fun t => by
    split_ifs
    · exact alg₁.unitary_mem _
    · exact Submonoid.mul_mem _ (alg₂.unitary_mem 0) (alg₁.unitary_mem _)
    · exact alg₂.unitary_mem _

lemma totalUnitary_compose {T₁ T₂ : ℕ} (alg₁ : QueryAlgorithm inp T₁ d)
    (alg₂ : QueryAlgorithm inp T₂ d) (x : Dom) :
    (alg₁.compose alg₂).totalUnitary x = alg₂.totalUnitary x * alg₁.totalUnitary x := by
  have h1 : ∀ (t : ℕ) (ht : t < T₁),
      (alg₁.compose alg₂).execUpTo x t (by omega) = alg₁.execUpTo x t (Nat.le_of_lt ht) := by
    intro t; induction t with
    | zero => intro ht; simp [execUpTo, execOn, compose, ht]
    | succ k ih =>
      intro ht
      change (alg₁.compose alg₂).unitaries ⟨k + 1, _⟩ * coherentOracleOn inp x *
          (alg₁.compose alg₂).execUpTo x k _ =
        alg₁.unitaries ⟨k + 1, _⟩ * coherentOracleOn inp x *
          alg₁.execUpTo x k (Nat.le_of_lt (Nat.lt_of_succ_lt ht))
      rw [ih (Nat.lt_of_succ_lt ht)]
      simp [compose, ht]
  have hmid : (alg₁.compose alg₂).execUpTo x T₁ (Nat.le_add_right T₁ T₂) =
      alg₂.unitaries 0 * alg₁.totalUnitary x := by
    cases T₁ with
    | zero => simp [execUpTo, execOn, compose, totalUnitary]
    | succ n =>
      change (alg₁.compose alg₂).unitaries ⟨n + 1, _⟩ * coherentOracleOn inp x *
          (alg₁.compose alg₂).execUpTo x n _ =
        alg₂.unitaries 0 * (alg₁.unitaries ⟨n + 1, _⟩ * coherentOracleOn inp x *
          alg₁.execUpTo x n (Nat.le_succ n))
      rw [h1 n (Nat.lt_succ_self n)]
      simp [compose, Matrix.mul_assoc]
  have h2 : ∀ (k : ℕ) (hk : k ≤ T₂),
      (alg₁.compose alg₂).execUpTo x (T₁ + k) (Nat.add_le_add_left hk T₁) =
        alg₂.execUpTo x k hk * alg₁.totalUnitary x := by
    intro k; induction k with
    | zero => intro _; simpa [execUpTo, execOn] using hmid
    | succ k ih =>
      intro hk
      change (alg₁.compose alg₂).unitaries ⟨T₁ + k + 1, _⟩ *
          coherentOracleOn inp x *
          (alg₁.compose alg₂).execUpTo x (T₁ + k) _ =
        alg₂.unitaries ⟨k + 1, _⟩ * coherentOracleOn inp x *
          alg₂.execUpTo x k (Nat.le_of_succ_le hk) * alg₁.totalUnitary x
      have hU : (alg₁.compose alg₂).unitaries ⟨T₁ + k + 1, by omega⟩ =
          alg₂.unitaries ⟨k + 1, Nat.lt_succ_of_le hk⟩ := by
        simp only [compose, show ¬(T₁ + k + 1 < T₁) by omega,
          show T₁ + k + 1 ≠ T₁ by omega, ↓reduceDIte, ↓reduceIte]
        congr 1; apply Fin.ext; dsimp; omega
      rw [hU, ih (Nat.le_of_succ_le hk)]
      simp only [Matrix.mul_assoc]
  exact h2 T₂ le_rfl

/-- Pad equivalence `Fin (a + 1) ⊕ Fin (d - a) ≃ Fin (d + 1)`. -/
@[expose] def padEquiv (a d : ℕ) (h : a ≤ d) : Fin (a + 1) ⊕ Fin (d - a) ≃ Fin (d + 1) :=
  (finSumFinEquiv).trans (finCongr (by omega))

/-- Embed a vector in `Option ι × Fin (a + 1)` into `Option ι × Fin (d + 1)` by zero-padding. -/
@[expose] noncomputable def embedVec {a d : ℕ} (_h : a ≤ d)
    (v : EuclideanSpace ℂ (Option ι × Fin (a + 1))) :
    EuclideanSpace ℂ (Option ι × Fin (d + 1)) :=
  (EuclideanSpace.equiv _ _).symm fun p =>
    if hp : p.2.1 < a + 1 then v (p.1, ⟨p.2.1, hp⟩) else 0

omit [DecidableEq ι] in
lemma inner_embedVec {a d : ℕ} (h : a ≤ d)
    (u v : EuclideanSpace ℂ (Option ι × Fin (a + 1))) :
    inner ℂ (embedVec h u) (embedVec h v) = inner ℂ u v := by
  rw [inner_eq_star_dotProduct_left, inner_eq_star_dotProduct_left]
  simp only [dotProduct, embedVec, Pi.star_apply]
  change ∑ p : Option ι × Fin (d + 1),
      star (if hp : p.2.1 < a + 1 then u (p.1, ⟨p.2.1, hp⟩) else 0) *
      (if hp : p.2.1 < a + 1 then v (p.1, ⟨p.2.1, hp⟩) else 0) = _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  have heq : (∑ j : Fin (d + 1),
      star (if hp : j.1 < a + 1 then u (k, ⟨j.1, hp⟩) else 0) *
        (if hp : j.1 < a + 1 then v (k, ⟨j.1, hp⟩) else 0)) =
      ∑ z : Fin (a + 1) ⊕ Fin (d - a),
        match z with
        | Sum.inl r => star (u (k, r)) * v (k, r)
        | Sum.inr _ => 0 := by
    refine Fintype.sum_equiv (padEquiv a d h).symm _ _ fun j => ?_
    cases hzj : (padEquiv a d h).symm j with
    | inl r =>
      have hj : j = padEquiv a d h (Sum.inl r) :=
        (Equiv.symm_apply_eq (padEquiv a d h)).mp hzj
      have hjv : j.1 = r.1 := by simp [hj, padEquiv, finSumFinEquiv]
      have hlt : j.1 < a + 1 := by omega
      have hfin : (⟨j.1, hlt⟩ : Fin (a + 1)) = r := Fin.ext hjv
      simp [hlt, hfin]
    | inr r =>
      have hj : j = padEquiv a d h (Sum.inr r) :=
        (Equiv.symm_apply_eq (padEquiv a d h)).mp hzj
      have hjv : j.1 = a + 1 + r.1 := by simp [hj, padEquiv, finSumFinEquiv]
      have hnotlt : ¬(j.1 < a + 1) := by omega
      simp [hnotlt]
  simpa [Fintype.sum_sum_type] using heq

private def padLiftU {d d' : ℕ}
    (M : Matrix (Option ι × Fin (d + 1)) (Option ι × Fin (d + 1)) ℂ) :
    Matrix (Option ι × (Fin (d + 1) ⊕ Fin (d' - d)))
      (Option ι × (Fin (d + 1) ⊕ Fin (d' - d))) ℂ :=
  Matrix.of fun p q =>
    match p.2, q.2 with
    | Sum.inl i, Sum.inl j => M (p.1, i) (q.1, j)
    | Sum.inr i, Sum.inr j => if p.1 = q.1 ∧ i = j then 1 else 0
    | _, _ => 0

/-- Pad `alg` from ancilla dimension `d` to `d'` (`d ≤ d'`). -/
def pad {d' : ℕ} (alg : QueryAlgorithm inp T d) (hd : d ≤ d') : QueryAlgorithm inp T d' :=
  ofEquiv (padEquiv d d' hd) (fun t => padLiftU (d' := d') (alg.unitaries t)) fun t => by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    have hUt : (alg.unitaries t)ᴴ * alg.unitaries t = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff').mp (alg.unitary_mem t)
    ext p q
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    rcases p with ⟨kp, ip | ip⟩ <;> rcases q with ⟨kq, iq | iq⟩
    · have hsum : (∑ k : Option ι, ∑ r : Fin (d + 1) ⊕ Fin (d' - d),
          star (padLiftU (d' := d') (alg.unitaries t) (k, r) (kp, Sum.inl ip)) *
            padLiftU (d' := d') (alg.unitaries t) (k, r) (kq, Sum.inl iq)) =
          ((alg.unitaries t)ᴴ * alg.unitaries t) (kp, ip) (kq, iq) := by
        simp only [Fintype.sum_sum_type, padLiftU, Matrix.of_apply, mul_zero,
          Finset.sum_const_zero, add_zero, Matrix.mul_apply, conjTranspose_apply,
          Fintype.sum_prod_type]
      rw [hsum, hUt, Matrix.one_apply]
      by_cases h : (kp, ip) = (kq, iq)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · have hne : (kp, (Sum.inl ip : Fin (d + 1) ⊕ Fin (d' - d))) ≠ (kq, Sum.inl iq) := by
          intro heq
          rcases Prod.mk.inj heq with ⟨hk, hi⟩
          exact h (Prod.ext hk (Sum.inl.inj hi))
        simp [h, hne]
    · simp only [Fintype.sum_sum_type, padLiftU, Matrix.of_apply, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, star_zero]
      simp
    · simp only [Fintype.sum_sum_type, padLiftU, Matrix.of_apply, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, star_zero]
      simp
    · simp only [Fintype.sum_sum_type, padLiftU, Matrix.of_apply, mul_zero,
        Finset.sum_const_zero, zero_add, star_zero]
      rw [Finset.sum_eq_single kp]
      · rw [Finset.sum_eq_single ip]
        · by_cases h : kp = kq ∧ ip = iq
          · rcases h with ⟨rfl, rfl⟩; simp
          · have hne : (kp, (Sum.inr ip : Fin (d + 1) ⊕ Fin (d' - d))) ≠ (kq, Sum.inr iq) := by
              intro heq
              rcases Prod.mk.inj heq with ⟨hk, hi⟩
              exact h ⟨hk, Sum.inr.inj hi⟩
            simp [h, hne]
        · intro r _ hrip; simp [hrip]
        · intro h; exact (h (Finset.mem_univ ip)).elim
      · intro k _ hkp; refine Finset.sum_eq_zero fun r _ => by simp [hkp]
      · intro h; exact (h (Finset.mem_univ kp)).elim

lemma applyMat_pad_embedVec {d' : ℕ} (alg : QueryAlgorithm inp T d) (hd : d ≤ d')
    (x : Dom) (v : EuclideanSpace ℂ (Option ι × Fin (d + 1))) :
    applyMat ((alg.pad hd).totalUnitary x) (embedVec hd v) =
      embedVec hd (applyMat (alg.totalUnitary x) v) := by
  let O := coherentOracleOn (α := Fin (d + 1) ⊕ Fin (d' - d)) inp x
  have hzero_top : ∀ (t : ℕ) (ht : t ≤ T) (r : Option ι × Fin (d' - d))
      (q : Option ι × Fin (d + 1)),
      execOn inp (fun s => padLiftU (d' := d') (alg.unitaries s)) x t ht
        (r.1, Sum.inr r.2) (q.1, Sum.inl q.2) = 0 := by
    intro t; induction t with
    | zero => intro _ r q; simp [execOn, padLiftU]
    | succ m ihm =>
      intro ht r q
      rw [execOn, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [Fintype.sum_sum_type]
      have hleft : ∀ j : Fin (d + 1),
          (padLiftU (d' := d') (alg.unitaries ⟨m + 1, Nat.lt_succ_of_le ht⟩) * O)
            (r.1, Sum.inr r.2) (c, Sum.inl j) *
            execOn inp (fun s => padLiftU (d' := d') (alg.unitaries s)) x m
              (Nat.le_of_succ_le ht) (c, Sum.inl j) (q.1, Sum.inl q.2) = 0 := fun j => by
        simp [O, coherentOracleOn, Matrix.mul_diagonal, padLiftU]
      have hright : ∀ j : Fin (d' - d),
          (padLiftU (d' := d') (alg.unitaries ⟨m + 1, Nat.lt_succ_of_le ht⟩) * O)
            (r.1, Sum.inr r.2) (c, Sum.inr j) *
            execOn inp (fun s => padLiftU (d' := d') (alg.unitaries s)) x m
              (Nat.le_of_succ_le ht) (c, Sum.inr j) (q.1, Sum.inl q.2) = 0 := fun j => by
        rw [ihm (Nat.le_of_succ_le ht) (c, j) q, mul_zero]
      rw [Finset.sum_eq_zero fun j _ => hleft j, Finset.sum_eq_zero fun j _ => hright j, zero_add]
  have hexec : ∀ (t : ℕ) (ht : t ≤ T),
      ∀ (p q : Option ι × Fin (d + 1)),
        execOn inp (fun s => padLiftU (d' := d') (alg.unitaries s)) x t ht
          (p.1, Sum.inl p.2) (q.1, Sum.inl q.2) = alg.execUpTo x t ht p q := by
    intro t; induction t with
    | zero => intro _ p q; rfl
    | succ k ih =>
      intro ht p q
      unfold QueryAlgorithm.execUpTo
      rw [execOn, execOn, Matrix.mul_apply, Matrix.mul_apply,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Fintype.sum_sum_type]
      have hright : ∀ j : Fin (d' - d),
          (padLiftU (d' := d') (alg.unitaries ⟨k + 1, Nat.lt_succ_of_le ht⟩) * O)
            (p.1, Sum.inl p.2) (c, Sum.inr j) *
            execOn inp (fun s => padLiftU (d' := d') (alg.unitaries s)) x k
              (Nat.le_of_succ_le ht) (c, Sum.inr j) (q.1, Sum.inl q.2) = 0 := fun j => by
        simp [O, coherentOracleOn, Matrix.mul_diagonal, padLiftU]
      rw [Finset.sum_eq_zero fun j _ => hright j, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hleft : (padLiftU (d' := d') (alg.unitaries ⟨k + 1, Nat.lt_succ_of_le ht⟩) * O)
          (p.1, Sum.inl p.2) (c, Sum.inl j) =
          (alg.unitaries ⟨k + 1, Nat.lt_succ_of_le ht⟩ *
            coherentOracleOn (α := Fin (d + 1)) inp x) p (c, j) := by
        simp [O, coherentOracleOn, Matrix.mul_diagonal, padLiftU]
      rw [hleft, ih (Nat.le_of_succ_le ht) (c, j) q]
      rfl
  apply (EuclideanSpace.equiv _ _).injective
  ext p
  have hpad : (alg.pad hd).totalUnitary x =
      (execOn inp (fun s => padLiftU (d' := d') (alg.unitaries s)) x T le_rfl).submatrix
        (Prod.map id (padEquiv d d' hd).symm) (Prod.map id (padEquiv d d' hd).symm) :=
    execUpTo_ofEquiv (padEquiv d d' hd) _ _ x T le_rfl
  have hpad_app : ∀ a b : Option ι × Fin (d' + 1),
      (alg.pad hd).totalUnitary x a b =
        execOn inp (fun s => padLiftU (d' := d') (alg.unitaries s)) x T le_rfl
          (a.1, (padEquiv d d' hd).symm a.2) (b.1, (padEquiv d d' hd).symm b.2) := fun a b => by
    rw [hpad, Matrix.submatrix_apply]; rfl
  change (∑ q : Option ι × Fin (d' + 1),
      (alg.pad hd).totalUnitary x p q *
        (if hq : q.2.1 < d + 1 then v (q.1, ⟨q.2.1, hq⟩) else 0)) =
    if hp : p.2.1 < d + 1 then
      ∑ q : Option ι × Fin (d + 1), alg.totalUnitary x (p.1, ⟨p.2.1, hp⟩) q * v q
    else 0
  simp_rw [hpad_app]
  rw [Fintype.sum_prod_type]
  have hqsum : ∀ c : Option ι,
      (∑ j : Fin (d' + 1),
        execOn inp (fun s => padLiftU (d' := d') (alg.unitaries s)) x T le_rfl
          (p.1, (padEquiv d d' hd).symm p.2) (c, (padEquiv d d' hd).symm j) *
          (if hq : j.1 < d + 1 then v (c, ⟨j.1, hq⟩) else 0)) =
      ∑ j : Fin (d + 1),
        execOn inp (fun s => padLiftU (d' := d') (alg.unitaries s)) x T le_rfl
          (p.1, (padEquiv d d' hd).symm p.2) (c, Sum.inl j) * v (c, j) := fun c => by
    have h1 : (∑ j : Fin (d' + 1),
        execOn inp (fun s => padLiftU (d' := d') (alg.unitaries s)) x T le_rfl
          (p.1, (padEquiv d d' hd).symm p.2) (c, (padEquiv d d' hd).symm j) *
          (if hq : j.1 < d + 1 then v (c, ⟨j.1, hq⟩) else 0)) =
        ∑ z : Fin (d + 1) ⊕ Fin (d' - d),
          match z with
          | Sum.inl r => execOn inp (fun s => padLiftU (d' := d') (alg.unitaries s)) x T le_rfl
              (p.1, (padEquiv d d' hd).symm p.2) (c, Sum.inl r) * v (c, r)
          | Sum.inr _ => 0 := by
      refine Fintype.sum_equiv (padEquiv d d' hd).symm _ _ fun j => ?_
      cases hzj : (padEquiv d d' hd).symm j with
      | inl r =>
        have hj : j = padEquiv d d' hd (Sum.inl r) :=
          (Equiv.symm_apply_eq (padEquiv d d' hd)).mp hzj
        have hjv : j.1 = r.1 := by simp [hj, padEquiv, finSumFinEquiv]
        have hlt : j.1 < d + 1 := by omega
        have hfin : (⟨j.1, hlt⟩ : Fin (d + 1)) = r := Fin.ext hjv
        simp [hlt, hfin]
      | inr r =>
        have hj : j = padEquiv d d' hd (Sum.inr r) :=
          (Equiv.symm_apply_eq (padEquiv d d' hd)).mp hzj
        have hjv : j.1 = d + 1 + r.1 := by simp [hj, padEquiv, finSumFinEquiv]
        have hnotlt : ¬(j.1 < d + 1) := by omega
        simp [hnotlt]
    simpa [Fintype.sum_sum_type] using h1
  simp_rw [hqsum]
  cases hzp : (padEquiv d d' hd).symm p.2 with
  | inl ip =>
    have hp_eq : p.2 = padEquiv d d' hd (Sum.inl ip) :=
      (Equiv.symm_apply_eq (padEquiv d d' hd)).mp hzp
    have hpv : p.2.1 = ip.1 := by simp [hp_eq, padEquiv, finSumFinEquiv]
    have hplt : p.2.1 < d + 1 := by omega
    have hfin : (⟨p.2.1, hplt⟩ : Fin (d + 1)) = ip := Fin.ext hpv
    simp only [hplt, ↓reduceDIte, hfin]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hexec T le_rfl (p.1, ip) (c, j), totalUnitary]
  | inr ip =>
    have hp_eq : p.2 = padEquiv d d' hd (Sum.inr ip) :=
      (Equiv.symm_apply_eq (padEquiv d d' hd)).mp hzp
    have hpv : p.2.1 = d + 1 + ip.1 := by simp [hp_eq, padEquiv, finSumFinEquiv]
    have hnotlt : ¬(p.2.1 < d + 1) := by omega
    simp only [hnotlt, ↓reduceDIte]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ => ?_
    rw [hzero_top T le_rfl (p.1, ip) (c, j), zero_mul]

omit [Fintype ι] in
lemma embedVec_initVec {a d : ℕ} (h : a ≤ d) :
    embedVec h (initVec ι a) = initVec ι d := by
  apply (EuclideanSpace.equiv _ _).injective; ext p
  simp only [embedVec, initVec]
  rcases p with ⟨k, j⟩
  have hsingle : ∀ (n : ℕ) (q : Option ι × Fin (n + 1)),
      (EuclideanSpace.single (none, (0 : Fin (n + 1))) (1 : ℂ)) q =
        if q = (none, 0) then 1 else 0 := fun n q => by
    simp [EuclideanSpace.single, PiLp.single_apply]
  change (if hp : j.1 < a + 1 then
      (EuclideanSpace.single (none, (0 : Fin (a + 1))) (1 : ℂ)) (k, ⟨j.1, hp⟩) else 0) =
    (EuclideanSpace.single (none, (0 : Fin (d + 1))) (1 : ℂ)) (k, j)
  rw [hsingle]
  by_cases hj : j.1 < a + 1
  · simp only [hj, ↓reduceDIte, hsingle]
    by_cases hk : k = none
    · subst hk
      have hiff : ((none : Option ι), (⟨j.1, hj⟩ : Fin (a + 1))) = (none, 0) ↔
          ((none : Option ι), j) = (none, 0) := by
        constructor <;> intro h0 <;>
          simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_zero] at h0 ⊢ <;> exact h0
      simp [hiff]
    · simp [hk]
  · have hne : j ≠ 0 := fun h0 => hj (by simp [h0])
    simp [hj, hne]

lemma gramMat_pad {d' : ℕ} (alg : QueryAlgorithm inp T d) (hd : d ≤ d') :
    (alg.pad hd).gramMat = alg.gramMat := by
  ext x y
  simp only [gramMat, gramMatAt, stateAt, Matrix.of_apply]
  change inner ℂ (applyMat ((alg.pad hd).totalUnitary x) (initVec ι d'))
      (applyMat ((alg.pad hd).totalUnitary y) (initVec ι d')) =
    inner ℂ (applyMat (alg.totalUnitary x) (initVec ι d))
      (applyMat (alg.totalUnitary y) (initVec ι d))
  rw [← embedVec_initVec hd, applyMat_pad_embedVec, applyMat_pad_embedVec, inner_embedVec]

end QueryAlgorithm

end QueryAlgorithms

/-! ### State-conversion complexity and distributional query complexity -/

section ComplexityDefs

variable {Dom ι Ω : Type*}

/-- Predicate stating that there exists a `T`-query algorithm converting Gram matrix `Φ` to `Ψ`
(i.e., mapping a realization `{|φ_x⟩}` of `Φ` to a realization `{|ψ_x⟩}` of `Ψ`). -/
@[expose] def CanConvert [Fintype ι] [DecidableEq ι] (inp : Dom → ι → Bool)
    (Φ Ψ : Matrix Dom Dom ℂ) (T : ℕ) : Prop :=
  ∃ (d : ℕ) (alg : QueryAlgorithm inp T d)
    (φ : Dom → EuclideanSpace ℂ (Option ι × Fin (d + 1))),
    (∀ x y : Dom, inner ℂ (φ x) (φ y) = Φ x y) ∧
    (∀ x y : Dom, inner ℂ (applyMat (alg.totalUnitary x) (φ x))
      (applyMat (alg.totalUnitary y) (φ y)) = Ψ x y)

/-- State-conversion query complexity `Q(Φ → Ψ)`. -/
@[expose] noncomputable def stateConvQueryComplexity [Fintype ι] [DecidableEq ι]
    (inp : Dom → ι → Bool) (Φ Ψ : Matrix Dom Dom ℂ) : ℕ :=
  sInf {T : ℕ | CanConvert inp Φ Ψ T}

/-- State-generation query complexity `Q(Ψ) := Q(J → Ψ)`. -/
@[expose] noncomputable def gramQueryComplexity [Fintype ι] [DecidableEq ι]
    (inp : Dom → ι → Bool) (Ψ : Matrix Dom Dom ℂ) : ℕ :=
  stateConvQueryComplexity inp (allOnes Dom) Ψ

/-- `CanConvert inp J Ψ T` holds iff there is a `T`-query algorithm generating Gram matrix `Ψ`. -/
theorem canConvert_allOnes_iff [Fintype ι] [DecidableEq ι]
    (inp : Dom → ι → Bool) (Ψ : Matrix Dom Dom ℂ) (T : ℕ) :
    CanConvert inp (allOnes Dom) Ψ T ↔
      ∃ (d : ℕ) (alg : QueryAlgorithm inp T d), alg.gramMat = Ψ := by
  constructor
  · rintro ⟨d, alg, φ, hφ, hψ⟩
    by_cases hne : Nonempty Dom
    · obtain ⟨x₀⟩ := hne
      have hφ_const : ∀ x : Dom, φ x = φ x₀ := fun x => by
        have hsq : ‖φ x - φ x₀‖ ^ 2 = 0 := by
          have h2 : inner ℂ (φ x - φ x₀) (φ x - φ x₀) = 0 := by
            simp only [inner_sub_left, inner_sub_right, hφ, allOnes_apply]
            ring
          rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h2, map_zero]
        exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (φ x - φ x₀)]))
      have hnorm : ‖φ x₀‖ = 1 := by
        have h2 : ‖φ x₀‖ ^ 2 = 1 := by
          rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
          have h0 : inner ℂ (φ x₀) (φ x₀) = 1 := by simpa [allOnes_apply] using hφ x₀ x₀
          rw [h0]; simp
        nlinarith [norm_nonneg (φ x₀)]
      obtain ⟨V, hV, hVmap⟩ := exists_unitary_mapping_unit_vec
        (QueryAlgorithm.norm_initVec (ι := ι) d) hnorm
      refine ⟨d, alg.compInit V hV, ?_⟩
      ext x y
      simp only [QueryAlgorithm.gramMat, QueryAlgorithm.gramMatAt, QueryAlgorithm.stateAt,
        Matrix.of_apply]
      change inner ℂ (applyMat ((alg.compInit V hV).totalUnitary x)
          (QueryAlgorithm.initVec ι d))
        (applyMat ((alg.compInit V hV).totalUnitary y)
          (QueryAlgorithm.initVec ι d)) = Ψ x y
      rw [alg.totalUnitary_compInit V hV x, alg.totalUnitary_compInit V hV y,
        applyMat_mul, applyMat_mul, hVmap]
      have hx : applyMat (alg.totalUnitary x) (φ x₀) = applyMat (alg.totalUnitary x) (φ x) := by
        rw [hφ_const x]
      have hy : applyMat (alg.totalUnitary y) (φ x₀) = applyMat (alg.totalUnitary y) (φ y) := by
        rw [hφ_const y]
      rw [hx, hy, hψ x y]
    · have : IsEmpty Dom := not_nonempty_iff.mp hne
      exact ⟨d, alg, Subsingleton.elim _ _⟩
  · rintro ⟨d, alg, hgram⟩
    refine ⟨d, alg, fun _ => QueryAlgorithm.initVec ι d, fun _ _ => ?_, fun x y => ?_⟩
    · simp [allOnes_apply, inner_self_eq_norm_sq_to_K, QueryAlgorithm.norm_initVec]
    · have hxy := congrFun (congrFun hgram x) y
      simpa [QueryAlgorithm.gramMat, QueryAlgorithm.gramMatAt, QueryAlgorithm.finalState,
        QueryAlgorithm.stateAt, QueryAlgorithm.totalUnitary] using hxy

/-- A projective measurement `{Π_s : s ∈ Ω}` on Hilbert space `ℂ^α`. -/
structure ProjMeas (α Ω : Type*) [Fintype α] [Fintype Ω] [DecidableEq α] where
  /-- Measurement projectors `Π_s`. -/
  proj : Ω → Matrix α α ℂ
  /-- Each `Π_s` is Hermitian. -/
  isHermitian : ∀ s : Ω, (proj s).IsHermitian
  /-- Each `Π_s` is idempotent (`Π_s^2 = Π_s`). -/
  idempotent : ∀ s : Ω, proj s * proj s = proj s
  /-- Projectors for distinct outcomes are orthogonal (`Π_s Π_t = 0`). -/
  ortho : ∀ s t : Ω, s ≠ t → proj s * proj t = 0
  /-- Projectors sum to the identity (`∑_s Π_s = 1`). -/
  sum_eq_one : ∑ s : Ω, proj s = 1

lemma ProjMeas.posSemidef {α Ω : Type*} [Fintype α] [Fintype Ω] [DecidableEq α]
    (M : ProjMeas α Ω) (s : Ω) : (M.proj s).PosSemidef := by
  have heq : M.proj s = (M.proj s)ᴴ * M.proj s := by
    rw [(M.isHermitian s).eq, M.idempotent s]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self (M.proj s)

/-- Success probability of `(alg, M)` on search problem `f : Dom → Set Ω` under distribution `μ`. -/
@[expose] noncomputable def successProb [Fintype Dom] [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {inp : Dom → ι → Bool} {T d : ℕ} (alg : QueryAlgorithm inp T d)
    (M : ProjMeas (Option ι × Fin (d + 1)) Ω) (f : Dom → Set Ω) (μ : Dom → ℝ) : ℝ :=
  ∑ x : Dom, μ x * ∑ s : Ω,
    @ite ℝ (s ∈ f x) (Classical.propDecidable _)
      (star (alg.finalState x : _ → ℂ) ⬝ᵥ (M.proj s *ᵥ (alg.finalState x : _ → ℂ))).re 0

lemma successProb_def [Fintype Dom] [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {inp : Dom → ι → Bool} {T d : ℕ} (alg : QueryAlgorithm inp T d)
    (M : ProjMeas (Option ι × Fin (d + 1)) Ω) (f : Dom → Set Ω)
    [∀ x, DecidablePred (· ∈ f x)] (μ : Dom → ℝ) :
    successProb alg M f μ = ∑ x : Dom, μ x * ∑ s : Ω, if s ∈ f x then
      (star (alg.finalState x : _ → ℂ) ⬝ᵥ (M.proj s *ᵥ (alg.finalState x : _ → ℂ))).re else 0 := by
  unfold successProb
  refine Finset.sum_congr rfl fun x _ => congrArg (μ x * ·) <|
    Finset.sum_congr rfl fun s _ => by split_ifs <;> rfl

/-- Predicate asserting that some `T`-query algorithm computes `f` under `μ` with error `≤ ε`. -/
@[expose] def ComputesWithError [Fintype Dom] [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (inp : Dom → ι → Bool) (f : Dom → Set Ω) (μ : Dom → ℝ) (ε : ℝ) (T : ℕ) : Prop :=
  ∃ (d : ℕ) (alg : QueryAlgorithm inp T d) (M : ProjMeas (Option ι × Fin (d + 1)) Ω),
    1 - ε ≤ successProb alg M f μ

/-- Definition 3.1 (`def:distributional-query-complexity`): distributional quantum query
complexity `Q_ε^μ(f)`. -/
@[expose]
noncomputable def distQueryComplexity [Fintype Dom] [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (inp : Dom → ι → Bool) (f : Dom → Set Ω) (μ : Dom → ℝ) (ε : ℝ) : ℕ :=
  sInf {T : ℕ | ComputesWithError inp f μ ε T}

lemma distQueryComplexity_def [Fintype Dom] [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (inp : Dom → ι → Bool) (f : Dom → Set Ω) (μ : Dom → ℝ) (ε : ℝ) :
    distQueryComplexity inp f μ ε = sInf {T : ℕ | ComputesWithError inp f μ ε T} := rfl

end ComplexityDefs

/-! ### One-query decomposition (`lem:one-query-decomposition`) -/

section OneQueryDecomposition

variable {Dom ι : Type*} [Finite Dom] [Fintype ι] [DecidableEq ι]

/-- Lemma 4.6 (`lem:one-query-decomposition`): for any `T`-query algorithm `alg` and step `t < T`,
there exists a PSD decomposition `Ψ^t = ∑_{k : Option ι} Z_k` such that
`Ψ^t - Ψ^{t+1} = 2 • ∑_{i : ι} Δ_i ⊙ Z_{some i}`. -/
theorem one_query_decomposition {inp : Dom → ι → Bool} {T d : ℕ}
    (alg : QueryAlgorithm inp T d) (t : ℕ) (ht : t < T) :
    ∃ Z : Option ι → Matrix Dom Dom ℂ,
      (∀ k : Option ι, (Z k).PosSemidef) ∧
      ∑ k : Option ι, Z k = alg.gramMatAt t (Nat.le_of_lt ht) ∧
      alg.gramMatAt t (Nat.le_of_lt ht) - alg.gramMatAt (t + 1) ht =
        (2 : ℂ) • ∑ i : ι, disagreeMat inp i ⊙ Z (some i) := by
  classical
  let : Fintype Dom := Fintype.ofFinite Dom
  let ψ : Dom → EuclideanSpace ℂ (Option ι × Fin (d + 1)) :=
    fun x => alg.stateAt x t (Nat.le_of_lt ht)
  let Z : Option ι → Matrix Dom Dom ℂ := fun k =>
    Matrix.of fun x y => ∑ j : Fin (d + 1), star (ψ x (k, j)) * ψ y (k, j)
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro k
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext x y; simp [conjTranspose_apply, Z, star_sum, mul_comm], fun z => ?_⟩
    have hsum : star z ⬝ᵥ (Z k *ᵥ z) =
        ∑ j : Fin (d + 1),
          star (∑ x : Dom, z x * ψ x (k, j)) * (∑ y : Dom, z y * ψ y (k, j)) := by
      simp only [dotProduct, Matrix.mulVec, Z, Matrix.of_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
      have h1 : ∀ x : Dom,
          (∑ y : Dom, ∑ j : Fin (d + 1),
            star (z x) * (star (ψ x (k, j)) * ψ y (k, j) * z y)) =
          ∑ j : Fin (d + 1), ∑ y : Dom,
            star (z x) * star (ψ x (k, j)) * (z y * ψ y (k, j)) := fun x => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => by ring
      calc ∑ x : Dom, ∑ y : Dom, ∑ j : Fin (d + 1),
              star (z x) * (star (ψ x (k, j)) * ψ y (k, j) * z y)
          = ∑ x : Dom, ∑ j : Fin (d + 1), ∑ y : Dom,
              star (z x) * star (ψ x (k, j)) * (z y * ψ y (k, j)) :=
            Finset.sum_congr rfl fun x _ => h1 x
        _ = ∑ j : Fin (d + 1), ∑ x : Dom, ∑ y : Dom,
              star (z x) * star (ψ x (k, j)) * (z y * ψ y (k, j)) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
    rw [hsum]
    exact Finset.sum_nonneg fun j _ => star_mul_self_nonneg _
  · ext x y
    simp only [Matrix.sum_apply, Z, QueryAlgorithm.gramMatAt, Matrix.of_apply,
      inner_eq_star_dotProduct_left, dotProduct, Pi.star_apply, Fintype.sum_prod_type]
    rfl
  · ext x y
    have hco : ∀ (z : Dom) (p : Option ι × Fin (d + 1)),
        (applyMat (coherentOracleOn inp z) (ψ z) : _ → ℂ) p =
          oraclePhase inp z p.1 * (ψ z : _ → ℂ) p := fun z p => by
      simp [applyMat, coherentOracleOn, Matrix.mulVec_diagonal]
    have hnext : alg.gramMatAt (t + 1) ht x y =
        ∑ k : Option ι, (star (oraclePhase inp x k) * oraclePhase inp y k) * Z k x y := by
      simp only [QueryAlgorithm.gramMatAt, QueryAlgorithm.stateAt, QueryAlgorithm.execUpTo,
        QueryAlgorithm.execOn, Matrix.of_apply, applyMat_mul]
      rw [inner_applyMat_unitary (alg.unitary_mem ⟨t + 1, Nat.lt_succ_of_le ht⟩)]
      rw [inner_eq_star_dotProduct_left]
      change ∑ p : Option ι × Fin (d + 1),
          star ((applyMat (coherentOracleOn inp x) (ψ x) : _ → ℂ) p) *
            ((applyMat (coherentOracleOn inp y) (ψ y) : _ → ℂ) p) = _
      simp only [Fintype.sum_prod_type, Z, Matrix.of_apply, Finset.mul_sum, hco, star_mul']
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    have hcur : alg.gramMatAt t (Nat.le_of_lt ht) x y = ∑ k : Option ι, Z k x y := by
      simp only [QueryAlgorithm.gramMatAt, Matrix.of_apply, inner_eq_star_dotProduct_left,
        dotProduct, Pi.star_apply, Fintype.sum_prod_type, Z]
      rfl
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.hadamard_apply,
      smul_eq_mul, hcur, hnext, Fintype.sum_option, star_oraclePhase_mul, one_mul, Finset.mul_sum]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [disagreeMat, Matrix.of_apply]
    by_cases hxy : inp x i = inp y i <;> simp [hxy]; ring

end OneQueryDecomposition

end Papers.arxiv_2610_06835
