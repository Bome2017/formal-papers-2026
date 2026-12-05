module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joscha Henheik, Marius Lemm, Tom Wessel,
   "Response theory at low temperature for weakly interacting quantum spin systems",
   arXiv:2610.25249 (v1), https://arxiv.org/abs/2610.25249. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2610_25249.WeaklyInteracting
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
/-!
# Single-Time-Slice Duhamel and Möbius Cluster-Expansion Bounds

Single-time-slice spectral, Möbius, and Duhamel/Dyson cluster-expansion bounds for
`WeaklyInteractingSystem` (`arXiv:2610.25249v1`) under standard Lean axioms:

- **Relative form-bound operator-norm estimate**: `WeaklyInteractingSystem.norm_j_le_mul`.
- **On-site eigenbasis & ground/excited splitting**: `onSiteBasisUnitary`, `onSiteGroundProj`,
  `onSiteExcitedExp`, `exp_neg_smul_onSite_eq`, `norm_onSiteExcitedExp_le`,
  `norm_onSiteGroundProj_le`, `onSiteGroundProj_mul_self`, `productUnitary`, and
  `onSiteGroundProj_conj_diag`.
- **Single-slice Möbius operators & Duhamel bound**: `bulkSites`, `bulkSupp`, `partialHam`,
  `sliceDelta`, `sliceTerm`, `sliceDelta_empty`, `sliceDelta_union_of_disjoint`,
  `exp_neg_smul_localHam_eq_slice_sum`, and `norm_sliceDelta_le`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2610_25249
open Complex Finset Matrix NormedSpace SimpleGraph TauCeti.QuantumSpin
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
/-! ### 1. Operator-Norm Helpers and Relative Form-Bound Estimate -/
section OperatorNormAndFormBound

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
private lemma norm_sq_eq_star_dotProduct (w : EuclideanSpace ℂ α) :
    ((‖w‖ ^ 2 : ℝ) : ℂ) = star w.ofLp ⬝ᵥ w.ofLp := by
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
private lemma norm_toEuclideanCLM_unitary (U : unitaryGroup α ℂ) (v : EuclideanSpace ℂ α) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix α α ℂ) v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective ?_)
  rw [norm_sq_eq_star_dotProduct, norm_sq_eq_star_dotProduct]
  have hU'U : (U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ) = 1 := Unitary.coe_star_mul_self U
  change star ((U : Matrix α α ℂ) *ᵥ v.ofLp) ⬝ᵥ ((U : Matrix α α ℂ) *ᵥ v.ofLp) =
    star v.ofLp ⬝ᵥ v.ofLp
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU'U, Matrix.vecMul_one]
private lemma norm_unitary_mul_diagonal_mul_conjTranspose_le
    (U : unitaryGroup α ℂ) (d : α → ℂ) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i, ‖d i‖ ≤ M) :
    ‖(U : Matrix α α ℂ) * Matrix.diagonal d * (U : Matrix α α ℂ)ᴴ‖ ≤ M := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, ContinuousLinearMap.opNorm_le_iff hM]
  intro v
  let w : EuclideanSpace ℂ α := Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix α α ℂ)ᴴ v
  let z : EuclideanSpace ℂ α := Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal d) w
  have hw : ‖w‖ = ‖v‖ := norm_toEuclideanCLM_unitary (star U) v
  rw [show Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((U : Matrix α α ℂ) * Matrix.diagonal d * (U : Matrix α α ℂ)ᴴ) v =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix α α ℂ) z by
    ext i; simp only [z, w, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, Matrix.mul_assoc],
    norm_toEuclideanCLM_unitary U z]
  have hz_sq : ‖z‖ ^ 2 ≤ (M * ‖w‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change ‖(Matrix.diagonal d *ᵥ w.ofLp) i‖ ^ 2 ≤ M ^ 2 * ‖w.ofLp i‖ ^ 2
    rw [Matrix.mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hM).mpr (hd i)) (sq_nonneg _)
  exact ((sq_le_sq₀ (norm_nonneg z) (mul_nonneg hM (norm_nonneg w))).mp hz_sq).trans_eq (by rw [hw])
private lemma norm_le_of_isHermitian_quad {A : Matrix α α ℂ} (hA : A.IsHermitian)
    {M : ℝ} (hM : 0 ≤ M)
    (hquad : ∀ ψ : α → ℂ, ‖star ψ ⬝ᵥ (A *ᵥ ψ)‖ ≤ M * ∑ i : α, ‖ψ i‖ ^ 2) : ‖A‖ ≤ M := by
  have heig : ∀ i : α, ‖((hA.eigenvalues i : ℝ) : ℂ)‖ ≤ M := fun i => by
    let v : EuclideanSpace ℂ α := hA.eigenvectorBasis i
    have hv_sum : ∑ k : α, ‖v.ofLp k‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hA.eigenvectorBasis.orthonormal.1 i, one_pow]
    have hmul : A *ᵥ v.ofLp = ((hA.eigenvalues i : ℝ) : ℂ) • v.ofLp := by
      simpa [Complex.real_smul] using hA.mulVec_eigenvectorBasis i
    have hdot : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
      rw [← norm_sq_eq_star_dotProduct v, hA.eigenvectorBasis.orthonormal.1 i]; simp
    have hq := hquad v.ofLp
    rwa [hmul, dotProduct_smul, hdot, smul_eq_mul, mul_one, hv_sum, mul_one] at hq
  rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  exact norm_unitary_mul_diagonal_mul_conjTranspose_le hA.eigenvectorUnitary
    (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) hM heig
private lemma norm_dotProduct_mulVec_le (M : Matrix α α ℂ) (ψ : α → ℂ) :
    ‖star ψ ⬝ᵥ (M *ᵥ ψ)‖ ≤ ‖M‖ * ∑ i : α, ‖ψ i‖ ^ 2 := by
  let v : EuclideanSpace ℂ α := WithLp.toLp 2 ψ
  rw [show star ψ ⬝ᵥ (M *ᵥ ψ) = inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) M v) by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl]
  have h1 := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) M) v
  rw [Matrix.l2_opNorm_toEuclideanCLM] at h1
  calc ‖inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) M v)‖
      ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖M‖ * ‖v‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg v)
    _ = ‖M‖ * ∑ i : α, ‖ψ i‖ ^ 2 := by rw [← EuclideanSpace.norm_sq_eq]; ring
private def liftVecToUniv {D q : ℕ} (hq : 2 ≤ q) {Λ : Finset (Fin D → ℤ)}
    (Λ' : Finset Λ) (ψ : (↥Λ' → Fin q) → ℂ) : (↥(Finset.univ : Finset Λ) → Fin q) → ℂ := fun σ =>
  if ∀ i : ↥(Finset.univ : Finset Λ), i.1 ∉ Λ' → σ i = ⟨0, by omega⟩ then
    ψ (fun y : Λ' => σ ⟨y.1, Finset.mem_univ y.1⟩) else 0
private lemma liftVecToUniv_symm_eq {D q : ℕ} (hq : 2 ≤ q) {Λ : Finset (Fin D → ℤ)}
    (Λ' : Finset Λ) (ψ : (↥Λ' → Fin q) → ℂ) (σ' : Λ' → Fin q)
    (ζ : {i : ↥(Finset.univ : Finset Λ) // i.1 ∉ Λ'} → Fin q) :
    liftVecToUniv hq Λ' ψ ((configurationEquiv (S := Fin q) (Finset.subset_univ Λ')).symm
        (σ', ζ)) = if ζ = (fun _ => ⟨0, by omega⟩) then ψ σ' else 0 := by
  let hΛ' : Λ' ⊆ (Finset.univ : Finset Λ) := Finset.subset_univ Λ'
  let ζ₀ : {i : ↥(Finset.univ : Finset Λ) // i.1 ∉ Λ'} → Fin q := fun _ => ⟨0, by omega⟩
  dsimp only [liftVecToUniv]
  have hiff : (∀ i : ↥(Finset.univ : Finset Λ), i.1 ∉ Λ' →
      (configurationEquiv hΛ').symm (σ', ζ) i = ⟨0, by omega⟩) ↔ ζ = ζ₀ :=
    ⟨fun H => funext fun k => by
       have hk := H k.1 k.2; rwa [configurationEquiv_symm_apply_of_notMem hΛ' (σ', ζ) k.2] at hk,
     fun hζ i hi => by rw [configurationEquiv_symm_apply_of_notMem hΛ' (σ', ζ) hi, hζ]⟩
  by_cases hζ : ζ = ζ₀
  · rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.mpr hζ) h),
      ite_eq_left_iff.mpr (fun h => absurd hζ h)]
    congr 1; funext y
    exact configurationEquiv_symm_apply_of_mem hΛ' (σ', ζ) (i := ⟨y.1, Finset.mem_univ y.1⟩) y.2
  · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hζ),
      ite_eq_right_iff.mpr (fun h => absurd h hζ)]
private lemma sum_norm_sq_liftVecToUniv {D q : ℕ} (hq : 2 ≤ q) {Λ : Finset (Fin D → ℤ)}
    (Λ' : Finset Λ) (ψ : (↥Λ' → Fin q) → ℂ) :
    (∑ σ : ↥(Finset.univ : Finset Λ) → Fin q, ‖liftVecToUniv hq Λ' ψ σ‖ ^ 2) =
      ∑ σ' : Λ' → Fin q, ‖ψ σ'‖ ^ 2 := by
  rw [← Equiv.sum_comp (configurationEquiv (S := Fin q) (Finset.subset_univ Λ')).symm,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ' _ => ?_
  rw [Finset.sum_eq_single (fun _ => ⟨0, by omega⟩)]
  · rw [liftVecToUniv_symm_eq]; simp
  · intro _ _ hne; rw [liftVecToUniv_symm_eq, ite_eq_right_iff.mpr (fun h => absurd h hne)]; simp
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
private lemma dotProduct_mulVec_localEmbed_liftVec {D q : ℕ} (hq : 2 ≤ q)
    {Λ : Finset (Fin D → ℤ)} {B Λ' : Finset Λ} (hBΛ' : B ⊆ Λ')
    (M : LocalAlg (Fin q) B) (ψ : (↥Λ' → Fin q) → ℂ) :
    star (liftVecToUniv hq Λ' ψ) ⬝ᵥ
        ((localEmbed (Finset.subset_univ B) M) *ᵥ (liftVecToUniv hq Λ' ψ)) =
      star ψ ⬝ᵥ ((localEmbed hBΛ' M) *ᵥ ψ) := by
  let hΛ' : Λ' ⊆ (Finset.univ : Finset Λ) := Finset.subset_univ Λ'
  let e := configurationEquiv (S := Fin q) hΛ'
  let ζ₀ : {i : ↥(Finset.univ : Finset Λ) // i.1 ∉ Λ'} → Fin q := fun _ => ⟨0, by omega⟩
  have hlift : ∀ σ' ζ, liftVecToUniv hq Λ' ψ (e.symm (σ', ζ)) = if ζ = ζ₀ then ψ σ' else 0 :=
    liftVecToUniv_symm_eq hq Λ' ψ
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ' _ => ?_
  simp_rw [hlift]; rw [Finset.sum_eq_single ζ₀]
  · simp only [↓reduceIte]; congr 1
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ' _ => ?_
    simp_rw [hlift]; rw [Finset.sum_eq_single ζ₀]
    · simp only [↓reduceIte]; congr 1; rw [localEmbed_apply, localEmbed_apply]
      have hagree : (∀ i : ↥(Finset.univ : Finset Λ),
          i.1 ∉ B → e.symm (σ', ζ₀) i = e.symm (τ', ζ₀) i) ↔ ∀ y : Λ', y.1 ∉ B → σ' y = τ' y :=
        ⟨fun H y hy => by
           have hy' := H ⟨y.1, Finset.mem_univ y.1⟩ hy
           rwa [configurationEquiv_symm_apply_of_mem hΛ' (σ', ζ₀) (i := ⟨y.1, Finset.mem_univ _⟩)
               y.2, configurationEquiv_symm_apply_of_mem hΛ' (τ', ζ₀)
               (i := ⟨y.1, Finset.mem_univ _⟩) y.2] at hy',
         fun H i hi => by
           by_cases hiΛ' : i.1 ∈ Λ'
           · rw [configurationEquiv_symm_apply_of_mem hΛ' (σ', ζ₀) (i := i) hiΛ',
               configurationEquiv_symm_apply_of_mem hΛ' (τ', ζ₀) (i := i) hiΛ']
             exact H ⟨i.1, hiΛ'⟩ hi
           · rw [configurationEquiv_symm_apply_of_notMem hΛ' (σ', ζ₀) hiΛ',
               configurationEquiv_symm_apply_of_notMem hΛ' (τ', ζ₀) hiΛ']⟩
      have hrest : ∀ ρ' : Λ' → Fin q,
          Finset.restrict₂ (π := fun _ => Fin q) (Finset.subset_univ B) (e.symm (ρ', ζ₀)) =
            Finset.restrict₂ (π := fun _ => Fin q) hBΛ' ρ' := fun ρ' => funext fun b =>
        configurationEquiv_symm_apply_of_mem hΛ' (ρ', ζ₀) (i := ⟨b.1, Finset.mem_univ _⟩) (hBΛ' b.2)
      by_cases hc : ∀ y : Λ', y.1 ∉ B → σ' y = τ' y
      · rw [ite_eq_left_iff.mpr (fun h => absurd (hagree.mpr hc) h),
          ite_eq_left_iff.mpr (fun h => absurd hc h), hrest σ', hrest τ']
      · rw [ite_eq_right_iff.mpr (fun h => absurd (hagree.mp h) hc),
          ite_eq_right_iff.mpr (fun h => absurd h hc)]
    · intro _ _ hne; rw [ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · intro _ _ hne; rw [ite_eq_right_iff.mpr (fun h => absurd h hne), star_zero, zero_mul]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

private lemma onSiteSingletonOp_singleton_apply {D q : ℕ} {Λ : Finset (Fin D → ℤ)}
    (h : (Fin D → ℤ) → Matrix (Fin q) (Fin q) ℂ) (x : Λ) (σ τ : ({x} : Finset Λ) → Fin q) :
    onSiteSingletonOp h {x} (Finset.card_singleton x) σ τ =
      h x.1 (σ ⟨x, Finset.mem_singleton_self x⟩) (τ ⟨x, Finset.mem_singleton_self x⟩) := by
  rw [onSiteSingletonOp_def]
  dsimp only [Matrix.submatrix_apply]
  rw [show ((Fintype.equivFinOfCardEq (by simp : Fintype.card ({x} : Finset Λ) = 1)).symm 0) =
      ⟨x, Finset.mem_singleton_self x⟩ from Subtype.ext (Finset.mem_singleton.mp
        ((Fintype.equivFinOfCardEq (by simp : Fintype.card ({x} : Finset Λ) = 1)).symm 0).2)]

private lemma norm_onSiteSingletonOp_le_norm {D q : ℕ} {Λ : Finset (Fin D → ℤ)}
    (h : (Fin D → ℤ) → Matrix (Fin q) (Fin q) ℂ) (x : Λ) :
    ‖onSiteSingletonOp h {x} (Finset.card_singleton x)‖ ≤ ‖h x.1‖ := by
  let e : (({x} : Finset Λ) → Fin q) ≃ Fin q :=
    { toFun := fun σ => σ ⟨x, Finset.mem_singleton_self x⟩, invFun := fun c _ => c,
      left_inv := fun σ => by ext ⟨y, hy⟩; rw [Finset.mem_singleton] at hy; subst hy; rfl,
      right_inv := fun _ => rfl }
  rw [show onSiteSingletonOp h {x} (Finset.card_singleton x) = (h x.1).submatrix e e by
      ext σ τ; exact onSiteSingletonOp_singleton_apply h x σ τ,
    ← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM,
    ContinuousLinearMap.opNorm_le_iff (norm_nonneg _)]
  intro v; let w : EuclideanSpace ℂ (Fin q) := WithLp.toLp 2 fun c => v.ofLp (e.symm c)
  have hw : ‖w‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp e.symm fun σ => ‖v.ofLp σ‖ ^ 2)
  have hmul : ∀ σ, (((h x.1).submatrix e e) *ᵥ v.ofLp) σ = (h x.1 *ᵥ w.ofLp) (e σ) := fun σ => by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, w]
    simpa only [Equiv.symm_apply_apply] using
      Equiv.sum_comp e fun c => h x.1 (e σ) c * v.ofLp (e.symm c)
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((h x.1).submatrix e e) v‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (h x.1) w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact (le_of_eq (Finset.sum_congr rfl fun σ _ => by
      change ‖(((h x.1).submatrix e e) *ᵥ v.ofLp) σ‖ ^ 2 = ‖(h x.1 *ᵥ w.ofLp) (e σ)‖ ^ 2
      rw [hmul])).trans (Equiv.sum_comp e fun c =>
      ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (h x.1) w).ofLp c‖ ^ 2).le
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans
    ((ContinuousLinearMap.le_opNorm _ w).trans_eq (by rw [hw]))

/-- Consequence of the relative form bound (`form_bound`): for every bulk site `x ∈ Λ`,
`‖sys.j x‖ ≤ a * Cint`. -/
theorem WeaklyInteractingSystem.norm_j_le_mul {D q R : ℕ} {Cint a : ℝ}
    {Λ : Finset (Fin D → ℤ)} (sys : WeaklyInteractingSystem D q R Cint a Λ)
    (hq : 2 ≤ q) (ha : 0 ≤ a) (x : Λ) (hx : IsLatticeBulkSite Λ R x) :
    ‖sys.j x‖ ≤ a * Cint := by
  have : Nonempty Λ := ⟨x⟩
  have hCint : 0 ≤ Cint := (norm_nonneg (sys.h x.1)).trans (sys.h_norm_le x.1)
  have hκ_pos : (0 : ℝ) < (kappaR Λ R : ℝ) := Nat.cast_pos.mpr (one_le_kappaR R)
  refine norm_le_of_isHermitian_quad (sys.j_herm x) (mul_nonneg ha hCint) fun ψ => ?_
  let B := graphBall (latticeInducedGraph Λ) (R : ℝ) x; let Ψ := liftVecToUniv hq B ψ
  rw [show star ψ ⬝ᵥ (sys.j x *ᵥ ψ) =
      star Ψ ⬝ᵥ ((localEmbed (Finset.subset_univ B) (sys.j x)) *ᵥ Ψ) by
    have h1 := dotProduct_mulVec_localEmbed_liftVec hq (subset_refl B) (sys.j x) ψ
    rw [show localEmbed (subset_refl B) (sys.j x) = sys.j x by
      rw [localEmbed_def, inclusion_self]; rfl] at h1; exact h1.symm]
  refine (sys.form_bound x hx Ψ).trans ?_
  have hsum_bound : ‖star Ψ ⬝ᵥ ((∑ z ∈ B.attach,
        localEmbed (Finset.singleton_subset_iff.mpr (Finset.mem_univ z.1))
          (onSiteSingletonOp sys.h {z.1} (Finset.card_singleton z.1))) *ᵥ Ψ)‖ ≤
      (kappaR Λ R : ℝ) * Cint * ∑ σ : B → Fin q, ‖ψ σ‖ ^ 2 := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    calc _ ≤ ∑ z ∈ B.attach, ‖star Ψ ⬝ᵥ
            ((localEmbed (Finset.singleton_subset_iff.mpr (Finset.mem_univ z.1))
              (onSiteSingletonOp sys.h {z.1} (Finset.card_singleton z.1))) *ᵥ Ψ)‖ := norm_sum_le _ _
      _ ≤ ∑ _z ∈ B.attach, Cint * ∑ σ : B → Fin q, ‖ψ σ‖ ^ 2 :=
          Finset.sum_le_sum fun z _ => (norm_dotProduct_mulVec_le _ Ψ).trans (by
            rw [sum_norm_sq_liftVecToUniv]
            exact mul_le_mul_of_nonneg_right ((norm_localEmbed_le _ _).trans
              ((norm_onSiteSingletonOp_le_norm sys.h z.1).trans (sys.h_norm_le z.1.1)))
              (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = (B.card : ℝ) * Cint * ∑ σ : B → Fin q, ‖ψ σ‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]; ring
      _ ≤ (kappaR Λ R : ℝ) * Cint * ∑ σ : B → Fin q, ‖ψ σ‖ ^ 2 := by
          have hB_le : (B.card : ℝ) ≤ (kappaR Λ R : ℝ) := Nat.cast_le.mpr (Finset.le_sup
            (f := fun y : Λ => (graphBall (latticeInducedGraph Λ) (R : ℝ) y).card)
            (Finset.mem_univ x))
          gcongr
  calc (a / (kappaR Λ R : ℝ)) * _
      ≤ (a / (kappaR Λ R : ℝ)) * ((kappaR Λ R : ℝ) * Cint * ∑ σ : B → Fin q, ‖ψ σ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_bound (div_nonneg ha hκ_pos.le)
    _ = a * Cint * ∑ σ : B → Fin q, ‖ψ σ‖ ^ 2 := by field_simp [hκ_pos.ne']

end OperatorNormAndFormBound

/-! ### 2. On-Site Eigenbasis, Ground/Excited Decomposition, and Product Basis -/

section OnSiteEigenbasis

variable {D q R : ℕ} {Cint a : ℝ} {Λ : Finset (Fin D → ℤ)}

/-- Swap placing the lowest eigenvalue index `q - 1` of `eigenvalues₀` at `0 : Fin q`. -/
def onSiteGroundSwap (hq : 0 < q) : Equiv.Perm (Fin q) :=
  Equiv.swap ⟨0, hq⟩
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))) ⟨q - 1, by simp; omega⟩)

/-- Unitary matrix conjugating `sys.h x` to a diagonal real matrix with unique zero ground-state
energy at index `0 : Fin q` and excited energies `≥ 1` at indices `i ≠ 0`. -/
def onSiteBasisUnitary (sys : WeaklyInteractingSystem D q R Cint a Λ) (x : Fin D → ℤ) :
    Matrix (Fin q) (Fin q) ℂ :=
  if hq : 0 < q then Matrix.of fun i j =>
    ((sys.h_posSemidef x).isHermitian.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ)
      i (onSiteGroundSwap hq j)
  else 1

/-- Real eigenvalues of `sys.h x` ordered so index `0` has ground-state energy `0` and all
`i ≠ 0` have energy `≥ 1` (for `2 ≤ q`). -/
def onSiteEigenval (sys : WeaklyInteractingSystem D q R Cint a Λ) (x : Fin D → ℤ) : Fin q → ℝ :=
  if hq : 0 < q then fun j => (sys.h_posSemidef x).isHermitian.eigenvalues (onSiteGroundSwap hq j)
  else fun _ => 0

theorem onSiteBasisUnitary_mem_unitaryGroup (sys : WeaklyInteractingSystem D q R Cint a Λ)
    (x : Fin D → ℤ) : onSiteBasisUnitary sys x ∈ Matrix.unitaryGroup (Fin q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; dsimp only [onSiteBasisUnitary]
  by_cases hq : 0 < q
  · simp only [hq, ↓reduceDIte]
    let U := (sys.h_posSemidef x).isHermitian.eigenvectorUnitary
    have hUU : (U : Matrix (Fin q) (Fin q) ℂ) * (U : Matrix (Fin q) (Fin q) ℂ)ᴴ = 1 :=
      Unitary.coe_mul_star_self U
    ext i k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Equiv.sum_comp (onSiteGroundSwap hq) fun c =>
      (U : Matrix (Fin q) (Fin q) ℂ) i c * star ((U : Matrix (Fin q) (Fin q) ℂ) k c)]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrFun (congrFun hUU i) k
  · simp [hq]

theorem onSite_spectral_eq (sys : WeaklyInteractingSystem D q R Cint a Λ) (x : Fin D → ℤ) :
    sys.h x = onSiteBasisUnitary sys x *
      Matrix.diagonal (fun i : Fin q => ((onSiteEigenval sys x i : ℝ) : ℂ)) *
      (onSiteBasisUnitary sys x)ᴴ := by
  by_cases hq : 0 < q
  · let hH := (sys.h_posSemidef x).isHermitian; let U := hH.eigenvectorUnitary
    ext i k
    have hspec := congrFun (congrFun hH.spectral_theorem i) k
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_apply] at hspec
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Function.comp_def] at hspec
    rw [onSiteBasisUnitary, onSiteEigenval]; simp only [hq, ↓reduceDIte]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Equiv.sum_comp (onSiteGroundSwap hq) fun c =>
      (U : Matrix (Fin q) (Fin q) ℂ) i c * ((hH.eigenvalues c : ℝ) : ℂ) *
        star ((U : Matrix (Fin q) (Fin q) ℂ) k c)]
    simpa [U] using hspec
  · ext i; exact False.elim (hq (Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i)))

theorem onSiteEigenval_zero (sys : WeaklyInteractingSystem D q R Cint a Λ)
    (hq : 2 ≤ q) (x : Fin D → ℤ) : onSiteEigenval sys x ⟨0, by omega⟩ = 0 := by
  have hq0 : 0 < q := by omega
  simp only [onSiteEigenval, hq0, ↓reduceDIte, onSiteGroundSwap, Equiv.swap_apply_left]
  rw [(sys.h_posSemidef x).isHermitian.eigenvalues_apply_equivOfCardEq]
  exact sys.h_ground_zero x hq

theorem one_le_onSiteEigenval_of_ne_zero (sys : WeaklyInteractingSystem D q R Cint a Λ)
    (hq : 2 ≤ q) (x : Fin D → ℤ) {i : Fin q} (hi : i.1 ≠ 0) : 1 ≤ onSiteEigenval sys x i := by
  have hq0 : 0 < q := by omega
  simp only [onSiteEigenval, hq0, ↓reduceDIte]
  let eq_q : Fin (Fintype.card (Fin q)) ≃ Fin q :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))
  let c₀ : Fin q := eq_q ⟨q - 1, by simp; omega⟩
  have hswap_ne : onSiteGroundSwap hq0 i ≠ c₀ := by
    intro heq; apply hi
    have h1 : onSiteGroundSwap hq0 i = onSiteGroundSwap hq0 ⟨0, hq0⟩ := by
      rw [heq]; dsimp only [onSiteGroundSwap, c₀]; exact (Equiv.swap_apply_left _ _).symm
    exact congrArg Fin.val ((onSiteGroundSwap hq0).injective h1)
  let idx : Fin (Fintype.card (Fin q)) := eq_q.symm (onSiteGroundSwap hq0 i)
  have hidx_ne : idx ≠ ⟨q - 1, by simp; omega⟩ := fun heq =>
    hswap_ne (by calc onSiteGroundSwap hq0 i = eq_q idx := (eq_q.apply_symm_apply _).symm
      _ = c₀ := by rw [heq])
  have hidx_le : idx ≤ ⟨q - 2, by simp; omega⟩ := by
    have hlt : idx.1 < q := by simpa using idx.isLt
    have hne : idx.1 ≠ q - 1 := fun h => hidx_ne (Fin.ext h)
    simp only [Fin.le_def]; omega
  have hanti := (sys.h_posSemidef x).isHermitian.eigenvalues₀_antitone hidx_le
  have hval : (sys.h_posSemidef x).isHermitian.eigenvalues (onSiteGroundSwap hq0 i) =
      (sys.h_posSemidef x).isHermitian.eigenvalues₀ idx := rfl
  linarith [sys.h_gap_one x hq]

/-- Rank-1 ground-state projection `P_{0,x}` of the on-site Hamiltonian `sys.h x`. -/
def onSiteGroundProj (sys : WeaklyInteractingSystem D q R Cint a Λ) (x : Fin D → ℤ) :
    Matrix (Fin q) (Fin q) ℂ :=
  onSiteBasisUnitary sys x * Matrix.diagonal (fun i : Fin q => if i.1 = 0 then (1 : ℂ) else 0) *
    (onSiteBasisUnitary sys x)ᴴ

/-- Excited-space Boltzmann factor `R_x(τ) = (1 - P_{0,x}) e^{-τ h_x}`. -/
def onSiteExcitedExp (sys : WeaklyInteractingSystem D q R Cint a Λ) (τ : ℝ) (x : Fin D → ℤ) :
    Matrix (Fin q) (Fin q) ℂ :=
  onSiteBasisUnitary sys x * Matrix.diagonal (fun i : Fin q =>
    if i.1 = 0 then (0 : ℂ) else ((Real.exp (-τ * onSiteEigenval sys x i) : ℝ) : ℂ)) *
    (onSiteBasisUnitary sys x)ᴴ

private lemma exp_unitary_conj {α : Type*} [Fintype α] [DecidableEq α]
    (U : unitaryGroup α ℂ) (A : Matrix α α ℂ) :
    NormedSpace.exp ((U : Matrix α α ℂ) * A * (U : Matrix α α ℂ)ᴴ) =
      (U : Matrix α α ℂ) * NormedSpace.exp A * (U : Matrix α α ℂ)ᴴ := by
  have hUU : (U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ = 1 := Unitary.coe_mul_star_self U
  have hU'U : (U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ) = 1 := Unitary.coe_star_mul_self U
  let e : Matrix α α ℂ →ₐ[ℂ] Matrix α α ℂ :=
    { toFun := fun M => (U : Matrix α α ℂ) * M * (U : Matrix α α ℂ)ᴴ,
      map_one' := by rw [Matrix.mul_one, hUU],
      map_mul' := fun _ _ => by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (U : Matrix α α ℂ)ᴴ, hU'U, Matrix.one_mul],
      map_zero' := by simp, map_add' := fun _ _ => by simp [Matrix.mul_add, Matrix.add_mul],
      commutes' := fun _ => by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hUU] }
  exact (NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) e
    e.toLinearMap.continuous_of_finiteDimensional A (by simp [expSeries_radius_eq_top])).symm

private lemma exp_neg_smul_onSite_spectral (sys : WeaklyInteractingSystem D q R Cint a Λ)
    (τ : ℝ) (x : Fin D → ℤ) :
    NormedSpace.exp ((-τ : ℂ) • sys.h x) = onSiteBasisUnitary sys x *
      Matrix.diagonal (fun i : Fin q => ((Real.exp (-τ * onSiteEigenval sys x i) : ℝ) : ℂ)) *
      (onSiteBasisUnitary sys x)ᴴ := by
  let U : unitaryGroup (Fin q) ℂ :=
    ⟨onSiteBasisUnitary sys x, onSiteBasisUnitary_mem_unitaryGroup sys x⟩
  have hsmul : (-τ : ℂ) • sys.h x = (U : Matrix (Fin q) (Fin q) ℂ) *
      Matrix.diagonal (fun i : Fin q => ((-τ * onSiteEigenval sys x i : ℝ) : ℂ)) *
      (U : Matrix (Fin q) (Fin q) ℂ)ᴴ := by
    rw [onSite_spectral_eq sys x, ← smul_mul_assoc, ← mul_smul_comm]
    congr 2; ext i j; simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp [Complex.ofReal_mul]
  rw [hsmul, exp_unitary_conj U, Matrix.exp_diagonal]
  congr 2; ext i j
  simp only [Matrix.diagonal_apply, Pi.exp_def, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

/-- Decomposition `e^{-τ h_x} = P_{0,x} + R_x(τ)` of the single-site Boltzmann factor. -/
theorem exp_neg_smul_onSite_eq (sys : WeaklyInteractingSystem D q R Cint a Λ)
    (hq : 2 ≤ q) (τ : ℝ) (x : Fin D → ℤ) :
    NormedSpace.exp ((-τ : ℂ) • sys.h x) = onSiteGroundProj sys x + onSiteExcitedExp sys τ x := by
  rw [exp_neg_smul_onSite_spectral, onSiteGroundProj, onSiteExcitedExp,
    ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2; ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply]
  split_ifs with hij hi0
  · subst hij; simp [show i = ⟨0, by omega⟩ from Fin.ext hi0, onSiteEigenval_zero sys hq x]
  · simp
  · simp

/-- Exponential decay `‖R_x(τ)‖ ≤ e^{-τ}` of the on-site excited Boltzmann factor for `τ ≥ 0`. -/
theorem norm_onSiteExcitedExp_le (sys : WeaklyInteractingSystem D q R Cint a Λ)
    (hq : 2 ≤ q) {τ : ℝ} (hτ : 0 ≤ τ) (x : Fin D → ℤ) :
    ‖onSiteExcitedExp sys τ x‖ ≤ Real.exp (-τ) := by
  refine norm_unitary_mul_diagonal_mul_conjTranspose_le
    ⟨onSiteBasisUnitary sys x, onSiteBasisUnitary_mem_unitaryGroup sys x⟩ _
    (Real.exp_pos _).le fun i => ?_
  by_cases hi : i.1 = 0
  · simp [hi, (Real.exp_pos (-τ)).le]
  · simp only [hi, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.exp_le_exp]
    have hge1 := one_le_onSiteEigenval_of_ne_zero sys hq x hi; nlinarith

/-- Operator-norm bound `‖P_{0,x}‖ ≤ 1` for the on-site ground-state projection. -/
theorem norm_onSiteGroundProj_le (sys : WeaklyInteractingSystem D q R Cint a Λ) (x : Fin D → ℤ) :
    ‖onSiteGroundProj sys x‖ ≤ 1 :=
  norm_unitary_mul_diagonal_mul_conjTranspose_le
    ⟨onSiteBasisUnitary sys x, onSiteBasisUnitary_mem_unitaryGroup sys x⟩ _
    zero_le_one fun i => by by_cases hi : i.1 = 0 <;> simp [hi]

/-- Idempotency `P_{0,x}² = P_{0,x}` of the on-site ground-state projection. -/
theorem onSiteGroundProj_mul_self (sys : WeaklyInteractingSystem D q R Cint a Λ) (x : Fin D → ℤ) :
    onSiteGroundProj sys x * onSiteGroundProj sys x = onSiteGroundProj sys x := by
  let U : unitaryGroup (Fin q) ℂ :=
    ⟨onSiteBasisUnitary sys x, onSiteBasisUnitary_mem_unitaryGroup sys x⟩
  let D : Matrix (Fin q) (Fin q) ℂ :=
    Matrix.diagonal fun i : Fin q => if i.1 = 0 then (1 : ℂ) else 0
  have hU'U : (U : Matrix (Fin q) (Fin q) ℂ)ᴴ * (U : Matrix (Fin q) (Fin q) ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hDD : D * D = D := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; by_cases hi : i.1 = 0 <;> simp [hi]
  change ((U : Matrix (Fin q) (Fin q) ℂ) * D * (U : Matrix (Fin q) (Fin q) ℂ)ᴴ) *
      ((U : Matrix (Fin q) (Fin q) ℂ) * D * (U : Matrix (Fin q) (Fin q) ℂ)ᴴ) =
    (U : Matrix (Fin q) (Fin q) ℂ) * D * (U : Matrix (Fin q) (Fin q) ℂ)ᴴ
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U : Matrix (Fin q) (Fin q) ℂ)ᴴ, hU'U, Matrix.one_mul,
    ← Matrix.mul_assoc D D, hDD]

/-- Product eigenbasis unitary `(U_prod)_{σ, σ'} = ∏_{z ∈ Λ'} U_z(σ z, σ' z)` on `Λ'`. -/
def productUnitary (sys : WeaklyInteractingSystem D q R Cint a Λ) (Λ' : Finset Λ) :
    Matrix (Λ' → Fin q) (Λ' → Fin q) ℂ :=
  Matrix.of fun σ σ' => ∏ z : Λ', onSiteBasisUnitary sys z.1.1 (σ z) (σ' z)

@[simp]
theorem productUnitary_apply (sys : WeaklyInteractingSystem D q R Cint a Λ)
    (Λ' : Finset Λ) (σ σ' : Λ' → Fin q) :
    productUnitary sys Λ' σ σ' = ∏ z : Λ', onSiteBasisUnitary sys z.1.1 (σ z) (σ' z) := rfl

theorem productUnitary_mem_unitaryGroup (sys : WeaklyInteractingSystem D q R Cint a Λ)
    (Λ' : Finset Λ) : productUnitary sys Λ' ∈ Matrix.unitaryGroup (Λ' → Fin q) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]; ext σ τ
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, productUnitary_apply,
    Matrix.one_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun (z : Λ') (c : Fin q) =>
    onSiteBasisUnitary sys z.1.1 (σ z) c * star (onSiteBasisUnitary sys z.1.1 (τ z) c)]
  have hsite : ∀ z : Λ', (∑ c : Fin q, onSiteBasisUnitary sys z.1.1 (σ z) c *
      star (onSiteBasisUnitary sys z.1.1 (τ z) c)) = if σ z = τ z then (1 : ℂ) else 0 := fun z => by
    let Uz : unitaryGroup (Fin q) ℂ :=
      ⟨onSiteBasisUnitary sys z.1.1, onSiteBasisUnitary_mem_unitaryGroup sys z.1.1⟩
    simpa [Uz, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrFun (congrFun (Unitary.coe_mul_star_self Uz) (σ z)) (τ z)
  simp_rw [hsite]
  by_cases hστ : σ = τ
  · subst hστ; simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hστ)]
    obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hστ
    exact Finset.prod_eq_zero (Finset.mem_univ z₀) (by simp [hz₀])

/-- Product of single-site operators `⊗_{z ∈ S} f z` on a subregion `S : Finset Λ`. -/
def onSiteProdOp (f : Λ → Matrix (Fin q) (Fin q) ℂ) (S : Finset Λ) : LocalAlg (Fin q) S :=
  Matrix.of fun σ τ => ∏ z : S, f z.1 (σ z) (τ z)

@[simp]
theorem onSiteProdOp_apply (f : Λ → Matrix (Fin q) (Fin q) ℂ) (S : Finset Λ) (σ τ : S → Fin q) :
    onSiteProdOp f S σ τ = ∏ z : S, f z.1 (σ z) (τ z) := rfl

/-- Conjugation of an embedded diagonalizable product operator by `productUnitary`. -/
theorem onSiteProdOp_conj_productUnitary (sys : WeaklyInteractingSystem D q R Cint a Λ)
    {S Λ' : Finset Λ} (hS : S ⊆ Λ') (f : Λ → Matrix (Fin q) (Fin q) ℂ) (d : Λ → Fin q → ℂ)
    (hf : ∀ z ∈ S, f z = onSiteBasisUnitary sys z.1 *
      Matrix.diagonal (d z) * (onSiteBasisUnitary sys z.1)ᴴ) :
    (productUnitary sys Λ')ᴴ * localEmbed hS (onSiteProdOp f S) * productUnitary sys Λ' =
      Matrix.diagonal fun σ : Λ' → Fin q => ∏ z : S, d z.1 (σ ⟨z.1, hS z.2⟩) := by
  let U : unitaryGroup (Λ' → Fin q) ℂ :=
    ⟨productUnitary sys Λ', productUnitary_mem_unitaryGroup sys Λ'⟩
  let UM : LocalAlg (Fin q) Λ' := U
  let D : LocalAlg (Fin q) Λ' := Matrix.diagonal fun σ => ∏ z : S, d z.1 (σ ⟨z.1, hS z.2⟩)
  have hprod_S : ∀ (g : Λ' → ℂ), (∏ z : S, g ⟨z.1, hS z.2⟩) =
      ∏ z ∈ Finset.univ.filter (fun z : Λ' => z.1 ∈ S), g z := fun g =>
    Finset.prod_bij (fun (z : S) _ => (⟨z.1, hS z.2⟩ : Λ'))
      (fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩)
      (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : ↥Λ' → Λ) h))
      (fun w hw => ⟨⟨w.1, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
  have hconj : localEmbed hS (onSiteProdOp f S) = UM * D * UMᴴ := by
    ext ρ₁ ρ₂
    rw [Matrix.mul_apply]
    simp only [UM, U, D, Matrix.mul_diagonal, Matrix.conjTranspose_apply, productUnitary_apply,
      star_prod]
    simp_rw [show ∀ σ : Λ' → Fin q,
        (∏ z : Λ', onSiteBasisUnitary sys z.1.1 (ρ₁ z) (σ z)) *
          (∏ z : S, d z.1 (σ ⟨z.1, hS z.2⟩)) *
          (∏ z : Λ', star (onSiteBasisUnitary sys z.1.1 (ρ₂ z) (σ z))) =
        ∏ z : Λ', onSiteBasisUnitary sys z.1.1 (ρ₁ z) (σ z) *
          (if z.1 ∈ S then d z.1 (σ z) else 1) *
          star (onSiteBasisUnitary sys z.1.1 (ρ₂ z) (σ z)) from fun σ => by
      rw [hprod_S (fun z => d z.1 (σ z)), Finset.prod_filter, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]]
    rw [← Fintype.prod_sum fun (z : Λ') (c : Fin q) => onSiteBasisUnitary sys z.1.1 (ρ₁ z) c *
      (if z.1 ∈ S then d z.1 c else 1) * star (onSiteBasisUnitary sys z.1.1 (ρ₂ z) c)]
    have hsite : ∀ z : Λ', (∑ c : Fin q, onSiteBasisUnitary sys z.1.1 (ρ₁ z) c *
          (if z.1 ∈ S then d z.1 c else 1) * star (onSiteBasisUnitary sys z.1.1 (ρ₂ z) c)) =
        if z.1 ∈ S then f z.1 (ρ₁ z) (ρ₂ z) else if ρ₁ z = ρ₂ z then 1 else 0 := fun z => by
      by_cases hz : z.1 ∈ S
      · simp only [hz, ↓reduceIte, hf z.1 hz]
        rw [Matrix.mul_apply]; simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      · simp only [hz, ↓reduceIte, mul_one]
        let Uz : unitaryGroup (Fin q) ℂ :=
          ⟨onSiteBasisUnitary sys z.1.1, onSiteBasisUnitary_mem_unitaryGroup sys z.1.1⟩
        simpa [Uz, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congrFun (congrFun (Unitary.coe_mul_star_self Uz) (ρ₁ z)) (ρ₂ z)
    simp_rw [hsite, localEmbed_apply, onSiteProdOp_apply]
    by_cases hcond : ∀ z : Λ', z.1 ∉ S → ρ₁ z = ρ₂ z
    · rw [ite_eq_left_iff.mpr (fun h => absurd hcond h),
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun z : Λ' => z.1 ∈ S),
        Finset.prod_eq_one (s := Finset.univ.filter (fun z : Λ' => z.1 ∉ S))
          (fun z hz => by have hn := (Finset.mem_filter.mp hz).2; simp [hn, hcond z hn]), mul_one,
        ← hprod_S (fun z => if z.1 ∈ S then f z.1 (ρ₁ z) (ρ₂ z)
          else if ρ₁ z = ρ₂ z then 1 else 0)]
      exact Finset.prod_congr rfl fun z _ => by simp [z.2, Finset.restrict₂]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
      push Not at hcond; obtain ⟨z₀, hz₀_not, hz₀_ne⟩ := hcond
      exact (Finset.prod_eq_zero (Finset.mem_univ z₀) (by simp [hz₀_not, hz₀_ne])).symm
  rw [hconj]; change UMᴴ * (UM * D * UMᴴ) * UM = D
  have hU'U : UMᴴ * UM = 1 := Unitary.coe_star_mul_self U
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc UMᴴ, hU'U, Matrix.one_mul, Matrix.mul_one]

/-- In the product eigenbasis `productUnitary sys Λ'`, each single-site ground-state projection
`P_{0,z}` is diagonal with entry `1` if `σ z = 0` and `0` otherwise. -/
theorem onSiteGroundProj_conj_diag (sys : WeaklyInteractingSystem D q R Cint a Λ)
    (Λ' : Finset Λ) {z : Λ} (hz : z ∈ Λ') :
    (productUnitary sys Λ')ᴴ *
      localEmbed (Finset.singleton_subset_iff.mpr hz)
        (onSiteSingletonOp (onSiteGroundProj sys) {z} (Finset.card_singleton z)) *
      productUnitary sys Λ' =
    Matrix.diagonal fun σ : Λ' → Fin q => if (σ ⟨z, hz⟩).1 = 0 then (1 : ℂ) else 0 := by
  have hsing : onSiteSingletonOp (onSiteGroundProj sys) {z} (Finset.card_singleton z) =
      onSiteProdOp (fun w => onSiteGroundProj sys w.1) {z} := by
    ext σ τ; rw [onSiteSingletonOp_singleton_apply, onSiteProdOp_apply, Finset.univ_unique,
      Finset.prod_singleton]; rfl
  rw [hsing, onSiteProdOp_conj_productUnitary sys (Finset.singleton_subset_iff.mpr hz)
    (fun w => onSiteGroundProj sys w.1) (fun _ i => if i.1 = 0 then (1 : ℂ) else 0)
    (fun _ _ => rfl)]
  congr 1; funext σ; rw [Finset.univ_unique, Finset.prod_singleton]; rfl

end OnSiteEigenbasis

/-! ### 3. Single-Slice Möbius Operators and Slice Decomposition -/

section SingleSliceMobius

variable {D q R : ℕ} {Cint a : ℝ}

/-- Bulk interaction centers `x ∈ Λ'` whose range-`R` ball lies inside both `Λ` and `Λ'`. -/
def bulkSites (Λ : Finset (Fin D → ℤ)) (R : ℕ) (Λ' : Finset Λ) : Finset Λ :=
  @Finset.filter Λ (fun x => IsLatticeBulkSite Λ R x ∧
    graphBall (latticeInducedGraph Λ) (R : ℝ) x ⊆ Λ') (Classical.decPred _) Λ'
theorem bulkSites_def (Λ : Finset (Fin D → ℤ)) (R : ℕ) (Λ' : Finset Λ) :
    bulkSites Λ R Λ' = @Finset.filter Λ (fun x => IsLatticeBulkSite Λ R x ∧
      graphBall (latticeInducedGraph Λ) (R : ℝ) x ⊆ Λ') (Classical.decPred _) Λ' := rfl
private lemma mem_filter_iff_any {α : Type*} {p : α → Prop} {dec : DecidablePred p}
    {s : Finset α} {a : α} : a ∈ @Finset.filter α p dec s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p dec s a
@[simp] theorem mem_bulkSites_iff (Λ : Finset (Fin D → ℤ)) (R : ℕ) (Λ' : Finset Λ) (x : Λ) :
    x ∈ bulkSites Λ R Λ' ↔
      x ∈ Λ' ∧ IsLatticeBulkSite Λ R x ∧ graphBall (latticeInducedGraph Λ) (R : ℝ) x ⊆ Λ' := by
  rw [bulkSites]; exact mem_filter_iff_any
/-- Support union `⋃_{x ∈ U} B_R(x)` of a finite set of interaction centers `U`. -/
def bulkSupp (Λ : Finset (Fin D → ℤ)) (R : ℕ) (U : Finset Λ) : Finset Λ :=
  U.biUnion fun x => graphBall (latticeInducedGraph Λ) (R : ℝ) x
@[simp] theorem bulkSupp_empty (Λ : Finset (Fin D → ℤ)) (R : ℕ) : bulkSupp Λ R ∅ = ∅ := by
  simp [bulkSupp]
theorem bulkSupp_union (Λ : Finset (Fin D → ℤ)) (R : ℕ) (U₁ U₂ : Finset Λ) :
    bulkSupp Λ R (U₁ ∪ U₂) = bulkSupp Λ R U₁ ∪ bulkSupp Λ R U₂ := Finset.union_biUnion
theorem bulkSupp_mono (Λ : Finset (Fin D → ℤ)) (R : ℕ) {U₁ U₂ : Finset Λ} (h : U₁ ⊆ U₂) :
    bulkSupp Λ R U₁ ⊆ bulkSupp Λ R U₂ := Finset.biUnion_subset_biUnion_of_subset_left _ h
theorem graphBall_subset_bulkSupp (Λ : Finset (Fin D → ℤ)) (R : ℕ) {U : Finset Λ} {x : Λ}
    (hx : x ∈ U) : graphBall (latticeInducedGraph Λ) (R : ℝ) x ⊆ bulkSupp Λ R U :=
  Finset.subset_biUnion_of_mem _ hx
theorem subset_bulkSupp (Λ : Finset (Fin D → ℤ)) (R : ℕ) (U : Finset Λ) :
    U ⊆ bulkSupp Λ R U := fun x hx =>
  graphBall_subset_bulkSupp Λ R hx
    (self_mem_graphBall (latticeInducedGraph Λ) (Nat.cast_nonneg R) x)
theorem bulkSupp_subset_of_subset_bulkSites (Λ : Finset (Fin D → ℤ)) (R : ℕ)
    {U Λ' : Finset Λ} (hU : U ⊆ bulkSites Λ R Λ') : bulkSupp Λ R U ⊆ Λ' :=
  Finset.biUnion_subset.mpr fun x hx => ((mem_bulkSites_iff Λ R Λ' x).mp (hU hx)).2.2
/-- Partial Hamiltonian `H_{Y, W} = H_{\mathrm{non}}^Y + ∑_{x ∈ W, B_R(x) ⊆ Y} j_x`. -/
def partialHam {Λ : Finset (Fin D → ℤ)} (sys : WeaklyInteractingSystem D q R Cint a Λ)
    (Y W : Finset Λ) : LocalAlg (Fin q) Y :=
  noninteractingLocalHam sys.h Y +
    ∑ x ∈ W, if hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x ⊆ Y then
      localEmbed hBx (sys.j x) else 0
/-- Single-slice Möbius operator `Δ_τ(U) = ∑_{W ⊆ U} (-1)^{|U| - |W|} e^{-τ H_{supp(U), W}}`. -/
def sliceDelta {Λ : Finset (Fin D → ℤ)} (sys : WeaklyInteractingSystem D q R Cint a Λ)
    (τ : ℝ) (U : Finset Λ) : LocalAlg (Fin q) (bulkSupp Λ R U) :=
  ∑ W ∈ U.powerset,
    ((-1 : ℂ) ^ (U.card - W.card)) •
      NormedSpace.exp ((-τ : ℂ) • partialHam sys (bulkSupp Λ R U) W)
/-- Individual cluster term in the single-slice expansion of `e^{-τ H_0^{Λ'}}`, embedding
`sliceDelta sys τ U` on `bulkSupp Λ R U`, `onSiteExcitedExp sys τ z` on `z ∈ E`, and
`onSiteGroundProj sys z` on `z ∈ Λ' \ (bulkSupp Λ R U ∪ E)`. -/
def sliceTerm {Λ : Finset (Fin D → ℤ)} (sys : WeaklyInteractingSystem D q R Cint a Λ)
    (Λ' : Finset Λ) (τ : ℝ) (U E : Finset Λ) : LocalAlg (Fin q) Λ' :=
  if hU : bulkSupp Λ R U ⊆ Λ' then
    localEmbed hU (sliceDelta sys τ U) *
      localEmbed (Finset.sdiff_subset : Λ' \ bulkSupp Λ R U ⊆ Λ')
        (onSiteProdOp
          (fun z => if z ∈ E then onSiteExcitedExp sys τ z.1 else onSiteGroundProj sys z.1)
          (Λ' \ bulkSupp Λ R U))
  else 0
theorem sliceTerm_def {Λ : Finset (Fin D → ℤ)} (sys : WeaklyInteractingSystem D q R Cint a Λ)
    (Λ' : Finset Λ) (τ : ℝ) (U E : Finset Λ) :
    sliceTerm sys Λ' τ U E =
      if hU : bulkSupp Λ R U ⊆ Λ' then
        localEmbed hU (sliceDelta sys τ U) *
          localEmbed (Finset.sdiff_subset : Λ' \ bulkSupp Λ R U ⊆ Λ')
            (onSiteProdOp
              (fun z => if z ∈ E then onSiteExcitedExp sys τ z.1 else onSiteGroundProj sys z.1)
              (Λ' \ bulkSupp Λ R U))
      else 0 := rfl
private lemma localEmbed_exp {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S]
    {X Y : Finset Λ} (h : X ⊆ Y) (A : LocalAlg S X) :
    localEmbed h (NormedSpace.exp A) = NormedSpace.exp (localEmbed h A) :=
  NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (localEmbed h).toAlgHom
    (localEmbed h).toLinearMap.continuous_of_finiteDimensional A (by simp [expSeries_radius_eq_top])
private lemma exp_add_comm_banach {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    {A B : 𝔸} (h : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) h
    (by simp [expSeries_radius_eq_top]) (by simp [expSeries_radius_eq_top])
private lemma localEmbed_trans {Λ S : Type*} [DecidableEq Λ] [Fintype S] [DecidableEq S]
    {X Y Z : Finset Λ} (h₁ : X ⊆ Y) (h₂ : Y ⊆ Z) (A : LocalAlg S X) :
    localEmbed h₂ (localEmbed h₁ A) = localEmbed (h₁.trans h₂) A := by
  simp only [localEmbed_def, inclusion_inclusion]
private lemma noninteractingLocalHam_split {Λ : Finset (Fin D → ℤ)}
    (h : (Fin D → ℤ) → Matrix (Fin q) (Fin q) ℂ) {Y₁ Y₂ Y : Finset Λ}
    (hdisj : Disjoint Y₁ Y₂) (hY : Y₁ ∪ Y₂ = Y) (h₁ : Y₁ ⊆ Y) (h₂ : Y₂ ⊆ Y) :
    noninteractingLocalHam h Y =
      localEmbed h₁ (noninteractingLocalHam h Y₁) +
      localEmbed h₂ (noninteractingLocalHam h Y₂) := by
  subst hY; simp only [noninteractingLocalHam_def, map_sum]
  have hrw : ∀ (S : Finset Λ) (hS : S ⊆ Y₁ ∪ Y₂),
      (∑ x ∈ S.attach, localEmbed hS (localEmbed (Finset.singleton_subset_iff.mpr x.2)
          (onSiteSingletonOp h {x.1} (Finset.card_singleton x.1)))) =
      ∑ x ∈ S, if hx : x ∈ Y₁ ∪ Y₂ then
        localEmbed (Finset.singleton_subset_iff.mpr hx)
          (onSiteSingletonOp h {x} (Finset.card_singleton x)) else 0 := fun S hS => by
    rw [← Finset.sum_attach S]
    exact Finset.sum_congr rfl fun x _ => by
      have hx : x.1 ∈ Y₁ ∪ Y₂ := hS x.2; simp only [hx, ↓reduceDIte]; exact localEmbed_trans _ _ _
  rw [hrw Y₁ h₁, hrw Y₂ h₂, ← Finset.sum_union hdisj, ← Finset.sum_attach (Y₁ ∪ Y₂)]
  exact Finset.sum_congr rfl fun x _ => by simp [x.2]
private lemma partialHam_split_of_disjoint {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) {Y₁ Y₂ Y W₁ W₂ : Finset Λ}
    (hdisj : Disjoint Y₁ Y₂) (hY : Y₁ ∪ Y₂ = Y) (h₁ : Y₁ ⊆ Y) (h₂ : Y₂ ⊆ Y)
    (hW₁ : bulkSupp Λ R W₁ ⊆ Y₁) (hW₂ : bulkSupp Λ R W₂ ⊆ Y₂) :
    partialHam sys Y (W₁ ∪ W₂) =
      localEmbed h₁ (partialHam sys Y₁ W₁) + localEmbed h₂ (partialHam sys Y₂ W₂) := by
  have hW_disj : Disjoint W₁ W₂ :=
    hdisj.mono ((subset_bulkSupp Λ R W₁).trans hW₁) ((subset_bulkSupp Λ R W₂).trans hW₂)
  simp only [partialHam, map_add, map_sum, Finset.sum_union hW_disj]
  rw [noninteractingLocalHam_split sys.h hdisj hY h₁ h₂]
  have hsub_sum : ∀ {S Z : Finset Λ} (hSZ : S ⊆ Y) (hZS : bulkSupp Λ R Z ⊆ S),
      (∑ x ∈ Z, if hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x ⊆ Y then
        localEmbed hBx (sys.j x) else 0) =
      ∑ x ∈ Z, localEmbed hSZ (if hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x ⊆ S then
        localEmbed hBx (sys.j x) else 0) := fun hSZ hZS =>
    Finset.sum_congr rfl fun x hx => by
      have hBx1 := (graphBall_subset_bulkSupp Λ R hx).trans hZS
      have hBxY := hBx1.trans hSZ
      simp only [hBx1, hBxY, ↓reduceDIte]; exact (localEmbed_trans hBx1 hSZ (sys.j x)).symm
  rw [hsub_sum h₁ hW₁, hsub_sum h₂ hW₂]; abel
private lemma exp_neg_smul_partialHam_split {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) (τ : ℝ) {Y₁ Y₂ Y W₁ W₂ : Finset Λ}
    (hdisj : Disjoint Y₁ Y₂) (hY : Y₁ ∪ Y₂ = Y) (h₁ : Y₁ ⊆ Y) (h₂ : Y₂ ⊆ Y)
    (hW₁ : bulkSupp Λ R W₁ ⊆ Y₁) (hW₂ : bulkSupp Λ R W₂ ⊆ Y₂) :
    NormedSpace.exp ((-τ : ℂ) • partialHam sys Y (W₁ ∪ W₂)) =
      localEmbed h₁ (NormedSpace.exp ((-τ : ℂ) • partialHam sys Y₁ W₁)) *
      localEmbed h₂ (NormedSpace.exp ((-τ : ℂ) • partialHam sys Y₂ W₂)) := by
  rw [partialHam_split_of_disjoint sys hdisj hY h₁ h₂ hW₁ hW₂, smul_add, ← map_smul, ← map_smul,
    exp_add_comm_banach (commute_inclusion_inclusion h₁ h₂ hdisj _ _),
    localEmbed_exp, localEmbed_exp]
@[simp] theorem sliceDelta_empty {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) (τ : ℝ) : sliceDelta sys τ ∅ = 1 := by
  simp only [sliceDelta, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
    Nat.sub_zero, pow_zero, one_smul]
  have h0 : partialHam sys (bulkSupp Λ R ∅) ∅ = 0 := by
    rw [partialHam, noninteractingLocalHam_def, bulkSupp_empty]; simp
  rw [h0, smul_zero, NormedSpace.exp_zero]
/-- Factorization of `sliceDelta` across two interaction clusters with disjoint range-`R`
supports. -/
theorem sliceDelta_union_of_disjoint {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) (τ : ℝ) {U₁ U₂ : Finset Λ}
    (hdisj : Disjoint (bulkSupp Λ R U₁) (bulkSupp Λ R U₂)) :
    sliceDelta sys τ (U₁ ∪ U₂) =
      localEmbed (bulkSupp_mono Λ R Finset.subset_union_left) (sliceDelta sys τ U₁) *
      localEmbed (bulkSupp_mono Λ R Finset.subset_union_right) (sliceDelta sys τ U₂) := by
  have hU_disj : Disjoint U₁ U₂ :=
    hdisj.mono (subset_bulkSupp Λ R U₁) (subset_bulkSupp Λ R U₂)
  let h₁ : bulkSupp Λ R U₁ ⊆ bulkSupp Λ R (U₁ ∪ U₂) := bulkSupp_mono Λ R Finset.subset_union_left
  let h₂ : bulkSupp Λ R U₂ ⊆ bulkSupp Λ R (U₁ ∪ U₂) := bulkSupp_mono Λ R Finset.subset_union_right
  simp only [sliceDelta, map_sum, map_smul]
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
  refine Finset.sum_bij (fun W _ => (W ∩ U₁, W ∩ U₂))
    (fun W _ => Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
    (fun W₁ hW₁ W₂ hW₂ heq => by
      rw [Finset.mem_powerset] at hW₁ hW₂
      calc W₁ = (W₁ ∩ U₁) ∪ (W₁ ∩ U₂) := by
            rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hW₁]
        _ = (W₂ ∩ U₁) ∪ (W₂ ∩ U₂) := by rcases Prod.mk.inj heq with ⟨h1, h2⟩; rw [h1, h2]
        _ = W₂ := by rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hW₂])
    (fun p hp => by
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have h1 := Finset.mem_powerset.mp hp1; have h2 := Finset.mem_powerset.mp hp2
      refine ⟨p.1 ∪ p.2, Finset.mem_powerset.mpr (Finset.union_subset_union h1 h2), ?_⟩
      ext x <;> simp only [Finset.mem_inter, Finset.mem_union]
      · exact ⟨fun ⟨h, hx⟩ => h.elim id (fun hm =>
          False.elim (Finset.disjoint_left.mp hU_disj hx (h2 hm))), fun h => ⟨Or.inl h, h1 h⟩⟩
      · exact ⟨fun ⟨h, hx⟩ => h.elim (fun hm =>
          False.elim (Finset.disjoint_left.mp hU_disj (h1 hm) hx)) id, fun h => ⟨Or.inr h, h2 h⟩⟩)
    fun W hW => ?_
  rw [Finset.mem_powerset] at hW
  have hW_eq : W = (W ∩ U₁) ∪ (W ∩ U₂) := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hW]
  have hc1 : (W ∩ U₁).card ≤ U₁.card := Finset.card_le_card Finset.inter_subset_right
  have hc2 : (W ∩ U₂).card ≤ U₂.card := Finset.card_le_card Finset.inter_subset_right
  have hWcard : W.card = (W ∩ U₁).card + (W ∩ U₂).card := by
    conv_lhs => rw [hW_eq]
    exact Finset.card_union_of_disjoint
      (hU_disj.mono Finset.inter_subset_right Finset.inter_subset_right)
  have hcard : (U₁ ∪ U₂).card - W.card =
      (U₁.card - (W ∩ U₁).card) + (U₂.card - (W ∩ U₂).card) := by
    rw [Finset.card_union_of_disjoint hU_disj, hWcard]; omega
  rw [hcard, pow_add, smul_mul_smul_comm]; congr 1; conv_lhs => rw [hW_eq]
  exact exp_neg_smul_partialHam_split sys τ hdisj (bulkSupp_union Λ R U₁ U₂).symm h₁ h₂
    (bulkSupp_mono Λ R Finset.inter_subset_right) (bulkSupp_mono Λ R Finset.inter_subset_right)
private lemma exp_neg_smul_noninteractingLocalHam {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) (S : Finset Λ) (τ : ℝ) :
    NormedSpace.exp ((-τ : ℂ) • noninteractingLocalHam sys.h S) =
      onSiteProdOp (fun z => NormedSpace.exp ((-τ : ℂ) • sys.h z.1)) S := by
  let U : unitaryGroup (S → Fin q) ℂ :=
    ⟨productUnitary sys S, productUnitary_mem_unitaryGroup sys S⟩
  let UM : LocalAlg (Fin q) S := U
  have hUU : UM * UMᴴ = 1 := Unitary.coe_mul_star_self U
  have hH_diag : UMᴴ * noninteractingLocalHam sys.h S * UM =
      Matrix.diagonal fun σ : S → Fin q => ∑ z : S, ((onSiteEigenval sys z.1.1 (σ z) : ℝ) : ℂ) := by
    rw [noninteractingLocalHam_def, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_congr rfl fun z _ =>
      show UMᴴ * localEmbed (Finset.singleton_subset_iff.mpr z.2)
          (onSiteSingletonOp sys.h {z.1} (Finset.card_singleton z.1)) * UM =
        Matrix.diagonal fun σ : S → Fin q => ((onSiteEigenval sys z.1.1 (σ z) : ℝ) : ℂ) by
      rw [show onSiteSingletonOp sys.h {z.1} (Finset.card_singleton z.1) =
            onSiteProdOp (fun w => sys.h w.1) {z.1} by
          ext σ ρ; rw [onSiteSingletonOp_singleton_apply, onSiteProdOp_apply, Finset.univ_unique,
            Finset.prod_singleton]; rfl,
        onSiteProdOp_conj_productUnitary sys (Finset.singleton_subset_iff.mpr z.2)
          (fun w => sys.h w.1) (fun w i => ((onSiteEigenval sys w.1 i : ℝ) : ℂ))
          (fun w _ => onSite_spectral_eq sys w.1)]
      congr 1; funext σ; rw [Finset.univ_unique, Finset.prod_singleton]; rfl]
    ext σ ρ; rw [Matrix.sum_apply, Matrix.diagonal_apply]
    by_cases h : σ = ρ <;> simp [h, Finset.univ_eq_attach]
  have hH_eq : (-τ : ℂ) • noninteractingLocalHam sys.h S = UM * Matrix.diagonal
      (fun σ : S → Fin q => ∑ z : S, ((-τ * onSiteEigenval sys z.1.1 (σ z) : ℝ) : ℂ)) * UMᴴ := by
    have h1 : noninteractingLocalHam sys.h S = UM * (Matrix.diagonal fun σ : S → Fin q =>
        ∑ z : S, ((onSiteEigenval sys z.1.1 (σ z) : ℝ) : ℂ)) * UMᴴ := by
      rw [← hH_diag]; simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]
      rw [← Matrix.mul_assoc UM, hUU, Matrix.one_mul]
    rw [h1, ← smul_mul_assoc, ← mul_smul_comm]; congr 2; ext σ ρ
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp [Finset.mul_sum, Complex.ofReal_mul]
  have hprod_diag := onSiteProdOp_conj_productUnitary sys (subset_refl S)
    (fun z => NormedSpace.exp ((-τ : ℂ) • sys.h z.1))
    (fun z i => ((Real.exp (-τ * onSiteEigenval sys z.1 i) : ℝ) : ℂ))
    (fun z _ => exp_neg_smul_onSite_spectral sys τ z.1)
  rw [show localEmbed (subset_refl S) (onSiteProdOp (fun z =>
      NormedSpace.exp ((-τ : ℂ) • sys.h z.1)) S) =
      onSiteProdOp (fun z => NormedSpace.exp ((-τ : ℂ) • sys.h z.1)) S by
    rw [localEmbed_def, inclusion_self]; rfl] at hprod_diag
  rw [hH_eq, exp_unitary_conj U, Matrix.exp_diagonal]
  rw [show Matrix.diagonal (NormedSpace.exp fun σ : S → Fin q =>
        ∑ z : S, ((-τ * onSiteEigenval sys z.1.1 (σ z) : ℝ) : ℂ)) =
      UMᴴ * onSiteProdOp (fun z => NormedSpace.exp ((-τ : ℂ) • sys.h z.1)) S * UM by
    rw [hprod_diag]; congr 1; funext σ
    rw [Pi.exp_def]; dsimp only; rw [← Complex.exp_eq_exp_ℂ, Complex.exp_sum]
    exact Finset.prod_congr rfl fun z _ => (Complex.ofReal_exp _).symm]
  simp only [UM, Matrix.mul_assoc, hUU, Matrix.mul_one]
  rw [← Matrix.mul_assoc (U : Matrix (S → Fin q) (S → Fin q) ℂ), hUU, Matrix.one_mul]

private lemma onSiteProdOp_add {Λ : Finset (Fin D → ℤ)}
    (f g : Λ → Matrix (Fin q) (Fin q) ℂ) (S : Finset Λ) :
    onSiteProdOp (fun z => g z + f z) S =
      ∑ E ∈ S.powerset, onSiteProdOp (fun z => if z ∈ E then f z else g z) S := by
  ext σ τ
  rw [onSiteProdOp_apply, Matrix.sum_apply, show (∏ z : S, (g z.1 + f z.1) (σ z) (τ z)) =
      ∏ z ∈ S.attach, (f z.1 (σ z) (τ z) + g z.1 (σ z) (τ z)) from
      Finset.prod_congr rfl fun _ _ => add_comm _ _, Finset.prod_add]
  refine Finset.sum_bij (fun T _ => T.image Subtype.val)
    (fun _ _ => Finset.mem_powerset.mpr fun _ hx => by
      rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩; exact z.2)
    (fun _ _ _ _ heq => by ext z; simpa [Finset.mem_image] using Finset.ext_iff.mp heq z.1)
    (fun E hE => ⟨S.attach.filter (fun z => z.1 ∈ E),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
        exact ⟨fun ⟨_, hz, hzx⟩ => hzx ▸ hz,
          fun hx => ⟨⟨x, Finset.mem_powerset.mp hE hx⟩, hx, rfl⟩⟩⟩) fun T _ => ?_
  rw [onSiteProdOp_apply]
  change (∏ x ∈ T, f x.1 (σ x) (τ x)) * (∏ x ∈ S.attach \ T, g x.1 (σ x) (τ x)) =
    ∏ z ∈ S.attach, (if z.1 ∈ T.image Subtype.val then f z.1 else g z.1) (σ z) (τ z)
  rw [← Finset.prod_filter_mul_prod_filter_not S.attach (fun z => z.1 ∈ T.image Subtype.val)]
  have hmem : ∀ z : S, z.1 ∈ T.image Subtype.val ↔ z ∈ T := fun z =>
    ⟨fun h => by rcases Finset.mem_image.mp h with ⟨w, hw, hwz⟩; exact (Subtype.ext hwz) ▸ hw,
     fun hz => Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  congr 1
  · rw [show S.attach.filter (fun z => z.1 ∈ T.image Subtype.val) = T by ext z; simp]
    exact Finset.prod_congr rfl fun z hz => by simp [(hmem z).mpr hz]
  · rw [show S.attach.filter (fun z => z.1 ∉ T.image Subtype.val) = S.attach \ T by ext z; simp]
    exact Finset.prod_congr rfl fun z hz => by simp [mt (hmem z).mp (Finset.mem_sdiff.mp hz).2]
private lemma sum_powerset_neg_one_pow {ι R : Type*} [DecidableEq ι] [CommRing R] (D : Finset ι) :
    (∑ T ∈ D.powerset, (-1 : R) ^ T.card) = if D = ∅ then 1 else 0 := by
  rw [show (∑ T ∈ D.powerset, (-1 : R) ^ T.card) = ∏ _x ∈ D, ((-1 : R) + 1) by
      rw [Finset.prod_add]; exact Finset.sum_congr rfl fun _ _ => by simp,
    neg_add_cancel, Finset.prod_const]
  by_cases hD : D = ∅
  · subst hD; simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hD),
      zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hD))]
private lemma sum_powerset_filter_neg_one_pow {ι R : Type*} [DecidableEq ι] [CommRing R]
    (U S : Finset ι) (hSU : S ⊆ U) :
    (∑ W ∈ U.powerset.filter (fun W => S ⊆ W), (-1 : R) ^ (U.card - W.card)) =
      if S = U then 1 else 0 := by
  rw [show (∑ W ∈ U.powerset.filter (fun W => S ⊆ W), (-1 : R) ^ (U.card - W.card)) =
        ∑ T ∈ (U \ S).powerset, (-1 : R) ^ T.card from
      Finset.sum_bij (fun W _ => U \ W)
        (fun _ hW => Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff subset_rfl (Finset.mem_filter.mp hW).2))
        (fun _ hW₁ _ hW₂ heq => by
          rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hW₁).1),
            heq, Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hW₂).1)])
        (fun T hT => ⟨U \ T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
          fun x hx => Finset.mem_sdiff.mpr
            ⟨hSU hx, fun h => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT h)).2 hx⟩⟩,
          Finset.sdiff_sdiff_eq_self ((Finset.mem_powerset.mp hT).trans Finset.sdiff_subset)⟩)
        fun _ hW => by
          rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1)],
    sum_powerset_neg_one_pow]
  by_cases hEq : S = U
  · subst hEq; simp
  · have hne : U \ S ≠ ∅ := fun h => hEq (hSU.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h))
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne), ite_eq_right_iff.mpr (fun h => absurd h hEq)]
private lemma mobius_inversion_powerset {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (B : Finset ι) (F : Finset ι → M) :
    F B = ∑ U ∈ B.powerset, ∑ W ∈ U.powerset, ((-1 : ℂ) ^ (U.card - W.card)) • F W := by
  classical
  rw [show (∑ U ∈ B.powerset, ∑ W ∈ U.powerset, ((-1 : ℂ) ^ (U.card - W.card)) • F W) =
      ∑ W ∈ B.powerset, (∑ U ∈ B.powerset.filter (fun U => W ⊆ U),
        (-1 : ℂ) ^ (U.card - W.card)) • F W by
    calc _ = ∑ U ∈ B.powerset, ∑ W ∈ B.powerset,
            if W ⊆ U then ((-1 : ℂ) ^ (U.card - W.card)) • F W else 0 :=
          Finset.sum_congr rfl fun U hU => by
            rw [← Finset.sum_filter]; congr 1; ext W
            simp only [Finset.mem_powerset, Finset.mem_filter]
            exact ⟨fun h => ⟨h.trans (Finset.mem_powerset.mp hU), h⟩, fun h => h.2⟩
      _ = ∑ W ∈ B.powerset, ∑ U ∈ B.powerset,
            if W ⊆ U then ((-1 : ℂ) ^ (U.card - W.card)) • F W else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun W _ => by rw [← Finset.sum_filter, Finset.sum_smul]]
  have hcoeff : ∀ W ∈ B.powerset, (∑ U ∈ B.powerset.filter (fun U => W ⊆ U),
      (-1 : ℂ) ^ (U.card - W.card)) = if W = B then 1 else 0 := fun W hW => by
    have hWB := Finset.mem_powerset.mp hW
    rw [Finset.sum_congr rfl fun U hU => show (-1 : ℂ) ^ (U.card - W.card) =
          (-1 : ℂ) ^ (B.card - W.card) * (-1 : ℂ) ^ (B.card - U.card) by
        have h1 : W.card ≤ U.card := Finset.card_le_card (Finset.mem_filter.mp hU).2
        have h2 : U.card ≤ B.card := Finset.card_le_card
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1)
        rw [← pow_add, show (B.card - W.card) + (B.card - U.card) =
          (U.card - W.card) + 2 * (B.card - U.card) by omega, pow_add, pow_mul, neg_one_sq,
          one_pow, mul_one],
      ← Finset.mul_sum, sum_powerset_filter_neg_one_pow B W hWB]
    by_cases hEq : W = B <;> simp [hEq]
  symm; rw [Finset.sum_eq_single B]
  · rw [hcoeff B (Finset.mem_powerset.mpr subset_rfl)]; simp
  · intro W hW hne; rw [hcoeff W hW, ite_eq_right_iff.mpr (fun h => absurd h hne), zero_smul]
  · intro hnot; exact False.elim (hnot (Finset.mem_powerset.mpr subset_rfl))

/-- Exact single-slice cluster decomposition of `e^{-τ H_0^{Λ'}}`. -/
theorem exp_neg_smul_localHam_eq_slice_sum {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) (hq : 2 ≤ q) (Λ' : Finset Λ) (τ : ℝ) :
    NormedSpace.exp ((-τ : ℂ) • sys.interaction.localHamiltonian Λ') =
      ∑ U ∈ (bulkSites Λ R Λ').powerset,
        ∑ E ∈ (Λ' \ bulkSupp Λ R U).powerset, sliceTerm sys Λ' τ U E := by
  have hHam : sys.interaction.localHamiltonian Λ' = partialHam sys Λ' (bulkSites Λ R Λ') := by
    rw [sys.localHamiltonian_eq Λ', partialHam]; congr 1
    let g : Λ → LocalAlg (Fin q) Λ' := fun x =>
      if hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x ⊆ Λ' then
        localEmbed hBx (sys.j x) else 0
    refine (Finset.sum_congr rfl (g := fun x => g x.1) fun x _ => ?_).trans ?_
    · have hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x.1 ⊆ Λ' :=
        (mem_filter_iff_any.mp x.2).2.2
      exact (by simp only [g, hBx, ↓reduceDIte] : localEmbed hBx (sys.j x.1) = g x.1)
    · rw [Finset.sum_attach _ g]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; rw [mem_bulkSites_iff, mem_filter_iff_any]
  rw [hHam]
  let F : Finset Λ → LocalAlg (Fin q) Λ' :=
    fun W => NormedSpace.exp ((-τ : ℂ) • partialHam sys Λ' W)
  change F (bulkSites Λ R Λ') = _
  rw [mobius_inversion_powerset (bulkSites Λ R Λ') F]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hU_sub : bulkSupp Λ R U ⊆ Λ' :=
    bulkSupp_subset_of_subset_bulkSites Λ R (Finset.mem_powerset.mp hU)
  let S := bulkSupp Λ R U; let Sc := Λ' \ S
  have hF_split : ∀ W ∈ U.powerset,
      F W = localEmbed hU_sub (NormedSpace.exp ((-τ : ℂ) • partialHam sys S W)) *
        localEmbed (Finset.sdiff_subset : Sc ⊆ Λ')
          (NormedSpace.exp ((-τ : ℂ) • noninteractingLocalHam sys.h Sc)) := fun W hW => by
    have hsplit := exp_neg_smul_partialHam_split sys τ (W₂ := ∅) Finset.disjoint_sdiff
      (Finset.union_sdiff_of_subset hU_sub) hU_sub Finset.sdiff_subset
      (bulkSupp_mono Λ R (Finset.mem_powerset.mp hW))
      (by simp only [bulkSupp_empty, Finset.empty_subset])
    have hSc_empty : partialHam sys Sc ∅ = noninteractingLocalHam sys.h Sc := by simp [partialHam]
    rw [Finset.union_empty, hSc_empty] at hsplit; exact hsplit
  have hsum_U : (∑ W ∈ U.powerset, ((-1 : ℂ) ^ (U.card - W.card)) • F W) =
      localEmbed hU_sub (sliceDelta sys τ U) *
        localEmbed (Finset.sdiff_subset : Sc ⊆ Λ')
          (NormedSpace.exp ((-τ : ℂ) • noninteractingLocalHam sys.h Sc)) := by
    rw [sliceDelta, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun W hW => by rw [hF_split W hW, map_smul, smul_mul_assoc]
  rw [hsum_U, exp_neg_smul_noninteractingLocalHam sys Sc τ]
  have hsite_eq : onSiteProdOp (fun z => NormedSpace.exp ((-τ : ℂ) • sys.h z.1)) Sc =
      onSiteProdOp (fun z => onSiteGroundProj sys z.1 + onSiteExcitedExp sys τ z.1) Sc := by
    congr 1; funext z; exact exp_neg_smul_onSite_eq sys hq τ z.1
  rw [hsite_eq, onSiteProdOp_add, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun E _ => by simp only [sliceTerm, hU_sub, ↓reduceDIte, S, Sc]

end SingleSliceMobius

/-! ### 4. Duhamel/Dyson Expansion and `norm_sliceDelta_le` -/

section DuhamelBound

private lemma norm_exp_neg_smul_le_one_of_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℂ} (hH : H.PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    ‖NormedSpace.exp ((-s : ℂ) • H)‖ ≤ 1 := by
  let hHerm := hH.isHermitian; let U := hHerm.eigenvectorUnitary
  have hsmul : (-s : ℂ) • H = (U : Matrix α α ℂ) *
      Matrix.diagonal (fun i : α => ((-s * hHerm.eigenvalues i : ℝ) : ℂ)) *
      (U : Matrix α α ℂ)ᴴ := by
    conv_lhs => rw [hHerm.spectral_theorem, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose]
    rw [← smul_mul_assoc, ← mul_smul_comm]; congr 2; ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Function.comp_def]
    split_ifs <;> simp [Complex.ofReal_mul]
  rw [hsmul, exp_unitary_conj U, Matrix.exp_diagonal]
  refine norm_unitary_mul_diagonal_mul_conjTranspose_le U _ zero_le_one fun i => ?_
  have heig := hH.eigenvalues_nonneg i
  rw [Pi.exp_def]; dsimp only
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith

section BanachDuhamel

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

private lemma continuous_exp_smul_linear (A : 𝔸) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous fun u : ℝ => NormedSpace.exp (((g u : ℝ) : ℂ) • A) :=
  (differentiable_exp_smul_const ℂ A).continuous.comp (Complex.continuous_ofReal.comp hg)
private lemma hasDerivAt_exp_ofReal_smul (A : 𝔸) {g : ℝ → ℝ} {g' u : ℝ} (hg : HasDerivAt g g' u) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (((g s : ℝ) : ℂ) • A))
      ((g' : ℂ) • (NormedSpace.exp (((g u : ℝ) : ℂ) • A) * A)) u := by
  have he := ((hasDerivAt_exp_smul_const (𝕂 := ℂ) A ((g u : ℝ) : ℂ)).hasFDerivAt.restrictScalars ℝ)
  refine (he.comp u (Complex.ofRealCLM.hasFDerivAt.comp u hg.hasFDerivAt)).hasDerivAt.congr_deriv
    ?_
  simp [ContinuousLinearMap.toSpanSingleton_apply]
private lemma hasDerivAt_exp_ofReal_smul' (A : 𝔸) {g : ℝ → ℝ} {g' u : ℝ} (hg : HasDerivAt g g' u) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (((g s : ℝ) : ℂ) • A))
      ((g' : ℂ) • (A * NormedSpace.exp (((g u : ℝ) : ℂ) • A))) u := by
  have he :=
    ((hasDerivAt_exp_smul_const' (𝕂 := ℂ) A ((g u : ℝ) : ℂ)).hasFDerivAt.restrictScalars ℝ)
  refine (he.comp u (Complex.ofRealCLM.hasFDerivAt.comp u hg.hasFDerivAt)).hasDerivAt.congr_deriv
    ?_
  simp [ContinuousLinearMap.toSpanSingleton_apply]
private lemma duhamel_one_step (H₀ V : 𝔸) (t : ℝ) :
    NormedSpace.exp ((-t : ℂ) • (H₀ + V)) = NormedSpace.exp ((-t : ℂ) • H₀) -
        ∫ u in (0 : ℝ)..t, NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀) * V *
            NormedSpace.exp (((-u : ℝ) : ℂ) • (H₀ + V)) := by
  let f : ℝ → 𝔸 := fun u =>
    NormedSpace.exp (((u - t : ℝ) : ℂ) • H₀) * NormedSpace.exp (((-u : ℝ) : ℂ) • (H₀ + V))
  let f' : ℝ → 𝔸 := fun u => -(NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀) * V *
      NormedSpace.exp (((-u : ℝ) : ℂ) • (H₀ + V)))
  have hderiv : ∀ u : ℝ, HasDerivAt f (f' u) u := fun u => by
    refine ((hasDerivAt_exp_ofReal_smul H₀ ((hasDerivAt_id u).sub_const t)).mul
      (hasDerivAt_exp_ofReal_smul' (H₀ + V) (hasDerivAt_id u).neg)).congr_deriv ?_
    have heq : (u - t : ℝ) = -(t - u) := by ring
    dsimp only [f']
    simp only [id_eq, Pi.neg_apply, heq, Complex.ofReal_one, one_smul, Complex.ofReal_neg,
      neg_one_smul, mul_neg, add_mul, mul_add, mul_assoc]
    abel
  have hcont : Continuous f' := (((continuous_exp_smul_linear H₀ (g := fun u => -(t - u))
    (continuous_const.sub continuous_id).neg).mul continuous_const).mul
      (continuous_exp_smul_linear (H₀ + V) continuous_neg)).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    (hcont.intervalIntegrable 0 t)
  rw [show f t = NormedSpace.exp ((-t : ℂ) • (H₀ + V)) by simp [f],
    show f 0 = NormedSpace.exp ((-t : ℂ) • H₀) by simp [f],
    show (∫ u in (0 : ℝ)..t, f' u) = -(∫ u in (0 : ℝ)..t,
      NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀) * V *
        NormedSpace.exp (((-u : ℝ) : ℂ) • (H₀ + V))) from intervalIntegral.integral_neg] at hftc
  exact eq_sub_of_add_eq (by rw [← sub_neg_eq_add, hftc, sub_sub_cancel])
private def dysonAtom (H₀ : 𝔸) : (k : ℕ) → (Fin k → 𝔸) → ℝ → 𝔸
  | 0, _, t => NormedSpace.exp ((-t : ℂ) • H₀)
  | k + 1, B, t => -(∫ u in (0 : ℝ)..t, NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀) * B 0 *
      dysonAtom H₀ k (fun i => B i.succ) u)
private def dysonRem (H₀ V : 𝔸) : ℕ → ℝ → 𝔸
  | 0, t => NormedSpace.exp ((-t : ℂ) • (H₀ + V))
  | N + 1, t => -(∫ u in (0 : ℝ)..t,
      NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀) * V * dysonRem H₀ V N u)
private lemma continuous_duhamel_integral (H₀ B : 𝔸) {g : ℝ → 𝔸} (hg : Continuous g) :
    Continuous fun t : ℝ =>
      ∫ u in (0 : ℝ)..t, NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀) * B * g u := by
  have hcont_in : Continuous fun u : ℝ => NormedSpace.exp (((u : ℝ) : ℂ) • H₀) * B * g u :=
    ((continuous_exp_smul_linear H₀ continuous_id).mul continuous_const).mul hg
  have hrew : (fun t : ℝ =>
        ∫ u in (0 : ℝ)..t, NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀) * B * g u) =
      fun t : ℝ => NormedSpace.exp (((-t : ℝ) : ℂ) • H₀) *
        ∫ u in (0 : ℝ)..t, NormedSpace.exp (((u : ℝ) : ℂ) • H₀) * B * g u := funext fun t => by
    let L : 𝔸 →L[ℝ] 𝔸 := ContinuousLinearMap.mul ℝ 𝔸 (NormedSpace.exp (((-t : ℝ) : ℂ) • H₀))
    change _ = L (∫ u in (0 : ℝ)..t, NormedSpace.exp (((u : ℝ) : ℂ) • H₀) * B * g u)
    rw [← L.intervalIntegral_comp_comm (hcont_in.intervalIntegrable (μ :=
      MeasureTheory.volume) 0 t)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    change NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀) * B * g u =
      NormedSpace.exp (((-t : ℝ) : ℂ) • H₀) * (NormedSpace.exp (((u : ℝ) : ℂ) • H₀) * B * g u)
    have hsplit : NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀) =
        NormedSpace.exp (((-t : ℝ) : ℂ) • H₀) * NormedSpace.exp (((u : ℝ) : ℂ) • H₀) := by
      rw [← exp_add_comm_banach (((Commute.refl H₀).smul_left _).smul_right _), ← add_smul]
      congr 2; push_cast; ring
    rw [hsplit, mul_assoc, mul_assoc, mul_assoc]
  rw [hrew]
  exact (continuous_exp_smul_linear H₀ continuous_neg).mul (intervalIntegral.continuous_primitive
    (fun a b => hcont_in.intervalIntegrable (μ := MeasureTheory.volume) a b) 0)
private lemma continuous_dysonAtom (H₀ : 𝔸) :
    ∀ (k : ℕ) (B : Fin k → 𝔸), Continuous (dysonAtom H₀ k B)
  | 0, _ => by simpa only [dysonAtom, Complex.ofReal_neg] using
      continuous_exp_smul_linear H₀ continuous_neg
  | k + 1, B => (continuous_duhamel_integral H₀ (B 0)
      (continuous_dysonAtom H₀ k (fun i => B i.succ))).neg
private lemma continuous_dysonRem (H₀ V : 𝔸) : ∀ (N : ℕ), Continuous (dysonRem H₀ V N)
  | 0 => by simpa only [dysonRem, Complex.ofReal_neg] using
      continuous_exp_smul_linear (H₀ + V) continuous_neg
  | N + 1 => (continuous_duhamel_integral H₀ V (continuous_dysonRem H₀ V N)).neg
private lemma dysonRem_eq_atom_add_succ (H₀ V : 𝔸) : ∀ (N : ℕ) (t : ℝ),
    dysonRem H₀ V N t = dysonAtom H₀ N (fun _ => V) t + dysonRem H₀ V (N + 1) t
  | 0, t => by
    simp only [dysonRem, dysonAtom]
    simpa only [Complex.ofReal_neg, sub_eq_add_neg] using duhamel_one_step H₀ V t
  | N + 1, t => by
    change -(∫ u in (0 : ℝ)..t, NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀) * V *
        dysonRem H₀ V N u) =
      -(∫ u in (0 : ℝ)..t, NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀) * V *
        dysonAtom H₀ N (fun _ => V) u) +
      -(∫ u in (0 : ℝ)..t, NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀) * V *
        dysonRem H₀ V (N + 1) u)
    have hcE := continuous_exp_smul_linear H₀ (g := fun u => -(t - u))
      (continuous_const.sub continuous_id).neg
    have h1 := ((hcE.mul (continuous_const (y := V))).mul (continuous_dysonAtom H₀ N
      (fun _ => V))).intervalIntegrable (μ := MeasureTheory.volume) 0 t
    have h2 := ((hcE.mul (continuous_const (y := V))).mul
      (continuous_dysonRem H₀ V (N + 1))).intervalIntegrable (μ := MeasureTheory.volume) 0 t
    rw [← neg_add]; congr 1
    refine (intervalIntegral.integral_congr fun u _ => ?_).trans
      (intervalIntegral.integral_add
        (f := fun u => NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀) * V *
          dysonAtom H₀ N (fun _ => V) u)
        (g := fun u => NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀) * V *
          dysonRem H₀ V (N + 1) u) h1 h2)
    rw [dysonRem_eq_atom_add_succ H₀ V N u, mul_add]
private lemma exp_eq_sum_dysonAtom_add_rem (H₀ V : 𝔸) (N : ℕ) (t : ℝ) :
    NormedSpace.exp ((-t : ℂ) • (H₀ + V)) =
      (∑ k ∈ Finset.range N, dysonAtom H₀ k (fun _ => V) t) + dysonRem H₀ V N t := by
  induction N with
  | zero => simp [dysonRem]
  | succ N ih => rw [ih, dysonRem_eq_atom_add_succ H₀ V N t, Finset.sum_range_succ, add_assoc]
omit [CompleteSpace 𝔸] in
private lemma norm_duhamel_step_le {H₀ B : 𝔸}
    (hE₀ : ∀ {s : ℝ}, 0 ≤ s → ‖NormedSpace.exp ((-s : ℂ) • H₀)‖ ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) (hB : ‖B‖ ≤ M) {g : ℝ → 𝔸} {k : ℕ}
    (hg : ∀ {u : ℝ}, 0 ≤ u → ‖g u‖ ≤ (u * M) ^ k / (k.factorial : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    ‖-(∫ u in (0 : ℝ)..t, NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀) * B * g u)‖ ≤
      (t * M) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  rw [norm_neg]
  have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) t,
      ‖NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀) * B * g u‖ ≤
        (M ^ (k + 1) / (k.factorial : ℝ)) * u ^ k := fun u hu => by
    have h1 : ‖NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀)‖ ≤ 1 := by
      simpa only [Complex.ofReal_neg] using hE₀ (sub_nonneg.mpr hu.2)
    have h3 := hg hu.1.le
    calc ‖NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀) * B * g u‖
        ≤ (‖NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀)‖ * ‖B‖) * ‖g u‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (1 * M) * ((u * M) ^ k / (k.factorial : ℝ)) := by gcongr
      _ = (M ^ (k + 1) / (k.factorial : ℝ)) * u ^ k := by rw [one_mul, mul_pow, pow_succ]; ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le ht (Filter.Eventually.of_forall hbound)
    ((continuous_const.mul (continuous_pow k)).intervalIntegrable (μ := MeasureTheory.volume) 0 t)
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
    sub_zero] at hle
  refine hle.trans_eq ?_
  rw [mul_pow, Nat.factorial_succ, Nat.cast_mul]; field_simp; push_cast; ring
omit [CompleteSpace 𝔸] in
private lemma norm_dysonAtom_le {H₀ : 𝔸}
    (hE₀ : ∀ {s : ℝ}, 0 ≤ s → ‖NormedSpace.exp ((-s : ℂ) • H₀)‖ ≤ 1) {M : ℝ} (hM : 0 ≤ M) :
    ∀ (k : ℕ) (B : Fin k → 𝔸), (∀ i, ‖B i‖ ≤ M) →
      ∀ {t : ℝ}, 0 ≤ t → ‖dysonAtom H₀ k B t‖ ≤ (t * M) ^ k / (k.factorial : ℝ)
  | 0, _, _, _, ht => by
      simp only [dysonAtom, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; exact hE₀ ht
  | k + 1, B, hB, _, ht => norm_duhamel_step_le hE₀ hM (hB 0)
      (fun hu => norm_dysonAtom_le hE₀ hM k (fun i => B i.succ) (fun i => hB i.succ) hu) ht

omit [CompleteSpace 𝔸] in
private lemma norm_dysonRem_le {H₀ V : 𝔸}
    (hE₀ : ∀ {s : ℝ}, 0 ≤ s → ‖NormedSpace.exp ((-s : ℂ) • H₀)‖ ≤ 1)
    (hEV : ∀ {s : ℝ}, 0 ≤ s → ‖NormedSpace.exp ((-s : ℂ) • (H₀ + V))‖ ≤ 1) :
    ∀ (N : ℕ) {t : ℝ}, 0 ≤ t → ‖dysonRem H₀ V N t‖ ≤ (t * ‖V‖) ^ N / (N.factorial : ℝ)
  | 0, _, ht => by
      simp only [dysonRem, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; exact hEV ht
  | N + 1, _, ht => norm_duhamel_step_le hE₀ (norm_nonneg V) le_rfl
      (fun hu => norm_dysonRem_le hE₀ hEV N hu) ht

private lemma dysonAtom_sum_eq {ι : Type*} [DecidableEq ι] (H₀ : 𝔸) (J : ι → 𝔸)
    {U W : Finset ι} (hWU : W ⊆ U) : ∀ (k : ℕ) (t : ℝ),
    dysonAtom H₀ k (fun _ => ∑ x ∈ W, J x) t =
      ∑ f ∈ (Finset.univ : Finset (Fin k → U)).filter (fun f => ∀ i, (f i).1 ∈ W),
        dysonAtom H₀ k (fun i => J (f i).1) t
  | 0, t => by
    rw [show ((Finset.univ : Finset (Fin 0 → U)).filter (fun f => ∀ i, (f i).1 ∈ W)) =
        {Fin.elim0} by ext f; simp [funext_iff], Finset.sum_singleton]; rfl
  | k + 1, t => by
    simp only [dysonAtom]
    have hstep : ∀ u : ℝ, NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀) * (∑ x ∈ W, J x) *
          dysonAtom H₀ k (fun _ => ∑ x ∈ W, J x) u =
        ∑ f ∈ (Finset.univ : Finset (Fin (k + 1) → U)).filter (fun f => ∀ i, (f i).1 ∈ W),
          NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀) * J (f 0).1 *
            dysonAtom H₀ k (fun i => J (f i.succ).1) u := fun u => by
      rw [dysonAtom_sum_eq H₀ J hWU k u, show NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀) *
          (∑ x ∈ W, J x) * (∑ g ∈ (Finset.univ : Finset (Fin k → U)).filter
            (fun g => ∀ i, (g i).1 ∈ W), dysonAtom H₀ k (fun i => J (g i).1) u) =
          ∑ x ∈ W, ∑ g ∈ (Finset.univ : Finset (Fin k → U)).filter (fun g => ∀ i, (g i).1 ∈ W),
            NormedSpace.exp (((-(t - u) : ℝ) : ℂ) • H₀) * J x *
              dysonAtom H₀ k (fun i => J (g i).1) u by
          rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_comm,
        ← Finset.sum_product']
      refine Finset.sum_bij (fun p hp => Fin.cons (⟨p.1, hWU (Finset.mem_product.mp hp).1⟩ : U) p.2)
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
          Fin.cases (by simpa using (Finset.mem_product.mp hp).1)
            (fun j => by simpa using (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2 j) i⟩)
        (fun _ _ _ _ heq => by
          ext i
          · simpa using congrArg Subtype.val (congrFun heq 0)
          · simpa using congrArg Subtype.val (congrFun heq i.succ))
        (fun f hf => ⟨((f 0).1, fun j => f j.succ), Finset.mem_product.mpr
          ⟨(Finset.mem_filter.mp hf).2 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j =>
            (Finset.mem_filter.mp hf).2 j.succ⟩⟩, funext fun i => Fin.cases rfl (fun _ => rfl) i⟩)
        (fun _ _ => by simp only [Fin.cons_zero, Fin.cons_succ])
    have hcE := continuous_exp_smul_linear H₀ (g := fun u => -(t - u))
      (continuous_const.sub continuous_id).neg
    rw [intervalIntegral.integral_congr fun u _ => hstep u, intervalIntegral.integral_finsetSum,
      ← Finset.sum_neg_distrib]
    intro f _
    exact ((hcE.mul continuous_const).mul
      (continuous_dysonAtom H₀ k (fun i => J (f i.succ).1))).intervalIntegrable
      (μ := MeasureTheory.volume) 0 t

private lemma mobius_sum_filter_surjective {ι R M : Type*} [DecidableEq ι] [CommRing R]
    [AddCommGroup M] [Module R M] (U : Finset ι) (k : ℕ) (g : (Fin k → U) → M) :
    (∑ W ∈ U.powerset, ((-1 : R) ^ (U.card - W.card)) •
        ∑ f ∈ (Finset.univ : Finset (Fin k → U)).filter (fun f => ∀ i, (f i).1 ∈ W), g f) =
      ∑ f ∈ (Finset.univ : Finset (Fin k → U)).filter Function.Surjective, g f := by
  have hswap : (∑ W ∈ U.powerset, ((-1 : R) ^ (U.card - W.card)) •
        ∑ f ∈ (Finset.univ : Finset (Fin k → U)).filter (fun f => ∀ i, (f i).1 ∈ W), g f) =
      ∑ f : Fin k → U, (∑ W ∈ U.powerset.filter (fun W => Finset.univ.image (fun i => (f i).1) ⊆ W),
          (-1 : R) ^ (U.card - W.card)) • g f := by
    calc _ = ∑ W ∈ U.powerset, ∑ f : Fin k → U,
            if Finset.univ.image (fun i => (f i).1) ⊆ W then
              ((-1 : R) ^ (U.card - W.card)) • g f else 0 :=
          Finset.sum_congr rfl fun W _ => by
            rw [Finset.smul_sum,
              ← Finset.sum_filter]; congr 1; ext f; simp [Finset.image_subset_iff]
      _ = ∑ f : Fin k → U, ∑ W ∈ U.powerset, if Finset.univ.image (fun i => (f i).1) ⊆ W then
            ((-1 : R) ^ (U.card - W.card)) • g f else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun f _ => by rw [← Finset.sum_filter, Finset.sum_smul]
  rw [hswap]
  have hterm : ∀ f : Fin k → U,
      (∑ W ∈ U.powerset.filter (fun W => Finset.univ.image (fun i => (f i).1) ⊆ W),
        (-1 : R) ^ (U.card - W.card)) • g f = if Function.Surjective f then g f else 0 :=
          fun f => by
    have himg_sub : Finset.univ.image (fun i : Fin k => (f i).1) ⊆ U := fun _ hx => by
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (f i).2
    rw [sum_powerset_filter_neg_one_pow U _ himg_sub]
    have hiff : Finset.univ.image (fun i : Fin k => (f i).1) = U ↔ Function.Surjective f :=
      ⟨fun heq u => by
         have hu : u.1 ∈ Finset.univ.image (fun i : Fin k => (f i).1) := heq.symm ▸ u.2
         rcases Finset.mem_image.mp hu with ⟨i, _, hi⟩; exact ⟨i, Subtype.ext hi⟩,
       fun hsurj => himg_sub.antisymm fun x hx => by
         rcases hsurj ⟨x, hx⟩ with ⟨i, hi⟩
         exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩⟩
    by_cases hs : Function.Surjective f
    · rw [ite_eq_left_iff.mpr (fun h => absurd (hiff.mpr hs) h),
        ite_eq_left_iff.mpr (fun h => absurd hs h), one_smul]
    · rw [ite_eq_right_iff.mpr (fun h => absurd (hiff.mp h) hs),
        ite_eq_right_iff.mpr (fun h => absurd h hs), zero_smul]
  simp_rw [hterm]; rw [← Finset.sum_filter]
private lemma tendsto_finset_sum' {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {a : ι → E}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
private lemma norm_mobius_exp_le {ι : Type*} {H₀ : 𝔸}
    (hE₀ : ∀ {s : ℝ}, 0 ≤ s → ‖NormedSpace.exp ((-s : ℂ) • H₀)‖ ≤ 1)
    {U : Finset ι} {J : ι → 𝔸} {M : ℝ} (hM : 0 ≤ M) (hJ : ∀ x ∈ U, ‖J x‖ ≤ M)
    (hEW : ∀ W ⊆ U, ∀ {s : ℝ}, 0 ≤ s → ‖NormedSpace.exp ((-s : ℂ) • (H₀ + ∑ x ∈ W, J x))‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖∑ W ∈ U.powerset, ((-1 : ℂ) ^ (U.card - W.card)) •
        NormedSpace.exp ((-t : ℂ) • (H₀ + ∑ x ∈ W, J x))‖ ≤
      (Real.exp (t * M) - 1) ^ U.card := by
  classical
  let S : ℕ → 𝔸 := fun N => ∑ k ∈ Finset.range N, ∑ W ∈ U.powerset,
    ((-1 : ℂ) ^ (U.card - W.card)) • dysonAtom H₀ k (fun _ => ∑ x ∈ W, J x) t
  let R : ℕ → ℝ := fun N => ∑ W ∈ U.powerset, (-1 : ℝ) ^ (U.card - W.card) *
    ∑ k ∈ Finset.range N, (t * M * (W.card : ℝ)) ^ k / (k.factorial : ℝ)
  have hS_le_R : ∀ N : ℕ, ‖S N‖ ≤ R N := fun N => by
    calc ‖S N‖
        ≤ ∑ k ∈ Finset.range N, ‖∑ W ∈ U.powerset, ((-1 : ℂ) ^ (U.card - W.card)) •
            dysonAtom H₀ k (fun _ => ∑ x ∈ W, J x) t‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, (((Finset.univ : Finset (Fin k → U)).filter
            Function.Surjective).card : ℝ) * ((t * M) ^ k / (k.factorial : ℝ)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [show (∑ W ∈ U.powerset, ((-1 : ℂ) ^ (U.card - W.card)) •
                dysonAtom H₀ k (fun _ => ∑ x ∈ W, J x) t) =
              ∑ f ∈ (Finset.univ : Finset (Fin k → U)).filter Function.Surjective,
                dysonAtom H₀ k (fun i => J (f i).1) t by
            rw [Finset.sum_congr rfl fun W hW => by
              rw [dysonAtom_sum_eq H₀ J (Finset.mem_powerset.mp hW) k t]]
            exact mobius_sum_filter_surjective U k (fun f => dysonAtom H₀ k (fun i => J (f i).1) t)]
          calc _ ≤ ∑ f ∈ (Finset.univ : Finset (Fin k → U)).filter Function.Surjective,
                  ‖dysonAtom H₀ k (fun i => J (f i).1) t‖ := norm_sum_le _ _
            _ ≤ ∑ _f ∈ (Finset.univ : Finset (Fin k → U)).filter Function.Surjective,
                  (t * M) ^ k / (k.factorial : ℝ) := Finset.sum_le_sum fun f _ =>
                  norm_dysonAtom_le hE₀ hM k (fun i => J (f i).1) (fun i => hJ (f i).1 (f i).2) ht
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = R N := by
          have hsurj : ∀ k : ℕ,
              (((Finset.univ : Finset (Fin k → U)).filter Function.Surjective).card : ℝ) =
                ∑ W ∈ U.powerset, (-1 : ℝ) ^ (U.card - W.card) * (W.card : ℝ) ^ k := fun k => by
            have h1 := mobius_sum_filter_surjective (R := ℝ) (M := ℝ) U k (fun _ => (1 : ℝ))
            rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h1; rw [← h1]
            refine Finset.sum_congr rfl fun W hW => ?_
            rw [smul_eq_mul, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1
            have hbij : ((Finset.univ : Finset (Fin k → U)).filter
                (fun f => ∀ i, (f i).1 ∈ W)).card = Fintype.card (Fin k → W) :=
              Finset.card_bij (fun f hf i => ⟨(f i).1, (Finset.mem_filter.mp hf).2 i⟩)
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => funext fun i =>
                  Subtype.ext (congrArg (Subtype.val : ↥W → ι) (congrFun heq i)))
                (fun g _ => ⟨fun i => ⟨(g i).1, Finset.mem_powerset.mp hW (g i).2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (g i).2⟩, funext fun _ => rfl⟩)
            rw [hbij, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, Nat.cast_pow]
          simp_rw [hsurj, Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [mul_pow]; ring
  have hS_tend : Filter.Tendsto (fun N => ‖S N‖) Filter.atTop
      (nhds ‖∑ W ∈ U.powerset, ((-1 : ℂ) ^ (U.card - W.card)) •
        NormedSpace.exp ((-t : ℂ) • (H₀ + ∑ x ∈ W, J x))‖) := by
    refine Filter.Tendsto.norm ?_
    rw [show S = fun N => ∑ W ∈ U.powerset, ((-1 : ℂ) ^ (U.card - W.card)) •
        ∑ k ∈ Finset.range N, dysonAtom H₀ k (fun _ => ∑ x ∈ W, J x) t from funext fun N => by
      dsimp only [S]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => (Finset.smul_sum).symm]
    refine tendsto_finset_sum' U.powerset fun W hW => Filter.Tendsto.const_smul ?_ _
    let V := ∑ x ∈ W, J x
    have hrem : Filter.Tendsto (fun N => dysonRem H₀ V N t) Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (fun N => norm_dysonRem_le hE₀ (hEW W (Finset.mem_powerset.mp hW)) N ht) (by
          have hsum := (NormedSpace.expSeries_div_hasSum_exp (t * ‖V‖)).tendsto_sum_nat
          simpa only [Function.comp_apply, Finset.sum_range_succ, add_sub_cancel_left,
            sub_self] using (hsum.comp (Filter.tendsto_add_atTop_nat 1)).sub hsum))
    rw [show (fun N => ∑ k ∈ Finset.range N, dysonAtom H₀ k (fun _ => V) t) =
        fun N => NormedSpace.exp ((-t : ℂ) • (H₀ + V)) - dysonRem H₀ V N t from funext fun N =>
      eq_sub_of_add_eq (exp_eq_sum_dysonAtom_add_rem H₀ V N t).symm]
    simpa only [sub_zero] using tendsto_const_nhds.sub hrem
  have hR_tend : Filter.Tendsto R Filter.atTop (nhds ((Real.exp (t * M) - 1) ^ U.card)) := by
    rw [show (Real.exp (t * M) - 1) ^ U.card =
        ∑ W ∈ U.powerset, (-1 : ℝ) ^ (U.card - W.card) * Real.exp (t * M * (W.card : ℝ)) by
      rw [show (Real.exp (t * M) - 1) ^ U.card = ∏ _x ∈ U, (Real.exp (t * M) + (-1 : ℝ)) by
        rw [Finset.prod_const, sub_eq_add_neg], Finset.prod_add]
      refine Finset.sum_congr rfl fun W hW => ?_
      rw [Finset.prod_const, Finset.prod_const,
        Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hW), mul_comm, ← Real.exp_nat_mul]
      congr 2; ring]
    refine tendsto_finset_sum' U.powerset fun W _ => Filter.Tendsto.const_mul _ ?_
    have hsum := (NormedSpace.expSeries_div_hasSum_exp (t * M * (W.card : ℝ))).tendsto_sum_nat
    rwa [← Real.exp_eq_exp_ℝ] at hsum
  exact le_of_tendsto_of_tendsto' hS_tend hR_tend hS_le_R

end BanachDuhamel

private lemma posSemidef_localSite_h {D q R : ℕ} {Cint a : ℝ} {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) {Y : Finset Λ} {z : Λ} (hz : z ∈ Y) :
    (localEmbed (Finset.singleton_subset_iff.mpr hz)
      (onSiteSingletonOp sys.h {z} (Finset.card_singleton z))).PosSemidef := by
  rw [localEmbed_def, ← Matrix.posSemidef_submatrix_equiv
    (configurationEquiv (Finset.singleton_subset_iff.mpr hz)).symm, submatrix_inclusion]
  exact ((sys.h_posSemidef _).submatrix _).kronecker Matrix.PosSemidef.one
private lemma sum_ball_le_kappaR_mul {D R : ℕ} {Λ : Finset (Fin D → ℤ)}
    {Y W : Finset Λ} (hWY : bulkSupp Λ R W ⊆ Y) {qz : Λ → ℝ} (hqz : ∀ z, 0 ≤ qz z) :
    (∑ x ∈ W, ∑ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x, qz z) ≤
      (kappaR Λ R : ℝ) * ∑ z ∈ Y, qz z := by
  have hstep : ∀ x ∈ W, (∑ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x, qz z) =
      ∑ z ∈ Y, if z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x then qz z else 0 :=
    fun x hx => by
      rw [← Finset.sum_filter]; congr 1; ext z; simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨(graphBall_subset_bulkSupp Λ R hx).trans hWY h, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hqz z)
  have hsub : (W.filter fun x => z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x) ⊆
      graphBall (latticeInducedGraph Λ) (R : ℝ) z := fun x hx => by
    have hxz := (Finset.mem_filter.mp hx).2
    rw [QuantumSpin.mem_graphBall_iff] at hxz ⊢; rwa [SimpleGraph.dist_comm]
  exact Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (Finset.le_sup
    (f := fun y : Λ => (graphBall (latticeInducedGraph Λ) (R : ℝ) y).card) (Finset.mem_univ z)))
private lemma im_dotProduct_mulVec_of_isHermitian {α : Type*} [Fintype α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) (ψ : α → ℂ) : (star ψ ⬝ᵥ (H *ᵥ ψ)).im = 0 := by
  have hconj : star (star ψ ⬝ᵥ (H *ᵥ ψ)) = star ψ ⬝ᵥ (H *ᵥ ψ) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show star (H j i) = H i j by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq i) j]; ring
  have him' := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him'; linarith
private lemma quad_partialHam_re_nonneg {D q R : ℕ} {Cint a : ℝ} {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) (hq : 2 ≤ q) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {Y W : Finset Λ} (hW_bulk : ∀ x ∈ W, IsLatticeBulkSite Λ R x) (hWY : bulkSupp Λ R W ⊆ Y)
    (ψ : (↥Y → Fin q) → ℂ) : 0 ≤ (star ψ ⬝ᵥ (partialHam sys Y W *ᵥ ψ)).re := by
  by_cases hW_empty : W = ∅
  · subst hW_empty
    simpa [partialHam, noninteractingLocalHam_def] using ((Matrix.posSemidef_sum Y.attach fun x _ =>
      posSemidef_localSite_h sys x.2).dotProduct_mulVec_nonneg ψ).1
  obtain ⟨x₀, _⟩ := Finset.nonempty_iff_ne_empty.mpr hW_empty
  have : Nonempty Λ := ⟨x₀⟩
  let Ψ := liftVecToUniv hq Y ψ
  let Jx : Λ → LocalAlg (Fin q) Y := fun x =>
    if hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x ⊆ Y then localEmbed hBx (sys.j x) else 0
  let qz : Λ → ℝ := fun z => if hz : z ∈ Y then
    (star ψ ⬝ᵥ ((localEmbed (Finset.singleton_subset_iff.mpr hz)
      (onSiteSingletonOp sys.h {z} (Finset.card_singleton z))) *ᵥ ψ)).re else 0
  have hqz_nn : ∀ z, 0 ≤ qz z := fun z => by
    dsimp only [qz]; by_cases hz : z ∈ Y
    · simp only [hz, ↓reduceDIte]
      exact ((posSemidef_localSite_h sys hz).dotProduct_mulVec_nonneg ψ).1
    · rw [dite_eq_right_iff.mpr (fun h => absurd h hz)]
  have hHnon_re : (star ψ ⬝ᵥ (noninteractingLocalHam sys.h Y *ᵥ ψ)).re = ∑ z ∈ Y, qz z := by
    rw [noninteractingLocalHam_def]
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, ← Finset.sum_attach Y qz]
    exact Finset.sum_congr rfl fun z _ => by dsimp only [qz]; simp [z.2]
  have hκ_pos : (0 : ℝ) < (kappaR Λ R : ℝ) := Nat.cast_pos.mpr (one_le_kappaR R)
  have hterm : ∀ x ∈ W, ‖star ψ ⬝ᵥ (Jx x *ᵥ ψ)‖ ≤
      (a / (kappaR Λ R : ℝ)) * ∑ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x, qz z := by
    intro x hx; have hBx := (graphBall_subset_bulkSupp Λ R hx).trans hWY
    simp only [Jx, hBx, ↓reduceDIte]
    rw [← dotProduct_mulVec_localEmbed_liftVec hq hBx (sys.j x) ψ]
    refine (sys.form_bound x (hW_bulk x hx) Ψ).trans
      (mul_le_mul_of_nonneg_left ?_ (div_nonneg ha.1.le hκ_pos.le))
    rw [Matrix.sum_mulVec, dotProduct_sum]
    have hz_eq : ∀ z ∈ (graphBall (latticeInducedGraph Λ) (R : ℝ) x).attach,
        star Ψ ⬝ᵥ ((localEmbed (Finset.singleton_subset_iff.mpr (Finset.mem_univ z.1))
          (onSiteSingletonOp sys.h {z.1} (Finset.card_singleton z.1))) *ᵥ Ψ) =
        ((qz z.1 : ℝ) : ℂ) := fun z _ => by
      have hzY : z.1 ∈ Y := hBx z.2; dsimp only [qz]; simp only [hzY, ↓reduceDIte]
      rw [dotProduct_mulVec_localEmbed_liftVec hq (Finset.singleton_subset_iff.mpr hzY)]
      exact Complex.ext rfl (Complex.nonneg_iff.mp
        ((posSemidef_localSite_h sys hzY).dotProduct_mulVec_nonneg ψ)).2.symm
    rw [Finset.sum_congr rfl hz_eq, ← Complex.ofReal_sum, Finset.sum_attach, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun z _ => hqz_nn z)]
  have hV_bound : ‖star ψ ⬝ᵥ ((∑ x ∈ W, Jx x) *ᵥ ψ)‖ ≤
      a * (star ψ ⬝ᵥ (noninteractingLocalHam sys.h Y *ᵥ ψ)).re := by
    rw [Matrix.sum_mulVec, dotProduct_sum]
    calc _ ≤ ∑ x ∈ W, ‖star ψ ⬝ᵥ (Jx x *ᵥ ψ)‖ := norm_sum_le _ _
      _ ≤ (a / (kappaR Λ R : ℝ)) *
            ∑ x ∈ W, ∑ z ∈ graphBall (latticeInducedGraph Λ) (R : ℝ) x, qz z := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (a / (kappaR Λ R : ℝ)) * ((kappaR Λ R : ℝ) * ∑ z ∈ Y, qz z) :=
          mul_le_mul_of_nonneg_left (sum_ball_le_kappaR_mul hWY hqz_nn)
            (div_nonneg ha.1.le hκ_pos.le)
      _ = a * (star ψ ⬝ᵥ (noninteractingLocalHam sys.h Y *ᵥ ψ)).re := by
          rw [hHnon_re]; field_simp [hκ_pos.ne']
  rw [show partialHam sys Y W = noninteractingLocalHam sys.h Y + ∑ x ∈ W, Jx x from rfl,
    Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  have hre_V := neg_le_of_abs_le (Complex.abs_re_le_norm (star ψ ⬝ᵥ ((∑ x ∈ W, Jx x) *ᵥ ψ)))
  have hnon_nn : 0 ≤ (star ψ ⬝ᵥ (noninteractingLocalHam sys.h Y *ᵥ ψ)).re := by
    rw [hHnon_re]; exact Finset.sum_nonneg fun z _ => hqz_nn z
  nlinarith [ha.2]

private lemma posSemidef_partialHam {D q R : ℕ} {Cint a : ℝ} {Λ : Finset (Fin D → ℤ)}
    (sys : WeaklyInteractingSystem D q R Cint a Λ) (hq : 2 ≤ q) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {Y W : Finset Λ} (hW_bulk : ∀ x ∈ W, IsLatticeBulkSite Λ R x) (hWY : bulkSupp Λ R W ⊆ Y) :
    (partialHam sys Y W).PosSemidef := by
  have hHnon_psd : (noninteractingLocalHam sys.h Y).PosSemidef :=
    Matrix.posSemidef_sum Y.attach fun x _ => posSemidef_localSite_h sys x.2
  have hpart_herm : (partialHam sys Y W).IsHermitian := by
    rw [partialHam, isHermitian_iff_isSelfAdjoint]
    refine hHnon_psd.isHermitian.isSelfAdjoint.add (isSelfAdjoint_sum _ fun x _ => ?_)
    by_cases hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x ⊆ Y
    · simp only [hBx, ↓reduceDIte]; exact (sys.j_herm x).isSelfAdjoint.map _
    · rw [dite_eq_right_iff.mpr (fun h => absurd h hBx)]
      exact Matrix.isHermitian_zero.isSelfAdjoint
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hpart_herm fun ψ => ?_
  rw [Complex.nonneg_iff]
  exact ⟨quad_partialHam_re_nonneg sys hq ha hW_bulk hWY ψ,
    (im_dotProduct_mulVec_of_isHermitian hpart_herm ψ).symm⟩
/-- Single-slice Duhamel/Möbius cluster bound:
`‖sliceDelta sys τ U‖ ≤ (e^{τ a Cint} - 1)^{|U|}` for all bulk cluster sets `U` and `τ ≥ 0`. -/
theorem norm_sliceDelta_le {D q R : ℕ} {Cint a : ℝ}
    (hq : 2 ≤ q) (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hCint : 0 ≤ Cint)
    {Λ : Finset (Fin D → ℤ)} (sys : WeaklyInteractingSystem D q R Cint a Λ)
    {τ : ℝ} (hτ : 0 ≤ τ) {U : Finset Λ} (hU : U ⊆ bulkSites Λ R Finset.univ) :
    ‖sliceDelta sys τ U‖ ≤ (Real.exp (τ * a * Cint) - 1) ^ U.card := by
  let Y := bulkSupp Λ R U
  let H₀ : LocalAlg (Fin q) Y := noninteractingLocalHam sys.h Y
  let J : Λ → LocalAlg (Fin q) Y := fun x =>
    if hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x ⊆ Y then localEmbed hBx (sys.j x) else 0
  have hH₀ : H₀.PosSemidef := by
    simpa [partialHam, H₀] using posSemidef_partialHam sys hq ha (Y := Y) (W := ∅) (by simp)
      (by simp)
  have hU_bulk : ∀ x ∈ U, IsLatticeBulkSite Λ R x := fun x hx =>
    ((mem_bulkSites_iff Λ R Finset.univ x).mp (hU hx)).2.1
  have hJ : ∀ x ∈ U, ‖J x‖ ≤ a * Cint := fun x hx => by
    have hBx : graphBall (latticeInducedGraph Λ) (R : ℝ) x ⊆ Y := graphBall_subset_bulkSupp Λ R hx
    rw [show J x = localEmbed hBx (sys.j x) by dsimp only [J]; simp only [hBx, ↓reduceDIte]]
    exact (norm_localEmbed_le hBx (sys.j x)).trans (sys.norm_j_le_mul hq ha.1.le x (hU_bulk x hx))
  have hEW : ∀ W ⊆ U, ∀ {s : ℝ}, 0 ≤ s →
      ‖NormedSpace.exp ((-s : ℂ) • (H₀ + ∑ x ∈ W, J x))‖ ≤ 1 := fun W hWU _ hs =>
    norm_exp_neg_smul_le_one_of_posSemidef
      (posSemidef_partialHam sys hq ha (fun x hx => hU_bulk x (hWU hx)) (bulkSupp_mono Λ R hWU)) hs
  simpa only [sliceDelta, partialHam, Y, H₀, J, mul_assoc] using norm_mobius_exp_le
    (norm_exp_neg_smul_le_one_of_posSemidef hH₀) (mul_nonneg ha.1.le hCint) hJ hEW hτ
end DuhamelBound
end Papers.arxiv_2610_25249
