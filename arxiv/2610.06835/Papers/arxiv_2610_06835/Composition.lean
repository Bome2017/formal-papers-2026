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

public import Papers.arxiv_2610_06835.CompositionLifting
public import Papers.arxiv_2610_06835.RelaxedAdversaryBounds

/-!
# Composition Theorems for Adversary Measures and Query Complexity (Section 7)

This file formalizes the main composition theorems of Section 7 of
*Distributional Quantum Query Complexity* (Ben-David & Ebtehaj, arXiv:2610.06835):

- `composition_adversary_bounds` (`prop:composition-adversary-bounds`):
  `Adv_ε^η(f ∘ g) ≥ Adv_ε^μ(f) · sfAdv^{(ν₀, ν₁)}(g)` and
  `rAdv_δ^η(f ∘ g) ≥ rAdv_δ^μ(f) · sfAdv^{(ν₀, ν₁)}(g)`.
- `triv_radv_certificate` (`lem:triv-radv-certificate`): `rAdv_ε^{(1/2, 1/2)}(TRIV_n) = 1 - ε`.
- `composition_triv_tightness` (`prop:composition-triv-tightness`):
  `sfAdv^{(ν₀, ν₁)}(g) = lim_{k → ∞} rAdv_ε^{η_k}(TRIV_k ∘ g^{⊗ k}) / (1 - ε)`.
- `composition_adversary` (`thm:composition-adversary`): combined statement of all three parts.
- `composition_distributional_query` (`thm:composition-distributional-query`): distributional
  quantum query complexity composition lower bound and asymptotic tightness on `TRIV_k ∘ g^{⊗ k}`.
-/

open scoped Matrix MatrixOrder ComplexOrder BigOperators
open Matrix Cslib.Quantum

namespace Papers.arxiv_2610_06835

public section

/-! ### Adversary composition bounds (`prop:composition-adversary-bounds`) -/

section CompositionBounds

variable {Dom_f Dom_g ι_g Ω : Type*} {n : ℕ}
variable [Fintype Dom_f] [DecidableEq Dom_f] [Fintype Dom_g] [DecidableEq Dom_g]

/-- Helper: lifting a query adversary matrix `Γ_f ∈ queryAdvSet inp_f` via a real symmetric
`sfAdv` certificate `Γ_g` and scaling by `1 / filtSup Γ_g` yields a matrix in
`queryAdvSet (compInp inp_f inp_g g)`. -/
private lemma compLift_scaled_mem_queryAdvSet
    {inp_f : Dom_f → Fin n → Bool} (hinj_f : Function.Injective inp_f)
    {inp_g : Dom_g → ι_g → Bool} {g : Dom_g → Bool}
    {Γ_g : Matrix Dom_g Dom_g ℂ} (hΓg_herm : Γ_g.IsHermitian)
    (_hΓg_real : ∀ a b : Dom_g, (Γ_g a b).im = 0)
    (hΓg_op : opNorm Γ_g ≤ 1) (hΓg_dis : Γ_g ⊙ funcDisagreeMat g = Γ_g)
    {M : ℝ} (hM_pos : 0 < M)
    (hM_ge : ∀ j : ι_g, opNorm (Γ_g ⊙ disagreeMat inp_g j) ≤ M)
    {Γ_f : Matrix Dom_f Dom_f ℂ} (hΓf : Γ_f ∈ queryAdvSet inp_f) :
    (((1 / M : ℝ) : ℂ)) • compLift hinj_f Γ_g Γ_f ∈ queryAdvSet (compInp inp_f inp_g g) := by
  let Λ : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ :=
    (((1 / M : ℝ) : ℂ)) • compLift hinj_f Γ_g Γ_f
  refine ⟨?_, ?_, ?_⟩
  · have hT_herm : (compTensorGamma inp_f g Γ_g).IsHermitian :=
      (compTensorGamma_posSemidef inp_f g hΓg_herm hΓg_op).isHermitian
    have hL_herm : (compLift hinj_f (g := g) Γ_g Γ_f).IsHermitian := by
      rw [compLift_def]
      ext x y
      have h1 := congr_fun (congr_fun (Matrix.isHermitian_conjTranspose_mul_mul (compG hinj_f)
        hΓf.1).eq x) y
      have h2 := congr_fun (congr_fun hT_herm.eq x) y
      simp only [Matrix.conjTranspose_apply, Matrix.hadamard_apply, star_mul'] at h1 h2 ⊢
      rw [h1, h2]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hL_herm.eq]
  · intro x
    have hdiag0 : Γ_f ⊙ (1 : Matrix Dom_f Dom_f ℂ) = 0 := by
      ext z w; simp only [Matrix.hadamard_apply, Matrix.one_apply, Matrix.zero_apply]
      by_cases h : z = w
      · subst h; simp [hΓf.2.1 z]
      · simp [h]
    have hL0 := compLift_hadamard_one hinj_f hΓg_dis Γ_f
    rw [hdiag0, show compLift hinj_f (g := g) Γ_g 0 = 0 by rw [compLift_def]; simp] at hL0
    have hx0 := congr_fun (congr_fun hL0.symm x) x
    simp only [Matrix.hadamard_apply, Matrix.one_apply_eq, mul_one, Matrix.zero_apply] at hx0
    simp [hx0]
  · rintro ⟨i, j⟩
    have hsm : Λ ⊙ disagreeMat (compInp inp_f inp_g g) (i, j) =
        (((1 / M : ℝ) : ℂ)) •
          (compLift hinj_f Γ_g Γ_f ⊙ disagreeMat (compInp inp_f inp_g g) (i, j)) := by
      ext x y; simp only [Λ, Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsm, opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hfilt := composition_filtered_norms hinj_f (inp_g := inp_g) hΓg_herm hΓg_op hΓg_dis
      hΓf.1 i j
    have h1 : opNorm (Γ_f ⊙ disagreeMat inp_f i) * opNorm (Γ_g ⊙ disagreeMat inp_g j) ≤ 1 * M :=
      mul_le_mul (hΓf.2.2 i) (hM_ge j) (opNorm_nonneg _) zero_le_one
    calc (1 / M) * opNorm (compLift hinj_f Γ_g Γ_f ⊙ disagreeMat (compInp inp_f inp_g g) (i, j))
        ≤ (1 / M) * (opNorm (Γ_f ⊙ disagreeMat inp_f i) * opNorm (Γ_g ⊙ disagreeMat inp_g j)) :=
          mul_le_mul_of_nonneg_left hfilt (by positivity)
      _ ≤ (1 / M) * (1 * M) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := by rw [one_mul]; exact one_div_mul_cancel (ne_of_gt hM_pos)

/-- Proposition 7.8, part 1 (`prop:composition-adversary-bounds`, `Adv` bound):
`Adv_ε^μ(f) · sfAdv^{(ν₀, ν₁)}(g) ≤ Adv_ε^η(f ∘ g)` for any search problem `f`. -/
theorem composition_adversary_adv [Fintype Ω]
    {inp_f : Dom_f → Fin n → Bool} (hinj_f : Function.Injective inp_f)
    {inp_g : Dom_g → ι_g → Bool} (hinj_g : Function.Injective inp_g)
    (f : Dom_f → Set Ω) (g : Dom_g → Bool)
    {μ : Dom_f → ℝ} (hμ : IsProbDist μ)
    {ν₀ ν₁ : Dom_g → ℝ} (hν₀ : IsProbDist ν₀) (hν₁ : IsProbDist ν₁)
    (hsupp₀ : ∀ a, g a ≠ false → ν₀ a = 0) (hsupp₁ : ∀ a, g a ≠ true → ν₁ a = 0)
    {ε : ℝ}
    (hne_comp : (validGramSet (fun x : CompDom inp_f g => f (compProj hinj_f x))
      (compDist hinj_f μ ν₀ ν₁) ε).Nonempty) :
    distAdv inp_f f μ ε * sfAdv inp_g g ν₀ ν₁ ≤
      distAdv (compInp inp_f inp_g g)
        (fun x : CompDom inp_f g => f (compProj hinj_f x))
        (compDist hinj_f μ ν₀ ν₁) ε := by
  let η := compDist hinj_f (g := g) μ ν₀ ν₁
  have hη : IsProbDist η := compDist_isProbDist hinj_f hμ hν₀ hν₁ hsupp₀ hsupp₁
  have hinj_c : Function.Injective (compInp inp_f inp_g g) := compInp_injective hinj_g g
  obtain ⟨_, _, _, Γ_g, hΓg_quot, hΓg_im, _, hM_pos, hM_eq⟩ :=
    dual_sfadv_hardness hinj_g g hν₀ hν₁ hsupp₀ hsupp₁
  let M : ℝ := sSup (Set.range fun j : ι_g => opNorm (Γ_g ⊙ disagreeMat inp_g j))
  have hM_ge : ∀ j : ι_g, opNorm (Γ_g ⊙ disagreeMat inp_g j) ≤ M := fun j => by
    refine le_csSup ⟨opNorm Γ_g, ?_⟩ ⟨j, rfl⟩
    rintro _ ⟨j', rfl⟩
    calc opNorm (Γ_g ⊙ disagreeMat inp_g j')
        ≤ gamma2 (disagreeMat inp_g j') * opNorm Γ_g := opNorm_hadamard_le_gamma2_mul_opNorm _ _
      _ ≤ 1 * opNorm Γ_g :=
          mul_le_mul_of_nonneg_right (gamma2_disagreeMat_le_one inp_g j') (opNorm_nonneg _)
      _ = opNorm Γ_g := one_mul _
  -- Show validGramSet f μ ε is nonempty via compAdj_preserves_validGram
  obtain ⟨Ψ₀, hΨ₀_mem, hΨ₀_eq⟩ := distAdv_attained hinj_c hη hne_comp
  obtain ⟨Ψ₀down, hΨ₀down_mem, hΨ₀down_eq⟩ :=
    compAdj_preserves_validGram hinj_f f hμ hν₀ hν₁ hsupp₀ hsupp₁
      hΓg_quot.1 hΓg_im (le_of_eq hΓg_quot.2.2.2) hΓg_quot.2.1 hΓg_quot.2.2.1 hΨ₀_mem
  have hne_f : (validGramSet f μ ε).Nonempty := ⟨Ψ₀down, hΨ₀down_mem⟩
  obtain ⟨_, _, ⟨Γ_f, hΓf_mem, hΓf_val⟩, _⟩ := adv_universal_hardness_cert hinj_f hμ hne_f
  let Λ : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ :=
    (((1 / M : ℝ) : ℂ)) • compLift hinj_f Γ_g Γ_f
  have hΛ_mem : Λ ∈ queryAdvSet (compInp inp_f inp_g g) :=
    compLift_scaled_mem_queryAdvSet hinj_f hΓg_quot.1 hΓg_im (le_of_eq hΓg_quot.2.2.2)
      hΓg_quot.2.1 hM_pos hM_ge hΓf_mem
  -- Lower bound distGamma2 η (J - Ψ₀) by hsInnerRe Λ ((J - Ψ₀) ⊙ |η⟩⟨η|)
  have hB_herm : (allOnes (CompDom inp_f g) - Ψ₀).IsHermitian :=
    allOnes_isHermitian.sub hΨ₀_mem.1.1.isHermitian
  have hB_diag : ∀ x : CompDom inp_f g, (allOnes (CompDom inp_f g) - Ψ₀) x x = 0 := fun x => by
    simp [allOnes_apply, hΨ₀_mem.1.2 x]
  obtain ⟨hL_comp, _, hL_eq, _⟩ := equiv_avg_gamma2_query hinj_c
  have hle_dg : hsInnerRe Λ ((allOnes (CompDom inp_f g) - Ψ₀) ⊙ distProj η) ≤
      distGamma2 η (allOnes (CompDom inp_f g) - Ψ₀) (disagreeMat (compInp inp_f inp_g g)) := by
    rw [(hL_eq η hη _ hB_herm hB_diag).1]
    have hcont : Continuous (fun Γ : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ =>
        hsInnerRe Γ ((allOnes (CompDom inp_f g) - Ψ₀) ⊙ distProj η)) := by
      have hEq : (fun Γ : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ =>
          hsInnerRe Γ ((allOnes (CompDom inp_f g) - Ψ₀) ⊙ distProj η)) = fun Γ =>
          (∑ x, ∑ y, star (Γ x y) * ((allOnes (CompDom inp_f g) - Ψ₀) ⊙ distProj η) x y).re := by
        ext Γ; simp [hsInnerRe_def, hsInner_eq_sum]
      rw [hEq]; fun_prop
    obtain ⟨Γ₁, _, hΓ₁_max⟩ :=
      hL_comp.exists_isMaxOn ⟨0, zero_mem_queryAdvSet _⟩ hcont.continuousOn
    exact le_csSup ⟨_, by rintro _ ⟨Γ, hΓ, rfl⟩; exact hΓ₁_max hΓ⟩ ⟨Λ, hΛ_mem, rfl⟩
  -- Rewrite via adjointness
  have hsub_adj : compAdj hinj_f Γ_g ((allOnes (CompDom inp_f g) - Ψ₀) ⊙ distProj η) =
      (allOnes Dom_f - Ψ₀down) ⊙ distProj μ := by
    have hsplit : (allOnes (CompDom inp_f g) - Ψ₀) ⊙ distProj η =
        distProj η - Ψ₀ ⊙ distProj η := by
      ext x y; simp only [Matrix.hadamard_apply, Matrix.sub_apply, allOnes_apply]; ring
    have hlin_sub : ∀ A B : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ,
        compAdj hinj_f Γ_g (A - B) = compAdj hinj_f Γ_g A - compAdj hinj_f Γ_g B := fun A B => by
      simp only [compAdj_def]
      have h1 : (A - B) ⊙ compTensorGamma inp_f g Γ_g =
          A ⊙ compTensorGamma inp_f g Γ_g - B ⊙ compTensorGamma inp_f g Γ_g := by
        ext x y; simp only [Matrix.hadamard_apply, Matrix.sub_apply]; ring
      rw [h1, Matrix.mul_sub, Matrix.sub_mul]
    rw [hsplit, hlin_sub,
      compAdj_preserves_initial hinj_f hμ hν₀ hν₁ hsupp₀ hsupp₁ hΓg_quot.1 hΓg_quot.2.1
        hΓg_quot.2.2.1,
      hΨ₀down_eq]
    ext z w; simp only [Matrix.hadamard_apply, Matrix.sub_apply, allOnes_apply]; ring
  have hadj_in : hsInnerRe Λ ((allOnes (CompDom inp_f g) - Ψ₀) ⊙ distProj η) =
      (1 / M) * hsInnerRe Γ_f ((allOnes Dom_f - Ψ₀down) ⊙ distProj μ) := by
    simp only [Λ, hsInnerRe_def, hsInner_smul_left, Complex.star_def, Complex.conj_ofReal,
      hsInner_compLift_eq_compAdj hinj_f hΓg_quot.1 hΓg_im (le_of_eq hΓg_quot.2.2.2) hΓg_quot.2.1,
      hsub_adj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- Lower bound hsInnerRe Γ_f ((J - Ψ₀down) ⊙ |μ⟩⟨μ|) ≥ distAdv inp_f f μ ε
  have hle_adv : distAdv inp_f f μ ε ≤ hsInnerRe Γ_f ((allOnes Dom_f - Ψ₀down) ⊙ distProj μ) := by
    rw [← hΓf_val]
    have hcontΨ : Continuous (fun Ψ : Matrix Dom_f Dom_f ℂ =>
        hsInnerRe Γ_f ((allOnes Dom_f - Ψ) ⊙ distProj μ)) := by
      have hEq : (fun Ψ : Matrix Dom_f Dom_f ℂ =>
          hsInnerRe Γ_f ((allOnes Dom_f - Ψ) ⊙ distProj μ)) = fun Ψ =>
          (∑ z, ∑ w, star (Γ_f z w) * ((allOnes Dom_f z w - Ψ z w) * distProj μ z w)).re := by
        ext Ψ; simp [hsInnerRe_def, hsInner_eq_sum, Matrix.hadamard_apply]
      rw [hEq]; fun_prop
    obtain ⟨Ψ₁, _, hΨ₁_min⟩ :=
      (validGramSet_isCompact f hμ ε).exists_isMinOn hne_f hcontΨ.continuousOn
    exact csInf_le ⟨_, by rintro _ ⟨Ψ, hΨ, rfl⟩; exact hΨ₁_min hΨ⟩ ⟨Ψ₀down, hΨ₀down_mem, rfl⟩
  calc distAdv inp_f f μ ε * sfAdv inp_g g ν₀ ν₁
      = (1 / M) * distAdv inp_f f μ ε := by rw [← hM_eq, mul_comm]
    _ ≤ (1 / M) * hsInnerRe Γ_f ((allOnes Dom_f - Ψ₀down) ⊙ distProj μ) :=
        mul_le_mul_of_nonneg_left hle_adv (by positivity)
    _ = hsInnerRe Λ ((allOnes (CompDom inp_f g) - Ψ₀) ⊙ distProj η) := hadj_in.symm
    _ ≤ distGamma2 η (allOnes (CompDom inp_f g) - Ψ₀) (disagreeMat (compInp inp_f inp_g g)) :=
        hle_dg
    _ = distAdv (compInp inp_f inp_g g)
          (fun x : CompDom inp_f g => f (compProj hinj_f x)) η ε := hΨ₀_eq

/-- Proposition 7.8, part 2 (`prop:composition-adversary-bounds`, `rAdv` bound):
`rAdv_δ^μ(f) · sfAdv^{(ν₀, ν₁)}(g) ≤ rAdv_δ^η(f ∘ g)` for any functional problem `f`. -/
theorem composition_adversary_radv [DecidableEq Ω]
    {inp_f : Dom_f → Fin n → Bool} (hinj_f : Function.Injective inp_f)
    {inp_g : Dom_g → ι_g → Bool} (hinj_g : Function.Injective inp_g)
    (f : Dom_f → Ω) (g : Dom_g → Bool)
    {μ : Dom_f → ℝ} (hμ : IsProbDist μ)
    {ν₀ ν₁ : Dom_g → ℝ} (hν₀ : IsProbDist ν₀) (hν₁ : IsProbDist ν₁)
    (hsupp₀ : ∀ a, g a ≠ false → ν₀ a = 0) (hsupp₁ : ∀ a, g a ≠ true → ν₁ a = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    relaxedAdv inp_f f μ δ * sfAdv inp_g g ν₀ ν₁ ≤
      relaxedAdv (compInp inp_f inp_g g)
        (fun x : CompDom inp_f g => f (compProj hinj_f x))
        (compDist hinj_f μ ν₀ ν₁) δ := by
  let η := compDist hinj_f (g := g) μ ν₀ ν₁
  have hη : IsProbDist η := compDist_isProbDist hinj_f hμ hν₀ hν₁ hsupp₀ hsupp₁
  have hinj_c : Function.Injective (compInp inp_f inp_g g) := compInp_injective hinj_g g
  obtain ⟨_, _, _, Γ_g, hΓg_quot, hΓg_im, _, hM_pos, hM_eq⟩ :=
    dual_sfadv_hardness hinj_g g hν₀ hν₁ hsupp₀ hsupp₁
  let M : ℝ := sSup (Set.range fun j : ι_g => opNorm (Γ_g ⊙ disagreeMat inp_g j))
  have hM_ge : ∀ j : ι_g, opNorm (Γ_g ⊙ disagreeMat inp_g j) ≤ M := fun j => by
    refine le_csSup ⟨opNorm Γ_g, ?_⟩ ⟨j, rfl⟩
    rintro _ ⟨j', rfl⟩
    calc opNorm (Γ_g ⊙ disagreeMat inp_g j')
        ≤ gamma2 (disagreeMat inp_g j') * opNorm Γ_g := opNorm_hadamard_le_gamma2_mul_opNorm _ _
      _ ≤ 1 * opNorm Γ_g :=
          mul_le_mul_of_nonneg_right (gamma2_disagreeMat_le_one inp_g j') (opNorm_nonneg _)
      _ = opNorm Γ_g := one_mul _
  obtain ⟨_, _, _, _, Ψ₀, hΨ₀_supp, hΨ₀_eq⟩ :=
    radv_compact_restriction hinj_c (fun x : CompDom inp_f g => f (compProj hinj_f x)) hη hδ
  obtain ⟨Ψ₀down, hΨ₀down_mem, hΨ₀down_eq⟩ :=
    compAdj_preserves_relaxed hinj_f f hμ hν₀ hν₁ hsupp₀ hsupp₁
      hΓg_quot.1 hΓg_im (le_of_eq hΓg_quot.2.2.2) hΓg_quot.2.1 hΓg_quot.2.2.1 hΨ₀_supp.1
  obtain ⟨_, Γ_f, hΓf_mem, hΓf_val⟩ := radv_universal_hardness_cert hinj_f f hμ hδ
  let Λ : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ :=
    (((1 / M : ℝ) : ℂ)) • compLift hinj_f Γ_g Γ_f
  have hΛ_mem : Λ ∈ queryAdvSet (compInp inp_f inp_g g) :=
    compLift_scaled_mem_queryAdvSet hinj_f hΓg_quot.1 hΓg_im (le_of_eq hΓg_quot.2.2.2)
      hΓg_quot.2.1 hM_pos hM_ge hΓf_mem
  have hB_herm : (allOnes (CompDom inp_f g) - Ψ₀).IsHermitian :=
    allOnes_isHermitian.sub hΨ₀_supp.1.1
  have hB_diag : ∀ x : CompDom inp_f g, (allOnes (CompDom inp_f g) - Ψ₀) x x = 0 := fun x => by
    have h1 := congr_fun (congr_fun hΨ₀_supp.1.2.1 x) x
    simp only [Matrix.hadamard_apply, funcAgreeMat_apply, ↓reduceIte,
      mul_one] at h1
    simp [allOnes_apply, h1]
  obtain ⟨hL_comp, _, hL_eq, _⟩ := equiv_avg_gamma2_query hinj_c
  have hle_dg : hsInnerRe Λ ((allOnes (CompDom inp_f g) - Ψ₀) ⊙ distProj η) ≤
      distGamma2 η (allOnes (CompDom inp_f g) - Ψ₀) (disagreeMat (compInp inp_f inp_g g)) := by
    rw [(hL_eq η hη _ hB_herm hB_diag).1]
    have hcont : Continuous (fun Γ : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ =>
        hsInnerRe Γ ((allOnes (CompDom inp_f g) - Ψ₀) ⊙ distProj η)) := by
      have hEq : (fun Γ : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ =>
          hsInnerRe Γ ((allOnes (CompDom inp_f g) - Ψ₀) ⊙ distProj η)) = fun Γ =>
          (∑ x, ∑ y, star (Γ x y) * ((allOnes (CompDom inp_f g) - Ψ₀) ⊙ distProj η) x y).re := by
        ext Γ; simp [hsInnerRe_def, hsInner_eq_sum]
      rw [hEq]; fun_prop
    obtain ⟨Γ₁, _, hΓ₁_max⟩ :=
      hL_comp.exists_isMaxOn ⟨0, zero_mem_queryAdvSet _⟩ hcont.continuousOn
    exact le_csSup ⟨_, by rintro _ ⟨Γ, hΓ, rfl⟩; exact hΓ₁_max hΓ⟩ ⟨Λ, hΛ_mem, rfl⟩
  have hsub_adj : compAdj hinj_f Γ_g ((allOnes (CompDom inp_f g) - Ψ₀) ⊙ distProj η) =
      (allOnes Dom_f - Ψ₀down) ⊙ distProj μ := by
    have hsplit : (allOnes (CompDom inp_f g) - Ψ₀) ⊙ distProj η =
        distProj η - Ψ₀ ⊙ distProj η := by
      ext x y; simp only [Matrix.hadamard_apply, Matrix.sub_apply, allOnes_apply]; ring
    have hlin_sub : ∀ A B : Matrix (CompDom inp_f g) (CompDom inp_f g) ℂ,
        compAdj hinj_f Γ_g (A - B) = compAdj hinj_f Γ_g A - compAdj hinj_f Γ_g B := fun A B => by
      simp only [compAdj_def]
      have h1 : (A - B) ⊙ compTensorGamma inp_f g Γ_g =
          A ⊙ compTensorGamma inp_f g Γ_g - B ⊙ compTensorGamma inp_f g Γ_g := by
        ext x y; simp only [Matrix.hadamard_apply, Matrix.sub_apply]; ring
      rw [h1, Matrix.mul_sub, Matrix.sub_mul]
    rw [hsplit, hlin_sub,
      compAdj_preserves_initial hinj_f hμ hν₀ hν₁ hsupp₀ hsupp₁ hΓg_quot.1 hΓg_quot.2.1
        hΓg_quot.2.2.1,
      hΨ₀down_eq]
    ext z w; simp only [Matrix.hadamard_apply, Matrix.sub_apply, allOnes_apply]; ring
  have hadj_in : hsInnerRe Λ ((allOnes (CompDom inp_f g) - Ψ₀) ⊙ distProj η) =
      (1 / M) * hsInnerRe Γ_f ((allOnes Dom_f - Ψ₀down) ⊙ distProj μ) := by
    simp only [Λ, hsInnerRe_def, hsInner_smul_left, Complex.star_def, Complex.conj_ofReal,
      hsInner_compLift_eq_compAdj hinj_f hΓg_quot.1 hΓg_im (le_of_eq hΓg_quot.2.2.2) hΓg_quot.2.1,
      hsub_adj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hle_radv : relaxedAdv inp_f f μ δ ≤
      hsInnerRe Γ_f ((allOnes Dom_f - Ψ₀down) ⊙ distProj μ) := by
    rw [← hΓf_val]
    have hcontΨ : Continuous (fun Ψ : Matrix Dom_f Dom_f ℂ =>
        hsInnerRe Γ_f ((allOnes Dom_f - Ψ) ⊙ distProj μ)) := by
      have hEq : (fun Ψ : Matrix Dom_f Dom_f ℂ =>
          hsInnerRe Γ_f ((allOnes Dom_f - Ψ) ⊙ distProj μ)) = fun Ψ =>
          (∑ z, ∑ w, star (Γ_f z w) * ((allOnes Dom_f z w - Ψ z w) * distProj μ z w)).re := by
        ext Ψ; simp [hsInnerRe_def, hsInner_eq_sum, Matrix.hadamard_apply]
      rw [hEq]; fun_prop
    obtain ⟨Ψ₁, _, hΨ₁_min⟩ := (relaxedTargetSetSupp_isCompact f hμ δ).exists_isMinOn
      ⟨funcAgreeMat f, funcAgreeMat_mem_relaxedTargetSetSupp f μ hδ⟩ hcontΨ.continuousOn
    have hbdd_w : BddBelow {w : ℝ | ∃ Ψ ∈ relaxedTargetSet f μ δ,
        w = hsInnerRe Γ_f ((allOnes Dom_f - Ψ) ⊙ distProj μ)} := by
      refine ⟨hsInnerRe Γ_f ((allOnes Dom_f - Ψ₁) ⊙ distProj μ), ?_⟩
      rintro _ ⟨Ψ, hΨ, rfl⟩
      have hmask : hsInnerRe Γ_f ((allOnes Dom_f - maskToSupp f μ Ψ) ⊙ distProj μ) =
          hsInnerRe Γ_f ((allOnes Dom_f - Ψ) ⊙ distProj μ) := by
        congr 1; ext z w
        simp only [Matrix.hadamard_apply, Matrix.sub_apply, maskToSupp_apply, distProj_apply,
          ]
        by_cases hpos : 0 < μ z ∧ 0 < μ w
        · simp [hpos]
        · by_cases hz : 0 < μ z
          · have hw0 : μ w = 0 := le_antisymm (not_lt.mp fun hw => hpos ⟨hz, hw⟩) (hμ.1 w)
            simp [hw0]
          · have hz0 : μ z = 0 := le_antisymm (not_lt.mp hz) (hμ.1 z)
            simp [hz0]
      rw [← hmask]
      exact hΨ₁_min (maskToSupp_mem_supp f hμ hΨ)
    exact csInf_le hbdd_w ⟨Ψ₀down, hΨ₀down_mem, rfl⟩
  calc relaxedAdv inp_f f μ δ * sfAdv inp_g g ν₀ ν₁
      = (1 / M) * relaxedAdv inp_f f μ δ := by rw [← hM_eq, mul_comm]
    _ ≤ (1 / M) * hsInnerRe Γ_f ((allOnes Dom_f - Ψ₀down) ⊙ distProj μ) :=
        mul_le_mul_of_nonneg_left hle_radv (by positivity)
    _ = hsInnerRe Λ ((allOnes (CompDom inp_f g) - Ψ₀) ⊙ distProj η) := hadj_in.symm
    _ ≤ distGamma2 η (allOnes (CompDom inp_f g) - Ψ₀) (disagreeMat (compInp inp_f inp_g g)) :=
        hle_dg
    _ = relaxedAdv (compInp inp_f inp_g g)
          (fun x : CompDom inp_f g => f (compProj hinj_f x)) η δ := hΨ₀_eq

end CompositionBounds

/-! ### `TRIV` certificate and tightness (`lem:triv-radv-certificate`,
  `prop:composition-triv-tightness`) -/

section TrivTightness

/-- The `TRIV_n` oracle on domain `Bool` (mapping `b ↦ b^n`). -/
@[expose] def trivInp (n : ℕ) : Bool → Fin n → Bool := fun b _ => b

/-- The `TRIV` function `b^n ↦ b`. -/
@[expose] def trivFn : Bool → Bool := id

/-- The balanced `(1/2, 1/2)` distribution on `Bool`. -/
@[expose] noncomputable def trivMu : Bool → ℝ := fun _ => 1 / 2

lemma trivInp_injective {n : ℕ} (hn : 0 < n) : Function.Injective (trivInp n) := by
  intro a b hab
  exact congr_fun hab ⟨0, hn⟩

lemma trivMu_isProbDist : IsProbDist trivMu := by
  refine ⟨fun _ => by norm_num [trivMu], ?_⟩
  simp [trivMu]

/-- Lemma 7.9 (`lem:triv-radv-certificate`): for `n ≥ 1` and `ε ∈ [0, 1]`,
`rAdv_ε^{(1/2, 1/2)}(TRIV_n) = 1 - ε`. -/
theorem triv_radv_certificate {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    relaxedAdv (trivInp n) trivFn trivMu ε = 1 - ε := by
  have hinj := trivInp_injective hn
  obtain ⟨hdual, Γopt, hΓopt_mem, hΓopt_eq⟩ :=
    radv_decision_dual hinj trivFn trivMu_isProbDist hε0
  -- Upper bound: every Γ in the decision dual set has obj Γ ≤ 1 - ε
  have hobj_le : ∀ Γ : Matrix Bool Bool ℂ,
      Γ.IsHermitian → Γ ⊙ funcDisagreeMat trivFn = Γ →
      (∀ i : Fin n, opNorm (Γ ⊙ disagreeMat (trivInp n) i) ≤ 1) →
      hsInnerRe Γ (funcDisagreeMat trivFn ⊙ distProj trivMu) - ε * opNorm Γ ≤ 1 - ε := by
    intro Γ hΓ_herm hΓ_dis hΓ_filt
    have hdis_eq : disagreeMat (trivInp n) ⟨0, hn⟩ = funcDisagreeMat trivFn := by
      ext a b; rfl
    have hop_le1 : opNorm Γ ≤ 1 := by
      have h := hΓ_filt ⟨0, hn⟩
      rw [hdis_eq, hΓ_dis] at h
      exact h
    have hΓ_ff : Γ false false = 0 := by
      have h := congr_fun (congr_fun hΓ_dis false) false
      simp [Matrix.hadamard_apply, funcDisagreeMat_apply] at h; exact h.symm
    have hΓ_tt : Γ true true = 0 := by
      have h := congr_fun (congr_fun hΓ_dis true) true
      simp [Matrix.hadamard_apply, funcDisagreeMat_apply] at h; exact h.symm
    have hΓ_tf : Γ true false = star (Γ false true) := by
      have h := congr_fun (congr_fun hΓ_herm.eq true) false
      simpa [Matrix.conjTranspose_apply] using h.symm
    have hnorm_ft : ‖Γ false true‖ ≤ opNorm Γ := opNorm_entry_le Γ false true
    have hin_eq : hsInnerRe Γ (funcDisagreeMat trivFn ⊙ distProj trivMu) = (Γ false true).re := by
      rw [hsInnerRe_def, hsInner_eq_sum]
      have hsq : (Real.sqrt (1 / 2 : ℝ) : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ) = 1 / 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      simp only [Fintype.sum_bool, Matrix.hadamard_apply, funcDisagreeMat_apply, distProj_apply,
        trivMu, trivFn, id_eq, hΓ_ff, hΓ_tt, hΓ_tf, hsq]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_mul, Bool.true_eq_false,
        not_false_eq_true, Bool.false_eq_true, add_zero, zero_add,
        Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      norm_num; ring
    rw [hin_eq]
    have hre_le : (Γ false true).re ≤ opNorm Γ := (Complex.re_le_norm _).trans hnorm_ft
    nlinarith
  -- Lower bound: Pauli X matrix Γ_X = ![![0, 1], ![1, 0]] achieves obj Γ_X = 1 - ε
  let ΓX : Matrix Bool Bool ℂ := Matrix.of fun a b => if a ≠ b then 1 else 0
  have hΓX_herm : ΓX.IsHermitian := by
    ext a b; cases a <;> cases b <;> simp [ΓX]
  have hΓX_dis : ΓX ⊙ funcDisagreeMat trivFn = ΓX := by
    ext a b; cases a <;> cases b <;> simp [ΓX, Matrix.hadamard_apply, funcDisagreeMat_apply, trivFn]
  have hΓX_op : opNorm ΓX = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      change ‖applyMat ΓX v‖ ≤ 1 * ‖v‖
      have hsq : ‖applyMat ΓX v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Fintype.sum_bool]
        have hf : (applyMat ΓX v).ofLp false = v.ofLp true := by
          change (ΓX *ᵥ v.ofLp) false = v.ofLp true
          simp [Matrix.mulVec, dotProduct, ΓX]
        have ht : (applyMat ΓX v).ofLp true = v.ofLp false := by
          change (ΓX *ᵥ v.ofLp) true = v.ofLp false
          simp [Matrix.mulVec, dotProduct, ΓX]
        rw [hf, ht, add_comm]
      have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (le_of_eq hsq)
      linarith
    · have h := opNorm_entry_le ΓX false true
      simpa [ΓX] using h
  have hΓX_filt : ∀ i : Fin n, opNorm (ΓX ⊙ disagreeMat (trivInp n) i) ≤ 1 := fun i => by
    have heq : ΓX ⊙ disagreeMat (trivInp n) i = ΓX := by
      ext a b; cases a <;> cases b <;> simp [ΓX, Matrix.hadamard_apply, disagreeMat_apply, trivInp]
    rw [heq, hΓX_op]
  have hΓX_in : hsInnerRe ΓX (funcDisagreeMat trivFn ⊙ distProj trivMu) = 1 := by
    rw [hsInnerRe_def, hsInner_eq_sum]
    have hsq : (Real.sqrt (1 / 2 : ℝ) : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    simp only [Fintype.sum_bool, Matrix.hadamard_apply, ΓX, funcDisagreeMat_apply, distProj_apply,
      trivMu, trivFn, id_eq, Matrix.of_apply, hsq]
    norm_num
  refine le_antisymm ?_ ?_
  · rw [← hΓopt_eq]
    exact hobj_le Γopt hΓopt_mem.1 hΓopt_mem.2.1 hΓopt_mem.2.2
  · rw [hdual]
    have hval : hsInnerRe ΓX (funcDisagreeMat trivFn ⊙ distProj trivMu) - ε * opNorm ΓX =
      1 - ε := by
      rw [hΓX_in, hΓX_op]; ring
    rw [← hval]
    exact le_csSup ⟨1 - ε, by rintro _ ⟨Γ, hΓ, rfl⟩; exact hobj_le Γ hΓ.1 hΓ.2.1 hΓ.2.2⟩
      ⟨ΓX, ⟨hΓX_herm, hΓX_dis, hΓX_filt⟩, rfl⟩

/-- Helper: trace norm of a bipartite off-diagonal Hermitian matrix `B + Bᴴ` (where `B` is
supported on `{x | P x} × {y | ¬ P y}`) equals `2 * B.traceNorm`. -/
private lemma traceNorm_bipartite_add_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) (B : Matrix α α ℂ)
    (hB : ∀ x y : α, B x y ≠ 0 → P x ∧ ¬ P y) :
    (B + Bᴴ).traceNorm = 2 * B.traceNorm := by
  classical
  have hBB : B * B = 0 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : B x z = 0
    · simp [h1]
    · by_cases h2 : B z y = 0
      · simp [h2]
      · exact ((hB x z h1).2 (hB z y h2).1).elim
  have hBhBh : Bᴴ * Bᴴ = 0 := by
    simpa [Matrix.conjTranspose_mul] using congr_arg Matrix.conjTranspose hBB
  have hsq : (B + Bᴴ)ᴴ * (B + Bᴴ) = Bᴴ * B + B * Bᴴ := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, hBB, hBhBh, add_zero, zero_add]
  have hS1_supp : ∀ x y : α, (Bᴴ * B) x y ≠ 0 → ¬ P x ∧ ¬ P y := fun x y hne => by
    by_contra hnot
    apply hne
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : B z x = 0
    · simp [h1]
    · by_cases h2 : B z y = 0
      · simp [h2]
      · exact (hnot ⟨(hB z x h1).2, (hB z y h2).2⟩).elim
  have hS2_supp : ∀ x y : α, (B * Bᴴ) x y ≠ 0 → P x ∧ P y := fun x y hne => by
    by_contra hnot
    apply hne
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : B x z = 0
    · simp [h1]
    · by_cases h2 : B y z = 0
      · simp [h2]
      · exact (hnot ⟨(hB x z h1).1, (hB y z h2).1⟩).elim
  -- Show √(Bᴴ B) is supported on ¬P × ¬P and √(B Bᴴ) on P × P, so their products vanish
  let X₁ := CFC.sqrt (Bᴴ * B)
  let X₂ := CFC.sqrt (B * Bᴴ)
  have hX₁_psd : X₁.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hX₂_psd : X₂.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hX₁_sq : X₁ * X₁ = Bᴴ * B :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self B).nonneg
  have hX₂_sq : X₂ * X₂ = B * Bᴴ := by
    have hpsd : (B * Bᴴ).PosSemidef := by
      simpa [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Bᴴ
    exact CFC.sqrt_mul_sqrt_self _ hpsd.nonneg
  have hX₁_zero : ∀ x : α, P x → ∀ y : α, X₁ x y = 0 := fun x hx => by
    have hdiag : (X₁ * X₁) x x = 0 := by
      rw [hX₁_sq]
      by_contra hne
      exact (hS1_supp x x hne).1 hx
    have hsum : ∑ y : α, ‖X₁ x y‖ ^ 2 = 0 := by
      have h1 : (X₁ * X₁) x x = ∑ y : α, ((‖X₁ x y‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hh : X₁ y x = star (X₁ x y) := by
          have := congr_fun (congr_fun hX₁_psd.isHermitian.eq y) x
          simpa [Matrix.conjTranspose_apply] using this.symm
        rw [hh, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      rw [h1, ← Complex.ofReal_sum] at hdiag
      exact Complex.ofReal_eq_zero.mp hdiag
    intro y
    have hy0 : ‖X₁ x y‖ ^ 2 = 0 :=
      le_antisymm (hsum ▸ Finset.single_le_sum (fun b _ => sq_nonneg ‖X₁ x b‖) (Finset.mem_univ y))
        (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy0)
  have hX₂_zero : ∀ x : α, ¬ P x → ∀ y : α, X₂ x y = 0 := fun x hx => by
    have hdiag : (X₂ * X₂) x x = 0 := by
      rw [hX₂_sq]
      by_contra hne
      exact hx (hS2_supp x x hne).1
    have hsum : ∑ y : α, ‖X₂ x y‖ ^ 2 = 0 := by
      have h1 : (X₂ * X₂) x x = ∑ y : α, ((‖X₂ x y‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hh : X₂ y x = star (X₂ x y) := by
          have := congr_fun (congr_fun hX₂_psd.isHermitian.eq y) x
          simpa [Matrix.conjTranspose_apply] using this.symm
        rw [hh, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      rw [h1, ← Complex.ofReal_sum] at hdiag
      exact Complex.ofReal_eq_zero.mp hdiag
    intro y
    have hy0 : ‖X₂ x y‖ ^ 2 = 0 :=
      le_antisymm (hsum ▸ Finset.single_le_sum (fun b _ => sq_nonneg ‖X₂ x b‖) (Finset.mem_univ y))
        (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hy0)
  have hX₁X₂ : X₁ * X₂ = 0 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : P z
    · have h1 : X₁ x z = 0 := by
        have hh := congr_fun (congr_fun hX₁_psd.isHermitian.eq x) z
        simp only [Matrix.conjTranspose_apply] at hh
        rw [← hh, hX₁_zero z hz x, star_zero]
      simp [h1]
    · simp [hX₂_zero z hz y]
  have hX₂X₁ : X₂ * X₁ = 0 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : P z
    · simp [hX₁_zero z hz y]
    · have h1 : X₂ x z = 0 := by
        have hh := congr_fun (congr_fun hX₂_psd.isHermitian.eq x) z
        simp only [Matrix.conjTranspose_apply] at hh
        rw [← hh, hX₂_zero z hz x, star_zero]
      simp [h1]
  have hsqrt_eq : CFC.sqrt ((B + Bᴴ)ᴴ * (B + Bᴴ)) = X₁ + X₂ := by
    have hsq2 : (B + Bᴴ)ᴴ * (B + Bᴴ) = (X₁ + X₂) * (X₁ + X₂) := by
      rw [hsq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hX₁_sq, hX₂_sq, hX₁X₂, hX₂X₁,
        add_zero, zero_add]
    rw [hsq2]; exact CFC.sqrt_mul_self (X₁ + X₂) (hX₁_psd.add hX₂_psd).nonneg
  have htn_conj : Bᴴ.traceNorm = B.traceNorm := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.traceNorm_conjTranspose B
  change (CFC.sqrt ((B + Bᴴ)ᴴ * (B + Bᴴ))).trace.re = 2 * (CFC.sqrt (Bᴴ * B)).trace.re
  rw [hsqrt_eq, Matrix.trace_add, Complex.add_re]
  have hX₂_tr : X₂.trace.re = X₁.trace.re := by
    have : Bᴴ.traceNorm = X₂.trace.re := by
      change (CFC.sqrt ((Bᴴ)ᴴ * Bᴴ)).trace.re = (CFC.sqrt (B * Bᴴ)).trace.re
      rw [Matrix.conjTranspose_conjTranspose]
    rw [← this, htn_conj]; rfl
  linarith

/-- Helper: trace norm of `M ⊙ Δ_g ⊙ |ν⟩⟨ν|` equals `‖M ⊙ |ν₀⟩⟨ν₁|‖_tr` when `M` is Hermitian
and `ν = (ν₀ + ν₁)/2` with `ν₀, ν₁` supported on `g⁻¹(0), g⁻¹(1)`. -/
private lemma traceNorm_hadamard_decision_balanced {Dom_g : Type*} [Fintype Dom_g]
    [DecidableEq Dom_g]
    {g : Dom_g → Bool} {ν₀ ν₁ : Dom_g → ℝ}
    (hν₀ : IsProbDist ν₀) (hν₁ : IsProbDist ν₁)
    (hsupp₀ : ∀ a, g a ≠ false → ν₀ a = 0) (hsupp₁ : ∀ a, g a ≠ true → ν₁ a = 0)
    {M : Matrix Dom_g Dom_g ℂ} (hM_herm : M.IsHermitian) :
    let ν := balancedDist ν₀ ν₁
    let K : Matrix Dom_g Dom_g ℂ := Matrix.of fun a b =>
      M a b * (Real.sqrt (ν₀ a) : ℂ) * (Real.sqrt (ν₁ b) : ℂ)
    (M ⊙ funcDisagreeMat g ⊙ distProj ν).traceNorm = K.traceNorm := by
  intro ν K
  let B : Matrix Dom_g Dom_g ℂ := (((1 / 2 : ℝ) : ℂ)) • K
  have hdecomp : M ⊙ funcDisagreeMat g ⊙ distProj ν = B + Bᴴ := by
    ext a b
    have hMh : star (M b a) = M a b := congr_fun (congr_fun hM_herm.eq a) b
    simp only [Matrix.hadamard_apply, funcDisagreeMat_apply, distProj_apply, Matrix.of_apply,
      Matrix.add_apply, Matrix.conjTranspose_apply, B, K, Matrix.smul_apply, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    cases ha : g a <;> cases hb : g b
    · simp [hsupp₁ a (by simp [ha]), hsupp₁ b (by simp [hb])]
    · have hνa : ν a = ν₀ a / 2 := by simp [ν, balancedDist_apply, hsupp₁ a (by simp [ha])]
      have hνb : ν b = ν₁ b / 2 := by simp [ν, balancedDist_apply, hsupp₀ b (by simp [hb])]
      have hsqR : Real.sqrt (ν₀ a / 2) * Real.sqrt (ν₁ b / 2) =
          Real.sqrt (ν₀ a) * Real.sqrt (ν₁ b) / 2 := by
        rw [Real.sqrt_div (hν₀.1 a), Real.sqrt_div (hν₁.1 b), div_mul_div_comm,
          Real.mul_self_sqrt (by norm_num)]
      have hsq : (Real.sqrt (ν₀ a / 2) : ℂ) * (Real.sqrt (ν₁ b / 2) : ℂ) =
          (Real.sqrt (ν₀ a) : ℂ) * (Real.sqrt (ν₁ b) : ℂ) / 2 := by exact_mod_cast hsqR
      simp only [hνa, hνb, hsq, hsupp₁ a (by simp [ha]), hsupp₀ b (by simp [hb]),
        Real.sqrt_zero, Complex.ofReal_zero, mul_zero, add_zero, ne_eq,
        Bool.false_eq_true, not_false_eq_true, ↓reduceIte, mul_one]
      push_cast; ring
    · have hνa : ν a = ν₁ a / 2 := by simp [ν, balancedDist_apply, hsupp₀ a (by simp [ha])]
      have hνb : ν b = ν₀ b / 2 := by simp [ν, balancedDist_apply, hsupp₁ b (by simp [hb])]
      have hsqR : Real.sqrt (ν₁ a / 2) * Real.sqrt (ν₀ b / 2) =
          Real.sqrt (ν₁ a) * Real.sqrt (ν₀ b) / 2 := by
        rw [Real.sqrt_div (hν₁.1 a), Real.sqrt_div (hν₀.1 b), div_mul_div_comm,
          Real.mul_self_sqrt (by norm_num)]
      have hsq : (Real.sqrt (ν₁ a / 2) : ℂ) * (Real.sqrt (ν₀ b / 2) : ℂ) =
          (Real.sqrt (ν₁ a) : ℂ) * (Real.sqrt (ν₀ b) : ℂ) / 2 := by exact_mod_cast hsqR
      simp only [hνa, hνb, hsq, hsupp₀ a (by simp [ha]), hsupp₁ b (by simp [hb]),
        Real.sqrt_zero, Complex.ofReal_zero, mul_zero, zero_add, ne_eq,
        Bool.true_eq_false, not_false_eq_true, ↓reduceIte, mul_one]
      rw [← Complex.star_def, hMh]; push_cast; ring
    · simp [hsupp₀ a (by simp [ha]), hsupp₀ b (by simp [hb])]
  have hB_supp : ∀ a b : Dom_g, B a b ≠ 0 → g a = false ∧ ¬ g b = false := fun a b hne => by
    constructor
    · by_contra ha; apply hne; simp [B, K, hsupp₀ a ha]
    · intro hb; apply hne; simp [B, K, hsupp₁ b (by simp [hb])]
  rw [hdecomp, traceNorm_bipartite_add_conjTranspose (fun a => g a = false) B hB_supp]
  rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  ring

/-- Helper: trace norm of a submatrix supported on a subset equals the trace norm of the
full matrix when all entries outside the subset vanish. -/
private lemma traceNorm_submatrix_eq_of_support {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (A : Matrix α α ℂ)
    (hA : ∀ x y : α, (¬ P x ∨ ¬ P y) → A x y = 0) :
    (A.submatrix (Subtype.val : {x // P x} → α) (Subtype.val : {x // P x} → α)).traceNorm =
      A.traceNorm := by
  have hsum_sub : ∀ f : {x : α // P x} → ℂ,
      (∑ x : α, if hx : P x then f ⟨x, hx⟩ else 0) = ∑ u : {x // P x}, f u := fun f => by
    rw [← Finset.sum_filter_of_ne (p := P) fun x _ h => by by_contra hx; exact h (by simp [hx])]
    symm
    exact Finset.sum_bij (fun u _ => u.1) (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      u.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      (fun u _ => by simp [u.2])
  let S := {x : α // P x}
  let As : Matrix S S ℂ := A.submatrix Subtype.val Subtype.val
  let X := CFC.sqrt (Asᴴ * As)
  have hX_psd : X.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hX_sq : X * X = Asᴴ * As :=
    CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self As).nonneg
  let Y : Matrix α α ℂ := Matrix.of fun x y =>
    if hx : P x then if hy : P y then X ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0
  have hY_psd : Y.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext x y; simp only [Matrix.conjTranspose_apply, Y, Matrix.of_apply]
      by_cases hx : P x <;> by_cases hy : P y
      · simp only [hx, hy, ↓reduceDIte]
        exact congr_fun (congr_fun hX_psd.isHermitian.eq ⟨x, hx⟩) ⟨y, hy⟩
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
    · let vs : S → ℂ := fun u => v u.1
      have hquad : star v ⬝ᵥ (Y *ᵥ v) = star vs ⬝ᵥ (X *ᵥ vs) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Y, Matrix.of_apply]
        rw [← hsum_sub]; refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : P x
        · simp only [hx, ↓reduceDIte, vs]; congr 1
          rw [← hsum_sub]; exact Finset.sum_congr rfl fun y _ => by by_cases hy : P y <;> simp [hy]
        · simp [hx]
      rw [hquad]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX_psd).2 vs
  have hY_sq : Y * Y = Aᴴ * A := by
    ext x y; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Y, Matrix.of_apply]
    by_cases hx : P x
    · by_cases hy : P y
      · have hL : (∑ z : α, (if hz : P z then X ⟨x, hx⟩ ⟨z, hz⟩ else 0) *
            (if hz : P z then X ⟨z, hz⟩ ⟨y, hy⟩ else 0)) = (X * X) ⟨x, hx⟩ ⟨y, hy⟩ := by
          rw [Matrix.mul_apply, ← hsum_sub]
          exact Finset.sum_congr rfl fun z _ => by by_cases hz : P z <;> simp [hz]
        have hR : (∑ z : α, star (A z x) * A z y) = (Asᴴ * As) ⟨x, hx⟩ ⟨y, hy⟩ := by
          rw [Matrix.mul_apply, ← hsum_sub]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : P z
          · simp [hz, As]
          · simp [hz, hA z x (Or.inl hz)]
        simp only [hx, hy, ↓reduceDIte]; rw [hL, hX_sq, hR]
      · have hL : (∑ z : α, (if hz : P z then X ⟨x, hx⟩ ⟨z, hz⟩ else 0) *
            (if hz : P z then (if hy : P y then X ⟨z, hz⟩ ⟨y, hy⟩ else 0) else 0)) = 0 :=
          Finset.sum_eq_zero fun z _ => by by_cases hz : P z <;> simp [hz, hy]
        have hR : (∑ z : α, star (A z x) * A z y) = 0 :=
          Finset.sum_eq_zero fun z _ => by simp [hA z y (Or.inr hy)]
        simp only [hx, ↓reduceDIte]; rw [hL, hR]
    · simp only [hx, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
      symm; exact Finset.sum_eq_zero fun z _ => by simp [hA z x (Or.inr hx)]
  have hsqrt : CFC.sqrt (Aᴴ * A) = Y := by
    rw [← hY_sq]; exact CFC.sqrt_mul_self Y hY_psd.nonneg
  change X.trace.re = (CFC.sqrt (Aᴴ * A)).trace.re
  rw [hsqrt]; congr 1
  simp only [Matrix.trace, Matrix.diag, Y, Matrix.of_apply]
  rw [← hsum_sub]; exact Finset.sum_congr rfl fun x _ => by by_cases hx : P x <;> simp [hx]

/-- Claim (`claim:triv-amplification`): for `k ≥ 1` (`k + 1` copies) and `δ ∈ [0, 1)`,
`rAdv_{δ^{k+1}}^{η_{k+1}}(TRIV_{k+1} ∘ g^{⊗ (k+1)}) / (1 - δ^{k+1}) ≤ rAdv_δ^ν(g) / (1 - δ)`. -/
theorem triv_radv_amplification {Dom_g ι_g : Type*} [Fintype Dom_g] [DecidableEq Dom_g]
    [Finite ι_g]
    {inp_g : Dom_g → ι_g → Bool} (hinj_g : Function.Injective inp_g)
    (g : Dom_g → Bool) {ν₀ ν₁ : Dom_g → ℝ}
    (hν₀ : IsProbDist ν₀) (hν₁ : IsProbDist ν₁)
    (hsupp₀ : ∀ a, g a ≠ false → ν₀ a = 0) (hsupp₁ : ∀ a, g a ≠ true → ν₁ a = 0)
    (k : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    let hinj_t := trivInp_injective (Nat.succ_pos k : 0 < k + 1)
    let Fk : CompDom (trivInp (k + 1)) g → Bool := fun x => trivFn (compProj hinj_t x)
    let ηk := compDist hinj_t trivMu ν₀ ν₁
    relaxedAdv (compInp (trivInp (k + 1)) inp_g g) Fk ηk (δ ^ (k + 1)) / (1 - δ ^ (k + 1)) ≤
      relaxedAdv inp_g g (balancedDist ν₀ ν₁) δ / (1 - δ) := by
  let _ : Fintype ι_g := Fintype.ofFinite ι_g
  intro hinj_t Fk ηk
  let m := k + 1
  let ν := balancedDist ν₀ ν₁
  have hν : IsProbDist ν := balancedDist_isProbDist hν₀ hν₁
  have hηk : IsProbDist ηk := by
    convert compDist_isProbDist hinj_t (g := g) trivMu_isProbDist hν₀ hν₁ hsupp₀ hsupp₁
  have hinj_c : Function.Injective (compInp (trivInp m) inp_g g) := compInp_injective hinj_g g
  obtain ⟨_, _, _, _, Ψ, hΨ_supp, hΨ_eq⟩ := radv_compact_restriction hinj_g g hν hδ0
  -- Tensor target Ψk := Ψ^{⊗ m}|_{CompDom}
  let Ψk : Matrix (CompDom (trivInp m) g) (CompDom (trivInp m) g) ℂ :=
    (matTensorPow m Ψ).submatrix Subtype.val Subtype.val
  have hFg_const : ∀ (x : CompDom (trivInp m) g) (i : Fin m), g (x.1 i) = Fk x := fun x i =>
    compProj_spec hinj_t x i
  -- Trace norm of restricted tensor matrix M ⊙ Δ_{Fk} ⊙ |ηk⟩⟨ηk| for M = (⊗_i A_i)|_{CompDom}
  have htn_tensor : ∀ (A : Fin m → Matrix Dom_g Dom_g ℂ), (∀ i, (A i).IsHermitian) →
      (((matTensor A).submatrix Subtype.val Subtype.val) ⊙
          funcDisagreeMat Fk ⊙ distProj ηk).traceNorm =
        ∏ i : Fin m, (A i ⊙ funcDisagreeMat g ⊙ distProj ν).traceNorm := by
    intro A hA_herm
    let K : Fin m → Matrix Dom_g Dom_g ℂ := fun i => Matrix.of fun a b =>
      A i a b * (Real.sqrt (ν₀ a) : ℂ) * (Real.sqrt (ν₁ b) : ℂ)
    let B : Matrix (CompDom (trivInp m) g) (CompDom (trivInp m) g) ℂ :=
      (((1 / 2 : ℝ) : ℂ)) • ((matTensor K).submatrix Subtype.val Subtype.val)
    have hη_val : ∀ x : CompDom (trivInp m) g,
        ηk x = (1 / 2 : ℝ) * ∏ i : Fin m, if Fk x then ν₁ (x.1 i) else ν₀ (x.1 i) := fun x => by
      simp only [ηk, compDist_apply, trivMu, hFg_const x]; rfl
    have hsqrt_η : ∀ x : CompDom (trivInp m) g,
        Real.sqrt (ηk x) =
          Real.sqrt (1 / 2 : ℝ) * ∏ i : Fin m,
            if Fk x then Real.sqrt (ν₁ (x.1 i)) else Real.sqrt (ν₀ (x.1 i)) := fun x => by
      rw [hη_val x, Real.sqrt_mul (by norm_num),
        Real.sqrt_prod _ fun i _ => by split_ifs <;> [exact hν₁.1 _; exact hν₀.1 _]]
      congr 1; refine Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl
    have hdecomp :
        ((matTensor A).submatrix Subtype.val Subtype.val) ⊙ funcDisagreeMat Fk ⊙ distProj ηk =
          B + Bᴴ := by
      ext x y
      simp only [Matrix.hadamard_apply, Matrix.submatrix_apply, matTensor_apply,
        funcDisagreeMat_apply,
        distProj_apply, Matrix.of_apply, Matrix.add_apply, Matrix.conjTranspose_apply, B, K,
        Matrix.smul_apply, smul_eq_mul, star_prod, star_mul', Complex.star_def,
        Complex.conj_ofReal]
      have h2 : (Real.sqrt (1 / 2 : ℝ) : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      have h0_i : Fin m := ⟨0, Nat.succ_pos k⟩
      cases hx : Fk x <;> cases hy : Fk y
      · have h0 : ∏ i : Fin m, A i (x.1 i) (y.1 i) * (Real.sqrt (ν₀ (x.1 i)) : ℂ) *
            (Real.sqrt (ν₁ (y.1 i)) : ℂ) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ h0_i) ?_
          have hgy : g (y.1 h0_i) ≠ true := by rw [hFg_const, hy]; simp
          simp [hsupp₁ (y.1 h0_i) hgy]
        have h0' : ∏ i : Fin m, (starRingEnd ℂ) (A i (y.1 i) (x.1 i)) *
            (Real.sqrt (ν₀ (y.1 i)) : ℂ) * (Real.sqrt (ν₁ (x.1 i)) : ℂ) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ h0_i) ?_
          have hgx : g (x.1 h0_i) ≠ true := by rw [hFg_const, hx]; simp
          simp [hsupp₁ (x.1 h0_i) hgx]
        simp [h0, h0']
      · have h0' : ∏ i : Fin m, (starRingEnd ℂ) (A i (y.1 i) (x.1 i)) *
            (Real.sqrt (ν₀ (y.1 i)) : ℂ) * (Real.sqrt (ν₁ (x.1 i)) : ℂ) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ h0_i) ?_
          have hgy : g (y.1 h0_i) ≠ false := by rw [hFg_const, hy]; simp
          simp [hsupp₀ (y.1 h0_i) hgy]
        rw [hsqrt_η x, hsqrt_η y]
        simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, not_false_eq_true, mul_one, ne_eq,
          h0', mul_zero, add_zero]
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        calc (∏ i : Fin m, A i (x.1 i) (y.1 i)) *
              ((Real.sqrt (1 / 2 : ℝ) : ℂ) * (∏ i : Fin m, (Real.sqrt (ν₀ (x.1 i)) : ℂ)) *
               ((Real.sqrt (1 / 2 : ℝ) : ℂ) * (∏ i : Fin m, (Real.sqrt (ν₁ (y.1 i)) : ℂ))))
            = ((Real.sqrt (1 / 2 : ℝ) : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ)) *
                ((∏ i : Fin m, A i (x.1 i) (y.1 i)) *
                 (∏ i : Fin m, (Real.sqrt (ν₀ (x.1 i)) : ℂ)) *
                 (∏ i : Fin m, (Real.sqrt (ν₁ (y.1 i)) : ℂ))) := by ring
          _ = ((1 / 2 : ℝ) : ℂ) *
                ((∏ i : Fin m, A i (x.1 i) (y.1 i)) *
                 (∏ i : Fin m, (Real.sqrt (ν₀ (x.1 i)) : ℂ)) *
                 (∏ i : Fin m, (Real.sqrt (ν₁ (y.1 i)) : ℂ))) := by rw [h2]
      · have h0 : ∏ i : Fin m, A i (x.1 i) (y.1 i) * (Real.sqrt (ν₀ (x.1 i)) : ℂ) *
            (Real.sqrt (ν₁ (y.1 i)) : ℂ) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ h0_i) ?_
          have hgx : g (x.1 h0_i) ≠ false := by rw [hFg_const, hx]; simp
          simp [hsupp₀ (x.1 h0_i) hgx]
        have hst : ∏ i : Fin m, (starRingEnd ℂ) (A i (y.1 i) (x.1 i)) *
              (Real.sqrt (ν₀ (y.1 i)) : ℂ) * (Real.sqrt (ν₁ (x.1 i)) : ℂ) =
            ∏ i : Fin m, A i (x.1 i) (y.1 i) * (Real.sqrt (ν₁ (x.1 i)) : ℂ) *
              (Real.sqrt (ν₀ (y.1 i)) : ℂ) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have hh : (starRingEnd ℂ) (A i (y.1 i) (x.1 i)) = A i (x.1 i) (y.1 i) :=
            congr_fun (congr_fun (hA_herm i).eq (x.1 i)) (y.1 i)
          rw [hh]; ring
        rw [hsqrt_η x, hsqrt_η y]
        simp only [hx, hy, Bool.true_eq_false, ↓reduceIte, not_false_eq_true, mul_one, ne_eq,
          h0, mul_zero, zero_add]
        rw [hst, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod,
          Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        calc (∏ i : Fin m, A i (x.1 i) (y.1 i)) *
              ((Real.sqrt (1 / 2 : ℝ) : ℂ) * (∏ i : Fin m, (Real.sqrt (ν₁ (x.1 i)) : ℂ)) *
               ((Real.sqrt (1 / 2 : ℝ) : ℂ) * (∏ i : Fin m, (Real.sqrt (ν₀ (y.1 i)) : ℂ))))
            = ((Real.sqrt (1 / 2 : ℝ) : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ)) *
                ((∏ i : Fin m, A i (x.1 i) (y.1 i)) *
                 (∏ i : Fin m, (Real.sqrt (ν₁ (x.1 i)) : ℂ)) *
                 (∏ i : Fin m, (Real.sqrt (ν₀ (y.1 i)) : ℂ))) := by ring
          _ = ((1 / 2 : ℝ) : ℂ) *
                ((∏ i : Fin m, A i (x.1 i) (y.1 i)) *
                 (∏ i : Fin m, (Real.sqrt (ν₁ (x.1 i)) : ℂ)) *
                 (∏ i : Fin m, (Real.sqrt (ν₀ (y.1 i)) : ℂ))) := by rw [h2]
      · have h0 : ∏ i : Fin m, A i (x.1 i) (y.1 i) * (Real.sqrt (ν₀ (x.1 i)) : ℂ) *
            (Real.sqrt (ν₁ (y.1 i)) : ℂ) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ h0_i) ?_
          have hgx : g (x.1 h0_i) ≠ false := by rw [hFg_const, hx]; simp
          simp [hsupp₀ (x.1 h0_i) hgx]
        have h0' : ∏ i : Fin m, (starRingEnd ℂ) (A i (y.1 i) (x.1 i)) *
            (Real.sqrt (ν₀ (y.1 i)) : ℂ) * (Real.sqrt (ν₁ (x.1 i)) : ℂ) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ h0_i) ?_
          have hgy : g (y.1 h0_i) ≠ false := by rw [hFg_const, hy]; simp
          simp [hsupp₀ (y.1 h0_i) hgy]
        simp [h0, h0']
    have hB_supp : ∀ x y : CompDom (trivInp m) g, B x y ≠ 0 → Fk x = false ∧ ¬ Fk y = false := by
      intro x y hne
      constructor
      · by_contra hx
        apply hne
        simp only [B, Matrix.smul_apply, Matrix.submatrix_apply, matTensor_apply, K,
          Matrix.of_apply, smul_eq_mul]
        have h0 : ∏ i : Fin m, A i (x.1 i) (y.1 i) * (Real.sqrt (ν₀ (x.1 i)) : ℂ) *
            (Real.sqrt (ν₁ (y.1 i)) : ℂ) = 0 := by
          let h0_i : Fin m := ⟨0, Nat.succ_pos k⟩
          refine Finset.prod_eq_zero (Finset.mem_univ h0_i) ?_
          have hgx : g (x.1 h0_i) ≠ false := by rw [hFg_const]; exact hx
          simp [hsupp₀ (x.1 h0_i) hgx]
        rw [h0, mul_zero]
      · intro hy
        apply hne
        simp only [B, Matrix.smul_apply, Matrix.submatrix_apply, matTensor_apply, K,
          Matrix.of_apply, smul_eq_mul]
        have h0 : ∏ i : Fin m, A i (x.1 i) (y.1 i) * (Real.sqrt (ν₀ (x.1 i)) : ℂ) *
            (Real.sqrt (ν₁ (y.1 i)) : ℂ) = 0 := by
          let h0_i : Fin m := ⟨0, Nat.succ_pos k⟩
          refine Finset.prod_eq_zero (Finset.mem_univ h0_i) ?_
          have hgy : g (y.1 h0_i) ≠ true := by rw [hFg_const, hy]; simp
          simp [hsupp₁ (y.1 h0_i) hgy]
        rw [h0, mul_zero]
    have hK_supp : ∀ x y : Fin m → Dom_g,
        (¬ (∃ z : Bool, ∀ i : Fin m, g (x i) = trivInp m z i) ∨
         ¬ (∃ z : Bool, ∀ i : Fin m, g (y i) = trivInp m z i)) →
        matTensor K x y = 0 := fun x y hor => by
      simp only [matTensor_apply, K, Matrix.of_apply]
      rcases hor with hx | hy
      · have hex : ∃ i : Fin m, g (x i) ≠ false := by
          by_contra hall; push Not at hall
          exact hx ⟨false, hall⟩
        obtain ⟨i, hi⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hsupp₀ (x i) hi])
      · have hex : ∃ i : Fin m, g (y i) ≠ true := by
          by_contra hall; push Not at hall
          exact hy ⟨true, hall⟩
        obtain ⟨i, hi⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hsupp₁ (y i) hi])
    rw [hdecomp, traceNorm_bipartite_add_conjTranspose (fun x => Fk x = false) B hB_supp]
    rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    rw [show 2 * (1 / 2 * ((matTensor K).submatrix Subtype.val Subtype.val).traceNorm) =
        ((matTensor K).submatrix Subtype.val Subtype.val).traceNorm by ring]
    rw [traceNorm_submatrix_eq_of_support
      (fun x : Fin m → Dom_g => ∃ z : Bool, ∀ i : Fin m, g (x i) = trivInp m z i)
      (matTensor K) hK_supp, matTensor_traceNorm]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (traceNorm_hadamard_decision_balanced hν₀ hν₁ hsupp₀ hsupp₁ (hA_herm i)).symm
  -- Step 1: Show Ψk ∈ relaxedTargetSet Fk ηk (δ ^ m)
  have hΨk_mem : Ψk ∈ relaxedTargetSet Fk ηk (δ ^ m) := by
    refine ⟨?_, ?_, ?_⟩
    · ext x y
      simp only [Matrix.conjTranspose_apply, Ψk, Matrix.submatrix_apply, matTensorPow_apply,
        star_prod]
      refine Finset.prod_congr rfl fun i _ =>
        congr_fun (congr_fun hΨ_supp.1.1.eq (x.1 i)) (y.1 i)
    · ext x y
      simp only [Matrix.hadamard_apply, Ψk, Matrix.submatrix_apply, matTensorPow_apply,
        funcAgreeMat_apply]
      by_cases h : Fk x = Fk y
      · simp only [h, ↓reduceIte, mul_one]
        refine Finset.prod_eq_one fun i _ => ?_
        have hg_eq : g (x.1 i) = g (y.1 i) := by rw [hFg_const, hFg_const, h]
        have h1 := congr_fun (congr_fun hΨ_supp.1.2.1 (x.1 i)) (y.1 i)
        simpa [Matrix.hadamard_apply, funcAgreeMat_apply, hg_eq] using h1
      · simp [h]
    · rw [show Ψk = (matTensor (fun _ : Fin m => Ψ)).submatrix Subtype.val Subtype.val from rfl,
        htn_tensor (fun _ => Ψ) (fun _ => hΨ_supp.1.1)]
      calc ∏ _i : Fin m, (Ψ ⊙ funcDisagreeMat g ⊙ distProj ν).traceNorm
          = (Ψ ⊙ funcDisagreeMat g ⊙ distProj ν).traceNorm ^ m := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ δ ^ m := pow_le_pow_left₀ (traceNorm_nonneg _) hΨ_supp.1.2.2 m
  have hdiagΨ : ∀ a : Dom_g, (allOnes Dom_g - Ψ) a a = 0 := fun a => by
    have h1 := congr_fun (congr_fun hΨ_supp.1.2.1 a) a
    simp only [Matrix.hadamard_apply, funcAgreeMat_apply, ↓reduceIte,
      mul_one] at h1
    simp [allOnes_apply, h1]
  have hcovΨ : FiltersCoverSupport ν (allOnes Dom_g - Ψ) (disagreeMat inp_g) := fun a b _ _ h =>
    filtersCover_disagreeMat_of_zeroDiag hinj_g hdiagΨ a b h
  obtain ⟨_, _, _, ⟨X, hX_herm, hX_sum, hX_tr⟩, _⟩ :=
    equiv_avg_gamma2 hν (allOnes_isHermitian.sub hΨ_supp.1.1)
      (fun j => disagreeMat_isHermitian inp_g j)
      (fun j a b => by dsimp [disagreeMat_apply]; split_ifs <;> simp) hcovΨ
  let A_ij : Fin m → ι_g → Fin m → Matrix Dom_g Dom_g ℂ := fun i j l =>
    if l.1 < i.1 then allOnes Dom_g else if l = i then X j else Ψ
  let Z : Fin m × ι_g → Matrix (CompDom (trivInp m) g) (CompDom (trivInp m) g) ℂ := fun p =>
    funcDisagreeMat Fk ⊙ ((matTensor (A_ij p.1 p.2)).submatrix Subtype.val Subtype.val)
  have hZ_sum : ∀ x y : CompDom (trivInp m) g, 0 < ηk x → 0 < ηk y →
      (∑ p : Fin m × ι_g, Z p ⊙ disagreeMat (compInp (trivInp m) inp_g g) p) x y =
        (allOnes (CompDom (trivInp m) g) - Ψk) x y := by
    intro x y hx hy
    have hν_pos : ∀ l : Fin m, 0 < ν (x.1 l) ∧ 0 < ν (y.1 l) := fun l => by
      have hx_prod : 0 < ∏ l' : Fin m, if Fk x then ν₁ (x.1 l') else ν₀ (x.1 l') := by
        have hx' : 0 < (1 / 2 : ℝ) * ∏ l' : Fin m, if Fk x then ν₁ (x.1 l') else ν₀ (x.1 l') := by
          simpa [ηk, compDist_apply, trivMu, hFg_const x] using hx
        linarith
      have hy_prod : 0 < ∏ l' : Fin m, if Fk y then ν₁ (y.1 l') else ν₀ (y.1 l') := by
        have hy' : 0 < (1 / 2 : ℝ) * ∏ l' : Fin m, if Fk y then ν₁ (y.1 l') else ν₀ (y.1 l') := by
          simpa [ηk, compDist_apply, trivMu, hFg_const y] using hy
        linarith
      have hxl : 0 < if Fk x then ν₁ (x.1 l) else ν₀ (x.1 l) := by
        by_contra hle; push Not at hle
        have h0 : (if Fk x then ν₁ (x.1 l) else ν₀ (x.1 l)) = 0 :=
          le_antisymm hle (by split_ifs <;> [exact hν₁.1 _; exact hν₀.1 _])
        linarith [Finset.prod_eq_zero (f := fun l' : Fin m =>
          if Fk x then ν₁ (x.1 l') else ν₀ (x.1 l')) (Finset.mem_univ l) h0]
      have hyl : 0 < if Fk y then ν₁ (y.1 l) else ν₀ (y.1 l) := by
        by_contra hle; push Not at hle
        have h0 : (if Fk y then ν₁ (y.1 l) else ν₀ (y.1 l)) = 0 :=
          le_antisymm hle (by split_ifs <;> [exact hν₁.1 _; exact hν₀.1 _])
        linarith [Finset.prod_eq_zero (f := fun l' : Fin m =>
          if Fk y then ν₁ (y.1 l') else ν₀ (y.1 l')) (Finset.mem_univ l) h0]
      refine ⟨?_, ?_⟩
      · have h0 := hν₀.1 (x.1 l); have h1 := hν₁.1 (x.1 l)
        dsimp only [ν, balancedDist_apply]; split_ifs at hxl <;> linarith
      · have h0 := hν₀.1 (y.1 l); have h1 := hν₁.1 (y.1 l)
        dsimp only [ν, balancedDist_apply]; split_ifs at hyl <;> linarith
    simp only [Matrix.sum_apply, Fintype.sum_prod_type]
    have hinner : ∀ i : Fin m,
        (∑ j : ι_g, (Z (i, j) ⊙ disagreeMat (compInp (trivInp m) inp_g g) (i, j)) x y) =
          funcDisagreeMat Fk x y *
            ((1 - Ψ (x.1 i) (y.1 i)) *
              ∏ l ∈ Finset.univ.erase i, (if l.1 < i.1 then (1 : ℂ) else Ψ (x.1 l) (y.1 l))) := by
      intro i
      have hterm : ∀ j : ι_g,
          (Z (i, j) ⊙ disagreeMat (compInp (trivInp m) inp_g g) (i, j)) x y =
            funcDisagreeMat Fk x y *
              ((X j ⊙ disagreeMat inp_g j) (x.1 i) (y.1 i) *
                ∏ l ∈ Finset.univ.erase i,
                  (if l.1 < i.1 then (1 : ℂ) else Ψ (x.1 l) (y.1 l))) := fun j => by
        simp only [Z, Matrix.hadamard_apply, Matrix.submatrix_apply, matTensor_apply,
          disagreeMat_apply,
          compInp_apply]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hi : A_ij i j i (x.1 i) (y.1 i) = X j (x.1 i) (y.1 i) := by simp [A_ij]
        have hrest : ∏ l ∈ Finset.univ.erase i, A_ij i j l (x.1 l) (y.1 l) =
            ∏ l ∈ Finset.univ.erase i, (if l.1 < i.1 then (1 : ℂ) else Ψ (x.1 l) (y.1 l)) := by
          refine Finset.prod_congr rfl fun l hl => ?_
          have hne : l ≠ i := (Finset.mem_erase.mp hl).1
          simp only [A_ij, hne, ↓reduceIte]; split_ifs <;> rfl
        rw [hi, hrest]; by_cases h : inp_g (x.1 i) j ≠ inp_g (y.1 i) j <;> simp [h]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      have hXj : (∑ j : ι_g, (X j ⊙ disagreeMat inp_g j) (x.1 i) (y.1 i)) =
          1 - Ψ (x.1 i) (y.1 i) := by
        have h := (hX_sum (x.1 i) (y.1 i) (hν_pos i).1 (hν_pos i).2).symm
        simpa [Matrix.hadamard_apply, mul_comm, Matrix.sub_apply, allOnes_apply] using h
      rw [hXj]
    simp_rw [hinner, ← Finset.mul_sum]
    -- Telescoping sum over i : Fin m equals 1 - ∏ i, Ψ (x i) (y i)
    have htele : (∑ i : Fin m, (1 - Ψ (x.1 i) (y.1 i)) *
          ∏ l ∈ Finset.univ.erase i, (if l.1 < i.1 then (1 : ℂ) else Ψ (x.1 l) (y.1 l))) =
        1 - ∏ l : Fin m, Ψ (x.1 l) (y.1 l) := by
      have hstep : ∀ i : Fin m,
          (1 - Ψ (x.1 i) (y.1 i)) *
            ∏ l ∈ Finset.univ.erase i, (if l.1 < i.1 then (1 : ℂ) else Ψ (x.1 l) (y.1 l)) =
          (∏ l : Fin m, if l.1 < i.1 + 1 then (1 : ℂ) else Ψ (x.1 l) (y.1 l)) -
          (∏ l : Fin m, if l.1 < i.1 then (1 : ℂ) else Ψ (x.1 l) (y.1 l)) := fun i => by
        rw [← Finset.mul_prod_erase Finset.univ (fun l : Fin m =>
            if l.1 < i.1 + 1 then (1 : ℂ) else Ψ (x.1 l) (y.1 l)) (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun l : Fin m =>
            if l.1 < i.1 then (1 : ℂ) else Ψ (x.1 l) (y.1 l)) (Finset.mem_univ i)]
        have hlt : i.1 < i.1 + 1 := Nat.lt_succ_self _
        have hnlt : ¬ i.1 < i.1 := lt_irrefl _
        simp only [hlt, hnlt, ↓reduceIte]
        have heq_rest : (∏ l ∈ Finset.univ.erase i,
            if l.1 < i.1 + 1 then (1 : ℂ) else Ψ (x.1 l) (y.1 l)) =
            ∏ l ∈ Finset.univ.erase i, if l.1 < i.1 then (1 : ℂ) else Ψ (x.1 l) (y.1 l) := by
          refine Finset.prod_congr rfl fun l hl => ?_
          have hne : l.1 ≠ i.1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hl).1
          have hiff : l.1 < i.1 + 1 ↔ l.1 < i.1 := by omega
          simp [hiff]
        rw [heq_rest]; ring
      simp_rw [hstep]
      let g_s : ℕ → ℂ := fun r => ∏ l : Fin m, if l.1 < r then (1 : ℂ) else Ψ (x.1 l) (y.1 l)
      have hfin : (∑ i : Fin m, (g_s (i.1 + 1) - g_s i.1)) = g_s m - g_s 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun r => g_s (r + 1) - g_s r) m]
        exact Finset.sum_range_sub g_s m
      have hgm : g_s m = 1 := Finset.prod_eq_one fun l _ => by simp [l.2]
      have hg0 : g_s 0 = ∏ l : Fin m, Ψ (x.1 l) (y.1 l) := Finset.prod_congr rfl fun l _ => by simp
      simpa [g_s, hgm, hg0] using hfin
    rw [htele]
    simp only [funcDisagreeMat_apply, Matrix.sub_apply, allOnes_apply, Ψk,
      Matrix.submatrix_apply, matTensorPow_apply]
    by_cases h : Fk x = Fk y
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul]
      have hprod1 : (∏ l : Fin m, Ψ (x.1 l) (y.1 l)) = 1 := by
        refine Finset.prod_eq_one fun l _ => ?_
        have hg_eq : g (x.1 l) = g (y.1 l) := by rw [hFg_const, hFg_const, h]
        have h1 := congr_fun (congr_fun hΨ_supp.1.2.1 (x.1 l)) (y.1 l)
        simpa [Matrix.hadamard_apply, funcAgreeMat_apply, hg_eq] using h1
      rw [hprod1, sub_self]
    · simp [h]
  -- Step 4: Bound rAdv_{δ^m}^{ηk}(Fk) ≤ ∑_{i,j} ‖Z_{i,j} ⊙ |ηk⟩⟨ηk|‖_tr ≤ ((1 - δ^m)/(1 - δ))
  -- rAdv_δ^ν(g)
  have hdiagΨk : ∀ x : CompDom (trivInp m) g, (allOnes (CompDom (trivInp m) g) - Ψk) x x = 0 := by
    intro x
    have h1 := congr_fun (congr_fun hΨk_mem.2.1 x) x
    simp only [Matrix.hadamard_apply, funcAgreeMat_apply, ↓reduceIte,
      mul_one] at h1
    simp [allOnes_apply, h1]
  have hcovΨk : FiltersCoverSupport ηk (allOnes (CompDom (trivInp m) g) - Ψk)
      (disagreeMat (compInp (trivInp m) inp_g g)) := fun x y _ _ h =>
    filtersCover_disagreeMat_of_zeroDiag hinj_c hdiagΨk x y h
  have hZ_herm : ∀ p : Fin m × ι_g, (Z p).IsHermitian := fun p => by
    ext a b
    simp only [Z, Matrix.conjTranspose_apply, Matrix.hadamard_apply, Matrix.submatrix_apply,
      matTensor_apply, funcDisagreeMat_apply, star_mul', star_prod]
    have hfd : star (if Fk b ≠ Fk a then (1 : ℂ) else 0) = if Fk a ≠ Fk b then 1 else 0 := by
      by_cases h : Fk a ≠ Fk b
      · simp [h, Ne.symm h]
      · simp only [ne_eq, not_not] at h; simp [h]
    rw [hfd]; congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    have hA_h : (A_ij p.1 p.2 l).IsHermitian := by
      dsimp only [A_ij]; split_ifs
      · exact allOnes_isHermitian
      · exact hX_herm p.2
      · exact hΨ_supp.1.1
    exact congr_fun (congr_fun hA_h.eq (a.1 l)) (b.1 l)
  have hdg_le : distGamma2 ηk (allOnes (CompDom (trivInp m) g) - Ψk)
        (disagreeMat (compInp (trivInp m) inp_g g)) ≤
      ∑ p : Fin m × ι_g, (Z p ⊙ distProj ηk).traceNorm := by
    have heq := (equiv_avg_gamma2 hηk (allOnes_isHermitian.sub hΨk_mem.1)
      (fun p => disagreeMat_isHermitian _ p)
      (fun p a b => by dsimp [disagreeMat_apply]; split_ifs <;> simp) hcovΨk).2.1
    rw [heq]
    refine csInf_le ⟨0, ?_⟩ ⟨Z, hZ_herm, fun x y hx hy => ?_, rfl⟩
    · rintro _ ⟨H, _, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => Matrix.traceNorm_nonneg _
    · have h := (hZ_sum x y hx hy).symm
      rw [Matrix.sum_apply] at h
      rw [h]
      exact Finset.sum_congr rfl fun p _ => by simp only [Matrix.hadamard_apply]; ring
  have hZ_tn : ∀ i : Fin m, ∀ j : ι_g,
      (Z (i, j) ⊙ distProj ηk).traceNorm ≤
        (X j ⊙ distProj ν).traceNorm * δ ^ (k - i.1) := fun i j => by
    have hreord : Z (i, j) ⊙ distProj ηk =
        ((matTensor (A_ij i j)).submatrix Subtype.val Subtype.val) ⊙ funcDisagreeMat Fk ⊙
          distProj ηk := by ext x y; simp only [Z, Matrix.hadamard_apply]; ring
    have hA_herm : ∀ l : Fin m, (A_ij i j l).IsHermitian := fun l => by
      dsimp only [A_ij]; split_ifs
      · exact allOnes_isHermitian
      · exact hX_herm j
      · exact hΨ_supp.1.1
    rw [hreord, htn_tensor (A_ij i j) hA_herm,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi_le : (A_ij i j i ⊙ funcDisagreeMat g ⊙ distProj ν).traceNorm ≤
        (X j ⊙ distProj ν).traceNorm := by
      have hi_eq : A_ij i j i = X j := by simp [A_ij]
      rw [hi_eq]
      have hre : X j ⊙ funcDisagreeMat g ⊙ distProj ν = (X j ⊙ distProj ν) ⊙ funcDisagreeMat g := by
        ext a b; simp only [Matrix.hadamard_apply]; ring
      rw [hre]; exact traceNorm_hadamard_decision_disagree_le g (X j ⊙ distProj ν)
    have hrest_le : (∏ l ∈ Finset.univ.erase i,
          (A_ij i j l ⊙ funcDisagreeMat g ⊙ distProj ν).traceNorm) ≤ δ ^ (k - i.1) := by
      have hfactor : ∀ l ∈ Finset.univ.erase i,
          (A_ij i j l ⊙ funcDisagreeMat g ⊙ distProj ν).traceNorm ≤
            if l.1 < i.1 then (1 : ℝ) else δ := fun l hl => by
        have hne : l ≠ i := (Finset.mem_erase.mp hl).1
        dsimp only [A_ij]
        by_cases hlt : l.1 < i.1
        · simp only [hlt, ↓reduceIte]
          have h1 : allOnes Dom_g ⊙ funcDisagreeMat g ⊙ distProj ν =
              distProj ν ⊙ funcDisagreeMat g := by
            ext a b; simp only [Matrix.hadamard_apply, allOnes_apply]; ring
          rw [h1]
          calc (distProj ν ⊙ funcDisagreeMat g).traceNorm
              ≤ (distProj ν).traceNorm := traceNorm_hadamard_decision_disagree_le g _
            _ = 1 := by
                rw [PosSemidef.traceNorm_eq_trace_re (distProj_posSemidef ν)]
                simp only [Matrix.trace, Matrix.diag, distProj_apply, Complex.re_sum]
                have hsum : ∑ a : Dom_g,
                    ((Real.sqrt (ν a) : ℂ) * (Real.sqrt (ν a) : ℂ)).re = ∑ a : Dom_g, ν a :=
                  Finset.sum_congr rfl fun a _ => by
                    rw [← Complex.ofReal_mul, Complex.ofReal_re, Real.mul_self_sqrt (hν.1 a)]
                rw [hsum, hν.2]
        · simp only [hlt, hne, ↓reduceIte]; exact hΨ_supp.1.2.2
      have hprod_le : (∏ l ∈ Finset.univ.erase i,
            (A_ij i j l ⊙ funcDisagreeMat g ⊙ distProj ν).traceNorm) ≤
          ∏ l ∈ Finset.univ.erase i, (if l.1 < i.1 then (1 : ℝ) else δ) := by
        have hgen : ∀ s : Finset (Fin m), s ⊆ Finset.univ.erase i →
            (∏ l ∈ s, (A_ij i j l ⊙ funcDisagreeMat g ⊙ distProj ν).traceNorm) ≤
              ∏ l ∈ s, (if l.1 < i.1 then (1 : ℝ) else δ) := by
          intro s hs; induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.prod_cons, Finset.prod_cons]
            exact mul_le_mul (hfactor a (hs (Finset.mem_cons_self _ _)))
              (ih (Finset.Subset.trans (Finset.subset_cons _) hs))
              (Finset.prod_nonneg fun _ _ => Matrix.traceNorm_nonneg _)
              (by split_ifs <;> linarith)
        exact hgen _ (Finset.Subset.refl _)
      have hprod_eq : (∏ l ∈ Finset.univ.erase i, (if l.1 < i.1 then (1 : ℝ) else δ)) =
          δ ^ (k - i.1) := by
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
        congr 1
        have hfilt : (Finset.univ.erase i).filter (fun l : Fin m => ¬ l.1 < i.1) =
            Finset.univ.filter (fun l : Fin m => i.1 < l.1) := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          constructor
          · rintro ⟨hne, hnlt⟩; exact lt_of_le_of_ne (not_lt.mp hnlt) (Fin.val_ne_of_ne hne).symm
          · intro hgt; exact ⟨Fin.ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)⟩
        rw [hfilt]
        have hbij : (Finset.univ.filter (fun l : Fin m => i.1 < l.1)).card =
            (Finset.Ioo i.1 m).card := by
          refine Finset.card_bij (fun l _ => l.1) ?_ ?_ ?_
          · intro l hl
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            exact Finset.mem_Ioo.mpr ⟨hl, l.2⟩
          · intro l₁ _ l₂ _ heq; exact Fin.ext heq
          · intro r hr
            rcases Finset.mem_Ioo.mp hr with ⟨h1, h2⟩
            exact ⟨⟨r, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
        rw [hbij, Nat.card_Ioo]; dsimp only [m]; omega
      linarith
    exact mul_le_mul hi_le hrest_le (Finset.prod_nonneg fun _ _ => Matrix.traceNorm_nonneg _)
      (Matrix.traceNorm_nonneg _)
  have hsum_Z : (∑ p : Fin m × ι_g, (Z p ⊙ distProj ηk).traceNorm) ≤
      ((1 - δ ^ m) / (1 - δ)) * relaxedAdv inp_g g ν δ := by
    rw [Fintype.sum_prod_type]
    have h1 : (∑ i : Fin m, ∑ j : ι_g, (Z (i, j) ⊙ distProj ηk).traceNorm) ≤
        ∑ i : Fin m, ∑ j : ι_g, ((X j ⊙ distProj ν).traceNorm * δ ^ (k - i.1)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hZ_tn i j
    have h2 : (∑ i : Fin m, ∑ j : ι_g, ((X j ⊙ distProj ν).traceNorm * δ ^ (k - i.1))) =
        (∑ i : Fin m, δ ^ (k - i.1)) * (∑ j : ι_g, (X j ⊙ distProj ν).traceNorm) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    have hgeom : ∑ i : Fin m, δ ^ (k - i.1) = (1 - δ ^ m) / (1 - δ) := by
      have hrev : ∑ i : Fin m, δ ^ (k - i.1) = ∑ r ∈ Finset.range m, δ ^ r := by
        refine Finset.sum_bij (fun i _ => k - i.1) ?_ ?_ ?_ ?_
        · intro i _; rw [Finset.mem_range]; dsimp only [m]; omega
        · intro i₁ _ i₂ _ h; apply Fin.ext; have := i₁.2; have := i₂.2; dsimp only [m] at *; omega
        · intro r hr
          rw [Finset.mem_range] at hr
          refine ⟨⟨k - r, by dsimp only [m]; omega⟩, Finset.mem_univ _, ?_⟩
          dsimp only [m] at hr; change k - (k - r) = r; omega
        · intro _ _; rfl
      rw [hrev, geom_sum_eq (ne_of_lt hδ1)]
      have hne : δ - 1 ≠ 0 := by linarith
      have hne' : 1 - δ ≠ 0 := by linarith
      field_simp; ring
    rw [h2, hgeom, hX_tr, hΨ_eq] at h1; exact h1
  have hradv_le : relaxedAdv (compInp (trivInp m) inp_g g) Fk ηk (δ ^ m) ≤
      ((1 - δ ^ m) / (1 - δ)) * relaxedAdv inp_g g ν δ :=
    (relaxedAdv_le_of_mem hinj_c hηk hΨk_mem).trans (hdg_le.trans hsum_Z)
  have hδm_lt1 : δ ^ m < 1 := pow_lt_one₀ hδ0 hδ1 (Nat.succ_ne_zero k)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hmul : relaxedAdv (compInp (trivInp m) inp_g g) Fk ηk (δ ^ m) * (1 - δ) ≤
      ((1 - δ ^ m) / (1 - δ)) * relaxedAdv inp_g g ν δ * (1 - δ) :=
    mul_le_mul_of_nonneg_right hradv_le (by linarith)
  have hsimp : ((1 - δ ^ m) / (1 - δ)) * relaxedAdv inp_g g ν δ * (1 - δ) =
      relaxedAdv inp_g g ν δ * (1 - δ ^ m) := by
    have hne : 1 - δ ≠ 0 := by linarith
    field_simp
  linarith

/-- Proposition 7.10 (`prop:composition-triv-tightness`): for any fixed `ε ∈ (0, 1)`,
`lim_{k → ∞} rAdv_ε^{η_{k+1}}(TRIV_{k+1} ∘ g^{⊗ (k+1)}) / (1 - ε) = sfAdv^{(ν₀, ν₁)}(g)`. -/
theorem composition_triv_tightness {Dom_g ι_g : Type*} [Fintype Dom_g] [DecidableEq Dom_g]
    [Finite ι_g]
    {inp_g : Dom_g → ι_g → Bool} (hinj_g : Function.Injective inp_g)
    (g : Dom_g → Bool) {ν₀ ν₁ : Dom_g → ℝ}
    (hν₀ : IsProbDist ν₀) (hν₁ : IsProbDist ν₁)
    (hsupp₀ : ∀ a, g a ≠ false → ν₀ a = 0) (hsupp₁ : ∀ a, g a ≠ true → ν₁ a = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Filter.Tendsto
      (fun k : ℕ =>
        let hinj_t := trivInp_injective (Nat.succ_pos k : 0 < k + 1)
        relaxedAdv (compInp (trivInp (k + 1)) inp_g g)
          (fun x => trivFn (compProj hinj_t x))
          (compDist hinj_t trivMu ν₀ ν₁) ε / (1 - ε))
      Filter.atTop (nhds (sfAdv inp_g g ν₀ ν₁)) := by
  let _ : Fintype ι_g := Fintype.ofFinite ι_g
  let seq : ℕ → ℝ := fun k =>
    let hinj_t := trivInp_injective (Nat.succ_pos k : 0 < k + 1)
    relaxedAdv (compInp (trivInp (k + 1)) inp_g g)
      (fun x => trivFn (compProj hinj_t x))
      (compDist hinj_t trivMu ν₀ ν₁) ε / (1 - ε)
  have hlow : ∀ k : ℕ, sfAdv inp_g g ν₀ ν₁ ≤ seq k := fun k => by
    have hm : 0 < k + 1 := Nat.succ_pos k
    let hinj_t : Function.Injective (trivInp (k + 1)) := trivInp_injective hm
    have hcomp := composition_adversary_radv hinj_t hinj_g trivFn g trivMu_isProbDist hν₀ hν₁
      hsupp₀ hsupp₁ (le_of_lt hε0)
    rw [triv_radv_certificate hm (le_of_lt hε0) (le_of_lt hε1)] at hcomp
    dsimp only [seq]
    rw [le_div_iff₀ (by linarith), mul_comm]
    convert hcomp
  rw [Metric.tendsto_atTop]
  intro τ hτ
  have hne_s : {v : ℝ | ∃ δ ∈ Set.Ico (0 : ℝ) 1,
      v = relaxedAdv inp_g g (balancedDist ν₀ ν₁) δ / (1 - δ)}.Nonempty :=
    ⟨_, 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩
  obtain ⟨v, ⟨δ, hδ, rfl⟩, hv_lt⟩ :=
    exists_lt_of_csInf_lt hne_s (by linarith : sfAdv inp_g g ν₀ ν₁ < sfAdv inp_g g ν₀ ν₁ + τ)
  have htend0 : Filter.Tendsto (fun k : ℕ => δ ^ (k + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hδ.1 hδ.2).comp (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend0) ε hε0
  refine ⟨N, fun k hk => ?_⟩
  have hδk_lt : δ ^ (k + 1) < ε := by
    have hdist := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hδ.1 _)] at hdist; exact hdist
  have hδk_nn : 0 ≤ δ ^ (k + 1) := pow_nonneg hδ.1 _
  have hm : 0 < k + 1 := Nat.succ_pos k
  let hinj_t : Function.Injective (trivInp (k + 1)) := trivInp_injective hm
  let Fk : CompDom (trivInp (k + 1)) g → Bool := fun x => trivFn (compProj hinj_t x)
  let ηk := compDist hinj_t (g := g) trivMu ν₀ ν₁
  have hηk_nn : ∀ x, 0 ≤ ηk x := by
    have h := compDist_isProbDist hinj_t (g := g) trivMu_isProbDist hν₀ hν₁ hsupp₀ hsupp₁
    exact h.1
  let η₀ : CompDom (trivInp (k + 1)) g → ℝ := fun x => if Fk x = false then 2 * ηk x else 0
  let η₁ : CompDom (trivInp (k + 1)) g → ℝ := fun x => if Fk x = true then 2 * ηk x else 0
  have hη_bal : balancedDist η₀ η₁ = ηk := by
    funext x; dsimp only [balancedDist_apply, η₀, η₁]; cases Fk x <;> simp
  have hηb_prob : ∀ b : Bool, IsProbDist (fun x => if Fk x = b then 2 * ηk x else 0) := fun b => by
    refine ⟨fun x => by dsimp only; split_ifs <;> [exact mul_nonneg (by norm_num) (hηk_nn x);
      exact le_rfl], ?_⟩
    have h1 : (∑ x : CompDom (trivInp (k + 1)) g, if Fk x = b then 2 * ηk x else 0) =
        ∑ x : CompDom (trivInp (k + 1)) g,
          if compProj hinj_t x = b then
            ∏ i : Fin (k + 1), (if g (x.1 i) then ν₁ (x.1 i) else ν₀ (x.1 i))
          else 0 := Finset.sum_congr rfl fun x _ => by
      dsimp only [Fk, trivFn, id_eq, ηk, compDist_apply, trivMu]
      by_cases h : compProj hinj_t x = b <;> simp [h]
    have h2 : (∑ x : CompDom (trivInp (k + 1)) g,
          if compProj hinj_t x = b then
            ∏ i : Fin (k + 1), (if g (x.1 i) then ν₁ (x.1 i) else ν₀ (x.1 i))
          else 0) =
        ∏ i : Fin (k + 1), ∑ a : Dom_g,
          if g a = trivInp (k + 1) b i then (if g a then ν₁ a else ν₀ a) else 0 := by
      convert sum_compDom_fiber_prod (g := g) hinj_t b (fun _ a => if g a then ν₁ a else ν₀ a)
    rw [h1, h2]
    refine Finset.prod_eq_one fun i _ => ?_
    cases b
    · rw [← hν₀.2]; refine Finset.sum_congr rfl fun a _ => ?_
      cases ha : g a <;> simp [trivInp, ha, hsupp₀ a]
    · rw [← hν₁.2]; refine Finset.sum_congr rfl fun a _ => ?_
      cases ha : g a <;> simp [trivInp, ha, hsupp₁ a]
  have hη₀_prob : IsProbDist η₀ := hηb_prob false
  have hη₁_prob : IsProbDist η₁ := hηb_prob true
  have hmono := sfadv_monotonicity (compInp_injective hinj_g g) Fk hη₀_prob hη₁_prob hδk_nn hδk_lt
    hε1
  rw [hη_bal] at hmono
  have hamp := triv_radv_amplification hinj_g g hν₀ hν₁ hsupp₀ hsupp₁ k hδ.1 hδ.2
  have hup : seq k < sfAdv inp_g g ν₀ ν₁ + τ := (hmono.trans hamp).trans_lt hv_lt
  rw [Real.dist_eq, abs_of_nonneg (by linarith [hlow k])]; linarith

/-- Theorem 7.1 (`thm:composition-adversary`): combined statement of `Adv` composition, `rAdv`
composition, and `TRIV_k` asymptotic tightness. -/
theorem composition_adversary {Dom_f Dom_g ι_g Ω : Type*} {n : ℕ}
    [Fintype Dom_f] [DecidableEq Dom_f] [Fintype Dom_g] [DecidableEq Dom_g]
    [Finite ι_g] [Fintype Ω] [DecidableEq Ω]
    {inp_f : Dom_f → Fin n → Bool} (hinj_f : Function.Injective inp_f)
    {inp_g : Dom_g → ι_g → Bool} (hinj_g : Function.Injective inp_g)
    (f : Dom_f → Ω) (g : Dom_g → Bool)
    {μ : Dom_f → ℝ} (hμ : IsProbDist μ)
    {ν₀ ν₁ : Dom_g → ℝ} (hν₀ : IsProbDist ν₀) (hν₁ : IsProbDist ν₁)
    (hsupp₀ : ∀ a, g a ≠ false → ν₀ a = 0) (hsupp₁ : ∀ a, g a ≠ true → ν₁ a = 0) :
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 / 2 →
      distAdv inp_f (fun z => {f z}) μ ε * sfAdv inp_g g ν₀ ν₁ ≤
        distAdv (compInp inp_f inp_g g)
          (fun x => {f (compProj hinj_f x)}) (compDist hinj_f μ ν₀ ν₁) ε) ∧
    (∀ δ : ℝ, 0 ≤ δ →
      relaxedAdv inp_f f μ δ * sfAdv inp_g g ν₀ ν₁ ≤
        relaxedAdv (compInp inp_f inp_g g)
          (fun x => f (compProj hinj_f x)) (compDist hinj_f μ ν₀ ν₁) δ) ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 →
      Filter.Tendsto
        (fun k : ℕ =>
          let hinj_t := trivInp_injective (Nat.succ_pos k : 0 < k + 1)
          relaxedAdv (compInp (trivInp (k + 1)) inp_g g)
            (fun x => trivFn (compProj hinj_t x))
            (compDist hinj_t trivMu ν₀ ν₁) δ / (1 - δ))
        Filter.atTop (nhds (sfAdv inp_g g ν₀ ν₁))) := by
  let _ : Fintype ι_g := Fintype.ofFinite ι_g
  refine ⟨fun ε hε0 _ => ?_, fun δ hδ => ?_, fun δ hδ0 hδ1 => ?_⟩
  · have hη := compDist_isProbDist hinj_f hμ hν₀ hν₁ hsupp₀ hsupp₁
    have hne : (validGramSet (fun x : CompDom inp_f g => {f (compProj hinj_f x)})
        (compDist hinj_f μ ν₀ ν₁) ε).Nonempty :=
      ⟨funcAgreeMat (fun x => f (compProj hinj_f x)),
        funcAgreeMat_mem_validGramSet (fun x => f (compProj hinj_f x)) hη hε0⟩
    exact composition_adversary_adv hinj_f hinj_g (fun z => {f z}) g hμ hν₀ hν₁ hsupp₀ hsupp₁ hne
  · exact composition_adversary_radv hinj_f hinj_g f g hμ hν₀ hν₁ hsupp₀ hsupp₁ hδ
  · exact composition_triv_tightness hinj_g g hν₀ hν₁ hsupp₀ hsupp₁ hδ0 hδ1

end TrivTightness

/-! ### Distributional query complexity composition (`thm:composition-distributional-query`) -/

section QueryComposition

/-- Helper: `distQueryComplexity` of `TRIV_n` on `(1/2, 1/2)` with error `ε < 1/2` is `1`. -/
lemma triv_distQueryComplexity_ge_one {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    1 ≤ distQueryComplexity (trivInp n) (fun b => {trivFn b}) trivMu ε := by
  by_contra hlt
  have h0 : distQueryComplexity (trivInp n) (fun b => {trivFn b}) trivMu ε = 0 := by omega
  have hne : {T : ℕ | ComputesWithError (trivInp n) (fun b => {trivFn b}) trivMu ε T}.Nonempty := by
    obtain ⟨T, hComp, _, _, _⟩ := radv_upperbound (trivInp_injective hn) trivFn trivMu_isProbDist
      (δ := ε / 3) (η := 1) (by linarith) zero_lt_one le_rfl (by linarith)
    exact ⟨T, by rwa [show (2 + 1 : ℝ) * (ε / 3) = ε by ring] at hComp⟩
  have hmem : ComputesWithError (trivInp n) (fun b => {trivFn b}) trivMu ε 0 := by
    have h : ComputesWithError (trivInp n) (fun b => {trivFn b}) trivMu ε
        (distQueryComplexity (trivInp n) (fun b => {trivFn b}) trivMu ε) := Nat.sInf_mem hne
    rwa [h0] at h
  have hlow := adv_lowerbound (trivInp_injective hn) trivMu_isProbDist (by linarith) ⟨0, hmem⟩
  have hradv := adv_ge_radv_decision (trivInp_injective hn) trivFn trivMu_isProbDist
    (le_of_lt hε0) hε1
  have hsq : (2 * Real.sqrt (ε * (1 - ε))) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by nlinarith)]; nlinarith
  have hlt1 : 2 * Real.sqrt (ε * (1 - ε)) < 1 := (sq_lt_sq₀ (by positivity) zero_le_one).mp hsq
  have hradv_val := triv_radv_certificate hn (by positivity) (le_of_lt hlt1)
  have hQ0 : (distQueryComplexity (trivInp n) (fun b => {trivFn b}) trivMu ε : ℝ) = 0 := by
    exact_mod_cast h0
  linarith

private lemma distQueryComplexity_fintype_irrel {Dom ι Ω : Type*}
    (inst₁ inst₂ : Fintype Dom) [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (inp : Dom → ι → Bool) (f : Dom → Set Ω) (μ : Dom → ℝ) (ε : ℝ) :
    @distQueryComplexity Dom ι Ω inst₁ _ _ _ inp f μ ε =
      @distQueryComplexity Dom ι Ω inst₂ _ _ _ inp f μ ε := by
  cases Subsingleton.elim inst₁ inst₂; rfl

private lemma composition_distributional_query_lower {Dom_f Dom_g ι_g Ω : Type*} {n : ℕ}
    [Fintype Dom_f] [Fintype Dom_g] [DecidableEq Dom_g] [Fintype ι_g] [DecidableEq ι_g] [Fintype Ω]
    {inp_f : Dom_f → Fin n → Bool} (hinj_f : Function.Injective inp_f)
    {inp_g : Dom_g → ι_g → Bool} (hinj_g : Function.Injective inp_g)
    (f : Dom_f → Ω) (g : Dom_g → Bool)
    {μ : Dom_f → ℝ} (hμ : IsProbDist μ) {ν₀ ν₁ : Dom_g → ℝ} (hν₀ : IsProbDist ν₀)
    (hν₁ : IsProbDist ν₁) (hsupp₀ : ∀ a, g a ≠ false → ν₀ a = 0)
    (hsupp₁ : ∀ a, g a ≠ true → ν₁ a = 0) {ε ε' : ℝ} (hε0 : 0 < ε) (hεε' : ε < ε')
    (hε'1 : ε' < 1 / 2) :
    let τ : ℝ := (Real.sqrt ε' - Real.sqrt ε) ^ 2
    (τ / 8) * (distQueryComplexity inp_f (fun z => {f z}) μ ε' : ℝ) * sfAdv inp_g g ν₀ ν₁ ≤
      (distQueryComplexity (compInp inp_f inp_g g)
        (fun x => {f (compProj hinj_f x)}) (compDist hinj_f μ ν₀ ν₁) ε : ℝ) := by
  let _ : DecidableEq Dom_f := Classical.decEq Dom_f
  let _ : DecidableEq Ω := Classical.decEq Ω
  intro τ
  let η' := compDist hinj_f (g := g) μ ν₀ ν₁
  have hη' : IsProbDist η' := compDist_isProbDist hinj_f hμ hν₀ hν₁ hsupp₀ hsupp₁
  have hinj_c : Function.Injective (compInp inp_f inp_g g) := compInp_injective hinj_g g
  obtain ⟨T_c, hComp_c, _, _, _⟩ :=
    radv_upperbound hinj_c (fun x : CompDom inp_f g => f (compProj hinj_f x)) hη'
      (δ := ε / 3) (η := 1) (by linarith) zero_lt_one le_rfl (by linarith)
  rw [show (2 + 1 : ℝ) * (ε / 3) = ε by ring] at hComp_c
  have hlow_c := adv_lowerbound hinj_c hη' (by linarith) ⟨T_c, hComp_c⟩
  have hcomp_adv := (composition_adversary hinj_f hinj_g f g hμ hν₀ hν₁ hsupp₀ hsupp₁).1
    ε (le_of_lt hε0) (by linarith)
  have hτ_pos : 0 < τ := by
    have := Real.sqrt_lt_sqrt (le_of_lt hε0) hεε'; dsimp only [τ]; nlinarith
  have hrt : Real.sqrt τ = Real.sqrt ε' - Real.sqrt ε := by
    dsimp only [τ]; exact Real.sqrt_sq (by linarith [Real.sqrt_le_sqrt (le_of_lt hεε')])
  have hsum : Real.sqrt ε + Real.sqrt τ < 1 := by
    rw [hrt, show Real.sqrt ε + (Real.sqrt ε' - Real.sqrt ε) = Real.sqrt ε' by ring]
    simpa using Real.sqrt_lt_sqrt (by linarith) (by linarith : ε' < 1)
  have hτ1 : τ < 1 := by
    have : Real.sqrt τ < 1 := by linarith [Real.sqrt_nonneg ε]
    nlinarith [Real.sq_sqrt (le_of_lt hτ_pos), Real.sqrt_nonneg τ]
  have hsq_eq : (Real.sqrt ε + Real.sqrt τ) ^ 2 = ε' := by
    rw [hrt, show Real.sqrt ε + (Real.sqrt ε' - Real.sqrt ε) = Real.sqrt ε' by ring,
      Real.sq_sqrt (by linarith)]
  have hne_f : (validGramSet (fun z => {f z}) μ ε).Nonempty :=
    ⟨funcAgreeMat f, funcAgreeMat_mem_validGramSet f hμ (le_of_lt hε0)⟩
  obtain ⟨_, _, _, hQ_f_le⟩ := adv_upperbound hinj_f hμ (le_of_lt hε0)
    (by linarith : ε < 1) hτ_pos hτ1 hsum hne_f
  rw [hsq_eq] at hQ_f_le
  have hsf_nn : 0 ≤ sfAdv inp_g g ν₀ ν₁ := by
    linarith [(dual_sfadv_hardness hinj_g g hν₀ hν₁ hsupp₀ hsupp₁).2.2.1]
  have hAdv_ge : (τ / 4) * (distQueryComplexity inp_f (fun z => {f z}) μ ε' : ℝ) ≤
      distAdv inp_f (fun z => {f z}) μ ε := by
    have hmul := mul_le_mul_of_nonneg_left hQ_f_le (by positivity : 0 ≤ τ / 4)
    have hsimp : τ / 4 * (4 / τ * distAdv inp_f (fun z => {f z}) μ ε) =
        distAdv inp_f (fun z => {f z}) μ ε := by have := ne_of_gt hτ_pos; field_simp
    linarith
  linarith [mul_le_mul_of_nonneg_right hAdv_ge hsf_nn]

/-- Theorem 7.11 (`thm:composition-distributional-query`). -/
theorem composition_distributional_query {Dom_f Dom_g ι_g Ω : Type*} {n : ℕ}
    [Fintype Dom_f] [Fintype Dom_g] [DecidableEq Dom_g] [Fintype ι_g] [DecidableEq ι_g] [Fintype Ω]
    {inp_f : Dom_f → Fin n → Bool} (hinj_f : Function.Injective inp_f)
    {inp_g : Dom_g → ι_g → Bool} (hinj_g : Function.Injective inp_g)
    (f : Dom_f → Ω) (g : Dom_g → Bool)
    {μ : Dom_f → ℝ} (hμ : IsProbDist μ) {ν₀ ν₁ : Dom_g → ℝ} (hν₀ : IsProbDist ν₀)
    (hν₁ : IsProbDist ν₁) (hsupp₀ : ∀ a, g a ≠ false → ν₀ a = 0)
    (hsupp₁ : ∀ a, g a ≠ true → ν₁ a = 0) :
    (∀ {ε ε' : ℝ}, 0 < ε → ε < ε' → ε' < 1 / 2 →
      let τ : ℝ := (Real.sqrt ε' - Real.sqrt ε) ^ 2
      (τ / 8) * (distQueryComplexity inp_f (fun z => {f z}) μ ε' : ℝ) * sfAdv inp_g g ν₀ ν₁ ≤
        (distQueryComplexity (compInp inp_f inp_g g)
          (fun x => {f (compProj hinj_f x)}) (compDist hinj_f μ ν₀ ν₁) ε : ℝ)) ∧
    (∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
      let ε'' : ℝ := (ε + 1 / 2) / 2
      let c₁ : ℝ := (Real.sqrt ε'' - Real.sqrt ε) ^ 2 / 8
      let c₂ : ℝ := 192 * (1 - ε / 3) / ε
      0 < c₁ ∧ 0 < c₂ ∧
      (∀ k : ℕ,
        let hinj_t := trivInp_injective (Nat.succ_pos k : 0 < k + 1)
        c₁ * sfAdv inp_g g ν₀ ν₁ ≤
          (distQueryComplexity (compInp (trivInp (k + 1)) inp_g g)
            (fun x => {trivFn (compProj hinj_t x)}) (compDist hinj_t trivMu ν₀ ν₁) ε : ℝ)) ∧
      (∀ η_tol : ℝ, 0 < η_tol → ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
        let hinj_t := trivInp_injective (Nat.succ_pos k : 0 < k + 1)
        (distQueryComplexity (compInp (trivInp (k + 1)) inp_g g)
          (fun x => {trivFn (compProj hinj_t x)}) (compDist hinj_t trivMu ν₀ ν₁) ε : ℝ) ≤
            c₂ * sfAdv inp_g g ν₀ ν₁ + η_tol)) := by
  refine ⟨fun hε0 hεε' hε'1 =>
    composition_distributional_query_lower hinj_f hinj_g f g hμ hν₀ hν₁ hsupp₀ hsupp₁ hε0 hεε' hε'1,
    ?_⟩
  intro ε hε0 hε1 ε'' c₁ c₂
  have hε''_gt : ε < ε'' := by dsimp only [ε'']; linarith
  have hε''_lt : ε'' < 1 / 2 := by dsimp only [ε'']; linarith
  have hc₁_pos : 0 < c₁ := by
    have := Real.sqrt_lt_sqrt (le_of_lt hε0) hε''_gt; dsimp only [c₁]; nlinarith
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; exact div_pos (by linarith) hε0
  have hsf_nn : 0 ≤ sfAdv inp_g g ν₀ ν₁ := by
    linarith [(dual_sfadv_hardness hinj_g g hν₀ hν₁ hsupp₀ hsupp₁).2.2.1]
  refine ⟨hc₁_pos, hc₂_pos, fun k => ?_, fun η_tol hη_tol => ?_⟩
  · have hm : 0 < k + 1 := Nat.succ_pos k
    have hinj_t := trivInp_injective hm
    have h1 := composition_distributional_query_lower hinj_t hinj_g trivFn g trivMu_isProbDist
      hν₀ hν₁ hsupp₀ hsupp₁ hε0 hε''_gt hε''_lt
    have hQ1 : (1 : ℝ) ≤ (distQueryComplexity (trivInp (k + 1)) (fun b => {trivFn b}) trivMu ε'' :
        ℝ) := by exact_mod_cast triv_distQueryComplexity_ge_one hm (by linarith) hε''_lt
    have hmul : c₁ * 1 * sfAdv inp_g g ν₀ ν₁ ≤
        c₁ * (distQueryComplexity (trivInp (k + 1)) (fun b => {trivFn b}) trivMu ε'' : ℝ) *
          sfAdv inp_g g ν₀ ν₁ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ1 (le_of_lt hc₁_pos)) hsf_nn
    have h2 := hmul.trans h1
    simp only [c₁, mul_one] at h2 ⊢
    refine h2.trans_eq ?_
    apply congrArg (Nat.cast (R := ℝ))
    apply distQueryComplexity_fintype_irrel
  · have htend := composition_triv_tightness hinj_g g hν₀ hν₁ hsupp₀ hsupp₁
      (ε := ε / 3) (by linarith) (by linarith)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (η_tol / c₂) (div_pos hη_tol hc₂_pos)
    refine ⟨N, fun k hk => ?_⟩
    have hinj_t : Function.Injective (trivInp (k + 1)) := trivInp_injective (Nat.succ_pos k)
    have hηk : IsProbDist (compDist hinj_t (g := g) trivMu ν₀ ν₁) := by
      have h := compDist_isProbDist hinj_t (g := g) trivMu_isProbDist hν₀ hν₁ hsupp₀ hsupp₁
      exact ⟨h.1, by rw [← h.2]; congr 1; ext x; simp⟩
    have hQ_up := (radv_query_comparison_decision (compInp_injective hinj_g g)
      (fun x : CompDom (trivInp (k + 1)) g => trivFn (compProj hinj_t x)) hηk hε0 hε1).2
    set r : ℝ := relaxedAdv (compInp (trivInp (k + 1)) inp_g g)
      (fun x : CompDom (trivInp (k + 1)) g => trivFn (compProj hinj_t x))
      (compDist hinj_t trivMu ν₀ ν₁) (ε / 3)
    have hle_ratio : r / (1 - ε / 3) ≤ sfAdv inp_g g ν₀ ν₁ + η_tol / c₂ := by
      have hdist := hN k hk; rw [Real.dist_eq] at hdist; linarith [(abs_lt.mp hdist).2]
    have hmul := mul_le_mul_of_nonneg_left hle_ratio (le_of_lt hc₂_pos)
    have hL_eq : c₂ * (r / (1 - ε / 3)) = 192 * r / ε := by
      dsimp only [c₂]
      have h1 : 1 - ε / 3 ≠ 0 := by linarith
      have h2 : ε ≠ 0 := ne_of_gt hε0
      have h3 : 3 - ε ≠ 0 := by linarith
      field_simp
    have hR_eq : c₂ * (sfAdv inp_g g ν₀ ν₁ + η_tol / c₂) = c₂ * sfAdv inp_g g ν₀ ν₁ + η_tol := by
      have hne : c₂ ≠ 0 := ne_of_gt hc₂_pos; field_simp
    linarith

end QueryComposition
end
end Papers.arxiv_2610_06835
