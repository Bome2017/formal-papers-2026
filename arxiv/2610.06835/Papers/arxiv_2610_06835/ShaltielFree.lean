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

public import Papers.arxiv_2610_06835.RelaxedAdversary

/-!
# Shaltiel-Free Distributional Adversary (Section 6.2)

This file formalizes Section 6.2 of *Distributional Quantum Query Complexity*
(Ben-David & Ebtehaj, arXiv:2610.06835):

- `balancedDist`, `bilinNu`, and `sfAdv` (`def:sfadv`).
- `sfadv_monotonicity` (`lemma:sfadv-monotonicity`): monotonicity of `rAdv_δ^ν(g) / (1 - δ)` in
  `δ ∈ [0, 1)`.
- `dual_sfadv_hardness` (`lem:dual-sfadv-hardness`): spectral-norm dual and normalized quotient
  dual characterizations of `sfAdv`, together with attainment by a real symmetric matrix.
-/

open scoped Matrix MatrixOrder ComplexOrder BigOperators
open Matrix Cslib.Quantum

namespace Papers.arxiv_2610_06835

public section

/-! ### Balanced distribution, bilinear form, and definition (`def:sfadv`) -/

section DefAndMono

/-- The balanced mixture `ν = (ν₀ + ν₁) / 2` of two distributions on `Dom`. -/
@[expose] noncomputable def balancedDist {Dom : Type*} (ν₀ ν₁ : Dom → ℝ) (x : Dom) : ℝ :=
  (ν₀ x + ν₁ x) / 2

lemma balancedDist_apply {Dom : Type*} (ν₀ ν₁ : Dom → ℝ) (x : Dom) :
    balancedDist ν₀ ν₁ x = (ν₀ x + ν₁ x) / 2 := rfl

lemma balancedDist_isProbDist {Dom : Type*} [Fintype Dom] {ν₀ ν₁ : Dom → ℝ}
    (hν₀ : IsProbDist ν₀) (hν₁ : IsProbDist ν₁) :
    IsProbDist (balancedDist ν₀ ν₁) := by
  refine ⟨fun x => by dsimp only [balancedDist]; linarith [hν₀.1 x, hν₁.1 x], ?_⟩
  simp only [balancedDist, add_div, Finset.sum_add_distrib, ← Finset.sum_div, hν₀.2, hν₁.2]
  norm_num

variable {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]

/-- The bilinear form `⟨ν₀|Γ|ν₁⟩ = ∑_{x,y} √(ν₀ x) Γ(x,y) √(ν₁ y)` for real distribution
vectors `|ν₀⟩, |ν₁⟩`. -/
@[expose] noncomputable def bilinNu (Γ : Matrix Dom Dom ℂ) (ν₀ ν₁ : Dom → ℝ) : ℂ :=
  ∑ x : Dom, ∑ y : Dom, (Real.sqrt (ν₀ x) : ℂ) * Γ x y * (Real.sqrt (ν₁ y) : ℂ)

omit [DecidableEq Dom] in
lemma bilinNu_def (Γ : Matrix Dom Dom ℂ) (ν₀ ν₁ : Dom → ℝ) :
    bilinNu Γ ν₀ ν₁ =
      ∑ x : Dom, ∑ y : Dom, (Real.sqrt (ν₀ x) : ℂ) * Γ x y * (Real.sqrt (ν₁ y) : ℂ) := rfl

/-- Definition 6.7 (`def:sfadv`): the Shaltiel-free distributional adversary measure
`sfAdv^{(ν₀, ν₁)}(g) := inf_{δ ∈ [0, 1)} rAdv_δ^ν(g) / (1 - δ)` where `ν = (ν₀ + ν₁) / 2`. -/
@[expose] noncomputable def sfAdv
    (inp : Dom → ι → Bool) (g : Dom → Bool) (ν₀ ν₁ : Dom → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ δ ∈ Set.Ico (0 : ℝ) 1,
    v = relaxedAdv inp g (balancedDist ν₀ ν₁) δ / (1 - δ)}

/-- Lemma 6.8 (`lemma:sfadv-monotonicity`): for `0 ≤ α < β < 1`,
`rAdv_β^ν(g) / (1 - β) ≤ rAdv_α^ν(g) / (1 - α)`. -/
theorem sfadv_monotonicity
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    (g : Dom → Bool) {ν₀ ν₁ : Dom → ℝ}
    (hν₀ : IsProbDist ν₀) (hν₁ : IsProbDist ν₁)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (hβ : β < 1) :
    relaxedAdv inp g (balancedDist ν₀ ν₁) β / (1 - β) ≤
      relaxedAdv inp g (balancedDist ν₀ ν₁) α / (1 - α) := by
  let ν := balancedDist ν₀ ν₁
  have hν : IsProbDist ν := balancedDist_isProbDist hν₀ hν₁
  obtain ⟨_, _, _, _, Ψ, hΨ_supp, hΨ_eq⟩ := radv_compact_restriction hinj g hν hα
  let c : ℝ := (1 - β) / (1 - α)
  have hc0 : 0 < c := div_pos (by linarith) (by linarith)
  have hc1 : c < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let Ψ' : Matrix Dom Dom ℂ := (c : ℂ) • Ψ + (((1 - c : ℝ) : ℂ)) • allOnes Dom
  have hΨ'_mem : Ψ' ∈ relaxedTargetSet g ν β := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
        hΨ_supp.1.1.eq, allOnes_isHermitian.eq]
    · ext x y
      have h1 := congr_fun (congr_fun hΨ_supp.1.2.1 x) y
      simp only [Ψ', Matrix.hadamard_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        allOnes_apply] at h1 ⊢
      calc ((c : ℂ) * Ψ x y + ((1 - c : ℝ) : ℂ) * 1) * funcAgreeMat g x y
          = (c : ℂ) * (Ψ x y * funcAgreeMat g x y) +
              ((1 - c : ℝ) : ℂ) * funcAgreeMat g x y := by ring
        _ = (c : ℂ) * funcAgreeMat g x y + ((1 - c : ℝ) : ℂ) * funcAgreeMat g x y := by rw [h1]
        _ = funcAgreeMat g x y := by push_cast; ring
    · have hsplit : Ψ' ⊙ funcDisagreeMat g ⊙ distProj ν =
          (c : ℂ) • (Ψ ⊙ funcDisagreeMat g ⊙ distProj ν) +
          (((1 - c : ℝ) : ℂ)) • (distProj ν ⊙ funcDisagreeMat g) := by
        ext x y
        simp only [Ψ', Matrix.hadamard_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          allOnes_apply]
        ring
      have hdp_tn : (distProj ν).traceNorm = 1 := by
        rw [PosSemidef.traceNorm_eq_trace_re (distProj_posSemidef ν),
          distProj_trace hν, Complex.one_re]
      have hdis_tn : (distProj ν ⊙ funcDisagreeMat g).traceNorm ≤ 1 := by
        calc (distProj ν ⊙ funcDisagreeMat g).traceNorm
            ≤ (distProj ν).traceNorm := traceNorm_hadamard_decision_disagree_le g (distProj ν)
          _ = 1 := hdp_tn
      rw [hsplit]
      calc ((c : ℂ) • (Ψ ⊙ funcDisagreeMat g ⊙ distProj ν) +
              (((1 - c : ℝ) : ℂ)) • (distProj ν ⊙ funcDisagreeMat g)).traceNorm
          ≤ ((c : ℂ) • (Ψ ⊙ funcDisagreeMat g ⊙ distProj ν)).traceNorm +
            ((((1 - c : ℝ) : ℂ)) • (distProj ν ⊙ funcDisagreeMat g)).traceNorm :=
            Matrix.traceNorm_add_le _ _
        _ = c * (Ψ ⊙ funcDisagreeMat g ⊙ distProj ν).traceNorm +
            (1 - c) * (distProj ν ⊙ funcDisagreeMat g).traceNorm := by
            rw [Matrix.traceNorm_smul, Matrix.traceNorm_smul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt hc0), Real.norm_of_nonneg (by linarith)]
        _ ≤ c * α + (1 - c) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hΨ_supp.1.2.2 (le_of_lt hc0))
              (mul_le_mul_of_nonneg_left hdis_tn (by linarith))
        _ = β := by
            dsimp only [c]
            have hne : 1 - α ≠ 0 := by linarith
            field_simp; ring
  have hsub_eq : allOnes Dom - Ψ' = (c : ℂ) • (allOnes Dom - Ψ) := by
    ext x y
    simp only [Ψ', Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      allOnes_apply]
    push_cast; ring
  have hdiag : ∀ x, (allOnes Dom - Ψ) x x = 0 := fun x => by
    have h1 := congr_fun (congr_fun hΨ_supp.1.2.1 x) x
    simp only [Matrix.hadamard_apply, funcAgreeMat_apply, ↓reduceIte,
      mul_one] at h1
    simp [allOnes_apply, h1]
  have hcov : FiltersCoverSupport ν (allOnes Dom - Ψ) (disagreeMat inp) := fun x y _ _ h =>
    filtersCover_disagreeMat_of_zeroDiag hinj hdiag x y h
  have hle : relaxedAdv inp g ν β ≤ c * relaxedAdv inp g ν α := by
    calc relaxedAdv inp g ν β
        ≤ distGamma2 ν (allOnes Dom - Ψ') (disagreeMat inp) :=
          relaxedAdv_le_of_mem hinj hν hΨ'_mem
      _ = distGamma2 ν ((c : ℂ) • (allOnes Dom - Ψ)) (disagreeMat inp) := by rw [hsub_eq]
      _ = |c| * distGamma2 ν (allOnes Dom - Ψ) (disagreeMat inp) :=
          distGamma2_smul hν c hcov
      _ = c * relaxedAdv inp g ν α := by
          rw [abs_of_pos hc0, hΨ_eq]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hmul : relaxedAdv inp g ν β * (1 - α) ≤ c * relaxedAdv inp g ν α * (1 - α) :=
    mul_le_mul_of_nonneg_right hle (by linarith)
  have hsimp : c * relaxedAdv inp g ν α * (1 - α) = relaxedAdv inp g ν α * (1 - β) := by
    dsimp only [c]
    have hne : 1 - α ≠ 0 := by linarith
    field_simp
  linarith

end DefAndMono

/-! ### Dual characterization of `sfAdv` (`lem:dual-sfadv-hardness`) -/

section DualHardness

variable {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]

/-- Helper: `‖⟨ν₀|Γ|ν₁⟩‖ ≤ opNorm Γ` for probability distributions `ν₀, ν₁`. -/
lemma norm_bilinNu_le_opNorm (Γ : Matrix Dom Dom ℂ) {ν₀ ν₁ : Dom → ℝ}
    (hν₀ : IsProbDist ν₀) (hν₁ : IsProbDist ν₁) :
    ‖bilinNu Γ ν₀ ν₁‖ ≤ opNorm Γ := by
  let u₀ : EuclideanSpace ℂ Dom := WithLp.toLp 2 fun x => (Real.sqrt (ν₀ x) : ℂ)
  let u₁ : EuclideanSpace ℂ Dom := WithLp.toLp 2 fun x => (Real.sqrt (ν₁ x) : ℂ)
  have hu₀ : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [u₀, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (hν₀.1 _)]
      exact hν₀.2
    nlinarith [norm_nonneg u₀]
  have hu₁ : ‖u₁‖ = 1 := by
    have hsq : ‖u₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [u₁, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (hν₁.1 _)]
      exact hν₁.2
    nlinarith [norm_nonneg u₁]
  have hinner : inner ℂ u₀ (applyMat Γ u₁) = bilinNu Γ ν₀ ν₁ := by
    rw [inner_eq_star_dotProduct_left, dotProduct]
    simp only [bilinNu, Pi.star_apply, u₀, Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (Real.sqrt (ν₀ x) : ℂ) * (Γ *ᵥ u₁.ofLp) x = _
    simp only [Matrix.mulVec, dotProduct, u₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  calc ‖bilinNu Γ ν₀ ν₁‖
      = ‖inner ℂ u₀ (applyMat Γ u₁)‖ := by rw [hinner]
    _ ≤ ‖u₀‖ * ‖applyMat Γ u₁‖ := norm_inner_le_norm u₀ (applyMat Γ u₁)
    _ ≤ ‖u₀‖ * (opNorm Γ * ‖u₁‖) :=
      mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℂ) Γ) u₁) (norm_nonneg _)
    _ = opNorm Γ := by rw [hu₀, hu₁]; ring

end DualHardness

/-- Helper: for Hermitian `Γ` and `ν₀, ν₁` supported on `g⁻¹(0), g⁻¹(1)`,
`⟨Γ, Δ_g ⊙ |ν⟩⟨ν|⟩ = Re ⟨ν₀|Γ|ν₁⟩` where `ν = (ν₀ + ν₁)/2`. -/
lemma hsInnerRe_funcDisagree_balancedDist {Dom : Type*} [Fintype Dom] {g : Dom → Bool}
    {Γ : Matrix Dom Dom ℂ} (hΓ_herm : Γ.IsHermitian)
    {ν₀ ν₁ : Dom → ℝ} (hν₀ : IsProbDist ν₀) (hν₁ : IsProbDist ν₁)
    (hsupp₀ : ∀ x, g x ≠ false → ν₀ x = 0) (hsupp₁ : ∀ x, g x ≠ true → ν₁ x = 0) :
    hsInnerRe Γ (funcDisagreeMat g ⊙ distProj (balancedDist ν₀ ν₁)) =
      (bilinNu Γ ν₀ ν₁).re := by
  have hsqrt_prod : ∀ x y : Dom, g x ≠ g y →
      Real.sqrt (balancedDist ν₀ ν₁ x) * Real.sqrt (balancedDist ν₀ ν₁ y) =
        if g x = false then Real.sqrt (ν₀ x) * Real.sqrt (ν₁ y) / 2
        else Real.sqrt (ν₁ x) * Real.sqrt (ν₀ y) / 2 := fun x y hne => by
    cases hx : g x <;> cases hy : g y
    · exact (hne (by rw [hx, hy])).elim
    · have h1 : balancedDist ν₀ ν₁ x = ν₀ x / 2 := by
        simp [balancedDist, hsupp₁ x (by simp [hx])]
      have h2 : balancedDist ν₀ ν₁ y = ν₁ y / 2 := by
        simp [balancedDist, hsupp₀ y (by simp [hy])]
      simp only [h1, h2, ↓reduceIte, Real.sqrt_div (hν₀.1 x), Real.sqrt_div (hν₁.1 y)]
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    · have h1 : balancedDist ν₀ ν₁ x = ν₁ x / 2 := by
        simp [balancedDist, hsupp₀ x (by simp [hx])]
      have h2 : balancedDist ν₀ ν₁ y = ν₀ y / 2 := by
        simp [balancedDist, hsupp₁ y (by simp [hy])]
      simp only [h1, h2, Bool.true_eq_false, ↓reduceIte, Real.sqrt_div (hν₁.1 x),
        Real.sqrt_div (hν₀.1 y)]
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    · exact (hne (by rw [hx, hy])).elim
  have hsum : hsInner Γ (funcDisagreeMat g ⊙ distProj (balancedDist ν₀ ν₁)) =
      (star (bilinNu Γ ν₀ ν₁) + bilinNu Γ ν₀ ν₁) / 2 := by
    rw [hsInner_eq_sum]
    have hsplit : ∑ x : Dom, ∑ y : Dom,
          star (Γ x y) * (funcDisagreeMat g ⊙ distProj (balancedDist ν₀ ν₁)) x y =
        (∑ x : Dom, ∑ y : Dom,
          (if g x = false ∧ g y = true then
            star (Γ x y) * (Real.sqrt (ν₀ x) : ℂ) * (Real.sqrt (ν₁ y) : ℂ) / 2 else 0)) +
        (∑ x : Dom, ∑ y : Dom,
          (if g x = true ∧ g y = false then
            star (Γ x y) * (Real.sqrt (ν₁ x) : ℂ) * (Real.sqrt (ν₀ y) : ℂ) / 2 else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Matrix.hadamard_apply, funcDisagreeMat_apply, distProj_apply]
      cases hx : g x <;> cases hy : g y
      · simp
      · have hne : g x ≠ g y := by simp [hx, hy]
        have hs := hsqrt_prod x y hne
        simp only [hx, ↓reduceIte] at hs
        have hsc : (Real.sqrt (balancedDist ν₀ ν₁ x) : ℂ) * (Real.sqrt (balancedDist ν₀ ν₁ y) : ℂ) =
            (Real.sqrt (ν₀ x) : ℂ) * (Real.sqrt (ν₁ y) : ℂ) / 2 := by
          exact_mod_cast hs
        simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte, one_mul, and_self,
          Bool.true_eq_false, add_zero]
        rw [hsc]; ring
      · have hne : g x ≠ g y := by simp [hx, hy]
        have hs := hsqrt_prod x y hne
        simp only [hx, Bool.true_eq_false, ↓reduceIte] at hs
        have hsc : (Real.sqrt (balancedDist ν₀ ν₁ x) : ℂ) * (Real.sqrt (balancedDist ν₀ ν₁ y) : ℂ) =
            (Real.sqrt (ν₁ x) : ℂ) * (Real.sqrt (ν₀ y) : ℂ) / 2 := by
          exact_mod_cast hs
        simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte, one_mul, and_self,
          false_and, zero_add]
        rw [hsc]; ring
      · simp
    have hterm1 : (∑ x : Dom, ∑ y : Dom,
          if g x = false ∧ g y = true then
            star (Γ x y) * (Real.sqrt (ν₀ x) : ℂ) * (Real.sqrt (ν₁ y) : ℂ) / 2 else 0) =
        star (bilinNu Γ ν₀ ν₁) / 2 := by
      simp only [bilinNu, star_sum, star_mul', Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hs0 : star (Real.sqrt (ν₀ x) : ℂ) = (Real.sqrt (ν₀ x) : ℂ) := by simp
      have hs1 : star (Real.sqrt (ν₁ y) : ℂ) = (Real.sqrt (ν₁ y) : ℂ) := by simp
      rw [hs0, hs1]
      by_cases h : g x = false ∧ g y = true
      · simp only [h.1, h.2, and_self, ↓reduceIte]; ring
      · simp only [h, ↓reduceIte]
        by_cases hx : g x = false
        · have hy : g y ≠ true := fun hy => h ⟨hx, hy⟩
          simp [hsupp₁ y hy]
        · simp [hsupp₀ x hx]
    have hterm2 : (∑ x : Dom, ∑ y : Dom,
          if g x = true ∧ g y = false then
            star (Γ x y) * (Real.sqrt (ν₁ x) : ℂ) * (Real.sqrt (ν₀ y) : ℂ) / 2 else 0) =
        bilinNu Γ ν₀ ν₁ / 2 := by
      rw [Finset.sum_comm]
      simp only [bilinNu, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hΓh : star (Γ y x) = Γ x y := congr_fun (congr_fun hΓ_herm.eq x) y
      by_cases h : g y = true ∧ g x = false
      · simp only [h.1, h.2, and_self, ↓reduceIte]
        rw [hΓh]; ring
      · simp only [h, ↓reduceIte]
        by_cases hx : g x = false
        · have hy : g y ≠ true := fun hy => h ⟨hy, hx⟩
          simp [hsupp₁ y hy]
        · simp [hsupp₀ x hx]
    rw [hsplit, hterm1, hterm2, add_div]
  rw [hsInnerRe_def, hsum]
  simp only [Complex.div_ofNat_re, Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

section DualHardnessCont

variable {Dom ι : Type*} [Fintype Dom] [DecidableEq Dom]

/-- Helper: rank-two feasible matrix `Γ₀ = |ν₀⟩⟨ν₁| + |ν₁⟩⟨ν₀|` has `opNorm Γ₀ = 1` and
`⟨ν₀|Γ₀|ν₁⟩ = 1`. -/
private lemma exists_rankTwo_sfAdv_witness {g : Dom → Bool} {ν₀ ν₁ : Dom → ℝ}
    (hν₀ : IsProbDist ν₀) (hν₁ : IsProbDist ν₁)
    (hsupp₀ : ∀ x, g x ≠ false → ν₀ x = 0) (hsupp₁ : ∀ x, g x ≠ true → ν₁ x = 0) :
    ∃ Γ₀ : Matrix Dom Dom ℂ,
      Γ₀.IsHermitian ∧ Γ₀ ⊙ funcDisagreeMat g = Γ₀ ∧
      opNorm Γ₀ = 1 ∧ bilinNu Γ₀ ν₀ ν₁ = 1 := by
  let u₀ : Dom → ℂ := fun x => (Real.sqrt (ν₀ x) : ℂ)
  let u₁ : Dom → ℂ := fun x => (Real.sqrt (ν₁ x) : ℂ)
  let Γ₀ : Matrix Dom Dom ℂ := Matrix.vecMulVec u₀ (star u₁) + Matrix.vecMulVec u₁ (star u₀)
  have horth : ∀ x : Dom, u₀ x * u₁ x = 0 := fun x => by
    cases hx : g x
    · simp [u₁, hsupp₁ x (by simp [hx])]
    · simp [u₀, hsupp₀ x (by simp [hx])]
  have hstar₀ : ∀ x : Dom, star (u₀ x) = u₀ x := fun x => by simp [u₀]
  have hstar₁ : ∀ x : Dom, star (u₁ x) = u₁ x := fun x => by simp [u₁]
  have hnorm₀ : ∑ x : Dom, u₀ x * u₀ x = 1 := by
    have : ∑ x : Dom, u₀ x * u₀ x = ((∑ x : Dom, ν₀ x : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => by
        simp only [u₀, ← Complex.ofReal_mul, Real.mul_self_sqrt (hν₀.1 x)]
    rw [this, hν₀.2, Complex.ofReal_one]
  have hnorm₁ : ∑ x : Dom, u₁ x * u₁ x = 1 := by
    have : ∑ x : Dom, u₁ x * u₁ x = ((∑ x : Dom, ν₁ x : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => by
        simp only [u₁, ← Complex.ofReal_mul, Real.mul_self_sqrt (hν₁.1 x)]
    rw [this, hν₁.2, Complex.ofReal_one]
  have hΓ₀_herm : Γ₀.IsHermitian := by
    ext x y
    simp only [Matrix.conjTranspose_apply, Γ₀, Matrix.add_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, hstar₀, hstar₁, star_add, star_mul']
    ring
  have hΓ₀_dis : Γ₀ ⊙ funcDisagreeMat g = Γ₀ := by
    ext x y
    simp only [Matrix.hadamard_apply, Γ₀, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      hstar₀, hstar₁, funcDisagreeMat_apply]
    by_cases h : g x = g y
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero]
      cases hx : g x
      · have hy : g y = false := h.symm.trans hx
        simp [u₁, hsupp₁ x (by simp [hx]), hsupp₁ y (by simp [hy])]
      · have hy : g y = true := h.symm.trans hx
        simp [u₀, hsupp₀ x (by simp [hx]), hsupp₀ y (by simp [hy])]
    · simp [h]
  have hbilin : bilinNu Γ₀ ν₀ ν₁ = 1 := by
    have h1 : bilinNu Γ₀ ν₀ ν₁ =
        (∑ x : Dom, u₀ x * u₀ x) * (∑ y : Dom, u₁ y * u₁ y) +
        (∑ x : Dom, u₀ x * u₁ x) * (∑ y : Dom, u₀ y * u₁ y) := by
      have hterm : ∀ x y : Dom,
          (Real.sqrt (ν₀ x) : ℂ) * Γ₀ x y * (Real.sqrt (ν₁ y) : ℂ) =
            (u₀ x * u₀ x) * (u₁ y * u₁ y) + (u₀ x * u₁ x) * (u₀ y * u₁ y) := fun x y => by
        simp only [Γ₀, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, hstar₀, hstar₁]
        change u₀ x * (u₀ x * u₁ y + u₁ x * u₀ y) * u₁ y = _
        ring
      calc bilinNu Γ₀ ν₀ ν₁
          = ∑ x : Dom, ∑ y : Dom,
              ((u₀ x * u₀ x) * (u₁ y * u₁ y) + (u₀ x * u₁ x) * (u₀ y * u₁ y)) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y
        _ = (∑ x : Dom, ∑ y : Dom, (u₀ x * u₀ x) * (u₁ y * u₁ y)) +
            (∑ x : Dom, ∑ y : Dom, (u₀ x * u₁ x) * (u₀ y * u₁ y)) := by
            simp_rw [Finset.sum_add_distrib]
        _ = (∑ x : Dom, u₀ x * u₀ x) * (∑ y : Dom, u₁ y * u₁ y) +
            (∑ x : Dom, u₀ x * u₁ x) * (∑ y : Dom, u₀ y * u₁ y) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hzero : ∑ x : Dom, u₀ x * u₁ x = 0 := Finset.sum_eq_zero fun x _ => horth x
    rw [h1, hnorm₀, hnorm₁, hzero]; ring
  have hop_le : opNorm Γ₀ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    change ‖applyMat Γ₀ v‖ ≤ 1 * ‖v‖
    let a : ℂ := ∑ y : Dom, u₁ y * v.ofLp y
    let b : ℂ := ∑ y : Dom, u₀ y * v.ofLp y
    have hmv : ∀ x : Dom, (applyMat Γ₀ v).ofLp x = a * u₀ x + b * u₁ x := fun x => by
      change (Γ₀ *ᵥ v.ofLp) x = a * u₀ x + b * u₁ x
      simp only [Matrix.mulVec, dotProduct, Γ₀, Matrix.add_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, hstar₀, hstar₁, add_mul, Finset.sum_add_distrib, a, b, Finset.sum_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun y _ => by ring
    have hsq : ‖applyMat Γ₀ v‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ x : Dom, ‖(applyMat Γ₀ v).ofLp x‖ ^ 2 =
          ‖a‖ ^ 2 * ν₀ x + ‖b‖ ^ 2 * ν₁ x := fun x => by
        rw [hmv x]
        cases hx : g x
        · have hu1 : u₁ x = 0 := by simp [u₁, hsupp₁ x (by simp [hx])]
          have h1 : ν₁ x = 0 := hsupp₁ x (by simp [hx])
          rw [hu1, h1, mul_zero, add_zero, mul_zero, add_zero, norm_mul, mul_pow]
          simp only [u₀, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (hν₀.1 x)]
        · have hu0 : u₀ x = 0 := by simp [u₀, hsupp₀ x (by simp [hx])]
          have h0 : ν₀ x = 0 := hsupp₀ x (by simp [hx])
          rw [hu0, h0, mul_zero, zero_add, mul_zero, zero_add, norm_mul, mul_pow]
          simp only [u₁, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (hν₁.1 x)]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hν₀.2, hν₁.2, mul_one]
    have hcs : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      let v₀ : EuclideanSpace ℂ Dom := WithLp.toLp 2 fun x => if g x = false then v.ofLp x else 0
      let v₁ : EuclideanSpace ℂ Dom := WithLp.toLp 2 fun x => if g x = true then v.ofLp x else 0
      let e₀ : EuclideanSpace ℂ Dom := WithLp.toLp 2 u₀
      let e₁ : EuclideanSpace ℂ Dom := WithLp.toLp 2 u₁
      have he₀ : ‖e₀‖ = 1 := by
        have h : ‖e₀‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [e₀, u₀, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (hν₀.1 _)]
          exact hν₀.2
        nlinarith [norm_nonneg e₀]
      have he₁ : ‖e₁‖ = 1 := by
        have h : ‖e₁‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [e₁, u₁, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (hν₁.1 _)]
          exact hν₁.2
        nlinarith [norm_nonneg e₁]
      have ha_eq : a = inner ℂ e₁ v₁ := by
        rw [inner_eq_star_dotProduct_left, dotProduct]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [e₁, v₁, Pi.star_apply, hstar₁]
        cases hy : g y
        · simp [u₁, hsupp₁ y (by simp [hy])]
        · simp
      have hb_eq : b = inner ℂ e₀ v₀ := by
        rw [inner_eq_star_dotProduct_left, dotProduct]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [e₀, v₀, Pi.star_apply, hstar₀]
        cases hy : g y
        · simp
        · simp [u₀, hsupp₀ y (by simp [hy])]
      have ha_le : ‖a‖ ≤ ‖v₁‖ := by
        rw [ha_eq]
        simpa [he₁] using norm_inner_le_norm e₁ v₁
      have hb_le : ‖b‖ ≤ ‖v₀‖ := by
        rw [hb_eq]
        simpa [he₀] using norm_inner_le_norm e₀ v₀
      have hv_split : ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [v₀, v₁]
        cases g y <;> simp
      have ha2 : ‖a‖ ^ 2 ≤ ‖v₁‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha_le 2
      have hb2 : ‖b‖ ^ 2 ≤ ‖v₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb_le 2
      linarith
    have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq ▸ hcs)
    simpa [one_mul] using hle
  have hop_ge : 1 ≤ opNorm Γ₀ := by
    have h := norm_bilinNu_le_opNorm Γ₀ hν₀ hν₁
    rw [hbilin, norm_one] at h
    exact h
  exact ⟨Γ₀, hΓ₀_herm, hΓ₀_dis, le_antisymm hop_le hop_ge, hbilin⟩

/-- Lemma 6.9 (`lem:dual-sfadv-hardness`): dual characterizations of `sfAdv`:
1. Bounded-filter spectral-norm dual:
   `sfAdv = max {‖Γ‖ | Γ = Γ†, Γ ⊙ Δ_g = Γ, max_i ‖Γ ⊙ Δ_i‖ ≤ 1, ⟨ν₀|Γ|ν₁⟩ = ‖Γ‖}`.
2. Normalized quotient dual:
   `sfAdv = max {1 / sup_i ‖Γ ⊙ Δ_i‖ | Γ = Γ†, Γ ⊙ Δ_g = Γ, ⟨ν₀|Γ|ν₁⟩ = ‖Γ‖ = 1}`.
3. Attainment by a real symmetric matrix `Γ` (with `1 ≤ sfAdv`). -/
theorem dual_sfadv_hardness
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    (g : Dom → Bool) {ν₀ ν₁ : Dom → ℝ}
    (hν₀ : IsProbDist ν₀) (hν₁ : IsProbDist ν₁)
    (hsupp₀ : ∀ x, g x ≠ false → ν₀ x = 0) (hsupp₁ : ∀ x, g x ≠ true → ν₁ x = 0) :
    let filtSup : Matrix Dom Dom ℂ → ℝ := fun Γ =>
      sSup (Set.range fun i : ι => opNorm (Γ ⊙ disagreeMat inp i))
    let S_spec : Set (Matrix Dom Dom ℂ) :=
      {Γ : Matrix Dom Dom ℂ | Γ.IsHermitian ∧ Γ ⊙ funcDisagreeMat g = Γ ∧
        (∀ i : ι, opNorm (Γ ⊙ disagreeMat inp i) ≤ 1) ∧ bilinNu Γ ν₀ ν₁ = (opNorm Γ : ℂ)}
    let S_quot : Set (Matrix Dom Dom ℂ) :=
      {Γ : Matrix Dom Dom ℂ | Γ.IsHermitian ∧ Γ ⊙ funcDisagreeMat g = Γ ∧
        bilinNu Γ ν₀ ν₁ = 1 ∧ opNorm Γ = 1}
    sfAdv inp g ν₀ ν₁ = sSup {v : ℝ | ∃ Γ ∈ S_spec, v = opNorm Γ} ∧
    sfAdv inp g ν₀ ν₁ = sSup {v : ℝ | ∃ Γ ∈ S_quot, v = 1 / filtSup Γ} ∧
    1 ≤ sfAdv inp g ν₀ ν₁ ∧
    ∃ Γ ∈ S_quot,
      (∀ x y : Dom, (Γ x y).im = 0) ∧ Γᵀ = Γ ∧
      0 < filtSup Γ ∧ 1 / filtSup Γ = sfAdv inp g ν₀ ν₁ := by
  intro filtSup S_spec S_quot
  let ν := balancedDist ν₀ ν₁
  have hν : IsProbDist ν := balancedDist_isProbDist hν₀ hν₁
  let L : Set (Matrix Dom Dom ℂ) :=
    {Γ : Matrix Dom Dom ℂ | Γ.IsHermitian ∧ Γ ⊙ funcDisagreeMat g = Γ ∧
      ∀ i : ι, opNorm (Γ ⊙ disagreeMat inp i) ≤ 1}
  have hL_sub_q : L ⊆ queryAdvSet inp := by
    intro Γ hΓ
    refine ⟨hΓ.1, fun x => ?_, hΓ.2.2⟩
    have h0 := congr_fun (congr_fun hΓ.2.1 x) x
    simp only [Matrix.hadamard_apply, funcDisagreeMat_apply] at h0
    simp at h0
    exact h0.symm
  have hL_closed : IsClosed L := by
    have hEq : L = queryAdvSet inp ∩ {Γ : Matrix Dom Dom ℂ | Γ ⊙ funcDisagreeMat g = Γ} := by
      ext Γ
      constructor
      · intro hΓ; exact ⟨hL_sub_q hΓ, hΓ.2.1⟩
      · rintro ⟨hq, hd⟩; exact ⟨hq.1, hd, hq.2.2⟩
    rw [hEq]
    have hq_comp : IsCompact (queryAdvSet inp) := (equiv_avg_gamma2_query hinj).1
    have hcont : Continuous (fun Γ : Matrix Dom Dom ℂ => Γ ⊙ funcDisagreeMat g) :=
      continuous_matrix fun x y =>
        ((continuous_apply y).comp (continuous_apply x)).mul continuous_const
    exact hq_comp.isClosed.inter (isClosed_eq hcont continuous_id)
  have hL_comp : IsCompact L :=
    (equiv_avg_gamma2_query hinj).1.of_isClosed_subset hL_closed hL_sub_q
  have hL_ne : L.Nonempty := ⟨0, Matrix.isHermitian_zero, by ext; simp, fun _ => by simp⟩
  have hL_conv : Convex ℝ L := by
    intro Γ₁ hΓ₁ Γ₂ hΓ₂ a b ha hb hab
    have hq := (equiv_avg_gamma2_query hinj).2.1 (hL_sub_q hΓ₁) (hL_sub_q hΓ₂) ha hb hab
    refine ⟨hq.1, ?_, hq.2.2⟩
    ext x y
    have h1 := congr_fun (congr_fun hΓ₁.2.1 x) y
    have h2 := congr_fun (congr_fun hΓ₂.2.1 x) y
    simp only [Matrix.hadamard_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul] at h1 h2 ⊢
    calc ((a : ℂ) * Γ₁ x y + (b : ℂ) * Γ₂ x y) * funcDisagreeMat g x y
        = (a : ℂ) * (Γ₁ x y * funcDisagreeMat g x y) +
            (b : ℂ) * (Γ₂ x y * funcDisagreeMat g x y) := by ring
      _ = (a : ℂ) * Γ₁ x y + (b : ℂ) * Γ₂ x y := by rw [h1, h2]
  -- Continuity of Γ ↦ hsInnerRe Γ (Δ_g ⊙ |ν⟩⟨ν|) and Γ ↦ opNorm Γ
  have hcont_in : Continuous (fun Γ : Matrix Dom Dom ℂ =>
      hsInnerRe Γ (funcDisagreeMat g ⊙ distProj ν)) := by
    have hEq : (fun Γ : Matrix Dom Dom ℂ =>
        hsInnerRe Γ (funcDisagreeMat g ⊙ distProj ν)) = fun Γ =>
        (∑ x : Dom, ∑ y : Dom, star (Γ x y) * (funcDisagreeMat g ⊙ distProj ν) x y).re := by
      ext Γ; simp [hsInnerRe_def, hsInner_eq_sum]
    rw [hEq]; fun_prop
  have hcont_op : Continuous (opNorm : Matrix Dom Dom ℂ → ℝ) := continuous_opNorm
  -- Objective for Sion's minimax in EReal: f Γ r = r * (⟨Γ, Δ_g ⊙ |ν⟩⟨ν|⟩ - ‖Γ‖) + ‖Γ‖
  let obj : Matrix Dom Dom ℂ → ℝ → ℝ := fun Γ r =>
    r * (hsInnerRe Γ (funcDisagreeMat g ⊙ distProj ν) - opNorm Γ) + opNorm Γ
  have hobj_lin_in : ∀ (Γ₁ Γ₂ : Matrix Dom Dom ℂ) (a b : ℝ),
      hsInnerRe (a • Γ₁ + b • Γ₂) (funcDisagreeMat g ⊙ distProj ν) =
        a * hsInnerRe Γ₁ (funcDisagreeMat g ⊙ distProj ν) +
        b * hsInnerRe Γ₂ (funcDisagreeMat g ⊙ distProj ν) := fun Γ₁ Γ₂ a b => by
    have hsmul : ∀ (c : ℝ) (M : Matrix Dom Dom ℂ), c • M = (c : ℂ) • M := fun c M => by
      ext i j; simp [Complex.real_smul]
    simp only [hsmul, hsInnerRe_def, hsInner_add_left, hsInner_smul_left, Complex.star_def,
      Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hop_conv : ∀ (Γ₁ Γ₂ : Matrix Dom Dom ℂ) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      opNorm (a • Γ₁ + b • Γ₂) ≤ a * opNorm Γ₁ + b * opNorm Γ₂ := fun Γ₁ Γ₂ a b ha hb => by
    have hsmul : ∀ (c : ℝ) (M : Matrix Dom Dom ℂ), c • M = (c : ℂ) • M := fun c M => by
      ext i j; simp [Complex.real_smul]
    rw [hsmul, hsmul]
    calc opNorm ((a : ℂ) • Γ₁ + (b : ℂ) • Γ₂)
        ≤ opNorm ((a : ℂ) • Γ₁) + opNorm ((b : ℂ) • Γ₂) := opNorm_add_le _ _
      _ = a * opNorm Γ₁ + b * opNorm Γ₂ := by
          rw [opNorm_smul, opNorm_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsion := sion_minimax_ereal hL_ne hL_conv hL_comp (convex_Ici (1 : ℝ)) (f := obj)
    (fun r _ => (continuous_const.mul (hcont_in.sub hcont_op) |>.add hcont_op).continuousOn
      |>.upperSemicontinuousOn)
    (fun r hr => fun t => by
      intro Γ₁ hΓ₁ Γ₂ hΓ₂ a b ha hb hab
      refine ⟨hL_conv hΓ₁.1 hΓ₂.1 ha hb hab, ?_⟩
      dsimp only [obj] at hΓ₁ hΓ₂ ⊢
      have hr1 : 1 ≤ r := hr
      have hsub_le : (r - 1) * opNorm (a • Γ₁ + b • Γ₂) ≤
          (r - 1) * (a * opNorm Γ₁ + b * opNorm Γ₂) :=
        mul_le_mul_of_nonneg_left (hop_conv Γ₁ Γ₂ ha hb) (by linarith)
      have h1 : a * t ≤ a * (r * (hsInnerRe Γ₁ (funcDisagreeMat g ⊙ distProj ν) - opNorm Γ₁) +
          opNorm Γ₁) := mul_le_mul_of_nonneg_left hΓ₁.2 ha
      have h2 : b * t ≤ b * (r * (hsInnerRe Γ₂ (funcDisagreeMat g ⊙ distProj ν) - opNorm Γ₂) +
          opNorm Γ₂) := mul_le_mul_of_nonneg_left hΓ₂.2 hb
      have ht : t = a * t + b * t := by rw [← add_mul, hab, one_mul]
      rw [hobj_lin_in Γ₁ Γ₂ a b]
      linarith)
    (fun Γ _ => ((continuous_id.mul continuous_const).add continuous_const).continuousOn
      |>.lowerSemicontinuousOn)
    (fun Γ _ => fun t => by
      intro r₁ hr₁ r₂ hr₂ a b ha hb hab
      refine ⟨convex_Ici (1 : ℝ) hr₁.1 hr₂.1 ha hb hab, ?_⟩
      dsimp only [obj] at hr₁ hr₂ ⊢
      have h1 : a * (r₁ * (hsInnerRe Γ (funcDisagreeMat g ⊙ distProj ν) - opNorm Γ) + opNorm Γ) ≤
          a * t := mul_le_mul_of_nonneg_left hr₁.2 ha
      have h2 : b * (r₂ * (hsInnerRe Γ (funcDisagreeMat g ⊙ distProj ν) - opNorm Γ) + opNorm Γ) ≤
          b * t := mul_le_mul_of_nonneg_left hr₂.2 hb
      have ht : t = a * t + b * t := by rw [← add_mul, hab, one_mul]
      have hlin : (a * r₁ + b * r₂) * (hsInnerRe Γ (funcDisagreeMat g ⊙ distProj ν) - opNorm Γ) +
          opNorm Γ =
          a * (r₁ * (hsInnerRe Γ (funcDisagreeMat g ⊙ distProj ν) - opNorm Γ) + opNorm Γ) +
          b * (r₂ * (hsInnerRe Γ (funcDisagreeMat g ⊙ distProj ν) - opNorm Γ) + opNorm Γ) := by
        have h' : (a + b) * opNorm Γ = opNorm Γ := by rw [hab, one_mul]
        linarith
      simp only [smul_eq_mul]
      linarith)
  -- Helper: for Γ ∈ L, ⟨Γ, Δ_g ⊙ |ν⟩⟨ν|⟩ ≤ opNorm Γ, with equality iff bilinNu Γ ν₀ ν₁ = opNorm Γ
  have hle_op : ∀ Γ ∈ L, hsInnerRe Γ (funcDisagreeMat g ⊙ distProj ν) ≤ opNorm Γ := fun Γ hΓ => by
    rw [hsInnerRe_funcDisagree_balancedDist hΓ.1 hν₀ hν₁ hsupp₀ hsupp₁]
    exact (Complex.re_le_norm _).trans (norm_bilinNu_le_opNorm Γ hν₀ hν₁)
  have heq_iff : ∀ Γ ∈ L,
      hsInnerRe Γ (funcDisagreeMat g ⊙ distProj ν) = opNorm Γ ↔
        bilinNu Γ ν₀ ν₁ = (opNorm Γ : ℂ) := fun Γ hΓ => by
    rw [hsInnerRe_funcDisagree_balancedDist hΓ.1 hν₀ hν₁ hsupp₀ hsupp₁]
    constructor
    · intro hre
      have hnorm : ‖bilinNu Γ ν₀ ν₁‖ ≤ opNorm Γ := norm_bilinNu_le_opNorm Γ hν₀ hν₁
      have hsq : (bilinNu Γ ν₀ ν₁).re ^ 2 + (bilinNu Γ ν₀ ν₁).im ^ 2 = ‖bilinNu Γ ν₀ ν₁‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hle_sq : ‖bilinNu Γ ν₀ ν₁‖ ^ 2 ≤ (opNorm Γ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hre_sq : (bilinNu Γ ν₀ ν₁).re ^ 2 = (opNorm Γ) ^ 2 := by rw [hre]
      have him0 : (bilinNu Γ ν₀ ν₁).im = 0 := by nlinarith
      exact Complex.ext hre him0
    · intro h; rw [h, Complex.ofReal_re]
  -- Evaluate LHS of Sion's minimax: ⨆ Γ ∈ L, ⨅ r ≥ 1, obj Γ r
  have hSspec_eq : S_spec = {Γ ∈ L | bilinNu Γ ν₀ ν₁ = (opNorm Γ : ℂ)} := by
    ext Γ; simp [S_spec, L, and_assoc]
  have hSspec_closed : IsClosed S_spec := by
    rw [hSspec_eq]
    have hcont_bilin : Continuous (fun Γ : Matrix Dom Dom ℂ => bilinNu Γ ν₀ ν₁) := by
      have hEq : (fun Γ : Matrix Dom Dom ℂ => bilinNu Γ ν₀ ν₁) = fun Γ =>
          ∑ x : Dom, ∑ y : Dom, (Real.sqrt (ν₀ x) : ℂ) * Γ x y * (Real.sqrt (ν₁ y) : ℂ) := rfl
      rw [hEq]; fun_prop
    exact hL_closed.inter (isClosed_eq hcont_bilin (Complex.continuous_ofReal.comp hcont_op))
  have hSspec_comp : IsCompact S_spec :=
    hL_comp.of_isClosed_subset hSspec_closed (by rw [hSspec_eq]; exact Set.sep_subset _ _)
  -- Construct rank-two witness Γ₀ ∈ S_spec with opNorm Γ₀ = 1
  obtain ⟨Γ₀, hΓ₀_herm, hΓ₀_dis, hΓ₀_op, hΓ₀_bilin⟩ :=
    exists_rankTwo_sfAdv_witness hν₀ hν₁ hsupp₀ hsupp₁
  have hΓ₀_mem_Sspec : Γ₀ ∈ S_spec := by
    refine ⟨hΓ₀_herm, hΓ₀_dis, fun i => ?_, by rw [hΓ₀_bilin, hΓ₀_op, Complex.ofReal_one]⟩
    calc opNorm (Γ₀ ⊙ disagreeMat inp i)
        ≤ gamma2 (disagreeMat inp i) * opNorm Γ₀ := opNorm_hadamard_le_gamma2_mul_opNorm _ _
      _ ≤ 1 * 1 := by
          rw [hΓ₀_op]
          exact mul_le_mul_of_nonneg_right (gamma2_disagreeMat_le_one inp i) zero_le_one
      _ = 1 := one_mul 1
  have hSspec_ne : S_spec.Nonempty := ⟨Γ₀, hΓ₀_mem_Sspec⟩
  obtain ⟨Γmax, hΓmax_mem, hΓmax_isMax⟩ :=
    hSspec_comp.exists_isMaxOn hSspec_ne hcont_op.continuousOn
  have hLHS_ereal : (⨆ Γ ∈ L, ⨅ r ∈ Set.Ici (1 : ℝ), (obj Γ r : EReal)) =
      (opNorm Γmax : EReal) := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun Γ hΓ => ?_
      by_cases heq : hsInnerRe Γ (funcDisagreeMat g ⊙ distProj ν) = opNorm Γ
      · have hΓ_S : Γ ∈ S_spec := by
          rw [hSspec_eq]; exact ⟨hΓ, (heq_iff Γ hΓ).mp heq⟩
        refine iInf₂_le_of_le (1 : ℝ) le_rfl ?_
        have h1 : obj Γ 1 = opNorm Γ := by simp [obj, heq]
        rw [h1, EReal.coe_le_coe_iff]
        exact hΓmax_isMax hΓ_S
      · have hlt : hsInnerRe Γ (funcDisagreeMat g ⊙ distProj ν) < opNorm Γ :=
          lt_of_le_of_ne (hle_op Γ hΓ) heq
        have hbot : (⨅ r ∈ Set.Ici (1 : ℝ), (obj Γ r : EReal)) = ⊥ := by
          have hall : ∀ c : ℝ, (⨅ r ∈ Set.Ici (1 : ℝ), (obj Γ r : EReal)) ≤ (c : EReal) := by
            intro c
            let d : ℝ := opNorm Γ - hsInnerRe Γ (funcDisagreeMat g ⊙ distProj ν)
            have hd : 0 < d := by dsimp only [d]; linarith
            let r : ℝ := max 1 ((opNorm Γ - c) / d + 1)
            have hr1 : 1 ≤ r := le_max_left _ _
            have hobj_le : obj Γ r ≤ c := by
              have hge : (opNorm Γ - c) / d + 1 ≤ r := le_max_right _ _
              have hmul : (opNorm Γ - c) + d ≤ r * d := by
                have := (div_le_iff₀ hd).mp (show (opNorm Γ - c) / d ≤ r - 1 by linarith)
                linarith
              dsimp only [obj, d] at hmul ⊢
              linarith
            exact iInf₂_le_of_le r hr1 (EReal.coe_le_coe_iff.mpr hobj_le)
          cases hx : (⨅ r ∈ Set.Ici (1 : ℝ), (obj Γ r : EReal)) with
          | bot => rfl
          | top =>
            have h0 := hall 0
            rw [hx] at h0
            exact absurd h0 (by simp)
          | coe a =>
            have h0 := hall (a - 1)
            rw [hx, EReal.coe_le_coe_iff] at h0
            linarith
        rw [hbot]; exact bot_le
    · have hΓmax_L : Γmax ∈ L := by rw [hSspec_eq] at hΓmax_mem; exact hΓmax_mem.1
      have hΓmax_eq : hsInnerRe Γmax (funcDisagreeMat g ⊙ distProj ν) = opNorm Γmax :=
        (heq_iff Γmax hΓmax_L).mpr hΓmax_mem.2.2.2
      refine le_iSup₂_of_le Γmax hΓmax_L ?_
      refine le_iInf₂ fun r _ => ?_
      have hval : obj Γmax r = opNorm Γmax := by simp [obj, hΓmax_eq]
      rw [hval]
  -- Evaluate RHS of Sion's minimax: ⨅ r ≥ 1, ⨆ Γ ∈ L, obj Γ r = (sfAdv inp g ν₀ ν₁ : EReal)
  have hinner_r : ∀ r : ℝ, 1 ≤ r →
      (⨆ Γ ∈ L, (obj Γ r : EReal)) =
        ((relaxedAdv inp g ν (1 - 1 / r) / (1 - (1 - 1 / r)) : ℝ) : EReal) := by
    intro r hr
    have hr_pos : 0 < r := by linarith
    let δ : ℝ := 1 - 1 / r
    have hδ0 : 0 ≤ δ := by
      dsimp only [δ]
      have : 1 / r ≤ 1 := (div_le_one hr_pos).mpr hr
      linarith
    have h1mδ : 1 - δ = 1 / r := by dsimp only [δ]; ring
    obtain ⟨hdual_eq, Γopt, hΓopt_L, hΓopt_val⟩ := radv_decision_dual hinj g hν hδ0
    have hobj_eq : ∀ Γ : Matrix Dom Dom ℂ,
        obj Γ r = (hsInnerRe Γ (funcDisagreeMat g ⊙ distProj ν) - δ * opNorm Γ) / (1 - δ) := by
      intro Γ
      rw [h1mδ]
      dsimp only [obj, δ]
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      field_simp; ring
    have hΓ_le : ∀ Γ ∈ L,
        hsInnerRe Γ (funcDisagreeMat g ⊙ distProj ν) - δ * opNorm Γ ≤ relaxedAdv inp g ν δ := by
      intro Γ hΓ
      rw [hdual_eq]
      refine le_csSup ?_ ⟨Γ, hΓ, rfl⟩
      have hcont_d : Continuous (fun Γ' : Matrix Dom Dom ℂ =>
          hsInnerRe Γ' (funcDisagreeMat g ⊙ distProj ν) - δ * opNorm Γ') :=
        hcont_in.sub (continuous_const.mul hcont_op)
      obtain ⟨Γ₁, _, hΓ₁_max⟩ := hL_comp.exists_isMaxOn hL_ne hcont_d.continuousOn
      exact ⟨_, by rintro _ ⟨Γ', hΓ', rfl⟩; exact hΓ₁_max hΓ'⟩
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun Γ hΓ => ?_
      rw [hobj_eq Γ, EReal.coe_le_coe_iff]
      exact div_le_div_of_nonneg_right (hΓ_le Γ hΓ) (by rw [h1mδ]; positivity)
    · refine le_iSup₂_of_le Γopt hΓopt_L ?_
      rw [hobj_eq Γopt, EReal.coe_le_coe_iff]
      exact le_of_eq (by rw [← hΓopt_val])
  have hsfAdv_bdd : BddBelow {v : ℝ | ∃ δ ∈ Set.Ico (0 : ℝ) 1,
      v = relaxedAdv inp g ν δ / (1 - δ)} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨δ, hδ, rfl⟩
    have h0 : 0 ≤ relaxedAdv inp g ν δ := by
      obtain ⟨_, _, _, _, Ψ, hΨ, hΨ_eq⟩ := radv_compact_restriction hinj g hν hδ.1
      rw [← hΨ_eq]
      have hdiag : ∀ x, (allOnes Dom - Ψ) x x = 0 := fun x => by
        have h1 := congr_fun (congr_fun hΨ.1.2.1 x) x
        simp only [Matrix.hadamard_apply, funcAgreeMat_apply, ↓reduceIte,
          mul_one] at h1
        simp [allOnes_apply, h1]
      exact distGamma2_nonneg hν fun x y _ _ h =>
        filtersCover_disagreeMat_of_zeroDiag hinj hdiag x y h
    exact div_nonneg h0 (by linarith [hδ.2])
  have hRHS_ereal : (⨅ r ∈ Set.Ici (1 : ℝ), ⨆ Γ ∈ L, (obj Γ r : EReal)) =
      (sfAdv inp g ν₀ ν₁ : EReal) := by
    refine le_antisymm ?_ ?_
    · have hle_all : ∀ δ ∈ Set.Ico (0 : ℝ) 1,
          (⨅ r ∈ Set.Ici (1 : ℝ), ⨆ Γ ∈ L, (obj Γ r : EReal)) ≤
            ((relaxedAdv inp g ν δ / (1 - δ) : ℝ) : EReal) := fun δ hδ => by
        let r : ℝ := 1 / (1 - δ)
        have hr1 : 1 ≤ r := (one_le_div (by linarith [hδ.2])).mpr (by linarith [hδ.1])
        have h1mr : 1 - 1 / r = δ := by
          dsimp only [r]; rw [one_div_one_div]; ring
        calc (⨅ r' ∈ Set.Ici (1 : ℝ), ⨆ Γ ∈ L, (obj Γ r' : EReal))
            ≤ ⨆ Γ ∈ L, (obj Γ r : EReal) := iInf₂_le r hr1
          _ = ((relaxedAdv inp g ν (1 - 1 / r) / (1 - (1 - 1 / r)) : ℝ) : EReal) :=
              hinner_r r hr1
          _ = ((relaxedAdv inp g ν δ / (1 - δ) : ℝ) : EReal) := by rw [h1mr]
      rw [← hsion, hLHS_ereal, EReal.coe_le_coe_iff]
      refine le_csInf ⟨_, 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩ ?_
      rintro _ ⟨δ, hδ, rfl⟩
      have h := hle_all δ hδ
      rw [← hsion, hLHS_ereal, EReal.coe_le_coe_iff] at h
      exact h
    · refine le_iInf₂ fun r hr => ?_
      have hr1 : 1 ≤ r := hr
      rw [hinner_r r hr1, EReal.coe_le_coe_iff]
      have hr_pos : 0 < r := by linarith
      have hδ_mem : 1 - 1 / r ∈ Set.Ico (0 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · have : 1 / r ≤ 1 := (div_le_one hr_pos).mpr hr1
          linarith
        · have : 0 < 1 / r := div_pos zero_lt_one hr_pos
          linarith
      exact csInf_le hsfAdv_bdd ⟨1 - 1 / r, hδ_mem, rfl⟩
  have hsf_eq_max : sfAdv inp g ν₀ ν₁ = opNorm Γmax := by
    have heq : (opNorm Γmax : EReal) = (sfAdv inp g ν₀ ν₁ : EReal) := by
      rw [← hLHS_ereal, hsion, hRHS_ereal]
    exact (EReal.coe_injective heq).symm
  have hsf_ge_one : 1 ≤ sfAdv inp g ν₀ ν₁ := by
    rw [hsf_eq_max, ← hΓ₀_op]
    exact hΓmax_isMax hΓ₀_mem_Sspec
  -- Part 1: sfAdv = sSup {opNorm Γ | Γ ∈ S_spec}
  have hpart1 : sfAdv inp g ν₀ ν₁ = sSup {v : ℝ | ∃ Γ ∈ S_spec, v = opNorm Γ} := by
    rw [hsf_eq_max]
    refine le_antisymm ?_ ?_
    · exact le_csSup ⟨opNorm Γmax, by rintro _ ⟨Γ, hΓ, rfl⟩; exact hΓmax_isMax hΓ⟩
        ⟨Γmax, hΓmax_mem, rfl⟩
    · refine csSup_le ⟨opNorm Γmax, Γmax, hΓmax_mem, rfl⟩ ?_
      rintro _ ⟨Γ, hΓ, rfl⟩; exact hΓmax_isMax hΓ
  -- Show Nonempty ι and 0 < filtSup Γ for every Γ ∈ S_quot
  have hι_ne : Nonempty ι := by
    have hx₀ : ∃ x₀ : Dom, 0 < ν₀ x₀ := by
      by_contra h; push Not at h
      have h0 : ∑ x, ν₀ x = 0 := Finset.sum_eq_zero fun x _ => le_antisymm (h x) (hν₀.1 x)
      linarith [hν₀.2]
    have hx₁ : ∃ x₁ : Dom, 0 < ν₁ x₁ := by
      by_contra h; push Not at h
      have h0 : ∑ x, ν₁ x = 0 := Finset.sum_eq_zero fun x _ => le_antisymm (h x) (hν₁.1 x)
      linarith [hν₁.2]
    obtain ⟨x₀, hx₀⟩ := hx₀
    obtain ⟨x₁, hx₁⟩ := hx₁
    have hg0 : g x₀ = false := by
      by_contra h; linarith [hsupp₀ x₀ h]
    have hg1 : g x₁ = true := by
      by_contra h; linarith [hsupp₁ x₁ h]
    have hne : x₀ ≠ x₁ := fun h => by rw [h, hg1] at hg0; exact Bool.noConfusion hg0
    have hinp_ne : inp x₀ ≠ inp x₁ := fun h => hne (hinj h)
    by_contra hempty
    have : IsEmpty ι := not_nonempty_iff.mp hempty
    exact hinp_ne (funext fun i => IsEmpty.elim' this i)
  have hfilt_bdd : ∀ Γ : Matrix Dom Dom ℂ,
      BddAbove (Set.range fun i : ι => opNorm (Γ ⊙ disagreeMat inp i)) := fun Γ => by
    refine ⟨opNorm Γ, ?_⟩
    rintro _ ⟨i, rfl⟩
    calc opNorm (Γ ⊙ disagreeMat inp i)
        ≤ gamma2 (disagreeMat inp i) * opNorm Γ := opNorm_hadamard_le_gamma2_mul_opNorm _ _
      _ ≤ 1 * opNorm Γ :=
          mul_le_mul_of_nonneg_right (gamma2_disagreeMat_le_one inp i) (opNorm_nonneg Γ)
      _ = opNorm Γ := one_mul _
  have hfilt_pos : ∀ Γ ∈ S_quot, 0 < filtSup Γ := fun Γ hΓ => by
    have hne0 : ∃ x y : Dom, g x ≠ g y ∧ Γ x y ≠ 0 := by
      by_contra hall; push Not at hall
      have hzero : bilinNu Γ ν₀ ν₁ = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        by_cases h : g x = g y
        · cases hx : g x
          · have hy : g y = false := h.symm.trans hx
            simp [hsupp₁ y (by simp [hy])]
          · simp [hsupp₀ x (by simp [hx])]
        · simp [hall x y h]
      rw [hΓ.2.2.1] at hzero
      exact one_ne_zero hzero
    obtain ⟨x, y, hgf, hΓxy⟩ := hne0
    have hxy : x ≠ y := fun h => hgf (by rw [h])
    have hex_i : ∃ i : ι, inp x i ≠ inp y i := by
      by_contra hall; push Not at hall
      exact hxy (hinj (funext fun i => hall i))
    obtain ⟨i, hi⟩ := hex_i
    have hpos_i : 0 < opNorm (Γ ⊙ disagreeMat inp i) := by
      have hent : ‖(Γ ⊙ disagreeMat inp i) x y‖ ≤ opNorm (Γ ⊙ disagreeMat inp i) :=
        opNorm_entry_le _ x y
      have hval : (Γ ⊙ disagreeMat inp i) x y = Γ x y := by
        simp [Matrix.hadamard_apply, disagreeMat_apply, hi]
      rw [hval] at hent
      exact lt_of_lt_of_le (norm_pos_iff.mpr hΓxy) hent
    exact lt_of_lt_of_le hpos_i (le_csSup (hfilt_bdd Γ) ⟨i, rfl⟩)
  -- Every Γ ∈ S_quot satisfies 1 / filtSup Γ ≤ sfAdv
  have hquot_le : ∀ Γ ∈ S_quot, 1 / filtSup Γ ≤ sfAdv inp g ν₀ ν₁ := fun Γ hΓ => by
    have hM_pos : 0 < filtSup Γ := hfilt_pos Γ hΓ
    let Γ' : Matrix Dom Dom ℂ := (((1 / filtSup Γ : ℝ) : ℂ)) • Γ
    have hΓ'_mem : Γ' ∈ S_spec := by
      refine ⟨?_, ?_, fun i => ?_, ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          hΓ.1.eq]
      · ext x y
        have h1 := congr_fun (congr_fun hΓ.2.1 x) y
        simp only [Γ', Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul] at h1 ⊢
        rw [mul_assoc, h1]
      · have hsmul : Γ' ⊙ disagreeMat inp i =
            (((1 / filtSup Γ : ℝ) : ℂ)) • (Γ ⊙ disagreeMat inp i) := by
          ext x y; simp [Γ', Matrix.hadamard_apply]; ring
        rw [hsmul, opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hle : opNorm (Γ ⊙ disagreeMat inp i) ≤ filtSup Γ :=
          le_csSup (hfilt_bdd Γ) ⟨i, rfl⟩
        calc (1 / filtSup Γ) * opNorm (Γ ⊙ disagreeMat inp i)
            ≤ (1 / filtSup Γ) * filtSup Γ := mul_le_mul_of_nonneg_left hle (by positivity)
          _ = 1 := one_div_mul_cancel (ne_of_gt hM_pos)
      · have hop' : opNorm Γ' = 1 / filtSup Γ := by
          rw [opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hΓ.2.2.2,
            mul_one]
        have hbilin' : bilinNu Γ' ν₀ ν₁ = (((1 / filtSup Γ : ℝ) : ℂ)) * bilinNu Γ ν₀ ν₁ := by
          simp only [bilinNu, Γ', Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        rw [hbilin', hΓ.2.2.1, mul_one, hop']
    have hop' : opNorm Γ' = 1 / filtSup Γ := by
      rw [opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hΓ.2.2.2, mul_one]
    rw [hsf_eq_max, ← hop']
    exact hΓmax_isMax hΓ'_mem
  -- Normalize Γmax and take real part Γreal = (Γnorm + matConj Γnorm) / 2
  have hΓmax_pos : 0 < opNorm Γmax := by linarith [hsf_ge_one, hsf_eq_max]
  let Γnorm : Matrix Dom Dom ℂ := (((1 / opNorm Γmax : ℝ) : ℂ)) • Γmax
  have hΓnorm_quot : Γnorm ∈ S_quot := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        hΓmax_mem.1.eq]
    · ext x y
      have h1 := congr_fun (congr_fun hΓmax_mem.2.1 x) y
      simp only [Γnorm, Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul] at h1 ⊢
      rw [mul_assoc, h1]
    · have hbilin : bilinNu Γnorm ν₀ ν₁ = (((1 / opNorm Γmax : ℝ) : ℂ)) * bilinNu Γmax ν₀ ν₁ := by
        simp only [bilinNu, Γnorm, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      rw [hbilin, hΓmax_mem.2.2.2, ← Complex.ofReal_mul, one_div_mul_cancel (ne_of_gt hΓmax_pos),
        Complex.ofReal_one]
    · rw [opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        one_div_mul_cancel (ne_of_gt hΓmax_pos)]
  let Γreal : Matrix Dom Dom ℂ := (((1 / 2 : ℝ) : ℂ)) • (Γnorm + matConj Γnorm)
  have hΓreal_im : ∀ x y : Dom, (Γreal x y).im = 0 := fun x y => by
    simp [Γreal, matConj_apply]
  have hΓreal_herm : Γreal.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Complex.star_def, Complex.conj_ofReal, hΓnorm_quot.1.eq,
      (matConj_isHermitian hΓnorm_quot.1).eq]
  have hΓreal_symm : Γrealᵀ = Γreal := by
    ext x y
    have hh := congr_fun (congr_fun hΓreal_herm.eq x) y
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply] at hh ⊢
    have hst : star (Γreal y x) = Γreal y x := by
      apply Complex.ext
      · simp
      · simp [hΓreal_im y x]
    rw [← hst, hh]
  have hΓreal_dis : Γreal ⊙ funcDisagreeMat g = Γreal := by
    ext x y
    have h1 := congr_fun (congr_fun hΓnorm_quot.2.1 x) y
    simp only [Matrix.hadamard_apply, Γreal, Matrix.smul_apply, Matrix.add_apply,
      matConj_apply, smul_eq_mul, funcDisagreeMat_apply] at h1 ⊢
    by_cases h : g x = g y
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero] at h1 ⊢
      rw [← h1, star_zero, add_zero, mul_zero]
    · simp [h]
  have hΓreal_bilin : bilinNu Γreal ν₀ ν₁ = 1 := by
    have hconj : bilinNu (matConj Γnorm) ν₀ ν₁ = star (bilinNu Γnorm ν₀ ν₁) := by
      simp only [bilinNu, star_sum, star_mul', matConj_apply]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hs0 : star (Real.sqrt (ν₀ x) : ℂ) = (Real.sqrt (ν₀ x) : ℂ) := by simp
      have hs1 : star (Real.sqrt (ν₁ y) : ℂ) = (Real.sqrt (ν₁ y) : ℂ) := by simp
      rw [hs0, hs1]
    have hadd : bilinNu Γreal ν₀ ν₁ =
        (((1 / 2 : ℝ) : ℂ)) * (bilinNu Γnorm ν₀ ν₁ + bilinNu (matConj Γnorm) ν₀ ν₁) := by
      simp only [bilinNu, Γreal, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hadd, hconj, hΓnorm_quot.2.2.1, star_one]; norm_num
  have hΓreal_op : opNorm Γreal = 1 := by
    refine le_antisymm ?_ ?_
    · calc opNorm Γreal
          = (1 / 2 : ℝ) * opNorm (Γnorm + matConj Γnorm) := by
            rw [opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * (opNorm Γnorm + opNorm (matConj Γnorm)) :=
            mul_le_mul_of_nonneg_left (opNorm_add_le _ _) (by norm_num)
        _ = 1 := by rw [opNorm_matConj, hΓnorm_quot.2.2.2]; ring
    · have h := norm_bilinNu_le_opNorm Γreal hν₀ hν₁
      rw [hΓreal_bilin, norm_one] at h
      exact h
  have hΓreal_quot : Γreal ∈ S_quot := ⟨hΓreal_herm, hΓreal_dis, hΓreal_bilin, hΓreal_op⟩
  have hΓreal_filt_le : filtSup Γreal ≤ 1 / opNorm Γmax := by
    obtain ⟨i₀⟩ := hι_ne
    refine csSup_le ⟨opNorm (Γreal ⊙ disagreeMat inp i₀), i₀, rfl⟩ ?_
    rintro _ ⟨i, rfl⟩
    have hsplit : Γreal ⊙ disagreeMat inp i =
        (((1 / 2 : ℝ) : ℂ)) •
          ((Γnorm ⊙ disagreeMat inp i) + matConj (Γnorm ⊙ disagreeMat inp i)) := by
      ext x y
      simp only [Γreal, Matrix.hadamard_apply, Matrix.smul_apply, Matrix.add_apply,
        matConj_apply, smul_eq_mul, disagreeMat_apply]
      by_cases h : inp x i ≠ inp y i <;> simp [h]
    have hnorm_i : opNorm (Γnorm ⊙ disagreeMat inp i) ≤ 1 / opNorm Γmax := by
      have hsmul : Γnorm ⊙ disagreeMat inp i =
          (((1 / opNorm Γmax : ℝ) : ℂ)) • (Γmax ⊙ disagreeMat inp i) := by
        ext x y; simp [Γnorm, Matrix.hadamard_apply]; ring
      rw [hsmul, opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc (1 / opNorm Γmax) * opNorm (Γmax ⊙ disagreeMat inp i)
          ≤ (1 / opNorm Γmax) * 1 :=
            mul_le_mul_of_nonneg_left (hΓmax_mem.2.2.1 i) (by positivity)
        _ = 1 / opNorm Γmax := mul_one _
    calc opNorm (Γreal ⊙ disagreeMat inp i)
        = (1 / 2 : ℝ) * opNorm ((Γnorm ⊙ disagreeMat inp i) +
            matConj (Γnorm ⊙ disagreeMat inp i)) := by
          rw [hsplit, opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (opNorm (Γnorm ⊙ disagreeMat inp i) +
            opNorm (matConj (Γnorm ⊙ disagreeMat inp i))) :=
          mul_le_mul_of_nonneg_left (opNorm_add_le _ _) (by norm_num)
      _ = opNorm (Γnorm ⊙ disagreeMat inp i) := by rw [opNorm_matConj]; ring
      _ ≤ 1 / opNorm Γmax := hnorm_i
  have hΓreal_filt_pos : 0 < filtSup Γreal := hfilt_pos Γreal hΓreal_quot
  have hΓreal_val : 1 / filtSup Γreal = sfAdv inp g ν₀ ν₁ := by
    refine le_antisymm (hquot_le Γreal hΓreal_quot) ?_
    rw [hsf_eq_max]
    calc opNorm Γmax = 1 / (1 / opNorm Γmax) := (one_div_one_div _).symm
      _ ≤ 1 / filtSup Γreal := one_div_le_one_div_of_le hΓreal_filt_pos hΓreal_filt_le
  have hpart2 : sfAdv inp g ν₀ ν₁ = sSup {v : ℝ | ∃ Γ ∈ S_quot, v = 1 / filtSup Γ} := by
    refine le_antisymm ?_ ?_
    · rw [← hΓreal_val]
      exact le_csSup ⟨sfAdv inp g ν₀ ν₁, by rintro _ ⟨Γ, hΓ, rfl⟩; exact hquot_le Γ hΓ⟩
        ⟨Γreal, hΓreal_quot, rfl⟩
    · refine csSup_le ⟨1 / filtSup Γreal, Γreal, hΓreal_quot, rfl⟩ ?_
      rintro _ ⟨Γ, hΓ, rfl⟩; exact hquot_le Γ hΓ
  exact ⟨hpart1, hpart2, hsf_ge_one, Γreal, hΓreal_quot, hΓreal_im, hΓreal_symm,
    hΓreal_filt_pos, hΓreal_val⟩

end DualHardnessCont

end

end Papers.arxiv_2610_06835
