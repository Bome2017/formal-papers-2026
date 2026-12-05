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

public import Papers.arxiv_2610_06835.DistGamma2Query
public import Papers.arxiv_2610_06835.DistGamma2WorstCase
public import Papers.arxiv_2610_06835.FidelityCharacterization

/-!
# Distributional Adversary Method (Section 5.1–5.2 and Appendix D.2)

This file formalizes Sections 5.1 and 5.2 (and Appendix D.2) of
*Distributional Quantum Query Complexity* (Ben-David & Ebtehaj, arXiv:2610.06835):

- `distAdv` (`def:adv`): the distributional adversary measure `Adv_ε^μ(f)`.
- `distAdv_attained`: finiteness and attainment of the minimum over `validGramSet f μ ε`.
- `adv_universal_hardness_cert` (`lem:adv-universal-hardness-cert`): minimax dual
  characterization via a universal adversary certificate `Γ`.
- `advPM`, `recovering_worst_case_adversary`, and `recovering_worst_case_adversary_decision`
  (`prop:recovering-worst-case-adversary`, Appendix D.2): equivalence of `sup_μ Adv_ε^μ(f)` with
  the worst-case negative-weight adversary bound `Adv^±(f)`.
- `adv_lowerbound` (`adv-lowerbound`), `adv_upperbound` (`prop:adv-upperbound`), and its
  explicit-constant corollaries `adv_query_bounds` and `adv_query_bounds_bias`.
-/

open scoped Matrix MatrixOrder ComplexOrder BigOperators
open Matrix Cslib.Quantum

namespace Papers.arxiv_2610_06835

public section

/-! ### Definition of `distAdv` and attainment (`def:adv`) -/

section DefAndAttainment

variable {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]

/-- Definition 5.1 (`def:adv`): the distributional adversary measure
`Adv_ε^μ(f) := inf_{Ψ ∈ G_ε^μ(f)} distGamma2 μ (J - Ψ) (disagreeMat inp)`. -/
@[expose] noncomputable def distAdv [Fintype Ω]
    (inp : Dom → ι → Bool) (f : Dom → Set Ω) (μ : Dom → ℝ) (ε : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ Ψ ∈ validGramSet f μ ε, v = distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp)}

/-- For any total search problem (`∀ x, (f x).Nonempty`) and `0 ≤ ε`, the identity matrix `1`
lies in `validGramSet f μ ε` (in particular `validGramSet f μ ε` is nonempty). -/
lemma one_mem_validGramSet [Fintype Ω] {f : Dom → Set Ω} (htot : ∀ x : Dom, (f x).Nonempty)
    {μ : Dom → ℝ} (hμ : IsProbDist μ) {ε : ℝ} (hε0 : 0 ≤ ε) :
    (1 : Matrix Dom Dom ℂ) ∈ validGramSet f μ ε := by
  classical
  choose g hg using htot
  refine ⟨⟨Matrix.PosSemidef.one, fun x => by simp⟩, (1 : Matrix Dom Dom ℂ), ?_, ?_⟩
  · let W' : Ω → Matrix Dom Dom ℂ := fun s =>
      Matrix.diagonal fun x : Dom => if g x = s then (1 : ℂ) else 0
    refine ⟨W', ?_, ?_, ?_, ?_⟩
    · intro s
      rw [Matrix.posSemidef_diagonal_iff]
      intro x; split_ifs <;> simp
    · intro x s hs
      have hne : g x ≠ s := fun h => hs (h ▸ hg x)
      simp [W', hne]
    · ext x y
      simp only [Matrix.sum_apply, W', Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte]
        rw [Finset.sum_ite_eq Finset.univ (g x)]
        simp
      · simp [hxy]
    · simp only [Matrix.trace, Matrix.diag, Matrix.hadamard_apply, Matrix.one_apply_eq, one_mul,
        distProj_apply, ← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 _),
        ← Complex.ofReal_sum, hμ.2, Complex.ofReal_one]
  · have htr : ((1 : Matrix Dom Dom ℂ) ⊙ distProj μ).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.hadamard_apply, Matrix.one_apply_eq, one_mul,
        distProj_apply, ← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 _),
        ← Complex.ofReal_sum, hμ.2, Complex.ofReal_one]
    have hpsd : ((1 : Matrix Dom Dom ℂ) ⊙ distProj μ).PosSemidef :=
      Matrix.PosSemidef.one.hadamard (distProj_posSemidef μ)
    have hself : rootFidelity ((1 : Matrix Dom Dom ℂ) ⊙ distProj μ)
        ((1 : Matrix Dom Dom ℂ) ⊙ distProj μ) = 1 := by
      unfold rootFidelity
      rw [CFC.sqrt_mul_sqrt_self ((1 : Matrix Dom Dom ℂ) ⊙ distProj μ) hpsd.nonneg,
        PosSemidef.traceNorm_eq_trace_re hpsd, htr, Complex.one_re]
    rw [hself]
    exact Real.sqrt_le_one.mpr (by linarith)

/-- For any functional problem `f : Dom → Ω` and `0 ≤ ε`, the agreement matrix `A_f` belongs to
`validGramSet (fun x => {f x}) μ ε`. -/
lemma funcAgreeMat_mem_validGramSet [Fintype Ω] [DecidableEq Ω]
    (f : Dom → Ω) {μ : Dom → ℝ} (hμ : IsProbDist μ) {ε : ℝ} (hε0 : 0 ≤ ε) :
    funcAgreeMat f ∈ validGramSet (fun x => {f x}) μ ε := by
  have hGram := funcAgreeMat_isGramMatrix f
  have htr : (funcAgreeMat f ⊙ distProj μ).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.hadamard_apply, hGram.2, one_mul,
      distProj_apply, ← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 _),
      ← Complex.ofReal_sum, hμ.2, Complex.ofReal_one]
  have hW : funcAgreeMat f ∈ witnessSet (fun x => {f x}) μ := by
    rw [mem_witnessSet_func_iff]
    refine ⟨hGram.1, ?_, htr⟩
    ext x y
    simp only [Matrix.hadamard_apply, funcAgreeMat_apply, funcDisagreeMat_apply,
      Matrix.zero_apply]
    by_cases h : f x = f y <;> simp [h]
  refine ⟨hGram, funcAgreeMat f, hW, ?_⟩
  have hpsd : (funcAgreeMat f ⊙ distProj μ).PosSemidef :=
    hGram.1.hadamard (distProj_posSemidef μ)
  have hself : rootFidelity (funcAgreeMat f ⊙ distProj μ) (funcAgreeMat f ⊙ distProj μ) = 1 := by
    unfold rootFidelity
    rw [CFC.sqrt_mul_sqrt_self (funcAgreeMat f ⊙ distProj μ) hpsd.nonneg,
      PosSemidef.traceNorm_eq_trace_re hpsd, htr, Complex.one_re]
  rw [hself]
  exact Real.sqrt_le_one.mpr (by linarith)

/-- Helper: `distGamma2 μ (J - Ψ) (disagreeMat inp)` is bounded below by `0` on `validGramSet`. -/
lemma distAdv_nonneg [Fintype Ω] {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ) {ε : ℝ}
    (hne : (validGramSet f μ ε).Nonempty) :
    0 ≤ distAdv inp f μ ε := by
  refine le_csInf ?_ ?_
  · obtain ⟨Ψ, hΨ⟩ := hne
    exact ⟨_, Ψ, hΨ, rfl⟩
  · rintro _ ⟨Ψ, hΨ, rfl⟩
    have hdiag : ∀ x : Dom, (allOnes Dom - Ψ) x x = 0 := fun x => by
      simp [allOnes_apply, hΨ.1.2 x]
    have hcov : FiltersCoverSupport μ (allOnes Dom - Ψ) (disagreeMat inp) := fun x y _ _ h =>
      filtersCover_disagreeMat_of_zeroDiag hinj hdiag x y h
    exact distGamma2_nonneg hμ hcov

/-- Attainment of the minimum in Definition 5.1 (`def:adv`): when `validGramSet f μ ε` is
nonempty and `inp` is injective, there exists `Ψ ∈ validGramSet f μ ε` achieving
`distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) = distAdv inp f μ ε`. -/
theorem distAdv_attained [Fintype Ω] {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ) {ε : ℝ}
    (hne : (validGramSet f μ ε).Nonempty) :
    ∃ Ψ ∈ validGramSet f μ ε,
      distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) = distAdv inp f μ ε := by
  obtain ⟨_, _, _, hcont⟩ := equiv_avg_gamma2_query hinj
  let φ : Matrix Dom Dom ℂ → Matrix Dom Dom ℂ × (Dom → ℝ) := fun Ψ => (allOnes Dom - Ψ, μ)
  have hφ_cont : Continuous φ :=
    (continuous_const.sub continuous_id).prodMk continuous_const
  have hφ_maps : Set.MapsTo φ (validGramSet f μ ε)
      ({B : Matrix Dom Dom ℂ | B.IsHermitian ∧ ∀ x : Dom, B x x = 0} ×ˢ
        {ν : Dom → ℝ | IsProbDist ν}) := by
    intro Ψ hΨ
    refine ⟨⟨allOnes_isHermitian.sub hΨ.1.1.isHermitian, ?_⟩, hμ⟩
    intro x
    change (allOnes Dom - Ψ) x x = 0
    simp only [Matrix.sub_apply, allOnes_apply, hΨ.1.2 x, sub_self]
  have hobj_cont : ContinuousOn (fun Ψ => distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp))
      (validGramSet f μ ε) := by
    have hcomp := hcont.comp hφ_cont.continuousOn hφ_maps
    exact hcomp
  obtain ⟨Ψ₀, hΨ₀_mem, hΨ₀_min⟩ :=
    (validGramSet_isCompact f hμ ε).exists_isMinOn hne hobj_cont
  refine ⟨Ψ₀, hΨ₀_mem, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨_, Ψ₀, hΨ₀_mem, rfl⟩ ?_
    rintro _ ⟨Ψ, hΨ, rfl⟩
    exact hΨ₀_min hΨ
  · exact csInf_le ⟨distGamma2 μ (allOnes Dom - Ψ₀) (disagreeMat inp), by
      rintro _ ⟨Ψ, hΨ, rfl⟩; exact hΨ₀_min hΨ⟩ ⟨Ψ₀, hΨ₀_mem, rfl⟩

/-- `distAdv inp f μ ε ≤ distGamma2 μ (J - Ψ) (disagreeMat inp)` for every `Ψ ∈ validGramSet`. -/
lemma distAdv_le_of_mem [Fintype Ω] {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ) {ε : ℝ}
    {Ψ : Matrix Dom Dom ℂ} (hΨ : Ψ ∈ validGramSet f μ ε) :
    distAdv inp f μ ε ≤ distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) := by
  have hbdd : BddBelow {v : ℝ | ∃ Ψ' ∈ validGramSet f μ ε,
      v = distGamma2 μ (allOnes Dom - Ψ') (disagreeMat inp)} :=
    ⟨0, by
      rintro _ ⟨Ψ', hΨ', rfl⟩
      have hdiag : ∀ x : Dom, (allOnes Dom - Ψ') x x = 0 := fun x => by
        simp [allOnes_apply, hΨ'.1.2 x]
      exact distGamma2_nonneg hμ fun x y _ _ h =>
        filtersCover_disagreeMat_of_zeroDiag hinj hdiag x y h⟩
  exact csInf_le hbdd ⟨Ψ, hΨ, rfl⟩

end DefAndAttainment

/-! ### Universal hardness certificate (`lem:adv-universal-hardness-cert`) -/

section UniversalCert

variable {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]

/-- Lemma 5.2 (`lem:adv-universal-hardness-cert`): minimax characterization of `distAdv` via a
universal adversary certificate `Γ`. Both the unrestricted Hermitian form and the zero-diagonal
form (`Γ ∈ queryAdvSet inp`) equal `distAdv`, and both the outer maximum and inner minimum are
attained. -/
theorem adv_universal_hardness_cert [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ) {ε : ℝ}
    (hne : (validGramSet f μ ε).Nonempty) :
    let hval : Matrix Dom Dom ℂ → ℝ := fun Γ =>
      sInf {w : ℝ | ∃ Ψ ∈ validGramSet f μ ε,
        w = hsInnerRe Γ ((allOnes Dom - Ψ) ⊙ distProj μ)}
    (distAdv inp f μ ε = sSup {v : ℝ | ∃ Γ ∈ queryAdvSet inp, v = hval Γ}) ∧
    (distAdv inp f μ ε = sSup {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ, Γ.IsHermitian ∧
      (∀ i : ι, opNorm (Γ ⊙ disagreeMat inp i) ≤ 1) ∧ v = hval Γ}) ∧
    (∃ Γ ∈ queryAdvSet inp, hval Γ = distAdv inp f μ ε) ∧
    (∀ Γ : Matrix Dom Dom ℂ, ∃ Ψ ∈ validGramSet f μ ε,
      hsInnerRe Γ ((allOnes Dom - Ψ) ⊙ distProj μ) = hval Γ) := by
  intro hval
  obtain ⟨hL_comp, hL_conv, hL_eq, _⟩ := equiv_avg_gamma2_query hinj
  have hK_comp : IsCompact (validGramSet f μ ε) := validGramSet_isCompact f hμ ε
  have hK_conv : Convex ℝ (validGramSet f μ ε) := validGramSet_convex f hμ ε
  have hL_ne : (queryAdvSet inp).Nonempty := ⟨0, zero_mem_queryAdvSet inp⟩
  let g : Matrix Dom Dom ℂ → Matrix Dom Dom ℂ → ℝ := fun Γ Ψ =>
    hsInnerRe Γ ((allOnes Dom - Ψ) ⊙ distProj μ)
  -- Continuity of g in each variable
  have hg_cont_left : ∀ Ψ, Continuous (fun Γ => g Γ Ψ) := fun Ψ => by
    have hEq : (fun Γ => g Γ Ψ) = fun Γ =>
        (∑ x : Dom, ∑ y : Dom,
          star (Γ x y) * ((allOnes Dom - Ψ) ⊙ distProj μ) x y).re := by
      ext Γ; simp [g, hsInnerRe_def, hsInner_eq_sum]
    rw [hEq]
    have hterm : ∀ x y : Dom, Continuous (fun Γ : Matrix Dom Dom ℂ =>
        star (Γ x y) * ((allOnes Dom - Ψ) ⊙ distProj μ) x y) := fun x y => by
      have h1 : Continuous (fun Γ : Matrix Dom Dom ℂ => Γ x y) :=
        (continuous_apply y).comp (continuous_apply x)
      exact h1.star.mul continuous_const
    fun_prop
  have hg_cont_right : ∀ Γ, Continuous (fun Ψ => g Γ Ψ) := fun Γ => by
    have hEq : (fun Ψ => g Γ Ψ) = fun Ψ =>
        (∑ x : Dom, ∑ y : Dom,
          star (Γ x y) * ((allOnes Dom x y - Ψ x y) * distProj μ x y)).re := by
      ext Ψ
      simp only [g, hsInnerRe_def, hsInner_eq_sum, Matrix.hadamard_apply, Matrix.sub_apply]
    rw [hEq]
    have hterm : ∀ x y : Dom, Continuous (fun Ψ : Matrix Dom Dom ℂ =>
        star (Γ x y) * ((allOnes Dom x y - Ψ x y) * distProj μ x y)) := fun x y => by
      have h1 : Continuous (fun Ψ : Matrix Dom Dom ℂ => Ψ x y) :=
        (continuous_apply y).comp (continuous_apply x)
      exact continuous_const.mul ((continuous_const.sub h1).mul continuous_const)
    fun_prop
  -- Inner minimum attainment for every Γ
  have hinner_att : ∀ Γ : Matrix Dom Dom ℂ, ∃ Ψ ∈ validGramSet f μ ε, g Γ Ψ = hval Γ := by
    intro Γ
    obtain ⟨Ψ₀, hΨ₀_mem, hΨ₀_min⟩ :=
      hK_comp.exists_isMinOn hne (hg_cont_right Γ).continuousOn
    refine ⟨Ψ₀, hΨ₀_mem, le_antisymm ?_ ?_⟩
    · refine le_csInf ⟨_, Ψ₀, hΨ₀_mem, rfl⟩ ?_
      rintro _ ⟨Ψ, hΨ, rfl⟩
      exact hΨ₀_min hΨ
    · exact csInf_le ⟨g Γ Ψ₀, by rintro _ ⟨Ψ, hΨ, rfl⟩; exact hΨ₀_min hΨ⟩ ⟨Ψ₀, hΨ₀_mem, rfl⟩
  -- Linearity/affinity of g in each variable
  have hg_lin_left : ∀ (Ψ : Matrix Dom Dom ℂ) (Γ₁ Γ₂ : Matrix Dom Dom ℂ) (a b : ℝ),
      g (a • Γ₁ + b • Γ₂) Ψ = a * g Γ₁ Ψ + b * g Γ₂ Ψ := fun Ψ Γ₁ Γ₂ a b => by
    have hsm : a • Γ₁ + b • Γ₂ = (a : ℂ) • Γ₁ + (b : ℂ) • Γ₂ := by
      ext x y; simp [Complex.real_smul]
    simp only [g, hsm, hsInnerRe_def, hsInner_add_left, hsInner_smul_left, Complex.star_def,
      Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hg_aff_right : ∀ (Γ : Matrix Dom Dom ℂ) (Ψ₁ Ψ₂ : Matrix Dom Dom ℂ) (a b : ℝ),
      a + b = 1 → g Γ (a • Ψ₁ + b • Ψ₂) = a * g Γ Ψ₁ + b * g Γ Ψ₂ := fun Γ Ψ₁ Ψ₂ a b hab => by
    have hsplit : (allOnes Dom - (a • Ψ₁ + b • Ψ₂)) ⊙ distProj μ =
        (a : ℂ) • ((allOnes Dom - Ψ₁) ⊙ distProj μ) +
        (b : ℂ) • ((allOnes Dom - Ψ₂) ⊙ distProj μ) := by
      ext x y
      have hab_c : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      simp only [Matrix.hadamard_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Complex.real_smul, smul_eq_mul]
      calc (allOnes Dom x y - (↑a * Ψ₁ x y + ↑b * Ψ₂ x y)) * distProj μ x y
          = (((↑a + ↑b) * allOnes Dom x y) - (↑a * Ψ₁ x y + ↑b * Ψ₂ x y)) * distProj μ x y := by
            rw [hab_c, one_mul]
        _ = ↑a * ((allOnes Dom x y - Ψ₁ x y) * distProj μ x y) +
            ↑b * ((allOnes Dom x y - Ψ₂ x y) * distProj μ x y) := by ring
    simp only [g, hsplit, hsInnerRe_def, hsInner_add_right, hsInner_smul_right, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- Apply Sion's minimax theorem on L = queryAdvSet inp (compact convex) and K = validGramSet
  obtain ⟨⟨Γopt, hΓopt_mem, hΓopt_max_img⟩, hsion⟩ :=
    sion_minimax_real hL_ne hL_conv hL_comp hne hK_conv (f := g)
      (fun Ψ _ => (hg_cont_left Ψ).continuousOn.upperSemicontinuousOn)
      (fun Ψ _ => fun r => by
        intro Γ₁ hΓ₁ Γ₂ hΓ₂ a b ha hb hab
        refine ⟨hL_conv hΓ₁.1 hΓ₂.1 ha hb hab, ?_⟩
        dsimp only
        rw [hg_lin_left Ψ Γ₁ Γ₂ a b]
        have h1 : a * r ≤ a * g Γ₁ Ψ := mul_le_mul_of_nonneg_left hΓ₁.2 ha
        have h2 : b * r ≤ b * g Γ₂ Ψ := mul_le_mul_of_nonneg_left hΓ₂.2 hb
        have hr : r = a * r + b * r := by rw [← add_mul, hab, one_mul]
        linarith)
      (fun Γ _ => (hg_cont_right Γ).continuousOn.lowerSemicontinuousOn)
      (fun Γ _ => fun r => by
        intro Ψ₁ hΨ₁ Ψ₂ hΨ₂ a b ha hb hab
        refine ⟨hK_conv hΨ₁.1 hΨ₂.1 ha hb hab, ?_⟩
        dsimp only
        rw [hg_aff_right Γ Ψ₁ Ψ₂ a b hab]
        have h1 : a * g Γ Ψ₁ ≤ a * r := mul_le_mul_of_nonneg_left hΨ₁.2 ha
        have h2 : b * g Γ Ψ₂ ≤ b * r := mul_le_mul_of_nonneg_left hΨ₂.2 hb
        have hr : r = a * r + b * r := by rw [← add_mul, hab, one_mul]
        linarith)
      (fun Γ _ => by
        obtain ⟨Ψ₀, _, hΨ₀_min⟩ := hK_comp.exists_isMinOn hne (hg_cont_right Γ).continuousOn
        refine ⟨g Γ Ψ₀, ?_⟩
        rintro _ ⟨Ψ, hΨ, rfl⟩
        exact hΨ₀_min hΨ)
  have hinner_sup : ∀ Ψ ∈ validGramSet f μ ε,
      sSup ((fun Γ => g Γ Ψ) '' queryAdvSet inp) =
        distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) := fun Ψ hΨ => by
    have hB_herm : (allOnes Dom - Ψ).IsHermitian :=
      allOnes_isHermitian.sub hΨ.1.1.isHermitian
    have hB_diag : ∀ x : Dom, (allOnes Dom - Ψ) x x = 0 := fun x => by
      simp [allOnes_apply, hΨ.1.2 x]
    rw [(hL_eq μ hμ (allOnes Dom - Ψ) hB_herm hB_diag).1]
    congr 1; ext w
    simp [Set.mem_image, g, eq_comm]
  have hRHS_eq : sInf ((fun Ψ => sSup ((fun Γ => g Γ Ψ) '' queryAdvSet inp)) ''
      validGramSet f μ ε) = distAdv inp f μ ε := by
    unfold distAdv
    congr 1; ext v
    constructor
    · rintro ⟨Ψ, hΨ, rfl⟩
      exact ⟨Ψ, hΨ, hinner_sup Ψ hΨ⟩
    · rintro ⟨Ψ, hΨ, rfl⟩
      exact ⟨Ψ, hΨ, hinner_sup Ψ hΨ⟩
  have hhval_eq_img : ∀ Γ, sInf (g Γ '' validGramSet f μ ε) = hval Γ := fun Γ => by
    congr 1; ext w; simp [Set.mem_image, g, eq_comm]
  have hLHS_eq : sSup ((fun Γ => sInf (g Γ '' validGramSet f μ ε)) '' queryAdvSet inp) =
      sSup {v : ℝ | ∃ Γ ∈ queryAdvSet inp, v = hval Γ} := by
    congr 1; ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, hhval_eq_img, eq_comm]
  have hminimax : distAdv inp f μ ε = sSup {v : ℝ | ∃ Γ ∈ queryAdvSet inp, v = hval Γ} := by
    rw [← hRHS_eq, ← hsion, hLHS_eq]
  have hΓopt_max : ∀ Γ ∈ queryAdvSet inp, hval Γ ≤ hval Γopt := fun Γ hΓ => by
    simpa only [hhval_eq_img] using hΓopt_max_img Γ hΓ
  have hΓopt_val : hval Γopt = distAdv inp f μ ε := by
    rw [hminimax]
    refine le_antisymm ?_ ?_
    · exact le_csSup ⟨hval Γopt, by rintro _ ⟨Γ, hΓ, rfl⟩; exact hΓopt_max Γ hΓ⟩
        ⟨Γopt, hΓopt_mem, rfl⟩
    · exact csSup_le ⟨_, Γopt, hΓopt_mem, rfl⟩ fun _ ⟨Γ, hΓ, hEq⟩ => hEq ▸ hΓopt_max Γ hΓ
  -- Enlarging queryAdvSet inp to all Hermitian Γ with max_i ‖Γ ⊙ Δ_i‖ ≤ 1
  have hunrest : distAdv inp f μ ε = sSup {v : ℝ | ∃ Γ : Matrix Dom Dom ℂ, Γ.IsHermitian ∧
      (∀ i : ι, opNorm (Γ ⊙ disagreeMat inp i) ≤ 1) ∧ v = hval Γ} := by
    have hle_all : ∀ Γ : Matrix Dom Dom ℂ, Γ.IsHermitian →
        (∀ i : ι, opNorm (Γ ⊙ disagreeMat inp i) ≤ 1) → hval Γ ≤ distAdv inp f μ ε := by
      intro Γ hΓh hΓop
      let Γ' : Matrix Dom Dom ℂ := Matrix.of fun x y => if x = y then 0 else Γ x y
      have hΓ'_mem : Γ' ∈ queryAdvSet inp := by
        refine ⟨?_, fun x => by simp [Γ'], fun i => ?_⟩
        · ext x y
          simp only [conjTranspose_apply, Γ', Matrix.of_apply]
          by_cases hxy : x = y
          · subst hxy; simp
          · have hyx : y ≠ x := Ne.symm hxy
            simp only [hxy, hyx, ↓reduceIte]
            simpa [conjTranspose_apply] using congrFun (congrFun hΓh.eq x) y
        · have heq : Γ' ⊙ disagreeMat inp i = Γ ⊙ disagreeMat inp i := by
            ext x y
            simp only [Matrix.hadamard_apply, Γ', disagreeMat_apply, Matrix.of_apply]
            by_cases hxy : x = y
            · subst hxy; simp
            · simp [hxy]
          rw [heq]; exact hΓop i
      have hhval_eq : hval Γ = hval Γ' := by
        dsimp only [hval]
        congr 1; ext w
        refine exists_congr fun Ψ => and_congr_right fun hΨ => ?_
        have hobj : g Γ Ψ = g Γ' Ψ := by
          simp only [g, hsInnerRe_def, hsInner_eq_sum]
          congr 1
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases hxy : x = y
          · subst hxy
            simp [Matrix.hadamard_apply, allOnes_apply, hΨ.1.2 x]
          · simp [Γ', hxy]
        simp [hobj, g]
      rw [hhval_eq, ← hΓopt_val]
      exact hΓopt_max Γ' hΓ'_mem
    refine le_antisymm ?_ ?_
    · rw [← hΓopt_val]
      exact le_csSup ⟨distAdv inp f μ ε, by rintro _ ⟨Γ, hΓh, hΓop, rfl⟩; exact hle_all Γ hΓh hΓop⟩
        ⟨Γopt, hΓopt_mem.1, hΓopt_mem.2.2, rfl⟩
    · exact csSup_le ⟨_, Γopt, hΓopt_mem.1, hΓopt_mem.2.2, rfl⟩
        fun _ ⟨Γ, hΓh, hΓop, hEq⟩ => hEq ▸ hle_all Γ hΓh hΓop
  exact ⟨hminimax, hunrest, ⟨Γopt, hΓopt_mem, hΓopt_val⟩, hinner_att⟩

end UniversalCert

/-! ### Worst-case adversary bound and `prop:recovering-worst-case-adversary` (Appendix D.2) -/

section RecoveringWorstCase

variable {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]

/-- Worst-case negative-weight adversary bound for a functional problem `f : Dom → Ω`:
`Adv^±(f) := filteredGamma2 Δ_f {Δ_i ⊙ Δ_f}`. -/
@[expose] noncomputable def advPM [DecidableEq Ω]
    (inp : Dom → ι → Bool) (f : Dom → Ω) : ℝ :=
  filteredGamma2 (funcDisagreeMat f) (fun i => disagreeMat inp i ⊙ funcDisagreeMat f)

/-- `gamma2 G ≤ 1` for any Gram matrix `G`. -/
lemma gamma2_le_one_of_isGramMatrix {G : Matrix Dom Dom ℂ} (hG : IsGramMatrix G) :
    gamma2 G ≤ 1 := by
  obtain ⟨v, hv⟩ := exists_gram_vectors hG.1
  have hv_norm : ∀ x : Dom, ‖v x‖ ^ 2 = 1 := fun x => by
    have h1 := hv x x
    rw [hG.2 x] at h1
    have hre := congrArg Complex.re h1
    have hsq : (inner ℂ (v x) (v x)).re = ‖v x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (v x)
    rw [hsq, Complex.one_re] at hre
    exact hre
  let u : Unit → Dom → EuclideanSpace ℂ Dom := fun _ => v
  have hu : ∀ x : Dom, ∑ _ : Unit, ‖u () x‖ ^ 2 ≤ (1 : ℝ) ^ 2 := fun x => by
    simp [u, hv_norm x]
  have hfac : ∀ x y : Dom, G x y = ∑ _ : Unit, allOnes Dom x y * inner ℂ (u () x) (u () y) :=
    fun x y => by simp [u, allOnes_apply, hv x y]
  refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
  rintro _ ⟨Γ, hΓ, rfl⟩
  have hbound := opNorm_hadamard_le_of_filtered_vec_factor G Γ (fun _ : Unit => allOnes Dom)
    u u zero_le_one zero_le_one hu hu hfac (fun _ => by
      have heq : Γ ⊙ allOnes Dom = Γ := by ext x y; simp [Matrix.hadamard_apply, allOnes_apply]
      rw [heq]; exact hΓ)
  simpa using hbound

/-- For any functional problem `f : Dom → Ω`, `γ_2(Δ_f) ≤ 2`. -/
lemma gamma2_funcDisagreeMat_le_two [DecidableEq Ω] (f : Dom → Ω) :
    gamma2 (funcDisagreeMat f) ≤ 2 := by
  have hJ : gamma2 (allOnes Dom) ≤ 1 :=
    gamma2_le_one_of_isGramMatrix ⟨allOnes_posSemidef, fun x => by simp [allOnes_apply]⟩
  have hA : gamma2 (funcAgreeMat f) ≤ 1 :=
    gamma2_le_one_of_isGramMatrix (funcAgreeMat_isGramMatrix f)
  have hsub : funcDisagreeMat f = allOnes Dom - funcAgreeMat f := by
    ext x y
    simp only [funcDisagreeMat_apply, allOnes_apply, funcAgreeMat_apply, Matrix.sub_apply
      ]
    by_cases h : f x = f y <;> simp [h]
  refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
  rintro _ ⟨Γ, hΓ, rfl⟩
  have hhad : Γ ⊙ funcDisagreeMat f = Γ ⊙ allOnes Dom - Γ ⊙ funcAgreeMat f := by
    ext x y; rw [hsub]; simp [Matrix.hadamard_apply]; ring
  rw [hhad]
  have htri : opNorm (Γ ⊙ allOnes Dom - Γ ⊙ funcAgreeMat f) ≤
      opNorm (Γ ⊙ allOnes Dom) + opNorm (Γ ⊙ funcAgreeMat f) := by
    simpa [sub_eq_add_neg, opNorm_neg] using opNorm_add_le (Γ ⊙ allOnes Dom) (-(Γ ⊙ funcAgreeMat f))
  have h1 : opNorm (Γ ⊙ allOnes Dom) ≤ gamma2 (allOnes Dom) :=
    le_csSup (gamma2_bddAbove (allOnes Dom)) ⟨Γ, hΓ, rfl⟩
  have h2 : opNorm (Γ ⊙ funcAgreeMat f) ≤ gamma2 (funcAgreeMat f) :=
    le_csSup (gamma2_bddAbove (funcAgreeMat f)) ⟨Γ, hΓ, rfl⟩
  linarith

/-- For any decision problem `g : Dom → Bool`, `γ_2(Δ_g) ≤ 1`. -/
lemma gamma2_decision_disagreeMat_le_one (g : Dom → Bool) :
    gamma2 (funcDisagreeMat g) ≤ 1 := by
  have heq : funcDisagreeMat g = disagreeMat (fun x (_ : Unit) => g x) () := by
    ext x y; rfl
  rw [heq]
  exact gamma2_disagreeMat_le_one (fun x (_ : Unit) => g x) ()

/-- `filteredGamma2 Δ_f {Δ_i} ≤ 2 * advPM inp f` for any functional problem `f`. -/
lemma filteredGamma2_funcDisagree_le_two_mul_advPM [DecidableEq Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp) (f : Dom → Ω) :
    filteredGamma2 (funcDisagreeMat f) (disagreeMat inp) ≤ 2 * advPM inp f := by
  have hcov_f : FiltersCover (funcDisagreeMat f)
      (fun i => disagreeMat inp i ⊙ funcDisagreeMat f) := by
    intro x y hne
    have hf : f x ≠ f y := by
      intro heq; exact hne (by simp [funcDisagreeMat_apply, heq])
    have hxy : x ≠ y := fun h => hf (congrArg f h)
    have hex : ∃ i : ι, inp x i ≠ inp y i := by
      by_contra hall; push Not at hall; exact hxy (hinj (funext hall))
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    simp [Matrix.hadamard_apply, disagreeMat_apply, funcDisagreeMat_apply, hi, hf]
  refine csSup_le ⟨0, 0, fun _ => by simp, by simp⟩ ?_
  rintro _ ⟨Γ, hΓ, rfl⟩
  have hΓ'_feas : ∀ i : ι,
      opNorm ((((1 / 2 : ℝ) : ℂ) • Γ) ⊙ (disagreeMat inp i ⊙ funcDisagreeMat f)) ≤ 1 := by
    intro i
    have heq : (((1 / 2 : ℝ) : ℂ) • Γ) ⊙ (disagreeMat inp i ⊙ funcDisagreeMat f) =
        ((1 / 2 : ℝ) : ℂ) • ((Γ ⊙ disagreeMat inp i) ⊙ funcDisagreeMat f) := by
      ext x y; simp only [Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [heq, opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have h1 := opNorm_hadamard_le_gamma2_mul_opNorm (funcDisagreeMat f) (Γ ⊙ disagreeMat inp i)
    have h2 : gamma2 (funcDisagreeMat f) * opNorm (Γ ⊙ disagreeMat inp i) ≤ 2 * 1 :=
      mul_le_mul (gamma2_funcDisagreeMat_le_two f) (hΓ i) (opNorm_nonneg _) (by norm_num)
    linarith
  have hle : opNorm ((((1 / 2 : ℝ) : ℂ) • Γ) ⊙ funcDisagreeMat f) ≤ advPM inp f :=
    le_csSup (filteredGamma2_bddAbove hcov_f) ⟨((1 / 2 : ℝ) : ℂ) • Γ, hΓ'_feas, rfl⟩
  have hsmul : opNorm ((((1 / 2 : ℝ) : ℂ) • Γ) ⊙ funcDisagreeMat f) =
      (1 / 2 : ℝ) * opNorm (Γ ⊙ funcDisagreeMat f) := by
    have heq : (((1 / 2 : ℝ) : ℂ) • Γ) ⊙ funcDisagreeMat f =
        ((1 / 2 : ℝ) : ℂ) • (Γ ⊙ funcDisagreeMat f) := by
      ext x y; simp only [Matrix.hadamard_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [heq, opNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  rw [hsmul] at hle
  linarith

omit [Fintype Dom] [DecidableEq Dom] in
private lemma filtersCover_funcDisagreeMat_of_injective [DecidableEq Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp) (f : Dom → Ω) :
    FiltersCover (funcDisagreeMat f) (disagreeMat inp) := by
  intro x y hne
  have hxy : x ≠ y := by rintro rfl; exact hne (by simp [funcDisagreeMat_apply])
  have hex : ∃ i : ι, inp x i ≠ inp y i := by
    by_contra hall; push Not at hall; exact hxy (hinj (funext hall))
  obtain ⟨i, hi⟩ := hex
  exact ⟨i, by simp [disagreeMat_apply, hi]⟩

/-- For a decision problem `g : Dom → Bool`, `filteredGamma2 Δ_g {Δ_i} = advPM inp g`. -/
lemma filteredGamma2_decision_disagree_eq_advPM
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp) (g : Dom → Bool) :
    filteredGamma2 (funcDisagreeMat g) (disagreeMat inp) = advPM inp g := by
  have hcov : FiltersCover (funcDisagreeMat g) (disagreeMat inp) :=
    filtersCover_funcDisagreeMat_of_injective hinj g
  have hcov_f : FiltersCover (funcDisagreeMat g)
      (fun i => disagreeMat inp i ⊙ funcDisagreeMat g) := by
    intro x y hne
    have hg : g x ≠ g y := fun heq => hne (by simp [funcDisagreeMat_apply, heq])
    have hxy : x ≠ y := fun h => hg (congrArg g h)
    have hex : ∃ i : ι, inp x i ≠ inp y i := by
      by_contra hall; push Not at hall; exact hxy (hinj (funext hall))
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, by simp [Matrix.hadamard_apply, disagreeMat_apply, funcDisagreeMat_apply, hi, hg]⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, 0, fun _ => by simp, by simp⟩ ?_
    rintro _ ⟨Γ, hΓ, rfl⟩
    have hΓ_feas : ∀ i : ι, opNorm (Γ ⊙ (disagreeMat inp i ⊙ funcDisagreeMat g)) ≤ 1 := fun i => by
      have heq : Γ ⊙ (disagreeMat inp i ⊙ funcDisagreeMat g) =
          (Γ ⊙ disagreeMat inp i) ⊙ funcDisagreeMat g := by
        ext x y; simp [Matrix.hadamard_apply]; ring
      rw [heq]
      calc opNorm ((Γ ⊙ disagreeMat inp i) ⊙ funcDisagreeMat g)
          ≤ gamma2 (funcDisagreeMat g) * opNorm (Γ ⊙ disagreeMat inp i) :=
            opNorm_hadamard_le_gamma2_mul_opNorm _ _
        _ ≤ 1 * 1 := mul_le_mul (gamma2_decision_disagreeMat_le_one g) (hΓ i)
            (opNorm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact le_csSup (filteredGamma2_bddAbove hcov_f) ⟨Γ, hΓ_feas, rfl⟩
  · refine csSup_le ⟨0, 0, fun _ => by simp, by simp⟩ ?_
    rintro _ ⟨Γ, hΓ, rfl⟩
    let Γ' : Matrix Dom Dom ℂ := Γ ⊙ funcDisagreeMat g
    have hΓ'_feas : ∀ i : ι, opNorm (Γ' ⊙ disagreeMat inp i) ≤ 1 := fun i => by
      have heq : Γ' ⊙ disagreeMat inp i = Γ ⊙ (disagreeMat inp i ⊙ funcDisagreeMat g) := by
        ext x y; simp [Γ', Matrix.hadamard_apply]; ring
      rw [heq]; exact hΓ i
    have hobj : Γ' ⊙ funcDisagreeMat g = Γ ⊙ funcDisagreeMat g := by
      ext x y
      simp only [Γ', Matrix.hadamard_apply, funcDisagreeMat_apply]
      by_cases h : g x ≠ g y <;> simp [h]
    rw [← hobj]
    exact le_csSup (filteredGamma2_bddAbove hcov) ⟨Γ', hΓ'_feas, rfl⟩

/-- Proposition 5.3 (`prop:recovering-worst-case-adversary`, functional case, Appendix D.2):
for any functional problem `f : Dom → Ω`, injective `inp : Dom → ι → Bool`, and `ε ∈ [0, 1/2)`,
`(1 - 4 √ε) * advPM inp f ≤ sSup {v | ∃ μ, IsProbDist μ ∧
  v = distAdv inp (fun x => {f x}) μ ε} ≤ 2 * advPM inp f`. -/
theorem recovering_worst_case_adversary [Nonempty Dom] [Finite ι] [Fintype Ω] [DecidableEq Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    (f : Dom → Ω) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    let supAdv : ℝ :=
      sSup {v : ℝ | ∃ μ : Dom → ℝ, IsProbDist μ ∧ v = distAdv inp (fun x => {f x}) μ ε}
    (1 - 4 * Real.sqrt ε) * advPM inp f ≤ supAdv ∧ supAdv ≤ 2 * advPM inp f := by
  intro supAdv
  have hΔf_herm : (funcDisagreeMat f).IsHermitian := funcDisagreeMat_isHermitian f
  have hΔi_herm : ∀ i : ι, (disagreeMat inp i).IsHermitian := disagreeMat_isHermitian inp
  have hΔi_real : ∀ i : ι, IsRealMatrix (disagreeMat inp i) := fun i x y => by
    simp only [disagreeMat_apply]; split_ifs <;> simp
  have hZf_herm : ∀ i : ι, (disagreeMat inp i ⊙ funcDisagreeMat f).IsHermitian := fun i => by
    ext x y
    have h1 := congrFun (congrFun (hΔi_herm i).eq x) y
    have h2 := congrFun (congrFun hΔf_herm.eq x) y
    simp only [conjTranspose_apply, Matrix.hadamard_apply, star_mul'] at h1 h2 ⊢
    rw [h1, h2]
  have hZf_real : ∀ i : ι, IsRealMatrix (disagreeMat inp i ⊙ funcDisagreeMat f) := fun i x y => by
    simp only [Matrix.hadamard_apply, disagreeMat_apply, funcDisagreeMat_apply]
    split_ifs <;> simp
  have hcov : FiltersCover (funcDisagreeMat f) (disagreeMat inp) :=
    filtersCover_funcDisagreeMat_of_injective hinj f
  have hcov_f : FiltersCover (funcDisagreeMat f)
      (fun i => disagreeMat inp i ⊙ funcDisagreeMat f) := by
    intro x y hne
    have hf : f x ≠ f y := fun heq => hne (by simp [funcDisagreeMat_apply, heq])
    have hxy : x ≠ y := fun h => hf (congrArg f h)
    have hex : ∃ i : ι, inp x i ≠ inp y i := by
      by_contra hall; push Not at hall; exact hxy (hinj (funext hall))
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, by simp [Matrix.hadamard_apply, disagreeMat_apply, funcDisagreeMat_apply, hi, hf]⟩
  have hμ_ex : ∃ μ : Dom → ℝ, IsProbDist μ := by
    obtain ⟨x₀⟩ := ‹Nonempty Dom›
    refine ⟨fun x => if x = x₀ then 1 else 0, fun x => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp
  have havg_to_worst :
      filteredGamma2 (funcDisagreeMat f) (disagreeMat inp) =
        sSup {v : ℝ | ∃ μ : Dom → ℝ, IsProbDist μ ∧
          v = distGamma2 μ (funcDisagreeMat f) (disagreeMat inp)} :=
    (average_to_worst_gamma2 hΔf_herm hΔi_herm hΔi_real hcov).1.symm
  have havg_to_worst_f :
      advPM inp f =
        sSup {v : ℝ | ∃ μ : Dom → ℝ, IsProbDist μ ∧
          v = distGamma2 μ (funcDisagreeMat f) (fun i => disagreeMat inp i ⊙ funcDisagreeMat f)} :=
    (average_to_worst_gamma2 hΔf_herm hZf_herm hZf_real hcov_f).1.symm
  -- Upper bound for every μ: Adv_ε^μ(f) ≤ distGamma2 μ Δ_f {Δ_i} ≤ filteredGamma2 Δ_f {Δ_i} ≤ 2
  -- Adv^±(f)
  have hle_each : ∀ μ : Dom → ℝ, IsProbDist μ →
      distAdv inp (fun x => {f x}) μ ε ≤ filteredGamma2 (funcDisagreeMat f) (disagreeMat inp) := by
    intro μ hμ
    have hA_mem : funcAgreeMat f ∈ validGramSet (fun x => {f x}) μ ε :=
      funcAgreeMat_mem_validGramSet f hμ hε0
    have hsub : allOnes Dom - funcAgreeMat f = funcDisagreeMat f := by
      ext x y; simp only [allOnes_apply, funcAgreeMat_apply, funcDisagreeMat_apply,
        Matrix.sub_apply]
      by_cases h : f x = f y <;> simp [h]
    have h1 : distAdv inp (fun x => {f x}) μ ε ≤
        distGamma2 μ (funcDisagreeMat f) (disagreeMat inp) := by
      rw [← hsub]
      exact distAdv_le_of_mem hinj hμ hA_mem
    have h2 : distGamma2 μ (funcDisagreeMat f) (disagreeMat inp) ≤
        filteredGamma2 (funcDisagreeMat f) (disagreeMat inp) := by
      refine csSup_le ⟨0, 0, fun _ => by simp, by simp [hsInner_def]⟩ ?_
      rintro _ ⟨Γ, hΓ, rfl⟩
      have htr_proj : (distProj μ).traceNorm = 1 := by
        rw [PosSemidef.traceNorm_eq_trace_re (distProj_posSemidef μ)]
        simp only [Matrix.trace, Matrix.diag, distProj_apply, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (hμ.1 _), Complex.re_sum, Complex.ofReal_re, hμ.2]
      have hre : hsInner Γ (funcDisagreeMat f ⊙ distProj μ) =
          hsInner (Γ ⊙ funcDisagreeMat f) (distProj μ) := by
        rw [hsInner_eq_sum, hsInner_eq_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        have hr : star (funcDisagreeMat f x y) = funcDisagreeMat f x y := by
          simp only [funcDisagreeMat_apply]; split_ifs <;> simp
        simp only [Matrix.hadamard_apply, star_mul', hr]; ring
      rw [hre]
      calc ‖hsInner (Γ ⊙ funcDisagreeMat f) (distProj μ)‖
          ≤ opNorm (Γ ⊙ funcDisagreeMat f) * (distProj μ).traceNorm :=
            norm_hsInner_le_opNorm_mul_traceNorm _ _
        _ = opNorm (Γ ⊙ funcDisagreeMat f) := by rw [htr_proj, mul_one]
        _ ≤ filteredGamma2 (funcDisagreeMat f) (disagreeMat inp) :=
            le_csSup (filteredGamma2_bddAbove hcov) ⟨Γ, hΓ, rfl⟩
    exact h1.trans h2
  have hbdd_sup : BddAbove {v : ℝ | ∃ μ : Dom → ℝ, IsProbDist μ ∧
      v = distAdv inp (fun x => {f x}) μ ε} :=
    ⟨filteredGamma2 (funcDisagreeMat f) (disagreeMat inp), by
      rintro _ ⟨μ, hμ, rfl⟩; exact hle_each μ hμ⟩
  have hne_sup : {v : ℝ | ∃ μ : Dom → ℝ, IsProbDist μ ∧
      v = distAdv inp (fun x => {f x}) μ ε}.Nonempty := by
    obtain ⟨μ₀, hμ₀⟩ := hμ_ex
    exact ⟨_, μ₀, hμ₀, rfl⟩
  have hupper : supAdv ≤ 2 * advPM inp f := by
    calc supAdv ≤ filteredGamma2 (funcDisagreeMat f) (disagreeMat inp) :=
          csSup_le hne_sup fun _ ⟨μ, hμ, hEq⟩ => hEq ▸ hle_each μ hμ
      _ ≤ 2 * advPM inp f := filteredGamma2_funcDisagree_le_two_mul_advPM hinj f
  -- Lower bound: for every μ, distGamma2 μ Δ_f {Δ_i^f} - 4 √ε Adv^±(f) ≤ Adv_ε^μ(f) ≤ supAdv
  have hlower_each : ∀ μ : Dom → ℝ, IsProbDist μ →
      distGamma2 μ (funcDisagreeMat f) (fun i => disagreeMat inp i ⊙ funcDisagreeMat f) ≤
        supAdv + 4 * Real.sqrt ε * advPM inp f := by
    intro μ hμ
    have hne_G : (validGramSet (fun x => {f x}) μ ε).Nonempty :=
      ⟨funcAgreeMat f, funcAgreeMat_mem_validGramSet f hμ hε0⟩
    obtain ⟨Ψ, hΨ, hΨ_eq⟩ := distAdv_attained hinj hμ hne_G
    have hadv_le : distAdv inp (fun x => {f x}) μ ε ≤ supAdv :=
      le_csSup hbdd_sup ⟨μ, hμ, rfl⟩
    let Zf : ι → Matrix Dom Dom ℂ := fun i => disagreeMat inp i ⊙ funcDisagreeMat f
    have hdiag_JΨ : ∀ x : Dom, (allOnes Dom - Ψ) x x = 0 := fun x => by
      simp [allOnes_apply, hΨ.1.2 x]
    have hcov_JΨ : FiltersCoverSupport μ (allOnes Dom - Ψ) (disagreeMat inp) := fun x y _ _ h =>
      filtersCover_disagreeMat_of_zeroDiag hinj hdiag_JΨ x y h
    have hcov_Ψf : FiltersCoverSupport μ (Ψ ⊙ funcDisagreeMat f) Zf := by
      intro x y _ _ hne
      have hf : f x ≠ f y :=
        fun heq => hne (by simp [Matrix.hadamard_apply, funcDisagreeMat_apply, heq])
      have hxy : x ≠ y := fun h => hf (congrArg f h)
      have hex : ∃ i : ι, inp x i ≠ inp y i := by
        by_contra hall; push Not at hall; exact hxy (hinj (funext hall))
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, by simp [Zf, Matrix.hadamard_apply, disagreeMat_apply, funcDisagreeMat_apply, hi,
        hf]⟩
    -- Step 1: distGamma2 μ ((J - Ψ) ⊙ Δ_f) Zf ≤ distGamma2 μ (J - Ψ) {Δ_i}
    have hstep1 : distGamma2 μ ((allOnes Dom - Ψ) ⊙ funcDisagreeMat f) Zf ≤
        distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) := by
      refine csSup_le ⟨0, 0, fun _ => by simp, by simp [hsInner_def]⟩ ?_
      rintro _ ⟨Γ, hΓ, rfl⟩
      let Γ' : Matrix Dom Dom ℂ := Γ ⊙ funcDisagreeMat f
      have hΓ'_feas : ∀ i : ι, opNorm (Γ' ⊙ disagreeMat inp i) ≤ 1 := fun i => by
        have heq : Γ' ⊙ disagreeMat inp i = Γ ⊙ Zf i := by
          ext x y; simp [Γ', Zf, Matrix.hadamard_apply]; ring
        rw [heq]; exact hΓ i
      have hobj : hsInner Γ (((allOnes Dom - Ψ) ⊙ funcDisagreeMat f) ⊙ distProj μ) =
          hsInner Γ' ((allOnes Dom - Ψ) ⊙ distProj μ) := by
        rw [hsInner_eq_sum, hsInner_eq_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        have hr : star (funcDisagreeMat f x y) = funcDisagreeMat f x y := by
          simp only [funcDisagreeMat_apply]; split_ifs <;> simp
        simp only [Γ', Matrix.hadamard_apply, star_mul', hr]; ring
      rw [hobj]
      exact le_csSup (distGamma2_bddAbove hμ hcov_JΨ) ⟨Γ', hΓ'_feas, rfl⟩
    -- Step 2: triangle inequality Δ_f = (J - Ψ) ⊙ Δ_f + Ψ ⊙ Δ_f
    have hsplit : funcDisagreeMat f =
        (allOnes Dom - Ψ) ⊙ funcDisagreeMat f + Ψ ⊙ funcDisagreeMat f := by
      ext x y
      simp only [Matrix.add_apply, Matrix.hadamard_apply, Matrix.sub_apply, allOnes_apply
        ]
      ring
    have hstep2 : distGamma2 μ (funcDisagreeMat f) Zf ≤
        distGamma2 μ ((allOnes Dom - Ψ) ⊙ funcDisagreeMat f) Zf +
        distGamma2 μ (Ψ ⊙ funcDisagreeMat f) Zf := by
      have hcov_l : FiltersCoverSupport μ ((allOnes Dom - Ψ) ⊙ funcDisagreeMat f) Zf := by
        intro x y _ _ hne
        have hf : f x ≠ f y := fun heq =>
          hne (by simp [Matrix.hadamard_apply, funcDisagreeMat_apply, heq])
        have hxy : x ≠ y := fun h => hf (congrArg f h)
        have hex : ∃ i : ι, inp x i ≠ inp y i := by
          by_contra hall; push Not at hall; exact hxy (hinj (funext hall))
        obtain ⟨i, hi⟩ := hex
        exact ⟨i, by simp [Zf, Matrix.hadamard_apply, disagreeMat_apply, funcDisagreeMat_apply, hi,
          hf]⟩
      have hadd := distGamma2_add_le hμ hcov_l hcov_Ψf
      rwa [← hsplit] at hadd
    -- Step 3: distGamma2 μ (Ψ ⊙ Δ_f) Zf ≤ ‖Ψ ⊙ Δ_f ⊙ |μ⟩⟨μ|‖_tr * filteredGamma2 Δ_f Zf
    have hstep3 : distGamma2 μ (Ψ ⊙ funcDisagreeMat f) Zf ≤
        (Ψ ⊙ funcDisagreeMat f ⊙ distProj μ).traceNorm * advPM inp f := by
      have hIdem : (Ψ ⊙ funcDisagreeMat f) ⊙ funcDisagreeMat f = Ψ ⊙ funcDisagreeMat f := by
        ext x y; simp only [Matrix.hadamard_apply, funcDisagreeMat_apply]
        by_cases h : f x ≠ f y <;> simp [h]
      have h := distGamma2_hadamard_le_traceNorm_mul_filteredGamma2 (μ := μ)
        (A := Ψ ⊙ funcDisagreeMat f) (B := funcDisagreeMat f) (Z := Zf) hZf_real hcov_f
      rwa [hIdem] at h
    -- Step 4: ‖Ψ ⊙ Δ_f ⊙ |μ⟩⟨μ|‖_tr ≤ 4 √ε
    have hstep4 : (Ψ ⊙ funcDisagreeMat f ⊙ distProj μ).traceNorm ≤ 4 * Real.sqrt ε :=
      traceNorm_funcDisagree_le hμ (by linarith) hΨ
    have hadv_nn : 0 ≤ advPM inp f := filteredGamma2_nonneg hcov_f
    have hstep34 : distGamma2 μ (Ψ ⊙ funcDisagreeMat f) Zf ≤ 4 * Real.sqrt ε * advPM inp f :=
      hstep3.trans (mul_le_mul_of_nonneg_right hstep4 hadv_nn)
    linarith
  have hlower : (1 - 4 * Real.sqrt ε) * advPM inp f ≤ supAdv := by
    have hne_f : {v : ℝ | ∃ μ : Dom → ℝ, IsProbDist μ ∧
        v = distGamma2 μ (funcDisagreeMat f)
          (fun i => disagreeMat inp i ⊙ funcDisagreeMat f)}.Nonempty := by
      obtain ⟨μ₀, hμ₀⟩ := hμ_ex
      exact ⟨_, μ₀, hμ₀, rfl⟩
    have hsup_le : sSup {v : ℝ | ∃ μ : Dom → ℝ, IsProbDist μ ∧
        v = distGamma2 μ (funcDisagreeMat f)
          (fun i => disagreeMat inp i ⊙ funcDisagreeMat f)} ≤
        supAdv + 4 * Real.sqrt ε * advPM inp f :=
      csSup_le hne_f fun _ ⟨μ, hμ, hEq⟩ => hEq ▸ hlower_each μ hμ
    rw [← havg_to_worst_f] at hsup_le
    linarith
  exact ⟨hlower, hupper⟩

/-- Proposition 5.3 (`prop:recovering-worst-case-adversary`, tighter decision case, Appendix D.2):
for any decision problem `g : Dom → Bool`, injective `inp : Dom → ι → Bool`, and `ε ∈ [0, 1/2)`,
`(1 - 2 √(ε(1-ε))) * advPM inp g ≤ sSup {v | ∃ μ, IsProbDist μ ∧
  v = distAdv inp (fun x => {g x}) μ ε} ≤ advPM inp g`. -/
theorem recovering_worst_case_adversary_decision [Nonempty Dom] [Finite ι]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    (g : Dom → Bool) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    let supAdv : ℝ :=
      sSup {v : ℝ | ∃ μ : Dom → ℝ, IsProbDist μ ∧ v = distAdv inp (fun x => {g x}) μ ε}
    (1 - 2 * Real.sqrt (ε * (1 - ε))) * advPM inp g ≤ supAdv ∧ supAdv ≤ advPM inp g := by
  intro supAdv
  have hΔg_herm : (funcDisagreeMat g).IsHermitian := funcDisagreeMat_isHermitian g
  have hΔi_herm : ∀ i : ι, (disagreeMat inp i).IsHermitian := disagreeMat_isHermitian inp
  have hZf_herm : ∀ i : ι, (disagreeMat inp i ⊙ funcDisagreeMat g).IsHermitian := fun i => by
    ext x y
    have h1 := congrFun (congrFun (hΔi_herm i).eq x) y
    have h2 := congrFun (congrFun hΔg_herm.eq x) y
    simp only [conjTranspose_apply, Matrix.hadamard_apply, star_mul'] at h1 h2 ⊢
    rw [h1, h2]
  have hZf_real : ∀ i : ι, IsRealMatrix (disagreeMat inp i ⊙ funcDisagreeMat g) := fun i x y => by
    simp only [Matrix.hadamard_apply, disagreeMat_apply, funcDisagreeMat_apply]
    split_ifs <;> simp
  have hcov : FiltersCover (funcDisagreeMat g) (disagreeMat inp) :=
    filtersCover_funcDisagreeMat_of_injective hinj g
  have hcov_f : FiltersCover (funcDisagreeMat g)
      (fun i => disagreeMat inp i ⊙ funcDisagreeMat g) := by
    intro x y hne
    have hg : g x ≠ g y := fun heq => hne (by simp [funcDisagreeMat_apply, heq])
    have hxy : x ≠ y := fun h => hg (congrArg g h)
    have hex : ∃ i : ι, inp x i ≠ inp y i := by
      by_contra hall; push Not at hall; exact hxy (hinj (funext hall))
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, by simp [Matrix.hadamard_apply, disagreeMat_apply, funcDisagreeMat_apply, hi, hg]⟩
  have hμ_ex : ∃ μ : Dom → ℝ, IsProbDist μ := by
    obtain ⟨x₀⟩ := ‹Nonempty Dom›
    refine ⟨fun x => if x = x₀ then 1 else 0, fun x => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp
  have havg_to_worst_f :
      advPM inp g =
        sSup {v : ℝ | ∃ μ : Dom → ℝ, IsProbDist μ ∧
          v = distGamma2 μ (funcDisagreeMat g) (fun i => disagreeMat inp i ⊙ funcDisagreeMat g)} :=
    (average_to_worst_gamma2 hΔg_herm hZf_herm hZf_real hcov_f).1.symm
  have hle_each : ∀ μ : Dom → ℝ, IsProbDist μ →
      distAdv inp (fun x => {g x}) μ ε ≤ advPM inp g := by
    intro μ hμ
    have hA_mem : funcAgreeMat g ∈ validGramSet (fun x => {g x}) μ ε :=
      funcAgreeMat_mem_validGramSet g hμ hε0
    have hsub : allOnes Dom - funcAgreeMat g = funcDisagreeMat g := by
      ext x y; simp only [allOnes_apply, funcAgreeMat_apply, funcDisagreeMat_apply,
        Matrix.sub_apply]
      by_cases h : g x = g y <;> simp [h]
    have h1 : distAdv inp (fun x => {g x}) μ ε ≤
        distGamma2 μ (funcDisagreeMat g) (disagreeMat inp) := by
      rw [← hsub]
      exact distAdv_le_of_mem hinj hμ hA_mem
    have h2 : distGamma2 μ (funcDisagreeMat g) (disagreeMat inp) ≤
        filteredGamma2 (funcDisagreeMat g) (disagreeMat inp) := by
      refine csSup_le ⟨0, 0, fun _ => by simp, by simp [hsInner_def]⟩ ?_
      rintro _ ⟨Γ, hΓ, rfl⟩
      have htr_proj : (distProj μ).traceNorm = 1 := by
        rw [PosSemidef.traceNorm_eq_trace_re (distProj_posSemidef μ)]
        simp only [Matrix.trace, Matrix.diag, distProj_apply, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (hμ.1 _), Complex.re_sum, Complex.ofReal_re, hμ.2]
      have hre : hsInner Γ (funcDisagreeMat g ⊙ distProj μ) =
          hsInner (Γ ⊙ funcDisagreeMat g) (distProj μ) := by
        rw [hsInner_eq_sum, hsInner_eq_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        have hr : star (funcDisagreeMat g x y) = funcDisagreeMat g x y := by
          simp only [funcDisagreeMat_apply]; split_ifs <;> simp
        simp only [Matrix.hadamard_apply, star_mul', hr]; ring
      rw [hre]
      calc ‖hsInner (Γ ⊙ funcDisagreeMat g) (distProj μ)‖
          ≤ opNorm (Γ ⊙ funcDisagreeMat g) * (distProj μ).traceNorm :=
            norm_hsInner_le_opNorm_mul_traceNorm _ _
        _ = opNorm (Γ ⊙ funcDisagreeMat g) := by rw [htr_proj, mul_one]
        _ ≤ filteredGamma2 (funcDisagreeMat g) (disagreeMat inp) :=
            le_csSup (filteredGamma2_bddAbove hcov) ⟨Γ, hΓ, rfl⟩
    rw [filteredGamma2_decision_disagree_eq_advPM hinj g] at h2
    exact h1.trans h2
  have hbdd_sup : BddAbove {v : ℝ | ∃ μ : Dom → ℝ, IsProbDist μ ∧
      v = distAdv inp (fun x => {g x}) μ ε} :=
    ⟨advPM inp g, by rintro _ ⟨μ, hμ, rfl⟩; exact hle_each μ hμ⟩
  have hne_sup : {v : ℝ | ∃ μ : Dom → ℝ, IsProbDist μ ∧
      v = distAdv inp (fun x => {g x}) μ ε}.Nonempty := by
    obtain ⟨μ₀, hμ₀⟩ := hμ_ex
    exact ⟨_, μ₀, hμ₀, rfl⟩
  have hupper : supAdv ≤ advPM inp g :=
    csSup_le hne_sup fun _ ⟨μ, hμ, hEq⟩ => hEq ▸ hle_each μ hμ
  have hlower_each : ∀ μ : Dom → ℝ, IsProbDist μ →
      distGamma2 μ (funcDisagreeMat g) (fun i => disagreeMat inp i ⊙ funcDisagreeMat g) ≤
        supAdv + 2 * Real.sqrt (ε * (1 - ε)) * advPM inp g := by
    intro μ hμ
    have hne_G : (validGramSet (fun x => {g x}) μ ε).Nonempty :=
      ⟨funcAgreeMat g, funcAgreeMat_mem_validGramSet g hμ hε0⟩
    obtain ⟨Ψ, hΨ, hΨ_eq⟩ := distAdv_attained hinj hμ hne_G
    have hadv_le : distAdv inp (fun x => {g x}) μ ε ≤ supAdv :=
      le_csSup hbdd_sup ⟨μ, hμ, rfl⟩
    let Zf : ι → Matrix Dom Dom ℂ := fun i => disagreeMat inp i ⊙ funcDisagreeMat g
    have hdiag_JΨ : ∀ x : Dom, (allOnes Dom - Ψ) x x = 0 := fun x => by
      simp [allOnes_apply, hΨ.1.2 x]
    have hcov_JΨ : FiltersCoverSupport μ (allOnes Dom - Ψ) (disagreeMat inp) := fun x y _ _ h =>
      filtersCover_disagreeMat_of_zeroDiag hinj hdiag_JΨ x y h
    have hcov_Ψf : FiltersCoverSupport μ (Ψ ⊙ funcDisagreeMat g) Zf := by
      intro x y _ _ hne
      have hg : g x ≠ g y :=
        fun heq => hne (by simp [Matrix.hadamard_apply, funcDisagreeMat_apply, heq])
      have hxy : x ≠ y := fun h => hg (congrArg g h)
      have hex : ∃ i : ι, inp x i ≠ inp y i := by
        by_contra hall; push Not at hall; exact hxy (hinj (funext hall))
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, by simp [Zf, Matrix.hadamard_apply, disagreeMat_apply, funcDisagreeMat_apply, hi,
        hg]⟩
    have hstep1 : distGamma2 μ ((allOnes Dom - Ψ) ⊙ funcDisagreeMat g) Zf ≤
        distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) := by
      refine csSup_le ⟨0, 0, fun _ => by simp, by simp [hsInner_def]⟩ ?_
      rintro _ ⟨Γ, hΓ, rfl⟩
      let Γ' : Matrix Dom Dom ℂ := Γ ⊙ funcDisagreeMat g
      have hΓ'_feas : ∀ i : ι, opNorm (Γ' ⊙ disagreeMat inp i) ≤ 1 := fun i => by
        have heq : Γ' ⊙ disagreeMat inp i = Γ ⊙ Zf i := by
          ext x y; simp [Γ', Zf, Matrix.hadamard_apply]; ring
        rw [heq]; exact hΓ i
      have hobj : hsInner Γ (((allOnes Dom - Ψ) ⊙ funcDisagreeMat g) ⊙ distProj μ) =
          hsInner Γ' ((allOnes Dom - Ψ) ⊙ distProj μ) := by
        rw [hsInner_eq_sum, hsInner_eq_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        have hr : star (funcDisagreeMat g x y) = funcDisagreeMat g x y := by
          simp only [funcDisagreeMat_apply]; split_ifs <;> simp
        simp only [Γ', Matrix.hadamard_apply, star_mul', hr]; ring
      rw [hobj]
      exact le_csSup (distGamma2_bddAbove hμ hcov_JΨ) ⟨Γ', hΓ'_feas, rfl⟩
    have hsplit : funcDisagreeMat g =
        (allOnes Dom - Ψ) ⊙ funcDisagreeMat g + Ψ ⊙ funcDisagreeMat g := by
      ext x y
      simp only [Matrix.add_apply, Matrix.hadamard_apply, Matrix.sub_apply, allOnes_apply
        ]
      ring
    have hstep2 : distGamma2 μ (funcDisagreeMat g) Zf ≤
        distGamma2 μ ((allOnes Dom - Ψ) ⊙ funcDisagreeMat g) Zf +
        distGamma2 μ (Ψ ⊙ funcDisagreeMat g) Zf := by
      have hcov_l : FiltersCoverSupport μ ((allOnes Dom - Ψ) ⊙ funcDisagreeMat g) Zf := by
        intro x y _ _ hne
        have hg : g x ≠ g y := fun heq =>
          hne (by simp [Matrix.hadamard_apply, funcDisagreeMat_apply, heq])
        have hxy : x ≠ y := fun h => hg (congrArg g h)
        have hex : ∃ i : ι, inp x i ≠ inp y i := by
          by_contra hall; push Not at hall; exact hxy (hinj (funext hall))
        obtain ⟨i, hi⟩ := hex
        exact ⟨i, by simp [Zf, Matrix.hadamard_apply, disagreeMat_apply, funcDisagreeMat_apply, hi,
          hg]⟩
      have hadd := distGamma2_add_le hμ hcov_l hcov_Ψf
      rwa [← hsplit] at hadd
    have hstep3 : distGamma2 μ (Ψ ⊙ funcDisagreeMat g) Zf ≤
        (Ψ ⊙ funcDisagreeMat g ⊙ distProj μ).traceNorm * advPM inp g := by
      have hIdem : (Ψ ⊙ funcDisagreeMat g) ⊙ funcDisagreeMat g = Ψ ⊙ funcDisagreeMat g := by
        ext x y; simp only [Matrix.hadamard_apply, funcDisagreeMat_apply]
        by_cases h : g x ≠ g y <;> simp [h]
      have h := distGamma2_hadamard_le_traceNorm_mul_filteredGamma2 (μ := μ)
        (A := Ψ ⊙ funcDisagreeMat g) (B := funcDisagreeMat g) (Z := Zf) hZf_real hcov_f
      rwa [hIdem] at h
    have hstep4 : (Ψ ⊙ funcDisagreeMat g ⊙ distProj μ).traceNorm ≤
        2 * Real.sqrt (ε * (1 - ε)) :=
      traceNorm_decision_disagree_le hμ hε0 (le_of_lt hε) hΨ
    have hadv_nn : 0 ≤ advPM inp g := filteredGamma2_nonneg hcov_f
    have hstep34 : distGamma2 μ (Ψ ⊙ funcDisagreeMat g) Zf ≤
        2 * Real.sqrt (ε * (1 - ε)) * advPM inp g :=
      hstep3.trans (mul_le_mul_of_nonneg_right hstep4 hadv_nn)
    linarith
  have hlower : (1 - 2 * Real.sqrt (ε * (1 - ε))) * advPM inp g ≤ supAdv := by
    have hne_f : {v : ℝ | ∃ μ : Dom → ℝ, IsProbDist μ ∧
        v = distGamma2 μ (funcDisagreeMat g)
          (fun i => disagreeMat inp i ⊙ funcDisagreeMat g)}.Nonempty := by
      obtain ⟨μ₀, hμ₀⟩ := hμ_ex
      exact ⟨_, μ₀, hμ₀, rfl⟩
    have hsup_le : sSup {v : ℝ | ∃ μ : Dom → ℝ, IsProbDist μ ∧
        v = distGamma2 μ (funcDisagreeMat g)
          (fun i => disagreeMat inp i ⊙ funcDisagreeMat g)} ≤
        supAdv + 2 * Real.sqrt (ε * (1 - ε)) * advPM inp g :=
      csSup_le hne_f fun _ ⟨μ, hμ, hEq⟩ => hEq ▸ hlower_each μ hμ
    rw [← havg_to_worst_f] at hsup_le
    linarith
  exact ⟨hlower, hupper⟩

end RecoveringWorstCase

/-! ### Bounding query complexity (`adv-lowerbound`, `prop:adv-upperbound`, and Corollary) -/

section QueryBounds

variable {Dom ι Ω : Type*} [Fintype Dom] [DecidableEq Dom]

omit [DecidableEq Dom] in
/-- Monotonicity of `ComputesWithError` in the error threshold `ε`. -/
lemma computesWithError_mono [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {inp : Dom → ι → Bool} {f : Dom → Set Ω} {μ : Dom → ℝ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {T : ℕ}
    (h : ComputesWithError inp f μ ε₁ T) : ComputesWithError inp f μ ε₂ T := by
  rcases h with ⟨d, alg, M, hsucc⟩
  exact ⟨d, alg, M, by linarith⟩

/-- Proposition 5.4 (`adv-lowerbound`): for any search problem `f`, distribution `μ`, and
`ε < 1`, if `f` is computable with error `≤ ε`, then `Adv_ε^μ(f) / 2 ≤ Q_ε^μ(f)`. -/
theorem adv_lowerbound [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ) {ε : ℝ} (hε1 : ε < 1)
    (hfeas : ∃ T : ℕ, ComputesWithError inp f μ ε T) :
    distAdv inp f μ ε / 2 ≤ (distQueryComplexity inp f μ ε : ℝ) := by
  have hmem : ComputesWithError inp f μ ε (distQueryComplexity inp f μ ε) :=
    Nat.sInf_mem (show {T : ℕ | ComputesWithError inp f μ ε T}.Nonempty from hfeas)
  obtain ⟨Ψ, hΨ, hConv⟩ := (computesWithError_iff_exists_validGram hμ hε1 _).mp hmem
  have hadv_le : distAdv inp f μ ε ≤ distGamma2 μ (allOnes Dom - Ψ) (disagreeMat inp) :=
    distAdv_le_of_mem hinj hμ hΨ
  obtain ⟨d, alg, halg⟩ := (canConvert_allOnes_iff inp Ψ (distQueryComplexity inp f μ ε)).mp hConv
  have hhyb := hybrid_gamma2_alg alg hμ
  rw [halg] at hhyb
  linarith

/-- Proposition 5.5 (`prop:adv-upperbound`): for `ε ∈ [0, 1)` and `η ∈ (0, 1)` with
`√ε + √η < 1`, if `validGramSet f μ ε` is nonempty, then
`Q_{(√ε + √η)^2}^μ(f) ≤ (4 / η) * Adv_ε^μ(f)` (witnessed by an explicit algorithm). -/
theorem adv_upperbound [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ)
    {ε η : ℝ} (_hε0 : 0 ≤ ε) (hε1 : ε < 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hsum : Real.sqrt ε + Real.sqrt η < 1)
    (hne : (validGramSet f μ ε).Nonempty) :
    let ε' : ℝ := (Real.sqrt ε + Real.sqrt η) ^ 2
    ∃ T : ℕ, ComputesWithError inp f μ ε' T ∧
      (T : ℝ) ≤ (4 / η) * distAdv inp f μ ε ∧
      (distQueryComplexity inp f μ ε' : ℝ) ≤ (4 / η) * distAdv inp f μ ε := by
  intro ε'
  obtain ⟨Ψ, hΨ, hΨ_eq⟩ := distAdv_attained hinj hμ hne
  rcases hΨ with ⟨hΨ_gram, W, hW, hF_WΨ⟩
  let α : ℝ := Real.sqrt (1 - η)
  have hα0 : 0 < α := Real.sqrt_pos.mpr (by linarith)
  have hα1 : α < 1 := by
    have : Real.sqrt (1 - η) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    simpa using this
  have hJ_gram : IsGramMatrix (allOnes Dom) :=
    ⟨allOnes_posSemidef, fun x => by simp [allOnes_apply]⟩
  obtain ⟨Ψt, hΨt_gram, hF_ΨtΨ, T, hCan, hT_le, _⟩ :=
    distalg_from_avggamma2 hinj hμ hJ_gram hΨ_gram hα0 hα1
  -- Bound 2 / (1 - √(1 - η)) ≤ 4 / η
  have h1mα : η / 2 ≤ 1 - α := by
    have hsq : (1 - η / 2) ^ 2 ≥ 1 - η := by nlinarith
    have hle : α ≤ 1 - η / 2 := by
      have : α ≤ Real.sqrt ((1 - η / 2) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    linarith
  have hT_bound : (T : ℝ) ≤ (4 / η) * distAdv inp f μ ε := by
    rw [hΨ_eq] at hT_le
    have hcoeff : 2 / (1 - α) ≤ 4 / η := by
      rw [div_le_div_iff₀ (by linarith) hη0]
      linarith
    have hadv_nn : 0 ≤ distAdv inp f μ ε := distAdv_nonneg hinj hμ hne
    exact hT_le.trans (mul_le_mul_of_nonneg_right hcoeff hadv_nn)
  -- Purified distance triangle inequality: √(1 - F(Ψt, W)^2) ≤ √η + √ε
  have hμpsd : (distProj μ).PosSemidef := distProj_posSemidef μ
  have hdm_tr : ∀ G : Matrix Dom Dom ℂ, IsGramMatrix G → IsDensityMatrix (G ⊙ distProj μ) :=
    fun G hG => ⟨hG.1.hadamard hμpsd, by
      simp only [Matrix.trace, Matrix.diag, Matrix.hadamard_apply, hG.2, one_mul,
        distProj_apply, ← Complex.ofReal_mul, Real.mul_self_sqrt (hμ.1 _),
        ← Complex.ofReal_sum, hμ.2, Complex.ofReal_one]⟩
  have hdmΨt := hdm_tr Ψt hΨt_gram
  have hdmΨ := hdm_tr Ψ hΨ_gram
  have hdmW : IsDensityMatrix (W ⊙ distProj μ) :=
    ⟨(witnessSet_posSemidef hW).hadamard hμpsd, witnessSet_trace_distProj hW⟩
  have htri := purifiedDistance_triangle hdmW hdmΨ hdmΨt
  have hpd_WΨ : purifiedDistance (W ⊙ distProj μ) (Ψ ⊙ distProj μ) ≤ Real.sqrt ε := by
    simp only [purifiedDistance_def]
    have hF2 : 1 - ε ≤ rootFidelity (W ⊙ distProj μ) (Ψ ⊙ distProj μ) ^ 2 := by
      calc 1 - ε = (Real.sqrt (1 - ε)) ^ 2 := (Real.sq_sqrt (by linarith)).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hF_WΨ 2
    exact Real.sqrt_le_sqrt (by linarith)
  have hpd_ΨΨt : purifiedDistance (Ψ ⊙ distProj μ) (Ψt ⊙ distProj μ) ≤ Real.sqrt η := by
    simp only [purifiedDistance_def]
    rw [rootFidelity_symm]
    have hF2 : 1 - η ≤ rootFidelity (Ψt ⊙ distProj μ) (Ψ ⊙ distProj μ) ^ 2 := by
      calc 1 - η = α ^ 2 := (Real.sq_sqrt (by linarith)).symm
        _ ≤ _ := pow_le_pow_left₀ (le_of_lt hα0) hF_ΨtΨ 2
    exact Real.sqrt_le_sqrt (by linarith)
  have hpd_WΨt : purifiedDistance (W ⊙ distProj μ) (Ψt ⊙ distProj μ) ≤
      Real.sqrt ε + Real.sqrt η := htri.trans (add_le_add hpd_WΨ hpd_ΨΨt)
  have hF_WΨt : Real.sqrt (1 - ε') ≤ rootFidelity (W ⊙ distProj μ) (Ψt ⊙ distProj μ) := by
    have hF_le1 : rootFidelity (W ⊙ distProj μ) (Ψt ⊙ distProj μ) ≤ 1 :=
      rootFidelity_le_one hdmW hdmΨt
    have hF_nn : 0 ≤ rootFidelity (W ⊙ distProj μ) (Ψt ⊙ distProj μ) :=
      rootFidelity_nonneg _ _
    have hsq : 1 - rootFidelity (W ⊙ distProj μ) (Ψt ⊙ distProj μ) ^ 2 ≤ ε' := by
      have h1 : 0 ≤ 1 - rootFidelity (W ⊙ distProj μ) (Ψt ⊙ distProj μ) ^ 2 := by nlinarith
      calc 1 - rootFidelity (W ⊙ distProj μ) (Ψt ⊙ distProj μ) ^ 2
          = purifiedDistance (W ⊙ distProj μ) (Ψt ⊙ distProj μ) ^ 2 := by
            simp only [purifiedDistance_def]; exact (Real.sq_sqrt h1).symm
        _ ≤ (Real.sqrt ε + Real.sqrt η) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hpd_WΨt 2
    have h1mε' : 1 - ε' ≤ rootFidelity (W ⊙ distProj μ) (Ψt ⊙ distProj μ) ^ 2 := by linarith
    calc Real.sqrt (1 - ε')
        ≤ Real.sqrt (rootFidelity (W ⊙ distProj μ) (Ψt ⊙ distProj μ) ^ 2) :=
          Real.sqrt_le_sqrt h1mε'
      _ = rootFidelity (W ⊙ distProj μ) (Ψt ⊙ distProj μ) := Real.sqrt_sq hF_nn
  have hε'_lt1 : ε' < 1 := by
    have hnn : 0 ≤ Real.sqrt ε + Real.sqrt η := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hComp : ComputesWithError inp f μ ε' T :=
    (computesWithError_iff_exists_validGram hμ hε'_lt1 T).mpr
      ⟨Ψt, ⟨hΨt_gram, W, hW, hF_WΨt⟩, hCan⟩
  have hQ_le : (distQueryComplexity inp f μ ε' : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast Nat.sInf_le (s := {T : ℕ | ComputesWithError inp f μ ε' T}) hComp
  exact ⟨T, hComp, hT_bound, hQ_le.trans hT_bound⟩

/-- Corollary after `prop:adv-upperbound`, part 1 (prescribed error `ε ∈ (0, 1)`):
`Adv_ε^μ(f) / 2 ≤ Q_ε^μ(f) ≤ (72 / ε) * Adv_{ε/2}^μ(f)`. -/
theorem adv_query_bounds [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hne : (validGramSet f μ (ε / 2)).Nonempty) :
    (∃ T : ℕ, ComputesWithError inp f μ ε T) ∧
    distAdv inp f μ ε / 2 ≤ (distQueryComplexity inp f μ ε : ℝ) ∧
    (distQueryComplexity inp f μ ε : ℝ) ≤ (72 / ε) * distAdv inp f μ (ε / 2) := by
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsum : Real.sqrt (ε / 2) + Real.sqrt (ε / 18) < 1 := by
    have h9 : ε / 2 = 9 * (ε / 18) := by ring
    rw [h9, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), hsqrt9]
    have hsq : (4 * Real.sqrt (ε / 18)) ^ 2 < 1 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      linarith
    nlinarith [Real.sqrt_nonneg (ε / 18)]
  obtain ⟨T, hComp', hT_le, _⟩ := adv_upperbound hinj hμ
    (by linarith : (0 : ℝ) ≤ ε / 2) (by linarith : ε / 2 < 1)
    (by linarith : (0 : ℝ) < ε / 18) (by linarith : ε / 18 < 1) hsum hne
  have hε'_le : (Real.sqrt (ε / 2) + Real.sqrt (ε / 18)) ^ 2 ≤ ε := by
    have h9 : ε / 2 = 9 * (ε / 18) := by ring
    rw [h9, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), hsqrt9]
    have : (3 * Real.sqrt (ε / 18) + Real.sqrt (ε / 18)) ^ 2 = 16 * (Real.sqrt (ε / 18)) ^ 2 := by
      ring
    rw [this, Real.sq_sqrt (by linarith)]
    linarith
  have hComp : ComputesWithError inp f μ ε T := computesWithError_mono hε'_le hComp'
  have hQ_le : (distQueryComplexity inp f μ ε : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast Nat.sInf_le (s := {T : ℕ | ComputesWithError inp f μ ε T}) hComp
  have h72 : 4 / (ε / 18) = 72 / ε := by field_simp; ring
  rw [h72] at hT_le
  exact ⟨⟨T, hComp⟩, adv_lowerbound hinj hμ hε1 ⟨T, hComp⟩, hQ_le.trans hT_le⟩

/-- Corollary after `prop:adv-upperbound`, part 2 (bias parameter `δ ∈ (0, 1/4]`):
`Adv_{1/2 - δ}^μ(f) / 2 ≤ Q_{1/2 - δ}^μ(f) ≤ (16 / δ^2) * Adv_{1/2 - 2 δ}^μ(f)`. -/
theorem adv_query_bounds_bias [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {inp : Dom → ι → Bool} (hinj : Function.Injective inp)
    {f : Dom → Set Ω} {μ : Dom → ℝ} (hμ : IsProbDist μ) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hne : (validGramSet f μ (1 / 2 - 2 * δ)).Nonempty) :
    (∃ T : ℕ, ComputesWithError inp f μ (1 / 2 - δ) T) ∧
    distAdv inp f μ (1 / 2 - δ) / 2 ≤ (distQueryComplexity inp f μ (1 / 2 - δ) : ℝ) ∧
    (distQueryComplexity inp f μ (1 / 2 - δ) : ℝ) ≤
      (16 / δ ^ 2) * distAdv inp f μ (1 / 2 - 2 * δ) := by
  have hη0 : 0 < δ ^ 2 / 4 := by positivity
  have hη1 : δ ^ 2 / 4 < 1 := by nlinarith
  have hsqrt_η : Real.sqrt (δ ^ 2 / 4) = δ / 2 := by
    have : δ ^ 2 / 4 = (δ / 2) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by linarith)]
  have hsqrt_le : Real.sqrt (1 / 2 - 2 * δ) ≤ 3 / 4 := by
    calc Real.sqrt (1 / 2 - 2 * δ) ≤ Real.sqrt ((3 / 4 : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 3 / 4 := Real.sqrt_sq (by norm_num)
  have hsum : Real.sqrt (1 / 2 - 2 * δ) + Real.sqrt (δ ^ 2 / 4) < 1 := by
    rw [hsqrt_η]; linarith
  obtain ⟨T, hComp', hT_le, _⟩ := adv_upperbound hinj hμ
    (by linarith : (0 : ℝ) ≤ 1 / 2 - 2 * δ) (by linarith : 1 / 2 - 2 * δ < 1)
    hη0 hη1 hsum hne
  have hε'_le : (Real.sqrt (1 / 2 - 2 * δ) + Real.sqrt (δ ^ 2 / 4)) ^ 2 ≤ 1 / 2 - δ := by
    rw [hsqrt_η]
    have hsq : (Real.sqrt (1 / 2 - 2 * δ) + δ / 2) ^ 2 =
        (Real.sqrt (1 / 2 - 2 * δ)) ^ 2 + δ * Real.sqrt (1 / 2 - 2 * δ) + δ ^ 2 / 4 := by ring
    rw [hsq, Real.sq_sqrt (by linarith)]
    nlinarith
  have hComp : ComputesWithError inp f μ (1 / 2 - δ) T := computesWithError_mono hε'_le hComp'
  have hQ_le : (distQueryComplexity inp f μ (1 / 2 - δ) : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast Nat.sInf_le (s := {T : ℕ | ComputesWithError inp f μ (1 / 2 - δ) T}) hComp
  have h16 : 4 / (δ ^ 2 / 4) = 16 / δ ^ 2 := by field_simp; ring
  rw [h16] at hT_le
  exact ⟨⟨T, hComp⟩, adv_lowerbound hinj hμ (by linarith) ⟨T, hComp⟩, hQ_le.trans hT_le⟩

end QueryBounds

end

end Papers.arxiv_2610_06835
