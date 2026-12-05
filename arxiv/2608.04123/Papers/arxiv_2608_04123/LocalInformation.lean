module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yiqi Tian and Bo Zeng, "A Primal Perspective on Distributionally Robust Optimization: An
Investigation on Modeling and Solution Strategies", arXiv:2608.04123 (2026-08-04),
https://arxiv.org/abs/2608.04123. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Conic.SimplexLinearProgramming
public import PaperLib.Optimization.MomentDuality.RichterRogosinski
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2608_04123.MomentRegularity

/-!
# Local Information Ambiguity Sets, Dual Perspective, and BiCS Oracles

Lean 4 formalization of Section 5.2 (`\label{sec:local_info}`) of Yiqi Tian and Bo Zeng,
*A Primal Perspective on Distributionally Robust Optimization: An Investigation on Modeling and
Solution Strategies*, `arXiv:2608.04123`.

## Main declarations

In namespace `Papers.«arxiv-2608.04123»`:
- **Local information ambiguity set (`\eqref{Local-constraint}`)**:
  `localMomentFn`, `localInfoAmbiguitySet`, `localInfoAmbiguitySet_eq_setIntegral`,
  `localInfoAmbiguitySet_momentAmbiguitySet_eq`, `localInfoAmbiguitySet_eq_genMomentAmbiguitySet`,
  `localInfo_lowerProb_iff`, `localInfoAmbiguitySet_subset`,
  `droFeasible_subset_localDroFeasible`, `localDroOptVal_le_droOptVal`.
- **Example 3 (`\label{ex.local}`)**:
  `localNormalBox`, `measurableSet_localNormalBox`, `localNormalGlobalFn`, `localNormalGlobalRhs`,
  `localNormalRegions`, `localNormalAmbiguitySet`,
  `localNormalAmbiguitySet_eq_localInfoAmbiguitySet`, `localNormalAmbiguitySet_nonempty_witness`,
  `example3_localNormal_optVal_le`.
- **Dual perspective (Section 5.2.1, `\eqref{local_alpha_max_expression}`)**:
  `IsLocalMomentSlaterPoint`, `isLocalMomentSlaterPoint_iff_isMomentSlaterPoint`,
  `local_dro_first_dual_iff`, `isLeast_localDualAlpha`, `local_dro_first_dual_sSup_iff`.
- **BiCS master problem, Corollary 16, and PMP/PSP-Local-DRO (Section 5.2.2)**:
  `restrictedLocalAmbiguitySet`, `mpLocalDroFeasible`, `localDroFeasible_subset_mpLocalDroFeasible`,
  `mpLocalDroFeasible_row_vacuous_of_empty`, `mpLocalDroOptVal_le_localDroOptVal`,
  `spO1LocalFeasible`, `spO1LocalObj`, `cor_spO1_local_dro`, `cor_spO1_local_dro_attained`,
  `pmpLocalFeasible`, `pmpLocalObj`, `pmpLocalOptVal`, `pmpLocalDualFeasible`, `pmpLocalDualObj`,
  `pmpLocalDualOptVal`, `pmpLocal_weak_duality`, `pmpLocal_strong_duality`, `pspLocalFeasible`,
  `pspLocalReducedCost`, `pspLocalOptVal`, `pmp_psp_localDro_bounds`.

## Source correspondence

- `\eqref{Local-constraint}` (lines 1970–1994, 2176): `localMomentFn`, `localInfoAmbiguitySet`,
  `localInfoAmbiguitySet_eq_setIntegral`, `localInfoAmbiguitySet_eq_genMomentAmbiguitySet`,
  `localInfo_lowerProb_iff`, `localInfoAmbiguitySet_subset`,
  `droFeasible_subset_localDroFeasible`, `localDroOptVal_le_droOptVal`.
- `\label{ex.local}` (lines 1995–2036): `localNormalBox`, `localNormalAmbiguitySet`,
  `localNormalAmbiguitySet_eq_localInfoAmbiguitySet`, `localNormalAmbiguitySet_nonempty_witness`,
  `example3_localNormal_optVal_le`.
- `\eqref{local_alpha_max_expression}` (lines 2040–2075): `IsLocalMomentSlaterPoint`,
  `local_dro_first_dual_iff`, `isLeast_localDualAlpha`, `local_dro_first_dual_sSup_iff`.
- `\eqref{Local-DRO-master problem}`, `\label{SP-bilinear-Local-DRO-cor}`,
  `\eqref{SP-bilinear-Local-DRO}`, `\eqref{Local-PricingMasterProblem}`,
  `\eqref{Local-PricingSubProblem}` (lines 2076–2175): `mpLocalDroFeasible`,
  `localDroFeasible_subset_mpLocalDroFeasible`, `spO1LocalFeasible`, `spO1LocalObj`,
  `cor_spO1_local_dro`, `cor_spO1_local_dro_attained`, `pmpLocal_strong_duality`,
  `pmp_psp_localDro_bounds`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2608_04123

/-! ### 1. Local Information Ambiguity Sets and Monotonicity -/

section LocalInfoAmbiguity

/-- Indicator-weighted local moment function `q_l(a) = 1_{a ∈ A_l} · ψ_l(a)`
(`\eqref{Local-constraint}`). -/
noncomputable def localMomentFn {Ξ Λ : Type*} (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ)
    (l : Λ) (a : Ξ) : ℝ := (A l).indicator (ψ l) a

/-- Definitional equality for `Papers.«arxiv-2608.04123».localMomentFn`. -/
lemma localMomentFn_def {Ξ Λ : Type*} (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (l : Λ) :
    localMomentFn A ψ l = (A l).indicator (ψ l) := rfl

/-- Pointwise evaluation formula for `Papers.«arxiv-2608.04123».localMomentFn`. -/
@[simp, grind =] lemma localMomentFn_apply {Ξ Λ : Type*} (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ)
    (l : Λ) (a : Ξ) : localMomentFn A ψ l a = (A l).indicator (ψ l) a := rfl

private lemma indicator_one_mul_eq_localMomentFn {Ξ Λ : Type*} (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ)
    (l : Λ) (a : Ξ) : (A l).indicator (1 : Ξ → ℝ) a * ψ l a = localMomentFn A ψ l a := by
  by_cases ha : a ∈ A l <;> simp [localMomentFn, ha]

/-- Local information ambiguity set `𝒫^{local}` (`\eqref{Local-constraint}`): measures `μ ∈ P`
such that each `localMomentFn A ψ l` is `μ`-integrable with expectation at most `φ l`. -/
def localInfoAmbiguitySet {Ξ Λ : Type*} [MeasurableSpace Ξ] (P : Set (Measure Ξ))
    (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (φ : Λ → ℝ) : Set (Measure Ξ) :=
  {μ ∈ P | ∀ l, Integrable (localMomentFn A ψ l) μ ∧ ∫ a, localMomentFn A ψ l a ∂μ ≤ φ l}

/-- Definitional set equality for `Papers.«arxiv-2608.04123».localInfoAmbiguitySet`. -/
lemma localInfoAmbiguitySet_def {Ξ Λ : Type*} [MeasurableSpace Ξ] (P : Set (Measure Ξ))
    (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (φ : Λ → ℝ) :
    localInfoAmbiguitySet P A ψ φ =
      {μ ∈ P | ∀ l, Integrable (localMomentFn A ψ l) μ ∧
        ∫ a, localMomentFn A ψ l a ∂μ ≤ φ l} := rfl

/-- Membership characterization for `Papers.«arxiv-2608.04123».localInfoAmbiguitySet`. -/
@[simp, grind =] lemma mem_localInfoAmbiguitySet_iff {Ξ Λ : Type*} [MeasurableSpace Ξ]
    {P : Set (Measure Ξ)} {A : Λ → Set Ξ} {ψ : Λ → Ξ → ℝ} {φ : Λ → ℝ} {μ : Measure Ξ} :
    μ ∈ localInfoAmbiguitySet P A ψ φ ↔
      μ ∈ P ∧ ∀ l, Integrable (localMomentFn A ψ l) μ ∧ ∫ a, localMomentFn A ψ l a ∂μ ≤ φ l := .rfl

/-- Set-integral identity for `\eqref{Local-constraint}`: for measurable regions `A l`, integrating
`localMomentFn A ψ l` over the sample space equals integrating `ψ l` over `A l`. -/
theorem localInfoAmbiguitySet_eq_setIntegral {Ξ Λ : Type*} [MeasurableSpace Ξ]
    (P : Set (Measure Ξ)) {A : Λ → Set Ξ} (hA : ∀ l, MeasurableSet (A l))
    (ψ : Λ → Ξ → ℝ) (φ : Λ → ℝ) :
    localInfoAmbiguitySet P A ψ φ =
      {μ ∈ P | ∀ l, IntegrableOn (ψ l) (A l) μ ∧ ∫ a in A l, ψ l a ∂μ ≤ φ l} := by
  ext μ; simp only [mem_localInfoAmbiguitySet_iff, Set.mem_ofPred_eq]
  refine and_congr_right' (forall_congr' fun l ↦ ?_)
  rw [localMomentFn_def, integrable_indicator_iff (hA l), integral_indicator (hA l)]

/-- Adding local constraints to `Optimization.momentAmbiguitySet 𝒜 g γ` produces the augmented
moment ambiguity set over `ι ⊕ Λ`. -/
theorem localInfoAmbiguitySet_momentAmbiguitySet_eq {Ξ ι Λ : Type*} [MeasurableSpace Ξ]
    (𝒜 : Set Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ) (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (φ : Λ → ℝ) :
    localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ =
      Optimization.momentAmbiguitySet 𝒜 (Sum.elim g (localMomentFn A ψ)) (Sum.elim γ φ) := by
  ext μ; simp only [mem_localInfoAmbiguitySet_iff, Optimization.mem_momentAmbiguitySet_iff]
  refine ⟨fun ⟨⟨hp, hs, hg, hle⟩, hloc⟩ ↦ ⟨hp, hs, ?_, ?_⟩,
    fun ⟨hp, hs, hi, hl⟩ ↦ ⟨⟨hp, hs, fun t ↦ hi (Sum.inl t), fun t ↦ hl (Sum.inl t)⟩,
      fun l ↦ ⟨hi (Sum.inr l), hl (Sum.inr l)⟩⟩⟩
  · rintro (t | l); exacts [hg t, (hloc l).1]
  · rintro (t | l); exacts [hle t, (hloc l).2]

/-- Adding local constraints to `genMomentAmbiguitySet 𝒜 g γ` yields the augmented generalized
moment ambiguity set over `ι ⊕ Λ` (`\eqref{Local-constraint}`). -/
theorem localInfoAmbiguitySet_eq_genMomentAmbiguitySet {Ξ ι Λ : Type*} [MeasurableSpace Ξ]
    (𝒜 : Set Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ) (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (φ : Λ → ℝ) :
    localInfoAmbiguitySet (genMomentAmbiguitySet 𝒜 g γ) A ψ φ =
      genMomentAmbiguitySet 𝒜 (Sum.elim g (localMomentFn A ψ)) (Sum.elim γ φ) := by
  rw [genMomentAmbiguitySet_eq_momentAmbiguitySet, genMomentAmbiguitySet_eq_momentAmbiguitySet]
  exact localInfoAmbiguitySet_momentAmbiguitySet_eq 𝒜 g γ A ψ φ

/-- Lower probability bound (`main.tex`, line 1987): for a probability measure `μ` and measurable
`A l`, taking `ψ l ≡ -1` and `φ l = -α l` is equivalent to `α l ≤ μ.real (A l)`. -/
theorem localInfo_lowerProb_iff {Ξ Λ : Type*} [MeasurableSpace Ξ] {μ : Measure Ξ}
    [IsProbabilityMeasure μ] {A : Λ → Set Ξ} {l : Λ} (hA : MeasurableSet (A l)) (α : Λ → ℝ) :
    (Integrable (localMomentFn A (fun _ _ ↦ -1) l) μ ∧
      ∫ a, localMomentFn A (fun _ _ ↦ -1) l a ∂μ ≤ -α l) ↔ α l ≤ μ.real (A l) := by
  have hint : Integrable (localMomentFn A (fun _ _ ↦ -1) l) μ := by
    rw [localMomentFn_def, integrable_indicator_iff hA]
    exact integrableOn_const (hs := measure_ne_top μ (A l))
  have hval : ∫ a, localMomentFn A (fun _ _ ↦ -1) l a ∂μ = -μ.real (A l) := by
    rw [localMomentFn_def, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_neg_one]
  rw [and_iff_right hint, hval, neg_le_neg_iff]

/-- Imposing local information constraints restricts the baseline ambiguity set. -/
theorem localInfoAmbiguitySet_subset {Ξ Λ : Type*} [MeasurableSpace Ξ] (P : Set (Measure Ξ))
    (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (φ : Λ → ℝ) : localInfoAmbiguitySet P A ψ φ ⊆ P :=
  fun _ hμ ↦ hμ.1

/-- Restricting the ambiguity set via local constraints weakly expands the DRO feasible region
(`main.tex`, line 2176). -/
theorem droFeasible_subset_localDroFeasible {X Ξ 𝔪 : Type*} {Λ : 𝔪 → Type*} [MeasurableSpace Ξ]
    (𝒳 : Set X) (P : 𝔪 → Set (Measure Ξ)) (A : ∀ m, Λ m → Set Ξ) (ψ : ∀ m, Λ m → Ξ → ℝ)
    (φ : ∀ m, Λ m → ℝ) (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ) :
    droFeasible 𝒳 P f b ⊆
      droFeasible 𝒳 (fun m ↦ localInfoAmbiguitySet (P m) (A m) (ψ m) (φ m)) f b :=
  fun _ ⟨hx, hrows⟩ ↦ ⟨hx, fun m μ hμ ↦ hrows m μ (localInfoAmbiguitySet_subset _ _ _ _ hμ)⟩

/-- Restricting the ambiguity set via local constraints weakly lowers the DRO optimal value
(`main.tex`, line 2176). -/
theorem localDroOptVal_le_droOptVal {E Ξ 𝔪 : Type*} {Λ : 𝔪 → Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ξ] (𝒳 : Set E) (P : 𝔪 → Set (Measure Ξ))
    (A : ∀ m, Λ m → Set Ξ) (ψ : ∀ m, Λ m → Ξ → ℝ) (φ : ∀ m, Λ m → ℝ)
    (f : 𝔪 → Ξ → E → ℝ) (b : 𝔪 → ℝ) (c : E) :
    droOptVal 𝒳 (fun m ↦ localInfoAmbiguitySet (P m) (A m) (ψ m) (φ m)) f b c ≤
      droOptVal 𝒳 P f b c :=
  sInf_le_sInf (Set.image_mono (droFeasible_subset_localDroFeasible 𝒳 P A ψ φ f b))

private lemma integral_le_localDual_of_pointwise {Ξ ι Λ : Type*} [MeasurableSpace Ξ]
    [Fintype ι] [Fintype Λ] {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} {A : Λ → Set Ξ}
    {ψ : Λ → Ξ → ℝ} {φ : Λ → ℝ} {h : Ξ → ℝ} {μ : Measure Ξ} {c : ℝ} {β : ι → ℝ} {τ : Λ → ℝ}
    (hμ : μ ∈ localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ)
    (hh : Integrable h μ) (hβ : ∀ t, 0 ≤ β t) (hτ : ∀ l, 0 ≤ τ l)
    (hpt : ∀ a ∈ 𝒜, h a ≤ c + (∑ t, β t * g t a) + ∑ l, τ l * localMomentFn A ψ l a) :
    ∫ a, h a ∂μ ≤ c + (∑ t, β t * γ t) + ∑ l, τ l * φ l := by
  obtain ⟨⟨hprob, hsupp, hg_int, hg_le⟩, hloc⟩ := mem_localInfoAmbiguitySet_iff.mp hμ
  have hint_g : Integrable (fun a ↦ ∑ t, β t * g t a) μ :=
    integrable_finsetSum _ fun t _ ↦ (hg_int t).const_mul (β t)
  have hint_q : Integrable (fun a ↦ ∑ l, τ l * localMomentFn A ψ l a) μ :=
    integrable_finsetSum _ fun l _ ↦ (hloc l).1.const_mul (τ l)
  have hint_cg : Integrable (fun a ↦ c + ∑ t, β t * g t a) μ := (integrable_const c).add hint_g
  have hae : ∀ᵐ a ∂μ, h a ≤ (c + ∑ t, β t * g t a) + ∑ l, τ l * localMomentFn A ψ l a :=
    (ae_iff.mpr hsupp).mono hpt
  calc ∫ a, h a ∂μ
      ≤ ∫ a, ((c + ∑ t, β t * g t a) + ∑ l, τ l * localMomentFn A ψ l a) ∂μ :=
        integral_mono_ae hh (hint_cg.add hint_q) hae
    _ = c + (∑ t, β t * ∫ a, g t a ∂μ) + ∑ l, τ l * ∫ a, localMomentFn A ψ l a ∂μ := by
        rw [integral_add hint_cg hint_q, integral_add (integrable_const c) hint_g, integral_const,
          smul_eq_mul, probReal_univ, one_mul,
          integral_finsetSum _ fun t _ ↦ (hg_int t).const_mul (β t),
          integral_finsetSum _ fun l _ ↦ (hloc l).1.const_mul (τ l)]
        simp_rw [integral_const_mul]
    _ ≤ c + (∑ t, β t * γ t) + ∑ l, τ l * φ l := by
        have h1 : ∑ t, β t * ∫ a, g t a ∂μ ≤ ∑ t, β t * γ t :=
          Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hg_le t) (hβ t)
        have h2 : ∑ l, τ l * ∫ a, localMomentFn A ψ l a ∂μ ≤ ∑ l, τ l * φ l :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hloc l).2 (hτ l)
        linarith

end LocalInfoAmbiguity

/-! ### 2. Example 3: Local Information Resembling a Normal Distribution -/

section ExampleLocalNormal

/-- Coordinatewise concentration box `B_k = {a ∈ 𝒜 | ∀ j, |a j - μ₀ j| ≤ k * σ j}` in Example 3
(`\label{ex.local}`, lines 2028–2034). -/
def localNormalBox (𝒜 : Set (Fin 2 → ℝ)) (μ₀ σ : Fin 2 → ℝ) (k : ℝ) : Set (Fin 2 → ℝ) :=
  {a ∈ 𝒜 | ∀ j : Fin 2, |a j - μ₀ j| ≤ k * σ j}

/-- Definitional set equality for `Papers.«arxiv-2608.04123».localNormalBox`. -/
lemma localNormalBox_def (𝒜 : Set (Fin 2 → ℝ)) (μ₀ σ : Fin 2 → ℝ) (k : ℝ) :
    localNormalBox 𝒜 μ₀ σ k = {a ∈ 𝒜 | ∀ j : Fin 2, |a j - μ₀ j| ≤ k * σ j} := rfl

/-- Membership characterization for `Papers.«arxiv-2608.04123».localNormalBox`. -/
@[simp, grind =] lemma mem_localNormalBox_iff {𝒜 : Set (Fin 2 → ℝ)} {μ₀ σ : Fin 2 → ℝ} {k : ℝ}
    {a : Fin 2 → ℝ} :
    a ∈ localNormalBox 𝒜 μ₀ σ k ↔ a ∈ 𝒜 ∧ ∀ j : Fin 2, |a j - μ₀ j| ≤ k * σ j := .rfl

/-- Every coordinatewise box `localNormalBox 𝒜 μ₀ σ k` is measurable whenever `𝒜` is measurable. -/
theorem measurableSet_localNormalBox {𝒜 : Set (Fin 2 → ℝ)} (h𝒜 : MeasurableSet 𝒜)
    (μ₀ σ : Fin 2 → ℝ) (k : ℝ) : MeasurableSet (localNormalBox 𝒜 μ₀ σ k) := by
  have heq : localNormalBox 𝒜 μ₀ σ k =
      𝒜 ∩ ⋂ j : Fin 2, {a : Fin 2 → ℝ | |a j - μ₀ j| ≤ k * σ j} := by
    ext a; simp only [localNormalBox, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact h𝒜.inter (MeasurableSet.iInter fun j ↦
    measurableSet_le (continuous_abs.measurable.comp
      ((measurable_pi_apply j).sub measurable_const)) measurable_const)

/-- The seven global moment test functions (two-sided mean bounds, variance upper bounds, and
covariance upper bound) for Example 3 (`\label{ex.local}`). -/
def localNormalGlobalFn (μ₀ : Fin 2 → ℝ) : Fin 7 → (Fin 2 → ℝ) → ℝ :=
  ![fun a ↦ a 0, fun a ↦ a 1, fun a ↦ -a 0, fun a ↦ -a 1,
    fun a ↦ (a 0 - μ₀ 0) ^ 2, fun a ↦ (a 1 - μ₀ 1) ^ 2, fun a ↦ (a 0 - μ₀ 0) * (a 1 - μ₀ 1)]

/-- Definitional formula for `Papers.«arxiv-2608.04123».localNormalGlobalFn`. -/
lemma localNormalGlobalFn_def (μ₀ : Fin 2 → ℝ) :
    localNormalGlobalFn μ₀ =
      ![fun a ↦ a 0, fun a ↦ a 1, fun a ↦ -a 0, fun a ↦ -a 1,
        fun a ↦ (a 0 - μ₀ 0) ^ 2, fun a ↦ (a 1 - μ₀ 1) ^ 2,
        fun a ↦ (a 0 - μ₀ 0) * (a 1 - μ₀ 1)] := rfl

/-- The seven global moment upper bounds corresponding to `localNormalGlobalFn` in Example 3. -/
def localNormalGlobalRhs (μLo μHi σ : Fin 2 → ℝ) (ρ₁₂ : ℝ) : Fin 7 → ℝ :=
  ![μHi 0, μHi 1, -μLo 0, -μLo 1, σ 0 ^ 2, σ 1 ^ 2, ρ₁₂ * σ 0 * σ 1]

/-- Definitional formula for `Papers.«arxiv-2608.04123».localNormalGlobalRhs`. -/
lemma localNormalGlobalRhs_def (μLo μHi σ : Fin 2 → ℝ) (ρ₁₂ : ℝ) :
    localNormalGlobalRhs μLo μHi σ ρ₁₂ =
      ![μHi 0, μHi 1, -μLo 0, -μLo 1, σ 0 ^ 2, σ 1 ^ 2, ρ₁₂ * σ 0 * σ 1] := rfl

/-- The two local concentration regions `B₁` and `B₂ \ B₁` in Example 3 (`\label{ex.local}`). -/
def localNormalRegions (𝒜 : Set (Fin 2 → ℝ)) (μ₀ σ : Fin 2 → ℝ) : Fin 2 → Set (Fin 2 → ℝ) :=
  ![localNormalBox 𝒜 μ₀ σ 1, localNormalBox 𝒜 μ₀ σ 2 \ localNormalBox 𝒜 μ₀ σ 1]

/-- Definitional formula for `Papers.«arxiv-2608.04123».localNormalRegions`. -/
lemma localNormalRegions_def (𝒜 : Set (Fin 2 → ℝ)) (μ₀ σ : Fin 2 → ℝ) :
    localNormalRegions 𝒜 μ₀ σ =
      ![localNormalBox 𝒜 μ₀ σ 1, localNormalBox 𝒜 μ₀ σ 2 \ localNormalBox 𝒜 μ₀ σ 1] := rfl

/-- The ambiguity set `𝒫^{local-Normal}` of Example 3 (`\label{ex.local}`, lines 2007–2023):
mean intervals `[μLo j, μHi j]`, variance upper bounds `σ j ^ 2`, covariance upper bound
`ρ₁₂ * σ 0 * σ 1`, and regional probability lower bounds `ℙ(B₁) ≥ α₁`, `ℙ(B₂ \ B₁) ≥ α₂ - α₁`. -/
def localNormalAmbiguitySet (𝒜 : Set (Fin 2 → ℝ)) (μ₀ μLo μHi σ : Fin 2 → ℝ)
    (ρ₁₂ α₁ α₂ : ℝ) : Set (Measure (Fin 2 → ℝ)) :=
  {μ | IsProbabilityMeasure μ ∧ μ 𝒜ᶜ = 0 ∧
    (∀ j : Fin 2, Integrable (fun a : Fin 2 → ℝ ↦ a j) μ ∧
      μLo j ≤ ∫ a, a j ∂μ ∧ ∫ a, a j ∂μ ≤ μHi j) ∧
    (∀ j : Fin 2, Integrable (fun a : Fin 2 → ℝ ↦ (a j - μ₀ j) ^ 2) μ ∧
      ∫ a, (a j - μ₀ j) ^ 2 ∂μ ≤ σ j ^ 2) ∧
    Integrable (fun a : Fin 2 → ℝ ↦ (a 0 - μ₀ 0) * (a 1 - μ₀ 1)) μ ∧
    ∫ a, (a 0 - μ₀ 0) * (a 1 - μ₀ 1) ∂μ ≤ ρ₁₂ * σ 0 * σ 1 ∧
    α₁ ≤ μ.real (localNormalBox 𝒜 μ₀ σ 1) ∧
    α₂ - α₁ ≤ μ.real (localNormalBox 𝒜 μ₀ σ 2 \ localNormalBox 𝒜 μ₀ σ 1)}

/-- Definitional set equality for `Papers.«arxiv-2608.04123».localNormalAmbiguitySet`. -/
lemma localNormalAmbiguitySet_def (𝒜 : Set (Fin 2 → ℝ)) (μ₀ μLo μHi σ : Fin 2 → ℝ)
    (ρ₁₂ α₁ α₂ : ℝ) :
    localNormalAmbiguitySet 𝒜 μ₀ μLo μHi σ ρ₁₂ α₁ α₂ =
      {μ | IsProbabilityMeasure μ ∧ μ 𝒜ᶜ = 0 ∧
        (∀ j : Fin 2, Integrable (fun a : Fin 2 → ℝ ↦ a j) μ ∧
          μLo j ≤ ∫ a, a j ∂μ ∧ ∫ a, a j ∂μ ≤ μHi j) ∧
        (∀ j : Fin 2, Integrable (fun a : Fin 2 → ℝ ↦ (a j - μ₀ j) ^ 2) μ ∧
          ∫ a, (a j - μ₀ j) ^ 2 ∂μ ≤ σ j ^ 2) ∧
        Integrable (fun a : Fin 2 → ℝ ↦ (a 0 - μ₀ 0) * (a 1 - μ₀ 1)) μ ∧
        ∫ a, (a 0 - μ₀ 0) * (a 1 - μ₀ 1) ∂μ ≤ ρ₁₂ * σ 0 * σ 1 ∧
        α₁ ≤ μ.real (localNormalBox 𝒜 μ₀ σ 1) ∧
        α₂ - α₁ ≤ μ.real (localNormalBox 𝒜 μ₀ σ 2 \ localNormalBox 𝒜 μ₀ σ 1)} := rfl

/-- Membership characterization for `Papers.«arxiv-2608.04123».localNormalAmbiguitySet`. -/
@[simp, grind =] lemma mem_localNormalAmbiguitySet_iff {𝒜 : Set (Fin 2 → ℝ)}
    {μ₀ μLo μHi σ : Fin 2 → ℝ} {ρ₁₂ α₁ α₂ : ℝ} {μ : Measure (Fin 2 → ℝ)} :
    μ ∈ localNormalAmbiguitySet 𝒜 μ₀ μLo μHi σ ρ₁₂ α₁ α₂ ↔
      IsProbabilityMeasure μ ∧ μ 𝒜ᶜ = 0 ∧
        (∀ j : Fin 2, Integrable (fun a : Fin 2 → ℝ ↦ a j) μ ∧
          μLo j ≤ ∫ a, a j ∂μ ∧ ∫ a, a j ∂μ ≤ μHi j) ∧
        (∀ j : Fin 2, Integrable (fun a : Fin 2 → ℝ ↦ (a j - μ₀ j) ^ 2) μ ∧
          ∫ a, (a j - μ₀ j) ^ 2 ∂μ ≤ σ j ^ 2) ∧
        Integrable (fun a : Fin 2 → ℝ ↦ (a 0 - μ₀ 0) * (a 1 - μ₀ 1)) μ ∧
        ∫ a, (a 0 - μ₀ 0) * (a 1 - μ₀ 1) ∂μ ≤ ρ₁₂ * σ 0 * σ 1 ∧
        α₁ ≤ μ.real (localNormalBox 𝒜 μ₀ σ 1) ∧
        α₂ - α₁ ≤ μ.real (localNormalBox 𝒜 μ₀ σ 2 \ localNormalBox 𝒜 μ₀ σ 1) := .rfl

/-- **Example 3 (`\label{ex.local}`)**: `localNormalAmbiguitySet` is an exact instance of
`localInfoAmbiguitySet` over the seven-constraint global moment ambiguity set on `𝒜`. -/
theorem localNormalAmbiguitySet_eq_localInfoAmbiguitySet {𝒜 : Set (Fin 2 → ℝ)}
    (h𝒜 : MeasurableSet 𝒜) (μ₀ μLo μHi σ : Fin 2 → ℝ) (ρ₁₂ α₁ α₂ : ℝ) :
    localNormalAmbiguitySet 𝒜 μ₀ μLo μHi σ ρ₁₂ α₁ α₂ =
      localInfoAmbiguitySet
        (genMomentAmbiguitySet 𝒜 (localNormalGlobalFn μ₀) (localNormalGlobalRhs μLo μHi σ ρ₁₂))
        (localNormalRegions 𝒜 μ₀ σ) (fun _ _ ↦ -1) ![-α₁, -(α₂ - α₁)] := by
  rw [genMomentAmbiguitySet_eq_momentAmbiguitySet]
  have hmeasR : ∀ l : Fin 2, MeasurableSet (localNormalRegions 𝒜 μ₀ σ l) := fun l ↦ by
    fin_cases l
    · exact measurableSet_localNormalBox h𝒜 μ₀ σ 1
    · exact (measurableSet_localNormalBox h𝒜 μ₀ σ 2).diff
        (measurableSet_localNormalBox h𝒜 μ₀ σ 1)
  ext μ
  rw [mem_localNormalAmbiguitySet_iff, mem_localInfoAmbiguitySet_iff,
    Optimization.mem_momentAmbiguitySet_iff]
  constructor
  · rintro ⟨hprob, hsupp, hmean, hvar, hcov_int, hcov_le, hB1, hB2⟩
    refine ⟨⟨hprob, hsupp, fun t ↦ ?_, fun t ↦ ?_⟩, fun l ↦ ?_⟩
    · fin_cases t
      · exact (hmean 0).1
      · exact (hmean 1).1
      · exact (hmean 0).1.neg
      · exact (hmean 1).1.neg
      · exact (hvar 0).1
      · exact (hvar 1).1
      · exact hcov_int
    · fin_cases t
      · exact (hmean 0).2.2
      · exact (hmean 1).2.2
      · change ∫ a, -(a 0) ∂μ ≤ -μLo 0; rw [integral_neg]; linarith [(hmean 0).2.1]
      · change ∫ a, -(a 1) ∂μ ≤ -μLo 1; rw [integral_neg]; linarith [(hmean 1).2.1]
      · exact (hvar 0).2
      · exact (hvar 1).2
      · exact hcov_le
    · fin_cases l
      · exact (localInfo_lowerProb_iff (hmeasR 0) ![α₁, α₂ - α₁]).mpr hB1
      · exact (localInfo_lowerProb_iff (hmeasR 1) ![α₁, α₂ - α₁]).mpr hB2
  · rintro ⟨⟨hprob, hsupp, hg_int, hg_le⟩, hloc⟩
    have hlo0 : μLo 0 ≤ ∫ a, a 0 ∂μ := by
      have h := hg_le 2; change ∫ a, -(a 0) ∂μ ≤ -μLo 0 at h; rw [integral_neg] at h; linarith
    have hlo1 : μLo 1 ≤ ∫ a, a 1 ∂μ := by
      have h := hg_le 3; change ∫ a, -(a 1) ∂μ ≤ -μLo 1 at h; rw [integral_neg] at h; linarith
    refine ⟨hprob, hsupp, fun j ↦ ?_, fun j ↦ ?_, hg_int 6, hg_le 6,
      (localInfo_lowerProb_iff (hmeasR 0) ![α₁, α₂ - α₁]).mp (hloc 0),
      (localInfo_lowerProb_iff (hmeasR 1) ![α₁, α₂ - α₁]).mp (hloc 1)⟩
    · fin_cases j; exacts [⟨hg_int 0, hlo0, hg_le 0⟩, ⟨hg_int 1, hlo1, hg_le 1⟩]
    · fin_cases j; exacts [⟨hg_int 4, hg_le 4⟩, ⟨hg_int 5, hg_le 5⟩]

private lemma finiteProbMeasure_real_apply {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    [MeasurableSingletonClass X] {a : ι → X} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (S : Set X) :
    (MeasureTheory.finiteProbMeasure a w).real S = ∑ i, w i * S.indicator (1 : X → ℝ) (a i) := by
  rw [Measure.real, MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
  have hterm : ∀ i, ENNReal.ofReal (w i) * S.indicator (1 : X → ℝ≥0∞) (a i) =
      ENNReal.ofReal (w i * S.indicator (1 : X → ℝ) (a i)) := fun i ↦ by
    by_cases hi : a i ∈ S <;> simp [hi]
  have hnn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ w i * S.indicator (1 : X → ℝ) (a i) := fun i _ ↦
    mul_nonneg (hw i) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]

/-- **Example 3 outer DRO optimal-value comparison** (`\label{ex.local}`, line 2176): adding the
local box-probability constraints of Example 3 weakly lowers the outer minimization value of
`min_{x ∈ ℝ₊²} ⟨c, x⟩` subject to `𝔼_ℙ[a₁ x₁ + a₂ x₂] ≤ b`. -/
theorem example3_localNormal_optVal_le {𝒜 : Set (Fin 2 → ℝ)} (h𝒜 : MeasurableSet 𝒜)
    (μ₀ μLo μHi σ : Fin 2 → ℝ) (ρ₁₂ α₁ α₂ b : ℝ) (c : EuclideanSpace ℝ (Fin 2)) :
    let 𝒳 : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ j, 0 ≤ x.ofLp j}
    let f : Unit → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ a x ↦ a 0 * x.ofLp 0 + a 1 * x.ofLp 1
    droOptVal 𝒳 (fun _ : Unit ↦ localNormalAmbiguitySet 𝒜 μ₀ μLo μHi σ ρ₁₂ α₁ α₂) f
        (fun _ ↦ b) c ≤
      droOptVal 𝒳 (fun _ : Unit ↦ genMomentAmbiguitySet 𝒜 (localNormalGlobalFn μ₀)
        (localNormalGlobalRhs μLo μHi σ ρ₁₂)) f (fun _ ↦ b) c := by
  intro 𝒳 f
  have heq : (fun _ : Unit ↦ localNormalAmbiguitySet 𝒜 μ₀ μLo μHi σ ρ₁₂ α₁ α₂) =
      fun _ : Unit ↦ localInfoAmbiguitySet
        (genMomentAmbiguitySet 𝒜 (localNormalGlobalFn μ₀) (localNormalGlobalRhs μLo μHi σ ρ₁₂))
        (localNormalRegions 𝒜 μ₀ σ) (fun _ _ ↦ -1) ![-α₁, -(α₂ - α₁)] :=
    funext fun _ ↦ localNormalAmbiguitySet_eq_localInfoAmbiguitySet h𝒜 μ₀ μLo μHi σ ρ₁₂ α₁ α₂
  rw [heq]; exact localDroOptVal_le_droOptVal 𝒳 _ _ _ _ f (fun _ ↦ b) c

end ExampleLocalNormal

/-! ### 3. Section 5.2.1: Dual Perspective and Exact First Dualization -/

section LocalDualPerspective

/-- Strict feasibility (Slater condition) for a local-information moment ambiguity set (Section
5.2.1, line 2042): a single probability measure `μ₀` supported on `𝒜` strictly satisfying every
global inequality `∫ g_t dμ₀ < γ_t` and every local inequality `∫ q_l dμ₀ < φ_l`. -/
def IsLocalMomentSlaterPoint {Ξ ι Λ : Type*} [MeasurableSpace Ξ] (𝒜 : Set Ξ)
    (g : ι → Ξ → ℝ) (γ : ι → ℝ) (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (φ : Λ → ℝ)
    (μ₀ : Measure Ξ) : Prop :=
  IsProbabilityMeasure μ₀ ∧ μ₀ 𝒜ᶜ = 0 ∧
    (∀ t, Integrable (g t) μ₀ ∧ ∫ a, g t a ∂μ₀ < γ t) ∧
    (∀ l, Integrable (localMomentFn A ψ l) μ₀ ∧ ∫ a, localMomentFn A ψ l a ∂μ₀ < φ l)

/-- Definitional equality for `Papers.«arxiv-2608.04123».IsLocalMomentSlaterPoint`. -/
lemma isLocalMomentSlaterPoint_def {Ξ ι Λ : Type*} [MeasurableSpace Ξ] (𝒜 : Set Ξ)
    (g : ι → Ξ → ℝ) (γ : ι → ℝ) (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (φ : Λ → ℝ)
    (μ₀ : Measure Ξ) :
    IsLocalMomentSlaterPoint 𝒜 g γ A ψ φ μ₀ =
      (IsProbabilityMeasure μ₀ ∧ μ₀ 𝒜ᶜ = 0 ∧
        (∀ t, Integrable (g t) μ₀ ∧ ∫ a, g t a ∂μ₀ < γ t) ∧
        (∀ l, Integrable (localMomentFn A ψ l) μ₀ ∧ ∫ a, localMomentFn A ψ l a ∂μ₀ < φ l)) := rfl

/-- Characterization of `Papers.«arxiv-2608.04123».IsLocalMomentSlaterPoint`. -/
@[simp, grind =] lemma isLocalMomentSlaterPoint_iff {Ξ ι Λ : Type*} [MeasurableSpace Ξ]
    {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} {A : Λ → Set Ξ} {ψ : Λ → Ξ → ℝ} {φ : Λ → ℝ}
    {μ₀ : Measure Ξ} :
    IsLocalMomentSlaterPoint 𝒜 g γ A ψ φ μ₀ ↔
      IsProbabilityMeasure μ₀ ∧ μ₀ 𝒜ᶜ = 0 ∧
        (∀ t, Integrable (g t) μ₀ ∧ ∫ a, g t a ∂μ₀ < γ t) ∧
        (∀ l, Integrable (localMomentFn A ψ l) μ₀ ∧ ∫ a, localMomentFn A ψ l a ∂μ₀ < φ l) := .rfl

/-- `IsLocalMomentSlaterPoint` is equivalent to `Optimization.IsMomentSlaterPoint` for the
augmented moment system `(Sum.elim g (localMomentFn A ψ), Sum.elim γ φ)`. -/
theorem isLocalMomentSlaterPoint_iff_isMomentSlaterPoint {Ξ ι Λ : Type*} [MeasurableSpace Ξ]
    {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} {A : Λ → Set Ξ} {ψ : Λ → Ξ → ℝ} {φ : Λ → ℝ}
    {μ₀ : Measure Ξ} :
    IsLocalMomentSlaterPoint 𝒜 g γ A ψ φ μ₀ ↔
      Optimization.IsMomentSlaterPoint 𝒜
        (Sum.elim g (localMomentFn A ψ)) (Sum.elim γ φ) μ₀ := by
  rw [isLocalMomentSlaterPoint_iff, Optimization.isMomentSlaterPoint_iff]
  refine ⟨fun ⟨hp, hs, hg, hl⟩ ↦ ⟨hp, hs, ?_, ?_⟩,
    fun ⟨hp, hs, hi, hl⟩ ↦ ⟨hp, hs, fun t ↦ ⟨hi (Sum.inl t), hl (Sum.inl t)⟩,
      fun l ↦ ⟨hi (Sum.inr l), hl (Sum.inr l)⟩⟩⟩
  · rintro (t | l); exacts [(hg t).1, (hl l).1]
  · rintro (t | l); exacts [(hg t).2, (hl l).2]

/-- **Concrete non-vacuity, strict Slater, and strict-restriction witness for Example 3
(`\label{ex.local}`)**: on `𝒜 = Set.univ` with `μ₀ = 0`, `μLo = (-1, -1)`, `μHi = (1, 1)`,
`σ = (1, 1)`, `ρ₁₂ = 1 / 2`, `α₁ = 1 / 2`, `α₂ = 3 / 4`, the symmetric 3-point distribution on
`(0, 0)` and `±(3 / 2, 1 / 4)` with weights `(3 / 5, 1 / 5, 1 / 5)` belongs to
`localNormalAmbiguitySet` and is a strict Slater point (`IsLocalMomentSlaterPoint`), whereas
`Measure.dirac 0` satisfies all global moment bounds yet violates the `B₂ \ B₁` local bound. -/
theorem localNormalAmbiguitySet_nonempty_witness :
    let 𝒜 : Set (Fin 2 → ℝ) := Set.univ
    let μ₀ : Fin 2 → ℝ := ![0, 0]
    let μLo : Fin 2 → ℝ := ![-1, -1]
    let μHi : Fin 2 → ℝ := ![1, 1]
    let σ : Fin 2 → ℝ := ![1, 1]
    let pts : Fin 3 → (Fin 2 → ℝ) := ![![0, 0], ![3 / 2, 1 / 4], ![-3 / 2, -1 / 4]]
    let w : Fin 3 → ℝ := ![3 / 5, 1 / 5, 1 / 5]
    let ν : Measure (Fin 2 → ℝ) := MeasureTheory.finiteProbMeasure pts w
    ν ∈ localNormalAmbiguitySet 𝒜 μ₀ μLo μHi σ (1 / 2) (1 / 2) (3 / 4) ∧
      IsLocalMomentSlaterPoint 𝒜 (localNormalGlobalFn μ₀) (localNormalGlobalRhs μLo μHi σ (1 / 2))
        (localNormalRegions 𝒜 μ₀ σ) (fun _ _ ↦ -1) ![-(1 / 2), -(3 / 4 - 1 / 2)] ν ∧
      Measure.dirac μ₀ ∈ genMomentAmbiguitySet 𝒜 (localNormalGlobalFn μ₀)
        (localNormalGlobalRhs μLo μHi σ (1 / 2)) ∧
      Measure.dirac μ₀ ∉ localNormalAmbiguitySet 𝒜 μ₀ μLo μHi σ (1 / 2) (1 / 2) (3 / 4) := by
  intro 𝒜 μ₀ μLo μHi σ pts w ν
  have hw : MeasureTheory.IsWeightVec w := (MeasureTheory.isWeightVec_iff w).mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [w], by rw [Fin.sum_univ_three]; norm_num [w]⟩
  have hprob : IsProbabilityMeasure ν := MeasureTheory.isProbabilityMeasure_finiteProbMeasure pts hw
  have hp0_B1 : pts 0 ∈ localNormalBox 𝒜 μ₀ σ 1 :=
    ⟨trivial, fun j ↦ by fin_cases j <;> norm_num [pts, μ₀, σ]⟩
  have hp1_nB1 : pts 1 ∉ localNormalBox 𝒜 μ₀ σ 1 := fun h ↦ by
    have h0 := h.2 0; norm_num [pts, μ₀, σ] at h0
  have hp2_nB1 : pts 2 ∉ localNormalBox 𝒜 μ₀ σ 1 := fun h ↦ by
    have h0 := h.2 0; norm_num [pts, μ₀, σ] at h0
  have hp1_B21 : pts 1 ∈ localNormalBox 𝒜 μ₀ σ 2 \ localNormalBox 𝒜 μ₀ σ 1 :=
    ⟨⟨trivial, fun j ↦ by fin_cases j <;> norm_num [pts, μ₀, σ]⟩, hp1_nB1⟩
  have hp2_B21 : pts 2 ∈ localNormalBox 𝒜 μ₀ σ 2 \ localNormalBox 𝒜 μ₀ σ 1 :=
    ⟨⟨trivial, fun j ↦ by fin_cases j <;> norm_num [pts, μ₀, σ]⟩, hp2_nB1⟩
  have hp0_nB21 : pts 0 ∉ localNormalBox 𝒜 μ₀ σ 2 \ localNormalBox 𝒜 μ₀ σ 1 := fun h ↦ h.2 hp0_B1
  have hν_B1 : ν.real (localNormalBox 𝒜 μ₀ σ 1) = 3 / 5 := by
    rw [finiteProbMeasure_real_apply hw.nonneg, Fin.sum_univ_three,
      Set.indicator_of_mem hp0_B1, Set.indicator_of_notMem hp1_nB1,
      Set.indicator_of_notMem hp2_nB1]; norm_num [w]
  have hν_B21 : ν.real (localNormalBox 𝒜 μ₀ σ 2 \ localNormalBox 𝒜 μ₀ σ 1) = 2 / 5 := by
    rw [finiteProbMeasure_real_apply hw.nonneg, Fin.sum_univ_three,
      Set.indicator_of_notMem hp0_nB21, Set.indicator_of_mem hp1_B21,
      Set.indicator_of_mem hp2_B21]; norm_num [w]
  have hSlater : IsLocalMomentSlaterPoint 𝒜 (localNormalGlobalFn μ₀)
      (localNormalGlobalRhs μLo μHi σ (1 / 2)) (localNormalRegions 𝒜 μ₀ σ)
      (fun _ _ ↦ -1) ![-(1 / 2), -(3 / 4 - 1 / 2)] ν := by
    refine ⟨hprob, by simp [𝒜], fun t ↦ ⟨MeasureTheory.integrable_finiteProbMeasure _ _ _, ?_⟩,
      fun l ↦ ⟨MeasureTheory.integrable_finiteProbMeasure _ _ _, ?_⟩⟩
    · rw [MeasureTheory.integral_finiteProbMeasure pts hw.nonneg, Fin.sum_univ_three]
      fin_cases t <;> norm_num [localNormalGlobalFn, localNormalGlobalRhs, pts, w, μ₀, μLo, μHi, σ]
    · have hmeas : MeasurableSet (localNormalRegions 𝒜 μ₀ σ l) := by
        fin_cases l
        · exact measurableSet_localNormalBox MeasurableSet.univ μ₀ σ 1
        · exact (measurableSet_localNormalBox MeasurableSet.univ μ₀ σ 2).diff
            (measurableSet_localNormalBox MeasurableSet.univ μ₀ σ 1)
      rw [localMomentFn_def, integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_neg_one]
      fin_cases l <;> simp [localNormalRegions, hν_B1, hν_B21] <;> norm_num
  have hmem : ν ∈ localNormalAmbiguitySet 𝒜 μ₀ μLo μHi σ (1 / 2) (1 / 2) (3 / 4) := by
    rw [localNormalAmbiguitySet_eq_localInfoAmbiguitySet MeasurableSet.univ,
      genMomentAmbiguitySet_eq_momentAmbiguitySet, localInfoAmbiguitySet_momentAmbiguitySet_eq]
    exact (isLocalMomentSlaterPoint_iff_isMomentSlaterPoint.mp hSlater).mem_momentAmbiguitySet
  refine ⟨hmem, hSlater, ?_, ?_⟩
  · rw [genMomentAmbiguitySet_eq_momentAmbiguitySet, Optimization.dirac_mem_momentAmbiguitySet_iff]
    refine ⟨trivial, fun t ↦ ?_⟩
    fin_cases t <;> norm_num [localNormalGlobalFn, localNormalGlobalRhs, μ₀, μLo, μHi, σ]
  · intro hdir
    have hB21 := (mem_localNormalAmbiguitySet_iff.mp hdir).2.2.2.2.2.2.2
    have hμ0_nB21 : μ₀ ∉ localNormalBox 𝒜 μ₀ σ 2 \ localNormalBox 𝒜 μ₀ σ 1 := hp0_nB21
    have h0 : (Measure.dirac μ₀).real (localNormalBox 𝒜 μ₀ σ 2 \ localNormalBox 𝒜 μ₀ σ 1) = 0 := by
      rw [Measure.real, Measure.dirac_apply, Set.indicator_of_notMem hμ0_nB21, ENNReal.toReal_zero]
    linarith

/-- **Section 5.2.1 (First dualization for local-information DRO, lines 2042–2055)**: under strict
feasibility of `𝒫^{local}` and integrability of `f(·, x)` on `𝒫^{local}`, the worst-case local DRO
row `∀ μ ∈ 𝒫^{local}, ∫ f(a, x) dμ ≤ b` is equivalent to the existence of `α ∈ ℝ`, `β ≥ 0`,
`τ ≥ 0` with `α + ∑ t, β t * γ t + ∑ l, τ l * φ l ≤ b` dominating
`f a x - ∑ t, β t * g t a - ∑ l, τ l * localMomentFn A ψ l a` on `𝒜`. -/
theorem local_dro_first_dual_iff {Ξ X ι Λ : Type*} [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    [Fintype ι] [Fintype Λ] {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} {A : Λ → Set Ξ}
    {ψ : Λ → Ξ → ℝ} {φ : Λ → ℝ} {f : Ξ → X → ℝ} {x : X}
    (hSlater : ∃ μ₀, IsLocalMomentSlaterPoint 𝒜 g γ A ψ φ μ₀)
    (hf : ∀ μ ∈ localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ,
      Integrable (fun a ↦ f a x) μ)
    (b : ℝ) :
    (∀ μ ∈ localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ,
        ∫ a, f a x ∂μ ≤ b) ↔
      ∃ (α : ℝ) (β : ι → ℝ) (τ : Λ → ℝ), (∀ t, 0 ≤ β t) ∧ (∀ l, 0 ≤ τ l) ∧
        α + ∑ t, β t * γ t + ∑ l, τ l * φ l ≤ b ∧
        ∀ a ∈ 𝒜, f a x - ∑ t, β t * g t a - ∑ l, τ l * localMomentFn A ψ l a ≤ α := by
  constructor
  · intro hrow
    obtain ⟨μ₀, hμ₀⟩ := hSlater
    have hμ₀' := isLocalMomentSlaterPoint_iff_isMomentSlaterPoint.mp hμ₀
    rw [localInfoAmbiguitySet_momentAmbiguitySet_eq] at hrow hf
    have hbdd : BddAbove ((fun μ ↦ ∫ a, f a x ∂μ) ''
        Optimization.momentAmbiguitySet 𝒜 (Sum.elim g (localMomentFn A ψ)) (Sum.elim γ φ)) :=
      ⟨b, forall_mem_image.mpr hrow⟩
    have hsSup_le : sSup ((fun μ ↦ ∫ a, f a x ∂μ) ''
        Optimization.momentAmbiguitySet 𝒜 (Sum.elim g (localMomentFn A ψ)) (Sum.elim γ φ)) ≤ b :=
      csSup_le ⟨_, ⟨μ₀, hμ₀'.mem_momentAmbiguitySet, rfl⟩⟩ (forall_mem_image.mpr hrow)
    obtain ⟨w, hw0, hbdd_S, hdual_eq⟩ :=
      Optimization.exists_momentDualObj_eq_sSup_integral_of_slater hμ₀' hf hbdd
    let β : ι → ℝ := fun t ↦ w (Sum.inl t)
    let τ : Λ → ℝ := fun l ↦ w (Sum.inr l)
    have hfn : (fun a ↦ f a x - ∑ i : ι ⊕ Λ, w i * Sum.elim g (localMomentFn A ψ) i a) =
        fun a ↦ f a x - ∑ t, β t * g t a - ∑ l, τ l * localMomentFn A ψ l a := by
      ext a; rw [Fintype.sum_sum_type]; simp [β, τ, sub_add_eq_sub_sub]
    let α : ℝ := sSup ((fun a ↦ f a x - ∑ t, β t * g t a -
      ∑ l, τ l * localMomentFn A ψ l a) '' 𝒜)
    refine ⟨α, β, τ, fun t ↦ hw0 (Sum.inl t), fun l ↦ hw0 (Sum.inr l), ?_, fun a ha ↦ ?_⟩
    · have hobj := hdual_eq.trans_le hsSup_le
      rw [Optimization.momentDualObj_apply, Fintype.sum_sum_type, hfn] at hobj
      simp only [Sum.elim_inl, Sum.elim_inr] at hobj
      change (∑ t, β t * γ t) + (∑ l, τ l * φ l) + α ≤ b at hobj; linarith
    · rw [hfn] at hbdd_S; exact le_csSup hbdd_S ⟨a, ha, rfl⟩
  · rintro ⟨α, β, τ, hβ, hτ, hobj, hpoint⟩ μ hμ
    exact (integral_le_localDual_of_pointwise hμ (hf μ hμ) hβ hτ
      fun a ha ↦ by linarith [hpoint a ha]).trans hobj

/-- **Smallest feasible dual variable `α` (`\eqref{local_alpha_max_expression}`)**: for fixed
`x`, `β`, `τ`, when `𝒜` is nonempty and the Lagrangian slack is bounded above on `𝒜`, the least
feasible `α` is the exact supremum in `\eqref{local_alpha_max_expression}`. -/
theorem isLeast_localDualAlpha {Ξ X ι Λ : Type*} [Fintype ι] [Fintype Λ]
    {𝒜 : Set Ξ} (h𝒜 : 𝒜.Nonempty) (g : ι → Ξ → ℝ) (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ)
    (f : Ξ → X → ℝ) (x : X) (β : ι → ℝ) (τ : Λ → ℝ)
    (hbdd : BddAbove ((fun a ↦ f a x - ∑ t, β t * g t a -
      ∑ l, τ l * localMomentFn A ψ l a) '' 𝒜)) :
    IsLeast {α : ℝ | ∀ a ∈ 𝒜,
        f a x - ∑ t, β t * g t a - ∑ l, τ l * localMomentFn A ψ l a ≤ α}
      (sSup ((fun a ↦ f a x - ∑ t, β t * g t a -
        ∑ l, τ l * localMomentFn A ψ l a) '' 𝒜)) :=
  ⟨fun a ha ↦ le_csSup hbdd ⟨a, ha, rfl⟩,
    fun _ hα ↦ csSup_le (h𝒜.image _) (forall_mem_image.mpr hα)⟩

/-- **First dualization with `α` eliminated via `\eqref{local_alpha_max_expression}`**. -/
theorem local_dro_first_dual_sSup_iff {Ξ X ι Λ : Type*} [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ] [Fintype ι] [Fintype Λ] {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ}
    {A : Λ → Set Ξ} {ψ : Λ → Ξ → ℝ} {φ : Λ → ℝ} {f : Ξ → X → ℝ} {x : X}
    (hSlater : ∃ μ₀, IsLocalMomentSlaterPoint 𝒜 g γ A ψ φ μ₀)
    (hf : ∀ μ ∈ localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ,
      Integrable (fun a ↦ f a x) μ)
    (b : ℝ) :
    (∀ μ ∈ localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ,
        ∫ a, f a x ∂μ ≤ b) ↔
      ∃ (β : ι → ℝ) (τ : Λ → ℝ), (∀ t, 0 ≤ β t) ∧ (∀ l, 0 ≤ τ l) ∧
        BddAbove ((fun a ↦ f a x - ∑ t, β t * g t a -
          ∑ l, τ l * localMomentFn A ψ l a) '' 𝒜) ∧
        sSup ((fun a ↦ f a x - ∑ t, β t * g t a -
          ∑ l, τ l * localMomentFn A ψ l a) '' 𝒜) +
          ∑ t, β t * γ t + ∑ l, τ l * φ l ≤ b := by
  rw [local_dro_first_dual_iff hSlater hf b]
  have h𝒜 : 𝒜.Nonempty := by
    obtain ⟨μ₀, hprob, hsupp, _, _⟩ := hSlater
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne, hprob.measure_univ] at hsupp
  constructor
  · rintro ⟨α, β, τ, hβ, hτ, hobj, hpoint⟩
    have hbdd : BddAbove ((fun a ↦ f a x - ∑ t, β t * g t a -
        ∑ l, τ l * localMomentFn A ψ l a) '' 𝒜) := ⟨α, forall_mem_image.mpr hpoint⟩
    have hle := (isLeast_localDualAlpha h𝒜 g A ψ f x β τ hbdd).2 hpoint
    exact ⟨β, τ, hβ, hτ, hbdd, by linarith⟩
  · rintro ⟨β, τ, hβ, hτ, hbdd, hobj⟩
    exact ⟨_, β, τ, hβ, hτ, hobj, (isLeast_localDualAlpha h𝒜 g A ψ f x β τ hbdd).1⟩

end LocalDualPerspective

/-! ### 4. Section 5.2.2: BiCS Master Problem, Corollary 16, and PMP/PSP-Local-DRO -/

section LocalBiCSMaster

/-- Restricted local information ambiguity set `𝒫^{local}(Ahat)` supported on a finite scenario
pool `Ahat` (`main.tex`, line 2078). -/
def restrictedLocalAmbiguitySet {Ξ Λ : Type*} [MeasurableSpace Ξ] (P : Set (Measure Ξ))
    (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (φ : Λ → ℝ) (Ahat : Finset Ξ) : Set (Measure Ξ) :=
  {μ ∈ localInfoAmbiguitySet P A ψ φ | μ (Ahat : Set Ξ)ᶜ = 0}

/-- Definitional set equality for `Papers.«arxiv-2608.04123».restrictedLocalAmbiguitySet`. -/
lemma restrictedLocalAmbiguitySet_def {Ξ Λ : Type*} [MeasurableSpace Ξ] (P : Set (Measure Ξ))
    (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (φ : Λ → ℝ) (Ahat : Finset Ξ) :
    restrictedLocalAmbiguitySet P A ψ φ Ahat =
      {μ ∈ localInfoAmbiguitySet P A ψ φ | μ (Ahat : Set Ξ)ᶜ = 0} := rfl

/-- Membership characterization for `Papers.«arxiv-2608.04123».restrictedLocalAmbiguitySet`. -/
@[simp, grind =] lemma mem_restrictedLocalAmbiguitySet_iff {Ξ Λ : Type*} [MeasurableSpace Ξ]
    {P : Set (Measure Ξ)} {A : Λ → Set Ξ} {ψ : Λ → Ξ → ℝ} {φ : Λ → ℝ} {Ahat : Finset Ξ}
    {μ : Measure Ξ} :
    μ ∈ restrictedLocalAmbiguitySet P A ψ φ Ahat ↔
      μ ∈ localInfoAmbiguitySet P A ψ φ ∧ μ (Ahat : Set Ξ)ᶜ = 0 := .rfl

/-- Every restricted local ambiguity set is contained in the full local ambiguity set. -/
theorem restrictedLocalAmbiguitySet_subset {Ξ Λ : Type*} [MeasurableSpace Ξ]
    (P : Set (Measure Ξ)) (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (φ : Λ → ℝ) (Ahat : Finset Ξ) :
    restrictedLocalAmbiguitySet P A ψ φ Ahat ⊆ localInfoAmbiguitySet P A ψ φ := fun _ hμ ↦ hμ.1

/-- Feasible set of the local-information BiCS master problem `MP-Local-DRO`
(`\eqref{Local-DRO-master problem}`). -/
def mpLocalDroFeasible {X Ξ 𝔪 : Type*} {Λ : 𝔪 → Type*} [MeasurableSpace Ξ] (𝒳 : Set X)
    (P : 𝔪 → Set (Measure Ξ)) (A : ∀ m, Λ m → Set Ξ) (ψ : ∀ m, Λ m → Ξ → ℝ) (φ : ∀ m, Λ m → ℝ)
    (Ahat : 𝔪 → Finset Ξ) (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ) : Set X :=
  droFeasible 𝒳 (fun m ↦ restrictedLocalAmbiguitySet (P m) (A m) (ψ m) (φ m) (Ahat m)) f b

/-- Definitional set equality for `Papers.«arxiv-2608.04123».mpLocalDroFeasible`. -/
lemma mpLocalDroFeasible_def {X Ξ 𝔪 : Type*} {Λ : 𝔪 → Type*} [MeasurableSpace Ξ] (𝒳 : Set X)
    (P : 𝔪 → Set (Measure Ξ)) (A : ∀ m, Λ m → Set Ξ) (ψ : ∀ m, Λ m → Ξ → ℝ) (φ : ∀ m, Λ m → ℝ)
    (Ahat : 𝔪 → Finset Ξ) (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ) :
    mpLocalDroFeasible 𝒳 P A ψ φ Ahat f b =
      droFeasible 𝒳 (fun m ↦ restrictedLocalAmbiguitySet (P m) (A m) (ψ m) (φ m) (Ahat m)) f b :=
  rfl

/-- Membership characterization for `Papers.«arxiv-2608.04123».mpLocalDroFeasible`. -/
@[simp, grind =] lemma mem_mpLocalDroFeasible_iff {X Ξ 𝔪 : Type*} {Λ : 𝔪 → Type*}
    [MeasurableSpace Ξ] {𝒳 : Set X} {P : 𝔪 → Set (Measure Ξ)} {A : ∀ m, Λ m → Set Ξ}
    {ψ : ∀ m, Λ m → Ξ → ℝ} {φ : ∀ m, Λ m → ℝ} {Ahat : 𝔪 → Finset Ξ} {f : 𝔪 → Ξ → X → ℝ}
    {b : 𝔪 → ℝ} {x : X} :
    x ∈ mpLocalDroFeasible 𝒳 P A ψ φ Ahat f b ↔
      x ∈ 𝒳 ∧ ∀ m, ∀ μ ∈ restrictedLocalAmbiguitySet (P m) (A m) (ψ m) (φ m) (Ahat m),
        Integrable (fun a ↦ f m a x) μ ∧ ∫ a, f m a x ∂μ ≤ b m := .rfl

/-- **Master relaxation property** (`\eqref{Local-DRO-master problem}`, line 2097): every
local-information DRO feasible decision is feasible for `MP-Local-DRO`. -/
theorem localDroFeasible_subset_mpLocalDroFeasible {X Ξ 𝔪 : Type*} {Λ : 𝔪 → Type*}
    [MeasurableSpace Ξ] (𝒳 : Set X) (P : 𝔪 → Set (Measure Ξ)) (A : ∀ m, Λ m → Set Ξ)
    (ψ : ∀ m, Λ m → Ξ → ℝ) (φ : ∀ m, Λ m → ℝ) (Ahat : 𝔪 → Finset Ξ)
    (f : 𝔪 → Ξ → X → ℝ) (b : 𝔪 → ℝ) :
    droFeasible 𝒳 (fun m ↦ localInfoAmbiguitySet (P m) (A m) (ψ m) (φ m)) f b ⊆
      mpLocalDroFeasible 𝒳 P A ψ φ Ahat f b :=
  fun _ ⟨hx, hrows⟩ ↦
    ⟨hx, fun m μ hμ ↦ hrows m μ (restrictedLocalAmbiguitySet_subset _ _ _ _ _ hμ)⟩

/-- Empty restricted master rows are vacuously satisfied under the `sup ∅ = -∞` convention
(`main.tex`, line 2078). -/
theorem mpLocalDroFeasible_row_vacuous_of_empty {X Ξ Λ : Type*} [MeasurableSpace Ξ]
    {P : Set (Measure Ξ)} {A : Λ → Set Ξ} {ψ : Λ → Ξ → ℝ} {φ : Λ → ℝ} {Ahat : Finset Ξ}
    (hempty : restrictedLocalAmbiguitySet P A ψ φ Ahat = ∅) (f : Ξ → X → ℝ) (x : X) (b : ℝ) :
    (∀ μ ∈ restrictedLocalAmbiguitySet P A ψ φ Ahat,
        Integrable (fun a ↦ f a x) μ ∧ ∫ a, f a x ∂μ ≤ b) ∧
      sSup ((fun μ ↦ ((∫ a, f a x ∂μ : ℝ) : EReal)) ''
        restrictedLocalAmbiguitySet P A ψ φ Ahat) ≤ (b : EReal) := by
  rw [hempty]; exact ⟨fun _ hμ ↦ False.elim hμ, by simp⟩

/-- The `MP-Local-DRO` optimal objective value is a lower bound on the full local-information DRO
optimal value (`\eqref{Local-DRO-master problem}`). -/
theorem mpLocalDroOptVal_le_localDroOptVal {E Ξ 𝔪 : Type*} {Λ : 𝔪 → Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ξ] (𝒳 : Set E)
    (P : 𝔪 → Set (Measure Ξ)) (A : ∀ m, Λ m → Set Ξ) (ψ : ∀ m, Λ m → Ξ → ℝ) (φ : ∀ m, Λ m → ℝ)
    (Ahat : 𝔪 → Finset Ξ) (f : 𝔪 → Ξ → E → ℝ) (b : 𝔪 → ℝ) (c : E) :
    droOptVal 𝒳 (fun m ↦ restrictedLocalAmbiguitySet (P m) (A m) (ψ m) (φ m) (Ahat m)) f b c ≤
      droOptVal 𝒳 (fun m ↦ localInfoAmbiguitySet (P m) (A m) (ψ m) (φ m)) f b c :=
  sInf_le_sInf (Set.image_mono (localDroFeasible_subset_mpLocalDroFeasible 𝒳 P A ψ φ Ahat f b))

end LocalBiCSMaster

section CorollaryThreeSPO1Local

variable {Ξ X ι Λ : Type*} [Fintype ι] [Fintype Λ]

/-- Feasible set of `SP-O1-Local-DRO` (`\eqref{SP-bilinear-Local-DRO}`, lines 2110–2125) over
`N = Fintype.card ι + Fintype.card Λ + 1` support slots `(a, P, z)` with exact binary membership
indicators `z i l = 1_{a i ∈ A l} ∈ {0, 1}`. -/
noncomputable def spO1LocalFeasible (𝒜 : Set Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ)
    (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (φ : Λ → ℝ) :
    Set ((Fin (Fintype.card ι + Fintype.card Λ + 1) → Ξ) ×
         (Fin (Fintype.card ι + Fintype.card Λ + 1) → ℝ) ×
         (Fin (Fintype.card ι + Fintype.card Λ + 1) → Λ → ℝ)) :=
  {p | (∑ i, p.2.1 i = 1) ∧ (∀ t, ∑ i, p.2.1 i * g t (p.1 i) ≤ γ t) ∧
    (∀ l, ∑ i, p.2.1 i * p.2.2 i l * ψ l (p.1 i) ≤ φ l) ∧
    (∀ i l, p.2.2 i l = (A l).indicator 1 (p.1 i)) ∧
    (∀ i, p.1 i ∈ 𝒜 ∧ 0 ≤ p.2.1 i) ∧ (∀ i l, p.2.2 i l = 0 ∨ p.2.2 i l = 1)}

/-- Definitional set equality for `Papers.«arxiv-2608.04123».spO1LocalFeasible`. -/
lemma spO1LocalFeasible_def (𝒜 : Set Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ)
    (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (φ : Λ → ℝ) :
    spO1LocalFeasible 𝒜 g γ A ψ φ =
      {p | (∑ i, p.2.1 i = 1) ∧ (∀ t, ∑ i, p.2.1 i * g t (p.1 i) ≤ γ t) ∧
        (∀ l, ∑ i, p.2.1 i * p.2.2 i l * ψ l (p.1 i) ≤ φ l) ∧
        (∀ i l, p.2.2 i l = (A l).indicator 1 (p.1 i)) ∧
        (∀ i, p.1 i ∈ 𝒜 ∧ 0 ≤ p.2.1 i) ∧ (∀ i l, p.2.2 i l = 0 ∨ p.2.2 i l = 1)} := rfl

/-- Membership characterization for `Papers.«arxiv-2608.04123».spO1LocalFeasible`. -/
@[simp, grind =] lemma mem_spO1LocalFeasible_iff {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ}
    {A : Λ → Set Ξ} {ψ : Λ → Ξ → ℝ} {φ : Λ → ℝ}
    {p : (Fin (Fintype.card ι + Fintype.card Λ + 1) → Ξ) ×
         (Fin (Fintype.card ι + Fintype.card Λ + 1) → ℝ) ×
         (Fin (Fintype.card ι + Fintype.card Λ + 1) → Λ → ℝ)} :
    p ∈ spO1LocalFeasible 𝒜 g γ A ψ φ ↔
      (∑ i, p.2.1 i = 1) ∧ (∀ t, ∑ i, p.2.1 i * g t (p.1 i) ≤ γ t) ∧
        (∀ l, ∑ i, p.2.1 i * p.2.2 i l * ψ l (p.1 i) ≤ φ l) ∧
        (∀ i l, p.2.2 i l = (A l).indicator 1 (p.1 i)) ∧
        (∀ i, p.1 i ∈ 𝒜 ∧ 0 ≤ p.2.1 i) ∧ (∀ i l, p.2.2 i l = 0 ∨ p.2.2 i l = 1) := .rfl

/-- Objective value `∑ i, P i * f (a i) x` of `SP-O1-Local-DRO` (`\eqref{SP-bilinear-obj}`). -/
def spO1LocalObj (f : Ξ → X → ℝ) (x : X)
    (p : (Fin (Fintype.card ι + Fintype.card Λ + 1) → Ξ) ×
         (Fin (Fintype.card ι + Fintype.card Λ + 1) → ℝ) ×
         (Fin (Fintype.card ι + Fintype.card Λ + 1) → Λ → ℝ)) : ℝ :=
  ∑ i, p.2.1 i * f (p.1 i) x

/-- Definitional formula for `Papers.«arxiv-2608.04123».spO1LocalObj`. -/
lemma spO1LocalObj_def (f : Ξ → X → ℝ) (x : X) :
    spO1LocalObj (ι := ι) (Λ := Λ) f x = fun p ↦ ∑ i, p.2.1 i * f (p.1 i) x := rfl

/-- Evaluation formula for `Papers.«arxiv-2608.04123».spO1LocalObj`. -/
@[simp, grind =] lemma spO1LocalObj_apply (f : Ξ → X → ℝ) (x : X)
    (p : (Fin (Fintype.card ι + Fintype.card Λ + 1) → Ξ) ×
         (Fin (Fintype.card ι + Fintype.card Λ + 1) → ℝ) ×
         (Fin (Fintype.card ι + Fintype.card Λ + 1) → Λ → ℝ)) :
    spO1LocalObj f x p = ∑ i, p.2.1 i * f (p.1 i) x := rfl

/-- Every feasible `SP-O1-Local-DRO` tuple induces a probability measure in `𝒫^{local}`. -/
theorem finiteProbMeasure_mem_localInfoAmbiguitySet_of_spO1LocalFeasible
    [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ] {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ}
    {A : Λ → Set Ξ} {ψ : Λ → Ξ → ℝ} {φ : Λ → ℝ}
    {p : (Fin (Fintype.card ι + Fintype.card Λ + 1) → Ξ) ×
         (Fin (Fintype.card ι + Fintype.card Λ + 1) → ℝ) ×
         (Fin (Fintype.card ι + Fintype.card Λ + 1) → Λ → ℝ)}
    (hp : p ∈ spO1LocalFeasible 𝒜 g γ A ψ φ) :
    MeasureTheory.finiteProbMeasure p.1 p.2.1 ∈
      localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ := by
  obtain ⟨hsum, hg_le, hloc_le, hz, haP, _⟩ := mem_spO1LocalFeasible_iff.mp hp
  have hw : MeasureTheory.IsWeightVec p.2.1 :=
    (MeasureTheory.isWeightVec_iff p.2.1).mpr ⟨fun i ↦ (haP i).2, hsum⟩
  rw [localInfoAmbiguitySet_momentAmbiguitySet_eq,
    Optimization.finiteProbMeasure_mem_momentAmbiguitySet_iff (fun i ↦ (haP i).1) hw]
  rintro (t | l)
  · exact hg_le t
  · simpa only [Sum.elim_inr, mul_assoc, ← indicator_one_mul_eq_localMomentFn, ← hz] using hloc_le l

private lemma exists_spO1LocalFeasible_ge_integral [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} {A : Λ → Set Ξ} {ψ : Λ → Ξ → ℝ} {φ : Λ → ℝ}
    {f : Ξ → X → ℝ} {x : X} {μ : Measure Ξ}
    (hμ : μ ∈ localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ)
    (hf : Integrable (fun a ↦ f a x) μ) :
    ∃ p ∈ spO1LocalFeasible 𝒜 g γ A ψ φ, ∫ a, f a x ∂μ ≤ spO1LocalObj f x p := by
  rw [localInfoAmbiguitySet_momentAmbiguitySet_eq] at hμ
  obtain ⟨a₀, w₀, ha₀, hw₀, hmem₀, hle₀⟩ :=
    Optimization.exists_finiteSupport_momentAmbiguitySet_le hμ hf
  have hmom₀ := (Optimization.finiteProbMeasure_mem_momentAmbiguitySet_iff ha₀ hw₀).mp hmem₀
  let e : Fin (Fintype.card ι + Fintype.card Λ + 1) ≃ Fin (Fintype.card (ι ⊕ Λ) + 1) :=
    finCongr (by rw [Fintype.card_sum])
  let a := a₀ ∘ e; let P := w₀ ∘ e
  let z : Fin (Fintype.card ι + Fintype.card Λ + 1) → Λ → ℝ := fun i l ↦ (A l).indicator 1 (a i)
  refine ⟨(a, P, z), mem_spO1LocalFeasible_iff.mpr ⟨(e.sum_comp w₀).trans hw₀.sum_eq_one,
    fun t ↦ by simpa [a, P] using (e.sum_comp fun j ↦ w₀ j * g t (a₀ j)).trans_le (hmom₀ (.inl t)),
    fun l ↦ ?_, fun _ _ ↦ rfl, fun i ↦ ⟨ha₀ (e i), hw₀.nonneg (e i)⟩,
    fun i l ↦ by by_cases h : a i ∈ A l; exacts [.inr (by simp [z, h]), .inl (by simp [z, h])]⟩,
    by rw [spO1LocalObj_apply]; exact hle₀.trans_eq (e.sum_comp fun j ↦ w₀ j * f (a₀ j) x).symm⟩
  have heq : ∑ i, P i * z i l * ψ l (a i) = ∑ j, w₀ j * localMomentFn A ψ l (a₀ j) := by
    calc ∑ i, P i * z i l * ψ l (a i)
        = ∑ i, w₀ (e i) * localMomentFn A ψ l (a₀ (e i)) := Finset.sum_congr rfl fun i _ ↦ by
            rw [mul_assoc, indicator_one_mul_eq_localMomentFn]; rfl
      _ = ∑ j, w₀ j * localMomentFn A ψ l (a₀ j) :=
            e.sum_comp fun j ↦ w₀ j * localMomentFn A ψ l (a₀ j)
  rw [heq]; exact hmom₀ (Sum.inr l)

/-- **SP-O1-Local-DRO finite-support reduction (`\label{SP-bilinear-Local-DRO-cor}`)**: under
nonemptiness of `𝒫^{local}`, integrability of `f(·, x)` on `𝒫^{local}`, and finiteness
(`BddAbove`) of `Ω*(x)`, the worst-case
local expectation equals the supremum of `SP-O1-Local-DRO` over
`Fintype.card ι + Fintype.card Λ + 1` support points with exact binary membership indicators. -/
theorem cor_spO1_local_dro [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} {A : Λ → Set Ξ} {ψ : Λ → Ξ → ℝ} {φ : Λ → ℝ}
    {f : Ξ → X → ℝ} {x : X}
    (hne : (localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ).Nonempty)
    (hf : ∀ μ ∈ localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ,
      Integrable (fun a ↦ f a x) μ)
    (hbdd : BddAbove ((fun μ ↦ ∫ a, f a x ∂μ) ''
      localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ)) :
    sSup ((fun μ ↦ ∫ a, f a x ∂μ) ''
        localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ) =
      sSup (spO1LocalObj f x '' spO1LocalFeasible 𝒜 g γ A ψ φ) := by
  obtain ⟨μ₀, hμ₀⟩ := hne
  obtain ⟨p₀, hp₀, _⟩ := exists_spO1LocalFeasible_ge_integral hμ₀ (hf μ₀ hμ₀)
  have hsub : spO1LocalObj f x '' spO1LocalFeasible 𝒜 g γ A ψ φ ⊆
      (fun μ ↦ ∫ a, f a x ∂μ) ''
        localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨MeasureTheory.finiteProbMeasure p.1 p.2.1,
      finiteProbMeasure_mem_localInfoAmbiguitySet_of_spO1LocalFeasible hp, ?_⟩
    dsimp only; rw [MeasureTheory.integral_finiteProbMeasure p.1 (fun i ↦ (hp.2.2.2.2.1 i).2)]
    simp [spO1LocalObj, smul_eq_mul]
  have hbdd_o1 : BddAbove (spO1LocalObj f x '' spO1LocalFeasible 𝒜 g γ A ψ φ) := hbdd.mono hsub
  refine le_antisymm (csSup_le ⟨_, ⟨μ₀, hμ₀, rfl⟩⟩ ?_) (csSup_le ⟨_, ⟨p₀, hp₀, rfl⟩⟩ ?_)
  · rintro _ ⟨μ, hμ, rfl⟩
    obtain ⟨p, hp, hle⟩ := exists_spO1LocalFeasible_ge_integral hμ (hf μ hμ)
    exact hle.trans (le_csSup hbdd_o1 ⟨p, hp, rfl⟩)
  · rintro y hy; exact le_csSup hbdd (hsub hy)

/-- **SP-O1-Local-DRO maximum attainment (`\label{SP-bilinear-Local-DRO-cor}`, line 2130)**:
whenever the supremum in `SP-Local-DRO` is attained by some `μStar ∈ 𝒫^{local}` integrating
`f(·, x)`, it is attained as a maximum by a
feasible `(Fintype.card ι + Fintype.card Λ + 1)`-point `SP-O1-Local-DRO` tuple. -/
theorem cor_spO1_local_dro_attained [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {𝒜 : Set Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} {A : Λ → Set Ξ} {ψ : Λ → Ξ → ℝ} {φ : Λ → ℝ}
    {f : Ξ → X → ℝ} {x : X} {μStar : Measure Ξ}
    (hμStar : μStar ∈ localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ)
    (hmax : IsMaxOn (fun μ ↦ ∫ a, f a x ∂μ)
      (localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ) μStar)
    (hfStar : Integrable (fun a ↦ f a x) μStar) :
    ∃ p ∈ spO1LocalFeasible 𝒜 g γ A ψ φ,
      IsMaxOn (spO1LocalObj f x) (spO1LocalFeasible 𝒜 g γ A ψ φ) p ∧
      spO1LocalObj f x p = ∫ a, f a x ∂μStar ∧
      spO1LocalObj f x p = sSup ((fun μ ↦ ∫ a, f a x ∂μ) ''
        localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ) := by
  obtain ⟨p, hp, hge⟩ := exists_spO1LocalFeasible_ge_integral hμStar hfStar
  have hle_any : ∀ q ∈ spO1LocalFeasible 𝒜 g γ A ψ φ, spO1LocalObj f x q ≤ ∫ a, f a x ∂μStar :=
    fun q hq ↦ by
      have hq_eq : ∫ a, f a x ∂MeasureTheory.finiteProbMeasure q.1 q.2.1 = spO1LocalObj f x q := by
        rw [MeasureTheory.integral_finiteProbMeasure q.1 (fun i ↦ (hq.2.2.2.2.1 i).2)]
        simp [spO1LocalObj, smul_eq_mul]
      exact hq_eq ▸ hmax (finiteProbMeasure_mem_localInfoAmbiguitySet_of_spO1LocalFeasible hq)
  have hp_eq : spO1LocalObj f x p = ∫ a, f a x ∂μStar := le_antisymm (hle_any p hp) hge
  have hbdd : BddAbove ((fun μ ↦ ∫ a, f a x ∂μ) ''
      localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ) :=
    ⟨∫ a, f a x ∂μStar, forall_mem_image.mpr fun _ hμ ↦ hmax hμ⟩
  have hsSup_eq : ∫ a, f a x ∂μStar = sSup ((fun μ ↦ ∫ a, f a x ∂μ) ''
      localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ) :=
    le_antisymm (le_csSup hbdd ⟨μStar, hμStar, rfl⟩)
      (csSup_le ⟨_, ⟨μStar, hμStar, rfl⟩⟩ (forall_mem_image.mpr fun _ hμ ↦ hmax hμ))
  exact ⟨p, hp, fun q hq ↦ (hle_any q hq).trans_eq hp_eq.symm, hp_eq, hp_eq.trans hsSup_eq⟩

end CorollaryThreeSPO1Local

section PmpPspLocalDro

/-- Primal feasible set of `PMP-Local-DRO` (`\eqref{Local-PricingMasterProblem}`) over a finite
scenario pool `a : κ → Ξ` with exact regional memberships `z_{kl} = 1_{a k ∈ A l}`. -/
noncomputable def pmpLocalFeasible {Ξ ι Λ κ : Type*} [Fintype κ] (a : κ → Ξ) (g : ι → Ξ → ℝ)
    (γ : ι → ℝ) (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (φ : Λ → ℝ) : Set (κ → ℝ) :=
  {P | (∀ k, 0 ≤ P k) ∧ (∑ k, P k = 1) ∧ (∀ t, ∑ k, P k * g t (a k) ≤ γ t) ∧
    (∀ l, ∑ k, P k * (A l).indicator 1 (a k) * ψ l (a k) ≤ φ l)}

/-- Definitional set equality for `Papers.«arxiv-2608.04123».pmpLocalFeasible`. -/
lemma pmpLocalFeasible_def {Ξ ι Λ κ : Type*} [Fintype κ] (a : κ → Ξ) (g : ι → Ξ → ℝ)
    (γ : ι → ℝ) (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (φ : Λ → ℝ) :
    pmpLocalFeasible a g γ A ψ φ = {P | (∀ k, 0 ≤ P k) ∧ (∑ k, P k = 1) ∧
      (∀ t, ∑ k, P k * g t (a k) ≤ γ t) ∧
      (∀ l, ∑ k, P k * (A l).indicator 1 (a k) * ψ l (a k) ≤ φ l)} := rfl

/-- Membership characterization for `Papers.«arxiv-2608.04123».pmpLocalFeasible`. -/
@[simp, grind =] lemma mem_pmpLocalFeasible_iff {Ξ ι Λ κ : Type*} [Fintype κ] {a : κ → Ξ}
    {g : ι → Ξ → ℝ} {γ : ι → ℝ} {A : Λ → Set Ξ} {ψ : Λ → Ξ → ℝ} {φ : Λ → ℝ} {P : κ → ℝ} :
    P ∈ pmpLocalFeasible a g γ A ψ φ ↔ (∀ k, 0 ≤ P k) ∧ (∑ k, P k = 1) ∧
      (∀ t, ∑ k, P k * g t (a k) ≤ γ t) ∧
      (∀ l, ∑ k, P k * (A l).indicator 1 (a k) * ψ l (a k) ≤ φ l) := .rfl

/-- Primal objective `∑ k, P k * f (a k) x` of `PMP-Local-DRO`. -/
def pmpLocalObj {Ξ X κ : Type*} [Fintype κ] (a : κ → Ξ) (f : Ξ → X → ℝ) (x : X)
    (P : κ → ℝ) : ℝ := ∑ k, P k * f (a k) x

/-- Definitional formula for `Papers.«arxiv-2608.04123».pmpLocalObj`. -/
lemma pmpLocalObj_def {Ξ X κ : Type*} [Fintype κ] (a : κ → Ξ) (f : Ξ → X → ℝ) (x : X) :
    pmpLocalObj a f x = fun P ↦ ∑ k, P k * f (a k) x := rfl

/-- Evaluation formula for `Papers.«arxiv-2608.04123».pmpLocalObj`. -/
@[simp, grind =] lemma pmpLocalObj_apply {Ξ X κ : Type*} [Fintype κ] (a : κ → Ξ) (f : Ξ → X → ℝ)
    (x : X) (P : κ → ℝ) : pmpLocalObj a f x P = ∑ k, P k * f (a k) x := rfl

/-- Optimal primal value `ω*(x*)` of `PMP-Local-DRO` (`\eqref{Local-PricingMasterProblem}`). -/
noncomputable def pmpLocalOptVal {Ξ X ι Λ κ : Type*} [Fintype κ] (a : κ → Ξ) (g : ι → Ξ → ℝ)
    (γ : ι → ℝ) (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (φ : Λ → ℝ) (f : Ξ → X → ℝ) (x : X) : ℝ :=
  sSup (pmpLocalObj a f x '' pmpLocalFeasible a g γ A ψ φ)

/-- Definitional formula for `Papers.«arxiv-2608.04123».pmpLocalOptVal`. -/
lemma pmpLocalOptVal_def {Ξ X ι Λ κ : Type*} [Fintype κ] (a : κ → Ξ) (g : ι → Ξ → ℝ) (γ : ι → ℝ)
    (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (φ : Λ → ℝ) (f : Ξ → X → ℝ) (x : X) :
    pmpLocalOptVal a g γ A ψ φ f x = sSup (pmpLocalObj a f x '' pmpLocalFeasible a g γ A ψ φ) := rfl

/-- Dual feasible set of `PMP-Local-DRO` (`main.tex`, lines 2149–2155). -/
noncomputable def pmpLocalDualFeasible {Ξ X ι Λ κ : Type*} [Fintype ι] [Fintype Λ] (a : κ → Ξ)
    (g : ι → Ξ → ℝ) (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (f : Ξ → X → ℝ) (x : X) :
    Set (ℝ × (ι → ℝ) × (Λ → ℝ)) :=
  {d | (∀ t, 0 ≤ d.2.1 t) ∧ (∀ l, 0 ≤ d.2.2 l) ∧ ∀ k, f (a k) x ≤
    d.1 + ∑ t, d.2.1 t * g t (a k) + ∑ l, d.2.2 l * (A l).indicator 1 (a k) * ψ l (a k)}

/-- Definitional set equality for `Papers.«arxiv-2608.04123».pmpLocalDualFeasible`. -/
lemma pmpLocalDualFeasible_def {Ξ X ι Λ κ : Type*} [Fintype ι] [Fintype Λ] (a : κ → Ξ)
    (g : ι → Ξ → ℝ) (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (f : Ξ → X → ℝ) (x : X) :
    pmpLocalDualFeasible a g A ψ f x = {d | (∀ t, 0 ≤ d.2.1 t) ∧ (∀ l, 0 ≤ d.2.2 l) ∧
      ∀ k, f (a k) x ≤ d.1 + ∑ t, d.2.1 t * g t (a k) +
        ∑ l, d.2.2 l * (A l).indicator 1 (a k) * ψ l (a k)} := rfl

/-- Membership characterization for `Papers.«arxiv-2608.04123».pmpLocalDualFeasible`. -/
@[simp, grind =] lemma mem_pmpLocalDualFeasible_iff {Ξ X ι Λ κ : Type*} [Fintype ι] [Fintype Λ]
    {a : κ → Ξ} {g : ι → Ξ → ℝ} {A : Λ → Set Ξ} {ψ : Λ → Ξ → ℝ} {f : Ξ → X → ℝ} {x : X}
    {d : ℝ × (ι → ℝ) × (Λ → ℝ)} :
    d ∈ pmpLocalDualFeasible a g A ψ f x ↔ (∀ t, 0 ≤ d.2.1 t) ∧ (∀ l, 0 ≤ d.2.2 l) ∧
      ∀ k, f (a k) x ≤ d.1 + ∑ t, d.2.1 t * g t (a k) +
        ∑ l, d.2.2 l * (A l).indicator 1 (a k) * ψ l (a k) := .rfl

/-- Dual objective `α + ∑ t, β t * γ t + ∑ l, τ l * φ l` of `PMP-Local-DRO`. -/
def pmpLocalDualObj {ι Λ : Type*} [Fintype ι] [Fintype Λ] (γ : ι → ℝ) (φ : Λ → ℝ)
    (d : ℝ × (ι → ℝ) × (Λ → ℝ)) : ℝ := d.1 + ∑ t, d.2.1 t * γ t + ∑ l, d.2.2 l * φ l

/-- Definitional formula for `Papers.«arxiv-2608.04123».pmpLocalDualObj`. -/
lemma pmpLocalDualObj_def {ι Λ : Type*} [Fintype ι] [Fintype Λ] (γ : ι → ℝ) (φ : Λ → ℝ) :
    pmpLocalDualObj γ φ = fun d ↦ d.1 + ∑ t, d.2.1 t * γ t + ∑ l, d.2.2 l * φ l := rfl

/-- Evaluation formula for `Papers.«arxiv-2608.04123».pmpLocalDualObj`. -/
@[simp, grind =] lemma pmpLocalDualObj_apply {ι Λ : Type*} [Fintype ι] [Fintype Λ]
    (γ : ι → ℝ) (φ : Λ → ℝ) (d : ℝ × (ι → ℝ) × (Λ → ℝ)) :
    pmpLocalDualObj γ φ d = d.1 + ∑ t, d.2.1 t * γ t + ∑ l, d.2.2 l * φ l := rfl

/-- Optimal dual value of `PMP-Local-DRO`. -/
noncomputable def pmpLocalDualOptVal {Ξ X ι Λ κ : Type*} [Fintype ι] [Fintype Λ] (a : κ → Ξ)
    (g : ι → Ξ → ℝ) (γ : ι → ℝ) (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (φ : Λ → ℝ)
    (f : Ξ → X → ℝ) (x : X) : ℝ :=
  sInf (pmpLocalDualObj γ φ '' pmpLocalDualFeasible a g A ψ f x)

/-- Definitional formula for `Papers.«arxiv-2608.04123».pmpLocalDualOptVal`. -/
lemma pmpLocalDualOptVal_def {Ξ X ι Λ κ : Type*} [Fintype ι] [Fintype Λ] (a : κ → Ξ)
    (g : ι → Ξ → ℝ) (γ : ι → ℝ) (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (φ : Λ → ℝ)
    (f : Ξ → X → ℝ) (x : X) :
    pmpLocalDualOptVal a g γ A ψ φ f x =
      sInf (pmpLocalDualObj γ φ '' pmpLocalDualFeasible a g A ψ f x) := rfl

/-- Weak LP duality for `PMP-Local-DRO`. -/
theorem pmpLocal_weak_duality {Ξ X ι Λ κ : Type*} [Fintype ι] [Fintype Λ] [Fintype κ]
    {a : κ → Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} {A : Λ → Set Ξ} {ψ : Λ → Ξ → ℝ} {φ : Λ → ℝ}
    {f : Ξ → X → ℝ} {x : X} {P : κ → ℝ} {d : ℝ × (ι → ℝ) × (Λ → ℝ)}
    (hP : P ∈ pmpLocalFeasible a g γ A ψ φ) (hd : d ∈ pmpLocalDualFeasible a g A ψ f x) :
    pmpLocalObj a f x P ≤ pmpLocalDualObj γ φ d := by
  obtain ⟨hP_nn, hP_sum, hP_g, hP_loc⟩ := mem_pmpLocalFeasible_iff.mp hP
  obtain ⟨hβ, hτ, hcol⟩ := mem_pmpLocalDualFeasible_iff.mp hd
  calc pmpLocalObj a f x P
      ≤ ∑ k, P k * (d.1 + ∑ t, d.2.1 t * g t (a k) +
          ∑ l, d.2.2 l * (A l).indicator 1 (a k) * ψ l (a k)) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hcol k) (hP_nn k)
    _ = (∑ k, P k) * d.1 + (∑ t, d.2.1 t * ∑ k, P k * g t (a k)) +
          ∑ l, d.2.2 l * ∑ k, P k * (A l).indicator 1 (a k) * ψ l (a k) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
        congr 1
        · congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ pmpLocalDualObj γ φ d := by
        rw [hP_sum, one_mul, pmpLocalDualObj_apply]
        have h1 : ∑ t, d.2.1 t * ∑ k, P k * g t (a k) ≤ ∑ t, d.2.1 t * γ t :=
          Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hP_g t) (hβ t)
        have h2 : ∑ l, d.2.2 l * ∑ k, P k * (A l).indicator 1 (a k) * ψ l (a k) ≤
            ∑ l, d.2.2 l * φ l :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hP_loc l) (hτ l)
        linarith

/-- **Finite LP strong duality and primal attainment for `PMP-Local-DRO`** (via
`Optimization.simplexLPOptVal_eq_simplexLPDualOptVal`, `main.tex`, lines 2097, 2173). -/
theorem pmpLocal_strong_duality {Ξ X ι Λ κ : Type*} [Fintype ι] [Fintype Λ] [Fintype κ]
    {a : κ → Ξ} {g : ι → Ξ → ℝ} {γ : ι → ℝ} {A : Λ → Set Ξ} {ψ : Λ → Ξ → ℝ} {φ : Λ → ℝ}
    {f : Ξ → X → ℝ} {x : X} (hfeas : (pmpLocalFeasible a g γ A ψ φ).Nonempty) :
    (∃ P ∈ pmpLocalFeasible a g γ A ψ φ,
        IsMaxOn (pmpLocalObj a f x) (pmpLocalFeasible a g γ A ψ φ) P) ∧
      pmpLocalOptVal a g γ A ψ φ f x = pmpLocalDualOptVal a g γ A ψ φ f x := by
  let eK := Fintype.equivFin κ
  let eJ := Fintype.equivFin (ι ⊕ Λ)
  let M : Fin (Fintype.card (ι ⊕ Λ)) → Fin (Fintype.card κ) → ℝ :=
    fun j i ↦ Sum.elim g (localMomentFn A ψ) (eJ.symm j) (a (eK.symm i))
  let rhs : Fin (Fintype.card (ι ⊕ Λ)) → ℝ := fun j ↦ Sum.elim γ φ (eJ.symm j)
  let c : Fin (Fintype.card κ) → ℝ := fun i ↦ f (a (eK.symm i)) x
  have hrowG : ∀ (P : κ → ℝ) (t : ι),
      ∑ i, M (eJ (.inl t)) i * P (eK.symm i) = ∑ k, P k * g t (a k) := fun P t ↦ by
    simpa [M, mul_comm] using eK.symm.sum_comp fun k ↦ g t (a k) * P k
  have hrowL : ∀ (P : κ → ℝ) (l : Λ),
      ∑ i, M (eJ (.inr l)) i * P (eK.symm i) =
        ∑ k, P k * (A l).indicator 1 (a k) * ψ l (a k) := fun P l ↦ by
    calc ∑ i, M (eJ (.inr l)) i * P (eK.symm i)
        = ∑ k, localMomentFn A ψ l (a k) * P k := by
            simpa [M] using eK.symm.sum_comp fun k ↦ localMomentFn A ψ l (a k) * P k
      _ = ∑ k, P k * (A l).indicator 1 (a k) * ψ l (a k) := Finset.sum_congr rfl fun k _ ↦ by
            rw [← indicator_one_mul_eq_localMomentFn]; ring
  have hP_iff : ∀ P : κ → ℝ,
      P ∈ pmpLocalFeasible a g γ A ψ φ ↔ (P ∘ eK.symm) ∈ Optimization.simplexLPFeasible M rhs := by
    intro P; rw [mem_pmpLocalFeasible_iff, Optimization.mem_simplexLPFeasible_iff,
      Optimization.mem_probSimplex_iff]
    refine ⟨fun ⟨hnn, hs, hg, hl⟩ ↦ ⟨⟨fun i ↦ hnn _, (eK.symm.sum_comp P).trans hs⟩, fun j ↦ ?_⟩,
      fun ⟨⟨hnn, hs⟩, hM⟩ ↦ ⟨fun k ↦ by simpa using hnn (eK k), (eK.symm.sum_comp P).symm.trans hs,
        fun t ↦ by simpa [rhs, hrowG] using hM (eJ (.inl t)),
        fun l ↦ by simpa [rhs, hrowL] using hM (eJ (.inr l))⟩⟩
    obtain ⟨u, rfl⟩ := eJ.surjective j
    rcases u with t | l
    · simpa [rhs, hrowG] using hg t
    · simpa [rhs, hrowL] using hl l
  have hP_obj : ∀ P : κ → ℝ, pmpLocalObj a f x P = ∑ i, (P ∘ eK.symm) i * c i := fun P ↦
    (eK.symm.sum_comp fun k ↦ P k * f (a k) x).symm
  have hfeas_lp : (Optimization.simplexLPFeasible M rhs).Nonempty :=
    let ⟨P, hP⟩ := hfeas; ⟨P ∘ eK.symm, (hP_iff P).mp hP⟩
  obtain ⟨mStar, hmStar, hmaxStar⟩ := Optimization.exists_isMaxOn_simplexLP c M rhs hfeas_lp
  have hcomp : (mStar ∘ eK) ∘ eK.symm = mStar := by ext i; simp
  have hPStar : (mStar ∘ eK) ∈ pmpLocalFeasible a g γ A ψ φ := by
    rw [hP_iff, hcomp]; exact hmStar
  have hmaxP : IsMaxOn (pmpLocalObj a f x) (pmpLocalFeasible a g γ A ψ φ) (mStar ∘ eK) := by
    intro P hP; change pmpLocalObj a f x P ≤ pmpLocalObj a f x (mStar ∘ eK)
    rw [hP_obj, hP_obj, hcomp]; exact hmaxStar ((hP_iff P).mp hP)
  have himgP : pmpLocalObj a f x '' pmpLocalFeasible a g γ A ψ φ =
      (fun m ↦ ∑ i, m i * c i) '' Optimization.simplexLPFeasible M rhs := by
    ext v; refine ⟨fun ⟨P, hP, hv⟩ ↦ ⟨P ∘ eK.symm, (hP_iff P).mp hP, (hP_obj P).symm.trans hv⟩,
      fun ⟨m, hm, hv⟩ ↦ ⟨m ∘ eK, (hP_iff _).mpr (by convert hm using 1; ext i; simp), ?_⟩⟩
    rw [hP_obj]; convert hv using 1; congr 1; ext i; simp
  have himgD : pmpLocalDualObj γ φ '' pmpLocalDualFeasible a g A ψ f x =
      (fun p : ℝ × (Fin (Fintype.card (ι ⊕ Λ)) → ℝ) ↦ p.1 + ∑ j, p.2 j * rhs j) ''
        Optimization.simplexLPDualFeasible c M := by
    ext v; constructor
    · rintro ⟨⟨α, β, τ⟩, ⟨hβ, hτ, hcol⟩, rfl⟩
      let lam : Fin (Fintype.card (ι ⊕ Λ)) → ℝ := fun j ↦ Sum.elim β τ (eJ.symm j)
      refine ⟨(α, lam), ⟨fun j ↦ ?_, fun i ↦ ?_⟩, ?_⟩
      · rcases h : eJ.symm j with t | l <;> simp [lam, h, hβ, hτ]
      · have hsum : ∑ j, lam j * M j i = (∑ t, β t * g t (a (eK.symm i))) +
            ∑ l, τ l * (A l).indicator 1 (a (eK.symm i)) * ψ l (a (eK.symm i)) := by
          rw [eJ.symm.sum_comp (fun u ↦ Sum.elim β τ u * Sum.elim g (localMomentFn A ψ) u
            (a (eK.symm i))), Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr]
          congr 1; exact Finset.sum_congr rfl fun l _ ↦ by
            rw [← indicator_one_mul_eq_localMomentFn]; ring
        dsimp only [c]; rw [hsum]; linarith [hcol (eK.symm i)]
      · have hsum : ∑ j, lam j * rhs j = (∑ t, β t * γ t) + ∑ l, τ l * φ l := by
          rw [eJ.symm.sum_comp (fun u ↦ Sum.elim β τ u * Sum.elim γ φ u), Fintype.sum_sum_type]
          simp
        dsimp only; rw [pmpLocalDualObj_apply, hsum]; ring
    · rintro ⟨⟨α, lam⟩, ⟨hlam, hcol⟩, rfl⟩
      let β : ι → ℝ := fun t ↦ lam (eJ (.inl t))
      let τ : Λ → ℝ := fun l ↦ lam (eJ (.inr l))
      refine ⟨(α, β, τ), ⟨fun t ↦ hlam _, fun l ↦ hlam _, fun k ↦ ?_⟩, ?_⟩
      · have hk := hcol (eK k)
        have hsum : ∑ j, lam j * M j (eK k) =
            (∑ t, β t * g t (a k)) + ∑ l, τ l * (A l).indicator 1 (a k) * ψ l (a k) := by
          rw [← eJ.sum_comp (fun j ↦ lam j * M j (eK k)), Fintype.sum_sum_type]
          simp only [M, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
          congr 1; exact Finset.sum_congr rfl fun l _ ↦ by
            rw [← indicator_one_mul_eq_localMomentFn]; ring
        dsimp only [c] at hk; rw [Equiv.symm_apply_apply, hsum] at hk; linarith
      · have hsum : ∑ j, lam j * rhs j = (∑ t, β t * γ t) + ∑ l, τ l * φ l := by
          rw [← eJ.sum_comp (fun j ↦ lam j * rhs j), Fintype.sum_sum_type]
          simp [rhs, β, τ]
        dsimp only; rw [pmpLocalDualObj_apply, hsum]; ring
  refine ⟨⟨mStar ∘ eK, hPStar, hmaxP⟩, ?_⟩
  rw [pmpLocalOptVal_def, pmpLocalDualOptVal_def, himgP, himgD]
  exact Optimization.simplexLPOptVal_eq_simplexLPDualOptVal c M rhs hfeas_lp

/-- Feasible set of `PSP-Local-DRO` (`\eqref{Local-PricingSubProblem}`, lines 2165–2169). -/
noncomputable def pspLocalFeasible {Ξ Λ : Type*} (𝒜 : Set Ξ) (A : Λ → Set Ξ) :
    Set (Ξ × (Λ → ℝ)) :=
  {p | p.1 ∈ 𝒜 ∧ (∀ l, p.2 l = (A l).indicator 1 p.1) ∧ ∀ l, p.2 l = 0 ∨ p.2 l = 1}

/-- Definitional set equality for `Papers.«arxiv-2608.04123».pspLocalFeasible`. -/
lemma pspLocalFeasible_def {Ξ Λ : Type*} (𝒜 : Set Ξ) (A : Λ → Set Ξ) :
    pspLocalFeasible 𝒜 A =
      {p | p.1 ∈ 𝒜 ∧ (∀ l, p.2 l = (A l).indicator 1 p.1) ∧ ∀ l, p.2 l = 0 ∨ p.2 l = 1} := rfl

/-- Membership characterization for `Papers.«arxiv-2608.04123».pspLocalFeasible`. -/
@[simp, grind =] lemma mem_pspLocalFeasible_iff {Ξ Λ : Type*} {𝒜 : Set Ξ} {A : Λ → Set Ξ}
    {p : Ξ × (Λ → ℝ)} :
    p ∈ pspLocalFeasible 𝒜 A ↔
      p.1 ∈ 𝒜 ∧ (∀ l, p.2 l = (A l).indicator 1 p.1) ∧ ∀ l, p.2 l = 0 ∨ p.2 l = 1 := .rfl

/-- Reduced-cost objective of `PSP-Local-DRO` (`\eqref{Local-PricingSubProblem}`). -/
def pspLocalReducedCost {Ξ X ι Λ : Type*} [Fintype ι] [Fintype Λ] (f : Ξ → X → ℝ) (x : X)
    (g : ι → Ξ → ℝ) (ψ : Λ → Ξ → ℝ) (α : ℝ) (β : ι → ℝ) (τ : Λ → ℝ) (a : Ξ) (z : Λ → ℝ) : ℝ :=
  f a x - α - ∑ t, β t * g t a - ∑ l, τ l * z l * ψ l a

/-- Definitional formula for `Papers.«arxiv-2608.04123».pspLocalReducedCost`. -/
lemma pspLocalReducedCost_def {Ξ X ι Λ : Type*} [Fintype ι] [Fintype Λ] (f : Ξ → X → ℝ) (x : X)
    (g : ι → Ξ → ℝ) (ψ : Λ → Ξ → ℝ) (α : ℝ) (β : ι → ℝ) (τ : Λ → ℝ) (a : Ξ) (z : Λ → ℝ) :
    pspLocalReducedCost f x g ψ α β τ a z =
      f a x - α - ∑ t, β t * g t a - ∑ l, τ l * z l * ψ l a := rfl

/-- Evaluation formula for `Papers.«arxiv-2608.04123».pspLocalReducedCost`. -/
@[simp, grind =] lemma pspLocalReducedCost_apply {Ξ X ι Λ : Type*} [Fintype ι] [Fintype Λ]
    (f : Ξ → X → ℝ) (x : X) (g : ι → Ξ → ℝ) (ψ : Λ → Ξ → ℝ) (α : ℝ) (β : ι → ℝ) (τ : Λ → ℝ)
    (a : Ξ) (z : Λ → ℝ) :
    pspLocalReducedCost f x g ψ α β τ a z =
      f a x - α - ∑ t, β t * g t a - ∑ l, τ l * z l * ψ l a := rfl

/-- Optimal objective value `π*(x*, α*, β*, τ*)` of `PSP-Local-DRO`. -/
noncomputable def pspLocalOptVal {Ξ X ι Λ : Type*} [Fintype ι] [Fintype Λ] (𝒜 : Set Ξ)
    (g : ι → Ξ → ℝ) (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (f : Ξ → X → ℝ) (x : X)
    (α : ℝ) (β : ι → ℝ) (τ : Λ → ℝ) : ℝ :=
  sSup ((fun p : Ξ × (Λ → ℝ) ↦ pspLocalReducedCost f x g ψ α β τ p.1 p.2) '' pspLocalFeasible 𝒜 A)

/-- Definitional formula for `Papers.«arxiv-2608.04123».pspLocalOptVal`. -/
lemma pspLocalOptVal_def {Ξ X ι Λ : Type*} [Fintype ι] [Fintype Λ] (𝒜 : Set Ξ)
    (g : ι → Ξ → ℝ) (A : Λ → Set Ξ) (ψ : Λ → Ξ → ℝ) (f : Ξ → X → ℝ) (x : X)
    (α : ℝ) (β : ι → ℝ) (τ : Λ → ℝ) :
    pspLocalOptVal 𝒜 g A ψ f x α β τ =
      sSup ((fun p : Ξ × (Λ → ℝ) ↦ pspLocalReducedCost f x g ψ α β τ p.1 p.2) ''
        pspLocalFeasible 𝒜 A) := rfl

/-- **PMP-Local-DRO / PSP-Local-DRO Oracle 2 value certificate (`main.tex`, lines 2173–2174)**:
for a feasible `PMP-Local-DRO` on finite pool `a : κ → Ξ` in `𝒜` with optimal dual `(α, β, τ)` and
exact `PSP-Local-DRO` value `π* = pspLocalOptVal 𝒜 g A ψ f x α β τ`, the worst-case local
expectation `Ω*` is finite (`BddAbove`) and satisfies `ω* ≤ Ω* ≤ ω* + π*`. -/
theorem pmp_psp_localDro_bounds {Ξ X ι Λ κ : Type*} [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ] [Fintype ι] [Fintype Λ] [Fintype κ] {𝒜 : Set Ξ} {a : κ → Ξ}
    {g : ι → Ξ → ℝ} {γ : ι → ℝ} {A : Λ → Set Ξ} {ψ : Λ → Ξ → ℝ} {φ : Λ → ℝ}
    {f : Ξ → X → ℝ} {x : X} {α : ℝ} {β : ι → ℝ} {τ : Λ → ℝ}
    (ha : ∀ k, a k ∈ 𝒜) (hfeas : (pmpLocalFeasible a g γ A ψ φ).Nonempty)
    (hdual : (α, β, τ) ∈ pmpLocalDualFeasible a g A ψ f x)
    (hdual_opt : IsMinOn (pmpLocalDualObj γ φ) (pmpLocalDualFeasible a g A ψ f x) (α, β, τ))
    (hbdd_psp : BddAbove ((fun p : Ξ × (Λ → ℝ) ↦ pspLocalReducedCost f x g ψ α β τ p.1 p.2) ''
      pspLocalFeasible 𝒜 A))
    (hf_int : ∀ μ ∈ localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ,
      Integrable (fun ξ ↦ f ξ x) μ) :
    BddAbove ((fun μ ↦ ∫ ξ, f ξ x ∂μ) ''
      localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ) ∧
    pmpLocalOptVal a g γ A ψ φ f x ≤
      sSup ((fun μ ↦ ∫ ξ, f ξ x ∂μ) ''
        localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ) ∧
    sSup ((fun μ ↦ ∫ ξ, f ξ x ∂μ) ''
        localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ) ≤
      pmpLocalOptVal a g γ A ψ φ f x + pspLocalOptVal 𝒜 g A ψ f x α β τ := by
  obtain ⟨⟨PStar, hPStar, hmaxP⟩, hstrong⟩ := pmpLocal_strong_duality (f := f) (x := x) hfeas
  have hω_eq_P : pmpLocalOptVal a g γ A ψ φ f x = pmpLocalObj a f x PStar := by
    rw [pmpLocalOptVal_def]
    have hbddP : BddAbove (pmpLocalObj a f x '' pmpLocalFeasible a g γ A ψ φ) :=
      ⟨pmpLocalObj a f x PStar, forall_mem_image.mpr fun _ hP ↦ hmaxP hP⟩
    exact le_antisymm
      (csSup_le ⟨_, ⟨PStar, hPStar, rfl⟩⟩ (forall_mem_image.mpr fun _ hP ↦ hmaxP hP))
      (le_csSup hbddP ⟨PStar, hPStar, rfl⟩)
  have hdual_val : pmpLocalDualOptVal a g γ A ψ φ f x = pmpLocalDualObj γ φ (α, β, τ) := by
    rw [pmpLocalDualOptVal_def]
    have hbddD : BddBelow (pmpLocalDualObj γ φ '' pmpLocalDualFeasible a g A ψ f x) :=
      ⟨pmpLocalDualObj γ φ (α, β, τ), forall_mem_image.mpr fun _ hd ↦ hdual_opt hd⟩
    exact le_antisymm (csInf_le hbddD ⟨(α, β, τ), hdual, rfl⟩)
      (le_csInf ⟨_, ⟨(α, β, τ), hdual, rfl⟩⟩ (forall_mem_image.mpr fun _ hd ↦ hdual_opt hd))
  have hω_eq_D : pmpLocalOptVal a g γ A ψ φ f x = α + ∑ t, β t * γ t + ∑ l, τ l * φ l :=
    hstrong.trans hdual_val
  have hwStar : MeasureTheory.IsWeightVec PStar :=
    (MeasureTheory.isWeightVec_iff PStar).mpr ⟨hPStar.1, hPStar.2.1⟩
  have hμStar_mem : MeasureTheory.finiteProbMeasure a PStar ∈
      localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ := by
    rw [localInfoAmbiguitySet_momentAmbiguitySet_eq,
      Optimization.finiteProbMeasure_mem_momentAmbiguitySet_iff ha hwStar]
    rintro (t | l)
    · exact hPStar.2.2.1 t
    · simpa only [Sum.elim_inr, mul_assoc, ← indicator_one_mul_eq_localMomentFn] using
        hPStar.2.2.2 l
  set πStar : ℝ := pspLocalOptVal 𝒜 g A ψ f x α β τ
  have hpt : ∀ ξ ∈ 𝒜,
      f ξ x ≤ (α + πStar) + (∑ t, β t * g t ξ) + ∑ l, τ l * localMomentFn A ψ l ξ := by
    intro ξ hξ
    let zξ : Λ → ℝ := fun l ↦ (A l).indicator 1 ξ
    have hzξ : (ξ, zξ) ∈ pspLocalFeasible 𝒜 A := ⟨hξ, fun _ ↦ rfl, fun l ↦ by
      by_cases h : ξ ∈ A l; exacts [.inr (by simp [zξ, h]), .inl (by simp [zξ, h])]⟩
    have hrc : pspLocalReducedCost f x g ψ α β τ ξ zξ ≤ πStar :=
      le_csSup hbdd_psp ⟨(ξ, zξ), hzξ, rfl⟩
    have hsum_q : ∑ l, τ l * zξ l * ψ l ξ = ∑ l, τ l * localMomentFn A ψ l ξ :=
      Finset.sum_congr rfl fun l _ ↦ by rw [mul_assoc, indicator_one_mul_eq_localMomentFn]
    rw [pspLocalReducedCost_apply, hsum_q] at hrc; linarith
  have hupper : ∀ μ ∈ localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ,
      ∫ ξ, f ξ x ∂μ ≤ pmpLocalOptVal a g γ A ψ φ f x + πStar := fun μ hμ ↦
    (integral_le_localDual_of_pointwise hμ (hf_int μ hμ) hdual.1 hdual.2.1 hpt).trans_eq
      (by rw [hω_eq_D]; ring)
  have hbdd : BddAbove ((fun μ ↦ ∫ ξ, f ξ x ∂μ) ''
      localInfoAmbiguitySet (Optimization.momentAmbiguitySet 𝒜 g γ) A ψ φ) :=
    ⟨pmpLocalOptVal a g γ A ψ φ f x + πStar, forall_mem_image.mpr hupper⟩
  refine ⟨hbdd, ?_, csSup_le ⟨_, ⟨MeasureTheory.finiteProbMeasure a PStar, hμStar_mem, rfl⟩⟩
    (forall_mem_image.mpr hupper)⟩
  have hvalP : ∫ ξ, f ξ x ∂MeasureTheory.finiteProbMeasure a PStar =
      pmpLocalOptVal a g γ A ψ φ f x := by
    rw [MeasureTheory.integral_finiteProbMeasure a hwStar.nonneg, hω_eq_P]
    simp [pmpLocalObj, smul_eq_mul]
  exact hvalP ▸ le_csSup hbdd ⟨MeasureTheory.finiteProbMeasure a PStar, hμStar_mem, rfl⟩

end PmpPspLocalDro

end Papers.arxiv_2608_04123
