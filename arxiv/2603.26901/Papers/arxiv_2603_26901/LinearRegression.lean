module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Malandii, Stan Uryasev, "Biased Mean
   Quadrangle and Applications", arXiv:2603.26901 (v1), https://arxiv.org/abs/2603.26901.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.Aumann
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2603_26901.ConditionalQuantile

/-!
# Linear Regression within the Biased Mean Quadrangle

This module formalizes Subsection 4.1 of Malandii and Uryasev (`arXiv:2603.26901v1`),
establishing the Aumann expectation of random sets (Definition 4.1, bridged to
`MeasureTheory.aumannIntegral`), the equivalence of Ordinary Least Squares (OLS) and
Superexpectation (SE) linear regression via random-set subdifferentials (Theorem 4.3), and the
three-regression solution inclusion chain `S_ols ⊆ S_se ⊆ S_qr` together with Equation (4.12)
and atomless/strict-monotonicity quantile uniqueness (Corollary 4.4) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_26901.randomSetExpectation`,
  `Papers.arxiv_2603_26901.aumannIntegral_subset_randomSetExpectation`,
  `Papers.arxiv_2603_26901.randomSetExpectation_eq_aumannIntegral`,
  `Papers.arxiv_2603_26901.randSetSubgradNeg`, `Papers.arxiv_2603_26901.randSetSubgradPos`,
  `Papers.arxiv_2603_26901.seSubdiffCertificate`,
  `Papers.arxiv_2603_26901.zero_mem_seSubdiffCertificate`,
  `Papers.arxiv_2603_26901.seSubdiffCertificate_subset_subdifferential`,
  `Papers.arxiv_2603_26901.se_optimal_via_seSubdiffCertificate`: Definition 4.1 (bridged to
  `MeasureTheory.aumannIntegral`), inclusion of `seSubdiffCertificate` in
  `TauCeti.subdifferential` of the SE objective, and deduction of SE optimality from
  `(0, 0) ∈ seSubdiffCertificate`.
* `ols_and_se_equivalence`: Theorem 4.3, equivalence of OLS and SE linear regression.
* `Papers.arxiv_2603_26901.exists_alpha_Ioo_mem_Icc_of_l1Mean_zero`,
  `Papers.arxiv_2603_26901.three_regressions_chain_at`,
  `Papers.arxiv_2603_26901.three_regressions_chain`,
  `three_regressions_chain_of_noAtoms`: Corollary 4.4, unconditional existence of `α* ∈ (0, 1)`,
  Equation (4.12)
  for `f*` and every `f ∈ S_se`, chain of optimal solution sets `S_ols ⊆ S_se ⊆ S_qr`, and
  singleton-level uniqueness / strict-monotonicity equality when the residual law is atomless.

## Source correspondence

* Definition 4.1 (`main.tex:1032-1034`): `randomSetExpectation`,
  `randomSetExpectation_eq_aumannIntegral`.
* Theorem 4.3 (`\label{th: equiv of ols and bmr}`, `main.tex:1036-1117`):
  `ols_and_se_equivalence`, `zero_mem_seSubdiffCertificate`,
  `seSubdiffCertificate_subset_subdifferential`, `se_optimal_via_seSubdiffCertificate`.
* Corollary 4.4 (`\label{cor:three regressions}`, `main.tex:1119-1133`, eqs. (4.12)–(4.13)):
  `exists_alpha_Ioo_mem_Icc_of_l1Mean_zero`, `three_regressions_chain_at`,
  `three_regressions_chain`, `three_regressions_chain_of_noAtoms`.

## Formalization notes

* Corollary 4.4 (`main.tex:1124`) states that a continuous joint distribution of `(Y, X)` turns
  the inclusion `0 ∈ VaR_α(Z_{f*})` into equality; this fails if the density of `Z_{f*}` vanishes
  on a neighborhood of `0` (creating a flat CDF plateau around `0`), requiring strict monotonicity
  of `cdf (P.map Z_{f*})` on its `(0, 1)`-locus (`three_regressions_chain_of_noAtoms`). See
  `Papers/arxiv_2603_26901/README.md` (`## Formalization Notes`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2603_26901

/-! ### Random Set Expectation, Theorem 4.3, and Corollary 4.4 -/

section LinearRegression

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-- **Definition 4.1 (Expectation of a Random Set)** (`main.tex:1032-1034`):
The Aumann expectation `𝔼[S]` of a set-valued map `S : Ω → Set E`, consisting of expectations
`∫ ω, v ω ∂P` of integrable selectors `v` with `v ω ∈ S ω` almost surely (matching
`MeasureTheory.aumannIntegral P S` whenever `S ω` is nonempty on `Ω`). -/
def randomSetExpectation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Ω → Set E) : Set E :=
  {m : E | ∃ v : Ω → E, Integrable v P ∧ (∀ᵐ ω ∂P, v ω ∈ S ω) ∧ ∫ ω, v ω ∂P = m}

/-- Membership characterization for `randomSetExpectation`. -/
@[simp, grind =] lemma mem_randomSetExpectation_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Ω → Set E} {m : E} :
    m ∈ randomSetExpectation P S ↔
      ∃ v : Ω → E, Integrable v P ∧ (∀ᵐ ω ∂P, v ω ∈ S ω) ∧ ∫ ω, v ω ∂P = m := Iff.rfl

/-- Every `MeasureTheory.aumannIntegral` element belongs to `randomSetExpectation`. -/
theorem aumannIntegral_subset_randomSetExpectation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Ω → Set E) :
    MeasureTheory.aumannIntegral P S ⊆ randomSetExpectation P S := by
  rintro m ⟨v, ⟨hv_int, hv_mem⟩, rfl⟩
  exact ⟨v, hv_int, Filter.Eventually.of_forall hv_mem, rfl⟩

/-- When `S ω` is nonempty for all `ω`, `randomSetExpectation P S` equals the canonical
`MeasureTheory.aumannIntegral P S`. -/
theorem randomSetExpectation_eq_aumannIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Ω → Set E) (hne : ∀ ω : Ω, (S ω).Nonempty) :
    randomSetExpectation P S = MeasureTheory.aumannIntegral P S := by
  refine subset_antisymm ?_ (aumannIntegral_subset_randomSetExpectation P S)
  rintro m ⟨v, hv_int, hv_ae, rfl⟩
  classical
  let v' : Ω → E := fun ω ↦ if v ω ∈ S ω then v ω else (hne ω).some
  have hv'_ae : v' =ᵐ[P] v := by
    filter_upwards [hv_ae] with ω hω
    dsimp only [v']
    simp [hω]
  refine ⟨v', ⟨hv_int.congr hv'_ae.symm, fun ω ↦ ?_⟩, integral_congr_ae hv'_ae⟩
  dsimp only [v']
  split_ifs with hω
  · exact hω
  · exact (hne ω).some_mem

lemma zero_mem_randomSetExpectation_of_zero_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Ω → Set E} (h0 : ∀ᵐ ω ∂P, (0 : E) ∈ S ω) :
    (0 : E) ∈ randomSetExpectation P S :=
  ⟨fun _ ↦ 0, integrable_zero Ω E P, h0, integral_zero Ω E⟩

/-- Random subdifferential set `C_-(X) = conv(-(1, X), (0, 0))` in `ℝ × (Fin d → ℝ)`
(`main.tex:1102`). -/
def randSetSubgradNeg {d : ℕ} (Xvec : Ω → (Fin d → ℝ)) (ω : Ω) :
    Set (ℝ × (Fin d → ℝ)) :=
  convexHull ℝ {(-(1 : ℝ), -(Xvec ω)), (0, 0)}

/-- Random subdifferential set `C_+(X) = conv((1, X), (0, 0))` in `ℝ × (Fin d → ℝ)`
(`main.tex:1102`). -/
def randSetSubgradPos {d : ℕ} (Xvec : Ω → (Fin d → ℝ)) (ω : Ω) :
    Set (ℝ × (Fin d → ℝ)) :=
  convexHull ℝ {((1 : ℝ), Xvec ω), (0, 0)}

/-- Subdifferential certificate set `H(ε)` (`main.tex:1103`) under independence of `ε` and `X`:
`conv(-ν_+ (1, 𝔼[X]) + κ 𝔼[C_-(X)], ν_- (1, 𝔼[X]) + κ 𝔼[C_+(X)])`, using the canonical
`MeasureTheory.aumannIntegral`. -/
noncomputable def seSubdiffCertificate {d : ℕ} (Xvec : Ω → (Fin d → ℝ))
    (ε : Lp ℝ 1 P) : Set (ℝ × (Fin d → ℝ)) :=
  let νPlus := P.real {ω | 0 < ε ω}
  let νMinus := P.real {ω | ε ω < 0}
  let κ := P.real {ω | ε ω = 0}
  let mX : ℝ × (Fin d → ℝ) := (1, fun j ↦ ∫ ω, Xvec ω j ∂P)
  convexHull ℝ
    (({-(νPlus • mX) + κ • w | w ∈ MeasureTheory.aumannIntegral P (randSetSubgradNeg Xvec)}) ∪
     ({νMinus • mX + κ • w | w ∈ MeasureTheory.aumannIntegral P (randSetSubgradPos Xvec)}))

/-- First-order subdifferential / random-set optimality certificate `(0, 0) ∈ H(ε)`
(`main.tex:1112-1114`). -/
theorem zero_mem_seSubdiffCertificate {d : ℕ} (Xvec : Ω → (Fin d → ℝ)) (ε : Lp ℝ 1 P) :
    ((0 : ℝ), (0 : Fin d → ℝ)) ∈ seSubdiffCertificate P Xvec ε := by
  dsimp only [seSubdiffCertificate]
  set νPlus := P.real {ω | 0 < ε ω}
  set νMinus := P.real {ω | ε ω < 0}
  set κ := P.real {ω | ε ω = 0}
  set mX : ℝ × (Fin d → ℝ) := (1, fun j ↦ ∫ ω, Xvec ω j ∂P)
  have h0_neg : ((0 : ℝ), (0 : Fin d → ℝ)) ∈
      MeasureTheory.aumannIntegral P (randSetSubgradNeg Xvec) :=
    ⟨fun _ ↦ 0, ⟨integrable_zero Ω _ P, fun ω ↦ subset_convexHull ℝ _ (Or.inr rfl)⟩,
      integral_zero Ω _⟩
  have h0_pos : ((0 : ℝ), (0 : Fin d → ℝ)) ∈
      MeasureTheory.aumannIntegral P (randSetSubgradPos Xvec) :=
    ⟨fun _ ↦ 0, ⟨integrable_zero Ω _ P, fun ω ↦ subset_convexHull ℝ _ (Or.inr rfl)⟩,
      integral_zero Ω _⟩
  have hp1 : -(νPlus • mX) ∈
      {-(νPlus • mX) + κ • w | w ∈ MeasureTheory.aumannIntegral P (randSetSubgradNeg Xvec)} ∪
      {νMinus • mX + κ • w | w ∈ MeasureTheory.aumannIntegral P (randSetSubgradPos Xvec)} :=
    Or.inl ⟨0, h0_neg, by simp⟩
  have hp2 : νMinus • mX ∈
      {-(νPlus • mX) + κ • w | w ∈ MeasureTheory.aumannIntegral P (randSetSubgradNeg Xvec)} ∪
      {νMinus • mX + κ • w | w ∈ MeasureTheory.aumannIntegral P (randSetSubgradPos Xvec)} :=
    Or.inr ⟨0, h0_pos, by simp⟩
  have hνPlus_nonneg : 0 ≤ νPlus := measureReal_nonneg
  have hνMinus_nonneg : 0 ≤ νMinus := measureReal_nonneg
  rcases eq_or_lt_of_le (add_nonneg hνPlus_nonneg hνMinus_nonneg) with hsum0 | hsum_pos
  · have hνPlus0 : νPlus = 0 := by linarith
    have hzero_eq : -(νPlus • mX) = ((0 : ℝ), (0 : Fin d → ℝ)) := by
      rw [hνPlus0, zero_smul, neg_zero]; rfl
    rw [← hzero_eq]; exact subset_convexHull ℝ _ hp1
  · let θ₁ := νMinus / (νPlus + νMinus)
    let θ₂ := νPlus / (νPlus + νMinus)
    have hθ₁ : 0 ≤ θ₁ := div_nonneg hνMinus_nonneg hsum_pos.le
    have hθ₂ : 0 ≤ θ₂ := div_nonneg hνPlus_nonneg hsum_pos.le
    have hθ_sum : θ₁ + θ₂ = 1 := by dsimp only [θ₁, θ₂]; field_simp [hsum_pos.ne']; ring
    have hcomb : θ₁ • (-(νPlus • mX)) + θ₂ • (νMinus • mX) = ((0 : ℝ), (0 : Fin d → ℝ)) := by
      rw [smul_neg, ← neg_smul, smul_smul, smul_smul, ← add_smul]
      have hcoeff : -θ₁ * νPlus + θ₂ * νMinus = 0 := by
        dsimp only [θ₁, θ₂]; field_simp [hsum_pos.ne']; ring
      rw [hcoeff, zero_smul]; rfl
    rw [← hcomb]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ hp1) (subset_convexHull ℝ _ hp2)
      hθ₁ hθ₂ hθ_sum

/-- Canonical bilinear pairing `(c₀, c) ↦ c₀ q₀ + ∑ j, c_j q_j` on the affine parameter space
`ℝ × (Fin d → ℝ)`. -/
noncomputable def affineParamBilin (d : ℕ) :
    (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q ↦ p.1 * q.1 + ∑ j : Fin d, p.2 j * q.2 j)
    (fun p₁ p₂ q ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]; ring)
    (fun r p q ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      have h : ∑ x : Fin d, (r * p.2 x) * q.2 x = r * ∑ x : Fin d, p.2 x * q.2 x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h]; ring)
    (fun p q₁ q₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]; ring)
    (fun r p q ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      have h : ∑ x : Fin d, p.2 x * (r * q.2 x) = r * ∑ x : Fin d, p.2 x * q.2 x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h]; ring)

private lemma integrable_linear_comb [IsFiniteMeasure P] {d : ℕ} {Xvec : Ω → (Fin d → ℝ)}
    (hX : ∀ j : Fin d, MemLp (fun ω ↦ Xvec ω j) 1 P) (b₀ : ℝ) (b : Fin d → ℝ) :
    Integrable (fun ω ↦ b₀ + ∑ j : Fin d, b j * Xvec ω j) P := by
  have h := memLp_one_iff_integrable.mp (memLp_affineFn P hX b₀ b)
  simpa only [affineFn_apply] using h

private lemma indepFun_linear_comb {d : ℕ} {ε : Lp ℝ 1 P} {Xvec : Ω → (Fin d → ℝ)}
    (hindep : ProbabilityTheory.IndepFun ε Xvec P) (b₀ : ℝ) (b : Fin d → ℝ) :
    ProbabilityTheory.IndepFun ε (fun ω ↦ b₀ + ∑ j : Fin d, b j * Xvec ω j) P := by
  have hmeas : Measurable (fun u : Fin d → ℝ ↦ b₀ + ∑ j : Fin d, b j * u j) :=
    measurable_const.add
      (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j))
  exact hindep.comp measurable_id hmeas

private lemma integrable_indicator_preimage_mul
    {ε : Lp ℝ 1 P} {T : Set ℝ} (hT : MeasurableSet T)
    {g : Ω → ℝ} (hg : Integrable g P) :
    Integrable (fun ω ↦ ((ε : Ω → ℝ) ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) ω * g ω) P := by
  have heq : (fun ω ↦ ((ε : Ω → ℝ) ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) ω * g ω) =
      ((ε : Ω → ℝ) ⁻¹' T).indicator g := by
    ext ω; by_cases hω : ε ω ∈ T <;> simp [hω]
  rw [heq]
  exact hg.indicator (hT.preimage (L1.measurable_coeFn ε))

private lemma integral_indicator_preimage_mul_eq
    {ε : Lp ℝ 1 P} {T : Set ℝ} (hT : MeasurableSet T)
    {g : Ω → ℝ} (hg : Integrable g P) (hindep : ProbabilityTheory.IndepFun ε g P) :
    ∫ ω, ((ε : Ω → ℝ) ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) ω * g ω ∂P =
      P.real ((ε : Ω → ℝ) ⁻¹' T) * ∫ ω, g ω ∂P := by
  have hpre : MeasurableSet ((ε : Ω → ℝ) ⁻¹' T) := hT.preimage (L1.measurable_coeFn ε)
  have hind : ProbabilityTheory.IndepFun
      (((ε : Ω → ℝ) ⁻¹' T).indicator (fun _ : Ω ↦ (1 : ℝ))) g P := by
    have hcomp : (((ε : Ω → ℝ) ⁻¹' T).indicator (fun _ : Ω ↦ (1 : ℝ))) =
        (T.indicator (fun _ : ℝ ↦ (1 : ℝ))) ∘ (ε : Ω → ℝ) := by
      ext ω; by_cases hω : ε ω ∈ T <;> simp [hω]
    rw [hcomp]
    exact hindep.comp (measurable_const.indicator hT) measurable_id
  have hmeas1 : AEStronglyMeasurable (((ε : Ω → ℝ) ⁻¹' T).indicator (fun _ : Ω ↦ (1 : ℝ))) P :=
    (measurable_const.indicator hpre).aestronglyMeasurable
  rw [hind.integral_fun_mul_eq_mul_integral hmeas1 hg.aestronglyMeasurable,
    integral_indicator_const (1 : ℝ) hpre, smul_eq_mul, mul_one]

omit [MeasurableSpace Ω] in
private lemma randSetSubgradNeg_mem_bound {d : ℕ} {Xvec : Ω → (Fin d → ℝ)} {ω : Ω}
    {v : ℝ × (Fin d → ℝ)} (hv : v ∈ randSetSubgradNeg Xvec ω) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, v = (-t, -(t • Xvec ω)) := by
  have hseg : {(-(1 : ℝ), -(Xvec ω)), (0, 0)} ⊆
      {w : ℝ × (Fin d → ℝ) | ∃ t ∈ Set.Icc (0 : ℝ) 1, w = (-t, -(t • Xvec ω))} := by
    rintro w (rfl | rfl)
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hconv : Convex ℝ
      {w : ℝ × (Fin d → ℝ) | ∃ t ∈ Set.Icc (0 : ℝ) 1, w = (-t, -(t • Xvec ω))} := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
    refine ⟨a * t₁ + b * t₂, ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩, ?_⟩
    ext j
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.neg_apply]; ring
  exact convexHull_min hseg hconv hv

omit [MeasurableSpace Ω] in
private lemma randSetSubgradPos_mem_bound {d : ℕ} {Xvec : Ω → (Fin d → ℝ)} {ω : Ω}
    {v : ℝ × (Fin d → ℝ)} (hv : v ∈ randSetSubgradPos Xvec ω) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, v = (t, t • Xvec ω) := by
  have hseg : {((1 : ℝ), Xvec ω), (0, 0)} ⊆
      {w : ℝ × (Fin d → ℝ) | ∃ t ∈ Set.Icc (0 : ℝ) 1, w = (t, t • Xvec ω)} := by
    rintro w (rfl | rfl)
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have hconv : Convex ℝ
      {w : ℝ × (Fin d → ℝ) | ∃ t ∈ Set.Icc (0 : ℝ) 1, w = (t, t • Xvec ω)} := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
    refine ⟨a * t₁ + b * t₂, ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩, ?_⟩
    ext j
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (by ring : a * (t₁ * Xvec ω j) + b * (t₂ * Xvec ω j) = (a * t₁ + b * t₂) * Xvec ω j)
  exact convexHull_min hseg hconv hv

private lemma affineParamBilin_apply {d : ℕ} (p q : ℝ × (Fin d → ℝ)) :
    affineParamBilin d p q = p.1 * q.1 + ∑ j : Fin d, p.2 j * q.2 j := rfl

omit [MeasurableSpace Ω] in
private lemma continuous_affineParamBilin {d : ℕ} (p : ℝ × (Fin d → ℝ)) :
    Continuous (fun q : ℝ × (Fin d → ℝ) ↦ affineParamBilin d p q) := by
  simp_rw [affineParamBilin_apply]
  exact (continuous_const.mul continuous_fst).add
    (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp continuous_snd))

private lemma affineParamBilin_integral {d : ℕ} (p : ℝ × (Fin d → ℝ))
    {v : Ω → ℝ × (Fin d → ℝ)} (hv : Integrable v P) :
    affineParamBilin d p (∫ ω, v ω ∂P) = ∫ ω, affineParamBilin d p (v ω) ∂P :=
  (ContinuousLinearMap.integral_comp_comm
    { toLinearMap := affineParamBilin d p, cont := continuous_affineParamBilin p } hv).symm

private lemma regResidual_affine_eq_add_diff [IsProbabilityMeasure P] {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ))
    (hX : ∀ j : Fin d, MemLp (fun ω ↦ Xvec ω j) 1 P)
    (ε : Lp ℝ 1 P) {a₀ c₀ : ℝ} {a c : Fin d → ℝ}
    (hmodel : (Y : Ω → ℝ) =ᵐ[P] fun ω ↦ affineFn a₀ a (Xvec ω) + ε ω)
    (hindep : ProbabilityTheory.IndepFun ε Xvec P)
    (hf : MemLp (fun ω ↦ affineFn c₀ c (Xvec ω)) 1 P) :
    let Δ : Ω → ℝ := fun ω ↦ (a₀ - c₀) + ∑ j : Fin d, (a j - c j) * Xvec ω j
    ∃ (_ : Integrable Δ P) (_ : ProbabilityTheory.IndepFun ε Δ P)
      (hsum : MemLp (fun ω ↦ ε ω + Δ ω) 1 P),
      regResidual P Y Xvec (affineFn c₀ c) hf = hsum.toLp (fun ω ↦ ε ω + Δ ω) := by
  intro Δ
  have hΔ_int : Integrable Δ P := integrable_linear_comb P hX (a₀ - c₀) (fun j ↦ a j - c j)
  have hsum : MemLp (fun ω ↦ ε ω + Δ ω) 1 P :=
    (Lp.memLp ε).add (memLp_one_iff_integrable.mpr hΔ_int)
  refine ⟨hΔ_int, indepFun_linear_comb P hindep (a₀ - c₀) (fun j ↦ a j - c j), hsum, ?_⟩
  rw [Lp.ext_iff]
  filter_upwards [regResidual_coeFn P Y Xvec (affineFn c₀ c) hf, hmodel,
    hsum.coeFn_toLp] with ω hr hm hs
  have hsum_eq : ∑ j : Fin d, (a j - c j) * Xvec ω j =
      (∑ j : Fin d, a j * Xvec ω j) - (∑ j : Fin d, c j * Xvec ω j) := by
    rw [← Finset.sum_sub_distrib]; congr 1 with j; ring
  rw [hr, hm, hs, affineFn_apply, affineFn_apply]
  change (a₀ + ∑ j, a j * Xvec ω j) + ε ω - (c₀ + ∑ j, c j * Xvec ω j) =
    ε ω + ((a₀ - c₀) + ∑ j, (a j - c j) * Xvec ω j)
  rw [hsum_eq]; ring

private lemma l2_norm_sq_split [IsProbabilityMeasure P] {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ))
    (hX : ∀ j : Fin d, MemLp (fun ω ↦ Xvec ω j) 1 P)
    (ε : Lp ℝ 1 P) {a₀ : ℝ} {a : Fin d → ℝ}
    (hfStar : MemLp (fun ω ↦ affineFn a₀ a (Xvec ω)) 1 P)
    (hmodel : (Y : Ω → ℝ) =ᵐ[P] fun ω ↦ affineFn a₀ a (Xvec ω) + ε ω)
    (hindep : ProbabilityTheory.IndepFun ε Xvec P)
    (hmean : l1Mean P ε = 0)
    (h2Star : MemLp (regResidual P Y Xvec (affineFn a₀ a) hfStar) 2 P)
    (c₀ : ℝ) (c : Fin d → ℝ)
    (hf : MemLp (fun ω ↦ affineFn c₀ c (Xvec ω)) 1 P)
    (h2f : MemLp (regResidual P Y Xvec (affineFn c₀ c) hf) 2 P) :
    let u := h2Star.toLp (regResidual P Y Xvec (affineFn a₀ a) hfStar)
    let w := h2f.toLp (regResidual P Y Xvec (affineFn c₀ c) hf)
    ‖w‖ ^ 2 = ‖u‖ ^ 2 + ‖w - u‖ ^ 2 := by
  intro u w
  let v := w - u
  have hvu : w - u = v := rfl
  have hw_eq : w = u + v := (add_sub_cancel u w).symm
  have hresStar_eq_ε : (regResidual P Y Xvec (affineFn a₀ a) hfStar : Ω → ℝ) =ᵐ[P] ε := by
    filter_upwards [regResidual_coeFn P Y Xvec (affineFn a₀ a) hfStar, hmodel] with ω h1 h2
    rw [h1, h2]; ring
  let Δ : Ω → ℝ := fun ω ↦ (a₀ - c₀) + ∑ j : Fin d, (a j - c j) * Xvec ω j
  obtain ⟨hΔ_int, hΔ_ind, hsum, hres_eq⟩ :=
    regResidual_affine_eq_add_diff P Y Xvec hX ε hmodel hindep hf
  have hv_ae : (v : Ω → ℝ) =ᵐ[P] Δ := by
    filter_upwards [Lp.coeFn_sub w u, h2f.coeFn_toLp, h2Star.coeFn_toLp,
      Lp.ext_iff.mp hres_eq, hsum.coeFn_toLp, hresStar_eq_ε] with ω hsub hwω huω hrf hs hεω
    dsimp only [v, Δ] at hsub hs ⊢
    rw [hsub, Pi.sub_apply, hwω, huω, hrf, hs, hεω]; ring
  have hinner_pt : (fun ω ↦ inner ℝ (u ω) (v ω)) =ᵐ[P] fun ω ↦ ε ω * Δ ω := by
    filter_upwards [h2Star.coeFn_toLp, hresStar_eq_ε, hv_ae] with ω huω hεω hvω
    rw [RCLike.inner_apply, conj_trivial, huω, hεω, hvω, mul_comm]
  have hinner0 : inner ℝ u v = 0 := by
    rw [MeasureTheory.L2.inner_def, integral_congr_ae hinner_pt,
      hΔ_ind.integral_fun_mul_eq_mul_integral (L1.aemeasurable_coeFn ε).aestronglyMeasurable
        hΔ_int.aestronglyMeasurable,
      ← l1Mean_apply, hmean, zero_mul]
  rw [hvu, hw_eq, norm_add_sq_real, hinner0, mul_zero, add_zero]

/-- **Random-Set Subdifferential Inclusion** (Theorem 4.3 proof, `main.tex:1059-1114`):
under `Y = affineFn a₀ a (Xvec) + ε` a.s. with `ε ⟂ᵢ Xvec`, `𝔼[ε] = 0`, and `Xvec_j ∈ L¹(P)`,
every vector in `seSubdiffCertificate P Xvec ε` belongs to the `TauCeti.subdifferential` at
`(a₀, a)` of the SE objective `q ↦ bmqError P 0 Z_{affineFn q.1 q.2}`. -/
theorem seSubdiffCertificate_subset_subdifferential [IsProbabilityMeasure P] {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ))
    (hX : ∀ j : Fin d, MemLp (fun ω ↦ Xvec ω j) 1 P)
    (ε : Lp ℝ 1 P) {a₀ : ℝ} {a : Fin d → ℝ}
    (hmodel : (Y : Ω → ℝ) =ᵐ[P] fun ω ↦ affineFn a₀ a (Xvec ω) + ε ω)
    (hindep : ProbabilityTheory.IndepFun ε Xvec P) (hmean : l1Mean P ε = 0) :
    seSubdiffCertificate P Xvec ε ⊆
      TauCeti.subdifferential (affineParamBilin d)
        (fun q : ℝ × (Fin d → ℝ) ↦
          (bmqError P 0 (regResidual P Y Xvec (affineFn q.1 q.2)
            (memLp_affineFn P hX q.1 q.2)) : EReal))
        (a₀, a) := by
  let obj : ℝ × (Fin d → ℝ) → ℝ := fun q ↦
    bmqError P 0 (regResidual P Y Xvec (affineFn q.1 q.2) (memLp_affineFn P hX q.1 q.2))
  change seSubdiffCertificate P Xvec ε ⊆
    TauCeti.subdifferential (affineParamBilin d) (fun q ↦ (obj q : EReal)) (a₀, a)
  dsimp only [seSubdiffCertificate]
  refine convexHull_min ?_
    (TauCeti.convex_subdifferential (affineParamBilin d) (fun q ↦ (obj q : EReal)) (a₀, a))
  set νPlus := P.real {ω | 0 < ε ω}
  set νMinus := P.real {ω | ε ω < 0}
  set κ := P.real {ω | ε ω = 0}
  set mX : ℝ × (Fin d → ℝ) := (1, fun j ↦ ∫ ω, Xvec ω j ∂P)
  have hresStar_eq_ε : regResidual P Y Xvec (affineFn a₀ a)
      (memLp_affineFn P hX a₀ a) = ε := by
    rw [Lp.ext_iff]
    filter_upwards [regResidual_coeFn P Y Xvec (affineFn a₀ a)
      (memLp_affineFn P hX a₀ a), hmodel] with ω h1 h2
    rw [h1, h2]; ring
  have hbal_ε : l1PosPartMean P ε = l1NegPartMean P ε := by
    have h := l1Mean_eq_posPart_sub_negPart P ε; linarith
  have hobj_star_pos : obj (a₀, a) = l1PosPartMean P ε := by
    dsimp only [obj]
    rw [hresStar_eq_ε, bmqError_apply, posPart_zero, negPart_zero, sub_zero, sub_zero,
      hbal_ε, max_self]
  have hobj_star_neg : obj (a₀, a) = l1NegPartMean P ε := by rw [hobj_star_pos, hbal_ε]
  have hmX_int : ∀ j : Fin d, Integrable (fun ω ↦ Xvec ω j) P :=
    fun j ↦ memLp_one_iff_integrable.mp (hX j)
  rintro u (⟨w, ⟨v, ⟨hv_int, hv_mem⟩, rfl⟩, rfl⟩ | ⟨w, ⟨v, ⟨hv_int, hv_mem⟩, rfl⟩, rfl⟩)
  · rw [TauCeti.mem_subdifferential_coe_iff]
    rintro ⟨c₀, c⟩
    obtain ⟨hΔ_int, hΔ_ind, hsum_mem, hres_eq⟩ :=
      regResidual_affine_eq_add_diff P Y Xvec hX ε hmodel hindep
        (memLp_affineFn P hX c₀ c)
    let Δ : Ω → ℝ := fun ω ↦ (a₀ - c₀) + ∑ j : Fin d, (a j - c j) * Xvec ω j
    let posΔ : Ω → ℝ := fun ω ↦ posPart (Δ ω)
    have hposΔ_int : Integrable posΔ P := integrable_posPart_of_integrable P hΔ_int
    have hposΔ_ind : ProbabilityTheory.IndepFun ε posΔ P := by
      have hmeas : Measurable posPart := by
        simpa [posPart_def] using (continuous_zero.max continuous_id).measurable
      exact hΔ_ind.comp measurable_id hmeas
    have hbil_mX : affineParamBilin d ((c₀, c) - (a₀, a)) mX = -(∫ ω, Δ ω ∂P) := by
      simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, mX, affineParamBilin_apply]
      have hsum_int : Integrable (fun ω ↦ ∑ j : Fin d, (c j - a j) * Xvec ω j) P :=
        integrable_finsetSum Finset.univ fun j _ ↦ (hmX_int j).const_mul (c j - a j)
      have hΔ_eq : ∀ ω, Δ ω = (a₀ - c₀) - ∑ j : Fin d, (c j - a j) * Xvec ω j := fun ω ↦ by
        dsimp only [Δ]
        have hsum_neg : ∑ j : Fin d, (a j - c j) * Xvec ω j =
            -(∑ j : Fin d, (c j - a j) * Xvec ω j) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_neg, ← sub_eq_add_neg]
      rw [integral_congr_ae (Filter.Eventually.of_forall hΔ_eq),
        integral_sub (integrable_const _) hsum_int, integral_const, probReal_univ, one_smul,
        integral_finsetSum Finset.univ fun j _ ↦ (hmX_int j).const_mul (c j - a j)]
      simp_rw [integral_const_mul]
      ring
    have hbil_v : ∀ ω, affineParamBilin d ((c₀, c) - (a₀, a)) (v ω) ≤ posΔ ω := by
      intro ω
      obtain ⟨t, ht, hvω⟩ := randSetSubgradNeg_mem_bound (hv_mem ω)
      rw [hvω]
      simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, affineParamBilin_apply]
      have hlin : (c₀ - a₀) * (-t) + ∑ j : Fin d, (c j - a j) * -(t * Xvec ω j) =
          t * Δ ω := by
        dsimp only [Δ]
        calc (c₀ - a₀) * (-t) + ∑ j, (c j - a j) * -(t * Xvec ω j)
            = t * (a₀ - c₀) + ∑ j, t * ((a j - c j) * Xvec ω j) := by
              congr 1
              · ring
              · exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = t * (a₀ - c₀) + t * ∑ j, (a j - c j) * Xvec ω j := by rw [← Finset.mul_sum]
          _ = t * ((a₀ - c₀) + ∑ j, (a j - c j) * Xvec ω j) := by ring
      rw [hlin]
      dsimp only [posΔ]
      rw [posPart_apply]
      rcases le_total 0 (Δ ω) with hΔ0 | hΔ0
      · rw [max_eq_right hΔ0]; exact mul_le_of_le_one_left hΔ0 ht.2
      · rw [max_eq_left hΔ0]; exact mul_nonpos_of_nonneg_of_nonpos ht.1 hΔ0
    have hbil_w : affineParamBilin d ((c₀, c) - (a₀, a)) (∫ ω, v ω ∂P) ≤
        ∫ ω, posΔ ω ∂P := by
      rw [affineParamBilin_integral P _ hv_int]
      have hint_lhs : Integrable (fun ω ↦ affineParamBilin d ((c₀, c) - (a₀, a)) (v ω)) P :=
        ContinuousLinearMap.integrable_comp
          { toLinearMap := affineParamBilin d ((c₀, c) - (a₀, a)),
            cont := continuous_affineParamBilin _ } hv_int
      exact integral_mono hint_lhs hposΔ_int hbil_v
    have hbil_u : affineParamBilin d ((c₀, c) - (a₀, a)) (-(νPlus • mX) + κ • ∫ ω, v ω ∂P) ≤
        νPlus * ∫ ω, Δ ω ∂P + κ * ∫ ω, posΔ ω ∂P := by
      rw [map_add, map_neg, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hbil_mX]
      have hκ : 0 ≤ κ := measureReal_nonneg
      nlinarith
    let indPos : Ω → ℝ := ((ε : Ω → ℝ) ⁻¹' Set.Ioi 0).indicator (fun _ ↦ (1 : ℝ))
    let indZero : Ω → ℝ := ((ε : Ω → ℝ) ⁻¹' ({0} : Set ℝ)).indicator (fun _ ↦ (1 : ℝ))
    have hint_pos : Integrable (fun ω ↦ indPos ω * Δ ω) P :=
      integrable_indicator_preimage_mul P measurableSet_Ioi hΔ_int
    have hint_zero : Integrable (fun ω ↦ indZero ω * posΔ ω) P :=
      integrable_indicator_preimage_mul P (measurableSet_singleton 0) hposΔ_int
    have hind_eq_pos : ∫ ω, indPos ω * Δ ω ∂P = νPlus * ∫ ω, Δ ω ∂P :=
      integral_indicator_preimage_mul_eq P measurableSet_Ioi hΔ_int hΔ_ind
    have hind_eq_zero : ∫ ω, indZero ω * posΔ ω ∂P = κ * ∫ ω, posΔ ω ∂P :=
      integral_indicator_preimage_mul_eq P (measurableSet_singleton 0) hposΔ_int hposΔ_ind
    have hpt : (fun ω ↦ posPart (ε ω) + (indPos ω * Δ ω + indZero ω * posΔ ω)) ≤ᵐ[P]
        fun ω ↦ posPart ((regResidual P Y Xvec (affineFn c₀ c)
          (memLp_affineFn P hX c₀ c)) ω) := by
      filter_upwards [Lp.ext_iff.mp hres_eq, hsum_mem.coeFn_toLp] with ω hr hs
      rw [hr, hs]
      dsimp only [indPos, indZero, posΔ]
      rcases lt_trichotomy (ε ω) 0 with hlt | heq | hgt
      · simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_singleton_iff, not_lt.mpr hlt.le,
          ne_of_lt hlt, not_false_eq_true, Set.indicator_of_notMem, zero_mul, add_zero,
          posPart_apply, max_eq_left hlt.le]
        exact le_max_left 0 _
      · simp only [heq, Set.mem_preimage, Set.mem_Ioi, lt_irrefl, not_false_eq_true,
          Set.indicator_of_notMem, zero_mul, zero_add, Set.mem_singleton_iff,
          Set.indicator_of_mem, one_mul, posPart_apply, le_refl, max_eq_left]
        exact le_rfl
      · simp only [Set.mem_preimage, Set.mem_Ioi, hgt, Set.indicator_of_mem, one_mul,
          Set.mem_singleton_iff, ne_of_gt hgt, not_false_eq_true, Set.indicator_of_notMem,
          zero_mul, add_zero, posPart_apply, max_eq_right hgt.le]
        exact le_max_right 0 _
    have hint_mono := integral_mono_ae
      ((integrable_posPart_coeFn P ε).add (hint_pos.add hint_zero))
      (integrable_posPart_coeFn P _) hpt
    have hint_split : ∫ ω, (posPart (ε ω) + (indPos ω * Δ ω + indZero ω * posΔ ω)) ∂P =
        l1PosPartMean P ε + (νPlus * ∫ ω, Δ ω ∂P + κ * ∫ ω, posΔ ω ∂P) := by
      rw [integral_add (f := fun ω ↦ posPart (ε ω))
          (g := fun ω ↦ indPos ω * Δ ω + indZero ω * posΔ ω)
          (integrable_posPart_coeFn P ε) (hint_pos.add hint_zero),
        integral_add (f := fun ω ↦ indPos ω * Δ ω) (g := fun ω ↦ indZero ω * posΔ ω)
          hint_pos hint_zero,
        hind_eq_pos, hind_eq_zero, l1PosPartMean_apply]
    have hle_pos : l1PosPartMean P ε + (νPlus * ∫ ω, Δ ω ∂P + κ * ∫ ω, posΔ ω ∂P) ≤
        l1PosPartMean P (regResidual P Y Xvec (affineFn c₀ c) (memLp_affineFn P hX c₀ c)) := by
      rw [← hint_split]
      exact hint_mono.trans (l1PosPartMean_apply P _).ge
    have hle_bmq : l1PosPartMean P (regResidual P Y Xvec (affineFn c₀ c)
        (memLp_affineFn P hX c₀ c)) ≤ obj (c₀, c) := by
      dsimp only [obj]
      rw [bmqError_apply, posPart_zero, negPart_zero, sub_zero, sub_zero]
      exact le_max_right _ _
    rw [hobj_star_pos]
    linarith
  · rw [TauCeti.mem_subdifferential_coe_iff]
    rintro ⟨c₀, c⟩
    obtain ⟨hΔ_int, hΔ_ind, hsum_mem, hres_eq⟩ :=
      regResidual_affine_eq_add_diff P Y Xvec hX ε hmodel hindep
        (memLp_affineFn P hX c₀ c)
    let Δ : Ω → ℝ := fun ω ↦ (a₀ - c₀) + ∑ j : Fin d, (a j - c j) * Xvec ω j
    let negΔ : Ω → ℝ := fun ω ↦ negPart (Δ ω)
    have hnegΔ_int : Integrable negΔ P := integrable_negPart_of_integrable P hΔ_int
    have hnegΔ_ind : ProbabilityTheory.IndepFun ε negΔ P := by
      have hmeas : Measurable negPart := by
        simpa [negPart_def] using (continuous_zero.max continuous_id.neg).measurable
      exact hΔ_ind.comp measurable_id hmeas
    have hbil_mX : affineParamBilin d ((c₀, c) - (a₀, a)) mX = -(∫ ω, Δ ω ∂P) := by
      simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, mX, affineParamBilin_apply]
      have hsum_int : Integrable (fun ω ↦ ∑ j : Fin d, (c j - a j) * Xvec ω j) P :=
        integrable_finsetSum Finset.univ fun j _ ↦ (hmX_int j).const_mul (c j - a j)
      have hΔ_eq : ∀ ω, Δ ω = (a₀ - c₀) - ∑ j : Fin d, (c j - a j) * Xvec ω j := fun ω ↦ by
        dsimp only [Δ]
        have hsum_neg : ∑ j : Fin d, (a j - c j) * Xvec ω j =
            -(∑ j : Fin d, (c j - a j) * Xvec ω j) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_neg, ← sub_eq_add_neg]
      rw [integral_congr_ae (Filter.Eventually.of_forall hΔ_eq),
        integral_sub (integrable_const _) hsum_int, integral_const, probReal_univ, one_smul,
        integral_finsetSum Finset.univ fun j _ ↦ (hmX_int j).const_mul (c j - a j)]
      simp_rw [integral_const_mul]
      ring
    have hbil_v : ∀ ω, affineParamBilin d ((c₀, c) - (a₀, a)) (v ω) ≤ negΔ ω := by
      intro ω
      obtain ⟨t, ht, hvω⟩ := randSetSubgradPos_mem_bound (hv_mem ω)
      rw [hvω]
      simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        affineParamBilin_apply]
      have hlin : (c₀ - a₀) * t + ∑ j : Fin d, (c j - a j) * (t * Xvec ω j) =
          t * (-Δ ω) := by
        dsimp only [Δ]
        calc (c₀ - a₀) * t + ∑ j, (c j - a j) * (t * Xvec ω j)
            = t * (-(a₀ - c₀)) + ∑ j, -(t * ((a j - c j) * Xvec ω j)) := by
              congr 1
              · ring
              · exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = t * (-(a₀ - c₀)) - t * ∑ j, (a j - c j) * Xvec ω j := by
              rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
          _ = t * -((a₀ - c₀) + ∑ j, (a j - c j) * Xvec ω j) := by ring
      rw [hlin]
      dsimp only [negΔ]
      rw [negPart_apply]
      rcases le_total 0 (-Δ ω) with hΔ0 | hΔ0
      · rw [max_eq_right hΔ0]; exact mul_le_of_le_one_left hΔ0 ht.2
      · rw [max_eq_left hΔ0]; exact mul_nonpos_of_nonneg_of_nonpos ht.1 hΔ0
    have hbil_w : affineParamBilin d ((c₀, c) - (a₀, a)) (∫ ω, v ω ∂P) ≤
        ∫ ω, negΔ ω ∂P := by
      rw [affineParamBilin_integral P _ hv_int]
      have hint_lhs : Integrable (fun ω ↦ affineParamBilin d ((c₀, c) - (a₀, a)) (v ω)) P :=
        ContinuousLinearMap.integrable_comp
          { toLinearMap := affineParamBilin d ((c₀, c) - (a₀, a)),
            cont := continuous_affineParamBilin _ } hv_int
      exact integral_mono hint_lhs hnegΔ_int hbil_v
    have hbil_u : affineParamBilin d ((c₀, c) - (a₀, a)) (νMinus • mX + κ • ∫ ω, v ω ∂P) ≤
        -(νMinus * ∫ ω, Δ ω ∂P) + κ * ∫ ω, negΔ ω ∂P := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hbil_mX]
      have hκ : 0 ≤ κ := measureReal_nonneg
      nlinarith
    let indNeg : Ω → ℝ := ((ε : Ω → ℝ) ⁻¹' Set.Iio 0).indicator (fun _ ↦ (1 : ℝ))
    let indZero : Ω → ℝ := ((ε : Ω → ℝ) ⁻¹' ({0} : Set ℝ)).indicator (fun _ ↦ (1 : ℝ))
    have hint_neg : Integrable (fun ω ↦ indNeg ω * Δ ω) P :=
      integrable_indicator_preimage_mul P measurableSet_Iio hΔ_int
    have hint_zero : Integrable (fun ω ↦ indZero ω * negΔ ω) P :=
      integrable_indicator_preimage_mul P (measurableSet_singleton 0) hnegΔ_int
    have hind_eq_neg : ∫ ω, indNeg ω * Δ ω ∂P = νMinus * ∫ ω, Δ ω ∂P :=
      integral_indicator_preimage_mul_eq P measurableSet_Iio hΔ_int hΔ_ind
    have hind_eq_zero : ∫ ω, indZero ω * negΔ ω ∂P = κ * ∫ ω, negΔ ω ∂P :=
      integral_indicator_preimage_mul_eq P (measurableSet_singleton 0) hnegΔ_int hnegΔ_ind
    have hpt : (fun ω ↦ negPart (ε ω) + (-(indNeg ω * Δ ω) + indZero ω * negΔ ω)) ≤ᵐ[P]
        fun ω ↦ negPart ((regResidual P Y Xvec (affineFn c₀ c)
          (memLp_affineFn P hX c₀ c)) ω) := by
      filter_upwards [Lp.ext_iff.mp hres_eq, hsum_mem.coeFn_toLp] with ω hr hs
      rw [hr, hs]
      dsimp only [indNeg, indZero, negΔ]
      rcases lt_trichotomy (ε ω) 0 with hlt | heq | hgt
      · simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_singleton_iff, hlt,
          Set.indicator_of_mem, one_mul, ne_of_lt hlt, not_false_eq_true,
          Set.indicator_of_notMem, zero_mul, add_zero, negPart_apply,
          max_eq_right (by linarith : 0 ≤ -ε ω)]
        exact (by linarith : -ε ω + -Δ ω ≤ -(ε ω + Δ ω)).trans (le_max_right 0 _)
      · simp only [heq, Set.mem_preimage, Set.mem_Iio, lt_irrefl, not_false_eq_true,
          Set.indicator_of_notMem, zero_mul, neg_zero, zero_add, Set.mem_singleton_iff,
          Set.indicator_of_mem, one_mul, negPart_apply, le_refl, max_eq_left]
        exact le_rfl
      · simp only [Set.mem_preimage, Set.mem_Iio, not_lt.mpr hgt.le, not_false_eq_true,
          Set.indicator_of_notMem, zero_mul, neg_zero, Set.mem_singleton_iff, ne_of_gt hgt,
          add_zero, negPart_apply, max_eq_left (by linarith : -ε ω ≤ 0)]
        exact le_max_left 0 _
    have hint_mono := integral_mono_ae
      ((integrable_negPart_coeFn P ε).add (hint_neg.neg.add hint_zero))
      (integrable_negPart_coeFn P _) hpt
    have hint_split : ∫ ω, (negPart (ε ω) + (-(indNeg ω * Δ ω) + indZero ω * negΔ ω)) ∂P =
        l1NegPartMean P ε + (-(νMinus * ∫ ω, Δ ω ∂P) + κ * ∫ ω, negΔ ω ∂P) := by
      rw [integral_add (f := fun ω ↦ negPart (ε ω))
          (g := fun ω ↦ -(indNeg ω * Δ ω) + indZero ω * negΔ ω)
          (integrable_negPart_coeFn P ε) (hint_neg.neg.add hint_zero),
        integral_add (f := fun ω ↦ -(indNeg ω * Δ ω)) (g := fun ω ↦ indZero ω * negΔ ω)
          hint_neg.neg hint_zero,
        integral_neg (f := fun ω ↦ indNeg ω * Δ ω), hind_eq_neg, hind_eq_zero,
        l1NegPartMean_apply]
    have hle_neg : l1NegPartMean P ε + (-(νMinus * ∫ ω, Δ ω ∂P) + κ * ∫ ω, negΔ ω ∂P) ≤
        l1NegPartMean P (regResidual P Y Xvec (affineFn c₀ c) (memLp_affineFn P hX c₀ c)) := by
      rw [← hint_split]
      exact hint_mono.trans (l1NegPartMean_apply P _).ge
    have hle_bmq : l1NegPartMean P (regResidual P Y Xvec (affineFn c₀ c)
        (memLp_affineFn P hX c₀ c)) ≤ obj (c₀, c) := by
      dsimp only [obj]
      rw [bmqError_apply, posPart_zero, negPart_zero, sub_zero, sub_zero]
      exact le_max_left _ _
    rw [hobj_star_neg]
    linarith

/-- **Subdifferential Optimality Bridge** (Theorem 4.3, `main.tex:1103-1116`):
combining `zero_mem_seSubdiffCertificate` with `seSubdiffCertificate_subset_subdifferential`
yields `(0, 0) ∈ ∂ E₀(Z_{·})` at `(a₀, a)` in the canonical `TauCeti.subdifferential` and hence
SE optimality of `affineFn a₀ a`. -/
theorem se_optimal_via_seSubdiffCertificate [IsProbabilityMeasure P] {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ))
    (hX : ∀ j : Fin d, MemLp (fun ω ↦ Xvec ω j) 1 P)
    (ε : Lp ℝ 1 P) {a₀ : ℝ} {a : Fin d → ℝ}
    (hfStar : MemLp (fun ω ↦ affineFn a₀ a (Xvec ω)) 1 P)
    (hmodel : (Y : Ω → ℝ) =ᵐ[P] fun ω ↦ affineFn a₀ a (Xvec ω) + ε ω)
    (hindep : ProbabilityTheory.IndepFun ε Xvec P) (hmean : l1Mean P ε = 0) :
    ((0 : ℝ), (0 : Fin d → ℝ)) ∈
      TauCeti.subdifferential (affineParamBilin d)
        (fun q : ℝ × (Fin d → ℝ) ↦
          (bmqError P 0 (regResidual P Y Xvec (affineFn q.1 q.2)
            (memLp_affineFn P hX q.1 q.2)) : EReal))
        (a₀, a) ∧
    isBMROptimal P Y Xvec (linClass d) 0 (affineFn a₀ a) := by
  have hsub := seSubdiffCertificate_subset_subdifferential P Y Xvec hX ε hmodel hindep hmean
    (zero_mem_seSubdiffCertificate P Xvec ε)
  refine ⟨hsub, (isBMROptimal_iff P Y Xvec (linClass d) 0 (affineFn a₀ a)).mpr
    ⟨affineFn_mem_linClass a₀ a, hfStar, fun f hfMem hf ↦ ?_⟩⟩
  obtain ⟨c₀, c, rfl⟩ := mem_linClass_iff.mp hfMem
  have hle := (TauCeti.mem_subdifferential_coe_iff (affineParamBilin d)
    (fun q : ℝ × (Fin d → ℝ) ↦ bmqError P 0 (regResidual P Y Xvec (affineFn q.1 q.2)
      (memLp_affineFn P hX q.1 q.2)))).mp hsub (c₀, c)
  rw [show ((0 : ℝ), (0 : Fin d → ℝ)) = (0 : ℝ × (Fin d → ℝ)) from rfl, map_zero, add_zero] at hle
  exact hle

/-- **Theorem 4.3 (Equivalence of OLS and SE Linear Regressions)**
(`\label{th: equiv of ols and bmr}`, `main.tex:1036-1117`):
Under the true linear regression law `Y = f*(X) + ε` a.s. with `f* ∈ Lin(ℝ^d)`, `ε` independent
of `X`, and `𝔼[ε] = 0`:
1. If `Z_{f*} ∈ L²(P)`, then `f*` minimizes the `L²` norm `‖Z_f‖₂` over all `f ∈ Lin(ℝ^d)` whose
   residual `Z_f` belongs to `L²(P)` (OLS optimality);
2. `f*` minimizes the SE error `bmqError P 0 Z_f` over `f ∈ Lin(ℝ^d)` (via the random-set
   subdifferential optimality certificate `(0, 0) ∈ seSubdiffCertificate P Xvec ε`). -/
theorem ols_and_se_equivalence [IsProbabilityMeasure P] {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ))
    (hX : ∀ j : Fin d, MemLp (fun ω ↦ Xvec ω j) 1 P)
    (ε : Lp ℝ 1 P) {fStar : (Fin d → ℝ) → ℝ} (hfStarMem : fStar ∈ linClass d)
    (hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P)
    (hmodel : (Y : Ω → ℝ) =ᵐ[P] fun ω ↦ fStar (Xvec ω) + ε ω)
    (hindep : ProbabilityTheory.IndepFun ε Xvec P)
    (hmean : l1Mean P ε = 0) :
    (∀ (h2Star : MemLp (regResidual P Y Xvec fStar hfStar) 2 P),
      ∀ f ∈ linClass d, ∀ (hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P)
        (h2f : MemLp (regResidual P Y Xvec f hf) 2 P),
        ‖h2Star.toLp (regResidual P Y Xvec fStar hfStar)‖ ≤
          ‖h2f.toLp (regResidual P Y Xvec f hf)‖) ∧
    isBMROptimal P Y Xvec (linClass d) 0 fStar := by
  obtain ⟨a₀, a, rfl⟩ := mem_linClass_iff.mp hfStarMem
  refine ⟨fun h2Star f hfMem hf h2f ↦ ?_,
    (se_optimal_via_seSubdiffCertificate P Y Xvec hX ε hfStar hmodel hindep hmean).2⟩
  obtain ⟨c₀, c, rfl⟩ := mem_linClass_iff.mp hfMem
  have hsq := l2_norm_sq_split P Y Xvec hX ε hfStar hmodel hindep hmean h2Star c₀ c hf h2f
  dsimp only at hsq
  have hle_sq : ‖h2Star.toLp (regResidual P Y Xvec (affineFn a₀ a) hfStar)‖ ^ 2 ≤
      ‖h2f.toLp (regResidual P Y Xvec (affineFn c₀ c) hf)‖ ^ 2 := by
    nlinarith [sq_nonneg (‖h2f.toLp (regResidual P Y Xvec (affineFn c₀ c) hf) -
      h2Star.toLp (regResidual P Y Xvec (affineFn a₀ a) hfStar)‖)]
  nlinarith [norm_nonneg (h2Star.toLp (regResidual P Y Xvec (affineFn a₀ a) hfStar)),
    norm_nonneg (h2f.toLp (regResidual P Y Xvec (affineFn c₀ c) hf))]

private lemma pinball_subgradient_ineq {α m u δ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hm_lo : -(1 - α) ≤ m) (hm_hi : m ≤ α) :
    α * posPart u + (1 - α) * negPart u +
        (if 0 < u then α else if u < 0 then -(1 - α) else m) * δ ≤
      α * posPart (u + δ) + (1 - α) * negPart (u + δ) := by
  have hsub := posPart_sub_negPart (u + δ)
  have hp := posPart_nonneg (u + δ)
  have hn := negPart_nonneg (u + δ)
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  simp only [posPart_apply, negPart_apply] at hsub hp hn ⊢
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · have hnot : ¬ (0 < u) := not_lt.mpr hneg.le
    simp only [hnot, hneg, ↓reduceIte, max_eq_left hneg.le, max_eq_right (by linarith : 0 ≤ -u)]
    nlinarith
  · simp only [lt_irrefl, ↓reduceIte, le_refl, max_eq_left, neg_zero, mul_zero, add_zero, zero_add]
    rcases le_total 0 δ with hδ | hδ
    · rw [max_eq_right hδ, max_eq_left (by linarith)]; nlinarith
    · rw [max_eq_left hδ, max_eq_right (by linarith)]; nlinarith
  · simp only [hpos, ↓reduceIte, max_eq_right hpos.le, max_eq_left (by linarith : -u ≤ 0)]
    nlinarith

private lemma pinball_le_add_indep [IsProbabilityMeasure P]
    {ε : Lp ℝ 1 P} {α : ℝ}
    (hα : α ∈ Set.Icc (P.real {ω | ε ω < 0}) (P.real {ω | ε ω ≤ 0}))
    {Δ : Ω → ℝ} (hΔ : Integrable Δ P) (hindep : ProbabilityTheory.IndepFun ε Δ P)
    (hsum : MemLp (fun ω ↦ ε ω + Δ ω) 1 P) :
    α * l1PosPartMean P ε + (1 - α) * l1NegPartMean P ε ≤
      α * l1PosPartMean P (hsum.toLp (fun ω ↦ ε ω + Δ ω)) +
        (1 - α) * l1NegPartMean P (hsum.toLp (fun ω ↦ ε ω + Δ ω)) := by
  have hα01 : α ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨measureReal_nonneg.trans hα.1, hα.2.trans ?_⟩
    rw [← probReal_univ (μ := P)]; exact measureReal_mono (subset_univ _)
  let pPos := P.real ((ε : Ω → ℝ) ⁻¹' Set.Ioi 0)
  let pNeg := P.real ((ε : Ω → ℝ) ⁻¹' Set.Iio 0)
  let pZero := P.real ((ε : Ω → ℝ) ⁻¹' ({0} : Set ℝ))
  have hpPos_eq : pPos = 1 - P.real {ω | ε ω ≤ 0} := by
    have hcompl : ((ε : Ω → ℝ) ⁻¹' Set.Ioi 0) = {ω | ε ω ≤ 0}ᶜ := by ext ω; simp [not_le]
    dsimp only [pPos]
    rw [hcompl, measureReal_compl (measurableSet_le (L1.measurable_coeFn ε) measurable_const),
      probReal_univ]
  have hpLe_eq : P.real {ω | ε ω ≤ 0} = pNeg + pZero := by
    have hsplit : {ω | ε ω ≤ 0} =
        ((ε : Ω → ℝ) ⁻¹' Set.Iio 0) ∪ ((ε : Ω → ℝ) ⁻¹' ({0} : Set ℝ)) := by
      ext ω; simp [le_iff_lt_or_eq]
    have hdisj : Disjoint ((ε : Ω → ℝ) ⁻¹' Set.Iio 0) ((ε : Ω → ℝ) ⁻¹' ({0} : Set ℝ)) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ ne_of_lt h1 h2
    dsimp only [pNeg, pZero]
    rw [hsplit, measureReal_union hdisj
      ((measurableSet_singleton (0 : ℝ)).preimage (L1.measurable_coeFn ε))]
  have hpNeg_le : pNeg ≤ α := hα.1
  have hα_le_sum : α ≤ pNeg + pZero := hpLe_eq ▸ hα.2
  let m : ℝ := if pZero = 0 then 0 else α - (α - pNeg) / pZero
  have hm_lo : -(1 - α) ≤ m := by
    dsimp only [m]; split_ifs with h0
    · linarith [hα01.2]
    · have hp0 : 0 < pZero := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
      have hdiv : (α - pNeg) / pZero ≤ 1 := (div_le_one hp0).mpr (by linarith)
      linarith
  have hm_hi : m ≤ α := by
    dsimp only [m]; split_ifs with h0
    · exact hα01.1
    · have hp0 : 0 < pZero := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
      have hdiv : 0 ≤ (α - pNeg) / pZero := div_nonneg (by linarith) hp0.le
      linarith
  have hcoeff_zero : α * pPos - (1 - α) * pNeg + m * pZero = 0 := by
    dsimp only [m]; split_ifs with h0
    · rw [h0, mul_zero, add_zero]
      have hα_neg : α = pNeg := by linarith
      have hpPos' : pPos = 1 - α := by linarith [hpPos_eq, hpLe_eq]
      rw [hpPos', ← hα_neg]; ring
    · have hdiv_mul : (α - (α - pNeg) / pZero) * pZero = α * pZero - (α - pNeg) := by
        rw [sub_mul, div_mul_cancel₀ _ h0]
      rw [hdiv_mul, hpPos_eq, hpLe_eq]; ring
  let indPos : Ω → ℝ := ((ε : Ω → ℝ) ⁻¹' Set.Ioi 0).indicator (fun _ ↦ (1 : ℝ))
  let indNeg : Ω → ℝ := ((ε : Ω → ℝ) ⁻¹' Set.Iio 0).indicator (fun _ ↦ (1 : ℝ))
  let indZero : Ω → ℝ := ((ε : Ω → ℝ) ⁻¹' ({0} : Set ℝ)).indicator (fun _ ↦ (1 : ℝ))
  let s : Ω → ℝ := fun ω ↦ α * indPos ω - (1 - α) * indNeg ω + m * indZero ω
  have hs_mul_eq : ∀ ω : Ω,
      s ω * Δ ω = α * (indPos ω * Δ ω) - (1 - α) * (indNeg ω * Δ ω) + m * (indZero ω * Δ ω) := by
    intro ω; dsimp only [s]; ring
  have hiPos : Integrable (fun ω ↦ indPos ω * Δ ω) P :=
    integrable_indicator_preimage_mul P measurableSet_Ioi hΔ
  have hiNeg : Integrable (fun ω ↦ indNeg ω * Δ ω) P :=
    integrable_indicator_preimage_mul P measurableSet_Iio hΔ
  have hiZero : Integrable (fun ω ↦ indZero ω * Δ ω) P :=
    integrable_indicator_preimage_mul P (measurableSet_singleton 0) hΔ
  have hint_sΔ : Integrable (fun ω ↦ s ω * Δ ω) P :=
    (((hiPos.const_mul α).sub (hiNeg.const_mul (1 - α))).add (hiZero.const_mul m)).congr
      (Filter.Eventually.of_forall fun ω ↦ (hs_mul_eq ω).symm)
  have hint_sΔ_zero : ∫ ω, s ω * Δ ω ∂P = 0 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hs_mul_eq),
      integral_add (f := fun ω ↦ α * (indPos ω * Δ ω) - (1 - α) * (indNeg ω * Δ ω))
        (g := fun ω ↦ m * (indZero ω * Δ ω))
        ((hiPos.const_mul α).sub (hiNeg.const_mul (1 - α))) (hiZero.const_mul m),
      integral_sub (f := fun ω ↦ α * (indPos ω * Δ ω)) (g := fun ω ↦ (1 - α) * (indNeg ω * Δ ω))
        (hiPos.const_mul α) (hiNeg.const_mul (1 - α)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_indicator_preimage_mul_eq P measurableSet_Ioi hΔ hindep,
      integral_indicator_preimage_mul_eq P measurableSet_Iio hΔ hindep,
      integral_indicator_preimage_mul_eq P (measurableSet_singleton 0) hΔ hindep]
    dsimp only [pPos, pNeg, pZero] at hcoeff_zero
    linear_combination (∫ ω, Δ ω ∂P) * hcoeff_zero
  let Z := hsum.toLp (fun ω ↦ ε ω + Δ ω)
  have hpt : (fun ω ↦ α * posPart (ε ω) + (1 - α) * negPart (ε ω) + s ω * Δ ω) ≤ᵐ[P]
      fun ω ↦ α * posPart (Z ω) + (1 - α) * negPart (Z ω) := by
    filter_upwards [hsum.coeFn_toLp] with ω hZω
    dsimp only [Z]; rw [hZω]
    have hs_val : s ω = if 0 < ε ω then α else if ε ω < 0 then -(1 - α) else m := by
      dsimp only [s, indPos, indNeg, indZero]
      rcases lt_trichotomy (ε ω) 0 with hneg | hzero | hpos
      · simp [not_lt.mpr hneg.le, hneg, ne_of_lt hneg]
      · simp [hzero]
      · simp [hpos, not_lt.mpr hpos.le, ne_of_gt hpos]
    rw [hs_val]; exact pinball_subgradient_ineq hα01.1 hα01.2 hm_lo hm_hi
  have hint_pin : ∀ W : Lp ℝ 1 P,
      ∫ ω, (α * posPart (W ω) + (1 - α) * negPart (W ω)) ∂P =
        α * l1PosPartMean P W + (1 - α) * l1NegPartMean P W := fun W ↦ by
    rw [integral_add (f := fun ω ↦ α * posPart (W ω)) (g := fun ω ↦ (1 - α) * negPart (W ω))
        ((integrable_posPart_coeFn P W).const_mul α)
        ((integrable_negPart_coeFn P W).const_mul (1 - α)),
      integral_const_mul, integral_const_mul, l1PosPartMean_apply, l1NegPartMean_apply]
  have hint_lhs : Integrable (fun ω ↦ α * posPart (ε ω) + (1 - α) * negPart (ε ω) + s ω * Δ ω) P :=
    (((integrable_posPart_coeFn P ε).const_mul α).add
      ((integrable_negPart_coeFn P ε).const_mul (1 - α))).add hint_sΔ
  have hmono := integral_mono_ae hint_lhs
    (((integrable_posPart_coeFn P Z).const_mul α).add
      ((integrable_negPart_coeFn P Z).const_mul (1 - α))) hpt
  rw [integral_add (f := fun ω ↦ α * posPart (ε ω) + (1 - α) * negPart (ε ω))
      (g := fun ω ↦ s ω * Δ ω)
      (((integrable_posPart_coeFn P ε).const_mul α).add
        ((integrable_negPart_coeFn P ε).const_mul (1 - α))) hint_sΔ,
    hint_pin ε] at hmono
  dsimp only [Pi.add_apply] at hmono
  rw [hint_pin Z, hint_sΔ_zero, add_zero] at hmono
  exact hmono

/-- For any `ε : Lp ℝ 1 P` with `l1Mean P ε = 0`, the interval
`[ℙ(ε < 0), ℙ(ε ≤ 0)] ∩ (0, 1)` is nonempty. -/
lemma exists_alpha_Ioo_mem_Icc_of_l1Mean_zero [IsProbabilityMeasure P] {ε : Lp ℝ 1 P}
    (hmean : l1Mean P ε = 0) :
    ∃ αStar ∈ Set.Ioo (0 : ℝ) 1,
      αStar ∈ Set.Icc (P.real {ω | ε ω < 0}) (P.real {ω | ε ω ≤ 0}) := by
  let a : ℝ := P.real {ω | ε ω < 0}
  let b : ℝ := P.real {ω | ε ω ≤ 0}
  have hab : a ≤ b := measureReal_mono fun ω hω ↦ Set.mem_ofPred.mpr (Set.mem_ofPred.mp hω).le
  have ha0 : 0 ≤ a := measureReal_nonneg
  have hb1 : b ≤ 1 := by
    rw [← probReal_univ (μ := P)]
    exact measureReal_mono (Set.subset_univ _)
  have hb_pos : 0 < b := by
    refine lt_of_le_of_ne measureReal_nonneg (Ne.symm fun h0 ↦ ?_)
    have hnull : P {ω | ε ω ≤ 0} = 0 := (measureReal_eq_zero_iff (measure_ne_top P _)).mp h0
    have hpos_ae : ∀ᵐ ω ∂P, 0 < ε ω := by
      rw [ae_iff]
      convert hnull using 2; ext ω; simp
    have hnonneg_ae : (0 : Ω → ℝ) ≤ᵐ[P] ε := hpos_ae.mono fun _ h ↦ h.le
    have hint0 : ∫ ω, ε ω ∂P = 0 := by rwa [← l1Mean_apply]
    have hae0 : (ε : Ω → ℝ) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg_ae (L1.integrable_coeFn ε)).mp hint0
    have hfalse_ae : ∀ᵐ ω ∂P, False := by
      filter_upwards [hpos_ae, hae0] with ω hpos heq
      rw [Pi.zero_apply] at heq; linarith
    have huniv0 : P Set.univ = 0 := by
      have h := ae_iff.mp hfalse_ae
      convert h using 2; ext ω; simp
    simp [measure_univ (μ := P)] at huniv0
  have ha_lt1 : a < 1 := by
    refine lt_of_le_of_ne (hab.trans hb1) fun h1 ↦ ?_
    have hcompl : P.real ({ω | ε ω < 0}ᶜ) = 0 := by
      rw [measureReal_compl (measurableSet_lt (L1.measurable_coeFn ε) measurable_const),
        probReal_univ]
      change 1 - a = 0
      rw [h1, sub_self]
    have hnull : P ({ω | ε ω < 0}ᶜ) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top P _)).mp hcompl
    have hneg_ae : ∀ᵐ ω ∂P, ε ω < 0 := by
      rw [ae_iff]
      convert hnull using 2
    have hnonneg_ae : (0 : Ω → ℝ) ≤ᵐ[P] fun ω ↦ -ε ω :=
      hneg_ae.mono fun _ h ↦ neg_nonneg.mpr h.le
    have hint0 : ∫ ω, (-ε ω) ∂P = 0 := by
      rw [integral_neg, ← l1Mean_apply, hmean, neg_zero]
    have hae0 : (fun ω ↦ -ε ω) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg_ae (L1.integrable_coeFn ε).neg).mp hint0
    have hfalse_ae : ∀ᵐ ω ∂P, False := by
      filter_upwards [hneg_ae, hae0] with ω hneg heq
      rw [Pi.zero_apply] at heq; linarith
    have huniv0 : P Set.univ = 0 := by
      have h := ae_iff.mp hfalse_ae
      convert h using 2; ext ω; simp
    simp [measure_univ (μ := P)] at huniv0
  exact ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma zero_mem_varInterval_of_isQROptimal [IsProbabilityMeasure P] {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ)) {𝒞 : Set ((Fin d → ℝ) → ℝ)}
    (hconst : ∀ f ∈ 𝒞, ∀ c : ℝ, (fun u ↦ f u + c) ∈ 𝒞)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P)
    (hqr : isQROptimal P Y Xvec 𝒞 α f) :
    (0 : ℝ) ∈ varInterval P α (regResidual P Y Xvec f hf) := by
  let Z := regResidual P Y Xvec f hf
  rw [← isMinOn_ruObj_iff_mem_varInterval P hα Z 0, isMinOn_univ_iff]
  intro c
  rcases (isQROptimal_iff P Y Xvec 𝒞 α f).mp hqr with ⟨hfMem, _, hmin⟩
  have hfcMem : (fun u ↦ f u + c) ∈ 𝒞 := hconst f hfMem c
  have hfc : MemLp (fun ω ↦ f (Xvec ω) + c) 1 P := hf.add (memLp_const c)
  have hqr_c := hmin (fun u ↦ f u + c) hfcMem hfc
  rw [regResidual_add_const P Y Xvec f hf c hfc] at hqr_c
  have hru_eq : ∀ t : ℝ,
      t + (1 - α)⁻¹ * l1PosPartMean P (Z - l1Const P t) =
        quantileError P α (Z - l1Const P t) + l1Mean P Z := fun t ↦ by
    rw [← quantileRegret_apply,
      quantileRegret_eq_quantileError_add_l1Mean P (ne_of_lt hα.2), l1Mean_sub, l1Mean_l1Const]
    ring
  rw [hru_eq 0, hru_eq c, sub_l1Const_zero]
  linarith

/-- **Corollary 4.4 (Parametric Three-Regressions Inclusion Chain and Eq. (4.12))**
(`\label{cor:three regressions}`, `main.tex:1119-1133`,
eqs. `\label{eq: residual}`–`\label{eq: chain}`):
Under the true linear regression law `Y = f*(X) + ε` a.s. with `f* ∈ Lin(ℝ^d)`, `ε ⟂ᵢ X`,
`𝔼[ε] = 0`, and `L²`-integrable residuals, for every `α* ∈ [ℙ(ε < 0), ℙ(ε ≤ 0)] ∩ (0, 1)`:
1. `0 = 𝔼[Z_{f*}] ∈ VaR_{α*}(Z_{f*})` and `0 = 𝔼[Z_f] ∈ VaR_{α*}(Z_f)` for every `f ∈ S_se`;
2. `S_ols ⊆ S_se ⊆ S_{α*}`. -/
theorem three_regressions_chain_at [IsProbabilityMeasure P] {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ))
    (hX : ∀ j : Fin d, MemLp (fun ω ↦ Xvec ω j) 1 P)
    (ε : Lp ℝ 1 P) {fStar : (Fin d → ℝ) → ℝ} (hfStarMem : fStar ∈ linClass d)
    (hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P)
    (hmodel : (Y : Ω → ℝ) =ᵐ[P] fun ω ↦ fStar (Xvec ω) + ε ω)
    (hindep : ProbabilityTheory.IndepFun ε Xvec P)
    (hmean : l1Mean P ε = 0)
    (h2Star : MemLp (regResidual P Y Xvec fStar hfStar) 2 P)
    {αStar : ℝ}
    (hαStar : αStar ∈ Set.Icc (P.real {ω | ε ω < 0}) (P.real {ω | ε ω ≤ 0}))
    (hαOpen : αStar ∈ Set.Ioo (0 : ℝ) 1) :
    (l1Mean P (regResidual P Y Xvec fStar hfStar) = 0 ∧
      (0 : ℝ) ∈ varInterval P αStar (regResidual P Y Xvec fStar hfStar)) ∧
    (∀ f : (Fin d → ℝ) → ℝ, isBMROptimal P Y Xvec (linClass d) 0 f →
      ∃ hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P,
        l1Mean P (regResidual P Y Xvec f hf) = 0 ∧
        (0 : ℝ) ∈ varInterval P αStar (regResidual P Y Xvec f hf)) ∧
    (∀ f : (Fin d → ℝ) → ℝ,
      isOLSOptimal P Y Xvec (linClass d) f → isBMROptimal P Y Xvec (linClass d) 0 f) ∧
    (∀ f : (Fin d → ℝ) → ℝ,
      isBMROptimal P Y Xvec (linClass d) 0 f → isQROptimal P Y Xvec (linClass d) αStar f) := by
  obtain ⟨a₀, a, rfl⟩ := mem_linClass_iff.mp hfStarMem
  have hseStar : isBMROptimal P Y Xvec (linClass d) 0 (affineFn a₀ a) :=
    (ols_and_se_equivalence P Y Xvec hX ε (affineFn_mem_linClass a₀ a) hfStar
      hmodel hindep hmean).2
  have hresStar_eq_ε : regResidual P Y Xvec (affineFn a₀ a) hfStar = ε := by
    rw [Lp.ext_iff]
    filter_upwards [regResidual_coeFn P Y Xvec (affineFn a₀ a) hfStar, hmodel] with ω h1 h2
    rw [h1, h2]; ring
  have hse_to_qr : ∀ f : (Fin d → ℝ) → ℝ,
      isBMROptimal P Y Xvec (linClass d) 0 f → isQROptimal P Y Xvec (linClass d) αStar f := by
    intro f hse_f
    rcases (isBMROptimal_iff P Y Xvec (linClass d) 0 f).mp hse_f with ⟨hfMem, hf, hmin_f⟩
    have hmean_f : l1Mean P (regResidual P Y Xvec f hf) = 0 :=
      ((bmr_zero_iff_unbiased_l1 P Y Xvec (linClass d) (linClass_closed_add_const d) f).mp
        hse_f).2.choose_spec.1
    have herr_eq : bmqError P 0 (regResidual P Y Xvec f hf) = bmqError P 0 ε := by
      refine le_antisymm ?_ ?_
      · rw [← hresStar_eq_ε]; exact hmin_f (affineFn a₀ a) (affineFn_mem_linClass a₀ a) hfStar
      · have hopt := ((isBMROptimal_iff P Y Xvec (linClass d) 0 (affineFn a₀ a)).mp hseStar).2.2
          f hfMem hf
        rwa [hresStar_eq_ε] at hopt
    have hbal_ε : l1PosPartMean P ε = l1NegPartMean P ε := by
      have h := l1Mean_eq_posPart_sub_negPart P ε; linarith
    have hbal_f : l1PosPartMean P (regResidual P Y Xvec f hf) =
        l1NegPartMean P (regResidual P Y Xvec f hf) := by
      have h := l1Mean_eq_posPart_sub_negPart P (regResidual P Y Xvec f hf); linarith
    have hpos_f_eq : l1PosPartMean P (regResidual P Y Xvec f hf) = l1PosPartMean P ε := by
      rw [bmqError_apply, bmqError_apply, posPart_zero, negPart_zero, sub_zero, sub_zero,
        sub_zero, sub_zero, hbal_ε, hbal_f, max_self, max_self] at herr_eq
      linarith
    have hneg_f_eq : l1NegPartMean P (regResidual P Y Xvec f hf) = l1NegPartMean P ε := by linarith
    refine (isQROptimal_iff P Y Xvec (linClass d) αStar f).mpr ⟨hfMem, hf, fun g hgMem hg ↦ ?_⟩
    obtain ⟨b₀, b, rfl⟩ := mem_linClass_iff.mp hgMem
    obtain ⟨hΔ_int, hΔ_ind, hsum_mem, hres_g_eq⟩ :=
      regResidual_affine_eq_add_diff P Y Xvec hX ε hmodel hindep hg
    have hpinball : αStar * l1PosPartMean P (regResidual P Y Xvec f hf) +
          (1 - αStar) * l1NegPartMean P (regResidual P Y Xvec f hf) ≤
        αStar * l1PosPartMean P (regResidual P Y Xvec (affineFn b₀ b) hg) +
          (1 - αStar) * l1NegPartMean P (regResidual P Y Xvec (affineFn b₀ b) hg) := by
      rw [hpos_f_eq, hneg_f_eq, hres_g_eq]
      exact pinball_le_add_indep P hαStar hΔ_int hΔ_ind hsum_mem
    have h1α : 1 - αStar ≠ 0 := sub_ne_zero.mpr (ne_of_gt hαOpen.2)
    have hq : ∀ Z : Lp ℝ 1 P, quantileError P αStar Z =
        (1 - αStar)⁻¹ * (αStar * l1PosPartMean P Z + (1 - αStar) * l1NegPartMean P Z) := by
      intro Z; rw [quantileError_apply]; field_simp [h1α]
    rw [hq, hq]
    exact mul_le_mul_of_nonneg_left hpinball (inv_pos.mpr (sub_pos.mpr hαOpen.2)).le
  have heq412_star : l1Mean P (regResidual P Y Xvec (affineFn a₀ a) hfStar) = 0 ∧
      (0 : ℝ) ∈ varInterval P αStar (regResidual P Y Xvec (affineFn a₀ a) hfStar) := by
    refine ⟨by rw [hresStar_eq_ε, hmean], ?_⟩
    rw [hresStar_eq_ε]
    exact (mem_varInterval_iff_mem_Icc_real P hαOpen ε 0).mpr hαStar
  have heq412_all : ∀ f : (Fin d → ℝ) → ℝ, isBMROptimal P Y Xvec (linClass d) 0 f →
      ∃ hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P,
        l1Mean P (regResidual P Y Xvec f hf) = 0 ∧
        (0 : ℝ) ∈ varInterval P αStar (regResidual P Y Xvec f hf) := by
    intro f hse_f
    obtain ⟨_, hf, hmean_f, _⟩ :=
      (bmr_zero_iff_unbiased_l1 P Y Xvec (linClass d) (linClass_closed_add_const d) f).mp hse_f
    refine ⟨hf, hmean_f, zero_mem_varInterval_of_isQROptimal P Y Xvec (linClass_closed_add_const d)
      hαOpen hf (hse_to_qr f hse_f)⟩
  refine ⟨heq412_star, heq412_all, fun f hols ↦ ?_, hse_to_qr⟩
  rcases (isOLSOptimal_iff P Y Xvec (linClass d) f).mp hols with ⟨hfMem, hf, h2f, hmin_ols⟩
  obtain ⟨c₀, c, rfl⟩ := mem_linClass_iff.mp hfMem
  have hle_ols := hmin_ols (affineFn a₀ a) (affineFn_mem_linClass a₀ a) hfStar h2Star
  have hsq := l2_norm_sq_split P Y Xvec hX ε hfStar hmodel hindep hmean h2Star c₀ c hf h2f
  let u := h2Star.toLp (regResidual P Y Xvec (affineFn a₀ a) hfStar)
  let w := h2f.toLp (regResidual P Y Xvec (affineFn c₀ c) hf)
  change ‖w‖ ≤ ‖u‖ at hle_ols
  change ‖w‖ ^ 2 = ‖u‖ ^ 2 + ‖w - u‖ ^ 2 at hsq
  have hdiff_zero : w - u = 0 :=
    norm_eq_zero.mp (by nlinarith [norm_nonneg u, norm_nonneg w, norm_nonneg (w - u)])
  have hres_eq : regResidual P Y Xvec (affineFn c₀ c) hf =
      regResidual P Y Xvec (affineFn a₀ a) hfStar := by
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_sub w u, Lp.coeFn_zero ℝ 2 P, h2f.coeFn_toLp,
      h2Star.coeFn_toLp] with ω hsub h0 hw hu
    have hsub0 : (w - u) ω = 0 := by rw [hdiff_zero, h0, Pi.zero_apply]
    rw [hsub, Pi.sub_apply, hw, hu] at hsub0; linarith
  refine (isBMROptimal_iff P Y Xvec (linClass d) 0 (affineFn c₀ c)).mpr
    ⟨affineFn_mem_linClass c₀ c, hf, fun g hgMem hg ↦ ?_⟩
  rw [hres_eq]
  exact ((isBMROptimal_iff P Y Xvec (linClass d) 0 (affineFn a₀ a)).mp hseStar).2.2 g hgMem hg

/-- **Corollary 4.4 (Three-Regressions Solution Inclusion Chain)**
(`\label{cor:three regressions}`, `main.tex:1119-1133`,
eqs. `\label{eq: residual}`–`\label{eq: chain}`):
Under the true linear regression law `Y = f*(X) + ε` a.s. with `f* ∈ Lin(ℝ^d)`, `ε ⟂ᵢ X`,
`𝔼[ε] = 0`, and `L²`-integrable residuals, there exists an interior quantile level `α* ∈ (0, 1)`
with `α* ∈ [ℙ(ε < 0), ℙ(ε ≤ 0)]` satisfying Equation (4.12) (`0 = 𝔼[Z_f] ∈ VaR_{α*}(Z_f)`) for
`f*` and every `f ∈ S_se`, and the inclusion chain `S_ols ⊆ S_se ⊆ S_{α*}`. -/
theorem three_regressions_chain [IsProbabilityMeasure P] {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ))
    (hX : ∀ j : Fin d, MemLp (fun ω ↦ Xvec ω j) 1 P)
    (ε : Lp ℝ 1 P) {fStar : (Fin d → ℝ) → ℝ} (hfStarMem : fStar ∈ linClass d)
    (hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P)
    (hmodel : (Y : Ω → ℝ) =ᵐ[P] fun ω ↦ fStar (Xvec ω) + ε ω)
    (hindep : ProbabilityTheory.IndepFun ε Xvec P)
    (hmean : l1Mean P ε = 0)
    (h2Star : MemLp (regResidual P Y Xvec fStar hfStar) 2 P) :
    ∃ αStar ∈ Set.Ioo (0 : ℝ) 1,
      αStar ∈ Set.Icc (P.real {ω | ε ω < 0}) (P.real {ω | ε ω ≤ 0}) ∧
      (l1Mean P (regResidual P Y Xvec fStar hfStar) = 0 ∧
        (0 : ℝ) ∈ varInterval P αStar (regResidual P Y Xvec fStar hfStar)) ∧
      (∀ f : (Fin d → ℝ) → ℝ, isBMROptimal P Y Xvec (linClass d) 0 f →
        ∃ hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P,
          l1Mean P (regResidual P Y Xvec f hf) = 0 ∧
          (0 : ℝ) ∈ varInterval P αStar (regResidual P Y Xvec f hf)) ∧
      (∀ f : (Fin d → ℝ) → ℝ,
        isOLSOptimal P Y Xvec (linClass d) f → isBMROptimal P Y Xvec (linClass d) 0 f) ∧
      (∀ f : (Fin d → ℝ) → ℝ,
        isBMROptimal P Y Xvec (linClass d) 0 f → isQROptimal P Y Xvec (linClass d) αStar f) := by
  obtain ⟨αStar, hαOpen, hαStar⟩ := exists_alpha_Ioo_mem_Icc_of_l1Mean_zero P hmean
  obtain ⟨h412_star, h412_all, hols_se, hse_qr⟩ :=
    three_regressions_chain_at P Y Xvec hX ε hfStarMem hfStar hmodel hindep hmean h2Star
      hαStar hαOpen
  exact ⟨αStar, hαOpen, hαStar, h412_star, h412_all, hols_se, hse_qr⟩

private lemma varInterval_zero_unique_alpha_and_eq [IsProbabilityMeasure P]
    {Z : Lp ℝ 1 P} {αStar : ℝ} (hαOpen : αStar ∈ Set.Ioo (0 : ℝ) 1)
    (hvar0 : (0 : ℝ) ∈ varInterval P αStar Z) (hnoAtom : (P.map Z) {0} = 0) :
    (∀ α ∈ Set.Ioo (0 : ℝ) 1, (0 : ℝ) ∈ varInterval P α Z ↔ α = αStar) ∧
      (StrictMonoOn (cdf (P.map Z)) (cdf (P.map Z) ⁻¹' Set.Ioo 0 1) →
        varInterval P αStar Z = {0}) := by
  have hprob_map : IsProbabilityMeasure (P.map Z) := inferInstance
  have hpre0 : P ((Z : Ω → ℝ) ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable (L1.aemeasurable_coeFn Z) (measurableSet_singleton 0)]
    exact hnoAtom
  have hpre0_real : P.real {ω | Z ω = 0} = 0 := by
    simp only [Measure.real]
    change (P ((Z : Ω → ℝ) ⁻¹' {0})).toReal = 0
    rw [hpre0, ENNReal.toReal_zero]
  have hlt_eq_le : P.real {ω | Z ω < 0} = P.real {ω | Z ω ≤ 0} := by
    have hsplit : {ω | Z ω ≤ 0} = {ω | Z ω < 0} ∪ {ω | Z ω = 0} := by
      ext ω; simp [le_iff_lt_or_eq]
    have hdisj : Disjoint {ω | Z ω < 0} {ω | Z ω = 0} :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ ne_of_lt h1 h2
    have hmeas0 : MeasurableSet {ω | Z ω = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage (L1.measurable_coeFn Z)
    rw [hsplit, measureReal_union hdisj hmeas0, hpre0_real, add_zero]
  have hIcc := (mem_varInterval_iff_mem_Icc_real P hαOpen Z 0).mp hvar0
  have hle_eq : P.real {ω | Z ω ≤ 0} = αStar := le_antisymm (hlt_eq_le ▸ hIcc.1) hIcc.2
  have hcdf0 : cdf (P.map Z) 0 = αStar := by
    rw [Measure.cdf_map P Z (L1.aemeasurable_coeFn Z) 0]
    change P.real {ω | Z ω ≤ 0} = αStar
    exact hle_eq
  have hmap_lt0 : (P.map Z).real (Set.Iio 0) = αStar := by
    simp only [Measure.real]
    rw [Measure.map_apply_of_aemeasurable (L1.aemeasurable_coeFn Z) measurableSet_Iio]
    change P.real {ω | Z ω < 0} = αStar
    rw [hlt_eq_le, hle_eq]
  refine ⟨fun α hα ↦ ?_, fun hmono ↦ ?_⟩
  · rw [mem_varInterval_iff, varLower_apply, rvValueAtRisk_apply, valueAtRisk_apply,
      varUpper_apply, (P.map Z).quantile_le_iff hα.1 hα.2,
      (P.map Z).le_upperQuantile_iff hα.1 hα.2, hcdf0, hmap_lt0]
    exact ⟨fun ⟨hle, hge⟩ ↦ le_antisymm hle hge, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
  · have hlo : varLower P αStar Z = 0 := by
      rw [varLower_apply, rvValueAtRisk_apply, valueAtRisk_apply]
      exact (P.map Z).quantile_eq_of_cdf_eq hmono hcdf0 hαOpen
    have hhi : varUpper P αStar Z = 0 := by
      rw [varUpper_apply]
      exact (P.map Z).upperQuantile_eq_of_cdf_eq hmono hcdf0 hαOpen
    rw [varInterval_def, hlo, hhi, Set.Icc_self]

/-- **Corollary 4.4 (Atomless Residual Uniqueness and Three-Regressions Chain)**
(`\label{cor:three regressions}`, `main.tex:1119-1133`):
Under the hypotheses of `three_regressions_chain`, if the true residual law `P.map Z_{f*}` has
no atom at `0`, then:
1. `α* := P.real {ω | Z_{f*} ω ≤ 0}` lies in `(0, 1)` and is the unique level in `(0, 1)` with
   `0 ∈ varInterval P α Z_{f*}` (`l1Mean P Z_{f*} = 0`);
2. `S_ols ⊆ S_se ⊆ S_{α*}` holds at this unique level `α*`;
3. `cdf (P.map Z_{f*})` strictly increasing on its `(0, 1)`-locus yields
   `varInterval P α* Z_{f*} = {0}`;
4. every `f ∈ S_se` satisfies Equation (4.12) (`0 = 𝔼[Z_f] ∈ VaR_{α*}(Z_f)`), and whenever
   `(P.map Z_f) {0} = 0`, `α*` is likewise the unique level in `(0, 1)` with `0 ∈ VaR_α(Z_f)`
   (with `VaR_{α*}(Z_f) = {0}` when `cdf (P.map Z_f)` is strictly increasing on its
   `(0, 1)`-locus). -/
theorem three_regressions_chain_of_noAtoms [IsProbabilityMeasure P] {d : ℕ}
    (Y : Lp ℝ 1 P) (Xvec : Ω → (Fin d → ℝ))
    (hX : ∀ j : Fin d, MemLp (fun ω ↦ Xvec ω j) 1 P)
    (ε : Lp ℝ 1 P) {fStar : (Fin d → ℝ) → ℝ} (hfStarMem : fStar ∈ linClass d)
    (hfStar : MemLp (fun ω ↦ fStar (Xvec ω)) 1 P)
    (hmodel : (Y : Ω → ℝ) =ᵐ[P] fun ω ↦ fStar (Xvec ω) + ε ω)
    (hindep : ProbabilityTheory.IndepFun ε Xvec P)
    (hmean : l1Mean P ε = 0)
    (h2Star : MemLp (regResidual P Y Xvec fStar hfStar) 2 P)
    (hnoAtom0 : (P.map (regResidual P Y Xvec fStar hfStar)) {0} = 0) :
    let resStar := regResidual P Y Xvec fStar hfStar
    let αStar := P.real {ω | resStar ω ≤ 0}
    αStar ∈ Set.Ioo (0 : ℝ) 1 ∧
    (l1Mean P resStar = 0 ∧
      (0 : ℝ) ∈ varInterval P αStar resStar ∧
      (∀ α ∈ Set.Ioo (0 : ℝ) 1, 0 ∈ varInterval P α resStar ↔ α = αStar) ∧
      (StrictMonoOn (cdf (P.map resStar)) (cdf (P.map resStar) ⁻¹' Set.Ioo 0 1) →
        varInterval P αStar resStar = {0})) ∧
    ((∀ f : (Fin d → ℝ) → ℝ,
        isOLSOptimal P Y Xvec (linClass d) f → isBMROptimal P Y Xvec (linClass d) 0 f) ∧
      (∀ f : (Fin d → ℝ) → ℝ,
        isBMROptimal P Y Xvec (linClass d) 0 f → isQROptimal P Y Xvec (linClass d) αStar f)) ∧
    (∀ f : (Fin d → ℝ) → ℝ, isBMROptimal P Y Xvec (linClass d) 0 f →
      ∃ hf : MemLp (fun ω ↦ f (Xvec ω)) 1 P,
        l1Mean P (regResidual P Y Xvec f hf) = 0 ∧
        (0 : ℝ) ∈ varInterval P αStar (regResidual P Y Xvec f hf) ∧
        ((P.map (regResidual P Y Xvec f hf)) {0} = 0 →
          (∀ α ∈ Set.Ioo (0 : ℝ) 1,
            0 ∈ varInterval P α (regResidual P Y Xvec f hf) ↔ α = αStar) ∧
          (StrictMonoOn (cdf (P.map (regResidual P Y Xvec f hf)))
              (cdf (P.map (regResidual P Y Xvec f hf)) ⁻¹' Set.Ioo 0 1) →
            varInterval P αStar (regResidual P Y Xvec f hf) = {0}))) := by
  dsimp only
  obtain ⟨a₀, a, rfl⟩ := mem_linClass_iff.mp hfStarMem
  have hresStar_eq_ε : regResidual P Y Xvec (affineFn a₀ a) hfStar = ε := by
    rw [Lp.ext_iff]
    filter_upwards [regResidual_coeFn P Y Xvec (affineFn a₀ a) hfStar, hmodel] with ω h1 h2
    rw [h1, h2]; ring
  set resStar := regResidual P Y Xvec (affineFn a₀ a) hfStar
  set αStar := P.real {ω | resStar ω ≤ 0}
  have hprob_map : IsProbabilityMeasure (P.map resStar) := inferInstance
  have hpre0 : P ((resStar : Ω → ℝ) ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable (L1.aemeasurable_coeFn resStar)
      (measurableSet_singleton 0)]
    exact hnoAtom0
  have hpre0_real : P.real {ω | resStar ω = 0} = 0 := by
    simp only [Measure.real]
    change (P ((resStar : Ω → ℝ) ⁻¹' {0})).toReal = 0
    rw [hpre0, ENNReal.toReal_zero]
  have hlt_eq_le : P.real {ω | resStar ω < 0} = αStar := by
    have hsplit : {ω | resStar ω ≤ 0} = {ω | resStar ω < 0} ∪ {ω | resStar ω = 0} := by
      ext ω; simp [le_iff_lt_or_eq]
    have hdisj : Disjoint {ω | resStar ω < 0} {ω | resStar ω = 0} :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ ne_of_lt h1 h2
    have hmeas0 : MeasurableSet {ω | resStar ω = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage (L1.measurable_coeFn resStar)
    dsimp only [αStar]
    rw [hsplit, measureReal_union hdisj hmeas0, hpre0_real, add_zero]
  have hmean_res : l1Mean P resStar = 0 := by rw [hresStar_eq_ε, hmean]
  have hα0_lt : 0 < αStar := by
    refine lt_of_le_of_ne measureReal_nonneg (Ne.symm fun h0 ↦ ?_)
    have hnull : P {ω | resStar ω ≤ 0} = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top P _)).mp h0
    have hpos_ae : ∀ᵐ ω ∂P, 0 < resStar ω := by
      rw [ae_iff]; convert hnull using 2; ext ω; simp
    have hnonneg_ae : (0 : Ω → ℝ) ≤ᵐ[P] resStar := hpos_ae.mono fun _ h ↦ h.le
    have hint0 : ∫ ω, resStar ω ∂P = 0 := by rwa [← l1Mean_apply]
    have hae0 : (resStar : Ω → ℝ) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg_ae (L1.integrable_coeFn resStar)).mp hint0
    have hfalse_ae : ∀ᵐ ω ∂P, False := by
      filter_upwards [hpos_ae, hae0] with ω hpos heq
      rw [Pi.zero_apply] at heq; linarith
    have huniv0 : P Set.univ = 0 := by
      have h := ae_iff.mp hfalse_ae
      convert h using 2; ext ω; simp
    simp [measure_univ (μ := P)] at huniv0
  have hα_lt1 : αStar < 1 := by
    refine lt_of_le_of_ne (by rw [← probReal_univ (μ := P)]; exact measureReal_mono (subset_univ _))
      fun h1 ↦ ?_
    have hcompl : P.real ({ω | resStar ω ≤ 0}ᶜ) = 0 := by
      rw [measureReal_compl (measurableSet_le (L1.measurable_coeFn resStar) measurable_const),
        probReal_univ]
      change 1 - αStar = 0
      rw [h1, sub_self]
    have hnull : P ({ω | resStar ω ≤ 0}ᶜ) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top P _)).mp hcompl
    have hle_ae : ∀ᵐ ω ∂P, resStar ω ≤ 0 := by
      rw [ae_iff]; convert hnull using 2
    have hneg_nonneg : (0 : Ω → ℝ) ≤ᵐ[P] fun ω ↦ -resStar ω :=
      hle_ae.mono fun _ h ↦ neg_nonneg.mpr h
    have hint0 : ∫ ω, (-resStar ω) ∂P = 0 := by
      rw [integral_neg, ← l1Mean_apply, hmean_res, neg_zero]
    have hae0 : (fun ω ↦ -resStar ω) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hneg_nonneg (L1.integrable_coeFn resStar).neg).mp hint0
    have hzero_ae : ∀ᵐ ω ∂P, resStar ω = 0 := hae0.mono fun ω h ↦ by
      rw [Pi.zero_apply] at h; linarith
    have hfalse_ae : ∀ᵐ ω ∂P, False := by
      have hne0_ae : ∀ᵐ ω ∂P, resStar ω ≠ 0 := by
        rw [ae_iff]; convert hpre0 using 2; ext ω; simp
      filter_upwards [hzero_ae, hne0_ae] with ω h0 hne
      exact hne h0
    have huniv0 : P Set.univ = 0 := by
      have h := ae_iff.mp hfalse_ae
      convert h using 2; ext ω; simp
    simp [measure_univ (μ := P)] at huniv0
  have hαOpen : αStar ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα0_lt, hα_lt1⟩
  have hαIcc : αStar ∈ Set.Icc (P.real {ω | ε ω < 0}) (P.real {ω | ε ω ≤ 0}) := by
    have hres_lt : P.real {ω | resStar ω < 0} = P.real {ω | ε ω < 0} := by rw [hresStar_eq_ε]
    have hres_le : P.real {ω | resStar ω ≤ 0} = P.real {ω | ε ω ≤ 0} := by rw [hresStar_eq_ε]
    rw [← hres_lt, ← hres_le, hlt_eq_le]
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨h412_star, h412_all, hols_se, hse_qr⟩ :=
    three_regressions_chain_at P Y Xvec hX ε (affineFn_mem_linClass a₀ a) hfStar
      hmodel hindep hmean h2Star hαIcc hαOpen
  obtain ⟨huniq_star, heq_star⟩ :=
    varInterval_zero_unique_alpha_and_eq P hαOpen h412_star.2 hnoAtom0
  refine ⟨hαOpen, ⟨h412_star.1, h412_star.2, huniq_star, heq_star⟩, ⟨hols_se, hse_qr⟩,
    fun f hse_f ↦ ?_⟩
  obtain ⟨hf, hmean_f, hvar_f⟩ := h412_all f hse_f
  exact ⟨hf, hmean_f, hvar_f, fun hnoAtom_f ↦
    varInterval_zero_unique_alpha_and_eq P hαOpen hvar_f hnoAtom_f⟩

end LinearRegression

end Papers.arxiv_2603_26901
