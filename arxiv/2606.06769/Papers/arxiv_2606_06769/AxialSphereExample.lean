module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Sequential testing of
   conditionally constrained hypotheses", arXiv:2606.06769 (v2),
   https://arxiv.org/abs/2606.06769v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06769.AxialSphereBase

import Papers.arxiv_2606_06769.MinimalCompleteClass

/-!
# Axial Concentration on the Sphere (`sec:examples`, `app:axial`)

Main results for Section 6 ("Axial concentration on the sphere", `main.tex:370-391`) and
Appendix A (`app:axial`, `main.tex:413-463`) of `arXiv:2606.06769v2`, verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Regime `1 / 2 ≤ ρ < 1`: `σ_{Φ, S}(A) = ρ a₁ + (1 - ρ) a₂`,
  `Λ_{Φ, S} = {A : ρ (a₁ - a₂) + (a₂ - a₃) ≤ 1}`, `Λ_{Φ, S}^⋆ = {A ∈ Λ_{Φ, S} : a₂ = a₃} ⊂ Λ`,
  strict inclusions `ℰ_{Λ^⋆} ⊂ ℰ_Λ` and `ℰ_{Λ^⋆}^∞ ⊂ ℰ_Λ^∞`, and rank-one parametrization
  `ℰ_{Λ^⋆} = {e_{β, u} : u ∈ 𝕊², β ∈ [0, 1 / ρ]}` via a 5-point discrete test measure.
- Regime `1 / 3 ≤ ρ < 1 / 2`: `σ_{Φ, S}(A) = ρ (a₁ + a₂) + (1 - 2 ρ) a₃`,
  `Λ_{Φ, S}^⋆ = Λ_{Φ, S} = {A : ρ (a₁ + a₂ - 2 a₃) ≤ 1}`, `ℰ_{Λ^⋆}^∞ = ℰ_Λ^∞`, and rank-two
  parametrization `ℰ_{Λ^⋆} = {e_{β, γ, u, v} : u ⊥ v ∈ 𝕊², β, γ ≥ 0, β + γ ≤ 1 / ρ}` via a
  7-point discrete test measure (uniformly valid at `ρ = 1 / 3`).
- Minimal completeness of `ℰ_{Λ_{Φ, S}^⋆}` and `ℰ_{Λ_{Φ, S}^⋆}^∞` (`prop:mcc`).
-/

public section

open Filter MeasureTheory Matrix Set
open scoped ENNReal

namespace Papers.arxiv_2606_06769

/-! ### Private Discrete Measure, Pointwise Equality, and Spectral-Triple Helpers -/

section LocalHelpers

private lemma norm_signedComb {u₁ u₂ u₃ : Sphere2}
    (h12 : u₁.1 ⬝ᵥ u₂.1 = 0) (h13 : u₁.1 ⬝ᵥ u₃.1 = 0) (h23 : u₂.1 ⬝ᵥ u₃.1 = 0)
    {c₁ c₂ c₃ : ℝ} (hc : c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 = 1) (s₁ s₂ s₃ : ℝ)
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1) :
    ((s₁ * c₁) • u₁.1 + (s₂ * c₂) • u₂.1 + (s₃ * c₃) • u₃.1) ⬝ᵥ
      ((s₁ * c₁) • u₁.1 + (s₂ * c₂) • u₂.1 + (s₃ * c₃) • u₃.1) = 1 := by
  have h21 : u₂.1 ⬝ᵥ u₁.1 = 0 := by rw [dotProduct_comm]; exact h12
  have h31 : u₃.1 ⬝ᵥ u₁.1 = 0 := by rw [dotProduct_comm]; exact h13
  have h32 : u₃.1 ⬝ᵥ u₂.1 = 0 := by rw [dotProduct_comm]; exact h23
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    dotProduct_self_sphere2, h12, h13, h23, h21, h31, h32]
  nlinarith

private noncomputable def finDiscreteMeasure {X : Type*} [MeasurableSpace X] {k : ℕ}
    (w : Fin k → ℝ) (pts : Fin k → X) : Measure X :=
  Measure.sum fun i : Fin k ↦ ENNReal.ofReal (w i) • Measure.dirac (pts i)

private lemma isProbabilityMeasure_finDiscreteMeasure {X : Type*} [MeasurableSpace X] {k : ℕ}
    {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (pts : Fin k → X) :
    IsProbabilityMeasure (finDiscreteMeasure w pts) := by
  refine ⟨?_⟩
  rw [finDiscreteMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw i), hsum, ENNReal.ofReal_one]

private lemma finDiscreteMeasure_singleton_ge {X : Type*} [MeasurableSpace X] {k : ℕ}
    (w : Fin k → ℝ) (pts : Fin k → X) (i : Fin k) :
    ENNReal.ofReal (w i) ≤ finDiscreteMeasure w pts {pts i} := by
  have hle := Measure.le_sum (fun j : Fin k ↦ ENNReal.ofReal (w j) • Measure.dirac (pts j)) i
    {pts i}
  rw [smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton (pts i)), smul_eq_mul, mul_one]
    at hle
  exact hle

private lemma integrable_finDiscreteMeasure {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {k : ℕ} (w : Fin k → ℝ) (pts : Fin k → X) {f : X → E}
    (hf : StronglyMeasurable f) :
    Integrable f (finDiscreteMeasure w pts) := by
  refine integrable_sum_measure (fun i ↦ ?_) Summable.of_finite
  exact (integrable_dirac' hf (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma integral_finDiscreteMeasure {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {k : ℕ} {w : Fin k → ℝ}
    (hw : ∀ i, 0 ≤ w i) (pts : Fin k → X) {f : X → E} (hf : StronglyMeasurable f) :
    ∫ x, f x ∂(finDiscreteMeasure w pts) = ∑ i : Fin k, w i • f (pts i) := by
  rw [finDiscreteMeasure, integral_sum_measure (integrable_finDiscreteMeasure w pts hf),
    tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, integral_dirac' f (pts i) hf, ENNReal.toReal_ofReal (hw i)]

private lemma lintegral_finDiscreteMeasure {X : Type*} [MeasurableSpace X] {k : ℕ}
    (w : Fin k → ℝ) (pts : Fin k → X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(finDiscreteMeasure w pts) = ∑ i : Fin k, ENNReal.ofReal (w i) * f (pts i) := by
  rw [finDiscreteMeasure, lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac' (pts i) hf, smul_eq_mul]

private lemma eq_at_of_lintegral_eq_one_of_pos_singleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {P : Measure X} [IsProbabilityMeasure P] {E E' : X → ℝ≥0∞}
    (hE_meas : Measurable E) (hE'_meas : Measurable E') (hE_le : ∀ y, E y ≤ E' y)
    (hE_int : ∫⁻ y, E y ∂P = 1) (hE'_int : ∫⁻ y, E' y ∂P ≤ 1) {x : X} (_hEx_top : E x ≠ ⊤)
    (hP_pos : 0 < P {x}) :
    E' x = E x := by
  refine le_antisymm ?_ (hE_le x)
  by_contra! hlt
  have hs_sing (f : X → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ y in ({x} : Set X), f y ∂P = P {x} * f x := by
    rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac' x hf]; rfl
  have hstrict_sing : ∫⁻ y in ({x} : Set X), E y ∂P < ∫⁻ y in ({x} : Set X), E' y ∂P := by
    rw [hs_sing E hE_meas, hs_sing E' hE'_meas]
    exact ENNReal.mul_lt_mul_right hP_pos.ne' (measure_ne_top P {x}) hlt
  have hcompl_ne_top : ∫⁻ y in ({x} : Set X)ᶜ, E y ∂P ≠ ⊤ :=
    ((setLIntegral_le_lintegral _ _).trans_eq hE_int |>.trans_lt ENNReal.one_lt_top).ne
  have hsum_lt : ∫⁻ y, E y ∂P < ∫⁻ y, E' y ∂P := by
    rw [← lintegral_add_compl E (measurableSet_singleton x),
      ← lintegral_add_compl E' (measurableSet_singleton x)]
    exact ENNReal.add_lt_add_of_lt_of_le hcompl_ne_top hstrict_sing
      (setLIntegral_mono_ae' (measurableSet_singleton x).compl
        (Eventually.of_forall fun y _ ↦ hE_le y))
  rw [hE_int] at hsum_lt
  exact not_lt_of_ge hE'_int hsum_lt

private lemma vecMulVec_mulVec (u x : Fin 3 → ℝ) :
    Matrix.vecMulVec u u *ᵥ x = (u ⬝ᵥ x) • u := by
  ext i
  simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

private lemma dotProduct_vecMulVec_mulVec (u x : Fin 3 → ℝ) :
    x ⬝ᵥ (Matrix.vecMulVec u u *ᵥ x) = (u ⬝ᵥ x) ^ 2 := by
  rw [vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm x u, sq]

private lemma trace_vecMulVec_mul3 (u : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (Matrix.vecMulVec u u * M).trace = u ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.trace_mul_comm]
  have h : M * Matrix.vecMulVec u u = Matrix.vecMulVec (M *ᵥ u) u := by
    ext i k
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
      mul_assoc]
  rw [h, Matrix.trace_vecMulVec, dotProduct_comm]

private lemma spectral3_isSymm (u : Fin 3 → Sphere2) (a₁ a₂ a₃ : ℝ) :
    (a₁ • Matrix.vecMulVec (u 0).1 (u 0).1 + a₂ • Matrix.vecMulVec (u 1).1 (u 1).1 +
      a₃ • Matrix.vecMulVec (u 2).1 (u 2).1).IsSymm :=
  (((isSymm_vecMulVec_self _).smul a₁).add ((isSymm_vecMulVec_self _).smul a₂)).add
    ((isSymm_vecMulVec_self _).smul a₃)

private lemma spectral3_trace_mul (u : Fin 3 → Sphere2) (a₁ a₂ a₃ : ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ((a₁ • Matrix.vecMulVec (u 0).1 (u 0).1 + a₂ • Matrix.vecMulVec (u 1).1 (u 1).1 +
      a₃ • Matrix.vecMulVec (u 2).1 (u 2).1) * M).trace =
      a₁ * ((u 0).1 ⬝ᵥ M *ᵥ (u 0).1) + a₂ * ((u 1).1 ⬝ᵥ M *ᵥ (u 1).1) +
        a₃ * ((u 2).1 ⬝ᵥ M *ᵥ (u 2).1) := by
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    trace_vecMulVec_mul3]

private lemma spectral3_quad (u : Fin 3 → Sphere2) (a₁ a₂ a₃ : ℝ) (x : Sphere2) :
    x.1 ⬝ᵥ ((a₁ • Matrix.vecMulVec (u 0).1 (u 0).1 + a₂ • Matrix.vecMulVec (u 1).1 (u 1).1 +
      a₃ • Matrix.vecMulVec (u 2).1 (u 2).1) *ᵥ x.1) =
      a₁ * ((u 0).1 ⬝ᵥ x.1) ^ 2 + a₂ * ((u 1).1 ⬝ᵥ x.1) ^ 2 + a₃ * ((u 2).1 ⬝ᵥ x.1) ^ 2 := by
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, dotProduct_vecMulVec_mulVec]

private lemma spectral3_ge_min_eig {u : Fin 3 → Sphere2}
    (horth : ∀ i j : Fin 3, i ≠ j → (u i).1 ⬝ᵥ (u j).1 = 0)
    {a₁ a₂ a₃ : ℝ} (ha12 : a₂ ≤ a₁) (ha23 : a₃ ≤ a₂) (x : Sphere2) :
    a₃ ≤ x.1 ⬝ᵥ ((a₁ • Matrix.vecMulVec (u 0).1 (u 0).1 +
      a₂ • Matrix.vecMulVec (u 1).1 (u 1).1 +
      a₃ • Matrix.vecMulVec (u 2).1 (u 2).1) *ᵥ x.1) := by
  rw [spectral3_quad]
  have hsum := sum_sq_dotProduct_eq_one_of_orthonormal horth x
  have h13 : a₃ ≤ a₁ := ha23.trans ha12
  have h_eq : a₃ = a₃ * (((u 0).1 ⬝ᵥ x.1) ^ 2 + ((u 1).1 ⬝ᵥ x.1) ^ 2 +
      ((u 2).1 ⬝ᵥ x.1) ^ 2) := by rw [hsum, mul_one]
  nlinarith [sq_nonneg ((u 0).1 ⬝ᵥ x.1), sq_nonneg ((u 1).1 ⬝ᵥ x.1),
    sq_nonneg ((u 2).1 ⬝ᵥ x.1)]

end LocalHelpers

/-! ### Case `1 / 2 ≤ ρ < 1` (`main.tex:379-384, 424-446`) -/

section CaseGeHalf

private lemma supportFun_spectral3_ge_half {ρ : ℝ} (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ ≤ 1)
    {u : Fin 3 → Sphere2} (horth : ∀ i j : Fin 3, i ≠ j → (u i).1 ⬝ᵥ (u j).1 = 0)
    {a₁ a₂ a₃ : ℝ} (ha12 : a₂ ≤ a₁) (ha23 : a₃ ≤ a₂) :
    supportFun axialPhi (axialConstraintSet ρ)
        (symPack (a₁ • Matrix.vecMulVec (u 0).1 (u 0).1 +
          a₂ • Matrix.vecMulVec (u 1).1 (u 1).1 +
          a₃ • Matrix.vecMulVec (u 2).1 (u 2).1)) =
      ((ρ * a₁ + (1 - ρ) * a₂ : ℝ) : EReal) := by
  have hA_symm := spectral3_isSymm u a₁ a₂ a₃
  have hρ_ge : 1 / 3 ≤ ρ := by linarith
  rw [supportFun_apply, axialConstraintSet_inter_affineSpan hρ_ge]
  refine le_antisymm (iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
  · let M := symUnpack y
    have hM_symm : M.IsSymm := isSymm_symUnpack y
    obtain ⟨hy_psd, hy_tr, hy_le⟩ := (mem_axialConstraintSet_iff ρ y).mp hy
    rw [← symPack_symUnpack y, symPack_dotProduct_symPack hA_symm hM_symm, spectral3_trace_mul]
    have hq0_le : (u 0).1 ⬝ᵥ M *ᵥ (u 0).1 ≤ ρ := by
      have h := (posSemidef_le_smul_one_iff hM_symm).mp hy_le (u 0).1
      simpa only [dotProduct_self_sphere2, mul_one] using h
    have hq2_nn : 0 ≤ (u 2).1 ⬝ᵥ M *ᵥ (u 2).1 := by
      simpa only [star_trivial] using hy_psd.dotProduct_mulVec_nonneg (u 2).1
    have hsum_q := (sum_dotProduct_mulVec_orthonormal horth M).trans hy_tr
    have hb : 0 ≤ a₁ - a₂ := sub_nonneg.mpr ha12
    have hc : 0 ≤ a₂ - a₃ := sub_nonneg.mpr ha23
    have hid : a₁ * ((u 0).1 ⬝ᵥ M *ᵥ (u 0).1) + a₂ * ((u 1).1 ⬝ᵥ M *ᵥ (u 1).1) +
        a₃ * ((u 2).1 ⬝ᵥ M *ᵥ (u 2).1) =
        a₂ * ((u 0).1 ⬝ᵥ M *ᵥ (u 0).1 + (u 1).1 ⬝ᵥ M *ᵥ (u 1).1 + (u 2).1 ⬝ᵥ M *ᵥ (u 2).1) +
          (a₁ - a₂) * ((u 0).1 ⬝ᵥ M *ᵥ (u 0).1) -
          (a₂ - a₃) * ((u 2).1 ⬝ᵥ M *ᵥ (u 2).1) := by ring
    rw [hid, hsum_q]; nlinarith
  · let Mstar : Matrix (Fin 3) (Fin 3) ℝ :=
      ρ • Matrix.vecMulVec (u 0).1 (u 0).1 + (1 - ρ) • Matrix.vecMulVec (u 1).1 (u 1).1
    have hMstar_symm : Mstar.IsSymm :=
      ((isSymm_vecMulVec_self _).smul ρ).add ((isSymm_vecMulVec_self _).smul (1 - ρ))
    have hMstar_psd : Mstar.PosSemidef :=
      ((posSemidef_vecMulVec_self _).smul (by linarith)).add
        ((posSemidef_vecMulVec_self _).smul (by linarith))
    have hMstar_tr : Mstar.trace = 1 := by
      simp only [Mstar, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_vecMulVec_sphere2]
      ring
    have hMstar_le : (ρ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Mstar).PosSemidef := by
      have hone := sum_vecMulVec_eq_one_of_orthonormal horth
      rw [Fin.sum_univ_three] at hone
      have heq : ρ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Mstar =
          (2 * ρ - 1) • Matrix.vecMulVec (u 1).1 (u 1).1 +
            ρ • Matrix.vecMulVec (u 2).1 (u 2).1 := by
        rw [← hone]; dsimp [Mstar]; ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [heq]
      exact ((posSemidef_vecMulVec_self _).smul (by linarith)).add
        ((posSemidef_vecMulVec_self _).smul (by linarith))
    have hmem : symPack Mstar ∈ axialConstraintSet ρ :=
      (symPack_mem_axialConstraintSet_iff ρ hMstar_symm).mpr ⟨hMstar_psd, hMstar_tr, hMstar_le⟩
    have hval : symPack (a₁ • Matrix.vecMulVec (u 0).1 (u 0).1 +
          a₂ • Matrix.vecMulVec (u 1).1 (u 1).1 +
          a₃ • Matrix.vecMulVec (u 2).1 (u 2).1) ⬝ᵥ symPack Mstar =
        ρ * a₁ + (1 - ρ) * a₂ := by
      rw [symPack_dotProduct_symPack hA_symm hMstar_symm, spectral3_trace_mul]
      have h0 : (u 0).1 ⬝ᵥ Mstar *ᵥ (u 0).1 = ρ := by
        simp only [Mstar, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul, dotProduct_self_sphere2, horth 0 1 (by decide),
          mul_zero, add_zero, mul_one]
      have h1 : (u 1).1 ⬝ᵥ Mstar *ᵥ (u 1).1 = 1 - ρ := by
        simp only [Mstar, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul, dotProduct_self_sphere2, horth 1 0 (by decide),
          mul_zero, zero_add, mul_one]
      have h2 : (u 2).1 ⬝ᵥ Mstar *ᵥ (u 2).1 = 0 := by
        simp only [Mstar, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul, horth 2 0 (by decide), horth 2 1 (by decide),
          mul_zero, add_zero]
      rw [h0, h1, h2]; ring
    have hle := le_biSup (fun z : Fin (symDim 3) → ℝ ↦
      ((symPack (a₁ • Matrix.vecMulVec (u 0).1 (u 0).1 +
        a₂ • Matrix.vecMulVec (u 1).1 (u 1).1 +
        a₃ • Matrix.vecMulVec (u 2).1 (u 2).1) ⬝ᵥ z : ℝ) : EReal)) hmem
    rwa [hval] at hle

private lemma mem_affineParamSet_spectral3_iff_ge_half {ρ : ℝ} (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ ≤ 1)
    {u : Fin 3 → Sphere2} (horth : ∀ i j : Fin 3, i ≠ j → (u i).1 ⬝ᵥ (u j).1 = 0)
    {a₁ a₂ a₃ : ℝ} (ha12 : a₂ ≤ a₁) (ha23 : a₃ ≤ a₂) :
    symPack (a₁ • Matrix.vecMulVec (u 0).1 (u 0).1 + a₂ • Matrix.vecMulVec (u 1).1 (u 1).1 +
        a₃ • Matrix.vecMulVec (u 2).1 (u 2).1) ∈ affineParamSet axialPhi (axialConstraintSet ρ) ↔
      ρ * (a₁ - a₂) + (a₂ - a₃) ≤ 1 := by
  have hA_symm := spectral3_isSymm u a₁ a₂ a₃
  have hsup := supportFun_spectral3_ge_half hρ1 hρ2 horth ha12 ha23
  have hρ_ge : 1 / 3 ≤ ρ := by linarith
  rw [mem_affineParamSet_iff, axial_effDomain_eq_univ hρ_ge]
  simp only [Set.mem_univ, forall_const]
  simp_rw [hsup, EReal.coe_le_coe_iff, symPack_dotProduct_axialPhi hA_symm]
  constructor
  · intro h
    have hu2 := h (u 2)
    rw [spectral3_quad, horth 0 2 (by decide), horth 1 2 (by decide), dotProduct_self_sphere2 (u 2)]
      at hu2
    linarith
  · intro hle x
    have ha3_le := spectral3_ge_min_eig horth ha12 ha23 x
    linarith

private lemma singleAffineEVar_spectral3_ge_half {ρ : ℝ} (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ ≤ 1)
    {u : Fin 3 → Sphere2} (horth : ∀ i j : Fin 3, i ≠ j → (u i).1 ⬝ᵥ (u j).1 = 0)
    {a₁ a₂ a₃ : ℝ} (ha12 : a₂ ≤ a₁) (ha23 : a₃ ≤ a₂) (x : Sphere2) :
    singleAffineEVar axialPhi (axialConstraintSet ρ)
        (symPack (a₁ • Matrix.vecMulVec (u 0).1 (u 0).1 + a₂ • Matrix.vecMulVec (u 1).1 (u 1).1 +
          a₃ • Matrix.vecMulVec (u 2).1 (u 2).1)) x =
      ENNReal.ofReal (1 + (a₁ - a₂) * (((u 0).1 ⬝ᵥ x.1) ^ 2 - ρ) -
        (a₂ - a₃) * ((u 2).1 ⬝ᵥ x.1) ^ 2) := by
  have hA_symm := spectral3_isSymm u a₁ a₂ a₃
  have hρ_ge : 1 / 3 ≤ ρ := by linarith
  have hx : x ∈ effDomain axialPhi (axialConstraintSet ρ) := by
    rw [axial_effDomain_eq_univ hρ_ge]; exact Set.mem_univ x
  have hsup := supportFun_spectral3_ge_half hρ1 hρ2 horth ha12 ha23
  rw [singleAffineEVar_of_mem_of_ne hx (by rw [hsup]; exact EReal.coe_ne_bot _)
    (by rw [hsup]; exact EReal.coe_ne_top _), hsup, EReal.toReal_coe,
    symPack_dotProduct_axialPhi hA_symm, spectral3_quad]
  have hsum := sum_sq_dotProduct_eq_one_of_orthonormal horth x
  have hu1 : ((u 1).1 ⬝ᵥ x.1) ^ 2 = 1 - ((u 0).1 ⬝ᵥ x.1) ^ 2 - ((u 2).1 ⬝ᵥ x.1) ^ 2 := by linarith
  rw [hu1]; congr 1; ring

/-- Support function for `1 / 2 ≤ ρ < 1`: `σ_{Φ, S}(A) = ρ a₁ + (1 - ρ) a₂`
(`main.tex:379, 426`). -/
theorem axial_supportFun_ge_half {ρ : ℝ} (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ < 1)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    supportFun axialPhi (axialConstraintSet ρ) (symPack A) =
      ((ρ * sym3EigDesc hA 0 + (1 - ρ) * sym3EigDesc hA 1 : ℝ) : EReal) := by
  have horth : ∀ i j : Fin 3, i ≠ j → (sym3EigVec hA i).1 ⬝ᵥ (sym3EigVec hA j).1 = 0 :=
    fun _ _ hij ↦ sym3EigVec_dotProduct_eq_zero_of_ne hA hij
  have h := supportFun_spectral3_ge_half hρ1 hρ2.le horth
    (sym3EigDesc_one_le_zero hA) (sym3EigDesc_two_le_one hA)
  rwa [← eq_sum_sym3EigDesc_vecMulVec hA] at h

/-- Affine parameter set for `1 / 2 ≤ ρ < 1`: `Λ_{Φ, S} = {A : ρ (a₁ - a₂) + (a₂ - a₃) ≤ 1}`
(`main.tex:379, 429`). -/
theorem axial_mem_affineParamSet_iff_ge_half {ρ : ℝ} (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ < 1)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    symPack A ∈ affineParamSet axialPhi (axialConstraintSet ρ) ↔
      ρ * (sym3EigDesc hA 0 - sym3EigDesc hA 1) + (sym3EigDesc hA 1 - sym3EigDesc hA 2) ≤ 1 := by
  have horth : ∀ i j : Fin 3, i ≠ j → (sym3EigVec hA i).1 ⬝ᵥ (sym3EigVec hA j).1 = 0 :=
    fun _ _ hij ↦ sym3EigVec_dotProduct_eq_zero_of_ne hA hij
  have h := mem_affineParamSet_spectral3_iff_ge_half hρ1 hρ2.le horth
    (sym3EigDesc_one_le_zero hA) (sym3EigDesc_two_le_one hA)
  rwa [← eq_sum_sym3EigDesc_vecMulVec hA] at h

/-- Explicit affine e-variable formula for `1 / 2 ≤ ρ < 1` (`main.tex:380, 431`). -/
theorem axial_singleAffineEVar_ge_half {ρ : ℝ} (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ < 1)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (x : Sphere2) :
    singleAffineEVar axialPhi (axialConstraintSet ρ) (symPack A) x =
      ENNReal.ofReal (1 + (sym3EigDesc hA 0 - sym3EigDesc hA 1) *
          (((sym3EigVec hA 0).1 ⬝ᵥ x.1) ^ 2 - ρ) -
        (sym3EigDesc hA 1 - sym3EigDesc hA 2) * ((sym3EigVec hA 2).1 ⬝ᵥ x.1) ^ 2) := by
  have horth : ∀ i j : Fin 3, i ≠ j → (sym3EigVec hA i).1 ⬝ᵥ (sym3EigVec hA j).1 = 0 :=
    fun _ _ hij ↦ sym3EigVec_dotProduct_eq_zero_of_ne hA hij
  have h := singleAffineEVar_spectral3_ge_half hρ1 hρ2.le horth
    (sym3EigDesc_one_le_zero hA) (sym3EigDesc_two_le_one hA) x
  rwa [← eq_sum_sym3EigDesc_vecMulVec hA] at h

private lemma axialRankOneEVar_eq_singleAffineEVar {ρ : ℝ} (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ < 1)
    (u : Sphere2) {β : ℝ} (hβ0 : 0 ≤ β) :
    axialRankOneEVar ρ β u =
      singleAffineEVar axialPhi (axialConstraintSet ρ) (symPack (β • Matrix.vecMulVec u.1 u.1))
        := by
  obtain ⟨v, w, huv, huw, hvw⟩ := extend_orthonormal_single u
  let frame : Fin 3 → Sphere2 := ![u, v, w]
  have horth := orthonormal_triple_of_pairwise huv huw hvw
  have hA : β • Matrix.vecMulVec u.1 u.1 =
      β • Matrix.vecMulVec (frame 0).1 (frame 0).1 +
        (0 : ℝ) • Matrix.vecMulVec (frame 1).1 (frame 1).1 +
        (0 : ℝ) • Matrix.vecMulVec (frame 2).1 (frame 2).1 := by simp [frame]
  ext x
  rw [hA, singleAffineEVar_spectral3_ge_half hρ1 hρ2.le horth hβ0 le_rfl x, axialRankOneEVar_apply]
  simp

private lemma axialRankOneEVar_isSingleEVar {ρ : ℝ} (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ < 1)
    (u : Sphere2) {β : ℝ} (hβ0 : 0 ≤ β) (hβρ : β ≤ 1 / ρ) :
    symPack (β • Matrix.vecMulVec u.1 u.1) ∈ affineParamSet axialPhi (axialConstraintSet ρ) ∧
      IsSingleEVar (singleHyp axialPhi (axialConstraintSet ρ)) (axialRankOneEVar ρ β u) := by
  obtain ⟨v, w, huv, huw, hvw⟩ := extend_orthonormal_single u
  let frame : Fin 3 → Sphere2 := ![u, v, w]
  have horth := orthonormal_triple_of_pairwise huv huw hvw
  have hA : β • Matrix.vecMulVec u.1 u.1 =
      β • Matrix.vecMulVec (frame 0).1 (frame 0).1 +
        (0 : ℝ) • Matrix.vecMulVec (frame 1).1 (frame 1).1 +
        (0 : ℝ) • Matrix.vecMulVec (frame 2).1 (frame 2).1 := by simp [frame]
  have hmem : symPack (β • Matrix.vecMulVec u.1 u.1) ∈
      affineParamSet axialPhi (axialConstraintSet ρ) := by
    rw [hA, mem_affineParamSet_spectral3_iff_ge_half hρ1 hρ2.le horth hβ0 le_rfl]
    have hρ_pos : 0 < ρ := by linarith
    have hmul : ρ * β ≤ 1 := calc
      ρ * β ≤ ρ * (1 / ρ) := mul_le_mul_of_nonneg_left hβρ hρ_pos.le
      _ = 1 := mul_one_div_cancel hρ_pos.ne'
    linarith
  have : StandardBorelSpace Sphere2 := standardBorelSpace_sphere2
  have hevar := isSingleEVar_singleAffineEVar measurable_axialPhi (axialConstraintSet_convex ρ) hmem
  rw [← axialRankOneEVar_eq_singleAffineEVar hρ1 hρ2 u hβ0] at hevar
  exact ⟨hmem, hevar⟩

private lemma fivePoint_testMeasure_ge_half {ρ : ℝ} (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ < 1)
    (u₁ x : Sphere2) {β : ℝ} (hβ0 : 0 ≤ β) (hβρ : β ≤ 1 / ρ) :
    ∃ P : Measure Sphere2, P ∈ singleHyp axialPhi (axialConstraintSet ρ) ∧ 0 < P {x} ∧
      ∫⁻ y, axialRankOneEVar ρ β u₁ y ∂P = 1 := by
  obtain ⟨v₀, w₀, huv₀, huw₀, hvw₀⟩ := extend_orthonormal_single u₁
  let c₁ : ℝ := u₁.1 ⬝ᵥ x.1
  let r_vec : Fin 3 → ℝ := x.1 - c₁ • u₁.1
  have hr_orth : u₁.1 ⬝ᵥ r_vec = 0 := by
    simp only [r_vec, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_self_sphere2,
      mul_one, c₁, sub_self]
  have hr_norm : r_vec ⬝ᵥ r_vec = 1 - c₁ ^ 2 := by
    simp only [r_vec, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, dotProduct_self_sphere2, dotProduct_comm x.1 u₁.1, c₁]; ring
  have hdecomp_x : ∃ (c₂ : ℝ) (w v : Sphere2),
      u₁.1 ⬝ᵥ w.1 = 0 ∧ u₁.1 ⬝ᵥ v.1 = 0 ∧ w.1 ⬝ᵥ v.1 = 0 ∧
        c₁ ^ 2 + c₂ ^ 2 = 1 ∧ x.1 = c₁ • u₁.1 + c₂ • w.1 := by
    by_cases hr : r_vec = 0
    · have hc₁_sq : c₁ ^ 2 = 1 := by
        have h0 : r_vec ⬝ᵥ r_vec = 0 := by rw [hr, dotProduct_zero]
        linarith
      refine ⟨0, v₀, w₀, huv₀, huw₀, hvw₀, by linarith, ?_⟩
      rw [zero_smul, add_zero]; exact sub_eq_zero.mp hr
    · have hr_pos : 0 < r_vec ⬝ᵥ r_vec := by
        refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
          (Ne.symm fun h0 ↦ hr ?_)
        ext i; rw [dotProduct] at h0
        exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          mul_self_nonneg (r_vec j)).mp h0 i (Finset.mem_univ i))
      let c₂ : ℝ := Real.sqrt (r_vec ⬝ᵥ r_vec)
      have hc₂_pos : 0 < c₂ := Real.sqrt_pos.mpr hr_pos
      have hw_norm : (c₂⁻¹ • r_vec) ⬝ᵥ (c₂⁻¹ • r_vec) = 1 := by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
          show r_vec ⬝ᵥ r_vec = c₂ ^ 2 from (Real.sq_sqrt hr_pos.le).symm]
        field_simp [hc₂_pos.ne']
      let w : Sphere2 := ⟨c₂⁻¹ • r_vec, (sphere2_iff_dotProduct_self _).mpr hw_norm⟩
      have huw : u₁.1 ⬝ᵥ w.1 = 0 := by
        change u₁.1 ⬝ᵥ (c₂⁻¹ • r_vec) = 0; rw [dotProduct_smul, hr_orth, smul_zero]
      obtain ⟨v, huv, hwv⟩ := extend_orthonormal_pair huw
      refine ⟨c₂, w, v, huw, huv, hwv, ?_, ?_⟩
      · rw [show c₂ ^ 2 = r_vec ⬝ᵥ r_vec from Real.sq_sqrt hr_pos.le, hr_norm]; ring
      · have hc₂w : c₂ • w.1 = r_vec := by
          change c₂ • (c₂⁻¹ • r_vec) = r_vec
          rw [smul_smul, mul_inv_cancel₀ hc₂_pos.ne', one_smul]
        rw [hc₂w]; simp [r_vec]
  obtain ⟨c₂, w, v, huw, huv, hwv, hcsq, hx_eq⟩ := hdecomp_x
  have hx'_norm : (c₁ • u₁.1 - c₂ • w.1) ⬝ᵥ (c₁ • u₁.1 - c₂ • w.1) = 1 := by
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_self_sphere2, huw, dotProduct_comm w.1 u₁.1]; linarith
  let x' : Sphere2 := ⟨c₁ • u₁.1 - c₂ • w.1, (sphere2_iff_dotProduct_self _).mpr hx'_norm⟩
  let q : ℝ := (1 - ρ) / 4
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hc₁_sq_le : c₁ ^ 2 ≤ 1 := by nlinarith [sq_nonneg c₂]
  have hc₂_sq_le : c₂ ^ 2 ≤ 1 := by nlinarith [sq_nonneg c₁]
  let p₁ : ℝ := ρ - q * c₁ ^ 2
  let p₂ : ℝ := (1 - ρ) / 2 - q * c₂ ^ 2
  let p₃ : ℝ := (1 - ρ) / 2
  have hp₁_pos : 0 < p₁ := by dsimp [p₁, q]; nlinarith
  have hp₂_pos : 0 < p₂ := by dsimp [p₂, q]; nlinarith
  have hp₃_pos : 0 < p₃ := by dsimp [p₃]; linarith
  let wts : Fin 5 → ℝ := ![q / 2, q / 2, p₁, p₂, p₃]
  let pts : Fin 5 → Sphere2 := ![x, x', u₁, w, v]
  have hwts_nonneg : ∀ i : Fin 5, 0 ≤ wts i := fun i ↦ by
    fin_cases i <;> dsimp [wts] <;> linarith
  have hwts_sum : ∑ i : Fin 5, wts i = 1 := by
    simp only [Fin.sum_univ_five, wts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp [p₁, p₂, p₃]; nlinarith
  let P : Measure Sphere2 := finDiscreteMeasure wts pts
  have hP_prob : IsProbabilityMeasure P :=
    isProbabilityMeasure_finDiscreteMeasure hwts_nonneg hwts_sum pts
  have hP_mem : P ∈ singleHyp axialPhi (axialConstraintSet ρ) := by
    refine (axial_mem_singleHyp_iff ρ P).mpr ⟨hP_prob, fun z ↦ ?_⟩
    have hmeas : StronglyMeasurable fun y : Sphere2 ↦ (z.1 ⬝ᵥ y.1) ^ 2 := by
      have hdot : Measurable fun y : Sphere2 ↦ z.1 ⬝ᵥ y.1 := by
        simp only [dotProduct, Fin.sum_univ_three]
        refine Measurable.add (Measurable.add ?_ ?_) ?_ <;>
          exact measurable_const.mul ((measurable_pi_apply _).comp measurable_subtype_coe)
      exact (hdot.pow_const 2).stronglyMeasurable
    rw [integral_finDiscreteMeasure hwts_nonneg pts hmeas]
    simp only [Fin.sum_univ_five, wts, pts, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hzx : z.1 ⬝ᵥ x.1 = c₁ * (z.1 ⬝ᵥ u₁.1) + c₂ * (z.1 ⬝ᵥ w.1) := by
      rw [hx_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hzx' : z.1 ⬝ᵥ x'.1 = c₁ * (z.1 ⬝ᵥ u₁.1) - c₂ * (z.1 ⬝ᵥ w.1) := by
      change z.1 ⬝ᵥ (c₁ • u₁.1 - c₂ • w.1) = _
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hz_sum := sum_sq_dotProduct_eq_one_of_orthonormal
      (orthonormal_triple_of_pairwise huw huv hwv) z
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hz_sum
    rw [dotProduct_comm u₁.1 z.1, dotProduct_comm w.1 z.1, dotProduct_comm v.1 z.1] at hz_sum
    rw [hzx, hzx']
    have hcalc : (q / 2) * (c₁ * (z.1 ⬝ᵥ u₁.1) + c₂ * (z.1 ⬝ᵥ w.1)) ^ 2 +
        (q / 2) * (c₁ * (z.1 ⬝ᵥ u₁.1) - c₂ * (z.1 ⬝ᵥ w.1)) ^ 2 +
        p₁ * (z.1 ⬝ᵥ u₁.1) ^ 2 + p₂ * (z.1 ⬝ᵥ w.1) ^ 2 + p₃ * (z.1 ⬝ᵥ v.1) ^ 2 =
        ρ * (z.1 ⬝ᵥ u₁.1) ^ 2 + ((1 - ρ) / 2) * ((z.1 ⬝ᵥ w.1) ^ 2 + (z.1 ⬝ᵥ v.1) ^ 2) := by
      dsimp [p₁, p₂, p₃]; ring
    rw [hcalc]
    nlinarith [sq_nonneg (z.1 ⬝ᵥ w.1), sq_nonneg (z.1 ⬝ᵥ v.1)]
  have hP_int : ∫⁻ y, axialRankOneEVar ρ β u₁ y ∂P = 1 := by
    rw [lintegral_finDiscreteMeasure wts pts (measurable_axialRankOneEVar ρ β u₁)]
    have hnonneg_val (y : Sphere2) : 0 ≤ 1 + β * ((u₁.1 ⬝ᵥ y.1) ^ 2 - ρ) := by
      have hρ_pos : 0 < ρ := by linarith
      have hρβ : β * ρ ≤ 1 := calc
        β * ρ ≤ (1 / ρ) * ρ := mul_le_mul_of_nonneg_right hβρ hρ_pos.le
        _ = 1 := one_div_mul_cancel hρ_pos.ne'
      nlinarith [sq_nonneg (u₁.1 ⬝ᵥ y.1)]
    have hterm (i : Fin 5) : ENNReal.ofReal (wts i) * axialRankOneEVar ρ β u₁ (pts i) =
        ENNReal.ofReal (wts i * (1 + β * ((u₁.1 ⬝ᵥ (pts i).1) ^ 2 - ρ))) := by
      rw [axialRankOneEVar_apply, ← ENNReal.ofReal_mul (hwts_nonneg i)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hwts_nonneg i) (hnonneg_val (pts i)))]
    have hux : u₁.1 ⬝ᵥ x.1 = c₁ := rfl
    have hux' : u₁.1 ⬝ᵥ x'.1 = c₁ := by
      change u₁.1 ⬝ᵥ (c₁ • u₁.1 - c₂ • w.1) = c₁
      rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, dotProduct_self_sphere2,
        huw, mul_one, smul_zero, sub_zero]
    have hsum_one : ∑ i : Fin 5, wts i * (1 + β * ((u₁.1 ⬝ᵥ (pts i).1) ^ 2 - ρ)) = 1 := by
      simp only [Fin.sum_univ_five, wts, pts, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [hux, hux', dotProduct_self_sphere2 u₁, huw, huv]
      dsimp [p₁, p₂, p₃]
      calc (q / 2) * (1 + β * (c₁ ^ 2 - ρ)) + (q / 2) * (1 + β * (c₁ ^ 2 - ρ)) +
            (ρ - q * c₁ ^ 2) * (1 + β * (1 ^ 2 - ρ)) +
            ((1 - ρ) / 2 - q * c₂ ^ 2) * (1 + β * (0 ^ 2 - ρ)) +
            ((1 - ρ) / 2) * (1 + β * (0 ^ 2 - ρ))
          = 1 - q * (c₁ ^ 2 + c₂ ^ 2 - 1) * (1 - β * ρ) := by ring
        _ = 1 := by rw [hcsq]; ring
    rw [hsum_one, ENNReal.ofReal_one]
  refine ⟨P, hP_mem, lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by linarith : 0 < q / 2)) ?_, hP_int⟩
  exact finDiscreteMeasure_singleton_ge wts pts 0

private lemma isMaximal_axialRankOneEVar_ge_half {ρ : ℝ} (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ < 1)
    (u₁ : Sphere2) {β : ℝ} (hβ0 : 0 ≤ β) (hβρ : β ≤ 1 / ρ) :
    IsMaximalSingleEVar (singleHyp axialPhi (axialConstraintSet ρ)) (axialRankOneEVar ρ β u₁) := by
  obtain ⟨_, hE_evar⟩ := axialRankOneEVar_isSingleEVar hρ1 hρ2 u₁ hβ0 hβρ
  refine isMaximalSingleEVar_iff.mpr ⟨hE_evar, fun E' hE' hle ↦ ?_⟩
  ext x
  obtain ⟨P, hP_mem, hPx_pos, hP_int⟩ := fivePoint_testMeasure_ge_half hρ1 hρ2 u₁ x hβ0 hβρ
  have : IsProbabilityMeasure P := (mem_singleHyp_iff.mp hP_mem).1
  exact eq_at_of_lintegral_eq_one_of_pos_singleton (measurable_axialRankOneEVar ρ β u₁)
    (isSingleEVar_iff.mp hE').1 hle hP_int ((isSingleEVar_iff.mp hE').2 P hP_mem)
    (by rw [axialRankOneEVar_apply]; exact ENNReal.ofReal_ne_top) hPx_pos

/-- Characterization of `Λ_{Φ, S}^⋆` for `1 / 2 ≤ ρ < 1`:
`Λ_{Φ, S}^⋆ = {A ∈ Λ_{Φ, S} : a₂ = a₃}` (`main.tex:381, 441`). -/
theorem axial_mem_maxAffineParamSet_iff_ge_half {ρ : ℝ} (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ < 1)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    symPack A ∈ maxAffineParamSet axialPhi (axialConstraintSet ρ) ↔
      symPack A ∈ affineParamSet axialPhi (axialConstraintSet ρ) ∧
        sym3EigDesc hA 1 = sym3EigDesc hA 2 := by
  have horth : ∀ i j : Fin 3, i ≠ j → (sym3EigVec hA i).1 ⬝ᵥ (sym3EigVec hA j).1 = 0 :=
    fun _ _ hij ↦ sym3EigVec_dotProduct_eq_zero_of_ne hA hij
  constructor
  · intro hmem
    obtain ⟨hlam, hmax⟩ := mem_maxAffineParamSet_iff.mp hmem
    refine ⟨hlam, ?_⟩
    have hlam_ineq := (axial_mem_affineParamSet_iff_ge_half hρ1 hρ2 hA).mp hlam
    let a₁ := sym3EigDesc hA 0
    let a₂ := sym3EigDesc hA 1
    let a₃ := sym3EigDesc hA 2
    have ha12 : a₂ ≤ a₁ := sym3EigDesc_one_le_zero hA
    have ha23 : a₃ ≤ a₂ := sym3EigDesc_two_le_one hA
    let Atilde : Matrix (Fin 3) (Fin 3) ℝ :=
      a₁ • Matrix.vecMulVec (sym3EigVec hA 0).1 (sym3EigVec hA 0).1 +
        a₂ • Matrix.vecMulVec (sym3EigVec hA 1).1 (sym3EigVec hA 1).1 +
        a₂ • Matrix.vecMulVec (sym3EigVec hA 2).1 (sym3EigVec hA 2).1
    have hAtilde_mem : symPack Atilde ∈ affineParamSet axialPhi (axialConstraintSet ρ) := by
      change symPack (a₁ • Matrix.vecMulVec (sym3EigVec hA 0).1 (sym3EigVec hA 0).1 +
          a₂ • Matrix.vecMulVec (sym3EigVec hA 1).1 (sym3EigVec hA 1).1 +
          a₂ • Matrix.vecMulVec (sym3EigVec hA 2).1 (sym3EigVec hA 2).1) ∈
        affineParamSet axialPhi (axialConstraintSet ρ)
      rw [mem_affineParamSet_spectral3_iff_ge_half hρ1 hρ2.le horth ha12 le_rfl]
      linarith
    have hle : ∀ x : Sphere2,
        singleAffineEVar axialPhi (axialConstraintSet ρ) (symPack A) x ≤
          singleAffineEVar axialPhi (axialConstraintSet ρ) (symPack Atilde) x := fun x ↦ by
      rw [axial_singleAffineEVar_ge_half hρ1 hρ2 hA x]
      change _ ≤ singleAffineEVar axialPhi (axialConstraintSet ρ)
        (symPack (a₁ • Matrix.vecMulVec (sym3EigVec hA 0).1 (sym3EigVec hA 0).1 +
          a₂ • Matrix.vecMulVec (sym3EigVec hA 1).1 (sym3EigVec hA 1).1 +
          a₂ • Matrix.vecMulVec (sym3EigVec hA 2).1 (sym3EigVec hA 2).1)) x
      rw [singleAffineEVar_spectral3_ge_half hρ1 hρ2.le horth ha12 le_rfl x]
      refine ENNReal.ofReal_le_ofReal ?_
      have hnn : 0 ≤ (a₂ - a₃) * ((sym3EigVec hA 2).1 ⬝ᵥ x.1) ^ 2 :=
        mul_nonneg (sub_nonneg.mpr ha23) (sq_nonneg _)
      dsimp [a₁, a₂, a₃] at hnn ⊢; linarith
    have : StandardBorelSpace Sphere2 := standardBorelSpace_sphere2
    have heq := congrFun ((isMaximalSingleEVar_iff.mp hmax).2
      (isSingleEVar_singleAffineEVar measurable_axialPhi (axialConstraintSet_convex ρ) hAtilde_mem)
      hle) (sym3EigVec hA 2)
    rw [axial_singleAffineEVar_ge_half hρ1 hρ2 hA (sym3EigVec hA 2)] at heq
    change singleAffineEVar axialPhi (axialConstraintSet ρ)
        (symPack (a₁ • Matrix.vecMulVec (sym3EigVec hA 0).1 (sym3EigVec hA 0).1 +
          a₂ • Matrix.vecMulVec (sym3EigVec hA 1).1 (sym3EigVec hA 1).1 +
          a₂ • Matrix.vecMulVec (sym3EigVec hA 2).1 (sym3EigVec hA 2).1)) (sym3EigVec hA 2) =
      _ at heq
    rw [singleAffineEVar_spectral3_ge_half hρ1 hρ2.le horth ha12 le_rfl (sym3EigVec hA 2),
      horth 0 2 (by decide), sym3EigVec_dotProduct_self hA 2] at heq
    have hreal := congrArg ENNReal.toReal heq
    have hnn1 : 0 ≤ 1 + (a₁ - a₂) * ((0 : ℝ) ^ 2 - ρ) - (a₂ - a₃) * (1 : ℝ) ^ 2 := by
      dsimp [a₁, a₂, a₃] at hlam_ineq ⊢; linarith
    have hnn2 : 0 ≤ 1 + (a₁ - a₂) * ((0 : ℝ) ^ 2 - ρ) - (a₂ - a₂) * (1 : ℝ) ^ 2 := by
      dsimp [a₁, a₂] at hnn1 ha23 ⊢; linarith
    rw [ENNReal.toReal_ofReal (by simpa using hnn2),
      ENNReal.toReal_ofReal (by simpa using hnn1)] at hreal
    dsimp [a₁, a₂, a₃] at hreal; linarith
  · rintro ⟨hlam, ha23⟩
    have hlam_ineq := (axial_mem_affineParamSet_iff_ge_half hρ1 hρ2 hA).mp hlam
    let β : ℝ := sym3EigDesc hA 0 - sym3EigDesc hA 1
    have hβ0 : 0 ≤ β := sub_nonneg.mpr (sym3EigDesc_one_le_zero hA)
    have hρ_pos : 0 < ρ := by linarith
    have hβρ : β ≤ 1 / ρ := (le_div_iff₀' hρ_pos).mpr (by dsimp [β]; linarith)
    have hevar_eq : singleAffineEVar axialPhi (axialConstraintSet ρ) (symPack A) =
        axialRankOneEVar ρ β (sym3EigVec hA 0) := by
      ext x; rw [axial_singleAffineEVar_ge_half hρ1 hρ2 hA x, axialRankOneEVar_apply]; simp [β,
        ha23]
    refine mem_maxAffineParamSet_iff.mpr ⟨hlam, ?_⟩
    rw [hevar_eq]
    exact isMaximal_axialRankOneEVar_ge_half hρ1 hρ2 (sym3EigVec hA 0) hβ0 hβρ

private lemma witnessMatGeHalf_not_maximal {ρ : ℝ} (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ < 1) :
    ∃ lam ∈ affineParamSet axialPhi (axialConstraintSet ρ),
      ¬ IsMaximalSingleEVar (singleHyp axialPhi (axialConstraintSet ρ))
        (singleAffineEVar axialPhi (axialConstraintSet ρ) lam) := by
  let e0 : Sphere2 := ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three]⟩
  let e1 : Sphere2 := ⟨![0, 1, 0], by simp [dotProduct, Fin.sum_univ_three]⟩
  let e2 : Sphere2 := ⟨![0, 0, 1], by simp [dotProduct, Fin.sum_univ_three]⟩
  let frame : Fin 3 → Sphere2 := ![e0, e1, e2]
  have horth : ∀ i j : Fin 3, i ≠ j → (frame i).1 ⬝ᵥ (frame j).1 = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | simp [frame, e0, e1, e2, dotProduct, Fin.sum_univ_three]
  have hA_mem : symPack ((1 : ℝ) • Matrix.vecMulVec (frame 0).1 (frame 0).1 +
        (1 : ℝ) • Matrix.vecMulVec (frame 1).1 (frame 1).1 +
        (0 : ℝ) • Matrix.vecMulVec (frame 2).1 (frame 2).1) ∈
      affineParamSet axialPhi (axialConstraintSet ρ) :=
    (mem_affineParamSet_spectral3_iff_ge_half hρ1 hρ2.le horth
      (le_refl (1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1)).mpr (by norm_num)
  refine ⟨_, hA_mem, fun hmax ↦ ?_⟩
  have : StandardBorelSpace Sphere2 := standardBorelSpace_sphere2
  have h0_evar : IsSingleEVar (singleHyp axialPhi (axialConstraintSet ρ))
      (singleAffineEVar axialPhi (axialConstraintSet ρ) 0) :=
    isSingleEVar_singleAffineEVar measurable_axialPhi (axialConstraintSet_convex ρ)
      (zero_mem_affineParamSet _ _)
  have h0_eq (x : Sphere2) : singleAffineEVar axialPhi (axialConstraintSet ρ) 0 x = 1 := by
    rw [← symPack_zero (d := 3)]
    have h0' : (0 : Matrix (Fin 3) (Fin 3) ℝ) =
        (0 : ℝ) • Matrix.vecMulVec (frame 0).1 (frame 0).1 +
          (0 : ℝ) • Matrix.vecMulVec (frame 1).1 (frame 1).1 +
          (0 : ℝ) • Matrix.vecMulVec (frame 2).1 (frame 2).1 := by simp
    rw [h0', singleAffineEVar_spectral3_ge_half hρ1 hρ2.le horth le_rfl le_rfl x]
    simp
  have hle : ∀ x : Sphere2,
      singleAffineEVar axialPhi (axialConstraintSet ρ)
        (symPack ((1 : ℝ) • Matrix.vecMulVec (frame 0).1 (frame 0).1 +
          (1 : ℝ) • Matrix.vecMulVec (frame 1).1 (frame 1).1 +
          (0 : ℝ) • Matrix.vecMulVec (frame 2).1 (frame 2).1)) x ≤
        singleAffineEVar axialPhi (axialConstraintSet ρ) 0 x := fun x ↦ by
    rw [h0_eq x, singleAffineEVar_spectral3_ge_half hρ1 hρ2.le horth
      (le_refl (1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1) x]
    exact ENNReal.ofReal_le_one.mpr (by linarith [sq_nonneg ((frame 2).1 ⬝ᵥ x.1)])
  have heq := congrFun ((isMaximalSingleEVar_iff.mp hmax).2 h0_evar hle) e2
  rw [h0_eq e2, singleAffineEVar_spectral3_ge_half hρ1 hρ2.le horth
    (le_refl (1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1) e2] at heq
  have hdot : (frame 2).1 ⬝ᵥ e2.1 = 1 := dotProduct_self_sphere2 e2
  rw [hdot, ← ENNReal.ofReal_one] at heq
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at hreal
  norm_num at hreal

/-- Strict inclusion `Λ_{Φ, S}^⋆ ⊂ Λ_{Φ, S}` for `1 / 2 ≤ ρ < 1` (`main.tex:381, 431`). -/
theorem axial_maxAffineParamSet_ssubset_ge_half {ρ : ℝ} (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ < 1) :
    maxAffineParamSet axialPhi (axialConstraintSet ρ) ⊂
      affineParamSet axialPhi (axialConstraintSet ρ) := by
  refine ⟨maxAffineParamSet_subset_affineParamSet _ _, fun hsub ↦ ?_⟩
  obtain ⟨lam, hlam, hnot⟩ := witnessMatGeHalf_not_maximal hρ1 hρ2
  exact hnot (mem_maxAffineParamSet_iff.mp (hsub hlam)).2

/-- Strict inclusion `ℰ_{Λ_{Φ, S}^⋆} ⊂ ℰ_{Λ_{Φ, S}}` for `1 / 2 ≤ ρ < 1`
(`main.tex:381, 431`). -/
theorem axial_maxSingleAffineEVarClass_ssubset_ge_half {ρ : ℝ} (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ < 1) :
    maxSingleAffineEVarClass axialPhi (axialConstraintSet ρ) ⊂
      singleAffineEVarClass axialPhi (axialConstraintSet ρ) := by
  refine ⟨maxSingleAffineEVarClass_subset_singleAffineEVarClass _ _, fun hsub ↦ ?_⟩
  obtain ⟨lam, hlam, hnot⟩ := witnessMatGeHalf_not_maximal hρ1 hρ2
  obtain ⟨eta, heta_max, heq⟩ := mem_maxSingleAffineEVarClass_iff.mp
    (hsub (mem_singleAffineEVarClass_iff.mpr ⟨lam, hlam, rfl⟩))
  exact hnot (heq ▸ (mem_maxAffineParamSet_iff.mp heta_max).2)

/-- Strict inclusion `ℰ_{Λ_{Φ, S}^⋆}^∞ ⊂ ℰ_{Λ_{Φ, S}}^∞` for `1 / 2 ≤ ρ < 1`. -/
theorem axial_maxSeqAffineEProcessClass_ssubset_ge_half {ρ : ℝ} (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ < 1) :
    maxSeqAffineEProcessClass axialPhi (axialConstraintSet ρ) ⊂
      seqAffineEProcessClass axialPhi (axialConstraintSet ρ) := by
  refine ⟨maxSeqAffineEProcessClass_subset_seqAffineEProcessClass _ _, fun hsub ↦ ?_⟩
  apply (axial_maxSingleAffineEVarClass_ssubset_ge_half hρ1 hρ2).ne
  refine Set.Subset.antisymm (maxSingleAffineEVarClass_subset_singleAffineEVarClass _ _) ?_
  intro E hE
  obtain ⟨lam₀, hlam₀, rfl⟩ := mem_singleAffineEVarClass_iff.mp hE
  let lam : (t : ℕ) → (Fin t → Sphere2) → Fin (symDim 3) → ℝ := fun _ _ ↦ lam₀
  have hlam : IsSeqAffineParam axialPhi (axialConstraintSet ρ) lam :=
    isSeqAffineParam_iff.mpr fun _ ↦ ⟨measurable_const, fun _ _ ↦ hlam₀⟩
  obtain ⟨eta, heta, hproc_eq⟩ := mem_maxSeqAffineEProcessClass_iff.mp
    (hsub (mem_seqAffineEProcessClass_iff.mpr ⟨lam, hlam, rfl⟩))
  have h1 (x : Sphere2) := congrFun (congrFun hproc_eq 1) (fun _ ↦ x)
  have hprev_eq (x : Sphere2) : (fun i : Fin 0 ↦ (fun _ : Fin 1 ↦ x) i.castSucc) = Fin.elim0 :=
    Subsingleton.elim _ _
  simp only [seqAffineProcess_succ, seqDom_zero, Set.mem_univ, ↓reduceIte,
    seqAffineProcess_zero, mulTop_one_left] at h1
  have hlam_eq : singleAffineEVar axialPhi (axialConstraintSet ρ) lam₀ =
      singleAffineEVar axialPhi (axialConstraintSet ρ) (eta 0 Fin.elim0) := by
    ext x; have hx := h1 x; rwa [hprev_eq x] at hx
  exact mem_maxSingleAffineEVarClass_iff.mpr
    ⟨eta 0 Fin.elim0, (isMaxSeqAffineParam_iff.mp heta 0).2 Fin.elim0 (by simp), hlam_eq⟩

/-- Parametrization of maximal single-step affine e-variables for `1 / 2 ≤ ρ < 1`:
`ℰ_{Λ_{Φ, S}^⋆} = {e_{β, u} : u ∈ 𝕊², β ∈ [0, 1 / ρ]}` (`main.tex:382, 445`). -/
theorem axial_maxSingleAffineEVarClass_eq_ge_half {ρ : ℝ} (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ < 1) :
    maxSingleAffineEVarClass axialPhi (axialConstraintSet ρ) =
      {E | ∃ (u : Sphere2) (β : ℝ), β ∈ Set.Icc 0 (1 / ρ) ∧ E = axialRankOneEVar ρ β u} := by
  ext E
  constructor
  · intro hE
    obtain ⟨lam, hlam, rfl⟩ := mem_maxSingleAffineEVarClass_iff.mp hE
    let A := symUnpack lam
    have hA : A.IsSymm := isSymm_symUnpack lam
    have hlam' : symPack A ∈ maxAffineParamSet axialPhi (axialConstraintSet ρ) := by
      simpa only [A, symPack_symUnpack] using hlam
    obtain ⟨hmem, ha23⟩ := (axial_mem_maxAffineParamSet_iff_ge_half hρ1 hρ2 hA).mp hlam'
    have hineq := (axial_mem_affineParamSet_iff_ge_half hρ1 hρ2 hA).mp hmem
    let β : ℝ := sym3EigDesc hA 0 - sym3EigDesc hA 1
    have hβ0 : 0 ≤ β := sub_nonneg.mpr (sym3EigDesc_one_le_zero hA)
    have hρ_pos : 0 < ρ := by linarith
    have hβρ : β ≤ 1 / ρ := (le_div_iff₀' hρ_pos).mpr (by dsimp [β]; linarith)
    refine ⟨sym3EigVec hA 0, β, ⟨hβ0, hβρ⟩, ?_⟩
    ext x
    rw [← symPack_symUnpack lam]
    change singleAffineEVar axialPhi (axialConstraintSet ρ) (symPack A) x = _
    rw [axial_singleAffineEVar_ge_half hρ1 hρ2 hA x, axialRankOneEVar_apply]
    simp [β, ha23]
  · rintro ⟨u, β, ⟨hβ0, hβρ⟩, rfl⟩
    obtain ⟨hA_mem, _⟩ := axialRankOneEVar_isSingleEVar hρ1 hρ2 u hβ0 hβρ
    have hevar_eq := (axialRankOneEVar_eq_singleAffineEVar hρ1 hρ2 u hβ0).symm
    have hmax : IsMaximalSingleEVar (singleHyp axialPhi (axialConstraintSet ρ))
        (singleAffineEVar axialPhi (axialConstraintSet ρ) (symPack (β • Matrix.vecMulVec u.1 u.1)))
          := by
      rw [hevar_eq]
      exact isMaximal_axialRankOneEVar_ge_half hρ1 hρ2 u hβ0 hβρ
    exact mem_maxSingleAffineEVarClass_iff.mpr
      ⟨symPack (β • Matrix.vecMulVec u.1 u.1), mem_maxAffineParamSet_iff.mpr ⟨hA_mem, hmax⟩,
        hevar_eq.symm⟩

end CaseGeHalf

/-! ### Case `1 / 3 ≤ ρ < 1 / 2` and Minimal Complete Classes (`main.tex:386-390, 447-463`) -/

section CaseLtHalfAndMinimal

private lemma supportFun_spectral3_lt_half {ρ : ℝ} (hρ1 : 1 / 3 ≤ ρ) (hρ2 : ρ < 1 / 2)
    {u : Fin 3 → Sphere2} (horth : ∀ i j : Fin 3, i ≠ j → (u i).1 ⬝ᵥ (u j).1 = 0)
    {a₁ a₂ a₃ : ℝ} (ha12 : a₂ ≤ a₁) (ha23 : a₃ ≤ a₂) :
    supportFun axialPhi (axialConstraintSet ρ)
        (symPack (a₁ • Matrix.vecMulVec (u 0).1 (u 0).1 +
          a₂ • Matrix.vecMulVec (u 1).1 (u 1).1 +
          a₃ • Matrix.vecMulVec (u 2).1 (u 2).1)) =
      ((ρ * (a₁ + a₂) + (1 - 2 * ρ) * a₃ : ℝ) : EReal) := by
  have hA_symm := spectral3_isSymm u a₁ a₂ a₃
  rw [supportFun_apply, axialConstraintSet_inter_affineSpan hρ1]
  refine le_antisymm (iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
  · let M := symUnpack y
    have hM_symm : M.IsSymm := isSymm_symUnpack y
    obtain ⟨hy_psd, hy_tr, hy_le⟩ := (mem_axialConstraintSet_iff ρ y).mp hy
    rw [← symPack_symUnpack y, symPack_dotProduct_symPack hA_symm hM_symm, spectral3_trace_mul]
    have hq0_le : (u 0).1 ⬝ᵥ M *ᵥ (u 0).1 ≤ ρ := by
      have h := (posSemidef_le_smul_one_iff hM_symm).mp hy_le (u 0).1
      simpa only [dotProduct_self_sphere2, mul_one] using h
    have hq1_le : (u 1).1 ⬝ᵥ M *ᵥ (u 1).1 ≤ ρ := by
      have h := (posSemidef_le_smul_one_iff hM_symm).mp hy_le (u 1).1
      simpa only [dotProduct_self_sphere2, mul_one] using h
    have hsum_q := (sum_dotProduct_mulVec_orthonormal horth M).trans hy_tr
    have hq2_ge : 1 - 2 * ρ ≤ (u 2).1 ⬝ᵥ M *ᵥ (u 2).1 := by linarith
    have hb : 0 ≤ a₁ - a₂ := sub_nonneg.mpr ha12
    have hc : 0 ≤ a₂ - a₃ := sub_nonneg.mpr ha23
    have hid : a₁ * ((u 0).1 ⬝ᵥ M *ᵥ (u 0).1) + a₂ * ((u 1).1 ⬝ᵥ M *ᵥ (u 1).1) +
        a₃ * ((u 2).1 ⬝ᵥ M *ᵥ (u 2).1) =
        a₂ * ((u 0).1 ⬝ᵥ M *ᵥ (u 0).1 + (u 1).1 ⬝ᵥ M *ᵥ (u 1).1 + (u 2).1 ⬝ᵥ M *ᵥ (u 2).1) +
          (a₁ - a₂) * ((u 0).1 ⬝ᵥ M *ᵥ (u 0).1) -
          (a₂ - a₃) * ((u 2).1 ⬝ᵥ M *ᵥ (u 2).1) := by ring
    rw [hid, hsum_q]; nlinarith
  · let Mstar : Matrix (Fin 3) (Fin 3) ℝ :=
      ρ • Matrix.vecMulVec (u 0).1 (u 0).1 + ρ • Matrix.vecMulVec (u 1).1 (u 1).1 +
        (1 - 2 * ρ) • Matrix.vecMulVec (u 2).1 (u 2).1
    have hMstar_symm : Mstar.IsSymm := spectral3_isSymm u ρ ρ (1 - 2 * ρ)
    have hMstar_psd : Mstar.PosSemidef :=
      (((posSemidef_vecMulVec_self _).smul (by linarith)).add
        ((posSemidef_vecMulVec_self _).smul (by linarith))).add
        ((posSemidef_vecMulVec_self _).smul (by linarith))
    have hMstar_tr : Mstar.trace = 1 := by
      simp only [Mstar, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_vecMulVec_sphere2]
      ring
    have hMstar_le : (ρ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Mstar).PosSemidef := by
      have hone := sum_vecMulVec_eq_one_of_orthonormal horth
      rw [Fin.sum_univ_three] at hone
      have heq : ρ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Mstar =
          (3 * ρ - 1) • Matrix.vecMulVec (u 2).1 (u 2).1 := by
        rw [← hone]; dsimp [Mstar]; ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [heq]; exact (posSemidef_vecMulVec_self _).smul (by linarith)
    have hmem : symPack Mstar ∈ axialConstraintSet ρ :=
      (symPack_mem_axialConstraintSet_iff ρ hMstar_symm).mpr ⟨hMstar_psd, hMstar_tr, hMstar_le⟩
    have hval : symPack (a₁ • Matrix.vecMulVec (u 0).1 (u 0).1 +
          a₂ • Matrix.vecMulVec (u 1).1 (u 1).1 +
          a₃ • Matrix.vecMulVec (u 2).1 (u 2).1) ⬝ᵥ symPack Mstar =
        ρ * (a₁ + a₂) + (1 - 2 * ρ) * a₃ := by
      rw [symPack_dotProduct_symPack hA_symm hMstar_symm, spectral3_trace_mul]
      have h0 : (u 0).1 ⬝ᵥ Mstar *ᵥ (u 0).1 = ρ := by
        simp only [Mstar, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul, dotProduct_self_sphere2, horth 0 1 (by decide),
          horth 0 2 (by decide), mul_zero, add_zero, mul_one]
      have h1 : (u 1).1 ⬝ᵥ Mstar *ᵥ (u 1).1 = ρ := by
        simp only [Mstar, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul, dotProduct_self_sphere2, horth 1 0 (by decide),
          horth 1 2 (by decide), mul_zero, zero_add, add_zero, mul_one]
      have h2 : (u 2).1 ⬝ᵥ Mstar *ᵥ (u 2).1 = 1 - 2 * ρ := by
        simp only [Mstar, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul, dotProduct_self_sphere2, horth 2 0 (by decide),
          horth 2 1 (by decide), mul_zero, zero_add, mul_one]
      rw [h0, h1, h2]; ring
    have hle := le_biSup (fun z : Fin (symDim 3) → ℝ ↦
      ((symPack (a₁ • Matrix.vecMulVec (u 0).1 (u 0).1 +
        a₂ • Matrix.vecMulVec (u 1).1 (u 1).1 +
        a₃ • Matrix.vecMulVec (u 2).1 (u 2).1) ⬝ᵥ z : ℝ) : EReal)) hmem
    rwa [hval] at hle

private lemma mem_affineParamSet_spectral3_iff_lt_half {ρ : ℝ} (hρ1 : 1 / 3 ≤ ρ) (hρ2 : ρ < 1 / 2)
    {u : Fin 3 → Sphere2} (horth : ∀ i j : Fin 3, i ≠ j → (u i).1 ⬝ᵥ (u j).1 = 0)
    {a₁ a₂ a₃ : ℝ} (ha12 : a₂ ≤ a₁) (ha23 : a₃ ≤ a₂) :
    symPack (a₁ • Matrix.vecMulVec (u 0).1 (u 0).1 + a₂ • Matrix.vecMulVec (u 1).1 (u 1).1 +
        a₃ • Matrix.vecMulVec (u 2).1 (u 2).1) ∈ affineParamSet axialPhi (axialConstraintSet ρ) ↔
      ρ * (a₁ + a₂ - 2 * a₃) ≤ 1 := by
  have hA_symm := spectral3_isSymm u a₁ a₂ a₃
  have hsup := supportFun_spectral3_lt_half hρ1 hρ2 horth ha12 ha23
  rw [mem_affineParamSet_iff, axial_effDomain_eq_univ hρ1]
  simp only [Set.mem_univ, forall_const]
  simp_rw [hsup, EReal.coe_le_coe_iff, symPack_dotProduct_axialPhi hA_symm]
  constructor
  · intro h
    have hu2 := h (u 2)
    rw [spectral3_quad, horth 0 2 (by decide), horth 1 2 (by decide), dotProduct_self_sphere2 (u 2)]
      at hu2
    linarith
  · intro hle x
    have ha3_le := spectral3_ge_min_eig horth ha12 ha23 x
    linarith

private lemma singleAffineEVar_spectral3_lt_half {ρ : ℝ} (hρ1 : 1 / 3 ≤ ρ) (hρ2 : ρ < 1 / 2)
    {u : Fin 3 → Sphere2} (horth : ∀ i j : Fin 3, i ≠ j → (u i).1 ⬝ᵥ (u j).1 = 0)
    {a₁ a₂ a₃ : ℝ} (ha12 : a₂ ≤ a₁) (ha23 : a₃ ≤ a₂) (x : Sphere2) :
    singleAffineEVar axialPhi (axialConstraintSet ρ)
        (symPack (a₁ • Matrix.vecMulVec (u 0).1 (u 0).1 + a₂ • Matrix.vecMulVec (u 1).1 (u 1).1 +
          a₃ • Matrix.vecMulVec (u 2).1 (u 2).1)) x =
      ENNReal.ofReal (1 + (a₁ - a₂) * (((u 0).1 ⬝ᵥ x.1) ^ 2 - ρ) +
        (a₂ - a₃) * (1 - 2 * ρ - ((u 2).1 ⬝ᵥ x.1) ^ 2)) := by
  have hA_symm := spectral3_isSymm u a₁ a₂ a₃
  have hx : x ∈ effDomain axialPhi (axialConstraintSet ρ) := by
    rw [axial_effDomain_eq_univ hρ1]; exact Set.mem_univ x
  have hsup := supportFun_spectral3_lt_half hρ1 hρ2 horth ha12 ha23
  rw [singleAffineEVar_of_mem_of_ne hx (by rw [hsup]; exact EReal.coe_ne_bot _)
    (by rw [hsup]; exact EReal.coe_ne_top _), hsup, EReal.toReal_coe,
    symPack_dotProduct_axialPhi hA_symm, spectral3_quad]
  have hsum := sum_sq_dotProduct_eq_one_of_orthonormal horth x
  have hu1 : ((u 1).1 ⬝ᵥ x.1) ^ 2 = 1 - ((u 0).1 ⬝ᵥ x.1) ^ 2 - ((u 2).1 ⬝ᵥ x.1) ^ 2 := by linarith
  rw [hu1]; congr 1; ring

/-- Support function for `1 / 3 ≤ ρ < 1 / 2`: `σ_{Φ, S}(A) = ρ (a₁ + a₂) + (1 - 2 ρ) a₃`
(`main.tex:386, 451`). -/
theorem axial_supportFun_lt_half {ρ : ℝ} (hρ1 : 1 / 3 ≤ ρ) (hρ2 : ρ < 1 / 2)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    supportFun axialPhi (axialConstraintSet ρ) (symPack A) =
      ((ρ * (sym3EigDesc hA 0 + sym3EigDesc hA 1) +
        (1 - 2 * ρ) * sym3EigDesc hA 2 : ℝ) : EReal) := by
  have horth : ∀ i j : Fin 3, i ≠ j → (sym3EigVec hA i).1 ⬝ᵥ (sym3EigVec hA j).1 = 0 :=
    fun _ _ hij ↦ sym3EigVec_dotProduct_eq_zero_of_ne hA hij
  have h := supportFun_spectral3_lt_half hρ1 hρ2 horth
    (sym3EigDesc_one_le_zero hA) (sym3EigDesc_two_le_one hA)
  rwa [← eq_sum_sym3EigDesc_vecMulVec hA] at h

/-- Affine parameter set for `1 / 3 ≤ ρ < 1 / 2`:
`Λ_{Φ, S} = {A : ρ (a₁ + a₂ - 2 a₃) ≤ 1}` (`main.tex:387, 453`). -/
theorem axial_mem_affineParamSet_iff_lt_half {ρ : ℝ} (hρ1 : 1 / 3 ≤ ρ) (hρ2 : ρ < 1 / 2)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    symPack A ∈ affineParamSet axialPhi (axialConstraintSet ρ) ↔
      ρ * (sym3EigDesc hA 0 + sym3EigDesc hA 1 - 2 * sym3EigDesc hA 2) ≤ 1 := by
  have horth : ∀ i j : Fin 3, i ≠ j → (sym3EigVec hA i).1 ⬝ᵥ (sym3EigVec hA j).1 = 0 :=
    fun _ _ hij ↦ sym3EigVec_dotProduct_eq_zero_of_ne hA hij
  have h := mem_affineParamSet_spectral3_iff_lt_half hρ1 hρ2 horth
    (sym3EigDesc_one_le_zero hA) (sym3EigDesc_two_le_one hA)
  rwa [← eq_sum_sym3EigDesc_vecMulVec hA] at h

/-- Explicit affine e-variable formula for `1 / 3 ≤ ρ < 1 / 2` (`main.tex:455`). -/
theorem axial_singleAffineEVar_lt_half {ρ : ℝ} (hρ1 : 1 / 3 ≤ ρ) (hρ2 : ρ < 1 / 2)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (x : Sphere2) :
    singleAffineEVar axialPhi (axialConstraintSet ρ) (symPack A) x =
      ENNReal.ofReal (1 + (sym3EigDesc hA 0 - sym3EigDesc hA 1) *
          (((sym3EigVec hA 0).1 ⬝ᵥ x.1) ^ 2 - ρ) +
        (sym3EigDesc hA 1 - sym3EigDesc hA 2) *
          (1 - 2 * ρ - ((sym3EigVec hA 2).1 ⬝ᵥ x.1) ^ 2)) := by
  have horth : ∀ i j : Fin 3, i ≠ j → (sym3EigVec hA i).1 ⬝ᵥ (sym3EigVec hA j).1 = 0 :=
    fun _ _ hij ↦ sym3EigVec_dotProduct_eq_zero_of_ne hA hij
  have h := singleAffineEVar_spectral3_lt_half hρ1 hρ2 horth
    (sym3EigDesc_one_le_zero hA) (sym3EigDesc_two_le_one hA) x
  rwa [← eq_sum_sym3EigDesc_vecMulVec hA] at h

private noncomputable def sevenPointPts (u : Fin 3 → Sphere2)
    (horth : ∀ i j : Fin 3, i ≠ j → (u i).1 ⬝ᵥ (u j).1 = 0) (x : Sphere2) : Fin 7 → Sphere2 :=
  let c₁ := (u 0).1 ⬝ᵥ x.1
  let c₂ := (u 1).1 ⬝ᵥ x.1
  let c₃ := (u 2).1 ⬝ᵥ x.1
  have hcsq : c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 = 1 := sum_sq_dotProduct_eq_one_of_orthonormal horth x
  have h12 := horth 0 1 (by decide)
  have h13 := horth 0 2 (by decide)
  have h23 := horth 1 2 (by decide)
  let x₂ : Sphere2 := ⟨c₁ • (u 0).1 + (-1 * c₂) • (u 1).1 + (-1 * c₃) • (u 2).1,
    (sphere2_iff_dotProduct_self _).mpr (by
      simpa only [one_mul] using norm_signedComb h12 h13 h23 hcsq 1 (-1) (-1)
        (by norm_num) (by norm_num) (by norm_num))⟩
  let x₃ : Sphere2 := ⟨(-1 * c₁) • (u 0).1 + c₂ • (u 1).1 + (-1 * c₃) • (u 2).1,
    (sphere2_iff_dotProduct_self _).mpr (by
      simpa only [one_mul] using norm_signedComb h12 h13 h23 hcsq (-1) 1 (-1)
        (by norm_num) (by norm_num) (by norm_num))⟩
  let x₄ : Sphere2 := ⟨(-1 * c₁) • (u 0).1 + (-1 * c₂) • (u 1).1 + c₃ • (u 2).1,
    (sphere2_iff_dotProduct_self _).mpr (by
      simpa only [one_mul] using norm_signedComb h12 h13 h23 hcsq (-1) (-1) 1
        (by norm_num) (by norm_num) (by norm_num))⟩
  ![x, x₂, x₃, x₄, u 0, u 1, u 2]

private noncomputable def sevenPointWts (ρ : ℝ) (u : Fin 3 → Sphere2) (x : Sphere2) :
    Fin 7 → ℝ :=
  let q := min ρ (1 - 2 * ρ) / 2
  let c₁ := (u 0).1 ⬝ᵥ x.1
  let c₂ := (u 1).1 ⬝ᵥ x.1
  let c₃ := (u 2).1 ⬝ᵥ x.1
  ![q / 4, q / 4, q / 4, q / 4, ρ - q * c₁ ^ 2, ρ - q * c₂ ^ 2, 1 - 2 * ρ - q * c₃ ^ 2]

private lemma sevenPointWts_nonneg_and_sum {ρ : ℝ} (hρ1 : 1 / 3 ≤ ρ) (hρ2 : ρ < 1 / 2)
    {u : Fin 3 → Sphere2} (horth : ∀ i j : Fin 3, i ≠ j → (u i).1 ⬝ᵥ (u j).1 = 0) (x : Sphere2) :
    (∀ i, 0 ≤ sevenPointWts ρ u x i) ∧ ∑ i, sevenPointWts ρ u x i = 1 ∧
      0 < sevenPointWts ρ u x 0 := by
  let q := min ρ (1 - 2 * ρ) / 2
  have hq_pos : 0 < q := half_pos (lt_min (by linarith) (by linarith))
  have hq_le_rho : q ≤ ρ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hq_le_rem : q ≤ (1 - 2 * ρ) / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hcsq := sum_sq_dotProduct_eq_one_of_orthonormal horth x
  have hc1 : ((u 0).1 ⬝ᵥ x.1) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ((u 1).1 ⬝ᵥ x.1), sq_nonneg ((u 2).1 ⬝ᵥ x.1)]
  have hc2 : ((u 1).1 ⬝ᵥ x.1) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ((u 0).1 ⬝ᵥ x.1), sq_nonneg ((u 2).1 ⬝ᵥ x.1)]
  have hc3 : ((u 2).1 ⬝ᵥ x.1) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ((u 0).1 ⬝ᵥ x.1), sq_nonneg ((u 1).1 ⬝ᵥ x.1)]
  have hq_def : min ρ (1 - 2 * ρ) / 2 = q := rfl
  refine ⟨fun i ↦ ?_, ?_, by dsimp [sevenPointWts]; rw [hq_def]; linarith⟩
  · fin_cases i <;> dsimp [sevenPointWts] <;> rw [hq_def] <;> nlinarith
  · simp only [Fin.sum_univ_seven, sevenPointWts, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hq_def]
    nlinarith

private lemma sevenPoint_mem_singleHyp_lt_half {ρ : ℝ} (hρ1 : 1 / 3 ≤ ρ) (hρ2 : ρ < 1 / 2)
    {u : Fin 3 → Sphere2} (horth : ∀ i j : Fin 3, i ≠ j → (u i).1 ⬝ᵥ (u j).1 = 0) (x : Sphere2) :
    let P := finDiscreteMeasure (sevenPointWts ρ u x) (sevenPointPts u horth x)
    P ∈ singleHyp axialPhi (axialConstraintSet ρ) ∧ 0 < P {x} := by
  obtain ⟨hw_nn, hw_sum, hw0_pos⟩ := sevenPointWts_nonneg_and_sum hρ1 hρ2 horth x
  let w := sevenPointWts ρ u x
  let pts := sevenPointPts u horth x
  have hprob : IsProbabilityMeasure (finDiscreteMeasure w pts) :=
    isProbabilityMeasure_finDiscreteMeasure hw_nn hw_sum pts
  refine ⟨(axial_mem_singleHyp_iff ρ _).mpr ⟨hprob, fun z ↦ ?_⟩, ?_⟩
  · have hmeas : StronglyMeasurable fun y : Sphere2 ↦ (z.1 ⬝ᵥ y.1) ^ 2 := by
      have hdot : Measurable fun y : Sphere2 ↦ z.1 ⬝ᵥ y.1 := by
        simp only [dotProduct, Fin.sum_univ_three]
        refine Measurable.add (Measurable.add ?_ ?_) ?_ <;>
          exact measurable_const.mul ((measurable_pi_apply _).comp measurable_subtype_coe)
      exact (hdot.pow_const 2).stronglyMeasurable
    rw [integral_finDiscreteMeasure hw_nn pts hmeas]
    simp only [Fin.sum_univ_seven, pts, sevenPointWts, sevenPointPts, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    set c₁ := (u 0).1 ⬝ᵥ x.1
    set c₂ := (u 1).1 ⬝ᵥ x.1
    set c₃ := (u 2).1 ⬝ᵥ x.1
    set q := min ρ (1 - 2 * ρ) / 2
    set d₁ := z.1 ⬝ᵥ (u 0).1
    set d₂ := z.1 ⬝ᵥ (u 1).1
    set d₃ := z.1 ⬝ᵥ (u 2).1
    have hd_sum := sum_sq_dotProduct_eq_one_of_orthonormal horth z
    rw [dotProduct_comm (u 0).1 z.1, dotProduct_comm (u 1).1 z.1,
      dotProduct_comm (u 2).1 z.1] at hd_sum
    have hx_eq := vector_eq_sum_orthonormal horth x.1
    have hzx1 : z.1 ⬝ᵥ x.1 = c₁ * d₁ + c₂ * d₂ + c₃ * d₃ := by
      conv_lhs => rw [hx_eq]
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    have hzx2 : z.1 ⬝ᵥ (c₁ • (u 0).1 + (-1 * c₂) • (u 1).1 + (-1 * c₃) • (u 2).1) =
        c₁ * d₁ - c₂ * d₂ - c₃ * d₃ := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; dsimp [d₁, d₂, d₃]; ring
    have hzx3 : z.1 ⬝ᵥ ((-1 * c₁) • (u 0).1 + c₂ • (u 1).1 + (-1 * c₃) • (u 2).1) =
        -c₁ * d₁ + c₂ * d₂ - c₃ * d₃ := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; dsimp [d₁, d₂, d₃]; ring
    have hzx4 : z.1 ⬝ᵥ ((-1 * c₁) • (u 0).1 + (-1 * c₂) • (u 1).1 + c₃ • (u 2).1) =
        -c₁ * d₁ - c₂ * d₂ + c₃ * d₃ := by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; dsimp [d₁, d₂, d₃]; ring
    rw [hzx1, hzx2, hzx3, hzx4]
    have hid : (q / 4) * (c₁ * d₁ + c₂ * d₂ + c₃ * d₃) ^ 2 +
        (q / 4) * (c₁ * d₁ - c₂ * d₂ - c₃ * d₃) ^ 2 +
        (q / 4) * (-c₁ * d₁ + c₂ * d₂ - c₃ * d₃) ^ 2 +
        (q / 4) * (-c₁ * d₁ - c₂ * d₂ + c₃ * d₃) ^ 2 +
        (ρ - q * c₁ ^ 2) * d₁ ^ 2 + (ρ - q * c₂ ^ 2) * d₂ ^ 2 +
        (1 - 2 * ρ - q * c₃ ^ 2) * d₃ ^ 2 =
        ρ * d₁ ^ 2 + ρ * d₂ ^ 2 + (1 - 2 * ρ) * d₃ ^ 2 := by ring
    change _ ≤ ρ
    rw [hid]
    nlinarith [sq_nonneg d₃]
  · refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hw0_pos) ?_
    exact finDiscreteMeasure_singleton_ge w pts 0

private lemma sevenPoint_lintegral_eq_one_lt_half {ρ : ℝ} (hρ1 : 1 / 3 ≤ ρ) (hρ2 : ρ < 1 / 2)
    {u : Fin 3 → Sphere2} (horth : ∀ i j : Fin 3, i ≠ j → (u i).1 ⬝ᵥ (u j).1 = 0)
    {a₁ a₂ a₃ : ℝ} (ha12 : a₂ ≤ a₁) (ha23 : a₃ ≤ a₂)
    (hineq : ρ * (a₁ + a₂ - 2 * a₃) ≤ 1) (x : Sphere2) :
    ∫⁻ y, singleAffineEVar axialPhi (axialConstraintSet ρ)
        (symPack (a₁ • Matrix.vecMulVec (u 0).1 (u 0).1 + a₂ • Matrix.vecMulVec (u 1).1 (u 1).1 +
          a₃ • Matrix.vecMulVec (u 2).1 (u 2).1)) y
      ∂(finDiscreteMeasure (sevenPointWts ρ u x) (sevenPointPts u horth x)) = 1 := by
  obtain ⟨hw_nn, _, _⟩ := sevenPointWts_nonneg_and_sum hρ1 hρ2 horth x
  let w := sevenPointWts ρ u x
  let pts := sevenPointPts u horth x
  let lam := symPack (a₁ • Matrix.vecMulVec (u 0).1 (u 0).1 +
    a₂ • Matrix.vecMulVec (u 1).1 (u 1).1 + a₃ • Matrix.vecMulVec (u 2).1 (u 2).1)
  have hE_meas : Measurable (singleAffineEVar axialPhi (axialConstraintSet ρ) lam) :=
    measurable_singleAffineEVar measurable_axialPhi
      (by rw [axial_effDomain_eq_univ hρ1]; exact MeasurableSet.univ) lam
  rw [lintegral_finDiscreteMeasure w pts hE_meas]
  have hval_nonneg (y : Sphere2) :
      0 ≤ 1 + (a₁ - a₂) * (((u 0).1 ⬝ᵥ y.1) ^ 2 - ρ) +
        (a₂ - a₃) * (1 - 2 * ρ - ((u 2).1 ⬝ᵥ y.1) ^ 2) := by
    have hy0 := sq_nonneg ((u 0).1 ⬝ᵥ y.1)
    have hy2 := dotProduct_sq_le_sphere2 (u 2) y
    nlinarith
  have hterm (i : Fin 7) :
      ENNReal.ofReal (w i) * singleAffineEVar axialPhi (axialConstraintSet ρ) lam (pts i) =
        ENNReal.ofReal (w i * (1 + (a₁ - a₂) * (((u 0).1 ⬝ᵥ (pts i).1) ^ 2 - ρ) +
          (a₂ - a₃) * (1 - 2 * ρ - ((u 2).1 ⬝ᵥ (pts i).1) ^ 2))) := by
    rw [singleAffineEVar_spectral3_lt_half hρ1 hρ2 horth ha12 ha23 (pts i),
      ← ENNReal.ofReal_mul (hw_nn i)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hw_nn i) (hval_nonneg (pts i)))]
  have hsum_one : ∑ i : Fin 7, w i * (1 + (a₁ - a₂) * (((u 0).1 ⬝ᵥ (pts i).1) ^ 2 - ρ) +
      (a₂ - a₃) * (1 - 2 * ρ - ((u 2).1 ⬝ᵥ (pts i).1) ^ 2)) = 1 := by
    simp only [Fin.sum_univ_seven, w, pts, sevenPointWts, sevenPointPts, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    set c₁ := (u 0).1 ⬝ᵥ x.1
    set c₂ := (u 1).1 ⬝ᵥ x.1
    set c₃ := (u 2).1 ⬝ᵥ x.1
    set q := min ρ (1 - 2 * ρ) / 2
    have hcsq := sum_sq_dotProduct_eq_one_of_orthonormal horth x
    have h12 := horth 0 1 (by decide)
    have h13 := horth 0 2 (by decide)
    have h31 := horth 2 0 (by decide)
    have h32 := horth 2 1 (by decide)
    have hdot02 : (u 0).1 ⬝ᵥ (c₁ • (u 0).1 + (-1 * c₂) • (u 1).1 + (-1 * c₃) • (u 2).1) = c₁ := by
      simp [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_self_sphere2, h12, h13]
    have hdot03 : (u 0).1 ⬝ᵥ ((-1 * c₁) • (u 0).1 + c₂ • (u 1).1 + (-1 * c₃) • (u 2).1) = -c₁ := by
      simp [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_self_sphere2, h12, h13]
    have hdot04 : (u 0).1 ⬝ᵥ ((-1 * c₁) • (u 0).1 + (-1 * c₂) • (u 1).1 + c₃ • (u 2).1) = -c₁ := by
      simp [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_self_sphere2, h12, h13]
    have hdot22 : (u 2).1 ⬝ᵥ (c₁ • (u 0).1 + (-1 * c₂) • (u 1).1 + (-1 * c₃) • (u 2).1) = -c₃ := by
      simp [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_self_sphere2, h31, h32]
    have hdot23 : (u 2).1 ⬝ᵥ ((-1 * c₁) • (u 0).1 + c₂ • (u 1).1 + (-1 * c₃) • (u 2).1) = -c₃ := by
      simp [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_self_sphere2, h31, h32]
    have hdot24 : (u 2).1 ⬝ᵥ ((-1 * c₁) • (u 0).1 + (-1 * c₂) • (u 1).1 + c₃ • (u 2).1) = c₃ := by
      simp [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_self_sphere2, h31, h32]
    rw [hdot02, hdot03, hdot04, hdot22, hdot23, hdot24,
      dotProduct_self_sphere2 (u 0), dotProduct_self_sphere2 (u 2), h12, h13, h31, h32]
    change (q / 4) * (1 + (a₁ - a₂) * (c₁ ^ 2 - ρ) + (a₂ - a₃) * (1 - 2 * ρ - c₃ ^ 2)) +
          (q / 4) * (1 + (a₁ - a₂) * (c₁ ^ 2 - ρ) + (a₂ - a₃) * (1 - 2 * ρ - (-c₃) ^ 2)) +
          (q / 4) * (1 + (a₁ - a₂) * ((-c₁) ^ 2 - ρ) + (a₂ - a₃) * (1 - 2 * ρ - (-c₃) ^ 2)) +
          (q / 4) * (1 + (a₁ - a₂) * ((-c₁) ^ 2 - ρ) + (a₂ - a₃) * (1 - 2 * ρ - c₃ ^ 2)) +
          (ρ - q * c₁ ^ 2) * (1 + (a₁ - a₂) * (1 ^ 2 - ρ) + (a₂ - a₃) * (1 - 2 * ρ - 0 ^ 2)) +
          (ρ - q * c₂ ^ 2) * (1 + (a₁ - a₂) * (0 ^ 2 - ρ) + (a₂ - a₃) * (1 - 2 * ρ - 0 ^ 2)) +
          (1 - 2 * ρ - q * c₃ ^ 2) *
            (1 + (a₁ - a₂) * (0 ^ 2 - ρ) + (a₂ - a₃) * (1 - 2 * ρ - 1 ^ 2)) = 1
    rw [neg_sq c₁, neg_sq c₃, show c₁ ^ 2 = 1 - c₂ ^ 2 - c₃ ^ 2 by linarith]
    ring
  rw [hsum_one, ENNReal.ofReal_one]

/-- For `1 / 3 ≤ ρ < 1 / 2`, every admissible affine e-variable is maximal:
`Λ_{Φ, S}^⋆ = Λ_{Φ, S}` (`main.tex:388, 456-458`). -/
theorem axial_maxAffineParamSet_eq_lt_half {ρ : ℝ} (hρ1 : 1 / 3 ≤ ρ) (hρ2 : ρ < 1 / 2) :
    maxAffineParamSet axialPhi (axialConstraintSet ρ) =
      affineParamSet axialPhi (axialConstraintSet ρ) := by
  refine Set.Subset.antisymm (maxAffineParamSet_subset_affineParamSet _ _) fun lam hlam ↦ ?_
  let A := symUnpack lam
  have hA : A.IsSymm := isSymm_symUnpack lam
  have hA_mem : symPack A ∈ affineParamSet axialPhi (axialConstraintSet ρ) := by
    simpa only [A, symPack_symUnpack] using hlam
  have hineq := (axial_mem_affineParamSet_iff_lt_half hρ1 hρ2 hA).mp hA_mem
  have : StandardBorelSpace Sphere2 := standardBorelSpace_sphere2
  have hE_evar : IsSingleEVar (singleHyp axialPhi (axialConstraintSet ρ))
      (singleAffineEVar axialPhi (axialConstraintSet ρ) lam) :=
    isSingleEVar_singleAffineEVar measurable_axialPhi (axialConstraintSet_convex ρ) hlam
  refine mem_maxAffineParamSet_iff.mpr ⟨hlam, isMaximalSingleEVar_iff.mpr
    ⟨hE_evar, fun E' hE' hle ↦ ?_⟩⟩
  ext x
  have horth : ∀ i j : Fin 3, i ≠ j → (sym3EigVec hA i).1 ⬝ᵥ (sym3EigVec hA j).1 = 0 :=
    fun _ _ hij ↦ sym3EigVec_dotProduct_eq_zero_of_ne hA hij
  obtain ⟨hP_mem, hPx_pos⟩ := sevenPoint_mem_singleHyp_lt_half hρ1 hρ2 horth x
  have hP_int := sevenPoint_lintegral_eq_one_lt_half hρ1 hρ2 horth
    (sym3EigDesc_one_le_zero hA) (sym3EigDesc_two_le_one hA) hineq x
  rw [← eq_sum_sym3EigDesc_vecMulVec hA, show symPack A = lam from symPack_symUnpack lam] at hP_int
  have hEx_top : singleAffineEVar axialPhi (axialConstraintSet ρ) lam x ≠ ⊤ := by
    rw [← symPack_symUnpack lam]
    change singleAffineEVar axialPhi (axialConstraintSet ρ) (symPack A) x ≠ ⊤
    rw [axial_singleAffineEVar_lt_half hρ1 hρ2 hA x]
    exact ENNReal.ofReal_ne_top
  have hE_meas : Measurable (singleAffineEVar axialPhi (axialConstraintSet ρ) lam) :=
    measurable_singleAffineEVar measurable_axialPhi
      (by rw [axial_effDomain_eq_univ hρ1]; exact MeasurableSet.univ) lam
  have : IsProbabilityMeasure (finDiscreteMeasure (sevenPointWts ρ (sym3EigVec hA) x)
      (sevenPointPts (sym3EigVec hA) horth x)) := (mem_singleHyp_iff.mp hP_mem).1
  exact eq_at_of_lintegral_eq_one_of_pos_singleton hE_meas (isSingleEVar_iff.mp hE').1 hle hP_int
    ((isSingleEVar_iff.mp hE').2 _ hP_mem) hEx_top hPx_pos

/-- Parametrization of maximal single-step affine e-variables for `1 / 3 ≤ ρ < 1 / 2`:
`ℰ_{Λ_{Φ, S}^⋆} = {e_{β, γ, u, v} : u ⊥ v ∈ 𝕊², β, γ ≥ 0, β + γ ≤ 1 / ρ}`
(`main.tex:389, 462`). -/
theorem axial_maxSingleAffineEVarClass_eq_lt_half {ρ : ℝ} (hρ1 : 1 / 3 ≤ ρ) (hρ2 : ρ < 1 / 2) :
    maxSingleAffineEVarClass axialPhi (axialConstraintSet ρ) =
      {E | ∃ (u v : Sphere2) (β γ : ℝ), u.1 ⬝ᵥ v.1 = 0 ∧ 0 ≤ β ∧ 0 ≤ γ ∧ β + γ ≤ 1 / ρ ∧
        E = axialRankTwoEVar ρ β γ u v} := by
  ext E
  constructor
  · intro hE
    obtain ⟨lam, hlam, rfl⟩ := mem_maxSingleAffineEVarClass_iff.mp hE
    have hlam_mem : lam ∈ affineParamSet axialPhi (axialConstraintSet ρ) :=
      maxAffineParamSet_subset_affineParamSet _ _ hlam
    let A := symUnpack lam
    have hA : A.IsSymm := isSymm_symUnpack lam
    have hA_mem : symPack A ∈ affineParamSet axialPhi (axialConstraintSet ρ) := by
      simpa only [A, symPack_symUnpack] using hlam_mem
    have hineq := (axial_mem_affineParamSet_iff_lt_half hρ1 hρ2 hA).mp hA_mem
    have horth : ∀ i j : Fin 3, i ≠ j → (sym3EigVec hA i).1 ⬝ᵥ (sym3EigVec hA j).1 = 0 :=
      fun _ _ hij ↦ sym3EigVec_dotProduct_eq_zero_of_ne hA hij
    let β : ℝ := sym3EigDesc hA 0 - sym3EigDesc hA 2
    let γ : ℝ := sym3EigDesc hA 1 - sym3EigDesc hA 2
    have hβ0 : 0 ≤ β :=
      sub_nonneg.mpr ((sym3EigDesc_two_le_one hA).trans (sym3EigDesc_one_le_zero hA))
    have hγ0 : 0 ≤ γ := sub_nonneg.mpr (sym3EigDesc_two_le_one hA)
    have hρ_pos : 0 < ρ := by linarith
    have hsum : β + γ ≤ 1 / ρ := (le_div_iff₀' hρ_pos).mpr (by dsimp [β, γ]; linarith)
    refine ⟨sym3EigVec hA 0, sym3EigVec hA 1, β, γ, horth 0 1 (by decide), hβ0, hγ0, hsum, ?_⟩
    ext x
    rw [← symPack_symUnpack lam]
    change singleAffineEVar axialPhi (axialConstraintSet ρ) (symPack A) x = _
    rw [axial_singleAffineEVar_lt_half hρ1 hρ2 hA x, axialRankTwoEVar_apply]
    have hsq := sum_sq_dotProduct_eq_one_of_orthonormal horth x
    have hsub : 1 - 2 * ρ - ((sym3EigVec hA 2).1 ⬝ᵥ x.1) ^ 2 =
        (((sym3EigVec hA 0).1 ⬝ᵥ x.1) ^ 2 - ρ) +
          (((sym3EigVec hA 1).1 ⬝ᵥ x.1) ^ 2 - ρ) := by linarith
    rw [hsub]
    congr 1; dsimp [β, γ]; ring
  · rintro ⟨u, v, β, γ, huv, hβ0, hγ0, hsum, rfl⟩
    obtain ⟨w, huw, hvw⟩ := extend_orthonormal_pair huv
    have hρ_pos : 0 < ρ := by linarith
    have hρ_sum : ρ * (β + γ) ≤ 1 := calc
      ρ * (β + γ) ≤ ρ * (1 / ρ) := mul_le_mul_of_nonneg_left hsum hρ_pos.le
      _ = 1 := mul_one_div_cancel hρ_pos.ne'
    suffices h : ∃ lam ∈ affineParamSet axialPhi (axialConstraintSet ρ),
        axialRankTwoEVar ρ β γ u v = singleAffineEVar axialPhi (axialConstraintSet ρ) lam by
      obtain ⟨lam, hlam, hEq⟩ := h
      rw [← axial_maxAffineParamSet_eq_lt_half hρ1 hρ2] at hlam
      exact mem_maxSingleAffineEVarClass_iff.mpr ⟨lam, hlam, hEq⟩
    by_cases hγβ : γ ≤ β
    · let frame : Fin 3 → Sphere2 := ![u, v, w]
      have horth := orthonormal_triple_of_pairwise huv huw hvw
      refine ⟨symPack (β • Matrix.vecMulVec (frame 0).1 (frame 0).1 +
          γ • Matrix.vecMulVec (frame 1).1 (frame 1).1 +
          (0 : ℝ) • Matrix.vecMulVec (frame 2).1 (frame 2).1), ?_, ?_⟩
      · rw [mem_affineParamSet_spectral3_iff_lt_half hρ1 hρ2 horth hγβ hγ0]; linarith
      · ext x
        rw [singleAffineEVar_spectral3_lt_half hρ1 hρ2 horth hγβ hγ0 x, axialRankTwoEVar_apply]
        have hsq := sum_sq_dotProduct_eq_one_of_orthonormal horth x
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsq ⊢
        have hsub : 1 - 2 * ρ - (w.1 ⬝ᵥ x.1) ^ 2 =
            ((u.1 ⬝ᵥ x.1) ^ 2 - ρ) + ((v.1 ⬝ᵥ x.1) ^ 2 - ρ) := by linarith
        rw [hsub]; congr 1; ring
    · have hβγ : β ≤ γ := (not_le.mp hγβ).le
      let frame : Fin 3 → Sphere2 := ![v, u, w]
      have hvu : v.1 ⬝ᵥ u.1 = 0 := by rw [dotProduct_comm]; exact huv
      have horth := orthonormal_triple_of_pairwise hvu hvw huw
      refine ⟨symPack (γ • Matrix.vecMulVec (frame 0).1 (frame 0).1 +
          β • Matrix.vecMulVec (frame 1).1 (frame 1).1 +
          (0 : ℝ) • Matrix.vecMulVec (frame 2).1 (frame 2).1), ?_, ?_⟩
      · rw [mem_affineParamSet_spectral3_iff_lt_half hρ1 hρ2 horth hβγ hβ0]; linarith
      · ext x
        rw [singleAffineEVar_spectral3_lt_half hρ1 hρ2 horth hβγ hβ0 x, axialRankTwoEVar_apply]
        have hsq := sum_sq_dotProduct_eq_one_of_orthonormal horth x
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsq ⊢
        have hsub : 1 - 2 * ρ - (w.1 ⬝ᵥ x.1) ^ 2 =
            ((v.1 ⬝ᵥ x.1) ^ 2 - ρ) + ((u.1 ⬝ᵥ x.1) ^ 2 - ρ) := by linarith
        rw [hsub]; congr 1; ring

/-- For `1 / 3 ≤ ρ < 1 / 2`, `ℰ_{Λ_{Φ, S}^⋆}^∞ = ℰ_{Λ_{Φ, S}}^∞` (`main.tex:388`). -/
theorem axial_maxSeqAffineEProcessClass_eq_lt_half {ρ : ℝ} (hρ1 : 1 / 3 ≤ ρ) (hρ2 : ρ < 1 / 2) :
    maxSeqAffineEProcessClass axialPhi (axialConstraintSet ρ) =
      seqAffineEProcessClass axialPhi (axialConstraintSet ρ) := by
  ext E
  simp only [mem_maxSeqAffineEProcessClass_iff, mem_seqAffineEProcessClass_iff,
    isMaxSeqAffineParam_iff, isSeqAffineParam_iff, axial_maxAffineParamSet_eq_lt_half hρ1 hρ2]

/-- Single-step minimal complete class for the axial concentration hypothesis (`ρ ≥ 1 / 3`,
`main.tex:382, 389`). -/
theorem axial_isMinimalCompleteEVarClass {ρ : ℝ} (hρ : 1 / 3 ≤ ρ) :
    IsMinimalCompleteEVarClass (singleHyp axialPhi (axialConstraintSet ρ))
      (maxSingleAffineEVarClass axialPhi (axialConstraintSet ρ)) := by
  have : StandardBorelSpace Sphere2 := standardBorelSpace_sphere2
  exact isMinimalCompleteEVarClass_maxSingleAffineEVarClass measurable_axialPhi
    (axialConstraintSet_convex ρ) (axial_singleHyp_nonempty hρ)

/-- Sequential minimal complete class for the axial concentration hypothesis (`ρ ≥ 1 / 3`,
`main.tex:382, 389`). -/
theorem axial_isMinimalCompleteEProcClass {ρ : ℝ} (hρ : 1 / 3 ≤ ρ) :
    IsMinimalCompleteEProcClass (condHyp axialPhi (axialConstraintSet ρ))
      (maxSeqAffineEProcessClass axialPhi (axialConstraintSet ρ)) := by
  have : StandardBorelSpace Sphere2 := standardBorelSpace_sphere2
  exact isMinimalCompleteEProcClass_maxSeqAffineEProcessClass measurable_axialPhi
    (axialConstraintSet_convex ρ) (axial_singleHyp_nonempty hρ)

/-- For `1 / 2 ≤ ρ < 1`, the rank-one family `{e_{β, u} : u ∈ 𝕊², β ∈ [0, 1 / ρ]}` is a
minimal complete single-step e-variable class (`main.tex:382`). -/
theorem axial_isMinimalCompleteEVarClass_rankOne_ge_half {ρ : ℝ} (hρ1 : 1 / 2 ≤ ρ) (hρ2 : ρ < 1) :
    IsMinimalCompleteEVarClass (singleHyp axialPhi (axialConstraintSet ρ))
      {E | ∃ (u : Sphere2) (β : ℝ), β ∈ Set.Icc 0 (1 / ρ) ∧ E = axialRankOneEVar ρ β u} := by
  rw [← axial_maxSingleAffineEVarClass_eq_ge_half hρ1 hρ2]
  exact axial_isMinimalCompleteEVarClass (by linarith)

/-- For `1 / 3 ≤ ρ < 1 / 2`, the rank-two family
`{e_{β, γ, u, v} : u ⊥ v ∈ 𝕊², β, γ ≥ 0, β + γ ≤ 1 / ρ}` is a minimal complete single-step
e-variable class (`main.tex:389`). -/
theorem axial_isMinimalCompleteEVarClass_rankTwo_lt_half {ρ : ℝ} (hρ1 : 1 / 3 ≤ ρ)
    (hρ2 : ρ < 1 / 2) :
    IsMinimalCompleteEVarClass (singleHyp axialPhi (axialConstraintSet ρ))
      {E | ∃ (u v : Sphere2) (β γ : ℝ), u.1 ⬝ᵥ v.1 = 0 ∧ 0 ≤ β ∧ 0 ≤ γ ∧ β + γ ≤ 1 / ρ ∧
        E = axialRankTwoEVar ρ β γ u v} := by
  rw [← axial_maxSingleAffineEVarClass_eq_lt_half hρ1 hρ2]
  exact axial_isMinimalCompleteEVarClass hρ1

/-- For `1 / 3 ≤ ρ < 1 / 2`, the full sequential affine class `ℰ_{Λ_{Φ, S}^∞}` is minimal
complete (`main.tex:388`). -/
theorem axial_isMinimalCompleteEProcClass_seqAffine_lt_half {ρ : ℝ} (hρ1 : 1 / 3 ≤ ρ)
    (hρ2 : ρ < 1 / 2) :
    IsMinimalCompleteEProcClass (condHyp axialPhi (axialConstraintSet ρ))
      (seqAffineEProcessClass axialPhi (axialConstraintSet ρ)) := by
  rw [← axial_maxSeqAffineEProcessClass_eq_lt_half hρ1 hρ2]
  exact axial_isMinimalCompleteEProcClass hρ1

end CaseLtHalfAndMinimal

end Papers.arxiv_2606_06769
