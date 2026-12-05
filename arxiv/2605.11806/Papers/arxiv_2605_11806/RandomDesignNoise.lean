module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Bing, Chao Wang, "Adaptive Kernel Ridge
   Regression with Linear Structure: Sharp Oracle Inequalities and Minimax Optimality",
   arXiv:2605.11806, https://arxiv.org/abs/2605.11806. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_11806.MatrixSpectralTools
public import Papers.arxiv_2605_11806.MercerSpectral

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Positivity

/-!
# Conditional Noise Model and Random-Design Helpers (`arXiv:2605.11806`)

Provides the random-design conditional noise model and measurability / $L^2(\rho)$ integrability
lemmas used in Theorems 3 and 5 of Bing and Wang (`arXiv:2605.11806`, Section 3.2, Section 4,
and Appendices A.3, C.3):

* `IsCondZeroMeanVarNoise` and `IsCondZeroMeanVarNoise.integral_add_mulVec_sq`: i.i.d. pairs
  `(X_i, ε_i)` with `𝔼[ε_i | X_i] = 0` a.s. and `𝔼[ε_i^2 | X_i] = σ^2` a.s., extending to the
  full design σ-algebra `σ(X_1, …, X_n)` and other errors `{ε_j : j ≠ i}` via Dynkin's
  π-λ theorem.
* `memLp_rkhs_of_mercer`, `memLp_linear_of_integrable_sq`, `predRisk_det_eq_integral`:
  $L^2(\rho)$ membership of RKHS and linear functions and equivalence of `predRisk` and
  `fixedPredRisk`.
* `abs_entry_le_one_of_nonneg_le_one`, `measurable_designMatrix_pi`, `measurable_kernelMatrix_pi`:
  uniform hat-matrix entry bounds and measurability helpers.
-/

@[expose] public section

namespace Papers.arxiv_2605_11806

open Matrix MeasureTheory ProbabilityTheory RKHS
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder

/-! ### Conditional noise model and random-design quadratic expectation identity -/

section ConditionalNoise

/-- Random-design regression noise model (`\eqref{model}`): the pairs `(X_i, ε_i)` are mutually
independent across `i ∈ Fin n`, each `ε_i ∈ L²(P)` satisfies `𝔼[ε_i | X_i] = 0` a.s. and
`𝔼[ε_i^2 | X_i] = σ^2` a.s. -/
def IsCondZeroMeanVarNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳] (X : Fin n → Ω → ↥𝒳)
    (ε : Ω → Fin n → ℝ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (fun ω ↦ ε ω i)) ∧
    iIndepFun (fun i ω ↦ (X i ω, ε ω i)) P ∧ (∀ i, MemLp (fun ω ↦ ε ω i) 2 P) ∧
    (∀ i, P[fun ω ↦ ε ω i | MeasurableSpace.comap (X i) inferInstance] =ᵐ[P] 0) ∧
    (∀ i, P[fun ω ↦ (ε ω i) ^ 2 | MeasurableSpace.comap (X i) inferInstance] =ᵐ[P] fun _ ↦ σ ^ 2)

theorem isCondZeroMeanVarNoise_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳] (X : Fin n → Ω → ↥𝒳)
    (ε : Ω → Fin n → ℝ) (σ : ℝ) :
    IsCondZeroMeanVarNoise P X ε σ ↔
      0 ≤ σ ∧ (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (fun ω ↦ ε ω i)) ∧
        iIndepFun (fun i ω ↦ (X i ω, ε ω i)) P ∧ (∀ i, MemLp (fun ω ↦ ε ω i) 2 P) ∧
        (∀ i, P[fun ω ↦ ε ω i | MeasurableSpace.comap (X i) inferInstance] =ᵐ[P] 0) ∧
        (∀ i, P[fun ω ↦ (ε ω i) ^ 2 | MeasurableSpace.comap (X i) inferInstance] =ᵐ[P]
          fun _ ↦ σ ^ 2) :=
  Iff.rfl

theorem IsCondZeroMeanVarNoise.sigma_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳]
    {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) : 0 ≤ σ :=
  hε.1

theorem IsCondZeroMeanVarNoise.measurable_X {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳]
    {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (i : Fin n) : Measurable (X i) :=
  hε.2.1 i

theorem IsCondZeroMeanVarNoise.measurable_eps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳]
    {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (i : Fin n) : Measurable (fun ω ↦ ε ω i) :=
  hε.2.2.1 i

theorem IsCondZeroMeanVarNoise.memLp_eps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳]
    {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (i : Fin n) : MemLp (fun ω ↦ ε ω i) 2 P :=
  hε.2.2.2.2.1 i

theorem IsCondZeroMeanVarNoise.integrable_eps {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    [MeasurableSpace ↥𝒳] {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (i : Fin n) :
    Integrable (fun ω ↦ ε ω i) P :=
  (hε.memLp_eps i).integrable one_le_two

theorem IsCondZeroMeanVarNoise.integrable_eps_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳]
    {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (i j : Fin n) :
    Integrable (fun ω ↦ ε ω i * ε ω j) P :=
  (hε.memLp_eps i).integrable_mul (hε.memLp_eps j)

theorem IsCondZeroMeanVarNoise.integrable_eps_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳]
    {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (i : Fin n) :
    Integrable (fun ω ↦ (ε ω i) ^ 2) P :=
  (hε.integrable_eps_mul i i).congr (ae_of_all _ fun ω ↦ (sq (ε ω i)).symm)

/-- Conditioning an `mPair`-measurable integrable function `f` on `m₁ ⊔ m₂` reduces to
conditioning on `m₁` whenever `m₁ ≤ mPair` and `mPair` is independent of `m₂`.
(`m₀` is placed last among the `MeasurableSpace Ω` binders so `P`, `Integrable`, and `∫` resolve
with respect to the ambient σ-algebra `m₀`.) -/
private lemma condExp_sup_eq_condExp_of_indep {Ω : Type*}
    {m₁ mPair m₂ : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hm₁ : m₁ ≤ mPair) (hmPair : mPair ≤ m₀) (hm₂ : m₂ ≤ m₀)
    (hind : @Indep Ω mPair m₂ m₀ P) {f : Ω → ℝ} (hf_meas : Measurable[mPair] f)
    (hf_int : Integrable f P) :
    P[f | m₁ ⊔ m₂] =ᵐ[P] P[f | m₁] := by
  have hm₁_le : m₁ ≤ m₀ := hm₁.trans hmPair
  have hsup_le : m₁ ⊔ m₂ ≤ m₀ := sup_le hm₁_le hm₂
  let g : Ω → ℝ := P[f | m₁]
  have hg_sm₁ : StronglyMeasurable[m₁] g := stronglyMeasurable_condExp
  have hg_sm_sup : AEStronglyMeasurable[m₁ ⊔ m₂] g P :=
    (hg_sm₁.mono (le_sup_left : m₁ ≤ m₁ ⊔ m₂)).aestronglyMeasurable
  have hg_int : Integrable g P := integrable_condExp
  let C : Set (Set Ω) := { s : Set Ω | ∃ a b, MeasurableSet[m₁] a ∧ MeasurableSet[m₂] b ∧
    a ∩ b = s }
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨a₁, b₁, ha₁, hb₁, rfl⟩ _ ⟨a₂, b₂, ha₂, hb₂, rfl⟩ _
    refine ⟨a₁ ∩ a₂, b₁ ∩ b₂, ha₁.inter ha₂, hb₁.inter hb₂, ?_⟩
    ext ω
    simp only [Set.mem_inter_iff]
    tauto
  have hgen : m₁ ⊔ m₂ = MeasurableSpace.generateFrom C := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro a ha
      exact MeasurableSpace.measurableSet_generateFrom ⟨a, Set.univ, ha, .univ, Set.inter_univ a⟩
    · intro b hb
      exact MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, b, .univ, hb, Set.univ_inter b⟩
    · rintro s ⟨a, b, ha, hb, rfl⟩
      exact ((le_sup_left : m₁ ≤ m₁ ⊔ m₂) a ha).inter ((le_sup_right : m₂ ≤ m₁ ⊔ m₂) b hb)
  have hrect_setEq : ∀ s : Set Ω, MeasurableSet[m₁ ⊔ m₂] s →
      ∫ ω in s, g ω ∂P = ∫ ω in s, f ω ∂P := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter hgen hC_pi with
    | empty => simp
    | basic s hsC =>
      rcases hsC with ⟨a, b, ha, hb, rfl⟩
      have hind_f : IndepFun (a.indicator f) (b.indicator fun _ ↦ (1 : ℝ)) P := by
        have hf1 : Measurable[mPair] (a.indicator f) := hf_meas.indicator (hm₁ a ha)
        have hf2 : Measurable[m₂] (b.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator hb
        exact indep_of_indep_of_le hind hf1.comap_le hf2.comap_le
      have hind_g : IndepFun (a.indicator g) (b.indicator fun _ ↦ (1 : ℝ)) P := by
        have hg1 : Measurable[mPair] (a.indicator g) :=
          (hg_sm₁.measurable.mono hm₁ le_rfl).indicator (hm₁ a ha)
        have hf2 : Measurable[m₂] (b.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator hb
        exact indep_of_indep_of_le hind hg1.comap_le hf2.comap_le
      have hf1_int : Integrable (a.indicator f) P := hf_int.indicator (hm₁_le a ha)
      have hg1_int : Integrable (a.indicator g) P := hg_int.indicator (hm₁_le a ha)
      have hf2_int : Integrable (b.indicator fun _ ↦ (1 : ℝ)) P :=
        (integrable_const (1 : ℝ)).indicator (hm₂ b hb)
      have hmul_eq : ∀ h : Ω → ℝ, a.indicator h * (b.indicator fun _ ↦ (1 : ℝ)) =
          (a ∩ b).indicator h := fun h ↦ by
        ext ω
        by_cases haω : ω ∈ a <;> by_cases hbω : ω ∈ b <;> simp [Pi.mul_apply, haω, hbω]
      have hint_f : ∫ ω in a ∩ b, f ω ∂P =
          (∫ ω in a, f ω ∂P) * ∫ ω, b.indicator (1 : Ω → ℝ) ω ∂P := by
        rw [← integral_indicator ((hm₁_le a ha).inter (hm₂ b hb)), ← hmul_eq f]
        rw [IndepFun.integral_mul_eq_mul_integral hind_f hf1_int.aestronglyMeasurable
          hf2_int.aestronglyMeasurable, integral_indicator (hm₁_le a ha)]
        rfl
      have hint_g : ∫ ω in a ∩ b, g ω ∂P =
          (∫ ω in a, g ω ∂P) * ∫ ω, b.indicator (1 : Ω → ℝ) ω ∂P := by
        rw [← integral_indicator ((hm₁_le a ha).inter (hm₂ b hb)), ← hmul_eq g]
        rw [IndepFun.integral_mul_eq_mul_integral hind_g hg1_int.aestronglyMeasurable
          hf2_int.aestronglyMeasurable, integral_indicator (hm₁_le a ha)]
        rfl
      rw [hint_g, hint_f, setIntegral_condExp hm₁_le hf_int ha]
    | compl s hsm ih =>
      have hsm0 : MeasurableSet[m₀] s := hsup_le s hsm
      rw [setIntegral_compl hsm0 hg_int, setIntegral_compl hsm0 hf_int, ih, integral_condExp hm₁_le]
    | iUnion u hud hum ih =>
      have hum0 : ∀ k, MeasurableSet[m₀] (u k) := fun k ↦ hsup_le (u k) (hum k)
      rw [integral_iUnion hum0 hud hg_int.integrableOn,
        integral_iUnion hum0 hud hf_int.integrableOn]
      exact tsum_congr ih
  refine (ae_eq_condExp_of_forall_setIntegral_eq hsup_le hf_int ?_ ?_ hg_sm_sup).symm
  · intro s _ _
    exact hg_int.integrableOn
  · intro s hs _
    exact hrect_setEq s hs

private abbrev otherObsFun {Ω : Type*} {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (X : Fin n → Ω → ↥𝒳) (ε : Ω → Fin n → ℝ) (i : Fin n) :
    Ω → ({ k : Fin n // k ≠ i } → ↥𝒳 × ℝ) :=
  fun ω k ↦ (X k.1 ω, ε ω k.1)

private abbrev otherObsSpace {Ω : Type*} {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    [MeasurableSpace ↥𝒳] (X : Fin n → Ω → ↥𝒳) (ε : Ω → Fin n → ℝ) (i : Fin n) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (otherObsFun X ε i) inferInstance

private abbrev pairObsSpace {Ω : Type*} {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    [MeasurableSpace ↥𝒳] (X : Fin n → Ω → ↥𝒳) (ε : Ω → Fin n → ℝ) (i : Fin n) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω ↦ (X i ω, ε ω i)) inferInstance

/-- Under `IsCondZeroMeanVarNoise`, for each `i`, conditioning `ε_i` or `ε_i^2` on the joint
σ-algebra of `X_i` and `{(X_k, ε_k) : k ≠ i}` preserves `0` and `σ^2`. -/
private lemma condExp_join_eq_of_isCondNoise {Ω : Type*} [m₀ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    [MeasurableSpace ↥𝒳] {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ) (i : Fin n) :
    P[fun ω ↦ ε ω i | MeasurableSpace.comap (X i) inferInstance ⊔ otherObsSpace X ε i] =ᵐ[P] 0 ∧
      P[fun ω ↦ (ε ω i) ^ 2 |
        MeasurableSpace.comap (X i) inferInstance ⊔ otherObsSpace X ε i] =ᵐ[P]
          fun _ ↦ σ ^ 2 := by
  let Z : Fin n → Ω → ↥𝒳 × ℝ := fun j ω ↦ (X j ω, ε ω j)
  have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦ (hε.measurable_X j).prodMk (hε.measurable_eps j)
  have hmX_le_pair : MeasurableSpace.comap (X i) inferInstance ≤ pairObsSpace X ε i := by
    rw [show X i = Prod.fst ∘ (fun ω ↦ (X i ω, ε ω i)) from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_fst (α := ↥𝒳) (β := ℝ)).comap_le
  have hmPair_le : pairObsSpace X ε i ≤ m₀ := (hZ_meas i).comap_le
  have hmOther_meas : Measurable (otherObsFun X ε i) := by
    rw [measurable_pi_iff]
    intro k
    exact hZ_meas k.1
  have hmOther_le : otherObsSpace X ε i ≤ m₀ := hmOther_meas.comap_le
  have hind_fin : IndepFun (fun ω ↦ (X i ω, ε ω i)) (otherObsFun X ε i) P := by
    have h := hε.2.2.2.1.indepFun_finset {i} (Finset.univ.erase i)
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i Finset.univ)) hZ_meas
    have hmap1 : Measurable (fun f : ({ x : Fin n // x ∈ ({i} : Finset (Fin n)) } → ↥𝒳 × ℝ) ↦
        f ⟨i, Finset.mem_singleton_self i⟩) :=
      measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ :
        { x : Fin n // x ∈ ({i} : Finset (Fin n)) })
    have hmap2 : Measurable (fun (f : ({ x : Fin n // x ∈ Finset.univ.erase i } → ↥𝒳 × ℝ))
        (k : { k : Fin n // k ≠ i }) ↦
        f ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ k.1⟩⟩) := by
      rw [measurable_pi_iff]
      intro k
      exact measurable_pi_apply (⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ k.1⟩⟩ :
        { x : Fin n // x ∈ Finset.univ.erase i })
    exact h.comp hmap1 hmap2
  have hind_pair : @Indep Ω (pairObsSpace X ε i) (otherObsSpace X ε i) m₀ P := hind_fin
  have hm1_eps : Measurable[pairObsSpace X ε i] (fun ω ↦ ε ω i) :=
    measurable_snd.comp (comap_measurable (fun ω ↦ (X i ω, ε ω i)))
  have hm1_sq : Measurable[pairObsSpace X ε i] (fun ω ↦ (ε ω i) ^ 2) := hm1_eps.pow_const 2
  have h1 := condExp_sup_eq_condExp_of_indep hmX_le_pair hmPair_le hmOther_le hind_pair
    hm1_eps (hε.integrable_eps i)
  have h2 := condExp_sup_eq_condExp_of_indep hmX_le_pair hmPair_le hmOther_le hind_pair
    hm1_sq (hε.integrable_eps_sq i)
  exact ⟨h1.trans (hε.2.2.2.2.2.1 i), h2.trans (hε.2.2.2.2.2.2 i)⟩

private lemma integral_mul_eq_zero_of_condExp_zero {Ω : Type*} (m : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {u v : Ω → ℝ} (hu : StronglyMeasurable[m] u) (hv : Integrable v P)
    (huv : Integrable (u * v) P) (h0 : P[v | m] =ᵐ[P] 0) :
    ∫ ω, u ω * v ω ∂P = 0 := by
  have hpull := condExp_mul_of_stronglyMeasurable_left hu huv hv
  have hzero_ae : P[u * v | m] =ᵐ[P] 0 := by
    filter_upwards [hpull, h0] with ω h1 h2
    simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, mul_zero]
  calc ∫ ω, u ω * v ω ∂P = ∫ ω, (u * v) ω ∂P := rfl
    _ = ∫ ω, P[u * v | m] ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, (0 : ℝ) ∂P := integral_congr_ae hzero_ae
    _ = 0 := integral_zero _ _

private lemma integral_mul_eq_const_mul_of_condExp_const {Ω : Type*} (m : MeasurableSpace Ω)
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {u v : Ω → ℝ} (hu : StronglyMeasurable[m] u) (hv : Integrable v P)
    (huv : Integrable (u * v) P) {c : ℝ} (hc : P[v | m] =ᵐ[P] fun _ ↦ c) :
    ∫ ω, u ω * v ω ∂P = c * ∫ ω, u ω ∂P := by
  have hpull := condExp_mul_of_stronglyMeasurable_left hu huv hv
  have hcond_eq : P[u * v | m] =ᵐ[P] fun ω ↦ c * u ω := by
    filter_upwards [hpull, hc] with ω h1 h2
    simp only [Pi.mul_apply] at h1 h2 ⊢
    rw [h1, h2, mul_comm]
  calc ∫ ω, u ω * v ω ∂P = ∫ ω, (u * v) ω ∂P := rfl
    _ = ∫ ω, P[u * v | m] ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, c * u ω ∂P := integral_congr_ae hcond_eq
    _ = c * ∫ ω, u ω ∂P := integral_const_mul _ _

private lemma comap_allX_le_join {Ω : Type*} {n d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳] (X : Fin n → Ω → ↥𝒳)
    (ε : Ω → Fin n → ℝ) (i : Fin n) :
    MeasurableSpace.comap (fun ω (k : Fin n) ↦ X k ω) inferInstance ≤
      MeasurableSpace.comap (X i) inferInstance ⊔ otherObsSpace X ε i := by
  rw [MeasurableSpace.comap_process_pi]
  refine iSup_le fun k ↦ ?_
  by_cases hk : k = i
  · subst hk
    exact le_sup_left
  · let idx : { x : Fin n // x ≠ i } := ⟨k, hk⟩
    let evalk : ({ x : Fin n // x ≠ i } → ↥𝒳 × ℝ) → ↥𝒳 := fun f ↦ (f idx).1
    have hevalk : Measurable evalk :=
      measurable_fst.comp (measurable_pi_apply idx)
    have hcomp : X k = evalk ∘ otherObsFun X ε i := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono hevalk.comap_le).trans le_sup_right

private lemma measurable_otherObs_eps {Ω : Type*} {n d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳] (X : Fin n → Ω → ↥𝒳)
    (ε : Ω → Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    Measurable[MeasurableSpace.comap (X i) inferInstance ⊔ otherObsSpace X ε i]
      (fun ω ↦ ε ω j) := by
  let idx : { x : Fin n // x ≠ i } := ⟨j, Ne.symm hij⟩
  let f : ({ x : Fin n // x ≠ i } → ↥𝒳 × ℝ) → ℝ := fun z ↦ (z idx).2
  have hf : Measurable f := measurable_snd.comp (measurable_pi_apply idx)
  exact (hf.comp (comap_measurable (otherObsFun X ε i))).mono le_sup_right le_rfl

/-- Bias-variance conditional expectation identity for random-design predictors: when `v ω` and
`A ω` are measurable with respect to `(X_1, …, X_n)` with `v ∈ L²(P)` and `|A ω k j| ≤ 1` a.e.,
the cross-terms and off-diagonal noise terms vanish in expectation. -/
theorem IsCondZeroMeanVarNoise.integral_add_mulVec_sq {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    [MeasurableSpace ↥𝒳] {X : Fin n → Ω → ↥𝒳} {ε : Ω → Fin n → ℝ} {σ : ℝ}
    (hε : IsCondZeroMeanVarNoise P X ε σ)
    (v : Ω → Fin n → ℝ) (A : Ω → Matrix (Fin n) (Fin n) ℝ)
    (hv_meas : ∀ k, Measurable[MeasurableSpace.comap (fun ω i ↦ X i ω) inferInstance]
      (fun ω ↦ v ω k))
    (hv_memLp : ∀ k, MemLp (fun ω ↦ v ω k) 2 P)
    (hA_meas : ∀ k j, Measurable[MeasurableSpace.comap (fun ω i ↦ X i ω) inferInstance]
      (fun ω ↦ A ω k j))
    (hA_bd : ∀ᵐ ω ∂P, ∀ k j, |A ω k j| ≤ 1) :
    (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ ω, (v ω k + (A ω *ᵥ ε ω) k) ^ 2 ∂P =
      (n : ℝ)⁻¹ * ∑ k : Fin n, ∫ ω, v ω k ^ 2 ∂P +
        ((σ ^ 2) / (n : ℝ)) * ∫ ω, ((A ω)ᵀ * A ω).trace ∂P := by
  have hmAll_le : MeasurableSpace.comap (fun ω (i : Fin n) ↦ X i ω) inferInstance ≤ m₀ :=
    (measurable_pi_iff.mpr hε.measurable_X).comap_le
  have hmJoin_le : ∀ i : Fin n,
      MeasurableSpace.comap (X i) inferInstance ⊔ otherObsSpace X ε i ≤ m₀ := fun i ↦ by
    refine sup_le (hε.measurable_X i).comap_le (Measurable.comap_le ?_)
    rw [measurable_pi_iff]
    intro l
    exact (hε.measurable_X l.1).prodMk (hε.measurable_eps l.1)
  have hA_ae_le1 : ∀ k j, ∀ᵐ ω ∂P, |A ω k j| ≤ 1 := fun k j ↦
    hA_bd.mono fun _ hω ↦ hω k j
  have hA_mem_prod : ∀ k j,
      Integrable (fun ω ↦ A ω k j * ε ω j) P ∧ MemLp (fun ω ↦ A ω k j * ε ω j) 2 P :=
    fun k j ↦ by
      have hmeas : Measurable (fun ω ↦ A ω k j * ε ω j) :=
        ((hA_meas k j).mono hmAll_le le_rfl).mul (hε.measurable_eps j)
      have hmem : MemLp (fun ω ↦ A ω k j * ε ω j) 2 P := by
        refine (hε.memLp_eps j).of_le hmeas.aestronglyMeasurable ?_
        filter_upwards [hA_ae_le1 k j] with ω hω
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hω
      exact ⟨hmem.integrable one_le_two, hmem⟩
  have hA_eps_mem : ∀ k, MemLp (fun ω ↦ (A ω *ᵥ ε ω) k) 2 P := fun k ↦ by
    have heq : (fun ω ↦ (A ω *ᵥ ε ω) k) = fun ω ↦ ∑ j : Fin n, A ω k j * ε ω j := by
      ext ω; simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact memLp_finsetSum _ fun j _ ↦ (hA_mem_prod k j).2
  have hcross_zero : ∀ k j : Fin n, ∫ ω, v ω k * (A ω k j * ε ω j) ∂P = 0 := fun k j ↦ by
    have hvA_meas : StronglyMeasurable[MeasurableSpace.comap (X j) inferInstance ⊔
        otherObsSpace X ε j] (fun ω ↦ v ω k * A ω k j) :=
      (((hv_meas k).mul (hA_meas k j)).mono (comap_allX_le_join X ε j) le_rfl).stronglyMeasurable
    have hvA_mem : MemLp (fun ω ↦ v ω k * A ω k j) 2 P := by
      have hsm : Measurable (fun ω ↦ v ω k * A ω k j) :=
        ((hv_meas k).mono hmAll_le le_rfl).mul ((hA_meas k j).mono hmAll_le le_rfl)
      refine (hv_memLp k).of_le hsm.aestronglyMeasurable ?_
      filter_upwards [hA_ae_le1 k j] with ω hω
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hω
    have hprod_int : Integrable ((fun ω ↦ v ω k * A ω k j) * (fun ω ↦ ε ω j)) P :=
      hvA_mem.integrable_mul (hε.memLp_eps j)
    have h0 := integral_mul_eq_zero_of_condExp_zero
      (MeasurableSpace.comap (X j) inferInstance ⊔ otherObsSpace X ε j)
      (hmJoin_le j) hvA_meas (hε.integrable_eps j) hprod_int
      (condExp_join_eq_of_isCondNoise hε j).1
    calc ∫ ω, v ω k * (A ω k j * ε ω j) ∂P
        = ∫ ω, (v ω k * A ω k j) * ε ω j ∂P := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); ring
      _ = 0 := h0
  have hnoise_mul : ∀ k i j : Fin n,
      Integrable (fun ω ↦ (A ω k i * A ω k j) * (ε ω i * ε ω j)) P ∧
      ∫ ω, (A ω k i * A ω k j) * (ε ω i * ε ω j) ∂P =
        if i = j then σ ^ 2 * ∫ ω, A ω k i ^ 2 ∂P else 0 := fun k i j ↦ by
    have hint_prod : Integrable (fun ω ↦ (A ω k i * A ω k j) * (ε ω i * ε ω j)) P := by
      have hmeas : Measurable (fun ω ↦ (A ω k i * A ω k j) * (ε ω i * ε ω j)) :=
        (((hA_meas k i).mono hmAll_le le_rfl).mul ((hA_meas k j).mono hmAll_le le_rfl)).mul
          ((hε.measurable_eps i).mul (hε.measurable_eps j))
      refine (hε.integrable_eps_mul i j).norm.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [hA_ae_le1 k i, hA_ae_le1 k j] with ω hi hj
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        ((mul_le_of_le_one_left (abs_nonneg _) hi).trans hj)
    refine ⟨hint_prod, ?_⟩
    split_ifs with hij
    · subst hij
      have hAA_meas : StronglyMeasurable[MeasurableSpace.comap (X i) inferInstance ⊔
          otherObsSpace X ε i] (fun ω ↦ A ω k i ^ 2) :=
        (((hA_meas k i).pow_const 2).mono (comap_allX_le_join X ε i) le_rfl).stronglyMeasurable
      have hint_sq_prod : Integrable ((fun ω ↦ A ω k i ^ 2) * (fun ω ↦ ε ω i ^ 2)) P :=
        hint_prod.congr (ae_of_all _ fun ω ↦ by simp [Pi.mul_apply, sq])
      have hc := integral_mul_eq_const_mul_of_condExp_const
        (MeasurableSpace.comap (X i) inferInstance ⊔ otherObsSpace X ε i)
        (hmJoin_le i) hAA_meas (hε.integrable_eps_sq i) hint_sq_prod
        (condExp_join_eq_of_isCondNoise hε i).2
      calc ∫ ω, (A ω k i * A ω k i) * (ε ω i * ε ω i) ∂P
          = ∫ ω, A ω k i ^ 2 * ε ω i ^ 2 ∂P := by
            refine integral_congr_ae (ae_of_all _ fun ω ↦ by simp [sq])
        _ = σ ^ 2 * ∫ ω, A ω k i ^ 2 ∂P := hc
    · have heps_j_meas := measurable_otherObs_eps X ε hij
      have hfac_meas : StronglyMeasurable[MeasurableSpace.comap (X i) inferInstance ⊔
          otherObsSpace X ε i] (fun ω ↦ (A ω k i * A ω k j) * ε ω j) :=
        ((((hA_meas k i).mul (hA_meas k j)).mono (comap_allX_le_join X ε i) le_rfl).mul
          heps_j_meas).stronglyMeasurable
      have hint_fac : Integrable ((fun ω ↦ (A ω k i * A ω k j) * ε ω j) * (fun ω ↦ ε ω i)) P :=
        hint_prod.congr (ae_of_all _ fun ω ↦ by simp only [Pi.mul_apply]; ring)
      have h0 := integral_mul_eq_zero_of_condExp_zero
        (MeasurableSpace.comap (X i) inferInstance ⊔ otherObsSpace X ε i)
        (hmJoin_le i) hfac_meas (hε.integrable_eps i) hint_fac
        (condExp_join_eq_of_isCondNoise hε i).1
      calc ∫ ω, (A ω k i * A ω k j) * (ε ω i * ε ω j) ∂P
          = ∫ ω, ((A ω k i * A ω k j) * ε ω j) * ε ω i ∂P := by
            refine integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
        _ = 0 := h0
  have hint_v2 : ∀ k, Integrable (fun ω ↦ v ω k ^ 2) P := fun k ↦
    ((hv_memLp k).integrable_mul (hv_memLp k)).congr (ae_of_all _ fun ω ↦ (sq (v ω k)).symm)
  have hint_cross : ∀ k, Integrable (fun ω ↦ 2 * v ω k * (A ω *ᵥ ε ω) k) P := fun k ↦ by
    have hmul : Integrable (fun ω ↦ v ω k * (A ω *ᵥ ε ω) k) P :=
      (hv_memLp k).integrable_mul (hA_eps_mem k)
    exact (hmul.const_mul 2).congr (ae_of_all _ fun ω ↦ by ring)
  have hint_a2 : ∀ k, Integrable (fun ω ↦ (A ω *ᵥ ε ω) k ^ 2) P := fun k ↦
    ((hA_eps_mem k).integrable_mul (hA_eps_mem k)).congr
      (ae_of_all _ fun ω ↦ (sq ((A ω *ᵥ ε ω) k)).symm)
  have hk_eq : ∀ k, ∫ ω, (v ω k + (A ω *ᵥ ε ω) k) ^ 2 ∂P =
      ∫ ω, v ω k ^ 2 ∂P + σ ^ 2 * ∑ i : Fin n, ∫ ω, A ω k i ^ 2 ∂P := fun k ↦ by
    have hexp : (fun ω ↦ (v ω k + (A ω *ᵥ ε ω) k) ^ 2) =
        fun ω ↦ v ω k ^ 2 + 2 * v ω k * (A ω *ᵥ ε ω) k + (A ω *ᵥ ε ω) k ^ 2 := by
      ext ω; ring
    have hcross_k : ∫ ω, 2 * v ω k * (A ω *ᵥ ε ω) k ∂P = 0 := by
      have heq_c : (fun ω ↦ 2 * v ω k * (A ω *ᵥ ε ω) k) =
          fun ω ↦ 2 * ∑ j : Fin n, v ω k * (A ω k j * ε ω j) := by
        ext ω
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hint_term : ∀ j : Fin n, Integrable (fun ω ↦ v ω k * (A ω k j * ε ω j)) P :=
        fun j ↦ (hv_memLp k).integrable_mul (hA_mem_prod k j).2
      rw [heq_c, integral_const_mul, integral_finsetSum _ fun j _ ↦ hint_term j]
      simp [hcross_zero k]
    have ha2_k : ∫ ω, (A ω *ᵥ ε ω) k ^ 2 ∂P = σ ^ 2 * ∑ i : Fin n, ∫ ω, A ω k i ^ 2 ∂P := by
      have heq_a : (fun ω ↦ (A ω *ᵥ ε ω) k ^ 2) =
          fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, (A ω k i * A ω k j) * (ε ω i * ε ω j) := by
        ext ω
        simp only [sq, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq_a, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (hnoise_mul k i j).1]
      calc ∑ i : Fin n, ∫ ω, ∑ j : Fin n, (A ω k i * A ω k j) * (ε ω i * ε ω j) ∂P
          = ∑ i : Fin n, ∑ j : Fin n, ∫ ω, (A ω k i * A ω k j) * (ε ω i * ε ω j) ∂P :=
            Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ (hnoise_mul k i j).1
        _ = ∑ i : Fin n, σ ^ 2 * ∫ ω, A ω k i ^ 2 ∂P := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [(hnoise_mul k i _).2]
            simp
        _ = σ ^ 2 * ∑ i : Fin n, ∫ ω, A ω k i ^ 2 ∂P := (Finset.mul_sum _ _ _).symm
    have hsum_int : Integrable (fun ω ↦ v ω k ^ 2 + 2 * v ω k * (A ω *ᵥ ε ω) k) P :=
      (hint_v2 k).add (hint_cross k)
    rw [hexp, integral_add hsum_int (hint_a2 k), integral_add (hint_v2 k) (hint_cross k),
      hcross_k, add_zero, ha2_k]
  have hA2_int : ∀ k i : Fin n, Integrable (fun ω ↦ A ω k i ^ 2) P := fun k i ↦ by
    have hm : Measurable (fun ω ↦ A ω k i ^ 2) :=
      ((hA_meas k i).mono hmAll_le le_rfl).pow_const 2
    refine Integrable.of_mem_Icc (0 : ℝ) 1 hm.aemeasurable ?_
    filter_upwards [hA_ae_le1 k i] with ω hω
    refine ⟨sq_nonneg _, ?_⟩
    rw [← sq_abs]
    nlinarith [abs_nonneg (A ω k i)]
  have htr_eq : ∫ ω, ((A ω)ᵀ * A ω).trace ∂P =
      ∑ k : Fin n, ∑ i : Fin n, ∫ ω, A ω k i ^ 2 ∂P := by
    have heq_tr : (fun ω ↦ ((A ω)ᵀ * A ω).trace) =
        fun ω ↦ ∑ k : Fin n, ∑ i : Fin n, A ω k i ^ 2 := by
      ext ω
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
      exact Finset.sum_comm
    rw [heq_tr, integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun i _ ↦ hA2_int k i]
    refine Finset.sum_congr rfl fun k _ ↦ integral_finsetSum _ fun i _ ↦ hA2_int k i
  simp_rw [hk_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← htr_eq]
  rw [mul_add]
  congr 1
  ring

end ConditionalNoise

/-! ### Integrability, measurability, and uniform bounds for random-design operators -/

section RandomDesignHelpers

/-- If `0 ≤ A` and `A ≤ 1` as real matrices, then `|A k j| ≤ 1` for all entries `(k, j)`. -/
theorem abs_entry_le_one_of_nonneg_le_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA0 : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ A) (hA1 : A ≤ 1) (k j : Fin n) :
    |A k j| ≤ 1 := by
  have hA_psd : A.PosSemidef := by simpa only [sub_zero] using Matrix.le_iff.mp hA0
  have hAT : Aᵀ = A := hA_psd.isHermitian.eq
  have hAA_le : Aᵀ * A ≤ 1 := by
    rw [hAT]
    exact (posSemidef_mul_self_le hA_psd hA1).trans hA1
  have hdiff_psd : ((1 : Matrix (Fin n) (Fin n) ℝ) - Aᵀ * A).PosSemidef := Matrix.le_iff.mp hAA_le
  have hdiag : (1 - Aᵀ * A) j j ≥ 0 := by
    have h := hdiff_psd.dotProduct_mulVec_nonneg (Pi.single j (1 : ℝ))
    simp only [dotProduct, Matrix.mulVec, Pi.single_apply, star_trivial, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact h
  have hsum_le1 : ∑ l : Fin n, A l j ^ 2 ≤ 1 := by
    have h1 : (1 - Aᵀ * A) j j = 1 - ∑ l : Fin n, A l j ^ 2 := by
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
    linarith
  have hsq_le : A k j ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun l : Fin n ↦ A l j ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ k)).trans hsum_le1
  exact abs_le.mpr (abs_le_of_sq_le_sq' (hsq_le.trans_eq (one_pow 2).symm) zero_le_one)

theorem continuous_eval_rkhs {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳]
    {ρ : Measure ↥𝒳} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] (M : HasMercerDecomposition ρ H) (f : H) :
    Continuous (⇑f) := by
  have heq : (⇑f : ↥𝒳 → ℝ) = fun x ↦ ⟪f, RKHS.kerFun H x 1⟫_ℝ := by
    ext x
    calc f x = ⟪f x, (1 : ℝ)⟫_ℝ := by simp
      _ = ⟪f, RKHS.kerFun H x 1⟫_ℝ := (RKHS.inner_kerFun x 1 f).symm
  rw [heq]
  exact continuous_const.inner (M.continuous_kerFun.clm_apply continuous_const)

theorem memLp_rkhs_of_mercer {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳] {ρ : Measure ↥𝒳} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ] (M : HasMercerDecomposition ρ H)
    (f : H) :
    MemLp (⇑f) 2 ρ := by
  have hcont : Continuous (⇑f) := continuous_eval_rkhs M f
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  have hbd_int : Integrable (fun x : ↥𝒳 ↦ ‖f‖ ^ 2 * RKHS.kernel H x x 1) ρ :=
    M.integrable_diag.const_mul _
  refine Integrable.mono' hbd_int (hcont.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hf_le : |f x| ≤ ‖f‖ * Real.sqrt (RKHS.kernel H x x 1) := by
    have h := (isScalarIdKernel_self H).norm_apply_le f x
    rw [mul_comm] at h
    simpa only [Real.norm_eq_abs] using h
  have hsq : f x ^ 2 ≤ ‖f‖ ^ 2 * RKHS.kernel H x x 1 := by
    calc f x ^ 2 = |f x| ^ 2 := (sq_abs _).symm
      _ ≤ (‖f‖ * Real.sqrt (RKHS.kernel H x x 1)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hf_le 2
      _ = ‖f‖ ^ 2 * Real.sqrt (RKHS.kernel H x x 1) ^ 2 := mul_pow _ _ 2
      _ = ‖f‖ ^ 2 * RKHS.kernel H x x 1 := by
          rw [Real.sq_sqrt (HasMercerDecomposition.diag_nonneg x)]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hsq

theorem memLp_linear_of_integrable_sq {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳] {ρ : Measure ↥𝒳}
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    (α : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun x : ↥𝒳 ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), α⟫_ℝ) 2 ρ := by
  have hcont : Continuous (fun x : ↥𝒳 ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), α⟫_ℝ) :=
    continuous_subtype_val.inner continuous_const
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  refine Integrable.mono' (hX2.const_mul (‖α‖ ^ 2)) (hcont.pow 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hcs := abs_real_inner_le_norm (x : EuclideanSpace ℝ (Fin d)) α
  calc ⟪(x : EuclideanSpace ℝ (Fin d)), α⟫_ℝ ^ 2
      = |⟪(x : EuclideanSpace ℝ (Fin d)), α⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖(x : EuclideanSpace ℝ (Fin d))‖ * ‖α‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ = ‖α‖ ^ 2 * ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by ring

/-- When `Measure.map (X i) P = ρ`, `predRisk P X (fun _ ↦ f) fStar = ∫ x, (f x - fStar x)^2 ∂ρ`
and equals `∫ ω, fixedPredRisk (X · ω) f fStar ∂P`. -/
theorem predRisk_det_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} (hn : 0 < n) {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    [MeasurableSpace ↥𝒳] {ρ : Measure ↥𝒳} {X : Fin n → Ω → ↥𝒳}
    (hX_meas : ∀ i, Measurable (X i)) (hX_dist : ∀ i, Measure.map (X i) P = ρ)
    {f fStar : ↥𝒳 → ℝ} (hf : MemLp f 2 ρ) (hfStar : MemLp fStar 2 ρ) :
    predRisk P X (fun _ ↦ f) fStar = ∫ x : ↥𝒳, (f x - fStar x) ^ 2 ∂ρ ∧
      Integrable (fun ω ↦ fixedPredRisk (fun i ↦ X i ω) f fStar) P ∧
      ∫ ω, fixedPredRisk (fun i ↦ X i ω) f fStar ∂P =
        predRisk P X (fun _ ↦ f) fStar := by
  have hg_mem : MemLp (fun x : ↥𝒳 ↦ f x - fStar x) 2 ρ := hf.sub hfStar
  have hg2_int : Integrable (fun x : ↥𝒳 ↦ (f x - fStar x) ^ 2) ρ :=
    (memLp_two_iff_integrable_sq hg_mem.aestronglyMeasurable).mp hg_mem
  have hi_int : ∀ i : Fin n, Integrable (fun ω ↦ (f (X i ω) - fStar (X i ω)) ^ 2) P := fun i ↦ by
    have hmap : Integrable (fun x : ↥𝒳 ↦ (f x - fStar x) ^ 2) (Measure.map (X i) P) := by
      rwa [hX_dist i]
    exact (integrable_map_measure hmap.aestronglyMeasurable (hX_meas i).aemeasurable).mp hmap
  have hi_eq : ∀ i : Fin n, ∫ ω, (f (X i ω) - fStar (X i ω)) ^ 2 ∂P =
      ∫ x : ↥𝒳, (f x - fStar x) ^ 2 ∂ρ := fun i ↦ by
    have hasm : AEStronglyMeasurable (fun x : ↥𝒳 ↦ (f x - fStar x) ^ 2) (Measure.map (X i) P) := by
      rw [hX_dist i]; exact hg2_int.aestronglyMeasurable
    have h := integral_map (hX_meas i).aemeasurable hasm (μ := P)
    rw [hX_dist i] at h
    exact h.symm
  have hpred : predRisk P X (fun _ ↦ f) fStar = ∫ x : ↥𝒳, (f x - fStar x) ^ 2 ∂ρ := by
    rw [predRisk_def]
    simp_rw [hi_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc]
    rw [inv_mul_cancel₀ (Nat.cast_pos.mpr hn).ne', one_mul]
  have hfixed_int : Integrable (fun ω ↦ fixedPredRisk (fun i ↦ X i ω) f fStar) P := by
    have heq : (fun ω ↦ fixedPredRisk (fun i ↦ X i ω) f fStar) =
        fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (f (X i ω) - fStar (X i ω)) ^ 2 := by
      ext ω; rw [fixedPredRisk_def]
    rw [heq]
    exact (integrable_finsetSum _ fun i _ ↦ hi_int i).const_mul _
  have hfixed_eq : ∫ ω, fixedPredRisk (fun i ↦ X i ω) f fStar ∂P =
      predRisk P X (fun _ ↦ f) fStar := by
    have heq : (fun ω ↦ fixedPredRisk (fun i ↦ X i ω) f fStar) =
        fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (f (X i ω) - fStar (X i ω)) ^ 2 := by
      ext ω; rw [fixedPredRisk_def]
    rw [heq, integral_const_mul, integral_finsetSum _ fun i _ ↦ hi_int i, predRisk_def]
  exact ⟨hpred, hfixed_int, hfixed_eq⟩

theorem measurable_designMatrix_pi {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳] (i : Fin n) (j : Fin d) :
    Measurable (fun pts : Fin n → ↥𝒳 ↦ designMatrix pts i j) := by
  have hcont : Continuous (fun x : ↥𝒳 ↦ (x : EuclideanSpace ℝ (Fin d)) j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_subtype_val
  exact hcont.measurable.comp (measurable_pi_apply i)

theorem measurable_kernelMatrix_pi {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳] {ρ : Measure ↥𝒳} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (M : HasMercerDecomposition ρ H) (i j : Fin n) :
    Measurable (fun pts : Fin n → ↥𝒳 ↦ kernelMatrix H pts i j) := by
  have heq : (fun pts : Fin n → ↥𝒳 ↦ kernelMatrix H pts i j) =
      fun pts ↦ (n : ℝ)⁻¹ * RKHS.kernel H (pts i) (pts j) 1 := by
    ext pts; rw [kernelMatrix_apply]
  rw [heq]
  have h_eval : Measurable (fun pts : Fin n → ↥𝒳 ↦ (pts i, pts j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hker : Measurable (fun pts : Fin n → ↥𝒳 ↦ RKHS.kernel H (pts i) (pts j) 1) :=
    M.continuous_kernel.measurable.comp h_eval
  exact measurable_const.mul hker

theorem memLp_hatMatrix_residual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳]
    {X : Fin n → Ω → ↥𝒳} (hX_meas : ∀ i, Measurable (X i))
    {fStar0 : ↥𝒳 → ℝ} (hf0_meas : Measurable fStar0)
    (hf_mem : ∀ j, MemLp (fun ω ↦ fStar0 (X j ω)) 2 P)
    (A_fn : (Fin n → ↥𝒳) → Matrix (Fin n) (Fin n) ℝ)
    (hA_pi : ∀ k j, Measurable (fun pts : Fin n → ↥𝒳 ↦ A_fn pts k j))
    (hA_bd : ∀ ω k j, |A_fn (fun i ↦ X i ω) k j| ≤ 1) (k : Fin n) :
    MemLp (fun ω ↦ (A_fn (fun i ↦ X i ω) *ᵥ fun j ↦ fStar0 (X j ω)) k - fStar0 (X k ω)) 2 P := by
  have h1_meas :
      Measurable (fun ω ↦ (A_fn (fun i ↦ X i ω) *ᵥ fun j ↦ fStar0 (X j ω)) k) := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ ↦
      ((hA_pi k j).comp (measurable_pi_iff.mpr hX_meas)).mul (hf0_meas.comp (hX_meas j))
  have hsum_mem : MemLp (fun ω ↦ ∑ j : Fin n, ‖fStar0 (X j ω)‖) 2 P :=
    memLp_finsetSum _ fun j _ ↦ (hf_mem j).norm
  have h1_mem :
      MemLp (fun ω ↦ (A_fn (fun i ↦ X i ω) *ᵥ fun j ↦ fStar0 (X j ω)) k) 2 P := by
    refine hsum_mem.of_le h1_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
    calc |∑ j : Fin n, A_fn (fun i ↦ X i ω) k j * fStar0 (X j ω)|
        ≤ ∑ j : Fin n, |A_fn (fun i ↦ X i ω) k j * fStar0 (X j ω)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, ‖fStar0 (X j ω)‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) (hA_bd ω k j)
      _ = ‖∑ j : Fin n, ‖fStar0 (X j ω)‖‖ :=
          (Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).symm
  exact h1_mem.sub (hf_mem k)

end RandomDesignHelpers

end Papers.arxiv_2605_11806
