module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aimin Guo, "Gaussian limits for non-cyclic
   and elementary abelian Sylow subgroups of the multiplicative group", arXiv:2611.13753 (v1),
   https://arxiv.org/abs/2611.13753v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bernoulli Association, Discrete-Derivative Covariance Bound, and Symmetric-Sum Tail Bound

Provides the finite-product Bernoulli discrete derivative `boolDiff`, the positive association and
covariance bound `cov_ge_zero_and_le_sum_boolDiff` (`eq:covbound`), and the elementary
symmetric-sum lower-tail bound for independent Bernoulli sums (`bernoulliFinsetSum_le_tail`).
All statements build on canonical `Mathlib` carriers under standard Lean axioms.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal unitInterval

namespace ProbabilityTheory

section DiscreteDerivativeAndCovBound

/-- Discrete coordinate derivative `D_i F(ω) = F(ω|_{i ↦ true}) - F(ω|_{i ↦ false})` on a
Boolean product space. -/
def boolDiff {ι : Type*} [DecidableEq ι] (F : (ι → Bool) → ℝ) (i : ι) (ω : ι → Bool) : ℝ :=
  F (Function.update ω i true) - F (Function.update ω i false)

lemma boolDiff_def {ι : Type*} [DecidableEq ι] (F : (ι → Bool) → ℝ) (i : ι) (ω : ι → Bool) :
    boolDiff F i ω = F (Function.update ω i true) - F (Function.update ω i false) := rfl

@[simp, grind =]
lemma boolDiff_apply {ι : Type*} [DecidableEq ι] (F : (ι → Bool) → ℝ) (i : ι) (ω : ι → Bool) :
    boolDiff F i ω = F (Function.update ω i true) - F (Function.update ω i false) := rfl

lemma boolDiff_update_self {ι : Type*} [DecidableEq ι] (F : (ι → Bool) → ℝ) (i : ι)
    (ω : ι → Bool) (b : Bool) :
    boolDiff F i (Function.update ω i b) = boolDiff F i ω := by
  simp [boolDiff]

lemma boolDiff_nonneg_of_monotone {ι : Type*} [DecidableEq ι] {F : (ι → Bool) → ℝ}
    (hF : Monotone F) (i : ι) (ω : ι → Bool) : 0 ≤ boolDiff F i ω := by
  rw [boolDiff_apply, sub_nonneg]
  refine hF (fun j ↦ ?_)
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

private lemma measurable_of_fintype_bool {ι : Type*} [Finite ι]
    (f : (ι → Bool) → ℝ) : Measurable f := by
  classical
  have := Fintype.ofFinite ι
  intro s _
  have hpre : f ⁻¹' s = ⋃ ω ∈ Finset.univ.filter (fun ω ↦ f ω ∈ s), ({ω} : Set (ι → Bool)) := by
    ext ω; simp
  rw [hpre]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun ω _ ↦ measurableSet_singleton ω

private lemma memLp_two_of_fintype_bool {ι : Type*} [Finite ι]
    (μ : Measure (ι → Bool)) [IsFiniteMeasure μ] (f : (ι → Bool) → ℝ) : MemLp f 2 μ := by
  classical
  have := Fintype.ofFinite ι
  refine MemLp.of_bound (measurable_of_fintype_bool f).aestronglyMeasurable
    (∑ ω : ι → Bool, ‖f ω‖) (ae_of_all _ fun ω ↦ ?_)
  exact Finset.single_le_sum (f := fun η : ι → Bool ↦ ‖f η‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ ω)

private lemma cauchy_schwarz_integral_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * (∫ ω, g ω ^ 2 ∂μ) := by
  let A : ℝ := ∫ ω, f ω ^ 2 ∂μ
  let B : ℝ := ∫ ω, f ω * g ω ∂μ
  let C : ℝ := ∫ ω, g ω ^ 2 ∂μ
  have hA_int : Integrable (fun ω ↦ f ω ^ 2) μ :=
    (hf.integrable_mul hf).congr (ae_of_all _ fun ω ↦ (sq (f ω)).symm)
  have hB_int : Integrable (fun ω ↦ f ω * g ω) μ := hf.integrable_mul hg
  have hC_int : Integrable (fun ω ↦ g ω ^ 2) μ :=
    (hg.integrable_mul hg).congr (ae_of_all _ fun ω ↦ (sq (g ω)).symm)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := fun t ↦ by
    have hnonneg : 0 ≤ ∫ ω, (t * f ω - g ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hrew : (fun ω ↦ (t * f ω - g ω) ^ 2) =
        fun ω ↦ (t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω)) + g ω ^ 2 := by
      ext ω; ring
    have hlin : ∫ ω, (t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω)) + g ω ^ 2 ∂μ =
        t ^ 2 * A - 2 * t * B + C := by
      rw [integral_add (f := fun ω ↦ t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω))
          (g := fun ω ↦ g ω ^ 2) ((hA_int.const_mul (t ^ 2)).sub (hB_int.const_mul (2 * t)))
          hC_int,
        integral_sub (f := fun ω ↦ t ^ 2 * f ω ^ 2) (g := fun ω ↦ 2 * t * (f ω * g ω))
          (hA_int.const_mul (t ^ 2)) (hB_int.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    rw [hrew, hlin] at hnonneg
    exact hnonneg
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hA0 with hAeq | hAlt
  · have hB0 : B = 0 := by
      by_contra hBne
      have hq := hquad ((C + 1) / (2 * B))
      rw [← hAeq, mul_zero, zero_sub] at hq
      have hdiv : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp
      linarith
    change B ^ 2 ≤ A * C
    rw [← hAeq, hB0]; norm_num
  · have hq := hquad (B / A)
    have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      have : A ≠ 0 := hAlt.ne'
      field_simp; ring
    rw [hsimp, sub_nonneg, div_le_iff₀ hAlt] at hq
    change B ^ 2 ≤ A * C
    linarith

private lemma integral_bernoulli_pair_sub (p : I) (f g : Bool → ℝ) :
    ∫ b₁ : Bool, (∫ b₂ : Bool, f b₁ * (g b₁ - g b₂) ∂bernoulliMeasure true false p)
        ∂bernoulliMeasure true false p =
      (p : ℝ) * (1 - (p : ℝ)) * ((f true - f false) * (g true - g false)) := by
  simp only [integral_bernoulliMeasure, smul_eq_mul]
  ring

private def hybridBool {m : ℕ} (k : ℕ) (ω η : Fin m → Bool) : Fin m → Bool :=
  fun j ↦ if j.1 < k then ω j else η j

private lemma hybridBool_zero {m : ℕ} (ω η : Fin m → Bool) : hybridBool 0 ω η = η := by
  ext j; simp [hybridBool]

private lemma hybridBool_self {m : ℕ} (ω η : Fin m → Bool) : hybridBool m ω η = ω := by
  ext j; simp [hybridBool, j.isLt]

private lemma hybridBool_succ_eq_update {m : ℕ} (i : Fin m) (ω η : Fin m → Bool) :
    hybridBool (i.1 + 1) ω η = Function.update (hybridBool i.1 ω η) i (ω i) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [hybridBool]
  · have hne : j.1 ≠ i.1 := fun h ↦ hj (Fin.ext h)
    simp only [hybridBool, Function.update_of_ne hj]
    have hiff : j.1 < i.1 + 1 ↔ j.1 < i.1 := by omega
    simp [hiff]

private lemma hybridBool_eq_update {m : ℕ} (i : Fin m) (ω η : Fin m → Bool) :
    hybridBool i.1 ω η = Function.update (hybridBool i.1 ω η) i (η i) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp [hybridBool]
  · simp [Function.update_of_ne hj]

private lemma map_hybridBool_eq {m : ℕ} (θ : Fin m → I) (k : ℕ) :
    let μ : Measure (Fin m → Bool) := Measure.pi fun i ↦ bernoulliMeasure true false (θ i)
    (μ.prod μ).map (fun p : (Fin m → Bool) × (Fin m → Bool) ↦ hybridBool k p.1 p.2) = μ := by
  intro μ
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas : Measurable (fun p : (Fin m → Bool) × (Fin m → Bool) ↦ hybridBool k p.1 p.2) :=
    measurable_pi_iff.mpr fun j ↦ by
      by_cases hjk : j.1 < k
      · have h : (fun p : (Fin m → Bool) × (Fin m → Bool) ↦ hybridBool k p.1 p.2 j) =
            fun p ↦ p.1 j := funext fun p ↦ ite_eq_left_iff.mpr fun h ↦ absurd hjk h
        rw [h]; exact (measurable_pi_apply j).comp measurable_fst
      · have h : (fun p : (Fin m → Bool) × (Fin m → Bool) ↦ hybridBool k p.1 p.2 j) =
            fun p ↦ p.2 j := funext fun p ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hjk
        rw [h]; exact (measurable_pi_apply j).comp measurable_snd
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let A₁ : Set (Fin m → Bool) := {ω | ∀ j : Fin m, j.1 < k → ω j ∈ s j}
  let A₂ : Set (Fin m → Bool) := {η | ∀ j : Fin m, ¬ (j.1 < k) → η j ∈ s j}
  have hpre : (fun p : (Fin m → Bool) × (Fin m → Bool) ↦ hybridBool k p.1 p.2) ⁻¹'
      Set.univ.pi s = A₁ ×ˢ A₂ := by
    ext ⟨ω, η⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Set.mem_ofPred_eq, A₁, A₂,
      hybridBool]
    refine ⟨fun h ↦ ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩, fun ⟨h1, h2⟩ j ↦ ?_⟩
    · simpa [hj] using h j
    · simpa [hj] using h j
    · by_cases hjk : j.1 < k
      · simp [hjk, h1 j hjk]
      · simp [hjk, h2 j hjk]
  let s₁ : Fin m → Set Bool := fun j ↦ if j.1 < k then s j else Set.univ
  let s₂ : Fin m → Set Bool := fun j ↦ if j.1 < k then Set.univ else s j
  have hs₁ : A₁ = Set.univ.pi s₁ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, A₁, s₁]
    exact ⟨fun h j ↦ by by_cases hj : j.1 < k <;> simp [hj, h],
      fun h j hj ↦ by simpa [hj] using h j⟩
  have hs₂ : A₂ = Set.univ.pi s₂ := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, A₂, s₂]
    exact ⟨fun h j ↦ by by_cases hj : j.1 < k <;> simp [hj, h],
      fun h j hj ↦ by simpa [hj] using h j⟩
  rw [hpre, Measure.prod_prod, hs₁, hs₂, Measure.pi_pi _ s₁, Measure.pi_pi _ s₂,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j.1 < k <;> simp [s₁, s₂, hj]

private lemma integral_hybrid_step_eq_fin {n : ℕ} (θ : Fin (n + 1) → I)
    (F G : (Fin (n + 1) → Bool) → ℝ) (i : Fin (n + 1)) :
    let μ : Measure (Fin (n + 1) → Bool) := Measure.pi fun j ↦ bernoulliMeasure true false (θ j)
    (∫ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool),
        F p.1 * (G (Function.update (hybridBool i.1 p.1 p.2) i (p.1 i)) -
          G (Function.update (hybridBool i.1 p.1 p.2) i (p.2 i))) ∂(μ.prod μ)) =
      (θ i : ℝ) * (1 - (θ i : ℝ)) *
        ∫ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool),
          boolDiff F i p.1 * boolDiff G i (hybridBool i.1 p.1 p.2) ∂(μ.prod μ) := by
  intro μ
  let β : Measure Bool := bernoulliMeasure true false (θ i)
  let μ' : Measure (Fin n → Bool) :=
    Measure.pi fun j : Fin n ↦ bernoulliMeasure true false (θ (i.succAbove j))
  let e : (Fin (n + 1) → Bool) ≃ᵐ (Bool × (Fin n → Bool)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) i
  have hmp : MeasurePreserving e μ (β.prod μ') :=
    measurePreserving_piFinSuccAbove (fun j ↦ bernoulliMeasure true false (θ j)) i
  have hmp_prod : MeasurePreserving (e.prodCongr e) (μ.prod μ) ((β.prod μ').prod (β.prod μ')) :=
    hmp.prod hmp
  let hyb' : (Fin n → Bool) → (Fin n → Bool) → (Fin (n + 1) → Bool) :=
    fun ω' η' j ↦ if j.1 < i.1 then e.symm (false, ω') j else e.symm (false, η') j
  have he_symm_apply_self : ∀ b ω', e.symm (b, ω') i = b := fun b ω' ↦ by
    change i.insertNth (α := fun _ ↦ Bool) b ω' i = b
    exact Fin.insertNth_apply_same (α := fun _ ↦ Bool) i b ω'
  have he_symm_apply_succAbove : ∀ b ω' k, e.symm (b, ω') (i.succAbove k) = ω' k :=
    fun b ω' k ↦ by
      change i.insertNth (α := fun _ ↦ Bool) b ω' (i.succAbove k) = ω' k
      exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Bool) i b ω' k
  have he_symm_update : ∀ b₁ ω' b₂ η' b,
      Function.update (hybridBool i.1 (e.symm (b₁, ω')) (e.symm (b₂, η'))) i b =
        Function.update (hyb' ω' η') i b := fun b₁ ω' b₂ η' b ↦ by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp only [Function.update_of_ne hj, hybridBool, hyb']
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp [he_symm_apply_succAbove]
  have hLHS :
      (∫ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool),
          F p.1 * (G (Function.update (hybridBool i.1 p.1 p.2) i (p.1 i)) -
            G (Function.update (hybridBool i.1 p.1 p.2) i (p.2 i))) ∂(μ.prod μ)) =
        ∫ q : (Bool × (Fin n → Bool)) × (Bool × (Fin n → Bool)),
          F (e.symm q.1) * (G (Function.update (hyb' q.1.2 q.2.2) i q.1.1) -
            G (Function.update (hyb' q.1.2 q.2.2) i q.2.1)) ∂((β.prod μ').prod (β.prod μ')) := by
    rw [← hmp_prod.symm.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun ⟨⟨b₁, ω'⟩, ⟨b₂, η'⟩⟩ ↦ ?_)
    change F (e.symm (b₁, ω')) * (G (Function.update (hybridBool i.1 (e.symm (b₁, ω'))
        (e.symm (b₂, η'))) i (e.symm (b₁, ω') i)) -
      G (Function.update (hybridBool i.1 (e.symm (b₁, ω')) (e.symm (b₂, η'))) i
        (e.symm (b₂, η') i))) = _
    rw [he_symm_apply_self, he_symm_apply_self, he_symm_update, he_symm_update]
  have hRHS :
      (∫ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool),
          boolDiff F i p.1 * boolDiff G i (hybridBool i.1 p.1 p.2) ∂(μ.prod μ)) =
        ∫ q : (Bool × (Fin n → Bool)) × (Bool × (Fin n → Bool)),
          boolDiff F i (e.symm (false, q.1.2)) * boolDiff G i (hyb' q.1.2 q.2.2)
            ∂((β.prod μ').prod (β.prod μ')) := by
    rw [← hmp_prod.symm.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun ⟨⟨b₁, ω'⟩, ⟨b₂, η'⟩⟩ ↦ ?_)
    have hF_eq : boolDiff F i (e.symm (b₁, ω')) = boolDiff F i (e.symm (false, ω')) := by
      have hupd : e.symm (b₁, ω') = Function.update (e.symm (false, ω')) i b₁ := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [he_symm_apply_self]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simp [he_symm_apply_succAbove]
      rw [hupd, boolDiff_update_self]
    have hG_eq : boolDiff G i (hybridBool i.1 (e.symm (b₁, ω')) (e.symm (b₂, η'))) =
        boolDiff G i (hyb' ω' η') := by
      have heq : Function.update (hybridBool i.1 (e.symm (b₁, ω')) (e.symm (b₂, η'))) i true =
          Function.update (hyb' ω' η') i true := he_symm_update b₁ ω' b₂ η' true
      have heq' : Function.update (hybridBool i.1 (e.symm (b₁, ω')) (e.symm (b₂, η'))) i false =
          Function.update (hyb' ω' η') i false := he_symm_update b₁ ω' b₂ η' false
      simp only [boolDiff_apply, heq, heq']
    change boolDiff F i (e.symm (b₁, ω')) *
        boolDiff G i (hybridBool i.1 (e.symm (b₁, ω')) (e.symm (b₂, η'))) = _
    rw [hF_eq, hG_eq]
  have hL_fub :
      (∫ q : (Bool × (Fin n → Bool)) × (Bool × (Fin n → Bool)),
          F (e.symm q.1) * (G (Function.update (hyb' q.1.2 q.2.2) i q.1.1) -
            G (Function.update (hyb' q.1.2 q.2.2) i q.2.1)) ∂((β.prod μ').prod (β.prod μ'))) =
        ∫ ω' : Fin n → Bool, ∫ η' : Fin n → Bool,
          (θ i : ℝ) * (1 - (θ i : ℝ)) *
            (boolDiff F i (e.symm (false, ω')) * boolDiff G i (hyb' ω' η')) ∂μ' ∂μ' := by
    rw [integral_prod _ Integrable.of_finite]
    have h1 : ∀ q₁ : Bool × (Fin n → Bool),
        (∫ q₂ : Bool × (Fin n → Bool),
          F (e.symm q₁) * (G (Function.update (hyb' q₁.2 q₂.2) i q₁.1) -
            G (Function.update (hyb' q₁.2 q₂.2) i q₂.1)) ∂(β.prod μ')) =
        ∫ η' : Fin n → Bool, ∫ b₂ : Bool,
          F (e.symm q₁) * (G (Function.update (hyb' q₁.2 η') i q₁.1) -
            G (Function.update (hyb' q₁.2 η') i b₂)) ∂β ∂μ' := fun q₁ ↦
      integral_prod_symm _ Integrable.of_finite
    simp_rw [h1]
    rw [integral_prod_symm _ Integrable.of_finite]
    refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
    dsimp only
    have h2 : (∫ b₁ : Bool, ∫ η' : Fin n → Bool, ∫ b₂ : Bool,
          F (e.symm (b₁, ω')) * (G (Function.update (hyb' ω' η') i b₁) -
            G (Function.update (hyb' ω' η') i b₂)) ∂β ∂μ' ∂β) =
        ∫ η' : Fin n → Bool, ∫ b₁ : Bool, ∫ b₂ : Bool,
          F (e.symm (b₁, ω')) * (G (Function.update (hyb' ω' η') i b₁) -
            G (Function.update (hyb' ω' η') i b₂)) ∂β ∂β ∂μ' :=
      integral_integral_swap Integrable.of_finite
    rw [h2]
    refine integral_congr_ae (ae_of_all _ fun η' ↦ ?_)
    have hev := integral_bernoulli_pair_sub (θ i)
      (fun b ↦ F (e.symm (b, ω'))) (fun b ↦ G (Function.update (hyb' ω' η') i b))
    have hF_diff : F (e.symm (true, ω')) - F (e.symm (false, ω')) =
        boolDiff F i (e.symm (false, ω')) := by
      have hupd : ∀ b, e.symm (b, ω') = Function.update (e.symm (false, ω')) i b := fun b ↦ by
        ext j
        by_cases hj : j = i
        · subst hj; simp [he_symm_apply_self]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simp [he_symm_apply_succAbove]
      rw [hupd true, hupd false, boolDiff_apply]
      simp [Function.update_idem]
    have hG_diff : G (Function.update (hyb' ω' η') i true) -
        G (Function.update (hyb' ω' η') i false) = boolDiff G i (hyb' ω' η') := rfl
    rw [hF_diff, hG_diff] at hev
    exact hev
  have hR_fub :
      (∫ q : (Bool × (Fin n → Bool)) × (Bool × (Fin n → Bool)),
          boolDiff F i (e.symm (false, q.1.2)) * boolDiff G i (hyb' q.1.2 q.2.2)
            ∂((β.prod μ').prod (β.prod μ'))) =
        ∫ ω' : Fin n → Bool, ∫ η' : Fin n → Bool,
          boolDiff F i (e.symm (false, ω')) * boolDiff G i (hyb' ω' η') ∂μ' ∂μ' := by
    rw [integral_prod _ Integrable.of_finite]
    have h1 : ∀ q₁ : Bool × (Fin n → Bool),
        (∫ q₂ : Bool × (Fin n → Bool),
          boolDiff F i (e.symm (false, q₁.2)) * boolDiff G i (hyb' q₁.2 q₂.2) ∂(β.prod μ')) =
        ∫ η' : Fin n → Bool,
          boolDiff F i (e.symm (false, q₁.2)) * boolDiff G i (hyb' q₁.2 η') ∂μ' := fun q₁ ↦ by
      rw [integral_prod_symm _ Integrable.of_finite]
      simp_rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
        one_mul]
    simp_rw [h1]
    rw [integral_prod_symm _ Integrable.of_finite]
    simp_rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_mul]
  rw [hLHS, hRHS, hL_fub, hR_fub]
  simp_rw [integral_const_mul]

private lemma cov_ge_zero_and_le_sum_boolDiff_fin {m : ℕ} (θ : Fin m → I)
    {F G : (Fin m → Bool) → ℝ} (hF : Monotone F) (hG : Monotone G) :
    let μ : Measure (Fin m → Bool) := Measure.pi fun i ↦ bernoulliMeasure true false (θ i)
    0 ≤ cov[F, G; μ] ∧
      cov[F, G; μ] ≤ ∑ i : Fin m, (θ i : ℝ) *
        Real.sqrt ((∫ ω, (boolDiff F i ω) ^ 2 ∂μ) * (∫ ω, (boolDiff G i ω) ^ 2 ∂μ)) := by
  intro μ
  rcases m with _ | n
  · have hμ : μ = Measure.dirac isEmptyElim := by
      change (Measure.pi fun i : Fin 0 ↦ bernoulliMeasure true false (θ i)) = _
      rw [Measure.pi_of_empty]
    have hcov : cov[F, G; μ] = 0 := by
      rw [covariance_eq_sub (memLp_two_of_fintype_bool μ F) (memLp_two_of_fintype_bool μ G)]
      change (∫ ω, F ω * G ω ∂μ) - (∫ ω, F ω ∂μ) * (∫ ω, G ω ∂μ) = 0
      rw [hμ, integral_dirac, integral_dirac, integral_dirac, sub_self]
    simp [hcov]
  · have hcov_eq : cov[F, G; μ] =
        ∫ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool), F p.1 * (G p.1 - G p.2) ∂(μ.prod μ) := by
      rw [covariance_eq_sub (memLp_two_of_fintype_bool μ F) (memLp_two_of_fintype_bool μ G)]
      have h1 : ∫ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool), F p.1 * G p.1 ∂(μ.prod μ) =
          ∫ ω, F ω * G ω ∂μ := by
        have h := integral_prod_mul (μ := μ) (ν := μ) (fun ω ↦ F ω * G ω) (fun _ ↦ (1 : ℝ))
        simpa using h
      have h2 : ∫ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool), F p.1 * G p.2 ∂(μ.prod μ) =
          (∫ ω, F ω ∂μ) * (∫ η, G η ∂μ) := integral_prod_mul F G
      have hInt1 : Integrable (fun p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) ↦ F p.1 * G p.1)
          (μ.prod μ) := Integrable.of_finite
      have hInt2 : Integrable (fun p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) ↦ F p.1 * G p.2)
          (μ.prod μ) := Integrable.of_finite
      have hsub : (fun p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) ↦ F p.1 * (G p.1 - G p.2)) =
          fun p ↦ F p.1 * G p.1 - F p.1 * G p.2 := by ext p; ring
      change (∫ ω, F ω * G ω ∂μ) - (∫ ω, F ω ∂μ) * (∫ η, G η ∂μ) = _
      rw [← h1, ← h2, ← integral_sub hInt1 hInt2, hsub]
    have htele : ∀ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool),
        F p.1 * (G p.1 - G p.2) =
          ∑ i : Fin (n + 1),
            F p.1 * (G (Function.update (hybridBool i.1 p.1 p.2) i (p.1 i)) -
              G (Function.update (hybridBool i.1 p.1 p.2) i (p.2 i))) := fun ⟨ω, η⟩ ↦ by
      rw [← Finset.mul_sum]
      congr 1
      have hterm : ∀ i : Fin (n + 1),
          G (Function.update (hybridBool i.1 ω η) i (ω i)) -
            G (Function.update (hybridBool i.1 ω η) i (η i)) =
          G (hybridBool (i.1 + 1) ω η) - G (hybridBool i.1 ω η) := fun i ↦ by
        rw [← hybridBool_succ_eq_update, ← hybridBool_eq_update]
      simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun k ↦ G (hybridBool (k + 1) ω η) -
        G (hybridBool k ω η))]
      rw [Finset.sum_range_sub (fun k ↦ G (hybridBool k ω η)) (n + 1),
        hybridBool_self, hybridBool_zero]
    rw [hcov_eq]
    simp_rw [htele]
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    have hstep (i : Fin (n + 1)) :
        0 ≤ (θ i : ℝ) * (1 - (θ i : ℝ)) *
          ∫ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool),
            boolDiff F i p.1 * boolDiff G i (hybridBool i.1 p.1 p.2) ∂(μ.prod μ) ∧
        (θ i : ℝ) * (1 - (θ i : ℝ)) *
          ∫ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool),
            boolDiff F i p.1 * boolDiff G i (hybridBool i.1 p.1 p.2) ∂(μ.prod μ) ≤
          (θ i : ℝ) * Real.sqrt ((∫ ω, (boolDiff F i ω) ^ 2 ∂μ) *
            (∫ ω, (boolDiff G i ω) ^ 2 ∂μ)) := by
      have hp0 : 0 ≤ (θ i : ℝ) := (θ i).2.1
      have hp1 : 0 ≤ 1 - (θ i : ℝ) := sub_nonneg.mpr (θ i).2.2
      have hint_nn : 0 ≤ ∫ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool),
          boolDiff F i p.1 * boolDiff G i (hybridBool i.1 p.1 p.2) ∂(μ.prod μ) :=
        integral_nonneg fun p ↦ mul_nonneg (boolDiff_nonneg_of_monotone hF i p.1)
          (boolDiff_nonneg_of_monotone hG i (hybridBool i.1 p.1 p.2))
      have hcs := cauchy_schwarz_integral_mul (μ.prod μ)
        (MemLp.of_bound (Integrable.of_finite : Integrable _ (μ.prod μ)).aestronglyMeasurable
          (∑ ω : Fin (n + 1) → Bool, |boolDiff F i ω|) (ae_of_all _ fun p ↦
            Finset.single_le_sum (f := fun ω ↦ |boolDiff F i ω|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p.1)))
        (MemLp.of_bound (Integrable.of_finite : Integrable _ (μ.prod μ)).aestronglyMeasurable
          (∑ ω : Fin (n + 1) → Bool, |boolDiff G i ω|) (ae_of_all _ fun p ↦
            Finset.single_le_sum (f := fun ω ↦ |boolDiff G i ω|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (hybridBool i.1 p.1 p.2))))
      have hF_sq : ∫ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool),
          (boolDiff F i p.1) ^ 2 ∂(μ.prod μ) = ∫ ω, (boolDiff F i ω) ^ 2 ∂μ := by
        have h := integral_prod_mul (μ := μ) (ν := μ)
          (fun ω ↦ (boolDiff F i ω) ^ 2) (fun _ ↦ (1 : ℝ))
        simpa using h
      have hG_sq : ∫ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool),
          (boolDiff G i (hybridBool i.1 p.1 p.2)) ^ 2 ∂(μ.prod μ) =
          ∫ ω, (boolDiff G i ω) ^ 2 ∂μ := by
        have hmeas : Measurable (fun p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) ↦
            hybridBool i.1 p.1 p.2) := measurable_pi_iff.mpr fun j ↦ by
          by_cases hjk : j.1 < i.1
          · have h : (fun p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) ↦
                hybridBool i.1 p.1 p.2 j) = fun p ↦ p.1 j :=
              funext fun p ↦ ite_eq_left_iff.mpr fun h ↦ absurd hjk h
            rw [h]; exact (measurable_pi_apply j).comp measurable_fst
          · have h : (fun p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) ↦
                hybridBool i.1 p.1 p.2 j) = fun p ↦ p.2 j :=
              funext fun p ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hjk
            rw [h]; exact (measurable_pi_apply j).comp measurable_snd
        have heq := integral_map (μ := μ.prod μ) hmeas.aemeasurable
          (measurable_of_fintype_bool (fun ω ↦ (boolDiff G i ω) ^ 2)).aestronglyMeasurable
        rw [map_hybridBool_eq] at heq
        exact heq.symm
      rw [hF_sq, hG_sq] at hcs
      have hsqrt : ∫ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool),
          boolDiff F i p.1 * boolDiff G i (hybridBool i.1 p.1 p.2) ∂(μ.prod μ) ≤
          Real.sqrt ((∫ ω, (boolDiff F i ω) ^ 2 ∂μ) * (∫ ω, (boolDiff G i ω) ^ 2 ∂μ)) :=
        Real.le_sqrt_of_sq_le hcs
      refine ⟨mul_nonneg (mul_nonneg hp0 hp1) hint_nn, ?_⟩
      calc (θ i : ℝ) * (1 - (θ i : ℝ)) *
            ∫ p, boolDiff F i p.1 * boolDiff G i (hybridBool i.1 p.1 p.2) ∂(μ.prod μ)
          ≤ (θ i : ℝ) * 1 *
              ∫ p, boolDiff F i p.1 * boolDiff G i (hybridBool i.1 p.1 p.2) ∂(μ.prod μ) := by
            gcongr; linarith
        _ = (θ i : ℝ) *
              ∫ p, boolDiff F i p.1 * boolDiff G i (hybridBool i.1 p.1 p.2) ∂(μ.prod μ) := by ring
        _ ≤ (θ i : ℝ) * Real.sqrt ((∫ ω, (boolDiff F i ω) ^ 2 ∂μ) *
              (∫ ω, (boolDiff G i ω) ^ 2 ∂μ)) := mul_le_mul_of_nonneg_left hsqrt hp0
    have hstep_eq : ∀ i : Fin (n + 1),
        (∫ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool),
          F p.1 * (G (Function.update (hybridBool i.1 p.1 p.2) i (p.1 i)) -
            G (Function.update (hybridBool i.1 p.1 p.2) i (p.2 i))) ∂(μ.prod μ)) =
        (θ i : ℝ) * (1 - (θ i : ℝ)) *
          ∫ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool),
            boolDiff F i p.1 * boolDiff G i (hybridBool i.1 p.1 p.2) ∂(μ.prod μ) :=
      fun i ↦ integral_hybrid_step_eq_fin θ F G i
    simp_rw [hstep_eq]
    exact ⟨Finset.sum_nonneg fun i _ ↦ (hstep i).1,
      Finset.sum_le_sum fun i _ ↦ (hstep i).2⟩

/-- **Bernoulli positive association and discrete-derivative covariance bound (`eq:covbound`)**:
for any finite product of Bernoulli measures and any two coordinatewise-monotone functions
`F, G : (ι → Bool) → ℝ`, `0 ≤ cov[F, G; μ]` and
`cov[F, G; μ] ≤ ∑ i, (θ i : ℝ) * √((∫ (boolDiff F i)^2 ∂μ) * (∫ (boolDiff G i)^2 ∂μ))`. -/
theorem cov_ge_zero_and_le_sum_boolDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (θ : ι → unitInterval) {F G : (ι → Bool) → ℝ} (hF : Monotone F) (hG : Monotone G) :
    let μ : Measure (ι → Bool) := Measure.pi fun i ↦ bernoulliMeasure true false (θ i)
    0 ≤ cov[F, G; μ] ∧
      cov[F, G; μ] ≤ ∑ i : ι, (θ i : ℝ) *
        Real.sqrt ((∫ ω, (boolDiff F i ω) ^ 2 ∂μ) * (∫ ω, (boolDiff G i ω) ^ 2 ∂μ)) := by
  intro μ
  let m := Fintype.card ι
  let e : ι ≃ Fin m := Fintype.equivFin ι
  let θ' : Fin m → I := fun k ↦ θ (e.symm k)
  let μ' : Measure (Fin m → Bool) := Measure.pi fun k ↦ bernoulliMeasure true false (θ' k)
  let ePi : (Fin m → Bool) ≃ᵐ (ι → Bool) := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ Bool) e.symm
  have hmp : MeasurePreserving ePi μ' μ :=
    measurePreserving_piCongrLeft (fun i ↦ bernoulliMeasure true false (θ i)) e.symm
  let F' : (Fin m → Bool) → ℝ := F ∘ ePi
  let G' : (Fin m → Bool) → ℝ := G ∘ ePi
  have hF' : Monotone F' := fun ω₁ ω₂ h ↦ hF fun i ↦ by
    change Equiv.piCongrLeft (fun _ ↦ Bool) e.symm ω₁ i ≤
      Equiv.piCongrLeft (fun _ ↦ Bool) e.symm ω₂ i
    rw [← e.symm_apply_apply i, Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
    exact h (e i)
  have hG' : Monotone G' := fun ω₁ ω₂ h ↦ hG fun i ↦ by
    change Equiv.piCongrLeft (fun _ ↦ Bool) e.symm ω₁ i ≤
      Equiv.piCongrLeft (fun _ ↦ Bool) e.symm ω₂ i
    rw [← e.symm_apply_apply i, Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
    exact h (e i)
  have hcov_eq : cov[F', G'; μ'] = cov[F, G; μ] := by
    rw [covariance_eq_sub (memLp_two_of_fintype_bool μ' F') (memLp_two_of_fintype_bool μ' G'),
      covariance_eq_sub (memLp_two_of_fintype_bool μ F) (memLp_two_of_fintype_bool μ G)]
    change (∫ ω, F (ePi ω) * G (ePi ω) ∂μ') - (∫ ω, F (ePi ω) ∂μ') * (∫ ω, G (ePi ω) ∂μ') =
      (∫ ω, F ω * G ω ∂μ) - (∫ ω, F ω ∂μ) * (∫ ω, G ω ∂μ)
    rw [← hmp.integral_comp' (g := fun ω ↦ F ω * G ω),
      ← hmp.integral_comp' (g := F), ← hmp.integral_comp' (g := G)]
  have hePi_apply : ∀ (f : Fin m → Bool) (j : Fin m), ePi f (e.symm j) = f j := fun f j ↦
    Equiv.piCongrLeft_apply_apply (fun _ ↦ Bool) e.symm f j
  have hePi_upd : ∀ (ω : Fin m → Bool) (k : Fin m) (b : Bool),
      ePi (Function.update ω k b) = Function.update (ePi ω) (e.symm k) b := fun ω k b ↦ by
    ext i
    by_cases hi : i = e.symm k
    · subst hi; rw [Function.update_self, hePi_apply, Function.update_self]
    · have hne : e i ≠ k := fun h ↦ hi (by simpa using congrArg e.symm h)
      rw [Function.update_of_ne hi, ← e.symm_apply_apply i, hePi_apply, hePi_apply,
        Function.update_of_ne hne]
  have hdiff_eq : ∀ (H : (ι → Bool) → ℝ) (k : Fin m),
      ∫ ω, (boolDiff (H ∘ ePi) k ω) ^ 2 ∂μ' =
        ∫ ω, (boolDiff H (e.symm k) ω) ^ 2 ∂μ := fun H k ↦ by
    have hfun : (fun ω : Fin m → Bool ↦ (boolDiff (H ∘ ePi) k ω) ^ 2) =
        fun ω ↦ (boolDiff H (e.symm k) (ePi ω)) ^ 2 := by
      ext ω; simp [boolDiff_apply, hePi_upd]
    rw [hfun]
    exact hmp.integral_comp' (g := fun y ↦ (boolDiff H (e.symm k) y) ^ 2)
  have hfin := cov_ge_zero_and_le_sum_boolDiff_fin θ' hF' hG'
  change 0 ≤ cov[F', G'; μ'] ∧ cov[F', G'; μ'] ≤ ∑ k : Fin m, (θ' k : ℝ) *
    Real.sqrt ((∫ ω, (boolDiff F' k ω) ^ 2 ∂μ') * (∫ ω, (boolDiff G' k ω) ^ 2 ∂μ')) at hfin
  rw [hcov_eq] at hfin
  refine ⟨hfin.1, hfin.2.trans_eq ?_⟩
  have hcongr : (∑ k : Fin m, (θ' k : ℝ) *
      Real.sqrt ((∫ ω, (boolDiff F' k ω) ^ 2 ∂μ') * (∫ ω, (boolDiff G' k ω) ^ 2 ∂μ'))) =
      ∑ k : Fin m, (θ (e.symm k) : ℝ) *
        Real.sqrt ((∫ ω, (boolDiff F (e.symm k) ω) ^ 2 ∂μ) *
          (∫ ω, (boolDiff G (e.symm k) ω) ^ 2 ∂μ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hdiff_eq F k, hdiff_eq G k]
  rw [hcongr]
  exact Equiv.sum_comp e.symm (fun i : ι ↦ (θ i : ℝ) *
    Real.sqrt ((∫ ω, (boolDiff F i ω) ^ 2 ∂μ) * (∫ ω, (boolDiff G i ω) ^ 2 ∂μ)))

private lemma cov_eq_sum_hybrid_boolDiff_fin {n : ℕ} (θ : Fin (n + 1) → I)
    (F G : (Fin (n + 1) → Bool) → ℝ) :
    let μ : Measure (Fin (n + 1) → Bool) := Measure.pi fun i ↦ bernoulliMeasure true false (θ i)
    cov[F, G; μ] = ∑ i : Fin (n + 1), (θ i : ℝ) * (1 - (θ i : ℝ)) *
      ∫ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool),
        boolDiff F i p.1 * boolDiff G i (hybridBool i.1 p.1 p.2) ∂(μ.prod μ) := by
  intro μ
  have hcov_eq : cov[F, G; μ] =
      ∫ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool), F p.1 * (G p.1 - G p.2) ∂(μ.prod μ) := by
    rw [covariance_eq_sub (memLp_two_of_fintype_bool μ F) (memLp_two_of_fintype_bool μ G)]
    have h1 : ∫ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool), F p.1 * G p.1 ∂(μ.prod μ) =
        ∫ ω, F ω * G ω ∂μ := by
      simpa using integral_prod_mul (μ := μ) (ν := μ) (fun ω ↦ F ω * G ω) (fun _ ↦ (1 : ℝ))
    have h2 : ∫ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool), F p.1 * G p.2 ∂(μ.prod μ) =
        (∫ ω, F ω ∂μ) * (∫ η, G η ∂μ) := integral_prod_mul F G
    have hsub : (fun p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) ↦ F p.1 * (G p.1 - G p.2)) =
        fun p ↦ F p.1 * G p.1 - F p.1 * G p.2 := by ext p; ring
    change (∫ ω, F ω * G ω ∂μ) - (∫ ω, F ω ∂μ) * (∫ η, G η ∂μ) = _
    rw [← h1, ← h2, ← integral_sub Integrable.of_finite Integrable.of_finite, hsub]
  have htele : ∀ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool),
      F p.1 * (G p.1 - G p.2) =
        ∑ i : Fin (n + 1),
          F p.1 * (G (Function.update (hybridBool i.1 p.1 p.2) i (p.1 i)) -
            G (Function.update (hybridBool i.1 p.1 p.2) i (p.2 i))) := fun ⟨ω, η⟩ ↦ by
    rw [← Finset.mul_sum]; congr 1
    have hterm : ∀ i : Fin (n + 1),
        G (Function.update (hybridBool i.1 ω η) i (ω i)) -
          G (Function.update (hybridBool i.1 ω η) i (η i)) =
        G (hybridBool (i.1 + 1) ω η) - G (hybridBool i.1 ω η) := fun i ↦ by
      rw [← hybridBool_succ_eq_update, ← hybridBool_eq_update]
    simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun k ↦ G (hybridBool (k + 1) ω η) -
      G (hybridBool k ω η))]
    rw [Finset.sum_range_sub (fun k ↦ G (hybridBool k ω η)) (n + 1),
      hybridBool_self, hybridBool_zero]
  rw [hcov_eq]
  simp_rw [htele]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_congr rfl fun i _ ↦ integral_hybrid_step_eq_fin θ F G i

/-- **Coordinatewise-Lipschitz covariance inequality for monotone functions of Bernoulli inputs**:
if `U : ι₁ → (κ → Bool) → ℝ` and `V : ι₂ → (κ → Bool) → ℝ` are coordinatewise monotone and
`F : (ι₁ → ℝ) → ℝ`, `G : (ι₂ → ℝ) → ℝ` are coordinatewise Lipschitz with nonnegative constants
`a` and `d`, then `|cov[F ∘ U, G ∘ V; μ]| ≤ ∑ i, ∑ j, a i * d j * cov[U i, V j; μ]`. -/
theorem abs_cov_comp_le_sum_cov {κ ι₁ ι₂ : Type*} [Fintype κ] [Fintype ι₁] [Fintype ι₂]
    (θ : κ → I) (U : ι₁ → (κ → Bool) → ℝ) (V : ι₂ → (κ → Bool) → ℝ)
    (hU : ∀ i, Monotone (U i)) (hV : ∀ j, Monotone (V j))
    (a : ι₁ → ℝ) (d : ι₂ → ℝ) (ha : ∀ i, 0 ≤ a i) (_hd : ∀ j, 0 ≤ d j)
    (F : (ι₁ → ℝ) → ℝ) (G : (ι₂ → ℝ) → ℝ)
    (hF : ∀ u u', |F u - F u'| ≤ ∑ i, a i * |u i - u' i|)
    (hG : ∀ v v', |G v - G v'| ≤ ∑ j, d j * |v j - v' j|) :
    let μ : Measure (κ → Bool) := Measure.pi fun k ↦ bernoulliMeasure true false (θ k)
    |cov[fun ω ↦ F (fun i ↦ U i ω), fun ω ↦ G (fun j ↦ V j ω); μ]| ≤
      ∑ i, ∑ j, a i * d j * cov[U i, V j; μ] := by
  classical
  intro μ
  let m := Fintype.card κ
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have : IsEmpty κ := Fintype.card_eq_zero_iff.mp hm0
    have hμ : μ = Measure.dirac isEmptyElim := by
      change (Measure.pi fun k : κ ↦ bernoulliMeasure true false (θ k)) = _
      rw [Measure.pi_of_empty]
    have hcov0 : ∀ (A B : (κ → Bool) → ℝ), cov[A, B; μ] = 0 := fun A B ↦ by
      rw [covariance_eq_sub (memLp_two_of_fintype_bool μ A) (memLp_two_of_fintype_bool μ B)]
      change (∫ ω, A ω * B ω ∂μ) - (∫ ω, A ω ∂μ) * (∫ ω, B ω ∂μ) = 0
      rw [hμ, integral_dirac, integral_dirac, integral_dirac, sub_self]
    simp [hcov0]
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    let e : κ ≃ Fin (n + 1) := (Fintype.equivFin κ).trans (finCongr hn)
    let θ' : Fin (n + 1) → I := fun k ↦ θ (e.symm k)
    let μ' : Measure (Fin (n + 1) → Bool) :=
      Measure.pi fun k ↦ bernoulliMeasure true false (θ' k)
    let ePi : (Fin (n + 1) → Bool) ≃ᵐ (κ → Bool) :=
      MeasurableEquiv.piCongrLeft (fun _ : κ ↦ Bool) e.symm
    have hmp : MeasurePreserving ePi μ' μ :=
      measurePreserving_piCongrLeft (fun k ↦ bernoulliMeasure true false (θ k)) e.symm
    have hcov_pull : ∀ (A B : (κ → Bool) → ℝ),
        cov[A ∘ ePi, B ∘ ePi; μ'] = cov[A, B; μ] := fun A B ↦ by
      rw [covariance_eq_sub (memLp_two_of_fintype_bool μ' (A ∘ ePi))
          (memLp_two_of_fintype_bool μ' (B ∘ ePi)),
        covariance_eq_sub (memLp_two_of_fintype_bool μ A) (memLp_two_of_fintype_bool μ B)]
      change (∫ ω, A (ePi ω) * B (ePi ω) ∂μ') -
          (∫ ω, A (ePi ω) ∂μ') * (∫ ω, B (ePi ω) ∂μ') =
        (∫ ω, A ω * B ω ∂μ) - (∫ ω, A ω ∂μ) * (∫ ω, B ω ∂μ)
      rw [← hmp.integral_comp' (g := fun ω ↦ A ω * B ω),
        ← hmp.integral_comp' (g := A), ← hmp.integral_comp' (g := B)]
    let U' : ι₁ → (Fin (n + 1) → Bool) → ℝ := fun i ↦ (U i) ∘ ePi
    let V' : ι₂ → (Fin (n + 1) → Bool) → ℝ := fun j ↦ (V j) ∘ ePi
    have hU' : ∀ i, Monotone (U' i) := fun i ω₁ ω₂ h ↦ hU i fun k ↦ by
      change Equiv.piCongrLeft (fun _ ↦ Bool) e.symm ω₁ k ≤
        Equiv.piCongrLeft (fun _ ↦ Bool) e.symm ω₂ k
      rw [← e.symm_apply_apply k, Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
      exact h (e k)
    have hV' : ∀ j, Monotone (V' j) := fun j ω₁ ω₂ h ↦ hV j fun k ↦ by
      change Equiv.piCongrLeft (fun _ ↦ Bool) e.symm ω₁ k ≤
        Equiv.piCongrLeft (fun _ ↦ Bool) e.symm ω₂ k
      rw [← e.symm_apply_apply k, Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
      exact h (e k)
    let FU' : (Fin (n + 1) → Bool) → ℝ := (fun ω ↦ F (fun i ↦ U i ω)) ∘ ePi
    let GV' : (Fin (n + 1) → Bool) → ℝ := (fun ω ↦ G (fun j ↦ V j ω)) ∘ ePi
    rw [← hcov_pull (fun ω ↦ F (fun i ↦ U i ω)) (fun ω ↦ G (fun j ↦ V j ω))]
    simp_rw [← hcov_pull]
    change |cov[FU', GV'; μ']| ≤ ∑ i, ∑ j, a i * d j * cov[U' i, V' j; μ']
    rw [cov_eq_sum_hybrid_boolDiff_fin θ' FU' GV']
    have hFU'_bd : ∀ (k : Fin (n + 1)) (ω : Fin (n + 1) → Bool),
        |boolDiff FU' k ω| ≤ ∑ i, a i * boolDiff (U' i) k ω := fun k ω ↦ by
      rw [boolDiff_apply]
      refine (hF _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hnn : 0 ≤ boolDiff (U' i) k ω := boolDiff_nonneg_of_monotone (hU' i) k ω
      have hnn' : 0 ≤ U i (ePi (Function.update ω k true)) -
          U i (ePi (Function.update ω k false)) := hnn
      rw [abs_of_nonneg hnn']; rfl
    have hGV'_bd : ∀ (k : Fin (n + 1)) (ω : Fin (n + 1) → Bool),
        |boolDiff GV' k ω| ≤ ∑ j, d j * boolDiff (V' j) k ω := fun k ω ↦ by
      rw [boolDiff_apply]
      refine (hG _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      have hnn : 0 ≤ boolDiff (V' j) k ω := boolDiff_nonneg_of_monotone (hV' j) k ω
      have hnn' : 0 ≤ V j (ePi (Function.update ω k true)) -
          V j (ePi (Function.update ω k false)) := hnn
      rw [abs_of_nonneg hnn']; rfl
    calc |∑ k : Fin (n + 1), (θ' k : ℝ) * (1 - (θ' k : ℝ)) *
            ∫ p, boolDiff FU' k p.1 * boolDiff GV' k (hybridBool k.1 p.1 p.2) ∂(μ'.prod μ')|
        ≤ ∑ k : Fin (n + 1), |(θ' k : ℝ) * (1 - (θ' k : ℝ)) *
            ∫ p, boolDiff FU' k p.1 *
              boolDiff GV' k (hybridBool k.1 p.1 p.2) ∂(μ'.prod μ')| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (n + 1), (θ' k : ℝ) * (1 - (θ' k : ℝ)) *
            ∫ p, |boolDiff FU' k p.1| *
              |boolDiff GV' k (hybridBool k.1 p.1 p.2)| ∂(μ'.prod μ') := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have h01 : 0 ≤ (θ' k : ℝ) * (1 - (θ' k : ℝ)) :=
            mul_nonneg (θ' k).2.1 (sub_nonneg.mpr (θ' k).2.2)
          rw [abs_mul, abs_of_nonneg h01]
          refine mul_le_mul_of_nonneg_left ?_ h01
          simpa only [abs_mul] using
            abs_integral_le_integral_abs (f := fun p : (Fin (n + 1) → Bool) × _ ↦
              boolDiff FU' k p.1 * boolDiff GV' k (hybridBool k.1 p.1 p.2)) (μ := μ'.prod μ')
      _ ≤ ∑ k : Fin (n + 1), (θ' k : ℝ) * (1 - (θ' k : ℝ)) *
            ∫ p, (∑ i, a i * boolDiff (U' i) k p.1) *
              (∑ j, d j * boolDiff (V' j) k (hybridBool k.1 p.1 p.2)) ∂(μ'.prod μ') := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (θ' k).2.1 (sub_nonneg.mpr (θ' k).2.2))
          refine integral_mono Integrable.of_finite Integrable.of_finite fun p ↦ ?_
          exact mul_le_mul (hFU'_bd k p.1) (hGV'_bd k (hybridBool k.1 p.1 p.2))
            (abs_nonneg _) (Finset.sum_nonneg fun i _ ↦
              mul_nonneg (ha i) (boolDiff_nonneg_of_monotone (hU' i) k p.1))
      _ = ∑ i, ∑ j, a i * d j * cov[U' i, V' j; μ'] := by
          have hexp : ∀ k : Fin (n + 1),
              (θ' k : ℝ) * (1 - (θ' k : ℝ)) *
                ∫ p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool),
                  (∑ i, a i * boolDiff (U' i) k p.1) *
                    (∑ j, d j * boolDiff (V' j) k (hybridBool k.1 p.1 p.2)) ∂(μ'.prod μ') =
                ∑ i, ∑ j, a i * d j * ((θ' k : ℝ) * (1 - (θ' k : ℝ)) *
                  ∫ p, boolDiff (U' i) k p.1 *
                    boolDiff (V' j) k (hybridBool k.1 p.1 p.2) ∂(μ'.prod μ')) := fun k ↦ by
            have hsum_prod : (fun p : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) ↦
                  (∑ i, a i * boolDiff (U' i) k p.1) *
                    (∑ j, d j * boolDiff (V' j) k (hybridBool k.1 p.1 p.2))) =
                fun p ↦ ∑ i, ∑ j, (a i * d j) *
                  (boolDiff (U' i) k p.1 * boolDiff (V' j) k (hybridBool k.1 p.1 p.2)) := by
              ext p
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hsum_prod, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [integral_const_mul]; ring
          simp_rw [hexp]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum, cov_eq_sum_hybrid_boolDiff_fin θ' (U' i) (V' j)]

/-- Complex-valued coordinatewise-Lipschitz covariance inequality with factor `4` (from splitting
into real and imaginary parts). -/
theorem norm_cov_complex_comp_le_four_mul_sum_cov {κ ι₁ ι₂ : Type*}
    [Fintype κ] [Fintype ι₁] [Fintype ι₂]
    (θ : κ → I) (U : ι₁ → (κ → Bool) → ℝ) (V : ι₂ → (κ → Bool) → ℝ)
    (hU : ∀ i, Monotone (U i)) (hV : ∀ j, Monotone (V j))
    (a : ι₁ → ℝ) (d : ι₂ → ℝ) (ha : ∀ i, 0 ≤ a i) (hd : ∀ j, 0 ≤ d j)
    (F : (ι₁ → ℝ) → ℂ) (G : (ι₂ → ℝ) → ℂ)
    (hF : ∀ u u', ‖F u - F u'‖ ≤ ∑ i, a i * |u i - u' i|)
    (hG : ∀ v v', ‖G v - G v'‖ ≤ ∑ j, d j * |v j - v' j|) :
    let μ : Measure (κ → Bool) := Measure.pi fun k ↦ bernoulliMeasure true false (θ k)
    ‖(∫ ω, F (fun i ↦ U i ω) * G (fun j ↦ V j ω) ∂μ) -
        (∫ ω, F (fun i ↦ U i ω) ∂μ) * (∫ ω, G (fun j ↦ V j ω) ∂μ)‖ ≤
      4 * ∑ i, ∑ j, a i * d j * cov[U i, V j; μ] := by
  intro μ
  let F1 : (ι₁ → ℝ) → ℝ := fun u ↦ (F u).re
  let F2 : (ι₁ → ℝ) → ℝ := fun u ↦ (F u).im
  let G1 : (ι₂ → ℝ) → ℝ := fun v ↦ (G v).re
  let G2 : (ι₂ → ℝ) → ℝ := fun v ↦ (G v).im
  have hF1 : ∀ u u', |F1 u - F1 u'| ≤ ∑ i, a i * |u i - u' i| := fun u u' ↦
    (Complex.abs_re_le_norm (F u - F u')).trans (hF u u')
  have hF2 : ∀ u u', |F2 u - F2 u'| ≤ ∑ i, a i * |u i - u' i| := fun u u' ↦
    (Complex.abs_im_le_norm (F u - F u')).trans (hF u u')
  have hG1 : ∀ v v', |G1 v - G1 v'| ≤ ∑ j, d j * |v j - v' j| := fun v v' ↦
    (Complex.abs_re_le_norm (G v - G v')).trans (hG v v')
  have hG2 : ∀ v v', |G2 v - G2 v'| ≤ ∑ j, d j * |v j - v' j| := fun v v' ↦
    (Complex.abs_im_le_norm (G v - G v')).trans (hG v v')
  have h11 := abs_cov_comp_le_sum_cov θ U V hU hV a d ha hd F1 G1 hF1 hG1
  have h12 := abs_cov_comp_le_sum_cov θ U V hU hV a d ha hd F1 G2 hF1 hG2
  have h21 := abs_cov_comp_le_sum_cov θ U V hU hV a d ha hd F2 G1 hF2 hG1
  have h22 := abs_cov_comp_le_sum_cov θ U V hU hV a d ha hd F2 G2 hF2 hG2
  let f1 : (κ → Bool) → ℝ := fun ω ↦ F1 (fun i ↦ U i ω)
  let f2 : (κ → Bool) → ℝ := fun ω ↦ F2 (fun i ↦ U i ω)
  let g1 : (κ → Bool) → ℝ := fun ω ↦ G1 (fun j ↦ V j ω)
  let g2 : (κ → Bool) → ℝ := fun ω ↦ G2 (fun j ↦ V j ω)
  have hF_eq : (fun ω ↦ F (fun i ↦ U i ω)) = fun ω ↦ (f1 ω : ℂ) + (f2 ω : ℂ) * Complex.I := by
    ext ω; exact (Complex.re_add_im (F (fun i ↦ U i ω))).symm
  have hG_eq : (fun ω ↦ G (fun j ↦ V j ω)) = fun ω ↦ (g1 ω : ℂ) + (g2 ω : ℂ) * Complex.I := by
    ext ω; exact (Complex.re_add_im (G (fun j ↦ V j ω))).symm
  have hFG_eq : (fun ω ↦ F (fun i ↦ U i ω) * G (fun j ↦ V j ω)) =
      fun ω ↦ (((f1 ω * g1 ω - f2 ω * g2 ω : ℝ) : ℂ)) +
        (((f1 ω * g2 ω + f2 ω * g1 ω : ℝ) : ℂ)) * Complex.I := by
    ext ω
    have h1 := congr_fun hF_eq ω
    have h2 := congr_fun hG_eq ω
    rw [h1, h2]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  have hint_F : ∫ ω, F (fun i ↦ U i ω) ∂μ =
      ((∫ ω, f1 ω ∂μ : ℝ) : ℂ) + ((∫ ω, f2 ω ∂μ : ℝ) : ℂ) * Complex.I := by
    rw [hF_eq, integral_add Integrable.of_finite Integrable.of_finite, integral_complex_ofReal,
      integral_mul_const, integral_complex_ofReal]
  have hint_G : ∫ ω, G (fun j ↦ V j ω) ∂μ =
      ((∫ ω, g1 ω ∂μ : ℝ) : ℂ) + ((∫ ω, g2 ω ∂μ : ℝ) : ℂ) * Complex.I := by
    rw [hG_eq, integral_add Integrable.of_finite Integrable.of_finite, integral_complex_ofReal,
      integral_mul_const, integral_complex_ofReal]
  have hint_FG : ∫ ω, F (fun i ↦ U i ω) * G (fun j ↦ V j ω) ∂μ =
      (((∫ ω, f1 ω * g1 ω - f2 ω * g2 ω ∂μ : ℝ) : ℂ)) +
        (((∫ ω, f1 ω * g2 ω + f2 ω * g1 ω ∂μ : ℝ) : ℂ)) * Complex.I := by
    rw [hFG_eq, integral_add Integrable.of_finite Integrable.of_finite, integral_complex_ofReal,
      integral_mul_const, integral_complex_ofReal]
  have hdiff : (∫ ω, F (fun i ↦ U i ω) * G (fun j ↦ V j ω) ∂μ) -
        (∫ ω, F (fun i ↦ U i ω) ∂μ) * (∫ ω, G (fun j ↦ V j ω) ∂μ) =
      ((cov[f1, g1; μ] - cov[f2, g2; μ] : ℝ) : ℂ) +
        ((cov[f1, g2; μ] + cov[f2, g1; μ] : ℝ) : ℂ) * Complex.I := by
    rw [hint_FG, hint_F, hint_G,
      covariance_eq_sub (memLp_two_of_fintype_bool μ f1) (memLp_two_of_fintype_bool μ g1),
      covariance_eq_sub (memLp_two_of_fintype_bool μ f2) (memLp_two_of_fintype_bool μ g2),
      covariance_eq_sub (memLp_two_of_fintype_bool μ f1) (memLp_two_of_fintype_bool μ g2),
      covariance_eq_sub (memLp_two_of_fintype_bool μ f2) (memLp_two_of_fintype_bool μ g1),
      integral_sub Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite]
    push_cast; ring_nf; simp [Complex.I_sq]; ring
  rw [hdiff]
  calc ‖((cov[f1, g1; μ] - cov[f2, g2; μ] : ℝ) : ℂ) +
          ((cov[f1, g2; μ] + cov[f2, g1; μ] : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((cov[f1, g1; μ] - cov[f2, g2; μ] : ℝ) : ℂ)‖ +
          ‖((cov[f1, g2; μ] + cov[f2, g1; μ] : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |cov[f1, g1; μ] - cov[f2, g2; μ]| + |cov[f1, g2; μ] + cov[f2, g1; μ]| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (|cov[f1, g1; μ]| + |cov[f2, g2; μ]|) + (|cov[f1, g2; μ]| + |cov[f2, g1; μ]|) :=
        add_le_add (abs_sub _ _) (abs_add_le _ _)
    _ ≤ 4 * ∑ i, ∑ j, a i * d j * cov[U i, V j; μ] := by linarith

end DiscreteDerivativeAndCovBound

section BernoulliSymmetricSumTail

private lemma factorial_mul_sum_powersetCard_prod_le {ι : Type*}
    (S : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) :
    ∀ j : ℕ, (j.factorial : ℝ) * (∑ A ∈ S.powersetCard j, ∏ i ∈ A, f i) ≤
      (∑ i ∈ S, f i) ^ j
  | 0 => by simp
  | j + 1 => by
      classical
      have ih := factorial_mul_sum_powersetCard_prod_le S f hf j
      have hsum_nn : 0 ≤ ∑ i ∈ S, f i := Finset.sum_nonneg hf
      let P : Finset (Finset ι × ι) := (S.powersetCard j) ×ˢ S
      let Φ : Finset ι → ι → (Finset ι × ι) := fun A x ↦ (A.erase x, x)
      have hstep : ((j + 1 : ℕ) : ℝ) * (∑ A ∈ S.powersetCard (j + 1), ∏ i ∈ A, f i) ≤
          (∑ i ∈ S, f i) * (∑ B ∈ S.powersetCard j, ∏ i ∈ B, f i) := by
        have hLHS : ((j + 1 : ℕ) : ℝ) * (∑ A ∈ S.powersetCard (j + 1), ∏ i ∈ A, f i) =
            ∑ A ∈ S.powersetCard (j + 1), ∑ x ∈ A, f x * ∏ i ∈ A.erase x, f i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A hA ↦ ?_
          have hcard : A.card = j + 1 := (Finset.mem_powersetCard.mp hA).2
          have hprod : ∀ x ∈ A, f x * ∏ i ∈ A.erase x, f i = ∏ i ∈ A, f i := fun x hx ↦
            Finset.mul_prod_erase A f hx
          rw [Finset.sum_congr rfl hprod, Finset.sum_const, hcard, nsmul_eq_mul]
        let T : Finset (Σ _ : Finset ι, ι) := (S.powersetCard (j + 1)).sigma fun A ↦ A
        have hT_eq : (∑ A ∈ S.powersetCard (j + 1), ∑ x ∈ A, f x * ∏ i ∈ A.erase x, f i) =
            ∑ p ∈ T, f p.2 * ∏ i ∈ p.1.erase p.2, f i := by
          dsimp [T]; rw [Finset.sum_sigma']
        have hinj : ∀ p₁ ∈ T, ∀ p₂ ∈ T, Φ p₁.1 p₁.2 = Φ p₂.1 p₂.2 → p₁ = p₂ := by
          rintro ⟨A₁, x₁⟩ hp₁ ⟨A₂, x₂⟩ hp₂ heq
          rcases Finset.mem_sigma.mp hp₁ with ⟨_, hx₁⟩
          rcases Finset.mem_sigma.mp hp₂ with ⟨_, hx₂⟩
          dsimp at hx₁ hx₂ heq
          have hx : x₁ = x₂ := congrArg Prod.snd heq
          subst hx
          have her : A₁.erase x₁ = A₂.erase x₁ := congrArg Prod.fst heq
          have hA : A₁ = A₂ := by
            rw [← Finset.insert_erase hx₁, ← Finset.insert_erase hx₂, her]
          subst hA; rfl
        have hmem : ∀ p ∈ T, Φ p.1 p.2 ∈ P := by
          intro ⟨A, x⟩ hp
          rcases Finset.mem_sigma.mp hp with ⟨hA, hx⟩
          rcases Finset.mem_powersetCard.mp hA with ⟨hAS, hcard⟩
          refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, hAS hx⟩
          · exact (Finset.erase_subset x A).trans hAS
          · rw [Finset.card_erase_of_mem hx, hcard]; simp
        have hle_P : (∑ p ∈ T, f p.2 * ∏ i ∈ p.1.erase p.2, f i) ≤
            ∑ q ∈ P, f q.2 * ∏ i ∈ q.1, f i := by
          rw [show (∑ p ∈ T, f p.2 * ∏ i ∈ p.1.erase p.2, f i) =
              ∑ p ∈ T, (fun q : Finset ι × ι ↦ f q.2 * ∏ i ∈ q.1, f i) (Φ p.1 p.2) from rfl,
            ← Finset.sum_image (f := fun q : Finset ι × ι ↦ f q.2 * ∏ i ∈ q.1, f i)
              (g := fun p : Σ _ : Finset ι, ι ↦ Φ p.1 p.2)
              (fun p₁ hp₁ p₂ hp₂ h ↦ hinj p₁ hp₁ p₂ hp₂ h)]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ ?_) (fun q hq _ ↦ ?_)
          · rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact hmem p hp
          · rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
            have hq1S : q.1 ⊆ S := (Finset.mem_powersetCard.mp hq1).1
            exact mul_nonneg (hf q.2 hq2) (Finset.prod_nonneg fun i hi ↦ hf i (hq1S hi))
        have hP_eq : (∑ q ∈ P, f q.2 * ∏ i ∈ q.1, f i) =
            (∑ i ∈ S, f i) * (∑ B ∈ S.powersetCard j, ∏ i ∈ B, f i) := by
          dsimp [P]
          rw [Finset.sum_product]
          simp only
          have hinner : ∀ B ∈ S.powersetCard j,
              (∑ x ∈ S, f x * ∏ i ∈ B, f i) = (∑ x ∈ S, f x) * ∏ i ∈ B, f i := fun B _ ↦
            (Finset.sum_mul S f (∏ i ∈ B, f i)).symm
          rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
        rw [hLHS, hT_eq]
        exact hle_P.trans_eq hP_eq
      calc (((j + 1).factorial : ℕ) : ℝ) * (∑ A ∈ S.powersetCard (j + 1), ∏ i ∈ A, f i)
          = (j.factorial : ℝ) * (((j + 1 : ℕ) : ℝ) *
              (∑ A ∈ S.powersetCard (j + 1), ∏ i ∈ A, f i)) := by
            rw [Nat.factorial_succ]; push_cast; ring
        _ ≤ (j.factorial : ℝ) * ((∑ i ∈ S, f i) * (∑ B ∈ S.powersetCard j, ∏ i ∈ B, f i)) :=
            mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
        _ = (∑ i ∈ S, f i) * ((j.factorial : ℝ) * (∑ B ∈ S.powersetCard j, ∏ i ∈ B, f i)) := by
            ring
        _ ≤ (∑ i ∈ S, f i) * (∑ i ∈ S, f i) ^ j := mul_le_mul_of_nonneg_left ih hsum_nn
        _ = (∑ i ∈ S, f i) ^ (j + 1) := (pow_succ' _ j).symm

/-- Elementary symmetric-sum lower-tail bound for independent Bernoulli sums: if `S` has success
probabilities `θ i ≤ 1 / 2` and total mean `Λ = ∑ i ∈ S, θ i ≥ 1`, then
`P({ω | #{i ∈ S | ω i = true} ≤ K}) ≤ (K + 1) * 4^K * K! * exp(-Λ / 2)`. -/
theorem bernoulliFinsetSum_le_tail {ι : Type*} [Fintype ι]
    (θ : ι → I) (S : Finset ι) (hθ : ∀ i ∈ S, (θ i : ℝ) ≤ 1 / 2) (K : ℕ)
    (hΛ : 1 ≤ ∑ i ∈ S, (θ i : ℝ)) :
    let μ : Measure (ι → Bool) := Measure.pi fun i ↦ bernoulliMeasure true false (θ i)
    μ.real {ω | (S.filter fun i ↦ ω i = true).card ≤ K} ≤
      ((K + 1 : ℝ) * (4 : ℝ) ^ K * (K.factorial : ℝ)) *
        Real.exp (-(∑ i ∈ S, (θ i : ℝ)) / 2) := by
  intro μ
  classical
  let Λ : ℝ := ∑ i ∈ S, (θ i : ℝ)
  let count : (ι → Bool) → ℕ := fun ω ↦ (S.filter fun i ↦ ω i = true).card
  have hcount_set : {ω : ι → Bool | count ω ≤ K} =
      ⋃ j ∈ Finset.range (K + 1), {ω : ι → Bool | count ω = j} := by
    ext ω; simp
  have hdisj_j : Pairwise (Function.onFun Disjoint fun j : ℕ ↦ {ω : ι → Bool | count ω = j}) :=
    fun j₁ j₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
  have hmeas_j : ∀ j : ℕ, MeasurableSet {ω : ι → Bool | count ω = j} := fun j ↦
    (measurable_of_fintype_bool (fun ω ↦ (count ω : ℝ))) (measurableSet_singleton (j : ℝ)) |>.congr
      (by ext ω; simp)
  have hsplit_j : μ.real {ω | count ω ≤ K} =
      ∑ j ∈ Finset.range (K + 1), μ.real {ω | count ω = j} := by
    rw [hcount_set, measureReal_def,
      measure_biUnion_finset (fun i _ j _ hij ↦ hdisj_j hij) (fun j _ ↦ hmeas_j j),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    rfl
  have hcard_eq : ∀ j : ℕ, {ω : ι → Bool | count ω = j} =
      ⋃ A ∈ S.powersetCard j, {ω : ι → Bool | S.filter (fun i ↦ ω i = true) = A} := fun j ↦ by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard, count]
    exact ⟨fun h ↦ ⟨S.filter (fun i ↦ ω i = true), ⟨Finset.filter_subset _ _, h⟩, rfl⟩,
      fun ⟨A, ⟨_, hcard⟩, hA⟩ ↦ hA ▸ hcard⟩
  have hset_pi : ∀ A ⊆ S, {ω : ι → Bool | S.filter (fun i ↦ ω i = true) = A} =
      Set.univ.pi (fun i ↦ if i ∈ S then {decide (i ∈ A)} else Set.univ) := fun A hAS ↦ by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hiS : i ∈ S
      · simp only [hiS, ↓reduceIte, Set.mem_singleton_iff]
        by_cases hiA : i ∈ A
        · simp only [hiA, decide_true]
          rw [← h] at hiA
          exact (Finset.mem_filter.mp hiA).2
        · simp only [hiA, decide_false]
          cases hω : ω i with
          | false => rfl
          | true =>
              have him : i ∈ S.filter (fun i ↦ ω i = true) := Finset.mem_filter.mpr ⟨hiS, hω⟩
              rw [h] at him; exact absurd him hiA
      · simp [hiS]
    · intro h
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hiS, hω⟩
        have hi := h i
        simp only [hiS, ↓reduceIte, Set.mem_singleton_iff] at hi
        by_contra hiA
        simp [hiA, hω] at hi
      · intro hiA
        have hiS : i ∈ S := hAS hiA
        refine ⟨hiS, ?_⟩
        simpa [hiS, hiA] using h i
  have hatom_prob : ∀ A ∈ S.powerset,
      μ.real {ω : ι → Bool | S.filter (fun i ↦ ω i = true) = A} =
        ∏ i ∈ S, (if i ∈ A then (θ i : ℝ) else 1 - (θ i : ℝ)) := fun A hA ↦ by
    have hAS : A ⊆ S := Finset.mem_powerset.mp hA
    let t : ι → Set Bool := fun i ↦ if i ∈ S then {decide (i ∈ A)} else Set.univ
    rw [hset_pi A hAS, measureReal_def, Measure.pi_pi _ t, ENNReal.toReal_prod,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ i ∈ S)]
    have hnotS : ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ i ∈ S),
        ((bernoulliMeasure true false (θ i)) (t i)).toReal = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        have hni : ¬ i ∈ S := (Finset.mem_filter.mp hi).2
        simp [t, hni]
    rw [hnotS, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.prod_congr rfl fun i hiS ↦ ?_
    simp only [t, hiS, ↓reduceIte, ← measureReal_def]
    by_cases hiA : i ∈ A
    · simp only [hiA, decide_true, ↓reduceIte]
      rw [bernoulliMeasure_real_apply_of_mem_of_notMem (θ i) (measurableSet_singleton true)
        rfl (by decide)]
    · simp only [hiA, decide_false, ↓reduceIte]
      rw [bernoulliMeasure_real_apply_of_notMem_of_mem (θ i) (measurableSet_singleton false)
        (by decide) rfl]
  have hprod_rewrite : ∀ A ∈ S.powerset,
      (∏ i ∈ S, (if i ∈ A then (θ i : ℝ) else 1 - (θ i : ℝ))) =
        (∏ i ∈ S, (1 - (θ i : ℝ))) * ∏ i ∈ A, ((θ i : ℝ) / (1 - (θ i : ℝ))) := fun A hA ↦ by
    have hAS : A ⊆ S := Finset.mem_powerset.mp hA
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun i ↦ i ∈ A)]
    have h1 : ∏ i ∈ S.filter (fun i ↦ i ∈ A), (if i ∈ A then (θ i : ℝ) else 1 - (θ i : ℝ)) =
        ∏ i ∈ A, (θ i : ℝ) := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAS]
      exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    have h2 : ∏ i ∈ S.filter (fun i ↦ ¬ i ∈ A), (if i ∈ A then (θ i : ℝ) else 1 - (θ i : ℝ)) =
        ∏ i ∈ S \ A, (1 - (θ i : ℝ)) := by
      rw [Finset.sdiff_eq_filter]
      exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [h1, h2]
    have hS_split : (∏ i ∈ S, (1 - (θ i : ℝ))) =
        (∏ i ∈ A, (1 - (θ i : ℝ))) * ∏ i ∈ S \ A, (1 - (θ i : ℝ)) := by
      rw [← Finset.prod_sdiff hAS, mul_comm]
    rw [hS_split, Finset.prod_div_distrib]
    have hne : ∏ i ∈ A, (1 - (θ i : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
      linarith [hθ i (hAS hi)]
    field_simp
  have hexp_prod : ∏ i ∈ S, (1 - (θ i : ℝ)) ≤ Real.exp (-Λ) := by
    calc ∏ i ∈ S, (1 - (θ i : ℝ)) ≤ ∏ i ∈ S, Real.exp (-(θ i : ℝ)) := by
          gcongr with i
          · exact fun i _ ↦ sub_nonneg.mpr (θ i).2.2
          · linarith [Real.add_one_le_exp (-(θ i : ℝ))]
      _ = Real.exp (∑ i ∈ S, -(θ i : ℝ)) := (Real.exp_sum S fun i ↦ -(θ i : ℝ)).symm
      _ = Real.exp (-Λ) := by rw [Finset.sum_neg_distrib]
  have hf_le : ∀ i ∈ S, (θ i : ℝ) / (1 - (θ i : ℝ)) ≤ 2 * (θ i : ℝ) := fun i hi ↦ by
    have h0 : 0 ≤ (θ i : ℝ) := (θ i).2.1
    have h1 : 1 / 2 ≤ 1 - (θ i : ℝ) := by linarith [hθ i hi]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hj_bound : ∀ j : ℕ, μ.real {ω | count ω = j} ≤
      Real.exp (-Λ) * ((2 * Λ) ^ j / (j.factorial : ℝ)) := fun j ↦ by
    have hdisj_A : Set.Pairwise (S.powersetCard j : Set (Finset ι))
        (Function.onFun Disjoint fun A : Finset ι ↦
          {ω : ι → Bool | S.filter (fun i ↦ ω i = true) = A}) := fun A₁ _ A₂ _ hne ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2)
    have hmeas_A : ∀ A ∈ S.powersetCard j,
        MeasurableSet {ω : ι → Bool | S.filter (fun i ↦ ω i = true) = A} := fun A hA ↦ by
      rw [hset_pi A (Finset.mem_powersetCard.mp hA).1]
      exact MeasurableSet.univ_pi fun i ↦ by
        by_cases hiS : i ∈ S <;> simp [hiS]
    have hsum_j : μ.real {ω | count ω = j} =
        ∑ A ∈ S.powersetCard j, μ.real {ω | S.filter (fun i ↦ ω i = true) = A} := by
      rw [hcard_eq j, measureReal_def,
        measure_biUnion_finset hdisj_A hmeas_A,
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      rfl
    rw [hsum_j]
    have hterm_le : ∑ A ∈ S.powersetCard j, μ.real {ω | S.filter (fun i ↦ ω i = true) = A} =
        (∏ i ∈ S, (1 - (θ i : ℝ))) *
          ∑ A ∈ S.powersetCard j, ∏ i ∈ A, ((θ i : ℝ) / (1 - (θ i : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hA_pow : A ∈ S.powerset := Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hA).1
      rw [hatom_prob A hA_pow, hprod_rewrite A hA_pow]
    rw [hterm_le]
    have hf_nn : ∀ i ∈ S, 0 ≤ (θ i : ℝ) / (1 - (θ i : ℝ)) := fun i hi ↦
      div_nonneg (θ i).2.1 (by linarith [hθ i hi])
    have hpow_le : (j.factorial : ℝ) *
        (∑ A ∈ S.powersetCard j, ∏ i ∈ A, ((θ i : ℝ) / (1 - (θ i : ℝ)))) ≤
        (2 * Λ) ^ j := by
      refine (factorial_mul_sum_powersetCard_prod_le S _ hf_nn j).trans ?_
      refine pow_le_pow_left₀ (Finset.sum_nonneg hf_nn) ?_ j
      calc ∑ i ∈ S, (θ i : ℝ) / (1 - (θ i : ℝ)) ≤ ∑ i ∈ S, 2 * (θ i : ℝ) :=
            Finset.sum_le_sum hf_le
        _ = 2 * Λ := by rw [← Finset.mul_sum]
    have hjfac_pos : (0 : ℝ) < j.factorial := by positivity
    have hsum_bound : ∑ A ∈ S.powersetCard j, ∏ i ∈ A, ((θ i : ℝ) / (1 - (θ i : ℝ))) ≤
        (2 * Λ) ^ j / (j.factorial : ℝ) := (le_div_iff₀' hjfac_pos).mpr hpow_le
    exact mul_le_mul hexp_prod hsum_bound
      (Finset.sum_nonneg fun A hA ↦ Finset.prod_nonneg fun i hi ↦
        hf_nn i ((Finset.mem_powersetCard.mp hA).1 hi))
      (Real.exp_pos _).le
  rw [hsplit_j]
  have hterm_K : ∀ j ∈ Finset.range (K + 1),
      (2 * Λ) ^ j / (j.factorial : ℝ) ≤ (4 : ℝ) ^ K * (K.factorial : ℝ) * Real.exp (Λ / 2) := by
    intro j hj
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h2Λ1 : 1 ≤ 2 * Λ := by linarith
    have hpow_mono : (2 * Λ) ^ j ≤ (2 * Λ) ^ K := pow_le_pow_right₀ h2Λ1 hjK
    have hjfac1 : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
    have hdiv_le : (2 * Λ) ^ j / (j.factorial : ℝ) ≤ (2 * Λ) ^ K :=
      (div_le_self (pow_nonneg (by linarith) j) hjfac1).trans hpow_mono
    have hexp_half : (Λ / 2) ^ K / (K.factorial : ℝ) ≤ Real.exp (Λ / 2) :=
      (Finset.single_le_sum (f := fun i : ℕ ↦ (Λ / 2) ^ i / (i.factorial : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self K))).trans
        (Real.sum_le_exp_of_nonneg (by linarith) (K + 1))
    have hpowK : (2 * Λ) ^ K ≤ (4 : ℝ) ^ K * (K.factorial : ℝ) * Real.exp (Λ / 2) := by
      have h4 : (2 * Λ) ^ K =
          (4 : ℝ) ^ K * (K.factorial : ℝ) * ((Λ / 2) ^ K / (K.factorial : ℝ)) := by
        have hKfac : (K.factorial : ℝ) ≠ 0 := by positivity
        rw [mul_pow, div_pow,
          show (4 : ℝ) ^ K = (2 : ℝ) ^ K * (2 : ℝ) ^ K by rw [← mul_pow]; norm_num]
        field_simp
      rw [h4]
      exact mul_le_mul_of_nonneg_left hexp_half (by positivity)
    exact hdiv_le.trans hpowK
  calc ∑ j ∈ Finset.range (K + 1), μ.real {ω | count ω = j}
      ≤ ∑ j ∈ Finset.range (K + 1), Real.exp (-Λ) * ((2 * Λ) ^ j / (j.factorial : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦ hj_bound j
    _ ≤ ∑ _j ∈ Finset.range (K + 1),
          Real.exp (-Λ) * ((4 : ℝ) ^ K * (K.factorial : ℝ) * Real.exp (Λ / 2)) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hterm_K j hj) (Real.exp_pos _).le
    _ = ((K + 1 : ℝ) * (4 : ℝ) ^ K * (K.factorial : ℝ)) * (Real.exp (-Λ) * Real.exp (Λ / 2)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ = ((K + 1 : ℝ) * (4 : ℝ) ^ K * (K.factorial : ℝ)) * Real.exp (-Λ / 2) := by
        rw [← Real.exp_add]; congr 2; ring

end BernoulliSymmetricSumTail

end ProbabilityTheory

end
