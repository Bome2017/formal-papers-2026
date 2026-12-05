module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rianne de Heide, "Statistical reduction
   before the target is known: two boundary results", arXiv:2609.05286,
   https://arxiv.org/abs/2609.05286. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05286.ProductProcedure
public import TauCeti.Probability.Kernel.CountableSampler

import Mathlib.MeasureTheory.Constructions.Projective

/-!
# Exact Additive Acquisition Cost for Post-Sampling Target Specification

Formalization of the randomized `m`-to-`1` coordinate emulation and exact additive acquisition
cost `C_m^{post}(α, Δ) = m * C_1(α, Δ)` in Theorem 3 (`\label{thm:linear-price}`, Section 3) of
Rianne de Heide, *"Statistical reduction before the target is known: two boundary results"*
(`arXiv:2609.05286`).

## Main declarations

- `Papers.«arxiv-2609.05286».emulatedOneCoordTest`: randomized one-coordinate test emulating
  coordinate `j` of an arbitrary `m`-coordinate adaptive procedure.
- `Papers.«arxiv-2609.05286».emulatedOneCoordTest_isAlphaCorrect`,
  `Papers.«arxiv-2609.05286».emulatedOneCoordTest_symAvgSampleSize`: `α`-correctness and exact
  expected sample-size identity for the emulated one-coordinate test.
- `Papers.«arxiv-2609.05286».mul_le_postSampleComplexity`: lower bound
  `m * C_1(α, Δ) ≤ C_m^{post}(α, Δ)`.
- `Papers.«arxiv-2609.05286».postSampleComplexity_eq_mul`,
  `Papers.«arxiv-2609.05286».toReal_postSampleComplexity_eq_mul`: exact identities
  `C_m^{post}(α, Δ) = m * C_1(α, Δ)` in `ℝ≥0∞` and `ℝ`.

## Source correspondence

- `statistical_reduction_boundary_results_v4.tex`, Section 3,
  Theorem 3 (`\label{thm:linear-price}`, lines 293–337).
-/

public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_05286

attribute [local instance]
  OneCoordSeqTest.mΞ OneCoordSeqTest.hρ
  MultiCoordSeqProc.mΞ MultiCoordSeqProc.hρ MultiCoordSeqProc.hSampling MultiCoordSeqProc.mS

universe u

/-! ### Randomized `m`-to-`1` coordinate emulation and lower bound -/

private noncomputable def unitIco : Measure (Set.Ico (0 : ℝ) 1) :=
  (volume : Measure ℝ).comap (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ)

private instance instIsProbabilityMeasureUnitIco : IsProbabilityMeasure unitIco := by
  refine ⟨?_⟩
  have hEmb : MeasurableEmbedding (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ico
  rw [unitIco, Measure.comap_apply Subtype.val hEmb.injective hEmb.measurableSet_image' _ .univ,
    Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq, Real.volume_Ico]; norm_num

private def finEmb (m : ℕ) : Fin m ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩

private noncomputable def armStreamMeasure (Δ : ℝ) (b : Bool) : Measure (Bool × (ℕ → ℝ)) :=
  (Measure.dirac b).prod (Measure.infinitePi fun _ : ℕ ↦ gaussianStep Δ b)

private instance instIsProbabilityMeasureArmStreamMeasure (Δ : ℝ) (b : Bool) :
    IsProbabilityMeasure (armStreamMeasure Δ b) := by
  dsimp [armStreamMeasure]; infer_instance

private noncomputable def armPriorMeasure (Δ : ℝ) : Measure (Bool × (ℕ → ℝ)) :=
  (1 / 2 : ℝ≥0∞) • armStreamMeasure Δ true + (1 / 2 : ℝ≥0∞) • armStreamMeasure Δ false

private instance instIsProbabilityMeasureArmPriorMeasure (Δ : ℝ) :
    IsProbabilityMeasure (armPriorMeasure Δ) :=
  ⟨by simp [armPriorMeasure, armStreamMeasure, measure_univ, ENNReal.inv_two_add_inv_two]⟩

private abbrev EmulAux {m : ℕ} (j : Fin m) : Type :=
  { k : Fin m // k ≠ j } → Bool × (ℕ → ℝ)

private abbrev EmulRand {m : ℕ} {Δ : ℝ} (P : MultiCoordSeqProc.{0} m Δ) (j : Fin m) : Type :=
  P.Ξ × (ℕ → Set.Ico (0 : ℝ) 1) × EmulAux j

private noncomputable def emulInitMeasure {m : ℕ} {Δ : ℝ}
    (P : MultiCoordSeqProc.{0} m Δ) (j : Fin m) : Measure (EmulRand P j) :=
  P.ρ.prod ((Measure.infinitePi fun _ : ℕ ↦ unitIco).prod
    (Measure.pi fun _ : { k : Fin m // k ≠ j } ↦ armPriorMeasure Δ))

private instance instIsProbabilityMeasureEmulInitMeasure {m : ℕ} {Δ : ℝ}
    (P : MultiCoordSeqProc.{0} m Δ) (j : Fin m) : IsProbabilityMeasure (emulInitMeasure P j) := by
  dsimp [emulInitMeasure]; infer_instance

private def insertCoord {m : ℕ} (j : Fin m) (b : Bool)
    (τ : { k : Fin m // k ≠ j } → Bool) : Fin m → Bool :=
  fun k ↦ if h : k = j then b else τ ⟨k, h⟩

private noncomputable def emulAuxStreamMeasure {m : ℕ} (j : Fin m) (Δ : ℝ)
    (τ : { k : Fin m // k ≠ j } → Bool) : Measure (EmulAux j) :=
  Measure.pi fun k : { i : Fin m // i ≠ j } ↦ armStreamMeasure Δ (τ k)

private instance instIsProbabilityMeasureEmulAuxStreamMeasure {m : ℕ} (j : Fin m) (Δ : ℝ)
    (τ : { k : Fin m // k ≠ j } → Bool) : IsProbabilityMeasure (emulAuxStreamMeasure j Δ τ) :=
  Measure.pi.instIsProbabilityMeasure _

private noncomputable def emulRandStreamMeasure {m : ℕ} {Δ : ℝ}
    (P : MultiCoordSeqProc.{0} m Δ) (j : Fin m)
    (τ : { k : Fin m // k ≠ j } → Bool) : Measure (EmulRand P j) :=
  P.ρ.prod ((Measure.infinitePi fun _ : ℕ ↦ unitIco).prod (emulAuxStreamMeasure j Δ τ))

private instance instIsProbabilityMeasureEmulRandStreamMeasure {m : ℕ} {Δ : ℝ}
    (P : MultiCoordSeqProc.{0} m Δ) (j : Fin m)
    (τ : { k : Fin m // k ≠ j } → Bool) : IsProbabilityMeasure (emulRandStreamMeasure P j τ) := by
  dsimp [emulRandStreamMeasure]; infer_instance

private lemma lintegral_pi_fin_half_add {α : Type*} [MeasurableSpace α]
    (μ₀ μ₁ : Measure α) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] :
    ∀ (n : ℕ) (f : (Fin n → α) → ℝ≥0∞), Measurable f →
      ∫⁻ x, f x ∂(Measure.pi fun _ : Fin n ↦ ((1 / 2 : ℝ≥0∞) • μ₀ + (1 / 2 : ℝ≥0∞) • μ₁)) =
        ((2 : ℝ≥0∞) ^ n)⁻¹ *
          ∑ τ : Fin n → Bool, ∫⁻ x, f x ∂(Measure.pi fun i : Fin n ↦ cond (τ i) μ₀ μ₁)
  | 0, f, _ => by
    have : IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • μ₀ + (1 / 2 : ℝ≥0∞) • μ₁) :=
      ⟨by simp [measure_univ, ENNReal.inv_two_add_inv_two]⟩
    have hcondP : ∀ b : Bool, IsProbabilityMeasure (cond b μ₀ μ₁) := fun b ↦
      match b with
      | true => (inferInstance : IsProbabilityMeasure μ₀)
      | false => (inferInstance : IsProbabilityMeasure μ₁)
    have hconst : ∀ (μ : Measure (Fin 0 → α)) [IsProbabilityMeasure μ],
        ∫⁻ x, f x ∂μ = f Fin.elim0 := fun μ _ ↦ by
      rw [show f = fun _ ↦ f Fin.elim0 from funext fun x ↦ congrArg f (Subsingleton.elim x _),
        lintegral_const, measure_univ, mul_one]
    rw [hconst (Measure.pi fun _ : Fin 0 ↦ ((1 / 2 : ℝ≥0∞) • μ₀ + (1 / 2 : ℝ≥0∞) • μ₁))]
    have hsum : ∑ τ : Fin 0 → Bool,
        ∫⁻ x, f x ∂(Measure.pi fun i : Fin 0 ↦ cond (τ i) μ₀ μ₁) = f Fin.elim0 := by
      have : Unique (Fin 0 → Bool) := ⟨⟨Fin.elim0⟩, fun τ ↦ Subsingleton.elim τ Fin.elim0⟩
      rw [Fintype.sum_unique]; exact hconst _
    rw [hsum, pow_zero, inv_one, one_mul]
  | n + 1, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    have hmp : ∀ ν : Fin (n + 1) → Measure α, (∀ i, IsProbabilityMeasure (ν i)) →
        ∫⁻ x, f x ∂(Measure.pi ν) =
          ∫⁻ y, ∫⁻ z, f (e.symm (z, y)) ∂(ν 0) ∂(Measure.pi (Fin.tail ν)) := fun ν _ ↦ by
      rw [← (measurePreserving_piFinSuccAbove ν 0).symm.lintegral_comp hf]
      exact MeasureTheory.lintegral_prod_symm _ (hf.comp e.symm.measurable).aemeasurable
    have hprobHalf : IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • μ₀ + (1 / 2 : ℝ≥0∞) • μ₁) :=
      ⟨by simp [measure_univ, ENNReal.inv_two_add_inv_two]⟩
    have hcondP : ∀ b : Bool, IsProbabilityMeasure (cond b μ₀ μ₁) := fun b ↦
      match b with
      | true => (inferInstance : IsProbabilityMeasure μ₀)
      | false => (inferInstance : IsProbabilityMeasure μ₁)
    rw [hmp (fun _ ↦ ((1 / 2 : ℝ≥0∞) • μ₀ + (1 / 2 : ℝ≥0∞) • μ₁)) (fun _ ↦ hprobHalf)]
    have hsplit : ∀ y : Fin n → α,
        ∫⁻ z, f (e.symm (z, y)) ∂((1 / 2 : ℝ≥0∞) • μ₀ + (1 / 2 : ℝ≥0∞) • μ₁) =
          (2 : ℝ≥0∞)⁻¹ * (∫⁻ z, f (e.symm (z, y)) ∂μ₀ +
            ∫⁻ z, f (e.symm (z, y)) ∂μ₁) := fun y ↦ by
      rw [lintegral_add_measure, lintegral_smul_measure,
        lintegral_smul_measure, smul_eq_mul, smul_eq_mul, one_div, ← mul_add]
    simp_rw [hsplit]
    have hm_true : Measurable (fun y : Fin n → α ↦ ∫⁻ z, f (e.symm (z, y)) ∂μ₀) :=
      (hf.comp e.symm.measurable).lintegral_prod_left'
    have hm_false : Measurable (fun y : Fin n → α ↦ ∫⁻ z, f (e.symm (z, y)) ∂μ₁) :=
      (hf.comp e.symm.measurable).lintegral_prod_left'
    have hm_sum : Measurable (fun y : Fin n → α ↦
        (∫⁻ z, f (e.symm (z, y)) ∂μ₀) + ∫⁻ z, f (e.symm (z, y)) ∂μ₁) := hm_true.add hm_false
    have htail : Fin.tail (fun _ : Fin (n + 1) ↦ ((1 / 2 : ℝ≥0∞) • μ₀ + (1 / 2 : ℝ≥0∞) • μ₁)) =
        fun _ : Fin n ↦ ((1 / 2 : ℝ≥0∞) • μ₀ + (1 / 2 : ℝ≥0∞) • μ₁) := rfl
    rw [htail, lintegral_const_mul _ hm_sum, lintegral_add_left hm_true,
      lintegral_pi_fin_half_add μ₀ μ₁ n _ hm_true,
      lintegral_pi_fin_half_add μ₀ μ₁ n _ hm_false, ← mul_add]
    have hrecomb : ∀ (b : Bool) (τ : Fin n → Bool),
        (∫⁻ y, ∫⁻ z, f (e.symm (z, y)) ∂(cond b μ₀ μ₁)
          ∂(Measure.pi fun i : Fin n ↦ cond (τ i) μ₀ μ₁)) =
        ∫⁻ x, f x ∂(Measure.pi fun i : Fin (n + 1) ↦
          cond (Fin.cons (α := fun _ ↦ Bool) b τ i) μ₀ μ₁) :=
      fun b τ ↦ (hmp (fun i ↦ cond (Fin.cons (α := fun _ ↦ Bool) b τ i) μ₀ μ₁)
        (fun i ↦ hcondP _)).symm
    have hsum_eq : (∑ τ : Fin n → Bool, ∫⁻ y, ∫⁻ z, f (e.symm (z, y)) ∂μ₀
          ∂(Measure.pi fun i ↦ cond (τ i) μ₀ μ₁) +
        ∑ τ : Fin n → Bool, ∫⁻ y, ∫⁻ z, f (e.symm (z, y)) ∂μ₁
          ∂(Measure.pi fun i ↦ cond (τ i) μ₀ μ₁)) =
        ∑ σ : Fin (n + 1) → Bool,
          ∫⁻ x, f x ∂(Measure.pi fun i : Fin (n + 1) ↦ cond (σ i) μ₀ μ₁) := by
      have h0 : ∀ τ : Fin n → Bool,
          (∫⁻ y, ∫⁻ z, f (e.symm (z, y)) ∂μ₀ ∂(Measure.pi fun i ↦ cond (τ i) μ₀ μ₁)) =
          ∫⁻ x, f x ∂(Measure.pi fun i : Fin (n + 1) ↦
            cond (Fin.cons (α := fun _ ↦ Bool) true τ i) μ₀ μ₁) := fun τ ↦ hrecomb true τ
      have h1 : ∀ τ : Fin n → Bool,
          (∫⁻ y, ∫⁻ z, f (e.symm (z, y)) ∂μ₁ ∂(Measure.pi fun i ↦ cond (τ i) μ₀ μ₁)) =
          ∫⁻ x, f x ∂(Measure.pi fun i : Fin (n + 1) ↦
            cond (Fin.cons (α := fun _ ↦ Bool) false τ i) μ₀ μ₁) := fun τ ↦ hrecomb false τ
      simp_rw [h0, h1]
      let eCons : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
        { toFun := fun σ ↦ (σ 0, Fin.tail σ), invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := Fin.cons_self_tail, right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl rfl }
      rw [← Fintype.sum_bool (fun b : Bool ↦ ∑ τ : Fin n → Bool,
            ∫⁻ x, f x ∂(Measure.pi fun i : Fin (n + 1) ↦
              cond (Fin.cons (α := fun _ ↦ Bool) b τ i) μ₀ μ₁)),
        ← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv eCons
        (fun σ : Fin (n + 1) → Bool ↦
          ∫⁻ x, f x ∂(Measure.pi fun i : Fin (n + 1) ↦ cond (σ i) μ₀ μ₁))
        (fun p : Bool × (Fin n → Bool) ↦
          ∫⁻ x, f x ∂(Measure.pi fun i : Fin (n + 1) ↦
            cond (Fin.cons (α := fun _ ↦ Bool) p.1 p.2 i) μ₀ μ₁))
        fun σ ↦ by
          congr 1; congr 1; ext i
          exact congrArg (fun m : Measure α ↦ m _)
            (congrArg (fun b ↦ cond b μ₀ μ₁) (congrFun (Fin.cons_self_tail σ) i).symm)).symm
    rw [hsum_eq, ← mul_assoc, pow_succ', ENNReal.mul_inv (Or.inl two_ne_zero)
      (Or.inl ENNReal.ofNat_ne_top)]

private lemma lintegral_oneCoordMeasure_emulInit {m : ℕ} {Δ : ℝ}
    (P : MultiCoordSeqProc.{0} m Δ) (j : Fin m) (b : Bool)
    (g : EmulRand P j × (ℕ → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z ∂(oneCoordMeasure (EmulRand P j) (emulInitMeasure P j) Δ b) =
      ((2 : ℝ≥0∞) ^ (m - 1))⁻¹ * ∑ τ : { k : Fin m // k ≠ j } → Bool,
        ∫⁻ z, g z ∂((emulRandStreamMeasure P j τ).prod
          (Measure.infinitePi fun _ : ℕ ↦ gaussianStep Δ b)) := by
  let ι := { k : Fin m // k ≠ j }; let eFin := Fintype.equivFin ι
  have hcard : Fintype.card ι = m - 1 := by simp [ι]
  let eAux : (Fin (Fintype.card ι) → Bool × (ℕ → ℝ)) ≃ᵐ EmulAux j :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ Bool × (ℕ → ℝ)) eFin).symm
  have haux : ∀ (f : EmulAux j → ℝ≥0∞), Measurable f →
      ∫⁻ a, f a ∂(Measure.pi fun _ : ι ↦ armPriorMeasure Δ) =
        ((2 : ℝ≥0∞) ^ (m - 1))⁻¹ * ∑ τ : ι → Bool, ∫⁻ a, f a ∂(emulAuxStreamMeasure j Δ τ) := by
    intro f hf
    rw [← (measurePreserving_piCongrLeft
        (fun _ : Fin (Fintype.card ι) ↦ armPriorMeasure Δ) eFin).symm.lintegral_comp hf]
    change ∫⁻ x, (f ∘ ⇑eAux) x ∂(Measure.pi fun _ : Fin (Fintype.card ι) ↦ armPriorMeasure Δ) = _
    rw [armPriorMeasure, lintegral_pi_fin_half_add (armStreamMeasure Δ true)
      (armStreamMeasure Δ false) (Fintype.card ι) _ (hf.comp eAux.measurable)]
    congr 1
    · rw [hcard]
    · let eτ : (Fin (Fintype.card ι) → Bool) ≃ (ι → Bool) :=
        (Equiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ Bool) eFin).symm
      refine Fintype.sum_equiv eτ
        (fun τ : Fin (Fintype.card ι) → Bool ↦
          ∫⁻ x, (f ∘ ⇑eAux) x ∂(Measure.pi fun i : Fin (Fintype.card ι) ↦
            cond (τ i) (armStreamMeasure Δ true) (armStreamMeasure Δ false)))
        (fun σ : ι → Bool ↦ ∫⁻ a, f a ∂(emulAuxStreamMeasure j Δ σ)) fun τ ↦ ?_
      have hcond : (fun i : Fin (Fintype.card ι) ↦
          cond (τ i) (armStreamMeasure Δ true) (armStreamMeasure Δ false)) =
          fun i : Fin (Fintype.card ι) ↦ armStreamMeasure Δ (τ i) :=
        funext fun i ↦ by cases τ i <;> rfl
      rw [hcond]
      exact (measurePreserving_piCongrLeft
        (fun i : Fin (Fintype.card ι) ↦ armStreamMeasure Δ (τ i)) eFin).symm.lintegral_comp hf
  have hlin : ∀ (μA : Measure (EmulAux j)) [IsProbabilityMeasure μA],
      ∫⁻ z, g z ∂((P.ρ.prod ((Measure.infinitePi fun _ : ℕ ↦ unitIco).prod μA)).prod
          (Measure.infinitePi fun _ : ℕ ↦ gaussianStep Δ b)) =
        ∫⁻ a, ∫⁻ q : (P.Ξ × (ℕ → Set.Ico (0 : ℝ) 1)) × (ℕ → ℝ),
          g ((q.1.1, q.1.2, a), q.2)
          ∂((P.ρ.prod (Measure.infinitePi fun _ : ℕ ↦ unitIco)).prod
            (Measure.infinitePi fun _ : ℕ ↦ gaussianStep Δ b)) ∂μA := by
    intro μA _
    let G : (P.Ξ × (ℕ → Set.Ico (0 : ℝ) 1) × EmulAux j) → ℝ≥0∞ :=
      fun ω ↦ ∫⁻ y, g (ω, y) ∂(Measure.infinitePi fun _ : ℕ ↦ gaussianStep Δ b)
    have hG : Measurable G := hg.lintegral_prod_right'
    rw [MeasureTheory.lintegral_prod _ hg.aemeasurable,
      MeasureTheory.lintegral_prod _ hG.aemeasurable]
    have h1 : ∀ ξ : P.Ξ,
        (∫⁻ ua, G (ξ, ua) ∂((Measure.infinitePi fun _ : ℕ ↦ unitIco).prod μA)) =
          ∫⁻ a, ∫⁻ u, G (ξ, u, a) ∂(Measure.infinitePi fun _ : ℕ ↦ unitIco) ∂μA := fun ξ ↦ by
      have hGu : Measurable (fun p : (ℕ → Set.Ico (0 : ℝ) 1) × EmulAux j ↦ G (ξ, p.1, p.2)) :=
        hG.comp (measurable_const.prodMk measurable_id)
      rw [MeasureTheory.lintegral_prod _ hGu.aemeasurable,
        MeasureTheory.lintegral_lintegral_swap hGu.aemeasurable]
    rw [lintegral_congr h1]
    have hG_ξa : Measurable (fun p : (P.Ξ × EmulAux j) × (ℕ → Set.Ico (0 : ℝ) 1) ↦
        G (p.1.1, p.2, p.1.2)) :=
      hG.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    rw [MeasureTheory.lintegral_lintegral_swap hG_ξa.lintegral_prod_right'.aemeasurable]
    refine lintegral_congr fun a ↦ ?_
    have hG_ξu : Measurable (fun p : P.Ξ × (ℕ → Set.Ico (0 : ℝ) 1) ↦ G (p.1, p.2, a)) :=
      hG.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    rw [← MeasureTheory.lintegral_prod _ hG_ξu.aemeasurable]
    dsimp only [G]
    have hg_qy : Measurable (fun p : (P.Ξ × (ℕ → Set.Ico (0 : ℝ) 1)) × (ℕ → ℝ) ↦
        g ((p.1.1, p.1.2, a), p.2)) :=
      hg.comp (((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_const)).prodMk measurable_snd)
    exact (MeasureTheory.lintegral_prod _ hg_qy.aemeasurable).symm
  dsimp [EmulRand, EmulAux] at haux hlin ⊢
  have hg_unc : Measurable (fun p : ((P.Ξ × (ℕ → Set.Ico (0 : ℝ) 1)) × (ℕ → ℝ)) ×
      (ι → Bool × (ℕ → ℝ)) ↦ g ((p.1.1.1, p.1.1.2, p.2), p.1.2)) :=
    hg.comp (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst))
  have hfAux : Measurable (fun a : ι → Bool × (ℕ → ℝ) ↦
      ∫⁻ q : (P.Ξ × (ℕ → Set.Ico (0 : ℝ) 1)) × (ℕ → ℝ), g ((q.1.1, q.1.2, a), q.2)
        ∂((P.ρ.prod (Measure.infinitePi fun _ : ℕ ↦ unitIco)).prod
          (Measure.infinitePi fun _ : ℕ ↦ gaussianStep Δ b))) :=
    hg_unc.lintegral_prod_left'
  rw [gaussianStep_def] at hfAux
  rw [oneCoordMeasure_def, emulInitMeasure, gaussianStep_def,
    hlin (Measure.pi fun _ : ι ↦ armPriorMeasure Δ), haux _ hfAux]
  congr 1; exact Finset.sum_congr rfl fun τ _ ↦ (hlin (emulAuxStreamMeasure j Δ τ)).symm

private noncomputable def emulAction {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (P : MultiCoordSeqProc.{0} m Δ) (n : ℕ)
    (h : Π i : Iic n, MultiCoordStep P.Ξ m i) (u : ℕ → Set.Ico (0 : ℝ) 1) : Fin m :=
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  (P.samplingRule n h).countableSampler (finEmb m) (u n)

private noncomputable def emulObs {m : ℕ} (j : Fin m) (a : EmulAux j) (y : ℕ → ℝ)
    {Ξ : Type*} {n : ℕ} (h : Π i : Iic n, MultiCoordStep Ξ m i) (k : Fin m) : ℝ :=
  if hk : k = j then y (histCount h j) else (a ⟨k, hk⟩).2 (histCount h k)

private noncomputable def emulPrefix {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (P : MultiCoordSeqProc.{0} m Δ) (j : Fin m) (ω : EmulRand P j) (y : ℕ → ℝ) :
    (n : ℕ) → Π i : Iic n, MultiCoordStep P.Ξ m i
  | 0 => fun i ↦ (show 0 = i.1 by have := Finset.mem_Iic.mp i.2; omega) ▸ ω.1
  | n + 1 =>
    let h := emulPrefix hm P j ω y n
    let k := emulAction hm P n h ω.2.1
    snocPrefix h k (emulObs j ω.2.2 y h k)

@[fun_prop]
private lemma measurable_emulPrefix {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (P : MultiCoordSeqProc.{0} m Δ) (j : Fin m) (n : ℕ) :
    Measurable (fun q : EmulRand P j × (ℕ → ℝ) ↦ emulPrefix hm P j q.1 q.2 n) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  induction n with
  | zero =>
    refine Measurable.of_eval fun ⟨i, hi⟩ ↦ ?_
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hi)
    exact measurable_fst.comp measurable_fst
  | succ n ih =>
    have hact : Measurable (fun q : EmulRand P j × (ℕ → ℝ) ↦
        emulAction hm P n (emulPrefix hm P j q.1 q.2 n) q.1.2.1) :=
      (Measure.measurable_countableSampler_family (finEmb m) (P.samplingRule n)
        (P.samplingRule n).measurable).comp
        (ih.prodMk ((measurable_pi_apply n).comp
          (measurable_fst.comp (measurable_snd.comp measurable_fst))))
    refine Measurable.of_eval fun ⟨i, hi⟩ ↦ ?_; by_cases hin : i ≤ n
    · rw [show (fun q : EmulRand P j × (ℕ → ℝ) ↦ emulPrefix hm P j q.1 q.2 (n + 1) ⟨i, hi⟩) =
          fun q ↦ emulPrefix hm P j q.1 q.2 n ⟨i, Finset.mem_Iic.mpr hin⟩ from by
        ext q; dsimp [emulPrefix]; rw [snocPrefix_def]; exact dite_eq_left hin]
      exact (measurable_pi_apply ⟨i, Finset.mem_Iic.mpr hin⟩).comp ih
    · obtain rfl : i = n + 1 := by have := Finset.mem_Iic.mp hi; omega
      have hlast : ∀ q : EmulRand P j × (ℕ → ℝ),
          emulPrefix hm P j q.1 q.2 (n + 1) ⟨n + 1, hi⟩ =
          ULift.up (emulAction hm P n (emulPrefix hm P j q.1 q.2 n) q.1.2.1,
            ∑ p : Fin m × Fin (n + 1),
              if emulAction hm P n (emulPrefix hm P j q.1 q.2 n) q.1.2.1 = p.1 ∧
                  histCount (emulPrefix hm P j q.1 q.2 n) p.1 = p.2.1 then
                (if hk : p.1 = j then q.2 p.2.1 else (q.1.2.2 ⟨p.1, hk⟩).2 p.2.1) else 0) :=
        fun q ↦ by
          dsimp [emulPrefix]; rw [snocPrefix_def]; dsimp only
          rw [dite_eq_right (by omega)]; dsimp [emulObs]
          congr 1; congr 1
          set k₀ := emulAction hm P n (emulPrefix hm P j q.1 q.2 n) q.1.2.1
          let p₀ : Fin m × Fin (n + 1) :=
            (k₀, ⟨histCount (emulPrefix hm P j q.1 q.2 n) k₀,
              Nat.lt_succ_of_le (histCount_le _ k₀)⟩)
          symm
          refine (Finset.sum_eq_single (M := ℝ) p₀ ?_
            (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
          · intro p _ hp
            refine ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ False.elim (hp ?_)
            exact Prod.ext h1.symm (Fin.ext (h1.symm ▸ h2).symm)
          · simp only [p₀, true_and]
            by_cases hk : k₀ = j <;> simp [hk]
      simp_rw [hlast]
      refine measurable_up.comp (hact.prodMk (Finset.measurable_sum Finset.univ fun p _ ↦ ?_))
      refine Measurable.ite ((hact (measurableSet_singleton p.1)).inter
        (((measurable_histCount m n p.1).comp ih) (measurableSet_singleton p.2.1))) ?_
        measurable_const
      by_cases hpk : p.1 = j
      · simp only [dite_eq_left hpk]; exact (measurable_pi_apply p.2.1).comp measurable_snd
      · simp only [dite_eq_right hpk]
        exact (measurable_pi_apply p.2.1).comp (measurable_snd.comp
          ((measurable_pi_apply (⟨p.1, hpk⟩ : { k : Fin m // k ≠ j })).comp
            (measurable_snd.comp (measurable_snd.comp measurable_fst))))

private noncomputable def emulTraj {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (P : MultiCoordSeqProc.{0} m Δ) (j : Fin m) (ω : EmulRand P j) (y : ℕ → ℝ) :
    Π n, MultiCoordStep P.Ξ m n :=
  fun n ↦ emulPrefix hm P j ω y n ⟨n, Finset.mem_Iic.mpr le_rfl⟩

@[fun_prop]
private lemma measurable_emulTraj {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (P : MultiCoordSeqProc.{0} m Δ) (j : Fin m) :
    Measurable (fun q : EmulRand P j × (ℕ → ℝ) ↦ emulTraj hm P j q.1 q.2) :=
  Measurable.of_eval fun n ↦
    (measurable_pi_apply (⟨n, Finset.mem_Iic.mpr le_rfl⟩ : Iic n)).comp
      (measurable_emulPrefix hm P j n)

private lemma frestrictLe_emulTraj {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (P : MultiCoordSeqProc.{0} m Δ) (j : Fin m) (ω : EmulRand P j) (y : ℕ → ℝ) (n : ℕ) :
    frestrictLe n (emulTraj hm P j ω y) = emulPrefix hm P j ω y n := by
  induction n with
  | zero => ext ⟨i, hi⟩; obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp hi); rfl
  | succ n ih =>
    ext ⟨i, hi⟩
    by_cases hin : i ≤ n
    · have h1 : frestrictLe (n + 1) (emulTraj hm P j ω y) ⟨i, hi⟩ =
          frestrictLe n (emulTraj hm P j ω y) ⟨i, Finset.mem_Iic.mpr hin⟩ := rfl
      rw [h1, ih]
      dsimp [emulPrefix]; rw [snocPrefix_def]; dsimp only; rw [dite_eq_left hin]
    · obtain rfl : i = n + 1 := by have := Finset.mem_Iic.mp hi; omega
      rfl

private def truncStream (c : ℕ) (y : ℕ → ℝ) : ℕ → ℝ := fun r ↦ if r < c then y r else 0

private lemma measurableSet_oneCoordFiltration_of_truncStream {Ξ : Type u} [MeasurableSpace Ξ]
    (c : ℕ) {S : Set (Ξ × (ℕ → ℝ))} (hS : MeasurableSet S)
    (hinv : ∀ z, z ∈ S ↔ (z.1, truncStream c z.2) ∈ S) :
    MeasurableSet[oneCoordFiltration Ξ c] S := by
  let ι : Ξ × (Fin c → ℝ) → Ξ × (ℕ → ℝ) :=
    fun q ↦ (q.1, fun r ↦ if hr : r < c then q.2 ⟨r, hr⟩ else 0)
  have hι : Measurable ι := measurable_fst.prodMk (Measurable.of_eval fun r ↦ by
    by_cases hr : r < c
    · simp only [dite_eq_left hr]; exact (measurable_pi_apply (⟨r, hr⟩ : Fin c)).comp measurable_snd
    · simp only [dite_eq_right hr]; exact measurable_const)
  have hcomp : ∀ z, ι (oneCoordPrefixProj Ξ c z) = (z.1, truncStream c z.2) := fun z ↦
    Prod.ext rfl (funext fun r ↦ by
      by_cases hr : r < c <;> simp [ι, oneCoordPrefixProj_def, truncStream, hr])
  rw [oneCoordFiltration_apply]; refine ⟨ι ⁻¹' S, hι hS, ?_⟩
  ext z; rw [Set.mem_preimage, Set.mem_preimage, hcomp, ← hinv z]

private lemma stoppingTime_prefix_congr {m s : ℕ} {Δ : ℝ} (P : MultiCoordSeqProc.{0} m Δ)
    (j : Fin m) {ω ω' : Π n, MultiCoordStep P.Ξ m n}
    (hs_eq : frestrictLe s ω' = frestrictLe s ω)
    (hs_stop : P.stoppingTime ω ≤ (s : WithTop ℕ)) :
    P.stoppingTime ω' = P.stoppingTime ω ∧
      coordSampleCount j P.stoppingTime ω' = coordSampleCount j P.stoppingTime ω ∧
      P.decodedSign j ω' = P.decodedSign j ω := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, P.stoppingTime ω = n :=
    Option.ne_none_iff_exists'.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hs_stop)
  have hn_le : n ≤ s := by rw [hn] at hs_stop; exact WithTop.coe_le_coe.mp hs_stop
  have hle_iff :
      ∀ k ≤ s, P.stoppingTime ω' ≤ (k : WithTop ℕ) ↔ P.stoppingTime ω ≤ (k : WithTop ℕ) :=
    fun k hk ↦ by
      have hm := (Filtration.piLE (X := fun i ↦ MultiCoordStep P.Ξ m i)).mono hk _
        (P.isStoppingTime k)
      rw [Filtration.piLE_eq_comap_frestrictLe] at hm; obtain ⟨A, _, hA⟩ := hm
      have hmem : ∀ ω'', P.stoppingTime ω'' ≤ (k : WithTop ℕ) ↔ frestrictLe s ω'' ∈ A :=
        fun ω'' ↦ (Set.ext_iff.mp hA ω'').symm
      rw [hmem ω', hmem ω, hs_eq]
  have hn' : P.stoppingTime ω' = (n : WithTop ℕ) := by
    refine le_antisymm ((hle_iff n hn_le).mpr (hn ▸ le_rfl)) ?_
    cases n with
    | zero => exact bot_le
    | succ n' =>
      by_contra hlt; push Not at hlt
      have hle_n' : P.stoppingTime ω' ≤ (n' : WithTop ℕ) := by
        cases h' : P.stoppingTime ω' with
        | top => rw [h'] at hlt; exact absurd le_top (not_le_of_gt hlt)
        | coe k =>
          rw [h'] at hlt
          exact WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithTop.coe_lt_coe.mp hlt))
      have h1 : P.stoppingTime ω ≤ (n' : WithTop ℕ) :=
        (hle_iff n' (Nat.le_of_succ_le hn_le)).mp hle_n'
      rw [hn] at h1; exact Nat.not_succ_le_self n' (WithTop.coe_le_coe.mp h1)
  have hcount : coordSampleCount j P.stoppingTime ω' = coordSampleCount j P.stoppingTime ω := by
    rw [coordSampleCount_eq_histCount j P.stoppingTime ω' hn',
      coordSampleCount_eq_histCount j P.stoppingTime ω hn]
    have hfr : frestrictLe n ω' = frestrictLe n ω := by
      rw [← frestrictLe₂_comp_frestrictLe hn_le]; dsimp [Function.comp]; rw [hs_eq]
    rw [hfr]
  have hdec : P.decodedSign j ω' = P.decodedSign j ω := by
    have hms := (P.measurable_stopped_decodedSign j) (measurableSet_singleton (P.decodedSign j ω))
    rw [IsStoppingTime.measurableSet] at hms
    have hm := hms.2 s
    rw [Filtration.piLE_eq_comap_frestrictLe] at hm; obtain ⟨B, _, hB⟩ := hm
    have hω_mem : ω ∈ (P.decodedSign j ⁻¹' {P.decodedSign j ω}) ∩
        {ω'' | P.stoppingTime ω'' ≤ (s : WithTop ℕ)} := ⟨rfl, hs_stop⟩
    have hω'_in_B : frestrictLe s ω' ∈ B := by
      rw [hs_eq, ← Set.mem_preimage, hB]; exact hω_mem
    exact ((Set.ext_iff.mp hB ω').mp hω'_in_B).1
  exact ⟨hn' ▸ hn ▸ rfl, hcount, hdec⟩

private lemma emul_congr_of_coordSampleCount_le {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (P : MultiCoordSeqProc.{0} m Δ) (j : Fin m) (c : ℕ) (x : EmulRand P j) (y : ℕ → ℝ)
    (hc : coordSampleCount j P.stoppingTime (emulTraj hm P j x y) ≤ (c : WithTop ℕ) ∨
      coordSampleCount j P.stoppingTime (emulTraj hm P j x (truncStream c y)) ≤ (c : WithTop ℕ)) :
    P.stoppingTime (emulTraj hm P j x (truncStream c y)) =
      P.stoppingTime (emulTraj hm P j x y) ∧
    coordSampleCount j P.stoppingTime (emulTraj hm P j x (truncStream c y)) =
      coordSampleCount j P.stoppingTime (emulTraj hm P j x y) ∧
    P.decodedSign j (emulTraj hm P j x (truncStream c y)) =
      P.decodedSign j (emulTraj hm P j x y) := by
  classical
  let ω := emulTraj hm P j x y; let ω' := emulTraj hm P j x (truncStream c y)
  by_cases hex : ∃ n, emulPrefix hm P j x (truncStream c y) n ≠ emulPrefix hm P j x y n
  · let n₀ := Nat.find hex
    have hn₀_ne : emulPrefix hm P j x (truncStream c y) n₀ ≠ emulPrefix hm P j x y n₀ :=
      Nat.find_spec hex
    have hn₀_min : ∀ t < n₀,
        ¬(emulPrefix hm P j x (truncStream c y) t ≠ emulPrefix hm P j x y t) :=
      fun t ht ↦ Nat.find_min hex ht
    have hn₀_pos : 0 < n₀ := Nat.pos_of_ne_zero fun h0 ↦ hn₀_ne (by rw [h0]; rfl)
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hn₀_pos.ne'
    have hpref_le : ∀ t ≤ s, emulPrefix hm P j x (truncStream c y) t = emulPrefix hm P j x y t :=
      fun t ht ↦ not_not.mp (hn₀_min t (hs ▸ Nat.lt_succ_of_le ht))
    have hs_eq : frestrictLe s ω' = frestrictLe s ω := by
      rw [frestrictLe_emulTraj, frestrictLe_emulTraj]; exact hpref_le s le_rfl
    set h_s := emulPrefix hm P j x y s; set k_s := emulAction hm P s h_s x.2.1
    have hk_eq : k_s = j := by
      by_contra hkj; apply hn₀_ne; rw [hs]; dsimp [emulPrefix]; rw [hpref_le s le_rfl]
      congr 1; dsimp [emulObs]; rw [dite_eq_right hkj, dite_eq_right hkj]
    have hc_le : c ≤ histCount h_s j := by
      by_contra hlt; push Not at hlt; apply hn₀_ne; rw [hs]; dsimp [emulPrefix]
      rw [hpref_le s le_rfl]
      congr 1; dsimp [emulObs]
      rw [dite_eq_left hk_eq, dite_eq_left hk_eq, truncStream, ite_eq_left hlt]
    have hact_eq : ∀ t ≤ s, trajAction ω' t = trajAction ω t := fun t ht ↦ by
      rcases lt_or_eq_of_le ht with hlt | hts
      · exact congrArg
          (fun p : Π i : Iic s, MultiCoordStep P.Ξ m i ↦
            (p ⟨t + 1, Finset.mem_Iic.mpr (Nat.succ_le_of_lt hlt)⟩).down.1) hs_eq
      · rw [hts]
        change (emulPrefix hm P j x (truncStream c y) (s + 1)
            ⟨s + 1, Finset.mem_Iic.mpr le_rfl⟩).down.1 =
          (emulPrefix hm P j x y (s + 1) ⟨s + 1, Finset.mem_Iic.mpr le_rfl⟩).down.1
        dsimp [emulPrefix]; rw [snocPrefix_def, snocPrefix_def]; dsimp only
        rw [dite_eq_right (Nat.not_succ_le_self s),
          dite_eq_right (Nat.not_succ_le_self s), hpref_le s le_rfl]
    have hstop_of : ∀ ω'' : Π n, MultiCoordStep P.Ξ m n,
        (∀ t ≤ s, trajAction ω'' t = trajAction ω t) →
        coordSampleCount j P.stoppingTime ω'' ≤ (c : WithTop ℕ) →
        P.stoppingTime ω'' ≤ (s : WithTop ℕ) := by
      intro ω'' hact'' hcnt''
      by_contra hlt; push Not at hlt
      have hsub : Fin.val '' ({t : Fin (s + 1) |
          histAction (emulPrefix hm P j x y (s + 1)) t = j}) ⊆
          {t : ℕ | (t : WithTop ℕ) < P.stoppingTime ω'' ∧ trajAction ω'' t = j} := by
        rintro t ⟨t', ht', rfl⟩
        refine ⟨lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp t'.isLt)) hlt, ?_⟩
        rw [hact'' t'.1 (Nat.lt_succ_iff.mp t'.isLt)]
        have hfr_t : trajAction ω t'.1 = histAction (emulPrefix hm P j x y (s + 1)) t' := by
          rw [← frestrictLe_emulTraj hm P j x y (s + 1)]; rfl
        rw [hfr_t]; exact ht'
      have hcnt_step : histCount (emulPrefix hm P j x y (s + 1)) j = histCount h_s j + 1 := by
        dsimp [emulPrefix]; rw [histCount_snocPrefix, ite_eq_left hk_eq]
      have hcard_eq : (Fin.val '' ({t : Fin (s + 1) |
          histAction (emulPrefix hm P j x y (s + 1)) t = j})).encard =
          ((histCount h_s j + 1 : ℕ) : WithTop ℕ) := by
        rw [Fin.val_injective.encard_image, ← hcnt_step, histCount_def]
        have hset : ({t : Fin (s + 1) |
            histAction (emulPrefix hm P j x y (s + 1)) t = j} : Set (Fin (s + 1))) =
            ((Finset.univ.filter fun t : Fin (s + 1) ↦
              histAction (emulPrefix hm P j x y (s + 1)) t = j : Finset (Fin (s + 1))) :
              Set (Fin (s + 1))) := by
          ext t
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq]
        rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_filter]; rfl
      have hle_enc := (Set.encard_mono hsub).trans hcnt''
      rw [hcard_eq] at hle_enc
      have hle_nat : histCount h_s j + 1 ≤ c := WithTop.coe_le_coe.mp hle_enc
      omega
    rcases hc with hc | hc
    · exact stoppingTime_prefix_congr P j hs_eq (hstop_of ω (fun _ _ ↦ rfl) hc)
    · have hres := stoppingTime_prefix_congr P j hs_eq.symm (hstop_of ω' hact_eq hc)
      exact ⟨hres.1.symm, hres.2.1.symm, hres.2.2.symm⟩
  · push Not at hex
    have hω : ω' = ω := funext fun n ↦ by simp [ω, ω', emulTraj, hex n]
    dsimp [ω, ω'] at hω; rw [hω]; exact ⟨rfl, rfl, rfl⟩

private noncomputable def emulStoppingTime {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (P : MultiCoordSeqProc.{0} m Δ) (j : Fin m) : EmulRand P j × (ℕ → ℝ) → WithTop ℕ :=
  fun q ↦ coordSampleCount j P.stoppingTime (emulTraj hm P j q.1 q.2)

private lemma isStoppingTime_emulStoppingTime {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (P : MultiCoordSeqProc.{0} m Δ) (j : Fin m) :
    IsStoppingTime (oneCoordFiltration (EmulRand P j)) (emulStoppingTime hm P j) := by
  intro c
  have hS : MeasurableSet {q : EmulRand P j × (ℕ → ℝ) |
      emulStoppingTime hm P j q ≤ (c : WithTop ℕ)} := by
    rw [show {q : EmulRand P j × (ℕ → ℝ) | emulStoppingTime hm P j q ≤ (c : WithTop ℕ)} =
        (fun q ↦ ENat.toENNReal (emulStoppingTime hm P j q)) ⁻¹' Set.Iic (c : ℝ≥0∞) from by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
      cases hq : emulStoppingTime hm P j q with
      | top =>
        change (⊤ : ℕ∞) ≤ (c : ℕ∞) ↔ ENat.toENNReal (⊤ : ℕ∞) ≤ (c : ℝ≥0∞)
        simp
      | coe a =>
        change (a : ℕ∞) ≤ (c : ℕ∞) ↔ ENat.toENNReal (a : ℕ∞) ≤ (c : ℝ≥0∞)
        simp]
    exact ((measurable_toENNReal_coordSampleCount j P.isStoppingTime).comp
      (measurable_emulTraj hm P j)) measurableSet_Iic
  refine measurableSet_oneCoordFiltration_of_truncStream c hS fun ⟨x, y⟩ ↦ ?_
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hcongr := (emul_congr_of_coordSampleCount_le hm P j c x y (Or.inl hx)).2.1
    change coordSampleCount j P.stoppingTime (emulTraj hm P j x (truncStream c y)) ≤ (c : WithTop ℕ)
    rw [hcongr]; exact hx
  · have hcongr := (emul_congr_of_coordSampleCount_le hm P j c x y (Or.inr hx)).2.1
    change coordSampleCount j P.stoppingTime (emulTraj hm P j x y) ≤ (c : WithTop ℕ)
    rw [← hcongr]; exact hx

private lemma prod_le_iSup_oneCoordFiltration (Ξ : Type*) [MeasurableSpace Ξ] :
    (@Prod.instMeasurableSpace Ξ (ℕ → ℝ) _ MeasurableSpace.pi) ≤
      ⨆ n : ℕ, oneCoordFiltration Ξ n := by
  refine sup_le ?_ ?_
  · have hcomp : (Prod.fst : Ξ × (ℕ → ℝ) → Ξ) = Prod.fst ∘ oneCoordPrefixProj Ξ 0 := rfl
    have hm0 : Measurable (Prod.fst : Ξ × (Fin 0 → ℝ) → Ξ) := measurable_fst
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact (MeasurableSpace.comap_mono hm0.comap_le).trans
      (le_iSup (fun n ↦ oneCoordFiltration Ξ n) 0)
  · dsimp only [MeasurableSpace.pi]
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun k ↦ ?_
    have hcomp : ((fun y : ℕ → ℝ ↦ y k) ∘ (Prod.snd : Ξ × (ℕ → ℝ) → ℕ → ℝ)) =
        (fun p : Ξ × (Fin (k + 1) → ℝ) ↦ p.2 ⟨k, Nat.lt_succ_self k⟩) ∘
          oneCoordPrefixProj Ξ (k + 1) := rfl
    rw [MeasurableSpace.comap_comp, hcomp, ← MeasurableSpace.comap_comp]
    have hm : Measurable (fun p : Ξ × (Fin (k + 1) → ℝ) ↦ p.2 ⟨k, Nat.lt_succ_self k⟩) := by
      fun_prop
    exact (MeasurableSpace.comap_mono hm.comap_le).trans
      (le_iSup (fun n ↦ oneCoordFiltration Ξ n) (k + 1))

private noncomputable def emulDecision {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (P : MultiCoordSeqProc.{0} m Δ) (j : Fin m) : EmulRand P j × (ℕ → ℝ) → Bool :=
  fun q ↦ P.decodedSign j (emulTraj hm P j q.1 q.2)

private lemma measurable_emulDecision {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (P : MultiCoordSeqProc.{0} m Δ) (j : Fin m) :
    Measurable[(isStoppingTime_emulStoppingTime hm P j).measurableSpace] (emulDecision hm P j) := by
  intro B hB; rw [IsStoppingTime.measurableSet]
  have hmeas : MeasurableSet (emulDecision hm P j ⁻¹' B) :=
    ((P.measurable_decodedSign j).comp (measurable_emulTraj hm P j)) hB
  refine ⟨prod_le_iSup_oneCoordFiltration (EmulRand P j) _ hmeas, fun c ↦ ?_⟩
  have hS : MeasurableSet ((emulDecision hm P j ⁻¹' B) ∩
      {q | emulStoppingTime hm P j q ≤ (c : WithTop ℕ)}) :=
    hmeas.inter ((isStoppingTime_emulStoppingTime hm P j).measurable' measurableSet_Iic)
  refine measurableSet_oneCoordFiltration_of_truncStream c hS fun ⟨x, y⟩ ↦ ?_
  refine ⟨fun ⟨hB', hc'⟩ ↦ ?_, fun ⟨hB', hc'⟩ ↦ ?_⟩
  · have hcongr := emul_congr_of_coordSampleCount_le hm P j c x y (Or.inl hc')
    exact ⟨by simpa [emulDecision, hcongr.2.2] using hB',
      by simpa [emulStoppingTime, hcongr.2.1] using hc'⟩
  · have hcongr := emul_congr_of_coordSampleCount_le hm P j c x y (Or.inr hc')
    exact ⟨by simpa [emulDecision, hcongr.2.2] using hB',
      by simpa [emulStoppingTime, hcongr.2.1] using hc'⟩

private lemma mp_comp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α → β} {g : β → γ} {μ : Measure α} {ν : Measure β} {ξ : Measure γ}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g ν ξ) :
    MeasurePreserving (g ∘ f) μ ξ :=
  ⟨hg.measurable.comp hf.measurable, by
    rw [← Measure.map_map hg.measurable hf.measurable, hf.map_eq, hg.map_eq]⟩

private lemma map_pi_pointwise (n : ℕ) {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Fin n → Measure α) [∀ i, IsProbabilityMeasure (ν i)]
    (η : Fin n → Measure β) [∀ i, IsProbabilityMeasure (η i)]
    (g : Fin n → α × β → α) (hg : ∀ i, Measurable (g i))
    (hmap : ∀ i, ((ν i).prod (η i)).map (g i) = ν i) :
    ((Measure.pi ν).prod (Measure.pi η)).map
      (fun p : (Fin n → α) × (Fin n → β) ↦ fun i ↦ g i (p.1 i, p.2 i)) =
    Measure.pi ν := by
  induction n with
  | zero =>
    have : Measurable (fun p : (Fin 0 → α) × (Fin 0 → β) ↦ fun i ↦ g i (p.1 i, p.2 i)) :=
      Measurable.of_eval fun i ↦ Fin.elim0 i
    have : IsProbabilityMeasure (((Measure.pi ν).prod (Measure.pi η)).map
        (fun p : (Fin 0 → α) × (Fin 0 → β) ↦ fun i ↦ g i (p.1 i, p.2 i))) :=
      ⟨by rw [Measure.map_apply this .univ, Set.preimage_univ, measure_univ]⟩
    refine Measure.ext fun s _ ↦ ?_
    by_cases h0 : (Fin.elim0 : Fin 0 → α) ∈ s
    · rw [show s = Set.univ from Set.eq_univ_iff_forall.mpr fun x ↦
          Subsingleton.elim x Fin.elim0 ▸ h0, measure_univ, measure_univ]
    · rw [show s = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
          h0 (Subsingleton.elim x Fin.elim0 ▸ hx), measure_empty, measure_empty]
  | succ n ih =>
    let eα := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0).symm
    let eβ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ β) 0).symm
    have hpα : MeasurePreserving eα ((ν 0).prod (Measure.pi (Fin.tail ν))) (Measure.pi ν) :=
      (measurePreserving_piFinSuccAbove ν 0).symm
    have hpβ : MeasurePreserving eβ ((η 0).prod (Measure.pi (Fin.tail η))) (Measure.pi η) :=
      (measurePreserving_piFinSuccAbove η 0).symm
    have : ∀ i : Fin n, IsProbabilityMeasure (Fin.tail ν i) :=
      fun i ↦ (inferInstance : IsProbabilityMeasure (ν i.succ))
    have : ∀ i : Fin n, IsProbabilityMeasure (Fin.tail η i) :=
      fun i ↦ (inferInstance : IsProbabilityMeasure (η i.succ))
    let φ : (α × (Fin n → α)) × (β × (Fin n → β)) → (α × β) × ((Fin n → α) × (Fin n → β)) :=
      fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
    have hmp_swap : MeasurePreserving φ
        (((ν 0).prod (Measure.pi (Fin.tail ν))).prod ((η 0).prod (Measure.pi (Fin.tail η))))
        (((ν 0).prod (η 0)).prod ((Measure.pi (Fin.tail ν)).prod (Measure.pi (Fin.tail η)))) := by
      refine ⟨by fun_prop, (Measure.prod_eq fun A B hA hB ↦ ?_).symm⟩
      rw [Measure.map_apply (by fun_prop) (MeasurableSet.prod hA hB),
        Measure.prod_apply ((MeasurableSet.prod hA hB).preimage (by fun_prop))]
      have hfib : ∀ x : α × (Fin n → α),
          ((η 0).prod (Measure.pi (Fin.tail η))) (Prod.mk x ⁻¹' (φ ⁻¹' (A ×ˢ B))) =
          (η 0) (Prod.mk x.1 ⁻¹' A) * (Measure.pi (Fin.tail η)) (Prod.mk x.2 ⁻¹' B) := by
        rintro ⟨x₁, x₂⟩
        rw [show Prod.mk (x₁, x₂) ⁻¹' (φ ⁻¹' (A ×ˢ B)) =
            (Prod.mk x₁ ⁻¹' A) ×ˢ (Prod.mk x₂ ⁻¹' B) from rfl, Measure.prod_prod]
      simp_rw [hfib]
      have hm1 : Measurable (fun x₁ : α ↦ (η 0) (Prod.mk x₁ ⁻¹' A)) :=
        measurable_measure_prodMk_left hA
      have hm2 : Measurable (fun x₂ : Fin n → α ↦ (Measure.pi (Fin.tail η)) (Prod.mk x₂ ⁻¹' B)) :=
        measurable_measure_prodMk_left hB
      rw [lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable,
        ← Measure.prod_apply hA, ← Measure.prod_apply hB]
    let gTail : (Fin n → α) × (Fin n → β) → Fin n → α := fun q i ↦ g i.succ (q.1 i, q.2 i)
    have hgTail : Measurable gTail := Measurable.of_eval fun i ↦ (hg i.succ).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
    have hp0 : MeasurePreserving (g 0) ((ν 0).prod (η 0)) (ν 0) := ⟨hg 0, hmap 0⟩
    have hpTail : MeasurePreserving gTail
        ((Measure.pi (Fin.tail ν)).prod (Measure.pi (Fin.tail η))) (Measure.pi (Fin.tail ν)) :=
      ⟨hgTail, ih (Fin.tail ν) (Fin.tail η)
        (fun i ↦ g i.succ) (fun i ↦ hg i.succ) (fun i ↦ hmap i.succ)⟩
    have hp_head_tail := hp0.prod hpTail
    have hcomp : (fun p : (Fin (n + 1) → α) × (Fin (n + 1) → β) ↦ fun i ↦ g i (p.1 i, p.2 i)) ∘
        ⇑(eα.prodCongr eβ) = ⇑eα ∘ Prod.map (g 0) gTail ∘ φ := by
      ext ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ i
      induction i using Fin.cases with
      | zero =>
        change g 0 ((eα (x₁, x₂)) 0, (eβ (y₁, y₂)) 0) = (eα (g 0 (x₁, y₁), gTail (x₂, y₂))) 0
        simp [eα, eβ]
      | succ k =>
        change g k.succ ((eα (x₁, x₂)) k.succ, (eβ (y₁, y₂)) k.succ) =
          (eα (g 0 (x₁, y₁), gTail (x₂, y₂))) k.succ
        simp [eα, eβ, gTail]
    have hmp_all := mp_comp (hpα.symm.prod hpβ.symm) (mp_comp hmp_swap (mp_comp hp_head_tail hpα))
    have hinv_eq : ⇑(eα.prodCongr eβ) ∘ Prod.map ⇑eα.symm ⇑eβ.symm = id := by
      ext ⟨x, y⟩ <;> dsimp [MeasurableEquiv.prodCongr] <;> simp
    rw [show (fun p : (Fin (n + 1) → α) × (Fin (n + 1) → β) ↦ fun i ↦ g i (p.1 i, p.2 i)) =
        ((⇑eα ∘ Prod.map (g 0) gTail) ∘ φ) ∘ Prod.map ⇑eα.symm ⇑eβ.symm from by
      ext p i
      have h1 := congrFun (congrFun hcomp (Prod.map ⇑eα.symm ⇑eβ.symm p)) i
      have h2 : eα.prodCongr eβ (Prod.map ⇑eα.symm ⇑eβ.symm p) = p :=
        congrFun hinv_eq p
      simpa [Function.comp, h2] using h1]
    exact hmp_all.map_eq

private lemma map_splitCoord {m : ℕ} (j : Fin m)
    (ν : Fin m → Measure ℝ) [∀ k, IsProbabilityMeasure (ν k)] :
    (Measure.pi ν).map (fun v : Fin m → ℝ ↦ (v j, fun k : { i : Fin m // i ≠ j } ↦ v k.1)) =
      (ν j).prod (Measure.pi fun k : { i : Fin m // i ≠ j } ↦ ν k.1) := by
  let ι := { i : Fin m // i ≠ j }; let eFin := Fintype.equivFin ι
  let eFull : Fin (Fintype.card ι + 1) ≃ Fin m :=
    { toFun := Fin.cases j (fun i ↦ (eFin.symm i).1)
      invFun := fun k ↦ if h : k = j then 0 else (eFin ⟨k, h⟩).succ
      left_inv := Fin.cases (by simp) fun i ↦ by simp [(eFin.symm i).2]
      right_inv := fun k ↦ by by_cases h : k = j <;> simp [h] }
  let e1 : (Fin (Fintype.card ι + 1) → ℝ) ≃ᵐ (Fin m → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eFull
  let e2 : (Fin (Fintype.card ι + 1) → ℝ) ≃ᵐ ℝ × (Fin (Fintype.card ι) → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0
  let e3 : (Fin (Fintype.card ι) → ℝ) ≃ᵐ (ι → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ℝ) eFin).symm
  have hp1 : MeasurePreserving e1 (Measure.pi fun i ↦ ν (eFull i)) (Measure.pi ν) :=
    measurePreserving_piCongrLeft ν eFull
  have hp2 : MeasurePreserving e2 (Measure.pi fun i ↦ ν (eFull i))
      ((ν j).prod (Measure.pi fun i : Fin (Fintype.card ι) ↦ ν (eFin.symm i).1)) :=
    measurePreserving_piFinSuccAbove (fun i ↦ ν (eFull i)) 0
  have hp3 : MeasurePreserving e3
      (Measure.pi fun i : Fin (Fintype.card ι) ↦ ν (eFin.symm i).1)
      (Measure.pi fun k : ι ↦ ν k.1) := by
    have hmp3 := (measurePreserving_piCongrLeft
      (fun i : Fin (Fintype.card ι) ↦ ν (eFin.symm i).1) eFin).symm
    have hpi3 : (Measure.pi fun i' : ι ↦ ν (eFin.symm (eFin i')).1) =
        (Measure.pi fun k : ι ↦ ν k.1) :=
      congrArg Measure.pi (funext fun k ↦ by simp only [Equiv.symm_apply_apply])
    exact hpi3 ▸ hmp3
  have hmp := mp_comp hp1.symm (mp_comp hp2 ((MeasurePreserving.id (ν j)).prod hp3))
  have hcomp : (fun v : Fin m → ℝ ↦ (v j, fun k : ι ↦ v k.1)) =
      ⇑((e1.symm.trans e2).trans ((MeasurableEquiv.refl ℝ).prodCongr e3)) := by
    ext v
    · dsimp [e1, e2, eFull, MeasurableEquiv.prodCongr, MeasurableEquiv.trans,
        MeasurableEquiv.piCongrLeft, MeasurableEquiv.piFinSuccAbove]
      simp
    · dsimp [e1, e2, e3, eFull, MeasurableEquiv.prodCongr, MeasurableEquiv.trans,
        MeasurableEquiv.piCongrLeft, MeasurableEquiv.piFinSuccAbove]
      simp [Fin.tail_def]
  rw [hcomp]; exact hmp.map_eq

private lemma histCount_emulPrefix_mono {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (P : MultiCoordSeqProc.{0} m Δ) (j : Fin m) (q : EmulRand P j × (ℕ → ℝ))
    {a b : ℕ} (hab : a ≤ b) (k : Fin m) :
    histCount (emulPrefix hm P j q.1 q.2 a) k ≤ histCount (emulPrefix hm P j q.1 q.2 b) k := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    dsimp [emulPrefix]; rw [histCount_snocPrefix]; exact ih.trans (Nat.le_add_right _ _)

private lemma map_emul_upd {m n : ℕ} {Δ : ℝ} (P : MultiCoordSeqProc.{0} m Δ) (j : Fin m)
    (τ : { k : Fin m // k ≠ j } → Bool) (b : Bool) (rvec : Fin m → Fin (n + 1)) :
    (((emulRandStreamMeasure P j τ).prod (Measure.infinitePi fun _ : ℕ ↦ gaussianStep Δ b)).prod
        (unitIco.prod (Measure.pi fun k : Fin m ↦ gaussianStep Δ (insertCoord j b τ k)))).map
        (fun qz : (EmulRand P j × (ℕ → ℝ)) × (Set.Ico (0 : ℝ) 1 × (Fin m → ℝ)) ↦
          (⟨qz.1.1.1, Function.update qz.1.1.2.1 n qz.2.1,
            fun k ↦ ((qz.1.1.2.2 k).1, Function.update (qz.1.1.2.2 k).2 (rvec k.1).1 (qz.2.2 k.1))⟩,
           Function.update qz.1.2 (rvec j).1 (qz.2.2 j))) =
      (emulRandStreamMeasure P j τ).prod (Measure.infinitePi fun _ : ℕ ↦ gaussianStep Δ b) := by
  let σ := insertCoord j b τ; let ι := { k : Fin m // k ≠ j }
  let μ_σ := (emulRandStreamMeasure P j τ).prod (Measure.infinitePi fun _ : ℕ ↦ gaussianStep Δ b)
  let updU : (EmulRand P j × (ℕ → ℝ)) × Set.Ico (0 : ℝ) 1 → EmulRand P j × (ℕ → ℝ) :=
    fun qu ↦ ((qu.1.1.1, Function.update qu.1.1.2.1 n qu.2, qu.1.1.2.2), qu.1.2)
  have hU : (μ_σ.prod unitIco).map updU = μ_σ :=
    map_prod_fst (emulRandStreamMeasure P j τ)
      (Measure.infinitePi fun _ : ℕ ↦ gaussianStep Δ b) unitIco _ (by fun_prop)
      (map_prod_snd P.ρ _ unitIco _ (by fun_prop)
        (map_prod_fst _ (emulAuxStreamMeasure j Δ τ) unitIco _
          (measurable_update_snd (α := fun _ : ℕ ↦ Set.Ico (0 : ℝ) 1) n)
          (map_update_infinitePi (fun _ : ℕ ↦ unitIco) n)))
  let updYj : (EmulRand P j × (ℕ → ℝ)) × ℝ → EmulRand P j × (ℕ → ℝ) :=
    fun qy ↦ (qy.1.1, Function.update qy.1.2 (rvec j).1 qy.2)
  have hYj : (μ_σ.prod (gaussianStep Δ (σ j))).map updYj = μ_σ := by
    have hσj : σ j = b := by simp [σ, insertCoord]
    rw [hσj]
    exact map_prod_snd (emulRandStreamMeasure P j τ)
      (Measure.infinitePi fun _ : ℕ ↦ gaussianStep Δ b) (gaussianStep Δ b) _
      (measurable_update_snd (α := fun _ : ℕ ↦ ℝ) (rvec j).1)
      (map_update_infinitePi (fun _ : ℕ ↦ gaussianStep Δ b) (rvec j).1)
  let updA : (EmulRand P j × (ℕ → ℝ)) × (ι → ℝ) → EmulRand P j × (ℕ → ℝ) := fun qy ↦
    ((qy.1.1.1, qy.1.1.2.1,
      fun k ↦ ((qy.1.1.2.2 k).1, Function.update (qy.1.1.2.2 k).2 (rvec k.1).1 (qy.2 k))), qy.1.2)
  have hA_aux : ((emulAuxStreamMeasure j Δ τ).prod
      (Measure.pi fun k : ι ↦ gaussianStep Δ (σ k.1))).map
      (fun p : EmulAux j × (ι → ℝ) ↦
        fun k : ι ↦ ((p.1 k).1, Function.update (p.1 k).2 (rvec k.1).1 (p.2 k))) =
      emulAuxStreamMeasure j Δ τ := by
    let eFin := Fintype.equivFin ι
    let eAux :=
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ Bool × (ℕ → ℝ)) eFin).symm
    let eY := (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ℝ) eFin).symm
    have hpA : MeasurePreserving eAux
        (Measure.pi fun i : Fin (Fintype.card ι) ↦ armStreamMeasure Δ (τ (eFin.symm i)))
        (emulAuxStreamMeasure j Δ τ) := by
      dsimp only [emulAuxStreamMeasure]
      have hmpA := (measurePreserving_piCongrLeft
        (fun i : Fin (Fintype.card ι) ↦ armStreamMeasure Δ (τ (eFin.symm i))) eFin).symm
      have hpiA : (Measure.pi fun i' : ι ↦ armStreamMeasure Δ (τ (eFin.symm (eFin i')))) =
          (Measure.pi fun k : ι ↦ armStreamMeasure Δ (τ k)) :=
        congrArg Measure.pi (funext fun k ↦ by simp only [Equiv.symm_apply_apply])
      exact hpiA ▸ hmpA
    have hpY : MeasurePreserving eY
        (Measure.pi fun i : Fin (Fintype.card ι) ↦ gaussianStep Δ (σ (eFin.symm i).1))
        (Measure.pi fun k : ι ↦ gaussianStep Δ (σ k.1)) := by
      have hmpY := (measurePreserving_piCongrLeft
        (fun i : Fin (Fintype.card ι) ↦ gaussianStep Δ (σ (eFin.symm i).1)) eFin).symm
      have hpiY : (Measure.pi fun i' : ι ↦ gaussianStep Δ (σ (eFin.symm (eFin i')).1)) =
          (Measure.pi fun k : ι ↦ gaussianStep Δ (σ k.1)) :=
        congrArg Measure.pi (funext fun k ↦ by simp only [Equiv.symm_apply_apply])
      exact hpiY ▸ hmpY
    have hstep_i : ∀ i : Fin (Fintype.card ι),
        ((armStreamMeasure Δ (τ (eFin.symm i))).prod
          (gaussianStep Δ (σ (eFin.symm i).1))).map
          (fun q : (Bool × (ℕ → ℝ)) × ℝ ↦
            (q.1.1, Function.update q.1.2 (rvec (eFin.symm i).1).1 q.2)) =
        armStreamMeasure Δ (τ (eFin.symm i)) := fun i ↦ by
      have hσi : σ (eFin.symm i).1 = τ (eFin.symm i) := by simp [σ, insertCoord, (eFin.symm i).2]
      rw [hσi]
      exact map_prod_snd (Measure.dirac _) _ _ _
        (measurable_update_snd (α := fun _ : ℕ ↦ ℝ) (rvec (eFin.symm i).1).1)
        (map_update_infinitePi _ _)
    have hcomp_aux :
        (fun p : EmulAux j × (ι → ℝ) ↦
          fun k : ι ↦ ((p.1 k).1, Function.update (p.1 k).2 (rvec k.1).1 (p.2 k))) ∘
          Prod.map ⇑eAux ⇑eY =
        ⇑eAux ∘ fun q : (Fin (Fintype.card ι) → Bool × (ℕ → ℝ)) × (Fin (Fintype.card ι) → ℝ) ↦
          fun i ↦ ((q.1 i).1, Function.update (q.1 i).2 (rvec (eFin.symm i).1).1 (q.2 i)) := by
      ext ⟨x, y⟩ k
      · dsimp [eAux, eY, MeasurableEquiv.piCongrLeft]
        simp only [Equiv.piCongrLeft_symm_apply]
      · dsimp [eAux, eY, MeasurableEquiv.piCongrLeft]
        simp only [Equiv.piCongrLeft_symm_apply, Equiv.symm_apply_apply]
    rw [← (hpA.prod hpY).map_eq, Measure.map_map (by fun_prop) (hpA.prod hpY).measurable,
      hcomp_aux, ← Measure.map_map eAux.measurable (by fun_prop),
      map_pi_pointwise (Fintype.card ι) _ _ _ (by fun_prop) hstep_i, hpA.map_eq]
  have hA : (μ_σ.prod (Measure.pi fun k : ι ↦ gaussianStep Δ (σ k.1))).map updA = μ_σ :=
    map_prod_fst (emulRandStreamMeasure P j τ)
      (Measure.infinitePi fun _ : ℕ ↦ gaussianStep Δ b) _ _ (by fun_prop)
      (map_prod_snd P.ρ _ _ _ (by fun_prop)
        (map_prod_snd (Measure.infinitePi fun _ : ℕ ↦ unitIco)
          (emulAuxStreamMeasure j Δ τ) _ _ (by fun_prop) hA_aux))
  let eSplit : (Fin m → ℝ) ≃ᵐ ℝ × (ι → ℝ) :=
    { toFun := fun v ↦ (v j, fun k ↦ v k.1)
      invFun := fun p k ↦ if h : k = j then p.1 else p.2 ⟨k, h⟩
      left_inv := fun v ↦ funext fun k ↦ by by_cases h : k = j <;> simp [h]
      right_inv := fun ⟨p1, p2⟩ ↦ by
        dsimp only
        exact Prod.ext (dite_eq_left rfl) (funext fun ⟨k, hk⟩ ↦ dite_eq_right hk)
      measurable_toFun :=
        (measurable_pi_apply j).prodMk (Measurable.of_eval fun k ↦ measurable_pi_apply k.1)
      measurable_invFun := Measurable.of_eval fun k ↦ by
        change Measurable fun c : ℝ × (ι → ℝ) ↦ if h' : k = j then c.1 else c.2 ⟨k, h'⟩
        by_cases h : k = j
        · rw [show (fun p : ℝ × (ι → ℝ) ↦ if h' : k = j then p.1 else p.2 ⟨k, h'⟩) = Prod.fst from
            funext fun p ↦ dite_eq_left h]; exact measurable_fst
        · rw [show (fun p : ℝ × (ι → ℝ) ↦ if h' : k = j then p.1 else p.2 ⟨k, h'⟩) =
            fun p ↦ p.2 ⟨k, h⟩ from funext fun p ↦ dite_eq_right h]
          exact (measurable_pi_apply (⟨k, h⟩ : ι)).comp measurable_snd }
  have hpSplit : MeasurePreserving eSplit (Measure.pi fun k : Fin m ↦ gaussianStep Δ (σ k))
      ((gaussianStep Δ (σ j)).prod (Measure.pi fun k : ι ↦ gaussianStep Δ (σ k.1))) :=
    ⟨eSplit.measurable, map_splitCoord j (fun k ↦ gaussianStep Δ (σ k))⟩
  let μYTail := Measure.pi fun k : ι ↦ gaussianStep Δ (σ k.1)
  have hpU : MeasurePreserving updU (μ_σ.prod unitIco) μ_σ := ⟨by fun_prop, hU⟩
  have hpYj : MeasurePreserving updYj (μ_σ.prod (gaussianStep Δ (σ j))) μ_σ := ⟨by fun_prop, hYj⟩
  have hpA' : MeasurePreserving updA (μ_σ.prod μYTail) μ_σ := ⟨by fun_prop, hA⟩
  have hp1 : MeasurePreserving (Prod.map updU id)
      ((μ_σ.prod unitIco).prod ((gaussianStep Δ (σ j)).prod μYTail))
      (μ_σ.prod ((gaussianStep Δ (σ j)).prod μYTail)) :=
    hpU.prod (MeasurePreserving.id ((gaussianStep Δ (σ j)).prod μYTail))
  have hp2 : MeasurePreserving (Prod.map updYj id)
      ((μ_σ.prod (gaussianStep Δ (σ j))).prod μYTail) (μ_σ.prod μYTail) :=
    hpYj.prod (MeasurePreserving.id μYTail)
  have hAssoc : ∀ {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
      (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
      (ξ : Measure γ) [IsProbabilityMeasure ξ],
      MeasurePreserving (fun p : α × (β × γ) ↦ ((p.1, p.2.1), p.2.2))
        (μ.prod (ν.prod ξ)) ((μ.prod ν).prod ξ) := by
    intro α β γ _ _ _ μ _ ν _ ξ _
    refine ⟨by fun_prop, (Measure.prod_eq fun AB C hAB hC ↦ ?_).symm⟩
    rw [Measure.map_apply (by fun_prop) (hAB.prod hC),
      Measure.prod_apply ((hAB.prod hC).preimage (by fun_prop))]
    have hfib : ∀ a : α,
        (ν.prod ξ) (Prod.mk a ⁻¹' ((fun p : α × (β × γ) ↦ ((p.1, p.2.1), p.2.2)) ⁻¹' (AB ×ˢ C))) =
        ν (Prod.mk a ⁻¹' AB) * ξ C := fun a ↦ by
      rw [show Prod.mk a ⁻¹'
            ((fun p : α × (β × γ) ↦ ((p.1, p.2.1), p.2.2)) ⁻¹' (AB ×ˢ C)) =
          (Prod.mk a ⁻¹' AB) ×ˢ C from rfl, Measure.prod_prod]
    simp_rw [hfib]
    rw [lintegral_mul_const _ (measurable_measure_prodMk_left hAB), ← Measure.prod_apply hAB]
  have hpAssoc1 := hAssoc μ_σ unitIco ((gaussianStep Δ (σ j)).prod μYTail)
  have hpAssoc2 := hAssoc μ_σ (gaussianStep Δ (σ j)) μYTail
  have hp_all := mp_comp
    ((MeasurePreserving.id μ_σ).prod ((MeasurePreserving.id unitIco).prod hpSplit))
    (mp_comp hpAssoc1 (mp_comp hp1 (mp_comp hpAssoc2 (mp_comp hp2 hpA'))))
  exact hp_all.map_eq

private lemma map_emulTraj_cond {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (P : MultiCoordSeqProc.{0} m Δ) (j : Fin m)
    (τ : { k : Fin m // k ≠ j } → Bool) (b : Bool) :
    ((emulRandStreamMeasure P j τ).prod (Measure.infinitePi fun _ : ℕ ↦ gaussianStep Δ b)).map
        (fun q : EmulRand P j × (ℕ → ℝ) ↦ emulTraj hm P j q.1 q.2) =
      P.measure (insertCoord j b τ) := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let σ := insertCoord j b τ; let ι := { k : Fin m // k ≠ j }
  let μ_σ : Measure (EmulRand P j × (ℕ → ℝ)) :=
    (emulRandStreamMeasure P j τ).prod (Measure.infinitePi fun _ : ℕ ↦ gaussianStep Δ b)
  have : IsProbabilityMeasure (μ_σ.map (fun q ↦ emulTraj hm P j q.1 q.2)) :=
    ⟨by rw [Measure.map_apply (measurable_emulTraj hm P j) .univ, Set.preimage_univ, measure_univ]⟩
  refine eq_trajMeasure P.ρ (multiCoordStepKernel P.Ξ m P.samplingRule Δ σ)
    (μ_σ.map (fun q ↦ emulTraj hm P j q.1 q.2)) ?_ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) (measurable_emulTraj hm P j)]
    have h0 : ((fun f : Π n, MultiCoordStep P.Ξ m n ↦ f 0) ∘
        fun q : EmulRand P j × (ℕ → ℝ) ↦ emulTraj hm P j q.1 q.2) = Prod.fst ∘ Prod.fst := rfl
    rw [h0, ← Measure.map_map measurable_fst measurable_fst]
    simp [μ_σ, Measure.map_fst_prod, emulRandStreamMeasure, measure_univ]
  · intro n
    have : IsProbabilityMeasure ((μ_σ.map (fun q ↦ emulTraj hm P j q.1 q.2)).map (frestrictLe n)) :=
      ⟨by rw [Measure.map_apply (measurable_frestrictLe n) .univ, Set.preimage_univ, measure_univ]⟩
    refine Measure.ext fun s hs ↦ ?_
    let f : (Π i : Iic n, MultiCoordStep P.Ξ m i) × MultiCoordStep P.Ξ m (n + 1) → ℝ≥0∞ :=
      s.indicator 1
    have hf : Measurable f := measurable_one.indicator hs
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
    change ∫⁻ p, f p ∂((μ_σ.map (fun q ↦ emulTraj hm P j q.1 q.2)).map
        (fun ω ↦ (frestrictLe n ω, ω (n + 1)))) =
      ∫⁻ p, f p ∂(((μ_σ.map (fun q ↦ emulTraj hm P j q.1 q.2)).map (frestrictLe n)) ⊗ₘ
        multiCoordStepKernel P.Ξ m P.samplingRule Δ σ n)
    have hstep_meas : Measurable (fun q : EmulRand P j × (ℕ → ℝ) ↦ (emulPrefix hm P j q.1 q.2 n,
        emulPrefix hm P j q.1 q.2 (n + 1) ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)) :=
      (measurable_emulPrefix hm P j n).prodMk
        ((measurable_pi_apply (⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ : Iic (n + 1))).comp
          (measurable_emulPrefix hm P j (n + 1)))
    have hcomp1 : (fun ω ↦ (frestrictLe n ω, ω (n + 1))) ∘
        (fun q : EmulRand P j × (ℕ → ℝ) ↦ emulTraj hm P j q.1 q.2) =
        fun q : EmulRand P j × (ℕ → ℝ) ↦ (emulPrefix hm P j q.1 q.2 n,
          emulPrefix hm P j q.1 q.2 (n + 1) ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩) :=
      funext fun q ↦ Prod.ext (frestrictLe_emulTraj hm P j q.1 q.2 n) rfl
    have hcomp2 : (frestrictLe (π := fun i ↦ MultiCoordStep P.Ξ m i) n) ∘
        (fun q : EmulRand P j × (ℕ → ℝ) ↦ emulTraj hm P j q.1 q.2) =
        fun q : EmulRand P j × (ℕ → ℝ) ↦ emulPrefix hm P j q.1 q.2 n :=
      funext fun q ↦ frestrictLe_emulTraj hm P j q.1 q.2 n
    rw [Measure.lintegral_compProd hf, Measure.map_map (by fun_prop) (measurable_emulTraj hm P j),
      hcomp1, lintegral_map hf hstep_meas,
      Measure.map_map (measurable_frestrictLe n) (measurable_emulTraj hm P j),
      hcomp2, lintegral_map hf.lintegral_kernel_prod_right' (measurable_emulPrefix hm P j n)]
    let idxR : EmulRand P j × (ℕ → ℝ) → (Fin m → Fin (n + 1)) := fun q k ↦
      ⟨histCount (emulPrefix hm P j q.1 q.2 n) k, Nat.lt_succ_of_le (histCount_le _ k)⟩
    have hidxR : Measurable idxR := by
      refine Measurable.of_eval fun k ↦ ?_; intro B _
      rw [← Set.biUnion_of_singleton B, Set.preimage_iUnion₂]
      refine MeasurableSet.biUnion (Set.to_countable B) fun c _ ↦ ?_
      rw [show (fun q ↦ idxR q k) ⁻¹' {c} =
          (fun q ↦ histCount (emulPrefix hm P j q.1 q.2 n) k) ⁻¹' {c.1} from by
        ext q; simp [idxR, Fin.ext_iff]]
      exact ((measurable_histCount m n k).comp (measurable_emulPrefix hm P j n))
        (measurableSet_singleton c.1)
    let lhsFn : EmulRand P j × (ℕ → ℝ) → ℝ≥0∞ := fun q ↦
      f (emulPrefix hm P j q.1 q.2 n,
        emulPrefix hm P j q.1 q.2 (n + 1) ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)
    let κn := (multiCoordStepKernel P.Ξ m P.samplingRule Δ σ n).comap
      (fun q : EmulRand P j × (ℕ → ℝ) ↦ emulPrefix hm P j q.1 q.2 n)
      (measurable_emulPrefix hm P j n)
    have hrhs_meas : Measurable (fun q ↦ ∫⁻ z, f (emulPrefix hm P j q.1 q.2 n, z) ∂(κn q)) :=
      (hf.comp (((measurable_emulPrefix hm P j n).comp measurable_fst).prodMk
        measurable_snd)).lintegral_kernel_prod_right'
    change ∫⁻ q, lhsFn q ∂μ_σ = ∫⁻ q, ∫⁻ z, f (emulPrefix hm P j q.1 q.2 n, z) ∂(κn q) ∂μ_σ
    rw [lintegral_eq_sum_fiber μ_σ idxR hidxR lhsFn (hf.comp hstep_meas),
      lintegral_eq_sum_fiber μ_σ idxR hidxR _ hrhs_meas]
    refine Finset.sum_congr rfl fun rvec _ ↦ ?_
    let η : Measure (Set.Ico (0 : ℝ) 1 × (Fin m → ℝ)) :=
      unitIco.prod (Measure.pi fun k : Fin m ↦ gaussianStep Δ (σ k))
    let upd : (EmulRand P j × (ℕ → ℝ)) × (Set.Ico (0 : ℝ) 1 × (Fin m → ℝ)) →
        EmulRand P j × (ℕ → ℝ) := fun qz ↦
      (⟨qz.1.1.1, Function.update qz.1.1.2.1 n qz.2.1,
        fun k ↦ ((qz.1.1.2.2 k).1, Function.update (qz.1.1.2.2 k).2 (rvec k.1).1 (qz.2.2 k.1))⟩,
       Function.update qz.1.2 (rvec j).1 (qz.2.2 j))
    have hupd_meas : Measurable upd :=
      (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        (((measurable_update_snd (α := fun _ : ℕ ↦ Set.Ico (0 : ℝ) 1) n).comp
          ((measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
            (measurable_fst.comp measurable_snd))).prodMk (Measurable.of_eval fun (k : ι) ↦
          (measurable_fst.comp ((measurable_pi_apply k).comp
            (measurable_snd.comp
              (measurable_snd.comp (measurable_fst.comp measurable_fst))))).prodMk
          ((measurable_update_snd (α := fun _ : ℕ ↦ ℝ) (rvec k.1).1).comp
            ((measurable_snd.comp ((measurable_pi_apply k).comp
              (measurable_snd.comp
                (measurable_snd.comp (measurable_fst.comp measurable_fst))))).prodMk
              ((measurable_pi_apply k.1).comp (measurable_snd.comp measurable_snd))))))
        |>.prodMk ((measurable_update_snd (α := fun _ : ℕ ↦ ℝ) (rvec j).1).comp
          ((measurable_snd.comp measurable_fst).prodMk
            ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))))
    have hupd_pref : ∀ q z, idxR q = rvec →
        ∀ t ≤ n, emulPrefix hm P j (upd (q, z)).1 (upd (q, z)).2 t =
          emulPrefix hm P j q.1 q.2 t := by
      intro q z hq t ht; induction t with
      | zero => rfl
      | succ t ih =>
        dsimp [emulPrefix]; rw [ih (Nat.le_of_lt ht)]
        set h_t := emulPrefix hm P j q.1 q.2 t
        have hact : emulAction hm P t h_t (upd (q, z)).1.2.1 = emulAction hm P t h_t q.1.2.1 := by
          dsimp [emulAction, upd]; rw [Function.update_of_ne (by omega)]
        rw [hact]; set k_t := emulAction hm P t h_t q.1.2.1
        have hlt : histCount h_t k_t < (rvec k_t).1 := by
          have hstep : histCount (emulPrefix hm P j q.1 q.2 (t + 1)) k_t =
              histCount h_t k_t + 1 := by
            dsimp [emulPrefix]; rw [histCount_snocPrefix, ite_eq_left rfl]
          have hmono := histCount_emulPrefix_mono hm P j q ht k_t
          have hr : (rvec k_t).1 = histCount (emulPrefix hm P j q.1 q.2 n) k_t :=
            congrArg (fun g : Fin m → Fin (n + 1) ↦ (g k_t).1) hq.symm
          omega
        have hobs : emulObs j (upd (q, z)).1.2.2 (upd (q, z)).2 h_t k_t =
            emulObs j q.1.2.2 q.2 h_t k_t := by
          dsimp [emulObs, upd]; by_cases hkj : k_t = j
          · rw [hkj] at hlt
            simp only [dite_eq_left hkj]; exact Function.update_of_ne hlt.ne _ _
          · simp only [dite_eq_right hkj]; exact Function.update_of_ne hlt.ne _ _
        rw [hobs]
    have hupd_idx : ∀ q z, idxR (upd (q, z)) = rvec ↔ idxR q = rvec := fun q z ↦
      ⟨fun hqz ↦ by
        let z₀ : Set.Ico (0 : ℝ) 1 × (Fin m → ℝ) :=
          (q.1.2.1 n, fun k ↦ if hk : k = j then q.2 (rvec j).1 else (q.1.2.2 ⟨k, hk⟩).2 (rvec k).1)
        have h0 := hupd_pref (upd (q, z)) z₀ hqz n le_rfl
        have hid : upd (upd (q, z), z₀) = q := by
          ext1
          · ext1
            · rfl
            · ext1
              · funext t; by_cases ht : t = n <;> simp [upd, z₀, ht]
              · funext ⟨k, hk⟩; ext1
                · rfl
                · funext t; by_cases ht : t = (rvec k).1 <;> simp [upd, z₀, hk, ht]
          · funext t; by_cases ht : t = (rvec j).1 <;> simp [upd, z₀, ht]
        have h0' : emulPrefix hm P j q.1 q.2 n =
            emulPrefix hm P j (upd (q, z)).1 (upd (q, z)).2 n :=
          (congrArg (fun x : EmulRand P j × (ℕ → ℝ) ↦ emulPrefix hm P j x.1 x.2 n)
            hid.symm).trans h0
        ext k; dsimp only [idxR]; rw [h0']
        exact congrArg (fun g : Fin m → Fin (n + 1) ↦ (g k).1) hqz,
       fun hq ↦ by
        have h0' := hupd_pref q z hq n le_rfl
        ext k; dsimp only [idxR]; rw [h0']
        exact congrArg (fun g : Fin m → Fin (n + 1) ↦ (g k).1) hq⟩
    have hμ_upd : (μ_σ.prod η).map upd = μ_σ := map_emul_upd P j τ b rvec
    nth_rw 1 [← hμ_upd]
    rw [lintegral_map (f := (idxR ⁻¹' {rvec}).indicator lhsFn)
      ((hf.comp hstep_meas).indicator (hidxR (measurableSet_singleton rvec))) hupd_meas]
    let oneFn : EmulRand P j × (ℕ → ℝ) → ℝ≥0∞ := fun _ ↦ 1
    let g_prod : (EmulRand P j × (ℕ → ℝ)) × (Set.Ico (0 : ℝ) 1 × (Fin m → ℝ)) → ℝ≥0∞ :=
      fun qz ↦ (idxR ⁻¹' {rvec}).indicator oneFn qz.1 *
        f (emulPrefix hm P j qz.1.1 qz.1.2 n,
          ULift.up ((P.samplingRule n (emulPrefix hm P j qz.1.1 qz.1.2 n)).countableSampler
              (finEmb m) qz.2.1,
            qz.2.2 ((P.samplingRule n (emulPrefix hm P j qz.1.1 qz.1.2 n)).countableSampler
              (finEmb m) qz.2.1)))
    have hpt : (fun qz : (EmulRand P j × (ℕ → ℝ)) × (Set.Ico (0 : ℝ) 1 × (Fin m → ℝ)) ↦
        (idxR ⁻¹' {rvec}).indicator lhsFn (upd qz)) = g_prod := by
      ext ⟨q, ⟨u', yvec⟩⟩; by_cases hq : idxR q = rvec
      · have hqz : idxR (upd (q, (u', yvec))) = rvec := (hupd_idx q (u', yvec)).mpr hq
        have hpref := hupd_pref q (u', yvec) hq n le_rfl
        dsimp [g_prod, oneFn]; rw [Set.indicator_of_mem hqz, Set.indicator_of_mem hq, one_mul]
        dsimp only [lhsFn, emulPrefix]
        rw [snocPrefix_def]; dsimp only
        rw [dite_eq_right (Nat.not_succ_le_self n), hpref]
        set h := emulPrefix hm P j q.1 q.2 n
        set k := (P.samplingRule n h).countableSampler (finEmb m) u'
        have hk_act : emulAction hm P n h (upd (q, (u', yvec))).1.2.1 = k := by
          simp [emulAction, upd, k]
        have hrk : (rvec k).1 = histCount h k := by rw [← hq]
        have hobs_val : emulObs j (upd (q, (u', yvec))).1.2.2 (upd (q, (u', yvec))).2 h k =
            yvec k := by
          dsimp [emulObs, upd]
          by_cases hkj : k = j
          · rw [hkj] at hrk
            simp only [hkj, dite_true, hrk, Function.update_self]
          · simp only [dite_eq_right hkj, ← hrk, Function.update_self]
        congr 2; ext1; exact Prod.ext hk_act (hk_act ▸ hobs_val)
      · dsimp [g_prod]; rw [Set.indicator_of_notMem (fun h ↦ hq ((hupd_idx q (u', yvec)).mp h)),
          Set.indicator_of_notMem hq, zero_mul]
    have hg_prod_meas : Measurable g_prod := by
      have hsamp :
          Measurable (fun qz : (EmulRand P j × (ℕ → ℝ)) × (Set.Ico (0 : ℝ) 1 × (Fin m → ℝ)) ↦
            (P.samplingRule n (emulPrefix hm P j qz.1.1 qz.1.2 n)).countableSampler
              (finEmb m) qz.2.1) :=
        (Measure.measurable_countableSampler_family (finEmb m) (P.samplingRule n)
          (P.samplingRule n).measurable).comp
          (((measurable_emulPrefix hm P j n).comp measurable_fst).prodMk
            (measurable_fst.comp measurable_snd))
      have hyval_eq :
          (fun qz : (EmulRand P j × (ℕ → ℝ)) × (Set.Ico (0 : ℝ) 1 × (Fin m → ℝ)) ↦
            qz.2.2 ((P.samplingRule n (emulPrefix hm P j qz.1.1 qz.1.2 n)).countableSampler
              (finEmb m) qz.2.1)) =
          fun qz ↦ ∑ k : Fin m,
            if (P.samplingRule n (emulPrefix hm P j qz.1.1 qz.1.2 n)).countableSampler
                (finEmb m) qz.2.1 = k then qz.2.2 k else 0 :=
        funext fun qz ↦
          ((Finset.sum_ite_eq Finset.univ
            ((P.samplingRule n (emulPrefix hm P j qz.1.1 qz.1.2 n)).countableSampler
              (finEmb m) qz.2.1)
            (fun k ↦ qz.2.2 k)).trans (ite_eq_left (Finset.mem_univ _))).symm
      have hyval :
          Measurable (fun qz : (EmulRand P j × (ℕ → ℝ)) × (Set.Ico (0 : ℝ) 1 × (Fin m → ℝ)) ↦
            qz.2.2 ((P.samplingRule n (emulPrefix hm P j qz.1.1 qz.1.2 n)).countableSampler
              (finEmb m) qz.2.1)) :=
        hyval_eq ▸ Finset.measurable_sum Finset.univ fun k _ ↦
          Measurable.ite (hsamp (measurableSet_singleton k))
            ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)) measurable_const
      exact
        ((Measurable.indicator measurable_const (hidxR (measurableSet_singleton rvec))).comp
            measurable_fst).mul
          (hf.comp (((measurable_emulPrefix hm P j n).comp measurable_fst).prodMk
            (measurable_up.comp (hsamp.prodMk hyval))))
    rw [hpt, MeasureTheory.lintegral_prod _ hg_prod_meas.aemeasurable]
    refine lintegral_congr fun q ↦ ?_; by_cases hq : idxR q = rvec
    · dsimp [g_prod, oneFn]
      rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq]; simp_rw [one_mul]
      set h := emulPrefix hm P j q.1 q.2 n
      have hfz : Measurable (fun z : Set.Ico (0 : ℝ) 1 × (Fin m → ℝ) ↦
          f (h, ULift.up ((P.samplingRule n h).countableSampler (finEmb m) z.1,
            z.2 ((P.samplingRule n h).countableSampler (finEmb m) z.1)))) := by
        have hs1 : Measurable (fun z : Set.Ico (0 : ℝ) 1 × (Fin m → ℝ) ↦
            (P.samplingRule n h).countableSampler (finEmb m) z.1) :=
          (Measure.measurable_countableSampler (P.samplingRule n h) (finEmb m)).comp measurable_fst
        have hy1_eq : (fun z : Set.Ico (0 : ℝ) 1 × (Fin m → ℝ) ↦
            z.2 ((P.samplingRule n h).countableSampler (finEmb m) z.1)) =
            fun z ↦ ∑ k : Fin m, if (P.samplingRule n h).countableSampler (finEmb m) z.1 = k
              then z.2 k else 0 :=
          funext fun z ↦
            ((Finset.sum_ite_eq Finset.univ
              ((P.samplingRule n h).countableSampler (finEmb m) z.1)
              (fun k ↦ z.2 k)).trans (ite_eq_left (Finset.mem_univ _))).symm
        have hy1 : Measurable (fun z : Set.Ico (0 : ℝ) 1 × (Fin m → ℝ) ↦
            z.2 ((P.samplingRule n h).countableSampler (finEmb m) z.1)) :=
          hy1_eq ▸ Finset.measurable_sum Finset.univ fun k _ ↦
            Measurable.ite (hs1 (measurableSet_singleton k))
              ((measurable_pi_apply k).comp measurable_snd) measurable_const
        exact hf.comp (measurable_const.prodMk (measurable_up.comp (hs1.prodMk hy1)))
      rw [MeasureTheory.lintegral_prod _ hfz.aemeasurable]
      have hinner : ∀ u' : Set.Ico (0 : ℝ) 1,
          (∫⁻ yvec : Fin m → ℝ, f (h, ULift.up ((P.samplingRule n h).countableSampler (finEmb m) u',
              yvec ((P.samplingRule n h).countableSampler (finEmb m) u')))
            ∂(Measure.pi fun k : Fin m ↦ gaussianStep Δ (σ k))) =
          ∫⁻ y : ℝ, f (h, ULift.up ((P.samplingRule n h).countableSampler (finEmb m) u', y))
            ∂(gaussianStep Δ (σ ((P.samplingRule n h).countableSampler (finEmb m) u'))) := fun u' ↦
        (measurePreserving_eval (fun i : Fin m ↦ gaussianStep Δ (σ i))
          ((P.samplingRule n h).countableSampler (finEmb m) u')).lintegral_comp
          (hf.comp (measurable_const.prodMk
            (measurable_up.comp (measurable_const.prodMk measurable_id))))
      rw [lintegral_congr hinner]
      let G : Fin m → ℝ≥0∞ := fun k ↦ ∫⁻ y : ℝ, f (h, ULift.up (k, y)) ∂(gaussianStep Δ (σ k))
      have hG_meas : Measurable G := fun _ _ ↦ MeasurableSpace.measurableSet_top
      change ∫⁻ u' : Set.Ico (0 : ℝ) 1,
        G ((P.samplingRule n h).countableSampler (finEmb m) u') ∂unitIco = _
      dsimp only [κn, unitIco]
      rw [← lintegral_map hG_meas
            (Measure.measurable_countableSampler (P.samplingRule n h) (finEmb m)),
        Measure.map_countableSampler (P.samplingRule n h) (finEmb m)]
      dsimp only [G]
      exact (lintegral_multiCoordStepKernel P.samplingRule Δ σ n h
        (hf.comp (measurable_const.prodMk measurable_id))).symm
    · dsimp [g_prod]
      rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
      simp_rw [zero_mul]; rw [lintegral_zero]

private lemma lintegral_emulTraj_eq_sum {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (P : MultiCoordSeqProc.{0} m Δ) (j : Fin m) (b : Bool)
    (F : (Π n, MultiCoordStep P.Ξ m n) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F (emulTraj hm P j z.1 z.2) ∂(oneCoordMeasure (EmulRand P j) (emulInitMeasure P j) Δ b) =
      ((2 : ℝ≥0∞) ^ (m - 1))⁻¹ * ∑ τ : { k : Fin m // k ≠ j } → Bool,
        ∫⁻ ω, F ω ∂(P.measure (insertCoord j b τ)) := by
  rw [lintegral_oneCoordMeasure_emulInit P j b
    (fun z ↦ F (emulTraj hm P j z.1 z.2)) (hF.comp (measurable_emulTraj hm P j))]
  congr 1; refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← map_emulTraj_cond hm P j τ b, ← lintegral_map (f := F) hF (measurable_emulTraj hm P j)]

/-- One-coordinate sequential test emulating coordinate `j` of an `m`-coordinate procedure `P` by
drawing independent uniform randomizers and symmetric prior streams on the `m - 1` auxiliary
coordinates. -/
noncomputable def emulatedOneCoordTest {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (P : MultiCoordSeqProc.{0} m Δ) (j : Fin m) : OneCoordSeqTest.{0} Δ where
  Ξ := EmulRand P j; ρ := emulInitMeasure P j; stoppingTime := emulStoppingTime hm P j
  isStoppingTime := isStoppingTime_emulStoppingTime hm P j; decision := emulDecision hm P j
  measurable_decision := measurable_emulDecision hm P j

/-- If `P` is uniformly `α`-correct, then for every coordinate `j : Fin m`, the emulated
one-coordinate test `emulatedOneCoordTest hm P j` is `α`-correct. -/
theorem emulatedOneCoordTest_isAlphaCorrect {m : ℕ} (hm : 1 ≤ m) {α Δ : ℝ}
    {P : MultiCoordSeqProc.{0} m Δ} (hP : P.IsUniformAlphaCorrect α) (j : Fin m) :
    (emulatedOneCoordTest hm P j).IsAlphaCorrect α := by
  rw [OneCoordSeqTest.isAlphaCorrect_iff_forall]; intro b
  let B : Set (Π n, MultiCoordStep P.Ξ m n) := {ω | P.decodedSign j ω ≠ b}
  have hB : MeasurableSet B := (P.measurable_decodedSign j) (measurableSet_singleton b).compl
  change (oneCoordMeasure (EmulRand P j) (emulInitMeasure P j) Δ b)
    ((fun z : EmulRand P j × (ℕ → ℝ) ↦ emulTraj hm P j z.1 z.2) ⁻¹' B) ≤ ENNReal.ofReal α
  rw [← lintegral_indicator_one ((measurable_emulTraj hm P j) hB),
    show ((fun z : EmulRand P j × (ℕ → ℝ) ↦ emulTraj hm P j z.1 z.2) ⁻¹' B).indicator
        (1 : EmulRand P j × (ℕ → ℝ) → ℝ≥0∞) =
      fun z ↦ B.indicator 1 (emulTraj hm P j z.1 z.2) from rfl,
    lintegral_emulTraj_eq_sum hm P j b (B.indicator 1) (measurable_one.indicator hB)]
  calc ((2 : ℝ≥0∞) ^ (m - 1))⁻¹ * ∑ τ : { k : Fin m // k ≠ j } → Bool,
        ∫⁻ ω, B.indicator 1 ω ∂(P.measure (insertCoord j b τ))
      = ((2 : ℝ≥0∞) ^ (m - 1))⁻¹ * ∑ τ : { k : Fin m // k ≠ j } → Bool,
          P.measure (insertCoord j b τ) {ω | P.decodedSign j ω ≠ insertCoord j b τ j} := by
        congr 1; refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [lintegral_indicator_one hB]; simp [B, insertCoord]
    _ ≤ ((2 : ℝ≥0∞) ^ (m - 1))⁻¹ * ∑ _τ : { k : Fin m // k ≠ j } → Bool, ENNReal.ofReal α := by
        gcongr; exact hP j (insertCoord j b _)
    _ = ENNReal.ofReal α := by
        have hcard : Fintype.card ({ k : Fin m // k ≠ j } → Bool) = 2 ^ (m - 1) := by
          simp [Fintype.card_subtype_compl]
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
          ← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero _ two_ne_zero)
            (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]

/-- The symmetric average sample size of `emulatedOneCoordTest hm P j` equals the symmetric
average number of samples drawn by `P` from coordinate `j`, and summing over all `j : Fin m`
recovers `P.symAvgSampleSize`. -/
theorem emulatedOneCoordTest_symAvgSampleSize {m : ℕ} (hm : 1 ≤ m) {Δ : ℝ}
    (P : MultiCoordSeqProc.{0} m Δ) :
    (∀ j : Fin m, (emulatedOneCoordTest hm P j).symAvgSampleSize =
      (∑ σ : Fin m → Bool, P.expectedCoordSamples j σ) / (2 ^ m : ℝ≥0∞)) ∧
    ∑ j : Fin m, (emulatedOneCoordTest hm P j).symAvgSampleSize = P.symAvgSampleSize := by
  have hj : ∀ j : Fin m, (emulatedOneCoordTest hm P j).symAvgSampleSize =
      (∑ σ : Fin m → Bool, P.expectedCoordSamples j σ) / (2 ^ m : ℝ≥0∞) := by
    intro j
    have hexp : ∀ b : Bool, (emulatedOneCoordTest hm P j).expectedSampleSize b =
        ((2 : ℝ≥0∞) ^ (m - 1))⁻¹ * ∑ τ : { k : Fin m // k ≠ j } → Bool,
          P.expectedCoordSamples j (insertCoord j b τ) := fun b ↦
      lintegral_emulTraj_eq_sum hm P j b
        (fun ω ↦ ENat.toENNReal (coordSampleCount j P.stoppingTime ω))
        (measurable_toENNReal_coordSampleCount j P.isStoppingTime)
    rw [OneCoordSeqTest.symAvgSampleSize_def, hexp true, hexp false, ← mul_add]
    let eIns : Bool × ({ k : Fin m // k ≠ j } → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun p ↦ insertCoord j p.1 p.2, invFun := fun σ ↦ (σ j, fun k ↦ σ k.1)
        left_inv := fun ⟨b, τ⟩ ↦ Prod.ext (by simp [insertCoord])
          (funext fun ⟨k, hk⟩ ↦ by simp [insertCoord, hk])
        right_inv := fun σ ↦ funext fun k ↦ by
          by_cases hk : k = j <;> [(subst hk; simp [insertCoord]); simp [insertCoord, hk]] }
    have hsum : (∑ τ : { k : Fin m // k ≠ j } → Bool,
          P.expectedCoordSamples j (insertCoord j true τ) +
        ∑ τ : { k : Fin m // k ≠ j } → Bool,
          P.expectedCoordSamples j (insertCoord j false τ)) =
        ∑ σ : Fin m → Bool, P.expectedCoordSamples j σ := by
      rw [← Fintype.sum_equiv eIns _ (fun σ ↦ P.expectedCoordSamples j σ) (fun _ ↦ rfl),
        Fintype.sum_prod_type, Fintype.sum_bool]; rfl
    rw [hsum]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Nat.succ_sub_one, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, pow_succ,
      ENNReal.mul_inv (Or.inl (pow_ne_zero n two_ne_zero))
        (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]; ring
  exact ⟨hj, by simp_rw [hj]; exact P.symAvgSampleSize_eq_sum_expectedCoordSamples.symm⟩

/-- Lower bound for post-sampling target specification: for every `m ≥ 1`,
`m * C_1(α, Δ) ≤ C_m^{post}(α, Δ)`. -/
theorem mul_le_postSampleComplexity {m : ℕ} (hm : 1 ≤ m) (α Δ : ℝ) :
    (m : ℝ≥0∞) * oneCoordSampleComplexity α Δ ≤ postSampleComplexity m α Δ := by
  refine le_postSampleComplexity fun P hP ↦ ?_
  calc (m : ℝ≥0∞) * oneCoordSampleComplexity α Δ
      = ∑ _j : Fin m, oneCoordSampleComplexity α Δ := by simp
    _ ≤ ∑ j : Fin m, (emulatedOneCoordTest hm P j).symAvgSampleSize :=
        Finset.sum_le_sum fun j _ ↦
          oneCoordSampleComplexity_le (emulatedOneCoordTest_isAlphaCorrect hm hP j)
    _ = P.symAvgSampleSize := (emulatedOneCoordTest_symAvgSampleSize hm P).2

/-- Exact linear scaling law for the minimax/symmetric post-sampling sample complexity: for every
`m ≥ 1`, `C_m^{post}(α, Δ) = m * C_1(α, Δ)`. -/
theorem postSampleComplexity_eq_mul {m : ℕ} (hm : 1 ≤ m) (α Δ : ℝ) :
    postSampleComplexity m α Δ = (m : ℝ≥0∞) * oneCoordSampleComplexity α Δ :=
  le_antisymm (postSampleComplexity_le_mul hm α Δ) (mul_le_postSampleComplexity hm α Δ)

/-- Real-valued linear sample price identity: for every `m ≥ 1`,
`C_m^{post}(α, Δ).toReal = m * C_1(α, Δ).toReal`. -/
theorem toReal_postSampleComplexity_eq_mul {m : ℕ} (hm : 1 ≤ m) (α Δ : ℝ) :
    (postSampleComplexity m α Δ).toReal = (m : ℝ) * (oneCoordSampleComplexity α Δ).toReal := by
  rw [postSampleComplexity_eq_mul hm, ENNReal.toReal_mul]; simp


end Papers.arxiv_2609_05286
