module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Disorder transfer for the
   critical SK overlap law", arXiv:2609.14273, https://arxiv.org/abs/2609.14273. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14273.ReplicaDerivatives

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Mixture Interpolation and Positive Comparison (Lemma 2)

Formalizes Section 2.2 and `\label{eq:mixture}` of Pei (`arXiv:2609.14273`), defining the
mixture law $\rho_s = (1 - s)\gamma + s\nu$, proving the exact edgewise derivative identity for
$F_s(A) = \mathbb{E}_{\rho_s} \langle A \rangle$, and establishing Lemma 2,
the exponential comparison $e^{-L_{r,b} s} F_0(A) \le F_s(A) \le e^{L_{r,b} s} F_0(A)$ for
nonnegative observables $A \ge 0$.

## Main declarations

* `Papers.arxiv_2609_14273.mixtureLaw`: mixture disorder law $\rho_s = (1 - s)\gamma + s\nu$.
* `Papers.arxiv_2609_14273.mixtureExpect`: mixture-interpolated expectation
  $F_s(A) = \mathbb{E}_{\rho_s} \langle A \rangle$.
* `Papers.arxiv_2609_14273.hasDerivAt_mixtureExpect`: derivative identity
  $F_s'(A) = \sum_e \mathbb{E}_{\rho_s}[\mathbb{E}_\nu g_e(X) - \mathbb{E}_\gamma g_e(G)]$.
* `Papers.arxiv_2609_14273.positive_comparison_mixture`: Lemma 2,
  exponential comparison along the mixture for $A \ge 0$.

## Source correspondence

* `sk-note.tex`:
  - `\label{eq:mixture}` (lines 220--236): `mixtureLaw`, `mixtureExpect`,
    `hasDerivAt_mixtureExpect`.
  - `\label{lem:positive}` (lines 269--295): `positive_comparison_mixture`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_14273

/-- Mixture disorder law $\rho_s = (1 - s)\gamma + s\nu$ for $s \in [0, 1]$. -/
noncomputable def mixtureLaw (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ν : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal (1 - s) • gaussianReal 0 1 + ENNReal.ofReal s • (ν : Measure ℝ),
    ⟨by
      simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hs1) hs0]
      ring_nf
      exact ENNReal.ofReal_one⟩⟩

lemma mixtureLaw_def (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ν : ProbabilityMeasure ℝ) :
    (mixtureLaw s hs0 hs1 ν : Measure ℝ) =
      ENNReal.ofReal (1 - s) • gaussianReal 0 1 + ENNReal.ofReal s • (ν : Measure ℝ) := rfl

/-- Mixture-interpolated expectation $F_s(A) = \mathbb{E}_{\rho_s} \langle A \rangle$. -/
noncomputable def mixtureExpect (N r : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ν : ProbabilityMeasure ℝ) (A : (Fin r → SpinConfig N) → ℝ) : ℝ :=
  ∫ J : Coupling N, replicaExpect N r J A
    ∂((iidDisorder N (mixtureLaw s hs0 hs1 ν) : ProbabilityMeasure (Coupling N)) :
      Measure (Coupling N))

lemma mixtureExpect_def (N r : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ν : ProbabilityMeasure ℝ) (A : (Fin r → SpinConfig N) → ℝ) :
    mixtureExpect N r s hs0 hs1 ν A =
      ∫ J : Coupling N, replicaExpect N r J A
        ∂((iidDisorder N (mixtureLaw s hs0 hs1 ν) : ProbabilityMeasure (Coupling N)) :
          Measure (Coupling N)) := rfl

theorem mixtureExpect_zero (N r : ℕ) (ν : ProbabilityMeasure ℝ)
    (A : (Fin r → SpinConfig N) → ℝ) :
    mixtureExpect N r 0 le_rfl zero_le_one ν A =
      ∫ J : Coupling N, replicaExpect N r J A
        ∂((gaussianDisorder N : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)) := by
  have hlaw : mixtureLaw 0 le_rfl zero_le_one ν = ⟨gaussianReal 0 1, inferInstance⟩ := by
    ext S
    simp [mixtureLaw_def]
  rw [mixtureExpect_def, hlaw, gaussianDisorder_def]

theorem mixtureExpect_one (N r : ℕ) (ν : ProbabilityMeasure ℝ)
    (A : (Fin r → SpinConfig N) → ℝ) :
    mixtureExpect N r 1 zero_le_one le_rfl ν A =
      ∫ J : Coupling N, replicaExpect N r J A
        ∂((iidDisorder N ν : ProbabilityMeasure (Coupling N)) : Measure (Coupling N)) := by
  have hlaw : mixtureLaw 1 zero_le_one le_rfl ν = ν := by
    ext S
    simp [mixtureLaw_def]
  rw [mixtureExpect_def, hlaw]

private theorem continuous_integral_param {α β : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] [MeasurableSpace β] {μ : Measure β} [IsFiniteMeasure μ]
    {f : α → β → ℝ} (hf_meas : ∀ a, AEStronglyMeasurable (f a) μ)
    (hf_cont : ∀ b, Continuous (fun a ↦ f a b))
    (C : ℝ) (hf_bound : ∀ a b, |f a b| ≤ C) :
    Continuous (fun a : α ↦ ∫ b : β, f a b ∂μ) :=
  MeasureTheory.continuous_of_dominated
    hf_meas
    (fun a ↦ ae_of_all _ fun b ↦ by simpa [Real.norm_eq_abs] using hf_bound a b)
    (integrable_const C)
    (ae_of_all _ hf_cont)

private def finSuccEquiv (n : ℕ) : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0

private theorem measurePreserving_finSuccEquiv (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (finSuccEquiv n) (Measure.pi fun _ : Fin (n + 1) ↦ μ)
      (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0

private theorem finSuccEquiv_symm_apply (n : ℕ) (p : ℝ × (Fin n → ℝ)) :
    (finSuccEquiv n).symm p = Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [finSuccEquiv, MeasurableEquiv.piFinSuccAbove]
  · intro j
    simp [finSuccEquiv, MeasurableEquiv.piFinSuccAbove]

private theorem continuous_finCons_pair {n : ℕ} :
    Continuous (fun p : ℝ × (Fin n → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) :=
  continuous_pi fun i ↦
    Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i

private theorem pi_mixture_fin_split (n : ℕ) (ν : ProbabilityMeasure ℝ)
    {g : (Fin (n + 1) → ℝ) → ℝ} (hg_cont : Continuous g) {C : ℝ}
    (hg_bound : ∀ x, |g x| ≤ C) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∫ x : Fin (n + 1) → ℝ, g x
      ∂(Measure.pi fun _ : Fin (n + 1) ↦ (mixtureLaw t ht0 ht1 ν : Measure ℝ))) =
    (1 - t) * (∫ x' : Fin n → ℝ, (∫ y : ℝ, g (Fin.cons (α := fun _ ↦ ℝ) y x') ∂gaussianReal 0 1)
      ∂(Measure.pi fun _ : Fin n ↦ (mixtureLaw t ht0 ht1 ν : Measure ℝ))) +
    t * (∫ x' : Fin n → ℝ, (∫ y : ℝ, g (Fin.cons (α := fun _ ↦ ℝ) y x') ∂(ν : Measure ℝ))
      ∂(Measure.pi fun _ : Fin n ↦ (mixtureLaw t ht0 ht1 ν : Measure ℝ))) := by
  let μ := (mixtureLaw t ht0 ht1 ν : Measure ℝ)
  let muProd := Measure.pi fun _ : Fin n ↦ μ
  change (∫ x : Fin (n + 1) → ℝ, g x ∂Measure.pi fun _ : Fin (n + 1) ↦ μ) = _
  rw [← (measurePreserving_finSuccEquiv n μ).symm.integral_comp' (g := g)]
  simp_rw [finSuccEquiv_symm_apply]
  have hint_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ g (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2))
      (μ.prod muProd) :=
    Integrable.of_bound (hg_cont.comp continuous_finCons_pair).aestronglyMeasurable
      C (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hg_bound _)
  rw [integral_prod _ hint_prod, integral_integral_swap hint_prod]
  let G_gamma : (Fin n → ℝ) → ℝ :=
    fun x' ↦ ∫ y : ℝ, g (Fin.cons (α := fun _ ↦ ℝ) y x') ∂gaussianReal 0 1
  let G_nu : (Fin n → ℝ) → ℝ :=
    fun x' ↦ ∫ y : ℝ, g (Fin.cons (α := fun _ ↦ ℝ) y x') ∂(ν : Measure ℝ)
  have hcons_cont : ∀ y : ℝ, Continuous (fun x' : Fin n → ℝ ↦ g (Fin.cons (α := fun _ ↦ ℝ) y x')) :=
    fun y ↦ hg_cont.comp (continuous_finCons_pair.comp (continuous_const.prodMk continuous_id))
  have hcons_meas : ∀ x' : Fin n → ℝ,
      Continuous (fun y : ℝ ↦ g (Fin.cons (α := fun _ ↦ ℝ) y x')) :=
    fun x' ↦ hg_cont.comp (continuous_finCons_pair.comp (continuous_id.prodMk continuous_const))
  have hG_gamma_cont : Continuous G_gamma :=
    continuous_integral_param (fun x' ↦ (hcons_meas x').aestronglyMeasurable) hcons_cont C
      fun _ _ ↦ hg_bound _
  have hG_nu_cont : Continuous G_nu :=
    continuous_integral_param (fun x' ↦ (hcons_meas x').aestronglyMeasurable) hcons_cont C
      fun _ _ ↦ hg_bound _
  have hG_gamma_bound : ∀ x', |G_gamma x'| ≤ C := fun x' ↦ by
    calc |G_gamma x'|
          ≤ ∫ y : ℝ, |g (Fin.cons (α := fun _ ↦ ℝ) y x')| ∂gaussianReal 0 1 :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, C ∂gaussianReal 0 1 :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const C)
            (ae_of_all _ fun y ↦ hg_bound _)
      _ = C := by simp
  have hG_nu_bound : ∀ x', |G_nu x'| ≤ C := fun x' ↦ by
    calc |G_nu x'|
          ≤ ∫ y : ℝ, |g (Fin.cons (α := fun _ ↦ ℝ) y x')| ∂(ν : Measure ℝ) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, C ∂(ν : Measure ℝ) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const C)
            (ae_of_all _ fun y ↦ hg_bound _)
      _ = C := by simp
  have hmeas : ∀ x' : Fin n → ℝ,
      (∫ y : ℝ, g (Fin.cons (α := fun _ ↦ ℝ) y x') ∂μ) = (1 - t) * G_gamma x' + t * G_nu x' :=
    fun x' ↦ by
      dsimp only [μ]
      rw [mixtureLaw_def]
      have h1 : Integrable (fun y : ℝ ↦ g (Fin.cons (α := fun _ ↦ ℝ) y x'))
          (ENNReal.ofReal (1 - t) • gaussianReal 0 1) :=
        Integrable.smul_measure
          (Integrable.of_bound (hcons_meas x').aestronglyMeasurable C
            (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hg_bound _))
          ENNReal.ofReal_ne_top
      have h2 : Integrable (fun y : ℝ ↦ g (Fin.cons (α := fun _ ↦ ℝ) y x'))
          (ENNReal.ofReal t • (ν : Measure ℝ)) :=
        Integrable.smul_measure
          (Integrable.of_bound (hcons_meas x').aestronglyMeasurable C
            (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hg_bound _))
          ENNReal.ofReal_ne_top
      rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), ENNReal.toReal_ofReal ht0,
        smul_eq_mul, smul_eq_mul]
  refine (integral_congr_ae (ae_of_all _ hmeas)).trans ?_
  rw [integral_add
    ((Integrable.of_bound hG_gamma_cont.aestronglyMeasurable C
      (ae_of_all _ fun x' ↦ by simpa [Real.norm_eq_abs] using hG_gamma_bound x')).const_mul _)
    ((Integrable.of_bound hG_nu_cont.aestronglyMeasurable C
      (ae_of_all _ fun x' ↦ by simpa [Real.norm_eq_abs] using hG_nu_bound x')).const_mul _),
    integral_const_mul, integral_const_mul]

private theorem hasDerivAt_pi_mixture_fin (n : ℕ) (ν : ProbabilityMeasure ℝ)
    {g : (Fin n → ℝ) → ℝ} (hg_cont : Continuous g) (hg_bound : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun t : ℝ ↦
        if ht : t ∈ Set.Icc (0 : ℝ) 1 then
          ∫ x : Fin n → ℝ, g x
            ∂(Measure.pi fun _ : Fin n ↦ (mixtureLaw t ht.1 ht.2 ν : Measure ℝ))
        else 0)
      (∑ i : Fin n,
        ∫ x : Fin n → ℝ,
          ((∫ y : ℝ, g (Function.update x i y) ∂(ν : Measure ℝ)) -
            (∫ y : ℝ, g (Function.update x i y) ∂gaussianReal 0 1))
          ∂(Measure.pi fun _ : Fin n ↦ (mixtureLaw s hs.1.le hs.2.le ν : Measure ℝ)))
      s := by
  induction n with
  | zero =>
    have heq : ∀ᶠ t in 𝓝 s,
        (if ht : t ∈ Set.Icc (0 : ℝ) 1 then
          ∫ x : Fin 0 → ℝ, g x
            ∂(Measure.pi fun _ : Fin 0 ↦ (mixtureLaw t ht.1 ht.2 ν : Measure ℝ))
        else 0) = g default := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      simp only [dite_eq_left ht']
      have huniq : ∀ x : Fin 0 → ℝ, g x = g default := fun x ↦ by
        congr 1; ext i; exact Fin.elim0 i
      simp_rw [huniq]
      simp
    simpa using (hasDerivAt_const s (g default)).congr_of_eventuallyEq heq
  | succ n ih =>
    rcases hg_bound with ⟨C, hC⟩
    let G_gamma : (Fin n → ℝ) → ℝ :=
      fun x' ↦ ∫ y : ℝ, g (Fin.cons (α := fun _ ↦ ℝ) y x') ∂gaussianReal 0 1
    let G_nu : (Fin n → ℝ) → ℝ :=
      fun x' ↦ ∫ y : ℝ, g (Fin.cons (α := fun _ ↦ ℝ) y x') ∂(ν : Measure ℝ)
    have hcons_cont : ∀ y : ℝ,
        Continuous (fun x' : Fin n → ℝ ↦ g (Fin.cons (α := fun _ ↦ ℝ) y x')) :=
      fun y ↦ hg_cont.comp (continuous_finCons_pair.comp (continuous_const.prodMk continuous_id))
    have hcons_meas : ∀ x' : Fin n → ℝ,
        Continuous (fun y : ℝ ↦ g (Fin.cons (α := fun _ ↦ ℝ) y x')) :=
      fun x' ↦ hg_cont.comp (continuous_finCons_pair.comp (continuous_id.prodMk continuous_const))
    have hG_gamma_cont : Continuous G_gamma :=
      continuous_integral_param (fun x' ↦ (hcons_meas x').aestronglyMeasurable) hcons_cont C
        fun _ _ ↦ hC _
    have hG_nu_cont : Continuous G_nu :=
      continuous_integral_param (fun x' ↦ (hcons_meas x').aestronglyMeasurable) hcons_cont C
        fun _ _ ↦ hC _
    have hG_gamma_bound : ∃ C', ∀ x', |G_gamma x'| ≤ C' := ⟨C, fun x' ↦ by
      calc |G_gamma x'|
            ≤ ∫ y : ℝ, |g (Fin.cons (α := fun _ ↦ ℝ) y x')| ∂gaussianReal 0 1 :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _ : ℝ, C ∂gaussianReal 0 1 :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const C)
              (ae_of_all _ fun y ↦ hC _)
        _ = C := by simp⟩
    have hG_nu_bound : ∃ C', ∀ x', |G_nu x'| ≤ C' := ⟨C, fun x' ↦ by
      calc |G_nu x'|
            ≤ ∫ y : ℝ, |g (Fin.cons (α := fun _ ↦ ℝ) y x')| ∂(ν : Measure ℝ) :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _ : ℝ, C ∂(ν : Measure ℝ) :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const C)
              (ae_of_all _ fun y ↦ hC _)
        _ = C := by simp⟩
    let F_gamma : ℝ → ℝ := fun t ↦
      if ht : t ∈ Set.Icc (0 : ℝ) 1 then
        ∫ x' : Fin n → ℝ, G_gamma x'
          ∂(Measure.pi fun _ : Fin n ↦ (mixtureLaw t ht.1 ht.2 ν : Measure ℝ))
      else 0
    let F_nu : ℝ → ℝ := fun t ↦
      if ht : t ∈ Set.Icc (0 : ℝ) 1 then
        ∫ x' : Fin n → ℝ, G_nu x'
          ∂(Measure.pi fun _ : Fin n ↦ (mixtureLaw t ht.1 ht.2 ν : Measure ℝ))
      else 0
    have hd_gamma := ih hG_gamma_cont hG_gamma_bound
    have hd_nu := ih hG_nu_cont hG_nu_bound
    have hcomb : HasDerivAt (fun t : ℝ ↦ (1 - t) * F_gamma t + t * F_nu t)
        ((-1) * F_gamma s + (1 - s) * _ + (1 * F_nu s + s * _)) s :=
      (((hasDerivAt_id s).const_sub 1).mul hd_gamma).add ((hasDerivAt_id s).mul hd_nu)
    have hev : (fun t : ℝ ↦
        if ht : t ∈ Set.Icc (0 : ℝ) 1 then
          ∫ x : Fin (n + 1) → ℝ, g x
            ∂(Measure.pi fun _ : Fin (n + 1) ↦ (mixtureLaw t ht.1 ht.2 ν : Measure ℝ))
        else 0) =ᶠ[𝓝 s] fun t : ℝ ↦ (1 - t) * F_gamma t + t * F_nu t := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      simp only [F_gamma, F_nu, dite_eq_left ht']
      exact pi_mixture_fin_split n ν hg_cont hC ht'.1 ht'.2
    refine (hcomb.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [Fin.sum_univ_succ]
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    let μ := (mixtureLaw s hs.1.le hs.2.le ν : Measure ℝ)
    let muProd := Measure.pi fun _ : Fin n ↦ μ
    have h0 :
        (∫ x : Fin (n + 1) → ℝ,
          ((∫ y : ℝ, g (Function.update x 0 y) ∂(ν : Measure ℝ)) -
            (∫ y : ℝ, g (Function.update x 0 y) ∂gaussianReal 0 1))
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ)) =
        F_nu s - F_gamma s := by
      rw [← (measurePreserving_finSuccEquiv n μ).symm.integral_comp'
        (g := fun x : Fin (n + 1) → ℝ ↦
          (∫ y : ℝ, g (Function.update x 0 y) ∂(ν : Measure ℝ)) -
            (∫ y : ℝ, g (Function.update x 0 y) ∂gaussianReal 0 1))]
      simp_rw [finSuccEquiv_symm_apply]
      have hupd0 : ∀ (p : ℝ × (Fin n → ℝ)) (y : ℝ),
          Function.update (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) 0 y =
            Fin.cons (α := fun _ ↦ ℝ) y p.2 := fun p y ↦ by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      simp_rw [hupd0]
      have hint_p : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ G_nu p.2 - G_gamma p.2) (μ.prod muProd) :=
        Integrable.of_bound
          ((hG_nu_cont.sub hG_gamma_cont).comp continuous_snd).aestronglyMeasurable
          (hG_nu_bound.choose + hG_gamma_bound.choose) (ae_of_all _ fun p ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_sub _ _).trans (add_le_add (hG_nu_bound.choose_spec p.2)
              (hG_gamma_bound.choose_spec p.2)))
      rw [integral_prod _ hint_p]
      simp only [integral_const, probReal_univ, one_smul]
      rw [integral_sub
        (Integrable.of_bound hG_nu_cont.aestronglyMeasurable hG_nu_bound.choose
          (ae_of_all _ fun x' ↦ by simpa [Real.norm_eq_abs] using hG_nu_bound.choose_spec x'))
        (Integrable.of_bound hG_gamma_cont.aestronglyMeasurable hG_gamma_bound.choose
          (ae_of_all _ fun x' ↦ by simpa [Real.norm_eq_abs] using hG_gamma_bound.choose_spec x'))]
      dsimp only [F_nu, F_gamma]
      rw [dite_eq_left hs', dite_eq_left hs']
    have hsucc : ∀ i : Fin n,
        (∫ x : Fin (n + 1) → ℝ,
          ((∫ y : ℝ, g (Function.update x i.succ y) ∂(ν : Measure ℝ)) -
            (∫ y : ℝ, g (Function.update x i.succ y) ∂gaussianReal 0 1))
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ)) =
        (1 - s) * (∫ x' : Fin n → ℝ,
          ((∫ y : ℝ, G_gamma (Function.update x' i y) ∂(ν : Measure ℝ)) -
            (∫ y : ℝ, G_gamma (Function.update x' i y) ∂gaussianReal 0 1)) ∂muProd) +
        s * (∫ x' : Fin n → ℝ,
          ((∫ y : ℝ, G_nu (Function.update x' i y) ∂(ν : Measure ℝ)) -
            (∫ y : ℝ, G_nu (Function.update x' i y) ∂gaussianReal 0 1)) ∂muProd) := fun i ↦ by
      let H : (Fin (n + 1) → ℝ) → ℝ := fun x ↦
        (∫ y : ℝ, g (Function.update x i.succ y) ∂(ν : Measure ℝ)) -
          (∫ y : ℝ, g (Function.update x i.succ y) ∂gaussianReal 0 1)
      have hH_cont : Continuous H :=
        (continuous_integral_param
          (fun x ↦
            (hg_cont.comp (continuous_const.update i.succ continuous_id)).aestronglyMeasurable)
          (fun y ↦ hg_cont.comp (continuous_id.update i.succ continuous_const))
          C fun _ _ ↦ hC _).sub
        (continuous_integral_param
          (fun x ↦
            (hg_cont.comp (continuous_const.update i.succ continuous_id)).aestronglyMeasurable)
          (fun y ↦ hg_cont.comp (continuous_id.update i.succ continuous_const))
          C fun _ _ ↦ hC _)
      have hH_bound : ∀ x, |H x| ≤ C + C := fun x ↦ by
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · calc |∫ y : ℝ, g (Function.update x i.succ y) ∂(ν : Measure ℝ)|
              ≤ ∫ y : ℝ, |g (Function.update x i.succ y)| ∂(ν : Measure ℝ) :=
                abs_integral_le_integral_abs
            _ ≤ ∫ _ : ℝ, C ∂(ν : Measure ℝ) :=
                integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const C)
                  (ae_of_all _ fun _ ↦ hC _)
            _ = C := by simp
        · calc |∫ y : ℝ, g (Function.update x i.succ y) ∂gaussianReal 0 1|
              ≤ ∫ y : ℝ, |g (Function.update x i.succ y)| ∂gaussianReal 0 1 :=
                abs_integral_le_integral_abs
            _ ≤ ∫ _ : ℝ, C ∂gaussianReal 0 1 :=
                integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const C)
                  (ae_of_all _ fun _ ↦ hC _)
            _ = C := by simp
      rw [pi_mixture_fin_split n ν hH_cont hH_bound hs.1.le hs.2.le]
      have hupdi : ∀ (z : ℝ) (x' : Fin n → ℝ) (y : ℝ),
          Function.update (Fin.cons (α := fun _ ↦ ℝ) z x') i.succ y =
            Fin.cons (α := fun _ ↦ ℝ) z (Function.update x' i y) :=
        fun z x' y ↦ by
          ext j
          refine Fin.cases ?_ ?_ j
          · rfl
          · intro k
            by_cases hk : k = i
            · subst hk; simp
            · simp [hk]
      have hswap_gen : ∀ x' : Fin n → ℝ,
          Continuous (fun zy : ℝ × ℝ ↦
            g (Fin.cons (α := fun _ ↦ ℝ) zy.1 (Function.update x' i zy.2))) :=
        fun x' ↦ hg_cont.comp (continuous_finCons_pair.comp
          (continuous_fst.prodMk (continuous_const.update i continuous_snd)))
      have hG_gamma_eq : ∀ x' : Fin n → ℝ,
          (∫ z : ℝ, H (Fin.cons (α := fun _ ↦ ℝ) z x') ∂gaussianReal 0 1) =
          (∫ y : ℝ, G_gamma (Function.update x' i y) ∂(ν : Measure ℝ)) -
            (∫ y : ℝ, G_gamma (Function.update x' i y) ∂gaussianReal 0 1) := fun x' ↦ by
        dsimp only [H, G_gamma]
        simp_rw [hupdi]
        have hi1 : Integrable (fun z : ℝ ↦
            ∫ y : ℝ, g (Fin.cons (α := fun _ ↦ ℝ) z (Function.update x' i y)) ∂(ν : Measure ℝ))
            (gaussianReal 0 1) :=
          Integrable.of_bound
            (continuous_integral_param
              (fun z ↦ ((hswap_gen x').comp
                (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
              (fun y ↦ (hswap_gen x').comp (continuous_id.prodMk continuous_const))
              C fun _ _ ↦ hC _).aestronglyMeasurable
            C (ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs]
              calc |∫ y : ℝ, g (Fin.cons (α := fun _ ↦ ℝ) z (Function.update x' i y))
                      ∂(ν : Measure ℝ)|
                  ≤ ∫ y : ℝ, |g (Fin.cons (α := fun _ ↦ ℝ) z (Function.update x' i y))|
                      ∂(ν : Measure ℝ) :=
                    abs_integral_le_integral_abs
                _ ≤ ∫ _ : ℝ, C ∂(ν : Measure ℝ) :=
                    integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const C)
                      (ae_of_all _ fun _ ↦ hC _)
                _ = C := by simp)
        have hi2 : Integrable (fun z : ℝ ↦
            ∫ y : ℝ, g (Fin.cons (α := fun _ ↦ ℝ) z (Function.update x' i y)) ∂gaussianReal 0 1)
            (gaussianReal 0 1) :=
          Integrable.of_bound
            (continuous_integral_param
              (fun z ↦ ((hswap_gen x').comp
                (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
              (fun y ↦ (hswap_gen x').comp (continuous_id.prodMk continuous_const))
              C fun _ _ ↦ hC _).aestronglyMeasurable
            C (ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs]
              calc |∫ y : ℝ, g (Fin.cons (α := fun _ ↦ ℝ) z (Function.update x' i y))
                      ∂gaussianReal 0 1|
                  ≤ ∫ y : ℝ, |g (Fin.cons (α := fun _ ↦ ℝ) z (Function.update x' i y))|
                      ∂gaussianReal 0 1 :=
                    abs_integral_le_integral_abs
                _ ≤ ∫ _ : ℝ, C ∂gaussianReal 0 1 :=
                    integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const C)
                      (ae_of_all _ fun _ ↦ hC _)
                _ = C := by simp)
        rw [integral_sub hi1 hi2]
        congr 1
        · exact integral_integral_swap (Integrable.of_bound (hswap_gen x').aestronglyMeasurable
            C (ae_of_all _ fun zy ↦ by rw [Real.norm_eq_abs]; exact hC _))
        · exact integral_integral_swap (Integrable.of_bound (hswap_gen x').aestronglyMeasurable
            C (ae_of_all _ fun zy ↦ by rw [Real.norm_eq_abs]; exact hC _))
      have hG_nu_eq : ∀ x' : Fin n → ℝ,
          (∫ z : ℝ, H (Fin.cons (α := fun _ ↦ ℝ) z x') ∂(ν : Measure ℝ)) =
          (∫ y : ℝ, G_nu (Function.update x' i y) ∂(ν : Measure ℝ)) -
            (∫ y : ℝ, G_nu (Function.update x' i y) ∂gaussianReal 0 1) := fun x' ↦ by
        dsimp only [H, G_nu]
        simp_rw [hupdi]
        have hi1 : Integrable (fun z : ℝ ↦
            ∫ y : ℝ, g (Fin.cons (α := fun _ ↦ ℝ) z (Function.update x' i y)) ∂(ν : Measure ℝ))
            (ν : Measure ℝ) :=
          Integrable.of_bound
            (continuous_integral_param
              (fun z ↦ ((hswap_gen x').comp
                (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
              (fun y ↦ (hswap_gen x').comp (continuous_id.prodMk continuous_const))
              C fun _ _ ↦ hC _).aestronglyMeasurable
            C (ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs]
              calc |∫ y : ℝ, g (Fin.cons (α := fun _ ↦ ℝ) z (Function.update x' i y))
                      ∂(ν : Measure ℝ)|
                  ≤ ∫ y : ℝ, |g (Fin.cons (α := fun _ ↦ ℝ) z (Function.update x' i y))|
                      ∂(ν : Measure ℝ) :=
                    abs_integral_le_integral_abs
                _ ≤ ∫ _ : ℝ, C ∂(ν : Measure ℝ) :=
                    integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const C)
                      (ae_of_all _ fun _ ↦ hC _)
                _ = C := by simp)
        have hi2 : Integrable (fun z : ℝ ↦
            ∫ y : ℝ, g (Fin.cons (α := fun _ ↦ ℝ) z (Function.update x' i y)) ∂gaussianReal 0 1)
            (ν : Measure ℝ) :=
          Integrable.of_bound
            (continuous_integral_param
              (fun z ↦ ((hswap_gen x').comp
                (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
              (fun y ↦ (hswap_gen x').comp (continuous_id.prodMk continuous_const))
              C fun _ _ ↦ hC _).aestronglyMeasurable
            C (ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs]
              calc |∫ y : ℝ, g (Fin.cons (α := fun _ ↦ ℝ) z (Function.update x' i y))
                      ∂gaussianReal 0 1|
                  ≤ ∫ y : ℝ, |g (Fin.cons (α := fun _ ↦ ℝ) z (Function.update x' i y))|
                      ∂gaussianReal 0 1 :=
                    abs_integral_le_integral_abs
                _ ≤ ∫ _ : ℝ, C ∂gaussianReal 0 1 :=
                    integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const C)
                      (ae_of_all _ fun _ ↦ hC _)
                _ = C := by simp)
        rw [integral_sub hi1 hi2]
        congr 1
        · exact integral_integral_swap (Integrable.of_bound (hswap_gen x').aestronglyMeasurable
            C (ae_of_all _ fun zy ↦ by rw [Real.norm_eq_abs]; exact hC _))
        · exact integral_integral_swap (Integrable.of_bound (hswap_gen x').aestronglyMeasurable
            C (ae_of_all _ fun zy ↦ by rw [Real.norm_eq_abs]; exact hC _))
      simp_rw [hG_gamma_eq, hG_nu_eq]
      rfl
    rw [h0]
    simp only [hsucc, μ, muProd, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

/-- Mixture derivative identity:
$F_s'(A) = \sum_e \mathbb{E}_{\rho_s}[\mathbb{E}_\nu g_e(X) - \mathbb{E}_\gamma g_e(G)]$. -/
theorem hasDerivAt_mixtureExpect (N r : ℕ) (ν : ProbabilityMeasure ℝ)
    (A : (Fin r → SpinConfig N) → ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun t : ℝ ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then mixtureExpect N r t ht.1 ht.2 ν A else 0)
      (∑ e : Edge N,
        ∫ J : Coupling N,
          ((∫ x : ℝ, singleEdgeExpect N r J e A x ∂(ν : Measure ℝ)) -
            (∫ x : ℝ, singleEdgeExpect N r J e A x ∂gaussianReal 0 1))
          ∂((iidDisorder N (mixtureLaw s hs.1.le hs.2.le ν) : ProbabilityMeasure (Coupling N)) :
            Measure (Coupling N)))
      s := by
  let eEdge : Fin (Fintype.card (Edge N)) ≃ Edge N := (Fintype.equivFin (Edge N)).symm
  let equivPi : (Fin (Fintype.card (Edge N)) → ℝ) ≃ᵐ (Edge N → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eEdge
  have hmp : ∀ (μ : ProbabilityMeasure ℝ),
      MeasurePreserving equivPi
        (Measure.pi fun _ : Fin (Fintype.card (Edge N)) ↦ (μ : Measure ℝ))
        (Measure.pi fun _ : Edge N ↦ (μ : Measure ℝ)) := fun μ ↦
    measurePreserving_piCongrLeft (fun _ ↦ (μ : Measure ℝ)) eEdge
  have hequiv_cont : Continuous (fun x : Fin (Fintype.card (Edge N)) → ℝ ↦ equivPi x) :=
    continuous_pi fun e ↦ by
      have happ : (fun x : Fin (Fintype.card (Edge N)) → ℝ ↦ equivPi x e) =
          fun x ↦ x (eEdge.symm e) := by
        ext x
        dsimp only [equivPi, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk]
        rw [← eEdge.apply_symm_apply e, Equiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]
      rw [happ]
      exact continuous_apply (eEdge.symm e)
  let g : (Fin (Fintype.card (Edge N)) → ℝ) → ℝ := fun x ↦
    replicaExpect N r (equivPi x) A
  have hg_cont : Continuous g := (continuous_replicaExpect N r A).comp hequiv_cont
  have hg_bound : ∃ C : ℝ, ∀ x, |g x| ≤ C :=
    ⟨obsSupNorm A, fun x ↦ abs_replicaExpect_le_obsSupNorm N r (equivPi x) A⟩
  have hrew : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1),
      mixtureExpect N r t ht.1 ht.2 ν A =
        ∫ x : Fin (Fintype.card (Edge N)) → ℝ, g x
          ∂(Measure.pi fun _ : Fin (Fintype.card (Edge N)) ↦
            (mixtureLaw t ht.1 ht.2 ν : Measure ℝ)) := fun t ht ↦ by
    rw [mixtureExpect_def, iidDisorder_def, ProbabilityMeasure.coe_mk,
      ← (hmp (mixtureLaw t ht.1 ht.2 ν)).integral_comp' (fun J ↦ replicaExpect N r J A)]
  have hfn :
      (fun t : ℝ ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then mixtureExpect N r t ht.1 ht.2 ν A else 0) =
      fun t : ℝ ↦
        if ht : t ∈ Set.Icc (0 : ℝ) 1 then
          ∫ x : Fin (Fintype.card (Edge N)) → ℝ, g x
            ∂(Measure.pi fun _ : Fin (Fintype.card (Edge N)) ↦
              (mixtureLaw t ht.1 ht.2 ν : Measure ℝ))
        else 0 := by
    ext t
    split_ifs with ht
    · simp [hrew t ht]
    · rfl
  rw [hfn]
  refine (hasDerivAt_pi_mixture_fin (Fintype.card (Edge N)) ν hg_cont hg_bound hs).congr_deriv ?_
  rw [← eEdge.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iidDisorder_def, ProbabilityMeasure.coe_mk,
    ← (hmp (mixtureLaw s hs.1.le hs.2.le ν)).integral_comp']
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hupd : ∀ y : ℝ, g (Function.update x i y) =
      singleEdgeExpect N r (equivPi x) (eEdge i) A y := fun y ↦ by
    rw [singleEdgeExpect_def, singleEdgeCoupling_def]
    dsimp only [g, equivPi]
    congr 1
    ext e'
    obtain ⟨j, rfl⟩ := eEdge.surjective e'
    by_cases hj : j = i
    · subst hj
      simp [MeasurableEquiv.piCongrLeft]
    · have hne : eEdge j ≠ eEdge i := eEdge.injective.ne hj
      simp [MeasurableEquiv.piCongrLeft, Function.update_of_ne hj, Function.update_of_ne hne]
  simp_rw [hupd]

/-- Continuity of the extended mixture expectation on `[0, 1]`. -/
theorem continuousOn_mixtureExpect (N r : ℕ) (ν : ProbabilityMeasure ℝ)
    (A : (Fin r → SpinConfig N) → ℝ) :
    ContinuousOn
      (fun t : ℝ ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then mixtureExpect N r t ht.1 ht.2 ν A else 0)
      (Set.Icc (0 : ℝ) 1) := by
  let eEdge : Fin (Fintype.card (Edge N)) ≃ Edge N := (Fintype.equivFin (Edge N)).symm
  let equivPi : (Fin (Fintype.card (Edge N)) → ℝ) ≃ᵐ (Edge N → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eEdge
  have hequiv_cont : Continuous (fun x : Fin (Fintype.card (Edge N)) → ℝ ↦ equivPi x) :=
    continuous_pi fun e ↦ by
      have happ : (fun x : Fin (Fintype.card (Edge N)) → ℝ ↦ equivPi x e) =
          fun x ↦ x (eEdge.symm e) := by
        ext x
        dsimp only [equivPi, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk]
        rw [← eEdge.apply_symm_apply e, Equiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]
      rw [happ]
      exact continuous_apply (eEdge.symm e)
  let g : (Fin (Fintype.card (Edge N)) → ℝ) → ℝ := fun x ↦ replicaExpect N r (equivPi x) A
  have hg_cont : Continuous g := (continuous_replicaExpect N r A).comp hequiv_cont
  have hg_bound : ∃ C : ℝ, ∀ x, |g x| ≤ C :=
    ⟨obsSupNorm A, fun x ↦ abs_replicaExpect_le_obsSupNorm N r (equivPi x) A⟩
  have hcont_fin : ∀ (m : ℕ) (h : (Fin m → ℝ) → ℝ),
      Continuous h → (∃ C : ℝ, ∀ x, |h x| ≤ C) →
      ContinuousOn
        (fun t : ℝ ↦
          if ht : t ∈ Set.Icc (0 : ℝ) 1 then
            ∫ x : Fin m → ℝ, h x
              ∂(Measure.pi fun _ : Fin m ↦ (mixtureLaw t ht.1 ht.2 ν : Measure ℝ))
          else 0)
        (Set.Icc (0 : ℝ) 1) := by
    intro m
    induction m with
    | zero =>
      intro h _ _
      have heq : Set.EqOn
          (fun t : ℝ ↦
            if ht : t ∈ Set.Icc (0 : ℝ) 1 then
              ∫ x : Fin 0 → ℝ, h x
                ∂(Measure.pi fun _ : Fin 0 ↦ (mixtureLaw t ht.1 ht.2 ν : Measure ℝ))
            else 0)
          (fun _ ↦ h default) (Set.Icc (0 : ℝ) 1) := fun t ht ↦ by
        dsimp only
        rw [dite_eq_left ht]
        have huniq : ∀ x : Fin 0 → ℝ, h x = h default := fun x ↦ by
          congr 1; ext i; exact Fin.elim0 i
        simp_rw [huniq]
        simp
      exact continuousOn_const.congr heq
    | succ m ihm =>
      intro h hh_cont hh_bound
      rcases hh_bound with ⟨C, hC⟩
      let H_gamma : (Fin m → ℝ) → ℝ :=
        fun x' ↦ ∫ y : ℝ, h (Fin.cons (α := fun _ ↦ ℝ) y x') ∂gaussianReal 0 1
      let H_nu : (Fin m → ℝ) → ℝ :=
        fun x' ↦ ∫ y : ℝ, h (Fin.cons (α := fun _ ↦ ℝ) y x') ∂(ν : Measure ℝ)
      have hcons_cont : ∀ y : ℝ,
          Continuous (fun x' : Fin m → ℝ ↦ h (Fin.cons (α := fun _ ↦ ℝ) y x')) :=
        fun y ↦ hh_cont.comp (continuous_finCons_pair.comp (continuous_const.prodMk continuous_id))
      have hcons_meas : ∀ x' : Fin m → ℝ,
          Continuous (fun y : ℝ ↦ h (Fin.cons (α := fun _ ↦ ℝ) y x')) :=
        fun x' ↦ hh_cont.comp (continuous_finCons_pair.comp (continuous_id.prodMk continuous_const))
      have hH_gamma_cont : Continuous H_gamma :=
        continuous_integral_param (fun x' ↦ (hcons_meas x').aestronglyMeasurable) hcons_cont C
          fun _ _ ↦ hC _
      have hH_nu_cont : Continuous H_nu :=
        continuous_integral_param (fun x' ↦ (hcons_meas x').aestronglyMeasurable) hcons_cont C
          fun _ _ ↦ hC _
      have hH_gamma_bound : ∃ C', ∀ x', |H_gamma x'| ≤ C' := ⟨C, fun x' ↦ by
        calc |H_gamma x'|
              ≤ ∫ y : ℝ, |h (Fin.cons (α := fun _ ↦ ℝ) y x')| ∂gaussianReal 0 1 :=
                abs_integral_le_integral_abs
          _ ≤ ∫ _ : ℝ, C ∂gaussianReal 0 1 :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const C)
                (ae_of_all _ fun y ↦ hC _)
          _ = C := by simp⟩
      have hH_nu_bound : ∃ C', ∀ x', |H_nu x'| ≤ C' := ⟨C, fun x' ↦ by
        calc |H_nu x'|
              ≤ ∫ y : ℝ, |h (Fin.cons (α := fun _ ↦ ℝ) y x')| ∂(ν : Measure ℝ) :=
                abs_integral_le_integral_abs
          _ ≤ ∫ _ : ℝ, C ∂(ν : Measure ℝ) :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const C)
                (ae_of_all _ fun y ↦ hC _)
          _ = C := by simp⟩
      have heq : Set.EqOn
          (fun t : ℝ ↦
            if ht : t ∈ Set.Icc (0 : ℝ) 1 then
              ∫ x : Fin (m + 1) → ℝ, h x
                ∂(Measure.pi fun _ : Fin (m + 1) ↦ (mixtureLaw t ht.1 ht.2 ν : Measure ℝ))
            else 0)
          (fun t : ℝ ↦
            (1 - t) * (if ht : t ∈ Set.Icc (0 : ℝ) 1 then
              ∫ x' : Fin m → ℝ, H_gamma x'
                ∂(Measure.pi fun _ : Fin m ↦ (mixtureLaw t ht.1 ht.2 ν : Measure ℝ))
            else 0) +
            t * (if ht : t ∈ Set.Icc (0 : ℝ) 1 then
              ∫ x' : Fin m → ℝ, H_nu x'
                ∂(Measure.pi fun _ : Fin m ↦ (mixtureLaw t ht.1 ht.2 ν : Measure ℝ))
            else 0))
          (Set.Icc (0 : ℝ) 1) := fun t ht ↦ by
        dsimp only
        rw [dite_eq_left ht, dite_eq_left ht, dite_eq_left ht]
        exact pi_mixture_fin_split m ν hh_cont hC ht.1 ht.2
      have hc0 : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) := continuousOn_const
      have hc1 := hc0.sub continuousOn_id
      have hc2 := ihm H_gamma hH_gamma_cont hH_gamma_bound
      have hc3 := continuousOn_id.mul (ihm H_nu hH_nu_cont hH_nu_bound)
      exact ((hc1.mul hc2).add hc3).congr heq
  refine (hcont_fin (Fintype.card (Edge N)) g hg_cont hg_bound).congr fun t ht ↦ ?_
  dsimp only
  rw [dite_eq_left ht, dite_eq_left ht, mixtureExpect_def, iidDisorder_def,
    ProbabilityMeasure.coe_mk]
  change (∫ J : Coupling N, replicaExpect N r J A ∂Measure.pi fun _ : Edge N ↦ _) = _
  have hmp := measurePreserving_piCongrLeft
    (fun _ : Edge N ↦ (mixtureLaw t ht.1 ht.2 ν : Measure ℝ)) eEdge
  exact (hmp.integral_comp' (g := fun J : Coupling N ↦ replicaExpect N r J A)).symm

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private noncomputable def posCompM (r : ℕ) (bpos : ℝ) : ℝ :=
  bpos ^ 4 * Real.exp (2 * (r : ℝ) * bpos) +
    ∫ x : ℝ, |x| ^ 4 * Real.exp (2 * (r : ℝ) * |x|) ∂gaussianReal 0 1

private noncomputable def posCompm (r : ℕ) (bpos : ℝ) : ℝ :=
  min (Real.exp (-2 * (r : ℝ) * bpos))
    (∫ x : ℝ, Real.exp (-2 * (r : ℝ) * |x|) ∂gaussianReal 0 1)

private theorem integrable_gauss_fourth_exp (r : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ 4 * Real.exp (2 * (r : ℝ) * |x|)) (gaussianReal 0 1) := by
  have hdom : ∀ x : ℝ, |x| ^ 4 * Real.exp (2 * (r : ℝ) * |x|) ≤
      24 * (Real.exp ((2 * (r : ℝ) + 1) * x) + Real.exp (-(2 * (r : ℝ) + 1) * x)) := fun x ↦ by
    have hpow4 : |x| ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp |x| :=
      (Finset.single_le_sum
        (fun i _ ↦ div_nonneg (pow_nonneg (abs_nonneg x) i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (by decide : 4 < 5))).trans
        (Real.sum_le_exp_of_nonneg (abs_nonneg x) 5)
    have h4 : |x| ^ 4 ≤ 24 * Real.exp |x| := by
      have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num
      rw [hfac, div_le_iff₀ (by norm_num)] at hpow4
      linarith
    have hexp_abs : Real.exp ((2 * (r : ℝ) + 1) * |x|) ≤
        Real.exp ((2 * (r : ℝ) + 1) * x) + Real.exp (-(2 * (r : ℝ) + 1) * x) := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
        linarith [Real.exp_pos (-(2 * (r : ℝ) + 1) * x)]
      · rw [abs_of_nonpos hx, mul_neg]
        have hneg_eq : -((2 * (r : ℝ) + 1) * x) = -(2 * (r : ℝ) + 1) * x := by ring
        rw [hneg_eq]
        linarith [Real.exp_pos ((2 * (r : ℝ) + 1) * x)]
    calc |x| ^ 4 * Real.exp (2 * (r : ℝ) * |x|)
        ≤ (24 * Real.exp |x|) * Real.exp (2 * (r : ℝ) * |x|) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_nonneg _)
      _ = 24 * Real.exp ((2 * (r : ℝ) + 1) * |x|) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
      _ ≤ 24 * (Real.exp ((2 * (r : ℝ) + 1) * x) + Real.exp (-(2 * (r : ℝ) + 1) * x)) :=
          mul_le_mul_of_nonneg_left hexp_abs (by norm_num)
  refine Integrable.mono'
    (((integrable_exp_mul_gaussianReal (2 * (r : ℝ) + 1)).add
      (integrable_exp_mul_gaussianReal (-(2 * (r : ℝ) + 1)))).const_mul 24)
    (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) 4) (Real.exp_nonneg _))]
  exact hdom x

private theorem posCompM_nonneg (r : ℕ) (bpos : ℝ) : 0 ≤ posCompM r bpos :=
  add_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)

private theorem posCompm_pos (r : ℕ) (bpos : ℝ) : 0 < posCompm r bpos := by
  have hint_g2 : Integrable (fun x : ℝ ↦ Real.exp (-2 * (r : ℝ) * |x|)) (gaussianReal 0 1) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x]))
  refine lt_min (Real.exp_pos _) ?_
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ Real.exp_nonneg _) hint_g2]
  have hsupp : Function.support (fun x : ℝ ↦ Real.exp (-2 * (r : ℝ) * |x|)) = Set.univ := by
    ext x
    simp [(Real.exp_pos _).ne']
  rw [hsupp]
  simp

private theorem singleEdge_diff_bound {N r : ℕ} (hN : 2 ≤ N) {b : ℝ}
    {ν : ProbabilityMeasure ℝ} (hν : IsBoundedSymmetricUnitVar b ν)
    {A : (Fin r → SpinConfig N) → ℝ} (hA : ∀ σ, 0 ≤ A σ)
    (J : Coupling N) (e : Edge N) :
    |(∫ x : ℝ, singleEdgeExpect N r J e A x ∂(ν : Measure ℝ)) -
      (∫ x : ℝ, singleEdgeExpect N r J e A x ∂gaussianReal 0 1)| ≤
    replicaDerivativeBound r 4 * ((Real.sqrt N)⁻¹) ^ 4 / 24 * posCompM r (max b 1) *
      singleEdgeExpect N r J e A 0 := by
  set bpos : ℝ := max b 1
  have hb_eq : bpos = b := max_eq_left hν.1
  set a : ℝ := (Real.sqrt N)⁻¹
  have ha_nonneg : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg N)
  have ha_le_one : a ≤ 1 := by
    have hsqrt1 : 1 ≤ Real.sqrt N := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast le_trans (by decide : 1 ≤ 2) hN)
    exact inv_le_one_of_one_le₀ hsqrt1
  have hD4 : 0 ≤ replicaDerivativeBound r 4 := replicaDerivativeBound_nonneg r 4
  let g := singleEdgeExpect N r J e A
  have hg0 : 0 ≤ g 0 := replicaExpect_nonneg hA
  have hrem : ∀ x : ℝ,
      |g x - ∑ k ∈ Finset.range 4, iteratedDeriv k g 0 * x ^ k / (Nat.factorial k : ℝ)| ≤
      replicaDerivativeBound r 4 * a ^ 4 / 24 *
        (|x| ^ 4 * Real.exp (2 * (r : ℝ) * |x|)) * g 0 := fun x ↦ by
    obtain ⟨x', hx', hlag⟩ := exists_taylor_zero_remainder_bound
      (contDiff_singleEdgeExpect N r J e A) 3 x
    have hx'_abs : |x'| ≤ |x| := by
      rw [Set.uIcc] at hx'
      rcases le_total 0 x with hx | hx
      · rw [min_eq_left hx, max_eq_right hx] at hx'
        rw [abs_of_nonneg hx'.1, abs_of_nonneg hx]
        exact hx'.2
      · rw [min_eq_right hx, max_eq_left hx] at hx'
        rw [abs_of_nonpos hx'.2, abs_of_nonpos hx]
        linarith [hx'.1]
    have hd4 : |iteratedDeriv 4 g x'| ≤
        a ^ 4 * replicaDerivativeBound r 4 *
          (Real.exp (2 * (r : ℝ) * |x|) * g 0) := by
      calc |iteratedDeriv 4 g x'|
          ≤ a ^ 4 * replicaDerivativeBound r 4 * g x' :=
            abs_iteratedDeriv_singleEdgeExpect_le_self 4 J e hA x'
        _ ≤ a ^ 4 * replicaDerivativeBound r 4 *
              (Real.exp (2 * (r : ℝ) * a * |x' - 0|) * g 0) :=
            mul_le_mul_of_nonneg_left (singleEdgeExpect_le_exp_mul J e hA x' 0)
              (mul_nonneg (pow_nonneg ha_nonneg 4) hD4)
        _ ≤ a ^ 4 * replicaDerivativeBound r 4 *
              (Real.exp (2 * (r : ℝ) * |x|) * g 0) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hg0)
              (mul_nonneg (pow_nonneg ha_nonneg 4) hD4)
            rw [sub_zero]
            calc 2 * (r : ℝ) * a * |x'|
                ≤ 2 * (r : ℝ) * 1 * |x'| := by gcongr
              _ = 2 * (r : ℝ) * |x'| := by ring
              _ ≤ 2 * (r : ℝ) * |x| := by gcongr
    calc |g x - ∑ k ∈ Finset.range 4, iteratedDeriv k g 0 * x ^ k / (Nat.factorial k : ℝ)|
        ≤ |iteratedDeriv 4 g x'| * |x| ^ 4 / (Nat.factorial 4 : ℝ) := hlag
      _ ≤ (a ^ 4 * replicaDerivativeBound r 4 * (Real.exp (2 * (r : ℝ) * |x|) * g 0)) *
            |x| ^ 4 / 24 := by
          have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num
          rw [hfac]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hd4 (by positivity)) (by norm_num)
      _ = replicaDerivativeBound r 4 * a ^ 4 / 24 *
            (|x| ^ 4 * Real.exp (2 * (r : ℝ) * |x|)) * g 0 := by ring
  let P3 : ℝ → ℝ := fun x ↦
    ∑ k ∈ Finset.range 4, iteratedDeriv k g 0 * x ^ k / (Nat.factorial k : ℝ)
  have h_int_nu : ∀ k ≤ 3,
      Integrable (fun x : ℝ ↦ iteratedDeriv k g 0 * x ^ k / (Nat.factorial k : ℝ))
        (ν : Measure ℝ) := fun k _ ↦ by
    refine ((Integrable.of_bound (continuous_pow k).aestronglyMeasurable (b ^ k) ?_).const_mul
      _).div_const _
    filter_upwards [hν.2.2.1] with x hx
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) k
  have h_int_g : ∀ k ≤ 3,
      Integrable (fun x : ℝ ↦ iteratedDeriv k g 0 * x ^ k / (Nat.factorial k : ℝ))
        (gaussianReal 0 1) := fun k _ ↦ by
    have hmem : MemLp (fun x : ℝ ↦ x) (k : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal k
    have hpow : Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 1) :=
      Integrable.mono' hmem.integrable_norm_pow' (continuous_pow k).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs])
    exact (hpow.const_mul _).div_const _
  have hP3_eq : ∫ x : ℝ, P3 x ∂(ν : Measure ℝ) = ∫ x : ℝ, P3 x ∂gaussianReal 0 1 := by
    dsimp only [P3]
    rw [integral_finset_sum_real _ _ fun k hk ↦
        h_int_nu k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
      integral_finset_sum_real _ _ fun k hk ↦
        h_int_g k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      integral_div, integral_const_mul, pow_zero, pow_one, integral_const,
      probReal_univ, one_smul, integral_id_gaussianReal]
    have hm1_nu : ∫ x : ℝ, x ∂(ν : Measure ℝ) = 0 := by
      simpa using hν.integral_pow_odd_eq_zero (by decide : Odd 1)
    have hm2_nu : ∫ x : ℝ, x ^ 2 ∂(ν : Measure ℝ) = 1 := hν.2.2.2
    have hm3_nu : ∫ x : ℝ, x ^ 3 ∂(ν : Measure ℝ) = 0 :=
      hν.integral_pow_odd_eq_zero (by decide : Odd 3)
    have hm2_g : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 :=
      integral_pow_gaussianReal_zero_one 2 (by decide)
    have hm3_g : ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1 = 0 :=
      integral_pow_gaussianReal_zero_one 3 (by decide)
    rw [hm1_nu, hm2_nu, hm3_nu, hm2_g, hm3_g]
  have hg_int_nu : Integrable g (ν : Measure ℝ) :=
    Integrable.of_bound (contDiff_singleEdgeExpect N r J e A).continuous.aestronglyMeasurable
      (obsSupNorm A) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_replicaExpect_le_obsSupNorm N r _ A)
  have hg_int_g : Integrable g (gaussianReal 0 1) :=
    Integrable.of_bound (contDiff_singleEdgeExpect N r J e A).continuous.aestronglyMeasurable
      (obsSupNorm A) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_replicaExpect_le_obsSupNorm N r _ A)
  have hP3_int_nu : Integrable P3 (ν : Measure ℝ) :=
    integrable_finset_sum_real _ _ fun k hk ↦
      h_int_nu k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hP3_int_g : Integrable P3 (gaussianReal 0 1) :=
    integrable_finset_sum_real _ _ fun k hk ↦
      h_int_g k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hdiff_eq :
      (∫ x : ℝ, g x ∂(ν : Measure ℝ)) - (∫ x : ℝ, g x ∂gaussianReal 0 1) =
      (∫ x : ℝ, (g x - P3 x) ∂(ν : Measure ℝ)) -
        (∫ x : ℝ, (g x - P3 x) ∂gaussianReal 0 1) := by
    rw [integral_sub hg_int_nu hP3_int_nu, integral_sub hg_int_g hP3_int_g, hP3_eq]
    ring
  rw [hdiff_eq]
  have hb_nu : |∫ x : ℝ, (g x - P3 x) ∂(ν : Measure ℝ)| ≤
      replicaDerivativeBound r 4 * a ^ 4 / 24 *
        (bpos ^ 4 * Real.exp (2 * (r : ℝ) * bpos)) * g 0 := by
    calc |∫ x : ℝ, (g x - P3 x) ∂(ν : Measure ℝ)|
        ≤ ∫ x : ℝ, |g x - P3 x| ∂(ν : Measure ℝ) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, replicaDerivativeBound r 4 * a ^ 4 / 24 *
            (bpos ^ 4 * Real.exp (2 * (r : ℝ) * bpos)) * g 0 ∂(ν : Measure ℝ) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_const _) ?_
          filter_upwards [hν.2.2.1] with x hx
          have habs_x : |x| ≤ bpos := (abs_le.mpr hx).trans (hb_eq ▸ le_rfl)
          have hpref_nonneg : 0 ≤ replicaDerivativeBound r 4 * a ^ 4 / 24 :=
            div_nonneg (mul_nonneg hD4 (pow_nonneg ha_nonneg 4)) (by norm_num)
          have hbpos_nonneg : 0 ≤ bpos := le_trans (abs_nonneg x) habs_x
          refine (hrem x).trans ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) habs_x 4)
                (Real.exp_le_exp.mpr (by nlinarith))
                (Real.exp_nonneg _) (pow_nonneg hbpos_nonneg 4))
              hpref_nonneg)
            hg0
      _ = replicaDerivativeBound r 4 * a ^ 4 / 24 *
            (bpos ^ 4 * Real.exp (2 * (r : ℝ) * bpos)) * g 0 := by simp
  have hb_g : |∫ x : ℝ, (g x - P3 x) ∂gaussianReal 0 1| ≤
      replicaDerivativeBound r 4 * a ^ 4 / 24 *
        (∫ x : ℝ, |x| ^ 4 * Real.exp (2 * (r : ℝ) * |x|) ∂gaussianReal 0 1) * g 0 := by
    calc |∫ x : ℝ, (g x - P3 x) ∂gaussianReal 0 1|
        ≤ ∫ x : ℝ, |g x - P3 x| ∂gaussianReal 0 1 := abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ, replicaDerivativeBound r 4 * a ^ 4 / 24 *
            (|x| ^ 4 * Real.exp (2 * (r : ℝ) * |x|)) * g 0 ∂gaussianReal 0 1 :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (((integrable_gauss_fourth_exp r).const_mul _).mul_const _) (ae_of_all _ hrem)
      _ = replicaDerivativeBound r 4 * a ^ 4 / 24 *
            (∫ x : ℝ, |x| ^ 4 * Real.exp (2 * (r : ℝ) * |x|) ∂gaussianReal 0 1) * g 0 := by
          rw [integral_mul_const, integral_const_mul]
  calc |(∫ x : ℝ, (g x - P3 x) ∂(ν : Measure ℝ)) -
          (∫ x : ℝ, (g x - P3 x) ∂gaussianReal 0 1)|
      ≤ |∫ x : ℝ, (g x - P3 x) ∂(ν : Measure ℝ)| +
          |∫ x : ℝ, (g x - P3 x) ∂gaussianReal 0 1| := abs_sub _ _
    _ ≤ replicaDerivativeBound r 4 * a ^ 4 / 24 *
          (bpos ^ 4 * Real.exp (2 * (r : ℝ) * bpos)) * g 0 +
        replicaDerivativeBound r 4 * a ^ 4 / 24 *
          (∫ x : ℝ, |x| ^ 4 * Real.exp (2 * (r : ℝ) * |x|) ∂gaussianReal 0 1) * g 0 :=
        add_le_add hb_nu hb_g
    _ = replicaDerivativeBound r 4 * a ^ 4 / 24 * posCompM r bpos * g 0 := by
        rw [posCompM]; ring

private theorem singleEdge_low_bound {N r : ℕ} (hN : 2 ≤ N) {b : ℝ}
    {ν : ProbabilityMeasure ℝ} (hν : IsBoundedSymmetricUnitVar b ν)
    {A : (Fin r → SpinConfig N) → ℝ} (hA : ∀ σ, 0 ≤ A σ)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (J : Coupling N) (e : Edge N) :
    posCompm r (max b 1) * singleEdgeExpect N r J e A 0 ≤
      ∫ x : ℝ, singleEdgeExpect N r J e A x ∂(mixtureLaw t ht0 ht1 ν : Measure ℝ) := by
  set bpos : ℝ := max b 1
  have hb_eq : bpos = b := max_eq_left hν.1
  set a : ℝ := (Real.sqrt N)⁻¹
  have ha_nonneg : 0 ≤ a := inv_nonneg.mpr (Real.sqrt_nonneg N)
  have ha_le_one : a ≤ 1 := by
    have hsqrt1 : 1 ≤ Real.sqrt N := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast le_trans (by decide : 1 ≤ 2) hN)
    exact inv_le_one_of_one_le₀ hsqrt1
  let g := singleEdgeExpect N r J e A
  have hg0 : 0 ≤ g 0 := replicaExpect_nonneg hA
  have hpt : ∀ x : ℝ, Real.exp (-2 * (r : ℝ) * |x|) * g 0 ≤ g x := fun x ↦ by
    have h1 := singleEdgeExpect_le_exp_mul J e hA 0 x
    rw [zero_sub, abs_neg] at h1
    calc Real.exp (-2 * (r : ℝ) * |x|) * g 0
        = Real.exp (-(2 * (r : ℝ) * a * |x|)) *
            Real.exp (2 * (r : ℝ) * a * |x| - 2 * (r : ℝ) * |x|) * g 0 := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-(2 * (r : ℝ) * a * |x|)) * 1 * g 0 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)) hg0
          rw [Real.exp_le_one_iff]
          have hle : 2 * (r : ℝ) * a * |x| ≤ 2 * (r : ℝ) * 1 * |x| := by gcongr
          linarith
      _ = Real.exp (-(2 * (r : ℝ) * a * |x|)) * g 0 := by ring
      _ ≤ Real.exp (-(2 * (r : ℝ) * a * |x|)) *
            (Real.exp (2 * (r : ℝ) * a * |x|) * g x) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _ = g x := by
          rw [← mul_assoc, ← Real.exp_add]; simp
  have hg_int_nu : Integrable g (ν : Measure ℝ) :=
    Integrable.of_bound (contDiff_singleEdgeExpect N r J e A).continuous.aestronglyMeasurable
      (obsSupNorm A) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_replicaExpect_le_obsSupNorm N r _ A)
  have hg_int_g : Integrable g (gaussianReal 0 1) :=
    Integrable.of_bound (contDiff_singleEdgeExpect N r J e A).continuous.aestronglyMeasurable
      (obsSupNorm A) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_replicaExpect_le_obsSupNorm N r _ A)
  have hlow_nu : posCompm r bpos * g 0 ≤ ∫ x : ℝ, g x ∂(ν : Measure ℝ) := by
    calc posCompm r bpos * g 0
        ≤ ∫ _ : ℝ, Real.exp (-2 * (r : ℝ) * bpos) * g 0 ∂(ν : Measure ℝ) := by
          simp only [integral_const, probReal_univ, one_smul]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) hg0
      _ ≤ ∫ x : ℝ, g x ∂(ν : Measure ℝ) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) hg_int_nu ?_
          filter_upwards [hν.2.2.1] with x hx
          have habs_x : |x| ≤ bpos := (abs_le.mpr hx).trans (hb_eq ▸ le_rfl)
          calc Real.exp (-2 * (r : ℝ) * bpos) * g 0
              ≤ Real.exp (-2 * (r : ℝ) * |x|) * g 0 := by
                refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hg0
                nlinarith
            _ ≤ g x := hpt x
  have hlow_g : posCompm r bpos * g 0 ≤ ∫ x : ℝ, g x ∂gaussianReal 0 1 := by
    calc posCompm r bpos * g 0
        ≤ (∫ x : ℝ, Real.exp (-2 * (r : ℝ) * |x|) ∂gaussianReal 0 1) * g 0 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hg0
      _ = ∫ x : ℝ, Real.exp (-2 * (r : ℝ) * |x|) * g 0 ∂gaussianReal 0 1 :=
          (integral_mul_const _ _).symm
      _ ≤ ∫ x : ℝ, g x ∂gaussianReal 0 1 :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity) hg_int_g (ae_of_all _ hpt)
  rw [mixtureLaw_def]
  rw [integral_add_measure (hg_int_g.smul_measure ENNReal.ofReal_ne_top)
    (hg_int_nu.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), ENNReal.toReal_ofReal ht0,
    smul_eq_mul, smul_eq_mul]
  calc posCompm r bpos * g 0
      = (1 - t) * (posCompm r bpos * g 0) + t * (posCompm r bpos * g 0) := by ring
    _ ≤ (1 - t) * (∫ x : ℝ, g x ∂gaussianReal 0 1) + t * (∫ x : ℝ, g x ∂(ν : Measure ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hlow_g (sub_nonneg.mpr ht1))
          (mul_le_mul_of_nonneg_left hlow_nu ht0)

private theorem singleEdge_mixture_marg {N r : ℕ} {ν : ProbabilityMeasure ℝ}
    {A : (Fin r → SpinConfig N) → ℝ} (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (e : Edge N) :
    (∫ J : Coupling N,
      (∫ x : ℝ, singleEdgeExpect N r J e A x ∂(mixtureLaw t ht0 ht1 ν : Measure ℝ))
      ∂((iidDisorder N (mixtureLaw t ht0 ht1 ν) : ProbabilityMeasure (Coupling N)) :
        Measure (Coupling N))) =
    mixtureExpect N r t ht0 ht1 ν A := by
  let μ := (mixtureLaw t ht0 ht1 ν : Measure ℝ)
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Edge N ↦ ℝ) (fun e' : Edge N ↦ e' = e)
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Edge N ↦ μ) (fun e' : Edge N ↦ e' = e)
  let f : Coupling N → ℝ := fun J ↦ replicaExpect N r J A
  have hf_cont : Continuous f := continuous_replicaExpect N r A
  have hf_bound : ∀ J : Coupling N, |f J| ≤ obsSupNorm A := fun J ↦
    abs_replicaExpect_le_obsSupNorm N r J A
  have hsplit_cont : Continuous
      (fun q : ({e' : Edge N // e' = e} → ℝ) × ({e' : Edge N // e' ≠ e} → ℝ) ↦
        eSplit.symm q) :=
    continuous_pi fun e' ↦ by
      by_cases he : e' = e
      · subst he
        have happ : (fun q : ({e'' : Edge N // e'' = e'} → ℝ) × ({e'' : Edge N // e'' ≠ e'} → ℝ) ↦
            eSplit.symm q e') = fun q ↦ q.1 ⟨e', rfl⟩ := by
          ext q
          simp [eSplit, MeasurableEquiv.piEquivPiSubtypeProd]
        rw [happ]
        exact (continuous_apply (⟨e', rfl⟩ : {e'' : Edge N // e'' = e'})).comp continuous_fst
      · have happ : (fun q : ({e'' : Edge N // e'' = e} → ℝ) × ({e'' : Edge N // e'' ≠ e} → ℝ) ↦
            eSplit.symm q e') = fun q ↦ q.2 ⟨e', he⟩ := by
          ext q
          simp [eSplit, MeasurableEquiv.piEquivPiSubtypeProd, he]
        rw [happ]
        exact (continuous_apply (⟨e', he⟩ : {e'' : Edge N // e'' ≠ e})).comp continuous_snd
  rw [iidDisorder_def, ProbabilityMeasure.coe_mk, mixtureExpect_def, iidDisorder_def,
    ProbabilityMeasure.coe_mk,
    ← hmp.symm.integral_comp' (g := fun J : Edge N → ℝ ↦ ∫ x : ℝ, singleEdgeExpect N r J e A x ∂μ),
    ← hmp.symm.integral_comp' (g := f)]
  have hrew : ∀ q : ({e' : Edge N // e' = e} → ℝ) × ({e' : Edge N // e' ≠ e} → ℝ),
      (∫ x : ℝ, singleEdgeExpect N r (eSplit.symm q) e A x ∂μ) =
      ∫ x : ℝ, f (eSplit.symm (fun _ ↦ x, q.2)) ∂μ := fun q ↦ by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    rw [singleEdgeExpect_def, singleEdgeCoupling_def]
    dsimp only [f]
    congr 1
    ext e'
    by_cases he : e' = e
    · subst he
      simp [eSplit, MeasurableEquiv.piEquivPiSubtypeProd]
    · rw [Function.update_of_ne he]
      simp only [eSplit, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right he]
  have h_outer :
      (∫ q, ∫ x : ℝ, singleEdgeExpect N r (eSplit.symm q) e A x ∂μ
        ∂((Measure.pi fun _ : {e' : Edge N // e' = e} ↦ μ).prod
          (Measure.pi fun _ : {e' : Edge N // e' ≠ e} ↦ μ))) =
      ∫ q, ∫ x : ℝ, f (eSplit.symm (fun _ ↦ x, q.2)) ∂μ
        ∂((Measure.pi fun _ : {e' : Edge N // e' = e} ↦ μ).prod
          (Measure.pi fun _ : {e' : Edge N // e' ≠ e} ↦ μ)) := by
    congr 1
    ext q
    exact hrew q
  rw [Subsingleton.elim (Fintype.subtypeEq e) (Subtype.fintype fun e' ↦ e' = e)] at h_outer
  refine h_outer.trans ?_
  have hint1 : Integrable
      (fun q : ({e' : Edge N // e' = e} → ℝ) × ({e' : Edge N // e' ≠ e} → ℝ) ↦
        ∫ x : ℝ, f (eSplit.symm (fun _ ↦ x, q.2)) ∂μ)
      ((Measure.pi fun _ : {e' : Edge N // e' = e} ↦ μ).prod
        (Measure.pi fun _ : {e' : Edge N // e' ≠ e} ↦ μ)) := by
    have hcont_in : Continuous (fun q₂ : {e' : Edge N // e' ≠ e} → ℝ ↦
        ∫ x : ℝ, f (eSplit.symm (fun _ ↦ x, q₂)) ∂μ) :=
      continuous_integral_param
        (fun q₂ ↦ (hf_cont.comp (hsplit_cont.comp
          (Continuous.prodMk (continuous_pi fun _ ↦ continuous_id)
            continuous_const))).aestronglyMeasurable)
        (fun x ↦ hf_cont.comp (hsplit_cont.comp
          (Continuous.prodMk (continuous_pi fun _ ↦ continuous_const) continuous_id)))
        (obsSupNorm A) fun _ _ ↦ hf_bound _
    refine Integrable.of_bound (hcont_in.comp continuous_snd).aestronglyMeasurable
      (obsSupNorm A) (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |∫ x : ℝ, f (eSplit.symm (fun _ ↦ x, q.2)) ∂μ|
        ≤ ∫ x : ℝ, |f (eSplit.symm (fun _ ↦ x, q.2))| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℝ, obsSupNorm A ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
            (ae_of_all _ fun _ ↦ hf_bound _)
      _ = obsSupNorm A := by simp
  have hint2 : Integrable
      (fun q : ({e' : Edge N // e' = e} → ℝ) × ({e' : Edge N // e' ≠ e} → ℝ) ↦
        f (eSplit.symm q))
      ((Measure.pi fun _ : {e' : Edge N // e' = e} ↦ μ).prod
        (Measure.pi fun _ : {e' : Edge N // e' ≠ e} ↦ μ)) :=
    Integrable.of_bound (hf_cont.comp hsplit_cont).aestronglyMeasurable
      (obsSupNorm A) (ae_of_all _ fun q ↦ by simpa [Real.norm_eq_abs] using hf_bound _)
  rw [Subsingleton.elim (Fintype.subtypeEq e) (Subtype.fintype fun e' ↦ e' = e)] at hint1 hint2
  rw [integral_prod _ hint1, integral_prod _ hint2]
  simp only [integral_const, probReal_univ, one_smul]
  have hmap1 : (Measure.pi fun _ : {e' : Edge N // e' = e} ↦ μ).map
      (fun q₁ : {e' : Edge N // e' = e} → ℝ ↦ q₁ ⟨e, rfl⟩) = μ :=
    (measurePreserving_piUnique (fun _ : {e' : Edge N // e' = e} ↦ μ)).map_eq
  have hleft :
      (∫ q₂ : {e' : Edge N // e' ≠ e} → ℝ,
        (∫ x : ℝ, f (eSplit.symm (fun _ ↦ x, q₂)) ∂μ)
        ∂(Measure.pi fun _ : {e' : Edge N // e' ≠ e} ↦ μ)) =
      ∫ q₂ : {e' : Edge N // e' ≠ e} → ℝ,
        (∫ q₁ : {e' : Edge N // e' = e} → ℝ, f (eSplit.symm (q₁, q₂))
          ∂(Measure.pi fun _ : {e' : Edge N // e' = e} ↦ μ))
        ∂(Measure.pi fun _ : {e' : Edge N // e' ≠ e} ↦ μ) := by
    refine integral_congr_ae (ae_of_all _ fun q₂ ↦ ?_)
    dsimp only
    conv_lhs => rw [← hmap1]
    rw [integral_map (measurable_pi_apply _).aemeasurable
      ((hf_cont.comp (hsplit_cont.comp
        (Continuous.prodMk (continuous_pi fun _ ↦ continuous_id)
          continuous_const))).aestronglyMeasurable)]
    refine integral_congr_ae (ae_of_all _ fun q₁ ↦
      congrArg (fun q₁' : {e' : Edge N // e' = e} → ℝ ↦ f (eSplit.symm (q₁', q₂))) ?_)
    ext ⟨e', he'⟩
    subst he'
    rfl
  rw [hleft]
  convert (integral_integral_swap (f := fun q₁ q₂ ↦ f (eSplit.symm (q₁, q₂)))
    (hint2.congr (ae_of_all _ fun ⟨_, _⟩ ↦ rfl))).symm

private theorem continuous_singleEdgeExpect_pair (N r : ℕ) (e : Edge N)
    (A : (Fin r → SpinConfig N) → ℝ) :
    Continuous (fun p : Coupling N × ℝ ↦ singleEdgeExpect N r p.1 e A p.2) := by
  change Continuous (fun p : Coupling N × ℝ ↦ replicaExpect N r (Function.update p.1 e p.2) A)
  refine (continuous_replicaExpect N r A).comp (continuous_pi fun e' ↦ ?_)
  by_cases he : e' = e
  · subst he
    simp only [Function.update_self]
    exact continuous_snd
  · simp only [Function.update_of_ne he]
    exact (continuous_apply e').comp continuous_fst

private theorem continuous_integral_coupling_param {N : ℕ}
    (f : Coupling N → ℝ → ℝ) (hf : Continuous (fun p : Coupling N × ℝ ↦ f p.1 p.2))
    (C : ℝ) (hC : ∀ J x, |f J x| ≤ C) (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀] :
    Continuous (fun J : Coupling N ↦ ∫ x : ℝ, f J x ∂μ₀) :=
  continuous_integral_param
    (fun J ↦ (hf.comp
      ((continuous_const (y := J)).prodMk (continuous_id (X := ℝ)))).aestronglyMeasurable)
    (fun x ↦ hf.comp ((continuous_id (X := Coupling N)).prodMk (continuous_const (y := x))))
    C hC

/-- Lemma 2: Positive comparison along the mixture interpolation
$\rho_s = (1 - s)\gamma + s\nu$. For every $r \ge 1$ and $b \ge 1$, there exists
$L_{r,b} \ge 0$ such that for every bounded symmetric variance-one law $\nu$ supported on
$[-b, b]$, every $N \ge 2$, every nonnegative observable $A \ge 0$, and every $s \in [0, 1]$,
$$e^{-L_{r,b} s} F_0(A) \le F_s(A) \le e^{L_{r,b} s} F_0(A).$$ -/
theorem positive_comparison_mixture (r : ℕ) (b : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ {N : ℕ}, 2 ≤ N →
      ∀ {ν : ProbabilityMeasure ℝ}, IsBoundedSymmetricUnitVar b ν →
      ∀ {A : (Fin r → SpinConfig N) → ℝ}, (∀ σ, 0 ≤ A σ) →
      ∀ (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1),
        Real.exp (-L * s) * mixtureExpect N r 0 le_rfl zero_le_one ν A ≤
          mixtureExpect N r s hs0 hs1 ν A ∧
        mixtureExpect N r s hs0 hs1 ν A ≤
          Real.exp (L * s) * mixtureExpect N r 0 le_rfl zero_le_one ν A := by
  have hD4 : 0 ≤ replicaDerivativeBound r 4 := replicaDerivativeBound_nonneg r 4
  generalize hbpos_def : max b 1 = bpos
  generalize hM_def : posCompM r bpos = M
  generalize hm_def : posCompm r bpos = m
  have hm_pos : 0 < m := hm_def ▸ posCompm_pos r bpos
  have hM_nonneg : 0 ≤ M := hM_def ▸ posCompM_nonneg r bpos
  generalize hL_def : replicaDerivativeBound r 4 * M / (48 * m) = L
  have hL_nonneg : 0 ≤ L := hL_def ▸ div_nonneg (mul_nonneg hD4 hM_nonneg) (by linarith)
  refine ⟨L, hL_nonneg, fun {N} hN {ν} hν {A} hA s hs0 hs1 ↦ ?_⟩
  generalize ha_def : (Real.sqrt N)⁻¹ = a
  have hcard_a4 : (Fintype.card (Edge N) : ℝ) * a ^ 4 ≤ 1 / 2 := by
    have hsq : a ^ 2 = (N : ℝ)⁻¹ := by
      rw [← ha_def, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    have ha4 : a ^ 4 = ((N : ℝ)⁻¹) ^ 2 := by
      calc a ^ 4 = (a ^ 2) ^ 2 := by ring
        _ = ((N : ℝ)⁻¹) ^ 2 := by rw [hsq]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hN
    have h2card : 2 * (Fintype.card (Edge N) : ℝ) ≤ (N : ℝ) ^ 2 := by
      exact_mod_cast two_mul_card_edge_le_sq N
    rw [ha4]
    calc (Fintype.card (Edge N) : ℝ) * ((N : ℝ)⁻¹) ^ 2
        = (2 * (Fintype.card (Edge N) : ℝ)) / (2 * (N : ℝ) ^ 2) := by
          field_simp [hNpos.ne']
      _ ≤ (N : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right h2card (by positivity)
      _ = 1 / 2 := by field_simp [hNpos.ne']
  let F : ℝ → ℝ := fun t ↦
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then mixtureExpect N r t ht.1 ht.2 ν A else 0
  have hF_nonneg : ∀ t : ℝ, 0 ≤ F t := fun t ↦ by
    dsimp only [F]
    split_ifs with ht
    · exact integral_nonneg fun J ↦ replicaExpect_nonneg hA
    · exact le_rfl
  have hF_deriv_bound : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), |deriv F t| ≤ L * F t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hd := hasDerivAt_mixtureExpect N r ν A ht
    rw [hd.deriv]
    have hF_eq : F t = mixtureExpect N r t ht.1.le ht.2.le ν A := by
      dsimp only [F]
      exact dite_eq_left ht_icc
    rw [hF_eq]
    let μ_prod : Measure (Coupling N) :=
      ((iidDisorder N (mixtureLaw t ht.1.le ht.2.le ν) : ProbabilityMeasure (Coupling N)) :
        Measure (Coupling N))
    have hsum_bound :
        |∑ e : Edge N,
          ∫ J : Coupling N,
            ((∫ x : ℝ, singleEdgeExpect N r J e A x ∂(ν : Measure ℝ)) -
              (∫ x : ℝ, singleEdgeExpect N r J e A x ∂gaussianReal 0 1)) ∂μ_prod| ≤
        ∑ e : Edge N,
          (replicaDerivativeBound r 4 * a ^ 4 / 24 * M * m⁻¹) *
            mixtureExpect N r t ht.1.le ht.2.le ν A := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
      have h_single_cont := continuous_singleEdgeExpect_pair N r e A
      have hint_diff : Integrable (fun J : Coupling N ↦
          |(∫ x : ℝ, singleEdgeExpect N r J e A x ∂(ν : Measure ℝ)) -
            (∫ x : ℝ, singleEdgeExpect N r J e A x ∂gaussianReal 0 1)|) μ_prod := by
        have hc1 := continuous_integral_coupling_param (fun J x ↦ singleEdgeExpect N r J e A x)
          h_single_cont (obsSupNorm A) (fun _ _ ↦ abs_replicaExpect_le_obsSupNorm N r _ A)
          (ν : Measure ℝ)
        have hc2 := continuous_integral_coupling_param (fun J x ↦ singleEdgeExpect N r J e A x)
          h_single_cont (obsSupNorm A) (fun _ _ ↦ abs_replicaExpect_le_obsSupNorm N r _ A)
          (gaussianReal 0 1)
        refine Integrable.of_bound (hc1.sub hc2).norm.aestronglyMeasurable
          (obsSupNorm A + obsSupNorm A) (ae_of_all _ fun J ↦ ?_)
        rw [Real.norm_eq_abs, abs_abs]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · calc |∫ x : ℝ, singleEdgeExpect N r J e A x ∂(ν : Measure ℝ)|
              ≤ ∫ x : ℝ, |singleEdgeExpect N r J e A x| ∂(ν : Measure ℝ) :=
                abs_integral_le_integral_abs
            _ ≤ ∫ _ : ℝ, obsSupNorm A ∂(ν : Measure ℝ) :=
                integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
                  (ae_of_all _ fun _ ↦ abs_replicaExpect_le_obsSupNorm N r _ A)
            _ = obsSupNorm A := by simp
        · calc |∫ x : ℝ, singleEdgeExpect N r J e A x ∂gaussianReal 0 1|
              ≤ ∫ x : ℝ, |singleEdgeExpect N r J e A x| ∂gaussianReal 0 1 :=
                abs_integral_le_integral_abs
            _ ≤ ∫ _ : ℝ, obsSupNorm A ∂gaussianReal 0 1 :=
                integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
                  (ae_of_all _ fun _ ↦ abs_replicaExpect_le_obsSupNorm N r _ A)
            _ = obsSupNorm A := by simp
      have hint_g0 : Integrable (fun J : Coupling N ↦
          replicaDerivativeBound r 4 * a ^ 4 / 24 * M * singleEdgeExpect N r J e A 0) μ_prod :=
        Integrable.of_bound
          ((h_single_cont.comp
            ((continuous_id (X := Coupling N)).prodMk
              (continuous_const (y := (0 : ℝ))))).const_mul _).aestronglyMeasurable
          (replicaDerivativeBound r 4 * a ^ 4 / 24 * M * obsSupNorm A)
          (ae_of_all _ fun J ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (abs_replicaExpect_le_obsSupNorm N r _ A) (by positivity))
      have hint_rho : Integrable (fun J : Coupling N ↦
          ∫ x : ℝ, singleEdgeExpect N r J e A x ∂(mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ))
          μ_prod := by
        have hc := continuous_integral_coupling_param (fun J x ↦ singleEdgeExpect N r J e A x)
          h_single_cont (obsSupNorm A) (fun _ _ ↦ abs_replicaExpect_le_obsSupNorm N r _ A)
          (mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ)
        refine Integrable.of_bound hc.aestronglyMeasurable (obsSupNorm A) (ae_of_all _ fun J ↦ ?_)
        rw [Real.norm_eq_abs]
        calc |∫ x : ℝ, singleEdgeExpect N r J e A x
                ∂(mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ)|
            ≤ ∫ x : ℝ, |singleEdgeExpect N r J e A x|
                ∂(mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ) :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _ : ℝ, obsSupNorm A ∂(mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ) :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
                (ae_of_all _ fun _ ↦ abs_replicaExpect_le_obsSupNorm N r _ A)
          _ = obsSupNorm A := by simp
      calc |∫ J : Coupling N,
              ((∫ x : ℝ, singleEdgeExpect N r J e A x ∂(ν : Measure ℝ)) -
                (∫ x : ℝ, singleEdgeExpect N r J e A x ∂gaussianReal 0 1)) ∂μ_prod|
          ≤ ∫ J : Coupling N,
              |(∫ x : ℝ, singleEdgeExpect N r J e A x ∂(ν : Measure ℝ)) -
                (∫ x : ℝ, singleEdgeExpect N r J e A x ∂gaussianReal 0 1)| ∂μ_prod :=
            abs_integral_le_integral_abs
        _ ≤ ∫ J : Coupling N,
              replicaDerivativeBound r 4 * a ^ 4 / 24 * M * singleEdgeExpect N r J e A 0 ∂μ_prod :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hint_g0
              (ae_of_all _ fun J ↦ by
                rw [← ha_def, ← hM_def]
                have hbd := singleEdge_diff_bound hN hν hA J e
                rw [hbpos_def] at hbd
                exact hbd)
        _ ≤ ∫ J : Coupling N,
              (replicaDerivativeBound r 4 * a ^ 4 / 24 * M * m⁻¹) *
                (∫ x : ℝ, singleEdgeExpect N r J e A x
                  ∂(mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ)) ∂μ_prod := by
            refine integral_mono_of_nonneg (ae_of_all _ fun J ↦ by
              have : 0 ≤ singleEdgeExpect N r J e A 0 := replicaExpect_nonneg hA
              positivity) (hint_rho.const_mul _) (ae_of_all _ fun J ↦ ?_)
            have hg0_le : singleEdgeExpect N r J e A 0 ≤
                m⁻¹ * ∫ x : ℝ, singleEdgeExpect N r J e A x
                  ∂(mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ) := by
              rw [inv_mul_eq_div, le_div_iff₀' hm_pos, ← hm_def]
              have hlow := singleEdge_low_bound hN hν hA t ht.1.le ht.2.le J e
              rw [hbpos_def] at hlow
              exact hlow
            calc replicaDerivativeBound r 4 * a ^ 4 / 24 * M * singleEdgeExpect N r J e A 0
                ≤ replicaDerivativeBound r 4 * a ^ 4 / 24 * M *
                    (m⁻¹ * ∫ x : ℝ, singleEdgeExpect N r J e A x
                      ∂(mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ)) :=
                  mul_le_mul_of_nonneg_left hg0_le (by positivity)
              _ = (replicaDerivativeBound r 4 * a ^ 4 / 24 * M * m⁻¹) *
                    ∫ x : ℝ, singleEdgeExpect N r J e A x
                      ∂(mixtureLaw t ht.1.le ht.2.le ν : Measure ℝ) := by ring
        _ = (replicaDerivativeBound r 4 * a ^ 4 / 24 * M * m⁻¹) *
              mixtureExpect N r t ht.1.le ht.2.le ν A := by
            rw [integral_const_mul, singleEdge_mixture_marg t ht.1.le ht.2.le e]
    refine hsum_bound.trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hF_t_nonneg : 0 ≤ mixtureExpect N r t ht.1.le ht.2.le ν A := by
      rw [← hF_eq]; exact hF_nonneg t
    calc (Fintype.card (Edge N) : ℝ) *
            ((replicaDerivativeBound r 4 * a ^ 4 / 24 * M * m⁻¹) *
              mixtureExpect N r t ht.1.le ht.2.le ν A)
        = ((Fintype.card (Edge N) : ℝ) * a ^ 4) *
            (replicaDerivativeBound r 4 * M / (24 * m)) *
            mixtureExpect N r t ht.1.le ht.2.le ν A := by
          field_simp [hm_pos.ne']
      _ ≤ (1 / 2) * (replicaDerivativeBound r 4 * M / (24 * m)) *
            mixtureExpect N r t ht.1.le ht.2.le ν A :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcard_a4
              (div_nonneg (mul_nonneg hD4 hM_nonneg) (by linarith)))
            hF_t_nonneg
      _ = L * mixtureExpect N r t ht.1.le ht.2.le ν A := by
          rw [← hL_def]; ring
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1) := continuousOn_mixtureExpect N r ν A
  have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0, hs1⟩
  have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hF0_eq : F 0 = mixtureExpect N r 0 le_rfl zero_le_one ν A := by
    dsimp only [F]
    exact dite_eq_left h0_icc
  have hFs_eq : F s = mixtureExpect N r s hs0 hs1 ν A := by
    dsimp only [F]
    exact dite_eq_left hs_icc
  have h_upper : F s ≤ Real.exp (L * s) * F 0 := by
    let φ : ℝ → ℝ := fun t ↦ Real.exp (-L * t) * F t
    have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hF_cont
    have hdφ_pt : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt φ
        ((Real.exp (-L * t) * (-L * 1)) * F t + Real.exp (-L * t) * deriv F t) t := fun t ht ↦ by
      have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by rw [interior_Icc] at ht; exact ht
      have hd_mix := hasDerivAt_mixtureExpect N r ν A ht'
      have hdF : HasDerivAt F (deriv F t) t := by
        rw [hd_mix.deriv]
        exact hd_mix
      exact (((hasDerivAt_id t).const_mul (-L)).exp).mul hdF
    have hφ_diff : DifferentiableOn ℝ φ (interior (Set.Icc (0 : ℝ) 1)) := fun t ht ↦
      (hdφ_pt t ht).differentiableAt.differentiableWithinAt
    have hφ_nonpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), deriv φ t ≤ 0 := fun t ht ↦ by
      rw [(hdφ_pt t ht).deriv]
      have hderiv_le : deriv F t ≤ L * F t := (abs_le.mp (hF_deriv_bound t ht)).2
      nlinarith [Real.exp_pos (-L * t)]
    have hφ_anti := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) hφ_cont hφ_diff hφ_nonpos
    have hφ_le : φ s ≤ φ 0 := hφ_anti h0_icc hs_icc hs0
    dsimp only [φ] at hφ_le
    simp only [mul_zero, Real.exp_zero, one_mul] at hφ_le
    calc F s = Real.exp (L * s) * (Real.exp (-L * s) * F s) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (L * s) * F 0 :=
          mul_le_mul_of_nonneg_left hφ_le (Real.exp_nonneg _)
  have h_lower : Real.exp (-L * s) * F 0 ≤ F s := by
    let ψ : ℝ → ℝ := fun t ↦ Real.exp (L * t) * F t
    have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hF_cont
    have hdψ_pt : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt ψ
        ((Real.exp (L * t) * (L * 1)) * F t + Real.exp (L * t) * deriv F t) t := fun t ht ↦ by
      have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by rw [interior_Icc] at ht; exact ht
      have hd_mix := hasDerivAt_mixtureExpect N r ν A ht'
      have hdF : HasDerivAt F (deriv F t) t := by
        rw [hd_mix.deriv]
        exact hd_mix
      exact (((hasDerivAt_id t).const_mul L).exp).mul hdF
    have hψ_diff : DifferentiableOn ℝ ψ (interior (Set.Icc (0 : ℝ) 1)) := fun t ht ↦
      (hdψ_pt t ht).differentiableAt.differentiableWithinAt
    have hψ_nonneg : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ deriv ψ t := fun t ht ↦ by
      rw [(hdψ_pt t ht).deriv]
      have hderiv_ge : -(L * F t) ≤ deriv F t := (abs_le.mp (hF_deriv_bound t ht)).1
      nlinarith [Real.exp_pos (L * t)]
    have hψ_mono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) hψ_cont hψ_diff hψ_nonneg
    have hψ_le : ψ 0 ≤ ψ s := hψ_mono h0_icc hs_icc hs0
    dsimp only [ψ] at hψ_le
    simp only [mul_zero, Real.exp_zero, one_mul] at hψ_le
    calc Real.exp (-L * s) * F 0 ≤ Real.exp (-L * s) * (Real.exp (L * s) * F s) :=
          mul_le_mul_of_nonneg_left hψ_le (Real.exp_nonneg _)
      _ = F s := by
          rw [← mul_assoc, ← Real.exp_add]; simp
  rw [← hF0_eq, ← hFs_eq]
  exact ⟨h_lower, h_upper⟩

end Papers.arxiv_2609_14273
