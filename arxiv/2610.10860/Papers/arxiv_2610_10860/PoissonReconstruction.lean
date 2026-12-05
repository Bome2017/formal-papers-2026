module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan A. Judd, Amedeo Roberto Esposito,
   "On the Impossibility of Estimating the Average Mixing Time", arXiv:2610.10860,
   https://arxiv.org/abs/2610.10860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10860.PoissonParity

import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Product Total-Variation Subadditivity and Poisson–Multinomial Reconstruction

Section 4.2.4 (second part): `tvDist_map_le`, `tvDist_prod_le`, `tvDist_pi_le_sum`,
`pi_poissonParityMixture_tvDist_lt`, `poissonSeqLaw`, `seqHist`, `histFinset`,
`poissonHistReconKernel`, and `poissonHistReconKernel_comp_pi_poissonParityMixture`.
-/

public section

open scoped BigOperators NNReal ENNReal Nat
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2610_10860

/-! ### 1. Product TV subadditivity and Poisson–multinomial sufficiency/reconstruction -/
section ProductTVAndReconstruction

/-- Data-processing inequality for `etvDist` under measurable maps. -/
theorem etvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α → β} (hf : Measurable f) :
    etvDist (μ.map f) (ν.map f) ≤ etvDist μ ν := by
  rw [etvDist_eq_iSup_sub_add_iSup_sub, etvDist_eq_iSup_sub_add_iSup_sub]
  refine add_le_add ?_ ?_ <;> refine iSup₂_le fun B hB ↦ ?_ <;>
    rw [Measure.map_apply hf hB, Measure.map_apply hf hB]
  · exact le_iSup₂ (f := fun A _ ↦ μ A - ν A) (f ⁻¹' B) (hf hB)
  · exact le_iSup₂ (f := fun A _ ↦ ν A - μ A) (f ⁻¹' B) (hf hB)

/-- Data-processing inequality for `tvDist` under measurable maps. -/
theorem tvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α → β} (hf : Measurable f) :
    MeasureTheory.tvDist (μ.map f) (ν.map f) ≤ MeasureTheory.tvDist μ ν :=
  ENNReal.toReal_mono (etvDist_ne_top μ ν) (etvDist_map_le μ ν hf)

private lemma tvDist_prod_le_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ μ₂ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν] :
    MeasureTheory.tvDist (μ₁.prod ν) (μ₂.prod ν) ≤ MeasureTheory.tvDist μ₁ μ₂ := by
  let κ : Kernel α (α × β) := Kernel.id ×ₖ Kernel.const α ν
  have hcomp (μ : Measure α) [IsProbabilityMeasure μ] : κ ∘ₘ μ = μ.prod ν := by
    ext s hs; rw [Measure.bind_apply hs κ.aemeasurable, Measure.prod_apply hs]
    exact lintegral_congr fun a ↦ by rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hs]
  rw [← hcomp μ₁, ← hcomp μ₂]; exact tvDist_comp_le κ (by simp)

/-- Subadditivity of `tvDist` for independent product probability measures. -/
theorem tvDist_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ μ₂ : Measure α) (ν₁ ν₂ : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    MeasureTheory.tvDist (μ₁.prod ν₁) (μ₂.prod ν₂) ≤
      MeasureTheory.tvDist μ₁ μ₂ + MeasureTheory.tvDist ν₁ ν₂ := by
  have hright : MeasureTheory.tvDist (μ₂.prod ν₁) (μ₂.prod ν₂) ≤ MeasureTheory.tvDist ν₁ ν₂ := by
    rw [show μ₂.prod ν₁ = (ν₁.prod μ₂).map Prod.swap from Measure.prod_swap.symm,
      show μ₂.prod ν₂ = (ν₂.prod μ₂).map Prod.swap from Measure.prod_swap.symm]
    exact (tvDist_map_le _ _ measurable_swap).trans (tvDist_prod_le_left ν₁ ν₂ μ₂)
  exact (tvDist_triangle (μ₁.prod ν₁) (μ₂.prod ν₁) (μ₂.prod ν₂)).trans
    (add_le_add (tvDist_prod_le_left μ₁ μ₂ ν₁) hright)

private lemma tvDist_pi_fin_le :
    ∀ {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)] (μ ν : ∀ i, Measure (X i))
      [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)],
      MeasureTheory.tvDist (Measure.pi μ) (Measure.pi ν) ≤
        ∑ i : Fin n, MeasureTheory.tvDist (μ i) (ν i)
  | 0, _, _, μ, ν, _, _ => by simp [Subsingleton.elim μ ν]
  | n + 1, X, _, μ, ν, _, _ => by
      let e := MeasurableEquiv.piFinSuccAbove X 0
      have hm (ξ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (ξ i)] :
          Measure.pi ξ = ((ξ 0).prod (Measure.pi fun i : Fin n ↦ ξ (Fin.succAbove 0 i))).map
            e.symm := (measurePreserving_piFinSuccAbove ξ 0).symm.map_eq.symm
      rw [hm μ, hm ν]
      exact ((tvDist_map_le _ _ e.symm.measurable).trans ((tvDist_prod_le _ _ _ _).trans
        (add_le_add le_rfl (tvDist_pi_fin_le (fun i ↦ μ (Fin.succAbove 0 i))
          (fun i ↦ ν (Fin.succAbove 0 i)))))).trans_eq (by rw [Fin.sum_univ_succ]; rfl)

/-- Tensorization of total variation distance over any finite product of probability measures. -/
theorem tvDist_pi_le_sum {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ ν : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] :
    MeasureTheory.tvDist (Measure.pi μ) (Measure.pi ν) ≤
      ∑ i : ι, MeasureTheory.tvDist (μ i) (ν i) := by
  let e := Fintype.equivFin ι; let em := MeasurableEquiv.piCongrLeft α e.symm
  have hm (ξ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (ξ i)] :
      Measure.pi ξ = (Measure.pi fun k : Fin (Fintype.card ι) ↦ ξ (e.symm k)).map em :=
    (measurePreserving_piCongrLeft ξ e.symm).map_eq.symm
  rw [hm μ, hm ν]
  exact (tvDist_map_le _ _ em.measurable).trans ((tvDist_pi_fin_le _ _).trans_eq
    (Equiv.sum_comp e.symm fun i ↦ MeasureTheory.tvDist (μ i) (ν i)))

/-- Combined product-block total-variation upper bound `(eq:loc-product-TV-spine)`. -/
theorem pi_poissonParityMixture_tvDist_lt {M : ℕ} (hM : 1 ≤ M) {lam τ h : ℝ} (hlam : 0 ≤ lam)
    (hτ0 : -1 < τ) (hτ1 : τ < 1) (hh0 : 0 ≤ h) (hlo : -1 ≤ τ - h) (hhi : τ + h ≤ 1)
    {ν₀ ν₁ : Measure ℝ} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hν₀ : ν₀ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (hν₁ : ν₁ (Set.Icc (-1 : ℝ) 1)ᶜ = 0)
    (hmom : ∀ j : ℕ, j ≤ 2 * Nat.ceil (2 * Real.log (40 * (M : ℝ))) →
      ∫ z, z ^ j ∂ν₀ = ∫ z, z ^ j ∂ν₁)
    (hu : (lam / (1 - τ ^ 2)) * h ^ 2 ≤
      ((2 * Nat.ceil (2 * Real.log (40 * (M : ℝ))) : ℕ) : ℝ) / (32 * Real.exp 1)) :
    (1 / 2 : ℝ) * MeasureTheory.tvDist
      (Measure.pi fun _ : Fin M ↦ poissonParityMixture lam τ h ν₀)
      (Measure.pi fun _ : Fin M ↦ poissonParityMixture lam τ h ν₁) < 1 / 80 := by
  let ℓ := 2 * Nat.ceil (2 * Real.log (40 * (M : ℝ)))
  have _ := isProbabilityMeasure_poissonParityMixture hlam hτ0 hτ1 hh0 hlo hhi hν₀
  have _ := isProbabilityMeasure_poissonParityMixture hlam hτ0 hτ1 hh0 hlo hhi hν₁
  have hpi := tvDist_pi_le_sum (fun _ : Fin M ↦ poissonParityMixture lam τ h ν₀)
    (fun _ : Fin M ↦ poissonParityMixture lam τ h ν₁)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hpi
  have htail := Real.sqrt_le_sqrt (factorial_tail_le_two_mul_thirtyTwo_pow
    (mul_nonneg (div_nonneg hlam (by nlinarith)) (sq_nonneg h)) hu)
  rw [Real.sqrt_mul (by norm_num)] at htail
  have hmul := mul_le_mul_of_nonneg_left ((poissonParityMixture_tvDist_le_factorial_tail
    hlam hτ0 hτ1 hh0 hlo hhi hν₀ hν₁ (ℓ := ℓ) hmom).trans htail) (Nat.cast_nonneg M)
  exact (show (1 / 2 : ℝ) * MeasureTheory.tvDist
      (Measure.pi fun _ : Fin M ↦ poissonParityMixture lam τ h ν₀)
      (Measure.pi fun _ : Fin M ↦ poissonParityMixture lam τ h ν₁) ≤
      √2 * (M : ℝ) * √((32 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ))) by nlinarith).trans_lt
    (sqrt_two_mul_M_mul_thirtyTwo_pow_lt hM)

/-- Measurability of the sigma injection `w ↦ ⟨k, w⟩` into `(n : ℕ) × (Fin n → A)`. -/
lemma measurable_sigma_mk {A : Type*} [MeasurableSpace A] (k : ℕ) :
    Measurable (fun w : Fin k → A ↦ (⟨k, w⟩ : (n : ℕ) × (Fin n → A))) :=
  fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mp hs k

/-- Singleton measurability in `(n : ℕ) × (Fin n → A)`. -/
lemma measurableSet_singleton_sigma {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] (k : ℕ) (w : Fin k → A) :
    MeasurableSet ({⟨k, w⟩} : Set ((n : ℕ) × (Fin n → A))) := by
  refine MeasurableSpace.measurableSet_iInf.mpr fun n ↦ ?_
  rcases eq_or_ne n k with rfl | hne
  · change MeasurableSet ((fun u : Fin n → A ↦ (⟨n, u⟩ : (m : ℕ) × (Fin m → A))) ⁻¹' {⟨n, w⟩})
    rw [show (fun u : Fin n → A ↦ (⟨n, u⟩ : (m : ℕ) × (Fin m → A))) ⁻¹' {⟨n, w⟩} = {w} by
      ext u; simp]
    exact measurableSet_singleton w
  · change MeasurableSet ((fun u : Fin n → A ↦ (⟨n, u⟩ : (m : ℕ) × (Fin m → A))) ⁻¹' {⟨k, w⟩})
    rw [show (fun u : Fin n → A ↦ (⟨n, u⟩ : (m : ℕ) × (Fin m → A))) ⁻¹' {⟨k, w⟩} = ∅ by
      ext u; simp [hne]]
    exact MeasurableSet.empty

private lemma measurableSingletonClass_sum {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] :
    MeasurableSingletonClass (α ⊕ β) :=
  ⟨by rintro (a | b) <;> rw [← Set.image_singleton]
      · exact (measurableSet_singleton a).inl_image
      · exact (measurableSet_singleton b).inr_image⟩

/-- Kernel mapping sequence length `k` to the i.i.d. product law `q^⊗k` on `(n : ℕ) × (Fin n → A)`.
-/
noncomputable def iidSeqKernel {A : Type*} [MeasurableSpace A] (q : Measure A) :
    Kernel ℕ ((k : ℕ) × (Fin k → A)) :=
  Kernel.mk (fun k ↦ (Measure.pi fun _ : Fin k ↦ q).map
    (fun w : Fin k → A ↦ (⟨k, w⟩ : (n : ℕ) × (Fin n → A)))) Measurable.of_discrete
lemma iidSeqKernel_def {A : Type*} [MeasurableSpace A] (q : Measure A) :
    iidSeqKernel q = Kernel.mk (fun k ↦ (Measure.pi fun _ : Fin k ↦ q).map
      (fun w : Fin k → A ↦ (⟨k, w⟩ : (n : ℕ) × (Fin n → A)))) Measurable.of_discrete := by
  rw [iidSeqKernel]
instance instIsMarkovKernelIidSeqKernel {A : Type*} [MeasurableSpace A] (q : Measure A)
    [IsProbabilityMeasure q] : IsMarkovKernel (iidSeqKernel q) :=
  ⟨fun k ↦ ⟨by simp [iidSeqKernel, Measure.map_apply (measurable_sigma_mk k) MeasurableSet.univ]⟩⟩

/-- Poissonized i.i.d. sequence law on `(k : ℕ) × (Fin k → A)`. -/
noncomputable def poissonSeqLaw (r : ℝ≥0) {A : Type*} [MeasurableSpace A] (q : Measure A) :
    Measure ((k : ℕ) × (Fin k → A)) := iidSeqKernel q ∘ₘ poissonMeasure r
lemma poissonSeqLaw_def (r : ℝ≥0) {A : Type*} [MeasurableSpace A] (q : Measure A) :
    poissonSeqLaw r q = iidSeqKernel q ∘ₘ poissonMeasure r := by rw [poissonSeqLaw]
instance instIsProbabilityMeasurePoissonSeqLaw (r : ℝ≥0) {A : Type*} [MeasurableSpace A]
    (q : Measure A) [IsProbabilityMeasure q] : IsProbabilityMeasure (poissonSeqLaw r q) := by
  rw [poissonSeqLaw_def]; infer_instance

/-- Singleton probability of `(k, w)` under `poissonSeqLaw`. -/
theorem poissonSeqLaw_singleton (r : ℝ≥0) {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] (q : Measure A) [IsProbabilityMeasure q]
    (k : ℕ) (w : Fin k → A) :
    poissonSeqLaw r q {⟨k, w⟩} = poissonMeasure r {k} * ∏ i : Fin k, q {w i} := by
  rw [poissonSeqLaw_def, Measure.bind_apply (measurableSet_singleton_sigma k w)
    (Kernel.aemeasurable _), lintegral_countable']
  have hsingle (n : ℕ) :
      iidSeqKernel q n {⟨k, w⟩} = if n = k then ∏ i : Fin k, q {w i} else 0 := by
    simp only [iidSeqKernel_def, Kernel.coe_mk,
      Measure.map_apply (measurable_sigma_mk n) (measurableSet_singleton_sigma k w)]
    rcases eq_or_ne n k with rfl | hne
    · simp [show (fun u : Fin n → A ↦ (⟨n, u⟩ : (m : ℕ) × (Fin m → A))) ⁻¹' {⟨n, w⟩} = {w} by
        ext u; simp, Measure.pi_singleton]
    · simp [show (fun u : Fin n → A ↦ (⟨n, u⟩ : (m : ℕ) × (Fin m → A))) ⁻¹' {⟨k, w⟩} = ∅ by
        ext u; simp [hne], hne]
  simp_rw [hsingle, ite_mul, zero_mul, tsum_ite_eq, mul_comm]

/-- Histogram of occurrences of symbols in a finite sequence `w : Fin k → α`. -/
def seqHist {k : ℕ} {α : Type*} [DecidableEq α] (w : Fin k → α) (a : α) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ w i = a).card
lemma seqHist_def {k : ℕ} {α : Type*} [DecidableEq α] (w : Fin k → α) (a : α) :
    seqHist w a = (Finset.univ.filter fun i : Fin k ↦ w i = a).card := by rw [seqHist]
private lemma sum_seqHist {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (w : Fin k → α) :
    ∑ a : α, seqHist w a = k := by
  simpa only [seqHist_def, Finset.mem_univ, Finset.filter_true, Finset.card_univ,
    Fintype.card_fin] using Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Fin k)) (Finset.univ : Finset α) w

/-- Finset of length-`∑ c` sequences having prescribed symbol histogram `c : α → ℕ`. -/
def histFinset {α : Type*} [Fintype α] [DecidableEq α] (c : α → ℕ) :
    Finset (Fin (∑ a : α, c a) → α) := Finset.univ.filter fun w ↦ seqHist w = c
lemma histFinset_def {α : Type*} [Fintype α] [DecidableEq α] (c : α → ℕ) :
    histFinset c = Finset.univ.filter fun w ↦ seqHist w = c := by rw [histFinset]

private lemma histFinset_card_aux {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (k : ℕ) (c : α → ℕ), ∑ a : α, c a = k →
      (Finset.univ.filter fun w : Fin k → α ↦ seqHist w = c).card =
        Nat.multinomial Finset.univ c
  | 0, c, hc => by
      have hc0 : ∀ a, c a = 0 := fun a ↦ Nat.eq_zero_of_le_zero
        (hc ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a))
      rw [Finset.filter_eq_self.mpr (fun w _ ↦ funext fun a ↦ by simp [seqHist_def, hc0 a]),
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
      simp [Nat.multinomial, hc0]
  | n + 1, c, hc => by
      let S_pos := Finset.univ.filter fun a : α ↦ 0 < c a
      let part (a : α) := Finset.univ.filter fun u : Fin n → α ↦
        seqHist u = Function.update c a (c a - 1)
      have hseq (w : Fin (n + 1) → α) (x : α) :
          seqHist w x = (if w 0 = x then 1 else 0) + seqHist (Fin.tail w) x := by
        simp only [seqHist_def, Finset.card_filter, Fin.sum_univ_succ]; rfl
      have hcard_eq : (Finset.univ.filter fun w : Fin (n + 1) → α ↦ seqHist w = c).card =
          ∑ a ∈ S_pos, (part a).card := by
        refine (Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ.filter fun w : Fin (n + 1) → α ↦ seqHist w = c) (t := S_pos)
          (f := fun w ↦ w 0) fun w hw ↦ by
            have hw' : seqHist w = c := by simpa using hw
            change w 0 ∈ S_pos; rw [Finset.mem_filter, ← hw', hseq]; simp).trans
          (Finset.sum_congr rfl fun a ha ↦ ?_)
        have ha_pos : 0 < c a := (Finset.mem_filter.mp ha).2
        refine Finset.card_bij (fun w _ ↦ Fin.tail w) (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ htl ↦ ?_)
          (fun u hu ↦ ?_)
        · simp only [part, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          ext x; have hx := congr_fun hw.1 x; rw [hseq, hw.2] at hx
          by_cases hxa : x = a
          · subst hxa; simp only [↓reduceIte, Function.update_self] at hx ⊢; omega
          · simp only [Ne.symm hxa, ↓reduceIte, zero_add, Function.update_of_ne hxa] at hx ⊢
            exact hx
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
          ext i; exact Fin.cases (hw₁.2.trans hw₂.2.symm) (fun j ↦ congr_fun htl j) i
        · simp only [part, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have hcons : seqHist (Fin.cons a u) = c := by
            ext x; rw [hseq, Fin.cons_zero, Fin.tail_cons, hu]
            by_cases hxa : x = a
            · subst hxa; simp only [↓reduceIte, Function.update_self]; omega
            · simp only [Ne.symm hxa, ↓reduceIte, zero_add, Function.update_of_ne hxa]
          exact ⟨Fin.cons a u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hcons⟩, by simp⟩, by simp⟩
      have hupd_sum (a : α) (ha : 0 < c a) : ∑ x : α, Function.update c a (c a - 1) x = n := by
        have h1 : c a + ∑ x ∈ Finset.univ.erase a, c x = n + 1 := by
          rw [Finset.add_sum_erase Finset.univ c (Finset.mem_univ a), hc]
        have h2 : c a - 1 + ∑ x ∈ Finset.univ.erase a, c x =
            ∑ x : α, Function.update c a (c a - 1) x := by
          have h := Finset.add_sum_erase Finset.univ (Function.update c a (c a - 1))
            (Finset.mem_univ a)
          rw [Finset.sum_congr rfl (fun x hx ↦
            Function.update_of_ne (Finset.ne_of_mem_erase hx) _ c), Function.update_self] at h
          exact h
        omega
      refine Nat.eq_of_mul_eq_mul_left
        (Finset.prod_pos (s := Finset.univ) fun x _ ↦ Nat.factorial_pos (c x)) ?_
      rw [Nat.multinomial_spec, hc, hcard_eq, Finset.mul_sum]
      have hterm (a : α) (ha : a ∈ S_pos) : (∏ x : α, (c x)!) * (part a).card = c a * n ! := by
        have ha_pos : 0 < c a := (Finset.mem_filter.mp ha).2
        have hp := Finset.mul_prod_erase Finset.univ (fun x ↦ (c x)!) (Finset.mem_univ a)
        have hp' := Finset.mul_prod_erase Finset.univ
          (fun x ↦ (Function.update c a (c a - 1) x)!) (Finset.mem_univ a)
        rw [Finset.prod_congr rfl (fun x hx ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]), Function.update_self] at hp'
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ha_pos.ne'
        have hfac : (c a)! = c a * (c a - 1)! := by rw [hm, Nat.factorial_succ]; simp
        calc (∏ x : α, (c x)!) * (part a).card
            = c a * ((∏ x : α, (Function.update c a (c a - 1) x)!) *
                Nat.multinomial Finset.univ (Function.update c a (c a - 1))) := by
                rw [histFinset_card_aux n _ (hupd_sum a ha_pos), ← hp, hfac, ← hp']; ring
          _ = c a * n ! := by rw [Nat.multinomial_spec, hupd_sum a ha_pos]
      have h0 : ∑ x ∈ Finset.univ.filter (fun a : α ↦ ¬ 0 < c a), c x * n ! = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by simp [Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hx).2]
      have hsp := Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : α ↦ 0 < c a)
        (fun a ↦ c a * n !)
      rw [h0, add_zero] at hsp
      rw [Finset.sum_congr rfl hterm, hsp, ← Finset.sum_mul, hc, Nat.factorial_succ]

/-- The cardinality of `histFinset c` equals `(∑ a, c a)! / ∏ a, (c a)!`. -/
theorem histFinset_card_eq_div_factorial {α : Type*} [Fintype α] [DecidableEq α] (c : α → ℕ) :
    (histFinset c).card = (∑ a : α, c a)! / ∏ a : α, (c a)! := by
  rw [histFinset_def]; exact histFinset_card_aux (∑ a : α, c a) c rfl

private noncomputable def uniformHistMeasure {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] (c : α → ℕ) : Measure ((k : ℕ) × (Fin k → α)) :=
  Measure.sum fun w : histFinset c ↦
    ((Nat.multinomial Finset.univ c : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac ⟨∑ a : α, c a, w.1⟩
private instance instIsProbabilityMeasureUniformHist {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] (c : α → ℕ) : IsProbabilityMeasure (uniformHistMeasure c) := by
  refine ⟨?_⟩; rw [uniformHistMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, tsum_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, histFinset_card_eq_div_factorial, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne')
    (ENNReal.natCast_ne_top _)

private lemma uniformHistMeasure_singleton {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (c : α → ℕ) (k : ℕ) (u : Fin k → α) :
    uniformHistMeasure c {⟨k, u⟩} =
      if seqHist u = c then ((Nat.multinomial Finset.univ c : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformHistMeasure, Measure.sum_apply _ (measurableSet_singleton_sigma k u)]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton_sigma k u)]
  by_cases hseq : seqHist u = c
  · have hk : ∑ a : α, c a = k := by rw [← hseq, sum_seqHist]
    subst hk; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hseq)), tsum_fintype,
      Finset.sum_eq_single ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hseq⟩⟩]
    · simp
    · intro w _ hwne
      have hne : (⟨∑ a, c a, w.1⟩ : (m : ℕ) × (Fin m → α)) ≠ ⟨∑ a, c a, u⟩ := fun h ↦ hwne
        (Subtype.ext (funext fun i ↦ congr_fun (eq_of_heq (Sigma.mk.inj h).2) i))
      simp [hne]
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hseq h)), tsum_fintype]
    exact Finset.sum_eq_zero fun w _ ↦ by
      have hne : (⟨∑ a, c a, w.1⟩ : (m : ℕ) × (Fin m → α)) ≠ ⟨k, u⟩ := by
        rintro ⟨rfl, rfl⟩; exact hseq (Finset.mem_filter.mp w.2).2
      simp [hne]

/-- Parameter-free reconstruction kernel from hidden-block parity counts `Fin M → ℕ × ℕ` to full
Poissonized sequences `(k : ℕ) × (Fin k → αFixed ⊕ (Fin M × Bool))`. -/
noncomputable def poissonHistReconKernel {αFixed : Type*} [Fintype αFixed] [DecidableEq αFixed]
    [MeasurableSpace αFixed] (M : ℕ) (r : ℝ≥0) (pFixed : αFixed → ℝ) :
    Kernel (Fin M → ℕ × ℕ) ((k : ℕ) × (Fin k → αFixed ⊕ (Fin M × Bool))) :=
  Kernel.mk (fun v ↦ (Kernel.mk (fun f : αFixed → ℕ ↦ uniformHistMeasure (Sum.elim f fun
      eb : Fin M × Bool ↦ cond eb.2 (v eb.1).1 (v eb.1).2)) Measurable.of_discrete) ∘ₘ
    (Measure.pi fun a : αFixed ↦ poissonMeasure (Real.toNNReal ((r : ℝ) * pFixed a))))
    Measurable.of_discrete

instance instIsMarkovKernelPoissonHistReconKernel {αFixed : Type*} [Fintype αFixed]
    [DecidableEq αFixed] [MeasurableSpace αFixed] (M : ℕ) (r : ℝ≥0) (pFixed : αFixed → ℝ) :
    IsMarkovKernel (poissonHistReconKernel M r pFixed) := by
  refine ⟨fun v ↦ ?_⟩
  change IsProbabilityMeasure ((Kernel.mk (fun f : αFixed → ℕ ↦ uniformHistMeasure
    (Sum.elim f fun eb : Fin M × Bool ↦ cond eb.2 (v eb.1).1 (v eb.1).2))
    Measurable.of_discrete) ∘ₘ _)
  have : IsMarkovKernel (Kernel.mk (fun f : αFixed → ℕ ↦ uniformHistMeasure
      (Sum.elim f fun eb : Fin M × Bool ↦ cond eb.2 (v eb.1).1 (v eb.1).2))
      Measurable.of_discrete) := ⟨fun _ ↦ instIsProbabilityMeasureUniformHist _⟩
  infer_instance

private lemma poissonHistReconKernel_singleton {αFixed : Type*} [Fintype αFixed]
    [DecidableEq αFixed] [MeasurableSpace αFixed] [MeasurableSingletonClass αFixed]
    (M : ℕ) (r : ℝ≥0) (pFixed : αFixed → ℝ) (v : Fin M → ℕ × ℕ) (k : ℕ)
    (w : Fin k → αFixed ⊕ (Fin M × Bool)) :
    poissonHistReconKernel M r pFixed v {⟨k, w⟩} =
      if v = (fun e ↦ (seqHist w (Sum.inr (e, true)), seqHist w (Sum.inr (e, false)))) then
        (∏ a : αFixed, poissonMeasure (Real.toNNReal ((r : ℝ) * pFixed a))
          {seqHist w (Sum.inl a)}) *
          ((Nat.multinomial Finset.univ (seqHist w) : ℕ) : ℝ≥0∞)⁻¹
      else 0 := by
  have _ := measurableSingletonClass_sum (α := αFixed) (β := Fin M × Bool)
  let fw : αFixed → ℕ := fun a ↦ seqHist w (Sum.inl a)
  let vw : Fin M → ℕ × ℕ :=
    fun e ↦ (seqHist w (Sum.inr (e, true)), seqHist w (Sum.inr (e, false)))
  let comb (f : αFixed → ℕ) :=
    Sum.elim f fun eb : Fin M × Bool ↦ cond eb.2 (v eb.1).1 (v eb.1).2
  change ((Kernel.mk (fun f : αFixed → ℕ ↦ uniformHistMeasure (comb f))
    Measurable.of_discrete) ∘ₘ (Measure.pi fun a : αFixed ↦
      poissonMeasure (Real.toNNReal ((r : ℝ) * pFixed a)))) {⟨k, w⟩} = _
  rw [Measure.bind_apply (measurableSet_singleton_sigma k w) (Kernel.aemeasurable _),
    lintegral_countable']
  simp_rw [Kernel.coe_mk, uniformHistMeasure_singleton]
  have hcond (f : αFixed → ℕ) : (seqHist w = comb f) ↔ (f = fw ∧ v = vw) :=
    ⟨fun h ↦ ⟨funext fun a ↦ (congr_fun h (Sum.inl a)).symm, funext fun e ↦
      Prod.ext (congr_fun h (Sum.inr (e, true))).symm (congr_fun h (Sum.inr (e, false))).symm⟩,
     by rintro ⟨rfl, rfl⟩; ext (a | ⟨e, b | b⟩) <;> rfl⟩
  by_cases hv : v = vw
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hv)), tsum_eq_single fw]
    · have heq : seqHist w = comb fw := (hcond fw).mpr ⟨rfl, hv⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h heq)), ← heq, Measure.pi_singleton, mul_comm]
    · intro f hf; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hf ((hcond f).mp h).1)), zero_mul]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hv h))]
    exact tsum_eq_zero_iff.mpr fun f ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hv ((hcond f).mp h).2)), zero_mul]

/-- Abstract Poisson–multinomial sufficiency and parameter-free reconstruction theorem. -/
theorem poissonHistReconKernel_comp_varCounts {αFixed : Type*} [Fintype αFixed]
    [DecidableEq αFixed] [MeasurableSpace αFixed] [MeasurableSingletonClass αFixed]
    (M : ℕ) (r : ℝ≥0) (pFixed : αFixed → ℝ) (pVar : Fin M → Bool → ℝ)
    (hp : IsProbDist (Sum.elim pFixed (fun eb : Fin M × Bool ↦ pVar eb.1 eb.2))) :
    poissonHistReconKernel M r pFixed ∘ₘ (Measure.pi fun e : Fin M ↦
        (poissonMeasure (Real.toNNReal ((r : ℝ) * pVar e true))).prod
          (poissonMeasure (Real.toNNReal ((r : ℝ) * pVar e false)))) =
      poissonSeqLaw r hp.toPMF.toMeasure := by
  have _ := measurableSingletonClass_sum (α := αFixed) (β := Fin M × Bool)
  let p := Sum.elim pFixed (fun eb : Fin M × Bool ↦ pVar eb.1 eb.2)
  let μV := Measure.pi fun e : Fin M ↦ (poissonMeasure (Real.toNNReal ((r : ℝ) * pVar e
    true))).prod (poissonMeasure (Real.toNNReal ((r : ℝ) * pVar e false)))
  refine Measure.ext_of_singleton fun ⟨k, w⟩ ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton_sigma k w) (Kernel.aemeasurable _),
    lintegral_countable']
  simp_rw [poissonHistReconKernel_singleton]
  let vw : Fin M → ℕ × ℕ :=
    fun e ↦ (seqHist w (Sum.inr (e, true)), seqHist w (Sum.inr (e, false)))
  rw [tsum_eq_single vw, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
    poissonSeqLaw_singleton]
  · simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hp.toPMF_apply]
    let c := seqHist w
    have hsplit : (∏ x, poissonMeasure (Real.toNNReal ((r : ℝ) * p x)) {c x}) =
        (∏ a : αFixed, poissonMeasure (Real.toNNReal ((r : ℝ) * pFixed a)) {c (Sum.inl a)}) *
        μV {vw} := by
      rw [show μV {vw} = ∏ e : Fin M,
        poissonMeasure (Real.toNNReal ((r : ℝ) * pVar e true)) {c (Sum.inr (e, true))} *
        poissonMeasure (Real.toNNReal ((r : ℝ) * pVar e false)) {c (Sum.inr (e, false))} by
        rw [Measure.pi_singleton]; refine Finset.prod_congr rfl fun e _ ↦ by
          rw [← Set.singleton_prod_singleton, Measure.prod_prod],
        Fintype.prod_sum_type, Fintype.prod_prod_type]
      congr 1; exact Finset.prod_congr rfl fun e _ ↦ by rw [Fintype.prod_bool]; rfl
    have hsum_rp : ∑ x, -((r : ℝ) * p x) = -(r : ℝ) := by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum, show ∑ x, p x = 1 from hp.sum_eq_one, mul_one]
    have hpoi_prod :
        (∏ x : αFixed ⊕ (Fin M × Bool), poissonMeasure (Real.toNNReal ((r : ℝ) * p x)) {c x}) =
        ENNReal.ofReal (Real.exp (-r) * (r : ℝ) ^ k / (∏ x, ((c x).factorial : ℝ)) *
          ∏ x, (p x) ^ (c x)) := by
      simp_rw [show ∀ x, poissonMeasure (Real.toNNReal ((r : ℝ) * p x)) {c x} = ENNReal.ofReal
        (Real.exp (-((r : ℝ) * p x)) * ((r : ℝ) * p x) ^ c x / ((c x).factorial : ℝ)) from
        fun x ↦ by rw [poissonMeasure_singleton,
          Real.coe_toNNReal _ (mul_nonneg r.coe_nonneg (hp.nonneg x))]]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun x _ ↦ div_nonneg (mul_nonneg (Real.exp_pos _).le
        (pow_nonneg (mul_nonneg r.coe_nonneg (hp.nonneg x)) _)) (Nat.cast_nonneg _))]
      congr 1; simp_rw [div_eq_mul_inv, mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum, hsum_rp,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_seqHist w, ← div_eq_mul_inv,
        Finset.prod_inv_distrib]; ring
    have hfac : (∏ x, ((c x).factorial : ℝ)) * ((Nat.multinomial Finset.univ c : ℕ) : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast (Nat.multinomial_spec Finset.univ c).trans (by rw [sum_seqHist w])
    have hp_fib : (∏ x, (p x) ^ (c x)) = ∏ i : Fin k, p (w i) := by
      rw [← Finset.prod_fiberwise (Finset.univ : Finset (Fin k)) w (fun i ↦ p (w i))]
      exact (Finset.prod_congr rfl fun x _ ↦ by
        rw [Finset.prod_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
          Finset.prod_const]; rfl).symm
    have hmult_inv : ((Nat.multinomial Finset.univ c : ℕ) : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal (((Nat.multinomial Finset.univ c : ℕ) : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.multinomial_pos _ _))]; simp
    calc ((∏ a, _) * ((Nat.multinomial Finset.univ c : ℕ) : ℝ≥0∞)⁻¹) * μV {vw}
        = (∏ x, poissonMeasure (Real.toNNReal ((r : ℝ) * p x)) {c x}) *
            ((Nat.multinomial Finset.univ c : ℕ) : ℝ≥0∞)⁻¹ := by rw [hsplit]; ring
      _ = ENNReal.ofReal ((Real.exp (-r) * (r : ℝ) ^ k / (k.factorial : ℝ)) *
            ∏ i : Fin k, p (w i)) := by
          rw [hpoi_prod, hmult_inv, ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (by positivity)
            (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)) (Finset.prod_nonneg fun x _ ↦
              pow_nonneg (hp.nonneg x) _))]
          congr 1; rw [← hfac, ← hp_fib]; dsimp only [p]; field_simp
      _ = poissonMeasure r {k} * ∏ i : Fin k, ENNReal.ofReal (p (w i)) := by
          rw [poissonMeasure_singleton, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ hp.nonneg (w i))]
  · intro v hv; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hv h)), zero_mul]

/-- Specialization of `poissonHistReconKernel_comp_varCounts` to `poissonParityLaw` blocks. -/
theorem poissonHistReconKernel_comp_poissonParityPi {αFixed : Type*} [Fintype αFixed]
    [DecidableEq αFixed] [MeasurableSpace αFixed] [MeasurableSingletonClass αFixed] (M : ℕ)
    (r : ℝ≥0) (lam : ℝ) (pFixed : αFixed → ℝ) (pVar : Fin M → Bool → ℝ) (u : Fin M → ℝ)
    (hp : IsProbDist (Sum.elim pFixed (fun eb : Fin M × Bool ↦ pVar eb.1 eb.2)))
    (ht : ∀ e, (r : ℝ) * pVar e true = lam * (1 + u e) / 2)
    (hf : ∀ e, (r : ℝ) * pVar e false = lam * (1 - u e) / 2) :
    poissonHistReconKernel M r pFixed ∘ₘ (Measure.pi fun e : Fin M ↦ poissonParityLaw lam (u e)) =
      poissonSeqLaw r hp.toPMF.toMeasure := by
  have heq : (Measure.pi fun e : Fin M ↦ poissonParityLaw lam (u e)) =
      Measure.pi fun e : Fin M ↦ (poissonMeasure (Real.toNNReal ((r : ℝ) * pVar e true))).prod
        (poissonMeasure (Real.toNNReal ((r : ℝ) * pVar e false))) := by
    congr 1; ext e; rw [poissonParityLaw_def, ht e, hf e]
  rw [heq]; exact poissonHistReconKernel_comp_varCounts M r pFixed pVar hp

/-- Prior-mixture Poisson–multinomial reconstruction theorem. -/
theorem poissonHistReconKernel_comp_pi_poissonParityMixture {αFixed : Type*} [Fintype αFixed]
    [DecidableEq αFixed] [MeasurableSpace αFixed] [MeasurableSingletonClass αFixed] (M : ℕ)
    (r : ℝ≥0) {lam τ h : ℝ} (hlam : 0 ≤ lam) (hτ0 : -1 < τ) (hτ1 : τ < 1) (hh0 : 0 ≤ h)
    (hlo : -1 ≤ τ - h) (hhi : τ + h ≤ 1) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (pFixed : αFixed → ℝ)
    (q : Kernel (Fin M → ℝ) (αFixed ⊕ (Fin M × Bool))) [IsMarkovKernel q]
    (seqK : Kernel (Fin M → ℝ) ((k : ℕ) × (Fin k → αFixed ⊕ (Fin M × Bool))))
    (hseqK : ∀ z, seqK z = poissonSeqLaw r (q z))
    (hq_fix : ∀ z a, z ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1) →
      (q z).real {Sum.inl a} = pFixed a)
    (hq_true : ∀ z e, z ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1) →
      (r : ℝ) * (q z).real {Sum.inr (e, true)} = lam * (1 + (τ + h * z e)) / 2)
    (hq_false : ∀ z e, z ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1) →
      (r : ℝ) * (q z).real {Sum.inr (e, false)} = lam * (1 - (τ + h * z e)) / 2) :
    poissonHistReconKernel M r pFixed ∘ₘ
        (Measure.pi fun _ : Fin M ↦ poissonParityMixture lam τ h ν) =
      seqK ∘ₘ (Measure.pi fun _ : Fin M ↦ ν) := by
  have _ := measurableSingletonClass_sum (α := αFixed) (β := Fin M × Bool)
  let varK : Kernel (Fin M → ℝ) (Fin M → ℕ × ℕ) :=
    ⟨fun z ↦ Measure.pi fun e : Fin M ↦ poissonParityLaw lam (τ + h * z e), by
      classical
      refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      rw [show (fun z : Fin M → ℝ ↦
          (Measure.pi fun e : Fin M ↦ poissonParityLaw lam (τ + h * z e)) s) =
          fun z ↦ ⨆ F : Finset (Fin M → ℕ × ℕ), ∑ v ∈ F,
            if v ∈ s then ∏ e : Fin M, poissonParityLaw lam (τ + h * z e) {v e} else 0 by
        ext z; rw [← Measure.tsum_indicator_apply_singleton _ s hs, tsum_eq_iSup_sum]
        congr 1; ext F; refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hv : v ∈ s
        · rw [Set.indicator_of_mem hv, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hv)),
            Measure.pi_singleton]
        · rw [Set.indicator_of_notMem hv, ite_eq_right_iff.mpr (fun h ↦ False.elim (hv h))]]
      refine Measurable.iSup fun F ↦ Finset.measurable_sum F fun v _ ↦ ?_
      by_cases hv : v ∈ s
      · simp only [hv, ↓reduceIte]; refine Finset.measurable_prod _ fun e _ ↦ ?_
        simp_rw [poissonParityLaw_def, show ∀ q : ℕ × ℕ, ({q} : Set (ℕ × ℕ)) = {q.1} ×ˢ {q.2}
          from fun ⟨_, _⟩ ↦ Set.singleton_prod_singleton.symm, Measure.prod_prod,
          poissonMeasure_singleton]; fun_prop
      · simp [hv]⟩
  have hvar : varK ∘ₘ (Measure.pi fun _ : Fin M ↦ ν) =
      Measure.pi fun _ : Fin M ↦ poissonParityMixture lam τ h ν := by
    have _ := isProbabilityMeasure_poissonParityMixture hlam hτ0 hτ1 hh0 hlo hhi hν
    refine Measure.ext_of_singleton fun c ↦ ?_
    rw [Measure.bind_apply (measurableSet_singleton c) varK.aemeasurable,
      pi_poissonParityMixture_singleton hlam hτ0 hτ1 hh0 hlo hhi hν]; rfl
  have hae_box : ∀ᵐ z : Fin M → ℝ ∂(Measure.pi fun _ : Fin M ↦ ν),
      z ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1) := by
    rw [ae_iff]
    have hsub : (Set.pi Set.univ (fun _ : Fin M ↦ Set.Icc (-1 : ℝ) 1))ᶜ ⊆
        ⋃ e : Fin M, Function.eval e ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ := fun z hz ↦ by
      simp only [Set.mem_compl_iff, Set.mem_univ_pi, not_forall] at hz
      rcases hz with ⟨e, he⟩; exact Set.mem_iUnion.mpr ⟨e, he⟩
    refine measure_mono_null hsub (measure_iUnion_null fun e ↦ ?_)
    rw [show (Function.eval e ⁻¹' (Set.Icc (-1 : ℝ) 1)ᶜ) = Set.pi Set.univ (Function.update
        (fun _ : Fin M ↦ (Set.univ : Set ℝ)) e (Set.Icc (-1 : ℝ) 1)ᶜ) by
        ext z; simp [Function.update_apply], Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [hν])
  rw [← hvar, Measure.comp_assoc]; refine Measure.comp_congr ?_
  filter_upwards [hae_box] with z hz
  rw [Kernel.comp_apply, hseqK z]
  let pVar : Fin M → Bool → ℝ := fun e b ↦ (q z).real {Sum.inr (e, b)}
  let p := Sum.elim pFixed (fun eb : Fin M × Bool ↦ pVar eb.1 eb.2)
  have hp_real (x : αFixed ⊕ (Fin M × Bool)) : (q z).real {x} = p x := by
    rcases x with a | ⟨e, b⟩; · exact hq_fix z a hz
    · rfl
  have hp_nn (x) : 0 ≤ p x := hp_real x ▸ measureReal_nonneg
  have hp_sum : ∑ x : αFixed ⊕ (Fin M × Bool), p x = 1 := by
    have h1 : ENNReal.ofReal (∑ x, p x) = 1 := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hp_nn x)]
      simp_rw [← hp_real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    have hr := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ hp_nn x), ENNReal.toReal_one] at hr
  have hp : IsProbDist p := ⟨hp_nn, hp_sum⟩
  have hq_pmf : q z = hp.toPMF.toMeasure := Measure.ext_of_singleton fun x ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hp.toPMF_apply, ← hp_real x,
      Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  dsimp only [varK, Kernel.coe_mk]; rw [hq_pmf]
  exact poissonHistReconKernel_comp_poissonParityPi M r lam pFixed pVar (fun e ↦ τ + h * z e)
    hp (fun e ↦ hq_true z e hz) (fun e ↦ hq_false z e hz)
end ProductTVAndReconstruction

end Papers.arxiv_2610_10860
