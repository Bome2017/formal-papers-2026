module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "A Direct Route to Markov
   Chain Convergence via Asymptotic Equivalence with the Target", arXiv:2608.03353 (v2),
   https://arxiv.org/abs/2608.03353v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Sym.Sym2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2608_03353.AtomDensityMH
import Mathlib.MeasureTheory.Measure.Sub

/-!
# Parallel Tempering Kernels, Telescoping Product Order, and Reversibility

This module formalizes the finite-product setting, telescoping product-measure monotonicity,
within-chain parallel update kernels, Metropolis coordinate-exchange kernels, and reversibility and
invariance properties for replica exchange (parallel tempering) on a `K`-replica product measurable
space `(𝓨^K, 𝓑_𝓨^{⊗ K})` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_03353.lintegral_fintype_prod_eq_prod` and
  `Papers.arxiv_2608_03353.measure_pi_withDensity_eq`: Tonelli factorization for finite product
  Lebesgue integrals and product `withDensity` measures.
* `Papers.arxiv_2608_03353.measure_pi_mono_fin_eq_add_sum` and
  `Papers.arxiv_2608_03353.measure_pi_mono`: telescoping product identity and monotonicity
  `Measure.pi ν ≤ Measure.pi μ` for dominated families of finite measures `ν i ≤ μ i`.
* `Papers.arxiv_2608_03353.replicaTarget`, `Papers.arxiv_2608_03353.temperingJointDensity`, and
  `Papers.arxiv_2608_03353.temperingTarget`: replica target measures `π_k = p_k λ_0`, joint
  product density `p(x) = ∏_k p_k(x_k)`, and product target `π = ⨂_k π_k = p λ_0^{⊗ K}`.
* `Papers.arxiv_2608_03353.parallelUpdateKernel` and
  `Papers.arxiv_2608_03353.temperingMinMovingProb`: independent `K`-replica product kernel `R`
  and uniform moving-probability lower bound `θ^- = min_k inf_y θ_k(y)`.
* `Papers.arxiv_2608_03353.replicaSwap`, `Papers.arxiv_2608_03353.swapAcceptance`,
  `Papers.arxiv_2608_03353.replicaSwapKernel`, `Papers.arxiv_2608_03353.symSwapKernel`, and
  `Papers.arxiv_2608_03353.parallelTemperingKernel`: coordinate-exchange involutions `ς_{kl}`,
  Metropolis swap acceptances `a_{kl}`, reversible exchange kernels `S_{kl}` lifted to unordered
  pairs `Sym2 (Fin K)`, and the parallel tempering kernel `T = (1 - ω) R + (ω / |𝓢|) ∑_{e ∈ 𝓢} S_e`.
* `Papers.arxiv_2608_03353.parallelUpdateKernel_invariant`,
  `Papers.arxiv_2608_03353.replicaSwapKernel_isReversible`,
  `Papers.arxiv_2608_03353.symSwapKernel_isReversible`, and
  `Papers.arxiv_2608_03353.parallelTemperingKernel_invariant`: reversibility of exchange moves
  and `π`-invariance of `R`, `S_{kl}`, and `T`.

## Source correspondence

* `\label{ssec:tempering}` and `\label{eq:temperingtheta}` — `replicaTarget`,
  `temperingJointDensity`, `temperingTarget`, `temperingTarget_eq_withDensity`,
  `mutualAbsCont_temperingTarget`, `parallelUpdateKernel`, `temperingMinMovingProb`,
  `temperingMinMovingProb_pos_iff`, `replicaSwap`, `swapAcceptance`, `replicaSwapKernel`,
  `symSwapKernel`, `parallelTemperingKernel`, and `parallelTemperingKernel_zero_weight`.
* `\label{eq:productorder}` — `lintegral_fintype_prod_eq_prod`, `measure_pi_withDensity_eq`,
  `measure_pi_mono_fin_eq_add_sum`, and `measure_pi_mono`.
* `\label{lem:temperinginvariance}` — `parallelUpdateKernel_invariant`,
  `replicaSwapKernel_isReversible`, `replicaSwapKernel_invariant`, `symSwapKernel_isReversible`,
  `symSwapKernel_invariant`, and `parallelTemperingKernel_invariant`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_03353

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

/-! ### Finite Product-Measure Tonelli Identities and Telescoping Order -/

section ProductOrderAndTonelli

private theorem lintegral_fin_prod_eq_prod :
    ∀ {n : ℕ} {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)]
      (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
      (f : ∀ i, α i → ℝ≥0∞), (∀ i, Measurable (f i)) →
      (∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ y, f i y ∂μ i
  | 0, _, _, _, _, _, _ => by
      simp
  | n + 1, α, _, μ, _, f, hf => by
      have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
      have hf_prod : Measurable fun x : ∀ i, α i ↦ ∏ i, f i (x i) :=
        Finset.measurable_prod Finset.univ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
      have hf_tail : Measurable fun x : ∀ j : Fin n, α j.succ ↦ ∏ j, f j.succ (x j) :=
        Finset.measurable_prod Finset.univ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
      calc
        (∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ) =
            ∫⁻ p : α 0 × (∀ j : Fin n, α j.succ),
              f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)
              ∂(μ 0).prod (Measure.pi fun j ↦ μ j.succ) := by
          rw [← hmp.map_eq, lintegral_map hf_prod hmp.measurable]
          refine lintegral_congr fun p ↦ ?_
          rw [Fin.prod_univ_succ]
          simp [Fin.zero_succAbove]
          rfl
        _ = (∫⁻ y, f 0 y ∂μ 0) *
            ∫⁻ x : ∀ j : Fin n, α j.succ, ∏ j, f j.succ (x j)
              ∂Measure.pi (fun j ↦ μ j.succ) :=
          lintegral_prod_mul (hf 0).aemeasurable hf_tail.aemeasurable
        _ = (∫⁻ y, f 0 y ∂μ 0) * ∏ j : Fin n, ∫⁻ y, f j.succ y ∂μ j.succ := by
          rw [lintegral_fin_prod_eq_prod (fun j ↦ μ j.succ) (fun j ↦ f j.succ) (fun j ↦ hf j.succ)]
        _ = ∏ i : Fin (n + 1), ∫⁻ y, f i y ∂μ i :=
          (Fin.prod_univ_succ fun i ↦ ∫⁻ y, f i y ∂μ i).symm

/-- Tonelli factorization for a finite product of measurable nonnegative functions integrated
against `Measure.pi μ`. -/
theorem lintegral_fintype_prod_eq_prod {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, α i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : ∀ i, α i, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ y, f i y ∂μ i := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft μ e
  have hf_prod : Measurable fun x : ∀ i, α i ↦ ∏ i, f i (x i) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
  rw [← hmp.map_eq, lintegral_map hf_prod hmp.measurable]
  have he : (fun x : ∀ j : Fin (Fintype.card ι), α (e j) ↦
      ∏ i : ι, f i ((MeasurableEquiv.piCongrLeft α e) x i)) =
      fun x : ∀ j : Fin (Fintype.card ι), α (e j) ↦
        ∏ j : Fin (Fintype.card ι), f (e j) (x j) := by
    ext x
    rw [← e.prod_comp (fun i ↦ f i ((MeasurableEquiv.piCongrLeft α e) x i))]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [he, lintegral_fin_prod_eq_prod (fun j ↦ μ (e j)) (fun j ↦ f (e j)) (fun j ↦ hf (e j)),
    ← e.prod_comp (fun i ↦ ∫⁻ y, f i y ∂μ i)]

private theorem indicator_univ_pi_prod {ι : Type*} [Fintype ι] {α : ι → Type*}
    (A : ∀ i, Set (α i)) (g : ∀ i, α i → ℝ≥0∞) (x : ∀ i, α i) :
    (Set.pi Set.univ A).indicator (fun z ↦ ∏ i, g i (z i)) x =
      ∏ i, (A i).indicator (g i) (x i) := by
  by_cases hx : x ∈ Set.pi Set.univ A
  · rw [indicator_of_mem hx]
    exact Finset.prod_congr rfl fun i _ ↦ (indicator_of_mem (hx i (mem_univ i)) _).symm
  · rw [indicator_of_notMem hx]
    simp only [mem_univ_pi, not_forall] at hx
    obtain ⟨i₀, hi₀⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (indicator_of_notMem hi₀ _)).symm

private theorem setLIntegral_univ_pi_prod {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (g : ∀ i, α i → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
    (A : ∀ i, Set (α i)) (hA : ∀ i, MeasurableSet (A i)) :
    ∫⁻ x in Set.pi Set.univ A, (∏ i, g i (x i)) ∂Measure.pi μ =
      ∏ i, ∫⁻ y in A i, g i y ∂μ i := by
  have hpi : MeasurableSet (Set.pi Set.univ A) := MeasurableSet.univ_pi hA
  rw [← lintegral_indicator hpi]
  simp_rw [indicator_univ_pi_prod]
  rw [lintegral_fintype_prod_eq_prod μ (fun i y ↦ (A i).indicator (g i) y)
    fun i ↦ (hg i).indicator (hA i)]
  exact Finset.prod_congr rfl fun i _ ↦ lintegral_indicator (hA i) (g i)

/-- Finite product of `withDensity` measures equals `withDensity` of the product density against
`Measure.pi μ`. -/
theorem measure_pi_withDensity_eq {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (g : ∀ i, α i → ℝ≥0) (hg : ∀ i, Measurable (g i)) :
    Measure.pi (fun i ↦ (μ i).withDensity fun y ↦ (g i y : ℝ≥0∞)) =
      (Measure.pi μ).withDensity (fun x ↦ ∏ i, (g i (x i) : ℝ≥0∞)) := by
  refine Measure.pi_eq fun A hA ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hA),
    setLIntegral_univ_pi_prod μ (fun i y ↦ (g i y : ℝ≥0∞))
      (fun i ↦ (hg i).coe_nnreal_ennreal) A hA]
  exact Finset.prod_congr rfl fun i _ ↦ (withDensity_apply _ (hA i)).symm

private noncomputable def telescopeSlice {K : ℕ} {α : Fin K → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i)) (j : Fin (K + 1)) :
    Measure (∀ i, α i) :=
  Measure.pi fun i ↦ if i.1 < j.1 then ν i else μ i

private noncomputable def telescopeDiff {K : ℕ} {α : Fin K → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i)) (j : Fin K) :
    Measure (∀ i, α i) :=
  Measure.pi fun i ↦
    if i.1 < j.1 then ν i else if i.1 = j.1 then μ i - ν i else μ i

private theorem telescopeSlice_add_eq {K : ℕ} {α : Fin K → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (μ i)]
    (hνμ : ∀ i, ν i ≤ μ i) (j : Fin K) :
    telescopeSlice μ ν j.castSucc =
      telescopeSlice μ ν j.succ + telescopeDiff μ ν j := by
  have hfin_ν : ∀ i, IsFiniteMeasure (ν i) := fun i ↦ isFiniteMeasure_of_le (μ i) (hνμ i)
  have hfin_sub : ∀ i, IsFiniteMeasure (μ i - ν i) := fun i ↦
    isFiniteMeasure_of_le (μ i) Measure.sub_le
  have hsf_cast : ∀ i, SigmaFinite (if i.1 < j.castSucc.1 then ν i else μ i) := fun i ↦ by
    split_ifs <;> infer_instance
  have hsf_succ : ∀ i, SigmaFinite (if i.1 < j.succ.1 then ν i else μ i) := fun i ↦ by
    split_ifs <;> infer_instance
  have hsf_diff : ∀ i,
      SigmaFinite (if i.1 < j.1 then ν i else if i.1 = j.1 then μ i - ν i else μ i) :=
    fun i ↦ by split_ifs <;> infer_instance
  refine Measure.pi_eq fun A hA ↦ ?_
  rw [add_apply]
  change (Measure.pi fun i ↦ if i.1 < j.succ.1 then ν i else μ i) (Set.pi Set.univ A) +
      (Measure.pi fun i ↦ if i.1 < j.1 then ν i else if i.1 = j.1 then μ i - ν i else μ i)
        (Set.pi Set.univ A) =
    ∏ i, (if i.1 < j.castSucc.1 then ν i else μ i) (A i)
  rw [Measure.pi_pi, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hprod_erase_1 :
      (∏ i ∈ Finset.univ.erase j, (if i.1 < j.succ.1 then ν i else μ i) (A i)) =
        ∏ i ∈ Finset.univ.erase j, (if i.1 < j.castSucc.1 then ν i else μ i) (A i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)
    have hlt : i.1 < j.succ.1 ↔ i.1 < j.castSucc.1 := by
      rw [Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff_lt_or_eq]
      exact ⟨fun h ↦ h.resolve_right hne, Or.inl⟩
    by_cases h : i.1 < j.castSucc.1
    · have h' : i.1 < j.succ.1 := hlt.mpr h
      simp only [h, h', ↓reduceIte]
    · have h' : ¬ i.1 < j.succ.1 := fun hs ↦ h (hlt.mp hs)
      simp only [h, h', ↓reduceIte]
  have hprod_erase_2 :
      (∏ i ∈ Finset.univ.erase j,
          (if i.1 < j.1 then ν i else if i.1 = j.1 then μ i - ν i else μ i) (A i)) =
        ∏ i ∈ Finset.univ.erase j, (if i.1 < j.castSucc.1 then ν i else μ i) (A i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)
    simp only [Fin.val_castSucc, hne, ↓reduceIte]
  rw [hprod_erase_1, hprod_erase_2, ← add_mul]
  congr 1
  have hj1 : (if j.1 < j.succ.1 then ν j else μ j) (A j) = ν j (A j) := by
    simp [Fin.val_succ]
  have hj2 : (if j.1 < j.1 then ν j else if j.1 = j.1 then μ j - ν j else μ j) (A j) =
      (μ j - ν j) (A j) := by simp
  have hj3 : (if j.1 < j.castSucc.1 then ν j else μ j) (A j) = μ j (A j) := by
    simp [Fin.val_castSucc]
  rw [hj1, hj2, hj3, Measure.sub_apply (hA j) (hνμ j),
    add_tsub_cancel_of_le (hνμ j (A j))]

/-- Explicit finite-product telescoping identity: `Measure.pi μ` equals `Measure.pi ν` plus the
sum of `K` nonnegative product slices differing by `μ j - ν j` in coordinate `j`. -/
theorem measure_pi_mono_fin_eq_add_sum {K : ℕ} {α : Fin K → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (μ i)]
    (hνμ : ∀ i, ν i ≤ μ i) :
    Measure.pi μ = Measure.pi ν +
      ∑ j : Fin K, Measure.pi (fun i ↦
        if i.1 < j.1 then ν i else if i.1 = j.1 then μ i - ν i else μ i) := by
  have htel : ∀ m : ℕ, ∀ hm : m ≤ K,
      telescopeSlice μ ν 0 = telescopeSlice μ ν ⟨m, Nat.lt_succ_of_le hm⟩ +
        ∑ j : Fin K, if j.1 < m then telescopeDiff μ ν j else 0 := by
    intro m hm
    induction m with
    | zero =>
      simp [telescopeSlice]
    | succ m ih =>
      have hmK : m ≤ K := Nat.le_of_succ_le hm
      have hlt : m < K := hm
      let j₀ : Fin K := ⟨m, hlt⟩
      have hcast : (⟨m, Nat.lt_succ_of_le hmK⟩ : Fin (K + 1)) = j₀.castSucc := rfl
      have hsucc : (⟨m + 1, Nat.lt_succ_of_le hm⟩ : Fin (K + 1)) = j₀.succ := rfl
      rw [ih hmK, hcast, telescopeSlice_add_eq μ ν hνμ j₀, ← hsucc, add_assoc]
      congr 1
      have hsum_split :
          (∑ j : Fin K, if j.1 < m + 1 then telescopeDiff μ ν j else 0) =
            telescopeDiff μ ν j₀ + ∑ j : Fin K, if j.1 < m then telescopeDiff μ ν j else 0 := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun j : Fin K ↦ if j.1 < m + 1 then telescopeDiff μ ν j else 0) (Finset.mem_univ j₀)]
        conv_rhs =>
          rhs
          rw [← Finset.add_sum_erase Finset.univ
            (fun j : Fin K ↦ if j.1 < m then telescopeDiff μ ν j else 0) (Finset.mem_univ j₀)]
        have hj₀_lt : j₀.1 < m + 1 := Nat.lt_succ_self m
        have hj₀_not : ¬ j₀.1 < m := Nat.lt_irrefl m
        simp only [hj₀_lt, ↓reduceIte, hj₀_not, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j.1 ≠ m := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)
        have hiff : j.1 < m + 1 ↔ j.1 < m := by
          rw [Nat.lt_succ_iff]
          exact ⟨fun h ↦ lt_of_le_of_ne h hne, Nat.le_of_lt⟩
        simp [hiff]
      exact hsum_split.symm
  have hK := htel K le_rfl
  have h0 : telescopeSlice μ ν 0 = Measure.pi μ := by
    simp [telescopeSlice]
  have hK_eq : telescopeSlice μ ν ⟨K, Nat.lt_succ_self K⟩ = Measure.pi ν := by
    refine congrArg Measure.pi (funext fun i ↦ ?_)
    simp [i.isLt]
  have hsum_eq : (∑ j : Fin K, if j.1 < K then telescopeDiff μ ν j else 0) =
      ∑ j : Fin K, telescopeDiff μ ν j :=
    Finset.sum_congr rfl fun j _ ↦ ite_eq_left j.isLt
  rw [h0, hK_eq, hsum_eq] at hK
  exact hK

/-- Finite-measure product monotonicity: if `ν i ≤ μ i` for every index `i`, then `Measure.pi ν ≤
Measure.pi μ`, proved via telescoping sums over finite products. -/
theorem measure_pi_mono {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ ν : ∀ i, Measure (α i)} [∀ i, IsFiniteMeasure (μ i)]
    (hνμ : ∀ i, ν i ≤ μ i) :
    Measure.pi ν ≤ Measure.pi μ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hfin_ν : ∀ i, IsFiniteMeasure (ν i) := fun i ↦ isFiniteMeasure_of_le (μ i) (hνμ i)
  have hfin_μ_e : ∀ j : Fin (Fintype.card ι), IsFiniteMeasure (μ (e j)) := fun j ↦ inferInstance
  have hνμ_e : ∀ j : Fin (Fintype.card ι), ν (e j) ≤ μ (e j) := fun j ↦ hνμ (e j)
  have hpi_fin : Measure.pi (fun j ↦ ν (e j)) ≤ Measure.pi (fun j ↦ μ (e j)) := by
    rw [measure_pi_mono_fin_eq_add_sum (fun j ↦ μ (e j)) (fun j ↦ ν (e j)) hνμ_e]
    exact Measure.le_add_right le_rfl
  have hmp_ν := (measurePreserving_piCongrLeft ν e).map_eq
  have hmp_μ := (measurePreserving_piCongrLeft μ e).map_eq
  rw [← hmp_ν, ← hmp_μ]
  exact Measure.map_mono hpi_fin (MeasurableEquiv.piCongrLeft α e).measurable

end ProductOrderAndTonelli

/-! ### Parallel Tempering Setting, Parallel Update, and Exchange Kernels -/

section SettingAndKernels

/-- Replica target measure `π_k = p_k λ_0` on `𝓨`. -/
noncomputable def replicaTarget {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (lam₀ : Measure 𝓨) (p : Fin K → 𝓨 → ℝ≥0) (k : Fin K) : Measure 𝓨 :=
  lam₀.withDensity fun y ↦ (p k y : ℝ≥0∞)

theorem replicaTarget_def {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (lam₀ : Measure 𝓨) (p : Fin K → 𝓨 → ℝ≥0) (k : Fin K) :
    replicaTarget lam₀ p k = lam₀.withDensity fun y ↦ (p k y : ℝ≥0∞) := rfl

theorem replicaTarget_isProbabilityMeasure {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (lam₀ : Measure 𝓨) (p : Fin K → 𝓨 → ℝ≥0) (k : Fin K)
    (hp_int : ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1) :
    IsProbabilityMeasure (replicaTarget lam₀ p k) :=
  isProbabilityMeasure_withDensity hp_int

/-- Joint tempering density `p(x) = ∏ k, p k (x k)` on the `K`-replica space `Fin K → 𝓨`. -/
def temperingJointDensity {𝓨 : Type*} {K : ℕ} (p : Fin K → 𝓨 → ℝ≥0)
    (x : Fin K → 𝓨) : ℝ≥0 :=
  ∏ k : Fin K, p k (x k)

theorem temperingJointDensity_def {𝓨 : Type*} {K : ℕ} (p : Fin K → 𝓨 → ℝ≥0)
    (x : Fin K → 𝓨) :
    temperingJointDensity p x = ∏ k : Fin K, p k (x k) := rfl

@[fun_prop]
theorem measurable_temperingJointDensity {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    {p : Fin K → 𝓨 → ℝ≥0} (hp_meas : ∀ k : Fin K, Measurable (p k)) :
    Measurable (temperingJointDensity p) :=
  Finset.measurable_prod Finset.univ fun k _ ↦ (hp_meas k).comp (measurable_pi_apply k)

theorem temperingJointDensity_pos {𝓨 : Type*} {K : ℕ} {p : Fin K → 𝓨 → ℝ≥0}
    (hp_pos : ∀ k : Fin K, ∀ y : 𝓨, 0 < p k y) (x : Fin K → 𝓨) :
    0 < temperingJointDensity p x :=
  Finset.prod_pos fun k _ ↦ hp_pos k (x k)

/-- Product target measure `π = ⨂_{k=1}^K π_k` on `Fin K → 𝓨`. -/
noncomputable def temperingTarget {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (lam₀ : Measure 𝓨) (p : Fin K → 𝓨 → ℝ≥0) : Measure (Fin K → 𝓨) :=
  Measure.pi (replicaTarget lam₀ p)

theorem temperingTarget_def {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (lam₀ : Measure 𝓨) (p : Fin K → 𝓨 → ℝ≥0) :
    temperingTarget lam₀ p = Measure.pi (replicaTarget lam₀ p) := rfl

theorem temperingTarget_eq_withDensity {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (lam₀ : Measure 𝓨) [SigmaFinite lam₀]
    (p : Fin K → 𝓨 → ℝ≥0) (hp_meas : ∀ k : Fin K, Measurable (p k)) :
    temperingTarget lam₀ p =
      (Measure.pi fun _ : Fin K ↦ lam₀).withDensity
        (fun x ↦ (temperingJointDensity p x : ℝ≥0∞)) := by
  have heq : (fun x : Fin K → 𝓨 ↦ (temperingJointDensity p x : ℝ≥0∞)) =
      fun x ↦ ∏ k : Fin K, (p k (x k) : ℝ≥0∞) := by
    ext x
    simp [temperingJointDensity]
  rw [temperingTarget, heq]
  exact measure_pi_withDensity_eq (fun _ ↦ lam₀) p hp_meas

theorem temperingTarget_isProbabilityMeasure {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (lam₀ : Measure 𝓨) {p : Fin K → 𝓨 → ℝ≥0}
    (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1) :
    IsProbabilityMeasure (temperingTarget lam₀ p) := by
  have hprob : ∀ k : Fin K, IsProbabilityMeasure (replicaTarget lam₀ p k) := fun k ↦
    isProbabilityMeasure_withDensity (hp_int k)
  exact Measure.pi.instIsProbabilityMeasure _

theorem mutualAbsCont_temperingTarget {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (lam₀ : Measure 𝓨) [SigmaFinite lam₀]
    {p : Fin K → 𝓨 → ℝ≥0} (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k : Fin K, ∀ y : 𝓨, 0 < p k y) :
    MutuallyAbsolutelyContinuous (temperingTarget lam₀ p) (Measure.pi fun _ : Fin K ↦ lam₀) := by
  rw [temperingTarget_eq_withDensity lam₀ p hp_meas]
  refine ⟨withDensity_absolutelyContinuous _ _, Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_⟩
  rw [withDensity_apply _ hA, lintegral_eq_zero_iff'
    ((measurable_temperingJointDensity hp_meas).coe_nnreal_ennreal.aemeasurable.restrict)] at h0
  change (fun x ↦ (temperingJointDensity p x : ℝ≥0∞)) =ᵐ[(Measure.pi fun _ ↦ lam₀).restrict A] 0
    at h0
  have hsub : A ⊆ {x | (temperingJointDensity p x : ℝ≥0∞) ≠ 0} := fun x _ ↦
    (ENNReal.coe_pos.mpr (temperingJointDensity_pos hp_pos x)).ne'
  have h0' : (Measure.pi fun _ : Fin K ↦ lam₀).restrict A
      {x | (temperingJointDensity p x : ℝ≥0∞) ≠ 0} = 0 := by
    simpa [ae_iff, EventuallyEq] using h0
  rw [Measure.restrict_apply₀' hA.nullMeasurableSet] at h0'
  rwa [Set.inter_eq_right.mpr hsub] at h0'

/-- Independent `K`-replica parallel update Markov kernel `R(A | x) = (⨂_k R_k(· | x_k))(A)`. -/
noncomputable def parallelUpdateKernel {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (R : ∀ _k : Fin K, Kernel 𝓨 𝓨) [∀ k, IsMarkovKernel (R k)] :
    Kernel (Fin K → 𝓨) (Fin K → 𝓨) where
  toFun x := Measure.pi fun k ↦ R k (x k)
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨A, hA, rfl⟩
    have heq : (fun x : Fin K → 𝓨 ↦
        (Measure.pi fun k ↦ R k (x k)) (Set.pi Set.univ A)) =
        fun x : Fin K → 𝓨 ↦ ∏ k : Fin K, R k (x k) (A k) := by
      ext x
      exact Measure.pi_pi _ A
    rw [heq]
    exact Finset.measurable_prod Finset.univ fun k _ ↦
      ((R k).measurable_coe (hA k (mem_univ k))).comp (measurable_pi_apply k)

theorem parallelUpdateKernel_def {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (R : ∀ _k : Fin K, Kernel 𝓨 𝓨) [∀ k, IsMarkovKernel (R k)] (x : Fin K → 𝓨) :
    parallelUpdateKernel R x = Measure.pi fun k ↦ R k (x k) := rfl

@[simp]
theorem parallelUpdateKernel_apply {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (R : ∀ _k : Fin K, Kernel 𝓨 𝓨) [∀ k, IsMarkovKernel (R k)] (x : Fin K → 𝓨) :
    parallelUpdateKernel R x = Measure.pi fun k ↦ R k (x k) := rfl

instance instIsMarkovKernelParallelUpdateKernel {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (R : ∀ _k : Fin K, Kernel 𝓨 𝓨) [∀ k, IsMarkovKernel (R k)] :
    IsMarkovKernel (parallelUpdateKernel R) :=
  ⟨fun _ ↦ Measure.pi.instIsProbabilityMeasure _⟩

theorem parallelUpdateKernel_apply_pi {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (R : ∀ _k : Fin K, Kernel 𝓨 𝓨) [∀ k, IsMarkovKernel (R k)]
    (x : Fin K → 𝓨) (A : Fin K → Set 𝓨) :
    parallelUpdateKernel R x (Set.pi Set.univ A) = ∏ k : Fin K, R k (x k) (A k) :=
  Measure.pi_pi _ A

/-- Uniform lower bound `θ^- = min_k inf_{y ∈ 𝓨} θ_k(y)` on the component moving
probabilities. -/
noncomputable def temperingMinMovingProb {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ} [NeZero K]
    (π_k : Fin K → Measure 𝓨) (κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    fun k ↦ sInf (Set.range fun y : 𝓨 ↦ (movingProb (π_k k) (κ k) y).toReal)

theorem temperingMinMovingProb_def {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ} [NeZero K]
    (π_k : Fin K → Measure 𝓨) (κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0) :
    temperingMinMovingProb π_k κ =
      Finset.univ.inf' Finset.univ_nonempty
        fun k ↦ sInf (Set.range fun y : 𝓨 ↦ (movingProb (π_k k) (κ k) y).toReal) := rfl

theorem temperingMinMovingProb_le {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ} [NeZero K]
    (π_k : Fin K → Measure 𝓨) (κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0) (k : Fin K) (y : 𝓨) :
    temperingMinMovingProb π_k κ ≤ (movingProb (π_k k) (κ k) y).toReal := by
  have h1 : temperingMinMovingProb π_k κ ≤
      sInf (Set.range fun z : 𝓨 ↦ (movingProb (π_k k) (κ k) z).toReal) :=
    Finset.inf'_le _ (Finset.mem_univ k)
  have hbdd : BddBelow (Set.range fun z : 𝓨 ↦ (movingProb (π_k k) (κ k) z).toReal) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact ENNReal.toReal_nonneg⟩
  exact h1.trans (csInf_le hbdd ⟨y, rfl⟩)

theorem temperingMinMovingProb_le_one {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ} [NeZero K]
    [Nonempty 𝓨] {π_k : Fin K → Measure 𝓨} {κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0}
    (hθ : ∀ k y, movingProb (π_k k) (κ k) y ≤ 1) :
    temperingMinMovingProb π_k κ ≤ 1 := by
  let k₀ : Fin K := 0
  let y₀ : 𝓨 := Classical.arbitrary 𝓨
  have h1 := temperingMinMovingProb_le π_k κ k₀ y₀
  have h2 : (movingProb (π_k k₀) (κ k₀) y₀).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hθ k₀ y₀)
  exact h1.trans h2

theorem temperingMinMovingProb_nonneg {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ} [NeZero K]
    (π_k : Fin K → Measure 𝓨) (κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0) :
    0 ≤ temperingMinMovingProb π_k κ := by
  rw [temperingMinMovingProb_def, Finset.le_inf'_iff]
  intro k _
  exact Real.sInf_nonneg fun _ ⟨_, hy⟩ ↦ hy ▸ ENNReal.toReal_nonneg

theorem temperingMinMovingProb_pos_iff {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ} [NeZero K]
    [Nonempty 𝓨] {π_k : Fin K → Measure 𝓨} {κ : ∀ _k : Fin K, 𝓨 → 𝓨 → ℝ≥0}
    (hθ : ∀ k y, movingProb (π_k k) (κ k) y ≤ 1) :
    0 < temperingMinMovingProb π_k κ ↔
      ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ k y, ENNReal.ofReal θ₀ ≤ movingProb (π_k k) (κ k) y := by
  constructor
  · intro hpos
    refine ⟨temperingMinMovingProb π_k κ, hpos, fun k y ↦ ?_⟩
    have hle := temperingMinMovingProb_le π_k κ k y
    have hne_top : movingProb (π_k k) (κ k) y ≠ ⊤ :=
      ((hθ k y).trans_lt ENNReal.one_lt_top).ne
    rw [← ENNReal.ofReal_toReal hne_top]
    exact ENNReal.ofReal_le_ofReal hle
  · rintro ⟨θ₀, hθ₀, hle⟩
    rw [temperingMinMovingProb_def, Finset.lt_inf'_iff]
    intro k _
    refine hθ₀.trans_le (le_csInf (Set.range_nonempty _) ?_)
    rintro _ ⟨y, rfl⟩
    have hne_top : movingProb (π_k k) (κ k) y ≠ ⊤ :=
      ((hθ k y).trans_lt ENNReal.one_lt_top).ne
    have hreal := ENNReal.toReal_mono hne_top (hle k y)
    rwa [ENNReal.toReal_ofReal hθ₀.le] at hreal

/-- Coordinate-exchange map `ς_{kl}(x) = x ∘ Equiv.swap k l`. -/
def replicaSwap {𝓨 : Type*} {K : ℕ} (k l : Fin K) (x : Fin K → 𝓨) : Fin K → 𝓨 :=
  x ∘ Equiv.swap k l

theorem replicaSwap_def {𝓨 : Type*} {K : ℕ} (k l : Fin K) (x : Fin K → 𝓨) :
    replicaSwap k l x = x ∘ Equiv.swap k l := rfl

theorem replicaSwap_symm {𝓨 : Type*} {K : ℕ} (k l : Fin K) :
    replicaSwap k l = (replicaSwap l k : (Fin K → 𝓨) → Fin K → 𝓨) := by
  funext x i
  simp [replicaSwap, Equiv.swap_comm]

theorem replicaSwap_invol {𝓨 : Type*} {K : ℕ} (k l : Fin K) (x : Fin K → 𝓨) :
    replicaSwap k l (replicaSwap k l x) = x := by
  ext i
  simp [replicaSwap]

@[simp]
theorem replicaSwap_self {𝓨 : Type*} {K : ℕ} (k : Fin K) (x : Fin K → 𝓨) :
    replicaSwap k k x = x := by
  ext i
  simp [replicaSwap]

theorem replicaSwap_apply_left {𝓨 : Type*} {K : ℕ} (k l : Fin K) (x : Fin K → 𝓨) :
    replicaSwap k l x k = x l := by
  simp [replicaSwap]

theorem replicaSwap_apply_right {𝓨 : Type*} {K : ℕ} (k l : Fin K) (x : Fin K → 𝓨) :
    replicaSwap k l x l = x k := by
  simp [replicaSwap]

theorem replicaSwap_apply_of_ne {𝓨 : Type*} {K : ℕ} {k l i : Fin K} (hik : i ≠ k)
    (hil : i ≠ l) (x : Fin K → 𝓨) : replicaSwap k l x i = x i := by
  simp [replicaSwap, Equiv.swap_apply_of_ne_of_ne hik hil]

theorem replicaSwap_ne_of_ne {𝓨 : Type*} {K : ℕ} {k l : Fin K} {x : Fin K → 𝓨}
    (hkl : x k ≠ x l) : replicaSwap k l x ≠ x := fun h ↦ by
  have hk := congrFun h k
  rw [replicaSwap_apply_left] at hk
  exact hkl.symm hk

@[fun_prop]
theorem measurable_replicaSwap {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ} (k l : Fin K) :
    Measurable (replicaSwap k l : (Fin K → 𝓨) → Fin K → 𝓨) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Equiv.swap k l i)

theorem measurePreserving_replicaSwap {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (lam₀ : Measure 𝓨) [SigmaFinite lam₀] (k l : Fin K) :
    MeasurePreserving (replicaSwap k l : (Fin K → 𝓨) → Fin K → 𝓨)
      (Measure.pi fun _ : Fin K ↦ lam₀) (Measure.pi fun _ : Fin K ↦ lam₀) := by
  refine ⟨measurable_replicaSwap k l, (Measure.pi_eq fun A hA ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_replicaSwap k l) (MeasurableSet.univ_pi hA)]
  have hpre : (replicaSwap k l : (Fin K → 𝓨) → Fin K → 𝓨) ⁻¹' Set.pi Set.univ A =
      Set.pi Set.univ (A ∘ Equiv.swap k l) := by
    ext x
    simp only [mem_preimage, mem_univ_pi, replicaSwap, Function.comp_apply]
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · have hi := h (Equiv.swap k l i)
      simpa using hi
    · have hi := h (Equiv.swap k l i)
      simpa using hi
  rw [hpre, Measure.pi_pi]
  exact Fintype.prod_equiv (Equiv.swap k l) (fun i ↦ lam₀ ((A ∘ Equiv.swap k l) i))
    (fun i ↦ lam₀ (A i)) fun i ↦ by simp

/-- Metropolis swap acceptance probability `a_{kl}(x) = min 1 (p_k(x_l) p_l(x_k) / (p_k(x_k)
p_l(x_l)))`. -/
noncomputable def swapAcceptance {𝓨 : Type*} {K : ℕ} (p : Fin K → 𝓨 → ℝ≥0) (k l : Fin K)
    (x : Fin K → 𝓨) : ℝ≥0 :=
  min 1 ((p k (x l) * p l (x k)) / (p k (x k) * p l (x l)))

theorem swapAcceptance_def {𝓨 : Type*} {K : ℕ} (p : Fin K → 𝓨 → ℝ≥0) (k l : Fin K)
    (x : Fin K → 𝓨) :
    swapAcceptance p k l x =
      min 1 ((p k (x l) * p l (x k)) / (p k (x k) * p l (x l))) := rfl

theorem swapAcceptance_symm {𝓨 : Type*} {K : ℕ} (p : Fin K → 𝓨 → ℝ≥0) (k l : Fin K) :
    swapAcceptance p k l = swapAcceptance p l k := by
  funext x
  simp only [swapAcceptance, mul_comm (p k (x l)) (p l (x k)), mul_comm (p k (x k)) (p l (x l))]

theorem swapAcceptance_le_one {𝓨 : Type*} {K : ℕ} (p : Fin K → 𝓨 → ℝ≥0) (k l : Fin K)
    (x : Fin K → 𝓨) : swapAcceptance p k l x ≤ 1 :=
  min_le_left _ _

theorem swapAcceptance_pos {𝓨 : Type*} {K : ℕ} {p : Fin K → 𝓨 → ℝ≥0}
    (hp_pos : ∀ k : Fin K, ∀ y : 𝓨, 0 < p k y) (k l : Fin K) (x : Fin K → 𝓨) :
    0 < swapAcceptance p k l x :=
  lt_min zero_lt_one (div_pos (mul_pos (hp_pos k (x l)) (hp_pos l (x k)))
    (mul_pos (hp_pos k (x k)) (hp_pos l (x l))))

@[fun_prop]
theorem measurable_swapAcceptance {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    {p : Fin K → 𝓨 → ℝ≥0} (hp_meas : ∀ k : Fin K, Measurable (p k)) (k l : Fin K) :
    Measurable (swapAcceptance p k l) := by
  have h1 : Measurable fun x : Fin K → 𝓨 ↦ p k (x l) * p l (x k) :=
    ((hp_meas k).comp (measurable_pi_apply l)).mul ((hp_meas l).comp (measurable_pi_apply k))
  have h2 : Measurable fun x : Fin K → 𝓨 ↦ p k (x k) * p l (x l) :=
    ((hp_meas k).comp (measurable_pi_apply k)).mul ((hp_meas l).comp (measurable_pi_apply l))
  exact measurable_const.min (measurable_nnreal_div h1 h2)

theorem temperingJointDensity_replicaSwap_eq {𝓨 : Type*} {K : ℕ}
    (p : Fin K → 𝓨 → ℝ≥0) (k l : Fin K) (x : Fin K → 𝓨) :
    temperingJointDensity p (replicaSwap k l x) * (p k (x k) * p l (x l)) =
      temperingJointDensity p x * (p k (x l) * p l (x k)) := by
  by_cases hkl : k = l
  · subst hkl
    simp [replicaSwap_self]
  · simp only [temperingJointDensity, replicaSwap, Function.comp_apply]
    have hl_mem : l ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨Ne.symm hkl, Finset.mem_univ l⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ p i (x (Equiv.swap k l i)))
        (Finset.mem_univ k),
      ← Finset.mul_prod_erase (Finset.univ.erase k)
        (fun i ↦ p i (x (Equiv.swap k l i))) hl_mem,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ p i (x i)) (Finset.mem_univ k),
      ← Finset.mul_prod_erase (Finset.univ.erase k) (fun i ↦ p i (x i)) hl_mem]
    have hprod_rest :
        (∏ i ∈ (Finset.univ.erase k).erase l, p i (x (Equiv.swap k l i))) =
          ∏ i ∈ (Finset.univ.erase k).erase l, p i (x i) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hil : i ≠ l := (Finset.mem_erase.mp hi).1
      have hik : i ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [Equiv.swap_apply_of_ne_of_ne hik hil]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, hprod_rest]
    ring

theorem swapAcceptance_mul_temperingJointDensity {𝓨 : Type*} {K : ℕ}
    {p : Fin K → 𝓨 → ℝ≥0} (hp_pos : ∀ k : Fin K, ∀ y : 𝓨, 0 < p k y)
    (k l : Fin K) (x : Fin K → 𝓨) :
    swapAcceptance p k l x * temperingJointDensity p x =
      min (temperingJointDensity p x) (temperingJointDensity p (replicaSwap k l x)) := by
  have hpx_pos : 0 < temperingJointDensity p x := temperingJointDensity_pos hp_pos x
  have hden_pos : 0 < p k (x k) * p l (x l) := mul_pos (hp_pos k (x k)) (hp_pos l (x l))
  have hratio :
      ((p k (x l) * p l (x k)) / (p k (x k) * p l (x l))) * temperingJointDensity p x =
        temperingJointDensity p (replicaSwap k l x) := by
    rw [div_mul_eq_mul_div, mul_comm (p k (x l) * p l (x k)) (temperingJointDensity p x),
      ← temperingJointDensity_replicaSwap_eq, mul_div_cancel_right₀ _ hden_pos.ne']
  rw [swapAcceptance, min_mul_of_nonneg _ _ hpx_pos.le, one_mul, hratio]

/-- Replica-exchange Markov kernel `S_{kl}(A | x) = a_{kl}(x) 1_A(ς_{kl} x) + (1 - a_{kl}(x))
1_A(x)` for indices `k, l : Fin K`. -/
noncomputable def replicaSwapKernel {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (p : Fin K → 𝓨 → ℝ≥0) (hp_meas : ∀ k : Fin K, Measurable (p k)) (k l : Fin K) :
    Kernel (Fin K → 𝓨) (Fin K → 𝓨) where
  toFun x := (swapAcceptance p k l x : ℝ≥0∞) • Measure.dirac (replicaSwap k l x) +
    (1 - (swapAcceptance p k l x : ℝ≥0∞)) • Measure.dirac x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
    have ha : Measurable fun x ↦ (swapAcceptance p k l x : ℝ≥0∞) :=
      (measurable_swapAcceptance hp_meas k l).coe_nnreal_ennreal
    have h1 : Measurable fun x ↦ A.indicator (1 : (Fin K → 𝓨) → ℝ≥0∞) (replicaSwap k l x) :=
      (measurable_const.indicator hA).comp (measurable_replicaSwap k l)
    have h2 : Measurable fun x ↦ A.indicator (1 : (Fin K → 𝓨) → ℝ≥0∞) x :=
      measurable_const.indicator hA
    exact (ha.mul h1).add ((measurable_const.sub ha).mul h2)

theorem replicaSwapKernel_def {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (p : Fin K → 𝓨 → ℝ≥0) (hp_meas : ∀ k : Fin K, Measurable (p k)) (k l : Fin K)
    (x : Fin K → 𝓨) :
    replicaSwapKernel p hp_meas k l x =
      (swapAcceptance p k l x : ℝ≥0∞) • Measure.dirac (replicaSwap k l x) +
        (1 - (swapAcceptance p k l x : ℝ≥0∞)) • Measure.dirac x := rfl

theorem replicaSwapKernel_apply_measurable {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (p : Fin K → 𝓨 → ℝ≥0) (hp_meas : ∀ k : Fin K, Measurable (p k)) (k l : Fin K)
    (x : Fin K → 𝓨) {A : Set (Fin K → 𝓨)} (hA : MeasurableSet A) :
    replicaSwapKernel p hp_meas k l x A =
      (swapAcceptance p k l x : ℝ≥0∞) * A.indicator 1 (replicaSwap k l x) +
        (1 - (swapAcceptance p k l x : ℝ≥0∞)) * A.indicator 1 x := by
  rw [replicaSwapKernel_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA]

theorem replicaSwapKernel_symm {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (p : Fin K → 𝓨 → ℝ≥0) (hp_meas : ∀ k : Fin K, Measurable (p k)) (k l : Fin K) :
    replicaSwapKernel p hp_meas k l = replicaSwapKernel p hp_meas l k := by
  ext x A hA
  rw [replicaSwapKernel_apply_measurable _ _ _ _ _ hA,
    replicaSwapKernel_apply_measurable _ _ _ _ _ hA,
    swapAcceptance_symm p k l, replicaSwap_symm k l]

instance instIsMarkovKernelReplicaSwapKernel {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (p : Fin K → 𝓨 → ℝ≥0) (hp_meas : ∀ k : Fin K, Measurable (p k)) (k l : Fin K) :
    IsMarkovKernel (replicaSwapKernel p hp_meas k l) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  simp only [replicaSwapKernel_apply_measurable _ _ _ _ _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, mul_one]
  exact add_tsub_cancel_of_le (ENNReal.coe_le_one_iff.mpr (swapAcceptance_le_one p k l x))

/-- Canonical exchange kernel `S_e` indexed by an unordered replica pair `e : Sym2 (Fin K)`. -/
noncomputable def symSwapKernel {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (p : Fin K → 𝓨 → ℝ≥0) (hp_meas : ∀ k : Fin K, Measurable (p k)) :
    Sym2 (Fin K) → Kernel (Fin K → 𝓨) (Fin K → 𝓨) :=
  Sym2.lift ⟨fun k l ↦ replicaSwapKernel p hp_meas k l, replicaSwapKernel_symm p hp_meas⟩

@[simp]
theorem symSwapKernel_mk {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (p : Fin K → 𝓨 → ℝ≥0) (hp_meas : ∀ k : Fin K, Measurable (p k)) (k l : Fin K) :
    symSwapKernel p hp_meas s(k, l) = replicaSwapKernel p hp_meas k l := rfl

instance instIsMarkovKernelSymSwapKernel {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (p : Fin K → 𝓨 → ℝ≥0) (hp_meas : ∀ k : Fin K, Measurable (p k)) (e : Sym2 (Fin K)) :
    IsMarkovKernel (symSwapKernel p hp_meas e) := by
  induction e using Sym2.inductionOn with
  | _ k l =>
    rw [symSwapKernel_mk]
    infer_instance

/-- Parallel tempering Markov kernel `T = (1 - ω) R + (ω / |𝓢|) ∑_{e ∈ 𝓢} S_e`. -/
noncomputable def parallelTemperingKernel {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (R : ∀ _k : Fin K, Kernel 𝓨 𝓨) [∀ k, IsMarkovKernel (R k)] (p : Fin K → 𝓨 → ℝ≥0)
    (hp_meas : ∀ k : Fin K, Measurable (p k))
    (𝓢 : Finset (Sym2 (Fin K))) (ω : ℝ) :
    Kernel (Fin K → 𝓨) (Fin K → 𝓨) where
  toFun x := ENNReal.ofReal (1 - ω) • parallelUpdateKernel R x +
    ENNReal.ofReal (ω / (𝓢.card : ℝ)) • (∑ e ∈ 𝓢, symSwapKernel p hp_meas e) x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun _ hA ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hm1 : Measurable fun x ↦ ENNReal.ofReal (1 - ω) * parallelUpdateKernel R x _ :=
      ((parallelUpdateKernel R).measurable_coe hA).const_mul _
    have hm2 : Measurable fun x ↦
        ENNReal.ofReal (ω / (𝓢.card : ℝ)) * (∑ e ∈ 𝓢, symSwapKernel p hp_meas e) x _ :=
      ((Finset.sum 𝓢 (symSwapKernel p hp_meas)).measurable_coe hA).const_mul _
    exact hm1.add hm2

theorem parallelTemperingKernel_def {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (R : ∀ _k : Fin K, Kernel 𝓨 𝓨) [∀ k, IsMarkovKernel (R k)] (p : Fin K → 𝓨 → ℝ≥0)
    (hp_meas : ∀ k : Fin K, Measurable (p k))
    (𝓢 : Finset (Sym2 (Fin K))) (ω : ℝ) (x : Fin K → 𝓨) :
    parallelTemperingKernel R p hp_meas 𝓢 ω x =
      ENNReal.ofReal (1 - ω) • parallelUpdateKernel R x +
        ENNReal.ofReal (ω / (𝓢.card : ℝ)) • (∑ e ∈ 𝓢, symSwapKernel p hp_meas e) x := rfl

theorem parallelTemperingKernel_apply_set {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (R : ∀ _k : Fin K, Kernel 𝓨 𝓨) [∀ k, IsMarkovKernel (R k)] (p : Fin K → 𝓨 → ℝ≥0)
    (hp_meas : ∀ k : Fin K, Measurable (p k))
    (𝓢 : Finset (Sym2 (Fin K))) (ω : ℝ) (x : Fin K → 𝓨) (A : Set (Fin K → 𝓨)) :
    parallelTemperingKernel R p hp_meas 𝓢 ω x A =
      ENNReal.ofReal (1 - ω) * parallelUpdateKernel R x A +
        ENNReal.ofReal (ω / (𝓢.card : ℝ)) * ∑ e ∈ 𝓢, symSwapKernel p hp_meas e x A := by
  rw [parallelTemperingKernel_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Kernel.finsetSum_apply']

theorem isMarkovKernel_parallelTemperingKernel {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (R : ∀ _k : Fin K, Kernel 𝓨 𝓨) [∀ k, IsMarkovKernel (R k)] (p : Fin K → 𝓨 → ℝ≥0)
    (hp_meas : ∀ k : Fin K, Measurable (p k))
    {𝓢 : Finset (Sym2 (Fin K))} (h𝓢 : 𝓢.Nonempty) {ω : ℝ} (hω₀ : 0 ≤ ω) (hω₁ : ω < 1) :
    IsMarkovKernel (parallelTemperingKernel R p hp_meas 𝓢 ω) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [parallelTemperingKernel_apply_set, measure_univ, mul_one,
    Finset.sum_congr rfl fun _ _ ↦ measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (𝓢.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h𝓢.card_pos.ne'
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (div_nonneg hω₀ (Nat.cast_nonneg _)),
    div_mul_cancel₀ _ hcard, ← ENNReal.ofReal_add (sub_nonneg.mpr hω₁.le) hω₀]
  norm_num

theorem parallelTemperingKernel_zero_weight {𝓨 : Type*} [MeasurableSpace 𝓨] {K : ℕ}
    (R : ∀ _k : Fin K, Kernel 𝓨 𝓨) [∀ k, IsMarkovKernel (R k)] (p : Fin K → 𝓨 → ℝ≥0)
    (hp_meas : ∀ k : Fin K, Measurable (p k)) (𝓢 : Finset (Sym2 (Fin K))) :
    parallelTemperingKernel R p hp_meas 𝓢 0 = parallelUpdateKernel R := by
  ext x A _
  rw [parallelTemperingKernel_apply_set]
  simp

end SettingAndKernels

/-! ### Invariance and Reversibility of Parallel Tempering -/

section InvarianceAndReversibility

variable {𝓨 : Type*} [MeasurableSpace 𝓨]

private theorem bind_parallelUpdateKernel_pi_of_invariant {K : ℕ}
    (R : ∀ _k : Fin K, Kernel 𝓨 𝓨) [∀ k, IsMarkovKernel (R k)]
    (π_k : ∀ _k : Fin K, Measure 𝓨) [∀ k, IsProbabilityMeasure (π_k k)]
    (hinv : ∀ k : Fin K, (R k).Invariant (π_k k)) :
    (parallelUpdateKernel R).Invariant (Measure.pi π_k) := by
  refine (Measure.pi_eq fun A hA ↦ ?_).symm
  rw [Measure.bind_apply (MeasurableSet.univ_pi hA) (parallelUpdateKernel R).aemeasurable]
  have heq : (fun x : Fin K → 𝓨 ↦ parallelUpdateKernel R x (Set.pi Set.univ A)) =
      fun x ↦ ∏ k : Fin K, R k (x k) (A k) := by
    ext x
    exact parallelUpdateKernel_apply_pi R x A
  rw [heq, lintegral_fintype_prod_eq_prod π_k (fun k y ↦ R k y (A k))
    fun k ↦ (R k).measurable_coe (hA k)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← Measure.bind_apply (hA k) (R k).aemeasurable, (hinv k).def]

/-- Invariance of the parallel update kernel `R` under `π = ⨂_k π_k`. -/
theorem parallelUpdateKernel_invariant {K : ℕ} (lam₀ : Measure 𝓨)
    {p : Fin K → 𝓨 → ℝ≥0} (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {R : ∀ _k : Fin K, Kernel 𝓨 𝓨} [∀ k, IsMarkovKernel (R k)]
    (hR : ∀ k : Fin K, (R k).Invariant (replicaTarget lam₀ p k)) :
    (parallelUpdateKernel R).Invariant (temperingTarget lam₀ p) := by
  have hprob : ∀ k : Fin K, IsProbabilityMeasure (replicaTarget lam₀ p k) := fun k ↦
    isProbabilityMeasure_withDensity (hp_int k)
  exact bind_parallelUpdateKernel_pi_of_invariant R (replicaTarget lam₀ p) hR

/-- Reversibility of the coordinate-exchange kernel `S_{kl}` with respect to `π = p λ_0^{⊗ K}`. -/
theorem replicaSwapKernel_isReversible {K : ℕ} (lam₀ : Measure 𝓨) [SigmaFinite lam₀]
    {p : Fin K → 𝓨 → ℝ≥0} (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k : Fin K, ∀ y : 𝓨, 0 < p k y) (k l : Fin K) :
    (replicaSwapKernel p hp_meas k l).IsReversible (temperingTarget lam₀ p) := by
  intro A B hA hB
  set lamK : Measure (Fin K → 𝓨) := Measure.pi fun _ : Fin K ↦ lam₀
  have hπ_eq : temperingTarget lam₀ p =
      lamK.withDensity fun x ↦ (temperingJointDensity p x : ℝ≥0∞) :=
    temperingTarget_eq_withDensity lam₀ p hp_meas
  have hpK_meas : Measurable fun x ↦ (temperingJointDensity p x : ℝ≥0∞) :=
    (measurable_temperingJointDensity hp_meas).coe_nnreal_ennreal
  have ha_meas : Measurable fun x ↦ (swapAcceptance p k l x : ℝ≥0∞) :=
    (measurable_swapAcceptance hp_meas k l).coe_nnreal_ennreal
  have hswap_meas : Measurable (replicaSwap k l : (Fin K → 𝓨) → Fin K → 𝓨) :=
    measurable_replicaSwap k l
  have hmp_swap : MeasurePreserving (replicaSwap k l : (Fin K → 𝓨) → Fin K → 𝓨) lamK lamK :=
    measurePreserving_replicaSwap lam₀ k l
  have hsplit : ∀ {C D : Set (Fin K → 𝓨)}, MeasurableSet C → MeasurableSet D →
      ∫⁻ x in C, replicaSwapKernel p hp_meas k l x D ∂temperingTarget lam₀ p =
        (∫⁻ x, (C.indicator 1 x) * (D.indicator 1 (replicaSwap k l x)) *
            ((swapAcceptance p k l x : ℝ≥0∞) * (temperingJointDensity p x : ℝ≥0∞)) ∂lamK) +
          ∫⁻ x in C ∩ D, (1 - (swapAcceptance p k l x : ℝ≥0∞)) ∂temperingTarget lam₀ p := by
    intro C D hC hD
    have h1_meas : Measurable fun x ↦
        (swapAcceptance p k l x : ℝ≥0∞) * D.indicator (1 : (Fin K → 𝓨) → ℝ≥0∞)
          (replicaSwap k l x) :=
      ha_meas.mul ((measurable_const.indicator hD).comp hswap_meas)
    calc
      ∫⁻ x in C, replicaSwapKernel p hp_meas k l x D ∂temperingTarget lam₀ p =
          ∫⁻ x in C, ((swapAcceptance p k l x : ℝ≥0∞) * D.indicator 1 (replicaSwap k l x) +
            (1 - (swapAcceptance p k l x : ℝ≥0∞)) * D.indicator 1 x)
            ∂temperingTarget lam₀ p :=
        setLIntegral_congr_fun hC fun x _ ↦ replicaSwapKernel_apply_measurable p hp_meas k l x hD
      _ = (∫⁻ x in C, (swapAcceptance p k l x : ℝ≥0∞) * D.indicator 1 (replicaSwap k l x)
              ∂temperingTarget lam₀ p) +
            ∫⁻ x in C, (1 - (swapAcceptance p k l x : ℝ≥0∞)) * D.indicator 1 x
              ∂temperingTarget lam₀ p :=
        lintegral_add_left h1_meas _
      _ = (∫⁻ x, (C.indicator 1 x) * (D.indicator 1 (replicaSwap k l x)) *
              ((swapAcceptance p k l x : ℝ≥0∞) * (temperingJointDensity p x : ℝ≥0∞)) ∂lamK) +
            ∫⁻ x in C ∩ D, (1 - (swapAcceptance p k l x : ℝ≥0∞)) ∂temperingTarget lam₀ p := by
        congr 1
        · rw [hπ_eq, setLIntegral_withDensity_eq_setLIntegral_mul _ hpK_meas h1_meas hC,
            ← lintegral_indicator hC]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ C <;> simp [hx, mul_comm, mul_left_comm, mul_assoc]
        · have hind_eq : (fun x ↦ (1 - (swapAcceptance p k l x : ℝ≥0∞)) *
                D.indicator (1 : (Fin K → 𝓨) → ℝ≥0∞) x) =
              D.indicator (fun x ↦ 1 - (swapAcceptance p k l x : ℝ≥0∞)) := by
            ext x
            by_cases hx : x ∈ D <;> simp [hx]
          rw [hind_eq, setLIntegral_indicator hD, Set.inter_comm C D]
  have hflux_symm :
      (∫⁻ x, (A.indicator 1 x) * (B.indicator 1 (replicaSwap k l x)) *
          ((swapAcceptance p k l x : ℝ≥0∞) * (temperingJointDensity p x : ℝ≥0∞)) ∂lamK) =
        ∫⁻ x, (B.indicator 1 x) * (A.indicator 1 (replicaSwap k l x)) *
          ((swapAcceptance p k l x : ℝ≥0∞) * (temperingJointDensity p x : ℝ≥0∞)) ∂lamK := by
    have hmin_eq : ∀ x : Fin K → 𝓨,
        (swapAcceptance p k l x : ℝ≥0∞) * (temperingJointDensity p x : ℝ≥0∞) =
          min (temperingJointDensity p x : ℝ≥0∞)
            (temperingJointDensity p (replicaSwap k l x) : ℝ≥0∞) := fun x ↦ by
      rw [← ENNReal.coe_mul, swapAcceptance_mul_temperingJointDensity hp_pos k l x, ENNReal.coe_min]
    have hmin_swap : ∀ x : Fin K → 𝓨,
        min (temperingJointDensity p (replicaSwap k l x) : ℝ≥0∞)
            (temperingJointDensity p (replicaSwap k l (replicaSwap k l x)) : ℝ≥0∞) =
          min (temperingJointDensity p x : ℝ≥0∞)
            (temperingJointDensity p (replicaSwap k l x) : ℝ≥0∞) := fun x ↦ by
      rw [replicaSwap_invol, min_comm]
    have hf_meas : Measurable fun x : Fin K → 𝓨 ↦
        (A.indicator 1 x) * (B.indicator 1 (replicaSwap k l x)) *
          ((swapAcceptance p k l x : ℝ≥0∞) * (temperingJointDensity p x : ℝ≥0∞)) :=
      ((measurable_const.indicator hA).mul ((measurable_const.indicator hB).comp hswap_meas)).mul
        (ha_meas.mul hpK_meas)
    have hcomp_eq : (fun x : Fin K → 𝓨 ↦
        (A.indicator 1 (replicaSwap k l x)) *
          (B.indicator 1 (replicaSwap k l (replicaSwap k l x))) *
          ((swapAcceptance p k l (replicaSwap k l x) : ℝ≥0∞) *
            (temperingJointDensity p (replicaSwap k l x) : ℝ≥0∞))) =
        fun x : Fin K → 𝓨 ↦
          (B.indicator 1 x) * (A.indicator 1 (replicaSwap k l x)) *
            ((swapAcceptance p k l x : ℝ≥0∞) * (temperingJointDensity p x : ℝ≥0∞)) := by
      ext x
      rw [hmin_eq (replicaSwap k l x), hmin_swap x, ← hmin_eq x, replicaSwap_invol,
        mul_comm (A.indicator 1 (replicaSwap k l x)) (B.indicator 1 x)]
    calc
      (∫⁻ x, (A.indicator 1 x) * (B.indicator 1 (replicaSwap k l x)) *
          ((swapAcceptance p k l x : ℝ≥0∞) * (temperingJointDensity p x : ℝ≥0∞)) ∂lamK) =
          ∫⁻ u, (A.indicator 1 (replicaSwap k l u)) *
              (B.indicator 1 (replicaSwap k l (replicaSwap k l u))) *
              ((swapAcceptance p k l (replicaSwap k l u) : ℝ≥0∞) *
                (temperingJointDensity p (replicaSwap k l u) : ℝ≥0∞)) ∂lamK := by
        conv_lhs => rw [← hmp_swap.map_eq]
        rw [lintegral_map hf_meas hmp_swap.measurable]
      _ = ∫⁻ u, (B.indicator 1 u) * (A.indicator 1 (replicaSwap k l u)) *
              ((swapAcceptance p k l u : ℝ≥0∞) * (temperingJointDensity p u : ℝ≥0∞)) ∂lamK := by
        rw [hcomp_eq]
  rw [hsplit hA hB, hsplit hB hA, hflux_symm, Set.inter_comm A B]

/-- `π`-invariance of the coordinate-exchange kernel `S_{kl}`. -/
theorem replicaSwapKernel_invariant {K : ℕ} (lam₀ : Measure 𝓨) [SigmaFinite lam₀]
    {p : Fin K → 𝓨 → ℝ≥0} (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k : Fin K, ∀ y : 𝓨, 0 < p k y) (k l : Fin K) :
    (replicaSwapKernel p hp_meas k l).Invariant (temperingTarget lam₀ p) :=
  (replicaSwapKernel_isReversible lam₀ hp_meas hp_pos k l).invariant

/-- Reversibility of the unordered exchange kernel `S_e` for `e : Sym2 (Fin K)`. -/
theorem symSwapKernel_isReversible {K : ℕ} (lam₀ : Measure 𝓨) [SigmaFinite lam₀]
    {p : Fin K → 𝓨 → ℝ≥0} (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k : Fin K, ∀ y : 𝓨, 0 < p k y) (e : Sym2 (Fin K)) :
    (symSwapKernel p hp_meas e).IsReversible (temperingTarget lam₀ p) := by
  induction e using Sym2.inductionOn with
  | _ k l => exact replicaSwapKernel_isReversible lam₀ hp_meas hp_pos k l

/-- `π`-invariance of the unordered exchange kernel `S_e` for `e : Sym2 (Fin K)`. -/
theorem symSwapKernel_invariant {K : ℕ} (lam₀ : Measure 𝓨) [SigmaFinite lam₀]
    {p : Fin K → 𝓨 → ℝ≥0} (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k : Fin K, ∀ y : 𝓨, 0 < p k y) (e : Sym2 (Fin K)) :
    (symSwapKernel p hp_meas e).Invariant (temperingTarget lam₀ p) :=
  (symSwapKernel_isReversible lam₀ hp_meas hp_pos e).invariant

/-- `π`-invariance of the parallel tempering kernel `T`. -/
theorem parallelTemperingKernel_invariant {K : ℕ} (lam₀ : Measure 𝓨) [SigmaFinite lam₀]
    {p : Fin K → 𝓨 → ℝ≥0} (hp_meas : ∀ k : Fin K, Measurable (p k))
    (hp_pos : ∀ k : Fin K, ∀ y : 𝓨, 0 < p k y)
    (hp_int : ∀ k : Fin K, ∫⁻ y, (p k y : ℝ≥0∞) ∂lam₀ = 1)
    {R : ∀ _k : Fin K, Kernel 𝓨 𝓨} [∀ k, IsMarkovKernel (R k)]
    (hR : ∀ k : Fin K, (R k).Invariant (replicaTarget lam₀ p k))
    {𝓢 : Finset (Sym2 (Fin K))} (h𝓢 : 𝓢.Nonempty) {ω : ℝ} (hω₀ : 0 ≤ ω) (hω₁ : ω < 1) :
    (parallelTemperingKernel R p hp_meas 𝓢 ω).Invariant (temperingTarget lam₀ p) := by
  have hR_inv := parallelUpdateKernel_invariant lam₀ hp_int hR
  have hS_inv : ∀ e ∈ 𝓢, (symSwapKernel p hp_meas e).Invariant (temperingTarget lam₀ p) :=
    fun e _ ↦ symSwapKernel_invariant lam₀ hp_meas hp_pos e
  ext A hA
  rw [Measure.bind_apply hA
    (parallelTemperingKernel R p hp_meas 𝓢 ω).aemeasurable]
  simp_rw [parallelTemperingKernel_apply_set]
  have hmR : Measurable fun x ↦ ENNReal.ofReal (1 - ω) * parallelUpdateKernel R x A :=
    ((parallelUpdateKernel R).measurable_coe hA).const_mul _
  rw [lintegral_add_left hmR, lintegral_const_mul _ ((parallelUpdateKernel R).measurable_coe hA),
    ← Measure.bind_apply hA (parallelUpdateKernel R).aemeasurable, hR_inv.def]
  have hm_sum : Measurable fun x ↦ ∑ e ∈ 𝓢, symSwapKernel p hp_meas e x A :=
    Finset.measurable_sum 𝓢 fun e _ ↦ (symSwapKernel p hp_meas e).measurable_coe hA
  have hl_sum :
      (∫⁻ x, ∑ e ∈ 𝓢, symSwapKernel p hp_meas e x A ∂temperingTarget lam₀ p) =
        ∑ e ∈ 𝓢, ∫⁻ x, symSwapKernel p hp_meas e x A ∂temperingTarget lam₀ p := by
    refine Finset.cons_induction (by simp) ?_ 𝓢
    intro a s _ ih
    simp_rw [Finset.sum_cons]
    rw [lintegral_add_left ((symSwapKernel p hp_meas a).measurable_coe hA), ih]
  rw [lintegral_const_mul _ hm_sum, hl_sum]
  have hsum_eq : (∑ e ∈ 𝓢, ∫⁻ x, symSwapKernel p hp_meas e x A ∂temperingTarget lam₀ p) =
      (𝓢.card : ℝ≥0∞) * temperingTarget lam₀ p A := by
    have hterm : ∀ e ∈ 𝓢, ∫⁻ x, symSwapKernel p hp_meas e x A ∂temperingTarget lam₀ p =
        temperingTarget lam₀ p A := fun e he ↦ by
      rw [← Measure.bind_apply hA (symSwapKernel p hp_meas e).aemeasurable, (hS_inv e he).def]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq, ← mul_assoc, ← ENNReal.ofReal_natCast]
  have hcard : (𝓢.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h𝓢.card_pos.ne'
  rw [← ENNReal.ofReal_mul (div_nonneg hω₀ (Nat.cast_nonneg _)), div_mul_cancel₀ _ hcard,
    ← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr hω₁.le) hω₀]
  norm_num

end InvarianceAndReversibility

end Papers.arxiv_2608_03353
