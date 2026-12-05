module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Flamich, Öykü Sıla Güner, Yanxiao
   Liu, Deniz Gündüz, "Scalable Differentially Private Data Compression via Diffusion and
   Stochastic Codes", arXiv:2607.03392, https://arxiv.org/abs/2607.03392. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03392.Defs
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.PointProcess.Poisson.Laplace
import TauCeti.Probability.Renewal.Exponential.Poisson

/-!
# Simplex Order-Statistic and Marked Poisson Tail Lemmas for PPR (`arXiv:2607.03392`)

Proves the finite-simplex exponential order-statistic integral identity and the post-`k` marked
Poisson tail void probability supporting the first-principles proof of exact PPR sampling and
Liu et al. (2024) Theorem 4.3 (`main.tex:922-959, 1045-1113`).

## Main results

- `lintegral_simplex_prod`: simplex integral identity
  `∫_{0 < u_0 < ... < u_{k-1} < t} ∏_i g(u_i) = (∫_{(0, t)} g)^k / k!`.
- `lintegral_exp_prefix_sums`, `lintegral_ordered_exp_prod`: shearing change of variables from
  i.i.d. `Exp(1)` interarrival gaps to ordered arrival times.
- `expMeasure_gt_pprScore`: exact survival probability `P(V * (y / r)^α > s) = exp(-s (r / y)^α)`.
- `ppr_tail_void_prob`: exact void probability for the post-`k` marked Poisson tail via
  `TauCeti.Probability.isPoissonRandomMeasure_renewalArrivalMeasure_of_expMeasure` and
  `TauCeti.Probability.IsPoissonRandomMeasure.laplaceFunctional_eq_expNeg`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_03392

private lemma measurable_exponentialPDF_one : Measurable (ProbabilityTheory.exponentialPDF 1) := by
  unfold ProbabilityTheory.exponentialPDF
  exact (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal

private lemma lintegral_expMeasure_one {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : ℝ, f x ∂expMeasure 1 =
      ∫⁻ x in Ioi (0 : ℝ), f x * ENNReal.ofReal (Real.exp (-x)) := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi,
    lintegral_withDensity_eq_lintegral_mul₀ measurable_exponentialPDF_one.aemeasurable
      hf.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [Pi.mul_apply, ProbabilityTheory.exponentialPDF_of_nonneg (Set.mem_Ioi.mp hx).le,
    one_mul, one_mul, mul_comm]

/-! ### Section 1: Simplex Order-Statistic Exponential Integral Identity -/

/-- The open simplex `{u : Fin k → ℝ | (∀ i, u i ∈ Ioo 0 t) ∧ StrictMono u}` has product
integral `(∫⁻ u in Ioo 0 t, g u) ^ k / k!` for any measurable `g : ℝ → ℝ≥0∞`. -/
theorem lintegral_simplex_prod (k : ℕ) (t : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u : Fin k → ℝ,
        Set.indicator {u : Fin k → ℝ | (∀ i, u i ∈ Ioo 0 t) ∧ StrictMono u}
          (fun u ↦ ∏ i : Fin k, g (u i)) u ∂Measure.pi (fun _ ↦ volume) =
      (∫⁻ y in Ioo (0 : ℝ) t, g y) ^ k / (Nat.factorial k : ℝ≥0∞) := by
  let S : Equiv.Perm (Fin k) → Set (Fin k → ℝ) := fun σ ↦
    {u | (∀ i, u i ∈ Ioo 0 t) ∧ StrictMono (u ∘ σ)}
  have hS_meas (σ : Equiv.Perm (Fin k)) : MeasurableSet (S σ) := by
    have h1 : MeasurableSet {u : Fin k → ℝ | ∀ i, u i ∈ Ioo 0 t} := by
      rw [show {u : Fin k → ℝ | ∀ i, u i ∈ Ioo 0 t} =
          ⋂ i : Fin k, (fun u : Fin k → ℝ ↦ u i) ⁻¹' Ioo 0 t by ext; simp]
      exact MeasurableSet.iInter fun i ↦ measurableSet_Ioo.preimage (measurable_pi_apply i)
    have h2 : MeasurableSet {u : Fin k → ℝ | StrictMono (u ∘ σ)} := by
      have heq : {u : Fin k → ℝ | StrictMono (u ∘ σ)} =
          ⋂ p : {p : Fin k × Fin k // p.1 < p.2}, {u | u (σ p.1.1) < u (σ p.1.2)} := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, StrictMono, Function.comp_apply,
          Subtype.forall, Prod.forall]
      rw [heq]
      exact MeasurableSet.iInter fun p ↦
        measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
    exact h1.inter h2
  have hdisj : Pairwise (Disjoint on S) := by
    intro σ τ hne
    rw [Function.onFun, Set.disjoint_left]
    intro u hσ hτ
    apply hne
    refine Equiv.ext fun i ↦ ?_
    have hσ_mono : StrictMono (u ∘ σ) := hσ.2
    have hτ_mono : StrictMono (u ∘ τ) := hτ.2
    have hmono_aut : StrictMono (σ.symm ∘ τ) := by
      intro a b hab
      by_contra hnot
      push Not at hnot
      have hle : (u ∘ σ) (σ.symm (τ b)) ≤ (u ∘ σ) (σ.symm (τ a)) := hσ_mono.monotone hnot
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at hle
      exact not_lt_of_ge hle (hτ_mono hab)
    have hid : ∀ j : Fin k, σ.symm (τ j) = j := by
      intro j
      have hge : ∀ a : Fin k, a ≤ σ.symm (τ a) := by
        cases k with
        | zero => intro a; exact a.elim0
        | succ m =>
          intro a
          induction a using Fin.induction with
          | zero => exact Fin.zero_le _
          | succ a ih =>
            have hlt : σ.symm (τ a.castSucc) < σ.symm (τ a.succ) := hmono_aut Fin.castSucc_lt_succ
            change a.val + 1 ≤ (σ.symm (τ a.succ)).val
            exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)
      have hle : ∀ a : Fin k, σ.symm (τ a) ≤ a := by
        intro a
        have hsum_eq : ∑ x : Fin k, (σ.symm (τ x)).val = ∑ x : Fin k, x.val :=
          Equiv.sum_comp (τ.trans σ.symm) (fun x : Fin k ↦ x.val)
        by_contra hgt
        push Not at hgt
        have hlt_sum : ∑ x : Fin k, x.val < ∑ x : Fin k, (σ.symm (τ x)).val :=
          Finset.sum_lt_sum (fun x _ ↦ hge x) ⟨a, Finset.mem_univ a, hgt⟩
        omega
      exact le_antisymm (hle j) (hge j)
    exact ((Equiv.symm_apply_eq σ).mp (hid i)).symm
  have hperm_eq (σ : Equiv.Perm (Fin k)) :
      ∫⁻ u : Fin k → ℝ, (S σ).indicator (fun u ↦ ∏ i : Fin k, g (u i)) u
          ∂Measure.pi (fun _ ↦ volume) =
        ∫⁻ u : Fin k → ℝ, (S 1).indicator (fun u ↦ ∏ i : Fin k, g (u i)) u
          ∂Measure.pi (fun _ ↦ volume) := by
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ.symm)
        (Measure.pi (fun _ : Fin k ↦ volume)) (Measure.pi (fun _ : Fin k ↦ volume)) :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin k ↦ volume) σ.symm
    have hf_meas : Measurable ((S 1).indicator (fun u : Fin k → ℝ ↦ ∏ i : Fin k, g (u i))) :=
      (Finset.measurable_prod _ fun i _ ↦ hg.comp (measurable_pi_apply i)).indicator (hS_meas 1)
    rw [← hmp.lintegral_comp hf_meas]
    refine lintegral_congr fun u ↦ ?_
    have heq_apply (j : Fin k) :
        (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ.symm u) j = u (σ j) := by
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    have hmem : MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ.symm u ∈ S 1 ↔ u ∈ S σ := by
      simp only [S, Set.mem_ofPred_eq, heq_apply]
      have hcomp :
          (MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) σ.symm u ∘ (1 : Equiv.Perm (Fin k))) =
            u ∘ σ := by
        ext j; exact heq_apply j
      rw [hcomp]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun i ↦ by simpa using h1 (σ.symm i), h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨fun i ↦ h1 (σ i), h2⟩
    by_cases hu : u ∈ S σ
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hmem.mpr hu)]
      simp only [heq_apply]
      exact (Equiv.prod_comp σ (fun i ↦ g (u i))).symm
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hmem.mp hu)]
  have hpi_prod (m : ℕ) :
      ∫⁻ u : Fin m → ℝ,
          (Set.univ.pi (fun _ : Fin m ↦ Ioo 0 t)).indicator (fun u ↦ ∏ i : Fin m, g (u i)) u
          ∂Measure.pi (fun _ ↦ volume) = (∫⁻ y in Ioo (0 : ℝ) t, g y) ^ m := by
    induction m with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero]
      rw [lintegral_indicator (MeasurableSet.univ_pi fun i ↦ i.elim0), setLIntegral_one]
      have huniv : Set.univ.pi (fun _ : Fin 0 ↦ Ioo (0 : ℝ) t) = Set.univ := by ext; simp
      rw [huniv, Measure.pi_univ]
      simp
    | succ m ih =>
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) 0
      have hmeas_ind : Measurable
          ((Set.univ.pi (fun _ : Fin (m + 1) ↦ Ioo 0 t)).indicator
            (fun u : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), g (u i))) :=
        (Finset.measurable_prod _ fun i _ ↦ hg.comp (measurable_pi_apply i)).indicator
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
      rw [← hmp.symm.lintegral_comp hmeas_ind, lintegral_prod]
      swap
      · exact (hmeas_ind.comp (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable).aemeasurable
      have hsplit : ∀ x : ℝ, ∀ v : Fin m → ℝ,
          (Set.univ.pi (fun _ : Fin (m + 1) ↦ Ioo 0 t)).indicator
            (fun u : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), g (u i))
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (x, v)) =
          (Ioo 0 t).indicator g x *
            (Set.univ.pi (fun _ : Fin m ↦ Ioo 0 t)).indicator
              (fun w : Fin m → ℝ ↦ ∏ i : Fin m, g (w i)) v := by
        intro x v
        set u := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (x, v)
        have hu0 : u 0 = x := by simp [u]
        have hus : ∀ j : Fin m, u (Fin.succAbove 0 j) = v j := fun j ↦ by simp [u]
        have hmem : u ∈ Set.univ.pi (fun _ : Fin (m + 1) ↦ Ioo 0 t) ↔
            x ∈ Ioo 0 t ∧ v ∈ Set.univ.pi (fun _ : Fin m ↦ Ioo 0 t) := by
          simp only [Set.mem_univ_pi]
          constructor
          · intro h; exact ⟨hu0 ▸ h 0, fun j ↦ hus j ▸ h (Fin.succAbove 0 j)⟩
          · rintro ⟨hx, hv⟩ i
            refine Fin.cases (hu0.symm ▸ hx) (fun j ↦ ?_) i
            simpa only [Fin.succAbove_zero] using (hus j).symm ▸ hv j
        by_cases hx : x ∈ Ioo 0 t <;> by_cases hv : v ∈ Set.univ.pi (fun _ : Fin m ↦ Ioo 0 t)
        · rw [Set.indicator_of_mem (hmem.mpr ⟨hx, hv⟩), Set.indicator_of_mem hx,
            Set.indicator_of_mem hv, Fin.prod_univ_succAbove _ 0, hu0]
          congr 1
        · rw [Set.indicator_of_notMem (mt hmem.mp (by tauto)), Set.indicator_of_notMem hv, mul_zero]
        · rw [Set.indicator_of_notMem (mt hmem.mp (by tauto)), Set.indicator_of_notMem hx, zero_mul]
        · rw [Set.indicator_of_notMem (mt hmem.mp (by tauto)), Set.indicator_of_notMem hx, zero_mul]
      simp_rw [hsplit]
      have hmeas_v : Measurable
          ((Set.univ.pi (fun _ : Fin m ↦ Ioo 0 t)).indicator
            (fun w : Fin m → ℝ ↦ ∏ i : Fin m, g (w i))) :=
        (Finset.measurable_prod _ fun i _ ↦ hg.comp (measurable_pi_apply i)).indicator
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
      simp_rw [lintegral_const_mul _ hmeas_v, ih]
      rw [lintegral_mul_const _ (hg.indicator measurableSet_Ioo),
        lintegral_indicator measurableSet_Ioo, pow_succ']
  have hae_union :
      (fun u : Fin k → ℝ ↦ ∑ σ : Equiv.Perm (Fin k),
          (S σ).indicator (fun u ↦ ∏ i : Fin k, g (u i)) u) =ᵐ[Measure.pi (fun _ ↦ volume)]
        (Set.univ.pi (fun _ : Fin k ↦ Ioo 0 t)).indicator (fun u ↦ ∏ i : Fin k, g (u i)) := by
    let diag : Set (Fin k → ℝ) :=
      ⋃ (p : {p : Fin k × Fin k // p.1 ≠ p.2}), {u | u p.1.1 = u p.1.2}
    have hdiag_zero : Measure.pi (fun _ : Fin k ↦ volume) diag = 0 := by
      refine measure_iUnion_null fun ⟨⟨i, j⟩, hij⟩ ↦ ?_
      cases k with
      | zero => exact i.elim0
      | succ m =>
        have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) i
        have hmeas_eq : MeasurableSet {u : Fin (m + 1) → ℝ | u i = u j} :=
          measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
        obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hij.symm
        dsimp only at hl
        rw [← hmp.symm.measure_preimage hmeas_eq.nullMeasurableSet,
          Measure.prod_apply_symm
            (hmeas_eq.preimage (MeasurableEquiv.piFinSuccAbove _ i).symm.measurable)]
        have hslice (v : Fin m → ℝ) :
            volume ((fun x : ℝ ↦ (x, v)) ⁻¹' ((MeasurableEquiv.piFinSuccAbove
              (fun _ : Fin (m + 1) ↦ ℝ) i).symm ⁻¹' {u | u i = u j})) = 0 := by
          have hset : (fun x : ℝ ↦ (x, v)) ⁻¹' ((MeasurableEquiv.piFinSuccAbove
              (fun _ : Fin (m + 1) ↦ ℝ) i).symm ⁻¹' {u | u i = u j}) = {v l} := by
            ext x
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
            have h1 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
                (x, v) i = x := by simp
            have h2 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
                (x, v) j = v l := by rw [← hl]; simp
            rw [h1, h2]
          rw [hset, Real.volume_singleton]
        simp_rw [hslice]
        simp
    filter_upwards [compl_mem_ae_iff.mpr hdiag_zero] with u hu
    have hu_inj : Function.Injective u := by
      intro a b hab
      by_contra hne
      exact hu (Set.mem_iUnion.mpr ⟨⟨(a, b), hne⟩, hab⟩)
    by_cases hbox : u ∈ Set.univ.pi (fun _ : Fin k ↦ Ioo 0 t)
    · rw [Set.indicator_of_mem hbox]
      let σ₀ : Equiv.Perm (Fin k) := Tuple.sort u
      have hσ₀ : u ∈ S σ₀ := by
        refine ⟨fun i ↦ hbox i (Set.mem_univ i), ?_⟩
        exact (Tuple.monotone_sort u).strictMono_of_injective (hu_inj.comp σ₀.injective)
      rw [Finset.sum_eq_single σ₀]
      · exact Set.indicator_of_mem hσ₀ _
      · intro σ _ hne
        have hnot : u ∉ S σ := fun hmem ↦ Set.disjoint_left.mp (hdisj hne) hmem hσ₀
        exact Set.indicator_of_notMem hnot _
      · intro h; exact (h (Finset.mem_univ σ₀)).elim
    · rw [Set.indicator_of_notMem hbox]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hnot : u ∉ S σ := fun hmem ↦ hbox (fun i _ ↦ hmem.1 i)
      exact Set.indicator_of_notMem hnot _
  have hsum_int :
      (Nat.factorial k : ℝ≥0∞) *
        ∫⁻ u : Fin k → ℝ, (S 1).indicator (fun u ↦ ∏ i : Fin k, g (u i)) u
          ∂Measure.pi (fun _ ↦ volume) = (∫⁻ y in Ioo (0 : ℝ) t, g y) ^ k := by
    calc
      (Nat.factorial k : ℝ≥0∞) *
          ∫⁻ u : Fin k → ℝ, (S 1).indicator (fun u ↦ ∏ i : Fin k, g (u i)) u
            ∂Measure.pi (fun _ ↦ volume)
        = ∑ σ : Equiv.Perm (Fin k),
            ∫⁻ u : Fin k → ℝ, (S σ).indicator (fun u ↦ ∏ i : Fin k, g (u i)) u
              ∂Measure.pi (fun _ ↦ volume) := by
          simp_rw [hperm_eq]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      _ = ∫⁻ u : Fin k → ℝ, ∑ σ : Equiv.Perm (Fin k),
            (S σ).indicator (fun u ↦ ∏ i : Fin k, g (u i)) u ∂Measure.pi (fun _ ↦ volume) := by
          rw [lintegral_finsetSum]
          intro σ _
          exact (Finset.measurable_prod _ fun i _ ↦ hg.comp (measurable_pi_apply i)).indicator
            (hS_meas σ)
      _ = ∫⁻ u : Fin k → ℝ,
            (Set.univ.pi (fun _ : Fin k ↦ Ioo 0 t)).indicator (fun u ↦ ∏ i : Fin k, g (u i)) u
            ∂Measure.pi (fun _ ↦ volume) := lintegral_congr_ae hae_union
      _ = (∫⁻ y in Ioo (0 : ℝ) t, g y) ^ k := hpi_prod k
  have hS1 : S 1 = {u : Fin k → ℝ | (∀ i, u i ∈ Ioo 0 t) ∧ StrictMono u} := by
    ext u; simp [S]
  rw [← hS1, ENNReal.eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    (ENNReal.natCast_ne_top _)]
  exact hsum_int

/-- Shearing change of variables from i.i.d. `Exp(1)` interarrival gaps `(e_0, ..., e_k)` to
ordered arrival times `0 < t_0 < ... < t_k`. -/
theorem lintegral_exp_prefix_sums (k : ℕ) {H : (Fin (k + 1) → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ e : Fin (k + 1) → ℝ, H (fun j ↦ ∑ i : Fin (k + 1) with i ≤ j, e i)
        ∂Measure.pi (fun _ ↦ expMeasure 1) =
      ∫⁻ t : Fin (k + 1) → ℝ,
        Set.indicator {t : Fin (k + 1) → ℝ | (∀ i, 0 < t i) ∧ StrictMono t}
          (fun t ↦ H t * ENNReal.ofReal (Real.exp (-t (Fin.last k)))) t
        ∂Measure.pi (fun _ ↦ volume) := by
  have : IsProbabilityMeasure (expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  induction k with
  | zero =>
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin 1 ↦ expMeasure 1) 0
    have hmpv := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin 1 ↦ (volume : Measure ℝ)) 0
    have hlhs : ∫⁻ e : Fin 1 → ℝ, H (fun j ↦ ∑ i : Fin 1 with i ≤ j, e i)
        ∂Measure.pi (fun _ ↦ expMeasure 1) =
        ∫⁻ x : ℝ, H (fun _ ↦ x) ∂expMeasure 1 := by
      have hm : Measurable (fun e : Fin 1 → ℝ ↦ H (fun j ↦ ∑ i : Fin 1 with i ≤ j, e i)) :=
        hH.comp (Measurable.of_eval fun j ↦
          Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
      rw [← hmp.symm.lintegral_comp hm, lintegral_prod]
      swap
      · exact (hm.comp (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable).aemeasurable
      refine lintegral_congr fun x ↦ ?_
      have hconst : ∀ v : Fin 0 → ℝ,
          (fun j : Fin 1 ↦ ∑ i : Fin 1 with i ≤ j,
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0).symm (x, v) i) =
            fun _ ↦ x := by
        intro v; ext j
        have hj : j = 0 := Fin.eq_zero j
        subst hj
        have hfilt : (Finset.univ.filter fun i : Fin 1 ↦ i ≤ 0) = {0} := by
          ext i; simp [Fin.eq_zero i]
        rw [hfilt, Finset.sum_singleton]
        simp
      simp_rw [hconst]
      rw [lintegral_const, Measure.pi_univ]
      simp
    have hrhs : ∫⁻ t : Fin 1 → ℝ,
        Set.indicator {t : Fin 1 → ℝ | (∀ i, 0 < t i) ∧ StrictMono t}
          (fun t ↦ H t * ENNReal.ofReal (Real.exp (-t (Fin.last 0)))) t
        ∂Measure.pi (fun _ ↦ volume) =
        ∫⁻ x in Ioi (0 : ℝ), H (fun _ ↦ x) * ENNReal.ofReal (Real.exp (-x)) := by
      have hset : MeasurableSet {t : Fin 1 → ℝ | (∀ i, 0 < t i) ∧ StrictMono t} := by
        have h1 : {t : Fin 1 → ℝ | (∀ i, 0 < t i) ∧ StrictMono t} = {t | 0 < t 0} := by
          ext t; simp only [Set.mem_ofPred_eq]
          exact ⟨fun h ↦ h.1 0, fun h ↦ ⟨fun i ↦ by rwa [Fin.eq_zero i],
            fun a b hab ↦ absurd (by rw [Fin.eq_zero a, Fin.eq_zero b]) hab.ne⟩⟩
        rw [h1]
        exact measurableSet_lt measurable_const (measurable_pi_apply 0)
      have hm : Measurable (Set.indicator {t : Fin 1 → ℝ | (∀ i, 0 < t i) ∧ StrictMono t}
          (fun t ↦ H t * ENNReal.ofReal (Real.exp (-t (Fin.last 0))))) :=
        (hH.mul (ENNReal.measurable_ofReal.comp
          (Real.measurable_exp.comp (measurable_pi_apply _).neg))).indicator hset
      rw [← hmpv.symm.lintegral_comp hm, lintegral_prod]
      swap
      · exact (hm.comp (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable).aemeasurable
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun x ↦ ?_
      have hconst (v : Fin 0 → ℝ) :
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0).symm (x, v) = fun _ ↦ x := by
        ext i; rw [Fin.eq_zero i]; simp
      simp_rw [hconst]
      rw [lintegral_const, Measure.pi_univ]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      by_cases hx : 0 < x
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hx), Set.indicator_of_mem]
        exact ⟨fun _ ↦ hx, fun a b hab ↦ absurd (by rw [Fin.eq_zero a, Fin.eq_zero b]) hab.ne⟩
      · rw [Set.indicator_of_notMem (show x ∉ Ioi 0 from hx), Set.indicator_of_notMem]
        intro h; exact hx (h.1 0)
    rw [hlhs, hrhs]
    exact lintegral_expMeasure_one (hH.comp (Measurable.of_eval fun _ ↦ measurable_id))
  | succ k ih =>
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 2) ↦ expMeasure 1) (Fin.last (k + 1))
    have hmpv := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 2) ↦ (volume : Measure ℝ)) (Fin.last (k + 1))
    have hmeas_lhs : Measurable
        (fun e : Fin (k + 2) → ℝ ↦ H (fun j ↦ ∑ i : Fin (k + 2) with i ≤ j, e i)) :=
      hH.comp (Measurable.of_eval fun j ↦
        Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
    rw [← hmp.symm.lintegral_comp hmeas_lhs, lintegral_prod_symm]
    swap
    · exact (hmeas_lhs.comp (MeasurableEquiv.piFinSuccAbove _ _).symm.measurable).aemeasurable
    let G : (Fin (k + 1) → ℝ) → ℝ≥0∞ := fun t' ↦
      ∫⁻ y in Ioi (t' (Fin.last k)),
        H ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ)
            (Fin.last (k + 1))).symm (y, t')) *
          ENNReal.ofReal (Real.exp (-(y - t' (Fin.last k))))
    have hG_meas : Measurable G := by
      have h1 : Measurable (fun p : (Fin (k + 1) → ℝ) × ℝ ↦
          Set.indicator {p : (Fin (k + 1) → ℝ) × ℝ | p.1 (Fin.last k) < p.2}
            (fun p ↦ H ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ)
              (Fin.last (k + 1))).symm (p.2, p.1)) *
              ENNReal.ofReal (Real.exp (-(p.2 - p.1 (Fin.last k))))) p) := by
        refine Measurable.indicator ?_ ?_
        · exact (hH.comp ((MeasurableEquiv.piFinSuccAbove _ _).symm.measurable.comp
            (measurable_snd.prodMk measurable_fst))).mul
            (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
              ((measurable_snd.sub ((measurable_pi_apply _).comp measurable_fst)).neg)))
        · exact measurableSet_lt ((measurable_pi_apply _).comp measurable_fst) measurable_snd
      have hG_eq : G = fun t' ↦ ∫⁻ y : ℝ,
          Set.indicator {p : (Fin (k + 1) → ℝ) × ℝ | p.1 (Fin.last k) < p.2}
            (fun p ↦ H ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ)
              (Fin.last (k + 1))).symm (p.2, p.1)) *
              ENNReal.ofReal (Real.exp (-(p.2 - p.1 (Fin.last k))))) (t', y) := by
        funext t'
        simp only [G]
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : t' (Fin.last k) < y
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hy), Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem (show y ∉ Ioi _ from hy), Set.indicator_of_notMem hy]
      rw [hG_eq]
      exact h1.lintegral_prod_right'
    have hinner (e' : Fin (k + 1) → ℝ) :
        ∫⁻ x : ℝ, H (fun j ↦ ∑ i : Fin (k + 2) with i ≤ j,
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))).symm
              (x, e') i) ∂expMeasure 1 =
          G (fun j ↦ ∑ i : Fin (k + 1) with i ≤ j, e' i) := by
      let t' : Fin (k + 1) → ℝ := fun j ↦ ∑ i : Fin (k + 1) with i ≤ j, e' i
      have hins_last (a : ℝ) (v : Fin (k + 1) → ℝ) :
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))).symm
            (a, v) (Fin.last (k + 1)) = a := by simp
      have hins_cast (a : ℝ) (v : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))).symm
            (a, v) i.castSucc = v i := by
        simp
      have harg (x : ℝ) :
          (fun j : Fin (k + 2) ↦ ∑ i : Fin (k + 2) with i ≤ j,
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))).symm
              (x, e') i) =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))).symm
            (t' (Fin.last k) + x, t') := by
        ext j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · rw [hins_last]
          have hsum_all : ∑ i : Fin (k + 2) with i ≤ Fin.last (k + 1),
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))).symm
                (x, e') i =
              ∑ i : Fin (k + 2),
                (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))).symm
                  (x, e') i := by
            congr 1; ext i; simp [Fin.le_last]
          rw [hsum_all, Fin.sum_univ_castSucc, hins_last]
          have htk : t' (Fin.last k) = ∑ i : Fin (k + 1), e' i := by
            simp only [t']; congr 1; ext i; simp [Fin.le_last]
          rw [htk]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ hins_cast x e' i
        · rw [hins_cast]
          have hfilt : (Finset.univ.filter fun i : Fin (k + 2) ↦ i ≤ j'.castSucc) =
              (Finset.univ.filter fun i : Fin (k + 1) ↦ i ≤ j').map
                ⟨Fin.castSucc, Fin.castSucc_injective _⟩ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Function.Embedding.coeFn_mk]
            constructor
            · intro hi
              refine Fin.lastCases (fun h ↦ absurd h (not_le.mpr (Fin.castSucc_lt_last j')))
                (fun i' hi' ↦ ⟨i', Fin.castSucc_le_castSucc_iff.mp hi', rfl⟩) i hi
            · rintro ⟨i', hi', rfl⟩
              exact Fin.castSucc_le_castSucc_iff.mpr hi'
          rw [hfilt, Finset.sum_map]
          exact Finset.sum_congr rfl fun i _ ↦ hins_cast x e' i
      simp_rw [harg]
      let f_step : ℝ → ℝ≥0∞ := fun x ↦
        H ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))).symm
          (t' (Fin.last k) + x, t'))
      have hf_step : Measurable f_step :=
        hH.comp ((MeasurableEquiv.piFinSuccAbove _ _).symm.measurable.comp
          ((measurable_const.add measurable_id).prodMk measurable_const))
      change ∫⁻ x : ℝ, f_step x ∂expMeasure 1 = G t'
      rw [lintegral_expMeasure_one hf_step,
        ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_add_left_eq_self _ (-t' (Fin.last k))]
      simp only [f_step, G, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun y ↦ ?_
      have hshift : -t' (Fin.last k) + y = y - t' (Fin.last k) := by ring
      have hshift2 : t' (Fin.last k) + (-t' (Fin.last k) + y) = y := by ring
      by_cases hy : t' (Fin.last k) < y
      · have hpos : 0 < -t' (Fin.last k) + y := by linarith
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hpos), Set.indicator_of_mem (Set.mem_Ioi.mpr hy),
          hshift2, hshift]
      · have hnot : ¬ (0 < -t' (Fin.last k) + y) := by linarith
        rw [Set.indicator_of_notMem (show -t' (Fin.last k) + y ∉ Ioi 0 from hnot),
          Set.indicator_of_notMem (show y ∉ Ioi _ from hy)]
    simp_rw [hinner]
    rw [ih hG_meas]
    have hset_rhs : MeasurableSet {t : Fin (k + 2) → ℝ | (∀ i, 0 < t i) ∧ StrictMono t} := by
      have h1 : MeasurableSet {t : Fin (k + 2) → ℝ | ∀ i, 0 < t i} := by
        rw [show {t : Fin (k + 2) → ℝ | ∀ i, 0 < t i} =
            ⋂ i : Fin (k + 2), {t | 0 < t i} by ext; simp]
        exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
      have h2 : MeasurableSet {t : Fin (k + 2) → ℝ | StrictMono t} := by
        have heq : {t : Fin (k + 2) → ℝ | StrictMono t} =
            ⋂ p : {p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2}, {t | t p.1.1 < t p.1.2} := by
          ext t; simp [StrictMono]
        rw [heq]
        exact MeasurableSet.iInter fun p ↦
          measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
      exact h1.inter h2
    have hmeas_rhs : Measurable
        (Set.indicator {t : Fin (k + 2) → ℝ | (∀ i, 0 < t i) ∧ StrictMono t}
          (fun t ↦ H t * ENNReal.ofReal (Real.exp (-t (Fin.last (k + 1)))))) :=
      (hH.mul (ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_pi_apply _).neg))).indicator hset_rhs
    rw [← hmpv.symm.lintegral_comp hmeas_rhs, lintegral_prod_symm]
    swap
    · exact (hmeas_rhs.comp (MeasurableEquiv.piFinSuccAbove _ _).symm.measurable).aemeasurable
    refine lintegral_congr fun t' ↦ ?_
    by_cases ht' : (∀ i : Fin (k + 1), 0 < t' i) ∧ StrictMono t'
    · rw [Set.indicator_of_mem ht']
      simp only [G]
      rw [← lintegral_mul_const _ (by fun_prop), ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun y ↦ ?_
      set t := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ)
        (Fin.last (k + 1))).symm (y, t')
      have ht_last : t (Fin.last (k + 1)) = y := by simp [t]
      have ht_cast (i : Fin (k + 1)) : t i.castSucc = t' i := by
        simp [t]
      have hmem : ((∀ i : Fin (k + 2), 0 < t i) ∧ StrictMono t) ↔ t' (Fin.last k) < y := by
        constructor
        · intro h
          have := h.2 (Fin.castSucc_lt_last (Fin.last k))
          rwa [ht_cast, ht_last] at this
        · intro hy
          refine ⟨fun i ↦ Fin.lastCases (ht_last.symm ▸ lt_trans (ht'.1 (Fin.last k)) hy)
              (fun i' ↦ ht_cast i' ▸ ht'.1 i') i, ?_⟩
          intro a b hab
          revert hab
          refine Fin.lastCases ?_ (fun a' ↦ ?_) a
          · intro hab; exact absurd hab (not_lt.mpr (Fin.le_last b))
          · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
            · intro _; rw [ht_cast a', ht_last]
              exact lt_of_le_of_lt (ht'.2.monotone (Fin.le_last a')) hy
            · intro hlt; rw [ht_cast a', ht_cast b']
              exact ht'.2 (Fin.castSucc_lt_castSucc_iff.mp hlt)
      by_cases hy : t' (Fin.last k) < y
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hy), Set.indicator_of_mem (hmem.mpr hy), ht_last,
          mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 3; ring
      · rw [Set.indicator_of_notMem (show y ∉ Ioi _ from hy),
          Set.indicator_of_notMem (mt hmem.mp hy)]
    · rw [Set.indicator_of_notMem ht']
      symm
      refine (lintegral_eq_zero_iff (by fun_prop)).mpr (ae_of_all _ fun y ↦ ?_)
      refine Set.indicator_of_notMem ?_ _
      intro h
      apply ht'
      have ht_cast (i : Fin (k + 1)) :
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ)
            (Fin.last (k + 1))).symm (y, t') i.castSucc = t' i := by
        simp
      refine ⟨fun i ↦ ?_, fun a b hab ↦ ?_⟩
      · rw [← ht_cast i]; exact h.1 i.castSucc
      · rw [← ht_cast a, ← ht_cast b]; exact h.2 (Fin.castSucc_lt_castSucc_iff.mpr hab)

/-- Order-statistic integral identity for `k + 1` i.i.d. `Exp(1)` interarrival gaps:
`∫ (∏_{j < k} ψ(T_j, T_k)) * η(T_k) = ∫_{t > 0} ((∫_0^t ψ(u, t) du)^k / k!) * η(t) * e^(-t) dt`. -/
theorem lintegral_ordered_exp_prod (k : ℕ) {ψ : ℝ → ℝ → ℝ≥0∞} (hψ : Measurable (Function.uncurry ψ))
    {η : ℝ → ℝ≥0∞} (hη : Measurable η) :
    ∫⁻ e : Fin (k + 1) → ℝ,
        (∏ j : Fin k, ψ (∑ i : Fin (k + 1) with i ≤ j.castSucc, e i) (∑ i : Fin (k + 1), e i)) *
          η (∑ i : Fin (k + 1), e i)
        ∂Measure.pi (fun _ ↦ expMeasure 1) =
      ∫⁻ t in Ioi (0 : ℝ),
        ((∫⁻ u in Ioo (0 : ℝ) t, ψ u t) ^ k / (Nat.factorial k : ℝ≥0∞)) *
          η t * ENNReal.ofReal (Real.exp (-t)) := by
  let H : (Fin (k + 1) → ℝ) → ℝ≥0∞ := fun t ↦
    (∏ j : Fin k, ψ (t j.castSucc) (t (Fin.last k))) * η (t (Fin.last k))
  have hH : Measurable H := by
    refine (Finset.measurable_prod _ fun j _ ↦ ?_).mul (hη.comp (measurable_pi_apply _))
    exact hψ.comp (Measurable.prodMk (measurable_pi_apply j.castSucc)
      (measurable_pi_apply (Fin.last k)))
  have hrew : (fun e : Fin (k + 1) → ℝ ↦
      (∏ j : Fin k, ψ (∑ i : Fin (k + 1) with i ≤ j.castSucc, e i) (∑ i : Fin (k + 1), e i)) *
        η (∑ i : Fin (k + 1), e i)) =
      fun e ↦ H (fun j ↦ ∑ i : Fin (k + 1) with i ≤ j, e i) := by
    funext e
    have hlast : ∑ i : Fin (k + 1) with i ≤ Fin.last k, e i = ∑ i : Fin (k + 1), e i := by
      congr 1; ext i; simp [Fin.le_last]
    simp only [H, hlast]
  rw [hrew, lintegral_exp_prefix_sums k hH]
  have hmpv := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) ↦ (volume : Measure ℝ)) (Fin.last k)
  have hset : MeasurableSet {t : Fin (k + 1) → ℝ | (∀ i, 0 < t i) ∧ StrictMono t} := by
    have h1 : MeasurableSet {t : Fin (k + 1) → ℝ | ∀ i, 0 < t i} := by
      rw [show {t : Fin (k + 1) → ℝ | ∀ i, 0 < t i} =
          ⋂ i : Fin (k + 1), {t | 0 < t i} by ext; simp]
      exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
    have h2 : MeasurableSet {t : Fin (k + 1) → ℝ | StrictMono t} := by
      have heq : {t : Fin (k + 1) → ℝ | StrictMono t} =
          ⋂ p : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2}, {t | t p.1.1 < t p.1.2} := by
        ext t; simp [StrictMono]
      rw [heq]
      exact MeasurableSet.iInter fun p ↦
        measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
    exact h1.inter h2
  have hm : Measurable (Set.indicator {t : Fin (k + 1) → ℝ | (∀ i, 0 < t i) ∧ StrictMono t}
      (fun t ↦ H t * ENNReal.ofReal (Real.exp (-t (Fin.last k))))) :=
    (hH.mul (ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (measurable_pi_apply _).neg))).indicator hset
  rw [← hmpv.symm.lintegral_comp hm, lintegral_prod]
  swap
  · exact (hm.comp (MeasurableEquiv.piFinSuccAbove _ _).symm.measurable).aemeasurable
  rw [← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : 0 < t
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
    have hslice (u : Fin k → ℝ) :
        Set.indicator {v : Fin (k + 1) → ℝ | (∀ i, 0 < v i) ∧ StrictMono v}
          (fun v ↦ H v * ENNReal.ofReal (Real.exp (-v (Fin.last k))))
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm (t, u)) =
        Set.indicator {u : Fin k → ℝ | (∀ i, u i ∈ Ioo 0 t) ∧ StrictMono u}
          (fun u ↦ ∏ j : Fin k, ψ (u j) t) u * (η t * ENNReal.ofReal (Real.exp (-t))) := by
      set v := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm (t, u)
      have hv_last : v (Fin.last k) = t := by simp [v]
      have hv_cast (j : Fin k) : v j.castSucc = u j := by
        simp [v]
      have hmem : ((∀ i : Fin (k + 1), 0 < v i) ∧ StrictMono v) ↔
          ((∀ j : Fin k, u j ∈ Ioo 0 t) ∧ StrictMono u) := by
        constructor
        · rintro ⟨hpos, hmono⟩
          refine ⟨fun j ↦ ⟨hv_cast j ▸ hpos j.castSucc, ?_⟩, fun a b hab ↦ ?_⟩
          · have := hmono (Fin.castSucc_lt_last j)
            rwa [hv_cast j, hv_last] at this
          · have := hmono (Fin.castSucc_lt_castSucc_iff.mpr hab)
            rwa [hv_cast a, hv_cast b] at this
        · rintro ⟨hioo, hmono⟩
          refine ⟨fun i ↦ Fin.lastCases (hv_last.symm ▸ ht) (fun j ↦ hv_cast j ▸ (hioo j).1) i, ?_⟩
          intro a b hab
          revert hab
          refine Fin.lastCases ?_ (fun a' ↦ ?_) a
          · intro hab; exact absurd hab (not_lt.mpr (Fin.le_last b))
          · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
            · intro _; rw [hv_cast a', hv_last]; exact (hioo a').2
            · intro hlt; rw [hv_cast a', hv_cast b']
              exact hmono (Fin.castSucc_lt_castSucc_iff.mp hlt)
      by_cases hu : (∀ j : Fin k, u j ∈ Ioo 0 t) ∧ StrictMono u
      · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu]
        simp only [H, hv_last, hv_cast, mul_assoc]
      · rw [Set.indicator_of_notMem (mt hmem.mp hu), Set.indicator_of_notMem hu, zero_mul]
    simp_rw [hslice]
    have hψt : Measurable (fun u : ℝ ↦ ψ u t) := hψ.comp (measurable_id.prodMk measurable_const)
    have hS_meas : MeasurableSet {u : Fin k → ℝ | (∀ i, u i ∈ Ioo 0 t) ∧ StrictMono u} := by
      have h1 : MeasurableSet {u : Fin k → ℝ | ∀ i, u i ∈ Ioo 0 t} := by
        rw [show {u : Fin k → ℝ | ∀ i, u i ∈ Ioo 0 t} = ⋂ i : Fin k, (fun u ↦ u i) ⁻¹' Ioo 0 t
          by ext; simp]
        exact MeasurableSet.iInter fun i ↦ measurableSet_Ioo.preimage (measurable_pi_apply i)
      have h2 : MeasurableSet {u : Fin k → ℝ | StrictMono u} := by
        have heq : {u : Fin k → ℝ | StrictMono u} =
            ⋂ p : {p : Fin k × Fin k // p.1 < p.2}, {u | u p.1.1 < u p.1.2} := by
          ext u; simp [StrictMono]
        rw [heq]
        exact MeasurableSet.iInter fun p ↦
          measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
      exact h1.inter h2
    have hind_meas : Measurable (Set.indicator
        {u : Fin k → ℝ | (∀ i, u i ∈ Ioo 0 t) ∧ StrictMono u} (fun u ↦ ∏ j : Fin k, ψ (u j) t)) :=
      (Finset.measurable_prod _ fun j _ ↦ hψt.comp (measurable_pi_apply j)).indicator hS_meas
    rw [lintegral_mul_const _ hind_meas, lintegral_simplex_prod k t hψt, mul_assoc]
  · rw [Set.indicator_of_notMem (show t ∉ Ioi 0 from ht)]
    refine (lintegral_eq_zero_iff (by fun_prop)).mpr (ae_of_all _ fun u ↦ ?_)
    refine Set.indicator_of_notMem ?_ _
    intro h
    have hlast : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm
        (t, u) (Fin.last k) = t := by simp
    exact ht (hlast ▸ h.1 (Fin.last k))

/-! ### Section 2: Post-`k` Marked Poisson Tail Void Probability -/

/-- Exact exponential survival probability for a single PPR score exceeding `s` at arrival time
`y > 0` and density ratio `r_val : ℝ≥0∞` (holding identically including `r_val = 0` and `∞`). -/
theorem expMeasure_gt_pprScore {α y : ℝ} (hα : 0 < α) (hy : 0 < y) {s : ℝ≥0∞}
    (hs0 : s ≠ 0) (hstop : s ≠ ∞) (r_val : ℝ≥0∞) :
    expMeasure 1 {v : ℝ | s < ENNReal.ofReal v * (ENNReal.ofReal y / r_val) ^ α} =
      (ENNReal.expNeg (s * (r_val / ENNReal.ofReal y) ^ α) : ℝ≥0∞) := by
  have hy_pos : (0 : ℝ≥0∞) < ENNReal.ofReal y := ENNReal.ofReal_pos.mpr hy
  have hy_ne0 : ENNReal.ofReal y ≠ 0 := hy_pos.ne'
  have hy_netop : ENNReal.ofReal y ≠ ∞ := ENNReal.ofReal_ne_top
  rcases eq_or_ne r_val 0 with rfl | hr0
  · rw [ENNReal.zero_div, ENNReal.zero_rpow_of_pos hα, mul_zero, ENNReal.expNeg_zero,
      ENNReal.coe_one]
    have hdiv : ENNReal.ofReal y / 0 = ∞ := ENNReal.div_zero hy_ne0
    have hrpow : (∞ : ℝ≥0∞) ^ α = ∞ := ENNReal.top_rpow_of_pos hα
    have : IsProbabilityMeasure (expMeasure 1) :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
    have hae : {v : ℝ | s < ENNReal.ofReal v * (ENNReal.ofReal y / 0) ^ α} =ᵐ[expMeasure 1]
        Set.univ := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with v hv
      simp only [Set.mem_univ, iff_true, hdiv, hrpow,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hv).ne', lt_top_iff_ne_top]
      exact hstop
    rw [measure_congr hae, measure_univ]
  rcases eq_or_ne r_val ∞ with rfl | hrtop
  · rw [ENNReal.top_div_of_ne_top hy_netop, ENNReal.top_rpow_of_pos hα, ENNReal.mul_top hs0,
      ENNReal.expNeg_top, ENNReal.coe_zero, ENNReal.div_top, ENNReal.zero_rpow_of_pos hα]
    have hempty : {v : ℝ | s < ENNReal.ofReal v * 0} = ∅ := by
      ext v; simp [not_lt.mpr (zero_le (a := s))]
    rw [hempty, measure_empty]
  set a : ℝ≥0∞ := s * (r_val / ENNReal.ofReal y) ^ α
  have ha_netop : a ≠ ∞ :=
    ENNReal.mul_ne_top hstop (ENNReal.rpow_ne_top_of_nonneg hα.le (ENNReal.div_ne_top hrtop hy_ne0))
  have hset : {v : ℝ | s < ENNReal.ofReal v * (ENNReal.ofReal y / r_val) ^ α} = Ioi a.toReal := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    have hfac_pos : (0 : ℝ≥0∞) < (ENNReal.ofReal y / r_val) ^ α :=
      ENNReal.rpow_pos (ENNReal.div_pos hy_ne0 hrtop) (ENNReal.div_ne_top hy_netop hr0)
    have hfac_netop : (ENNReal.ofReal y / r_val) ^ α ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hα.le (ENNReal.div_ne_top hy_netop hr0)
    have hinv_pos : (0 : ℝ≥0∞) < (r_val / ENNReal.ofReal y) ^ α :=
      ENNReal.rpow_pos (ENNReal.div_pos hr0 hy_netop) (ENNReal.div_ne_top hrtop hy_ne0)
    have hinv_netop : (r_val / ENNReal.ofReal y) ^ α ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg hα.le (ENNReal.div_ne_top hrtop hy_ne0)
    have hinv : (ENNReal.ofReal y / r_val) ^ α * (r_val / ENNReal.ofReal y) ^ α = 1 := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hα.le]
      have h1 : (ENNReal.ofReal y / r_val) * (r_val / ENNReal.ofReal y) = 1 := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
        calc
          r_val⁻¹ * ENNReal.ofReal y * ((ENNReal.ofReal y)⁻¹ * r_val)
            = (r_val⁻¹ * r_val) * (ENNReal.ofReal y * (ENNReal.ofReal y)⁻¹) := by ring
          _ = 1 * 1 := by
            rw [ENNReal.inv_mul_cancel hr0 hrtop, ENNReal.mul_inv_cancel hy_ne0 hy_netop]
          _ = 1 := one_mul 1
      rw [h1, ENNReal.one_rpow]
    have heqv : s < ENNReal.ofReal v * (ENNReal.ofReal y / r_val) ^ α ↔ a < ENNReal.ofReal v := by
      constructor
      · intro h
        have hmul := ENNReal.mul_lt_mul_left hinv_pos.ne' hinv_netop h
        rw [mul_assoc, hinv, mul_one] at hmul
        exact hmul
      · intro h
        have hmul := ENNReal.mul_lt_mul_left hfac_pos.ne' hfac_netop h
        change (s * (r_val / ENNReal.ofReal y) ^ α) * (ENNReal.ofReal y / r_val) ^ α < _ at hmul
        rw [mul_assoc, mul_comm ((r_val / ENNReal.ofReal y) ^ α), hinv, mul_one] at hmul
        exact hmul
    rw [heqv]
    constructor
    · intro h
      have hv_pos : 0 < v := by
        by_contra hv
        push Not at hv
        rw [ENNReal.ofReal_of_nonpos hv] at h
        exact not_lt_zero h
      exact ((ENNReal.toReal_lt_toReal ha_netop ENNReal.ofReal_ne_top).mpr h).trans_eq
        (ENNReal.toReal_ofReal hv_pos.le)
    · intro hv
      have hv_pos : 0 < v := lt_of_le_of_lt ENNReal.toReal_nonneg hv
      rw [← ENNReal.ofReal_toReal ha_netop]
      exact (ENNReal.ofReal_lt_ofReal_iff hv_pos).mpr hv
  rw [hset]
  have htail := TauCeti.Probability.measureReal_Ioi_expMeasure (r := 1) one_pos a.toReal
  rw [ite_eq_left ENNReal.toReal_nonneg, one_mul] at htail
  have : IsProbabilityMeasure (expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  rw [← ofReal_measureReal (μ := expMeasure 1) (s := Ioi a.toReal), htail,
    ← ENNReal.coe_toNNReal ha_netop, ENNReal.expNeg_coe,
    ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
  congr 1
  ext
  simp [Real.coe_toNNReal _ (Real.exp_pos _).le]

private lemma lintegral_of_neg_log_expNeg (q : ℝ≥0∞) (hq : q ≤ 1) :
    (ENNReal.expNeg (if q = 0 then ∞ else ENNReal.ofReal (-Real.log q.toReal)) : ℝ≥0∞) = q := by
  by_cases hq0 : q = 0
  · simp [hq0]
  rw [ite_eq_right hq0]
  have hqtop : q ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hq
  have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hqle : q.toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hq
  have hnonneg : 0 ≤ -Real.log q.toReal := by
    linarith [Real.log_nonpos hqpos.le hqle]
  rw [ENNReal.ofReal_eq_coe_nnreal hnonneg, ENNReal.expNeg_coe]
  conv_rhs => rw [← ENNReal.ofReal_toReal hqtop, ENNReal.ofReal_eq_coe_nnreal hqpos.le]
  congr 1
  ext
  simp [Real.exp_log hqpos]
  rfl

/-- Exact void probability for the post-`k` marked Poisson tail: for `α > 1`, `t ≥ 0`, and
`0 < s < ∞`, the probability that every shifted point `(M_i, t + T_i, V_i)` has score `> s` is
`exp(-∫_{y > t} ∫_m (1 - exp(-s * (r m / y)^α)) dQ(m) dy)`. -/
theorem ppr_tail_void_prob {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜)
    [IsProbabilityMeasure Q] {α t : ℝ} (hα : 1 < α) (ht : 0 ≤ t)
    {r : 𝓜 → ℝ≥0∞} (hr : Measurable r) {s : ℝ≥0∞} (hs0 : s ≠ 0) (hstop : s ≠ ∞) :
    pprMeasure Q {ω | ∀ i : ℕ, s < pprScore α r (ω.1 i) (t + pprArrivalTime ω.2.1 i) (ω.2.2 i)} =
      (ENNReal.expNeg (∫⁻ y in Ioi t,
        ∫⁻ m, (1 - (ENNReal.expNeg (s * (r m / ENNReal.ofReal y) ^ α) : ℝ≥0∞)) ∂Q) : ℝ≥0∞) := by
  have : IsProbabilityMeasure (expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hα0 : 0 < α := by linarith
  let q : ℝ → ℝ≥0∞ := fun y ↦
    ∫⁻ m, (ENNReal.expNeg (s * (r m / ENNReal.ofReal y) ^ α) : ℝ≥0∞) ∂Q
  have hq_meas : Measurable q := by
    have hm : Measurable (fun p : ℝ × 𝓜 ↦
        (ENNReal.expNeg (s * (r p.2 / ENNReal.ofReal p.1) ^ α) : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        (measurable_const.mul (((hr.comp measurable_snd).div
          (ENNReal.measurable_ofReal.comp measurable_fst)).pow_const α)))
    exact hm.lintegral_prod_right'
  have hq_le1 (y : ℝ) : q y ≤ 1 := by
    calc
      q y ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂Q :=
        lintegral_mono fun m ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
      _ = 1 := by simp
  let μM : Measure (ℕ → 𝓜) := Measure.infinitePi fun _ : ℕ ↦ Q
  let μE : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let μV : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let A_set : Set (PPRSpace 𝓜) :=
    {ω | ∀ i : ℕ, s < pprScore α r (ω.1 i) (t + pprArrivalTime ω.2.1 i) (ω.2.2 i)}
  have hA_meas : MeasurableSet A_set := by
    have : A_set = ⋂ i : ℕ, {ω : PPRSpace 𝓜 |
        s < pprScore α r (ω.1 i) (t + pprArrivalTime ω.2.1 i) (ω.2.2 i)} := by ext; simp [A_set]
    rw [this]
    refine MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const ?_
    exact (measurable_pprScore hr).comp
      (Measurable.prodMk ((measurable_pi_apply i).comp measurable_fst)
        (Measurable.prodMk
          (measurable_const.add ((measurable_pprArrivalTime i).comp
            (measurable_fst.comp measurable_snd)))
          ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))
  -- Integrate `M`, `V` inside and `E` outside via Fubini (`Measure.prod_apply` + swap).
  have hA_eq : pprMeasure Q A_set =
      ∫⁻ E : ℕ → ℝ, (μM.prod μV)
        {mv | ∀ i : ℕ, s < pprScore α r (mv.1 i) (t + pprArrivalTime E i) (mv.2 i)} ∂μE := by
    have h1 : pprMeasure Q A_set = ∫⁻ M : ℕ → 𝓜, ∫⁻ E : ℕ → ℝ,
        μV {V | ∀ i : ℕ, s < pprScore α r (M i) (t + pprArrivalTime E i) (V i)} ∂μE ∂μM := by
      change (μM.prod (μE.prod μV)) A_set = _
      rw [Measure.prod_apply hA_meas]
      refine lintegral_congr fun M ↦ ?_
      rw [Measure.prod_apply (hA_meas.preimage measurable_prodMk_left)]
      rfl
    have h2_meas : Measurable (fun p : (ℕ → 𝓜) × (ℕ → ℝ) ↦
        μV {V | ∀ i : ℕ, s < pprScore α r (p.1 i) (t + pprArrivalTime p.2 i) (V i)}) := by
      have hset : MeasurableSet {q : ((ℕ → 𝓜) × (ℕ → ℝ)) × (ℕ → ℝ) |
          ∀ i : ℕ, s < pprScore α r (q.1.1 i) (t + pprArrivalTime q.1.2 i) (q.2 i)} := by
        have : {q : ((ℕ → 𝓜) × (ℕ → ℝ)) × (ℕ → ℝ) |
            ∀ i : ℕ, s < pprScore α r (q.1.1 i) (t + pprArrivalTime q.1.2 i) (q.2 i)} =
            ⋂ i : ℕ, {q | s < pprScore α r (q.1.1 i) (t + pprArrivalTime q.1.2 i) (q.2 i)} := by
          ext; simp
        rw [this]
        refine MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const ?_
        exact (measurable_pprScore hr).comp
          (Measurable.prodMk ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
            (Measurable.prodMk
              (measurable_const.add ((measurable_pprArrivalTime i).comp
                (measurable_snd.comp measurable_fst)))
              ((measurable_pi_apply i).comp measurable_snd)))
      exact measurable_measure_prodMk_left hset
    rw [h1, lintegral_lintegral_swap h2_meas.aemeasurable]
    refine lintegral_congr fun E ↦ ?_
    have hE_meas : MeasurableSet {mv : (ℕ → 𝓜) × (ℕ → ℝ) |
        ∀ i : ℕ, s < pprScore α r (mv.1 i) (t + pprArrivalTime E i) (mv.2 i)} := by
      have : {mv : (ℕ → 𝓜) × (ℕ → ℝ) |
          ∀ i : ℕ, s < pprScore α r (mv.1 i) (t + pprArrivalTime E i) (mv.2 i)} =
          ⋂ i : ℕ, {mv | s < pprScore α r (mv.1 i) (t + pprArrivalTime E i) (mv.2 i)} := by
        ext; simp
      rw [this]
      refine MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const ?_
      exact (measurable_pprScore hr).comp
        (Measurable.prodMk ((measurable_pi_apply i).comp measurable_fst)
          (Measurable.prodMk measurable_const ((measurable_pi_apply i).comp measurable_snd)))
    rw [Measure.prod_apply hE_meas]
    rfl
  rw [hA_eq]
  let g : ℝ≥0 → ℝ≥0∞ := fun u ↦
    if q (t + (u : ℝ)) = 0 then ∞ else ENNReal.ofReal (-Real.log (q (t + (u : ℝ))).toReal)
  have hg_meas : Measurable g := by
    have hqt : Measurable (fun u : ℝ≥0 ↦ q (t + (u : ℝ))) :=
      hq_meas.comp (measurable_const.add NNReal.continuous_coe.measurable)
    exact Measurable.ite (measurableSet_eq_fun hqt measurable_const) measurable_const
      (ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
        (ENNReal.measurable_toReal.comp hqt)).neg)
  have hg_exp (u : ℝ≥0) : (ENNReal.expNeg (g u) : ℝ≥0∞) = q (t + (u : ℝ)) :=
    lintegral_of_neg_log_expNeg _ (hq_le1 _)
  have hinner_eval : ∀ᵐ E ∂μE,
      (μM.prod μV) {mv | ∀ i : ℕ, s < pprScore α r (mv.1 i) (t + pprArrivalTime E i) (mv.2 i)} =
        (ENNReal.expNeg (∫⁻ u, g u ∂TauCeti.Probability.renewalArrivalMeasure
          (fun n (E : ℕ → ℝ) ↦ Real.toNNReal (E n)) E) : ℝ≥0∞) := by
    have hae_pos : ∀ᵐ E ∂μE, ∀ i : ℕ, 0 < E i := by
      rw [ae_all_iff]
      intro i
      have hlaw : μE.map (fun E : ℕ → ℝ ↦ E i) = expMeasure 1 :=
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ expMeasure 1) i
      exact (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Ioi).mp
        (hlaw.symm ▸ TauCeti.Probability.ae_pos_expMeasure 1)
    filter_upwards [hae_pos] with E hEpos
    have hTpos (i : ℕ) : 0 < t + pprArrivalTime E i := by
      have hp : 0 < pprArrivalTime E i :=
        Finset.sum_pos (fun j _ ↦ hEpos j) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero i))
      linarith
    let B : ℕ → Set ((ℕ → 𝓜) × (ℕ → ℝ)) := fun N ↦
      {mv | ∀ i < N, s < pprScore α r (mv.1 i) (t + pprArrivalTime E i) (mv.2 i)}
    have hB_meas (N : ℕ) : MeasurableSet (B N) := by
      have : B N = ⋂ i ∈ Finset.range N,
          {mv : (ℕ → 𝓜) × (ℕ → ℝ) |
            s < pprScore α r (mv.1 i) (t + pprArrivalTime E i) (mv.2 i)} := by
        ext mv; simp [B]
      rw [this]
      refine Finset.measurableSet_biInter _ fun i _ ↦ measurableSet_lt measurable_const ?_
      exact (measurable_pprScore hr).comp
        (Measurable.prodMk ((measurable_pi_apply i).comp measurable_fst)
          (Measurable.prodMk measurable_const ((measurable_pi_apply i).comp measurable_snd)))
    have hB_anti : Antitone B := fun m n hmn mv hmv i hi ↦ hmv i (lt_of_lt_of_le hi hmn)
    have hB_inter : {mv : (ℕ → 𝓜) × (ℕ → ℝ) |
        ∀ i : ℕ, s < pprScore α r (mv.1 i) (t + pprArrivalTime E i) (mv.2 i)} = ⋂ N : ℕ, B N := by
      ext mv
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, B]
      exact ⟨fun h _ i _ ↦ h i, fun h i ↦ h (i + 1) i (Nat.lt_succ_self i)⟩
    have hiInf_eq : (μM.prod μV) (⋂ N : ℕ, B N) = ⨅ N : ℕ, (μM.prod μV) (B N) := by
      have ht1 := MeasureTheory.tendsto_measure_iInter_atTop (μ := μM.prod μV)
        (fun N ↦ (hB_meas N).nullMeasurableSet) hB_anti ⟨0, measure_ne_top _ _⟩
      have ht2 : Tendsto (fun N : ℕ ↦ (μM.prod μV) (B N)) atTop
          (𝓝 (⨅ N : ℕ, (μM.prod μV) (B N))) :=
        tendsto_atTop_iInf (fun _ _ h ↦ measure_mono (hB_anti h))
      exact tendsto_nhds_unique ht1 ht2
    rw [hB_inter, hiInf_eq]
    have hBN (N : ℕ) : (μM.prod μV) (B N) = ∏ i ∈ Finset.range N, q (t + pprArrivalTime E i) := by
      rw [Measure.prod_apply (hB_meas N)]
      have hslice (M : ℕ → 𝓜) :
          μV (Prod.mk M ⁻¹' B N) =
            ∏ i ∈ Finset.range N,
              (ENNReal.expNeg (s * (r (M i) / ENNReal.ofReal (t + pprArrivalTime E i)) ^ α) :
                ℝ≥0∞) := by
        have hpi_set : Prod.mk M ⁻¹' B N =
            (Finset.range N : Set ℕ).pi
              (fun i ↦ {v : ℝ | s < pprScore α r (M i) (t + pprArrivalTime E i) v}) := by
          ext V; simp [B, Set.mem_pi]
        rw [hpi_set, Measure.infinitePi_pi]
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          exact expMeasure_gt_pprScore hα0 (hTpos i) hs0 hstop (r (M i))
        · intro i _
          exact measurableSet_lt measurable_const
            ((measurable_pprScore hr).comp
              (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      simp_rw [hslice]
      let f : ℕ → 𝓜 → ℝ≥0∞ := fun i m ↦
        (ENNReal.expNeg (s * (r m / ENNReal.ofReal (t + pprArrivalTime E i)) ^ α) : ℝ≥0∞)
      have hf_meas (i : ℕ) : Measurable (f i) :=
        measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
          (measurable_const.mul ((hr.div measurable_const).pow_const α)))
      have hprod_ind : ∀ n : ℕ,
          ∫⁻ M : ℕ → 𝓜, (∏ i ∈ Finset.range n, f i (M i)) ∂μM =
            ∏ i ∈ Finset.range n, ∫⁻ m, f i m ∂Q := by
        intro n
        have hrew : ∫⁻ M : ℕ → 𝓜, (∏ i ∈ Finset.range n, f i (M i)) ∂μM =
            ∫⁻ x : Fin n → 𝓜, (∏ i : Fin n, f i.val (x i)) ∂Measure.pi (fun _ : Fin n ↦ Q) := by
          have hlaw : μM.map (fun (M : ℕ → 𝓜) (i : Fin n) ↦ M i.val) =
              Measure.pi (fun _ : Fin n ↦ Q) := by
            symm
            refine Measure.pi_eq fun S hS ↦ ?_
            have hpre : (fun (M : ℕ → 𝓜) (i : Fin n) ↦ M i.val) ⁻¹' Set.univ.pi S =
                (Finset.range n : Set ℕ).pi
                  (fun k ↦ if hk : k < n then S ⟨k, hk⟩ else Set.univ) := by
              ext M
              simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const,
                Finset.mem_coe, Finset.mem_range]
              constructor
              · intro h k hk; rw [dite_eq_left hk]; exact h ⟨k, hk⟩
              · intro h ⟨k, hk⟩; simpa only [dite_eq_left hk] using h k hk
            rw [Measure.map_apply (Measurable.of_eval fun i ↦ measurable_pi_apply i.val)
              (MeasurableSet.univ_pi hS), hpre, Measure.infinitePi_pi]
            · rw [← Fin.prod_univ_eq_prod_range
                (fun k ↦ Q (if hk : k < n then S ⟨k, hk⟩ else Set.univ)) n]
              exact Finset.prod_congr rfl fun i _ ↦ by simp [i.isLt]
            · intro k hk
              rw [dite_eq_left (Finset.mem_range.mp hk)]
              exact hS ⟨k, Finset.mem_range.mp hk⟩
          rw [← hlaw, lintegral_map (Finset.measurable_prod _ fun i _ ↦
              (hf_meas i.val).comp (measurable_pi_apply i))
              (Measurable.of_eval fun i ↦ measurable_pi_apply i.val)]
          refine lintegral_congr fun M ↦ ?_
          exact (Fin.prod_univ_eq_prod_range (fun i ↦ f i (M i)) n).symm
        rw [hrew, ← Fin.prod_univ_eq_prod_range (fun i ↦ ∫⁻ m, f i m ∂Q) n]
        clear hrew
        induction n with
        | zero => simp
        | succ m ihm =>
          have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ Q)
            (Fin.last m)
          have hm : Measurable (fun x : Fin (m + 1) → 𝓜 ↦ ∏ i : Fin (m + 1), f i.val (x i)) :=
            Finset.measurable_prod _ fun i _ ↦ (hf_meas i.val).comp (measurable_pi_apply i)
          rw [← hmp.symm.lintegral_comp hm, lintegral_prod]
          swap
          · exact (hm.comp (MeasurableEquiv.piFinSuccAbove _ _).symm.measurable).aemeasurable
          have hstep (a : 𝓜) (v : Fin m → 𝓜) :
              ∏ i : Fin (m + 1), f i.val
                  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ 𝓜) (Fin.last m)).symm
                    (a, v) i) =
                f m a * ∏ i : Fin m, f i.val (v i) := by
            rw [Fin.prod_univ_castSucc, mul_comm]
            congr 1
            · simp
            · refine Finset.prod_congr rfl fun i _ ↦ ?_
              have hcast :
                  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ 𝓜) (Fin.last m)).symm
                    (a, v) i.castSucc = v i := by
                simp
              simp [hcast]
          simp_rw [hstep]
          have hmv : Measurable (fun v : Fin m → 𝓜 ↦ ∏ i : Fin m, f i.val (v i)) :=
            Finset.measurable_prod _ fun i _ ↦ (hf_meas i.val).comp (measurable_pi_apply i)
          simp_rw [lintegral_const_mul _ hmv, ihm]
          rw [lintegral_mul_const _ (hf_meas m), Fin.prod_univ_castSucc, mul_comm]
          simp only [Fin.val_castSucc, Fin.val_last]
      simpa only [f, q] using hprod_ind N
    have hsum_arr : ∫⁻ u, g u ∂TauCeti.Probability.renewalArrivalMeasure
        (fun n (E : ℕ → ℝ) ↦ Real.toNNReal (E n)) E =
        ∑' i : ℕ, g (TauCeti.Probability.arrival
          (fun n (E : ℕ → ℝ) ↦ Real.toNNReal (E n)) (i + 1) E) := by
      rw [TauCeti.Probability.renewalArrivalMeasure_def, lintegral_sum_measure]
      exact tsum_congr fun i ↦ lintegral_dirac' _ hg_meas
    have harr_eq (i : ℕ) :
        ((TauCeti.Probability.arrival
          (fun n (E : ℕ → ℝ) ↦ Real.toNNReal (E n)) (i + 1) E : ℝ≥0) : ℝ) =
          pprArrivalTime E i := by
      induction i with
      | zero =>
        rw [TauCeti.Probability.arrival_def, pprArrivalTime_zero]
        simp [Real.coe_toNNReal _ (hEpos 0).le]
      | succ i ih =>
        rw [TauCeti.Probability.arrival_def, Finset.sum_range_succ, NNReal.coe_add,
          Real.coe_toNNReal _ (hEpos (i + 1)).le, pprArrivalTime_succ]
        rw [TauCeti.Probability.arrival_def] at ih
        rw [ih]
    have hprod_exp (N : ℕ) :
        ∏ i ∈ Finset.range N, q (t + pprArrivalTime E i) =
          (ENNReal.expNeg (∑ i ∈ Finset.range N,
            g (TauCeti.Probability.arrival
              (fun n (E : ℕ → ℝ) ↦ Real.toNNReal (E n)) (i + 1) E)) : ℝ≥0∞) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ, ENNReal.expNeg_add, ENNReal.coe_mul,
          ih, hg_exp, harr_eq]
    simp_rw [hBN, hprod_exp, hsum_arr]
    let a : ℕ → ℝ≥0∞ := fun i ↦
      g (TauCeti.Probability.arrival (fun n (E : ℕ → ℝ) ↦ Real.toNNReal (E n)) (i + 1) E)
    have hanti : Antitone (fun N : ℕ ↦ (ENNReal.expNeg (∑ i ∈ Finset.range N, a i) : ℝ≥0∞)) := by
      intro m n hmn
      have hle : ∑ i ∈ Finset.range m, a i ≤ ∑ i ∈ Finset.range n, a i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hmn)
      exact ENNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg hle)
    have htend1 : Tendsto (fun N : ℕ ↦ (ENNReal.expNeg (∑ i ∈ Finset.range N, a i) : ℝ≥0∞))
        atTop (𝓝 (⨅ N : ℕ, (ENNReal.expNeg (∑ i ∈ Finset.range N, a i) : ℝ≥0∞))) :=
      tendsto_atTop_iInf hanti
    have htend2 : Tendsto (fun N : ℕ ↦ (ENNReal.expNeg (∑ i ∈ Finset.range N, a i) : ℝ≥0∞))
        atTop (𝓝 (ENNReal.expNeg (∑' i : ℕ, a i) : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp
        (CompleteLattice.summable.hasSum.tendsto_sum_nat)
    exact tendsto_nhds_unique htend1 htend2
  rw [lintegral_congr_ae hinner_eval]
  let Tnn : ℕ → (ℕ → ℝ) → ℝ≥0 := fun n E ↦ Real.toNNReal (E n)
  have hTnn_meas (n : ℕ) : Measurable (Tnn n) :=
    measurable_real_toNNReal.comp (measurable_pi_apply n)
  have hTnn_indep : iIndepFun Tnn μE := by
    have hcoord : iIndepFun (fun n (E : ℕ → ℝ) ↦ E n) μE :=
      ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
    exact hcoord.comp (fun _ ↦ Real.toNNReal) (fun _ ↦ measurable_real_toNNReal)
  have hTnn_law (n : ℕ) : HasLaw (fun E ↦ (Tnn n E : ℝ)) (expMeasure 1) μE := by
    refine ⟨(NNReal.continuous_coe.measurable.comp (hTnn_meas n)).aemeasurable, ?_⟩
    have h1 : μE.map (fun E : ℕ → ℝ ↦ E n) = expMeasure 1 :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ expMeasure 1) n
    have hae : (fun E : ℕ → ℝ ↦ (Tnn n E : ℝ)) =ᵐ[μE] (fun E ↦ E n) := by
      have hpos : ∀ᵐ E ∂μE, 0 < E n :=
        (ae_map_iff (measurable_pi_apply n).aemeasurable measurableSet_Ioi).mp
          (h1.symm ▸ TauCeti.Probability.ae_pos_expMeasure 1)
      filter_upwards [hpos] with E hE
      exact Real.coe_toNNReal _ hE.le
    rw [Measure.map_congr hae, h1]
  have hprm := TauCeti.Probability.isPoissonRandomMeasure_renewalArrivalMeasure_of_expMeasure
    (r := 1) hTnn_meas hTnn_indep hTnn_law
  have hlap := hprm.laplaceFunctional_eq_expNeg hg_meas
  rw [Measure.laplaceFunctional_def] at hlap
  rw [hlap]
  congr 2
  rw [ENNReal.coe_one, one_smul]
  have h1 : ∫⁻ u : ℝ≥0, (1 - (ENNReal.expNeg (g u) : ℝ≥0∞)) ∂TauCeti.nnvolume =
      ∫⁻ u in Ici (0 : ℝ), (1 - q (t + u)) := by
    simp_rw [hg_exp]
    have hmeas1 : Measurable (fun u : ℝ ↦ (1 : ℝ≥0∞) - q (t + u)) :=
      measurable_const.sub (hq_meas.comp (measurable_const.add measurable_id))
    rw [← TauCeti.map_coe_nnvolume, lintegral_map hmeas1 NNReal.continuous_coe.measurable]
  rw [h1, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hshift : ∫⁻ u in Ioi (0 : ℝ), (1 - q (t + u)) = ∫⁻ y in Ioi t, (1 - q y) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_add_left_eq_self _ (-t)]
    refine lintegral_congr fun y ↦ ?_
    have h2 : t + (-t + y) = y := by ring
    by_cases hy : t < y
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr (by linarith : 0 < -t + y)),
        Set.indicator_of_mem (Set.mem_Ioi.mpr hy), h2]
    · rw [Set.indicator_of_notMem (show -t + y ∉ Ioi 0 by simp; linarith),
        Set.indicator_of_notMem (show y ∉ Ioi t from hy)]
  rw [hshift]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  have hsub : (1 : ℝ≥0∞) - q y =
      ∫⁻ m, (1 - (ENNReal.expNeg (s * (r m / ENNReal.ofReal y) ^ α) : ℝ≥0∞)) ∂Q := by
    rw [lintegral_sub]
    · simp [q]
    · exact measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        (measurable_const.mul ((hr.div measurable_const).pow_const α)))
    · exact ((hq_le1 y).trans_lt ENNReal.one_lt_top).ne
    · exact ae_of_all _ fun m ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
  exact hsub

end Papers.arxiv_2607_03392
