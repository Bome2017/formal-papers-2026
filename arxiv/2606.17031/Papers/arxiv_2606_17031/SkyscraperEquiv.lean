module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farhod Haydarov, Shirali Kadyrov,
   Mirmukhsin Makhmudov, Khudoyor Mamayusupov, "Effective Intrinsic Ergodicity for renewal-type
   potentials on S-gap shifts", arXiv:2606.17031, https://arxiv.org/abs/2606.17031v1, DOI:
   https://doi.org/10.1007/s00605-026-02255-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17031.TopPartition
public import PaperLib.Dynamics.HyperbolicMarkovCoding.SkyscraperEntropy
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Unbounded-Height Kakutani Skyscraper Equivalence for $S$-Gap Shifts

Constructs the unbounded-height Kakutani skyscraper over the renewal shift $(Y_S, \sigma)$ with
roof height $\tau(y) = y_0 + 1$, establishes its factor map onto $(X_S, L(\nu), \sigma)$, proves
entropy equality $h_{\mu_{\mathrm{sky}}}(F_S) = h_{L(\nu)}(\sigma)$ and top-level conditional
entropy scaling for Abramov's entropy formula in Section 2 (`\label{lem:kac-abramov}`) of Farhod
Haydarov, Shirali Kadyrov, Mirmukhsin Makhmudov, and Khudoyor Mamayusupov, *Effective Intrinsic
Ergodicity for renewal-type potentials on $S$-gap shifts* (`arXiv:2606.17031`).

## Main declarations
- `skySpace`, `skyMap`, `skyMeasure`, `skySubMeasure`, `skySubMap`: unbounded-height Kakutani
  skyscraper phase space, map, and normalized invariant probability measure over $(Y_S, \nu)$.
- `skyToSGapSub`: measure-preserving semiconjugacy from the skyscraper onto $(X_S, L(\nu), \sigma)$.
- `skyTopSet`, `skyTopIncl`, `skyTopLabel`, `skyTopPart`: top-of-column section and lifted
  partitions.
- `dynamicalPartitionEntropy_bipartition_skyTopSet`: equality of the dynamical entropy of the
  top-section bipartition with $h_{L(\nu)}(\sigma)$.
- `dynamicalPartitionEntropy_skySubMap_le_towerLift`: every finite measurable partition of the
  skyscraper has dynamical entropy at most $h_{L(\nu)}(\sigma)$.
- `skyTopPart_condEntropy_eq`: conditional entropy scaling
  $H_{\mu_S}(P_{\mathrm{top}} \mid G \sqcap B_{\mathrm{top}}) =
  (\int \tau\,d\nu)^{-1} H_\nu(P \mid \iota_{\mathrm{top}}^{-1} G)$.

## Source correspondence
Auxiliary skyscraper infrastructure for `main.tex`, Section 2
(`\label{lem:kac-abramov}`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal symmDiff

namespace Papers.arxiv_2606_17031

/-! ### Common partition-entropy helpers -/

private lemma sum_erase_empty_image_sky {α X M : Type*} [AddCommMonoid M] (s : Finset α)
    (φ : α → Set X) (hdisj : (s : Set α).PairwiseDisjoint φ) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ B ∈ (s.image φ).erase ∅, g B = ∑ a ∈ s, g (φ a) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun a => φ a ≠ ∅).image φ := by
    ext B
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨hB, a, ha, h⟩ => ⟨a, ⟨ha, h ▸ hB⟩, h⟩,
      fun ⟨a, ⟨ha, hne⟩, h⟩ => ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a => φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 => by
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    by_contra hne
    have hd : Disjoint (φ a₁) (φ a₂) := hdisj h₁.1 h₂.1 hne
    exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp (h12 ▸ hd))
  rw [heq, Finset.sum_image hinj, ← Finset.sum_filter_add_sum_filter_not s (fun a => φ a ≠ ∅),
    Finset.sum_eq_zero (s := s.filter fun a => ¬φ a ≠ ∅) fun a ha => by
      rw [Classical.not_not.mp (Finset.mem_filter.mp ha).2, hg], add_zero]

private lemma sum_parts_inf_sky {X M : Type*} [AddCommMonoid M]
    (P Q : Finpartition (Set.univ : Set X)) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ C ∈ (P ⊓ Q).parts, g C = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by
  rw [Finpartition.parts_inf, Set.bot_eq_empty,
    sum_erase_empty_image_sky (P.parts ×ˢ Q.parts) (fun bc => bc.1 ∩ bc.2)
      (fun bc₁ h₁ bc₂ h₂ hne => ?_) g hg,
    ← Finset.sum_product']
  rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
  · exact (P.disjoint (Finset.mem_product.mp h₁).1 (Finset.mem_product.mp h₂).1 h1).mono
      Set.inter_subset_left Set.inter_subset_left
  · exact (Q.disjoint (Finset.mem_product.mp h₁).2 (Finset.mem_product.mp h₂).2
      fun h2 => hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right

/-- Fiber decomposition of conditional partition entropy. -/
lemma condPartitionEntropy_eq_sum_fiber {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    condPartitionEntropy μ P Q =
      ∑ B ∈ Q.parts, μ.real B * ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
  rw [condPartitionEntropy_def, partitionEntropy_def, partitionEntropy_def,
    sum_parts_inf_sky P Q _ (by simp), Finset.sum_comm]
  have hterm (B : Set X) (hB : B ∈ Q.parts) :
      ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B)) =
        Real.negMulLog (μ.real B) +
          μ.real B * ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
    by_cases hB0 : μ.real B = 0
    · have hAB0 (A : Set X) : μ.real (A ∩ B) = 0 := le_antisymm
        ((measureReal_mono (μ := μ) Set.inter_subset_right).trans_eq hB0) measureReal_nonneg
      rw [Finset.sum_eq_zero fun A _ => by rw [hAB0 A, Real.negMulLog_zero], hB0,
        Real.negMulLog_zero, zero_add, zero_mul]
    · have hexp (A : Set X) (_ : A ∈ P.parts) :
          Real.negMulLog (μ.real (A ∩ B)) =
            (μ.real (A ∩ B) / μ.real B) * Real.negMulLog (μ.real B) +
              μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
        conv_lhs =>
          rw [show μ.real (A ∩ B) = μ.real B * (μ.real (A ∩ B) / μ.real B) from
            (mul_div_cancel₀ _ hB0).symm]
        exact Real.negMulLog_mul _ _
      have hsum1 : ∑ A ∈ P.parts, μ.real (A ∩ B) = μ.real B := by
        have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
          simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
        have hunion : (⋃ A ∈ P.parts, A ∩ B) = B := Set.Subset.antisymm
          (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right) fun x hxB =>
            let ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
            Set.mem_iUnion₂.mpr ⟨A, hA, hxA, hxB⟩
        conv_rhs => rw [← hunion]
        exact (measureReal_biUnion_finset (μ := μ) (f := fun A => A ∩ B)
          (fun _ h₁ _ h₂ hne => (P.disjoint h₁ h₂ hne).mono
            Set.inter_subset_left Set.inter_subset_left)
          (fun A hA => (hP A hA).inter (hQ B hB))).symm
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
        hsum1, div_self hB0, one_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_sub_cancel_left]

/-- Jensen bound: the Shannon entropy of a finite discrete probability distribution on a finset `s`
is bounded above by `Real.log s.card`. -/
lemma sum_negMulLog_le_log_card {α : Type*} (s : Finset α) (w : α → ℝ)
    (hw_nn : ∀ a ∈ s, 0 ≤ w a) (hw_sum : ∑ a ∈ s, w a = 1) :
    ∑ a ∈ s, Real.negMulLog (w a) ≤ Real.log s.card := by
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hw_sum
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs_ne.card_pos
  have hinv_sum : ∑ _ ∈ s, ((s.card : ℝ)⁻¹) = 1 := by
    simp [hcard_pos.ne']
  have hj := Real.concaveOn_negMulLog.le_map_sum
    (t := s) (w := fun _ => (s.card : ℝ)⁻¹) (p := w)
    (fun _ _ => inv_nonneg.mpr hcard_pos.le) hinv_sum (fun a ha => hw_nn a ha)
  have havg : ∑ a ∈ s, (s.card : ℝ)⁻¹ • w a = (s.card : ℝ)⁻¹ := by
    simp only [smul_eq_mul, ← Finset.mul_sum, hw_sum, mul_one]
  rw [havg] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hcard_pos.le
  rw [Finset.mul_sum] at hmul
  have hlhs : ∑ a ∈ s, (s.card : ℝ) * ((s.card : ℝ)⁻¹ • Real.negMulLog (w a)) =
      ∑ a ∈ s, Real.negMulLog (w a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
  rw [hlhs, Real.negMulLog, Real.log_inv] at hmul
  have hrhs : (s.card : ℝ) * -((s.card : ℝ)⁻¹ * -Real.log (s.card : ℝ)) = Real.log s.card := by
    field_simp [hcard_pos.ne']
  linarith

/-- Pullback by an iterate of a measure-preserving map does not change dynamical partition
entropy. -/
lemma dynamicalPartitionEntropy_preimage_iterate {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X → X} (hT : MeasurePreserving T μ μ)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) (k : ℕ) :
    dynamicalPartitionEntropy T μ (P.preimage (T^[k])) = dynamicalPartitionEntropy T μ P := by
  have hpre_dyn (n : ℕ) :
      (P.preimage (T^[k])).dynamicalRefinement T n =
        (P.dynamicalRefinement T n).preimage (T^[k]) := by
    induction n with
    | zero =>
      rw [Finpartition.dynamicalRefinement_zero, Finpartition.dynamicalRefinement_zero,
        Finpartition.preimage_top]
    | succ n ih =>
      have hcomm : T^[k] ∘ T = T ∘ T^[k] := by
        funext x
        rw [Function.comp_apply, Function.comp_apply, ← Function.iterate_succ_apply,
          Function.iterate_succ_apply']
      rw [Finpartition.dynamicalRefinement_succ, Finpartition.dynamicalRefinement_succ, ih,
        ← Finpartition.preimage_comp, hcomm, Finpartition.preimage_comp, Finpartition.preimage_inf]
  have hpart_eq (n : ℕ) :
      partitionEntropy μ ((P.preimage (T^[k])).dynamicalRefinement T n) =
        partitionEntropy μ (P.dynamicalRefinement T n) := by
    rw [hpre_dyn n]
    exact (hT.iterate k).partitionEntropy_preimage
      (fun _ => P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable n)
  rw [dynamicalPartitionEntropy_def, dynamicalPartitionEntropy_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_Ici, hpart_eq]

/-! ### Unbounded-height Kakutani skyscraper over $(Y_S, \sigma)$ -/

/-- Phase space of the Kakutani skyscraper over $Y_S$ with roof height $\tau(y) = y_0 + 1$. -/
@[expose] def skySpace (S : Set ℕ) : Set (RenewalSpace S × ℕ) :=
  Dynamics.skyscraperSpace (returnTime S)

/-- Kakutani skyscraper map over $(Y_S, \sigma)$ with roof height $\tau(y) = y_0 + 1$. -/
@[expose] def skyMap (S : Set ℕ) : RenewalSpace S × ℕ → RenewalSpace S × ℕ :=
  Dynamics.skyscraperMap (renewalShift S) (returnTime S)

/-- Normalized Kakutani skyscraper measure on $Y_S \times \mathbb{N}$ supported on `skySpace S`. -/
@[expose] def skyMeasure {S : Set ℕ} (ν : Measure (RenewalSpace S)) :
    Measure (RenewalSpace S × ℕ) :=
  Dynamics.skyscraperMeasure ν (returnTime S)

/-- Restricted Kakutani skyscraper measure on the subtype `skySpace S`. -/
@[expose] def skySubMeasure {S : Set ℕ} (ν : Measure (RenewalSpace S)) :
    Measure (skySpace S) :=
  (skyMeasure ν).comap Subtype.val

lemma measurableSet_skySpace (S : Set ℕ) : MeasurableSet (skySpace S) :=
  measurableSet_lt measurable_snd ((measurable_returnTime S).comp measurable_fst)

lemma measurable_skyMap (S : Set ℕ) : Measurable (skyMap S) :=
  Measurable.ite (measurableSet_lt (measurable_snd.add_const 1)
    ((measurable_returnTime S).comp measurable_fst))
    (measurable_fst.prodMk (measurable_snd.add_const 1))
    (((measurable_renewalShift S).comp measurable_fst).prodMk measurable_const)

lemma skyMap_mem_skySpace {S : Set ℕ} (p : RenewalSpace S × ℕ) :
    skyMap S p ∈ skySpace S := by
  rw [skySpace, Dynamics.mem_skyscraperSpace_iff, skyMap, Dynamics.skyscraperMap_apply]
  split_ifs with h
  · exact h
  · exact returnTime_pos S _

/-- Restricted Kakutani skyscraper map on the subtype `skySpace S`. -/
@[expose] def skySubMap (S : Set ℕ) (p : skySpace S) : skySpace S :=
  ⟨skyMap S p.1, skyMap_mem_skySpace p.1⟩

lemma measurable_skySubMap (S : Set ℕ) : Measurable (skySubMap S) :=
  ((measurable_skyMap S).comp measurable_subtype_coe).subtype_mk

lemma skySubMap_iterate_val (S : Set ℕ) (n : ℕ) (p : skySpace S) :
    ((skySubMap S)^[n] p).1 = (skyMap S)^[n] p.1 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    rfl

lemma skyMap_iterate_climb (S : Set ℕ) {y : RenewalSpace S} {j t : ℕ}
    (h : j + t < returnTime S y) :
    (skyMap S)^[t] (y, j) = (y, j + t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (by omega), skyMap, Dynamics.skyscraperMap_apply,
      ite_eq_left (by omega : j + t + 1 < returnTime S y)]
    exact Prod.ext rfl (by omega)

private lemma prod_count_skySpace {S : Set ℕ} {ν : Measure (RenewalSpace S)}
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν) :
    (ν.prod Measure.count) (skySpace S) =
      ENNReal.ofReal (∫ y, (returnTime S y : ℝ) ∂ν) := by
  rw [Measure.prod_apply (measurableSet_skySpace S)]
  have hsec (y : RenewalSpace S) :
      Measure.count (Prod.mk y ⁻¹' skySpace S) = ENNReal.ofReal (returnTime S y : ℝ) := by
    have hset : Prod.mk y ⁻¹' skySpace S = (Finset.range (returnTime S y) : Set ℕ) := by
      ext j; simp [skySpace, Dynamics.mem_skyscraperSpace_iff]
    rw [hset, Measure.count_apply_finset, Finset.card_range, ENNReal.ofReal_natCast]
  simp_rw [hsec]
  exact (ofReal_integral_eq_lintegral_ofReal hm
    (ae_of_all _ fun y => Nat.cast_nonneg (returnTime S y))).symm

lemma isProbabilityMeasure_skyMeasure {S : Set ℕ} {ν : Measure (RenewalSpace S)}
    [IsProbabilityMeasure ν] (hm : Integrable (fun y => (returnTime S y : ℝ)) ν) :
    IsProbabilityMeasure (skyMeasure ν) := by
  constructor
  have hpos : 0 < ∫ y, (returnTime S y : ℝ) ∂ν :=
    lt_of_lt_of_le zero_lt_one (one_le_integral_returnTime hm)
  rw [skyMeasure, Dynamics.skyscraperMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ]
  change (ENNReal.ofReal (∫ y, (returnTime S y : ℝ) ∂ν))⁻¹ *
      (ν.prod Measure.count) (skySpace S) = 1
  rw [prod_count_skySpace hm,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]

private lemma ennreal_tsum_nat_zero_add (f : ℕ → ℝ≥0∞) :
    ∑' j : ℕ, f j = f 0 + ∑' j : ℕ, f (j + 1) :=
  tsum_eq_zero_add' CompleteLattice.summable

lemma measurePreserving_skyMap {S : Set ℕ} {ν : Measure (RenewalSpace S)}
    [IsProbabilityMeasure ν] (hν : MeasurePreserving (renewalShift S) ν ν) :
    MeasurePreserving (skyMap S) (skyMeasure ν) (skyMeasure ν) := by
  have hF_meas : Measurable (skyMap S) := measurable_skyMap S
  refine ⟨hF_meas, ?_⟩
  ext A hA
  rw [Measure.map_apply hF_meas hA, skyMeasure, Dynamics.skyscraperMeasure_def, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, Measure.restrict_apply (hF_meas hA),
    Measure.restrict_apply hA]
  congr 1
  change (ν.prod Measure.count) (skyMap S ⁻¹' A ∩ skySpace S) =
    (ν.prod Measure.count) (A ∩ skySpace S)
  let A₁ : Set (RenewalSpace S × ℕ) :=
    {p | p.2 + 1 < returnTime S p.1 ∧ (p.1, p.2 + 1) ∈ A}
  let A₂ : Set (RenewalSpace S × ℕ) :=
    {p | p.2 + 1 = returnTime S p.1 ∧ (renewalShift S p.1, 0) ∈ A}
  have hpre_eq : skyMap S ⁻¹' A ∩ skySpace S = A₁ ∪ A₂ := by
    ext ⟨y, j⟩
    simp only [Set.mem_inter_iff, Set.mem_preimage, skyMap, Dynamics.skyscraperMap_apply,
      skySpace, Dynamics.mem_skyscraperSpace_iff, Set.mem_union, A₁, A₂, Set.mem_ofPred_eq]
    by_cases hlt : j + 1 < returnTime S y
    · simp only [hlt, ite_true, true_and]
      have hne : j + 1 ≠ returnTime S y := hlt.ne
      have hjm : j < returnTime S y := Nat.lt_of_succ_lt hlt
      simp [hne, hjm]
    · simp only [hlt, ite_false, false_and, false_or]
      exact ⟨fun ⟨hA', hjm⟩ => ⟨by omega, hA'⟩, fun ⟨heq, hA'⟩ => ⟨hA', by omega⟩⟩
  have hA₁_meas : MeasurableSet A₁ :=
    (measurableSet_lt (measurable_snd.add_const 1)
      ((measurable_returnTime S).comp measurable_fst)).inter
      ((measurable_fst.prodMk (measurable_snd.add_const 1)) hA)
  have hA₂_meas : MeasurableSet A₂ :=
    (measurableSet_eq_fun (measurable_snd.add_const 1)
      ((measurable_returnTime S).comp measurable_fst)).inter
      ((((measurable_renewalShift S).comp measurable_fst).prodMk measurable_const) hA)
  have hdisj : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun p h1 h2 => h1.1.ne h2.1
  rw [hpre_eq, measure_union hdisj hA₂_meas]
  have hsum_prod (U : Set (RenewalSpace S × ℕ)) (hU : MeasurableSet U) :
      (ν.prod Measure.count) U = ∑' j : ℕ, ν {y | (y, j) ∈ U} := by
    rw [Measure.prod_apply_symm hU, lintegral_count]; rfl
  rw [hsum_prod A₁ hA₁_meas, hsum_prod A₂ hA₂_meas,
    hsum_prod _ (hA.inter (measurableSet_skySpace S))]
  have hterm2 : ∑' j : ℕ, ν {y | (y, j) ∈ A₂} = ν {y | (y, 0) ∈ A ∧ 0 < returnTime S y} := by
    have hdisj_j : Pairwise (Function.onFun Disjoint fun j : ℕ => {y | (y, j) ∈ A₂}) :=
      fun _ _ hne => Set.disjoint_left.mpr fun _ h1 h2 => hne (Nat.succ.inj (h1.1.trans h2.1.symm))
    have hmeas_j (j : ℕ) : MeasurableSet {y | (y, j) ∈ A₂} :=
      (measurableSet_eq_fun (measurable_const (a := j + 1)) (measurable_returnTime S)).inter
        (((measurable_renewalShift S).prodMk (measurable_const (a := (0 : ℕ)))) hA)
    rw [← measure_iUnion hdisj_j hmeas_j]
    have hunion : (⋃ j : ℕ, {y | (y, j) ∈ A₂}) = renewalShift S ⁻¹' {y | (y, 0) ∈ A} := by
      ext y
      simp only [Set.mem_iUnion, A₂, Set.mem_ofPred_eq, Set.mem_preimage]
      exact ⟨fun ⟨_, _, hAy⟩ => hAy,
        fun hAy => ⟨returnTime S y - 1, Nat.sub_add_cancel (one_le_returnTime S y), hAy⟩⟩
    have hA0 : MeasurableSet {y | (y, 0) ∈ A} :=
      (measurable_id.prodMk (measurable_const (a := (0 : ℕ)))) hA
    rw [hunion, hν.measure_preimage hA0.nullMeasurableSet]
    congr 1; ext y
    exact ⟨fun h => ⟨h, returnTime_pos S y⟩, And.left⟩
  have htsum_rhs :
      ∑' j : ℕ, ν {y | (y, j) ∈ A ∩ skySpace S} =
        ν {y | (y, 0) ∈ A ∧ 0 < returnTime S y} + ∑' j : ℕ, ν {y | (y, j) ∈ A₁} := by
    rw [ennreal_tsum_nat_zero_add]
    have h0 : ν {y | (y, 0) ∈ A ∩ skySpace S} = ν {y | (y, 0) ∈ A ∧ 0 < returnTime S y} := rfl
    rw [h0]
    congr 1
    exact tsum_congr fun j => by
      congr 1; ext y
      simp [A₁, skySpace, Dynamics.mem_skyscraperSpace_iff, and_comm]
  rw [hterm2, add_comm, ← htsum_rhs]

lemma skyMeasure_compl_skySpace {S : Set ℕ} (ν : Measure (RenewalSpace S)) :
    skyMeasure ν (skySpace S)ᶜ = 0 := by
  rw [skyMeasure, Dynamics.skyscraperMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_skySpace S).compl]
  change (ENNReal.ofReal (∫ y, (returnTime S y : ℝ) ∂ν))⁻¹ *
      (ν.prod Measure.count) ((skySpace S)ᶜ ∩ skySpace S) = 0
  rw [Set.compl_inter_self, measure_empty, mul_zero]

lemma isProbabilityMeasure_skySubMeasure {S : Set ℕ} {ν : Measure (RenewalSpace S)}
    [IsProbabilityMeasure ν] (hm : Integrable (fun y => (returnTime S y : ℝ)) ν) :
    IsProbabilityMeasure (skySubMeasure ν) := by
  have : IsProbabilityMeasure (skyMeasure ν) := isProbabilityMeasure_skyMeasure hm
  have hval : MeasurableEmbedding (Subtype.val : skySpace S → RenewalSpace S × ℕ) :=
    MeasurableEmbedding.subtype_coe (measurableSet_skySpace S)
  constructor
  rw [skySubMeasure, hval.comap_apply, Set.image_univ, Subtype.range_coe]
  have hadd := measure_add_measure_compl (μ := skyMeasure ν) (measurableSet_skySpace S)
  rwa [skyMeasure_compl_skySpace ν, add_zero, measure_univ] at hadd

lemma measurePreserving_skySubMap {S : Set ℕ} {ν : Measure (RenewalSpace S)}
    [IsProbabilityMeasure ν] (hν : MeasurePreserving (renewalShift S) ν ν) :
    MeasurePreserving (skySubMap S) (skySubMeasure ν) (skySubMeasure ν) := by
  have hval : MeasurableEmbedding (Subtype.val : skySpace S → RenewalSpace S × ℕ) :=
    MeasurableEmbedding.subtype_coe (measurableSet_skySpace S)
  have hmp := measurePreserving_skyMap hν
  refine ⟨measurable_skySubMap S, hval.map_injective ?_⟩
  rw [Measure.map_map measurable_subtype_coe (measurable_skySubMap S),
    show (Subtype.val : skySpace S → RenewalSpace S × ℕ) ∘ skySubMap S =
      skyMap S ∘ Subtype.val from rfl,
    ← Measure.map_map (measurable_skyMap S) measurable_subtype_coe,
    skySubMeasure, hval.map_comap, Subtype.range_coe,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (skyMeasure_compl_skySpace ν)), hmp.map_eq]

/-! ### Factor map from the skyscraper to $(X_S, L(\nu), \sigma)$ -/

/-- Factor map from the Kakutani skyscraper onto $X_S$. -/
@[expose] def skyToSGap (S : Set ℕ) (p : RenewalSpace S × ℕ) : SGapSpace S :=
  (sGapShift S)^[p.2] (renewalEncode S p.1)

/-- Restricted factor map from `skySpace S` onto $X_S$. -/
@[expose] def skyToSGapSub (S : Set ℕ) (p : skySpace S) : SGapSpace S :=
  skyToSGap S p.1

lemma measurable_skyToSGap (S : Set ℕ) : Measurable (skyToSGap S) := by
  intro A hA
  have hpre : skyToSGap S ⁻¹' A =
      ⋃ j : ℕ, ({p : RenewalSpace S × ℕ | p.2 = j} ∩
        (fun p : RenewalSpace S × ℕ => (sGapShift S)^[j] (renewalEncode S p.1)) ⁻¹' A) := by
    ext ⟨y, j⟩
    simp [skyToSGap]
  rw [hpre]
  exact MeasurableSet.iUnion fun j =>
    (measurableSet_eq_fun measurable_snd measurable_const).inter
      ((((measurable_sGapShift S).iterate j).comp
        ((measurable_renewalEncode S).comp measurable_fst)) hA)

lemma measurable_skyToSGapSub (S : Set ℕ) : Measurable (skyToSGapSub S) :=
  (measurable_skyToSGap S).comp measurable_subtype_coe

lemma semiconj_skyToSGapSub (S : Set ℕ) :
    Function.Semiconj (skyToSGapSub S) (skySubMap S) (sGapShift S) := by
  intro p
  rcases p with ⟨⟨y, j⟩, hj⟩
  dsimp only [skyToSGapSub, skyToSGap, skySubMap, skyMap]
  rw [Dynamics.skyscraperMap_apply]
  dsimp only
  split_ifs with hlt
  · rw [Function.iterate_succ_apply']
  · have hEq : j + 1 = returnTime S y := by
      have : j < returnTime S y := hj; omega
    rw [Function.iterate_zero, id_eq, ← Function.iterate_succ_apply' (sGapShift S),
      Nat.succ_eq_add_one, hEq, sGapShift_returnTime_renewalEncode]

lemma map_skyToSGap_skyMeasure {S : Set ℕ} (ν : Measure (RenewalSpace S)) :
    (skyMeasure ν).map (skyToSGap S) = towerLift ν := by
  classical
  ext A hA
  rw [Measure.map_apply (measurable_skyToSGap S) hA, towerLift_apply ν hA,
    skyMeasure, Dynamics.skyscraperMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply ((measurable_skyToSGap S) hA)]
  congr 1
  change (ν.prod Measure.count) (skyToSGap S ⁻¹' A ∩ skySpace S) =
    ∫⁻ y, towerKernel y A ∂ν
  rw [Measure.prod_apply (((measurable_skyToSGap S) hA).inter (measurableSet_skySpace S))]
  refine lintegral_congr fun y => ?_
  have hsec : Prod.mk y ⁻¹' (skyToSGap S ⁻¹' A ∩ skySpace S) =
      {j : ℕ | j < returnTime S y ∧ (sGapShift S)^[j] (renewalEncode S y) ∈ A} := by
    ext j; simp [skyToSGap, skySpace, Dynamics.mem_skyscraperSpace_iff, and_comm]
  rw [hsec, towerKernel_apply S y hA]
  have hsub : {j : ℕ | j < returnTime S y ∧ (sGapShift S)^[j] (renewalEncode S y) ∈ A} =
      ↑((Finset.range (returnTime S y)).filter fun j =>
        (sGapShift S)^[j] (renewalEncode S y) ∈ A) := by
    ext j; simp
  rw [hsub, Measure.count_apply_finset, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hjA : (sGapShift S)^[j] (renewalEncode S y) ∈ A <;> simp [hjA]

lemma measurePreserving_skyToSGapSub {S : Set ℕ} (ν : Measure (RenewalSpace S)) :
    MeasurePreserving (skyToSGapSub S) (skySubMeasure ν) (towerLift ν) := by
  have hval : MeasurableEmbedding (Subtype.val : skySpace S → RenewalSpace S × ℕ) :=
    MeasurableEmbedding.subtype_coe (measurableSet_skySpace S)
  refine ⟨measurable_skyToSGapSub S, ?_⟩
  change (skySubMeasure ν).map (skyToSGap S ∘ Subtype.val) = towerLift ν
  rw [← Measure.map_map (measurable_skyToSGap S) measurable_subtype_coe,
    skySubMeasure, hval.map_comap, Subtype.range_coe,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (skyMeasure_compl_skySpace ν)),
    map_skyToSGap_skyMeasure]

/-! ### Top-of-column section and lifted partitions -/

/-- Top-of-column section $\{p \in \mathrm{skySpace}\,S \mid p.2 + 1 = \tau(p.1)\}$. -/
@[expose] def skyTopSet (S : Set ℕ) : Set (skySpace S) :=
  {p : skySpace S | p.1.2 + 1 = returnTime S p.1.1}

/-- Inclusion of $Y_S$ onto the top-of-column section `skyTopSet S`. -/
@[expose] def skyTopIncl (S : Set ℕ) (y : RenewalSpace S) : skySpace S :=
  ⟨(y, returnTime S y - 1), by
    change returnTime S y - 1 < returnTime S y
    have := returnTime_pos S y; omega⟩

lemma measurableSet_skyTopSet (S : Set ℕ) : MeasurableSet (skyTopSet S) :=
  measurableSet_eq_fun ((measurable_snd.comp measurable_subtype_coe).add_const 1)
    ((measurable_returnTime S).comp (measurable_fst.comp measurable_subtype_coe))

lemma measurable_skyTopIncl (S : Set ℕ) : Measurable (skyTopIncl S) :=
  (measurable_id.prodMk ((measurable_returnTime S).sub measurable_const)).subtype_mk

lemma skyTopIncl_mem_skyTopSet (S : Set ℕ) (y : RenewalSpace S) :
    skyTopIncl S y ∈ skyTopSet S :=
  Nat.sub_add_cancel (one_le_returnTime S y)

lemma eq_skyTopIncl_of_mem {S : Set ℕ} {p : skySpace S} (hp : p ∈ skyTopSet S) :
    p = skyTopIncl S p.1.1 := by
  apply Subtype.ext
  exact Prod.ext rfl (by
    change p.1.2 = returnTime S p.1.1 - 1
    have : p.1.2 + 1 = returnTime S p.1.1 := hp
    omega)

lemma skySubMap_skyTopIncl (S : Set ℕ) (y : RenewalSpace S) :
    (skySubMap S (skyTopIncl S y)).1 = (renewalShift S y, 0) := by
  dsimp only [skySubMap, skyTopIncl, skyMap]
  rw [Dynamics.skyscraperMap_apply]
  have hnot : ¬(returnTime S y - 1 + 1 < returnTime S y) := by
    have := one_le_returnTime S y; omega
  exact ite_eq_right (fun h => False.elim (hnot h))

lemma skySubMap_iterate_skyTopIncl (S : Set ℕ) (y : RenewalSpace S) :
    (skySubMap S)^[returnTime S (renewalShift S y)] (skyTopIncl S y) =
      skyTopIncl S (renewalShift S y) := by
  apply Subtype.ext
  rw [skySubMap_iterate_val]
  have hpos := one_le_returnTime S (renewalShift S y)
  have heq : returnTime S (renewalShift S y) = (returnTime S (renewalShift S y) - 1) + 1 := by
    omega
  rw [heq, Function.iterate_succ_apply]
  change (skyMap S)^[returnTime S (renewalShift S y) - 1] (skySubMap S (skyTopIncl S y)).1 = _
  rw [skySubMap_skyTopIncl, skyMap_iterate_climb S (by omega)]
  simp [skyTopIncl]

lemma skySubMap_iterate_skyTopIncl_between (S : Set ℕ) (y : RenewalSpace S) {t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : t < returnTime S (renewalShift S y)) :
    (skySubMap S)^[t] (skyTopIncl S y) ∉ skyTopSet S := by
  have heq : t = (t - 1) + 1 := by omega
  intro htop
  have hval : ((skySubMap S)^[t] (skyTopIncl S y)).1 = (renewalShift S y, t - 1) := by
    rw [skySubMap_iterate_val, heq, Function.iterate_succ_apply]
    change (skyMap S)^[t - 1] (skySubMap S (skyTopIncl S y)).1 = _
    rw [skySubMap_skyTopIncl, skyMap_iterate_climb S (by omega)]
    simp
  have htop' : ((skySubMap S)^[t] (skyTopIncl S y)).1.2 + 1 =
      returnTime S ((skySubMap S)^[t] (skyTopIncl S y)).1.1 := htop
  rw [hval] at htop'
  dsimp only at htop'
  omega

/-- Entropy of the top-section bipartition equals the KS entropy of $(X_S, L(\nu))$. -/
theorem dynamicalPartitionEntropy_bipartition_skyTopSet {S : Set ℕ}
    {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (renewalShift S) ν ν)
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν) :
    dynamicalPartitionEntropy (skySubMap S) (skySubMeasure ν)
        (Finpartition.bipartition (skyTopSet S)) =
      (kolmogorovSinaiEntropy (sGapShift S) (towerLift ν)).toReal := by
  have : IsProbabilityMeasure (skySubMeasure ν) := isProbabilityMeasure_skySubMeasure hm
  have : IsProbabilityMeasure (towerLift ν) := isProbabilityMeasure_towerLift hm
  have hFS_mp := measurePreserving_skySubMap hν
  have hT_mp := measurePreserving_sGapShift_towerLift hν hm
  have hfac := measurePreserving_skyToSGapSub (S := S) ν
  let BaseS : Set (skySpace S) := {p : skySpace S | p.1.2 = 0}
  have hpre_base : skyToSGapSub S ⁻¹' cylinderOne S = BaseS := by
    ext ⟨⟨y, j⟩, hj⟩
    simp only [Set.mem_preimage, skyToSGapSub, skyToSGap, mem_cylinderOne_iff,
      sGapShift_iterate_apply, zero_add, coe_renewalEncode, BaseS, Set.mem_ofPred_eq]
    by_cases hj0 : j = 0
    · subst hj0; simp [renewalEncodeSeq_zero]
    · have hfalse := renewalEncodeSeq_of_lt_first_return (S := S) (y := y)
        (Nat.pos_of_ne_zero hj0) hj
      simp [hfalse, hj0]
  have hpre_top : skySubMap S ⁻¹' BaseS = skyTopSet S := by
    ext ⟨⟨y, j⟩, hj⟩
    simp only [Set.mem_preimage, BaseS, skyTopSet, Set.mem_ofPred_eq, skySubMap, skyMap,
      Dynamics.skyscraperMap_apply]
    split_ifs with hlt
    · simp only [false_iff]; omega
    · simp only [true_iff]
      have : j < returnTime S y := hj; omega
  have hpart_base :
      (sGapCoordPart S).preimage (skyToSGapSub S) = Finpartition.bipartition BaseS := by
    change (Finpartition.bipartition (cylinderOne S)).preimage (skyToSGapSub S) =
      Finpartition.bipartition BaseS
    ext B
    simp only [Finpartition.mem_parts_preimage_iff, Finpartition.parts_bipartition,
      Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hBne, A, ⟨_, rfl | rfl⟩, rfl⟩
      · exact ⟨hBne, Or.inl hpre_base⟩
      · exact ⟨hBne, Or.inr (by rw [Set.preimage_compl, hpre_base])⟩
    · rintro ⟨hBne, rfl | rfl⟩
      · refine ⟨hBne, cylinderOne S, ⟨?_, Or.inl rfl⟩, hpre_base⟩
        intro hbot; apply hBne; rw [← hpre_base, hbot]; simp
      · refine ⟨hBne, (cylinderOne S)ᶜ, ⟨?_, Or.inr rfl⟩, by rw [Set.preimage_compl, hpre_base]⟩
        intro hbot; apply hBne; rw [← hpre_base, ← Set.preimage_compl, hbot]; simp
  have hpart_top : (Finpartition.bipartition BaseS).preimage (skySubMap S) =
      Finpartition.bipartition (skyTopSet S) := by
    ext B
    simp only [Finpartition.mem_parts_preimage_iff, Finpartition.parts_bipartition,
      Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hBne, A, ⟨_, rfl | rfl⟩, rfl⟩
      · exact ⟨hBne, Or.inl hpre_top⟩
      · exact ⟨hBne, Or.inr (by rw [Set.preimage_compl, hpre_top])⟩
    · rintro ⟨hBne, rfl | rfl⟩
      · refine ⟨hBne, BaseS, ⟨?_, Or.inl rfl⟩, hpre_top⟩
        intro hbot; apply hBne; rw [← hpre_top, hbot]; simp
      · refine ⟨hBne, BaseSᶜ, ⟨?_, Or.inr rfl⟩, by rw [Set.preimage_compl, hpre_top]⟩
        intro hbot; apply hBne; rw [← hpre_top, ← Set.preimage_compl, hbot]; simp
  have hBase_meas : MeasurableSet BaseS :=
    measurableSet_eq_fun (measurable_snd.comp measurable_subtype_coe) measurable_const
  have h1 : dynamicalPartitionEntropy (skySubMap S) (skySubMeasure ν)
        (Finpartition.bipartition (skyTopSet S)) =
      dynamicalPartitionEntropy (skySubMap S) (skySubMeasure ν)
        (Finpartition.bipartition BaseS) := by
    rw [← hpart_top]
    simpa only [Function.iterate_one] using
      dynamicalPartitionEntropy_preimage_iterate hFS_mp
        (fun _ => Finpartition.measurableSet_of_mem_bipartition hBase_meas) 1
  have h2 : dynamicalPartitionEntropy (skySubMap S) (skySubMeasure ν)
        (Finpartition.bipartition BaseS) =
      dynamicalPartitionEntropy (sGapShift S) (towerLift ν) (sGapCoordPart S) := by
    rw [← hpart_base]
    exact (hT_mp.dynamicalPartitionEntropy_semiconj hfac (semiconj_skyToSGapSub S)
      (fun _ => measurableSet_of_mem_sGapCoordPart S)).symm
  have h3 : (kolmogorovSinaiEntropy (sGapShift S) (towerLift ν)).toReal =
      dynamicalPartitionEntropy (sGapShift S) (towerLift ν) (sGapCoordPart S) := by
    rw [hT_mp.kolmogorovSinaiEntropy_eq_of_isOneSidedGenerator
      (fun _ => measurableSet_of_mem_sGapCoordPart S)
      (IsOneSidedGenerator.of_generateFrom_eq (generateFrom_sGapCoordPart_eq S)),
      ENNReal.toReal_ofReal (dynamicalPartitionEntropy_nonneg _ _)]
  exact h1.trans (h2.trans h3.symm)

/-! ### Entropy upper bound: every skyscraper partition has entropy $\le h_{L(\nu)}(\sigma)$ -/

/-- Part-index lookup for a finite partition of `Set.univ`. -/
@[expose] def skyPartIndex {X : Type*} (Q : Finpartition (Set.univ : Set X))
    (x : X) : Q.parts :=
  Q.indexedPartition.index x

lemma mem_skyPartIndex {X : Type*} (Q : Finpartition (Set.univ : Set X)) (x : X) :
    x ∈ (skyPartIndex Q x).1 :=
  Q.indexedPartition.mem_index x

lemma skyPartIndex_eq_iff {X : Type*} (Q : Finpartition (Set.univ : Set X))
    (x : X) (A : Q.parts) : skyPartIndex Q x = A ↔ x ∈ A.1 :=
  Q.indexedPartition.mem_iff_index_eq.symm

/-- Inclusion of the base $Y_S \times \{0\}$ into `skySpace S`. -/
private def skyBaseIncl (S : Set ℕ) (y : RenewalSpace S) : skySpace S :=
  ⟨(y, 0), returnTime_pos S y⟩

private lemma measurable_skyBaseIncl (S : Set ℕ) : Measurable (skyBaseIncl S) :=
  (measurable_id.prodMk measurable_const).subtype_mk

private lemma skySubMap_iterate_to_base (S : Set ℕ) (p : skySpace S) :
    let r := if p.1.2 = 0 then 0 else returnTime S p.1.1 - p.1.2
    let y' := if p.1.2 = 0 then p.1.1 else renewalShift S p.1.1
    ((skySubMap S)^[r] p).1 = (y', 0) ∧
      (∀ t < r, (skyToSGapSub S p : ℕ → Bool) t = false) ∧
      (sGapShift S)^[r] (skyToSGapSub S p) = renewalEncode S y' := by
  rcases p with ⟨⟨y, j⟩, hj⟩
  dsimp only
  by_cases hj0 : j = 0
  · subst hj0
    simp [skyToSGapSub, skyToSGap]
  · simp only [hj0, ↓reduceIte]
    have hlt : j < returnTime S y := hj
    have hr_pos : 1 ≤ returnTime S y - j := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [skySubMap_iterate_val]
      have heq : returnTime S y - j = (returnTime S y - j - 1) + 1 := by omega
      rw [heq, Function.iterate_succ_apply', skyMap_iterate_climb S (by omega),
        skyMap, Dynamics.skyscraperMap_apply]
      have hnot : ¬(j + (returnTime S y - j - 1) + 1 < returnTime S y) := by omega
      exact ite_eq_right (fun h => False.elim (hnot h))
    · intro t ht
      simp only [skyToSGapSub, skyToSGap, sGapShift_iterate_apply, coe_renewalEncode]
      have hpos : 0 < t + j := by omega
      have hlt' : t + j < returnTime S y := by omega
      exact renewalEncodeSeq_of_lt_first_return hpos hlt'
    · simp only [skyToSGapSub, skyToSGap, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hlt.le, sGapShift_returnTime_renewalEncode]

/-- Every finite measurable partition of the unbounded skyscraper has dynamical entropy at most
the Kolmogorov–Sinai entropy of $(X_S, L(\nu), \sigma)$. -/
theorem dynamicalPartitionEntropy_skySubMap_le_towerLift {S : Set ℕ} (hS : S.Nonempty)
    {ν : Measure (RenewalSpace S)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (renewalShift S) ν ν)
    (hm : Integrable (fun y => (returnTime S y : ℝ)) ν)
    {Q : Finpartition (Set.univ : Set (skySpace S))}
    (hQ : ∀ A ∈ Q.parts, MeasurableSet A) :
    dynamicalPartitionEntropy (skySubMap S) (skySubMeasure ν) Q ≤
      (kolmogorovSinaiEntropy (sGapShift S) (towerLift ν)).toReal := by
  classical
  let μS := skySubMeasure ν
  let FS := skySubMap S
  let πS := skyToSGapSub S
  have : IsProbabilityMeasure μS := isProbabilityMeasure_skySubMeasure hm
  have : IsProbabilityMeasure (towerLift ν) := isProbabilityMeasure_towerLift hm
  have hFS_mp := measurePreserving_skySubMap hν
  have hT_mp := measurePreserving_sGapShift_towerLift hν hm
  have hfac : MeasurePreserving πS μS (towerLift ν) := measurePreserving_skyToSGapSub ν
  let hitTime (p : skySpace S) : ℕ := if p.1.2 = 0 then 0 else returnTime S p.1.1 - p.1.2
  have hhit_meas : Measurable hitTime :=
    Measurable.ite (measurableSet_eq_fun (measurable_snd.comp measurable_subtype_coe)
        measurable_const)
      measurable_const
      (((measurable_returnTime S).comp (measurable_fst.comp measurable_subtype_coe)).sub
        (measurable_snd.comp measurable_subtype_coe))
  have hstep_k (k : ℕ) :
      dynamicalPartitionEntropy FS μS Q ≤
        (kolmogorovSinaiEntropy (sGapShift S) (towerLift ν)).toReal +
          μS.real {p : skySpace S | k < hitTime p} * Real.log Q.parts.card := by
    let firstTrue (x : SGapSpace S) : Option (Fin (k + 1)) :=
      (Finset.univ : Finset (Fin (k + 1))).filter
          (fun r => (x : ℕ → Bool) r.1 = true)
        |>.min
    let g : SGapSpace S → Option Q.parts := fun x =>
      match firstTrue x with
      | none => none
      | some r =>
        if (sGapShift S)^[r.1] x ∈ recurrentCylinderOne S then
          some (skyPartIndex Q
            (FS^[k - r.1] (skyBaseIncl S (renewalDecode S hS ((sGapShift S)^[r.1] x)))))
        else none
    have hg_meas : ∀ c : Option Q.parts, MeasurableSet (g ⁻¹' {c}) := by
      let S_r (r : Fin (k + 1)) : Set (SGapSpace S) :=
        {x | (∀ t < r.1, (x : ℕ → Bool) t = false) ∧ (x : ℕ → Bool) r.1 = true}
      have hcoord_meas (t : ℕ) : Measurable (fun x : SGapSpace S => (x : ℕ → Bool) t) :=
        (measurable_pi_apply t).comp measurable_subtype_coe
      have hSr_meas (r : Fin (k + 1)) : MeasurableSet (S_r r) := by
        have h1 : MeasurableSet {x : SGapSpace S | ∀ t < r.1, (x : ℕ → Bool) t = false} := by
          have heq : {x : SGapSpace S | ∀ t < r.1, (x : ℕ → Bool) t = false} =
              ⋂ t ∈ Finset.range r.1, (fun x : SGapSpace S => (x : ℕ → Bool) t) ⁻¹' {false} := by
            ext x; simp
          rw [heq]
          exact Finset.measurableSet_biInter _ fun t _ =>
            (hcoord_meas t) (measurableSet_singleton false)
        have h2 : MeasurableSet {x : SGapSpace S | (x : ℕ → Bool) r.1 = true} :=
          (hcoord_meas r.1) (measurableSet_singleton true)
        exact h1.inter h2
      have hft_eq_some (x : SGapSpace S) (r : Fin (k + 1)) :
          firstTrue x = some r ↔ x ∈ S_r r := by
        simp only [firstTrue, S_r, Set.mem_ofPred_eq]
        constructor
        · intro hmin
          have hmem := Finset.mem_of_min hmin
          have hr_true : (x : ℕ → Bool) r.1 = true := (Finset.mem_filter.mp hmem).2
          refine ⟨fun t ht => ?_, hr_true⟩
          cases hxt : (x : ℕ → Bool) t
          · rfl
          · exfalso
            have ht_in : (⟨t, by omega⟩ : Fin (k + 1)) ∈
                (Finset.univ : Finset (Fin (k + 1))).filter (fun s => (x : ℕ → Bool) s.1 = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt⟩
            have hle : r ≤ ⟨t, by omega⟩ := Finset.min_le_of_eq ht_in hmin
            exact absurd hle (not_le.mpr ht)
        · rintro ⟨hfalse, htrue⟩
          have hr_in : r ∈
              (Finset.univ : Finset (Fin (k + 1))).filter (fun s => (x : ℕ → Bool) s.1 = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩
          have hne : ((Finset.univ : Finset (Fin (k + 1))).filter
              (fun s => (x : ℕ → Bool) s.1 = true)).Nonempty := ⟨r, hr_in⟩
          obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
          have hm_le : m ≤ r := Finset.min_le_of_eq hr_in hm
          have hm_true : (x : ℕ → Bool) m.1 = true :=
            (Finset.mem_filter.mp (Finset.mem_of_min hm)).2
          have hmr : m = r := by
            rcases lt_or_eq_of_le hm_le with hlt | heq
            · exfalso; rw [hfalse m.1 hlt] at hm_true; cases hm_true
            · exact heq
          rwa [hmr] at hm
      have hg_some_meas (A : Q.parts) : MeasurableSet (g ⁻¹' {some A}) := by
        have heq : g ⁻¹' {some A} =
            ⋃ r : Fin (k + 1),
              S_r r ∩ ((sGapShift S)^[r.1] ⁻¹' recurrentCylinderOne S) ∩
                (fun x => FS^[k - r.1]
                  (skyBaseIncl S (renewalDecode S hS ((sGapShift S)^[r.1] x)))) ⁻¹' A.1 := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff, g]
          constructor
          · intro hx
            cases hft : firstTrue x with
            | none => simp [hft] at hx
            | some r =>
              simp only [hft] at hx
              split_ifs at hx with hrec
              simp only [Option.some.injEq, skyPartIndex_eq_iff] at hx
              exact ⟨r, ⟨(hft_eq_some x r).mp hft, hrec⟩, hx⟩
          · rintro ⟨r, ⟨hSr, hrec⟩, hA⟩
            rw [(hft_eq_some x r).mpr hSr]
            simp only [hrec, ↓reduceIte]
            exact congrArg some ((skyPartIndex_eq_iff Q _ A).mpr hA)
        rw [heq]
        refine MeasurableSet.iUnion fun r => ((hSr_meas r).inter
          (((measurable_sGapShift S).iterate r.1) (measurableSet_recurrentCylinderOne S))).inter ?_
        have hmap : Measurable (fun x : SGapSpace S =>
            FS^[k - r.1] (skyBaseIncl S (renewalDecode S hS ((sGapShift S)^[r.1] x)))) :=
          ((measurable_skySubMap S).iterate (k - r.1)).comp
            ((measurable_skyBaseIncl S).comp
              ((measurable_renewalDecode S hS).comp ((measurable_sGapShift S).iterate r.1)))
        exact hmap (hQ A.1 A.2)
      intro c
      cases c with
      | some A => exact hg_some_meas A
      | none =>
        have hcompl : g ⁻¹' {none} = (⋃ A : Q.parts, g ⁻¹' {some A})ᶜ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion]
          cases g x <;> simp
        rw [hcompl]
        exact (MeasurableSet.iUnion hg_some_meas).compl
    let Rk : Finpartition (Set.univ : Set (SGapSpace S)) := Finpartition.ofFibers g
    have hRk_meas : ∀ B ∈ Rk.parts, MeasurableSet B := by
      intro B hB
      obtain ⟨x, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hB
      exact hg_meas (g x)
    let Qk : Finpartition (Set.univ : Set (skySpace S)) := Q.preimage (FS^[k])
    have hQk_meas : ∀ A ∈ Qk.parts, MeasurableSet A := fun _ =>
      Finpartition.measurableSet_of_mem_preimage hQ (hFS_mp.iterate k).measurable
    let Pk : Finpartition (Set.univ : Set (skySpace S)) := Rk.preimage πS
    have hPk_meas : ∀ B ∈ Pk.parts, MeasurableSet B := fun _ =>
      Finpartition.measurableSet_of_mem_preimage hRk_meas (measurable_skyToSGapSub S)
    have hg_eval (p : skySpace S) :
        g (πS p) = if hitTime p ≤ k then some (skyPartIndex Q (FS^[k] p)) else none := by
      obtain ⟨hbase, hfalse, hrec⟩ := skySubMap_iterate_to_base S p
      let r := hitTime p
      let y' := if p.1.2 = 0 then p.1.1 else renewalShift S p.1.1
      have htrue : (πS p : ℕ → Bool) r = true := by
        have h0 : ((sGapShift S)^[r] (πS p) : ℕ → Bool) 0 = true := by
          rw [hrec, coe_renewalEncode]; exact renewalEncodeSeq_zero S y'
        simpa [sGapShift_iterate_apply] using h0
      by_cases hrk : r ≤ k
      · have hrk' : hitTime p ≤ k := hrk
        simp only [hrk', ↓reduceIte]
        let rFin : Fin (k + 1) := ⟨r, Nat.lt_succ_of_le hrk⟩
        have hft : firstTrue (πS p) = some rFin := by
          dsimp only [firstTrue]
          have hr_in : rFin ∈ (Finset.univ : Finset (Fin (k + 1))).filter
              (fun s => (πS p : ℕ → Bool) s.1 = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩
          obtain ⟨m, hm⟩ := Finset.min_of_nonempty ⟨rFin, hr_in⟩
          have hm_le : m ≤ rFin := Finset.min_le_of_eq hr_in hm
          have hm_true : (πS p : ℕ → Bool) m.1 = true :=
            (Finset.mem_filter.mp (Finset.mem_of_min hm)).2
          have hmr : m = rFin := by
            rcases lt_or_eq_of_le hm_le with hlt | heq
            · exfalso; rw [hfalse m.1 hlt] at hm_true; cases hm_true
            · exact heq
          rwa [hmr] at hm
        have hmem_rec : (sGapShift S)^[r] (πS p) ∈ recurrentCylinderOne S := by
          rw [hrec]; exact renewalEncode_mem_recurrentCylinderOne S y'
        have hp0_eq :
            skyBaseIncl S (renewalDecode S hS ((sGapShift S)^[r] (πS p))) = FS^[r] p := by
          apply Subtype.ext
          change (renewalDecode S hS ((sGapShift S)^[r] (πS p)), 0) = (FS^[r] p).1
          rw [hrec, renewalDecode_renewalEncode, hbase]
        have hiter : FS^[k - r] (FS^[r] p) = FS^[k] p := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hrk]
        dsimp only [g]
        rw [hft]
        dsimp only [rFin]
        simp only [hmem_rec, ↓reduceIte, hp0_eq, hiter]
      · have hrk' : ¬hitTime p ≤ k := hrk
        simp only [hrk', ↓reduceIte]
        have hft_none : firstTrue (πS p) = none := by
          dsimp only [firstTrue]
          have hempty : ((Finset.univ : Finset (Fin (k + 1))).filter
              (fun s => (πS p : ℕ → Bool) s.1 = true)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro s _
            have hsr : s.1 < r := by omega
            rw [hfalse s.1 hsr]
            decide
          rw [hempty, Finset.min_empty]
          rfl
        dsimp only [g]
        rw [hft_none]
    have hcond_le :
        condPartitionEntropy μS Qk Pk ≤
          μS.real {p : skySpace S | k < hitTime p} * Real.log Q.parts.card := by
      rw [condPartitionEntropy_eq_sum_fiber hQk_meas hPk_meas]
      let Ebad : Set (skySpace S) := {p : skySpace S | k < hitTime p}
      have hterm_zero (B : Set (skySpace S)) (hB : B ∈ Pk.parts) (hBne : B ≠ Ebad) :
          μS.real B * ∑ A ∈ Qk.parts, Real.negMulLog (μS.real (A ∩ B) / μS.real B) = 0 := by
        obtain ⟨hBne_empty, C, hC, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB
        obtain ⟨x, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
        have hg_ne_none : g x ≠ none := by
          intro hnone
          apply hBne
          ext p
          simp only [Set.mem_preimage, Set.mem_singleton_iff, hnone, hg_eval p, Ebad,
            Set.mem_ofPred_eq]
          by_cases hrk : hitTime p ≤ k <;> simp [hrk, lt_iff_not_ge]
        obtain ⟨A₀, hA₀⟩ := Option.ne_none_iff_exists'.mp hg_ne_none
        have hBsub : πS ⁻¹' (g ⁻¹' {g x}) ⊆ FS^[k] ⁻¹' A₀.1 := by
          intro p hp
          have hgp : g (πS p) = some A₀ := by
            have : g (πS p) = g x := hp
            exact this.trans hA₀
          rw [hg_eval p] at hgp
          split_ifs at hgp with hrk
          exact (skyPartIndex_eq_iff Q (FS^[k] p) A₀).mp (Option.some.inj hgp)
        by_cases hB0 : μS.real (πS ⁻¹' (g ⁻¹' {g x})) = 0
        · simp [hB0]
        · suffices hinner : ∑ A ∈ Qk.parts,
              Real.negMulLog (μS.real (A ∩ πS ⁻¹' (g ⁻¹' {g x})) /
                μS.real (πS ⁻¹' (g ⁻¹' {g x}))) = 0 by
            rw [hinner, mul_zero]
          refine Finset.sum_eq_zero fun A hA => ?_
          obtain ⟨_, U, hU, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hA
          by_cases hEq : U = A₀.1
          · rw [hEq, Set.inter_eq_right.mpr hBsub, div_self hB0, Real.negMulLog_one]
          · have hdisj : Disjoint (FS^[k] ⁻¹' U) (πS ⁻¹' (g ⁻¹' {g x})) :=
              ((Q.disjoint hU A₀.2 hEq).preimage (FS^[k])).mono_right hBsub
            rw [hdisj.inter_eq, measureReal_empty, zero_div, Real.negMulLog_zero]
      by_cases hEbad_in : Ebad ∈ Pk.parts
      · rw [Finset.sum_eq_single Ebad (fun B hB hne => hterm_zero B hB hne)
          (fun h => absurd hEbad_in h)]
        by_cases hE0 : μS.real Ebad = 0
        · change μS.real Ebad * _ ≤ μS.real Ebad * Real.log Q.parts.card
          rw [hE0, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          have hsum_w : ∑ A ∈ Qk.parts, μS.real (A ∩ Ebad) / μS.real Ebad = 1 := by
            rw [← Finset.sum_div]
            have hsup : (⋃ A ∈ Qk.parts, A) = Set.univ := by
              simpa [Finset.sup_id_set_eq_sUnion] using Qk.sup_parts
            have hunion : (⋃ A ∈ Qk.parts, A ∩ Ebad) = Ebad := Set.Subset.antisymm
              (Set.iUnion₂_subset fun _ _ => Set.inter_subset_right) fun p hp =>
                let ⟨A, hA, hpA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ p)
                Set.mem_iUnion₂.mpr ⟨A, hA, hpA, hp⟩
            have hsum_num : ∑ A ∈ Qk.parts, μS.real (A ∩ Ebad) = μS.real Ebad := by
              conv_rhs => rw [← hunion]
              exact (measureReal_biUnion_finset (μ := μS) (f := fun A => A ∩ Ebad)
                (fun _ h₁ _ h₂ hne => (Qk.disjoint h₁ h₂ hne).mono
                  Set.inter_subset_left Set.inter_subset_left)
                (fun A hA => (hQk_meas A hA).inter (hPk_meas Ebad hEbad_in))).symm
            rw [hsum_num, div_self hE0]
          have hcard_le : Qk.parts.card ≤ Q.parts.card := by
            rw [Finpartition.parts_preimage]
            exact (Finset.card_erase_le).trans Finset.card_image_le
          have hQk_pos : 0 < Qk.parts.card := by
            have hne : Qk.parts.Nonempty := by
              by_contra h
              rw [Finset.not_nonempty_iff_eq_empty] at h
              simp [h] at hsum_w
            exact hne.card_pos
          exact (sum_negMulLog_le_log_card Qk.parts
              (fun A => μS.real (A ∩ Ebad) / μS.real Ebad)
              (fun _ _ => div_nonneg measureReal_nonneg measureReal_nonneg) hsum_w).trans
            (Real.log_le_log (Nat.cast_pos.mpr hQk_pos) (Nat.cast_le.mpr hcard_le))
      · rw [Finset.sum_eq_zero fun B hB => hterm_zero B hB (fun hEq => hEbad_in (hEq ▸ hB))]
        have hQne : Q.parts.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty] at h
          have hsup := Q.sup_parts
          rw [h, Finset.sup_empty, Set.bot_eq_empty] at hsup
          have h0 : (Set.univ : Set (skySpace S)) = ∅ := hsup.symm
          have hne_univ : (Set.univ : Set (skySpace S)).Nonempty :=
            let ⟨y₀⟩ := nonempty_of_isProbabilityMeasure ν
            ⟨⟨(y₀, 0), returnTime_pos S y₀⟩, Set.mem_univ _⟩
          exact hne_univ.ne_empty h0
        have hlog_nn : 0 ≤ Real.log Q.parts.card :=
          Real.log_nonneg (by exact_mod_cast hQne.card_pos)
        exact mul_nonneg measureReal_nonneg hlog_nn
    have h1 := hFS_mp.dynamicalPartitionEntropy_le_add hPk_meas hQk_meas
    rw [dynamicalPartitionEntropy_preimage_iterate hFS_mp hQ k] at h1
    have h2 : dynamicalPartitionEntropy FS μS Pk =
        dynamicalPartitionEntropy (sGapShift S) (towerLift ν) Rk :=
      (hT_mp.dynamicalPartitionEntropy_semiconj hfac (semiconj_skyToSGapSub S) hRk_meas).symm
    have h3 : dynamicalPartitionEntropy (sGapShift S) (towerLift ν) Rk ≤
        (kolmogorovSinaiEntropy (sGapShift S) (towerLift ν)).toReal := by
      have hle_enn : ENNReal.ofReal (dynamicalPartitionEntropy (sGapShift S) (towerLift ν) Rk) ≤
          kolmogorovSinaiEntropy (sGapShift S) (towerLift ν) := by
        rw [kolmogorovSinaiEntropy_def]
        exact le_iSup₂ (f := fun P (_ : ∀ A ∈ P.parts, MeasurableSet A) =>
          ENNReal.ofReal (dynamicalPartitionEntropy (sGapShift S) (towerLift ν) P)) Rk hRk_meas
      have hfin : kolmogorovSinaiEntropy (sGapShift S) (towerLift ν) ≠ ⊤ :=
        (kolmogorovSinaiEntropy_sGapShift_lt_top hT_mp).ne
      rw [← ENNReal.ofReal_toReal hfin,
        ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle_enn
      exact hle_enn
    linarith
  have htail : Tendsto (fun k : ℕ => μS.real {p : skySpace S | k < hitTime p}) atTop (𝓝 0) := by
    have hanti : Antitone (fun k : ℕ => {p : skySpace S | k < hitTime p}) :=
      fun k₁ k₂ hk p hp => lt_of_le_of_lt hk hp
    have hempty : (⋂ k : ℕ, {p : skySpace S | k < hitTime p}) = ∅ := by
      ext p
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall, not_lt]
      exact ⟨hitTime p, le_rfl⟩
    have ht := tendsto_measure_iInter_atTop
      (fun k => (measurableSet_lt measurable_const hhit_meas).nullMeasurableSet)
      hanti ⟨0, measure_ne_top μS _⟩
    rw [hempty, measure_empty] at ht
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  have hlim_rhs : Tendsto (fun k : ℕ =>
      (kolmogorovSinaiEntropy (sGapShift S) (towerLift ν)).toReal +
        μS.real {p : skySpace S | k < hitTime p} * Real.log Q.parts.card)
      atTop (𝓝 (kolmogorovSinaiEntropy (sGapShift S) (towerLift ν)).toReal) := by
    simpa using tendsto_const_nhds.add (htail.mul_const (Real.log Q.parts.card))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs (Eventually.of_forall hstep_k)

/-! ### Top-level partition conditional entropy scaling -/

/-- Lifted top-level label on `skySpace S`: records the `P`-atom on `skyTopSet S` and `none`
strictly below the top of each column. -/
@[expose] def skyTopLabel {S : Set ℕ} (P : Finpartition (Set.univ : Set (RenewalSpace S)))
    (p : skySpace S) : Option P.parts :=
  if p.1.2 + 1 = returnTime S p.1.1 then some (skyPartIndex P p.1.1) else none

/-- Top-level lifted partition of `skySpace S` associated to a finite partition `P` of $Y_S$. -/
@[expose] def skyTopPart {S : Set ℕ} (P : Finpartition (Set.univ : Set (RenewalSpace S))) :
    Finpartition (Set.univ : Set (skySpace S)) :=
  Finpartition.ofFibers (skyTopLabel P)

lemma skyTopLabel_of_mem {S : Set ℕ} (P : Finpartition (Set.univ : Set (RenewalSpace S)))
    {p : skySpace S} (hp : p ∈ skyTopSet S) :
    skyTopLabel P p = some (skyPartIndex P p.1.1) := by
  have hp' : p.1.2 + 1 = returnTime S p.1.1 := hp
  simp [skyTopLabel, hp']

lemma skyTopLabel_of_notMem {S : Set ℕ} (P : Finpartition (Set.univ : Set (RenewalSpace S)))
    {p : skySpace S} (hp : p ∉ skyTopSet S) :
    skyTopLabel P p = none := by
  have hp' : ¬(p.1.2 + 1 = returnTime S p.1.1) := hp
  simp [skyTopLabel, hp']

lemma skyTopLabel_eq_iff_mem {S : Set ℕ} {P : Finpartition (Set.univ : Set (RenewalSpace S))}
    {p q : skySpace S} (h : skyTopLabel P p = skyTopLabel P q) :
    p ∈ skyTopSet S ↔ q ∈ skyTopSet S := by
  by_cases hp : p ∈ skyTopSet S <;> by_cases hq : q ∈ skyTopSet S
  · simp [hp, hq]
  · simp [skyTopLabel_of_mem P hp, skyTopLabel_of_notMem P hq] at h
  · simp [skyTopLabel_of_notMem P hp, skyTopLabel_of_mem P hq] at h
  · simp [hp, hq]

lemma measurableSet_of_mem_skyTopPart {S : Set ℕ}
    {P : Finpartition (Set.univ : Set (RenewalSpace S))}
    (hP : ∀ E ∈ P.parts, MeasurableSet E)
    {C : Set (skySpace S)} (hC : C ∈ (skyTopPart P).parts) :
    MeasurableSet C := by
  obtain ⟨p, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
  by_cases hp : p ∈ skyTopSet S
  · have hEq : skyTopLabel P ⁻¹' {skyTopLabel P p} =
        skyTopSet S ∩ (fun q : skySpace S => q.1.1) ⁻¹' (skyPartIndex P p.1.1).1 := by
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff]
      rw [skyTopLabel_of_mem P hp]
      by_cases hq : q ∈ skyTopSet S
      · simp [skyTopLabel_of_mem P hq, hq, skyPartIndex_eq_iff]
      · simp [skyTopLabel_of_notMem P hq, hq]
    rw [hEq]
    exact (measurableSet_skyTopSet S).inter
      ((measurable_fst.comp measurable_subtype_coe) (hP _ (skyPartIndex P p.1.1).2))
  · have hEq : skyTopLabel P ⁻¹' {skyTopLabel P p} = (skyTopSet S)ᶜ := by
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
      rw [skyTopLabel_of_notMem P hp]
      by_cases hq : q ∈ skyTopSet S
      · simp [skyTopLabel_of_mem P hq, hq]
      · simp [skyTopLabel_of_notMem P hq, hq]
    rw [hEq]
    exact (measurableSet_skyTopSet S).compl

lemma skyTopPart_le_bipartition {S : Set ℕ} (P : Finpartition (Set.univ : Set (RenewalSpace S))) :
    skyTopPart P ≤ Finpartition.bipartition (skyTopSet S) := by
  intro C hC
  obtain ⟨p, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
  by_cases hp : p ∈ skyTopSet S
  · have hsub : skyTopLabel P ⁻¹' {skyTopLabel P p} ⊆ skyTopSet S := fun q hq =>
      (skyTopLabel_eq_iff_mem hq).mpr hp
    exact ⟨skyTopSet S,
      Finpartition.mem_bipartition_of_ne_bot (ne_bot_of_le_ne_bot ((skyTopPart P).ne_bot hC) hsub),
      hsub⟩
  · have hsub : skyTopLabel P ⁻¹' {skyTopLabel P p} ⊆ (skyTopSet S)ᶜ := fun q hq hqtop =>
      hp ((skyTopLabel_eq_iff_mem hq).mp hqtop)
    refine ⟨(skyTopSet S)ᶜ, ?_, hsub⟩
    rw [Finpartition.parts_bipartition]
    exact Finset.mem_erase.mpr
      ⟨ne_bot_of_le_ne_bot ((skyTopPart P).ne_bot hC) hsub, by simp⟩

lemma skySubMeasure_real_top_eq {S : Set ℕ} {ν : Measure (RenewalSpace S)}
    [IsProbabilityMeasure ν] (hm : Integrable (fun y => (returnTime S y : ℝ)) ν)
    {U : Set (skySpace S)} (hU : MeasurableSet U) (hU_top : U ⊆ skyTopSet S) :
    (skySubMeasure ν).real U =
      (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ * ν.real (skyTopIncl S ⁻¹' U) := by
  have hval : MeasurableEmbedding (Subtype.val : skySpace S → RenewalSpace S × ℕ) :=
    MeasurableEmbedding.subtype_coe (measurableSet_skySpace S)
  have hE_meas : MeasurableSet (skyTopIncl S ⁻¹' U) := (measurable_skyTopIncl S) hU
  have himg : Subtype.val '' U =
      {p : RenewalSpace S × ℕ | p.1 ∈ skyTopIncl S ⁻¹' U ∧ p.2 + 1 = returnTime S p.1} := by
    ext ⟨y, j⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨q, hqU, hqeq⟩
      have hqtop : q ∈ skyTopSet S := hU_top hqU
      have hqy : q.1.1 = y := congrArg Prod.fst hqeq
      have hqj : q.1.2 = j := congrArg Prod.snd hqeq
      have hj : j + 1 = returnTime S y := by rw [← hqj, ← hqy]; exact hqtop
      have hqι : q = skyTopIncl S y := by
        rw [eq_skyTopIncl_of_mem hqtop, hqy]
      exact ⟨hqι ▸ hqU, hj⟩
    · rintro ⟨hyU, hj⟩
      refine ⟨skyTopIncl S y, hyU, Prod.ext rfl ?_⟩
      change returnTime S y - 1 = j
      omega
  have hU_prod : (ν.prod Measure.count) (Subtype.val '' U) = ν (skyTopIncl S ⁻¹' U) := by
    have himg_meas : MeasurableSet
        {p : RenewalSpace S × ℕ | p.1 ∈ skyTopIncl S ⁻¹' U ∧ p.2 + 1 = returnTime S p.1} :=
      (measurable_fst hE_meas).inter (measurableSet_eq_fun (measurable_snd.add_const 1)
        ((measurable_returnTime S).comp measurable_fst))
    rw [himg, Measure.prod_apply himg_meas]
    have hsec (y : RenewalSpace S) :
        Measure.count (Prod.mk y ⁻¹' {p : RenewalSpace S × ℕ |
          p.1 ∈ skyTopIncl S ⁻¹' U ∧ p.2 + 1 = returnTime S p.1}) =
        (skyTopIncl S ⁻¹' U).indicator (fun _ => (1 : ℝ≥0∞)) y := by
      by_cases hy : y ∈ skyTopIncl S ⁻¹' U
      · rw [indicator_of_mem hy]
        have hsing : Prod.mk y ⁻¹' {p : RenewalSpace S × ℕ |
            p.1 ∈ skyTopIncl S ⁻¹' U ∧ p.2 + 1 = returnTime S p.1} =
            {returnTime S y - 1} := by
          ext j
          have hy' : skyTopIncl S y ∈ U := hy
          have h1 : 1 ≤ returnTime S y := one_le_returnTime S y
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, hy', true_and]
          omega
        rw [hsing, Measure.count_singleton]
      · rw [indicator_of_notMem hy]
        have hempty : Prod.mk y ⁻¹' {p : RenewalSpace S × ℕ |
            p.1 ∈ skyTopIncl S ⁻¹' U ∧ p.2 + 1 = returnTime S p.1} = ∅ := by
          ext j
          have hy' : skyTopIncl S y ∉ U := hy
          simp [hy']
        rw [hempty, measure_empty]
    simp_rw [hsec]
    rw [lintegral_indicator hE_meas, lintegral_const, Measure.restrict_apply_univ, one_mul]
  have hsub_sky : Subtype.val '' U ⊆ Dynamics.skyscraperSpace (returnTime S) := by
    rintro _ ⟨q, _, rfl⟩; exact q.2
  have hpos : 0 < ∫ y, (returnTime S y : ℝ) ∂ν :=
    lt_of_lt_of_le zero_lt_one (one_le_integral_returnTime hm)
  rw [Measure.real, skySubMeasure, hval.comap_apply, skyMeasure, Dynamics.skyscraperMeasure_def,
    smul_apply, smul_eq_mul, Measure.restrict_apply (hval.measurableSet_image.mpr hU),
    Set.inter_eq_left.mpr hsub_sky, hU_prod, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hpos.le, Measure.real]

/-- Conditional entropy scaling on the top-of-column section:
$$H_{\mu_S}(P_{\mathrm{top}} \mid G \sqcap B_{\mathrm{top}}) =
  \Bigl(\int \tau\,d\nu\Bigr)^{-1} H_\nu(P \mid \iota_{\mathrm{top}}^{-1} G).$$ -/
theorem skyTopPart_condEntropy_eq {S : Set ℕ} {ν : Measure (RenewalSpace S)}
    [IsProbabilityMeasure ν] (hm : Integrable (fun y => (returnTime S y : ℝ)) ν)
    {P : Finpartition (Set.univ : Set (RenewalSpace S))}
    (hP : ∀ E ∈ P.parts, MeasurableSet E)
    {G : Finpartition (Set.univ : Set (skySpace S))}
    (hG : ∀ B ∈ G.parts, MeasurableSet B) :
    condPartitionEntropy (skySubMeasure ν) (skyTopPart P)
        (G ⊓ Finpartition.bipartition (skyTopSet S)) =
      (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹ *
        condPartitionEntropy ν P (G.preimage (skyTopIncl S)) := by
  classical
  let μS := skySubMeasure ν
  let ι := skyTopIncl S
  let TopS := skyTopSet S
  let Btop := Finpartition.bipartition TopS
  let G' := G ⊓ Btop
  let Ptop := skyTopPart P
  let c : ℝ := (∫ y, (returnTime S y : ℝ) ∂ν)⁻¹
  have : IsProbabilityMeasure μS := isProbabilityMeasure_skySubMeasure hm
  have hc_pos : 0 < c := inv_pos.mpr
    (lt_of_lt_of_le zero_lt_one (one_le_integral_returnTime hm))
  have hPtop_meas : ∀ C ∈ Ptop.parts, MeasurableSet C :=
    fun _ hC => measurableSet_of_mem_skyTopPart hP hC
  have hBtop_meas : ∀ B ∈ Btop.parts, MeasurableSet B := fun _ =>
    Finpartition.measurableSet_of_mem_bipartition (measurableSet_skyTopSet S)
  have hG'_meas : ∀ B ∈ G'.parts, MeasurableSet B := fun _ =>
    Finpartition.measurableSet_of_mem_inf hG hBtop_meas
  have hGι_meas : ∀ D ∈ (G.preimage ι).parts, MeasurableSet D := fun _ =>
    Finpartition.measurableSet_of_mem_preimage hG (measurable_skyTopIncl S)
  rw [condPartitionEntropy_eq_sum_fiber hPtop_meas hG'_meas,
    condPartitionEntropy_eq_sum_fiber hP hGι_meas, Finset.mul_sum]
  let GTop := G'.parts.filter fun B => B ⊆ TopS
  have hsplit :
      ∑ B ∈ G'.parts, μS.real B *
        ∑ C ∈ Ptop.parts, Real.negMulLog (μS.real (C ∩ B) / μS.real B) =
      ∑ B ∈ GTop, μS.real B *
        ∑ C ∈ Ptop.parts, Real.negMulLog (μS.real (C ∩ B) / μS.real B) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun B hB hBnot => ?_
    have hBsub_compl : B ⊆ TopSᶜ := by
      obtain ⟨W, hW, hBW⟩ := (inf_le_right : G' ≤ Btop) hB
      have hWmem : W ∈ ({TopS, TopSᶜ} : Finset (Set (skySpace S))) :=
        Finset.mem_of_mem_erase (Finpartition.parts_bipartition TopS ▸ hW)
      rcases Finset.mem_insert.mp hWmem with rfl | hW'
      · exact absurd (Finset.mem_filter.mpr ⟨hB, hBW⟩) hBnot
      · rwa [Finset.mem_singleton.mp hW'] at hBW
    by_cases hB0 : μS.real B = 0
    · simp [hB0]
    · suffices h0 : ∑ C ∈ Ptop.parts, Real.negMulLog (μS.real (C ∩ B) / μS.real B) = 0 by
        rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun C hC => ?_
      obtain ⟨p, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
      by_cases hp : p ∈ TopS
      · have hempty : skyTopLabel P ⁻¹' {skyTopLabel P p} ∩ B = ∅ := by
          ext q
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hq hqB
          exact hBsub_compl hqB ((skyTopLabel_eq_iff_mem hq).mpr hp)
        rw [hempty, measureReal_empty, zero_div, Real.negMulLog_zero]
      · have hBsub : B ⊆ skyTopLabel P ⁻¹' {skyTopLabel P p} := fun q hqB => by
          have hqnot : q ∉ TopS := hBsub_compl hqB
          rw [Set.mem_preimage, Set.mem_singleton_iff, skyTopLabel_of_notMem P hqnot,
            skyTopLabel_of_notMem P hp]
        rw [Set.inter_eq_right.mpr hBsub, div_self hB0, Real.negMulLog_one]
  rw [hsplit]
  refine Finset.sum_bij (fun B _ => ι ⁻¹' B) ?_ ?_ ?_ ?_
  · intro B hB
    have hB' := Finset.mem_filter.mp hB
    rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image] at hB'
    obtain ⟨⟨hBne, ⟨A, W⟩, hAW, rfl⟩, hsubTop⟩ := hB'
    obtain ⟨hAG, hWB⟩ := Finset.mem_product.mp hAW
    have hW_eq : W = TopS := by
      have hWmem : W ∈ ({TopS, TopSᶜ} : Finset (Set (skySpace S))) :=
        Finset.mem_of_mem_erase (Finpartition.parts_bipartition TopS ▸ hWB)
      rcases Finset.mem_insert.mp hWmem with rfl | hW'
      · rfl
      · rw [Finset.mem_singleton.mp hW'] at hBne hsubTop
        exfalso
        obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hBne
        exact hq.2 (hsubTop hq)
    subst hW_eq
    have hpre_eq : ι ⁻¹' (A ∩ TopS) = ι ⁻¹' A := by
      ext y; simp [ι, TopS, skyTopIncl_mem_skyTopSet]
    rw [hpre_eq]
    obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hBne
    have hqι : q = ι q.1.1 := eq_skyTopIncl_of_mem hq.2
    exact Finpartition.mem_parts_preimage_iff.mpr
      ⟨Set.nonempty_iff_ne_empty.mp ⟨q.1.1, hqι ▸ hq.1⟩, A, hAG, rfl⟩
  · intro B₁ hB₁ B₂ hB₂ hEq
    have h1 := Finset.mem_filter.mp hB₁
    have h2 := Finset.mem_filter.mp hB₂
    ext p
    constructor
    · intro hp
      have hpι : p = ι p.1.1 := eq_skyTopIncl_of_mem (h1.2 hp)
      have hmem : p.1.1 ∈ ι ⁻¹' B₁ := hpι ▸ hp
      rw [hEq] at hmem; exact hpι.symm ▸ hmem
    · intro hp
      have hpι : p = ι p.1.1 := eq_skyTopIncl_of_mem (h2.2 hp)
      have hmem : p.1.1 ∈ ι ⁻¹' B₂ := hpι ▸ hp
      rw [← hEq] at hmem; exact hpι.symm ▸ hmem
  · intro D hD
    obtain ⟨hDne, A, hAG, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD
    obtain ⟨y, hyA⟩ := Set.nonempty_iff_ne_empty.mpr hDne
    have hATop_ne : A ∩ TopS ≠ ∅ :=
      Set.nonempty_iff_ne_empty.mp ⟨ι y, hyA, skyTopIncl_mem_skyTopSet S y⟩
    have hTop_mem : TopS ∈ Btop.parts :=
      Finpartition.mem_bipartition_of_ne_bot
        (Set.nonempty_iff_ne_empty.mp ⟨ι y, skyTopIncl_mem_skyTopSet S y⟩)
    have hmem_G' : A ∩ TopS ∈ G'.parts := by
      rw [Finpartition.parts_inf, Finset.mem_erase, Finset.mem_image]
      exact ⟨hATop_ne, ⟨A, TopS⟩, Finset.mem_product.mpr ⟨hAG, hTop_mem⟩, rfl⟩
    refine ⟨A ∩ TopS, Finset.mem_filter.mpr ⟨hmem_G', Set.inter_subset_right⟩, ?_⟩
    ext z; simp [ι, TopS, skyTopIncl_mem_skyTopSet]
  · intro B hB
    have hB' := Finset.mem_filter.mp hB
    rw [skySubMeasure_real_top_eq hm (hG'_meas B hB'.1) hB'.2, mul_assoc]
    congr 1
    by_cases hν0 : ν.real (ι ⁻¹' B) = 0
    · change ν.real (ι ⁻¹' B) * _ = ν.real (ι ⁻¹' B) * _
      rw [hν0, zero_mul, zero_mul]
    · congr 1
      let PtopTop := Ptop.parts.filter fun C => C ⊆ TopS
      have hPtop_sum :
          ∑ C ∈ Ptop.parts, Real.negMulLog (μS.real (C ∩ B) / (c * ν.real (ι ⁻¹' B))) =
          ∑ C ∈ PtopTop, Real.negMulLog (μS.real (C ∩ B) / (c * ν.real (ι ⁻¹' B))) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun C hC hCnot => ?_
        obtain ⟨p, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC
        have hpnot : p ∉ TopS := by
          intro hp
          exact hCnot (Finset.mem_filter.mpr ⟨hC, fun q hq => (skyTopLabel_eq_iff_mem hq).mpr hp⟩)
        have hempty : skyTopLabel P ⁻¹' {skyTopLabel P p} ∩ B = ∅ := by
          ext q
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hq hqB
          exact hpnot ((skyTopLabel_eq_iff_mem hq).mp (hB'.2 hqB))
        rw [hempty, measureReal_empty, zero_div, Real.negMulLog_zero]
      rw [hPtop_sum]
      refine Finset.sum_bij (fun C _ => ι ⁻¹' C) ?_ ?_ ?_ ?_
      · intro C hC
        have hC' := Finset.mem_filter.mp hC
        obtain ⟨q, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hC'.1
        have hqtop : q ∈ TopS := hC'.2 (Set.mem_singleton _)
        have hEq : ι ⁻¹' (skyTopLabel P ⁻¹' {skyTopLabel P q}) = (skyPartIndex P q.1.1).1 := by
          ext y
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          rw [skyTopLabel_of_mem P (skyTopIncl_mem_skyTopSet S y), skyTopLabel_of_mem P hqtop,
            Option.some.injEq]
          exact skyPartIndex_eq_iff P y (skyPartIndex P q.1.1)
        rw [hEq]; exact (skyPartIndex P q.1.1).2
      · intro C₁ hC₁ C₂ hC₂ hEq
        have h1 := Finset.mem_filter.mp hC₁
        have h2 := Finset.mem_filter.mp hC₂
        ext p
        constructor
        · intro hp
          have hpι : p = ι p.1.1 := eq_skyTopIncl_of_mem (h1.2 hp)
          have hmem : p.1.1 ∈ ι ⁻¹' C₁ := hpι ▸ hp
          rw [hEq] at hmem; exact hpι.symm ▸ hmem
        · intro hp
          have hpι : p = ι p.1.1 := eq_skyTopIncl_of_mem (h2.2 hp)
          have hmem : p.1.1 ∈ ι ⁻¹' C₂ := hpι ▸ hp
          rw [← hEq] at hmem; exact hpι.symm ▸ hmem
      · intro E hE
        obtain ⟨y, hyE⟩ := Set.nonempty_iff_ne_empty.mpr (P.ne_bot hE)
        let C := skyTopLabel P ⁻¹' {skyTopLabel P (ι y)}
        have hC_mem : C ∈ Ptop.parts := Finpartition.mem_ofFibers_parts.mpr ⟨ι y, rfl⟩
        have hC_sub : C ⊆ TopS := fun q hq =>
          (skyTopLabel_eq_iff_mem hq).mpr (skyTopIncl_mem_skyTopSet S y)
        refine ⟨C, Finset.mem_filter.mpr ⟨hC_mem, hC_sub⟩, ?_⟩
        ext z
        simp only [C, Set.mem_preimage, Set.mem_singleton_iff]
        rw [skyTopLabel_of_mem P (skyTopIncl_mem_skyTopSet S z),
          skyTopLabel_of_mem P (skyTopIncl_mem_skyTopSet S y), Option.some.injEq]
        change skyPartIndex P z = skyPartIndex P y ↔ z ∈ E
        rw [(skyPartIndex_eq_iff P y ⟨E, hE⟩).mpr hyE, skyPartIndex_eq_iff]
      · intro C hC
        have hC' := Finset.mem_filter.mp hC
        have hCB_real : μS.real (C ∩ B) = c * ν.real ((ι ⁻¹' C) ∩ (ι ⁻¹' B)) :=
          skySubMeasure_real_top_eq hm ((hPtop_meas C hC'.1).inter (hG'_meas B hB'.1))
            (Set.inter_subset_right.trans hB'.2)
        rw [hCB_real, mul_div_mul_left _ _ hc_pos.ne']

end Papers.arxiv_2606_17031

end
