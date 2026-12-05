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

public import Papers.arxiv_2606_17031.MainEstimate
public import PaperLib.Dynamics.HyperbolicMarkovCoding.DiscreteLowerBound
public import PaperLib.Dynamics.ThermodynamicFormalism.SubsetPressure
public import Mathlib.Dynamics.TopologicalEntropy.Subset
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Cylinder-Avoiding Sets and Hausdorff Dimension Drop

Formalization of Section 6 (`\label{sec:applications}`) of Farhod Haydarov, Shirali Kadyrov,
Mirmukhsin Makhmudov, and Khudoyor Mamayusupov, *Effective Intrinsic Ergodicity for renewal-type
potentials on $S$-gap shifts* (`arXiv:2606.17031`).

## Main declarations

- `wordCylinder`, `cylinderAvoidingSet`: finite-word cylinder $[w] \subset X_S$ and the compact
  forward-invariant avoiding set $\mathcal{E}_C = \{x \in X_S : \forall k, \sigma^k x \notin C\}$.
- `isSGapHolder_indicator_wordCylinder`, `sGapHolderNorm_indicator_wordCylinder_le`:
  $\theta$-Hölder regularity and explicit norm bound
  $\|\mathbf{1}_C\|_\theta \le 1 + \theta^{-(\ell-1)}$ (`\label{lem:cylinder-holder}`).
- `cylinder_pressure_drop`: uniform free-energy defect lower bound and topological pressure drop
  $P_{\mathrm{top}}(\mathcal{E}_C, \sigma, \phi) \le P - \kappa_C$
  (`\label{prop:cylinder-pressure-drop}`).
- `cylinder_entropy_drop`: entropy drop $h_{\mathrm{top}}(\mathcal{E}_C) \le h_{\mathrm{top}}(X_S) -
  \kappa_C$ when $\phi = 0$ (`\eqref{eq:entropy-drop}`).
- `cylinderCoverEntropy`, `cylinderCoverEntropy_eq_coverEntropy`: cylinder-covering entropy
  $h_{\mathrm{cyl}}(Z)$ and coincidence with topological entropy on subsets of $X_S$.
- `hausdorffDim_le_cylinderCoverEntropy_div`: symbolic entropy–dimension inequality
  $\dim_H(Z, d_\theta) \le h_{\mathrm{cyl}}(Z) / (-\log \theta)$ (`\label{lem:entropy-dimension}`).
- `cylinder_dimension_drop`: strict Hausdorff dimension drop on $\mathcal{E}_C$
  (`\label{cor:dimension-drop}`).
- `returnBlock_avoidance_example`: explicit Section 6 `Example` for $C_a = [10^a 1]$.

## Source correspondence

Corresponds to `main.tex`, Section 7 (`\label{sec:applications}`,
lines 1029–1153).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2606_17031

/-! ### Finite-word cylinders and cylinder-avoiding sets -/

/-- The cylinder set $[w] = \{x \in X_S : x_i = w_i \text{ for all } i < \ell\}$ defined by a
word `w : Fin l → Bool`. -/
@[expose] def wordCylinder (S : Set ℕ) (l : ℕ) (w : Fin l → Bool) : Set (SGapSpace S) :=
  {x | ∀ i : Fin l, (x : ℕ → Bool) i.1 = w i}

@[simp]
lemma mem_wordCylinder_iff {S : Set ℕ} {l : ℕ} {w : Fin l → Bool} {x : SGapSpace S} :
    x ∈ wordCylinder S l w ↔ ∀ i : Fin l, (x : ℕ → Bool) i.1 = w i := Iff.rfl

theorem isClopen_wordCylinder (S : Set ℕ) (l : ℕ) (w : Fin l → Bool) :
    IsClopen (wordCylinder S l w) := by
  have heq : wordCylinder S l w =
      ⋂ i : Fin l, (fun x : SGapSpace S => (x : ℕ → Bool) i.1) ⁻¹' {w i} := by
    ext x; simp [wordCylinder]
  rw [heq]
  exact isClopen_iInter_of_finite fun i =>
    (isClopen_discrete {w i}).preimage ((continuous_apply i.1).comp continuous_subtype_val)

theorem measurableSet_wordCylinder (S : Set ℕ) (l : ℕ) (w : Fin l → Bool) :
    MeasurableSet (wordCylinder S l w) :=
  (isClopen_wordCylinder S l w).isClosed.measurableSet

/-- The cylinder-avoiding set
$\mathcal{E}_C = \{x \in X_S : \sigma^k x \notin C \text{ for all } k \ge 0\}$. -/
@[expose] def cylinderAvoidingSet (S : Set ℕ) (C : Set (SGapSpace S)) : Set (SGapSpace S) :=
  {x | ∀ k : ℕ, (sGapShift S)^[k] x ∉ C}

@[simp]
lemma mem_cylinderAvoidingSet_iff {S : Set ℕ} {C : Set (SGapSpace S)} {x : SGapSpace S} :
    x ∈ cylinderAvoidingSet S C ↔ ∀ k : ℕ, (sGapShift S)^[k] x ∉ C := Iff.rfl

theorem isClosed_cylinderAvoidingSet (S : Set ℕ) {C : Set (SGapSpace S)} (hC : IsOpen C) :
    IsClosed (cylinderAvoidingSet S C) := by
  have heq : cylinderAvoidingSet S C = ⋂ k : ℕ, ((sGapShift S)^[k]) ⁻¹' Cᶜ := by
    ext x; simp [cylinderAvoidingSet]
  rw [heq]
  exact isClosed_iInter fun k =>
    hC.isClosed_compl.preimage ((continuous_sGapShift S).iterate k)

theorem isCompact_cylinderAvoidingSet (S : Set ℕ) {C : Set (SGapSpace S)} (hC : IsOpen C) :
    IsCompact (cylinderAvoidingSet S C) :=
  (isClosed_cylinderAvoidingSet S hC).isCompact

theorem mapsTo_cylinderAvoidingSet (S : Set ℕ) (C : Set (SGapSpace S)) :
    MapsTo (sGapShift S) (cylinderAvoidingSet S C) (cylinderAvoidingSet S C) := by
  intro x hx k
  rw [← Function.iterate_succ_apply (sGapShift S) k x]
  exact hx (k + 1)

theorem measure_eq_zero_of_cylinderAvoidingSet {S : Set ℕ} {C : Set (SGapSpace S)}
    {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ]
    (hEC : μ (cylinderAvoidingSet S C) = 1) (hC_meas : MeasurableSet C) :
    μ C = 0 := by
  have hsub : cylinderAvoidingSet S C ⊆ Cᶜ := fun x hx => by simpa using hx 0
  have hcompl1 : μ Cᶜ = 1 :=
    le_antisymm prob_le_one (hEC ▸ measure_mono hsub)
  have hsum := prob_add_prob_compl (μ := μ) hC_meas
  rw [hcompl1] at hsum
  have hsum' : μ C + 1 = 0 + 1 := by simpa using hsum
  exact WithTop.add_right_cancel ENNReal.one_ne_top hsum'

/-! ### Hölder regularity of cylinder indicators (`\label{lem:cylinder-holder}`) -/

private lemma abs_sub_indicator_wordCylinder_le {S : Set ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {l : ℕ} (hl : 1 ≤ l) (w : Fin l → Bool)
    (x y : SGapSpace S) :
    |(wordCylinder S l w).indicator (fun _ => (1 : ℝ)) x -
        (wordCylinder S l w).indicator (fun _ => (1 : ℝ)) y| ≤
      (θ ^ (l - 1))⁻¹ * thetaDist θ (x : ℕ → Bool) (y : ℕ → Bool) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [thetaDist_self]
  have hne : (x : ℕ → Bool) ≠ (y : ℕ → Bool) := fun h => hxy (Subtype.ext h)
  by_cases hdiff :
      (wordCylinder S l w).indicator (fun _ => (1 : ℝ)) x =
        (wordCylinder S l w).indicator (fun _ => (1 : ℝ)) y
  · rw [hdiff, sub_self, abs_zero]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hθ.1.le _))
      (thetaDist_nonneg hθ.1.le _ _)
  have hind_le :
      |(wordCylinder S l w).indicator (fun _ => (1 : ℝ)) x -
          (wordCylinder S l w).indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
    by_cases hx : x ∈ wordCylinder S l w <;> by_cases hy : y ∈ wordCylinder S l w <;>
      simp [hx, hy]
  have hcoord : ∃ i : Fin l, (x : ℕ → Bool) i.1 ≠ (y : ℕ → Bool) i.1 := by
    by_contra! hall
    apply hdiff
    have heqv : x ∈ wordCylinder S l w ↔ y ∈ wordCylinder S l w := by
      simp only [mem_wordCylinder_iff]
      constructor
      · intro hx i; rw [← hall i]; exact hx i
      · intro hy i; rw [hall i]; exact hy i
    by_cases hx : x ∈ wordCylinder S l w
    · simp [hx, heqv.mp hx]
    · simp [hx, mt heqv.mpr hx]
  obtain ⟨i, hi⟩ := hcoord
  have hfd_le : PiNat.firstDiff (x : ℕ → Bool) (y : ℕ → Bool) ≤ l - 1 := by
    have h1 : PiNat.firstDiff (x : ℕ → Bool) (y : ℕ → Bool) ≤ i.1 := by
      by_contra! hlt
      exact hi (PiNat.apply_eq_of_lt_firstDiff hlt)
    omega
  have hpow_le : θ ^ (l - 1) ≤ thetaDist θ (x : ℕ → Bool) (y : ℕ → Bool) := by
    rw [thetaDist_eq_of_ne θ hne]
    exact pow_le_pow_of_le_one hθ.1.le hθ.2.le hfd_le
  have hpow_pos : 0 < θ ^ (l - 1) := pow_pos hθ.1 _
  have h1_le : 1 ≤ (θ ^ (l - 1))⁻¹ * thetaDist θ (x : ℕ → Bool) (y : ℕ → Bool) := by
    rw [← inv_mul_cancel₀ hpow_pos.ne']
    exact mul_le_mul_of_nonneg_left hpow_le (inv_nonneg.mpr hpow_pos.le)
  exact hind_le.trans h1_le

/-- **Cylinder indicator Hölder estimate (`\label{lem:cylinder-holder}`)**: for any word
`w : Fin l → Bool` with $l \ge 1$, the indicator $\mathbf{1}_{[w]}$ belongs to $C^\theta(X_S)$
with $\|\mathbf{1}_{[w]}\|_\theta \le 1 + \theta^{-(l-1)}$. -/
theorem isSGapHolder_indicator_wordCylinder {S : Set ℕ} {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {l : ℕ} (hl : 1 ≤ l) (w : Fin l → Bool) :
    IsSGapHolder S θ hθ ((wordCylinder S l w).indicator fun _ => 1) := by
  let _ : MetricSpace (SGapSpace S) := sGapMetricSpace S θ hθ
  rw [isSGapHolder_def, Dynamics.isMetricHolder_def, Dynamics.isMetricHolderOn_def]
  refine ⟨zero_lt_one, le_rfl, ⟨1, ?_⟩, ⟨(θ ^ (l - 1))⁻¹, ?_⟩⟩
  · rintro _ ⟨x, _, rfl⟩
    by_cases hx : x ∈ wordCylinder S l w <;> simp [hx]
  · rintro _ ⟨x, _, y, _, hdist, rfl⟩
    rw [Real.rpow_one, div_le_iff₀ (lt_of_le_of_ne dist_nonneg hdist.symm), sGapMetricSpace_dist]
    exact abs_sub_indicator_wordCylinder_le hθ hl w x y

theorem sGapHolderNorm_indicator_wordCylinder_le {S : Set ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {l : ℕ} (hl : 1 ≤ l) (w : Fin l → Bool) :
    sGapHolderNorm S θ hθ ((wordCylinder S l w).indicator fun _ => 1) ≤
      1 + (θ ^ (l - 1))⁻¹ := by
  let _ : MetricSpace (SGapSpace S) := sGapMetricSpace S θ hθ
  have hsup : sGapSupNorm S ((wordCylinder S l w).indicator fun _ => 1) ≤ 1 := by
    rw [sGapSupNorm_def]
    refine Real.sSup_le ?_ zero_le_one
    rintro _ ⟨x, _, rfl⟩
    by_cases hx : x ∈ wordCylinder S l w <;> simp [hx]
  have hsemi : sGapHolderSeminorm S θ hθ ((wordCylinder S l w).indicator fun _ => 1) ≤
      (θ ^ (l - 1))⁻¹ := by
    rw [sGapHolderSeminorm_def]
    refine Real.sSup_le ?_ (inv_nonneg.mpr (pow_nonneg hθ.1.le _))
    rintro _ ⟨x, _, y, _, hdist, rfl⟩
    rw [Real.rpow_one, div_le_iff₀ (lt_of_le_of_ne dist_nonneg hdist.symm), sGapMetricSpace_dist]
    exact abs_sub_indicator_wordCylinder_le hθ hl w x y
  rw [sGapHolderNorm_eq]
  exact add_le_add hsup hsemi

/-! ### Pressure drop on cylinder-avoiding sets (`\label{prop:cylinder-pressure-drop}`) -/

private lemma kolmogorovSinaiEntropy_map_subtype {X : Type*} [MeasurableSpace X]
    {T : X → X} (hT : Measurable T) {F : Set X} (hF_meas : MeasurableSet F)
    (hmaps : MapsTo T F F) {ν : Measure ↥F} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving (hmaps.restrict T F F) ν ν) :
    kolmogorovSinaiEntropy (hmaps.restrict T F F) ν ≤
      kolmogorovSinaiEntropy T (ν.map Subtype.val) := by
  have hemb : MeasurableEmbedding (Subtype.val : ↥F → X) :=
    MeasurableEmbedding.subtype_coe hF_meas
  have hmp_val : MeasurePreserving (Subtype.val : ↥F → X) ν (ν.map Subtype.val) :=
    ⟨measurable_subtype_coe, rfl⟩
  have hsemiconj : Function.Semiconj (Subtype.val : ↥F → X) (hmaps.restrict T F F) T :=
    fun _ => rfl
  rw [kolmogorovSinaiEntropy_def]
  refine iSup₂_le fun P hP => ?_
  let Qparts : Finset (Set X) :=
    ((P.parts.image (Subtype.val '' ·)) ∪ {Fᶜ}).erase ∅
  have hQdisj : (Qparts : Set (Set X)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    simp only [Qparts, Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Finset.mem_union,
      Finset.mem_image, Finset.mem_singleton, Set.mem_singleton_iff] at hA hB
    rcases hA.1 with ⟨A₀, hA₀, rfl⟩ | rfl
    · rcases hB.1 with ⟨B₀, hB₀, rfl⟩ | rfl
      · have hne : A₀ ≠ B₀ := fun h => hAB (congrArg _ h)
        exact Set.disjoint_image_of_injective Subtype.val_injective (P.disjoint hA₀ hB₀ hne)
      · exact Set.disjoint_left.mpr fun _ ⟨a, _, ha⟩ hx => hx (ha ▸ a.2)
    · rcases hB.1 with ⟨B₀, _, rfl⟩ | rfl
      · exact Set.disjoint_right.mpr fun _ ⟨b, _, hb⟩ hx => hx (hb ▸ b.2)
      · exact absurd rfl hAB
  have hQsup : Qparts.sup id = Set.univ := by
    ext x
    simp only [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion, Finset.mem_coe, Set.mem_univ,
      iff_true]
    by_cases hx : x ∈ F
    · have hmem_univ : (⟨x, hx⟩ : ↥F) ∈ (Set.univ : Set ↥F) := Set.mem_univ _
      rw [← P.sup_parts, Finset.sup_id_set_eq_sUnion, Set.mem_sUnion] at hmem_univ
      obtain ⟨A₀, hA₀, hxA₀⟩ := hmem_univ
      have hne : (Subtype.val '' A₀ : Set X) ≠ ∅ :=
        Set.Nonempty.ne_empty ⟨x, ⟨x, hx⟩, hxA₀, rfl⟩
      refine ⟨Subtype.val '' A₀, ?_, ⟨x, hx⟩, hxA₀, rfl⟩
      simp only [Qparts, Finset.mem_erase, Finset.mem_union, Finset.mem_image,
        Finset.mem_singleton]
      exact ⟨hne, Or.inl ⟨A₀, Finset.mem_coe.mp hA₀, rfl⟩⟩
    · refine ⟨Fᶜ, ?_, hx⟩
      simp only [Qparts, Finset.mem_erase, Finset.mem_union, Finset.mem_singleton, ne_eq]
      exact ⟨Set.Nonempty.ne_empty ⟨x, hx⟩, Or.inr trivial⟩
  let Q : Finpartition (Set.univ : Set X) :=
    Finpartition.ofErase Qparts (Finset.supIndep_iff_pairwiseDisjoint.mpr hQdisj) hQsup
  have hQ_meas : ∀ B ∈ Q.parts, MeasurableSet B := by
    intro B hB
    have hB' : B ∈ Qparts := by
      have hsub : Q.parts ⊆ Qparts := by simpa [Q] using Finset.erase_subset ∅ Qparts
      exact hsub hB
    simp only [Qparts, Finset.mem_erase, Finset.mem_union, Finset.mem_image,
      Finset.mem_singleton] at hB'
    rcases hB'.2 with ⟨A₀, hA₀, rfl⟩ | rfl
    · exact hemb.measurableSet_image.mpr (hP A₀ hA₀)
    · exact hF_meas.compl
  have hP_le : Q.preimage Subtype.val ≤ P := by
    intro A hA
    rw [Finpartition.mem_parts_preimage_iff] at hA
    obtain ⟨hAne, B, hBQ, rfl⟩ := hA
    have hB' : B ∈ Qparts := by
      have hsub : Q.parts ⊆ Qparts := by simpa [Q] using Finset.erase_subset ∅ Qparts
      exact hsub hBQ
    simp only [Qparts, Finset.mem_erase, Finset.mem_union, Finset.mem_image,
      Finset.mem_singleton] at hB'
    rcases hB'.2 with ⟨A₀, hA₀, rfl⟩ | rfl
    · refine ⟨A₀, hA₀, ?_⟩
      rw [Set.preimage_image_eq _ Subtype.val_injective]
    · exfalso
      apply hAne
      ext y; simp
  have hle_dyn : dynamicalPartitionEntropy (hmaps.restrict T F F) ν P ≤
      dynamicalPartitionEntropy (hmaps.restrict T F F) ν (Q.preimage Subtype.val) := by
    have hd_le (n : ℕ) : (Q.preimage Subtype.val).dynamicalRefinement (hmaps.restrict T F F) n ≤
        P.dynamicalRefinement (hmaps.restrict T F F) n := by
      induction n with
      | zero => simp [Finpartition.dynamicalRefinement_zero]
      | succ n ih =>
        rw [Finpartition.dynamicalRefinement_succ, Finpartition.dynamicalRefinement_succ]
        exact inf_le_inf hP_le (Finpartition.preimage_mono ih _)
    have hQpre_meas : ∀ A ∈ (Q.preimage (Subtype.val : ↥F → X)).parts, MeasurableSet A :=
      fun _ hA => Finpartition.measurableSet_of_mem_preimage hQ_meas measurable_subtype_coe hA
    have hT_meas : Measurable (hmaps.restrict T F F) := hν.measurable
    have hbdd : BddBelow ((fun n : ℕ =>
        partitionEntropy ν (P.dynamicalRefinement (hmaps.restrict T F F) n) / (n : ℝ)) ''
        Set.Ici 1) :=
      ⟨0, by
        rintro _ ⟨n, _, rfl⟩
        exact div_nonneg (partitionEntropy_nonneg (μ := ν) _) (Nat.cast_nonneg _)⟩
    rw [dynamicalPartitionEntropy_def, dynamicalPartitionEntropy_def]
    refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨n, hn, rfl⟩
    refine (csInf_le hbdd ⟨n, hn, rfl⟩).trans ?_
    exact div_le_div_of_nonneg_right
      (partitionEntropy_anti (fun _ hA =>
        Finpartition.measurableSet_of_mem_dynamicalRefinement hQpre_meas hT_meas n hA) (hd_le n))
      (Nat.cast_nonneg _)
  have hmp_map : MeasurePreserving T (ν.map Subtype.val) (ν.map Subtype.val) := by
    refine ⟨hT, ?_⟩
    rw [Measure.map_map hT measurable_subtype_coe]
    have hcomp_eq : T ∘ (Subtype.val : ↥F → X) = Subtype.val ∘ hmaps.restrict T F F := rfl
    rw [hcomp_eq, ← Measure.map_map measurable_subtype_coe hν.measurable, hν.map_eq]
  have hsemi_eq := hmp_map.dynamicalPartitionEntropy_semiconj hmp_val hsemiconj hQ_meas
  have h_le_ks : ENNReal.ofReal (dynamicalPartitionEntropy T (ν.map Subtype.val) Q) ≤
      kolmogorovSinaiEntropy T (ν.map Subtype.val) :=
    le_iSup₂ (f := fun P _ => ENNReal.ofReal (dynamicalPartitionEntropy T (ν.map Subtype.val) P))
      Q hQ_meas
  refine (ENNReal.ofReal_le_ofReal (hle_dyn.trans_eq hsemi_eq.symm)).trans h_le_ks

/-- **Cylinder-avoidance defect and pressure drop (`\label{prop:cylinder-pressure-drop}`)**:
under the main hypotheses of Theorem 1.1 (`\label{thm:main}`), there exists a uniform effective
intrinsic ergodicity constant $C_{\mathrm{eff}} > 0$ (satisfying the estimate of Theorem 1.1)
such that for every cylinder $C = [w]$ ($l \ge 1$) with $\mu_\phi(C) > 0$,
$\kappa_C = \mu_\phi(C)^2 / (C_{\mathrm{eff}}^2 \|\mathbf{1}_C\|_\theta^2) > 0$, every
$\sigma$-invariant probability measure $\mu$ on $X_S$ with $\mu(\mathcal{E}_C) = 1$ satisfies
$\Delta_\phi(\mu) \ge \kappa_C$, and hence
$P_{\mathrm{top}}(\mathcal{E}_C, \sigma, \phi) \le P - \kappa_C$. -/
theorem cylinder_pressure_drop {S : Set ℕ} (hS : S.Nonempty)
    {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1}
    {ϕ : SGapSpace S → ℝ} {ψ : ↥S → ℝ}
    (hϕ : IsSGapHolder S θ hθ ϕ)
    (hψ : ∀ y : RenewalSpace S, inducedPotential ϕ y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : ϕ (zeroSeq S) < P) :
    ∃ C_eff > 0,
      (∀ {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ],
        MeasurePreserving (sGapShift S) μ μ →
        ∀ {f : SGapSpace S → ℝ}, IsSGapHolder S θ hθ f →
          |∫ x, f x ∂μ - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)| ≤
            C_eff * sGapHolderNorm S θ hθ f * Real.sqrt (freeEnergyDefect P ϕ μ)) ∧
      ∀ {l : ℕ} (_hl : 1 ≤ l) (w : Fin l → Bool),
        0 < (equilibriumLiftMeasure ψ P hP).real (wordCylinder S l w) →
        let C := wordCylinder S l w
        let κ := ((equilibriumLiftMeasure ψ P hP).real C) ^ 2 /
          (C_eff ^ 2 * (sGapHolderNorm S θ hθ (C.indicator fun _ => 1)) ^ 2)
        0 < κ ∧
        (∀ {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ],
          MeasurePreserving (sGapShift S) μ μ →
          μ (cylinderAvoidingSet S C) = 1 →
          κ ≤ freeEnergyDefect P ϕ μ) ∧
        Dynamics.topologicalPressure (sGapShift S) ϕ (cylinderAvoidingSet S C) ≤
          ((P - κ : ℝ) : EReal) := by
  obtain ⟨C_eff, hC_pos, hest⟩ := effective_intrinsic_ergodicity_estimate hS hϕ hψ hP hsep
  refine ⟨C_eff, hC_pos, @hest, fun {l} hl w hpos => ?_⟩
  intro C κ
  have hC_clopen : IsClopen C := isClopen_wordCylinder S l w
  have hC_meas : MeasurableSet C := hC_clopen.isClosed.measurableSet
  have hind_holder : IsSGapHolder S θ hθ (C.indicator fun _ => 1) :=
    isSGapHolder_indicator_wordCylinder hθ hl w
  have hnorm_pos : 0 < sGapHolderNorm S θ hθ (C.indicator fun _ => 1) := by
    have h1_le : 1 ≤ sGapHolderNorm S θ hθ (C.indicator fun _ => 1) := by
      have hsup : 1 ≤ sGapSupNorm S (C.indicator fun _ => 1) := by
        have hnot_empty : C.Nonempty := by
          by_contra h
          rw [Set.not_nonempty_iff_eq_empty] at h
          have hzero : (equilibriumLiftMeasure ψ P hP).real C = 0 := by rw [h, measureReal_empty]
          linarith
        obtain ⟨x₀, hx₀⟩ := hnot_empty
        have hmem : |(C.indicator (fun _ => (1 : ℝ))) x₀| = 1 := by simp [hx₀]
        calc
          (1 : ℝ) = |(C.indicator (fun _ => (1 : ℝ))) x₀| := hmem.symm
          _ ≤ sGapSupNorm S (C.indicator fun _ => 1) := by
              rw [sGapSupNorm_def]
              have hb : BddAbove ((fun x => |(C.indicator (fun _ => (1 : ℝ))) x|) '' Set.univ) :=
                ⟨1, by rintro _ ⟨x, _, rfl⟩; by_cases hx : x ∈ C <;> simp [hx]⟩
              exact le_csSup hb ⟨x₀, Set.mem_univ _, rfl⟩
      exact hsup.trans (sGapSupNorm_le_holderNorm S θ hθ _)
    linarith
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    positivity
  have hdefect_ge : ∀ {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ],
      MeasurePreserving (sGapShift S) μ μ →
      μ (cylinderAvoidingSet S C) = 1 →
      κ ≤ freeEnergyDefect P ϕ μ := by
    intro μ _ hμ hEC
    have hμC0 : μ C = 0 := measure_eq_zero_of_cylinderAvoidingSet hEC hC_meas
    have hint0 : ∫ x, C.indicator (fun _ => (1 : ℝ)) x ∂μ = 0 := by
      rw [integral_indicator hC_meas, integral_const, smul_eq_mul, Measure.real,
        Measure.restrict_apply_univ, hμC0, ENNReal.toReal_zero, zero_mul]
    have hint_eq : ∫ x, C.indicator (fun _ => (1 : ℝ)) x ∂(equilibriumLiftMeasure ψ P hP) =
        (equilibriumLiftMeasure ψ P hP).real C := by
      rw [integral_indicator hC_meas, integral_const, smul_eq_mul, mul_one, Measure.real,
        Measure.restrict_apply_univ]
      rfl
    have hgap := hest hμ hind_holder
    rw [hint0, hint_eq, zero_sub, abs_neg, abs_of_pos hpos] at hgap
    have hdef_nn := freeEnergyDefect_nonneg_aux hS hϕ hψ hP hsep hμ
    have hden_pos : 0 < C_eff * sGapHolderNorm S θ hθ (C.indicator fun _ => 1) :=
      mul_pos hC_pos hnorm_pos
    have hsqrt_ge : (equilibriumLiftMeasure ψ P hP).real C /
        (C_eff * sGapHolderNorm S θ hθ (C.indicator fun _ => 1)) ≤
        Real.sqrt (freeEnergyDefect P ϕ μ) :=
      (div_le_iff₀' hden_pos).mpr hgap
    have hsq := sq_le_sq' (by linarith [div_nonneg hpos.le hden_pos.le]) hsqrt_ge
    rw [Real.sq_sqrt hdef_nn, div_pow, mul_pow] at hsq
    exact hsq
  refine ⟨hκ_pos, hdefect_ge, ?_⟩
  let EC := cylinderAvoidingSet S C
  have hEC_closed : IsClosed EC := isClosed_cylinderAvoidingSet S hC_clopen.isOpen
  have hEC_comp : IsCompact EC := hEC_closed.isCompact
  have hmaps : MapsTo (sGapShift S) EC EC := mapsTo_cylinderAvoidingSet S C
  have hmaps_ent_lt : Dynamics.coverEntropy (sGapShift S) EC < ⊤ :=
    lt_of_le_of_lt (Dynamics.coverEntropy_monotone (sGapShift S) (Set.subset_univ EC))
      (coverEntropy_sGapShift_lt_top S)
  by_cases hEC_ne : EC.Nonempty
  · let _ : MetricSpace (SGapSpace S) := sGapMetricSpace S θ hθ
    have _ : CompactSpace ↥EC := isCompact_iff_compactSpace.mp hEC_comp
    have _ : Nonempty ↥EC := hEC_ne.to_subtype
    have _ : BorelSpace ↥EC := Subtype.borelSpace (p := (· ∈ EC))
    have hT_cont : Continuous (hmaps.restrict (sGapShift S) EC EC) :=
      (continuous_sGapShift S).restrict hmaps
    have hϕ_cont : Continuous (ϕ ∘ Subtype.val : ↥EC → ℝ) :=
      hϕ.continuous.comp continuous_subtype_val
    have hent_lt : Dynamics.coverEntropy (hmaps.restrict (sGapShift S) EC EC) Set.univ < ⊤ := by
      rw [Dynamics.coverEntropy_restrict hmaps]
      exact hmaps_ent_lt
    have htop_eq : Dynamics.topologicalPressure (hmaps.restrict (sGapShift S) EC EC)
        (ϕ ∘ Subtype.val) Set.univ =
        Dynamics.topologicalPressure (sGapShift S) ϕ EC :=
      Dynamics.topologicalPressure_restrict hmaps ϕ
    have hne_bot : Dynamics.topologicalPressure (sGapShift S) ϕ EC ≠ ⊥ :=
      Dynamics.topologicalPressure_ne_bot_of_mapsTo hEC_ne hmaps
        (fun x _ => abs_le_sGapSupNorm hϕ x)
    have hne_top : Dynamics.topologicalPressure (sGapShift S) ϕ EC ≠ ⊤ :=
      Dynamics.topologicalPressure_ne_top_of_coverEntropy_lt_top hmaps
        hmaps_ent_lt (fun x _ => abs_le_sGapSupNorm hϕ x)
    rw [← htop_eq]
    have hle_real :
        (Dynamics.topologicalPressure (hmaps.restrict (sGapShift S) EC EC)
          (ϕ ∘ Subtype.val) Set.univ).toReal ≤ P - κ := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨ν, hν_prob, hν_mp, hν_fe⟩ :=
        Dynamics.exists_measurePreserving_freeEnergy_ge_sub hT_cont hϕ_cont hent_lt hε
      let μ : Measure (SGapSpace S) := ν.map Subtype.val
      have _ : IsProbabilityMeasure μ :=
        ⟨by rw [Measure.map_apply measurable_subtype_coe .univ]; simp⟩
      have hμ_mp : MeasurePreserving (sGapShift S) μ μ := by
        refine ⟨measurable_sGapShift S, ?_⟩
        rw [Measure.map_map (measurable_sGapShift S) measurable_subtype_coe]
        have hcomp_eq : sGapShift S ∘ (Subtype.val : ↥EC → SGapSpace S) =
            Subtype.val ∘ hmaps.restrict (sGapShift S) EC EC := rfl
        rw [hcomp_eq, ← Measure.map_map measurable_subtype_coe hν_mp.measurable, hν_mp.map_eq]
      have hμ_EC : μ EC = 1 := by
        rw [Measure.map_apply measurable_subtype_coe hEC_closed.measurableSet]
        have hpre : (Subtype.val : ↥EC → SGapSpace S) ⁻¹' EC = Set.univ := by
          ext y; simp
        rw [hpre, measure_univ]
      have hks_le := kolmogorovSinaiEntropy_map_subtype (measurable_sGapShift S)
        hEC_closed.measurableSet hmaps hν_mp
      have hks_fin : kolmogorovSinaiEntropy (sGapShift S) μ ≠ ⊤ :=
        (kolmogorovSinaiEntropy_sGapShift_lt_top hμ_mp).ne
      have hks_toReal : (kolmogorovSinaiEntropy (hmaps.restrict (sGapShift S) EC EC) ν).toReal ≤
          (kolmogorovSinaiEntropy (sGapShift S) μ).toReal :=
        ENNReal.toReal_mono hks_fin hks_le
      have hint_eq : ∫ y : ↥EC, (ϕ ∘ Subtype.val) y ∂ν = ∫ x, ϕ x ∂μ :=
        (integral_map measurable_subtype_coe.aemeasurable
          hϕ.continuous.measurable.aestronglyMeasurable).symm
      have hdef := hdefect_ge hμ_mp hμ_EC
      rw [freeEnergyDefect_def] at hdef
      linarith
    have hcoe : Dynamics.topologicalPressure (hmaps.restrict (sGapShift S) EC EC)
        (ϕ ∘ Subtype.val) Set.univ =
        ((Dynamics.topologicalPressure (hmaps.restrict (sGapShift S) EC EC)
          (ϕ ∘ Subtype.val) Set.univ).toReal : EReal) :=
      (EReal.coe_toReal (htop_eq.symm ▸ hne_top) (htop_eq.symm ▸ hne_bot)).symm
    rw [hcoe, EReal.coe_le_coe_iff]
    exact hle_real
  · rw [Set.not_nonempty_iff_eq_empty] at hEC_ne
    change Dynamics.topologicalPressure (sGapShift S) ϕ EC ≤ ((P - κ : ℝ) : EReal)
    rw [hEC_ne, Dynamics.topologicalPressure_empty]
    exact bot_le

/-- **Entropy drop for cylinder-avoiding sets (`\eqref{eq:entropy-drop}`)**: in the zero-potential
case $\phi = 0$ with $h_{\mathrm{top}}(X_S) > 0$, there is a uniform effective constant
$C_{\mathrm{eff}} > 0$ (witnessing Theorem 1.1 for $\phi = 0$) such that for every cylinder
$C = [w]$ ($l \ge 1$) with $\mu_0(C) > 0$,
$h_{\mathrm{top}}(\mathcal{E}_C) \le h_{\mathrm{top}}(X_S) - \kappa_C$. -/
theorem cylinder_entropy_drop {S : Set ℕ} (hS : S.Nonempty)
    {θ P : ℝ} {hθ : θ ∈ Set.Ioo (0 : ℝ) 1} {ψ : ↥S → ℝ}
    (hψ : ∀ y : RenewalSpace S, inducedPotential (fun _ : SGapSpace S => (0 : ℝ)) y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - P * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : 0 < P) :
    (P : EReal) = Dynamics.coverEntropy (sGapShift S) Set.univ ∧
      ∃ C_eff > 0,
        (∀ {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ],
          MeasurePreserving (sGapShift S) μ μ →
          ∀ {f : SGapSpace S → ℝ}, IsSGapHolder S θ hθ f →
            |∫ x, f x ∂μ - ∫ x, f x ∂(equilibriumLiftMeasure ψ P hP)| ≤
              C_eff * sGapHolderNorm S θ hθ f *
                Real.sqrt (freeEnergyDefect P (fun _ : SGapSpace S => (0 : ℝ)) μ)) ∧
        ∀ {l : ℕ} (_hl : 1 ≤ l) (w : Fin l → Bool),
          0 < (equilibriumLiftMeasure ψ P hP).real (wordCylinder S l w) →
          let C := wordCylinder S l w
          let κ := ((equilibriumLiftMeasure ψ P hP).real C) ^ 2 /
            (C_eff ^ 2 * (sGapHolderNorm S θ hθ (C.indicator fun _ => 1)) ^ 2)
          0 < κ ∧
          Dynamics.coverEntropy (sGapShift S) (cylinderAvoidingSet S C) ≤
            ((P - κ : ℝ) : EReal) := by
  let ϕ0 : SGapSpace S → ℝ := fun _ => 0
  have hϕ0 : IsSGapHolder S θ hθ ϕ0 := by
    let _ : MetricSpace (SGapSpace S) := sGapMetricSpace S θ hθ
    rw [isSGapHolder_def, Dynamics.isMetricHolder_def, Dynamics.isMetricHolderOn_def]
    exact ⟨zero_lt_one, le_rfl, ⟨0, by rintro _ ⟨_, _, rfl⟩; simp [ϕ0]⟩,
      ⟨0, by rintro _ ⟨_, _, _, _, _, rfl⟩; simp [ϕ0]⟩⟩
  obtain ⟨C_eff, hC_pos, hest, hdrop⟩ := cylinder_pressure_drop hS hϕ0 hψ hP hsep
  have hpress_univ := topologicalPressure_eq_renewal_solution hS hϕ0 hψ hP hsep
  have hzero_univ : Dynamics.topologicalPressure (sGapShift S) ϕ0 Set.univ =
      Dynamics.coverEntropy (sGapShift S) Set.univ :=
    Dynamics.topologicalPressure_zero (sGapShift S) Set.univ
  refine ⟨by rw [← hzero_univ, hpress_univ], C_eff, hC_pos, @hest, fun {l} hl w hpos => ?_⟩
  obtain ⟨hκ_pos, _, hpress_drop⟩ := hdrop hl w hpos
  have hzero_ec : Dynamics.topologicalPressure (sGapShift S) ϕ0
      (cylinderAvoidingSet S (wordCylinder S l w)) =
      Dynamics.coverEntropy (sGapShift S) (cylinderAvoidingSet S (wordCylinder S l w)) :=
    Dynamics.topologicalPressure_zero (sGapShift S) (cylinderAvoidingSet S (wordCylinder S l w))
  exact ⟨hκ_pos, hzero_ec ▸ hpress_drop⟩

/-! ### Cylinder-covering entropy and Hausdorff dimension (`\label{lem:entropy-dimension}`) -/

/-- Cylinder-covering entropy $h_{\mathrm{cyl}}(Z) = \limsup_{n\to\infty} \frac{1}{n} \log N_n(Z)$,
where $N_n(Z)$ is the number of length-$n$ words realized in $Z \subset X_S$ (which equals the
minimal number of length-$n$ cylinders covering $Z$). -/
@[expose] def cylinderCoverEntropy (S : Set ℕ) (Z : Set (SGapSpace S)) : EReal :=
  ExpGrowth.expGrowthSup fun n => ((Dynamics.oneSidedWordSet (Subtype.val '' Z) n).ncard : ℝ≥0∞)

lemma cylinderCoverEntropy_def (S : Set ℕ) (Z : Set (SGapSpace S)) :
    cylinderCoverEntropy S Z =
      ExpGrowth.expGrowthSup fun n =>
        ((Dynamics.oneSidedWordSet (Subtype.val '' Z) n).ncard : ℝ≥0∞) := rfl

/-- On any subset $Z \subseteq X_S$, the cylinder-covering entropy agrees with the topological
cover entropy $h_{\mathrm{top}}(Z)$. -/
theorem cylinderCoverEntropy_eq_coverEntropy {S : Set ℕ} {Z : Set (SGapSpace S)} :
    cylinderCoverEntropy S Z = Dynamics.coverEntropy (sGapShift S) Z := by
  have hsemiconj : Function.Semiconj (Subtype.val : SGapSpace S → ℕ → Bool)
      (sGapShift S) (Dynamics.oneSidedShift (A := Bool)) := fun x => by
    rw [Dynamics.oneSidedShift_eq_fullShift, coe_sGapShift]
  have hcomap : Dynamics.coverEntropy (Dynamics.oneSidedShift (A := Bool)) (Subtype.val '' Z) =
      Dynamics.coverEntropy (sGapShift S) Z :=
    Dynamics.coverEntropy_image_of_comap (Pi.uniformSpace _) hsemiconj Z
  rw [← hcomap, cylinderCoverEntropy_def]
  exact (Dynamics.coverEntropy_oneSidedShift_eq_expGrowthSup (Subtype.val '' Z)).symm

/-- **Symbolic entropy–dimension inequality (`\label{lem:entropy-dimension}`)**: for every
$Z \subseteq X_S$ (with the $\theta$-metric $d_\theta$),
$$\dim_H(Z, d_\theta) \le \frac{h_{\mathrm{cyl}}(Z)}{-\log\theta}.$$ -/
theorem hausdorffDim_le_cylinderCoverEntropy_div {S : Set ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (Z : Set (SGapSpace S)) :
    let _ : MetricSpace (SGapSpace S) := sGapMetricSpace S θ hθ
    dimH Z ≤ ENNReal.ofReal ((cylinderCoverEntropy S Z).toReal / (-Real.log θ)) := by
  let _ : MetricSpace (SGapSpace S) := sGapMetricSpace S θ hθ
  have hneg_log_pos : 0 < -Real.log θ := neg_pos.mpr (Real.log_neg hθ.1 hθ.2)
  by_cases hZ_empty : Z = ∅
  · subst hZ_empty
    simp [dimH_empty]
  have hZ_ne : Z.Nonempty := Set.nonempty_iff_ne_empty.mpr hZ_empty
  have hcard_pos : ∀ n : ℕ, 1 ≤ (Dynamics.oneSidedWordSet (Subtype.val '' Z) n).ncard := by
    intro n
    obtain ⟨x₀, hx₀⟩ := hZ_ne
    let w : Fin n → Bool := fun i => (x₀ : ℕ → Bool) i.1
    have hw : w ∈ Dynamics.oneSidedWordSet (Subtype.val '' Z) n :=
      ⟨x₀, ⟨x₀, hx₀, rfl⟩, fun _ => rfl⟩
    exact Set.ncard_pos (Set.toFinite _) |>.mpr ⟨w, hw⟩
  have hcyl_nn : 0 ≤ cylinderCoverEntropy S Z := by
    rw [cylinderCoverEntropy_def, ← ExpGrowth.expGrowthSup_const (b := (1 : ℝ≥0∞)) one_ne_zero
      ENNReal.one_ne_top]
    exact ExpGrowth.expGrowthSup_monotone fun n => by
      exact_mod_cast hcard_pos n
  have hcyl_le_log2 : cylinderCoverEntropy S Z ≤ (Real.log 2 : EReal) := by
    rw [cylinderCoverEntropy_eq_coverEntropy]
    have h1 := Dynamics.coverEntropy_monotone (sGapShift S) (Set.subset_univ Z)
    have hsemiconj : Function.Semiconj (Subtype.val : SGapSpace S → ℕ → Bool)
        (sGapShift S) (Dynamics.oneSidedShift (A := Bool)) := fun x => by
      rw [Dynamics.oneSidedShift_eq_fullShift, coe_sGapShift]
    have heq : Dynamics.coverEntropy (sGapShift S) Set.univ =
        Dynamics.coverEntropy (Dynamics.oneSidedShift (A := Bool)) (sGapSet S) := by
      have h := Dynamics.coverEntropy_image_of_comap (Pi.uniformSpace _) hsemiconj Set.univ
      simpa [coe_sGapSubshift] using h.symm
    have h2 := Dynamics.coverEntropy_oneSidedShift_le_log_card (sGapSet S)
    rw [Fintype.card_bool] at h2
    have hlog2 : ENNReal.log 2 = (Real.log 2 : EReal) := by
      rw [← ENNReal.ofReal_ofNat 2, ENNReal.log_ofReal_of_pos zero_lt_two]
    exact (h1.trans_eq heq).trans (h2.trans_eq hlog2)
  have hcyl_real_nn : 0 ≤ (cylinderCoverEntropy S Z).toReal :=
    EReal.toReal_nonneg hcyl_nn
  refine dimH_le fun s hs_top => ?_
  by_contra hlt
  push Not at hlt
  have hlt_real : (cylinderCoverEntropy S Z).toReal / (-Real.log θ) < (s : ℝ) := by
    have hnn : 0 ≤ (cylinderCoverEntropy S Z).toReal / (-Real.log θ) :=
      div_nonneg hcyl_real_nn hneg_log_pos.le
    by_contra hle
    push Not at hle
    have hle_real : (s : ℝ) ≤ (cylinderCoverEntropy S Z).toReal / (-Real.log θ) := hle
    have hcoe_le : (s : ℝ≥0∞) ≤
        ENNReal.ofReal ((cylinderCoverEntropy S Z).toReal / (-Real.log θ)) := by
      calc
        (s : ℝ≥0∞) = ENNReal.ofReal (s : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
        _ ≤ ENNReal.ofReal ((cylinderCoverEntropy S Z).toReal / (-Real.log θ)) :=
          ENNReal.ofReal_le_ofReal hle_real
    exact absurd hcoe_le (not_le_of_gt hlt)
  have hs_pos : 0 < (s : ℝ) := lt_of_le_of_lt (div_nonneg hcyl_real_nn hneg_log_pos.le) hlt_real
  have hcyl_lt_slog : (cylinderCoverEntropy S Z).toReal < (s : ℝ) * (-Real.log θ) :=
    (div_lt_iff₀ hneg_log_pos).mp hlt_real
  let η : ℝ := ((s : ℝ) * (-Real.log θ) - (cylinderCoverEntropy S Z).toReal) / 2
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  have hcyl_ne_bot : cylinderCoverEntropy S Z ≠ ⊥ := by
    intro hbot; rw [hbot] at hcyl_nn; exact absurd hcyl_nn (by decide)
  have hcyl_ne_top : cylinderCoverEntropy S Z ≠ ⊤ :=
    ne_top_of_lt (hcyl_le_log2.trans_lt (EReal.coe_lt_top (Real.log 2)))
  have hcyl_lt_coe :
      cylinderCoverEntropy S Z < (((cylinderCoverEntropy S Z).toReal + η : ℝ) : EReal) := by
    calc
      cylinderCoverEntropy S Z = ((cylinderCoverEntropy S Z).toReal : EReal) :=
        (EReal.coe_toReal hcyl_ne_top hcyl_ne_bot).symm
      _ < (((cylinderCoverEntropy S Z).toReal + η : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.mpr (by linarith)
  have hev_card := ExpGrowth.eventually_le_exp hcyl_lt_coe
  have : ∀ n : ℕ, Fintype ↥(Dynamics.oneSidedWordSet (Subtype.val '' Z) n) := by
    classical
    exact fun n => Subtype.fintype _
  let t : (n : ℕ) → ↥(Dynamics.oneSidedWordSet (Subtype.val '' Z) n) → Set (SGapSpace S) :=
    fun n w => wordCylinder S n w.1
  have hd_cov : ∀ n : ℕ, Z ⊆ ⋃ w : ↥(Dynamics.oneSidedWordSet (Subtype.val '' Z) n), t n w := by
    intro n x hx
    let w : Fin n → Bool := fun i => (x : ℕ → Bool) i.1
    have hw : w ∈ Dynamics.oneSidedWordSet (Subtype.val '' Z) n :=
      ⟨x, ⟨x, hx, rfl⟩, fun _ => rfl⟩
    exact Set.mem_iUnion.mpr ⟨⟨w, hw⟩, fun _ => rfl⟩
  have hdiam_le : ∀ (n : ℕ) (w : ↥(Dynamics.oneSidedWordSet (Subtype.val '' Z) n)),
      Metric.ediam (t n w) ≤ ENNReal.ofReal (θ ^ n) := by
    intro n w
    refine Metric.ediam_le_of_forall_dist_le fun x hx y hy => ?_
    rw [sGapMetricSpace_dist, ← mem_cylinder_iff_thetaDist_le hθ, PiNat.mem_cylinder_iff]
    intro i hi
    exact (hx ⟨i, hi⟩).trans (hy ⟨i, hi⟩).symm
  have hr_tendsto : Tendsto (fun n : ℕ => ENNReal.ofReal (θ ^ n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2)
  have hmeas_le := Measure.hausdorffMeasure_le_liminf_sum (s : ℝ) Z
    (fun n => ENNReal.ofReal (θ ^ n)) hr_tendsto t
    (Eventually.of_forall hdiam_le) (Eventually.of_forall hd_cov)
  let c : ℝ := (cylinderCoverEntropy S Z).toReal + η + (s : ℝ) * Real.log θ
  have hc_neg : c < 0 := by dsimp only [c, η]; linarith
  have hev_sum : ∀ᶠ n : ℕ in atTop,
      (∑ w : ↥(Dynamics.oneSidedWordSet (Subtype.val '' Z) n),
        Metric.ediam (t n w) ^ (s : ℝ)) ≤
      ENNReal.ofReal (Real.exp (c * (n : ℝ))) := by
    filter_upwards [hev_card] with n hn
    have hterm_le : ∀ w : ↥(Dynamics.oneSidedWordSet (Subtype.val '' Z) n),
        Metric.ediam (t n w) ^ (s : ℝ) ≤ ENNReal.ofReal ((θ ^ n) ^ (s : ℝ)) := by
      intro w
      rw [← ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hθ.1.le n) hs_pos.le]
      exact ENNReal.rpow_le_rpow (hdiam_le n w) hs_pos.le
    calc
      ∑ w : ↥(Dynamics.oneSidedWordSet (Subtype.val '' Z) n),
          Metric.ediam (t n w) ^ (s : ℝ)
        ≤ ∑ _ : ↥(Dynamics.oneSidedWordSet (Subtype.val '' Z) n),
            ENNReal.ofReal ((θ ^ n) ^ (s : ℝ)) := Finset.sum_le_sum fun w _ => hterm_le w
      _ = ((Dynamics.oneSidedWordSet (Subtype.val '' Z) n).ncard : ℝ≥0∞) *
            ENNReal.ofReal ((θ ^ n) ^ (s : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
            Nat.card_coe_set_eq, nsmul_eq_mul]
      _ ≤ ((((cylinderCoverEntropy S Z).toReal + η : ℝ) : EReal) * (n : EReal)).exp *
            ENNReal.ofReal ((θ ^ n) ^ (s : ℝ)) :=
          mul_le_mul_of_nonneg_right hn (zero_le)
      _ = ENNReal.ofReal (Real.exp (((cylinderCoverEntropy S Z).toReal + η) * (n : ℝ))) *
            ENNReal.ofReal (Real.exp (((s : ℝ) * Real.log θ) * (n : ℝ))) := by
          rw [← EReal.coe_natCast (n := n), ← EReal.coe_mul, EReal.exp_coe]
          congr 2
          rw [← Real.rpow_natCast θ n, ← Real.rpow_mul hθ.1.le, Real.rpow_def_of_pos hθ.1]
          ring_nf
      _ = ENNReal.ofReal (Real.exp (c * (n : ℝ))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; dsimp only [c]; ring
  have hlim_0 : liminf (fun n => ∑ w : ↥(Dynamics.oneSidedWordSet (Subtype.val '' Z) n),
      Metric.ediam (t n w) ^ (s : ℝ)) atTop = 0 := by
    refine le_antisymm ?_ bot_le
    have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (c * (n : ℝ)))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      exact Real.tendsto_exp_atBot.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hc_neg))
    exact (liminf_le_liminf hev_sum).trans_eq htend.liminf_eq
  rw [hlim_0, le_zero_iff] at hmeas_le
  rw [hmeas_le] at hs_top
  exact absurd hs_top ENNReal.zero_ne_top

/-! ### Hausdorff dimension drop and return-block example (`\label{cor:dimension-drop}`) -/

/-- **Hausdorff dimension drop for cylinder-avoiding sets (`\label{cor:dimension-drop}`)**:
under $\phi = 0$ and $h_{\mathrm{top}}(X_S) > 0$, there is a uniform effective constant
$C_{\mathrm{eff}} > 0$ (witnessing Theorem 1.1 for $\phi = 0$) such that for every cylinder
$C = [w]$ ($l \ge 1$) with $\mu_0(C) > 0$ and
$\widehat{\kappa}_C = \min\{\kappa_C, \tfrac{1}{2} h_{\mathrm{top}}(X_S)\}$, we have
$\widehat{\kappa}_C > 0$ and
$$\dim_H(\mathcal{E}_C, d_\theta) \le \frac{h_{\mathrm{top}}(X_S) - \widehat{\kappa}_C}{-\log\theta}
  < \frac{h_{\mathrm{top}}(X_S)}{-\log\theta}.$$ -/
theorem cylinder_dimension_drop {S : Set ℕ} (hS : S.Nonempty)
    {θ h_top : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {ψ : ↥S → ℝ}
    (hψ : ∀ y : RenewalSpace S, inducedPotential (fun _ : SGapSpace S => (0 : ℝ)) y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - h_top * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : 0 < h_top) :
    let _ : MetricSpace (SGapSpace S) := sGapMetricSpace S θ hθ
    ∃ C_eff > 0,
      (∀ {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ],
        MeasurePreserving (sGapShift S) μ μ →
        ∀ {f : SGapSpace S → ℝ}, IsSGapHolder S θ hθ f →
          |∫ x, f x ∂μ - ∫ x, f x ∂(equilibriumLiftMeasure ψ h_top hP)| ≤
            C_eff * sGapHolderNorm S θ hθ f *
              Real.sqrt (freeEnergyDefect h_top (fun _ : SGapSpace S => (0 : ℝ)) μ)) ∧
      ∀ {l : ℕ} (_hl : 1 ≤ l) (w : Fin l → Bool),
        0 < (equilibriumLiftMeasure ψ h_top hP).real (wordCylinder S l w) →
        let C := wordCylinder S l w
        let κ := ((equilibriumLiftMeasure ψ h_top hP).real C) ^ 2 /
          (C_eff ^ 2 * (sGapHolderNorm S θ hθ (C.indicator fun _ => 1)) ^ 2)
        let κ_hat := min κ (h_top / 2)
        0 < κ_hat ∧
        dimH (cylinderAvoidingSet S C) ≤ ENNReal.ofReal ((h_top - κ_hat) / (-Real.log θ)) ∧
        ENNReal.ofReal ((h_top - κ_hat) / (-Real.log θ)) <
          ENNReal.ofReal (h_top / (-Real.log θ)) := by
  let _ : MetricSpace (SGapSpace S) := sGapMetricSpace S θ hθ
  obtain ⟨_, C_eff, hC_pos, hest, hdrop⟩ := cylinder_entropy_drop hS hψ hP hsep
  refine ⟨C_eff, hC_pos, @hest, fun {l} hl w hpos => ?_⟩
  intro C κ κ_hat
  obtain ⟨hκ_pos, hent_drop⟩ := hdrop hl w hpos
  have hκ_hat_pos : 0 < κ_hat := lt_min hκ_pos (half_pos hsep)
  have hneg_log_pos : 0 < -Real.log θ := neg_pos.mpr (Real.log_neg hθ.1 hθ.2)
  have hsub_nn : 0 ≤ h_top - κ_hat := by
    have h1 : κ_hat ≤ h_top / 2 := min_le_right _ _
    linarith
  have hdim_bound : dimH (cylinderAvoidingSet S C) ≤
      ENNReal.ofReal ((h_top - κ_hat) / (-Real.log θ)) := by
    by_cases hEC_empty : cylinderAvoidingSet S C = ∅
    · rw [hEC_empty, dimH_empty]
      exact bot_le
    · have hEC_ne : (cylinderAvoidingSet S C).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hEC_empty
      have hcyl_le :
          cylinderCoverEntropy S (cylinderAvoidingSet S C) ≤ ((h_top - κ_hat : ℝ) : EReal) := by
        rw [cylinderCoverEntropy_eq_coverEntropy]
        refine hent_drop.trans ?_
        rw [EReal.coe_le_coe_iff]
        exact sub_le_sub_left (min_le_left κ (h_top / 2)) h_top
      have hcyl_ne_bot : cylinderCoverEntropy S (cylinderAvoidingSet S C) ≠ ⊥ := by
        have hcard_pos : ∀ n : ℕ,
            1 ≤ (Dynamics.oneSidedWordSet (Subtype.val '' cylinderAvoidingSet S C) n).ncard :=
          fun n => by
            obtain ⟨x₀, hx₀⟩ := hEC_ne
            exact Set.ncard_pos (Set.toFinite _) |>.mpr
              ⟨fun i => (x₀ : ℕ → Bool) i.1, x₀, ⟨x₀, hx₀, rfl⟩, fun _ => rfl⟩
        have hnn : 0 ≤ cylinderCoverEntropy S (cylinderAvoidingSet S C) := by
          rw [cylinderCoverEntropy_def, ← ExpGrowth.expGrowthSup_const (b := (1 : ℝ≥0∞)) one_ne_zero
            ENNReal.one_ne_top]
          exact ExpGrowth.expGrowthSup_monotone fun n => by exact_mod_cast hcard_pos n
        intro hbot; rw [hbot] at hnn; exact absurd hnn (by decide)
      have hcyl_ne_top : cylinderCoverEntropy S (cylinderAvoidingSet S C) ≠ ⊤ :=
        ne_top_of_lt (hcyl_le.trans_lt (EReal.coe_lt_top _))
      have hcyl_real_le : (cylinderCoverEntropy S (cylinderAvoidingSet S C)).toReal ≤
          h_top - κ_hat := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hcyl_ne_top hcyl_ne_bot]
        exact hcyl_le
      have hdiv_le : (cylinderCoverEntropy S (cylinderAvoidingSet S C)).toReal / (-Real.log θ) ≤
          (h_top - κ_hat) / (-Real.log θ) :=
        div_le_div_of_nonneg_right hcyl_real_le hneg_log_pos.le
      exact (hausdorffDim_le_cylinderCoverEntropy_div hθ (cylinderAvoidingSet S C)).trans
        (ENNReal.ofReal_le_ofReal hdiv_le)
  have hstrict : ENNReal.ofReal ((h_top - κ_hat) / (-Real.log θ)) <
      ENNReal.ofReal (h_top / (-Real.log θ)) :=
    ENNReal.ofReal_lt_ofReal_iff (div_pos hsep hneg_log_pos) |>.mpr
      (div_lt_div_of_pos_right (by linarith) hneg_log_pos)
  exact ⟨hκ_hat_pos, hdim_bound, hstrict⟩

/-- **Section 6 Example**: under $\phi = 0$ and $h = h_{\mathrm{top}}(X_S) > 0$, there is a uniform
effective constant $C_{\mathrm{eff}} > 0$ (witnessing Theorem 1.1 for $\phi = 0$) such that for
every $a \in S$ and return-block cylinder $C_a = [10^a 1]$ of length $a + 2$,
$\mu_0(C_a) = \mu_0([1]) e^{-h(a+1)}$, $\|\mathbf{1}_{C_a}\|_\theta \le 1 + \theta^{-(a+1)}$, and
$\mathcal{E}_{C_a}$ has entropy at most $h - \widehat{\kappa}_{C_a}$ where
$\widehat{\kappa}_{C_a} =
\min\{h/2, \mu_0([1])^2 e^{-2h(a+1)} / (C_{\mathrm{eff}}^2 (1 + \theta^{-(a+1)})^2)\}$. -/
theorem returnBlock_avoidance_example {S : Set ℕ} (hS : S.Nonempty)
    {θ h_top : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {ψ : ↥S → ℝ}
    (hψ : ∀ y : RenewalSpace S, inducedPotential (fun _ : SGapSpace S => (0 : ℝ)) y = ψ (y 0))
    (hP : HasSum (fun n : ↥S => Real.exp (ψ n - h_top * ((n : ℕ) + 1 : ℝ))) 1)
    (hsep : 0 < h_top) :
    ∃ C_eff > 0,
      (∀ {μ : Measure (SGapSpace S)} [IsProbabilityMeasure μ],
        MeasurePreserving (sGapShift S) μ μ →
        ∀ {f : SGapSpace S → ℝ}, IsSGapHolder S θ hθ f →
          |∫ x, f x ∂μ - ∫ x, f x ∂(equilibriumLiftMeasure ψ h_top hP)| ≤
            C_eff * sGapHolderNorm S θ hθ f *
              Real.sqrt (freeEnergyDefect h_top (fun _ : SGapSpace S => (0 : ℝ)) μ)) ∧
      ∀ a : ↥S,
        let w : Fin ((a : ℕ) + 2) → Bool := fun i =>
          if i.1 = 0 ∨ i.1 = (a : ℕ) + 1 then true else false
        wordCylinder S ((a : ℕ) + 2) w = returnBlockCylinder S (a : ℕ) ∧
        (equilibriumLiftMeasure ψ h_top hP).real (returnBlockCylinder S (a : ℕ)) =
          (equilibriumLiftMeasure ψ h_top hP).real (cylinderOne S) *
            Real.exp (-h_top * ((a : ℕ) + 1 : ℝ)) ∧
        sGapHolderNorm S θ hθ ((returnBlockCylinder S (a : ℕ)).indicator fun _ => 1) ≤
          1 + (θ ^ ((a : ℕ) + 1))⁻¹ ∧
        let κ_hat := min (h_top / 2)
          (((equilibriumLiftMeasure ψ h_top hP).real (cylinderOne S)) ^ 2 *
            Real.exp (-2 * h_top * ((a : ℕ) + 1 : ℝ)) /
            (C_eff ^ 2 * (1 + (θ ^ ((a : ℕ) + 1))⁻¹) ^ 2))
        0 < κ_hat ∧
        Dynamics.coverEntropy (sGapShift S)
            (cylinderAvoidingSet S (returnBlockCylinder S (a : ℕ))) ≤
          ((h_top - κ_hat : ℝ) : EReal) := by
  let ϕ0 : SGapSpace S → ℝ := fun _ => 0
  have hϕ0 : IsSGapHolder S θ hθ ϕ0 := by
    let _ : MetricSpace (SGapSpace S) := sGapMetricSpace S θ hθ
    rw [isSGapHolder_def, Dynamics.isMetricHolder_def, Dynamics.isMetricHolderOn_def]
    exact ⟨zero_lt_one, le_rfl, ⟨0, by rintro _ ⟨_, _, rfl⟩; simp [ϕ0]⟩,
      ⟨0, by rintro _ ⟨_, _, _, _, _, rfl⟩; simp [ϕ0]⟩⟩
  have hψ0 : ∀ n : ↥S, ψ n = 0 := fun n => by
    let y : RenewalSpace S := fun _ => n
    have hy : y 0 = n := rfl
    have := hψ y
    rw [inducedPotential_def, hy] at this
    simpa [returnSum_def, ϕ0] using this.symm
  obtain ⟨_, C_eff, hC_pos, hest, hdrop⟩ := cylinder_entropy_drop hS hψ hP hsep
  refine ⟨C_eff, hC_pos, @hest, fun a => ?_⟩
  intro w
  have hwc_eq : wordCylinder S ((a : ℕ) + 2) w = returnBlockCylinder S (a : ℕ) := by
    ext x
    simp only [mem_wordCylinder_iff, mem_returnBlockCylinder_iff]
    constructor
    · intro hx
      have h0 : (x : ℕ → Bool) 0 = true := by simpa [w] using hx ⟨0, by omega⟩
      have hl : (x : ℕ → Bool) ((a : ℕ) + 1) = true := by
        simpa [w] using hx ⟨(a : ℕ) + 1, by omega⟩
      refine ⟨h0, fun j hj0 hj1 => ?_, hl⟩
      have hjne0 : j ≠ 0 := Nat.ne_of_gt hj0
      have hjnel : j ≠ (a : ℕ) + 1 := Nat.ne_of_lt hj1
      have hval := hx ⟨j, by omega⟩
      dsimp only [w] at hval
      rwa [ite_eq_right (not_or.mpr ⟨hjne0, hjnel⟩)] at hval
    · rintro ⟨hx0, hxmid, hxlast⟩ ⟨i, hi⟩
      dsimp only [w]
      by_cases hi0 : i = 0
      · subst hi0; simp [hx0]
      · by_cases hil : i = (a : ℕ) + 1
        · subst hil; simp [hxlast]
        · have hij0 : 0 < i := Nat.pos_of_ne_zero hi0
          have hij1 : i < (a : ℕ) + 1 := by omega
          rw [ite_eq_right (not_or.mpr ⟨hi0, hil⟩)]
          exact hxmid i hij0 hij1
  have hbw : (equilibriumLiftMeasure ψ h_top hP).real (returnBlockCylinder S (a : ℕ)) =
      (equilibriumLiftMeasure ψ h_top hP).real (cylinderOne S) *
        Real.exp (-h_top * ((a : ℕ) + 1 : ℝ)) := by
    have h1 := (equilibrium_block_weights hS hϕ0 hψ hP hsep).1 a
    rw [hψ0 a, zero_sub, ← neg_mul] at h1
    exact h1
  have hnorm_le :
      sGapHolderNorm S θ hθ ((returnBlockCylinder S (a : ℕ)).indicator fun _ => 1) ≤
        1 + (θ ^ ((a : ℕ) + 1))⁻¹ := by
    rw [← hwc_eq]
    simpa using sGapHolderNorm_indicator_wordCylinder_le hθ (by omega) w
  have hcyl_pos : 0 < (equilibriumLiftMeasure ψ h_top hP).real (cylinderOne S) := by
    have hm_pos : 0 < meanReturnTime ψ h_top hP :=
      lt_of_lt_of_le zero_lt_one (one_le_meanReturnTime hϕ0 hψ hP hsep)
    rw [Measure.real, equilibriumLiftMeasure_cylinderOne ψ h_top hP, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hm_pos.le]
    exact inv_pos.mpr hm_pos
  have hCa_pos :
      0 < (equilibriumLiftMeasure ψ h_top hP).real (wordCylinder S ((a : ℕ) + 2) w) := by
    rw [hwc_eq, hbw]
    exact mul_pos hcyl_pos (Real.exp_pos _)
  obtain ⟨hκ_pos, hent_drop⟩ := hdrop (by omega) w hCa_pos
  refine ⟨hwc_eq, hbw, hnorm_le, ?_⟩
  intro κ_hat
  have hden_term_pos : 0 < C_eff ^ 2 * (1 + (θ ^ ((a : ℕ) + 1))⁻¹) ^ 2 := by
    have h1θ : 0 < 1 + (θ ^ ((a : ℕ) + 1))⁻¹ :=
      add_pos zero_lt_one (inv_pos.mpr (pow_pos hθ.1 _))
    exact mul_pos (sq_pos_of_pos hC_pos) (sq_pos_of_pos h1θ)
  have hκ_hat_pos : 0 < κ_hat := by
    dsimp only [κ_hat]
    exact lt_min (half_pos hsep) (div_pos (mul_pos (sq_pos_of_pos hcyl_pos) (Real.exp_pos _))
      hden_term_pos)
  have hnorm_pos :
      0 < sGapHolderNorm S θ hθ ((wordCylinder S ((a : ℕ) + 2) w).indicator fun _ => 1) := by
    have hsup1 : 1 ≤ sGapSupNorm S ((wordCylinder S ((a : ℕ) + 2) w).indicator fun _ => 1) := by
      have hne : (wordCylinder S ((a : ℕ) + 2) w).Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        have hz :
            (equilibriumLiftMeasure ψ h_top hP).real (wordCylinder S ((a : ℕ) + 2) w) = 0 := by
          rw [h, measureReal_empty]
        linarith
      obtain ⟨x₀, hx₀⟩ := hne
      have hb : BddAbove ((fun x =>
          |((wordCylinder S ((a : ℕ) + 2) w).indicator (fun _ => (1 : ℝ))) x|) '' Set.univ) :=
        ⟨1, by rintro _ ⟨x, _, rfl⟩; by_cases hx : x ∈ wordCylinder S ((a : ℕ) + 2) w <;> simp [hx]⟩
      have hmem :
          |((wordCylinder S ((a : ℕ) + 2) w).indicator (fun _ => (1 : ℝ))) x₀| = 1 := by
        simp [hx₀]
      calc (1 : ℝ) = _ := hmem.symm
        _ ≤ _ := le_csSup hb ⟨x₀, Set.mem_univ _, rfl⟩
    exact lt_of_lt_of_le zero_lt_one (hsup1.trans (sGapSupNorm_le_holderNorm S θ hθ _))
  have hκ_le : κ_hat ≤
      ((equilibriumLiftMeasure ψ h_top hP).real (wordCylinder S ((a : ℕ) + 2) w)) ^ 2 /
        (C_eff ^ 2 *
          (sGapHolderNorm S θ hθ ((wordCylinder S ((a : ℕ) + 2) w).indicator fun _ => 1)) ^ 2) := by
    refine (min_le_right _ _).trans ?_
    have hnum_eq : ((equilibriumLiftMeasure ψ h_top hP).real (wordCylinder S ((a : ℕ) + 2) w)) ^ 2 =
        ((equilibriumLiftMeasure ψ h_top hP).real (cylinderOne S)) ^ 2 *
          Real.exp (-2 * h_top * ((a : ℕ) + 1 : ℝ)) := by
      rw [hwc_eq, hbw, mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    rw [hnum_eq]
    have hden_le : C_eff ^ 2 *
        (sGapHolderNorm S θ hθ ((wordCylinder S ((a : ℕ) + 2) w).indicator fun _ => 1)) ^ 2 ≤
        C_eff ^ 2 * (1 + (θ ^ ((a : ℕ) + 1))⁻¹) ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact pow_le_pow_left₀ hnorm_pos.le (hwc_eq ▸ hnorm_le) 2
    have hden_pos : 0 < C_eff ^ 2 *
        (sGapHolderNorm S θ hθ ((wordCylinder S ((a : ℕ) + 2) w).indicator fun _ => 1)) ^ 2 :=
      mul_pos (sq_pos_of_pos hC_pos) (sq_pos_of_pos hnorm_pos)
    exact div_le_div_of_nonneg_left
      (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hden_pos hden_le
  refine ⟨hκ_hat_pos, ?_⟩
  rw [← hwc_eq]
  refine hent_drop.trans ?_
  rw [EReal.coe_le_coe_iff]
  have hle_diff : h_top -
      ((equilibriumLiftMeasure ψ h_top hP).real (wordCylinder S ((a : ℕ) + 2) w)) ^ 2 /
        (C_eff ^ 2 *
          (sGapHolderNorm S θ hθ ((wordCylinder S ((a : ℕ) + 2) w).indicator fun _ => 1)) ^ 2) ≤
      h_top - κ_hat :=
    sub_le_sub_left hκ_le h_top
  exact hle_diff

end Papers.arxiv_2606_17031

end
