module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arantha Ranu, "Failure of the Gibbs
   inequality for continuous potentials", arXiv:2601.19058, https://arxiv.org/abs/2601.19058.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HyperbolicMarkovCoding.AxiomADiffeo
public import Papers.arxiv_2601_19058.SubshiftEntropy

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShannonMcMillan

/-!
# Very Weak Gibbs Inequality, Weak Ergodic Theorems, and Almost-Everywhere Validity

This module formalizes Definition 1.1, Theorems 2.3–2.4 (`\label{wb}`, `\label{wsmb}`), and
Theorem 1.1 (`\label{thm1}`) of Arantha Ranu, *Failure of the Gibbs inequality for continuous
potentials* (`arXiv:2601.19058`), at full shift-space and ergodic generality:

1. **Very weak Gibbs inequality on shift spaces (Definition 1.1, lines 68–73)**:
   `SatisfiesVeryWeakGibbs` for arbitrary shift spaces `Λ : Subshift A G` (`G = ℤ` or `G = ℕ`),
   together with the full-shift characterization `satisfiesVeryWeakGibbs_top_iff`.
2. **Weak Birkhoff Theorem (`\label{wb}`, lines 226–239)**: `weak_birkhoff_ergodic` for any
   integrable observable $f \in L^1(\eta)$ on an ergodic probability-preserving system.
3. **Weak Shannon–McMillan–Breiman Theorem (`\label{wsmb}`, lines 240–247)**:
   `weak_shannon_mcmillan_breiman` for any ergodic probability-preserving system equipped with a
   measurable finite partition, together with subshift specializations
   `weak_shannon_mcmillan_breiman_subshift`, `weak_shannon_mcmillan_breiman_oneSided`, and
   `weak_shannon_mcmillan_breiman_fullShift`.
4. **Theorem 1.1 (`\label{thm1}`, lines 75–78 & 1130–1187)**: `ae_satisfiesVeryWeakGibbs` (for
   arbitrary two-sided subshifts `Λ : Subshift A ℤ`), `ae_satisfiesVeryWeakGibbs_oneSided` (for
   arbitrary one-sided subshifts `Λ : Subshift A ℕ`) over any finite discrete alphabet `A`, and
   `ae_satisfiesVeryWeakGibbs_fullShift`.

## Main declarations

- `Papers.arxiv_2601_19058.SatisfiesVeryWeakGibbs`,
- `Papers.arxiv_2601_19058.satisfiesVeryWeakGibbs_top_iff`,
- `Papers.arxiv_2601_19058.weak_birkhoff_ergodic`,
- `Papers.arxiv_2601_19058.weak_shannon_mcmillan_breiman`,
- `Papers.arxiv_2601_19058.weak_shannon_mcmillan_breiman_subshift`,
- `Papers.arxiv_2601_19058.weak_shannon_mcmillan_breiman_oneSided`,
- `Papers.arxiv_2601_19058.ae_satisfiesVeryWeakGibbs`,
- `Papers.arxiv_2601_19058.ae_satisfiesVeryWeakGibbs_oneSided`,
- `Papers.arxiv_2601_19058.ae_satisfiesVeryWeakGibbs_fullShift`.

## Source correspondence

Corresponds to Section 1 (Definition 1.1, Theorem `\label{thm1}`), Section 2 (Theorems
`\label{wb}`, `\label{wsmb}`), and Section 6 (`\label{a.e.}`) of
`main.tex`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set SymbolicDynamics.FullShift
open scoped ENNReal Topology Uniformity

namespace Papers.arxiv_2601_19058

/-! ### 1. Definition 1.1: Very Weak Gibbs Inequality on Shift Spaces -/

/-- **Definition 1.1 (lines 68–73)**: On a shift space $(\Lambda, \sigma)$
($\Lambda : \mathrm{Subshift}\, A\, G$ with unit shift
$\sigma = \Lambda.\mathrm{restrictShift}\, 1$), a potential $\psi : \Lambda \to \mathbb{R}$ with
pressure $P(\psi)$ satisfies the *very weak Gibbs inequality* with respect to $\eta$ at
$z \in \Lambda$ if for every $\varepsilon > 0$ there exists $C(z, \varepsilon) > 0$ such that for
all $n \in \mathbb{N}$,
$$\frac{1}{C(z,\varepsilon) e^{n\varepsilon}} <
  \frac{\eta([z_0 \dots z_{n-1}]_\Lambda)}{e^{-n P(\psi) + S_n\psi(z)}} <
  C(z,\varepsilon) e^{n\varepsilon}.$$ -/
def SatisfiesVeryWeakGibbs {A G : Type*} [UniformSpace A] [MeasurableSpace A]
    [AddMonoidWithOne G] (Λ : Subshift A G) (ψ : Λ → ℝ) (η : Measure Λ) (z : Λ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    1 / (C * Real.exp ((n : ℝ) * ε)) <
      η.real (subshiftPrefixCyl Λ n z) /
        Real.exp (-(n : ℝ) *
            (Dynamics.topologicalPressure (Λ.restrictShift 1) ψ Set.univ).toReal +
          birkhoffSum (Λ.restrictShift 1) ψ n z) ∧
    η.real (subshiftPrefixCyl Λ n z) /
        Real.exp (-(n : ℝ) *
            (Dynamics.topologicalPressure (Λ.restrictShift 1) ψ Set.univ).toReal +
          birkhoffSum (Λ.restrictShift 1) ψ n z) <
      C * Real.exp ((n : ℝ) * ε)

/-- Specialization of `SatisfiesVeryWeakGibbs` on `(⊤ : Subshift Bool ℤ)` to `FullShiftSpace`. -/
theorem satisfiesVeryWeakGibbs_top_iff (ψ : FullShiftSpace → ℝ) (η : Measure FullShiftSpace)
    (z : FullShiftSpace) :
    SatisfiesVeryWeakGibbs (⊤ : Subshift Bool ℤ) (ψ ∘ Subtype.val)
        (η.map topFullShiftMeasurableEquiv.symm) ⟨z, trivial⟩ ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        1 / (C * Real.exp ((n : ℝ) * ε)) <
          η.real (wordCyl (prefixWord n z)) /
            Real.exp (-(n : ℝ) *
                (Dynamics.topologicalPressure fullShiftMap ψ Set.univ).toReal +
              birkhoffSum fullShiftMap ψ n z) ∧
        η.real (wordCyl (prefixWord n z)) /
            Real.exp (-(n : ℝ) *
                (Dynamics.topologicalPressure fullShiftMap ψ Set.univ).toReal +
              birkhoffSum fullShiftMap ψ n z) <
          C * Real.exp ((n : ℝ) * ε) := by
  unfold SatisfiesVeryWeakGibbs
  simp only [topologicalPressure_top_subshift_eq, birkhoffSum_top_subshift_eq,
    measureReal_subshiftPrefixCyl_top_eq]

/-! ### 2. Weak Birkhoff Theorem (`\label{wb}`) -/

private lemma measure_eq_one_of_ae_mem {Ω : Type*} [MeasurableSpace Ω] {η : Measure Ω}
    [IsProbabilityMeasure η] {S : Set Ω} (hae : ∀ᵐ x ∂η, x ∈ S) : η S = 1 := by
  have hcompl : η Sᶜ = 0 := ae_iff.mp hae
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = η Set.univ := measure_univ.symm
    _ = η (S ∪ Sᶜ) := by rw [Set.union_compl_self]
    _ ≤ η S + η Sᶜ := measure_union_le _ _
    _ = η S := by rw [hcompl, add_zero]

/-- **Theorem 2.3 (`\label{wb}`, Weak Birkhoff Theorem)**: For an ergodic measure-preserving
transformation $T$ of a probability space $(\Omega, \eta)$, an integrable observable
$f \in L^1(\eta)$, $\varepsilon > 0$, and $\delta > 0$, for all sufficiently large $n$,
$$\eta\left(\left\{x : \left|\frac{1}{n}\sum_{i=0}^{n-1} f(T^i x) - \int f\,d\eta\right| <
\varepsilon\right\}\right) > 1 - \delta.$$ -/
theorem weak_birkhoff_ergodic {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Ω} {η : Measure Ω}
    [IsProbabilityMeasure η] (herg : Ergodic T η) {f : Ω → ℝ} (hf : Integrable f η)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N,
      ENNReal.ofReal (1 - δ) <
        η {x : Ω | |birkhoffAverage ℝ T f n x - ∫ y, f y ∂η| < ε} := by
  let E : ℕ → Set Ω := fun N ↦
    ⋂ n ≥ N, {x : Ω | |birkhoffAverage ℝ T f n x - ∫ y, f y ∂η| < ε}
  have hE_mono : Monotone E := fun N₁ N₂ hN x hx ↦
    Set.mem_iInter₂.mpr fun n hn ↦ Set.mem_iInter₂.mp hx n (hN.trans hn)
  have hae : ∀ᵐ x ∂η, x ∈ ⋃ N : ℕ, E N := by
    filter_upwards [herg.ae_tendsto_birkhoffAverage_integral hf] with x hx
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx ε hε
    exact Set.mem_iUnion.mpr ⟨N, Set.mem_iInter₂.mpr fun n hn ↦ by
      simpa [Real.dist_eq] using hN n hn⟩
  have hE_union : η (⋃ N : ℕ, E N) = 1 := measure_eq_one_of_ae_mem hae
  have hlim : Tendsto (fun N ↦ η (E N)) atTop (𝓝 1) := by
    rw [← hE_union]
    exact tendsto_measure_iUnion_atTop hE_mono
  have hlt1 : ENNReal.ofReal (1 - δ) < 1 := ENNReal.ofReal_lt_one.mpr (by linarith)
  obtain ⟨N, hN⟩ := ((tendsto_order.mp hlim).1 (ENNReal.ofReal (1 - δ)) hlt1).exists
  refine ⟨N, fun n hn ↦ hN.trans_le (measure_mono fun x hx ↦ ?_)⟩
  exact Set.mem_iInter₂.mp hx n hn

/-! ### 3. Weak Shannon–McMillan–Breiman Theorem (`\label{wsmb}`) -/

/-- **Theorem 2.4 (`\label{wsmb}`, Weak Shannon–McMillan–Breiman Theorem)**: For any ergodic
probability-preserving system $(\Omega, T, \eta)$, measurable finite partition $P$ of $\Omega$,
$\varepsilon > 0$, and $\delta > 0$, for all sufficiently large $n$, the collection of refined
atoms $C \in P_n$ satisfying
$\eta(C) \in [e^{-n(h_\eta(T, P)+\varepsilon)}, e^{-n(h_\eta(T, P)-\varepsilon)}]$ has total
measure strictly exceeding $1 - \delta$. -/
theorem weak_shannon_mcmillan_breiman {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Ω}
    {η : Measure Ω} [IsProbabilityMeasure η] (herg : Ergodic T η)
    {P : Finpartition (Set.univ : Set Ω)} (hP : ∀ C ∈ P.parts, MeasurableSet C)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N,
      1 - δ <
        ∑ C ∈ (P.dynamicalRefinement T n).parts with
          η.real C ∈ Set.Icc
            (Real.exp (-(n : ℝ) * (dynamicalPartitionEntropy T η P + ε)))
            (Real.exp (-(n : ℝ) * (dynamicalPartitionEntropy T η P - ε))),
          η.real C := by
  classical
  let h := dynamicalPartitionEntropy T η P
  let goodParts (n : ℕ) : Finset (Set Ω) :=
    (P.dynamicalRefinement T n).parts.filter fun C ↦
      η.real C ∈ Set.Icc (Real.exp (-(n : ℝ) * (h + ε))) (Real.exp (-(n : ℝ) * (h - ε)))
  let G (n : ℕ) : Set Ω := ⋃ C ∈ goodParts n, C
  let E (N : ℕ) : Set Ω := ⋂ n ≥ N, G n
  have hE_mono : Monotone E := fun N₁ N₂ hN x hx ↦
    Set.mem_iInter₂.mpr fun n hn ↦ Set.mem_iInter₂.mp hx n (hN.trans hn)
  let nullAtoms : Set Ω :=
    ⋃ n : ℕ, ⋃ C ∈ (P.dynamicalRefinement T n).parts.filter (fun C ↦ η C = 0), C
  have hnull : η nullAtoms = 0 :=
    measure_iUnion_null fun n ↦
      (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun C hC ↦
        (Finset.mem_filter.mp hC).2
  have hae_not_null : ∀ᵐ x ∂η, x ∉ nullAtoms := by
    rw [ae_iff]; simpa using hnull
  have hae : ∀ᵐ x ∂η, x ∈ ⋃ N : ℕ, E N := by
    filter_upwards [hae_not_null, herg.ae_tendsto_infoFun_dynamicalRefinement_div hP]
      with x hx_nn hx
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hx ε hε
    refine Set.mem_iUnion.mpr ⟨max N₀ 1, Set.mem_iInter₂.mpr fun n hn ↦ ?_⟩
    have hn0 := hN₀ n (le_trans (le_max_left _ _) hn)
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsup : (⋃ C ∈ (P.dynamicalRefinement T n).parts, C) = Set.univ := by
      simpa [sup_id_set_eq_sUnion] using (P.dynamicalRefinement T n).sup_parts
    obtain ⟨C, hC_mem, hxC⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
    have hC_ne0 : η C ≠ 0 := fun h0 ↦
      hx_nn (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr
        ⟨C, Finset.mem_filter.mpr ⟨hC_mem, h0⟩, hxC⟩⟩)
    have hpos_meas : 0 < η.real C := ENNReal.toReal_pos hC_ne0 (measure_ne_top η _)
    rw [infoFun_apply_of_mem η hC_mem hxC, Real.dist_eq, abs_lt] at hn0
    have hlin : (-Real.log (η.real C) - (n : ℝ) * h) / (n : ℝ) =
        (1 / (n : ℝ)) * -Real.log (η.real C) - h := by
      field_simp [hn_pos.ne']
    have hmul1 : -(n : ℝ) * ε < -Real.log (η.real C) - (n : ℝ) * h := by
      have := (lt_div_iff₀' hn_pos).mp (hlin.symm ▸ hn0.1)
      linarith
    have hmul2 : -Real.log (η.real C) - (n : ℝ) * h < (n : ℝ) * ε := by
      have := (div_lt_iff₀' hn_pos).mp (hlin.symm ▸ hn0.2)
      linarith
    refine Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨hC_mem, ?_, ?_⟩, hxC⟩
    · rw [← Real.log_le_log_iff (Real.exp_pos _) hpos_meas, Real.log_exp]
      linarith
    · rw [← Real.log_le_log_iff hpos_meas (Real.exp_pos _), Real.log_exp]
      linarith
  have hE_union : η (⋃ N : ℕ, E N) = 1 := measure_eq_one_of_ae_mem hae
  have hlim : Tendsto (fun N ↦ η (E N)) atTop (𝓝 1) := by
    rw [← hE_union]
    exact tendsto_measure_iUnion_atTop hE_mono
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le : δ' ≤ 1 / 2 := min_le_right _ _
  have hlt1 : ENNReal.ofReal (1 - δ') < 1 := ENNReal.ofReal_lt_one.mpr (by linarith)
  obtain ⟨N, hN⟩ := ((tendsto_order.mp hlim).1 (ENNReal.ofReal (1 - δ')) hlt1).exists
  refine ⟨N, fun n hn ↦ ?_⟩
  have hGn_gt : ENNReal.ofReal (1 - δ') < η (G n) :=
    hN.trans_le (measure_mono fun x hx ↦ Set.mem_iInter₂.mp hx n hn)
  have hGn_real : 1 - δ' < η.real (G n) := by
    rw [Measure.real]
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top η _)).mp hGn_gt
  have hsum_eq : η.real (G n) = ∑ C ∈ goodParts n, η.real C :=
    measureReal_biUnion_finset
      (fun C₁ h₁ C₂ h₂ hne ↦ (P.dynamicalRefinement T n).disjoint
        (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne)
      (fun C hC ↦ P.measurableSet_of_mem_dynamicalRefinement hP herg.measurable n
        (Finset.mem_filter.mp hC).1)
  have hδ_le : 1 - δ ≤ 1 - δ' := by linarith [min_le_left δ (1 / 2)]
  linarith

private lemma weak_shannon_mcmillan_breiman_of_generator {A G : Type*} [TopologicalSpace A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [Finite A] [AddCommMonoidWithOne G]
    (Λ : Subshift A G) {η : Measure Λ} [IsProbabilityMeasure η]
    (herg : Ergodic (Λ.restrictShift 1) η)
    (hgen : kolmogorovSinaiEntropy (Λ.restrictShift 1) η =
      ENNReal.ofReal (dynamicalPartitionEntropy (Λ.restrictShift 1) η (subshiftZeroPartition Λ)))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N,
      ENNReal.ofReal (1 - δ) <
        η {z : Λ |
          η.real (subshiftPrefixCyl Λ n z) ∈
            Set.Icc
              (Real.exp (-(n : ℝ) *
                ((kolmogorovSinaiEntropy (Λ.restrictShift 1) η).toReal + ε)))
              (Real.exp (-(n : ℝ) *
                ((kolmogorovSinaiEntropy (Λ.restrictShift 1) η).toReal - ε)))} := by
  classical
  have hh_eq : dynamicalPartitionEntropy (Λ.restrictShift 1) η (subshiftZeroPartition Λ) =
      (kolmogorovSinaiEntropy (Λ.restrictShift 1) η).toReal := by
    rw [hgen, ENNReal.toReal_ofReal (dynamicalPartitionEntropy_nonneg _ _)]
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le : δ' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨N, hN⟩ := weak_shannon_mcmillan_breiman herg
    (fun _ ↦ measurableSet_of_mem_subshiftZeroPartition) hε hδ'_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsum := hN n hn
  rw [hh_eq] at hsum
  let h := (kolmogorovSinaiEntropy (Λ.restrictShift 1) η).toReal
  let dynP := (subshiftZeroPartition Λ).dynamicalRefinement (Λ.restrictShift 1) n
  let goodParts : Finset (Set Λ) :=
    dynP.parts.filter fun C ↦
      η.real C ∈ Set.Icc (Real.exp (-(n : ℝ) * (h + ε))) (Real.exp (-(n : ℝ) * (h - ε)))
  have hset_eq : (⋃ C ∈ goodParts, C) =
      {z : Λ | η.real (subshiftPrefixCyl Λ n z) ∈
        Set.Icc (Real.exp (-(n : ℝ) * (h + ε))) (Real.exp (-(n : ℝ) * (h - ε)))} := by
    ext z
    simp only [goodParts, dynP, Set.mem_iUnion, Finset.mem_filter, Set.mem_ofPred_eq]
    refine ⟨?_, fun hz ↦ ⟨subshiftPrefixCyl Λ n z,
      ⟨subshiftPrefixCyl_mem_dynamicalRefinement Λ n z, hz⟩, mem_subshiftPrefixCyl_self Λ n z⟩⟩
    rintro ⟨C, ⟨hC_part, hC_icc⟩, hzC⟩
    have hEq : C = subshiftPrefixCyl Λ n z := by_contra fun hne ↦
      Set.disjoint_left.mp (dynP.disjoint hC_part
        (subshiftPrefixCyl_mem_dynamicalRefinement Λ n z) hne) hzC
        (mem_subshiftPrefixCyl_self Λ n z)
    rwa [← hEq]
  have hreal_eq : η.real (⋃ C ∈ goodParts, C) = ∑ C ∈ goodParts, η.real C :=
    measureReal_biUnion_finset
      (fun C₁ h₁ C₂ h₂ hne ↦ dynP.disjoint
        (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne)
      (fun C hC ↦ Finpartition.measurableSet_of_mem_dynamicalRefinement
        (fun _ ↦ measurableSet_of_mem_subshiftZeroPartition)
        (measurable_subshiftRestrictShift Λ 1) n (Finset.mem_filter.mp hC).1)
  rw [← hset_eq]
  have hlt_real : 1 - δ' < η.real (⋃ C ∈ goodParts, C) := by rwa [hreal_eq]
  have hle_ofReal : ENNReal.ofReal (1 - δ) ≤ ENNReal.ofReal (1 - δ') :=
    ENNReal.ofReal_le_ofReal (by linarith [min_le_left δ (1 / 2)])
  exact hle_ofReal.trans_lt
    ((ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top η _)).mpr hlt_real)

/-- **Weak Shannon–McMillan–Breiman Theorem on two-sided subshifts**: For any two-sided subshift
$\Lambda \subseteq A^{\mathbb{Z}}$ over a finite discrete-measurable alphabet $A$ and ergodic
shift-invariant probability measure $\eta$ on $\Lambda$, the $n$-cylinders satisfy
$\eta([z_0 \dots z_{n-1}]_\Lambda) \in [e^{-n(h_\eta+\varepsilon)}, e^{-n(h_\eta-\varepsilon)}]$
with $\eta$-probability exceeding $1 - \delta$ for all sufficiently large $n$. -/
theorem weak_shannon_mcmillan_breiman_subshift {A : Type*} [TopologicalSpace A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [Finite A]
    (Λ : Subshift A ℤ) {η : Measure Λ} [IsProbabilityMeasure η]
    (herg : Ergodic (Λ.restrictShift 1) η) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N,
      ENNReal.ofReal (1 - δ) <
        η {z : Λ |
          η.real (subshiftPrefixCyl Λ n z) ∈
            Set.Icc
              (Real.exp (-(n : ℝ) *
                ((kolmogorovSinaiEntropy (Λ.restrictShift 1) η).toReal + ε)))
              (Real.exp (-(n : ℝ) *
                ((kolmogorovSinaiEntropy (Λ.restrictShift 1) η).toReal - ε)))} :=
  weak_shannon_mcmillan_breiman_of_generator Λ herg
    (kolmogorovSinaiEntropy_subshiftZ_eq_dynamicalPartitionEntropy Λ herg.toMeasurePreserving)
    hε hδ

/-- **Weak Shannon–McMillan–Breiman Theorem on one-sided subshifts**: One-sided counterpart of
`weak_shannon_mcmillan_breiman_subshift` for any $\Lambda \subseteq A^{\mathbb{N}}$ over a finite
discrete-measurable alphabet $A$. -/
theorem weak_shannon_mcmillan_breiman_oneSided {A : Type*} [TopologicalSpace A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [Finite A]
    (Λ : Subshift A ℕ) {η : Measure Λ} [IsProbabilityMeasure η]
    (herg : Ergodic (Λ.restrictShift 1) η) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N,
      ENNReal.ofReal (1 - δ) <
        η {z : Λ |
          η.real (subshiftPrefixCyl Λ n z) ∈
            Set.Icc
              (Real.exp (-(n : ℝ) *
                ((kolmogorovSinaiEntropy (Λ.restrictShift 1) η).toReal + ε)))
              (Real.exp (-(n : ℝ) *
                ((kolmogorovSinaiEntropy (Λ.restrictShift 1) η).toReal - ε)))} :=
  weak_shannon_mcmillan_breiman_of_generator Λ herg
    (kolmogorovSinaiEntropy_subshiftNat_eq_dynamicalPartitionEntropy Λ herg.toMeasurePreserving)
    hε hδ

private lemma isProbabilityMeasure_map_topFullShift (η : Measure FullShiftSpace)
    [IsProbabilityMeasure η] :
    IsProbabilityMeasure (η.map topFullShiftMeasurableEquiv.symm) :=
  { measure_univ := by
      rw [Measure.map_apply topFullShiftMeasurableEquiv.symm.measurable .univ,
        Set.preimage_univ, measure_univ] }

private lemma measurePreserving_topFullShift (η : Measure FullShiftSpace) :
    MeasurePreserving topFullShiftMeasurableEquiv
      (η.map topFullShiftMeasurableEquiv.symm) η :=
  ⟨topFullShiftMeasurableEquiv.measurable, by
    rw [Measure.map_map topFullShiftMeasurableEquiv.measurable
      topFullShiftMeasurableEquiv.symm.measurable]
    simp⟩

private lemma ergodic_topSubshift_of_fullShift {η : Measure FullShiftSpace}
    [IsProbabilityMeasure η] (herg : Ergodic fullShiftMap η) :
    Ergodic ((⊤ : Subshift Bool ℤ).restrictShift 1)
      (η.map topFullShiftMeasurableEquiv.symm) := by
  let e := topFullShiftMeasurableEquiv
  have _ : IsProbabilityMeasure (η.map e.symm) := isProbabilityMeasure_map_topFullShift η
  have he : MeasurePreserving e (η.map e.symm) η := measurePreserving_topFullShift η
  have hsemi : Function.Semiconj e ((⊤ : Subshift Bool ℤ).restrictShift 1) fullShiftMap :=
    semiconj_subtype_val_topFullShift
  have hmp' : MeasurePreserving ((⊤ : Subshift Bool ℤ).restrictShift 1)
      (η.map e.symm) (η.map e.symm) := by
    refine ⟨measurable_subshiftRestrictShift _ 1, Measure.ext fun t ht ↦ ?_⟩
    rw [Measure.map_apply (measurable_subshiftRestrictShift _ 1) ht]
    have hpre : (⊤ : Subshift Bool ℤ).restrictShift 1 ⁻¹' t =
        e ⁻¹' (fullShiftMap ⁻¹' (e.symm ⁻¹' t)) := by
      ext z; simp only [Set.mem_preimage]; rw [← hsemi z, e.symm_apply_apply]
    have ht' : MeasurableSet (e.symm ⁻¹' t) := ht.preimage e.symm.measurable
    rw [hpre, he.measure_preimage (ht'.preimage herg.measurable).nullMeasurableSet,
      herg.measure_preimage ht'.nullMeasurableSet, ← he.measure_preimage ht'.nullMeasurableSet]
    exact rfl
  refine Ergodic.of_preimage_eq hmp' fun s hs hinv ↦ ?_
  have ht_meas : MeasurableSet (e.symm ⁻¹' s) := hs.preimage e.symm.measurable
  have ht_inv : fullShiftMap ⁻¹' (e.symm ⁻¹' s) = e.symm ⁻¹' s := by
    ext z
    simp only [Set.mem_preimage]
    have h1 : e.symm (fullShiftMap z) = (⊤ : Subshift Bool ℤ).restrictShift 1 (e.symm z) := by
      apply e.injective
      rw [e.apply_symm_apply, hsemi, e.apply_symm_apply]
    rw [h1]
    change (e.symm z ∈ (⊤ : Subshift Bool ℤ).restrictShift 1 ⁻¹' s) ↔ e.symm z ∈ s
    rw [hinv]
  have hconst := herg.aeconst_set ht_meas.nullMeasurableSet
    (Filter.Eventually.of_forall fun z ↦ by rw [ht_inv])
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ] at hconst ⊢
  rw [Measure.map_apply e.symm.measurable hs, Measure.map_apply e.symm.measurable hs.compl]
  exact hconst

private lemma kolmogorovSinaiEntropy_topSubshift_eq {η : Measure FullShiftSpace}
    [IsProbabilityMeasure η] (herg : Ergodic fullShiftMap η) :
    kolmogorovSinaiEntropy ((⊤ : Subshift Bool ℤ).restrictShift 1)
        (η.map topFullShiftMeasurableEquiv.symm) =
      kolmogorovSinaiEntropy fullShiftMap η :=
  (ergodic_topSubshift_of_fullShift herg).toMeasurePreserving.kolmogorovSinaiEntropy_congr_equiv
    herg.toMeasurePreserving (measurePreserving_topFullShift η) semiconj_subtype_val_topFullShift

/-- Specialization of `weak_shannon_mcmillan_breiman_subshift` to the binary full shift
`FullShiftSpace`. -/
theorem weak_shannon_mcmillan_breiman_fullShift {η : Measure FullShiftSpace}
    [IsProbabilityMeasure η] (herg : Ergodic fullShiftMap η)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N,
      ENNReal.ofReal (1 - δ) <
        η {z : FullShiftSpace |
          η.real (wordCyl (prefixWord n z)) ∈
            Set.Icc
              (Real.exp (-(n : ℝ) *
                ((kolmogorovSinaiEntropy fullShiftMap η).toReal + ε)))
              (Real.exp (-(n : ℝ) *
                ((kolmogorovSinaiEntropy fullShiftMap η).toReal - ε)))} := by
  let η' : Measure (⊤ : Subshift Bool ℤ) := η.map topFullShiftMeasurableEquiv.symm
  have _ : IsProbabilityMeasure η' := isProbabilityMeasure_map_topFullShift η
  obtain ⟨N, hN⟩ := weak_shannon_mcmillan_breiman_subshift (⊤ : Subshift Bool ℤ)
    (ergodic_topSubshift_of_fullShift herg) hε hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  rw [kolmogorovSinaiEntropy_topSubshift_eq herg] at h1
  let dynP := (subshiftZeroPartition (⊤ : Subshift Bool ℤ)).dynamicalRefinement
    ((⊤ : Subshift Bool ℤ).restrictShift 1) n
  have hfn : Measurable fun z : (⊤ : Subshift Bool ℤ) ↦
      η'.real (subshiftPrefixCyl (⊤ : Subshift Bool ℤ) n z) := by
    have heq_fn : (fun z : (⊤ : Subshift Bool ℤ) ↦
        η'.real (subshiftPrefixCyl (⊤ : Subshift Bool ℤ) n z)) =
        fun z ↦ ∑ C ∈ dynP.parts, C.indicator (fun _ ↦ η'.real C) z := by
      ext z
      rw [Finset.sum_eq_single (subshiftPrefixCyl (⊤ : Subshift Bool ℤ) n z)]
      · rw [Set.indicator_of_mem (mem_subshiftPrefixCyl_self _ n z)]
      · intro C hC hne
        exact (Set.indicator_of_notMem (Set.disjoint_left.mp
          (dynP.disjoint (subshiftPrefixCyl_mem_dynamicalRefinement _ n z) hC hne.symm)
          (mem_subshiftPrefixCyl_self _ n z)) _)
      · intro hnot
        exact False.elim (hnot (subshiftPrefixCyl_mem_dynamicalRefinement _ n z))
    rw [heq_fn]
    exact Finset.measurable_sum _ fun C hC ↦ measurable_const.indicator
      (Finpartition.measurableSet_of_mem_dynamicalRefinement
        (fun _ ↦ measurableSet_of_mem_subshiftZeroPartition)
        (measurable_subshiftRestrictShift _ 1) n hC)
  have hset_meas : MeasurableSet {z : (⊤ : Subshift Bool ℤ) |
      η'.real (subshiftPrefixCyl (⊤ : Subshift Bool ℤ) n z) ∈
        Set.Icc (Real.exp (-(n : ℝ) * ((kolmogorovSinaiEntropy fullShiftMap η).toReal + ε)))
          (Real.exp (-(n : ℝ) * ((kolmogorovSinaiEntropy fullShiftMap η).toReal - ε)))} :=
    hfn measurableSet_Icc
  have hmeas_eq : η' {z : (⊤ : Subshift Bool ℤ) |
      η'.real (subshiftPrefixCyl (⊤ : Subshift Bool ℤ) n z) ∈
        Set.Icc (Real.exp (-(n : ℝ) * ((kolmogorovSinaiEntropy fullShiftMap η).toReal + ε)))
          (Real.exp (-(n : ℝ) * ((kolmogorovSinaiEntropy fullShiftMap η).toReal - ε)))} =
      η {z : FullShiftSpace |
        η.real (wordCyl (prefixWord n z)) ∈
          Set.Icc (Real.exp (-(n : ℝ) * ((kolmogorovSinaiEntropy fullShiftMap η).toReal + ε)))
            (Real.exp (-(n : ℝ) * ((kolmogorovSinaiEntropy fullShiftMap η).toReal - ε)))} := by
    dsimp only [η']
    rw [Measure.map_apply topFullShiftMeasurableEquiv.symm.measurable hset_meas]
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, topFullShiftMeasurableEquiv_symm_apply]
    have hm := measureReal_subshiftPrefixCyl_top_eq η n z
    exact hm ▸ Iff.rfl
  rwa [← hmeas_eq]

/-! ### 4. Theorem 1.1 (`\label{thm1}`): Almost-Everywhere Very Weak Gibbs on Shift Spaces -/

private lemma ae_satisfiesVeryWeakGibbs_of_generator {A G : Type*} [Finite A] [UniformSpace A]
    [DiscreteUniformity A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [AddCommMonoidWithOne G] [Countable G] {Λ : Subshift A G} {ψ : Λ → ℝ} (hψ : Continuous ψ)
    {η : Measure Λ} [IsProbabilityMeasure η]
    (herg : Ergodic (Λ.restrictShift 1) η)
    (heq : Dynamics.IsEquilibriumState (Λ.restrictShift 1) ψ η)
    (hgen : kolmogorovSinaiEntropy (Λ.restrictShift 1) η =
      ENNReal.ofReal
        (dynamicalPartitionEntropy (Λ.restrictShift 1) η (subshiftZeroPartition Λ))) :
    ∀ᵐ z ∂η, SatisfiesVeryWeakGibbs Λ ψ η z := by
  classical
  let P : ℝ := (Dynamics.topologicalPressure (Λ.restrictShift 1) ψ Set.univ).toReal
  let h : ℝ := (kolmogorovSinaiEntropy (Λ.restrictShift 1) η).toReal
  let I : ℝ := ∫ x, ψ x ∂η
  have hP_eq : P = h + I := by
    have hfe := heq.freeEnergy_eq_pressure
    have hP_val := congrArg EReal.toReal hfe
    rw [EReal.toReal_coe] at hP_val
    exact hP_val.symm
  have hh_eq : dynamicalPartitionEntropy (Λ.restrictShift 1) η (subshiftZeroPartition Λ) = h := by
    dsimp only [h]
    rw [hgen, ENNReal.toReal_ofReal (dynamicalPartitionEntropy_nonneg _ _)]
  let dynP (n : ℕ) := (subshiftZeroPartition Λ).dynamicalRefinement (Λ.restrictShift 1) n
  let nullAtoms : Set Λ :=
    ⋃ n : ℕ, ⋃ C ∈ (dynP n).parts.filter (fun C ↦ η C = 0), C
  have hnull_meas : η nullAtoms = 0 :=
    measure_iUnion_null fun n ↦
      (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun C hC ↦
        (Finset.mem_filter.mp hC).2
  have hae_pos : ∀ᵐ z ∂η, ∀ n : ℕ, 0 < η.real (subshiftPrefixCyl Λ n z) := by
    have hae_not_null : ∀ᵐ z ∂η, z ∉ nullAtoms := by
      rw [ae_iff]; simpa using hnull_meas
    filter_upwards [hae_not_null] with z hz n
    have hne0 : η (subshiftPrefixCyl Λ n z) ≠ 0 := fun h0 ↦
      hz (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr
        ⟨subshiftPrefixCyl Λ n z,
          Finset.mem_filter.mpr ⟨subshiftPrefixCyl_mem_dynamicalRefinement Λ n z, h0⟩,
          mem_subshiftPrefixCyl_self Λ n z⟩⟩)
    exact ENNReal.toReal_pos hne0 (measure_ne_top η _)
  have _ : BorelSpace A :=
    ⟨le_antisymm (fun s _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
      (MeasurableSpace.generateFrom_le fun _ _ ↦ MeasurableSet.of_discrete)⟩
  have hint_ψ : Integrable ψ η :=
    hψ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace ψ)
  filter_upwards [hae_pos,
    herg.ae_tendsto_infoFun_dynamicalRefinement_div
      (fun _ ↦ measurableSet_of_mem_subshiftZeroPartition),
    herg.ae_tendsto_birkhoffAverage_integral hint_ψ] with z hz_pos hz_smb hz_birk ε hε
  rw [hh_eq] at hz_smb
  have hcomb : Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * (-Real.log (η.real (subshiftPrefixCyl Λ n z))) +
        birkhoffAverage ℝ (Λ.restrictShift 1) ψ n z) atTop (𝓝 P) := by
    rw [hP_eq]
    refine Tendsto.add ?_ hz_birk
    refine hz_smb.congr fun n ↦ ?_
    rw [infoFun_apply_of_mem η (subshiftPrefixCyl_mem_dynamicalRefinement Λ n z)
      (mem_subshiftPrefixCyl_self Λ n z)]
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hcomb ε hε
  let N : ℕ := max N₀ 1
  let r : ℕ → ℝ := fun n ↦
    η.real (subshiftPrefixCyl Λ n z) /
      Real.exp (-(n : ℝ) * P + birkhoffSum (Λ.restrictShift 1) ψ n z)
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦
    div_pos (hz_pos n) (Real.exp_pos _)
  let s_vals : Finset ℕ := Finset.range N
  have hs_ne : s_vals.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  let supVal : ℝ := s_vals.sup' hs_ne fun n ↦
    max (r n / Real.exp ((n : ℝ) * ε)) (1 / (r n * Real.exp ((n : ℝ) * ε)))
  let C : ℝ := max 2 (supVal + 1)
  have hC_gt1 : 1 < C := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
  refine ⟨C, by linarith, fun n ↦ ?_⟩
  by_cases hnN : n < N
  · have hn_mem : n ∈ s_vals := Finset.mem_range.mpr hnN
    have hle_sup := Finset.le_sup' (f := fun m ↦
      max (r m / Real.exp ((m : ℝ) * ε)) (1 / (r m * Real.exp ((m : ℝ) * ε)))) hn_mem
    have hC_gt_max : max (r n / Real.exp ((n : ℝ) * ε))
        (1 / (r n * Real.exp ((n : ℝ) * ε))) < C :=
      lt_of_le_of_lt hle_sup (lt_of_lt_of_le (lt_add_one supVal) (le_max_right 2 _))
    have h1 : 1 / (r n * Real.exp ((n : ℝ) * ε)) < C :=
      lt_of_le_of_lt (le_max_right _ _) hC_gt_max
    have h2 : r n / Real.exp ((n : ℝ) * ε) < C :=
      lt_of_le_of_lt (le_max_left _ _) hC_gt_max
    have hexp_pos : 0 < Real.exp ((n : ℝ) * ε) := Real.exp_pos _
    have hrn_pos := hr_pos n
    refine ⟨?_, ?_⟩
    · rw [div_lt_iff₀ (mul_pos (by linarith) hexp_pos)]
      have h1' := (div_lt_iff₀ (mul_pos hrn_pos hexp_pos)).mp h1
      linarith [show r n * (C * Real.exp ((n : ℝ) * ε)) =
        C * (r n * Real.exp ((n : ℝ) * ε)) by ring]
    · exact (div_lt_iff₀ hexp_pos).mp h2
  · push Not at hnN
    have hn_ge1 : 1 ≤ n := le_trans (le_max_right _ _) hnN
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_ge1
    have hdist := hN₀ n (le_trans (le_max_left _ _) hnN)
    rw [Real.dist_eq, abs_lt] at hdist
    have havg_eq : (1 / (n : ℝ)) * (-Real.log (η.real (subshiftPrefixCyl Λ n z))) +
        birkhoffAverage ℝ (Λ.restrictShift 1) ψ n z =
        (-Real.log (η.real (subshiftPrefixCyl Λ n z)) +
          birkhoffSum (Λ.restrictShift 1) ψ n z) / (n : ℝ) := by
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, one_div]
      ring
    rw [havg_eq] at hdist
    have hlin : (-Real.log (η.real (subshiftPrefixCyl Λ n z)) +
        birkhoffSum (Λ.restrictShift 1) ψ n z - (n : ℝ) * P) / (n : ℝ) =
        (-Real.log (η.real (subshiftPrefixCyl Λ n z)) +
          birkhoffSum (Λ.restrictShift 1) ψ n z) / (n : ℝ) - P := by
      field_simp [hn_pos.ne']
    have hmul1 : -(n : ℝ) * ε <
        -Real.log (η.real (subshiftPrefixCyl Λ n z)) +
          birkhoffSum (Λ.restrictShift 1) ψ n z - (n : ℝ) * P := by
      have := (lt_div_iff₀' hn_pos).mp (hlin.symm ▸ hdist.1)
      linarith
    have hmul2 : -Real.log (η.real (subshiftPrefixCyl Λ n z)) +
        birkhoffSum (Λ.restrictShift 1) ψ n z - (n : ℝ) * P < (n : ℝ) * ε := by
      have := (div_lt_iff₀' hn_pos).mp (hlin.symm ▸ hdist.2)
      linarith
    have hlog_r : Real.log (r n) =
        Real.log (η.real (subshiftPrefixCyl Λ n z)) -
          (-(n : ℝ) * P + birkhoffSum (Λ.restrictShift 1) ψ n z) := by
      dsimp only [r]
      rw [Real.log_div (hz_pos n).ne' (Real.exp_pos _).ne', Real.log_exp]
    have hlt_lo : Real.exp (-(n : ℝ) * ε) < r n := by
      rw [← Real.log_lt_log_iff (Real.exp_pos _) (hr_pos n), Real.log_exp, hlog_r]
      linarith
    have hlt_hi : r n < Real.exp ((n : ℝ) * ε) := by
      rw [← Real.log_lt_log_iff (hr_pos n) (Real.exp_pos _), Real.log_exp, hlog_r]
      linarith
    refine ⟨?_, ?_⟩
    · calc 1 / (C * Real.exp ((n : ℝ) * ε))
          < 1 / (1 * Real.exp ((n : ℝ) * ε)) :=
            one_div_lt_one_div_of_lt (by simpa using Real.exp_pos ((n : ℝ) * ε))
              (by simpa using mul_lt_mul_of_pos_right hC_gt1 (Real.exp_pos _))
        _ = Real.exp (-(n : ℝ) * ε) := by
            rw [one_mul, one_div, ← Real.exp_neg]; congr 1; ring
        _ < r n := hlt_lo
    · calc r n < Real.exp ((n : ℝ) * ε) := hlt_hi
        _ = 1 * Real.exp ((n : ℝ) * ε) := (one_mul _).symm
        _ < C * Real.exp ((n : ℝ) * ε) :=
            mul_lt_mul_of_pos_right hC_gt1 (Real.exp_pos _)

/-- **Theorem 1.1 (`\label{thm1}`, two-sided shift spaces)**: For any two-sided subshift
$\Lambda \subseteq A^{\mathbb{Z}}$ over a finite discrete alphabet $A$, any continuous potential
$\psi : \Lambda \to \mathbb{R}$, and any ergodic equilibrium state $\eta$ of $\psi$ with respect
to $\sigma = \Lambda.\mathrm{restrictShift}\, 1$, $\psi$ satisfies the very weak Gibbs inequality
at $\eta$-almost every $z \in \Lambda$. -/
theorem ae_satisfiesVeryWeakGibbs {A : Type*} [Finite A] [UniformSpace A]
    [DiscreteUniformity A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {Λ : Subshift A ℤ} {ψ : Λ → ℝ} (hψ : Continuous ψ)
    {η : Measure Λ} [IsProbabilityMeasure η]
    (herg : Ergodic (Λ.restrictShift 1) η)
    (heq : Dynamics.IsEquilibriumState (Λ.restrictShift 1) ψ η) :
    ∀ᵐ z ∂η, SatisfiesVeryWeakGibbs Λ ψ η z :=
  ae_satisfiesVeryWeakGibbs_of_generator hψ herg heq
    (kolmogorovSinaiEntropy_subshiftZ_eq_dynamicalPartitionEntropy Λ herg.toMeasurePreserving)

/-- **Theorem 1.1 (`\label{thm1}`, one-sided shift spaces)**: For any one-sided subshift
$\Lambda \subseteq A^{\mathbb{N}}$ over a finite discrete alphabet $A$, any continuous potential
$\psi : \Lambda \to \mathbb{R}$, and any ergodic equilibrium state $\eta$ of $\psi$ with respect
to $\sigma = \Lambda.\mathrm{restrictShift}\, 1$, $\psi$ satisfies the very weak Gibbs inequality
at $\eta$-almost every $z \in \Lambda$. -/
theorem ae_satisfiesVeryWeakGibbs_oneSided {A : Type*} [Finite A] [UniformSpace A]
    [DiscreteUniformity A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {Λ : Subshift A ℕ} {ψ : Λ → ℝ} (hψ : Continuous ψ)
    {η : Measure Λ} [IsProbabilityMeasure η]
    (herg : Ergodic (Λ.restrictShift 1) η)
    (heq : Dynamics.IsEquilibriumState (Λ.restrictShift 1) ψ η) :
    ∀ᵐ z ∂η, SatisfiesVeryWeakGibbs Λ ψ η z :=
  ae_satisfiesVeryWeakGibbs_of_generator hψ herg heq
    (kolmogorovSinaiEntropy_subshiftNat_eq_dynamicalPartitionEntropy Λ herg.toMeasurePreserving)

/-- Specialization of `ae_satisfiesVeryWeakGibbs` to `(⊤ : Subshift Bool ℤ)` / `FullShiftSpace`. -/
theorem ae_satisfiesVeryWeakGibbs_fullShift {ψ : FullShiftSpace → ℝ} (hψ : Continuous ψ)
    {η : Measure FullShiftSpace} [IsProbabilityMeasure η]
    (herg : Ergodic fullShiftMap η)
    (heq : Dynamics.IsEquilibriumState fullShiftMap ψ η) :
    ∀ᵐ z ∂η, SatisfiesVeryWeakGibbs (⊤ : Subshift Bool ℤ) (ψ ∘ Subtype.val)
      (η.map topFullShiftMeasurableEquiv.symm) ⟨z, trivial⟩ := by
  let η' : Measure (⊤ : Subshift Bool ℤ) := η.map topFullShiftMeasurableEquiv.symm
  have _ : IsProbabilityMeasure η' := isProbabilityMeasure_map_topFullShift η
  have herg' : Ergodic ((⊤ : Subshift Bool ℤ).restrictShift 1) η' :=
    ergodic_topSubshift_of_fullShift herg
  have hint' : Integrable (ψ ∘ Subtype.val) η' :=
    (hψ.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_eq : ∫ x, (ψ ∘ Subtype.val) x ∂η' = ∫ z, ψ z ∂η :=
    (measurePreserving_topFullShift η).integral_comp' (g := ψ)
  have hfe_eq : Dynamics.measureFreeEnergy ((⊤ : Subshift Bool ℤ).restrictShift 1)
      (ψ ∘ Subtype.val) η' = Dynamics.measureFreeEnergy fullShiftMap ψ η := by
    rw [Dynamics.measureFreeEnergy_def, Dynamics.measureFreeEnergy_def,
      kolmogorovSinaiEntropy_topSubshift_eq herg, hint_eq]
  have heq' : Dynamics.IsEquilibriumState ((⊤ : Subshift Bool ℤ).restrictShift 1)
      (ψ ∘ Subtype.val) η' :=
    ⟨inferInstance, herg'.toMeasurePreserving, hint',
      kolmogorovSinaiEntropy_subshiftZ_ne_top _ herg'.toMeasurePreserving,
      by rw [hfe_eq, topologicalPressure_top_subshift_eq, heq.freeEnergy_eq_pressure]⟩
  have hae' := ae_satisfiesVeryWeakGibbs (hψ.comp continuous_subtype_val) herg' heq'
  exact ae_of_ae_map topFullShiftMeasurableEquiv.symm.measurable.aemeasurable hae'

end Papers.arxiv_2601_19058
