module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Ding, Wolfgang Steiner, Yun Sun,
   "Open dynamical systems in topologically expansive decreasing Lorenz maps", arXiv:2610.03327,
   https://arxiv.org/abs/2610.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_03327/README.md.
-/

public import Papers.arxiv_2610_03327.SymbolicDefs
public import PaperLib.Dynamics.TopologicalEntropy.Symbolic
public import PaperLib.Dynamics.TopologicalEntropy.VariationalPrinciple

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ErgodicDisintegration
import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import Mathlib.Dynamics.TopologicalEntropy.Subset
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.Polish

/-!
# Symbolic Kneading Entropy and Countable-Difference Invariance

This module establishes the symbolic entropy foundation for decreasing Lorenz shift spaces
$\Omega(a, b) \subseteq \{1, 2\}^{\mathbb{N}}$, in Lean with standard axioms:

1. **Symbolic entropy `symEntropy`**: defined via `Dynamics.coverEntropy (shift 1) X` (with
   word-complexity characterization `symEntropy_eq_sInf` and full-shift evaluation `Real.log 2`).
2. **Countable-difference invariance**: if two compact
   subshifts $X, Y \subseteq \mathbb{N} \to A$ over a finite discrete alphabet have countable
   symmetric difference, then $h_{\mathrm{top}}(\sigma, X) = h_{\mathrm{top}}(\sigma, Y)$.
   Proved via the variational principle on compact metrizable spaces, ergodic decomposition,
   and atomlessness of positive-entropy ergodic invariant probability measures.

## Main declarations

* `Papers.arxiv_2610_03327.symEntropy`: real-valued topological entropy of a subset of
  `ℕ → Sym` under `shift 1`.
* `Papers.arxiv_2610_03327.coverEntropy_shift_eq_of_countable_symmDiff`,
  `Papers.arxiv_2610_03327.symEntropy_eq_of_countable_symmDiff`: countable symmetric-difference
  entropy invariance for compact subshifts over any finite discrete alphabet.
* `Papers.arxiv_2610_03327.symEntropy_omegaSpace_anti_left_mono_right`,
  `Papers.arxiv_2610_03327.symEntropy_le_log_two`,
  `Papers.arxiv_2610_03327.symEntropy_omegaSpace_ellZero_rZero`: basic bounds and full-shift
  entropy $\log 2$.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`), Section 2.2:
  - Word-complexity entropy formula: `symEntropy_eq_sInf`.
  - `\label{lem:countable-diff-entropy}`: `coverEntropy_shift_eq_of_countable_symmDiff` and
    `symEntropy_eq_of_countable_symmDiff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03327

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift
open scoped ENNReal Topology symmDiff

/-! ### 1. Symbolic entropy on `ℕ → Sym` and word complexity -/

/-- Real-valued topological entropy of `X ⊆ ℕ → Sym` under the unit left shift `shift 1`. -/
noncomputable def symEntropy (X : Set (ℕ → Sym)) : ℝ :=
  (Dynamics.coverEntropy (shift (1 : ℕ) : (ℕ → Sym) → (ℕ → Sym)) X).toReal

theorem symEntropy_def (X : Set (ℕ → Sym)) :
    symEntropy X =
      (Dynamics.coverEntropy (shift (1 : ℕ) : (ℕ → Sym) → (ℕ → Sym)) X).toReal := rfl

private theorem shift_one_eq_oneSidedShift (A : Type*) :
    (shift (1 : ℕ) : (ℕ → A) → (ℕ → A)) = Dynamics.oneSidedShift :=
  (Dynamics.oneSidedShift_eq_fullShift A).symm

/-- `coverEntropy (shift 1) Y` over any finite discrete alphabet is bounded by
`ENNReal.log (Fintype.card A)`. -/
theorem coverEntropy_shift_le_log_card {A : Type*} [Fintype A] [UniformSpace A]
    [DiscreteUniformity A] (Y : Set (ℕ → A)) :
    Dynamics.coverEntropy (shift (1 : ℕ) : (ℕ → A) → (ℕ → A)) Y ≤
      ENNReal.log (Fintype.card A) := by
  rw [shift_one_eq_oneSidedShift]
  exact Dynamics.coverEntropy_oneSidedShift_le_log_card Y

/-- `coverEntropy (shift 1) Y < ⊤` over any finite discrete alphabet. -/
theorem coverEntropy_shift_lt_top {A : Type*} [Finite A] [UniformSpace A]
    [DiscreteUniformity A] (Y : Set (ℕ → A)) :
    Dynamics.coverEntropy (shift (1 : ℕ) : (ℕ → A) → (ℕ → A)) Y < ⊤ := by
  let _ : Fintype A := Fintype.ofFinite A
  refine (coverEntropy_shift_le_log_card Y).trans_lt ?_
  rcases Nat.eq_zero_or_pos (Fintype.card A) with h0 | hpos
  · rw [h0, Nat.cast_zero, ENNReal.log_zero]
    exact bot_lt_top
  · rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr hpos)]
    exact EReal.coe_lt_top _

/-- Monotonicity of `symEntropy` with respect to subset inclusion. -/
theorem symEntropy_mono {X Y : Set (ℕ → Sym)} (hXY : X ⊆ Y) :
    symEntropy X ≤ symEntropy Y := by
  rw [symEntropy_def, symEntropy_def]
  rcases eq_or_ne (Dynamics.coverEntropy (shift (1 : ℕ) : (ℕ → Sym) → (ℕ → Sym)) X) ⊥ with
      hX | hX
  · rw [hX, EReal.toReal_bot]
    rcases eq_or_ne (Dynamics.coverEntropy (shift (1 : ℕ) : (ℕ → Sym) → (ℕ → Sym)) Y) ⊥ with
        hY | hY
    · rw [hY, EReal.toReal_bot]
    · refine EReal.toReal_nonneg (Dynamics.coverEntropy_nonneg _ ?_)
      by_contra hE
      rw [Set.not_nonempty_iff_eq_empty] at hE
      subst hE
      exact hY (by simp)
  · exact EReal.toReal_le_toReal (Dynamics.coverEntropy_monotone _ hXY) hX
      (coverEntropy_shift_lt_top Y).ne

/-- Full shift entropy over `Sym`: `symEntropy Set.univ = Real.log 2`. -/
@[simp] theorem symEntropy_univ : symEntropy Set.univ = Real.log 2 := by
  rw [symEntropy_def, shift_one_eq_oneSidedShift, Dynamics.coverEntropy_oneSidedShift_univ,
    card_sym]
  rw [show ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ENNReal.log_ofReal_of_pos zero_lt_two, EReal.toReal_coe]

/-- Full kneading space `(ellZero, rZero)` has `symEntropy = Real.log 2`. -/
theorem symEntropy_omegaSpace_ellZero_rZero :
    symEntropy (omegaSpace ellZero rZero) = Real.log 2 := by
  rw [omegaSpace_ellZero_rZero_eq_univ, symEntropy_univ]

/-- Every subset of `ℕ → Sym` has `symEntropy ≤ Real.log 2`. -/
theorem symEntropy_le_log_two (X : Set (ℕ → Sym)) : symEntropy X ≤ Real.log 2 := by
  rw [← symEntropy_univ]
  exact symEntropy_mono (subset_univ X)

/-- Nonnegativity of `symEntropy X` for nonempty `X`. -/
theorem symEntropy_nonneg {X : Set (ℕ → Sym)} (hX : X.Nonempty) : 0 ≤ symEntropy X :=
  EReal.toReal_nonneg (Dynamics.coverEntropy_nonneg _ hX)

/-- `symEntropy (omegaSpace a b)` is monotone decreasing in `a` and monotone increasing in `b`. -/
theorem symEntropy_omegaSpace_anti_left_mono_right {a a' b b' : ℕ → Sym}
    (ha : altLe a' a) (hb : altLe b b') :
    symEntropy (omegaSpace a' b') ≤ symEntropy (omegaSpace a b) :=
  symEntropy_mono (omegaSpace_anti_left_mono_right ha hb)

/-- Exact word-complexity infimum/limit characterization for `symEntropy X` when `X` is nonempty
and shift-invariant. -/
theorem symEntropy_eq_sInf {X : Set (ℕ → Sym)} (hX_ne : X.Nonempty)
    (hX_inv : MapsTo (shift (1 : ℕ)) X X) :
    symEntropy X =
      sInf ((fun n : ℕ ↦ Dynamics.oneSidedLogWordSeq X n / (n : ℝ)) '' Ici 1) := by
  rw [symEntropy_def, shift_one_eq_oneSidedShift,
    Dynamics.coverEntropy_oneSidedShift_eq_sInf hX_ne (shift_one_eq_oneSidedShift Sym ▸ hX_inv),
    EReal.toReal_coe]

/-! ### 2. Countable-difference entropy invariance -/

private theorem ergodic_measure_atomless_of_entropy_pos {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {T : Y → Y} (hT : Continuous T)
    {μ : Measure Y} [IsProbabilityMeasure μ] (hmp : MeasurePreserving T μ μ)
    (herg : Ergodic T μ) (hpos : 0 < kolmogorovSinaiEntropy T μ) :
    NullSingletonClass μ := by
  classical
  refine ⟨fun x ↦ ?_⟩
  by_contra hne
  have hex_per : ∃ m : ℕ, 1 ≤ m ∧ T^[m] x = x := by
    by_contra hno
    push Not at hno
    have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ (T^[n]) ⁻¹' {x}) := by
      intro i j hij
      refine Set.disjoint_left.mpr fun y hyi hyj ↦ ?_
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hyi hyj
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · have heq : T^[j - i] x = x := by
          calc T^[j - i] x = T^[j - i] (T^[i] y) := by rw [hyi]
            _ = T^[j] y := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
            _ = x := hyj
        exact hno (j - i) (Nat.sub_pos_of_lt hlt) heq
      · have heq : T^[i - j] x = x := by
          calc T^[i - j] x = T^[i - j] (T^[j] y) := by rw [hyj]
            _ = T^[i] y := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
            _ = x := hyi
        exact hno (i - j) (Nat.sub_pos_of_lt hlt) heq
    have hm : ∀ n : ℕ, MeasurableSet ((T^[n]) ⁻¹' {x}) := fun n ↦
      (hT.iterate n).measurable (MeasurableSet.singleton x)
    have hmeas_eq : ∀ n : ℕ, μ ((T^[n]) ⁻¹' {x}) = μ {x} := fun n ↦ by
      rw [← (hmp.iterate n).measure_preimage (MeasurableSet.singleton x).nullMeasurableSet]
    have hsum_le : (∑' n : ℕ, μ ((T^[n]) ⁻¹' {x})) ≤ μ Set.univ := by
      rw [← measure_iUnion hdisj hm]
      exact measure_mono (Set.subset_univ _)
    have htop : (∑' n : ℕ, μ ((T^[n]) ⁻¹' {x})) = ⊤ := by
      simp_rw [hmeas_eq]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hne
    rw [htop, measure_univ] at hsum_le
    exact (lt_top_iff_ne_top.mpr ENNReal.one_ne_top).not_ge hsum_le
  obtain ⟨m, hm1, hmx⟩ := hex_per
  let B : Set Y := ⋃ j ∈ Finset.range m, {T^[j] x}
  have hB_meas : MeasurableSet B :=
    Finset.measurableSet_biUnion _ fun _ _ ↦ MeasurableSet.singleton _
  have hB_maps : MapsTo T B B := by
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨j, hj, hyj⟩
    rw [Set.mem_singleton_iff] at hyj
    subst hyj
    rw [Finset.mem_range] at hj
    by_cases hjm : j + 1 = m
    · refine Set.mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr hm1, ?_⟩
      rw [Set.mem_singleton_iff, Function.iterate_zero, id_eq]
      show T (T^[j] x) = x
      rw [← Function.iterate_succ_apply' T j x, Nat.succ_eq_add_one, hjm, hmx]
    · refine Set.mem_iUnion₂.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Set.mem_singleton_iff, Function.iterate_succ_apply']
  have hB_pos : μ B ≠ 0 := by
    intro h0
    have hle : μ {x} ≤ μ B := measure_mono <| by
      intro z hz
      rw [Set.mem_singleton_iff] at hz; subst hz
      exact Set.mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr hm1, by simp⟩
    rw [h0] at hle
    exact hne (le_antisymm hle bot_le)
  have hB_ae : B =ᵐ[μ] Set.univ := by
    have hle_ae : (B : Set Y) ≤ᵐ[μ] (T ⁻¹' B) :=
      ae_subset.mpr (by rw [sdiff_eq_empty.mpr (fun y hy ↦ hB_maps hy), measure_empty])
    rcases herg.ae_empty_or_univ_of_ae_le_preimage hB_meas.nullMeasurableSet hle_ae with h0 | h1
    · exact (hB_pos (ae_eq_empty.mp h0)).elim
    · exact h1
  have hB_ae_compl : μ Bᶜ = 0 := ae_eq_univ.mp hB_ae
  let S : Finset Y := (Finset.range m).image fun j ↦ T^[j] x
  have hB_eq : B = (S : Set Y) := by
    ext y
    simp only [B, S, Finset.mem_coe, Finset.mem_image, Finset.mem_range, Set.mem_iUnion,
      Set.mem_singleton_iff, exists_prop]
    exact exists_congr fun j ↦ and_congr_right fun _ ↦ eq_comm
  have hpart_le : ∀ Q : Finpartition (Set.univ : Set Y), (∀ C ∈ Q.parts, MeasurableSet C) →
      partitionEntropy μ Q ≤ Real.log (m : ℝ) := by
    intro Q hQ
    let Qpos := Q.parts.filter fun C ↦ μ.real C ≠ 0
    have hcard : Qpos.card ≤ m := by
      have hex : ∀ C ∈ Qpos, ∃ y ∈ S, y ∈ C := by
        intro C hC
        have hC_ne : μ.real C ≠ 0 := (Finset.mem_filter.mp hC).2
        have hCB : μ (C ∩ B) ≠ 0 := by
          intro h0
          have hle : μ C ≤ μ (C ∩ B) + μ Bᶜ :=
            (measure_mono fun z hz ↦ by
              by_cases hzB : z ∈ B
              · exact Or.inl ⟨hz, hzB⟩
              · exact Or.inr hzB).trans (measure_union_le _ _)
          rw [h0, hB_ae_compl, add_zero] at hle
          have hC0 : μ C = 0 := le_antisymm hle bot_le
          exact hC_ne (by simp [Measure.real, hC0])
        obtain ⟨y, hyC, hyB⟩ := nonempty_of_measure_ne_zero hCB
        refine ⟨y, ?_, hyC⟩
        rwa [← Finset.mem_coe, ← hB_eq]
      choose f hfS hfC using fun C : Qpos ↦ hex C.1 C.2
      have hinj : Function.Injective f := by
        intro C₁ C₂ heq
        by_contra hne
        have hdisj := Q.disjoint (Finset.mem_filter.mp C₁.2).1
          (Finset.mem_filter.mp C₂.2).1 (Subtype.coe_ne_coe.mpr hne)
        exact Set.disjoint_left.mp hdisj (hfC C₁) (heq ▸ hfC C₂)
      have hcard1 : Qpos.card ≤ S.card := by
        rw [← Fintype.card_coe Qpos, ← Fintype.card_coe S]
        exact Fintype.card_le_of_injective (fun C ↦ ⟨f C, hfS C⟩) fun C₁ C₂ h ↦
          hinj (congrArg Subtype.val h)
      exact hcard1.trans (Finset.card_image_le.trans_eq (Finset.card_range m))
    have hsum_all : ∑ C ∈ Q.parts, μ.real C = 1 := by
      have hsup : (⋃ b ∈ Q.parts, id b) = Set.univ := by
        simpa [Finset.sup_id_set_eq_sUnion] using Q.sup_parts
      have hdisj : (Q.parts : Set (Set Y)).PairwiseDisjoint id := fun A hA B hB hne ↦
        Q.disjoint hA hB hne
      have hsum_un := measureReal_biUnion_finset (μ := μ) hdisj (fun C hC ↦ hQ C hC)
      rw [hsup, probReal_univ] at hsum_un
      exact hsum_un.symm
    have hQpos_ne : Qpos.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsum0 : ∑ C ∈ Q.parts, μ.real C = 0 := Finset.sum_eq_zero fun C hC ↦ by
        by_contra hne0
        have : C ∈ Qpos := Finset.mem_filter.mpr ⟨hC, hne0⟩
        rw [hempty] at this
        simp at this
      linarith
    have hsum1 : ∑ C ∈ Qpos, μ.real C = 1 := by
      rw [← hsum_all, ← Finset.sum_filter_add_sum_filter_not Q.parts (fun C ↦ μ.real C ≠ 0)]
      have h0 : ∑ C ∈ Q.parts.filter (fun C ↦ ¬ μ.real C ≠ 0), μ.real C = 0 :=
        Finset.sum_eq_zero fun C hC ↦ not_not.mp (Finset.mem_filter.mp hC).2
      rw [h0, add_zero]
    have hpe_eq : partitionEntropy μ Q = ∑ C ∈ Qpos, Real.negMulLog (μ.real C) := by
      rw [partitionEntropy_def,
        ← Finset.sum_filter_add_sum_filter_not Q.parts (fun C ↦ μ.real C ≠ 0)]
      have h0 :
          ∑ C ∈ Q.parts.filter (fun C ↦ ¬ μ.real C ≠ 0), Real.negMulLog (μ.real C) = 0 :=
        Finset.sum_eq_zero fun C hC ↦ by
          rw [not_not.mp (Finset.mem_filter.mp hC).2, Real.negMulLog_zero]
      rw [h0, add_zero]
    have hconcave := Real.concaveOn_negMulLog.le_map_sum
      (fun _ (_ : _ ∈ Qpos) ↦ by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel
        (Nat.cast_ne_zero.mpr hQpos_ne.card_pos.ne')])
      (fun C _ ↦ Set.mem_Ici.mpr (measureReal_nonneg : (0 : ℝ) ≤ μ.real C))
      (w := fun _ ↦ (1 : ℝ) / Qpos.card) (p := fun C ↦ μ.real C)
    have hcard_pos : (0 : ℝ) < Qpos.card := Nat.cast_pos.mpr hQpos_ne.card_pos
    have hpe_le : partitionEntropy μ Q ≤ Real.log (Qpos.card : ℝ) := by
      rw [hpe_eq]
      have hsimp : ∑ C ∈ Qpos, (1 : ℝ) / Qpos.card * μ.real C = 1 / Qpos.card := by
        rw [← Finset.mul_sum, hsum1, mul_one]
      simp only [smul_eq_mul] at hconcave
      rw [hsimp, Real.negMulLog, one_div, Real.log_inv, mul_neg, neg_mul, neg_neg] at hconcave
      have hmul := mul_le_mul_of_nonneg_left hconcave hcard_pos.le
      rw [Finset.mul_sum] at hmul
      have hsum_eq :
          ∑ C ∈ Qpos, (Qpos.card : ℝ) * ((Qpos.card : ℝ)⁻¹ * Real.negMulLog (μ.real C)) =
            ∑ C ∈ Qpos, Real.negMulLog (μ.real C) :=
        Finset.sum_congr rfl fun C _ ↦ by field_simp [hcard_pos.ne']
      rw [hsum_eq, ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul] at hmul
      exact hmul
    exact hpe_le.trans (Real.log_le_log hcard_pos (Nat.cast_le.mpr hcard))
  have hks0 : kolmogorovSinaiEntropy T μ = 0 := by
    rw [kolmogorovSinaiEntropy_def]
    refine nonpos_iff_eq_zero.mp (iSup₂_le fun P hP ↦ ?_)
    have hdyn0 : dynamicalPartitionEntropy T μ P ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (m : ℝ) / ε)
      have hN1 : 1 ≤ N := by
        by_contra hlt
        have hN0 : N = 0 := by omega
        subst hN0
        simp only [Nat.cast_zero] at hN
        have hlog0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
        linarith [div_nonneg hlog0 hε.le]
      have hle_N : dynamicalPartitionEntropy T μ P ≤
          partitionEntropy μ (P.dynamicalRefinement T N) / (N : ℝ) := by
        rw [dynamicalPartitionEntropy_def]
        exact csInf_le ⟨0, by
          rintro _ ⟨k, _, rfl⟩
          exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg k)⟩
          ⟨N, Set.mem_Ici.mpr hN1, rfl⟩
      have hpart_N := hpart_le (P.dynamicalRefinement T N)
        fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable N
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hdiv_lt : Real.log (m : ℝ) / N < ε := by
        rw [div_lt_iff₀ hN_pos]
        exact ((div_lt_iff₀ hε).mp hN).trans_eq (mul_comm _ _)
      linarith [div_le_div_of_nonneg_right hpart_N hN_pos.le]
    have hdyn_eq0 : dynamicalPartitionEntropy T μ P = 0 :=
      le_antisymm hdyn0 (dynamicalPartitionEntropy_nonneg T P)
    rw [hdyn_eq0, ENNReal.ofReal_zero]
  exact hpos.ne' hks0

private theorem exists_ergodic_entropy_gt_zero_of_kolmogorovSinai_pos {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [StandardBorelSpace X] {T : X → X}
    (_hT : Continuous T)
    {μ : Measure X} [IsProbabilityMeasure μ] (hmp : MeasurePreserving T μ μ)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ C ∈ P.parts, MeasurableSet C)
    (hpos : 0 < dynamicalPartitionEntropy T μ P) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ MeasurePreserving T ν ν ∧ Ergodic T ν ∧
      dynamicalPartitionEntropy T μ P ≤ dynamicalPartitionEntropy T ν P ∧
      0 < kolmogorovSinaiEntropy T ν := by
  have hint_eq := hmp.dynamicalPartitionEntropy_eq_integral_ergodicComponent hP
  let h : X → ℝ := fun ω ↦
    dynamicalPartitionEntropy T (ProbabilityTheory.ergodicComponentKernel μ T ω) P
  have hh_int : Integrable h μ :=
    MeasureTheory.integrable_dynamicalPartitionEntropy_ergodicComponent hmp hP
  have hex : ∃ ω : X, MeasurePreserving T (ProbabilityTheory.ergodicComponentKernel μ T ω)
      (ProbabilityTheory.ergodicComponentKernel μ T ω) ∧
      Ergodic T (ProbabilityTheory.ergodicComponentKernel μ T ω) ∧
      dynamicalPartitionEntropy T μ P ≤ h ω := by
    by_contra hnone
    push Not at hnone
    have hlt_ae : ∀ᵐ ω ∂μ, h ω < dynamicalPartitionEntropy T μ P := by
      filter_upwards [ProbabilityTheory.ae_measurePreserving_ergodicComponentKernel hmp,
        ProbabilityTheory.ae_ergodic_ergodicComponentKernel hmp] with ω hmpω hergω
      exact hnone ω hmpω hergω
    have hsub_pos : ∀ᵐ ω ∂μ, 0 < dynamicalPartitionEntropy T μ P - h ω :=
      hlt_ae.mono fun _ hlt ↦ sub_pos.mpr hlt
    have hint_pos : 0 < ∫ ω, (dynamicalPartitionEntropy T μ P - h ω) ∂μ :=
      (integral_pos_iff_support_of_nonneg_ae (hsub_pos.mono fun _ hw ↦ hw.le)
        ((integrable_const _).sub hh_int)).mpr (by
          rw [measure_congr (hsub_pos.mono fun ω hω ↦ by simp [Function.mem_support, hω.ne'] :
            Function.support (fun ω ↦ dynamicalPartitionEntropy T μ P - h ω) =ᵐ[μ] Set.univ),
            measure_univ]
          exact zero_lt_one)
    rw [integral_sub (integrable_const _) hh_int, integral_const, probReal_univ, one_smul]
      at hint_pos
    linarith [hint_eq]
  obtain ⟨ω, hmpω, hergω, hle⟩ := hex
  have hks_pos : 0 < kolmogorovSinaiEntropy T
      (ProbabilityTheory.ergodicComponentKernel μ T ω) := by
    have h1 : ENNReal.ofReal (dynamicalPartitionEntropy T μ P) ≤
        ENNReal.ofReal (h ω) := ENNReal.ofReal_le_ofReal hle
    have h2 : ENNReal.ofReal (h ω) ≤ kolmogorovSinaiEntropy T
        (ProbabilityTheory.ergodicComponentKernel μ T ω) := by
      rw [kolmogorovSinaiEntropy_def]
      exact le_iSup₂ (f := fun (Q : Finpartition (Set.univ : Set X))
        (_ : ∀ A ∈ Q.parts, MeasurableSet A) ↦
        ENNReal.ofReal (dynamicalPartitionEntropy T
          (ProbabilityTheory.ergodicComponentKernel μ T ω) Q)) P hP
    exact (ENNReal.ofReal_pos.mpr hpos).trans_le (h1.trans h2)
  exact ⟨ProbabilityTheory.ergodicComponentKernel μ T ω, inferInstance, hmpω, hergω, hle, hks_pos⟩

private theorem coverEntropy_shift_le_of_countable_symmDiff {A : Type*} [Finite A]
    [UniformSpace A] [DiscreteTopology A]
    {X Y : Set (ℕ → A)} (hX_cl : IsClosed X) (hX_inv : MapsTo (shift (1 : ℕ)) X X)
    (hY_cl : IsClosed Y) (hY_inv : MapsTo (shift (1 : ℕ)) Y Y) (hY_ne : Y.Nonempty)
    (hdiff : (symmDiff X Y).Countable) :
    Dynamics.coverEntropy (shift (1 : ℕ) : (ℕ → A) → (ℕ → A)) X ≤
      Dynamics.coverEntropy (shift (1 : ℕ) : (ℕ → A) → (ℕ → A)) Y := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · simp
  let T : (ℕ → A) → (ℕ → A) := shift (1 : ℕ)
  have hT_cont : Continuous T := continuous_shift 1
  have hX_comp : IsCompact X := hX_cl.isCompact
  have hY_comp : IsCompact Y := hY_cl.isCompact
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp hX_comp
  let _ : CompactSpace Y := isCompact_iff_compactSpace.mp hY_comp
  let _ : Nonempty X := hX_ne.to_subtype
  let _ : Nonempty Y := hY_ne.to_subtype
  let _ : SecondCountableTopology (ℕ → A) := inferInstance
  let _ : MeasurableSpace (ℕ → A) := borel (ℕ → A)
  have _ : BorelSpace (ℕ → A) := ⟨rfl⟩
  let _ : MeasurableSpace X := Subtype.instMeasurableSpace
  have _ : BorelSpace X := inferInstance
  let _ : MeasurableSpace Y := Subtype.instMeasurableSpace
  have _ : BorelSpace Y := inferInstance
  let _ : PolishSpace (ℕ → A) := by
    let _ : MetricSpace (ℕ → A) := Dynamics.oneSidedShiftMetricSpace A
    exact inferInstance
  let _ : StandardBorelSpace (ℕ → A) := inferInstance
  let _ : StandardBorelSpace X := hX_cl.measurableSet.standardBorel
  let _ : StandardBorelSpace Y := hY_cl.measurableSet.standardBorel
  let TX : X → X := hX_inv.restrict T X X
  let TY : Y → Y := hY_inv.restrict T Y Y
  have hTX_cont : Continuous TX := (hT_cont.comp continuous_subtype_val).subtype_mk _
  have hTY_cont : Continuous TY := (hT_cont.comp continuous_subtype_val).subtype_mk _
  rw [← Dynamics.coverEntropy_restrict hX_inv, ← Dynamics.coverEntropy_restrict hY_inv]
  have hY_le_0 : (0 : EReal) ≤ Dynamics.coverEntropy TY Set.univ :=
    Dynamics.coverEntropy_nonneg TY Set.univ_nonempty
  rw [Dynamics.variationalPrinciple_coverEntropy hTX_cont]
  refine iSup_le fun μ ↦ iSup_le fun hμ_prob ↦ iSup_le fun hμ_reg ↦ iSup_le fun hmp ↦ ?_
  rcases eq_or_lt_of_le (zero_le (a := kolmogorovSinaiEntropy TX μ)) with h0 | hpos
  · rw [← h0, EReal.coe_ennreal_zero]; exact hY_le_0
  · suffices hks_le : kolmogorovSinaiEntropy TX μ ≤ (Dynamics.coverEntropy TY Set.univ).toENNReal by
      calc ((kolmogorovSinaiEntropy TX μ : ℝ≥0∞) : EReal)
          ≤ (((Dynamics.coverEntropy TY Set.univ).toENNReal : ℝ≥0∞) : EReal) :=
            EReal.coe_ennreal_le_coe_ennreal_iff.mpr hks_le
        _ = Dynamics.coverEntropy TY Set.univ :=
            EReal.coe_toENNReal (Dynamics.coverEntropy_nonneg TY Set.univ_nonempty)
    rw [kolmogorovSinaiEntropy_def]
    refine iSup₂_le fun P hP ↦ ?_
    rcases le_or_gt (dynamicalPartitionEntropy TX μ P) 0 with hP0 | hPpos
    · rw [ENNReal.ofReal_of_nonpos hP0]; exact bot_le
    · obtain ⟨ν, hν_prob, hν_mp, hν_erg, hP_le, hks_pos⟩ :=
        exists_ergodic_entropy_gt_zero_of_kolmogorovSinai_pos hTX_cont hmp hP hPpos
      have _ : NullSingletonClass ν :=
        ergodic_measure_atomless_of_entropy_pos hTX_cont hν_mp hν_erg hks_pos
      let νAmb : Measure (ℕ → A) := ν.map Subtype.val
      have hνAmb_prob : IsProbabilityMeasure νAmb :=
        (Measure.isProbabilityMeasure_map_iff continuous_subtype_val.measurable.aemeasurable).mpr
          hν_prob
      have hνAmb_mp : MeasurePreserving T νAmb νAmb := by
        have hconj : Semiconj (Subtype.val : X → ℕ → A) TX T := fun x ↦ rfl
        exact ⟨hT_cont.measurable, by
          rw [Measure.map_map hT_cont.measurable continuous_subtype_val.measurable,
            show T ∘ Subtype.val = Subtype.val ∘ TX from funext hconj.eq,
            ← Measure.map_map continuous_subtype_val.measurable hTX_cont.measurable,
            hν_mp.map_eq]⟩
      have hdiff_null : νAmb (X \ Y) = 0 := by
        have hX_sub : X \ Y ⊆ symmDiff X Y := fun _ h ↦ Or.inl h
        have hcnt : (X \ Y).Countable := hdiff.mono hX_sub
        have hna : NullSingletonClass νAmb := ⟨fun z ↦ by
          rw [Measure.map_apply continuous_subtype_val.measurable (MeasurableSet.singleton z)]
          by_cases hz : z ∈ X
          · have hpre : (Subtype.val : X → ℕ → A) ⁻¹' {z} = {⟨z, hz⟩} := by
              ext w; simp [Subtype.ext_iff]
            rw [hpre, measure_singleton]
          · have hpre : (Subtype.val : X → ℕ → A) ⁻¹' {z} = ∅ := by
              ext w; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
              exact fun h ↦ hz (h ▸ w.2)
            rw [hpre, measure_empty]⟩
        exact hcnt.measure_zero νAmb
      have hY_meas : MeasurableSet Y := hY_cl.measurableSet
      have hX_meas : MeasurableSet X := hX_cl.measurableSet
      have hνAmb_X : νAmb X = 1 := by
        rw [Measure.map_apply continuous_subtype_val.measurable hX_meas,
          Subtype.coe_preimage_self, measure_univ]
      have hνAmb_Y : νAmb Y = 1 := by
        have hsub : X ⊆ Y ∪ (X \ Y) := fun z hz ↦ by
          by_cases hzY : z ∈ Y
          · exact Or.inl hzY
          · exact Or.inr ⟨hz, hzY⟩
        have hle1 : νAmb X ≤ νAmb Y + νAmb (X \ Y) :=
          (measure_mono hsub).trans (measure_union_le _ _)
        rw [hdiff_null, add_zero, hνAmb_X] at hle1
        exact le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) hle1
      let νY : Measure Y := νAmb.comap Subtype.val
      have hνY_map : νY.map Subtype.val = νAmb := by
        rw [map_comap_subtype_coe hY_meas]
        refine Measure.restrict_eq_self_of_ae_mem ?_
        rw [ae_iff]
        change νAmb Yᶜ = 0
        rw [measure_compl hY_meas (measure_ne_top νAmb Y), hνAmb_Y, measure_univ, tsub_self]
      have hνY_prob : IsProbabilityMeasure νY := ⟨by
        rw [← Subtype.coe_preimage_self Y,
          ← Measure.map_apply continuous_subtype_val.measurable hY_meas, hνY_map, hνAmb_Y]⟩
      have hνY_mp : MeasurePreserving TY νY νY := by
        refine ⟨hTY_cont.measurable, ?_⟩
        apply Measure.ext
        intro S hS
        have hS_amb : MeasurableSet ((Subtype.val : Y → ℕ → A) '' S) :=
          hY_cl.isClosedEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr hS
        have h1 : (νY.map TY) S = νAmb ((Subtype.val : Y → ℕ → A) '' (TY ⁻¹' S)) := by
          rw [Measure.map_apply hTY_cont.measurable hS]
          have hS_pre_amb : MeasurableSet ((Subtype.val : Y → ℕ → A) '' (TY ⁻¹' S)) :=
            hY_cl.isClosedEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr
              (hTY_cont.measurable hS)
          rw [← hνY_map, Measure.map_apply continuous_subtype_val.measurable hS_pre_amb,
            Subtype.val_injective.preimage_image]
        have h2 : νY S = νAmb ((Subtype.val : Y → ℕ → A) '' S) := by
          rw [← hνY_map, Measure.map_apply continuous_subtype_val.measurable hS_amb,
            Subtype.val_injective.preimage_image]
        rw [h1, h2]
        have hpre_eq : (Subtype.val : Y → ℕ → A) '' (TY ⁻¹' S) =
            (T ⁻¹' ((Subtype.val : Y → ℕ → A) '' S)) ∩ Y := by
          ext z
          simp only [mem_image, mem_preimage, mem_inter_iff]
          constructor
          · rintro ⟨w, hw, rfl⟩
            exact ⟨⟨TY w, hw, rfl⟩, w.2⟩
          · rintro ⟨⟨w, hwS, hw_eq⟩, hzY⟩
            refine ⟨⟨z, hzY⟩, ?_, rfl⟩
            change (⟨T z, hY_inv hzY⟩ : Y) ∈ S
            rwa [show (⟨T z, hY_inv hzY⟩ : Y) = w from Subtype.ext hw_eq.symm]
        rw [hpre_eq]
        have hnull_compl : νAmb ((T ⁻¹' ((Subtype.val : Y → ℕ → A) '' S)) ∩ Yᶜ) = 0 :=
          measure_mono_null Set.inter_subset_right
            (by rw [measure_compl hY_meas (measure_ne_top νAmb Y), hνAmb_Y, measure_univ,
              tsub_self])
        have hadd := measure_inter_add_sdiff (T ⁻¹' ((Subtype.val : Y → ℕ → A) '' S)) hY_meas
          (μ := νAmb)
        rw [Set.sdiff_eq, hnull_compl, add_zero] at hadd
        rw [hadd, hνAmb_mp.measure_preimage hS_amb.nullMeasurableSet]
      have hks_eq : kolmogorovSinaiEntropy TX ν = kolmogorovSinaiEntropy TY νY := by
        have h1 : kolmogorovSinaiEntropy TX ν ≤ kolmogorovSinaiEntropy T νAmb := by
          rw [kolmogorovSinaiEntropy_def]
          refine iSup₂_le fun Q hQ ↦ ?_
          classical
          let π : (ℕ → A) → X := fun z ↦
            if hz : z ∈ X then ⟨z, hz⟩ else Classical.arbitrary X
          have hπ_meas : Measurable π := by
            intro S hS
            have hS_amb : MeasurableSet ((Subtype.val : X → ℕ → A) '' S) :=
              hX_cl.isClosedEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr hS
            have hpre_eq : π ⁻¹' S =
                ((Subtype.val : X → ℕ → A) '' S) ∪
                  (if Classical.arbitrary X ∈ S then Xᶜ else ∅) := by
              ext z
              by_cases hz : z ∈ X
              · simp only [mem_preimage, π, dite_true, hz, mem_union, mem_image, Subtype.exists]
                constructor
                · intro hzS; exact Or.inl ⟨z, hz, hzS, rfl⟩
                · rintro (⟨w, hw, hwS, rfl⟩ | h2)
                  · exact hwS
                  · split_ifs at h2 <;> simp_all
              · simp only [mem_preimage, π, dite_false, hz, mem_union, mem_image, Subtype.exists]
                constructor
                · intro hA
                  right; rw [ite_eq_left hA]; exact hz
                · rintro (⟨w, hw, _, rfl⟩ | h2)
                  · exact absurd hw hz
                  · split_ifs at h2 with hA
                    · exact hA
                    · simp at h2
            rw [hpre_eq]
            refine hS_amb.union ?_
            split_ifs
            · exact hX_meas.compl
            · exact MeasurableSet.empty
          have hQ_amb : ∀ C ∈ (Q.preimage π).parts, MeasurableSet C := fun C hC ↦
            Finpartition.measurableSet_of_mem_preimage hQ hπ_meas hC
          have hpre_eq : ∀ n : ℕ, ((Q.preimage π).dynamicalRefinement T n).preimage Subtype.val =
              Q.dynamicalRefinement TX n := fun n ↦ by
            induction n with
            | zero => simp
            | succ n ih =>
              rw [Finpartition.dynamicalRefinement_succ, Finpartition.dynamicalRefinement_succ,
                Finpartition.preimage_inf, ← ih, ← Finpartition.preimage_comp,
                ← Finpartition.preimage_comp, ← Finpartition.preimage_comp]
              have hcomp_eq : T ∘ (Subtype.val : X → ℕ → A) = Subtype.val ∘ TX := rfl
              have hπ_val : π ∘ (Subtype.val : X → ℕ → A) = id :=
                funext fun ⟨z, hz⟩ ↦ dite_eq_left hz
              rw [hπ_val, Finpartition.preimage_id, hcomp_eq]
          have hdyn_eq : dynamicalPartitionEntropy TX ν Q =
              dynamicalPartitionEntropy T νAmb (Q.preimage π) := by
            rw [dynamicalPartitionEntropy_def, dynamicalPartitionEntropy_def]
            congr 1; ext r
            refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
            have hmp_val : MeasurePreserving (Subtype.val : X → ℕ → A) ν νAmb :=
              ⟨continuous_subtype_val.measurable, rfl⟩
            have hpe := hmp_val.partitionEntropy_preimage
              (fun _ hC ↦ (Q.preimage π).measurableSet_of_mem_dynamicalRefinement hQ_amb
                hT_cont.measurable n hC)
            rw [hpre_eq n] at hpe
            exact iff_of_eq (congrArg (fun v ↦ v / (n : ℝ) = r) hpe)
          rw [hdyn_eq, kolmogorovSinaiEntropy_def]
          exact le_iSup₂ (f := fun (R : Finpartition (Set.univ : Set (ℕ → A)))
            (_ : ∀ C ∈ R.parts, MeasurableSet C) ↦
            ENNReal.ofReal (dynamicalPartitionEntropy T νAmb R)) (Q.preimage π) hQ_amb
        have h2 : kolmogorovSinaiEntropy T νAmb ≤ kolmogorovSinaiEntropy TY νY :=
          hνAmb_mp.kolmogorovSinaiEntropy_le_of_semiconj
            ⟨continuous_subtype_val.measurable, hνY_map⟩ fun _ ↦ rfl
        have h3 : kolmogorovSinaiEntropy TY νY ≤ kolmogorovSinaiEntropy T νAmb := by
          rw [kolmogorovSinaiEntropy_def]
          refine iSup₂_le fun Q hQ ↦ ?_
          classical
          let πY : (ℕ → A) → Y := fun z ↦
            if hz : z ∈ Y then ⟨z, hz⟩ else Classical.arbitrary Y
          have hπY_meas : Measurable πY := by
            intro S hS
            have hS_amb : MeasurableSet ((Subtype.val : Y → ℕ → A) '' S) :=
              hY_cl.isClosedEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr hS
            have hpre_eq : πY ⁻¹' S =
                ((Subtype.val : Y → ℕ → A) '' S) ∪
                  (if Classical.arbitrary Y ∈ S then Yᶜ else ∅) := by
              ext z
              by_cases hz : z ∈ Y
              · simp only [mem_preimage, πY, dite_true, hz, mem_union, mem_image, Subtype.exists]
                constructor
                · intro hzS; exact Or.inl ⟨z, hz, hzS, rfl⟩
                · rintro (⟨w, hw, hwS, rfl⟩ | h2)
                  · exact hwS
                  · split_ifs at h2 <;> simp_all
              · simp only [mem_preimage, πY, dite_false, hz, mem_union, mem_image, Subtype.exists]
                constructor
                · intro hA
                  right; rw [ite_eq_left hA]; exact hz
                · rintro (⟨w, hw, _, rfl⟩ | h2)
                  · exact absurd hw hz
                  · split_ifs at h2 with hA
                    · exact hA
                    · simp at h2
            rw [hpre_eq]
            refine hS_amb.union ?_
            split_ifs
            · exact hY_meas.compl
            · exact MeasurableSet.empty
          have hQ_amb : ∀ C ∈ (Q.preimage πY).parts, MeasurableSet C := fun C hC ↦
            Finpartition.measurableSet_of_mem_preimage hQ hπY_meas hC
          have hpre_eq : ∀ n : ℕ, ((Q.preimage πY).dynamicalRefinement T n).preimage Subtype.val =
              Q.dynamicalRefinement TY n := fun n ↦ by
            induction n with
            | zero => simp
            | succ n ih =>
              rw [Finpartition.dynamicalRefinement_succ, Finpartition.dynamicalRefinement_succ,
                Finpartition.preimage_inf, ← ih, ← Finpartition.preimage_comp,
                ← Finpartition.preimage_comp, ← Finpartition.preimage_comp]
              have hcomp_eq : T ∘ (Subtype.val : Y → ℕ → A) = Subtype.val ∘ TY := rfl
              have hπY_val : πY ∘ (Subtype.val : Y → ℕ → A) = id :=
                funext fun ⟨z, hz⟩ ↦ dite_eq_left hz
              rw [hπY_val, Finpartition.preimage_id, hcomp_eq]
          have hdyn_eq : dynamicalPartitionEntropy TY νY Q =
              dynamicalPartitionEntropy T νAmb (Q.preimage πY) := by
            rw [dynamicalPartitionEntropy_def, dynamicalPartitionEntropy_def]
            congr 1; ext r
            refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
            have hmp_val : MeasurePreserving (Subtype.val : Y → ℕ → A) νY νAmb :=
              ⟨continuous_subtype_val.measurable, hνY_map⟩
            have hpe := hmp_val.partitionEntropy_preimage
              (fun _ hC ↦ (Q.preimage πY).measurableSet_of_mem_dynamicalRefinement hQ_amb
                hT_cont.measurable n hC)
            rw [hpre_eq n] at hpe
            exact iff_of_eq (congrArg (fun v ↦ v / (n : ℝ) = r) hpe)
          rw [hdyn_eq, kolmogorovSinaiEntropy_def]
          exact le_iSup₂ (f := fun (R : Finpartition (Set.univ : Set (ℕ → A)))
            (_ : ∀ C ∈ R.parts, MeasurableSet C) ↦
            ENNReal.ofReal (dynamicalPartitionEntropy T νAmb R)) (Q.preimage πY) hQ_amb
        exact le_antisymm (h1.trans h2)
          (h3.trans (hνAmb_mp.kolmogorovSinaiEntropy_le_of_semiconj
            ⟨continuous_subtype_val.measurable, rfl⟩ fun _ ↦ rfl))
      have hP_le_Y : ENNReal.ofReal (dynamicalPartitionEntropy TX μ P) ≤
          kolmogorovSinaiEntropy TY νY := by
        rw [← hks_eq]
        refine (ENNReal.ofReal_le_ofReal hP_le).trans ?_
        rw [kolmogorovSinaiEntropy_def]
        exact le_iSup₂ (f := fun (Q : Finpartition (Set.univ : Set X))
          (_ : ∀ A ∈ Q.parts, MeasurableSet A) ↦
          ENNReal.ofReal (dynamicalPartitionEntropy TX ν Q)) P hP
      have hks_le_topY : ((kolmogorovSinaiEntropy TY νY : ℝ≥0∞) : EReal) ≤
          Dynamics.coverEntropy TY Set.univ :=
        Dynamics.kolmogorovSinaiEntropy_le_coverEntropy hTY_cont hνY_mp
      exact hP_le_Y.trans ((EReal.toENNReal_le_toENNReal hks_le_topY).trans_eq'
        (by rw [EReal.toENNReal_coe]))

/-- Lemma: if two nonempty compact subshifts
$X, Y \subseteq \mathbb{N} \to A$ over a finite discrete alphabet satisfy that $X \triangle Y$ is
countable, then $h_{\mathrm{top}}(\sigma, X) = h_{\mathrm{top}}(\sigma, Y)$. -/
theorem coverEntropy_shift_eq_of_countable_symmDiff {A : Type*} [Finite A]
    [UniformSpace A] [DiscreteTopology A]
    {X Y : Set (ℕ → A)} (hX_cl : IsClosed X) (hX_inv : MapsTo (shift (1 : ℕ)) X X)
    (hX_ne : X.Nonempty) (hY_cl : IsClosed Y) (hY_inv : MapsTo (shift (1 : ℕ)) Y Y)
    (hY_ne : Y.Nonempty) (hdiff : (symmDiff X Y).Countable) :
    Dynamics.coverEntropy (shift (1 : ℕ) : (ℕ → A) → (ℕ → A)) X =
      Dynamics.coverEntropy (shift (1 : ℕ) : (ℕ → A) → (ℕ → A)) Y :=
  le_antisymm
    (coverEntropy_shift_le_of_countable_symmDiff hX_cl hX_inv hY_cl hY_inv hY_ne hdiff)
    (coverEntropy_shift_le_of_countable_symmDiff hY_cl hY_inv hX_cl hX_inv hX_ne
      (by rwa [symmDiff_comm]))

private theorem symEntropy_eq_zero_of_countable {A : Type*} [Finite A]
    [UniformSpace A] [DiscreteTopology A]
    {X : Set (ℕ → A)} (hX_cl : IsClosed X) (hX_inv : MapsTo (shift (1 : ℕ)) X X)
    (hX_ne : X.Nonempty) (hX_count : X.Countable) :
    Dynamics.coverEntropy (shift (1 : ℕ) : (ℕ → A) → (ℕ → A)) X = 0 := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let T : (ℕ → A) → (ℕ → A) := shift (1 : ℕ)
  have hT_cont : Continuous T := continuous_shift 1
  have hX_comp : IsCompact X := hX_cl.isCompact
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp hX_comp
  let _ : Nonempty X := hX_ne.to_subtype
  let _ : SecondCountableTopology (ℕ → A) := inferInstance
  let _ : MeasurableSpace (ℕ → A) := borel (ℕ → A)
  have _ : BorelSpace (ℕ → A) := ⟨rfl⟩
  let _ : MeasurableSpace X := Subtype.instMeasurableSpace
  have _ : BorelSpace X := inferInstance
  let _ : PolishSpace (ℕ → A) := by
    let _ : MetricSpace (ℕ → A) := Dynamics.oneSidedShiftMetricSpace A
    exact inferInstance
  let _ : StandardBorelSpace (ℕ → A) := inferInstance
  let _ : StandardBorelSpace X := hX_cl.measurableSet.standardBorel
  let TX : X → X := hX_inv.restrict T X X
  have hTX_cont : Continuous TX := (hT_cont.comp continuous_subtype_val).subtype_mk _
  rw [← Dynamics.coverEntropy_restrict hX_inv]
  refine le_antisymm ?_ (Dynamics.coverEntropy_nonneg TX Set.univ_nonempty)
  rw [Dynamics.variationalPrinciple_coverEntropy hTX_cont]
  refine iSup_le fun μ ↦ iSup_le fun hμ_prob ↦ iSup_le fun hμ_reg ↦ iSup_le fun hmp ↦ ?_
  rcases eq_or_lt_of_le (zero_le (a := kolmogorovSinaiEntropy TX μ)) with h0 | hpos
  · rw [← h0, EReal.coe_ennreal_zero]
  · rw [kolmogorovSinaiEntropy_def] at hpos
    obtain ⟨P, hP_lt⟩ := lt_iSup_iff.mp hpos
    obtain ⟨hP, hP_pos⟩ := lt_iSup_iff.mp hP_lt
    have hP_rpos : 0 < dynamicalPartitionEntropy TX μ P := by
      simpa using hP_pos
    obtain ⟨ν, hν_prob, hν_mp, hν_erg, _, hks_pos⟩ :=
      exists_ergodic_entropy_gt_zero_of_kolmogorovSinai_pos hTX_cont hmp hP hP_rpos
    have hna : NullSingletonClass ν :=
      ergodic_measure_atomless_of_entropy_pos hTX_cont hν_mp hν_erg hks_pos
    have : Countable X := hX_count.to_subtype
    have hcnt : (Set.univ : Set X).Countable := Set.countable_univ
    have hzero : ν Set.univ = 0 := hcnt.measure_zero ν
    exact absurd hzero (by simp)

/-- Real-valued `symEntropy` invariance for compact subshifts over `Sym` with countable symmetric
difference. -/
theorem symEntropy_eq_of_countable_symmDiff {X Y : Set (ℕ → Sym)}
    (hX_cl : IsClosed X) (hX_inv : MapsTo (shift (1 : ℕ)) X X)
    (hY_cl : IsClosed Y) (hY_inv : MapsTo (shift (1 : ℕ)) Y Y)
    (hdiff : (symmDiff X Y).Countable) :
    symEntropy X = symEntropy Y := by
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · rcases Y.eq_empty_or_nonempty with rfl | hY_ne
    · rfl
    · have hY_count : Y.Countable := by simpa [symmDiff_def] using hdiff
      rw [symEntropy_def, symEntropy_def, Dynamics.coverEntropy_empty, EReal.toReal_bot,
        symEntropy_eq_zero_of_countable hY_cl hY_inv hY_ne hY_count, EReal.toReal_zero]
  · rcases Y.eq_empty_or_nonempty with rfl | hY_ne
    · have hX_count : X.Countable := by simpa [symmDiff_def] using hdiff
      rw [symEntropy_def, symEntropy_def, Dynamics.coverEntropy_empty, EReal.toReal_bot,
        symEntropy_eq_zero_of_countable hX_cl hX_inv hX_ne hX_count, EReal.toReal_zero]
    · rw [symEntropy_def, symEntropy_def,
        coverEntropy_shift_eq_of_countable_symmDiff hX_cl hX_inv hX_ne hY_cl hY_inv hY_ne hdiff]

end Papers.arxiv_2610_03327
