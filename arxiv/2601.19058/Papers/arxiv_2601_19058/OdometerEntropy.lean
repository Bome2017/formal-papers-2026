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

public import Papers.arxiv_2601_19058.Odometer
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Zero Metric Entropy of the Dyadic Odometer

This module proves that the Kolmogorov--Sinai entropy of the dyadic odometer
$(X, T, \nu)$ vanishes: $h_\nu(T) = 0$ (Section 2, line 161 of `arXiv:2601.19058`).

## Main declarations

- `Papers.arxiv_2601_19058.kolmogorovSinaiEntropy_odometerMap_eq_zero`.

## Source correspondence

Corresponds to Section 2 (`\label{prelim}`, line 161) of `main.tex`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology symmDiff

namespace Papers.arxiv_2601_19058

private theorem lift_cylinder_finset {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (S : Finset (Set OdometerSpace))
    (hS : ∀ C ∈ S,
      C ∈ (Finpartition.ofFibers fun x : OdometerSpace ↦ fun i : Fin k₁ ↦ x i).parts) :
    ∃ S' : Finset (Set OdometerSpace),
      (∀ D ∈ S',
        D ∈ (Finpartition.ofFibers fun x : OdometerSpace ↦ fun i : Fin k₂ ↦ x i).parts) ∧
      (⋃ D ∈ S', D) = (⋃ C ∈ S, C) := by
  classical
  let PK := Finpartition.ofFibers fun x : OdometerSpace ↦ fun i : Fin k₂ ↦ x i
  refine ⟨PK.parts.filter fun D ↦ D ⊆ ⋃ C ∈ S, C,
    fun _ hD ↦ (Finset.mem_filter.mp hD).1, ?_⟩
  ext x
  simp only [Set.mem_iUnion, Finset.mem_filter]
  refine ⟨fun ⟨D, ⟨_, hDsub⟩, hxD⟩ ↦ Set.mem_iUnion₂.mp (hDsub hxD), fun hx ↦ ?_⟩
  have hDPK : ((fun z : OdometerSpace ↦ fun i : Fin k₂ ↦ z i) ⁻¹'
      {fun i : Fin k₂ ↦ x i}) ∈ PK.parts :=
    Finpartition.mem_ofFibers_parts.mpr ⟨x, rfl⟩
  refine ⟨_, ⟨hDPK, ?_⟩, rfl⟩
  obtain ⟨C, hCS, hxC⟩ := hx
  refine Set.Subset.trans ?_ (Set.subset_biUnion_of_mem hCS)
  have hC_part := hS C hCS
  rw [Finpartition.mem_ofFibers_parts] at hC_part
  obtain ⟨y, rfl⟩ := hC_part
  intro w hw
  simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Fin.forall_iff] at hxC hw ⊢
  intro j hj
  exact (hw j (lt_of_lt_of_le hj hk)).trans (hxC j hj)

private theorem exists_finpartition_approx_symmDiff
    {B : Set OdometerSpace} (hB : MeasurableSet B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (S : Finset (Set OdometerSpace)),
      (∀ C ∈ S, C ∈ (Finpartition.ofFibers fun x : OdometerSpace ↦ fun i : Fin k ↦ x i).parts) ∧
      odometerMeasure.real (B ∆ (⋃ C ∈ S, C)) < δ := by
  classical
  refine MeasurableSpace.induction_on_inter generateFrom_wordCylinder isPiSystem_wordCylinder
    (C := fun B _ ↦ ∀ {δ : ℝ}, 0 < δ → ∃ (k : ℕ) (S : Finset (Set OdometerSpace)),
      (∀ C ∈ S, C ∈ (Finpartition.ofFibers fun x : OdometerSpace ↦ fun i : Fin k ↦ x i).parts) ∧
      odometerMeasure.real (B ∆ (⋃ C ∈ S, C)) < δ)
    ?_ ?_ ?_ ?_ B hB hδ
  · intro _ hδ'
    exact ⟨0, ∅, by simp, by simpa⟩
  · rintro _ ⟨w, rfl⟩ _ hδ'
    let Pk := Finpartition.ofFibers fun x : OdometerSpace ↦ fun i : Fin w.length ↦ x i
    let C₀ : Set OdometerSpace := (fun z : OdometerSpace ↦ fun i : Fin w.length ↦ z i) ⁻¹'
      {fun i : Fin w.length ↦ (PiNat.prependWord w (fun _ ↦ false)) i}
    have hC₀_part : C₀ ∈ Pk.parts := by
      rw [Finpartition.mem_ofFibers_parts]; exact ⟨_, rfl⟩
    have hC₀_eq : C₀ = PiNat.wordCylinder w := by
      ext x
      simp only [C₀, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Fin.forall_iff,
        PiNat.mem_wordCylinder_iff]
      exact ⟨fun h i hi ↦ (h i hi).trans (PiNat.prependWord_apply_of_lt hi),
        fun h i hi ↦ (h i hi).trans (PiNat.prependWord_apply_of_lt hi).symm⟩
    refine ⟨w.length, {C₀}, fun C hC ↦ (Finset.mem_singleton.mp hC) ▸ hC₀_part, ?_⟩
    have hunion : (⋃ C ∈ ({C₀} : Finset (Set OdometerSpace)), C) = PiNat.wordCylinder w := by
      simp [hC₀_eq]
    rw [hunion, symmDiff_self, Set.bot_eq_empty, measureReal_empty]
    exact hδ'
  · intro B _ ih _ hδ'
    obtain ⟨k, S, hS, hlt⟩ := ih hδ'
    let Pk := Finpartition.ofFibers fun x : OdometerSpace ↦ fun i : Fin k ↦ x i
    refine ⟨k, Pk.parts \ S, fun C hC ↦ (Finset.mem_sdiff.mp hC).1, ?_⟩
    have hcompl_eq : (⋃ C ∈ Pk.parts \ S, C) = (⋃ C ∈ S, C)ᶜ := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_sdiff, Set.mem_compl_iff, not_exists]
      constructor
      · rintro ⟨C, ⟨hCPk, hCnS⟩, hxC⟩ D hDS hxD
        have heq : C = D := by
          by_contra hne
          exact Set.disjoint_left.mp (Pk.disjoint hCPk (hS D hDS) hne) hxC hxD
        exact hCnS (heq ▸ hDS)
      · intro hnot
        have hCPk : ((fun z : OdometerSpace ↦ fun i : Fin k ↦ z i) ⁻¹'
            {fun i : Fin k ↦ x i}) ∈ Pk.parts :=
          Finpartition.mem_ofFibers_parts.mpr ⟨x, rfl⟩
        exact ⟨_, ⟨hCPk, fun hCS ↦ hnot _ hCS rfl⟩, rfl⟩
    have hsd_compl : Bᶜ ∆ (⋃ C ∈ S, C)ᶜ = B ∆ (⋃ C ∈ S, C) := by
      ext x; simp only [symmDiff_def, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff]; tauto
    rw [hcompl_eq, hsd_compl]
    exact hlt
  · intro f hdisj hfm ih δ' hδ'
    have htsum_ne : (∑' n : ℕ, odometerMeasure (f n)) ≠ ⊤ := by
      rw [← measure_iUnion hdisj hfm]
      exact measure_ne_top odometerMeasure _
    have hsum_real : Summable fun n : ℕ ↦ odometerMeasure.real (f n) :=
      ENNReal.summable_toReal htsum_ne
    have htend : Tendsto (fun N : ℕ ↦
        (∑' n : ℕ, odometerMeasure.real (f n)) -
          ∑ n ∈ Finset.range N, odometerMeasure.real (f n)) atTop (𝓝 0) := by
      have h0 : (∑' n : ℕ, odometerMeasure.real (f n)) -
          (∑' n : ℕ, odometerMeasure.real (f n)) = 0 := sub_self _
      rw [← h0]
      exact tendsto_const_nhds.sub hsum_real.hasSum.tendsto_sum_nat
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (δ' / 2) (half_pos hδ')
    have hN' : (∑' n : ℕ, odometerMeasure.real (f n)) -
        ∑ n ∈ Finset.range N, odometerMeasure.real (f n) < δ' / 2 := by
      have hn0 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr
        (hsum_real.sum_le_tsum (Finset.range N) (fun _ _ ↦ measureReal_nonneg)))] at hn0
      exact hn0
    let δ'' : ℝ := δ' / (2 * (N + 1 : ℕ))
    have hδ'' : 0 < δ'' := div_pos hδ' (by positivity)
    choose kF SF hSF_parts hSF_lt using fun n : Fin N ↦ ih n.1 hδ''
    let K : ℕ := Finset.univ.sup kF
    choose SF' hSF'_parts hSF'_eq using fun n : Fin N ↦
      lift_cylinder_finset (Finset.le_sup (Finset.mem_univ n)) (SF n) (hSF_parts n)
    let S : Finset (Set OdometerSpace) := Finset.univ.biUnion SF'
    refine ⟨K, S, fun C hC ↦ ?_, ?_⟩
    · obtain ⟨n, _, hCn⟩ := Finset.mem_biUnion.mp hC
      exact hSF'_parts n C hCn
    · have hS_eq : (⋃ C ∈ S, C) = ⋃ n : Fin N, (⋃ C ∈ SF n, C) := by
        ext x
        simp only [S, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨C, ⟨n, hCn⟩, hxC⟩
          have hx_mem : x ∈ ⋃ D ∈ SF' n, D := Set.mem_iUnion₂.mpr ⟨C, hCn, hxC⟩
          rw [hSF'_eq n] at hx_mem
          exact ⟨n, Set.mem_iUnion₂.mp hx_mem⟩
        · rintro ⟨n, hx⟩
          have hx_mem : x ∈ ⋃ C ∈ SF n, C := Set.mem_iUnion₂.mpr hx
          rw [← hSF'_eq n] at hx_mem
          obtain ⟨C, hCn, hxC⟩ := Set.mem_iUnion₂.mp hx_mem
          exact ⟨C, ⟨n, hCn⟩, hxC⟩
      have hsd_sub : (⋃ n : ℕ, f n) ∆ (⋃ C ∈ S, C) ⊆
          (⋃ n : Fin N, (f n ∆ (⋃ C ∈ SF n, C))) ∪ (⋃ k : ℕ, f (k + N)) := by
        rw [hS_eq]
        intro x hx
        rcases hx with ⟨hxf, hxS⟩ | ⟨hxS, hxf⟩
        · obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hxf
          by_cases hmN : m < N
          · left
            refine Set.mem_iUnion.mpr ⟨⟨m, hmN⟩, Or.inl ⟨hxm, fun hxm' ↦ hxS ?_⟩⟩
            exact Set.mem_iUnion.mpr ⟨⟨m, hmN⟩, hxm'⟩
          · right
            refine Set.mem_iUnion.mpr ⟨m - N, ?_⟩
            rwa [show m - N + N = m by omega]
        · obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hxS
          left
          refine Set.mem_iUnion.mpr ⟨n, Or.inr ⟨hxn, fun hxfn ↦ hxf ?_⟩⟩
          exact Set.mem_iUnion.mpr ⟨n.1, hxfn⟩
      have htail_le : odometerMeasure.real (⋃ k : ℕ, f (k + N)) < δ' / 2 := by
        have hun_disj : Pairwise (Disjoint on fun k : ℕ ↦ f (k + N)) :=
          fun i j hij ↦ hdisj (by omega)
        have hm_eq : odometerMeasure (⋃ k : ℕ, f (k + N)) =
            ∑' k : ℕ, odometerMeasure (f (k + N)) :=
          measure_iUnion hun_disj (fun k ↦ hfm (k + N))
        have hreal_eq : odometerMeasure.real (⋃ k : ℕ, f (k + N)) =
            ∑' k : ℕ, odometerMeasure.real (f (k + N)) := by
          rw [Measure.real, hm_eq,
            ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top odometerMeasure _)]
          rfl
        have hsplit := hsum_real.sum_add_tsum_nat_add N
        linarith
      have hhead_le : odometerMeasure.real (⋃ n : Fin N, (f n ∆ (⋃ C ∈ SF n, C))) ≤
          (N : ℝ) * δ'' := by
        calc odometerMeasure.real (⋃ n : Fin N, (f n ∆ (⋃ C ∈ SF n, C)))
            ≤ ∑ n : Fin N, odometerMeasure.real (f n ∆ (⋃ C ∈ SF n, C)) :=
              measureReal_iUnion_fintype_le _
          _ ≤ ∑ _n : Fin N, δ'' := Finset.sum_le_sum fun n _ ↦ (hSF_lt n).le
          _ = (N : ℝ) * δ'' := by simp
      have hhead_lt : (N : ℝ) * δ'' ≤ δ' / 2 := by
        dsimp only [δ'']
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        push_cast
        nlinarith [hδ'.le]
      have hmon_union : odometerMeasure.real ((⋃ n : ℕ, f n) ∆ (⋃ C ∈ S, C)) ≤
          odometerMeasure.real (⋃ n : Fin N, (f n ∆ (⋃ C ∈ SF n, C))) +
            odometerMeasure.real (⋃ k : ℕ, f (k + N)) :=
        (measureReal_mono hsd_sub).trans (measureReal_union_le _ _)
      linarith

/-- The Kolmogorov–Sinai metric entropy of the dyadic odometer $(X, T, \nu)$ is zero
(`zbMATH01542660`, Theorem 4.25). -/
theorem kolmogorovSinaiEntropy_odometerMap_eq_zero :
    kolmogorovSinaiEntropy odometerMap odometerMeasure = 0 := by
  classical
  have hPk_meas : ∀ k : ℕ, ∀ A ∈
      (Finpartition.ofFibers fun x : OdometerSpace ↦ fun i : Fin k ↦ x i).parts,
      MeasurableSet A := by
    intro k A hA
    rw [Finpartition.mem_ofFibers_parts] at hA
    obtain ⟨x, rfl⟩ := hA
    have hcyl_eq : (fun z : OdometerSpace ↦ fun i : Fin k ↦ z i) ⁻¹' {fun i : Fin k ↦ x i} =
        PiNat.wordCylinder (List.ofFn fun i : Fin k ↦ x i) := by
      ext z; simp [PiNat.mem_wordCylinder_iff, funext_iff, Fin.forall_iff]
    rw [hcyl_eq]; exact (PiNat.isClopen_wordCylinder _).isOpen.measurableSet
  have hk_zero : ∀ k : ℕ, dynamicalPartitionEntropy odometerMap odometerMeasure
      (Finpartition.ofFibers fun x : OdometerSpace ↦ fun i : Fin k ↦ x i) = 0 := by
    intro k
    let Pk := Finpartition.ofFibers fun x : OdometerSpace ↦ fun i : Fin k ↦ x i
    refine le_antisymm ?_ (dynamicalPartitionEntropy_nonneg odometerMap Pk)
    have hperiod : Pk.preimage (odometerMap^[2 ^ k]) = Pk := by
      ext B
      simp only [Pk, Finpartition.mem_parts_preimage_iff, Finpartition.mem_ofFibers_parts]
      have hfix : ∀ (y : OdometerSpace) (i : Fin k), (odometerMap^[2 ^ k]) y i = y i := by
        intro y i
        have hmod := PiNat.binaryPrefixVal_odometer_iterate_mod k (2 ^ k) y
        change PiNat.binaryPrefixVal k ((odometerMap^[2 ^ k]) y) % 2 ^ k =
          (PiNat.binaryPrefixVal k y + 2 ^ k) % 2 ^ k at hmod
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (PiNat.binaryPrefixVal_lt k _),
          Nat.mod_eq_of_lt (PiNat.binaryPrefixVal_lt k _)] at hmod
        exact PiNat.binaryPrefixVal_eq_iff.mp hmod i.1 i.2
      refine ⟨?_, ?_⟩
      · rintro ⟨hB, _, ⟨y, rfl⟩, rfl⟩
        obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hB
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
        have hxy : ∀ i : Fin k, y i = x i := fun i ↦
          ((hfix x i).symm.trans (congrFun hx i)).symm
        refine ⟨x, ?_⟩
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hz; ext i
          exact (hfix z i).trans ((congrFun hz i).trans (hxy i).symm)
        · intro hz; ext i
          exact ((hfix z i).symm.trans (congrFun hz i)).trans (hxy i)
      · rintro ⟨x, rfl⟩
        have hpre_eq : (odometerMap^[2 ^ k]) ⁻¹'
            ((fun z : OdometerSpace ↦ fun i : Fin k ↦ z i) ⁻¹' {fun i : Fin k ↦ x i}) =
            (fun z : OdometerSpace ↦ fun i : Fin k ↦ z i) ⁻¹' {fun i : Fin k ↦ x i} := by
          ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
          exact ⟨fun hz ↦ funext fun i ↦ (hfix z i).symm.trans (congrFun hz i),
            fun hz ↦ funext fun i ↦ (hfix z i).trans (congrFun hz i)⟩
        refine ⟨Set.nonempty_iff_ne_empty.mp ⟨x, by simp⟩, _, ⟨x, rfl⟩, hpre_eq⟩
    have hmul_period : ∀ q : ℕ, Pk.preimage (odometerMap^[2 ^ k * q]) = Pk := by
      intro q; induction q with
      | zero => simp
      | succ q ih =>
        have hcomp : Pk.preimage (odometerMap^[2 ^ k * (q + 1)]) =
            (Pk.preimage (odometerMap^[2 ^ k])).preimage (odometerMap^[2 ^ k * q]) := by
          ext B
          simp only [Finpartition.mem_parts_preimage_iff]
          constructor
          · rintro ⟨hB, C, hC, rfl⟩
            have hne : (odometerMap^[2 ^ k]) ⁻¹' C ≠ ∅ := by
              intro hemp; apply hB; ext z
              simp only [Set.mem_preimage, Nat.mul_succ, add_comm, Function.iterate_add_apply]
              have : (odometerMap^[2 ^ k * q]) z ∈ (odometerMap^[2 ^ k]) ⁻¹' C ↔ False := by
                rw [hemp]; simp
              simpa using this
            refine ⟨hB, (odometerMap^[2 ^ k]) ⁻¹' C, ⟨hne, C, hC, rfl⟩, ?_⟩
            ext z; simp [Nat.mul_succ, add_comm, Function.iterate_add_apply]
          · rintro ⟨hB, D, ⟨_, C, hC, rfl⟩, rfl⟩
            refine ⟨hB, C, hC, ?_⟩
            ext z; simp [Nat.mul_succ, add_comm, Function.iterate_add_apply]
        rw [hcomp, hperiod, ih]
    have hiter_period : ∀ m : ℕ, Pk.preimage (odometerMap^[m]) =
        Pk.preimage (odometerMap^[m % 2 ^ k]) := by
      intro m
      have hm_eq : m = 2 ^ k * (m / 2 ^ k) + m % 2 ^ k :=
        (Nat.div_add_mod m (2 ^ k)).symm
      have hcomp : Pk.preimage (odometerMap^[2 ^ k * (m / 2 ^ k) + m % 2 ^ k]) =
          (Pk.preimage (odometerMap^[2 ^ k * (m / 2 ^ k)])).preimage (odometerMap^[m % 2 ^ k]) := by
        ext B; simp only [Finpartition.mem_parts_preimage_iff]
        constructor
        · rintro ⟨hB, C, hC, rfl⟩
          have hne : (odometerMap^[2 ^ k * (m / 2 ^ k)]) ⁻¹' C ≠ ∅ := by
            intro hemp; apply hB; ext z
            have : (odometerMap^[m % 2 ^ k]) z ∈
                (odometerMap^[2 ^ k * (m / 2 ^ k)]) ⁻¹' C ↔ False := by rw [hemp]; simp
            simpa [Function.iterate_add_apply] using this
          refine ⟨hB, _, ⟨hne, C, hC, rfl⟩, ?_⟩
          ext z; simp [Function.iterate_add_apply]
        · rintro ⟨hB, D, ⟨_, C, hC, rfl⟩, rfl⟩
          refine ⟨hB, C, hC, ?_⟩
          ext z; simp [Function.iterate_add_apply]
      conv_lhs => rw [hm_eq]
      rw [hcomp, hmul_period]
    have hcard_le : ∀ n : ℕ, (Pk.dynamicalRefinement odometerMap (n + 1)).parts.card ≤
        (Pk.dynamicalRefinement odometerMap (2 ^ k)).parts.card := by
      intro n
      have hle_pre : ∀ r < 2 ^ k,
          Pk.dynamicalRefinement odometerMap (2 ^ k) ≤ Pk.preimage (odometerMap^[r]) := by
        intro r hr
        have hsplit : 2 ^ k = r + (1 + (2 ^ k - r - 1)) := by omega
        rw [hsplit, Pk.dynamicalRefinement_add odometerMap r (1 + (2 ^ k - r - 1))]
        refine inf_le_right.trans (Finpartition.preimage_mono ?_ _)
        rw [Pk.dynamicalRefinement_add odometerMap 1 (2 ^ k - r - 1), Pk.dynamicalRefinement_one]
        exact inf_le_left
      have hle_ref : Pk.dynamicalRefinement odometerMap (2 ^ k) ≤
          Pk.dynamicalRefinement odometerMap (n + 1) := by
        induction n with
        | zero =>
          rw [Pk.dynamicalRefinement_one]
          simpa using hle_pre 0 (Nat.two_pow_pos k)
        | succ m ih =>
          rw [Pk.dynamicalRefinement_add odometerMap (m + 1) 1, Pk.dynamicalRefinement_one]
          refine le_inf ih ?_
          rw [hiter_period (m + 1)]
          exact hle_pre ((m + 1) % 2 ^ k) (Nat.mod_lt _ (Nat.two_pow_pos k))
      let g : Set OdometerSpace → Set OdometerSpace := fun B ↦
        if h : ∃ C' ∈ (Pk.dynamicalRefinement odometerMap (n + 1)).parts, B ⊆ C'
        then h.choose else ∅
      have hsub_img : (Pk.dynamicalRefinement odometerMap (n + 1)).parts ⊆
          (Pk.dynamicalRefinement odometerMap (2 ^ k)).parts.image g := by
        intro C hC
        obtain ⟨x, hxC⟩ :=
          Set.nonempty_iff_ne_empty.mpr ((Pk.dynamicalRefinement odometerMap (n + 1)).ne_bot hC)
        have hmem_sup : x ∈ (Pk.dynamicalRefinement odometerMap (2 ^ k)).parts.sup id := by
          rw [(Pk.dynamicalRefinement odometerMap (2 ^ k)).sup_parts]; exact Set.mem_univ x
        rw [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion] at hmem_sup
        obtain ⟨B, hB, hxB⟩ := hmem_sup
        have hBC : B ⊆ C := by
          obtain ⟨C', hC', hBC'⟩ := hle_ref hB
          have heq : C = C' := by
            by_contra hne
            exact Set.disjoint_left.mp
              ((Pk.dynamicalRefinement odometerMap (n + 1)).disjoint hC hC' hne) hxC (hBC' hxB)
          rwa [heq]
        have hex : ∃ C' ∈ (Pk.dynamicalRefinement odometerMap (n + 1)).parts, B ⊆ C' :=
          ⟨C, hC, hBC⟩
        refine Finset.mem_image.mpr ⟨B, hB, ?_⟩
        have hg : g B = hex.choose := by
          by_cases h : ∃ C' ∈ (Pk.dynamicalRefinement odometerMap (n + 1)).parts, B ⊆ C'
          · simp only [g, h, ↓reduceDIte]
          · exact absurd hex h
        rw [hg]
        obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr
          ((Pk.dynamicalRefinement odometerMap (2 ^ k)).ne_bot hB)
        by_contra hne
        exact Set.disjoint_left.mp
          ((Pk.dynamicalRefinement odometerMap (n + 1)).disjoint hex.choose_spec.1 hC hne)
          (hex.choose_spec.2 hy) (hBC hy)
      exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
    have ht : Tendsto (fun m : ℕ ↦
        Real.log ((Pk.dynamicalRefinement odometerMap (2 ^ k)).parts.card : ℝ) / ((m + 1 : ℕ) : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine ge_of_tendsto ht (Eventually.of_forall fun m ↦ ?_)
    have hbdd : BddBelow ((fun r : ℕ ↦
        partitionEntropy odometerMeasure (Pk.dynamicalRefinement odometerMap r) / (r : ℝ)) ''
        Set.Ici 1) :=
      ⟨0, by rintro _ ⟨r, _, rfl⟩
             exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg r)⟩
    rw [dynamicalPartitionEntropy_def]
    refine (csInf_le hbdd ⟨m + 1, Set.mem_Ici.mpr (by omega), rfl⟩).trans ?_
    dsimp only
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine (partitionEntropy_le_log_card
      (fun _ hA ↦ Pk.measurableSet_of_mem_dynamicalRefinement (hPk_meas k)
        odometerMap.continuous.measurable (m + 1) hA)).trans ?_
    have huniv_ne : (Set.univ : Set OdometerSpace) ≠ ⊥ := by simp
    have hpos_card : 0 < ((Pk.dynamicalRefinement odometerMap (m + 1)).parts.card : ℝ) :=
      Nat.cast_pos.mpr
        ((Pk.dynamicalRefinement odometerMap (m + 1)).parts_nonempty huniv_ne).card_pos
    exact Real.log_le_log hpos_card (Nat.cast_le.mpr (hcard_le m))
  refine le_antisymm ?_ bot_le
  rw [kolmogorovSinaiEntropy_def]
  refine iSup₂_le fun R hR ↦ ?_
  suffices h0 : dynamicalPartitionEntropy odometerMap odometerMeasure R = 0 by
    rw [h0, ENNReal.ofReal_zero]
  refine le_antisymm ?_ (dynamicalPartitionEntropy_nonneg odometerMap R)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  rw [zero_add]
  have huniv_ne : (Set.univ : Set OdometerSpace) ≠ ⊥ := by simp
  have hcard_pos : 0 < (R.parts.card : ℝ) := Nat.cast_pos.mpr (R.parts_nonempty huniv_ne).card_pos
  let ε' : ℝ := ε / (R.parts.card : ℝ)
  have hε' : 0 < ε' := div_pos hε hcard_pos
  obtain ⟨δ, hδ_pos, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      Real.continuous_negMulLog.continuousOn) (ε' / 6) (by linarith)
  choose kB SB hSB_parts hSB_lt using fun B : R.parts ↦
    exists_finpartition_approx_symmDiff (hR B.1 B.2) hδ_pos
  let K : ℕ := Finset.univ.sup kB
  let PK := Finpartition.ofFibers fun x : OdometerSpace ↦ fun i : Fin K ↦ x i
  have hprob_le_one : ∀ E : Set OdometerSpace, odometerMeasure.real E ≤ 1 := fun E ↦
    (measureReal_mono (Set.subset_univ E)).trans_eq (by simp [Measure.real])
  have hnegMulLog_nonneg : ∀ E : Set OdometerSpace, 0 ≤ Real.negMulLog (odometerMeasure.real E) :=
    fun E ↦ Real.negMulLog_nonneg measureReal_nonneg (hprob_le_one E)
  have hbipart_meas : ∀ E : Set OdometerSpace, MeasurableSet E →
      ∀ A ∈ (Finpartition.bipartition E).parts, MeasurableSet A := by
    intro E hE A hA
    simp only [Finpartition.parts_bipartition, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton] at hA
    rcases hA.2 with rfl | rfl
    · exact hE
    · exact hE.compl
  have hlt_each (B : R.parts) :
      condPartitionEntropy odometerMeasure (Finpartition.bipartition B.1) PK < ε' := by
    obtain ⟨TB, hTB_parts, hTB_eq⟩ :=
      lift_cylinder_finset (Finset.le_sup (Finset.mem_univ B)) (SB B) (hSB_parts B)
    let AB := ⋃ D ∈ TB, D
    have hAB_meas : MeasurableSet AB :=
      MeasurableSet.biUnion (Finset.countable_toSet TB) fun D hD ↦ hPk_meas K D (hTB_parts D hD)
    have hB_meas : MeasurableSet B.1 := hR B.1 B.2
    have href : PK ≤ Finpartition.bipartition AB := by
      intro D hDPK
      obtain ⟨x, hxD⟩ := Set.nonempty_iff_ne_empty.mpr (PK.ne_bot hDPK)
      by_cases hDTB : D ∈ TB
      · have hxAB : x ∈ AB := Set.mem_iUnion₂.mpr ⟨D, hDTB, hxD⟩
        refine ⟨AB, ?_, fun z hz ↦ Set.mem_iUnion₂.mpr ⟨D, hDTB, hz⟩⟩
        rw [Finpartition.parts_bipartition, Set.bot_eq_empty, Finset.mem_erase,
          Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ by simp [h] at hxAB, Or.inl rfl⟩
      · have hxABc : x ∈ ABᶜ := by
          intro hxAB
          obtain ⟨D', hD'TB, hxD'⟩ := Set.mem_iUnion₂.mp hxAB
          have heq : D = D' := by
            by_contra hne
            exact Set.disjoint_left.mp (PK.disjoint hDPK (hTB_parts D' hD'TB) hne) hxD hxD'
          exact hDTB (heq ▸ hD'TB)
        refine ⟨ABᶜ, ?_, fun z hzD hzAB ↦ hDTB ?_⟩
        · rw [Finpartition.parts_bipartition, Set.bot_eq_empty, Finset.mem_erase,
            Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h ↦ by simp [h] at hxABc, Or.inr rfl⟩
        · obtain ⟨D', hD'TB, hzD'⟩ := Set.mem_iUnion₂.mp hzAB
          have heq : D = D' := by
            by_contra hne
            exact Set.disjoint_left.mp (PK.disjoint hDPK (hTB_parts D' hD'TB) hne) hzD hzD'
          rwa [heq]
    have hmono := condPartitionEntropy_mono_right (μ := odometerMeasure)
      (P := Finpartition.bipartition B.1) (hbipart_meas B.1 hB_meas) (hPk_meas K) href
    have hreal_lt : odometerMeasure.real (B.1 ∆ AB) < δ := by
      simpa [AB, hTB_eq] using hSB_lt B
    have hB_sdiff_lt : odometerMeasure.real (B.1 \ AB) < δ :=
      (measureReal_mono fun _ hx ↦ Or.inl hx).trans_lt hreal_lt
    have hAB_sdiff_lt : odometerMeasure.real (AB \ B.1) < δ :=
      (measureReal_mono fun _ hx ↦ Or.inr hx).trans_lt hreal_lt
    have hclose : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → |x - y| < δ →
        Real.negMulLog x < Real.negMulLog y + ε' / 6 := by
      intro x y hx0 hx1 hy0 hy1 hxy
      have hd := hunif x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ (by rwa [Real.dist_eq])
      rw [Real.dist_eq] at hd
      linarith [(le_abs_self _).trans_lt hd]
    have h1 : Real.negMulLog (odometerMeasure.real (B.1 ∩ AB)) <
        Real.negMulLog (odometerMeasure.real B.1) + ε' / 6 := by
      refine hclose _ _ measureReal_nonneg (hprob_le_one _) measureReal_nonneg (hprob_le_one _) ?_
      have heq : odometerMeasure.real B.1 =
          odometerMeasure.real (B.1 ∩ AB) + odometerMeasure.real (B.1 \ AB) := by
        have hm := measure_union (μ := odometerMeasure) disjoint_inf_sdiff (hB_meas.diff hAB_meas)
        rw [Set.inter_union_sdiff] at hm
        simpa [Measure.real] using congrArg ENNReal.toReal hm |>.trans
          (ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _))
      rw [abs_of_nonpos (by linarith [measureReal_nonneg (μ := odometerMeasure) (s := B.1 \ AB)]),
        neg_sub]
      linarith
    have h2 : Real.negMulLog (odometerMeasure.real (B.1ᶜ ∩ ABᶜ)) ≤
        Real.negMulLog (odometerMeasure.real B.1ᶜ) + ε' / 6 := by
      refine (hclose _ _ measureReal_nonneg (hprob_le_one _)
        measureReal_nonneg (hprob_le_one _) ?_).le
      have heq : odometerMeasure.real B.1ᶜ =
          odometerMeasure.real (B.1ᶜ ∩ ABᶜ) + odometerMeasure.real (AB \ B.1) := by
        have hdisj : Disjoint (B.1ᶜ ∩ ABᶜ) (AB \ B.1) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1
        have hun : (B.1ᶜ ∩ ABᶜ) ∪ (AB \ B.1) = B.1ᶜ := by
          ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
          tauto
        have hm := measure_union (μ := odometerMeasure) hdisj (hAB_meas.diff hB_meas)
        rw [hun] at hm
        simpa [Measure.real] using congrArg ENNReal.toReal hm |>.trans
          (ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _))
      rw [abs_of_nonpos (by linarith [measureReal_nonneg (μ := odometerMeasure) (s := AB \ B.1)]),
        neg_sub]
      linarith
    have h3 : Real.negMulLog (odometerMeasure.real (B.1 \ AB)) ≤ ε' / 6 := by
      have := (hclose _ 0 measureReal_nonneg (hprob_le_one _) le_rfl zero_le_one
        (by simpa [abs_of_nonneg measureReal_nonneg] using hB_sdiff_lt)).le
      simpa using this
    have h4 : Real.negMulLog (odometerMeasure.real (AB \ B.1)) ≤ ε' / 6 := by
      have := (hclose _ 0 measureReal_nonneg (hprob_le_one _) le_rfl zero_le_one
        (by simpa [abs_of_nonneg measureReal_nonneg] using hAB_sdiff_lt)).le
      simpa using this
    have h5 : Real.negMulLog (odometerMeasure.real B.1) ≤
        Real.negMulLog (odometerMeasure.real AB) + ε' / 6 := by
      refine (hclose _ _ measureReal_nonneg (hprob_le_one _)
        measureReal_nonneg (hprob_le_one _) ?_).le
      have hB_le : odometerMeasure.real B.1 ≤
          odometerMeasure.real AB + odometerMeasure.real (B.1 \ AB) := by
        calc odometerMeasure.real B.1
            ≤ odometerMeasure.real (AB ∪ (B.1 \ AB)) := measureReal_mono fun z hz ↦ by
              by_cases h : z ∈ AB <;> simp_all
          _ ≤ odometerMeasure.real AB + odometerMeasure.real (B.1 \ AB) :=
              measureReal_union_le _ _
      have hAB_le : odometerMeasure.real AB ≤
          odometerMeasure.real B.1 + odometerMeasure.real (AB \ B.1) := by
        calc odometerMeasure.real AB
            ≤ odometerMeasure.real (B.1 ∪ (AB \ B.1)) := measureReal_mono fun z hz ↦ by
              by_cases h : z ∈ B.1 <;> simp_all
          _ ≤ odometerMeasure.real B.1 + odometerMeasure.real (AB \ B.1) :=
              measureReal_union_le _ _
      rw [abs_lt]; constructor <;> linarith
    have h6 : Real.negMulLog (odometerMeasure.real B.1ᶜ) ≤
        Real.negMulLog (odometerMeasure.real ABᶜ) + ε' / 6 := by
      refine (hclose _ _ measureReal_nonneg (hprob_le_one _)
        measureReal_nonneg (hprob_le_one _) ?_).le
      have hBc_le : odometerMeasure.real B.1ᶜ ≤
          odometerMeasure.real ABᶜ + odometerMeasure.real (AB \ B.1) := by
        calc odometerMeasure.real B.1ᶜ
            ≤ odometerMeasure.real (ABᶜ ∪ (AB \ B.1)) := measureReal_mono fun z hz ↦ by
              by_cases h : z ∈ AB <;> simp_all
          _ ≤ odometerMeasure.real ABᶜ + odometerMeasure.real (AB \ B.1) :=
              measureReal_union_le _ _
      have hABc_le : odometerMeasure.real ABᶜ ≤
          odometerMeasure.real B.1ᶜ + odometerMeasure.real (B.1 \ AB) := by
        calc odometerMeasure.real ABᶜ
            ≤ odometerMeasure.real (B.1ᶜ ∪ (B.1 \ AB)) := measureReal_mono fun z hz ↦ by
              by_cases h : z ∈ B.1 <;> simp_all
          _ ≤ odometerMeasure.real B.1ᶜ + odometerMeasure.real (B.1 \ AB) :=
              measureReal_union_le _ _
      rw [abs_lt]; constructor <;> linarith
    have hinf_le : partitionEntropy odometerMeasure
        (Finpartition.bipartition B.1 ⊓ Finpartition.bipartition AB) ≤
        Real.negMulLog (odometerMeasure.real (B.1 ∩ AB)) +
        Real.negMulLog (odometerMeasure.real (B.1 \ AB)) +
        Real.negMulLog (odometerMeasure.real (AB \ B.1)) +
        Real.negMulLog (odometerMeasure.real (B.1ᶜ ∩ ABᶜ)) := by
      rw [partitionEntropy_def]
      let four : Finset (Set OdometerSpace) := {B.1 ∩ AB, B.1 \ AB, AB \ B.1, B.1ᶜ ∩ ABᶜ}
      have hsub_four :
          (Finpartition.bipartition B.1 ⊓ Finpartition.bipartition AB).parts ⊆ four := by
        intro C hC
        simp only [Finpartition.parts_inf, Finpartition.parts_bipartition, Set.bot_eq_empty,
          Finset.mem_erase, Finset.mem_image, Finset.mem_product, Prod.exists, Finset.mem_insert,
          Finset.mem_singleton] at hC
        obtain ⟨_, X, Y, ⟨⟨_, hX⟩, ⟨_, hY⟩⟩, rfl⟩ := hC
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · have heq : B.1 ∩ ABᶜ = B.1 \ AB := by ext x; simp
          rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · have heq : B.1ᶜ ∩ AB = AB \ B.1 := by ext x; simp [and_comm]
          rw [heq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hsum_ins : ∀ (a : Set OdometerSpace) (s : Finset (Set OdometerSpace)),
          ∑ C ∈ insert a s, Real.negMulLog (odometerMeasure.real C) ≤
            Real.negMulLog (odometerMeasure.real a) +
              ∑ C ∈ s, Real.negMulLog (odometerMeasure.real C) := by
        intro a s
        by_cases ha : a ∈ s
        · rw [Finset.insert_eq_of_mem ha]
          exact le_add_of_nonneg_left (hnegMulLog_nonneg a)
        · rw [Finset.sum_insert ha]
      have hsum_four : ∑ C ∈ four, Real.negMulLog (odometerMeasure.real C) ≤
          Real.negMulLog (odometerMeasure.real (B.1 ∩ AB)) +
          Real.negMulLog (odometerMeasure.real (B.1 \ AB)) +
          Real.negMulLog (odometerMeasure.real (AB \ B.1)) +
          Real.negMulLog (odometerMeasure.real (B.1ᶜ ∩ ABᶜ)) := by
        dsimp only [four]
        calc ∑ C ∈ insert (B.1 ∩ AB) (insert (B.1 \ AB) (insert (AB \ B.1) {B.1ᶜ ∩ ABᶜ})),
              Real.negMulLog (odometerMeasure.real C)
            ≤ Real.negMulLog (odometerMeasure.real (B.1 ∩ AB)) +
                ∑ C ∈ insert (B.1 \ AB) (insert (AB \ B.1) {B.1ᶜ ∩ ABᶜ}),
                  Real.negMulLog (odometerMeasure.real C) := hsum_ins _ _
          _ ≤ Real.negMulLog (odometerMeasure.real (B.1 ∩ AB)) +
                (Real.negMulLog (odometerMeasure.real (B.1 \ AB)) +
                  ∑ C ∈ insert (AB \ B.1) {B.1ᶜ ∩ ABᶜ}, Real.negMulLog (odometerMeasure.real C)) :=
              add_le_add le_rfl (hsum_ins _ _)
          _ ≤ Real.negMulLog (odometerMeasure.real (B.1 ∩ AB)) +
                (Real.negMulLog (odometerMeasure.real (B.1 \ AB)) +
                  (Real.negMulLog (odometerMeasure.real (AB \ B.1)) +
                    Real.negMulLog (odometerMeasure.real (B.1ᶜ ∩ ABᶜ)))) :=
              add_le_add le_rfl (add_le_add le_rfl
                (by simpa using hsum_ins (AB \ B.1) {B.1ᶜ ∩ ABᶜ}))
          _ = Real.negMulLog (odometerMeasure.real (B.1 ∩ AB)) +
                Real.negMulLog (odometerMeasure.real (B.1 \ AB)) +
                Real.negMulLog (odometerMeasure.real (AB \ B.1)) +
                Real.negMulLog (odometerMeasure.real (B.1ᶜ ∩ ABᶜ)) := by ring
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_four
        fun C _ _ ↦ hnegMulLog_nonneg C).trans hsum_four
    have hbipart_eq : partitionEntropy odometerMeasure (Finpartition.bipartition AB) =
        Real.negMulLog (odometerMeasure.real AB) + Real.negMulLog (odometerMeasure.real ABᶜ) := by
      rw [partitionEntropy_def, Finpartition.parts_bipartition, Set.bot_eq_empty]
      by_cases hAB_empty : AB = ∅
      · rw [hAB_empty, Set.compl_empty, Finset.erase_insert (by simp [Set.empty_ne_univ])]
        simp [Measure.real]
      · by_cases hAB_univ : AB = Set.univ
        · rw [hAB_univ]; simp [Measure.real]
        · have hABc_empty : ABᶜ ≠ ∅ := fun h ↦ hAB_univ (compl_empty_iff.mp h)
          have hne_sets : AB ≠ ABᶜ := fun h ↦ hAB_empty (by
            ext x; have := Set.ext_iff.mp h x; simp at this)
          have herase : ({AB, ABᶜ} : Finset (Set OdometerSpace)).erase ∅ = {AB, ABᶜ} :=
            Finset.erase_eq_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨Ne.symm hAB_empty, Ne.symm hABc_empty⟩)
          rw [herase, Finset.sum_pair hne_sets]
    have h4' :
        Real.negMulLog (odometerMeasure.real (B.1 ∩ AB)) +
        Real.negMulLog (odometerMeasure.real (B.1 \ AB)) +
        Real.negMulLog (odometerMeasure.real (AB \ B.1)) +
        Real.negMulLog (odometerMeasure.real (B.1ᶜ ∩ ABᶜ)) <
        Real.negMulLog (odometerMeasure.real B.1) +
        Real.negMulLog (odometerMeasure.real B.1ᶜ) + 4 * (ε' / 6) := by
      linarith [h1, h2, h3, h4]
    have h2' :
        Real.negMulLog (odometerMeasure.real B.1) +
        Real.negMulLog (odometerMeasure.real B.1ᶜ) ≤
        Real.negMulLog (odometerMeasure.real AB) +
        Real.negMulLog (odometerMeasure.real ABᶜ) + 2 * (ε' / 6) := by
      linarith [h5, h6]
    have hinf_lt' :
        partitionEntropy odometerMeasure
          (Finpartition.bipartition B.1 ⊓ Finpartition.bipartition AB) <
        Real.negMulLog (odometerMeasure.real AB) +
        Real.negMulLog (odometerMeasure.real ABᶜ) + ε' := by
      calc partitionEntropy odometerMeasure
              (Finpartition.bipartition B.1 ⊓ Finpartition.bipartition AB)
          ≤ Real.negMulLog (odometerMeasure.real (B.1 ∩ AB)) +
            Real.negMulLog (odometerMeasure.real (B.1 \ AB)) +
            Real.negMulLog (odometerMeasure.real (AB \ B.1)) +
            Real.negMulLog (odometerMeasure.real (B.1ᶜ ∩ ABᶜ)) := hinf_le
        _ < Real.negMulLog (odometerMeasure.real B.1) +
            Real.negMulLog (odometerMeasure.real B.1ᶜ) + 4 * (ε' / 6) := h4'
        _ ≤ Real.negMulLog (odometerMeasure.real AB) +
            Real.negMulLog (odometerMeasure.real ABᶜ) + 2 * (ε' / 6) + 4 * (ε' / 6) :=
            add_le_add h2' le_rfl
        _ = Real.negMulLog (odometerMeasure.real AB) +
            Real.negMulLog (odometerMeasure.real ABᶜ) + ε' := by ring
    rw [condPartitionEntropy_def, condPartitionEntropy_def, hbipart_eq] at hmono
    rw [condPartitionEntropy_def]
    exact hmono.trans_lt (sub_lt_iff_lt_add'.mpr hinf_lt')
  let Q_fin : Finset R.parts → Finpartition (Set.univ : Set OdometerSpace) := fun s ↦
    s.inf fun B ↦ Finpartition.bipartition B.1
  have hQ_meas : ∀ s : Finset R.parts, ∀ A ∈ (Q_fin s).parts, MeasurableSet A := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro A hA
      simp only [Q_fin, Finset.inf_empty, Finpartition.parts_top huniv_ne,
        Finset.mem_singleton] at hA
      subst hA; exact MeasurableSet.univ
    | @insert B s hB_not_mem ih =>
      intro A hA
      simp only [Q_fin, Finset.inf_insert] at hA
      exact Finpartition.measurableSet_of_mem_inf (hbipart_meas B.1 (hR B.1 B.2)) ih hA
  have hQ_le_R : Q_fin Finset.univ ≤ R := by
    intro C hC
    obtain ⟨x, hxC⟩ := Set.nonempty_iff_ne_empty.mpr ((Q_fin Finset.univ).ne_bot hC)
    have hmem_sup : x ∈ R.parts.sup id := by rw [R.sup_parts]; exact Set.mem_univ x
    rw [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion] at hmem_sup
    obtain ⟨B, hB, hxB⟩ := hmem_sup
    refine ⟨B, hB, ?_⟩
    have hle_bipart : Q_fin Finset.univ ≤
        (Finpartition.bipartition B : Finpartition (Set.univ : Set OdometerSpace)) :=
      Finset.inf_le (f := fun b : R.parts ↦
        (Finpartition.bipartition b.1 : Finpartition (Set.univ : Set OdometerSpace)))
        (Finset.mem_univ (⟨B, hB⟩ : R.parts))
    obtain ⟨D, hD, hCD⟩ := hle_bipart hC
    simp only [Finpartition.parts_bipartition, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton] at hD
    rcases hD.2 with rfl | rfl
    · exact hCD
    · exact False.elim (hCD hxC hxB)
  have hcond_sum : ∀ s : Finset R.parts,
      condPartitionEntropy odometerMeasure (Q_fin s) PK ≤
        ∑ B ∈ s, condPartitionEntropy odometerMeasure (Finpartition.bipartition B.1) PK := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp [Q_fin, condPartitionEntropy_eq_zero_of_le odometerMeasure le_top]
    | @insert B s hB_not_mem ih =>
      simp only [Q_fin, Finset.inf_insert, Finset.sum_insert hB_not_mem]
      exact (condPartitionEntropy_inf_le_add (hbipart_meas B.1 (hR B.1 B.2))
        (hQ_meas s) (hPk_meas K)).trans (add_le_add_right ih _)
  have hcond_R_le : condPartitionEntropy odometerMeasure R PK ≤
      condPartitionEntropy odometerMeasure (Q_fin Finset.univ) PK := by
    rw [condPartitionEntropy_def, condPartitionEntropy_def]
    refine sub_le_sub_right (partitionEntropy_anti (fun _ ↦
      Finpartition.measurableSet_of_mem_inf (hQ_meas Finset.univ) (hPk_meas K))
      (inf_le_inf_right PK hQ_le_R)) _
  have hcond_lt : condPartitionEntropy odometerMeasure R PK < ε := by
    let _ : Nonempty R.parts := Finset.Nonempty.coe_sort (R.parts_nonempty huniv_ne)
    have hsum_lt : ∑ B : R.parts,
        condPartitionEntropy odometerMeasure (Finpartition.bipartition B.1) PK < ε :=
      (sum_lt_sum_of_nonempty univ_nonempty fun B _ ↦ hlt_each B).trans_eq (by
        rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne'])
    exact hcond_R_le.trans_lt ((hcond_sum Finset.univ).trans_lt hsum_lt)
  have hle_add := measurePreserving_odometerMap.dynamicalPartitionEntropy_le_add (hPk_meas K) hR
  rw [hk_zero K, zero_add] at hle_add
  linarith

end Papers.arxiv_2601_19058
