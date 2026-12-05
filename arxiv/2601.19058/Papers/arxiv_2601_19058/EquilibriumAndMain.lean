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

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ErgodicDisintegration
public import Papers.arxiv_2601_19058.GreedyDecomposition

/-!
# Existence and Uniqueness of Equilibrium State and Failure of Very Weak Gibbs
(Theorems `\label{exist}`, `\label{one}`, and `\label{thm2}`)

This module completes the formalization of Arantha Ranu, *Failure of the Gibbs inequality for
continuous potentials* (`arXiv:2601.19058`), proving Theorems `\label{exist}`, `\label{one}`,
and `\label{thm2}`:

1. **Theorem 5.5 (`\label{exist}`)**: `topologicalPressure_potentialPsi`
   ($P(\psi) = -2\mu([\beta]_Z)$) and `isEquilibriumState_mu_potentialPsi` ($\mu = \Phi_* \nu$ is
   an equilibrium state of $\psi$ on $(Z, \sigma)$).
2. **Theorem 5.8 (`\label{one}`)**: `unique_ergodic_equilibriumState_potentialPsi` and
   `unique_equilibriumState_potentialPsi` — every equilibrium state of $\psi$ on $(Z, \sigma)$
   equals $\mu$.
3. **Theorem 1.2 (`\label{thm2}`)**: `pushforwardMeasure_cyl_allBeta_gt_inv_two_pow`,
   `gibbs_ratio_allBeta_gt`, and
   `exists_continuous_potential_unique_equilibrium_violating_veryWeakGibbs` — the continuous
   potential $\psi$ has $\mu$ as its unique equilibrium state, yet $\mu$ violates the very weak
   Gibbs inequality at the fixed point $o = \overline{\beta}$.

## Main declarations

- `Papers.arxiv_2601_19058.topologicalPressure_potentialPsi`,
- `Papers.arxiv_2601_19058.isEquilibriumState_mu_potentialPsi`,
- `Papers.arxiv_2601_19058.unique_ergodic_equilibriumState_potentialPsi`,
- `Papers.arxiv_2601_19058.unique_equilibriumState_potentialPsi`,
- `Papers.arxiv_2601_19058.pushforwardMeasure_cyl_allBeta_gt_inv_two_pow`,
- `Papers.arxiv_2601_19058.gibbs_ratio_allBeta_gt`,
- `Papers.arxiv_2601_19058.exists_continuous_potential_unique_equilibrium_violating_veryWeakGibbs`.

## Source correspondence

Corresponds to Section 1 (Theorem `\label{thm2}`) and Section 5 (Theorems `\label{exist}` and
`\label{one}`) of `main.tex`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set SymbolicDynamics.FullShift
open scoped ENNReal Topology

namespace Papers.arxiv_2601_19058

/-! ### 1. Theorem `\label{exist}`: Pressure and Existence of Equilibrium State `μ` -/

private lemma measureFreeEnergy_pushforwardMeasure_potentialPsi :
    Dynamics.measureFreeEnergy fullShiftMap potentialPsi pushforwardMeasure =
      -2 * pushforwardMeasure.real (wordCyl [true]) := by
  rw [Dynamics.measureFreeEnergy_def, kolmogorovSinaiEntropy_fullShiftMap_pushforwardMeasure,
    ENNReal.toReal_zero, zero_add, integral_potentialPsi_pushforwardMeasure]

/-- **Theorem 5.5 (`\label{exist}`, part 1)**: The topological pressure of $\psi$ on $(Z, \sigma)$
equals $P(\psi) = -2\mu([\beta]_Z)$. -/
theorem topologicalPressure_potentialPsi :
    Dynamics.topologicalPressure fullShiftMap potentialPsi Set.univ =
      ((-2 * pushforwardMeasure.real (wordCyl [true]) : ℝ) : EReal) := by
  let μβ := pushforwardMeasure.real (wordCyl [true])
  have hle : Dynamics.topologicalPressure fullShiftMap potentialPsi Set.univ ≤
      ((-2 * μβ : ℝ) : EReal) := by
    refine topologicalPressure_fullShift_le_of_cylinder_sum_le continuous_potentialPsi
      (C := Real.exp 36) (Real.exp_pos 36) fun n hn ↦
      ⟨sentinelConfig, sentinelConfig_mem_wordCyl, ?_⟩
    calc ∑ W : Fin n → Bool,
          Real.exp (birkhoffSum fullShiftMap potentialPsi n (sentinelConfig W))
        ≤ 2 * Real.exp 36 * ((1 : ℝ) / 2) ^ 1 * Real.exp (-2 * μβ * (n : ℝ)) :=
          sum_exp_birkhoffSum_potentialPsi_sentinelConfig_le hn Finset.univ
            fun W _ ↦ (greedyNumPieces_spec hn W).1
      _ = Real.exp 36 * Real.exp ((n : ℝ) * (-2 * μβ)) := by ring_nf
  have hge : ((-2 * μβ : ℝ) : EReal) ≤
      Dynamics.topologicalPressure fullShiftMap potentialPsi Set.univ := by
    rw [← measureFreeEnergy_pushforwardMeasure_potentialPsi]
    exact measureFreeEnergy_le_topologicalPressure_fullShift continuous_potentialPsi
      measurePreserving_fullShiftMap_pushforwardMeasure
  exact le_antisymm hle hge

/-- **Theorem 5.5 (`\label{exist}`, part 2)**: The measure $\mu = \Phi_* \nu$ is an equilibrium
state of $\psi$ on $(Z, \sigma)$. -/
theorem isEquilibriumState_mu_potentialPsi :
    Dynamics.IsEquilibriumState fullShiftMap potentialPsi pushforwardMeasure := by
  rw [Dynamics.isEquilibriumState_iff]
  refine ⟨inferInstance, measurePreserving_fullShiftMap_pushforwardMeasure,
    continuous_potentialPsi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    kolmogorovSinaiEntropy_fullShift_ne_top measurePreserving_fullShiftMap_pushforwardMeasure, ?_⟩
  rw [topologicalPressure_potentialPsi, measureFreeEnergy_pushforwardMeasure_potentialPsi]

/-! ### 2. Theorem `\label{one}`: Uniqueness of the Equilibrium State `μ` -/

private lemma preimage_fullShiftMap_subshiftY :
    fullShiftMap ⁻¹' subshiftY.carrier = subshiftY.carrier := by
  ext z
  simp only [Set.mem_preimage]
  refine ⟨fun hz ↦ ?_, fun hz ↦ mapsTo_fullShiftMap_subshiftY hz⟩
  have hsymm := mapsTo_fullShiftMap_symm_subshiftY hz
  simpa using hsymm

private lemma kolmogorovSinaiEntropy_dirac_allBeta :
    kolmogorovSinaiEntropy fullShiftMap (Measure.dirac allBeta) = 0 := by
  have hmp : MeasurePreserving fullShiftMap (Measure.dirac allBeta) (Measure.dirac allBeta) :=
    ⟨fullShiftMap.measurable, by
      rw [Measure.map_dirac' fullShiftMap.measurable]
      congr 1⟩
  rw [kolmogorovSinaiEntropy_fullShift_eq_dynamicalPartitionEntropy hmp,
    ENNReal.ofReal_eq_zero, dynamicalPartitionEntropy_def]
  have hbdd : BddBelow ((fun n : ℕ ↦
      partitionEntropy (Measure.dirac allBeta)
        (unitCylinderPartition.dynamicalRefinement fullShiftMap n) / (n : ℝ)) '' Set.Ici 1) :=
    ⟨0, by rintro _ ⟨n, _, rfl⟩; exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg n)⟩
  have h1_eq : partitionEntropy (Measure.dirac allBeta)
      (unitCylinderPartition.dynamicalRefinement fullShiftMap 1) = 0 := by
    rw [unitCylinderPartition.dynamicalRefinement_one, partitionEntropy_def]
    refine Finset.sum_eq_zero fun A hA ↦ ?_
    by_cases hall : allBeta ∈ A
    · have huniv : (Measure.dirac allBeta).real A = 1 := by
        simp [Measure.real,
          Measure.dirac_apply' _ (measurableSet_of_mem_unitCylinderPartition hA), hall]
      rw [huniv, Real.negMulLog_one]
    · have hzero : (Measure.dirac allBeta).real A = 0 := by
        simp [Measure.real,
          Measure.dirac_apply' _ (measurableSet_of_mem_unitCylinderPartition hA), hall]
      rw [hzero, Real.negMulLog_zero]
  have hle0 := csInf_le hbdd ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩
  dsimp only at hle0
  rw [h1_eq, Nat.cast_one, div_one] at hle0
  exact hle0

private lemma exists_word_not_mem_subshiftLanguage_pos_measure
    {η : Measure FullShiftSpace} [IsProbabilityMeasure η]
    (hmp : MeasurePreserving fullShiftMap η η)
    (hηY0 : η subshiftY.carrier = 0) :
    ∃ (m₀ : ℕ) (W₀ : Fin m₀ → Bool),
      1 ≤ m₀ ∧ W₀ ∉ subshiftLanguage m₀ ∧ 0 < η (wordCyl (List.ofFn W₀)) := by
  let symmWordCyl : ∀ M : ℕ, (Fin (2 * M + 1) → Bool) → Set FullShiftSpace :=
    fun M W ↦ {z : FullShiftSpace | ∀ k : Fin (2 * M + 1), z ((k.1 : ℤ) - (M : ℤ)) = W k}
  have hsymm_eq_pre : ∀ (M : ℕ) (W : Fin (2 * M + 1) → Bool),
      symmWordCyl M W = (fullShiftMap.symm^[M]) ⁻¹' wordCyl (List.ofFn W) := by
    intro M W
    ext z
    simp only [symmWordCyl, Set.mem_ofPred_eq, Set.mem_preimage, mem_wordCyl_iff,
      List.length_ofFn, List.getElem_ofFn, fullShiftMap_symm_iterate_apply]
    exact ⟨fun h k hk ↦ h ⟨k, hk⟩, fun h k ↦ h k.1 k.2⟩
  have hsymm_clopen : ∀ (M : ℕ) (W : Fin (2 * M + 1) → Bool), IsClopen (symmWordCyl M W) := by
    intro M W
    rw [hsymm_eq_pre]
    exact (isClopen_wordCyl _).preimage (fullShiftMap.symm.continuous.iterate M)
  let F : ℕ → Set FullShiftSpace := fun M ↦
    ⋃ W ∈ subshiftLanguage (2 * M + 1), symmWordCyl M W
  have hF_closed : ∀ M : ℕ, IsClosed (F M) := fun M ↦
    (Finset.finite_toSet _).isClosed_biUnion fun W _ ↦ (hsymm_clopen M W).1
  have hF_anti : Antitone F := by
    intro M₁ M₂ hM z hz
    simp only [F, Set.mem_iUnion, exists_prop] at hz ⊢
    obtain ⟨W₂, hW₂, hzW₂⟩ := hz
    refine ⟨fun k : Fin (2 * M₁ + 1) ↦ W₂ ⟨(M₂ - M₁) + k.1, by omega⟩, ?_, fun k ↦ ?_⟩
    · exact subword_mem_subshiftLanguage (a := M₂ - M₁) (L := 2 * M₁ + 1) hW₂ (by omega)
    · have h1 := hzW₂ ⟨(M₂ - M₁) + k.1, by omega⟩
      have hcast : (((M₂ - M₁) + k.1 : ℕ) : ℤ) - (M₂ : ℤ) = (k.1 : ℤ) - (M₁ : ℤ) := by omega
      rwa [hcast] at h1
  have hiInter_eq : (⋂ M : ℕ, F M) = subshiftY.carrier := by
    ext z
    simp only [Set.mem_iInter, F, Set.mem_iUnion, exists_prop]
    refine ⟨fun hall ↦ ?_, fun hzY M ↦ ?_⟩
    · rw [carrier_subshiftY, mem_closure_iff]
      intro U hU hzU
      have hnhds : U ∈ 𝓝 z := hU.mem_nhds hzU
      rw [nhds_pi, Filter.mem_pi'] at hnhds
      obtain ⟨I, t, ht, hIt⟩ := hnhds
      let M := I.sup Int.natAbs + 1
      obtain ⟨W, hWM, hzW⟩ := hall M
      rw [mem_subshiftLanguage_iff] at hWM
      obtain ⟨yY, hyY, hyW⟩ := hWM
      rw [carrier_subshiftY, mem_closure_iff] at hyY
      obtain ⟨_, hy_cyl, x, rfl⟩ := hyY (symmCyl (2 * M + 1) yY)
        (isClopen_symmCyl (2 * M + 1) yY).isOpen (mem_symmCyl_iff.mpr fun _ _ ↦ rfl)
      refine ⟨(fullShiftMap^[M]) (codingMap x), hIt fun i hi ↦ ?_,
        ⟨(odometerMap^[M]) x, ?_⟩⟩
      · have hi_abs : (i.natAbs : ℤ) = |i| := Int.natCast_natAbs i
        have hsup : i.natAbs ≤ I.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hi
        have hk_pos : 0 ≤ i + (M : ℤ) := by omega
        have hk_cast : ((i + (M : ℤ)).toNat : ℤ) = i + (M : ℤ) := Int.toNat_of_nonneg hk_pos
        have hk_lt : (i + (M : ℤ)).toNat < 2 * M + 1 := by omega
        have hk_eq : (((i + (M : ℤ)).toNat : ℕ) : ℤ) - (M : ℤ) = i := by omega
        have h1 := hy_cyl ((i + (M : ℤ)).toNat : ℤ)
          (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; omega)
        have h2 := hyW ⟨(i + (M : ℤ)).toNat, hk_lt⟩
        have h3 := hzW ⟨(i + (M : ℤ)).toNat, hk_lt⟩
        rw [hk_cast] at h1 h2
        rw [hk_eq] at h3
        rw [fullShiftMap_iterate_apply, h1, h2, ← h3]
        exact mem_of_mem_nhds (ht i)
      · clear hy_cyl hyW hzW hIt ht
        induction M with
        | zero => simp
        | succ M ihM =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ihM,
            fullShiftMap_codingMap]
    · have hsymm_mem : (fullShiftMap.symm^[M]) z ∈ subshiftY.carrier := by
        induction M with
        | zero => exact hzY
        | succ M ihM =>
          rw [Function.iterate_succ_apply']
          exact mapsTo_fullShiftMap_symm_subshiftY ihM
      refine ⟨fun k : Fin (2 * M + 1) ↦ ((fullShiftMap.symm^[M]) z) (k.1 : ℤ),
        mem_subshiftLanguage_iff.mpr ⟨(fullShiftMap.symm^[M]) z, hsymm_mem, fun _ ↦ rfl⟩,
        fun k ↦ ?_⟩
      simp [fullShiftMap_symm_iterate_apply]
  have hiInf_eq : (⨅ M : ℕ, η (F M)) = 0 := by
    rw [← hηY0, ← hiInter_eq]
    exact (hF_anti.measure_iInter (fun M ↦ (hF_closed M).nullMeasurableSet)
      ⟨0, measure_ne_top η _⟩).symm
  have hex_lt1 : ∃ M : ℕ, η (F M) < 1 := by
    by_contra hall
    push Not at hall
    have hge1 : 1 ≤ ⨅ M : ℕ, η (F M) := le_iInf hall
    rw [hiInf_eq] at hge1
    exact absurd hge1 (by norm_num)
  obtain ⟨M₀, hFM₀_lt1⟩ := hex_lt1
  have hcompl_pos : 0 < η (F M₀)ᶜ := by
    rw [measure_compl (hF_closed M₀).measurableSet (measure_ne_top η _), measure_univ]
    exact tsub_pos_of_lt hFM₀_lt1
  have hcompl_sub : (F M₀)ᶜ ⊆
      ⋃ W ∈ (Finset.univ.filter fun W : Fin (2 * M₀ + 1) → Bool ↦
        W ∉ subshiftLanguage (2 * M₀ + 1)), symmWordCyl M₀ W := by
    intro z hz
    simp only [F, Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and] at hz
    let Wz : Fin (2 * M₀ + 1) → Bool := fun k ↦ z ((k.1 : ℤ) - (M₀ : ℤ))
    refine Set.mem_iUnion₂.mpr ⟨Wz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hW ↦
      hz Wz hW fun _ ↦ rfl⟩, fun _ ↦ rfl⟩
  have hsum_pos : 0 < ∑ W ∈ (Finset.univ.filter fun W : Fin (2 * M₀ + 1) → Bool ↦
      W ∉ subshiftLanguage (2 * M₀ + 1)), η (symmWordCyl M₀ W) := by
    refine lt_of_lt_of_le hcompl_pos ((measure_mono hcompl_sub).trans ?_)
    exact measure_biUnion_finset_le _ _
  obtain ⟨W₀, hW₀_mem, hW₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
  have hW₀_pos : 0 < η (symmWordCyl M₀ W₀) := pos_iff_ne_zero.mpr hW₀_ne
  have hW₀_not : W₀ ∉ subshiftLanguage (2 * M₀ + 1) := (Finset.mem_filter.mp hW₀_mem).2
  have hmeas_shift : η (symmWordCyl M₀ W₀) = η (wordCyl (List.ofFn W₀)) := by
    rw [hsymm_eq_pre]
    have hmp_symm : MeasurePreserving fullShiftMap.symm η η :=
      ⟨fullShiftMap.symm.measurable, by
        have h1 : Measure.map fullShiftMap (Measure.map fullShiftMap.symm η) =
            Measure.map fullShiftMap η := by
          rw [Measure.map_map fullShiftMap.measurable fullShiftMap.symm.measurable]
          have hcomp : fullShiftMap ∘ fullShiftMap.symm = id :=
            funext fullShiftMap.apply_symm_apply
          rw [hcomp, Measure.map_id, hmp.map_eq]
        have h2 := congrArg (Measure.map fullShiftMap.symm) h1
        rw [Measure.map_map fullShiftMap.symm.measurable fullShiftMap.measurable,
          Measure.map_map fullShiftMap.symm.measurable fullShiftMap.measurable] at h2
        have hcomp2 : fullShiftMap.symm ∘ fullShiftMap = id :=
          funext fullShiftMap.symm_apply_apply
        rwa [hcomp2, Measure.map_id, Measure.map_id] at h2⟩
    exact (hmp_symm.iterate M₀).measure_preimage (measurableSet_wordCyl _).nullMeasurableSet
  exact ⟨2 * M₀ + 1, W₀, by omega, hW₀_not, hmeas_shift ▸ hW₀_pos⟩

private lemma greedyNumPieces_mul_length_ge_of_occurrences {n m₀ : ℕ} (hn : 1 ≤ n)
    (hm₀ : 1 ≤ m₀) (W₀ : Fin m₀ → Bool) (hW₀_not : W₀ ∉ subshiftLanguage m₀)
    (W : Fin n → Bool) :
    (∑ p ∈ Finset.range (n + 1 - m₀),
      (wordCyl (List.ofFn W₀)).indicator (fun _ ↦ (1 : ℕ))
        ((fullShiftMap^[p]) (sentinelConfig W))) ≤
      greedyNumPieces W * m₀ := by
  classical
  let occSet := (Finset.range (n + 1 - m₀)).filter fun p : ℕ ↦
    (fullShiftMap^[p]) (sentinelConfig W) ∈ wordCyl (List.ofFn W₀)
  have hsum_eq_card :
      (∑ p ∈ Finset.range (n + 1 - m₀),
        (wordCyl (List.ofFn W₀)).indicator (fun _ ↦ (1 : ℕ))
          ((fullShiftMap^[p]) (sentinelConfig W))) = occSet.card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Set.indicator]
  rw [hsum_eq_card]
  let endPt : Fin (greedyNumPieces W) → ℕ := fun i ↦
    greedyStart W i.1 + greedyPieceLen W i
  have hsub_union : occSet ⊆
      Finset.univ.biUnion fun i : Fin (greedyNumPieces W) ↦
        Finset.Ico (endPt i + 1 - m₀) (endPt i) := by
    intro p hp
    have hp_lt : p < n + 1 - m₀ := (Finset.mem_filter.mp hp).1 |> Finset.mem_range.mp
    have hp_cyl : (fullShiftMap^[p]) (sentinelConfig W) ∈ wordCyl (List.ofFn W₀) :=
      (Finset.mem_filter.mp hp).2
    by_contra hnot_cross
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Ico,
      not_exists, not_and] at hnot_cross
    have hp_lt_n : p < n := by omega
    obtain ⟨hl1, _, _, _⟩ := greedyNumPieces_spec hn W
    have hex_gt : ∃ m : ℕ, p < greedyStart W m := ⟨p + 1, by
      have := le_greedyStart W (p + 1); omega⟩
    let m := Nat.find hex_gt
    have hm_gt : p < greedyStart W m := Nat.find_spec hex_gt
    have hm_ne0 : m ≠ 0 := by intro h0; rw [h0] at hm_gt; simp [greedyStart_zero] at hm_gt
    have hm_prev : greedyStart W (m - 1) ≤ p :=
      not_lt.mp (Nat.find_min hex_gt (by omega : m - 1 < m))
    have hm_le_l : m ≤ greedyNumPieces W := by
      by_contra hgt
      have hge_l : greedyNumPieces W ≤ m - 1 := by omega
      have h1 : n ≤ greedyStart W (m - 1) :=
        le_trans (greedyNumPieces_spec hn W).2.2.2
          ((greedyStart_strictMono W).monotone hge_l)
      omega
    let i₀ : Fin (greedyNumPieces W) := ⟨m - 1, by omega⟩
    have hstart_le_p : greedyStart W i₀.1 ≤ p := hm_prev
    have hp_lt_end : p < endPt i₀ := by
      dsimp only [endPt]
      rw [greedyPieceLen_def]
      dsimp only [i₀]
      split_ifs with hlt
      · have hstep : greedyStart W m =
            greedyStart W (m - 1) + greedyMaxLen W (greedyStart W (m - 1)) := by
          have hm_eq : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hm_eq, greedyStart_succ]
        omega
      · omega
    have hnot_before : ¬(endPt i₀ + 1 - m₀ ≤ p) := fun hle ↦ hnot_cross i₀ hle hp_lt_end
    have hpm_le_end : p + m₀ ≤ greedyStart W i₀.1 + greedyPieceLen W i₀ := by
      dsimp only [endPt] at hnot_before hp_lt_end
      omega
    have hsub_piece := subword_mem_subshiftLanguage
      (a := p - greedyStart W i₀.1) (L := m₀)
      (greedyPieceWord_mem_subshiftLanguage hn W i₀) (by omega)
    apply hW₀_not
    convert hsub_piece using 1
    ext r
    have hr := hp_cyl r.1 (by simp)
    simp only [List.getElem_ofFn, fullShiftMap_iterate_apply] at hr
    rw [greedyPieceWord_def]
    have hidx : ((greedyStart W i₀.1 + (p - greedyStart W i₀.1 + r.1) : ℕ) : ℤ) =
        (r.1 : ℤ) + (p : ℤ) := by push_cast; omega
    rw [hidx, hr]
  calc occSet.card
      ≤ (Finset.univ.biUnion fun i : Fin (greedyNumPieces W) ↦
          Finset.Ico (endPt i + 1 - m₀) (endPt i)).card := Finset.card_le_card hsub_union
    _ ≤ ∑ i : Fin (greedyNumPieces W), (Finset.Ico (endPt i + 1 - m₀) (endPt i)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin (greedyNumPieces W), m₀ :=
        Finset.sum_le_sum fun i _ ↦ by rw [Nat.card_Ico]; omega
    _ = greedyNumPieces W * m₀ := by simp

/-- **Theorem 5.8 (`\label{one}`)**: The measure $\mu = \Phi_* \nu$ is the unique ergodic
equilibrium state of $\psi$ on $(Z, \sigma)$. -/
theorem unique_ergodic_equilibriumState_potentialPsi {η : Measure FullShiftSpace}
    [IsProbabilityMeasure η] (herg : Ergodic fullShiftMap η)
    (heq : Dynamics.IsEquilibriumState fullShiftMap potentialPsi η) :
    η = pushforwardMeasure := by
  classical
  rw [Dynamics.isEquilibriumState_iff, topologicalPressure_potentialPsi,
    Dynamics.measureFreeEnergy_def, EReal.coe_eq_coe_iff] at heq
  obtain ⟨_, hmp, _, _, hfree_eq⟩ := heq
  let μβ := pushforwardMeasure.real (wordCyl [true])
  rcases herg.ae_empty_or_univ (f := fullShiftMap) (s := subshiftY.carrier)
      subshiftY.isClosed.nullMeasurableSet
      (Filter.Eventually.of_forall fun x ↦ by rw [preimage_fullShiftMap_subshiftY])
      with hη0 | hη_compl0
  · exfalso
    obtain ⟨m₀, W₀, hm₀, hW₀_not, hW₀_pos⟩ :=
      exists_word_not_mem_subshiftLanguage_pos_measure hmp (ae_eq_empty.mp hη0)
    let w := List.ofFn W₀
    have hw_len : w.length = m₀ := List.length_ofFn
    let γ : ℝ := η.real (wordCyl w) / 2
    have hγ_pos : 0 < γ :=
      div_pos (ENNReal.toReal_pos hW₀_pos.ne' (measure_ne_top η _)) (by norm_num)
    have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    let ε : ℝ := (γ / (m₀ : ℝ)) * Real.log 2 / 2
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      exact div_pos (mul_pos (div_pos hγ_pos hm₀_pos) hlog2_pos) (by norm_num)
    obtain ⟨N₁, hN₁⟩ := exists_nat_lt_inv_mul_log_sum_cyl herg continuous_potentialPsi
      (by linarith : 0 < ε / 2)
    obtain ⟨N₂, hN₂⟩ := exists_frequent_word_cylinders herg w hW₀_pos
    obtain ⟨N₃_raw, hN₃_raw⟩ := exists_nat_ge (Real.log (2 * Real.exp 36) / (ε / 2))
    let n := max (max N₁ N₂) (max N₃_raw 1)
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
    have hn3 : N₃_raw ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
    have hn_ge1 : 1 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_ge1
    obtain ⟨S, hS_half, hS_freq⟩ := hN₂ n hn2
    let L_min : ℕ := Nat.ceil ((n : ℝ) * γ / (m₀ : ℝ))
    have hS_pieces : ∀ W ∈ S, L_min ≤ greedyNumPieces W := by
      intro W hW
      dsimp only [L_min]
      rw [Nat.ceil_le, div_le_iff₀ hm₀_pos]
      have hfreq := hS_freq W hW (sentinelConfig W) (sentinelConfig_mem_wordCyl W)
      rw [hw_len] at hfreq
      have hind_eq :
          ∑ i ∈ Finset.range (n + 1 - m₀),
            (wordCyl w).indicator (fun _ ↦ (1 : ℝ)) ((fullShiftMap^[i]) (sentinelConfig W)) =
          ((∑ p ∈ Finset.range (n + 1 - m₀),
            (wordCyl (List.ofFn W₀)).indicator (fun _ ↦ (1 : ℕ))
              ((fullShiftMap^[p]) (sentinelConfig W))) : ℝ) := by
        dsimp only [w]
        simp only [Set.indicator]
        push_cast
        rfl
      rw [hind_eq] at hfreq
      have hcard_r :
          ((∑ p ∈ Finset.range (n + 1 - m₀),
            (wordCyl (List.ofFn W₀)).indicator (fun _ ↦ (1 : ℕ))
              ((fullShiftMap^[p]) (sentinelConfig W))) : ℝ) ≤
          (greedyNumPieces W : ℝ) * (m₀ : ℝ) := by
        have hle_nat := Nat.cast_le (α := ℝ).mpr
          (greedyNumPieces_mul_length_ge_of_occurrences hn_ge1 hm₀ W₀ hW₀_not W)
        simpa [Nat.cast_sum, Set.indicator] using hle_nat
      dsimp only [γ] at hfreq ⊢
      linarith
    have hlow := hN₁ n hn1 S sentinelConfig hS_half.le
      (fun W _ ↦ sentinelConfig_mem_wordCyl W)
    rw [hfree_eq] at hlow
    have hup := sum_exp_birkhoffSum_potentialPsi_sentinelConfig_le hn_ge1 S hS_pieces
    have hsum_pos : 0 < ∑ W ∈ S,
        Real.exp (birkhoffSum fullShiftMap potentialPsi n (sentinelConfig W)) := by
      have hS_ne : S.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.sum_empty] at hS_half
        linarith
      exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hS_ne
    have hlog_le :
        Real.log (∑ W ∈ S, Real.exp (birkhoffSum fullShiftMap potentialPsi n (sentinelConfig W))) ≤
          Real.log (2 * Real.exp 36) - (L_min : ℝ) * Real.log 2 - 2 * μβ * (n : ℝ) := by
      calc Real.log (∑ W ∈ S, Real.exp (birkhoffSum fullShiftMap potentialPsi n (sentinelConfig W)))
          ≤ Real.log (2 * Real.exp 36 * ((1 : ℝ) / 2) ^ L_min *
              Real.exp (-2 * μβ * (n : ℝ))) := Real.log_le_log hsum_pos hup
        _ = Real.log (2 * Real.exp 36) + Real.log (((1 : ℝ) / 2) ^ L_min) +
              Real.log (Real.exp (-2 * μβ * (n : ℝ))) := by
            rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
              Real.log_mul (by positivity) (by positivity)]
        _ = Real.log (2 * Real.exp 36) - (L_min : ℝ) * Real.log 2 - 2 * μβ * (n : ℝ) := by
            rw [Real.log_pow, one_div, Real.log_inv, Real.log_exp]
            ring
    have hL_lower : (n : ℝ) * γ / (m₀ : ℝ) ≤ (L_min : ℝ) := Nat.le_ceil _
    have hlog_le2 :
        Real.log (∑ W ∈ S, Real.exp (birkhoffSum fullShiftMap potentialPsi n (sentinelConfig W))) ≤
          Real.log (2 * Real.exp 36) - (n : ℝ) * (γ / (m₀ : ℝ)) * Real.log 2 -
            2 * μβ * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hL_lower hlog2_pos.le
      have hrew : (n : ℝ) * γ / (m₀ : ℝ) * Real.log 2 =
          (n : ℝ) * (γ / (m₀ : ℝ)) * Real.log 2 := by ring
      linarith
    have hinv_le : (1 / (n : ℝ)) *
        Real.log (∑ W ∈ S, Real.exp (birkhoffSum fullShiftMap potentialPsi n (sentinelConfig W))) ≤
        Real.log (2 * Real.exp 36) / (n : ℝ) - (γ / (m₀ : ℝ)) * Real.log 2 - 2 * μβ := by
      calc (1 / (n : ℝ)) *
            Real.log (∑ W ∈ S,
              Real.exp (birkhoffSum fullShiftMap potentialPsi n (sentinelConfig W)))
          ≤ (1 / (n : ℝ)) * (Real.log (2 * Real.exp 36) -
              (n : ℝ) * (γ / (m₀ : ℝ)) * Real.log 2 - 2 * μβ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_le2 (by positivity)
        _ = Real.log (2 * Real.exp 36) / (n : ℝ) - (γ / (m₀ : ℝ)) * Real.log 2 - 2 * μβ := by
            field_simp [hn_pos.ne']
    have hlogK_small : Real.log (2 * Real.exp 36) / (n : ℝ) ≤ ε / 2 := by
      have hle : Real.log (2 * Real.exp 36) / (ε / 2) ≤ (n : ℝ) :=
        hN₃_raw.trans (Nat.cast_le.mpr hn3)
      exact (div_le_iff₀ hn_pos).mpr
        (by linarith [(div_le_iff₀ (by linarith : 0 < ε / 2)).mp hle])
    have hX_pos : 0 < γ / (m₀ : ℝ) * Real.log 2 :=
      mul_pos (div_pos hγ_pos hm₀_pos) hlog2_pos
    dsimp only [ε, μβ] at hlow hinv_le hlogK_small
    linarith
  · have hcompl_zero : η subshiftY.carrierᶜ = 0 := ae_eq_univ.mp hη_compl0
    have h1 := measure_compl subshiftY.isClosed.measurableSet (measure_ne_top η _)
    rw [hcompl_zero, measure_univ] at h1
    have hηY1 : η subshiftY.carrier = 1 :=
      le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp h1.symm)
    rcases ergodic_measures_on_subshiftY herg hηY1 with hmu | hdirac
    · exact hmu
    · exfalso
      subst hdirac
      rw [kolmogorovSinaiEntropy_dirac_allBeta, ENNReal.toReal_zero, zero_add,
        MeasureTheory.integral_dirac] at hfree_eq
      have hpsi_o : potentialPsi allBeta = -2 := by
        simp [potentialPsi_def, potentialPsi0_eq_neg_two_of_true (rfl : allBeta 0 = true),
          potentialPsi1_eq_zero_of_mem allBeta_mem_subshiftY]
      rw [hpsi_o] at hfree_eq
      have hmu_ub : μβ ≤ 6 / 32 := pushforwardMeasure_cyl_beta_bounds.2
      linarith

/-- **Theorem 5.8 (`\label{one}`)**: The measure $\mu = \Phi_* \nu$ is the unique equilibrium state
of $\psi$ on $(Z, \sigma)$ among all invariant Borel probability measures. -/
theorem unique_equilibriumState_potentialPsi {η : Measure FullShiftSpace}
    (heq : Dynamics.IsEquilibriumState fullShiftMap potentialPsi η) :
    η = pushforwardMeasure := by
  have : IsProbabilityMeasure η := heq.isProbabilityMeasure
  have hmp : MeasurePreserving fullShiftMap η η := heq.measurePreserving
  have hint : Integrable potentialPsi η := heq.integrable
  have hfree_eq :
      dynamicalPartitionEntropy fullShiftMap η unitCylinderPartition +
        ∫ y, potentialPsi y ∂η = -2 * pushforwardMeasure.real (wordCyl [true]) := by
    have h := heq.freeEnergy_eq_pressure
    rw [Dynamics.measureFreeEnergy_def,
      kolmogorovSinaiEntropy_fullShift_eq_dynamicalPartitionEntropy hmp,
      ENNReal.toReal_ofReal (dynamicalPartitionEntropy_nonneg _ _),
      topologicalPressure_potentialPsi, EReal.coe_eq_coe_iff] at h
    exact h
  let κ : ProbabilityTheory.Kernel FullShiftSpace FullShiftSpace :=
    ProbabilityTheory.ergodicComponentKernel η fullShiftMap
  have hP_meas : ∀ A ∈ unitCylinderPartition.parts, MeasurableSet A :=
    fun _ hA ↦ measurableSet_of_mem_unitCylinderPartition hA
  have hent_int :
      dynamicalPartitionEntropy fullShiftMap η unitCylinderPartition =
        ∫ ω, dynamicalPartitionEntropy fullShiftMap (κ ω) unitCylinderPartition ∂η :=
    hmp.dynamicalPartitionEntropy_eq_integral_ergodicComponent hP_meas
  have hint_ent :
      Integrable (fun ω ↦ dynamicalPartitionEntropy fullShiftMap (κ ω) unitCylinderPartition) η :=
    integrable_dynamicalPartitionEntropy_ergodicComponent hmp hP_meas
  have hce_ae :
      η[potentialPsi | MeasurableSpace.invariants fullShiftMap] =ᵐ[η]
        fun ω ↦ ∫ y, potentialPsi y ∂(κ ω) :=
    ProbabilityTheory.condExp_invariants_ae_eq_integral_ergodicComponentKernel fullShiftMap hint
  have hint_pot : Integrable (fun ω ↦ ∫ y, potentialPsi y ∂(κ ω)) η :=
    integrable_condExp.congr hce_ae
  have hpot_int : ∫ ω, (∫ y, potentialPsi y ∂(κ ω)) ∂η = ∫ y, potentialPsi y ∂η := by
    rw [← integral_congr_ae hce_ae, integral_condExp (MeasurableSpace.invariants_le fullShiftMap)]
  let c : ℝ := -2 * pushforwardMeasure.real (wordCyl [true])
  let g : FullShiftSpace → ℝ := fun ω ↦
    dynamicalPartitionEntropy fullShiftMap (κ ω) unitCylinderPartition + ∫ y, potentialPsi y ∂(κ ω)
  have hg_int : Integrable g η := hint_ent.add hint_pot
  have hg_integral : ∫ ω, g ω ∂η = ∫ _, c ∂η := by
    rw [integral_add hint_ent hint_pot, ← hent_int, hpot_int, hfree_eq,
      integral_const, probReal_univ, one_smul]
  have hae_mp := ProbabilityTheory.ae_measurePreserving_ergodicComponentKernel hmp
  have hae_erg := ProbabilityTheory.ae_ergodic_ergodicComponentKernel hmp
  have hae_le : g ≤ᵐ[η] fun _ ↦ c := by
    filter_upwards [hae_mp] with ω hmp_ω
    have hvp := measureFreeEnergy_le_topologicalPressure_fullShift continuous_potentialPsi hmp_ω
    rw [Dynamics.measureFreeEnergy_def,
      kolmogorovSinaiEntropy_fullShift_eq_dynamicalPartitionEntropy hmp_ω,
      ENNReal.toReal_ofReal (dynamicalPartitionEntropy_nonneg _ _),
      topologicalPressure_potentialPsi, EReal.coe_le_coe_iff] at hvp
    exact hvp
  have hae_eq_c : g =ᵐ[η] fun _ ↦ c :=
    (integral_eq_iff_of_ae_le hg_int (integrable_const c) hae_le).mp hg_integral
  have hae_eq_mu : ∀ᵐ ω ∂η, κ ω = pushforwardMeasure := by
    filter_upwards [hae_mp, hae_erg, hae_eq_c] with ω hmp_ω herg_ω hg_ω
    have heq_ω : Dynamics.IsEquilibriumState fullShiftMap potentialPsi (κ ω) := by
      rw [Dynamics.isEquilibriumState_iff]
      refine ⟨inferInstance, hmp_ω,
        continuous_potentialPsi.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _),
        kolmogorovSinaiEntropy_fullShift_ne_top hmp_ω, ?_⟩
      rw [Dynamics.measureFreeEnergy_def,
        kolmogorovSinaiEntropy_fullShift_eq_dynamicalPartitionEntropy hmp_ω,
        ENNReal.toReal_ofReal (dynamicalPartitionEntropy_nonneg _ _),
        topologicalPressure_potentialPsi, EReal.coe_eq_coe_iff]
      exact hg_ω
    exact unique_ergodic_equilibriumState_potentialPsi herg_ω heq_ω
  ext s hs
  rw [← ProbabilityTheory.ergodicComponentKernel_comp_self η fullShiftMap,
    Measure.bind_apply hs κ.aemeasurable,
    lintegral_congr_ae (hae_eq_mu.mono fun ω hω ↦ by rw [hω]),
    lintegral_const, measure_univ, mul_one]

/-! ### 3. Theorem `\label{thm2}`: Failure of Very Weak Gibbs Inequality at `o = β̄` -/

/-- For every $n \ge 5$, the $n$-cylinder $[o_0 \dots o_{n-1}]_Z = [\beta^n]_Z$ around the
all-$\beta$ point $o = \overline{\beta}$ has $\mu$-measure strictly greater than $2^{-n}$
(`main.tex` Eq. 1123). -/
theorem pushforwardMeasure_cyl_allBeta_gt_inv_two_pow {n : ℕ} (hn : 5 ≤ n) :
    1 / (2 : ℝ) ^ n < pushforwardMeasure.real (wordCyl (prefixWord n allBeta)) := by
  let oneZeroCyl : Set OdometerSpace :=
    {x : OdometerSpace | x 0 = true ∧ ∀ k ∈ Finset.Icc 1 n, x k = false}
  have honeZero_eq : oneZeroCyl =
      PiNat.wordCylinder (true :: List.replicate n false) := by
    ext x
    simp only [oneZeroCyl, Set.mem_ofPred_eq, PiNat.mem_wordCylinder_iff, List.length_cons,
      List.length_replicate, Finset.mem_Icc]
    refine ⟨fun ⟨h0, hrest⟩ i hi ↦ ?_, fun hall ↦ ⟨?_, fun k hk ↦ ?_⟩⟩
    · cases i with
      | zero => simpa using h0
      | succ k => simpa using hrest (k + 1) ⟨by omega, by omega⟩
    · simpa using hall 0 (by omega)
    · have hk_lt : k < n + 1 := by omega
      have h1 := hall k hk_lt
      cases k with
      | zero => omega
      | succ k' => simpa using h1
  have hdisj : Disjoint (zeroCyl n) oneZeroCyl := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    have h0 := mem_zeroCyl_iff.mp hx0 0 (by omega)
    rw [hx1.1] at h0
    simp at h0
  have hsub_pre : zeroCyl n ∪ oneZeroCyl ⊆
      codingMap ⁻¹' wordCyl (prefixWord n allBeta) := by
    intro x hx
    simp only [Set.mem_preimage, mem_wordCyl_iff, length_prefixWord, codingMap_apply_nat]
    intro i hi
    have hi_lt_n : i < n := by simpa using hi
    have hpref_i : (prefixWord n allBeta)[i]'(by simp [hi_lt_n]) = true := by
      simp [prefixWord_def, allBeta_apply]
    rw [hpref_i, codingBit_eq_true_iff]
    rcases hx with hx0 | hx1
    · refine Set.mem_iUnion₂.mpr ⟨n, hn, odometerBlock_mem_iff_binaryPrefixVal.mpr ?_⟩
      have hmod := PiNat.binaryPrefixVal_odometer_iterate_mod n i x
      change PiNat.binaryPrefixVal n ((odometerMap^[i]) x) % 2 ^ n =
        (PiNat.binaryPrefixVal n x + i) % 2 ^ n at hmod
      rw [Nat.mod_eq_of_lt (PiNat.binaryPrefixVal_lt n _)] at hmod
      have hzero : PiNat.binaryPrefixVal n x = 0 := by
        rw [PiNat.binaryPrefixVal_def]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [mem_zeroCyl_iff.mp hx0 r (Finset.mem_range.mp hr)]; simp
      have hi_lt_pow : i < 2 ^ n := lt_trans hi_lt_n Nat.lt_two_pow_self
      rw [hzero, zero_add, Nat.mod_eq_of_lt hi_lt_pow] at hmod
      omega
    · refine Set.mem_iUnion₂.mpr ⟨n + 1, by omega, odometerBlock_mem_iff_binaryPrefixVal.mpr ?_⟩
      have hmod := PiNat.binaryPrefixVal_odometer_iterate_mod (n + 1) i x
      change PiNat.binaryPrefixVal (n + 1) ((odometerMap^[i]) x) % 2 ^ (n + 1) =
        (PiNat.binaryPrefixVal (n + 1) x + i) % 2 ^ (n + 1) at hmod
      rw [Nat.mod_eq_of_lt (PiNat.binaryPrefixVal_lt (n + 1) _)] at hmod
      have hone : PiNat.binaryPrefixVal (n + 1) x = 1 := by
        rw [PiNat.binaryPrefixVal_succ]
        have hxn : x n = false := hx1.2 n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        rw [hxn, _root_.cond, zero_mul, add_zero]
        rw [PiNat.binaryPrefixVal_def]
        rw [Finset.sum_eq_single 0]
        · simp [hx1.1]
        · intro r hr hr0
          have hr_lt : r < n := Finset.mem_range.mp hr
          rw [hx1.2 r (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
          simp
        · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (by omega)))
      have hlt_pow : 1 + i < 2 ^ (n + 1) := by
        have : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
        omega
      rw [hone, Nat.mod_eq_of_lt hlt_pow] at hmod
      omega
  have hmeas_union : odometerMeasure (zeroCyl n ∪ oneZeroCyl) =
      ((2 : ℝ≥0∞) ^ n)⁻¹ + ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ := by
    have hone_meas : MeasurableSet oneZeroCyl := by
      rw [honeZero_eq]
      exact (PiNat.isClopen_wordCylinder _).isOpen.measurableSet
    rw [measure_union hdisj hone_meas, odometerMeasure_zeroCyl, honeZero_eq,
      odometerMeasure_wordCylinder]
    simp
  have hpre_gt : ((2 : ℝ≥0∞) ^ n)⁻¹ <
      odometerMeasure (codingMap ⁻¹' wordCyl (prefixWord n allBeta)) := by
    have hpos_add : 0 < ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ := ENNReal.inv_pos.mpr (by finiteness)
    calc ((2 : ℝ≥0∞) ^ n)⁻¹
        < ((2 : ℝ≥0∞) ^ n)⁻¹ + ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ :=
          ENNReal.lt_add_right (by finiteness) hpos_add.ne'
      _ = odometerMeasure (zeroCyl n ∪ oneZeroCyl) := hmeas_union.symm
      _ ≤ odometerMeasure (codingMap ⁻¹' wordCyl (prefixWord n allBeta)) :=
          measure_mono hsub_pre
  rw [Measure.real, pushforwardMeasure_def,
    Measure.map_apply measurable_codingMap (measurableSet_wordCyl _)]
  have hreal_gt := (ENNReal.toReal_lt_toReal (by finiteness)
    (measure_ne_top odometerMeasure _)).mpr hpre_gt
  simpa [one_div] using hreal_gt

/-- For every $n \ge 5$, the Gibbs quotient at $o = \overline{\beta}$ exceeds $(e / 2)^n$
(`main.tex` Eq. 1126). -/
theorem gibbs_ratio_allBeta_gt {n : ℕ} (hn : 5 ≤ n) :
    (Real.exp 1 / 2) ^ n <
      pushforwardMeasure.real (wordCyl (prefixWord n allBeta)) /
        Real.exp (-(n : ℝ) *
            (Dynamics.topologicalPressure fullShiftMap potentialPsi Set.univ).toReal +
          birkhoffSum fullShiftMap potentialPsi n allBeta) := by
  have hbirk_all : ∀ k : ℕ, birkhoffSum fullShiftMap potentialPsi k allBeta = -2 * (k : ℝ) := by
    intro k
    induction k with
    | zero => simp [birkhoffSum]
    | succ k ihk =>
      rw [birkhoffSum_succ]
      simp only [Pi.add_apply, Function.comp_apply]
      rw [ihk]
      have hiter_o : (fullShiftMap^[k]) allBeta = allBeta := by
        ext _; simp [fullShiftMap_iterate_apply, allBeta_apply]
      simp only [hiter_o, potentialPsi_def,
        potentialPsi0_eq_neg_two_of_true (rfl : allBeta 0 = true),
        potentialPsi1_eq_zero_of_mem allBeta_mem_subshiftY]
      push_cast; ring
  have hbirk_o := hbirk_all n
  have hP_toReal :
      (Dynamics.topologicalPressure fullShiftMap potentialPsi Set.univ).toReal =
        -2 * pushforwardMeasure.real (wordCyl [true]) := by
    rw [topologicalPressure_potentialPsi, EReal.toReal_coe]
  rw [hP_toReal, hbirk_o]
  let μβ := pushforwardMeasure.real (wordCyl [true])
  have hmu_ub : μβ ≤ 6 / 32 := pushforwardMeasure_cyl_beta_bounds.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_lt :
      Real.exp (-(n : ℝ) * (-2 * μβ) + -2 * (n : ℝ)) < (1 / Real.exp 1) ^ n := by
    have hlin : -(n : ℝ) * (-2 * μβ) + -2 * (n : ℝ) < -(n : ℝ) := by nlinarith
    calc Real.exp (-(n : ℝ) * (-2 * μβ) + -2 * (n : ℝ))
        < Real.exp (-(n : ℝ)) := Real.exp_lt_exp.mpr hlin
      _ = (1 / Real.exp 1) ^ n := by
          rw [one_div, ← Real.exp_neg, ← Real.exp_nat_mul]
          ring_nf
  have hmeas_gt := pushforwardMeasure_cyl_allBeta_gt_inv_two_pow hn
  have hpow_eq : (Real.exp 1 / 2) ^ n = (1 / (2 : ℝ) ^ n) / (1 / Real.exp 1) ^ n := by
    rw [div_pow, one_div_pow, div_div_eq_mul_div, mul_comm]; ring
  rw [hpow_eq, div_lt_div_iff₀ (by positivity) (Real.exp_pos _)]
  have h1 : (1 / (2 : ℝ) ^ n) * Real.exp (-(n : ℝ) * (-2 * μβ) + -2 * (n : ℝ)) <
      (1 / (2 : ℝ) ^ n) * (1 / Real.exp 1) ^ n :=
    mul_lt_mul_of_pos_left hexp_lt (by positivity)
  have h2 : (1 / (2 : ℝ) ^ n) * (1 / Real.exp 1) ^ n <
      pushforwardMeasure.real (wordCyl (prefixWord n allBeta)) * (1 / Real.exp 1) ^ n :=
    mul_lt_mul_of_pos_right hmeas_gt (by positivity)
  linarith

/-- **Theorem 1.2 (`\label{thm2}`)**: There exists a continuous potential $\psi : Z \to \mathbb{R}$
on the full shift $(Z, \sigma)$ that admits a unique equilibrium state $\mu = \Phi_* \nu$, and a
fixed point $o = \overline{\beta}$ of $\sigma$ such that for all $n \ge 5$,
$$\frac{\mu([o_0 \dots o_{n-1}]_Z)}{e^{-n P(\psi) + S_n\psi(o)}} > \left(\frac{e}{2}\right)^n,$$
and consequently $\mu$ violates the very weak Gibbs inequality (Definition 1.1) at $o$. -/
theorem exists_continuous_potential_unique_equilibrium_violating_veryWeakGibbs :
    ∃ (ψ : FullShiftSpace → ℝ) (μ : Measure FullShiftSpace) (o : FullShiftSpace),
      IsProbabilityMeasure μ ∧
      Continuous ψ ∧
      Dynamics.IsEquilibriumState fullShiftMap ψ μ ∧
      (∀ (η : Measure FullShiftSpace),
        Dynamics.IsEquilibriumState fullShiftMap ψ η → η = μ) ∧
      fullShiftMap o = o ∧
      (∀ n : ℕ, 5 ≤ n →
        (Real.exp 1 / 2) ^ n <
          μ.real (wordCyl (prefixWord n o)) /
            Real.exp (-(n : ℝ) *
                (Dynamics.topologicalPressure fullShiftMap ψ Set.univ).toReal +
              birkhoffSum fullShiftMap ψ n o)) ∧
      ¬SatisfiesVeryWeakGibbs (⊤ : SymbolicDynamics.FullShift.Subshift Bool ℤ)
        (ψ ∘ Subtype.val) (μ.map topFullShiftMeasurableEquiv.symm) ⟨o, trivial⟩ := by
  refine ⟨potentialPsi, pushforwardMeasure, allBeta, inferInstance, continuous_potentialPsi,
    isEquilibriumState_mu_potentialPsi,
    fun _ heq ↦ unique_equilibriumState_potentialPsi heq,
    funext fun _ ↦ rfl,
    fun _ hn ↦ gibbs_ratio_allBeta_gt hn, ?_⟩
  intro hvwg
  have hlog2_lt : Real.log 2 < 7 / 8 := by
    have he : (27 : ℝ) / 10 ≤ Real.exp 1 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
      norm_num at this; linarith
    have h2_8 : (2 : ℝ) ^ 8 < Real.exp 7 := by
      have h7 : ((27 : ℝ) / 10) ^ 7 ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he 7
      rw [← Real.exp_nat_mul] at h7
      norm_num at h7 ⊢; linarith
    have hlog := Real.log_lt_log (by norm_num) h2_8
    rw [Real.log_pow, Real.log_exp] at hlog
    norm_num at hlog
    linarith
  obtain ⟨C, hC_pos, hC⟩ :=
    (satisfiesVeryWeakGibbs_top_iff potentialPsi pushforwardMeasure allBeta).mp
      hvwg (1 / 16) (by norm_num)
  have hbase_gt1 : 1 < Real.exp (15 / 16) / 2 := by
    rw [one_lt_div (by norm_num)]
    have h2_eq : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    rw [h2_eq]
    exact Real.exp_lt_exp.mpr (by linarith)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hbase_gt1).eventually_gt_atTop C)
  let n := max N₀ 5
  have hratio := gibbs_ratio_allBeta_gt (le_max_right N₀ 5)
  have hup := (hC n).2
  have hC_lt : C < (Real.exp (15 / 16) / 2) ^ n := hN₀ n (le_max_left N₀ 5)
  have hpow_mul : (Real.exp (15 / 16) / 2) ^ n * Real.exp ((n : ℝ) * (1 / 16)) =
      (Real.exp 1 / 2) ^ n := by
    rw [div_pow, div_pow, div_mul_eq_mul_div, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_add]
    congr 2
    ring
  have hcontra : (Real.exp 1 / 2) ^ n < (Real.exp 1 / 2) ^ n := by
    calc (Real.exp 1 / 2) ^ n
        < pushforwardMeasure.real (wordCyl (prefixWord n allBeta)) /
            Real.exp (-(n : ℝ) *
                (Dynamics.topologicalPressure fullShiftMap potentialPsi Set.univ).toReal +
              birkhoffSum fullShiftMap potentialPsi n allBeta) := hratio
      _ < C * Real.exp ((n : ℝ) * (1 / 16)) := hup
      _ < (Real.exp (15 / 16) / 2) ^ n * Real.exp ((n : ℝ) * (1 / 16)) :=
          mul_lt_mul_of_pos_right hC_lt (Real.exp_pos _)
      _ = (Real.exp 1 / 2) ^ n := hpow_mul
  exact lt_irrefl _ hcontra

end Papers.arxiv_2601_19058
