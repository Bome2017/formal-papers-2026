module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliann Geraci, Alexander B. Kunin,
   Alexandra Seceleanu, "Adjoints of Morphisms of Neural Codes", arXiv:2603.10837,
   https://arxiv.org/abs/2603.10837. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_10837.BooleanRank
public import Papers.arxiv_2603_10837.Defect

/-!
# Intersection-Complete Boolean Rank and Minimum Neuron Number

Formalization of Section 6 Theorem 6.5 (`thm:intcompletefullrank`) with its sharp reducedness
guard and counterexample, Section 7.2 minimum neuron number `λ(C)`, and Appendix B
(`PCode_3down.pdf` and `PCode_3down_BMF.pdf`) of `arXiv:2603.10837v1`, all proved under standard
Lean axioms.

## Main declarations

* `reduceDim_eq_of_isReduced`, `reduceDim_le_codeBoolRank_of_isIntersectionComplete`,
  `n_lt_card_of_isReduced_of_isIntersectionComplete`,
  `codeBoolRank_eq_of_isReduced_of_isIntersectionComplete`,
  `codeBoolRank_bounds_of_isIntersectionComplete`: Theorem 6.5 (`thm:intcompletefullrank`) for
  reduced intersection-complete codes, general bounds, and the counterexample witness
  `intCompleteErratumCode`.
* `minNeuronNum`, `minNeuronNum_eq_reduceDim`, `pcodeMinNeuronNum`,
  `isReduced_iff_minNeuronNum_eq`, `minNeuronNum_coveredCode_le_of_isReduced`,
  `minNeuronNum_coveredCode_reducedCode_le`: Section 7.2 minimum neuron number and covering bound.
* `pcode3UpCode`, `pcode3DownCode`, `covers_pcode3UpCode_covered`,
  `isBMF_coveringMap_pcode3UpCode_zero`, `minNeuronNum_coveredCode_pcode3UpCode_zero`,
  `not_monotone_pcodeMinNeuronNum`: Appendix B (`fig:pcode3`, `fig:pcode3BMF`) `λ = 3 → λ = 4`
  covering BMF and non-monotonicity of `λ` on `PCode`.

## Source correspondence

Corresponds to Section 6 Theorem 6.5 (`thm:intcompletefullrank`), Section 7.2, and Appendix B
(`sec:isomorphismclasses`) of `arXiv:2603.10837v1`.
-/

public section

namespace Papers.arxiv_2603_10837

open scoped Papers.arxiv_2603_10837

/-! ### Section 6: Intersection-complete Boolean rank (`thm:intcompletefullrank`) -/

theorem reduceDim_le {n : ℕ} (C : NeuralCode n) : reduceDim C ≤ n := by
  simpa using Fintype.card_le_of_injective (reduceEmb C) (reduceEmb C).injective

theorem reduceDim_eq_of_isReduced {n : ℕ} {C : NeuralCode n} (hC : IsReduced C) :
    reduceDim C = n :=
  (isReduced_iso_dim_eq hC (isReduced_reducedCode C) (codesIso_iff.mpr ⟨reductionIso C⟩)).symm

private theorem codesIso_of_bijective_of_defect_eq_zero {n r : ℕ} {C : NeuralCode n}
    {D : NeuralCode r} {f : CodeMorphism C D} (hf : Function.Bijective f)
    (hdef : defect C = 0) : CodesIso C D := by
  classical
  have hcard_eq : C.card = D.card := by
    simpa only [Fintype.card_coe] using Fintype.card_of_bijective hf
  have htr_le : trunkNum D ≤ trunkNum C := trunkNum_le_of_surjective f hf.2
  have htr_ge : trunkNum C ≤ trunkNum D := by
    have hDC := card_le_trunkNum D
    have hdef_eq := defect_add_card_eq_trunkNum C
    omega
  have htr_eq : trunkNum C = trunkNum D := le_antisymm htr_ge htr_le
  rw [trunkNum_def, trunkNum_def] at htr_eq
  have himg_sub : (nonemptyTrunks D).image f.preimage ⊆ nonemptyTrunks C := fun S hS ↦ by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hDT, d, hdT⟩ := mem_nonemptyTrunks_iff.mp hT
    obtain ⟨c, hc⟩ := hf.2 ⟨d, hDT.subset hdT⟩
    exact mem_nonemptyTrunks_iff.mpr ⟨f.preimage_isTrunk' hDT,
      ⟨c.1, CodeMorphism.coe_mem_preimage_iff.mpr (by rw [hc]; exact hdT)⟩⟩
  have hinjOn : Set.InjOn f.preimage (nonemptyTrunks D : Set (NeuralCode r)) :=
    fun _ hS _ hT ↦ f.preimage_surjective_injective hf.2
      (mem_nonemptyTrunks_iff.mp hS).1.subset (mem_nonemptyTrunks_iff.mp hT).1.subset
  have himg_eq : (nonemptyTrunks D).image f.preimage = nonemptyTrunks C :=
    Finset.eq_of_subset_of_card_le himg_sub
      (by rw [Finset.card_image_of_injOn hinjOn]; exact le_of_eq htr_eq)
  let e : C ≃ D := Equiv.ofBijective f hf
  have hg_trunk : ∀ S : NeuralCode n, IsTrunk C S →
      IsTrunk D (D.filter (fun d ↦ ∃ hd : d ∈ D, (e.symm ⟨d, hd⟩).1 ∈ S)) := fun S hS ↦ by
    by_cases hne : S.Nonempty
    · have hSmem : S ∈ nonemptyTrunks C := mem_nonemptyTrunks_iff.mpr ⟨hS, hne⟩
      rw [← himg_eq, Finset.mem_image] at hSmem
      obtain ⟨T, hT, hTS⟩ := hSmem
      have hTD : IsTrunk D T := (mem_nonemptyTrunks_iff.mp hT).1
      have heq : D.filter (fun d ↦ ∃ hd : d ∈ D, (e.symm ⟨d, hd⟩).1 ∈ S) = T := by
        ext d
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hd, _, hmem⟩
          rw [← hTS, CodeMorphism.coe_mem_preimage_iff] at hmem
          have he : f (e.symm ⟨d, hd⟩) = ⟨d, hd⟩ := e.apply_symm_apply ⟨d, hd⟩
          change (e (e.symm ⟨d, hd⟩)).1 ∈ T at hmem
          simpa [he] using hmem
        · intro hdT
          refine ⟨hTD.subset hdT, hTD.subset hdT, ?_⟩
          rw [← hTS, CodeMorphism.coe_mem_preimage_iff]
          have he : f (e.symm ⟨d, hTD.subset hdT⟩) = ⟨d, hTD.subset hdT⟩ :=
            e.apply_symm_apply ⟨d, hTD.subset hdT⟩
          change (e (e.symm ⟨d, hTD.subset hdT⟩)).1 ∈ T
          simpa [he] using hdT
      exact heq ▸ hTD
    · have hemp : D.filter (fun d ↦ ∃ hd : d ∈ D, (e.symm ⟨d, hd⟩).1 ∈ S) = ∅ := by
        ext d
        simp [Finset.not_nonempty_iff_eq_empty.mp hne]
      rw [hemp]
      exact IsTrunk.empty D
  exact codesIso_iff.mpr ⟨⟨f, ⟨e.symm, hg_trunk⟩, e.symm_apply_apply, e.apply_symm_apply⟩⟩

/-- For any intersection-complete code `C`, `reduceDim C ≤ codeBoolRank C`. -/
theorem reduceDim_le_codeBoolRank_of_isIntersectionComplete {n : ℕ} {C : NeuralCode n}
    (hC : IsIntersectionComplete C) : reduceDim C ≤ codeBoolRank C := by
  let M := Classical.choose (exists_representsCode C)
  have hM : RepresentsCode M C := Classical.choose_spec (exists_representsCode C)
  let r := codeBoolRank C
  have hr : r = boolRank M := codeBoolRank_eq_boolRank_of_representsCode hM
  obtain ⟨V, H, hprod⟩ := isBoolRankFactorization_iff.mp (hr ▸ boolRank_spec M)
  obtain ⟨f, _, hbij⟩ := isFactor_of_boolRankFactorization hM hprod
  have hiso : CodesIso C (matrixCode (boolMatrixResidual M H)) :=
    codesIso_of_bijective_of_defect_eq_zero hbij
      ((defect_eq_zero_iff_isIntersectionComplete C).mpr hC)
  rw [(reducedCode_unique_up_to_perm hiso).1]
  exact reduceDim_le (matrixCode (boolMatrixResidual M H))

/-- Any intersection-complete code `C` satisfies `reduceDim C ≤ codeBoolRank C ≤ min C.card n`. -/
theorem codeBoolRank_bounds_of_isIntersectionComplete {n : ℕ} {C : NeuralCode n}
    (hC : IsIntersectionComplete C) :
    reduceDim C ≤ codeBoolRank C ∧ codeBoolRank C ≤ min C.card n :=
  ⟨reduceDim_le_codeBoolRank_of_isIntersectionComplete hC, codeBoolRank_le_min C⟩

/-- Any positive-dimension reduced intersection-complete code on `n` neurons has strictly more
than `n` codewords. -/
theorem n_lt_card_of_isReduced_of_isIntersectionComplete {n : ℕ} (hn : 0 < n) {C : NeuralCode n}
    (hred : IsReduced C) (hic : IsIntersectionComplete C) : n < C.card := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hnt := (isReduced_iff.mp hred).1
  have hnr := (isReduced_iff.mp hred).2
  have hne0 : (simpleTrunk C i₀).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt isTrivialNeuron_iff.mpr (hnt i₀))
  have hCne : C.Nonempty := hne0.mono (IsTrunk.simpleTrunk C i₀).subset
  have hroot_mem : ∀ S : Finset (Finset (Fin n)), S ⊆ C → S.Nonempty → codeRoot S ∈ C :=
    fun S hS hne ↦ intersectionCompletion_subset Finset.Subset.rfl hic
      (mem_intersectionCompletion_iff.mpr ⟨S, hS, hne, rfl⟩)
  have hC_root_mem : codeRoot C ∈ C := hroot_mem C Finset.Subset.rfl hCne
  have hC_root_empty : codeRoot C = ∅ := by
    by_contra hne
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hredTo : IsRedundantTo C j ∅ := isRedundantTo_iff.mpr ⟨Finset.notMem_empty j, by
      ext c
      simp only [mem_simpleTrunk_iff, trunk_empty]
      exact ⟨fun hc ↦ hc.1, fun hc ↦ ⟨hc, (mem_codeRoot_iff.mp hj) c hc⟩⟩⟩
    exact hnr j (isRedundantNeuron_iff.mpr ⟨∅, hredTo⟩)
  have h0mem : (∅ : Finset (Fin n)) ∈ C := hC_root_empty ▸ hC_root_mem
  have hnr_mem : ∀ i : Fin n, neuronRoot C i ∈ C := fun i ↦ by
    rw [neuronRoot_def]
    exact hroot_mem (simpleTrunk C i) (IsTrunk.simpleTrunk C i).subset
      (Finset.nonempty_iff_ne_empty.mpr (mt isTrivialNeuron_iff.mpr (hnt i)))
  have hnr_ne : ∀ i : Fin n, neuronRoot C i ≠ ∅ := fun i hEq ↦ by
    have him : i ∈ neuronRoot C i := by
      rw [neuronRoot_def, mem_codeRoot_iff]
      exact fun _ hσ ↦ (mem_simpleTrunk_iff.mp hσ).2
    rw [hEq] at him
    exact Finset.notMem_empty i him
  have hnr_inj : Set.InjOn (neuronRoot C) (Finset.univ : Finset (Fin n)) :=
    fun i _ j _ hEq ↦ by
      by_contra hne
      have hne_i : (simpleTrunk C i).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (mt isTrivialNeuron_iff.mpr (hnt i))
      have hne_j : (simpleTrunk C j).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr (mt isTrivialNeuron_iff.mpr (hnt j))
      have htr_i := trunk_codeRoot_eq_of_nonempty (IsTrunk.simpleTrunk C i) hne_i
      have htr_j := trunk_codeRoot_eq_of_nonempty (IsTrunk.simpleTrunk C j) hne_j
      rw [← neuronRoot_def] at htr_i htr_j
      have hredTo : IsRedundantTo C i {j} := isRedundantTo_iff.mpr ⟨by simp [hne], by
        rw [htr_i, hEq, ← htr_j, simpleTrunk_def]⟩
      exact hnr i (isRedundantNeuron_iff.mpr ⟨{j}, hredTo⟩)
  have hsub : insert ∅ (Finset.univ.image (neuronRoot C)) ⊆ C := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact h0mem
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc'
      exact hnr_mem i
  have hnot : (∅ : Finset (Fin n)) ∉ Finset.univ.image (neuronRoot C) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hEq
    exact hnr_ne i hEq
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hnr_inj,
    Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- Every reduced intersection-complete code `C` on `n` neurons has full Boolean rank
`codeBoolRank C = n = min C.card n`. -/
theorem codeBoolRank_eq_of_isReduced_of_isIntersectionComplete {n : ℕ} {C : NeuralCode n}
    (hred : IsReduced C) (hic : IsIntersectionComplete C) :
    codeBoolRank C = n ∧ codeBoolRank C = min C.card n := by
  have hle : codeBoolRank C ≤ min C.card n := codeBoolRank_le_min C
  have hge : n ≤ codeBoolRank C := by
    calc
      n = reduceDim C := (reduceDim_eq_of_isReduced hred).symm
      _ ≤ codeBoolRank C := reduceDim_le_codeBoolRank_of_isIntersectionComplete hic
  have hmin : min C.card n ≤ n := min_le_right C.card n
  have hrank : codeBoolRank C = n := le_antisymm (hle.trans hmin) hge
  refine ⟨hrank, le_antisymm hle ?_⟩
  rw [hrank]
  exact hmin

/-- Unreduced intersection-complete witness code `{∅, {0, 1}, {2}, {0, 1, 2}} ⊆ 2^[3]` with
`4` codewords on `3` neurons, yet Boolean rank `2 < min 4 3`. -/
def intCompleteErratumCode : NeuralCode 3 := {∅, {0, 1}, {2}, {0, 1, 2}}

theorem intCompleteErratumCode_def :
    intCompleteErratumCode = {∅, {0, 1}, {2}, {0, 1, 2}} := by rw [intCompleteErratumCode]

@[simp] theorem mem_intCompleteErratumCode_iff {c : Finset (Fin 3)} :
    c ∈ intCompleteErratumCode ↔ c = ∅ ∨ c = {0, 1} ∨ c = {2} ∨ c = {0, 1, 2} := by
  simp [intCompleteErratumCode]

theorem isIntersectionComplete_intCompleteErratumCode :
    IsIntersectionComplete intCompleteErratumCode := by
  rw [isIntersectionComplete_iff]
  intro σ hσ τ hτ
  rcases mem_intCompleteErratumCode_iff.mp hσ with rfl | rfl | rfl | rfl <;>
    rcases mem_intCompleteErratumCode_iff.mp hτ with rfl | rfl | rfl | rfl <;>
    decide

theorem card_intCompleteErratumCode : intCompleteErratumCode.card = 4 := by decide

theorem codeBoolRank_intCompleteErratumCode : codeBoolRank intCompleteErratumCode = 2 := by
  let M : Matrix (Fin 4) (Fin 3) BoolSemifield :=
    Matrix.of ![![0, 0, 0], ![1, 1, 0], ![0, 0, 1], ![1, 1, 1]]
  have hM : RepresentsCode M intCompleteErratumCode := by
    rw [representsCode_iff, matrixCode_def]
    ext c
    have hrow : ∀ r : Fin 4, boolVecSupport (M r) = ![∅, {0, 1}, {2}, {0, 1, 2}] r := by
      intro r; ext i; rw [mem_boolVecSupport_iff]
      fin_cases r <;> fin_cases i <;> simp [M]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hrow, Fin.exists_fin_succ, Fin.isValue,
      IsEmpty.exists_iff, or_false, Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [mem_intCompleteErratumCode_iff]
    tauto
  rw [codeBoolRank_eq_boolRank_of_representsCode hM]
  refine le_antisymm ?_ ?_
  · let V : Matrix (Fin 4) (Fin 2) BoolSemifield :=
      Matrix.of ![![0, 0], ![1, 0], ![0, 1], ![1, 1]]
    let H : Matrix (Fin 2) (Fin 3) BoolSemifield := Matrix.of ![![1, 1, 0], ![0, 0, 1]]
    refine boolRank_le_iff.mpr (isBoolRankFactorization_iff.mpr ⟨V, H, ?_⟩)
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [M, V, H]
  · by_contra hlt
    have hle1 : boolRank M ≤ 1 := Nat.lt_succ_iff.mp (not_le.mp hlt)
    obtain ⟨V, H, hprod⟩ := isBoolRankFactorization_iff.mp (boolRank_le_iff.mp hle1)
    have h10 : M 1 0 = 1 := by simp [M]
    have h12 : M 1 2 = 0 := by simp [M]
    have h22 : M 2 2 = 1 := by simp [M]
    rw [hprod, Matrix.mul_apply, Fin.sum_univ_one, boolSemifield_mul_eq_one_iff] at h10 h22
    rw [hprod, Matrix.mul_apply, Fin.sum_univ_one, boolSemifield_mul_eq_zero_iff] at h12
    rcases h12 with hv | hh
    · exact boolSemifield_zero_ne_one (hv.symm.trans h10.1)
    · exact boolSemifield_zero_ne_one (hh.symm.trans h22.2)

theorem not_isReduced_intCompleteErratumCode : ¬ IsReduced intCompleteErratumCode := by
  intro hred
  have h := (codeBoolRank_eq_of_isReduced_of_isIntersectionComplete hred
    isIntersectionComplete_intCompleteErratumCode).1
  rw [codeBoolRank_intCompleteErratumCode] at h
  omega

theorem intCompleteErratumCode_rank_lt_min :
    IsIntersectionComplete intCompleteErratumCode ∧
      codeBoolRank intCompleteErratumCode < min intCompleteErratumCode.card 3 := by
  refine ⟨isIntersectionComplete_intCompleteErratumCode, ?_⟩
  rw [codeBoolRank_intCompleteErratumCode, card_intCompleteErratumCode]
  decide

/-- The full 2-neuron code `example61CodeC` is intersection-complete. -/
theorem isIntersectionComplete_example61CodeC : IsIntersectionComplete example61CodeC := by
  rw [isIntersectionComplete_iff]
  intro σ hσ τ hτ
  rcases mem_example61CodeC_iff.mp hσ with rfl | rfl | rfl | rfl <;>
    rcases mem_example61CodeC_iff.mp hτ with rfl | rfl | rfl | rfl <;>
    rw [mem_example61CodeC_iff] <;> decide

/-- Non-degenerate joint-hypothesis witness instantiating
`codeBoolRank_eq_of_isReduced_of_isIntersectionComplete` on `example61CodeC`. -/
theorem codeBoolRank_example61CodeC_eq_min :
    IsReduced example61CodeC ∧ IsIntersectionComplete example61CodeC ∧
      codeBoolRank example61CodeC = 2 ∧
        codeBoolRank example61CodeC = min example61CodeC.card 2 := by
  have hred : IsReduced example61CodeC := by
    rw [isReduced_iff]
    refine ⟨fun i htriv ↦ ?_, fun i hred ↦ ?_⟩
    · rw [isTrivialNeuron_iff, Finset.eq_empty_iff_forall_notMem] at htriv
      fin_cases i
      · exact htriv {0} (mem_simpleTrunk_iff.mpr
          ⟨mem_example61CodeC_iff.mpr (by decide), by decide⟩)
      · exact htriv {1} (mem_simpleTrunk_iff.mpr
          ⟨mem_example61CodeC_iff.mpr (by decide), by decide⟩)
    · obtain ⟨σ, hr⟩ := isRedundantNeuron_iff.mp hred
      obtain ⟨hiσ, htr⟩ := isRedundantTo_iff.mp hr
      have hmem : ∀ c ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 2))),
          i ∈ c ↔ σ ⊆ c := fun c hc ↦ by
        have hext := Finset.ext_iff.mp htr c
        simpa [mem_simpleTrunk_iff, mem_trunk_iff, example61CodeC_def, hc] using hext
      have hdec : ∀ (a : Fin 2) (τ : Finset (Fin 2)),
          ¬ (a ∉ τ ∧ ∀ c ∈ ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 2))),
            a ∈ c ↔ τ ⊆ c) := by decide
      exact hdec i σ ⟨hiσ, hmem⟩
  have hrank :=
    codeBoolRank_eq_of_isReduced_of_isIntersectionComplete hred
      isIntersectionComplete_example61CodeC
  exact ⟨hred, isIntersectionComplete_example61CodeC, hrank.1, hrank.2⟩

/-! ### Section 7.2 and Appendix B: Minimum neuron number and `PCode` non-monotonicity -/

/-- Code `C` is isomorphic to some code on `k` neurons. -/
def IsIsoToDim {n : ℕ} (C : NeuralCode n) (k : ℕ) : Prop :=
  ∃ D : NeuralCode k, CodesIso C D

theorem isIsoToDim_iff {n : ℕ} {C : NeuralCode n} {k : ℕ} :
    IsIsoToDim C k ↔ ∃ D : NeuralCode k, CodesIso C D := by rw [IsIsoToDim]

theorem exists_isIsoToDim {n : ℕ} (C : NeuralCode n) : ∃ k, IsIsoToDim C k :=
  ⟨n, isIsoToDim_iff.mpr ⟨C, CodesIso.refl C⟩⟩

/-- Minimum neuron number `λ(C)`: the smallest `k` such that `C` is isomorphic to a code on `k`
neurons. -/
noncomputable def minNeuronNum {n : ℕ} (C : NeuralCode n) : ℕ :=
  @Nat.find (IsIsoToDim C) (Classical.decPred _) (exists_isIsoToDim C)

theorem minNeuronNum_def {n : ℕ} (C : NeuralCode n) :
    minNeuronNum C = @Nat.find (IsIsoToDim C) (Classical.decPred _) (exists_isIsoToDim C) := by
  rw [minNeuronNum]

theorem minNeuronNum_spec {n : ℕ} (C : NeuralCode n) : IsIsoToDim C (minNeuronNum C) := by
  rw [minNeuronNum_def]
  exact @Nat.find_spec (IsIsoToDim C) (Classical.decPred _) (exists_isIsoToDim C)

theorem minNeuronNum_le_iff {n : ℕ} {C : NeuralCode n} {k : ℕ}
    (h : IsIsoToDim C k) : minNeuronNum C ≤ k := by
  rw [minNeuronNum_def]
  exact @Nat.find_min' (IsIsoToDim C) (Classical.decPred _) (exists_isIsoToDim C) k h

theorem minNeuronNum_eq_reduceDim {n : ℕ} (C : NeuralCode n) : minNeuronNum C = reduceDim C := by
  refine le_antisymm ?_ ?_
  · exact minNeuronNum_le_iff (isIsoToDim_iff.mpr
      ⟨reducedCode C, codesIso_iff.mpr ⟨reductionIso C⟩⟩)
  · obtain ⟨D, hCD⟩ := isIsoToDim_iff.mp (minNeuronNum_spec C)
    rw [(reducedCode_unique_up_to_perm hCD).1]
    exact reduceDim_le D

theorem minNeuronNum_eq_of_codesIso {n r : ℕ} {C : NeuralCode n} {D : NeuralCode r}
    (h : CodesIso C D) : minNeuronNum C = minNeuronNum D := by
  rw [minNeuronNum_eq_reduceDim, minNeuronNum_eq_reduceDim, (reducedCode_unique_up_to_perm h).1]

/-- Minimum neuron number lifted to the poset `PCode`. -/
noncomputable def pcodeMinNeuronNum : PCode → ℕ :=
  Quotient.lift (fun x ↦ minNeuronNum x.2) (fun _ _ h ↦ minNeuronNum_eq_of_codesIso h)

@[simp] theorem pcodeMinNeuronNum_mk {n : ℕ} (C : NeuralCode n) :
    pcodeMinNeuronNum ⟦⟨n, C⟩⟧ = minNeuronNum C := by
  rw [pcodeMinNeuronNum]
  rfl

theorem isReduced_iff_minNeuronNum_eq {n : ℕ} (C : NeuralCode n) :
    IsReduced C ↔ minNeuronNum C = n := by
  constructor
  · intro hred
    rw [minNeuronNum_eq_reduceDim, reduceDim_eq_of_isReduced hred]
  · intro heq
    by_contra hnred
    cases n with
    | zero =>
      exact hnred (isReduced_iff.mpr ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩)
    | succ m =>
      rw [isReduced_iff, not_and] at hnred
      have hbad : (∃ i : Fin (m + 1), IsTrivialNeuron C i) ∨
          (∃ i : Fin (m + 1), IsRedundantNeuron C i) := by
        by_cases ht : ∀ i, ¬ IsTrivialNeuron C i
        · right; by_contra hnr; push Not at hnr; exact hnred ht hnr
        · left; push Not at ht; exact ht
      have hle : minNeuronNum C ≤ m := by
        rcases hbad with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact minNeuronNum_le_iff (isIsoToDim_iff.mpr
            ⟨deleteNeuron C i, codesIso_iff.mpr ⟨deleteNeuronIso_of_trivial C i hi⟩⟩)
        · exact minNeuronNum_le_iff (isIsoToDim_iff.mpr
            ⟨deleteNeuron C i, codesIso_iff.mpr ⟨deleteNeuronIso_of_redundant C i hi⟩⟩)
      omega

theorem isTrivialNeuron_notMem_range_reduceEmb {n : ℕ} {C : NeuralCode n} {j : Fin n}
    (hj : IsTrivialNeuron C j) : j ∉ Set.range (reduceEmb C) := by
  rintro ⟨a, ha⟩
  have htriv_a : IsTrivialNeuron (reducedCode C) a := by
    rw [isTrivialNeuron_iff_forall_not_mem]
    intro d hd
    rw [reducedCode_eq_image_reduceEmb] at hd
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), ha]
    exact (isTrivialNeuron_iff_forall_not_mem C j).mp hj c hc
  exact (isReduced_iff.mp (isReduced_reducedCode C)).1 a htriv_a

theorem minNeuronNum_coveredCode_le {n : ℕ} (C : NeuralCode n) (i : Fin n) :
    minNeuronNum (coveredCode C i) ≤ 2 * n - 2 := by
  rw [minNeuronNum_eq_reduceDim]
  let i₁ : Fin (2 * n) := ⟨i.1, by omega⟩
  let i₂ : Fin (2 * n) := ⟨n + i.1, by omega⟩
  have hi₁₂ : i₁ ≠ i₂ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [i₁, i₂] at hv
    omega
  let S : Finset (Fin (2 * n)) := (Finset.univ.erase i₁).erase i₂
  have hS_card : S.card = 2 * n - 2 := by
    have h1 : i₁ ∈ (Finset.univ : Finset (Fin (2 * n))) := Finset.mem_univ _
    have h2 : i₂ ∈ (Finset.univ : Finset (Fin (2 * n))).erase i₁ :=
      Finset.mem_erase.mpr ⟨hi₁₂.symm, Finset.mem_univ _⟩
    rw [show S = (Finset.univ.erase i₁).erase i₂ from rfl,
      Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hmem : ∀ a : Fin (reduceDim (coveredCode C i)),
      reduceEmb (coveredCode C i) a ∈ S := fun a ↦ by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    · intro heq
      exact isTrivialNeuron_notMem_range_reduceEmb (isTrivialNeuron_coveredCode_snd C i) ⟨a, heq⟩
    · intro heq
      exact isTrivialNeuron_notMem_range_reduceEmb (isTrivialNeuron_coveredCode_fst C i) ⟨a, heq⟩
  calc
    reduceDim (coveredCode C i)
        = (Finset.univ : Finset (Fin (reduceDim (coveredCode C i)))).card := by simp
    _ = ((Finset.univ : Finset (Fin (reduceDim (coveredCode C i)))).image
          (reduceEmb (coveredCode C i))).card :=
        (Finset.card_image_of_injective _ (reduceEmb (coveredCode C i)).injective).symm
    _ ≤ S.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun a _ ↦ hmem a)
    _ = 2 * n - 2 := hS_card

/-- Covering-map neuron bound for reduced codes: `λ(C^(i)) ≤ 2 * λ(C) - 2`. -/
theorem minNeuronNum_coveredCode_le_of_isReduced {n : ℕ} {C : NeuralCode n} (hC : IsReduced C)
    (i : Fin n) : minNeuronNum (coveredCode C i) ≤ 2 * minNeuronNum C - 2 := by
  rw [(isReduced_iff_minNeuronNum_eq C).mp hC]
  exact minNeuronNum_coveredCode_le C i

/-- Covering-map neuron bound on reduced representatives: `λ(ρ(C)^(i)) ≤ 2 * λ(C) - 2`. -/
theorem minNeuronNum_coveredCode_reducedCode_le {n : ℕ} (C : NeuralCode n)
    (i : Fin (reduceDim C)) :
    minNeuronNum (coveredCode (reducedCode C) i) ≤ 2 * minNeuronNum C - 2 := by
  rw [minNeuronNum_eq_reduceDim C]
  exact minNeuronNum_coveredCode_le (reducedCode C) i

/-- Witness code `{∅, {1}, {2}, {0, 1}, {0, 2}} ⊆ 2^[3]` with `minNeuronNum = 3` whose free
covering map at neuron `0` is a BMF onto a code with `minNeuronNum = 4`. -/
def pcode3UpCode : NeuralCode 3 := {∅, {1}, {2}, {0, 1}, {0, 2}}

theorem pcode3UpCode_def : pcode3UpCode = {∅, {1}, {2}, {0, 1}, {0, 2}} := by rw [pcode3UpCode]

@[simp] theorem mem_pcode3UpCode_iff {c : Finset (Fin 3)} :
    c ∈ pcode3UpCode ↔ c = ∅ ∨ c = {1} ∨ c = {2} ∨ c = {0, 1} ∨ c = {0, 2} := by
  simp [pcode3UpCode]

theorem isReduced_pcode3UpCode : IsReduced pcode3UpCode := by
  rw [isReduced_iff]
  refine ⟨fun i htriv ↦ ?_, fun i hred ↦ ?_⟩
  · rw [isTrivialNeuron_iff, Finset.eq_empty_iff_forall_notMem] at htriv
    fin_cases i
    · exact htriv {0, 1} (mem_simpleTrunk_iff.mpr ⟨by simp, by decide⟩)
    · exact htriv {1} (mem_simpleTrunk_iff.mpr ⟨by simp, by decide⟩)
    · exact htriv {2} (mem_simpleTrunk_iff.mpr ⟨by simp, by decide⟩)
  · obtain ⟨σ, hr⟩ := isRedundantNeuron_iff.mp hred
    obtain ⟨hiσ, htr⟩ := isRedundantTo_iff.mp hr
    have hmem : ∀ c ∈ ({∅, {1}, {2}, {0, 1}, {0, 2}} : Finset (Finset (Fin 3))),
        i ∈ c ↔ σ ⊆ c := fun c hc ↦ by
      have hext := Finset.ext_iff.mp htr c
      simpa [mem_simpleTrunk_iff, mem_trunk_iff, pcode3UpCode_def, hc] using hext
    have hdec : ∀ (a : Fin 3) (τ : Finset (Fin 3)),
        ¬ (a ∉ τ ∧ ∀ c ∈ ({∅, {1}, {2}, {0, 1}, {0, 2}} : Finset (Finset (Fin 3))),
          a ∈ c ↔ τ ⊆ c) := by decide
    exact hdec i σ ⟨hiσ, hmem⟩

theorem minNeuronNum_pcode3UpCode : minNeuronNum pcode3UpCode = 3 :=
  (isReduced_iff_minNeuronNum_eq pcode3UpCode).mp isReduced_pcode3UpCode

theorem isFreeNeuron_pcode3UpCode_zero : IsFreeNeuron pcode3UpCode 0 := by
  rw [isFreeNeuron_iff, neuronRoot_def]
  have hroot : codeRoot (simpleTrunk pcode3UpCode 0) = {0} := by
    ext x
    rw [mem_codeRoot_iff]
    fin_cases x <;> simp [mem_simpleTrunk_iff, mem_pcode3UpCode_iff]
  rw [hroot]
  decide

theorem covers_pcode3UpCode_covered : Covers pcode3UpCode (coveredCode pcode3UpCode 0) :=
  covers_coveredCode isReduced_pcode3UpCode 0

theorem isBMF_coveringMap_pcode3UpCode_zero : IsBMF (coveringMap pcode3UpCode 0) :=
  (isBMF_coveringMap_iff_isFreeNeuron isReduced_pcode3UpCode 0).mpr
    isFreeNeuron_pcode3UpCode_zero

/-- Explicit 4-neuron reduced model `{∅, {0}, {1}, {0, 2}, {1, 3}} ⊆ 2^[4]` for
`coveredCode pcode3UpCode 0`. -/
def pcode3DownCode : NeuralCode 4 := {∅, {0}, {1}, {0, 2}, {1, 3}}

theorem pcode3DownCode_def : pcode3DownCode = {∅, {0}, {1}, {0, 2}, {1, 3}} := by
  rw [pcode3DownCode]

@[simp] theorem mem_pcode3DownCode_iff {c : Finset (Fin 4)} :
    c ∈ pcode3DownCode ↔ c = ∅ ∨ c = {0} ∨ c = {1} ∨ c = {0, 2} ∨ c = {1, 3} := by
  simp [pcode3DownCode]

theorem isReduced_pcode3DownCode : IsReduced pcode3DownCode := by
  rw [isReduced_iff]
  refine ⟨fun i htriv ↦ ?_, fun i hred ↦ ?_⟩
  · rw [isTrivialNeuron_iff, Finset.eq_empty_iff_forall_notMem] at htriv
    fin_cases i
    · exact htriv {0} (mem_simpleTrunk_iff.mpr ⟨by simp, by decide⟩)
    · exact htriv {1} (mem_simpleTrunk_iff.mpr ⟨by simp, by decide⟩)
    · exact htriv {0, 2} (mem_simpleTrunk_iff.mpr ⟨by simp, by decide⟩)
    · exact htriv {1, 3} (mem_simpleTrunk_iff.mpr ⟨by simp, by decide⟩)
  · obtain ⟨σ, hr⟩ := isRedundantNeuron_iff.mp hred
    obtain ⟨hiσ, htr⟩ := isRedundantTo_iff.mp hr
    have hmem : ∀ c ∈ ({∅, {0}, {1}, {0, 2}, {1, 3}} : Finset (Finset (Fin 4))),
        i ∈ c ↔ σ ⊆ c := fun c hc ↦ by
      have hext := Finset.ext_iff.mp htr c
      simpa [mem_simpleTrunk_iff, mem_trunk_iff, pcode3DownCode_def, hc] using hext
    have hdec : ∀ (a : Fin 4) (τ : Finset (Fin 4)),
        ¬ (a ∉ τ ∧ ∀ c ∈ ({∅, {0}, {1}, {0, 2}, {1, 3}} : Finset (Finset (Fin 4))),
          a ∈ c ↔ τ ⊆ c) := by decide
    exact hdec i σ ⟨hiσ, hmem⟩

private def pcode3SimpleTrunk (a : Fin 3) : Finset (Finset (Fin 3)) :=
  ({∅, {1}, {2}, {0, 1}, {0, 2}} : Finset (Finset (Fin 3))).filter (fun c ↦ a ∈ c)

private theorem simpleTrunk_pcode3UpCode_eq (a : Fin 3) :
    simpleTrunk pcode3UpCode a = pcode3SimpleTrunk a := by
  ext c
  simp [mem_simpleTrunk_iff, mem_pcode3UpCode_iff, pcode3SimpleTrunk]

private theorem coveringMapRaw_pcode3UpCode_zero_eq (c : Finset (Fin 3)) :
    coveringMapRaw pcode3UpCode 0 c =
      Finset.univ.filter fun j : Fin 6 ↦
        if hj : j.1 < 3 then
          pcode3SimpleTrunk ⟨j.1, hj⟩ ≠ pcode3SimpleTrunk 0 ∧ c ∈ pcode3SimpleTrunk ⟨j.1, hj⟩
        else
          pcode3SimpleTrunk ⟨j.1 - 3, by omega⟩ ∩ pcode3SimpleTrunk 0 ≠ pcode3SimpleTrunk 0 ∧
            c ∈ pcode3SimpleTrunk ⟨j.1 - 3, by omega⟩ ∩ pcode3SimpleTrunk 0 := by
  ext j
  rw [mem_coveringMapRaw_iff, Finset.mem_filter, and_iff_right (Finset.mem_univ j)]
  by_cases hj : j.1 < 3
  · rw [coveringTrunk_lt pcode3UpCode 0 hj]
    simp only [hj, ↓reduceDIte]
    rw [simpleTrunk_pcode3UpCode_eq, simpleTrunk_pcode3UpCode_eq]
    split_ifs with h <;> simp [h]
  · rw [coveringTrunk_ge pcode3UpCode 0 (Nat.not_lt.mp hj)]
    simp only [hj, ↓reduceDIte]
    rw [simpleTrunk_pcode3UpCode_eq, simpleTrunk_pcode3UpCode_eq]
    split_ifs with h <;> simp [h]

private theorem coveredCode_pcode3UpCode_zero_eq :
    coveredCode pcode3UpCode 0 = {∅, {1}, {2}, {1, 4}, {2, 5}} := by
  ext d
  rw [mem_coveredCode_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [coveringMapRaw_pcode3UpCode_zero_eq]
    rcases mem_pcode3UpCode_iff.mp hc with rfl | rfl | rfl | rfl | rfl <;>
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        decide
  · intro hd
    rcases show d = ∅ ∨ d = {1} ∨ d = {2} ∨ d = {1, 4} ∨ d = {2, 5} by simpa using hd with
      rfl | rfl | rfl | rfl | rfl
    · exact ⟨∅, by simp, by rw [coveringMapRaw_pcode3UpCode_zero_eq]; decide⟩
    · exact ⟨{1}, by simp, by rw [coveringMapRaw_pcode3UpCode_zero_eq]; decide⟩
    · exact ⟨{2}, by simp, by rw [coveringMapRaw_pcode3UpCode_zero_eq]; decide⟩
    · exact ⟨{0, 1}, by simp, by rw [coveringMapRaw_pcode3UpCode_zero_eq]; decide⟩
    · exact ⟨{0, 2}, by simp, by rw [coveringMapRaw_pcode3UpCode_zero_eq]; decide⟩

private theorem deleteNeuronWord_eq_filter {n : ℕ} (i : Fin (n + 1)) (s : Finset (Fin (n + 1))) :
    deleteNeuronWord i s = Finset.univ.filter (fun j : Fin n ↦ i.succAbove j ∈ s) :=
  Finset.ext fun j ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    mem_deleteNeuronWord_iff]

theorem codesIso_coveredCode_pcode3UpCode_pcode3DownCode :
    CodesIso (coveredCode pcode3UpCode 0) pcode3DownCode := by
  let D₆ : NeuralCode 6 := coveredCode pcode3UpCode 0
  have htriv3 : IsTrivialNeuron D₆ 3 := by
    simpa [D₆, show (3 : Fin 6) = ⟨3 + (0 : Fin 3).1, by omega⟩ from rfl] using
      isTrivialNeuron_coveredCode_snd pcode3UpCode 0
  let e₁ : CodeIso D₆ (deleteNeuron D₆ 3) := deleteNeuronIso_of_trivial D₆ 3 htriv3
  let D₅ : NeuralCode 5 := deleteNeuron D₆ 3
  have hD₅ : D₅ = {∅, {1}, {2}, {1, 3}, {2, 4}} := by
    ext d
    simp only [D₅, D₆, mem_deleteNeuron_iff, coveredCode_pcode3UpCode_zero_eq,
      deleteNeuronWord_eq_filter]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases show s = ∅ ∨ s = {1} ∨ s = {2} ∨ s = {1, 4} ∨ s = {2, 5} by simpa using hs with
        rfl | rfl | rfl | rfl | rfl <;> decide
    · intro hd
      rcases show d = ∅ ∨ d = {1} ∨ d = {2} ∨ d = {1, 3} ∨ d = {2, 4} by simpa using hd with
        rfl | rfl | rfl | rfl | rfl
      · exact ⟨∅, by simp, by decide⟩
      · exact ⟨{1}, by simp, by decide⟩
      · exact ⟨{2}, by simp, by decide⟩
      · exact ⟨{1, 4}, by simp, by decide⟩
      · exact ⟨{2, 5}, by simp, by decide⟩
  have htriv0 : IsTrivialNeuron D₅ 0 := by
    rw [isTrivialNeuron_iff, Finset.eq_empty_iff_forall_notMem]
    intro d hd
    have hd5 := (mem_simpleTrunk_iff.mp hd).1
    have h0 := (mem_simpleTrunk_iff.mp hd).2
    rw [hD₅] at hd5
    rcases show d = ∅ ∨ d = {1} ∨ d = {2} ∨ d = {1, 3} ∨ d = {2, 4} by simpa using hd5 with
      rfl | rfl | rfl | rfl | rfl <;> revert h0 <;> decide
  let e₂ : CodeIso D₅ (deleteNeuron D₅ 0) := deleteNeuronIso_of_trivial D₅ 0 htriv0
  have hD₄ : deleteNeuron D₅ 0 = pcode3DownCode := by
    ext d
    rw [mem_deleteNeuron_iff, hD₅, mem_pcode3DownCode_iff]
    simp only [deleteNeuronWord_eq_filter]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases show s = ∅ ∨ s = {1} ∨ s = {2} ∨ s = {1, 3} ∨ s = {2, 4} by simpa using hs with
        rfl | rfl | rfl | rfl | rfl <;> decide
    · intro hd
      rcases hd with rfl | rfl | rfl | rfl | rfl
      · exact ⟨∅, by simp, by decide⟩
      · exact ⟨{1}, by simp, by decide⟩
      · exact ⟨{2}, by simp, by decide⟩
      · exact ⟨{1, 3}, by simp, by decide⟩
      · exact ⟨{2, 4}, by simp, by decide⟩
  exact codesIso_iff.mpr ⟨hD₄ ▸ e₁.trans e₂⟩

theorem minNeuronNum_coveredCode_pcode3UpCode_zero :
    minNeuronNum (coveredCode pcode3UpCode 0) = 4 := by
  rw [minNeuronNum_eq_of_codesIso codesIso_coveredCode_pcode3UpCode_pcode3DownCode]
  exact (isReduced_iff_minNeuronNum_eq pcode3DownCode).mp isReduced_pcode3DownCode

/-- Non-monotonicity of minimum neuron number on `PCode`: `coveredCode pcode3UpCode 0 ≤
pcode3UpCode` (in fact covered by a BMF), yet `minNeuronNum = 4 > 3`. -/
theorem not_monotone_pcodeMinNeuronNum : ¬ Monotone pcodeMinNeuronNum := by
  intro hmono
  have hle : (⟦⟨6, coveredCode pcode3UpCode 0⟩⟧ : PCode) ≤ ⟦⟨3, pcode3UpCode⟩⟧ :=
    pcode_le_iff.mpr (covers_iff.mp covers_pcode3UpCode_covered).1
  have hmin := hmono hle
  simp only [pcodeMinNeuronNum_mk, minNeuronNum_coveredCode_pcode3UpCode_zero,
    minNeuronNum_pcode3UpCode] at hmin
  omega

end Papers.arxiv_2603_10837
