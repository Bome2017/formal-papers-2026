module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Renming Song, Li Wang, "Laws of
   the iterated logarithm for the range of once-reinforced random walk on $\mathbb{Z}$",
   arXiv:2610.36790 (v1), https://arxiv.org/abs/2610.36790v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36790.InverseRangeDecompBase

/-!
# Inverse Range Decomposition for Once-Reinforced Random Walk on `ℤ`

This module proves Lemma 2.1 (`\label{lem-2.1}`, Equations `\eqref{2.1}` and `\eqref{2.2}`) of
`arXiv:2610.36790v1` unconditionally under standard Lean axioms for any process satisfying
`IsOnceReinforcedWalk P c X`.

Starting from the transition specification of `IsOnceReinforcedWalk`, we establish the conditional
stay-then-exit cylinder probability recurrence matching `qStay`, deduce almost-sure finiteness and
additive decomposition of the inverse range `S_k`, prove the finite-dimensional joint probability
mass function of the increments `T_i = S_{i+1} - S_i`, and conclude mutual independence, marginal
and joint excursion representations, and the single-excursion lower tail inequality.

## Main declarations

* `Papers.arxiv_2610_36790.summable_qStay_zero`,
  `Papers.arxiv_2610_36790.tsum_qStay_zero`: normalization of the boundary exit law `qStay`.
* `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.ae_forall_exists_rangeWalk`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.ae_invRange_zero`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.ae_invRange_one`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.ae_invRange_eq_one_add_sum`:
  almost-sure finiteness of range hitting times and Equation `\eqref{2.2}`.
* `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.measureReal_rangeIncrement_fin`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.hasLaw_rangeIncrement`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.identDistrib_rangeIncrement`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.iIndepFun_rangeIncrement_succ`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.iIndepFun_rangeIncrement`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.identDistrib_rangeIncrement_seq`,
  `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.identDistrib_invRange`:
  Lemma 2.1 (`\label{lem-2.1}`, `\eqref{2.1}`).
* `Papers.arxiv_2610_36790.IsOnceReinforcedWalk.measureReal_rangeIncrement_ge`:
  lower tail bound for `T_i` in terms of `ssrwExitTime i`.

## Source correspondence

* Section 2, Lemma 2.1, Equations `\eqref{2.1}` and
  `\eqref{2.2}` of `arXiv:2610.36790v1`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_36790

/-! ### 1. Boundary stay-exit cylinder recurrence -/

section CylinderExit

private def cylEvent {Ω : Type*} (X : ℕ → Ω → ℤ) {s : ℕ} (x : Fin (s + 1) → ℤ) : Set Ω :=
  {ω | ∀ j : Fin (s + 1), X j.1 ω = x j}

private def snocInt {s : ℕ} (x : Fin (s + 1) → ℤ) (y : ℤ) : Fin (s + 2) → ℤ :=
  Fin.snoc x y

private lemma measurableSet_cylEvent {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℤ}
    (hX : ∀ n : ℕ, Measurable (X n)) {s : ℕ} (x : Fin (s + 1) → ℤ) :
    MeasurableSet (cylEvent X x) := by
  have heq : cylEvent X x = ⋂ j : Fin (s + 1), X j.1 ⁻¹' {x j} := by ext ω; simp [cylEvent]
  exact heq ▸ MeasurableSet.iInter fun j ↦ hX j.1 (measurableSet_singleton (x j))

private lemma cylEvent_snoc {Ω : Type*} (X : ℕ → Ω → ℤ) {s : ℕ}
    (x : Fin (s + 1) → ℤ) (y : ℤ) :
    cylEvent X (snocInt x y) = cylEvent X x ∩ {ω | X (s + 1) ω = y} := by
  ext ω
  simp only [cylEvent, snocInt, Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.forall_fin_succ',
    Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]

private lemma sup'_snoc_eq {s : ℕ} (x : Fin (s + 1) → ℤ) {y : ℤ}
    (hy : y ≤ Finset.univ.sup' Finset.univ_nonempty x) :
    Finset.univ.sup' Finset.univ_nonempty (snocInt x y) =
      Finset.univ.sup' Finset.univ_nonempty x := by
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) (Finset.sup'_le _ _ fun j _ ↦ ?_)
  · induction j using Fin.lastCases with
    | last => rw [snocInt, Fin.snoc_last]; exact hy
    | cast j => rw [snocInt, Fin.snoc_castSucc]; exact Finset.le_sup' x (Finset.mem_univ j)
  · have hj : x j = snocInt x y j.castSucc := by simp [snocInt]
    rw [hj]; exact Finset.le_sup' (snocInt x y) (Finset.mem_univ j.castSucc)

private lemma inf'_snoc_eq {s : ℕ} (x : Fin (s + 1) → ℤ) {y : ℤ}
    (hy : Finset.univ.inf' Finset.univ_nonempty x ≤ y) :
    Finset.univ.inf' Finset.univ_nonempty (snocInt x y) =
      Finset.univ.inf' Finset.univ_nonempty x := by
  refine le_antisymm (Finset.le_inf' _ _ fun j _ ↦ ?_) (Finset.le_inf' _ _ fun j _ ↦ ?_)
  · have hj : x j = snocInt x y j.castSucc := by simp [snocInt]
    rw [hj]; exact Finset.inf'_le (snocInt x y) (Finset.mem_univ j.castSucc)
  · induction j using Fin.lastCases with
    | last => rw [snocInt, Fin.snoc_last]; exact hy
    | cast j => rw [snocInt, Fin.snoc_castSucc]; exact Finset.inf'_le x (Finset.mem_univ j)

private lemma measureReal_cylEvent_inter_step {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {s : ℕ} (x : Fin (s + 1) → ℤ) {B : Set Ω} (hB : MeasurableSet B) :
    P.real (cylEvent X x ∩ B) =
      P.real (cylEvent X (snocInt x (x (Fin.last s) + 1)) ∩ B) +
        P.real (cylEvent X (snocInt x (x (Fin.last s) - 1)) ∩ B) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let xs := x (Fin.last s)
  have hae : cylEvent X x ∩ B =ᵐ[P]
      (cylEvent X (snocInt x (xs + 1)) ∩ B) ∪ (cylEvent X (snocInt x (xs - 1)) ∩ B) := by
    filter_upwards [hX.ae_isNearestNeighborPath] with ω hnn
    simp only [cylEvent_snoc, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hxω, hBω⟩ ↦ ?_, ?_⟩
    · have hlast : X s ω = xs := hxω (Fin.last s)
      rcases hnn.step s with hup | hdn
      · exact Or.inl ⟨⟨hxω, hlast ▸ hup⟩, hBω⟩
      · exact Or.inr ⟨⟨hxω, hlast ▸ hdn⟩, hBω⟩
    · rintro (⟨⟨hxω, _⟩, hBω⟩ | ⟨⟨hxω, _⟩, hBω⟩) <;> exact ⟨hxω, hBω⟩
  have hdisj : Disjoint (cylEvent X (snocInt x (xs + 1)) ∩ B)
      (cylEvent X (snocInt x (xs - 1)) ∩ B) :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      rw [cylEvent_snoc] at h1 h2
      have hup : X (s + 1) ω = xs + 1 := h1.1.2
      have hdn : X (s + 1) ω = xs - 1 := h2.1.2
      omega
  rw [measureReal_congr hae,
    measureReal_union hdisj ((measurableSet_cylEvent hX.measurable_walk _).inter hB)]

private def exitAfter {Ω : Type*} (X : ℕ → Ω → ℤ) (s : ℕ) (m M : ℤ) : ℕ → Set Ω
  | 0 => ∅
  | t + 1 =>
    {ω | (∀ r : ℕ, 1 ≤ r → r < t + 1 → m ≤ X (s + r) ω ∧ X (s + r) ω ≤ M) ∧
      (X (s + (t + 1)) ω = m - 1 ∨ X (s + (t + 1)) ω = M + 1)}

private lemma measurableSet_exitAfter {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℤ}
    (hX : ∀ n : ℕ, Measurable (X n)) (s : ℕ) (m M : ℤ) (t : ℕ) :
    MeasurableSet (exitAfter X s m M t) := by
  rcases t with _ | t
  · exact MeasurableSet.empty
  · have heq : exitAfter X s m M (t + 1) =
        (⋂ r ∈ Finset.Ico 1 (t + 1), X (s + r) ⁻¹' Set.Icc m M) ∩
          (X (s + (t + 1)) ⁻¹' {m - 1} ∪ X (s + (t + 1)) ⁻¹' {M + 1}) := by
      ext ω
      simp only [exitAfter, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_Ico, Set.mem_preimage, Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff,
        and_imp]
    rw [heq]
    exact (Finset.measurableSet_biInter _ fun r _ ↦ hX (s + r) MeasurableSet.of_discrete).inter
      ((hX (s + (t + 1)) (measurableSet_singleton _)).union
        (hX (s + (t + 1)) (measurableSet_singleton _)))

private lemma pairwise_disjoint_exitAfter {Ω : Type*} (X : ℕ → Ω → ℤ) (s : ℕ) (m M : ℤ) :
    Pairwise (Function.onFun Disjoint (exitAfter X s m M)) := by
  have hlt : ∀ {t₁ t₂ : ℕ}, t₁ < t₂ → Disjoint (exitAfter X s m M t₁) (exitAfter X s m M t₂) := by
    intro t₁ t₂ h
    rcases t₁ with _ | t₁
    · simp [exitAfter]
    · rcases t₂ with _ | t₂
      · omega
      · refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
        have hstay := h2.1 (t₁ + 1) (by omega) h
        rcases h1.2 with hex | hex <;> omega
  intro t₁ t₂ hne
  rcases lt_trichotomy t₁ t₂ with h | rfl | h
  · exact hlt h
  · exact absurd rfl hne
  · exact (hlt h).symm

private lemma exitAfter_add_two {Ω : Type*} (X : ℕ → Ω → ℤ) (s : ℕ) (m M : ℤ) (t : ℕ) :
    exitAfter X s m M (t + 2) =
      {ω | m ≤ X (s + 1) ω ∧ X (s + 1) ω ≤ M} ∩ exitAfter X (s + 1) m M (t + 1) := by
  ext ω
  simp only [exitAfter, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨hstay, hex⟩
    refine ⟨hstay 1 le_rfl (by omega), fun r hr1 hrt ↦ ?_, ?_⟩
    · simpa [Nat.add_right_comm s 1 r, add_assoc] using hstay (r + 1) (by omega) (by omega)
    · simpa [add_assoc, add_comm 1 (t + 1)] using hex
  · rintro ⟨h1, hstay, hex⟩
    refine ⟨fun r hr1 hrt ↦ ?_, by simpa [add_assoc, add_comm 1 (t + 1)] using hex⟩
    rcases eq_or_lt_of_le hr1 with rfl | hr2
    · exact h1
    · have hr_eq : s + r = (s + 1) + (r - 1) := by omega
      rw [hr_eq]
      exact hstay (r - 1) (by omega) (by omega)

private lemma cylEvent_snoc_inter_exitAfter_one {Ω : Type*} (X : ℕ → Ω → ℤ) {s : ℕ}
    (x : Fin (s + 1) → ℤ) (y m M : ℤ) :
    cylEvent X (snocInt x y) ∩ exitAfter X s m M 1 =
      if y = m - 1 ∨ y = M + 1 then cylEvent X (snocInt x y) else ∅ := by
  ext ω
  rw [cylEvent_snoc]
  simp only [exitAfter, Set.mem_inter_iff, Set.mem_ofPred_eq]
  split_ifs with hy
  · refine ⟨fun ⟨h, _⟩ ↦ h, fun ⟨hxω, hyω⟩ ↦ ⟨⟨hxω, hyω⟩, fun r hr1 hr0 ↦ by omega, ?_⟩⟩
    rwa [hyω]
  · simp only [Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨_, hyω⟩ _ hex
    exact hy (hyω ▸ hex)

private lemma cylEvent_snoc_inter_stay {Ω : Type*} (X : ℕ → Ω → ℤ) {s : ℕ}
    (x : Fin (s + 1) → ℤ) (y m M : ℤ) (B : Set Ω) :
    cylEvent X (snocInt x y) ∩ ({ω | m ≤ X (s + 1) ω ∧ X (s + 1) ω ≤ M} ∩ B) =
      if m ≤ y ∧ y ≤ M then cylEvent X (snocInt x y) ∩ B else ∅ := by
  ext ω
  rw [cylEvent_snoc]
  split_ifs with hy
  · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, _, hB⟩ ↦ ⟨h1, hB⟩, fun ⟨⟨hxω, hyω⟩, hB⟩ ↦ ⟨⟨hxω, hyω⟩, hyω.symm ▸ hy, hB⟩⟩
  · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨_, hyω⟩ hstay _
    exact hy (hyω ▸ hstay)

private lemma measureReal_cylEvent_inter_exitAfter {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {i : ℕ} (hi : 1 ≤ i) {m M : ℤ} (hspan : M - m = (i : ℤ)) (t : ℕ) :
    ∀ {s : ℕ} (_ : 1 ≤ s) (x : Fin (s + 1) → ℤ) {z : ℕ} (_ : z ≤ i),
      Finset.univ.sup' Finset.univ_nonempty x = M →
      Finset.univ.inf' Finset.univ_nonempty x = m →
      x (Fin.last s) = m + (z : ℤ) →
      P.real (cylEvent X x ∩ exitAfter X s m M t) = qStay c i t z * P.real (cylEvent X x) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro s hs x z hz hM hm hlast
    have hc1 : 1 + c ≠ 0 := by linarith [hX.pos_param]
    have hup : P.real (cylEvent X (snocInt x (x (Fin.last s) + 1))) =
        orrwUpProb c x * P.real (cylEvent X x) := by
      rw [cylEvent_snoc]; exact hX.trans_up s hs x
    have hdn : P.real (cylEvent X (snocInt x (x (Fin.last s) - 1))) =
        (1 - orrwUpProb c x) * P.real (cylEvent X x) := by
      rw [cylEvent_snoc]; exact hX.trans_down s hs x
    rcases t with _ | _ | t
    · simp [exitAfter, qStay_zero]
    · rw [measureReal_cylEvent_inter_step hX x
        (measurableSet_exitAfter hX.measurable_walk s m M 1),
        cylEvent_snoc_inter_exitAfter_one, cylEvent_snoc_inter_exitAfter_one, qStay_one]
      by_cases hz0 : z = 0
      · subst hz0
        have hprob : orrwUpProb c x = c / (1 + c) := by
          rw [orrwUpProb_def]; dsimp only; rw [hM, hm]; split_ifs <;> try omega
          rfl
        split_ifs <;> try omega
        rw [measureReal_empty, zero_add, hdn, hprob]; field_simp; ring
      · by_cases hzi : z = i
        · have hprob : orrwUpProb c x = 1 / (1 + c) := by
            rw [orrwUpProb_def]; dsimp only; rw [hM, hm]; split_ifs <;> try omega
            rfl
          split_ifs <;> try omega
          rw [measureReal_empty, add_zero, hup, hprob]
        · split_ifs <;> try omega
          simp
    · rw [measureReal_cylEvent_inter_step hX x
        (measurableSet_exitAfter hX.measurable_walk s m M (t + 2)),
        exitAfter_add_two, cylEvent_snoc_inter_stay, cylEvent_snoc_inter_stay, qStay_add_two]
      by_cases hz0 : z = 0
      · subst hz0
        have hin : m ≤ x (Fin.last s) + 1 ∧ x (Fin.last s) + 1 ≤ M := by omega
        have hout : ¬ (m ≤ x (Fin.last s) - 1 ∧ x (Fin.last s) - 1 ≤ M) := by omega
        have hih := ih (t + 1) (by omega) (by omega : 1 ≤ s + 1)
          (snocInt x (x (Fin.last s) + 1)) hi
          ((sup'_snoc_eq x (hM.symm ▸ hin.2)).trans hM)
          ((inf'_snoc_eq x (hm.symm ▸ hin.1)).trans hm)
          (by simp only [snocInt, Fin.snoc_last]; omega)
        have hprob : orrwUpProb c x = c / (1 + c) := by
          rw [orrwUpProb_def]; dsimp only; rw [hM, hm]; split_ifs <;> try omega
          rfl
        simp only [hin, hout, and_self, ↓reduceIte, measureReal_empty, add_zero]
        rw [hih, hup, hprob]; ring
      · by_cases hzi : z = i
        · have hout : ¬ (m ≤ x (Fin.last s) + 1 ∧ x (Fin.last s) + 1 ≤ M) := by omega
          have hin : m ≤ x (Fin.last s) - 1 ∧ x (Fin.last s) - 1 ≤ M := by omega
          have hih := ih (t + 1) (by omega) (by omega : 1 ≤ s + 1)
            (snocInt x (x (Fin.last s) - 1)) (by omega : i - 1 ≤ i)
            ((sup'_snoc_eq x (hM.symm ▸ hin.2)).trans hM)
            ((inf'_snoc_eq x (hm.symm ▸ hin.1)).trans hm)
            (by simp only [snocInt, Fin.snoc_last]; omega)
          have hprob : orrwUpProb c x = 1 / (1 + c) := by
            rw [orrwUpProb_def]; dsimp only; rw [hM, hm]; split_ifs <;> try omega
            rfl
          simp only [hout, hin, and_self, hzi, show i ≠ 0 by omega, ↓reduceIte,
            measureReal_empty, zero_add]
          rw [hih, hdn, hprob]; field_simp; ring
        · have hin₁ : m ≤ x (Fin.last s) + 1 ∧ x (Fin.last s) + 1 ≤ M := by omega
          have hin₂ : m ≤ x (Fin.last s) - 1 ∧ x (Fin.last s) - 1 ≤ M := by omega
          have hih₁ := ih (t + 1) (by omega) (by omega : 1 ≤ s + 1)
            (snocInt x (x (Fin.last s) + 1)) (by omega : z + 1 ≤ i)
            ((sup'_snoc_eq x (hM.symm ▸ hin₁.2)).trans hM)
            ((inf'_snoc_eq x (hm.symm ▸ hin₁.1)).trans hm)
            (by simp only [snocInt, Fin.snoc_last]; omega)
          have hih₂ := ih (t + 1) (by omega) (by omega : 1 ≤ s + 1)
            (snocInt x (x (Fin.last s) - 1)) (by omega : z - 1 ≤ i)
            ((sup'_snoc_eq x (hM.symm ▸ hin₂.2)).trans hM)
            ((inf'_snoc_eq x (hm.symm ▸ hin₂.1)).trans hm)
            (by simp only [snocInt, Fin.snoc_last]; omega)
          have hprob : orrwUpProb c x = 1 / 2 := by
            rw [orrwUpProb_def]; dsimp only; rw [hM, hm]; split_ifs <;> try omega
            rfl
          simp only [hin₁, hin₂, and_self, hz0, hzi, ↓reduceIte]
          rw [hih₁, hih₂, hup, hdn, hprob]; ring

private lemma measureReal_cylEvent_inter_exitAfter_boundary {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {i s : ℕ} (hi : 1 ≤ i) (hs : 1 ≤ s) (x : Fin (s + 1) → ℤ) (t : ℕ)
    (hspan : Finset.univ.sup' Finset.univ_nonempty x -
      Finset.univ.inf' Finset.univ_nonempty x = (i : ℤ))
    (hbdy : x (Fin.last s) = Finset.univ.sup' Finset.univ_nonempty x ∨
      x (Fin.last s) = Finset.univ.inf' Finset.univ_nonempty x) :
    P.real (cylEvent X x ∩ exitAfter X s
        (Finset.univ.inf' Finset.univ_nonempty x)
        (Finset.univ.sup' Finset.univ_nonempty x) t) =
      qStay c i t 0 * P.real (cylEvent X x) := by
  rcases hbdy with hM | hm
  · rw [measureReal_cylEvent_inter_exitAfter hX hi hspan t hs x (z := i) le_rfl rfl rfl
        (by omega),
      qStay_symm c hi t i le_rfl, Nat.sub_self]
  · exact measureReal_cylEvent_inter_exitAfter hX hi hspan t hs x (z := 0) (Nat.zero_le i) rfl rfl
      (by omega)

end CylinderExit

/-! ### 2. Normalization of `qStay` and almost-sure finiteness of `S_k` -/

section FinitenessAndSum

private lemma tsum_measure_excursionRep_eq_one (c : ℝ) (i : ℕ) :
    ∑' t : ℕ, (orrwExcursionMeasure c) {ξ | excursionRep i ξ = t} = 1 := by
  have hdisj : Pairwise (Function.onFun Disjoint fun t : ℕ ↦ {ξ | excursionRep i ξ = t}) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hmeas : ∀ t : ℕ, MeasurableSet {ξ | excursionRep i ξ = t} := fun t ↦
    measurable_excursionRep i (measurableSet_singleton t)
  rw [← measure_iUnion hdisj hmeas, show (⋃ t : ℕ, {ξ | excursionRep i ξ = t}) = Set.univ
    by ext ξ; simp, measure_univ]

/-- Summability over `t : ℕ` of the boundary exit probabilities `qStay c i t 0`. -/
theorem summable_qStay_zero {c : ℝ} (hc : 0 < c) {i : ℕ} (hi : 1 ≤ i) :
    Summable (fun t : ℕ ↦ qStay c i t 0) :=
  (ENNReal.summable_toReal
    (by rw [tsum_measure_excursionRep_eq_one c i]; exact ENNReal.one_ne_top)).congr
    fun t ↦ real_excursionRep_eq_qStay hc hi t

/-- The boundary exit probabilities `qStay c i t 0` sum to `1` over `t : ℕ`. -/
theorem tsum_qStay_zero {c : ℝ} (hc : 0 < c) {i : ℕ} (hi : 1 ≤ i) :
    ∑' t : ℕ, qStay c i t 0 = 1 := by
  calc ∑' t : ℕ, qStay c i t 0
      = ∑' t : ℕ, ((orrwExcursionMeasure c) {ξ | excursionRep i ξ = t}).toReal :=
        tsum_congr fun t ↦ (real_excursionRep_eq_qStay hc hi t).symm
    _ = (∑' t : ℕ, (orrwExcursionMeasure c) {ξ | excursionRep i ξ = t}).toReal :=
        (ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _).symm
    _ = 1 := by rw [tsum_measure_excursionRep_eq_one, ENNReal.toReal_one]

private def extPath {s : ℕ} (x : Fin (s + 1) → ℤ) (n : ℕ) : ℤ :=
  if hn : n < s + 1 then x ⟨n, hn⟩ else x (Fin.last s)

private lemma path_congr_le {x₁ x₂ : ℕ → ℤ} {n : ℕ} (h : ∀ j ≤ n, x₁ j = x₂ j) :
    pathMax x₁ n = pathMax x₂ n ∧
      pathMin x₁ n = pathMin x₂ n ∧
      pathRange x₁ n = pathRange x₂ n := by
  have hM : pathMax x₁ n = pathMax x₂ n := by
    rw [pathMax_def, pathMax_def]
    exact Finset.sup'_congr Finset.nonempty_range_add_one rfl fun j hj ↦
      h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hm : pathMin x₁ n = pathMin x₂ n := by
    rw [pathMin_def, pathMin_def]
    exact Finset.inf'_congr Finset.nonempty_range_add_one rfl fun j hj ↦
      h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  exact ⟨hM, hm, by rw [pathRange_def, pathRange_def, hM, hm]⟩

private lemma sup'_eq_pathMax_extPath {s : ℕ} (x : Fin (s + 1) → ℤ) :
    Finset.univ.sup' Finset.univ_nonempty x = pathMax (extPath x) s := by
  rw [pathMax_def]
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) (Finset.sup'_le _ _ fun j hj ↦ ?_)
  · have hj : extPath x j.1 = x j := by simp [extPath, j.2]
    exact hj ▸ Finset.le_sup' (extPath x) (Finset.mem_range.mpr j.2)
  · have hlt : j < s + 1 := Finset.mem_range.mp hj
    have hj' : extPath x j = x ⟨j, hlt⟩ := by simp [extPath, hlt]
    exact hj' ▸ Finset.le_sup' x (Finset.mem_univ _)

private lemma inf'_eq_pathMin_extPath {s : ℕ} (x : Fin (s + 1) → ℤ) :
    Finset.univ.inf' Finset.univ_nonempty x = pathMin (extPath x) s := by
  rw [pathMin_def]
  refine le_antisymm (Finset.le_inf' _ _ fun j hj ↦ ?_) (Finset.le_inf' _ _ fun j _ ↦ ?_)
  · have hlt : j < s + 1 := Finset.mem_range.mp hj
    have hj' : extPath x j = x ⟨j, hlt⟩ := by simp [extPath, hlt]
    exact hj' ▸ Finset.inf'_le x (Finset.mem_univ _)
  · have hj : extPath x j.1 = x j := by simp [extPath, j.2]
    exact hj ▸ Finset.inf'_le (extPath x) (Finset.mem_range.mpr j.2)

private lemma cylEvent_range_eq {Ω : Type*} {X : ℕ → Ω → ℤ} {s : ℕ} {x : Fin (s + 1) → ℤ}
    {ω : Ω} (hω : ω ∈ cylEvent X x) {n : ℕ} (hn : n ≤ s) :
    runningMax X n ω = pathMax (extPath x) n ∧
      runningMin X n ω = pathMin (extPath x) n ∧
      rangeWalk X n ω = pathRange (extPath x) n := by
  rw [runningMax_def, runningMin_def, rangeWalk_def]
  refine path_congr_le fun j hj ↦ ?_
  have hlt : j < s + 1 := by omega
  simp only [extPath, hlt, ↓reduceDIte]
  exact hω ⟨j, hlt⟩

private lemma path_stay_extrema {y : ℕ → ℤ} {s u : ℕ}
    (hstay : ∀ r : ℕ, 1 ≤ r → r ≤ u → pathMin y s ≤ y (s + r) ∧ y (s + r) ≤ pathMax y s) :
    pathMax y (s + u) = pathMax y s ∧
      pathMin y (s + u) = pathMin y s ∧
      pathRange y (s + u) = pathRange y s := by
  induction u with
  | zero => simp
  | succ u ih =>
    rcases ih fun r hr1 hru ↦ hstay r hr1 (by omega) with ⟨hM, hm, _⟩
    rcases hstay (u + 1) (by omega) le_rfl with ⟨hlo, hhi⟩
    have hM' : pathMax y (s + (u + 1)) = pathMax y s := by
      rw [← add_assoc, pathMax_succ, hM, max_eq_left (by rwa [add_assoc])]
    have hm' : pathMin y (s + (u + 1)) = pathMin y s := by
      rw [← add_assoc, pathMin_succ, hm, min_eq_left (by rwa [add_assoc])]
    exact ⟨hM', hm', by rw [pathRange_def, pathRange_def, hM', hm']⟩

private lemma nat_sInf_eq_of_mem_of_lt {S : Set ℕ} {m : ℕ} (hm : m ∈ S)
    (hmin : ∀ j < m, j ∉ S) : sInf S = m := by
  refine le_antisymm (Nat.sInf_le hm) (le_csInf ⟨m, hm⟩ fun j hj ↦ ?_)
  by_contra hlt; push Not at hlt; exact hmin j hlt hj

private lemma exitAfter_iff_rangeIncrement {Ω : Type*} {X : ℕ → Ω → ℤ} {ω : Ω}
    (hnn : IsNearestNeighborPath (fun n ↦ X n ω)) {i s : ℕ} (_hi : 1 ≤ i)
    (hs : invRange X i ω = s) (hrange : rangeWalk X s ω = i) (t : ℕ) :
    ω ∈ exitAfter X s (runningMin X s ω) (runningMax X s ω) t ↔
      (∃ n : ℕ, rangeWalk X n ω = i + 1) ∧ rangeIncrement X i ω = t := by
  simp only [runningMin_def, runningMax_def, rangeWalk_def, rangeIncrement_def, invRange_def]
    at hs hrange ⊢
  let y : ℕ → ℤ := fun n ↦ X n ω
  change pathInvRange y i = s at hs
  change pathRange y s = i at hrange
  change ω ∈ exitAfter X s (pathMin y s) (pathMax y s) t ↔
    (∃ n : ℕ, pathRange y n = i + 1) ∧ pathInvRange y (i + 1) - pathInvRange y i = t
  have hspan : pathMax y s - pathMin y s = (i : ℤ) := by
    have h := (coe_pathRange y s).symm; rwa [hrange] at h
  constructor
  · intro hexit
    rcases t with _ | t
    · cases hexit
    · rcases hexit with ⟨hstay, hex⟩
      rcases path_stay_extrema (y := y) (s := s) (u := t)
          (fun r hr1 hrt ↦ hstay r hr1 (by omega)) with ⟨hMt, hmt, _⟩
      have hhit : pathRange y (s + (t + 1)) = i + 1 := by
        rw [← add_assoc, pathRange_def, pathMax_succ, pathMin_succ, hMt, hmt]
        rcases hex with hdn | hup
        · change y (s + (t + 1)) = pathMin y s - 1 at hdn
          rw [← add_assoc] at hdn
          rw [hdn, max_eq_left (by omega), min_eq_right (by omega)]; omega
        · change y (s + (t + 1)) = pathMax y s + 1 at hup
          rw [← add_assoc] at hup
          rw [hup, max_eq_right (by omega), min_eq_left (by omega)]; omega
      have hbefore : ∀ n < s + (t + 1), pathRange y n ≠ i + 1 := fun n hn ↦ by
        by_cases hns : n ≤ s
        · have hle : pathRange y n ≤ i := hrange ▸ monotone_pathRange y hns
          omega
        · obtain ⟨r, rfl⟩ : ∃ r, n = s + r := ⟨n - s, by omega⟩
          have hr_stay := (path_stay_extrema (y := y) (s := s) (u := r)
            (fun u hu1 hur ↦ hstay u hu1 (by omega))).2.2
          rw [hr_stay, hrange]; omega
      have hinv_succ : pathInvRange y (i + 1) = s + (t + 1) := by
        rw [pathInvRange_def]; exact nat_sInf_eq_of_mem_of_lt hhit hbefore
      exact ⟨⟨s + (t + 1), hhit⟩, by rw [hinv_succ, hs]; omega⟩
  · rintro ⟨hwit, hinc⟩
    let s' := pathInvRange y (i + 1)
    have hs'_range : pathRange y s' = i + 1 := hnn.pathRange_pathInvRange hwit
    have hlt_ss' : s < s' := by
      by_contra hle; push Not at hle
      have hmono : pathRange y s' ≤ pathRange y s := monotone_pathRange y hle
      omega
    have ht_eq : t = s' - s := by rw [← hinc, hs]
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : t ≠ 0)
    have hs'_eq : s' = s + (u + 1) := by omega
    rw [hu]
    have hstay : ∀ r : ℕ, 1 ≤ r → r < u + 1 →
        pathMin y s ≤ y (s + r) ∧ y (s + r) ≤ pathMax y s := by
      intro r hr1 hru
      have hlt_range : pathRange y (s + r) < i + 1 := by
        by_contra hge; push Not at hge
        have hle : s' ≤ s + r := (hnn.pathInvRange_le_iff hwit).mpr hge
        omega
      have hM_le : pathMax y s ≤ pathMax y (s + r) := monotone_pathMax y (by omega)
      have hm_ge : pathMin y (s + r) ≤ pathMin y s := antitone_pathMin y (by omega)
      have hysr_le : y (s + r) ≤ pathMax y (s + r) := le_pathMax le_rfl
      have hmin_ysr : pathMin y (s + r) ≤ y (s + r) := pathMin_le le_rfl
      have hcr := coe_pathRange y (s + r)
      omega
    refine ⟨hstay, ?_⟩
    rcases path_stay_extrema (y := y) (s := s) (u := u)
        (fun r hr1 hru ↦ hstay r hr1 (by omega)) with ⟨hMu, hmu, _⟩
    have hy_su : pathMin y s ≤ y (s + u) ∧ y (s + u) ≤ pathMax y s := by
      rw [← hMu, ← hmu]; exact ⟨pathMin_le le_rfl, le_pathMax le_rfl⟩
    have hstep : y (s + u + 1) = y (s + u) + 1 ∨ y (s + u + 1) = y (s + u) - 1 :=
      hnn.step (s + u)
    have hcr' : (pathRange y (s + (u + 1)) : ℤ) = (i + 1 : ℕ) := by rw [← hs'_eq, hs'_range]
    rw [coe_pathRange, ← add_assoc, pathMax_succ, pathMin_succ, hMu, hmu] at hcr'
    change y (s + (u + 1)) = pathMin y s - 1 ∨ y (s + (u + 1)) = pathMax y s + 1
    rw [← add_assoc]
    rcases hstep with hup | hdn
    · right
      rw [hup] at hcr' ⊢
      by_cases hM_eq : y (s + u) = pathMax y s
      · omega
      · rw [max_eq_left (by omega), min_eq_left (by omega)] at hcr'; omega
    · left
      rw [hdn] at hcr' ⊢
      by_cases hm_eq : y (s + u) = pathMin y s
      · omega
      · rw [max_eq_left (by omega), min_eq_left (by omega)] at hcr'; omega

private lemma measureReal_iUnion_disjoint {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] {E : ι → Set Ω}
    (hdisj : Pairwise (Function.onFun Disjoint E)) (hmeas : ∀ a, MeasurableSet (E a)) :
    P.real (⋃ a, E a) = ∑' a, P.real (E a) := by
  rw [Measure.real, measure_iUnion hdisj hmeas,
    ENNReal.tsum_toReal_eq fun a ↦ measure_ne_top P (E a)]
  rfl

private lemma measureReal_inter_eq_mul_of_ae_iUnion {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] (P : Measure Ω) [IsProbabilityMeasure P] {A B : Set Ω} {E : ι → Set Ω}
    {q : ℝ} (hB : MeasurableSet B) (hE_meas : ∀ p, MeasurableSet (E p))
    (hE_disj : Pairwise (Function.onFun Disjoint E)) (hae_A : A =ᵐ[P] ⋃ p, E p)
    (hterm : ∀ p, P.real (E p ∩ B) = q * P.real (E p)) :
    P.real (A ∩ B) = q * P.real A := by
  have hae_AB : A ∩ B =ᵐ[P] ⋃ p, E p ∩ B := by
    filter_upwards [hae_A] with ω hω
    simp only [Set.mem_inter_iff, Set.mem_iUnion] at hω ⊢
    exact ⟨fun ⟨hA, hBω⟩ ↦ let ⟨p, hp⟩ := hω.mp hA; ⟨p, hp, hBω⟩,
      fun ⟨p, hp, hBω⟩ ↦ ⟨hω.mpr ⟨p, hp⟩, hBω⟩⟩
  have hdisj_EB : Pairwise (Function.onFun Disjoint fun p ↦ E p ∩ B) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp (hE_disj hne) h1.1 h2.1
  calc P.real (A ∩ B)
      = ∑' p, P.real (E p ∩ B) := by
        rw [measureReal_congr hae_AB,
          measureReal_iUnion_disjoint P hdisj_EB fun p ↦ (hE_meas p).inter hB]
    _ = q * ∑' p, P.real (E p) := by rw [tsum_congr hterm, tsum_mul_left]
    _ = q * P.real A := by
        rw [← measureReal_iUnion_disjoint P hE_disj hE_meas, ← measureReal_congr hae_A]

private def IsFirstRangePrefix (i s : ℕ) (x : Fin (s + 1) → ℤ) : Prop :=
  pathRange (extPath x) s = i ∧
    (∀ n < s, pathRange (extPath x) n ≠ i) ∧
    (x (Fin.last s) = pathMax (extPath x) s ∨ x (Fin.last s) = pathMin (extPath x) s)

private lemma mem_isFirstRangePrefix_of_walk {Ω : Type*} {X : ℕ → Ω → ℤ} {ω : Ω}
    (hnn : IsNearestNeighborPath (fun n ↦ X n ω)) {i : ℕ} (hi : 1 ≤ i)
    (hwit : ∃ n : ℕ, rangeWalk X n ω = i) :
    let s := invRange X i ω
    1 ≤ s ∧ IsFirstRangePrefix i s (fun j : Fin (s + 1) ↦ X j.1 ω) := by
  intro s
  have hwit' : ∃ n : ℕ, pathRange (fun k ↦ X k ω) n = i := by
    simpa only [rangeWalk_def] using hwit
  have hs_eq : s = pathInvRange (fun k ↦ X k ω) i := invRange_def X i ω
  have hs1 : 1 ≤ s := hs_eq ▸ hi.trans (hnn.le_pathInvRange hwit')
  let x : Fin (s + 1) → ℤ := fun j ↦ X j.1 ω
  have hω : ω ∈ cylEvent X x := fun _ ↦ rfl
  rcases cylEvent_range_eq hω le_rfl with ⟨hM, hm, hr⟩
  refine ⟨hs1, ?_, ?_, ?_⟩
  · rw [← hr, rangeWalk_def, hs_eq]; exact hnn.pathRange_pathInvRange hwit'
  · intro n hn
    rw [← (cylEvent_range_eq hω hn.le).2.2, rangeWalk_def]
    intro h
    have hle : s ≤ n := by rw [hs_eq, pathInvRange_def]; exact Nat.sInf_le h
    omega
  · rcases hnn.at_boundary_of_pathInvRange hi hwit' with hmax | hmin
    · left; rw [← hM, runningMax_def]; simpa [x, ← hs_eq] using hmax
    · right; rw [← hm, runningMin_def]; simpa [x, ← hs_eq] using hmin

private lemma invRange_eq_of_isFirstRangePrefix {Ω : Type*} {X : ℕ → Ω → ℤ} {i s : ℕ}
    {x : Fin (s + 1) → ℤ} (hx : IsFirstRangePrefix i s x) {ω : Ω} (hω : ω ∈ cylEvent X x) :
    invRange X i ω = s ∧ rangeWalk X s ω = i := by
  have hrs : rangeWalk X s ω = i := (cylEvent_range_eq hω le_rfl).2.2.trans hx.1
  refine ⟨?_, hrs⟩
  rw [invRange_def, pathInvRange_def]
  refine nat_sInf_eq_of_mem_of_lt
      (by simp only [Set.mem_ofPred_eq, ← rangeWalk_def]; exact hrs) fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, ← rangeWalk_def, (cylEvent_range_eq hω hn.le).2.2]
  exact hx.2.1 n hn

/-- Almost surely, the range `rangeWalk X` of a once-reinforced random walk attains every level
`k : ℕ`. -/
theorem IsOnceReinforcedWalk.ae_forall_exists_rangeWalk {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ n : ℕ, rangeWalk X n ω = k := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [ae_all_iff]
  intro k
  induction k with
  | zero => exact Filter.Eventually.of_forall fun ω ↦ ⟨0, rangeWalk_zero X ω⟩
  | succ i ih =>
    rcases eq_or_ne i 0 with rfl | hi0
    · filter_upwards [hX.ae_isNearestNeighborPath] with ω hnn
      exact ⟨1, (rangeWalk_def X 1 ω).trans hnn.pathRange_one⟩
    · have hi : 1 ≤ i := Nat.pos_of_ne_zero hi0
      have hcyl_null : ∀ (s : ℕ) (_ : 1 ≤ s) (x : Fin (s + 1) → ℤ),
          IsFirstRangePrefix i s x →
          P ((cylEvent X x ∩ {ω | IsNearestNeighborPath (fun n ↦ X n ω)}) ∩
            {ω | ¬ ∃ n : ℕ, rangeWalk X n ω = i + 1}) = 0 := by
        intro s hs x hx
        let M := Finset.univ.sup' Finset.univ_nonempty x
        let m := Finset.univ.inf' Finset.univ_nonempty x
        let U := ⋃ t : ℕ, exitAfter X s m M t
        have hM_eq : M = pathMax (extPath x) s := sup'_eq_pathMax_extPath x
        have hm_eq : m = pathMin (extPath x) s := inf'_eq_pathMin_extPath x
        have hspan : M - m = (i : ℤ) := by rw [hM_eq, hm_eq, ← coe_pathRange, hx.1]
        have hbdy : x (Fin.last s) = M ∨ x (Fin.last s) = m := by rw [hM_eq, hm_eq]; exact hx.2.2
        have hU_meas : MeasurableSet U :=
          MeasurableSet.iUnion fun t ↦ measurableSet_exitAfter hX.measurable_walk s m M t
        have hcyl_meas : MeasurableSet (cylEvent X x) :=
          measurableSet_cylEvent hX.measurable_walk x
        have hdisj : Pairwise (Function.onFun Disjoint
            fun t : ℕ ↦ cylEvent X x ∩ exitAfter X s m M t) :=
          fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
            Set.disjoint_left.mp (pairwise_disjoint_exitAfter X s m M hne) h1.2 h2.2
        have hreal_eq : P.real (cylEvent X x ∩ U) = P.real (cylEvent X x) := by
          rw [Set.inter_iUnion, measureReal_iUnion_disjoint P hdisj
            (fun t ↦ hcyl_meas.inter (measurableSet_exitAfter hX.measurable_walk s m M t)),
            tsum_congr fun t ↦
              measureReal_cylEvent_inter_exitAfter_boundary hX hi hs x t hspan hbdy,
            tsum_mul_right, tsum_qStay_zero hX.pos_param hi, one_mul]
        have hdiff_null : P (cylEvent X x \ U) = 0 := by
          have hsub_real : P.real (cylEvent X x \ U) = 0 := by
            have heq_diff : cylEvent X x \ U = cylEvent X x \ (cylEvent X x ∩ U) := by
              ext ω; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
            rw [heq_diff, measureReal_sdiff Set.inter_subset_left (hcyl_meas.inter hU_meas),
              hreal_eq, sub_self]
          exact (ENNReal.toReal_eq_zero_iff _).mp hsub_real |>.resolve_right (measure_ne_top P _)
        refine measure_mono_null (t := cylEvent X x \ U) ?_ hdiff_null
        rintro ω ⟨⟨hωx, hnn⟩, hnowit⟩
        refine ⟨hωx, fun hωU ↦ hnowit ?_⟩
        rcases Set.mem_iUnion.mp hωU with ⟨t, ht⟩
        rcases invRange_eq_of_isFirstRangePrefix hx hωx with ⟨hinv, hrs⟩
        rcases cylEvent_range_eq hωx le_rfl with ⟨hMω, hmω, _⟩
        rw [← hM_eq] at hMω; rw [← hm_eq] at hmω
        rw [← hMω, ← hmω] at ht
        exact ((exitAfter_iff_rangeIncrement hnn hi hinv hrs t).mp ht).1
      rw [ae_iff]
      let G := {ω | IsNearestNeighborPath (fun n ↦ X n ω) ∧ ∃ n : ℕ, rangeWalk X n ω = i}
      refine measure_mono_null (t := Gᶜ ∪ ⋃ (s : {s : ℕ // 1 ≤ s})
          (x : {x : Fin (s.1 + 1) → ℤ // IsFirstRangePrefix i s.1 x}),
          (cylEvent X x.1 ∩ {ω | IsNearestNeighborPath (fun n ↦ X n ω)}) ∩
            {ω | ¬ ∃ n : ℕ, rangeWalk X n ω = i + 1}) ?_
        (measure_union_null (ae_iff.mp (hX.ae_isNearestNeighborPath.and ih))
          (measure_iUnion_null fun s ↦ measure_iUnion_null fun x ↦ hcyl_null s.1 s.2 x.1 x.2))
      intro ω hω
      by_cases hG : ω ∈ G
      · right
        rcases mem_isFirstRangePrefix_of_walk hG.1 hi hG.2 with ⟨hs1, hpref⟩
        exact Set.mem_iUnion.mpr ⟨⟨invRange X i ω, hs1⟩,
          Set.mem_iUnion.mpr ⟨⟨fun j ↦ X j.1 ω, hpref⟩, ⟨fun _ ↦ rfl, hG.1⟩, hω⟩⟩
      · exact Or.inl hG

/-- Almost surely, the inverse range at `0` equals `0`. -/
theorem IsOnceReinforcedWalk.ae_invRange_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (_hX : IsOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, invRange X 0 ω = 0 :=
  Filter.Eventually.of_forall fun ω ↦ by
    rw [invRange_def, pathInvRange_def]
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le (pathRange_zero _))

/-- Almost surely, the inverse range at `1` equals `1`. -/
theorem IsOnceReinforcedWalk.ae_invRange_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, invRange X 1 ω = 1 := by
  filter_upwards [hX.ae_isNearestNeighborPath] with ω hnn
  rw [invRange_def, pathInvRange_def]
  refine nat_sInf_eq_of_mem_of_lt hnn.pathRange_one fun j hj ↦ ?_
  obtain rfl : j = 0 := by omega
  simp

/-- Almost surely, every inverse range increment is at least `1`. -/
theorem IsOnceReinforcedWalk.ae_one_le_rangeIncrement {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, ∀ i : ℕ, 1 ≤ rangeIncrement X i ω := by
  filter_upwards [hX.ae_forall_exists_rangeWalk] with ω hwit i
  have hw1 : ∃ n, pathRange (fun k ↦ X k ω) n = i := by simpa only [rangeWalk_def] using hwit i
  have hw2 : ∃ n, pathRange (fun k ↦ X k ω) n = i + 1 := by
    simpa only [rangeWalk_def] using hwit (i + 1)
  have h1 : pathRange (fun k ↦ X k ω) (invRange X i ω) = i := by
    rw [invRange_def, pathInvRange_def]
    exact Nat.sInf_mem (s := {n | pathRange (fun k ↦ X k ω) n = i}) hw1
  have h2 : pathRange (fun k ↦ X k ω) (invRange X (i + 1) ω) = i + 1 := by
    rw [invRange_def, pathInvRange_def]
    exact Nat.sInf_mem (s := {n | pathRange (fun k ↦ X k ω) n = i + 1}) hw2
  have hlt : invRange X i ω < invRange X (i + 1) ω := by
    by_contra hle; push Not at hle
    have hmono := monotone_pathRange (fun k ↦ X k ω) hle
    omega
  rw [rangeIncrement_def]; omega

/-- Almost surely, the inverse range decomposes as `S_k = 1 + ∑_{1 ≤ i < k} T_i` for all
`k ≥ 1`. -/
theorem IsOnceReinforcedWalk.ae_invRange_eq_one_add_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X) :
    ∀ᵐ ω ∂P, ∀ k ≥ 1, invRange X k ω = 1 + ∑ i ∈ Finset.Ico 1 k, rangeIncrement X i ω := by
  filter_upwards [hX.ae_invRange_one, hX.ae_one_le_rangeIncrement] with ω h1 hpos k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), ← add_assoc, ← ih (by omega)]
    have hge := hpos (m + 1)
    rw [rangeIncrement_def] at hge ⊢; omega

end FinitenessAndSum

/-! ### 3. Joint distribution, mutual independence, and excursion law -/

section JointLawAndIndependence

private lemma measureReal_rangeIncrement_eq_qStay {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {i : ℕ} (hi : 1 ≤ i) (t : ℕ) :
    P.real {ω | rangeIncrement X i ω = t} = qStay c i t 0 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Idx := Σ s : {s : ℕ // 1 ≤ s}, {x : Fin (s.1 + 1) → ℤ // IsFirstRangePrefix i s.1 x}
  let E : Idx → Set Ω := fun p ↦ cylEvent X p.2.1
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    rintro ⟨⟨s₁, hs₁⟩, ⟨x₁, hx₁⟩⟩ ⟨⟨s₂, hs₂⟩, ⟨x₂, hx₂⟩⟩ hne
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ hne ?_
    have hs_eq : s₁ = s₂ := (invRange_eq_of_isFirstRangePrefix hx₁ h1).1.symm.trans
      (invRange_eq_of_isFirstRangePrefix hx₂ h2).1
    subst hs_eq
    have hx_eq : x₁ = x₂ := funext fun j ↦ (h1 j).symm.trans (h2 j)
    subst hx_eq; rfl
  have hae_univ : (Set.univ : Set Ω) =ᵐ[P] ⋃ p : Idx, E p := by
    filter_upwards [hX.ae_isNearestNeighborPath, hX.ae_forall_exists_rangeWalk] with ω hnn hwit
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    rcases mem_isFirstRangePrefix_of_walk hnn hi (hwit i) with ⟨hs1, hpref⟩
    exact ⟨⟨⟨invRange X i ω, hs1⟩, ⟨fun j ↦ X j.1 ω, hpref⟩⟩, fun _ ↦ rfl⟩
  let B : Set Ω := {ω | rangeIncrement X i ω = t}
  have hterm : ∀ p : Idx, P.real (E p ∩ B) = qStay c i t 0 * P.real (E p) := by
    rintro ⟨⟨s, hs⟩, ⟨x, hx⟩⟩
    let M := Finset.univ.sup' Finset.univ_nonempty x
    let m := Finset.univ.inf' Finset.univ_nonempty x
    have hM_eq : M = pathMax (extPath x) s := sup'_eq_pathMax_extPath x
    have hm_eq : m = pathMin (extPath x) s := inf'_eq_pathMin_extPath x
    have hcongr : cylEvent X x ∩ B =ᵐ[P] cylEvent X x ∩ exitAfter X s m M t := by
      filter_upwards [hX.ae_isNearestNeighborPath, hX.ae_forall_exists_rangeWalk] with ω hnn hwit
      simp only [Set.mem_inter_iff]
      refine and_congr_right fun hωx ↦ ?_
      rcases invRange_eq_of_isFirstRangePrefix hx hωx with ⟨hinv, hrs⟩
      rcases cylEvent_range_eq hωx le_rfl with ⟨hMω, hmω, _⟩
      have hiff := exitAfter_iff_rangeIncrement hnn hi hinv hrs t
      rw [hMω, hmω, ← hM_eq, ← hm_eq] at hiff
      exact ⟨fun hinc ↦ hiff.mpr ⟨hwit (i + 1), hinc⟩, fun hex ↦ (hiff.mp hex).2⟩
    rw [measureReal_congr hcongr]
    exact measureReal_cylEvent_inter_exitAfter_boundary hX hi hs x t
      (by rw [sup'_eq_pathMax_extPath x, inf'_eq_pathMin_extPath x, ← coe_pathRange, hx.1])
      (by rw [sup'_eq_pathMax_extPath x, inf'_eq_pathMin_extPath x]; exact hx.2.2)
  have h := measureReal_inter_eq_mul_of_ae_iUnion P (A := Set.univ) (B := B) (E := E)
    (measurable_rangeIncrement hX.measurable_walk i (measurableSet_singleton t))
    (fun p : Idx ↦ measurableSet_cylEvent hX.measurable_walk p.2.1) hE_disj hae_univ hterm
  simpa [B] using h

private lemma map_rangeIncrement_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {i : ℕ} (hi : 1 ≤ i) :
    P.map (rangeIncrement X i) = (orrwExcursionMeasure c).map (excursionRep i) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine Measure.ext_of_singleton fun t ↦ ?_
  rw [Measure.map_apply (measurable_rangeIncrement hX.measurable_walk i)
      (measurableSet_singleton t),
    Measure.map_apply (measurable_excursionRep i) (measurableSet_singleton t),
    ← ENNReal.ofReal_toReal (measure_ne_top P _),
    ← ENNReal.ofReal_toReal (measure_ne_top (orrwExcursionMeasure c) _)]
  refine congrArg ENNReal.ofReal ?_
  change P.real {ω | rangeIncrement X i ω = t} =
    (orrwExcursionMeasure c).real {ξ | excursionRep i ξ = t}
  rw [measureReal_rangeIncrement_eq_qStay hX hi t,
    real_excursionRep_eq_qStay hX.pos_param hi t]

/-- Each inverse range increment `rangeIncrement X i` (`i ≥ 1`) has the law of `excursionRep i`
under `orrwExcursionMeasure c`. -/
theorem IsOnceReinforcedWalk.hasLaw_rangeIncrement {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {i : ℕ} (hi : 1 ≤ i) :
    HasLaw (rangeIncrement X i) ((orrwExcursionMeasure c).map (excursionRep i)) P :=
  ⟨(measurable_rangeIncrement hX.measurable_walk i).aemeasurable, map_rangeIncrement_eq hX hi⟩

/-- Each inverse range increment `rangeIncrement X i` (`i ≥ 1`) is identically distributed to the
excursion sum `1 + ∑_{j < Y_i} (1 + τ_i^{(j)})` on `orrwExcursionMeasure c`. -/
theorem IsOnceReinforcedWalk.identDistrib_rangeIncrement {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {i : ℕ} (hi : 1 ≤ i) :
    IdentDistrib (rangeIncrement X i) (excursionRep i) P (orrwExcursionMeasure c) :=
  ⟨(measurable_rangeIncrement hX.measurable_walk i).aemeasurable,
    (measurable_excursionRep i).aemeasurable, map_rangeIncrement_eq hX hi⟩

private def partialTime {m : ℕ} (t' : Fin m → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => partialTime t' k + if h : k < m then t' ⟨k, h⟩ else 0

private lemma monotone_partialTime {m : ℕ} (t' : Fin m → ℕ) : Monotone (partialTime t') := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step k _ ih => exact ih.trans (Nat.le_add_right _ _)

private def IsAdmissiblePrefix (m : ℕ) (t' : Fin m → ℕ)
    (x : Fin (partialTime t' m + 1) → ℤ) : Prop :=
  (∀ k ≤ m, pathRange (extPath x) (partialTime t' k) = k + 1 ∧
      ∀ n < partialTime t' k, pathRange (extPath x) n ≠ k + 1) ∧
    (x (Fin.last (partialTime t' m)) = pathMax (extPath x) (partialTime t' m) ∨
      x (Fin.last (partialTime t' m)) = pathMin (extPath x) (partialTime t' m))

private lemma invRange_eq_partialTime_of_admissible {Ω : Type*} {X : ℕ → Ω → ℤ}
    {m : ℕ} {t' : Fin m → ℕ} {x : Fin (partialTime t' m + 1) → ℤ}
    (hx : IsAdmissiblePrefix m t' x) {ω : Ω} (hω : ω ∈ cylEvent X x) {k : ℕ} (hk : k ≤ m) :
    invRange X (k + 1) ω = partialTime t' k ∧ rangeWalk X (partialTime t' k) ω = k + 1 := by
  have hle : partialTime t' k ≤ partialTime t' m := monotone_partialTime t' hk
  rcases hx.1 k hk with ⟨hrk, hmink⟩
  have hrs : rangeWalk X (partialTime t' k) ω = k + 1 :=
    (cylEvent_range_eq hω hle).2.2.trans hrk
  refine ⟨?_, hrs⟩
  rw [invRange_def, pathInvRange_def]
  refine nat_sInf_eq_of_mem_of_lt
      (by simp only [Set.mem_ofPred_eq, ← rangeWalk_def]; exact hrs) fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, ← rangeWalk_def, (cylEvent_range_eq hω (hn.le.trans hle)).2.2]
  exact hmink n hn

private lemma rangeIncrement_eq_of_admissible {Ω : Type*} {X : ℕ → Ω → ℤ}
    {m : ℕ} {t' : Fin m → ℕ} {x : Fin (partialTime t' m + 1) → ℤ}
    (hx : IsAdmissiblePrefix m t' x) {ω : Ω} (hω : ω ∈ cylEvent X x) (r : Fin m) :
    rangeIncrement X (r.1 + 1) ω = t' r := by
  rw [rangeIncrement_def, (invRange_eq_partialTime_of_admissible hx hω r.2).1,
    (invRange_eq_partialTime_of_admissible hx hω (Nat.le_of_lt r.2)).1]
  simp [partialTime, r.2]

private lemma admissible_of_walk {Ω : Type*} {X : ℕ → Ω → ℤ} {ω : Ω}
    (hnn : IsNearestNeighborPath (fun n ↦ X n ω))
    (hwit : ∀ k : ℕ, ∃ n : ℕ, rangeWalk X n ω = k)
    {m : ℕ} (t' : Fin m → ℕ) (hinc : ∀ r : Fin m, rangeIncrement X (r.1 + 1) ω = t' r) :
    IsAdmissiblePrefix m t' (fun j : Fin (partialTime t' m + 1) ↦ X j.1 ω) := by
  let s := partialTime t' m
  let x : Fin (s + 1) → ℤ := fun j ↦ X j.1 ω
  have hω : ω ∈ cylEvent X x := fun _ ↦ rfl
  have hwit' : ∀ k : ℕ, ∃ n : ℕ, pathRange (fun j ↦ X j ω) n = k := fun k ↦ by
    simpa only [rangeWalk_def] using hwit k
  have hinv_eq : ∀ k ≤ m, invRange X (k + 1) ω = partialTime t' k := by
    intro k hk
    induction k with
    | zero =>
      rw [invRange_def, pathInvRange_def]
      refine nat_sInf_eq_of_mem_of_lt hnn.pathRange_one fun j hj ↦ ?_
      dsimp only [partialTime] at hj
      obtain rfl : j = 0 := by omega
      simp
    | succ k ih =>
      have hkm : k < m := Nat.lt_of_succ_le hk
      have hprev := ih (Nat.le_of_lt hkm)
      have hstep : rangeIncrement X (k + 1) ω = t' ⟨k, hkm⟩ := hinc ⟨k, hkm⟩
      have hr1 : pathRange (fun j ↦ X j ω) (invRange X (k + 1) ω) = k + 1 := by
        rw [invRange_def, pathInvRange_def]
        exact Nat.sInf_mem (s := {n | pathRange (fun j ↦ X j ω) n = k + 1}) (hwit' (k + 1))
      have hr2 : pathRange (fun j ↦ X j ω) (invRange X ((k + 1) + 1) ω) = k + 2 := by
        rw [invRange_def, pathInvRange_def]
        exact Nat.sInf_mem (s := {n | pathRange (fun j ↦ X j ω) n = k + 2}) (hwit' (k + 2))
      have hlt : invRange X (k + 1) ω < invRange X ((k + 1) + 1) ω := by
        by_contra hle; push Not at hle
        have hmono := monotone_pathRange (fun j ↦ X j ω) hle
        omega
      rw [rangeIncrement_def] at hstep
      simp only [partialTime, hkm, ↓reduceDIte]
      omega
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · have hle : partialTime t' k ≤ s := monotone_partialTime t' hk
    have hinv_k := hinv_eq k hk
    refine ⟨?_, fun n hn ↦ ?_⟩
    · rw [← (cylEvent_range_eq hω hle).2.2, rangeWalk_def, ← hinv_k, invRange_def]
      exact hnn.pathRange_pathInvRange (hwit' (k + 1))
    · rw [← (cylEvent_range_eq hω (hn.le.trans hle)).2.2, rangeWalk_def]
      intro h
      have hle_n : invRange X (k + 1) ω ≤ n := by
        rw [invRange_def, pathInvRange_def]; exact Nat.sInf_le h
      omega
  · have hinv_m := hinv_eq m le_rfl
    have hs_eq : pathInvRange (fun j ↦ X j ω) (m + 1) = s := by
      rw [← invRange_def, hinv_m]
    rcases cylEvent_range_eq hω le_rfl with ⟨hM, hm, _⟩
    rcases hnn.at_boundary_of_pathInvRange (by omega : 1 ≤ m + 1) (hwit' (m + 1)) with hmax | hmin
    · left; rw [← hM, runningMax_def]; simpa [x, hs_eq] using hmax
    · right; rw [← hm, runningMin_def]; simpa [x, hs_eq] using hmin

/-- Joint finite-dimensional probability mass function of `(rangeIncrement X 1, ...,
rangeIncrement X m)`: it factors into the product of marginal excursion probabilities. -/
theorem IsOnceReinforcedWalk.measureReal_rangeIncrement_fin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X) :
    ∀ (m : ℕ) (t : Fin m → ℕ),
      P.real {ω | ∀ r : Fin m, rangeIncrement X (r.1 + 1) ω = t r} =
        ∏ r : Fin m, (orrwExcursionMeasure c).real {ξ | excursionRep (r.1 + 1) ξ = t r} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  intro m
  induction m with
  | zero => intro t; simp
  | succ m ih =>
    intro t
    let t' : Fin m → ℕ := fun r ↦ t r.castSucc
    let tn : ℕ := t (Fin.last m)
    let s : ℕ := partialTime t' m
    have hs : 1 ≤ s := monotone_partialTime t' (Nat.zero_le m)
    let A : Set Ω := {ω | ∀ r : Fin m, rangeIncrement X (r.1 + 1) ω = t' r}
    let B : Set Ω := {ω | rangeIncrement X (m + 1) ω = tn}
    have hAB_eq : {ω | ∀ r : Fin (m + 1), rangeIncrement X (r.1 + 1) ω = t r} = A ∩ B := by
      ext ω
      simp only [A, B, t', tn, Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.forall_fin_succ',
        Fin.val_castSucc, Fin.val_last]
    let Idx := {x : Fin (s + 1) → ℤ // IsAdmissiblePrefix m t' x}
    let E : Idx → Set Ω := fun p ↦ cylEvent X p.1
    have hE_disj : Pairwise (Function.onFun Disjoint E) :=
      fun ⟨_, _⟩ ⟨_, _⟩ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        hne (Subtype.ext (funext fun j ↦ (h1 j).symm.trans (h2 j)))
    have hae_A : A =ᵐ[P] ⋃ p : Idx, E p := by
      filter_upwards [hX.ae_isNearestNeighborPath, hX.ae_forall_exists_rangeWalk] with ω hnn hwit
      simp only [Set.mem_iUnion]
      exact ⟨fun hAω ↦ ⟨⟨fun j ↦ X j.1 ω, admissible_of_walk hnn hwit t' hAω⟩, fun _ ↦ rfl⟩,
        fun ⟨⟨_, hx⟩, hωx⟩ r ↦ rangeIncrement_eq_of_admissible hx hωx r⟩
    have hterm : ∀ p : Idx, P.real (E p ∩ B) = qStay c (m + 1) tn 0 * P.real (E p) := by
      rintro ⟨x, hx⟩
      let M := Finset.univ.sup' Finset.univ_nonempty x
      let mn := Finset.univ.inf' Finset.univ_nonempty x
      have hM_eq : M = pathMax (extPath x) s := sup'_eq_pathMax_extPath x
      have hm_eq : mn = pathMin (extPath x) s := inf'_eq_pathMin_extPath x
      have hcongr : cylEvent X x ∩ B =ᵐ[P] cylEvent X x ∩ exitAfter X s mn M tn := by
        filter_upwards [hX.ae_isNearestNeighborPath, hX.ae_forall_exists_rangeWalk]
          with ω hnn hwit
        simp only [Set.mem_inter_iff]
        refine and_congr_right fun hωx ↦ ?_
        rcases invRange_eq_partialTime_of_admissible hx hωx le_rfl with ⟨hinv, hrs⟩
        rcases cylEvent_range_eq hωx le_rfl with ⟨hMω, hmω, _⟩
        have hiff := exitAfter_iff_rangeIncrement hnn (by omega : 1 ≤ m + 1) hinv hrs tn
        rw [hMω, hmω, ← hM_eq, ← hm_eq] at hiff
        exact ⟨fun hinc ↦ hiff.mpr ⟨hwit (m + 2), hinc⟩, fun hex ↦ (hiff.mp hex).2⟩
      rw [measureReal_congr hcongr]
      exact measureReal_cylEvent_inter_exitAfter_boundary hX (by omega : 1 ≤ m + 1) hs x tn
        (by rw [sup'_eq_pathMax_extPath x, inf'_eq_pathMin_extPath x, ← coe_pathRange,
          (hx.1 m le_rfl).1])
        (by rw [sup'_eq_pathMax_extPath x, inf'_eq_pathMin_extPath x]; exact hx.2)
    have hmul := measureReal_inter_eq_mul_of_ae_iUnion P (A := A) (B := B) (E := E)
      (measurable_rangeIncrement hX.measurable_walk (m + 1) (measurableSet_singleton tn))
      (fun p : Idx ↦ measurableSet_cylEvent hX.measurable_walk p.1) hE_disj hae_A hterm
    rw [hAB_eq, hmul, ih t',
      ← real_excursionRep_eq_qStay hX.pos_param (by omega : 1 ≤ m + 1) tn,
      mul_comm, Fin.prod_univ_castSucc]
    rfl

private lemma map_rangeIncrement_fin_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X) (m : ℕ) :
    P.map (fun ω (r : Fin m) ↦ rangeIncrement X (r.1 + 1) ω) =
      (orrwExcursionMeasure c).map (fun ξ (r : Fin m) ↦ excursionRep (r.1 + 1) ξ) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hm1 : Measurable (fun ω (r : Fin m) ↦ rangeIncrement X (r.1 + 1) ω) :=
    measurable_pi_iff.mpr fun r ↦ measurable_rangeIncrement hX.measurable_walk (r.1 + 1)
  have hm2 : Measurable (fun ξ (r : Fin m) ↦ excursionRep (r.1 + 1) ξ) :=
    measurable_pi_iff.mpr fun r ↦ measurable_excursionRep (r.1 + 1)
  refine Measure.ext_of_singleton fun t ↦ ?_
  rw [Measure.map_apply hm1 (measurableSet_singleton t),
    Measure.map_apply hm2 (measurableSet_singleton t)]
  have hpre1 : (fun ω (r : Fin m) ↦ rangeIncrement X (r.1 + 1) ω) ⁻¹' {t} =
      {ω | ∀ r : Fin m, rangeIncrement X (r.1 + 1) ω = t r} := by ext ω; simp [funext_iff]
  have hpre2 : (fun ξ (r : Fin m) ↦ excursionRep (r.1 + 1) ξ) ⁻¹' {t} =
      ⋂ r ∈ (Finset.univ : Finset (Fin m)),
        (fun ξ ↦ excursionRep (r.1 + 1) ξ) ⁻¹' {t r} := by ext ξ; simp [funext_iff]
  have hind_exc : iIndepFun (fun (r : Fin m) ξ ↦ excursionRep (r.1 + 1) ξ)
      (orrwExcursionMeasure c) :=
    (iIndepFun_excursionRep c).precomp fun r₁ r₂ h ↦ Fin.ext (Nat.add_right_cancel h)
  have hprod_exc := hind_exc.measure_inter_preimage_eq_mul Finset.univ
    (sets := fun r ↦ {t r}) (fun r _ ↦ measurableSet_singleton (t r))
  have hreal_eq : P.real {ω | ∀ r : Fin m, rangeIncrement X (r.1 + 1) ω = t r} =
      (orrwExcursionMeasure c).real ((fun ξ (r : Fin m) ↦ excursionRep (r.1 + 1) ξ) ⁻¹' {t}) := by
    rw [hX.measureReal_rangeIncrement_fin m t, hpre2, Measure.real, hprod_exc,
      ENNReal.toReal_prod]
    rfl
  rw [hpre1, ← ENNReal.ofReal_toReal (measure_ne_top P _),
    ← ENNReal.ofReal_toReal (measure_ne_top (orrwExcursionMeasure c) _)]
  exact congrArg ENNReal.ofReal hreal_eq

/-- Mutual independence of the inverse range increments `(rangeIncrement X (i + 1))_{i : ℕ}`. -/
theorem IsOnceReinforcedWalk.iIndepFun_rangeIncrement_succ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X) :
    iIndepFun (fun i : ℕ ↦ rangeIncrement X (i + 1)) P := by
  have hind_exc : iIndepFun (fun i : ℕ ↦ excursionRep (i + 1)) (orrwExcursionMeasure c) :=
    (iIndepFun_excursionRep c).precomp Nat.succ_injective
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind_exc ⊢
  intro S s hs
  let m : ℕ := S.sup id + 1
  have hlt_m : ∀ i ∈ S, i < m := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let U : Set (Fin m → ℕ) := {u | ∀ i (hi : i ∈ S), u ⟨i, hlt_m i hi⟩ ∈ s i}
  have hm1 : Measurable (fun ω (r : Fin m) ↦ rangeIncrement X (r.1 + 1) ω) :=
    measurable_pi_iff.mpr fun r ↦ measurable_rangeIncrement hX.measurable_walk (r.1 + 1)
  have hm2 : Measurable (fun ξ (r : Fin m) ↦ excursionRep (r.1 + 1) ξ) :=
    measurable_pi_iff.mpr fun r ↦ measurable_excursionRep (r.1 + 1)
  have hpre1 : (⋂ i ∈ S, rangeIncrement X (i + 1) ⁻¹' s i) =
      (fun ω (r : Fin m) ↦ rangeIncrement X (r.1 + 1) ω) ⁻¹' U := by ext ω; simp [U]
  have hpre2 : (⋂ i ∈ S, excursionRep (i + 1) ⁻¹' s i) =
      (fun ξ (r : Fin m) ↦ excursionRep (r.1 + 1) ξ) ⁻¹' U := by ext ξ; simp [U]
  have hmap := congrArg (fun ν ↦ ν U) (map_rangeIncrement_fin_eq hX m)
  rw [Measure.map_apply hm1 MeasurableSet.of_discrete,
    Measure.map_apply hm2 MeasurableSet.of_discrete, ← hpre1, ← hpre2] at hmap
  rw [hmap, hind_exc S hs]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have h1 := congrArg (fun ν ↦ ν (s i)) (map_rangeIncrement_eq hX (by omega : 1 ≤ i + 1))
  rw [Measure.map_apply (measurable_rangeIncrement hX.measurable_walk (i + 1)) (hs i hi),
    Measure.map_apply (measurable_excursionRep (i + 1)) (hs i hi)] at h1
  exact h1.symm

/-- Mutual independence of the inverse range increments `(rangeIncrement X i)_{i ≥ 1}`. -/
theorem IsOnceReinforcedWalk.iIndepFun_rangeIncrement {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X) :
    iIndepFun (fun i : {i : ℕ // 1 ≤ i} ↦ rangeIncrement X i.1) P := by
  have hg : Function.Injective (fun i : {i : ℕ // 1 ≤ i} ↦ i.1 - 1) := by
    rintro ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ (h : i₁ - 1 = i₂ - 1)
    exact Subtype.ext (show i₁ = i₂ by omega)
  convert hX.iIndepFun_rangeIncrement_succ.precomp hg using 1
  ext ⟨i, hi⟩ ω
  exact (Nat.sub_add_cancel hi).symm ▸ rfl

/-- The entire increment sequence `(rangeIncrement X (i + 1))_{i : ℕ}` under `P` has the same
joint distribution on `ℕ → ℕ` as `(excursionRep (i + 1))_{i : ℕ}` under
`orrwExcursionMeasure c`. -/
theorem IsOnceReinforcedWalk.identDistrib_rangeIncrement_seq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X) :
    IdentDistrib (fun ω (i : ℕ) ↦ rangeIncrement X (i + 1) ω)
      (fun ξ (i : ℕ) ↦ excursionRep (i + 1) ξ) P (orrwExcursionMeasure c) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hm1 : ∀ i : ℕ, Measurable (rangeIncrement X (i + 1)) := fun i ↦
    measurable_rangeIncrement hX.measurable_walk (i + 1)
  have hm2 : ∀ i : ℕ, Measurable (excursionRep (i + 1)) := fun i ↦ measurable_excursionRep (i + 1)
  have hind1 := (iIndepFun_iff_map_fun_eq_infinitePi_map hm1).mp hX.iIndepFun_rangeIncrement_succ
  have hind2 := (iIndepFun_iff_map_fun_eq_infinitePi_map hm2).mp
    ((iIndepFun_excursionRep c).precomp Nat.succ_injective)
  refine ⟨(measurable_pi_iff.mpr hm1).aemeasurable, (measurable_pi_iff.mpr hm2).aemeasurable, ?_⟩
  rw [hind1, hind2]
  congrm Measure.infinitePi fun i ↦ ?_
  exact map_rangeIncrement_eq hX (by omega)

/-- For every `k ≥ 1`, the inverse range `invRange X k` under `P` has the same distribution as
`1 + ∑_{1 ≤ i < k} excursionRep i` under `orrwExcursionMeasure c`. -/
theorem IsOnceReinforcedWalk.identDistrib_invRange {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {k : ℕ} (hk : 1 ≤ k) :
    IdentDistrib (invRange X k)
      (fun ξ ↦ 1 + ∑ i ∈ Finset.Ico 1 k, excursionRep i ξ)
      P (orrwExcursionMeasure c) := by
  let φ : (ℕ → ℕ) → ℕ := fun u ↦ 1 + ∑ j ∈ Finset.range (k - 1), u j
  have hφ : Measurable φ :=
    measurable_const.add (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j)
  have hcomp := hX.identDistrib_rangeIncrement_seq.comp hφ
  have hsum_eq : ∀ f : ℕ → ℕ,
      1 + ∑ j ∈ Finset.range (k - 1), f (j + 1) = 1 + ∑ i ∈ Finset.Ico 1 k, f i := fun f ↦ by
    congr 1; rw [Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm 1 j]
  have hae_left : invRange X k =ᵐ[P] (φ ∘ fun ω i ↦ rangeIncrement X (i + 1) ω) := by
    filter_upwards [hX.ae_invRange_eq_one_add_sum] with ω hω
    dsimp only [Function.comp_apply, φ]
    rw [hsum_eq (fun i ↦ rangeIncrement X i ω), hω k hk]
  have hright : (φ ∘ fun ξ i ↦ excursionRep (i + 1) ξ) =
      fun ξ ↦ 1 + ∑ i ∈ Finset.Ico 1 k, excursionRep i ξ :=
    funext fun ξ ↦ hsum_eq (fun i ↦ excursionRep i ξ)
  refine ⟨(measurable_invRange hX.measurable_walk k).aemeasurable,
    hright ▸ hcomp.aemeasurable_snd, ?_⟩
  rw [Measure.map_congr hae_left, ← hright]
  exact hcomp.map_eq

/-- Single-excursion lower tail inequality: for every `i ≥ 1` and `m : ℕ`,
`(c / (1 + c)) * ℙ(τ_i > 2 m) ≤ ℙ(T_i ≥ 2 m + 2)`. -/
theorem IsOnceReinforcedWalk.measureReal_rangeIncrement_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} {X : ℕ → Ω → ℤ} (hX : IsOnceReinforcedWalk P c X)
    {i : ℕ} (hi : 1 ≤ i) (m : ℕ) :
    (c / (1 + c)) * ssrwMeasure.real {b | 2 * m < ssrwExitTime i b} ≤
      P.real {ω | 2 * m + 2 ≤ rangeIncrement X i ω} := by
  let μ := orrwExcursionMeasure c
  have hid := (hX.identDistrib_rangeIncrement hi).measure_mem_eq
    (s := Set.Ici (2 * m + 2)) MeasurableSet.of_discrete
  rw [show P.real {ω | 2 * m + 2 ≤ rangeIncrement X i ω} =
    μ.real {ξ | 2 * m + 2 ≤ excursionRep i ξ} from congrArg ENNReal.toReal hid]
  let E₁ : Set (ℕ → ℕ × (ℕ → ℕ → Bool)) := {ξ | 1 ≤ excursionY i ξ}
  let E₂ : Set (ℕ → ℕ × (ℕ → ℕ → Bool)) := {ξ | 2 * m < excursionTau i 0 ξ}
  have hsub : E₁ ∩ E₂ ⊆ {ξ | 2 * m + 2 ≤ excursionRep i ξ} := by
    rintro ξ ⟨hy, htau⟩
    simp only [E₁, E₂, Set.mem_ofPred_eq] at hy htau ⊢
    rw [excursionRep_def]
    have h0 := Finset.single_le_sum (f := fun j ↦ 1 + excursionTau i j ξ)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hy)
    omega
  have hind : IndepFun (excursionY i) (excursionTau i 0) μ :=
    (indepFun_excursionY_excursionTau c i).comp measurable_id (measurable_pi_apply 0)
  have hmul : μ.real (E₁ ∩ E₂) = μ.real E₁ * μ.real E₂ := by
    have hm := hind.measure_inter_preimage_eq_mul (Set.Ici 1) (Set.Ioi (2 * m))
      MeasurableSet.of_discrete MeasurableSet.of_discrete
    change μ (E₁ ∩ E₂) = μ E₁ * μ E₂ at hm
    rw [Measure.real, hm, ENNReal.toReal_mul]; rfl
  have hE₁ : μ.real E₁ = c / (1 + c) := by
    have hcomp : E₁ = ({ξ | excursionRep i ξ = 1})ᶜ := by
      ext ξ
      simp only [E₁, Set.mem_ofPred_eq, Set.mem_compl_iff, excursionRep_def]
      refine ⟨fun hy h1 ↦ ?_, fun hne ↦ ?_⟩
      · have h0 := Finset.single_le_sum (f := fun j ↦ 1 + excursionTau i j ξ)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hy)
        omega
      · by_contra hy0
        have : excursionY i ξ = 0 := by omega
        simp [this] at hne
    have hm_one : MeasurableSet {ξ | excursionRep i ξ = 1} :=
      measurable_excursionRep i (measurableSet_singleton 1)
    rw [hcomp, probReal_compl_eq_one_sub hm_one,
      real_excursionRep_eq_qStay hX.pos_param hi 1, qStay_one]
    simp only [true_or, ↓reduceIte]
    have hc1 : 1 + c ≠ 0 := by linarith [hX.pos_param]
    field_simp; ring
  have hE₂ : μ.real E₂ = ssrwMeasure.real {b | 2 * m < ssrwExitTime i b} := by
    have hlaw := (hasLaw_excursionTau c i 0).map_eq
    have hpre : E₂ = excursionTau i 0 ⁻¹' Set.Ioi (2 * m) := rfl
    rw [hpre, Measure.real, ← Measure.map_apply (measurable_excursionTau i 0)
      MeasurableSet.of_discrete, hlaw,
      Measure.map_apply (measurable_ssrwExitTime i) MeasurableSet.of_discrete]
    rfl
  calc (c / (1 + c)) * ssrwMeasure.real {b | 2 * m < ssrwExitTime i b}
      = μ.real (E₁ ∩ E₂) := by rw [hmul, hE₁, hE₂]
    _ ≤ μ.real {ξ | 2 * m + 2 ≤ excursionRep i ξ} := measureReal_mono hsub (measure_ne_top μ _)

end JointLawAndIndependence

end Papers.arxiv_2610_36790
