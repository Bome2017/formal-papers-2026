module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v1), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.PositiveOnlySetLearning

/-!
# Interval-Count Counterexamples for Original `alg:piu` and `alg:unions`

Formal counterexamples demonstrating that the original parameters $T = 1/\varepsilon$ in `alg:piu`
(`main.tex:571`, `main.tex:1682`) and $r = (k - 1)/\varepsilon$ (yielding
$\le (k - 1)/\varepsilon + 1$ intervals) in `alg:unions` and `thm:unionsOfIntervalsPAC`
(`main.tex:598`, `main.tex:616`, `main.tex:1676–1682`) fail under $(s, q)$-smoothness when $q > 1$.

Specifically, for $k = 2$, $s = 1/2$, $q = 10$, $\varepsilon = 1/5$, and $\delta = 1/10$, we
construct a $(1/2, 10)$-smooth reference distribution $\mu$ supported on $60$ positive atoms
$\{1, \dots, 60\}$ and $59$ candidate gap atoms $\{3/2, \dots, 119/2\}$, together with $59$ target
distributions $\mu^\star_m$ and $2$-interval target sets $S^\star_m$ ($m \in \{1, \dots, 59\}$)
sharing the exact same positive-conditional distribution $\mu^\star_m[\cdot \mid S^\star_m]$. By a
pigeonhole counting argument over any union of at most $6$ intervals, **no** positive-only learner
outputting at most $(k - 1)/\varepsilon + 1 = 6$ intervals can achieve error $\le 1/5$ with
probability $\ge 1 - 1/10$ for any sample size $n$. Specializing yields disproofs for both
`greedyUnionOfIntervals 5` and `algPiu 5 (unionOfIntervalsClass 2)`.

## Main declarations

- `Papers.«arxiv-2602.12534».not_pac_learner_six_intervals`
- `Papers.«arxiv-2602.12534».not_greedyUnionOfIntervals_five`
- `Papers.«arxiv-2602.12534».not_algPiu_five`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2602_12534

/-! ### Section 1: Interval-Count Bound for `algPiu 5 (unionOfIntervalsClass 2)` -/

section AlgPiuIntervalCount

private lemma exists_ordConnected_sdiff_eq_of_isUnionOfIntervals_two {H : Set ℝ}
    (hH : IsUnionOfIntervals 2 H) :
    ∃ C G : Set ℝ, C.OrdConnected ∧ G.OrdConnected ∧ H = C \ G := by
  obtain ⟨I, hI, rfl⟩ := hH
  let C : Set ℝ := {x : ℝ | (∃ a ∈ ⋃ i, I i, a ≤ x) ∧ (∃ b ∈ ⋃ i, I i, x ≤ b)}
  let G : Set ℝ := C \ ⋃ i, I i
  have hC : C.OrdConnected := by
    rw [Set.ordConnected_def]; intro x hx y hy z hz
    exact ⟨let ⟨a, ha, hax⟩ := hx.1; ⟨a, ha, hax.trans hz.1⟩,
      let ⟨b, hb, hyb⟩ := hy.2; ⟨b, hb, hz.2.trans hyb⟩⟩
  have hsub : (⋃ i, I i) ⊆ C := fun x hx ↦ ⟨⟨x, hx, le_rfl⟩, ⟨x, hx, le_rfl⟩⟩
  refine ⟨C, G, hC, ?_, ?_⟩
  · rw [Set.ordConnected_def]; intro x hx y hy z hz
    refine ⟨hC.out hx.1 hy.1 hz, fun hzH ↦ ?_⟩
    rw [Set.mem_iUnion] at hzH; obtain ⟨i₀, hzi₀⟩ := hzH
    obtain ⟨a, haH, hax⟩ := hx.1.1; obtain ⟨b, hbH, hyb⟩ := hy.1.2
    rw [Set.mem_iUnion] at haH hbH; obtain ⟨ia, haia⟩ := haH; obtain ⟨ib, hbib⟩ := hbH
    have hia_ne : ia ≠ i₀ := fun heq ↦ hx.2 (Set.mem_iUnion.mpr
      ⟨i₀, (hI i₀).out (heq ▸ haia) hzi₀ ⟨hax, hz.1⟩⟩)
    have hib_ne : ib ≠ i₀ := fun heq ↦ hy.2 (Set.mem_iUnion.mpr
      ⟨i₀, (hI i₀).out hzi₀ (heq ▸ hbib) ⟨hz.2, hyb⟩⟩)
    have hia_eq : ia = ib := by fin_cases i₀ <;> fin_cases ia <;> fin_cases ib <;> simp_all
    exact hx.2 (Set.mem_iUnion.mpr
      ⟨ia, (hI ia).out haia (hia_eq ▸ hbib) ⟨hax, hz.1.trans (hz.2.trans hyb)⟩⟩)
  · ext x; simp only [G, Set.mem_sdiff, not_and, not_not]
    exact ⟨fun hx ↦ ⟨hsub hx, fun _ ↦ hx⟩, fun ⟨hxC, hx⟩ ↦ hx hxC⟩

private def IsDisjointUnionOfIntervals (k : ℕ) (S : Set ℝ) : Prop :=
  ∃ I : Fin k → Set ℝ, (∀ i, (I i).OrdConnected) ∧ Pairwise (Function.onFun Disjoint I) ∧
    S = ⋃ i, I i

private lemma ordConnected_leftPart {I G : Set ℝ} (hI : I.OrdConnected) :
    {x ∈ I \ G | ∀ g ∈ G, x < g}.OrdConnected := by
  rw [Set.ordConnected_def]; intro x hx y hy z hz
  refine ⟨⟨hI.out hx.1.1 hy.1.1 hz, fun hzG ↦ lt_irrefl z (lt_of_le_of_lt hz.2 (hy.2 z hzG))⟩,
    fun g hg ↦ lt_of_le_of_lt hz.2 (hy.2 g hg)⟩

private lemma ordConnected_rightPart {I G : Set ℝ} (hI : I.OrdConnected) :
    {x ∈ I \ G | ∀ g ∈ G, g < x}.OrdConnected := by
  rw [Set.ordConnected_def]; intro x hx y hy z hz
  refine ⟨⟨hI.out hx.1.1 hy.1.1 hz, fun hzG ↦ lt_irrefl z (lt_of_lt_of_le (hx.2 z hzG) hz.1)⟩,
    fun g hg ↦ lt_of_lt_of_le (hx.2 g hg) hz.1⟩

private lemma ordConnected_sdiff_of_notMem {I G : Set ℝ} (hI : I.OrdConnected) (hG : G.OrdConnected)
    {g₀ : ℝ} (hg₀G : g₀ ∈ G) (hg₀I : g₀ ∉ I) : (I \ G).OrdConnected := by
  rw [Set.ordConnected_def]; intro x hx y hy z hz
  refine ⟨hI.out hx.1 hy.1 hz, fun hzG ↦ ?_⟩
  rcases le_or_gt g₀ z with hgz | hzg
  · have hg₀x : g₀ ≤ x := by
      by_contra! hxg₀; exact hg₀I (hI.out hx.1 hy.1 ⟨hxg₀.le, hgz.trans hz.2⟩)
    exact hx.2 (hG.out hg₀G hzG ⟨hg₀x, hz.1⟩)
  · have hyg₀ : y ≤ g₀ := by
      by_contra! hg₀y; exact hg₀I (hI.out hx.1 hy.1 ⟨hz.1.trans hzg.le, hg₀y.le⟩)
    exact hy.2 (hG.out hzG hg₀G ⟨hz.2, hyg₀⟩)

private lemma isDisjointUnionOfIntervals_sdiff_ordConnected {m : ℕ} {S G : Set ℝ}
    (hS : IsDisjointUnionOfIntervals m S) (hG : G.OrdConnected) :
    IsDisjointUnionOfIntervals (m + 1) (S \ G) := by
  obtain ⟨I, hI, hdisj, rfl⟩ := hS
  rcases G.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
  · let I' : Fin (m + 1) → Set ℝ := fun j ↦ if hj : j.1 < m then I ⟨j.1, hj⟩ else ∅
    refine ⟨I', fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_, ?_⟩
    · dsimp only [I']; split_ifs
      · exact hI _
      · exact Set.ordConnected_empty
    · dsimp only [Function.onFun, I']; split_ifs with h1 h2
      · exact hdisj (fun h ↦ hne (Fin.ext (Fin.mk.inj h)))
      · exact Set.disjoint_empty _
      · exact Set.empty_disjoint _
      · exact Set.disjoint_empty _
    · ext x; simp only [Set.sdiff_empty, Set.mem_iUnion, I']; constructor
      · rintro ⟨i, hxi⟩; exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, by simp [i.2, hxi]⟩
      · rintro ⟨j, hxj⟩; split_ifs at hxj with hj
        · exact ⟨⟨j.1, hj⟩, hxj⟩
        · exact False.elim hxj
  · by_cases hex : ∃ i₀ : Fin m, g₀ ∈ I i₀
    · obtain ⟨i₀, hgi₀⟩ := hex
      let L₀ : Set ℝ := {x ∈ I i₀ \ G | ∀ g ∈ G, x < g}
      let R₀ : Set ℝ := {x ∈ I i₀ \ G | ∀ g ∈ G, g < x}
      have hLR_eq : I i₀ \ G = L₀ ∪ R₀ := by
        ext x; simp only [L₀, R₀, Set.mem_union, Set.mem_ofPred_eq]; constructor
        · intro hx; by_cases hL : ∀ g ∈ G, x < g
          · exact Or.inl ⟨hx, hL⟩
          · push Not at hL; obtain ⟨g₁, hg₁, hg₁x⟩ := hL
            exact Or.inr ⟨hx, fun g₂ hg₂ ↦ by
              by_contra! hgx; exact hx.2 (hG.out hg₁ hg₂ ⟨hg₁x, hgx⟩)⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hLR_disj : Disjoint L₀ R₀ := by
        rw [Set.disjoint_left]; intro x hxL hxR
        exact lt_irrefl g₀ ((hxR.2 g₀ hg₀).trans (hxL.2 g₀ hg₀))
      have hL₀_sub : L₀ ⊆ I i₀ := fun _ hx ↦ hx.1.1
      have hR₀_sub : R₀ ⊆ I i₀ := fun _ hx ↦ hx.1.1
      let I' : Fin (m + 1) → Set ℝ := fun j ↦
        if hj : j.1 < m then (if ⟨j.1, hj⟩ = i₀ then L₀ else I ⟨j.1, hj⟩ \ G) else R₀
      have hnot_other {i : Fin m} (hi : i ≠ i₀) : g₀ ∉ I i := fun hgi ↦
        Set.disjoint_left.mp (hdisj hi) hgi hgi₀
      refine ⟨I', fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_, ?_⟩
      · dsimp only [I']; split_ifs with hj heq
        · exact ordConnected_leftPart (hI i₀)
        · exact ordConnected_sdiff_of_notMem (hI _) hG hg₀ (hnot_other heq)
        · exact ordConnected_rightPart (hI i₀)
      · dsimp only [Function.onFun, I']; split_ifs with h1 heq1 h2 heq2
        · exact absurd (Fin.ext (Fin.mk.inj (heq1.trans heq2.symm))) hne
        · exact (hdisj (fun h ↦ heq2 h.symm)).mono hL₀_sub Set.sdiff_subset
        · exact hLR_disj
        · exact (hdisj heq1).mono Set.sdiff_subset hL₀_sub
        · exact (hdisj (fun h ↦ hne (Fin.ext (Fin.mk.inj h)))).mono
            Set.sdiff_subset Set.sdiff_subset
        · exact (hdisj heq1).mono Set.sdiff_subset hR₀_sub
        · exact hLR_disj.symm
        · have hne' : i₀ ≠ ⟨j₂.1, by omega⟩ := fun h ↦ by simp_all
          exact (hdisj hne').mono hR₀_sub Set.sdiff_subset
        · exact absurd (Fin.ext (by omega)) hne
      · ext x; simp only [Set.mem_sdiff, Set.mem_iUnion, I']; constructor
        · rintro ⟨⟨i, hxi⟩, hxG⟩; by_cases hi : i = i₀
          · subst hi; rcases (hLR_eq ▸ ⟨hxi, hxG⟩ : x ∈ L₀ ∪ R₀) with hxL | hxR
            · exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, by simp [i.2, hxL]⟩
            · exact ⟨⟨m, Nat.lt_succ_self m⟩, by simp [hxR]⟩
          · exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, by simp [i.2, hi, hxi, hxG]⟩
        · rintro ⟨j, hxj⟩; split_ifs at hxj with hj heq
          · exact ⟨⟨i₀, hxj.1.1⟩, hxj.1.2⟩
          · exact ⟨⟨⟨j.1, hj⟩, hxj.1⟩, hxj.2⟩
          · exact ⟨⟨i₀, hxj.1.1⟩, hxj.1.2⟩
    · push Not at hex
      let I' : Fin (m + 1) → Set ℝ := fun j ↦ if hj : j.1 < m then I ⟨j.1, hj⟩ \ G else ∅
      refine ⟨I', fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_, ?_⟩
      · dsimp only [I']; split_ifs with hj
        · exact ordConnected_sdiff_of_notMem (hI _) hG hg₀ (hex _)
        · exact Set.ordConnected_empty
      · dsimp only [Function.onFun, I']; split_ifs with h1 h2
        · exact (hdisj (fun h ↦ hne (Fin.ext (Fin.mk.inj h)))).mono
            Set.sdiff_subset Set.sdiff_subset
        · exact Set.disjoint_empty _
        · exact Set.empty_disjoint _
        · exact Set.disjoint_empty _
      · ext x; simp only [Set.mem_sdiff, Set.mem_iUnion, I']; constructor
        · rintro ⟨⟨i, hxi⟩, hxG⟩
          exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, by simp [i.2, hxi, hxG]⟩
        · rintro ⟨j, hxj⟩; split_ifs at hxj with hj
          · exact ⟨⟨⟨j.1, hj⟩, hxj.1⟩, hxj.2⟩
          · exact False.elim hxj

private lemma algPiuStep_mem_class {n m : ℕ} {ℋ : Set (Set ℝ)} {P : Fin n → ℝ}
    (S : Set ℝ) (U : Fin m → ℝ) (hne : {H ∈ ℋ | ∀ i : Fin n, P i ∈ H}.Nonempty) :
    algPiuStep ℋ P S U ∈ ℋ := by
  let V := {H ∈ ℋ | ∀ i : Fin n, P i ∈ H}
  let W := {H ∈ V | countIn U (H ∩ S) = sInf ((fun H : Set ℝ ↦ countIn U (H ∩ S)) '' V)}
  have hw : W.Nonempty := Nat.sInf_mem (hne.image fun H : Set ℝ ↦ countIn U (H ∩ S))
  have hstep : algPiuStep ℋ P S U = WellOrderingRel.isWellOrder.wf.min W hw := by
    rw [algPiuStep_def]; dsimp only; split_ifs; rfl
  rw [hstep]; exact (WellFounded.min_mem WellOrderingRel.isWellOrder.wf W hw).1.1

private lemma isUnionOfIntervals_six_algPiu_five {n m : ℕ} (P : Fin n → ℝ)
    (Ubatches : Fin 5 → Fin m → ℝ) :
    IsUnionOfIntervals 6 (algPiu 5 (unionOfIntervalsClass 2) P Ubatches) := by
  let ℋ := unionOfIntervalsClass 2
  by_cases hne : {H ∈ ℋ | ∀ i : Fin n, P i ∈ H}.Nonempty
  · let H : Fin 5 → Set ℝ := fun t ↦
      algPiuStep ℋ P (algPiuPrefix ℋ P Ubatches t.1 (Nat.le_of_lt t.2)) (Ubatches t)
    have hH2 (t : Fin 5) : IsUnionOfIntervals 2 (H t) := algPiuStep_mem_class _ _ hne
    choose C G hC hG hHG using fun t : Fin 5 ↦
      exists_ordConnected_sdiff_eq_of_isUnionOfIntervals_two (hH2 t)
    have h_eq0 : algPiu 5 ℋ P Ubatches = Set.univ ∩ H 0 ∩ H 1 ∩ H 2 ∩ H 3 ∩ H 4 := rfl
    have h_eq : algPiu 5 ℋ P Ubatches =
        ((((((⋂ t : Fin 5, C t) \ G 0) \ G 1) \ G 2) \ G 3) \ G 4) := by
      rw [h_eq0, hHG 0, hHG 1, hHG 2, hHG 3, hHG 4]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_iInter,
        Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true, Set.mem_sdiff]
      tauto
    rw [h_eq]
    have h0 : IsDisjointUnionOfIntervals 1 (⋂ t : Fin 5, C t) :=
      ⟨fun _ ↦ ⋂ t : Fin 5, C t, fun _ ↦ Set.ordConnected_iInter hC,
        fun i j hne' ↦ absurd (Subsingleton.elim i j) hne', (Set.iUnion_const _).symm⟩
    obtain ⟨I, hI, _, hU⟩ :=
      isDisjointUnionOfIntervals_sdiff_ordConnected
        (isDisjointUnionOfIntervals_sdiff_ordConnected
          (isDisjointUnionOfIntervals_sdiff_ordConnected
            (isDisjointUnionOfIntervals_sdiff_ordConnected
              (isDisjointUnionOfIntervals_sdiff_ordConnected h0 (hG 0))
              (hG 1)) (hG 2)) (hG 3)) (hG 4)
    exact ⟨I, hI, hU⟩
  · have h_univ : algPiu 5 ℋ P Ubatches = Set.univ := by
      have hstep (S : Set ℝ) (U : Fin m → ℝ) : algPiuStep ℋ P S U = Set.univ := by
        rw [algPiuStep_def]; dsimp only; split_ifs; rfl
      simp only [algPiu_def, algPiuPrefix_succ, algPiuPrefix_zero, hstep, Set.inter_self]
    rw [h_univ]
    exact ⟨fun _ ↦ Set.univ, fun _ ↦ Set.ordConnected_univ, (Set.iUnion_const _).symm⟩

end AlgPiuIntervalCount

/-! ### Section 2: 59-Gap Pigeonhole Construction under `(1/2, 10)`-Smoothness -/

section FiftyNineGapConstruction

private def posPt (i : Fin 60) : ℝ := (i.1 : ℝ) + 1

private def gapPt (j : Fin 59) : ℝ := (j.1 : ℝ) + 3 / 2

private lemma posPt_injective : Function.Injective posPt := by
  intro i₁ i₂ h; dsimp [posPt] at h
  exact Fin.ext (Nat.cast_injective (by linarith : (i₁.1 : ℝ) = (i₂.1 : ℝ)))

private lemma gapPt_injective : Function.Injective gapPt := by
  intro j₁ j₂ h; dsimp [gapPt] at h
  exact Fin.ext (Nat.cast_injective (by linarith : (j₁.1 : ℝ) = (j₂.1 : ℝ)))

private lemma posPt_ne_gapPt (i : Fin 60) (j : Fin 59) : posPt i ≠ gapPt j := by
  intro h; dsimp [posPt, gapPt] at h
  have h2 : ((2 * i.1 + 2 : ℕ) : ℝ) = ((2 * j.1 + 3 : ℕ) : ℝ) := by push_cast; linarith
  have hnat := Nat.cast_injective h2; omega

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private def ceMu : Measure ℝ :=
  ∑ i : Fin 60, ((1 / 120 : ℝ≥0∞) • Measure.dirac (posPt i)) +
  ∑ j : Fin 59, ((1 / 118 : ℝ≥0∞) • Measure.dirac (gapPt j))

private lemma ennreal_mul_div_eq_div (n a b c d : ℕ) [NeZero b] [NeZero d]
    (h : (n : ℝ) * ((a : ℝ) / b) = (c : ℝ) / d) :
    (n : ℝ≥0∞) * ((a : ℝ≥0∞) / b) = (c : ℝ≥0∞) / d := by
  have h1 : (n : ℝ≥0∞) * ((a : ℝ≥0∞) / b) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top n)
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top a) (Nat.cast_ne_zero.mpr (NeZero.ne b)))
  have h2 : (c : ℝ≥0∞) / d ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top c) (Nat.cast_ne_zero.mpr (NeZero.ne d))
  have h3 : (n : ℝ≥0∞) * ((a : ℝ≥0∞) / b) = (c : ℝ≥0∞) / d := by
    rw [← ENNReal.toReal_eq_toReal_iff' h1 h2]
    simpa [ENNReal.toReal_mul, ENNReal.toReal_div] using h
  norm_cast at h3

private lemma isProbabilityMeasure_ceMu : IsProbabilityMeasure ceMu := by
  refine ⟨?_⟩
  simp only [ceMu, FunLike.coe_add, Pi.add_apply, measure_finset_sum_apply, FunLike.coe_smul,
    Pi.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have h1 : (60 : ℝ≥0∞) * (1 / 120) = 1 / 2 := by
    simpa using ennreal_mul_div_eq_div 60 1 120 1 2 (by norm_num)
  have h2 : (59 : ℝ≥0∞) * (1 / 118) = 1 / 2 := by
    simpa using ennreal_mul_div_eq_div 59 1 118 1 2 (by norm_num)
  rw [h1, h2, ENNReal.add_halves 1]

private def ceSStar (m : Fin 59) : Set ℝ :=
  Set.Icc (0 : ℝ) ((m.1 : ℝ) + 1) ∪ Set.Icc ((m.1 : ℝ) + 2) 61

private lemma isUnionOfClosedIntervals_ceSStar (m : Fin 59) :
    IsUnionOfClosedIntervals 2 (ceSStar m) := by
  refine ⟨![0, (m.1 : ℝ) + 2], ![(m.1 : ℝ) + 1, 61], ?_⟩
  ext x; simp [ceSStar, Fin.exists_fin_two]

private lemma posPt_mem_ceSStar (m : Fin 59) (i : Fin 60) : posPt i ∈ ceSStar m := by
  simp only [ceSStar, posPt, Set.mem_union, Set.mem_Icc]
  have hi59 : (i.1 : ℝ) ≤ 59 := by exact_mod_cast Nat.le_of_lt_succ i.2
  rcases le_or_gt i.1 m.1 with him | hmi
  · have : (i.1 : ℝ) ≤ (m.1 : ℝ) := by exact_mod_cast him
    exact Or.inl ⟨by positivity, by linarith⟩
  · have : (m.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hmi
    exact Or.inr ⟨by linarith, by linarith⟩

private lemma gapPt_mem_ceSStar_iff (m j : Fin 59) : gapPt j ∈ ceSStar m ↔ j ≠ m := by
  simp only [ceSStar, gapPt, Set.mem_union, Set.mem_Icc, ne_eq, Fin.ext_iff]; constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩) heq
    · rw [heq] at h2; linarith
    · rw [heq] at h1; linarith
  · intro hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j.1 : ℝ) + 1 ≤ (m.1 : ℝ) := by exact_mod_cast hlt
      exact Or.inl ⟨by positivity, by linarith⟩
    · have : (m.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hgt
      have hj58 : (j.1 : ℝ) ≤ 58 := by exact_mod_cast Nat.le_of_lt_succ j.2
      exact Or.inr ⟨by linarith, by linarith⟩

private def ceMuStar (m : Fin 59) : Measure ℝ :=
  ∑ i : Fin 60, ((7 / 600 : ℝ≥0∞) • Measure.dirac (posPt i)) +
  ((3 / 10 : ℝ≥0∞) • Measure.dirac (gapPt m))

private lemma isProbabilityMeasure_ceMuStar (m : Fin 59) : IsProbabilityMeasure (ceMuStar m) := by
  refine ⟨?_⟩
  simp only [ceMuStar, FunLike.coe_add, Pi.add_apply, measure_finset_sum_apply, FunLike.coe_smul,
    Pi.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have h60 : (60 : ℝ≥0∞) * (7 / 600) = 7 / 10 := by
    simpa using ennreal_mul_div_eq_div 60 7 600 7 10 (by norm_num)
  rw [h60]
  have h7 : ((7 : ℝ≥0∞) / 10) ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by simp)
  have h3 : ((3 : ℝ≥0∞) / 10) ≠ ⊤ := ENNReal.div_ne_top ENNReal.ofNat_ne_top (by simp)
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h7, h3⟩) ENNReal.one_ne_top,
    ENNReal.toReal_add h7 h3]
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  norm_num

private lemma ceMuStar_real_ceSStar (m : Fin 59) : (ceMuStar m).real (ceSStar m) = 7 / 10 := by
  have hmeas : MeasurableSet (ceSStar m) := (isUnionOfClosedIntervals_ceSStar m).measurableSet
  have hnot : gapPt m ∉ ceSStar m := fun h ↦ (gapPt_mem_ceSStar_iff m m).mp h rfl
  have h1 : ceMuStar m (ceSStar m) = (7 / 10 : ℝ≥0∞) := by
    simp only [ceMuStar, FunLike.coe_add, Pi.add_apply, measure_finset_sum_apply,
      FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ hmeas, posPt_mem_ceSStar m,
      Set.indicator_of_mem, Pi.one_apply, hnot, not_false_eq_true, Set.indicator_of_notMem,
      smul_eq_mul, mul_one, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact ennreal_mul_div_eq_div 60 7 600 7 10 (by norm_num)
  rw [Measure.real_def, h1]; simp [ENNReal.toReal_div]

private lemma ceMuStar_real_singleton_gapPt (m : Fin 59) :
    (ceMuStar m).real {gapPt m} = 3 / 10 := by
  simp [Measure.real_def, ceMuStar, posPt_ne_gapPt _ m]

private lemma ceMuStar_real_singleton_posPt (m : Fin 59) (i : Fin 60) :
    (ceMuStar m).real {posPt i} = 7 / 600 := by
  have hne_gap : gapPt m ≠ posPt i := (posPt_ne_gapPt i m).symm
  have h1 : ceMuStar m {posPt i} = (7 / 600 : ℝ≥0∞) := by
    simp only [ceMuStar, FunLike.coe_add, Pi.add_apply, measure_finset_sum_apply,
      FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.mem_singleton_iff, hne_gap, Set.indicator_of_notMem, not_false_eq_true,
      smul_eq_mul, mul_zero, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hne'
      have hnot : posPt i' ≠ posPt i := fun h ↦ hne' (posPt_injective h)
      simp [hnot]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [Measure.real_def, h1]; simp [ENNReal.toReal_div]

private def cePosMu : Measure ℝ :=
  ∑ i : Fin 60, ((1 / 60 : ℝ≥0∞) • Measure.dirac (posPt i))

private lemma cond_ceMuStar_eq_cePosMu (m : Fin 59) : (ceMuStar m)[|ceSStar m] = cePosMu := by
  have : IsProbabilityMeasure (ceMuStar m) := isProbabilityMeasure_ceMuStar m
  have hmeas : MeasurableSet (ceSStar m) := (isUnionOfClosedIntervals_ceSStar m).measurableSet
  have hnot : gapPt m ∉ ceSStar m := fun h ↦ (gapPt_mem_ceSStar_iff m m).mp h rfl
  ext A hA; rw [cond_apply hmeas (ceMuStar m) A]
  have hmS : ceMuStar m (ceSStar m) = (7 / 10 : ℝ≥0∞) := by
    simp only [ceMuStar, FunLike.coe_add, Pi.add_apply, measure_finset_sum_apply,
      FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ hmeas, posPt_mem_ceSStar m,
      Set.indicator_of_mem, Pi.one_apply, hnot, not_false_eq_true, Set.indicator_of_notMem,
      smul_eq_mul, mul_one, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact ennreal_mul_div_eq_div 60 7 600 7 10 (by norm_num)
  rw [hmS]
  have hgap_not : gapPt m ∉ ceSStar m ∩ A := fun h ↦ hnot h.1
  simp only [ceMuStar, cePosMu, FunLike.coe_add, Pi.add_apply, measure_finset_sum_apply,
    FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ (hmeas.inter hA),
    Measure.dirac_apply' _ hA, hgap_not, not_false_eq_true, Set.indicator_of_notMem,
    smul_eq_mul, mul_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : posPt i ∈ A
  · have hi' : posPt i ∈ ceSStar m ∩ A := ⟨posPt_mem_ceSStar m i, hi⟩
    simp only [hi, hi', Set.indicator_of_mem, Pi.one_apply, mul_one]
    have h1 : ((7 / 10 : ℝ≥0∞))⁻¹ * (7 / 600) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by simp)) (ENNReal.div_ne_top (by simp) (by simp))
    have h2 : (1 / 60 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
    rw [← ENNReal.toReal_eq_toReal_iff' h1 h2]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_ofNat,
      ENNReal.toReal_one]
    norm_num
  · have hi' : posPt i ∉ ceSStar m ∩ A := fun h ↦ hi h.2
    simp [hi, hi']

private lemma isSmoothDistribution_ceMu_ceMuStar (m : Fin 59) :
    IsSmoothDistribution (1 / 2) 10 ceMu (ceMuStar m) := by
  have : IsProbabilityMeasure ceMu := isProbabilityMeasure_ceMu
  have : IsProbabilityMeasure (ceMuStar m) := isProbabilityMeasure_ceMuStar m
  refine ⟨by norm_num, by norm_num, by norm_num, fun S hS ↦ ?_⟩
  by_cases h0 : (ceMuStar m).real S = 0
  · rw [h0]; positivity
  · have hpos : 0 < (ceMuStar m).real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    have h_atom : (∃ i : Fin 60, posPt i ∈ S) ∨ gapPt m ∈ S := by
      by_contra! hall
      have hzero : (ceMuStar m).real S = 0 := by
        simp [Measure.real_def, ceMuStar, Measure.dirac_apply' _ hS, hall.1, hall.2]
      linarith
    have hmu_ge : (1 / 120 : ℝ) ≤ ceMu.real S := by
      rw [Measure.real_def]
      rcases h_atom with ⟨i₀, hi₀⟩ | hgm
      · have hle : ((1 / 120 : ℝ≥0∞) • Measure.dirac (posPt i₀)) S ≤ ceMu S := by
          simp only [ceMu, FunLike.coe_add, Pi.add_apply, measure_finset_sum_apply]
          exact le_add_of_le_of_nonneg
            (Finset.single_le_sum (f := fun i : Fin 60 ↦ ((1 / 120 : ℝ≥0∞) •
              Measure.dirac (posPt i)) S) (fun _ _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _))
              (Finset.mem_univ i₀))
            (zero_le : (0 : ℝ≥0∞) ≤ _)
        have hreal := ENNReal.toReal_mono (measure_ne_top ceMu S) hle
        simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ hS, hi₀,
          Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one] at hreal
        have h120 : ((1 / 120 : ℝ≥0∞)).toReal = 1 / 120 := by
          simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
        rw [h120] at hreal; exact hreal
      · have hle : ((1 / 118 : ℝ≥0∞) • Measure.dirac (gapPt m)) S ≤ ceMu S := by
          simp only [ceMu, FunLike.coe_add, Pi.add_apply, measure_finset_sum_apply]
          exact le_add_of_nonneg_of_le (zero_le : (0 : ℝ≥0∞) ≤ _)
            (Finset.single_le_sum (f := fun j : Fin 59 ↦ ((1 / 118 : ℝ≥0∞) •
              Measure.dirac (gapPt j)) S) (fun _ _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _))
              (Finset.mem_univ m))
        have hreal := ENNReal.toReal_mono (measure_ne_top ceMu S) hle
        simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ hS, hgm,
          Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one] at hreal
        have h118 : ((1 / 118 : ℝ≥0∞)).toReal = 1 / 118 := by
          simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
        rw [h118] at hreal; linarith
    have hrpow_ge : (1 / 2 : ℝ) ≤ (ceMu.real S) ^ (1 / (10 : ℝ)) := by
      have h1 : (1 / 2 : ℝ) ≤ (1 / 120 : ℝ) ^ (1 / (10 : ℝ)) := by
        rw [← pow_le_pow_iff_left₀ (by norm_num) (by positivity) (show 10 ≠ 0 by norm_num),
          ← Real.rpow_natCast ((1 / 120 : ℝ) ^ (1 / (10 : ℝ))) 10,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      exact h1.trans (Real.rpow_le_rpow (by norm_num) hmu_ge (by norm_num))
    calc (ceMuStar m).real S ≤ 1 := measureReal_le_one
      _ = (1 / (1 / 2 : ℝ)) * (1 / 2) := by norm_num
      _ ≤ (1 / (1 / 2 : ℝ)) * (ceMu.real S) ^ (1 / (10 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_ge (by norm_num)

private lemma card_bad_target_ge_nineteen {S : Set ℝ} (hS : IsUnionOfIntervals 6 S) :
    19 ≤ (Finset.univ.filter fun m : Fin 59 ↦
      (1 / 5 : ℝ) < (ceMuStar m).real (symmDiff S (ceSStar m))).card := by
  classical
  have (m : Fin 59) : IsProbabilityMeasure (ceMuStar m) := isProbabilityMeasure_ceMuStar m
  let missedPos : Finset (Fin 60) := Finset.univ.filter fun i : Fin 60 ↦ posPt i ∉ S
  by_cases hmiss : 18 ≤ missedPos.card
  · have hall (m : Fin 59) : (1 / 5 : ℝ) < (ceMuStar m).real (symmDiff S (ceSStar m)) := by
      let A : Set ℝ := ↑(missedPos.image posPt)
      have hA_sub : A ⊆ symmDiff S (ceSStar m) := by
        intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        exact Set.mem_symmDiff.mpr (Or.inr ⟨posPt_mem_ceSStar m i, (Finset.mem_filter.mp hi).2⟩)
      have hA_real : (ceMuStar m).real A = (missedPos.card : ℝ) * (7 / 600) := by
        rw [show A = ⋃ i ∈ missedPos, ({posPt i} : Set ℝ) by ext x; simp [A, eq_comm],
          measureReal_biUnion_finset (fun i _ j _ hne ↦ by
            simpa using fun h ↦ hne (posPt_injective h))
            (fun _ _ ↦ measurableSet_singleton _)]
        simp [ceMuStar_real_singleton_posPt, Finset.sum_const, nsmul_eq_mul]
      have hcard_r : (18 : ℝ) ≤ (missedPos.card : ℝ) := by exact_mod_cast hmiss
      calc (1 / 5 : ℝ) < (missedPos.card : ℝ) * (7 / 600) := by linarith
        _ = (ceMuStar m).real A := hA_real.symm
        _ ≤ (ceMuStar m).real (symmDiff S (ceSStar m)) :=
            measureReal_mono hA_sub (measure_ne_top _ _)
    have hfilt : (Finset.univ.filter fun m : Fin 59 ↦
        (1 / 5 : ℝ) < (ceMuStar m).real (symmDiff S (ceSStar m))) = Finset.univ := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hall m
    rw [hfilt, Finset.card_univ, Fintype.card_fin]; omega
  · have hmiss_le : missedPos.card ≤ 17 := by omega
    let missedGap : Finset (Fin 59) := Finset.univ.filter fun j : Fin 59 ↦ gapPt j ∉ S
    let adjGaps : Fin 60 → Finset (Fin 59) := fun i ↦
      Finset.univ.filter fun j : Fin 59 ↦ j.1 = i.1 ∨ j.1 + 1 = i.1
    let goodSplit : Finset (Fin 59) := Finset.univ.filter fun j : Fin 59 ↦
      posPt ⟨j.1, Nat.lt_succ_of_lt j.2⟩ ∈ S ∧ posPt ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩ ∈ S ∧
        gapPt j ∉ S
    have hsub_gap : missedGap ⊆ missedPos.biUnion adjGaps ∪ goodSplit := by
      intro j hj; have hj_not : gapPt j ∉ S := (Finset.mem_filter.mp hj).2
      by_cases hL : posPt ⟨j.1, Nat.lt_succ_of_lt j.2⟩ ∈ S
      · by_cases hR : posPt ⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩ ∈ S
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL, hR, hj_not⟩)
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨⟨j.1 + 1, Nat.add_lt_add_right j.2 1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩)
    have hadj_le (i : Fin 60) : (adjGaps i).card ≤ 2 := by
      have hsub2 : adjGaps i ⊆ (Finset.univ.filter fun j : Fin 59 ↦ j.1 = i.1) ∪
          (Finset.univ.filter fun j : Fin 59 ↦ j.1 + 1 = i.1) := by
        intro j hj; rcases (Finset.mem_filter.mp hj).2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
      have hc1 : (Finset.univ.filter fun j : Fin 59 ↦ j.1 = i.1).card ≤ 1 :=
        Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ Fin.ext
          ((Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₂).2.symm)
      have hc2 : (Finset.univ.filter fun j : Fin 59 ↦ j.1 + 1 = i.1).card ≤ 1 :=
        Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ Fin.ext (by
          have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2; omega)
      exact (Finset.card_le_card hsub2).trans ((Finset.card_union_le _ _).trans (by omega))
    obtain ⟨I, hI, hS_eq⟩ := hS
    have hgood_le : goodSplit.card ≤ 6 := by
      choose c hc using fun j : ↥goodSplit ↦
        Set.mem_iUnion.mp (hS_eq ▸ (Finset.mem_filter.mp j.2).2.1)
      have hc_inj : Function.Injective c := by
        intro j₁ j₂ heq; by_contra hne
        wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
        · exact this heq.symm (Ne.symm hne)
            (lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ hne (Subtype.ext h.symm))
        have h1_le : posPt ⟨j₁.1.1, Nat.lt_succ_of_lt j₁.1.2⟩ ≤ gapPt j₁.1 := by
          dsimp [posPt, gapPt]; linarith
        have h2_le : gapPt j₁.1 ≤ posPt ⟨j₂.1.1, Nat.lt_succ_of_lt j₂.1.2⟩ := by
          dsimp [posPt, gapPt]
          have : (j₁.1.1 : ℝ) + 1 ≤ (j₂.1.1 : ℝ) := by exact_mod_cast hlt
          linarith
        have hgap_in : gapPt j₁.1 ∈ I (c j₁) :=
          (hI (c j₁)).out (hc j₁) (heq ▸ hc j₂) ⟨h1_le, h2_le⟩
        exact (Finset.mem_filter.mp j₁.2).2.2.2 (hS_eq ▸ Set.mem_iUnion.mpr ⟨c j₁, hgap_in⟩)
      simpa using Fintype.card_le_of_injective c hc_inj
    have hmg_le : missedGap.card ≤ 40 := by
      have hbu : (missedPos.biUnion adjGaps).card ≤ 34 :=
        (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun i _ ↦ hadj_le i).trans (by
          simp [Finset.sum_const]; omega))
      exact (Finset.card_le_card hsub_gap).trans ((Finset.card_union_le _ _).trans (by omega))
    have hkept_sub : Finset.univ \ missedGap ⊆ Finset.univ.filter fun m : Fin 59 ↦
        (1 / 5 : ℝ) < (ceMuStar m).real (symmDiff S (ceSStar m)) := by
      intro m hm
      have hm_in : gapPt m ∈ S := by
        by_contra hnot
        exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
      have hm_notS : gapPt m ∉ ceSStar m := fun h ↦ (gapPt_mem_ceSStar_iff m m).mp h rfl
      have hsing_sub : ({gapPt m} : Set ℝ) ⊆ symmDiff S (ceSStar m) :=
        Set.singleton_subset_iff.mpr (Set.mem_symmDiff.mpr (Or.inl ⟨hm_in, hm_notS⟩))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      calc (1 / 5 : ℝ) < 3 / 10 := by norm_num
        _ = (ceMuStar m).real {gapPt m} := (ceMuStar_real_singleton_gapPt m).symm
        _ ≤ (ceMuStar m).real (symmDiff S (ceSStar m)) :=
            measureReal_mono hsing_sub (measure_ne_top _ _)
    have hkept_card : 19 ≤ (Finset.univ \ missedGap).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    exact hkept_card.trans (Finset.card_le_card hkept_sub)

end FiftyNineGapConstruction

/-! ### Section 3: Disproofs of Original Interval-Count and Iteration-Count Bounds -/

section Counterexamples

private lemma measurePreserving_pi_comp_emb {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {ι' ι : Type*} [Fintype ι'] [Fintype ι]
    (e : ι' ↪ ι) :
    MeasurePreserving (fun x : ι → α ↦ fun i' : ι' ↦ x (e i'))
      (Measure.pi fun _ : ι ↦ μ) (Measure.pi fun _ : ι' ↦ μ) where
  measurable := Measurable.of_eval fun i' ↦ measurable_pi_apply (e i')
  map_eq := by
    classical
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply (Measurable.of_eval fun i' ↦ measurable_pi_apply (e i'))
      (MeasurableSet.univ_pi hs)]
    let t : ι → Set α := fun i ↦ if h : ∃ i' : ι', e i' = i then s h.choose else Set.univ
    have hpre : ((fun x : ι → α ↦ fun i' : ι' ↦ x (e i')) ⁻¹' Set.univ.pi s) = Set.univ.pi t := by
      ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, t]
      constructor
      · intro hx i; split_ifs with h
        · have h1 : x (e h.choose) ∈ s h.choose := hx h.choose
          rwa [h.choose_spec] at h1
        · exact Set.mem_univ _
      · intro hx i'
        have hex : ∃ j : ι', e j = e i' := ⟨i', rfl⟩
        have hxi := hx (e i'); simp only [hex, ↓reduceDIte] at hxi
        rwa [e.injective hex.choose_spec] at hxi
    rw [hpre, Measure.pi_pi]
    symm
    refine Finset.prod_bij_ne_one (fun i' _ _ ↦ e i') (fun _ _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ _ _ h ↦ e.injective h) (fun i _ hne1 ↦ ?_) (fun i' _ _ ↦ ?_)
    · have hex : ∃ j : ι', e j = i := by
        by_contra hnot
        have h1 : t i = Set.univ := by simp [t, hnot]
        exact hne1 (by rw [h1, measure_univ])
      have hti : t i = s hex.choose := by simp only [t, hex, ↓reduceDIte]
      exact ⟨hex.choose, Finset.mem_univ _, fun h1 ↦ hne1 (hti ▸ h1), hex.choose_spec⟩
    · have hex : ∃ j : ι', e j = e i' := ⟨i', rfl⟩
      simp only [t, hex, ↓reduceDIte, e.injective hex.choose_spec]

private lemma measurePreserving_pi_curry_fin {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (k m : ℕ) :
    MeasurePreserving (fun x : Fin k × Fin m → α ↦ fun i j ↦ x (i, j))
      (Measure.pi fun _ : Fin k × Fin m ↦ μ)
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin m ↦ μ) := by
  induction k with
  | zero =>
      have hmeas : Measurable (fun x : Fin 0 × Fin m → α ↦ fun i j ↦ x (i, j)) :=
        Measurable.of_eval fun i ↦ i.elim0
      refine ⟨hmeas, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
      rw [Measure.map_apply hmeas (MeasurableSet.univ_pi fun i ↦ i.elim0)]
      have hpre : ((fun x : Fin 0 × Fin m → α ↦ fun i j ↦ x (i, j)) ⁻¹' Set.univ.pi s) =
          Set.univ := by ext x; simp
      rw [hpre, measure_univ]; simp
  | succ k ih =>
      have hmeas : Measurable (fun x : Fin (k + 1) × Fin m → α ↦ fun i j ↦ x (i, j)) :=
        Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_pi_apply (i, j)
      refine ⟨hmeas, ?_⟩
      let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Fin m → α) 0
      have h_inj : ∀ ν₁ ν₂ : Measure (Fin (k + 1) → Fin m → α),
          Measure.map e₀ ν₁ = Measure.map e₀ ν₂ → ν₁ = ν₂ := by
        intro ν₁ ν₂ hmap
        calc ν₁ = Measure.map (e₀.symm ∘ e₀) ν₁ := by
              rw [show (e₀.symm ∘ e₀) = id from funext e₀.symm_apply_apply, Measure.map_id]
          _ = Measure.map e₀.symm (Measure.map e₀ ν₁) :=
              (Measure.map_map e₀.symm.measurable e₀.measurable).symm
          _ = Measure.map e₀.symm (Measure.map e₀ ν₂) := by rw [hmap]
          _ = ν₂ := by
              rw [Measure.map_map e₀.symm.measurable e₀.measurable,
                show (e₀.symm ∘ e₀) = id from funext e₀.symm_apply_apply, Measure.map_id]
      apply h_inj
      rw [Measure.map_map e₀.measurable hmeas,
        (measurePreserving_piFinSuccAbove
          (fun _ : Fin (k + 1) ↦ Measure.pi fun _ : Fin m ↦ μ) 0).map_eq]
      let e_idx : Fin m ⊕ (Fin k × Fin m) ≃ Fin (k + 1) × Fin m :=
        { toFun := Sum.elim (fun j ↦ (0, j)) (fun p ↦ (p.1.succ, p.2))
          invFun := fun p ↦ Fin.cases (Sum.inl p.2) (fun i ↦ Sum.inr (i, p.2)) p.1
          left_inv := by rintro (j | ⟨i, j⟩) <;> rfl
          right_inv := by rintro ⟨i, j⟩; exact Fin.cases rfl (fun _ ↦ rfl) i }
      have mp1 := (measurePreserving_piCongrLeft (fun _ : Fin (k + 1) × Fin m ↦ μ) e_idx).symm
      have mp2 := measurePreserving_sumPiEquivProdPi
        (X := fun _ : Fin m ⊕ (Fin k × Fin m) ↦ α) (fun _ ↦ μ)
      have mp3 := (MeasurePreserving.id (Measure.pi fun _ : Fin m ↦ μ)).prod ih
      have hfun : (Prod.map id (fun x : Fin k × Fin m → α ↦ fun i j ↦ x (i, j)) ∘
          MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ (Fin k × Fin m) ↦ α) ∘
          (MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1) × Fin m ↦ α) e_idx).symm) =
          e₀ ∘ (fun x : Fin (k + 1) × Fin m → α ↦ fun i j ↦ x (i, j)) := by
        ext x <;> rfl
      rw [← hfun]
      exact (mp3.comp (mp2.comp mp1)).map_eq

private lemma integrable_finset_sum_indicator_one {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι) {B : ι → Set Ω}
    (hB : ∀ i ∈ s, MeasurableSet (B i)) :
    Integrable (fun ω ↦ ∑ i ∈ s, (B i).indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((integrable_const (1 : ℝ)).indicator (hB a (Finset.mem_insert_self a s))).add
        (ih fun i hi ↦ hB i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_indicator_one {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι) {B : ι → Set Ω}
    (hB : ∀ i ∈ s, MeasurableSet (B i)) :
    ∫ ω, ∑ i ∈ s, (B i).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = ∑ i ∈ s, μ.real (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_m : MeasurableSet (B a) := hB a (Finset.mem_insert_self a s)
      have hs_m : ∀ i ∈ s, MeasurableSet (B i) := fun i hi ↦ hB i (Finset.mem_insert_of_mem hi)
      have hint_a : Integrable ((B a).indicator (fun _ ↦ (1 : ℝ))) μ :=
        (integrable_const (1 : ℝ)).indicator ha_m
      have hint_s : Integrable (fun ω ↦ ∑ i ∈ s, (B i).indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
        integrable_finset_sum_indicator_one μ s hs_m
      simp only [Finset.sum_insert ha]
      rw [integral_add hint_a hint_s, ih hs_m]
      congr 1
      change ∫ ω, (B a).indicator (1 : Ω → ℝ) ω ∂μ = μ.real (B a)
      rw [integral_indicator_one ha_m, Measure.real_def]

/-- **Counterexample to `thm:unionsOfIntervalsPAC` with $(k - 1)/\varepsilon + 1$ intervals**:
for $k = 2, s = 1/2, q = 10, \varepsilon = 1/5, \delta = 1/10$, **no** positive-only learner
`L : (Fin n → ℝ) → (Fin n → ℝ) → Set ℝ` outputting at most $(2 - 1)/(1/5) + 1 = 6$ intervals can
achieve $\mu^\star(L(P, U) \triangle S^\star) \le 1/5$ with probability $\ge 1 - 1/10$ across all
$(1/2, 10)$-smooth $(\mu, \mu^\star)$ and $2$-interval closed target sets $S^\star$, for **any**
sample size $n \in \mathbb{N}$. -/
theorem not_pac_learner_six_intervals (n : ℕ)
    (L : (Fin n → ℝ) → (Fin n → ℝ) → Set ℝ)
    (hL_int : ∀ P U : Fin n → ℝ, IsUnionOfIntervals 6 (L P U)) :
    ¬ (∀ (μ μStar : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure μStar]
      (SStar : Set ℝ),
      IsSmoothDistribution (1 / 2) 10 μ μStar →
      IsUnionOfClosedIntervals 2 SStar →
      0 < μStar.real SStar →
      ∃ E : Set ((Fin n → ℝ) × (Fin n → ℝ)), MeasurableSet E ∧
        1 - (1 / 10 : ℝ) ≤
          ((Measure.pi fun _ : Fin n ↦ μStar[|SStar]).prod
            (Measure.pi fun _ : Fin n ↦ μ)).real E ∧
        ∀ p ∈ E, μStar.real (symmDiff (L p.1 p.2) SStar) ≤ 1 / 5) := by
  classical
  intro hall
  have : IsProbabilityMeasure ceMu := isProbabilityMeasure_ceMu
  have (m : Fin 59) : IsProbabilityMeasure (ceMuStar m) := isProbabilityMeasure_ceMuStar m
  have hpos_m (m : Fin 59) : 0 < (ceMuStar m).real (ceSStar m) := by
    rw [ceMuStar_real_ceSStar]; norm_num
  have : IsProbabilityMeasure cePosMu := by
    rw [← cond_ceMuStar_eq_cePosMu 0]
    exact cond_isProbabilityMeasure (fun h0 ↦ by
      have : (ceMuStar 0).real (ceSStar 0) = 0 := by simp [Measure.real_def, h0]
      linarith [hpos_m 0])
  let P_sample : Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (Measure.pi fun _ : Fin n ↦ cePosMu).prod (Measure.pi fun _ : Fin n ↦ ceMu)
  choose E hE_meas hE_prob hE_good using fun m : Fin 59 ↦
    hall ceMu (ceMuStar m) (ceSStar m)
      (isSmoothDistribution_ceMu_ceMuStar m) (isUnionOfClosedIntervals_ceSStar m) (hpos_m m)
  let Bad (m : Fin 59) : Set ((Fin n → ℝ) × (Fin n → ℝ)) := (E m)ᶜ
  have hBad_prob (m : Fin 59) : P_sample.real (Bad m) ≤ 1 / 10 := by
    have hEp : 1 - (1 / 10 : ℝ) ≤ P_sample.real (E m) := by
      simpa [P_sample, cond_ceMuStar_eq_cePosMu m] using hE_prob m
    rw [measureReal_compl (hE_meas m), probReal_univ]; linarith
  have hpt (p : (Fin n → ℝ) × (Fin n → ℝ)) :
      (19 : ℝ) ≤ ∑ m : Fin 59, (Bad m).indicator (fun _ ↦ (1 : ℝ)) p := by
    have h19 := card_bad_target_ge_nineteen (hL_int p.1 p.2)
    have hsub : (Finset.univ.filter fun m : Fin 59 ↦
        (1 / 5 : ℝ) < (ceMuStar m).real (symmDiff (L p.1 p.2) (ceSStar m))) ⊆
        Finset.univ.filter fun m : Fin 59 ↦ p ∈ Bad m := by
      intro m hm; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hpE ↦ ?_⟩
      linarith [(Finset.mem_filter.mp hm).2, hE_good m p hpE]
    have hsum_eq : ∑ m : Fin 59, (Bad m).indicator (fun _ ↦ (1 : ℝ)) p =
        ((Finset.univ.filter fun m : Fin 59 ↦ p ∈ Bad m).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by by_cases hp : p ∈ Bad m <;> simp [hp]
    rw [hsum_eq]
    have hle_r : (19 : ℝ) ≤
        ((Finset.univ.filter fun m : Fin 59 ↦
          (1 / 5 : ℝ) < (ceMuStar m).real (symmDiff (L p.1 p.2) (ceSStar m))).card : ℝ) := by
      exact_mod_cast h19
    exact hle_r.trans (by exact_mod_cast Finset.card_le_card hsub)
  have hint_sum : Integrable (fun p ↦ ∑ m : Fin 59, (Bad m).indicator (fun _ ↦ (1 : ℝ)) p)
      P_sample := by
    induction (Finset.univ : Finset (Fin 59)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((integrable_const (1 : ℝ)).indicator (hE_meas a).compl).add ih
  have hint_le : (19 : ℝ) ≤ 59 / 10 := calc
    (19 : ℝ) = ∫ _ : (Fin n → ℝ) × (Fin n → ℝ), (19 : ℝ) ∂P_sample := by simp
    _ ≤ ∫ p, ∑ m : Fin 59, (Bad m).indicator (fun _ ↦ (1 : ℝ)) p ∂P_sample :=
        integral_mono (integrable_const _) hint_sum hpt
    _ = ∑ m : Fin 59, P_sample.real (Bad m) :=
        integral_finset_sum_indicator_one P_sample Finset.univ fun m _ ↦ (hE_meas m).compl
    _ ≤ ∑ _m : Fin 59, (1 / 10 : ℝ) := Finset.sum_le_sum fun m _ ↦ hBad_prob m
    _ = 59 / 10 := by simp [Finset.sum_const, nsmul_eq_mul]; norm_num
  linarith

/-- **Counterexample to original `alg:unions` with $r = (k - 1)/\varepsilon$**:
for $k = 2, s = 1/2, q = 10, \varepsilon = 1/5, \delta = 1/10$, `greedyUnionOfIntervals 5` fails to
PAC learn $2$-interval closed sets under $(1/2, 10)$-smoothness for **any** sample size $n$. -/
theorem not_greedyUnionOfIntervals_five (n : ℕ) :
    ¬ (∀ (μ μStar : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure μStar]
      (SStar : Set ℝ),
      IsSmoothDistribution (1 / 2) 10 μ μStar →
      IsUnionOfClosedIntervals 2 SStar →
      0 < μStar.real SStar →
      ∃ E : Set ((Fin n → ℝ) × (Fin n → ℝ)), MeasurableSet E ∧
        1 - (1 / 10 : ℝ) ≤
          ((Measure.pi fun _ : Fin n ↦ μStar[|SStar]).prod
            (Measure.pi fun _ : Fin n ↦ μ)).real E ∧
        ∀ p ∈ E, μStar.real (symmDiff (greedyUnionOfIntervals 5 p.1 p.2) SStar) ≤ 1 / 5) :=
  not_pac_learner_six_intervals n (greedyUnionOfIntervals 5)
    (fun P U ↦ isUnionOfIntervals_greedyUnionOfIntervals 5 P U)

/-- **Counterexample to original `alg:piu` with $T = 1/\varepsilon$**:
for $k = 2, s = 1/2, q = 10, \varepsilon = 1/5, \delta = 1/10$, running `algPiu 5` with $T = 5$
batches of $m$ unlabeled samples over `unionOfIntervalsClass 2` always outputs a union of at most
$6$ intervals and therefore fails to PAC learn $2$-interval closed sets under $(1/2, 10)$-smoothness
for **any** sample size $n$ and batch size $m$. -/
theorem not_algPiu_five (n m : ℕ) :
    ¬ (∀ (μ μStar : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure μStar]
      (SStar : Set ℝ),
      IsSmoothDistribution (1 / 2) 10 μ μStar →
      IsUnionOfClosedIntervals 2 SStar →
      0 < μStar.real SStar →
      ∃ E : Set ((Fin n → ℝ) × (Fin 5 → Fin m → ℝ)), MeasurableSet E ∧
        1 - (1 / 10 : ℝ) ≤
          ((Measure.pi fun _ : Fin n ↦ μStar[|SStar]).prod
            (Measure.pi fun _ : Fin 5 ↦ Measure.pi fun _ : Fin m ↦ μ)).real E ∧
        ∀ p ∈ E,
          μStar.real (symmDiff (algPiu 5 (unionOfIntervalsClass 2) p.1 p.2) SStar) ≤ 1 / 5) := by
  intro hall
  let N := max n (5 * m)
  let embP : Fin n ↪ Fin N :=
    ⟨fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_max_left _ _)⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let embU : Fin 5 × Fin m ↪ Fin N :=
    ⟨fun p ↦ ⟨p.1.1 * m + p.2.1, by
      have ht : p.1.1 ≤ 4 := Nat.lt_succ_iff.mp p.1.2
      have hmul : p.1.1 * m + p.2.1 < 5 * m := by nlinarith [p.2.2]
      exact Nat.lt_of_lt_of_le hmul (le_max_right _ _)⟩,
     fun ⟨t₁, j₁⟩ ⟨t₂, j₂⟩ h ↦ by
       have hval : t₁.1 * m + j₁.1 = t₂.1 * m + j₂.1 := Fin.mk.inj h
       have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by subst hm0; exact j₁.elim0
       have hq : t₁.1 = t₂.1 := by
         have h1 := congrArg (· / m) hval
         rw [Nat.mul_comm t₁.1 m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt j₁.2,
           Nat.mul_comm t₂.1 m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt j₂.2] at h1
         omega
       have hr : j₁.1 = j₂.1 := by
         have h2 := congrArg (· % m) hval
         rw [Nat.mul_add_mod', Nat.mod_eq_of_lt j₁.2,
           Nat.mul_add_mod', Nat.mod_eq_of_lt j₂.2] at h2
         exact h2
       exact Prod.ext (Fin.ext hq) (Fin.ext hr)⟩
  let projP : (Fin N → ℝ) → Fin n → ℝ := fun P i ↦ P (embP i)
  let projU : (Fin N → ℝ) → Fin 5 → Fin m → ℝ := fun U t j ↦ U (embU (t, j))
  let L : (Fin N → ℝ) → (Fin N → ℝ) → Set ℝ := fun P U ↦
    algPiu 5 (unionOfIntervalsClass 2) (projP P) (projU U)
  refine not_pac_learner_six_intervals N L
    (fun P U ↦ isUnionOfIntervals_six_algPiu_five _ _) ?_
  intro μ μStar _ _ SStar hsmooth hS_int hS_pos
  obtain ⟨E, hE_meas, hE_prob, hE_good⟩ := hall μ μStar SStar hsmooth hS_int hS_pos
  have hS_ne : μStar SStar ≠ 0 := fun h0 ↦ by
    have : μStar.real SStar = 0 := by simp [Measure.real_def, h0]
    linarith
  have : IsProbabilityMeasure μStar[|SStar] := cond_isProbabilityMeasure hS_ne
  let f : (Fin N → ℝ) × (Fin N → ℝ) → (Fin n → ℝ) × (Fin 5 → Fin m → ℝ) :=
    fun p ↦ (projP p.1, projU p.2)
  have hf_meas : Measurable f := by
    dsimp only [f, projP, projU]
    exact (Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
      (Measurable.of_eval fun t ↦ Measurable.of_eval fun j ↦
        (measurable_pi_apply _).comp measurable_snd)
  have mp_projP : MeasurePreserving projP
      (Measure.pi fun _ : Fin N ↦ μStar[|SStar]) (Measure.pi fun _ : Fin n ↦ μStar[|SStar]) :=
    measurePreserving_pi_comp_emb μStar[|SStar] embP
  have mp_projU : MeasurePreserving projU
      (Measure.pi fun _ : Fin N ↦ μ) (Measure.pi fun _ : Fin 5 ↦ Measure.pi fun _ : Fin m ↦ μ) :=
    (measurePreserving_pi_curry_fin μ 5 m).comp (measurePreserving_pi_comp_emb μ embU)
  have mp_f : MeasurePreserving f
      ((Measure.pi fun _ : Fin N ↦ μStar[|SStar]).prod (Measure.pi fun _ : Fin N ↦ μ))
      ((Measure.pi fun _ : Fin n ↦ μStar[|SStar]).prod
        (Measure.pi fun _ : Fin 5 ↦ Measure.pi fun _ : Fin m ↦ μ)) :=
    mp_projP.prod mp_projU
  refine ⟨f ⁻¹' E, hE_meas.preimage hf_meas, ?_, fun p hp ↦ hE_good (f p) hp⟩
  rw [Measure.real_def, mp_f.measure_preimage hE_meas.nullMeasurableSet, ← Measure.real_def]
  exact hE_prob

end Counterexamples

end Papers.arxiv_2602_12534

end
