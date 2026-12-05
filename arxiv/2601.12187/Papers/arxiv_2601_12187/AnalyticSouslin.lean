module

/- Source paper attribution (adapted work):
   Adapted from: Rafał Filipów, Adam Kwela, and Paolo Leonetti,
   "Sets of Ramsey-limit points and IP-limit points", arXiv:2601.12187 (v1),
   https://arxiv.org/abs/2601.12187 (DOI: https://doi.org/10.1090/proc/17799).
   Copyright (c) 2026 Rafał Filipów, Adam Kwela, and Paolo Leonetti. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2601_12187.Convergence

import TauCeti.MeasureTheory.Constructions.Polish.Analytic

/-!
# Analyticity of Limit-Point Sets and Souslin Schemes

This module establishes the descriptive set-theoretic ingredients needed for the characterization
of sets of `ρ`-limit points in Polish spaces under standard Lean axioms:

1. **Analyticity of `ρ`-limit point sets**: if the domain `ℱ ⊆ [Ω]^ω` is analytic and
   `ρ : ℱ → [Ψ]^ω` is Borel measurable, then `ρ.limitPoints x` is analytic in any Polish space `X`,
   and hence `ρ.limitPointsFamily X` is contained in the class of analytic subsets of `X`.
2. **Baire space prefixes and Souslin schemes**: finite prefixes `baireInit`, zero-padded extensions
   `bairePadZero`, cylinder sets `baireCyl`, and closed monotone Souslin schemes representing
   nonempty analytic subsets of Polish and Polish metric spaces.

## Main declarations

- `Papers.arxiv_2601_12187.PartitionRegularFun.analyticSet_limitPoints`
- `Papers.arxiv_2601_12187.PartitionRegularFun.limitPointsFamily_subset_analyticSet`
- `Papers.arxiv_2601_12187.baireInit`, `Papers.arxiv_2601_12187.bairePadZero`,
  `Papers.arxiv_2601_12187.baireCyl`
- `Papers.arxiv_2601_12187.exists_souslinScheme_of_analyticSet`,
  `Papers.arxiv_2601_12187.exists_metric_souslinScheme_of_analyticSet`

## Source correspondence

- :
  `Papers.arxiv_2601_12187.PartitionRegularFun.analyticSet_limitPoints`,
  `Papers.arxiv_2601_12187.PartitionRegularFun.limitPointsFamily_subset_analyticSet`
- :
  `Papers.arxiv_2601_12187.baireInit`, `Papers.arxiv_2601_12187.bairePadZero`,
  `Papers.arxiv_2601_12187.baireCyl`,
  `Papers.arxiv_2601_12187.exists_souslinScheme_of_analyticSet`,
  `Papers.arxiv_2601_12187.exists_metric_souslinScheme_of_analyticSet`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12187

open Topology

/-! ### Analyticity of `ρ`-limit point sets -/

namespace PartitionRegularFun

/-- If `ρ.domain` is an analytic subset of `InfiniteSubset Ω` and `ρ.toFun` is Borel measurable,
then the set `ρ.limitPoints x` is analytic in the Polish space `X` for every `x : Ψ → X`. -/
theorem analyticSet_limitPoints
    {X Ω Ψ : Type*} [TopologicalSpace X] [PolishSpace X]
    [Countable Ω] [Countable Ψ] {ρ : PartitionRegularFun Ω Ψ}
    (hℱ : MeasureTheory.AnalyticSet ρ.domain) (hρ : Measurable ρ.toFun) (x : Ψ → X) :
    MeasureTheory.AnalyticSet (ρ.limitPoints x) := by
  classical
  have : Infinite Ψ := ρ.infinite_codomain
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  choose M hM hMeq using fun s : Ψ ↦
    MeasurableSpace.measurableSet_comap.mp
      (hρ (InfiniteSubset.isOpen_setOf_notMem s).measurableSet)
  let D : Finset Ω → Ψ → Set (InfiniteSubset Ω) :=
    fun K s ↦ ρ.domain ∩ (fun F : InfiniteSubset Ω ↦ F.sdiffFinset K) ⁻¹' M s
  have hD : ∀ K s, MeasureTheory.AnalyticSet (D K s) := fun K s ↦
    hℱ.inter_measurableSet ((InfiniteSubset.measurable_sdiffFinset K) (hM s))
  have hD_iff : ∀ (K : Finset Ω) (s : Ψ) (F : InfiniteSubset Ω) (hF : F ∈ ρ.domain),
      F ∈ D K s ↔ s ∉ ρ.toFun (ρ.sdiffSub ⟨F, hF⟩ K) := by
    intro K s F hF
    change (F ∈ ρ.domain ∧ F.sdiffFinset K ∈ M s) ↔ s ∉ ρ.toFun (ρ.sdiffSub ⟨F, hF⟩ K)
    rw [← ρ.coe_sdiffSub ⟨F, hF⟩ K]
    have hpre : ρ.sdiffSub ⟨F, hF⟩ K ∈ Subtype.val ⁻¹' M s ↔
        s ∉ ρ.toFun (ρ.sdiffSub ⟨F, hF⟩ K) := by
      simpa using Set.ext_iff.mp (hMeq s) (ρ.sdiffSub ⟨F, hF⟩ K)
    exact ⟨fun ⟨_, hm⟩ ↦ hpre.mp hm, fun hs ↦ ⟨hF, hpre.mpr hs⟩⟩
  let A : Set (X × InfiniteSubset Ω) :=
    ⋂ n : ℕ, ⋃ K : Finset Ω, ⋂ s : Ψ,
      ((Set.univ : Set X) ×ˢ D K s) ∪
        (Metric.ball (x s) ((2 : ℝ) ^ (-(n : ℤ))) ×ˢ ρ.domain)
  have hA : MeasureTheory.AnalyticSet A :=
    MeasureTheory.AnalyticSet.iInter fun n ↦
      MeasureTheory.AnalyticSet.iUnion fun K ↦
        MeasureTheory.AnalyticSet.iInter fun s ↦
          (isOpen_univ.measurableSet.analyticSet.prod (hD K s)).union
            (Metric.isOpen_ball.measurableSet.analyticSet.prod hℱ)
  have hEq : ρ.limitPoints x = Prod.fst '' A := by
    ext p
    simp only [mem_limitPoints_iff, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right]
    refine ⟨?_, ?_⟩
    · rintro ⟨F, hF⟩
      refine ⟨F.1, Set.mem_iInter.mpr fun n ↦ Set.mem_iUnion.mpr ?_⟩
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) :=
        zpow_pos (by norm_num : (0 : ℝ) < 2) (-(n : ℤ))
      obtain ⟨K, hK⟩ := (ρ.tendstoSubseq_iff.mp hF) (Metric.ball p ((2 : ℝ) ^ (-(n : ℤ))))
        (Metric.ball_mem_nhds p hpos)
      refine ⟨K, Set.mem_iInter.mpr fun s ↦ ?_⟩
      by_cases hs : s ∈ ρ.toFun (ρ.sdiffSub F K)
      · refine Or.inr ⟨?_, F.2⟩
        rw [Metric.mem_ball, dist_comm]
        exact Metric.mem_ball.mp (hK s hs)
      · exact Or.inl ⟨Set.mem_univ p, (hD_iff K s F.1 F.2).mpr hs⟩
    · rintro ⟨F, hFA⟩
      have hF : F ∈ ρ.domain := by
        obtain ⟨K₀, hK₀⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hFA 0)
        rcases Set.mem_iInter.mp hK₀ (Classical.arbitrary Ψ) with h1 | h2
        · exact h1.2.1
        · exact h2.2
      refine ⟨⟨F, hF⟩, (ρ.tendstoSubseq_iff).mpr fun U hU ↦ ?_⟩
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      obtain ⟨K, hK⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hFA n)
      refine ⟨K, fun s hs ↦ hball ?_⟩
      rcases Set.mem_iInter.mp hK s with ⟨_, hDs⟩ | ⟨hpball, _⟩
      · exact False.elim (((hD_iff K s F hF).mp hDs) hs)
      · rw [Metric.mem_ball, dist_comm]
        have hp : dist p (x s) < (1 / 2 : ℝ) ^ n := by
          simpa [zpow_neg, zpow_natCast, one_div, inv_pow] using Metric.mem_ball.mp hpball
        exact hp.trans hn
  rw [hEq]
  exact hA.image_fst

/-- If `ρ.domain` is analytic and `ρ.toFun` is Borel measurable, then every set in
`ρ.limitPointsFamily X` is analytic in the Polish space `X`. -/
theorem limitPointsFamily_subset_analyticSet
    {X Ω Ψ : Type*} [TopologicalSpace X] [PolishSpace X]
    [Countable Ω] [Countable Ψ] {ρ : PartitionRegularFun Ω Ψ}
    (hℱ : MeasureTheory.AnalyticSet ρ.domain) (hρ : Measurable ρ.toFun) :
    ρ.limitPointsFamily X ⊆ {A : Set X | MeasureTheory.AnalyticSet A} := by
  intro A hA
  rw [mem_limitPointsFamily_iff] at hA
  rcases hA with ⟨x, rfl⟩ | rfl
  · exact analyticSet_limitPoints hℱ hρ x
  · exact MeasureTheory.analyticSet_empty

end PartitionRegularFun

/-! ### Baire space prefixes and Souslin schemes -/

section BairePrefixes

/-- Finite prefix `x ↾ n` of length `n` of a sequence `x : ℕ → ℕ`, represented as a `List ℕ`. -/
def baireInit (x : ℕ → ℕ) (n : ℕ) : List ℕ := List.ofFn (fun i : Fin n ↦ x i)

lemma baireInit_def (x : ℕ → ℕ) (n : ℕ) :
    baireInit x n = List.ofFn (fun i : Fin n ↦ x i) := by rfl

@[simp, grind =]
lemma length_baireInit (x : ℕ → ℕ) (n : ℕ) : (baireInit x n).length = n := by simp [baireInit]

@[simp, grind =]
lemma baireInit_zero (x : ℕ → ℕ) : baireInit x 0 = [] := by simp [baireInit]

@[simp, grind =]
lemma baireInit_succ (x : ℕ → ℕ) (n : ℕ) :
    baireInit x (n + 1) = baireInit x n ++ [x n] := by
  rw [baireInit_def, List.ofFn_succ', List.concat_eq_append]; rfl

@[simp, grind =]
lemma getElem_baireInit (x : ℕ → ℕ) {n i : ℕ} (hi : i < (baireInit x n).length) :
    (baireInit x n)[i] = x i := by simp [baireInit]

/-- Two Baire prefixes of length `n` agree iff the sequences agree on all indices `< n`. -/
lemma baireInit_eq_iff {x y : ℕ → ℕ} {n : ℕ} :
    baireInit x n = baireInit y n ↔ ∀ i < n, x i = y i := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · have hi₁ : i < (baireInit x n).length := by simpa using hi
    have hi₂ : i < (baireInit y n).length := by simpa using hi
    calc
      x i = (baireInit x n)[i]'hi₁ := (getElem_baireInit x hi₁).symm
      _ = (baireInit y n)[i]'hi₂ := by simp [h]
      _ = y i := getElem_baireInit y hi₂
  · refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    have hi : i < n := by simpa using hi₁
    simp [h i hi]

/-- Longer prefixes extend shorter prefixes: `m ≤ n → baireInit x m <+: baireInit x n`. -/
lemma baireInit_prefix_of_le (x : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) :
    baireInit x m <+: baireInit x n := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp h
    exact List.prefix_rfl
  | succ n ih =>
    rcases Nat.le_succ_iff.mp h with hle | rfl
    · exact (ih hle).trans (by rw [baireInit_succ]; exact List.prefix_append _ _)
    · exact List.prefix_rfl

/-- Equal Baire prefixes of the same sequence have equal lengths. -/
lemma baireInit_inj_length {x : ℕ → ℕ} {m n : ℕ} (h : baireInit x m = baireInit x n) :
    m = n := by
  simpa using congrArg List.length h

/-- Zero-padded Baire sequence `s ^ 0^∞ : ℕ → ℕ` extending `s : List ℕ` by zeros. -/
def bairePadZero (s : List ℕ) : ℕ → ℕ := fun i ↦ s.getD i 0

lemma bairePadZero_def (s : List ℕ) : bairePadZero s = fun i ↦ s.getD i 0 := by rfl

@[simp, grind =]
lemma bairePadZero_apply (s : List ℕ) (i : ℕ) : bairePadZero s i = s.getD i 0 := by rfl

@[simp, grind =]
lemma baireInit_bairePadZero (s : List ℕ) : baireInit (bairePadZero s) s.length = s := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]

/-- If `s <+: t`, then restricting `bairePadZero t` to `s.length` recovers `s`. -/
lemma baireInit_bairePadZero_of_prefix {s t : List ℕ} (h : s <+: t) :
    baireInit (bairePadZero t) s.length = s := by
  obtain ⟨r, rfl⟩ := h
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hi_s : i < s.length := by simpa using hi₁
  have hi_sr : i < (s ++ r).length := Nat.lt_of_lt_of_le hi_s (by simp)
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_sr,
    List.getElem_append_left hi_s]

/-- If `s <+: t`, then `s` is a prefix of `baireInit (bairePadZero t) s.length`. -/
lemma prefix_baireInit_bairePadZero_of_prefix {s t : List ℕ} (h : s <+: t) :
    s <+: baireInit (bairePadZero t) s.length := by
  rw [baireInit_bairePadZero_of_prefix h]

/-- Cylinder set in Baire space `ℕ → ℕ` of sequences extending `s : List ℕ`. -/
def baireCyl (s : List ℕ) : Set (ℕ → ℕ) := {x : ℕ → ℕ | baireInit x s.length = s}

lemma baireCyl_def (s : List ℕ) : baireCyl s = {x : ℕ → ℕ | baireInit x s.length = s} := by rfl

@[simp, grind =]
lemma mem_baireCyl_iff {s : List ℕ} {x : ℕ → ℕ} :
    x ∈ baireCyl s ↔ baireInit x s.length = s := Iff.rfl

/-- Every finite sequence `s : List ℕ` has `bairePadZero s` inside its cylinder `baireCyl s`. -/
lemma bairePadZero_mem_baireCyl (s : List ℕ) : bairePadZero s ∈ baireCyl s :=
  baireInit_bairePadZero s

/-- Every Baire cylinder `baireCyl s` is nonempty. -/
lemma baireCyl_nonempty (s : List ℕ) : (baireCyl s).Nonempty :=
  ⟨bairePadZero s, bairePadZero_mem_baireCyl s⟩

/-- Cylinder sets are antitone under list prefixes: `s <+: t → baireCyl t ⊆ baireCyl s`. -/
lemma baireCyl_mono_prefix {s t : List ℕ} (h : s <+: t) : baireCyl t ⊆ baireCyl s := by
  intro x hx
  rw [mem_baireCyl_iff] at hx ⊢
  have hpre : baireInit x s.length <+: t := by
    simpa [hx] using baireInit_prefix_of_le x h.length_le
  obtain ⟨r₁, hr₁⟩ := h
  obtain ⟨r₂, hr₂⟩ := hpre
  have htake := congrArg (List.take s.length) (hr₂.trans hr₁.symm)
  simpa [List.take_left' (length_baireInit x s.length), List.take_left] using htake

/-- Identification of `baireCyl (baireInit x n)` with `PiNat.cylinder x n`. -/
lemma baireCyl_baireInit_eq_cylinder (x : ℕ → ℕ) (n : ℕ) :
    baireCyl (baireInit x n) = PiNat.cylinder x n := by
  ext y
  rw [mem_baireCyl_iff, length_baireInit, baireInit_eq_iff, PiNat.mem_cylinder_iff]

end BairePrefixes

section SouslinScheme

/-- Every nonempty analytic subset `C` of a Polish space `X` admits a closed monotone Souslin
scheme `(scheme, branchPt)` representing `C` with vanishing-neighborhood fibers. -/
theorem exists_souslinScheme_of_analyticSet
    {X : Type*} [TopologicalSpace X] [PolishSpace X] {C : Set X}
    (hC : MeasureTheory.AnalyticSet C) (hne : C.Nonempty) :
    ∃ (scheme : List ℕ → Set X) (branchPt : (ℕ → ℕ) → X),
      (∀ s : List ℕ, (scheme s).Nonempty ∧ IsClosed (scheme s)) ∧
      (∀ ⦃s t : List ℕ⦄, s <+: t → scheme t ⊆ scheme s) ∧
      (∀ x : ℕ → ℕ, (⋂ n : ℕ, scheme (baireInit x n)) = {branchPt x}) ∧
      (⋃ x : ℕ → ℕ, ⋂ n : ℕ, scheme (baireInit x n)) = C ∧
      Set.range branchPt = C ∧
      (∀ s : List ℕ, branchPt (bairePadZero s) ∈ scheme s) ∧
      (∀ (x : ℕ → ℕ) (U : Set X), U ∈ 𝓝 (branchPt x) → ∃ n : ℕ, scheme (baireInit x n) ⊆ U) := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
  obtain ⟨β, _, _, f, hf_cont, hf_range⟩ :=
    MeasureTheory.analyticSet_iff_exists_polishSpace_range.mp hC
  have hβ_ne : Nonempty β :=
    let ⟨_, hc⟩ := hne; ⟨(hf_range ▸ hc).choose⟩
  obtain ⟨h, hh_cont, hh_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
  let g : (ℕ → ℕ) → X := f ∘ h
  have hg_cont : Continuous g := hf_cont.comp hh_cont
  have hg_range : Set.range g = C := by
    rw [Set.range_comp, hh_surj.range_eq, Set.image_univ, hf_range]
  let scheme : List ℕ → Set X := fun s ↦ closure (g '' baireCyl s)
  have h1 : ∀ s : List ℕ, (scheme s).Nonempty ∧ IsClosed (scheme s) := fun s ↦
    ⟨⟨g (bairePadZero s), subset_closure (Set.mem_image_of_mem g (bairePadZero_mem_baireCyl s))⟩,
      isClosed_closure⟩
  have h2 : ∀ ⦃s t : List ℕ⦄, s <+: t → scheme t ⊆ scheme s := fun _ _ hst ↦
    closure_mono (Set.image_mono (baireCyl_mono_prefix hst))
  have h6 : ∀ s : List ℕ, g (bairePadZero s) ∈ scheme s := fun s ↦
    subset_closure (Set.mem_image_of_mem g (bairePadZero_mem_baireCyl s))
  have h7 : ∀ (x : ℕ → ℕ) (U : Set X), U ∈ 𝓝 (g x) → ∃ n : ℕ, scheme (baireInit x n) ⊆ U := by
    intro x U hU
    obtain ⟨K, hKnhds, hKclosed, hKU⟩ := exists_mem_nhds_isClosed_subset hU
    obtain ⟨V, hVK, hVopen, hxV⟩ :=
      mem_nhds_iff.mp (hg_cont.continuousAt.preimage_mem_nhds hKnhds)
    obtain ⟨W, ⟨y, n, rfl⟩, hxW, hWV⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ ↦ ℕ)).exists_subset_of_mem_open hxV hVopen
    have hcyl : baireCyl (baireInit x n) = PiNat.cylinder y n := by
      rw [baireCyl_baireInit_eq_cylinder, PiNat.mem_cylinder_iff_eq.mp hxW]
    refine ⟨n, (closure_minimal ?_ hKclosed).trans hKU⟩
    rw [hcyl, Set.image_subset_iff]
    exact hWV.trans hVK
  have h3 : ∀ x : ℕ → ℕ, (⋂ n : ℕ, scheme (baireInit x n)) = {g x} := by
    intro x
    apply Set.Subset.antisymm
    · intro y hy
      rw [Set.mem_singleton_iff]
      by_contra hne_xy
      obtain ⟨n, hn⟩ := h7 x {y}ᶜ (isOpen_compl_singleton.mem_nhds (Ne.symm hne_xy))
      exact (hn (Set.mem_iInter.mp hy n)) rfl
    · intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      refine Set.mem_iInter.mpr fun n ↦ subset_closure (Set.mem_image_of_mem g ?_)
      rw [baireCyl_baireInit_eq_cylinder]
      exact PiNat.self_mem_cylinder x n
  have h4 : (⋃ x : ℕ → ℕ, ⋂ n : ℕ, scheme (baireInit x n)) = C :=
    (Set.iUnion_congr h3).trans ((Set.iUnion_singleton_eq_range g).trans hg_range)
  exact ⟨scheme, g, h1, h2, h3, h4, hg_range, h6, h7⟩

/-- Metric refinement of `exists_souslinScheme_of_analyticSet`: in a Polish metric space, the
diameters `Metric.diam (scheme (baireInit x n))` tend to `0` along every branch `x : ℕ → ℕ`. -/
theorem exists_metric_souslinScheme_of_analyticSet
    {X : Type*} [MetricSpace X] [PolishSpace X] {C : Set X}
    (hC : MeasureTheory.AnalyticSet C) (hne : C.Nonempty) :
    ∃ (scheme : List ℕ → Set X) (branchPt : (ℕ → ℕ) → X),
      (∀ s : List ℕ, (scheme s).Nonempty ∧ IsClosed (scheme s)) ∧
      (∀ ⦃s t : List ℕ⦄, s <+: t → scheme t ⊆ scheme s) ∧
      (∀ x : ℕ → ℕ, (⋂ n : ℕ, scheme (baireInit x n)) = {branchPt x}) ∧
      (⋃ x : ℕ → ℕ, ⋂ n : ℕ, scheme (baireInit x n)) = C ∧
      Set.range branchPt = C ∧
      (∀ s : List ℕ, branchPt (bairePadZero s) ∈ scheme s) ∧
      (∀ (x : ℕ → ℕ) (U : Set X), U ∈ 𝓝 (branchPt x) → ∃ n : ℕ, scheme (baireInit x n) ⊆ U) ∧
      (∀ x : ℕ → ℕ,
        Filter.Tendsto (fun n ↦ Metric.diam (scheme (baireInit x n))) Filter.atTop (𝓝 0)) := by
  obtain ⟨scheme, branchPt, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_souslinScheme_of_analyticSet hC hne
  refine ⟨scheme, branchPt, h1, h2, h3, h4, h5, h6, h7, fun x ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := h7 x (Metric.ball (branchPt x) (ε / 3))
    (Metric.ball_mem_nhds (branchPt x) (by positivity))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsub : scheme (baireInit x n) ⊆ Metric.ball (branchPt x) (ε / 3) :=
    (h2 (baireInit_prefix_of_le x hn)).trans hN
  have hdiam_le : Metric.diam (scheme (baireInit x n)) ≤ 2 * (ε / 3) :=
    (Metric.diam_mono hsub Metric.isBounded_ball).trans (Metric.diam_ball (by positivity))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.diam_nonneg]
  linarith

end SouslinScheme

end Papers.arxiv_2601_12187
