module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Roy Hermann,
"Reflection of optimal supports for k-wise independent bits",
arXiv:2609.25595 (v1), https://arxiv.org/abs/2609.25595v1.
Original paper copyright (c) 2026 Roy Hermann, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_25595.OptimalBasis
public import Papers.arxiv_2609_25595.WeightReflection

/-!
# Optimal Support Constancy, Local Transitions, and Exceptional-Point Reflection

For even $k$ with $2 \le k < n$, this module characterizes the unique optimal support of the
count-distribution moment problem outside the finite interior root set
`weightRootSet`, proves that the unique optimal support is locally constant on
every open interval in $(0, 1) \setminus \mathrm{weightRootSet}(n, k)$, and formalizes support
transitions, transition multiplicities, and exceptional parameter reflections:

1. **Intrinsic unique optimal support and uniqueness outside the root set**:
   `IsUniqueOptimalSupport` defines $I \subseteq \{0, \ldots, n\}$ intrinsically
   as the nonzero support of a count distribution $\mu$ that uniquely maximizes $\nu_n$ over all
   feasible count distributions $\nu$ at $(n, k, p)$. Outside `weightRootSet`,
   there is a unique feasible paired basis, its basic weights are strictly positive on $I$, and $I$
   is the unique optimal support. Moreover, `weightRootSet` is invariant under
   $p \mapsto 1 - p$, and the unique optimal support is constant on every open interval disjoint
   from `Papers.arxiv_2609_25595.weightRootSet`.
2. **Local support transitions, transition multiplicity, and exceptional points**:
   `IsSupportTransition` records an interior boundary parameter $d \in (0, 1)$
   whose immediate left-hand and right-hand open intervals carry distinct unique optimal supports
   $I_-$ and $I_+$. Both $I_-$ and $I_+$ are necessarily even-$k$ paired bases of cardinality
   $k + 1$, every transition parameter lies in the finite set `weightRootSet`,
   and `Papers.arxiv_2609_25595.transitionMultiplicity` satisfies
   $|I_- \setminus I_+| = |I_+ \setminus I_-| > 0$.
3. **Reflection of support transitions and exceptional partners**:
   if $I_- \longrightarrow I_+$ is the support transition at $d \in (0, 1)$, then
   $I_+^* \longrightarrow I_-^*$ is the support transition at $1 - d$ with equal transition
   multiplicity $|I_+^* \setminus I_-^*| = |I_- \setminus I_+|$. In particular, $d$ is an
   exceptional point (`IsExceptionalPoint`, multiplicity exceeding $1$) if and
   only if $1 - d$ is an exceptional point.

## Main declarations

* `IsUniqueOptimalSupport`, `isUniqueOptimalSupport_def`,
  `isUniqueOptimalSupport_iff`, `IsUniqueOptimalSupport.eq`,
  `Papers.arxiv_2609_25595.IsPairedBasis.isUniqueOptimalSupport_of_forall_pos`
* `Papers.arxiv_2609_25595.existsUnique_feasible_pairedBasis_of_notMem_weightRootSet`,
  `Papers.arxiv_2609_25595.exists_isUniqueOptimalSupport_of_notMem_weightRootSet`,
  `Papers.arxiv_2609_25595.existsUnique_isUniqueOptimalSupport_of_notMem_weightRootSet`,
  `Papers.arxiv_2609_25595.isPairedBasis_and_pos_of_isUniqueOptimalSupport`
* `Papers.arxiv_2609_25595.one_sub_mem_weightRootSet_iff`,
  `Papers.arxiv_2609_25595.IsUniqueOptimalSupport.reflect_of_notMem_weightRootSet`,
  `Papers.arxiv_2609_25595.isUniqueOptimalSupport_const_on_Ioo`
* `Papers.arxiv_2609_25595.IsSupportTransition`, `Papers.arxiv_2609_25595.isSupportTransition_def`,
  `isSupportTransition_iff`, `IsSupportTransition.unique`,
  `transitionMultiplicity`, `transitionMultiplicity_def`,
  `Papers.arxiv_2609_25595.transitionMultiplicity_apply`,
  `Papers.arxiv_2609_25595.IsExceptionalPoint`, `Papers.arxiv_2609_25595.isExceptionalPoint_def`,
  `Papers.arxiv_2609_25595.isExceptionalPoint_iff`
* `Papers.arxiv_2609_25595.IsSupportTransition.isPairedBasis_left`,
  `Papers.arxiv_2609_25595.IsSupportTransition.isPairedBasis_right`,
  `Papers.arxiv_2609_25595.IsSupportTransition.mem_weightRootSet`,
  `Papers.arxiv_2609_25595.IsSupportTransition.transitionMultiplicity_eq_card_sdiff_swap`,
  `Papers.arxiv_2609_25595.IsSupportTransition.transitionMultiplicity_pos`
* `Papers.arxiv_2609_25595.IsSupportTransition.reflect`,
  `Papers.arxiv_2609_25595.IsSupportTransition.transitionMultiplicity_reflectBasis`,
  `Papers.arxiv_2609_25595.IsSupportTransition.reflect_and_multiplicity`,
  `Papers.arxiv_2609_25595.exists_isSupportTransition_one_sub_iff`,
  `Papers.arxiv_2609_25595.IsExceptionalPoint.mem_weightRootSet`,
  `Papers.arxiv_2609_25595.IsExceptionalPoint.reflect`,
  `Papers.arxiv_2609_25595.isExceptionalPoint_one_sub_iff`,
  `Papers.arxiv_2609_25595.finite_setOf_isSupportTransition`,
  `Papers.arxiv_2609_25595.finite_setOf_isExceptionalPoint`

## Source correspondence

* `reflection-note.tex`, Section 3 (line 130):
  * Uniqueness of the feasible paired basis and strict positivity of its weights outside the finite
    root set:
    `Papers.arxiv_2609_25595.IsUniqueOptimalSupport`,
    `Papers.arxiv_2609_25595.IsPairedBasis.isUniqueOptimalSupport_of_forall_pos`,
    `Papers.arxiv_2609_25595.existsUnique_feasible_pairedBasis_of_notMem_weightRootSet`,
    `Papers.arxiv_2609_25595.exists_isUniqueOptimalSupport_of_notMem_weightRootSet`,
    `Papers.arxiv_2609_25595.existsUnique_isUniqueOptimalSupport_of_notMem_weightRootSet`,
    `Papers.arxiv_2609_25595.isPairedBasis_and_pos_of_isUniqueOptimalSupport`.
  * Constancy of the unique optimal support on each intervening open interval:
    `Papers.arxiv_2609_25595.isUniqueOptimalSupport_const_on_Ioo`.
* `reflection-note.tex`, Section 3 (lines 131 & 139–141):
  * Support transitions $I_- \longrightarrow I_+$, transition multiplicity
    $|I_- \setminus I_+| = |I_+ \setminus I_-|$, and exceptional points:
    `Papers.arxiv_2609_25595.IsSupportTransition`,
    `Papers.arxiv_2609_25595.transitionMultiplicity`,
    `Papers.arxiv_2609_25595.IsExceptionalPoint`,
    `Papers.arxiv_2609_25595.IsSupportTransition.isPairedBasis_left`,
    `Papers.arxiv_2609_25595.IsSupportTransition.isPairedBasis_right`,
    `Papers.arxiv_2609_25595.IsSupportTransition.mem_weightRootSet`,
    `Papers.arxiv_2609_25595.IsSupportTransition.transitionMultiplicity_eq_card_sdiff_swap`,
    `Papers.arxiv_2609_25595.IsSupportTransition.transitionMultiplicity_pos`,
    `Papers.arxiv_2609_25595.finite_setOf_isSupportTransition`,
    `Papers.arxiv_2609_25595.finite_setOf_isExceptionalPoint`.
* `reflection-note.tex`, Section 3, Corollary 3
  (`\label{cor:transition}`, lines 133–142):
  * Reflection of transitions $I_+^* \longrightarrow I_-^*$ at $1 - d$ with preserved multiplicity
    and reflection of exceptional partner points:
    `Papers.arxiv_2609_25595.one_sub_mem_weightRootSet_iff`,
    `Papers.arxiv_2609_25595.IsUniqueOptimalSupport.reflect_of_notMem_weightRootSet`,
    `Papers.arxiv_2609_25595.IsSupportTransition.reflect`,
    `Papers.arxiv_2609_25595.IsSupportTransition.transitionMultiplicity_reflectBasis`,
    `Papers.arxiv_2609_25595.IsSupportTransition.reflect_and_multiplicity`,
    `Papers.arxiv_2609_25595.exists_isSupportTransition_one_sub_iff`,
    `Papers.arxiv_2609_25595.IsExceptionalPoint.reflect`,
    `Papers.arxiv_2609_25595.isExceptionalPoint_one_sub_iff`.
-/

public section

namespace Papers.arxiv_2609_25595

/-! ### Intrinsic unique optimal support and constancy outside the finite root set -/

/-- A finite node set `I ⊆ ℕ` is the unique optimal support of the count-distribution moment
problem at `(n, k, p)` if there exists a count distribution `μ` that uniquely maximizes `ν n` among
all feasible count distributions `ν` for `(n, k, p)` and whose nonzero support on `{0, …, n}` is
`I`. -/
def IsUniqueOptimalSupport (n k : ℕ) (p : ℝ) (I : Finset ℕ) : Prop :=
  ∃ μ : ℕ → ℝ,
    (∀ ν : ℕ → ℝ,
      (IsFeasibleCountDist n k p ν ∧ ∀ ρ, IsFeasibleCountDist n k p ρ → ρ n ≤ ν n) ↔
        ν = μ) ∧
    (Finset.range (n + 1)).filter (fun s ↦ μ s ≠ 0) = I

/-- Definitional expansion of `Papers.arxiv_2609_25595.IsUniqueOptimalSupport`. -/
theorem isUniqueOptimalSupport_def (n k : ℕ) (p : ℝ) (I : Finset ℕ) :
    IsUniqueOptimalSupport n k p I ↔
      ∃ μ : ℕ → ℝ,
        (∀ ν : ℕ → ℝ,
          (IsFeasibleCountDist n k p ν ∧ ∀ ρ, IsFeasibleCountDist n k p ρ → ρ n ≤ ν n) ↔
            ν = μ) ∧
        (Finset.range (n + 1)).filter (fun s ↦ μ s ≠ 0) = I :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2609_25595.IsUniqueOptimalSupport`. -/
@[simp, grind =]
theorem isUniqueOptimalSupport_iff {n k : ℕ} {p : ℝ} {I : Finset ℕ} :
    IsUniqueOptimalSupport n k p I ↔
      ∃ μ : ℕ → ℝ,
        (∀ ν : ℕ → ℝ,
          (IsFeasibleCountDist n k p ν ∧ ∀ ρ, IsFeasibleCountDist n k p ρ → ρ n ≤ ν n) ↔
            ν = μ) ∧
        (Finset.range (n + 1)).filter (fun s ↦ μ s ≠ 0) = I :=
  Iff.rfl

/-- At any `(n, k, p)`, at most one finite set `I` can be the unique optimal support. -/
theorem IsUniqueOptimalSupport.eq {n k : ℕ} {p : ℝ} {I₁ I₂ : Finset ℕ}
    (h₁ : IsUniqueOptimalSupport n k p I₁) (h₂ : IsUniqueOptimalSupport n k p I₂) :
    I₁ = I₂ := by
  rcases h₁ with ⟨μ₁, hμ₁, rfl⟩
  rcases h₂ with ⟨μ₂, hμ₂, rfl⟩
  have hopt₁ : IsFeasibleCountDist n k p μ₁ ∧ ∀ ρ, IsFeasibleCountDist n k p ρ → ρ n ≤ μ₁ n :=
    (hμ₁ μ₁).mpr rfl
  have heq : μ₁ = μ₂ := (hμ₂ μ₁).mp hopt₁
  rw [heq]

private lemma filter_basicWeight_ne_zero_eq {n : ℕ} {I : Finset ℕ} {p : ℝ}
    (hsub : ∀ s ∈ I, s ≤ n) (hne : ∀ s ∈ I, basicWeight n I p s ≠ 0) :
    (Finset.range (n + 1)).filter (fun s ↦ basicWeight n I p s ≠ 0) = I := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h
    by_contra hs
    exact h.2 (basicWeight_eq_zero_of_notMem hs)
  · intro hs
    exact ⟨Nat.lt_succ_of_le (hsub s hs), hne s hs⟩

/-- Any even-$k$ paired basis `I` whose basic weights at `p` are strictly positive on `I` is the
unique optimal support of the count-distribution moment problem at `(n, k, p)`. -/
theorem IsPairedBasis.isUniqueOptimalSupport_of_forall_pos {n k : ℕ} {I : Finset ℕ}
    (hI : IsPairedBasis n k I) {p : ℝ} (hpos : ∀ s ∈ I, 0 < basicWeight n I p s) :
    IsUniqueOptimalSupport n k p I := by
  have hfeas : IsFeasibleAt n I p := isFeasibleAt_iff.mpr fun s hs ↦ (hpos s hs).le
  exact ⟨basicWeight n I p, fun _ ↦ hI.optimal_countDist_iff hfeas,
    filter_basicWeight_ne_zero_eq hI.le_last fun s hs ↦ (hpos s hs).ne'⟩

/-- For even `k` with `2 ≤ k < n` and any interior parameter `p ∈ (0, 1)` outside
`Papers.arxiv_2609_25595.weightRootSet n k`, there exists a unique feasible paired basis at `p`. -/
theorem existsUnique_feasible_pairedBasis_of_notMem_weightRootSet {n k : ℕ} {p : ℝ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hnr : p ∉ weightRootSet n k) :
    ∃! I : Finset ℕ, IsPairedBasis n k I ∧ IsFeasibleAt n I p := by
  obtain ⟨I, hI, hfeas⟩ := exists_feasible_pairedBasis hk_even hk_ge hk_lt hp
  refine ⟨I, ⟨hI, hfeas⟩, ?_⟩
  rintro I' ⟨hI', hfeas'⟩
  have hopt : IsFeasibleCountDist n k p (basicWeight n I' p) ∧
      ∀ ν, IsFeasibleCountDist n k p ν → ν n ≤ basicWeight n I' p n :=
    (hI'.optimal_countDist_iff hfeas').mpr rfl
  have heq : basicWeight n I' p = basicWeight n I p :=
    (hI.optimal_countDist_iff hfeas).mp hopt
  have hI_eq := filter_basicWeight_ne_zero_eq hI.le_last fun s hs ↦
    basicWeight_ne_zero_of_notMem_weightRootSet hp hnr hI hs
  have hI'_eq := filter_basicWeight_ne_zero_eq hI'.le_last fun s hs ↦
    basicWeight_ne_zero_of_notMem_weightRootSet hp hnr hI' hs
  rw [← hI'_eq, heq, hI_eq]

/-- For even `k` with `2 ≤ k < n` and `p ∈ (0, 1) \ weightRootSet n k`, there exists a paired
basis `I` with strictly positive basic weights on `I` that forms the unique optimal support at
`(n, k, p)`. -/
theorem exists_isUniqueOptimalSupport_of_notMem_weightRootSet {n k : ℕ} {p : ℝ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hnr : p ∉ weightRootSet n k) :
    ∃ I : Finset ℕ,
      IsPairedBasis n k I ∧ (∀ s ∈ I, 0 < basicWeight n I p s) ∧
        IsUniqueOptimalSupport n k p I := by
  obtain ⟨I, hI, hpos⟩ := exists_pos_pairedBasis_of_notMem_weightRootSet hk_even hk_ge hk_lt hp hnr
  exact ⟨I, hI, hpos, hI.isUniqueOptimalSupport_of_forall_pos hpos⟩

/-- For even `k` with `2 ≤ k < n` and `p ∈ (0, 1) \ weightRootSet n k`, there exists a unique
finite set `I` satisfying `ProbabilityTheory.IsUniqueOptimalSupport n k p I`. -/
theorem existsUnique_isUniqueOptimalSupport_of_notMem_weightRootSet {n k : ℕ} {p : ℝ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hnr : p ∉ weightRootSet n k) :
    ∃! I : Finset ℕ, IsUniqueOptimalSupport n k p I := by
  obtain ⟨I, _, _, hopt⟩ :=
    exists_isUniqueOptimalSupport_of_notMem_weightRootSet hk_even hk_ge hk_lt hp hnr
  exact ⟨I, hopt, fun _ h' ↦ h'.eq hopt⟩

/-- Outside `weightRootSet n k`, the unique optimal support `I` at an interior
parameter `p ∈ (0, 1)` is necessarily an even-$k$ paired basis with strictly positive basic weights
on `I`. -/
theorem isPairedBasis_and_pos_of_isUniqueOptimalSupport {n k : ℕ} {p : ℝ} {I : Finset ℕ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hnr : p ∉ weightRootSet n k)
    (hopt : IsUniqueOptimalSupport n k p I) :
    IsPairedBasis n k I ∧ ∀ s ∈ I, 0 < basicWeight n I p s := by
  obtain ⟨B, hB, hBpos, hBopt⟩ :=
    exists_isUniqueOptimalSupport_of_notMem_weightRootSet hk_even hk_ge hk_lt hp hnr
  obtain rfl := hopt.eq hBopt
  exact ⟨hB, hBpos⟩

private lemma one_sub_mem_weightRootSet_of_mem {n k : ℕ} {p : ℝ} (h : p ∈ weightRootSet n k) :
    1 - p ∈ weightRootSet n k := by
  rcases mem_weightRootSet_iff.mp h with ⟨hp, I, hI, s, hs, h0⟩
  have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  have hs_ne : s ≠ n := by
    rintro rfl
    exact (hI.basicWeight_last_pos hp).ne' h0
  have hs_er : s ∈ I.erase n := Finset.mem_erase.mpr ⟨hs_ne, hs⟩
  have hs_refl : n - 1 - s ∈ reflectBasis n I := by
    rw [reflectBasis_def, reflectNodes_def]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs_er)
  have h0_refl : basicWeight n (reflectBasis n I) (1 - p) (n - 1 - s) = 0 := by
    rw [basicWeight_reflectBasis hI hs_er hp, h0, mul_zero]
  exact mem_weightRootSet_iff.mpr ⟨h1p, reflectBasis n I, hI.reflectBasis, n - 1 - s, hs_refl,
    h0_refl⟩

/-- The interior weight-root set `weightRootSet n k` is symmetric under parameter
reflection `p ↦ 1 - p`. -/
theorem one_sub_mem_weightRootSet_iff {n k : ℕ} {p : ℝ} :
    1 - p ∈ weightRootSet n k ↔ p ∈ weightRootSet n k :=
  ⟨fun h ↦ by simpa only [sub_sub_cancel] using one_sub_mem_weightRootSet_of_mem h,
    one_sub_mem_weightRootSet_of_mem⟩

/-- Outside `Papers.arxiv_2609_25595.weightRootSet n k`, if `I` is the unique optimal support at
`p ∈ (0, 1)`, then `reflectBasis n I` is the unique optimal support at `1 - p`. -/
theorem IsUniqueOptimalSupport.reflect_of_notMem_weightRootSet {n k : ℕ} {p : ℝ} {I : Finset ℕ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hnr : p ∉ weightRootSet n k)
    (hopt : IsUniqueOptimalSupport n k p I) :
    IsUniqueOptimalSupport n k (1 - p) (reflectBasis n I) := by
  obtain ⟨hI, hpos⟩ :=
    isPairedBasis_and_pos_of_isUniqueOptimalSupport hk_even hk_ge hk_lt hp hnr hopt
  exact hI.reflectBasis.isUniqueOptimalSupport_of_forall_pos
    ((hI.forall_basicWeight_pos_reflectBasis_iff hp).mpr hpos)

/-- On any open interval `(a, b)` contained in `(0, 1) \ weightRootSet n k`, the unique optimal
support of the count-distribution moment problem is constant. -/
theorem isUniqueOptimalSupport_const_on_Ioo {n k : ℕ} {a b : ℝ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n)
    (hsub : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1 \ weightRootSet n k)
    {p q : ℝ} (hp : p ∈ Set.Ioo a b) (hq : q ∈ Set.Ioo a b)
    {I : Finset ℕ} (hI : IsUniqueOptimalSupport n k p I) :
    IsUniqueOptimalSupport n k q I := by
  obtain ⟨hB, hpos_p⟩ := isPairedBasis_and_pos_of_isUniqueOptimalSupport
    hk_even hk_ge hk_lt (hsub hp).1 (hsub hp).2 hI
  refine hB.isUniqueOptimalSupport_of_forall_pos fun s hs ↦ ?_
  by_contra hq_not_pos
  have hmem0 : (0 : ℝ) ∈
      Set.uIcc ((basicWeightPoly n I s).eval q) ((basicWeightPoly n I s).eval p) := by
    rw [eval_basicWeightPoly hs, eval_basicWeightPoly hs]
    exact Set.Icc_subset_uIcc ⟨not_lt.mp hq_not_pos, (hpos_p s hs).le⟩
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    intermediate_value_uIcc (basicWeightPoly n I s).continuous.continuousOn hmem0
  have hr_ab : r ∈ Set.Ioo a b := by
    rcases Set.mem_uIcc.mp hr_mem with ⟨hqr, hrp⟩ | ⟨hpr, hrq⟩
    · exact ⟨lt_of_lt_of_le hq.1 hqr, lt_of_le_of_lt hrp hp.2⟩
    · exact ⟨lt_of_lt_of_le hp.1 hpr, lt_of_le_of_lt hrq hq.2⟩
  rcases hsub hr_ab with ⟨hr01, hr_nr⟩
  dsimp only at hr_eq
  rw [eval_basicWeightPoly hs] at hr_eq
  exact basicWeight_ne_zero_of_notMem_weightRootSet hr01 hr_nr hB hs hr_eq

/-! ### Support transitions, multiplicity, exceptional points, and reflection -/

/-- An interior parameter `d ∈ (0, 1)` is a support transition `Iminus ⟶ Iplus` for `(n, k)` if
`Iminus ≠ Iplus` and there is an open neighborhood `(d - ε, d + ε) ⊆ (0, 1)` such that `Iminus` is
the unique optimal support on `(d - ε, d)` and `Iplus` is the unique optimal support on
`(d, d + ε)`. -/
def IsSupportTransition (n k : ℕ) (d : ℝ) (Iminus Iplus : Finset ℕ) : Prop :=
  d ∈ Set.Ioo (0 : ℝ) 1 ∧ Iminus ≠ Iplus ∧
    ∃ ε > 0, Set.Ioo (d - ε) (d + ε) ⊆ Set.Ioo (0 : ℝ) 1 ∧
      (∀ p ∈ Set.Ioo (d - ε) d, IsUniqueOptimalSupport n k p Iminus) ∧
      (∀ p ∈ Set.Ioo d (d + ε), IsUniqueOptimalSupport n k p Iplus)

/-- Definitional expansion of `Papers.arxiv_2609_25595.IsSupportTransition`. -/
theorem isSupportTransition_def (n k : ℕ) (d : ℝ) (Iminus Iplus : Finset ℕ) :
    IsSupportTransition n k d Iminus Iplus ↔
      d ∈ Set.Ioo (0 : ℝ) 1 ∧ Iminus ≠ Iplus ∧
        ∃ ε > 0, Set.Ioo (d - ε) (d + ε) ⊆ Set.Ioo (0 : ℝ) 1 ∧
          (∀ p ∈ Set.Ioo (d - ε) d, IsUniqueOptimalSupport n k p Iminus) ∧
          (∀ p ∈ Set.Ioo d (d + ε), IsUniqueOptimalSupport n k p Iplus) :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2609_25595.IsSupportTransition`. -/
@[simp, grind =]
theorem isSupportTransition_iff {n k : ℕ} {d : ℝ} {Iminus Iplus : Finset ℕ} :
    IsSupportTransition n k d Iminus Iplus ↔
      d ∈ Set.Ioo (0 : ℝ) 1 ∧ Iminus ≠ Iplus ∧
        ∃ ε > 0, Set.Ioo (d - ε) (d + ε) ⊆ Set.Ioo (0 : ℝ) 1 ∧
          (∀ p ∈ Set.Ioo (d - ε) d, IsUniqueOptimalSupport n k p Iminus) ∧
          (∀ p ∈ Set.Ioo d (d + ε), IsUniqueOptimalSupport n k p Iplus) :=
  Iff.rfl

/-- At any `(n, k, d)`, the left and right optimal supports `(Iminus, Iplus)` of a support
transition are uniquely determined. -/
theorem IsSupportTransition.unique {n k : ℕ} {d : ℝ}
    {Iminus₁ Iplus₁ Iminus₂ Iplus₂ : Finset ℕ}
    (h₁ : IsSupportTransition n k d Iminus₁ Iplus₁)
    (h₂ : IsSupportTransition n k d Iminus₂ Iplus₂) :
    Iminus₁ = Iminus₂ ∧ Iplus₁ = Iplus₂ := by
  rcases h₁ with ⟨_, _, ε₁, hε₁, _, hminus₁, hplus₁⟩
  rcases h₂ with ⟨_, _, ε₂, hε₂, _, hminus₂, hplus₂⟩
  set δ := min ε₁ ε₂
  have hδ : 0 < δ := lt_min hε₁ hε₂
  have hδ₁ : δ ≤ ε₁ := min_le_left ε₁ ε₂
  have hδ₂ : δ ≤ ε₂ := min_le_right ε₁ ε₂
  have hleft : Iminus₁ = Iminus₂ :=
    (hminus₁ (d - δ / 2) ⟨by linarith, by linarith⟩).eq
      (hminus₂ (d - δ / 2) ⟨by linarith, by linarith⟩)
  have hright : Iplus₁ = Iplus₂ :=
    (hplus₁ (d + δ / 2) ⟨by linarith, by linarith⟩).eq
      (hplus₂ (d + δ / 2) ⟨by linarith, by linarith⟩)
  exact ⟨hleft, hright⟩

/-- The multiplicity `|Iminus \ Iplus|` of a support transition `Iminus ⟶ Iplus`, counting how
many support nodes of `Iminus` are replaced upon crossing the transition. -/
def transitionMultiplicity (Iminus Iplus : Finset ℕ) : ℕ :=
  (Iminus \ Iplus).card

/-- Definitional expansion of `Papers.arxiv_2609_25595.transitionMultiplicity`. -/
theorem transitionMultiplicity_def (Iminus Iplus : Finset ℕ) :
    transitionMultiplicity Iminus Iplus = (Iminus \ Iplus).card := by
  rfl

/-- Evaluation of `Papers.arxiv_2609_25595.transitionMultiplicity`. -/
@[simp, grind =]
theorem transitionMultiplicity_apply (Iminus Iplus : Finset ℕ) :
    transitionMultiplicity Iminus Iplus = (Iminus \ Iplus).card := by
  rfl

/-- An interior parameter `d ∈ (0, 1)` is an exceptional point for `(n, k)` if it is a support
transition whose multiplicity exceeds `1`. -/
def IsExceptionalPoint (n k : ℕ) (d : ℝ) : Prop :=
  ∃ Iminus Iplus : Finset ℕ,
    IsSupportTransition n k d Iminus Iplus ∧ 1 < transitionMultiplicity Iminus Iplus

/-- Definitional expansion of `Papers.arxiv_2609_25595.IsExceptionalPoint`. -/
theorem isExceptionalPoint_def (n k : ℕ) (d : ℝ) :
    IsExceptionalPoint n k d ↔
      ∃ Iminus Iplus : Finset ℕ,
        IsSupportTransition n k d Iminus Iplus ∧ 1 < transitionMultiplicity Iminus Iplus :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2609_25595.IsExceptionalPoint`. -/
@[simp, grind =]
theorem isExceptionalPoint_iff {n k : ℕ} {d : ℝ} :
    IsExceptionalPoint n k d ↔
      ∃ Iminus Iplus : Finset ℕ,
        IsSupportTransition n k d Iminus Iplus ∧ 1 < transitionMultiplicity Iminus Iplus :=
  Iff.rfl

private lemma IsSupportTransition.exists_Ioo_notMem_weightRootSet
    {n k : ℕ} {d : ℝ} {Iminus Iplus : Finset ℕ}
    (htr : IsSupportTransition n k d Iminus Iplus) :
    ∃ δ > 0, Set.Ioo (d - δ) (d + δ) ⊆ Set.Ioo (0 : ℝ) 1 ∧
      (∀ p ∈ Set.Ioo (d - δ) d,
        p ∉ weightRootSet n k ∧ IsUniqueOptimalSupport n k p Iminus) ∧
      (∀ p ∈ Set.Ioo d (d + δ),
        p ∉ weightRootSet n k ∧ IsUniqueOptimalSupport n k p Iplus) := by
  rcases htr with ⟨_, _, ε, hε, hε_sub, hminus, hplus⟩
  have hopen : IsOpen ((weightRootSet n k \ {d})ᶜ) :=
    ((finite_weightRootSet n k).subset Set.sdiff_subset).isClosed.isOpen_compl
  have hd_mem : d ∈ (weightRootSet n k \ {d})ᶜ := fun h ↦ h.2 rfl
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hd_mem)
  rw [Real.ball_eq_Ioo] at hball
  refine ⟨min ε r, lt_min hε hr, ?_, ?_, ?_⟩
  · intro p hp
    exact hε_sub ⟨by linarith [hp.1, min_le_left ε r], by linarith [hp.2, min_le_left ε r]⟩
  · intro p hp
    have hp_r : p ∈ Set.Ioo (d - r) (d + r) :=
      ⟨by linarith [hp.1, min_le_right ε r], by linarith [hp.2, min_le_right ε r]⟩
    have hp_ε : p ∈ Set.Ioo (d - ε) d := ⟨by linarith [hp.1, min_le_left ε r], hp.2⟩
    exact ⟨fun hmem ↦ hball hp_r ⟨hmem, hp.2.ne⟩, hminus p hp_ε⟩
  · intro p hp
    have hp_r : p ∈ Set.Ioo (d - r) (d + r) :=
      ⟨by linarith [hp.1, min_le_right ε r], by linarith [hp.2, min_le_right ε r]⟩
    have hp_ε : p ∈ Set.Ioo d (d + ε) := ⟨hp.1, by linarith [hp.2, min_le_left ε r]⟩
    exact ⟨fun hmem ↦ hball hp_r ⟨hmem, hp.1.ne'⟩, hplus p hp_ε⟩

/-- For even `k` with `2 ≤ k < n`, the left-hand support `Iminus` of any support transition is an
even-$k$ paired basis. -/
theorem IsSupportTransition.isPairedBasis_left {n k : ℕ} {d : ℝ} {Iminus Iplus : Finset ℕ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n)
    (htr : IsSupportTransition n k d Iminus Iplus) :
    IsPairedBasis n k Iminus := by
  obtain ⟨δ, hδ, hsub, hminus, _⟩ := htr.exists_Ioo_notMem_weightRootSet
  have hp : d - δ / 2 ∈ Set.Ioo (d - δ) d := ⟨by linarith, by linarith⟩
  have hp01 : d - δ / 2 ∈ Set.Ioo (0 : ℝ) 1 := hsub ⟨by linarith, by linarith⟩
  exact (isPairedBasis_and_pos_of_isUniqueOptimalSupport hk_even hk_ge hk_lt hp01
    (hminus _ hp).1 (hminus _ hp).2).1

/-- For even `k` with `2 ≤ k < n`, the right-hand support `Iplus` of any support transition is an
even-$k$ paired basis. -/
theorem IsSupportTransition.isPairedBasis_right {n k : ℕ} {d : ℝ} {Iminus Iplus : Finset ℕ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n)
    (htr : IsSupportTransition n k d Iminus Iplus) :
    IsPairedBasis n k Iplus := by
  obtain ⟨δ, hδ, hsub, _, hplus⟩ := htr.exists_Ioo_notMem_weightRootSet
  have hp : d + δ / 2 ∈ Set.Ioo d (d + δ) := ⟨by linarith, by linarith⟩
  have hp01 : d + δ / 2 ∈ Set.Ioo (0 : ℝ) 1 := hsub ⟨by linarith, by linarith⟩
  exact (isPairedBasis_and_pos_of_isUniqueOptimalSupport hk_even hk_ge hk_lt hp01
    (hplus _ hp).1 (hplus _ hp).2).1

/-- Every support transition parameter `d` for even `k` with `2 ≤ k < n` belongs to the finite
interior root set `Papers.arxiv_2609_25595.weightRootSet n k`. -/
theorem IsSupportTransition.mem_weightRootSet {n k : ℕ} {d : ℝ} {Iminus Iplus : Finset ℕ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n)
    (htr : IsSupportTransition n k d Iminus Iplus) :
    d ∈ weightRootSet n k := by
  rcases htr with ⟨hd, hne, ε, hε, _, hminus, hplus⟩
  by_contra hnr
  have hopen : IsOpen (Set.Ioo (0 : ℝ) 1 \ weightRootSet n k) :=
    isOpen_Ioo.sdiff (finite_weightRootSet n k).isClosed
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ⟨hd, hnr⟩)
  rw [Real.ball_eq_Ioo] at hball
  set δ := min ε η
  have hδ : 0 < δ := lt_min hε hη
  have hδ_ε : δ ≤ ε := min_le_left ε η
  have hδ_η : δ ≤ η := min_le_right ε η
  have hp_left_η : d - δ / 2 ∈ Set.Ioo (d - η) (d + η) := ⟨by linarith, by linarith⟩
  have hp_right_η : d + δ / 2 ∈ Set.Ioo (d - η) (d + η) := ⟨by linarith, by linarith⟩
  have hopt_left : IsUniqueOptimalSupport n k (d - δ / 2) Iminus :=
    hminus (d - δ / 2) ⟨by linarith, by linarith⟩
  have hopt_right : IsUniqueOptimalSupport n k (d + δ / 2) Iplus :=
    hplus (d + δ / 2) ⟨by linarith, by linarith⟩
  have hopt_const : IsUniqueOptimalSupport n k (d + δ / 2) Iminus :=
    isUniqueOptimalSupport_const_on_Ioo hk_even hk_ge hk_lt hball hp_left_η hp_right_η hopt_left
  exact hne (hopt_const.eq hopt_right)

/-- Because both supports of a transition have cardinality `k + 1`, the number of departing nodes
`|Iminus \ Iplus|` equals the number of entering nodes `|Iplus \ Iminus|`. -/
theorem IsSupportTransition.transitionMultiplicity_eq_card_sdiff_swap
    {n k : ℕ} {d : ℝ} {Iminus Iplus : Finset ℕ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n)
    (htr : IsSupportTransition n k d Iminus Iplus) :
    transitionMultiplicity Iminus Iplus = (Iplus \ Iminus).card := by
  have hB_minus := htr.isPairedBasis_left hk_even hk_ge hk_lt
  have hB_plus := htr.isPairedBasis_right hk_even hk_ge hk_lt
  have hcard : Iminus.card = Iplus.card := by rw [hB_minus.card, hB_plus.card]
  have h₁ := Finset.card_sdiff_add_card_inter Iminus Iplus
  have h₂ := Finset.card_sdiff_add_card_inter Iplus Iminus
  rw [Finset.inter_comm] at h₂
  rw [transitionMultiplicity_def]
  omega

/-- Every support transition for even `k` with `2 ≤ k < n` has strictly positive multiplicity. -/
theorem IsSupportTransition.transitionMultiplicity_pos
    {n k : ℕ} {d : ℝ} {Iminus Iplus : Finset ℕ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n)
    (htr : IsSupportTransition n k d Iminus Iplus) :
    0 < transitionMultiplicity Iminus Iplus := by
  have hB_minus := htr.isPairedBasis_left hk_even hk_ge hk_lt
  have hB_plus := htr.isPairedBasis_right hk_even hk_ge hk_lt
  rw [transitionMultiplicity_def, Finset.card_pos, Finset.sdiff_nonempty]
  intro hsub
  exact htr.2.1 (Finset.eq_of_subset_of_card_le hsub (by rw [hB_minus.card, hB_plus.card]))

/-- Reflection of support transitions: if `Iminus ⟶ Iplus` is the support transition at `d`, then
`reflectBasis n Iplus ⟶ reflectBasis n Iminus` is the support transition at `1 - d`. -/
theorem IsSupportTransition.reflect {n k : ℕ} {d : ℝ} {Iminus Iplus : Finset ℕ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n)
    (htr : IsSupportTransition n k d Iminus Iplus) :
    IsSupportTransition n k (1 - d) (reflectBasis n Iplus) (reflectBasis n Iminus) := by
  have hB_minus := htr.isPairedBasis_left hk_even hk_ge hk_lt
  have hB_plus := htr.isPairedBasis_right hk_even hk_ge hk_lt
  obtain ⟨δ, hδ, hsub, hminus, hplus⟩ := htr.exists_Ioo_notMem_weightRootSet
  rcases htr with ⟨hd, hne, _⟩
  refine ⟨⟨sub_pos.mpr hd.2, sub_lt_self 1 hd.1⟩, ?_, δ, hδ, ?_, ?_, ?_⟩
  · intro heq
    have hinv := congrArg (reflectBasis n) heq
    rw [reflectBasis_reflectBasis hB_plus.mem_last hB_plus.le_last,
      reflectBasis_reflectBasis hB_minus.mem_last hB_minus.le_last] at hinv
    exact hne hinv.symm
  · intro q hq
    have h1q : 1 - q ∈ Set.Ioo (d - δ) (d + δ) := ⟨by linarith [hq.2], by linarith [hq.1]⟩
    rcases hsub h1q with ⟨h1q_pos, h1q_lt⟩
    exact ⟨by linarith, by linarith⟩
  · intro q hq
    have hp : 1 - q ∈ Set.Ioo d (d + δ) := ⟨by linarith [hq.2], by linarith [hq.1]⟩
    have hp01 : 1 - q ∈ Set.Ioo (0 : ℝ) 1 := hsub ⟨by linarith [hp.1], hp.2⟩
    rcases hplus (1 - q) hp with ⟨hnr, hopt⟩
    simpa only [sub_sub_cancel] using
      hopt.reflect_of_notMem_weightRootSet hk_even hk_ge hk_lt hp01 hnr
  · intro q hq
    have hp : 1 - q ∈ Set.Ioo (d - δ) d := ⟨by linarith [hq.2], by linarith [hq.1]⟩
    have hp01 : 1 - q ∈ Set.Ioo (0 : ℝ) 1 := hsub ⟨hp.1, by linarith [hp.2]⟩
    rcases hminus (1 - q) hp with ⟨hnr, hopt⟩
    simpa only [sub_sub_cancel] using
      hopt.reflect_of_notMem_weightRootSet hk_even hk_ge hk_lt hp01 hnr

/-- The reflected transition `reflectBasis n Iplus ⟶ reflectBasis n Iminus` at `1 - d` has the
same transition multiplicity as the original transition `Iminus ⟶ Iplus` at `d`. -/
theorem IsSupportTransition.transitionMultiplicity_reflectBasis
    {n k : ℕ} {d : ℝ} {Iminus Iplus : Finset ℕ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n)
    (htr : IsSupportTransition n k d Iminus Iplus) :
    transitionMultiplicity (reflectBasis n Iplus) (reflectBasis n Iminus) =
      transitionMultiplicity Iminus Iplus := by
  have hB_minus := htr.isPairedBasis_left hk_even hk_ge hk_lt
  have hB_plus := htr.isPairedBasis_right hk_even hk_ge hk_lt
  rw [transitionMultiplicity_def,
    card_sdiff_reflectBasis hB_plus.mem_last hB_minus.mem_last hB_plus.le_last hB_minus.le_last,
    ← htr.transitionMultiplicity_eq_card_sdiff_swap hk_even hk_ge hk_lt]

/-- Combined transition reflection: a support transition `Iminus ⟶ Iplus` at `d` reflects to the
support transition `reflectBasis n Iplus ⟶ reflectBasis n Iminus` at `1 - d` with identical
multiplicity. -/
theorem IsSupportTransition.reflect_and_multiplicity
    {n k : ℕ} {d : ℝ} {Iminus Iplus : Finset ℕ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n)
    (htr : IsSupportTransition n k d Iminus Iplus) :
    IsSupportTransition n k (1 - d) (reflectBasis n Iplus) (reflectBasis n Iminus) ∧
      transitionMultiplicity (reflectBasis n Iplus) (reflectBasis n Iminus) =
        transitionMultiplicity Iminus Iplus :=
  ⟨htr.reflect hk_even hk_ge hk_lt,
    htr.transitionMultiplicity_reflectBasis hk_even hk_ge hk_lt⟩

/-- For even `k` with `2 ≤ k < n`, `1 - d` is a support transition parameter if and only if `d` is
a support transition parameter. -/
theorem exists_isSupportTransition_one_sub_iff {n k : ℕ} {d : ℝ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n) :
    (∃ Iminus Iplus, IsSupportTransition n k (1 - d) Iminus Iplus) ↔
      ∃ Iminus Iplus, IsSupportTransition n k d Iminus Iplus := by
  constructor
  · rintro ⟨Iminus, Iplus, htr⟩
    refine ⟨reflectBasis n Iplus, reflectBasis n Iminus, ?_⟩
    simpa only [sub_sub_cancel] using htr.reflect hk_even hk_ge hk_lt
  · rintro ⟨Iminus, Iplus, htr⟩
    exact ⟨reflectBasis n Iplus, reflectBasis n Iminus, htr.reflect hk_even hk_ge hk_lt⟩

/-- Every exceptional point `d` for even `k` with `2 ≤ k < n` belongs to
`Papers.arxiv_2609_25595.weightRootSet n k`. -/
theorem IsExceptionalPoint.mem_weightRootSet {n k : ℕ} {d : ℝ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n)
    (hd : IsExceptionalPoint n k d) :
    d ∈ weightRootSet n k := by
  rcases hd with ⟨_, _, htr, _⟩
  exact htr.mem_weightRootSet hk_even hk_ge hk_lt

/-- Every exceptional point `d` for even `k` with `2 ≤ k < n` reflects to an exceptional partner
`1 - d`. -/
theorem IsExceptionalPoint.reflect {n k : ℕ} {d : ℝ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n)
    (hd : IsExceptionalPoint n k d) :
    IsExceptionalPoint n k (1 - d) := by
  rcases hd with ⟨Iminus, Iplus, htr, hmult⟩
  refine ⟨reflectBasis n Iplus, reflectBasis n Iminus, htr.reflect hk_even hk_ge hk_lt, ?_⟩
  rwa [htr.transitionMultiplicity_reflectBasis hk_even hk_ge hk_lt]

/-- For even `k` with `2 ≤ k < n`, `1 - d` is an exceptional point if and only if `d` is an
exceptional point. -/
theorem isExceptionalPoint_one_sub_iff {n k : ℕ} {d : ℝ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n) :
    IsExceptionalPoint n k (1 - d) ↔ IsExceptionalPoint n k d :=
  ⟨fun h ↦ by simpa only [sub_sub_cancel] using h.reflect hk_even hk_ge hk_lt,
    fun h ↦ h.reflect hk_even hk_ge hk_lt⟩

/-- For even `k` with `2 ≤ k < n`, the set of all support transition parameters in `(0, 1)` is
finite. -/
theorem finite_setOf_isSupportTransition {n k : ℕ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n) :
    {d : ℝ | ∃ Iminus Iplus, IsSupportTransition n k d Iminus Iplus}.Finite :=
  (finite_weightRootSet n k).subset fun _ ⟨_, _, htr⟩ ↦
    htr.mem_weightRootSet hk_even hk_ge hk_lt

/-- For even `k` with `2 ≤ k < n`, the set of all exceptional points in `(0, 1)` is finite. -/
theorem finite_setOf_isExceptionalPoint {n k : ℕ}
    (hk_even : Even k) (hk_ge : 2 ≤ k) (hk_lt : k < n) :
    {d : ℝ | IsExceptionalPoint n k d}.Finite :=
  (finite_weightRootSet n k).subset fun _ hd ↦
    hd.mem_weightRootSet hk_even hk_ge hk_lt

end Papers.arxiv_2609_25595
