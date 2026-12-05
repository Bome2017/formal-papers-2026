module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lourival Lima, Jorge Vielma, "The Markov
   Accessibility Topology and its Probabilistic Structure", arXiv:2610.10591 (v1),
   https://arxiv.org/abs/2610.10591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.HittingTime
public import Papers.arxiv_2610_10591.AccessibilityTopology
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.Probability.Kernel.PMF

/-!
# Minimal Open Sets and Local Probabilistic Structure

This module formalizes Section 4 of Lourival Lima and Jorge Vielma, *The Markov Accessibility
Topology and its Probabilistic Structure* (`arXiv:2610.10591v1`):

1. **Minimal open neighborhoods and topological basis**:
   - `minimalOpenSet κ x := {y : X | κ.Reaches y x}` ($P_P(x)$, Definition 4.1).
   - `isOpen_minimalOpenSet`, `mem_minimalOpenSet_self`, `minimalOpenSet_subset_of_isOpen`, and
     `minimalOpenSet_eq_nhdsKer`: $P_P(x)$ is the smallest open set in $\tau_P$ containing $x$
     (Theorem 4.2).
   - `isTopologicalBasis_minimalOpenSet` and `biUnion_minimalOpenSet_eq_of_isOpen`:
     $\{P_P(x) : x \in X\}$ forms a basis for $\tau_P$ (Corollary 4.3).
   - `reaches_iff_minimalOpenSet_subset` ($x \preceq y \iff P_P(x) \subseteq P_P(y)$,
     Proposition 4.4) and `minimalOpenSet_eq_iff_communicates` ($P_P(x) = P_P(y) \iff x \sim y$,
     Proposition 4.5).
2. **Hitting-time characterization of open sets (`\label{T:hitting}`)**:
   - `isOpen_markovAccessibilityTopology_iff_hittingAfter_eq_zero`: $U \in \tau_P$ if and only if
     $\mathbb{P}_y(\tau_U < \infty) = 0$ for every $y \in X \setminus U$ (Theorem 4.6).
3. **Pathwise characterization of open sets (`\label{T:pathwise}`)**:
   - `tfae_isOpen_pathwise`: equivalence between (1) $U \in \tau_P$, (2) almost-sure monotonicity
     of $(\mathbf{1}_U(X_n))_{n \ge 0}$ under every initial distribution $\mu$, and (3) vanishing
     $\mathbb{P}_\mu$-probability of returning to $U$ after the first exit time $\sigma_U$
     (Theorem 4.7).
4. **Minimal open sets as positive hitting domains**:
   - `minimalOpenSet_eq_setOf_hittingAfter_pos`:
     $P_P(x) = \{y \in X : \mathbb{P}_y(\tau_x < \infty) > 0\}$ (Corollary 4.8).

## Main declarations

* `Papers.arxiv_2610_10591.minimalOpenSet`,
  `Papers.arxiv_2610_10591.isOpen_minimalOpenSet`,
  `Papers.arxiv_2610_10591.minimalOpenSet_subset_of_isOpen`,
  `Papers.arxiv_2610_10591.isTopologicalBasis_minimalOpenSet`,
  `Papers.arxiv_2610_10591.biUnion_minimalOpenSet_eq_of_isOpen`.
* `Papers.arxiv_2610_10591.reaches_iff_minimalOpenSet_subset`,
  `Papers.arxiv_2610_10591.minimalOpenSet_eq_iff_communicates`.
* `Papers.arxiv_2610_10591.isOpen_markovAccessibilityTopology_iff_hittingAfter_eq_zero`,
  `Papers.arxiv_2610_10591.tfae_isOpen_pathwise`,
  `Papers.arxiv_2610_10591.minimalOpenSet_eq_setOf_hittingAfter_pos`.

## Source correspondence

* `main.tex` (`arXiv:2610.10591v1`, Section 4, lines 737–1142).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability TopologicalSpace Topology

namespace Papers.arxiv_2610_10591

section MinimalOpenSets

variable {X : Type*} [MeasurableSpace X]

/-- The minimal open set `P_P(x) = {y ∈ X : y ≼ x}` associated with a state `x : X`
(Definition 4.1 of `arXiv:2610.10591v1`). -/
def minimalOpenSet (κ : Kernel X X) (x : X) : Set X :=
  {y : X | κ.Reaches y x}

/-- Membership characterization for `minimalOpenSet κ x`. -/
@[simp, grind =]
theorem mem_minimalOpenSet_iff (κ : Kernel X X) (x y : X) :
    y ∈ minimalOpenSet κ x ↔ κ.Reaches y x :=
  Iff.rfl

/-- Every state `x` belongs to `minimalOpenSet κ x` (Theorem 4.2(2) of `arXiv:2610.10591v1`). -/
theorem mem_minimalOpenSet_self (κ : Kernel X X) (x : X) :
    x ∈ minimalOpenSet κ x :=
  Kernel.Reaches.refl x

/-- Proposition 4.4 of `arXiv:2610.10591v1`: `x ≼ y` if and only if `P_P(x) ⊆ P_P(y)`. -/
theorem reaches_iff_minimalOpenSet_subset (κ : Kernel X X) (x y : X) :
    κ.Reaches x y ↔ minimalOpenSet κ x ⊆ minimalOpenSet κ y := by
  constructor
  · intro hxy z hz
    exact hz.trans hxy
  · intro hsub
    exact hsub (mem_minimalOpenSet_self κ x)

/-- Proposition 4.5 of `arXiv:2610.10591v1`: `P_P(x) = P_P(y)` if and only if `x ~ y`. -/
theorem minimalOpenSet_eq_iff_communicates (κ : Kernel X X) (x y : X) :
    minimalOpenSet κ x = minimalOpenSet κ y ↔ κ.Communicates x y := by
  rw [Subset.antisymm_iff, Kernel.communicates_def,
    ← reaches_iff_minimalOpenSet_subset, ← reaches_iff_minimalOpenSet_subset]

section CountableDiscrete

variable [Countable X] [MeasurableSingletonClass X]

/-- Theorem 4.2(1) of `arXiv:2610.10591v1`: `P_P(x)` is open in `τ_P`. -/
theorem isOpen_minimalOpenSet (κ : Kernel X X) (x : X) :
    @IsOpen X (markovAccessibilityTopology κ) (minimalOpenSet κ x) := by
  rw [isOpen_markovAccessibilityTopology_iff_isLowerSet]
  intro a b hab hb
  exact hab.trans hb

/-- Theorem 4.2(3) of `arXiv:2610.10591v1`: if `U ∈ τ_P` and `x ∈ U`, then `P_P(x) ⊆ U`. -/
theorem minimalOpenSet_subset_of_isOpen (κ : Kernel X X)
    {U : Set X} (hU : @IsOpen X (markovAccessibilityTopology κ) U) {x : X} (hx : x ∈ U) :
    minimalOpenSet κ x ⊆ U := by
  intro y hy
  exact (isOpen_markovAccessibilityTopology_iff_isLowerSet κ U).mp hU hy hx

/-- `minimalOpenSet κ x` coincides with
`minimalAlexandroffOpen (markovAccessibilityTopology κ) x`. -/
theorem minimalOpenSet_eq_minimalAlexandroffOpen (κ : Kernel X X) (x : X) :
    minimalOpenSet κ x = minimalAlexandroffOpen (markovAccessibilityTopology κ) x := by
  apply Subset.antisymm
  · intro y hy
    rw [mem_minimalAlexandroffOpen_iff]
    intro U hU hxU
    exact minimalOpenSet_subset_of_isOpen κ hU hxU hy
  · exact minimalAlexandroffOpen_subset_of_isOpen (markovAccessibilityTopology κ)
      (isOpen_minimalOpenSet κ x) (mem_minimalOpenSet_self κ x)

/-- `minimalOpenSet κ x` coincides with Mathlib's neighborhoods kernel `@nhdsKer X τ_P {x}`. -/
theorem minimalOpenSet_eq_nhdsKer (κ : Kernel X X) (x : X) :
    minimalOpenSet κ x = @nhdsKer X (markovAccessibilityTopology κ) {x} := by
  have : @AlexandrovDiscrete X (markovAccessibilityTopology κ) :=
    alexandrovDiscrete_markovAccessibilityTopology κ
  rw [minimalOpenSet_eq_minimalAlexandroffOpen, minimalAlexandroffOpen_eq_nhdsKer]

/-- Corollary 4.3 of `arXiv:2610.10591v1`: the family `{P_P(x) : x ∈ X}` forms a topological basis
for `τ_P`. -/
theorem isTopologicalBasis_minimalOpenSet (κ : Kernel X X) :
    @IsTopologicalBasis X (markovAccessibilityTopology κ) (Set.range (minimalOpenSet κ)) := by
  have hEq : Set.range (minimalOpenSet κ) =
      Set.range (minimalAlexandroffOpen (markovAccessibilityTopology κ)) := by
    ext U
    simp [minimalOpenSet_eq_minimalAlexandroffOpen]
  rw [hEq]
  have : @AlexandrovDiscrete X (markovAccessibilityTopology κ) :=
    alexandrovDiscrete_markovAccessibilityTopology κ
  exact isTopologicalBasis_minimalAlexandroffOpen (markovAccessibilityTopology κ)

/-- Corollary 4.3 of `arXiv:2610.10591v1`: every open set `U ∈ τ_P` decomposes as
`⋃ x ∈ U, P_P(x)`. -/
theorem biUnion_minimalOpenSet_eq_of_isOpen (κ : Kernel X X)
    {U : Set X} (hU : @IsOpen X (markovAccessibilityTopology κ) U) :
    (⋃ x ∈ U, minimalOpenSet κ x) = U := by
  apply Subset.antisymm
  · exact iUnion₂_subset fun _ hx => minimalOpenSet_subset_of_isOpen κ hU hx
  · intro x hx
    exact mem_biUnion hx (mem_minimalOpenSet_self κ x)

/-! ### 2. Hitting-time and pathwise characterizations of open sets -/

variable (κ : Kernel X X) [IsMarkovKernel κ]

omit [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
private theorem hittingAfter_zero_lt_top_iff (U : Set X) (ω : ℕ → X) :
    hittingAfter (fun n ω => ω n) U 0 ω < ⊤ ↔ ∃ n : ℕ, ω n ∈ U := by
  rw [lt_top_iff_ne_top, ne_eq, hittingAfter_eq_top_iff]
  simp only [zero_le, forall_const, not_forall, Classical.not_not]

omit [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] in
private theorem setOf_hittingAfter_zero_lt_top_eq_iUnion (U : Set X) :
    {ω : ℕ → X | hittingAfter (fun n ω => ω n) U 0 ω < ⊤} =
      ⋃ n : ℕ, {ω : ℕ → X | ω n ∈ U} := by
  ext ω
  rw [mem_ofPred_eq, hittingAfter_zero_lt_top_iff, mem_iUnion]
  rfl

/-- Theorem 4.6 (`\label{T:hitting}`) of `arXiv:2610.10591v1`: a subset `U ⊆ X` is open in `τ_P`
if and only if `ℙ_y(τ_U < ∞) = 0` for every `y ∈ X \ U`. -/
theorem isOpen_markovAccessibilityTopology_iff_hittingAfter_eq_zero (U : Set X) :
    @IsOpen X (markovAccessibilityTopology κ) U ↔
      ∀ y ∈ Uᶜ, markovChainLaw (Measure.dirac y) κ
        {ω : ℕ → X | hittingAfter (fun n ω => ω n) U 0 ω < ⊤} = 0 := by
  rw [isOpen_markovAccessibilityTopology_iff]
  have heval : ∀ (y : X) (n : ℕ),
      markovChainLaw (Measure.dirac y) κ {ω : ℕ → X | ω n ∈ U} = (κ ^ n) y U := by
    intro y n
    have hpre : {ω : ℕ → X | ω n ∈ U} = (fun ω : ℕ → X => ω n) ⁻¹' U := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply n) (Set.to_countable U).measurableSet,
      Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
  constructor
  · intro hU y hy
    rw [setOf_hittingAfter_zero_lt_top_eq_iUnion, measure_iUnion_null_iff]
    intro n
    rw [heval]
    have hnot : y ∉ preimageStar (κ ^ n) U := fun hmem => hy (pow_preimageStar_subset κ hU n hmem)
    rw [mem_preimageStar_iff, not_lt, nonpos_iff_eq_zero] at hnot
    exact hnot
  · intro hhit y hy
    by_contra hyc
    have hy0 := hhit y hyc
    rw [setOf_hittingAfter_zero_lt_top_eq_iUnion, measure_iUnion_null_iff] at hy0
    have hy1 := hy0 1
    rw [heval, pow_one] at hy1
    rw [mem_preimageStar_iff, hy1] at hy
    exact absurd hy (lt_irrefl 0)

/-- Theorem 4.7 (`\label{T:pathwise}`) of `arXiv:2610.10591v1`: for any subset `U ⊆ X`, the
following are equivalent:
1. `U ∈ τ_P`;
2. for every initial probability measure `μ` on `X`, the indicator process `(1_U(X_n))_{n ≥ 0}` is
   `ℙ_μ`-almost surely non-increasing;
3. for every initial probability measure `μ` on `X`, the event `{σ_U < ∞, τ_U ∘ θ_{σ_U} < ∞}` of
   returning to `U` after exiting `U` has `ℙ_μ`-probability zero. -/
theorem tfae_isOpen_pathwise (U : Set X) :
    List.TFAE [
      @IsOpen X (markovAccessibilityTopology κ) U,
      ∀ (μ : Measure X) [IsProbabilityMeasure μ],
        ∀ᵐ ω ∂markovChainLaw μ κ, Antitone (fun n : ℕ => U.indicator (1 : X → ℝ) (ω n)),
      ∀ (μ : Measure X) [IsProbabilityMeasure μ],
        markovChainLaw μ κ {ω : ℕ → X | ∃ k : ℕ,
          hittingAfter (fun n ω => ω n) Uᶜ 0 ω = k ∧
          hittingAfter (fun n ω => ω n) U 0 ((shift X)^[k] ω) < ⊤} = 0
    ] := by
  have hUmeas : MeasurableSet U := (Set.to_countable U).measurableSet
  tfae_have 1 → 2 := by
    intro hU μ _
    rw [isOpen_markovAccessibilityTopology_iff] at hU
    have hstep : ∀ n : ℕ, ∀ᵐ ω ∂markovChainLaw μ κ, ¬ (ω n ∉ U ∧ ω (n + 1) ∈ U) := by
      intro n
      rw [ae_iff]
      have hev : {ω : ℕ → X | ¬ ¬ (ω n ∉ U ∧ ω (n + 1) ∈ U)} =
          (fun ω : ℕ → X => (ω n, ω (n + 1))) ⁻¹' (Uᶜ ×ˢ U) := by
        ext ω
        simp
      rw [hev, ← Measure.map_apply ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))
        (hUmeas.compl.prod hUmeas), markovChainLaw_map_pair_succ,
        Measure.compProd_apply_prod hUmeas.compl hUmeas]
      refine setLIntegral_eq_zero hUmeas.compl ?_
      intro x hx
      have hxnot : x ∉ preimageStar κ U := fun hmem => hx (hU hmem)
      rw [mem_preimageStar_iff, not_lt, nonpos_iff_eq_zero] at hxnot
      exact hxnot
    filter_upwards [ae_all_iff.mpr hstep] with ω hω
    have hmono : ∀ m n : ℕ, m ≤ n → ω m ∉ U → ω n ∉ U := by
      intro m n hmn hm
      induction n, hmn using Nat.le_induction with
      | base => exact hm
      | succ n _ ih =>
        intro hsucc
        exact hω n ⟨ih, hsucc⟩
    intro m n hmn
    by_cases hmU : ω m ∈ U
    · simp only [hmU, indicator_of_mem, Pi.one_apply]
      by_cases hnU : ω n ∈ U
      · simp [hnU]
      · simp [hnU]
    · have hnU : ω n ∉ U := hmono m n hmn hmU
      simp [hmU, hnU]
  tfae_have 2 → 1 := by
    intro hant
    rw [isOpen_markovAccessibilityTopology_iff]
    intro x hx
    rw [mem_preimageStar_iff] at hx
    by_contra hxU
    have hae := hant (Measure.dirac x)
    have hx0 : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω 0 = x :=
      markovChainLaw_dirac_ae_apply_zero κ x
    have hnot1 : ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ω 1 ∉ U := by
      filter_upwards [hae, hx0] with ω hω h0 h1
      have hle := hω (Nat.zero_le 1)
      dsimp only at hle
      rw [h0] at hle
      simp only [hxU, not_false_eq_true, indicator_of_notMem, h1, indicator_of_mem,
        Pi.one_apply] at hle
      linarith
    have hmeas1 : markovChainLaw (Measure.dirac x) κ {ω : ℕ → X | ω 1 ∈ U} = 0 := by
      simpa only [ae_iff, Classical.not_not] using hnot1
    have hpre : {ω : ℕ → X | ω 1 ∈ U} = (fun ω : ℕ → X => ω 1) ⁻¹' U := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 1) hUmeas,
      Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind (Kernel.measurable _)] at hmeas1
    rw [hmeas1] at hx
    exact lt_irrefl 0 hx
  have hshift : ∀ (k j : ℕ) (ω : ℕ → X), ((shift X)^[k] ω) j = ω (j + k) := by
    intro k
    induction k with
    | zero => intro j ω; rfl
    | succ k ih =>
      intro j ω
      rw [Function.iterate_succ_apply', shift_apply, ih]
      congr 1
      omega
  tfae_have 2 → 3 := by
    intro hant μ _
    have hae_not : ∀ᵐ ω ∂markovChainLaw μ κ, ¬ ∃ k : ℕ,
        hittingAfter (fun n ω => ω n) Uᶜ 0 ω = k ∧
        hittingAfter (fun n ω => ω n) U 0 ((shift X)^[k] ω) < ⊤ := by
      filter_upwards [hant μ] with ω hω
      rintro ⟨k, hkexit, hkret⟩
      have hne_top : hittingAfter (fun n ω => ω n) Uᶜ 0 ω ≠ ⊤ := by
        rw [hkexit]
        exact WithTop.coe_ne_top
      have hkmem : ω (hittingAfter (fun n ω => ω n) Uᶜ 0 ω).untopA ∈ Uᶜ :=
        hittingAfter_mem_set_of_ne_top hne_top
      rw [hkexit] at hkmem
      change ω k ∈ Uᶜ at hkmem
      rw [hittingAfter_zero_lt_top_iff] at hkret
      obtain ⟨j, hjU⟩ := hkret
      rw [hshift] at hjU
      have hjU' : ω (k + j) ∈ U := by
        simpa [Nat.add_comm] using hjU
      have hle := hω (Nat.le_add_right k j)
      simp only [mem_compl_iff] at hkmem
      simp only [hkmem, not_false_eq_true, indicator_of_notMem, hjU', indicator_of_mem,
        Pi.one_apply] at hle
      linarith
    simpa only [ae_iff, Classical.not_not] using hae_not
  tfae_have 3 → 2 := by
    intro hret μ _
    have hae_not : ∀ᵐ ω ∂markovChainLaw μ κ, ¬ ∃ k : ℕ,
        hittingAfter (fun n ω => ω n) Uᶜ 0 ω = k ∧
        hittingAfter (fun n ω => ω n) U 0 ((shift X)^[k] ω) < ⊤ := by
      simpa only [ae_iff, Classical.not_not] using hret μ
    filter_upwards [hae_not] with ω hnotret
    by_cases hant : Antitone (fun n : ℕ => U.indicator (1 : X → ℝ) (ω n))
    · exact hant
    · have hex : ∃ m n : ℕ, m ≤ n ∧ ω m ∉ U ∧ ω n ∈ U := by
        by_contra hall
        push Not at hall
        exact hant fun m n hmn => by
          by_cases hm : ω m ∈ U
          · by_cases hn : ω n ∈ U <;> simp [hm, hn]
          · have hn : ω n ∉ U := hall m n hmn hm
            simp [hm, hn]
      obtain ⟨m, n, hmn, hmU, hnU⟩ := hex
      have hle_m : hittingAfter (fun j ω => ω j) Uᶜ 0 ω ≤ m :=
        hittingAfter_le_of_mem (Nat.zero_le m) hmU
      have hne_top : hittingAfter (fun j ω => ω j) Uᶜ 0 ω ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top hle_m
      obtain ⟨k, hk_eq⟩ := WithTop.ne_top_iff_exists.mp hne_top
      have hk_eq' : hittingAfter (fun j ω => ω j) Uᶜ 0 ω = k := hk_eq.symm
      have hkm : k ≤ m := by
        rw [hk_eq'] at hle_m
        exact WithTop.coe_le_coe.mp hle_m
      have hkn : k ≤ n := hkm.trans hmn
      exfalso
      apply hnotret
      refine ⟨k, hk_eq', ?_⟩
      rw [hittingAfter_zero_lt_top_iff]
      refine ⟨n - k, ?_⟩
      rw [hshift]
      have hidx : n - k + k = n := Nat.sub_add_cancel hkn
      rw [hidx]
      exact hnU
  tfae_finish

omit [Countable X] in
/-- Corollary 4.8 of `arXiv:2610.10591v1`: for every state `x : X`, the minimal open neighborhood
`P_P(x)` equals `{y ∈ X : ℙ_y(τ_x < ∞) > 0}`. -/
theorem minimalOpenSet_eq_setOf_hittingAfter_pos (x : X) :
    minimalOpenSet κ x =
      {y : X | 0 < markovChainLaw (Measure.dirac y) κ
        {ω : ℕ → X | hittingAfter (fun n ω => ω n) {x} 0 ω < ⊤}} := by
  ext y
  rw [mem_minimalOpenSet_iff, mem_ofPred_eq, Kernel.reaches_def,
    setOf_hittingAfter_zero_lt_top_eq_iUnion]
  have heval : ∀ n : ℕ,
      markovChainLaw (Measure.dirac y) κ {ω : ℕ → X | ω n ∈ ({x} : Set X)} = (κ ^ n) y {x} := by
    intro n
    have hpre : {ω : ℕ → X | ω n ∈ ({x} : Set X)} = (fun ω : ℕ → X => ω n) ⁻¹' {x} := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton x),
      Measure.markovChainLaw_map_eval, Measure.dirac_bind (Kernel.measurable _)]
  constructor
  · rintro ⟨n, hn⟩
    rw [← heval n] at hn
    exact lt_of_lt_of_le hn
      (measure_mono (subset_iUnion (fun k : ℕ => {ω : ℕ → X | ω k ∈ ({x} : Set X)}) n))
  · intro hpos
    rw [pos_iff_ne_zero, ne_eq, measure_iUnion_null_iff] at hpos
    push Not at hpos
    obtain ⟨n, hn⟩ := hpos
    rw [heval n] at hn
    exact ⟨n, pos_iff_ne_zero.mpr hn⟩

end CountableDiscrete

end MinimalOpenSets

end Papers.arxiv_2610_10591
