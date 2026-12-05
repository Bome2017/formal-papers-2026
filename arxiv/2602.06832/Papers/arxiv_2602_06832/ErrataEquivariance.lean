module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Fraiman, Michael Nisenzon, "Exact
   recovery for seeded graph matching", arXiv:2602.06832, https://arxiv.org/abs/2602.06832.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2602_06832.AlgorithmsRelaxed
public import Papers.arxiv_2602_06832.GreedyMatching
public import Papers.arxiv_2602_06832.Model

/-!
# Source Counterexamples: Seed Stabilization and Transposition Labeling

Compiling counterexamples on genuine Seeded Correlated Stochastic Block Model (`SCSBM`) carriers
satisfying all standing hypotheses for the first two compiled source discrepancies in
`graph_matching.tex` (`arXiv:2602.06832`):

1. **Seed-set stabilization (`def:plSBM`, `Equivariance`, Algorithms 1–4)**: without requiring
   `StabilizesSeeds R π`, `unrevealedTarget R π ≠ unrevealedSet R`, the naive seed-alignment map
   `fun x ↦ if x ∈ R then π x else x` fails injectivity, and no seed-extending estimator can be
   permutation equivariant under `FixesSeeds R τ`.
2. **Transposition labeling (`lem:transposition_invariance`, `th:lower_SBM`)**: swapping `u, v ∈ U`
   directly in the anonymized graph `B` rather than swapping `π u, π v` violates conditional
   distributional invariance given `u, v ∈ J`, even when `StabilizesSeeds R π` holds.

## Main declarations

- `erratum1_unrevealed_target_mismatch`, `erratum1_naive_seedAlign_not_injective`,
  `erratum1_no_permEquivariant_extendsSeeds`, `erratum1_algorithms_not_permEquivariant`.
- `errataIsolatedSet`, `errataHardIsolatedSet`, `erratum2_transposition_invariance_counterexample`.

## Source correspondence

- `graph_matching.tex`, Sections 2–4 (`def:plSBM`, Equivariance, Algorithms 1–4,
  `lem:transposition_invariance`, `th:lower_SBM`).
-/

@[expose] public section

namespace Papers.arxiv_2602_06832

open MeasureTheory ProbabilityTheory unitInterval Filter
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Seed-set stabilization (`def:plSBM`, `Equivariance`, seeded matching algorithms) -/

section Erratum1SeedStabilization

/-- On `Fin 4` with balanced communities, balanced seeds `R = {0, 1}`, and `π = (0 2)(1 3)`,
`π` fails to stabilize `R`, `unrevealedSet R ≠ unrevealedTarget R π`, and no map extending `π` on
`R` while mapping `unrevealedSet R` into `unrevealedSet R` can be injective or equal `π`. -/
theorem erratum1_unrevealed_target_mismatch :
    let V := Fin 4
    let lab : V → Bool := fun i ↦ decide (i.1 % 2 = 0)
    let R : Finset V := {0, 1}
    let π : Equiv.Perm V := Equiv.swap 0 2 * Equiv.swap 1 3
    IsBalancedCommunities V lab ∧ IsBalancedSeeds V lab R ∧ ¬ StabilizesSeeds R π ∧
      unrevealedSet R ≠ unrevealedTarget R π ∧
      ∀ f : V → V, ExtendsSeeds R π f →
        (∀ u ∈ unrevealedSet R, f u ∈ unrevealedSet R) → ¬ Function.Injective f ∧ f ≠ π := by
  intro V lab R π
  have hbal : IsBalancedCommunities V lab := by rw [isBalancedCommunities_iff]; decide
  have hseeds : IsBalancedSeeds V lab R := by rw [isBalancedSeeds_iff]; decide
  have hπ0 : π 0 = 2 := by decide
  have hπ1 : π 1 = 3 := by decide
  have hπ2 : π 2 = 0 := by decide
  have hnstab : ¬ StabilizesSeeds R π := fun h ↦ by
    have h0 : π 0 ∈ R := h 0 (by decide); rw [hπ0] at h0; exact absurd h0 (by decide)
  have hUneq : unrevealedSet R ≠ unrevealedTarget R π := fun h ↦ by
    have h2U : (2 : V) ∈ unrevealedSet R := by decide
    rw [h, mem_unrevealedTarget] at h2U; exact h2U 0 (by decide) hπ0
  refine ⟨hbal, hseeds, hnstab, hUneq, fun f hfR hfU ↦ ⟨fun hinj ↦ ?_, fun hfeq ↦ ?_⟩⟩
  · have hf0 : f 0 = 2 := (hfR 0 (by decide)).trans hπ0
    have hf1 : f 1 = 3 := (hfR 1 (by decide)).trans hπ1
    have hcases : f 2 = 2 ∨ f 2 = 3 :=
      (by decide : ∀ x : V, x ∈ unrevealedSet R → x = 2 ∨ x = 3) (f 2) (hfU 2 (by decide))
    rcases hcases with h2 | h3
    · exact absurd (hinj (hf0.trans h2.symm)) (by decide)
    · have : (1 : V) = 2 := hinj (hf1.trans h3.symm)
      exact absurd this (by decide)
  · have hf2 : f 2 ∈ unrevealedSet R := hfU 2 (by decide)
    rw [hfeq, hπ2] at hf2
    exact absurd hf2 (by decide)

/-- The naive seed-aligned vertex map `fun x ↦ if x ∈ R then π x else x` fails injectivity on
`Fin 4` when `R = {0, 1}` and `π = (0 2)(1 3)`. -/
theorem erratum1_naive_seedAlign_not_injective :
    let V := Fin 4
    let R : Finset V := {0, 1}
    let π : Equiv.Perm V := Equiv.swap 0 2 * Equiv.swap 1 3
    let P : V → V := fun x ↦ if x ∈ R then π x else x
    P 0 = 2 ∧ P 2 = 2 ∧ ¬ Function.Injective P := by
  intro V R π P
  have h0 : P 0 = 2 := by decide
  have h2 : P 2 = 2 := by decide
  refine ⟨h0, h2, fun hinj ↦ ?_⟩
  have hne : (0 : V) ≠ 2 := by decide
  exact hne (hinj (h0.trans h2.symm))

/-- No seed-extending matching estimator on `Fin 4` can be permutation equivariant when
`R = {0, 1}` and `π = (0 2)(1 3)` does not stabilize `R`. -/
theorem erratum1_no_permEquivariant_extendsSeeds :
    let V := Fin 4
    let lab : V → Bool := fun i ↦ decide (i.1 % 2 = 0)
    let R : Finset V := {0, 1}
    let π : Equiv.Perm V := Equiv.swap 0 2 * Equiv.swap 1 3
    let τ : Equiv.Perm V := Equiv.swap 2 3
    FixesSeeds R τ ∧
      ∀ (est : MatchingEstimator V) (A B : SimpleGraph V),
        ExtendsSeeds R π (est A B π lab) →
        ExtendsSeeds R π (est A (B.comap τ.symm) π lab) →
        (est A (B.comap τ.symm) π lab) 0 = 2 ∧ τ ((est A B π lab) 0) = 3 ∧
          (2 : V) ≠ 3 ∧ ¬ IsPermEquivariant R est := by
  intro V lab R π τ
  have hτ : FixesSeeds R τ := by
    intro r hr
    have h01 : r = 0 ∨ r = 1 := by
      simpa [R] using hr
    rcases h01 with rfl | rfl <;> decide
  refine ⟨hτ, fun est A B h1 h2 ↦ ?_⟩
  have hπ0 : π 0 = 2 := by decide
  have hτ2 : τ 2 = 3 := by decide
  have hest2 : (est A (B.comap τ.symm) π lab) 0 = 2 :=
    (h2 0 (by decide)).trans hπ0
  have hest1 : τ ((est A B π lab) 0) = 3 := by
    rw [h1 0 (by decide), hπ0, hτ2]
  have hne : (2 : V) ≠ 3 := by decide
  refine ⟨hest2, hest1, hne, fun heq ↦ ?_⟩
  have hfun := congrFun (heq A B π lab τ hτ) 0
  simp only [Function.comp_apply] at hfun
  rw [hest2, hest1] at hfun
  exact hne hfun

/-- None of the four concrete seeded matching estimators is permutation equivariant on `Fin 4`
with `R = {0, 1}`. -/
theorem erratum1_algorithms_not_permEquivariant (T : ℕ) :
    let V := Fin 4
    let R : Finset V := {0, 1}
    ¬ IsPermEquivariant R (hungarianEstimator R) ∧
      ¬ IsPermEquivariant R (greedyEstimator R) ∧
      ¬ IsPermEquivariant R (lpMatchingEstimator R) ∧
      ¬ IsPermEquivariant R (fwEstimator R T) := by
  intro V R
  let lab : V → Bool := fun i ↦ decide (i.1 % 2 = 0)
  let π : Equiv.Perm V := Equiv.swap 0 2 * Equiv.swap 1 3
  let τ : Equiv.Perm V := Equiv.swap 2 3
  have hinj : Set.InjOn (π : V → V) R := π.injective.injOn
  have hmain := erratum1_no_permEquivariant_extendsSeeds.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hmain (hungarianEstimator R) ⊥ ⊥
      (hungarianEstimator_extendsSeeds ⊥ ⊥ hinj lab)
      (hungarianEstimator_extendsSeeds ⊥ ((⊥ : SimpleGraph V).comap τ.symm) hinj lab)).2.2.2
  · exact (hmain (greedyEstimator R) ⊥ ⊥
      (greedyEstimator_extendsSeeds ⊥ ⊥ hinj lab)
      (greedyEstimator_extendsSeeds ⊥ ((⊥ : SimpleGraph V).comap τ.symm) hinj lab)).2.2.2
  · exact (hmain (lpMatchingEstimator R) ⊥ ⊥
      (lpMatchingEstimator_extendsSeeds ⊥ ⊥ hinj lab)
      (lpMatchingEstimator_extendsSeeds ⊥ ((⊥ : SimpleGraph V).comap τ.symm) hinj lab)).2.2.2
  · exact (hmain (fwEstimator R T) ⊥ ⊥
      (fwEstimator_extendsSeeds T ⊥ ⊥ hinj lab)
      (fwEstimator_extendsSeeds T ⊥ ((⊥ : SimpleGraph V).comap τ.symm) hinj lab)).2.2.2

end Erratum1SeedStabilization

/-! ### 2. Transposition labeling on hard isolated vertices -/

section Erratum2TranspositionLabeling

/-- Unrevealed vertices having no common incident edge in `A` and `B` under `π`. -/
noncomputable def errataIsolatedSet {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (π : Equiv.Perm V) (A B : SimpleGraph V) : Finset V := by
  classical
  exact (unrevealedSet R).filter fun u ↦ ∀ v : V, ¬ (A.Adj u v ∧ B.Adj (π u) (π v))

lemma errataIsolatedSet_def {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (π : Equiv.Perm V) (A B : SimpleGraph V) :
    errataIsolatedSet R π A B = by
      classical
      exact (unrevealedSet R).filter fun u ↦ ∀ v : V, ¬ (A.Adj u v ∧ B.Adj (π u) (π v)) := rfl

@[simp, grind =]
lemma mem_errataIsolatedSet {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (π : Equiv.Perm V) (A B : SimpleGraph V) (u : V) :
    u ∈ errataIsolatedSet R π A B ↔
      u ∈ unrevealedSet R ∧ ∀ v : V, ¬ (A.Adj u v ∧ B.Adj (π u) (π v)) := by
  classical
  rw [errataIsolatedSet_def, Finset.mem_filter]

lemma errataIsolatedSet_subset {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (π : Equiv.Perm V) (A B : SimpleGraph V) :
    errataIsolatedSet R π A B ⊆ unrevealedSet R := by
  intro u hu
  exact (mem_errataIsolatedSet R π A B u).mp hu |>.1

/-- Hard isolated vertices `J`: unrevealed vertices isolated in `A ∧ B^π`, having no incident
edges within `U` in either graph, and with no `A`-seed neighbor adjacent in `B` to `U_tgt`. -/
noncomputable def errataHardIsolatedSet {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (π : Equiv.Perm V) (A B : SimpleGraph V) : Finset V := by
  classical
  exact (errataIsolatedSet R π A B).filter fun u ↦
    (∀ v ∈ unrevealedSet R, ¬ A.Adj u v ∧ ¬ B.Adj (π u) (π v)) ∧
      (∀ w ∈ unrevealedTarget R π, ∀ r ∈ R, A.Adj u r → ¬ B.Adj w (π r))

lemma errataHardIsolatedSet_def {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (π : Equiv.Perm V) (A B : SimpleGraph V) :
    errataHardIsolatedSet R π A B = by
      classical
      exact (errataIsolatedSet R π A B).filter fun u ↦
        (∀ v ∈ unrevealedSet R, ¬ A.Adj u v ∧ ¬ B.Adj (π u) (π v)) ∧
          (∀ w ∈ unrevealedTarget R π, ∀ r ∈ R, A.Adj u r → ¬ B.Adj w (π r)) := rfl

@[simp, grind =]
lemma mem_errataHardIsolatedSet {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (π : Equiv.Perm V) (A B : SimpleGraph V) (u : V) :
    u ∈ errataHardIsolatedSet R π A B ↔
      u ∈ errataIsolatedSet R π A B ∧
        (∀ v ∈ unrevealedSet R, ¬ A.Adj u v ∧ ¬ B.Adj (π u) (π v)) ∧
        (∀ w ∈ unrevealedTarget R π, ∀ r ∈ R, A.Adj u r → ¬ B.Adj w (π r)) := by
  classical
  rw [errataHardIsolatedSet_def, Finset.mem_filter]

lemma errataHardIsolatedSet_subset {V : Type*} [Fintype V] [DecidableEq V]
    (R : Finset V) (π : Equiv.Perm V) (A B : SimpleGraph V) :
    errataHardIsolatedSet R π A B ⊆ errataIsolatedSet R π A B := by
  intro u hu
  exact (mem_errataHardIsolatedSet R π A B u).mp hu |>.1

private lemma measurableSet_eq_simpleGraph {V : Type*} [Finite V] (G₀ : SimpleGraph V) :
    MeasurableSet ({G : SimpleGraph V | G = G₀} : Set (SimpleGraph V)) := by
  classical
  have hadj : ∀ u v : V, MeasurableSet {G : SimpleGraph V | G.Adj u v} := fun u v ↦ by
    have hm : Measurable (fun G : SimpleGraph V ↦ G.Adj u v) :=
      (measurable_pi_apply v).comp ((measurable_pi_apply u).comp SimpleGraph.measurable_adj)
    have hpre : {G : SimpleGraph V | G.Adj u v} =
        (fun G : SimpleGraph V ↦ G.Adj u v) ⁻¹' {True} := by
      ext G; simp
    rw [hpre]
    exact hm (MeasurableSet.singleton True)
  have heq : ({G : SimpleGraph V | G = G₀} : Set (SimpleGraph V)) =
      ⋂ u : V, ⋂ v : V,
        if G₀.Adj u v then {G : SimpleGraph V | G.Adj u v}
        else {G : SimpleGraph V | ¬ G.Adj u v} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, SimpleGraph.ext_iff, funext_iff, eq_iff_iff]
    constructor
    · intro h u v
      split_ifs with hG0
      · exact (h u v).mpr hG0
      · exact mt (h u v).mp hG0
    · intro h u v
      have huv := h u v
      split_ifs at huv with hG0
      · exact ⟨fun _ ↦ hG0, fun _ ↦ huv⟩
      · exact ⟨fun hG ↦ absurd hG huv, fun h0 ↦ absurd h0 hG0⟩
  rw [heq]
  refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
  split_ifs
  · exact hadj u v
  · exact (hadj u v).compl

/-- Swapping `u, v ∈ U` directly in `B` instead of swapping `π u, π v` breaks conditional
distributional invariance on `{u, v ∈ J}` even when `π` stabilizes `R` and `lab u = lab v`. -/
theorem erratum2_transposition_invariance_counterexample :
    let V := Fin 6
    let lab : V → Bool := fun i ↦ decide (i.1 % 2 = 0)
    let R : Finset V := {0, 1}
    let a : ℝ := 1
    let b : ℝ := 1
    let s : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let π : Equiv.Perm V := Equiv.swap 3 4
    let u : V := 2
    let v : V := 4
    let τ_naive : Equiv.Perm V := Equiv.swap u v
    let A₀ : SimpleGraph V := ⊥
    let B₀ : SimpleGraph V := SimpleGraph.fromEdgeSet {s(4, 5)}
    let J := fun ω : SCBMOmega V ↦ errataHardIsolatedSet R π (graphA ω) (graphB π ω)
    let E : Set (SCBMOmega V) := {ω | u ∈ J ω ∧ v ∈ J ω}
    IsBalancedCommunities V lab ∧ IsBalancedSeeds V lab R ∧ StabilizesSeeds R π ∧
      (0 : ℝ) < a ∧ (0 : ℝ) < b ∧ (s : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      u ≠ v ∧ u ∈ unrevealedSet R ∧ v ∈ unrevealedSet R ∧ lab u = lab v ∧
      0 < (scbmModelMeasure a b s lab).real
        {ω | graphA ω = A₀ ∧ graphB π ω = B₀ ∧ u ∈ J ω ∧ v ∈ J ω} ∧
      (scbmModelMeasure a b s lab).real
        {ω | graphA ω = A₀ ∧ (graphB π ω).comap τ_naive.symm = B₀ ∧ u ∈ J ω ∧ v ∈ J ω} = 0 ∧
      ((scbmModelMeasure a b s lab)[|E]).map (fun ω ↦ (graphA ω, graphB π ω)) ≠
        ((scbmModelMeasure a b s lab)[|E]).map
          (fun ω ↦ (graphA ω, (graphB π ω).comap τ_naive.symm)) := by
  intro V lab R a b s π u v τ_naive A₀ B₀ J E
  have hbal : IsBalancedCommunities V lab := by
    rw [isBalancedCommunities_iff]; decide
  have hseeds : IsBalancedSeeds V lab R := by
    rw [isBalancedSeeds_iff]; decide
  have hstab : StabilizesSeeds R π := by
    intro r hr
    have h01 : r = 0 ∨ r = 1 := by simpa [R] using hr
    rcases h01 with rfl | rfl <;> decide
  have hs_mem : (s : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have huv_ne : u ≠ v := by decide
  have huU : u ∈ unrevealedSet R := by decide
  have hvU : v ∈ unrevealedSet R := by decide
  have hlab_eq : lab u = lab v := by decide
  have hπ2 : π 2 = 2 := by decide
  have hπ3 : π 3 = 4 := by decide
  have hπ4 : π 4 = 3 := by decide
  have hπ5 : π 5 = 5 := by decide
  have hlog_pos : 0 < Real.log (6 : ℝ) := Real.log_pos (by norm_num)
  have hlog_lt : Real.log (6 : ℝ) < 6 := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    linarith
  have hq_mem : ∀ e : EdgeIndex V,
      (edgeProb (Fintype.card V) a b lab e : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro e
    rcases e with ⟨⟨x, y⟩, hne⟩
    have hxy : x ≠ y := by simpa using hne
    have hmk : (⟨s(x, y), hne⟩ : EdgeIndex V) = mkEdgeIndex hxy := rfl
    rw [hmk, edgeProb_mkEdgeIndex]
    have hval : (if lab x = lab y then a else b) * Real.log (Fintype.card V) / Fintype.card V =
        Real.log 6 / 6 := by
      have hcard : (Fintype.card V : ℝ) = 6 := by simp [V]
      rw [hcard]
      split_ifs <;> simp [a, b]
    rw [hval, coe_clampUnit_of_mem (div_nonneg hlog_pos.le (by norm_num))
      (by rw [div_le_one (by norm_num)]; exact hlog_lt.le)]
    exact ⟨div_pos hlog_pos (by norm_num), by rw [div_lt_one (by norm_num)]; exact hlog_lt⟩
  let e₃₅ : EdgeIndex V := mkEdgeIndex (by decide : (3 : V) ≠ 5)
  let ω₀ : SCBMOmega V := fun e ↦ if e = e₃₅ then (true, false, true) else (false, false, false)
  have hA_ω₀ : graphA ω₀ = A₀ := by
    ext x y
    simp only [A₀, SimpleGraph.bot_adj, iff_false]
    intro h
    rcases (graphA_adj_iff ω₀ x y).mp h with ⟨hne, _, h21⟩
    dsimp [ω₀] at h21
    split_ifs at h21
  have hB_ω₀ : graphB π ω₀ = B₀ := by
    ext x y
    simp only [graphB_adj_apply, graphBPrime_adj_iff, B₀, SimpleGraph.fromEdgeSet_adj,
      Set.mem_singleton_iff, ne_eq]
    constructor
    · rintro ⟨hne, h1, _⟩
      dsimp [ω₀] at h1
      split_ifs at h1 with heq
      have hs : s(π.symm x, π.symm y) = s(3, 5) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hs
      have hxy : x ≠ y := fun h ↦ hne (congrArg π.symm h)
      refine ⟨?_, hxy⟩
      rw [Sym2.eq_iff]
      rcases hs with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hx' : x = 4 := by
          have := congrArg π hx
          simpa [hπ3] using this
        have hy' : y = 5 := by
          have := congrArg π hy
          simpa [hπ5] using this
        exact Or.inl ⟨hx', hy'⟩
      · have hx' : x = 5 := by
          have := congrArg π hx
          simpa [hπ5] using this
        have hy' : y = 4 := by
          have := congrArg π hy
          simpa [hπ3] using this
        exact Or.inr ⟨hx', hy'⟩
    · rintro ⟨hxy, hne⟩
      have hsym_ne : π.symm x ≠ π.symm y := fun h ↦ hne (π.symm.injective h)
      refine ⟨hsym_ne, ?_⟩
      have heq : mkEdgeIndex hsym_ne = e₃₅ := by
        apply Subtype.ext
        change s(π.symm x, π.symm y) = s(3, 5)
        rw [Sym2.eq_iff] at hxy ⊢
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨(Equiv.symm_apply_eq π).mpr hπ3.symm,
            (Equiv.symm_apply_eq π).mpr hπ5.symm⟩
        · exact Or.inr ⟨(Equiv.symm_apply_eq π).mpr hπ5.symm,
            (Equiv.symm_apply_eq π).mpr hπ3.symm⟩
      simp [ω₀, heq]
  have hJ_ω₀ : ∀ x ∈ ({u, v} : Finset V), x ∈ J ω₀ := by
    intro x hx
    have hxU : x ∈ unrevealedSet R := by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact huU
      · rw [Finset.mem_singleton.mp hx']; exact hvU
    have hB_no : ∀ y : V, ¬ B₀.Adj (π x) y := by
      intro y hy
      rw [SimpleGraph.fromEdgeSet_adj] at hy
      have hmem : s(π x, y) = s(4, 5) := by simpa [B₀] using hy.1
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rw [hπ2] at hmem
        have h2mem : (2 : V) ∈ s(4, 5) := hmem ▸ Sym2.mem_mk_left (2 : V) y
        exact absurd h2mem (by decide)
      · rw [Finset.mem_singleton.mp hx', hπ4] at hmem
        have h3mem : (3 : V) ∈ s(4, 5) := hmem ▸ Sym2.mem_mk_left (3 : V) y
        exact absurd h3mem (by decide)
    rw [mem_errataHardIsolatedSet, mem_errataIsolatedSet]
    refine ⟨⟨hxU, fun w h ↦ ?_⟩, fun w _ ↦ ?_, fun w _ r _ hAr ↦ ?_⟩
    · rw [hA_ω₀] at h
      exact absurd h.1 (by simp [A₀])
    · constructor
      · rw [hA_ω₀]; simp [A₀]
      · rw [hB_ω₀]; exact hB_no (π w)
    · rw [hA_ω₀] at hAr
      exact absurd hAr (by simp [A₀])
  have huJ_ω₀ : u ∈ J ω₀ := hJ_ω₀ u (Finset.mem_insert_self u {v})
  have hvJ_ω₀ : v ∈ J ω₀ := hJ_ω₀ v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  have hsing_sub : {ω₀} ⊆ {ω | graphA ω = A₀ ∧ graphB π ω = B₀ ∧ u ∈ J ω ∧ v ∈ J ω} := by
    intro ω hω
    rw [Set.mem_singleton_iff] at hω
    subst hω
    exact ⟨hA_ω₀, hB_ω₀, huJ_ω₀, hvJ_ω₀⟩
  have hω₀_pos : 0 < (scbmModelMeasure a b s lab).real {ω₀} := by
    have hpi : {ω₀} = Set.pi Set.univ fun e : EdgeIndex V ↦ {ω₀ e} := by
      ext ω
      simp [funext_iff]
    rw [measureReal_def, scbmModelMeasure_def, scbmBaseMeasure_def, hpi, Measure.pi_pi]
    rw [ENNReal.toReal_prod]
    refine Finset.prod_pos fun e _ ↦ ?_
    rw [← measureReal_def, edgeTripleMeasure_real_singleton]
    have hq := hq_mem e
    have hq_pos : 0 < (berBoolMeasure (edgeProb (Fintype.card V) a b lab e)).real {(ω₀ e).1} := by
      cases (ω₀ e).1
      · rw [berBoolMeasure_real_singleton_false]; linarith [hq.2]
      · rw [berBoolMeasure_real_singleton_true]; exact hq.1
    have hs1_pos : 0 < (berBoolMeasure s).real {(ω₀ e).2.1} := by
      cases (ω₀ e).2.1
      · rw [berBoolMeasure_real_singleton_false]; linarith [hs_mem.2]
      · rw [berBoolMeasure_real_singleton_true]; exact hs_mem.1
    have hs2_pos : 0 < (berBoolMeasure s).real {(ω₀ e).2.2} := by
      cases (ω₀ e).2.2
      · rw [berBoolMeasure_real_singleton_false]; linarith [hs_mem.2]
      · rw [berBoolMeasure_real_singleton_true]; exact hs_mem.1
    exact mul_pos hq_pos (mul_pos hs1_pos hs2_pos)
  have hpos_good : 0 < (scbmModelMeasure a b s lab).real
      {ω | graphA ω = A₀ ∧ graphB π ω = B₀ ∧ u ∈ J ω ∧ v ∈ J ω} :=
    lt_of_lt_of_le hω₀_pos (measureReal_mono hsing_sub)
  have hzero_set :
      {ω : SCBMOmega V |
        graphA ω = A₀ ∧ (graphB π ω).comap τ_naive.symm = B₀ ∧ u ∈ J ω ∧ v ∈ J ω} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hBcomap huJ _
    have hB0_45 : B₀.Adj 4 5 := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨Set.mem_singleton _, by decide⟩
    rw [← hBcomap, SimpleGraph.comap_adj] at hB0_45
    have hτ4 : τ_naive.symm 4 = 2 := by decide
    have hτ5 : τ_naive.symm 5 = 5 := by decide
    rw [hτ4, hτ5] at hB0_45
    have hu2 := ((mem_errataHardIsolatedSet R π (graphA ω) (graphB π ω) u).mp huJ).2.1
      5 (by decide)
    have hB_adj : (graphB π ω).Adj (π u) (π 5) := by
      change (graphB π ω).Adj (π 2) (π 5)
      rwa [hπ2, hπ5]
    exact hu2.2 hB_adj
  have hzero_bad : (scbmModelMeasure a b s lab).real
      {ω | graphA ω = A₀ ∧ (graphB π ω).comap τ_naive.symm = B₀ ∧ u ∈ J ω ∧ v ∈ J ω} = 0 := by
    rw [hzero_set, measureReal_empty]
  have hcond_neq :
      ((scbmModelMeasure a b s lab)[|E]).map (fun ω ↦ (graphA ω, graphB π ω)) ≠
        ((scbmModelMeasure a b s lab)[|E]).map
          (fun ω ↦ (graphA ω, (graphB π ω).comap τ_naive.symm)) := by
    intro heq
    let P := scbmModelMeasure a b s lab
    let S : Set (SimpleGraph V × SimpleGraph V) := {p | p.1 = A₀ ∧ p.2 = B₀}
    have hS_meas : MeasurableSet S := by
      have hS_prod : S = {G : SimpleGraph V | G = A₀} ×ˢ {G : SimpleGraph V | G = B₀} := by
        ext ⟨G₁, G₂⟩; simp [S]
      rw [hS_prod]
      exact (measurableSet_eq_simpleGraph A₀).prod (measurableSet_eq_simpleGraph B₀)
    have hmeas1 : Measurable (fun ω : SCBMOmega V ↦ (graphA ω, graphB π ω)) :=
      measurable_graphPair π
    have hmeas2 : Measurable (fun ω : SCBMOmega V ↦ (graphA ω, (graphB π ω).comap τ_naive.symm)) :=
      measurable_graphA.prodMk (by simpa [graphB_comap_symm] using measurable_graphB (τ_naive * π))
    have hE_meas : MeasurableSet E := .of_discrete
    have hE_pos : P E ≠ 0 := by
      intro h0
      have hsubE : {ω | graphA ω = A₀ ∧ graphB π ω = B₀ ∧ u ∈ J ω ∧ v ∈ J ω} ⊆ E :=
        fun _ h ↦ ⟨h.2.2.1, h.2.2.2⟩
      have hle := measureReal_mono hsubE (μ := P)
      have hEreal : P.real E = 0 := by simp [measureReal_def, h0]
      linarith
    have hval1 : ((P[|E]).map (fun ω ↦ (graphA ω, graphB π ω))).real S > 0 := by
      rw [measureReal_def, Measure.map_apply hmeas1 hS_meas, cond_apply hE_meas,
        ENNReal.toReal_mul]
      change (P E)⁻¹.toReal * P.real (E ∩ (fun ω ↦ (graphA ω, graphB π ω)) ⁻¹' S) > 0
      have hinv_pos : 0 < (P E)⁻¹.toReal := by
        rw [ENNReal.toReal_inv]
        exact inv_pos.mpr (ENNReal.toReal_pos hE_pos (measure_ne_top P E))
      have hinter_eq : E ∩ (fun ω ↦ (graphA ω, graphB π ω)) ⁻¹' S =
          {ω | graphA ω = A₀ ∧ graphB π ω = B₀ ∧ u ∈ J ω ∧ v ∈ J ω} := by
        ext ω; simp [E, S]; tauto
      rw [hinter_eq]
      exact mul_pos hinv_pos hpos_good
    have hval2 :
        ((P[|E]).map (fun ω ↦ (graphA ω, (graphB π ω).comap τ_naive.symm))).real S = 0 := by
      rw [measureReal_def, Measure.map_apply hmeas2 hS_meas, cond_apply hE_meas,
        ENNReal.toReal_mul]
      change (P E)⁻¹.toReal *
        P.real (E ∩ (fun ω ↦ (graphA ω, (graphB π ω).comap τ_naive.symm)) ⁻¹' S) = 0
      have hinter_eq : E ∩ (fun ω ↦ (graphA ω, (graphB π ω).comap τ_naive.symm)) ⁻¹' S =
          {ω | graphA ω = A₀ ∧ (graphB π ω).comap τ_naive.symm = B₀ ∧ u ∈ J ω ∧ v ∈ J ω} := by
        ext ω; simp [E, S]; tauto
      rw [hinter_eq, hzero_bad, mul_zero]
    have hcongr := congrArg (fun M : Measure (SimpleGraph V × SimpleGraph V) ↦ M.real S) heq
    linarith
  exact ⟨hbal, hseeds, hstab, by norm_num, by norm_num, hs_mem, huv_ne, huU, hvU, hlab_eq,
    hpos_good, hzero_bad, hcond_neq⟩

end Erratum2TranspositionLabeling

end Papers.arxiv_2602_06832
