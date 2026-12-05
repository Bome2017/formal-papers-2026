module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Apollonio, Veronica Tora, Davide
   Vergni, "The Critical Patch Size Problem in Random Graphs", arXiv:2604.00624,
   https://arxiv.org/abs/2604.00624. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
public import Papers.arxiv_2604_00624.ThresholdLaw

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
import PaperLib.Probability.Distributions.BinomialMedian
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Probabilistic Bounds on Critical Habitat Size (Theorem 2)

This module formalizes Theorem 2 of Apollonio, Tora, and Vergni
(`arXiv:2604.00624`), together with a verified counterexample documenting the domain boundary
`\epsilon \le 1` in Theorem 2(i):

1. **Habitat spaces & permutation symmetry (`Habitat`, `HabitatWithEdges`,
   `uniformOn_habitatWithEdges_real_isHealthy_eq`, `uniformOn_habitat_real_isHealthy_eq`)**:
   uniform measures on `\mathcal{H}_{n,m}^s` and `\mathcal{H}_n^s` reduce by vertex-permutation
   symmetry to the canonical sink set `standardSinks n s`.
2. **Monotone graph properties & `\mathbb{G}_{n,m}` vs. `\mathbb{G}(n, p)` comparison
   (`uniformRandom_real_le_four_mul_binomialRandom_of_isUpperSet`)**: for any increasing graph
   property `\mathcal{P}` and `m \le \binom{n}{2} p`,
   `\mathbb{P}_{n,m}(\mathcal{P}) \le 4\,\mathbb{P}_{n,p}(\mathcal{P})`.
3. **Theorem 2(i) (`critical_habitat_size_uniform_edges`)**: for `s \ge 1`, `\rho > 0`,
   `\delta \in (0, 1)`, `\epsilon \in (0, 1]`, `p_\epsilon = \rho / ((1 + \epsilon) s)`, and
   `\mu = s p_\epsilon`, whenever `n \ge s + \frac{3\mu}{(\rho - \mu)^2}\log\frac{4}{\delta}` and
   `1 \le m \le p_\epsilon \binom{n}{2}`, at least a `1 - \delta` fraction of habitats in
   `\mathcal{H}_{n,m}^s` are healthy.
4. **Counterexample for `\epsilon > 1` (`theorem_2_i_counterexample_large_eps`)**: at
   `s = 42, n = 43, m = 1, \rho = 99/100, \epsilon = 20, \delta = 1/25`, all hypotheses of
   Theorem 2(i) hold except `\epsilon \le 1`, yet the healthy fraction is
   `861/903 < 24/25 = 1 - \delta`.
5. **Theorem 2(ii) (`critical_habitat_size_uniform_half_healthy`,
   `critical_habitat_size_uniform_half_deadly`)**: under the uniform model `\mathbb{G}(n, 1/2)`,
   habitats with `\rho > s/2` and `n - s \ge \frac{6s}{(s - 2\rho)^2}\log\frac{1}{\delta}` are
   healthy with probability `\ge 1 - \delta`, whereas habitats with `0 < \rho < s/2` and
   `1 \le n - s \le \delta e^{(s - 2\rho)^2 / (4s)}` are deadly with probability `\ge 1 - \delta`.
-/

namespace Papers.arxiv_2604_00624

public section

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
open scoped BigOperators ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Habitat spaces `\mathcal{H}_n^s` and `\mathcal{H}_{n,m}^s` and permutation symmetry -/

section HabitatSpaces

/-- The finite set `\mathcal{H}_n^s` of discrete habitats `(G, S)` on `Fin n` with `#S = s`. -/
abbrev Habitat (n s : ℕ) : Type :=
  {p : SimpleGraph (Fin n) × Finset (Fin n) // #p.2 = s}

/-- The finite set `\mathcal{H}_{n,m}^s` of discrete habitats `(G, S)` on `Fin n` with
`G.edgeSet.ncard = m` and `#S = s`. -/
abbrev HabitatWithEdges (n m s : ℕ) : Type :=
  {p : SimpleGraph (Fin n) × Finset (Fin n) // p.1.edgeSet.ncard = m ∧ #p.2 = s}

private lemma comap_edgeSet_ncard {V : Type*} (perm : Equiv.Perm V)
    (G : SimpleGraph V) :
    (G.comap perm).edgeSet.ncard = G.edgeSet.ncard := by
  have heq : (G.comap perm).edgeSet = Sym2.map perm ⁻¹' G.edgeSet := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp
  rw [heq, Set.ncard_preimage_of_injective_subset_range (Sym2.map.injective perm.injective)]
  intro e _
  induction e using Sym2.ind with | _ u v =>
  exact ⟨s(perm.symm u, perm.symm v), by simp⟩

private lemma measure_finset_coe_eq_sum {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (s : Finset α) :
    μ (s : Set α) = ∑ x ∈ s, μ {x} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq,
      measure_union (Set.disjoint_singleton_left.mpr ha) (Finset.measurableSet s),
      Finset.sum_insert ha, ih]

private lemma measureReal_uniformOn_univ {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] (s : Set α) :
    (ProbabilityTheory.uniformOn (Set.univ : Set α)).real s =
      (s.ncard : ℝ) / ((Set.univ : Set α).ncard : ℝ) := by
  classical
  rw [measureReal_def, ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply MeasurableSet.univ,
    Set.univ_inter, ENNReal.toReal_mul, ENNReal.toReal_inv,
    Measure.count_apply_finite s (Set.toFinite s),
    Measure.count_apply_finite Set.univ (Set.toFinite Set.univ),
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, inv_mul_eq_div,
    Set.ncard_eq_toFinset_card s (Set.toFinite s),
    Set.ncard_eq_toFinset_card Set.univ (Set.toFinite Set.univ)]

private lemma map_perm_toEmbedding_eq_comap_symm {V : Type*} (perm : Equiv.Perm V)
    (G : SimpleGraph V) :
    G.map perm.toEmbedding = G.comap perm.symm := by
  ext u v
  constructor
  · rintro ⟨_, a, b, hab, rfl, rfl⟩
    simpa using hab
  · intro h
    exact ⟨fun huv ↦ (G.ne_of_adj h) (congrArg perm.symm huv),
      perm.symm u, perm.symm v, h, by simp, by simp⟩

/-- For any `S : Finset (Fin n)` with `#S = s`, the `uniformRandom (Fin n) m` probability that
`dirichletEigenvalueOrZero G S ≤ ρ` is independent of `S` and equals that for
`standardSinks n s`. -/
theorem uniformRandom_real_dirichletEigenvalueOrZero_le_eq_standard {n m s : ℕ}
    {S : Finset (Fin n)} (hS : #S = s) (ρ : ℝ) :
    (uniformRandom (Fin n) m).real
        {G : SimpleGraph (Fin n) | dirichletEigenvalueOrZero G S ≤ ρ} =
      (uniformRandom (Fin n) m).real
        {G : SimpleGraph (Fin n) | dirichletEigenvalueOrZero G (standardSinks n s) ≤ ρ} := by
  classical
  obtain ⟨perm, hperm⟩ := exists_perm_standardSinks S hS
  rw [uniformRandom_real_apply, uniformRandom_real_apply]
  congr 2
  refine Set.ncard_congr
    (s := {G : SimpleGraph (Fin n) |
      G ∈ {G | dirichletEigenvalueOrZero G S ≤ ρ} ∧ G.edgeSet.ncard = m})
    (t := {G : SimpleGraph (Fin n) |
      G ∈ {G | dirichletEigenvalueOrZero G (standardSinks n s) ≤ ρ} ∧ G.edgeSet.ncard = m})
    (fun (G : SimpleGraph (Fin n)) _ ↦ G.map perm.toEmbedding)
    (fun G hG ↦ ⟨by
        simp only [Set.mem_ofPred_eq, ← hperm, dirichletEigenvalueOrZero_map]
        exact hG.1,
      by rw [map_perm_toEmbedding_eq_comap_symm, comap_edgeSet_ncard]; exact hG.2⟩)
    (fun G₁ G₂ _ _ h ↦ by
      rw [map_perm_toEmbedding_eq_comap_symm, map_perm_toEmbedding_eq_comap_symm] at h
      ext u v
      have h' := congrArg (fun H : SimpleGraph (Fin n) ↦ H.Adj (perm u) (perm v)) h
      simpa using h')
    (fun H hH ↦ ?_)
  refine ⟨H.map perm.symm.toEmbedding, ?_, ?_⟩
  · have hS_back : (standardSinks n s).map perm.symm.toEmbedding = S := by
      rw [← hperm]
      ext u; simp
    refine ⟨by
        simp only [Set.mem_ofPred_eq, ← hS_back, dirichletEigenvalueOrZero_map]
        exact hH.1,
      by rw [map_perm_toEmbedding_eq_comap_symm, comap_edgeSet_ncard]; exact hH.2⟩
  · rw [map_perm_toEmbedding_eq_comap_symm, map_perm_toEmbedding_eq_comap_symm]
    ext u v
    simp

/-- Across the uniform probability space `ProbabilityTheory.uniformOn Set.univ` on
`HabitatWithEdges n m s`, the fraction of healthy habitats equals
`(uniformRandom (Fin n) m).real {G | dirichletEigenvalueOrZero G (standardSinks n s) ≤ ρ}`. -/
theorem uniformOn_habitatWithEdges_real_isHealthy_eq {n m s : ℕ} (hs : s ≤ n)
    (hm : m ≤ n.choose 2) (ρ : ℝ) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (HabitatWithEdges n m s))).real
        {h : HabitatWithEdges n m s | dirichletEigenvalueOrZero h.1.1 h.1.2 ≤ ρ} =
      (uniformRandom (Fin n) m).real
        {G : SimpleGraph (Fin n) | dirichletEigenvalueOrZero G (standardSinks n s) ≤ ρ} := by
  classical
  rw [measureReal_uniformOn_univ]
  have hcard_univ : (Set.univ : Set (HabitatWithEdges n m s)).ncard =
      n.choose s * (n.choose 2).choose m := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    let eqv : HabitatWithEdges n m s ≃
        {G : SimpleGraph (Fin n) // G.edgeSet.ncard = m} ×
          {S : Finset (Fin n) // #S = s} :=
      { toFun := fun h ↦ ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
        invFun := fun p ↦ ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eqv, Fintype.card_prod, ← Nat.card_eq_fintype_card,
      natCard_edgeSet_ncard_eq, Fintype.card_fin, Fintype.card_finset_len, Fintype.card_fin,
      mul_comm]
  have hcard_num :
      {h : HabitatWithEdges n m s | dirichletEigenvalueOrZero h.1.1 h.1.2 ≤ ρ}.ncard =
        n.choose s *
          {G : SimpleGraph (Fin n) |
            dirichletEigenvalueOrZero G (standardSinks n s) ≤ ρ ∧ G.edgeSet.ncard = m}.ncard := by
    let F : Finset (HabitatWithEdges n m s) :=
      Finset.univ.filter fun h : HabitatWithEdges n m s ↦
        dirichletEigenvalueOrZero h.1.1 h.1.2 ≤ ρ
    have heqF : {h : HabitatWithEdges n m s | dirichletEigenvalueOrZero h.1.1 h.1.2 ≤ ρ} =
        (F : Set (HabitatWithEdges n m s)) := by
      ext h; simp [F]
    rw [heqF, Set.ncard_coe_finset]
    have hpart : #F = ∑ S : {S : Finset (Fin n) // #S = s},
        #(F.filter fun h : HabitatWithEdges n m s ↦ h.1.2 = S.1) := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext h
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun hh ↦ ⟨⟨h.1.2, h.2.2⟩, hh, rfl⟩, fun ⟨_, hh, _⟩ ↦ hh⟩
      · intro S₁ _ S₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro h h₁ h₂
        simp only [Finset.mem_filter] at h₁ h₂
        exact hne (Subtype.ext (h₁.2.symm.trans h₂.2))
    have hfiber : ∀ S : {S : Finset (Fin n) // #S = s},
        #(F.filter fun h : HabitatWithEdges n m s ↦ h.1.2 = S.1) =
          {G : SimpleGraph (Fin n) |
            dirichletEigenvalueOrZero G (standardSinks n s) ≤ ρ ∧ G.edgeSet.ncard = m}.ncard := by
      intro S
      have hbij : #(F.filter fun h : HabitatWithEdges n m s ↦ h.1.2 = S.1) =
          {G : SimpleGraph (Fin n) |
            dirichletEigenvalueOrZero G S.1 ≤ ρ ∧ G.edgeSet.ncard = m}.ncard := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_congr (fun h _ ↦ h.1.1)
          (fun h hh ↦ by
            have hh' := Finset.mem_filter.mp (Finset.mem_coe.mp hh)
            have hρ' := (Finset.mem_filter.mp hh'.1).2
            exact ⟨hh'.2 ▸ hρ', h.2.1⟩)
          (fun h₁ h₂ hh₁ hh₂ heqG ↦ by
            have hS₁ : h₁.1.2 = S.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hh₁)).2
            have hS₂ : h₂.1.2 = S.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hh₂)).2
            exact Subtype.ext (Prod.ext heqG (hS₁.trans hS₂.symm)))
          (fun G hG ↦ by
            refine ⟨⟨(G, S.1), ⟨hG.2, S.2⟩⟩, ?_, rfl⟩
            simp [F, hG.1])
      rw [hbij]
      have heq_prob := uniformRandom_real_dirichletEigenvalueOrZero_le_eq_standard (m := m) S.2 ρ
      rw [uniformRandom_real_apply, uniformRandom_real_apply] at heq_prob
      simp only [Set.mem_ofPred_eq, Fintype.card_fin] at heq_prob
      have hpos : (0 : ℝ) < (((n.choose 2).choose m : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos hm)
      have hcast : ({G : SimpleGraph (Fin n) |
          dirichletEigenvalueOrZero G S.1 ≤ ρ ∧ G.edgeSet.ncard = m}.ncard : ℝ) =
          ({G : SimpleGraph (Fin n) |
            dirichletEigenvalueOrZero G (standardSinks n s) ≤ ρ ∧
              G.edgeSet.ncard = m}.ncard : ℝ) :=
        (div_left_inj₀ hpos.ne').mp heq_prob
      exact Nat.cast_injective hcast
    rw [hpart]
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_finset_len,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  rw [hcard_num, hcard_univ, uniformRandom_real_apply, Nat.cast_mul, Nat.cast_mul]
  simp only [Set.mem_ofPred_eq, Fintype.card_fin]
  have hs_pos : (0 : ℝ) < (n.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs)
  exact mul_div_mul_left _ _ hs_pos.ne'

/-- Across the uniform probability space `ProbabilityTheory.uniformOn Set.univ` on `Habitat n s`,
the fraction of habitats satisfying a predicate `Q : ℝ → Prop` on `dirichletEigenvalueOrZero`
equals `(G(Fin n, half)).real {G | Q (dirichletEigenvalueOrZero G (standardSinks n s))}`. -/
theorem uniformOn_habitat_real_eq_half {n s : ℕ} (hs : s ≤ n) (Q : ℝ → Prop) :
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    (ProbabilityTheory.uniformOn (Set.univ : Set (Habitat n s))).real
        {h : Habitat n s | Q (dirichletEigenvalueOrZero h.1.1 h.1.2)} =
      (G(Fin n, half)).real
        {G : SimpleGraph (Fin n) | Q (dirichletEigenvalueOrZero G (standardSinks n s))} := by
  classical
  intro half
  rw [measureReal_uniformOn_univ]
  have hcard_univ : (Set.univ : Set (Habitat n s)).ncard = n.choose s * 2 ^ n.choose 2 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    let eqv : Habitat n s ≃ SimpleGraph (Fin n) × {S : Finset (Fin n) // #S = s} :=
      { toFun := fun h ↦ ⟨h.1.1, ⟨h.1.2, h.2⟩⟩
        invFun := fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eqv, Fintype.card_prod, ← Nat.card_eq_fintype_card,
      natCard_simpleGraph, Fintype.card_fin, Fintype.card_finset_len, Fintype.card_fin, mul_comm]
  have hhalf_prob : ∀ S : Finset (Fin n),
      (G(Fin n, half)).real {G : SimpleGraph (Fin n) | Q (dirichletEigenvalueOrZero G S)} =
        ({G : SimpleGraph (Fin n) | Q (dirichletEigenvalueOrZero G S)}.ncard : ℝ) /
          (2 : ℝ) ^ n.choose 2 := by
    intro S
    let F : Finset (SimpleGraph (Fin n)) :=
      Finset.univ.filter fun G ↦ Q (dirichletEigenvalueOrZero G S)
    have heqF : {G : SimpleGraph (Fin n) | Q (dirichletEigenvalueOrZero G S)} =
        (F : Set (SimpleGraph (Fin n))) := by ext G; simp [F]
    rw [heqF, Set.ncard_coe_finset, measureReal_def, measure_finset_coe_eq_sum,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
    have hsing : ∀ G : SimpleGraph (Fin n),
        (G(Fin n, half) {G}).toReal = ((2 : ℝ) ^ n.choose 2)⁻¹ := by
      intro G
      change (G(Fin n, half)).real {G} = _
      rw [binomialRandom_real_singleton, Fintype.card_fin]
      have h12 : (1 - (half : ℝ)) = (half : ℝ) := by norm_num [half]
      have hedge_le : G.edgeSet.ncard ≤ n.choose 2 := by
        rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
        exact G.card_edgeFinset_le_card_choose_two.trans_eq (by rw [Fintype.card_fin])
      rw [h12, ← pow_add, Nat.add_sub_of_le hedge_le]
      dsimp [half]
      rw [one_div, inv_pow]
    simp_rw [hsing, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hfiber : ∀ S : {S : Finset (Fin n) // #S = s},
      {G : SimpleGraph (Fin n) | Q (dirichletEigenvalueOrZero G S.1)}.ncard =
        {G : SimpleGraph (Fin n) | Q (dirichletEigenvalueOrZero G (standardSinks n s))}.ncard := by
    intro S
    obtain ⟨perm, hperm⟩ := exists_perm_standardSinks S.1 S.2
    refine Set.ncard_congr (fun (G : SimpleGraph (Fin n)) _ ↦ G.map perm.toEmbedding)
      (fun G hG ↦ by
        simp only [Set.mem_ofPred_eq] at hG ⊢
        rwa [← hperm, dirichletEigenvalueOrZero_map])
      (fun G₁ G₂ _ _ h ↦ by
        rw [map_perm_toEmbedding_eq_comap_symm, map_perm_toEmbedding_eq_comap_symm] at h
        ext u v
        have h' := congrArg (fun H : SimpleGraph (Fin n) ↦ H.Adj (perm u) (perm v)) h
        simpa using h')
      (fun H hH ↦ by
        simp only [Set.mem_ofPred_eq] at hH
        refine ⟨H.map perm.symm.toEmbedding, ?_, ?_⟩
        · simp only [Set.mem_ofPred_eq]
          have hS_back : (standardSinks n s).map perm.symm.toEmbedding = S.1 := by
            rw [← hperm]; ext u; simp
          rwa [← hS_back, dirichletEigenvalueOrZero_map]
        · rw [map_perm_toEmbedding_eq_comap_symm, map_perm_toEmbedding_eq_comap_symm]
          ext u v
          simp)
  have hcard_num :
      {h : Habitat n s | Q (dirichletEigenvalueOrZero h.1.1 h.1.2)}.ncard =
        n.choose s *
          {G : SimpleGraph (Fin n) |
            Q (dirichletEigenvalueOrZero G (standardSinks n s))}.ncard := by
    let F : Finset (Habitat n s) :=
      Finset.univ.filter fun h : Habitat n s ↦ Q (dirichletEigenvalueOrZero h.1.1 h.1.2)
    have heqF : {h : Habitat n s | Q (dirichletEigenvalueOrZero h.1.1 h.1.2)} =
        (F : Set (Habitat n s)) := by ext h; simp [F]
    rw [heqF, Set.ncard_coe_finset]
    have hpart : #F = ∑ S : {S : Finset (Fin n) // #S = s},
        #(F.filter fun h : Habitat n s ↦ h.1.2 = S.1) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext h
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun hh ↦ ⟨⟨h.1.2, h.2⟩, hh, rfl⟩, fun ⟨_, hh, _⟩ ↦ hh⟩
      · intro S₁ _ S₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]; intro h h₁ h₂
        simp only [Finset.mem_filter] at h₁ h₂
        exact hne (Subtype.ext (h₁.2.symm.trans h₂.2))
    have hfib : ∀ S : {S : Finset (Fin n) // #S = s},
        #(F.filter fun h : Habitat n s ↦ h.1.2 = S.1) =
          {G : SimpleGraph (Fin n) |
            Q (dirichletEigenvalueOrZero G (standardSinks n s))}.ncard := by
      intro S
      rw [← hfiber S, ← Set.ncard_coe_finset]
      refine Set.ncard_congr (fun h _ ↦ h.1.1)
        (fun h hh ↦ by
          have hh' := Finset.mem_filter.mp (Finset.mem_coe.mp hh)
          have hQ' := (Finset.mem_filter.mp hh'.1).2
          exact hh'.2 ▸ hQ')
        (fun h₁ h₂ hh₁ hh₂ heqG ↦ by
          have hS₁ : h₁.1.2 = S.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hh₁)).2
          have hS₂ : h₂.1.2 = S.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hh₂)).2
          exact Subtype.ext (Prod.ext heqG (hS₁.trans hS₂.symm)))
        (fun G hG ↦ ⟨⟨(G, S.1), S.2⟩,
          by
            simp only [F, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hG, rfl⟩,
          rfl⟩)
    rw [hpart]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_finset_len,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  rw [hcard_num, hcard_univ, hhalf_prob, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hs_pos : (0 : ℝ) < (n.choose s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hs)
  exact mul_div_mul_left _ _ hs_pos.ne'

end HabitatSpaces

/-! ### 2. Monotone graph property and `\mathbb{G}_{n,m}` vs. `\mathbb{G}(n, p)` comparison -/

section MonotoneComparison

private noncomputable def edgeFinsetOf {V : Type*} (G : SimpleGraph V) (hG : G.edgeSet.Finite) :
    Finset (Sym2 V) :=
  hG.toFinset

private lemma card_edgeFinsetOf {V : Type*} (G : SimpleGraph V) (hG : G.edgeSet.Finite) :
    #(edgeFinsetOf G hG) = G.edgeSet.ncard :=
  (Set.ncard_eq_toFinset_card G.edgeSet hG).symm

private lemma edgeFinsetOf_fromEdgeSet {V : Type*} {S : Finset (Sym2 V)}
    (hS : ∀ e ∈ S, ¬ e.IsDiag)
    (hfin : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).edgeSet.Finite) :
    edgeFinsetOf (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))) hfin = S := by
  have hdisj : Disjoint (S : Set (Sym2 V)) Sym2.diagSet := by
    rw [Set.disjoint_left]; intro e he; exact hS e he
  ext e
  simp [edgeFinsetOf, edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]

private lemma uniformRandom_real_mono_edges_step {V : Type*} [Fintype V]
    {A : Set (SimpleGraph V)} (hA : IsUpperSet A) {m : ℕ}
    (hm : m + 1 ≤ (Fintype.card V).choose 2) :
    (uniformRandom V m).real A ≤ (uniformRandom V (m + 1)).real A := by
  classical
  let N : ℕ := (Fintype.card V).choose 2
  let U : Finset (Sym2 V) := Finset.univ.filter (¬ ·.IsDiag)
  have hU_card : #U = N := by
    rw [← Fintype.card_of_subtype U
        (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))),
      Sym2.card_subtype_not_diag]
  let Am : Finset (SimpleGraph V) := Finset.univ.filter fun G ↦ G ∈ A ∧ G.edgeSet.ncard = m
  let Am1 : Finset (SimpleGraph V) := Finset.univ.filter fun G ↦ G ∈ A ∧ G.edgeSet.ncard = m + 1
  have hAm_ncard : {G ∈ A | G.edgeSet.ncard = m}.ncard = #Am := by
    rw [← Set.ncard_coe_finset]; congr 1; ext G; simp [Am]
  have hAm1_ncard : {G ∈ A | G.edgeSet.ncard = m + 1}.ncard = #Am1 := by
    rw [← Set.ncard_coe_finset]; congr 1; ext G; simp [Am1]
  let P : Finset (SimpleGraph V × SimpleGraph V) :=
    (Am ×ˢ Am1).filter fun p ↦ p.1 ≤ p.2
  have hcount_left : #P = #Am * (N - m) := by
    have h1 : #P = ∑ G ∈ Am, #(Am1.filter fun G' ↦ G ≤ G') := by
      simp only [P, Finset.card_filter, Finset.sum_product]
    rw [h1]
    have hfib : ∀ G ∈ Am, #(Am1.filter fun G' ↦ G ≤ G') = N - m := by
      intro G hG
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Am] at hG
      let EG : Finset (Sym2 V) := (G.edgeSet.toFinite).toFinset
      have hEG_sub : EG ⊆ U := fun e he ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ e, G.not_isDiag_of_mem_edgeSet ((Set.Finite.mem_toFinset _).mp he)⟩
      have hEG_card : #EG = m := by
        rw [← Set.ncard_eq_toFinset_card G.edgeSet G.edgeSet.toFinite, hG.2]
      have hbij : #(Am1.filter fun G' ↦ G ≤ G') = #(U \ EG) := by
        refine (Finset.card_bij
          (fun e _ ↦ SimpleGraph.fromEdgeSet ((insert e EG : Finset (Sym2 V)) : Set (Sym2 V)))
          ?_ ?_ ?_).symm
        · intro e he
          have heU : e ∈ U := (Finset.mem_sdiff.mp he).1
          have heEG : e ∉ EG := (Finset.mem_sdiff.mp he).2
          have hsubU : insert e EG ⊆ U := Finset.insert_subset heU hEG_sub
          have hdisj : Disjoint ((insert e EG : Finset (Sym2 V)) : Set (Sym2 V)) Sym2.diagSet := by
            rw [Set.disjoint_left]; intro x hx
            exact (Finset.mem_filter.mp (hsubU (Finset.mem_coe.mp hx))).2
          let G' := SimpleGraph.fromEdgeSet ((insert e EG : Finset (Sym2 V)) : Set (Sym2 V))
          have hle : G ≤ G' := by
            rw [← edgeSet_subset_edgeSet]
            intro x hx
            have hxEG : x ∈ EG := (Set.Finite.mem_toFinset _).mpr hx
            dsimp [G']
            rw [edgeSet_fromEdgeSet, hdisj.sdiff_eq_left]
            exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hxEG)
          have hcard' : G'.edgeSet.ncard = m + 1 := by
            rw [edgeSet_fromEdgeSet, hdisj.sdiff_eq_left, Set.ncard_coe_finset,
              Finset.card_insert_of_notMem heEG, hEG_card]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ G', hA hle hG.1, hcard'⟩, hle⟩
        · intro e₁ he₁ e₂ he₂ heqG
          have he₁U : e₁ ∈ U := (Finset.mem_sdiff.mp he₁).1
          have he₂U : e₂ ∈ U := (Finset.mem_sdiff.mp he₂).1
          have he₁EG : e₁ ∉ EG := (Finset.mem_sdiff.mp he₁).2
          have he₂EG : e₂ ∉ EG := (Finset.mem_sdiff.mp he₂).2
          have h1' := edgeFinsetOf_fromEdgeSet
            (fun x hx ↦ (Finset.mem_filter.mp ((Finset.insert_subset he₁U hEG_sub) hx)).2)
            (Set.toFinite _)
          have h2' := edgeFinsetOf_fromEdgeSet
            (fun x hx ↦ (Finset.mem_filter.mp ((Finset.insert_subset he₂U hEG_sub) hx)).2)
            (Set.toFinite _)
          have hins : insert e₁ EG = insert e₂ EG := by
            rw [← h1', ← h2']
            simp only [edgeFinsetOf, heqG]
          have hmem : e₁ ∈ insert e₂ EG := hins ▸ Finset.mem_insert_self e₁ EG
          exact (Finset.mem_insert.mp hmem).resolve_right he₁EG
        · intro G' hG'
          obtain ⟨hG'Am1, hle⟩ := Finset.mem_filter.mp hG'
          obtain ⟨_, _, hcard'⟩ := Finset.mem_filter.mp hG'Am1
          let EG' : Finset (Sym2 V) := (G'.edgeSet.toFinite).toFinset
          have hEG'_card : #EG' = m + 1 := by
            rw [← Set.ncard_eq_toFinset_card G'.edgeSet G'.edgeSet.toFinite, hcard']
          have hsub : EG ⊆ EG' := fun x hx ↦
            (Set.Finite.mem_toFinset _).mpr
              ((edgeSet_subset_edgeSet.mpr hle) ((Set.Finite.mem_toFinset _).mp hx))
          have hsdiff_card : #(EG' \ EG) = 1 := by
            rw [Finset.card_sdiff_of_subset hsub, hEG'_card, hEG_card]; omega
          obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hsdiff_card
          have he_mem : e ∈ EG' \ EG := he_eq ▸ Finset.mem_singleton_self e
          have heEG' : e ∈ EG' := (Finset.mem_sdiff.mp he_mem).1
          have heEG : e ∉ EG := (Finset.mem_sdiff.mp he_mem).2
          have heU : e ∈ U := Finset.mem_filter.mpr
            ⟨Finset.mem_univ e, G'.not_isDiag_of_mem_edgeSet ((Set.Finite.mem_toFinset _).mp heEG')⟩
          refine ⟨e, Finset.mem_sdiff.mpr ⟨heU, heEG⟩, ?_⟩
          have hins : insert e EG = EG' := by
            rw [← Finset.union_sdiff_of_subset hsub, he_eq, Finset.union_comm,
              Finset.singleton_union]
          ext u v
          rw [fromEdgeSet_adj, Finset.mem_coe, hins]
          have hneq : u ≠ v → (s(u, v) ∈ EG' ↔ G'.Adj u v) := fun _ ↦ by
            simp [EG', mem_edgeSet]
          by_cases huv : u = v
          · subst huv; simp
          · simp [huv, hneq huv]
      rw [hbij, Finset.card_sdiff_of_subset hEG_sub, hU_card, hEG_card]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have hcount_right : #P ≤ #Am1 * (m + 1) := by
    have h1 : #P = ∑ G' ∈ Am1, #(Am.filter fun G ↦ G ≤ G') := by
      simp only [P, Finset.card_filter, Finset.sum_product]
      rw [Finset.sum_comm]
    rw [h1]
    have hfib : ∀ G' ∈ Am1, #(Am.filter fun G ↦ G ≤ G') ≤ m + 1 := by
      intro G' hG'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Am1] at hG'
      let EG' : Finset (Sym2 V) := (G'.edgeSet.toFinite).toFinset
      have hEG'_card : #EG' = m + 1 := by
        rw [← Set.ncard_eq_toFinset_card G'.edgeSet G'.edgeSet.toFinite, hG'.2]
      obtain ⟨e₀, _⟩ := Finset.card_pos.mp (by omega : 0 < #EG')
      have hex_uniq : ∀ G ∈ Am.filter (fun G ↦ G ≤ G'),
          ∃ e, EG' \ (G.edgeSet.toFinite).toFinset = {e} := by
        intro G hG
        obtain ⟨hGAm, hle⟩ := Finset.mem_filter.mp hG
        obtain ⟨_, _, hcardG⟩ := Finset.mem_filter.mp hGAm
        have hsub : (G.edgeSet.toFinite).toFinset ⊆ EG' := fun x hx ↦
          (Set.Finite.mem_toFinset _).mpr
            ((edgeSet_subset_edgeSet.mpr hle) ((Set.Finite.mem_toFinset _).mp hx))
        have hEG_c : #(G.edgeSet.toFinite).toFinset = m := by
          rw [← Set.ncard_eq_toFinset_card G.edgeSet G.edgeSet.toFinite, hcardG]
        refine Finset.card_eq_one.mp ?_
        rw [Finset.card_sdiff_of_subset hsub, hEG'_card, hEG_c]; omega
      let f : SimpleGraph V → Sym2 V := fun G ↦
        if h : ∃ e, EG' \ (G.edgeSet.toFinite).toFinset = {e} then Classical.choose h else e₀
      calc #(Am.filter fun G ↦ G ≤ G')
          ≤ #EG' := by
            refine Finset.card_le_card_of_injOn f ?_ ?_
            · intro G hG
              have hex := hex_uniq G hG
              have hf : f G = Classical.choose hex := dite_eq_left hex
              have hspec := Classical.choose_spec hex
              rw [← hf] at hspec
              have hmem : f G ∈ EG' \ (G.edgeSet.toFinite).toFinset := by
                rw [hspec]; exact Finset.mem_singleton_self _
              exact (Finset.mem_sdiff.mp hmem).1
            · intro G₁ hG₁ G₂ hG₂ heq_e
              have hex1 := hex_uniq G₁ hG₁
              have hex2 := hex_uniq G₂ hG₂
              have hf1 : f G₁ = Classical.choose hex1 := dite_eq_left hex1
              have hs1 := Classical.choose_spec hex1
              rw [← hf1] at hs1
              have hf2 : f G₂ = Classical.choose hex2 := dite_eq_left hex2
              have hs2 := Classical.choose_spec hex2
              rw [← hf2] at hs2
              have hsub1 : (G₁.edgeSet.toFinite).toFinset ⊆ EG' := fun x hx ↦
                (Set.Finite.mem_toFinset _).mpr
                  ((edgeSet_subset_edgeSet.mpr (Finset.mem_filter.mp hG₁).2)
                    ((Set.Finite.mem_toFinset _).mp hx))
              have hsub2 : (G₂.edgeSet.toFinite).toFinset ⊆ EG' := fun x hx ↦
                (Set.Finite.mem_toFinset _).mpr
                  ((edgeSet_subset_edgeSet.mpr (Finset.mem_filter.mp hG₂).2)
                    ((Set.Finite.mem_toFinset _).mp hx))
              have hsdiff_eq : EG' \ (G₁.edgeSet.toFinite).toFinset =
                  EG' \ (G₂.edgeSet.toFinite).toFinset := by
                rw [hs1, hs2, heq_e]
              have hfin_eq : (G₁.edgeSet.toFinite).toFinset = (G₂.edgeSet.toFinite).toFinset := by
                rw [← Finset.sdiff_sdiff_eq_self hsub1, ← Finset.sdiff_sdiff_eq_self hsub2,
                  hsdiff_eq]
              ext u v
              rw [← mem_edgeSet, ← Set.Finite.mem_toFinset (G₁.edgeSet.toFinite), hfin_eq,
                Set.Finite.mem_toFinset, mem_edgeSet]
        _ = m + 1 := hEG'_card
    calc ∑ G' ∈ Am1, #(Am.filter fun G ↦ G ≤ G')
        ≤ ∑ _G' ∈ Am1, (m + 1) := Finset.sum_le_sum hfib
      _ = #Am1 * (m + 1) := by rw [Finset.sum_const, smul_eq_mul]
  rw [uniformRandom_real_apply, uniformRandom_real_apply, hAm_ncard, hAm1_ncard]
  have hcho : N.choose m * (N - m) = N.choose (m + 1) * (m + 1) := by
    have h := Nat.choose_succ_right_eq N m
    omega
  have hpos1 : (0 : ℝ) < ((N.choose m : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega : m ≤ N))
  have hpos2 : (0 : ℝ) < ((N.choose (m + 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hm)
  rw [div_le_div_iff₀ hpos1 hpos2]
  have hnat_ineq : (#Am * N.choose (m + 1)) * (N - m) ≤ (#Am1 * N.choose m) * (N - m) := by
    calc (#Am * N.choose (m + 1)) * (N - m)
        = (#Am * (N - m)) * N.choose (m + 1) := by ring
      _ ≤ (#Am1 * (m + 1)) * N.choose (m + 1) :=
          Nat.mul_le_mul_right _ (hcount_left ▸ hcount_right)
      _ = #Am1 * (N.choose (m + 1) * (m + 1)) := by ring
      _ = #Am1 * (N.choose m * (N - m)) := by rw [hcho]
      _ = (#Am1 * N.choose m) * (N - m) := by ring
  have hnat_cancel : #Am * N.choose (m + 1) ≤ #Am1 * N.choose m :=
    Nat.le_of_mul_le_mul_right hnat_ineq (Nat.sub_pos_of_lt hm)
  exact_mod_cast hnat_cancel

private lemma uniformRandom_real_mono_edges {V : Type*} [Fintype V]
    {A : Set (SimpleGraph V)} (hA : IsUpperSet A) {m k : ℕ}
    (hmk : m ≤ k) (hk : k ≤ (Fintype.card V).choose 2) :
    (uniformRandom V m).real A ≤ (uniformRandom V k).real A := by
  induction k, hmk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih =>
    exact (ih (Nat.le_of_succ_le hk)).trans (uniformRandom_real_mono_edges_step hA hk)

/-- **Standard `\mathbb{G}_{n,m}` vs. `\mathbb{G}(n, p)` comparison for increasing properties**:
for any upper set `A : Set (SimpleGraph V)`, `m ≤ (Fintype.card V).choose 2`, and `p : unitInterval`
with `(m : ℝ) ≤ ((Fintype.card V).choose 2 : ℝ) * (p : ℝ)`,
`(uniformRandom V m).real A ≤ 4 * (G(V, p)).real A`. -/
theorem uniformRandom_real_le_four_mul_binomialRandom_of_isUpperSet {V : Type*} [Fintype V]
    {A : Set (SimpleGraph V)} (hA : IsUpperSet A) {m : ℕ}
    (hm : m ≤ (Fintype.card V).choose 2) {p : unitInterval}
    (hmp : (m : ℝ) ≤ (((Fintype.card V).choose 2 : ℕ) : ℝ) * (p : ℝ)) :
    (uniformRandom V m).real A ≤ 4 * (G(V, p)).real A := by
  let N : ℕ := (Fintype.card V).choose 2
  by_cases hN0 : N = 0
  · have hm0 : m = 0 := by omega
    subst hm0
    have hsub : Subsingleton V := by
      by_contra hns
      rw [not_subsingleton_iff_nontrivial] at hns
      have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
      have hpos : 0 < N := Nat.choose_pos h2
      omega
    have hbin0 : (G(V, p)).real A = (uniformRandom V 0).real A := by
      rw [binomialRandom_of_subsingleton, uniformRandom_zero]
    linarith [measureReal_nonneg (μ := uniformRandom V 0) (s := A)]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  let p₀ : unitInterval := ⟨(m : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg m) hN_pos.le,
    (div_le_one hN_pos).mpr (Nat.cast_le.mpr hm)⟩
  have hp₀_le : p₀ ≤ p := by
    change (m : ℝ) / (N : ℝ) ≤ (p : ℝ)
    rwa [div_le_iff₀ hN_pos, mul_comm]
  have hfloor : Nat.floor ((N : ℝ) * (p₀ : ℝ)) = m := by
    have hmul : (N : ℝ) * (p₀ : ℝ) = (m : ℝ) := mul_div_cancel₀ _ hN_pos.ne'
    rw [hmul, Nat.floor_natCast]
  have hmed : (1 / 4 : ℝ) ≤ Bin(N, p₀).real (Set.Ici m) := by
    have hhalf := ProbabilityTheory.one_half_lt_binomial_real_Ici_floor N p₀
    rw [hfloor] at hhalf
    linarith
  have hmix : (uniformRandom V m).real A * Bin(N, p₀).real (Set.Ici m) ≤ (G(V, p₀)).real A := by
    rw [binomialRandom_real_apply_eq_sum_uniformRandom p₀ A]
    have hbin_sum : Bin(N, p₀).real (Set.Ici m) =
        ∑ k ∈ Finset.Icc m N,
          ((N.choose k : ℝ) * (p₀ : ℝ) ^ k * (1 - (p₀ : ℝ)) ^ (N - k)) := by
      have heq : (Set.Ici m : Set ℕ) = ↑(Finset.Icc m N) ∪ Set.Ioi N := by
        ext k; simp only [Set.mem_Ici, Set.mem_union, Finset.mem_coe, Finset.mem_Icc, Set.mem_Ioi]
        omega
      have hdisj_Ioi : Disjoint (↑(Finset.Icc m N) : Set ℕ) (Set.Ioi N) := by
        rw [Set.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_Ioi] at hk1 hk2; omega
      have hIoi0 : Bin(N, p₀) (Set.Ioi N) = 0 := by
        rw [← Set.biUnion_of_singleton (Set.Ioi N), measure_biUnion_null_iff (Set.to_countable _)]
        intro k hk
        have h0 : (Bin(N, p₀) {k}).toReal = 0 := by
          change Bin(N, p₀).real {k} = 0
          rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (Set.mem_Ioi.mp hk)]
          simp
        rcases (ENNReal.toReal_eq_zero_iff _).mp h0 with h | h
        · exact h
        · exact absurd h (measure_ne_top _ _)
      rw [measureReal_def, heq, measure_union hdisj_Ioi measurableSet_Ioi, hIoi0, add_zero,
        measure_finset_coe_eq_sum, ENNReal.toReal_sum (fun k _ ↦ measure_ne_top _ _)]
      have hsing : ∀ k : ℕ,
          (Bin(N, p₀) {k}).toReal =
            (N.choose k : ℝ) * (p₀ : ℝ) ^ k * (1 - (p₀ : ℝ)) ^ (N - k) := fun k ↦ by
        change Bin(N, p₀).real {k} = _; rw [binomial_real_singleton]
      simp_rw [hsing]
    rw [hbin_sum, Finset.mul_sum]
    have hsub_range : Finset.Icc m N ⊆ Finset.range (N + 1) := fun k hk ↦ by
      simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    calc ∑ k ∈ Finset.Icc m N,
            (uniformRandom V m).real A *
              ((N.choose k : ℝ) * (p₀ : ℝ) ^ k * (1 - (p₀ : ℝ)) ^ (N - k))
        ≤ ∑ k ∈ Finset.Icc m N,
            ((N.choose k : ℝ) * (p₀ : ℝ) ^ k * (1 - (p₀ : ℝ)) ^ (N - k)) *
              (uniformRandom V k).real A := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          obtain ⟨hmk, hkN⟩ := Finset.mem_Icc.mp hk
          have hw_nn : 0 ≤ (N.choose k : ℝ) * (p₀ : ℝ) ^ k * (1 - (p₀ : ℝ)) ^ (N - k) :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p₀.2.1 _))
              (pow_nonneg (sub_nonneg.mpr p₀.2.2) _)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (uniformRandom_real_mono_edges hA hmk hkN) hw_nn
      _ ≤ ∑ k ∈ Finset.range (N + 1),
            ((N.choose k : ℝ) * (p₀ : ℝ) ^ k * (1 - (p₀ : ℝ)) ^ (N - k)) *
              (uniformRandom V k).real A :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun k _ _ ↦ by
            refine mul_nonneg ?_ measureReal_nonneg
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p₀.2.1 _))
              (pow_nonneg (sub_nonneg.mpr p₀.2.2) _)
  have hstep1 : (uniformRandom V m).real A ≤ 4 * (G(V, p₀)).real A := by
    nlinarith [measureReal_nonneg (μ := uniformRandom V m) (s := A)]
  exact hstep1.trans (mul_le_mul_of_nonneg_left
    (binomialRandom_real_mono_of_isUpperSet hA hp₀_le) (by norm_num))

end MonotoneComparison

/-! ### 3. Critical habitat size theorems and `\epsilon > 1` counterexample (Theorem 2) -/

section CriticalSize

private lemma isUpperSet_dirichletEigenvalueOrZero_ge {n s : ℕ} (hs : s < n) (ρ : ℝ) :
    IsUpperSet {G : SimpleGraph (Fin n) | ρ ≤ dirichletEigenvalueOrZero G (standardSinks n s)} := by
  have : Nonempty (NonSink (Fin n) (standardSinks n s)) :=
    (nonempty_nonSink_iff _).mpr (by rw [card_standardSinks hs.le, Fintype.card_fin]; exact hs)
  intro G₁ G₂ hle hG₁
  simp only [Set.mem_ofPred_eq, dirichletEigenvalueOrZero_of_nonempty] at hG₁ ⊢
  exact hG₁.trans (dirichletEigenvalue_mono hle (standardSinks n s))

/-- **Theorem 2(i)**: for `1 ≤ s`, `0 < ρ`, `δ ∈ (0, 1)`, `ε ∈ (0, 1]`,
`p_ε = ρ / ((1 + ε) s)`, and `μ = s * p_ε`, whenever
`n ≥ s + (3 * μ / (ρ - μ) ^ 2) * log (4 / δ)` and `1 ≤ m ≤ min (n.choose 2) (p_ε * n.choose 2)`,
all but at most a `δ` fraction of habitats in `\mathcal{H}_{n,m}^s` are healthy. -/
theorem critical_habitat_size_uniform_edges {s n m : ℕ} {ρ δ ε : ℝ}
    (hs1 : 1 ≤ s) (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hn : (s : ℝ) +
      (3 * ((s : ℝ) * (ρ / ((1 + ε) * (s : ℝ)))) /
        (ρ - (s : ℝ) * (ρ / ((1 + ε) * (s : ℝ)))) ^ 2) * Real.log (4 / δ) ≤ (n : ℝ))
    (hm1 : 1 ≤ m) (hm_le : m ≤ n.choose 2)
    (hm : (m : ℝ) ≤ (ρ / ((1 + ε) * (s : ℝ))) * ((n.choose 2 : ℕ) : ℝ)) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (HabitatWithEdges n m s))).real
        {h : HabitatWithEdges n m s | dirichletEigenvalueOrZero h.1.1 h.1.2 ≤ ρ} ≥ 1 - δ := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have h1e_pos : 0 < 1 + ε := by linarith
  let p_eps : ℝ := ρ / ((1 + ε) * (s : ℝ))
  let μ : ℝ := (s : ℝ) * p_eps
  have hp_pos : 0 < p_eps := div_pos hρ (mul_pos h1e_pos hs_pos)
  have hμ_eq : μ = ρ / (1 + ε) := by
    dsimp [μ, p_eps]; field_simp [hs_pos.ne', h1e_pos.ne']
  have hμ_pos : 0 < μ := by rw [hμ_eq]; exact div_pos hρ h1e_pos
  have hρ_sub_μ : ρ - μ = ε * μ := by
    rw [hμ_eq]; field_simp [h1e_pos.ne']; ring
  have hlog_pos : 0 < Real.log (4 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hns_gt : (s : ℝ) < (n : ℝ) := by
    have hterm_pos : 0 < (3 * μ / (ρ - μ) ^ 2) * Real.log (4 / δ) := by
      rw [hρ_sub_μ]; positivity
    linarith
  have hsn : s < n := Nat.cast_lt.mp hns_gt
  have : Nonempty (NonSink (Fin n) (standardSinks n s)) :=
    (nonempty_nonSink_iff _).mpr (by rw [card_standardSinks hsn.le, Fintype.card_fin]; exact hsn)
  have : IsProbabilityMeasure (uniformRandom (Fin n) m) :=
    isProbabilityMeasure_uniformRandom (by rw [Fintype.card_fin]; exact hm_le)
  rw [ge_iff_le, uniformOn_habitatWithEdges_real_isHealthy_eq hsn.le hm_le ρ]
  by_cases hp1 : 1 ≤ p_eps
  · have hρ_gt_s : (s : ℝ) < ρ := by
      have h1 : (1 + ε) * (s : ℝ) ≤ ρ := (one_le_div (mul_pos h1e_pos hs_pos)).mp hp1
      nlinarith
    have huniv : {G : SimpleGraph (Fin n) |
        dirichletEigenvalueOrZero G (standardSinks n s) ≤ ρ} = Set.univ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, dirichletEigenvalueOrZero_of_nonempty]
      exact (dirichletEigenvalue_le_avgSinkDegree G (standardSinks n s)).trans
        ((avgSinkDegree_le_card_sinks G (standardSinks n s)).trans
          (by rw [card_standardSinks hsn.le]; exact hρ_gt_s.le))
    rw [huniv, probReal_univ]
    linarith
  · push Not at hp1
    let p₀ : unitInterval := ⟨p_eps, hp_pos.le, hp1.le⟩
    let A : Set (SimpleGraph (Fin n)) :=
      {G : SimpleGraph (Fin n) | ρ ≤ dirichletEigenvalueOrZero G (standardSinks n s)}
    have hA_upper : IsUpperSet A := isUpperSet_dirichletEigenvalueOrZero_ge hsn ρ
    have hm' : (m : ℝ) ≤ (((Fintype.card (Fin n)).choose 2 : ℕ) : ℝ) * (p₀ : ℝ) := by
      rw [Fintype.card_fin, mul_comm]; linarith [hm, hm_pos]
    have hcomp : (uniformRandom (Fin n) m).real A ≤ 4 * (G(Fin n, p₀)).real A :=
      uniformRandom_real_le_four_mul_binomialRandom_of_isUpperSet hA_upper
        (by rw [Fintype.card_fin]; exact hm_le) hm'
    have hA_sub : A ⊆ {G : SimpleGraph (Fin n) |
        (1 + ε) * ((p₀ : ℝ) * (((s * (n - s) : ℕ) : ℝ))) ≤
          (boundaryEdgeCount G (standardSinks n s) : ℝ)} := by
      intro G hG
      simp only [A, Set.mem_ofPred_eq, dirichletEigenvalueOrZero_of_nonempty] at hG ⊢
      have hle_avg : ρ ≤ avgSinkDegree G (standardSinks n s) :=
        hG.trans (dirichletEigenvalue_le_avgSinkDegree G (standardSinks n s))
      have hcard_ns : ∀ inst : Fintype (NonSink (Fin n) (standardSinks n s)),
          @Fintype.card _ inst = n - s := fun _ ↦ by
        convert card_nonSink (standardSinks n s)
        · exact (Fintype.card_fin n).symm
        · exact (card_standardSinks hsn.le).symm
      rw [avgSinkDegree_def, hcard_ns _] at hle_avg
      have hns_pos : (0 : ℝ) < ((n - s : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hsn)
      have hmul : ρ * ((n - s : ℕ) : ℝ) ≤ (boundaryEdgeCount G (standardSinks n s) : ℝ) :=
        (le_div_iff₀ hns_pos).mp hle_avg
      have hρ_eq : ρ = (1 + ε) * μ := by rw [hμ_eq]; field_simp [h1e_pos.ne']
      calc (1 + ε) * ((p₀ : ℝ) * (((s * (n - s) : ℕ) : ℝ)))
          = ((1 + ε) * μ) * ((n - s : ℕ) : ℝ) := by
              dsimp [μ, p₀]; push_cast; ring
        _ = ρ * ((n - s : ℕ) : ℝ) := by rw [← hρ_eq]
        _ ≤ (boundaryEdgeCount G (standardSinks n s) : ℝ) := hmul
    have hbin_le : (G(Fin n, p₀)).real A ≤
        Real.exp (-((p₀ : ℝ) * (((s * (n - s) : ℕ) : ℝ))) * ε ^ 2 / 3) :=
      (measureReal_mono hA_sub (measure_ne_top _ _)).trans
        (measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial
          (hasLaw_boundaryEdgeCount_binomialRandom hsn.le p₀) hε0.le hε1)
    have hns_ge : (3 * μ / (ρ - μ) ^ 2) * Real.log (4 / δ) ≤ ((n - s : ℕ) : ℝ) := by
      rw [Nat.cast_sub hsn.le]; linarith
    have hexp_arg : Real.log (4 / δ) ≤
        ((p₀ : ℝ) * (((s * (n - s) : ℕ) : ℝ))) * ε ^ 2 / 3 := by
      have h1 : (3 / (ε ^ 2 * μ)) * Real.log (4 / δ) ≤ ((n - s : ℕ) : ℝ) := by
        calc (3 / (ε ^ 2 * μ)) * Real.log (4 / δ)
            = (3 * μ / (ρ - μ) ^ 2) * Real.log (4 / δ) := by
                rw [hρ_sub_μ]; field_simp [hε0.ne', hμ_pos.ne']
          _ ≤ ((n - s : ℕ) : ℝ) := hns_ge
      have h2 : 3 * Real.log (4 / δ) ≤ (ε ^ 2 * μ) * ((n - s : ℕ) : ℝ) := by
        have hpos : 0 < ε ^ 2 * μ := by positivity
        have h1' : (3 * Real.log (4 / δ)) / (ε ^ 2 * μ) ≤ ((n - s : ℕ) : ℝ) := by
          calc (3 * Real.log (4 / δ)) / (ε ^ 2 * μ)
              = (3 / (ε ^ 2 * μ)) * Real.log (4 / δ) := by ring
            _ ≤ ((n - s : ℕ) : ℝ) := h1
        exact ((div_le_iff₀ hpos).mp h1').trans_eq (mul_comm _ _)
      have h3 : (ε ^ 2 * μ) * ((n - s : ℕ) : ℝ) =
          ((p₀ : ℝ) * (((s * (n - s) : ℕ) : ℝ))) * ε ^ 2 := by
        dsimp [μ, p₀]; push_cast; ring
      linarith
    have hexp_le : Real.exp (-((p₀ : ℝ) * (((s * (n - s) : ℕ) : ℝ))) * ε ^ 2 / 3) ≤ δ / 4 := by
      calc Real.exp (-((p₀ : ℝ) * (((s * (n - s) : ℕ) : ℝ))) * ε ^ 2 / 3)
          ≤ Real.exp (-Real.log (4 / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (4 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ0)]
        _ = δ / 4 := by field_simp [hδ0.ne']
    have hA_le_δ : (uniformRandom (Fin n) m).real A ≤ δ := by
      have : (G(Fin n, p₀)).real A ≤ δ / 4 := hbin_le.trans hexp_le
      linarith
    have hcompl_sub : Aᶜ ⊆
        {G : SimpleGraph (Fin n) | dirichletEigenvalueOrZero G (standardSinks n s) ≤ ρ} := by
      intro G hG
      simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hG ⊢
      exact hG.le
    calc 1 - δ ≤ 1 - (uniformRandom (Fin n) m).real A := by linarith
      _ = (uniformRandom (Fin n) m).real Aᶜ := by
          rw [probReal_compl_eq_one_sub (Set.toFinite A).measurableSet]
      _ ≤ (uniformRandom (Fin n) m).real
            {G : SimpleGraph (Fin n) | dirichletEigenvalueOrZero G (standardSinks n s) ≤ ρ} :=
          measureReal_mono hcompl_sub (measure_ne_top _ _)

/-- **Theorem 2(ii) (healthy regime)**: under the uniform distribution on
`\mathcal{H}_n^s` (equivalently `G(n, 1/2)`), if `1 ≤ s`, `s / 2 < ρ`, `δ ∈ (0, 1)`, and
`n - s ≥ (6 * s / (s - 2 * ρ) ^ 2) * log (1 / δ)`, then at least a `1 - δ` fraction of habitats
in `\mathcal{H}_n^s` are healthy. -/
theorem critical_habitat_size_uniform_half_healthy {s n : ℕ} {ρ δ : ℝ}
    (hs1 : 1 ≤ s) (hρ : (s : ℝ) / 2 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hn : (6 * (s : ℝ) / ((s : ℝ) - 2 * ρ) ^ 2) * Real.log (1 / δ) ≤ ((n - s : ℕ) : ℝ)) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Habitat n s))).real
        {h : Habitat n s | dirichletEigenvalueOrZero h.1.1 h.1.2 ≤ ρ} ≥ 1 - δ := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hdiff_ne : (s : ℝ) - 2 * ρ ≠ 0 := by linarith
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have hns_pos : (0 : ℝ) < ((n - s : ℕ) : ℝ) := by
    have hpos : 0 < (6 * (s : ℝ) / ((s : ℝ) - 2 * ρ) ^ 2) * Real.log (1 / δ) := by positivity
    linarith
  have hsn : s < n := Nat.lt_of_sub_pos (Nat.cast_pos.mp hns_pos)
  have : Nonempty (NonSink (Fin n) (standardSinks n s)) :=
    (nonempty_nonSink_iff _).mpr (by rw [card_standardSinks hsn.le, Fintype.card_fin]; exact hsn)
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  rw [ge_iff_le, uniformOn_habitat_real_eq_half hsn.le (fun x ↦ x ≤ ρ)]
  by_cases hρ_gt_s : (s : ℝ) < ρ
  · have huniv : {G : SimpleGraph (Fin n) |
        dirichletEigenvalueOrZero G (standardSinks n s) ≤ ρ} = Set.univ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, dirichletEigenvalueOrZero_of_nonempty]
      exact (dirichletEigenvalue_le_avgSinkDegree G (standardSinks n s)).trans
        ((avgSinkDegree_le_card_sinks G (standardSinks n s)).trans
          (by rw [card_standardSinks hsn.le]; exact hρ_gt_s.le))
    rw [huniv, probReal_univ]
    linarith
  · push Not at hρ_gt_s
    let ε : ℝ := (2 * ρ - (s : ℝ)) / (s : ℝ)
    have hε0 : 0 < ε := div_pos (by linarith) hs_pos
    have hε1 : ε ≤ 1 := (div_le_one hs_pos).mpr (by linarith)
    let A : Set (SimpleGraph (Fin n)) :=
      {G : SimpleGraph (Fin n) | ρ ≤ dirichletEigenvalueOrZero G (standardSinks n s)}
    have hA_sub : A ⊆ {G : SimpleGraph (Fin n) |
        (1 + ε) * ((half : ℝ) * (((s * (n - s) : ℕ) : ℝ))) ≤
          (boundaryEdgeCount G (standardSinks n s) : ℝ)} := by
      intro G hG
      simp only [A, Set.mem_ofPred_eq, dirichletEigenvalueOrZero_of_nonempty] at hG ⊢
      have hle_avg : ρ ≤ avgSinkDegree G (standardSinks n s) :=
        hG.trans (dirichletEigenvalue_le_avgSinkDegree G (standardSinks n s))
      have hcard_ns : ∀ inst : Fintype (NonSink (Fin n) (standardSinks n s)),
          @Fintype.card _ inst = n - s := fun _ ↦ by
        convert card_nonSink (standardSinks n s)
        · exact (Fintype.card_fin n).symm
        · exact (card_standardSinks hsn.le).symm
      rw [avgSinkDegree_def, hcard_ns _] at hle_avg
      have hmul : ρ * ((n - s : ℕ) : ℝ) ≤ (boundaryEdgeCount G (standardSinks n s) : ℝ) :=
        (le_div_iff₀ hns_pos).mp hle_avg
      have h1e_eq : (1 + ε) * ((half : ℝ) * (s : ℝ)) = ρ := by
        dsimp [ε, half]; field_simp [hs_pos.ne']; ring
      calc (1 + ε) * ((half : ℝ) * (((s * (n - s) : ℕ) : ℝ)))
          = ((1 + ε) * ((half : ℝ) * (s : ℝ))) * ((n - s : ℕ) : ℝ) := by push_cast; ring
        _ = ρ * ((n - s : ℕ) : ℝ) := by rw [h1e_eq]
        _ ≤ (boundaryEdgeCount G (standardSinks n s) : ℝ) := hmul
    have hbin_le : (G(Fin n, half)).real A ≤
        Real.exp (-((half : ℝ) * (((s * (n - s) : ℕ) : ℝ))) * ε ^ 2 / 3) :=
      (measureReal_mono hA_sub (measure_ne_top _ _)).trans
        (measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial
          (hasLaw_boundaryEdgeCount_binomialRandom hsn.le half) hε0.le hε1)
    have hexp_arg : Real.log (1 / δ) ≤
        ((half : ℝ) * (((s * (n - s) : ℕ) : ℝ))) * ε ^ 2 / 3 := by
      have h1 : 6 * (s : ℝ) * Real.log (1 / δ) ≤ ((s : ℝ) - 2 * ρ) ^ 2 * ((n - s : ℕ) : ℝ) := by
        have hpos : 0 < ((s : ℝ) - 2 * ρ) ^ 2 := sq_pos_of_ne_zero hdiff_ne
        have h' : (6 * (s : ℝ) * Real.log (1 / δ)) / ((s : ℝ) - 2 * ρ) ^ 2 ≤
            ((n - s : ℕ) : ℝ) := by
          calc (6 * (s : ℝ) * Real.log (1 / δ)) / ((s : ℝ) - 2 * ρ) ^ 2
              = (6 * (s : ℝ) / ((s : ℝ) - 2 * ρ) ^ 2) * Real.log (1 / δ) := by ring
            _ ≤ ((n - s : ℕ) : ℝ) := hn
        exact ((div_le_iff₀ hpos).mp h').trans_eq (mul_comm _ _)
      have h2 : ((half : ℝ) * (((s * (n - s) : ℕ) : ℝ))) * ε ^ 2 / 3 =
          (((s : ℝ) - 2 * ρ) ^ 2 * ((n - s : ℕ) : ℝ)) / (6 * (s : ℝ)) := by
        dsimp [ε, half]; push_cast; field_simp [hs_pos.ne']; ring
      rw [h2, le_div_iff₀ (by positivity)]
      linarith
    have hexp_le : Real.exp (-((half : ℝ) * (((s * (n - s) : ℕ) : ℝ))) * ε ^ 2 / 3) ≤ δ := by
      calc Real.exp (-((half : ℝ) * (((s * (n - s) : ℕ) : ℝ))) * ε ^ 2 / 3)
          ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (1 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos one_pos hδ0)]
        _ = δ := by field_simp [hδ0.ne']
    have hA_le_δ : (G(Fin n, half)).real A ≤ δ := hbin_le.trans hexp_le
    have hcompl_sub : Aᶜ ⊆
        {G : SimpleGraph (Fin n) | dirichletEigenvalueOrZero G (standardSinks n s) ≤ ρ} := by
      intro G hG
      simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hG ⊢
      exact hG.le
    calc 1 - δ ≤ 1 - (G(Fin n, half)).real A := by linarith
      _ = (G(Fin n, half)).real Aᶜ := by
          rw [probReal_compl_eq_one_sub (Set.toFinite A).measurableSet]
      _ ≤ (G(Fin n, half)).real
            {G : SimpleGraph (Fin n) | dirichletEigenvalueOrZero G (standardSinks n s) ≤ ρ} :=
          measureReal_mono hcompl_sub (measure_ne_top _ _)

/-- **Theorem 2(ii) (deadly regime)**: under the uniform distribution on
`\mathcal{H}_n^s` (equivalently `G(n, 1/2)`), if `1 ≤ s`, `0 < ρ < s / 2`, `δ ∈ (0, 1)`, and
`1 ≤ n - s ≤ δ * exp ((s - 2 * ρ) ^ 2 / (4 * s))`, then at least a `1 - δ` fraction of habitats
in `\mathcal{H}_n^s` are deadly. -/
theorem critical_habitat_size_uniform_half_deadly {s n : ℕ} {ρ δ : ℝ}
    (hs1 : 1 ≤ s) (hρ0 : 0 < ρ) (hρ : ρ < (s : ℝ) / 2) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsn : s < n)
    (hn : ((n - s : ℕ) : ℝ) ≤ δ * Real.exp (((s : ℝ) - 2 * ρ) ^ 2 / (4 * (s : ℝ)))) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Habitat n s))).real
        {h : Habitat n s | ρ < dirichletEigenvalueOrZero h.1.1 h.1.2} ≥ 1 - δ := by
  classical
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
  have : Nonempty (NonSink (Fin n) (standardSinks n s)) :=
    (nonempty_nonSink_iff _).mpr (by rw [card_standardSinks hsn.le, Fintype.card_fin]; exact hsn)
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let ε : ℝ := ((s : ℝ) - 2 * ρ) / (s : ℝ)
  have hε0 : 0 < ε := div_pos (by linarith) hs_pos
  have hε_lt1 : ε < 1 := by
    dsimp [ε]; rw [div_lt_one hs_pos]; linarith
  rw [ge_iff_le, uniformOn_habitat_real_eq_half hsn.le (fun x ↦ ρ < x)]
  let A : Set (SimpleGraph (Fin n)) :=
    {G : SimpleGraph (Fin n) | dirichletEigenvalueOrZero G (standardSinks n s) ≤ ρ}
  have hA_sub : A ⊆ ⋃ u ∈ (Finset.univ : Finset (NonSink (Fin n) (standardSinks n s))),
      {G : SimpleGraph (Fin n) |
        (sinkDegree G (standardSinks n s) u : ℝ) ≤ (1 - ε) * ((half : ℝ) * (s : ℝ))} := by
    intro G hG
    simp only [A, Set.mem_ofPred_eq, dirichletEigenvalueOrZero_of_nonempty, Set.mem_iUnion,
      Finset.mem_univ] at hG ⊢
    obtain ⟨u₀, hu₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun u : NonSink (Fin n) (standardSinks n s) ↦ sinkDegree G (standardSinks n s) u)
    refine ⟨u₀, trivial, ?_⟩
    have hmin_eq : minSinkDegree G (standardSinks n s) = sinkDegree G (standardSinks n s) u₀ := by
      rw [minSinkDegree_def]; convert hu₀.2
    have hle_ρ : (sinkDegree G (standardSinks n s) u₀ : ℝ) ≤ ρ := by
      rw [← hmin_eq]
      exact (minSinkDegree_le_dirichletEigenvalue G (standardSinks n s)).trans hG
    have h1e_eq : (1 - ε) * ((half : ℝ) * (s : ℝ)) = ρ := by
      dsimp [ε, half]; field_simp [hs_pos.ne']; ring
    linarith [hε_lt1]
  have hA_le : (G(Fin n, half)).real A ≤
      ((n - s : ℕ) : ℝ) * Real.exp (-(((s : ℝ) - 2 * ρ) ^ 2 / (4 * (s : ℝ)))) := by
    calc (G(Fin n, half)).real A
        ≤ (G(Fin n, half)).real
            (⋃ u ∈ (Finset.univ : Finset (NonSink (Fin n) (standardSinks n s))),
              {G : SimpleGraph (Fin n) |
                (sinkDegree G (standardSinks n s) u : ℝ) ≤
                  (1 - ε) * ((half : ℝ) * (s : ℝ))}) :=
          measureReal_mono hA_sub (measure_ne_top _ _)
      _ ≤ ∑ u : NonSink (Fin n) (standardSinks n s),
            (G(Fin n, half)).real
              {G : SimpleGraph (Fin n) |
                (sinkDegree G (standardSinks n s) u : ℝ) ≤
                  (1 - ε) * ((half : ℝ) * (s : ℝ))} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _u : NonSink (Fin n) (standardSinks n s),
            Real.exp (-((half : ℝ) * (s : ℝ)) * ε ^ 2 / 2) :=
          Finset.sum_le_sum fun u _ ↦
            measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial
              (hasLaw_sinkDegree_binomialRandom hsn.le half u) hε0.le
      _ = ((n - s : ℕ) : ℝ) * Real.exp (-(((s : ℝ) - 2 * ρ) ^ 2 / (4 * (s : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_univ, card_nonSink, Fintype.card_fin,
            card_standardSinks hsn.le, nsmul_eq_mul]
          congr 2
          dsimp [ε, half]; field_simp [hs_pos.ne']; ring
  have hA_le_δ : (G(Fin n, half)).real A ≤ δ := by
    have hmul : ((n - s : ℕ) : ℝ) * Real.exp (-(((s : ℝ) - 2 * ρ) ^ 2 / (4 * (s : ℝ)))) ≤
        (δ * Real.exp (((s : ℝ) - 2 * ρ) ^ 2 / (4 * (s : ℝ)))) *
          Real.exp (-(((s : ℝ) - 2 * ρ) ^ 2 / (4 * (s : ℝ)))) :=
      mul_le_mul_of_nonneg_right hn (Real.exp_nonneg _)
    have hcancel : (δ * Real.exp (((s : ℝ) - 2 * ρ) ^ 2 / (4 * (s : ℝ)))) *
        Real.exp (-(((s : ℝ) - 2 * ρ) ^ 2 / (4 * (s : ℝ)))) = δ := by
      calc (δ * Real.exp (((s : ℝ) - 2 * ρ) ^ 2 / (4 * (s : ℝ)))) *
            Real.exp (-(((s : ℝ) - 2 * ρ) ^ 2 / (4 * (s : ℝ))))
          = δ * (Real.exp (((s : ℝ) - 2 * ρ) ^ 2 / (4 * (s : ℝ))) *
              Real.exp (-(((s : ℝ) - 2 * ρ) ^ 2 / (4 * (s : ℝ))))) := by ring
        _ = δ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith [hA_le, hmul, hcancel, hlog_pos]
  have hcompl_eq : Aᶜ =
      {G : SimpleGraph (Fin n) | ρ < dirichletEigenvalueOrZero G (standardSinks n s)} := by
    ext G; simp [A]
  calc 1 - δ ≤ 1 - (G(Fin n, half)).real A := by linarith
    _ = (G(Fin n, half)).real Aᶜ := by
        rw [probReal_compl_eq_one_sub (Set.toFinite A).measurableSet]
    _ = (G(Fin n, half)).real
          {G : SimpleGraph (Fin n) | ρ < dirichletEigenvalueOrZero G (standardSinks n s)} := by
        rw [hcompl_eq]

end CriticalSize

end

end Papers.arxiv_2604_00624
