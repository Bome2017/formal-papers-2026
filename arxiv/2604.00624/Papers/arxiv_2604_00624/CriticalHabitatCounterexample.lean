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

public import Papers.arxiv_2604_00624.CriticalHabitatSize

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexample to Theorem 2(i) for `\epsilon > 1`

In Theorem 2(i) (`\label{thm:appl}` item `(i)`) of Apollonio, Tora, and Vergni (`arXiv:2604.00624`),
the upper-tail Chernoff step
`\mathrm{Bin}(\tilde{n} s, p_\epsilon) \ge (1 + \epsilon)\mu\tilde{n}` (`\mathbb{P}` bounded by
`\exp(-\epsilon^2 \mu \tilde{n} / 3)`) requires `\epsilon \le 1`. When `\epsilon > 1`, the
inequality can fail even when all remaining hypotheses of Theorem 2(i) hold:

At `s = 42`, `n = 43`, `m = 1`, `\rho = 99 / 100`, `\epsilon = 20`, and `\delta = 1 / 25`,
we have:
- `1 \le s`, `\rho > 0`, `\delta \in (0, 1)`, `\epsilon > 0`,
- `p_\epsilon = \rho / ((1 + \epsilon) s) = 11 / 9800`, `\mu = s p_\epsilon = 33 / 700`,
- `s + (3 \mu / (\rho - \mu)^2) \log(4 / \delta) = 42 + (7 / 44) \log 100 < 43 = n`,
- `1 \le m = 1 < 9933 / 9800 = p_\epsilon \binom{43}{2}`,
yet the healthy fraction among all `\binom{43}{2} = 903` single-edge habitats in
`\mathcal{H}_{43,1}^{42}` is exactly `\binom{42}{2} / \binom{43}{2} = 861 / 903 = 41 / 43`,
which is strictly smaller than `1 - \delta = 24 / 25` (`41 / 43 < 24 / 25`).
-/

namespace Papers.arxiv_2604_00624

public section

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph
open scoped BigOperators ENNReal Finset ProbabilityTheory Topology

/-- **Verified counterexample to Theorem 2(i) when `\epsilon > 1`**: for `s = 42`, `n = 43`,
`m = 1`, `\rho = 99 / 100`, `\epsilon = 20`, and `\delta = 1 / 25`, all hypotheses of Theorem 2(i)
except `\epsilon \le 1` are satisfied, while the healthy fraction on `HabitatWithEdges 43 1 42` is
`861 / 903 < 1 - \delta`. -/
theorem theorem_2_i_counterexample_large_eps :
    let s : ℕ := 42
    let n : ℕ := 43
    let m : ℕ := 1
    let ρ : ℝ := 99 / 100
    let ε : ℝ := 20
    let δ : ℝ := 1 / 25
    let p_eps : ℝ := ρ / ((1 + ε) * (s : ℝ))
    let μ : ℝ := (s : ℝ) * p_eps
    1 ≤ s ∧ 0 < ρ ∧ 0 < δ ∧ δ < 1 ∧ 0 < ε ∧
      (s : ℝ) + (3 * μ / (ρ - μ) ^ 2) * Real.log (4 / δ) ≤ (n : ℝ) ∧
      1 ≤ m ∧ m ≤ n.choose 2 ∧
      (m : ℝ) ≤ p_eps * ((n.choose 2 : ℕ) : ℝ) ∧
      (ProbabilityTheory.uniformOn (Set.univ : Set (HabitatWithEdges n m s))).real
          {h : HabitatWithEdges n m s | dirichletEigenvalueOrZero h.1.1 h.1.2 ≤ ρ} < 1 - δ := by
  intro s n m ρ ε δ p_eps μ
  refine ⟨by decide, by norm_num [ρ], by norm_num [δ], by norm_num [δ], by norm_num [ε],
    ?_, by decide, by decide, ?_, ?_⟩
  · have hlog100 : Real.log 100 ≤ 7 * Real.log 2 := by
      have hpos : (0 : ℝ) < 100 := by norm_num
      have hle : (100 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num
      calc Real.log 100 ≤ Real.log ((2 : ℝ) ^ (7 : ℕ)) := Real.log_le_log hpos hle
        _ = (7 : ℕ) * Real.log 2 := Real.log_pow 2 7
        _ = 7 * Real.log 2 := by norm_num
    have hlog2 := Real.log_two_lt_d9
    have hcoeff : 3 * μ / (ρ - μ) ^ 2 = 7 / 44 := by
      dsimp [μ, p_eps, ρ, ε, s]
      norm_num
    have h4δ : 4 / δ = 100 := by norm_num [δ]
    rw [hcoeff, h4δ]
    dsimp [s, n]
    norm_num
    linarith
  · dsimp [m, p_eps, ρ, ε, s, n]
    norm_num [Nat.choose_two_right]
  · rw [uniformOn_habitatWithEdges_real_isHealthy_eq
        (by decide : s ≤ n) (by decide : m ≤ n.choose 2) ρ,
      uniformRandom_real_apply]
    simp only [Set.mem_ofPred_eq, Fintype.card_fin]
    let u₀ : NonSink (Fin 43) (standardSinks 43 42) :=
      ⟨⟨42, by omega⟩, by simp [mem_standardSinks]⟩
    have : Nonempty (NonSink (Fin 43) (standardSinks 43 42)) := ⟨u₀⟩
    have hu_uniq : ∀ u : NonSink (Fin 43) (standardSinks 43 42), u = u₀ := by
      rintro ⟨⟨i, hi⟩, hmem⟩
      simp only [mem_standardSinks, not_lt] at hmem
      dsimp [u₀]
      ext
      dsimp
      omega
    have heig_eq : ∀ G : SimpleGraph (Fin 43),
        dirichletEigenvalueOrZero G (standardSinks 43 42) =
          (sinkDegree G (standardSinks 43 42) u₀ : ℝ) := by
      intro G
      rw [dirichletEigenvalueOrZero_of_nonempty]
      have hmin : minSinkDegree G (standardSinks 43 42) =
          sinkDegree G (standardSinks 43 42) u₀ := by
        rw [minSinkDegree_def]
        refine le_antisymm ?_ ?_
        · convert Finset.inf'_le (sinkDegree G (standardSinks 43 42)) (Finset.mem_univ u₀)
        · exact (Finset.le_inf'_iff _ _).mpr fun u _ ↦ by rw [hu_uniq u]
      have havg : avgSinkDegree G (standardSinks 43 42) =
          (sinkDegree G (standardSinks 43 42) u₀ : ℝ) := by
        rw [avgSinkDegree_def, boundaryEdgeCount_def]
        have hsum_eq : ∑ u : NonSink (Fin 43) (standardSinks 43 42),
            sinkDegree G (standardSinks 43 42) u =
            sinkDegree G (standardSinks 43 42) u₀ := by
          convert Finset.sum_eq_single u₀ (fun u _ hne ↦ absurd (hu_uniq u) hne)
            (fun h ↦ absurd (Finset.mem_univ u₀) h)
        have hcard_eq : @Fintype.card (NonSink (Fin 43) (standardSinks 43 42)) _ = 1 := by
          rw [← Finset.card_univ]
          convert Finset.card_eq_one.mpr
            ⟨u₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ u₀, fun u _ ↦ hu_uniq u⟩⟩
        have hsum_real : ((∑ u : NonSink (Fin 43) (standardSinks 43 42),
            sinkDegree G (standardSinks 43 42) u : ℕ) : ℝ) =
            (sinkDegree G (standardSinks 43 42) u₀ : ℝ) := by
          exact_mod_cast hsum_eq
        have hcard_real :
            ((@Fintype.card (NonSink (Fin 43) (standardSinks 43 42)) _ : ℕ) : ℝ) = 1 := by
          exact_mod_cast hcard_eq
        convert (congrArg₂ (· / ·) hsum_real hcard_real).trans (div_one _)
      have h1 := minSinkDegree_le_dirichletEigenvalue G (standardSinks 43 42)
      have h2 := dirichletEigenvalue_le_avgSinkDegree G (standardSinks 43 42)
      rw [hmin] at h1
      rw [havg] at h2
      linarith
    let f : (⊤ : SimpleGraph (Fin 42)).edgeSet → SimpleGraph (Fin 43) := fun e ↦
      SimpleGraph.fromEdgeSet ({Sym2.map (Fin.castAdd 1) e.1} : Set (Sym2 (Fin 43)))
    have hf_edge : ∀ e : (⊤ : SimpleGraph (Fin 42)).edgeSet,
        (f e).edgeSet = {Sym2.map (Fin.castAdd 1) e.1} := by
      intro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he
        have hnotdiag : Sym2.map (Fin.castAdd 1) s(a, b) ∉ Sym2.diagSet := by
          simp only [Sym2.map_mk, Sym2.mem_diagSet, Sym2.mk_isDiag_iff]
          intro h
          exact he (Fin.castAdd_injective (m := 42) 1 h)
        simp only [f, SimpleGraph.edgeSet_fromEdgeSet]
        ext x
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, Sym2.mem_diagSet, and_iff_left_iff_imp]
        rintro rfl
        simpa [Sym2.mem_diagSet] using hnotdiag
    have hf_inj : Function.Injective f := by
      intro e₁ e₂ h
      have hset : ({Sym2.map (Fin.castAdd 1) e₁.1} : Set (Sym2 (Fin 43))) =
          {Sym2.map (Fin.castAdd 1) e₂.1} := by
        rw [← hf_edge e₁, ← hf_edge e₂, h]
      have hmap : Sym2.map (Fin.castAdd 1) e₁.1 = Sym2.map (Fin.castAdd 1) e₂.1 :=
        Set.singleton_eq_singleton_iff.mp hset
      exact Subtype.ext (Sym2.map.injective (Fin.castAdd_injective (m := 42) 1) hmap)
    have hset_eq : {G : SimpleGraph (Fin 43) |
        dirichletEigenvalueOrZero G (standardSinks 43 42) ≤ ρ ∧ G.edgeSet.ncard = m} =
        Set.range f := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_range, heig_eq]
      constructor
      · rintro ⟨hle, hcard1⟩
        have hsd0 : sinkDegree G (standardSinks 43 42) u₀ = 0 := by
          have hlt : sinkDegree G (standardSinks 43 42) u₀ < 1 := by
            exact_mod_cast (by dsimp [ρ] at hle; linarith :
              (sinkDegree G (standardSinks 43 42) u₀ : ℝ) < 1)
          omega
        obtain ⟨e, he_set⟩ := Set.ncard_eq_one.mp (by simpa [m] using hcard1)
        have he_mem : e ∈ G.edgeSet := by rw [he_set]; exact Set.mem_singleton e
        have he_notdiag : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet he_mem
        have he_no42 : ∀ x : Fin 43, x ∈ e → x ≠ ⟨42, by omega⟩ := by
          intro x hx h42
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Sym2.mem_iff] at hx
            have hadj : G.Adj a b := by simpa [SimpleGraph.mem_edgeSet] using he_mem
            have ha43 := a.2
            have hb43 := b.2
            rcases hx with rfl | rfl
            · subst h42
              have hb_lt : b.1 < 42 := by
                have hne : b.1 ≠ 42 := Fin.val_ne_of_ne hadj.ne.symm
                omega
              have hb_sink : b ∈ standardSinks 43 42 := by
                simp [mem_standardSinks, hb_lt]
              have hpos : 0 < sinkDegree G (standardSinks 43 42) u₀ := by
                classical
                rw [sinkDegree_def, Finset.card_pos]
                exact ⟨b, Finset.mem_filter.mpr ⟨hb_sink, hadj⟩⟩
              omega
            · subst h42
              have ha_lt : a.1 < 42 := by
                have hne : a.1 ≠ 42 := Fin.val_ne_of_ne hadj.ne
                omega
              have ha_sink : a ∈ standardSinks 43 42 := by
                simp [mem_standardSinks, ha_lt]
              have hpos : 0 < sinkDegree G (standardSinks 43 42) u₀ := by
                classical
                rw [sinkDegree_def, Finset.card_pos]
                exact ⟨a, Finset.mem_filter.mpr ⟨ha_sink, hadj.symm⟩⟩
              omega
        obtain ⟨e', he'⟩ : ∃ e' : Sym2 (Fin 42), Sym2.map (Fin.castAdd 1) e' = e := by
          induction e using Sym2.ind with
          | _ a b =>
            have ha43 := a.2
            have hb43 := b.2
            have ha : a.1 < 42 := by
              have hne : a.1 ≠ 42 := Fin.val_ne_of_ne (he_no42 a (Sym2.mem_mk_left a b))
              omega
            have hb : b.1 < 42 := by
              have hne : b.1 ≠ 42 := Fin.val_ne_of_ne (he_no42 b (Sym2.mem_mk_right a b))
              omega
            refine ⟨s(⟨a.1, ha⟩, ⟨b.1, hb⟩), ?_⟩
            simp [Sym2.map_mk]
        have he'_edge : e' ∈ (⊤ : SimpleGraph (Fin 42)).edgeSet := by
          induction e' using Sym2.ind with
          | _ a' b' =>
            rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
            intro h
            apply he_notdiag
            rw [← he', h, Sym2.map_mk]
            exact Sym2.mk_isDiag_iff.mpr rfl
        refine ⟨⟨e', he'_edge⟩, ?_⟩
        rw [← G.fromEdgeSet_edgeSet, he_set, ← he']
      · rintro ⟨⟨e, he⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · have hsd0 : sinkDegree (f ⟨e, he⟩) (standardSinks 43 42) u₀ = 0 := by
            rw [sinkDegree_eq_card_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro v hv
            obtain ⟨_, hadj⟩ := Finset.mem_filter.mp hv
            have hmem : s(u₀.1, v) ∈ (f ⟨e, he⟩).edgeSet := hadj
            rw [hf_edge ⟨e, he⟩, Set.mem_singleton_iff] at hmem
            induction e using Sym2.ind with
            | _ a b =>
              simp only [Sym2.map_mk] at hmem
              rcases Sym2.eq_iff.mp hmem with ⟨h1, _⟩ | ⟨h1, _⟩
              · have : (42 : ℕ) = a.1 := congrArg Fin.val h1; omega
              · have : (42 : ℕ) = b.1 := congrArg Fin.val h1; omega
          rw [hsd0, Nat.cast_zero]
          dsimp [ρ]; norm_num
        · rw [hf_edge ⟨e, he⟩, Set.ncard_singleton]
    rw [hset_eq, Set.ncard_range_of_injective hf_inj, Nat.card_coe_set_eq,
      ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    dsimp [δ]
    norm_num [Nat.choose_two_right]

end

end Papers.arxiv_2604_00624
