/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
B. Miller, "$n$-Scrambled Cantor Sets", arXiv:2609.00514 (2026-09-24),
https://arxiv.org/abs/2609.00514. Original paper copyright (c) 2026 B. Miller, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2609_00514.Technical

import PaperLib.Dynamics.Topological.ScrambledBorel
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Main Theorem, Consistency Phenomena, and Non-Vacuity (`arXiv:2609.00514` Intro & §2)

This module formalizes the main Introduction theorem and all Section 2 consequences of B. Miller,
*"$n$-Scrambled Cantor Sets"* (`arXiv:2609.00514`, 2026-09-24):

1. **Main theorem (`introtheorem_main`, `introtheorem_main_forall_metric`)**:
   proved unconditionally under standard Lean axioms for all $n \ge 2$: there is a homeomorphism
   $T \colon 2^\mathbb{N} \to 2^\mathbb{N}$ admitting a distributionally $n$-scrambled Cantor set
   containing a distributionally finitely scrambled uncountable set, yet admitting no
   $(n+1)$-scrambled Cantor set (uniformly across all metrics inducing the product topology).
2. **Continuum-sized scrambled subset (`theorem_continuum_scrambled`)**:
   conditional on `Descriptive.ShelahFSigmaCliquePrinciple` (Shelah 1999, Theorem 1.13, consistent
   with $\mathrm{ZFC} + \neg\mathrm{CH}$), for every $n \ge 2$ one obtains the same phenomenon with
   a distributionally finitely scrambled subset of cardinality $\mathfrak{c}$.
3. **Kubiś–Shelah consistency results (`theorem_consistency`, `remark_finitely_scrambled`)**:
   conditional on `Descriptive.KubisShelahHypergraphPrinciple` and
   `Descriptive.KubisShelahFiniteHypergraphPrinciple` (Kubiś–Shelah 2003, Proposition 3.4,
   consistent with $\mathrm{ZFC} + \neg\mathrm{CH}$), every Borel self-map on a Polish metric space
   admitting a (distributionally) $n$-scrambled or finitely scrambled set of cardinality $\aleph_2$
   admits a nonempty perfect (distributionally) $n$-scrambled or finitely scrambled set.
4. **Joint intended-domain non-vacuity witnesses**:
   concrete Cantor-space witnesses jointly satisfying the hypotheses of `proposition_perfect`,
   `theorem_continuum_scrambled` (under `CH`), and `theorem_consistency` /
   `remark_finitely_scrambled` (whenever $\aleph_2 \le \mathfrak{c}$).

## Main declarations

- `Papers.arxiv_2609_00514.introtheorem_main`
- `Papers.arxiv_2609_00514.introtheorem_main_forall_metric`
- `Papers.arxiv_2609_00514.theorem_continuum_scrambled`
- `Papers.arxiv_2609_00514.theorem_continuum_scrambled_forall_metric`
- `Papers.arxiv_2609_00514.theorem_consistency`
- `Papers.arxiv_2609_00514.remark_finitely_scrambled`
- `Papers.arxiv_2609_00514.proposition_perfect_joint_nonvacuity`
- `Papers.arxiv_2609_00514.theorem_continuum_scrambled_of_ch`
- `Papers.arxiv_2609_00514.theorem_consistency_joint_nonvacuity`
- `Papers.arxiv_2609_00514.remark_finitely_scrambled_joint_nonvacuity`

## Source correspondence

- `threescrambled.tex` (Introduction & §2, `arXiv:2609.00514`):
  - `\label{introtheorem:main}` (lines 180–185, proof lines 455–468):
    `introtheorem_main`, `introtheorem_main_forall_metric`.
  - Unnumbered §2 theorem (lines 472–486): `theorem_continuum_scrambled`,
    `theorem_continuum_scrambled_forall_metric`.
  - `\label{theorem:consistency}` (lines 491–502): `theorem_consistency`.
  - §2 Remark (lines 504–514): `remark_finitely_scrambled`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_00514

open Cardinal Dynamics Filter Function Set Topology
open scoped Topology

section MainAndShelah

private lemma scrambled_cantor_of_fsigmaGraph {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (ℕ → Bool)} (hG : G.IsFSigmaGraph) {Y : Set (ℕ → Bool)}
    (hY_clq : G.IsClique Y)
    (hno_perf : ¬ ∃ P : Set (ℕ → Bool), P.Nonempty ∧ Perfect P ∧ G.IsClique P) :
    ∃ (T : (ℕ → Bool) ≃ₜ (ℕ → Bool)) (C S : Set (ℕ → Bool)),
      Descriptive.IsCantorSet C ∧
      S ⊆ C ∧
      #S = #Y ∧
      @Dynamics.IsDistScrambledSet (ℕ → Bool)
        (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace T n C ∧
      @Dynamics.IsDistFinitelyScrambledSet (ℕ → Bool)
        (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace T S ∧
      ¬ ∃ B : Set (ℕ → Bool), Descriptive.IsCantorSet B ∧
        @Dynamics.IsNScrambledSet (ℕ → Bool)
          (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace T (n + 1) B := by
  let : MetricSpace (ℕ → Bool) := oneSidedShiftMetricSpace Bool
  obtain ⟨T, π, hπ_cont, hπ_inj, hhom, hsat⟩ := introtheorem_technical hn hG
  let C : Set (ℕ → Bool) := Set.range π
  let S : Set (ℕ → Bool) := π '' Y
  have hC_cantor : Descriptive.IsCantorSet C := by
    let hemb : IsClosedEmbedding π := hπ_cont.isClosedEmbedding hπ_inj
    exact Descriptive.isCantorSet_of_homeomorph_cantorSpace
      ⟨hemb.isEmbedding.toHomeomorph.symm⟩
  have hC_inf : C.Infinite :=
    Set.not_finite.mp fun hfin ↦ hC_cantor.not_countable hfin.countable
  have hC_dist : Dynamics.IsDistScrambledSet T n C := by
    refine ⟨hn, fun x hx_inj hx_range ↦ ?_⟩
    have hx_pre : ∀ j : Fin n, ∃ a : ℕ → Bool, π a = x j := fun j ↦ hx_range ⟨j, rfl⟩
    choose c hc using hx_pre
    have hc_inj : Injective c := fun j₁ j₂ h ↦ hx_inj ((hc j₁).symm.trans (h ▸ hc j₂))
    have hcomp : π ∘ c = x := funext hc
    have hc_mem : c ∈ unionSeqRel (injSeqRel (ℕ → Bool) n) (clqGeSeqRel G (n + 1)) n :=
      Or.inl ⟨rfl, hc_inj⟩
    have hscr := hhom.1 c hc_mem
    rw [mem_distScrambledSeqRel_iff, hcomp] at hscr
    exact hscr
  have hS_dist_fin : Dynamics.IsDistFinitelyScrambledSet T S := by
    intro k hk
    rcases le_or_gt k n with hkn | hnk
    · exact (hC_dist.le hC_inf hk hkn).mono (Set.image_subset_range π Y)
    · refine ⟨hk, fun x hx_inj hx_range ↦ ?_⟩
      have hx_pre : ∀ j : Fin k, ∃ a : ℕ → Bool, a ∈ Y ∧ π a = x j :=
        fun j ↦ hx_range ⟨j, rfl⟩
      choose c hcY hc_eq using hx_pre
      have hc_inj : Injective c :=
        fun j₁ j₂ h ↦ hx_inj ((hc_eq j₁).symm.trans (h ▸ hc_eq j₂))
      have hc_clq : G.IsClique (Set.range c) := hY_clq.subset (Set.range_subset_iff.mpr hcY)
      have hcomp : π ∘ c = x := funext hc_eq
      have hc_mem : c ∈ unionSeqRel (injSeqRel (ℕ → Bool) n) (clqGeSeqRel G (n + 1)) k :=
        Or.inr ⟨hnk, hc_inj, hc_clq⟩
      have hscr := hhom.1 c hc_mem
      rw [mem_distScrambledSeqRel_iff, hcomp] at hscr
      exact hscr
  have hno_succ : ¬ ∃ B : Set (ℕ → Bool), Descriptive.IsCantorSet B ∧
      Dynamics.IsNScrambledSet T (n + 1) B := by
    rintro ⟨B, hB_cantor, hB_scr⟩
    exact hno_perf (proposition_perfect hG.isBorelGraph T.continuous.measurable
      T.symm.continuous.measurable hB_cantor.isClosed.measurableSet hB_cantor.not_countable
      hB_scr hπ_cont.measurable hπ_inj hhom.2 hsat)
  exact ⟨T, C, S, hC_cantor, Set.image_subset_range π Y, Cardinal.mk_image_eq hπ_inj,
    hC_dist, hS_dist_fin, hno_succ⟩

private lemma isDistScrambledSet_iff_of_compact_metric_eq {Z : Type*}
    (m₁ m₂ : PseudoMetricSpace Z)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hc : @CompactSpace Z m₁.toUniformSpace.toTopologicalSpace) (f : Z → Z) (n : ℕ)
    (S : Set Z) :
    @Dynamics.IsDistScrambledSet Z m₁ f n S ↔ @Dynamics.IsDistScrambledSet Z m₂ f n S := by
  refine and_congr_right fun _ ↦ forall₃_congr fun x _ _ ↦ ?_
  exact @Dynamics.isDistScrambledTuple_iff_of_compact_metric_eq Z m₁ m₂ htop hc f n x

private lemma isNScrambledSet_iff_of_compact_metric_eq {Z : Type*}
    (m₁ m₂ : PseudoMetricSpace Z)
    (htop : m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace)
    (hc : @CompactSpace Z m₁.toUniformSpace.toTopologicalSpace) (f : Z → Z) (n : ℕ)
    (S : Set Z) :
    @Dynamics.IsNScrambledSet Z m₁ f n S ↔ @Dynamics.IsNScrambledSet Z m₂ f n S := by
  refine and_congr_right fun _ ↦ forall₃_congr fun x _ _ ↦ ?_
  exact @Dynamics.isScrambledTuple_iff_of_compact_metric_eq Z m₁ m₂ htop hc f n x

/-- Introduction Theorem 1: for every $n \ge 2$, there is a
homeomorphism $T \colon 2^\mathbb{N} \to 2^\mathbb{N}$ that has a distributionally $n$-scrambled
Cantor set containing a distributionally finitely scrambled uncountable set, yet does not have an
$(n+1)$-scrambled Cantor set (with respect to `oneSidedShiftMetricSpace Bool`). -/
theorem introtheorem_main {n : ℕ} (hn : 2 ≤ n) :
    ∃ (T : (ℕ → Bool) ≃ₜ (ℕ → Bool)) (C S : Set (ℕ → Bool)),
      Descriptive.IsCantorSet C ∧
      S ⊆ C ∧
      ¬ S.Countable ∧
      @Dynamics.IsDistScrambledSet (ℕ → Bool)
        (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace T n C ∧
      @Dynamics.IsDistFinitelyScrambledSet (ℕ → Bool)
        (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace T S ∧
      ¬ ∃ B : Set (ℕ → Bool), Descriptive.IsCantorSet B ∧
        @Dynamics.IsNScrambledSet (ℕ → Bool)
          (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace T (n + 1) B := by
  obtain ⟨G, Y, hG, hY_card, -, hY_clq, hno_perf⟩ :=
    Descriptive.exists_isFSigmaGraph_aleph_one_isClique_no_perfect
  obtain ⟨T, C, S, hC_cantor, hSC, hS_card, hC_dist, hS_dist_fin, hno_succ⟩ :=
    scrambled_cantor_of_fsigmaGraph hn hG hY_clq hno_perf
  have hS_unc : ¬ S.Countable := fun hcnt ↦ by
    have hle := Cardinal.le_aleph0_iff_set_countable.mpr hcnt
    rw [hS_card, hY_card] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one
  exact ⟨T, C, S, hC_cantor, hSC, hS_unc, hC_dist, hS_dist_fin, hno_succ⟩

/-- Compatible-metric form of Introduction Theorem 1: holds
simultaneously for every metric on `ℕ → Bool` inducing `Pi.topologicalSpace`. -/
theorem introtheorem_main_forall_metric {n : ℕ} (hn : 2 ≤ n) :
    ∃ (T : (ℕ → Bool) ≃ₜ (ℕ → Bool)) (C S : Set (ℕ → Bool)),
      Descriptive.IsCantorSet C ∧
      S ⊆ C ∧
      ¬ S.Countable ∧
      ∀ (m : MetricSpace (ℕ → Bool)),
        m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace →
        @Dynamics.IsDistScrambledSet (ℕ → Bool) m.toPseudoMetricSpace T n C ∧
        @Dynamics.IsDistFinitelyScrambledSet (ℕ → Bool) m.toPseudoMetricSpace T S ∧
        ¬ ∃ B : Set (ℕ → Bool), Descriptive.IsCantorSet B ∧
          @Dynamics.IsNScrambledSet (ℕ → Bool) m.toPseudoMetricSpace T (n + 1) B := by
  obtain ⟨T, C, S, hC_cantor, hSC, hS_unc, hC_dist, hS_dist_fin, hno_succ⟩ :=
    introtheorem_main hn
  refine ⟨T, C, S, hC_cantor, hSC, hS_unc, fun m hm_top ↦ ?_⟩
  have hm_compact : @CompactSpace (ℕ → Bool) m.toUniformSpace.toTopologicalSpace :=
    hm_top ▸ (inferInstance : CompactSpace (ℕ → Bool))
  refine ⟨?_, fun k hk ↦ ?_, fun ⟨B, hB_cantor, hB_scr⟩ ↦ hno_succ ⟨B, hB_cantor, ?_⟩⟩
  · rw [isDistScrambledSet_iff_of_compact_metric_eq m.toPseudoMetricSpace
      (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace hm_top hm_compact T n C]
    exact hC_dist
  · rw [isDistScrambledSet_iff_of_compact_metric_eq m.toPseudoMetricSpace
      (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace hm_top hm_compact T k S]
    exact hS_dist_fin k hk
  · rwa [← isNScrambledSet_iff_of_compact_metric_eq m.toPseudoMetricSpace
      (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace hm_top hm_compact T (n + 1) B]

/-- Section 2 unnumbered theorem (`threescrambled.tex` lines 472–486): assuming
`Descriptive.ShelahFSigmaCliquePrinciple` (consistent with $\mathrm{ZFC} + \neg\mathrm{CH}$),
for all $n \ge 2$ there exists a homeomorphism $T \colon 2^\mathbb{N} \to 2^\mathbb{N}$ that has
a distributionally $n$-scrambled Cantor set containing a distributionally finitely scrambled set
of cardinality $\mathfrak{c}$, yet has no $(n+1)$-scrambled Cantor set. -/
theorem theorem_continuum_scrambled (hshelah : Descriptive.ShelahFSigmaCliquePrinciple) :
    ∀ ⦃n : ℕ⦄, 2 ≤ n →
      ∃ (T : (ℕ → Bool) ≃ₜ (ℕ → Bool)) (C S : Set (ℕ → Bool)),
        Descriptive.IsCantorSet C ∧
        S ⊆ C ∧
        #S = Cardinal.continuum.{0} ∧
        @Dynamics.IsDistScrambledSet (ℕ → Bool)
          (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace T n C ∧
        @Dynamics.IsDistFinitelyScrambledSet (ℕ → Bool)
          (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace T S ∧
        ¬ ∃ B : Set (ℕ → Bool), Descriptive.IsCantorSet B ∧
          @Dynamics.IsNScrambledSet (ℕ → Bool)
            (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace T (n + 1) B := by
  obtain ⟨G, hG, ⟨Y, hY_clq, hY_card⟩, hno_perf⟩ := hshelah
  intro n hn
  obtain ⟨T, C, S, hC_cantor, hSC, hS_card, hC_dist, hS_dist_fin, hno_succ⟩ :=
    scrambled_cantor_of_fsigmaGraph hn hG hY_clq hno_perf
  exact ⟨T, C, S, hC_cantor, hSC, hS_card.trans hY_card, hC_dist, hS_dist_fin, hno_succ⟩

/-- Compatible-metric form of `theorem_continuum_scrambled` (`threescrambled.tex` lines 472–486).
-/
theorem theorem_continuum_scrambled_forall_metric
    (hshelah : Descriptive.ShelahFSigmaCliquePrinciple) :
    ∀ ⦃n : ℕ⦄, 2 ≤ n →
      ∃ (T : (ℕ → Bool) ≃ₜ (ℕ → Bool)) (C S : Set (ℕ → Bool)),
        Descriptive.IsCantorSet C ∧
        S ⊆ C ∧
        #S = Cardinal.continuum.{0} ∧
        ∀ (m : MetricSpace (ℕ → Bool)),
          m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace →
          @Dynamics.IsDistScrambledSet (ℕ → Bool) m.toPseudoMetricSpace T n C ∧
          @Dynamics.IsDistFinitelyScrambledSet (ℕ → Bool) m.toPseudoMetricSpace T S ∧
          ¬ ∃ B : Set (ℕ → Bool), Descriptive.IsCantorSet B ∧
            @Dynamics.IsNScrambledSet (ℕ → Bool) m.toPseudoMetricSpace T (n + 1) B := by
  intro n hn
  obtain ⟨T, C, S, hC_cantor, hSC, hS_card, hC_dist, hS_dist_fin, hno_succ⟩ :=
    theorem_continuum_scrambled hshelah hn
  refine ⟨T, C, S, hC_cantor, hSC, hS_card, fun m hm_top ↦ ?_⟩
  have hm_compact : @CompactSpace (ℕ → Bool) m.toUniformSpace.toTopologicalSpace :=
    hm_top ▸ (inferInstance : CompactSpace (ℕ → Bool))
  refine ⟨?_, fun k hk ↦ ?_, fun ⟨B, hB_cantor, hB_scr⟩ ↦ hno_succ ⟨B, hB_cantor, ?_⟩⟩
  · rw [isDistScrambledSet_iff_of_compact_metric_eq m.toPseudoMetricSpace
      (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace hm_top hm_compact T n C]
    exact hC_dist
  · rw [isDistScrambledSet_iff_of_compact_metric_eq m.toPseudoMetricSpace
      (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace hm_top hm_compact T k S]
    exact hS_dist_fin k hk
  · rwa [← isNScrambledSet_iff_of_compact_metric_eq m.toPseudoMetricSpace
      (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace hm_top hm_compact T (n + 1) B]

end MainAndShelah

section KubisShelahConsistency

universe u

/-- Theorem 2.2 (`\label{theorem:consistency}`, lines 491–502): assuming
`Descriptive.KubisShelahHypergraphPrinciple` (consistent with $\mathrm{ZFC} + \neg\mathrm{CH}$),
for every $n \ge 2$ and every Borel self-map $f \colon X \to X$ on a Polish metric space $X$, if
$f$ admits a (distributionally) $n$-scrambled set of cardinality $\aleph_2$, then $f$ admits a
nonempty perfect (distributionally) $n$-scrambled set. -/
theorem theorem_consistency (hks : Descriptive.KubisShelahHypergraphPrinciple.{u}) :
    ∀ ⦃n : ℕ⦄, 2 ≤ n →
      ∀ (X : Type u) [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
        (f : X → X), Measurable f →
        ((∃ Y : Set X, Dynamics.IsNScrambledSet f n Y ∧ #Y = Cardinal.aleph 2) →
          ∃ P : Set X, P.Nonempty ∧ Perfect P ∧ Dynamics.IsNScrambledSet f n P) ∧
        ((∃ Y : Set X, Dynamics.IsDistScrambledSet f n Y ∧ #Y = Cardinal.aleph 2) →
          ∃ P : Set X, P.Nonempty ∧ Perfect P ∧ Dynamics.IsDistScrambledSet f n P) := by
  intro n hn X _ _ _ _ f hf
  constructor
  · rintro ⟨Y, hY, hY_card⟩
    obtain ⟨P, hPne, hPperf, hPclq⟩ := hks hn X (Dynamics.scrambledHypergraph f n)
      (Dynamics.isBorelHypergraph_scrambledHypergraph hf hn)
      ⟨Y, (Dynamics.isHypergraphClique_scrambledHypergraph_iff hn).mpr hY, hY_card⟩
    exact ⟨P, hPne, hPperf, (Dynamics.isHypergraphClique_scrambledHypergraph_iff hn).mp hPclq⟩
  · rintro ⟨Y, hY, hY_card⟩
    obtain ⟨P, hPne, hPperf, hPclq⟩ := hks hn X (Dynamics.distScrambledHypergraph f n)
      (Dynamics.isBorelHypergraph_distScrambledHypergraph hf hn)
      ⟨Y, (Dynamics.isHypergraphClique_distScrambledHypergraph_iff hn).mpr hY, hY_card⟩
    exact ⟨P, hPne, hPperf, (Dynamics.isHypergraphClique_distScrambledHypergraph_iff hn).mp hPclq⟩

/-- Section 2 Remark (`threescrambled.tex` lines 504–514): assuming the simultaneous finite-arity
coloring principle `Descriptive.KubisShelahFiniteHypergraphPrinciple` (consistent with
$\mathrm{ZFC} + \neg\mathrm{CH}$), every Borel self-map on a Polish metric space admitting a
(distributionally) finitely scrambled set of cardinality $\aleph_2$ admits a nonempty perfect
(distributionally) finitely scrambled set. -/
theorem remark_finitely_scrambled
    (hks : Descriptive.KubisShelahFiniteHypergraphPrinciple.{u}) :
    ∀ (X : Type u) [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
      (f : X → X), Measurable f →
      ((∃ Y : Set X, Dynamics.IsFinitelyScrambledSet f Y ∧ #Y = Cardinal.aleph 2) →
        ∃ P : Set X, P.Nonempty ∧ Perfect P ∧ Dynamics.IsFinitelyScrambledSet f P) ∧
      ((∃ Y : Set X, Dynamics.IsDistFinitelyScrambledSet f Y ∧ #Y = Cardinal.aleph 2) →
        ∃ P : Set X, P.Nonempty ∧ Perfect P ∧ Dynamics.IsDistFinitelyScrambledSet f P) := by
  intro X _ _ _ _ f hf
  constructor
  · rintro ⟨Y, hY, hY_card⟩
    let H : ∀ k : ℕ, Set (Fin k → X) := fun k ↦
      if 2 ≤ k then Dynamics.scrambledHypergraph f k else ∅
    have hH : ∀ k : ℕ, 2 ≤ k → Descriptive.IsBorelHypergraph k (H k) := fun k hk ↦ by
      dsimp [H]
      rw [ite_eq_left hk]
      exact Dynamics.isBorelHypergraph_scrambledHypergraph hf hk
    have hYc : ∀ k : ℕ, 2 ≤ k → Descriptive.IsHypergraphClique (H k) Y := fun k hk ↦ by
      dsimp [H]
      rw [ite_eq_left hk]
      exact (Dynamics.isHypergraphClique_scrambledHypergraph_iff hk).mpr (hY k hk)
    obtain ⟨P, hPne, hPperf, hPclq⟩ := hks X H hH ⟨Y, hYc, hY_card⟩
    refine ⟨P, hPne, hPperf, fun k hk ↦ ?_⟩
    have hPk := hPclq k hk
    dsimp [H] at hPk
    rw [ite_eq_left hk] at hPk
    exact (Dynamics.isHypergraphClique_scrambledHypergraph_iff hk).mp hPk
  · rintro ⟨Y, hY, hY_card⟩
    let H : ∀ k : ℕ, Set (Fin k → X) := fun k ↦
      if 2 ≤ k then Dynamics.distScrambledHypergraph f k else ∅
    have hH : ∀ k : ℕ, 2 ≤ k → Descriptive.IsBorelHypergraph k (H k) := fun k hk ↦ by
      dsimp [H]
      rw [ite_eq_left hk]
      exact Dynamics.isBorelHypergraph_distScrambledHypergraph hf hk
    have hYc : ∀ k : ℕ, 2 ≤ k → Descriptive.IsHypergraphClique (H k) Y := fun k hk ↦ by
      dsimp [H]
      rw [ite_eq_left hk]
      exact (Dynamics.isHypergraphClique_distScrambledHypergraph_iff hk).mpr (hY k hk)
    obtain ⟨P, hPne, hPperf, hPclq⟩ := hks X H hH ⟨Y, hYc, hY_card⟩
    refine ⟨P, hPne, hPperf, fun k hk ↦ ?_⟩
    have hPk := hPclq k hk
    dsimp [H] at hPk
    rw [ite_eq_left hk] at hPk
    exact (Dynamics.isHypergraphClique_distScrambledHypergraph_iff hk).mp hPk

end KubisShelahConsistency

section NonVacuityChecks

/-- Intended-domain joint non-vacuity check for `proposition_perfect`: on `ℕ → Bool` equipped
with the complete $F_\sigma$ graph `⊤` and the coding map `(T, π)` from `introtheorem_technical`,
`B = Set.range π` satisfies every hypothesis of `proposition_perfect` at `n = 3` and produces a
nonempty perfect `⊤`-clique. -/
theorem proposition_perfect_joint_nonvacuity :
    let : MetricSpace (ℕ → Bool) := oneSidedShiftMetricSpace Bool
    ∃ (T : (ℕ → Bool) ≃ₜ (ℕ → Bool)) (B : Set (ℕ → Bool)) (π : (ℕ → Bool) → (ℕ → Bool)),
      (⊤ : SimpleGraph (ℕ → Bool)).IsBorelGraph ∧
      Measurable T ∧ Measurable T.symm ∧
      MeasurableSet B ∧ ¬ B.Countable ∧
      Dynamics.IsNScrambledSet T 3 B ∧
      Measurable π ∧ Injective π ∧
      IsSeqHom (indSeqRel (⊤ : SimpleGraph (ℕ → Bool)) 3) (notScrambledSeqRel T) π ∧
      (orbitSat T.toEquiv (Set.range π))ᶜ.Countable ∧
      ∃ P : Set (ℕ → Bool), P.Nonempty ∧ Perfect P ∧ (⊤ : SimpleGraph (ℕ → Bool)).IsClique P := by
  let : MetricSpace (ℕ → Bool) := oneSidedShiftMetricSpace Bool
  obtain ⟨hG_top, _⟩ := Descriptive.isFSigmaGraph_top_cantor
  obtain ⟨T, π, hπ_cont, hπ_inj, hhom, hsat⟩ :=
    introtheorem_technical (n := 2) le_rfl hG_top
  let B : Set (ℕ → Bool) := Set.range π
  have hB_cantor : Descriptive.IsCantorSet B :=
    Descriptive.isCantorSet_of_homeomorph_cantorSpace
      ⟨(hπ_cont.isClosedEmbedding hπ_inj).isEmbedding.toHomeomorph.symm⟩
  have hB_scr : Dynamics.IsNScrambledSet T 3 B := by
    refine ⟨by omega, fun x hx_inj hx_range ↦ ?_⟩
    have hx_pre : ∀ j : Fin 3, ∃ a : ℕ → Bool, π a = x j := fun j ↦ hx_range ⟨j, rfl⟩
    choose c hc using hx_pre
    have hc_inj : Injective c := fun j₁ j₂ h ↦ hx_inj ((hc j₁).symm.trans (h ▸ hc j₂))
    have hc_clq : (⊤ : SimpleGraph (ℕ → Bool)).IsClique (Set.range c) :=
      SimpleGraph.IsClique.top _
    have hc_mem : c ∈ unionSeqRel (injSeqRel (ℕ → Bool) 2)
        (clqGeSeqRel (⊤ : SimpleGraph (ℕ → Bool)) 3) 3 :=
      Or.inr ⟨le_rfl, hc_inj, hc_clq⟩
    have hcomp : π ∘ c = x := funext hc
    have hdist := hhom.1 c hc_mem
    rw [mem_distScrambledSeqRel_iff, hcomp] at hdist
    exact hdist.isScrambledTuple
  have hperf := proposition_perfect hG_top.isBorelGraph T.continuous.measurable
    T.symm.continuous.measurable hB_cantor.isClosed.measurableSet hB_cantor.not_countable
    hB_scr hπ_cont.measurable hπ_inj hhom.2 hsat
  exact ⟨T, B, π, hG_top.isBorelGraph, T.continuous.measurable, T.symm.continuous.measurable,
    hB_cantor.isClosed.measurableSet, hB_cantor.not_countable, hB_scr,
    hπ_cont.measurable, hπ_inj, hhom.2, hsat, hperf⟩

/-- Consistency witness for `theorem_continuum_scrambled` under `CH`: `ShelahFSigmaCliquePrinciple`
holds under `Cardinal.ContinuumHypothesis`, yielding the continuum-sized scrambled Cantor theorem.
-/
theorem theorem_continuum_scrambled_of_ch (hch : Cardinal.ContinuumHypothesis) :
    ∀ ⦃n : ℕ⦄, 2 ≤ n →
      ∃ (T : (ℕ → Bool) ≃ₜ (ℕ → Bool)) (C S : Set (ℕ → Bool)),
        Descriptive.IsCantorSet C ∧
        S ⊆ C ∧
        #S = Cardinal.continuum.{0} ∧
        @Dynamics.IsDistScrambledSet (ℕ → Bool)
          (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace T n C ∧
        @Dynamics.IsDistFinitelyScrambledSet (ℕ → Bool)
          (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace T S ∧
        ¬ ∃ B : Set (ℕ → Bool), Descriptive.IsCantorSet B ∧
          @Dynamics.IsNScrambledSet (ℕ → Bool)
            (oneSidedShiftMetricSpace Bool).toPseudoMetricSpace T (n + 1) B :=
  theorem_continuum_scrambled (Descriptive.shelahFSigmaCliquePrinciple_of_continuumHypothesis hch)

/-- Intended-domain joint non-vacuity check for `theorem_consistency` and
`remark_finitely_scrambled`: whenever `Cardinal.aleph 2 ≤ Cardinal.continuum.{0}`, the Cantor
homeomorphism `T` built from `introtheorem_technical` on `⊤` admits a Cantor set `C = Set.range π`
that is distributionally finitely scrambled (and contains an `ℵ₂`-sized subset `Y ⊆ C` satisfying
all hypotheses of both `theorem_consistency` and `remark_finitely_scrambled`). -/
theorem remark_finitely_scrambled_joint_nonvacuity
    (hcard : (Cardinal.aleph 2 : Cardinal.{0}) ≤ Cardinal.continuum.{0}) :
    let : MetricSpace (ℕ → Bool) := oneSidedShiftMetricSpace Bool
    ∃ (T : (ℕ → Bool) ≃ₜ (ℕ → Bool)) (Y P : Set (ℕ → Bool)),
      Measurable (T : (ℕ → Bool) → (ℕ → Bool)) ∧
      #Y = Cardinal.aleph 2 ∧
      Dynamics.IsDistFinitelyScrambledSet T Y ∧
      Dynamics.IsFinitelyScrambledSet T Y ∧
      P.Nonempty ∧ Perfect P ∧
      Dynamics.IsDistFinitelyScrambledSet T P ∧
      Dynamics.IsFinitelyScrambledSet T P := by
  let : MetricSpace (ℕ → Bool) := oneSidedShiftMetricSpace Bool
  obtain ⟨hG_top, _⟩ := Descriptive.isFSigmaGraph_top_cantor
  obtain ⟨T, π, hπ_cont, hπ_inj, hhom, _⟩ :=
    introtheorem_technical (n := 2) le_rfl hG_top
  let P : Set (ℕ → Bool) := Set.range π
  have hP_cantor : Descriptive.IsCantorSet P :=
    Descriptive.isCantorSet_of_homeomorph_cantorSpace
      ⟨(hπ_cont.isClosedEmbedding hπ_inj).isEmbedding.toHomeomorph.symm⟩
  have hP_dist_fin : Dynamics.IsDistFinitelyScrambledSet T P := by
    intro k hk
    refine ⟨hk, fun x hx_inj hx_range ↦ ?_⟩
    have hx_pre : ∀ j : Fin k, ∃ a : ℕ → Bool, π a = x j := fun j ↦ hx_range ⟨j, rfl⟩
    choose c hc using hx_pre
    have hc_inj : Injective c := fun j₁ j₂ h ↦ hx_inj ((hc j₁).symm.trans (h ▸ hc j₂))
    have hc_mem : c ∈ unionSeqRel (injSeqRel (ℕ → Bool) 2)
        (clqGeSeqRel (⊤ : SimpleGraph (ℕ → Bool)) 3) k := by
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact Or.inl ⟨rfl, hc_inj⟩
      · exact Or.inr ⟨hlt, hc_inj, SimpleGraph.IsClique.top _⟩
    have hcomp : π ∘ c = x := funext hc
    have hdist := hhom.1 c hc_mem
    rw [mem_distScrambledSeqRel_iff, hcomp] at hdist
    exact hdist
  have hP_fin : Dynamics.IsFinitelyScrambledSet T P := hP_dist_fin.isFinitelyScrambledSet
  have hP_mk : #P = Cardinal.continuum.{0} := by
    calc #P = #(ℕ → Bool) := by simpa using Cardinal.mk_range_eq_of_injective hπ_inj
      _ = Cardinal.continuum.{0} := by
          rw [Cardinal.mk_arrow, Cardinal.mk_fintype Bool, Cardinal.mk_nat, Fintype.card_bool,
            Nat.cast_ofNat, Cardinal.lift_id, Cardinal.lift_aleph0, Cardinal.two_power_aleph0]
  obtain ⟨Y, hYP, hY_card⟩ := Cardinal.le_mk_iff_exists_subset.mp (hcard.trans_eq hP_mk.symm)
  exact ⟨T, Y, P, T.continuous.measurable, hY_card, hP_dist_fin.mono hYP, hP_fin.mono hYP,
    hP_cantor.nonempty, hP_cantor.perfect, hP_dist_fin, hP_fin⟩

end NonVacuityChecks

end Papers.arxiv_2609_00514
