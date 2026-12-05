module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongqi Xiao, Xiaodong Jia, "Coherence of
   Smyth powerspaces", arXiv:2607.05828, https://arxiv.org/abs/2607.05828. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_05828/README.md.
-/

public import Papers.arxiv_2607_05828.SmythCoherence
public import Papers.arxiv_2607_05828.WeaklyHausdorffCounterexample
public import Papers.arxiv_2607_05828.CoherentCounterexample
public import Papers.arxiv_2607_05828.ScottCounterexamplePoset
public import Papers.arxiv_2607_05828.ScottCounterexample

/-!
# Coherence of Smyth Powerspaces (`arXiv:2607.05828`)

Complete formalization under standard Lean axioms of Rongqi Xiao and Xiaodong Jia,
"Coherence of Smyth powerspaces" (`arXiv:2607.05828`, 2026-07-07).

## Main declarations

- **General characterization & Hausdorff corollary (`SmythCoherence`)**:
  - `Papers.arxiv_2607_05828.SmythFull`, `Papers.arxiv_2607_05828.SmythSpace`: the full Smyth
    powerspace $\mathcal{Q}_v(X)$ and the nonempty Smyth powerspace $\mathcal{Q}^*_v(X)$.
  - `Papers.arxiv_2607_05828.smythFullHomeomorphTopAdjoin`,
    `Papers.arxiv_2607_05828.smythSpace_coherent_iff_smythFull`,
    `Papers.arxiv_2607_05828.smythSpace_weaklyHausdorff_iff_smythFull`: reduction between
    $\mathcal{Q}^*_v(X)$ and $\mathcal{Q}_v(X) \simeq_t (\mathcal{Q}^*_v(X))^\top$.
  - `Papers.arxiv_2607_05828.continuous_smythInter`: continuity of binary intersection on
    $\mathcal{Q}_v(X)$ for coherent weakly Hausdorff spaces $X$.
  - `Papers.arxiv_2607_05828.coherent_of_smythSpace_coherent`,
    `Papers.arxiv_2607_05828.weaklyHausdorff_of_smythSpace_weaklyHausdorff`,
    `Papers.arxiv_2607_05828.coherent_and_weaklyHausdorff_iff_smythSpace`,
    `Papers.arxiv_2607_05828.coherent_and_weaklyHausdorff_tfae`: equivalence of coherence and
    weak Hausdorffness for $X$, $\mathcal{Q}_v(X)$, and $\mathcal{Q}^*_v(X)$.
  - `Papers.arxiv_2607_05828.smythSpace_stronglyWellFiltered_of_t2`: strong well-filteredness
    of $\mathcal{Q}^*_v(X)$ for every Hausdorff space $X$ (answering Question 7.6 of Xu).
- **Weakly Hausdorff counterexample (`WeaklyHausdorffCounterexample`)**:
  - `Papers.arxiv_2607_05828.CounterexampleWH`,
    `Papers.arxiv_2607_05828.counterexampleWH_weaklyHausdorff`,
    `Papers.arxiv_2607_05828.not_smythSpace_counterexampleWH_weaklyHausdorff`: disjoint sum
    $E \sqcup [0, 2]$ is weakly Hausdorff while $\mathcal{Q}^*_v(E \sqcup [0, 2])$ is not.
- **Coherent $T_1$ counterexample (`CoherentCounterexample`)**:
  - `Papers.arxiv_2607_05828.CoherentCounterexample`,
    `Papers.arxiv_2607_05828.coherentCounterexample_isCoherentSpace`,
    `Papers.arxiv_2607_05828.coherentCounterexample_not_weaklyHausdorff`,
    `Papers.arxiv_2607_05828.exists_coherent_not_coherent_smythSpace`: compact, coherent, $T_1$,
    locally compact, second-countable space $X$ whose Smyth powerspace $\mathcal{Q}^*_v(X)$ is
    not coherent.
- **Scott-space counterexample (`ScottCounterexamplePoset`, `ScottCounterexample`)**:
  - `Papers.arxiv_2607_05828.ScottCounterexample`,
    `Papers.arxiv_2607_05828.scottCounterexample_isDirectedComplete`,
    `Papers.arxiv_2607_05828.scottCounterexample_isCoherentSpace`,
    `Papers.arxiv_2607_05828.exists_dcpo_coherent_scott_not_coherent_smythSpace`: dcpo $P$ whose
    Scott space $\Sigma P$ is coherent while $\mathcal{Q}^*_v(\Sigma P)$ is not coherent.
- **Closing summary (`Papers.arxiv_2607_05828.smyth_coherence_summary`)**:
  - Section 6 five-point logical summary for $X$ and $\mathcal{Q}^*_v(X)$.

## Source correspondence

- `main.tex` (`arXiv:2607.05828`, Sections 2–6):
  - Section 3 (`\label{remark-adding-top}`, Corollary 3.7): `SmythCoherence`,
    `WeaklyHausdorffCounterexample`.
  - Section 4: `CoherentCounterexample`.
  - Section 5: `ScottCounterexamplePoset`,
    `ScottCounterexample`.
  - Section 6 (items 1–5, lines 783–789): `smyth_coherence_summary`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2607_05828

universe u

/-- Closing summary (Section 6, items 1–5): logical relationship between coherence and weak
Hausdorffness of $X$ and $\mathcal{Q}^*_v(X)$:
1. $\mathcal{Q}^*_v(X)$ coherent $\implies X$ coherent;
2. $\mathcal{Q}^*_v(X)$ weakly Hausdorff $\implies X$ weakly Hausdorff;
3. $X$ weakly Hausdorff $\not\implies \mathcal{Q}^*_v(X)$ weakly Hausdorff;
4. $X$ coherent $\not\implies \mathcal{Q}^*_v(X)$ coherent;
5. $X$ coherent and weakly Hausdorff $\iff \mathcal{Q}^*_v(X)$ coherent and weakly Hausdorff. -/
public theorem smyth_coherence_summary :
    (∀ (X : Type u) [TopologicalSpace X],
      TopologicalSpace.IsCoherentSpace (SmythSpace X) → TopologicalSpace.IsCoherentSpace X) ∧
    (∀ (X : Type u) [TopologicalSpace X],
      TopologicalSpace.WeaklyHausdorffSpace (SmythSpace X) →
        TopologicalSpace.WeaklyHausdorffSpace X) ∧
    (∃ (X : Type) (_ : TopologicalSpace X),
      TopologicalSpace.WeaklyHausdorffSpace X ∧
        ¬ TopologicalSpace.WeaklyHausdorffSpace (SmythSpace X)) ∧
    (∃ (X : Type) (_ : TopologicalSpace X),
      TopologicalSpace.IsCoherentSpace X ∧
        ¬ TopologicalSpace.IsCoherentSpace (SmythSpace X)) ∧
    (∀ (X : Type u) [TopologicalSpace X],
      (TopologicalSpace.IsCoherentSpace X ∧ TopologicalSpace.WeaklyHausdorffSpace X) ↔
        (TopologicalSpace.IsCoherentSpace (SmythSpace X) ∧
          TopologicalSpace.WeaklyHausdorffSpace (SmythSpace X))) :=
  ⟨fun _ ↦ coherent_of_smythSpace_coherent,
   fun _ ↦ weaklyHausdorff_of_smythSpace_weaklyHausdorff,
   ⟨CounterexampleWH, inferInstance,
    counterexampleWH_weaklyHausdorff, not_smythSpace_counterexampleWH_weaklyHausdorff⟩,
   exists_coherent_not_coherent_smythSpace,
   fun _ ↦ coherent_and_weaklyHausdorff_iff_smythSpace⟩

end Papers.arxiv_2607_05828
