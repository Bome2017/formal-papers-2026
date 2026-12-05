module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Churchill, Dakota Williams, "A
   Discretization of Bertrand's Paradox", arXiv:2608.14970v1, https://arxiv.org/abs/2608.14970v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14970.Basic
public import Papers.arxiv_2608_14970.AngularMethod
public import Papers.arxiv_2608_14970.RadialMethod
public import Papers.arxiv_2608_14970.WithinDiskMethod

/-!
# Synthesis of the Discretized Bertrand Paradox Models

Top-level synthesis and non-vacuity verification for Churchill and Williams (`arXiv:2608.14970`),
uniting the three discrete chord-space constructions under standard Lean axioms:

## Main declarations

- `withinDiskSampleSpace_eq_radialSampleSpace`: equality of the equidistant within-disk chord
  sample space $\Omega_{m,n}$ ($r_j = j/m$) and the radial chord sample space.
- `discretized_bertrand_paradox`: combined theorem establishing all three asymptotic limits on
  canonical finite chord spaces: $1/3$ for the angular separation method, $1/2$ for the radial
  method (and equidistant within-disk circles), and $1/4$ for equal-area concentric circles.
- `sampleSpace_cards_four`: concrete cardinality and non-vacuity verification at $m = 4, n = 4$.

## Source correspondence

- `pmetemplate03.tex`, Sections 1–5 (lines 128–326).
-/

public section

namespace Papers.arxiv_2608_14970

open Filter Topology

/-- The equidistant within-disk sample space ($r_j = j/m$) and the radial sample space on $R_n$
consist of the exact same finite set of chords of $S^1$. -/
theorem withinDiskSampleSpace_eq_radialSampleSpace (m n : ℕ) (hm : 2 ≤ m) :
    withinDiskSampleSpace m n hm = radialSampleSpace m n hm := by
  ext c
  rw [mem_withinDiskSampleSpace_iff, mem_radialSampleSpace_iff]
  constructor
  · rintro ⟨j, hj, A, hA, hmid⟩
    refine ⟨A, hA, ?_⟩
    rw [mem_radialChordSetAt_iff]
    exact ⟨j, hj, hmid⟩
  · rintro ⟨A, hA, hc⟩
    rw [mem_radialChordSetAt_iff] at hc
    rcases hc with ⟨j, hj, hmid⟩
    exact ⟨j, hj, A, hA, hmid⟩

/-- Combined main theorem of Churchill and Williams (`arXiv:2608.14970`): three natural finite
discretizations of Bertrand's chord selection experiment—each choosing a chord uniformly at
random from a finite sample space of evenly spaced chords on $S^1$—yield distinct limiting
probabilities of selecting a long chord:
1. $1/3$ in the angular separation discretization (`angularSampleSpace`),
2. $1/2$ in the radial discretization (`radialSampleSpace`) as well as the equidistant
   concentric-circle discretization (`withinDiskSampleSpace`, $r_j = j/m$), and
3. $1/4$ in the equal-area concentric-circle discretization (`equalAreaWithinDiskSampleSpace`,
   $r_j = \sqrt{j/m}$). -/
theorem discretized_bertrand_paradox :
    Tendsto (fun n : ℕ ↦ uniformChordProb (angularSampleSpace n))
      atTop (nhds (1 / 3)) ∧
    Tendsto
      (fun p : ℕ × ℕ ↦
        if h : 2 ≤ p.1 ∧ 2 ≤ p.2 then
          have : NeZero p.2 := ⟨by omega⟩
          uniformChordProb (radialSampleSpace p.1 p.2 h.1)
        else 0)
      (atTop ×ˢ atTop) (nhds (1 / 2)) ∧
    Tendsto
      (fun p : {m : ℕ // 2 ≤ m} × {n : ℕ // 1 ≤ n} ↦
        have : NeZero p.2.1 := ⟨by have := p.2.2; omega⟩
        uniformChordProb (withinDiskSampleSpace p.1.1 p.2.1 p.1.2))
      atTop (nhds (1 / 2)) ∧
    Tendsto
      (fun p : {m : ℕ // 2 ≤ m} × {n : ℕ // 1 ≤ n} ↦
        have : NeZero p.2.1 := ⟨by have := p.2.2; omega⟩
        uniformChordProb (equalAreaWithinDiskSampleSpace p.1.1 p.2.1 p.1.2))
      atTop (nhds (1 / 4)) :=
  ⟨tendsto_uniformChordProb_angularSampleSpace,
   tendsto_uniformChordProb_radialSampleSpace,
   tendsto_uniformChordProb_withinDiskSampleSpace,
   tendsto_uniformChordProb_equalAreaWithinDiskSampleSpace⟩

/-- Concrete non-vacuity and cardinality verification at $m = 4, n = 4$: the angular sample space
has $\binom{4}{2} = 6$ chords, while the radial, equidistant within-disk, and equal-area
within-disk sample spaces each have $(4 - 1) \cdot 4 = 12$ chords. -/
theorem sampleSpace_cards_four :
    (angularSampleSpace 4).card = 6 ∧
    (radialSampleSpace 4 4 (by decide)).card = 12 ∧
    (withinDiskSampleSpace 4 4 (by decide)).card = 12 ∧
    (equalAreaWithinDiskSampleSpace 4 4 (by decide)).card = 12 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [card_angularSampleSpace]
    decide
  · rw [card_radialSampleSpace]
  · rw [card_withinDiskSampleSpace]
  · rw [card_equalAreaWithinDiskSampleSpace]

end Papers.arxiv_2608_14970
