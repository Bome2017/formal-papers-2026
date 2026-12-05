module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Liu, Jan Kronqvist, Fabricio Oliveira,
   "Input convex neural networks as surrogates in mathematical optimisation", arXiv:2608.09707,
   https://arxiv.org/abs/2608.09707. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09707.ConcaveEnvelope
public import Papers.arxiv_2608_09707.MipRelaxation

/-!
# Epigraph Embedding Validity and Strongest Continuous Relaxation (`arxiv-2608.09707`)

Projection equivalences, Big-$M$ ICNN-MIP LP relaxation connections, validity characterizations
(`IsEpigraphValid` and `IsEpigraphValidWeak`), strongest continuous relaxation objective ordering
via `outerFeasible`, and non-vacuity and sharpness witnesses on `Fin 2` for embedded input convex
neural network (ICNN) surrogates matching Yu Liu, Jan Kronqvist, and Fabricio Oliveira,
*"Input convex neural networks as surrogates in mathematical optimisation"*.

## Main declarations

- **Projection and LP relaxation connections**:
  `Optimization.epigraphEmbFeasible_proj_iff`,
  `Optimization.evalScalar_le_of_epigraphEmbFeasible`,
  `Optimization.origFeasible_subset_epigraphEmbFeasible_proj`,
  `Optimization.isLpRelaxFeasible_to_epigraphEmbFeasible`,
  `Optimization.origFeasible_subset_lpRelax_embedded`,
  `Optimization.lpRelax_embedded_min_eq_evalScalar`,
  `Optimization.sInf_epigraphEmb_le_sInf_lpRelax_le_sInf_orig`,
  `Optimization.lpRelax_embedded_exact_of_isEpigraphValid`.
- **Epigraph embedding validity characterizations**:
  `Optimization.IsEpigraphValid.to_weak`,
  `Optimization.epigraphEmbFeasible_nonempty_iff_of_monotone`,
  `Optimization.isEpigraphValidWeak_of_monotone`,
  `Optimization.isEpigraphValid_of_strictMono`,
  `Optimization.isEpigraphValid_iff_replace_le`,
  `Optimization.isEpigraphValidWeak_iff_replace_le`,
  `Optimization.orig_isMinOn_of_epigraph_isMinOn`,
  `Optimization.orig_isMinOn_of_epigraph_isMinOn_weak`.
- **Outer feasibility and strongest continuous relaxation**:
  `Optimization.outerFeasible`, `Optimization.outerFeasible_def`,
  `Optimization.mem_outerFeasible_iff`, `Optimization.outerFeasible_mono`,
  `Optimization.outerFeasible_graphOnBox_eq_origFeasible`,
  `Optimization.graphOnBox_subset_projectedEnvelopeSet`,
  `Optimization.origFeasible_subset_outerFeasible_envelope`,
  `Optimization.projectedEnvelopeSet_subset_epigraph`,
  `Optimization.sInf_outerFeasible_convex_le_envelope_le_orig`,
  `Optimization.sInf_epigraph_le_sInf_outerFeasible_envelope_le_orig`.
- **Non-vacuity and sharpness witnesses on `Fin 2`**:
  `Optimization.exists_isEpigraphValid_fin2`,
  `Optimization.exists_isEpigraphValidWeak_not_isEpigraphValid_of_monotone_fin2`,
  `Optimization.exists_epigraph_invalid_negObj_fin2`,
  `Optimization.exists_epigraph_invalid_lowerBound_fin2`,
  `Optimization.exists_strict_sandwich_separation_fin2`.

## Source correspondence

Anchored to `main.tex` (Section 4):

- `\eqref{eq:icnn-full}`: `epigraphEmbFeasible_proj_iff`,
  `evalScalar_le_of_epigraphEmbFeasible`,
  `origFeasible_subset_epigraphEmbFeasible_proj`.
- `\label{def:validity}`: `IsEpigraphValid.to_weak`,
  `epigraphEmbFeasible_nonempty_iff_of_monotone`,
  `isEpigraphValidWeak_of_monotone`, `isEpigraphValid_of_strictMono`,
  `isEpigraphValid_iff_replace_le`, `isEpigraphValidWeak_iff_replace_le`,
  `orig_isMinOn_of_epigraph_isMinOn`, `orig_isMinOn_of_epigraph_isMinOn_weak`.
- `\label{sec:validity}` (Big-$M$ LP relaxation connection):
  `isLpRelaxFeasible_to_epigraphEmbFeasible`,
  `origFeasible_subset_lpRelax_embedded`,
  `lpRelax_embedded_min_eq_evalScalar`,
  `sInf_epigraphEmb_le_sInf_lpRelax_le_sInf_orig`,
  `lpRelax_embedded_exact_of_isEpigraphValid`.
- `\label{thm:strongest_relax}`: `outerFeasible`, `outerFeasible_def`,
  `mem_outerFeasible_iff`, `outerFeasible_mono`,
  `outerFeasible_graphOnBox_eq_origFeasible`,
  `graphOnBox_subset_projectedEnvelopeSet`,
  `origFeasible_subset_outerFeasible_envelope`,
  `projectedEnvelopeSet_subset_epigraph`,
  `sInf_outerFeasible_convex_le_envelope_le_orig`,
  `sInf_epigraph_le_sInf_outerFeasible_envelope_le_orig`.
- Counterexamples and separation witnesses:
  `exists_isEpigraphValid_fin2`,
  `exists_isEpigraphValidWeak_not_isEpigraphValid_of_monotone_fin2`,
  `exists_epigraph_invalid_negObj_fin2`,
  `exists_epigraph_invalid_lowerBound_fin2`,
  `exists_strict_sandwich_separation_fin2`.

## Formalization Notes

- **Statement discrepancy in validity under monotonicity**: In Section 4.1,
  nondecreasing `h` and `g` in `y` are cited as making the epigraph embedding
  valid in the sense of `\label{def:validity}` (which requires every optimal
  epigraph solution `(x*, y*)` to satisfy `y* = \hat{f}(x*)`). When `h` is
  constant (hence nondecreasing) in `y` and `g` does not bind `y` from above,
  slack solutions `(x*, y*)` with `y* > \hat{f}(x*)` remain optimal, so strict
  validity fails (`exists_isEpigraphValidWeak_not_isEpigraphValid_of_monotone_fin2`);
  monotone `h` and `g` guarantee only weak optimizer-tightening validity
  (`isEpigraphValidWeak_of_monotone`), whereas strict monotonicity of `h` in `y`
  together with monotonicity of `g` in `y` suffices for strict validity
  (`isEpigraphValid_of_strictMono`).
-/

@[expose] public section

namespace Optimization

private lemma nonempty_image_iff_of_subset_of_lower {α β : Type*}
    {f : α → ℝ} {g : β → ℝ} {S : Set α} {T : Set β}
    (hsub : f '' S ⊆ g '' T) (hlb : ∀ b ∈ g '' T, ∃ a ∈ f '' S, a ≤ b) :
    T.Nonempty ↔ S.Nonempty := by
  rw [← Set.image_nonempty (f := g), ← Set.image_nonempty (f := f)]
  exact ⟨fun ⟨b, hb⟩ ↦ by obtain ⟨a, ha, _⟩ := hlb b hb; exact ⟨a, ha⟩,
    fun hS ↦ hS.mono hsub⟩

private lemma bddBelow_iff_of_subset_of_lower {A B : Set ℝ}
    (hsub : A ⊆ B) (hlb : ∀ b ∈ B, ∃ a ∈ A, a ≤ b) :
    BddBelow B ↔ BddBelow A :=
  ⟨fun hB ↦ hB.mono hsub, fun ⟨m, hm⟩ ↦ ⟨m, fun b hb ↦ by
    obtain ⟨a, ha, hab⟩ := hlb b hb
    exact (hm ha).trans hab⟩⟩

private lemma sInf_eq_of_subset_of_lower {A B : Set ℝ}
    (hsub : A ⊆ B) (hlb : ∀ b ∈ B, ∃ a ∈ A, a ≤ b) :
    sInf B = sInf A := by
  by_cases hA : A.Nonempty
  · have hB : B.Nonempty := hA.mono hsub
    by_cases hbdd : BddBelow A
    · have hbddB : BddBelow B := (bddBelow_iff_of_subset_of_lower hsub hlb).mpr hbdd
      refine le_antisymm (csInf_le_csInf hbddB hA hsub) (le_csInf hB fun b hb ↦ ?_)
      obtain ⟨a, ha, hab⟩ := hlb b hb
      exact (csInf_le hbdd ha).trans hab
    · have hbddB : ¬ BddBelow B := fun h ↦
        hbdd ((bddBelow_iff_of_subset_of_lower hsub hlb).mp h)
      rw [Real.sInf_of_not_bddBelow hbddB, Real.sInf_of_not_bddBelow hbdd]
  · have hA_empty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
    have hB_empty : B = ∅ := Set.not_nonempty_iff_eq_empty.mp fun ⟨b, hb⟩ ↦ by
      obtain ⟨a, ha, _⟩ := hlb b hb
      exact hA ⟨a, ha⟩
    rw [hA_empty, hB_empty]

/-! ### 1. Epigraph Embedding Projection and ICNN-MIP LP Relaxation Connection -/

section ProjectionAndLpConnection

variable {k n m : ℕ} {width : Fin (k + 1) → ℕ}

/-- Projection of the LP epigraph embedding feasible set onto `(x, y)` under nonnegative weights:
there exists a feasible hidden state `h` for `(x, h, y) ∈ epigraphEmbFeasible g l u net` if and
only if `x ∈ boxSet l u`, `∀ j, g x y j ≤ 0`, and `net.evalScalar Real.relu x ≤ y`. -/
theorem epigraphEmbFeasible_proj_iff {g : (Fin n → ℝ) → ℝ → Fin m → ℝ} {l u : Fin n → ℝ}
    {net : Ficnn n 1 width} (hW : net.IsNonnegWeights) {x : Fin n → ℝ} {y : ℝ} :
    (∃ h, (x, h, y) ∈ epigraphEmbFeasible g l u net) ↔
      x ∈ boxSet l u ∧ (∀ j, g x y j ≤ 0) ∧ net.evalScalar Real.relu x ≤ y := by
  simp only [mem_epigraphEmbFeasible_iff]
  constructor
  · rintro ⟨h, hx, hg, hh, hy⟩
    exact ⟨hx, hg, (Ficnn.exists_isEpigraphHidden_le_iff hW).mp ⟨h, hh, hy⟩⟩
  · rintro ⟨hx, hg, hy⟩
    obtain ⟨h, hh, hy_epi⟩ := (Ficnn.exists_isEpigraphHidden_le_iff hW).mpr hy
    exact ⟨h, hx, hg, hh, hy_epi⟩

/-- Under `net.IsNonnegWeights`, every epigraph-embedding feasible tuple `(x, h, y)` satisfies
`net.evalScalar Real.relu x ≤ y`. -/
theorem evalScalar_le_of_epigraphEmbFeasible {g : (Fin n → ℝ) → ℝ → Fin m → ℝ}
    {l u : Fin n → ℝ} {net : Ficnn n 1 width} (hW : net.IsNonnegWeights)
    {p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ}
    (hp : p ∈ epigraphEmbFeasible g l u net) :
    net.evalScalar Real.relu p.1 ≤ p.2.2 :=
  ((epigraphEmbFeasible_proj_iff hW).mp ⟨p.2.1, hp⟩).2.2

/-- Unconditional inclusion of the original feasible set into the `(x, y)`-projection of the LP
epigraph embedding feasible set via the exact forward-pass hidden state `net.evalHidden Real.relu`.
-/
theorem origFeasible_subset_epigraphEmbFeasible_proj (g : (Fin n → ℝ) → ℝ → Fin m → ℝ)
    (l u : Fin n → ℝ) (net : Ficnn n 1 width) :
    origFeasible g l u (net.evalScalar Real.relu) ⊆
      {p | ∃ h, (p.1, h, p.2) ∈ epigraphEmbFeasible g l u net} := by
  rintro ⟨x, y⟩ hp
  rw [mem_origFeasible_iff] at hp
  refine ⟨net.evalHidden Real.relu x, ?_⟩
  rw [mem_epigraphEmbFeasible_iff]
  refine ⟨hp.1, hp.2.1, net.isEpigraphHidden_evalHidden x, ?_⟩
  rw [Ficnn.epigraphOutput_evalHidden, ← Ficnn.evalScalar_def, hp.2.2]

/-- Every tuple feasible for the continuous Big-$M$ LP relaxation of the ICNN-MIP together with
the outer inequality constraints `g x y ≤ 0` projects to a feasible point of the LP epigraph
embedding. -/
theorem isLpRelaxFeasible_to_epigraphEmbFeasible {g : (Fin n → ℝ) → ℝ → Fin m → ℝ}
    {l u : Fin n → ℝ} {lBound uBound : (i : Fin (k + 1)) → Fin (width i) → ℝ}
    {net : Ficnn n 1 width} {x : Fin n → ℝ} {h s z : Ficnn.HiddenState width} {y : ℝ}
    (hfeas : net.IsLpRelaxFeasible l u lBound uBound x h s z y) (hg : ∀ j, g x y j ≤ 0) :
    (x, h, y) ∈ epigraphEmbFeasible g l u net := by
  obtain ⟨hx, hh, hy⟩ := net.isLpRelaxFeasible_to_isEpigraphHidden hfeas
  rw [mem_epigraphEmbFeasible_iff]
  exact ⟨hx, hg, hh, hy.symm.le⟩

/-- Under valid pre-activation bounds on `boxSet l u`, every original feasible point `(x, y)`
lifts to a feasible tuple of the Big-$M$ ICNN-MIP LP relaxation satisfying `g x y ≤ 0`. -/
theorem origFeasible_subset_lpRelax_embedded {g : (Fin n → ℝ) → ℝ → Fin m → ℝ}
    {l u : Fin n → ℝ} {lBound uBound : (i : Fin (k + 1)) → Fin (width i) → ℝ}
    {net : Ficnn n 1 width}
    (hBnd : ∀ x ∈ boxSet l u, net.PreActInBounds x lBound uBound) :
    origFeasible g l u (net.evalScalar Real.relu) ⊆
      {p | (∃ h s z, net.IsLpRelaxFeasible l u lBound uBound p.1 h s z p.2) ∧
        ∀ j, g p.1 p.2 j ≤ 0} := by
  rintro ⟨x, y⟩ hp
  rw [mem_origFeasible_iff] at hp
  rcases hp with ⟨hx, hg, hy⟩
  dsimp only at hx hg hy
  subst hy
  obtain ⟨s, z, hmip⟩ := net.exists_isMipFeasible_of_preActInBounds hx (hBnd x hx)
  exact ⟨⟨net.evalHidden Real.relu x, s, z, net.isMipFeasible_subset_isLpRelaxFeasible hmip⟩, hg⟩

/-- At a fixed input `x ∈ boxSet l u` satisfying pre-activation bounds `PreActInBounds` and
`∀ j, g x (net.evalScalar Real.relu x) j ≤ 0`, the exact output `net.evalScalar Real.relu x` is
the least feasible output of the constrained Big-$M$ ICNN-MIP LP relaxation under
`net.IsNonnegWeights`. -/
theorem lpRelax_embedded_min_eq_evalScalar {g : (Fin n → ℝ) → ℝ → Fin m → ℝ}
    {l u : Fin n → ℝ} {lBound uBound : (i : Fin (k + 1)) → Fin (width i) → ℝ}
    {net : Ficnn n 1 width} (hW : net.IsNonnegWeights) {x : Fin n → ℝ}
    (hx : x ∈ boxSet l u) (hBnd : net.PreActInBounds x lBound uBound)
    (hg : ∀ j, g x (net.evalScalar Real.relu x) j ≤ 0) :
    IsLeast {y | ∃ h s z, net.IsLpRelaxFeasible l u lBound uBound x h s z y ∧ ∀ j, g x y j ≤ 0}
      (net.evalScalar Real.relu x) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, z, hmip⟩ := net.exists_isMipFeasible_of_preActInBounds hx hBnd
    exact ⟨net.evalHidden Real.relu x, s, z, net.isMipFeasible_subset_isLpRelaxFeasible hmip, hg⟩
  · rintro y ⟨h, s, z, hfeas, _⟩
    exact net.evalScalar_le_of_isLpRelaxFeasible hW hfeas

/-- Ordering of optimal infima across the LP epigraph embedding, the embedded Big-$M$ ICNN-MIP LP
relaxation, and the original problem under valid pre-activation bounds, assuming original
feasibility and boundedness below of the epigraph objective. -/
theorem sInf_epigraphEmb_le_sInf_lpRelax_le_sInf_orig
    (h : (Fin n → ℝ) → ℝ → ℝ) {g : (Fin n → ℝ) → ℝ → Fin m → ℝ}
    {l u : Fin n → ℝ} {lBound uBound : (i : Fin (k + 1)) → Fin (width i) → ℝ}
    {net : Ficnn n 1 width}
    (hBnd : ∀ x ∈ boxSet l u, net.PreActInBounds x lBound uBound)
    (hne : (origFeasible g l u (net.evalScalar Real.relu)).Nonempty)
    (hbdd : BddBelow ((fun p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h p.1 p.2.2) ''
      epigraphEmbFeasible g l u net)) :
    sInf ((fun p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h p.1 p.2.2) ''
        epigraphEmbFeasible g l u net) ≤
      sInf ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
        {p | (∃ h' s z, net.IsLpRelaxFeasible l u lBound uBound p.1 h' s z p.2) ∧
          ∀ j, g p.1 p.2 j ≤ 0}) ∧
    sInf ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
        {p | (∃ h' s z, net.IsLpRelaxFeasible l u lBound uBound p.1 h' s z p.2) ∧
          ∀ j, g p.1 p.2 j ≤ 0}) ≤
      sInf ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
        origFeasible g l u (net.evalScalar Real.relu)) := by
  let S_orig := origFeasible g l u (net.evalScalar Real.relu)
  let S_lp : Set ((Fin n → ℝ) × ℝ) :=
    {p | (∃ h' s z, net.IsLpRelaxFeasible l u lBound uBound p.1 h' s z p.2) ∧
      ∀ j, g p.1 p.2 j ≤ 0}
  let obj : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ h p.1 p.2
  have hsub_orig_lp : S_orig ⊆ S_lp := origFeasible_subset_lpRelax_embedded hBnd
  have hsub_lp_epi : obj '' S_lp ⊆
      (fun p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h p.1 p.2.2) ''
        epigraphEmbFeasible g l u net := by
    rintro _ ⟨⟨x, y⟩, ⟨⟨h', s, z, hfeas⟩, hg⟩, rfl⟩
    exact ⟨(x, h', y), isLpRelaxFeasible_to_epigraphEmbFeasible hfeas hg, rfl⟩
  have hne_lp : (obj '' S_lp).Nonempty := (hne.mono hsub_orig_lp).image obj
  have hbdd_lp : BddBelow (obj '' S_lp) := hbdd.mono hsub_lp_epi
  exact ⟨csInf_le_csInf hbdd hne_lp hsub_lp_epi,
    csInf_le_csInf hbdd_lp (hne.image obj) (Set.image_mono hsub_orig_lp)⟩

/-- Under `IsEpigraphValid h g l u net` and valid pre-activation bounds on `boxSet l u`, if
`origFeasible` is nonempty and the epigraph objective is bounded below, then the embedded
Big-$M$ ICNN-MIP LP relaxation has the same optimal infimum as the original problem, and any
minimizer of the embedded LP relaxation recovers `y = net.evalScalar Real.relu x` and projects to
an original minimizer. -/
theorem lpRelax_embedded_exact_of_isEpigraphValid
    {h : (Fin n → ℝ) → ℝ → ℝ} {g : (Fin n → ℝ) → ℝ → Fin m → ℝ}
    {l u : Fin n → ℝ} {lBound uBound : (i : Fin (k + 1)) → Fin (width i) → ℝ}
    {net : Ficnn n 1 width}
    (hv : IsEpigraphValid h g l u net)
    (hBnd : ∀ x ∈ boxSet l u, net.PreActInBounds x lBound uBound)
    (hne : (origFeasible g l u (net.evalScalar Real.relu)).Nonempty)
    (hbdd : BddBelow ((fun p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h p.1 p.2.2) ''
      epigraphEmbFeasible g l u net)) :
    sInf ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
        {p | (∃ h' s z, net.IsLpRelaxFeasible l u lBound uBound p.1 h' s z p.2) ∧
          ∀ j, g p.1 p.2 j ≤ 0}) =
      sInf ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
        origFeasible g l u (net.evalScalar Real.relu)) ∧
    ∀ {x : Fin n → ℝ} {h' s z : Ficnn.HiddenState width} {y : ℝ},
      net.IsLpRelaxFeasible l u lBound uBound x h' s z y → (∀ j, g x y j ≤ 0) →
      IsMinOn (fun q : (Fin n → ℝ) × ℝ ↦ h q.1 q.2)
        {p | (∃ h'' s' z', net.IsLpRelaxFeasible l u lBound uBound p.1 h'' s' z' p.2) ∧
          ∀ j, g p.1 p.2 j ≤ 0} (x, y) →
      y = net.evalScalar Real.relu x ∧
        (x, y) ∈ origFeasible g l u (net.evalScalar Real.relu) ∧
        IsMinOn (fun q : (Fin n → ℝ) × ℝ ↦ h q.1 q.2)
          (origFeasible g l u (net.evalScalar Real.relu)) (x, y) := by
  have hord := sInf_epigraphEmb_le_sInf_lpRelax_le_sInf_orig h hBnd hne hbdd
  rw [isEpigraphValid_def] at hv
  have hsInf_eq :
      sInf ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
          {p | (∃ h' s z, net.IsLpRelaxFeasible l u lBound uBound p.1 h' s z p.2) ∧
            ∀ j, g p.1 p.2 j ≤ 0}) =
        sInf ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
          origFeasible g l u (net.evalScalar Real.relu)) :=
    le_antisymm hord.2 (hv.2.2.1 ▸ hord.1)
  refine ⟨hsInf_eq, fun {x h' s z y} hfeas hg hmin_lp ↦ ?_⟩
  have hepi_mem : (x, h', y) ∈ epigraphEmbFeasible g l u net :=
    isLpRelaxFeasible_to_epigraphEmbFeasible hfeas hg
  have hmin_epi : IsMinOn (fun q : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h q.1 q.2.2)
      (epigraphEmbFeasible g l u net) (x, h', y) := by
    intro q hq
    have hq_val : sInf ((fun p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h p.1 p.2.2) ''
        epigraphEmbFeasible g l u net) ≤ h q.1 q.2.2 :=
      csInf_le hbdd ⟨q, hq, rfl⟩
    have hxy_le : h x y ≤
        sInf ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
          origFeasible g l u (net.evalScalar Real.relu)) := by
      refine le_csInf (hne.image (fun p ↦ h p.1 p.2)) ?_
      rintro _ ⟨p₀, hp₀, rfl⟩
      exact hmin_lp (origFeasible_subset_lpRelax_embedded hBnd hp₀)
    have hxy_epi : h x y ≤
        sInf ((fun p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h p.1 p.2.2) ''
          epigraphEmbFeasible g l u net) :=
      hxy_le.trans_eq hv.2.2.1.symm
    exact hxy_epi.trans hq_val
  have hy_eq : y = net.evalScalar Real.relu x := hv.2.2.2 (x, h', y) hepi_mem hmin_epi
  have horig : (x, y) ∈ origFeasible g l u (net.evalScalar Real.relu) := by
    rw [mem_origFeasible_iff]
    rw [mem_epigraphEmbFeasible_iff] at hepi_mem
    exact ⟨hepi_mem.1, hg, hy_eq⟩
  exact ⟨hy_eq, horig, fun q hq ↦ hmin_lp (origFeasible_subset_lpRelax_embedded hBnd hq)⟩

end ProjectionAndLpConnection

/-! ### 2. Characterization of `IsEpigraphValid` and `IsEpigraphValidWeak` -/

section EpigraphValidityChar

variable {k n m : ℕ} {width : Fin (k + 1) → ℕ}

/-- Strict epigraph validity `IsEpigraphValid` implies weak optimizer-tightening validity
`IsEpigraphValidWeak` unconditionally. -/
theorem IsEpigraphValid.to_weak {h : (Fin n → ℝ) → ℝ → ℝ}
    {g : (Fin n → ℝ) → ℝ → Fin m → ℝ} {l u : Fin n → ℝ} {net : Ficnn n 1 width}
    (hv : IsEpigraphValid h g l u net) :
    IsEpigraphValidWeak h g l u net := by
  rw [isEpigraphValid_def] at hv
  rw [isEpigraphValidWeak_def]
  refine ⟨hv.1, hv.2.1, hv.2.2.1, fun p hp hmin ↦ ?_⟩
  have hy_eq : p.2.2 = net.evalScalar Real.relu p.1 := hv.2.2.2 p hp hmin
  have hp_mem : (p.1, net.evalHidden Real.relu p.1, net.evalScalar Real.relu p.1) ∈
      epigraphEmbFeasible g l u net := by
    rw [mem_epigraphEmbFeasible_iff] at hp ⊢
    refine ⟨hp.1, ?_, net.isEpigraphHidden_evalHidden p.1, ?_⟩
    · simpa only [← hy_eq] using hp.2.1
    · rw [Ficnn.epigraphOutput_evalHidden, ← Ficnn.evalScalar_def]
  refine ⟨hp_mem, fun q hq ↦ ?_⟩
  have hstep : h p.1 p.2.2 ≤ h q.1 q.2.2 := hmin hq
  change h p.1 (net.evalScalar Real.relu p.1) ≤ h q.1 q.2.2
  rwa [← hy_eq]

private lemma mem_origFeasible_of_epigraph_monotone {g : (Fin n → ℝ) → ℝ → Fin m → ℝ}
    {l u : Fin n → ℝ} {net : Ficnn n 1 width} (hW : net.IsNonnegWeights)
    (hg_mono : ∀ x ∈ boxSet l u, ∀ j, Monotone (fun y ↦ g x y j))
    {p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ}
    (hp : p ∈ epigraphEmbFeasible g l u net) :
    (p.1, net.evalScalar Real.relu p.1) ∈ origFeasible g l u (net.evalScalar Real.relu) := by
  have hproj := (epigraphEmbFeasible_proj_iff hW).mp ⟨p.2.1, hp⟩
  rw [mem_origFeasible_iff]
  refine ⟨hproj.1, fun j ↦ (hg_mono p.1 hproj.1 j hproj.2.2).trans (hproj.2.1 j), rfl⟩

/-- When `net.IsNonnegWeights` and `g` is nondecreasing in `y` on `boxSet l u`, the epigraph
embedding feasible set is nonempty if and only if the original feasible set is nonempty. -/
theorem epigraphEmbFeasible_nonempty_iff_of_monotone {g : (Fin n → ℝ) → ℝ → Fin m → ℝ}
    {l u : Fin n → ℝ} {net : Ficnn n 1 width} (hW : net.IsNonnegWeights)
    (hg_mono : ∀ x ∈ boxSet l u, ∀ j, Monotone (fun y ↦ g x y j)) :
    (epigraphEmbFeasible g l u net).Nonempty ↔
      (origFeasible g l u (net.evalScalar Real.relu)).Nonempty := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨(p.1, net.evalScalar Real.relu p.1),
      mem_origFeasible_of_epigraph_monotone hW hg_mono hp⟩,
    fun ⟨p, hp⟩ ↦ ?_⟩
  obtain ⟨h, hh⟩ := origFeasible_subset_epigraphEmbFeasible_proj g l u net hp
  exact ⟨(p.1, h, p.2), hh⟩

private lemma mem_epigraphEmbFeasible_evalHidden_iff {g : (Fin n → ℝ) → ℝ → Fin m → ℝ}
    {l u : Fin n → ℝ} {net : Ficnn n 1 width} {x : Fin n → ℝ} :
    (x, net.evalHidden Real.relu x, net.evalScalar Real.relu x) ∈
        epigraphEmbFeasible g l u net ↔
      (x, net.evalScalar Real.relu x) ∈ origFeasible g l u (net.evalScalar Real.relu) := by
  rw [mem_epigraphEmbFeasible_iff, mem_origFeasible_iff]
  refine ⟨fun ⟨hx, hg, _, _⟩ ↦ ⟨hx, hg, rfl⟩, fun ⟨hx, hg, _⟩ ↦
    ⟨hx, hg, net.isEpigraphHidden_evalHidden x, ?_⟩⟩
  rw [Ficnn.epigraphOutput_evalHidden, ← Ficnn.evalScalar_def]

/-- Under `net.IsNonnegWeights`, if both the objective `h x` and every constraint `g x · j` are
nondecreasing in `y` for `x ∈ boxSet l u`, then `IsEpigraphValidWeak h g l u net` holds
unconditionally. -/
theorem isEpigraphValidWeak_of_monotone {h : (Fin n → ℝ) → ℝ → ℝ}
    {g : (Fin n → ℝ) → ℝ → Fin m → ℝ} {l u : Fin n → ℝ} {net : Ficnn n 1 width}
    (hW : net.IsNonnegWeights)
    (hh_mono : ∀ x ∈ boxSet l u, Monotone (h x))
    (hg_mono : ∀ x ∈ boxSet l u, ∀ j, Monotone (fun y ↦ g x y j)) :
    IsEpigraphValidWeak h g l u net := by
  let objOrig : (Fin n → ℝ) × ℝ → ℝ := fun p ↦ h p.1 p.2
  let objEpi : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ → ℝ := fun p ↦ h p.1 p.2.2
  have hsub : objOrig '' origFeasible g l u (net.evalScalar Real.relu) ⊆
      objEpi '' epigraphEmbFeasible g l u net := by
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    obtain ⟨hState, hh⟩ := origFeasible_subset_epigraphEmbFeasible_proj g l u net hxy
    exact ⟨(x, hState, y), hh, rfl⟩
  have hlb : ∀ b ∈ objEpi '' epigraphEmbFeasible g l u net,
      ∃ a ∈ objOrig '' origFeasible g l u (net.evalScalar Real.relu), a ≤ b := by
    rintro _ ⟨p, hp, rfl⟩
    have horig := mem_origFeasible_of_epigraph_monotone hW hg_mono hp
    have hx := (mem_origFeasible_iff.mp horig).1
    have hle := evalScalar_le_of_epigraphEmbFeasible hW hp
    exact ⟨h p.1 (net.evalScalar Real.relu p.1),
      ⟨(p.1, net.evalScalar Real.relu p.1), horig, rfl⟩, hh_mono p.1 hx hle⟩
  rw [isEpigraphValidWeak_def]
  refine ⟨nonempty_image_iff_of_subset_of_lower hsub hlb,
    bddBelow_iff_of_subset_of_lower hsub hlb,
    sInf_eq_of_subset_of_lower hsub hlb, fun p hp hmin ↦ ?_⟩
  have horig := mem_origFeasible_of_epigraph_monotone hW hg_mono hp
  have hp_mem : (p.1, net.evalHidden Real.relu p.1, net.evalScalar Real.relu p.1) ∈
      epigraphEmbFeasible g l u net :=
    mem_epigraphEmbFeasible_evalHidden_iff.mpr horig
  refine ⟨hp_mem, fun q hq ↦ ?_⟩
  have hx := (mem_origFeasible_iff.mp horig).1
  have hle : h p.1 (net.evalScalar Real.relu p.1) ≤ h p.1 p.2.2 :=
    hh_mono p.1 hx (evalScalar_le_of_epigraphEmbFeasible hW hp)
  exact hle.trans (hmin hq)

/-- Under `net.IsNonnegWeights`, if `h x` is strictly increasing in `y` and every `g x · j` is
nondecreasing in `y` for `x ∈ boxSet l u`, then strict epigraph validity
`IsEpigraphValid h g l u net` holds unconditionally. -/
theorem isEpigraphValid_of_strictMono {h : (Fin n → ℝ) → ℝ → ℝ}
    {g : (Fin n → ℝ) → ℝ → Fin m → ℝ} {l u : Fin n → ℝ} {net : Ficnn n 1 width}
    (hW : net.IsNonnegWeights)
    (hh_smono : ∀ x ∈ boxSet l u, StrictMono (h x))
    (hg_mono : ∀ x ∈ boxSet l u, ∀ j, Monotone (fun y ↦ g x y j)) :
    IsEpigraphValid h g l u net := by
  have hweak := isEpigraphValidWeak_of_monotone hW
    (fun x hx ↦ (hh_smono x hx).monotone) hg_mono
  rw [isEpigraphValidWeak_def] at hweak
  rw [isEpigraphValid_def]
  refine ⟨hweak.1, hweak.2.1, hweak.2.2.1, fun p hp hmin ↦ ?_⟩
  have hle : net.evalScalar Real.relu p.1 ≤ p.2.2 := evalScalar_le_of_epigraphEmbFeasible hW hp
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact heq.symm
  · have hx : p.1 ∈ boxSet l u := (mem_epigraphEmbFeasible_iff.mp hp).1
    have hmem_fwd := (hweak.2.2.2 p hp hmin).1
    have hobj_le : h p.1 p.2.2 ≤ h p.1 (net.evalScalar Real.relu p.1) := hmin hmem_fwd
    exact absurd (hh_smono p.1 hx hlt) (not_lt.mpr hobj_le)

private lemma epigraph_replace_le_nonempty_iff {g : (Fin n → ℝ) → ℝ → Fin m → ℝ}
    {l u : Fin n → ℝ} {net : Ficnn n 1 width} (hW : net.IsNonnegWeights) :
    (epigraphEmbFeasible g l u net).Nonempty ↔
      ({p : (Fin n → ℝ) × ℝ | p.1 ∈ boxSet l u ∧ (∀ j, g p.1 p.2 j ≤ 0) ∧
        net.evalScalar Real.relu p.1 ≤ p.2}).Nonempty := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨(p.1, p.2.2), (epigraphEmbFeasible_proj_iff hW).mp ⟨p.2.1, hp⟩⟩
  · rintro ⟨⟨x, y⟩, hxy⟩
    obtain ⟨hState, hh⟩ := (epigraphEmbFeasible_proj_iff hW).mpr hxy
    exact ⟨(x, hState, y), hh⟩

private lemma epigraph_replace_le_sInf_eq {h : (Fin n → ℝ) → ℝ → ℝ}
    {g : (Fin n → ℝ) → ℝ → Fin m → ℝ} {l u : Fin n → ℝ} {net : Ficnn n 1 width}
    (hW : net.IsNonnegWeights) :
    ((fun p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h p.1 p.2.2) ''
        epigraphEmbFeasible g l u net) =
      ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
        {p | p.1 ∈ boxSet l u ∧ (∀ j, g p.1 p.2 j ≤ 0) ∧
          net.evalScalar Real.relu p.1 ≤ p.2}) := by
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, p.2.2), (epigraphEmbFeasible_proj_iff hW).mp ⟨p.2.1, hp⟩, rfl⟩
  · rintro ⟨⟨x, y⟩, hxy, rfl⟩
    obtain ⟨hState, hh⟩ := (epigraphEmbFeasible_proj_iff hW).mpr hxy
    exact ⟨(x, hState, y), hh, rfl⟩

private lemma epigraph_isMinOn_iff_replace_le {h : (Fin n → ℝ) → ℝ → ℝ}
    {g : (Fin n → ℝ) → ℝ → Fin m → ℝ} {l u : Fin n → ℝ} {net : Ficnn n 1 width}
    (hW : net.IsNonnegWeights) {x : Fin n → ℝ} {hState : Ficnn.HiddenState width} {y : ℝ} :
    IsMinOn (fun q : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h q.1 q.2.2)
        (epigraphEmbFeasible g l u net) (x, hState, y) ↔
      IsMinOn (fun q : (Fin n → ℝ) × ℝ ↦ h q.1 q.2)
        {p | p.1 ∈ boxSet l u ∧ (∀ j, g p.1 p.2 j ≤ 0) ∧
          net.evalScalar Real.relu p.1 ≤ p.2} (x, y) := by
  constructor
  · intro hmin ⟨x', y'⟩ hx'
    obtain ⟨h', hh'⟩ := (epigraphEmbFeasible_proj_iff hW).mpr hx'
    exact hmin hh'
  · intro hmin ⟨x', h', y'⟩ hq
    exact @hmin (x', y') ((epigraphEmbFeasible_proj_iff hW (x := x') (y := y')).mp ⟨h', hq⟩)

/-- Operational characterization of strict epigraph validity under `net.IsNonnegWeights`:
`IsEpigraphValid h g l u net` holds if and only if replacing `y = net.evalScalar Real.relu x` by
`net.evalScalar Real.relu x ≤ y` in `origFeasible` preserves feasibility (`Nonempty`), objective
lower-boundedness (`BddBelow`), and the optimal infimum (`sInf`), and enforces equality
`y = net.evalScalar Real.relu x` at every minimizer. -/
theorem isEpigraphValid_iff_replace_le {h : (Fin n → ℝ) → ℝ → ℝ}
    {g : (Fin n → ℝ) → ℝ → Fin m → ℝ} {l u : Fin n → ℝ} {net : Ficnn n 1 width}
    (hW : net.IsNonnegWeights) :
    IsEpigraphValid h g l u net ↔
      (({p : (Fin n → ℝ) × ℝ | p.1 ∈ boxSet l u ∧ (∀ j, g p.1 p.2 j ≤ 0) ∧
          net.evalScalar Real.relu p.1 ≤ p.2}).Nonempty ↔
        (origFeasible g l u (net.evalScalar Real.relu)).Nonempty) ∧
      (BddBelow ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
          {p | p.1 ∈ boxSet l u ∧ (∀ j, g p.1 p.2 j ≤ 0) ∧
            net.evalScalar Real.relu p.1 ≤ p.2}) ↔
        BddBelow ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
          origFeasible g l u (net.evalScalar Real.relu))) ∧
      sInf ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
          {p | p.1 ∈ boxSet l u ∧ (∀ j, g p.1 p.2 j ≤ 0) ∧
            net.evalScalar Real.relu p.1 ≤ p.2}) =
        sInf ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
          origFeasible g l u (net.evalScalar Real.relu)) ∧
      ∀ p ∈ {p : (Fin n → ℝ) × ℝ |
          p.1 ∈ boxSet l u ∧ (∀ j, g p.1 p.2 j ≤ 0) ∧ net.evalScalar Real.relu p.1 ≤ p.2},
        IsMinOn (fun q : (Fin n → ℝ) × ℝ ↦ h q.1 q.2)
          {q | q.1 ∈ boxSet l u ∧ (∀ j, g q.1 q.2 j ≤ 0) ∧
            net.evalScalar Real.relu q.1 ≤ q.2} p →
          p.2 = net.evalScalar Real.relu p.1 := by
  rw [isEpigraphValid_def, epigraph_replace_le_nonempty_iff hW, epigraph_replace_le_sInf_eq hW]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun hmin p hp hmin_p ↦ ?_, fun hmin p hp hmin_p ↦ ?_⟩))
  · obtain ⟨hState, hh⟩ := (epigraphEmbFeasible_proj_iff hW).mpr hp
    exact hmin (p.1, hState, p.2) hh ((epigraph_isMinOn_iff_replace_le hW).mpr hmin_p)
  · exact hmin (p.1, p.2.2) ((epigraphEmbFeasible_proj_iff hW).mp ⟨p.2.1, hp⟩)
      ((epigraph_isMinOn_iff_replace_le hW).mp hmin_p)

/-- Operational characterization of weak epigraph validity under `net.IsNonnegWeights`:
`IsEpigraphValidWeak h g l u net` holds if and only if replacing `y = net.evalScalar Real.relu x` by
`net.evalScalar Real.relu x ≤ y` preserves feasibility (`Nonempty`), objective lower-boundedness
(`BddBelow`), and the optimal infimum (`sInf`), and allows tightening every minimizer `(x, y)` to
`(x, net.evalScalar Real.relu x)` inside `origFeasible` while remaining optimal. -/
theorem isEpigraphValidWeak_iff_replace_le {h : (Fin n → ℝ) → ℝ → ℝ}
    {g : (Fin n → ℝ) → ℝ → Fin m → ℝ} {l u : Fin n → ℝ} {net : Ficnn n 1 width}
    (hW : net.IsNonnegWeights) :
    IsEpigraphValidWeak h g l u net ↔
      (({p : (Fin n → ℝ) × ℝ | p.1 ∈ boxSet l u ∧ (∀ j, g p.1 p.2 j ≤ 0) ∧
          net.evalScalar Real.relu p.1 ≤ p.2}).Nonempty ↔
        (origFeasible g l u (net.evalScalar Real.relu)).Nonempty) ∧
      (BddBelow ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
          {p | p.1 ∈ boxSet l u ∧ (∀ j, g p.1 p.2 j ≤ 0) ∧
            net.evalScalar Real.relu p.1 ≤ p.2}) ↔
        BddBelow ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
          origFeasible g l u (net.evalScalar Real.relu))) ∧
      sInf ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
          {p | p.1 ∈ boxSet l u ∧ (∀ j, g p.1 p.2 j ≤ 0) ∧
            net.evalScalar Real.relu p.1 ≤ p.2}) =
        sInf ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
          origFeasible g l u (net.evalScalar Real.relu)) ∧
      ∀ p ∈ {p : (Fin n → ℝ) × ℝ |
          p.1 ∈ boxSet l u ∧ (∀ j, g p.1 p.2 j ≤ 0) ∧ net.evalScalar Real.relu p.1 ≤ p.2},
        IsMinOn (fun q : (Fin n → ℝ) × ℝ ↦ h q.1 q.2)
          {q | q.1 ∈ boxSet l u ∧ (∀ j, g q.1 q.2 j ≤ 0) ∧
            net.evalScalar Real.relu q.1 ≤ q.2} p →
          (p.1, net.evalScalar Real.relu p.1) ∈ origFeasible g l u (net.evalScalar Real.relu) ∧
          IsMinOn (fun q : (Fin n → ℝ) × ℝ ↦ h q.1 q.2)
            {q | q.1 ∈ boxSet l u ∧ (∀ j, g q.1 q.2 j ≤ 0) ∧
              net.evalScalar Real.relu q.1 ≤ q.2}
            (p.1, net.evalScalar Real.relu p.1) := by
  rw [isEpigraphValidWeak_def, epigraph_replace_le_nonempty_iff hW,
    epigraph_replace_le_sInf_eq hW]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun hmin p hp hmin_p ↦ ?_, fun hmin p hp hmin_p ↦ ?_⟩))
  · obtain ⟨hState, hh⟩ := (epigraphEmbFeasible_proj_iff hW).mpr hp
    obtain ⟨hmem_fwd, hmin_fwd⟩ :=
      hmin (p.1, hState, p.2) hh ((epigraph_isMinOn_iff_replace_le hW).mpr hmin_p)
    have hproj := (epigraphEmbFeasible_proj_iff hW).mp ⟨net.evalHidden Real.relu p.1, hmem_fwd⟩
    exact ⟨mem_origFeasible_iff.mpr ⟨hproj.1, hproj.2.1, rfl⟩,
      (epigraph_isMinOn_iff_replace_le hW).mp hmin_fwd⟩
  · obtain ⟨hmem_orig, hmin_orig⟩ := hmin (p.1, p.2.2)
      ((epigraphEmbFeasible_proj_iff hW).mp ⟨p.2.1, hp⟩)
      ((epigraph_isMinOn_iff_replace_le hW).mp hmin_p)
    exact ⟨mem_epigraphEmbFeasible_evalHidden_iff.mpr hmem_orig,
      (epigraph_isMinOn_iff_replace_le hW).mpr hmin_orig⟩

/-- Under strict validity `IsEpigraphValid h g l u net`, any minimizer `(x*, h*, y*)` of the
epigraph embedding satisfies `y* = net.evalScalar Real.relu x*`, projects to a minimizer `(x*, y*)`
of the original problem, and admits exact hidden activations `net.IsExactReluHidden`. -/
theorem orig_isMinOn_of_epigraph_isMinOn {h : (Fin n → ℝ) → ℝ → ℝ}
    {g : (Fin n → ℝ) → ℝ → Fin m → ℝ} {l u : Fin n → ℝ} {net : Ficnn n 1 width}
    (hv : IsEpigraphValid h g l u net)
    {p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ}
    (hp : p ∈ epigraphEmbFeasible g l u net)
    (hmin : IsMinOn (fun q : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h q.1 q.2.2)
      (epigraphEmbFeasible g l u net) p) :
    p.2.2 = net.evalScalar Real.relu p.1 ∧
    (p.1, p.2.2) ∈ origFeasible g l u (net.evalScalar Real.relu) ∧
    IsMinOn (fun q : (Fin n → ℝ) × ℝ ↦ h q.1 q.2)
      (origFeasible g l u (net.evalScalar Real.relu)) (p.1, p.2.2) ∧
    net.IsExactReluHidden p.1 (net.evalHidden Real.relu p.1) := by
  rw [isEpigraphValid_def] at hv
  have hy_eq : p.2.2 = net.evalScalar Real.relu p.1 := hv.2.2.2 p hp hmin
  have horig : (p.1, p.2.2) ∈ origFeasible g l u (net.evalScalar Real.relu) := by
    rw [mem_origFeasible_iff]
    rw [mem_epigraphEmbFeasible_iff] at hp
    exact ⟨hp.1, hp.2.1, hy_eq⟩
  refine ⟨hy_eq, horig, fun q hq ↦ ?_, net.isExactReluHidden_evalHidden p.1⟩
  obtain ⟨hState, hh⟩ := origFeasible_subset_epigraphEmbFeasible_proj g l u net hq
  exact hmin hh

/-- Under weak validity `IsEpigraphValidWeak h g l u net`, tightening any minimizer `(x*, h*, y*)`
of the epigraph embedding yields an exact feasible minimizer `(x*, net.evalScalar Real.relu x*)` of
the original problem with the same objective value and `net.IsExactReluHidden`. -/
theorem orig_isMinOn_of_epigraph_isMinOn_weak {h : (Fin n → ℝ) → ℝ → ℝ}
    {g : (Fin n → ℝ) → ℝ → Fin m → ℝ} {l u : Fin n → ℝ} {net : Ficnn n 1 width}
    (hv : IsEpigraphValidWeak h g l u net)
    {p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ}
    (hp : p ∈ epigraphEmbFeasible g l u net)
    (hmin : IsMinOn (fun q : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h q.1 q.2.2)
      (epigraphEmbFeasible g l u net) p) :
    (p.1, net.evalScalar Real.relu p.1) ∈ origFeasible g l u (net.evalScalar Real.relu) ∧
    IsMinOn (fun q : (Fin n → ℝ) × ℝ ↦ h q.1 q.2)
      (origFeasible g l u (net.evalScalar Real.relu)) (p.1, net.evalScalar Real.relu p.1) ∧
    h p.1 (net.evalScalar Real.relu p.1) = h p.1 p.2.2 ∧
    net.IsExactReluHidden p.1 (net.evalHidden Real.relu p.1) := by
  rw [isEpigraphValidWeak_def] at hv
  obtain ⟨hmem_fwd, hmin_fwd⟩ := hv.2.2.2 p hp hmin
  have hmem_orig : (p.1, net.evalScalar Real.relu p.1) ∈
      origFeasible g l u (net.evalScalar Real.relu) := by
    rw [mem_origFeasible_iff]
    rw [mem_epigraphEmbFeasible_iff] at hmem_fwd
    exact ⟨hmem_fwd.1, hmem_fwd.2.1, rfl⟩
  have hobj_eq : h p.1 (net.evalScalar Real.relu p.1) = h p.1 p.2.2 :=
    le_antisymm (hmin_fwd hp) (hmin hmem_fwd)
  refine ⟨hmem_orig, fun q hq ↦ ?_, hobj_eq, net.isExactReluHidden_evalHidden p.1⟩
  obtain ⟨hState, hh⟩ := origFeasible_subset_epigraphEmbFeasible_proj g l u net hq
  exact hmin_fwd hh

end EpigraphValidityChar

/-! ### 3. Outer Feasibility and Strongest Continuous Relaxation Ordering -/

section StrongestRelaxationOrdering

variable {k n m : ℕ} {width : Fin (k + 1) → ℕ}

/-- Feasible set obtained by intersecting an `(x, y)`-relaxation set `C` with the outer
inequality constraints `∀ j, g x y j ≤ 0`. -/
def outerFeasible (C : Set ((Fin n → ℝ) × ℝ)) (g : (Fin n → ℝ) → ℝ → Fin m → ℝ) :
    Set ((Fin n → ℝ) × ℝ) :=
  {p ∈ C | ∀ j, g p.1 p.2 j ≤ 0}

theorem outerFeasible_def (C : Set ((Fin n → ℝ) × ℝ)) (g : (Fin n → ℝ) → ℝ → Fin m → ℝ) :
    outerFeasible C g = {p ∈ C | ∀ j, g p.1 p.2 j ≤ 0} :=
  rfl

@[simp, grind =]
theorem mem_outerFeasible_iff {C : Set ((Fin n → ℝ) × ℝ)} {g : (Fin n → ℝ) → ℝ → Fin m → ℝ}
    {p : (Fin n → ℝ) × ℝ} :
    p ∈ outerFeasible C g ↔ p ∈ C ∧ ∀ j, g p.1 p.2 j ≤ 0 :=
  Iff.rfl

/-- Monotonicity of `outerFeasible` with respect to inclusion of the inner `(x, y)`-relaxation. -/
theorem outerFeasible_mono {C₁ C₂ : Set ((Fin n → ℝ) × ℝ)} (hsub : C₁ ⊆ C₂)
    (g : (Fin n → ℝ) → ℝ → Fin m → ℝ) :
    outerFeasible C₁ g ⊆ outerFeasible C₂ g := fun _ hp ↦
  mem_outerFeasible_iff.mpr ⟨hsub (mem_outerFeasible_iff.mp hp).1,
    (mem_outerFeasible_iff.mp hp).2⟩

/-- Intersecting `graphOnBox f l u` with the outer constraints `g` equals `origFeasible g l u f`.
-/
theorem outerFeasible_graphOnBox_eq_origFeasible (f : (Fin n → ℝ) → ℝ)
    (g : (Fin n → ℝ) → ℝ → Fin m → ℝ) (l u : Fin n → ℝ) :
    outerFeasible (graphOnBox f l u) g = origFeasible g l u f := by
  ext ⟨x, y⟩
  simp only [mem_outerFeasible_iff, mem_graphOnBox_iff, mem_origFeasible_iff]
  tauto

/-- Under `net.IsNonnegWeights`, the graph of `net.evalScalar Real.relu` on `boxSet l u` is
contained in `projectedEnvelopeSet net l u`. -/
theorem graphOnBox_subset_projectedEnvelopeSet {net : Ficnn n 1 width}
    (hW : net.IsNonnegWeights) (l u : Fin n → ℝ) :
    graphOnBox (net.evalScalar Real.relu) l u ⊆ projectedEnvelopeSet net l u := by
  rw [projectedEnvelopeSet_eq_convexHull_graphOnBox hW l u]
  exact subset_convexHull ℝ _

/-- Under `net.IsNonnegWeights`, the original feasible set is contained in the outer-constrained
augmented epigraph-envelope relaxation `outerFeasible (projectedEnvelopeSet net l u) g`. -/
theorem origFeasible_subset_outerFeasible_envelope {net : Ficnn n 1 width}
    (hW : net.IsNonnegWeights) (g : (Fin n → ℝ) → ℝ → Fin m → ℝ) (l u : Fin n → ℝ) :
    origFeasible g l u (net.evalScalar Real.relu) ⊆
      outerFeasible (projectedEnvelopeSet net l u) g := by
  rw [← outerFeasible_graphOnBox_eq_origFeasible]
  exact outerFeasible_mono (graphOnBox_subset_projectedEnvelopeSet hW l u) g

/-- Under `net.IsNonnegWeights`, the projected augmented epigraph-envelope set is contained in the
epigraph of `net.evalScalar Real.relu` over `boxSet l u`. -/
theorem projectedEnvelopeSet_subset_epigraph {net : Ficnn n 1 width}
    (hW : net.IsNonnegWeights) (l u : Fin n → ℝ) :
    projectedEnvelopeSet net l u ⊆
      {p | p.1 ∈ boxSet l u ∧ net.evalScalar Real.relu p.1 ≤ p.2} := by
  rw [projectedEnvelopeSet_eq_sandwichGraphRegion hW l u]
  intro p hp
  obtain ⟨hx, hlow, _⟩ := mem_sandwichGraphRegion_iff.mp hp
  exact ⟨hx, hlow⟩

/-- **Strongest continuous relaxation objective ordering**: for any convex set `C` containing
`graphOnBox (net.evalScalar Real.relu) l u`, under `net.IsNonnegWeights`, feasibility of the
original problem, and boundedness below on `outerFeasible C g`, the optimal infima satisfy
`sInf (h '' outerFeasible C g) ≤ sInf (h '' outerFeasible (projectedEnvelopeSet net l u) g) ≤`
`sInf (h '' origFeasible g l u (net.evalScalar Real.relu))`. -/
theorem sInf_outerFeasible_convex_le_envelope_le_orig
    (h : (Fin n → ℝ) × ℝ → ℝ) (g : (Fin n → ℝ) → ℝ → Fin m → ℝ)
    {l u : Fin n → ℝ} {net : Ficnn n 1 width} (hW : net.IsNonnegWeights)
    {C : Set ((Fin n → ℝ) × ℝ)} (hC : Convex ℝ C)
    (hgraph : graphOnBox (net.evalScalar Real.relu) l u ⊆ C)
    (hne : (origFeasible g l u (net.evalScalar Real.relu)).Nonempty)
    (hbdd : BddBelow (h '' outerFeasible C g)) :
    sInf (h '' outerFeasible C g) ≤
        sInf (h '' outerFeasible (projectedEnvelopeSet net l u) g) ∧
      sInf (h '' outerFeasible (projectedEnvelopeSet net l u) g) ≤
        sInf (h '' origFeasible g l u (net.evalScalar Real.relu)) := by
  have hsub_env_C : outerFeasible (projectedEnvelopeSet net l u) g ⊆ outerFeasible C g :=
    outerFeasible_mono (projectedEnvelopeSet_subset_of_graphOnBox_subset hW hC hgraph) g
  have hsub_orig_env : origFeasible g l u (net.evalScalar Real.relu) ⊆
      outerFeasible (projectedEnvelopeSet net l u) g :=
    origFeasible_subset_outerFeasible_envelope hW g l u
  have hne_env : (h '' outerFeasible (projectedEnvelopeSet net l u) g).Nonempty :=
    (hne.mono hsub_orig_env).image h
  have hbdd_env : BddBelow (h '' outerFeasible (projectedEnvelopeSet net l u) g) :=
    hbdd.mono (Set.image_mono hsub_env_C)
  exact ⟨csInf_le_csInf hbdd hne_env (Set.image_mono hsub_env_C),
    csInf_le_csInf hbdd_env (hne.image h) (Set.image_mono hsub_orig_env)⟩

/-- Under `net.IsNonnegWeights`, feasibility of the original problem, and boundedness below of
the epigraph embedding objective, the infimum over the epigraph embedding is at most the infimum
over `outerFeasible (projectedEnvelopeSet net l u) g`, which is at most the original infimum. -/
theorem sInf_epigraph_le_sInf_outerFeasible_envelope_le_orig
    (h : (Fin n → ℝ) → ℝ → ℝ) (g : (Fin n → ℝ) → ℝ → Fin m → ℝ)
    {l u : Fin n → ℝ} {net : Ficnn n 1 width} (hW : net.IsNonnegWeights)
    (hne : (origFeasible g l u (net.evalScalar Real.relu)).Nonempty)
    (hbdd : BddBelow ((fun p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h p.1 p.2.2) ''
      epigraphEmbFeasible g l u net)) :
    sInf ((fun p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h p.1 p.2.2) ''
        epigraphEmbFeasible g l u net) ≤
      sInf ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
        outerFeasible (projectedEnvelopeSet net l u) g) ∧
    sInf ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
        outerFeasible (projectedEnvelopeSet net l u) g) ≤
      sInf ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
        origFeasible g l u (net.evalScalar Real.relu)) := by
  let epiProj : Set ((Fin n → ℝ) × ℝ) :=
    {p | p.1 ∈ boxSet l u ∧ net.evalScalar Real.relu p.1 ≤ p.2}
  have hsub_env_epi : outerFeasible (projectedEnvelopeSet net l u) g ⊆
      outerFeasible epiProj g :=
    outerFeasible_mono (projectedEnvelopeSet_subset_epigraph hW l u) g
  have hsub_orig_env : origFeasible g l u (net.evalScalar Real.relu) ⊆
      outerFeasible (projectedEnvelopeSet net l u) g :=
    origFeasible_subset_outerFeasible_envelope hW g l u
  have himg_eq : ((fun p : (Fin n → ℝ) × Ficnn.HiddenState width × ℝ ↦ h p.1 p.2.2) ''
        epigraphEmbFeasible g l u net) =
      ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) '' outerFeasible epiProj g) := by
    rw [epigraph_replace_le_sInf_eq hW]
    congr 1
    ext ⟨x, y⟩
    simp only [mem_outerFeasible_iff, Set.mem_ofPred_eq, epiProj]
    tauto
  have hne_env : ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
      outerFeasible (projectedEnvelopeSet net l u) g).Nonempty :=
    (hne.mono hsub_orig_env).image _
  have hbdd_outer : BddBelow ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) '' outerFeasible epiProj g) :=
    himg_eq ▸ hbdd
  have hbdd_env : BddBelow ((fun p : (Fin n → ℝ) × ℝ ↦ h p.1 p.2) ''
      outerFeasible (projectedEnvelopeSet net l u) g) :=
    hbdd_outer.mono (Set.image_mono hsub_env_epi)
  rw [himg_eq]
  exact ⟨csInf_le_csInf hbdd_outer hne_env (Set.image_mono hsub_env_epi),
    csInf_le_csInf hbdd_env (hne.image _) (Set.image_mono hsub_orig_env)⟩

end StrongestRelaxationOrdering

/-! ### 4. Non-Vacuity, Sharpness, and Erratum 1 Witnesses on `Fin 2` -/

section Witnesses

private def fin2Id2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 0

private def fin2OnesRow2 : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1

private def fin2SumReluNet : Ficnn (k := 0) 2 1 (fun _ ↦ 2) :=
  { firstSkip := fin2Id2, firstBias := 0,
    interWeight := fun l ↦ Fin.elim0 l, interSkip := fun l ↦ Fin.elim0 l,
    interBias := fun l ↦ Fin.elim0 l,
    outWeight := fin2OnesRow2, outSkip := 0, outBias := 0 }

private lemma fin2SumReluNet_isNonnegWeights : fin2SumReluNet.IsNonnegWeights := by
  rw [Ficnn.isNonnegWeights_iff]
  refine ⟨fun l ↦ Fin.elim0 l, fun i j ↦ ?_⟩
  simp [fin2SumReluNet, fin2OnesRow2]

private lemma fin2SumReluNet_evalScalar (x : Fin 2 → ℝ) :
    fin2SumReluNet.evalScalar Real.relu x = Real.relu (x 0) + Real.relu (x 1) := by
  rw [Ficnn.evalScalar_def, Ficnn.eval_apply, show Fin.last 0 = (0 : Fin 1) from rfl,
    Ficnn.evalHidden_zero]
  simp [fin2SumReluNet, fin2Id2, fin2OnesRow2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma zero_mem_unitBox2 : (0 : Fin 2 → ℝ) ∈ boxSet (0 : Fin 2 → ℝ) (fun _ ↦ 1) := by
  rw [mem_boxSet_iff]
  intro i
  simp

private lemma ones_mem_unitBox2 :
    (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ boxSet (0 : Fin 2 → ℝ) (fun _ ↦ 1) := by
  rw [mem_boxSet_iff]
  intro i
  simp

private lemma fin2SumReluNet_nonconst :
    ∃ x₁ ∈ boxSet (0 : Fin 2 → ℝ) (fun _ ↦ 1),
    ∃ x₂ ∈ boxSet (0 : Fin 2 → ℝ) (fun _ ↦ 1),
      fin2SumReluNet.evalScalar Real.relu x₁ ≠ fin2SumReluNet.evalScalar Real.relu x₂ := by
  refine ⟨0, zero_mem_unitBox2, fun _ ↦ 1, ones_mem_unitBox2, ?_⟩
  rw [fin2SumReluNet_evalScalar, fin2SumReluNet_evalScalar]
  norm_num [Real.relu_def]

/-- Positive non-vacuity witness on `[0, 1]²`: a genuine non-constant `Fin 2` ReLU `Ficnn` with
linear objective `h(x, y) = y` and zero outer constraint `g = 0` satisfies strict epigraph
validity `IsEpigraphValid`. -/
theorem exists_isEpigraphValid_fin2 :
    ∃ (net : Ficnn (k := 0) 2 1 (fun _ ↦ 2)) (l u : Fin 2 → ℝ)
      (h : (Fin 2 → ℝ) → ℝ → ℝ) (g : (Fin 2 → ℝ) → ℝ → Fin 1 → ℝ),
      net.IsNonnegWeights ∧
      (∀ i, l i = 0 ∧ u i = 1) ∧
      (∃ x₁ ∈ boxSet l u, ∃ x₂ ∈ boxSet l u,
        net.evalScalar Real.relu x₁ ≠ net.evalScalar Real.relu x₂) ∧
      IsEpigraphValid h g l u net := by
  refine ⟨fin2SumReluNet, 0, fun _ ↦ 1, fun _ y ↦ y, 0, fin2SumReluNet_isNonnegWeights,
    fun _ ↦ ⟨rfl, rfl⟩, fin2SumReluNet_nonconst, ?_⟩
  exact isEpigraphValid_of_strictMono fin2SumReluNet_isNonnegWeights
    (fun _ _ ↦ strictMono_id) (fun _ _ _ ↦ monotone_const)

/-- Sharpness witness for monotonicity under `IsEpigraphValid` vs `IsEpigraphValidWeak`: on
`[0, 1]²`, `net(x) = Real.relu (x 0) + Real.relu (x 1)` with `h(x, y) = x 0` and
`g(x, y) = -1` (both nondecreasing in `y`) satisfies `IsEpigraphValidWeak`, yet fails
`IsEpigraphValid` at the optimal slack point `(0, evalHidden 0, 1)` where `1 ≠ 0 = net(0)`. -/
theorem exists_isEpigraphValidWeak_not_isEpigraphValid_of_monotone_fin2 :
    ∃ (net : Ficnn (k := 0) 2 1 (fun _ ↦ 2)) (l u : Fin 2 → ℝ)
      (h : (Fin 2 → ℝ) → ℝ → ℝ) (g : (Fin 2 → ℝ) → ℝ → Fin 1 → ℝ),
      net.IsNonnegWeights ∧
      (∀ x, net.evalScalar Real.relu x = Real.relu (x 0) + Real.relu (x 1)) ∧
      (∃ x₁ ∈ boxSet l u, ∃ x₂ ∈ boxSet l u,
        net.evalScalar Real.relu x₁ ≠ net.evalScalar Real.relu x₂) ∧
      (∀ x ∈ boxSet l u, Monotone (h x)) ∧
      (∀ x ∈ boxSet l u, ∀ j, Monotone (fun y ↦ g x y j)) ∧
      IsEpigraphValidWeak h g l u net ∧
      ((0 : Fin 2 → ℝ), net.evalHidden Real.relu 0, (1 : ℝ)) ∈
        epigraphEmbFeasible g l u net ∧
      IsMinOn
        (fun q : (Fin 2 → ℝ) × Ficnn.HiddenState (k := 0) (fun _ ↦ 2) × ℝ ↦ h q.1 q.2.2)
        (epigraphEmbFeasible g l u net)
        ((0 : Fin 2 → ℝ), net.evalHidden Real.relu 0, (1 : ℝ)) ∧
      (1 : ℝ) ≠ net.evalScalar Real.relu 0 ∧
      ¬ IsEpigraphValid h g l u net := by
  let l : Fin 2 → ℝ := 0
  let u : Fin 2 → ℝ := fun _ ↦ 1
  let h : (Fin 2 → ℝ) → ℝ → ℝ := fun x _ ↦ x 0
  let g : (Fin 2 → ℝ) → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ -1
  let pOpt : (Fin 2 → ℝ) × Ficnn.HiddenState (k := 0) (fun _ ↦ 2) × ℝ :=
    (0, fin2SumReluNet.evalHidden Real.relu 0, 1)
  have hmem : pOpt ∈ epigraphEmbFeasible g l u fin2SumReluNet := by
    rw [mem_epigraphEmbFeasible_iff]
    refine ⟨zero_mem_unitBox2, fun _ ↦ by norm_num [g],
      fin2SumReluNet.isEpigraphHidden_evalHidden 0, ?_⟩
    rw [Ficnn.epigraphOutput_evalHidden, ← Ficnn.evalScalar_def, fin2SumReluNet_evalScalar]
    simp only [pOpt, Pi.zero_apply]
    norm_num [Real.relu_def]
  have hmin : IsMinOn (fun q ↦ h q.1 q.2.2) (epigraphEmbFeasible g l u fin2SumReluNet) pOpt := by
    intro q hq
    rw [mem_epigraphEmbFeasible_iff] at hq
    exact (mem_boxSet_iff.mp hq.1 0).1
  have hne : (1 : ℝ) ≠ fin2SumReluNet.evalScalar Real.relu 0 := by
    rw [fin2SumReluNet_evalScalar]
    norm_num [Real.relu_def]
  refine ⟨fin2SumReluNet, l, u, h, g, fin2SumReluNet_isNonnegWeights, fin2SumReluNet_evalScalar,
    fin2SumReluNet_nonconst, fun _ _ ↦ monotone_const, fun _ _ _ ↦ monotone_const,
    isEpigraphValidWeak_of_monotone fin2SumReluNet_isNonnegWeights
      (fun _ _ ↦ monotone_const) (fun _ _ _ ↦ monotone_const),
    hmem, hmin, hne, fun hv ↦ ?_⟩
  rw [isEpigraphValid_def] at hv
  exact hne (hv.2.2.2 pOpt hmem hmin)

/-- Invalidity witness with negative output objective `h(x, y) = -y` on `[0, 1]²`: the original
problem is bounded below and attains infimum `-2`, whereas the epigraph objective is unbounded below
(totalized `sInf = 0`), so `IsEpigraphValidWeak` and `IsEpigraphValid` both fail. -/
theorem exists_epigraph_invalid_negObj_fin2 :
    ∃ (net : Ficnn (k := 0) 2 1 (fun _ ↦ 2)) (l u : Fin 2 → ℝ)
      (h : (Fin 2 → ℝ) → ℝ → ℝ) (g : (Fin 2 → ℝ) → ℝ → Fin 1 → ℝ),
      net.IsNonnegWeights ∧
      ¬ BddBelow ((fun p : (Fin 2 → ℝ) × Ficnn.HiddenState (k := 0) (fun _ ↦ 2) × ℝ ↦
        h p.1 p.2.2) '' epigraphEmbFeasible g l u net) ∧
      BddBelow ((fun p : (Fin 2 → ℝ) × ℝ ↦ h p.1 p.2) ''
        origFeasible g l u (net.evalScalar Real.relu)) ∧
      sInf ((fun p : (Fin 2 → ℝ) × Ficnn.HiddenState (k := 0) (fun _ ↦ 2) × ℝ ↦
        h p.1 p.2.2) '' epigraphEmbFeasible g l u net) = 0 ∧
      sInf ((fun p : (Fin 2 → ℝ) × ℝ ↦ h p.1 p.2) ''
        origFeasible g l u (net.evalScalar Real.relu)) = -2 ∧
      ¬ IsEpigraphValidWeak h g l u net ∧
      ¬ IsEpigraphValid h g l u net := by
  let l : Fin 2 → ℝ := 0
  let u : Fin 2 → ℝ := fun _ ↦ 1
  let h : (Fin 2 → ℝ) → ℝ → ℝ := fun _ y ↦ -y
  let g : (Fin 2 → ℝ) → ℝ → Fin 1 → ℝ := 0
  have hnot_bdd : ¬ BddBelow ((fun p ↦ h p.1 p.2.2) ''
      epigraphEmbFeasible g l u fin2SumReluNet) := by
    rintro ⟨M, hM⟩
    let y : ℝ := max 0 (1 - M)
    have hmem : ((0 : Fin 2 → ℝ), fin2SumReluNet.evalHidden Real.relu 0, y) ∈
        epigraphEmbFeasible g l u fin2SumReluNet := by
      rw [mem_epigraphEmbFeasible_iff]
      refine ⟨zero_mem_unitBox2, fun _ ↦ le_rfl,
        fin2SumReluNet.isEpigraphHidden_evalHidden 0, ?_⟩
      rw [Ficnn.epigraphOutput_evalHidden, ← Ficnn.evalScalar_def, fin2SumReluNet_evalScalar]
      simp [Real.relu_def, y]
    have hle := hM ⟨_, hmem, rfl⟩
    dsimp only [h] at hle
    linarith [le_max_right (0 : ℝ) (1 - M)]
  have hsInf_epi : sInf ((fun p ↦ h p.1 p.2.2) ''
      epigraphEmbFeasible g l u fin2SumReluNet) = 0 :=
    Real.sInf_of_not_bddBelow hnot_bdd
  have hleast_orig : IsLeast ((fun p : (Fin 2 → ℝ) × ℝ ↦ h p.1 p.2) ''
      origFeasible g l u (fin2SumReluNet.evalScalar Real.relu)) (-2) := by
    refine ⟨⟨(fun _ ↦ 1, 2), ?_, ?_⟩, ?_⟩
    · rw [mem_origFeasible_iff]
      refine ⟨ones_mem_unitBox2, fun _ ↦ le_rfl, ?_⟩
      rw [fin2SumReluNet_evalScalar]
      norm_num [Real.relu_def]
    · simp [h]
    · rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
      rw [mem_origFeasible_iff] at hxy
      rcases hxy with ⟨hx, _, hy⟩
      dsimp only at hx hy
      subst hy
      have hx0 := mem_boxSet_iff.mp hx 0
      have hx1 := mem_boxSet_iff.mp hx 1
      rw [fin2SumReluNet_evalScalar, Real.relu_of_nonneg hx0.1, Real.relu_of_nonneg hx1.1]
      dsimp only [h, u] at *
      linarith [hx0.2, hx1.2]
  have hbdd_orig : BddBelow ((fun p : (Fin 2 → ℝ) × ℝ ↦ h p.1 p.2) ''
      origFeasible g l u (fin2SumReluNet.evalScalar Real.relu)) :=
    hleast_orig.bddBelow
  have hsInf_orig : sInf ((fun p : (Fin 2 → ℝ) × ℝ ↦ h p.1 p.2) ''
      origFeasible g l u (fin2SumReluNet.evalScalar Real.relu)) = -2 :=
    hleast_orig.csInf_eq
  have hnot_weak : ¬ IsEpigraphValidWeak h g l u fin2SumReluNet := by
    intro hw
    rw [isEpigraphValidWeak_def] at hw
    exact hnot_bdd (hw.2.1.mpr hbdd_orig)
  exact ⟨fin2SumReluNet, l, u, h, g, fin2SumReluNet_isNonnegWeights, hnot_bdd, hbdd_orig,
    hsInf_epi, hsInf_orig, hnot_weak, fun hv ↦ hnot_weak hv.to_weak⟩

/-- Invalidity witness with lower-bound constraint `g(x, y) = 1 - y` (`y ≥ 1`) and
`h(x, y) = x 0 + x 1` on `[0, 1]²`: the epigraph infimum `0` strictly underestimates the original
infimum `1` (failing `IsEpigraphValidWeak`), and the Big-$M$ LP relaxation admits a strictly
fractional witness `z = 1 / 2` with objective `0 < 1` strictly below the exact ICNN-MIP minimum. -/
theorem exists_epigraph_invalid_lowerBound_fin2 :
    ∃ (net : Ficnn (k := 0) 2 1 (fun _ ↦ 2)) (l u : Fin 2 → ℝ)
      (h : (Fin 2 → ℝ) → ℝ → ℝ) (g : (Fin 2 → ℝ) → ℝ → Fin 1 → ℝ)
      (lBound uBound : (i : Fin 1) → Fin 2 → ℝ)
      (xLp : Fin 2 → ℝ) (hLp sLp zLp : Ficnn.HiddenState (k := 0) (fun _ ↦ 2)) (yLp : ℝ),
      net.IsNonnegWeights ∧
      sInf ((fun p : (Fin 2 → ℝ) × Ficnn.HiddenState (k := 0) (fun _ ↦ 2) × ℝ ↦ h p.1 p.2.2) ''
        epigraphEmbFeasible g l u net) = 0 ∧
      sInf ((fun p : (Fin 2 → ℝ) × ℝ ↦ h p.1 p.2) ''
        origFeasible g l u (net.evalScalar Real.relu)) = 1 ∧
      ¬ IsEpigraphValidWeak h g l u net ∧
      (∀ x' ∈ boxSet l u, net.PreActInBounds x' lBound uBound) ∧
      net.IsLpRelaxFeasible l u lBound uBound xLp hLp sLp zLp yLp ∧
      (∀ j, g xLp yLp j ≤ 0) ∧
      (∀ i j, 0 < zLp i j ∧ zLp i j < 1) ∧
      yLp ≠ net.evalScalar Real.relu xLp ∧
      sInf ((fun p : (Fin 2 → ℝ) × ℝ ↦ h p.1 p.2) ''
        {p | (∃ h' s' z', net.IsLpRelaxFeasible l u lBound uBound p.1 h' s' z' p.2) ∧
          ∀ j, g p.1 p.2 j ≤ 0}) = 0 ∧
      sInf ((fun p : (Fin 2 → ℝ) × ℝ ↦ h p.1 p.2) ''
        {p | (∃ h' s' z', net.IsLpRelaxFeasible l u lBound uBound p.1 h' s' z' p.2) ∧
          ∀ j, g p.1 p.2 j ≤ 0}) <
        sInf ((fun p : (Fin 2 → ℝ) × ℝ ↦ h p.1 p.2) ''
          {p | (∃ h' s' z', net.IsMipFeasible l u lBound uBound p.1 h' s' z' p.2) ∧
            ∀ j, g p.1 p.2 j ≤ 0}) := by
  let l : Fin 2 → ℝ := 0
  let u : Fin 2 → ℝ := fun _ ↦ 1
  let h : (Fin 2 → ℝ) → ℝ → ℝ := fun x _ ↦ x 0 + x 1
  let g : (Fin 2 → ℝ) → ℝ → Fin 1 → ℝ := fun _ y _ ↦ 1 - y
  let lBound : (i : Fin 1) → Fin 2 → ℝ := fun _ _ ↦ -1
  let uBound : (i : Fin 1) → Fin 2 → ℝ := fun _ _ ↦ 1
  let xLp : Fin 2 → ℝ := 0
  let hLp : Ficnn.HiddenState (k := 0) (fun _ ↦ 2) := fun _ _ ↦ 1 / 2
  let sLp : Ficnn.HiddenState (k := 0) (fun _ ↦ 2) := fun _ _ ↦ 1 / 2
  let zLp : Ficnn.HiddenState (k := 0) (fun _ ↦ 2) := fun _ _ ↦ 1 / 2
  let yLp : ℝ := 1
  have hleast_epi : IsLeast ((fun p ↦ h p.1 p.2.2) ''
      epigraphEmbFeasible g l u fin2SumReluNet) 0 := by
    refine ⟨⟨(0, fin2SumReluNet.evalHidden Real.relu 0, 1), ?_, ?_⟩, ?_⟩
    · rw [mem_epigraphEmbFeasible_iff]
      refine ⟨zero_mem_unitBox2, fun _ ↦ by norm_num [g],
        fin2SumReluNet.isEpigraphHidden_evalHidden 0, ?_⟩
      rw [Ficnn.epigraphOutput_evalHidden, ← Ficnn.evalScalar_def, fin2SumReluNet_evalScalar]
      norm_num [Real.relu_def]
    · simp [h]
    · rintro _ ⟨q, hq, rfl⟩
      rw [mem_epigraphEmbFeasible_iff] at hq
      have hx0 := (mem_boxSet_iff.mp hq.1 0).1
      have hx1 := (mem_boxSet_iff.mp hq.1 1).1
      simp only [h, l, Pi.zero_apply] at *
      linarith
  have hleast_orig : IsLeast ((fun p : (Fin 2 → ℝ) × ℝ ↦ h p.1 p.2) ''
      origFeasible g l u (fin2SumReluNet.evalScalar Real.relu)) 1 := by
    let x₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    have hx₁ : x₁ ∈ boxSet l u := by
      rw [mem_boxSet_iff]
      intro i
      fin_cases i <;> simp [x₁, l, u]
    refine ⟨⟨(x₁, 1), ?_, ?_⟩, ?_⟩
    · rw [mem_origFeasible_iff]
      refine ⟨hx₁, fun _ ↦ by norm_num [g], ?_⟩
      rw [fin2SumReluNet_evalScalar]
      simp [x₁, Real.relu_def]
    · simp [h, x₁]
    · rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
      rw [mem_origFeasible_iff] at hxy
      rcases hxy with ⟨hx, hg, hy⟩
      dsimp only at hx hg hy
      subst hy
      have hx0 := (mem_boxSet_iff.mp hx 0).1
      have hx1 := (mem_boxSet_iff.mp hx 1).1
      have hg0 := hg 0
      dsimp only [g, l] at hg0 hx0 hx1
      rw [fin2SumReluNet_evalScalar, Real.relu_of_nonneg hx0, Real.relu_of_nonneg hx1] at hg0
      dsimp only [h]
      linarith
  have hBnd : ∀ x' ∈ boxSet l u, fin2SumReluNet.PreActInBounds x' lBound uBound := by
    intro x' hx'
    rw [Ficnn.preActInBounds_iff]
    intro i j
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [Ficnn.preAct_zero]
    have hx0 := mem_boxSet_iff.mp hx' 0
    have hx1 := mem_boxSet_iff.mp hx' 1
    simp only [l, u, Pi.zero_apply] at hx0 hx1
    fin_cases j
    · simp only [fin2SumReluNet, fin2Id2, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.add_apply, Pi.zero_apply, Fin.sum_univ_two, Fin.isValue, lBound, uBound]
      norm_num
      exact ⟨by linarith [hx0.1], hx0.2⟩
    · simp only [fin2SumReluNet, fin2Id2, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.add_apply, Pi.zero_apply, Fin.sum_univ_two, Fin.isValue, lBound, uBound]
      norm_num
      exact ⟨by linarith [hx1.1], hx1.2⟩
  have hfeas_lp : fin2SumReluNet.IsLpRelaxFeasible l u lBound uBound xLp hLp sLp zLp yLp := by
    rw [Ficnn.isLpRelaxFeasible_iff]
    refine ⟨zero_mem_unitBox2, fun i ↦ ?_, fun l' ↦ Fin.elim0 l', ?_⟩
    · rw [isReluBigMLpNeuron_iff]
      fin_cases i <;>
        simp [fin2SumReluNet, fin2Id2, lBound, uBound, xLp, hLp, sLp, zLp] <;> norm_num
    · rw [Ficnn.epigraphOutput_apply, show Fin.last 0 = (0 : Fin 1) from rfl]
      simp [fin2SumReluNet, fin2OnesRow2, hLp, xLp, yLp, Matrix.mulVec, dotProduct]
  have hleast_lp : IsLeast ((fun p : (Fin 2 → ℝ) × ℝ ↦ h p.1 p.2) ''
      {p | (∃ h' s' z', fin2SumReluNet.IsLpRelaxFeasible l u lBound uBound p.1 h' s' z' p.2) ∧
        ∀ j, g p.1 p.2 j ≤ 0}) 0 := by
    refine ⟨⟨(xLp, yLp), ⟨⟨hLp, sLp, zLp, hfeas_lp⟩, fun _ ↦ by norm_num [g, yLp]⟩,
      by simp [h, xLp]⟩, ?_⟩
    rintro _ ⟨⟨x, y⟩, ⟨⟨h', s', z', hfx⟩, _⟩, rfl⟩
    have hx := (fin2SumReluNet.isLpRelaxFeasible_to_isEpigraphHidden hfx).1
    have hx0 := (mem_boxSet_iff.mp hx 0).1
    have hx1 := (mem_boxSet_iff.mp hx 1).1
    simp only [h, l, Pi.zero_apply] at *
    linarith
  have hmip_eq :
      {p : (Fin 2 → ℝ) × ℝ |
          (∃ h' s' z', fin2SumReluNet.IsMipFeasible l u lBound uBound p.1 h' s' z' p.2) ∧
            ∀ j, g p.1 p.2 j ≤ 0} =
        origFeasible g l u (fin2SumReluNet.evalScalar Real.relu) := by
    ext ⟨x, y⟩
    rw [mem_origFeasible_iff]
    constructor
    · rintro ⟨⟨h', s', z', hmip⟩, hg⟩
      have hx : x ∈ boxSet l u := by
        rw [Ficnn.isMipFeasible_iff] at hmip
        exact hmip.1
      exact ⟨hx, hg, fin2SumReluNet.evalScalar_eq_of_isMipFeasible hmip⟩
    · rintro ⟨hx, hg, hy⟩
      obtain ⟨s', z', hmip⟩ := fin2SumReluNet.exists_isMipFeasible_of_preActInBounds hx (hBnd x hx)
      exact ⟨⟨fin2SumReluNet.evalHidden Real.relu x, s', z', hy ▸ hmip⟩, hg⟩
  have hnot_weak : ¬ IsEpigraphValidWeak h g l u fin2SumReluNet := by
    intro hw
    rw [isEpigraphValidWeak_def] at hw
    have hsInf := hw.2.2.1
    rw [hleast_epi.csInf_eq, hleast_orig.csInf_eq] at hsInf
    norm_num at hsInf
  refine ⟨fin2SumReluNet, l, u, h, g, lBound, uBound, xLp, hLp, sLp, zLp, yLp,
    fin2SumReluNet_isNonnegWeights, hleast_epi.csInf_eq, hleast_orig.csInf_eq, hnot_weak,
    hBnd, hfeas_lp, fun _ ↦ by norm_num [g, yLp], fun _ _ ↦ by norm_num [zLp], ?_,
    hleast_lp.csInf_eq, ?_⟩
  · rw [fin2SumReluNet_evalScalar]
    norm_num [xLp, yLp, Real.relu_def]
  · rw [hmip_eq, hleast_lp.csInf_eq, hleast_orig.csInf_eq]
    norm_num

private def fin2OnesRow12 : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1

private def fin2One11 : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

private def fin2OffsetReluNet : Ficnn (k := 0) 2 1 (fun _ ↦ 1) :=
  { firstSkip := fin2OnesRow12, firstBias := fun _ ↦ -1,
    interWeight := fun l ↦ Fin.elim0 l, interSkip := fun l ↦ Fin.elim0 l,
    interBias := fun l ↦ Fin.elim0 l,
    outWeight := fin2One11, outSkip := 0, outBias := 0 }

private lemma fin2OffsetReluNet_isNonnegWeights : fin2OffsetReluNet.IsNonnegWeights := by
  rw [Ficnn.isNonnegWeights_iff]
  refine ⟨fun l ↦ Fin.elim0 l, fun i j ↦ ?_⟩
  simp [fin2OffsetReluNet, fin2One11]

private lemma fin2OffsetReluNet_evalScalar (x : Fin 2 → ℝ) :
    fin2OffsetReluNet.evalScalar Real.relu x = Real.relu (x 0 + x 1 - 1) := by
  rw [Ficnn.evalScalar_def, Ficnn.eval_apply, show Fin.last 0 = (0 : Fin 1) from rfl,
    Ficnn.evalHidden_zero]
  simp only [fin2OffsetReluNet, fin2OnesRow12, fin2One11, Matrix.mulVec, dotProduct,
    Matrix.of_apply, Pi.add_apply, Pi.zero_apply, Matrix.zero_apply, Fin.sum_univ_one,
    Fin.sum_univ_two, Fin.isValue, one_mul, add_zero]
  ring_nf

private lemma sum_fin2_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ b : Fin 2 → Bool, f b =
      f (fun _ ↦ true) + f (fun i ↦ decide (i = 0)) +
        f (fun i ↦ decide (i = 1)) + f (fun _ ↦ false) := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p i ↦ if i = 0 then p.1 else p.2
      invFun := fun b ↦ (b 0, b 1)
      left_inv := fun ⟨a, c⟩ ↦ rfl
      right_inv := fun b ↦ funext fun i ↦ by fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have h1 : e (true, true) = fun _ ↦ true := funext fun i ↦ by fin_cases i <;> rfl
  have h2 : e (true, false) = fun i ↦ decide (i = 0) := funext fun i ↦ by fin_cases i <;> rfl
  have h3 : e (false, true) = fun i ↦ decide (i = 1) := funext fun i ↦ by fin_cases i <;> rfl
  have h4 : e (false, false) = fun _ ↦ false := funext fun i ↦ by fin_cases i <;> rfl
  rw [h1, h2, h3, h4]
  ring

/-- Strict sandwich separation on `[0, 1]²`: for `net(x) = Real.relu (x 0 + x 1 - 1)`, the
graph of `net`, `projectedEnvelopeSet net l u`, and the epigraph of `net` are strictly separated:
`((1/2, 1/2), 1/4)` lies in `projectedEnvelopeSet` but outside `graphOnBox`, while
`((1/2, 1/2), 2)` lies in the epigraph (and epigraph embedding projection) but outside
`projectedEnvelopeSet`. -/
theorem exists_strict_sandwich_separation_fin2 :
    ∃ (net : Ficnn (k := 0) 2 1 (fun _ ↦ 1)) (l u : Fin 2 → ℝ) (p₁ p₂ : (Fin 2 → ℝ) × ℝ),
      net.IsNonnegWeights ∧
      p₁ ∈ projectedEnvelopeSet net l u ∧
      p₁ ∉ graphOnBox (net.evalScalar Real.relu) l u ∧
      p₂ ∈ {p | p.1 ∈ boxSet l u ∧ net.evalScalar Real.relu p.1 ≤ p.2} ∧
      p₂ ∉ projectedEnvelopeSet net l u ∧
      graphOnBox (net.evalScalar Real.relu) l u ⊂ projectedEnvelopeSet net l u ∧
      projectedEnvelopeSet net l u ⊂
        {p | p.1 ∈ boxSet l u ∧ net.evalScalar Real.relu p.1 ≤ p.2} ∧
      projectedEnvelopeSet net l u ⊂
        {p | ∃ h, (p.1, h, p.2) ∈
          epigraphEmbFeasible (0 : (Fin 2 → ℝ) → ℝ → Fin 1 → ℝ) l u net} := by
  let l : Fin 2 → ℝ := 0
  let u : Fin 2 → ℝ := fun _ ↦ 1
  let xMid : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let p₁ : (Fin 2 → ℝ) × ℝ := (xMid, 1 / 4)
  let p₂ : (Fin 2 → ℝ) × ℝ := (xMid, 2)
  have hxMid : xMid ∈ boxSet l u := by
    rw [mem_boxSet_iff]
    intro i
    norm_num [xMid, l, u]
  have hmid_val : fin2OffsetReluNet.evalScalar Real.relu xMid = 0 := by
    rw [fin2OffsetReluNet_evalScalar]
    norm_num [xMid, Real.relu_def]
  let α : (Fin 2 → Bool) → ℝ := fun b ↦ if b 0 = b 1 then 1 / 2 else 0
  have hα_mem : α ∈ concaveEnvAlpha l u xMid := by
    rw [mem_concaveEnvAlpha_iff]
    refine ⟨fun b ↦ by dsimp only [α]; split_ifs <;> norm_num, ?_, ?_⟩
    · rw [sum_fin2_bool]
      simp [α]
      norm_num
    · funext i
      rw [Finset.sum_apply, sum_fin2_bool]
      fin_cases i <;> simp [α, boxVertex_apply, l, u, xMid]
  have hα_val : 1 / 4 ≤ concaveEnvVal l u (fin2OffsetReluNet.evalScalar Real.relu) α := by
    rw [concaveEnvVal_def, sum_fin2_bool]
    simp [α, fin2OffsetReluNet_evalScalar, boxVertex_apply, l, u, Real.relu_def]
    norm_num
  have hp₁_mem : p₁ ∈ projectedEnvelopeSet fin2OffsetReluNet l u := by
    rw [projectedEnvelopeSet_eq_sandwichGraphRegion fin2OffsetReluNet_isNonnegWeights l u,
      mem_sandwichGraphRegion_iff]
    refine ⟨hxMid, ?_, ?_⟩
    · rw [hmid_val]; norm_num [p₁]
    · exact (exists_concaveEnvAlpha_le_iff_le_concaveEnvLp hxMid).mp ⟨α, hα_mem, hα_val⟩
  have hp₁_not : p₁ ∉ graphOnBox (fin2OffsetReluNet.evalScalar Real.relu) l u := by
    rw [mem_graphOnBox_iff]
    rintro ⟨_, heq⟩
    dsimp only [p₁] at heq
    rw [hmid_val] at heq
    norm_num at heq
  have hp₂_mem :
      p₂ ∈ {p | p.1 ∈ boxSet l u ∧ fin2OffsetReluNet.evalScalar Real.relu p.1 ≤ p.2} := by
    refine ⟨hxMid, ?_⟩
    rw [hmid_val]
    norm_num [p₂]
  have hp₂_not : p₂ ∉ projectedEnvelopeSet fin2OffsetReluNet l u := by
    intro hmem
    rw [projectedEnvelopeSet_eq_sandwichGraphRegion fin2OffsetReluNet_isNonnegWeights l u,
      mem_sandwichGraphRegion_iff] at hmem
    obtain ⟨β, hβ_mem, hβ_val⟩ :=
      (exists_concaveEnvAlpha_le_iff_le_concaveEnvLp hxMid).mpr hmem.2.2
    obtain ⟨hβ0, hβ1, _⟩ := mem_concaveEnvAlpha_iff.mp hβ_mem
    have hvert_le : ∀ b : Fin 2 → Bool,
        fin2OffsetReluNet.evalScalar Real.relu (boxVertex l u b) ≤ 1 := fun b ↦ by
      rw [fin2OffsetReluNet_evalScalar]
      have hbox := boxVertex_mem_boxSet (l := l) (u := u) (fun _ ↦ by norm_num [l, u]) b
      have hb0 := (mem_boxSet_iff.mp hbox 0).2
      have hb1 := (mem_boxSet_iff.mp hbox 1).2
      dsimp only [u] at hb0 hb1
      have hle : boxVertex l u b 0 + boxVertex l u b 1 - 1 ≤ 1 := by linarith
      exact (Real.relu_mono hle).trans_eq (by norm_num [Real.relu_def])
    have hsum_le : concaveEnvVal l u (fin2OffsetReluNet.evalScalar Real.relu) β ≤ 1 := by
      rw [concaveEnvVal_def]
      calc
        ∑ b : Fin 2 → Bool, β b * fin2OffsetReluNet.evalScalar Real.relu (boxVertex l u b)
            ≤ ∑ b : Fin 2 → Bool, β b * 1 :=
              Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hvert_le b) (hβ0 b)
        _ = 1 := by simp [hβ1]
    dsimp only [p₂] at hβ_val
    linarith
  have hsub1 : graphOnBox (fin2OffsetReluNet.evalScalar Real.relu) l u ⊂
      projectedEnvelopeSet fin2OffsetReluNet l u :=
    ⟨graphOnBox_subset_projectedEnvelopeSet fin2OffsetReluNet_isNonnegWeights l u,
      fun h ↦ hp₁_not (h hp₁_mem)⟩
  have hsub2 : projectedEnvelopeSet fin2OffsetReluNet l u ⊂
      {p | p.1 ∈ boxSet l u ∧ fin2OffsetReluNet.evalScalar Real.relu p.1 ≤ p.2} :=
    ⟨projectedEnvelopeSet_subset_epigraph fin2OffsetReluNet_isNonnegWeights l u,
      fun h ↦ hp₂_not (h hp₂_mem)⟩
  have hepi_eq :
      {p : (Fin 2 → ℝ) × ℝ | ∃ h, (p.1, h, p.2) ∈
          epigraphEmbFeasible (0 : (Fin 2 → ℝ) → ℝ → Fin 1 → ℝ) l u fin2OffsetReluNet} =
        {p : (Fin 2 → ℝ) × ℝ |
          p.1 ∈ boxSet l u ∧ fin2OffsetReluNet.evalScalar Real.relu p.1 ≤ p.2} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq]
    rw [epigraphEmbFeasible_proj_iff fin2OffsetReluNet_isNonnegWeights]
    simp
  refine ⟨fin2OffsetReluNet, l, u, p₁, p₂, fin2OffsetReluNet_isNonnegWeights, hp₁_mem, hp₁_not,
    hp₂_mem, hp₂_not, hsub1, hsub2, ?_⟩
  rwa [hepi_eq]

end Witnesses

end Optimization
