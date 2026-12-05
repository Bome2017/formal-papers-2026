module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cotrina, Raúl Fierro, Rubén López,
   "Sequential Stability of the Value Function and the Solution Mapping in Berge's Maximum
   Theorem via Variational Convergence", arXiv:2608.25789, https://arxiv.org/abs/2608.25789.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_25789/README.md.
-/

public import Papers.arxiv_2608_25789.VariationalDefs
public import TauCeti.Topology.Semicontinuity.GammaConvergence

/-!
# Hypo- and Epi-Limits and Continuous Convergence of Functions

Pointwise and sequential characterizations of hypo- and epi-limits, continuous convergence of
extended-real functions, semicontinuity/continuity of limits, subsequential characterizations, and
equivalences with `TauCeti`'s Γ-limits and Γ-convergence on first-countable spaces.

## Main declarations

- `Papers.arxiv_2608_25789.hLiminf`, `Papers.arxiv_2608_25789.hLimsup`,
  `Papers.arxiv_2608_25789.eLiminf`, `Papers.arxiv_2608_25789.eLimsup`: hypo- and epi-limits
  of extended-real function sequences.
- `Papers.arxiv_2608_25789.isGreatest_hLiminf`, `Papers.arxiv_2608_25789.isGreatest_hLimsup`,
  `Papers.arxiv_2608_25789.isLeast_eLiminf`, `Papers.arxiv_2608_25789.isLeast_eLimsup`:
  extremal sequential realizations on first-countable spaces.
- `Papers.arxiv_2608_25789.TendstoHypo`, `Papers.arxiv_2608_25789.TendstoEpi`,
  `Papers.arxiv_2608_25789.TendstoCont`: hypo-, epi-, and continuous convergence, their
  semicontinuity/continuity and graph-limit properties, and subsequential equivalences.
- `Papers.arxiv_2608_25789.eLiminf_eq_gammaLiminf`,
  `Papers.arxiv_2608_25789.eLimsup_eq_gammaLimsup`,
  `Papers.arxiv_2608_25789.tendstoEpi_iff_tendstoGamma`: identifications between epigraph
  limits/epi-convergence and `TauCeti.gammaLiminf`/`TauCeti.gammaLimsup`/`TauCeti.TendstoGamma`
  on first-countable topological spaces.

## Source correspondence

- `ArXiv.tex`, Section 2:
  - Definition 2.1 (`\label{def:h-e-limits}`, lines 254–276): `hLiminf`, `hLimsup`, `eLiminf`,
    `eLimsup`, `hypograph_hLiminf`, `hypograph_hLimsup`, `epigraph_eLiminf`, `epigraph_eLimsup`.
  - Lines 283–318: `hLiminf_le_hLimsup`, `eLiminf_le_eLimsup`, `eLimsup_eq_neg_hLiminf_neg`,
    `eLiminf_eq_neg_hLimsup_neg`, `le_hLiminf_iff_hypograph_subset`,
    `hLimsup_le_iff_subset_hypograph`, `le_eLiminf_iff_subset_epigraph`,
    `eLimsup_le_iff_epigraph_subset`, `isGreatest_hLiminf`, `isGreatest_hLimsup`,
    `isLeast_eLiminf`, `isLeast_eLimsup`, `le_hLiminf_iff`, `hLimsup_le_iff`, `le_eLiminf_iff`,
    `eLimsup_le_iff`, `le_hLiminf_of_le_eLiminf`, `eLimsup_le_of_hLimsup_le`.
  - Definition 2.2 (`\label{def:h-e-c-convergence}`, lines 321–343): `TendstoHypo`, `TendstoEpi`,
    `TendstoCont`, `tendstoEpi_iff_tendstoHypo_neg`, `tendstoHypo_iff_tendstoPK_hypograph`,
    `tendstoHypo_iff_le_hLiminf_and_hLimsup_le`, `tendstoEpi_iff_tendstoPK_epigraph`,
    `tendstoEpi_iff_le_eLiminf_and_eLimsup_le`, `eLiminf_eq_gammaLiminf`,
    `eLimsup_eq_gammaLimsup`, `tendstoEpi_iff_tendstoGamma`.
  - Remark 2.3 (`\label{rem:h-conv}`, lines 345–352): `TendstoHypo.upperSemicontinuous`,
    `TendstoEpi.lowerSemicontinuous`, `TendstoCont.continuous`, `TendstoHypo.exists_tendsto`,
    `TendstoEpi.exists_tendsto`, `tendstoCont_iff_hLimsup_le_and_le_eLiminf`,
    `tendstoCont_iff_tendstoHypo_and_tendstoEpi`.
  - Proposition 2.3 (`\label{prop:c-convergence-subseq}`, lines 354–371):
    `prop_c_convergence_subseq`, `hLimsup_le_iff_subseq`, `le_eLiminf_iff_subseq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set TopologicalSpace Topology

namespace Papers.arxiv_2608_25789

/-! ### Hypo- and Epi-Limits and Variational Convergence of Functions -/

/-- The lower hypo-limit $h\text{-}\liminf_k f^k$ of a sequence of extended-real functions. -/
noncomputable def hLiminf {X : Type*} [TopologicalSpace X] (f : ℕ → X → EReal) (x : X) : EReal :=
  sSup ((↑) '' {r : ℝ | (x, r) ∈ TopologicalSpace.seqSetLiminf (fun k ↦ hypograph (f k))})

lemma hLiminf_def {X : Type*} [TopologicalSpace X] (f : ℕ → X → EReal) (x : X) :
    hLiminf f x = sSup ((↑) ''
      {r : ℝ | (x, r) ∈ TopologicalSpace.seqSetLiminf (fun k ↦ hypograph (f k))}) := rfl

/-- The upper hypo-limit $h\text{-}\limsup_k f^k$ of a sequence of extended-real functions. -/
noncomputable def hLimsup {X : Type*} [TopologicalSpace X] (f : ℕ → X → EReal) (x : X) : EReal :=
  sSup ((↑) '' {r : ℝ | (x, r) ∈ TopologicalSpace.seqSetLimsup (fun k ↦ hypograph (f k))})

lemma hLimsup_def {X : Type*} [TopologicalSpace X] (f : ℕ → X → EReal) (x : X) :
    hLimsup f x = sSup ((↑) ''
      {r : ℝ | (x, r) ∈ TopologicalSpace.seqSetLimsup (fun k ↦ hypograph (f k))}) := rfl

/-- The lower epi-limit $e\text{-}\liminf_k f^k$ of a sequence of extended-real functions. -/
noncomputable def eLiminf {X : Type*} [TopologicalSpace X] (f : ℕ → X → EReal) (x : X) : EReal :=
  sInf ((↑) '' {r : ℝ | (x, r) ∈ TopologicalSpace.seqSetLimsup (fun k ↦ epigraph (f k))})

lemma eLiminf_def {X : Type*} [TopologicalSpace X] (f : ℕ → X → EReal) (x : X) :
    eLiminf f x = sInf ((↑) ''
      {r : ℝ | (x, r) ∈ TopologicalSpace.seqSetLimsup (fun k ↦ epigraph (f k))}) := rfl

/-- The upper epi-limit $e\text{-}\limsup_k f^k$ of a sequence of extended-real functions. -/
noncomputable def eLimsup {X : Type*} [TopologicalSpace X] (f : ℕ → X → EReal) (x : X) : EReal :=
  sInf ((↑) '' {r : ℝ | (x, r) ∈ TopologicalSpace.seqSetLiminf (fun k ↦ epigraph (f k))})

lemma eLimsup_def {X : Type*} [TopologicalSpace X] (f : ℕ → X → EReal) (x : X) :
    eLimsup f x = sInf ((↑) ''
      {r : ℝ | (x, r) ∈ TopologicalSpace.seqSetLiminf (fun k ↦ epigraph (f k))}) := rfl

private lemma vertical_shift_nhds_mem {X : Type*} [TopologicalSpace X]
    {x : X} {r s : ℝ} {W : Set (X × ℝ)} (hW : W ∈ 𝓝 (x, r)) :
    ∃ U ∈ 𝓝 x, ∃ δ > 0, ∀ y ∈ U, ∀ t ∈ Metric.ball s δ, (y, r + (t - s)) ∈ W := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨U, hU, δ, hδ, fun y hyU t htB ↦ hUV ⟨hyU, hball ?_⟩⟩
  rw [Metric.mem_ball, Real.dist_eq] at htB ⊢
  have hdiff : r + (t - s) - r = t - s := by ring
  rwa [hdiff]

private lemma hypograph_downward_seqSetLiminf {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → EReal} {x : X} {r s : ℝ} (hrs : r ≤ s)
    (hs : (x, s) ∈ TopologicalSpace.seqSetLiminf (fun k ↦ hypograph (f k))) :
    (x, r) ∈ TopologicalSpace.seqSetLiminf (fun k ↦ hypograph (f k)) := by
  rw [TopologicalSpace.mem_seqSetLiminf_iff] at hs ⊢
  intro W hW
  obtain ⟨U, hU, δ, hδ, hmem⟩ := vertical_shift_nhds_mem hW
  refine (hs (U ×ˢ Metric.ball s δ) (prod_mem_nhds hU (Metric.ball_mem_nhds s hδ))).mono
    fun k ⟨⟨y, t⟩, ⟨hyU, htB⟩, hhyp⟩ ↦
      ⟨(y, r + (t - s)), hmem y hyU t htB, (EReal.coe_le_coe_iff.mpr (by linarith)).trans hhyp⟩

private lemma hypograph_downward_seqSetLimsup {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → EReal} {x : X} {r s : ℝ} (hrs : r ≤ s)
    (hs : (x, s) ∈ TopologicalSpace.seqSetLimsup (fun k ↦ hypograph (f k))) :
    (x, r) ∈ TopologicalSpace.seqSetLimsup (fun k ↦ hypograph (f k)) := by
  rw [TopologicalSpace.mem_seqSetLimsup_iff] at hs ⊢
  intro W hW
  obtain ⟨U, hU, δ, hδ, hmem⟩ := vertical_shift_nhds_mem hW
  refine (hs (U ×ˢ Metric.ball s δ) (prod_mem_nhds hU (Metric.ball_mem_nhds s hδ))).mono
    fun k ⟨⟨y, t⟩, ⟨hyU, htB⟩, hhyp⟩ ↦
      ⟨(y, r + (t - s)), hmem y hyU t htB, (EReal.coe_le_coe_iff.mpr (by linarith)).trans hhyp⟩

private lemma epigraph_upward_seqSetLimsup {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → EReal} {x : X} {r s : ℝ} (hsr : s ≤ r)
    (hs : (x, s) ∈ TopologicalSpace.seqSetLimsup (fun k ↦ epigraph (f k))) :
    (x, r) ∈ TopologicalSpace.seqSetLimsup (fun k ↦ epigraph (f k)) := by
  rw [TopologicalSpace.mem_seqSetLimsup_iff] at hs ⊢
  intro W hW
  obtain ⟨U, hU, δ, hδ, hmem⟩ := vertical_shift_nhds_mem hW
  refine (hs (U ×ˢ Metric.ball s δ) (prod_mem_nhds hU (Metric.ball_mem_nhds s hδ))).mono
    fun k ⟨⟨y, t⟩, ⟨hyU, htB⟩, hepi⟩ ↦
      ⟨(y, r + (t - s)), hmem y hyU t htB, hepi.trans (EReal.coe_le_coe_iff.mpr (by linarith))⟩

private lemma epigraph_upward_seqSetLiminf {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → EReal} {x : X} {r s : ℝ} (hsr : s ≤ r)
    (hs : (x, s) ∈ TopologicalSpace.seqSetLiminf (fun k ↦ epigraph (f k))) :
    (x, r) ∈ TopologicalSpace.seqSetLiminf (fun k ↦ epigraph (f k)) := by
  rw [TopologicalSpace.mem_seqSetLiminf_iff] at hs ⊢
  intro W hW
  obtain ⟨U, hU, δ, hδ, hmem⟩ := vertical_shift_nhds_mem hW
  refine (hs (U ×ˢ Metric.ball s δ) (prod_mem_nhds hU (Metric.ball_mem_nhds s hδ))).mono
    fun k ⟨⟨y, t⟩, ⟨hyU, htB⟩, hepi⟩ ↦
      ⟨(y, r + (t - s)), hmem y hyU t htB, hepi.trans (EReal.coe_le_coe_iff.mpr (by linarith))⟩

/-- The hypograph of the lower hypo-limit equals the Kuratowski lower limit of the hypographs. -/
@[simp, grind =]
theorem hypograph_hLiminf {X : Type*} [TopologicalSpace X] (f : ℕ → X → EReal) :
    hypograph (hLiminf f) = TopologicalSpace.seqSetLiminf (fun k ↦ hypograph (f k)) := by
  ext ⟨x, r⟩
  rw [mem_hypograph_iff, hLiminf_def]
  refine ⟨fun hr ↦ ?_, fun hmem ↦ le_sSup ⟨r, hmem, rfl⟩⟩
  have hclosed : IsClosed {t : ℝ |
      (x, t) ∈ TopologicalSpace.seqSetLiminf (fun k ↦ hypograph (f k))} :=
    (TopologicalSpace.isClosed_seqSetLiminf _).preimage (Continuous.prodMk_right x)
  have hseq : ∀ n : ℕ, (x, r - 1 / ((n : ℝ) + 1)) ∈
      TopologicalSpace.seqSetLiminf (fun k ↦ hypograph (f k)) := fun n ↦ by
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : ((r - 1 / ((n : ℝ) + 1) : ℝ) : EReal) < sSup ((↑) ''
        {t : ℝ | (x, t) ∈ TopologicalSpace.seqSetLiminf (fun k ↦ hypograph (f k))}) :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hr
    obtain ⟨_, ⟨t, ht, rfl⟩, hrt⟩ := lt_sSup_iff.mp hlt
    exact hypograph_downward_seqSetLiminf (EReal.coe_lt_coe_iff.mp hrt).le ht
  have htend : Tendsto (fun n : ℕ ↦ r - 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
    simpa [sub_zero] using
      (tendsto_const_nhds (x := r)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  exact hclosed.mem_of_tendsto htend (Eventually.of_forall hseq)

/-- The hypograph of the upper hypo-limit equals the Kuratowski upper limit of the hypographs. -/
@[simp, grind =]
theorem hypograph_hLimsup {X : Type*} [TopologicalSpace X] (f : ℕ → X → EReal) :
    hypograph (hLimsup f) = TopologicalSpace.seqSetLimsup (fun k ↦ hypograph (f k)) := by
  ext ⟨x, r⟩
  rw [mem_hypograph_iff, hLimsup_def]
  refine ⟨fun hr ↦ ?_, fun hmem ↦ le_sSup ⟨r, hmem, rfl⟩⟩
  have hclosed : IsClosed {t : ℝ |
      (x, t) ∈ TopologicalSpace.seqSetLimsup (fun k ↦ hypograph (f k))} :=
    (TopologicalSpace.isClosed_seqSetLimsup _).preimage (Continuous.prodMk_right x)
  have hseq : ∀ n : ℕ, (x, r - 1 / ((n : ℝ) + 1)) ∈
      TopologicalSpace.seqSetLimsup (fun k ↦ hypograph (f k)) := fun n ↦ by
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : ((r - 1 / ((n : ℝ) + 1) : ℝ) : EReal) < sSup ((↑) ''
        {t : ℝ | (x, t) ∈ TopologicalSpace.seqSetLimsup (fun k ↦ hypograph (f k))}) :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hr
    obtain ⟨_, ⟨t, ht, rfl⟩, hrt⟩ := lt_sSup_iff.mp hlt
    exact hypograph_downward_seqSetLimsup (EReal.coe_lt_coe_iff.mp hrt).le ht
  have htend : Tendsto (fun n : ℕ ↦ r - 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
    simpa [sub_zero] using
      (tendsto_const_nhds (x := r)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  exact hclosed.mem_of_tendsto htend (Eventually.of_forall hseq)

/-- The epigraph of the lower epi-limit equals the Kuratowski upper limit of the epigraphs. -/
@[simp, grind =]
theorem epigraph_eLiminf {X : Type*} [TopologicalSpace X] (f : ℕ → X → EReal) :
    epigraph (eLiminf f) = TopologicalSpace.seqSetLimsup (fun k ↦ epigraph (f k)) := by
  ext ⟨x, r⟩
  rw [mem_epigraph_iff, eLiminf_def]
  refine ⟨fun hr ↦ ?_, fun hmem ↦ sInf_le ⟨r, hmem, rfl⟩⟩
  have hclosed : IsClosed {t : ℝ |
      (x, t) ∈ TopologicalSpace.seqSetLimsup (fun k ↦ epigraph (f k))} :=
    (TopologicalSpace.isClosed_seqSetLimsup _).preimage (Continuous.prodMk_right x)
  have hseq : ∀ n : ℕ, (x, r + 1 / ((n : ℝ) + 1)) ∈
      TopologicalSpace.seqSetLimsup (fun k ↦ epigraph (f k)) := fun n ↦ by
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : sInf ((↑) ''
        {t : ℝ | (x, t) ∈ TopologicalSpace.seqSetLimsup (fun k ↦ epigraph (f k))}) <
        ((r + 1 / ((n : ℝ) + 1) : ℝ) : EReal) :=
      lt_of_le_of_lt hr (EReal.coe_lt_coe_iff.mpr (by linarith))
    obtain ⟨_, ⟨t, ht, rfl⟩, htr⟩ := sInf_lt_iff.mp hlt
    exact epigraph_upward_seqSetLimsup (EReal.coe_lt_coe_iff.mp htr).le ht
  have htend : Tendsto (fun n : ℕ ↦ r + 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
    simpa [add_zero] using
      (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact hclosed.mem_of_tendsto htend (Eventually.of_forall hseq)

/-- The epigraph of the upper epi-limit equals the Kuratowski lower limit of the epigraphs. -/
@[simp, grind =]
theorem epigraph_eLimsup {X : Type*} [TopologicalSpace X] (f : ℕ → X → EReal) :
    epigraph (eLimsup f) = TopologicalSpace.seqSetLiminf (fun k ↦ epigraph (f k)) := by
  ext ⟨x, r⟩
  rw [mem_epigraph_iff, eLimsup_def]
  refine ⟨fun hr ↦ ?_, fun hmem ↦ sInf_le ⟨r, hmem, rfl⟩⟩
  have hclosed : IsClosed {t : ℝ |
      (x, t) ∈ TopologicalSpace.seqSetLiminf (fun k ↦ epigraph (f k))} :=
    (TopologicalSpace.isClosed_seqSetLiminf _).preimage (Continuous.prodMk_right x)
  have hseq : ∀ n : ℕ, (x, r + 1 / ((n : ℝ) + 1)) ∈
      TopologicalSpace.seqSetLiminf (fun k ↦ epigraph (f k)) := fun n ↦ by
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : sInf ((↑) ''
        {t : ℝ | (x, t) ∈ TopologicalSpace.seqSetLiminf (fun k ↦ epigraph (f k))}) <
        ((r + 1 / ((n : ℝ) + 1) : ℝ) : EReal) :=
      lt_of_le_of_lt hr (EReal.coe_lt_coe_iff.mpr (by linarith))
    obtain ⟨_, ⟨t, ht, rfl⟩, htr⟩ := sInf_lt_iff.mp hlt
    exact epigraph_upward_seqSetLiminf (EReal.coe_lt_coe_iff.mp htr).le ht
  have htend : Tendsto (fun n : ℕ ↦ r + 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
    simpa [add_zero] using
      (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact hclosed.mem_of_tendsto htend (Eventually.of_forall hseq)

/-- The lower hypo-limit is bounded above by the upper hypo-limit. -/
theorem hLiminf_le_hLimsup {X : Type*} [TopologicalSpace X] (f : ℕ → X → EReal) :
    hLiminf f ≤ hLimsup f := by
  rw [← hypograph_subset_hypograph_iff, hypograph_hLiminf, hypograph_hLimsup]
  exact TopologicalSpace.seqSetLiminf_subset_seqSetLimsup _

/-- The lower epi-limit is bounded above by the upper epi-limit. -/
theorem eLiminf_le_eLimsup {X : Type*} [TopologicalSpace X] (f : ℕ → X → EReal) :
    eLiminf f ≤ eLimsup f := by
  rw [← epigraph_subset_epigraph_iff, epigraph_eLimsup, epigraph_eLiminf]
  exact TopologicalSpace.seqSetLiminf_subset_seqSetLimsup _

/-- Hypograph characterization of $g \le h\text{-}\liminf_k f^k$. -/
theorem le_hLiminf_iff_hypograph_subset {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → EReal} {g : X → EReal} :
    g ≤ hLiminf f ↔
      hypograph g ⊆ TopologicalSpace.seqSetLiminf (fun k ↦ hypograph (f k)) := by
  rw [← hypograph_hLiminf, hypograph_subset_hypograph_iff]

/-- Hypograph characterization of $h\text{-}\limsup_k f^k \le g$. -/
theorem hLimsup_le_iff_subset_hypograph {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → EReal} {g : X → EReal} :
    hLimsup f ≤ g ↔
      TopologicalSpace.seqSetLimsup (fun k ↦ hypograph (f k)) ⊆ hypograph g := by
  rw [← hypograph_hLimsup, hypograph_subset_hypograph_iff]

/-- Epigraph characterization of $g \le e\text{-}\liminf_k f^k$. -/
theorem le_eLiminf_iff_subset_epigraph {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → EReal} {g : X → EReal} :
    g ≤ eLiminf f ↔
      TopologicalSpace.seqSetLimsup (fun k ↦ epigraph (f k)) ⊆ epigraph g := by
  rw [← epigraph_eLiminf, epigraph_subset_epigraph_iff]

/-- Epigraph characterization of $e\text{-}\limsup_k f^k \le g$. -/
theorem eLimsup_le_iff_epigraph_subset {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → EReal} {g : X → EReal} :
    eLimsup f ≤ g ↔
      epigraph g ⊆ TopologicalSpace.seqSetLiminf (fun k ↦ epigraph (f k)) := by
  rw [← epigraph_eLimsup, epigraph_subset_epigraph_iff]

private def sndNegHomeomorph (X : Type*) [TopologicalSpace X] : (X × ℝ) ≃ₜ (X × ℝ) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk continuous_snd.neg
  continuous_invFun := continuous_fst.prodMk continuous_snd.neg

private lemma mem_epigraph_iff_sndNeg_mem_hypograph_neg {X : Type*} {g : X → EReal} {p : X × ℝ} :
    p ∈ epigraph g ↔ (p.1, -p.2) ∈ hypograph (fun x ↦ -g x) := by
  rw [mem_epigraph_iff, mem_hypograph_iff, EReal.coe_neg, EReal.neg_le_neg_iff]

private lemma mem_seqSetLiminf_epigraph_iff_hypograph_neg {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → EReal} {x : X} {r : ℝ} :
    (x, r) ∈ TopologicalSpace.seqSetLiminf (fun k ↦ epigraph (f k)) ↔
      (x, -r) ∈ TopologicalSpace.seqSetLiminf (fun k ↦ hypograph (fun y ↦ -f k y)) := by
  let Φ := sndNegHomeomorph X
  rw [TopologicalSpace.mem_seqSetLiminf_iff_isOpen, TopologicalSpace.mem_seqSetLiminf_iff_isOpen]
  refine ⟨fun h W hW hxW ↦ (h (Φ ⁻¹' W) (hW.preimage Φ.continuous) hxW).mono fun k ⟨p, hpW, hpe⟩ ↦
      ⟨Φ p, hpW, mem_epigraph_iff_sndNeg_mem_hypograph_neg.mp hpe⟩, fun h U hU hxU ↦ ?_⟩
  refine (h (Φ ⁻¹' U) (hU.preimage Φ.continuous) (by simpa [Φ, sndNegHomeomorph] using hxU)).mono
    fun k ⟨p, hpU, hph⟩ ↦ ⟨Φ p, hpU, ?_⟩
  rw [mem_epigraph_iff_sndNeg_mem_hypograph_neg]
  simpa [Φ, sndNegHomeomorph] using hph

private lemma mem_seqSetLimsup_epigraph_iff_hypograph_neg {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → EReal} {x : X} {r : ℝ} :
    (x, r) ∈ TopologicalSpace.seqSetLimsup (fun k ↦ epigraph (f k)) ↔
      (x, -r) ∈ TopologicalSpace.seqSetLimsup (fun k ↦ hypograph (fun y ↦ -f k y)) := by
  let Φ := sndNegHomeomorph X
  rw [TopologicalSpace.mem_seqSetLimsup_iff_isOpen, TopologicalSpace.mem_seqSetLimsup_iff_isOpen]
  refine ⟨fun h W hW hxW ↦ (h (Φ ⁻¹' W) (hW.preimage Φ.continuous) hxW).mono fun k ⟨p, hpW, hpe⟩ ↦
      ⟨Φ p, hpW, mem_epigraph_iff_sndNeg_mem_hypograph_neg.mp hpe⟩, fun h U hU hxU ↦ ?_⟩
  refine (h (Φ ⁻¹' U) (hU.preimage Φ.continuous) (by simpa [Φ, sndNegHomeomorph] using hxU)).mono
    fun k ⟨p, hpU, hph⟩ ↦ ⟨Φ p, hpU, ?_⟩
  rw [mem_epigraph_iff_sndNeg_mem_hypograph_neg]
  simpa [Φ, sndNegHomeomorph] using hph

/-- Duality between the upper epi-limit and the lower hypo-limit:
$e\text{-}\limsup_k f^k = -h\text{-}\liminf_k (-f^k)$. -/
theorem eLimsup_eq_neg_hLiminf_neg {X : Type*} [TopologicalSpace X] (f : ℕ → X → EReal) :
    eLimsup f = fun x ↦ -hLiminf (fun k y ↦ -f k y) x := by
  rw [← epigraph_inj]
  ext ⟨x, r⟩
  rw [epigraph_eLimsup, mem_epigraph_iff_sndNeg_mem_hypograph_neg]
  simp only [neg_neg]
  rw [hypograph_hLiminf, mem_seqSetLiminf_epigraph_iff_hypograph_neg]

/-- Duality between the lower epi-limit and the upper hypo-limit:
$e\text{-}\liminf_k f^k = -h\text{-}\limsup_k (-f^k)$. -/
theorem eLiminf_eq_neg_hLimsup_neg {X : Type*} [TopologicalSpace X] (f : ℕ → X → EReal) :
    eLiminf f = fun x ↦ -hLimsup (fun k y ↦ -f k y) x := by
  rw [← epigraph_inj]
  ext ⟨x, r⟩
  rw [epigraph_eLiminf, mem_epigraph_iff_sndNeg_mem_hypograph_neg]
  simp only [neg_neg]
  rw [hypograph_hLimsup, mem_seqSetLimsup_epigraph_iff_hypograph_neg]

private lemma le_hLiminf_of_tendsto {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → EReal} {x : X} {xk : ℕ → X} (hxk : Tendsto xk atTop (𝓝 x)) :
    liminf (fun k ↦ f k (xk k)) atTop ≤ hLiminf f x := by
  rw [ereal_le_iff_forall_coe_le]
  intro r hr
  have hmem : (x, r) ∈ hypograph (hLiminf f) → (r : EReal) ≤ hLiminf f x := id
  apply hmem
  rw [hypograph_hLiminf]
  have hseq : ∀ n : ℕ, (x, r - 1 / ((n : ℝ) + 1)) ∈
      TopologicalSpace.seqSetLiminf (fun k ↦ hypograph (f k)) := fun n ↦ by
    let rn : ℝ := r - 1 / ((n : ℝ) + 1)
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hrn_lt : (rn : EReal) < liminf (fun k ↦ f k (xk k)) atTop :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by dsimp [rn]; linarith)) hr
    have hev : ∀ᶠ k in atTop, (rn : EReal) < f k (xk k) :=
      eventually_lt_of_lt_liminf hrn_lt (by isBoundedDefault)
    rw [TopologicalSpace.mem_seqSetLiminf_iff]
    intro W hW
    exact ((hxk.prodMk_nhds tendsto_const_nhds).eventually hW |>.and hev).mono
      fun k ⟨hw, hlt⟩ ↦ ⟨(xk k, rn), hw, hlt.le⟩
  have hclosed : IsClosed {t : ℝ |
      (x, t) ∈ TopologicalSpace.seqSetLiminf (fun k ↦ hypograph (f k))} :=
    (TopologicalSpace.isClosed_seqSetLiminf _).preimage (Continuous.prodMk_right x)
  have htend : Tendsto (fun n : ℕ ↦ r - 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
    simpa [sub_zero] using
      (tendsto_const_nhds (x := r)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  exact hclosed.mem_of_tendsto htend (Eventually.of_forall hseq)

private lemma limsup_le_hLimsup_of_tendsto {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → EReal} {x : X} {xk : ℕ → X} (hxk : Tendsto xk atTop (𝓝 x)) :
    limsup (fun k ↦ f k (xk k)) atTop ≤ hLimsup f x := by
  rw [ereal_le_iff_forall_coe_le]
  intro r hr
  have hmem : (x, r) ∈ hypograph (hLimsup f) → (r : EReal) ≤ hLimsup f x := id
  apply hmem
  rw [hypograph_hLimsup]
  have hseq : ∀ n : ℕ, (x, r - 1 / ((n : ℝ) + 1)) ∈
      TopologicalSpace.seqSetLimsup (fun k ↦ hypograph (f k)) := fun n ↦ by
    let rn : ℝ := r - 1 / ((n : ℝ) + 1)
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hrn_lt : (rn : EReal) < limsup (fun k ↦ f k (xk k)) atTop :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by dsimp [rn]; linarith)) hr
    have hfreq : ∃ᶠ k in atTop, (rn : EReal) < f k (xk k) :=
      frequently_lt_of_lt_limsup (by isBoundedDefault) hrn_lt
    rw [TopologicalSpace.mem_seqSetLimsup_iff]
    intro W hW
    exact (hfreq.and_eventually ((hxk.prodMk_nhds tendsto_const_nhds).eventually hW)).mono
      fun k ⟨hlt, hw⟩ ↦ ⟨(xk k, rn), hw, hlt.le⟩
  have hclosed : IsClosed {t : ℝ |
      (x, t) ∈ TopologicalSpace.seqSetLimsup (fun k ↦ hypograph (f k))} :=
    (TopologicalSpace.isClosed_seqSetLimsup _).preimage (Continuous.prodMk_right x)
  have htend : Tendsto (fun n : ℕ ↦ r - 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
    simpa [sub_zero] using
      (tendsto_const_nhds (x := r)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  exact hclosed.mem_of_tendsto htend (Eventually.of_forall hseq)

private lemma rseq_mem_and_sup (a : EReal) (ha : ⊥ < a) :
    let rseq : ℕ → ℝ := fun j ↦ if a = ⊤ then (j : ℝ) else a.toReal - 1 / ((j : ℝ) + 1)
    (∀ j : ℕ, (rseq j : EReal) ≤ a) ∧
      (∀ s : ℝ, (s : EReal) ≤ a → ∀ᶠ (j : ℕ) in atTop, s - 1 / ((j : ℝ) + 1) ≤ rseq j) := by
  intro rseq
  refine ⟨fun j ↦ ?_, fun s hs ↦ ?_⟩
  · by_cases htop : a = ⊤
    · simp [rseq, htop]
    · simp only [rseq, htop, ↓reduceIte]
      have hpos : 0 < 1 / ((j : ℝ) + 1) := by positivity
      calc
        ((a.toReal - 1 / ((j : ℝ) + 1) : ℝ) : EReal) ≤ (a.toReal : EReal) :=
          EReal.coe_le_coe_iff.mpr (by linarith)
        _ = a := EReal.coe_toReal htop ha.ne'
  · by_cases htop : a = ⊤
    · obtain ⟨K, hK⟩ := exists_nat_gt s
      refine eventually_atTop.mpr ⟨K, fun j hj ↦ ?_⟩
      simp only [rseq, htop, ↓reduceIte]
      have hpos : 0 < 1 / ((j : ℝ) + 1) := by positivity
      have hjK : (K : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
      linarith
    · refine Eventually.of_forall fun j ↦ ?_
      simp only [rseq, htop, ↓reduceIte]
      have hle : s ≤ a.toReal := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop ha.ne']
        exact hs
      linarith

private lemma tendsto_sub_two_div (s : ℝ) :
    Tendsto (fun j : ℕ ↦ ((s - 2 / ((j : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 (s : EReal)) := by
  rw [EReal.tendsto_coe]
  have h2 : Tendsto (fun j : ℕ ↦ 2 * (1 / ((j : ℝ) + 1))) atTop (𝓝 (2 * 0)) :=
    (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hsub := (tendsto_const_nhds (x := s)).sub h2
  simpa [mul_zero, sub_zero, div_eq_mul_inv, mul_comm] using hsub

/-- In a first-countable space, $(h\text{-}\liminf_k f^k)(x)$ is the greatest element of
$\{\alpha \in \overline{\mathbb{R}} \mid \exists x^k \to x,\; \liminf_k f^k(x^k) = \alpha\}$. -/
theorem isGreatest_hLiminf {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (f : ℕ → X → EReal) (x : X) :
    IsGreatest
      {α : EReal | ∃ xk : ℕ → X, Tendsto xk atTop (𝓝 x) ∧
        liminf (fun k ↦ f k (xk k)) atTop = α}
      (hLiminf f x) := by
  refine ⟨?_, fun α ⟨xk, hxk, hα⟩ ↦ hα ▸ le_hLiminf_of_tendsto hxk⟩
  suffices hex : ∃ xk : ℕ → X, Tendsto xk atTop (𝓝 x) ∧
      hLiminf f x ≤ liminf (fun k ↦ f k (xk k)) atTop by
    obtain ⟨xk, hxk, hge⟩ := hex
    exact ⟨xk, hxk, le_antisymm (le_hLiminf_of_tendsto hxk) hge⟩
  rcases eq_bot_or_bot_lt (hLiminf f x) with hbot | hgt
  · exact ⟨fun _ ↦ x, tendsto_const_nhds, by simp [hbot]⟩
  obtain ⟨V, hV⟩ := (𝓝 x).exists_antitone_basis
  let rseq : ℕ → ℝ := fun j ↦
    if hLiminf f x = ⊤ then (j : ℝ) else (hLiminf f x).toReal - 1 / ((j : ℝ) + 1)
  obtain ⟨hrseq_le, hrseq_sup⟩ := rseq_mem_and_sup (hLiminf f x) hgt
  have hrseq_mem : ∀ j : ℕ,
      (x, rseq j) ∈ TopologicalSpace.seqSetLiminf (fun k ↦ hypograph (f k)) := fun j ↦ by
    rw [← hypograph_hLiminf, mem_hypograph_iff]
    exact hrseq_le j
  have hev : ∀ j : ℕ, ∀ᶠ k in atTop,
      ∃ y ∈ V j, ((rseq j - 1 / ((j : ℝ) + 1) : ℝ) : EReal) ≤ f k y := fun j ↦ by
    have hball : Metric.ball (rseq j) (1 / ((j : ℝ) + 1)) ∈ 𝓝 (rseq j) :=
      Metric.ball_mem_nhds _ (by positivity)
    refine (hrseq_mem j (V j ×ˢ Metric.ball (rseq j) (1 / ((j : ℝ) + 1)))
      (prod_mem_nhds (hV.mem j) hball)).mono fun k ⟨⟨y, t⟩, ⟨hyV, htB⟩, hhyp⟩ ↦ ?_
    refine ⟨y, hyV, ?_⟩
    have ht_lt : |t - rseq j| < 1 / ((j : ℝ) + 1) := by
      simpa [Metric.mem_ball, Real.dist_eq] using htB
    exact (EReal.coe_le_coe_iff.mpr (by linarith [(abs_lt.mp ht_lt).1])).trans hhyp
  choose N hN using fun j ↦ eventually_atTop.mp (hev j)
  let M : ℕ → ℕ := Nat.rec (N 0) fun j prev ↦ max (prev + 1) (N (j + 1))
  have hM_step : ∀ j, M j < M (j + 1) := fun j ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (M j)) (le_max_left _ _)
  have hM_mono : StrictMono M := strictMono_nat_of_lt_succ hM_step
  have hN_le_M : ∀ j, N j ≤ M j := fun j ↦ by
    cases j <;> [exact le_rfl; exact le_max_right _ _]
  have hex_idx : ∀ k, ∃ j, k < M (j + 1) := fun k ↦
    ⟨k, lt_of_le_of_lt (hM_mono.id_le k) (hM_step k)⟩
  let idx : ℕ → ℕ := fun k ↦ Nat.find (hex_idx k)
  have hidx_le : ∀ k ≥ M 0, M (idx k) ≤ k := fun k hk ↦ by
    cases h : idx k with
    | zero => exact hk
    | succ m =>
      exact Nat.le_of_not_lt (Nat.find_min (hex_idx k) (by change m < idx k; rw [h]; omega))
  have hidx_tendsto : Tendsto idx atTop atTop := by
    rw [tendsto_atTop_atTop]
    refine fun j ↦ ⟨M j, fun k hk ↦ ?_⟩
    by_contra hlt
    exact not_lt_of_ge hk (lt_of_lt_of_le (Nat.find_spec (hex_idx k))
      (hM_mono.monotone (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))))
  have hu_ex : ∀ k, ∃ y : X, M 0 ≤ k → y ∈ V (idx k) ∧
      ((rseq (idx k) - 1 / ((idx k : ℝ) + 1) : ℝ) : EReal) ≤ f k y := fun k ↦ by
    by_cases hk : M 0 ≤ k
    · obtain ⟨y, hyV, hyf⟩ := hN (idx k) k ((hN_le_M (idx k)).trans (hidx_le k hk))
      exact ⟨y, fun _ ↦ ⟨hyV, hyf⟩⟩
    · exact ⟨x, fun hk' ↦ absurd hk' hk⟩
  choose xk hxk_spec using hu_ex
  have hxk_tendsto : Tendsto xk atTop (𝓝 x) :=
    hV.toHasBasis.tendsto_right_iff.mpr fun j _ ↦ by
      filter_upwards [eventually_ge_atTop (M 0), hidx_tendsto.eventually (eventually_ge_atTop j)]
        with k hk0 hj
      exact hV.antitone hj (hxk_spec k hk0).1
  refine ⟨xk, hxk_tendsto, (ereal_le_iff_forall_coe_le).mpr fun s hs ↦ ?_⟩
  have hev_bound : ∀ᶠ k in atTop,
      ((s - 2 / ((idx k : ℝ) + 1) : ℝ) : EReal) ≤ f k (xk k) := by
    filter_upwards [eventually_ge_atTop (M 0), hidx_tendsto.eventually (hrseq_sup s hs)]
      with k hk0 hrs
    refine (EReal.coe_le_coe_iff.mpr ?_).trans (hxk_spec k hk0).2
    have hdiv : s - 2 / ((idx k : ℝ) + 1) =
        (s - 1 / ((idx k : ℝ) + 1)) - 1 / ((idx k : ℝ) + 1) := by ring
    linarith
  rw [← ((tendsto_sub_two_div s).comp hidx_tendsto).liminf_eq]
  exact liminf_le_liminf hev_bound (by isBoundedDefault) (by isBoundedDefault)

/-- In a first-countable space, $(h\text{-}\limsup_k f^k)(x)$ is the greatest element of
$\{\alpha \in \overline{\mathbb{R}} \mid \exists x^k \to x,\; \limsup_k f^k(x^k) = \alpha\}$. -/
theorem isGreatest_hLimsup {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (f : ℕ → X → EReal) (x : X) :
    IsGreatest
      {α : EReal | ∃ xk : ℕ → X, Tendsto xk atTop (𝓝 x) ∧
        limsup (fun k ↦ f k (xk k)) atTop = α}
      (hLimsup f x) := by
  refine ⟨?_, fun α ⟨xk, hxk, hα⟩ ↦ hα ▸ limsup_le_hLimsup_of_tendsto hxk⟩
  suffices hex : ∃ xk : ℕ → X, Tendsto xk atTop (𝓝 x) ∧
      hLimsup f x ≤ limsup (fun k ↦ f k (xk k)) atTop by
    obtain ⟨xk, hxk, hge⟩ := hex
    exact ⟨xk, hxk, le_antisymm (limsup_le_hLimsup_of_tendsto hxk) hge⟩
  rcases eq_bot_or_bot_lt (hLimsup f x) with hbot | hgt
  · exact ⟨fun _ ↦ x, tendsto_const_nhds, by simp [hbot]⟩
  obtain ⟨V, hV⟩ := (𝓝 x).exists_antitone_basis
  let rseq : ℕ → ℝ := fun j ↦
    if hLimsup f x = ⊤ then (j : ℝ) else (hLimsup f x).toReal - 1 / ((j : ℝ) + 1)
  obtain ⟨hrseq_le, hrseq_sup⟩ := rseq_mem_and_sup (hLimsup f x) hgt
  have hrseq_mem : ∀ j : ℕ,
      (x, rseq j) ∈ TopologicalSpace.seqSetLimsup (fun k ↦ hypograph (f k)) := fun j ↦ by
    rw [← hypograph_hLimsup, mem_hypograph_iff]
    exact hrseq_le j
  have hfreq : ∀ j : ℕ, ∃ᶠ k in atTop,
      ∃ y ∈ V j, ((rseq j - 1 / ((j : ℝ) + 1) : ℝ) : EReal) ≤ f k y := fun j ↦ by
    have hball : Metric.ball (rseq j) (1 / ((j : ℝ) + 1)) ∈ 𝓝 (rseq j) :=
      Metric.ball_mem_nhds _ (by positivity)
    refine (hrseq_mem j (V j ×ˢ Metric.ball (rseq j) (1 / ((j : ℝ) + 1)))
      (prod_mem_nhds (hV.mem j) hball)).mono fun k ⟨⟨y, t⟩, ⟨hyV, htB⟩, hhyp⟩ ↦ ?_
    refine ⟨y, hyV, ?_⟩
    have ht_lt : |t - rseq j| < 1 / ((j : ℝ) + 1) := by
      simpa [Metric.mem_ball, Real.dist_eq] using htB
    exact (EReal.coe_le_coe_iff.mpr (by linarith [(abs_lt.mp ht_lt).1])).trans hhyp
  have hstep : ∀ (j m : ℕ), ∃ k > m,
      ∃ y ∈ V j, ((rseq j - 1 / ((j : ℝ) + 1) : ℝ) : EReal) ≤ f k y := fun j m ↦ by
    obtain ⟨k, hk, hex⟩ := frequently_atTop.mp (hfreq j) (m + 1)
    exact ⟨k, Nat.lt_of_succ_le hk, hex⟩
  have h0 : ∃ k : ℕ, ∃ y ∈ V 0,
      ((rseq 0 - 1 / (((0 : ℕ) : ℝ) + 1) : ℝ) : EReal) ≤ f k y := by
    obtain ⟨k, -, hex⟩ := frequently_atTop.mp (hfreq 0) 0
    exact ⟨k, hex⟩
  let φ : ℕ → ℕ := Nat.rec h0.choose fun j prev ↦ (hstep (j + 1) prev).choose
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun j ↦ (hstep (j + 1) (φ j)).choose_spec.1
  have hφ_spec : ∀ j : ℕ, ∃ y ∈ V j,
      ((rseq j - 1 / ((j : ℝ) + 1) : ℝ) : EReal) ≤ f (φ j) y := fun j ↦ by
    cases j with
    | zero => exact h0.choose_spec
    | succ m => exact (hstep (m + 1) (φ m)).choose_spec.2
  choose u hu using hφ_spec
  have hu_tendsto : Tendsto u atTop (𝓝 x) :=
    hV.toHasBasis.tendsto_right_iff.mpr fun j _ ↦
      eventually_atTop.mpr ⟨j, fun m hm ↦ hV.antitone hm (hu m).1⟩
  obtain ⟨xk, hxk, hxk_sub⟩ := extend_subseq_tendsto hφ_mono hu_tendsto
  refine ⟨xk, hxk, (ereal_le_iff_forall_coe_le).mpr fun s hs ↦ ?_⟩
  have hev_sub : ∀ᶠ (j : ℕ) in atTop,
      ((s - 2 / ((j : ℝ) + 1) : ℝ) : EReal) ≤ f (φ j) (xk (φ j)) := by
    refine (hrseq_sup s hs).mono fun j hrs ↦ ?_
    rw [hxk_sub j]
    refine (EReal.coe_le_coe_iff.mpr ?_).trans (hu j).2
    have hdiv : s - 2 / ((j : ℝ) + 1) = (s - 1 / ((j : ℝ) + 1)) - 1 / ((j : ℝ) + 1) := by ring
    linarith
  have hs_sub : (s : EReal) ≤ limsup (fun j ↦ f (φ j) (xk (φ j))) atTop := by
    rw [← (tendsto_sub_two_div s).limsup_eq]
    exact limsup_le_limsup hev_sub (by isBoundedDefault) (by isBoundedDefault)
  exact hs_sub.trans
    (hφ_mono.tendsto_atTop.limsup_comp_le_limsup (u := fun k ↦ f k (xk k)))

/-- In a first-countable space, $(e\text{-}\liminf_k f^k)(x)$ is the least element of
$\{\alpha \in \overline{\mathbb{R}} \mid \exists x^k \to x,\; \liminf_k f^k(x^k) = \alpha\}$. -/
theorem isLeast_eLiminf {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (f : ℕ → X → EReal) (x : X) :
    IsLeast
      {α : EReal | ∃ xk : ℕ → X, Tendsto xk atTop (𝓝 x) ∧
        liminf (fun k ↦ f k (xk k)) atTop = α}
      (eLiminf f x) := by
  have hmax := isGreatest_hLimsup (fun k y ↦ -f k y) x
  rw [congrFun (eLiminf_eq_neg_hLimsup_neg f) x]
  refine ⟨?_, fun α ⟨xk, hxk, hα⟩ ↦ ?_⟩
  · obtain ⟨xk, hxk, hlim⟩ := hmax.1
    have hneg : limsup (fun k ↦ -f k (xk k)) atTop = -liminf (fun k ↦ f k (xk k)) atTop :=
      EReal.limsup_neg
    exact ⟨xk, hxk, by rw [← hlim, hneg, neg_neg]⟩
  · have hneg : limsup (fun k ↦ -f k (xk k)) atTop = -liminf (fun k ↦ f k (xk k)) atTop :=
      EReal.limsup_neg
    exact EReal.neg_le.mpr (hmax.2 ⟨xk, hxk, by rw [hneg, hα]⟩)

/-- In a first-countable space, $(e\text{-}\limsup_k f^k)(x)$ is the least element of
$\{\alpha \in \overline{\mathbb{R}} \mid \exists x^k \to x,\; \limsup_k f^k(x^k) = \alpha\}$. -/
theorem isLeast_eLimsup {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (f : ℕ → X → EReal) (x : X) :
    IsLeast
      {α : EReal | ∃ xk : ℕ → X, Tendsto xk atTop (𝓝 x) ∧
        limsup (fun k ↦ f k (xk k)) atTop = α}
      (eLimsup f x) := by
  have hmax := isGreatest_hLiminf (fun k y ↦ -f k y) x
  rw [congrFun (eLimsup_eq_neg_hLiminf_neg f) x]
  refine ⟨?_, fun α ⟨xk, hxk, hα⟩ ↦ ?_⟩
  · obtain ⟨xk, hxk, hlim⟩ := hmax.1
    have hneg : liminf (fun k ↦ -f k (xk k)) atTop = -limsup (fun k ↦ f k (xk k)) atTop :=
      EReal.liminf_neg
    exact ⟨xk, hxk, by rw [← hlim, hneg, neg_neg]⟩
  · have hneg : liminf (fun k ↦ -f k (xk k)) atTop = -limsup (fun k ↦ f k (xk k)) atTop :=
      EReal.liminf_neg
    exact EReal.neg_le.mpr (hmax.2 ⟨xk, hxk, by rw [hneg, hα]⟩)

/-- Sequential characterization of $g \le h\text{-}\liminf_k f^k$ on first-countable spaces. -/
theorem le_hLiminf_iff {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : ℕ → X → EReal} {g : X → EReal} :
    g ≤ hLiminf f ↔
      ∀ x : X, ∃ xk : ℕ → X, Tendsto xk atTop (𝓝 x) ∧
        g x ≤ liminf (fun k ↦ f k (xk k)) atTop := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨xk, hxk, hlim⟩ := (isGreatest_hLiminf f x).1
    exact ⟨xk, hxk, hlim.symm ▸ h x⟩
  · obtain ⟨xk, hxk, hle⟩ := h x
    exact hle.trans ((isGreatest_hLiminf f x).2 ⟨xk, hxk, rfl⟩)

/-- Sequential characterization of $h\text{-}\limsup_k f^k \le g$ on first-countable spaces. -/
theorem hLimsup_le_iff {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : ℕ → X → EReal} {g : X → EReal} :
    hLimsup f ≤ g ↔
      ∀ x : X, ∀ xk : ℕ → X, Tendsto xk atTop (𝓝 x) →
        limsup (fun k ↦ f k (xk k)) atTop ≤ g x := by
  refine ⟨fun h x xk hxk ↦ ?_, fun h x ↦ ?_⟩
  · exact ((isGreatest_hLimsup f x).2 ⟨xk, hxk, rfl⟩).trans (h x)
  · obtain ⟨xk, hxk, hlim⟩ := (isGreatest_hLimsup f x).1
    exact hlim ▸ h x xk hxk

/-- Sequential characterization of $g \le e\text{-}\liminf_k f^k$ on first-countable spaces. -/
theorem le_eLiminf_iff {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : ℕ → X → EReal} {g : X → EReal} :
    g ≤ eLiminf f ↔
      ∀ x : X, ∀ xk : ℕ → X, Tendsto xk atTop (𝓝 x) →
        g x ≤ liminf (fun k ↦ f k (xk k)) atTop := by
  refine ⟨fun h x xk hxk ↦ ?_, fun h x ↦ ?_⟩
  · exact (h x).trans ((isLeast_eLiminf f x).2 ⟨xk, hxk, rfl⟩)
  · obtain ⟨xk, hxk, hlim⟩ := (isLeast_eLiminf f x).1
    exact hlim ▸ h x xk hxk

/-- Sequential characterization of $e\text{-}\limsup_k f^k \le g$ on first-countable spaces. -/
theorem eLimsup_le_iff {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : ℕ → X → EReal} {g : X → EReal} :
    eLimsup f ≤ g ↔
      ∀ x : X, ∃ xk : ℕ → X, Tendsto xk atTop (𝓝 x) ∧
        limsup (fun k ↦ f k (xk k)) atTop ≤ g x := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨xk, hxk, hlim⟩ := (isLeast_eLimsup f x).1
    exact ⟨xk, hxk, hlim.symm ▸ h x⟩
  · obtain ⟨xk, hxk, hle⟩ := h x
    exact ((isLeast_eLimsup f x).2 ⟨xk, hxk, rfl⟩).trans hle

/-- Pointwise sequential characterization of $(h\text{-}\limsup_k f^k)(x) \le g(x)$. -/
theorem hLimsup_apply_le_iff {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : ℕ → X → EReal} {g : X → EReal} {x : X} :
    hLimsup f x ≤ g x ↔
      ∀ xk : ℕ → X, Tendsto xk atTop (𝓝 x) → limsup (fun k ↦ f k (xk k)) atTop ≤ g x := by
  refine ⟨fun h xk hxk ↦ ((isGreatest_hLimsup f x).2 ⟨xk, hxk, rfl⟩).trans h, fun h ↦ ?_⟩
  obtain ⟨xk, hxk, hlim⟩ := (isGreatest_hLimsup f x).1
  exact hlim ▸ h xk hxk

/-- Pointwise sequential characterization of $g(x) \le (e\text{-}\liminf_k f^k)(x)$. -/
theorem le_eLiminf_apply_iff {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : ℕ → X → EReal} {g : X → EReal} {x : X} :
    g x ≤ eLiminf f x ↔
      ∀ xk : ℕ → X, Tendsto xk atTop (𝓝 x) → g x ≤ liminf (fun k ↦ f k (xk k)) atTop := by
  refine ⟨fun h xk hxk ↦ h.trans ((isLeast_eLiminf f x).2 ⟨xk, hxk, rfl⟩), fun h ↦ ?_⟩
  obtain ⟨xk, hxk, hlim⟩ := (isLeast_eLiminf f x).1
  exact hlim ▸ h xk hxk

/-- In a first-countable space, $e\text{-}\liminf_k f^k \le h\text{-}\liminf_k f^k$. -/
theorem eLiminf_le_hLiminf {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (f : ℕ → X → EReal) :
    eLiminf f ≤ hLiminf f := fun x ↦
  ((isLeast_eLiminf f x).2 ⟨fun _ ↦ x, tendsto_const_nhds, rfl⟩).trans
    ((isGreatest_hLiminf f x).2 ⟨fun _ ↦ x, tendsto_const_nhds, rfl⟩)

/-- In a first-countable space, $e\text{-}\limsup_k f^k \le h\text{-}\limsup_k f^k$. -/
theorem eLimsup_le_hLimsup {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (f : ℕ → X → EReal) :
    eLimsup f ≤ hLimsup f := fun x ↦
  ((isLeast_eLimsup f x).2 ⟨fun _ ↦ x, tendsto_const_nhds, rfl⟩).trans
    ((isGreatest_hLimsup f x).2 ⟨fun _ ↦ x, tendsto_const_nhds, rfl⟩)

/-- On a first-countable space, $g \le e\text{-}\liminf_k f^k$ implies
$g \le h\text{-}\liminf_k f^k$. -/
theorem le_hLiminf_of_le_eLiminf {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : ℕ → X → EReal} {g : X → EReal} (h : g ≤ eLiminf f) :
    g ≤ hLiminf f :=
  h.trans (eLiminf_le_hLiminf f)

/-- On a first-countable space, $h\text{-}\limsup_k f^k \le g$ implies
$e\text{-}\limsup_k f^k \le g$. -/
theorem eLimsup_le_of_hLimsup_le {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : ℕ → X → EReal} {g : X → EReal} (h : hLimsup f ≤ g) :
    eLimsup f ≤ g :=
  (eLimsup_le_hLimsup f).trans h

/-- Hypo-convergence $f^k \xrightarrow{h} g$, defined by
$h\text{-}\liminf_k f^k = g$ and $g = h\text{-}\limsup_k f^k$. -/
def TendstoHypo {X : Type*} [TopologicalSpace X] (f : ℕ → X → EReal) (g : X → EReal) : Prop :=
  hLiminf f = g ∧ g = hLimsup f

lemma tendstoHypo_def {X : Type*} [TopologicalSpace X] (f : ℕ → X → EReal) (g : X → EReal) :
    TendstoHypo f g ↔ hLiminf f = g ∧ g = hLimsup f := Iff.rfl

@[simp, grind =]
lemma tendstoHypo_iff {X : Type*} [TopologicalSpace X] {f : ℕ → X → EReal} {g : X → EReal} :
    TendstoHypo f g ↔ hLiminf f = g ∧ g = hLimsup f := Iff.rfl

/-- Epi-convergence $f^k \xrightarrow{e} g$, defined by
$e\text{-}\liminf_k f^k = g$ and $g = e\text{-}\limsup_k f^k$. -/
def TendstoEpi {X : Type*} [TopologicalSpace X] (f : ℕ → X → EReal) (g : X → EReal) : Prop :=
  eLiminf f = g ∧ g = eLimsup f

lemma tendstoEpi_def {X : Type*} [TopologicalSpace X] (f : ℕ → X → EReal) (g : X → EReal) :
    TendstoEpi f g ↔ eLiminf f = g ∧ g = eLimsup f := Iff.rfl

@[simp, grind =]
lemma tendstoEpi_iff {X : Type*} [TopologicalSpace X] {f : ℕ → X → EReal} {g : X → EReal} :
    TendstoEpi f g ↔ eLiminf f = g ∧ g = eLimsup f := Iff.rfl

/-- Continuous convergence $f^k \xrightarrow{c} g$: along every convergent sequence $x^k \to x$,
$f^k(x^k) \to g(x)$. -/
def TendstoCont {X α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    (f : ℕ → X → α) (g : X → α) : Prop :=
  ∀ x : X, ∀ xk : ℕ → X, Tendsto xk atTop (𝓝 x) →
    Tendsto (fun k ↦ f k (xk k)) atTop (𝓝 (g x))

lemma tendstoCont_def {X α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    (f : ℕ → X → α) (g : X → α) :
    TendstoCont f g ↔
      ∀ x : X, ∀ xk : ℕ → X, Tendsto xk atTop (𝓝 x) →
        Tendsto (fun k ↦ f k (xk k)) atTop (𝓝 (g x)) := Iff.rfl

@[simp, grind =]
lemma tendstoCont_iff {X α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    {f : ℕ → X → α} {g : X → α} :
    TendstoCont f g ↔
      ∀ x : X, ∀ xk : ℕ → X, Tendsto xk atTop (𝓝 x) →
        Tendsto (fun k ↦ f k (xk k)) atTop (𝓝 (g x)) := Iff.rfl

/-- Continuous convergence of real-valued functions lifts under coercion to `EReal`. -/
theorem TendstoCont.coe_ereal {X : Type*} [TopologicalSpace X] {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : TendstoCont f g) :
    TendstoCont (fun k x ↦ (f k x : EReal)) (fun x ↦ (g x : EReal)) :=
  fun x xk hxk ↦ EReal.tendsto_coe.mpr (hf x xk hxk)

/-- Duality between epi-convergence and hypo-convergence:
$f^k \xrightarrow{e} g \iff -f^k \xrightarrow{h} -g$. -/
theorem tendstoEpi_iff_tendstoHypo_neg {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → EReal} {g : X → EReal} :
    TendstoEpi f g ↔ TendstoHypo (fun k x ↦ -f k x) (fun x ↦ -g x) := by
  rw [tendstoEpi_def, tendstoHypo_def, eLiminf_eq_neg_hLimsup_neg, eLimsup_eq_neg_hLiminf_neg,
    and_comm]
  have neg_eq₁ : g = (fun x ↦ -hLiminf (fun k y ↦ -f k y) x) ↔
      hLiminf (fun k x ↦ -f k x) = fun x ↦ -g x :=
    ⟨fun h ↦ funext fun x ↦ by have hx := congrFun h x; rw [hx, neg_neg],
      fun h ↦ funext fun x ↦ by have hx := congrFun h x; rw [hx, neg_neg]⟩
  have neg_eq₂ : (fun x ↦ -hLimsup (fun k y ↦ -f k y) x) = g ↔
      (fun x ↦ -g x) = hLimsup (fun k x ↦ -f k x) :=
    ⟨fun h ↦ funext fun x ↦ by have hx := congrFun h x; rw [← hx, neg_neg],
      fun h ↦ funext fun x ↦ by have hx := congrFun h x; rw [← hx, neg_neg]⟩
  exact and_congr neg_eq₁ neg_eq₂

/-- Hypo-convergence is equivalent to Painlevé–Kuratowski convergence of hypographs. -/
theorem tendstoHypo_iff_tendstoPK_hypograph {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → EReal} {g : X → EReal} :
    TendstoHypo f g ↔ TendstoPK (fun k ↦ hypograph (f k)) (hypograph g) := by
  rw [tendstoHypo_def, tendstoPK_def, ← hypograph_hLimsup, ← hypograph_hLiminf,
    hypograph_inj, hypograph_inj, and_comm]
  exact and_congr eq_comm Iff.rfl

/-- Hypo-convergence holds if and only if $g \le h\text{-}\liminf_k f^k$ and
$h\text{-}\limsup_k f^k \le g$. -/
theorem tendstoHypo_iff_le_hLiminf_and_hLimsup_le {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → EReal} {g : X → EReal} :
    TendstoHypo f g ↔ g ≤ hLiminf f ∧ hLimsup f ≤ g := by
  rw [tendstoHypo_iff_tendstoPK_hypograph, tendstoPK_iff_subset,
    ← hLimsup_le_iff_subset_hypograph, ← le_hLiminf_iff_hypograph_subset, and_comm]

/-- Epi-convergence is equivalent to Painlevé–Kuratowski convergence of epigraphs. -/
theorem tendstoEpi_iff_tendstoPK_epigraph {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → EReal} {g : X → EReal} :
    TendstoEpi f g ↔ TendstoPK (fun k ↦ epigraph (f k)) (epigraph g) := by
  rw [tendstoEpi_def, tendstoPK_def, ← epigraph_eLiminf, ← epigraph_eLimsup,
    epigraph_inj, epigraph_inj]
  exact and_congr Iff.rfl eq_comm

/-- Epi-convergence holds if and only if $g \le e\text{-}\liminf_k f^k$ and
$e\text{-}\limsup_k f^k \le g$. -/
theorem tendstoEpi_iff_le_eLiminf_and_eLimsup_le {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → EReal} {g : X → EReal} :
    TendstoEpi f g ↔ g ≤ eLiminf f ∧ eLimsup f ≤ g := by
  rw [tendstoEpi_iff_tendstoPK_epigraph, tendstoPK_iff_subset,
    ← le_eLiminf_iff_subset_epigraph, ← eLimsup_le_iff_epigraph_subset]

/-- Every upper hypo-limit is upper semicontinuous; hence any hypo-limit $g$ of $f^k$ is upper
semicontinuous. -/
theorem TendstoHypo.upperSemicontinuous {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → EReal} {g : X → EReal} (hf : TendstoHypo f g) :
    UpperSemicontinuous g := by
  have hclosed : IsClosed (hypograph g) := by
    rw [← (tendstoHypo_iff_tendstoPK_hypograph.mp hf).1]
    exact TopologicalSpace.isClosed_seqSetLimsup _
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro a
  rcases eq_top_or_lt_top a with rfl | hatop
  · have : g ⁻¹' Ici (⊤ : EReal) = ⋂ n : ℕ, {x | ((n : ℝ) : EReal) ≤ g x} := by
      ext x
      simp only [mem_preimage, mem_Ici, top_le_iff, mem_iInter, mem_ofPred_eq]
      refine ⟨fun h n ↦ by simp [h], fun h ↦ ?_⟩
      by_contra hne
      rcases eq_bot_or_bot_lt (g x) with hbot | hbot
      · have h0 : (((0 : ℕ) : ℝ) : EReal) ≤ (⊥ : EReal) := hbot ▸ h 0
        exact (EReal.bot_lt_coe ((0 : ℕ) : ℝ)).not_ge h0
      · lift g x to ℝ using ⟨hne, hbot.ne'⟩ with r
        obtain ⟨K, hK⟩ := exists_nat_gt r
        have hKc : ((K : ℝ) : EReal) ≤ (r : EReal) := by exact_mod_cast h K
        exact hK.not_ge (EReal.coe_le_coe_iff.mp hKc)
    rw [this]
    exact isClosed_iInter fun n ↦ hclosed.preimage (Continuous.prodMk_left (n : ℝ))
  · rcases eq_bot_or_bot_lt a with rfl | habot
    · simp
    · lift a to ℝ using ⟨hatop.ne, habot.ne'⟩ with r
      exact hclosed.preimage (Continuous.prodMk_left r)

/-- Any epi-limit $g$ of $f^k$ is lower semicontinuous. -/
theorem TendstoEpi.lowerSemicontinuous {X : Type*} [TopologicalSpace X]
    {f : ℕ → X → EReal} {g : X → EReal} (hf : TendstoEpi f g) :
    LowerSemicontinuous g := by
  have hneg : UpperSemicontinuous (fun x ↦ -g x) :=
    (tendstoEpi_iff_tendstoHypo_neg.mp hf).upperSemicontinuous
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  have heq : g ⁻¹' Iic a = (fun x ↦ -g x) ⁻¹' Ici (-a) := by
    ext x
    simp
  rw [heq]
  exact hneg.isClosed_preimage (-a)

/-- On a first-countable space, any continuous limit $g$ of $f^k \xrightarrow{c} g$ into a regular
space (in particular `EReal` or `ℝ`) is continuous. -/
theorem TendstoCont.continuous {X α : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace α] [RegularSpace α] {f : ℕ → X → α} {g : X → α} (hf : TendstoCont f g) :
    Continuous g := by
  rw [continuous_iff_seqContinuous]
  intro u x hux
  rw [tendsto_iff_forall_eventually_mem]
  intro V hV
  obtain ⟨W, ⟨hW_nhds, hW_closed⟩, hWV⟩ := (closed_nhds_basis (g x)).mem_iff.mp hV
  suffices hevW : ∀ᶠ n in atTop, g (u n) ∈ W from hevW.mono fun _ hn ↦ hWV hn
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hstep : ∀ (j m : ℕ), ∃ n > m, g (u n) ∉ W := fun _ m ↦ by
    obtain ⟨n, hn, hnw⟩ := frequently_atTop.mp hnot (m + 1)
    exact ⟨n, Nat.lt_of_succ_le hn, hnw⟩
  have h0 : ∃ n, g (u n) ∉ W := by
    obtain ⟨n, -, hnw⟩ := frequently_atTop.mp hnot 0
    exact ⟨n, hnw⟩
  let φ : ℕ → ℕ := Nat.rec h0.choose fun j prev ↦ (hstep (j + 1) prev).choose
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun j ↦ (hstep (j + 1) (φ j)).choose_spec.1
  have hφ_notW : ∀ j, g (u (φ j)) ∉ W := fun j ↦ by
    cases j with
    | zero => exact h0.choose_spec
    | succ m => exact (hstep (m + 1) (φ m)).choose_spec.2
  have hex_k : ∀ j : ℕ, ∃ k ≥ j, f k (u (φ j)) ∉ W := fun j ↦ by
    have htend := hf (u (φ j)) (fun _ ↦ u (φ j)) tendsto_const_nhds
    have hev := htend.eventually (hW_closed.isOpen_compl.mem_nhds (hφ_notW j))
    obtain ⟨M, hM⟩ := eventually_atTop.mp hev
    exact ⟨max j M, le_max_left j M, hM _ (le_max_right j M)⟩
  let ψ : ℕ → ℕ := Nat.rec (hex_k 0).choose fun j prev ↦ (hex_k (max (j + 1) (prev + 1))).choose
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun j ↦
    lt_of_lt_of_le (Nat.lt_succ_self (ψ j))
      ((le_max_right (j + 1) (ψ j + 1)).trans (hex_k (max (j + 1) (ψ j + 1))).choose_spec.1)
  have hψ_notW : ∀ j, f (ψ j) (u (φ (if j = 0 then 0 else max j (ψ (j - 1) + 1)))) ∉ W :=
    fun j ↦ by
      cases j with
      | zero => exact (hex_k 0).choose_spec.2
      | succ m => exact (hex_k (max (m + 1) (ψ m + 1))).choose_spec.2
  let w : ℕ → X := fun j ↦ u (φ (if j = 0 then 0 else max j (ψ (j - 1) + 1)))
  have hw_tendsto : Tendsto w atTop (𝓝 x) := by
    have hidx : Tendsto (fun j : ℕ ↦ if j = 0 then 0 else max j (ψ (j - 1) + 1)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      refine fun b ↦ ⟨b + 1, fun j hj ↦ ?_⟩
      have hj0 : j ≠ 0 := by omega
      simp only [hj0, ↓reduceIte]
      exact (Nat.le_succ b).trans (hj.trans (le_max_left _ _))
    exact hux.comp (hφ_mono.tendsto_atTop.comp hidx)
  obtain ⟨xk, hxk, hxk_sub⟩ := extend_subseq_tendsto hψ_mono hw_tendsto
  have hlim := (hf x xk hxk).comp hψ_mono.tendsto_atTop
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hlim.eventually hW_nhds)
  have hmem : f (ψ J) (w J) ∈ W := by simpa [Function.comp_def, hxk_sub J] using hJ J le_rfl
  exact hψ_notW J hmem

/-- On a first-countable space, if $f^k \xrightarrow{h} g$, then every point $x$ admits a recovery
sequence $x^k \to x$ with $f^k(x^k) \to g(x)$. -/
theorem TendstoHypo.exists_tendsto {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : ℕ → X → EReal} {g : X → EReal} (hf : TendstoHypo f g) (x : X) :
    ∃ xk : ℕ → X, Tendsto xk atTop (𝓝 x) ∧ Tendsto (fun k ↦ f k (xk k)) atTop (𝓝 (g x)) := by
  obtain ⟨hle, hge⟩ := tendstoHypo_iff_le_hLiminf_and_hLimsup_le.mp hf
  obtain ⟨xk, hxk, hinf⟩ := le_hLiminf_iff.mp hle x
  have hsup := hLimsup_le_iff.mp hge x xk hxk
  exact ⟨xk, hxk, tendsto_of_le_liminf_of_limsup_le hinf hsup⟩

/-- On a first-countable space, if $f^k \xrightarrow{e} g$, then every point $x$ admits a recovery
sequence $x^k \to x$ with $f^k(x^k) \to g(x)$. -/
theorem TendstoEpi.exists_tendsto {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : ℕ → X → EReal} {g : X → EReal} (hf : TendstoEpi f g) (x : X) :
    ∃ xk : ℕ → X, Tendsto xk atTop (𝓝 x) ∧ Tendsto (fun k ↦ f k (xk k)) atTop (𝓝 (g x)) := by
  obtain ⟨hle, hge⟩ := tendstoEpi_iff_le_eLiminf_and_eLimsup_le.mp hf
  obtain ⟨xk, hxk, hsup⟩ := eLimsup_le_iff.mp hge x
  have hinf := le_eLiminf_iff.mp hle x xk hxk
  exact ⟨xk, hxk, tendsto_of_le_liminf_of_limsup_le hinf hsup⟩

/-- On a first-countable space, continuous convergence of extended-real functions is equivalent to
$h\text{-}\limsup_k f^k \le g \le e\text{-}\liminf_k f^k$. -/
theorem tendstoCont_iff_hLimsup_le_and_le_eLiminf
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : ℕ → X → EReal} {g : X → EReal} :
    TendstoCont f g ↔ hLimsup f ≤ g ∧ g ≤ eLiminf f := by
  rw [tendstoCont_def, hLimsup_le_iff, le_eLiminf_iff]
  refine ⟨fun h ↦ ⟨fun x xk hxk ↦ (h x xk hxk).limsup_eq.le,
    fun x xk hxk ↦ (h x xk hxk).liminf_eq.ge⟩,
    fun ⟨hsup, hinf⟩ x xk hxk ↦
      tendsto_of_le_liminf_of_limsup_le (hinf x xk hxk) (hsup x xk hxk)⟩

/-- On a first-countable space, continuous convergence of extended-real functions is equivalent to
simultaneous hypo-convergence and epi-convergence. -/
theorem tendstoCont_iff_tendstoHypo_and_tendstoEpi
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : ℕ → X → EReal} {g : X → EReal} :
    TendstoCont f g ↔ TendstoHypo f g ∧ TendstoEpi f g := by
  rw [tendstoCont_iff_hLimsup_le_and_le_eLiminf, tendstoHypo_iff_le_hLiminf_and_hLimsup_le,
    tendstoEpi_iff_le_eLiminf_and_eLimsup_le]
  refine ⟨fun ⟨hsup, hinf⟩ ↦ ⟨⟨le_hLiminf_of_le_eLiminf hinf, hsup⟩,
    ⟨hinf, eLimsup_le_of_hLimsup_le hsup⟩⟩,
    fun ⟨⟨_, hsup⟩, ⟨hinf, _⟩⟩ ↦ ⟨hsup, hinf⟩⟩

/-- Continuous convergence holds if and only if $f^{k_j}(x^{k_j}) \to g(x)$ along every
subsequence $x^{k_j} \to x$. -/
theorem prop_c_convergence_subseq {X α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    {f : ℕ → X → α} {g : X → α} :
    TendstoCont f g ↔
      ∀ x : X, ∀ (φ : ℕ → ℕ) (u : ℕ → X), StrictMono φ → Tendsto u atTop (𝓝 x) →
        Tendsto (fun j ↦ f (φ j) (u j)) atTop (𝓝 (g x)) := by
  refine ⟨fun hf x φ u hφ hu ↦ ?_, fun h x xk hxk ↦ h x id xk strictMono_id hxk⟩
  obtain ⟨xk, hxk, hxk_sub⟩ := extend_subseq_tendsto hφ hu
  have hcomp := (hf x xk hxk).comp hφ.tendsto_atTop
  simpa [Function.comp_def, hxk_sub] using hcomp

/-- Subsequential characterization of $(h\text{-}\limsup_k f^k)(x) \le g(x)$ on first-countable
spaces. -/
theorem hLimsup_le_iff_subseq {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : ℕ → X → EReal} {g : X → EReal} {x : X} :
    hLimsup f x ≤ g x ↔
      ∀ (φ : ℕ → ℕ) (u : ℕ → X), StrictMono φ → Tendsto u atTop (𝓝 x) →
        limsup (fun j ↦ f (φ j) (u j)) atTop ≤ g x := by
  rw [hLimsup_apply_le_iff]
  refine ⟨fun h φ u hφ hu ↦ ?_, fun h xk hxk ↦ h id xk strictMono_id hxk⟩
  obtain ⟨xk, hxk, hxk_sub⟩ := extend_subseq_tendsto hφ hu
  have hle : limsup (fun j ↦ f (φ j) (xk (φ j))) atTop ≤ limsup (fun k ↦ f k (xk k)) atTop :=
    hφ.tendsto_atTop.limsup_comp_le_limsup (u := fun k ↦ f k (xk k))
  simpa [hxk_sub] using hle.trans (h xk hxk)

/-- Subsequential characterization of $g \le e\text{-}\liminf_k f^k$ on first-countable spaces. -/
theorem le_eLiminf_iff_subseq {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : ℕ → X → EReal} {g : X → EReal} :
    g ≤ eLiminf f ↔
      ∀ x : X, ∀ (φ : ℕ → ℕ) (u : ℕ → X), StrictMono φ → Tendsto u atTop (𝓝 x) →
        g x ≤ liminf (fun j ↦ f (φ j) (u j)) atTop := by
  rw [le_eLiminf_iff]
  refine ⟨fun h x φ u hφ hu ↦ ?_, fun h x xk hxk ↦ h x id xk strictMono_id hxk⟩
  obtain ⟨xk, hxk, hxk_sub⟩ := extend_subseq_tendsto hφ hu
  have hle : liminf (fun k ↦ f k (xk k)) atTop ≤ liminf (fun j ↦ f (φ j) (xk (φ j))) atTop :=
    hφ.tendsto_atTop.liminf_le_liminf_comp (u := fun k ↦ f k (xk k))
  simpa [hxk_sub] using (h x xk hxk).trans hle

/-- On first-countable topological spaces, the epigraph lower epi-limit agrees with
`TauCeti.gammaLiminf`. -/
theorem eLiminf_eq_gammaLiminf {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (f : ℕ → X → EReal) :
    eLiminf f = TauCeti.gammaLiminf f := by
  funext x
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu, hle⟩ := TauCeti.exists_tendsto_liminf_le_gammaLiminf f x
    exact ((isLeast_eLiminf f x).2 ⟨u, hu, rfl⟩).trans hle
  · obtain ⟨u, hu, heq⟩ := (isLeast_eLiminf f x).1
    rw [← heq]
    exact TauCeti.gammaLiminf_le_liminf hu

/-- On first-countable topological spaces, the epigraph upper epi-limit agrees with
`TauCeti.gammaLimsup`. -/
theorem eLimsup_eq_gammaLimsup {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (f : ℕ → X → EReal) :
    eLimsup f = TauCeti.gammaLimsup f := by
  funext x
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu, hle⟩ := TauCeti.exists_tendsto_limsup_le_gammaLimsup f x
    exact ((isLeast_eLimsup f x).2 ⟨u, hu, rfl⟩).trans hle
  · obtain ⟨u, hu, heq⟩ := (isLeast_eLimsup f x).1
    rw [← heq]
    exact TauCeti.gammaLimsup_le_limsup hu

/-- On first-countable topological spaces, epigraph epi-convergence `TendstoEpi f g` is
equivalent to sequential Γ-convergence `TauCeti.TendstoGamma f g`. -/
theorem tendstoEpi_iff_tendstoGamma {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {f : ℕ → X → EReal} {g : X → EReal} :
    TendstoEpi f g ↔ TauCeti.TendstoGamma f g := by
  rw [tendstoEpi_iff, TauCeti.tendstoGamma_iff_gammaLiminf_eq_and_gammaLimsup_eq,
    ← eLiminf_eq_gammaLiminf, ← eLimsup_eq_gammaLimsup]
  exact and_congr Iff.rfl eq_comm

end Papers.arxiv_2608_25789
