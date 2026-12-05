module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Chun Hei Michael Shiu,
"Counterexample to a Proposed Capacity Characterization of the Relay Channel",
arXiv:2609.18727 (v1), https://arxiv.org/abs/2609.18727v1.
Original paper copyright (c) 2026 Chun Hei Michael Shiu, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2609_18727/README.md.
-/

public import Papers.arxiv_2609_18727.PMFInfoCalculus
public import Papers.arxiv_2609_18727.RelayChannelDefs

/-!
# Proposed Compress-Forward / Decode-Forward Capacity and Relaxed CF Optimization

Formalization of the single-letter decode-forward and compress-forward quantities from Section 2
and Theorem 1, together with the relaxed compress-forward optimization
problem $I^*$ from Section 3.3 (Eqs. (7)–(9), lines 339–345), of Chun Hei Michael Shiu,
*"Counterexample to a Proposed Capacity Characterization of the Relay Channel"*
(`arXiv:2609.18727v1`), under standard Lean axioms.

Re-exports `PMFInfoCalculus` and `RelayChannelDefs`.

## Source correspondence

In `main.tex`:
- Section 2 (lines 141–188): `CompressForwardTriplet`, `forwardRelayChannel`, `IsIndependent`,
  `IsCorrelated`, `bayesCompressionKernel`, `forwardCompressionKernel`, `cfCompressionKernel`,
  `relayCompressionJointPMF`, `forwardJointPMF`, `cfJointPMF`, `uncoordinatedCFFeasibleSet`,
  `coordinatedCFFeasibleSet`.
- Theorem 1 (`\label{thm: main thm}`, lines 190–208): `relaySingleLetterPMF`, `decodeForwardRate`,
  `uncoordinatedCFRate`, `coordinatedCFRate`, `proposedCapacity`, `proposedCapacitySup`,
  `SatisfiesProposedCapacityCharacterization`.
- Section 3.3 (Eqs. (7)–(9), lines 326–345): `IsRelaxedCFFeasible`, `relaxedCFFeasibleSet`,
  `relaxedCFRate`, `uncoordinatedCFRate_le_relaxedCFRate`, `coordinatedCFRate_le_relaxedCFRate`,
  `relaxedCFRate_le_of_forall_le`, `uncoordinatedCFRate_le_of_relaxation`,
  `coordinatedCFRate_le_of_relaxation`.

## Formalization notes

Lines 154 and 172–173 of `main.tex` contain summation-index typos
transcribed from `[pon26]`; `forwardRelayChannel` and `bayesCompressionKernel` formalize the
well-defined normalized conditional PMFs, and the relaxation upper bounds hold for every
conditional compression kernel `K : Yr → Xr → PMF Yhat`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_18727

/-! ### Compress-forward triplets, decode-forward rate, and Theorem 1 proposed capacity -/

section ProposedCapacityCharacterization

attribute [local instance] Classical.propDecidable

variable {Xs Xr Yr Yd Yhat : Type*}

/-- Single-letter 4-tuple joint distribution
$p(x_s, x_r, y_r, y_d) = p(x_s, x_r) \cdot p(y_r, y_d \mid x_s, x_r)$. -/
def relaySingleLetterPMF (p : PMF (Xs × Xr)) (W : DiscreteRelayChannel Xs Xr Yr Yd) :
    PMF (Xs × Xr × Yr × Yd) :=
  p.bind fun ⟨xs, xr⟩ ↦ (W (xs, xr)).map fun ⟨yr, yd⟩ ↦ (xs, xr, yr, yd)

/-- Definitional unfolding of `relaySingleLetterPMF`. -/
lemma relaySingleLetterPMF_def (p : PMF (Xs × Xr)) (W : DiscreteRelayChannel Xs Xr Yr Yd) :
    relaySingleLetterPMF p W =
      p.bind fun ⟨xs, xr⟩ ↦ (W (xs, xr)).map fun ⟨yr, yd⟩ ↦ (xs, xr, yr, yd) := by rfl

/-- Pointwise evaluation of `relaySingleLetterPMF p W` at `(xs, xr, yr, yd)`. -/
@[simp, grind =]
theorem relaySingleLetterPMF_apply (p : PMF (Xs × Xr)) (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (xs : Xs) (xr : Xr) (yr : Yr) (yd : Yd) :
    relaySingleLetterPMF p W (xs, xr, yr, yd) = p (xs, xr) * W (xs, xr) (yr, yd) := by
  rw [relaySingleLetterPMF_def, PMF.bind_apply, tsum_eq_single (xs, xr)]
  · rw [PMF.map_apply, tsum_eq_single (yr, yd)]
    · simp
    · rintro ⟨yr', yd'⟩ hne; simp [Prod.ext_iff] at hne ⊢; tauto
  · rintro ⟨xs', xr'⟩ hne
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    rintro ⟨yr', yd'⟩; simp [Prod.ext_iff] at hne ⊢; tauto

/-- Input marginal $(X_s, X_r)$ of `relaySingleLetterPMF p W` equals `p`. -/
@[simp, grind =]
theorem map_input_relaySingleLetterPMF (p : PMF (Xs × Xr))
    (W : DiscreteRelayChannel Xs Xr Yr Yd) :
    (relaySingleLetterPMF p W).map (fun ω ↦ (ω.1, ω.2.1)) = p := by
  rw [relaySingleLetterPMF_def, PMF.map_bind]
  have hrow : (fun x : Xs × Xr ↦ ((W (x.1, x.2)).map
      (fun y : Yr × Yd ↦ (x.1, x.2, y.1, y.2))).map (fun ω ↦ (ω.1, ω.2.1))) = PMF.pure := by
    funext ⟨xs, xr⟩
    rw [PMF.map_comp, show (fun ω : Xs × Xr × Yr × Yd ↦ (ω.1, ω.2.1)) ∘
      (fun y : Yr × Yd ↦ (xs, xr, y.1, y.2)) = Function.const (Yr × Yd) (xs, xr) from rfl,
      PMF.map_const]
  rw [hrow, PMF.bind_pure]

/-- Decode-forward rate $R_{\mathrm{DF}} := \sup_{p(x_s, x_r)} \min\{I(X_s; Y_r \mid X_r),
I(X_s, X_r; Y_d)\}$. -/
def decodeForwardRate [Fintype Xs] [Fintype Xr] [Fintype Yr] [Fintype Yd]
    (W : DiscreteRelayChannel Xs Xr Yr Yd) : ℝ :=
  sSup (Set.range fun p : PMF (Xs × Xr) ↦
    min (pmfCondMutualInfo (relaySingleLetterPMF p W) (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1)
          (fun ω ↦ ω.2.1))
        (pmfMutualInfo (relaySingleLetterPMF p W) (fun ω ↦ (ω.1, ω.2.1)) (fun ω ↦ ω.2.2.2)))

/-- Definitional unfolding of `decodeForwardRate`. -/
lemma decodeForwardRate_def [Fintype Xs] [Fintype Xr] [Fintype Yr] [Fintype Yd]
    (W : DiscreteRelayChannel Xs Xr Yr Yd) :
    decodeForwardRate W = sSup (Set.range fun p : PMF (Xs × Xr) ↦
      min (pmfCondMutualInfo (relaySingleLetterPMF p W) (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1)
            (fun ω ↦ ω.2.1))
          (pmfMutualInfo (relaySingleLetterPMF p W) (fun ω ↦ (ω.1, ω.2.1))
            (fun ω ↦ ω.2.2.2))) := by rfl

/-- The decode-forward objective range is bounded above by $\log_2 |\mathcal Y_d|$. -/
theorem bddAbove_range_decodeForwardObj [Fintype Xs] [Fintype Xr] [Fintype Yr] [Fintype Yd]
    (W : DiscreteRelayChannel Xs Xr Yr Yd) :
    BddAbove (Set.range fun p : PMF (Xs × Xr) ↦
      min (pmfCondMutualInfo (relaySingleLetterPMF p W) (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1)
            (fun ω ↦ ω.2.1))
          (pmfMutualInfo (relaySingleLetterPMF p W) (fun ω ↦ (ω.1, ω.2.1)) (fun ω ↦ ω.2.2.2))) :=
  ⟨Real.logb 2 (Fintype.card Yd), by
    rintro _ ⟨p, rfl⟩
    exact (min_le_right _ _).trans
      ((pmfMutualInfo_le_right _ _ _).trans (pmfRVEntropy_le_logb_card _ _))⟩

/-- Pointwise upper bound on `decodeForwardRate W` when every input law `p` satisfies `≤ B`. -/
theorem decodeForwardRate_le_of_forall_le [Fintype Xs] [Fintype Xr] [Fintype Yr] [Fintype Yd]
    (W : DiscreteRelayChannel Xs Xr Yr Yd) {B : ℝ} (hB0 : 0 ≤ B)
    (h : ∀ p : PMF (Xs × Xr),
      min (pmfCondMutualInfo (relaySingleLetterPMF p W) (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1)
            (fun ω ↦ ω.2.1))
          (pmfMutualInfo (relaySingleLetterPMF p W) (fun ω ↦ (ω.1, ω.2.1))
            (fun ω ↦ ω.2.2.2)) ≤ B) :
    decodeForwardRate W ≤ B := by
  rw [decodeForwardRate_def]
  exact Real.sSup_le (by rintro _ ⟨p, rfl⟩; exact h p) hB0

/-- A compress-forward (CF) distribution triplet
$\mathbf{p} = (p_{\mathrm{cf}}(x_s, x_r), p_{\mathrm{cf}}(y_r \mid \hat{y}_r, x_r),
p_{\mathrm{cf}}(\hat{y}_r \mid x_r)) \in \mathcal P_{\mathrm{cf}}$ with auxiliary
compression alphabet `Yhat`. -/
@[ext]
structure CompressForwardTriplet (Xs Xr Yr Yhat : Type*) where
  /-- Input distribution $p_{\mathrm{cf}}(x_s, x_r)$ over $\mathcal X_s \times \mathcal X_r$. -/
  pInput : PMF (Xs × Xr)
  /-- Reverse-compression channel $p_{\mathrm{cf}}(y_r \mid \hat{y}_r, x_r)$. -/
  pRev : Yhat → Xr → PMF Yr
  /-- Compression prior $p_{\mathrm{cf}}(\hat{y}_r \mid x_r)$. -/
  pPrior : Xr → PMF Yhat

/-- Forward relay channel $p_{\mathrm{for}}(y_r \mid \hat{y}_r, x_r)$: equals
$p(y_r \mid x_r) = \sum_{x_s, y_d} p_{\mathrm{cf}}(x_s \mid x_r) p(y_r, y_d \mid x_s, x_r)$ when
$p_{\mathrm{cf}}(x_r) \ne 0$, else `PMF.uniformFintype Yr`. The displayed denominator in
`main.tex` has a summation-index typo from `[pon26]` (summing over
$\hat{y}_r$ instead of $y_r$); this definition is the well-defined normalized conditional PMF, and
the relaxation bounds (`uncoordinatedCFRate_le_of_relaxation`, `coordinatedCFRate_le_of_relaxation`,
`relaxedCFRate`) hold for every conditional compression kernel `K : Yr → Xr → PMF Yhat`. -/
def forwardRelayChannel [Fintype Yr] [Nonempty Yr] (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (T : CompressForwardTriplet Xs Xr Yr Yhat) (_yhat : Yhat) (xr : Xr) : PMF Yr :=
  if hxr : T.pInput.map Prod.snd xr ≠ 0 then
    ((T.pInput.fiberCond Prod.snd xr hxr).bind W).map Prod.fst
  else PMF.uniformFintype Yr

/-- Definitional unfolding of `forwardRelayChannel`. -/
lemma forwardRelayChannel_def [Fintype Yr] [Nonempty Yr] (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (T : CompressForwardTriplet Xs Xr Yr Yhat) (yhat : Yhat) (xr : Xr) :
    forwardRelayChannel W T yhat xr = if hxr : T.pInput.map Prod.snd xr ≠ 0 then
      ((T.pInput.fiberCond Prod.snd xr hxr).bind W).map Prod.fst else PMF.uniformFintype Yr := by
  rfl

/-- Independent condition $p_{\mathrm{cf}}(x_s, x_r) = p_{\mathrm{cf}}(x_s) p_{\mathrm{cf}}(x_r)$
defining $\mathcal P_{\mathrm{ind}}$. -/
@[expose] def CompressForwardTriplet.IsIndependent
    (T : CompressForwardTriplet Xs Xr Yr Yhat) : Prop :=
  ∀ xs xr, T.pInput (xs, xr) = (T.pInput.map Prod.fst xs) * (T.pInput.map Prod.snd xr)

/-- Definitional unfolding of `CompressForwardTriplet.IsIndependent`. -/
lemma CompressForwardTriplet.isIndependent_def (T : CompressForwardTriplet Xs Xr Yr Yhat) :
    T.IsIndependent = (∀ xs xr, T.pInput (xs, xr) =
      (T.pInput.map Prod.fst xs) * (T.pInput.map Prod.snd xr)) := by rfl

/-- Equivalence characterization of `CompressForwardTriplet.IsIndependent`. -/
@[simp, grind =]
theorem CompressForwardTriplet.isIndependent_iff {T : CompressForwardTriplet Xs Xr Yr Yhat} :
    T.IsIndependent ↔ ∀ xs xr,
      T.pInput (xs, xr) = (T.pInput.map Prod.fst xs) * (T.pInput.map Prod.snd xr) := by rfl

/-- Constructor for an independent compress-forward triplet from product input marginals. -/
@[expose] def CompressForwardTriplet.ofIndependent (pXs : PMF Xs) (pXr : PMF Xr)
    (pRev : Yhat → Xr → PMF Yr) (pPrior : Xr → PMF Yhat) :
    CompressForwardTriplet Xs Xr Yr Yhat where
  pInput := channelJointPMF pXs (fun _ ↦ pXr)
  pRev := pRev
  pPrior := pPrior

/-- Every triplet from `CompressForwardTriplet.ofIndependent` satisfies `IsIndependent`. -/
theorem CompressForwardTriplet.isIndependent_ofIndependent (pXs : PMF Xs) (pXr : PMF Xr)
    (pRev : Yhat → Xr → PMF Yr) (pPrior : Xr → PMF Yhat) :
    (CompressForwardTriplet.ofIndependent pXs pXr pRev pPrior).IsIndependent := by
  intro xs xr
  dsimp [CompressForwardTriplet.ofIndependent]
  rw [map_fst_channelJointPMF, map_snd_channelJointPMF, channelJointPMF_apply,
    channelOutputPMF_def, PMF.bind_const]

/-- Correlated condition $p_{\mathrm{cf}}(y_r \mid \hat{y}_r, x_r) =
p_{\mathrm{for}}(y_r \mid \hat{y}_r, x_r)$ defining $\mathcal P_{\mathrm{cor}}$. -/
@[expose] def CompressForwardTriplet.IsCorrelated [Fintype Yr] [Nonempty Yr]
    (W : DiscreteRelayChannel Xs Xr Yr Yd) (T : CompressForwardTriplet Xs Xr Yr Yhat) : Prop :=
  ∀ yhat xr, T.pRev yhat xr = forwardRelayChannel W T yhat xr

/-- Definitional unfolding of `CompressForwardTriplet.IsCorrelated`. -/
lemma CompressForwardTriplet.isCorrelated_def [Fintype Yr] [Nonempty Yr]
    (W : DiscreteRelayChannel Xs Xr Yr Yd) (T : CompressForwardTriplet Xs Xr Yr Yhat) :
    T.IsCorrelated W = (∀ yhat xr, T.pRev yhat xr = forwardRelayChannel W T yhat xr) := by rfl

/-- Equivalence characterization of `CompressForwardTriplet.IsCorrelated`. -/
@[simp, grind =]
theorem CompressForwardTriplet.isCorrelated_iff [Fintype Yr] [Nonempty Yr]
    {W : DiscreteRelayChannel Xs Xr Yr Yd} {T : CompressForwardTriplet Xs Xr Yr Yhat} :
    T.IsCorrelated W ↔ ∀ yhat xr, T.pRev yhat xr = forwardRelayChannel W T yhat xr := by rfl

/-- Constructor for a correlated compress-forward triplet setting `pRev` to the forward channel. -/
@[expose] def CompressForwardTriplet.ofCorrelated [Fintype Yr] [Nonempty Yr]
    (W : DiscreteRelayChannel Xs Xr Yr Yd) (pInput : PMF (Xs × Xr)) (pPrior : Xr → PMF Yhat) :
    CompressForwardTriplet Xs Xr Yr Yhat where
  pInput := pInput
  pRev := fun _ xr ↦ if hxr : pInput.map Prod.snd xr ≠ 0 then
    ((pInput.fiberCond Prod.snd xr hxr).bind W).map Prod.fst else PMF.uniformFintype Yr
  pPrior := pPrior

/-- Every triplet from `CompressForwardTriplet.ofCorrelated` satisfies `IsCorrelated`. -/
theorem CompressForwardTriplet.isCorrelated_ofCorrelated [Fintype Yr] [Nonempty Yr]
    (W : DiscreteRelayChannel Xs Xr Yr Yd) (pInput : PMF (Xs × Xr)) (pPrior : Xr → PMF Yhat) :
    (CompressForwardTriplet.ofCorrelated W pInput pPrior).IsCorrelated W := by
  intro _ _; rfl

/-- Bayes forward-compression channel $p(\hat{y}_r \mid y_r, x_r)$ obtained by conditioning
$(\hat{Y}_r, Y_r)$ given $X_r = x_r$ on $Y_r = y_r$. The displayed formulas for
$p_{\mathrm{for}}(\hat{y}_r \mid y_r, x_r)$ and $p_{\mathrm{cf}}(\hat{y}_r \mid y_r, x_r)$ in
`main.tex` have summation-index typos from `[pon26]` (summing over
$x_r$ and $y_r$ instead of normalizing over $\hat{y}_r'$); this definition is the well-defined
normalized conditional PMF, and the relaxation bounds (`uncoordinatedCFRate_le_of_relaxation`,
`coordinatedCFRate_le_of_relaxation`, `relaxedCFRate`) hold for every kernel
`K : Yr → Xr → PMF Yhat`. -/
def bayesCompressionKernel (prior : Xr → PMF Yhat) (rev : Yhat → Xr → PMF Yr)
    (yr : Yr) (xr : Xr) : PMF Yhat :=
  let joint : PMF (Yhat × Yr) :=
    (prior xr).bind fun yhat ↦ (rev yhat xr).map fun yr' ↦ (yhat, yr')
  if hyr : joint.map Prod.snd yr ≠ 0 then (joint.fiberCond Prod.snd yr hyr).map Prod.fst
  else prior xr

/-- Definitional unfolding of `bayesCompressionKernel`. -/
lemma bayesCompressionKernel_def (prior : Xr → PMF Yhat) (rev : Yhat → Xr → PMF Yr)
    (yr : Yr) (xr : Xr) :
    bayesCompressionKernel prior rev yr xr =
      let joint : PMF (Yhat × Yr) :=
        (prior xr).bind fun yhat ↦ (rev yhat xr).map fun yr' ↦ (yhat, yr')
      if hyr : joint.map Prod.snd yr ≠ 0 then (joint.fiberCond Prod.snd yr hyr).map Prod.fst
      else prior xr := by rfl

/-- Forward-compression channel $p_{\mathrm{for}}(\hat{y}_r \mid y_r, x_r)$. -/
def forwardCompressionKernel [Fintype Yr] [Nonempty Yr] (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (T : CompressForwardTriplet Xs Xr Yr Yhat) : Yr → Xr → PMF Yhat :=
  bayesCompressionKernel T.pPrior (forwardRelayChannel W T)

/-- Definitional unfolding of `forwardCompressionKernel`. -/
lemma forwardCompressionKernel_def [Fintype Yr] [Nonempty Yr]
    (W : DiscreteRelayChannel Xs Xr Yr Yd) (T : CompressForwardTriplet Xs Xr Yr Yhat) :
    forwardCompressionKernel W T =
      bayesCompressionKernel T.pPrior (forwardRelayChannel W T) := by rfl

/-- Compress-forward channel $p_{\mathrm{cf}}(\hat{y}_r \mid y_r, x_r)$ induced by `T.pRev`. -/
def cfCompressionKernel (T : CompressForwardTriplet Xs Xr Yr Yhat) : Yr → Xr → PMF Yhat :=
  bayesCompressionKernel T.pPrior T.pRev

/-- Definitional unfolding of `cfCompressionKernel`. -/
lemma cfCompressionKernel_def (T : CompressForwardTriplet Xs Xr Yr Yhat) :
    cfCompressionKernel T = bayesCompressionKernel T.pPrior T.pRev := by rfl

/-- 5-tuple joint distribution $p(x_s, x_r, y_r, \hat{y}_r, y_d) =
p(x_s, x_r) \cdot p(y_r, y_d \mid x_s, x_r) \cdot K(\hat{y}_r \mid y_r, x_r)$. -/
def relayCompressionJointPMF (pInput : PMF (Xs × Xr)) (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (K : Yr → Xr → PMF Yhat) : PMF (Xs × Xr × Yr × Yhat × Yd) :=
  pInput.bind fun ⟨xs, xr⟩ ↦ (W (xs, xr)).bind fun ⟨yr, yd⟩ ↦
    (K yr xr).map fun yhat ↦ (xs, xr, yr, yhat, yd)

/-- Definitional unfolding of `relayCompressionJointPMF`. -/
lemma relayCompressionJointPMF_def (pInput : PMF (Xs × Xr))
    (W : DiscreteRelayChannel Xs Xr Yr Yd) (K : Yr → Xr → PMF Yhat) :
    relayCompressionJointPMF pInput W K =
      pInput.bind fun ⟨xs, xr⟩ ↦ (W (xs, xr)).bind fun ⟨yr, yd⟩ ↦
        (K yr xr).map fun yhat ↦ (xs, xr, yr, yhat, yd) := by rfl

/-- Pointwise evaluation of `relayCompressionJointPMF pInput W K` at `(xs, xr, yr, yhat, yd)`. -/
@[simp, grind =]
theorem relayCompressionJointPMF_apply (pInput : PMF (Xs × Xr))
    (W : DiscreteRelayChannel Xs Xr Yr Yd) (K : Yr → Xr → PMF Yhat)
    (xs : Xs) (xr : Xr) (yr : Yr) (yhat : Yhat) (yd : Yd) :
    relayCompressionJointPMF pInput W K (xs, xr, yr, yhat, yd) =
      pInput (xs, xr) * (W (xs, xr) (yr, yd) * K yr xr yhat) := by
  rw [relayCompressionJointPMF_def, PMF.bind_apply, tsum_eq_single (xs, xr)]
  · congr 1
    rw [PMF.bind_apply, tsum_eq_single (yr, yd)]
    · congr 1
      rw [PMF.map_apply, tsum_eq_single yhat]
      · simp
      · intro yhat' hne; simp [hne.symm]
    · rintro ⟨yr', yd'⟩ hne
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro yhat'; simp [Prod.ext_iff] at hne ⊢; tauto
  · rintro ⟨xs', xr'⟩ hne
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
    rintro ⟨yr', yd'⟩
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro yhat'; simp [Prod.ext_iff] at hne ⊢; tauto

/-- Marginalizing out $\hat{Y}_r$ from `relayCompressionJointPMF pInput W K` recovers
`relaySingleLetterPMF pInput W`. -/
@[simp, grind =]
theorem map_dropYhat_relayCompressionJointPMF (pInput : PMF (Xs × Xr))
    (W : DiscreteRelayChannel Xs Xr Yr Yd) (K : Yr → Xr → PMF Yhat) :
    (relayCompressionJointPMF pInput W K).map (fun ω ↦ (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.2)) =
      relaySingleLetterPMF pInput W := by
  rw [relayCompressionJointPMF_def, relaySingleLetterPMF_def, PMF.map_bind]
  congr 1; funext ⟨xs, xr⟩
  rw [PMF.map_bind]
  have hinner : (fun y : Yr × Yd ↦ ((K y.1 xr).map (fun yhat ↦ (xs, xr, y.1, yhat, y.2))).map
      (fun ω ↦ (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.2))) =
      fun y : Yr × Yd ↦ PMF.pure (xs, xr, y.1, y.2) := by
    funext ⟨yr, yd⟩
    rw [PMF.map_comp, show (fun ω : Xs × Xr × Yr × Yhat × Yd ↦ (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.2)) ∘
      (fun yhat : Yhat ↦ (xs, xr, yr, yhat, yd)) = Function.const Yhat (xs, xr, yr, yd) from rfl,
      PMF.map_const]
  rw [hinner]; rfl

/-- 5-tuple joint distribution $p_{\mathrm{for}}(x_s, x_r, y_r, \hat{y}_r, y_d)$. -/
def forwardJointPMF [Fintype Yr] [Nonempty Yr] (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (T : CompressForwardTriplet Xs Xr Yr Yhat) : PMF (Xs × Xr × Yr × Yhat × Yd) :=
  relayCompressionJointPMF T.pInput W (forwardCompressionKernel W T)

/-- Definitional unfolding of `forwardJointPMF`. -/
lemma forwardJointPMF_def [Fintype Yr] [Nonempty Yr] (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (T : CompressForwardTriplet Xs Xr Yr Yhat) :
    forwardJointPMF W T =
      relayCompressionJointPMF T.pInput W (forwardCompressionKernel W T) := by rfl

/-- 5-tuple joint distribution $p_{\mathrm{cf}}(x_s, x_r, y_r, \hat{y}_r, y_d)$. -/
def cfJointPMF (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (T : CompressForwardTriplet Xs Xr Yr Yhat) : PMF (Xs × Xr × Yr × Yhat × Yd) :=
  relayCompressionJointPMF T.pInput W (cfCompressionKernel T)

/-- Definitional unfolding of `cfJointPMF`. -/
lemma cfJointPMF_def (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (T : CompressForwardTriplet Xs Xr Yr Yhat) :
    cfJointPMF W T = relayCompressionJointPMF T.pInput W (cfCompressionKernel T) := by rfl

/-- Under `IsCorrelated W T`, `cfCompressionKernel T = forwardCompressionKernel W T`. -/
theorem cfCompressionKernel_eq_forwardCompressionKernel_of_isCorrelated
    [Fintype Yr] [Nonempty Yr] {W : DiscreteRelayChannel Xs Xr Yr Yd}
    {T : CompressForwardTriplet Xs Xr Yr Yhat} (hcor : T.IsCorrelated W) :
    cfCompressionKernel T = forwardCompressionKernel W T := by
  rw [cfCompressionKernel_def, forwardCompressionKernel_def,
    show T.pRev = forwardRelayChannel W T from funext₂ hcor]

/-- Under `IsCorrelated W T`, `cfJointPMF W T = forwardJointPMF W T`. -/
theorem cfJointPMF_eq_forwardJointPMF_of_isCorrelated [Fintype Yr] [Nonempty Yr]
    {W : DiscreteRelayChannel Xs Xr Yr Yd} {T : CompressForwardTriplet Xs Xr Yr Yhat}
    (hcor : T.IsCorrelated W) : cfJointPMF W T = forwardJointPMF W T := by
  rw [cfJointPMF_def, forwardJointPMF_def,
    cfCompressionKernel_eq_forwardCompressionKernel_of_isCorrelated hcor]

section RelaxedCF

variable [Fintype Xr] [Fintype Yr] [Fintype Yd]

/-- Feasibility predicate for the relaxed compress-forward problem $I^*$:
$I(\hat{Y}_r; Y_r \mid X_r) \le I(\hat{Y}_r, X_r; Y_d)$ under
`relayCompressionJointPMF pInput W K`. -/
def IsRelaxedCFFeasible [Fintype Yhat] (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (pInput : PMF (Xs × Xr)) (K : Yr → Xr → PMF Yhat) : Prop :=
  pmfCondMutualInfo (relayCompressionJointPMF pInput W K)
      (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) ≤
    pmfMutualInfo (relayCompressionJointPMF pInput W K)
      (fun ω ↦ (ω.2.2.2.1, ω.2.1)) (fun ω ↦ ω.2.2.2.2)

/-- Definitional unfolding of `IsRelaxedCFFeasible`. -/
lemma isRelaxedCFFeasible_def [Fintype Yhat] (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (pInput : PMF (Xs × Xr)) (K : Yr → Xr → PMF Yhat) :
    IsRelaxedCFFeasible W pInput K = (pmfCondMutualInfo (relayCompressionJointPMF pInput W K)
        (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) ≤
      pmfMutualInfo (relayCompressionJointPMF pInput W K)
        (fun ω ↦ (ω.2.2.2.1, ω.2.1)) (fun ω ↦ ω.2.2.2.2)) := by rfl

/-- Equivalence characterization of `IsRelaxedCFFeasible`. -/
@[simp, grind =]
theorem isRelaxedCFFeasible_iff [Fintype Yhat] {W : DiscreteRelayChannel Xs Xr Yr Yd}
    {pInput : PMF (Xs × Xr)} {K : Yr → Xr → PMF Yhat} :
    IsRelaxedCFFeasible W pInput K ↔ pmfCondMutualInfo (relayCompressionJointPMF pInput W K)
        (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) ≤
      pmfMutualInfo (relayCompressionJointPMF pInput W K)
        (fun ω ↦ (ω.2.2.2.1, ω.2.1)) (fun ω ↦ ω.2.2.2.2) := by rfl

/-- Feasible set of `(pInput, K)` pairs for the relaxed compress-forward problem $I^*$. -/
@[expose] def relaxedCFFeasibleSet (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (Yhat : Type*) [Fintype Yhat] : Set (PMF (Xs × Xr) × (Yr → Xr → PMF Yhat)) :=
  {pK | IsRelaxedCFFeasible W pK.1 pK.2}

/-- Definitional unfolding of `relaxedCFFeasibleSet`. -/
lemma relaxedCFFeasibleSet_def (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (Yhat : Type*) [Fintype Yhat] :
    relaxedCFFeasibleSet W Yhat = {pK | IsRelaxedCFFeasible W pK.1 pK.2} := by rfl

/-- Membership characterization for `relaxedCFFeasibleSet`. -/
@[simp, grind =]
theorem mem_relaxedCFFeasibleSet_iff [Fintype Yhat]
    {W : DiscreteRelayChannel Xs Xr Yr Yd} {pK : PMF (Xs × Xr) × (Yr → Xr → PMF Yhat)} :
    pK ∈ relaxedCFFeasibleSet W Yhat ↔ IsRelaxedCFFeasible W pK.1 pK.2 := by rfl

variable [Fintype Xs]

/-- Optimal value $I^*$ of the relaxed compress-forward problem:
$\sup_{(p_1, K) \in \mathcal F_{\mathrm{rel}}} I(X_s; \hat{Y}_r, Y_d \mid X_r)$. -/
def relaxedCFRate (W : DiscreteRelayChannel Xs Xr Yr Yd) (Yhat : Type*) [Fintype Yhat] : ℝ :=
  sSup ((fun pK : PMF (Xs × Xr) × (Yr → Xr → PMF Yhat) ↦
    pmfCondMutualInfo (relayCompressionJointPMF pK.1 W pK.2)
      (fun ω ↦ ω.1) (fun ω ↦ (ω.2.2.2.1, ω.2.2.2.2)) (fun ω ↦ ω.2.1)) ''
    relaxedCFFeasibleSet W Yhat)

/-- Definitional unfolding of `relaxedCFRate`. -/
lemma relaxedCFRate_def (W : DiscreteRelayChannel Xs Xr Yr Yd) (Yhat : Type*) [Fintype Yhat] :
    relaxedCFRate W Yhat = sSup ((fun pK : PMF (Xs × Xr) × (Yr → Xr → PMF Yhat) ↦
      pmfCondMutualInfo (relayCompressionJointPMF pK.1 W pK.2)
        (fun ω ↦ ω.1) (fun ω ↦ (ω.2.2.2.1, ω.2.2.2.2)) (fun ω ↦ ω.2.1)) ''
      relaxedCFFeasibleSet W Yhat) := by rfl

omit [Fintype Yr] in
private lemma pmfCondMutualInfo_xs_le_logb_card [Fintype Yhat]
    (W : DiscreteRelayChannel Xs Xr Yr Yd) (pInput : PMF (Xs × Xr)) (K : Yr → Xr → PMF Yhat) :
    pmfCondMutualInfo (relayCompressionJointPMF pInput W K)
      (fun ω ↦ ω.1) (fun ω ↦ (ω.2.2.2.1, ω.2.2.2.2)) (fun ω ↦ ω.2.1) ≤
      Real.logb 2 (Fintype.card Xs) := by
  have h1 : pmfCondMutualInfo (relayCompressionJointPMF pInput W K)
      (fun ω ↦ ω.1) (fun ω ↦ (ω.2.2.2.1, ω.2.2.2.2)) (fun ω ↦ ω.2.1) ≤
      pmfCondEntropy (relayCompressionJointPMF pInput W K) (fun ω ↦ ω.1) (fun ω ↦ ω.2.1) := by
    rw [pmfCondMutualInfo_def]
    linarith [pmfCondEntropy_nonneg (relayCompressionJointPMF pInput W K)
      (fun ω ↦ ω.1) (fun ω ↦ ((ω.2.2.2.1, ω.2.2.2.2), ω.2.1))]
  exact h1.trans ((pmfCondEntropy_le_pmfRVEntropy _ _ _).trans (pmfRVEntropy_le_logb_card _ _))

/-- The relaxed compress-forward objective image is bounded above by $\log_2 |\mathcal X_s|$. -/
theorem bddAbove_relaxedCFObj (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (Yhat : Type*) [Fintype Yhat] :
    BddAbove ((fun pK : PMF (Xs × Xr) × (Yr → Xr → PMF Yhat) ↦
      pmfCondMutualInfo (relayCompressionJointPMF pK.1 W pK.2)
        (fun ω ↦ ω.1) (fun ω ↦ (ω.2.2.2.1, ω.2.2.2.2)) (fun ω ↦ ω.2.1)) ''
      relaxedCFFeasibleSet W Yhat) :=
  ⟨Real.logb 2 (Fintype.card Xs), by
    rintro _ ⟨pK, _, rfl⟩; exact pmfCondMutualInfo_xs_le_logb_card W pK.1 pK.2⟩

/-- The relaxed compress-forward optimal value $I^*$ is nonnegative. -/
theorem relaxedCFRate_nonneg (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (Yhat : Type*) [Fintype Yhat] : 0 ≤ relaxedCFRate W Yhat := by
  rw [relaxedCFRate_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ pmfCondMutualInfo_nonneg _ _ _ _

/-- Pointwise upper bound on `relaxedCFRate W Yhat` when every relaxed-feasible `(pInput, K)`
satisfies the bound `B ≥ 0`. -/
theorem relaxedCFRate_le_of_forall_le [Fintype Yhat]
    (W : DiscreteRelayChannel Xs Xr Yr Yd) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ (pInput : PMF (Xs × Xr)) (K : Yr → Xr → PMF Yhat),
      IsRelaxedCFFeasible W pInput K →
      pmfCondMutualInfo (relayCompressionJointPMF pInput W K)
        (fun ω ↦ ω.1) (fun ω ↦ (ω.2.2.2.1, ω.2.2.2.2)) (fun ω ↦ ω.2.1) ≤ B) :
    relaxedCFRate W Yhat ≤ B := by
  rw [relaxedCFRate_def]
  refine Real.sSup_le ?_ hB0
  rintro _ ⟨⟨pInput, K⟩, hmem, rfl⟩
  exact hB pInput K (mem_relaxedCFFeasibleSet_iff.mp hmem)

end RelaxedCF

section FeasibleSetsAndRates

variable [Fintype Xr] [Fintype Yr] [Nonempty Yr] [Fintype Yd]

/-- Membership predicate for the uncoordinated-CF feasible set $\mathcal P_{\mathrm{ind-feasible}}$:
$\mathbf{p} \in \mathcal P_{\mathrm{ind}}$, $H_{\mathrm{cf}}(Y_r \mid X_r) \ge
H_{\mathrm{for}}(Y_r \mid X_r)$, and $I_{\mathrm{cf}}(\hat{Y}_r; Y_r \mid X_r) <
I_{\mathrm{cf}}(X_r; Y_d)$. -/
def IsUncoordinatedCFFeasible [Fintype Yhat] (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (T : CompressForwardTriplet Xs Xr Yr Yhat) : Prop :=
  T.IsIndependent ∧
    pmfCondEntropy (forwardJointPMF W T) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) ≤
      pmfCondEntropy (cfJointPMF W T) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) ∧
    pmfCondMutualInfo (cfJointPMF W T) (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) <
      pmfMutualInfo (cfJointPMF W T) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2)

/-- Definitional unfolding of `IsUncoordinatedCFFeasible`. -/
lemma isUncoordinatedCFFeasible_def [Fintype Yhat] (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (T : CompressForwardTriplet Xs Xr Yr Yhat) :
    IsUncoordinatedCFFeasible W T = (T.IsIndependent ∧
      pmfCondEntropy (forwardJointPMF W T) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) ≤
        pmfCondEntropy (cfJointPMF W T) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) ∧
      pmfCondMutualInfo (cfJointPMF W T) (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) <
        pmfMutualInfo (cfJointPMF W T) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2)) := by rfl

/-- Equivalence characterization of `IsUncoordinatedCFFeasible`. -/
@[simp, grind =]
theorem isUncoordinatedCFFeasible_iff [Fintype Yhat] {W : DiscreteRelayChannel Xs Xr Yr Yd}
    {T : CompressForwardTriplet Xs Xr Yr Yhat} :
    IsUncoordinatedCFFeasible W T ↔ T.IsIndependent ∧
      pmfCondEntropy (forwardJointPMF W T) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) ≤
        pmfCondEntropy (cfJointPMF W T) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) ∧
      pmfCondMutualInfo (cfJointPMF W T) (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) <
        pmfMutualInfo (cfJointPMF W T) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2) := by rfl

/-- Uncoordinated-CF feasible set $\mathcal P_{\mathrm{ind-feasible}}$. -/
@[expose] def uncoordinatedCFFeasibleSet (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (Yhat : Type*) [Fintype Yhat] : Set (CompressForwardTriplet Xs Xr Yr Yhat) :=
  {T | IsUncoordinatedCFFeasible W T}

/-- Definitional unfolding of `uncoordinatedCFFeasibleSet`. -/
lemma uncoordinatedCFFeasibleSet_def (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (Yhat : Type*) [Fintype Yhat] :
    uncoordinatedCFFeasibleSet W Yhat = {T | IsUncoordinatedCFFeasible W T} := by rfl

/-- Membership characterization for `uncoordinatedCFFeasibleSet`. -/
@[simp, grind =]
theorem mem_uncoordinatedCFFeasibleSet_iff [Fintype Yhat]
    {W : DiscreteRelayChannel Xs Xr Yr Yd} {T : CompressForwardTriplet Xs Xr Yr Yhat} :
    T ∈ uncoordinatedCFFeasibleSet W Yhat ↔ IsUncoordinatedCFFeasible W T := by rfl

/-- Membership predicate for the coordinated-CF feasible set $\mathcal P_{\mathrm{cor-feasible}}$:
$\mathbf{p} \in \mathcal P_{\mathrm{cor}}$, $H_{\mathrm{cf}}(Y_r \mid X_r) \ge
H_{\mathrm{for}}(Y_r \mid X_r)$, and $I_{\mathrm{for}}(\hat{Y}_r; Y_r \mid X_r) <
I_{\mathrm{for}}(\hat{Y}_r, X_r; Y_d)$. -/
def IsCoordinatedCFFeasible [Fintype Yhat] (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (T : CompressForwardTriplet Xs Xr Yr Yhat) : Prop :=
  T.IsCorrelated W ∧
    pmfCondEntropy (forwardJointPMF W T) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) ≤
      pmfCondEntropy (cfJointPMF W T) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) ∧
    pmfCondMutualInfo (forwardJointPMF W T) (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) <
      pmfMutualInfo (forwardJointPMF W T) (fun ω ↦ (ω.2.2.2.1, ω.2.1)) (fun ω ↦ ω.2.2.2.2)

/-- Definitional unfolding of `IsCoordinatedCFFeasible`. -/
lemma isCoordinatedCFFeasible_def [Fintype Yhat] (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (T : CompressForwardTriplet Xs Xr Yr Yhat) :
    IsCoordinatedCFFeasible W T = (T.IsCorrelated W ∧
      pmfCondEntropy (forwardJointPMF W T) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) ≤
        pmfCondEntropy (cfJointPMF W T) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) ∧
      pmfCondMutualInfo (forwardJointPMF W T) (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.1)
          (fun ω ↦ ω.2.1) <
        pmfMutualInfo (forwardJointPMF W T) (fun ω ↦ (ω.2.2.2.1, ω.2.1))
          (fun ω ↦ ω.2.2.2.2)) := by rfl

/-- Equivalence characterization of `IsCoordinatedCFFeasible`. -/
@[simp, grind =]
theorem isCoordinatedCFFeasible_iff [Fintype Yhat] {W : DiscreteRelayChannel Xs Xr Yr Yd}
    {T : CompressForwardTriplet Xs Xr Yr Yhat} :
    IsCoordinatedCFFeasible W T ↔ T.IsCorrelated W ∧
      pmfCondEntropy (forwardJointPMF W T) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) ≤
        pmfCondEntropy (cfJointPMF W T) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) ∧
      pmfCondMutualInfo (forwardJointPMF W T) (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.1)
          (fun ω ↦ ω.2.1) <
        pmfMutualInfo (forwardJointPMF W T) (fun ω ↦ (ω.2.2.2.1, ω.2.1))
          (fun ω ↦ ω.2.2.2.2) := by rfl

/-- Coordinated-CF feasible set $\mathcal P_{\mathrm{cor-feasible}}$. -/
@[expose] def coordinatedCFFeasibleSet (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (Yhat : Type*) [Fintype Yhat] : Set (CompressForwardTriplet Xs Xr Yr Yhat) :=
  {T | IsCoordinatedCFFeasible W T}

/-- Definitional unfolding of `coordinatedCFFeasibleSet`. -/
lemma coordinatedCFFeasibleSet_def (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (Yhat : Type*) [Fintype Yhat] :
    coordinatedCFFeasibleSet W Yhat = {T | IsCoordinatedCFFeasible W T} := by rfl

/-- Membership characterization for `coordinatedCFFeasibleSet`. -/
@[simp, grind =]
theorem mem_coordinatedCFFeasibleSet_iff [Fintype Yhat]
    {W : DiscreteRelayChannel Xs Xr Yr Yd} {T : CompressForwardTriplet Xs Xr Yr Yhat} :
    T ∈ coordinatedCFFeasibleSet W Yhat ↔ IsCoordinatedCFFeasible W T := by rfl

variable [Fintype Xs]

/-- Uncoordinated-compress-forward rate
$R_{\mathrm{U-CF}} := \sup_{\mathbf{p} \in \mathcal P_{\mathrm{ind-feasible}}}
I_{\mathrm{cf}}(X_s; \hat{Y}_r, Y_d \mid X_r)$. -/
def uncoordinatedCFRate (W : DiscreteRelayChannel Xs Xr Yr Yd) (Yhat : Type*) [Fintype Yhat] : ℝ :=
  sSup ((fun T : CompressForwardTriplet Xs Xr Yr Yhat ↦ pmfCondMutualInfo (cfJointPMF W T)
    (fun ω ↦ ω.1) (fun ω ↦ (ω.2.2.2.1, ω.2.2.2.2)) (fun ω ↦ ω.2.1)) ''
    uncoordinatedCFFeasibleSet W Yhat)

/-- Definitional unfolding of `uncoordinatedCFRate`. -/
lemma uncoordinatedCFRate_def (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (Yhat : Type*) [Fintype Yhat] :
    uncoordinatedCFRate W Yhat = sSup ((fun T : CompressForwardTriplet Xs Xr Yr Yhat ↦
      pmfCondMutualInfo (cfJointPMF W T) (fun ω ↦ ω.1) (fun ω ↦ (ω.2.2.2.1, ω.2.2.2.2))
        (fun ω ↦ ω.2.1)) '' uncoordinatedCFFeasibleSet W Yhat) := by rfl

/-- Coordinated-compress-forward rate
$R_{\mathrm{C-CF}} := \sup_{\mathbf{p} \in \mathcal P_{\mathrm{cor-feasible}}}
I_{\mathrm{for}}(X_s; \hat{Y}_r, Y_d \mid X_r)$. -/
def coordinatedCFRate (W : DiscreteRelayChannel Xs Xr Yr Yd) (Yhat : Type*) [Fintype Yhat] : ℝ :=
  sSup ((fun T : CompressForwardTriplet Xs Xr Yr Yhat ↦ pmfCondMutualInfo (forwardJointPMF W T)
    (fun ω ↦ ω.1) (fun ω ↦ (ω.2.2.2.1, ω.2.2.2.2)) (fun ω ↦ ω.2.1)) ''
    coordinatedCFFeasibleSet W Yhat)

/-- Definitional unfolding of `coordinatedCFRate`. -/
lemma coordinatedCFRate_def (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (Yhat : Type*) [Fintype Yhat] :
    coordinatedCFRate W Yhat = sSup ((fun T : CompressForwardTriplet Xs Xr Yr Yhat ↦
      pmfCondMutualInfo (forwardJointPMF W T) (fun ω ↦ ω.1) (fun ω ↦ (ω.2.2.2.1, ω.2.2.2.2))
        (fun ω ↦ ω.2.1)) '' coordinatedCFFeasibleSet W Yhat) := by rfl

/-- Relaxation inequality $R_{\mathrm{U-CF}} \le I^*$. -/
theorem uncoordinatedCFRate_le_relaxedCFRate [Fintype Yhat]
    (W : DiscreteRelayChannel Xs Xr Yr Yd) :
    uncoordinatedCFRate W Yhat ≤ relaxedCFRate W Yhat := by
  rw [uncoordinatedCFRate_def]
  refine Real.sSup_le ?_ (relaxedCFRate_nonneg W Yhat)
  rintro _ ⟨T, hT, rfl⟩
  rw [mem_uncoordinatedCFFeasibleSet_iff, isUncoordinatedCFFeasible_iff] at hT
  rw [relaxedCFRate_def]
  refine le_csSup (bddAbove_relaxedCFObj W Yhat) ⟨(T.pInput, cfCompressionKernel T), ?_, rfl⟩
  rw [mem_relaxedCFFeasibleSet_iff, isRelaxedCFFeasible_iff]
  exact hT.2.2.le.trans (pmfMutualInfo_le_prod_left (cfJointPMF W T)
    (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2))

/-- Relaxation inequality $R_{\mathrm{C-CF}} \le I^*$. -/
theorem coordinatedCFRate_le_relaxedCFRate [Fintype Yhat]
    (W : DiscreteRelayChannel Xs Xr Yr Yd) :
    coordinatedCFRate W Yhat ≤ relaxedCFRate W Yhat := by
  rw [coordinatedCFRate_def]
  refine Real.sSup_le ?_ (relaxedCFRate_nonneg W Yhat)
  rintro _ ⟨T, hT, rfl⟩
  rw [mem_coordinatedCFFeasibleSet_iff, isCoordinatedCFFeasible_iff] at hT
  rw [relaxedCFRate_def]
  refine le_csSup (bddAbove_relaxedCFObj W Yhat)
    ⟨(T.pInput, forwardCompressionKernel W T), ?_, rfl⟩
  rw [mem_relaxedCFFeasibleSet_iff, isRelaxedCFFeasible_iff]
  exact hT.2.2.le

/-- Proposed relay channel capacity $C_{\mathrm{prop}} =
\max\{R_{\mathrm{U-CF}}, R_{\mathrm{C-CF}}, R_{\mathrm{DF}}\}$ for auxiliary alphabet `Yhat`. -/
def proposedCapacity (W : DiscreteRelayChannel Xs Xr Yr Yd) (Yhat : Type*) [Fintype Yhat] : ℝ :=
  max (uncoordinatedCFRate W Yhat) (max (coordinatedCFRate W Yhat) (decodeForwardRate W))

/-- Definitional unfolding of `proposedCapacity`. -/
lemma proposedCapacity_def (W : DiscreteRelayChannel Xs Xr Yr Yd) (Yhat : Type*) [Fintype Yhat] :
    proposedCapacity W Yhat = max (uncoordinatedCFRate W Yhat)
      (max (coordinatedCFRate W Yhat) (decodeForwardRate W)) := by rfl

/-- Alphabet-free proposed relay channel capacity supremum over all finite auxiliary alphabets
$\mathrm{Fin}\,k$ ($k \in \mathbb{N}$). -/
def proposedCapacitySup (W : DiscreteRelayChannel Xs Xr Yr Yd) : ℝ :=
  sSup (Set.range fun k : ℕ ↦ proposedCapacity W (Fin k))

/-- Definitional unfolding of `proposedCapacitySup`. -/
lemma proposedCapacitySup_def (W : DiscreteRelayChannel Xs Xr Yr Yd) :
    proposedCapacitySup W = sSup (Set.range fun k : ℕ ↦ proposedCapacity W (Fin k)) := by rfl

/-- The range of `proposedCapacity W (Fin k)` over $k \in \mathbb{N}$ is bounded above. -/
theorem bddAbove_range_proposedCapacity (W : DiscreteRelayChannel Xs Xr Yr Yd) :
    BddAbove (Set.range fun k : ℕ ↦ proposedCapacity W (Fin k)) := by
  let B : ℝ := max (max 0 (Real.logb 2 (Fintype.card Xs))) (max 0 (Real.logb 2 (Fintype.card Yd)))
  have hB0 : 0 ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨B, ?_⟩
  rintro _ ⟨k, rfl⟩; dsimp only; rw [proposedCapacity_def]
  have hrel : relaxedCFRate W (Fin k) ≤ B := relaxedCFRate_le_of_forall_le W hB0 fun pInput K _ ↦
    (pmfCondMutualInfo_xs_le_logb_card W pInput K).trans
      (le_trans (le_max_right _ _) (le_max_left _ _))
  exact max_le ((uncoordinatedCFRate_le_relaxedCFRate W).trans hrel)
    (max_le ((coordinatedCFRate_le_relaxedCFRate W).trans hrel)
      (decodeForwardRate_le_of_forall_le W hB0 fun p ↦
        ((min_le_right _ _).trans ((pmfMutualInfo_le_right _ _ _).trans
          (pmfRVEntropy_le_logb_card _ _))).trans
          (le_trans (le_max_right _ _) (le_max_right _ _))))

/-- Pointwise upper bound on `proposedCapacitySup W` from a uniform bound over `Fin k`. -/
theorem proposedCapacitySup_le_of_forall_le (W : DiscreteRelayChannel Xs Xr Yr Yd)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ k : ℕ, proposedCapacity W (Fin k) ≤ B) :
    proposedCapacitySup W ≤ B := by
  rw [proposedCapacitySup_def]; exact Real.sSup_le (by rintro _ ⟨k, rfl⟩; exact hB k) hB0

/-- Every `Fin k` satisfies `proposedCapacity W (Fin k) ≤ proposedCapacitySup W`. -/
theorem proposedCapacity_fin_le_proposedCapacitySup (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (k : ℕ) : proposedCapacity W (Fin k) ≤ proposedCapacitySup W := by
  rw [proposedCapacitySup_def]; exact le_csSup (bddAbove_range_proposedCapacity W) ⟨k, rfl⟩

/-- The proposed capacity characterization claim of Theorem 1:
`relayCapacity W = proposedCapacity W Yhat`. -/
def SatisfiesProposedCapacityCharacterization (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (Yhat : Type*) [Fintype Yhat] : Prop := relayCapacity W = proposedCapacity W Yhat

/-- Definitional unfolding of `SatisfiesProposedCapacityCharacterization`. -/
lemma satisfiesProposedCapacityCharacterization_def (W : DiscreteRelayChannel Xs Xr Yr Yd)
    (Yhat : Type*) [Fintype Yhat] :
    SatisfiesProposedCapacityCharacterization W Yhat =
      (relayCapacity W = proposedCapacity W Yhat) := by rfl

/-- Equivalence characterization of `SatisfiesProposedCapacityCharacterization`. -/
@[simp, grind =]
theorem satisfiesProposedCapacityCharacterization_iff
    {W : DiscreteRelayChannel Xs Xr Yr Yd} {Yhat : Type*} [Fintype Yhat] :
    SatisfiesProposedCapacityCharacterization W Yhat ↔
      relayCapacity W = proposedCapacity W Yhat := by rfl

/-- Relaxation upper bound for `uncoordinatedCFRate`. -/
theorem uncoordinatedCFRate_le_of_relaxation [Fintype Yhat]
    (W : DiscreteRelayChannel Xs Xr Yr Yd) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ (pInput : PMF (Xs × Xr)) (K : Yr → Xr → PMF Yhat),
      let p := relayCompressionJointPMF pInput W K
      pmfCondMutualInfo p (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) ≤
        pmfMutualInfo p (fun ω ↦ (ω.2.2.2.1, ω.2.1)) (fun ω ↦ ω.2.2.2.2) →
      pmfCondMutualInfo p (fun ω ↦ ω.1) (fun ω ↦ (ω.2.2.2.1, ω.2.2.2.2)) (fun ω ↦ ω.2.1) ≤ B) :
    uncoordinatedCFRate W Yhat ≤ B :=
  (uncoordinatedCFRate_le_relaxedCFRate W).trans (relaxedCFRate_le_of_forall_le W hB0 hB)

/-- Relaxation upper bound for `coordinatedCFRate`. -/
theorem coordinatedCFRate_le_of_relaxation [Fintype Yhat]
    (W : DiscreteRelayChannel Xs Xr Yr Yd) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ (pInput : PMF (Xs × Xr)) (K : Yr → Xr → PMF Yhat),
      let p := relayCompressionJointPMF pInput W K
      pmfCondMutualInfo p (fun ω ↦ ω.2.2.2.1) (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.1) ≤
        pmfMutualInfo p (fun ω ↦ (ω.2.2.2.1, ω.2.1)) (fun ω ↦ ω.2.2.2.2) →
      pmfCondMutualInfo p (fun ω ↦ ω.1) (fun ω ↦ (ω.2.2.2.1, ω.2.2.2.2)) (fun ω ↦ ω.2.1) ≤ B) :
    coordinatedCFRate W Yhat ≤ B :=
  (coordinatedCFRate_le_relaxedCFRate W).trans (relaxedCFRate_le_of_forall_le W hB0 hB)

end FeasibleSetsAndRates

end ProposedCapacityCharacterization

end Papers.arxiv_2609_18727

end
