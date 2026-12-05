module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2606_26065.BorelCantelliAssembly
public import Papers.arxiv_2606_26065.Defs
public import Papers.arxiv_2606_26065.FourFlatteningExtension
public import Papers.arxiv_2606_26065.TimeLiftSetup
public import Papers.arxiv_2606_26065.WickChaosExtension

import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Papers.arxiv_2606_26065.CompactOperatorExtension
import Papers.arxiv_2606_26065.OrderZeroAmplitude
import Papers.arxiv_2606_26065.SchattenFlattenings
import Papers.arxiv_2606_26065.SymbolFlattening
import Papers.arxiv_2606_26065.TimeChaining
import TauCeti.Analysis.OperatorIdeal.Family.Schatten

/-!
# State-Level `L^{p₀}` Bounds for Centered Dyadic Blocks on `TimeSimplex T`

Defines the embedding `compactPathToOpPath`, the finite-state block container
`CutoffBlockState`, and establishes the fixed-time and `θ`-Hölder increment `L^{p₀}` estimates
`stateDecoupledX_bounds` and `stateWickX_bounds` for both decoupled and completely Wick-centered
dyadic blocks via covariance pullback flattenings and the three-term pullback telescope.

## Main declarations

* `Papers.arxiv_2606_26065.compactPathToOpPath`: canonical isometric embedding
  `C(Δ_T; 𝒦(L²_q, L²_n)) ↪ C(Δ_T; 𝔏(L²_q, L²_n))`.
* `Papers.arxiv_2606_26065.CutoffBlockState`,
  `Papers.arxiv_2606_26065.stateOfModel`,
  `Papers.arxiv_2606_26065.pairStateOfModel`: canonical finite-state parameterizations of a
  localized dyadic block.
* `Papers.arxiv_2606_26065.stateDecoupledX_bounds`,
  `Papers.arxiv_2606_26065.stateWickX_bounds`: fixed-time and `θ`-Hölder increment `L^{p₀}`
  estimates via `cor:symbol-flat`, `lem:bessel`, `thm:four-abstract`, and the three-term
  pullback telescope.

## Source correspondence

Supports Section 3.1 (`\label{thm:block}`, `\eqref{eq:block-bound}`, `\eqref{eq:fixed-block-conv}`)
of `zgq123456.tex` (`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.OperatorIdealFamily
open TopologicalSpace (SeparableSpace)

namespace Papers.arxiv_2606_26065

local instance instSeparableL2FreqTP (d : ℕ) : SeparableSpace (L2Freq d) :=
  separableSpace_L2Freq d

/-! ### 1. Embedding `C(Δ_T; 𝒦(L², L²)) ↪ C(Δ_T; 𝔏(L², L²))` -/

/-- Canonical isometric linear embedding of continuous compact-operator paths into continuous
bounded-operator paths on `TimeSimplex T`. -/
def compactPathToOpPath {T : ℝ} {d : ℕ}
    (f : C(↥(TimeSimplex T), ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d)))) :
    C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d) :=
  ⟨fun u ↦ (f u : L2Freq d →L[ℝ] L2Freq d), continuous_subtype_val.comp f.continuous⟩

@[simp]
lemma compactPathToOpPath_apply {T : ℝ} {d : ℕ}
    (f : C(↥(TimeSimplex T), ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d))))
    (u : ↥(TimeSimplex T)) :
    compactPathToOpPath f u = (f u : L2Freq d →L[ℝ] L2Freq d) := by
  unfold compactPathToOpPath; rfl

lemma compactPathToOpPath_sub {T : ℝ} {d : ℕ}
    (f₁ f₂ : C(↥(TimeSimplex T), ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d)))) :
    compactPathToOpPath (f₁ - f₂) = compactPathToOpPath f₁ - compactPathToOpPath f₂ := by
  ext u x; rfl

lemma compactPathToOpPath_zero {T : ℝ} {d : ℕ} :
    compactPathToOpPath (0 : C(↥(TimeSimplex T),
      ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d)))) = 0 := by
  ext u x
  simp only [compactPathToOpPath_apply, ContinuousMap.zero_apply, ZeroMemClass.coe_zero]
  rfl

lemma norm_compactPathToOpPath_eq {T : ℝ} {d : ℕ}
    (f : C(↥(TimeSimplex T), ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d)))) :
    ‖compactPathToOpPath f‖ = ‖f‖ := by
  let _ : CompactSpace ↥(TimeSimplex T) := instCompactSpaceTimeSimplex T
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun u ↦ ?_
    simpa [compactPathToOpPath] using f.norm_coe_le_norm u
  · refine (ContinuousMap.norm_le _ (norm_nonneg (compactPathToOpPath f))).mpr fun u ↦ ?_
    simpa [compactPathToOpPath] using (compactPathToOpPath f).norm_coe_le_norm u

lemma continuous_compactPathToOpPath {T : ℝ} {d : ℕ} :
    Continuous (compactPathToOpPath (T := T) (d := d)) := by
  let L : C(↥(TimeSimplex T), ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d))) →ₗ[ℝ]
      C(↥(TimeSimplex T), L2Freq d →L[ℝ] L2Freq d) :=
    { toFun := compactPathToOpPath
      map_add' := fun f₁ f₂ ↦ by ext u x; rfl
      map_smul' := fun c f ↦ by ext u x; rfl }
  exact AddMonoidHomClass.continuous_of_bound L 1 fun f ↦ by
    change ‖compactPathToOpPath f‖ ≤ 1 * ‖f‖
    rw [norm_compactPathToOpPath_eq, one_mul]

/-! ### 2. `CutoffBlockState`, Pullback Flattenings, and State-Level `L^{p₀}` Bounds -/

/-- State representation of a dyadic block isolating `(rhoGalerkin1, rhoGalerkin2)` from the
time-dependent triple `(m, S₁, S₂)` on `Δ_T` / `[0, T]`. -/
structure CutoffBlockState {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (jN jQ jM : ℕ) where
  /-- First high-frequency Galerkin-truncated shell cutoff `ρ_{Λ_r,N}^{(1)}`. -/
  r1 : FreqSpace d → ℝ
  /-- Second high-frequency Galerkin-truncated shell cutoff `ρ_{Λ_r,N}^{(2)}`. -/
  r2 : FreqSpace d → ℝ
  /-- Time-dependent smooth amplitude `m_{Λ_t,N,Q,M}` restricted to `Δ_T`. -/
  mOn : ↥(TimeSimplex T) → JointFreq d → ℝ
  /-- First covariance synthesis family `S_{1,Λ_t,N}` restricted to `[0, T]`. -/
  s1On : ↥(Icc (0 : ℝ) T) → (L2Freq d →L[ℝ] ℋ₁)
  /-- Second covariance synthesis family `S_{2,Λ_t,N}` restricted to `[0, T]`. -/
  s2On : ↥(Icc (0 : ℝ) T) → (L2Freq d →L[ℝ] ℋ₂)
  h_rho : ∃ Λr : GalerkinCutoff,
    r1 = rhoGalerkin1 M.cs M.gm Λr jN ∧ r2 = rhoGalerkin2 M.cs M.gm Λr jN
  h_time : ∃ Λt : GalerkinCutoff,
    mOn = (fun u ↦ M.m Λt jN jQ jM u.1) ∧
      s1On = (fun s ↦ M.S1 Λt jN s.1) ∧
      s2On = (fun t ↦ M.S2 Λt jN t.1)
  hm_smooth : ∀ u : ↥(TimeSimplex T), ContDiff ℝ K (mOn u)
  hm_bdd : ∀ u : ↥(TimeSimplex T), ∀ k : Fin (K + 1),
    BddAbove (Set.range fun y ↦ ‖iteratedFDeriv ℝ k (rescaledAmplitude jN jQ jM (mOn u)) y‖)
  hm_size : ∀ u : ↥(TimeSimplex T), symbolNorm K jN jQ jM (mOn u) ≤ M.C_m
  hS1_size : ∀ s : ↥(Icc (0 : ℝ) T), ‖s1On s‖ ≤ M.C_S * M.amp1 jN
  hS2_size : ∀ t : ↥(Icc (0 : ℝ) T), ‖s2On t‖ ≤ M.C_S * M.amp2 jN

lemma cutoffBlockState_ext {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    {st₁ st₂ : CutoffBlockState M jN jQ jM}
    (hr1 : st₁.r1 = st₂.r1) (hr2 : st₁.r2 = st₂.r2) (hm : st₁.mOn = st₂.mOn)
    (hs1 : st₁.s1On = st₂.s1On) (hs2 : st₁.s2On = st₂.s2On) :
    st₁ = st₂ := by
  cases st₁; cases st₂
  simp only [CutoffBlockState.mk.injEq]
  exact ⟨hr1, hr2, hm, hs1, hs2⟩

/-- State induced by a single Galerkin cutoff `Λ`. -/
def stateOfModel {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (Λ : GalerkinCutoff) (jN jQ jM : ℕ) :
    CutoffBlockState M jN jQ jM where
  r1 := rhoGalerkin1 M.cs M.gm Λ jN
  r2 := rhoGalerkin2 M.cs M.gm Λ jN
  mOn u := M.m Λ jN jQ jM u.1
  s1On s := M.S1 Λ jN s.1
  s2On t := M.S2 Λ jN t.1
  h_rho := ⟨Λ, rfl, rfl⟩
  h_time := ⟨Λ, rfl, rfl, rfl⟩
  hm_smooth u := M.hm_smooth Λ jN jQ jM u.1 u.2
  hm_bdd u := M.hm_bdd Λ jN jQ jM u.1 u.2
  hm_size u := M.hm_size Λ jN jQ jM u.1 u.2
  hS1_size s := M.hS1_size Λ jN s.1 s.2
  hS2_size t := M.hS2_size Λ jN t.1 t.2

/-- Product state using `Λ₁` for `(rhoGalerkin1, rhoGalerkin2)` and `Λ₂` for `blockTimeTriple`. -/
def pairStateOfModel {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (Λ₁ Λ₂ : GalerkinCutoff) (jN jQ jM : ℕ) :
    CutoffBlockState M jN jQ jM where
  r1 := rhoGalerkin1 M.cs M.gm Λ₁ jN
  r2 := rhoGalerkin2 M.cs M.gm Λ₁ jN
  mOn u := M.m Λ₂ jN jQ jM u.1
  s1On s := M.S1 Λ₂ jN s.1
  s2On t := M.S2 Λ₂ jN t.1
  h_rho := ⟨Λ₁, rfl, rfl⟩
  h_time := ⟨Λ₂, rfl, rfl, rfl⟩
  hm_smooth u := M.hm_smooth Λ₂ jN jQ jM u.1 u.2
  hm_bdd u := M.hm_bdd Λ₂ jN jQ jM u.1 u.2
  hm_size u := M.hm_size Λ₂ jN jQ jM u.1 u.2
  hS1_size s := M.hS1_size Λ₂ jN s.1 s.2
  hS2_size t := M.hS2_size Λ₂ jN t.1 t.2

@[simp]
lemma pairStateOfModel_r1 {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (Λ₁ Λ₂ : GalerkinCutoff) (jN jQ jM : ℕ) :
    (pairStateOfModel M Λ₁ Λ₂ jN jQ jM).r1 = rhoGalerkin1 M.cs M.gm Λ₁ jN := by
  unfold pairStateOfModel; rfl

@[simp]
lemma pairStateOfModel_r2 {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (Λ₁ Λ₂ : GalerkinCutoff) (jN jQ jM : ℕ) :
    (pairStateOfModel M Λ₁ Λ₂ jN jQ jM).r2 = rhoGalerkin2 M.cs M.gm Λ₁ jN := by
  unfold pairStateOfModel; rfl

@[simp]
lemma pairStateOfModel_mOn {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (Λ₁ Λ₂ : GalerkinCutoff) (jN jQ jM : ℕ) :
    (pairStateOfModel M Λ₁ Λ₂ jN jQ jM).mOn = fun u ↦ M.m Λ₂ jN jQ jM u.1 := by
  unfold pairStateOfModel; rfl

@[simp]
lemma pairStateOfModel_s1On {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (Λ₁ Λ₂ : GalerkinCutoff) (jN jQ jM : ℕ) :
    (pairStateOfModel M Λ₁ Λ₂ jN jQ jM).s1On = fun s ↦ M.S1 Λ₂ jN s.1 := by
  unfold pairStateOfModel; rfl

@[simp]
lemma pairStateOfModel_s2On {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (Λ₁ Λ₂ : GalerkinCutoff) (jN jQ jM : ℕ) :
    (pairStateOfModel M Λ₁ Λ₂ jN jQ jM).s2On = fun t ↦ M.S2 Λ₂ jN t.1 := by
  unfold pairStateOfModel; rfl

lemma stateOfModel_eq_pairStateOfModel_self {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (Λ : GalerkinCutoff) (jN jQ jM : ℕ) :
    stateOfModel M Λ jN jQ jM = pairStateOfModel M Λ Λ jN jQ jM :=
  cutoffBlockState_ext rfl rfl rfl rfl rfl

lemma stateOfModel_eq_pairStateOfModel_of_eq {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) {Λ Λ₁ Λ₂ : GalerkinCutoff} {jN jQ jM : ℕ}
    (hrho : (rhoGalerkin1 M.cs M.gm Λ jN, rhoGalerkin2 M.cs M.gm Λ jN) =
      (rhoGalerkin1 M.cs M.gm Λ₁ jN, rhoGalerkin2 M.cs M.gm Λ₁ jN))
    (htime : blockTimeTriple M Λ jN jQ jM = blockTimeTriple M Λ₂ jN jQ jM) :
    stateOfModel M Λ jN jQ jM = pairStateOfModel M Λ₁ Λ₂ jN jQ jM := by
  rw [blockTimeTriple_apply, blockTimeTriple_apply] at htime
  exact cutoffBlockState_ext (congrArg Prod.fst hrho) (congrArg Prod.snd hrho)
    (congrArg Prod.fst htime) (congrArg (fun p ↦ p.2.1) htime)
    (congrArg (fun p ↦ p.2.2) htime)

/-- Chosen Galerkin cutoff `Λ_r` realizing the shell cutoff pair `(st.r1, st.r2)`. -/
def stateΛr {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) : GalerkinCutoff :=
  Classical.choose st.h_rho

lemma stateΛr_spec {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) :
    st.r1 = rhoGalerkin1 M.cs M.gm (stateΛr st) jN ∧
      st.r2 = rhoGalerkin2 M.cs M.gm (stateΛr st) jN :=
  Classical.choose_spec st.h_rho

/-- Chosen Galerkin cutoff `Λ_t` realizing the time triple `(st.mOn, st.s1On, st.s2On)`. -/
def stateΛt {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) : GalerkinCutoff :=
  Classical.choose st.h_time

lemma stateΛt_spec {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) :
    st.mOn = (fun u ↦ M.m (stateΛt st) jN jQ jM u.1) ∧
      st.s1On = (fun s ↦ M.S1 (stateΛt st) jN s.1) ∧
      st.s2On = (fun t ↦ M.S2 (stateΛt st) jN t.1) :=
  Classical.choose_spec st.h_time

lemma state_eq_pairStateOfModel {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) :
    st = pairStateOfModel M (stateΛr st) (stateΛt st) jN jQ jM := by
  have hr := stateΛr_spec st
  have ht := stateΛt_spec st
  exact cutoffBlockState_ext hr.1 hr.2 ht.1 ht.2.1 ht.2.2

/-- Extension of `st.mOn` to all of `ℝ × ℝ` by zero outside `TimeSimplex T`. -/
def stateAmp {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM)
    (_ : GalerkinCutoff) (_ _ _ : ℕ) (u : ℝ × ℝ) (x : JointFreq d) : ℝ := by
  classical
  exact if hu : u ∈ TimeSimplex T then st.mOn ⟨u, hu⟩ x else 0

lemma stateAmp_eq {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) (Λ' : GalerkinCutoff) (a b c : ℕ)
    (u : ↥(TimeSimplex T)) :
    stateAmp st Λ' a b c u.1 = st.mOn u := by
  classical
  ext x; simp only [stateAmp, u.2, ↓reduceDIte]

lemma stateMemLp {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) (u : ↥(TimeSimplex T)) :
    MemLp (baseKernel M.kDet M.cs M.gm M.sk (stateAmp st) (stateΛr st) jN jQ jM u.1) 2 volume :=
  memLp_baseKernel M.kDet M.cs M.gm M.sk (stateAmp st) (stateΛr st) jN jQ jM u.1
    (by rw [stateAmp_eq]; exact st.hm_smooth u)
    (by rw [stateAmp_eq]; exact st.hm_bdd u)

/-- Base four-linear form on `(L²(ℝ^d))^4` associated to `st` at time `u ∈ Δ_T`. -/
def stateBaseForm {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) (u : ↥(TimeSimplex T)) :
    FourLinearForm (L2Freq d) (L2Freq d) (L2Freq d) (L2Freq d) :=
  fourLinearFormOfL2Kernel
    (baseKernel M.kDet M.cs M.gm M.sk (stateAmp st) (stateΛr st) jN jQ jM u.1)
    (stateMemLp st u)

lemma stateBaseForm_def {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) (u : ↥(TimeSimplex T)) :
    stateBaseForm st u = fourLinearFormOfL2Kernel
      (baseKernel M.kDet M.cs M.gm M.sk (stateAmp st) (stateΛr st) jN jQ jM u.1)
      (stateMemLp st u) := by
  unfold stateBaseForm; rfl

/-- Four-flattening system of `stateBaseForm st u`. -/
def stateBaseFlattening {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) (u : ↥(TimeSimplex T)) :
    FourFlatteningSystem (stateBaseForm st u) :=
  fourFlatteningSystemOfL2Kernel
    (baseKernel M.kDet M.cs M.gm M.sk (stateAmp st) (stateΛr st) jN jQ jM u.1)
    (stateMemLp st u)

lemma stateBaseFlattening_def {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) (u : ↥(TimeSimplex T)) :
    let F := fourFlatteningSystemOfL2Kernel
      (baseKernel M.kDet M.cs M.gm M.sk (stateAmp st) (stateΛr st) jN jQ jM u.1)
      (stateMemLp st u)
    (stateBaseFlattening st u).f1 = F.f1 ∧ (stateBaseFlattening st u).f2 = F.f2 ∧
      (stateBaseFlattening st u).f3 = F.f3 ∧ (stateBaseFlattening st u).f4 = F.f4 :=
  fourFlatteningSystem_eq_of_eq (stateBaseForm_def st u) _ _

lemma stateBaseFlattening_schatten {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) (u : ↥(TimeSimplex T)) {r : ℝ} (hr : 2 ≤ r) :
    HasFourFlatteningSchatten r (stateBaseFlattening st u) := by
  have h := schatten_gauge_fourFlatteningSystemOfL2Kernel hr
    (baseKernel M.kDet M.cs M.gm M.sk (stateAmp st) (stateΛr st) jN jQ jM u.1)
    (stateMemLp st u)
  rw [hasFourFlatteningSchatten_iff]
  refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
  · exact OperatorGauge.mem_finiteSubmodule.2
      (by rw [operatorGauge_apply]; exact lt_top_iff_ne_top.2 h.2.2.2.2.1)
  · exact OperatorGauge.mem_finiteSubmodule.2
      (by rw [operatorGauge_apply]; exact lt_top_iff_ne_top.2 h.2.2.2.2.2.1)
  · exact OperatorGauge.mem_finiteSubmodule.2
      (by rw [operatorGauge_apply]; exact lt_top_iff_ne_top.2 h.2.2.2.2.2.2.1)
  · exact OperatorGauge.mem_finiteSubmodule.2
      (by rw [operatorGauge_apply]; exact lt_top_iff_ne_top.2 h.2.2.2.2.2.2.2)

lemma stateS_mem {T : ℝ} {u : ↥(TimeSimplex T)} :
    u.1.2 ∈ Icc (0 : ℝ) T ∧ u.1.1 ∈ Icc (0 : ℝ) T := by
  have hu := mem_timeSimplex_iff.mp u.2
  exact ⟨⟨hu.1, hu.2.1.trans hu.2.2⟩, ⟨hu.1.trans hu.2.1, hu.2.2⟩⟩

/-- Adjoint of the first covariance synthesis map `st.s1On` evaluated at `s = u.2`. -/
def stateS1Adj {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) (u : ↥(TimeSimplex T)) :
    ℋ₁ →L[ℝ] L2Freq d :=
  ContinuousLinearMap.adjoint (st.s1On ⟨u.1.2, stateS_mem.1⟩)

lemma stateS1Adj_def {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) (u : ↥(TimeSimplex T)) :
    stateS1Adj st u = ContinuousLinearMap.adjoint (st.s1On ⟨u.1.2, stateS_mem.1⟩) := by
  unfold stateS1Adj; rfl

/-- Adjoint of the second covariance synthesis map `st.s2On` evaluated at `t = u.1`. -/
def stateS2Adj {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) (u : ↥(TimeSimplex T)) :
    ℋ₂ →L[ℝ] L2Freq d :=
  ContinuousLinearMap.adjoint (st.s2On ⟨u.1.1, stateS_mem.2⟩)

lemma stateS2Adj_def {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) (u : ↥(TimeSimplex T)) :
    stateS2Adj st u = ContinuousLinearMap.adjoint (st.s2On ⟨u.1.1, stateS_mem.2⟩) := by
  unfold stateS2Adj; rfl

/-- Covariance-pulled-back four-linear form on `ℋ₁ × ℋ₂ × L² × L²` associated to `st` at `u`. -/
def statePullbackForm {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) (u : ↥(TimeSimplex T)) :
    FourLinearForm ℋ₁ ℋ₂ (L2Freq d) (L2Freq d) :=
  pullbackLeft (stateBaseForm st u) (stateS1Adj st u) (stateS2Adj st u)

lemma statePullbackForm_def {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) (u : ↥(TimeSimplex T)) :
    statePullbackForm st u =
      pullbackLeft (stateBaseForm st u) (stateS1Adj st u) (stateS2Adj st u) := by
  unfold statePullbackForm; rfl

/-- Four-flattening system of `statePullbackForm st u`. -/
def statePullbackFlattening {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) (u : ↥(TimeSimplex T)) :
    FourFlatteningSystem (statePullbackForm st u) :=
  pullbackFourFlattening (stateBaseFlattening st u) (stateS1Adj st u) (stateS2Adj st u)

lemma statePullbackFlattening_def {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) (u : ↥(TimeSimplex T)) :
    let F := pullbackFourFlattening (stateBaseFlattening st u) (stateS1Adj st u) (stateS2Adj st u)
    (statePullbackFlattening st u).f1 = F.f1 ∧ (statePullbackFlattening st u).f2 = F.f2 ∧
      (statePullbackFlattening st u).f3 = F.f3 ∧ (statePullbackFlattening st u).f4 = F.f4 :=
  fourFlatteningSystem_eq_of_eq (statePullbackForm_def st u) _ _

lemma statePullbackFlattening_schatten {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) (u : ↥(TimeSimplex T)) {r : ℝ} (hr : 2 ≤ r) :
    HasFourFlatteningSchatten r (statePullbackFlattening st u) := by
  obtain ⟨_, h1, h2, h3, h4⟩ := (hasFourFlatteningSchatten_iff.mp
    (stateBaseFlattening_schatten st u hr))
  rw [hasFourFlatteningSchatten_iff]
  exact ⟨by linarith, isSchatten_pullbackFourFlattening ⟨h1, h2, h3, h4⟩ _ _⟩

lemma state_schatten_ex {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) (u : ↥(TimeSimplex T)) :
    ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r (statePullbackFlattening st u) :=
  ⟨2, le_rfl, statePullbackFlattening_schatten st u le_rfl⟩

/-- Compact-operator-valued decoupled centered second-chaos block for state `st` at time `u`. -/
def stateDecoupledX {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) (u : ℝ × ℝ) (ω : Ω) :
    ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d)) := by
  classical
  exact if hu : u ∈ TimeSimplex T then
    decoupledChaosOperator hW1 hW2 hindep
      (statePullbackFlattening st ⟨u, hu⟩) (state_schatten_ex st ⟨u, hu⟩) ω
  else 0

lemma stateDecoupledX_of_mem {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) {u : ℝ × ℝ} (hu : u ∈ TimeSimplex T) (ω : Ω) :
    stateDecoupledX hW1 hW2 hindep st u ω =
      decoupledChaosOperator hW1 hW2 hindep
        (statePullbackFlattening st ⟨u, hu⟩) (state_schatten_ex st ⟨u, hu⟩) ω := by
  classical
  unfold stateDecoupledX
  split_ifs; rfl

/-- Compact-operator-valued Wick-centered same-family second-chaos block for `st` at time `u`. -/
def stateWickX {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    {M : LocalizedTimeModel d K T ℋ ℋ} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) (u : ℝ × ℝ) (ω : Ω) :
    ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d)) := by
  classical
  exact if hu : u ∈ TimeSimplex T then
    wickChaosOperator hW
      (statePullbackFlattening st ⟨u, hu⟩) (state_schatten_ex st ⟨u, hu⟩) ω
  else 0

lemma stateWickX_of_mem {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    {M : LocalizedTimeModel d K T ℋ ℋ} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) {u : ℝ × ℝ} (hu : u ∈ TimeSimplex T) (ω : Ω) :
    stateWickX hW st u ω =
      wickChaosOperator hW
        (statePullbackFlattening st ⟨u, hu⟩) (state_schatten_ex st ⟨u, hu⟩) ω := by
  classical
  unfold stateWickX
  split_ifs; rfl

lemma stateDecoupledX_coe_eq_lp {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω} {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    {M : LocalizedTimeModel d K T ℋ₁ ℋ₂} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) (u : ↥(TimeSimplex T)) (ω : Ω) :
    (stateDecoupledX hW1 hW2 hindep st u.1 ω : L2Freq d →L[ℝ] L2Freq d) =
      ((decoupledChaosLp hW1 hW2 hindep (statePullbackFlattening st u)
        (state_schatten_ex st u) ω :
          ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d))) :
        L2Freq d →L[ℝ] L2Freq d) :=
  congrArg Subtype.val
    ((stateDecoupledX_of_mem hW1 hW2 hindep st u.2 ω).trans
      (decoupledChaosOperator_apply hW1 hW2 hindep (statePullbackFlattening st u)
        (state_schatten_ex st u) ω))

lemma stateWickX_coe_eq_lp {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    {M : LocalizedTimeModel d K T ℋ ℋ} {jN jQ jM : ℕ}
    (st : CutoffBlockState M jN jQ jM) (u : ↥(TimeSimplex T)) (ω : Ω) :
    (stateWickX hW st u.1 ω : L2Freq d →L[ℝ] L2Freq d) =
      ((wickChaosLp hW (statePullbackFlattening st u) (state_schatten_ex st u) ω :
          ↥(compactOperator (RingHom.id ℝ) (L2Freq d) (L2Freq d))) :
        L2Freq d →L[ℝ] L2Freq d) :=
  congrArg Subtype.val
    ((stateWickX_of_mem hW st u.2 ω).trans
      (wickChaosOperator_apply hW (statePullbackFlattening st u) (state_schatten_ex st u) ω))

/-- Base four-flattening Schatten constant for `M` from `schatten_baseFourFlattening_le`. -/
def flatC1 {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) : ℝ :=
  (schatten_baseFourFlattening_le M.hK M.cs).choose

lemma flatC1_nonneg {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) : 0 ≤ flatC1 M :=
  (schatten_baseFourFlattening_le M.hK M.cs).choose_spec.1

private lemma sk_const_nonneg {d : ℕ} (sk : SoftIncidenceKernel d) : 0 ≤ sk.const := by
  rw [SoftIncidenceKernel.const_def]
  exact (integral_nonneg fun _ ↦ abs_nonneg _).trans (le_max_left _ _)

private lemma dyadicFlatScale_nonneg (d : ℕ) (r : ℝ) (jN jQ jM : ℕ) :
    0 ≤ dyadicFlatScale d r jN jQ jM := by
  rw [dyadicFlatScale_apply]
  have := (dyadicScale_pos jN).le; have := (dyadicScale_pos jQ).le
  have := (dyadicScale_pos jM).le; positivity

private lemma stateBase_flat_bound {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) {jN jQ jM : ℕ} (st : CutoffBlockState M jN jQ jM)
    (u : ↥(TimeSimplex T)) {r : ℝ} (hr : 2 ≤ r) :
    maxFlatteningSchattenNorm r (one_le_two.trans hr) (stateBaseFlattening st u) ≤
      flatC1 M * M.kDet jN * M.sk.const * M.C_m * dyadicFlatScale d r jN jQ jM := by
  have hm := ((schatten_baseFourFlattening_le M.hK M.cs).choose_spec.2
    (r := r) hr M.kDet M.gm M.sk (stateAmp st) (stateΛr st) jN jQ jM u.1
    (by rw [stateAmp_eq]; exact st.hm_smooth u)
    (by rw [stateAmp_eq]; exact st.hm_bdd u)).2.2.2.2
  have hsym : symbolNorm K jN jQ jM (stateAmp st (stateΛr st) jN jQ jM u.1) ≤ M.C_m := by
    rw [stateAmp_eq]; exact st.hm_size u
  have hk_abs : |M.kDet jN| = M.kDet jN := abs_of_pos (M.hkDet_pos jN)
  have hsk_nn : 0 ≤ M.sk.const := sk_const_nonneg M.sk
  have hk_nn : 0 ≤ M.kDet jN := (M.hkDet_pos jN).le
  have hflat_nn : 0 ≤ dyadicFlatScale d r jN jQ jM := dyadicFlatScale_nonneg d r jN jQ jM
  have hC1_eq : (schatten_baseFourFlattening_le M.hK M.cs).choose = flatC1 M := rfl
  rw [hC1_eq, hk_abs] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsym
    (mul_nonneg (mul_nonneg (flatC1_nonneg M) hk_nn) hsk_nn)) hflat_nn)

/-- Difference flattening Schatten constant for `M` (`schatten_baseFourFlattening_diff_le`). -/
def flatC2 {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) : ℝ :=
  (schatten_baseFourFlattening_diff_le M.hK M.cs).choose

lemma flatC2_nonneg {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) : 0 ≤ flatC2 M :=
  (schatten_baseFourFlattening_diff_le M.hK M.cs).choose_spec.1

private lemma stateBase_sub_flat_bound {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    {Λ₁ Λ₂ : GalerkinCutoff} {jN jQ jM : ℕ}
    (u v : ↥(TimeSimplex T)) {θ r : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ ass.theta0) (hr : 2 ≤ r) :
    maxFlatteningSchattenNorm r (one_le_two.trans hr)
        (subFourFlattening
          (stateBaseFlattening (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) u)
          (stateBaseFlattening (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) v)) ≤
      flatC2 M * M.kDet jN * M.sk.const *
        (ass.C_theta θ * (ass.Theta0 jN) ^ θ * (simplexDist u.1 v.1) ^ θ) *
        dyadicFlatScale d r jN jQ jM := by
  let st := pairStateOfModel M Λ₁ Λ₂ jN jQ jM
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hmu : ContDiff ℝ K (stateAmp st (stateΛr st) jN jQ jM u.1) := by
    rw [stateAmp_eq]; exact st.hm_smooth u
  have hmv : ContDiff ℝ K (stateAmp st (stateΛr st) jN jQ jM v.1) := by
    rw [stateAmp_eq]; exact st.hm_smooth v
  have hbu : ∀ k : Fin (K + 1), BddAbove (Set.range fun y ↦ ‖iteratedFDeriv ℝ k
      (rescaledAmplitude jN jQ jM (stateAmp st (stateΛr st) jN jQ jM u.1)) y‖) := by
    rw [stateAmp_eq]; exact st.hm_bdd u
  have hbv : ∀ k : Fin (K + 1), BddAbove (Set.range fun y ↦ ‖iteratedFDeriv ℝ k
      (rescaledAmplitude jN jQ jM (stateAmp st (stateΛr st) jN jQ jM v.1)) y‖) := by
    rw [stateAmp_eq]; exact st.hm_bdd v
  have hfd := ((schatten_baseFourFlattening_diff_le M.hK M.cs).choose_spec.2
    (r := r) hr M.kDet M.gm M.sk (stateAmp st) (stateΛr st) jN jQ jM u.1 v.1
    hmu hmv hbu hbv).2.2.2.2
  have hform_eq : stateBaseForm st u - stateBaseForm st v =
      fourLinearFormOfL2Kernel (fun x ↦
        baseKernel M.kDet M.cs M.gm M.sk (stateAmp st) (stateΛr st) jN jQ jM u.1 x -
        baseKernel M.kDet M.cs M.gm M.sk (stateAmp st) (stateΛr st) jN jQ jM v.1 x)
        ((memLp_baseKernel M.kDet M.cs M.gm M.sk (stateAmp st) (stateΛr st) jN jQ jM u.1
          hmu hbu).sub
          (memLp_baseKernel M.kDet M.cs M.gm M.sk (stateAmp st) (stateΛr st) jN jQ jM v.1
            hmv hbv)) :=
    (fourLinearFormOfL2Kernel_sub _ _).symm
  have hmax_eq := maxFlatteningSchattenNorm_eq_of_eq hr1 hform_eq
    (subFourFlattening (stateBaseFlattening st u) (stateBaseFlattening st v))
    (fourFlatteningSystemOfL2Kernel _ _)
  have hminc : symbolNorm K jN jQ jM (fun x ↦ stateAmp st (stateΛr st) jN jQ jM u.1 x -
      stateAmp st (stateΛr st) jN jQ jM v.1 x) ≤
      ass.C_theta θ * (ass.Theta0 jN) ^ θ * (simplexDist u.1 v.1) ^ θ := by
    have h1 := ass.m_inc hθ_pos hθ_le Λ₂ jN jQ jM u.1 u.2 v.1 v.2
    have h2' : (fun x ↦ stateAmp st (stateΛr st) jN jQ jM u.1 x -
        stateAmp st (stateΛr st) jN jQ jM v.1 x) =
        fun x ↦ M.m Λ₂ jN jQ jM u.1 x - M.m Λ₂ jN jQ jM v.1 x := by
      ext x; rw [stateAmp_eq, stateAmp_eq]; rfl
    rwa [h2']
  have hk_abs : |M.kDet jN| = M.kDet jN := abs_of_pos (M.hkDet_pos jN)
  have hsk_nn : 0 ≤ M.sk.const := sk_const_nonneg M.sk
  have hk_nn : 0 ≤ M.kDet jN := (M.hkDet_pos jN).le
  have hflat_nn : 0 ≤ dyadicFlatScale d r jN jQ jM := dyadicFlatScale_nonneg d r jN jQ jM
  have hC2_eq : (schatten_baseFourFlattening_diff_le M.hK M.cs).choose = flatC2 M := rfl
  rw [hC2_eq, hk_abs] at hfd
  change maxFlatteningSchattenNorm r hr1
    (subFourFlattening (stateBaseFlattening st u) (stateBaseFlattening st v)) ≤ _
  rw [hmax_eq]
  exact hfd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hminc
    (mul_nonneg (mul_nonneg (flatC2_nonneg M) hk_nn) hsk_nn)) hflat_nn)

private lemma statePullback_max_bound {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) {jN jQ jM : ℕ} (st : CutoffBlockState M jN jQ jM)
    (u : ↥(TimeSimplex T)) {r : ℝ} (hr : 2 ≤ r) {Cflat : ℝ}
    (hmax : maxFlatteningSchattenNorm r (one_le_two.trans hr) (stateBaseFlattening st u) ≤
      Cflat * M.kDet jN * M.sk.const * M.C_m * dyadicFlatScale d r jN jQ jM) :
    ((schatten ℝ r (one_le_two.trans hr)).gauge (statePullbackFlattening st u).f1).toReal +
        ((schatten ℝ r (one_le_two.trans hr)).gauge (statePullbackFlattening st u).f2).toReal +
        ((schatten ℝ r (one_le_two.trans hr)).gauge (statePullbackFlattening st u).f3).toReal +
        ((schatten ℝ r (one_le_two.trans hr)).gauge (statePullbackFlattening st u).f4).toReal ≤
      4 * Cflat * M.C_m * M.C_S ^ 2 * M.sk.const * M.gEnv jN *
        dyadicFlatScale d r jN jQ jM := by
  have hS := hasFourFlatteningSchatten_iff.mp (stateBaseFlattening_schatten st u hr)
  have hg := gauge_pullback_le hr (stateBaseFlattening st u)
    ⟨hS.2.1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2⟩ (stateS1Adj st u) (stateS2Adj st u)
  have hS1 : ‖stateS1Adj st u‖ ≤ M.C_S * M.amp1 jN := by
    rw [stateS1Adj, ContinuousLinearMap.adjoint.norm_map]
    exact st.hS1_size ⟨u.1.2, stateS_mem.1⟩
  have hS2 : ‖stateS2Adj st u‖ ≤ M.C_S * M.amp2 jN := by
    rw [stateS2Adj, ContinuousLinearMap.adjoint.norm_map]
    exact st.hS2_size ⟨u.1.1, stateS_mem.2⟩
  have hm_nn : 0 ≤ maxFlatteningSchattenNorm r (one_le_two.trans hr)
      (stateBaseFlattening st u) := by
    rw [maxFlatteningSchattenNorm_def]; positivity
  have hprod : ‖stateS1Adj st u‖ * ‖stateS2Adj st u‖ *
      maxFlatteningSchattenNorm r (one_le_two.trans hr) (stateBaseFlattening st u) ≤
      Cflat * M.C_m * M.C_S ^ 2 * M.sk.const * M.gEnv jN *
        dyadicFlatScale d r jN jQ jM := by
    have h12 : ‖stateS1Adj st u‖ * ‖stateS2Adj st u‖ ≤
        M.C_S ^ 2 * M.amp1 jN * M.amp2 jN :=
      (mul_le_mul hS1 hS2 (norm_nonneg _)
        (mul_nonneg M.hC_S_nonneg (M.hamp1_pos jN).le)).trans_eq (by ring)
    refine (mul_le_mul h12 hmax hm_nn
      (mul_nonneg (mul_nonneg (sq_nonneg M.C_S) (M.hamp1_pos jN).le)
        (M.hamp2_pos jN).le)).trans_eq ?_
    simp only [LocalizedTimeModel.gEnv_apply, totalCenteredEnvelope_apply]; ring
  have g1 : ((schatten ℝ r (one_le_two.trans hr)).gauge (statePullbackFlattening st u).f1).toReal ≤
      ‖stateS1Adj st u‖ * ‖stateS2Adj st u‖ *
        maxFlatteningSchattenNorm r (one_le_two.trans hr) (stateBaseFlattening st u) := hg.1
  have g2 : ((schatten ℝ r (one_le_two.trans hr)).gauge (statePullbackFlattening st u).f2).toReal ≤
      ‖stateS1Adj st u‖ * ‖stateS2Adj st u‖ *
        maxFlatteningSchattenNorm r (one_le_two.trans hr) (stateBaseFlattening st u) := hg.2.1
  have g3 : ((schatten ℝ r (one_le_two.trans hr)).gauge (statePullbackFlattening st u).f3).toReal ≤
      ‖stateS1Adj st u‖ * ‖stateS2Adj st u‖ *
        maxFlatteningSchattenNorm r (one_le_two.trans hr) (stateBaseFlattening st u) := hg.2.2.1
  have g4 : ((schatten ℝ r (one_le_two.trans hr)).gauge (statePullbackFlattening st u).f4).toReal ≤
      ‖stateS1Adj st u‖ * ‖stateS2Adj st u‖ *
        maxFlatteningSchattenNorm r (one_le_two.trans hr) (stateBaseFlattening st u) := hg.2.2.2
  linarith [g1, g2, g3, g4, hprod]

private lemma statePullback_inc_bound {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    {Λ₁ Λ₂ : GalerkinCutoff} {jN jQ jM : ℕ}
    (u v : ↥(TimeSimplex T)) {θ r : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ ass.theta0) (hr : 2 ≤ r)
    {Cflat : ℝ} (hCflat : 0 ≤ Cflat)
    (hFv_max : maxFlatteningSchattenNorm r (one_le_two.trans hr)
        (stateBaseFlattening (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) v) ≤
      Cflat * M.kDet jN * M.sk.const * M.C_m * dyadicFlatScale d r jN jQ jM)
    (hmax_diff : maxFlatteningSchattenNorm r (one_le_two.trans hr)
        (subFourFlattening
          (stateBaseFlattening (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) u)
          (stateBaseFlattening (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) v)) ≤
      Cflat * M.kDet jN * M.sk.const *
        (ass.C_theta θ * (ass.Theta0 jN) ^ θ * (simplexDist u.1 v.1) ^ θ) *
        dyadicFlatScale d r jN jQ jM) :
    gaugeSubSum (r := r) (one_le_two.trans hr)
        (statePullbackFlattening (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) u)
        (statePullbackFlattening (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) v) ≤
      4 * Cflat * ass.C_theta θ * (M.C_S ^ 2 + 2 * M.C_m * M.C_S) *
        M.sk.const * M.gEnv jN *
        (1 + ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN) ^ θ *
        dyadicFlatScale d r jN jQ jM * (simplexDist u.1 v.1) ^ θ := by
  let st := pairStateOfModel M Λ₁ Λ₂ jN jQ jM
  have hr1 : 1 ≤ r := one_le_two.trans hr
  have hSu := hasFourFlatteningSchatten_iff.mp (stateBaseFlattening_schatten st u hr)
  have hSv := hasFourFlatteningSchatten_iff.mp (stateBaseFlattening_schatten st v hr)
  have hgauge := gaugeSubSum_pullback_sub_le hr (stateBaseFlattening st u)
    (stateBaseFlattening st v) ⟨hSu.2.1, hSu.2.2.1, hSu.2.2.2.1, hSu.2.2.2.2⟩
    ⟨hSv.2.1, hSv.2.2.1, hSv.2.2.2.1, hSv.2.2.2.2⟩
    (stateS1Adj st u) (stateS1Adj st v) (stateS2Adj st u) (stateS2Adj st v)
  have hsk_nn : 0 ≤ M.sk.const := sk_const_nonneg M.sk
  have hflat_nn : 0 ≤ dyadicFlatScale d r jN jQ jM := dyadicFlatScale_nonneg d r jN jQ jM
  have hdist_nn : 0 ≤ simplexDist u.1 v.1 := by rw [simplexDist_apply]; positivity
  have hCm_nn : 0 ≤ M.C_m := M.hC_m_nonneg
  have hCS_nn : 0 ≤ M.C_S := M.hC_S_nonneg
  have hg_nn : 0 ≤ M.gEnv jN := (M.gEnv_pos jN).le
  have hCth_nn : 0 ≤ ass.C_theta θ := ass.hC_theta_nonneg θ
  have hΘ0_le : (ass.Theta0 jN) ^ θ ≤
      (1 + ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN) ^ θ :=
    Real.rpow_le_rpow (ass.hTheta0_nonneg jN)
      (by linarith [ass.hTheta1_nonneg jN, ass.hTheta2_nonneg jN]) hθ_pos.le
  have hΘ1_le : (ass.Theta1 jN) ^ θ ≤
      (1 + ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN) ^ θ :=
    Real.rpow_le_rpow (ass.hTheta1_nonneg jN)
      (by linarith [ass.hTheta0_nonneg jN, ass.hTheta2_nonneg jN]) hθ_pos.le
  have hΘ2_le : (ass.Theta2 jN) ^ θ ≤
      (1 + ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN) ^ θ :=
    Real.rpow_le_rpow (ass.hTheta2_nonneg jN)
      (by linarith [ass.hTheta0_nonneg jN, ass.hTheta1_nonneg jN]) hθ_pos.le
  have hS1_u : ‖stateS1Adj st u‖ ≤ M.C_S * M.amp1 jN := by
    rw [stateS1Adj, ContinuousLinearMap.adjoint.norm_map]
    exact st.hS1_size ⟨u.1.2, stateS_mem.1⟩
  have hS1_v : ‖stateS1Adj st v‖ ≤ M.C_S * M.amp1 jN := by
    rw [stateS1Adj, ContinuousLinearMap.adjoint.norm_map]
    exact st.hS1_size ⟨v.1.2, stateS_mem.1⟩
  have hS2_u : ‖stateS2Adj st u‖ ≤ M.C_S * M.amp2 jN := by
    rw [stateS2Adj, ContinuousLinearMap.adjoint.norm_map]
    exact st.hS2_size ⟨u.1.1, stateS_mem.2⟩
  have hS1_diff : ‖stateS1Adj st u - stateS1Adj st v‖ ≤
      ass.C_theta θ * M.amp1 jN * (ass.Theta1 jN) ^ θ * (simplexDist u.1 v.1) ^ θ := by
    rw [stateS1Adj, stateS1Adj, ← map_sub, ContinuousLinearMap.adjoint.norm_map]
    have h1 : ‖M.S1 Λ₂ jN u.1.2 - M.S1 Λ₂ jN v.1.2‖ ≤
        ass.C_theta θ * M.amp1 jN * (ass.Theta1 jN) ^ θ * |u.1.2 - v.1.2| ^ θ :=
      ass.S1_inc hθ_pos hθ_le Λ₂ jN u.1.2 stateS_mem.1 v.1.2 stateS_mem.1
    have hdist : |u.1.2 - v.1.2| ^ θ ≤ (simplexDist u.1 v.1) ^ θ := by
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hθ_pos.le
      rw [simplexDist_apply]; linarith [abs_nonneg (u.1.1 - v.1.1)]
    exact h1.trans (mul_le_mul_of_nonneg_left hdist
      (mul_nonneg (mul_nonneg hCth_nn (M.hamp1_pos jN).le)
        (Real.rpow_nonneg (ass.hTheta1_nonneg jN) θ)))
  have hS2_diff : ‖stateS2Adj st u - stateS2Adj st v‖ ≤
      ass.C_theta θ * M.amp2 jN * (ass.Theta2 jN) ^ θ * (simplexDist u.1 v.1) ^ θ := by
    rw [stateS2Adj, stateS2Adj, ← map_sub, ContinuousLinearMap.adjoint.norm_map]
    have h2 : ‖M.S2 Λ₂ jN u.1.1 - M.S2 Λ₂ jN v.1.1‖ ≤
        ass.C_theta θ * M.amp2 jN * (ass.Theta2 jN) ^ θ * |u.1.1 - v.1.1| ^ θ :=
      ass.S2_inc hθ_pos hθ_le Λ₂ jN u.1.1 stateS_mem.2 v.1.1 stateS_mem.2
    have hdist : |u.1.1 - v.1.1| ^ θ ≤ (simplexDist u.1 v.1) ^ θ := by
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hθ_pos.le
      rw [simplexDist_apply]; linarith [abs_nonneg (u.1.2 - v.1.2)]
    exact h2.trans (mul_le_mul_of_nonneg_left hdist
      (mul_nonneg (mul_nonneg hCth_nn (M.hamp2_pos jN).le)
        (Real.rpow_nonneg (ass.hTheta2_nonneg jN) θ)))
  have hFv_nn : 0 ≤ maxFlatteningSchattenNorm r hr1 (stateBaseFlattening st v) := by
    rw [maxFlatteningSchattenNorm_def]; positivity
  have hmax_diff_nn : 0 ≤ maxFlatteningSchattenNorm r hr1
      (subFourFlattening (stateBaseFlattening st u) (stateBaseFlattening st v)) := by
    rw [maxFlatteningSchattenNorm_def]; positivity
  have htail_nn : 0 ≤ dyadicFlatScale d r jN jQ jM * (simplexDist u.1 v.1) ^ θ :=
    mul_nonneg hflat_nn (Real.rpow_nonneg hdist_nn θ)
  have ht1 : ‖stateS1Adj st u‖ * ‖stateS2Adj st u‖ *
      maxFlatteningSchattenNorm r hr1
        (subFourFlattening (stateBaseFlattening st u) (stateBaseFlattening st v)) ≤
      Cflat * ass.C_theta θ * M.C_S ^ 2 * M.sk.const * M.gEnv jN *
        (1 + ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN) ^ θ *
        dyadicFlatScale d r jN jQ jM * (simplexDist u.1 v.1) ^ θ := by
    have h12 : ‖stateS1Adj st u‖ * ‖stateS2Adj st u‖ ≤
        M.C_S ^ 2 * M.amp1 jN * M.amp2 jN :=
      (mul_le_mul hS1_u hS2_u (norm_nonneg _) (mul_nonneg hCS_nn (M.hamp1_pos jN).le)).trans_eq
        (by ring)
    refine (mul_le_mul h12 hmax_diff hmax_diff_nn
      (mul_nonneg (mul_nonneg (sq_nonneg M.C_S) (M.hamp1_pos jN).le)
        (M.hamp2_pos jN).le)).trans ?_
    calc M.C_S ^ 2 * M.amp1 jN * M.amp2 jN * (Cflat * M.kDet jN * M.sk.const *
          (ass.C_theta θ * (ass.Theta0 jN) ^ θ * (simplexDist u.1 v.1) ^ θ) *
          dyadicFlatScale d r jN jQ jM)
        = (Cflat * ass.C_theta θ * M.C_S ^ 2 * M.sk.const * M.gEnv jN) *
            ((ass.Theta0 jN) ^ θ * (dyadicFlatScale d r jN jQ jM * (simplexDist u.1 v.1) ^ θ)) :=
          by simp only [LocalizedTimeModel.gEnv_apply, totalCenteredEnvelope_apply]; ring
      _ ≤ (Cflat * ass.C_theta θ * M.C_S ^ 2 * M.sk.const * M.gEnv jN) *
            ((1 + ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN) ^ θ *
              (dyadicFlatScale d r jN jQ jM * (simplexDist u.1 v.1) ^ θ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΘ0_le htail_nn) (by positivity)
      _ = _ := by ring
  have ht2 : ‖stateS1Adj st u - stateS1Adj st v‖ * ‖stateS2Adj st u‖ *
      maxFlatteningSchattenNorm r hr1 (stateBaseFlattening st v) ≤
      Cflat * ass.C_theta θ * (M.C_m * M.C_S) * M.sk.const * M.gEnv jN *
        (1 + ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN) ^ θ *
        dyadicFlatScale d r jN jQ jM * (simplexDist u.1 v.1) ^ θ := by
    have hnn12 : 0 ≤ (ass.C_theta θ * M.amp1 jN * (ass.Theta1 jN) ^ θ *
        (simplexDist u.1 v.1) ^ θ) * (M.C_S * M.amp2 jN) :=
      mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg hCth_nn (M.hamp1_pos jN).le)
          (Real.rpow_nonneg (ass.hTheta1_nonneg jN) θ)) (Real.rpow_nonneg hdist_nn θ))
        (mul_nonneg hCS_nn (M.hamp2_pos jN).le)
    have h12 : ‖stateS1Adj st u - stateS1Adj st v‖ * ‖stateS2Adj st u‖ ≤
        (ass.C_theta θ * M.amp1 jN * (ass.Theta1 jN) ^ θ * (simplexDist u.1 v.1) ^ θ) *
          (M.C_S * M.amp2 jN) :=
      mul_le_mul hS1_diff hS2_u (norm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg hCth_nn (M.hamp1_pos jN).le)
          (Real.rpow_nonneg (ass.hTheta1_nonneg jN) θ)) (Real.rpow_nonneg hdist_nn θ))
    refine (mul_le_mul h12 hFv_max hFv_nn hnn12).trans ?_
    calc (ass.C_theta θ * M.amp1 jN * (ass.Theta1 jN) ^ θ * (simplexDist u.1 v.1) ^ θ) *
          (M.C_S * M.amp2 jN) *
          (Cflat * M.kDet jN * M.sk.const * M.C_m * dyadicFlatScale d r jN jQ jM)
        = (Cflat * ass.C_theta θ * (M.C_m * M.C_S) * M.sk.const * M.gEnv jN) *
            ((ass.Theta1 jN) ^ θ * (dyadicFlatScale d r jN jQ jM * (simplexDist u.1 v.1) ^ θ)) :=
          by simp only [LocalizedTimeModel.gEnv_apply, totalCenteredEnvelope_apply]; ring
      _ ≤ (Cflat * ass.C_theta θ * (M.C_m * M.C_S) * M.sk.const * M.gEnv jN) *
            ((1 + ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN) ^ θ *
              (dyadicFlatScale d r jN jQ jM * (simplexDist u.1 v.1) ^ θ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΘ1_le htail_nn) (by positivity)
      _ = _ := by ring
  have ht3 : ‖stateS1Adj st v‖ * ‖stateS2Adj st u - stateS2Adj st v‖ *
      maxFlatteningSchattenNorm r hr1 (stateBaseFlattening st v) ≤
      Cflat * ass.C_theta θ * (M.C_m * M.C_S) * M.sk.const * M.gEnv jN *
        (1 + ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN) ^ θ *
        dyadicFlatScale d r jN jQ jM * (simplexDist u.1 v.1) ^ θ := by
    have hnn12 : 0 ≤ (M.C_S * M.amp1 jN) *
        (ass.C_theta θ * M.amp2 jN * (ass.Theta2 jN) ^ θ * (simplexDist u.1 v.1) ^ θ) :=
      mul_nonneg (mul_nonneg hCS_nn (M.hamp1_pos jN).le)
        (mul_nonneg (mul_nonneg (mul_nonneg hCth_nn (M.hamp2_pos jN).le)
          (Real.rpow_nonneg (ass.hTheta2_nonneg jN) θ)) (Real.rpow_nonneg hdist_nn θ))
    have h12 : ‖stateS1Adj st v‖ * ‖stateS2Adj st u - stateS2Adj st v‖ ≤
        (M.C_S * M.amp1 jN) *
          (ass.C_theta θ * M.amp2 jN * (ass.Theta2 jN) ^ θ * (simplexDist u.1 v.1) ^ θ) :=
      mul_le_mul hS1_v hS2_diff (norm_nonneg _) (mul_nonneg hCS_nn (M.hamp1_pos jN).le)
    refine (mul_le_mul h12 hFv_max hFv_nn hnn12).trans ?_
    calc (M.C_S * M.amp1 jN) *
          (ass.C_theta θ * M.amp2 jN * (ass.Theta2 jN) ^ θ * (simplexDist u.1 v.1) ^ θ) *
          (Cflat * M.kDet jN * M.sk.const * M.C_m * dyadicFlatScale d r jN jQ jM)
        = (Cflat * ass.C_theta θ * (M.C_m * M.C_S) * M.sk.const * M.gEnv jN) *
            ((ass.Theta2 jN) ^ θ * (dyadicFlatScale d r jN jQ jM * (simplexDist u.1 v.1) ^ θ)) :=
          by simp only [LocalizedTimeModel.gEnv_apply, totalCenteredEnvelope_apply]; ring
      _ ≤ (Cflat * ass.C_theta θ * (M.C_m * M.C_S) * M.sk.const * M.gEnv jN) *
            ((1 + ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN) ^ θ *
              (dyadicFlatScale d r jN jQ jM * (simplexDist u.1 v.1) ^ θ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΘ2_le htail_nn) (by positivity)
      _ = _ := by ring
  refine hgauge.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add ht1 ht2) ht3)
    (by norm_num)).trans_eq ?_)
  ring

/-- Combined flattening Schatten constant `max (flatC1 M) (flatC2 M)` for state bounds. -/
def stateBlockCflat {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) : ℝ :=
  max (flatC1 M) (flatC2 M)

lemma stateBlockCflat_nonneg {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂]
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) : 0 ≤ stateBlockCflat M :=
  le_max_of_le_left (flatC1_nonneg M)

private lemma norm_coe_compact_eq {𝒞₀ ℰ₀ : Type*} [NormedAddCommGroup 𝒞₀]
    [InnerProductSpace ℝ 𝒞₀] [NormedAddCommGroup ℰ₀] [InnerProductSpace ℝ ℰ₀]
    {a c : ↥(compactOperator (RingHom.id ℝ) 𝒞₀ ℰ₀)} (hac : a = c) :
    ‖a‖ = ‖(c : 𝒞₀ →L[ℝ] ℰ₀)‖ := by
  subst hac; rfl

private lemma norm_sub_coe_compact_eq {𝒞₀ ℰ₀ : Type*} [NormedAddCommGroup 𝒞₀]
    [InnerProductSpace ℝ 𝒞₀] [NormedAddCommGroup ℰ₀] [InnerProductSpace ℝ ℰ₀]
    {a b c d : ↥(compactOperator (RingHom.id ℝ) 𝒞₀ ℰ₀)} (hac : a = c) (hbd : b = d) :
    ‖a - b‖ = ‖(c : 𝒞₀ →L[ℝ] ℰ₀) - (d : 𝒞₀ →L[ℝ] ℰ₀)‖ := by
  subst hac hbd; rfl

theorem stateDecoupledX_bounds {d K : ℕ} {T : ℝ} {ℋ₁ ℋ₂ Ω : Type*}
    [NormedAddCommGroup ℋ₁] [InnerProductSpace ℝ ℋ₁] [CompleteSpace ℋ₁] [SeparableSpace ℋ₁]
    [NormedAddCommGroup ℋ₂] [InnerProductSpace ℝ ℋ₂] [CompleteSpace ℋ₂] [SeparableSpace ℋ₂]
    [MeasurableSpace Ω] {P : Measure Ω}
    {W1 : ℋ₁ →ₗ[ℝ] (Ω → ℝ)} {W2 : ℋ₂ →ₗ[ℝ] (Ω → ℝ)}
    (hW1 : IsIsonormalProcess W1 P) (hW2 : IsIsonormalProcess W2 P)
    (hindep : IndepFun (fun ω (h : ℋ₁) ↦ W1 h ω) (fun ω (h : ℋ₂) ↦ W2 h ω) P)
    (M : LocalizedTimeModel d K T ℋ₁ ℋ₂) (ass : TimeRegularityAssumption M)
    {Λ₁ Λ₂ : GalerkinCutoff} {jN jQ jM : ℕ} {θ p0 r : ℝ}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ ass.theta0) (hp0 : 2 ≤ p0) (hpr : p0 ≤ r) :
    (∀ u ∈ TimeSimplex T,
      MemLp (stateDecoupledX hW1 hW2 hindep (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) u)
        (ENNReal.ofReal p0) P) ∧
    (∀ u ∈ TimeSimplex T,
      (eLpNorm (fun ω ↦ ‖stateDecoupledX hW1 hW2 hindep
          (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) u ω‖)
        (ENNReal.ofReal p0) P).toReal ≤
        32 * r * stateBlockCflat M * M.C_m * M.C_S ^ 2 * M.sk.const * M.gEnv jN *
          dyadicFlatScale d r jN jQ jM) ∧
    (∀ u ∈ TimeSimplex T, ∀ v ∈ TimeSimplex T,
      (eLpNorm (fun ω ↦
        ‖stateDecoupledX hW1 hW2 hindep (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) u ω -
          stateDecoupledX hW1 hW2 hindep (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) v ω‖)
        (ENNReal.ofReal p0) P).toReal ≤
        32 * r * stateBlockCflat M * ass.C_theta θ * (M.C_S ^ 2 + 2 * M.C_m * M.C_S) *
          M.sk.const * M.gEnv jN *
          (1 + ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN) ^ θ *
          dyadicFlatScale d r jN jQ jM * (simplexDist u v) ^ θ) := by
  have _ := hW1.isProbabilityMeasure
  have hsk_nn : 0 ≤ M.sk.const := sk_const_nonneg M.sk
  have hflat_nn : 0 ≤ dyadicFlatScale d r jN jQ jM := dyadicFlatScale_nonneg d r jN jQ jM
  let st := pairStateOfModel M Λ₁ Λ₂ jN jQ jM
  have hr : 2 ≤ r := hp0.trans hpr
  have hr1 : 1 ≤ r := one_le_two.trans hr
  let Cflat := stateBlockCflat M
  have hCflat : 0 ≤ Cflat := stateBlockCflat_nonneg M
  have hmax1 : ∀ (u : ↥(TimeSimplex T)),
      maxFlatteningSchattenNorm r hr1 (stateBaseFlattening st u) ≤
        Cflat * M.kDet jN * M.sk.const * M.C_m * dyadicFlatScale d r jN jQ jM := fun u ↦ by
    have hk_nn := (M.hkDet_pos jN).le
    have hCm_nn := M.hC_m_nonneg
    exact (stateBase_flat_bound M st u hr).trans (by gcongr; exact le_max_left _ _)
  have hmax2 : ∀ (u v : ↥(TimeSimplex T)),
      maxFlatteningSchattenNorm r hr1
          (subFourFlattening (stateBaseFlattening st u) (stateBaseFlattening st v)) ≤
        Cflat * M.kDet jN * M.sk.const *
          (ass.C_theta θ * (ass.Theta0 jN) ^ θ * (simplexDist u.1 v.1) ^ θ) *
          dyadicFlatScale d r jN jQ jM := fun u v ↦ by
    have hk_nn := (M.hkDet_pos jN).le
    have hCth_nn := ass.hC_theta_nonneg θ
    have hΘ0_nn := Real.rpow_nonneg (ass.hTheta0_nonneg jN) θ
    have hdist_nn : 0 ≤ (simplexDist u.1 v.1) ^ θ :=
      Real.rpow_nonneg (by rw [simplexDist_apply]; positivity) θ
    exact (stateBase_sub_flat_bound M ass u v hθ_pos hθ_le hr).trans
      (by gcongr; exact le_max_right _ _)
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu v hv ↦ ?_⟩
  · have hS := hasFourFlatteningSchatten_iff.mp (statePullbackFlattening_schatten st ⟨u, hu⟩ hr)
    have hmem := memLp_decoupledChaosOperator hW1 hW2 hindep (statePullbackFlattening st ⟨u, hu⟩)
      (state_schatten_ex st ⟨u, hu⟩) hp0 hpr hr1 hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2
    exact hmem.ae_eq
      (Eventually.of_forall fun ω ↦ (stateDecoupledX_of_mem hW1 hW2 hindep st hu ω).symm)
  · have hS := hasFourFlatteningSchatten_iff.mp (statePullbackFlattening_schatten st ⟨u, hu⟩ hr)
    have hle := eLpNorm_opNorm_decoupledChaos_le hW1 hW2 hindep (statePullbackFlattening st ⟨u, hu⟩)
      (state_schatten_ex st ⟨u, hu⟩) hp0 hpr hr1 hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2
    have hbd := statePullback_max_bound M st ⟨u, hu⟩ hr (hmax1 ⟨u, hu⟩)
    have heq : (fun ω ↦ ‖stateDecoupledX hW1 hW2 hindep st u ω‖) =
        fun ω ↦ ‖(decoupledChaosOperator hW1 hW2 hindep (statePullbackFlattening st ⟨u, hu⟩)
          (state_schatten_ex st ⟨u, hu⟩) ω : L2Freq d →L[ℝ] L2Freq d)‖ :=
      funext fun ω ↦ norm_coe_compact_eq (stateDecoupledX_of_mem hW1 hW2 hindep st hu ω)
    change (eLpNorm (fun ω ↦ ‖stateDecoupledX hW1 hW2 hindep st u ω‖)
      (ENNReal.ofReal p0) P).toReal ≤ _
    rw [heq]
    exact (hle.trans (mul_le_mul_of_nonneg_left hbd (by linarith))).trans_eq (by ring)
  · have hSu := hasFourFlatteningSchatten_iff.mp (statePullbackFlattening_schatten st ⟨u, hu⟩ hr)
    have hSv := hasFourFlatteningSchatten_iff.mp (statePullbackFlattening_schatten st ⟨v, hv⟩ hr)
    have hle := eLpNorm_opNorm_decoupledChaos_sub_le hW1 hW2 hindep
      (statePullbackFlattening st ⟨u, hu⟩) (statePullbackFlattening st ⟨v, hv⟩)
      (state_schatten_ex st ⟨u, hu⟩) (state_schatten_ex st ⟨v, hv⟩) hp0 hpr hr1
      (Submodule.sub_mem _ hSu.2.1 hSv.2.1) (Submodule.sub_mem _ hSu.2.2.1 hSv.2.2.1)
      (Submodule.sub_mem _ hSu.2.2.2.1 hSv.2.2.2.1) (Submodule.sub_mem _ hSu.2.2.2.2 hSv.2.2.2.2)
    have hinc := statePullback_inc_bound M ass ⟨u, hu⟩ ⟨v, hv⟩ hθ_pos hθ_le hr hCflat
      (hmax1 ⟨v, hv⟩) (hmax2 ⟨u, hu⟩ ⟨v, hv⟩)
    rw [gaugeSubSum_def] at hinc
    have heq : (fun ω ↦ ‖stateDecoupledX hW1 hW2 hindep st u ω -
          stateDecoupledX hW1 hW2 hindep st v ω‖) =
        fun ω ↦ ‖(decoupledChaosOperator hW1 hW2 hindep (statePullbackFlattening st ⟨u, hu⟩)
            (state_schatten_ex st ⟨u, hu⟩) ω : L2Freq d →L[ℝ] L2Freq d) -
          (decoupledChaosOperator hW1 hW2 hindep (statePullbackFlattening st ⟨v, hv⟩)
            (state_schatten_ex st ⟨v, hv⟩) ω : L2Freq d →L[ℝ] L2Freq d)‖ :=
      funext fun ω ↦ norm_sub_coe_compact_eq
        (stateDecoupledX_of_mem hW1 hW2 hindep st hu ω)
        (stateDecoupledX_of_mem hW1 hW2 hindep st hv ω)
    change (eLpNorm (fun ω ↦ ‖stateDecoupledX hW1 hW2 hindep st u ω -
      stateDecoupledX hW1 hW2 hindep st v ω‖) (ENNReal.ofReal p0) P).toReal ≤ _
    rw [heq]
    exact (hle.trans (mul_le_mul_of_nonneg_left hinc (by linarith))).trans_eq (by ring)

theorem stateWickX_bounds {d K : ℕ} {T : ℝ} {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P)
    (M : LocalizedTimeModel d K T ℋ ℋ) (ass : TimeRegularityAssumption M)
    {Λ₁ Λ₂ : GalerkinCutoff} {jN jQ jM : ℕ} {θ p0 r : ℝ}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ ass.theta0) (hp0 : 2 ≤ p0) (hpr : p0 ≤ r) :
    (∀ u ∈ TimeSimplex T,
      MemLp (stateWickX hW (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) u) (ENNReal.ofReal p0) P) ∧
    (∀ u ∈ TimeSimplex T,
      (eLpNorm (fun ω ↦ ‖stateWickX hW (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) u ω‖)
        (ENNReal.ofReal p0) P).toReal ≤
        64 * r * stateBlockCflat M * M.C_m * M.C_S ^ 2 * M.sk.const * M.gEnv jN *
          dyadicFlatScale d r jN jQ jM) ∧
    (∀ u ∈ TimeSimplex T, ∀ v ∈ TimeSimplex T,
      (eLpNorm (fun ω ↦
        ‖stateWickX hW (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) u ω -
          stateWickX hW (pairStateOfModel M Λ₁ Λ₂ jN jQ jM) v ω‖)
        (ENNReal.ofReal p0) P).toReal ≤
        64 * r * stateBlockCflat M * ass.C_theta θ * (M.C_S ^ 2 + 2 * M.C_m * M.C_S) *
          M.sk.const * M.gEnv jN *
          (1 + ass.Theta0 jN + ass.Theta1 jN + ass.Theta2 jN) ^ θ *
          dyadicFlatScale d r jN jQ jM * (simplexDist u v) ^ θ) := by
  have _ := hW.isProbabilityMeasure
  have hsk_nn : 0 ≤ M.sk.const := sk_const_nonneg M.sk
  have hflat_nn : 0 ≤ dyadicFlatScale d r jN jQ jM := dyadicFlatScale_nonneg d r jN jQ jM
  let st := pairStateOfModel M Λ₁ Λ₂ jN jQ jM
  have hr : 2 ≤ r := hp0.trans hpr
  have hr1 : 1 ≤ r := one_le_two.trans hr
  let Cflat := stateBlockCflat M
  have hCflat : 0 ≤ Cflat := stateBlockCflat_nonneg M
  have hmax1 : ∀ (u : ↥(TimeSimplex T)),
      maxFlatteningSchattenNorm r hr1 (stateBaseFlattening st u) ≤
        Cflat * M.kDet jN * M.sk.const * M.C_m * dyadicFlatScale d r jN jQ jM := fun u ↦ by
    have hk_nn := (M.hkDet_pos jN).le
    have hCm_nn := M.hC_m_nonneg
    exact (stateBase_flat_bound M st u hr).trans (by gcongr; exact le_max_left _ _)
  have hmax2 : ∀ (u v : ↥(TimeSimplex T)),
      maxFlatteningSchattenNorm r hr1
          (subFourFlattening (stateBaseFlattening st u) (stateBaseFlattening st v)) ≤
        Cflat * M.kDet jN * M.sk.const *
          (ass.C_theta θ * (ass.Theta0 jN) ^ θ * (simplexDist u.1 v.1) ^ θ) *
          dyadicFlatScale d r jN jQ jM := fun u v ↦ by
    have hk_nn := (M.hkDet_pos jN).le
    have hCth_nn := ass.hC_theta_nonneg θ
    have hΘ0_nn := Real.rpow_nonneg (ass.hTheta0_nonneg jN) θ
    have hdist_nn : 0 ≤ (simplexDist u.1 v.1) ^ θ :=
      Real.rpow_nonneg (by rw [simplexDist_apply]; positivity) θ
    exact (stateBase_sub_flat_bound M ass u v hθ_pos hθ_le hr).trans
      (by gcongr; exact le_max_right _ _)
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu v hv ↦ ?_⟩
  · have hS := hasFourFlatteningSchatten_iff.mp (statePullbackFlattening_schatten st ⟨u, hu⟩ hr)
    have hmem := memLp_wickChaosOperator hW (statePullbackFlattening st ⟨u, hu⟩)
      (state_schatten_ex st ⟨u, hu⟩) hp0 hpr hr1 hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2
    exact hmem.ae_eq (Eventually.of_forall fun ω ↦ (stateWickX_of_mem hW st hu ω).symm)
  · have hS := hasFourFlatteningSchatten_iff.mp (statePullbackFlattening_schatten st ⟨u, hu⟩ hr)
    have hle := eLpNorm_opNorm_wickChaos_le hW (statePullbackFlattening st ⟨u, hu⟩)
      (state_schatten_ex st ⟨u, hu⟩) hp0 hpr hr1 hS.2.1 hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2
    have hbd := statePullback_max_bound M st ⟨u, hu⟩ hr (hmax1 ⟨u, hu⟩)
    have heq : (fun ω ↦ ‖stateWickX hW st u ω‖) =
        fun ω ↦ ‖(wickChaosOperator hW (statePullbackFlattening st ⟨u, hu⟩)
          (state_schatten_ex st ⟨u, hu⟩) ω : L2Freq d →L[ℝ] L2Freq d)‖ :=
      funext fun ω ↦ norm_coe_compact_eq (stateWickX_of_mem hW st hu ω)
    change (eLpNorm (fun ω ↦ ‖stateWickX hW st u ω‖) (ENNReal.ofReal p0) P).toReal ≤ _
    rw [heq]
    exact (hle.trans (mul_le_mul_of_nonneg_left hbd (by linarith))).trans_eq (by ring)
  · have hSu := hasFourFlatteningSchatten_iff.mp (statePullbackFlattening_schatten st ⟨u, hu⟩ hr)
    have hSv := hasFourFlatteningSchatten_iff.mp (statePullbackFlattening_schatten st ⟨v, hv⟩ hr)
    have hle := eLpNorm_opNorm_wickChaos_sub_le hW
      (statePullbackFlattening st ⟨u, hu⟩) (statePullbackFlattening st ⟨v, hv⟩)
      (state_schatten_ex st ⟨u, hu⟩) (state_schatten_ex st ⟨v, hv⟩) hp0 hpr hr1
      (Submodule.sub_mem _ hSu.2.1 hSv.2.1) (Submodule.sub_mem _ hSu.2.2.1 hSv.2.2.1)
      (Submodule.sub_mem _ hSu.2.2.2.1 hSv.2.2.2.1) (Submodule.sub_mem _ hSu.2.2.2.2 hSv.2.2.2.2)
    have hinc := statePullback_inc_bound M ass ⟨u, hu⟩ ⟨v, hv⟩ hθ_pos hθ_le hr hCflat
      (hmax1 ⟨v, hv⟩) (hmax2 ⟨u, hu⟩ ⟨v, hv⟩)
    rw [gaugeSubSum_def] at hinc
    have heq : (fun ω ↦ ‖stateWickX hW st u ω - stateWickX hW st v ω‖) =
        fun ω ↦ ‖(wickChaosOperator hW (statePullbackFlattening st ⟨u, hu⟩)
            (state_schatten_ex st ⟨u, hu⟩) ω : L2Freq d →L[ℝ] L2Freq d) -
          (wickChaosOperator hW (statePullbackFlattening st ⟨v, hv⟩)
            (state_schatten_ex st ⟨v, hv⟩) ω : L2Freq d →L[ℝ] L2Freq d)‖ :=
      funext fun ω ↦ norm_sub_coe_compact_eq
        (stateWickX_of_mem hW st hu ω)
        (stateWickX_of_mem hW st hv ω)
    change (eLpNorm (fun ω ↦ ‖stateWickX hW st u ω - stateWickX hW st v ω‖)
      (ENNReal.ofReal p0) P).toReal ≤ _
    rw [heq]
    exact (hle.trans (mul_le_mul_of_nonneg_left hinc (by linarith))).trans_eq (by ring)


end Papers.arxiv_2606_26065
