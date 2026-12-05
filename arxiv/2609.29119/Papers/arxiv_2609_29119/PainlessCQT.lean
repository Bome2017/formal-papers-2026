module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Facundo Franchino, Eloi Moliner, Vesa
   Välimäki, "Exact Factorisation and Fast Computation of Invertible Constant-Q Transforms",
   arXiv:2609.29119 (v1), https://arxiv.org/abs/2609.29119v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29119.PackedDFT
public import Papers.arxiv_2609_29119.RadixLayouts
import Mathlib.Tactic

/-!
# Painless Constant-Q Transform Reconstruction, Packed Routing, and Sliced Streaming

This module formalizes the painless frame conditions, dual-window partition of unity, full-spectrum
and packed-spectrum exact synthesis-analysis reconstruction ($S T = I$), routing table weight
identities, unordered packed frequency-bin pairs, router fan-out bounds, a concrete multi-band
filterbank instantiation, and 50%-overlap sliced streaming reconstruction with an explicit Tukey
transition window from Franchino, Moliner, and Välimäki (arXiv:2609.29119v1) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2609_29119.IsSlotInjective`, `Papers.arxiv_2609_29119.CoversSupport`,
  `Papers.arxiv_2609_29119.IsPainlessFullSpectrum`,
  `Papers.arxiv_2609_29119.IsPainlessHalfSpectrum`: painless nonstationary Gabor / Constant-Q
  filterbank conditions ensuring collision-free slot assignment and positive aggregate window
  coverage.
* `Papers.arxiv_2609_29119.sum_dualWindow_mul_window_eq_one`: partition of unity
  $\sum_\lambda h_{\lambda, k} g_{\lambda, k} = 1$ at every covered frequency bin.
* `Papers.arxiv_2609_29119.fullSpectrumSynthesisComplex_cqtAnalysis`,
  `Papers.arxiv_2609_29119.fullSpectrumSynthesis_cqtAnalysis`: exact reconstruction $S T x = x$
  for full-spectrum synthesis on real signals.
* `Papers.arxiv_2609_29119.routerWeightAlpha`, `Papers.arxiv_2609_29119.routerWeightBeta`,
  `Papers.arxiv_2609_29119.routerWeightBeta_eq_sub`,
  `Papers.arxiv_2609_29119.bandRouter_eq_alpha_sub`: compact routing table weight recovery
  $\beta = g - \alpha$.
* `Papers.arxiv_2609_29119.bandRouterLinearMap`, `Papers.arxiv_2609_29119.dualRouterLinearMap`:
  real-linearity of the packed band router $R_\lambda$ and dual router $\widetilde{R}_\lambda$.
* `Papers.arxiv_2609_29119.bandAnalysis_eq_packed_factorisation`,
  `Papers.arxiv_2609_29119.cqtAnalysis_eq_packed_factorisation`: exact packed analysis
  factorisation $c_\lambda = T_\lambda x = F_{M_\lambda}^{-1} R_\lambda F_L P x$.
* `Papers.arxiv_2609_29119.packedSynthesis_eq_sum_bandPackedSynthesis`,
  `Papers.arxiv_2609_29119.sum_dualRouter_cqtAnalysis_eq_packedSpectrum`,
  `Papers.arxiv_2609_29119.packedSynthesis_cqtAnalysis`: exact packed synthesis reconstruction
  $S(T x) = x$ on real signals under half-spectrum painlessness.
* `Papers.arxiv_2609_29119.conjugateSymmetricCompletion`,
  `Papers.arxiv_2609_29119.packedSynthesis_eq_completedFullSpectrumSynthesis`,
  `Papers.arxiv_2609_29119.packedSynthesis_eq_fullSpectrumSynthesis_of_conjSymm`: equivalence of
  packed synthesis and conjugate-symmetrically completed full-spectrum synthesis for arbitrary band
  coefficients, and exact agreement with full-spectrum synthesis on conjugate-symmetric spectra.
* `Papers.arxiv_2609_29119.packedPair`, `Papers.arxiv_2609_29119.pairActiveSlots`,
  `Papers.arxiv_2609_29119.pairFanOut`, `Papers.arxiv_2609_29119.maxFanOut`,
  `Papers.arxiv_2609_29119.routerBlock_dims_le_factorisationWidthBound`: unordered packed bin
  pairs $\{q, -q \bmod L\}$ and packed-pair router fan-out bounds $D_q \le D$.
* `Papers.arxiv_2609_29119.exampleMultiBandFilterbank`,
  `Papers.arxiv_2609_29119.isPainlessFullSpectrum_exampleMultiBandFilterbank`,
  `Papers.arxiv_2609_29119.packedSynthesis_cqtAnalysis_exampleMultiBandFilterbank`: concrete
  non-degenerate multi-band CQT filterbank with ragged lengths and overlapping windows satisfying
  all painless and radix-factorability hypotheses.
* `Papers.arxiv_2609_29119.slicedOverlapAdd_reconstructs_signal`,
  `Papers.arxiv_2609_29119.consecutiveSliceOverlapAdd_reconstructs_signal`,
  `Papers.arxiv_2609_29119.tukeyTransitionWindow`,
  `Papers.arxiv_2609_29119.isHalfOverlapPartitionOfUnity_tukeyTransitionWindow`,
  `Papers.arxiv_2609_29119.exists_tukeyTransitionWindow_halfOverlap`,
  `Papers.arxiv_2609_29119.consecutiveSliceOverlapAdd_tukeyTransitionWindow`,
  `Papers.arxiv_2609_29119.slicedOverlapAdd_tukeyTransitionWindow`: exact waveform recovery
  for 50%-overlap sliced streaming analysis and synthesis, instantiated with a flat-top
  raised-cosine (Tukey) transition window.

## Source correspondence

* `\label{sec:transform}`,
  `\label{eq:synthesis}` (Section 2, Equations 2–4, lines 191–278) ↔
  `IsSlotInjective`, `CoversSupport`, `IsPainlessFullSpectrum`, `IsPainlessHalfSpectrum`,
  `aggregateWeight_nonneg`, `sum_dualWindow_mul_window_eq_one`,
  `selectionMatrix_transpose_mul_bandSpectrum_apply`, `dftMatrix_mulVec_bandAnalysis`,
  `fullSpectrumSynthesisComplex_cqtAnalysis`, `fullSpectrumSynthesis_cqtAnalysis`.
* `\label{sec:structure}`, `\label{fig:flow}` (Section 3, Equations 7–10, Figure 1,
  lines 303–345 & 422) ↔ `bandRouterLinearMap`, `dualRouterLinearMap`,
  `bandAnalysis_eq_packed_factorisation`, `cqtAnalysis_eq_packed_factorisation`,
  `packedSynthesis_eq_sum_bandPackedSynthesis`, `sum_dualRouter_cqtAnalysis_eq_packedSpectrum`,
  `packedSynthesis_cqtAnalysis`, `conjugateSymmetricCompletion`,
  `packedSynthesis_eq_completedFullSpectrumSynthesis`,
  `packedSynthesis_eq_fullSpectrumSynthesis_of_conjSymm`.
* `\label{thm:factorisation}`, `\label{eq:width}` (Section 3.1, Theorem 1 router width bounds,
  Equation 12, lines 350–417) ↔ `packedPair`, `card_packedPair_le_two`,
  `two_mul_card_packedPair_le_four`, `pairActiveSlots`, `pairFanOut`, `maxFanOut`,
  `pairFanOut_le_maxFanOut`, `routerBlock_dims_le_factorisationWidthBound`.
* `\label{sec:implementation}` (Section 4, lines 488–490 & 503) ↔ `routerWeightAlpha`,
  `routerWeightBeta`, `routerWeightBeta_eq_sub`, `bandRouter_eq_alpha_sub`,
  `exampleMultiBandFilterbank`, `slicedOverlapAdd_reconstructs_signal`,
  `consecutiveSliceOverlapAdd_reconstructs_signal`, `tukeyTransitionWindow`,
  `isHalfOverlapPartitionOfUnity_tukeyTransitionWindow`,
  `exists_tukeyTransitionWindow_halfOverlap`,
  `consecutiveSliceOverlapAdd_tukeyTransitionWindow`,
  `slicedOverlapAdd_tukeyTransitionWindow`.

## Formalization notes

None.
-/

public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2609_29119

/-! ### 1. Painless Frame Conditions, Dual Windows, and Full-Spectrum Reconstruction -/

/-- Slot injectivity for band `l`: no two distinct local frequency slots `m₁, m₂` of band `l` are
assigned the same global frequency bin `k`. -/
def IsSlotInjective {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (l : Λ) : Prop :=
  ∀ m₁ m₂ : Fin (fb.bandLen l), ∀ k : Fin (2 * L),
    fb.slotBin l m₁ = some k → fb.slotBin l m₂ = some k → m₁ = m₂

theorem isSlotInjective_def {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (l : Λ) :
    IsSlotInjective fb l =
      (∀ m₁ m₂ : Fin (fb.bandLen l), ∀ k : Fin (2 * L),
        fb.slotBin l m₁ = some k → fb.slotBin l m₂ = some k → m₁ = m₂) := by rfl

@[simp, grind =]
theorem isSlotInjective_iff {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (l : Λ) :
    IsSlotInjective fb l ↔
      ∀ m₁ m₂ : Fin (fb.bandLen l), ∀ k : Fin (2 * L),
        fb.slotBin l m₁ = some k → fb.slotBin l m₂ = some k → m₁ = m₂ := by rfl

/-- Support coverage of band `l` at frequency bin `k`: if the spectral window `g_{l, k}` is
nonzero, then bin `k` is placed into some local frequency slot `m` of band `l`. -/
def CoversSupport {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (l : Λ)
    (k : Fin (2 * L)) : Prop :=
  fb.window l k ≠ 0 → ∃ m : Fin (fb.bandLen l), fb.slotBin l m = some k

theorem coversSupport_def {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (l : Λ)
    (k : Fin (2 * L)) :
    CoversSupport fb l k =
      (fb.window l k ≠ 0 → ∃ m : Fin (fb.bandLen l), fb.slotBin l m = some k) := by rfl

@[simp, grind =]
theorem coversSupport_iff {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ) (l : Λ)
    (k : Fin (2 * L)) :
    CoversSupport fb l k ↔
      (fb.window l k ≠ 0 → ∃ m : Fin (fb.bandLen l), fb.slotBin l m = some k) := by rfl

/-- Full-spectrum painlessness condition for a multi-band CQT filterbank: every band has positive
length, places its active bins without slot collisions, covers its nonzero window support across
all bins `k ∈ Fin (2 * L)`, and the aggregate window weight `a_k` is strictly positive at every bin
`k ∈ Fin (2 * L)`. -/
def IsPainlessFullSpectrum {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) : Prop :=
  (∀ l : Λ, 0 < fb.bandLen l) ∧
    (∀ l : Λ, IsSlotInjective fb l) ∧
    (∀ l : Λ, ∀ k : Fin (2 * L), CoversSupport fb l k) ∧
    (∀ k : Fin (2 * L), 0 < aggregateWeight fb k)

theorem isPainlessFullSpectrum_def {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) :
    IsPainlessFullSpectrum fb =
      ((∀ l : Λ, 0 < fb.bandLen l) ∧
        (∀ l : Λ, IsSlotInjective fb l) ∧
        (∀ l : Λ, ∀ k : Fin (2 * L), CoversSupport fb l k) ∧
        (∀ k : Fin (2 * L), 0 < aggregateWeight fb k)) := by rfl

@[simp, grind =]
theorem isPainlessFullSpectrum_iff {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) :
    IsPainlessFullSpectrum fb ↔
      (∀ l : Λ, 0 < fb.bandLen l) ∧
        (∀ l : Λ, IsSlotInjective fb l) ∧
        (∀ l : Λ, ∀ k : Fin (2 * L), CoversSupport fb l k) ∧
        (∀ k : Fin (2 * L), 0 < aggregateWeight fb k) := by rfl

/-- Half-spectrum painlessness condition for a real-input CQT filterbank retaining only the
non-negative frequency bands (covering the half-spectrum `0 ≤ k ≤ L = N / 2`): every band has
positive length, places its active bins without collisions, and covers its support with positive
aggregate weight on all half-spectrum bins `0 ≤ k ≤ L`. -/
def IsPainlessHalfSpectrum {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) : Prop :=
  (∀ l : Λ, 0 < fb.bandLen l) ∧
    (∀ l : Λ, IsSlotInjective fb l) ∧
    (∀ l : Λ, ∀ k : Fin (2 * L), k.val ≤ L → CoversSupport fb l k) ∧
    (∀ k : Fin (2 * L), k.val ≤ L → 0 < aggregateWeight fb k)

theorem isPainlessHalfSpectrum_def {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) :
    IsPainlessHalfSpectrum fb =
      ((∀ l : Λ, 0 < fb.bandLen l) ∧
        (∀ l : Λ, IsSlotInjective fb l) ∧
        (∀ l : Λ, ∀ k : Fin (2 * L), k.val ≤ L → CoversSupport fb l k) ∧
        (∀ k : Fin (2 * L), k.val ≤ L → 0 < aggregateWeight fb k)) := by rfl

@[simp, grind =]
theorem isPainlessHalfSpectrum_iff {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) :
    IsPainlessHalfSpectrum fb ↔
      (∀ l : Λ, 0 < fb.bandLen l) ∧
        (∀ l : Λ, IsSlotInjective fb l) ∧
        (∀ l : Λ, ∀ k : Fin (2 * L), k.val ≤ L → CoversSupport fb l k) ∧
        (∀ k : Fin (2 * L), k.val ≤ L → 0 < aggregateWeight fb k) := by rfl

/-- Full-spectrum painlessness implies half-spectrum painlessness. -/
theorem IsPainlessFullSpectrum.toHalfSpectrum {L : ℕ} {Λ : Type*} [Fintype Λ]
    {fb : CQTFilterbank L Λ} (h : IsPainlessFullSpectrum fb) :
    IsPainlessHalfSpectrum fb :=
  ⟨h.1, h.2.1, fun l k _ ↦ h.2.2.1 l k, fun k _ ↦ h.2.2.2 k⟩

/-- The aggregate window weight `a_k = ∑_λ M_λ g_{λ, k}^2` is always non-negative. -/
theorem aggregateWeight_nonneg {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (k : Fin (2 * L)) :
    0 ≤ aggregateWeight fb k := by
  rw [aggregateWeight_def]
  exact Finset.sum_nonneg fun l _ ↦ by positivity

/-- Dual-window partition of unity: at every frequency bin `k` with positive aggregate weight
`a_k > 0`, the painless dual windows satisfy `∑_λ h_{λ, k} g_{λ, k} = 1`. -/
theorem sum_dualWindow_mul_window_eq_one {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (k : Fin (2 * L)) (hk : 0 < aggregateWeight fb k) :
    ∑ l : Λ, dualWindow fb l k * fb.window l k = 1 := by
  have hterm : ∀ l : Λ, dualWindow fb l k * fb.window l k =
      ((fb.bandLen l : ℝ) * (fb.window l k) ^ 2) / aggregateWeight fb k := by
    intro l
    rw [dualWindow_def]
    ring
  simp_rw [hterm, ← Finset.sum_div, ← aggregateWeight_def]
  exact div_self (ne_of_gt hk)

/-- Complex-cast form of the dual-window partition of unity `∑_λ h_{λ, k} g_{λ, k} = 1`. -/
theorem sum_dualWindow_mul_window_complex_eq_one {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (k : Fin (2 * L)) (hk : 0 < aggregateWeight fb k) :
    ∑ l : Λ, (dualWindow fb l k : ℂ) * (fb.window l k : ℂ) = 1 := by
  exact_mod_cast sum_dualWindow_mul_window_eq_one fb k hk

/-- Action of the transposed selection matrix `E_λᵀ` on a band vector `u ∈ ℂ^{M_λ}` at global
frequency bin `k`. -/
theorem selectionMatrix_transpose_mulVec_apply {L : ℕ} {Λ : Type*}
    (fb : CQTFilterbank L Λ) (l : Λ) (u : Fin (fb.bandLen l) → ℂ) (k : Fin (2 * L)) :
    (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec u) k =
      ∑ m : Fin (fb.bandLen l), if fb.slotBin l m = some k then u m else 0 := by
  change ∑ m : Fin (fb.bandLen l), ((selectionMatrix fb l m k : ℝ) : ℂ) * u m = _
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [selectionMatrix_apply]
  split_ifs <;> simp

/-- Action of the selection matrix `E_λ` on a windowed spectrum `diag(g_λ) v` at slot `m`. -/
theorem selectionMatrix_mulVec_diagonal_window_apply {L : ℕ} {Λ : Type*}
    (fb : CQTFilterbank L Λ) (l : Λ) (v : Fin (2 * L) → ℂ) (m : Fin (fb.bandLen l)) :
    (((selectionMatrix fb l).map Complex.ofReal).mulVec
      ((Matrix.diagonal fun i ↦ (fb.window l i : ℂ)).mulVec v)) m =
      match fb.slotBin l m with
      | none => 0
      | some k => (fb.window l k : ℂ) * v k := by
  have hdiag : ∀ k : Fin (2 * L),
      (Matrix.diagonal fun i ↦ (fb.window l i : ℂ)).mulVec v k =
        (fb.window l k : ℂ) * v k := by
    intro k
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal]
  change ∑ k : Fin (2 * L),
      ((selectionMatrix fb l m k : ℝ) : ℂ) *
        (Matrix.diagonal fun i ↦ (fb.window l i : ℂ)).mulVec v k = _
  simp_rw [hdiag, selectionMatrix_apply]
  cases fb.slotBin l m with
  | none => simp
  | some k => simp [apply_ite Complex.ofReal]

/-- Under slot injectivity and support coverage at bin `k`, applying `E_λ` followed by `E_λᵀ`
to the windowed vector `diag(g_λ) v` recovers `g_{λ, k} v_k` at bin `k`. -/
theorem selectionMatrix_transpose_mul_bandSpectrum_apply {L : ℕ} {Λ : Type*}
    (fb : CQTFilterbank L Λ) (l : Λ) (v : Fin (2 * L) → ℂ) (k : Fin (2 * L))
    (hinj : IsSlotInjective fb l) (hcov : CoversSupport fb l k) :
    (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec
      (((selectionMatrix fb l).map Complex.ofReal).mulVec
        ((Matrix.diagonal fun i ↦ (fb.window l i : ℂ)).mulVec v))) k =
      (fb.window l k : ℂ) * v k := by
  rw [selectionMatrix_transpose_mulVec_apply]
  have hterm : ∀ m : Fin (fb.bandLen l),
      (if fb.slotBin l m = some k then
        (((selectionMatrix fb l).map Complex.ofReal).mulVec
          ((Matrix.diagonal fun i ↦ (fb.window l i : ℂ)).mulVec v)) m
      else 0) =
      if fb.slotBin l m = some k then (fb.window l k : ℂ) * v k else 0 := by
    intro m
    split_ifs with hm
    · rw [selectionMatrix_mulVec_diagonal_window_apply, hm]
    · rfl
  simp_rw [hterm]
  by_cases hw : fb.window l k = 0
  · simp [hw]
  · rcases hcov hw with ⟨m₀, hm₀⟩
    have huniq : ∀ m : Fin (fb.bandLen l), fb.slotBin l m = some k ↔ m = m₀ := by
      intro m
      exact ⟨fun hm ↦ hinj m m₀ k hm hm₀, fun h ↦ h ▸ hm₀⟩
    simp_rw [huniq]
    simp

/-- Under slot injectivity and support coverage at bin `k`, returning the band spectrum
`u_λ = bandSpectrum fb l x` to global bins via `E_λᵀ` yields `g_{λ, k} X_k` at bin `k`. -/
theorem selectionMatrix_transpose_mulVec_bandSpectrum_eq {L : ℕ} {Λ : Type*}
    (fb : CQTFilterbank L Λ) (l : Λ) (x : Fin (2 * L) → ℝ) (k : Fin (2 * L))
    (hinj : IsSlotInjective fb l) (hcov : CoversSupport fb l k) :
    (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec (bandSpectrum fb l x)) k =
      (fb.window l k : ℂ) * fullSpectrum x k := by
  rw [bandSpectrum_def]
  exact selectionMatrix_transpose_mul_bandSpectrum_apply fb l (fullSpectrum x) k hinj hcov

/-- Applying the short DFT `F_{M_λ}` to the band analysis coefficients `c_λ = T_λ x` recovers the
band spectrum `u_λ` whenever `M_λ > 0`. -/
theorem dftMatrix_mulVec_bandAnalysis {L : ℕ} {Λ : Type*}
    (fb : CQTFilterbank L Λ) (l : Λ) (hpos : 0 < fb.bandLen l) (x : Fin (2 * L) → ℝ) :
    (dftMatrix (fb.bandLen l)).mulVec (bandAnalysis fb l x) = bandSpectrum fb l x := by
  have : NeZero (fb.bandLen l) := ⟨Nat.ne_of_gt hpos⟩
  rw [bandAnalysis_def, dftMatrix_mulVec_invDftMatrix_mulVec]

/-- Full-spectrum complex synthesis exact reconstruction: for a full-spectrum painless CQT
filterbank, `fullSpectrumSynthesisComplex fb (cqtAnalysis fb x) = realToComplexVec x`. -/
theorem fullSpectrumSynthesisComplex_cqtAnalysis {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (hfb : IsPainlessFullSpectrum fb) (x : Fin (2 * L) → ℝ) :
    fullSpectrumSynthesisComplex fb (cqtAnalysis fb x) = realToComplexVec x := by
  have : NeZero (2 * L) := ⟨by have := NeZero.pos L; omega⟩
  rw [fullSpectrumSynthesisComplex_def]
  have hsum :
      (∑ l : Λ,
        (Matrix.diagonal fun k ↦ (dualWindow fb l k : ℂ)).mulVec
          (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec
            ((dftMatrix (fb.bandLen l)).mulVec (cqtAnalysis fb x l)))) =
        fullSpectrum x := by
    ext k
    rw [Finset.sum_apply]
    have hterm : ∀ l : Λ,
        ((Matrix.diagonal fun i ↦ (dualWindow fb l i : ℂ)).mulVec
          (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec
            ((dftMatrix (fb.bandLen l)).mulVec (cqtAnalysis fb x l)))) k =
          ((dualWindow fb l k : ℂ) * (fb.window l k : ℂ)) * fullSpectrum x k := by
      intro l
      rw [cqtAnalysis_apply, dftMatrix_mulVec_bandAnalysis fb l (hfb.1 l) x,
        Matrix.mulVec_diagonal,
        selectionMatrix_transpose_mulVec_bandSpectrum_eq fb l x k (hfb.2.1 l) (hfb.2.2.1 l k),
        mul_assoc]
    simp_rw [hterm, ← Finset.sum_mul, sum_dualWindow_mul_window_complex_eq_one fb k (hfb.2.2.2 k),
      one_mul]
  rw [hsum, fullSpectrum_def, invDftMatrix_mulVec_dftMatrix_mulVec]

/-- Full-spectrum real synthesis exact reconstruction ($S T = I$): for a full-spectrum painless
CQT filterbank, `fullSpectrumSynthesis fb (cqtAnalysis fb x) = x` for every real signal
`x ∈ ℝ^{2L}`. -/
theorem fullSpectrumSynthesis_cqtAnalysis {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (hfb : IsPainlessFullSpectrum fb) (x : Fin (2 * L) → ℝ) :
    fullSpectrumSynthesis fb (cqtAnalysis fb x) = x := by
  ext j
  rw [fullSpectrumSynthesis_def, fullSpectrumSynthesisComplex_cqtAnalysis fb hfb x,
    realToComplexVec_apply, Complex.ofReal_re]

/-! ### 2. Packed Router Factorisation, Routing Table Weight Recovery, and Packed Reconstruction -/

/-- The primary complex routing table weight `α = 2⁻¹ g (1 - i ω_k)` stored in each 16-byte routing
record. -/
noncomputable def routerWeightAlpha (L : ℕ) (g : ℝ) (k : ℕ) : ℂ :=
  (2 : ℂ)⁻¹ * (g : ℂ) * (1 - Complex.I * twiddleFactor L k)

/-- The complementary complex routing weight `β = 2⁻¹ g (1 + i ω_k)` multiplying the conjugated
packed bin `conj(Z_{-k mod L})`. -/
noncomputable def routerWeightBeta (L : ℕ) (g : ℝ) (k : ℕ) : ℂ :=
  (2 : ℂ)⁻¹ * (g : ℂ) * (1 + Complex.I * twiddleFactor L k)

theorem routerWeightAlpha_def (L : ℕ) (g : ℝ) (k : ℕ) :
    routerWeightAlpha L g k = (2 : ℂ)⁻¹ * (g : ℂ) * (1 - Complex.I * twiddleFactor L k) := by
  rfl

theorem routerWeightBeta_def (L : ℕ) (g : ℝ) (k : ℕ) :
    routerWeightBeta L g k = (2 : ℂ)⁻¹ * (g : ℂ) * (1 + Complex.I * twiddleFactor L k) := by
  rfl

/-- Routing table weight recovery identity: the complementary weight `β = 2⁻¹ g (1 + i ω_k)` is
recovered from the stored window value `g` and primary weight `α` as `β = g - α`. -/
theorem routerWeightBeta_eq_sub (L : ℕ) (g : ℝ) (k : ℕ) :
    routerWeightBeta L g k = (g : ℂ) - routerWeightAlpha L g k := by
  rw [routerWeightAlpha_def, routerWeightBeta_def]
  ring

/-- Expression of the packed band router `R_λ` using only the stored window value `g = g_{λ, k}`
and primary weight `α`, recovering the conjugate weight as `g - α`. -/
theorem bandRouter_eq_alpha_sub {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (Z : Fin L → ℂ) (m : Fin (fb.bandLen l)) :
    bandRouter fb l Z m =
      match fb.slotBin l m with
      | none => 0
      | some k =>
        routerWeightAlpha L (fb.window l k) k.val * Z (modPackedIdx L k.val) +
          ((fb.window l k : ℂ) - routerWeightAlpha L (fb.window l k) k.val) *
            star (Z (negModPackedIdx L k.val)) := by
  rw [bandRouter_def]
  cases fb.slotBin l m with
  | none => rfl
  | some k =>
    dsimp only
    rw [routerWeightAlpha_def]
    ring

/-- Additivity of the packed band router `R_λ`. -/
@[simp]
theorem bandRouter_add {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (Z₁ Z₂ : Fin L → ℂ) :
    bandRouter fb l (Z₁ + Z₂) = bandRouter fb l Z₁ + bandRouter fb l Z₂ := by
  ext m
  simp only [Pi.add_apply, bandRouter_def]
  cases fb.slotBin l m with
  | none => simp
  | some k =>
    dsimp only
    simp only [star_add]
    ring

/-- Real scalar multiplication homogeneity of the packed band router `R_λ`. -/
@[simp]
theorem bandRouter_smul {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (c : ℝ) (Z : Fin L → ℂ) :
    bandRouter fb l (c • Z) = c • bandRouter fb l Z := by
  ext m
  simp only [Pi.smul_apply, bandRouter_def, Complex.real_smul]
  cases fb.slotBin l m with
  | none => simp
  | some k =>
    dsimp only
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
    ring

/-- The packed band router `R_λ : (Fin L → ℂ) →ₗ[ℝ] (Fin (fb.bandLen l) → ℂ)` bundled as an
`ℝ`-linear map. -/
noncomputable def bandRouterLinearMap {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) :
    (Fin L → ℂ) →ₗ[ℝ] (Fin (fb.bandLen l) → ℂ) where
  toFun := bandRouter fb l
  map_add' := bandRouter_add fb l
  map_smul' := bandRouter_smul fb l

@[simp]
theorem bandRouterLinearMap_apply {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (Z : Fin L → ℂ) :
    bandRouterLinearMap fb l Z = bandRouter fb l Z := by
  rfl

/-- Additivity of `bandHalfSpectrumContrib`. -/
@[simp]
theorem bandHalfSpectrumContrib_add {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (u₁ u₂ : Fin (fb.bandLen l) → ℂ) :
    bandHalfSpectrumContrib fb l (u₁ + u₂) =
      bandHalfSpectrumContrib fb l u₁ + bandHalfSpectrumContrib fb l u₂ := by
  ext k
  simp only [Pi.add_apply, bandHalfSpectrumContrib_def, Matrix.mulVec_add, mul_add]
  split_ifs <;> simp

/-- Real scalar multiplication homogeneity of `bandHalfSpectrumContrib`. -/
@[simp]
theorem bandHalfSpectrumContrib_smul {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (c : ℝ) (u : Fin (fb.bandLen l) → ℂ) :
    bandHalfSpectrumContrib fb l (c • u) = c • bandHalfSpectrumContrib fb l u := by
  ext k
  have hmulVec :
      (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec (c • u)) k =
        (c : ℂ) * (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec u) k := by
    rw [selectionMatrix_transpose_mulVec_apply, selectionMatrix_transpose_mulVec_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> simp [Complex.real_smul]
  simp only [Pi.smul_apply, bandHalfSpectrumContrib_def, hmulVec]
  split_ifs
  · simp [Complex.real_smul, ← mul_assoc, mul_comm (dualWindow fb l k : ℂ) (c : ℂ)]
  · simp [Complex.real_smul]
    ring

/-- Additivity of `retangleBin`. -/
@[simp]
theorem retangleBin_add {L : ℕ} (X₁ X₂ : Fin (2 * L) → ℂ) (q : Fin L) :
    retangleBin L (X₁ + X₂) q = retangleBin L X₁ q + retangleBin L X₂ q := by
  simp only [retangleBin_def, Pi.add_apply, star_add]
  ring

/-- Finite sum preservation of `retangleBin`. -/
theorem retangleBin_sum {L : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin (2 * L) → ℂ) (q : Fin L) :
    retangleBin L (∑ i ∈ s, f i) q = ∑ i ∈ s, retangleBin L (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [retangleBin_def]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, retangleBin_add, ih, Finset.sum_insert ha]

/-- Real scalar multiplication homogeneity of `retangleBin`. -/
@[simp]
theorem retangleBin_smul {L : ℕ} (c : ℝ) (X : Fin (2 * L) → ℂ) (q : Fin L) :
    retangleBin L (c • X) q = c • retangleBin L X q := by
  simp only [retangleBin_def, Pi.smul_apply, Complex.real_smul, Complex.star_def, map_mul,
    Complex.conj_ofReal]
  ring

/-- Additivity of the dual router `R̃_λ`. -/
@[simp]
theorem dualRouter_add {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (u₁ u₂ : Fin (fb.bandLen l) → ℂ) :
    dualRouter fb l (u₁ + u₂) = dualRouter fb l u₁ + dualRouter fb l u₂ := by
  ext q
  simp [dualRouter_def]

/-- Real scalar multiplication homogeneity of the dual router `R̃_λ`. -/
@[simp]
theorem dualRouter_smul {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (c : ℝ) (u : Fin (fb.bandLen l) → ℂ) :
    dualRouter fb l (c • u) = c • dualRouter fb l u := by
  ext q
  simp [dualRouter_def]

/-- The dual router `R̃_λ : (Fin (fb.bandLen l) → ℂ) →ₗ[ℝ] (Fin L → ℂ)` bundled as an `ℝ`-linear
map. -/
noncomputable def dualRouterLinearMap {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) :
    (Fin (fb.bandLen l) → ℂ) →ₗ[ℝ] (Fin L → ℂ) where
  toFun := dualRouter fb l
  map_add' := dualRouter_add fb l
  map_smul' := dualRouter_smul fb l

@[simp]
theorem dualRouterLinearMap_apply {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (l : Λ) (u : Fin (fb.bandLen l) → ℂ) :
    dualRouterLinearMap fb l u = dualRouter fb l u := by
  rfl

/-- Exact packed analysis factorisation for band `l`:
`c_l = T_l x = F_{M_l}⁻¹ R_l F_L P x`. -/
theorem bandAnalysis_eq_packed_factorisation {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (x : Fin (2 * L) → ℝ) :
    bandAnalysis fb l x =
      (invDftMatrix (fb.bandLen l)).mulVec
        (bandRouter fb l ((dftMatrix L).mulVec (packSignal x))) := by
  rw [bandAnalysis_def, ← packedSpectrum_def, bandRouter_packedSpectrum_eq_bandSpectrum]

/-- Exact packed analysis factorisation for the full multi-band CQT analysis operator `T`:
`(T x)_l = F_{M_l}⁻¹ R_l F_L P x`. -/
theorem cqtAnalysis_eq_packed_factorisation {L : ℕ} {Λ : Type*} [NeZero L]
    (fb : CQTFilterbank L Λ) (x : Fin (2 * L) → ℝ) (l : Λ) :
    cqtAnalysis fb x l =
      (invDftMatrix (fb.bandLen l)).mulVec
        (bandRouter fb l ((dftMatrix L).mulVec (packSignal x))) := by
  rw [cqtAnalysis_apply, bandAnalysis_eq_packed_factorisation]

/-- Finite sum preservation of `unpackSignal`. -/
theorem unpackSignal_sum {L : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin L → ℂ) :
    unpackSignal (∑ i ∈ s, f i) = ∑ i ∈ s, unpackSignal (f i) := by
  simpa only [packLinearEquiv_symm_apply] using map_sum (packLinearEquiv L).symm f s

/-- The multi-band packed synthesis operator decomposes into the sum of the single-band packed
synthesis operators: `S(c) = ∑_λ S_λ c_λ`. -/
theorem packedSynthesis_eq_sum_bandPackedSynthesis {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    packedSynthesis fb c = ∑ l : Λ, bandPackedSynthesis fb l (c l) := by
  rw [packedSynthesis_def, Matrix.mulVec_sum, unpackSignal_sum]
  simp_rw [← bandPackedSynthesis_def]

/-- For an analysed real signal `x`, the half-spectrum contribution of band `l` at any frequency
bin `k` with `k.val ≤ L` under slot injectivity and support coverage equals
`(h_{l, k} g_{l, k}) X_k` (including at DC and Nyquist, where `X_0` and `X_L` are already real). -/
theorem bandHalfSpectrumContrib_bandSpectrum_eq {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (l : Λ) (x : Fin (2 * L) → ℝ) (k : Fin (2 * L))
    (hinj : IsSlotInjective fb l) (hcov : CoversSupport fb l k) :
    bandHalfSpectrumContrib fb l (bandSpectrum fb l x) k =
      ((dualWindow fb l k * fb.window l k : ℝ) : ℂ) * fullSpectrum x k := by
  have : NeZero (2 * L) := ⟨by have := NeZero.pos L; omega⟩
  rw [bandHalfSpectrumContrib_def,
    selectionMatrix_transpose_mulVec_bandSpectrum_eq fb l x k hinj hcov]
  have hraw :
      (dualWindow fb l k : ℂ) * ((fb.window l k : ℂ) * fullSpectrum x k) =
        ((dualWindow fb l k * fb.window l k : ℝ) : ℂ) * fullSpectrum x k := by
    push_cast
    ring
  dsimp only
  rw [hraw]
  split_ifs with hdcnyq
  · have him : (fullSpectrum x k).im = 0 := by
      rcases hdcnyq with hk0 | hkL
      · have hk_eq : k = ⟨0, NeZero.pos (2 * L)⟩ := Fin.ext hk0
        rw [hk_eq]
        exact fullSpectrum_zero_im x
      · have hk_eq : k = ⟨L, by have := NeZero.pos L; omega⟩ := Fin.ext hkL
        rw [hk_eq]
        exact fullSpectrum_nyquist_im x
    have hprod_im : (((dualWindow fb l k * fb.window l k : ℝ) : ℂ) * fullSpectrum x k).im = 0 := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him, mul_zero, zero_mul, add_zero]
    exact Complex.ext rfl hprod_im.symm
  · rfl

/-- Under half-spectrum painlessness, the band half-spectrum contributions of an analysed real
signal `x` sum to the full spectrum `X_k` at every half-spectrum bin `0 ≤ k ≤ L`. -/
theorem sum_bandHalfSpectrumContrib_bandSpectrum_eq {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (hfb : IsPainlessHalfSpectrum fb)
    (x : Fin (2 * L) → ℝ) (k : Fin (2 * L)) (hk : k.val ≤ L) :
    ∑ l : Λ, bandHalfSpectrumContrib fb l (bandSpectrum fb l x) k = fullSpectrum x k := by
  have hterm : ∀ l : Λ,
      bandHalfSpectrumContrib fb l (bandSpectrum fb l x) k =
        ((dualWindow fb l k : ℂ) * (fb.window l k : ℂ)) * fullSpectrum x k := by
    intro l
    rw [bandHalfSpectrumContrib_bandSpectrum_eq fb l x k (hfb.2.1 l) (hfb.2.2.1 l k hk)]
    push_cast
    rfl
  simp_rw [hterm, ← Finset.sum_mul, sum_dualWindow_mul_window_complex_eq_one fb k (hfb.2.2.2 k hk),
    one_mul]

/-- Under half-spectrum painlessness, the dual-routed band spectra of an analysed real signal `x`
sum in the packed frequency domain to `packedSpectrum x = F_L P x`. -/
theorem sum_dualRouter_cqtAnalysis_eq_packedSpectrum {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (hfb : IsPainlessHalfSpectrum fb) (x : Fin (2 * L) → ℝ) :
    (∑ l : Λ, dualRouter fb l ((dftMatrix (fb.bandLen l)).mulVec (cqtAnalysis fb x l))) =
      packedSpectrum x := by
  ext q
  rw [Finset.sum_apply]
  have hband : ∀ l : Λ,
      dualRouter fb l ((dftMatrix (fb.bandLen l)).mulVec (cqtAnalysis fb x l)) q =
        retangleBin L (bandHalfSpectrumContrib fb l (bandSpectrum fb l x)) q := by
    intro l
    rw [cqtAnalysis_apply, dftMatrix_mulVec_bandAnalysis fb l (hfb.1 l) x, dualRouter_def]
  simp_rw [hband, ← retangleBin_sum, packedSpectrum_eq_retangleBin]
  rw [retangleBin_def, retangleBin_def]
  have hq : (⟨q.val, by omega⟩ : Fin (2 * L)).val ≤ L := le_of_lt q.isLt
  have hLq : (⟨L - q.val, by omega⟩ : Fin (2 * L)).val ≤ L := Nat.sub_le L q.val
  have hsum1 :
      (∑ i : Λ, bandHalfSpectrumContrib fb i (bandSpectrum fb i x)) ⟨q.val, by omega⟩ =
        fullSpectrum x ⟨q.val, by omega⟩ := by
    rw [Finset.sum_apply, sum_bandHalfSpectrumContrib_bandSpectrum_eq fb hfb x _ hq]
  have hsum2 :
      (∑ i : Λ, bandHalfSpectrumContrib fb i (bandSpectrum fb i x)) ⟨L - q.val, by omega⟩ =
        fullSpectrum x ⟨L - q.val, by omega⟩ := by
    rw [Finset.sum_apply, sum_bandHalfSpectrumContrib_bandSpectrum_eq fb hfb x _ hLq]
  rw [hsum1, hsum2]

/-- Exact packed synthesis-analysis reconstruction ($S T = I$): for any half-spectrum painless CQT
filterbank, `packedSynthesis fb (cqtAnalysis fb x) = x` for every real signal `x ∈ ℝ^{2L}`. -/
theorem packedSynthesis_cqtAnalysis {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (hfb : IsPainlessHalfSpectrum fb) (x : Fin (2 * L) → ℝ) :
    packedSynthesis fb (cqtAnalysis fb x) = x := by
  rw [packedSynthesis_def, sum_dualRouter_cqtAnalysis_eq_packedSpectrum fb hfb x,
    packedSpectrum_def, invDftMatrix_mulVec_dftMatrix_mulVec, unpackSignal_packSignal]

/-- Conjugate-symmetric completion of a half-spectrum `Y : Fin (2 * L) → ℂ` across the full
frequency range `0 ≤ k < 2L`, retaining `Y_k` for `0 ≤ k ≤ L` and setting `Y_k = conj(Y_{2L - k})`
for `L < k < 2L`. -/
def conjugateSymmetricCompletion {L : ℕ} (Y : Fin (2 * L) → ℂ) (k : Fin (2 * L)) : ℂ :=
  if h : k.val ≤ L then Y k else star (Y ⟨2 * L - k.val, by have := k.isLt; omega⟩)

theorem conjugateSymmetricCompletion_def {L : ℕ} (Y : Fin (2 * L) → ℂ) (k : Fin (2 * L)) :
    conjugateSymmetricCompletion Y k =
      if h : k.val ≤ L then Y k else star (Y ⟨2 * L - k.val, by have := k.isLt; omega⟩) := by
  rfl

@[simp, grind =]
theorem conjugateSymmetricCompletion_of_le {L : ℕ} (Y : Fin (2 * L) → ℂ) (k : Fin (2 * L))
    (hk : k.val ≤ L) :
    conjugateSymmetricCompletion Y k = Y k := by
  simp [conjugateSymmetricCompletion, hk]

@[simp, grind =]
theorem conjugateSymmetricCompletion_of_gt {L : ℕ} (Y : Fin (2 * L) → ℂ) (k : Fin (2 * L))
    (hk : L < k.val) :
    conjugateSymmetricCompletion Y k = star (Y ⟨2 * L - k.val, by omega⟩) := by
  have hnot : ¬ k.val ≤ L := not_le_of_gt hk
  simp [conjugateSymmetricCompletion, hnot]

/-- Direct algebraic inversion in the opposite direction: untangling a retangled half-spectrum `Y`
whose DC (`k = 0`) and Nyquist (`k = L`) components are real recovers `Y_k` for all `0 ≤ k ≤ L`. -/
theorem untangleBin_retangleBin_of_le {L : ℕ} [NeZero L] (Y : Fin (2 * L) → ℂ)
    (h0 : (Y ⟨0, by have := NeZero.pos L; omega⟩).im = 0)
    (hL : (Y ⟨L, by have := NeZero.pos L; omega⟩).im = 0)
    (k : Fin (2 * L)) (hk : k.val ≤ L) :
    untangleBin L (retangleBin L Y) k.val = Y k := by
  have hLpos : 0 < L := NeZero.pos L
  have hY0 : star (Y ⟨0, by omega⟩) = Y ⟨0, by omega⟩ := Complex.conj_eq_iff_im.mpr h0
  have hYL : star (Y ⟨L, by omega⟩) = Y ⟨L, by omega⟩ := Complex.conj_eq_iff_im.mpr hL
  have hL0 : (⟨L - 0, by omega⟩ : Fin (2 * L)) = ⟨L, by omega⟩ := rfl
  have hstar2 : star (2 : ℂ) = 2 := by simp
  have hstarI : star Complex.I = -Complex.I := by simp
  rcases eq_or_lt_of_le (Nat.zero_le k.val) with hk0 | hkpos
  · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0.symm
    rw [hkeq]
    have hmod0 : modPackedIdx L 0 = ⟨0, hLpos⟩ := by ext; rw [modPackedIdx_val]; simp
    have hneg0 : negModPackedIdx L 0 = ⟨0, hLpos⟩ := by ext; rw [negModPackedIdx_val]; simp
    rw [untangleBin_def]; dsimp only
    rw [hmod0, hneg0, twiddleFactor_zero, retangleBin_def]; dsimp only
    rw [twiddleFactor_zero, hL0, hYL]
    simp only [star_mul', star_add, star_sub, star_one, star_inv₀, hstar2, hstarI, hY0, hYL]
    ring_nf; rw [Complex.I_sq]; ring
  · rcases eq_or_lt_of_le hk with hkL | hklt
    · have hkeq : k = ⟨L, by omega⟩ := Fin.ext hkL
      rw [hkeq]
      have hmodL : modPackedIdx L L = ⟨0, hLpos⟩ := by ext; rw [modPackedIdx_val]; simp
      have hnegL : negModPackedIdx L L = ⟨0, hLpos⟩ := by ext; rw [negModPackedIdx_val]; simp
      rw [untangleBin_def]; dsimp only
      rw [hmodL, hnegL, twiddleFactor_self, retangleBin_def]; dsimp only
      rw [twiddleFactor_zero, hL0, hYL]
      simp only [star_mul', star_add, star_sub, star_one, star_inv₀, hstar2, hstarI, hY0, hYL]
      ring_nf; rw [Complex.I_sq]; ring
    · let q : Fin L := ⟨k.val, hklt⟩
      have hmodq : modPackedIdx L k.val = q := modPackedIdx_coe_fin q
      have hnegq : negModPackedIdx L k.val = ⟨L - k.val, by omega⟩ := by
        ext; rw [negModPackedIdx_val]; dsimp only
        rw [Nat.mod_eq_of_lt hklt, Nat.mod_eq_of_lt (by omega : L - k.val < L)]
      rw [untangleBin_def, hmodq, hnegq, retangleBin_def, retangleBin_def]; dsimp only
      have hsub_sub : (⟨L - (L - k.val), by omega⟩ : Fin (2 * L)) = k := by ext; dsimp; omega
      have hk_eq : (⟨k.val, k.isLt⟩ : Fin (2 * L)) = k := rfl
      have htw : twiddleFactor L (L - k.val) = -star (twiddleFactor L k.val) :=
        twiddleFactor_sub q
      rw [hsub_sub, hk_eq, htw]
      simp only [star_mul', star_add, star_sub, star_one, star_neg, star_inv₀, star_star,
        hstar2, hstarI]
      set ω := twiddleFactor L k.val
      set ωb := star ω
      set A := Y k
      set B := star (Y ⟨L - k.val, by omega⟩)
      have halg :
          (2 : ℂ)⁻¹ * (1 - Complex.I * ω) *
              ((2 : ℂ)⁻¹ * ((1 + Complex.I * ωb) * A + (1 - Complex.I * ωb) * B)) +
            (2 : ℂ)⁻¹ * (1 + Complex.I * ω) *
              ((2 : ℂ)⁻¹ * ((1 + -Complex.I * -ωb) * B + (1 - -Complex.I * -ωb) * A)) =
          (2 : ℂ)⁻¹ * (1 - Complex.I ^ 2 * (ω * ωb)) * A +
            (2 : ℂ)⁻¹ * (1 + Complex.I ^ 2 * (ω * ωb)) * B := by ring
      rw [halg, Complex.I_sq, twiddleFactor_mul_star_self]; ring

/-- For any half-spectrum `Y : Fin (2 * L) → ℂ` whose DC and Nyquist values are real, the full
length-`2L` spectrum of `unpackSignal ((invDftMatrix L).mulVec (retangleBin L Y))` equals
`conjugateSymmetricCompletion Y`. -/
theorem fullSpectrum_unpackSignal_invDftMatrix_retangleBin {L : ℕ} [NeZero L]
    (Y : Fin (2 * L) → ℂ)
    (h0 : (Y ⟨0, by have := NeZero.pos L; omega⟩).im = 0)
    (hL : (Y ⟨L, by have := NeZero.pos L; omega⟩).im = 0) :
    fullSpectrum (unpackSignal ((invDftMatrix L).mulVec (retangleBin L Y))) =
      conjugateSymmetricCompletion Y := by
  set x_hat := unpackSignal ((invDftMatrix L).mulVec (retangleBin L Y))
  have hpacked : packedSpectrum x_hat = retangleBin L Y := by
    rw [packedSpectrum_def, packSignal_unpackSignal, dftMatrix_mulVec_invDftMatrix_mulVec]
  have hhalf : ∀ k : Fin (2 * L), k.val ≤ L → fullSpectrum x_hat k = Y k := by
    intro k hk
    rw [fullSpectrum_eq_untangleBin, hpacked, untangleBin_retangleBin_of_le Y h0 hL k hk]
  ext k
  by_cases hk : k.val ≤ L
  · rw [conjugateSymmetricCompletion_of_le Y k hk, hhalf k hk]
  · push Not at hk
    rw [conjugateSymmetricCompletion_of_gt Y k hk]
    let k' : Fin (2 * L) := ⟨2 * L - k.val, by omega⟩
    have hk'pos : 0 < k'.val := by dsimp [k']; omega
    have hk'le : k'.val ≤ L := by dsimp [k']; omega
    have hk_eq : (⟨2 * L - k'.val, by omega⟩ : Fin (2 * L)) = k := by
      ext; dsimp [k']; omega
    rw [← hhalf k' hk'le, ← fullSpectrum_sub_eq_conj x_hat k' hk'pos, hk_eq]

/-- Equivalence of packed synthesis and conjugate-symmetrically completed full-spectrum synthesis
for arbitrary (including modified or generated) band coefficients `c`:
`realToComplexVec (packedSynthesis fb c)` equals `(invDftMatrix (2 * L)).mulVec` applied to the
conjugate-symmetric completion of the summed band half-spectrum contributions. -/
theorem packedSynthesis_eq_completedFullSpectrumSynthesis {L : ℕ} {Λ : Type*}
    [Fintype Λ] [NeZero L] (fb : CQTFilterbank L Λ)
    (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    realToComplexVec (packedSynthesis fb c) =
      (invDftMatrix (2 * L)).mulVec
        (conjugateSymmetricCompletion
          (∑ l : Λ, bandHalfSpectrumContrib fb l ((dftMatrix (fb.bandLen l)).mulVec (c l)))) := by
  have : NeZero (2 * L) := ⟨by have := NeZero.pos L; omega⟩
  set Y := ∑ l : Λ, bandHalfSpectrumContrib fb l ((dftMatrix (fb.bandLen l)).mulVec (c l))
  have hY0 : (Y ⟨0, by have := NeZero.pos L; omega⟩).im = 0 := by
    simp [Y, Complex.im_sum, bandHalfSpectrumContrib_def]
  have hYL : (Y ⟨L, by have := NeZero.pos L; omega⟩).im = 0 := by
    simp [Y, Complex.im_sum, bandHalfSpectrumContrib_def]
  have hdual :
      (∑ l : Λ, dualRouter fb l ((dftMatrix (fb.bandLen l)).mulVec (c l))) = retangleBin L Y := by
    ext q
    rw [Finset.sum_apply]
    simp_rw [dualRouter_def]
    rw [← retangleBin_sum]
  have hspec := fullSpectrum_unpackSignal_invDftMatrix_retangleBin Y hY0 hYL
  rw [packedSynthesis_def, hdual, ← hspec, fullSpectrum_def,
    invDftMatrix_mulVec_dftMatrix_mulVec]

/-- Whenever the synthesized full-spectrum vector `Y = ∑_λ diag(h_λ) E_λᵀ F_{M_λ} c_λ` is
conjugate-symmetric (with real DC `k = 0` and Nyquist `k = L` components), packed synthesis agrees
identically with full-spectrum synthesis (`packedSynthesis fb c = fullSpectrumSynthesis fb c`). -/
theorem packedSynthesis_eq_fullSpectrumSynthesis_of_conjSymm {L : ℕ} {Λ : Type*}
    [Fintype Λ] [NeZero L] (fb : CQTFilterbank L Λ)
    (c : (l : Λ) → Fin (fb.bandLen l) → ℂ)
    (h0 : ((∑ l : Λ,
      (Matrix.diagonal fun k ↦ (dualWindow fb l k : ℂ)).mulVec
        (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec
          ((dftMatrix (fb.bandLen l)).mulVec (c l))))
      ⟨0, by have := NeZero.pos L; omega⟩).im = 0)
    (hL : ((∑ l : Λ,
      (Matrix.diagonal fun k ↦ (dualWindow fb l k : ℂ)).mulVec
        (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec
          ((dftMatrix (fb.bandLen l)).mulVec (c l))))
      ⟨L, by have := NeZero.pos L; omega⟩).im = 0)
    (hsymm : ∀ k : Fin (2 * L), ∀ hk : 0 < k.val,
      (∑ l : Λ,
        (Matrix.diagonal fun i ↦ (dualWindow fb l i : ℂ)).mulVec
          (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec
            ((dftMatrix (fb.bandLen l)).mulVec (c l))))
        ⟨2 * L - k.val, by have := k.isLt; omega⟩ =
      star ((∑ l : Λ,
        (Matrix.diagonal fun i ↦ (dualWindow fb l i : ℂ)).mulVec
          (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec
            ((dftMatrix (fb.bandLen l)).mulVec (c l)))) k)) :
    packedSynthesis fb c = fullSpectrumSynthesis fb c := by
  set Y : Fin (2 * L) → ℂ :=
    ∑ l : Λ,
      (Matrix.diagonal fun i ↦ (dualWindow fb l i : ℂ)).mulVec
        (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec
          ((dftMatrix (fb.bandLen l)).mulVec (c l)))
  have hhalf : ∀ j : Fin (2 * L), j.val ≤ L →
      (∑ l : Λ, bandHalfSpectrumContrib fb l
        ((dftMatrix (fb.bandLen l)).mulVec (c l))) j = Y j := by
    intro j _hj
    rw [Finset.sum_apply]
    have hraw : ∀ l : Λ,
        (dualWindow fb l j : ℂ) *
          (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec
            ((dftMatrix (fb.bandLen l)).mulVec (c l))) j =
        ((Matrix.diagonal fun i ↦ (dualWindow fb l i : ℂ)).mulVec
          (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec
            ((dftMatrix (fb.bandLen l)).mulVec (c l)))) j := by
      intro l
      rw [Matrix.mulVec_diagonal]
    by_cases hdcnyq : j.val = 0 ∨ j.val = L
    · have him : (Y j).im = 0 := by
        rcases hdcnyq with hj0 | hjL
        · exact (Fin.ext hj0 : j = ⟨0, by have := NeZero.pos L; omega⟩) ▸ h0
        · exact (Fin.ext hjL : j = ⟨L, by have := NeZero.pos L; omega⟩) ▸ hL
      have hterm : ∀ l : Λ,
          bandHalfSpectrumContrib fb l ((dftMatrix (fb.bandLen l)).mulVec (c l)) j =
            ((((Matrix.diagonal fun i ↦ (dualWindow fb l i : ℂ)).mulVec
              (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec
                ((dftMatrix (fb.bandLen l)).mulVec (c l)))) j).re : ℂ) := by
        intro l
        rw [bandHalfSpectrumContrib_def]
        dsimp only
        split_ifs
        rw [hraw]
      simp_rw [hterm]
      rw [← Complex.ofReal_sum, ← Complex.re_sum, ← Finset.sum_apply]
      exact Complex.ext rfl him.symm
    · have hterm : ∀ l : Λ,
          bandHalfSpectrumContrib fb l ((dftMatrix (fb.bandLen l)).mulVec (c l)) j =
            ((Matrix.diagonal fun i ↦ (dualWindow fb l i : ℂ)).mulVec
              (((selectionMatrix fb l)ᵀ.map Complex.ofReal).mulVec
                ((dftMatrix (fb.bandLen l)).mulVec (c l)))) j := by
        intro l
        rw [bandHalfSpectrumContrib_def]
        dsimp only
        split_ifs
        rw [hraw]
      simp_rw [hterm]
      rw [← Finset.sum_apply]
  have hcomp :
      conjugateSymmetricCompletion
        (∑ l : Λ, bandHalfSpectrumContrib fb l ((dftMatrix (fb.bandLen l)).mulVec (c l))) = Y := by
    ext k
    by_cases hk : k.val ≤ L
    · rw [conjugateSymmetricCompletion_of_le _ k hk, hhalf k hk]
    · push Not at hk
      rw [conjugateSymmetricCompletion_of_gt _ k hk]
      let k' : Fin (2 * L) := ⟨2 * L - k.val, by omega⟩
      have hk'pos : 0 < k'.val := by dsimp [k']; omega
      have hk'le : k'.val ≤ L := by dsimp [k']; omega
      have hk_eq : (⟨2 * L - k'.val, by omega⟩ : Fin (2 * L)) = k := by
        ext; dsimp [k']; omega
      rw [hhalf k' hk'le]
      have hs := hsymm k' hk'pos
      rw [hk_eq] at hs
      exact hs.symm
  have hreal : realToComplexVec (packedSynthesis fb c) = fullSpectrumSynthesisComplex fb c := by
    rw [packedSynthesis_eq_completedFullSpectrumSynthesis fb c, hcomp,
      fullSpectrumSynthesisComplex_def]
  ext j
  rw [fullSpectrumSynthesis_def, ← hreal, realToComplexVec_apply, Complex.ofReal_re]

/-! ### 3. Unordered Packed Pairs and Router Fan-Out Bounds -/

/-- The unordered pair `{q, (-q) mod L}` of packed frequency bins accessed when untangling bin `q`
or bin `L - q`. -/
def packedPair (L : ℕ) [NeZero L] (q : Fin L) : Finset (Fin L) :=
  {q, negModPackedIdx L q.val}

theorem packedPair_def (L : ℕ) [NeZero L] (q : Fin L) :
    packedPair L q = {q, negModPackedIdx L q.val} := by rfl

@[simp, grind =]
theorem mem_packedPair_iff {L : ℕ} [NeZero L] (q p : Fin L) :
    p ∈ packedPair L q ↔ p = q ∨ p = negModPackedIdx L q.val := by simp [packedPair]

/-- Every unordered packed pair `{q, (-q) mod L}` contains at most `2` complex bins. -/
theorem card_packedPair_le_two (L : ℕ) [NeZero L] (q : Fin L) :
    (packedPair L q).card ≤ 2 := Finset.card_le_two

/-- Every unordered packed pair `{q, (-q) mod L}` supplies at most `4` real inputs to its router
block. -/
theorem two_mul_card_packedPair_le_four (L : ℕ) [NeZero L] (q : Fin L) :
    2 * (packedPair L q).card ≤ 4 := by
  have h := card_packedPair_le_two L q; omega

/-- Double application of `negModPackedIdx` on `Fin L` is the identity involution. -/
theorem negModPackedIdx_negModPackedIdx {L : ℕ} [NeZero L] (q : Fin L) :
    negModPackedIdx L (negModPackedIdx L q.val).val = q := by
  ext; rw [negModPackedIdx_val, negModPackedIdx_val]
  rcases eq_or_lt_of_le (Nat.zero_le q.val) with hq | hq
  · simp [← hq]
  · rw [Nat.mod_eq_of_lt q.isLt]
    have hlt : L - q.val < L := Nat.sub_lt (NeZero.pos L) hq
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, Nat.sub_sub_self (le_of_lt q.isLt),
      Nat.mod_eq_of_lt q.isLt]

/-- `negModPackedIdx` depends only on `k mod L`. -/
theorem negModPackedIdx_modPackedIdx {L : ℕ} [NeZero L] (k : ℕ) :
    negModPackedIdx L (modPackedIdx L k).val = negModPackedIdx L k := by
  ext; rw [negModPackedIdx_val, modPackedIdx_val, negModPackedIdx_val, Nat.mod_mod]

/-- Symmetry of unordered packed pairs: `packedPair L (-q mod L) = packedPair L q`. -/
@[simp]
theorem packedPair_negModPackedIdx {L : ℕ} [NeZero L] (q : Fin L) :
    packedPair L (negModPackedIdx L q.val) = packedPair L q := by
  rw [packedPair_def, packedPair_def, negModPackedIdx_negModPackedIdx, Finset.pair_comm]

/-- For any global bin `k`, the pair of packed bins `{k mod L, (-k) mod L}` accessed by
`bandRouter` equals `packedPair L (modPackedIdx L k)`. -/
theorem pair_modPackedIdx_eq_packedPair (L : ℕ) [NeZero L] (k : ℕ) :
    ({modPackedIdx L k, negModPackedIdx L k} : Finset (Fin L)) =
      packedPair L (modPackedIdx L k) := by
  rw [packedPair_def, negModPackedIdx_modPackedIdx]

/-- Whether a slot holds bin `k = q` or bin `k = L - q`, it reads the exact same unordered packed
pair `packedPair L q`. -/
theorem packedPair_modPackedIdx_eq_of_eq_or_sub {L : ℕ} [NeZero L] (q : Fin L) (k : ℕ)
    (hk : k = q.val ∨ k = L - q.val) :
    packedPair L (modPackedIdx L k) = packedPair L q := by
  rcases hk with rfl | rfl
  · rw [modPackedIdx_coe_fin]
  · rw [modPackedIdx_sub_self, packedPair_negModPackedIdx]

/-- The finite set of active band-slot pairs `⟨l, m⟩` across all bands whose slot holds a bin `k`
with nonzero window `g_{l, k} ≠ 0` reading the unordered packed pair `packedPair L q`. -/
noncomputable def pairActiveSlots {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (q : Fin L) : Finset (Σ l : Λ, Fin (fb.bandLen l)) := by
  classical
  exact Finset.univ.filter fun s ↦
    match fb.slotBin s.1 s.2 with
    | none => False
    | some k => fb.window s.1 k ≠ 0 ∧ packedPair L (modPackedIdx L k.val) = packedPair L q

theorem mem_pairActiveSlots_iff {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (q : Fin L) (s : Σ l : Λ, Fin (fb.bandLen l)) :
    s ∈ pairActiveSlots fb q ↔
      ∃ k : Fin (2 * L), fb.slotBin s.1 s.2 = some k ∧ fb.window s.1 k ≠ 0 ∧
        packedPair L (modPackedIdx L k.val) = packedPair L q := by
  classical
  simp only [pairActiveSlots, Finset.mem_filter, Finset.mem_univ, true_and]
  cases fb.slotBin s.1 s.2 <;> simp

/-- The fan-out `D_q` of the unordered packed pair `{q, (-q) mod L}`: the number of nonzero
band-spectrum entries across all bands that read `packedPair L q`. -/
noncomputable def pairFanOut {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (q : Fin L) : ℕ :=
  (pairActiveSlots fb q).card

/-- The maximum packed-pair router fan-out `D = max_q D_q`. -/
noncomputable def maxFanOut {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) : ℕ :=
  Finset.sup Finset.univ (pairFanOut fb)

theorem pairFanOut_def {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (q : Fin L) :
    pairFanOut fb q = (pairActiveSlots fb q).card := by rfl

theorem maxFanOut_def {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) :
    maxFanOut fb = Finset.sup Finset.univ (pairFanOut fb) := by rfl

/-- Every packed pair `q` has fan-out `D_q ≤ D`. -/
theorem pairFanOut_le_maxFanOut {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (q : Fin L) :
    pairFanOut fb q ≤ maxFanOut fb :=
  Finset.le_sup (f := pairFanOut fb) (Finset.mem_univ q)

/-- Every packed-pair router block has at most `2 * D` real outputs. -/
theorem two_mul_pairFanOut_le_two_mul_maxFanOut {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (q : Fin L) :
    2 * pairFanOut fb q ≤ 2 * maxFanOut fb :=
  Nat.mul_le_mul_left 2 (pairFanOut_le_maxFanOut fb q)

/-- Both the real input dimension `2 * (packedPair L q).card` and the real output dimension
`2 * pairFanOut fb q` of every router block `q` are bounded by
`factorisationWidthBound r (maxFanOut fb)`. -/
theorem routerBlock_dims_le_factorisationWidthBound {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (r : ℕ) (fb : CQTFilterbank L Λ) (q : Fin L) :
    2 * (packedPair L q).card ≤ factorisationWidthBound r (maxFanOut fb) ∧
      2 * pairFanOut fb q ≤ factorisationWidthBound r (maxFanOut fb) :=
  ⟨le_trans (two_mul_card_packedPair_le_four L q)
     (four_le_factorisationWidthBound r (maxFanOut fb)),
   le_trans (two_mul_pairFanOut_le_two_mul_maxFanOut fb q)
     (two_mul_fanOut_le_factorisationWidthBound r (maxFanOut fb))⟩

/-! ### 4. Concrete Multi-Band Instantiation and 50%-Overlap Sliced Streaming -/

/-- Band coefficient lengths `M_0 = 2` and `M_1 = 4` of the concrete two-band ragged CQT
filterbank on slice length `2L = 4` (`L = 2`). -/
def exampleBandLen : Fin 2 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 4

/-- Overlapping spectral windows of the concrete two-band CQT filterbank: band 0 covers bins `0, 1`
with weight `1`, while band 1 covers all four bins `0, 1, 2, 3` with weight `1`. -/
def exampleWindow (l : Fin 2) (k : Fin 4) : ℝ :=
  match l with
  | ⟨0, _⟩ => if k.val < 2 then 1 else 0
  | ⟨1, _⟩ => 1

/-- Slot assignments of the concrete two-band CQT filterbank: band 0 places bins `0, 1` into its
`2` slots, while band 1 places bins `0, 1, 2, 3` into its `4` slots. -/
def exampleSlotBin : (l : Fin 2) → Fin (exampleBandLen l) → Option (Fin 4)
  | ⟨0, _⟩, m => some ⟨m.val, lt_trans m.isLt (by decide : 2 < 4)⟩
  | ⟨1, _⟩, m => some ⟨m.val, m.isLt⟩

/-- Concrete non-degenerate two-band CQT filterbank on `L = 2` (`N = 4`) with ragged band lengths
`M_0 = 2` and `M_1 = 4` and overlapping nonzero spectral windows. -/
def exampleMultiBandFilterbank : CQTFilterbank 2 (Fin 2) where
  bandLen := exampleBandLen
  window := exampleWindow
  slotBin := exampleSlotBin

/-- The concrete two-band filterbank has distinct (ragged) band lengths `M_0 = 2 ≠ 4 = M_1` and
overlapping nonzero windows at frequency bins `0` and `1`. -/
theorem exampleMultiBandFilterbank_ragged_and_overlapping :
    exampleMultiBandFilterbank.bandLen 0 = 2 ∧
      exampleMultiBandFilterbank.bandLen 1 = 4 ∧
      exampleMultiBandFilterbank.window 0 0 ≠ 0 ∧
      exampleMultiBandFilterbank.window 1 0 ≠ 0 ∧
      exampleMultiBandFilterbank.window 0 1 ≠ 0 ∧
      exampleMultiBandFilterbank.window 1 1 ≠ 0 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> simp [exampleMultiBandFilterbank, exampleWindow]

private lemma exampleMultiBandFilterbank_slotBin_val (l : Fin 2)
    (m : Fin (exampleMultiBandFilterbank.bandLen l)) :
    ∃ hlt : m.val < 4, exampleMultiBandFilterbank.slotBin l m = some ⟨m.val, hlt⟩ := by
  rcases l with ⟨_ | _ | l, hl⟩
  · exact ⟨lt_trans m.isLt (by decide : 2 < 4), rfl⟩
  · exact ⟨m.isLt, rfl⟩
  · omega

/-- Slot injectivity holds for every band of `exampleMultiBandFilterbank`. -/
theorem isSlotInjective_exampleMultiBandFilterbank (l : Fin 2) :
    IsSlotInjective exampleMultiBandFilterbank l := by
  intro m₁ m₂ k hm₁ hm₂
  rcases exampleMultiBandFilterbank_slotBin_val l m₁ with ⟨h1, heq1⟩
  rcases exampleMultiBandFilterbank_slotBin_val l m₂ with ⟨h2, heq2⟩
  rw [heq1] at hm₁; rw [heq2, ← hm₁] at hm₂
  injection hm₂ with hfin
  ext
  exact (Fin.mk.inj_iff.mp hfin).symm

/-- Support coverage holds for every band and frequency bin of `exampleMultiBandFilterbank`. -/
theorem coversSupport_exampleMultiBandFilterbank (l : Fin 2) (k : Fin 4) :
    CoversSupport exampleMultiBandFilterbank l k := by
  intro hw
  rcases l with ⟨_ | _ | l, hl⟩
  · have hk : k.val < 2 := by
      by_contra hge; apply hw
      change exampleWindow ⟨0, hl⟩ k = 0; simp [exampleWindow, hge]
    exact ⟨⟨k.val, hk⟩, by ext; rfl⟩
  · exact ⟨⟨k.val, k.isLt⟩, by ext; rfl⟩
  · omega

/-- Every frequency bin of `exampleMultiBandFilterbank` has strictly positive aggregate window
weight (`a_k ≥ 4 > 0`). -/
theorem aggregateWeight_pos_exampleMultiBandFilterbank (k : Fin 4) :
    0 < aggregateWeight exampleMultiBandFilterbank k := by
  rw [aggregateWeight_def, Fin.sum_univ_two]
  have h0 : 0 ≤ (exampleMultiBandFilterbank.bandLen 0 : ℝ) *
      (exampleMultiBandFilterbank.window 0 k) ^ 2 := by positivity
  have h1 : (exampleMultiBandFilterbank.bandLen 1 : ℝ) *
      (exampleMultiBandFilterbank.window 1 k) ^ 2 = 4 := by
    change (4 : ℝ) * (1 : ℝ) ^ 2 = 4; norm_num
  linarith

/-- `exampleMultiBandFilterbank` satisfies full-spectrum painlessness (`IsPainlessFullSpectrum`). -/
theorem isPainlessFullSpectrum_exampleMultiBandFilterbank :
    IsPainlessFullSpectrum exampleMultiBandFilterbank := by
  refine ⟨fun l ↦ by fin_cases l <;> decide, isSlotInjective_exampleMultiBandFilterbank,
    coversSupport_exampleMultiBandFilterbank, aggregateWeight_pos_exampleMultiBandFilterbank⟩

/-- `exampleMultiBandFilterbank` satisfies half-spectrum painlessness (`IsPainlessHalfSpectrum`). -/
theorem isPainlessHalfSpectrum_exampleMultiBandFilterbank :
    IsPainlessHalfSpectrum exampleMultiBandFilterbank :=
  isPainlessFullSpectrum_exampleMultiBandFilterbank.toHalfSpectrum

/-- Both the packed length `L = 2` and all band lengths `M_0 = 2, M_1 = 4` of
`exampleMultiBandFilterbank` are radix-`2` factorable. -/
theorem isRadixFactorable_exampleMultiBandFilterbank :
    IsRadixFactorable 2 2 ∧
      ∀ l : Fin 2, IsRadixFactorable 2 (exampleMultiBandFilterbank.bandLen l) := by
  refine ⟨isRadixFactorable_of_bounds (le_refl 2) (le_refl 2), fun l ↦ ?_⟩
  rcases l with ⟨_ | _ | l, hl⟩
  · exact isRadixFactorable_of_bounds (le_refl 2) (le_refl 2)
  · exact (isRadixFactorable_iff 2 4).mpr
      ⟨[2, 2], (isRadixFactorisation_iff 2 4 [2, 2]).mpr (by decide)⟩
  · omega

/-- Exact packed synthesis-analysis reconstruction on `exampleMultiBandFilterbank` for every real
signal `x ∈ ℝ^4`. -/
@[simp]
theorem packedSynthesis_cqtAnalysis_exampleMultiBandFilterbank (x : Fin 4 → ℝ) :
    packedSynthesis exampleMultiBandFilterbank
      (cqtAnalysis exampleMultiBandFilterbank x) = x :=
  packedSynthesis_cqtAnalysis exampleMultiBandFilterbank
    isPainlessHalfSpectrum_exampleMultiBandFilterbank x

/-- Exact full-spectrum synthesis-analysis reconstruction on `exampleMultiBandFilterbank` for every
real signal `x ∈ ℝ^4`. -/
@[simp]
theorem fullSpectrumSynthesis_cqtAnalysis_exampleMultiBandFilterbank (x : Fin 4 → ℝ) :
    fullSpectrumSynthesis exampleMultiBandFilterbank
      (cqtAnalysis exampleMultiBandFilterbank x) = x :=
  fullSpectrumSynthesis_cqtAnalysis exampleMultiBandFilterbank
    isPainlessFullSpectrum_exampleMultiBandFilterbank x

/-! ### 50%-Overlap Sliced Streaming Reconstruction -/

/-- Extraction of the `s`-th signal slice of length `2 * L` with 50% hop size `L` and transition
window `w : Fin (2 * L) → ℝ` from a long signal `x : ℕ → ℝ`. -/
def extractSlice (L : ℕ) (w : Fin (2 * L) → ℝ) (x : ℕ → ℝ) (s : ℕ) (j : Fin (2 * L)) : ℝ :=
  w j * x (s * L + j.val)

theorem extractSlice_def (L : ℕ) (w : Fin (2 * L) → ℝ) (x : ℕ → ℝ) (s : ℕ) (j : Fin (2 * L)) :
    extractSlice L w x s j = w j * x (s * L + j.val) := by rfl

/-- Independent per-slice CQT analysis of the `s`-th windowed slice of a long signal `x : ℕ → ℝ`. -/
noncomputable def slicedCqtAnalysis {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (w : Fin (2 * L) → ℝ) (x : ℕ → ℝ) (s : ℕ) (l : Λ) : Fin (fb.bandLen l) → ℂ :=
  cqtAnalysis fb (extractSlice L w x s) l

theorem slicedCqtAnalysis_def {L : ℕ} {Λ : Type*} (fb : CQTFilterbank L Λ)
    (w : Fin (2 * L) → ℝ) (x : ℕ → ℝ) (s : ℕ) :
    slicedCqtAnalysis fb w x s = cqtAnalysis fb (extractSlice L w x s) := by rfl

/-- The 50%-overlap partition-of-unity condition on a transition window `w : Fin (2 * L) → ℝ`:
the trailing half `w(L + r)` of slice `s` and the leading half `w(r)` of slice `s + 1` sum to `1`
for every offset `0 ≤ r < L`. -/
def IsHalfOverlapPartitionOfUnity {L : ℕ} (w : Fin (2 * L) → ℝ) : Prop :=
  ∀ r : Fin L, w ⟨L + r.val, by omega⟩ + w ⟨r.val, by omega⟩ = 1

@[simp, grind =]
theorem isHalfOverlapPartitionOfUnity_iff {L : ℕ} (w : Fin (2 * L) → ℝ) :
    IsHalfOverlapPartitionOfUnity w ↔
      ∀ r : Fin L, w ⟨L + r.val, by omega⟩ + w ⟨r.val, by omega⟩ = 1 := by rfl

/-- Consecutive two-slice 50%-overlap streaming reconstruction: for any half-spectrum painless CQT
filterbank `fb` and transition window `w` satisfying `IsHalfOverlapPartitionOfUnity w`, transforming
slices `s` and `s + 1` independently with `slicedCqtAnalysis` and `packedSynthesis` and adding their
overlapping halves recovers the exact signal sample `x ((s + 1) * L + r)` for all `r ∈ Fin L`. -/
theorem consecutiveSliceOverlapAdd_reconstructs_signal {L : ℕ} {Λ : Type*}
    [Fintype Λ] [NeZero L] (fb : CQTFilterbank L Λ) (hfb : IsPainlessHalfSpectrum fb)
    (w : Fin (2 * L) → ℝ) (hw : IsHalfOverlapPartitionOfUnity w)
    (x : ℕ → ℝ) (s : ℕ) (r : Fin L) :
    packedSynthesis fb (slicedCqtAnalysis fb w x s) ⟨L + r.val, by omega⟩ +
      packedSynthesis fb (slicedCqtAnalysis fb w x (s + 1)) ⟨r.val, by omega⟩ =
      x ((s + 1) * L + r.val) := by
  rw [slicedCqtAnalysis_def, slicedCqtAnalysis_def,
    packedSynthesis_cqtAnalysis fb hfb, packedSynthesis_cqtAnalysis fb hfb,
    extractSlice_def, extractSlice_def]
  dsimp only
  have hidx : s * L + (L + r.val) = (s + 1) * L + r.val := by ring
  rw [hidx, ← add_mul, hw r, one_mul]

/-- Overlap-add accumulation of `S` reconstructed slices of length `2 * L` with 50% hop size `L` at
global sample index `t`. -/
def overlapAddSlices (L S : ℕ) (slices : Fin S → Fin (2 * L) → ℝ) (t : ℕ) : ℝ :=
  ∑ s : Fin S,
    if h : s.val * L ≤ t ∧ t < s.val * L + 2 * L then
      slices s ⟨t - s.val * L, by omega⟩
    else 0

theorem overlapAddSlices_def (L S : ℕ) (slices : Fin S → Fin (2 * L) → ℝ) (t : ℕ) :
    overlapAddSlices L S slices t =
      ∑ s : Fin S,
        if h : s.val * L ≤ t ∧ t < s.val * L + 2 * L then
          slices s ⟨t - s.val * L, by omega⟩
        else 0 := by rfl

/-- Multi-slice 50%-overlap streaming reconstruction: at any global sample index `t` where the
shifted slice transition windows sum to `1`, applying `cqtAnalysis fb` and `packedSynthesis fb`
independently to each slice and overlap-adding recovers `x t` exactly. -/
theorem slicedOverlapAdd_reconstructs_signal {L S : ℕ} {Λ : Type*}
    [Fintype Λ] [NeZero L] (fb : CQTFilterbank L Λ) (hfb : IsPainlessHalfSpectrum fb)
    (w : Fin (2 * L) → ℝ) (x : ℕ → ℝ) (t : ℕ)
    (hpart :
      (∑ s : Fin S,
        if h : s.val * L ≤ t ∧ t < s.val * L + 2 * L then
          w ⟨t - s.val * L, by omega⟩
        else 0) = 1) :
    overlapAddSlices L S
      (fun s ↦ packedSynthesis fb (slicedCqtAnalysis fb w x s.val)) t = x t := by
  rw [overlapAddSlices_def]
  have hterm : ∀ s : Fin S,
      (if h : s.val * L ≤ t ∧ t < s.val * L + 2 * L then
        packedSynthesis fb (slicedCqtAnalysis fb w x s.val) ⟨t - s.val * L, by omega⟩
      else 0) =
      (if h : s.val * L ≤ t ∧ t < s.val * L + 2 * L then
        w ⟨t - s.val * L, by omega⟩
      else 0) * x t := by
    intro s
    split_ifs with h
    · rw [slicedCqtAnalysis_def, packedSynthesis_cqtAnalysis fb hfb, extractSlice_def]
      dsimp only
      rw [Nat.add_sub_of_le h.1]
    · ring
  simp_rw [hterm, ← Finset.sum_mul, hpart, one_mul]

/-- Explicit 50%-overlap Tukey (flat-top with raised-cosine taper) transition window on a slice of
length `2 * L` with transition half-width `t`: zero on `[0, L / 2 - t]`, smoothly rising over
`(L / 2 - t, L / 2 + t)`, equal to `1` on `[L / 2 + t, 3 * L / 2 - t]`, smoothly tapering over
`(3 * L / 2 - t, 3 * L / 2 + t)`, and zero thereafter. -/
noncomputable def tukeyTransitionWindow (L : ℕ) (t : ℝ) (j : Fin (2 * L)) : ℝ :=
  let u : ℝ := (j.val : ℝ)
  let halfL : ℝ := (L : ℝ) / 2
  if u ≤ halfL - t then 0
  else if u < halfL + t then (1 + Real.sin (Real.pi * (u - halfL) / (2 * t))) / 2
  else if u ≤ 3 * halfL - t then 1
  else if u < 3 * halfL + t then (1 - Real.sin (Real.pi * (u - 3 * halfL) / (2 * t))) / 2
  else 0

theorem tukeyTransitionWindow_def (L : ℕ) (t : ℝ) (j : Fin (2 * L)) :
    tukeyTransitionWindow L t j =
      let u : ℝ := (j.val : ℝ)
      let halfL : ℝ := (L : ℝ) / 2
      if u ≤ halfL - t then 0
      else if u < halfL + t then (1 + Real.sin (Real.pi * (u - halfL) / (2 * t))) / 2
      else if u ≤ 3 * halfL - t then 1
      else if u < 3 * halfL + t then (1 - Real.sin (Real.pi * (u - 3 * halfL) / (2 * t))) / 2
      else 0 := by rfl

/-- The Tukey transition window takes nonnegative values at every sample index. -/
theorem tukeyTransitionWindow_nonneg (L : ℕ) (t : ℝ) (j : Fin (2 * L)) :
    0 ≤ tukeyTransitionWindow L t j := by
  rw [tukeyTransitionWindow_def]
  dsimp only
  split_ifs
  · exact le_refl 0
  · linarith [Real.neg_one_le_sin (Real.pi * ((j.val : ℝ) - (L : ℝ) / 2) / (2 * t))]
  · exact zero_le_one
  · linarith [Real.sin_le_one (Real.pi * ((j.val : ℝ) - 3 * ((L : ℝ) / 2)) / (2 * t))]
  · exact le_refl 0

/-- The Tukey transition window is bounded above by `1` at every sample index. -/
theorem tukeyTransitionWindow_le_one (L : ℕ) (t : ℝ) (j : Fin (2 * L)) :
    tukeyTransitionWindow L t j ≤ 1 := by
  rw [tukeyTransitionWindow_def]
  dsimp only
  split_ifs
  · exact zero_le_one
  · linarith [Real.sin_le_one (Real.pi * ((j.val : ℝ) - (L : ℝ) / 2) / (2 * t))]
  · exact le_refl 1
  · linarith [Real.neg_one_le_sin (Real.pi * ((j.val : ℝ) - 3 * ((L : ℝ) / 2)) / (2 * t))]
  · exact zero_le_one

/-- For any positive transition half-width `0 < t` with `2 * t ≤ L`, the Tukey transition window
`tukeyTransitionWindow L t` satisfies the 50%-overlap partition-of-unity condition. -/
theorem isHalfOverlapPartitionOfUnity_tukeyTransitionWindow {L : ℕ} {t : ℝ}
    (ht : 0 < t) (h2t : 2 * t ≤ (L : ℝ)) :
    IsHalfOverlapPartitionOfUnity (tukeyTransitionWindow L t) := by
  intro r
  rw [tukeyTransitionWindow_def, tukeyTransitionWindow_def]
  dsimp only
  have hr_nonneg : (0 : ℝ) ≤ (r.val : ℝ) := Nat.cast_nonneg r.val
  have hr_lt : (r.val : ℝ) < (L : ℝ) := Nat.cast_lt.mpr r.isLt
  have hcast : ((L + r.val : ℕ) : ℝ) = (L : ℝ) + (r.val : ℝ) := Nat.cast_add L r.val
  rw [hcast]
  split_ifs <;> try linarith
  have harg : (L : ℝ) + (r.val : ℝ) - 3 * ((L : ℝ) / 2) = (r.val : ℝ) - (L : ℝ) / 2 := by ring
  rw [harg]
  ring

/-- Existence of a positive transition half-width `t` (specifically `t = L / 2`, the raised-cosine
Hann transition) for which `tukeyTransitionWindow L t` satisfies the 50%-overlap
partition-of-unity condition. -/
theorem exists_tukeyTransitionWindow_halfOverlap (L : ℕ) [NeZero L] :
    ∃ t : ℝ, 0 < t ∧ 2 * t ≤ (L : ℝ) ∧
      IsHalfOverlapPartitionOfUnity (tukeyTransitionWindow L t) := by
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  refine ⟨(L : ℝ) / 2, by linarith, by linarith, ?_⟩
  exact isHalfOverlapPartitionOfUnity_tukeyTransitionWindow (by linarith) (by linarith)

/-- Exact consecutive two-slice 50%-overlap streaming reconstruction using the explicit Tukey
transition window `tukeyTransitionWindow L t` for any half-spectrum painless CQT filterbank `fb`
and transition half-width `0 < t` with `2 * t ≤ L`. -/
theorem consecutiveSliceOverlapAdd_tukeyTransitionWindow {L : ℕ} {Λ : Type*}
    [Fintype Λ] [NeZero L] (fb : CQTFilterbank L Λ) (hfb : IsPainlessHalfSpectrum fb)
    {t : ℝ} (ht : 0 < t) (h2t : 2 * t ≤ (L : ℝ))
    (x : ℕ → ℝ) (s : ℕ) (r : Fin L) :
    packedSynthesis fb (slicedCqtAnalysis fb (tukeyTransitionWindow L t) x s)
        ⟨L + r.val, by omega⟩ +
      packedSynthesis fb (slicedCqtAnalysis fb (tukeyTransitionWindow L t) x (s + 1))
        ⟨r.val, by omega⟩ =
      x ((s + 1) * L + r.val) :=
  consecutiveSliceOverlapAdd_reconstructs_signal fb hfb (tukeyTransitionWindow L t)
    (isHalfOverlapPartitionOfUnity_tukeyTransitionWindow ht h2t) x s r

/-- Multi-slice 50%-overlap streaming reconstruction with the explicit Tukey transition window
`tukeyTransitionWindow L t`: for any interior sample `L ≤ t₀ < S * L` covered by two consecutive
slices `s₀ = t₀ / L - 1` and `s₀ + 1`, overlap-adding the independently analysed and
packed-synthesized slices recovers `x t₀` identically. -/
theorem slicedOverlapAdd_tukeyTransitionWindow {L S : ℕ} {Λ : Type*}
    [Fintype Λ] [NeZero L] (fb : CQTFilterbank L Λ) (hfb : IsPainlessHalfSpectrum fb)
    {t : ℝ} (ht : 0 < t) (h2t : 2 * t ≤ (L : ℝ))
    (x : ℕ → ℝ) (t₀ : ℕ) (htLo : L ≤ t₀) (htHi : t₀ < S * L) :
    overlapAddSlices L S
      (fun s ↦ packedSynthesis fb (slicedCqtAnalysis fb (tukeyTransitionWindow L t) x s.val))
      t₀ = x t₀ := by
  refine slicedOverlapAdd_reconstructs_signal fb hfb (tukeyTransitionWindow L t) x t₀ ?_
  have hLpos : 0 < L := NeZero.pos L
  let s₀ : ℕ := t₀ / L - 1
  let r : Fin L := ⟨t₀ % L, Nat.mod_lt t₀ hLpos⟩
  have hdiv_ge : 1 ≤ t₀ / L := (Nat.le_div_iff_mul_le hLpos).mpr (by simpa using htLo)
  have hs0_succ : s₀ + 1 = t₀ / L := Nat.sub_add_cancel hdiv_ge
  have hdiv_lt : t₀ / L < S := by
    by_contra hge
    push Not at hge
    have : S * L ≤ (t₀ / L) * L := Nat.mul_le_mul_right L hge
    have : (t₀ / L) * L ≤ t₀ := Nat.div_mul_le_self t₀ L
    omega
  have hs1_lt : s₀ + 1 < S := by omega
  have hs0_lt : s₀ < S := by omega
  have ht0_eq : t₀ = (s₀ + 1) * L + r.val := by
    have hdm := Nat.div_add_mod t₀ L
    dsimp [r]
    rw [← hs0_succ, mul_comm] at hdm
    exact hdm.symm
  have ht0_s0 : t₀ = s₀ * L + (L + r.val) := by
    calc
      t₀ = (s₀ + 1) * L + r.val := ht0_eq
      _ = s₀ * L + (L + r.val) := by ring
  let idx0 : Fin S := ⟨s₀, hs0_lt⟩
  let idx1 : Fin S := ⟨s₀ + 1, hs1_lt⟩
  have hidx_ne : idx0 ≠ idx1 := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [idx0, idx1] at hv
    omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0),
    ← Finset.add_sum_erase (Finset.univ.erase idx0) _
      (Finset.mem_erase.mpr ⟨hidx_ne.symm, Finset.mem_univ idx1⟩)]
  have hrest :
      (∑ s ∈ (Finset.univ.erase idx0).erase idx1,
        if h : s.val * L ≤ t₀ ∧ t₀ < s.val * L + 2 * L then
          tukeyTransitionWindow L t ⟨t₀ - s.val * L, by omega⟩
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hs
    have hs0 : s.val ≠ s₀ := fun h ↦ hs.2.1 (Fin.ext h)
    have hs1 : s.val ≠ s₀ + 1 := fun h ↦ hs.1 (Fin.ext h)
    split_ifs with h
    · exfalso
      rcases lt_or_gt_of_ne hs0 with hlt | hgt
      · have hle : (s.val + 2) * L ≤ (s₀ + 1) * L := Nat.mul_le_mul_right L (by omega)
        have hstep : (s.val + 2) * L = s.val * L + 2 * L := by ring
        omega
      · have hle : (s₀ + 2) * L ≤ s.val * L := Nat.mul_le_mul_right L (by omega)
        have hstep : (s₀ + 2) * L = (s₀ + 1) * L + L := by ring
        have hrlt := r.isLt
        omega
    · rfl
  rw [hrest, add_zero]
  have hterm0 :
      (if h : idx0.val * L ≤ t₀ ∧ t₀ < idx0.val * L + 2 * L then
        tukeyTransitionWindow L t ⟨t₀ - idx0.val * L, by omega⟩
      else 0) = tukeyTransitionWindow L t ⟨L + r.val, by omega⟩ := by
    split_ifs with h
    · congr 1
      ext
      dsimp [idx0]
      omega
    · exfalso
      apply h
      dsimp [idx0]
      have hrlt := r.isLt
      omega
  have hterm1 :
      (if h : idx1.val * L ≤ t₀ ∧ t₀ < idx1.val * L + 2 * L then
        tukeyTransitionWindow L t ⟨t₀ - idx1.val * L, by omega⟩
      else 0) = tukeyTransitionWindow L t ⟨r.val, by omega⟩ := by
    split_ifs with h
    · congr 1
      ext
      dsimp [idx1]
      omega
    · exfalso
      apply h
      dsimp [idx1]
      have hrlt := r.isLt
      omega
  rw [hterm0, hterm1]
  exact isHalfOverlapPartitionOfUnity_tukeyTransitionWindow ht h2t r

/-! ### 5. Completed Full-Spectrum Synthesis and Half-Spectrum Painless Witness -/

/-- Real full-spectrum synthesis obtained by conjugate-symmetrically completing the summed
half-spectrum band contributions and taking the real part of the length-`2L` inverse DFT. -/
noncomputable def completedFullSpectrumSynthesis {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) (j : Fin (2 * L)) : ℝ :=
  ((invDftMatrix (2 * L)).mulVec (conjugateSymmetricCompletion
    (∑ l : Λ, bandHalfSpectrumContrib fb l ((dftMatrix (fb.bandLen l)).mulVec (c l)))) j).re

theorem completedFullSpectrumSynthesis_def {L : ℕ} {Λ : Type*} [Fintype Λ]
    (fb : CQTFilterbank L Λ) (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) (j : Fin (2 * L)) :
    completedFullSpectrumSynthesis fb c j =
      ((invDftMatrix (2 * L)).mulVec (conjugateSymmetricCompletion
        (∑ l : Λ, bandHalfSpectrumContrib fb l ((dftMatrix (fb.bandLen l)).mulVec (c l)))) j).re :=
  by rfl

/-- Conjugate-symmetrically completed full-spectrum synthesis equals `packedSynthesis` identically
for arbitrary (including modified or generated) band coefficients `c`. -/
theorem completedFullSpectrumSynthesis_eq_packedSynthesis {L : ℕ} {Λ : Type*} [Fintype Λ]
    [NeZero L] (fb : CQTFilterbank L Λ) (c : (l : Λ) → Fin (fb.bandLen l) → ℂ) :
    completedFullSpectrumSynthesis fb c = packedSynthesis fb c := by
  ext j
  have h := congrFun (packedSynthesis_eq_completedFullSpectrumSynthesis fb c) j
  rw [completedFullSpectrumSynthesis_def, ← h, realToComplexVec_apply, Complex.ofReal_re]

/-- Exact reconstruction `completedFullSpectrumSynthesis fb (cqtAnalysis fb x) = x` under
half-spectrum painlessness. -/
theorem completedFullSpectrumSynthesis_cqtAnalysis {L : ℕ} {Λ : Type*} [Fintype Λ] [NeZero L]
    (fb : CQTFilterbank L Λ) (hfb : IsPainlessHalfSpectrum fb) (x : Fin (2 * L) → ℝ) :
    completedFullSpectrumSynthesis fb (cqtAnalysis fb x) = x := by
  rw [completedFullSpectrumSynthesis_eq_packedSynthesis, packedSynthesis_cqtAnalysis fb hfb x]

/-- Concrete ragged half-spectrum-only two-band CQT filterbank on `L = 3` (`2L = 6`), with band
lengths `M_0 = 2` (bins `0, 1`) and `M_1 = 4` (bins `1, 2, 3`, slot `3` empty), leaving negative
frequency bins `4, 5` uncovered. -/
def exampleHalfSpectrumFilterbank : CQTFilterbank 3 (Fin 2) where
  bandLen | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 4
  window | ⟨0, _⟩, k => if k.val < 2 then 1 else 0
         | ⟨1, _⟩, k => if 1 ≤ k.val ∧ k.val ≤ 3 then 1 else 0
  slotBin | ⟨0, _⟩, m => some ⟨m.val, lt_trans m.isLt (by decide : 2 < 6)⟩
          | ⟨1, _⟩, m => if h : m.val < 3 then some ⟨m.val + 1, by omega⟩ else none

/-- `exampleHalfSpectrumFilterbank` satisfies half-spectrum painlessness. -/
theorem isPainlessHalfSpectrum_exampleHalfSpectrumFilterbank :
    IsPainlessHalfSpectrum exampleHalfSpectrumFilterbank := by
  refine ⟨fun l ↦ by fin_cases l <;> decide, ?_, ?_, ?_⟩
  · intro l m₁ m₂ k hm₁ hm₂
    rcases l with ⟨_ | _ | l, hl⟩
    · dsimp [exampleHalfSpectrumFilterbank] at hm₁ hm₂
      injection hm₁ with h1; injection hm₂ with h2
      exact Fin.ext (Fin.mk.inj (h1.trans h2.symm))
    · dsimp [exampleHalfSpectrumFilterbank] at hm₁ hm₂
      split_ifs at hm₁ hm₂; simp_all [Fin.ext_iff]; omega
    · omega
  · intro l k _hk hw
    rcases l with ⟨_ | _ | l, hl⟩
    · have hk : k.val < 2 := by
        by_contra hge; apply hw; dsimp [exampleHalfSpectrumFilterbank]; rw [ite_eq_right hge]
      exact ⟨⟨k.val, hk⟩, by simp [exampleHalfSpectrumFilterbank]⟩
    · have hk : 1 ≤ k.val ∧ k.val ≤ 3 := by
        by_contra hnot; apply hw; dsimp [exampleHalfSpectrumFilterbank]; rw [ite_eq_right hnot]
      refine ⟨⟨k.val - 1, show k.val - 1 < 4 by omega⟩, ?_⟩
      simp [exampleHalfSpectrumFilterbank, show k.val - 1 < 3 by omega, Nat.sub_add_cancel hk.1]
    · omega
  · intro k hk
    rw [aggregateWeight_def, Fin.sum_univ_two]
    change 0 < (2 : ℝ) * (if k.val < 2 then (1 : ℝ) else 0) ^ 2 +
      (4 : ℝ) * (if 1 ≤ k.val ∧ k.val ≤ 3 then (1 : ℝ) else 0) ^ 2
    by_cases h0 : k.val < 2
    · have : 0 ≤ (4 : ℝ) * (if 1 ≤ k.val ∧ k.val ≤ 3 then (1 : ℝ) else 0) ^ 2 := by positivity
      simp only [h0, ↓reduceIte]; linarith
    · simp only [h0, ↓reduceIte, show 1 ≤ k.val ∧ k.val ≤ 3 by omega, and_self]; norm_num

end Papers.arxiv_2609_29119
