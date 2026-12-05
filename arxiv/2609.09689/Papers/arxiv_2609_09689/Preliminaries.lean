module

public import PaperLib.Probability.WeakConvergence.MultivariateCdf
public import PaperLib.Probability.WeakConvergence.SkorokhodRepresentation

/-
Source: "A Self-Contained Proof of the Portmanteau Theorem" by Benjamin Smith
(https://arxiv.org/abs/2609.09689v1).
Copyright (c) 2026 Benjamin Smith.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
This work is provided without warranties of any kind.
Modifications: adapted and formalized in Lean 4 from the original LaTeX source;
no endorsement by the original author is implied.
-/

/-!
# Preliminaries for the Portmanteau Theorem

This module formalizes under standard Lean axioms the probabilistic preliminary results stated in
Section 1 ("Preliminaries") of Benjamin Smith, *"A Self-Contained Proof of the Portmanteau
Theorem"* (`arXiv:2609.09689v1`): Skorokhod's representation theorem, the monotone convergence
theorem, and the bounded convergence theorem.

## Main declarations

* `Papers.arxiv_2609_09689.skorokhod_representation_isCdf`: Skorokhod's representation theorem for
  cumulative distribution functions `F_n, F : ℝ → ℝ` satisfying `ProbabilityTheory.IsCdf`.
* `skorokhod_representation_multivariateCdf`: Skorokhod's representation theorem
  for `EuclideanSpace ℝ (Fin d)`-valued random vectors whose joint cumulative distribution
  functions `ProbabilityTheory.multivariateCdf` converge at every continuity point of the limit.
* `skorokhod_representation_tendstoInDistribution`: Skorokhod's representation
  theorem for sequences of random elements in a Polish Borel space converging in distribution.
* `Papers.arxiv_2609_09689.monotone_convergence_lintegral_ofReal`,
  `monotone_convergence_lintegral_ofReal_ae`: monotone convergence theorem in
  `ℝ≥0∞` via `ENNReal.ofReal` for pointwise and almost-everywhere nonnegative nondecreasing
  sequences on an arbitrary measure space, with no measurability hypothesis on the limit function.
* `monotone_convergence_integral`: real-valued Bochner expectation form of the
  monotone convergence theorem when the pointwise limit `X` is integrable, deducing integrability
  of every `X_n n` and convergence of `∫ ω, X_n n ω ∂P` to `∫ ω, X ω ∂P`.
* `monotone_convergence_unbounded_witness`: concrete witness on `(0, 1)` showing
  that finite nonnegative expectations can diverge to `⊤` under monotone pointwise convergence when
  the limit is not integrable.
* `Papers.arxiv_2609_09689.integrable_of_bounded_ae_tendsto`,
  `Papers.arxiv_2609_09689.bounded_convergence_integral`,
  `bounded_convergence_integral_ae`: bounded convergence theorem on any finite
  measure space, deducing integrability of the sequence and its almost-everywhere limit and
  convergence of real-valued expectations with no extra measurability hypothesis on `Z` or sign
  hypothesis on `M`.

## Source correspondence

Corresponds to Section 1 ("Preliminaries", `main.tex`, lines 38–56) of `arXiv:2609.09689v1`:
* `\begin{skorohod}` (`main.tex`, lines 41–43):
  `Papers.arxiv_2609_09689.skorokhod_representation_isCdf`,
  `Papers.arxiv_2609_09689.skorokhod_representation_multivariateCdf`,
  `Papers.arxiv_2609_09689.skorokhod_representation_tendstoInDistribution`.
* `\begin{mct}` (`main.tex`, lines 45–50):
  `Papers.arxiv_2609_09689.monotone_convergence_lintegral_ofReal`,
  `Papers.arxiv_2609_09689.monotone_convergence_lintegral_ofReal_ae`,
  `Papers.arxiv_2609_09689.monotone_convergence_integral`,
  `Papers.arxiv_2609_09689.monotone_convergence_unbounded_witness`.
* `\begin{bct}` (`main.tex`, lines 52–55):
  `Papers.arxiv_2609_09689.integrable_of_bounded_ae_tendsto`,
  `Papers.arxiv_2609_09689.bounded_convergence_integral`,
  `Papers.arxiv_2609_09689.bounded_convergence_integral_ae`.

## Implementation notes

* Section 1 states Skorokhod's representation theorem for distribution functions (`main.tex`,
  lines 41–43) and Section 2 applies it to random vectors (`main.tex`, line 125); we export the
  univariate functional `IsCdf` form (`skorokhod_representation_isCdf`), the multivariate joint
  distribution function form on `EuclideanSpace ℝ (Fin d)`
  (`skorokhod_representation_multivariateCdf`), and the Polish-space convergence-in-distribution
  form (`skorokhod_representation_tendstoInDistribution`).
* Nonnegative expectations in the monotone convergence theorem take values in `[0, ∞]` via
  `lintegral` and `ENNReal.ofReal` (`monotone_convergence_lintegral_ofReal`), accompanied by the
  real-valued Bochner corollary (`monotone_convergence_integral`) when the limit is integrable.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_09689

/-! ### Skorokhod's Representation Theorem -/

/-- **Skorokhod's representation theorem for cumulative distribution functions on `ℝ`.** If
`F_n : ℕ → ℝ → ℝ` and `F : ℝ → ℝ` satisfy `IsCdf` and `F_n n x` converges to `F x` at every
continuity point `x` of `F`, then there exist a probability space `(Ω, mΩ, P)` and measurable
random variables `Y_n : ℕ → Ω → ℝ` and `Y : Ω → ℝ` with cumulative distribution functions `F_n n`
and `F` such that `Y_n n ω → Y ω` almost surely. -/
theorem skorokhod_representation_isCdf {F_n : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hFn : ∀ n, IsCdf (F_n n)) (hF : IsCdf F)
    (hlim : ∀ x, ContinuousAt F x → Tendsto (fun n ↦ F_n n x) atTop (𝓝 (F x))) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y_n : ℕ → Ω → ℝ) (Y : Ω → ℝ),
      (∀ n, Measurable (Y_n n)) ∧ Measurable Y ∧
      (∀ n, (cdf (P.map (Y_n n)) : ℝ → ℝ) = F_n n) ∧
      (cdf (P.map Y) : ℝ → ℝ) = F ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y_n n ω) atTop (𝓝 (Y ω)) :=
  IsCdf.exists_ae_tendsto_of_forall_continuousAt_tendsto hFn hF hlim

/-- **Skorokhod's representation theorem for random vectors via joint distribution functions.** If
almost-everywhere measurable random vectors `X_n n : Ω n → EuclideanSpace ℝ (Fin d)` and
`X : Ω₀ → EuclideanSpace ℝ (Fin d)` on probability spaces satisfy pointwise convergence of their
multivariate cumulative distribution functions `multivariateCdf ((P n).map (X_n n)) x →
multivariateCdf (P₀.map X) x` at every continuity point `x` of `multivariateCdf (P₀.map X)`, then
there exist a probability space `(Ω', mΩ', P')` and measurable random vectors
`Y_n : ℕ → Ω' → EuclideanSpace ℝ (Fin d)` and `Y : Ω' → EuclideanSpace ℝ (Fin d)` identically
distributed with `X_n n` and `X` (and having matching `multivariateCdf`) such that `Y_n n ω → Y ω`
almost surely. -/
theorem skorokhod_representation_multivariateCdf {d : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X_n : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin d)}
    {X : Ω₀ → EuclideanSpace ℝ (Fin d)} (hXn : ∀ n, AEMeasurable (X_n n) (P n))
    (hX : AEMeasurable X P₀)
    (hlim : ∀ x, ContinuousAt (multivariateCdf (P₀.map X)) x →
      Tendsto (fun n ↦ multivariateCdf ((P n).map (X_n n)) x) atTop
        (𝓝 (multivariateCdf (P₀.map X) x))) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (Y_n : ℕ → Ω' → EuclideanSpace ℝ (Fin d)) (Y : Ω' → EuclideanSpace ℝ (Fin d)),
      (∀ n, Measurable (Y_n n)) ∧ Measurable Y ∧
      (∀ n, IdentDistrib (Y_n n) (X_n n) P' (P n)) ∧
      IdentDistrib Y X P' P₀ ∧
      (∀ n, multivariateCdf (P'.map (Y_n n)) = multivariateCdf ((P n).map (X_n n))) ∧
      multivariateCdf (P'.map Y) = multivariateCdf (P₀.map X) ∧
      ∀ᵐ ω ∂P', Tendsto (fun n ↦ Y_n n ω) atTop (𝓝 (Y ω)) := by
  have htdist : TendstoInDistribution X_n atTop X P P₀ :=
    (MeasureTheory.tendstoInDistribution_iff_forall_continuousAt_tendsto_multivariateCdf
      hXn hX).2 hlim
  obtain ⟨Ω', mΩ', P', hP', Y_n, Y, hYn_meas, hY_meas, hYn_id, hY_id, hae⟩ :=
    htdist.exists_identDistrib_ae_tendsto
  exact ⟨Ω', mΩ', P', hP', Y_n, Y, hYn_meas, hY_meas, hYn_id, hY_id,
    fun n ↦ congrArg multivariateCdf (hYn_id n).map_eq,
    congrArg multivariateCdf hY_id.map_eq, hae⟩

/-- **Skorokhod's representation theorem for convergence in distribution on Polish spaces.** If a
sequence of random elements `X_n n : Ω n → E` taking values in a Polish Borel space `E` converges
in distribution to `X : Ω₀ → E`, then there exist a probability space `(Ω', mΩ', P')` and
measurable random elements `Y_n : ℕ → Ω' → E` and `Y : Ω' → E` identically distributed with `X_n n`
and `X` such that `Y_n n ω → Y ω` almost surely. -/
theorem skorokhod_representation_tendstoInDistribution
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X_n : (n : ℕ) → Ω n → E} {X : Ω₀ → E}
    (h : TendstoInDistribution X_n atTop X P P₀) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (Y_n : ℕ → Ω' → E) (Y : Ω' → E),
      (∀ n, Measurable (Y_n n)) ∧ Measurable Y ∧
      (∀ n, IdentDistrib (Y_n n) (X_n n) P' (P n)) ∧
      IdentDistrib Y X P' P₀ ∧
      ∀ᵐ ω ∂P', Tendsto (fun n ↦ Y_n n ω) atTop (𝓝 (Y ω)) :=
  h.exists_identDistrib_ae_tendsto

/-! ### Monotone Convergence Theorem -/

/-- **Monotone convergence theorem in `[0, ∞]` (almost-everywhere form).** If `X_n : ℕ → Ω → ℝ` is
a sequence of almost-everywhere measurable functions on a measure space `(Ω, P)` that are
almost-everywhere nonnegative, almost-everywhere nondecreasing in `n`, and converge almost
everywhere to `X : Ω → ℝ`, then `∫⁻ ω, ENNReal.ofReal (X_n n ω) ∂P` converges to
`∫⁻ ω, ENNReal.ofReal (X ω) ∂P` in `ℝ≥0∞`. -/
theorem monotone_convergence_lintegral_ofReal_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_n : ℕ → Ω → ℝ} {X : Ω → ℝ} (hmeas : ∀ n, AEMeasurable (X_n n) P)
    (hnonneg : ∀ n, ∀ᵐ ω ∂P, 0 ≤ X_n n ω)
    (hmono : ∀ᵐ ω ∂P, Monotone (fun n ↦ X_n n ω))
    (htendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X_n n ω) atTop (𝓝 (X ω))) :
    Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (X_n n ω) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (X ω) ∂P)) := by
  have hmono_enn : ∀ᵐ ω ∂P, Monotone (fun n ↦ ENNReal.ofReal (X_n n ω)) :=
    hmono.mono fun _ hω _ _ hij ↦ ENNReal.ofReal_le_ofReal (hω hij)
  have hsup_eq : (fun ω ↦ ⨆ n, ENNReal.ofReal (X_n n ω)) =ᵐ[P] fun ω ↦ ENNReal.ofReal (X ω) := by
    filter_upwards [ae_all_iff.2 hnonneg, hmono, htendsto] with ω h0 hm ht
    have hX0 : 0 ≤ X ω := ge_of_tendsto' ht h0
    let u : ℕ → ℝ≥0 := fun n ↦ ⟨X_n n ω, h0 n⟩
    let u₀ : ℝ≥0 := ⟨X ω, hX0⟩
    have hu_mono : Monotone (fun n ↦ (u n : ℝ≥0∞)) :=
      fun _ _ hij ↦ ENNReal.coe_le_coe.2 (hm hij)
    have hu_tend : Tendsto (fun n ↦ (u n : ℝ≥0∞)) atTop (𝓝 (u₀ : ℝ≥0∞)) :=
      ENNReal.tendsto_coe.2 (NNReal.tendsto_coe.1 ht)
    have h_eq_n (n : ℕ) : ENNReal.ofReal (X_n n ω) = (u n : ℝ≥0∞) :=
      ENNReal.ofReal_eq_coe_nnreal (h0 n)
    simp_rw [h_eq_n, ENNReal.ofReal_eq_coe_nnreal hX0]
    exact tendsto_nhds_unique (tendsto_atTop_iSup hu_mono) hu_tend
  have hint_mono : Monotone (fun n ↦ ∫⁻ ω, ENNReal.ofReal (X_n n ω) ∂P) := fun i j hij ↦
    lintegral_mono_ae (hmono_enn.mono fun _ hω ↦ hω hij)
  rw [← lintegral_congr_ae hsup_eq,
    lintegral_iSup' (fun n ↦ (hmeas n).ennreal_ofReal) hmono_enn]
  exact tendsto_atTop_iSup hint_mono

/-- **Monotone convergence theorem in `[0, ∞]`.** If `X_n : ℕ → Ω → ℝ` is a sequence of
almost-everywhere measurable, nonnegative, pointwise nondecreasing functions converging pointwise
to `X : Ω → ℝ` on a measure space `(Ω, P)`, then `∫⁻ ω, ENNReal.ofReal (X_n n ω) ∂P` converges to
`∫⁻ ω, ENNReal.ofReal (X ω) ∂P` in `ℝ≥0∞`. -/
theorem monotone_convergence_lintegral_ofReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_n : ℕ → Ω → ℝ} {X : Ω → ℝ} (hmeas : ∀ n, AEMeasurable (X_n n) P)
    (hnonneg : ∀ n ω, 0 ≤ X_n n ω) (hmono : ∀ ω, Monotone (fun n ↦ X_n n ω))
    (htendsto : ∀ ω, Tendsto (fun n ↦ X_n n ω) atTop (𝓝 (X ω))) :
    Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (X_n n ω) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (X ω) ∂P)) :=
  monotone_convergence_lintegral_ofReal_ae hmeas (fun n ↦ Eventually.of_forall (hnonneg n))
    (Eventually.of_forall hmono) (Eventually.of_forall htendsto)

/-- **Monotone convergence theorem for Bochner expectations.** If `X_n : ℕ → Ω → ℝ` is a sequence
of almost-everywhere measurable, nonnegative, pointwise nondecreasing functions converging
pointwise to an integrable function `X : Ω → ℝ` on a measure space `(Ω, P)`, then each `X_n n` is
integrable and `∫ ω, X_n n ω ∂P` converges to `∫ ω, X ω ∂P`. -/
theorem monotone_convergence_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_n : ℕ → Ω → ℝ} {X : Ω → ℝ} (hmeas : ∀ n, AEMeasurable (X_n n) P)
    (hnonneg : ∀ n ω, 0 ≤ X_n n ω) (hmono : ∀ ω, Monotone (fun n ↦ X_n n ω))
    (htendsto : ∀ ω, Tendsto (fun n ↦ X_n n ω) atTop (𝓝 (X ω)))
    (hint : Integrable X P) :
    (∀ n, Integrable (X_n n) P) ∧
      Tendsto (fun n ↦ ∫ ω, X_n n ω ∂P) atTop (𝓝 (∫ ω, X ω ∂P)) := by
  have hdom (n : ℕ) (ω : Ω) : ‖X_n n ω‖ ≤ ‖X ω‖ := by
    have hle : X_n n ω ≤ X ω :=
      ge_of_tendsto (htendsto ω) (eventually_atTop.2 ⟨n, fun _ hk ↦ hmono ω hk⟩)
    rw [Real.norm_of_nonneg (hnonneg n ω), Real.norm_eq_abs]
    exact hle.trans (le_abs_self (X ω))
  refine ⟨fun n ↦ hint.norm.mono' (hmeas n).aestronglyMeasurable (Eventually.of_forall (hdom n)),
    tendsto_integral_of_dominated_convergence (fun ω ↦ ‖X ω‖)
      (fun n ↦ (hmeas n).aestronglyMeasurable) hint.norm
      (fun n ↦ Eventually.of_forall (hdom n)) (Eventually.of_forall htendsto)⟩

/-- **Unbounded monotone convergence witness on `(0, 1)`.** With `P = volume.restrict (Ioo 0 1)`,
the truncated reciprocal sequence `X_n n ω = min ω⁻¹ n` on `(0, 1)` (and `0` outside) consists of
measurable nonnegative functions with finite expectations increasing pointwise to `X ω = ω⁻¹` on
`(0, 1)` (and `0` outside), whose `[0, ∞]` expectation equals `⊤` and is the limit of the finite
expectations `∫⁻ ω, ENNReal.ofReal (X_n n ω) ∂P`. -/
theorem monotone_convergence_unbounded_witness :
    let P : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
    let X_n : ℕ → ℝ → ℝ :=
      fun n ω ↦ if ω ∈ Ioo (0 : ℝ) 1 then min ω⁻¹ (n : ℝ) else 0
    let X : ℝ → ℝ := fun ω ↦ if ω ∈ Ioo (0 : ℝ) 1 then ω⁻¹ else 0
    (∀ n, Measurable (X_n n)) ∧
    (∀ n ω, 0 ≤ X_n n ω) ∧
    (∀ ω, Monotone (fun n ↦ X_n n ω)) ∧
    (∀ ω, Tendsto (fun n ↦ X_n n ω) atTop (𝓝 (X ω))) ∧
    (∀ n, ∫⁻ ω, ENNReal.ofReal (X_n n ω) ∂P < ⊤) ∧
    ∫⁻ ω, ENNReal.ofReal (X ω) ∂P = ⊤ ∧
    Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (X_n n ω) ∂P) atTop (𝓝 ⊤) := by
  intro P X_n X
  have hP : IsProbabilityMeasure P := ⟨by simp [P]⟩
  have hmeas (n : ℕ) : Measurable (X_n n) :=
    Measurable.ite measurableSet_Ioo (measurable_id.inv.min measurable_const) measurable_const
  have hnonneg (n : ℕ) (ω : ℝ) : 0 ≤ X_n n ω := by
    dsimp only [X_n]
    split_ifs with hω
    · exact le_min (inv_nonneg.2 hω.1.le) (Nat.cast_nonneg n)
    · exact le_rfl
  have hmono (ω : ℝ) : Monotone (fun n ↦ X_n n ω) := fun i j hij ↦ by
    dsimp only [X_n]
    split_ifs
    · exact min_le_min_left ω⁻¹ (Nat.cast_le.2 hij)
    · exact le_rfl
  have htendsto (ω : ℝ) : Tendsto (fun n ↦ X_n n ω) atTop (𝓝 (X ω)) := by
    dsimp only [X_n, X]
    split_ifs with hω
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈ω⁻¹⌉₊] with n hn
      exact (min_eq_left ((Nat.le_ceil ω⁻¹).trans (Nat.cast_le.2 hn))).symm
    · exact tendsto_const_nhds
  have hfin (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (X_n n ω) ∂P < ⊤ := by
    have hle : ∫⁻ ω, ENNReal.ofReal (X_n n ω) ∂P ≤ ∫⁻ _, ENNReal.ofReal (n : ℝ) ∂P := by
      refine lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_
      dsimp only [X_n]
      split_ifs
      · exact min_le_right ω⁻¹ (n : ℝ)
      · exact Nat.cast_nonneg n
    refine hle.trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P univ)
  have htop : ∫⁻ ω, ENNReal.ofReal (X ω) ∂P = ⊤ := by
    let J : ℕ → Set ℝ := fun j ↦ Ioo ((1 / 2 : ℝ) ^ (j + 1)) ((1 / 2 : ℝ) ^ j)
    have hJ_sub (j : ℕ) : J j ⊆ Ioo (0 : ℝ) 1 := fun ω hω ↦
      ⟨lt_trans (by positivity) hω.1,
        hω.2.trans_le (pow_le_one₀ (by positivity) (by norm_num))⟩
    have hJ_disj : Pairwise (Disjoint on J) := by
      intro i j hij
      rw [onFun, Set.disjoint_left]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · intro ω hωi hωj
        have hpow : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ (i + 1) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_of_lt hlt)
        exact (hωj.2.trans_le hpow).not_gt hωi.1
      · intro ω hωi hωj
        have hpow : (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ (j + 1) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_of_lt hgt)
        exact (hωi.2.trans_le hpow).not_gt hωj.1
    have hX_meas : Measurable X :=
      Measurable.ite measurableSet_Ioo measurable_id.inv measurable_const
    have hJ_lb (j : ℕ) : ENNReal.ofReal (1 / 2 : ℝ) ≤ ∫⁻ ω in J j, ENNReal.ofReal (X ω) ∂P := by
      have hpoint : ∀ ω ∈ J j, ENNReal.ofReal ((2 : ℝ) ^ j) ≤ ENNReal.ofReal (X ω) := by
        intro ω hω
        have hω_pos : 0 < ω := lt_trans (by positivity) hω.1
        have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
        have h_inv : (2 : ℝ) ^ j ≤ ω⁻¹ := by
          rw [le_inv_comm₀ h2j_pos hω_pos]
          simpa only [one_div, inv_pow] using hω.2.le
        have hX_eq : X ω = ω⁻¹ := by simp only [X, hJ_sub j hω, ↓reduceIte]
        rw [hX_eq]
        exact ENNReal.ofReal_le_ofReal h_inv
      have hmeas_J : P (J j) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) := by
        rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 (hJ_sub j), Real.volume_Ioo]
        congr 1
        ring
      have hprod : ENNReal.ofReal (1 / 2 : ℝ) =
          ENNReal.ofReal ((2 : ℝ) ^ j) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        calc (1 / 2 : ℝ) = ((2 : ℝ) * (1 / 2 : ℝ)) ^ j * (1 / 2 : ℝ) := by norm_num
          _ = (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j + 1) := by rw [mul_pow, pow_succ, mul_assoc]
      calc ENNReal.ofReal (1 / 2 : ℝ)
          = ENNReal.ofReal ((2 : ℝ) ^ j) * P (J j) := by rw [hmeas_J, hprod]
        _ = ∫⁻ _ in J j, ENNReal.ofReal ((2 : ℝ) ^ j) ∂P := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ ω in J j, ENNReal.ofReal (X ω) ∂P :=
            setLIntegral_mono_ae hX_meas.ennreal_ofReal.aemeasurable
              (Eventually.of_forall hpoint)
    have hK_le (K : ℕ) :
        (K : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) ≤ ∫⁻ ω, ENNReal.ofReal (X ω) ∂P := by
      calc (K : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ)
          = ∑ _j ∈ Finset.range K, ENNReal.ofReal (1 / 2 : ℝ) := by simp
        _ ≤ ∑ j ∈ Finset.range K, ∫⁻ ω in J j, ENNReal.ofReal (X ω) ∂P :=
            Finset.sum_le_sum fun j _ ↦ hJ_lb j
        _ = ∫⁻ ω in ⋃ j ∈ Finset.range K, J j, ENNReal.ofReal (X ω) ∂P :=
            (lintegral_biUnion_finset (hJ_disj.set_pairwise _)
              (fun _ _ ↦ measurableSet_Ioo) _).symm
        _ ≤ ∫⁻ ω, ENNReal.ofReal (X ω) ∂P := setLIntegral_le_lintegral _ _
    have hhalf_ne_zero : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := by simp
    have hsup : ⨆ K : ℕ, (K : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) = ⊤ := by
      rw [← ENNReal.iSup_mul, ENNReal.iSup_natCast, ENNReal.top_mul hhalf_ne_zero]
    exact top_unique (hsup ▸ iSup_le hK_le)
  refine ⟨hmeas, hnonneg, hmono, htendsto, hfin, htop, ?_⟩
  rw [← htop]
  exact monotone_convergence_lintegral_ofReal (fun n ↦ (hmeas n).aemeasurable) hnonneg hmono
    htendsto

/-! ### Bounded Convergence Theorem -/

/-- Uniform almost-everywhere boundedness of a sequence of almost-everywhere measurable functions
`Z_n : ℕ → Ω → ℝ` on a finite measure space `(Ω, P)` together with almost-everywhere convergence
`Z_n n ω → Z ω` implies integrability of every `Z_n n` and of the limit `Z`. -/
theorem integrable_of_bounded_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z_n : ℕ → Ω → ℝ} {Z : Ω → ℝ} {M : ℝ}
    (hmeas : ∀ n, AEMeasurable (Z_n n) P)
    (hbound : ∀ n, ∀ᵐ ω ∂P, |Z_n n ω| ≤ M)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z_n n ω) atTop (𝓝 (Z ω))) :
    (∀ n, Integrable (Z_n n) P) ∧ Integrable Z P := by
  let B : ℝ := max M 0
  have hB_int : Integrable (fun _ : Ω ↦ B) P := integrable_const B
  have hZn_int (n : ℕ) : Integrable (Z_n n) P := by
    refine hB_int.mono' (hmeas n).aestronglyMeasurable ?_
    filter_upwards [hbound n] with ω hω
    exact (Real.norm_eq_abs _).trans_le (hω.trans (le_max_left M 0))
  have hZ_meas : AEStronglyMeasurable Z P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hmeas n).aestronglyMeasurable) hae
  have hZ_int : Integrable Z P := by
    refine hB_int.mono' hZ_meas ?_
    filter_upwards [ae_all_iff.2 hbound, hae] with ω hω_bd hω_tend
    have habs_le : |Z ω| ≤ M :=
      le_of_tendsto' ((continuous_abs.tendsto (Z ω)).comp hω_tend) hω_bd
    exact (Real.norm_eq_abs _).trans_le (habs_le.trans (le_max_left M 0))
  exact ⟨hZn_int, hZ_int⟩

/-- **Bounded convergence theorem (almost-everywhere bound).** If `Z_n : ℕ → Ω → ℝ` is a sequence
of almost-everywhere measurable functions on a finite measure space `(Ω, P)` satisfying
`|Z_n n ω| ≤ M` almost everywhere for every `n` and converging almost everywhere to `Z : Ω → ℝ`,
then `∫ ω, Z_n n ω ∂P` converges to `∫ ω, Z ω ∂P`. -/
theorem bounded_convergence_integral_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z_n : ℕ → Ω → ℝ} {Z : Ω → ℝ} {M : ℝ}
    (hmeas : ∀ n, AEMeasurable (Z_n n) P)
    (hbound : ∀ n, ∀ᵐ ω ∂P, |Z_n n ω| ≤ M)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z_n n ω) atTop (𝓝 (Z ω))) :
    Tendsto (fun n ↦ ∫ ω, Z_n n ω ∂P) atTop (𝓝 (∫ ω, Z ω ∂P)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun n ↦ (hmeas n).aestronglyMeasurable) (integrable_const M)
    (fun n ↦ (hbound n).mono fun _ hω ↦ (Real.norm_eq_abs _).trans_le hω) hae

/-- **Bounded convergence theorem.** If `Z_n : ℕ → Ω → ℝ` is a sequence of almost-everywhere
measurable functions on a finite measure space `(Ω, P)` uniformly bounded by `|Z_n n ω| ≤ M` and
converging almost everywhere to `Z : Ω → ℝ`, then `∫ ω, Z_n n ω ∂P` converges to
`∫ ω, Z ω ∂P`. -/
theorem bounded_convergence_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z_n : ℕ → Ω → ℝ} {Z : Ω → ℝ} {M : ℝ}
    (hmeas : ∀ n, AEMeasurable (Z_n n) P)
    (hbound : ∀ n ω, |Z_n n ω| ≤ M)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z_n n ω) atTop (𝓝 (Z ω))) :
    Tendsto (fun n ↦ ∫ ω, Z_n n ω ∂P) atTop (𝓝 (∫ ω, Z ω ∂P)) :=
  bounded_convergence_integral_ae hmeas (fun n ↦ Eventually.of_forall (hbound n)) hae

end Papers.arxiv_2609_09689
