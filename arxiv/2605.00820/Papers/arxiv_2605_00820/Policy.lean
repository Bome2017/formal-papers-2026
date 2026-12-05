module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinpai Zhao, Nishant Panda, Yen Ting Lin,
   Eirik Valseth, Diane Oyen, Clint Dawson, "HyCOP: Hybrid Composition Operators for
   Interpretable Learning of PDEs", arXiv:2605.00820 (v1), https://arxiv.org/abs/2605.00820.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.BergeMaximum
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import PaperLib.Topology.Semicontinuity.BergeMaximum
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2605_00820.Defs

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Optimal Splitting Policy Existence and Neural Approximation (`arXiv:2605.00820v1`)

Formalizes Theorem `thm:optimal_policy` (Parts 1–3) of Zhao–Panda–Lin–Valseth–Oyen–Dawson,
*HyCOP: Hybrid Composition Operators for Interpretable Learning of PDEs* (`arXiv:2605.00820v1`):

- **Compact bounded policy space and continuous relaxation (`main.tex:2143`)**:
  `BoundedSplitStrategySet`, `strategyRelaxSet`, `isCompact_strategyRelaxSet`, and discrete
  decoding `decodeStrategy` inverting `strategyRelaxEmbed` on `strategyRelaxSet` and preserving
  `ℓ²`-proximity on a `(1 / 2)`-neighborhood.
- **Part 1 (Loss continuity and expected risk attainment)**: `continuousOn_evalHycop_relax`,
  `continuousOn_relaxLoss`, `continuousOn_expectedRisk_relax`, and
  `thm_optimal_policy_attainment`.
- **Part 2 (Berge sublevel UHC and Borel measurable `ε`-optimal selection)**:
  `marginalOptimalLoss`, `epsOptimalSet`, `upperHemicontinuousOn_epsOptimalSet`, and
  `exists_measurable_epsOptimal_policy` via
  `PaperLib.MeasureTheory.Constructions.BergeMaximum`.
- **Part 3 (Vector sigmoid universal approximation and neural policy)**:
  `exists_singleHiddenLayerVec_sigmoid_approx_compact` (stacking scalar `ANN.singleHiddenLayer`
  approximators into a depth-2 `NeuralNetwork.ANN`) and `thm_optimal_policy_neural_of_continuous`
  under an explicit continuous `ε`-optimal selector (`main.tex:2156`).

## Source correspondence

- `main.tex`: `thm:optimal_policy` (`810–814`), Part 1 (`2135–2140`),
  Part 2 (`2142–2156`), Part 3 (`2159–2165`), `def:strategy` (`1902–1912`).

## Formalization notes

See `README.md#formalization-notes` and `Errata.lean`: continuous `ε`-optimal selectors
cannot in general be obtained unconditionally from Berge's upper hemicontinuity via Michael's
theorem because sublevel sets need not be convex; `thm_optimal_policy_neural_of_continuous`
makes the continuous selector explicit as stated in `main.tex:2156`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_00820

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators

/-! ### 1. Compact Bounded Policy Space and Relaxation Decoding -/

section BoundedPolicySpace

/-- Subset of `SplitStrategy n Kmax` whose step durations lie in `[τ_min, τ_max]`. -/
def BoundedSplitStrategySet (n Kmax : ℕ) (τ_min τ_max : ℝ) : Set (SplitStrategy n Kmax) :=
  {θ | ∀ r : Fin θ.len, θ.taus r ∈ Set.Icc τ_min τ_max}

lemma mem_boundedSplitStrategySet_iff {n Kmax : ℕ} {τ_min τ_max : ℝ}
    {θ : SplitStrategy n Kmax} :
    θ ∈ BoundedSplitStrategySet n Kmax τ_min τ_max ↔
      ∀ r : Fin θ.len, θ.taus r ∈ Set.Icc τ_min τ_max :=
  Iff.rfl

/-- Embedded compact policy space `ι(Θbar) ⊆ ℝ^{1 + Kmax * n + Kmax}` in Euclidean space. -/
def strategyRelaxSet (n Kmax : ℕ) (τ_min τ_max : ℝ) :
    Set (EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax))) :=
  strategyRelaxEmbed n Kmax '' BoundedSplitStrategySet n Kmax τ_min τ_max

lemma mem_strategyRelaxSet_iff {n Kmax : ℕ} {τ_min τ_max : ℝ}
    {z : EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax))} :
    z ∈ strategyRelaxSet n Kmax τ_min τ_max ↔
      ∃ θ ∈ BoundedSplitStrategySet n Kmax τ_min τ_max, strategyRelaxEmbed n Kmax θ = z :=
  Iff.rfl

lemma nonempty_boundedSplitStrategySet (n Kmax : ℕ) (τ_min τ_max : ℝ) :
    (BoundedSplitStrategySet n Kmax τ_min τ_max).Nonempty :=
  ⟨⟨0, Nat.zero_le Kmax, Fin.elim0, Fin.elim0, fun r ↦ r.elim0⟩, fun r ↦ r.elim0⟩

lemma nonempty_strategyRelaxSet (n Kmax : ℕ) (τ_min τ_max : ℝ) :
    (strategyRelaxSet n Kmax τ_min τ_max).Nonempty :=
  (nonempty_boundedSplitStrategySet n Kmax τ_min τ_max).image _

lemma nonempty_boundedSplitStrategySet_pos {n Kmax : ℕ} (hn : 0 < n) (hK : 0 < Kmax)
    {τ_min τ_max : ℝ} (hτ_min : 0 < τ_min) (hτ_le : τ_min ≤ τ_max) :
    ∃ θ ∈ BoundedSplitStrategySet n Kmax τ_min τ_max, 0 < θ.len := by
  refine ⟨⟨1, hK, fun _ ↦ ⟨0, hn⟩, fun _ ↦ τ_min, fun _ ↦ hτ_min⟩, ?_, Nat.one_pos⟩
  intro _
  exact ⟨le_rfl, hτ_le⟩

private def relaxFiberMap (n Kmax : ℕ) (k : Fin (Kmax + 1)) (op : Fin k.1 → Fin n)
    (τ : Fin k.1 → ℝ) : EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax)) :=
  WithLp.toLp 2 fun idx ↦
    if idx.1 = 0 then (k.1 : ℝ)
    else if idx.1 - 1 < Kmax * n then
      let j := (idx.1 - 1) / n
      let l := (idx.1 - 1) % n
      if hj : j < k.1 then
        if (op ⟨j, hj⟩).1 = l then 1 else 0
      else 0
    else
      let j := idx.1 - 1 - Kmax * n
      if hj : j < k.1 then τ ⟨j, hj⟩ else 0

private lemma continuous_relaxFiberMap (n Kmax : ℕ) (k : Fin (Kmax + 1)) (op : Fin k.1 → Fin n) :
    Continuous (relaxFiberMap n Kmax k op) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ ?_)
  dsimp only
  by_cases h0 : idx.1 = 0
  · simp only [h0, ↓reduceIte]
    exact continuous_const
  · by_cases hlt : idx.1 - 1 < Kmax * n
    · simp only [h0, ↓reduceIte, hlt]
      by_cases hj : (idx.1 - 1) / n < k.1 <;> simp only [hj, ↓reduceDIte]
      · split_ifs <;> exact continuous_const
      · exact continuous_const
    · simp only [h0, ↓reduceIte, hlt]
      by_cases hj : idx.1 - 1 - Kmax * n < k.1 <;> simp only [hj, ↓reduceDIte]
      · exact continuous_apply (⟨idx.1 - 1 - Kmax * n, hj⟩ : Fin k.1)
      · exact continuous_const

/-- Compactness of the relaxed bounded policy space `ι(Θbar)` (`main.tex:2143`). -/
theorem isCompact_strategyRelaxSet (n Kmax : ℕ) {τ_min τ_max : ℝ} (hτ_min : 0 < τ_min) :
    IsCompact (strategyRelaxSet n Kmax τ_min τ_max) := by
  have hunion :
      strategyRelaxSet n Kmax τ_min τ_max =
        ⋃ k : Fin (Kmax + 1), ⋃ op : Fin k.1 → Fin n,
          relaxFiberMap n Kmax k op '' (Set.univ.pi fun _ ↦ Set.Icc τ_min τ_max) := by
    ext z
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      refine Set.mem_iUnion.2 ⟨⟨θ.len, Nat.lt_succ_of_le θ.len_le⟩, Set.mem_iUnion.2 ⟨θ.opSeq,
        θ.taus, fun r _ ↦ hθ r, ?_⟩⟩
      ext idx
      rfl
    · simp only [Set.mem_iUnion, Set.mem_image, Set.mem_pi, Set.mem_univ, true_imp_iff]
      rintro ⟨k, op, τ, hτ, rfl⟩
      let θ : SplitStrategy n Kmax :=
        ⟨k.1, Nat.lt_succ_iff.1 k.2, op, τ, fun r ↦ hτ_min.trans_le (hτ r).1⟩
      exact ⟨θ, fun r ↦ hτ r, rfl⟩
  rw [hunion]
  refine isCompact_iUnion fun k ↦ isCompact_iUnion fun op ↦ ?_
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (continuous_relaxFiberMap n Kmax k op)

private lemma relax_idx_op_lt (r Kmax : ℕ) (hr : r < Kmax) {l n : ℕ} (hl : l < n) :
    1 + r * n + l < 1 + Kmax * n + Kmax := by
  have h1 : r * n + l < Kmax * n := by
    have : r * n + l < (r + 1) * n := by nlinarith
    exact this.trans_le (Nat.mul_le_mul_right n hr)
  omega

private lemma relax_idx_tau_lt (r Kmax : ℕ) (hr : r < Kmax) (n : ℕ) :
    1 + Kmax * n + r < 1 + Kmax * n + Kmax := by
  omega

/-- Decode a continuous relaxation vector `y ∈ ℝ^{1 + Kmax * n + Kmax}` back into a discrete
`SplitStrategy n Kmax` bounded in `[τ_min, τ_max]` via rounding `k`, `argmax` over operator logits,
and interval clamping of durations (`def:strategy`, `main.tex:1911`). -/
def decodeStrategy (n Kmax : ℕ) (τ_min τ_max : ℝ) (hn : 0 < n) (hτ_min : 0 < τ_min)
    (y : EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax))) :
    SplitStrategy n Kmax where
  len := min Kmax (Int.toNat (round (y ⟨0, by omega⟩)))
  len_le := min_le_left _ _
  opSeq r :=
    Classical.choose <|
      Finset.exists_max_image (Finset.univ : Finset (Fin n))
        (fun l : Fin n ↦
          y ⟨1 + r.1 * n + l.1, by
            have hr : r.1 < Kmax := lt_of_lt_of_le r.2 (min_le_left _ _)
            have h1 : r.1 * n + l.1 < (r.1 + 1) * n := by nlinarith [l.2]
            have h2 : (r.1 + 1) * n ≤ Kmax * n := Nat.mul_le_mul_right n hr
            omega⟩)
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  taus r :=
    max τ_min (min τ_max
      (y ⟨1 + Kmax * n + r.1, by have := lt_of_lt_of_le r.2 (min_le_left _ _); omega⟩))
  taus_pos r := lt_of_lt_of_le hτ_min (le_max_left _ _)

lemma decodeStrategy_len (n Kmax : ℕ) (τ_min τ_max : ℝ) (hn : 0 < n) (hτ_min : 0 < τ_min)
    (y : EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax))) :
    (decodeStrategy n Kmax τ_min τ_max hn hτ_min y).len =
      min Kmax (Int.toNat (round (y ⟨0, by omega⟩))) :=
  rfl

lemma decodeStrategy_opSeq (n Kmax : ℕ) (τ_min τ_max : ℝ) (hn : 0 < n) (hτ_min : 0 < τ_min)
    (y : EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax)))
    (r : Fin (decodeStrategy n Kmax τ_min τ_max hn hτ_min y).len) :
    (decodeStrategy n Kmax τ_min τ_max hn hτ_min y).opSeq r =
      Classical.choose
        (Finset.exists_max_image (Finset.univ : Finset (Fin n))
          (fun l : Fin n ↦
            y ⟨1 + r.1 * n + l.1, by
              have hr : r.1 < Kmax := lt_of_lt_of_le r.2 (min_le_left _ _)
              have h1 : r.1 * n + l.1 < (r.1 + 1) * n := by nlinarith [l.2]
              have h2 : (r.1 + 1) * n ≤ Kmax * n := Nat.mul_le_mul_right n hr
              omega⟩)
          ⟨⟨0, hn⟩, Finset.mem_univ _⟩) :=
  rfl

lemma decodeStrategy_taus (n Kmax : ℕ) (τ_min τ_max : ℝ) (hn : 0 < n) (hτ_min : 0 < τ_min)
    (y : EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax)))
    (r : Fin (decodeStrategy n Kmax τ_min τ_max hn hτ_min y).len) :
    (decodeStrategy n Kmax τ_min τ_max hn hτ_min y).taus r =
      max τ_min (min τ_max
        (y ⟨1 + Kmax * n + r.1, by have := lt_of_lt_of_le r.2 (min_le_left _ _); omega⟩)) :=
  rfl

lemma decodeStrategy_mem_boundedSplitStrategySet (n Kmax : ℕ) (τ_min τ_max : ℝ) (hn : 0 < n)
    (hτ_min : 0 < τ_min) (hτ_le : τ_min ≤ τ_max)
    (y : EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax))) :
    decodeStrategy n Kmax τ_min τ_max hn hτ_min y ∈
      BoundedSplitStrategySet n Kmax τ_min τ_max := by
  intro r
  exact ⟨le_max_left _ _, max_le hτ_le (min_le_left _ _)⟩

lemma decodeStrategy_near {n Kmax : ℕ} {τ_min τ_max : ℝ} (hn : 0 < n) (hτ_min : 0 < τ_min)
    {θ : SplitStrategy n Kmax}
    (hθ : θ ∈ BoundedSplitStrategySet n Kmax τ_min τ_max)
    {y : EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax))}
    (hdist : dist y (strategyRelaxEmbed n Kmax θ) < 1 / 2) :
    (decodeStrategy n Kmax τ_min τ_max hn hτ_min y).len = θ.len ∧
    (∀ (r : ℕ) (hr_dec : r < (decodeStrategy n Kmax τ_min τ_max hn hτ_min y).len)
        (hr_θ : r < θ.len),
      (decodeStrategy n Kmax τ_min τ_max hn hτ_min y).opSeq ⟨r, hr_dec⟩ =
        θ.opSeq ⟨r, hr_θ⟩) ∧
    (∀ (r : ℕ) (hr_dec : r < (decodeStrategy n Kmax τ_min τ_max hn hτ_min y).len)
        (hr_θ : r < θ.len),
      |(decodeStrategy n Kmax τ_min τ_max hn hτ_min y).taus ⟨r, hr_dec⟩ -
          θ.taus ⟨r, hr_θ⟩| ≤
        dist y (strategyRelaxEmbed n Kmax θ)) ∧
    dist (strategyRelaxEmbed n Kmax (decodeStrategy n Kmax τ_min τ_max hn hτ_min y))
      (strategyRelaxEmbed n Kmax θ) ≤ dist y (strategyRelaxEmbed n Kmax θ) := by
  have hcoord : ∀ idx : Fin (1 + Kmax * n + Kmax),
      |y idx - strategyRelaxEmbed n Kmax θ idx| ≤ dist y (strategyRelaxEmbed n Kmax θ) := by
    intro idx
    rw [dist_eq_norm]
    simpa [Real.norm_eq_abs, PiLp.sub_apply] using
      PiLp.norm_apply_le (y - strategyRelaxEmbed n Kmax θ) idx
  have hround0 : round (y ⟨0, by omega⟩) = (θ.len : ℤ) := by
    have h0 := hcoord ⟨0, by omega⟩
    rw [strategyRelaxEmbed_zero] at h0
    have hlt : |y ⟨0, by omega⟩ - ((θ.len : ℤ) : ℝ)| < 1 / 2 := h0.trans_lt hdist
    exact round_eq_iff.2 ⟨by linarith [(abs_lt.1 hlt).1], by linarith [(abs_lt.1 hlt).2]⟩
  have hlen_eq : (decodeStrategy n Kmax τ_min τ_max hn hτ_min y).len = θ.len := by
    rw [decodeStrategy_len, hround0, Int.toNat_natCast, min_eq_right θ.len_le]
  have hop_eq : ∀ (r : ℕ)
      (hr_dec : r < (decodeStrategy n Kmax τ_min τ_max hn hτ_min y).len)
      (hr_θ : r < θ.len),
      (decodeStrategy n Kmax τ_min τ_max hn hτ_min y).opSeq ⟨r, hr_dec⟩ =
        θ.opSeq ⟨r, hr_θ⟩ := by
    intro r hr_dec hr_θ
    let dec := decodeStrategy n Kmax τ_min τ_max hn hτ_min y
    let lmax := dec.opSeq ⟨r, hr_dec⟩
    have hspec := Classical.choose_spec <|
      Finset.exists_max_image (Finset.univ : Finset (Fin n))
        (fun l : Fin n ↦
          y ⟨1 + r * n + l.1, relax_idx_op_lt r Kmax (hr_θ.trans_le θ.len_le) l.2⟩)
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hge :
        y ⟨1 + r * n + (θ.opSeq ⟨r, hr_θ⟩).1,
            relax_idx_op_lt r Kmax (hr_θ.trans_le θ.len_le) (θ.opSeq ⟨r, hr_θ⟩).2⟩ ≤
          y ⟨1 + r * n + lmax.1,
            relax_idx_op_lt r Kmax (hr_θ.trans_le θ.len_le) lmax.2⟩ :=
      hspec.2 (θ.opSeq ⟨r, hr_θ⟩) (Finset.mem_univ _)
    have hel_eval : ∀ l : Fin n,
        strategyRelaxEmbed n Kmax θ
            ⟨1 + r * n + l.1, relax_idx_op_lt r Kmax (hr_θ.trans_le θ.len_le) l.2⟩ =
          if (θ.opSeq ⟨r, hr_θ⟩).1 = l.1 then 1 else 0 := by
      intro l
      have hlt_kn : 1 + r * n + l.1 - 1 < Kmax * n := by
        have : r * n + l.1 < (r + 1) * n := by nlinarith [l.2]
        have : (r + 1) * n ≤ Kmax * n := Nat.mul_le_mul_right n (hr_θ.trans_le θ.len_le)
        omega
      have hlin : 1 + r * n + l.1 - 1 = l.1 + n * r := by
        rw [add_assoc, add_comm 1, Nat.add_sub_cancel, add_comm, mul_comm]
      have hdiv : (1 + r * n + l.1 - 1) / n = r := by
        rw [hlin, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt l.2, zero_add]
      have hmod : (1 + r * n + l.1 - 1) % n = l.1 := by
        rw [hlin, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l.2]
      simp [strategyRelaxEmbed_apply, hlt_kn, hdiv, hmod, hr_θ]
    have hlow := hcoord ⟨1 + r * n + (θ.opSeq ⟨r, hr_θ⟩).1,
      relax_idx_op_lt r Kmax (hr_θ.trans_le θ.len_le) (θ.opSeq ⟨r, hr_θ⟩).2⟩
    simp only [hel_eval (θ.opSeq ⟨r, hr_θ⟩), ↓reduceIte] at hlow
    have hy1 : 1 / 2 < y ⟨1 + r * n + (θ.opSeq ⟨r, hr_θ⟩).1,
        relax_idx_op_lt r Kmax (hr_θ.trans_le θ.len_le) (θ.opSeq ⟨r, hr_θ⟩).2⟩ := by
      linarith [(abs_lt.1 (hlow.trans_lt hdist)).1]
    by_contra hne
    have hval0 := hcoord ⟨1 + r * n + lmax.1,
      relax_idx_op_lt r Kmax (hr_θ.trans_le θ.len_le) lmax.2⟩
    have hfin_ne : (θ.opSeq ⟨r, hr_θ⟩).1 ≠ lmax.1 := fun h ↦ hne (Fin.ext h.symm)
    simp only [hel_eval lmax, hfin_ne, ↓reduceIte, sub_zero] at hval0
    have hy0 : y ⟨1 + r * n + lmax.1, relax_idx_op_lt r Kmax (hr_θ.trans_le θ.len_le) lmax.2⟩ <
        1 / 2 := by
      linarith [(abs_lt.1 (hval0.trans_lt hdist)).2]
    linarith
  have htau_le : ∀ (r : ℕ)
      (hr_dec : r < (decodeStrategy n Kmax τ_min τ_max hn hτ_min y).len)
      (hr_θ : r < θ.len),
      |(decodeStrategy n Kmax τ_min τ_max hn hτ_min y).taus ⟨r, hr_dec⟩ -
          θ.taus ⟨r, hr_θ⟩| ≤
        dist y (strategyRelaxEmbed n Kmax θ) := by
    intro r hr_dec hr_θ
    let idx : Fin (1 + Kmax * n + Kmax) :=
      ⟨1 + Kmax * n + r, relax_idx_tau_lt r Kmax (hr_θ.trans_le θ.len_le) n⟩
    have hclamp :
        |max τ_min (min τ_max (y idx)) - θ.taus ⟨r, hr_θ⟩| ≤ |y idx - θ.taus ⟨r, hr_θ⟩| := by
      have hmem := hθ ⟨r, hr_θ⟩
      rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le]
        refine le_max_iff.2 (Or.inr (le_min ?_ ?_))
        · linarith [abs_nonneg (y idx - θ.taus ⟨r, hr_θ⟩), hmem.2]
        · linarith [neg_abs_le (y idx - θ.taus ⟨r, hr_θ⟩)]
      · rw [sub_le_iff_le_add]
        refine max_le ?_ ?_
        · linarith [abs_nonneg (y idx - θ.taus ⟨r, hr_θ⟩), hmem.1]
        · exact (min_le_right _ _).trans (by linarith [le_abs_self (y idx - θ.taus ⟨r, hr_θ⟩)])
    have hev : strategyRelaxEmbed n Kmax θ idx = θ.taus ⟨r, hr_θ⟩ :=
      strategyRelaxEmbed_tau θ hr_θ
    rw [decodeStrategy_taus]
    exact hclamp.trans (hev ▸ hcoord idx)
  have hdist_le :
      dist (strategyRelaxEmbed n Kmax (decodeStrategy n Kmax τ_min τ_max hn hτ_min y))
        (strategyRelaxEmbed n Kmax θ) ≤ dist y (strategyRelaxEmbed n Kmax θ) := by
    let dec := decodeStrategy n Kmax τ_min τ_max hn hτ_min y
    rw [PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L2]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun idx _ ↦ ?_)
    rw [Real.dist_eq, Real.dist_eq]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    by_cases h0 : idx.1 = 0
    · have hid : idx = ⟨0, by omega⟩ := Fin.ext h0
      rw [hid, strategyRelaxEmbed_zero, strategyRelaxEmbed_zero, hlen_eq, sub_self, abs_zero]
      exact abs_nonneg _
    · by_cases hlt : idx.1 - 1 < Kmax * n
      · have hsame : strategyRelaxEmbed n Kmax dec idx = strategyRelaxEmbed n Kmax θ idx := by
          have hj_iff : (idx.1 - 1) / n < dec.len ↔ (idx.1 - 1) / n < θ.len := by rw [hlen_eq]
          simp only [strategyRelaxEmbed_apply, h0, ↓reduceIte, hlt]
          by_cases hj : (idx.1 - 1) / n < θ.len
          · have hj' := hj_iff.2 hj
            simp only [hj, hj', ↓reduceDIte]
            rw [hop_eq ((idx.1 - 1) / n) hj' hj]
          · have hj' := (not_iff_not.2 hj_iff).2 hj
            simp only [hj, hj', ↓reduceDIte]
        rw [hsame, sub_self, abs_zero]
        exact abs_nonneg _
      · have hsame : ∀ hnot : ¬ (idx.1 - 1 - Kmax * n < θ.len),
            strategyRelaxEmbed n Kmax dec idx = strategyRelaxEmbed n Kmax θ idx := by
          intro hnot
          have hnot' : ¬ (idx.1 - 1 - Kmax * n < dec.len) := by rwa [hlen_eq]
          simp [strategyRelaxEmbed_apply, h0, hlt, hnot, hnot']
        by_cases hj : idx.1 - 1 - Kmax * n < θ.len
        · have hj' : idx.1 - 1 - Kmax * n < dec.len := by rwa [hlen_eq]
          have hd_eq : strategyRelaxEmbed n Kmax dec idx =
              dec.taus ⟨idx.1 - 1 - Kmax * n, hj'⟩ := by
            simp [strategyRelaxEmbed_apply, h0, hlt, hj']
          have hθ_eq : strategyRelaxEmbed n Kmax θ idx =
              θ.taus ⟨idx.1 - 1 - Kmax * n, hj⟩ := by
            simp [strategyRelaxEmbed_apply, h0, hlt, hj]
          rw [hd_eq, hθ_eq]
          have h1 : 1 ≤ idx.1 := Nat.pos_of_ne_zero h0
          have h2 : Kmax * n ≤ idx.1 - 1 := not_lt.1 hlt
          have hlt_sub : idx.1 - 1 - Kmax * n < Kmax := hj.trans_le θ.len_le
          have hidx_eq : idx = ⟨1 + Kmax * n + (idx.1 - 1 - Kmax * n), by omega⟩ := by
            ext; dsimp only; omega
          have hclamp :
              |max τ_min (min τ_max (y idx)) - θ.taus ⟨idx.1 - 1 - Kmax * n, hj⟩| ≤
                |y idx - θ.taus ⟨idx.1 - 1 - Kmax * n, hj⟩| := by
            have hmem := hθ ⟨idx.1 - 1 - Kmax * n, hj⟩
            rw [abs_le]
            constructor
            · rw [le_sub_iff_add_le]
              refine le_max_iff.2 (Or.inr (le_min ?_ ?_))
              · linarith [abs_nonneg (y idx - θ.taus ⟨_, hj⟩), hmem.2]
              · linarith [neg_abs_le (y idx - θ.taus ⟨_, hj⟩)]
            · rw [sub_le_iff_le_add]
              refine max_le ?_ ?_
              · linarith [abs_nonneg (y idx - θ.taus ⟨_, hj⟩), hmem.1]
              · exact (min_le_right _ _).trans (by linarith [le_abs_self (y idx - θ.taus ⟨_, hj⟩)])
          have hdec_tau : dec.taus ⟨idx.1 - 1 - Kmax * n, hj'⟩ =
              max τ_min (min τ_max (y idx)) := by
            rw [decodeStrategy_taus]
            exact congrArg (fun p ↦ max τ_min (min τ_max (y p))) hidx_eq.symm
          rw [hdec_tau]
          exact hclamp
        · rw [hsame hj, sub_self, abs_zero]
          exact abs_nonneg _
  exact ⟨hlen_eq, hop_eq, htau_le, hdist_le⟩

lemma decodeStrategy_strategyRelaxEmbed {n Kmax : ℕ} {τ_min τ_max : ℝ} (hn : 0 < n)
    (hτ_min : 0 < τ_min) {θ : SplitStrategy n Kmax}
    (hθ : θ ∈ BoundedSplitStrategySet n Kmax τ_min τ_max) :
    decodeStrategy n Kmax τ_min τ_max hn hτ_min (strategyRelaxEmbed n Kmax θ) = θ := by
  have h := decodeStrategy_near hn hτ_min hθ (y := strategyRelaxEmbed n Kmax θ)
    (by simp)
  have hdist0 :
      dist (strategyRelaxEmbed n Kmax
          (decodeStrategy n Kmax τ_min τ_max hn hτ_min (strategyRelaxEmbed n Kmax θ)))
        (strategyRelaxEmbed n Kmax θ) = 0 :=
    le_antisymm (by simpa using h.2.2.2) dist_nonneg
  exact strategyRelaxEmbed_injective hn (dist_eq_zero.1 hdist0)

end BoundedPolicySpace

/-! ### 2. Part 1: Loss Continuity and Expected Risk Attainment (`thm:optimal_policy`) -/

section LossContinuityAndAttainment

private lemma foldl_finRange_congr {α : Type*} {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (f₁ : α → Fin k₁ → α) (f₂ : α → Fin k₂ → α)
    (hf : ∀ (a : α) (r : ℕ) (h₁ : r < k₁) (h₂ : r < k₂), f₁ a ⟨r, h₁⟩ = f₂ a ⟨r, h₂⟩)
    (init : α) :
    (List.finRange k₁).foldl f₁ init = (List.finRange k₂).foldl f₂ init := by
  subst hk
  congr 1
  funext a r
  exact hf a r.1 r.2 r.2

lemma evalHycop_decode_local_eq {P X : Type*} {n Kmax : ℕ} {τ_min τ_max : ℝ} (hn : 0 < n)
    (hτ_min : 0 < τ_min) (Φ : Fin n → P → ℝ → X → X)
    {θ : SplitStrategy n Kmax} (hθ : θ ∈ BoundedSplitStrategySet n Kmax τ_min τ_max)
    {z : EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax))}
    (hz : dist z (strategyRelaxEmbed n Kmax θ) < 1 / 2) (x : P) (u : X) :
    evalHycop Φ x (decodeStrategy n Kmax τ_min τ_max hn hτ_min z) u =
      (List.finRange θ.len).foldl
        (fun state r ↦ Φ (θ.opSeq r) x
          (max τ_min (min τ_max
            (z ⟨1 + Kmax * n + r.1, by have := r.2.trans_le θ.len_le; omega⟩)))
          state)
        u := by
  let dec := decodeStrategy n Kmax τ_min τ_max hn hτ_min z
  have hnear := decodeStrategy_near hn hτ_min hθ hz
  rw [evalHycop_def, composeFlow_def, SplitStrategy.toFlowSteps_def, List.foldl_map]
  refine foldl_finRange_congr hnear.1 _ _ (fun a r hr_dec hr_θ ↦ ?_) u
  have hop := hnear.2.1 r hr_dec hr_θ
  have htau : dec.taus ⟨r, hr_dec⟩ =
      max τ_min (min τ_max
        (z ⟨1 + Kmax * n + r, by have := hr_θ.trans_le θ.len_le; omega⟩)) :=
    decodeStrategy_taus n Kmax τ_min τ_max hn hτ_min z ⟨r, hr_dec⟩
  dsimp only
  rw [hop, htau]

/-- Joint continuity of `(x, z) ↦ evalHycop Φhat x (decode z) (u₀ x)` on `Λ ×ˢ strategyRelaxSet`
(and on a neighborhood of `Λ ×ˢ strategyRelaxSet` when `τ` is clamped to `[τ_min, τ_max]`)
(`thm:optimal_policy`, Part 1). -/
theorem continuousOn_evalHycop_relax {P : Type*} [TopologicalSpace P] {d : ℕ} (n Kmax : ℕ)
    {s : ℝ} {τ_min τ_max : ℝ} (hn : 0 < n) (hτ_min : 0 < τ_min) (hτ_le : τ_min ≤ τ_max)
    (Λ : Set P) (Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s)
    (u₀ : P → TorusSobolev d s)
    (hΦ_cont : ∀ i : Fin n,
      ContinuousOn (fun q : P × ℝ × TorusSobolev d s ↦ Φhat i q.1 q.2.1 q.2.2)
        (Λ ×ˢ Set.Icc τ_min τ_max ×ˢ Set.univ))
    (hu₀_cont : ContinuousOn u₀ Λ) :
    ContinuousOn
      (fun p : P × EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax)) ↦
        evalHycop Φhat p.1 (decodeStrategy n Kmax τ_min τ_max hn hτ_min p.2) (u₀ p.1))
      (Λ ×ˢ strategyRelaxSet n Kmax τ_min τ_max) := by
  intro ⟨x₀, z₀⟩ ⟨hx₀, hz₀⟩
  obtain ⟨θ, hθ, rfl⟩ := hz₀
  let F : P × EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax)) → TorusSobolev d s := fun p ↦
    evalHycop Φhat p.1 (decodeStrategy n Kmax τ_min τ_max hn hτ_min p.2) (u₀ p.1)
  let G : P × EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax)) → TorusSobolev d s := fun p ↦
    (List.finRange θ.len).foldl
      (fun state r ↦ Φhat (θ.opSeq r) p.1
        (max τ_min (min τ_max
          (p.2 ⟨1 + Kmax * n + r.1, by have := r.2.trans_le θ.len_le; omega⟩)))
        state)
      (u₀ p.1)
  have hG_cont : ContinuousOn G (Λ ×ˢ Set.univ) := by
    let Gstep : ℕ → P × EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax)) → TorusSobolev d s :=
      fun m p ↦
        ((List.finRange θ.len).take m).foldl
          (fun state r ↦ Φhat (θ.opSeq r) p.1
            (max τ_min (min τ_max
              (p.2 ⟨1 + Kmax * n + r.1, by have := r.2.trans_le θ.len_le; omega⟩)))
            state)
          (u₀ p.1)
    have hG_ind : ∀ m : ℕ, ContinuousOn (Gstep m) (Λ ×ˢ Set.univ) := by
      intro m
      induction m with
      | zero =>
        have hzero : Gstep 0 = fun p ↦ u₀ p.1 := funext fun p ↦ by simp [Gstep]
        rw [hzero]
        exact hu₀_cont.comp continuous_fst.continuousOn (fun p hp ↦ hp.1)
      | succ m ih =>
        by_cases hm : m < θ.len
        · have htake : (List.finRange θ.len).take (m + 1) =
              (List.finRange θ.len).take m ++ [⟨m, hm⟩] := by
            rw [List.take_succ_eq_append_getElem (by simp only [List.length_finRange]; exact hm)]
            simp
          have heq : Gstep (m + 1) = fun p ↦
              Φhat (θ.opSeq ⟨m, hm⟩) p.1
                (max τ_min (min τ_max
                  (p.2 ⟨1 + Kmax * n + m, relax_idx_tau_lt m Kmax (hm.trans_le θ.len_le) n⟩)))
                (Gstep m p) := by
            funext p
            dsimp only [Gstep]
            rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [heq]
          have hτ_cont : Continuous fun p : P × EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax)) ↦
              max τ_min (min τ_max
                (p.2 ⟨1 + Kmax * n + m, relax_idx_tau_lt m Kmax (hm.trans_le θ.len_le) n⟩)) :=
            continuous_const.max (continuous_const.min
              ((PiLp.continuous_apply 2 (fun _ : Fin (1 + Kmax * n + Kmax) ↦ ℝ)
                ⟨1 + Kmax * n + m,
                  relax_idx_tau_lt m Kmax (hm.trans_le θ.len_le) n⟩).comp continuous_snd))
          refine (hΦ_cont (θ.opSeq ⟨m, hm⟩)).comp
            (continuous_fst.continuousOn.prodMk (hτ_cont.continuousOn.prodMk ih))
            (fun p hp ↦ ?_)
          exact ⟨hp.1, ⟨le_max_left _ _, max_le hτ_le (min_le_left _ _)⟩, Set.mem_univ _⟩
        · have htake : (List.finRange θ.len).take (m + 1) = (List.finRange θ.len).take m := by
            rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
          have heq : Gstep (m + 1) = Gstep m := by
            funext p
            dsimp only [Gstep]
            rw [htake]
          rw [heq]
          exact ih
    have hG_eq : Gstep θ.len = G := by
      funext p
      dsimp only [Gstep, G]
      rw [List.take_of_length_le (by simp)]
    rw [← hG_eq]
    exact hG_ind θ.len
  have hev : F =ᶠ[𝓝[Λ ×ˢ strategyRelaxSet n Kmax τ_min τ_max] (x₀, strategyRelaxEmbed n Kmax θ)]
      G := by
    have hball : Set.univ ×ˢ Metric.ball (strategyRelaxEmbed n Kmax θ) (1 / 2) ∈
        𝓝 (x₀, strategyRelaxEmbed n Kmax θ) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod Filter.univ_mem
        (Metric.ball_mem_nhds (strategyRelaxEmbed n Kmax θ) (by norm_num))
    filter_upwards [nhdsWithin_le_nhds hball] with ⟨x, z⟩ hmem
    exact evalHycop_decode_local_eq hn hτ_min Φhat hθ hmem.2 x (u₀ x)
  have hpt : F (x₀, strategyRelaxEmbed n Kmax θ) = G (x₀, strategyRelaxEmbed n Kmax θ) :=
    evalHycop_decode_local_eq hn hτ_min Φhat hθ (by simp) x₀ (u₀ x₀)
  exact (hG_cont (x₀, strategyRelaxEmbed n Kmax θ) ⟨hx₀, Set.mem_univ _⟩ |>.mono
    (Set.prod_mono_right (Set.subset_univ _))).congr_of_eventuallyEq hev hpt

/-- Joint continuity of the surrogate loss `(x, z) ↦ L(x, decode z)` on `Λ ×ˢ strategyRelaxSet`
(`thm:optimal_policy`, Part 1). -/
theorem continuousOn_relaxLoss {P : Type*} [TopologicalSpace P] {d : ℕ} (n Kmax : ℕ) {s : ℝ}
    (hs : 0 ≤ s) {τ_min τ_max : ℝ} (hn : 0 < n) (hτ_min : 0 < τ_min) (hτ_le : τ_min ≤ τ_max)
    (Λ : Set P) (Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s)
    (u₀ : P → TorusSobolev d s) (u_ref : P → TorusL2 d)
    (hΦ_cont : ∀ i : Fin n,
      ContinuousOn (fun q : P × ℝ × TorusSobolev d s ↦ Φhat i q.1 q.2.1 q.2.2)
        (Λ ×ˢ Set.Icc τ_min τ_max ×ˢ Set.univ))
    (hu₀_cont : ContinuousOn u₀ Λ) (huref_cont : ContinuousOn u_ref Λ) :
    ContinuousOn
      (fun p : P × EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax)) ↦
        surrogateLoss (u_ref p.1)
          (toL2Embed hs
            (evalHycop Φhat p.1 (decodeStrategy n Kmax τ_min τ_max hn hτ_min p.2) (u₀ p.1))))
      (Λ ×ˢ strategyRelaxSet n Kmax τ_min τ_max) := by
  have hev := continuousOn_evalHycop_relax n Kmax hn hτ_min hτ_le Λ Φhat u₀ hΦ_cont hu₀_cont
  have hemb : ContinuousOn
      (fun p : P × EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax)) ↦
        toL2Embed hs
          (evalHycop Φhat p.1 (decodeStrategy n Kmax τ_min τ_max hn hτ_min p.2) (u₀ p.1)))
      (Λ ×ˢ strategyRelaxSet n Kmax τ_min τ_max) :=
    (toL2Embed hs).continuous.continuousOn.comp hev (fun _ _ ↦ Set.mem_univ _)
  have href : ContinuousOn
      (fun p : P × EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax)) ↦ u_ref p.1)
      (Λ ×ˢ strategyRelaxSet n Kmax τ_min τ_max) :=
    huref_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hsub : ContinuousOn
      (fun p : P × EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax)) ↦
        u_ref p.1 - toL2Embed hs
          (evalHycop Φhat p.1 (decodeStrategy n Kmax τ_min τ_max hn hτ_min p.2) (u₀ p.1)))
      (Λ ×ˢ strategyRelaxSet n Kmax τ_min τ_max) :=
    href.sub hemb
  simpa only [surrogateLoss_def] using hsub.norm

private lemma continuousOn_prod_left {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] {f : α × β → γ} {s : Set α} {t : Set β}
    (hf : ContinuousOn f (s ×ˢ t)) {y : β} (hy : y ∈ t) :
    ContinuousOn (fun x ↦ f (x, y)) s :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, hy⟩

private lemma continuousOn_prod_right {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] {f : α × β → γ} {s : Set α} {t : Set β}
    (hf : ContinuousOn f (s ×ˢ t)) {x : α} (hx : x ∈ s) :
    ContinuousOn (fun y ↦ f (x, y)) t :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨hx, hy⟩

private lemma continuousOn_integral_of_continuousOn_prod {P E : Type*}
    [TopologicalSpace P] [MeasurableSpace P] [OpensMeasurableSpace P] [T2Space P]
    [TopologicalSpace E] [FirstCountableTopology E]
    {L : P × E → ℝ} {Λ : Set P} {Θ : Set E} (hΛ : IsCompact Λ) (hΘ : IsCompact Θ)
    (hL : ContinuousOn L (Λ ×ˢ Θ)) (ρ : Measure P) [IsFiniteMeasure ρ]
    (hρ : ∀ᵐ x ∂ρ, x ∈ Λ) :
    ContinuousOn (fun z : E ↦ ∫ x, L (x, z) ∂ρ) Θ := by
  have hcomp_prod : IsCompact (Λ ×ˢ Θ) := hΛ.prod hΘ
  obtain ⟨M, hM⟩ := (hcomp_prod.image_of_continuousOn hL).isBounded.subset_closedBall 0
  have hmeas_Λ : MeasurableSet Λ := hΛ.isClosed.measurableSet
  refine MeasureTheory.continuousOn_of_dominated (F := fun z x ↦ L (x, z)) ?_ ?_
    (integrable_const M) ?_
  · intro z hz
    have hslice := continuousOn_prod_left hL hz
    have hae_restr : AEStronglyMeasurable (fun x ↦ L (x, z)) (ρ.restrict Λ) :=
      hslice.aestronglyMeasurable hmeas_Λ
    rwa [Measure.restrict_eq_self_of_ae_mem hρ] at hae_restr
  · intro z hz
    filter_upwards [hρ] with x hx
    have hmem : L (x, z) ∈ Metric.closedBall (0 : ℝ) M := hM ⟨(x, z), ⟨hx, hz⟩, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  · filter_upwards [hρ] with x hx
    exact continuousOn_prod_right hL hx

private lemma continuousOn_neg_uncurry_subtype {P E : Type*} [TopologicalSpace P]
    [TopologicalSpace E] {L : P × E → ℝ} {Λ : Set P} {Θ : Set E}
    (hL : ContinuousOn L (Λ ×ˢ Θ)) :
    ContinuousOn (Function.uncurry fun (x : Λ) (z : E) ↦ -L (x.1, z)) (Set.univ ×ˢ Θ) :=
  (hL.neg).comp (continuous_subtype_val.prodMap continuous_id).continuousOn fun p hp ↦
    ⟨p.1.2, hp.2⟩

/-- Continuity of the expected risk `z ↦ expectedRisk ρ (L(·, decode z))` on `strategyRelaxSet`
(`thm:optimal_policy`, Part 1). -/
theorem continuousOn_expectedRisk_relax {P : Type*} [TopologicalSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] [T2Space P] {d : ℕ} (n Kmax : ℕ) {s : ℝ} (hs : 0 ≤ s)
    {τ_min τ_max : ℝ} (hn : 0 < n) (hτ_min : 0 < τ_min) (hτ_le : τ_min ≤ τ_max)
    (Λ : Set P) (hΛ : IsCompact Λ) (ρ : Measure P) [IsFiniteMeasure ρ]
    (hρ : ∀ᵐ x ∂ρ, x ∈ Λ)
    (Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s)
    (u₀ : P → TorusSobolev d s) (u_ref : P → TorusL2 d)
    (hΦ_cont : ∀ i : Fin n,
      ContinuousOn (fun q : P × ℝ × TorusSobolev d s ↦ Φhat i q.1 q.2.1 q.2.2)
        (Λ ×ˢ Set.Icc τ_min τ_max ×ˢ Set.univ))
    (hu₀_cont : ContinuousOn u₀ Λ) (huref_cont : ContinuousOn u_ref Λ) :
    ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax)) ↦
        expectedRisk ρ fun x ↦
          surrogateLoss (u_ref x)
            (toL2Embed hs
              (evalHycop Φhat x (decodeStrategy n Kmax τ_min τ_max hn hτ_min z) (u₀ x))))
      (strategyRelaxSet n Kmax τ_min τ_max) := by
  simp_rw [expectedRisk_def]
  exact continuousOn_integral_of_continuousOn_prod
    (L := fun p : P × EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax)) ↦
      surrogateLoss (u_ref p.1)
        (toL2Embed hs
          (evalHycop Φhat p.1 (decodeStrategy n Kmax τ_min τ_max hn hτ_min p.2) (u₀ p.1))))
    hΛ (isCompact_strategyRelaxSet n Kmax hτ_min)
    (continuousOn_relaxLoss n Kmax hs hn hτ_min hτ_le Λ Φhat u₀ u_ref hΦ_cont hu₀_cont huref_cont)
    ρ hρ

/-- **Theorem (`thm:optimal_policy`, Part 1 — Attainment)**: the expected risk functional
`expectedRisk ρ (fun x ↦ L(x, θ))` attains its infimum over `BoundedSplitStrategySet`. -/
theorem thm_optimal_policy_attainment {P : Type*} [TopologicalSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] [T2Space P] {d n Kmax : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {τ_min τ_max : ℝ} (hn : 0 < n) (hτ_min : 0 < τ_min) (hτ_le : τ_min ≤ τ_max)
    (Λ : Set P) (hΛ : IsCompact Λ) (ρ : Measure P) [IsFiniteMeasure ρ]
    (hρ : ∀ᵐ x ∂ρ, x ∈ Λ)
    (Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s)
    (u₀ : P → TorusSobolev d s) (u_ref : P → TorusL2 d)
    (hΦ_cont : ∀ i : Fin n,
      ContinuousOn (fun q : P × ℝ × TorusSobolev d s ↦ Φhat i q.1 q.2.1 q.2.2)
        (Λ ×ˢ Set.Icc τ_min τ_max ×ˢ Set.univ))
    (hu₀_cont : ContinuousOn u₀ Λ) (huref_cont : ContinuousOn u_ref Λ) :
    ∃ θ_star ∈ BoundedSplitStrategySet n Kmax τ_min τ_max,
      ∀ θ ∈ BoundedSplitStrategySet n Kmax τ_min τ_max,
        expectedRisk ρ
            (fun x ↦ surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x θ_star (u₀ x)))) ≤
          expectedRisk ρ
            (fun x ↦ surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x θ (u₀ x)))) := by
  have hJ_cont := continuousOn_expectedRisk_relax n Kmax hs hn hτ_min hτ_le Λ hΛ ρ hρ Φhat u₀
    u_ref hΦ_cont hu₀_cont huref_cont
  obtain ⟨z_star, hz_mem, hz_min⟩ :=
    (isCompact_strategyRelaxSet n Kmax hτ_min).exists_isMinOn
      (nonempty_strategyRelaxSet n Kmax τ_min τ_max) hJ_cont
  obtain ⟨θ_star, hθ_mem, rfl⟩ := hz_mem
  refine ⟨θ_star, hθ_mem, fun θ hθ ↦ ?_⟩
  have hle := isMinOn_iff.1 hz_min (strategyRelaxEmbed n Kmax θ) ⟨θ, hθ, rfl⟩
  simpa only [decodeStrategy_strategyRelaxEmbed hn hτ_min hθ_mem,
    decodeStrategy_strategyRelaxEmbed hn hτ_min hθ] using hle

end LossContinuityAndAttainment

/-! ### 3. Part 2: Berge Sublevel Upper Hemicontinuity & Measurable Selection -/

section BergeAndMeasurableSelection

/-- Marginal optimal loss `inf_{θ ∈ Θbar} L(x, θ)` on the relaxed policy space. -/
def marginalOptimalLoss {P : Type*} {d : ℕ} (n Kmax : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (τ_min τ_max : ℝ) (hn : 0 < n) (hτ_min : 0 < τ_min)
    (Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s)
    (u₀ : P → TorusSobolev d s) (u_ref : P → TorusL2 d) (x : P) : ℝ :=
  correspondenceInf (fun _ ↦ strategyRelaxSet n Kmax τ_min τ_max)
    (fun x z ↦
      surrogateLoss (u_ref x)
        (toL2Embed hs
          (evalHycop Φhat x (decodeStrategy n Kmax τ_min τ_max hn hτ_min z) (u₀ x))))
    x

lemma marginalOptimalLoss_def {P : Type*} {d : ℕ} (n Kmax : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (τ_min τ_max : ℝ) (hn : 0 < n) (hτ_min : 0 < τ_min)
    (Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s)
    (u₀ : P → TorusSobolev d s) (u_ref : P → TorusL2 d) (x : P) :
    marginalOptimalLoss n Kmax hs τ_min τ_max hn hτ_min Φhat u₀ u_ref x =
      correspondenceInf (fun _ ↦ strategyRelaxSet n Kmax τ_min τ_max)
        (fun x z ↦
          surrogateLoss (u_ref x)
            (toL2Embed hs
              (evalHycop Φhat x (decodeStrategy n Kmax τ_min τ_max hn hτ_min z) (u₀ x))))
        x :=
  rfl

/-- Parametric `ε`-optimal relaxed strategy correspondence
`Θ^*_ε(x) = {z ∈ ι(Θbar) | L(x, decode z) ≤ inf_{z' ∈ ι(Θbar)} L(x, decode z') + ε}`
(`main.tex:2147`). -/
def epsOptimalSet {P : Type*} {d : ℕ} (n Kmax : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (τ_min τ_max : ℝ) (hn : 0 < n) (hτ_min : 0 < τ_min)
    (Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s)
    (u₀ : P → TorusSobolev d s) (u_ref : P → TorusL2 d) (ε : ℝ) (x : P) :
    Set (EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax))) :=
  {z ∈ strategyRelaxSet n Kmax τ_min τ_max |
    surrogateLoss (u_ref x)
        (toL2Embed hs
          (evalHycop Φhat x (decodeStrategy n Kmax τ_min τ_max hn hτ_min z) (u₀ x))) ≤
      marginalOptimalLoss n Kmax hs τ_min τ_max hn hτ_min Φhat u₀ u_ref x + ε}

lemma epsOptimalSet_def {P : Type*} {d : ℕ} (n Kmax : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (τ_min τ_max : ℝ) (hn : 0 < n) (hτ_min : 0 < τ_min)
    (Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s)
    (u₀ : P → TorusSobolev d s) (u_ref : P → TorusL2 d) (ε : ℝ) (x : P) :
    epsOptimalSet n Kmax hs τ_min τ_max hn hτ_min Φhat u₀ u_ref ε x =
      {z ∈ strategyRelaxSet n Kmax τ_min τ_max |
        surrogateLoss (u_ref x)
            (toL2Embed hs
              (evalHycop Φhat x (decodeStrategy n Kmax τ_min τ_max hn hτ_min z) (u₀ x))) ≤
          marginalOptimalLoss n Kmax hs τ_min τ_max hn hτ_min Φhat u₀ u_ref x + ε} :=
  rfl

lemma mem_epsOptimalSet_iff {P : Type*} {d n Kmax : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {τ_min τ_max : ℝ} (hn : 0 < n) (hτ_min : 0 < τ_min)
    (Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s)
    (u₀ : P → TorusSobolev d s) (u_ref : P → TorusL2 d) (ε : ℝ) (x : P)
    (z : EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax))) :
    z ∈ epsOptimalSet n Kmax hs τ_min τ_max hn hτ_min Φhat u₀ u_ref ε x ↔
      z ∈ strategyRelaxSet n Kmax τ_min τ_max ∧
      surrogateLoss (u_ref x)
          (toL2Embed hs
            (evalHycop Φhat x (decodeStrategy n Kmax τ_min τ_max hn hτ_min z) (u₀ x))) ≤
        marginalOptimalLoss n Kmax hs τ_min τ_max hn hτ_min Φhat u₀ u_ref x + ε :=
  Iff.rfl

lemma continuousOn_marginalOptimalLoss {P : Type*} [TopologicalSpace P] {d n Kmax : ℕ} {s : ℝ}
    (hs : 0 ≤ s) {τ_min τ_max : ℝ} (hn : 0 < n) (hτ_min : 0 < τ_min) (hτ_le : τ_min ≤ τ_max)
    (Λ : Set P) (Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s)
    (u₀ : P → TorusSobolev d s) (u_ref : P → TorusL2 d)
    (hΦ_cont : ∀ i : Fin n,
      ContinuousOn (fun q : P × ℝ × TorusSobolev d s ↦ Φhat i q.1 q.2.1 q.2.2)
        (Λ ×ˢ Set.Icc τ_min τ_max ×ˢ Set.univ))
    (hu₀_cont : ContinuousOn u₀ Λ) (huref_cont : ContinuousOn u_ref Λ) :
    ContinuousOn (marginalOptimalLoss n Kmax hs τ_min τ_max hn hτ_min Φhat u₀ u_ref) Λ :=
  continuousOn_correspondenceInf_const (isCompact_strategyRelaxSet n Kmax hτ_min)
    (nonempty_strategyRelaxSet n Kmax τ_min τ_max)
    (continuousOn_relaxLoss n Kmax hs hn hτ_min hτ_le Λ Φhat u₀ u_ref hΦ_cont hu₀_cont huref_cont)

/-- **Berge Sublevel Upper Hemicontinuity (`thm:optimal_policy`, Part 2)**: the `ε`-optimal
correspondence `x ↦ Θ^*_ε(x)` is upper hemicontinuous on `Λ` (`main.tex:2154`). -/
theorem upperHemicontinuousOn_epsOptimalSet {P : Type*} [TopologicalSpace P] {d n Kmax : ℕ}
    {s : ℝ} (hs : 0 ≤ s) {τ_min τ_max : ℝ} (hn : 0 < n) (hτ_min : 0 < τ_min)
    (hτ_le : τ_min ≤ τ_max) (Λ : Set P)
    (Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s)
    (u₀ : P → TorusSobolev d s) (u_ref : P → TorusL2 d)
    (hΦ_cont : ∀ i : Fin n,
      ContinuousOn (fun q : P × ℝ × TorusSobolev d s ↦ Φhat i q.1 q.2.1 q.2.2)
        (Λ ×ˢ Set.Icc τ_min τ_max ×ˢ Set.univ))
    (hu₀_cont : ContinuousOn u₀ Λ) (huref_cont : ContinuousOn u_ref Λ) (ε : ℝ) :
    UpperHemicontinuousOn
      (epsOptimalSet n Kmax hs τ_min τ_max hn hτ_min Φhat u₀ u_ref ε) Λ := by
  exact upperHemicontinuousOn_sublevel_of_isCompact_of_continuousOn
    (isCompact_strategyRelaxSet n Kmax hτ_min)
    (continuousOn_relaxLoss n Kmax hs hn hτ_min hτ_le Λ Φhat u₀ u_ref hΦ_cont hu₀_cont huref_cont)
    ((continuousOn_marginalOptimalLoss hs hn hτ_min hτ_le Λ Φhat u₀ u_ref hΦ_cont hu₀_cont
      huref_cont).add continuousOn_const)

lemma nonempty_epsOptimalSet {P : Type*} [TopologicalSpace P] {d n Kmax : ℕ} {s : ℝ}
    (hs : 0 ≤ s) {τ_min τ_max : ℝ} (hn : 0 < n) (hτ_min : 0 < τ_min) (hτ_le : τ_min ≤ τ_max)
    (Λ : Set P) (Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s)
    (u₀ : P → TorusSobolev d s) (u_ref : P → TorusL2 d)
    (hΦ_cont : ∀ i : Fin n,
      ContinuousOn (fun q : P × ℝ × TorusSobolev d s ↦ Φhat i q.1 q.2.1 q.2.2)
        (Λ ×ˢ Set.Icc τ_min τ_max ×ˢ Set.univ))
    (hu₀_cont : ContinuousOn u₀ Λ) (huref_cont : ContinuousOn u_ref Λ)
    {ε : ℝ} (hε : 0 ≤ ε) {x : P} (hx : x ∈ Λ) :
    (epsOptimalSet n Kmax hs τ_min τ_max hn hτ_min Φhat u₀ u_ref ε x).Nonempty := by
  have hLx_cont := continuousOn_prod_right
    (continuousOn_relaxLoss n Kmax hs hn hτ_min hτ_le Λ Φhat u₀ u_ref hΦ_cont hu₀_cont huref_cont)
    hx
  obtain ⟨z, hz_mem, hz_min⟩ :=
    (isCompact_strategyRelaxSet n Kmax hτ_min).exists_isMinOn
      (nonempty_strategyRelaxSet n Kmax τ_min τ_max) hLx_cont
  have heq := eq_correspondenceInf_of_mem_correspondenceArgmin
    (T := fun _ ↦ strategyRelaxSet n Kmax τ_min τ_max)
    (f := fun x' z' ↦ surrogateLoss (u_ref x') (toL2Embed hs
      (evalHycop Φhat x' (decodeStrategy n Kmax τ_min τ_max hn hτ_min z') (u₀ x'))))
    (x := x)
    (isCompact_strategyRelaxSet n Kmax hτ_min) hLx_cont.lowerSemicontinuousOn ⟨hz_mem, hz_min⟩
  exact ⟨z, (mem_epsOptimalSet_iff hs hn hτ_min Φhat u₀ u_ref ε x z).2
    ⟨hz_mem, by rw [heq]; exact le_add_of_nonneg_right hε⟩⟩

/-- **Theorem (`thm:optimal_policy`, Part 2 — Borel measurable `ε`-optimal selection)**: for every
`ε ≥ 0`, there exists a policy `θ_meas : P → SplitStrategy n Kmax` taking values in
`BoundedSplitStrategySet` whose continuous relaxation is Borel measurable and satisfies
`L(x, θ_meas x) ≤ inf_{θ ∈ Θbar} L(x, θ) + ε` for every `x ∈ Λ` (`main.tex:2154`). -/
theorem exists_measurable_epsOptimal_policy {P : Type*} [TopologicalSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] [T2Space P] {d n Kmax : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {τ_min τ_max : ℝ} (hn : 0 < n) (hτ_min : 0 < τ_min) (hτ_le : τ_min ≤ τ_max)
    (Λ : Set P) (hΛ : IsCompact Λ)
    (Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s)
    (u₀ : P → TorusSobolev d s) (u_ref : P → TorusL2 d)
    (hΦ_cont : ∀ i : Fin n,
      ContinuousOn (fun q : P × ℝ × TorusSobolev d s ↦ Φhat i q.1 q.2.1 q.2.2)
        (Λ ×ˢ Set.Icc τ_min τ_max ×ˢ Set.univ))
    (hu₀_cont : ContinuousOn u₀ Λ) (huref_cont : ContinuousOn u_ref Λ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ θ_meas : P → SplitStrategy n Kmax,
      Measurable (strategyRelaxEmbed n Kmax ∘ θ_meas) ∧
      (∀ x : P, θ_meas x ∈ BoundedSplitStrategySet n Kmax τ_min τ_max) ∧
      ∀ x ∈ Λ, ∀ θ ∈ BoundedSplitStrategySet n Kmax τ_min τ_max,
        surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x (θ_meas x) (u₀ x))) ≤
          surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x θ (u₀ x))) + ε := by
  classical
  let Θbar := strategyRelaxSet n Kmax τ_min τ_max
  let Γ : Λ → Set (EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax))) := fun _ ↦ Θbar
  have hΓ : MeasureTheory.IsContinuousCorrespondence Γ := by
    rw [MeasureTheory.isContinuousCorrespondence_iff]
    refine ⟨fun _ ↦ nonempty_strategyRelaxSet n Kmax τ_min τ_max,
      fun _ ↦ isCompact_strategyRelaxSet n Kmax hτ_min, ?_, ?_⟩
    · exact UpperHemicontinuous.of_forall_isOpen fun _ U _ hU ↦ Eventually.of_forall fun _ ↦ hU
    · rw [lowerHemicontinuous_iff]
      intro x
      rw [lowerHemicontinuousAt_iff]
      intro U _ hne
      exact Eventually.of_forall fun _ ↦ hne
  have hL_cont := continuousOn_relaxLoss n Kmax hs hn hτ_min hτ_le Λ Φhat u₀ u_ref hΦ_cont hu₀_cont
    huref_cont
  have hF_cont : ContinuousOn
      (Function.uncurry fun (x : Λ) (z : EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax))) ↦
        -surrogateLoss (u_ref x.1)
          (toL2Embed hs
            (evalHycop Φhat x.1 (decodeStrategy n Kmax τ_min τ_max hn hτ_min z) (u₀ x.1))))
      (SetValuedMap.graph Γ) := by
    have hgraph : SetValuedMap.graph Γ = (Set.univ : Set Λ) ×ˢ Θbar := by
      ext ⟨x, z⟩
      simp [SetValuedMap.mem_graph_iff, Γ]
    rw [hgraph]
    exact continuousOn_neg_uncurry_subtype hL_cont
  obtain ⟨σ, hσ_meas, hσ_max, hσ_mem, _⟩ :=
    MeasureTheory.exists_measurable_mem_argmaxCorrespondence_of_continuousOn_graph hΓ hF_cont
  obtain ⟨θ₀, hθ₀_mem⟩ := nonempty_boundedSplitStrategySet n Kmax τ_min τ_max
  let zfun : P → EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax)) := fun x ↦
    if hx : x ∈ Λ then σ ⟨x, hx⟩ else strategyRelaxEmbed n Kmax θ₀
  have hzfun_meas : Measurable zfun :=
    Measurable.dite hσ_meas measurable_const hΛ.isClosed.measurableSet
  let θ_meas : P → SplitStrategy n Kmax :=
    fun x ↦ decodeStrategy n Kmax τ_min τ_max hn hτ_min (zfun x)
  have hθ_embed_eq : strategyRelaxEmbed n Kmax ∘ θ_meas = zfun := by
    ext1 x
    dsimp only [Function.comp_apply, θ_meas, zfun]
    split_ifs with hx
    · obtain ⟨θx, hθx, hzx⟩ := hσ_mem ⟨x, hx⟩
      rw [← hzx, decodeStrategy_strategyRelaxEmbed hn hτ_min hθx]
    · rw [decodeStrategy_strategyRelaxEmbed hn hτ_min hθ₀_mem]
  refine ⟨θ_meas, hθ_embed_eq ▸ hzfun_meas,
    fun x ↦ decodeStrategy_mem_boundedSplitStrategySet n Kmax τ_min τ_max hn hτ_min hτ_le _, ?_⟩
  intro x hx θ hθ
  have hmax := isMaxOn_iff.1 (hσ_max ⟨x, hx⟩).2 (strategyRelaxEmbed n Kmax θ) ⟨θ, hθ, rfl⟩
  have hθx_eq : θ_meas x = decodeStrategy n Kmax τ_min τ_max hn hτ_min (σ ⟨x, hx⟩) := by
    simp [θ_meas, zfun, hx]
  rw [hθx_eq]
  have hneg :
      -surrogateLoss (u_ref x)
          (toL2Embed hs
            (evalHycop Φhat x
              (decodeStrategy n Kmax τ_min τ_max hn hτ_min (strategyRelaxEmbed n Kmax θ))
              (u₀ x))) ≤
        -surrogateLoss (u_ref x)
          (toL2Embed hs
            (evalHycop Φhat x (decodeStrategy n Kmax τ_min τ_max hn hτ_min (σ ⟨x, hx⟩))
              (u₀ x))) :=
    hmax
  rw [decodeStrategy_strategyRelaxEmbed hn hτ_min hθ] at hneg
  exact (neg_le_neg_iff.1 hneg).trans (le_add_of_nonneg_right hε)

end BergeAndMeasurableSelection

/-! ### 4. Part 3: Vector Sigmoid UAT and Neural Policy Representation -/

section VectorNeuralApproximation

/-- **Vector Multivariate Cybenko UAT**: any continuous map
`f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M)` on a compact set
`K ⊆ EuclideanSpace ℝ (Fin d)` can be uniformly approximated within `ε > 0` by a single-hidden-
layer `Real.sigmoid`-activated feedforward `NeuralNetwork.ANN` (`inDim = d`, `outDim = M`,
`length = 2`). -/
theorem exists_singleHiddenLayerVec_sigmoid_approx_compact {d M : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin M)} {ε : ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hε : 0 < ε) :
    ∃ (π : NeuralNetwork.ANN) (hin : π.inDim = d) (hout : π.outDim = M),
      π.length = 2 ∧
      ∀ x ∈ K, ‖WithLp.toLp 2 (π.realizeAt Real.sigmoid hin hout x.ofLp) - f x‖ < ε := by
  classical
  by_cases hM : M = 0
  · subst hM
    let π : NeuralNetwork.ANN :=
      ⟨d, 0, NeuralNetwork.ANNChain.cons ⟨0, 0⟩ (NeuralNetwork.ANNChain.single ⟨0, 0⟩ :
        NeuralNetwork.ANNChain 0 0)⟩
    refine ⟨π, rfl, rfl, rfl, fun x _ ↦ ?_⟩
    have hzero : WithLp.toLp 2 (π.realizeAt Real.sigmoid rfl rfl x.ofLp) - f x = 0 := by
      ext i; exact Fin.elim0 i
    rw [hzero, norm_zero]
    exact hε
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    let δ : ℝ := ε / (Real.sqrt M + 1)
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    have hcoord_approx : ∀ i : Fin M,
        ∃ (Ni : ℕ) (W₁i : Matrix (Fin Ni) (Fin d) ℝ) (b₁i w₂i : Fin Ni → ℝ) (b₂i : ℝ),
          ∀ x ∈ K,
            |(NeuralNetwork.ANN.singleHiddenLayer W₁i b₁i w₂i b₂i).realizeEuclidScalar
                Real.sigmoid rfl rfl x - (f x).ofLp i| < δ := by
      intro i
      have hfi : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x).ofLp i) K :=
        ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).continuousOn).comp hf (fun _ hx ↦ Set.mem_univ _)
      exact NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact hK hfi hδ_pos
    choose N W₁ b₁ w₂ b₂ happrox using hcoord_approx
    let Nmax : ℕ := Finset.univ.sup N
    let W₁_all : Matrix (Fin (M * Nmax)) (Fin d) ℝ := Matrix.of fun p j ↦
      let ik := finProdFinEquiv.symm p
      if hlt : ik.2.1 < N ik.1 then W₁ ik.1 ⟨ik.2.1, hlt⟩ j else 0
    let b₁_all : Fin (M * Nmax) → ℝ := fun p ↦
      let ik := finProdFinEquiv.symm p
      if hlt : ik.2.1 < N ik.1 then b₁ ik.1 ⟨ik.2.1, hlt⟩ else 0
    let W₂_all : Matrix (Fin M) (Fin (M * Nmax)) ℝ := Matrix.of fun i' p ↦
      let ik := finProdFinEquiv.symm p
      if i' = ik.1 then (if hlt : ik.2.1 < N ik.1 then w₂ ik.1 ⟨ik.2.1, hlt⟩ else 0) else 0
    let π : NeuralNetwork.ANN :=
      ⟨d, M, NeuralNetwork.ANNChain.cons ⟨W₁_all, b₁_all⟩
        (NeuralNetwork.ANNChain.single ⟨W₂_all, b₂⟩)⟩
    refine ⟨π, rfl, rfl, rfl, fun x hx ↦ ?_⟩
    have heval : ∀ i' : Fin M,
        π.realizeAt Real.sigmoid rfl rfl x.ofLp i' =
          (NeuralNetwork.ANN.singleHiddenLayer (W₁ i') (b₁ i') (w₂ i') (b₂ i')).realizeEuclidScalar
            Real.sigmoid rfl rfl x := by
      intro i'
      rw [NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer]
      change (∑ p : Fin (M * Nmax), W₂_all i' p *
          Real.sigmoid ((W₁_all.mulVec x.ofLp) p + b₁_all p)) + b₂ i' =
        ∑ k : Fin (N i'), w₂ i' k * Real.sigmoid (((W₁ i').mulVec x.ofLp) k + b₁ i' k) + b₂ i'
      congr 1
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      have hdrop : ∀ i : Fin M, i ≠ i' →
          (∑ k : Fin Nmax,
            W₂_all i' (finProdFinEquiv (i, k)) *
              Real.sigmoid ((W₁_all.mulVec x.ofLp) (finProdFinEquiv (i, k)) +
                b₁_all (finProdFinEquiv (i, k)))) = 0 := by
        intro i hi
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hW : W₂_all i' (finProdFinEquiv (i, k)) = 0 := by
          dsimp only [W₂_all, Matrix.of_apply]
          rw [Equiv.symm_apply_apply]
          simp [hi.symm]
        rw [hW, zero_mul]
      rw [Finset.sum_eq_single i' (fun i _ hi ↦ hdrop i hi)
        (fun hi ↦ (hi (Finset.mem_univ _)).elim)]
      have hterm_eq : ∀ k : Fin Nmax,
          W₂_all i' (finProdFinEquiv (i', k)) *
              Real.sigmoid ((W₁_all.mulVec x.ofLp) (finProdFinEquiv (i', k)) +
                b₁_all (finProdFinEquiv (i', k))) =
            if hlt : k.1 < N i' then
              w₂ i' ⟨k.1, hlt⟩ *
                Real.sigmoid (((W₁ i').mulVec x.ofLp) ⟨k.1, hlt⟩ + b₁ i' ⟨k.1, hlt⟩)
            else 0 := by
        intro k
        by_cases hlt : k.1 < N i'
        · simp only [hlt, ↓reduceDIte]
          have hW2 : W₂_all i' (finProdFinEquiv (i', k)) = w₂ i' ⟨k.1, hlt⟩ := by
            dsimp only [W₂_all, Matrix.of_apply]
            rw [Equiv.symm_apply_apply]
            simp [hlt]
          have hb1 : b₁_all (finProdFinEquiv (i', k)) = b₁ i' ⟨k.1, hlt⟩ := by
            dsimp only [b₁_all]
            rw [Equiv.symm_apply_apply]
            simp [hlt]
          have hmv : (W₁_all.mulVec x.ofLp) (finProdFinEquiv (i', k)) =
              ((W₁ i').mulVec x.ofLp) ⟨k.1, hlt⟩ := by
            rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [W₁_all, Matrix.of_apply]
            rw [Equiv.symm_apply_apply]
            simp [hlt]
          rw [hW2, hb1, hmv]
        · have hW2 : W₂_all i' (finProdFinEquiv (i', k)) = 0 := by
            dsimp only [W₂_all, Matrix.of_apply]
            rw [Equiv.symm_apply_apply]
            simp [hlt]
          simp [hlt, hW2]
      simp_rw [hterm_eq]
      have hle_max : N i' ≤ Nmax := Finset.le_sup (Finset.mem_univ i')
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ if hlt : k < N i' then
          w₂ i' ⟨k, hlt⟩ * Real.sigmoid (((W₁ i').mulVec x.ofLp) ⟨k, hlt⟩ + b₁ i' ⟨k, hlt⟩)
        else 0) Nmax,
        ← Finset.sum_subset (Finset.range_mono hle_max) (fun k _ hk_ni ↦ by
          simp [Finset.mem_range.not.1 hk_ni])]
      symm
      exact Finset.sum_bij (fun k _ ↦ k.1) (fun k _ ↦ Finset.mem_range.2 k.2)
        (fun a _ b _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, Finset.mem_range.1 hk⟩, Finset.mem_univ _, rfl⟩)
        (fun k _ ↦ by simp [k.2])
    rw [PiLp.norm_eq_of_L2]
    have hsq_sum :
        (∑ i : Fin M, ‖(WithLp.toLp 2 (π.realizeAt Real.sigmoid rfl rfl x.ofLp) - f x) i‖ ^ 2) <
          ε ^ 2 := by
      have hterm_lt : ∀ i : Fin M,
          ‖(WithLp.toLp 2 (π.realizeAt Real.sigmoid rfl rfl x.ofLp) - f x) i‖ ^ 2 < δ ^ 2 := by
        intro i
        have hlt := happrox i x hx
        rw [← heval i] at hlt
        change |(π.realizeAt Real.sigmoid rfl rfl x.ofLp i) - (f x).ofLp i| < δ at hlt
        rw [Real.norm_eq_abs, sq_abs, sq_lt_sq, abs_of_pos hδ_pos]
        exact hlt
      calc
        ∑ i : Fin M, ‖(WithLp.toLp 2 (π.realizeAt Real.sigmoid rfl rfl x.ofLp) - f x) i‖ ^ 2
            < ∑ _i : Fin M, δ ^ 2 := Finset.sum_lt_sum_of_nonempty
              ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩ fun i _ ↦ hterm_lt i
        _ = (M : ℝ) * δ ^ 2 := by simp
        _ ≤ (Real.sqrt M) ^ 2 * δ ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg M)]
        _ = (Real.sqrt M * δ) ^ 2 := by ring
        _ ≤ ε ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          calc
            Real.sqrt M * δ = (Real.sqrt M / (Real.sqrt M + 1)) * ε := by dsimp [δ]; ring
            _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
              (div_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) (by positivity)) hε.le
            _ = ε := one_mul ε
    exact (Real.sqrt_lt' hε).2 hsq_sum

/-- **Theorem (`thm:optimal_policy`, Part 3 — Neural policy approximation)**: assuming a continuous
`ε`-optimal policy `θ_star : EuclideanSpace ℝ (Fin d) → SplitStrategy n Kmax` on compact
`Λ ⊆ EuclideanSpace ℝ (Fin d)` (`main.tex:2156`), for any `δ > 0` and slack `η > 0` there exists
a `Real.sigmoid`-activated depth-2 `NeuralNetwork.ANN` `π` such that `‖π(x) - ι(θ_star x)‖ < δ`
uniformly on `Λ` and the decoded strategy `decodeStrategy (π(x))` is `(ε + η)`-optimal uniformly
on `Λ`. -/
theorem thm_optimal_policy_neural_of_continuous {d d_pde n Kmax : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {τ_min τ_max : ℝ} (hn : 0 < n) (hτ_min : 0 < τ_min) (hτ_le : τ_min ≤ τ_max)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (hΛ : IsCompact Λ)
    (Φhat : Fin n → EuclideanSpace ℝ (Fin d) → ℝ → TorusSobolev d_pde s → TorusSobolev d_pde s)
    (u₀ : EuclideanSpace ℝ (Fin d) → TorusSobolev d_pde s)
    (u_ref : EuclideanSpace ℝ (Fin d) → TorusL2 d_pde)
    (hΦ_cont : ∀ i : Fin n,
      ContinuousOn
        (fun q : EuclideanSpace ℝ (Fin d) × ℝ × TorusSobolev d_pde s ↦ Φhat i q.1 q.2.1 q.2.2)
        (Λ ×ˢ Set.Icc τ_min τ_max ×ˢ Set.univ))
    (hu₀_cont : ContinuousOn u₀ Λ) (huref_cont : ContinuousOn u_ref Λ)
    (θ_star : EuclideanSpace ℝ (Fin d) → SplitStrategy n Kmax)
    (hθ_mem : ∀ x ∈ Λ, θ_star x ∈ BoundedSplitStrategySet n Kmax τ_min τ_max)
    (hθ_cont : ContinuousOn (strategyRelaxEmbed n Kmax ∘ θ_star) Λ)
    {ε δ η : ℝ}
    (hθ_eps : ∀ x ∈ Λ, ∀ θ ∈ BoundedSplitStrategySet n Kmax τ_min τ_max,
      surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x (θ_star x) (u₀ x))) ≤
        surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x θ (u₀ x))) + ε)
    (hδ : 0 < δ) (hη : 0 < η) :
    ∃ (π : NeuralNetwork.ANN) (hin : π.inDim = d) (hout : π.outDim = 1 + Kmax * n + Kmax),
      π.length = 2 ∧
      ∀ x ∈ Λ,
        let z_pi := WithLp.toLp 2 (π.realizeAt Real.sigmoid hin hout x.ofLp)
        let θ_pi := decodeStrategy n Kmax τ_min τ_max hn hτ_min z_pi
        ‖z_pi - strategyRelaxEmbed n Kmax (θ_star x)‖ < δ ∧
        θ_pi ∈ BoundedSplitStrategySet n Kmax τ_min τ_max ∧
        ∀ θ ∈ BoundedSplitStrategySet n Kmax τ_min τ_max,
          surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x θ_pi (u₀ x))) <
            surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x θ (u₀ x))) + ε + η := by
  have hL_cont := continuousOn_relaxLoss n Kmax hs hn hτ_min hτ_le Λ Φhat u₀ u_ref hΦ_cont
    hu₀_cont huref_cont
  have hcomp : IsCompact (Λ ×ˢ strategyRelaxSet n Kmax τ_min τ_max) :=
    hΛ.prod (isCompact_strategyRelaxSet n Kmax hτ_min)
  obtain ⟨δ_u, hδ_u_pos, huc⟩ := Metric.uniformContinuousOn_iff.1
    (hcomp.uniformContinuousOn_of_continuous hL_cont) η hη
  let δ₀ : ℝ := min δ (min δ_u (1 / 2))
  have hδ₀_pos : 0 < δ₀ := lt_min hδ (lt_min hδ_u_pos (by norm_num))
  obtain ⟨π, hin, hout, hlen, happrox⟩ :=
    exists_singleHiddenLayerVec_sigmoid_approx_compact hΛ hθ_cont hδ₀_pos
  refine ⟨π, hin, hout, hlen, fun x hx ↦ ?_⟩
  let z_pi := WithLp.toLp 2 (π.realizeAt Real.sigmoid hin hout x.ofLp)
  let θ_pi := decodeStrategy n Kmax τ_min τ_max hn hτ_min z_pi
  have hdist_z : dist z_pi (strategyRelaxEmbed n Kmax (θ_star x)) < min δ (min δ_u (1 / 2)) := by
    dsimp only [δ₀] at happrox
    simpa [z_pi, dist_eq_norm] using happrox x hx
  have hlt_δ : ‖z_pi - strategyRelaxEmbed n Kmax (θ_star x)‖ < δ := by
    rw [← dist_eq_norm]
    exact hdist_z.trans_le (min_le_left _ _)
  have hlt_half : dist z_pi (strategyRelaxEmbed n Kmax (θ_star x)) < 1 / 2 :=
    hdist_z.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hlt_du : dist (strategyRelaxEmbed n Kmax θ_pi) (strategyRelaxEmbed n Kmax (θ_star x)) <
      δ_u := by
    have h1 := (decodeStrategy_near hn hτ_min (hθ_mem x hx) hlt_half).2.2.2
    exact h1.trans_lt (hdist_z.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hθ_pi_mem : θ_pi ∈ BoundedSplitStrategySet n Kmax τ_min τ_max :=
    decodeStrategy_mem_boundedSplitStrategySet n Kmax τ_min τ_max hn hτ_min hτ_le z_pi
  have hpair_dist :
      dist (x, strategyRelaxEmbed n Kmax θ_pi) (x, strategyRelaxEmbed n Kmax (θ_star x)) < δ_u := by
    rw [Prod.dist_eq, dist_self]
    exact max_lt hδ_u_pos hlt_du
  have hdiff_L :=
    huc (x, strategyRelaxEmbed n Kmax θ_pi) ⟨hx, θ_pi, hθ_pi_mem, rfl⟩
      (x, strategyRelaxEmbed n Kmax (θ_star x)) ⟨hx, θ_star x, hθ_mem x hx, rfl⟩ hpair_dist
  dsimp only at hdiff_L
  rw [decodeStrategy_strategyRelaxEmbed hn hτ_min hθ_pi_mem,
    decodeStrategy_strategyRelaxEmbed hn hτ_min (hθ_mem x hx), Real.dist_eq] at hdiff_L
  refine ⟨hlt_δ, hθ_pi_mem, fun θ hθ ↦ ?_⟩
  linarith [(abs_lt.1 hdiff_L).2, hθ_eps x hx θ hθ]

end VectorNeuralApproximation

end Papers.arxiv_2605_00820
end
