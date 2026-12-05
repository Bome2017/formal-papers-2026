module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura,
"Cutoff on non-negatively curved chains without symmetric support condition",
arXiv:2609.28518 (v1), https://arxiv.org/abs/2609.28518v1.
Original paper copyright (c) 2026 Kazuki Okamura, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_28518.DiscreteCutoff
public import Papers.arxiv_2609_28518.RandomSubset

/-!
# Discrete-Time Cutoff for Lazy Random Cayley Walks on $(\mathbb{Z}/3\mathbb{Z})^d$

Formalizes Corollary 3.8 of Okamura's paper on cutoff without
symmetric support, together with an unconditional common-probability-space witness via
`MeasureTheory.Measure.infinitePi`:

1. **Lazy scaling comparison for `\eqref{eq:main-assumption}`**
   (`main_assumption_ratio_lazyKernel_le`, `main_assumption_lazyKernel`): exact transfer of the
   continuous-time main assumption from `η` to `η.lazyKernel δ` (`0 < δ < 1`) with the factor
   `(Real.sqrt (1 - δ))⁻¹ * (1 + log (1 / (1 - δ)))`.
2. **Almost-sure discrete-time cutoff for lazy random Cayley walks on $(\mathbb{Z}/3\mathbb{Z})^d$**
   (`z3dLazyRandom_cutoff`): for `δ ∈ (0, 1)`, `c > 2 * log 3`, `ρ ∈ (√(2 log 3 / c), 1)`,
   almost surely the sequence `P'_d = δ I + (1 - δ) P_{S_d}` (`d ≥ d₁`) consists of finite
   irreducible `δ`-lazy Markov chains with uniform stationary distribution and non-negative
   Bakry–Émery curvature, satisfies `\eqref{eq:main-assumption}`, exhibits continuous-time and
   discrete-time mixing cutoff, and satisfies the Chen–Saloff-Coste mixing-time ratios.
3. **Canonical common-probability-space witness** (`exists_z3dRandomSubset_lazy_cutoff`):
   realization via `Measure.infinitePi` inheriting the marginal laws from `RandomSubset`.

## Main declarations

* `Papers.arxiv_2609_28518.stationaryDist_cayleyKernel_lazyKernel`,
  `Papers.arxiv_2609_28518.main_assumption_ratio_lazyKernel_le`,
  `Papers.arxiv_2609_28518.main_assumption_lazyKernel`.
* `Papers.arxiv_2609_28518.z3dLazyRandom_cutoff`.
* `Papers.arxiv_2609_28518.exists_z3dRandomSubset_lazy_cutoff`.

## Source correspondence

* `cutoff_asym_arXiv-v1.tex` (`arXiv:2609.28518v1`), Section 3.2
  (`\label{subsec:random}`, lines 1250–1274):
  * `\label{cor:z3d-lazy}`: `main_assumption_ratio_lazyKernel_le`, `main_assumption_lazyKernel`,
    `z3dLazyRandom_cutoff`, `exists_z3dRandomSubset_lazy_cutoff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_28518

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Filter Set Finset
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

/-! ### 1. Lazy scaling comparison and transfer of `\eqref{eq:main-assumption}` -/

section LazyMainAssumptionTransfer

/-- Stationary distribution of the $\delta$-lazy Cayley kernel `(cayleyKernel S).lazyKernel δ`
(`0 ≤ δ < 1`) on a finite additive abelian group `G` is the uniform probability measure. -/
theorem stationaryDist_cayleyKernel_lazyKernel {G : Type*} [Fintype G] [AddCommGroup G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G]
    (S : Finset G) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    [IsIrreducible Measure.count ((cayleyKernel S).lazyKernel δ)] :
    @stationaryDist G _ _ _ _ ((cayleyKernel S).lazyKernel δ)
        (isMarkovKernel_lazyKernel hδ₀ hδ₁.le) ‹_› =
      uniformOn (Set.univ : Set G) := by
  let _ : IsMarkovKernel ((cayleyKernel S).lazyKernel δ) := isMarkovKernel_lazyKernel hδ₀ hδ₁.le
  exact (eq_stationaryDist_of_invariant
    ((invariant_uniformOn_cayleyKernel S).lazyKernel hδ₀ hδ₁.le)).symm

/-- Pointwise bound comparing the `\eqref{eq:main-assumption}` ratio of `η.lazyKernel δ` with that
of `η` (`0 < δ < 1`), with multiplicative factor
`(Real.sqrt (1 - δ))⁻¹ * (1 + Real.log (1 / (1 - δ)))`. -/
theorem main_assumption_ratio_lazyKernel_le
    {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (η : Kernel X X) [IsMarkovKernel η] [IsIrreducible Measure.count η]
    {π : Measure X} [IsProbabilityMeasure π] (hπ : η.Invariant π)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (ε : ℝ) :
    (returnPathBound (η.lazyKernel δ) : ℝ) ^ 2 *
        (1 + Real.log (invMinOffDiag (η.lazyKernel δ))) *
        relaxationTime (η.lazyKernel δ) π /
        Real.sqrt ((rateOneGenerator (η.lazyKernel δ)).ctmcMixingTime
          (fun x ↦ π.real {x}) (1 - ε)) ≤
      (Real.sqrt (1 - δ))⁻¹ * (1 + Real.log (1 / (1 - δ))) *
        ((returnPathBound η : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag η)) *
          relaxationTime η π /
          Real.sqrt ((rateOneGenerator η).ctmcMixingTime (fun x ↦ π.real {x}) (1 - ε))) := by
  let _ : IsMarkovKernel (η.lazyKernel δ) := isMarkovKernel_lazyKernel hδ₀.le hδ₁.le
  let _ : IsIrreducible Measure.count (η.lazyKernel δ) := isIrreducible_count_lazyKernel η hδ₁
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ₁
  have hs1δ_pos : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr h1δ
  rw [returnPathBound_lazyKernel η hδ₁, relaxationTime_lazyKernel η hπ hδ₀.le hδ₁,
    ctmcMixingTime_lazyKernel η hδ₀.le hδ₁]
  have hΔ_le := one_add_log_invMinOffDiag_lazyKernel_le η hδ₀.le hδ₁
  have hlog_lazy_nn : 0 ≤ 1 + Real.log (invMinOffDiag (η.lazyKernel δ)) := by
    linarith [Real.log_nonneg (one_le_invMinOffDiag (η.lazyKernel δ))]
  have hlog_η_nn : 0 ≤ 1 + Real.log (invMinOffDiag η) := by
    linarith [Real.log_nonneg (one_le_invMinOffDiag η)]
  have hdiv_ge : 1 ≤ 1 / (1 - δ) := (one_le_div h1δ).mpr (by linarith)
  have hlog_div_nn : 0 ≤ 1 + Real.log (1 / (1 - δ)) := by
    linarith [Real.log_nonneg hdiv_ge]
  have htrel_nn : 0 ≤ relaxationTime η π := (relaxationTime_pos hπ).le
  have hk_nn : 0 ≤ (returnPathBound η : ℝ) ^ 2 := sq_nonneg _
  have hnum_le :
      (returnPathBound η : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (η.lazyKernel δ))) *
          ((1 - δ)⁻¹ * relaxationTime η π) ≤
        (1 - δ)⁻¹ * (1 + Real.log (1 / (1 - δ))) *
          ((returnPathBound η : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag η)) *
            relaxationTime η π) := by
    calc (returnPathBound η : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (η.lazyKernel δ))) *
            ((1 - δ)⁻¹ * relaxationTime η π)
        = (1 - δ)⁻¹ * ((returnPathBound η : ℝ) ^ 2 *
            (1 + Real.log (invMinOffDiag (η.lazyKernel δ))) * relaxationTime η π) := by ring
      _ ≤ (1 - δ)⁻¹ * ((returnPathBound η : ℝ) ^ 2 *
            ((1 + Real.log (1 / (1 - δ))) * (1 + Real.log (invMinOffDiag η))) *
            relaxationTime η π) := by gcongr
      _ = (1 - δ)⁻¹ * (1 + Real.log (1 / (1 - δ))) *
            ((returnPathBound η : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag η)) *
              relaxationTime η π) := by ring
  have ht_nn :
      0 ≤ (rateOneGenerator η).ctmcMixingTime (fun x ↦ π.real {x}) (1 - ε) :=
    Matrix.ctmcMixingTime_nonneg _ _ _
  rcases eq_or_lt_of_le ht_nn with ht0 | ht_pos
  · simp [← ht0]
  · have hsqrt_div :
        Real.sqrt ((rateOneGenerator η).ctmcMixingTime (fun x ↦ π.real {x}) (1 - ε) /
            (1 - δ)) =
          Real.sqrt ((rateOneGenerator η).ctmcMixingTime (fun x ↦ π.real {x}) (1 - ε)) /
            Real.sqrt (1 - δ) :=
      Real.sqrt_div ht_nn (1 - δ)
    have hsqrt_inv : (1 - δ)⁻¹ * Real.sqrt (1 - δ) = (Real.sqrt (1 - δ))⁻¹ := by
      have hsq : 1 - δ = Real.sqrt (1 - δ) * Real.sqrt (1 - δ) := (Real.mul_self_sqrt h1δ.le).symm
      calc (1 - δ)⁻¹ * Real.sqrt (1 - δ)
          = (Real.sqrt (1 - δ) * Real.sqrt (1 - δ))⁻¹ * Real.sqrt (1 - δ) := by rw [← hsq]
        _ = (Real.sqrt (1 - δ))⁻¹ := by field_simp [hs1δ_pos.ne']
    rw [hsqrt_div]
    refine (div_le_div_of_nonneg_right hnum_le (by positivity)).trans_eq ?_
    calc ((1 - δ)⁻¹ * (1 + Real.log (1 / (1 - δ))) *
            ((returnPathBound η : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag η)) *
              relaxationTime η π)) /
          (Real.sqrt ((rateOneGenerator η).ctmcMixingTime (fun x ↦ π.real {x}) (1 - ε)) /
            Real.sqrt (1 - δ))
        = ((1 - δ)⁻¹ * Real.sqrt (1 - δ)) * (1 + Real.log (1 / (1 - δ))) *
            ((returnPathBound η : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag η)) *
              relaxationTime η π /
              Real.sqrt ((rateOneGenerator η).ctmcMixingTime (fun x ↦ π.real {x}) (1 - ε))) := by
          rw [div_div_eq_mul_div]; ring
      _ = (Real.sqrt (1 - δ))⁻¹ * (1 + Real.log (1 / (1 - δ))) *
            ((returnPathBound η : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag η)) *
              relaxationTime η π /
              Real.sqrt ((rateOneGenerator η).ctmcMixingTime (fun x ↦ π.real {x}) (1 - ε))) := by
          rw [hsqrt_inv]

/-- Transfer of `\eqref{eq:main-assumption}` from a family `(η n, π n)` to its $\delta$-lazy
counterpart `((η n).lazyKernel δ, π n)` (`0 < δ < 1`). -/
theorem main_assumption_lazyKernel
    {X : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nontrivial (X n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, DiscreteMeasurableSpace (X n)]
    {η : ∀ n, Kernel (X n) (X n)} [∀ n, IsMarkovKernel (η n)]
    [∀ n, IsIrreducible Measure.count (η n)]
    {π : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (π n)]
    (hπ : ∀ n, (η n).Invariant (π n)) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hmain : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (∀ᶠ n in atTop,
        0 < (rateOneGenerator (η n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 - ε)) ∧
      Tendsto (fun n ↦
        (returnPathBound (η n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (η n))) *
          relaxationTime (η n) (π n) /
          Real.sqrt ((rateOneGenerator (η n)).ctmcMixingTime
            (fun x ↦ (π n).real {x}) (1 - ε))) atTop (𝓝 0)) :
    ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (∀ᶠ n in atTop,
        0 < (rateOneGenerator ((η n).lazyKernel δ)).ctmcMixingTime
          (fun x ↦ (π n).real {x}) (1 - ε)) ∧
      Tendsto (fun n ↦
        (returnPathBound ((η n).lazyKernel δ) : ℝ) ^ 2 *
          (1 + Real.log (invMinOffDiag ((η n).lazyKernel δ))) *
          relaxationTime ((η n).lazyKernel δ) (π n) /
          Real.sqrt ((rateOneGenerator ((η n).lazyKernel δ)).ctmcMixingTime
            (fun x ↦ (π n).real {x}) (1 - ε))) atTop (𝓝 0) := by
  let _ : ∀ n, IsMarkovKernel ((η n).lazyKernel δ) :=
    fun n ↦ isMarkovKernel_lazyKernel hδ₀.le hδ₁.le
  let _ : ∀ n, IsIrreducible Measure.count ((η n).lazyKernel δ) :=
    fun n ↦ isIrreducible_count_lazyKernel (η n) hδ₁
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ₁
  intro ε hε
  refine ⟨?_, ?_⟩
  · filter_upwards [(hmain ε hε).1] with n hn
    rw [ctmcMixingTime_lazyKernel (η n) hδ₀.le hδ₁]
    exact div_pos hn h1δ
  · refine squeeze_zero (fun n ↦ ?_)
      (fun n ↦ main_assumption_ratio_lazyKernel_le (η n) (hπ n) hδ₀ hδ₁ ε)
      (by simpa only [mul_zero] using
        (hmain ε hε).2.const_mul ((Real.sqrt (1 - δ))⁻¹ * (1 + Real.log (1 / (1 - δ)))))
    have hlog := Real.log_nonneg (one_le_invMinOffDiag ((η n).lazyKernel δ))
    have htrel := (relaxationTime_pos ((hπ n).lazyKernel hδ₀.le hδ₁.le)).le
    positivity

end LazyMainAssumptionTransfer

/-! ### 2. Discrete-time cutoff for lazy random Cayley walks on $(\mathbb{Z}/3\mathbb{Z})^d$ -/

section ZModThreeLazyRandom

private lemma nontrivial_pi_zmod_three_of_pos {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (Fin d → ZMod 3) := by
  refine ⟨0, fun _ ↦ 1, fun h ↦ ?_⟩
  have h0 : (0 : ZMod 3) = 1 := congrFun h ⟨0, by omega⟩
  exact absurd h0 (by decide)

/-- **Corollary 3.8**: for $\delta \in (0, 1)$, $c > 2\log 3$, and
$\rho \in (\sqrt{2\log 3 / c}, 1)$, almost surely the lazy random Cayley walks
$P'_d = \delta I + (1 - \delta) P_{S_d}$ on $(\mathbb{Z}/3\mathbb{Z})^d$ ($d \ge d_1$) form a
sequence of finite irreducible $\delta$-lazy Markov chains with uniform invariant distribution,
non-negative Bakry–Émery curvature, `\eqref{eq:main-assumption}`, continuous-time and discrete-time
mixing cutoff, and the Chen–Saloff-Coste mixing-time ratios. -/
theorem z3dLazyRandom_cutoff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {δ c ρ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hc : 2 * Real.log 3 < c)
    (hρ : ρ ∈ Set.Ioo (Real.sqrt (2 * Real.log 3 / c)) 1)
    {d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (hm_le : ∀ d ≥ d₀, Nat.ceil (c * (d : ℝ)) ≤ 3 ^ d - 1)
    {S : ∀ d : ℕ, Ω → Finset (Fin d → ZMod 3)}
    (hLaw : ∀ d ≥ d₀,
      HasLaw (S d)
        (uniformOn (((Finset.univ : Finset (Fin d → ZMod 3)).erase 0).powersetCard
          (Nat.ceil (c * (d : ℝ))) : Set (Finset (Fin d → ZMod 3)))) μ) :
    ∀ᵐ ω ∂μ, ∃ d₁ ≥ d₀,
      (∀ d ≥ d₁, ω ∈ z3dGoodEvent ρ (fun k ↦ Nat.ceil (c * (k : ℝ))) S d) ∧
      let Q : ∀ n : ℕ, Kernel (Fin (d₁ + n) → ZMod 3) (Fin (d₁ + n) → ZMod 3) :=
        fun n ↦ cayleyKernel (S (d₁ + n) ω)
      let κ : ∀ n : ℕ, Kernel (Fin (d₁ + n) → ZMod 3) (Fin (d₁ + n) → ZMod 3) :=
        fun n ↦ (Q n).lazyKernel δ
      let π : ∀ n : ℕ, Measure (Fin (d₁ + n) → ZMod 3) :=
        fun n ↦ uniformOn (Set.univ : Set (Fin (d₁ + n) → ZMod 3))
      (∀ n, IsLazyChain (κ n) δ) ∧
      (∀ n, IsIrreducible Measure.count (κ n)) ∧
      (∀ n, (κ n).Invariant (π n)) ∧
      (∀ n, 0 ≤ bakryEmeryCurvature (κ n)) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
        (∀ᶠ n in atTop,
          0 < (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) (1 - ε)) ∧
        Tendsto (fun n ↦
          (returnPathBound (κ n) : ℝ) ^ 2 * (1 + Real.log (invMinOffDiag (κ n))) *
            relaxationTime (κ n) (π n) /
            Real.sqrt ((rateOneGenerator (κ n)).ctmcMixingTime
              (fun x ↦ (π n).real {x}) (1 - ε))) atTop (𝓝 0)) ∧
      HasMixingCutoff
        (fun n ε ↦ (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε) ∧
      HasDiscreteMixingCutoff (fun n ε ↦
        ((κ n).toMatrix.map NNReal.toReal).mixingTime (fun x ↦ (π n).real {x}) ε) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto (fun n ↦
          (rateOneGenerator (Q n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε /
            (((κ n).toMatrix.map NNReal.toReal).mixingTime (fun x ↦ (π n).real {x}) ε : ℝ))
          atTop (𝓝 (1 - δ))) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto (fun n ↦
          (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε /
            (((κ n).toMatrix.map NNReal.toReal).mixingTime (fun x ↦ (π n).real {x}) ε : ℝ))
          atTop (𝓝 1)) := by
  filter_upwards [z3dRandom_part2 hc hρ hd₀ hm_le hLaw] with ω
    ⟨d₁, hd₁, hgood, _, hmain_Q, _⟩
  have hd₁_pos : 1 ≤ d₁ := hd₀.trans hd₁
  let Q : ∀ n : ℕ, Kernel (Fin (d₁ + n) → ZMod 3) (Fin (d₁ + n) → ZMod 3) :=
    fun n ↦ cayleyKernel (S (d₁ + n) ω)
  let κ : ∀ n : ℕ, Kernel (Fin (d₁ + n) → ZMod 3) (Fin (d₁ + n) → ZMod 3) :=
    fun n ↦ (Q n).lazyKernel δ
  let π : ∀ n : ℕ, Measure (Fin (d₁ + n) → ZMod 3) :=
    fun n ↦ uniformOn (Set.univ : Set (Fin (d₁ + n) → ZMod 3))
  let _ : ∀ n : ℕ, Nontrivial (Fin (d₁ + n) → ZMod 3) :=
    fun n ↦ nontrivial_pi_zmod_three_of_pos (by omega)
  let _ : ∀ n : ℕ, IsProbabilityMeasure (π n) :=
    fun _ ↦ isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hQ_irr : ∀ n : ℕ, IsIrreducible Measure.count (Q n) := fun n ↦
    (z3dGoodEvent_props hρ (by omega : 1 ≤ d₁ + n) (hgood (d₁ + n) (Nat.le_add_right d₁ n))).2.2.1
  let _ : ∀ n : ℕ, IsIrreducible Measure.count (Q n) := hQ_irr
  have hπ_Q : ∀ n : ℕ, (Q n).Invariant (π n) := fun n ↦ invariant_uniformOn_cayleyKernel _
  have hlazy : ∀ n : ℕ, IsLazyChain (κ n) δ := fun n ↦ isLazyChain_lazyKernel (Q n) hδ₀.le
  have hκ_markov : ∀ n : ℕ, IsMarkovKernel (κ n) :=
    fun n ↦ isMarkovKernel_lazyKernel hδ₀.le hδ₁.le
  let _ : ∀ n : ℕ, IsMarkovKernel (κ n) := hκ_markov
  have hκ_irr : ∀ n : ℕ, IsIrreducible Measure.count (κ n) :=
    fun n ↦ isIrreducible_count_lazyKernel (Q n) hδ₁
  let _ : ∀ n : ℕ, IsIrreducible Measure.count (κ n) := hκ_irr
  have hπ_κ : ∀ n : ℕ, (κ n).Invariant (π n) := fun n ↦ (hπ_Q n).lazyKernel hδ₀.le hδ₁.le
  have hBE_κ : ∀ n : ℕ, 0 ≤ bakryEmeryCurvature (κ n) := fun n ↦
    (bakryEmeryCurvature_lazyKernel_nonneg_iff (Q n) hδ₀.le hδ₁).mpr
      (bakryEmeryCurvature_cayleyKernel_nonneg _)
  have hmain_κ := main_assumption_lazyKernel hπ_Q hδ₀ hδ₁ hmain_Q
  have hcut_ct := hasMixingCutoff_of_bakryEmeryCurvature_nonneg hπ_κ hBE_κ hmain_κ
  have hcut_dt := hasDiscreteMixingCutoff_of_bakryEmeryCurvature_nonneg
    hπ_κ hδ₀ hδ₁ hlazy hBE_κ hmain_κ
  have hcsc : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦
        (rateOneGenerator (Q n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε /
          (((κ n).toMatrix.map NNReal.toReal).mixingTime (fun x ↦ (π n).real {x}) ε : ℝ))
        atTop (𝓝 (1 - δ)) := fun ε hε ↦ by
    have h := tendsto_ctmcMixingTime_unlazyKernel_div_discreteMixingTime
      hπ_κ hδ₀ hδ₁ hlazy hBE_κ hmain_κ hε
    refine h.congr fun n ↦ ?_
    dsimp only [κ]
    rw [unlazyKernel_lazyKernel (Q n) hδ₀ hδ₁]
  have hrem : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦
        (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε /
          (((κ n).toMatrix.map NNReal.toReal).mixingTime (fun x ↦ (π n).real {x}) ε : ℝ))
        atTop (𝓝 1) := fun ε hε ↦
    tendsto_ctmcMixingTime_div_discreteMixingTime hπ_κ hδ₀ hδ₁ hlazy hBE_κ hmain_κ hε
  exact ⟨d₁, hd₁, hgood, hlazy, hκ_irr, hπ_κ, hBE_κ, hmain_κ, hcut_ct, hcut_dt, hcsc, hrem⟩

/-- Canonical common-probability-space non-vacuity witness for `\label{cor:z3d-lazy}` via
`MeasureTheory.Measure.infinitePi`. -/
theorem exists_z3dRandomSubset_lazy_cutoff {δ c ρ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hc : 2 * Real.log 3 < c) (hρ : ρ ∈ Set.Ioo (Real.sqrt (2 * Real.log 3 / c)) 1) :
    ∃ (d₀ : ℕ) (μ : Measure (∀ d : ℕ, Finset (Fin d → ZMod 3))),
      1 ≤ d₀ ∧
      (∀ d ≥ d₀, Nat.ceil (c * (d : ℝ)) ≤ 3 ^ d - 1) ∧
      IsProbabilityMeasure μ ∧
      (∀ d ≥ d₀, HasLaw (fun ω ↦ ω d)
        (uniformOn (((Finset.univ : Finset (Fin d → ZMod 3)).erase 0).powersetCard
          (Nat.ceil (c * (d : ℝ))) : Set (Finset (Fin d → ZMod 3)))) μ) ∧
      ∀ᵐ ω ∂μ, ∃ d₁ ≥ d₀,
        let Q : ∀ n : ℕ, Kernel (Fin (d₁ + n) → ZMod 3) (Fin (d₁ + n) → ZMod 3) :=
          fun n ↦ cayleyKernel (ω (d₁ + n))
        let κ : ∀ n : ℕ, Kernel (Fin (d₁ + n) → ZMod 3) (Fin (d₁ + n) → ZMod 3) :=
          fun n ↦ (Q n).lazyKernel δ
        let π : ∀ n : ℕ, Measure (Fin (d₁ + n) → ZMod 3) :=
          fun n ↦ uniformOn (Set.univ : Set (Fin (d₁ + n) → ZMod 3))
        (∀ n, IsLazyChain (κ n) δ) ∧
        (∀ n, IsIrreducible Measure.count (κ n)) ∧
        (∀ n, (κ n).Invariant (π n)) ∧
        (∀ n, 0 ≤ bakryEmeryCurvature (κ n)) ∧
        HasMixingCutoff
          (fun n ε ↦ (rateOneGenerator (κ n)).ctmcMixingTime (fun x ↦ (π n).real {x}) ε) ∧
        HasDiscreteMixingCutoff (fun n ε ↦
          ((κ n).toMatrix.map NNReal.toReal).mixingTime (fun x ↦ (π n).real {x}) ε) := by
  obtain ⟨d₀, hd₀, hm_le⟩ := exists_z3d_ceil_le_three_pow_sub_one c
  obtain ⟨μ, hμ, hLaw⟩ := exists_z3dRandomSubset_law (fun k ↦ Nat.ceil (c * (k : ℝ))) d₀ hm_le
  refine ⟨d₀, μ, hd₀, hm_le, hμ, hLaw, ?_⟩
  filter_upwards [z3dLazyRandom_cutoff hδ₀ hδ₁ hc hρ hd₀ hm_le hLaw] with
    ω ⟨d₁, hd₁, _, hlazy, hirr, hπ, hBE, _, hcut_ct, hcut_dt, _, _⟩
  exact ⟨d₁, hd₁, hlazy, hirr, hπ, hBE, hcut_ct, hcut_dt⟩

end ZModThreeLazyRandom

end Papers.arxiv_2609_28518

end
