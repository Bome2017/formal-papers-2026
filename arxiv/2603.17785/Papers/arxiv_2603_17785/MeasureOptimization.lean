module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Del Grande, Christoph Brune,
   Marcello Carioni, "A Dual Certificate Approach to Sparsity in Infinite-Width Shallow Neural
   Networks", arXiv:2603.17785, https://arxiv.org/abs/2603.17785. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17785.MeasureSupport

/-!
# Measure-Space Optimization Problems and Hofmann Stability

Formalizes the primal inverse problems `P_0(y₀)` (hard-constrained total-variation interpolation)
and `P_λ(y)` (Tikhonov total-variation regularization) over Radon signed measures on a compact
metric space `K`, together with existence of minimizers and Hofmann's weak* convergence theorem
(Proposition `prop:hofmann`) from Section 2.1 of *A Dual Certificate Approach to Sparsity in
Infinite-Width Shallow Neural Networks* (`arXiv:2603.17785`).

## Main declarations

- **Linear operators and pre-adjoints**: `IsWeakStarToStrongContinuous`, `IsPreAdjoint`,
  `IsPreAdjoint.apply_eq_inner_dirac`.
- **Primal optimization problems**: `softObjective`, `IsSoftMinimizer`, `IsHardMinimizer`,
  `exists_isSoftMinimizer`, `exists_isHardMinimizer`.
- **Hofmann stability**: `hofmann_subseq_converges`, `hofmann_tendsto_of_unique`.

## Source correspondence

Source: `main.tex` (`arXiv:2603.17785`, Section 2.1).

- Problems `P_0(y₀)` and `P_λ(y)` — `IsHardMinimizer`, `IsSoftMinimizer`, `exists_isHardMinimizer`,
  `exists_isSoftMinimizer`.
- Proposition `prop:hofmann` — `hofmann_subseq_converges`, `hofmann_tendsto_of_unique`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2603_17785

section PrimalDefs

variable {K : Type*} [MeasurableSpace K]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Objective functional of the TV-regularized Tikhonov problem `P_λ(y)`. -/
def softObjective (K_op : RadonSignedMeasure K →ₗ[ℝ] Y) (lam : ℝ) (y : Y)
    (μ : RadonSignedMeasure K) : ℝ :=
  (1 / 2 : ℝ) * ‖K_op μ - y‖ ^ 2 + lam * ‖μ‖

theorem softObjective_def (K_op : RadonSignedMeasure K →ₗ[ℝ] Y) (lam : ℝ) (y : Y)
    (μ : RadonSignedMeasure K) :
    softObjective K_op lam y μ = (1 / 2 : ℝ) * ‖K_op μ - y‖ ^ 2 + lam * ‖μ‖ := by
  rw [softObjective]

/-- `μ` is a global minimizer of the TV-regularized problem `P_λ(y)`. -/
def IsSoftMinimizer (K_op : RadonSignedMeasure K →ₗ[ℝ] Y) (lam : ℝ) (y : Y)
    (μ : RadonSignedMeasure K) : Prop :=
  ∀ ν : RadonSignedMeasure K, softObjective K_op lam y μ ≤ softObjective K_op lam y ν

theorem isSoftMinimizer_def (K_op : RadonSignedMeasure K →ₗ[ℝ] Y) (lam : ℝ) (y : Y)
    (μ : RadonSignedMeasure K) :
    IsSoftMinimizer K_op lam y μ =
      (∀ ν : RadonSignedMeasure K, softObjective K_op lam y μ ≤ softObjective K_op lam y ν) := by
  rw [IsSoftMinimizer]

/-- `μ` is a minimizer of the hard-constrained TV interpolation problem `P_0(y₀)`. -/
def IsHardMinimizer (K_op : RadonSignedMeasure K →ₗ[ℝ] Y) (y₀ : Y)
    (μ : RadonSignedMeasure K) : Prop :=
  K_op μ = y₀ ∧ ∀ ν : RadonSignedMeasure K, K_op ν = y₀ → ‖μ‖ ≤ ‖ν‖

theorem isHardMinimizer_def (K_op : RadonSignedMeasure K →ₗ[ℝ] Y) (y₀ : Y)
    (μ : RadonSignedMeasure K) :
    IsHardMinimizer K_op y₀ μ =
      (K_op μ = y₀ ∧ ∀ ν : RadonSignedMeasure K, K_op ν = y₀ → ‖μ‖ ≤ ‖ν‖) := by
  rw [IsHardMinimizer]

end PrimalDefs

section PrimalProblems

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A linear operator `K_op : M(K) → Y` is weak*-to-strong continuous when its pullback along the
Riesz–Markov–Kakutani isometry is continuous from `WeakDual ℝ C(K, ℝ)` to the norm topology of
`Y`. -/
def IsWeakStarToStrongContinuous (K_op : RadonSignedMeasure K →ₗ[ℝ] Y) : Prop :=
  Continuous fun φ : WeakDual ℝ C(K, ℝ) ↦ K_op (signedRieszMarkovEquiv φ.toStrongDual)

theorem isWeakStarToStrongContinuous_def (K_op : RadonSignedMeasure K →ₗ[ℝ] Y) :
    IsWeakStarToStrongContinuous K_op =
      Continuous (fun φ : WeakDual ℝ C(K, ℝ) ↦ K_op (signedRieszMarkovEquiv φ.toStrongDual)) := by
  rw [IsWeakStarToStrongContinuous]

/-- A weak*-to-strong continuous operator maps weak*-convergent sequences to norm-convergent
sequences. -/
theorem IsWeakStarToStrongContinuous.tendsto {K_op : RadonSignedMeasure K →ₗ[ℝ] Y}
    (hK : IsWeakStarToStrongContinuous K_op) {μ : ℕ → RadonSignedMeasure K}
    {μ₀ : RadonSignedMeasure K} (hμ : WeakStarTendsto μ μ₀) :
    Tendsto (fun n ↦ K_op (μ n)) atTop (𝓝 (K_op μ₀)) := by
  rw [isWeakStarToStrongContinuous_def] at hK
  rw [weakStarTendsto_def] at hμ
  have h := hK.continuousAt.tendsto.comp hμ
  have hEq : ∀ ν : RadonSignedMeasure K,
      K_op (signedRieszMarkovEquiv ν.toContinuousMapDual) = K_op ν := fun ν ↦ by
    congr 1
    change signedRieszMarkovEquiv (signedRieszMarkovEquiv.symm ν) = ν
    exact signedRieszMarkovEquiv.apply_symm_apply ν
  simpa [Function.comp_def, hEq] using h

/-- Existence of a minimizer for the TV-regularized problem `P_λ(y)` whenever `λ > 0` and `K_op`
is weak*-to-strong continuous. -/
theorem exists_isSoftMinimizer {K_op : RadonSignedMeasure K →ₗ[ℝ] Y}
    (hK : IsWeakStarToStrongContinuous K_op) {lam : ℝ} (hlam : 0 < lam) (y : Y) :
    ∃ μ : RadonSignedMeasure K, IsSoftMinimizer K_op lam y μ := by
  let S := Set.range (softObjective K_op lam y)
  have hS_ne : S.Nonempty := ⟨softObjective K_op lam y 0, 0, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨μ, rfl⟩
    rw [softObjective_def]
    positivity
  let m := sInf S
  have hex : ∀ n : ℕ, ∃ μ : RadonSignedMeasure K,
      softObjective K_op lam y μ < m + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨μ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right m hpos)
    exact ⟨μ, hlt⟩
  choose μ hμ using hex
  have hbd : ∀ n, ‖μ n‖ ≤ (m + 1) / lam := by
    intro n
    have h1 : lam * ‖μ n‖ ≤ softObjective K_op lam y (μ n) := by
      rw [softObjective_def]; linarith [sq_nonneg ‖K_op (μ n) - y‖]
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact (le_div_iff₀' hlam).mpr (by linarith [hμ n])
  obtain ⟨μ₀, φ, hφ_mono, hφ_lim⟩ := exists_weakStarTendsto_subseq_of_norm_le hbd
  refine ⟨μ₀, fun ν ↦ ?_⟩
  have hK_lim : Tendsto (fun k ↦ (1 / 2 : ℝ) * ‖K_op (μ (φ k)) - y‖ ^ 2) atTop
      (𝓝 ((1 / 2 : ℝ) * ‖K_op μ₀ - y‖ ^ 2)) := by
    have h1 := (hK.tendsto hφ_lim).sub_const y
    exact ((h1.norm.pow 2).const_mul (1 / 2 : ℝ))
  have hm_le_ν : m ≤ softObjective K_op lam y ν := csInf_le hS_bdd ⟨ν, rfl⟩
  suffices hμ₀ : softObjective K_op lam y μ₀ ≤ m from hμ₀.trans hm_le_ν
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1 : ∀ᶠ k in atTop,
      (1 / 2 : ℝ) * ‖K_op μ₀ - y‖ ^ 2 - ε / 2 ≤ (1 / 2 : ℝ) * ‖K_op (μ (φ k)) - y‖ ^ 2 := by
    have hmem : Set.Ioi ((1 / 2 : ℝ) * ‖K_op μ₀ - y‖ ^ 2 - ε / 2) ∈
        𝓝 ((1 / 2 : ℝ) * ‖K_op μ₀ - y‖ ^ 2) :=
      Ioi_mem_nhds (by linarith)
    filter_upwards [hK_lim.eventually hmem] with k hk
    exact le_of_lt hk
  have h2 : ∀ᶠ k in atTop, 1 / ((φ k : ℝ) + 1) ≤ ε / 2 := by
    have hφ_top : Tendsto (fun k ↦ (φ k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
    have h0 : Tendsto (fun k ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hφ_top.atTop_add tendsto_const_nhds)
    filter_upwards [h0.eventually (Iio_mem_nhds (half_pos hε))] with k hk
    exact le_of_lt hk
  have hnorm_ev : ∀ᶠ k in atTop,
      ‖(μ ∘ φ) k‖ ≤ (m + ε - (1 / 2 : ℝ) * ‖K_op μ₀ - y‖ ^ 2) / lam := by
    filter_upwards [h1, h2] with k hk1 hk2
    dsimp only [Function.comp_apply]
    have hk3 := hμ (φ k)
    rw [softObjective_def] at hk3
    rw [le_div_iff₀' hlam]
    linarith
  have hnorm_lim := norm_le_of_weakStarTendsto_of_eventually_le hφ_lim hnorm_ev
  rw [softObjective_def]
  have := (le_div_iff₀' hlam).mp hnorm_lim
  linarith

/-- Existence of a minimizer for the hard-constrained interpolation problem `P_0(y₀)` whenever the
constraint `K_op μ = y₀` is feasible. -/
theorem exists_isHardMinimizer {K_op : RadonSignedMeasure K →ₗ[ℝ] Y}
    (hK : IsWeakStarToStrongContinuous K_op) {y₀ : Y}
    (hfeas : ∃ μ : RadonSignedMeasure K, K_op μ = y₀) :
    ∃ μ : RadonSignedMeasure K, IsHardMinimizer K_op y₀ μ := by
  let S := {r : ℝ | ∃ μ : RadonSignedMeasure K, K_op μ = y₀ ∧ r = ‖μ‖}
  have hS_ne : S.Nonempty := by
    obtain ⟨μ, hμ⟩ := hfeas; exact ⟨‖μ‖, μ, hμ, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩; rintro _ ⟨μ, _, rfl⟩; exact norm_nonneg μ
  let m := sInf S
  have hex : ∀ n : ℕ, ∃ μ : RadonSignedMeasure K,
      K_op μ = y₀ ∧ ‖μ‖ < m + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨μ, hKμ, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right m hpos)
    exact ⟨μ, hKμ, hlt⟩
  choose μ hKμ hnorm using hex
  have hbd : ∀ n, ‖μ n‖ ≤ m + 1 := fun n ↦ by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith [hnorm n]
  obtain ⟨μ₀, φ, hφ_mono, hφ_lim⟩ := exists_weakStarTendsto_subseq_of_norm_le hbd
  refine ⟨μ₀, ?_, fun ν hKν ↦ ?_⟩
  · have hlim : Tendsto (fun k ↦ K_op (μ (φ k))) atTop (𝓝 (K_op μ₀)) := hK.tendsto hφ_lim
    have hconst : (fun k ↦ K_op (μ (φ k))) = fun _ ↦ y₀ := funext fun k ↦ hKμ (φ k)
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · have hm_le : m ≤ ‖ν‖ := csInf_le hS_bdd ⟨ν, hKν, rfl⟩
    suffices hμ₀ : ‖μ₀‖ ≤ m from hμ₀.trans hm_le
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h2 : ∀ᶠ k in atTop, 1 / ((φ k : ℝ) + 1) ≤ ε := by
      have hφ_top : Tendsto (fun k ↦ (φ k : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
      have h0 : Tendsto (fun k ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hφ_top.atTop_add tendsto_const_nhds)
      filter_upwards [h0.eventually (Iio_mem_nhds hε)] with k hk
      exact le_of_lt hk
    refine norm_le_of_weakStarTendsto_of_eventually_le hφ_lim ?_
    filter_upwards [h2] with k hk
    dsimp only [Function.comp_apply]
    linarith [hnorm (φ k)]

/-- **Hofmann stability (subsequential convergence)** (Proposition `prop:hofmann`):
if `K_op μ = y₀` is feasible, `ζ_n → 0`, `λ_n → 0⁺`, and `‖ζ_n‖² / λ_n → 0`, then any sequence
`μ_n` of minimizers of `P_{λ_n}(y₀ + ζ_n)` admits a weak*-convergent subsequence, and every
weak*-convergent subsequence converges to a minimizer of `P_0(y₀)`. -/
theorem hofmann_subseq_converges {K_op : RadonSignedMeasure K →ₗ[ℝ] Y}
    (hK : IsWeakStarToStrongContinuous K_op) {y₀ : Y}
    (hfeas : ∃ μ : RadonSignedMeasure K, K_op μ = y₀)
    {ζ : ℕ → Y} {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n)
    (hζ_lim : Tendsto (fun n ↦ ‖ζ n‖) atTop (𝓝 0))
    (hlam_lim : Tendsto lam atTop (𝓝 0))
    (hratio_lim : Tendsto (fun n ↦ ‖ζ n‖ ^ 2 / lam n) atTop (𝓝 0))
    {μ : ℕ → RadonSignedMeasure K}
    (hmin : ∀ n, IsSoftMinimizer K_op (lam n) (y₀ + ζ n) (μ n)) :
    (∃ (μ_lim : RadonSignedMeasure K) (φ : ℕ → ℕ),
        StrictMono φ ∧ WeakStarTendsto (μ ∘ φ) μ_lim) ∧
      ∀ (μ_lim : RadonSignedMeasure K) (φ : ℕ → ℕ),
        StrictMono φ → WeakStarTendsto (μ ∘ φ) μ_lim → IsHardMinimizer K_op y₀ μ_lim := by
  have hcomp_bound : ∀ (ν : RadonSignedMeasure K), K_op ν = y₀ → ∀ n,
      (1 / 2 : ℝ) * ‖K_op (μ n) - (y₀ + ζ n)‖ ^ 2 + lam n * ‖μ n‖ ≤
        (1 / 2 : ℝ) * ‖ζ n‖ ^ 2 + lam n * ‖ν‖ := by
    intro ν hKν n
    have h := hmin n ν
    rw [softObjective_def, softObjective_def, hKν] at h
    have hsub : y₀ - (y₀ + ζ n) = -ζ n := by abel
    rw [hsub, norm_neg] at h
    exact h
  have hnorm_bound : ∀ (ν : RadonSignedMeasure K), K_op ν = y₀ → ∀ n,
      ‖μ n‖ ≤ ‖ν‖ + (1 / 2 : ℝ) * (‖ζ n‖ ^ 2 / lam n) := by
    intro ν hKν n
    have h := hcomp_bound ν hKν n
    have h1 : lam n * ‖μ n‖ ≤ (1 / 2 : ℝ) * ‖ζ n‖ ^ 2 + lam n * ‖ν‖ := by
      linarith [sq_nonneg ‖K_op (μ n) - (y₀ + ζ n)‖]
    have hpos := hlam_pos n
    have h2 : ‖μ n‖ ≤ ((1 / 2 : ℝ) * ‖ζ n‖ ^ 2 + lam n * ‖ν‖) / lam n :=
      (le_div_iff₀' hpos).mpr h1
    have h3 : ((1 / 2 : ℝ) * ‖ζ n‖ ^ 2 + lam n * ‖ν‖) / lam n =
        ‖ν‖ + (1 / 2 : ℝ) * (‖ζ n‖ ^ 2 / lam n) := by
      field_simp [hpos.ne']
      ring
    linarith
  constructor
  · obtain ⟨ν₀, hKν₀⟩ := hfeas
    have hratio_bdd : ∃ C, ∀ n, ‖ζ n‖ ^ 2 / lam n ≤ C := by
      obtain ⟨C, hC⟩ := hratio_lim.isBoundedUnder_le
      obtain ⟨N, hN⟩ := eventually_atTop.mp hC
      let M := max C (Finset.sup' (Finset.range (N + 1))
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun k ↦ ‖ζ k‖ ^ 2 / lam k))
      refine ⟨M, fun n ↦ ?_⟩
      by_cases hn : N ≤ n
      · exact (hN n hn).trans (le_max_left _ _)
      · exact (Finset.le_sup' (fun k ↦ ‖ζ k‖ ^ 2 / lam k)
          (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    obtain ⟨C, hC⟩ := hratio_bdd
    exact exists_weakStarTendsto_subseq_of_norm_le (R := ‖ν₀‖ + (1 / 2 : ℝ) * C) fun n ↦
      (hnorm_bound ν₀ hKν₀ n).trans (by linarith [hC n])
  · intro μ_lim φ hφ_mono hφ_lim
    obtain ⟨ν₀, hKν₀⟩ := hfeas
    have hK_lim : Tendsto (fun k ↦ K_op (μ (φ k))) atTop (𝓝 (K_op μ_lim)) := hK.tendsto hφ_lim
    have hres_lim : Tendsto (fun k ↦ ‖K_op (μ (φ k)) - (y₀ + ζ (φ k))‖ ^ 2) atTop (𝓝 0) := by
      have htop : Tendsto (fun k ↦ ‖ζ (φ k)‖ ^ 2 + 2 * lam (φ k) * ‖ν₀‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ ‖ζ (φ k)‖ ^ 2) atTop (𝓝 (0 ^ 2)) :=
          (hζ_lim.comp hφ_mono.tendsto_atTop).pow 2
        have h2 : Tendsto (fun k ↦ 2 * lam (φ k) * ‖ν₀‖) atTop (𝓝 (2 * 0 * ‖ν₀‖)) :=
          ((hlam_lim.comp hφ_mono.tendsto_atTop).const_mul 2).mul_const ‖ν₀‖
        simpa using h1.add h2
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) htop
      have h := hcomp_bound ν₀ hKν₀ (φ k)
      have hnn : 0 ≤ lam (φ k) * ‖μ (φ k)‖ := mul_nonneg (hlam_pos _).le (norm_nonneg _)
      linarith
    have hKμ_eq : K_op μ_lim = y₀ := by
      have hnorm_diff : Tendsto (fun k ↦ ‖K_op (μ (φ k)) - (y₀ + ζ (φ k))‖) atTop (𝓝 0) := by
        simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hres_lim.sqrt
      have hsub_lim : Tendsto (fun k ↦ K_op (μ (φ k)) - (y₀ + ζ (φ k))) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_diff
      have hζ_vec : Tendsto (fun k ↦ ζ (φ k)) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (hζ_lim.comp hφ_mono.tendsto_atTop)
      have h2 : Tendsto (fun k ↦ (K_op (μ (φ k)) - (y₀ + ζ (φ k))) + (y₀ + ζ (φ k)))
          atTop (𝓝 (0 + (y₀ + 0))) :=
        hsub_lim.add (tendsto_const_nhds.add hζ_vec)
      have h2' : Tendsto (fun k ↦ K_op (μ (φ k))) atTop (𝓝 y₀) := by
        simpa using h2
      exact tendsto_nhds_unique hK_lim h2'
    refine ⟨hKμ_eq, fun ν hKν ↦ ?_⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hrφ : Tendsto (fun k ↦ (1 / 2 : ℝ) * (‖ζ (φ k)‖ ^ 2 / lam (φ k))) atTop (𝓝 0) := by
      simpa using (hratio_lim.comp hφ_mono.tendsto_atTop).const_mul (1 / 2 : ℝ)
    refine norm_le_of_weakStarTendsto_of_eventually_le hφ_lim ?_
    filter_upwards [hrφ.eventually (Iio_mem_nhds hε)] with k hk
    dsimp only [Function.comp_apply]
    linarith [hnorm_bound ν hKν (φ k)]

/-- **Hofmann stability (full-sequence convergence under uniqueness)** (Proposition `prop:hofmann`):
if `P_0(y₀)` has a unique minimizer `μ₀`, then the entire sequence `μ_n` converges weak* to `μ₀`. -/
theorem hofmann_tendsto_of_unique {K_op : RadonSignedMeasure K →ₗ[ℝ] Y}
    (hK : IsWeakStarToStrongContinuous K_op) {y₀ : Y} {μ₀ : RadonSignedMeasure K}
    (huniq : ∀ μ, IsHardMinimizer K_op y₀ μ ↔ μ = μ₀)
    {ζ : ℕ → Y} {lam : ℕ → ℝ} (hlam_pos : ∀ n, 0 < lam n)
    (hζ_lim : Tendsto (fun n ↦ ‖ζ n‖) atTop (𝓝 0))
    (hlam_lim : Tendsto lam atTop (𝓝 0))
    (hratio_lim : Tendsto (fun n ↦ ‖ζ n‖ ^ 2 / lam n) atTop (𝓝 0))
    {μ : ℕ → RadonSignedMeasure K}
    (hmin : ∀ n, IsSoftMinimizer K_op (lam n) (y₀ + ζ n) (μ n)) :
    WeakStarTendsto μ μ₀ := by
  have hfeas : ∃ ν, K_op ν = y₀ := ⟨μ₀, ((huniq μ₀).mpr rfl).1⟩
  rw [weakStarTendsto_iff]
  intro f
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex : ∀ k : ℕ, ∃ n ≥ k, ε ≤ dist ((μ n).toContinuousMapDual f) (μ₀.toContinuousMapDual f) :=
    hfreq
  have hsub : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, ε ≤ dist ((μ (φ k)).toContinuousMapDual f) (μ₀.toContinuousMapDual f) := by
    let step : ℕ → ℕ := fun m ↦ (hex (m + 1)).choose
    let φ : ℕ → ℕ := Nat.rec (hex 0).choose (fun _ prev ↦ step prev)
    refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ ?_⟩
    · exact Nat.lt_of_succ_le (hex (φ k + 1)).choose_spec.1
    · cases k with
      | zero => exact (hex 0).choose_spec.2
      | succ k => exact (hex (φ k + 1)).choose_spec.2
  obtain ⟨φ, hφ_mono, hφ_far⟩ := hsub
  have hhof := hofmann_subseq_converges hK hfeas
    (fun k ↦ hlam_pos (φ k))
    (hζ_lim.comp hφ_mono.tendsto_atTop)
    (hlam_lim.comp hφ_mono.tendsto_atTop)
    (hratio_lim.comp hφ_mono.tendsto_atTop)
    (fun k ↦ hmin (φ k))
  obtain ⟨μ_lim, ψ, hψ_mono, hψ_lim⟩ := hhof.1
  have hμ_min : IsHardMinimizer K_op y₀ μ_lim := hhof.2 μ_lim ψ hψ_mono hψ_lim
  have hμ_eq : μ_lim = μ₀ := (huniq μ_lim).mp hμ_min
  subst hμ_eq
  have hconv := weakStarTendsto_iff.mp hψ_lim f
  rw [Metric.tendsto_atTop] at hconv
  obtain ⟨N, hN⟩ := hconv ε hε
  have h1 := hN N le_rfl
  dsimp only [Function.comp_apply] at h1
  linarith [h1, hφ_far (ψ N)]

end PrimalProblems

section PreAdjoint

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Pre-adjoint relation `⟨K μ, p⟩_Y = ∫_K (K_* p) dμ` between `K_op : M(K) → Y` and
`K_star : Y → C(K, ℝ)`. -/
def IsPreAdjoint (K_op : RadonSignedMeasure K →ₗ[ℝ] Y) (K_star : Y →ₗ[ℝ] C(K, ℝ)) : Prop :=
  ∀ (μ : RadonSignedMeasure K) (p : Y), ⟪K_op μ, p⟫ = μ.toContinuousMapDual (K_star p)

theorem isPreAdjoint_def (K_op : RadonSignedMeasure K →ₗ[ℝ] Y) (K_star : Y →ₗ[ℝ] C(K, ℝ)) :
    IsPreAdjoint K_op K_star =
      (∀ (μ : RadonSignedMeasure K) (p : Y), ⟪K_op μ, p⟫ = μ.toContinuousMapDual (K_star p)) := by
  rw [IsPreAdjoint]

/-- Evaluating `K_star p` at `x ∈ K` equals the inner product `⟪K_op (dirac x), p⟫`. -/
theorem IsPreAdjoint.apply_eq_inner_dirac {K_op : RadonSignedMeasure K →ₗ[ℝ] Y}
    {K_star : Y →ₗ[ℝ] C(K, ℝ)} (hAdj : IsPreAdjoint K_op K_star) (p : Y) (x : K) :
    K_star p x = ⟪K_op (RadonSignedMeasure.dirac x), p⟫ := by
  rw [isPreAdjoint_def] at hAdj
  rw [hAdj (RadonSignedMeasure.dirac x) p, RadonSignedMeasure.toContinuousMapDual_dirac]

end PreAdjoint

end Papers.arxiv_2603_17785
