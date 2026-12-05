module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren-Cang Li, Li Wang, Mei Yang, "An NPDo
   Approach for Tensor Block-Diagonalization", arXiv:2605.12932,
   https://arxiv.org/abs/2605.12932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12932.LOCGAcceleration

import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius

/-!
# Sufficient Ascent, Trajectory Existence, and Theorem 4.3 Convergence for LOCG-Accelerated NPDo

Formalization of the sufficient-ascent condition `\eqref{eq:accNPDo:PBTD:assume}`, constructive
exact-subproblem LOCG trajectory existence, complex transpose counterexample, and Theorem 4.3
convergence analysis for *An NPDo Approach for Tensor
Block-Diagonalization* (`arXiv:2605.12932`), proved under standard Lean axioms inside
`namespace Papers.arxiv_2605_12932`:

1. **Trace-duality gap and reduced-subproblem ascent (`accNPDoMaxGap`,
   `locg_single_mode_polar_step_ascent`, `locg_max_mode_polar_step_ascent`,
   `locg_exact_subproblem_step_ascent`)**: mode-wise trace gap `η_*(P)`, continuity, nonnegativity,
   polar-KKT characterization, and `2 η_*(P)` ascent for every reduced subproblem global maximizer.
2. **Sufficient ascent and Algorithm 3.2 trajectories (`HasAccNPDoSufficientAscent`,
   `IsExactLOCGNPDoSeq`, `exists_accNPDo_seq`, `accNPDo_transpose_errata_counterexample_complex`)**:
   constructive existence of exact LOCG trajectories satisfying `HasAccNPDoSufficientAscent` with
   `c = 2`, plus a 3-mode `2 × 2 × 2` complex Stiefel counterexample refuting the literal real
   transpose.
3. **Theorem 4.3 convergence (`accNPDo_monotone_obj`, `accNPDo_tendsto_obj`,
   `accNPDo_isPTBDPolarKKT_of_mapClusterPt`,
   `accNPDo_summable_minSingularValue_mul_sq_sinThetaFrobenius`,
   `accNPDo_summable_minSingularValue_mul_proj_residual`, `thm_accNPDo_convergence`)**:
   monotonicity and convergence of `ptbdObj`, unconditional polar-KKT/KKT stationarity at every
   cluster point, and `2m` summable `σ_min`-weighted `sin Θ` and projection-residual series.

## Main declarations

* `Papers.arxiv_2605_12932.accNPDoMaxGap`, `Papers.arxiv_2605_12932.accNPDoMaxGap_eq_zero_iff`,
  `Papers.arxiv_2605_12932.continuous_accNPDoMaxGap`.
* `Papers.arxiv_2605_12932.locg_single_mode_polar_step_ascent`,
  `Papers.arxiv_2605_12932.locg_max_mode_polar_step_ascent`,
  `Papers.arxiv_2605_12932.locg_exact_subproblem_step_ascent`.
* `Papers.arxiv_2605_12932.HasAccNPDoSufficientAscent`,
  `Papers.arxiv_2605_12932.IsExactLOCGNPDoSeq`, `Papers.arxiv_2605_12932.exists_accNPDo_seq`,
  `Papers.arxiv_2605_12932.accNPDo_transpose_errata_counterexample_complex`.
* `Papers.arxiv_2605_12932.accNPDo_monotone_obj`, `Papers.arxiv_2605_12932.accNPDo_tendsto_obj`,
  `Papers.arxiv_2605_12932.accNPDo_summable_maxGap`,
  `Papers.arxiv_2605_12932.accNPDo_isPTBDPolarKKT_of_mapClusterPt`,
  `Papers.arxiv_2605_12932.accNPDo_isPTBDKKT_of_mapClusterPt`,
  `Papers.arxiv_2605_12932.accNPDo_summable_minSingularValue_mul_sq_sinThetaFrobenius`,
  `Papers.arxiv_2605_12932.accNPDo_summable_minSingularValue_mul_proj_residual`,
  `Papers.arxiv_2605_12932.thm_accNPDo_convergence`.

## Source correspondence

- `NPDo4TensorV2.tex` (`arXiv:2605.12932`), Section 3.2
  (Algorithm `\label{alg:accNPDo:PBTD}`) and Section 4.2 (`\eqref{eq:accNPDo:PBTD:assume}`,
  lines 1621--1630, and Theorem `\label{thm:cvg4SCF4accNPDo-GS:PBTD}` with
  `\eqref{eq:cvg4SCF4accNPDo-GS:BTSVD:series-1a}`--`\eqref{eq:cvg4SCF4accNPDo-GS:BTSVD:series-2a}`).

## Formalization Notes

- In `\eqref{eq:accNPDo:PBTD:assume}` (line 1607) and line 1703, the real-matrix transpose
  `[P_ℓ^{(j)}]^{\mathrm{T}}` is written instead of the complex conjugate transpose
  `[P_ℓ^{(j)}]^{\mathrm{H}}` (and real part `\Re \tr`); `accNPDoMaxGap` uses `RCLike.re ∘ trace`
  with `(P ℓ)ᴴ`, and `accNPDo_transpose_errata_counterexample_complex` proves no `c > 0`
  sufficient-ascent step exists under the literal transpose on 3-mode `2 × 2 × 2` factors in
  `St(1, 2) ⊂ ℂ²`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2605_12932

open Filter Matrix Topology
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

section LOCGConvergence

variable {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} {n k : Fin m → ℕ}

/-- Maximum mode-wise trace-duality gap `η_*(P) = max_ℓ (‖ℋ_ℓ(P)‖_1 - re tr(P_ℓᴴ ℋ_ℓ(P)))`. -/
noncomputable def accNPDoMaxGap (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (hm : 1 ≤ m) (P : FactorTuple 𝕜 n k) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun ℓ ↦
    Matrix.schattenNorm 1 (ptbdScaledGrad B b hk P ℓ) -
      RCLike.re ((P ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ).trace

/-- Definitional expansion of `accNPDoMaxGap`. -/
theorem accNPDoMaxGap_def (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (hm : 1 ≤ m) (P : FactorTuple 𝕜 n k) :
    accNPDoMaxGap B b hk hm P =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun ℓ ↦
        Matrix.schattenNorm 1 (ptbdScaledGrad B b hk P ℓ) -
          RCLike.re ((P ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ).trace := Eq.refl _

theorem le_accNPDoMaxGap (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (hm : 1 ≤ m) (P : FactorTuple 𝕜 n k) (ℓ : Fin m) :
    Matrix.schattenNorm 1 (ptbdScaledGrad B b hk P ℓ) -
        RCLike.re ((P ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ).trace ≤
      accNPDoMaxGap B b hk hm P :=
  Finset.le_sup' (f := fun d ↦ Matrix.schattenNorm 1 (ptbdScaledGrad B b hk P d) -
    RCLike.re ((P d)ᴴ * ptbdScaledGrad B b hk P d).trace) (Finset.mem_univ ℓ)

theorem exists_eq_accNPDoMaxGap (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (hm : 1 ≤ m) (P : FactorTuple 𝕜 n k) :
    ∃ ℓ : Fin m,
      Matrix.schattenNorm 1 (ptbdScaledGrad B b hk P ℓ) -
          RCLike.re ((P ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ).trace =
        accNPDoMaxGap B b hk hm P := by
  obtain ⟨ℓ, _, hℓ⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
    fun d : Fin m ↦ Matrix.schattenNorm 1 (ptbdScaledGrad B b hk P d) -
      RCLike.re ((P d)ᴴ * ptbdScaledGrad B b hk P d).trace
  exact ⟨ℓ, hℓ.symm⟩

/-- On `stiefelTupleSet 𝕜 n k`, `accNPDoMaxGap` is nonnegative. -/
theorem accNPDoMaxGap_nonneg (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (hm : 1 ≤ m) {P : FactorTuple 𝕜 n k}
    (hP : P ∈ stiefelTupleSet 𝕜 n k) : 0 ≤ accNPDoMaxGap B b hk hm P :=
  (sub_nonneg.mpr <| Matrix.re_trace_conjTranspose_mul_le_schattenNorm_one
    (mem_stiefelTupleSet_iff.mp hP ⟨0, hm⟩) _).trans (le_accNPDoMaxGap B b hk hm P ⟨0, hm⟩)

/-- On `stiefelTupleSet 𝕜 n k`, `accNPDoMaxGap B b hk hm P = 0 ↔ IsPTBDPolarKKT B b hk P`. -/
theorem accNPDoMaxGap_eq_zero_iff (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (hm : 1 ≤ m) {P : FactorTuple 𝕜 n k}
    (hP : P ∈ stiefelTupleSet 𝕜 n k) :
    accNPDoMaxGap B b hk hm P = 0 ↔ IsPTBDPolarKKT B b hk P := by
  rw [show accNPDoMaxGap B b hk hm P = 0 ↔ accNPDoMaxGap B b hk hm P ≤ 0 from
    ⟨le_of_eq, fun h ↦ le_antisymm h (accNPDoMaxGap_nonneg B b hk hm hP)⟩,
    accNPDoMaxGap_def, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_true_left, isPTBDPolarKKT_iff]
  refine forall_congr' fun ℓ ↦ ?_
  have hle := Matrix.re_trace_conjTranspose_mul_le_schattenNorm_one
    (mem_stiefelTupleSet_iff.mp hP ℓ) (ptbdScaledGrad B b hk P ℓ)
  rw [← Matrix.re_trace_conjTranspose_mul_eq_schattenNorm_one_iff
    (mem_stiefelTupleSet_iff.mp hP ℓ) (ptbdScaledGrad B b hk P ℓ)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma continuous_schattenNorm_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] :
    Continuous (Matrix.schattenNorm 1 : Matrix α β 𝕜 → ℝ) := by
  open scoped Matrix.Norms.Frobenius in
  have hbound : ∀ M : Matrix α β 𝕜, Matrix.schattenNorm 1 M ≤ Fintype.card β * ‖M‖ := fun M ↦ by
    rw [Matrix.schattenNorm_one]
    calc (∑ i : Fin (Fintype.card β), M.toEuclideanLin.singularValues i)
        ≤ ∑ _ : Fin (Fintype.card β), ‖M‖ := Finset.sum_le_sum fun i _ ↦ by
          have hsq : M.toEuclideanLin.singularValues i ^ 2 ≤ ‖M‖ ^ 2 := by
            calc M.toEuclideanLin.singularValues i ^ 2
                ≤ ∑ j : Fin (Fintype.card β),
                    M.toEuclideanLin.singularValues j.1 ^ 2 :=
                  Finset.single_le_sum (f := fun j : Fin (Fintype.card β) ↦
                      M.toEuclideanLin.singularValues j.1 ^ 2)
                    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
              _ = Matrix.schattenNorm 2 M ^ 2 := (Matrix.schattenNorm_two_sq M).symm
              _ = RCLike.re (Mᴴ * M).trace :=
                  Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul M
              _ = ‖M‖ ^ 2 := (matrix_frobenius_norm_sq_eq_re_trace M).symm
          have hsqrt := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (M.toEuclideanLin.singularValues_nonneg i),
            Real.sqrt_sq (norm_nonneg M)] at hsqrt
      _ = Fintype.card β * ‖M‖ := by simp
  open scoped Matrix.Norms.Frobenius in
  have hlip : ∀ A B : Matrix α β 𝕜,
      |Matrix.schattenNorm 1 A - Matrix.schattenNorm 1 B| ≤ Fintype.card β * ‖A - B‖ :=
    fun A B ↦ by
      have h1 : Matrix.schattenNorm 1 A - Matrix.schattenNorm 1 B ≤
          Matrix.schattenNorm 1 (A - B) := by
        have := Matrix.schattenNorm_add_le (p := 1) le_rfl B (A - B)
        rw [add_sub_cancel] at this; linarith
      have h2 : Matrix.schattenNorm 1 B - Matrix.schattenNorm 1 A ≤
          Matrix.schattenNorm 1 (A - B) := by
        have := Matrix.schattenNorm_add_le (p := 1) le_rfl A ((-1 : 𝕜) • (A - B))
        have hsm := Matrix.schattenNorm_smul (p := 1) zero_lt_one (-1 : 𝕜) (A - B)
        rw [norm_neg, norm_one, one_mul] at hsm
        rw [show A + (-1 : 𝕜) • (A - B) = B by ext; simp, hsm] at this; linarith
      exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans (hbound (A - B))
  open scoped Matrix.Norms.Frobenius in
  have hlip_with :
      LipschitzWith (Fintype.card β : NNReal) (Matrix.schattenNorm 1 : Matrix α β 𝕜 → ℝ) :=
    LipschitzWith.of_dist_le_mul fun A B ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      simpa using hlip A B
  exact hlip_with.continuous

private lemma continuous_finset_sup' {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    simp_rw [Finset.sup'_cons hne]
    exact (hf a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Continuity of `accNPDoMaxGap` on `FactorTuple 𝕜 n k`. -/
theorem continuous_accNPDoMaxGap (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (hm : 1 ≤ m) :
    Continuous (accNPDoMaxGap B b hk hm) := by
  refine continuous_finset_sup' _ fun ℓ _ ↦ ?_
  have hsch := continuous_schattenNorm_one.comp (continuous_ptbdScaledGrad B b hk ℓ)
  have hmul := (continuous_apply ℓ).matrix_conjTranspose.matrix_mul
    (continuous_ptbdScaledGrad B b hk ℓ)
  exact hsch.sub (RCLike.continuous_re.comp ((continuous_id.matrix_trace).comp hmul))

private lemma real_two_smul_matrix {α β : Type*} (M : Matrix α β 𝕜) :
    (2 : ℝ) • M = (2 : 𝕜) • M := by
  ext i j
  rw [Matrix.smul_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜) (2 : ℝ) (M i j),
    smul_eq_mul, smul_eq_mul, RCLike.ofReal_ofNat]

private lemma isUnitaryPolarFactor_two_smul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {H P : Matrix α β 𝕜} (h : H.IsUnitaryPolarFactor P) :
    ((2 : 𝕜) • H).IsUnitaryPolarFactor P := by
  obtain ⟨hP, Λ, hΛ, hH⟩ := h
  refine ⟨hP, (2 : ℝ) • Λ, hΛ.smul (by positivity), ?_⟩
  rw [← real_two_smul_matrix H, hH, Matrix.mul_smul]

/-- Single-mode polar update on mode `ℓ` of the reduced LOCG problem from `Y₀` increases `ptbdObj`
by at least `2 * (‖ℋ_ℓ(P)‖_1 - re tr(P_ℓᴴ ℋ_ℓ(P)))`. -/
theorem locg_single_mode_polar_step_ascent (hm : 1 ≤ m) {n_hat r_prev : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (P : FactorTuple 𝕜 n k)
    {W_prev : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (r_prev ℓ)) 𝕜}
    {hkn : ∀ ℓ, k ℓ ≤ n_hat ℓ} {S : FactorTuple 𝕜 n n_hat}
    (hS : ∀ ℓ, IsLOCGBasis (P ℓ) (ptbdResidual B b hk P ℓ) (W_prev ℓ) (hkn ℓ) (S ℓ))
    (ℓ : Fin m) :
    ∃ Y_step ∈ stiefelTupleSet 𝕜 n_hat k,
      ptbdObj B b hk P +
          2 * (Matrix.schattenNorm 1 (ptbdScaledGrad B b hk P ℓ) -
            RCLike.re ((P ℓ)ᴴ * ptbdScaledGrad B b hk P ℓ).trace) ≤
        ptbdObj (locgReducedTensor B S) b hk Y_step := by
  classical
  let B_red := locgReducedTensor B S
  let Y₀ : FactorTuple 𝕜 n_hat k := fun d ↦ locgInitFactor 𝕜 (hkn d)
  let H_red := ptbdScaledGrad B_red b hk Y₀ ℓ
  obtain ⟨Y_pol, hpol⟩ := Matrix.exists_isUnitaryPolarFactor (by simpa using hkn ℓ) H_red
  let Y_step : FactorTuple 𝕜 n_hat k := Function.update Y₀ ℓ Y_pol
  have hY_mem : Y_step ∈ stiefelTupleSet 𝕜 n_hat k := mem_stiefelTupleSet_iff.mpr fun d ↦ by
    by_cases hd : d = ℓ
    · subst hd; simpa [Y_step] using hpol.isUnitaryCols
    · simpa [Y_step, hd, Y₀] using isUnitaryCols_locgInitFactor 𝕜 (hkn d)
  refine ⟨Y_step, hY_mem, ?_⟩
  have hoff : ∀ d : Fin m, d ≠ ℓ → Y₀ d = Y_step d := fun d hd ↦ by
    simp [Y_step, Function.update_of_ne hd]
  have hgram : modeGram B_red b hk Y_step ℓ = modeGram B_red b hk Y₀ ℓ :=
    funext fun s ↦ (modeGram_congr_off B_red b hk hoff s).symm
  have hobj₀ : ptbdObj B b hk P = Matrix.coupledTraceObj (modeGram B_red b hk Y₀ ℓ)
      (fun s ↦ blockColSelector 𝕜 (b ℓ) (hk ℓ) s) (Y₀ ℓ) := by
    rw [← locg_mul_initFactor_eq hS, ← ptbdObj_locgReducedTensor B b hk S Y₀,
      ptbdObj_eq_coupledTraceObj hm B_red b hk Y₀ ℓ]
  have hstep_self : Y_step ℓ = Y_pol := Function.update_self ℓ Y_pol Y₀
  have hobj_step : ptbdObj B_red b hk Y_step = Matrix.coupledTraceObj (modeGram B_red b hk Y₀ ℓ)
      (fun s ↦ blockColSelector 𝕜 (b ℓ) (hk ℓ) s) Y_pol := by
    rw [ptbdObj_eq_coupledTraceObj hm B_red b hk Y_step ℓ, hgram, hstep_self]
  have hgrad_eq : Matrix.coupledTraceGrad (modeGram B_red b hk Y₀ ℓ)
      (fun s ↦ blockColSelector 𝕜 (b ℓ) (hk ℓ) s) (Y₀ ℓ) = (2 : 𝕜) • H_red :=
    (two_smul_ptbdScaledGrad_eq_coupledTraceGrad B_red b hk Y₀ ℓ).symm
  have hpol2 : (Matrix.coupledTraceGrad (modeGram B_red b hk Y₀ ℓ)
      (fun s ↦ blockColSelector 𝕜 (b ℓ) (hk ℓ) s) (Y₀ ℓ)).IsUnitaryPolarFactor Y_pol := by
    rw [hgrad_eq]; exact isUnitaryPolarFactor_two_smul hpol
  obtain ⟨_, _, hasc⟩ := Matrix.coupledTraceSCF_step_ascent
    (fun s ↦ posSemidef_modeGram B_red b hk Y₀ ℓ s) (isUnitaryCols_locgInitFactor 𝕜 (hkn ℓ)) hpol2
  have hsch2 : Matrix.schattenNorm 1 ((2 : 𝕜) • H_red) = 2 * Matrix.schattenNorm 1 H_red := by
    rw [Matrix.schattenNorm_smul zero_lt_one (2 : 𝕜) H_red]
    have hnorm2 : ‖(2 : 𝕜)‖ = 2 := by simp
    rw [hnorm2]
  have htr2 : RCLike.re ((Y₀ ℓ)ᴴ * ((2 : 𝕜) • H_red)).trace =
      2 * RCLike.re ((Y₀ ℓ)ᴴ * H_red).trace := by
    rw [two_smul, Matrix.mul_add, trace_add, map_add, two_mul]
  have hgrad_Y₀ : (Y₀ ℓ) = locgInitFactor 𝕜 (hkn ℓ) := rfl
  rw [hobj₀, hobj_step]
  rw [hgrad_eq, ← hgrad_Y₀, hsch2, htr2] at hasc
  have hinv_sch := schattenNorm_one_ptbdScaledGrad_locgInit B b hk P hS ℓ
  have hinv_tr := re_trace_ptbdScaledGrad_locgInit B b hk P hS ℓ
  dsimp only [B_red, Y₀, H_red] at hasc; linarith

/-- One independent polar update on the maximizing mode of the reduced LOCG problem increases
`ptbdObj` by at least `2 * accNPDoMaxGap B b hk hm P`. -/
theorem locg_max_mode_polar_step_ascent (hm : 1 ≤ m) {n_hat r_prev : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (P : FactorTuple 𝕜 n k)
    {W_prev : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (r_prev ℓ)) 𝕜}
    {hkn : ∀ ℓ, k ℓ ≤ n_hat ℓ} {S : FactorTuple 𝕜 n n_hat}
    (hS : ∀ ℓ, IsLOCGBasis (P ℓ) (ptbdResidual B b hk P ℓ) (W_prev ℓ) (hkn ℓ) (S ℓ)) :
    ∃ Y_step ∈ stiefelTupleSet 𝕜 n_hat k,
      (fun ℓ ↦ S ℓ * Y_step ℓ) ∈ stiefelTupleSet 𝕜 n k ∧
        ptbdObj B b hk P + 2 * accNPDoMaxGap B b hk hm P ≤
          ptbdObj B b hk (fun ℓ ↦ S ℓ * Y_step ℓ) := by
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_eq_accNPDoMaxGap B b hk hm P
  obtain ⟨Y_step, hY_mem, hasc⟩ := locg_single_mode_polar_step_ascent hm B b hk P hS ℓ₀
  rw [hℓ₀, ptbdObj_locgReducedTensor] at hasc
  exact ⟨Y_step, hY_mem, mem_stiefelTupleSet_iff.mpr fun ℓ ↦
    (hS ℓ).isUnitaryCols.mul (mem_stiefelTupleSet_iff.mp hY_mem ℓ), hasc⟩

/-- Every global maximizer `Y_opt` of the reduced LOCG subproblem satisfies
`ptbdObj B b hk P + 2 * accNPDoMaxGap B b hk hm P ≤ ptbdObj B b hk (fun ℓ ↦ S ℓ * Y_opt ℓ)`. -/
theorem locg_exact_subproblem_step_ascent (hm : 1 ≤ m) {n_hat r_prev : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (P : FactorTuple 𝕜 n k)
    {W_prev : (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (r_prev ℓ)) 𝕜}
    {hkn : ∀ ℓ, k ℓ ≤ n_hat ℓ} {S : FactorTuple 𝕜 n n_hat}
    (hS : ∀ ℓ, IsLOCGBasis (P ℓ) (ptbdResidual B b hk P ℓ) (W_prev ℓ) (hkn ℓ) (S ℓ))
    {Y_opt : FactorTuple 𝕜 n_hat k} (hY_opt : Y_opt ∈ stiefelTupleSet 𝕜 n_hat k)
    (hmax : IsMaxOn (ptbdObj (locgReducedTensor B S) b hk) (stiefelTupleSet 𝕜 n_hat k) Y_opt) :
    (fun ℓ ↦ S ℓ * Y_opt ℓ) ∈ stiefelTupleSet 𝕜 n k ∧
      ptbdObj B b hk P + 2 * accNPDoMaxGap B b hk hm P ≤
        ptbdObj B b hk (fun ℓ ↦ S ℓ * Y_opt ℓ) := by
  obtain ⟨Y_step, hY_mem, _, hasc⟩ := locg_max_mode_polar_step_ascent hm B b hk P hS
  have hle : ptbdObj B b hk (fun ℓ ↦ S ℓ * Y_step ℓ) ≤
      ptbdObj B b hk (fun ℓ ↦ S ℓ * Y_opt ℓ) := by
    rw [← ptbdObj_locgReducedTensor, ← ptbdObj_locgReducedTensor]; exact hmax hY_mem
  exact ⟨mem_stiefelTupleSet_iff.mpr fun ℓ ↦
    (hS ℓ).isUnitaryCols.mul (mem_stiefelTupleSet_iff.mp hY_opt ℓ), hasc.trans hle⟩

/-- Sufficient-ascent trajectory condition for LOCG-accelerated NPDo with constant `c`. -/
def HasAccNPDoSufficientAscent (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (hm : 1 ≤ m) (c : ℝ) (P : ℕ → FactorTuple 𝕜 n k) : Prop :=
  (∀ j : ℕ, P j ∈ stiefelTupleSet 𝕜 n k) ∧
    ∀ j : ℕ, ptbdObj B b hk (P j) + c * accNPDoMaxGap B b hk hm (P j) ≤ ptbdObj B b hk (P (j + 1))

@[simp, grind =]
theorem hasAccNPDoSufficientAscent_iff (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜)
    (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (hm : 1 ≤ m) (c : ℝ)
    (P : ℕ → FactorTuple 𝕜 n k) :
    HasAccNPDoSufficientAscent B b hk hm c P ↔
      (∀ j : ℕ, P j ∈ stiefelTupleSet 𝕜 n k) ∧
        ∀ j : ℕ, ptbdObj B b hk (P j) + c * accNPDoMaxGap B b hk hm (P j) ≤
          ptbdObj B b hk (P (j + 1)) := Iff.rfl

theorem HasAccNPDoSufficientAscent.mem_stiefelTupleSet
    {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} {b : Fin m → Fin t → ℕ}
    {hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ} {hm : 1 ≤ m} {c : ℝ} {P : ℕ → FactorTuple 𝕜 n k}
    (h : HasAccNPDoSufficientAscent B b hk hm c P) (j : ℕ) :
    P j ∈ stiefelTupleSet 𝕜 n k := h.1 j

theorem HasAccNPDoSufficientAscent.step_ge
    {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} {b : Fin m → Fin t → ℕ}
    {hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ} {hm : 1 ≤ m} {c : ℝ} {P : ℕ → FactorTuple 𝕜 n k}
    (h : HasAccNPDoSufficientAscent B b hk hm c P) (j : ℕ) :
    ptbdObj B b hk (P j) + c * accNPDoMaxGap B b hk hm (P j) ≤ ptbdObj B b hk (P (j + 1)) :=
  h.2 j

/-- Monotonicity of `HasAccNPDoSufficientAscent` for smaller ascent constants `c₁ ≤ c₂`. -/
theorem HasAccNPDoSufficientAscent.mono_const
    {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} {b : Fin m → Fin t → ℕ}
    {hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ} {hm : 1 ≤ m} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    {P : ℕ → FactorTuple 𝕜 n k} (h : HasAccNPDoSufficientAscent B b hk hm c₂ P) :
    HasAccNPDoSufficientAscent B b hk hm c₁ P := by
  refine ⟨h.1, fun j ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hc (accNPDoMaxGap_nonneg B b hk hm (h.1 j))
  linarith [h.2 j]

/-- Exact-subproblem LOCG trajectory predicate (`Fin 0` null previous iterate at `j = 0`, `P (j-1)`
for `j ≥ 1`, and global reduced subproblem maximizer `Y_opt` at each step). -/
def IsExactLOCGNPDoSeq (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : ℕ → FactorTuple 𝕜 n k) : Prop :=
  P 0 ∈ stiefelTupleSet 𝕜 n k ∧
    ∀ j : ℕ, ∃ (n_hat : Fin m → ℕ) (hkn : ∀ ℓ, k ℓ ≤ n_hat ℓ)
      (S : FactorTuple 𝕜 n n_hat) (Y_opt : FactorTuple 𝕜 n_hat k),
      (if j = 0 then
        ∀ ℓ, IsLOCGBasis (P 0 ℓ) (ptbdResidual B b hk (P 0) ℓ)
          (0 : Matrix (Fin (n ℓ)) (Fin 0) 𝕜) (hkn ℓ) (S ℓ)
      else
        ∀ ℓ, IsLOCGBasis (P j ℓ) (ptbdResidual B b hk (P j) ℓ)
          (P (j - 1) ℓ) (hkn ℓ) (S ℓ)) ∧
      Y_opt ∈ stiefelTupleSet 𝕜 n_hat k ∧
      IsMaxOn (ptbdObj (locgReducedTensor B S) b hk) (stiefelTupleSet 𝕜 n_hat k) Y_opt ∧
      P (j + 1) = fun ℓ ↦ S ℓ * Y_opt ℓ

@[simp]
theorem isExactLOCGNPDoSeq_iff (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : ℕ → FactorTuple 𝕜 n k) :
    IsExactLOCGNPDoSeq B b hk P ↔
      P 0 ∈ stiefelTupleSet 𝕜 n k ∧
        ∀ j : ℕ, ∃ (n_hat : Fin m → ℕ) (hkn : ∀ ℓ, k ℓ ≤ n_hat ℓ)
          (S : FactorTuple 𝕜 n n_hat) (Y_opt : FactorTuple 𝕜 n_hat k),
          (if j = 0 then
            ∀ ℓ, IsLOCGBasis (P 0 ℓ) (ptbdResidual B b hk (P 0) ℓ)
              (0 : Matrix (Fin (n ℓ)) (Fin 0) 𝕜) (hkn ℓ) (S ℓ)
          else
            ∀ ℓ, IsLOCGBasis (P j ℓ) (ptbdResidual B b hk (P j) ℓ)
              (P (j - 1) ℓ) (hkn ℓ) (S ℓ)) ∧
          Y_opt ∈ stiefelTupleSet 𝕜 n_hat k ∧
          IsMaxOn (ptbdObj (locgReducedTensor B S) b hk) (stiefelTupleSet 𝕜 n_hat k) Y_opt ∧
          P (j + 1) = fun ℓ ↦ S ℓ * Y_opt ℓ := Iff.rfl

/-- Every `IsExactLOCGNPDoSeq` trajectory satisfies `HasAccNPDoSufficientAscent` with `c = 2`. -/
theorem IsExactLOCGNPDoSeq.hasAccNPDoSufficientAscent_two (hm : 1 ≤ m)
    {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} {b : Fin m → Fin t → ℕ}
    {hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ} {P : ℕ → FactorTuple 𝕜 n k}
    (hseq : IsExactLOCGNPDoSeq B b hk P) :
    HasAccNPDoSufficientAscent B b hk hm 2 P := by
  have hmem : ∀ j : ℕ, P j ∈ stiefelTupleSet 𝕜 n k := fun j ↦ by
    cases j with
    | zero => exact hseq.1
    | succ j =>
      obtain ⟨_, _, S, Y_opt, hS, hY, _, hPnext⟩ := hseq.2 j
      rw [hPnext, mem_stiefelTupleSet_iff]; intro ℓ
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte] at hS
        exact (hS ℓ).isUnitaryCols.mul (mem_stiefelTupleSet_iff.mp hY ℓ)
      · simp only [hj, ↓reduceIte] at hS
        exact (hS ℓ).isUnitaryCols.mul (mem_stiefelTupleSet_iff.mp hY ℓ)
  refine ⟨hmem, fun j ↦ ?_⟩
  obtain ⟨_, _, S, Y_opt, hS, hY, hmax, hPnext⟩ := hseq.2 j; rw [hPnext]
  by_cases hj : j = 0
  · subst hj; simp only [↓reduceIte] at hS
    exact (locg_exact_subproblem_step_ascent hm B b hk (P 0) hS hY hmax).2
  · simp only [hj, ↓reduceIte] at hS
    exact (locg_exact_subproblem_step_ascent hm B b hk (P j) hS hY hmax).2

/-- Constructive existence of an LOCG-accelerated NPDo trajectory starting from any
`P₀ ∈ stiefelTupleSet 𝕜 n k` (`1 ≤ m`) with `HasAccNPDoSufficientAscent B b hk hm 2 P`. -/
theorem exists_accNPDo_seq (hm : 1 ≤ m) (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜)
    (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) {P₀ : FactorTuple 𝕜 n k}
    (hP₀ : P₀ ∈ stiefelTupleSet 𝕜 n k) :
    ∃ P : ℕ → FactorTuple 𝕜 n k,
      P 0 = P₀ ∧ IsExactLOCGNPDoSeq B b hk P ∧ HasAccNPDoSufficientAscent B b hk hm 2 P := by
  classical
  have hstep : ∀ (j : ℕ) (P_curr P_prev : FactorTuple 𝕜 n k),
      P_curr ∈ stiefelTupleSet 𝕜 n k →
      ∃ P_next : FactorTuple 𝕜 n k, P_next ∈ stiefelTupleSet 𝕜 n k ∧
        ∃ (n_hat : Fin m → ℕ) (hkn : ∀ ℓ, k ℓ ≤ n_hat ℓ)
          (S : FactorTuple 𝕜 n n_hat) (Y_opt : FactorTuple 𝕜 n_hat k),
          (if j = 0 then
            ∀ ℓ, IsLOCGBasis (P_curr ℓ) (ptbdResidual B b hk P_curr ℓ)
              (0 : Matrix (Fin (n ℓ)) (Fin 0) 𝕜) (hkn ℓ) (S ℓ)
          else
            ∀ ℓ, IsLOCGBasis (P_curr ℓ) (ptbdResidual B b hk P_curr ℓ)
              (P_prev ℓ) (hkn ℓ) (S ℓ)) ∧
          Y_opt ∈ stiefelTupleSet 𝕜 n_hat k ∧
          IsMaxOn (ptbdObj (locgReducedTensor B S) b hk) (stiefelTupleSet 𝕜 n_hat k) Y_opt ∧
          P_next = fun ℓ ↦ S ℓ * Y_opt ℓ := by
    intro j P_curr P_prev hcurr
    by_cases hj : j = 0
    · subst hj
      have hexS : ∀ ℓ : Fin m, ∃ (nh : ℕ) (hkn : k ℓ ≤ nh) (S_ℓ : Matrix (Fin (n ℓ)) (Fin nh) 𝕜),
          IsLOCGBasis (P_curr ℓ) (ptbdResidual B b hk P_curr ℓ)
            (0 : Matrix (Fin (n ℓ)) (Fin 0) 𝕜) hkn S_ℓ := fun ℓ ↦ by
        obtain ⟨nh, hkn, S_ℓ, _, _, hS⟩ := exists_isLOCGBasis
          (mem_stiefelTupleSet_iff.mp hcurr ℓ) (ptbdResidual B b hk P_curr ℓ)
          (0 : Matrix (Fin (n ℓ)) (Fin 0) 𝕜)
        exact ⟨nh, hkn, S_ℓ, hS⟩
      choose n_hat hkn S hS using hexS
      obtain ⟨Y_opt, hY, hmax⟩ := (isCompact_stiefelTupleSet 𝕜 n_hat k).exists_isMaxOn
        ⟨fun ℓ ↦ locgInitFactor 𝕜 (hkn ℓ),
          mem_stiefelTupleSet_iff.mpr fun ℓ ↦ isUnitaryCols_locgInitFactor 𝕜 (hkn ℓ)⟩
        (continuous_ptbdObj (locgReducedTensor B S) b hk).continuousOn
      exact ⟨fun ℓ ↦ S ℓ * Y_opt ℓ, mem_stiefelTupleSet_iff.mpr fun ℓ ↦
        (hS ℓ).isUnitaryCols.mul (mem_stiefelTupleSet_iff.mp hY ℓ),
        n_hat, hkn, S, Y_opt, by rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; exact hS,
        hY, hmax, rfl⟩
    · have hexS : ∀ ℓ : Fin m, ∃ (nh : ℕ) (hkn : k ℓ ≤ nh) (S_ℓ : Matrix (Fin (n ℓ)) (Fin nh) 𝕜),
          IsLOCGBasis (P_curr ℓ) (ptbdResidual B b hk P_curr ℓ) (P_prev ℓ) hkn S_ℓ := fun ℓ ↦ by
        obtain ⟨nh, hkn, S_ℓ, _, _, hS⟩ := exists_isLOCGBasis
          (mem_stiefelTupleSet_iff.mp hcurr ℓ) (ptbdResidual B b hk P_curr ℓ) (P_prev ℓ)
        exact ⟨nh, hkn, S_ℓ, hS⟩
      choose n_hat hkn S hS using hexS
      obtain ⟨Y_opt, hY, hmax⟩ := (isCompact_stiefelTupleSet 𝕜 n_hat k).exists_isMaxOn
        ⟨fun ℓ ↦ locgInitFactor 𝕜 (hkn ℓ),
          mem_stiefelTupleSet_iff.mpr fun ℓ ↦ isUnitaryCols_locgInitFactor 𝕜 (hkn ℓ)⟩
        (continuous_ptbdObj (locgReducedTensor B S) b hk).continuousOn
      exact ⟨fun ℓ ↦ S ℓ * Y_opt ℓ, mem_stiefelTupleSet_iff.mpr fun ℓ ↦
        (hS ℓ).isUnitaryCols.mul (mem_stiefelTupleSet_iff.mp hY ℓ),
        n_hat, hkn, S, Y_opt, by rw [ite_eq_right_iff.mpr fun h ↦ (hj h).elim]; exact hS,
        hY, hmax, rfl⟩
  let Pair := {q : FactorTuple 𝕜 n k × FactorTuple 𝕜 n k // q.1 ∈ stiefelTupleSet 𝕜 n k}
  let recPair : ℕ → Pair := Nat.rec ⟨(P₀, P₀), hP₀⟩ fun j q ↦
    ⟨((hstep j q.1.1 q.1.2 q.2).choose, q.1.1), (hstep j q.1.1 q.1.2 q.2).choose_spec.1⟩
  let P : ℕ → FactorTuple 𝕜 n k := fun j ↦ (recPair j).1.1
  have hprev_eq : ∀ j : ℕ, j ≠ 0 → (recPair j).1.2 = P (j - 1) := fun j hj ↦ by
    cases j with | zero => exact (hj rfl).elim | succ _ => rfl
  have hexact : IsExactLOCGNPDoSeq B b hk P := by
    refine ⟨hP₀, fun j ↦ ?_⟩
    obtain ⟨n_hat, hkn, S, Y_opt, hS, hY, hmax, hnext⟩ :=
      (hstep j (recPair j).1.1 (recPair j).1.2 (recPair j).2).choose_spec.2
    refine ⟨n_hat, hkn, S, Y_opt, ?_, hY, hmax, hnext⟩
    by_cases hj : j = 0
    · subst hj; exact hS
    · simp only [hj, ↓reduceIte] at hS ⊢; rwa [← hprev_eq j hj]
  exact ⟨P, rfl, hexact, hexact.hasAccNPDoSufficientAscent_two hm⟩

/-- Complex 3-mode `2 × 2 × 2` Stiefel counterexample (`P₀ _ = [i; 0]`, `B = e₀ ⊗ e₀ ⊗ e₀`)
showing `P₀` is already a global maximizer (`f(P₀) = 1`, `f(Q) ≤ 1`), yet ordinary transpose
`(P₀ 0)ᵀ` gives trace gap `2 > 0`, making positive-`c` ascent impossible. -/
theorem accNPDo_transpose_errata_counterexample_complex :
    let n : Fin 3 → ℕ := fun _ ↦ 2
    let k : Fin 3 → ℕ := fun _ ↦ 1
    let b : Fin 3 → Fin 1 → ℕ := fun _ _ ↦ 1
    let hk : ∀ ℓ : Fin 3, ∑ s : Fin 1, b ℓ s = k ℓ := fun _ ↦ rfl
    let B : ((ℓ : Fin 3) → Fin (n ℓ)) → ℂ :=
      fun idx ↦ if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 then 1 else 0
    let P₀ : FactorTuple ℂ n k := fun _ ↦ Matrix.of fun j _ ↦ if j = 0 then Complex.I else 0
    P₀ ∈ stiefelTupleSet ℂ n k ∧ ptbdObj B b hk P₀ = 1 ∧
      (∀ Q ∈ stiefelTupleSet ℂ n k, ptbdObj B b hk Q ≤ 1) ∧
      accNPDoMaxGap B b hk (by decide) P₀ = 0 ∧
      Matrix.schattenNorm 1 (ptbdScaledGrad B b hk P₀ 0) -
          RCLike.re (((P₀ 0).transpose * ptbdScaledGrad B b hk P₀ 0).trace) = 2 ∧
      ∀ (c : ℝ), 0 < c → ∀ P₁ ∈ stiefelTupleSet ℂ n k,
        ¬ (ptbdObj B b hk P₀ +
            c * (Matrix.schattenNorm 1 (ptbdScaledGrad B b hk P₀ 0) -
              RCLike.re (((P₀ 0).transpose * ptbdScaledGrad B b hk P₀ 0).trace)) ≤
          ptbdObj B b hk P₁) := by
  dsimp only
  let n : Fin 3 → ℕ := fun _ ↦ 2
  let k : Fin 3 → ℕ := fun _ ↦ 1
  let b : Fin 3 → Fin 1 → ℕ := fun _ _ ↦ 1
  let hk : ∀ ℓ : Fin 3, ∑ s : Fin 1, b ℓ s = k ℓ := fun _ ↦ rfl
  let B : ((ℓ : Fin 3) → Fin (n ℓ)) → ℂ :=
    fun idx ↦ if idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0 then 1 else 0
  let P₀ : FactorTuple ℂ n k := fun _ ↦ Matrix.of fun j _ ↦ if j = 0 then Complex.I else 0
  have hP₀ : P₀ ∈ stiefelTupleSet ℂ n k := mem_stiefelTupleSet_iff.mpr fun _ ↦
    Matrix.isUnitaryCols_iff.mpr <| Matrix.ext fun i j ↦ by
      fin_cases i; fin_cases j; simp [P₀, Matrix.mul_apply]
  have hQ_obj : ∀ Q ∈ stiefelTupleSet ℂ n k, ptbdObj B b hk Q ≤ 1 := fun Q hQ ↦ by
    have hq_norm : ∀ ℓ : Fin 3, ‖Q ℓ 0 0‖ ≤ 1 := fun ℓ ↦ by
      have h00 := congrFun (congrFun (Matrix.isUnitaryCols_iff.mp
        (mem_stiefelTupleSet_iff.mp hQ ℓ)) 0) 0
      dsimp only [n] at h00
      simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
        RCLike.star_def] at h00
      have hre := congrArg Complex.re h00
      simp only [Complex.add_re, Complex.one_re] at hre
      have hsq : ‖Q ℓ 0 0‖ ^ 2 ≤ 1 := by
        have hm0 : (starRingEnd ℂ (Q ℓ 0 0) * Q ℓ 0 0).re = ‖Q ℓ 0 0‖ ^ 2 := by
          rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have hm1 : 0 ≤ (starRingEnd ℂ (Q ℓ 1 0) * Q ℓ 1 0).re := by
          rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
        linarith
      nlinarith [norm_nonneg (Q ℓ 0 0)]
    let z₀ : (ℓ : Fin 3) → Fin (k ℓ) := fun _ ↦ 0
    have huniq : ∀ x : (ℓ : Fin 3) → Fin (k ℓ), x = z₀ :=
      fun x ↦ funext fun _ ↦ Subsingleton.elim _ _
    have hcore : coreTensor B Q z₀ = ∏ ℓ : Fin 3, star (Q ℓ 0 0) := by
      let θ₀ : (ℓ : Fin 3) → Fin (n ℓ) := fun _ ↦ 0
      rw [coreTensor_apply, Finset.sum_eq_single θ₀]
      · simp [B, θ₀, z₀]
      · intro θ _ hne
        have hnot : ¬ (θ 0 = 0 ∧ θ 1 = 0 ∧ θ 2 = 0) := fun ⟨h0, h1, h2⟩ ↦
          hne (funext fun ℓ ↦ by fin_cases ℓ <;> assumption)
        have hB0 : B θ = 0 := by simp [B, hnot]
        rw [hB0, mul_zero]
      · intro h; exact (h (Finset.mem_univ θ₀)).elim
    have hmem : IsInDiagBlock b hk 0 z₀ :=
      (isInDiagBlock_iff b hk 0 _).mpr fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
    have hbdiag : blockDiag b hk (coreTensor B Q) z₀ = ∏ ℓ : Fin 3, star (Q ℓ 0 0) := by
      rw [blockDiag_apply_of_mem b hk _ ⟨0, hmem⟩, hcore]
    rw [ptbdObj_def, tensorFrobNorm_sq, Finset.sum_eq_single z₀
      (fun x _ hx ↦ (hx (huniq x)).elim) (fun h ↦ (h (Finset.mem_univ z₀)).elim), hbdiag,
      norm_prod]
    have hprod_le : (∏ ℓ : Fin 3, ‖star (Q ℓ 0 0)‖) ≤ 1 := by
      rw [Fin.prod_univ_three]
      have h0 : ‖star (Q 0 0 0)‖ ≤ 1 := by simpa [norm_star] using hq_norm 0
      have h1 : ‖star (Q 1 0 0)‖ ≤ 1 := by simpa [norm_star] using hq_norm 1
      have h2 : ‖star (Q 2 0 0)‖ ≤ 1 := by simpa [norm_star] using hq_norm 2
      have h01 : ‖star (Q 0 0 0)‖ * ‖star (Q 1 0 0)‖ ≤ 1 := by
        nlinarith [norm_nonneg (star (Q 0 0 0)), norm_nonneg (star (Q 1 0 0))]
      nlinarith [norm_nonneg (star (Q 0 0 0) * star (Q 1 0 0)), norm_nonneg (star (Q 2 0 0))]
    exact pow_le_one₀ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hprod_le
  have hP₀_obj : ptbdObj B b hk P₀ = 1 := by
    let z₀ : (ℓ : Fin 3) → Fin (k ℓ) := fun _ ↦ 0
    have huniq : ∀ x : (ℓ : Fin 3) → Fin (k ℓ), x = z₀ :=
      fun x ↦ funext fun _ ↦ Subsingleton.elim _ _
    have hcore : coreTensor B P₀ z₀ = Complex.I := by
      let θ₀ : (ℓ : Fin 3) → Fin (n ℓ) := fun _ ↦ 0
      rw [coreTensor_apply, Finset.sum_eq_single θ₀]
      · simp only [P₀, θ₀, B, conjTranspose_apply, of_apply, ↓reduceIte, and_self, mul_one,
          Fin.prod_univ_three]
        simp
      · intro θ _ hne
        have hnot : ¬ (θ 0 = 0 ∧ θ 1 = 0 ∧ θ 2 = 0) := fun ⟨h0, h1, h2⟩ ↦
          hne (funext fun ℓ ↦ by fin_cases ℓ <;> assumption)
        have hB0 : B θ = 0 := by simp [B, hnot]
        rw [hB0, mul_zero]
      · intro h; exact (h (Finset.mem_univ θ₀)).elim
    have hmem : IsInDiagBlock b hk 0 z₀ :=
      (isInDiagBlock_iff b hk 0 _).mpr fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
    have hbdiag : blockDiag b hk (coreTensor B P₀) z₀ = Complex.I := by
      rw [blockDiag_apply_of_mem b hk _ ⟨0, hmem⟩, hcore]
    rw [ptbdObj_def, tensorFrobNorm_sq, Finset.sum_eq_single z₀
      (fun x _ hx ↦ (hx (huniq x)).elim) (fun h ↦ (h (Finset.mem_univ z₀)).elim), hbdiag]
    simp
  have hgrad : ∀ ℓ : Fin 3, ptbdScaledGrad B b hk P₀ ℓ = P₀ ℓ := fun ℓ ↦ by
    have hC : ∀ (i : Fin 2) (rest : (j : {j : Fin 3 // j ≠ ℓ}) → Fin 1),
        complModeUnfold B b hk P₀ ℓ 0 i rest = if i = 0 then -1 else 0 := fun i rest ↦ by
      rw [complModeUnfold_apply]
      let θ₀ : (j : {j : Fin 3 // j ≠ ℓ}) → Fin 2 := fun _ ↦ 0
      rw [Finset.sum_eq_single θ₀]
      · have hcard : Fintype.card {j : Fin 3 // j ≠ ℓ} = 2 := by fin_cases ℓ <;> decide
        have hp : (∏ j : {j : Fin 3 // j ≠ ℓ},
            star (colBlock (b j.1) (hk j.1) (P₀ j.1) 0 (θ₀ j) (rest j))) = -1 := by
          have hc : ∀ j : {j : Fin 3 // j ≠ ℓ},
              star (colBlock (b j.1) (hk j.1) (P₀ j.1) 0 (θ₀ j) (rest j)) = -Complex.I :=
            fun j ↦ by
              have hemb : blockEmbed (b j.1) (hk j.1) 0 (rest j) = 0 := Fin.fin_one_eq_zero _
              simp [θ₀, colBlock_apply, hemb, P₀]
          rw [Finset.prod_congr rfl fun j _ ↦ hc j, Finset.prod_const, Finset.card_univ, hcard]
          ring_nf; simp [Complex.I_sq]
        rw [hp]
        let idx : (d : Fin 3) → Fin (n d) := fun d ↦ if h : d = ℓ then h ▸ i else θ₀ ⟨d, h⟩
        have hBval : B idx = if i = 0 then 1 else 0 := by
          by_cases hi : i = 0
          · have hall : ∀ d : Fin 3, idx d = 0 := fun d ↦ by
              dsimp only [idx]; by_cases hd : d = ℓ
              · subst hd; simp [hi]
              · simp [hd, θ₀]
            simp [B, hi, hall 0, hall 1, hall 2]
          · have hℓ : idx ℓ ≠ 0 := by dsimp only [idx]; simp [hi]
            have hnot : ¬ (idx 0 = 0 ∧ idx 1 = 0 ∧ idx 2 = 0) := fun ⟨h0, h1, h2⟩ ↦ by
              fin_cases ℓ <;> simp_all
            simp [B, hi, hnot]
        change -1 * B idx = if i = 0 then -1 else 0
        rw [hBval]
        split_ifs <;> ring
      · intro θ _ hne
        have hex : ∃ j : {j : Fin 3 // j ≠ ℓ},
            star (colBlock (b j.1) (hk j.1) (P₀ j.1) 0 (θ j) (rest j)) = 0 := by
          by_contra hall; push Not at hall; apply hne; ext j
          have hj := hall j
          have hemb : blockEmbed (b j.1) (hk j.1) 0 (rest j) = 0 := Fin.fin_one_eq_zero _
          simp only [colBlock_apply, hemb, P₀, of_apply] at hj
          by_cases h0 : θ j = 0
          · exact congrArg Fin.val h0
          · simp [h0] at hj
        obtain ⟨j, hj0⟩ := hex; rw [Finset.prod_eq_zero (Finset.mem_univ j) hj0, zero_mul]
      · intro h; exact (h (Finset.mem_univ θ₀)).elim
    have hG : modeGram B b hk P₀ ℓ 0 = Matrix.of fun a c ↦ if a = 0 ∧ c = 0 then 1 else 0 := by
      ext a c; rw [modeGram_def, Matrix.mul_apply]
      let rest₀ : (d : {d : Fin 3 // d ≠ ℓ}) → Fin 1 := fun _ ↦ 0
      rw [Finset.sum_eq_single rest₀]
      · rw [conjTranspose_apply, hC a rest₀, hC c rest₀]; fin_cases a <;> fin_cases c <;> simp
      · intro rest _ hne; exact (hne (funext fun d ↦ Fin.fin_one_eq_zero (rest d))).elim
      · intro hmem; exact (hmem (Finset.mem_univ rest₀)).elim
    rw [← sum_colBlock_mul_conjTranspose (b ℓ) (hk ℓ) (ptbdScaledGrad B b hk P₀ ℓ)]
    have hcol : ∀ s : Fin 1, colBlock (b ℓ) (hk ℓ) (ptbdScaledGrad B b hk P₀ ℓ) s =
        colBlock (b ℓ) (hk ℓ) (P₀ ℓ) s := fun s ↦ by
      rw [Fin.fin_one_eq_zero s, colBlock_ptbdScaledGrad, hG]
      ext a c; rw [Fin.fin_one_eq_zero c, Matrix.mul_apply, Fin.sum_univ_two]
      have hemb : blockEmbed (b ℓ) (hk ℓ) 0 0 = 0 := Fin.fin_one_eq_zero _
      fin_cases a <;> simp [colBlock_apply, hemb, P₀]
    simp_rw [hcol]
    exact sum_colBlock_mul_conjTranspose (b ℓ) (hk ℓ) (P₀ ℓ)
  have hpol : ∀ ℓ : Fin 3, (ptbdScaledGrad B b hk P₀ ℓ).IsUnitaryPolarFactor (P₀ ℓ) := fun ℓ ↦ by
    rw [hgrad ℓ]
    exact ⟨mem_stiefelTupleSet_iff.mp hP₀ ℓ, 1, Matrix.PosSemidef.one, (Matrix.mul_one _).symm⟩
  have hsch : Matrix.schattenNorm 1 (ptbdScaledGrad B b hk P₀ 0) = 1 := by
    rw [← (hpol 0).re_trace_conjTranspose_mul_eq, hgrad 0,
      Matrix.isUnitaryCols_iff.mp (mem_stiefelTupleSet_iff.mp hP₀ 0)]; simp
  have htr_trans : RCLike.re (((P₀ 0).transpose * ptbdScaledGrad B b hk P₀ 0).trace) = -1 := by
    rw [hgrad 0]; dsimp only [n]
    simp [Matrix.trace, P₀, Matrix.mul_apply]
  have hgap_trans : Matrix.schattenNorm 1 (ptbdScaledGrad B b hk P₀ 0) -
      RCLike.re (((P₀ 0).transpose * ptbdScaledGrad B b hk P₀ 0).trace) = 2 := by
    rw [hsch, htr_trans]; norm_num
  have hgap0 : accNPDoMaxGap B b hk (by decide) P₀ = 0 :=
    (accNPDoMaxGap_eq_zero_iff B b hk (by decide) hP₀).mpr <|
      (isPTBDPolarKKT_iff B b hk P₀).mpr hpol
  refine ⟨hP₀, hP₀_obj, hQ_obj, hgap0, hgap_trans, ?_⟩
  intro c hc P₁ hP₁; have h1 := hQ_obj P₁ hP₁; rw [hP₀_obj, hgap_trans]; linarith

private lemma ptbdObj_bddAbove_on_stiefelTupleSet
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) :
    BddAbove (ptbdObj B b hk '' stiefelTupleSet 𝕜 n k) :=
  ((isCompact_stiefelTupleSet 𝕜 n k).image (continuous_ptbdObj B b hk)).bddAbove

/-- Monotonicity of `ptbdObj B b hk (P j)` under `HasAccNPDoSufficientAscent` (`0 ≤ c`). -/
theorem accNPDo_monotone_obj {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} {b : Fin m → Fin t → ℕ}
    {hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ} {hm : 1 ≤ m} {c : ℝ} (hc : 0 ≤ c)
    {P : ℕ → FactorTuple 𝕜 n k} (hasc : HasAccNPDoSufficientAscent B b hk hm c P) :
    Monotone (fun j ↦ ptbdObj B b hk (P j)) :=
  monotone_nat_of_le_succ fun j ↦ by
    have hnn := mul_nonneg hc (accNPDoMaxGap_nonneg B b hk hm (hasc.mem_stiefelTupleSet j))
    linarith [hasc.step_ge j]

/-- Convergence of `ptbdObj B b hk (P j)` under `HasAccNPDoSufficientAscent` (`0 ≤ c`). -/
theorem accNPDo_tendsto_obj {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} {b : Fin m → Fin t → ℕ}
    {hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ} {hm : 1 ≤ m} {c : ℝ} (hc : 0 ≤ c)
    {P : ℕ → FactorTuple 𝕜 n k} (hasc : HasAccNPDoSufficientAscent B b hk hm c P) :
    ∃ f_star : ℝ, Tendsto (fun j ↦ ptbdObj B b hk (P j)) atTop (𝓝 f_star) := by
  obtain ⟨M, hM⟩ := ptbdObj_bddAbove_on_stiefelTupleSet B b hk
  refine ⟨⨆ j, ptbdObj B b hk (P j), tendsto_atTop_ciSup (accNPDo_monotone_obj hc hasc) ?_⟩
  exact ⟨M, by rintro _ ⟨j, rfl⟩; exact hM ⟨P j, hasc.mem_stiefelTupleSet j, rfl⟩⟩

/-- Summability of `accNPDoMaxGap B b hk hm (P j)` under `0 < c` and `HasAccNPDoSufficientAscent`.
-/
theorem accNPDo_summable_maxGap {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} {b : Fin m → Fin t → ℕ}
    {hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ} {hm : 1 ≤ m} {c : ℝ} (hc : 0 < c)
    {P : ℕ → FactorTuple 𝕜 n k} (hasc : HasAccNPDoSufficientAscent B b hk hm c P) :
    Summable fun j ↦ accNPDoMaxGap B b hk hm (P j) := by
  obtain ⟨M, hM⟩ := ptbdObj_bddAbove_on_stiefelTupleSet B b hk
  refine summable_of_sum_range_le (c := c⁻¹ * (M - ptbdObj B b hk (P 0)))
    (fun j ↦ accNPDoMaxGap_nonneg B b hk hm (hasc.mem_stiefelTupleSet j)) fun N ↦ ?_
  have htel := Finset.sum_range_sub (fun j ↦ ptbdObj B b hk (P j)) N
  have hcsum : c * ∑ j ∈ Finset.range N, accNPDoMaxGap B b hk hm (P j) ≤
      ptbdObj B b hk (P N) - ptbdObj B b hk (P 0) := by
    rw [Finset.mul_sum, ← htel]
    exact Finset.sum_le_sum fun j _ ↦ by linarith [hasc.step_ge j]
  have hPN : ptbdObj B b hk (P N) - ptbdObj B b hk (P 0) ≤ M - ptbdObj B b hk (P 0) :=
    sub_le_sub_right (hM ⟨P N, hasc.mem_stiefelTupleSet N, rfl⟩) _
  have hmul := mul_le_mul_of_nonneg_left (hcsum.trans hPN) (inv_nonneg.mpr hc.le)
  rwa [inv_mul_cancel_left₀ hc.ne'] at hmul

/-- Convergence of `accNPDoMaxGap B b hk hm (P j)` to `0` under `0 < c`. -/
theorem accNPDo_tendsto_maxGap_zero {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} {b : Fin m → Fin t → ℕ}
    {hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ} {hm : 1 ≤ m} {c : ℝ} (hc : 0 < c)
    {P : ℕ → FactorTuple 𝕜 n k} (hasc : HasAccNPDoSufficientAscent B b hk hm c P) :
    Tendsto (fun j ↦ accNPDoMaxGap B b hk hm (P j)) atTop (𝓝 0) :=
  (accNPDo_summable_maxGap hc hasc).tendsto_atTop_zero

/-- Unconditional polar-KKT optimality of every cluster point `P_star` (`MapClusterPt`) under
`0 < c` and `HasAccNPDoSufficientAscent` (zero rank hypothesis). -/
theorem accNPDo_isPTBDPolarKKT_of_mapClusterPt
    {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} {b : Fin m → Fin t → ℕ}
    {hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ} {hm : 1 ≤ m} {c : ℝ} (hc : 0 < c)
    {P : ℕ → FactorTuple 𝕜 n k} (hasc : HasAccNPDoSufficientAscent B b hk hm c P)
    {P_star : FactorTuple 𝕜 n k} (hcluster : MapClusterPt P_star atTop P) :
    IsPTBDPolarKKT B b hk P_star := by
  have hP_star : P_star ∈ stiefelTupleSet 𝕜 n k :=
    (isClosed_stiefelTupleSet 𝕜 n k).mem_of_mapClusterPt hcluster
      (Filter.Eventually.of_forall hasc.mem_stiefelTupleSet)
  obtain ⟨u, hu_le, hu_lim⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have h1 := ((continuous_accNPDoMaxGap B b hk hm).tendsto P_star).comp hu_lim
  have h2 := (accNPDo_tendsto_maxGap_zero hc hasc).mono_left hu_le
  exact (accNPDoMaxGap_eq_zero_iff B b hk hm hP_star).mp (tendsto_nhds_unique h1 h2)

/-- Unconditional KKT stationarity of every cluster point `P_star` (`MapClusterPt`) under `0 < c`.
-/
theorem accNPDo_isPTBDKKT_of_mapClusterPt
    {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} {b : Fin m → Fin t → ℕ}
    {hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ} {hm : 1 ≤ m} {c : ℝ} (hc : 0 < c)
    {P : ℕ → FactorTuple 𝕜 n k} (hasc : HasAccNPDoSufficientAscent B b hk hm c P)
    {P_star : FactorTuple 𝕜 n k} (hcluster : MapClusterPt P_star atTop P) :
    IsPTBDKKT B b hk P_star :=
  (accNPDo_isPTBDPolarKKT_of_mapClusterPt hc hasc hcluster).isPTBDKKT

/-- Subsequence formulation of unconditional polar-KKT optimality (`Tendsto (P ∘ φ) atTop`). -/
theorem accNPDo_isPTBDPolarKKT_of_tendsto_subseq
    {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} {b : Fin m → Fin t → ℕ}
    {hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ} {hm : 1 ≤ m} {c : ℝ} (hc : 0 < c)
    {P : ℕ → FactorTuple 𝕜 n k} (hasc : HasAccNPDoSufficientAscent B b hk hm c P)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {P_star : FactorTuple 𝕜 n k}
    (hlim : Tendsto (P ∘ φ) atTop (𝓝 P_star)) : IsPTBDPolarKKT B b hk P_star :=
  accNPDo_isPTBDPolarKKT_of_mapClusterPt hc hasc (MapClusterPt.of_comp hφ hlim.mapClusterPt)

/-- Subsequence formulation of unconditional KKT stationarity (`Tendsto (P ∘ φ) atTop`). -/
theorem accNPDo_isPTBDKKT_of_tendsto_subseq
    {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} {b : Fin m → Fin t → ℕ}
    {hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ} {hm : 1 ≤ m} {c : ℝ} (hc : 0 < c)
    {P : ℕ → FactorTuple 𝕜 n k} (hasc : HasAccNPDoSufficientAscent B b hk hm c P)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {P_star : FactorTuple 𝕜 n k}
    (hlim : Tendsto (P ∘ φ) atTop (𝓝 P_star)) : IsPTBDKKT B b hk P_star :=
  (accNPDo_isPTBDPolarKKT_of_tendsto_subseq hc hasc hφ hlim).isPTBDKKT

open scoped Matrix.Norms.Frobenius in
/-- Summability of `σ_min(ℋ_ℓ^{(j)}) * ‖sin Θ(range ℋ_ℓ^{(j)}, range P_ℓ^{(j)})‖_F^2` under `0 < c`
and `HasAccNPDoSufficientAscent`. -/
theorem accNPDo_summable_minSingularValue_mul_sq_sinThetaFrobenius
    {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} {b : Fin m → Fin t → ℕ}
    {hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ} {hm : 1 ≤ m} {c : ℝ} (hc : 0 < c)
    {P : ℕ → FactorTuple 𝕜 n k} (hasc : HasAccNPDoSufficientAscent B b hk hm c P) (ℓ : Fin m) :
    Summable fun j ↦
      (ptbdScaledGrad B b hk (P j) ℓ).minSingularValue *
        ((LinearMap.range (ptbdScaledGrad B b hk (P j) ℓ).toEuclideanLin).sinThetaFrobenius
          (LinearMap.range (P j ℓ).toEuclideanLin)) ^ 2 := by
  refine Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (ptbdScaledGrad B b hk (P j) ℓ).minSingularValue_nonneg (sq_nonneg _))
    (fun j ↦ ?_) ((accNPDo_summable_maxGap hc hasc).mul_left 2)
  exact (Matrix.minSingularValue_mul_sq_sinThetaFrobenius_le_two_mul
    (mem_stiefelTupleSet_iff.mp (hasc.mem_stiefelTupleSet j) ℓ)
    (ptbdScaledGrad B b hk (P j) ℓ)).trans
    (mul_le_mul_of_nonneg_left (le_accNPDoMaxGap B b hk hm (P j) ℓ) (by positivity))

open scoped Matrix.Norms.Frobenius in
/-- Summability of `σ_min(ℋ_ℓ^{(j)}) * (‖ℋ_ℓ^{(j)} - P_ℓ^{(j)} (P_ℓ^{(j)ᴴ} ℋ_ℓ^{(j)})‖_F^2 /
‖ℋ_ℓ^{(j)}‖_F^2)` under `0 < c` and `HasAccNPDoSufficientAscent`. -/
theorem accNPDo_summable_minSingularValue_mul_proj_residual
    {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} {b : Fin m → Fin t → ℕ}
    {hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ} {hm : 1 ≤ m} {c : ℝ} (hc : 0 < c)
    {P : ℕ → FactorTuple 𝕜 n k} (hasc : HasAccNPDoSufficientAscent B b hk hm c P) (ℓ : Fin m) :
    Summable fun j ↦
      (ptbdScaledGrad B b hk (P j) ℓ).minSingularValue *
        (‖ptbdScaledGrad B b hk (P j) ℓ -
            P j ℓ * ((P j ℓ)ᴴ * ptbdScaledGrad B b hk (P j) ℓ)‖ ^ 2 /
          ‖ptbdScaledGrad B b hk (P j) ℓ‖ ^ 2) := by
  refine Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (ptbdScaledGrad B b hk (P j) ℓ).minSingularValue_nonneg
      (div_nonneg (sq_nonneg _) (sq_nonneg _)))
    (fun j ↦ mul_le_mul_of_nonneg_left
      (Matrix.frobenius_norm_sq_sub_proj_div_le_sq_sinThetaFrobenius_range
        (mem_stiefelTupleSet_iff.mp (hasc.mem_stiefelTupleSet j) ℓ)
        (ptbdScaledGrad B b hk (P j) ℓ))
      (ptbdScaledGrad B b hk (P j) ℓ).minSingularValue_nonneg)
    (accNPDo_summable_minSingularValue_mul_sq_sinThetaFrobenius hc hasc ℓ)

open scoped Matrix.Norms.Frobenius in
/-- Bundled convergence theorem for LOCG-accelerated NPDo under `1 ≤ m`, `0 < c`, and
`HasAccNPDoSufficientAscent`: objective monotonicity and convergence, unconditional polar-KKT and
KKT stationarity at every cluster point, and `2m` summable `σ_min`-weighted `sin Θ` and projection
residual series. -/
theorem thm_accNPDo_convergence
    {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} {b : Fin m → Fin t → ℕ}
    {hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c)
    {P : ℕ → FactorTuple 𝕜 n k} (hasc : HasAccNPDoSufficientAscent B b hk hm c P) :
    (Monotone (fun j ↦ ptbdObj B b hk (P j)) ∧
      ∃ f_star : ℝ, Tendsto (fun j ↦ ptbdObj B b hk (P j)) atTop (𝓝 f_star)) ∧
    (∀ P_star : FactorTuple 𝕜 n k, MapClusterPt P_star atTop P →
      IsPTBDPolarKKT B b hk P_star ∧ IsPTBDKKT B b hk P_star) ∧
    (∀ ℓ : Fin m,
      Summable (fun j ↦
        (ptbdScaledGrad B b hk (P j) ℓ).minSingularValue *
          ((LinearMap.range (ptbdScaledGrad B b hk (P j) ℓ).toEuclideanLin).sinThetaFrobenius
            (LinearMap.range (P j ℓ).toEuclideanLin)) ^ 2) ∧
      Summable (fun j ↦
        (ptbdScaledGrad B b hk (P j) ℓ).minSingularValue *
          (‖ptbdScaledGrad B b hk (P j) ℓ -
              P j ℓ * ((P j ℓ)ᴴ * ptbdScaledGrad B b hk (P j) ℓ)‖ ^ 2 /
            ‖ptbdScaledGrad B b hk (P j) ℓ‖ ^ 2))) :=
  ⟨⟨accNPDo_monotone_obj hc.le hasc, accNPDo_tendsto_obj hc.le hasc⟩,
   fun _ hcl ↦ ⟨accNPDo_isPTBDPolarKKT_of_mapClusterPt hc hasc hcl,
     accNPDo_isPTBDKKT_of_mapClusterPt hc hasc hcl⟩,
   fun ℓ ↦ ⟨accNPDo_summable_minSingularValue_mul_sq_sinThetaFrobenius hc hasc ℓ,
     accNPDo_summable_minSingularValue_mul_proj_residual hc hasc ℓ⟩⟩

end LOCGConvergence

end Papers.arxiv_2605_12932
