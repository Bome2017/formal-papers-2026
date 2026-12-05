module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Amaral, Geovani N. Grapiglia, Cassio
   M. Oishi, "Robust Sparse Identification of Nonlinear Dynamics via Least Trimmed Squares",
   arXiv:2606.28584, https://arxiv.org/abs/2606.28584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2606_28584.BenchmarkModels
public import Papers.arxiv_2606_28584.EvaluationMetrics
public import Papers.arxiv_2606_28584.LeastTrimmedSquares
public import Papers.arxiv_2606_28584.SindyFoundations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Exact Recovery Theory and Baseline Separation for `ILTS-SINDy`

Theoretical synthesis and intended-domain non-vacuity / baseline-separation witnesses connecting
continuous-time SINDy dynamics, 3-point finite-difference stencil contamination, Least Trimmed
Squares (`LTS`) / Low-Order Value Optimization (`LOVO`), Iterative Least Trimmed Squares (`ILTS`),
Sequentially Thresholded Least Squares (`STLS`), and sparse-recovery / anomaly-detection metrics
from Amaral, Grapiglia, and Oishi (`arXiv:2606.28584`), proved under standard Lean axioms.

## Main declarations

- **Uncorrupted-row pigeonhole overlap and submatrix injectivity transfer**:
  `Papers.arxiv_2606_28584.card_inter_sdiff_stencilNeighborhood_ge`,
  `Papers.arxiv_2606_28584.card_inter_sdiff_stencilNeighborhood_ge_sub_three_mul`,
  `Papers.arxiv_2606_28584.exists_clean_subset_of_card_le`,
  `Papers.arxiv_2606_28584.injective_trimmedSubmatrix_corruptTrajectory_of_clean_subset`, and
  `Papers.arxiv_2606_28584.injective_trimmedSubmatrix_corruptTrajectory_of_k_general_position`:
  any `p`-row observation subset retains at least `p - |stencilNeighborhood I|` (hence at least
  `p - 3 |I|`) stencil-uncorrupted rows, transferring `k`-subset clean general position to full
  column rank of every `p`-row `trimmedSubmatrix` of the corrupted `libraryMatrix`.
- **Global exact recovery for `LTS` and `LOVO` under arbitrary adversarial outliers**:
  `Papers.arxiv_2606_28584.lovoObjective_corruptTrajectory_eq_zero`,
  `Papers.arxiv_2606_28584.lovoObjective_corruptTrajectory_eq_zero_iff_eq`,
  `Papers.arxiv_2606_28584.isMinOn_lovoObjective_corruptTrajectory_iff_eq`,
  `Papers.arxiv_2606_28584.isMinOn_ltsSubsetObjective_corruptTrajectory_iff`, and
  `Papers.arxiv_2606_28584.isMinOn_lovoObjective_targetInlierCount_three_iff_eq`:
  without initialization assumptions or perturbation magnitude bounds on `I`, the ground-truth
  parameter vector `α_true` is the unique global minimizer of `lovoObjective` on the corrupted
  dataset whenever `p` clean points exist and `k ≤ p - |stencilNeighborhood I|` clean rows lie in
  general position.
- **End-to-end exact recovery and unit support accuracy for `ILTS` and `ILTS-SINDy`**:
  `Papers.arxiv_2606_28584.iltsActiveSet_zero_subset_sdiff_stencilNeighborhood`,
  `Papers.arxiv_2606_28584.outlierRecall_compl_iltsActiveSet_zero_eq_one`,
  `Papers.arxiv_2606_28584.iltsCoeffSeq_one_eq_true`,
  `Papers.arxiv_2606_28584.iltsResidualSeq_one_eq_zero`,
  `Papers.arxiv_2606_28584.ilts_corruptTrajectory_exact_recovery`,
  `Papers.arxiv_2606_28584.iltsSindy_corruptTrajectory_exact_recovery`,
  `Papers.arxiv_2606_28584.supportAccuracy_iltsSindy_corruptTrajectory_eq_one`,
  `Papers.arxiv_2606_28584.iltsSindySystem_corruptTrajectory_exact_recovery`, and
  `Papers.arxiv_2606_28584.meanSupportAccuracy_and_exactRecoveryRate_iltsSindySystem_eq_one`:
  under initial residual separation between `p` clean rows and `stencilNeighborhood I`, `ILTS`
  achieves unit `outlierRecall` on its first complement, recovers `α_true` in one C-step, halts in
  at most `2` steps (and in exactly `2` steps whenever `α₀ ≠ α_true`), and supplies a full-rank
  noiseless cleaned pair `(\hat{A}, \hat{b})` on which `ILTS-SINDy` recovers `α_sys` with unit
  `supportAccuracy`, `meanSupportAccuracy`, and `exactRecoveryRate`.
- **Concrete multi-step intended-domain non-vacuity and baseline-separation witness**:
  `Papers.arxiv_2606_28584.iltsSindy_vs_standard_sindy_separation_witness`:
  10-snapshot (`m = 9`, `Δt = 1`) continuous-time SINDy system at the benchmark `10%` outlier /
  `10%` noise regime (`q = 1 / 10`, `η = 1 / 10`, `I = {4}`, `p = targetInlierCount 9 3 (1 / 10) =
  7`, `λ = 1 / 20`) where full-data OLS and standard SINDy (`stls`) both fail with spurious linear
  support (`![174 / 65, -4 / 65]`, `supportAccuracy = 1 / 2`), whereas `ILTS-SINDy` satisfies all
  theoretical recovery hypotheses simultaneously, executes a genuine 2-step `ILTS` refinement
  (`iltsStopStep = 2`), achieves `outlierRecall = 1`, and recovers `α_sys` with
  `supportAccuracy = 1`.

## Source correspondence

From `arxiv_version.tex`:

- Section 2.4 (`\label{eq:LTS}`, Algorithm 2 `ILTS`, Algorithm 3 `ILTS-SINDy`,
  and Figure 2 `\label{fig:pipeline}`, lines 310--422): global `LTS` / `LOVO` exact recovery under
  arbitrary outlier perturbations, `ILTS` finite two-step convergence and cleaned-submatrix
  exactness, decoupled filter-then-sparsify `ILTS-SINDy` recovery, and strict separation from
  standard SINDy (`STLS`) under corrupted finite-difference derivatives.
- Section 3.1--3.2 (`\label{sec:num_results}`, lines 488--601) and
  Appendix A (`\label{app:ablation}`, lines
  620--661): `corruptTrajectory` with `rmsNoiseScale`, factor-3 stencil budget
  `targetInlierCount m 3 q`, unit `outlierRecall` on the trimmed complement, and unit single-trial
  and multi-trial `supportAccuracy` / `meanSupportAccuracy` / `exactRecoveryRate`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2606_28584

/-! ### 1. Uncorrupted-Row Pigeonhole Overlap and Submatrix Injectivity Transfer -/

section PigeonholeAndSubmatrixInjectivity

/-- Pigeonhole lower bound on uncorrupted observations: any subset `Ω : Finset (Fin (m + 1))`
contains at least `Ω.card - (stencilNeighborhood I).card` indices outside the 3-point finite
difference contamination neighborhood `stencilNeighborhood I`. -/
theorem card_inter_sdiff_stencilNeighborhood_ge {m : ℕ}
    (I Ω : Finset (Fin (m + 1))) :
    Ω.card - (stencilNeighborhood I).card ≤
      (Ω ∩ (Finset.univ \ stencilNeighborhood I)).card := by
  have heq : Ω ∩ (Finset.univ \ stencilNeighborhood I) = Ω \ stencilNeighborhood I := by
    ext ℓ
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  have hpart : (Ω ∩ stencilNeighborhood I).card + (Ω \ stencilNeighborhood I).card = Ω.card :=
    Finset.card_inter_add_card_sdiff Ω (stencilNeighborhood I)
  have hle : (Ω ∩ stencilNeighborhood I).card ≤ (stencilNeighborhood I).card :=
    Finset.card_le_card Finset.inter_subset_right
  rw [heq]
  omega

/-- Factor-3 pigeonhole lower bound: any observation subset `Ω : Finset (Fin (m + 1))` contains at
least `Ω.card - 3 * I.card` indices outside `stencilNeighborhood I`. -/
theorem card_inter_sdiff_stencilNeighborhood_ge_sub_three_mul {m : ℕ}
    (I Ω : Finset (Fin (m + 1))) :
    Ω.card - 3 * I.card ≤
      (Ω ∩ (Finset.univ \ stencilNeighborhood I)).card := by
  have h1 := card_inter_sdiff_stencilNeighborhood_ge I Ω
  have h3 := card_stencilNeighborhood_le_three_mul I
  omega

/-- Whenever `k ≤ Ω.card - (stencilNeighborhood I).card`, `Ω` contains a `k`-element subset `W`
lying completely outside `stencilNeighborhood I`. -/
theorem exists_clean_subset_of_card_le {m k : ℕ}
    {I Ω : Finset (Fin (m + 1))}
    (hk : k ≤ Ω.card - (stencilNeighborhood I).card) :
    ∃ W : Finset (Fin (m + 1)),
      W.card = k ∧ W ⊆ Ω ∧ W ⊆ Finset.univ \ stencilNeighborhood I := by
  have hle : k ≤ (Ω ∩ (Finset.univ \ stencilNeighborhood I)).card :=
    hk.trans (card_inter_sdiff_stencilNeighborhood_ge I Ω)
  obtain ⟨W, hW_sub, hW_card⟩ := Finset.exists_subset_card_eq hle
  exact ⟨W, hW_card, hW_sub.trans Finset.inter_subset_left,
    hW_sub.trans Finset.inter_subset_right⟩

/-- Clean-subset injectivity transfer: if an index map `idx : Fin p → Fin (m + 1)` covers a
stencil-uncorrupted subset `W ⊆ Finset.univ \ stencilNeighborhood I` whose clean submatrix
`trimmedSubmatrix (libraryMatrix θ x) (W.orderEmbOfFin rfl)` has full column rank, then the
corrupted `p`-row submatrix `trimmedSubmatrix (libraryMatrix θ (corruptTrajectory x I η ε)) idx`
also has full column rank regardless of the outlier perturbations `(η, ε)` on `I`. -/
theorem injective_trimmedSubmatrix_corruptTrajectory_of_clean_subset {m N d p : ℕ}
    (θ : Fin d → (Fin N → ℝ) → ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    {I W : Finset (Fin (m + 1))} (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    {idx : Fin p → Fin (m + 1)}
    (hW_clean : W ⊆ Finset.univ \ stencilNeighborhood I)
    (hidx : ∀ ℓ ∈ W, ∃ j : Fin p, idx j = ℓ)
    (hinj : Function.Injective
      (trimmedSubmatrix (libraryMatrix θ x) (W.orderEmbOfFin rfl)).mulVec) :
    Function.Injective
      (trimmedSubmatrix (libraryMatrix θ (corruptTrajectory x I η ε)) idx).mulVec := by
  intro u v huv
  apply hinj
  ext r
  let ℓ : Fin (m + 1) := W.orderEmbOfFin rfl r
  have hℓ_W : ℓ ∈ W := Finset.orderEmbOfFin_mem W rfl r
  have hℓ_not : ℓ ∉ stencilNeighborhood I := (Finset.mem_sdiff.mp (hW_clean hℓ_W)).2
  obtain ⟨j, hj⟩ := hidx ℓ hℓ_W
  have hj_eq :
      (trimmedSubmatrix (libraryMatrix θ (corruptTrajectory x I η ε)) idx *ᵥ u) j =
        (trimmedSubmatrix (libraryMatrix θ (corruptTrajectory x I η ε)) idx *ᵥ v) j :=
    congrFun huv j
  rw [trimmedSubmatrix_mulVec_apply, trimmedSubmatrix_mulVec_apply, hj] at hj_eq
  have hrow := libraryMatrix_corruptTrajectory_of_notMem_stencilNeighborhood θ x η ε hℓ_not
  change libraryMatrix θ (corruptTrajectory x I η ε) ℓ ⬝ᵥ u =
    libraryMatrix θ (corruptTrajectory x I η ε) ℓ ⬝ᵥ v at hj_eq
  rw [hrow] at hj_eq
  rw [trimmedSubmatrix_mulVec_apply, trimmedSubmatrix_mulVec_apply]
  exact hj_eq

/-- Uniform submatrix injectivity under `k`-subset clean general position: if
`k ≤ p - (stencilNeighborhood I).card` and every `k`-element subset `W` of
`Finset.univ \ stencilNeighborhood I` gives an injective clean submatrix, then for every injective
selection `idx : Fin p → Fin (m + 1)` the corrupted submatrix
`trimmedSubmatrix (libraryMatrix θ (corruptTrajectory x I η ε)) idx` has full column rank. -/
theorem injective_trimmedSubmatrix_corruptTrajectory_of_k_general_position {m N d p k : ℕ}
    (θ : Fin d → (Fin N → ℝ) → ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    {I : Finset (Fin (m + 1))} (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    (hk : k ≤ p - (stencilNeighborhood I).card)
    (hgp : ∀ (W : Finset (Fin (m + 1))) (hW : W.card = k),
      W ⊆ Finset.univ \ stencilNeighborhood I →
        Function.Injective
          (trimmedSubmatrix (libraryMatrix θ x) (W.orderEmbOfFin hW)).mulVec)
    {idx : Fin p → Fin (m + 1)} (hidx : Function.Injective idx) :
    Function.Injective
      (trimmedSubmatrix (libraryMatrix θ (corruptTrajectory x I η ε)) idx).mulVec := by
  let Ω : Finset (Fin (m + 1)) := Finset.univ.image idx
  have hΩ_card : Ω.card = p := by
    rw [Finset.card_image_of_injective _ hidx, Finset.card_fin]
  have hk_Ω : k ≤ Ω.card - (stencilNeighborhood I).card := by omega
  obtain ⟨W, hW_card, hW_Ω, hW_clean⟩ := exists_clean_subset_of_card_le hk_Ω
  have hinj_W := hgp W hW_card hW_clean
  clear hk hk_Ω hgp
  subst hW_card
  refine injective_trimmedSubmatrix_corruptTrajectory_of_clean_subset θ x η ε hW_clean ?_ hinj_W
  intro ℓ hℓ
  rcases Finset.mem_image.mp (hW_Ω hℓ) with ⟨j, _, rfl⟩
  exact ⟨j, rfl⟩

/-- Factor-3 specialization of `injective_trimmedSubmatrix_corruptTrajectory_of_k_general_position`
at `p = targetInlierCount m 3 q` when `k ≤ targetInlierCount m 3 q - 3 * I.card`. -/
theorem injective_trimmedSubmatrix_corruptTrajectory_targetInlierCount_three {m N d k : ℕ}
    (θ : Fin d → (Fin N → ℝ) → ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    {I : Finset (Fin (m + 1))} {q : ℝ} (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    (hk : k ≤ targetInlierCount m 3 q - 3 * I.card)
    (hgp : ∀ (W : Finset (Fin (m + 1))) (hW : W.card = k),
      W ⊆ Finset.univ \ stencilNeighborhood I →
        Function.Injective
          (trimmedSubmatrix (libraryMatrix θ x) (W.orderEmbOfFin hW)).mulVec)
    {idx : Fin (targetInlierCount m 3 q) → Fin (m + 1)} (hidx : Function.Injective idx) :
    Function.Injective
      (trimmedSubmatrix (libraryMatrix θ (corruptTrajectory x I η ε)) idx).mulVec := by
  have h3 := card_stencilNeighborhood_le_three_mul I
  exact injective_trimmedSubmatrix_corruptTrajectory_of_k_general_position θ x η ε
    (by omega) hgp hidx

end PigeonholeAndSubmatrixInjectivity

/-! ### 2. Global Exact Recovery for `LTS` and `LOVO` under Arbitrary Adversarial Outliers -/

section GlobalLtsAndLovoRecovery

/-- Clean finite-difference exactness transfers unchanged to every row `ℓ ∉ stencilNeighborhood I`
of the corrupted regression problem `(libraryMatrix θ (corruptTrajectory x I η ε),
centralFiniteDiff Δt (corruptTrajectory x I η ε) i)`. -/
theorem corruptTrajectory_dotProduct_eq_of_notMem_stencilNeighborhood {m N d : ℕ}
    (θ : Fin d → (Fin N → ℝ) → ℝ) (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    {I : Finset (Fin (m + 1))} (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    {i : Fin N} {α_true : Fin d → ℝ}
    (hexact : ∀ ℓ ∉ stencilNeighborhood I,
      centralFiniteDiff Δt x i ℓ = libraryMatrix θ x ℓ ⬝ᵥ α_true)
    {ℓ : Fin (m + 1)} (hℓ : ℓ ∉ stencilNeighborhood I) :
    libraryMatrix θ (corruptTrajectory x I η ε) ℓ ⬝ᵥ α_true =
      centralFiniteDiff Δt (corruptTrajectory x I η ε) i ℓ := by
  rw [libraryMatrix_corruptTrajectory_of_notMem_stencilNeighborhood θ x η ε hℓ,
    centralFiniteDiff_corruptTrajectory_of_notMem_stencilNeighborhood Δt x η ε i hℓ,
    hexact ℓ hℓ]

/-- Outside `stencilNeighborhood I`, the corrupted squared residual at `α_true` vanishes whenever
clean finite differences match `libraryMatrix θ x ℓ ⬝ᵥ α_true`. -/
theorem sqResidual_corruptTrajectory_eq_zero_of_notMem_stencilNeighborhood {m N d : ℕ}
    (θ : Fin d → (Fin N → ℝ) → ℝ) (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    {I : Finset (Fin (m + 1))} (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    {i : Fin N} {α_true : Fin d → ℝ}
    (hexact : ∀ ℓ ∉ stencilNeighborhood I,
      centralFiniteDiff Δt x i ℓ = libraryMatrix θ x ℓ ⬝ᵥ α_true)
    {ℓ : Fin (m + 1)} (hℓ : ℓ ∉ stencilNeighborhood I) :
    sqResidual (libraryMatrix θ (corruptTrajectory x I η ε))
        (centralFiniteDiff Δt (corruptTrajectory x I η ε) i) α_true ℓ = 0 :=
  (sqResidual_eq_zero_iff _ _ α_true ℓ).mpr
    (corruptTrajectory_dotProduct_eq_of_notMem_stencilNeighborhood θ Δt x η ε hexact hℓ)

/-- Whenever at least `p` snapshots lie outside `stencilNeighborhood I` and clean finite
differences match `α_true` outside `stencilNeighborhood I`, `lovoObjective` on the corrupted
trajectory vanishes at `α_true` regardless of arbitrary perturbations `(η, ε)` on `I`. -/
theorem lovoObjective_corruptTrajectory_eq_zero {m N d p : ℕ}
    (θ : Fin d → (Fin N → ℝ) → ℝ) (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    {I : Finset (Fin (m + 1))} (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    {i : Fin N} (hp : p ≤ m + 1)
    (hp_clean : p ≤ (Finset.univ \ stencilNeighborhood I).card)
    {α_true : Fin d → ℝ}
    (hexact : ∀ ℓ ∉ stencilNeighborhood I,
      centralFiniteDiff Δt x i ℓ = libraryMatrix θ x ℓ ⬝ᵥ α_true) :
    lovoObjective (libraryMatrix θ (corruptTrajectory x I η ε))
        (centralFiniteDiff Δt (corruptTrajectory x I η ε) i) p hp α_true = 0 := by
  let A_hat := libraryMatrix θ (corruptTrajectory x I η ε)
  let b_hat := centralFiniteDiff Δt (corruptTrajectory x I η ε) i
  obtain ⟨Ω, hΩ_sub, hΩ_card⟩ := Finset.exists_subset_card_eq hp_clean
  have hΩ_zero : ltsSubsetObjective A_hat b_hat α_true Ω = 0 := by
    rw [ltsSubsetObjective_eq_zero_iff]
    intro ℓ hℓ
    exact corruptTrajectory_dotProduct_eq_of_notMem_stencilNeighborhood θ Δt x η ε hexact
      (Finset.mem_sdiff.mp (hΩ_sub hℓ)).2
  exact le_antisymm
    ((lovoObjective_le_ltsSubsetObjective A_hat b_hat p hp α_true hΩ_card).trans_eq hΩ_zero)
    (lovoObjective_nonneg A_hat b_hat p hp α_true)

/-- Zero-value characterization of `lovoObjective` under arbitrary adversarial outliers on `I`:
under `p ≤ |Finset.univ \ stencilNeighborhood I|`, clean finite-difference exactness, and
`k`-subset clean general position with `k ≤ p - |stencilNeighborhood I|`, `lovoObjective` vanishes
at `α` if and only if `α = α_true`. -/
theorem lovoObjective_corruptTrajectory_eq_zero_iff_eq {m N d p k : ℕ}
    (θ : Fin d → (Fin N → ℝ) → ℝ) (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    {I : Finset (Fin (m + 1))} (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    {i : Fin N} (hp : p ≤ m + 1)
    (hp_clean : p ≤ (Finset.univ \ stencilNeighborhood I).card)
    {α_true : Fin d → ℝ}
    (hexact : ∀ ℓ ∉ stencilNeighborhood I,
      centralFiniteDiff Δt x i ℓ = libraryMatrix θ x ℓ ⬝ᵥ α_true)
    (hk : k ≤ p - (stencilNeighborhood I).card)
    (hgp : ∀ (W : Finset (Fin (m + 1))) (hW : W.card = k),
      W ⊆ Finset.univ \ stencilNeighborhood I →
        Function.Injective
          (trimmedSubmatrix (libraryMatrix θ x) (W.orderEmbOfFin hW)).mulVec)
    (α : Fin d → ℝ) :
    lovoObjective (libraryMatrix θ (corruptTrajectory x I η ε))
        (centralFiniteDiff Δt (corruptTrajectory x I η ε) i) p hp α = 0 ↔
      α = α_true := by
  let A_hat := libraryMatrix θ (corruptTrajectory x I η ε)
  let b_hat := centralFiniteDiff Δt (corruptTrajectory x I η ε) i
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · let Ω := inlierFinset A_hat b_hat p hp α
    have hΩ_card : Ω.card = p := card_inlierFinset A_hat b_hat p hp α
    have hlts_zero : ltsSubsetObjective A_hat b_hat α Ω = 0 :=
      (ltsSubsetObjective_inlierFinset_eq_lovoObjective A_hat b_hat p hp α).trans hzero
    have hfit_Ω : ∀ ℓ ∈ Ω, A_hat ℓ ⬝ᵥ α = b_hat ℓ :=
      (ltsSubsetObjective_eq_zero_iff A_hat b_hat α Ω).mp hlts_zero
    have hk_Ω : k ≤ Ω.card - (stencilNeighborhood I).card := by omega
    obtain ⟨W, hW_card, hW_Ω, hW_clean⟩ := exists_clean_subset_of_card_le hk_Ω
    apply hgp W hW_card hW_clean
    ext r
    let ℓ : Fin (m + 1) := W.orderEmbOfFin hW_card r
    have hℓ_W : ℓ ∈ W := Finset.orderEmbOfFin_mem W hW_card r
    have hℓ_not : ℓ ∉ stencilNeighborhood I := (Finset.mem_sdiff.mp (hW_clean hℓ_W)).2
    rw [trimmedSubmatrix_mulVec_apply, trimmedSubmatrix_mulVec_apply]
    change libraryMatrix θ x ℓ ⬝ᵥ α = libraryMatrix θ x ℓ ⬝ᵥ α_true
    rw [← libraryMatrix_corruptTrajectory_of_notMem_stencilNeighborhood θ x η ε hℓ_not]
    change A_hat ℓ ⬝ᵥ α = A_hat ℓ ⬝ᵥ α_true
    rw [hfit_Ω ℓ (hW_Ω hℓ_W)]
    exact (corruptTrajectory_dotProduct_eq_of_notMem_stencilNeighborhood
      θ Δt x η ε hexact hℓ_not).symm
  · intro hα
    rw [hα]
    exact lovoObjective_corruptTrajectory_eq_zero θ Δt x η ε hp hp_clean hexact

/-- **Global exact recovery for `LOVO` under arbitrary adversarial outliers**: without any
initialization hypothesis or bound on `(η, ε)`, `α_true` is the unique global minimizer of
`lovoObjective` on `corruptTrajectory x I η ε` whenever `p` stencil-uncorrupted observations exist
and `k ≤ p - (stencilNeighborhood I).card` clean rows satisfy general position. -/
theorem isMinOn_lovoObjective_corruptTrajectory_iff_eq {m N d p k : ℕ}
    (θ : Fin d → (Fin N → ℝ) → ℝ) (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    {I : Finset (Fin (m + 1))} (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    {i : Fin N} (hp : p ≤ m + 1)
    (hp_clean : p ≤ (Finset.univ \ stencilNeighborhood I).card)
    {α_true : Fin d → ℝ}
    (hexact : ∀ ℓ ∉ stencilNeighborhood I,
      centralFiniteDiff Δt x i ℓ = libraryMatrix θ x ℓ ⬝ᵥ α_true)
    (hk : k ≤ p - (stencilNeighborhood I).card)
    (hgp : ∀ (W : Finset (Fin (m + 1))) (hW : W.card = k),
      W ⊆ Finset.univ \ stencilNeighborhood I →
        Function.Injective
          (trimmedSubmatrix (libraryMatrix θ x) (W.orderEmbOfFin hW)).mulVec)
    (α : Fin d → ℝ) :
    IsMinOn
        (lovoObjective (libraryMatrix θ (corruptTrajectory x I η ε))
          (centralFiniteDiff Δt (corruptTrajectory x I η ε) i) p hp)
        Set.univ α ↔
      α = α_true := by
  let A_hat := libraryMatrix θ (corruptTrajectory x I η ε)
  let b_hat := centralFiniteDiff Δt (corruptTrajectory x I η ε) i
  have htrue_zero : lovoObjective A_hat b_hat p hp α_true = 0 :=
    lovoObjective_corruptTrajectory_eq_zero θ Δt x η ε hp hp_clean hexact
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hle : lovoObjective A_hat b_hat p hp α ≤ lovoObjective A_hat b_hat p hp α_true :=
      hmin (Set.mem_univ α_true)
    have hzero : lovoObjective A_hat b_hat p hp α = 0 :=
      le_antisymm (hle.trans_eq htrue_zero) (lovoObjective_nonneg A_hat b_hat p hp α)
    exact (lovoObjective_corruptTrajectory_eq_zero_iff_eq
      θ Δt x η ε hp hp_clean hexact hk hgp α).mp hzero
  · intro hα β _
    change lovoObjective A_hat b_hat p hp α ≤ lovoObjective A_hat b_hat p hp β
    rw [hα, htrue_zero]
    exact lovoObjective_nonneg A_hat b_hat p hp β

/-- **Global exact recovery for combinatorial `LTS`**: `(α, Ω)` with `Ω.card = p` globally
minimizes `ltsSubsetObjective` on `corruptTrajectory x I η ε` if and only if `α = α_true` and `Ω`
achieves zero residual on every selected row. -/
theorem isMinOn_ltsSubsetObjective_corruptTrajectory_iff {m N d p k : ℕ}
    (θ : Fin d → (Fin N → ℝ) → ℝ) (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    {I : Finset (Fin (m + 1))} (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    {i : Fin N} (hp : p ≤ m + 1)
    (hp_clean : p ≤ (Finset.univ \ stencilNeighborhood I).card)
    {α_true : Fin d → ℝ}
    (hexact : ∀ ℓ ∉ stencilNeighborhood I,
      centralFiniteDiff Δt x i ℓ = libraryMatrix θ x ℓ ⬝ᵥ α_true)
    (hk : k ≤ p - (stencilNeighborhood I).card)
    (hgp : ∀ (W : Finset (Fin (m + 1))) (hW : W.card = k),
      W ⊆ Finset.univ \ stencilNeighborhood I →
        Function.Injective
          (trimmedSubmatrix (libraryMatrix θ x) (W.orderEmbOfFin hW)).mulVec)
    (α : Fin d → ℝ) {Ω : Finset (Fin (m + 1))} (hΩ : Ω.card = p) :
    IsMinOn
        (fun q : (Fin d → ℝ) × Finset (Fin (m + 1)) ↦
          ltsSubsetObjective (libraryMatrix θ (corruptTrajectory x I η ε))
            (centralFiniteDiff Δt (corruptTrajectory x I η ε) i) q.1 q.2)
        (Set.univ ×ˢ {S : Finset (Fin (m + 1)) | S.card = p}) (α, Ω) ↔
      α = α_true ∧
        ∀ ℓ ∈ Ω,
          libraryMatrix θ (corruptTrajectory x I η ε) ℓ ⬝ᵥ α_true =
            centralFiniteDiff Δt (corruptTrajectory x I η ε) i ℓ := by
  let A_hat := libraryMatrix θ (corruptTrajectory x I η ε)
  let b_hat := centralFiniteDiff Δt (corruptTrajectory x I η ε) i
  rw [isMinOn_ltsSubsetObjective_iff A_hat b_hat p hp α hΩ,
    isMinOn_lovoObjective_corruptTrajectory_iff_eq θ Δt x η ε hp hp_clean hexact hk hgp α]
  have htrue_zero : lovoObjective A_hat b_hat p hp α_true = 0 :=
    lovoObjective_corruptTrajectory_eq_zero θ Δt x η ε hp hp_clean hexact
  refine ⟨fun ⟨hα, heq⟩ ↦ ⟨hα, ?_⟩, fun ⟨hα, hfit⟩ ↦ ⟨hα, ?_⟩⟩
  · rw [hα, htrue_zero, ltsSubsetObjective_eq_zero_iff] at heq
    exact heq
  · rw [hα, htrue_zero, ltsSubsetObjective_eq_zero_iff]
    exact hfit

/-- Specialization of global `LOVO` exact recovery to the factor-3 heuristic inlier budget
`p = targetInlierCount m 3 q` whenever `(I.card : ℝ) ≤ q * (m + 1 : ℝ)`. -/
theorem isMinOn_lovoObjective_targetInlierCount_three_iff_eq {m N d k : ℕ}
    (θ : Fin d → (Fin N → ℝ) → ℝ) (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    {I : Finset (Fin (m + 1))} {q : ℝ} (hq : (I.card : ℝ) ≤ q * (m + 1 : ℝ))
    (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ) {i : Fin N}
    {α_true : Fin d → ℝ}
    (hexact : ∀ ℓ ∉ stencilNeighborhood I,
      centralFiniteDiff Δt x i ℓ = libraryMatrix θ x ℓ ⬝ᵥ α_true)
    (hk : k ≤ targetInlierCount m 3 q - (stencilNeighborhood I).card)
    (hgp : ∀ (W : Finset (Fin (m + 1))) (hW : W.card = k),
      W ⊆ Finset.univ \ stencilNeighborhood I →
        Function.Injective
          (trimmedSubmatrix (libraryMatrix θ x) (W.orderEmbOfFin hW)).mulVec)
    (α : Fin d → ℝ) :
    IsMinOn
        (lovoObjective (libraryMatrix θ (corruptTrajectory x I η ε))
          (centralFiniteDiff Δt (corruptTrajectory x I η ε) i)
          (targetInlierCount m 3 q) (targetInlierCount_le m 3 q))
        Set.univ α ↔
      α = α_true := by
  have hp_clean : targetInlierCount m 3 q ≤ (Finset.univ \ stencilNeighborhood I).card := by
    rw [card_sdiff_stencilNeighborhood]
    exact targetInlierCount_three_le_uncorrupted_of_card_le I hq
  exact isMinOn_lovoObjective_corruptTrajectory_iff_eq θ Δt x η ε
    (targetInlierCount_le m 3 q) hp_clean hexact hk hgp α

end GlobalLtsAndLovoRecovery

/-! ### 3. End-to-End Exact Recovery and Unit Support Accuracy for `ILTS` and `ILTS-SINDy` -/

section IltsAndIltsSindyExactRecovery

/-- **Initial `ILTS` active-set isolation**: if at least `p` stencil-uncorrupted observations in
`U₀ ⊆ Finset.univ \ stencilNeighborhood I` have strictly smaller initial squared residual at `α₀`
than every contaminated index in `stencilNeighborhood I`, then the initial `ILTS` active set
`iltsActiveSet A b p hp α₀ 0` contains zero contaminated indices. -/
theorem iltsActiveSet_zero_subset_sdiff_stencilNeighborhood {m d p : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin d) ℝ) (b : Fin (m + 1) → ℝ)
    {I : Finset (Fin (m + 1))} (hp : p ≤ m + 1) (α₀ : Fin d → ℝ)
    (hsep : ∃ U₀ ⊆ Finset.univ \ stencilNeighborhood I,
      p ≤ U₀.card ∧
        ∀ u ∈ U₀, ∀ s ∈ stencilNeighborhood I,
          sqResidual A b α₀ u < sqResidual A b α₀ s) :
    iltsActiveSet A b p hp α₀ 0 ⊆ Finset.univ \ stencilNeighborhood I := by
  obtain ⟨U₀, _, hp_U₀, hlt⟩ := hsep
  intro s hs_act
  rw [Finset.mem_sdiff]
  refine ⟨Finset.mem_univ s, fun hs_sten ↦ ?_⟩
  rw [iltsActiveSet_def, iltsCoeffSeq_zero, mem_inlierFinset] at hs_act
  obtain ⟨j, hj⟩ := hs_act
  let σ := residualSortPerm A b α₀
  let f : Fin (m + 1) → ℕ := fun u ↦ (σ.symm u).val
  have hf_inj : Function.Injective f := fun u₁ u₂ h ↦
    σ.symm.injective (Fin.ext h)
  have hsub : U₀.image f ⊆ Finset.range j.val := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨u, hu, rfl⟩
    rw [Finset.mem_range]
    by_contra hge
    have hj_le : (⟨j.val, lt_of_lt_of_le j.isLt hp⟩ : Fin (m + 1)) ≤ σ.symm u :=
      Fin.le_def.mpr (by simp only [f] at hge ⊢; omega)
    have hmono := sqResidual_residualSortPerm_mono A b α₀ hj_le
    dsimp only at hmono
    have hs_eq : σ ⟨j.val, lt_of_lt_of_le j.isLt hp⟩ = s := by
      rw [← inlierIndex_apply]; exact hj
    rw [hs_eq, σ.apply_symm_apply u] at hmono
    exact not_lt_of_ge hmono (hlt u hu s hs_sten)
  have hcard : U₀.card ≤ j.val := by
    calc U₀.card
        = (U₀.image f).card := (Finset.card_image_of_injective U₀ hf_inj).symm
      _ ≤ (Finset.range j.val).card := Finset.card_le_card hsub
      _ = j.val := Finset.card_range j.val
  exact absurd (hp_U₀.trans hcard) (Nat.not_le_of_lt j.isLt)

/-- **Unit outlier detection recall at step `0` of `ILTS`**: when `I` is nonempty and initial
residual separation holds at `α₀`, the complement `Finset.univ \ iltsActiveSet A b p hp α₀ 0`
captures every true outlier index in `I` (`outlierRecall = 1`). -/
theorem outlierRecall_compl_iltsActiveSet_zero_eq_one {m d p : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin d) ℝ) (b : Fin (m + 1) → ℝ)
    {I : Finset (Fin (m + 1))} (hI : I.Nonempty) (hp : p ≤ m + 1) (α₀ : Fin d → ℝ)
    (hsep : ∃ U₀ ⊆ Finset.univ \ stencilNeighborhood I,
      p ≤ U₀.card ∧
        ∀ u ∈ U₀, ∀ s ∈ stencilNeighborhood I,
          sqResidual A b α₀ u < sqResidual A b α₀ s) :
    outlierRecall I (Finset.univ \ iltsActiveSet A b p hp α₀ 0) = 1 := by
  have hclean := iltsActiveSet_zero_subset_sdiff_stencilNeighborhood A b hp α₀ hsep
  rw [outlierRecall_eq_one_iff hI]
  intro s hs
  rw [Finset.mem_sdiff]
  refine ⟨Finset.mem_univ s, fun hs_act ↦ ?_⟩
  exact (Finset.mem_sdiff.mp (hclean hs_act)).2 (subset_stencilNeighborhood I hs)

/-- **One-step C-step parameter recovery**: under clean finite-difference exactness, `k`-subset
clean general position (`k ≤ p - |stencilNeighborhood I|`), and initial residual separation at `α₀`,
the very first `ILTS` least-squares update recovers `iltsCoeffSeq ... 1 = α_true`. -/
theorem iltsCoeffSeq_one_eq_true {m N d p k : ℕ}
    (θ : Fin d → (Fin N → ℝ) → ℝ) (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    {I : Finset (Fin (m + 1))} (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    {i : Fin N} (hp : p ≤ m + 1) {α₀ α_true : Fin d → ℝ}
    (hexact : ∀ ℓ ∉ stencilNeighborhood I,
      centralFiniteDiff Δt x i ℓ = libraryMatrix θ x ℓ ⬝ᵥ α_true)
    (hk : k ≤ p - (stencilNeighborhood I).card)
    (hgp : ∀ (W : Finset (Fin (m + 1))) (hW : W.card = k),
      W ⊆ Finset.univ \ stencilNeighborhood I →
        Function.Injective
          (trimmedSubmatrix (libraryMatrix θ x) (W.orderEmbOfFin hW)).mulVec)
    (hsep : ∃ U₀ ⊆ Finset.univ \ stencilNeighborhood I,
      p ≤ U₀.card ∧
        ∀ u ∈ U₀, ∀ s ∈ stencilNeighborhood I,
          sqResidual (libraryMatrix θ (corruptTrajectory x I η ε))
              (centralFiniteDiff Δt (corruptTrajectory x I η ε) i) α₀ u <
            sqResidual (libraryMatrix θ (corruptTrajectory x I η ε))
              (centralFiniteDiff Δt (corruptTrajectory x I η ε) i) α₀ s) :
    iltsCoeffSeq (libraryMatrix θ (corruptTrajectory x I η ε))
        (centralFiniteDiff Δt (corruptTrajectory x I η ε) i) p hp α₀ 1 = α_true := by
  let A_hat := libraryMatrix θ (corruptTrajectory x I η ε)
  let b_hat := centralFiniteDiff Δt (corruptTrajectory x I η ε) i
  let idx₀ := inlierIndex A_hat b_hat p hp α₀
  have hclean0 := iltsActiveSet_zero_subset_sdiff_stencilNeighborhood A_hat b_hat hp α₀ hsep
  have hinj0 : Function.Injective (trimmedSubmatrix A_hat idx₀).mulVec :=
    injective_trimmedSubmatrix_corruptTrajectory_of_k_general_position θ x η ε hk hgp
      (inlierIndex_injective A_hat b_hat p hp α₀)
  have hb0_eq : trimmedSubvec b_hat idx₀ = trimmedSubmatrix A_hat idx₀ *ᵥ α_true := by
    ext j
    have hj_mem : idx₀ j ∈ iltsActiveSet A_hat b_hat p hp α₀ 0 := by
      rw [iltsActiveSet_def, iltsCoeffSeq_zero, mem_inlierFinset]
      exact ⟨j, rfl⟩
    have hj_not : idx₀ j ∉ stencilNeighborhood I :=
      (Finset.mem_sdiff.mp (hclean0 hj_mem)).2
    rw [trimmedSubvec_apply, trimmedSubmatrix_mulVec_apply]
    exact (corruptTrajectory_dotProduct_eq_of_notMem_stencilNeighborhood
      θ Δt x η ε hexact hj_not).symm
  rw [iltsCoeffSeq_succ, iltsCoeffSeq_zero]
  change olsMinSolution (trimmedSubmatrix A_hat idx₀) (trimmedSubvec b_hat idx₀) = α_true
  rw [hb0_eq]
  exact olsMinSolution_mulVec_of_injective hinj0 α_true

/-- At iteration `1` of `ILTS`, the trimmed squared-residual sum vanishes (`r^{(1)} = 0`). -/
theorem iltsResidualSeq_one_eq_zero {m N d p k : ℕ}
    (θ : Fin d → (Fin N → ℝ) → ℝ) (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    {I : Finset (Fin (m + 1))} (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    {i : Fin N} (hp : p ≤ m + 1) {α₀ α_true : Fin d → ℝ}
    (hexact : ∀ ℓ ∉ stencilNeighborhood I,
      centralFiniteDiff Δt x i ℓ = libraryMatrix θ x ℓ ⬝ᵥ α_true)
    (hk : k ≤ p - (stencilNeighborhood I).card)
    (hgp : ∀ (W : Finset (Fin (m + 1))) (hW : W.card = k),
      W ⊆ Finset.univ \ stencilNeighborhood I →
        Function.Injective
          (trimmedSubmatrix (libraryMatrix θ x) (W.orderEmbOfFin hW)).mulVec)
    (hsep : ∃ U₀ ⊆ Finset.univ \ stencilNeighborhood I,
      p ≤ U₀.card ∧
        ∀ u ∈ U₀, ∀ s ∈ stencilNeighborhood I,
          sqResidual (libraryMatrix θ (corruptTrajectory x I η ε))
              (centralFiniteDiff Δt (corruptTrajectory x I η ε) i) α₀ u <
            sqResidual (libraryMatrix θ (corruptTrajectory x I η ε))
              (centralFiniteDiff Δt (corruptTrajectory x I η ε) i) α₀ s) :
    iltsResidualSeq (libraryMatrix θ (corruptTrajectory x I η ε))
        (centralFiniteDiff Δt (corruptTrajectory x I η ε) i) p hp α₀ 1 = 0 := by
  have hα1 := iltsCoeffSeq_one_eq_true θ Δt x η ε hp hexact hk hgp hsep
  obtain ⟨U₀, hU₀_sub, hp_U₀, _⟩ := hsep
  have hp_clean : p ≤ (Finset.univ \ stencilNeighborhood I).card :=
    hp_U₀.trans (Finset.card_le_card hU₀_sub)
  have hlovo0 := lovoObjective_corruptTrajectory_eq_zero θ Δt x η ε hp hp_clean hexact
  rw [iltsResidualSeq_def, hα1]
  rw [lovoObjective_def] at hlovo0
  linarith

/-- **End-to-end exact recovery of `ILTS` on corrupted trajectories**: under clean finite-difference
exactness, `k`-subset clean general position (`k ≤ p - |stencilNeighborhood I|`), and initial
residual separation at `α₀`, `ILTS` halts in at most `2` steps (and in exactly `2` steps whenever
`α₀ ≠ α_true`), returning `(α_true, \hat{A}, \hat{b})` with `\hat{b} = \hat{A} *ᵥ α_true` and
`Function.Injective \hat{A}.mulVec`. -/
theorem ilts_corruptTrajectory_exact_recovery {m N d p k : ℕ}
    (θ : Fin d → (Fin N → ℝ) → ℝ) (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    {I : Finset (Fin (m + 1))} (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    {i : Fin N} (hp : p ≤ m + 1) {α₀ α_true : Fin d → ℝ}
    (hexact : ∀ ℓ ∉ stencilNeighborhood I,
      centralFiniteDiff Δt x i ℓ = libraryMatrix θ x ℓ ⬝ᵥ α_true)
    (hk : k ≤ p - (stencilNeighborhood I).card)
    (hgp : ∀ (W : Finset (Fin (m + 1))) (hW : W.card = k),
      W ⊆ Finset.univ \ stencilNeighborhood I →
        Function.Injective
          (trimmedSubmatrix (libraryMatrix θ x) (W.orderEmbOfFin hW)).mulVec)
    (hsep : ∃ U₀ ⊆ Finset.univ \ stencilNeighborhood I,
      p ≤ U₀.card ∧
        ∀ u ∈ U₀, ∀ s ∈ stencilNeighborhood I,
          sqResidual (libraryMatrix θ (corruptTrajectory x I η ε))
              (centralFiniteDiff Δt (corruptTrajectory x I η ε) i) α₀ u <
            sqResidual (libraryMatrix θ (corruptTrajectory x I η ε))
              (centralFiniteDiff Δt (corruptTrajectory x I η ε) i) α₀ s) :
    let A_hat := libraryMatrix θ (corruptTrajectory x I η ε)
    let b_hat := centralFiniteDiff Δt (corruptTrajectory x I η ε) i
    iltsStopStep A_hat b_hat p hp α₀ ≤ 2 ∧
      (α₀ ≠ α_true → iltsStopStep A_hat b_hat p hp α₀ = 2) ∧
      (ilts A_hat b_hat p hp α₀).1 = α_true ∧
      (ilts A_hat b_hat p hp α₀).2.2 = (ilts A_hat b_hat p hp α₀).2.1 *ᵥ α_true ∧
      Function.Injective (ilts A_hat b_hat p hp α₀).2.1.mulVec := by
  intro A_hat b_hat
  have hα1 : iltsCoeffSeq A_hat b_hat p hp α₀ 1 = α_true :=
    iltsCoeffSeq_one_eq_true θ Δt x η ε hp hexact hk hgp hsep
  have hr1 : iltsResidualSeq A_hat b_hat p hp α₀ 1 = 0 :=
    iltsResidualSeq_one_eq_zero θ Δt x η ε hp hexact hk hgp hsep
  obtain ⟨U₀, hU₀_sub, hp_U₀, _⟩ := hsep
  have hp_clean : p ≤ (Finset.univ \ stencilNeighborhood I).card :=
    hp_U₀.trans (Finset.card_le_card hU₀_sub)
  have hlovo0 : lovoObjective A_hat b_hat p hp α_true = 0 :=
    lovoObjective_corruptTrajectory_eq_zero θ Δt x η ε hp hp_clean hexact
  have hstop_ge1 : 1 ≤ iltsStopStep A_hat b_hat p hp α₀ :=
    one_le_iltsStopStep A_hat b_hat p hp α₀
  have hstop_le2 : iltsStopStep A_hat b_hat p hp α₀ ≤ 2 := by
    by_contra hgt
    have hlt2 := iltsResidualSeq_lt_of_lt_iltsStopStep A_hat b_hat p hp α₀
      (by omega : 1 ≤ 2) (by omega)
    have hnonneg2 := iltsResidualSeq_nonneg A_hat b_hat p hp α₀ 2
    rw [hr1] at hlt2
    linarith
  have hstop_eq2 : α₀ ≠ α_true → iltsStopStep A_hat b_hat p hp α₀ = 2 := by
    intro hne
    have hnot1 : iltsStopStep A_hat b_hat p hp α₀ ≠ 1 := by
      intro heq1
      have hspec := (isIltsStoppingStep_iltsStopStep A_hat b_hat p hp α₀).2
      rw [heq1, hr1] at hspec
      have hr0_zero : iltsResidualSeq A_hat b_hat p hp α₀ 0 = 0 :=
        le_antisymm hspec (iltsResidualSeq_nonneg A_hat b_hat p hp α₀ 0)
      have hlovo_α0 : lovoObjective A_hat b_hat p hp α₀ = 0 := by
        rw [lovoObjective_def]
        rw [iltsResidualSeq_def, iltsCoeffSeq_zero] at hr0_zero
        linarith
      exact hne ((lovoObjective_corruptTrajectory_eq_zero_iff_eq
        θ Δt x η ε hp hp_clean hexact hk hgp α₀).mp hlovo_α0)
    omega
  have hinj_all : ∀ t : ℕ,
      Function.Injective (iltsCleanMatrix A_hat b_hat p hp α₀ t).mulVec := fun t ↦ by
    rw [iltsCleanMatrix_def]
    exact injective_trimmedSubmatrix_corruptTrajectory_of_k_general_position θ x η ε hk hgp
      (inlierIndex_injective A_hat b_hat p hp _)
  have hclean1 :
      iltsCleanVec A_hat b_hat p hp α₀ 1 = iltsCleanMatrix A_hat b_hat p hp α₀ 1 *ᵥ α_true := by
    have hls0 : sindyLsObjective (iltsCleanMatrix A_hat b_hat p hp α₀ 1)
        (iltsCleanVec A_hat b_hat p hp α₀ 1) α_true = 0 := by
      rw [sindyLsObjective_iltsClean_eq_ltsSubsetObjective, iltsActiveSet_def, hα1,
        ltsSubsetObjective_inlierFinset_eq_lovoObjective, hlovo0]
    exact ((sindyLsObjective_eq_zero_iff _ _ α_true).mp hls0).symm
  have hα2 : iltsCoeffSeq A_hat b_hat p hp α₀ 2 = α_true := by
    rw [iltsCoeffSeq_succ]
    change olsMinSolution (iltsCleanMatrix A_hat b_hat p hp α₀ 1)
      (iltsCleanVec A_hat b_hat p hp α₀ 1) = α_true
    rw [hclean1]
    exact olsMinSolution_mulVec_of_injective (hinj_all 1) α_true
  have hclean2 :
      iltsCleanVec A_hat b_hat p hp α₀ 2 = iltsCleanMatrix A_hat b_hat p hp α₀ 2 *ᵥ α_true := by
    have hmat2 : iltsCleanMatrix A_hat b_hat p hp α₀ 2 =
        iltsCleanMatrix A_hat b_hat p hp α₀ 1 := by
      rw [iltsCleanMatrix_def, iltsCleanMatrix_def, hα2, hα1]
    have hvec2 : iltsCleanVec A_hat b_hat p hp α₀ 2 =
        iltsCleanVec A_hat b_hat p hp α₀ 1 := by
      rw [iltsCleanVec_def, iltsCleanVec_def, hα2, hα1]
    rw [hvec2, hmat2]
    exact hclean1
  refine ⟨hstop_le2, hstop_eq2, ?_, ?_, ?_⟩
  · rw [ilts_def]
    have hcases : iltsStopStep A_hat b_hat p hp α₀ = 1 ∨
        iltsStopStep A_hat b_hat p hp α₀ = 2 := by omega
    rcases hcases with h1 | h2 <;> [rw [h1, hα1]; rw [h2, hα2]]
  · rw [ilts_def]
    have hcases : iltsStopStep A_hat b_hat p hp α₀ = 1 ∨
        iltsStopStep A_hat b_hat p hp α₀ = 2 := by omega
    rcases hcases with h1 | h2 <;> [rw [h1, hclean1]; rw [h2, hclean2]]
  · rw [ilts_def]
    exact hinj_all (iltsStopStep A_hat b_hat p hp α₀)

/-- **Single-state `ILTS-SINDy` exact sparse parameter recovery**: under clean finite-difference
exactness, `k`-subset clean general position, initial OLS residual separation, `0 < lam`, and strict
threshold gap `∀ j, α_true j ≠ 0 → lam < |α_true j|`, `iltsSindy` recovers `α_true` identically
despite arbitrary outlier contamination on `I`. -/
theorem iltsSindy_corruptTrajectory_exact_recovery {m N d p k : ℕ}
    (θ : Fin d → (Fin N → ℝ) → ℝ) (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    {I : Finset (Fin (m + 1))} (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    {i : Fin N} (hp : p ≤ m + 1) {lam : ℝ} {α_true : Fin d → ℝ}
    (hexact : ∀ ℓ ∉ stencilNeighborhood I,
      centralFiniteDiff Δt x i ℓ = libraryMatrix θ x ℓ ⬝ᵥ α_true)
    (hk : k ≤ p - (stencilNeighborhood I).card)
    (hgp : ∀ (W : Finset (Fin (m + 1))) (hW : W.card = k),
      W ⊆ Finset.univ \ stencilNeighborhood I →
        Function.Injective
          (trimmedSubmatrix (libraryMatrix θ x) (W.orderEmbOfFin hW)).mulVec)
    (hsep : ∃ U₀ ⊆ Finset.univ \ stencilNeighborhood I,
      p ≤ U₀.card ∧
        ∀ u ∈ U₀, ∀ s ∈ stencilNeighborhood I,
          sqResidual (libraryMatrix θ (corruptTrajectory x I η ε))
              (centralFiniteDiff Δt (corruptTrajectory x I η ε) i)
              (olsMinSolution (libraryMatrix θ (corruptTrajectory x I η ε))
                (centralFiniteDiff Δt (corruptTrajectory x I η ε) i)) u <
            sqResidual (libraryMatrix θ (corruptTrajectory x I η ε))
              (centralFiniteDiff Δt (corruptTrajectory x I η ε) i)
              (olsMinSolution (libraryMatrix θ (corruptTrajectory x I η ε))
                (centralFiniteDiff Δt (corruptTrajectory x I η ε) i)) s)
    (hlam : 0 < lam)
    (hgap : ∀ j : Fin d, α_true j ≠ 0 → lam < |α_true j|) :
    iltsSindy (libraryMatrix θ (corruptTrajectory x I η ε))
        (centralFiniteDiff Δt (corruptTrajectory x I η ε) i) p hp lam = α_true := by
  obtain ⟨_, _, _, hb_clean, hinj_clean⟩ :=
    ilts_corruptTrajectory_exact_recovery θ Δt x η ε hp hexact hk hgp hsep
  rw [iltsSindy_def, hb_clean]
  exact stls_exact_recovery_of_injective hinj_clean hlam hgap

/-- **Unit single-state support recovery accuracy for `ILTS-SINDy`**: for `0 < d`, `iltsSindy`
achieves `supportAccuracy (vecSupport α_true) (vecSupport (iltsSindy ...)) = 1`. -/
theorem supportAccuracy_iltsSindy_corruptTrajectory_eq_one {m N d p k : ℕ}
    (hd : 0 < d) (θ : Fin d → (Fin N → ℝ) → ℝ) (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    {I : Finset (Fin (m + 1))} (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    {i : Fin N} (hp : p ≤ m + 1) {lam : ℝ} {α_true : Fin d → ℝ}
    (hexact : ∀ ℓ ∉ stencilNeighborhood I,
      centralFiniteDiff Δt x i ℓ = libraryMatrix θ x ℓ ⬝ᵥ α_true)
    (hk : k ≤ p - (stencilNeighborhood I).card)
    (hgp : ∀ (W : Finset (Fin (m + 1))) (hW : W.card = k),
      W ⊆ Finset.univ \ stencilNeighborhood I →
        Function.Injective
          (trimmedSubmatrix (libraryMatrix θ x) (W.orderEmbOfFin hW)).mulVec)
    (hsep : ∃ U₀ ⊆ Finset.univ \ stencilNeighborhood I,
      p ≤ U₀.card ∧
        ∀ u ∈ U₀, ∀ s ∈ stencilNeighborhood I,
          sqResidual (libraryMatrix θ (corruptTrajectory x I η ε))
              (centralFiniteDiff Δt (corruptTrajectory x I η ε) i)
              (olsMinSolution (libraryMatrix θ (corruptTrajectory x I η ε))
                (centralFiniteDiff Δt (corruptTrajectory x I η ε) i)) u <
            sqResidual (libraryMatrix θ (corruptTrajectory x I η ε))
              (centralFiniteDiff Δt (corruptTrajectory x I η ε) i)
              (olsMinSolution (libraryMatrix θ (corruptTrajectory x I η ε))
                (centralFiniteDiff Δt (corruptTrajectory x I η ε) i)) s)
    (hlam : 0 < lam)
    (hgap : ∀ j : Fin d, α_true j ≠ 0 → lam < |α_true j|) :
    supportAccuracy (vecSupport α_true)
        (vecSupport (iltsSindy (libraryMatrix θ (corruptTrajectory x I η ε))
          (centralFiniteDiff Δt (corruptTrajectory x I η ε) i) p hp lam)) = 1 := by
  rw [iltsSindy_corruptTrajectory_exact_recovery θ Δt x η ε hp hexact hk hgp hsep hlam hgap]
  exact (supportAccuracy_vecSupport_eq_one_iff hd α_true α_true).mpr rfl

/-- **Full-system `ILTS-SINDy` exact coefficient and support recovery**: for an `N`-state system
(`0 < N`, `0 < d`) satisfying clean finite-difference exactness, `k`-subset clean general position,
initial OLS residual separation, and strict threshold gap on each state `i : Fin N`,
`iltsSindySystem` recovers `α_sys` identically and achieves unit `supportAccuracy`. -/
theorem iltsSindySystem_corruptTrajectory_exact_recovery {m N d p k : ℕ}
    (hN : 0 < N) (hd : 0 < d)
    (θ : Fin d → (Fin N → ℝ) → ℝ) (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    {I : Finset (Fin (m + 1))} (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    (hp : p ≤ m + 1) {lam : ℝ} {α_sys : Matrix (Fin N) (Fin d) ℝ}
    (hexact : ∀ i : Fin N, ∀ ℓ ∉ stencilNeighborhood I,
      centralFiniteDiff Δt x i ℓ = libraryMatrix θ x ℓ ⬝ᵥ α_sys i)
    (hk : k ≤ p - (stencilNeighborhood I).card)
    (hgp : ∀ (W : Finset (Fin (m + 1))) (hW : W.card = k),
      W ⊆ Finset.univ \ stencilNeighborhood I →
        Function.Injective
          (trimmedSubmatrix (libraryMatrix θ x) (W.orderEmbOfFin hW)).mulVec)
    (hsep : ∀ i : Fin N, ∃ U₀ ⊆ Finset.univ \ stencilNeighborhood I,
      p ≤ U₀.card ∧
        ∀ u ∈ U₀, ∀ s ∈ stencilNeighborhood I,
          sqResidual (libraryMatrix θ (corruptTrajectory x I η ε))
              (centralFiniteDiff Δt (corruptTrajectory x I η ε) i)
              (olsMinSolution (libraryMatrix θ (corruptTrajectory x I η ε))
                (centralFiniteDiff Δt (corruptTrajectory x I η ε) i)) u <
            sqResidual (libraryMatrix θ (corruptTrajectory x I η ε))
              (centralFiniteDiff Δt (corruptTrajectory x I η ε) i)
              (olsMinSolution (libraryMatrix θ (corruptTrajectory x I η ε))
                (centralFiniteDiff Δt (corruptTrajectory x I η ε) i)) s)
    (hlam : 0 < lam)
    (hgap : ∀ i : Fin N, ∀ j : Fin d, α_sys i j ≠ 0 → lam < |α_sys i j|) :
    iltsSindySystem θ Δt (corruptTrajectory x I η ε) p hp lam = α_sys ∧
      supportAccuracy (coeffSupport α_sys)
        (coeffSupport (iltsSindySystem θ Δt (corruptTrajectory x I η ε) p hp lam)) = 1 := by
  have heq : iltsSindySystem θ Δt (corruptTrajectory x I η ε) p hp lam = α_sys := by
    ext i j
    rw [iltsSindySystem_apply,
      iltsSindy_corruptTrajectory_exact_recovery θ Δt x η ε hp (hexact i) hk hgp (hsep i)
        hlam (hgap i)]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact (supportAccuracy_coeffSupport_eq_one_iff hN hd α_sys α_sys).mpr rfl

/-- Specialization of `iltsSindySystem_corruptTrajectory_exact_recovery` to the factor-3 target
inlier budget `p = targetInlierCount m 3 q`. -/
theorem iltsSindySystem_targetInlierCount_three_exact_recovery {m N d k : ℕ}
    (hN : 0 < N) (hd : 0 < d)
    (θ : Fin d → (Fin N → ℝ) → ℝ) (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    {I : Finset (Fin (m + 1))} {q : ℝ} (η : ℝ) (ε : Fin (m + 1) → Fin N → ℝ)
    {lam : ℝ} {α_sys : Matrix (Fin N) (Fin d) ℝ}
    (hexact : ∀ i : Fin N, ∀ ℓ ∉ stencilNeighborhood I,
      centralFiniteDiff Δt x i ℓ = libraryMatrix θ x ℓ ⬝ᵥ α_sys i)
    (hk : k ≤ targetInlierCount m 3 q - (stencilNeighborhood I).card)
    (hgp : ∀ (W : Finset (Fin (m + 1))) (hW : W.card = k),
      W ⊆ Finset.univ \ stencilNeighborhood I →
        Function.Injective
          (trimmedSubmatrix (libraryMatrix θ x) (W.orderEmbOfFin hW)).mulVec)
    (hsep : ∀ i : Fin N, ∃ U₀ ⊆ Finset.univ \ stencilNeighborhood I,
      targetInlierCount m 3 q ≤ U₀.card ∧
        ∀ u ∈ U₀, ∀ s ∈ stencilNeighborhood I,
          sqResidual (libraryMatrix θ (corruptTrajectory x I η ε))
              (centralFiniteDiff Δt (corruptTrajectory x I η ε) i)
              (olsMinSolution (libraryMatrix θ (corruptTrajectory x I η ε))
                (centralFiniteDiff Δt (corruptTrajectory x I η ε) i)) u <
            sqResidual (libraryMatrix θ (corruptTrajectory x I η ε))
              (centralFiniteDiff Δt (corruptTrajectory x I η ε) i)
              (olsMinSolution (libraryMatrix θ (corruptTrajectory x I η ε))
                (centralFiniteDiff Δt (corruptTrajectory x I η ε) i)) s)
    (hlam : 0 < lam)
    (hgap : ∀ i : Fin N, ∀ j : Fin d, α_sys i j ≠ 0 → lam < |α_sys i j|) :
    iltsSindySystem θ Δt (corruptTrajectory x I η ε)
        (targetInlierCount m 3 q) (targetInlierCount_le m 3 q) lam = α_sys ∧
      supportAccuracy (coeffSupport α_sys)
        (coeffSupport (iltsSindySystem θ Δt (corruptTrajectory x I η ε)
          (targetInlierCount m 3 q) (targetInlierCount_le m 3 q) lam)) = 1 :=
  iltsSindySystem_corruptTrajectory_exact_recovery hN hd θ Δt x η ε
    (targetInlierCount_le m 3 q) hexact hk hgp hsep hlam hgap

/-- **Multi-trial exact recovery synthesis**: across `S > 0` corrupted trajectory realizations
`(I s, ε s)` each satisfying the exact-recovery conditions, `iltsSindySystem` achieves both
`meanSupportAccuracy = 1` and `exactRecoveryRate = 1`. -/
theorem meanSupportAccuracy_and_exactRecoveryRate_iltsSindySystem_eq_one {S m N d p k : ℕ}
    (hS : 0 < S) (hN : 0 < N) (hd : 0 < d)
    (θ : Fin d → (Fin N → ℝ) → ℝ) (Δt : ℝ) (x : Fin (m + 1) → Fin N → ℝ)
    (I : Fin S → Finset (Fin (m + 1))) (η : ℝ) (ε : Fin S → Fin (m + 1) → Fin N → ℝ)
    (hp : p ≤ m + 1) {lam : ℝ} {α_sys : Matrix (Fin N) (Fin d) ℝ}
    (hexact : ∀ s : Fin S, ∀ i : Fin N, ∀ ℓ ∉ stencilNeighborhood (I s),
      centralFiniteDiff Δt x i ℓ = libraryMatrix θ x ℓ ⬝ᵥ α_sys i)
    (hk : ∀ s : Fin S, k ≤ p - (stencilNeighborhood (I s)).card)
    (hgp : ∀ (s : Fin S) (W : Finset (Fin (m + 1))) (hW : W.card = k),
      W ⊆ Finset.univ \ stencilNeighborhood (I s) →
        Function.Injective
          (trimmedSubmatrix (libraryMatrix θ x) (W.orderEmbOfFin hW)).mulVec)
    (hsep : ∀ (s : Fin S) (i : Fin N), ∃ U₀ ⊆ Finset.univ \ stencilNeighborhood (I s),
      p ≤ U₀.card ∧
        ∀ u ∈ U₀, ∀ r ∈ stencilNeighborhood (I s),
          sqResidual (libraryMatrix θ (corruptTrajectory x (I s) η (ε s)))
              (centralFiniteDiff Δt (corruptTrajectory x (I s) η (ε s)) i)
              (olsMinSolution (libraryMatrix θ (corruptTrajectory x (I s) η (ε s)))
                (centralFiniteDiff Δt (corruptTrajectory x (I s) η (ε s)) i)) u <
            sqResidual (libraryMatrix θ (corruptTrajectory x (I s) η (ε s)))
              (centralFiniteDiff Δt (corruptTrajectory x (I s) η (ε s)) i)
              (olsMinSolution (libraryMatrix θ (corruptTrajectory x (I s) η (ε s)))
                (centralFiniteDiff Δt (corruptTrajectory x (I s) η (ε s)) i)) r)
    (hlam : 0 < lam)
    (hgap : ∀ i : Fin N, ∀ j : Fin d, α_sys i j ≠ 0 → lam < |α_sys i j|) :
    let acc : Fin S → ℝ := fun s ↦
      supportAccuracy (coeffSupport α_sys)
        (coeffSupport
          (iltsSindySystem θ Δt (corruptTrajectory x (I s) η (ε s)) p hp lam))
    meanSupportAccuracy acc = 1 ∧ exactRecoveryRate acc = 1 := by
  intro acc
  have hall : ∀ s : Fin S, acc s = 1 := fun s ↦
    (iltsSindySystem_corruptTrajectory_exact_recovery hN hd θ Δt x η (ε s) hp
      (hexact s) (hk s) (hgp s) (hsep s) hlam hgap).2
  have hbounds : ∀ s : Fin S, 0 ≤ acc s ∧ acc s ≤ 1 := fun s ↦
    ⟨supportAccuracy_nonneg _ _, supportAccuracy_le_one _ _⟩
  exact ⟨(meanSupportAccuracy_eq_one_iff_forall hS hbounds).mpr hall,
    (exactRecoveryRate_eq_one_iff_forall hS acc).mpr hall⟩

/-- Continuous-to-discrete exactness bridge: along a continuous-time trajectory `x_cont` solving
`IsSindySolution θ α_sys x_cont` whose `i`-th state coordinate is affine in time, uniform-grid
sampling at `t_ℓ = t₀ + ℓ * Δt` (`Δt ≠ 0`, `0 < m`) satisfies exact finite-difference regression
`centralFiniteDiff Δt x_grid i ℓ = libraryMatrix θ x_grid ℓ ⬝ᵥ α_sys i` at every grid index `ℓ`. -/
theorem isSindySolution_affine_centralFiniteDiff_eq_dotProduct {m N d : ℕ}
    {θ : Fin d → (Fin N → ℝ) → ℝ} {α_sys : Matrix (Fin N) (Fin d) ℝ}
    {x_cont : ℝ → Fin N → ℝ} (hsol : IsSindySolution θ α_sys x_cont)
    {Δt : ℝ} (hΔt : Δt ≠ 0) (hm : 0 < m) (c₀ c₁ t₀ : ℝ) {i : Fin N}
    (haff : ∀ τ : ℝ, x_cont τ i = c₀ + c₁ * τ) (ℓ : Fin (m + 1)) :
    let x_grid : Fin (m + 1) → Fin N → ℝ := fun k ↦ x_cont (t₀ + (k.val : ℝ) * Δt)
    centralFiniteDiff Δt x_grid i ℓ = libraryMatrix θ x_grid ℓ ⬝ᵥ α_sys i := by
  intro x_grid
  have hfd : centralFiniteDiff Δt x_grid i ℓ = c₁ :=
    centralFiniteDiff_affine hΔt hm c₀ c₁ t₀
      (fun k ↦ by dsimp [x_grid]; rw [haff]) ℓ
  have hderiv_aff : HasDerivAt (fun τ ↦ x_cont τ i) c₁ (t₀ + (ℓ.val : ℝ) * Δt) := by
    have hfun : (fun τ ↦ x_cont τ i) = fun τ ↦ c₀ + c₁ * τ := funext haff
    rw [hfun]
    have h1 := ((hasDerivAt_id (t₀ + (ℓ.val : ℝ) * Δt)).const_mul c₁).const_add c₀
    rw [mul_one] at h1
    exact h1
  have hc1_eq : c₁ = sindyRhs θ α_sys (x_grid ℓ) i :=
    hderiv_aff.unique (hsol (t₀ + (ℓ.val : ℝ) * Δt) i)
  have hmul : libraryMatrix θ x_grid ℓ ⬝ᵥ α_sys i = sindyRhs θ α_sys (x_grid ℓ) i :=
    libraryMatrix_mulVec_apply θ x_grid α_sys i ℓ
  rw [hfd, hc1_eq, hmul]

end IltsAndIltsSindyExactRecovery

/-! ### 4. Concrete Multi-Step Intended-Domain Non-Vacuity and Baseline-Separation Witness -/

section IntendedDomainSeparationWitness

private abbrev witnessLib : Fin 2 → (Fin 1 → ℝ) → ℝ :=
  ![fun _ ↦ 1, fun z ↦ z 0]

private abbrev witnessTrueSys : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ ↦ ![2, 0]

private abbrev witnessContTraj (t : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ 2 * t

private abbrev witnessCleanGrid (ℓ : Fin 10) : Fin 1 → ℝ :=
  witnessContTraj (ℓ.val : ℝ)

private abbrev witnessOutliers : Finset (Fin 10) :=
  {4}

private noncomputable abbrev witnessNoise (ℓ : Fin 10) : Fin 1 → ℝ :=
  fun _ ↦ if ℓ = 4 then 20 / rmsNoiseScale (1 / 10) witnessCleanGrid 0 else 0

private noncomputable abbrev witnessCorruptGrid : Fin 10 → Fin 1 → ℝ :=
  corruptTrajectory witnessCleanGrid witnessOutliers (1 / 10) witnessNoise

private noncomputable abbrev witnessMatrix : Matrix (Fin 10) (Fin 2) ℝ :=
  libraryMatrix witnessLib witnessCorruptGrid

private noncomputable abbrev witnessTarget : Fin 10 → ℝ :=
  centralFiniteDiff 1 witnessCorruptGrid 0

private lemma sum_fin_ten (f : Fin 10 → ℝ) :
    (∑ ℓ : Fin 10, f ℓ) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + 0))))))))) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9
  ring

private lemma witness_isSindySolution :
    IsSindySolution witnessLib witnessTrueSys witnessContTraj := by
  rw [isSindySolution_iff]
  intro t i
  rw [Subsingleton.elim i 0]
  have hrhs : sindyRhs witnessLib witnessTrueSys (witnessContTraj t) 0 = 2 := by
    rw [sindyRhs_apply, Fin.sum_univ_two]
    norm_num [witnessLib, witnessTrueSys, witnessContTraj]
  rw [hrhs]
  simpa [witnessContTraj] using (hasDerivAt_id t).const_mul (2 : ℝ)

private lemma witness_outlierCount_and_budget :
    witnessOutliers.card = outlierCount 9 (1 / 10) ∧
      targetInlierCount 9 3 (1 / 10) = 7 ∧
      0 < targetInlierCount 9 3 (1 / 10) ∧
      targetInlierCount 9 3 (1 / 10) < 9 := by
  have hout : outlierCount 9 (1 / 10) = 1 := by rw [outlierCount_def]; norm_num
  have hp : targetInlierCount 9 3 (1 / 10) = 7 := by rw [targetInlierCount_def]; norm_num
  exact ⟨by rw [hout]; decide, hp, by omega, by omega⟩

private lemma witness_rmsNoiseScale_ne_zero :
    rmsNoiseScale (1 / 10) witnessCleanGrid 0 ≠ 0 := by
  intro hzero
  have hall := (rmsNoiseScale_eq_zero_iff (m := 9) (by omega) (by norm_num)
    witnessCleanGrid 0).mp hzero
  have h1 := hall 1
  norm_num [witnessCleanGrid, witnessContTraj] at h1

private lemma witnessCorruptGrid_apply_val (ℓ : Fin 10) :
    witnessCorruptGrid ℓ 0 =
      (![0, 2, 4, 6, 28, 10, 12, 14, 16, 18] : Fin 10 → ℝ) ℓ := by
  by_cases h4 : ℓ = 4
  · subst h4
    have hrms := witness_rmsNoiseScale_ne_zero
    rw [witnessCorruptGrid, corruptTrajectory_of_mem _ _ _ (Finset.mem_singleton_self 4)]
    simp only [witnessNoise, ↓reduceIte, witnessCleanGrid, witnessContTraj]
    rw [mul_div_cancel₀ 20 hrms]
    norm_num
  · rw [witnessCorruptGrid,
      corruptTrajectory_of_notMem _ _ _ (by simpa [witnessOutliers] using h4)]
    fin_cases ℓ <;> first | exact (h4 rfl).elim | norm_num [witnessCleanGrid, witnessContTraj]

private lemma witnessMatrix_col_zero (ℓ : Fin 10) :
    witnessMatrix ℓ 0 = 1 := by
  rw [witnessMatrix, libraryMatrix_apply]
  rfl

private lemma witnessMatrix_col_one (ℓ : Fin 10) :
    witnessMatrix ℓ 1 =
      (![0, 2, 4, 6, 28, 10, 12, 14, 16, 18] : Fin 10 → ℝ) ℓ := by
  rw [witnessMatrix, libraryMatrix_apply]
  exact witnessCorruptGrid_apply_val ℓ

private lemma witnessMatrix_dotProduct (α : Fin 2 → ℝ) (ℓ : Fin 10) :
    witnessMatrix ℓ ⬝ᵥ α =
      α 0 + (![0, 2, 4, 6, 28, 10, 12, 14, 16, 18] : Fin 10 → ℝ) ℓ * α 1 := by
  simp only [dotProduct, Fin.sum_univ_two, witnessMatrix_col_zero, witnessMatrix_col_one,
    one_mul]

private lemma witnessTarget_apply_val (ℓ : Fin 10) :
    witnessTarget ℓ = (![2, 2, 2, 12, 2, -8, 2, 2, 2, 2] : Fin 10 → ℝ) ℓ := by
  rcases eq_or_ne ℓ 0 with rfl | h0
  · change centralFiniteDiff 1 witnessCorruptGrid 0 0 = 2
    rw [centralFiniteDiff_zero (m := 9) (by omega), witnessCorruptGrid_apply_val,
      witnessCorruptGrid_apply_val]; norm_num
  · rcases eq_or_ne ℓ 9 with rfl | h9
    · change centralFiniteDiff 1 witnessCorruptGrid 0 (Fin.last 9) = 2
      rw [centralFiniteDiff_last (m := 9) (by omega), witnessCorruptGrid_apply_val,
        witnessCorruptGrid_apply_val]; norm_num
    · have hpos : 0 < ℓ.val := Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)
      have hlt : ℓ.val < 9 := by
        have hlt10 := ℓ.isLt
        have hne9 : ℓ.val ≠ 9 := fun h ↦ h9 (Fin.ext h)
        omega
      change centralFiniteDiff 1 witnessCorruptGrid 0 ℓ = _
      rw [centralFiniteDiff_interior (m := 9) 1 witnessCorruptGrid 0 hpos hlt,
        witnessCorruptGrid_apply_val, witnessCorruptGrid_apply_val]
      fin_cases ℓ <;> first | exact (h0 rfl).elim | exact (h9 rfl).elim | norm_num

private lemma witnessMatrix_injective :
    Function.Injective witnessMatrix.mulVec := by
  intro u v huv
  have h0 : witnessMatrix 0 ⬝ᵥ u = witnessMatrix 0 ⬝ᵥ v := congrFun huv 0
  have h1 : witnessMatrix 1 ⬝ᵥ u = witnessMatrix 1 ⬝ᵥ v := congrFun huv 1
  rw [witnessMatrix_dotProduct, witnessMatrix_dotProduct] at h0 h1
  norm_num at h0 h1
  have hu0 : u 0 = v 0 := by linarith
  have hu1 : u 1 = v 1 := by linarith
  ext j
  fin_cases j <;> assumption

private lemma witness_olsMinSolution_eq :
    olsMinSolution witnessMatrix witnessTarget = ![174 / 65, -4 / 65] := by
  let α_ols : Fin 2 → ℝ := ![174 / 65, -4 / 65]
  have hquad : ∀ α : Fin 2 → ℝ,
      sindyLsObjective witnessMatrix witnessTarget α -
        sindyLsObjective witnessMatrix witnessTarget α_ols =
      (1 / 2 : ℝ) * (10 * ((α 0 - 174 / 65) + 11 * (α 1 + 4 / 65)) ^ 2 +
        650 * (α 1 + 4 / 65) ^ 2) := by
    intro α
    rw [sindyLsObjective_def, sindyLsObjective_def, sum_fin_ten, sum_fin_ten]
    simp only [witnessMatrix_dotProduct, witnessTarget_apply_val, α_ols,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  have hmin : IsMinOn (sindyLsObjective witnessMatrix witnessTarget) Set.univ α_ols := by
    intro α _
    change sindyLsObjective witnessMatrix witnessTarget α_ols ≤
      sindyLsObjective witnessMatrix witnessTarget α
    have hdiff := hquad α
    have hnonneg : 0 ≤ (1 / 2 : ℝ) *
        (10 * ((α 0 - 174 / 65) + 11 * (α 1 + 4 / 65)) ^ 2 +
          650 * (α 1 + 4 / 65) ^ 2) := by positivity
    linarith
  exact ((isMinOn_sindyLsObjective_iff_eq_olsMinSolution_of_injective
    witnessMatrix_injective witnessTarget α_ols).mp hmin).symm

private lemma stlsRestrictedFit_univ_eq_olsMinSolution {n d : ℕ}
    {A : Matrix (Fin n) (Fin d) ℝ} (hA : Function.Injective A.mulVec) (b : Fin n → ℝ) :
    stlsRestrictedFit A b Finset.univ = olsMinSolution A b := by
  have hmin : IsMinOn (sindyLsObjective A b) Set.univ (stlsRestrictedFit A b Finset.univ) := by
    intro α _
    exact sindyLsObjective_stlsRestrictedFit_le A b Finset.univ
      fun _ hj ↦ (hj (Finset.mem_univ _)).elim
  exact (isMinOn_sindyLsObjective_iff_eq_olsMinSolution_of_injective hA b _).mp hmin

private lemma witness_stls_eq_and_supportAccuracy :
    stls witnessMatrix witnessTarget (1 / 20) = ![174 / 65, -4 / 65] ∧
      supportAccuracy (vecSupport (witnessTrueSys 0))
        (vecSupport (stls witnessMatrix witnessTarget (1 / 20))) = 1 / 2 := by
  have hfit0 : stlsRestrictedFit witnessMatrix witnessTarget Finset.univ =
      ![174 / 65, -4 / 65] := by
    rw [stlsRestrictedFit_univ_eq_olsMinSolution witnessMatrix_injective,
      witness_olsMinSolution_eq]
  have hfix0 : stlsActiveSeq witnessMatrix witnessTarget (1 / 20) 1 =
      stlsActiveSeq witnessMatrix witnessTarget (1 / 20) 0 := by
    rw [stlsActiveSeq_succ, stlsActiveSeq_zero, hfit0]
    ext j
    rw [mem_stlsThresholdSet]
    simp only [Finset.mem_univ, iff_true]
    fin_cases j <;> norm_num
  have hstls : stls witnessMatrix witnessTarget (1 / 20) = ![174 / 65, -4 / 65] := by
    rw [stls_eq_stlsCoeffSeq_of_fixed (by norm_num : (0 : ℝ) < 1 / 20) hfix0,
      stlsCoeffSeq_def, stlsActiveSeq_zero, hfit0]
  have hsupp_true : vecSupport (witnessTrueSys 0) = ({0} : Finset (Fin 2)) := by
    ext j; rw [mem_vecSupport]; fin_cases j <;> simp [witnessTrueSys]
  have hsupp_stls :
      vecSupport (![174 / 65, -4 / 65] : Fin 2 → ℝ) = ({0, 1} : Finset (Fin 2)) := by
    ext j; rw [mem_vecSupport]; fin_cases j <;> norm_num
  refine ⟨hstls, ?_⟩
  rw [hstls, hsupp_true, hsupp_stls, supportAccuracy_eq_one_sub_symmDiff_div]
  have hsymm :
      (symmDiff ({0} : Finset (Fin 2)) ({0, 1} : Finset (Fin 2))).card = 1 := by decide
  rw [hsymm]
  norm_num

private lemma witness_stencilNeighborhood_eq :
    stencilNeighborhood witnessOutliers = ({3, 4, 5} : Finset (Fin 10)) := by
  ext ℓ
  rw [mem_stencilNeighborhood]
  simp only [witnessOutliers, Finset.mem_singleton, Finset.mem_insert, Fin.ext_iff]
  fin_cases ℓ <;> decide

private lemma witness_clean_general_position :
    ∀ (W : Finset (Fin 10)) (hW : W.card = 2),
      W ⊆ Finset.univ \ stencilNeighborhood witnessOutliers →
        Function.Injective
          (trimmedSubmatrix (libraryMatrix witnessLib witnessCleanGrid)
            (W.orderEmbOfFin hW)).mulVec := by
  intro W hW _ u v huv
  let e := W.orderEmbOfFin hW
  have hlt : e 0 < e 1 := e.strictMono (by decide : (0 : Fin 2) < 1)
  have hval_lt : ((e 0).val : ℝ) < ((e 1).val : ℝ) := Nat.cast_lt.mpr hlt
  have hr0 : (trimmedSubmatrix (libraryMatrix witnessLib witnessCleanGrid) e *ᵥ u) 0 =
      (trimmedSubmatrix (libraryMatrix witnessLib witnessCleanGrid) e *ᵥ v) 0 := congrFun huv 0
  have hr1 : (trimmedSubmatrix (libraryMatrix witnessLib witnessCleanGrid) e *ᵥ u) 1 =
      (trimmedSubmatrix (libraryMatrix witnessLib witnessCleanGrid) e *ᵥ v) 1 := congrFun huv 1
  rw [trimmedSubmatrix_mulVec_apply, trimmedSubmatrix_mulVec_apply] at hr0 hr1
  change libraryMatrix witnessLib witnessCleanGrid (e 0) ⬝ᵥ u =
    libraryMatrix witnessLib witnessCleanGrid (e 0) ⬝ᵥ v at hr0
  change libraryMatrix witnessLib witnessCleanGrid (e 1) ⬝ᵥ u =
    libraryMatrix witnessLib witnessCleanGrid (e 1) ⬝ᵥ v at hr1
  simp only [dotProduct, Fin.sum_univ_two, libraryMatrix_apply, witnessLib,
    witnessCleanGrid, witnessContTraj, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul] at hr0 hr1
  have hsub : 2 * (((e 1).val : ℝ) - ((e 0).val : ℝ)) * (u 1 - v 1) = 0 := by linarith
  have hdiff_ne : 2 * (((e 1).val : ℝ) - ((e 0).val : ℝ)) ≠ 0 := by linarith
  have hu1 : u 1 = v 1 := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hdiff_ne)
  rw [hu1] at hr0
  have hu0 : u 0 = v 0 := by linarith
  ext j
  fin_cases j <;> assumption

private lemma witness_initial_residual_separation :
    ∃ U₀ ⊆ Finset.univ \ stencilNeighborhood witnessOutliers,
      targetInlierCount 9 3 (1 / 10) ≤ U₀.card ∧
        ∀ u ∈ U₀, ∀ s ∈ stencilNeighborhood witnessOutliers,
          sqResidual witnessMatrix witnessTarget
              (olsMinSolution witnessMatrix witnessTarget) u <
            sqResidual witnessMatrix witnessTarget
              (olsMinSolution witnessMatrix witnessTarget) s := by
  let U₀ : Finset (Fin 10) := Finset.univ \ stencilNeighborhood witnessOutliers
  have hp_eq : targetInlierCount 9 3 (1 / 10) = 7 := witness_outlierCount_and_budget.2.1
  have hU₀_card : U₀.card = 7 := by
    dsimp [U₀]
    rw [card_sdiff_stencilNeighborhood, witness_stencilNeighborhood_eq]
    decide
  refine ⟨U₀, Finset.Subset.refl U₀, by omega, fun u hu s hs ↦ ?_⟩
  rw [witness_olsMinSolution_eq]
  have hu_bound :
      sqResidual witnessMatrix witnessTarget ![174 / 65, -4 / 65] u ≤ 1936 / 4225 := by
    have hu_not : u ∉ ({3, 4, 5} : Finset (Fin 10)) := by
      have h := (Finset.mem_sdiff.mp hu).2
      rwa [witness_stencilNeighborhood_eq] at h
    rw [sqResidual_apply, witnessMatrix_dotProduct, witnessTarget_apply_val]
    fin_cases u <;> first | exact (hu_not (by decide)).elim | norm_num
  have hs_bound :
      4624 / 4225 ≤ sqResidual witnessMatrix witnessTarget ![174 / 65, -4 / 65] s := by
    rw [witness_stencilNeighborhood_eq] at hs
    rw [sqResidual_apply, witnessMatrix_dotProduct, witnessTarget_apply_val]
    fin_cases s <;> first | exact absurd hs (by decide) | norm_num
  linarith

/-- **Intended-domain non-vacuity and baseline-failure separation witness**: on a 10-snapshot
(`m = 9`, `Δt = 1`), 2-feature (`θ = [1, x_0]`) continuous-time SINDy system `x_cont(t) = [2 t]`
with ground-truth sparse matrix `α_sys = [[2, 0]]` at the benchmark `10%` outlier / `10%` noise
regime (`q = 1 / 10`, `η = 1 / 10`, `I = {4}`, `p = targetInlierCount 9 3 (1 / 10) = 7`,
`lam = 1 / 20`):
1. `IsSindySolution θ α_sys x_cont`, `I.card = outlierCount 9 (1 / 10) = 1`, `p = 7` (`0 < p < 9`),
   and `corruptTrajectory` produces `x_hat 4 0 = 28`;
2. Full-data OLS and standard SINDy (`stls`) both fail with spurious linear support
   `![174 / 65, -4 / 65] ≠ α_sys 0` and degraded `supportAccuracy = 1 / 2 < 1`;
3. Every hypothesis of `iltsSindy_corruptTrajectory_exact_recovery` holds jointly on
   `(x_clean, I, 1 / 10, ε, p = 7, k = 2, lam = 1 / 20)`, `ILTS` executes a genuine two-step
   refinement (`iltsStopStep = 2`) with unit `outlierRecall = 1`, and `iltsSindy` /
   `iltsSindySystem` recover `α_sys` identically with unit `supportAccuracy = 1`. -/
theorem iltsSindy_vs_standard_sindy_separation_witness :
    let θ : Fin 2 → (Fin 1 → ℝ) → ℝ := ![fun _ ↦ 1, fun z ↦ z 0]
    let α_sys : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ ↦ ![2, 0]
    let x_cont : ℝ → Fin 1 → ℝ := fun t _ ↦ 2 * t
    let x_clean : Fin 10 → Fin 1 → ℝ := fun ℓ ↦ x_cont (ℓ.val : ℝ)
    let I : Finset (Fin 10) := {4}
    let p : ℕ := targetInlierCount 9 3 (1 / 10)
    let hp : p ≤ 10 := targetInlierCount_le 9 3 (1 / 10)
    let ε : Fin 10 → Fin 1 → ℝ :=
      fun ℓ _ ↦ if ℓ = 4 then 20 / rmsNoiseScale (1 / 10) x_clean 0 else 0
    let x_hat : Fin 10 → Fin 1 → ℝ := corruptTrajectory x_clean I (1 / 10) ε
    let A_hat : Matrix (Fin 10) (Fin 2) ℝ := libraryMatrix θ x_hat
    let b_hat : Fin 10 → ℝ := centralFiniteDiff 1 x_hat 0
    IsSindySolution θ α_sys x_cont ∧
      I.card = outlierCount 9 (1 / 10) ∧
      (p = 7 ∧ 0 < p ∧ p < 9) ∧
      x_hat 4 0 = 28 ∧
      (olsMinSolution A_hat b_hat = ![174 / 65, -4 / 65] ∧
        olsMinSolution A_hat b_hat ≠ α_sys 0) ∧
      (stls A_hat b_hat (1 / 20) = ![174 / 65, -4 / 65] ∧
        stls A_hat b_hat (1 / 20) ≠ α_sys 0) ∧
      supportAccuracy (vecSupport (α_sys 0)) (vecSupport (stls A_hat b_hat (1 / 20))) =
        1 / 2 ∧
      ((∀ ℓ ∉ stencilNeighborhood I,
          centralFiniteDiff 1 x_clean 0 ℓ = libraryMatrix θ x_clean ℓ ⬝ᵥ α_sys 0) ∧
        2 ≤ p - (stencilNeighborhood I).card ∧
        (∀ (W : Finset (Fin 10)) (hW : W.card = 2),
          W ⊆ Finset.univ \ stencilNeighborhood I →
            Function.Injective
              (trimmedSubmatrix (libraryMatrix θ x_clean) (W.orderEmbOfFin hW)).mulVec) ∧
        (∃ U₀ ⊆ Finset.univ \ stencilNeighborhood I,
          p ≤ U₀.card ∧
            ∀ u ∈ U₀, ∀ s ∈ stencilNeighborhood I,
              sqResidual A_hat b_hat (olsMinSolution A_hat b_hat) u <
                sqResidual A_hat b_hat (olsMinSolution A_hat b_hat) s) ∧
        (0 : ℝ) < 1 / 20 ∧
        (∀ j : Fin 2, α_sys 0 j ≠ 0 → (1 / 20 : ℝ) < |α_sys 0 j|)) ∧
      iltsStopStep A_hat b_hat p hp (olsMinSolution A_hat b_hat) = 2 ∧
      outlierRecall I
        (Finset.univ \ iltsActiveSet A_hat b_hat p hp (olsMinSolution A_hat b_hat) 0) = 1 ∧
      iltsSindy A_hat b_hat p hp (1 / 20) = α_sys 0 ∧
      iltsSindySystem θ 1 x_hat p hp (1 / 20) = α_sys ∧
      supportAccuracy (coeffSupport α_sys)
        (coeffSupport (iltsSindySystem θ 1 x_hat p hp (1 / 20))) = 1 := by
  intro θ α_sys x_cont x_clean I p hp ε x_hat A_hat b_hat
  have hbud := witness_outlierCount_and_budget
  have hx4 : x_hat 4 0 = 28 :=
    (witnessCorruptGrid_apply_val 4).trans (by norm_num)
  have hols : olsMinSolution A_hat b_hat = ![174 / 65, -4 / 65] :=
    witness_olsMinSolution_eq
  have hne_true : (![174 / 65, -4 / 65] : Fin 2 → ℝ) ≠ α_sys 0 := by
    intro heq
    have h1 := congrFun heq 1
    norm_num [α_sys] at h1
  have hols_ne : olsMinSolution A_hat b_hat ≠ α_sys 0 := by
    rw [hols]; exact hne_true
  obtain ⟨hstls, hstls_acc⟩ := witness_stls_eq_and_supportAccuracy
  have hstls_ne : stls A_hat b_hat (1 / 20) ≠ α_sys 0 := by
    rw [hstls]; exact hne_true
  have hgrid_eq : x_clean = fun k : Fin 10 ↦ x_cont (0 + (k.val : ℝ) * 1) := by
    ext k j; simp [x_clean]
  have hexact_all : ∀ ℓ : Fin 10,
      centralFiniteDiff 1 x_clean 0 ℓ = libraryMatrix θ x_clean ℓ ⬝ᵥ α_sys 0 := by
    intro ℓ
    rw [hgrid_eq]
    exact isSindySolution_affine_centralFiniteDiff_eq_dotProduct (m := 9) (i := 0)
      witness_isSindySolution one_ne_zero (by omega) 0 2 0
      (fun τ ↦ by simp [witnessContTraj]) ℓ
  have hexact : ∀ ℓ ∉ stencilNeighborhood I,
      centralFiniteDiff 1 x_clean 0 ℓ = libraryMatrix θ x_clean ℓ ⬝ᵥ α_sys 0 :=
    fun ℓ _ ↦ hexact_all ℓ
  have hk : 2 ≤ p - (stencilNeighborhood I).card := by
    have hcard_sten : (stencilNeighborhood I).card = 3 := by
      rw [witness_stencilNeighborhood_eq]; decide
    have hp7 : p = 7 := hbud.2.1
    omega
  have hgp := witness_clean_general_position
  have hsep := witness_initial_residual_separation
  have hlam : (0 : ℝ) < 1 / 20 := by norm_num
  have hgap : ∀ j : Fin 2, α_sys 0 j ≠ 0 → (1 / 20 : ℝ) < |α_sys 0 j| := by
    intro j hj
    fin_cases j
    · norm_num [α_sys]
    · exact (hj (by simp [α_sys])).elim
  have hilts := ilts_corruptTrajectory_exact_recovery θ 1 x_clean (1 / 10) ε hp
    hexact hk hgp hsep
  have hstop2 : iltsStopStep A_hat b_hat p hp (olsMinSolution A_hat b_hat) = 2 :=
    hilts.2.1 hols_ne
  have hrecall : outlierRecall I
      (Finset.univ \ iltsActiveSet A_hat b_hat p hp (olsMinSolution A_hat b_hat) 0) = 1 :=
    outlierRecall_compl_iltsActiveSet_zero_eq_one A_hat b_hat ⟨4, Finset.mem_singleton_self 4⟩
      hp (olsMinSolution A_hat b_hat) hsep
  have hiltsSindy : iltsSindy A_hat b_hat p hp (1 / 20) = α_sys 0 :=
    iltsSindy_corruptTrajectory_exact_recovery θ 1 x_clean (1 / 10) ε hp
      hexact hk hgp hsep hlam hgap
  have hsys := iltsSindySystem_corruptTrajectory_exact_recovery
    (by omega : 0 < 1) (by omega : 0 < 2) θ 1 x_clean (1 / 10) ε hp
    (fun i ↦ by rw [Subsingleton.elim i 0]; exact hexact)
    hk hgp
    (fun i ↦ by rw [Subsingleton.elim i 0]; exact hsep)
    hlam
    (fun i ↦ by rw [Subsingleton.elim i 0]; exact hgap)
  exact ⟨witness_isSindySolution, hbud.1, ⟨hbud.2.1, hbud.2.2.1, hbud.2.2.2⟩, hx4,
    ⟨hols, hols_ne⟩, ⟨hstls, hstls_ne⟩, hstls_acc,
    ⟨hexact, hk, hgp, hsep, hlam, hgap⟩,
    hstop2, hrecall, hiltsSindy, hsys.1, hsys.2⟩

end IntendedDomainSeparationWitness

end Papers.arxiv_2606_28584
