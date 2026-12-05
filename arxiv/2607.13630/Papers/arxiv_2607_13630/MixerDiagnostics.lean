module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Stuart Hadfield, Kristel
   Michielsen, "Separating Geometry From Interference in Constrained Quantum Optimization",
   arXiv:2607.13630 (v4), https://arxiv.org/abs/2607.13630. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CompleteGraphMatching
public import PaperLib.InformationTheory.Coding.SpherePacking
public import PaperLib.Probability.Distributions.PoissonBinomialCoupling
public import Papers.arxiv_2607_13630.OFMKernel
public import Papers.arxiv_2607_13630.ShellTransfer

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite-Size XY Mixer Diagnostics, Normalized Kernels, and Quotient Defects

Formalizes Sections 5.2--5.3 (`subsec:numerical-transport-diagnostics`,
`subsec:shell-transport-transpilation`) and the Poisson--Binomial shell-profile representation of
Appendix B.2 (`app:trotter-transport-certification`) of Onah, Hadfield, and Michielsen, *Separating
Geometry From Interference in Constrained Quantum Optimization* (`arXiv:2607.13630v4`), on
canonical `TauCeti.hammingSphere` shells under standard Lean axioms:
1. **General XY mixer diagnostics**: `oneHotAdjOp`, `adjSpectralNorm` (`= n - 1` for $K_n$),
   `graphXYBlockMixer`, `oneSiteTransferFactor`, `partitionLumpabilityDefect` (vanishing for $K_n$
   on `localHammingPartition`), `radialPhaseMarkedBlockState`, `radialPhaseMarkedProductState`,
   and `radialPhaseMarkedShellDist`.
2. **Normalized kernels, Poisson--Binomial profile, and defects**: `localNormKernel`,
   `productNormKernel`, `inducedShellProfile`, `inducedShellProfile_eq_poissonBinomialVec`,
   `inducedShellProfile_eq_poissonBinomialMeasure_real_singleton`, ideal two-class kernel
   (`idealDiagProb`, `idealOffDiagProb`, `idealShellProfileVec`), shell/global defects, and local
   spreads and errors (`localDiagSpread`, `localOffDiagSpread`, `localQuotientDefect`,
   `localDiagError`, `localOffDiagError`).

## Main declarations
- `Papers.«arxiv-2607.13630».oneHotAdjOp`, `Papers.«arxiv-2607.13630».adjSpectralNorm`,
  `Papers.«arxiv-2607.13630».graphXYBlockMixer`, `Papers.«arxiv-2607.13630».oneSiteTransferFactor`,
  `Papers.«arxiv-2607.13630».partitionLumpabilityDefect`,
  `Papers.«arxiv-2607.13630».radialPhaseMarkedShellDist`.
- `Papers.«arxiv-2607.13630».localNormKernel`, `Papers.«arxiv-2607.13630».productNormKernel`,
  `Papers.«arxiv-2607.13630».inducedShellProfile`, `Papers.«arxiv-2607.13630».idealShellProfileVec`,
  `Papers.«arxiv-2607.13630».inducedShellProfile_eq_poissonBinomialVec`,
  `Papers.«arxiv-2607.13630».inducedShellProfile_eq_poissonBinomialMeasure_real_singleton`,
  `Papers.«arxiv-2607.13630».shellLumpabilityDefect`, `Papers.«arxiv-2607.13630».shellKernelError`,
  `Papers.«arxiv-2607.13630».globalLumpabilityDefect`,
  `Papers.«arxiv-2607.13630».globalShellKernelError`,
  `Papers.«arxiv-2607.13630».localQuotientDefect`, `Papers.«arxiv-2607.13630».localDiagError`,
  `Papers.«arxiv-2607.13630».localOffDiagError`.

## Source correspondence
Formalizes `subsec:numerical-transport-diagnostics`, `subsec:shell-transport-transpilation`
(`eq:trotter-local-normalized-kernel`--`eq:local-quotient-defect`), and the Poisson--Binomial shell
profile identity of `app:trotter-transport-certification` from
`main.tex` and `app.tex`
(`arXiv:2607.13630v4`).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2607_13630

open scoped BigOperators InnerProductSpace unitInterval
open QuantumInformation

private lemma norm_eq_of_inner_eq {N : ℕ} {ψ φ : QubitSpace N} (h : ⟪ψ, ψ⟫_ℂ = ⟪φ, φ⟫_ℂ) :
    ‖ψ‖ = ‖φ‖ := by
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hsq : ‖ψ‖ ^ 2 = ‖φ‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg ψ, norm_nonneg φ]

private lemma diagPhaseUnitary_mapsTo_fixedWeightSubspace {n : ℕ} (γ : ℝ)
    (f : (Fin n → Bool) → ℝ) (k : ℕ) :
    Set.MapsTo (diagPhaseUnitary γ f) (fixedWeightSubspace n k) (fixedWeightSubspace n k) := by
  intro ψ hψ
  change ψ ∈ fixedWeightSubspace n k at hψ
  change diagPhaseUnitary γ f ψ ∈ fixedWeightSubspace n k
  rw [mem_fixedWeightSubspace_iff] at hψ ⊢
  intro x hx; rw [diagPhaseUnitary_apply, hψ x hx, mul_zero]

private lemma finset_sup'_nonneg {α : Type*} {s : Finset α} (hs : s.Nonempty) {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ s.sup' hs f := by
  obtain ⟨a, ha⟩ := hs; exact (hf a ha).trans (Finset.le_sup' f ha)

private lemma finset_sup'_sub_inf'_nonneg {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f : α → ℝ) : 0 ≤ s.sup' hs f - s.inf' hs f := by
  obtain ⟨a, ha⟩ := hs; exact sub_nonneg.mpr ((Finset.inf'_le f ha).trans (Finset.le_sup' f ha))

/-! ### 1. Finite-Size Transport Diagnostics for General XY Mixer Graphs -/

section GeneralXYDiagnostics

/-- Restriction of $\frac{1}{2} H_{XY}(G)$ to $\mathcal{H}_1$ on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def oneHotAdjOp {n : ℕ} (G : SimpleGraph (Fin n)) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  (oneHotSubspaceEquiv n).toLinearMap.comp
    (((((1 / 2 : ℝ) : ℂ) • xyGraphHamiltonian G).restrict fun _ hψ ↦
        Submodule.smul_mem _ _ (xyGraphHamiltonian_mapsTo_fixedWeightSubspace G 1 hψ)).comp
      (oneHotSubspaceEquiv n).symm.toLinearMap)
lemma oneHotAdjOp_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    oneHotAdjOp G = (oneHotSubspaceEquiv n).toLinearMap.comp
      (((((1 / 2 : ℝ) : ℂ) • xyGraphHamiltonian G).restrict fun _ hψ ↦
          Submodule.smul_mem _ _ (xyGraphHamiltonian_mapsTo_fixedWeightSubspace G 1 hψ)).comp
        (oneHotSubspaceEquiv n).symm.toLinearMap) := by rfl
/-- Norm of `oneHotAdjOp G v` via `xyGraphHamiltonian G` on $\mathcal{H}_1$. -/
lemma norm_oneHotAdjOp {n : ℕ} (G : SimpleGraph (Fin n)) (v : EuclideanSpace ℂ (Fin n)) :
    ‖oneHotAdjOp G v‖ =
      (1 / 2 : ℝ) * ‖xyGraphHamiltonian G ((oneHotSubspaceEquiv n).symm v : QubitSpace n)‖ := by
  rw [oneHotAdjOp_def]
  let ψ : QubitSpace n := (oneHotSubspaceEquiv n).symm v
  change ‖oneHotSubspaceEquiv n ⟨((1 / 2 : ℝ) : ℂ) • xyGraphHamiltonian G ψ, _⟩‖ = _
  rw [(oneHotSubspaceEquiv n).norm_map]
  change ‖((1 / 2 : ℝ) : ℂ) • xyGraphHamiltonian G ψ‖ = _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
/-- Matrix entries of `oneHotAdjOp G` in the standard basis equal those of $A_G$. -/
theorem inner_single_oneHotAdjOp {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r q : Fin n) :
    ⟪EuclideanSpace.single r (1 : ℂ), oneHotAdjOp G (EuclideanSpace.single q (1 : ℂ))⟫_ℂ =
      if G.Adj r q then 1 else 0 := by
  rw [oneHotAdjOp_def]
  let er := (oneHotSubspaceEquiv n).symm (EuclideanSpace.single r (1 : ℂ))
  let eq := (oneHotSubspaceEquiv n).symm (EuclideanSpace.single q (1 : ℂ))
  let w : fixedWeightSubspace n 1 :=
    ⟨((1 / 2 : ℝ) : ℂ) • xyGraphHamiltonian G eq.1,
      Submodule.smul_mem _ _ (xyGraphHamiltonian_mapsTo_fixedWeightSubspace G 1 eq.2)⟩
  change ⟪EuclideanSpace.single r (1 : ℂ), oneHotSubspaceEquiv n w⟫_ℂ = _
  have h1 := (oneHotSubspaceEquiv n).inner_map_map er w
  rw [LinearIsometryEquiv.apply_symm_apply] at h1; rw [h1]
  change ⟪(er : QubitSpace n), w.1⟫_ℂ = _
  simp only [er, eq, w, oneHotSubspaceEquiv_symm_single, inner_smul_right,
    inner_qubitOneHotKet_xyGraphHamiltonian]
  split_ifs <;> norm_num

/-- Spectral norm $\|A_G\|_2$ of the one-block adjacency matrix of $G$. -/
noncomputable def adjSpectralNorm {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  ‖(oneHotAdjOp G).toContinuousLinearMap‖
lemma adjSpectralNorm_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    adjSpectralNorm G = ‖(oneHotAdjOp G).toContinuousLinearMap‖ := by rfl
lemma adjSpectralNorm_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) : 0 ≤ adjSpectralNorm G :=
  norm_nonneg _
/-- Spectral norm of $A_{K_n}$: for $n \ge 2$, $\|A_{K_n}\|_2 = n - 1$. -/
theorem adjSpectralNorm_top {n : ℕ} (hn : 2 ≤ n) :
    adjSpectralNorm (⊤ : SimpleGraph (Fin n)) = (n : ℝ) - 1 := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hscale : ∀ ψ : QubitSpace n, xyGraphHamiltonian (⊤ : SimpleGraph (Fin n)) ψ =
      (((n : ℝ) - 1 : ℝ) : ℂ) • normalizedCompleteXYHamiltonian n ψ := fun ψ ↦ by
    rw [normalizedCompleteXYHamiltonian_def, completeXYHamiltonian_def, LinearMap.smul_apply,
      smul_smul, ← Complex.ofReal_mul, one_div, mul_inv_cancel₀ hn1_pos.ne', Complex.ofReal_one,
      one_smul]
  refine le_antisymm (by
    rw [adjSpectralNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hn1_pos.le fun v ↦ ?_
    change ‖oneHotAdjOp (⊤ : SimpleGraph (Fin n)) v‖ ≤ ((n : ℝ) - 1) * ‖v‖
    rw [norm_oneHotAdjOp, hscale, norm_smul, Complex.norm_real, Real.norm_of_nonneg hn1_pos.le]
    have hbd := norm_normalizedCompleteXYHamiltonian_le_on_oneHot hn
      ((oneHotSubspaceEquiv n).symm v).2
    have hv : ‖((oneHotSubspaceEquiv n).symm v : QubitSpace n)‖ = ‖v‖ :=
      (oneHotSubspaceEquiv n).symm.norm_map v
    rw [hv] at hbd; nlinarith) ?_
  let u := oneHotSubspaceEquiv n ⟨uniformOneHotState n, uniformOneHotState_mem n⟩
  have hu : ‖u‖ = 1 := by
    simpa [u] using (isNormalizedState_iff _).mp (isNormalizedState_uniformOneHotState (by omega))
  have hle := ContinuousLinearMap.le_opNorm
    (oneHotAdjOp (⊤ : SimpleGraph (Fin n))).toContinuousLinearMap u
  rw [hu, mul_one, ← adjSpectralNorm_def] at hle
  have hsymm : ((oneHotSubspaceEquiv n).symm u : QubitSpace n) = uniformOneHotState n := by simp [u]
  have hval : ‖oneHotAdjOp (⊤ : SimpleGraph (Fin n)) u‖ = (n : ℝ) - 1 := by
    rw [norm_oneHotAdjOp, hsymm, hscale, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hn1_pos.le, norm_normalizedCompleteXYHamiltonian_uniformOneHotState hn]
    ring
  exact hval.symm.trans_le hle

/-- Normalized graph XY block mixer $U_G(\beta) = \exp(-i \beta H_{XY}(G) / (2 \|A_G\|_2))$. -/
noncomputable def graphXYBlockMixer {n : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  unitaryEvolutionOp (xyGraphHamiltonian G) (β / (2 * adjSpectralNorm G))
lemma graphXYBlockMixer_def {n : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ) :
    graphXYBlockMixer G β =
      unitaryEvolutionOp (xyGraphHamiltonian G) (β / (2 * adjSpectralNorm G)) := by rfl
lemma inner_graphXYBlockMixer {n : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ) (ψ φ : QubitSpace n) :
    ⟪graphXYBlockMixer G β ψ, graphXYBlockMixer G β φ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  inner_unitaryEvolutionOp (isSymmetric_xyGraphHamiltonian G) _ ψ φ
@[simp] lemma norm_graphXYBlockMixer {n : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ) (ψ : QubitSpace n) :
    ‖graphXYBlockMixer G β ψ‖ = ‖ψ‖ :=
  norm_unitaryEvolutionOp (isSymmetric_xyGraphHamiltonian G) _ ψ
lemma graphXYBlockMixer_mapsTo_fixedWeightSubspace {n : ℕ} (G : SimpleGraph (Fin n)) (β : ℝ)
    (k : ℕ) :
    Set.MapsTo (graphXYBlockMixer G β) (fixedWeightSubspace n k) (fixedWeightSubspace n k) :=
  unitaryEvolutionOp_mapsTo_submodule (fixedWeightSubspace n k)
    (xyGraphHamiltonian_mapsTo_fixedWeightSubspace G k) _
/-- For $K_n$ ($n \ge 2$), `graphXYBlockMixer ⊤ β` coincides with `completeXYBlockMixer n β`. -/
theorem graphXYBlockMixer_top_eq_completeXYBlockMixer {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    graphXYBlockMixer (⊤ : SimpleGraph (Fin n)) β = completeXYBlockMixer n β := by
  have hn1 : ((n : ℂ) - 1) ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) - 1 := by have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
    exact_mod_cast this.ne'
  rw [graphXYBlockMixer_def, adjSpectralNorm_top hn, completeXYBlockMixer_def,
    unitaryEvolutionOp_def, unitaryEvolutionOp_def]
  congr 2; apply ContinuousLinearMap.ext; intro ψ
  change ((-Complex.I * ((β / (2 * ((n : ℝ) - 1)) : ℝ) : ℂ)) •
      xyGraphHamiltonian (⊤ : SimpleGraph (Fin n)) ψ) =
    ((-Complex.I * ((β / 2 : ℝ) : ℂ)) • normalizedCompleteXYHamiltonian n ψ)
  rw [normalizedCompleteXYHamiltonian_def, completeXYHamiltonian_def, LinearMap.smul_apply,
    smul_smul]; congr 1; push_cast; field_simp

/-- One-site absolute transfer factor $\sum_z |\langle e_z \mid U \mid e_{y_0}\rangle|$. -/
noncomputable def oneSiteTransferFactor {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (y₀ : Fin n) : ℝ := ∑ z : Fin n, ‖⟪qubitOneHotKet z, U (qubitOneHotKet y₀)⟫_ℂ‖
lemma oneSiteTransferFactor_def {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (y₀ : Fin n) :
    oneSiteTransferFactor U y₀ = ∑ z : Fin n, ‖⟪qubitOneHotKet z, U (qubitOneHotKet y₀)⟫_ℂ‖ := by
      rfl
lemma oneSiteTransferFactor_nonneg {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (y₀ : Fin n) :
    0 ≤ oneSiteTransferFactor U y₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
/-- For unitary $U$ preserving $\mathcal{H}_1$, $q(U; y_0) \ge 1$. -/
theorem one_le_oneSiteTransferFactor {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hmap : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1)) (y₀ : Fin n) :
    1 ≤ oneSiteTransferFactor U y₀ := one_le_sum_norm_inner_qubitOneHotKet U hU hmap y₀
lemma oneSiteTransferFactor_pos {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hmap : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1)) (y₀ : Fin n) :
    0 < oneSiteTransferFactor U y₀ :=
  lt_of_lt_of_le zero_lt_one (one_le_oneSiteTransferFactor U hU hmap y₀)
/-- For $K_n$ ($n \ge 2$), `oneSiteTransferFactor` equals `oneLayerTransferWeight n β`. -/
theorem oneSiteTransferFactor_completeXYBlockMixer {n : ℕ} (hn : 2 ≤ n) (β : ℝ) (y₀ : Fin n) :
    oneSiteTransferFactor (completeXYBlockMixer n β) y₀ = oneLayerTransferWeight n β := by
  rw [oneSiteTransferFactor_def, oneLayerTransferWeight_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y₀),
    single_block_xy_amplitudes hn β y₀ y₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  congr 1
  have hterm : ∀ z ∈ Finset.univ.erase y₀,
      ‖⟪qubitOneHotKet z, completeXYBlockMixer n β (qubitOneHotKet y₀)⟫_ℂ‖ =
        ‖completeXYOffDiagAmp n β‖ :=
    fun z hz ↦ by
      rw [single_block_xy_amplitudes hn β z y₀,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hz)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y₀),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
/-- On `graphXYBlockMixer ⊤ β` ($n \ge 2$), `oneSiteTransferFactor` is `oneLayerTransferWeight`. -/
theorem oneSiteTransferFactor_graphXYBlockMixer_top {n : ℕ} (hn : 2 ≤ n) (β : ℝ) (y₀ : Fin n) :
    oneSiteTransferFactor (graphXYBlockMixer (⊤ : SimpleGraph (Fin n)) β) y₀ =
      oneLayerTransferWeight n β := by
  rw [graphXYBlockMixer_top_eq_completeXYBlockMixer hn β,
    oneSiteTransferFactor_completeXYBlockMixer hn β y₀]

/-- Partition lumpability defect $\Delta_{\mathcal{P}}(U)$. -/
noncomputable def partitionLumpabilityDefect {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (P : Finset (Finset (Fin n))) : ℝ :=
  sSup {r : ℝ | ∃ Cᵢ ∈ P, ∃ Cⱼ ∈ P, ∃ a ∈ Cᵢ, ∃ b ∈ Cᵢ,
    r = |∑ z ∈ Cⱼ, ‖⟪qubitOneHotKet z, U (qubitOneHotKet a)⟫_ℂ‖ -
      ∑ z ∈ Cⱼ, ‖⟪qubitOneHotKet z, U (qubitOneHotKet b)⟫_ℂ‖|}
lemma partitionLumpabilityDefect_def {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (P : Finset (Finset (Fin n))) : partitionLumpabilityDefect U P =
      sSup {r : ℝ | ∃ Cᵢ ∈ P, ∃ Cⱼ ∈ P, ∃ a ∈ Cᵢ, ∃ b ∈ Cᵢ,
        r = |∑ z ∈ Cⱼ, ‖⟪qubitOneHotKet z, U (qubitOneHotKet a)⟫_ℂ‖ -
          ∑ z ∈ Cⱼ, ‖⟪qubitOneHotKet z, U (qubitOneHotKet b)⟫_ℂ‖|} := by rfl
/-- Nonnegativity of `partitionLumpabilityDefect`. -/
lemma partitionLumpabilityDefect_nonneg {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (P : Finset (Finset (Fin n))) : 0 ≤ partitionLumpabilityDefect U P := by
  rw [partitionLumpabilityDefect_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _
/-- Vanishing characterization of `partitionLumpabilityDefect`. -/
theorem partitionLumpabilityDefect_eq_zero_iff {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (P : Finset (Finset (Fin n))) : partitionLumpabilityDefect U P = 0 ↔
      ∀ Cᵢ ∈ P, ∀ Cⱼ ∈ P, ∀ a ∈ Cᵢ, ∀ b ∈ Cᵢ, ∑ z ∈ Cⱼ, ‖⟪qubitOneHotKet z,
        U (qubitOneHotKet a)⟫_ℂ‖ =
        ∑ z ∈ Cⱼ, ‖⟪qubitOneHotKet z, U (qubitOneHotKet b)⟫_ℂ‖ := by
  have hbdd : BddAbove {r : ℝ | ∃ Cᵢ ∈ P, ∃ Cⱼ ∈ P, ∃ a ∈ Cᵢ, ∃ b ∈ Cᵢ,
      r = |∑ z ∈ Cⱼ, ‖⟪qubitOneHotKet z, U (qubitOneHotKet a)⟫_ℂ‖ -
        ∑ z ∈ Cⱼ, ‖⟪qubitOneHotKet z, U (qubitOneHotKet b)⟫_ℂ‖|} := by
    let f : Finset (Fin n) × Finset (Fin n) × Fin n × Fin n → ℝ := fun q ↦
      |∑ z ∈ q.2.1, ‖⟪qubitOneHotKet z, U (qubitOneHotKet q.2.2.1)⟫_ℂ‖ -
        ∑ z ∈ q.2.1, ‖⟪qubitOneHotKet z, U (qubitOneHotKet q.2.2.2)⟫_ℂ‖|
    refine ((Set.toFinite (Set.univ :
        Set (Finset (Fin n) × Finset (Fin n) × Fin n × Fin n))).image f).bddAbove.mono ?_
    rintro r ⟨Cᵢ, _, Cⱼ, _, a, _, b, _, rfl⟩; exact ⟨(Cᵢ, Cⱼ, a, b), Set.mem_univ _, rfl⟩
  refine ⟨fun h0 Cᵢ hCᵢ Cⱼ hCⱼ a ha b hb ↦ ?_, fun hall ↦ ?_⟩
  · have hle : |∑ z ∈ Cⱼ, ‖⟪qubitOneHotKet z, U (qubitOneHotKet a)⟫_ℂ‖ -
        ∑ z ∈ Cⱼ, ‖⟪qubitOneHotKet z, U (qubitOneHotKet b)⟫_ℂ‖| ≤ 0 := by
      rw [← h0, partitionLumpabilityDefect_def]
      exact le_csSup hbdd ⟨Cᵢ, hCᵢ, Cⱼ, hCⱼ, a, ha, b, hb, rfl⟩
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  · refine le_antisymm ?_ (partitionLumpabilityDefect_nonneg U P)
    rw [partitionLumpabilityDefect_def]; refine Real.sSup_le ?_ le_rfl
    rintro r ⟨Cᵢ, hCᵢ, Cⱼ, hCⱼ, a, ha, b, hb, rfl⟩
    rw [hall Cᵢ hCᵢ Cⱼ hCⱼ a ha b hb, sub_self, abs_zero]

/-- Local Hamming partition $\{\{y_0\}, [n] \setminus \{y_0\}\}$ relative to $y_0 \in [n]$. -/
def localHammingPartition {n : ℕ} (y₀ : Fin n) : Finset (Finset (Fin n)) :=
  {{y₀}, Finset.univ.erase y₀}
lemma localHammingPartition_def {n : ℕ} (y₀ : Fin n) :
    localHammingPartition y₀ = {{y₀}, Finset.univ.erase y₀} := by rfl
/-- Exact Hamming-shell lumpability of the complete-graph XY mixer ($n \ge 2$). -/
theorem partitionLumpabilityDefect_complete_hammingPartition {n : ℕ} (hn : 2 ≤ n) (β : ℝ)
    (y₀ : Fin n) :
    partitionLumpabilityDefect (completeXYBlockMixer n β) (localHammingPartition y₀) = 0 := by
  rw [partitionLumpabilityDefect_eq_zero_iff]; intro Cᵢ hCᵢ Cⱼ hCⱼ a ha b hb
  rw [localHammingPartition_def, Finset.mem_insert, Finset.mem_singleton] at hCᵢ hCⱼ
  rcases hCᵢ with rfl | rfl
  · rw [Finset.mem_singleton] at ha hb; rw [ha, hb]
  · have hay : a ≠ y₀ := Finset.ne_of_mem_erase ha
    have hby : b ≠ y₀ := Finset.ne_of_mem_erase hb
    rcases hCⱼ with rfl | rfl
    · simp only [Finset.sum_singleton, single_block_xy_amplitudes hn β y₀]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hay,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hby]
    · have hsum : ∀ c : Fin n, c ≠ y₀ → ∑ z ∈ Finset.univ.erase y₀,
          ‖⟪qubitOneHotKet z, completeXYBlockMixer n β (qubitOneHotKet c)⟫_ℂ‖ =
            oneLayerTransferWeight n β - ‖completeXYOffDiagAmp n β‖ := fun c hcy ↦ by
        have htot := oneSiteTransferFactor_completeXYBlockMixer hn β c
        rw [oneSiteTransferFactor_def,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y₀)] at htot
        have hy : ‖⟪qubitOneHotKet y₀, completeXYBlockMixer n β (qubitOneHotKet c)⟫_ℂ‖ =
            ‖completeXYOffDiagAmp n β‖ := by
          rw [single_block_xy_amplitudes hn β y₀ c,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm hcy]
        linarith
      rw [hsum a hay, hsum b hby]

/-- Local radial phase-marking cost $\mathbf{1}_{\{z \ne y_0\}}$ lifted to block bitstrings. -/
def localRadialCost {n : ℕ} (y₀ : Fin n) (x : Fin n → Bool) : ℝ :=
  if x = oneHotBits n y₀ then 0 else 1
lemma localRadialCost_def {n : ℕ} (y₀ : Fin n) (x : Fin n → Bool) :
    localRadialCost y₀ x = if x = oneHotBits n y₀ then 0 else 1 := by rfl
/-- One-layer radial phase-marked block state on $\mathcal{H}_1$. -/
noncomputable def radialPhaseMarkedBlockState {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (y₀ : Fin n) (γ : ℝ) : QubitSpace n :=
  U (diagPhaseUnitary γ (localRadialCost y₀) (uniformOneHotState n))
lemma radialPhaseMarkedBlockState_def {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (y₀ : Fin n) (γ : ℝ) : radialPhaseMarkedBlockState U y₀ γ =
      U (diagPhaseUnitary γ (localRadialCost y₀) (uniformOneHotState n)) := by rfl
/-- `radialPhaseMarkedBlockState` remains in $\mathcal{H}_1$. -/
lemma radialPhaseMarkedBlockState_mem {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hmap : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1))
    (y₀ : Fin n) (γ : ℝ) : radialPhaseMarkedBlockState U y₀ γ ∈ fixedWeightSubspace n 1 :=
  hmap (diagPhaseUnitary_mapsTo_fixedWeightSubspace γ (localRadialCost y₀) 1
    (uniformOneHotState_mem n))
/-- `radialPhaseMarkedBlockState` is normalized for $n \ge 1$ and unitary $U$. -/
theorem isNormalizedState_radialPhaseMarkedBlockState {n : ℕ} (hn : 1 ≤ n)
    (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (y₀ : Fin n) (γ : ℝ) : IsNormalizedState (radialPhaseMarkedBlockState U y₀ γ) := by
  have hnorm : ‖radialPhaseMarkedBlockState U y₀ γ‖ = ‖uniformOneHotState n‖ :=
    norm_eq_of_inner_eq (by rw [radialPhaseMarkedBlockState_def, hU, inner_diagPhaseUnitary])
  rw [isNormalizedState_iff, hnorm]
  exact (isNormalizedState_iff _).mp (isNormalizedState_uniformOneHotState hn)

/-- $m$-block product state after one radial phase-marking layer and mixer $U$ on each block. -/
noncomputable def radialPhaseMarkedProductState {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (y : Fin m → Fin n) (γ : ℝ) : QubitSpace (m * n) :=
  productLiftOp (fun b ↦ U.comp (diagPhaseUnitary γ (localRadialCost (y b))))
    (productUniformOneHotState m n)
lemma radialPhaseMarkedProductState_def {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (y : Fin m → Fin n) (γ : ℝ) : radialPhaseMarkedProductState U y γ =
      productLiftOp (fun b ↦ U.comp (diagPhaseUnitary γ (localRadialCost (y b))))
        (productUniformOneHotState m n) := by rfl
/-- `radialPhaseMarkedProductState` remains in `productOneHotSubspace m n`. -/
lemma radialPhaseMarkedProductState_mem {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hmap : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1))
    (y : Fin m → Fin n) (γ : ℝ) :
    radialPhaseMarkedProductState U y γ ∈ productOneHotSubspace m n := by
  rw [radialPhaseMarkedProductState_def]
  exact productLiftOp_mapsTo_productOneHotSubspace
    (fun b _ hψ ↦ by
      rw [LinearMap.comp_apply]
      exact hmap (diagPhaseUnitary_mapsTo_fixedWeightSubspace γ (localRadialCost (y b)) 1 hψ))
    (productUniformOneHotState_mem m n)
/-- `radialPhaseMarkedProductState` is normalized for $n \ge 1$ and unitary $U$. -/
theorem isNormalizedState_radialPhaseMarkedProductState {m n : ℕ} (hn : 1 ≤ n)
    (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (y : Fin m → Fin n) (γ : ℝ) : IsNormalizedState (radialPhaseMarkedProductState U y γ) := by
  have hnorm : ‖radialPhaseMarkedProductState U y γ‖ = ‖productUniformOneHotState m n‖ :=
    norm_eq_of_inner_eq (by
      rw [radialPhaseMarkedProductState_def]
      exact inner_productLiftOp
        (U := fun b ↦ U.comp (diagPhaseUnitary γ (localRadialCost (y b))))
        (fun _ _ _ ↦ by simp [hU, inner_diagPhaseUnitary]) _ _)
  rw [isNormalizedState_iff, hnorm]
  exact (isNormalizedState_iff _).mp (isNormalizedState_productUniformOneHotState hn)

/-- Induced Hamming-shell sampling distribution over `TauCeti.hammingSphere y r.1`. -/
noncomputable def radialPhaseMarkedShellDist {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (y : Fin m → Fin n) (γ : ℝ) (r : Fin (m + 1)) : ℝ :=
  ∑ x ∈ TauCeti.hammingSphere y r.1,
    bornProb (radialPhaseMarkedProductState U y γ) (productOneHotBits x)
lemma radialPhaseMarkedShellDist_def {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (y : Fin m → Fin n) (γ : ℝ) (r : Fin (m + 1)) : radialPhaseMarkedShellDist U y γ r =
      ∑ x ∈ TauCeti.hammingSphere y r.1,
        bornProb (radialPhaseMarkedProductState U y γ) (productOneHotBits x) := by rfl
/-- `radialPhaseMarkedShellDist` is a probability distribution on `Fin (m + 1)`. -/
theorem isProbDist_radialPhaseMarkedShellDist {m n : ℕ} (hn : 1 ≤ n)
    (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hmap : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1))
    (y : Fin m → Fin n) (γ : ℝ) :
    ProbabilityTheory.IsProbDist (radialPhaseMarkedShellDist U y γ) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun _ ↦ Finset.sum_nonneg fun _ _ ↦ bornProb_nonneg _ _, ?_⟩
  simp only [radialPhaseMarkedShellDist_def]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ ∑ x ∈ TauCeti.hammingSphere y r,
    bornProb (radialPhaseMarkedProductState U y γ) (productOneHotBits x)),
    sum_hammingSphere_eq_sum]
  set ψ := radialPhaseMarkedProductState U y γ
  have hsum : ∑ x : Fin m → Fin n, bornProb ψ (productOneHotBits x) =
      ∑ z : Fin (m * n) → Bool, bornProb ψ z := by
    rw [← Finset.sum_image (f := bornProb ψ) (g := productOneHotBits)
      (fun _ _ _ _ h ↦ productOneHotBits_injective m n h)]
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
    have hnot : ¬ ∀ b : Fin m, qubitBitWeight ((blockBitsEquiv m n).symm z b) = 1 := fun hall ↦ by
      obtain ⟨x, rfl⟩ := (exists_productOneHotBits_iff z).mpr hall
      exact hz (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
    push Not at hnot
    rw [bornProb_apply, (mem_productOneHotSubspace_iff m n ψ).mp
      (radialPhaseMarkedProductState_mem U hmap y γ) z hnot]; simp
  rw [hsum, sum_bornProb_eq_norm_sq,
    (isNormalizedState_iff _).mp (isNormalizedState_radialPhaseMarkedProductState hn U hU y γ),
    one_pow]

end GeneralXYDiagnostics

/-! ### 2. Normalized Local and Product Kernels, Poisson--Binomial Profile, and Defects -/

section NormalizedKernelsAndDefects

/-- Normalized one-block kernel $\widehat{K}(a \mid c)$ (`eq:trotter-local-normalized-kernel`). -/
noncomputable def localNormKernel {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (a c : Fin n) : ℝ :=
  ‖⟪qubitOneHotKet a, U (qubitOneHotKet c)⟫_ℂ‖ / oneSiteTransferFactor U c
lemma localNormKernel_def {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (a c : Fin n) :
    localNormKernel U a c =
      ‖⟪qubitOneHotKet a, U (qubitOneHotKet c)⟫_ℂ‖ / oneSiteTransferFactor U c := by rfl
/-- Nonnegativity of `localNormKernel`. -/
lemma localNormKernel_nonneg {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (a c : Fin n) :
    0 ≤ localNormKernel U a c := div_nonneg (norm_nonneg _) (oneSiteTransferFactor_nonneg U c)
/-- Column-stochasticity of `localNormKernel` for unitary $U$ preserving $\mathcal{H}_1$. -/
theorem sum_localNormKernel_eq_one {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hmap : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1)) (c : Fin n) :
    ∑ a : Fin n, localNormKernel U a c = 1 := by
  simp only [localNormKernel_def]
  rw [← Finset.sum_div, ← oneSiteTransferFactor_def,
    div_self (oneSiteTransferFactor_pos U hU hmap c).ne']
/-- Every entry of `localNormKernel` lies in $[0, 1]$ for unitary $U$ preserving $\mathcal{H}_1$. -/
theorem localNormKernel_mem_Icc {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hmap : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1)) (a c : Fin n) :
    localNormKernel U a c ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨localNormKernel_nonneg U a c,
    (Finset.single_le_sum (fun a' _ ↦ localNormKernel_nonneg U a' c) (Finset.mem_univ a)).trans_eq
      (sum_localNormKernel_eq_one U hU hmap c)⟩
/-- Complement `1 - localNormKernel U a c` lies in $[0, 1]$. -/
lemma one_sub_localNormKernel_mem_Icc {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hmap : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1)) (a c : Fin n) :
    1 - localNormKernel U a c ∈ Set.Icc (0 : ℝ) 1 := by
  rcases localNormKernel_mem_Icc U hU hmap a c with ⟨h0, h1⟩; exact ⟨by linarith, by linarith⟩

/-- Product normalized transfer kernel $K(z \mid x) = \prod_b \widehat{K}(z_b \mid x_b)$. -/
noncomputable def productNormKernel {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (z x : Fin m → Fin n) : ℝ := ∏ b : Fin m, localNormKernel U (z b) (x b)
lemma productNormKernel_def {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (z x : Fin m → Fin n) :
    productNormKernel U z x = ∏ b : Fin m, localNormKernel U (z b) (x b) := by rfl
/-- Induced shell profile $P(r \mid x) = \sum_{z \in S_r(y)} K(z \mid x)$. -/
noncomputable def inducedShellProfile {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (y x : Fin m → Fin n) (r : Fin (m + 1)) : ℝ :=
  ∑ z ∈ TauCeti.hammingSphere y r.1, productNormKernel U z x
lemma inducedShellProfile_def {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (y x : Fin m → Fin n) (r : Fin (m + 1)) : inducedShellProfile U y x r =
      ∑ z ∈ TauCeti.hammingSphere y r.1, productNormKernel U z x := by rfl

/-- **Exact Poisson--Binomial identity** (`app:trotter-transport-certification`): for unitary $U$
preserving $\mathcal{H}_1$, `inducedShellProfile U y x` equals `poissonBinomialVec` with
mismatch probabilities $1 - \widehat{K}(y_b \mid x_b)$. -/
theorem inducedShellProfile_eq_poissonBinomialVec {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hmap : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1))
    (y x : Fin m → Fin n) : inducedShellProfile U y x =
      ProbabilityTheory.poissonBinomialVec (fun b ↦ 1 - localNormKernel U (y b) (x b)) := by
  ext r; rw [inducedShellProfile_def, ProbabilityTheory.poissonBinomialVec_apply]
  have hfiber : ∀ u : Fin m → Bool,
      (∏ b : Fin m, if u b = true then 1 - localNormKernel U (y b) (x b)
        else 1 - (1 - localNormKernel U (y b) (x b))) =
        ∑ z : Fin m → Fin n,
          if (fun b ↦ decide (z b ≠ y b)) = u then productNormKernel U z x else 0 := fun u ↦ by
    have hprod_ite : ∀ z : Fin m → Fin n,
        (if (fun b ↦ decide (z b ≠ y b)) = u then productNormKernel U z x else 0) =
          ∏ b : Fin m, if decide (z b ≠ y b) = u b then localNormKernel U (z b) (x b) else 0 :=
      fun z ↦ by
        by_cases hzu : (fun b ↦ decide (z b ≠ y b)) = u
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hzu h, productNormKernel_def]
          exact Finset.prod_congr rfl fun b _ ↦
            (ite_eq_left_iff.mpr fun h ↦ absurd (congrFun hzu b) h).symm
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hzu]
          obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hzu
          exact (Finset.prod_eq_zero (Finset.mem_univ b₀)
            (ite_eq_right_iff.mpr fun h ↦ absurd h hb₀)).symm
    simp_rw [hprod_ite]
    rw [← Fintype.prod_sum fun b a ↦
      if decide (a ≠ y b) = u b then localNormKernel U a (x b) else 0]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    cases hub : u b
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_sub_cancel]; symm
      exact Finset.sum_eq_single (y b) (fun _ _ hay ↦ by simp [hay])
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem) |>.trans (by simp)
    · simp only [↓reduceIte]
      have htot := sum_localNormKernel_eq_one U hU hmap (x b)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (y b))] at htot
      have hsum : (∑ a : Fin n,
          if decide (a ≠ y b) = true then localNormKernel U a (x b) else 0) =
          ∑ a ∈ Finset.univ.erase (y b), localNormKernel U a (x b) := by
        rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl
      rw [hsum]; linarith
  have hrhs :
      (∑ u : Fin m → Bool, if (Finset.univ.filter fun b ↦ u b = true).card = r.1 then
          ∏ b : Fin m, if u b = true then 1 - localNormKernel U (y b) (x b)
            else 1 - (1 - localNormKernel U (y b) (x b)) else 0) =
      ∑ u : Fin m → Bool, ∑ z : Fin m → Fin n,
        if (Finset.univ.filter fun b ↦ u b = true).card = r.1 ∧
            (fun b ↦ decide (z b ≠ y b)) = u then productNormKernel U z x else 0 :=
    Finset.sum_congr rfl fun u _ ↦ by
      by_cases hu : (Finset.univ.filter fun b ↦ u b = true).card = r.1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h, hfiber u]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [hu]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]
        exact (Finset.sum_eq_zero fun _ _ ↦ by simp [hu]).symm
  rw [hrhs, Finset.sum_comm, TauCeti.hammingSphere_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_; symm
  rw [Finset.sum_eq_single (fun b ↦ decide (z b ≠ y b))]
  · have hfilt : (Finset.univ.filter fun b : Fin m ↦ decide (z b ≠ y b) = true) =
        Finset.univ.filter fun b : Fin m ↦ y b ≠ z b := by ext b; simp [ne_comm]
    rw [hammingDist, hfilt]; simp
  · intro _ _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hne
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Canonical singleton mass bridge to `TauCeti.Probability.poissonBinomialMeasure`. -/
theorem inducedShellProfile_eq_poissonBinomialMeasure_real_singleton {m n : ℕ}
    (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (hU : ∀ ψ φ, ⟪U ψ, U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (hmap : Set.MapsTo U (fixedWeightSubspace n 1) (fixedWeightSubspace n 1))
    (y x : Fin m → Fin n) (r : Fin (m + 1)) :
    inducedShellProfile U y x r =
      (TauCeti.Probability.poissonBinomialMeasure
        (fun b ↦ ⟨1 - localNormKernel U (y b) (x b),
          one_sub_localNormKernel_mem_Icc U hU hmap (y b) (x b)⟩)).real {r.1} := by
  rw [ProbabilityTheory.poissonBinomialMeasure_real_singleton_eq_poissonBinomialVec,
    inducedShellProfile_eq_poissonBinomialVec U hU hmap y x]

/-- Ideal diagonal transition probability $d_\star = |a_0(\beta)| / q_n(\beta)$. -/
noncomputable def idealDiagProb (n : ℕ) (β : ℝ) : ℝ :=
  ‖completeXYDiagAmp n β‖ / oneLayerTransferWeight n β
lemma idealDiagProb_def (n : ℕ) (β : ℝ) :
    idealDiagProb n β = ‖completeXYDiagAmp n β‖ / oneLayerTransferWeight n β := by rfl
/-- Ideal off-diagonal transition probability $o_\star = |a_1(\beta)| / q_n(\beta)$. -/
noncomputable def idealOffDiagProb (n : ℕ) (β : ℝ) : ℝ :=
  ‖completeXYOffDiagAmp n β‖ / oneLayerTransferWeight n β
lemma idealOffDiagProb_def (n : ℕ) (β : ℝ) :
    idealOffDiagProb n β = ‖completeXYOffDiagAmp n β‖ / oneLayerTransferWeight n β := by rfl
/-- Normalized ideal shell kernel vector $P_{r, t}^{(\beta)} = T_{r, t}(\beta) / q_n(\beta)^m$. -/
noncomputable def idealShellProfileVec (m n : ℕ) (β : ℝ) (t : ℕ) (r : Fin (m + 1)) : ℝ :=
  shellTransfer m n r.1 t β / oneLayerTransferWeight n β ^ m
lemma idealShellProfileVec_def (m n : ℕ) (β : ℝ) (t : ℕ) (r : Fin (m + 1)) :
    idealShellProfileVec m n β t r =
      shellTransfer m n r.1 t β / oneLayerTransferWeight n β ^ m := by rfl
/-- Two-class formula for the ideal local normalized kernel (`eq:ideal-local-two-class-kernel`). -/
theorem localNormKernel_completeXYBlockMixer {n : ℕ} (hn : 2 ≤ n) (β : ℝ) (a c : Fin n) :
    localNormKernel (completeXYBlockMixer n β) a c =
      if a = c then idealDiagProb n β else idealOffDiagProb n β := by
  rw [localNormKernel_def, oneSiteTransferFactor_completeXYBlockMixer hn β c,
    single_block_xy_amplitudes hn β a c]
  split_ifs <;> rfl
/-- Exact shell-profile agreement for the ideal complete-graph mixer ($n \ge 2$). -/
theorem inducedShellProfile_completeXYBlockMixer {m n : ℕ} (hn : 2 ≤ n) (β : ℝ)
    (y x : Fin m → Fin n) : inducedShellProfile (completeXYBlockMixer n β) y x =
      idealShellProfileVec m n β (hammingDist x y) := by
  ext r
  rw [inducedShellProfile_def, idealShellProfileVec_def,
    ← oneLayerShellTransfer_eq_shellTransfer hn y x r.1 β, oneLayerShellTransfer_def,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [productNormKernel_def]
  simp_rw [localNormKernel_def, oneSiteTransferFactor_completeXYBlockMixer hn β]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; rw [completeXYProductMixer_def, inner_productOneHotKet_productLiftOp, norm_prod]
/-- Poisson--Binomial representation of `idealShellProfileVec m n β t` for any $x \in S_t(y)$. -/
theorem idealShellProfileVec_eq_poissonBinomialVec {m n : ℕ} (hn : 2 ≤ n) (β : ℝ)
    {y x : Fin m → Fin n} {t : ℕ} (hx : x ∈ TauCeti.hammingSphere y t) :
    idealShellProfileVec m n β t =
      ProbabilityTheory.poissonBinomialVec
        (fun b ↦ 1 - if y b = x b then idealDiagProb n β else idealOffDiagProb n β) := by
  have hdist : hammingDist x y = t := (hammingDist_comm x y).trans (TauCeti.mem_hammingSphere.mp hx)
  rw [← hdist, ← inducedShellProfile_completeXYBlockMixer hn β y x,
    inducedShellProfile_eq_poissonBinomialVec (completeXYBlockMixer n β)
      (inner_completeXYBlockMixer n β) (completeXYBlockMixer_mapsTo_fixedWeightSubspace n β 1) y x]
  congr 1; ext b; rw [localNormKernel_completeXYBlockMixer hn β (y b) (x b)]

/-- Shell-level lumpability defect $\Delta_{\mathrm{lump}}^{(t)}(U)$. -/
noncomputable def shellLumpabilityDefect {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (y : Fin m → Fin n) (t : ℕ) : ℝ :=
  if h : (TauCeti.hammingSphere y t ×ˢ TauCeti.hammingSphere y t).Nonempty then
    (TauCeti.hammingSphere y t ×ˢ TauCeti.hammingSphere y t).sup' h fun p ↦
      ProbabilityTheory.tvDistVec (inducedShellProfile U y p.1) (inducedShellProfile U y p.2)
  else 0
lemma shellLumpabilityDefect_def {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (y : Fin m → Fin n) (t : ℕ) : shellLumpabilityDefect U y t =
      if h : (TauCeti.hammingSphere y t ×ˢ TauCeti.hammingSphere y t).Nonempty then
        (TauCeti.hammingSphere y t ×ˢ TauCeti.hammingSphere y t).sup' h fun p ↦
          ProbabilityTheory.tvDistVec (inducedShellProfile U y p.1) (inducedShellProfile U y p.2)
      else 0 := by rfl
/-- Nonnegativity of `shellLumpabilityDefect`. -/
lemma shellLumpabilityDefect_nonneg {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (y : Fin m → Fin n) (t : ℕ) : 0 ≤ shellLumpabilityDefect U y t := by
  rw [shellLumpabilityDefect_def]; split_ifs with h
  · exact finset_sup'_nonneg h fun _ _ ↦ ProbabilityTheory.tvDistVec_nonneg _ _
  · exact le_rfl
/-- Global lumpability defect $\Delta_{\mathrm{lump}}(U)$ (`eq:trotter-lumpability-defect`). -/
noncomputable def globalLumpabilityDefect {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (y : Fin m → Fin n) : ℝ :=
  (Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m))
    fun t ↦ shellLumpabilityDefect U y t
lemma globalLumpabilityDefect_def {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (y : Fin m → Fin n) : globalLumpabilityDefect U y =
      (Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m))
        fun t ↦ shellLumpabilityDefect U y t := by rfl
/-- Nonnegativity of `globalLumpabilityDefect`. -/
lemma globalLumpabilityDefect_nonneg {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (y : Fin m → Fin n) : 0 ≤ globalLumpabilityDefect U y := by
  rw [globalLumpabilityDefect_def]
  exact finset_sup'_nonneg _ fun t _ ↦ shellLumpabilityDefect_nonneg U y t

/-- Shell-level kernel error $\Delta_{\mathrm{shell}}^{(t)}(U, \beta)$. -/
noncomputable def shellKernelError {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (β : ℝ)
    (y : Fin m → Fin n) (t : ℕ) : ℝ :=
  if h : (TauCeti.hammingSphere y t).Nonempty then
    (TauCeti.hammingSphere y t).sup' h fun x ↦
      ProbabilityTheory.tvDistVec (inducedShellProfile U y x) (idealShellProfileVec m n β t)
  else 0
lemma shellKernelError_def {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (β : ℝ)
    (y : Fin m → Fin n) (t : ℕ) : shellKernelError U β y t =
      if h : (TauCeti.hammingSphere y t).Nonempty then
        (TauCeti.hammingSphere y t).sup' h fun x ↦
          ProbabilityTheory.tvDistVec (inducedShellProfile U y x) (idealShellProfileVec m n β t)
      else 0 := by rfl
/-- Nonnegativity of `shellKernelError`. -/
lemma shellKernelError_nonneg {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (β : ℝ)
    (y : Fin m → Fin n) (t : ℕ) : 0 ≤ shellKernelError U β y t := by
  rw [shellKernelError_def]; split_ifs with h
  · exact finset_sup'_nonneg h fun _ _ ↦ ProbabilityTheory.tvDistVec_nonneg _ _
  · exact le_rfl
/-- Global shell-kernel error $\Delta_{\mathrm{shell}}(U, \beta)$ (`eq:trotter-shell-error`). -/
noncomputable def globalShellKernelError {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (β : ℝ)
    (y : Fin m → Fin n) : ℝ :=
  (Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m))
    fun t ↦ shellKernelError U β y t
lemma globalShellKernelError_def {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (β : ℝ)
    (y : Fin m → Fin n) : globalShellKernelError U β y =
      (Finset.range (m + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero m))
        fun t ↦ shellKernelError U β y t := by rfl
/-- Nonnegativity of `globalShellKernelError`. -/
lemma globalShellKernelError_nonneg {m n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (β : ℝ)
    (y : Fin m → Fin n) : 0 ≤ globalShellKernelError U β y := by
  rw [globalShellKernelError_def]
  exact finset_sup'_nonneg _ fun t _ ↦ shellKernelError_nonneg U β y t

/-- Off-diagonal symbol pairs `{(a, c) : a ≠ c}` on `Fin n`. -/
def offDiagPairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
lemma offDiagPairs_def (n : ℕ) : offDiagPairs n = Finset.univ.filter fun p ↦ p.1 ≠ p.2 := by rfl
@[simp, grind =] lemma mem_offDiagPairs {n : ℕ} {p : Fin n × Fin n} :
    p ∈ offDiagPairs n ↔ p.1 ≠ p.2 := by simp [offDiagPairs_def]
/-- Local diagonal spread $\delta_{\mathrm{diag}}(U)$ (`eq:local-quotient-defect`). -/
noncomputable def localDiagSpread {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (fun a ↦ localNormKernel U a a) -
      Finset.univ.inf' h (fun a ↦ localNormKernel U a a) else 0
lemma localDiagSpread_def {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    localDiagSpread U = if h : (Finset.univ : Finset (Fin n)).Nonempty then
      Finset.univ.sup' h (fun a ↦ localNormKernel U a a) -
        Finset.univ.inf' h (fun a ↦ localNormKernel U a a) else 0 := by rfl
/-- Nonnegativity of `localDiagSpread`. -/
lemma localDiagSpread_nonneg {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    0 ≤ localDiagSpread U := by
  rw [localDiagSpread_def]; split_ifs with h
  · exact finset_sup'_sub_inf'_nonneg h _
  · exact le_rfl
/-- Diagonal entry differences are bounded by `localDiagSpread U`. -/
lemma abs_sub_localNormKernel_diag_le {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (a b : Fin n) :
    |localNormKernel U a a - localNormKernel U b b| ≤ localDiagSpread U := by
  rw [localDiagSpread_def]; split_ifs with h
  · have ha := Finset.le_sup' (f := fun c : Fin n ↦ localNormKernel U c c) (Finset.mem_univ a)
    have ha' := Finset.inf'_le (f := fun c : Fin n ↦ localNormKernel U c c) (Finset.mem_univ a)
    have hb := Finset.le_sup' (f := fun c : Fin n ↦ localNormKernel U c c) (Finset.mem_univ b)
    have hb' := Finset.inf'_le (f := fun c : Fin n ↦ localNormKernel U c c) (Finset.mem_univ b)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact absurd ⟨a, Finset.mem_univ a⟩ h

/-- Local off-diagonal spread $\delta_{\mathrm{off}}(U)$ (`eq:local-quotient-defect`). -/
noncomputable def localOffDiagSpread {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) : ℝ :=
  if h : (offDiagPairs n).Nonempty then
    (offDiagPairs n).sup' h (fun p ↦ localNormKernel U p.1 p.2) -
      (offDiagPairs n).inf' h (fun p ↦ localNormKernel U p.1 p.2) else 0
lemma localOffDiagSpread_def {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    localOffDiagSpread U = if h : (offDiagPairs n).Nonempty then
      (offDiagPairs n).sup' h (fun p ↦ localNormKernel U p.1 p.2) -
        (offDiagPairs n).inf' h (fun p ↦ localNormKernel U p.1 p.2) else 0 := by rfl
/-- Nonnegativity of `localOffDiagSpread`. -/
lemma localOffDiagSpread_nonneg {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    0 ≤ localOffDiagSpread U := by
  rw [localOffDiagSpread_def]; split_ifs with h
  · exact finset_sup'_sub_inf'_nonneg h (fun p ↦ localNormKernel U p.1 p.2)
  · exact le_rfl
/-- Off-diagonal entry differences are bounded by `localOffDiagSpread U`. -/
lemma abs_sub_localNormKernel_offDiag_le {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    {a c a' c' : Fin n} (hac : a ≠ c) (hac' : a' ≠ c') :
    |localNormKernel U a c - localNormKernel U a' c'| ≤ localOffDiagSpread U := by
  have hp : (a, c) ∈ offDiagPairs n := mem_offDiagPairs.mpr hac
  have hp' : (a', c') ∈ offDiagPairs n := mem_offDiagPairs.mpr hac'
  rw [localOffDiagSpread_def]; split_ifs with h
  · have ha := Finset.le_sup' (f := fun p : Fin n × Fin n ↦ localNormKernel U p.1 p.2) hp
    have hb := Finset.inf'_le (f := fun p : Fin n × Fin n ↦ localNormKernel U p.1 p.2) hp
    have ha' := Finset.le_sup' (f := fun p : Fin n × Fin n ↦ localNormKernel U p.1 p.2) hp'
    have hb' := Finset.inf'_le (f := fun p : Fin n × Fin n ↦ localNormKernel U p.1 p.2) hp'
    dsimp only at ha hb ha' hb'; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact absurd ⟨(a, c), hp⟩ h
/-- Local quotient defect $\delta_{\mathrm{quot}}(U)$ (`eq:local-quotient-defect`). -/
noncomputable def localQuotientDefect {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) : ℝ :=
  max (localDiagSpread U) (localOffDiagSpread U)
lemma localQuotientDefect_def {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    localQuotientDefect U = max (localDiagSpread U) (localOffDiagSpread U) := by rfl
/-- Nonnegativity of `localQuotientDefect`. -/
lemma localQuotientDefect_nonneg {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    0 ≤ localQuotientDefect U := le_max_of_le_left (localDiagSpread_nonneg U)

/-- Local diagonal error $\epsilon_{\mathrm{diag}}(U, \beta)$. -/
noncomputable def localDiagError {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (β : ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h fun a ↦ |localNormKernel U a a - idealDiagProb n β| else 0
lemma localDiagError_def {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (β : ℝ) :
    localDiagError U β = if h : (Finset.univ : Finset (Fin n)).Nonempty then
      Finset.univ.sup' h fun a ↦ |localNormKernel U a a - idealDiagProb n β| else 0 := by rfl
/-- Nonnegativity of `localDiagError`. -/
lemma localDiagError_nonneg {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (β : ℝ) :
    0 ≤ localDiagError U β := by
  rw [localDiagError_def]; split_ifs with h
  · exact finset_sup'_nonneg h fun _ _ ↦ abs_nonneg _
  · exact le_rfl
/-- Pointwise diagonal deviation bound by `localDiagError`. -/
lemma abs_localNormKernel_diag_sub_ideal_le {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (β : ℝ) (a : Fin n) : |localNormKernel U a a - idealDiagProb n β| ≤ localDiagError U β := by
  rw [localDiagError_def]; split_ifs with h
  · exact Finset.le_sup' (f := fun c : Fin n ↦ |localNormKernel U c c - idealDiagProb n β|)
      (Finset.mem_univ a)
  · exact absurd ⟨a, Finset.mem_univ a⟩ h
/-- Local off-diagonal error $\epsilon_{\mathrm{off}}(U, \beta)$. -/
noncomputable def localOffDiagError {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (β : ℝ) : ℝ :=
  if h : (offDiagPairs n).Nonempty then
    (offDiagPairs n).sup' h fun p ↦ |localNormKernel U p.1 p.2 - idealOffDiagProb n β| else 0
lemma localOffDiagError_def {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (β : ℝ) :
    localOffDiagError U β = if h : (offDiagPairs n).Nonempty then
      (offDiagPairs n).sup' h fun p ↦ |localNormKernel U p.1 p.2 - idealOffDiagProb n β|
      else 0 := by rfl
/-- Nonnegativity of `localOffDiagError`. -/
lemma localOffDiagError_nonneg {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n) (β : ℝ) :
    0 ≤ localOffDiagError U β := by
  rw [localOffDiagError_def]; split_ifs with h
  · exact finset_sup'_nonneg h fun _ _ ↦ abs_nonneg _
  · exact le_rfl
/-- Pointwise off-diagonal deviation bound by `localOffDiagError`. -/
lemma abs_localNormKernel_offDiag_sub_ideal_le {n : ℕ} (U : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (β : ℝ) {a c : Fin n} (hac : a ≠ c) :
    |localNormKernel U a c - idealOffDiagProb n β| ≤ localOffDiagError U β := by
  have hp : (a, c) ∈ offDiagPairs n := mem_offDiagPairs.mpr hac
  rw [localOffDiagError_def]; split_ifs with h
  · exact Finset.le_sup'
      (f := fun p : Fin n × Fin n ↦ |localNormKernel U p.1 p.2 - idealOffDiagProb n β|) hp
  · exact absurd ⟨(a, c), hp⟩ h

end NormalizedKernelsAndDefects

end Papers.arxiv_2607_13630
