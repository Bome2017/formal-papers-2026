module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Muñoz-Cabello, T. Nishimura, R. Oset
   Sinha, "Recovery problem of parametrizations from Legendre data", arXiv:2602.19924v1,
   https://arxiv.org/abs/2602.19924v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19924.Defs
public import Papers.arxiv_2602_19924.Recovery
public import Papers.arxiv_2602_19924.DensityPRF
public import Papers.arxiv_2602_19924.Examples

/-!
# Proof of Theorem 3 and Joint Non-Vacuity Verification

This module formalizes Section 5 (`_23022026_recovery.tex:795-825, 1921-1950`) of
C. Muñoz-Cabello, T. Nishimura, and R. Oset Sinha, *Recovery problem of parametrizations from
Legendre data* (`arXiv:2602.19924`), combining Theorem 2(1) (`Recovery.lean`) and Theorem 2(2)
(`DensityPRF.lean`) to prove **Theorem 3**:

* Every real-analytic mapping `f ∈ A(U_n, ℝ^{n+1})` is the weak Whitney `C^∞` limit of a sequence
  `{f_i}` of pseudo regular frontals, and for any such sequence, every point `f(x)` (`x ∈ U_n`) is
  recovered as the iterated limit of `recoverFromLegendreData ν_i a_i (x_{i,j})` along arbitrary
  sequences `x_{i,j} ∈ Reg(ν_i)` converging to `x`.

We also prove a concrete non-degenerate joint non-vacuity witness (`nonvacuity_main_theorems`)
exhibiting intended-domain objects in `ℝ^2 → ℝ^3` satisfying the hypotheses of Theorem 1,
Theorem 2(1), Theorem 2(2), and Theorem 3 simultaneously.
-/

public section

noncomputable section

open Set Topology TopologicalSpace Filter
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace Papers.arxiv_2602_19924

section Theorem3

variable {n : ℕ}

/-- Convergence in `SmoothMapSpace U` (with the weak Whitney `C^∞` topology) implies pointwise
convergence at every point `x ∈ U`. -/
theorem tendsto_eval_of_tendsto_smoothMapSpace
    {U : Opens (EuclideanSpace ℝ (Fin n))} {fSeq : ℕ → SmoothMapSpace U} {f : SmoothMapSpace U}
    (hfSeq : Tendsto fSeq atTop (𝓝 f)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (U : Set _)) :
    Tendsto (fun i => extZero U (fSeq i) x) atTop (𝓝 (extZero U f x)) := by
  have hjet :=
    (ContMDiffMap.continuous_openWeakWhitneyJet
      (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin (n + 1))) (n := (∞ : ℕ∞ω)) U).continuousAt.tendsto.comp
      hfSeq
  have h0 : Tendsto
      (fun i => ContMDiffMap.openWeakWhitneyJet U (fSeq i) ⟨0, bot_le⟩)
      atTop (𝓝 (ContMDiffMap.openWeakWhitneyJet U f ⟨0, bot_le⟩)) :=
    (continuous_apply (⟨0, bot_le⟩ : {m : ℕ // (m : ℕ∞ω) ≤ (∞ : ℕ∞ω)})).continuousAt.tendsto.comp
      hjet
  have hev : Tendsto
      (fun i => ContMDiffMap.openWeakWhitneyJet U (fSeq i) ⟨0, bot_le⟩ ⟨x, hx⟩)
      atTop (𝓝 (ContMDiffMap.openWeakWhitneyJet U f ⟨0, bot_le⟩ ⟨x, hx⟩)) :=
    (continuous_eval_const (⟨x, hx⟩ : U)).continuousAt.tendsto.comp h0
  have hval :=
    (ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin 0 => EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin (n + 1)))
      Fin.elim0).continuous.continuousAt.tendsto.comp hev
  simpa [Function.comp_def, ContMDiffMap.openWeakWhitneyJet_apply,
    ContMDiffMap.openIteratedFDerivContinuousMap_apply, iteratedFDerivWithin_zero_apply,
    extZero_def] using hval

/-- **Theorem 3** (`_23022026_recovery.tex:795-825, 1921-1950`, recovery from a given approximating
sequence): for any `f : SmoothMapSpace U` and any sequence `{f_i}` of pseudo regular frontals with
Gauss mappings `ν_i : Reg(f_i) → S^n` converging to `f` in the weak Whitney `C^∞` topology, every
`x ∈ U` admits approximating regular sequences `x_{i, j} ∈ Reg(ν_i)` converging to `x`, and along
any such sequences, `f(x)` is recovered as the double limit
`lim_{i → ∞} lim_{j → ∞} recoverFromLegendreData ν_i a_i (x_{i, j})`. -/
theorem theorem3_recovery_from_sequence
    (U : Opens (EuclideanSpace ℝ (Fin n))) {f : SmoothMapSpace U}
    {fSeq : ℕ → SmoothMapSpace U}
    {νSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hprf : ∀ i, IsPseudoRegularFrontalWith (U : Set _) (extZero U (fSeq i)) (νSeq i))
    (hfSeq : Tendsto fSeq atTop (𝓝 f)) :
    (∀ i, ∀ x ∈ (U : Set _), ∃ xSeq : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ j, xSeq j ∈ regularSet (regularSet (U : Set _) (extZero U (fSeq i))) (νSeq i)) ∧
      Tendsto xSeq atTop (𝓝 x)) ∧
    (∀ x ∈ (U : Set _),
      ∀ xSeq : ℕ → ℕ → EuclideanSpace ℝ (Fin n),
        (∀ i j,
          xSeq i j ∈ regularSet (regularSet (U : Set _) (extZero U (fSeq i))) (νSeq i)) →
        (∀ i, Tendsto (xSeq i) atTop (𝓝 x)) →
        (∀ i, Tendsto
          (fun j => recoverFromLegendreData (νSeq i)
            (heightFunction (extZero U (fSeq i)) (νSeq i)) (xSeq i j))
          atTop (𝓝 (extZero U (fSeq i) x))) ∧
        Tendsto
          (fun i => limUnder atTop fun j => recoverFromLegendreData (νSeq i)
            (heightFunction (extZero U (fSeq i)) (νSeq i)) (xSeq i j))
          atTop (𝓝 (extZero U f x))) := by
  constructor
  · intro i x hx
    exact (theorem2_part1_prf_recovery U.isOpen (hprf i)).1 x hx
  · intro x hx xSeq hxReg hxLim
    have hinner : ∀ i, Tendsto
        (fun j => recoverFromLegendreData (νSeq i)
          (heightFunction (extZero U (fSeq i)) (νSeq i)) (xSeq i j))
        atTop (𝓝 (extZero U (fSeq i) x)) := fun i =>
      (theorem2_part1_prf_recovery U.isOpen (hprf i)).2 x hx (xSeq i) (hxReg i) (hxLim i)
    refine ⟨hinner, ?_⟩
    have hlim_eq : (fun i => limUnder atTop fun j => recoverFromLegendreData (νSeq i)
        (heightFunction (extZero U (fSeq i)) (νSeq i)) (xSeq i j)) =
        fun i => extZero U (fSeq i) x := by
      funext i
      exact (hinner i).limUnder_eq
    rw [hlim_eq]
    exact tendsto_eval_of_tendsto_smoothMapSpace hfSeq hx

/-- **Theorem 3** (`_23022026_recovery.tex:795-825, 1921-1950`, complete existence + recovery form):
every real-analytic mapping `f ∈ A(U_n, ℝ^{n+1})` admits a sequence `{f_i}` of pseudo regular
frontals converging to `f` in the weak Whitney `C^∞` topology, and for every `x ∈ U_n`, `f(x)` is
recovered from the sequence of Legendre data `{(ν_i, a_i)}` as an iterated limit along arbitrary
regular-point sequences converging to `x`. -/
theorem theorem3_complete
    (U : Opens (EuclideanSpace ℝ (Fin n))) {f : SmoothMapSpace U}
    (hf : f ∈ analyticMapSet U) :
    ∃ (fSeq : ℕ → SmoothMapSpace U)
      (νSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))),
      (∀ i, IsPseudoRegularFrontalWith (U : Set _) (extZero U (fSeq i)) (νSeq i)) ∧
      Tendsto fSeq atTop (𝓝 f) ∧
      (∀ i, ∀ x ∈ (U : Set _), ∃ xSeq : ℕ → EuclideanSpace ℝ (Fin n),
        (∀ j, xSeq j ∈ regularSet (regularSet (U : Set _) (extZero U (fSeq i))) (νSeq i)) ∧
        Tendsto xSeq atTop (𝓝 x)) ∧
      (∀ x ∈ (U : Set _),
        ∀ xSeq : ℕ → ℕ → EuclideanSpace ℝ (Fin n),
          (∀ i j,
            xSeq i j ∈ regularSet (regularSet (U : Set _) (extZero U (fSeq i))) (νSeq i)) →
          (∀ i, Tendsto (xSeq i) atTop (𝓝 x)) →
          Tendsto
            (fun i => limUnder atTop fun j => recoverFromLegendreData (νSeq i)
              (heightFunction (extZero U (fSeq i)) (νSeq i)) (xSeq i j))
            atTop (𝓝 (extZero U f x))) := by
  rcases exists_seq_prf_tendsto_of_mem_analyticMapSet U hf with ⟨fSeq, hmem, htend⟩
  have hex : ∀ i, ∃ ν, IsPseudoRegularFrontalWith (U : Set _) (extZero U (fSeq i)) ν := fun i =>
    (isPseudoRegularFrontal_iff.mp ((mem_pseudoRegularFrontalSet_iff).mp (hmem i)))
  choose νSeq hνSeq using hex
  have hrec := theorem3_recovery_from_sequence U hνSeq htend
  refine ⟨fSeq, νSeq, hνSeq, htend, hrec.1, fun x hx xSeq hxReg hxLim =>
    (hrec.2 x hx xSeq hxReg hxLim).2⟩

/-- Joint non-vacuity witness showing that the hypotheses of Theorem 1, Theorem 2(1), Theorem 2(2),
and Theorem 3 are all inhabited on concrete non-degenerate singular surfaces in `ℝ^2 → ℝ^3`:
the cuspidal cross-cap (regular frontal), the cross-cap (pseudo regular frontal that is not a
frontal), and the cuspidal edge (analytic frontal that is not a regular frontal). -/
theorem nonvacuity_main_theorems :
    IsRegularFrontal (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) cuspidalCrosscapMap ∧
      (IsPseudoRegularFrontal (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) crosscapMap ∧
        ¬ IsFrontal (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) crosscapMap) ∧
      ∃ f ∈ analyticMapSet (⊤ : Opens (EuclideanSpace ℝ (Fin 2))),
        ¬ IsRegularFrontal (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) (extZero ⊤ f) ∧
        f ∈ closure (pseudoRegularFrontalSet (⊤ : Opens (EuclideanSpace ℝ (Fin 2)))) := by
  refine ⟨cuspidalCrosscapMap_isRegularFrontal,
    ⟨crosscapMap_isPseudoRegularFrontal, crosscapMap_not_isFrontal⟩, ?_⟩
  have hAn : AnalyticOnNhd ℝ cuspidalEdgeMap (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) :=
    (isFrontal_iff.mp cuspidalEdgeMap_isFrontal).1
  let f : SmoothMapSpace (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) :=
    smoothMapOfAnalyticOnNhd ⊤ cuspidalEdgeMap hAn
  have hfMem : f ∈ analyticMapSet (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) :=
    smoothMapOfAnalyticOnNhd_mem_analyticMapSet ⊤ cuspidalEdgeMap hAn
  have hfEq : extZero (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) f = cuspidalEdgeMap := by
    funext x
    exact extZero_smoothMapOfAnalyticOnNhd_eqOn ⊤ cuspidalEdgeMap hAn (Set.mem_univ x)
  refine ⟨f, hfMem, ?_, theorem2_part2_prf_dense_in_analytic ⊤ hfMem⟩
  rw [hfEq]
  exact cuspidalEdgeMap_not_isRegularFrontal

end Theorem3

end Papers.arxiv_2602_19924

end
end
