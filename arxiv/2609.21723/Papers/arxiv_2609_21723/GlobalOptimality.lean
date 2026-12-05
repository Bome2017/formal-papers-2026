module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis F. Abanto-Leon, Setareh Maghsudi,
   "Secure RIS-Aided Multicasting: Globally Optimal Beam Management and Discrete-Phase RIS
   Configuration", arXiv:2609.21723 (v1), https://arxiv.org/abs/2609.21723, DOI:
   https://doi.org/10.1109/TVT.2026.3697584. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21723.Reformulation
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Global Optimality Equivalence (`arXiv:2609.21723v1`, Section III-E)

This module establishes the exact feasibility and global optimality equivalence between the
original nonconvex MINLP $\mathcal{P}$ and the reformulated MIQCP $\mathcal{P}'$ from
Section III-E of Abanto-Leon and Maghsudi (`arXiv:2609.21723v1`), together with an explicit
non-degenerate multi-beam, multi-RIS, multi-user, multi-eavesdropper instantiation witnessing
joint satisfiability of all standing hypotheses.
-/

namespace Papers.arxiv_2609_21723

open scoped BigOperators Matrix

public section

noncomputable section

/-- Every feasible solution `Ω'` of the reformulated MIQCP `𝒫'` projects to a feasible solution
`Ω = (α, w)` of the original MINLP `𝒫` whose wiretap SNR is bounded above by `g(Ω') = μ`.
Source correspondence: `arXiv:2609.21723v1`, Section III-E, Problem `𝒫'`. -/
theorem feasibleP'_implies_feasibleP (sys : SystemParams) (hwp : sys.WellPosed)
    {Ω' : DecisionVarsP' sys.K sys.E sys.M sys.Q} (hfeas' : FeasibleP' sys Ω') :
    FeasibleP sys Ω'.toDecisionVarsP ∧ wiretapSNR sys Ω'.toDecisionVarsP ≤ objectiveP' Ω' := by
  rw [feasibleP'_def] at hfeas'
  rcases hfeas' with ⟨hc1, hc2, hd1, hd2, hd3, he1, hf1, hf2, hf3,
    hg1, hg2, hg3, hg4, hg5, hg6, hg7⟩
  have hc3 : ConstraintC3 sys Ω'.toDecisionVarsP :=
    (proposition3 sys Ω'.toDecisionVarsP).mpr ⟨Ω'.Z, hf1, hf2, hf3⟩
  have hd4 : ConstraintD4 sys Ω'.toDecisionVarsP Ω'.delta :=
    (proposition2 sys hwp Ω'.toDecisionVarsP Ω'.delta hc1 hc2 hc3 hd2).mpr he1
  have hobj : wiretapSNR sys Ω'.toDecisionVarsP ≤ objectiveP' Ω' := by
    rw [objectiveP'_def]
    exact (proposition1 sys hwp Ω'.toDecisionVarsP Ω'.mu).mpr ⟨Ω'.delta, hd1, hd2, hd3, hd4⟩
  have hc4 : ConstraintC4 sys Ω'.toDecisionVarsP :=
    (proposition4 sys hwp Ω'.toDecisionVarsP Ω'.Z hc1 hc2 hf1 hf2 hf3).mpr
      ⟨Ω'.R, Ω'.Y, hg1, hg2, hg3, hg4, hg5, hg6, hg7⟩
  rw [feasibleP_def]
  exact ⟨⟨hc1, hc2, hc3, hc4⟩, hobj⟩

/-- Every feasible solution `Ω` of `𝒫` with `f(Ω) ≤ μ` lifts to a feasible solution `Ω'` of `𝒫'`
with `Ω'.toDecisionVarsP = Ω` and `g(Ω') = μ`.
Source correspondence: `arXiv:2609.21723v1`, Section III-E, Problem `𝒫'`. -/
theorem feasibleP_lifts_to_feasibleP' (sys : SystemParams) (hwp : sys.WellPosed)
    {Ω : DecisionVarsP sys.K sys.M} (hfeas : FeasibleP sys Ω) {mu : ℝ}
    (hle : wiretapSNR sys Ω ≤ mu) :
    ∃ Ω' : DecisionVarsP' sys.K sys.E sys.M sys.Q,
      Ω'.toDecisionVarsP = Ω ∧ objectiveP' Ω' = mu ∧ FeasibleP' sys Ω' := by
  rw [feasibleP_def] at hfeas
  rcases hfeas with ⟨hc1, hc2, hc3, hc4⟩
  rcases (proposition1 sys hwp Ω mu).mp hle with ⟨delta, hd1, hd2, hd3, hd4⟩
  have he1 : ConstraintE1 sys Ω delta :=
    (proposition2 sys hwp Ω delta hc1 hc2 hc3 hd2).mp hd4
  rcases (proposition3 sys Ω).mp hc3 with ⟨Z, hf1, hf2, hf3⟩
  rcases (proposition4 sys hwp Ω Z hc1 hc2 hf1 hf2 hf3).mp hc4 with
    ⟨R, Y, hg1, hg2, hg3, hg4, hg5, hg6, hg7⟩
  refine ⟨⟨mu, Ω.alpha, delta, Ω.w, Z, R, Y⟩, rfl, rfl, ?_⟩
  rw [feasibleP'_def]
  exact ⟨hc1, hc2, hd1, hd2, hd3, he1, hf1, hf2, hf3, hg1, hg2, hg3, hg4, hg5, hg6, hg7⟩

/-- Exact epigraph feasibility equivalence between `𝒫` and `𝒫'`.
Source correspondence: `arXiv:2609.21723v1`, Section III-E. -/
theorem feasible_epigraph_equiv (sys : SystemParams) (hwp : sys.WellPosed)
    (Ω : DecisionVarsP sys.K sys.M) (mu : ℝ) :
    (FeasibleP sys Ω ∧ wiretapSNR sys Ω ≤ mu) ↔
      ∃ Ω' : DecisionVarsP' sys.K sys.E sys.M sys.Q,
        Ω'.toDecisionVarsP = Ω ∧ objectiveP' Ω' = mu ∧ FeasibleP' sys Ω' := by
  constructor
  · rintro ⟨hfeas, hle⟩
    exact feasibleP_lifts_to_feasibleP' sys hwp hfeas hle
  · rintro ⟨Ω', hproj, hobj, hfeas'⟩
    have h := feasibleP'_implies_feasibleP sys hwp hfeas'
    rw [hproj, hobj] at h
    exact h

/-- `𝒫` has a feasible solution if and only if `𝒫'` has a feasible solution.
Source correspondence: `arXiv:2609.21723v1`, Section III-E. -/
theorem feasibleP_iff_exists_feasibleP' (sys : SystemParams) (hwp : sys.WellPosed) :
    (∃ Ω : DecisionVarsP sys.K sys.M, FeasibleP sys Ω) ↔
      (∃ Ω' : DecisionVarsP' sys.K sys.E sys.M sys.Q, FeasibleP' sys Ω') := by
  constructor
  · rintro ⟨Ω, hfeas⟩
    rcases feasibleP_lifts_to_feasibleP' sys hwp hfeas (le_refl _) with ⟨Ω', _, _, hfeas'⟩
    exact ⟨Ω', hfeas'⟩
  · rintro ⟨Ω', hfeas'⟩
    exact ⟨Ω'.toDecisionVarsP, (feasibleP'_implies_feasibleP sys hwp hfeas').1⟩

/-- **Global Optimality (Forward)**: Any global optimal solution `Ω*` of `𝒫` lifts to a global
optimal solution `Ω'*` of `𝒫'` achieving the exact same objective value `g(Ω'*) = f(Ω*)`.
Source correspondence: `arXiv:2609.21723v1`, Section III-E. -/
theorem globalOptimalP_lifts_to_globalOptimalP' (sys : SystemParams) (hwp : sys.WellPosed)
    {Ωstar : DecisionVarsP sys.K sys.M} (hopt : IsGlobalOptimalP sys Ωstar) :
    ∃ Ω'star : DecisionVarsP' sys.K sys.E sys.M sys.Q,
      Ω'star.toDecisionVarsP = Ωstar ∧
      objectiveP' Ω'star = wiretapSNR sys Ωstar ∧
      IsGlobalOptimalP' sys Ω'star := by
  rw [isGlobalOptimalP_def] at hopt
  rcases hopt with ⟨hfeas, hmin⟩
  rcases feasibleP_lifts_to_feasibleP' sys hwp hfeas (le_refl _) with
    ⟨Ω'star, hproj, hobj, hfeas'⟩
  refine ⟨Ω'star, hproj, hobj, ?_⟩
  rw [isGlobalOptimalP'_def]
  refine ⟨hfeas', fun Ω' hΩ' => ?_⟩
  have h := feasibleP'_implies_feasibleP sys hwp hΩ'
  have hle1 : wiretapSNR sys Ωstar ≤ wiretapSNR sys Ω'.toDecisionVarsP := hmin _ h.1
  linarith

/-- **Global Optimality (Backward)**: The `(α, w)`-projection of any global optimal solution `Ω'*`
of `𝒫'` is globally optimal for `𝒫` and achieves the exact same objective value
`f(Ω'*.toDecisionVarsP) = g(Ω'*)`.
Source correspondence: `arXiv:2609.21723v1`, Section III-E. -/
theorem globalOptimalP'_projects_to_globalOptimalP (sys : SystemParams) (hwp : sys.WellPosed)
    {Ω'star : DecisionVarsP' sys.K sys.E sys.M sys.Q}
    (hopt' : IsGlobalOptimalP' sys Ω'star) :
    IsGlobalOptimalP sys Ω'star.toDecisionVarsP ∧
      wiretapSNR sys Ω'star.toDecisionVarsP = objectiveP' Ω'star := by
  rw [isGlobalOptimalP'_def] at hopt'
  rcases hopt' with ⟨hfeas', hmin'⟩
  have hproj := feasibleP'_implies_feasibleP sys hwp hfeas'
  rcases feasibleP_lifts_to_feasibleP' sys hwp hproj.1 (le_refl _) with
    ⟨Ω'tight, _, hobj_tight, hfeas_tight⟩
  have hle_tight : objectiveP' Ω'star ≤ objectiveP' Ω'tight := hmin' Ω'tight hfeas_tight
  have heq_obj : wiretapSNR sys Ω'star.toDecisionVarsP = objectiveP' Ω'star := by
    linarith [hproj.2]
  rw [isGlobalOptimalP_def]
  refine ⟨⟨hproj.1, fun Ω hΩ => ?_⟩, heq_obj⟩
  rcases feasibleP_lifts_to_feasibleP' sys hwp hΩ (le_refl _) with
    ⟨Ω', _, hobj', hfeasΩ'⟩
  have hle' := hmin' Ω' hfeasΩ'
  linarith

/-- Equality of global infimum objective values of `𝒫` and `𝒫'` whenever `𝒫` is feasible.
Source correspondence: `arXiv:2609.21723v1`, Section III-E. -/
theorem optimal_values_eq (sys : SystemParams) (hwp : sys.WellPosed)
    (hfeas : ∃ Ω : DecisionVarsP sys.K sys.M, FeasibleP sys Ω) :
    sInf {v : ℝ | ∃ Ω : DecisionVarsP sys.K sys.M, FeasibleP sys Ω ∧ wiretapSNR sys Ω = v} =
      sInf {v : ℝ | ∃ Ω' : DecisionVarsP' sys.K sys.E sys.M sys.Q,
        FeasibleP' sys Ω' ∧ objectiveP' Ω' = v} := by
  set SP := {v : ℝ | ∃ Ω : DecisionVarsP sys.K sys.M, FeasibleP sys Ω ∧ wiretapSNR sys Ω = v}
  set SP' := {v : ℝ | ∃ Ω' : DecisionVarsP' sys.K sys.E sys.M sys.Q,
    FeasibleP' sys Ω' ∧ objectiveP' Ω' = v}
  have hSP_nonempty : SP.Nonempty := by
    rcases hfeas with ⟨Ω, hΩ⟩
    exact ⟨wiretapSNR sys Ω, Ω, hΩ, rfl⟩
  have hSP'_nonempty : SP'.Nonempty := by
    rcases (feasibleP_iff_exists_feasibleP' sys hwp).mp hfeas with ⟨Ω', hΩ'⟩
    exact ⟨objectiveP' Ω', Ω', hΩ', rfl⟩
  have hSP_bdd : BddBelow SP := by
    refine ⟨0, ?_⟩
    rintro v ⟨Ω, _, rfl⟩
    exact wiretapSNR_nonneg sys Ω
  have hSP'_bdd : BddBelow SP' := by
    refine ⟨0, ?_⟩
    rintro v ⟨Ω', hΩ', rfl⟩
    exact le_trans (wiretapSNR_nonneg sys _) (feasibleP'_implies_feasibleP sys hwp hΩ').2
  apply le_antisymm
  · apply le_csInf hSP'_nonempty
    rintro v ⟨Ω', hΩ', rfl⟩
    have h := feasibleP'_implies_feasibleP sys hwp hΩ'
    exact le_trans (csInf_le hSP_bdd ⟨Ω'.toDecisionVarsP, h.1, rfl⟩) h.2
  · apply le_csInf hSP_nonempty
    rintro v ⟨Ω, hΩ, rfl⟩
    rcases feasibleP_lifts_to_feasibleP' sys hwp hΩ (le_refl _) with ⟨Ω', _, hobj', hΩ'⟩
    exact le_of_le_of_eq (csInf_le hSP'_bdd ⟨Ω', hΩ', rfl⟩) hobj'

/-- Concrete non-degenerate multicast network instance (`K = 2` beams, `N = 2` BS antennas,
`M = 2` RIS elements, `U = 2` legitimate users, `E = 2` colluding eavesdroppers, `Q = 2`
discrete phase shifts `{0, π}`) demonstrating joint satisfiability of `SystemParams.WellPosed`
and `FeasibleP`. -/
@[reducible, expose]
def sampleMulticastSystem : SystemParams where
  K := 2
  N := 2
  M := 2
  U := 2
  E := 2
  Q := 2
  Ptx := 2
  beamCodebook := fun k n => if k = 0 then 1 else if n = 0 then 1 else -1
  phaseAngles := fun q => if q = 0 then 0 else Real.pi
  channelRISBS := Matrix.of fun m n => if m = n then 1 else 0
  channelUser := fun _ _ => 1
  channelEave := fun _ m => if m = 0 then 1 else -1
  noiseStdUser := fun _ => 1
  noiseStdEave := fun _ => 1
  snrThreshold := 1

/-- Optimal decision vector `Ω* = ([1, 0]^T, [1, 1]^T)` for `sampleMulticastSystem`. -/
@[reducible, expose]
def sampleOptimalVarsP : DecisionVarsP 2 2 where
  alpha := fun k => if k = 0 then 1 else 0
  w := fun _ => 1

lemma sampleMulticastSystem_wellPosed : sampleMulticastSystem.WellPosed := by
  refine ⟨by norm_num, ?_, ?_, ?_, by norm_num⟩
  · intro k
    rw [vecL2Norm_sq_eq_sum, Fin.sum_univ_two]
    fin_cases k <;> norm_num
  · intro u
    norm_num
  · intro e
    norm_num

lemma sampleOptimalVarsP_wiretapSNR :
    wiretapSNR sampleMulticastSystem sampleOptimalVarsP = 0 := by
  rw [wiretapSNR_def, Fin.sum_univ_two]
  have he : ∀ e : Fin 2, eaveSNR sampleMulticastSystem sampleOptimalVarsP e = 0 := by
    intro e
    rw [eaveSNR_def, Fin.sum_univ_two]
    simp [cascadedGain_eq_sum, Matrix.mulVec, dotProduct]
  simp [he]

lemma sampleOptimalVarsP_globalOptimal :
    IsGlobalOptimalP sampleMulticastSystem sampleOptimalVarsP := by
  rw [isGlobalOptimalP_def, feasibleP_def]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k
    fin_cases k <;> simp
  · rw [constraintC2_def, Fin.sum_univ_two]
    norm_num
  · intro m
    refine ⟨0, ?_⟩
    rw [discretePhaseVec_apply, phaseAtom_def]
    simp
  · intro u
    rw [userSNR_def, Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, Complex.ofReal_one, one_mul, Fin.reduceEq,
      Complex.ofReal_zero, zero_mul, add_zero, one_pow, div_one]
    have hgain :
        cascadedGain (Matrix.of fun m n : Fin 2 => if m = n then (1 : ℂ) else 0)
          (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) (fun _ : Fin 2 => (1 : ℂ)) = 2 := by
      rw [cascadedGain_eq_sum, Fin.sum_univ_two]
      simp [Matrix.mulVec, dotProduct]
      norm_num
    rw [hgain]
    norm_num
  · intro Ω _
    rw [sampleOptimalVarsP_wiretapSNR]
    exact wiretapSNR_nonneg sampleMulticastSystem Ω

/-- Non-vacuity witness: `sampleMulticastSystem` is well-posed and admits a globally optimal
solution `Ω'*` to the reformulated MIQCP `𝒫'` with zero wiretap leakage `g(Ω'*) = 0`. -/
theorem nonvacuous_miqcp_instance :
    sampleMulticastSystem.WellPosed ∧
      ∃ Ω'star : DecisionVarsP' 2 2 2 2,
        IsGlobalOptimalP' sampleMulticastSystem Ω'star ∧ objectiveP' Ω'star = 0 := by
  refine ⟨sampleMulticastSystem_wellPosed, ?_⟩
  rcases globalOptimalP_lifts_to_globalOptimalP' sampleMulticastSystem
      sampleMulticastSystem_wellPosed sampleOptimalVarsP_globalOptimal with
    ⟨Ω'star, _, hobj, hopt'⟩
  exact ⟨Ω'star, hopt', hobj.trans sampleOptimalVarsP_wiretapSNR⟩

end

end

end Papers.arxiv_2609_21723
