module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tahani Mtar and Radhouane Fekih-Salem, "Global dynamics and bifurcation analysis of a chemostat
model with obligate mutualism and mortality", arXiv:2603.11002 (v1),
https://arxiv.org/abs/2603.11002. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2603.11002/README.md.
-/

public import PaperLib.Analysis.ODE.OmegaLimitCompact
public import Papers.arxiv_2603_11002.Stability

import Mathlib.Analysis.ODE.Gronwall

/-!
# Global Asymptotic Stability of the Washout Equilibrium Without Mortality

Mass-invariant hyperplane reduction to the two-dimensional simplex `chemostatSimplexM`, active
growth-region disjointness and southeast separation without `HasAtMostTwoBoundaryRoots`,
visit-monotonicity and global attractivity of `(0, 0)` on `chemostatSimplexM`, and 3D global
asymptotic stability of the washout equilibrium `washoutEquilibrium` in
`ODE.nonnegOrthant (Fin 3)` whenever no positive coexistence equilibrium exists (proved 100%
under standard Lean axioms).

## Main declarations

- **Mass conservation & planar reduction**: `totalMass_sub_eq_exp_of_noMortality`,
  `tendsto_totalMass_of_noMortality`, `isGlobalForwardODESol_planar_lift_iff`,
  `exists_isGlobalForwardODESol_chemostatPlanarField`, `isPositivelyInvariant_chemostatSimplexM`,
  `eqOn_Ici_of_isGlobalForwardODESol_chemostatPlanarField`.
- **Planar active regions & separation**: `planarActiveOne`, `planarActiveTwo`,
  `isCompact_chemostatSimplexM_noMortality`, `isCompact_planarActiveOne`,
  `isCompact_planarActiveTwo`, `planarActiveOne_inter_planarActiveTwo_eq_empty`,
  `not_mem_planarActive_southeast`.
- **Planar visit-monotonicity & global attractivity**: `planarActiveOne_antitone_snd`,
  `planarActiveTwo_antitone_fst`, `planar_tendsto_zero_of_not_exists_posEq`.
- **3D global asymptotic stability of `ℰ₀`**: `mem_omegaLimitSet_of_isGlobalForwardODESol`,
  `washoutEquilibrium_mem_omegaLimitSet_of_noMortality`,
  `tendsto_washoutEquilibrium_of_noMortality_of_not_exists_posEq`,
  `isGloballyAsymptoticallyStableIn_washoutEquilibrium_of_noMortality`,
  `isLyapunovStableOn_and_tendsto_washoutEquilibrium_of_noMortality`,
  `unique_isChemostatEquilibrium_iff_not_exists_isPositiveEquilibrium`.

## Source correspondence

- Preprint: `arXiv:2603.11002v1` (`MFS-HAL-ArXiv-2026-03-11.tex`, lines 701–796).
- `\label{ModelDiEgaux_Varz}`, `\label{ModelDiEgaux_Asym}`, `\label{ModelDiEqualModRed}`:
  `totalMass_sub_eq_exp_of_noMortality`, `tendsto_totalMass_of_noMortality`,
  `isGlobalForwardODESol_planar_lift_iff`, `exists_isGlobalForwardODESol_chemostatPlanarField`,
  `isPositivelyInvariant_chemostatSimplexM`.
- Section 4 Proposition (lines 748–750): `planar_tendsto_zero_of_not_exists_posEq`,
  `tendsto_washoutEquilibrium_of_noMortality_of_not_exists_posEq`,
  `isGloballyAsymptoticallyStableIn_washoutEquilibrium_of_noMortality`,
  `isLyapunovStableOn_and_tendsto_washoutEquilibrium_of_noMortality`.

## Formalization notes

- In `arXiv:2603.11002v1`, the proof of the Section 4 Proposition (lines 781–784) claims that once
  a trajectory of the reduced system `\label{ModelDiEqualModRed}` enters region `II`
  (`x₁' < 0, x₂' < 0`), it remains in `II` for all future time so both coordinates decrease
  monotonically. That invariance claim is false in general (counterexamples are verified in the
  example suite). The 3D global asymptotic stability statement itself holds as formalized here,
  proved directly via active-region visit-monotonicity, southeast separation, Grönwall continuous
  dependence on `ODE.omegaLimitSet`, and local asymptotic stability of `washoutEquilibrium`.
-/

public section

namespace Papers.arxiv_2603_11002

open Filter Function Metric ODE Real Set Topology
open scoped NNReal

/-! ### 1. Mass-Invariant Hyperplane and Planar Reduction -/

private lemma noMortality_hasPosRates_of_pos {s d : ℝ} (hs : 0 < s) (hd : 0 < d) :
    (ChemostatParams.noMortality s d).HasPosRates := by
  simp only [ChemostatParams.hasPosRates_iff, ChemostatParams.noMortality_feedConc,
    ChemostatParams.noMortality_dilutionRate, ChemostatParams.noMortality_removalRateOne,
    ChemostatParams.noMortality_removalRateTwo]
  exact ⟨hs, hd, hd, hd⟩

private lemma mem_chemostatSimplexM_noMortality_iff {s d : ℝ} (hd : 0 < d) {p : ℝ × ℝ} :
    p ∈ chemostatSimplexM (ChemostatParams.noMortality s d) ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ s := by
  simp only [mem_chemostatSimplexM_iff, ChemostatParams.noMortality_removalRateOne,
    ChemostatParams.noMortality_removalRateTwo, ChemostatParams.noMortality_dilutionRate,
    ChemostatParams.noMortality_feedConc, div_self hd.ne', one_mul]

private lemma mem_interior_chemostatSimplexM_noMortality_iff {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    {p : ℝ × ℝ} :
    p ∈ interior (chemostatSimplexM (ChemostatParams.noMortality s d)) ↔
      0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < s := by
  rw [interior_chemostatSimplexM (noMortality_hasPosRates_of_pos hs hd)]
  simp only [mem_ofPred_eq, ChemostatParams.noMortality_removalRateOne,
    ChemostatParams.noMortality_removalRateTwo, ChemostatParams.noMortality_dilutionRate,
    ChemostatParams.noMortality_feedConc, div_self hd.ne', one_mul]

private lemma equilibriumSubstrate_noMortality {s d : ℝ} (hd : 0 < d) (x₁ x₂ : ℝ) :
    equilibriumSubstrate (ChemostatParams.noMortality s d) x₁ x₂ = s - x₁ - x₂ := by
  simp only [equilibriumSubstrate_def, ChemostatParams.noMortality_feedConc,
    ChemostatParams.noMortality_removalRateOne, ChemostatParams.noMortality_removalRateTwo,
    ChemostatParams.noMortality_dilutionRate, div_self hd.ne', one_mul]

private lemma boundaryGrowthProfile_noMortality {s d : ℝ} (hd : 0 < d) (f : ℝ × ℝ → ℝ)
    (y : ℝ) : boundaryGrowthProfile s d d f y = f (s - y, y) := by
  simp only [boundaryGrowthProfile_apply, div_self hd.ne', one_mul]

/-- Exact total-mass exponential relaxation in the mortality-free regime `D₁ = D₂ = D`:
`totalMass (u t) = S_in + (totalMass u₀ - S_in) * exp (-D * t)` for all `t ≥ 0`. -/
theorem totalMass_sub_eq_exp_of_noMortality (s d : ℝ) {f₁ f₂ : ℝ × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {u₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsGlobalForwardODESol (chemostatField (ChemostatParams.noMortality s d) f₁ f₂) Ω u₀ u)
    {t : ℝ} (ht : 0 ≤ t) :
    totalMass (u t) = s + (totalMass u₀ - s) * Real.exp (-d * t) := by
  let y : ℝ → ℝ := fun r ↦ totalMass (u r) - s
  have hy_deriv : ∀ r ≥ 0, HasDerivWithinAt y (-d * y r) (Ici 0) r := fun r hr ↦ by
    have hd1 : HasDerivWithinAt (fun τ ↦ totalMass (u τ))
        (totalMass (chemostatField (ChemostatParams.noMortality s d) f₁ f₂ (u r))) (Ici 0) r := by
      simpa only [Function.comp_def, totalMassCLM_apply] using
        totalMassCLM.hasFDerivAt.comp_hasDerivWithinAt r (hu.hasDerivWithinAt hr)
    have htm : totalMass (chemostatField (ChemostatParams.noMortality s d) f₁ f₂ (u r)) =
        -d * y r := by
      rw [totalMass_chemostatField]
      simp only [ChemostatParams.noMortality_dilutionRate, ChemostatParams.noMortality_feedConc,
        ChemostatParams.noMortality_removalRateOne, ChemostatParams.noMortality_removalRateTwo,
        y, totalMass_def]
      ring
    exact htm ▸ hd1.sub_const s
  have hsol := eq_mul_exp_of_hasDerivWithinAt_mul hy_deriv t ht
  dsimp only [y] at hsol
  rw [hu.apply_zero] at hsol
  linarith

/-- Convergence `totalMass (u t) → S_in` as `t → +∞` whenever `0 < D` in the mortality-free
regime. -/
theorem tendsto_totalMass_of_noMortality (s : ℝ) {d : ℝ} (hd : 0 < d) {f₁ f₂ : ℝ × ℝ → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {u₀ : EuclideanSpace ℝ (Fin 3)}
    {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsGlobalForwardODESol (chemostatField (ChemostatParams.noMortality s d) f₁ f₂) Ω u₀ u) :
    Tendsto (fun t ↦ totalMass (u t)) atTop (𝓝 s) := by
  have hneg : Tendsto (fun t : ℝ ↦ -d * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hd) tendsto_id
  have hexp : Tendsto (fun t ↦ s + (totalMass u₀ - s) * Real.exp (-d * t)) atTop (𝓝 s) := by
    simpa only [Function.comp_def, mul_zero, add_zero] using
      tendsto_const_nhds.add ((Real.tendsto_exp_atBot.comp hneg).const_mul (totalMass u₀ - s))
  exact hexp.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (totalMass_sub_eq_exp_of_noMortality s d hu ht).symm)

private noncomputable def planarLiftCLM : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ chemostatVec (-q.1 - q.2) q.1 q.2
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp; ring }

private noncomputable def planarProjCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) 1).prod (EuclideanSpace.proj (𝕜 := ℝ) 2)

private lemma planarLift_eq_add (s : ℝ) (q : ℝ × ℝ) :
    chemostatVec (s - q.1 - q.2) q.1 q.2 = chemostatVec s 0 0 + planarLiftCLM q := by
  ext i; fin_cases i <;> simp [planarLiftCLM]; ring

private lemma planarLift_mem_nonnegOrthant_iff {s d : ℝ} (hd : 0 < d) (q : ℝ × ℝ) :
    chemostatVec (s - q.1 - q.2) q.1 q.2 ∈ nonnegOrthant (Fin 3) ↔
      q ∈ chemostatSimplexM (ChemostatParams.noMortality s d) := by
  rw [mem_nonnegOrthant_chemostatVec_iff, mem_chemostatSimplexM_noMortality_iff hd]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

private lemma planarLift_chemostatPlanarField (s d : ℝ) (f₁ f₂ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    planarLiftCLM (chemostatPlanarField s d f₁ f₂ q) =
      chemostatField (ChemostatParams.noMortality s d) f₁ f₂
        (chemostatVec (s - q.1 - q.2) q.1 q.2) := by
  ext i; fin_cases i <;> simp [planarLiftCLM, chemostatPlanarField_def, chemostatField_def]; ring

private lemma planarProj_chemostatField (s d : ℝ) (f₁ f₂ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    planarProjCLM (chemostatField (ChemostatParams.noMortality s d) f₁ f₂
        (chemostatVec (s - q.1 - q.2) q.1 q.2)) =
      chemostatPlanarField s d f₁ f₂ q := by
  ext <;> simp [planarProjCLM, chemostatPlanarField_def, chemostatField_def]

private lemma hasDerivWithinAt_planar_lift {s d : ℝ} {f₁ f₂ : ℝ × ℝ → ℝ} {p : ℝ → ℝ × ℝ}
    {t : ℝ} (hp : HasDerivWithinAt p (chemostatPlanarField s d f₁ f₂ (p t)) (Ici 0) t) :
    HasDerivWithinAt (fun τ ↦ chemostatVec (s - (p τ).1 - (p τ).2) (p τ).1 (p τ).2)
      (chemostatField (ChemostatParams.noMortality s d) f₁ f₂
        (chemostatVec (s - (p t).1 - (p t).2) (p t).1 (p t).2)) (Ici 0) t := by
  have hfd := (planarLiftCLM.hasFDerivAt.comp_hasDerivWithinAt t hp).const_add
    (chemostatVec s 0 0)
  have hfun : (fun τ ↦ chemostatVec s 0 0 + (planarLiftCLM ∘ p) τ) =
      fun τ ↦ chemostatVec (s - (p τ).1 - (p τ).2) (p τ).1 (p τ).2 :=
    funext fun τ ↦ (planarLift_eq_add s (p τ)).symm
  rwa [hfun, planarLift_chemostatPlanarField] at hfd

/-- **Planar reduction equivalence**: when `0 < D`, a curve `p : ℝ → ℝ × ℝ` solves the reduced
planar ODE in `chemostatSimplexM` if and only if its lift `t ↦ (S_in - x₁(t) - x₂(t), x₁(t), x₂(t))`
solves the 3D mortality-free chemostat ODE in `ODE.nonnegOrthant (Fin 3)`. -/
theorem isGlobalForwardODESol_planar_lift_iff {s d : ℝ} (hd : 0 < d) {f₁ f₂ : ℝ × ℝ → ℝ}
    {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ} :
    IsGlobalForwardODESol (chemostatPlanarField s d f₁ f₂)
        (chemostatSimplexM (ChemostatParams.noMortality s d)) p₀ p ↔
      IsGlobalForwardODESol (chemostatField (ChemostatParams.noMortality s d) f₁ f₂)
        (nonnegOrthant (Fin 3)) (chemostatVec (s - p₀.1 - p₀.2) p₀.1 p₀.2)
        (fun t ↦ chemostatVec (s - (p t).1 - (p t).2) (p t).1 (p t).2) := by
  rw [isGlobalForwardODESol_iff, isGlobalForwardODESol_iff]
  refine ⟨fun ⟨hp0, hmem, hderiv⟩ ↦ ⟨by rw [hp0],
      fun t ht ↦ (planarLift_mem_nonnegOrthant_iff hd (p t)).mpr (hmem t ht),
      fun t ht ↦ hasDerivWithinAt_planar_lift (hderiv t ht)⟩,
    fun ⟨hu0, hmem, hderiv⟩ ↦ ⟨?_,
      fun t ht ↦ (planarLift_mem_nonnegOrthant_iff hd (p t)).mp (hmem t ht), fun t ht ↦ ?_⟩⟩
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hu0
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hu0
    exact Prod.ext (by simpa using h1) (by simpa using h2)
  · have hfd := planarProjCLM.hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)
    have hfun : (planarProjCLM ∘ fun τ ↦
        chemostatVec (s - (p τ).1 - (p τ).2) (p τ).1 (p τ).2) = p :=
      funext fun τ ↦ Prod.ext rfl rfl
    rwa [hfun, planarProj_chemostatField] at hfd

/-- **Existence of global forward planar solutions**: for `0 < S_in`, `0 < D`, and
`IsObligateMutualismGrowth` for `f₁, f₂`, every initial state `p₀ ∈ chemostatSimplexM` admits a
global forward ODE solution of `chemostatPlanarField s d f₁ f₂` inside `chemostatSimplexM`. -/
theorem exists_isGlobalForwardODESol_chemostatPlanarField {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ chemostatSimplexM (ChemostatParams.noMortality s d)) :
    ∃ p : ℝ → ℝ × ℝ,
      IsGlobalForwardODESol (chemostatPlanarField s d f₁ f₂)
        (chemostatSimplexM (ChemostatParams.noMortality s d)) p₀ p := by
  let u₀ := chemostatVec (s - p₀.1 - p₀.2) p₀.1 p₀.2
  have hu₀ : u₀ ∈ nonnegOrthant (Fin 3) := (planarLift_mem_nonnegOrthant_iff hd p₀).mpr hp₀
  obtain ⟨u, hu⟩ :=
    exists_isGlobalForwardODESol_chemostatField (noMortality_hasPosRates_of_pos hs hd) hf₁ hf₂ hu₀
  let p : ℝ → ℝ × ℝ := fun t ↦ (u t 1, u t 2)
  have heq : EqOn (fun t ↦ chemostatVec (s - (p t).1 - (p t).2) (p t).1 (p t).2) u (Ici 0) := by
    intro t ht
    have htm := totalMass_sub_eq_exp_of_noMortality s d hu ht
    have hm₀ : totalMass u₀ = s := by simp only [u₀, totalMass_chemostatVec]; ring
    rw [hm₀, sub_self, zero_mul, add_zero, totalMass_def] at htm
    have h0 : s - (p t).1 - (p t).2 = u t 0 := by dsimp [p]; linarith
    dsimp only; rw [h0]; exact chemostatVec_eta (u t)
  exact ⟨p, (isGlobalForwardODESol_planar_lift_iff hd).mpr (hu.congr heq)⟩

/-- **Uniqueness of global forward planar solutions** starting in `chemostatSimplexM`. -/
theorem eqOn_Ici_of_isGlobalForwardODESol_chemostatPlanarField {s d : ℝ} (hs : 0 < s)
    (hd : 0 < d) {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁)
    (hf₂ : IsObligateMutualismGrowth f₂) {Ω₁ Ω₂ : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ chemostatSimplexM (ChemostatParams.noMortality s d)) {p₁ p₂ : ℝ → ℝ × ℝ}
    (hp₁ : IsGlobalForwardODESol (chemostatPlanarField s d f₁ f₂) Ω₁ p₀ p₁)
    (hp₂ : IsGlobalForwardODESol (chemostatPlanarField s d f₁ f₂) Ω₂ p₀ p₂) :
    EqOn p₁ p₂ (Ici 0) := by
  let lift : (ℝ → ℝ × ℝ) → (ℝ → EuclideanSpace ℝ (Fin 3)) :=
    fun p t ↦ chemostatVec (s - (p t).1 - (p t).2) (p t).1 (p t).2
  have hsol : ∀ {Ω : Set (ℝ × ℝ)} {p : ℝ → ℝ × ℝ},
      IsGlobalForwardODESol (chemostatPlanarField s d f₁ f₂) Ω p₀ p →
      IsGlobalForwardODESol (chemostatField (ChemostatParams.noMortality s d) f₁ f₂) univ
        (chemostatVec (s - p₀.1 - p₀.2) p₀.1 p₀.2) (lift p) := fun {Ω p} hp ↦
    ⟨by simp [lift, hp.apply_zero], fun _ _ ↦ mem_univ _,
      fun t ht ↦ hasDerivWithinAt_planar_lift (hp.hasDerivWithinAt ht)⟩
  have heq := eqOn_Ici_of_isGlobalForwardODESol_chemostatField
    (noMortality_hasPosRates_of_pos hs hd) hf₁ hf₂
    ((planarLift_mem_nonnegOrthant_iff hd p₀).mpr hp₀) (hsol hp₁) (hsol hp₂)
  intro t ht
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) (heq ht)
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) (heq ht)
  exact Prod.ext (by simpa [lift] using h1) (by simpa [lift] using h2)

/-- **Positive invariance of `chemostatSimplexM`**: every global forward trajectory of
`chemostatPlanarField` starting in `chemostatSimplexM` remains in `chemostatSimplexM` for
`t ≥ 0`. -/
theorem isPositivelyInvariant_chemostatSimplexM {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁)
    (hf₂ : IsObligateMutualismGrowth f₂) :
    IsPositivelyInvariant (chemostatPlanarField s d f₁ f₂)
      (chemostatSimplexM (ChemostatParams.noMortality s d)) := by
  rw [isPositivelyInvariant_iff]
  intro p hp hp₀ t ht
  obtain ⟨q, hq⟩ := exists_isGlobalForwardODESol_chemostatPlanarField hs hd hf₁ hf₂ hp₀
  have heq := eqOn_Ici_of_isGlobalForwardODESol_chemostatPlanarField hs hd hf₁ hf₂ hp₀ hp hq ht
  exact heq ▸ hq.mem_domain ht

/-! ### 2. Planar Active Regions, Disjointness, and Southeast Separation -/

/-- First-species active growth region `{p ∈ M | D ≤ f₁(S_in - x₁ - x₂, x₂)}` on the planar
simplex `M = chemostatSimplexM (ChemostatParams.noMortality s d)`. -/
noncomputable def planarActiveOne (s d : ℝ) (f₁ : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p ∈ chemostatSimplexM (ChemostatParams.noMortality s d) | d ≤ f₁ (s - p.1 - p.2, p.2)}

theorem planarActiveOne_def (s d : ℝ) (f₁ : ℝ × ℝ → ℝ) :
    planarActiveOne s d f₁ =
      {p ∈ chemostatSimplexM (ChemostatParams.noMortality s d) |
        d ≤ f₁ (s - p.1 - p.2, p.2)} := by rfl

@[grind =]
theorem mem_planarActiveOne_iff {s d : ℝ} {f₁ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ planarActiveOne s d f₁ ↔
      p ∈ chemostatSimplexM (ChemostatParams.noMortality s d) ∧
        d ≤ f₁ (s - p.1 - p.2, p.2) := by rfl

/-- Second-species active growth region `{p ∈ M | D ≤ f₂(S_in - x₁ - x₂, x₁)}` on the planar
simplex `M = chemostatSimplexM (ChemostatParams.noMortality s d)`. -/
noncomputable def planarActiveTwo (s d : ℝ) (f₂ : ℝ × ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p ∈ chemostatSimplexM (ChemostatParams.noMortality s d) | d ≤ f₂ (s - p.1 - p.2, p.1)}

theorem planarActiveTwo_def (s d : ℝ) (f₂ : ℝ × ℝ → ℝ) :
    planarActiveTwo s d f₂ =
      {p ∈ chemostatSimplexM (ChemostatParams.noMortality s d) |
        d ≤ f₂ (s - p.1 - p.2, p.1)} := by rfl

@[grind =]
theorem mem_planarActiveTwo_iff {s d : ℝ} {f₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ planarActiveTwo s d f₂ ↔
      p ∈ chemostatSimplexM (ChemostatParams.noMortality s d) ∧
        d ≤ f₂ (s - p.1 - p.2, p.1) := by rfl

theorem isClosed_chemostatSimplexM_noMortality {s d : ℝ} (hd : 0 < d) :
    IsClosed (chemostatSimplexM (ChemostatParams.noMortality s d)) := by
  have heq : chemostatSimplexM (ChemostatParams.noMortality s d) =
      {p : ℝ × ℝ | 0 ≤ p.1} ∩ ({p : ℝ × ℝ | 0 ≤ p.2} ∩ {p : ℝ × ℝ | p.1 + p.2 ≤ s}) := by
    ext p; rw [mem_chemostatSimplexM_noMortality_iff hd]; rfl
  rw [heq]
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

/-- Compactness of `chemostatSimplexM (ChemostatParams.noMortality s d)` when `0 < d`. -/
theorem isCompact_chemostatSimplexM_noMortality {s d : ℝ} (hd : 0 < d) :
    IsCompact (chemostatSimplexM (ChemostatParams.noMortality s d)) := by
  have hsub : chemostatSimplexM (ChemostatParams.noMortality s d) ⊆ Icc 0 s ×ˢ Icc 0 s := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := (mem_chemostatSimplexM_noMortality_iff hd).mp hp
    exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_chemostatSimplexM_noMortality hd) hsub

/-- Compactness of `planarActiveOne s d f₁` under `0 < d` and `IsObligateMutualismGrowth f₁`. -/
theorem isCompact_planarActiveOne {s d : ℝ} (hd : 0 < d) {f₁ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) : IsCompact (planarActiveOne s d f₁) := by
  let M := chemostatSimplexM (ChemostatParams.noMortality s d)
  let g : ℝ × ℝ → ℝ := fun p ↦ f₁ (s - p.1 - p.2, p.2)
  have hg_cont : ContinuousOn g M :=
    hf₁.continuousOn.comp (by fun_prop) fun p hp ↦ by
      obtain ⟨_, hp2, hsum⟩ := (mem_chemostatSimplexM_noMortality_iff hd).mp hp
      exact ⟨mem_Ici.mpr (by linarith), hp2⟩
  have heq : planarActiveOne s d f₁ = M ∩ g ⁻¹' Ici d := by
    ext p; rw [mem_planarActiveOne_iff]; rfl
  rw [heq]
  exact (isCompact_chemostatSimplexM_noMortality hd).of_isClosed_subset
    (hg_cont.preimage_isClosed_of_isClosed (isClosed_chemostatSimplexM_noMortality hd)
      isClosed_Ici) inter_subset_left

/-- Compactness of `planarActiveTwo s d f₂` under `0 < d` and `IsObligateMutualismGrowth f₂`. -/
theorem isCompact_planarActiveTwo {s d : ℝ} (hd : 0 < d) {f₂ : ℝ × ℝ → ℝ}
    (hf₂ : IsObligateMutualismGrowth f₂) : IsCompact (planarActiveTwo s d f₂) := by
  let M := chemostatSimplexM (ChemostatParams.noMortality s d)
  let g : ℝ × ℝ → ℝ := fun p ↦ f₂ (s - p.1 - p.2, p.1)
  have hg_cont : ContinuousOn g M :=
    hf₂.continuousOn.comp (by fun_prop) fun p hp ↦ by
      obtain ⟨hp1, _, hsum⟩ := (mem_chemostatSimplexM_noMortality_iff hd).mp hp
      exact ⟨mem_Ici.mpr (by linarith), hp1⟩
  have heq : planarActiveTwo s d f₂ = M ∩ g ⁻¹' Ici d := by
    ext p; rw [mem_planarActiveTwo_iff]; rfl
  rw [heq]
  exact (isCompact_chemostatSimplexM_noMortality hd).of_isClosed_subset
    (hg_cont.preimage_isClosed_of_isClosed (isClosed_chemostatSimplexM_noMortality hd)
      isClosed_Ici) inter_subset_left

private lemma isPositiveEquilibrium_swap {s d : ℝ} {f₁ f₂ : ℝ × ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 3)}
    (hu : IsPositiveEquilibrium (ChemostatParams.noMortality s d) f₂ f₁ u) :
    IsPositiveEquilibrium (ChemostatParams.noMortality s d) f₁ f₂
      (chemostatVec (u 0) (u 2) (u 1)) := by
  rw [isPositiveEquilibrium_iff, chemostatField_eq_zero_iff] at hu ⊢
  obtain ⟨hu0, hu1, hu2, hc0, hc1, hc2⟩ := hu
  simp only [chemostatVec_apply_zero, chemostatVec_apply_one, chemostatVec_apply_two,
    ChemostatParams.noMortality_dilutionRate, ChemostatParams.noMortality_feedConc,
    ChemostatParams.noMortality_removalRateOne,
    ChemostatParams.noMortality_removalRateTwo] at hc0 hc1 hc2 ⊢
  exact ⟨hu0, hu2, hu1, by linarith, hc2, hc1⟩

private lemma exists_posEq_of_eq_of_lt {s d : ℝ} (hs : 0 < s) (hd : 0 < d) {g₁ g₂ : ℝ × ℝ → ℝ}
    (hg₁ : IsObligateMutualismGrowth g₁) (hg₂ : IsObligateMutualismGrowth g₂) {y₁ y₂ : ℝ}
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hys : 0 < s - y₁ - y₂) (heq : g₁ (s - y₁ - y₂, y₂) = d)
    (hlt : d < g₂ (s - y₁ - y₂, y₁)) :
    ∃ u, IsPositiveEquilibrium (ChemostatParams.noMortality s d) g₁ g₂ u := by
  let P := ChemostatParams.noMortality s d
  have hP := noMortality_hasPosRates_of_pos hs hd
  let φ₁ := boundaryGrowthProfile s d d g₁
  have hφ₁_eq (y : ℝ) : φ₁ y = g₁ (s - y, y) := boundaryGrowthProfile_noMortality hd g₁ y
  have hy₂_lt_s : y₂ < s := by linarith
  have hφ₁_y₂ : d < φ₁ y₂ := by
    rw [hφ₁_eq, ← heq]
    exact hg₁.strictMonoOn_fst hy₂ (mem_Ici.mpr hys.le) (mem_Ici.mpr (by linarith)) (by linarith)
  have hφ₁_cont : ContinuousOn φ₁ (Icc 0 y₂) :=
    (continuousOn_boundaryGrowthProfile s hg₁ hd hd).mono
      (by rw [mul_div_cancel_left₀ s hd.ne']; exact Icc_subset_Icc_right hy₂_lt_s.le)
  let S : Set ℝ := {y ∈ Icc 0 y₂ | φ₁ y ≤ d}
  have hS_closed : IsClosed S := hφ₁_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have h0S : 0 ∈ S := ⟨⟨le_rfl, hy₂.le⟩, by
    change boundaryGrowthProfile s d d g₁ 0 ≤ d
    rw [boundaryGrowthProfile_zero d d hg₁ hs.le]; exact hd.le⟩
  let a := sSup S
  have ha_mem : a ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ ⟨y₂, fun _ hy ↦ hy.1.2⟩
  have ha_pos : 0 < a := by
    have hφ0 : φ₁ 0 < d := by
      change boundaryGrowthProfile s d d g₁ 0 < d
      rw [boundaryGrowthProfile_zero d d hg₁ hs.le]; exact hd
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhdsWithin_iff.mp ((hφ₁_cont 0 ⟨le_rfl, hy₂.le⟩) (Iio_mem_nhds hφ0))
    let y₀ := min (y₂ / 2) (δ / 2)
    have hy₀_pos : 0 < y₀ := lt_min (half_pos hy₂) (half_pos hδ)
    have hy₀_Icc : y₀ ∈ Icc 0 y₂ := ⟨hy₀_pos.le, (min_le_left _ _).trans (by linarith)⟩
    have hdist : dist y₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy₀_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    exact hy₀_pos.trans_le
      (le_csSup ⟨y₂, fun _ hy ↦ hy.1.2⟩ ⟨hy₀_Icc, (hball ⟨hdist, hy₀_Icc⟩).le⟩)
  have ha_lt : a < y₂ := ha_mem.1.2.lt_of_ne fun h ↦ by linarith [h ▸ ha_mem.2]
  have hφ₁_gt : ∀ y ∈ Ioc a y₂, d < φ₁ y := fun y hy ↦ by
    by_contra! hle
    exact not_le_of_gt hy.1
      (le_csSup ⟨y₂, fun _ hr ↦ hr.1.2⟩ ⟨⟨ha_mem.1.1.trans hy.1.le, hy.2⟩, hle⟩)
  have hφ₁_a : φ₁ a = d := by
    refine le_antisymm ha_mem.2 (le_of_not_gt fun hlt_a ↦ ?_)
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhdsWithin_iff.mp ((hφ₁_cont a ha_mem.1) (Iio_mem_nhds hlt_a))
    let y₀ := min y₂ (a + δ / 2)
    have hy₀_Ioc : y₀ ∈ Ioc a y₂ := ⟨lt_min ha_lt (by linarith), min_le_left _ _⟩
    have hy₀_Icc : y₀ ∈ Icc 0 y₂ := ⟨ha_mem.1.1.trans hy₀_Ioc.1.le, hy₀_Ioc.2⟩
    have hdist : dist y₀ a < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy₀_Ioc.1)]
      linarith [min_le_right y₂ (a + δ / 2)]
    exact not_le_of_gt (hφ₁_gt y₀ hy₀_Ioc) (hball ⟨hdist, hy₀_Icc⟩).le
  let F₁ : ℝ → ℝ := isoclineFnOne P g₁
  have hF₁_props : ∀ y ∈ Ioc a y₂, 0 < F₁ y ∧ F₁ y < s - y ∧ g₁ (s - F₁ y - y, y) = d ∧
      ContDiffAt ℝ 1 F₁ y := fun y hy ↦ by
    have hy_Ioo : y ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo) := by
      simp only [P, ChemostatParams.noMortality_dilutionRate,
        ChemostatParams.noMortality_feedConc, ChemostatParams.noMortality_removalRateTwo,
        mul_div_cancel_left₀ s hd.ne']
      exact ⟨ha_pos.trans hy.1, hy.2.trans_lt hy₂_lt_s⟩
    have hbd : P.removalRateOne < boundaryGrowthProfile P.feedConc P.dilutionRate
        P.removalRateTwo g₁ y := by
      change d < boundaryGrowthProfile s d d g₁ y
      exact hφ₁_gt y hy
    obtain ⟨hpos, hint, hcd, _⟩ := hasDerivAt_isoclineFnOne hP hg₁ hy_Ioo hbd
    rw [mem_interior_chemostatSimplexM_noMortality_iff hs hd] at hint
    obtain ⟨⟨_, hspec⟩, _⟩ := isoclineFnOne_spec hP hg₁ hy_Ioo hbd.le
    rw [equilibriumSubstrate_noMortality hd] at hspec
    exact ⟨hpos, by linarith [hint.2.2], by simpa [P] using hspec, hcd⟩
  have hF₁_y₂ : F₁ y₂ = y₁ := by
    have hy₂_Ioo : y₂ ∈ Ioo 0 (P.dilutionRate * P.feedConc / P.removalRateTwo) := by
      simp only [P, ChemostatParams.noMortality_dilutionRate,
        ChemostatParams.noMortality_feedConc, ChemostatParams.noMortality_removalRateTwo,
        mul_div_cancel_left₀ s hd.ne']
      exact ⟨hy₂, hy₂_lt_s⟩
    have hbd : P.removalRateOne ≤ boundaryGrowthProfile P.feedConc P.dilutionRate
        P.removalRateTwo g₁ y₂ := by
      change d ≤ boundaryGrowthProfile s d d g₁ y₂
      exact hφ₁_y₂.le
    have hy₁_Ico : y₁ ∈ Ico 0 ((P.dilutionRate * P.feedConc -
        P.removalRateTwo * y₂) / P.removalRateOne) := by
      simp only [P, ChemostatParams.noMortality_dilutionRate,
        ChemostatParams.noMortality_feedConc, ChemostatParams.noMortality_removalRateOne,
        ChemostatParams.noMortality_removalRateTwo]
      refine ⟨hy₁.le, (lt_div_iff₀ hd).mpr ?_⟩
      nlinarith
    have heq' : g₁ (equilibriumSubstrate P y₁ y₂, y₂) = P.removalRateOne := by
      rw [equilibriumSubstrate_noMortality hd]; exact heq
    exact ((isoclineFnOne_spec hP hg₁ hy₂_Ioo hbd).2 y₁ hy₁_Ico heq').symm
  have hF₁_lim : Tendsto F₁ (𝓝[>] a) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let δ₀ := min ε ((s - a) / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min hε (half_pos (by linarith))
    have hs_pos : 0 < s - δ₀ - a := by linarith [min_le_right ε ((s - a) / 2)]
    have hlt_d : g₁ (s - δ₀ - a, a) < d := by
      rw [← hφ₁_a, hφ₁_eq]
      exact hg₁.strictMonoOn_fst ha_pos (mem_Ici.mpr hs_pos.le) (mem_Ici.mpr (by linarith))
        (by linarith)
    let ψ : ℝ → ℝ := fun y ↦ g₁ (s - δ₀ - y, y)
    have hψ_cont : ContinuousAt ψ a :=
      ContinuousAt.comp (g := g₁) (f := fun y ↦ (s - δ₀ - y, y))
        (hg₁.contDiffAt hs_pos.le ha_pos.le).continuousAt (by fun_prop)
    obtain ⟨η, hη_pos, hη_ball⟩ := Metric.mem_nhds_iff.mp (hψ_cont (Iio_mem_nhds hlt_d))
    refine ⟨min (y₂ - a) (min η ((s - δ₀ - a) / 2)), lt_min (sub_pos.mpr ha_lt)
      (lt_min hη_pos (half_pos hs_pos)), fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rw [sub_zero]
    have hy_gt : a < y := hy
    rw [abs_of_pos (sub_pos.mpr hy_gt)] at hdist
    have hy_Ioc : y ∈ Ioc a y₂ :=
      ⟨hy_gt, by linarith [min_le_left (y₂ - a) (min η ((s - δ₀ - a) / 2))]⟩
    have hy_η : dist y a < η := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy_gt)]
      exact hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hsy_pos : 0 < s - δ₀ - y := by
      linarith [hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))]
    have hψ_lt : g₁ (s - δ₀ - y, y) < d := hη_ball hy_η
    obtain ⟨hF_pos, hF_lt, hF_eq, _⟩ := hF₁_props y hy_Ioc
    have hF_lt_δ₀ : F₁ y < δ₀ := by
      by_contra! hge
      have hle_val := hg₁.monotoneOn_fst (ha_pos.trans hy_gt).le
        (mem_Ici.mpr (by linarith : 0 ≤ s - F₁ y - y)) (mem_Ici.mpr hsy_pos.le) (by linarith)
      dsimp only at hle_val; linarith
    rw [abs_of_pos hF_pos]
    exact hF_lt_δ₀.trans_le (min_le_left _ _)
  let H : ℝ → ℝ := fun y ↦ if y = a then 0 else F₁ y
  have hH_cont : ContinuousOn H (Icc a y₂) := fun y hy ↦ by
    rcases hy.1.eq_or_lt with rfl | hy_gt
    · rw [ContinuousWithinAt, show H a = 0 by simp [H], Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hF₁_lim ε hε
      refine ⟨δ, hδ, fun z hz hdz ↦ ?_⟩
      rcases hz.1.eq_or_lt with rfl | hz_gt
      · simpa [H] using hε
      · simpa [H, hz_gt.ne'] using hδ_lt hz_gt hdz
    · have hcd := (hF₁_props y ⟨hy_gt, hy.2⟩).2.2.2
      have hev : H =ᶠ[𝓝 y] F₁ :=
        Filter.mem_of_superset (Ioi_mem_nhds hy_gt) fun z (hz : a < z) ↦ by simp [H, hz.ne']
      exact (hcd.continuousAt.congr_of_eventuallyEq hev).continuousWithinAt
  let g : ℝ → ℝ := fun y ↦ g₂ (s - H y - y, H y) - d
  have hg_cont : ContinuousOn g (Icc a y₂) := by
    have hmap : MapsTo (fun y ↦ (s - H y - y, H y)) (Icc a y₂) (Ici 0 ×ˢ Ici 0) := fun y hy ↦ by
      rcases hy.1.eq_or_lt with rfl | hy_gt
      · exact ⟨mem_Ici.mpr (by simp [H]; linarith [hy₂_lt_s]),
          mem_Ici.mpr (by simp [H])⟩
      · obtain ⟨hF_pos, hF_lt, _, _⟩ := hF₁_props y ⟨hy_gt, hy.2⟩
        simp only [H, hy_gt.ne', ↓reduceIte, mem_prod, mem_Ici]
        exact ⟨by linarith, hF_pos.le⟩
    exact (hg₂.continuousOn.comp ((continuousOn_const.sub hH_cont).sub continuousOn_id |>.prodMk
      hH_cont) hmap).sub continuousOn_const
  have hg_a : g a = -d := by
    simp only [g, H, ↓reduceIte, sub_zero]
    rw [hg₂.zero_right (by linarith), zero_sub]
  have hg_y₂ : 0 < g y₂ := by simp only [g, H, ha_lt.ne', ↓reduceIte, hF₁_y₂]; linarith
  obtain ⟨yStar, hyStar_mem, hyStar_eq⟩ :=
    intermediate_value_Icc ha_lt.le hg_cont ⟨by linarith, hg_y₂.le⟩
  have hyStar_gt : a < yStar := hyStar_mem.1.lt_of_ne' fun h ↦ by linarith [h ▸ hyStar_eq, hg_a]
  obtain ⟨hx₁_pos, hx₁_lt, hf₁_eq, _⟩ := hF₁_props yStar ⟨hyStar_gt, hyStar_mem.2⟩
  have hf₂_eq : g₂ (s - F₁ yStar - yStar, F₁ yStar) = d := by
    simp only [g, H, hyStar_gt.ne', ↓reduceIte] at hyStar_eq; linarith
  refine ⟨chemostatVec (s - F₁ yStar - yStar) (F₁ yStar) yStar, ?_⟩
  rw [← equilibriumSubstrate_noMortality hd (F₁ yStar) yStar,
    isPositiveEquilibrium_chemostatVec_iff hP,
    mem_interior_chemostatSimplexM_noMortality_iff hs hd, equilibriumSubstrate_noMortality hd]
  exact ⟨⟨hx₁_pos, ha_pos.trans hyStar_gt, by linarith⟩, hf₁_eq, hf₂_eq⟩

/-- **Disjointness of planar active regions**: under `0 < S_in`, `0 < D`, and
`IsObligateMutualismGrowth` for `f₁, f₂`, if no positive coexistence equilibrium exists then
`planarActiveOne s d f₁ ∩ planarActiveTwo s d f₂ = ∅` (without `HasAtMostTwoBoundaryRoots`). -/
theorem planarActiveOne_inter_planarActiveTwo_eq_empty {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    (hno : ¬ ∃ u, IsPositiveEquilibrium (ChemostatParams.noMortality s d) f₁ f₂ u) :
    planarActiveOne s d f₁ ∩ planarActiveTwo s d f₂ = ∅ := by
  by_contra hne
  let X := planarActiveOne s d f₁ ∩ planarActiveTwo s d f₂
  have hX_ne : X.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  have hX_comp : IsCompact X :=
    (isCompact_planarActiveOne hd hf₁).inter_right (isCompact_planarActiveTwo hd hf₂).isClosed
  obtain ⟨⟨x₁, x₂⟩, hx_mem, hx_max⟩ := hX_comp.exists_isMaxOn hX_ne continuous_fst.continuousOn
  obtain ⟨⟨hx_M, hf₁_ge⟩, ⟨_, hf₂_ge⟩⟩ := hx_mem
  obtain ⟨hx₁_nn, hx₂_nn, hsum_le⟩ := (mem_chemostatSimplexM_noMortality_iff hd).mp hx_M
  let sStar := s - x₁ - x₂
  have hs_nn : 0 ≤ sStar := by dsimp [sStar]; linarith
  have hs_pos : 0 < sStar := hs_nn.lt_of_ne' fun h0 ↦ by
    have hf0 : f₁ (sStar, x₂) = 0 := h0.symm ▸ hf₁.zero_left hx₂_nn
    linarith
  have hx₂_pos : 0 < x₂ := hx₂_nn.lt_of_ne' fun h0 ↦ by
    have hf0 : f₁ (sStar, x₂) = 0 := h0.symm ▸ hf₁.zero_right hs_nn
    linarith
  have hx₁_pos : 0 < x₁ := hx₁_nn.lt_of_ne' fun h0 ↦ by
    have hf0 : f₂ (sStar, x₁) = 0 := h0.symm ▸ hf₂.zero_right hs_nn
    linarith
  have hP := noMortality_hasPosRates_of_pos hs hd
  rcases hf₁_ge.eq_or_lt with hf₁_eq | hf₁_gt <;> rcases hf₂_ge.eq_or_lt with hf₂_eq | hf₂_gt
  · refine hno ⟨chemostatVec sStar x₁ x₂, ?_⟩
    rw [show sStar = equilibriumSubstrate (ChemostatParams.noMortality s d) x₁ x₂ from
        (equilibriumSubstrate_noMortality hd x₁ x₂).symm,
      isPositiveEquilibrium_chemostatVec_iff hP,
      mem_interior_chemostatSimplexM_noMortality_iff hs hd, equilibriumSubstrate_noMortality hd]
    exact ⟨⟨hx₁_pos, hx₂_pos, by dsimp [sStar] at hs_pos; linarith⟩, hf₁_eq.symm, hf₂_eq.symm⟩
  · exact hno (exists_posEq_of_eq_of_lt hs hd hf₁ hf₂ hx₁_pos hx₂_pos hs_pos hf₁_eq.symm hf₂_gt)
  · obtain ⟨u, hu⟩ := exists_posEq_of_eq_of_lt hs hd hf₂ hf₁ hx₂_pos hx₁_pos
      (by dsimp [sStar] at hs_pos; linarith) (by simpa [sStar, sub_right_comm] using hf₂_eq.symm)
      (by simpa [sStar, sub_right_comm] using hf₁_gt)
    exact hno ⟨_, isPositiveEquilibrium_swap hu⟩
  · have hcont₁ : ContinuousAt (fun t ↦ f₁ (s - (x₁ + t) - x₂, x₂)) 0 :=
      ContinuousAt.comp (g := f₁) (f := fun t ↦ (s - (x₁ + t) - x₂, x₂))
        (by simpa [sStar] using (hf₁.contDiffAt hs_nn hx₂_nn).continuousAt) (by fun_prop)
    have hcont₂ : ContinuousAt (fun t ↦ f₂ (s - (x₁ + t) - x₂, x₁ + t)) 0 :=
      ContinuousAt.comp (g := f₂) (f := fun t ↦ (s - (x₁ + t) - x₂, x₁ + t))
        (by simpa [sStar] using (hf₂.contDiffAt hs_nn hx₁_nn).continuousAt) (by fun_prop)
    obtain ⟨δ₁, hδ₁, hb₁⟩ :=
      Metric.mem_nhds_iff.mp (hcont₁ (Ioi_mem_nhds (by simpa using hf₁_gt)))
    obtain ⟨δ₂, hδ₂, hb₂⟩ :=
      Metric.mem_nhds_iff.mp (hcont₂ (Ioi_mem_nhds (by simpa using hf₂_gt)))
    let ε := min (sStar / 2) (min (δ₁ / 2) (δ₂ / 2))
    have hε_pos : 0 < ε := lt_min (half_pos hs_pos) (lt_min (half_pos hδ₁) (half_pos hδ₂))
    have hsε : x₁ + ε + x₂ ≤ s := by
      dsimp [sStar] at hs_pos; linarith [min_le_left (sStar / 2) (min (δ₁ / 2) (δ₂ / 2))]
    have hball1 : ε ∈ ball (0 : ℝ) δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁))
    have hball2 : ε ∈ ball (0 : ℝ) δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₂))
    have hMε : (x₁ + ε, x₂) ∈ chemostatSimplexM (ChemostatParams.noMortality s d) :=
      (mem_chemostatSimplexM_noMortality_iff hd).mpr ⟨by linarith, hx₂_nn, hsε⟩
    have hle := hx_max ⟨⟨hMε, (hb₁ hball1).le⟩, ⟨hMε, (hb₂ hball2).le⟩⟩
    dsimp at hle; linarith

/-- **Southeast separation**: whenever `planarActiveOne s d f₁ ∩ planarActiveTwo s d f₂ = ∅`,
no `p ∈ planarActiveOne` and `q ∈ planarActiveTwo` can satisfy `q.1 ≤ p.1` and `p.2 ≤ q.2`. -/
theorem not_mem_planarActive_southeast {s d : ℝ} (hs : 0 < s) (hd : 0 < d) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    (hno : ¬ ∃ u, IsPositiveEquilibrium (ChemostatParams.noMortality s d) f₁ f₂ u)
    {p q : ℝ × ℝ} (hp : p ∈ planarActiveOne s d f₁) (hq : q ∈ planarActiveTwo s d f₂) :
    ¬ (q.1 ≤ p.1 ∧ p.2 ≤ q.2) := by
  rintro ⟨hq₁_le, hp₂_le⟩
  obtain ⟨hpM, hp_ge⟩ := hp
  obtain ⟨hqM, hq_ge⟩ := hq
  obtain ⟨hp1, hp2, hpsum⟩ := (mem_chemostatSimplexM_noMortality_iff hd).mp hpM
  obtain ⟨hq1, hq2, hqsum⟩ := (mem_chemostatSimplexM_noMortality_iff hd).mp hqM
  have hrM : (q.1, p.2) ∈ chemostatSimplexM (ChemostatParams.noMortality s d) :=
    (mem_chemostatSimplexM_noMortality_iff hd).mpr ⟨hq1, hp2, by linarith⟩
  have hr1 : (q.1, p.2) ∈ planarActiveOne s d f₁ :=
    ⟨hrM, hp_ge.trans (hf₁.monotoneOn_fst hp2 (mem_Ici.mpr (by linarith))
      (mem_Ici.mpr (by linarith)) (by linarith))⟩
  have hr2 : (q.1, p.2) ∈ planarActiveTwo s d f₂ :=
    ⟨hrM, hq_ge.trans (hf₂.monotoneOn_fst hq1 (mem_Ici.mpr (by linarith))
      (mem_Ici.mpr (by linarith)) (by linarith))⟩
  have hmem : (q.1, p.2) ∈ planarActiveOne s d f₁ ∩ planarActiveTwo s d f₂ := ⟨hr1, hr2⟩
  rw [planarActiveOne_inter_planarActiveTwo_eq_empty hs hd hf₁ hf₂ hno] at hmem
  exact hmem

/-! ### 3. Planar Visit-Monotonicity and 2D Global Attractivity -/

private lemma planarField_fst_nonpos_of_not_mem {s d : ℝ} (hd : 0 < d) {f₁ f₂ : ℝ × ℝ → ℝ}
    {q : ℝ × ℝ} (hqM : q ∈ chemostatSimplexM (ChemostatParams.noMortality s d))
    (hq_not : q ∉ planarActiveOne s d f₁) :
    (chemostatPlanarField s d f₁ f₂ q).1 ≤ 0 := by
  rw [chemostatPlanarField_fst]
  obtain ⟨hq1, _, _⟩ := (mem_chemostatSimplexM_noMortality_iff hd).mp hqM
  have hlt : f₁ (s - q.1 - q.2, q.2) < d := by
    by_contra! hge; exact hq_not ⟨hqM, hge⟩
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) hq1

private lemma planarField_snd_nonpos_of_not_mem {s d : ℝ} (hd : 0 < d) {f₁ f₂ : ℝ × ℝ → ℝ}
    {q : ℝ × ℝ} (hqM : q ∈ chemostatSimplexM (ChemostatParams.noMortality s d))
    (hq_not : q ∉ planarActiveTwo s d f₂) :
    (chemostatPlanarField s d f₁ f₂ q).2 ≤ 0 := by
  rw [chemostatPlanarField_snd]
  obtain ⟨_, hq2, _⟩ := (mem_chemostatSimplexM_noMortality_iff hd).mp hqM
  have hlt : f₂ (s - q.1 - q.2, q.1) < d := by
    by_contra! hge; exact hq_not ⟨hqM, hge⟩
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) hq2

private lemma planar_fst_antitoneOn_Icc {s d : ℝ} (hd : 0 < d) {f₁ f₂ : ℝ × ℝ → ℝ}
    {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : IsGlobalForwardODESol (chemostatPlanarField s d f₁ f₂)
      (chemostatSimplexM (ChemostatParams.noMortality s d)) p₀ p)
    {a b : ℝ} (ha : 0 ≤ a) (hdisj : ∀ t ∈ Ioo a b, p t ∉ planarActiveOne s d f₁) :
    AntitoneOn (fun t ↦ (p t).1) (Icc a b) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun t ↦ (chemostatPlanarField s d f₁ f₂ (p t)).1) (convex_Icc a b)
    (continuous_fst.comp_continuousOn (hp.continuousOn.mono fun _ ht ↦ ha.trans ht.1))
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Icc] at ht
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hp.hasDerivAt (ha.trans_lt ht.1)).hasDerivWithinAt
  · rw [interior_Icc] at ht
    exact planarField_fst_nonpos_of_not_mem hd (hp.mem_domain (ha.trans ht.1.le)) (hdisj t ht)

private lemma planar_snd_antitoneOn_Icc {s d : ℝ} (hd : 0 < d) {f₁ f₂ : ℝ × ℝ → ℝ}
    {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : IsGlobalForwardODESol (chemostatPlanarField s d f₁ f₂)
      (chemostatSimplexM (ChemostatParams.noMortality s d)) p₀ p)
    {a b : ℝ} (ha : 0 ≤ a) (hdisj : ∀ t ∈ Ioo a b, p t ∉ planarActiveTwo s d f₂) :
    AntitoneOn (fun t ↦ (p t).2) (Icc a b) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun t ↦ (chemostatPlanarField s d f₁ f₂ (p t)).2) (convex_Icc a b)
    (continuous_snd.comp_continuousOn (hp.continuousOn.mono fun _ ht ↦ ha.trans ht.1))
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Icc] at ht
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hp.hasDerivAt (ha.trans_lt ht.1)).hasDerivWithinAt
  · rw [interior_Icc] at ht
    exact planarField_snd_nonpos_of_not_mem hd (hp.mem_domain (ha.trans ht.1.le)) (hdisj t ht)

private lemma planar_fst_antitoneOn_Ici {s d : ℝ} (hd : 0 < d) {f₁ f₂ : ℝ × ℝ → ℝ}
    {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : IsGlobalForwardODESol (chemostatPlanarField s d f₁ f₂)
      (chemostatSimplexM (ChemostatParams.noMortality s d)) p₀ p)
    {a : ℝ} (ha : 0 ≤ a) (hdisj : ∀ t ∈ Ici a, p t ∉ planarActiveOne s d f₁) :
    AntitoneOn (fun t ↦ (p t).1) (Ici a) := fun _ ht₁ _ _ hle ↦
  planar_fst_antitoneOn_Icc hd hp (ha.trans (mem_Ici.mp ht₁))
    (fun _ ht ↦ hdisj _ (mem_Ici.mpr (ht₁.trans ht.1.le))) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

private lemma tendsto_sInf_of_antitoneOn {f : ℝ → ℝ} {T₀ : ℝ}
    (hanti : AntitoneOn f (Ici T₀)) (hbdd : BddBelow (f '' Ici T₀)) :
    Tendsto f atTop (𝓝 (sInf (f '' Ici T₀))) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · exact (eventually_ge_atTop T₀).mono fun t ht ↦ ha.trans_le (csInf_le hbdd ⟨t, ht, rfl⟩)
  · obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (Set.Nonempty.image f ⟨T₀, mem_Ici.mpr le_rfl⟩) hb
    exact (eventually_ge_atTop t₁).mono fun t ht ↦ (hanti ht₁ (ht₁.trans ht) ht).trans_lt hlt

private lemma isClosed_visitTimes {s d : ℝ} {f₁ f₂ : ℝ × ℝ → ℝ} {A : Set (ℝ × ℝ)}
    (hA : IsClosed A) {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : IsGlobalForwardODESol (chemostatPlanarField s d f₁ f₂)
      (chemostatSimplexM (ChemostatParams.noMortality s d)) p₀ p) :
    IsClosed {t ∈ Ici (0 : ℝ) | p t ∈ A} :=
  hp.continuousOn.preimage_isClosed_of_isClosed isClosed_Ici hA

private lemma swap_mem_planarActiveOne_iff {s d : ℝ} (hd : 0 < d) {f₂ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} :
    Prod.swap q ∈ planarActiveOne s d f₂ ↔ q ∈ planarActiveTwo s d f₂ := by
  simp only [mem_planarActiveOne_iff, mem_planarActiveTwo_iff,
    mem_chemostatSimplexM_noMortality_iff hd, Prod.fst_swap, Prod.snd_swap, sub_right_comm]
  exact ⟨fun ⟨⟨h2, h1, hsum⟩, hge⟩ ↦ ⟨⟨h1, h2, by linarith⟩, hge⟩,
    fun ⟨⟨h1, h2, hsum⟩, hge⟩ ↦ ⟨⟨h2, h1, by linarith⟩, hge⟩⟩

private lemma swap_mem_planarActiveTwo_iff {s d : ℝ} (hd : 0 < d) {f₁ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} :
    Prod.swap q ∈ planarActiveTwo s d f₁ ↔ q ∈ planarActiveOne s d f₁ := by
  simp only [mem_planarActiveOne_iff, mem_planarActiveTwo_iff,
    mem_chemostatSimplexM_noMortality_iff hd, Prod.fst_swap, Prod.snd_swap, sub_right_comm]
  exact ⟨fun ⟨⟨h2, h1, hsum⟩, hge⟩ ↦ ⟨⟨h1, h2, by linarith⟩, hge⟩,
    fun ⟨⟨h1, h2, hsum⟩, hge⟩ ↦ ⟨⟨h2, h1, by linarith⟩, hge⟩⟩

private lemma planar_swap_sol {s d : ℝ} (hd : 0 < d) {f₁ f₂ : ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ}
    {p : ℝ → ℝ × ℝ}
    (hp : IsGlobalForwardODESol (chemostatPlanarField s d f₁ f₂)
      (chemostatSimplexM (ChemostatParams.noMortality s d)) p₀ p) :
    IsGlobalForwardODESol (chemostatPlanarField s d f₂ f₁)
      (chemostatSimplexM (ChemostatParams.noMortality s d)) (Prod.swap p₀) (Prod.swap ∘ p) := by
  let sw : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hsw_apply (q : ℝ × ℝ) : sw q = Prod.swap q := Prod.ext rfl rfl
  have hmem (q : ℝ × ℝ) :
      Prod.swap q ∈ chemostatSimplexM (ChemostatParams.noMortality s d) ↔
        q ∈ chemostatSimplexM (ChemostatParams.noMortality s d) := by
    simp only [mem_chemostatSimplexM_noMortality_iff hd, Prod.fst_swap, Prod.snd_swap]
    exact ⟨fun ⟨h2, h1, hsum⟩ ↦ ⟨h1, h2, by linarith⟩,
      fun ⟨h1, h2, hsum⟩ ↦ ⟨h2, h1, by linarith⟩⟩
  have hfield (q : ℝ × ℝ) :
      sw (chemostatPlanarField s d f₁ f₂ q) = chemostatPlanarField s d f₂ f₁ (Prod.swap q) := by
    rw [hsw_apply]; ext <;> simp [chemostatPlanarField_def, sub_right_comm]
  rw [isGlobalForwardODESol_iff]
  refine ⟨by simp [hp.apply_zero], fun t ht ↦ (hmem (p t)).mpr (hp.mem_domain ht), fun t ht ↦ ?_⟩
  have hd_sw := sw.hasFDerivAt.comp_hasDerivWithinAt t (hp.hasDerivWithinAt ht)
  change HasDerivWithinAt (Prod.swap ∘ p) (sw (chemostatPlanarField s d f₁ f₂ (p t))) (Ici 0) t
    at hd_sw
  rwa [hfield] at hd_sw

private lemma not_exists_posEq_swap {s d : ℝ} {f₁ f₂ : ℝ × ℝ → ℝ}
    (hno : ¬ ∃ u, IsPositiveEquilibrium (ChemostatParams.noMortality s d) f₁ f₂ u) :
    ¬ ∃ u, IsPositiveEquilibrium (ChemostatParams.noMortality s d) f₂ f₁ u :=
  fun ⟨_, hu⟩ ↦ hno ⟨_, isPositiveEquilibrium_swap hu⟩

/-- **First-species visit-monotonicity**: along any planar trajectory under
`¬ ∃ u, IsPositiveEquilibrium`, the second coordinate `(p t).2` is nonincreasing across visits to
`planarActiveOne`. -/
theorem planarActiveOne_antitone_snd {s d : ℝ} (hs : 0 < s) (hd : 0 < d) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    (hno : ¬ ∃ u, IsPositiveEquilibrium (ChemostatParams.noMortality s d) f₁ f₂ u)
    {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : IsGlobalForwardODESol (chemostatPlanarField s d f₁ f₂)
      (chemostatSimplexM (ChemostatParams.noMortality s d)) p₀ p)
    {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁) (hp₁ : p t₁ ∈ planarActiveOne s d f₁)
    (hp₂ : p t₂ ∈ planarActiveOne s d f₁) (hle : t₁ ≤ t₂) :
    (p t₂).2 ≤ (p t₁).2 := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  let T₁ : Set ℝ := {t ∈ Ici 0 | p t ∈ planarActiveOne s d f₁}
  let T₂ : Set ℝ := {t ∈ Ici 0 | p t ∈ planarActiveTwo s d f₂}
  have hT₁_cl : IsClosed T₁ := isClosed_visitTimes (isCompact_planarActiveOne hd hf₁).isClosed hp
  have hT₂_cl : IsClosed T₂ := isClosed_visitTimes (isCompact_planarActiveTwo hd hf₂).isClosed hp
  have hemp := planarActiveOne_inter_planarActiveTwo_eq_empty hs hd hf₁ hf₂ hno
  suffices hε : ∀ ε > 0, (p t₂).2 - ε * t₂ ≤ (p t₁).2 - ε * t₁ by
    by_contra! hgt
    have hspec := hε (((p t₂).2 - (p t₁).2) / (2 * (t₂ - t₁)))
      (div_pos (sub_pos.mpr hgt) (mul_pos zero_lt_two (sub_pos.mpr hlt)))
    have hne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hmul : ((p t₂).2 - (p t₁).2) / (2 * (t₂ - t₁)) * (t₂ - t₁) =
        ((p t₂).2 - (p t₁).2) / 2 := by field_simp
    linarith
  intro ε hε
  let g : ℝ → ℝ := fun t ↦ (p t).2 - ε * t
  let A : Set ℝ := {t ∈ T₁ ∩ Icc t₁ t₂ | g t ≤ g t₁}
  have hA_closed : IsClosed A := by
    have hg_cont : ContinuousOn g (Icc t₁ t₂) :=
      (continuous_snd.comp_continuousOn
        (hp.continuousOn.mono fun _ ht ↦ ht₁0.trans (mem_Icc.mp ht).1)).sub
          (continuous_const.mul continuous_id).continuousOn
    have heq : A = T₁ ∩ (Icc t₁ t₂ ∩ g ⁻¹' Iic (g t₁)) := by
      ext t; simp only [A, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Iic, and_assoc]
    rw [heq]
    exact hT₁_cl.inter (hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  have ht₁A : t₁ ∈ A := ⟨⟨⟨ht₁0, hp₁⟩, le_rfl, hlt.le⟩, le_rfl⟩
  let tK := sSup A
  obtain ⟨⟨htKT₁, ht₁_le_tK, htK_le_t₂⟩, hg_tK⟩ :=
    hA_closed.csSup_mem ⟨t₁, ht₁A⟩ ⟨t₂, fun _ ⟨⟨_, _, h⟩, _⟩ ↦ h⟩
  by_contra! hg_gt
  have htK_lt_t₂ : tK < t₂ := htK_le_t₂.lt_of_ne fun h ↦ by linarith [h ▸ hg_tK]
  let S' : Set ℝ := T₁ ∩ Ioc tK t₂
  have ht₂_S' : t₂ ∈ S' := ⟨⟨ht₁0.trans hlt.le, hp₂⟩, htK_lt_t₂, le_rfl⟩
  have hS'_ne : S'.Nonempty := ⟨t₂, ht₂_S'⟩
  let v := sInf S'
  have htK_le_v : tK ≤ v := le_csInf hS'_ne fun _ ht ↦ ht.2.1.le
  have hv_le_t₂ : v ≤ t₂ := csInf_le ⟨tK, fun _ ht ↦ ht.2.1.le⟩ ht₂_S'
  rcases htK_le_v.eq_or_lt with hv_eq | htK_lt_v
  · have htK_not_T₂ : p tK ∉ planarActiveTwo s d f₂ := fun hmem ↦ by
      have hbad : p tK ∈ planarActiveOne s d f₁ ∩ planarActiveTwo s d f₂ := ⟨htKT₁.2, hmem⟩
      rw [hemp] at hbad; exact hbad
    have hderiv_p2 : HasDerivWithinAt (fun t ↦ (p t).2)
        ((chemostatPlanarField s d f₁ f₂ (p tK)).2) (Ici tK) tK :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt tK
        (hp.hasDerivWithinAt_Ici (ht₁0.trans ht₁_le_tK))
    have hderiv_lin : HasDerivWithinAt (fun t ↦ ε * t) ε (Ici tK) tK := by
      simpa only [mul_one] using ((hasDerivAt_id' tK).const_mul ε).hasDerivWithinAt
    have hderiv_g : HasDerivWithinAt g ((chemostatPlanarField s d f₁ f₂ (p tK)).2 - ε)
        (Ici tK) tK :=
      (hderiv_p2.sub hderiv_lin).congr (fun _ _ ↦ rfl) rfl
    have hd_neg : (chemostatPlanarField s d f₁ f₂ (p tK)).2 - ε < 0 := by
      linarith [planarField_snd_nonpos_of_not_mem (f₁ := f₁) hd
        (hp.mem_domain (ht₁0.trans ht₁_le_tK)) htK_not_T₂]
    obtain ⟨δ, hδ, hslope⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hasDerivWithinAt_iff_tendsto_slope.mp hderiv_g).eventually (Iio_mem_nhds hd_neg))
    have hlt_min : v < min t₂ (tK + δ) := hv_eq ▸ lt_min htK_lt_t₂ (by linarith)
    obtain ⟨t, ht_S', ht_lt⟩ := exists_lt_of_csInf_lt hS'_ne hlt_min
    have ht_Ioi : tK < t := ht_S'.2.1
    have ht_ball : t ∈ ball tK δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht_Ioi)]
      linarith [ht_lt.trans_le (min_le_right t₂ (tK + δ))]
    have hsl : slope g tK t < 0 := hslope ⟨ht_ball, ht_Ioi.le, ht_Ioi.ne'⟩
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr ht_Ioi), zero_mul, sub_lt_zero] at hsl
    have htA : t ∈ A := ⟨⟨ht_S'.1, ht₁_le_tK.trans ht_Ioi.le, ht_S'.2.2⟩, hsl.le.trans hg_tK⟩
    exact (not_le_of_gt ht_Ioi) (le_csSup ⟨t₂, fun _ ⟨⟨_, _, h⟩, _⟩ ↦ h⟩ htA)
  · have hv_cl : v ∈ T₁ ∩ Icc tK t₂ := (hT₁_cl.inter isClosed_Icc).closure_subset_iff.mpr
      (inter_subset_inter_right T₁ Ioc_subset_Icc_self)
      (csInf_mem_closure hS'_ne ⟨tK, fun _ ht ↦ ht.2.1.le⟩)
    have hdisj₁ : ∀ t ∈ Ioo tK v, p t ∉ planarActiveOne s d f₁ := fun t ht hmem ↦
      (not_le_of_gt ht.2) (csInf_le ⟨tK, fun _ hr ↦ hr.2.1.le⟩
        ⟨⟨ht₁0.trans (ht₁_le_tK.trans ht.1.le), hmem⟩, ⟨ht.1, ht.2.le.trans hv_le_t₂⟩⟩)
    have hanti₁ := planar_fst_antitoneOn_Icc hd hp (ht₁0.trans ht₁_le_tK) hdisj₁
    have hpv_le : (p v).2 ≤ (p tK).2 := by
      by_cases hT₂_ne : (T₂ ∩ Icc tK v).Nonempty
      · let sLast := sSup (T₂ ∩ Icc tK v)
        have hsLast_mem : sLast ∈ T₂ ∩ Icc tK v :=
          (hT₂_cl.inter isClosed_Icc).csSup_mem hT₂_ne ⟨v, fun _ ht ↦ ht.2.2⟩
        have hsLast_ne_tK : sLast ≠ tK := fun h ↦ by
          have hbad : p tK ∈ planarActiveOne s d f₁ ∩ planarActiveTwo s d f₂ :=
            ⟨htKT₁.2, h ▸ hsLast_mem.1.2⟩
          rw [hemp] at hbad; exact hbad
        have hsLast_ne_v : sLast ≠ v := fun h ↦ by
          have hbad : p v ∈ planarActiveOne s d f₁ ∩ planarActiveTwo s d f₂ :=
            ⟨hv_cl.1.2, h ▸ hsLast_mem.1.2⟩
          rw [hemp] at hbad; exact hbad
        have htK_lt_sLast : tK < sLast := hsLast_mem.2.1.lt_of_ne' hsLast_ne_tK
        have hsLast_lt_v : sLast < v := hsLast_mem.2.2.lt_of_ne hsLast_ne_v
        have hfst_le : (p sLast).1 ≤ (p tK).1 :=
          hanti₁ ⟨le_rfl, htK_lt_v.le⟩ hsLast_mem.2 htK_lt_sLast.le
        have hdisj₂ : ∀ t ∈ Ioo sLast v, p t ∉ planarActiveTwo s d f₂ := fun t ht hmem ↦
          (not_le_of_gt ht.1) (le_csSup ⟨v, fun _ hr ↦ hr.2.2⟩
            ⟨⟨ht₁0.trans (ht₁_le_tK.trans (htK_lt_sLast.le.trans ht.1.le)), hmem⟩,
              htK_lt_sLast.le.trans ht.1.le, ht.2.le⟩)
        have hanti₂ := planar_snd_antitoneOn_Icc hd hp
          (ht₁0.trans (ht₁_le_tK.trans htK_lt_sLast.le)) hdisj₂
        have hpv_sLast : (p v).2 ≤ (p sLast).2 :=
          hanti₂ ⟨le_rfl, hsLast_lt_v.le⟩ ⟨hsLast_lt_v.le, le_rfl⟩ hsLast_lt_v.le
        have hsep := not_mem_planarActive_southeast hs hd hf₁ hf₂ hno htKT₁.2 hsLast_mem.1.2
        have hlt_snd : (p sLast).2 < (p tK).2 := by
          by_contra! hle_snd; exact hsep ⟨hfst_le, hle_snd⟩
        exact hpv_sLast.trans hlt_snd.le
      · rw [Set.not_nonempty_iff_eq_empty] at hT₂_ne
        have hdisj₂ : ∀ t ∈ Ioo tK v, p t ∉ planarActiveTwo s d f₂ := fun t ht hmem ↦ by
          have ht_in : t ∈ T₂ ∩ Icc tK v :=
            ⟨⟨ht₁0.trans (ht₁_le_tK.trans ht.1.le), hmem⟩, ht.1.le, ht.2.le⟩
          rw [hT₂_ne] at ht_in; exact ht_in
        exact (planar_snd_antitoneOn_Icc hd hp (ht₁0.trans ht₁_le_tK) hdisj₂)
          ⟨le_rfl, htK_lt_v.le⟩ ⟨htK_lt_v.le, le_rfl⟩ htK_lt_v.le
    have hgv_le : g v ≤ g t₁ := by
      have : g v < g tK := by dsimp [g]; linarith [mul_lt_mul_of_pos_left htK_lt_v hε]
      exact this.le.trans hg_tK
    exact (not_le_of_gt htK_lt_v) (le_csSup ⟨t₂, fun _ ⟨⟨_, _, h⟩, _⟩ ↦ h⟩
      ⟨⟨hv_cl.1, ht₁_le_tK.trans htK_lt_v.le, hv_le_t₂⟩, hgv_le⟩)

/-- **Second-species visit-monotonicity**: along any planar trajectory under
`¬ ∃ u, IsPositiveEquilibrium`, the first coordinate `(p t).1` is nonincreasing across visits to
`planarActiveTwo`. -/
theorem planarActiveTwo_antitone_fst {s d : ℝ} (hs : 0 < s) (hd : 0 < d) {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    (hno : ¬ ∃ u, IsPositiveEquilibrium (ChemostatParams.noMortality s d) f₁ f₂ u)
    {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : IsGlobalForwardODESol (chemostatPlanarField s d f₁ f₂)
      (chemostatSimplexM (ChemostatParams.noMortality s d)) p₀ p)
    {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁) (hp₁ : p t₁ ∈ planarActiveTwo s d f₂)
    (hp₂ : p t₂ ∈ planarActiveTwo s d f₂) (hle : t₁ ≤ t₂) :
    (p t₂).1 ≤ (p t₁).1 :=
  planarActiveOne_antitone_snd hs hd hf₂ hf₁ (not_exists_posEq_swap hno) (planar_swap_sol hd hp)
    ht₁0 ((swap_mem_planarActiveOne_iff hd).mpr hp₁)
    ((swap_mem_planarActiveOne_iff hd).mpr hp₂) hle

private lemma exists_limit_in_activeOne_of_unbounded {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    (hno : ¬ ∃ u, IsPositiveEquilibrium (ChemostatParams.noMortality s d) f₁ f₂ u)
    {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : IsGlobalForwardODESol (chemostatPlanarField s d f₁ f₂)
      (chemostatSimplexM (ChemostatParams.noMortality s d)) p₀ p)
    (hunb₁ : ¬ BddAbove {t ∈ Ici (0 : ℝ) | p t ∈ planarActiveOne s d f₁})
    (hunb₂ : ¬ BddAbove {t ∈ Ici (0 : ℝ) | p t ∈ planarActiveTwo s d f₂}) :
    ∃ w ∈ planarActiveOne s d f₁,
      w.2 = sInf ((fun t ↦ (p t).2) '' {t ∈ Ici (0 : ℝ) | p t ∈ planarActiveOne s d f₁}) ∧
      sInf ((fun t ↦ (p t).1) '' {t ∈ Ici (0 : ℝ) | p t ∈ planarActiveTwo s d f₂}) ≤ w.1 := by
  let T₁ : Set ℝ := {t ∈ Ici 0 | p t ∈ planarActiveOne s d f₁}
  let T₂ : Set ℝ := {t ∈ Ici 0 | p t ∈ planarActiveTwo s d f₂}
  have hT₁_cl : IsClosed T₁ := isClosed_visitTimes (isCompact_planarActiveOne hd hf₁).isClosed hp
  have hT₂_cl : IsClosed T₂ := isClosed_visitTimes (isCompact_planarActiveTwo hd hf₂).isClosed hp
  have hemp := planarActiveOne_inter_planarActiveTwo_eq_empty hs hd hf₁ hf₂ hno
  let L₁ := sInf ((fun t ↦ (p t).1) '' T₂)
  let L₂ := sInf ((fun t ↦ (p t).2) '' T₁)
  have hT₁_ne : T₁.Nonempty := let ⟨t, ht⟩ := not_bddAbove_iff.mp hunb₁ 0; ⟨t, ht.1⟩
  have hBdd₁ : BddBelow ((fun t ↦ (p t).1) '' T₂) := ⟨0, by
    rintro _ ⟨t, ht, rfl⟩
    exact ((mem_chemostatSimplexM_noMortality_iff hd).mp (hp.mem_domain ht.1)).1⟩
  have hBdd₂ : BddBelow ((fun t ↦ (p t).2) '' T₁) := ⟨0, by
    rintro _ ⟨t, ht, rfl⟩
    exact ((mem_chemostatSimplexM_noMortality_iff hd).mp (hp.mem_domain ht.1)).2.1⟩
  have hpair (k : ℕ) : ∃ r ∈ T₁, ∃ q ∈ T₂, (k : ℝ) ≤ r ∧ r < q ∧
      ∀ t ∈ Ioo r q, t ∉ T₁ := by
    obtain ⟨a₀, ha₀_T₁, ha₀_ge⟩ := not_bddAbove_iff.mp hunb₁ k
    have hT₂_ge : (T₂ ∩ Ici a₀).Nonempty :=
      let ⟨b, hb_T₂, hb_gt⟩ := not_bddAbove_iff.mp hunb₂ a₀; ⟨b, hb_T₂, hb_gt.le⟩
    let q := sInf (T₂ ∩ Ici a₀)
    have hq_mem : q ∈ T₂ ∩ Ici a₀ :=
      (hT₂_cl.inter isClosed_Ici).csInf_mem hT₂_ge ⟨a₀, fun _ ht ↦ ht.2⟩
    have ha₀_lt_q : a₀ < q := hq_mem.2.lt_of_ne' fun h ↦ by
      have hbad : p q ∈ planarActiveOne s d f₁ ∩ planarActiveTwo s d f₂ :=
        ⟨h ▸ ha₀_T₁.2, hq_mem.1.2⟩
      rw [hemp] at hbad; exact hbad
    let r := sSup (T₁ ∩ Icc a₀ q)
    have hr_mem : r ∈ T₁ ∩ Icc a₀ q :=
      (hT₁_cl.inter isClosed_Icc).csSup_mem ⟨a₀, ha₀_T₁, le_rfl, ha₀_lt_q.le⟩
        ⟨q, fun _ ht ↦ ht.2.2⟩
    have hr_lt_q : r < q := hr_mem.2.2.lt_of_ne fun h ↦ by
      have hbad : p r ∈ planarActiveOne s d f₁ ∩ planarActiveTwo s d f₂ :=
        ⟨hr_mem.1.2, h ▸ hq_mem.1.2⟩
      rw [hemp] at hbad; exact hbad
    refine ⟨r, hr_mem.1, q, hq_mem.1, ha₀_ge.le.trans hr_mem.2.1, hr_lt_q, fun t ht ht₁ ↦ ?_⟩
    exact (not_le_of_gt ht.1)
      (le_csSup ⟨q, fun _ hr ↦ hr.2.2⟩ ⟨ht₁, hr_mem.2.1.trans ht.1.le, ht.2.le⟩)
  choose r hr q hq hk_le_r hr_lt_q hdisj using hpair
  have hr_lim : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun k ↦ hk_le_r k) tendsto_natCast_atTop_atTop
  have hr_snd_lim : Tendsto (fun k ↦ (p (r k)).2) atTop (𝓝 L₂) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, ht₀_lt⟩ :=
      exists_lt_of_csInf_lt (hT₁_ne.image fun t ↦ (p t).2) (lt_add_of_pos_right L₂ hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hr_lim.eventually (eventually_ge_atTop t₀))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hL₂_le : L₂ ≤ (p (r k)).2 := csInf_le hBdd₂ ⟨r k, hr k, rfl⟩
    have hle_t₀ : (p (r k)).2 ≤ (p t₀).2 :=
      planarActiveOne_antitone_snd hs hd hf₁ hf₂ hno hp ht₀.1 ht₀.2 (hr k).2 (hN k hk)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hL₂_le)]; linarith
  obtain ⟨w, hw_mem, φ, hφ_mono, hw_lim⟩ :=
    (isCompact_planarActiveOne hd hf₁).tendsto_subseq (x := fun k ↦ p (r k)) fun k ↦ (hr k).2
  have hw2 : w.2 = L₂ := tendsto_nhds_unique (continuous_snd.continuousAt.tendsto.comp hw_lim)
    (hr_snd_lim.comp hφ_mono.tendsto_atTop)
  have hw1_ge : L₁ ≤ w.1 := by
    have hge_all (k : ℕ) : L₁ ≤ (p (r k)).1 := by
      have hL₁_le : L₁ ≤ (p (q k)).1 := csInf_le hBdd₁ ⟨q k, hq k, rfl⟩
      have hanti := planar_fst_antitoneOn_Icc hd hp (hr k).1 fun t ht hmem ↦
        hdisj k t ht ⟨(hr k).1.trans ht.1.le, hmem⟩
      exact hL₁_le.trans (hanti ⟨le_rfl, (hr_lt_q k).le⟩ ⟨(hr_lt_q k).le, le_rfl⟩ (hr_lt_q k).le)
    exact isClosed_Ici.mem_of_tendsto (continuous_fst.continuousAt.tendsto.comp hw_lim)
      (Eventually.of_forall fun k ↦ hge_all (φ k))
  exact ⟨w, hw_mem, hw2, hw1_ge⟩

private lemma exists_lipschitzOnWith_chemostatPlanarField {s d : ℝ} (hd : 0 < d)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁)
    (hf₂ : IsObligateMutualismGrowth f₂) :
    ∃ K : ℝ≥0, LipschitzOnWith K (chemostatPlanarField s d f₁ f₂)
      (chemostatSimplexM (ChemostatParams.noMortality s d)) := by
  let P := ChemostatParams.noMortality s d
  obtain ⟨U, hU_open, hU_sub, _, hU_lip⟩ := exists_isOpen_contDiffOn_chemostatField P hf₁ hf₂
  let lift : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3) :=
    fun q ↦ chemostatVec (s - q.1 - q.2) q.1 q.2
  have hcomp : LocallyLipschitzOn (chemostatSimplexM P) (chemostatPlanarField s d f₁ f₂) := by
    intro x hx
    have hmem : lift x ∈ U := hU_sub ((planarLift_mem_nonnegOrthant_iff hd x).mpr hx)
    obtain ⟨L, V, hV_nhds, hL_lip⟩ := hU_lip hmem
    have hV_nhds' : V ∈ 𝓝 (lift x) := by
      rwa [nhdsWithin_eq_nhds.mpr (hU_open.mem_nhds hmem)] at hV_nhds
    have hcont : Continuous lift := by
      have heq : lift = fun q ↦ chemostatVec s 0 0 + planarLiftCLM q :=
        funext (planarLift_eq_add s)
      rw [heq]; exact continuous_const.add planarLiftCLM.continuous
    refine ⟨‖planarProjCLM‖₊ * L * ‖planarLiftCLM‖₊, lift ⁻¹' V,
      nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds hV_nhds'), ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro a ha b hb
    have hfa : chemostatPlanarField s d f₁ f₂ a =
        planarProjCLM (chemostatField P f₁ f₂ (lift a)) :=
      (planarProj_chemostatField s d f₁ f₂ a).symm
    have hfb : chemostatPlanarField s d f₁ f₂ b =
        planarProjCLM (chemostatField P f₁ f₂ (lift b)) :=
      (planarProj_chemostatField s d f₁ f₂ b).symm
    have h1 := planarProjCLM.lipschitzWith.dist_le_mul (chemostatField P f₁ f₂ (lift a))
      (chemostatField P f₁ f₂ (lift b))
    have h2 := hL_lip.dist_le_mul (lift a) ha (lift b) hb
    have h3 : dist (lift a) (lift b) ≤ (‖planarLiftCLM‖₊ : ℝ) * dist a b := by
      have hsub : lift a - lift b = planarLiftCLM (a - b) := by
        dsimp [lift]
        rw [planarLift_eq_add s a, planarLift_eq_add s b, add_sub_add_left_eq_sub, ← map_sub]
      rw [dist_eq_norm, hsub, dist_eq_norm]
      exact planarLiftCLM.le_opNorm (a - b)
    rw [hfa, hfb]
    calc dist (planarProjCLM (chemostatField P f₁ f₂ (lift a)))
          (planarProjCLM (chemostatField P f₁ f₂ (lift b)))
        ≤ (‖planarProjCLM‖₊ : ℝ) *
            dist (chemostatField P f₁ f₂ (lift a)) (chemostatField P f₁ f₂ (lift b)) := h1
      _ ≤ (‖planarProjCLM‖₊ : ℝ) * ((L : ℝ) * dist (lift a) (lift b)) :=
          mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg _)
      _ ≤ (‖planarProjCLM‖₊ : ℝ) * ((L : ℝ) * ((‖planarLiftCLM‖₊ : ℝ) * dist a b)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 L.2) (NNReal.coe_nonneg _)
      _ = ((‖planarProjCLM‖₊ * L * ‖planarLiftCLM‖₊ : ℝ≥0) : ℝ) * dist a b := by
          push_cast; ring
  exact hcomp.exists_lipschitzOnWith_of_compact (isCompact_chemostatSimplexM_noMortality hd)

private lemma eq_zero_of_chemostatPlanarField_eq_zero {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    (hno : ¬ ∃ u, IsPositiveEquilibrium (ChemostatParams.noMortality s d) f₁ f₂ u)
    {q : ℝ × ℝ} (hq : q ∈ chemostatSimplexM (ChemostatParams.noMortality s d))
    (hfq : chemostatPlanarField s d f₁ f₂ q = 0) : q = (0, 0) := by
  obtain ⟨hq1, hq2, hsum⟩ := (mem_chemostatSimplexM_noMortality_iff hd).mp hq
  have hP := noMortality_hasPosRates_of_pos hs hd
  have hc1 : (f₁ (s - q.1 - q.2, q.2) - d) * q.1 = 0 := congrArg Prod.fst hfq
  have hc2 : (f₂ (s - q.1 - q.2, q.1) - d) * q.2 = 0 := congrArg Prod.snd hfq
  rcases eq_or_ne q.1 0 with h10 | h1ne <;> rcases eq_or_ne q.2 0 with h20 | h2ne
  · exact Prod.ext h10 h20
  · exfalso
    rw [h10, sub_zero, hf₂.zero_right (by linarith), zero_sub, neg_mul, neg_eq_zero,
      mul_eq_zero] at hc2
    exact hc2.elim hd.ne' h2ne
  · exfalso
    rw [h20, sub_zero, hf₁.zero_right (by linarith), zero_sub, neg_mul, neg_eq_zero,
      mul_eq_zero] at hc1
    exact hc1.elim hd.ne' h1ne
  · exfalso
    have hf1_eq : f₁ (s - q.1 - q.2, q.2) = d :=
      sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_right h1ne)
    have hf2_eq : f₂ (s - q.1 - q.2, q.1) = d :=
      sub_eq_zero.mp ((mul_eq_zero.mp hc2).resolve_right h2ne)
    have hs_pos : 0 < s - q.1 - q.2 := (show 0 ≤ s - q.1 - q.2 by linarith).lt_of_ne' fun h0 ↦ by
      rw [h0, hf₁.zero_left hq2] at hf1_eq; exact hd.ne hf1_eq
    refine hno ⟨chemostatVec (s - q.1 - q.2) q.1 q.2, ?_⟩
    rw [← equilibriumSubstrate_noMortality hd q.1 q.2,
      isPositiveEquilibrium_chemostatVec_iff hP,
      mem_interior_chemostatSimplexM_noMortality_iff hs hd, equilibriumSubstrate_noMortality hd]
    exact ⟨⟨hq1.lt_of_ne' h1ne, hq2.lt_of_ne' h2ne, by linarith⟩, hf1_eq, hf2_eq⟩

private lemma tendsto_zero_of_tendsto_hasDerivAt {g g' : ℝ → ℝ} {a L : ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (hg_deriv : ∀ t > 0, HasDerivAt g (g' t) t)
    (hg_lim : Tendsto g atTop (𝓝 a)) (hg'_lim : Tendsto g' atTop (𝓝 L)) : L = 0 := by
  have hdiff : Tendsto (fun n : ℕ ↦ g (n + 1 : ℕ) - g (n : ℕ)) atTop (𝓝 0) := by
    have h1 := hg_lim.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h2 := hg_lim.comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, sub_self] using h1.sub h2
  have hmvt (n : ℕ) : ∃ c ∈ Ioo ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ),
      g' c = g (n + 2 : ℕ) - g (n + 1 : ℕ) := by
    have hlt : ((n + 1 : ℕ) : ℝ) < ((n + 2 : ℕ) : ℝ) := by push_cast; linarith
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (hg_cont.mono fun _ ht ↦ (by positivity : (0 : ℝ) ≤ (n + 1 : ℕ)).trans ht.1)
      fun t ht ↦ hg_deriv t ((by positivity : (0 : ℝ) < (n + 1 : ℕ)).trans ht.1)
    have hden : ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [hden, div_one] at hc_eq
    exact ⟨c, hc_mem, hc_eq⟩
  choose c hc_mem hc_eq using hmvt
  have hc_lim : Tendsto c atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hc_mem n).1.le)
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hdiff' : Tendsto (fun n : ℕ ↦ g (n + 2 : ℕ) - g (n + 1 : ℕ)) atTop (𝓝 0) :=
    hdiff.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique (hg'_lim.comp hc_lim) (hdiff'.congr fun n ↦ (hc_eq n).symm)

private lemma tendsto_shift_of_lipschitzOnWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {Ω K : Set E} {L : ℝ≥0} (hL : LipschitzOnWith L F K)
    {u₀ w : E} {u v : ℝ → E} (hu : IsGlobalForwardODESol F Ω u₀ u)
    (hv : IsGlobalForwardODESol F Ω w v) {t : ℕ → ℝ} (ht0 : ∀ k, 0 ≤ t k)
    (huK : ∀ r ≥ 0, u r ∈ K) (hvK : ∀ r ≥ 0, v r ∈ K)
    (hlim : Tendsto (fun k ↦ u (t k)) atTop (𝓝 w)) {τ : ℝ} (hτ : 0 ≤ τ) :
    Tendsto (fun k ↦ u (t k + τ)) atTop (𝓝 (v τ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hexp_pos : 0 < Real.exp ((L : ℝ) * τ) := Real.exp_pos _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_iff_dist_tendsto_zero.mp hlim)
    (ε / Real.exp ((L : ℝ) * τ)) (div_pos hε hexp_pos)
  refine ⟨N, fun k hk ↦ ?_⟩
  let uk := fun r ↦ u (r + t k)
  have huk : IsGlobalForwardODESol F Ω (u (t k)) uk := hu.shift (ht0 k)
  have hgr := dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ F) (s := fun _ ↦ K) (K := L)
    (a := 0) (b := τ) (δ := dist (u (t k)) w) (fun _ _ ↦ hL)
    (huk.continuousOn.mono Icc_subset_Ici_self) (fun r hr ↦ huk.hasDerivWithinAt_Ici hr.1)
    (fun r hr ↦ huK (r + t k) (add_nonneg hr.1 (ht0 k)))
    (hv.continuousOn.mono Icc_subset_Ici_self) (fun r hr ↦ hv.hasDerivWithinAt_Ici hr.1)
    (fun r hr ↦ hvK r hr.1) (by rw [huk.apply_zero, hv.apply_zero]) τ ⟨hτ, le_rfl⟩
  rw [sub_zero] at hgr
  have hdk := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hdk
  calc dist (u (t k + τ)) (v τ) = dist (uk τ) (v τ) := by simp [uk, add_comm]
    _ ≤ dist (u (t k)) w * Real.exp ((L : ℝ) * τ) := hgr
    _ < (ε / Real.exp ((L : ℝ) * τ)) * Real.exp ((L : ℝ) * τ) := by gcongr
    _ = ε := div_mul_cancel₀ ε hexp_pos.ne'

private lemma not_bddAbove_one_and_two_false {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    (hno : ¬ ∃ u, IsPositiveEquilibrium (ChemostatParams.noMortality s d) f₁ f₂ u)
    {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : IsGlobalForwardODESol (chemostatPlanarField s d f₁ f₂)
      (chemostatSimplexM (ChemostatParams.noMortality s d)) p₀ p)
    (hbdd₁ : BddAbove {t ∈ Ici (0 : ℝ) | p t ∈ planarActiveOne s d f₁})
    (hunb₂ : ¬ BddAbove {t ∈ Ici (0 : ℝ) | p t ∈ planarActiveTwo s d f₂}) : False := by
  obtain ⟨b₁, hb₁⟩ := hbdd₁
  let T₀ := max 0 b₁ + 1
  have hT₀ : 0 ≤ T₀ := by linarith [le_max_left 0 b₁]
  have hdisj₁ : ∀ t ∈ Ici T₀, p t ∉ planarActiveOne s d f₁ := fun t ht hmem ↦ by
    have hle := hb₁ ⟨hT₀.trans ht, hmem⟩
    linarith [le_max_right 0 b₁, mem_Ici.mp ht]
  have hbdd_below : BddBelow ((fun t ↦ (p t).1) '' Ici T₀) := ⟨0, by
    rintro _ ⟨t, ht, rfl⟩
    exact ((mem_chemostatSimplexM_noMortality_iff hd).mp (hp.mem_domain (hT₀.trans ht))).1⟩
  let L₁ := sInf ((fun t ↦ (p t).1) '' Ici T₀)
  have hlim₁ : Tendsto (fun t ↦ (p t).1) atTop (𝓝 L₁) :=
    tendsto_sInf_of_antitoneOn (planar_fst_antitoneOn_Ici hd hp hT₀ hdisj₁) hbdd_below
  let T₂ : Set ℝ := {t ∈ Ici 0 | p t ∈ planarActiveTwo s d f₂}
  have hs_ex (k : ℕ) : ∃ t ∈ T₂, (k : ℝ) ≤ t :=
    let ⟨t, ht⟩ := not_bddAbove_iff.mp hunb₂ k; ⟨t, ht.1, ht.2.le⟩
  choose s_seq hs_T₂ hk_le using hs_ex
  have hs_lim : Tendsto s_seq atTop atTop :=
    tendsto_atTop_mono hk_le tendsto_natCast_atTop_atTop
  obtain ⟨w₂, hw₂_mem, φ, hφ_mono, hw₂_lim⟩ :=
    (isCompact_planarActiveTwo hd hf₂).tendsto_subseq (x := fun k ↦ p (s_seq k))
      fun k ↦ (hs_T₂ k).2
  have hw₂_pos : 0 < w₂.1 := by
    obtain ⟨hw₂_M, hw₂_ge⟩ := hw₂_mem
    obtain ⟨hw2_1_nn, _, hsum⟩ := (mem_chemostatSimplexM_noMortality_iff hd).mp hw₂_M
    exact hw2_1_nn.lt_of_ne' fun h0 ↦ by
      have hf0 : f₂ (s - w₂.1 - w₂.2, w₂.1) = 0 := by rw [h0]; exact hf₂.zero_right (by linarith)
      linarith
  obtain ⟨q, hq⟩ := exists_isGlobalForwardODESol_chemostatPlanarField hs hd hf₁ hf₂ hw₂_mem.1
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_chemostatPlanarField (s := s) hd hf₁ hf₂
  have hq_fst (τ : ℝ) (hτ : 0 ≤ τ) : (q τ).1 = L₁ := by
    have hlim_shift := tendsto_shift_of_lipschitzOnWith hK hp hq (fun k ↦ (hs_T₂ (φ k)).1)
      (fun r hr ↦ hp.mem_domain hr) (fun r hr ↦ hq.mem_domain hr) hw₂_lim hτ
    have h1 : Tendsto (fun k ↦ (p (s_seq (φ k) + τ)).1) atTop (𝓝 L₁) :=
      hlim₁.comp (tendsto_atTop_add_const_right atTop τ (hs_lim.comp hφ_mono.tendsto_atTop))
    have h2 : Tendsto (fun k ↦ (p (s_seq (φ k) + τ)).1) atTop (𝓝 (q τ).1) :=
      continuous_fst.continuousAt.tendsto.comp hlim_shift
    exact (tendsto_nhds_unique h1 h2).symm
  have hderiv_0 : HasDerivWithinAt (fun τ ↦ (q τ).1) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) L₁).congr (fun τ hτ ↦ hq_fst τ hτ) (hq_fst 0 le_rfl)
  have hderiv_field : HasDerivWithinAt (fun τ ↦ (q τ).1)
      ((chemostatPlanarField s d f₁ f₂ w₂).1) (Ici 0) 0 := by
    have hd0 := hq.hasDerivWithinAt le_rfl
    rw [hq.apply_zero] at hd0
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 hd0
  have heq0 : (chemostatPlanarField s d f₁ f₂ w₂).1 = 0 :=
    (hderiv_field.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hderiv_0.derivWithin (uniqueDiffWithinAt_Ici 0))
  rw [chemostatPlanarField_fst] at heq0
  have hf1_eq : f₁ (s - w₂.1 - w₂.2, w₂.2) = d :=
    sub_eq_zero.mp ((mul_eq_zero.mp heq0).resolve_right hw₂_pos.ne')
  have hbad : w₂ ∈ planarActiveOne s d f₁ ∩ planarActiveTwo s d f₂ :=
    ⟨⟨hw₂_mem.1, hf1_eq.ge⟩, hw₂_mem⟩
  rw [planarActiveOne_inter_planarActiveTwo_eq_empty hs hd hf₁ hf₂ hno] at hbad
  exact hbad

/-- **2D global attractivity of `(0, 0)` on `chemostatSimplexM`**: under `0 < S_in`, `0 < D`, and
`IsObligateMutualismGrowth` for `f₁, f₂`, if no positive coexistence equilibrium exists, every
global forward solution of `chemostatPlanarField s d f₁ f₂` inside `chemostatSimplexM` converges
to `(0, 0)` as `t → +∞`. -/
theorem planar_tendsto_zero_of_not_exists_posEq {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    (hno : ¬ ∃ u, IsPositiveEquilibrium (ChemostatParams.noMortality s d) f₁ f₂ u)
    {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : IsGlobalForwardODESol (chemostatPlanarField s d f₁ f₂)
      (chemostatSimplexM (ChemostatParams.noMortality s d)) p₀ p) :
    Tendsto p atTop (𝓝 (0, 0)) := by
  let T₁ : Set ℝ := {t ∈ Ici 0 | p t ∈ planarActiveOne s d f₁}
  let T₂ : Set ℝ := {t ∈ Ici 0 | p t ∈ planarActiveTwo s d f₂}
  have hT₁_eq : {t ∈ Ici (0 : ℝ) | (Prod.swap ∘ p) t ∈ planarActiveTwo s d f₁} = T₁ := by
    ext t; simp [T₁, swap_mem_planarActiveTwo_iff hd]
  have hT₂_eq : {t ∈ Ici (0 : ℝ) | (Prod.swap ∘ p) t ∈ planarActiveOne s d f₂} = T₂ := by
    ext t; simp [T₂, swap_mem_planarActiveOne_iff hd]
  by_cases hbdd₁ : BddAbove T₁ <;> by_cases hbdd₂ : BddAbove T₂
  · obtain ⟨b₁, hb₁⟩ := hbdd₁
    obtain ⟨b₂, hb₂⟩ := hbdd₂
    let T₀ := max 0 (max b₁ b₂) + 1
    have hT₀ : 0 ≤ T₀ := by linarith [le_max_left 0 (max b₁ b₂)]
    have hdisj₁ : ∀ t ∈ Ici T₀, p t ∉ planarActiveOne s d f₁ := fun t ht hmem ↦ by
      linarith [hb₁ ⟨hT₀.trans ht, hmem⟩, le_max_left b₁ b₂, le_max_right 0 (max b₁ b₂),
        mem_Ici.mp ht]
    have hdisj₂ : ∀ t ∈ Ici T₀, p t ∉ planarActiveTwo s d f₂ := fun t ht hmem ↦ by
      linarith [hb₂ ⟨hT₀.trans ht, hmem⟩, le_max_right b₁ b₂, le_max_right 0 (max b₁ b₂),
        mem_Ici.mp ht]
    have hanti₁ := planar_fst_antitoneOn_Ici hd hp hT₀ hdisj₁
    have hanti₂ : AntitoneOn (fun t ↦ (p t).2) (Ici T₀) := fun _ ht₁ _ _ hle ↦
      planar_snd_antitoneOn_Icc hd hp (hT₀.trans (mem_Ici.mp ht₁))
        (fun _ ht ↦ hdisj₂ _ (mem_Ici.mpr (ht₁.trans ht.1.le))) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    have hbdd_1 : BddBelow ((fun t ↦ (p t).1) '' Ici T₀) := ⟨0, by
      rintro _ ⟨t, ht, rfl⟩
      exact ((mem_chemostatSimplexM_noMortality_iff hd).mp (hp.mem_domain (hT₀.trans ht))).1⟩
    have hbdd_2 : BddBelow ((fun t ↦ (p t).2) '' Ici T₀) := ⟨0, by
      rintro _ ⟨t, ht, rfl⟩
      exact ((mem_chemostatSimplexM_noMortality_iff hd).mp (hp.mem_domain (hT₀.trans ht))).2.1⟩
    let a := sInf ((fun t ↦ (p t).1) '' Ici T₀)
    let b := sInf ((fun t ↦ (p t).2) '' Ici T₀)
    have htend1 := tendsto_sInf_of_antitoneOn hanti₁ hbdd_1
    have htend2 := tendsto_sInf_of_antitoneOn hanti₂ hbdd_2
    have hlim : Tendsto p atTop (𝓝 (a, b)) := htend1.prodMk_nhds htend2
    have hab_M : (a, b) ∈ chemostatSimplexM (ChemostatParams.noMortality s d) :=
      (isClosed_chemostatSimplexM_noMortality hd).mem_of_tendsto hlim
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hp.mem_domain ht)
    have hfield_cont : ContinuousOn (chemostatPlanarField s d f₁ f₂)
        (chemostatSimplexM (ChemostatParams.noMortality s d)) :=
      let ⟨_, hK⟩ := exists_lipschitzOnWith_chemostatPlanarField (s := s) hd hf₁ hf₂
      hK.continuousOn
    have hlim_field : Tendsto (fun t ↦ chemostatPlanarField s d f₁ f₂ (p t)) atTop
        (𝓝 (chemostatPlanarField s d f₁ f₂ (a, b))) :=
      (hfield_cont (a, b) hab_M).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within p hlim
          ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hp.mem_domain ht))
    have heq1 : (chemostatPlanarField s d f₁ f₂ (a, b)).1 = 0 :=
      tendsto_zero_of_tendsto_hasDerivAt (continuous_fst.comp_continuousOn hp.continuousOn)
        (fun t ht ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
          (hp.hasDerivAt ht)) htend1 (continuous_fst.continuousAt.tendsto.comp hlim_field)
    have heq2 : (chemostatPlanarField s d f₁ f₂ (a, b)).2 = 0 :=
      tendsto_zero_of_tendsto_hasDerivAt (continuous_snd.comp_continuousOn hp.continuousOn)
        (fun t ht ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
          (hp.hasDerivAt ht)) htend2 (continuous_snd.continuousAt.tendsto.comp hlim_field)
    have hzero := eq_zero_of_chemostatPlanarField_eq_zero hs hd hf₁ hf₂ hno hab_M
      (Prod.ext heq1 heq2)
    rwa [hzero] at hlim
  · exact False.elim (not_bddAbove_one_and_two_false hs hd hf₁ hf₂ hno hp hbdd₁ hbdd₂)
  · exact False.elim (not_bddAbove_one_and_two_false hs hd hf₂ hf₁ (not_exists_posEq_swap hno)
      (planar_swap_sol hd hp) (hT₂_eq ▸ hbdd₂) (hT₁_eq ▸ hbdd₁))
  · exfalso
    obtain ⟨w₁, hw₁_mem, hw₁_2, hw₁_1⟩ :=
      exists_limit_in_activeOne_of_unbounded hs hd hf₁ hf₂ hno hp hbdd₁ hbdd₂
    obtain ⟨w₂', hw₂'_mem, hw₂'_2, hw₂'_1⟩ :=
      exists_limit_in_activeOne_of_unbounded hs hd hf₂ hf₁ (not_exists_posEq_swap hno)
        (planar_swap_sol hd hp) (hT₂_eq ▸ hbdd₂) (hT₁_eq ▸ hbdd₁)
    let w₂ := Prod.swap w₂'
    have hw₂_mem : w₂ ∈ planarActiveTwo s d f₂ :=
      (swap_mem_planarActiveOne_iff hd).mp (by simpa [w₂] using hw₂'_mem)
    rw [hT₂_eq] at hw₂'_2
    rw [hT₁_eq] at hw₂'_1
    exact not_mem_planarActive_southeast hs hd hf₁ hf₂ hno hw₁_mem hw₂_mem
      ⟨by dsimp [w₂]; rw [hw₂'_2]; exact hw₁_1, by dsimp [w₂]; rw [hw₁_2]; exact hw₂'_1⟩

/-! ### 4. 3D Global Asymptotic Stability of the Washout Equilibrium -/

private lemma isCompact_nonnegOrthant_totalMass_le (R : ℝ) :
    IsCompact {x ∈ nonnegOrthant (Fin 3) | totalMass x ≤ R} := by
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_nonnegOrthant (Fin 3)).inter
      (isClosed_le totalMassCLM.continuous continuous_const))
    (isBounded_iff_forall_norm_le.mpr ⟨max R 0, fun x hx ↦ ?_⟩)
  exact (norm_le_totalMass_of_mem_nonnegOrthant hx.1).trans (hx.2.trans (le_max_left R 0))

/-- **ω-limit positive invariance and mass-slice confinement**: for any global forward trajectory
`u` of `chemostatField P f₁ f₂` in `ODE.nonnegOrthant (Fin 3)` and any `w ∈ ODE.omegaLimitSet u`,
we have `w ∈ ODE.nonnegOrthant (Fin 3)` and any forward solution `v` starting at `w` remains in
`ODE.omegaLimitSet u` for all `τ ≥ 0`. -/
theorem mem_omegaLimitSet_of_isGlobalForwardODESol {P : ChemostatParams} (hP : P.HasPosRates)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    {u₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsGlobalForwardODESol (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3)) u₀ u)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ omegaLimitSet u) :
    w ∈ nonnegOrthant (Fin 3) ∧
      ∀ v : ℝ → EuclideanSpace ℝ (Fin 3),
        IsGlobalForwardODESol (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3)) w v →
        ∀ τ ≥ 0, v τ ∈ omegaLimitSet u := by
  let R := max (totalMass u₀) (P.dilutionRate * P.feedConc / P.minRemovalRate)
  let K : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ nonnegOrthant (Fin 3) | totalMass x ≤ R}
  have hK_comp : IsCompact K := isCompact_nonnegOrthant_totalMass_le R
  have hu_K : ∀ t ≥ 0, u t ∈ K := fun t ht ↦
    ⟨hu.mem_domain ht, totalMass_le_max_of_isGlobalForwardODESol hP hu ht⟩
  obtain ⟨t, ht_ge, ht_lim, hu_lim⟩ := (mem_omegaLimitSet_iff_exists_seq_ge 0).mp hw
  have hw_K : w ∈ K :=
    hK_comp.isClosed.mem_of_tendsto hu_lim (Eventually.of_forall fun k ↦ hu_K (t k) (ht_ge k))
  refine ⟨hw_K.1, fun v hv τ hτ ↦ ?_⟩
  obtain ⟨U, _, hU_sub, _, hU_lip⟩ := exists_isOpen_contDiffOn_chemostatField P hf₁ hf₂
  obtain ⟨L, hL⟩ :=
    (hU_lip.mono fun _ hx ↦ hU_sub (mem_ofPred_eq.mp hx).1).exists_lipschitzOnWith_of_compact
      hK_comp
  have hv_K : ∀ r ≥ 0, v r ∈ K := fun r hr ↦
    ⟨hv.mem_domain hr, (totalMass_le_max_of_isGlobalForwardODESol hP hv hr).trans
      (max_le hw_K.2 (le_max_right _ _))⟩
  have hlim_τ := tendsto_shift_of_lipschitzOnWith hL hu hv ht_ge hu_K hv_K hu_lim hτ
  exact (mem_omegaLimitSet_iff_exists_seq).mpr
    ⟨fun k ↦ t k + τ, tendsto_atTop_add_const_right atTop τ ht_lim, hlim_τ⟩

/-- Under `noMortality s d` (`0 < s, 0 < d`), every ω-limit point of a nonnegative trajectory has
total mass `s`, and when no positive equilibrium exists, `washoutEquilibrium` belongs to
`ODE.omegaLimitSet u`. -/
theorem washoutEquilibrium_mem_omegaLimitSet_of_noMortality {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁) (hf₂ : IsObligateMutualismGrowth f₂)
    (hno : ¬ ∃ u, IsPositiveEquilibrium (ChemostatParams.noMortality s d) f₁ f₂ u)
    {u₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsGlobalForwardODESol (chemostatField (ChemostatParams.noMortality s d) f₁ f₂)
      (nonnegOrthant (Fin 3)) u₀ u) :
    washoutEquilibrium (ChemostatParams.noMortality s d) ∈ omegaLimitSet u := by
  let P := ChemostatParams.noMortality s d
  have hP := noMortality_hasPosRates_of_pos hs hd
  let R := max (totalMass u₀) (P.dilutionRate * P.feedConc / P.minRemovalRate)
  have hK_comp := isCompact_nonnegOrthant_totalMass_le R
  have hcomp_cl : IsCompact (closure (u '' Ici 0)) :=
    hK_comp.of_isClosed_subset isClosed_closure <| closure_minimal (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨hu.mem_domain ht, totalMass_le_max_of_isGlobalForwardODESol hP hu ht⟩)
      hK_comp.isClosed
  obtain ⟨w, hw⟩ := nonempty_omegaLimitSet_of_isCompact_closure hcomp_cl
  obtain ⟨hw_nn, hinv⟩ := mem_omegaLimitSet_of_isGlobalForwardODESol hP hf₁ hf₂ hu hw
  obtain ⟨t, _, ht_lim, hu_lim⟩ := (mem_omegaLimitSet_iff_exists_seq_ge 0).mp hw
  have hmass_w : totalMass w = s := tendsto_nhds_unique
    (totalMassCLM.continuous.continuousAt.tendsto.comp hu_lim)
    ((tendsto_totalMass_of_noMortality s hd hu).comp ht_lim)
  let p₀ : ℝ × ℝ := (w 1, w 2)
  have hp₀ : p₀ ∈ chemostatSimplexM P := by
    rw [mem_chemostatSimplexM_noMortality_iff hd]
    have hw1 := hw_nn 1; have hw2 := hw_nn 2
    rw [totalMass_def] at hmass_w
    exact ⟨hw1, hw2, by linarith [hw_nn 0]⟩
  obtain ⟨p, hp⟩ := exists_isGlobalForwardODESol_chemostatPlanarField hs hd hf₁ hf₂ hp₀
  let v : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun τ ↦ chemostatVec (s - (p τ).1 - (p τ).2) (p τ).1 (p τ).2
  have hv_init : chemostatVec (s - p₀.1 - p₀.2) p₀.1 p₀.2 = w := by
    rw [show s - p₀.1 - p₀.2 = w 0 by dsimp [p₀]; rw [totalMass_def] at hmass_w; linarith,
      chemostatVec_eta]
  have hv : IsGlobalForwardODESol (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3)) w v :=
    hv_init ▸ (isGlobalForwardODESol_planar_lift_iff hd).mp hp
  have hp_lim : Tendsto p atTop (𝓝 (0, 0)) :=
    planar_tendsto_zero_of_not_exists_posEq hs hd hf₁ hf₂ hno hp
  have hv_lim : Tendsto v atTop (𝓝 (washoutEquilibrium P)) := by
    have hlift_cont : Continuous fun q : ℝ × ℝ ↦ chemostatVec (s - q.1 - q.2) q.1 q.2 := by
      have heq : (fun q : ℝ × ℝ ↦ chemostatVec (s - q.1 - q.2) q.1 q.2) =
          fun q ↦ chemostatVec s 0 0 + planarLiftCLM q := funext (planarLift_eq_add s)
      rw [heq]; exact continuous_const.add planarLiftCLM.continuous
    have heq0 : chemostatVec (s - (0 : ℝ × ℝ).1 - (0 : ℝ × ℝ).2) (0 : ℝ × ℝ).1 (0 : ℝ × ℝ).2 =
        washoutEquilibrium P := by
      simp only [P, washoutEquilibrium_def, Prod.fst_zero, Prod.snd_zero, sub_zero,
        ChemostatParams.noMortality_feedConc]
    exact heq0 ▸ (hlift_cont.continuousAt.tendsto.comp hp_lim)
  exact (isClosed_omegaLimitSet u).mem_of_tendsto (hv_lim.comp tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun k : ℕ ↦ hinv v hv k (Nat.cast_nonneg k))

/-- **Global attractivity of `washoutEquilibrium`**: under `0 < S_in`, `0 < D`, and
`IsObligateMutualismGrowth` for `f₁, f₂`, if no positive coexistence equilibrium exists, every
global forward trajectory in `ODE.nonnegOrthant (Fin 3)` converges to `washoutEquilibrium`. -/
theorem tendsto_washoutEquilibrium_of_noMortality_of_not_exists_posEq {s d : ℝ} (hs : 0 < s)
    (hd : 0 < d) {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁)
    (hf₂ : IsObligateMutualismGrowth f₂)
    (hno : ¬ ∃ u, IsPositiveEquilibrium (ChemostatParams.noMortality s d) f₁ f₂ u)
    {u₀ : EuclideanSpace ℝ (Fin 3)} {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : IsGlobalForwardODESol (chemostatField (ChemostatParams.noMortality s d) f₁ f₂)
      (nonnegOrthant (Fin 3)) u₀ u) :
    Tendsto u atTop (𝓝 (washoutEquilibrium (ChemostatParams.noMortality s d))) := by
  let P := ChemostatParams.noMortality s d
  have hP := noMortality_hasPosRates_of_pos hs hd
  obtain ⟨_, δ₀, hδ₀, hattr⟩ := isAsympStableOn_washoutEquilibrium hP hf₁ hf₂
  have hw_mem := washoutEquilibrium_mem_omegaLimitSet_of_noMortality hs hd hf₁ hf₂ hno hu
  obtain ⟨t, ht_ge, _, hu_lim⟩ := (mem_omegaLimitSet_iff_exists_seq_ge 0).mp hw_mem
  have hdist_lim : Tendsto (fun k ↦ dist (u (t k)) (washoutEquilibrium P)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hu_lim
  obtain ⟨k, hk⟩ := (hdist_lim.eventually (Iio_mem_nhds hδ₀)).exists
  let t₀ := t k
  have ht₀_ge : 0 ≤ t₀ := ht_ge k
  have hu_shift : IsGlobalForwardODESol (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3))
      (u t₀) (fun τ ↦ u (t₀ + τ)) := by
    simpa only [add_comm] using hu.shift ht₀_ge
  have hlim_shift : Tendsto (fun τ ↦ u (t₀ + τ)) atTop (𝓝 (washoutEquilibrium P)) :=
    hattr (u t₀) (hu.mem_domain ht₀_ge) hk _ hu_shift
  rw [Metric.tendsto_atTop] at hlim_shift ⊢
  intro ε hε
  obtain ⟨T, hT⟩ := hlim_shift ε hε
  refine ⟨t₀ + max T 0, fun r hr ↦ ?_⟩
  have hτ : max T 0 ≤ r - t₀ := by linarith
  simpa only [add_sub_cancel] using hT (r - t₀) ((le_max_left T 0).trans hτ)

/-- **Equivalence between uniqueness of nonnegative equilibria and nonexistence of positive
coexistence equilibria** under `P.HasPosRates` and `IsObligateMutualismGrowth`. -/
theorem unique_isChemostatEquilibrium_iff_not_exists_isPositiveEquilibrium {P : ChemostatParams}
    (hP : P.HasPosRates) {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁)
    (hf₂ : IsObligateMutualismGrowth f₂) :
    (∀ u, IsChemostatEquilibrium P f₁ f₂ u → u = washoutEquilibrium P) ↔
      ¬ ∃ u, IsPositiveEquilibrium P f₁ f₂ u := by
  refine ⟨fun huniq ⟨u, hu⟩ ↦ ?_, fun hno u hu ↦ ?_⟩
  · have heq := huniq u hu.isChemostatEquilibrium
    exact not_isPositiveEquilibrium_washoutEquilibrium P f₁ f₂ (heq ▸ hu)
  · rcases (isChemostatEquilibrium_iff_eq_washout_or_isPositiveEquilibrium hP hf₁ hf₂).mp hu with
      rfl | hpos
    · rfl
    · exact False.elim (hno ⟨u, hpos⟩)

/-- **3D global asymptotic stability of `washoutEquilibrium` without mortality**: when
`D₁ = D₂ = D`, if `washoutEquilibrium` is the unique nonnegative equilibrium (equivalently,
`¬ ∃ u, IsPositiveEquilibrium`), then it is globally asymptotically stable in
`ODE.nonnegOrthant (Fin 3)` in the sense of `ODE.IsGloballyAsymptoticallyStableIn`. -/
theorem isGloballyAsymptoticallyStableIn_washoutEquilibrium_of_noMortality {s d : ℝ} (hs : 0 < s)
    (hd : 0 < d) {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁)
    (hf₂ : IsObligateMutualismGrowth f₂)
    (hno : ¬ ∃ u, IsPositiveEquilibrium (ChemostatParams.noMortality s d) f₁ f₂ u) :
    IsGloballyAsymptoticallyStableIn
      (chemostatField (ChemostatParams.noMortality s d) f₁ f₂)
      (nonnegOrthant (Fin 3)) (washoutEquilibrium (ChemostatParams.noMortality s d)) := by
  let P := ChemostatParams.noMortality s d
  have hP := noMortality_hasPosRates_of_pos hs hd
  refine ⟨(mem_chemostatAttractorSet_iff.mp (washoutEquilibrium_mem_chemostatAttractorSet hP)).1,
    (isLocallyAsymptoticallyStable_washoutEquilibrium hP hf₁ hf₂).isLyapunovStable,
    fun u hu hu0 ↦ ?_⟩
  have hu_nn : IsGlobalForwardODESol (chemostatField P f₁ f₂) (nonnegOrthant (Fin 3)) (u 0) u :=
    (isGlobalForwardODESol_chemostatField_nonnegOrthant_iff_univ hP hf₁ hf₂ hu0).mpr hu
  exact tendsto_washoutEquilibrium_of_noMortality_of_not_exists_posEq hs hd hf₁ hf₂ hno hu_nn

/-- **On-domain `IsLyapunovStableOn` + global attractivity formulation of 3D GAS of `ℰ₀`**:
whenever no positive coexistence equilibrium exists in the mortality-free regime,
`washoutEquilibrium` is Lyapunov stable on `ODE.nonnegOrthant (Fin 3)` and attracts every
trajectory in `ODE.nonnegOrthant (Fin 3)`. -/
theorem isLyapunovStableOn_and_tendsto_washoutEquilibrium_of_noMortality {s d : ℝ} (hs : 0 < s)
    (hd : 0 < d) {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : IsObligateMutualismGrowth f₁)
    (hf₂ : IsObligateMutualismGrowth f₂)
    (hno : ¬ ∃ u, IsPositiveEquilibrium (ChemostatParams.noMortality s d) f₁ f₂ u) :
    IsLyapunovStableOn (chemostatField (ChemostatParams.noMortality s d) f₁ f₂)
        (nonnegOrthant (Fin 3)) (washoutEquilibrium (ChemostatParams.noMortality s d)) ∧
      ∀ u₀ ∈ nonnegOrthant (Fin 3), ∀ u : ℝ → EuclideanSpace ℝ (Fin 3),
        IsGlobalForwardODESol (chemostatField (ChemostatParams.noMortality s d) f₁ f₂)
          (nonnegOrthant (Fin 3)) u₀ u →
        Tendsto u atTop (𝓝 (washoutEquilibrium (ChemostatParams.noMortality s d))) :=
  ⟨(isAsympStableOn_washoutEquilibrium (noMortality_hasPosRates_of_pos hs hd) hf₁ hf₂).1,
    fun _ _ _ hu ↦ tendsto_washoutEquilibrium_of_noMortality_of_not_exists_posEq hs hd hf₁ hf₂
      hno hu⟩

end Papers.arxiv_2603_11002
