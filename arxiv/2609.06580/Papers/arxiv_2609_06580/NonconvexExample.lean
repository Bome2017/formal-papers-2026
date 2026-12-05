/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cortild, Mathias Staudigl, Juan
   Peypouquet, Coralia Cartis, "Stochastic Nonconvex Bilevel Optimization: Improved Rates
   Without Rare-Visit Assumption", arXiv:2609.06580 (v1),
   https://arxiv.org/abs/2609.06580v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2609_06580.AnytimeRates
public import Papers.arxiv_2609_06580.Complexity
public import Papers.arxiv_2609_06580.GaussianProblem

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi

/-!
# Constructed Probability Space and Joint Non-Vacuity (`S4_Numerics.tex` and `SB_XPs.tex`)

Concrete product probability space and joint non-vacuity instantiations of the main SDBGD
theorems on the 2-dimensional nonconvex Gaussian problem from Section 4 (`S4_Numerics.tex`) and
Appendix B (`SB_XPs.tex`):

1. **Constructed probability space (`ExOmega`, `exMeasure`)**:
   - single fixed sample space `ExOmega` supporting countable i.i.d. upper- and lower-level
     Gaussian noise realizations `exXi`, `exZeta` for arbitrary batch-size schedules `(Bf, Bg)`,
     together with an anytime family of independent randomized stopping indices `exStopping K`
     distributed according to `P(N_K = k) ∝ η_k β_k` under `exMeasure`.
2. **Joint non-vacuity instantiations**:
   - `ex_main_residual_bounds`: instantiates the general stopping-index residual bounds on
     `ExOmega`.
   - `ex_horizonDependent_rates`: instantiates Corollary 3.1, Part 1 (`a = 1 / 4`).
   - `ex_table2_anytime_rates`, `ex_table2_anytime_isBigO`: instantiate Corollary 3.1,
     Part 2 for the exact Table 2 schedule of `SB_XPs.tex` (`a = 1 / 4`,
     `η_k = 0.05 (k + 1)^{-1/4}`, `β_k = 0.5 (k + 1)^{-1/4}`, `ρ_k = (k + 1)^{-3/2}`,
     `B_{f,k} = k + 1`, `B_{g,k} = ⌊(k + 1)^{5/2}⌋`).
   - `ex_oracleComplexity_nonasymptotic`: instantiates Corollary 3.2 (`O(ε⁻²)`
     iterations, `O(ε⁻⁴)` upper / `O(ε⁻⁷)` lower oracle calls, and
     explicit `(ε, ε)`-stationary outcome witness).

## Main declarations

- `Papers.arxiv_2609_06580.ExOmega`, `Papers.arxiv_2609_06580.exXi`,
  `Papers.arxiv_2609_06580.exZeta`, `Papers.arxiv_2609_06580.exStopping`,
  `Papers.arxiv_2609_06580.exStopCoord`,
  `Papers.arxiv_2609_06580.instIsProbabilityMeasureExStopCoord`,
  `Papers.arxiv_2609_06580.exMeasure`,
  `Papers.arxiv_2609_06580.instIsProbabilityMeasureExMeasure`.
- `Papers.arxiv_2609_06580.exAnytimeEta`, `Papers.arxiv_2609_06580.exAnytimeBeta`,
  `Papers.arxiv_2609_06580.exAnytimeRho`, `Papers.arxiv_2609_06580.exAnytimeBf`,
  `Papers.arxiv_2609_06580.exAnytimeBg`.
- `Papers.arxiv_2609_06580.ex_main_residual_bounds`,
  `Papers.arxiv_2609_06580.ex_horizonDependent_rates`,
  `Papers.arxiv_2609_06580.ex_table2_anytime_rates`,
  `Papers.arxiv_2609_06580.ex_table2_anytime_isBigO`,
  `Papers.arxiv_2609_06580.ex_oracleComplexity_nonasymptotic`,
  `Papers.arxiv_2609_06580.errata_stability_printed_nu_g_counterexample`.

## Source correspondence

From `arXiv:2609.06580v1`:

- `S4_Numerics.tex`: Section `Numerical Illustration` (`ex_main_residual_bounds`).
- `SB_XPs.tex`: Section `Experimental Setup` and Table 2 (`exAnytime*`,
  `ex_horizonDependent_rates`, `ex_table2_anytime_rates`, `ex_table2_anytime_isBigO`,
  `ex_oracleComplexity_nonasymptotic`).
- `SA_Proofs.tex`: line 140 proof display of Lemma A.3
  (`errata_stability_printed_nu_g_counterexample`).

## Formalization Notes

- `SA_Proofs.tex:140` (proof of Lemma A.3): prints `ν_{g,k}` without the square
  exponent inside `2 ν_{f,k}^2 + 2(3 β_k / 2 + 2 G_f / √ρ_k)^2 ν_{g,k} = τ_k^2`,
  whereas `SA_Proofs.tex:10, 135, 139` and the lemma statement `SA_Proofs.tex:74` use
  `ν_{g,k}^2`; `errata_stability_printed_nu_g_counterexample` verifies that the printed RHS can
  be strictly smaller than `𝔼[‖d_0 - dHat_0‖^2 | ℱ_0]` under all
  standing assumptions when `ν_{g,0}^2 > 1`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Gradient MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2609_06580

/-! ### Constructed probability space and coordinate independence -/

section ConcreteProbabilitySpace

/-- Fixed product probability space supporting countable i.i.d. upper- and lower-level sample
draws `((ℕ × ℕ) ⊕ (ℕ × ℕ) → ExSpace)` and an anytime sequence of independent randomized stopping
indices `(K : ℕ) → Fin (max 1 K)`. -/
abbrev ExOmega : Type :=
  (((ℕ × ℕ) ⊕ (ℕ × ℕ)) → ExSpace) × ((K : ℕ) → Fin (max 1 K))

/-- Upper-level sample random variable `ξ_{k, i}` on `ExOmega`. -/
def exXi {Bf : ℕ → ℕ} (k : ℕ) (i : Fin (Bf k)) (ω : ExOmega) : ExSpace :=
  ω.1 (Sum.inl (k, i.1))

/-- Definitional formula for `Papers.arxiv_2609_06580.exXi`. -/
theorem exXi_def {Bf : ℕ → ℕ} (k : ℕ) (i : Fin (Bf k)) (ω : ExOmega) :
    exXi k i ω = ω.1 (Sum.inl (k, i.1)) :=
  rfl

/-- Lower-level sample random variable `ζ_{k, j}` on `ExOmega`. -/
def exZeta {Bg : ℕ → ℕ} (k : ℕ) (j : Fin (Bg k)) (ω : ExOmega) : ExSpace :=
  ω.1 (Sum.inr (k, j.1))

/-- Definitional formula for `Papers.arxiv_2609_06580.exZeta`. -/
theorem exZeta_def {Bg : ℕ → ℕ} (k : ℕ) (j : Fin (Bg k)) (ω : ExOmega) :
    exZeta k j ω = ω.1 (Sum.inr (k, j.1)) :=
  rfl

/-- Horizon-`K` independent randomized stopping index `N_K : ExOmega → Fin K` for `1 ≤ K`. -/
def exStopping (K : ℕ) (hK : 1 ≤ K) (ω : ExOmega) : Fin K :=
  (ω.2 K).cast (Nat.max_eq_right hK)

/-- Definitional formula for `Papers.arxiv_2609_06580.exStopping`. -/
theorem exStopping_def (K : ℕ) (hK : 1 ≤ K) (ω : ExOmega) :
    exStopping K hK ω = (ω.2 K).cast (Nat.max_eq_right hK) :=
  rfl

/-- Step-weighted stopping law `P(N_K = k) ∝ η_k β_k` on `Fin (max 1 K)`. -/
def exStopCoord (η β : ℕ → ℝ) (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k)
    (K : ℕ) : Measure (Fin (max 1 K)) :=
  stepWeightedMeasure (fun k ↦ η k * β k) (max 1 K)
    (fun k _ ↦ mul_nonneg (hη k).le (hβ k).le)
    (Finset.sum_pos (fun j _ ↦ mul_pos (hη j) (hβ j))
      (Finset.nonempty_range_iff.2 (by omega)))

/-- Probability-measure instance for `Papers.arxiv_2609_06580.exStopCoord`. -/
instance instIsProbabilityMeasureExStopCoord (η β : ℕ → ℝ) (hη : ∀ k, 0 < η k)
    (hβ : ∀ k, 0 < β k) (K : ℕ) :
    IsProbabilityMeasure (exStopCoord η β hη hβ K) :=
  ProbabilityTheory.instIsProbabilityMeasureStepWeightedMeasure ..

/-- Probability-measure property for `Papers.arxiv_2609_06580.exStopCoord`. -/
theorem isProbabilityMeasure_exStopCoord (η β : ℕ → ℝ) (hη : ∀ k, 0 < η k)
    (hβ : ∀ k, 0 < β k) (K : ℕ) :
    IsProbabilityMeasure (exStopCoord η β hη hβ K) :=
  instIsProbabilityMeasureExStopCoord η β hη hβ K

/-- Canonical product probability measure on `ExOmega` pairing countable i.i.d. `μGaussEx`
draws with independent step-weighted stopping measures for all horizons `K ≥ 1`. -/
def exMeasure (η β : ℕ → ℝ) (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k) : Measure ExOmega :=
  (Measure.infinitePi (fun _ : (ℕ × ℕ) ⊕ (ℕ × ℕ) ↦ μGaussEx)).prod
    (Measure.infinitePi (exStopCoord η β hη hβ))

/-- Definitional formula for `Papers.arxiv_2609_06580.exMeasure`. -/
theorem exMeasure_def (η β : ℕ → ℝ) (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k) :
    exMeasure η β hη hβ =
      (Measure.infinitePi (fun _ : (ℕ × ℕ) ⊕ (ℕ × ℕ) ↦ μGaussEx)).prod
        (Measure.infinitePi (exStopCoord η β hη hβ)) :=
  rfl

/-- Probability-measure instance for `Papers.arxiv_2609_06580.exMeasure`. -/
instance instIsProbabilityMeasureExMeasure (η β : ℕ → ℝ) (hη : ∀ k, 0 < η k)
    (hβ : ∀ k, 0 < β k) :
    IsProbabilityMeasure (exMeasure η β hη hβ) := by
  rw [exMeasure_def]
  infer_instance

private lemma isProbabilityMeasure_exMeasure (η β : ℕ → ℝ) (hη : ∀ k, 0 < η k)
    (hβ : ∀ k, 0 < β k) :
    IsProbabilityMeasure (exMeasure η β hη hβ) :=
  instIsProbabilityMeasureExMeasure η β hη hβ

private lemma measurable_exXi (Bf : ℕ → ℕ) (k : ℕ) (i : Fin (Bf k)) :
    Measurable (exXi (Bf := Bf) k i) :=
  (measurable_pi_apply (Sum.inl (k, i.1))).comp measurable_fst

private lemma measurable_exZeta (Bg : ℕ → ℕ) (k : ℕ) (j : Fin (Bg k)) :
    Measurable (exZeta (Bg := Bg) k j) :=
  (measurable_pi_apply (Sum.inr (k, j.1))).comp measurable_fst

private lemma measurable_exStopping (K : ℕ) (hK : 1 ≤ K) :
    Measurable (exStopping K hK) := by
  have heq : exStopping K hK =
      (fun x : Fin (max 1 K) ↦ x.cast (Nat.max_eq_right hK)) ∘
        (Function.eval K ∘ Prod.snd) := rfl
  rw [heq]
  exact measurable_of_countable _ |>.comp ((measurable_pi_apply K).comp measurable_snd)

private lemma exMeasure_map_xi (η β : ℕ → ℝ) (Bf : ℕ → ℕ)
    (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k) (k : ℕ) (i : Fin (Bf k)) :
    (exMeasure η β hη hβ).map (exXi (Bf := Bf) k i) = μGaussEx := by
  have := isProbabilityMeasure_μGaussEx
  have : ∀ K, IsProbabilityMeasure (exStopCoord η β hη hβ K) :=
    isProbabilityMeasure_exStopCoord η β hη hβ
  rw [exMeasure_def]
  have hf : (exXi (Bf := Bf) k i) = Function.eval (Sum.inl (k, i.1)) ∘ Prod.fst := rfl
  rw [hf, ← Measure.map_map (measurable_pi_apply _) measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul, Measure.infinitePi_map_eval]

private lemma exMeasure_map_zeta (η β : ℕ → ℝ) (Bg : ℕ → ℕ)
    (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k) (k : ℕ) (j : Fin (Bg k)) :
    (exMeasure η β hη hβ).map (exZeta (Bg := Bg) k j) = μGaussEx := by
  have := isProbabilityMeasure_μGaussEx
  have : ∀ K, IsProbabilityMeasure (exStopCoord η β hη hβ K) :=
    isProbabilityMeasure_exStopCoord η β hη hβ
  rw [exMeasure_def]
  have hf : (exZeta (Bg := Bg) k j) = Function.eval (Sum.inr (k, j.1)) ∘ Prod.fst := rfl
  rw [hf, ← Measure.map_map (measurable_pi_apply _) measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul, Measure.infinitePi_map_eval]

private lemma iIndepFun_sdbgdSample_exMeasure (η β : ℕ → ℝ) (Bf Bg : ℕ → ℕ)
    (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k) :
    iIndepFun (sdbgdSample (exXi (Bf := Bf)) (exZeta (Bg := Bg))) (exMeasure η β hη hβ) := by
  have := isProbabilityMeasure_μGaussEx
  have : ∀ K, IsProbabilityMeasure (exStopCoord η β hη hβ K) :=
    isProbabilityMeasure_exStopCoord η β hη hβ
  have := isProbabilityMeasure_exMeasure η β hη hβ
  let Idx := (ℕ × ℕ) ⊕ (ℕ × ℕ)
  let P0 : Measure (Idx → ExSpace) := Measure.infinitePi (fun _ : Idx ↦ μGaussEx)
  let emb : Idx → ExSpace → ExSpace ⊕ ExSpace :=
    fun s ↦ match s with | Sum.inl _ => Sum.inl | Sum.inr _ => Sum.inr
  have hemb_meas : ∀ s, Measurable (emb s) := fun s ↦ by
    cases s <;> [exact measurable_inl; exact measurable_inr]
  have hind0 : iIndepFun (fun s (f : Idx → ExSpace) ↦ emb s (f s)) P0 :=
    ProbabilityTheory.iIndepFun_infinitePi hemb_meas
  let idxMap : SdbgdSampleIndex Bf Bg → Idx :=
    Sum.elim (fun p ↦ Sum.inl (p.1, p.2.1)) (fun p ↦ Sum.inr (p.1, p.2.1))
  have hidx_inj : Function.Injective idxMap := by
    rintro (⟨k₁, i₁⟩ | ⟨k₁, j₁⟩) (⟨k₂, i₂⟩ | ⟨k₂, j₂⟩) h
    · obtain ⟨hk, hi⟩ := Prod.mk.inj (Sum.inl.inj h)
      subst hk
      exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext hi)))
    · cases h
    · cases h
    · obtain ⟨hk, hj⟩ := Prod.mk.inj (Sum.inr.inj h)
      subst hk
      exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hj)))
  have hind_sub :
      iIndepFun (fun s (f : Idx → ExSpace) ↦ emb (idxMap s) (f (idxMap s))) P0 :=
    hind0.precomp hidx_inj
  have hsamp_eq : sdbgdSample (exXi (Bf := Bf)) (exZeta (Bg := Bg)) =
      fun s ω ↦ emb (idxMap s) (ω.1 (idxMap s)) := by
    ext s ω
    rcases s with ⟨k, i⟩ | ⟨k, j⟩ <;> rfl
  have hsamp_meas :
      ∀ s : SdbgdSampleIndex Bf Bg,
        Measurable (fun f : Idx → ExSpace ↦ emb (idxMap s) (f (idxMap s))) :=
    fun s ↦ (hemb_meas (idxMap s)).comp (measurable_pi_apply (idxMap s))
  have hsamp_meas' :
      ∀ s, Measurable (sdbgdSample (exXi (Bf := Bf)) (exZeta (Bg := Bg)) s) := fun s ↦ by
    rw [hsamp_eq]
    exact (hsamp_meas s).comp measurable_fst
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hsamp_meas']
  have hmap_fst : (exMeasure η β hη hβ).map Prod.fst = P0 := by
    rw [exMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]
  have hpi : (fun p s ↦ sdbgdSample (exXi (Bf := Bf)) (exZeta (Bg := Bg)) s p) =
      (fun f s ↦ emb (idxMap s) (f (idxMap s))) ∘ Prod.fst := by
    ext p s
    rw [hsamp_eq]
    rfl
  rw [hpi, ← Measure.map_map (measurable_pi_iff.2 hsamp_meas) measurable_fst, hmap_fst,
    (iIndepFun_iff_map_fun_eq_infinitePi_map hsamp_meas).1 hind_sub]
  congrm Measure.infinitePi fun s ↦ ?_
  have hs_comp : sdbgdSample (exXi (Bf := Bf)) (exZeta (Bg := Bg)) s =
      (fun f ↦ emb (idxMap s) (f (idxMap s))) ∘ Prod.fst := by
    ext p
    rw [hsamp_eq]
    rfl
  rw [hs_comp, ← Measure.map_map (hsamp_meas s) measurable_fst, hmap_fst]

private lemma exMeasure_stopping_law (η β : ℕ → ℝ)
    (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k) (K : ℕ) (hK : 1 ≤ K) (k : Fin K) :
    (exMeasure η β hη hβ) {ω | exStopping K hK ω = k} =
      ENNReal.ofReal ((η k * β k) / ∑ j ∈ Finset.range K, η j * β j) := by
  have := isProbabilityMeasure_μGaussEx
  have : ∀ K', IsProbabilityMeasure (exStopCoord η β hη hβ K') :=
    isProbabilityMeasure_exStopCoord η β hη hβ
  let k' : Fin (max 1 K) := k.cast (Nat.max_eq_right hK).symm
  have hpre : {ω : ExOmega | exStopping K hK ω = k} =
      (Function.eval K ∘ Prod.snd) ⁻¹' ({k'} : Set (Fin (max 1 K))) := by
    ext ω
    simp [exStopping_def, Fin.ext_iff, k']
  have hmap_snd : (exMeasure η β hη hβ).map (Function.eval K ∘ Prod.snd) =
      exStopCoord η β hη hβ K := by
    rw [exMeasure_def, ← Measure.map_map (measurable_pi_apply K) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]
  rw [hpre, ← Measure.map_apply ((measurable_pi_apply K).comp measurable_snd)
    (measurableSet_singleton k'), hmap_snd, exStopCoord, stepWeightedMeasure_apply_singleton]
  simp [k', Nat.max_eq_right hK]

private lemma exStopping_indep_filtration (η β : ℕ → ℝ) (Bf Bg : ℕ → ℕ)
    (hη : ∀ k, 0 < η k) (hβ : ∀ k, 0 < β k) (K : ℕ) (hK : 1 ≤ K) :
    Indep (MeasurableSpace.comap (exStopping K hK) inferInstance)
      (sdbgdFiltration (exXi (Bf := Bf)) (exZeta (Bg := Bg))
        (measurable_exXi Bf) (measurable_exZeta Bg) K)
      (exMeasure η β hη hβ) := by
  have := isProbabilityMeasure_μGaussEx
  have : ∀ K', IsProbabilityMeasure (exStopCoord η β hη hβ K') :=
    isProbabilityMeasure_exStopCoord η β hη hβ
  have hY : Measurable (fun f : (K' : ℕ) → Fin (max 1 K') ↦
      (f K).cast (Nat.max_eq_right hK)) :=
    (measurable_of_countable (fun x : Fin (max 1 K) ↦ x.cast (Nat.max_eq_right hK))).comp
      (measurable_pi_apply K)
  have hind_fun : IndepFun (exStopping K hK) Prod.fst (exMeasure η β hη hβ) := by
    rw [exMeasure_def]
    exact (indepFun_prod (X := id)
      (Y := fun f : (K' : ℕ) → Fin (max 1 K') ↦ (f K).cast (Nat.max_eq_right hK))
      measurable_id hY).symm
  have hind_comap : Indep
      (MeasurableSpace.comap (exStopping K hK) inferInstance)
      (MeasurableSpace.comap Prod.fst inferInstance)
      (exMeasure η β hη hβ) :=
    (IndepFun_iff_Indep _ _ _).1 hind_fun
  refine indep_of_indep_of_le_right hind_comap ?_
  have hfst :
      Measurable[MeasurableSpace.comap (Prod.fst : ExOmega → _) inferInstance] Prod.fst :=
    Measurable.of_comap_le le_rfl
  refine TauCeti.Probability.blockSigma_le_iff.2 fun s _ ↦ ?_
  rcases s with ⟨l, i⟩ | ⟨l, j⟩
  · exact measurable_inl.comp
      ((measurable_pi_apply (Sum.inl (l, i.1) : (ℕ × ℕ) ⊕ (ℕ × ℕ))).comp hfst)
  · exact measurable_inr.comp
      ((measurable_pi_apply (Sum.inr (l, j.1) : (ℕ × ℕ) ⊕ (ℕ × ℕ))).comp hfst)

end ConcreteProbabilitySpace

/-! ### Joint non-vacuity instantiations -/

section JointNonVacuity

private lemma stronglyMeasurable_slice_grad_fStocEx {S : Set ExSpace}
    (hS : TopologicalSpace.IsSeparable S) :
    StronglyMeasurable (fun p : ↥S × ExSpace ↦ ∇ (fStocEx p.2) p.1.1) :=
  stronglyMeasurable_slice_of_continuous_of_stronglyMeasurable fStocEx
    continuous_grad_fStocEx stronglyMeasurable_grad_fStocEx hS

private lemma stronglyMeasurable_slice_grad_gStocEx {S : Set ExSpace}
    (hS : TopologicalSpace.IsSeparable S) :
    StronglyMeasurable (fun p : ↥S × ExSpace ↦ ∇ (gStocEx p.2) p.1.1) :=
  stronglyMeasurable_slice_of_continuous_of_stronglyMeasurable gStocEx
    continuous_grad_gStocEx stronglyMeasurable_grad_gStocEx hS

/-- **Joint Non-Vacuity of Stopping-Index Residual Bounds:** the 2D Gaussian example and
constructed product probability space `ExOmega` jointly satisfy all hypotheses of
`expected_norm_sq_grad_g_stopping_le` and `expected_norm_sq_dir_stopping_le_of_ratio_antitone` for
any constant valid schedule `0 < η ≤ 1 / 6`, `0 < β ≤ 1`, `0 < ρ`, `1 ≤ Bf, Bg`. -/
theorem ex_main_residual_bounds (K : ℕ) (hK : 1 ≤ K) {ηv βv ρv : ℝ}
    (hη_pos : 0 < ηv) (hη_le : ηv ≤ 1 / 6) (hβ_pos : 0 < βv) (hβ_le : βv ≤ 1)
    (hρ_pos : 0 < ρv) {Bfv Bgv : ℕ} (hBf1 : 1 ≤ Bfv) (hBg1 : 1 ≤ Bgv) :
    let P := exMeasure (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos)
    let x := sdbgdIterates fStocEx gStocEx (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
      (fun _ ↦ Bfv) (fun _ ↦ Bgv) (exXi (Bf := fun _ ↦ Bfv)) (exZeta (Bg := fun _ ↦ Bgv)) x₀Ex
    let N_K := exStopping K hK
    (∫ ω, ‖∇ gEx (x (N_K ω) ω)‖ ^ 2 ∂P ≤
        (8 * ηv * 1 / ∑ _ ∈ Finset.range K, ηv * βv) * deltaF fEx x₀Ex +
          ((16 * ηv * βv * 1 + 4) / ∑ _ ∈ Finset.range K, ηv * βv) * deltaG gEx x₀Ex +
          (2 * ∑ k ∈ Finset.range K,
            (ηv ^ 2 * 1 * sdbgdStepR 1 1 1 (1 / 2) (1 / 2)
                (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv) (fun _ ↦ Bfv) (fun _ ↦ Bgv) k +
              ηv * sdbgdStepCg 1 1 (1 / 2) (1 / 2)
                (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv) (fun _ ↦ Bfv) (fun _ ↦ Bgv) k)) /
            ∑ _ ∈ Finset.range K, ηv * βv) ∧
      (∫ ω, ‖sdbgdAnalysisDir fEx gEx (fun _ ↦ βv) (fun _ ↦ ρv) x (N_K ω) ω‖ ^ 2 ∂P ≤
        (4 * βv / ∑ _ ∈ Finset.range K, ηv * βv) * deltaF fEx x₀Ex +
          ((8 * βv ^ 2 * 1 + βv / ηv) / (1 * ∑ _ ∈ Finset.range K, ηv * βv)) * deltaG gEx x₀Ex +
          (∑ k ∈ Finset.range K,
            ηv * βv * sdbgdStepR 1 1 1 (1 / 2) (1 / 2)
              (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv) (fun _ ↦ Bfv) (fun _ ↦ Bgv) k) /
            ∑ _ ∈ Finset.range K, ηv * βv) := by
  have hη_bd : ∀ k < K, (fun _ : ℕ ↦ ηv) k ≤ 1 / (2 * ((1 : ℝ) + 2 * 1)) := fun _ _ ↦ by
    simpa only [show (1 : ℝ) / (2 * (1 + 2 * 1)) = 1 / 6 by norm_num] using hη_le
  refine ⟨?_, ?_⟩
  · exact expected_norm_sq_grad_g_stopping_le isBilevelProblem_ex hasSmoothBoundedVariance_ex
      stronglyMeasurable_slice_grad_fStocEx stronglyMeasurable_slice_grad_gStocEx
      (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos) (fun _ ↦ hρ_pos) (fun _ ↦ hBf1) (fun _ ↦ hBg1)
      (measurable_exXi (fun _ ↦ Bfv)) (measurable_exZeta (fun _ ↦ Bgv))
      (exMeasure_map_xi (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ Bfv) (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos))
      (exMeasure_map_zeta (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ Bgv) (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos))
      (iIndepFun_sdbgdSample_exMeasure (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ Bfv) (fun _ ↦ Bgv)
        (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos))
      x₀Ex hK hη_bd (fun _ _ ↦ hβ_le) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
      (measurable_exStopping K hK)
      (exMeasure_stopping_law (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos) K hK)
      (exStopping_indep_filtration (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ Bfv) (fun _ ↦ Bgv)
        (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos) K hK)
  · exact expected_norm_sq_dir_stopping_le_of_ratio_antitone isBilevelProblem_ex
      hasSmoothBoundedVariance_ex
      stronglyMeasurable_slice_grad_fStocEx stronglyMeasurable_slice_grad_gStocEx
      (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos) (fun _ ↦ hρ_pos) (fun _ ↦ hBf1) (fun _ ↦ hBg1)
      (measurable_exXi (fun _ ↦ Bfv)) (measurable_exZeta (fun _ ↦ Bgv))
      (exMeasure_map_xi (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ Bfv) (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos))
      (exMeasure_map_zeta (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ Bgv) (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos))
      (iIndepFun_sdbgdSample_exMeasure (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ Bfv) (fun _ ↦ Bgv)
        (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos))
      x₀Ex hK hη_bd (fun _ _ ↦ hβ_le) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
      (measurable_exStopping K hK)
      (exMeasure_stopping_law (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos) K hK)
      (exStopping_indep_filtration (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ Bfv) (fun _ ↦ Bgv)
        (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos) K hK)

/-- **Joint Non-Vacuity of Horizon-Dependent Rates (Part 1):** concrete
`O(K^{-1/2})` rates for the 2D Gaussian example with `a = 1 / 4` on `ExOmega`. -/
theorem ex_horizonDependent_rates :
    ∃ Cd Cg : ℝ, 0 ≤ Cd ∧ 0 ≤ Cg ∧
      ∀ (K : ℕ) (hK : 1 ≤ K),
        let ηv : ℝ := (1 / 20 : ℝ) * (K : ℝ) ^ (-1 / 4 : ℝ)
        let βv : ℝ := (1 / 16000 : ℝ) * ηv ^ (-3 : ℝ) * (K : ℝ) ^ (-1 : ℝ)
        let ρv : ℝ := (1 / 400 : ℝ) * ηv ^ (-2 : ℝ) * (K : ℝ) ^ (-2 : ℝ)
        let Bfv : ℕ := Nat.ceil (160000 * ηv ^ (4 : ℝ) * (K : ℝ) ^ (2 : ℝ))
        let Bgv : ℕ := Nat.ceil ((1 / 400 : ℝ) * ηv ^ (6 : ℝ) * (K : ℝ) ^ (4 : ℝ))
        have hη_pos : 0 < ηv := by positivity
        have hβ_pos : 0 < βv := by positivity
        let P := exMeasure (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos)
        let x := sdbgdIterates fStocEx gStocEx (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
          (fun _ ↦ Bfv) (fun _ ↦ Bgv)
          (exXi (Bf := fun _ ↦ Bfv)) (exZeta (Bg := fun _ ↦ Bgv)) x₀Ex
        let N_K := exStopping K hK
        (∫ ω, ‖sdbgdAnalysisDir fEx gEx (fun _ ↦ βv) (fun _ ↦ ρv) x (N_K ω) ω‖ ^ 2 ∂P ≤
            Cd * (K : ℝ) ^ (2 * (1 / 4 : ℝ) - 1)) ∧
          (∫ ω, ‖∇ gEx (x (N_K ω) ω)‖ ^ 2 ∂P ≤ Cg * (K : ℝ) ^ (-2 * (1 / 4 : ℝ))) := by
  obtain ⟨Cd, Cg, hCd, hCg, hrates⟩ := horizonDependent_rates (Ω := ExOmega)
    (μξ := μGaussEx) (μζ := μGaussEx) (f := fEx) (g := gEx) (fStoc := fStocEx) (gStoc := gStocEx)
    isBilevelProblem_ex hasSmoothBoundedVariance_ex
    stronglyMeasurable_slice_grad_fStocEx stronglyMeasurable_slice_grad_gStocEx
    x₀Ex (a := 1 / 4) (cη := 1 / 20) (cβ := 1 / 16000) (cρ := 1 / 400)
    (cBf := 160000) (cBg := 1 / 400)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨Cd, Cg, hCd, hCg, fun K hK ↦ ?_⟩
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < K := zero_lt_one.trans_le hK1
  let ηv : ℝ := (1 / 20 : ℝ) * (K : ℝ) ^ (-1 / 4 : ℝ)
  let βv : ℝ := (1 / 16000 : ℝ) * ηv ^ (-3 : ℝ) * (K : ℝ) ^ (-1 : ℝ)
  let ρv : ℝ := (1 / 400 : ℝ) * ηv ^ (-2 : ℝ) * (K : ℝ) ^ (-2 : ℝ)
  let Bfv : ℕ := Nat.ceil (160000 * ηv ^ (4 : ℝ) * (K : ℝ) ^ (2 : ℝ))
  let Bgv : ℕ := Nat.ceil ((1 / 400 : ℝ) * ηv ^ (6 : ℝ) * (K : ℝ) ^ (4 : ℝ))
  have hη_pos : 0 < ηv := by positivity
  have hβ_pos : 0 < βv := by positivity
  have hη_rpow : ηv = (1 / 20 : ℝ) * (K : ℝ) ^ (-(1 / 4 : ℝ)) := by
    dsimp only [ηv]; congr 2; norm_num
  have hids := power_param_identities (a := 1 / 4) (cη := 1 / 20) (cβ := 1 / 16000)
    (cρ := 1 / 400) (cBf := 160000) (cBg := 1 / 400) (by norm_num) hK_pos hη_rpow rfl rfl
  have hη_le : ηv ≤ 1 / (2 * ((1 : ℝ) + 2 * 1)) := by
    have hpow : (K : ℝ) ^ (-1 / 4 : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one hK1 (by norm_num)
    dsimp only [ηv]
    nlinarith
  have hβ_le : βv ≤ 1 := by
    have hpow : (K : ℝ) ^ (3 * (1 / 4 : ℝ) - 1) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one hK1 (by norm_num)
    have hcoeff : ((1 / 16000 : ℝ) / (1 / 20 : ℝ) ^ 3) = 1 / 2 := by norm_num
    dsimp only [βv]
    rw [hids.1, hcoeff]
    nlinarith
  have hBf_pos : 0 < 160000 * ηv ^ (4 : ℝ) * (K : ℝ) ^ (2 : ℝ) := by positivity
  have hBg_pos : 0 < (1 / 400 : ℝ) * ηv ^ (6 : ℝ) * (K : ℝ) ^ (4 : ℝ) := by positivity
  have hBf1 : 1 ≤ Bfv := Nat.succ_le_of_lt (Nat.ceil_pos.2 hBf_pos)
  have hBg1 : 1 ≤ Bgv := Nat.succ_le_of_lt (Nat.ceil_pos.2 hBg_pos)
  let η : ℕ → ℝ := fun _ ↦ ηv
  let β : ℕ → ℝ := fun _ ↦ βv
  let Bf : ℕ → ℕ := fun _ ↦ Bfv
  let Bg : ℕ → ℕ := fun _ ↦ Bgv
  let P := exMeasure η β (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos)
  exact hrates P K hK ηv βv ρv Bfv Bgv hη_rpow hη_le rfl hβ_le rfl
    hBf1 hBg1 (Nat.le_ceil _) (Nat.le_ceil _)
    (exXi (Bf := Bf)) (exZeta (Bg := Bg))
    (measurable_exXi Bf) (measurable_exZeta Bg)
    (exMeasure_map_xi η β Bf (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos))
    (exMeasure_map_zeta η β Bg (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos))
    (iIndepFun_sdbgdSample_exMeasure η β Bf Bg (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos))
    (exStopping K hK) (measurable_exStopping K hK)
    (exMeasure_stopping_law η β (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos) K hK)
    (exStopping_indep_filtration η β Bf Bg (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos) K hK)

/-- Concrete anytime step-size `η_k = 0.05 (k + 1)^{-1/4}` for the 2D Gaussian experiment. -/
def exAnytimeEta (k : ℕ) : ℝ :=
  (1 / 20 : ℝ) * ((k : ℝ) + 1) ^ (-1 / 4 : ℝ)

/-- Definitional formula for `Papers.arxiv_2609_06580.exAnytimeEta`. -/
theorem exAnytimeEta_def (k : ℕ) :
    exAnytimeEta k = (1 / 20 : ℝ) * ((k : ℝ) + 1) ^ (-1 / 4 : ℝ) :=
  rfl

/-- Strict positivity of `Papers.arxiv_2609_06580.exAnytimeEta`. -/
theorem exAnytimeEta_pos (k : ℕ) : 0 < exAnytimeEta k := by
  rw [exAnytimeEta_def]
  positivity

/-- Concrete anytime barrier `β_k = 0.5 (k + 1)^{-1/4}` for the 2D Gaussian experiment. -/
def exAnytimeBeta (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ((k : ℝ) + 1) ^ (-1 / 4 : ℝ)

/-- Definitional formula for `Papers.arxiv_2609_06580.exAnytimeBeta`. -/
theorem exAnytimeBeta_def (k : ℕ) :
    exAnytimeBeta k = (1 / 2 : ℝ) * ((k : ℝ) + 1) ^ (-1 / 4 : ℝ) :=
  rfl

/-- Strict positivity of `Papers.arxiv_2609_06580.exAnytimeBeta`. -/
theorem exAnytimeBeta_pos (k : ℕ) : 0 < exAnytimeBeta k := by
  rw [exAnytimeBeta_def]
  positivity

/-- Concrete anytime regularization `ρ_k = (k + 1)^{-3/2}` for the 2D Gaussian experiment. -/
def exAnytimeRho (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ (-3 / 2 : ℝ)

/-- Definitional formula for `Papers.arxiv_2609_06580.exAnytimeRho`. -/
theorem exAnytimeRho_def (k : ℕ) :
    exAnytimeRho k = ((k : ℝ) + 1) ^ (-3 / 2 : ℝ) :=
  rfl

/-- Concrete anytime upper-level batch size `B_{f,k} = k + 1` for the 2D Gaussian experiment. -/
def exAnytimeBf (k : ℕ) : ℕ :=
  Nat.floor ((k : ℝ) + 1)

/-- Definitional formula for `Papers.arxiv_2609_06580.exAnytimeBf`. -/
theorem exAnytimeBf_def (k : ℕ) : exAnytimeBf k = Nat.floor ((k : ℝ) + 1) :=
  rfl

/-- Concrete anytime lower-level batch size `B_{g,k} = ⌊(k + 1)^{5/2}⌋` for the 2D Gaussian
experiment. -/
def exAnytimeBg (k : ℕ) : ℕ :=
  Nat.floor (((k : ℝ) + 1) ^ (5 / 2 : ℝ))

/-- Definitional formula for `Papers.arxiv_2609_06580.exAnytimeBg`. -/
theorem exAnytimeBg_def (k : ℕ) : exAnytimeBg k = Nat.floor (((k : ℝ) + 1) ^ (5 / 2 : ℝ)) :=
  rfl

private lemma ex_table2_schedule_hypotheses :
    let cη : ℝ := 1 / 20
    let cβ : ℝ := 1 / 16000
    let cρ : ℝ := 1 / 400
    let cBf : ℝ := 160000
    let cBg : ℝ := 1 / 800
    (∀ k, exAnytimeEta k = cη * ((k : ℝ) + 1) ^ (-(1 / 4 : ℝ))) ∧
      (cη ≤ 1 / (2 * ((1 : ℝ) + 2 * 1))) ∧
      (∀ k, exAnytimeBeta k = cβ * (exAnytimeEta k) ^ (-3 : ℝ) * ((k : ℝ) + 1) ^ (-1 : ℝ)) ∧
      (cβ / cη ^ 3 ≤ 1) ∧
      (∀ k, exAnytimeRho k = cρ * (exAnytimeEta k) ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ (-2 : ℝ)) ∧
      (∀ k, 1 ≤ exAnytimeBf k) ∧
      (∀ k, 1 ≤ exAnytimeBg k) ∧
      (∀ k, cBf * (exAnytimeEta k) ^ (4 : ℝ) * ((k : ℝ) + 1) ^ (2 : ℝ) ≤ exAnytimeBf k) ∧
      (∀ k, cBg * max ((exAnytimeEta k) ^ (-2 : ℝ))
        ((exAnytimeEta k) ^ (6 : ℝ) * ((k : ℝ) + 1) ^ (4 : ℝ)) ≤ exAnytimeBg k) := by
  let cη : ℝ := 1 / 20
  let cβ : ℝ := 1 / 16000
  let cρ : ℝ := 1 / 400
  let cBf : ℝ := 160000
  let cBg : ℝ := 1 / 800
  have hη_eq : ∀ k, exAnytimeEta k = cη * ((k : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := fun k ↦ by
    rw [exAnytimeEta_def]; congr 2; norm_num
  have hη_le0 : cη ≤ 1 / (2 * ((1 : ℝ) + 2 * 1)) := by dsimp only [cη]; norm_num
  have hβ_eq : ∀ k, exAnytimeBeta k =
      cβ * (exAnytimeEta k) ^ (-3 : ℝ) * ((k : ℝ) + 1) ^ (-1 : ℝ) := fun k ↦ by
    have ht_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [exAnytimeBeta_def, exAnytimeEta_def,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le]
    have hcoeff : cβ * (1 / 20 : ℝ) ^ (-3 : ℝ) = 1 / 2 := by
      dsimp only [cβ]; norm_num [Real.rpow_neg]
    have hexp : (-1 / 4 : ℝ) * -3 + -1 = (-1 / 4 : ℝ) := by norm_num
    calc
      (1 / 2 : ℝ) * ((k : ℝ) + 1) ^ (-1 / 4 : ℝ)
          = (cβ * (1 / 20 : ℝ) ^ (-3 : ℝ)) *
              (((k : ℝ) + 1) ^ ((-1 / 4 : ℝ) * -3) * ((k : ℝ) + 1) ^ (-1 : ℝ)) := by
            rw [hcoeff, ← Real.rpow_add ht_pos, hexp]
      _ = cβ * ((1 / 20 : ℝ) ^ (-3 : ℝ) * ((k : ℝ) + 1) ^ ((-1 / 4 : ℝ) * -3)) *
            ((k : ℝ) + 1) ^ (-1 : ℝ) := by ring
  have hβ_le0 : cβ / cη ^ 3 ≤ 1 := by dsimp only [cβ, cη]; norm_num
  have hρ_eq : ∀ k, exAnytimeRho k =
      cρ * (exAnytimeEta k) ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ (-2 : ℝ) := fun k ↦ by
    have ht_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [exAnytimeRho_def, exAnytimeEta_def,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_mul ht_pos.le]
    have hcoeff : cρ * (1 / 20 : ℝ) ^ (-2 : ℝ) = 1 := by
      dsimp only [cρ]; norm_num [Real.rpow_neg]
    have hexp : (-1 / 4 : ℝ) * -2 + -2 = (-3 / 2 : ℝ) := by norm_num
    calc
      ((k : ℝ) + 1) ^ (-3 / 2 : ℝ)
          = (cρ * (1 / 20 : ℝ) ^ (-2 : ℝ)) *
              (((k : ℝ) + 1) ^ ((-1 / 4 : ℝ) * -2) * ((k : ℝ) + 1) ^ (-2 : ℝ)) := by
            rw [hcoeff, one_mul, ← Real.rpow_add ht_pos, hexp]
      _ = cρ * ((1 / 20 : ℝ) ^ (-2 : ℝ) * ((k : ℝ) + 1) ^ ((-1 / 4 : ℝ) * -2)) *
            ((k : ℝ) + 1) ^ (-2 : ℝ) := by ring
  have hBf1 : ∀ k, 1 ≤ exAnytimeBf k := fun k ↦ by
    rw [exAnytimeBf_def]
    exact Nat.le_floor (by exact_mod_cast Nat.succ_pos k)
  have hBg1 : ∀ k, 1 ≤ exAnytimeBg k := fun k ↦ by
    rw [exAnytimeBg_def]
    refine Nat.le_floor ?_
    have ht1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    simpa only [Nat.cast_one, Real.one_rpow] using Real.rpow_le_rpow zero_le_one ht1 (by norm_num)
  have hBf_ge : ∀ k, cBf * (exAnytimeEta k) ^ (4 : ℝ) * ((k : ℝ) + 1) ^ (2 : ℝ) ≤ exAnytimeBf k :=
      fun k ↦ by
    have ht_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfl : (exAnytimeBf k : ℝ) = (k : ℝ) + 1 := by
      rw [exAnytimeBf_def]
      exact_mod_cast Nat.floor_natCast (k + 1)
    rw [hfl, exAnytimeEta_def, Real.mul_rpow (by positivity) (Real.rpow_nonneg ht_pos.le _),
      ← Real.rpow_mul ht_pos.le]
    have hcoeff : cBf * (1 / 20 : ℝ) ^ (4 : ℝ) = 1 := by dsimp only [cBf]; norm_num
    have hexp : (-1 / 4 : ℝ) * 4 + 2 = 1 := by norm_num
    rw [mul_assoc cBf _ _, mul_assoc _ _ (((k : ℝ) + 1) ^ (2 : ℝ)), ← mul_assoc cBf _ _,
      hcoeff, one_mul, ← Real.rpow_add ht_pos, hexp, Real.rpow_one]
  have hBg_ge : ∀ k, cBg * max ((exAnytimeEta k) ^ (-2 : ℝ))
      ((exAnytimeEta k) ^ (6 : ℝ) * ((k : ℝ) + 1) ^ (4 : ℝ)) ≤ exAnytimeBg k := fun k ↦ by
    have ht1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have ht_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hbranch1 : (exAnytimeEta k) ^ (-2 : ℝ) ≤ 400 * ((k : ℝ) + 1) ^ (5 / 2 : ℝ) := by
      rw [exAnytimeEta_def, Real.mul_rpow (by positivity) (Real.rpow_nonneg ht_pos.le _),
        ← Real.rpow_mul ht_pos.le]
      have hcoeff : (1 / 20 : ℝ) ^ (-2 : ℝ) = 400 := by norm_num [Real.rpow_neg]
      rw [hcoeff, show (-1 / 4 : ℝ) * -2 = 1 / 2 by norm_num]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)) (by norm_num)
    have hbranch2 : (exAnytimeEta k) ^ (6 : ℝ) * ((k : ℝ) + 1) ^ (4 : ℝ) ≤
        400 * ((k : ℝ) + 1) ^ (5 / 2 : ℝ) := by
      rw [exAnytimeEta_def, Real.mul_rpow (by positivity) (Real.rpow_nonneg ht_pos.le _),
        ← Real.rpow_mul ht_pos.le, mul_assoc, ← Real.rpow_add ht_pos,
        show (-1 / 4 : ℝ) * 6 + 4 = 5 / 2 by norm_num]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht_pos.le _)
      norm_num
    have hmax : max ((exAnytimeEta k) ^ (-2 : ℝ))
        ((exAnytimeEta k) ^ (6 : ℝ) * ((k : ℝ) + 1) ^ (4 : ℝ)) ≤
        400 * ((k : ℝ) + 1) ^ (5 / 2 : ℝ) :=
      max_le hbranch1 hbranch2
    have hfl1 : (1 : ℝ) ≤ (exAnytimeBg k : ℝ) := by exact_mod_cast hBg1 k
    have hfl_lt : ((k : ℝ) + 1) ^ (5 / 2 : ℝ) < (exAnytimeBg k : ℝ) + 1 := by
      rw [exAnytimeBg_def]
      exact Nat.lt_floor_add_one _
    have hpow_le : ((k : ℝ) + 1) ^ (5 / 2 : ℝ) ≤ 2 * (exAnytimeBg k : ℝ) := by linarith
    have h1 : cBg * max ((exAnytimeEta k) ^ (-2 : ℝ))
        ((exAnytimeEta k) ^ (6 : ℝ) * ((k : ℝ) + 1) ^ (4 : ℝ)) ≤
        (1 / 2 : ℝ) * ((k : ℝ) + 1) ^ (5 / 2 : ℝ) := by
      calc cBg * max ((exAnytimeEta k) ^ (-2 : ℝ))
            ((exAnytimeEta k) ^ (6 : ℝ) * ((k : ℝ) + 1) ^ (4 : ℝ))
          ≤ cBg * (400 * ((k : ℝ) + 1) ^ (5 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hmax (by norm_num [cBg])
        _ = (1 / 2 : ℝ) * ((k : ℝ) + 1) ^ (5 / 2 : ℝ) := by
            dsimp only [cBg]; ring
    exact h1.trans (by linarith)
  exact ⟨hη_eq, hη_le0, hβ_eq, hβ_le0, hρ_eq, hBf1, hBg1, hBf_ge, hBg_ge⟩

/-- **Joint Non-Vacuity of Anytime Rates (Part 2, Concrete Experiment Schedule):**
the concrete anytime schedule (`a = 1 / 4`) on `ExOmega` satisfies all hypotheses of
`anytime_rates_dir_of_quarter_le` and `anytime_rates_grad_g`, yielding explicit
`O(K^{-1/2} * log K)` bounds for all `K ≥ 2` on a single probability space. -/
theorem ex_table2_anytime_rates :
    ∃ Cd Cg : ℝ, 0 ≤ Cd ∧ 0 ≤ Cg ∧
      ∀ (K : ℕ) (hK : 2 ≤ K),
        let P := exMeasure exAnytimeEta exAnytimeBeta exAnytimeEta_pos exAnytimeBeta_pos
        let x := sdbgdIterates fStocEx gStocEx exAnytimeEta exAnytimeBeta exAnytimeRho
          exAnytimeBf exAnytimeBg (exXi (Bf := exAnytimeBf))
          (exZeta (Bg := exAnytimeBg)) x₀Ex
        let N_K := exStopping K (by omega)
        (∫ ω, ‖sdbgdAnalysisDir fEx gEx exAnytimeBeta exAnytimeRho x (N_K ω) ω‖ ^ 2 ∂P ≤
            Cd * ((K : ℝ) ^ (2 * (1 / 4 : ℝ) - 1) * Real.log K)) ∧
          (∫ ω, ‖∇ gEx (x (N_K ω) ω)‖ ^ 2 ∂P ≤
            Cg * ((K : ℝ) ^ (-2 * (1 / 4 : ℝ)) * Real.log K)) := by
  obtain ⟨hη_eq, hη_le0, hβ_eq, hβ_le0, hρ_eq, hBf1, hBg1, hBf_ge, hBg_ge⟩ :=
    ex_table2_schedule_hypotheses
  obtain ⟨Cd, hCd, hrates_dir⟩ := anytime_rates_dir_of_quarter_le
    (P := exMeasure exAnytimeEta exAnytimeBeta exAnytimeEta_pos exAnytimeBeta_pos)
    isBilevelProblem_ex hasSmoothBoundedVariance_ex
    stronglyMeasurable_slice_grad_fStocEx stronglyMeasurable_slice_grad_gStocEx
    (measurable_exXi exAnytimeBf) (measurable_exZeta exAnytimeBg)
    (exMeasure_map_xi exAnytimeEta exAnytimeBeta exAnytimeBf exAnytimeEta_pos exAnytimeBeta_pos)
    (exMeasure_map_zeta exAnytimeEta exAnytimeBeta exAnytimeBg exAnytimeEta_pos exAnytimeBeta_pos)
    (iIndepFun_sdbgdSample_exMeasure exAnytimeEta exAnytimeBeta exAnytimeBf exAnytimeBg
      exAnytimeEta_pos exAnytimeBeta_pos)
    x₀Ex (a := 1 / 4) (cη := 1 / 20) (cβ := 1 / 16000) (cρ := 1 / 400)
    (cBf := 160000) (cBg := 1 / 800)
    (le_refl _) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hη_eq hη_le0 hβ_eq hβ_le0 hρ_eq hBf1 hBg1 hBf_ge hBg_ge
  obtain ⟨Cg, hCg, hrates_grad⟩ := anytime_rates_grad_g
    (P := exMeasure exAnytimeEta exAnytimeBeta exAnytimeEta_pos exAnytimeBeta_pos)
    isBilevelProblem_ex hasSmoothBoundedVariance_ex
    stronglyMeasurable_slice_grad_fStocEx stronglyMeasurable_slice_grad_gStocEx
    (measurable_exXi exAnytimeBf) (measurable_exZeta exAnytimeBg)
    (exMeasure_map_xi exAnytimeEta exAnytimeBeta exAnytimeBf exAnytimeEta_pos exAnytimeBeta_pos)
    (exMeasure_map_zeta exAnytimeEta exAnytimeBeta exAnytimeBg exAnytimeEta_pos exAnytimeBeta_pos)
    (iIndepFun_sdbgdSample_exMeasure exAnytimeEta exAnytimeBeta exAnytimeBf exAnytimeBg
      exAnytimeEta_pos exAnytimeBeta_pos)
    x₀Ex (a := 1 / 4) (cη := 1 / 20) (cβ := 1 / 16000) (cρ := 1 / 400)
    (cBf := 160000) (cBg := 1 / 800)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    hη_eq hη_le0 hβ_eq hβ_le0 hρ_eq hBf1 hBg1 hBf_ge hBg_ge
  refine ⟨Cd, Cg, hCd, hCg, fun K hK ↦ ⟨?_, ?_⟩⟩
  · exact hrates_dir K hK (exStopping K (by omega))
      (measurable_exStopping K (by omega))
      (exMeasure_stopping_law exAnytimeEta exAnytimeBeta exAnytimeEta_pos exAnytimeBeta_pos
        K (by omega))
      (exStopping_indep_filtration exAnytimeEta exAnytimeBeta exAnytimeBf exAnytimeBg
        exAnytimeEta_pos exAnytimeBeta_pos K (by omega))
  · exact hrates_grad K hK (exStopping K (by omega))
      (measurable_exStopping K (by omega))
      (exMeasure_stopping_law exAnytimeEta exAnytimeBeta exAnytimeEta_pos exAnytimeBeta_pos
        K (by omega))
      (exStopping_indep_filtration exAnytimeEta exAnytimeBeta exAnytimeBf exAnytimeBg
        exAnytimeEta_pos exAnytimeBeta_pos K (by omega))

/-- **Joint Non-Vacuity of Anytime `Asymptotics.IsBigO` Rates (Part 2):**
under the concrete anytime schedule on `ExOmega`, both expected residuals are
`O(K^{-1/2} * log K)` as `K → ∞`. -/
theorem ex_table2_anytime_isBigO :
    let P := exMeasure exAnytimeEta exAnytimeBeta exAnytimeEta_pos exAnytimeBeta_pos
    let x := sdbgdIterates fStocEx gStocEx exAnytimeEta exAnytimeBeta exAnytimeRho
      exAnytimeBf exAnytimeBg (exXi (Bf := exAnytimeBf))
      (exZeta (Bg := exAnytimeBg)) x₀Ex
    let N : ℕ → ExOmega → ℕ :=
      fun K ω ↦ if hK : 1 ≤ K then (exStopping K hK ω).1 else 0
    ((fun K : ℕ ↦ ∫ ω, ‖sdbgdAnalysisDir fEx gEx exAnytimeBeta exAnytimeRho x (N K ω) ω‖ ^ 2 ∂P)
        =O[atTop] fun K : ℕ ↦ (K : ℝ) ^ (2 * (1 / 4 : ℝ) - 1) * Real.log K) ∧
      ((fun K : ℕ ↦ ∫ ω, ‖∇ gEx (x (N K ω) ω)‖ ^ 2 ∂P) =O[atTop]
        fun K : ℕ ↦ (K : ℝ) ^ (-2 * (1 / 4 : ℝ)) * Real.log K) := by
  obtain ⟨hη_eq, hη_le0, hβ_eq, hβ_le0, hρ_eq, hBf1, hBg1, hBf_ge, hBg_ge⟩ :=
    ex_table2_schedule_hypotheses
  let N : ℕ → ExOmega → ℕ :=
    fun K ω ↦ if hK : 1 ≤ K then (exStopping K hK ω).1 else 0
  have hN : ∀ K, 1 ≤ K → Measurable (N K) := fun K hK ↦ by
    have heq : N K = fun ω ↦ (exStopping K hK ω).1 := by
      ext ω; simp [N, hK]
    rw [heq]
    exact measurable_of_countable _ |>.comp (measurable_exStopping K hK)
  have hN_lt : ∀ K, 1 ≤ K → ∀ ω, N K ω < K := fun K hK ω ↦ by
    simp [N, hK]
  have hN_law : ∀ K (hK : 1 ≤ K) (k : Fin K),
      (exMeasure exAnytimeEta exAnytimeBeta exAnytimeEta_pos exAnytimeBeta_pos)
          {ω | N K ω = k.1} =
        ENNReal.ofReal ((exAnytimeEta k * exAnytimeBeta k) /
          ∑ j ∈ Finset.range K, exAnytimeEta j * exAnytimeBeta j) := fun K hK k ↦ by
    have hset : {ω | N K ω = k.1} = {ω | exStopping K hK ω = k} := by
      ext ω; simp [N, hK, Fin.ext_iff]
    rw [hset]
    exact exMeasure_stopping_law exAnytimeEta exAnytimeBeta exAnytimeEta_pos exAnytimeBeta_pos
      K hK k
  have hN_indep : ∀ K, 1 ≤ K →
      Indep (MeasurableSpace.comap (N K) inferInstance)
        (sdbgdFiltration (exXi (Bf := exAnytimeBf)) (exZeta (Bg := exAnytimeBg))
          (measurable_exXi exAnytimeBf) (measurable_exZeta exAnytimeBg) K)
        (exMeasure exAnytimeEta exAnytimeBeta exAnytimeEta_pos exAnytimeBeta_pos) := fun K hK ↦ by
    refine indep_of_indep_of_le_left
      (exStopping_indep_filtration exAnytimeEta exAnytimeBeta exAnytimeBf exAnytimeBg
        exAnytimeEta_pos exAnytimeBeta_pos K hK) ?_
    rintro _ ⟨t, _, rfl⟩
    refine ⟨{k : Fin K | k.1 ∈ t}, MeasurableSet.of_discrete, ?_⟩
    ext ω
    simp [N, hK]
  exact ⟨anytime_isBigO_dir_of_quarter_le isBilevelProblem_ex hasSmoothBoundedVariance_ex
      stronglyMeasurable_slice_grad_fStocEx stronglyMeasurable_slice_grad_gStocEx
      (measurable_exXi exAnytimeBf) (measurable_exZeta exAnytimeBg)
      (exMeasure_map_xi exAnytimeEta exAnytimeBeta exAnytimeBf exAnytimeEta_pos exAnytimeBeta_pos)
      (exMeasure_map_zeta exAnytimeEta exAnytimeBeta exAnytimeBg exAnytimeEta_pos exAnytimeBeta_pos)
      (iIndepFun_sdbgdSample_exMeasure exAnytimeEta exAnytimeBeta exAnytimeBf exAnytimeBg
        exAnytimeEta_pos exAnytimeBeta_pos)
      x₀Ex (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hη_eq hη_le0 hβ_eq hβ_le0 hρ_eq hBf1 hBg1 hBf_ge hBg_ge N hN hN_lt hN_law hN_indep
      (le_refl _) (by norm_num),
    anytime_isBigO_grad_g isBilevelProblem_ex hasSmoothBoundedVariance_ex
      stronglyMeasurable_slice_grad_fStocEx stronglyMeasurable_slice_grad_gStocEx
      (measurable_exXi exAnytimeBf) (measurable_exZeta exAnytimeBg)
      (exMeasure_map_xi exAnytimeEta exAnytimeBeta exAnytimeBf exAnytimeEta_pos exAnytimeBeta_pos)
      (exMeasure_map_zeta exAnytimeEta exAnytimeBeta exAnytimeBg exAnytimeEta_pos exAnytimeBeta_pos)
      (iIndepFun_sdbgdSample_exMeasure exAnytimeEta exAnytimeBeta exAnytimeBf exAnytimeBg
        exAnytimeEta_pos exAnytimeBeta_pos)
      x₀Ex (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hη_eq hη_le0 hβ_eq hβ_le0 hρ_eq hBf1 hBg1 hBf_ge hBg_ge N hN hN_lt hN_law hN_indep
      (by norm_num) (by norm_num)⟩

/-- **Joint Non-Vacuity of Oracle Complexity:** for the 2D Gaussian example, there exist constants
`Kmin ≥ 1` and `C_K ≥ 0` such that for every `ε > 0` and every `K ≥ max Kmin (C_K ε⁻²)`,
executing the `a = 1 / 4` schedule on `ExOmega` achieves expected residuals `≤ ε / 2`, exhibits an
`(ε, ε)`-stationary outcome `ω : ExOmega`, and satisfies the `O(K^2)` / `O(K^{7/2})` oracle
bounds. -/
theorem ex_oracleComplexity_nonasymptotic :
    ∃ (Kmin : ℕ) (C_K : ℝ), 1 ≤ Kmin ∧ 0 ≤ C_K ∧
      ∀ (ε : ℝ), 0 < ε → ∀ (K : ℕ) (hK1 : 1 ≤ K), Kmin ≤ K → C_K * ε ^ (-2 : ℝ) ≤ K →
        let ηv : ℝ := (1 / 20 : ℝ) * (K : ℝ) ^ (-1 / 4 : ℝ)
        let βv : ℝ := (1 / 16000 : ℝ) * ηv ^ (-3 : ℝ) * (K : ℝ) ^ (-1 : ℝ)
        let ρv : ℝ := (1 / 400 : ℝ) * ηv ^ (-2 : ℝ) * (K : ℝ) ^ (-2 : ℝ)
        let Bfv : ℕ := Nat.ceil (160000 * ηv ^ (4 : ℝ) * (K : ℝ) ^ (2 : ℝ))
        let Bgv : ℕ := Nat.ceil ((1 / 400 : ℝ) * ηv ^ (6 : ℝ) * (K : ℝ) ^ (4 : ℝ))
        have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK1
        have hη_pos : 0 < ηv := mul_pos (by norm_num) (Real.rpow_pos_of_pos hK_pos _)
        have hβ_pos : 0 < βv :=
          mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hη_pos _))
            (Real.rpow_pos_of_pos hK_pos _)
        let P := exMeasure (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos)
        let x := sdbgdIterates fStocEx gStocEx (fun _ ↦ ηv) (fun _ ↦ βv) (fun _ ↦ ρv)
          (fun _ ↦ Bfv) (fun _ ↦ Bgv)
          (exXi (Bf := fun _ ↦ Bfv)) (exZeta (Bg := fun _ ↦ Bgv)) x₀Ex
        let N_K := exStopping K hK1
        ((upperOracleCalls (fun _ ↦ Bfv) K : ℝ) ≤
            160000 * (1 / 20 : ℝ) ^ 4 * (K : ℝ) ^ 2 + K) ∧
          ((lowerOracleCalls (fun _ ↦ Bgv) K : ℝ) ≤
            (1 / 400 : ℝ) * (1 / 20 : ℝ) ^ 6 * (K : ℝ) ^ (7 / 2 : ℝ) + K) ∧
          (∫ ω, ‖sdbgdAnalysisDir fEx gEx (fun _ ↦ βv) (fun _ ↦ ρv) x (N_K ω) ω‖ ^ 2 ∂P ≤
              ε / 2) ∧
          (∫ ω, ‖∇ gEx (x (N_K ω) ω)‖ ^ 2 ∂P ≤ ε / 2) ∧
          (∃ ω : ExOmega, IsEpsStationary fEx gEx ε ε (x (N_K ω) ω)) := by
  obtain ⟨Kmin, C_K, hKmin1, hCK_nn, hnon⟩ :=
    oracleComplexity_nonasymptotic (Ω := ExOmega)
      isBilevelProblem_ex hasSmoothBoundedVariance_ex
      stronglyMeasurable_slice_grad_fStocEx stronglyMeasurable_slice_grad_gStocEx
      x₀Ex (cη := 1 / 20) (cβ := 1 / 16000) (cρ := 1 / 400) (cBf := 160000) (cBg := 1 / 400)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨Kmin, C_K, hKmin1, hCK_nn, fun ε hε K hK1 hKmin hKε ↦ ?_⟩
  let ηv : ℝ := (1 / 20 : ℝ) * (K : ℝ) ^ (-1 / 4 : ℝ)
  let βv : ℝ := (1 / 16000 : ℝ) * ηv ^ (-3 : ℝ) * (K : ℝ) ^ (-1 : ℝ)
  let ρv : ℝ := (1 / 400 : ℝ) * ηv ^ (-2 : ℝ) * (K : ℝ) ^ (-2 : ℝ)
  let Bfv : ℕ := Nat.ceil (160000 * ηv ^ (4 : ℝ) * (K : ℝ) ^ (2 : ℝ))
  let Bgv : ℕ := Nat.ceil ((1 / 400 : ℝ) * ηv ^ (6 : ℝ) * (K : ℝ) ^ (4 : ℝ))
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK1
  have hη_pos : 0 < ηv := mul_pos (by norm_num) (Real.rpow_pos_of_pos hK_pos _)
  have hβ_pos : 0 < βv :=
    mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hη_pos _)) (Real.rpow_pos_of_pos hK_pos _)
  let η : ℕ → ℝ := fun _ ↦ ηv
  let β : ℕ → ℝ := fun _ ↦ βv
  let Bf : ℕ → ℕ := fun _ ↦ Bfv
  let Bg : ℕ → ℕ := fun _ ↦ Bgv
  let P := exMeasure η β (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos)
  obtain ⟨⟨_, _, _, _, _, _, hupp, hlow⟩, hprob_bd⟩ := hnon ε hε K hKmin hKε
  obtain ⟨hdir, hgrad, hex⟩ := hprob_bd P
    (exXi (Bf := Bf)) (exZeta (Bg := Bg))
    (measurable_exXi Bf) (measurable_exZeta Bg)
    (exMeasure_map_xi η β Bf (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos))
    (exMeasure_map_zeta η β Bg (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos))
    (iIndepFun_sdbgdSample_exMeasure η β Bf Bg (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos))
    (exStopping K hK1) (measurable_exStopping K hK1)
    (exMeasure_stopping_law η β (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos) K hK1)
    (exStopping_indep_filtration η β Bf Bg (fun _ ↦ hη_pos) (fun _ ↦ hβ_pos) K hK1)
  exact ⟨hupp, hlow, hdir, hgrad, hex⟩

end JointNonVacuity

/-! ### Source discrepancy counterexample (`SA_Proofs.tex:140`) -/

section ErrataCounterexamples

private lemma grad_const_zero_real (x : ℝ) : ∇ (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by
  have hg : HasGradientAt (fun _ : ℝ ↦ (0 : ℝ)) (0 : ℝ) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hasFDerivAt_const (0 : ℝ) x
    ext
    simp
  exact hg.gradient

private lemma grad_mul_real (c x : ℝ) : ∇ (fun y : ℝ ↦ c * y) x = c := by
  have hfun : (fun y : ℝ ↦ c * y) = c • id := funext fun _ ↦ by simp
  have hf : HasFDerivAt (fun y : ℝ ↦ c * y) (c • ContinuousLinearMap.id ℝ ℝ) x := by
    rw [hfun]
    exact (hasFDerivAt_id x).const_smul c
  have hg : HasGradientAt (fun y : ℝ ↦ c * y) c x :=
    hasGradientAt_iff_hasFDerivAt.2 (hf.congr_fderiv (by
      ext
      simp [InnerProductSpace.toDual_apply_apply]))
  exact hg.gradient

private lemma dirac_half_isProbabilityMeasure :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
  ⟨by
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
    simp [ENNReal.inv_two_add_inv_two]⟩

private lemma integral_dirac_half (h : Bool → ℝ) :
    ∫ b, h b ∂((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) =
      (1 / 2 : ℝ) * h true + (1 / 2 : ℝ) * h false := by
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  have hint1 : Integrable h ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := Integrable.of_finite
  have hint2 : Integrable h ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := Integrable.of_finite
  rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

/-- **Counterexample to the unsquared `ν_{g,k}` stability RHS:** in the conditional
direction-error bound, writing `2 ν_{f,k}^2 + 2(3 β_k / 2 + 2 G_f / √ρ_k)^2 ν_{g,k}` with
`ν_{g,k}` in place of `ν_{g,k}^2` fails in general. On `H = ℝ` with `f = g = 0`, `fStoc = 0`,
`gStoc b x = (±10) x`, `G_f = 1/4`, `σ_f^2 = 0`, `σ_g^2 = 100`, `β = 1`, `ρ = 1`, and
`B_f = B_g = 1` (all standing assumptions `IsBilevelProblem` and `HasSmoothBoundedVariance` hold),
the conditional expectation `𝔼[‖d_0 - dHat_0‖^2 | ℱ_0]` equals `(1000 / 101)^2 > 80` almost
surely, while the unsquared expression evaluates to `80` (and strictly differs from
`τ_0^2 = 800`). -/
theorem errata_stability_printed_nu_g_counterexample :
    let μ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let f : ℝ → ℝ := fun _ ↦ 0
    let g : ℝ → ℝ := fun _ ↦ 0
    let fStoc : Bool → ℝ → ℝ := fun _ _ ↦ 0
    let gStoc : Bool → ℝ → ℝ := fun b x ↦ (if b then (10 : ℝ) else -10) * x
    let Ω : Type := ((ℕ × ℕ) ⊕ (ℕ × ℕ)) → Bool
    let P : Measure Ω := Measure.infinitePi (fun _ ↦ μ)
    let β : ℕ → ℝ := fun _ ↦ 1
    let ρ : ℕ → ℝ := fun _ ↦ 1
    let Bf : ℕ → ℕ := fun _ ↦ 1
    let Bg : ℕ → ℕ := fun _ ↦ 1
    let ξ : ∀ k : ℕ, Fin (Bf k) → Ω → Bool := fun k i ω ↦ ω (Sum.inl (k, i.1))
    let ζ : ∀ k : ℕ, Fin (Bg k) → Ω → Bool := fun k j ω ↦ ω (Sum.inr (k, j.1))
    let hξ_meas : ∀ k i, Measurable (ξ k i) :=
      fun k i ↦ measurable_pi_apply (Sum.inl (k, i.1))
    let hζ_meas : ∀ k j, Measurable (ζ k j) :=
      fun k j ↦ measurable_pi_apply (Sum.inr (k, j.1))
    let ℱ := sdbgdFiltration ξ ζ hξ_meas hζ_meas
    let x : ℕ → Ω → ℝ := sdbgdIterates fStoc gStoc (fun _ ↦ 1 / 6) β ρ Bf Bg ξ ζ 0
    let d := sdbgdAnalysisDir f g β ρ x 0
    let dHat := sdbgdHatDir β ρ (sdbgdHatGradF fStoc Bf ξ x) (sdbgdHatGradG gStoc Bg ζ x) 0
    let printedRhs := 2 * nuSq 0 (Bf 0) +
      2 * (3 * β 0 / 2 + 2 * (1 / 4 : ℝ) / Real.sqrt (ρ 0)) ^ 2 * Real.sqrt (nuSq 100 (Bg 0))
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧
      IsBilevelProblem μ μ f g fStoc gStoc ∧
      HasSmoothBoundedVariance μ μ f g fStoc gStoc 1 1 (1 / 4) 0 100 ∧
      (∀ ξ₀, Continuous (fun y ↦ ∇ (fStoc ξ₀) y)) ∧
      (∀ y, StronglyMeasurable (fun ξ₀ ↦ ∇ (fStoc ξ₀) y)) ∧
      (∀ ζ₀, Continuous (fun y ↦ ∇ (gStoc ζ₀) y)) ∧
      (∀ y, StronglyMeasurable (fun ζ₀ ↦ ∇ (gStoc ζ₀) y)) ∧
      (∀ k i, P.map (ξ k i) = μ) ∧
      (∀ k j, P.map (ζ k j) = μ) ∧
      iIndepFun (sdbgdSample ξ ζ) P ∧
      printedRhs < tauSq (β 0) (ρ 0) (1 / 4) 0 100 (Bf 0) (Bg 0) ∧
      (∀ᵐ ω ∂P, printedRhs < P[fun ω' ↦ ‖d ω' - dHat ω'‖ ^ 2 | ℱ 0] ω) := by
  have hμ_prob : IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    dirac_half_isProbabilityMeasure
  let μ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  let f : ℝ → ℝ := fun _ ↦ 0
  let g : ℝ → ℝ := fun _ ↦ 0
  let fStoc : Bool → ℝ → ℝ := fun _ _ ↦ 0
  let gStoc : Bool → ℝ → ℝ := fun b x ↦ (if b then (10 : ℝ) else -10) * x
  let Ω : Type := ((ℕ × ℕ) ⊕ (ℕ × ℕ)) → Bool
  let P : Measure Ω := Measure.infinitePi (fun _ ↦ μ)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let β : ℕ → ℝ := fun _ ↦ 1
  let ρ : ℕ → ℝ := fun _ ↦ 1
  let Bf : ℕ → ℕ := fun _ ↦ 1
  let Bg : ℕ → ℕ := fun _ ↦ 1
  let ξ : ∀ k : ℕ, Fin (Bf k) → Ω → Bool := fun k i ω ↦ ω (Sum.inl (k, i.1))
  let ζ : ∀ k : ℕ, Fin (Bg k) → Ω → Bool := fun k j ω ↦ ω (Sum.inr (k, j.1))
  have hξ_meas : ∀ k i, Measurable (ξ k i) :=
    fun k i ↦ measurable_pi_apply (Sum.inl (k, i.1))
  have hζ_meas : ∀ k j, Measurable (ζ k j) :=
    fun k j ↦ measurable_pi_apply (Sum.inr (k, j.1))
  let ℱ := sdbgdFiltration ξ ζ hξ_meas hζ_meas
  let x : ℕ → Ω → ℝ := sdbgdIterates fStoc gStoc (fun _ ↦ 1 / 6) β ρ Bf Bg ξ ζ 0
  let d := sdbgdAnalysisDir f g β ρ x 0
  let dHat := sdbgdHatDir β ρ (sdbgdHatGradF fStoc Bf ξ x) (sdbgdHatGradG gStoc Bg ζ x) 0
  have hgrad0 : ∀ y : ℝ, ∇ (fun _ : ℝ ↦ (0 : ℝ)) y = 0 := grad_const_zero_real
  have hgradfStoc : ∀ ξ₀ (y : ℝ), ∇ (fStoc ξ₀) y = 0 := fun _ y ↦ hgrad0 y
  have hgradgStoc : ∀ b (y : ℝ), ∇ (gStoc b) y = if b then (10 : ℝ) else -10 := fun b y ↦
    grad_mul_real (if b then (10 : ℝ) else -10) y
  have hprob : IsBilevelProblem μ μ f g fStoc gStoc := by
    refine ⟨fun _ _ ↦ differentiableAt_const _, fun _ _ ↦ (differentiableAt_id.const_mul _),
      fun _ ↦ ⟨Integrable.of_finite, by simp [f, fStoc]⟩,
      fun y ↦ ⟨Integrable.of_finite, ?_⟩,
      differentiable_const _, differentiable_const _,
      fun _ ↦ ⟨Integrable.of_finite, by simp [f, hgradfStoc, hgrad0]⟩,
      fun y ↦ ⟨Integrable.of_finite, ?_⟩,
      ⟨0, fun _ _ ↦ le_rfl⟩, ⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩
    · rw [integral_dirac_half]
      simp [g, gStoc]
    · simp_rw [hgradgStoc]
      rw [integral_dirac_half]
      simp [g, hgrad0]
  have hlip0 : TauCeti.HasLipschitzGrad 1 (fun _ : ℝ ↦ (0 : ℝ))
      (∇ (fun _ : ℝ ↦ (0 : ℝ))) := by
    refine ⟨by norm_num, fun y ↦ ?_, fun _ _ ↦ by simp [hgrad0]⟩
    have hf : HasFDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (innerSL ℝ (0 : ℝ)) y := by
      convert hasFDerivAt_const (0 : ℝ) y using 1
      ext
      simp
    simpa only [hgrad0] using hf
  have hsmooth : HasSmoothBoundedVariance μ μ f g fStoc gStoc 1 1 (1 / 4) 0 100 := by
    refine ⟨by norm_num, by norm_num, by norm_num, le_rfl, by norm_num, hlip0, hlip0,
      fun y ↦ by simp [f, hgrad0],
      fun y ↦ ⟨Integrable.of_finite, by simp [f, hgradfStoc, hgrad0]⟩,
      fun y ↦ ⟨Integrable.of_finite, ?_⟩⟩
    simp_rw [hgradgStoc, g, hgrad0, sub_zero]
    rw [integral_dirac_half]
    norm_num
  have hξ_law : ∀ k i, P.map (ξ k i) = μ := fun k i ↦ by
    have : ξ k i = Function.eval (Sum.inl (k, i.1)) := rfl
    rw [this, Measure.infinitePi_map_eval]
  have hζ_law : ∀ k j, P.map (ζ k j) = μ := fun k j ↦ by
    have : ζ k j = Function.eval (Sum.inr (k, j.1)) := rfl
    rw [this, Measure.infinitePi_map_eval]
  have hindep : iIndepFun (sdbgdSample ξ ζ) P := by
    let emb : ((ℕ × ℕ) ⊕ (ℕ × ℕ)) → Bool → Bool ⊕ Bool :=
      fun s ↦ match s with | Sum.inl _ => Sum.inl | Sum.inr _ => Sum.inr
    have hemb : ∀ s, Measurable (emb s) := fun s ↦ by
      cases s <;> [exact measurable_inl; exact measurable_inr]
    have hind0 : iIndepFun (fun s (ω : Ω) ↦ emb s (ω s)) P :=
      ProbabilityTheory.iIndepFun_infinitePi hemb
    let idxMap : SdbgdSampleIndex Bf Bg → (ℕ × ℕ) ⊕ (ℕ × ℕ) :=
      Sum.elim (fun p ↦ Sum.inl (p.1, p.2.1)) (fun p ↦ Sum.inr (p.1, p.2.1))
    have hidx_inj : Function.Injective idxMap := by
      rintro (⟨k₁, i₁⟩ | ⟨k₁, j₁⟩) (⟨k₂, i₂⟩ | ⟨k₂, j₂⟩) h
      · obtain ⟨hk, hi⟩ := Prod.mk.inj (Sum.inl.inj h)
        subst hk
        exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext hi)))
      · cases h
      · cases h
      · obtain ⟨hk, hj⟩ := Prod.mk.inj (Sum.inr.inj h)
        subst hk
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hj)))
    convert hind0.precomp hidx_inj using 1
    ext s ω
    rcases s with ⟨k, i⟩ | ⟨k, j⟩ <;> rfl
  have hdiff_const : (fun ω : Ω ↦ ‖d ω - dHat ω‖ ^ 2) = fun _ ↦ (1000 / 101 : ℝ) ^ 2 := by
    ext ω
    have hd0 : d ω = 0 := by
      dsimp only [d]
      rw [sdbgdAnalysisDir_def, sdbgdDir_def, sdbgdMultiplier_def]
      simp [f, g, hgrad0]
    have hgf0 : sdbgdHatGradF fStoc Bf ξ x 0 ω = 0 := by
      simp [sdbgdHatGradF_def, Bf, hgradfStoc]
    have hgg0 : sdbgdHatGradG gStoc Bg ζ x 0 ω = if ζ 0 0 ω then 10 else -10 := by
      simp [sdbgdHatGradG_def, Bg, hgradgStoc]
    have hdHat0 : dHat ω = if ζ 0 0 ω then (1000 / 101 : ℝ) else -(1000 / 101 : ℝ) := by
      dsimp only [dHat]
      rw [sdbgdHatDir_def, sdbgdDir_def, sdbgdMultiplier_def, hgf0, hgg0]
      cases hζ : ζ 0 0 ω <;> simp [β, ρ, RCLike.inner_apply] <;> norm_num
    rw [hd0, zero_sub, norm_neg, hdHat0]
    cases ζ 0 0 ω <;> norm_num
  have hce : P[fun ω' ↦ ‖d ω' - dHat ω'‖ ^ 2 | ℱ 0] =ᵐ[P] fun _ ↦ (1000 / 101 : ℝ) ^ 2 := by
    rw [hdiff_const]
    exact EventuallyEq.of_eq (condExp_const (ℱ.le 0) ((1000 / 101 : ℝ) ^ 2))
  have hrhs_val :
      2 * nuSq 0 (Bf 0) +
          2 * (3 * β 0 / 2 + 2 * (1 / 4 : ℝ) / Real.sqrt (ρ 0)) ^ 2 *
            Real.sqrt (nuSq 100 (Bg 0)) = 80 := by
    simp only [nuSq_def, β, ρ, Bf, Bg, Nat.cast_one]
    rw [show (100 : ℝ) / 1 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have htau_val : tauSq (β 0) (ρ 0) (1 / 4) 0 100 (Bf 0) (Bg 0) = 800 := by
    simp only [tauSq_def, nuSq_def, β, ρ, Bf, Bg]
    norm_num
  refine ⟨hμ_prob, hP_prob, hprob, hsmooth,
    fun ξ₀ ↦ by rw [funext (hgradfStoc ξ₀)]; exact continuous_const,
    fun _ ↦ (measurable_of_countable _).stronglyMeasurable,
    fun ζ₀ ↦ by rw [funext (hgradgStoc ζ₀)]; exact continuous_const,
    fun _ ↦ (measurable_of_countable _).stronglyMeasurable,
    hξ_law, hζ_law, hindep, by rw [hrhs_val, htau_val]; norm_num, ?_⟩
  filter_upwards [hce] with ω hω
  rw [hω, hrhs_val]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2609_06580

end
