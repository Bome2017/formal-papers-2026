module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Leonidas Kordalis and Samis Trevezas, "Discrete time-multidimensional renewal theory and
applications", arXiv:2606.31455v1 (staged 2026-06-30), https://arxiv.org/abs/2606.31455v1. Original
paper copyright (c) 2026 Leonidas Kordalis and Samis Trevezas, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.31455/README.md. -/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2606_31455.Renewal

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Coordinate-Projected Renewal Chains and Marginal Count Covariance (`arXiv:2606.31455`)

Formalizes the coordinate-projection and marginal covariance theory in Subsection 3.4
(`\label{def:marginal-renewal}`, `\label{rem:proj-stability}`, and `\label{prop:cov-marginals}`,
lines 970--1125 of `main.tex`) of Leonidas Kordalis and Samis
Trevezas, *"Discrete time-multidimensional renewal theory and applications"* (`arXiv:2606.31455`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2606.31455»`:
- `projVec`, `finsetEmb`, `projIncrements`, `projPMF`, `projCDF`, `projRenewalEpoch`, `projCount`,
  `projRenewalFunc`: coordinate projections $\pi_U : \mathbb{N}^d \to \mathbb{N}^m$ and the induced
  marginal renewal chains, counting processes $N^{[U]}$, and renewal functions $M^{[U]}$.
- `singletonEmb`, `coordPMF`, `marginalRenewalFunc`, `projCount_singletonEmb_eq_marginalCount`,
  `projRenewalFunc_singletonEmb_eq_marginalRenewalFunc`: single-coordinate specialization
  recovering $N^{[u]}(k_u)$ and $M^{[u]}(k_u) = \mathbb{E}[N^{[u]}(k_u)]$.
- `projCDF_eq_convConstOne_mul_projPMF`, `projRenewalFunc_eq_renewalEq`,
  `projRenewalFunc_eq_convInv_mul_projCDF`, `projRenewalFunc_eq_embedded`: preservation of the
  discrete renewal equation, explicit convolutional solution, and embedded batch-free conversion
  under coordinate projection.
- `pairVec`, `pairEmb`, `pairIncrements`, `pairCount`, `pairRenewalFunc`, `marginalKernel`,
  `axisKernel`: bivariate pair projection $(X^{[u]}, X^{[v]})$, univariate renewal kernels
  $\psi_u = (e_0 - f^{[u]})^{(-1)}$, and axis-supported kernel $\widetilde{\psi}_{u,v}$.
- `integrable_mul_marginalCount`, `memLp_two_marginalCount`, `integral_mul_marginalCount_eq`,
  `covariance_marginalCount_eq`, `covariance_marginalCount_canonical_eq`: square-integrability,
  second mixed moment $\mathbb{E}[N^{[u]}(k_u) N^{[v]}(k_v)] = [M^{[u,v]} *
  \widetilde{\psi}_{u,v}](k_u, k_v)$, and covariance formula for marginal renewal counts.

## Source correspondence

- `\label{def:marginal-renewal}`, `\eqref{eq:f-marginal}`, `\eqref{eq:proj-chain}`,
  `\eqref{eq:proj-count}`: `projVec`, `finsetEmb`, `projIncrements`, `projPMF`, `projCDF`,
  `projRenewalEpoch`, `projRenewalEpoch_eq_projVec`, `projCount`, `projCount_eq_sSup`,
  `projRenewalFunc`, `singletonEmb`, `coordPMF`, `marginalRenewalFunc`,
  `projCount_singletonEmb_eq_marginalCount`, `projRenewalFunc_singletonEmb_eq_marginalRenewalFunc`.
- `\label{rem:proj-stability}`, `\eqref{eq:proj-renewal-eq}`:
  `projCDF_eq_convConstOne_mul_projPMF`, `projRenewalFunc_eq_renewalEq`,
  `projRenewalFunc_eq_convInv_mul_projCDF`, `projRenewalFunc_eq_embedded`.
- `\label{prop:cov-marginals}`, `\eqref{eq:psi-tilde-uv}`, `\eqref{eq:second-moment-uv}`,
  `\eqref{eq:cov-uv}`, `\eqref{eq:diag-part}`, `\eqref{eq:cond-step}`: `pairVec`, `pairIncrements`,
  `pairCount`, `pairRenewalFunc`, `marginalKernel`, `axisKernel`, `hasSum_diag_pairRenewalFunc`,
  `measureReal_epoch_le_add_eq_sum`, `integrable_mul_marginalCount`, `memLp_two_marginalCount`,
  `integral_mul_marginalCount_eq`, `covariance_marginalCount_eq`.

## Formalization notes

None. Note that `\label{prop:cov-marginals}` holds without requiring $u \neq v$ (recovering the
second moment and variance of a single marginal count when $u = v$), so `u ≠ v` is omitted from
`integral_mul_marginalCount_eq` and `covariance_marginalCount_eq`; when $u \neq v$,
`pairRenewalFunc_eq_projRenewalFunc` identifies `pairRenewalFunc` with `projRenewalFunc` along
`pairEmb`.
-/

public section

namespace Papers.arxiv_2606_31455

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

private lemma measure_lt_one_iff_measureReal_lt_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : Set Ω) :
    P s < 1 ↔ P.real s < 1 := by
  rw [measureReal_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by_contra fun hge ↦ ?_⟩
  · simpa using (ENNReal.toReal_lt_toReal (measure_ne_top P s) ENNReal.one_ne_top).mpr h
  · rw [not_lt] at hge
    have hs1 : P s = 1 := le_antisymm prob_le_one hge
    simp [hs1] at h

section CoordinateProjections

/-- Coordinate projection $\pi_U : \mathbb{N}^d \to \mathbb{N}^m$ along an injective coordinate
tuple `U : Fin m ↪ Fin d` (`\label{def:marginal-renewal}`). -/
def projVec {d m : ℕ} (U : Fin m ↪ Fin d) (k : Fin d → ℕ) : Fin m → ℕ :=
  fun i ↦ k (U i)

/-- Definitional formula for `projVec`. -/
theorem projVec_def {d m : ℕ} (U : Fin m ↪ Fin d) (k : Fin d → ℕ) :
    projVec U k = fun i ↦ k (U i) := (rfl)

@[simp] theorem projVec_apply {d m : ℕ} (U : Fin m ↪ Fin d) (k : Fin d → ℕ) (i : Fin m) :
    projVec U k i = k (U i) := (rfl)

@[simp] theorem projVec_zero {d m : ℕ} (U : Fin m ↪ Fin d) :
    projVec U 0 = 0 := (rfl)

@[simp] theorem projVec_add {d m : ℕ} (U : Fin m ↪ Fin d) (k ℓ : Fin d → ℕ) :
    projVec U (k + ℓ) = projVec U k + projVec U ℓ := (rfl)

/-- Componentwise dominance of `projVec U k` in $\mathbb{N}^m$. -/
theorem projVec_le_iff {d m : ℕ} {U : Fin m ↪ Fin d} {k : Fin d → ℕ} {k_U : Fin m → ℕ} :
    projVec U k ≤ k_U ↔ ∀ i : Fin m, k (U i) ≤ k_U i := Iff.rfl

/-- Measurability of the coordinate projection `projVec U`. -/
@[fun_prop] theorem measurable_projVec {d m : ℕ} (U : Fin m ↪ Fin d) :
    Measurable (projVec U) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (U i)

/-- Canonical increasing coordinate embedding `Fin U.card ↪ Fin d` associated with an index set
`U : Finset (Fin d)` (`\label{def:marginal-renewal}`). -/
def finsetEmb {d : ℕ} (U : Finset (Fin d)) : Fin U.card ↪ Fin d :=
  (U.orderEmbOfFin rfl).toEmbedding

/-- Definitional formula for `finsetEmb`. -/
theorem finsetEmb_def {d : ℕ} (U : Finset (Fin d)) :
    finsetEmb U = (U.orderEmbOfFin rfl).toEmbedding := (rfl)

@[simp] theorem finsetEmb_apply {d : ℕ} (U : Finset (Fin d)) (i : Fin U.card) :
    finsetEmb U i = U.orderEmbOfFin rfl i := (rfl)

/-- Every coordinate selected by `finsetEmb U` belongs to `U`. -/
theorem finsetEmb_mem {d : ℕ} (U : Finset (Fin d)) (i : Fin U.card) :
    finsetEmb U i ∈ U :=
  U.orderEmbOfFin_mem rfl i

/-- Coordinate-projected increment sequence $X_n^{[U]} = \pi_U(X_n)$
(`\label{def:marginal-renewal}`). -/
def projIncrements {Ω : Type*} {d m : ℕ} (X : ℕ → Ω → Fin d → ℕ) (U : Fin m ↪ Fin d) :
    ℕ → Ω → Fin m → ℕ :=
  fun n ω ↦ projVec U (X n ω)

/-- Definitional formula for `projIncrements`. -/
theorem projIncrements_def {Ω : Type*} {d m : ℕ} (X : ℕ → Ω → Fin d → ℕ) (U : Fin m ↪ Fin d) :
    projIncrements X U = fun n ω ↦ projVec U (X n ω) := (rfl)

@[simp] theorem projIncrements_apply {Ω : Type*} {d m : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (U : Fin m ↪ Fin d) (n : ℕ) (ω : Ω) :
    projIncrements X U n ω = projVec U (X n ω) := (rfl)

/-- Measurability of `projIncrements X U n` when each `X n` is measurable. -/
@[fun_prop] theorem measurable_projIncrements {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hX : ∀ n, Measurable (X n)) (U : Fin m ↪ Fin d) (n : ℕ) :
    Measurable (projIncrements X U n) :=
  (measurable_projVec U).comp (hX n)

/-- Mutual independence of the projected increments $(X_n^{[U]})_{n \ge 0}$
(`\label{def:marginal-renewal}`). -/
theorem iIndepFun_projIncrements {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d m : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P) (U : Fin m ↪ Fin d) :
    iIndepFun (projIncrements X U) P :=
  hindep.comp (fun _ ↦ projVec U) (fun _ ↦ measurable_projVec U)

/-- Identical distribution of the projected increments $(X_n^{[U]})_{n \ge 0}$
(`\label{def:marginal-renewal}`). -/
theorem identDistrib_projIncrements {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d m : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (U : Fin m ↪ Fin d) (n : ℕ) :
    IdentDistrib (projIncrements X U n) (projIncrements X U 0) P P :=
  (hid n).comp (measurable_projVec U)

/-- Projected increment probability mass function $f^{[U]}(k_U) = \mathbb{P}(X_0^{[U]} = k_U)$ on
$\mathbb{N}^m$ (`\eqref{eq:f-marginal}`). -/
noncomputable def projPMF {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (U : Fin m ↪ Fin d) : MultiSeq m :=
  pmfSeq P (projIncrements X U 0)

/-- Definitional formula for `projPMF`. -/
theorem projPMF_def {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (U : Fin m ↪ Fin d) :
    projPMF P X U = pmfSeq P (projIncrements X U 0) := (rfl)

@[simp] theorem projPMF_apply {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (U : Fin m ↪ Fin d) (k_U : Fin m → ℕ) :
    projPMF P X U k_U = P.real {ω | projVec U (X 0 ω) = k_U} := by
  rw [projPMF_def, pmfSeq_apply, projIncrements_def]

/-- Projected cumulative distribution function $F^{[U]}(k_U) = \mathbb{P}(X_0^{[U]} \le_m k_U)$
(`\label{rem:proj-stability}`). -/
noncomputable def projCDF {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (U : Fin m ↪ Fin d) : MultiSeq m :=
  cdfSeq P (projIncrements X U 0)

/-- Definitional formula for `projCDF`. -/
theorem projCDF_def {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (U : Fin m ↪ Fin d) :
    projCDF P X U = cdfSeq P (projIncrements X U 0) := (rfl)

@[simp] theorem projCDF_apply {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (U : Fin m ↪ Fin d) (k_U : Fin m → ℕ) :
    projCDF P X U k_U = P.real {ω | projVec U (X 0 ω) ≤ k_U} := by
  rw [projCDF_def, cdfSeq_apply, projIncrements_def]

/-- Projected renewal jump chain $S_n^{[U]} = \sum_{i=0}^{n-1} X_i^{[U]}$ on $\mathbb{N}^m$
(`\eqref{eq:proj-chain}`). -/
def projRenewalEpoch {Ω : Type*} {d m : ℕ} (X : ℕ → Ω → Fin d → ℕ) (U : Fin m ↪ Fin d)
    (n : ℕ) (ω : Ω) : Fin m → ℕ :=
  renewalEpoch (projIncrements X U) n ω

/-- Definitional formula for `projRenewalEpoch`. -/
theorem projRenewalEpoch_def {Ω : Type*} {d m : ℕ} (X : ℕ → Ω → Fin d → ℕ) (U : Fin m ↪ Fin d)
    (n : ℕ) (ω : Ω) :
    projRenewalEpoch X U n ω = renewalEpoch (projIncrements X U) n ω := (rfl)

/-- Equation `\eqref{eq:proj-chain}`: the renewal chain of the projected increments equals the
coordinate projection of `renewalEpoch X`. -/
theorem projRenewalEpoch_eq_projVec {Ω : Type*} {d m : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (U : Fin m ↪ Fin d) (n : ℕ) (ω : Ω) :
    projRenewalEpoch X U n ω = projVec U (renewalEpoch X n ω) := by
  rw [projRenewalEpoch_def]
  induction n with
  | zero => simp
  | succ n ih => rw [renewalEpoch_succ, renewalEpoch_succ, ih, projIncrements_apply, projVec_add]

@[simp] theorem projRenewalEpoch_zero {Ω : Type*} {d m : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (U : Fin m ↪ Fin d) (ω : Ω) :
    projRenewalEpoch X U 0 ω = 0 := by
  rw [projRenewalEpoch_def, renewalEpoch_zero]

@[simp] theorem projRenewalEpoch_one {Ω : Type*} {d m : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (U : Fin m ↪ Fin d) (ω : Ω) :
    projRenewalEpoch X U 1 ω = projVec U (X 0 ω) := by
  rw [projRenewalEpoch_def, renewalEpoch_one, projIncrements_apply]

@[simp] theorem projRenewalEpoch_apply {Ω : Type*} {d m : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (U : Fin m ↪ Fin d) (n : ℕ) (ω : Ω) (i : Fin m) :
    projRenewalEpoch X U n ω i = renewalEpoch X n ω (U i) := by
  rw [projRenewalEpoch_eq_projVec, projVec_apply]

/-- Projected counting process $N^{[U]}(k_U) = \sup\{n \in \mathbb{N} : S_n^{[U]} \le_m k_U\}$
(`\eqref{eq:proj-count}`). -/
noncomputable def projCount {Ω : Type*} {d m : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (U : Fin m ↪ Fin d) (k_U : Fin m → ℕ) (ω : Ω) : ℕ :=
  multiCount (projIncrements X U) k_U ω

/-- Definitional formula for `projCount`. -/
theorem projCount_def {Ω : Type*} {d m : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (U : Fin m ↪ Fin d) (k_U : Fin m → ℕ) (ω : Ω) :
    projCount X U k_U ω = multiCount (projIncrements X U) k_U ω := (rfl)

/-- Equation `\eqref{eq:proj-count}`: `projCount` is the supremum of indices $n$ with
$S_n^{[U]} \le_m k_U$ (taking value `0` on explosive paths). -/
theorem projCount_eq_sSup {Ω : Type*} {d m : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (U : Fin m ↪ Fin d) (k_U : Fin m → ℕ) (ω : Ω) :
    projCount X U k_U ω = sSup {n : ℕ | projRenewalEpoch X U n ω ≤ k_U} := by
  rw [projCount_def, multiCount_eq_sSup]
  rfl

/-- Projected renewal function $M^{[U]}(k_U) = \mathbb{E}[N^{[U]}(k_U)]$
(`\label{def:marginal-renewal}`). -/
noncomputable def projRenewalFunc {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (U : Fin m ↪ Fin d) : MultiSeq m :=
  renewalFunc P (projIncrements X U)

/-- Definitional formula for `projRenewalFunc`. -/
theorem projRenewalFunc_def {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (U : Fin m ↪ Fin d) :
    projRenewalFunc P X U = renewalFunc P (projIncrements X U) := (rfl)

@[simp] theorem projRenewalFunc_apply {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (U : Fin m ↪ Fin d) (k_U : Fin m → ℕ) :
    projRenewalFunc P X U k_U = ∫ ω, (projCount X U k_U ω : ℝ) ∂P := by
  rw [projRenewalFunc_def, renewalFunc_apply]
  rfl

private lemma marginalCount_projIncrements {Ω : Type*} {d m : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (U : Fin m ↪ Fin d) (i : Fin m) (k : ℕ) (ω : Ω) :
    marginalCount (projIncrements X U) i k ω = marginalCount X (U i) k ω := by
  have hc : coordArr (projIncrements X U) i = coordArr X (U i) := by
    ext n ω'; simp
  rw [marginalCount_apply, hc, ← marginalCount_apply]

/-- Single-coordinate embedding `Fin 1 ↪ Fin d` sending `0` to `u`
(`\label{def:marginal-renewal}`). -/
def singletonEmb {d : ℕ} (u : Fin d) : Fin 1 ↪ Fin d :=
  ⟨fun _ ↦ u, fun i j _ ↦ Subsingleton.elim i j⟩

/-- Definitional formula for `singletonEmb`. -/
theorem singletonEmb_def {d : ℕ} (u : Fin d) :
    singletonEmb u = ⟨fun _ ↦ u, fun i j _ ↦ Subsingleton.elim i j⟩ := (rfl)

@[simp] theorem singletonEmb_apply {d : ℕ} (u : Fin d) (i : Fin 1) :
    singletonEmb u i = u := (rfl)

/-- Univariate marginal increment pmf $f^{[u]} \in \mathrm{MultiSeq}\, 1$ of coordinate $u$
(`\label{def:marginal-renewal}`, `\label{prop:cov-marginals}`). -/
noncomputable def coordPMF {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (u : Fin d) : MultiSeq 1 :=
  projPMF P X (singletonEmb u)

/-- Definitional formula for `coordPMF`. -/
theorem coordPMF_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (u : Fin d) :
    coordPMF P X u = projPMF P X (singletonEmb u) := (rfl)

@[simp] theorem coordPMF_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (u : Fin d) (k : Fin 1 → ℕ) :
    coordPMF P X u k = P.real {ω | X 0 ω u = k 0} := by
  rw [coordPMF_def, projPMF_apply]
  congr 1; ext ω
  simp [funext_iff, Fin.forall_fin_one]

/-- Univariate marginal renewal function $M^{[u]}(k_u) = \mathbb{E}[N^{[u]}(k_u)]$
(`\label{def:marginal-renewal}`, `\label{prop:cov-marginals}`). -/
noncomputable def marginalRenewalFunc {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (u : Fin d) (k_u : ℕ) : ℝ :=
  ∫ ω, (marginalCount X u k_u ω : ℝ) ∂P

/-- Definitional formula for `marginalRenewalFunc`. -/
theorem marginalRenewalFunc_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (u : Fin d) (k_u : ℕ) :
    marginalRenewalFunc P X u k_u = ∫ ω, (marginalCount X u k_u ω : ℝ) ∂P := (rfl)

/-- Nonnegativity of the univariate marginal renewal function $M^{[u]}(k_u) \ge 0$. -/
theorem marginalRenewalFunc_nonneg {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (u : Fin d) (k_u : ℕ) :
    0 ≤ marginalRenewalFunc P X u k_u := by
  rw [marginalRenewalFunc_def]
  exact integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Single-coordinate specialization of `projCount` (`\label{def:marginal-renewal}`): on paths
where $S_n^{[u]} \to \infty$, `projCount X (singletonEmb u) ![k_u] ω = marginalCount X u k_u ω`. -/
theorem projCount_singletonEmb_eq_marginalCount {Ω : Type*} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} {u : Fin d} {ω : Ω}
    (hω : Tendsto (fun n ↦ renewalEpoch X n ω u) atTop atTop) (k_u : ℕ) :
    projCount X (singletonEmb u) ![k_u] ω = marginalCount X u k_u ω := by
  have hdiv : ∀ i : Fin 1,
      Tendsto (fun n ↦ renewalEpoch (projIncrements X (singletonEmb u)) n ω i) atTop atTop := by
    intro i; fin_cases i
    simpa [← projRenewalEpoch_def] using hω
  rw [projCount_def, multiCount_eq_iInf_marginalCount hdiv ![k_u]]
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
  simp only [huniv, Finset.inf'_singleton, Matrix.cons_val_zero, marginalCount_projIncrements,
    singletonEmb_apply]

private lemma ae_tendsto_renewalEpoch_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : ℕ → Ω → Fin d → ℕ} {u : Fin d}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hu : P.real {ω | X 0 ω u = 0} < 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ renewalEpoch X n ω u) atTop atTop := by
  have := hindep.isProbabilityMeasure
  have hzu : P {ω | coordArr X u 0 ω = 0} < 1 := by
    have hset : {ω | coordArr X u 0 ω = 0} = {ω | X 0 ω u = 0} := by ext ω; simp
    rw [hset]
    exact (measure_lt_one_iff_measureReal_lt_one P _).mpr hu
  filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop
    (iIndepFun_coordArr hindep u) (identDistrib_coordArr hid u) hzu] with ω hω
  simp_rw [arrival_coordArr] at hω
  exact tendsto_natCast_atTop_iff.mp hω

/-- Almost sure agreement of `projCount X (singletonEmb u) ![k_u]` and `marginalCount X u k_u`
under $f^{[u]}(0) < 1$ (`\label{def:marginal-renewal}`). -/
theorem ae_projCount_singletonEmb_eq_marginalCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : ℕ → Ω → Fin d → ℕ} {u : Fin d}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hu : P.real {ω | X 0 ω u = 0} < 1) :
    ∀ᵐ ω ∂P, ∀ k_u : ℕ, projCount X (singletonEmb u) ![k_u] ω = marginalCount X u k_u ω := by
  filter_upwards [ae_tendsto_renewalEpoch_coord hindep hid hu] with ω hω k_u
  exact projCount_singletonEmb_eq_marginalCount hω k_u

/-- Single-coordinate specialization of `projRenewalFunc` (`\label{def:marginal-renewal}`):
$M^{[\{u\}]}(k_u) = M^{[u]}(k_u)$ whenever $\mathbb{P}(X_0^{[u]} = 0) < 1$. -/
theorem projRenewalFunc_singletonEmb_eq_marginalRenewalFunc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {X : ℕ → Ω → Fin d → ℕ} {u : Fin d}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hu : P.real {ω | X 0 ω u = 0} < 1) (k_u : ℕ) :
    projRenewalFunc P X (singletonEmb u) ![k_u] = marginalRenewalFunc P X u k_u := by
  rw [projRenewalFunc_apply, marginalRenewalFunc_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_projCount_singletonEmb_eq_marginalCount hindep hid hu] with ω hω
  exact congrArg Nat.cast (hω k_u)

end CoordinateProjections

section ProjectionStability

/-- Projected cdf identity $F^{[U]} = s_m * f^{[U]}$ (`\label{rem:proj-stability}`). -/
theorem projCDF_eq_convConstOne_mul_projPMF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {d m : ℕ} {X : ℕ → Ω → Fin d → ℕ}
    (hX0 : AEMeasurable (X 0) P) (U : Fin m ↪ Fin d) :
    projCDF P X U = convConstOne m * projPMF P X U := by
  rw [projCDF_def, projPMF_def]
  exact cdfSeq_eq_convConstOne_mul_pmfSeq ((measurable_projVec U).comp_aemeasurable hX0)

/-- Inverse finite-difference identity $f^{[U]} = \delta_m * F^{[U]}$ for projected increments. -/
theorem projPMF_eq_convDiff_mul_projCDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {d m : ℕ} {X : ℕ → Ω → Fin d → ℕ}
    (hX0 : AEMeasurable (X 0) P) (U : Fin m ↪ Fin d) :
    projPMF P X U = convDiff m * projCDF P X U := by
  rw [projPMF_def, projCDF_def]
  exact pmfSeq_eq_convDiff_mul_cdfSeq ((measurable_projVec U).comp_aemeasurable hX0)

private lemma measure_projIncrements_zero_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d m : ℕ} {X : ℕ → Ω → Fin d → ℕ}
    {U : Fin m ↪ Fin d} (hzero : projPMF P X U 0 < 1) :
    P {ω | projIncrements X U 0 ω = 0} < 1 := by
  rw [projPMF_def, pmfSeq_apply] at hzero
  exact (measure_lt_one_iff_measureReal_lt_one P _).mpr hzero

/-- Integrability of the projected counting process `projCount X U k_U` under
$f^{[U]}(0_m) < 1$. -/
theorem integrable_projCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d m : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} {U : Fin m ↪ Fin d}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hzero : projPMF P X U 0 < 1) (k_U : Fin m → ℕ) :
    Integrable (fun ω ↦ (projCount X U k_U ω : ℝ)) P := by
  have := hindep.isProbabilityMeasure
  exact integrable_multiCount (iIndepFun_projIncrements hindep U)
    (identDistrib_projIncrements hid U) (measure_projIncrements_zero_lt_one hzero) k_U

/-- Remark `\label{rem:proj-stability}` (`\eqref{eq:proj-renewal-eq}`, part 1):
the projected renewal function satisfies $M^{[U]} = F^{[U]} + f^{[U]} * M^{[U]}$. -/
theorem projRenewalFunc_eq_renewalEq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d m : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} {U : Fin m ↪ Fin d}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hzero : projPMF P X U 0 < 1) :
    projRenewalFunc P X U = projCDF P X U + projPMF P X U * projRenewalFunc P X U := by
  have := hindep.isProbabilityMeasure
  rw [projRenewalFunc_def, projCDF_def, projPMF_def]
  exact renewalFunc_eq_renewalEq (iIndepFun_projIncrements hindep U)
    (identDistrib_projIncrements hid U) (measure_projIncrements_zero_lt_one hzero)

/-- Remark `\label{rem:proj-stability}` (`\eqref{eq:proj-renewal-eq}`, part 2):
$M^{[U]} = (e_0 - f^{[U]})^{(-1)} * F^{[U]}$. -/
theorem projRenewalFunc_eq_convInv_mul_projCDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m : ℕ} {X : ℕ → Ω → Fin d → ℕ} {U : Fin m ↪ Fin d}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hzero : projPMF P X U 0 < 1) :
    projRenewalFunc P X U = convInv (1 - projPMF P X U) * projCDF P X U := by
  have := hindep.isProbabilityMeasure
  rw [projRenewalFunc_def, projPMF_def, projCDF_def]
  exact renewalFunc_eq_convInv_mul_cdfSeq (iIndepFun_projIncrements hindep U)
    (identDistrib_projIncrements hid U) (measure_projIncrements_zero_lt_one hzero)

/-- Remark `\label{rem:proj-stability}` (embedded batch-free conversion via
`\label{rem:no-batch}`): expressing $M^{[U]}$ through the embedded projected pmf
$f^{[U],*} = \mathrm{embeddedPMFSeq}(f^{[U]})$. -/
theorem projRenewalFunc_eq_embedded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d m : ℕ} {X : ℕ → Ω → Fin d → ℕ} {U : Fin m ↪ Fin d}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hzero : projPMF P X U 0 < 1) :
    projRenewalFunc P X U =
      (1 - projPMF P X U 0)⁻¹ •
          (convInv (1 - embeddedPMFSeq (projPMF P X U)) *
            (convConstOne m * embeddedPMFSeq (projPMF P X U))) +
        (projPMF P X U 0 / (1 - projPMF P X U 0)) • convConstOne m := by
  have := hindep.isProbabilityMeasure
  rw [projRenewalFunc_eq_convInv_mul_projCDF hindep hid hzero,
    projCDF_eq_convConstOne_mul_projPMF (hid 0).aemeasurable_fst U]
  exact convInv_one_sub_mul_cdf_eq_embedded hzero.ne

end ProjectionStability

section MarginalCovariance

/-- Bivariate coordinate pair projection $k \mapsto (k_u, k_v) \in \mathbb{N}^2$
(`\label{prop:cov-marginals}`). -/
def pairVec {d : ℕ} (u v : Fin d) (k : Fin d → ℕ) : Fin 2 → ℕ :=
  ![k u, k v]

/-- Definitional formula for `pairVec`. -/
theorem pairVec_def {d : ℕ} (u v : Fin d) (k : Fin d → ℕ) :
    pairVec u v k = ![k u, k v] := (rfl)

@[simp] theorem pairVec_apply_zero {d : ℕ} (u v : Fin d) (k : Fin d → ℕ) :
    pairVec u v k 0 = k u := (rfl)

@[simp] theorem pairVec_apply_one {d : ℕ} (u v : Fin d) (k : Fin d → ℕ) :
    pairVec u v k 1 = k v := (rfl)

@[simp] theorem pairVec_zero {d : ℕ} (u v : Fin d) :
    pairVec u v 0 = 0 := by
  ext i; fin_cases i <;> rfl

@[simp] theorem pairVec_add {d : ℕ} (u v : Fin d) (k ℓ : Fin d → ℕ) :
    pairVec u v (k + ℓ) = pairVec u v k + pairVec u v ℓ := by
  ext i; fin_cases i <;> rfl

/-- Componentwise dominance of `pairVec u v k` by `![k_u, k_v]`. -/
theorem pairVec_le_iff {d : ℕ} {u v : Fin d} {k : Fin d → ℕ} {k_u k_v : ℕ} :
    pairVec u v k ≤ ![k_u, k_v] ↔ k u ≤ k_u ∧ k v ≤ k_v := by
  simp [Pi.le_def, Fin.forall_fin_two]

/-- Measurability of the bivariate projection `pairVec u v`. -/
@[fun_prop] theorem measurable_pairVec {d : ℕ} (u v : Fin d) :
    Measurable (pairVec u v) :=
  Measurable.of_eval fun i ↦ by
    fin_cases i
    · exact measurable_pi_apply u
    · exact measurable_pi_apply v

/-- Two-coordinate embedding `Fin 2 ↪ Fin d` when `u ≠ v`. -/
def pairEmb {d : ℕ} {u v : Fin d} (huv : u ≠ v) : Fin 2 ↪ Fin d where
  toFun := ![u, v]
  inj' i j h := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h huv
    · exact absurd h huv.symm
    · rfl

/-- Definitional formula for `pairEmb`. -/
theorem pairEmb_def {d : ℕ} {u v : Fin d} (huv : u ≠ v) :
    (pairEmb huv : Fin 2 → Fin d) = ![u, v] := (rfl)

@[simp] theorem pairEmb_zero {d : ℕ} {u v : Fin d} (huv : u ≠ v) :
    pairEmb huv 0 = u := (rfl)

@[simp] theorem pairEmb_one {d : ℕ} {u v : Fin d} (huv : u ≠ v) :
    pairEmb huv 1 = v := (rfl)

/-- For distinct coordinates `u ≠ v`, `pairVec u v` coincides with `projVec (pairEmb huv)`. -/
theorem pairVec_eq_projVec {d : ℕ} {u v : Fin d} (huv : u ≠ v) :
    pairVec u v = projVec (pairEmb huv) := by
  ext k i; fin_cases i <;> rfl

/-- Bivariate increment process $(X_n^{[u]}, X_n^{[v]})_{n \ge 0}$ on $\mathbb{N}^2$
(`\label{prop:cov-marginals}`). -/
def pairIncrements {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ) (u v : Fin d) :
    ℕ → Ω → Fin 2 → ℕ :=
  fun n ω ↦ pairVec u v (X n ω)

/-- Definitional formula for `pairIncrements`. -/
theorem pairIncrements_def {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ) (u v : Fin d) :
    pairIncrements X u v = fun n ω ↦ pairVec u v (X n ω) := (rfl)

@[simp] theorem pairIncrements_apply {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (u v : Fin d) (n : ℕ) (ω : Ω) :
    pairIncrements X u v n ω = pairVec u v (X n ω) := (rfl)

/-- Measurability of `pairIncrements X u v n` when each `X n` is measurable. -/
@[fun_prop] theorem measurable_pairIncrements {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hX : ∀ n, Measurable (X n)) (u v : Fin d) (n : ℕ) :
    Measurable (pairIncrements X u v n) :=
  (measurable_pairVec u v).comp (hX n)

/-- Mutual independence of the bivariate increments `pairIncrements X u v`. -/
theorem iIndepFun_pairIncrements {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P) (u v : Fin d) :
    iIndepFun (pairIncrements X u v) P :=
  hindep.comp (fun _ ↦ pairVec u v) (fun _ ↦ measurable_pairVec u v)

/-- Identical distribution of the bivariate increments `pairIncrements X u v`. -/
theorem identDistrib_pairIncrements {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (u v : Fin d) (n : ℕ) :
    IdentDistrib (pairIncrements X u v n) (pairIncrements X u v 0) P P :=
  (hid n).comp (measurable_pairVec u v)

/-- Renewal chain of `pairIncrements X u v` equals `pairVec u v` of `renewalEpoch X`. -/
theorem renewalEpoch_pairIncrements {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (u v : Fin d) (n : ℕ) (ω : Ω) :
    renewalEpoch (pairIncrements X u v) n ω = pairVec u v (renewalEpoch X n ω) := by
  induction n with
  | zero => simp
  | succ n ih => rw [renewalEpoch_succ, renewalEpoch_succ, ih, pairIncrements_apply, pairVec_add]

/-- Bivariate counting process $N^{[u,v]}(k_u, k_v) = \sup\{n : (S_n^{[u]}, S_n^{[v]}) \le_2
(k_u, k_v)\}$ (`\label{prop:cov-marginals}`). -/
noncomputable def pairCount {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (u v : Fin d) (k : Fin 2 → ℕ) (ω : Ω) : ℕ :=
  multiCount (pairIncrements X u v) k ω

/-- Definitional formula for `pairCount`. -/
theorem pairCount_def {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (u v : Fin d) (k : Fin 2 → ℕ) (ω : Ω) :
    pairCount X u v k ω = multiCount (pairIncrements X u v) k ω := (rfl)

/-- Supremum characterization of $N^{[u,v]}(k_u, k_v)$ (`\label{prop:cov-marginals}`). -/
theorem pairCount_eq_sSup {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (u v : Fin d) (k_u k_v : ℕ) (ω : Ω) :
    pairCount X u v ![k_u, k_v] ω =
      sSup {n : ℕ | renewalEpoch X n ω u ≤ k_u ∧ renewalEpoch X n ω v ≤ k_v} := by
  rw [pairCount_def, multiCount_eq_sSup]
  congr 1; ext n
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, renewalEpoch_pairIncrements, pairVec_le_iff]

/-- Bivariate renewal function $M^{[u,v]}(k_u, k_v) = \mathbb{E}[N^{[u,v]}(k_u, k_v)]$
(`\label{prop:cov-marginals}`). -/
noncomputable def pairRenewalFunc {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (u v : Fin d) : MultiSeq 2 :=
  renewalFunc P (pairIncrements X u v)

/-- Definitional formula for `pairRenewalFunc`. -/
theorem pairRenewalFunc_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (u v : Fin d) :
    pairRenewalFunc P X u v = renewalFunc P (pairIncrements X u v) := (rfl)

@[simp] theorem pairRenewalFunc_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (u v : Fin d) (k : Fin 2 → ℕ) :
    pairRenewalFunc P X u v k = ∫ ω, (pairCount X u v k ω : ℝ) ∂P := by
  rw [pairRenewalFunc_def, renewalFunc_apply]
  rfl

/-- When `u ≠ v`, `pairRenewalFunc P X u v` agrees with `projRenewalFunc P X (pairEmb huv)`. -/
theorem pairRenewalFunc_eq_projRenewalFunc {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) {u v : Fin d} (huv : u ≠ v) :
    pairRenewalFunc P X u v = projRenewalFunc P X (pairEmb huv) := by
  have heq : pairIncrements X u v = projIncrements X (pairEmb huv) := by
    ext n ω i; rw [pairIncrements_apply, projIncrements_apply, pairVec_eq_projVec huv]
  rw [pairRenewalFunc_def, projRenewalFunc_def, heq]

/-- Symmetry $M^{[v,u]}(k_v, k_u) = M^{[u,v]}(k_u, k_v)$ of the bivariate renewal function. -/
theorem pairRenewalFunc_swap {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (u v : Fin d) (k_u k_v : ℕ) :
    pairRenewalFunc P X v u ![k_v, k_u] = pairRenewalFunc P X u v ![k_u, k_v] := by
  rw [pairRenewalFunc_apply, pairRenewalFunc_apply]
  congr 1; ext ω; congr 1
  rw [pairCount_eq_sSup, pairCount_eq_sSup]
  simp_rw [and_comm]

/-- Univariate renewal kernel $\psi_u = (e_0 - f^{[u]})^{(-1)}$ on $\mathbb{N}$
(`\label{prop:cov-marginals}`). -/
noncomputable def marginalKernel {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (u : Fin d) : MultiSeq 1 :=
  convInv (1 - coordPMF P X u)

/-- Definitional formula for `marginalKernel`. -/
theorem marginalKernel_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (u : Fin d) :
    marginalKernel P X u = convInv (1 - coordPMF P X u) := (rfl)

@[simp] theorem marginalKernel_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (u : Fin d) :
    marginalKernel P X u 0 = (1 - P.real {ω | X 0 ω u = 0})⁻¹ := by
  rw [marginalKernel_def, convInv_zero, sub_apply, one_eq_convUnit, convUnit_zero, coordPMF_apply]
  rfl

/-- Axis-supported bivariate kernel $\widetilde{\psi}_{u,v}$ defined from two univariate kernels
$\psi_u, \psi_v$ (`\eqref{eq:psi-tilde-uv}`). -/
def axisKernel (ψ_u ψ_v : MultiSeq 1) : MultiSeq 2 where
  toFun r :=
    if 0 < r 0 ∧ r 1 = 0 then ψ_u ![r 0]
    else if r 0 = 0 ∧ 0 < r 1 then ψ_v ![r 1]
    else if r 0 = 0 ∧ r 1 = 0 then ψ_u 0 + ψ_v 0 - 1
    else 0

/-- Definitional formula for `axisKernel`. -/
theorem axisKernel_def (ψ_u ψ_v : MultiSeq 1) :
    axisKernel ψ_u ψ_v = ⟨fun r ↦
      if 0 < r 0 ∧ r 1 = 0 then ψ_u ![r 0]
      else if r 0 = 0 ∧ 0 < r 1 then ψ_v ![r 1]
      else if r 0 = 0 ∧ r 1 = 0 then ψ_u 0 + ψ_v 0 - 1
      else 0⟩ := (rfl)

@[simp] theorem axisKernel_apply (ψ_u ψ_v : MultiSeq 1) (r : Fin 2 → ℕ) :
    axisKernel ψ_u ψ_v r =
      if 0 < r 0 ∧ r 1 = 0 then ψ_u ![r 0]
      else if r 0 = 0 ∧ 0 < r 1 then ψ_v ![r 1]
      else if r 0 = 0 ∧ r 1 = 0 then ψ_u 0 + ψ_v 0 - 1
      else 0 := (rfl)

/-- Evaluation of `axisKernel` at the origin `0`. -/
theorem axisKernel_zero (ψ_u ψ_v : MultiSeq 1) :
    axisKernel ψ_u ψ_v 0 = ψ_u 0 + ψ_v 0 - 1 := by
  simp

/-- Evaluation of `axisKernel` along the positive first axis `(r_u, 0)` (`\eqref{eq:psi-tilde-uv}`).
-/
theorem axisKernel_pos_zero (ψ_u ψ_v : MultiSeq 1) {r_u : ℕ} (hr : 0 < r_u) :
    axisKernel ψ_u ψ_v ![r_u, 0] = ψ_u ![r_u] := by
  simp [hr]

/-- Evaluation of `axisKernel` along the positive second axis `(0, r_v)`
(`\eqref{eq:psi-tilde-uv}`). -/
theorem axisKernel_zero_pos (ψ_u ψ_v : MultiSeq 1) {r_v : ℕ} (hr : 0 < r_v) :
    axisKernel ψ_u ψ_v ![0, r_v] = ψ_v ![r_v] := by
  simp [hr]

/-- Evaluation of `axisKernel` at `(0, 0)` (`\eqref{eq:psi-tilde-uv}`). -/
theorem axisKernel_zero_zero (ψ_u ψ_v : MultiSeq 1) :
    axisKernel ψ_u ψ_v ![0, 0] = ψ_u 0 + ψ_v 0 - 1 := by
  simp

/-- Vanishing of `axisKernel` strictly inside the positive quadrant (`\eqref{eq:psi-tilde-uv}`). -/
theorem axisKernel_pos_pos (ψ_u ψ_v : MultiSeq 1) {r_u r_v : ℕ} (hu : 0 < r_u) (hv : 0 < r_v) :
    axisKernel ψ_u ψ_v ![r_u, r_v] = 0 := by
  simp [hu, hv, hu.ne', hv.ne']

private lemma vec_zero_one : (![0] : Fin 1 → ℕ) = 0 := by
  ext i; fin_cases i; rfl

private lemma sum_boxIic_two (k_u k_v : ℕ) (g : (Fin 2 → ℕ) → ℝ) :
    ∑ r ∈ boxIic (![k_u, k_v] : Fin 2 → ℕ), g r =
      ∑ r_u ∈ Finset.Iic k_u, ∑ r_v ∈ Finset.Iic k_v, g ![r_u, r_v] := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij' (fun p _ ↦ ![p.1, p.2]) (fun r _ ↦ (r 0, r 1)) ?_ ?_ ?_ ?_ ?_).symm
  · intro ⟨r_u, r_v⟩ hp
    rw [Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic] at hp
    rw [mem_boxIic]
    intro i; fin_cases i <;> simp [hp.1, hp.2]
  · intro r hr
    rw [mem_boxIic] at hr
    rw [Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic]
    exact ⟨hr 0, hr 1⟩
  · intro ⟨r_u, r_v⟩ _; rfl
  · intro r _; ext i; fin_cases i <;> rfl
  · intro ⟨r_u, r_v⟩ _; rfl

private lemma mul_axisKernel_apply_eq (M : MultiSeq 2) (ψ_u ψ_v : MultiSeq 1) (k_u k_v : ℕ) :
    (M * axisKernel ψ_u ψ_v) ![k_u, k_v] =
      M ![k_u, k_v] +
        (∑ r_v ∈ Finset.Iic k_v,
          M ![k_u, k_v - r_v] * (ψ_v ![r_v] - if r_v = 0 then 1 else 0)) +
        (∑ r_u ∈ Finset.Iic k_u,
          M ![k_u - r_u, k_v] * (ψ_u ![r_u] - if r_u = 0 then 1 else 0)) := by
  rw [mul_comm, mul_apply, sum_boxIic_two]
  have hsub : ∀ r_u r_v : ℕ,
      (![k_u, k_v] : Fin 2 → ℕ) - ![r_u, r_v] = ![k_u - r_u, k_v - r_v] := fun r_u r_v ↦ by
    ext i; fin_cases i <;> rfl
  simp_rw [hsub]
  have h0u : (0 : ℕ) ∈ Finset.Iic k_u := Finset.mem_Iic.mpr (Nat.zero_le k_u)
  have h0v : (0 : ℕ) ∈ Finset.Iic k_v := Finset.mem_Iic.mpr (Nat.zero_le k_v)
  rw [← Finset.add_sum_erase _ _ h0u]
  rw [← Finset.add_sum_erase (Finset.Iic k_v) _ h0v]
  have hru_pos : ∀ r_u ∈ (Finset.Iic k_u).erase 0,
      ∑ r_v ∈ Finset.Iic k_v, axisKernel ψ_u ψ_v ![r_u, r_v] * M ![k_u - r_u, k_v - r_v] =
        ψ_u ![r_u] * M ![k_u - r_u, k_v] := by
    intro r_u hru
    have hpos : 0 < r_u := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hru)
    rw [← Finset.add_sum_erase _ _ h0v, Nat.sub_zero, axisKernel_pos_zero _ _ hpos]
    have hz : ∑ r_v ∈ (Finset.Iic k_v).erase 0,
        axisKernel ψ_u ψ_v ![r_u, r_v] * M ![k_u - r_u, k_v - r_v] = 0 :=
      Finset.sum_eq_zero fun r_v hrv ↦ by
        rw [axisKernel_pos_pos _ _ hpos (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hrv)),
          zero_mul]
    rw [hz, add_zero]
  rw [Finset.sum_congr rfl hru_pos]
  have hrv_pos : ∀ r_v ∈ (Finset.Iic k_v).erase 0,
      axisKernel ψ_u ψ_v ![0, r_v] * M ![k_u - 0, k_v - r_v] =
        M ![k_u, k_v - r_v] * (ψ_v ![r_v] - if r_v = 0 then 1 else 0) := by
    intro r_v hrv
    have hne : r_v ≠ 0 := Finset.ne_of_mem_erase hrv
    rw [Nat.sub_zero, axisKernel_zero_pos _ _ (Nat.pos_of_ne_zero hne), ite_eq_right hne, sub_zero,
      mul_comm]
  rw [Finset.sum_congr rfl hrv_pos]
  have hru_pos' : ∀ r_u ∈ (Finset.Iic k_u).erase 0,
      ψ_u ![r_u] * M ![k_u - r_u, k_v] =
        M ![k_u - r_u, k_v] * (ψ_u ![r_u] - if r_u = 0 then 1 else 0) := by
    intro r_u hru
    have hne : r_u ≠ 0 := Finset.ne_of_mem_erase hru
    rw [ite_eq_right hne, sub_zero, mul_comm]
  rw [Finset.sum_congr rfl hru_pos']
  conv_rhs =>
    rw [← Finset.add_sum_erase (Finset.Iic k_v) _ h0v,
      ← Finset.add_sum_erase (Finset.Iic k_u) _ h0u]
  rw [Nat.sub_zero, axisKernel_zero_zero]
  simp only [Nat.sub_zero, ite_true, vec_zero_one]
  ring

/-- Equation `\eqref{eq:diag-part}` (`\label{prop:cov-marginals}`): the diagonal survival sum
equals the bivariate renewal function $M^{[u,v]}(k_u, k_v)$. -/
theorem hasSum_diag_pairRenewalFunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} {u : Fin d}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hu : P.real {ω | X 0 ω u = 0} < 1) (v : Fin d) (k_u k_v : ℕ) :
    HasSum (fun n : ℕ ↦
      P.real {ω | renewalEpoch X (n + 1) ω u ≤ k_u ∧ renewalEpoch X (n + 1) ω v ≤ k_v})
      (pairRenewalFunc P X u v ![k_u, k_v]) := by
  have := hindep.isProbabilityMeasure
  have hz : P {ω | pairIncrements X u v 0 ω = 0} < 1 := by
    refine lt_of_le_of_lt (measure_mono fun ω hω ↦ ?_)
      ((measure_lt_one_iff_measureReal_lt_one P _).mpr hu)
    simpa using congr_fun hω 0
  have hs := hasSum_cdfSeq_renewalFunc (iIndepFun_pairIncrements hindep u v)
    (identDistrib_pairIncrements hid u v) hz ![k_u, k_v]
  rw [pairRenewalFunc_def]
  refine hs.congr_fun fun n ↦ ?_
  rw [cdfSeq_apply]
  congr 1; ext ω
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, renewalEpoch_pairIncrements, pairVec_le_iff]

private lemma measure_epoch_le_add_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (u v : Fin d) (a b k_u k_v : ℕ) :
    P {ω | renewalEpoch X a ω u ≤ k_u ∧ renewalEpoch X (a + b) ω v ≤ k_v} =
      ∑ r_v ∈ Finset.Iic k_v,
        P {ω | renewalEpoch X a ω u ≤ k_u ∧ renewalEpoch X a ω v ≤ k_v - r_v} *
          ENNReal.ofReal ((coordPMF P X v ^ b) ![r_v]) := by
  have := hindep.isProbabilityMeasure
  have hXmeas : ∀ m, AEMeasurable (X m) P := fun m ↦ (hid m).aemeasurable_fst
  let R : Ω → ℕ := fun ω ↦ renewalEpoch (fun j ↦ X (a + j)) b ω v
  have hdisj_idx : Disjoint (Finset.range a) (Finset.Ico a (a + b)) :=
    Finset.disjoint_left.mpr fun i hi hj ↦ by
      rw [Finset.mem_range] at hi; rw [Finset.mem_Ico] at hj; omega
  have hind_fin := hindep.indepFun_finset₀ (Finset.range a) (Finset.Ico a (a + b)) hdisj_idx hXmeas
  let φ : (Finset.range a → Fin d → ℕ) → Fin 2 → ℕ :=
    fun g ↦ pairVec u v (∑ i ∈ (Finset.range a).attach, g i)
  let ψ : (Finset.Ico a (a + b) → Fin d → ℕ) → ℕ :=
    fun h ↦ ∑ j ∈ (Finset.Ico a (a + b)).attach, h j v
  have hφ : Measurable φ := (measurable_pairVec u v).comp
    (Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i)
  have hψ : Measurable ψ := Finset.measurable_fun_sum _ fun j _ ↦
    (measurable_pi_apply v).comp (measurable_pi_apply j)
  have hind_pair : IndepFun (fun ω ↦ pairVec u v (renewalEpoch X a ω)) R P := by
    have heq1 : (φ ∘ fun ω (i : Finset.range a) ↦ X i ω) =
        fun ω ↦ pairVec u v (renewalEpoch X a ω) := by
      ext ω i
      simp only [Function.comp_apply, φ, renewalEpoch_def]
      rw [Finset.sum_attach (Finset.range a) (fun j ↦ X j ω)]
    have heq2 : (ψ ∘ fun ω (j : Finset.Ico a (a + b)) ↦ X j ω) = R := by
      ext ω
      simp only [Function.comp_apply, ψ, R, renewalEpoch_def, Finset.sum_apply]
      rw [Finset.sum_attach (Finset.Ico a (a + b)) (fun j ↦ X j ω v),
        Finset.sum_Ico_eq_sum_range (fun m ↦ X m ω v) a (a + b), Nat.add_sub_cancel_left]
    rw [← heq1, ← heq2]
    exact hind_fin.comp hφ hψ
  have hpart : {ω | renewalEpoch X a ω u ≤ k_u ∧ renewalEpoch X (a + b) ω v ≤ k_v} =
      ⋃ r_v ∈ Finset.Iic k_v,
        ({ω | renewalEpoch X a ω u ≤ k_u ∧ renewalEpoch X a ω v ≤ k_v - r_v} ∩
          {ω | R ω = r_v}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_Iic]
    have hadd : renewalEpoch X (a + b) ω v = renewalEpoch X a ω v + R ω := by
      simpa [R] using congr_fun (renewalEpoch_add X a b ω) v
    rw [hadd]
    refine ⟨fun ⟨hu_le, hv_le⟩ ↦ ⟨R ω, by omega, ⟨hu_le, by omega⟩, rfl⟩, ?_⟩
    rintro ⟨r_v, hrv, ⟨hu_le, hv_sub⟩, rfl⟩
    exact ⟨hu_le, by omega⟩
  have hpdisj : Set.PairwiseDisjoint (Finset.Iic k_v : Set ℕ)
      (fun r_v ↦ {ω | renewalEpoch X a ω u ≤ k_u ∧ renewalEpoch X a ω v ≤ k_v - r_v} ∩
        {ω | R ω = r_v}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hSa : AEMeasurable (fun ω ↦ pairVec u v (renewalEpoch X a ω)) P :=
    (measurable_pairVec u v).comp_aemeasurable (aemeasurable_renewalEpoch hXmeas a)
  have hR_meas : AEMeasurable R P :=
    (measurable_pi_apply v).comp_aemeasurable
      (aemeasurable_renewalEpoch (fun j ↦ hXmeas (a + j)) b)
  have hnull : ∀ r_v ∈ Finset.Iic k_v, NullMeasurableSet
      ({ω | renewalEpoch X a ω u ≤ k_u ∧ renewalEpoch X a ω v ≤ k_v - r_v} ∩
        {ω | R ω = r_v}) P := fun r_v _ ↦ by
    have hs1 : {ω | renewalEpoch X a ω u ≤ k_u ∧ renewalEpoch X a ω v ≤ k_v - r_v} =
        (fun ω ↦ pairVec u v (renewalEpoch X a ω)) ⁻¹'
          (boxIic ![k_u, k_v - r_v] : Set (Fin 2 → ℕ)) := by
      ext ω; rw [Set.mem_preimage, Finset.mem_coe, mem_boxIic, pairVec_le_iff]; rfl
    rw [hs1]
    exact (hSa.nullMeasurableSet_preimage (Finset.measurableSet _)).inter
      (hR_meas.nullMeasurableSet_preimage (measurableSet_singleton r_v))
  rw [hpart, measure_biUnion_finset₀ hpdisj.aedisjoint hnull]
  refine Finset.sum_congr rfl fun r_v _ ↦ ?_
  have hinter : P ({ω | renewalEpoch X a ω u ≤ k_u ∧ renewalEpoch X a ω v ≤ k_v - r_v} ∩
      {ω | R ω = r_v}) =
      P {ω | renewalEpoch X a ω u ≤ k_u ∧ renewalEpoch X a ω v ≤ k_v - r_v} *
        P {ω | R ω = r_v} := by
    have hs1 : {ω | renewalEpoch X a ω u ≤ k_u ∧ renewalEpoch X a ω v ≤ k_v - r_v} =
        (fun ω ↦ pairVec u v (renewalEpoch X a ω)) ⁻¹'
          (boxIic ![k_u, k_v - r_v] : Set (Fin 2 → ℕ)) := by
      ext ω; rw [Set.mem_preimage, Finset.mem_coe, mem_boxIic, pairVec_le_iff]; rfl
    rw [hs1]
    exact indepFun_iff_measure_inter_preimage_eq_mul.mp hind_pair _ {r_v}
      (Finset.measurableSet _) (measurableSet_singleton r_v)
  rw [hinter]
  congr 1
  let Y : ℕ → Ω → Fin 1 → ℕ := fun j ↦ projIncrements X (singletonEmb v) (a + j)
  have hY_indep : iIndepFun Y P :=
    (iIndepFun_projIncrements hindep (singletonEmb v)).precomp (add_right_injective a)
  have hY_id : ∀ j, IdentDistrib (Y j) (Y 0) P P := fun j ↦
    (identDistrib_projIncrements hid (singletonEmb v) (a + j)).trans
      (identDistrib_projIncrements hid (singletonEmb v) a).symm
  have hY_pmf : pmfSeq P (Y 0) = coordPMF P X v := by
    ext k
    rw [coordPMF_def, projPMF_def, pmfSeq_apply, pmfSeq_apply, measureReal_def, measureReal_def]
    congr 1
    exact (identDistrib_projIncrements hid (singletonEmb v) a).measure_mem_eq
      (measurableSet_singleton k)
  have hR_eq : {ω | R ω = r_v} = {ω | renewalEpoch Y b ω = ![r_v]} := by
    ext ω
    have hepoch : renewalEpoch Y b ω 0 = R ω :=
      projRenewalEpoch_apply (fun j ↦ X (a + j)) (singletonEmb v) b ω 0
    simp [funext_iff, Fin.forall_fin_one, hepoch]
  have hreal : P.real {ω | R ω = r_v} = (coordPMF P X v ^ b) ![r_v] := by
    rw [hR_eq, ← pmfSeq_apply, pmfSeq_renewalEpoch hY_indep hY_id b, hY_pmf]
  rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]

/-- Equation `\eqref{eq:cond-step}` (`\label{prop:cov-marginals}`): conditioning on the increment
$S_{a+b}^{[v]} - S_a^{[v]}$ decomposes $\mathbb{P}(S_a^{[u]} \le k_u, S_{a+b}^{[v]} \le k_v)$ via
the $b$-fold convolution power of `coordPMF P X v`. -/
theorem measureReal_epoch_le_add_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (u v : Fin d) (a b k_u k_v : ℕ) :
    P.real {ω | renewalEpoch X a ω u ≤ k_u ∧ renewalEpoch X (a + b) ω v ≤ k_v} =
      ∑ r_v ∈ Finset.Iic k_v,
        P.real {ω | renewalEpoch X a ω u ≤ k_u ∧ renewalEpoch X a ω v ≤ k_v - r_v} *
          (coordPMF P X v ^ b) ![r_v] := by
  have := hindep.isProbabilityMeasure
  have hpow_nn : ∀ r_v : ℕ, 0 ≤ (coordPMF P X v ^ b) ![r_v] := fun r_v ↦ by
    rw [coordPMF_def, projPMF_def, ← pmfSeq_renewalEpoch
      (iIndepFun_projIncrements hindep (singletonEmb v))
      (identDistrib_projIncrements hid (singletonEmb v)) b]
    exact pmfSeq_nonneg _ _ _
  rw [measureReal_def, measure_epoch_le_add_eq_sum hindep hid u v a b k_u k_v,
    ENNReal.toReal_sum fun r_v _ ↦ ENNReal.mul_ne_top (measure_ne_top P _) ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun r_v _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hpow_nn r_v), ← measureReal_def]

private lemma ennreal_tsum_finsetSum {ι α : Type*} (s : Finset α) (f : α → ι → ℝ≥0∞) :
    (∑' i : ι, ∑ x ∈ s, f x i) = ∑ x ∈ s, ∑' i : ι, f x i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp_rw [Finset.sum_insert ha, tsum_add, ih]

private lemma ennreal_ofReal_sum_of_nonneg {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    ENNReal.ofReal (∑ x ∈ s, f x) = ∑ x ∈ s, ENNReal.ofReal (f x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ENNReal.ofReal_add (hf a (Finset.mem_insert_self a s))
        (Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)),
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]

private lemma ennreal_sum_add_tsum_nat_add (f : ℕ → ℝ≥0∞) (k : ℕ) :
    (∑ i ∈ Finset.range k, f i) + (∑' m : ℕ, f (m + k)) = ∑' i : ℕ, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, Finset.sum_range_succ, add_assoc]
    congr 1
    conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable, zero_add]
    congr 1; exact tsum_congr fun m ↦ congrArg f (Nat.add_right_comm m 1 k).symm

/-- Neumann series $\sum_{m \ge 0} f^{[u],(m)}(r) = \psi_u(r)$ for the univariate renewal kernel
`marginalKernel` under $\mathbb{P}(X_0^{[u]} = 0) < 1$ (`\label{prop:cov-marginals}`). -/
theorem hasSum_pow_coordPMF_marginalKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {X : ℕ → Ω → Fin d → ℕ} {u : Fin d}
    (hu : P.real {ω | X 0 ω u = 0} < 1) (r : ℕ) :
    HasSum (fun m : ℕ ↦ (coordPMF P X u ^ m) ![r]) (marginalKernel P X u ![r]) := by
  have habs : |coordPMF P X u 0| < 1 := by
    rw [abs_of_nonneg (by rw [coordPMF_apply]; exact measureReal_nonneg), coordPMF_apply]
    exact hu
  rw [marginalKernel_def]
  exact hasSum_pow_convInv_one_sub (coordPMF P X u) habs ![r]

private lemma coordPMF_pow_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (u : Fin d) (m r : ℕ) :
    0 ≤ (coordPMF P X u ^ m) ![r] := by
  rw [coordPMF_def, projPMF_def, ← pmfSeq_renewalEpoch
    (iIndepFun_projIncrements hindep (singletonEmb u))
    (identDistrib_projIncrements hid (singletonEmb u)) m]
  exact pmfSeq_nonneg _ _ _

private lemma hasSum_pow_succ_coordPMF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : ℕ → Ω → Fin d → ℕ} {u : Fin d}
    (hu : P.real {ω | X 0 ω u = 0} < 1) (r : ℕ) :
    HasSum (fun m : ℕ ↦ (coordPMF P X u ^ (m + 1)) ![r])
      (marginalKernel P X u ![r] - if r = 0 then 1 else 0) := by
  have hs0 := (hasSum_nat_add_iff' 1).mpr (hasSum_pow_coordPMF_marginalKernel hu r)
  rw [Finset.sum_range_one, pow_zero, one_eq_convUnit, convUnit_apply] at hs0
  have hz : (![r] : Fin 1 → ℕ) = 0 ↔ r = 0 := by simp [funext_iff]
  simpa [if_congr hz rfl rfl] using hs0

private lemma hasSum_real_nonneg {f : ℕ → ℝ} {s : ℝ} (hnn : ∀ n, 0 ≤ f n) (hs : HasSum f s) :
    0 ≤ s := by
  rw [← hs.tsum_eq]; exact tsum_nonneg hnn

private lemma offDiag_sum_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    {w : Fin d} (hw : P.real {ω | X 0 ω w = 0} < 1) (M : MultiSeq 2)
    (hM : ∀ k, 0 ≤ M k) (s : Finset ℕ) (idx : ℕ → Fin 2 → ℕ) :
    0 ≤ ∑ r ∈ s, M (idx r) * (marginalKernel P X w ![r] - if r = 0 then 1 else 0) := by
  have := hindep.isProbabilityMeasure
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (hM (idx r))
    (hasSum_real_nonneg (fun m ↦ coordPMF_pow_nonneg hindep hid w (m + 1) r)
      (hasSum_pow_succ_coordPMF hw r))

private lemma tsum_offDiag_measure_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    {u v : Fin d} (hu : P.real {ω | X 0 ω u = 0} < 1) (hv : P.real {ω | X 0 ω v = 0} < 1)
    (k_u k_v : ℕ) :
    (∑' n : ℕ, ∑' m : ℕ,
      P {ω | renewalEpoch X (n + 1) ω u ≤ k_u ∧
        renewalEpoch X (n + 1 + (m + 1)) ω v ≤ k_v}) =
      ENNReal.ofReal (∑ r_v ∈ Finset.Iic k_v,
        pairRenewalFunc P X u v ![k_u, k_v - r_v] *
          (marginalKernel P X v ![r_v] - if r_v = 0 then 1 else 0)) := by
  have := hindep.isProbabilityMeasure
  simp_rw [measure_epoch_le_add_eq_sum hindep hid u v _ _ k_u k_v]
  simp_rw [ennreal_tsum_finsetSum (Finset.Iic k_v)]
  have hterm_nn : ∀ r_v ∈ Finset.Iic k_v,
      0 ≤ pairRenewalFunc P X u v ![k_u, k_v - r_v] *
        (marginalKernel P X v ![r_v] - if r_v = 0 then 1 else 0) := fun r_v _ ↦
    mul_nonneg (by rw [pairRenewalFunc_def]; exact renewalFunc_nonneg _ _ _)
      (hasSum_real_nonneg (fun m ↦ coordPMF_pow_nonneg hindep hid v (m + 1) r_v)
        (hasSum_pow_succ_coordPMF hv r_v))
  rw [ennreal_ofReal_sum_of_nonneg _ _ hterm_nn]
  refine Finset.sum_congr rfl fun r_v _ ↦ ?_
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  have hdiag := hasSum_diag_pairRenewalFunc hindep hid hu v k_u (k_v - r_v)
  have h1 : (∑' n : ℕ,
      P {ω | renewalEpoch X (n + 1) ω u ≤ k_u ∧ renewalEpoch X (n + 1) ω v ≤ k_v - r_v}) =
      ENNReal.ofReal (pairRenewalFunc P X u v ![k_u, k_v - r_v]) := by
    have hconv : ∀ n : ℕ,
        P {ω | renewalEpoch X (n + 1) ω u ≤ k_u ∧ renewalEpoch X (n + 1) ω v ≤ k_v - r_v} =
          ENNReal.ofReal (P.real {ω | renewalEpoch X (n + 1) ω u ≤ k_u ∧
            renewalEpoch X (n + 1) ω v ≤ k_v - r_v}) :=
      fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    simp_rw [hconv]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hdiag.summable, hdiag.tsum_eq]
  have hpsi := hasSum_pow_succ_coordPMF hv r_v
  have h2 : (∑' m : ℕ, ENNReal.ofReal ((coordPMF P X v ^ (m + 1)) ![r_v])) =
      ENNReal.ofReal (marginalKernel P X v ![r_v] - if r_v = 0 then 1 else 0) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ coordPMF_pow_nonneg hindep hid v (m + 1) r_v)
      hpsi.summable, hpsi.tsum_eq]
  rw [h1, h2, ← ENNReal.ofReal_mul (by rw [pairRenewalFunc_def]; exact renewalFunc_nonneg _ _ _)]

private lemma natCast_eq_tsum_ite_le (N : ℕ) :
    (N : ℝ≥0∞) = ∑' n : ℕ, if n + 1 ≤ N then 1 else 0 := by
  rw [tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn; exact ite_eq_right (by omega)]
  calc (N : ℝ≥0∞) = ∑ _n ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
    _ = ∑ n ∈ Finset.range N, if n + 1 ≤ N then 1 else 0 :=
        Finset.sum_congr rfl fun n hn ↦ (ite_eq_left (by rw [Finset.mem_range] at hn; omega)).symm

private lemma tsum_double_split (g : ℕ → ℕ → ℝ≥0∞) :
    (∑' n_u : ℕ, ∑' n_v : ℕ, g n_u n_v) =
      (∑' n : ℕ, g n n) +
        (∑' n : ℕ, ∑' m : ℕ, g n (n + 1 + m)) +
        (∑' n : ℕ, ∑' m : ℕ, g (n + 1 + m) n) := by
  have hrow : ∀ n_u : ℕ, (∑' n_v : ℕ, g n_u n_v) =
      (∑ n_v ∈ Finset.range n_u, g n_u n_v) + g n_u n_u +
        ∑' m : ℕ, g n_u (n_u + 1 + m) := fun n_u ↦ by
    rw [← ennreal_sum_add_tsum_nat_add (g n_u) (n_u + 1), Finset.sum_range_succ]
    congr 1; refine tsum_congr fun m ↦ congrArg (g n_u) (Nat.add_comm m (n_u + 1))
  simp_rw [hrow, tsum_add]
  have hlow : (∑' n_u : ℕ, ∑ n_v ∈ Finset.range n_u, g n_u n_v) =
      ∑' n_v : ℕ, ∑' m : ℕ, g (n_v + 1 + m) n_v := by
    have hfin : ∀ n_u : ℕ, (∑ n_v ∈ Finset.range n_u, g n_u n_v) =
        ∑' n_v : ℕ, if n_v < n_u then g n_u n_v else 0 := fun n_u ↦ by
      symm
      rw [tsum_eq_sum (s := Finset.range n_u) fun n_v hnv ↦ by
        rw [Finset.mem_range] at hnv; exact ite_eq_right hnv]
      exact Finset.sum_congr rfl fun n_v hnv ↦ ite_eq_left (Finset.mem_range.mp hnv)
    simp_rw [hfin]
    rw [tsum_comm]
    refine tsum_congr fun n_v ↦ ?_
    rw [← ennreal_sum_add_tsum_nat_add _ (n_v + 1)]
    have hz : (∑ n_u ∈ Finset.range (n_v + 1), if n_v < n_u then g n_u n_v else 0) = 0 :=
      Finset.sum_eq_zero fun n_u hnu ↦ ite_eq_right (by rw [Finset.mem_range] at hnu; omega)
    rw [hz, zero_add]
    refine tsum_congr fun m ↦ ?_
    rw [ite_eq_left (by omega)]
    exact congrArg (fun x ↦ g x n_v) (Nat.add_comm m (n_v + 1))
  rw [hlow]
  abel

private lemma mul_axisKernel_pairRenewalFunc_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {X : ℕ → Ω → Fin d → ℕ} {u v : Fin d}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hu : P.real {ω | X 0 ω u = 0} < 1) (hv : P.real {ω | X 0 ω v = 0} < 1) (k_u k_v : ℕ) :
    0 ≤ (pairRenewalFunc P X u v *
      axisKernel (marginalKernel P X u) (marginalKernel P X v)) ![k_u, k_v] := by
  have hM : ∀ k, 0 ≤ pairRenewalFunc P X u v k := fun k ↦ by
    rw [pairRenewalFunc_def]; exact renewalFunc_nonneg _ _ _
  rw [mul_axisKernel_apply_eq]
  exact add_nonneg
    (add_nonneg (hM _) (offDiag_sum_nonneg hindep hid hv _ hM _ fun r_v ↦ ![k_u, k_v - r_v]))
    (offDiag_sum_nonneg hindep hid hu _ hM _ fun r_u ↦ ![k_u - r_u, k_v])

private lemma lintegral_mul_marginalCount_ennreal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : ℕ → Ω → Fin d → ℕ} {u v : Fin d}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hu : P.real {ω | X 0 ω u = 0} < 1) (hv : P.real {ω | X 0 ω v = 0} < 1) (k_u k_v : ℕ) :
    ∫⁻ ω, ((marginalCount X u k_u ω : ℝ≥0∞) * (marginalCount X v k_v ω : ℝ≥0∞)) ∂P =
      ENNReal.ofReal
        ((pairRenewalFunc P X u v *
          axisKernel (marginalKernel P X u) (marginalKernel P X v)) ![k_u, k_v]) := by
  have := hindep.isProbabilityMeasure
  have hXmeas : ∀ m, AEMeasurable (X m) P := fun m ↦ (hid m).aemeasurable_fst
  let E : ℕ → ℕ → Set Ω := fun n_u n_v ↦
    {ω | renewalEpoch X (n_u + 1) ω u ≤ k_u ∧ renewalEpoch X (n_v + 1) ω v ≤ k_v}
  have hae : (fun ω ↦ (marginalCount X u k_u ω : ℝ≥0∞) * (marginalCount X v k_v ω : ℝ≥0∞)) =ᵐ[P]
      fun ω ↦ ∑' p : ℕ × ℕ, (E p.1 p.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    filter_upwards [ae_tendsto_renewalEpoch_coord hindep hid hu,
      ae_tendsto_renewalEpoch_coord hindep hid hv] with ω hωu hωv
    rw [natCast_eq_tsum_ite_le (marginalCount X u k_u ω),
      natCast_eq_tsum_ite_le (marginalCount X v k_v ω)]
    simp_rw [le_marginalCount_iff hωu, le_marginalCount_iff hωv]
    rw [← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [tsum_prod']
    refine tsum_congr fun n_u ↦ tsum_congr fun n_v ↦ ?_
    by_cases h1 : renewalEpoch X (n_u + 1) ω u ≤ k_u <;>
      by_cases h2 : renewalEpoch X (n_v + 1) ω v ≤ k_v <;>
      simp [E, Set.indicator, h1, h2]
  have hnull : ∀ p : ℕ × ℕ, NullMeasurableSet (E p.1 p.2) P := fun ⟨n_u, n_v⟩ ↦ by
    have h1 : NullMeasurableSet {ω | renewalEpoch X (n_u + 1) ω u ≤ k_u} P :=
      ((measurable_pi_apply u).comp_aemeasurable
        (aemeasurable_renewalEpoch hXmeas (n_u + 1))).nullMeasurableSet_preimage measurableSet_Iic
    have h2 : NullMeasurableSet {ω | renewalEpoch X (n_v + 1) ω v ≤ k_v} P :=
      ((measurable_pi_apply v).comp_aemeasurable
        (aemeasurable_renewalEpoch hXmeas (n_v + 1))).nullMeasurableSet_preimage measurableSet_Iic
    exact h1.inter h2
  rw [lintegral_congr_ae hae, lintegral_tsum fun p ↦ aemeasurable_const.indicator₀ (hnull p)]
  have hind_int : ∀ p : ℕ × ℕ,
      ∫⁻ ω, (E p.1 p.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P = P (E p.1 p.2) := fun p ↦ by
    rw [lintegral_indicator_const₀ (hnull p), one_mul]
  simp_rw [hind_int]
  rw [tsum_prod (f := fun n_u n_v ↦ P (E n_u n_v)), tsum_double_split]
  have hdiag_sum := hasSum_diag_pairRenewalFunc hindep hid hu v k_u k_v
  have hdiag : (∑' n : ℕ, P (E n n)) = ENNReal.ofReal (pairRenewalFunc P X u v ![k_u, k_v]) := by
    have hc : ∀ n : ℕ, P (E n n) = ENNReal.ofReal (P.real (E n n)) :=
      fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    simp_rw [hc]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hdiag_sum.summable,
      hdiag_sum.tsum_eq]
  have hup := tsum_offDiag_measure_eq hindep hid hu hv k_u k_v
  have hlow_raw := tsum_offDiag_measure_eq hindep hid hv hu k_v k_u
  have hlow : (∑' n : ℕ, ∑' m : ℕ, P (E (n + 1 + m) n)) =
      ENNReal.ofReal (∑ r_u ∈ Finset.Iic k_u,
        pairRenewalFunc P X u v ![k_u - r_u, k_v] *
          (marginalKernel P X u ![r_u] - if r_u = 0 then 1 else 0)) := by
    have hev : ∀ n m : ℕ, E (n + 1 + m) n =
        {ω | renewalEpoch X (n + 1) ω v ≤ k_v ∧ renewalEpoch X (n + 1 + (m + 1)) ω u ≤ k_u} :=
      fun n m ↦ by
        ext ω; simp only [E, Set.mem_ofPred_eq]
        have hidx : n + 1 + m + 1 = n + 1 + (m + 1) := by omega
        rw [hidx, and_comm]
    simp_rw [hev]
    rw [hlow_raw]
    congr 1; refine Finset.sum_congr rfl fun r_u _ ↦ ?_
    rw [pairRenewalFunc_swap]
  have hexp_up : ∀ n m : ℕ, E n (n + 1 + m) =
      {ω | renewalEpoch X (n + 1) ω u ≤ k_u ∧ renewalEpoch X (n + 1 + (m + 1)) ω v ≤ k_v} :=
    fun n m ↦ by
      have hidx : n + 1 + m + 1 = n + 1 + (m + 1) := Nat.add_assoc (n + 1) m 1
      simp only [E, hidx]
  simp_rw [hexp_up]
  rw [hdiag, hup, hlow]
  have hM : ∀ k, 0 ≤ pairRenewalFunc P X u v k := fun k ↦ by
    rw [pairRenewalFunc_def]; exact renewalFunc_nonneg _ _ _
  have hnn_d : 0 ≤ pairRenewalFunc P X u v ![k_u, k_v] := hM _
  have hnn_u := offDiag_sum_nonneg hindep hid hv _ hM (Finset.Iic k_v)
    fun r_v ↦ ![k_u, k_v - r_v]
  have hnn_l := offDiag_sum_nonneg hindep hid hu _ hM (Finset.Iic k_u)
    fun r_u ↦ ![k_u - r_u, k_v]
  rw [← ENNReal.ofReal_add hnn_d hnn_u, ← ENNReal.ofReal_add (add_nonneg hnn_d hnn_u) hnn_l,
    ← mul_axisKernel_apply_eq]

private lemma aemeasurable_marginalCount_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : ℕ → Ω → Fin d → ℕ} (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (u : Fin d) (k_u : ℕ) :
    AEMeasurable (fun ω ↦ (marginalCount X u k_u ω : ℝ)) P := by
  have hT : ∀ n, AEMeasurable (coordArr X u n) P := fun n ↦ by
    rw [funext (coordArr_apply X u n)]
    exact (measurable_of_countable fun k : Fin d → ℕ ↦ (k u : ℝ≥0)).comp_aemeasurable
      (hid n).aemeasurable_fst
  rw [show (fun ω ↦ (marginalCount X u k_u ω : ℝ)) =
      Nat.cast ∘ TauCeti.Probability.renewalCountNat (coordArr X u) (k_u : ℝ≥0) by
    ext ω; simp]
  exact (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
    (TauCeti.Probability.aemeasurable_renewalCountNat hT (k_u : ℝ≥0))

/-- Integrability of the product $N^{[u]}(k_u) N^{[v]}(k_v)$ of two marginal counts
(`\label{prop:cov-marginals}`). -/
theorem integrable_mul_marginalCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} {u v : Fin d}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hu : P.real {ω | X 0 ω u = 0} < 1) (hv : P.real {ω | X 0 ω v = 0} < 1) (k_u k_v : ℕ) :
    Integrable (fun ω ↦ (marginalCount X u k_u ω : ℝ) * (marginalCount X v k_v ω : ℝ)) P := by
  refine ⟨((aemeasurable_marginalCount_real hid u k_u).mul
    (aemeasurable_marginalCount_real hid v k_v)).aestronglyMeasurable, ?_⟩
  have hen : (fun ω ↦ ‖(marginalCount X u k_u ω : ℝ) * (marginalCount X v k_v ω : ℝ)‖ₑ) =
      fun ω ↦ (marginalCount X u k_u ω : ℝ≥0∞) * (marginalCount X v k_v ω : ℝ≥0∞) := by
    ext ω; simp only [eNorm_mul, Real.eNorm_natCast]
  rw [HasFiniteIntegral, lintegral_congr (congr_fun hen),
    lintegral_mul_marginalCount_ennreal hindep hid hu hv k_u k_v]
  exact ENNReal.ofReal_lt_top

/-- Square-integrability (`MemLp · 2 P`) of every non-degenerate marginal renewal count
$N^{[u]}(k_u)$ (`\label{prop:cov-marginals}`). -/
theorem memLp_two_marginalCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} {u : Fin d}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hu : P.real {ω | X 0 ω u = 0} < 1) (k_u : ℕ) :
    MemLp (fun ω ↦ (marginalCount X u k_u ω : ℝ)) 2 P := by
  rw [memLp_two_iff_integrable_sq (aemeasurable_marginalCount_real hid u k_u).aestronglyMeasurable]
  simpa only [sq] using integrable_mul_marginalCount hindep hid hu hu k_u k_u

/-- Proposition `\label{prop:cov-marginals}` (`\eqref{eq:second-moment-uv}`): the second mixed
moment of two marginal counts satisfies
$\mathbb{E}[N^{[u]}(k_u) N^{[v]}(k_v)] = [M^{[u,v]} * \widetilde{\psi}_{u,v}](k_u, k_v)$. -/
theorem integral_mul_marginalCount_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} {u v : Fin d}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hu : P.real {ω | X 0 ω u = 0} < 1) (hv : P.real {ω | X 0 ω v = 0} < 1) (k_u k_v : ℕ) :
    ∫ ω, (marginalCount X u k_u ω : ℝ) * (marginalCount X v k_v ω : ℝ) ∂P =
      (pairRenewalFunc P X u v *
        axisKernel (marginalKernel P X u) (marginalKernel P X v)) ![k_u, k_v] := by
  have hm : AEStronglyMeasurable
      (fun ω ↦ (marginalCount X u k_u ω : ℝ) * (marginalCount X v k_v ω : ℝ)) P :=
    ((aemeasurable_marginalCount_real hid u k_u).mul
      (aemeasurable_marginalCount_real hid v k_v)).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity) hm]
  have hof : (fun ω ↦ ENNReal.ofReal
      ((marginalCount X u k_u ω : ℝ) * (marginalCount X v k_v ω : ℝ))) =
      fun ω ↦ (marginalCount X u k_u ω : ℝ≥0∞) * (marginalCount X v k_v ω : ℝ≥0∞) := by
    ext ω; rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  rw [hof, lintegral_mul_marginalCount_ennreal hindep hid hu hv k_u k_v]
  exact ENNReal.toReal_ofReal (mul_axisKernel_pairRenewalFunc_nonneg hindep hid hu hv k_u k_v)

/-- Proposition `\label{prop:cov-marginals}` (`\eqref{eq:cov-uv}`): explicit covariance formula
$\mathrm{Cov}(N^{[u]}(k_u), N^{[v]}(k_v)) = [M^{[u,v]} * \widetilde{\psi}_{u,v}](k_u, k_v) -
M^{[u]}(k_u) M^{[v]}(k_v)$. -/
theorem covariance_marginalCount_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} {u v : Fin d}
    (hindep : iIndepFun X P) (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hu : P.real {ω | X 0 ω u = 0} < 1) (hv : P.real {ω | X 0 ω v = 0} < 1) (k_u k_v : ℕ) :
    ProbabilityTheory.covariance
        (fun ω ↦ (marginalCount X u k_u ω : ℝ))
        (fun ω ↦ (marginalCount X v k_v ω : ℝ)) P =
      (pairRenewalFunc P X u v *
        axisKernel (marginalKernel P X u) (marginalKernel P X v)) ![k_u, k_v] -
        marginalRenewalFunc P X u k_u * marginalRenewalFunc P X v k_v := by
  have := hindep.isProbabilityMeasure
  rw [ProbabilityTheory.covariance_eq_sub
    (memLp_two_marginalCount hindep hid hu k_u)
    (memLp_two_marginalCount hindep hid hv k_v)]
  change (∫ ω, (marginalCount X u k_u ω : ℝ) * (marginalCount X v k_v ω : ℝ) ∂P) -
    (∫ ω, (marginalCount X u k_u ω : ℝ) ∂P) * (∫ ω, (marginalCount X v k_v ω : ℝ) ∂P) = _
  rw [integral_mul_marginalCount_eq hindep hid hu hv k_u k_v,
    ← marginalRenewalFunc_def, ← marginalRenewalFunc_def]

/-- Instantiation of `covariance_marginalCount_eq` on `canonicalRenewalMeasure f` for any
increment law `f : PMF (Fin d → ℕ)` with non-degenerate marginals at `u` and `v`. -/
theorem covariance_marginalCount_canonical_eq {d : ℕ} (f : PMF (Fin d → ℕ)) {u v : Fin d}
    (hu : (canonicalRenewalMeasure f).real {ω | ω 0 u = 0} < 1)
    (hv : (canonicalRenewalMeasure f).real {ω | ω 0 v = 0} < 1) (k_u k_v : ℕ) :
    ProbabilityTheory.covariance
        (fun ω ↦ (marginalCount (fun n ω' ↦ ω' n) u k_u ω : ℝ))
        (fun ω ↦ (marginalCount (fun n ω' ↦ ω' n) v k_v ω : ℝ))
        (canonicalRenewalMeasure f) =
      (pairRenewalFunc (canonicalRenewalMeasure f) (fun n ω' ↦ ω' n) u v *
        axisKernel
          (marginalKernel (canonicalRenewalMeasure f) (fun n ω' ↦ ω' n) u)
          (marginalKernel (canonicalRenewalMeasure f) (fun n ω' ↦ ω' n) v)) ![k_u, k_v] -
        marginalRenewalFunc (canonicalRenewalMeasure f) (fun n ω' ↦ ω' n) u k_u *
          marginalRenewalFunc (canonicalRenewalMeasure f) (fun n ω' ↦ ω' n) v k_v :=
  covariance_marginalCount_eq (iIndepFun_canonicalRenewal f) (identDistrib_canonicalRenewal f)
    hu hv k_u k_v

end MarginalCovariance

end Papers.arxiv_2606_31455
