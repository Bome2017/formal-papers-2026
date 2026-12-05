module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvarado, Nicolás Arévalo-Hurtado,
   "The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$", arXiv:2601.05915,
   https://arxiv.org/abs/2601.05915, DOI: https://doi.org/10.3934/dcds.2026169. Original paper
   copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.TopologicalEntropy.VariationalPrinciple
public import Papers.arxiv_2601_05915.BoundedPressure

import Mathlib.Analysis.Convex.Deriv

/-!
# Closed-Form Geometric Pressure, Bernoulli Equilibrium States, and Legendre Temperature

Explicit closed-form evaluation, regularity, convexity, monotonicity across subsystem cutoffs,
equilibrium product-measure structure, and Legendre-transform temperature inversion for the
bounded-valuation geometric pressure $P_n(-t\log\psi)$ (`boundedGeomPressure p n t`) on
$(T_{p,n}, p\mathbb{Z}_{p,n} \setminus F)$ under standard Lean axioms:
1. **Closed-form pressure and topological entropy**: finite geometric-sum formula
   `boundedGeomPressure_eq_log_sum`, rational formula `boundedGeomPressure_eq_log_rat` for
   $t \ne 0$, degenerate linear evaluation `boundedGeomPressure_one` at $n = 1$, and zero-potential
   topological entropy identities `boundedGeomPressure_zero`, `boundedPressure_zero`,
   `sSup_kolmogorovSinaiEntropy_schneiderBoundedRestrict`, `coverEntropy_schneiderBoundedRestrict`,
   and `akmEntropy_schneiderBoundedRestrict` ($\log(p - 1) + \log n$).
2. **Bernoulli equilibrium state and exact cylinder weights**: identification of
   `boundedSymEquilibrium` for $(-t) \bullet \log(\psi \circ \pi_n)$ with `bernoulliFullMeasure`,
   pushforward equilibrium characterization and uniqueness on
   `↥(boundedValSet p n \ finiteExpansionSet p)`, exact product cylinder measure
   `boundedGeomAmbientEquilibrium_wordCylinder`, and equilibrium integral formula for $\log\psi$.
3. **Derivatives, monotonicity, strict convexity, and Legendre temperature**: exact first
   derivative `hasDerivAt_boundedGeomPressure` and rational derivative formula
   `deriv_boundedGeomPressure_eq_rat` ($t \ne 0$), midpoint derivative at $t = 0$, monotonicity of
   $P_n(-t\log\psi)$ and antitonicity of $\frac{d}{dt} P_n(-t\log\psi)$ in $n$, strict positivity
   of the second derivative, `StrictConvexOn` for $n \ge 2$, asymptotic limits at $\pm\infty$, and
   the unique Legendre root `boundedLegendreTemp`.

4. **Midpoint, polynomial characterizations, and endpoint derivative bounds**: `t = 0` midpoint
   temperature `boundedLegendreTemp_midpoint`, degree-$(n-1)$ and degree-$n$ Legendre polynomials
   `sum_Icc_legendre_poly_eq_zero_iff` and `legendre_poly_deg_n_eq_zero`, Bowen zero-pressure
   polynomial `bowen_poly_eq_zero_of_boundedGeomPressure_eq_zero`, endpoint derivative
   non-attainment ($n \ge 2$), $n = 1$ non-uniqueness, and polynomial sign counterexamples.

## Main declarations
- `Papers.arxiv_2601_05915.boundedGeomPressure_eq_log_sum`,
  `Papers.arxiv_2601_05915.boundedGeomPressure_eq_log_rat`,
  `Papers.arxiv_2601_05915.boundedGeomPressure_one`,
  `Papers.arxiv_2601_05915.boundedGeomPressure_zero`,
  `Papers.arxiv_2601_05915.boundedPressure_zero`,
  `Papers.arxiv_2601_05915.sSup_kolmogorovSinaiEntropy_schneiderBoundedRestrict`,
  `Papers.arxiv_2601_05915.coverEntropy_schneiderBoundedRestrict`,
  `Papers.arxiv_2601_05915.akmEntropy_schneiderBoundedRestrict`.
- `Papers.arxiv_2601_05915.boundedSymEquilibrium_neg_smul_boundedLogPsi`,
  `Papers.arxiv_2601_05915.isProbabilityMeasure_boundedGeomEquilibrium`,
  `Papers.arxiv_2601_05915.measurePreserving_boundedGeomEquilibrium`,
  `Papers.arxiv_2601_05915.measureFreeEnergy_boundedGeomEquilibrium`,
  `Papers.arxiv_2601_05915.eq_boundedGeomEquilibrium_of_equilibrium`,
  `Papers.arxiv_2601_05915.isProbabilityMeasure_boundedGeomAmbientEquilibrium`,
  `Papers.arxiv_2601_05915.boundedGeomAmbientEquilibrium_wordCylinder`,
  `Papers.arxiv_2601_05915.boundedGeomAmbientEquilibrium_real_wordCylinder`,
  `Papers.arxiv_2601_05915.integral_log_geomPotential_boundedGeomEquilibrium`,
  `Papers.arxiv_2601_05915.integral_log_geomPotential_boundedGeomAmbientEquilibrium`.
- `Papers.arxiv_2601_05915.hasDerivAt_boundedGeomPressure`,
  `Papers.arxiv_2601_05915.differentiable_boundedGeomPressure`,
  `Papers.arxiv_2601_05915.deriv_boundedGeomPressure`,
  `Papers.arxiv_2601_05915.deriv_boundedGeomPressure_eq_rat`,
  `Papers.arxiv_2601_05915.deriv_boundedGeomPressure_zero`,
  `Papers.arxiv_2601_05915.boundedGeomPressure_mono`,
  `Papers.arxiv_2601_05915.deriv_boundedGeomPressure_lt_of_lt`,
  `Papers.arxiv_2601_05915.deriv_boundedGeomPressure_anti`,
  `Papers.arxiv_2601_05915.deriv_deriv_boundedGeomPressure_pos`,
  `Papers.arxiv_2601_05915.strictMono_deriv_boundedGeomPressure`,
  `Papers.arxiv_2601_05915.strictConvexOn_boundedGeomPressure`,
  `Papers.arxiv_2601_05915.tendsto_neg_deriv_boundedGeomPressure_atTop`,
  `Papers.arxiv_2601_05915.tendsto_neg_deriv_boundedGeomPressure_atBot`,
  `Papers.arxiv_2601_05915.existsUnique_neg_deriv_boundedGeomPressure_eq`,
  `Papers.arxiv_2601_05915.boundedLegendreTemp`,
  `Papers.arxiv_2601_05915.boundedLegendreTemp_spec`,
  `Papers.arxiv_2601_05915.boundedGeomPressure_add_mul_ge_at_legendreTemp`,
  `Papers.arxiv_2601_05915.boundedGeomPressure_add_mul_gt_of_ne_legendreTemp`.
- `Papers.arxiv_2601_05915.boundedLegendreTemp_midpoint`,
  `Papers.arxiv_2601_05915.sum_Icc_legendre_poly_eq_zero_iff`,
  `Papers.arxiv_2601_05915.legendre_poly_deg_n_eq_zero`,
  `Papers.arxiv_2601_05915.bowen_poly_eq_zero_of_boundedGeomPressure_eq_zero`,
  `Papers.arxiv_2601_05915.not_exists_neg_deriv_boundedGeomPressure_eq_log`,
  `Papers.arxiv_2601_05915.not_exists_neg_deriv_boundedGeomPressure_eq_mul_log`,
  `Papers.arxiv_2601_05915.not_existsUnique_neg_deriv_boundedGeomPressure_one`,
  `Papers.arxiv_2601_05915.legendre_poly_plus_const_neg_two_midpoint`,
  `Papers.arxiv_2601_05915.bowen_poly_plus_pos`.

## Source correspondence
Sections 3 and 4 (`Lyapunov_scheinder.tex`) of Matias Alvarado and Nicolás Arévalo-Hurtado,
*The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$* (`arXiv:2601.05915`):
- Theorem 3.4 (`\label{LyapunovSpectrumCompactAproximation}`, lines 692--712):
  `boundedGeomPressure_eq_log_sum`, `boundedGeomPressure_eq_log_rat`,
  `hasDerivAt_boundedGeomPressure`, `deriv_boundedGeomPressure_eq_rat`,
  `strictConvexOn_boundedGeomPressure`, `tendsto_neg_deriv_boundedGeomPressure_atTop`,
  `tendsto_neg_deriv_boundedGeomPressure_atBot`, `boundedLegendreTemp`,
  `boundedLegendreTemp_spec`.
- Remark 3.5 (lines 713--715): `boundedGeomPressure_zero`, `boundedPressure_zero`,
  `sSup_kolmogorovSinaiEntropy_schneiderBoundedRestrict`,
  `coverEntropy_schneiderBoundedRestrict`, `akmEntropy_schneiderBoundedRestrict`.
- Remark 3.6 (lines 742--753): `deriv_boundedGeomPressure_zero`, `boundedLegendreTemp_midpoint`,
  `sum_Icc_legendre_poly_eq_zero_iff`, `legendre_poly_deg_n_eq_zero`,
  `bowen_poly_eq_zero_of_boundedGeomPressure_eq_zero`.
- Section 4 (lines 765, 775): `integral_log_geomPotential_boundedGeomEquilibrium`,
  `boundedGeomPressure_mono`, `deriv_boundedGeomPressure_anti`.

## Formalization Notes
In `arXiv:2601.05915`, Remark 3.6 writes $+ K - n$ in place of $-(K + n)$ in line 745
(`legendre_poly_deg_n_eq_zero`, `legendre_poly_plus_const_neg_two_midpoint`) and $+ p X^n$ in place
of $- p X^n$ in line 748 (`bowen_poly_eq_zero_of_boundedGeomPressure_eq_zero`,
`bowen_poly_plus_pos`).
-/

public section

open Dynamics Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2601_05915

/-! ### 1. Closed-Form Geometric Pressure and Topological Entropy -/

section ClosedFormPressure
variable (p : ℕ) [hp : Fact p.Prime]

private lemma cast_sub_one_pos : (0 : ℝ) < (p : ℝ) - 1 := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  linarith

private lemma log_prime_pos : 0 < Real.log p :=
  Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)

private lemma sum_boundedSymbol_coord_fst (n : ℕ) (φ : ℕ → ℝ) :
    (∑ s : BoundedSymbol p n, φ s.1.1) = ((p : ℝ) - 1) * ∑ k ∈ Finset.Icc 1 n, φ k := by
  have hbij : (∑ s : BoundedSymbol p n, φ s.1.1) =
      ∑ ab ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 (p - 1), φ ab.1 :=
    Finset.sum_bij (fun s _ ↦ (s.1.1, s.2.1))
      (fun s _ ↦ Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr s.1.2, Finset.mem_Icc.mpr s.2.2⟩)
      (fun s₁ _ s₂ _ h ↦ Prod.ext
        (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
      (fun ab hab ↦ ⟨(⟨ab.1, Finset.mem_Icc.mp (Finset.mem_product.mp hab).1⟩,
        ⟨ab.2, Finset.mem_Icc.mp (Finset.mem_product.mp hab).2⟩), Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hcard : ((Finset.Icc 1 (p - 1)).card : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.card_Icc, show p - 1 + 1 - 1 = p - 1 by have := hp.out.one_lt; omega,
      Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
  rw [hbij, Finset.sum_product]
  simp_rw [Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]

private lemma exp_neg_mul_log_eq_rpow (t : ℝ) (k : ℕ) :
    Real.exp (-t * (k : ℝ) * Real.log p) = (p : ℝ) ^ (-t * (k : ℝ)) := by
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hp.out.pos)]
  congr 1
  ring

private lemma sum_exp_geomCoordWeight (n : ℕ) (t : ℝ) :
    (∑ s : BoundedSymbol p n, Real.exp (-t * (s.1.1 : ℝ) * Real.log p)) =
      ((p : ℝ) - 1) * ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ)) := by
  rw [sum_boundedSymbol_coord_fst p n (fun k ↦ Real.exp (-t * (k : ℝ) * Real.log p))]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ exp_neg_mul_log_eq_rpow p t k

private lemma sum_Icc_rpow_pos {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    0 < ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ)) :=
  Finset.sum_pos (fun _ _ ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) _)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩

private lemma neg_smul_boundedLogPsi_eq (n : ℕ) (t : ℝ) :
    ((-t) • boundedLogPsi p n) =
      fun ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n)) ↦
        -t * ((ω.1 0).1.1 : ℝ) * Real.log p := by
  ext ω
  simp [mul_assoc]

private lemma boundedPullback_zero (n : ℕ) : boundedPullback p n 0 = 0 := by
  ext ω
  simp

private lemma coe_boundedSymMeasurableEquiv (n : ℕ) :
    ⇑(boundedSymMeasurableEquiv p n) = ⇑(boundedSymHomeomorph p n) :=
  funext fun ω ↦ by rw [boundedSymMeasurableEquiv_apply, boundedSymHomeomorph_apply]

private lemma semiconj_boundedSymMeasurableEquiv (n : ℕ) :
    Function.Semiconj (boundedSymMeasurableEquiv p n)
      (oneSidedMarkovShift (FullRel (BoundedSymbol p n))) (schneiderBoundedRestrict p n) := by
  rw [coe_boundedSymMeasurableEquiv]
  exact semiconj_boundedSymHomeomorph p n

private lemma semiconj_boundedSymMeasurableEquiv_symm (n : ℕ) :
    Function.Semiconj (boundedSymMeasurableEquiv p n).symm
      (schneiderBoundedRestrict p n) (oneSidedMarkovShift (FullRel (BoundedSymbol p n))) :=
  fun x ↦ (boundedSymMeasurableEquiv p n).injective <| by
    rw [(boundedSymMeasurableEquiv p n).apply_symm_apply,
      semiconj_boundedSymMeasurableEquiv p n,
      (boundedSymMeasurableEquiv p n).apply_symm_apply]

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → β} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Finite geometric-sum formula for $P_n(-t\log\psi)$ when $1 \le n$:
$P_n(-t\log\psi) = \log(p - 1) + \log \sum_{k=1}^n p^{-t k}$. -/
theorem boundedGeomPressure_eq_log_sum {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    boundedGeomPressure p n t =
      Real.log ((p : ℝ) - 1) + Real.log (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ))) := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  rw [boundedGeomPressure_eq_sftTopologicalPressure, neg_smul_boundedLogPsi_eq,
    sftTopologicalPressure_coordZero_fullRel (fun s : BoundedSymbol p n ↦
      -t * (s.1.1 : ℝ) * Real.log p),
    sum_exp_geomCoordWeight,
    Real.log_mul (cast_sub_one_pos p).ne' (sum_Icc_rpow_pos p hn t).ne']

private lemma rpow_ne_one_of_ne_zero {x : ℝ} (hx : x ≠ 0) : (p : ℝ) ^ x ≠ 1 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  rw [Real.rpow_def_of_pos hp0]
  intro h1
  have h0 : Real.log p * x = 0 := by simpa using congrArg Real.log h1
  exact mul_ne_zero (log_prime_pos p).ne' hx h0

private lemma sum_Icc_rpow_neg_mul_eq_rat (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ))) =
      ((p : ℝ) ^ (t * (n : ℝ)) - 1) / ((p : ℝ) ^ (t * (n : ℝ)) * ((p : ℝ) ^ t - 1)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hB_pos : 0 < (p : ℝ) ^ t := Real.rpow_pos_of_pos hp0 t
  have hB1 : (p : ℝ) ^ t - 1 ≠ 0 := sub_ne_zero.mpr (rpow_ne_one_of_ne_zero p ht)
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
    set A := (p : ℝ) ^ (t * (m : ℝ))
    have hA_pos : 0 < A := Real.rpow_pos_of_pos hp0 _
    have hAnext : (p : ℝ) ^ (t * ((m + 1 : ℕ) : ℝ)) = A * (p : ℝ) ^ t := by
      push_cast
      rw [mul_add, mul_one, Real.rpow_add hp0]
    have hinv : (p : ℝ) ^ (-t * ((m + 1 : ℕ) : ℝ)) = (A * (p : ℝ) ^ t)⁻¹ := by
      rw [show -t * ((m + 1 : ℕ) : ℝ) = -(t * ((m + 1 : ℕ) : ℝ)) by ring,
        Real.rpow_neg hp0.le, hAnext]
    rw [hAnext, hinv]
    field_simp [hA_pos.ne', hB_pos.ne', hB1]
    ring

/-- Rational closed-form formula for $P_n(-t\log\psi)$ when $1 \le n$ and $t \ne 0$:
$P_n(-t\log\psi) = \log(p - 1) + \log\frac{p^{t n} - 1}{p^{t n}(p^t - 1)}$. -/
theorem boundedGeomPressure_eq_log_rat {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ≠ 0) :
    boundedGeomPressure p n t =
      Real.log ((p : ℝ) - 1) +
        Real.log (((p : ℝ) ^ (t * (n : ℝ)) - 1) /
          ((p : ℝ) ^ (t * (n : ℝ)) * ((p : ℝ) ^ t - 1))) := by
  rw [boundedGeomPressure_eq_log_sum p hn t, sum_Icc_rpow_neg_mul_eq_rat p n ht]

/-- At $n = 1$, $P_1(-t\log\psi) = \log(p - 1) - t \log p$ is affine in $t$. -/
theorem boundedGeomPressure_one (t : ℝ) :
    boundedGeomPressure p 1 t = Real.log ((p : ℝ) - 1) - t * Real.log p := by
  rw [boundedGeomPressure_eq_log_sum p le_rfl t, Finset.Icc_self, Finset.sum_singleton,
    Nat.cast_one, mul_one, Real.log_rpow (Nat.cast_pos.mpr hp.out.pos)]
  ring

/-- At $t = 0$ and $1 \le n$, $P_n(0) = \log(p - 1) + \log n$. -/
theorem boundedGeomPressure_zero {n : ℕ} (hn : 1 ≤ n) :
    boundedGeomPressure p n 0 = Real.log ((p : ℝ) - 1) + Real.log (n : ℝ) := by
  rw [boundedGeomPressure_eq_log_sum p hn 0]
  have hsum : (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-(0 : ℝ) * (k : ℝ))) = (n : ℝ) := by
    simp only [neg_zero, zero_mul, Real.rpow_zero, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      mul_one]
    exact congrArg Nat.cast (by omega)
  rw [hsum]

/-- Subsystem pressure of the zero potential equals $\log(p - 1) + \log n$ for $1 \le n$. -/
theorem boundedPressure_zero {n : ℕ} (hn : 1 ≤ n) :
    boundedPressure p n 0 = Real.log ((p : ℝ) - 1) + Real.log (n : ℝ) := by
  have heq : boundedPressure p n 0 = boundedGeomPressure p n 0 := by
    rw [boundedGeomPressure_def]
    congr 1
    ext x
    simp
  rw [heq, boundedGeomPressure_zero p hn]

/-- For $1 \le n$, `↥(boundedValSet p n \ finiteExpansionSet p)` is nonempty. -/
theorem nonempty_boundedValSet_sdiff {n : ℕ} (hn : 1 ≤ n) :
    Nonempty ↥(boundedValSet p n \ finiteExpansionSet p) :=
  let ⟨s⟩ := nonempty_boundedSymbol p hn
  ⟨boundedCodingHomeomorph p n (fun _ ↦ s)⟩

/-- Variational entropy identity on $(T_{p,n}, p\mathbb{Z}_{p,n} \setminus F)$ for $1 \le n$: the
supremum of real-valued Kolmogorov--Sinai entropies over $T_{p,n}$-invariant Borel probability
measures equals $\log(p - 1) + \log n$. -/
theorem sSup_kolmogorovSinaiEntropy_schneiderBoundedRestrict {n : ℕ} (hn : 1 ≤ n) :
    sSup {r : ℝ | ∃ ν : Measure ↥(boundedValSet p n \ finiteExpansionSet p),
      IsProbabilityMeasure ν ∧
      MeasurePreserving (schneiderBoundedRestrict p n) ν ν ∧
      r = (kolmogorovSinaiEntropy (schneiderBoundedRestrict p n) ν).toReal} =
      Real.log ((p : ℝ) - 1) + Real.log (n : ℝ) := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  let e := boundedSymMeasurableEquiv p n
  let σ := oneSidedMarkovShift (FullRel (BoundedSymbol p n))
  let T := schneiderBoundedRestrict p n
  have hset :
      {r : ℝ | ∃ ν : Measure ↥(boundedValSet p n \ finiteExpansionSet p),
        IsProbabilityMeasure ν ∧ MeasurePreserving T ν ν ∧
          r = (kolmogorovSinaiEntropy T ν).toReal} =
      {r : ℝ | ∃ μ : Measure (OneSidedMarkovSpace (FullRel (BoundedSymbol p n))),
        IsProbabilityMeasure μ ∧ MeasurePreserving σ μ μ ∧
          r = measureFreeEnergy σ 0 μ} := by
    ext r
    simp only [Set.mem_ofPred_eq, measureFreeEnergy_zero]
    constructor
    · rintro ⟨ν, hprob, hmp, rfl⟩
      let μ := ν.map e.symm
      have hμ_prob : IsProbabilityMeasure μ :=
        isProbabilityMeasure_map_of_measurable e.symm.measurable
      have he_mp : MeasurePreserving e μ ν :=
        ⟨e.measurable, by simp [μ, Measure.map_map e.measurable e.symm.measurable]⟩
      have hμ_mp : MeasurePreserving σ μ μ :=
        (he_mp.symm e).of_semiconj hmp (semiconj_boundedSymMeasurableEquiv_symm p n)
          (measurable_oneSidedMarkovShift _)
      refine ⟨μ, hμ_prob, hμ_mp, ?_⟩
      rw [hμ_mp.kolmogorovSinaiEntropy_congr_equiv hmp he_mp
        (semiconj_boundedSymMeasurableEquiv p n)]
    · rintro ⟨μ, hprob, hmp, rfl⟩
      let ν := μ.map e
      have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_map_of_measurable e.measurable
      have he_mp : MeasurePreserving e μ ν := ⟨e.measurable, rfl⟩
      have hν_mp : MeasurePreserving T ν ν :=
        he_mp.of_semiconj hmp (semiconj_boundedSymMeasurableEquiv p n)
          (continuous_schneiderBoundedRestrict p n).measurable
      refine ⟨ν, hν_prob, hν_mp, ?_⟩
      rw [hmp.kolmogorovSinaiEntropy_congr_equiv hν_mp he_mp
        (semiconj_boundedSymMeasurableEquiv p n)]
  rw [hset, ← sftTopologicalPressure_eq_sSup_measureFreeEnergy
    isPrimitive_transitionMatrix_fullRel (ρ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (isOneSidedHolder_zero (by norm_num)),
    ← boundedPullback_zero p n, ← boundedPressure_def, boundedPressure_zero p hn]

/-- Open-cover topological entropy of $T_{p,n}$ on $p\mathbb{Z}_{p,n} \setminus F$ equals
$\log(p - 1) + \log n$ for $1 \le n$. -/
theorem coverEntropy_schneiderBoundedRestrict {n : ℕ} (hn : 1 ≤ n) :
    coverEntropy (schneiderBoundedRestrict p n) Set.univ =
      ((Real.log ((p : ℝ) - 1) + Real.log (n : ℝ) : ℝ) : EReal) := by
  have : Nonempty ↥(boundedValSet p n \ finiteExpansionSet p) := nonempty_boundedValSet_sdiff p hn
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  let e := boundedSymMeasurableEquiv p n
  let σ := oneSidedMarkovShift (FullRel (BoundedSymbol p n))
  let T := schneiderBoundedRestrict p n
  have hnn : 0 ≤ Real.log ((p : ℝ) - 1) + Real.log (n : ℝ) :=
    add_nonneg (Real.log_nonneg (by
      have : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp.out.two_le; linarith))
      (Real.log_nonneg (Nat.one_le_cast.mpr hn))
  rw [variationalPrinciple_coverEntropy_metric (continuous_schneiderBoundedRestrict p n)]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ν ↦ iSup_le fun hprob ↦ iSup_le fun hmp ↦ ?_
    let μ := ν.map e.symm
    have hμ_prob : IsProbabilityMeasure μ :=
      isProbabilityMeasure_map_of_measurable e.symm.measurable
    have he_mp : MeasurePreserving e μ ν :=
      ⟨e.measurable, by simp [μ, Measure.map_map e.measurable e.symm.measurable]⟩
    have hμ_mp : MeasurePreserving σ μ μ :=
      (he_mp.symm e).of_semiconj hmp (semiconj_boundedSymMeasurableEquiv_symm p n)
        (measurable_oneSidedMarkovShift _)
    have hcongr := hμ_mp.kolmogorovSinaiEntropy_congr_equiv hmp he_mp
      (semiconj_boundedSymMeasurableEquiv p n)
    have hfin : kolmogorovSinaiEntropy T ν ≠ ⊤ :=
      hcongr ▸ (kolmogorovSinaiEntropy_oneSidedMarkovShift_lt_top hμ_mp).ne
    have hle : (kolmogorovSinaiEntropy T ν).toReal ≤ Real.log ((p : ℝ) - 1) + Real.log (n : ℝ) := by
      rw [← hcongr, ← measureFreeEnergy_zero]
      exact (measureFreeEnergy_oneSided_le_sftTopologicalPressure
        isPrimitive_transitionMatrix_fullRel (ρ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        (isOneSidedHolder_zero (by norm_num)) hμ_mp).trans_eq <| by
        rw [← boundedPullback_zero p n, ← boundedPressure_def, boundedPressure_zero p hn]
    rw [← ENNReal.ofReal_toReal hfin, EReal.coe_ennreal_ofReal]
    exact EReal.coe_le_coe_iff.mpr (max_le hle hnn)
  · let μ₀ := bernoulliFullMeasure (fun _ : BoundedSymbol p n ↦ (0 : ℝ))
    let ν₀ := μ₀.map e
    have hν₀_prob : IsProbabilityMeasure ν₀ := isProbabilityMeasure_map_of_measurable e.measurable
    have he_mp : MeasurePreserving e μ₀ ν₀ := ⟨e.measurable, rfl⟩
    have hμ₀_mp := measurePreserving_bernoulliFullMeasure (fun _ : BoundedSymbol p n ↦ (0 : ℝ))
    have hν₀_mp : MeasurePreserving T ν₀ ν₀ :=
      he_mp.of_semiconj hμ₀_mp (semiconj_boundedSymMeasurableEquiv p n)
        (continuous_schneiderBoundedRestrict p n).measurable
    have hfe := measureFreeEnergy_coordZero_bernoulliFullMeasure
      (fun _ : BoundedSymbol p n ↦ (0 : ℝ))
    have hzero : (fun x : OneSidedMarkovSpace (FullRel (BoundedSymbol p n)) ↦ (0 : ℝ)) = 0 := rfl
    rw [hzero, measureFreeEnergy_zero] at hfe
    have hp0 : sftTopologicalPressure (FullRel (BoundedSymbol p n)) 0 =
        Real.log ((p : ℝ) - 1) + Real.log (n : ℝ) := by
      rw [← boundedPullback_zero p n, ← boundedPressure_def, boundedPressure_zero p hn]
    have hcongr := hμ₀_mp.kolmogorovSinaiEntropy_congr_equiv hν₀_mp he_mp
      (semiconj_boundedSymMeasurableEquiv p n)
    have hval : (kolmogorovSinaiEntropy T ν₀).toReal =
        Real.log ((p : ℝ) - 1) + Real.log (n : ℝ) := by
      rw [← hcongr, hfe, hp0]
    have hfin : kolmogorovSinaiEntropy T ν₀ ≠ ⊤ :=
      hcongr ▸ (kolmogorovSinaiEntropy_oneSidedMarkovShift_lt_top hμ₀_mp).ne
    calc ((Real.log ((p : ℝ) - 1) + Real.log (n : ℝ) : ℝ) : EReal)
        = (ENNReal.ofReal (kolmogorovSinaiEntropy T ν₀).toReal : EReal) := by
            rw [hval, EReal.coe_ennreal_ofReal, max_eq_left]
            exact add_nonneg (Real.log_nonneg (by
              have : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp.out.two_le; linarith))
              (Real.log_nonneg (Nat.one_le_cast.mpr hn))
      _ = (kolmogorovSinaiEntropy T ν₀ : EReal) := by rw [ENNReal.ofReal_toReal hfin]
      _ ≤ ⨆ (ν : Measure ↥(boundedValSet p n \ finiteExpansionSet p))
            (_ : IsProbabilityMeasure ν) (_ : MeasurePreserving T ν ν),
            (kolmogorovSinaiEntropy T ν : EReal) :=
          le_iSup_of_le ν₀ (le_iSup_of_le hν₀_prob (le_iSup_of_le hν₀_mp le_rfl))

/-- Adler--Konheim--McAndrew topological entropy of $T_{p,n}$ on $p\mathbb{Z}_{p,n} \setminus F$
equals $\log(p - 1) + \log n$ for $1 \le n$. -/
theorem akmEntropy_schneiderBoundedRestrict {n : ℕ} (hn : 1 ≤ n) :
    akmEntropy (schneiderBoundedRestrict p n) Set.univ =
      ((Real.log ((p : ℝ) - 1) + Real.log (n : ℝ) : ℝ) : EReal) := by
  rw [akmEntropy_eq_coverEntropy isCompact_univ (mapsTo_univ _ _)]
  exact coverEntropy_schneiderBoundedRestrict p hn

end ClosedFormPressure

/-! ### 2. Explicit Bernoulli Equilibrium State and Exact Cylinder Measures -/

section BernoulliEquilibrium
variable (p : ℕ) [hp : Fact p.Prime]

/-- For $1 \le n$, the symbolic equilibrium state of $(-t) \bullet \log(\psi \circ \pi_n)$ is the
explicit Bernoulli product measure with symbol weights $s \mapsto -t \cdot a(s) \log p$. -/
theorem boundedSymEquilibrium_neg_smul_boundedLogPsi {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    boundedSymEquilibrium p n ((-t) • boundedLogPsi p n) =
      bernoulliFullMeasure (fun s : BoundedSymbol p n ↦ -t * (s.1.1 : ℝ) * Real.log p) := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  have hhol : IsOneSidedHolder (1 / 2 : ℝ) ((-t) • boundedLogPsi p n) :=
    (isOneSidedHolder_boundedLogPsi p n (by norm_num)).smul (-t)
  obtain ⟨⟨hprob, hmp, hfe⟩, _⟩ :=
    boundedSymEquilibrium_spec p hn (by norm_num) (by norm_num) hhol
  have hfe' : measureFreeEnergy (oneSidedMarkovShift (FullRel (BoundedSymbol p n)))
      (fun ω ↦ -t * ((ω.1 0).1.1 : ℝ) * Real.log p)
      (boundedSymEquilibrium p n ((-t) • boundedLogPsi p n)) =
      sftTopologicalPressure (FullRel (BoundedSymbol p n))
        (fun ω ↦ -t * ((ω.1 0).1.1 : ℝ) * Real.log p) := by
    rw [← neg_smul_boundedLogPsi_eq p n t]
    exact hfe
  exact @eq_bernoulliFullMeasure_of_equilibrium_coordZero _ _ _ _ _
    (fun s : BoundedSymbol p n ↦ -t * (s.1.1 : ℝ) * Real.log p) _ hprob hmp hfe'

private lemma boundedGeomEquilibrium_eq_map_bernoulli {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    boundedGeomEquilibrium p n t =
      (bernoulliFullMeasure (fun s : BoundedSymbol p n ↦ -t * (s.1.1 : ℝ) * Real.log p)).map
        (boundedSymMeasurableEquiv p n) := by
  rw [boundedGeomEquilibrium_def, boundedEquilibrium_def]
  have hpul : boundedPullback p n (fun x ↦ -t * Real.log (geomPotential p x.1)) =
      (-t) • boundedLogPsi p n := by
    ext ω
    simp
  rw [hpul, boundedSymEquilibrium_neg_smul_boundedLogPsi p hn t]

/-- For $1 \le n$, `boundedGeomEquilibrium p n t` is a probability measure. -/
theorem isProbabilityMeasure_boundedGeomEquilibrium {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    IsProbabilityMeasure (boundedGeomEquilibrium p n t) := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  rw [boundedGeomEquilibrium_eq_map_bernoulli p hn t]
  exact isProbabilityMeasure_map_of_measurable (boundedSymMeasurableEquiv p n).measurable

/-- For $1 \le n$, `boundedGeomAmbientEquilibrium p n t` is a probability measure on
`↥(IsLocalRing.maximalIdeal ℤ_[p])`. -/
theorem isProbabilityMeasure_boundedGeomAmbientEquilibrium {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    IsProbabilityMeasure (boundedGeomAmbientEquilibrium p n t) := by
  have := isProbabilityMeasure_boundedGeomEquilibrium p hn t
  rw [boundedGeomAmbientEquilibrium_def, boundedAmbientEquilibrium_def,
    ← boundedGeomEquilibrium_def]
  exact isProbabilityMeasure_map_of_measurable measurable_subtype_coe

/-- `boundedGeomEquilibrium p n t` is invariant under `schneiderBoundedRestrict p n` for
$1 \le n$. -/
theorem measurePreserving_boundedGeomEquilibrium {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    MeasurePreserving (schneiderBoundedRestrict p n)
      (boundedGeomEquilibrium p n t) (boundedGeomEquilibrium p n t) := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  rw [boundedGeomEquilibrium_eq_map_bernoulli p hn t]
  have he : MeasurePreserving (boundedSymMeasurableEquiv p n)
      (bernoulliFullMeasure (fun s : BoundedSymbol p n ↦ -t * (s.1.1 : ℝ) * Real.log p))
      ((bernoulliFullMeasure (fun s : BoundedSymbol p n ↦ -t * (s.1.1 : ℝ) * Real.log p)).map
        (boundedSymMeasurableEquiv p n)) := ⟨(boundedSymMeasurableEquiv p n).measurable, rfl⟩
  exact he.of_semiconj (measurePreserving_bernoulliFullMeasure _)
    (semiconj_boundedSymMeasurableEquiv p n) (continuous_schneiderBoundedRestrict p n).measurable

private lemma continuous_log_geomPotential_sdiff (n : ℕ) :
    Continuous (fun y : ↥(boundedValSet p n \ finiteExpansionSet p) ↦
      Real.log (geomPotential p y.1)) := by
  let f : BoundedSymbol p n → ℝ := fun s ↦ (s.1.1 : ℝ) * Real.log p
  have hpull : (fun y : ↥(boundedValSet p n \ finiteExpansionSet p) ↦
      Real.log (geomPotential p y.1)) =
    fun y ↦ f ((boundedCodingHomeomorph p n).symm y 0) := by
    ext y
    simp [f, iterDigitA_zero]
  rw [hpull]
  exact (continuous_of_discreteTopology (f := f)).comp
    ((continuous_apply 0).comp (boundedCodingHomeomorph p n).symm.continuous)

/-- `boundedGeomEquilibrium p n t` attains the subsystem pressure $P_n(-t\log\psi)$ for
$1 \le n$. -/
theorem measureFreeEnergy_boundedGeomEquilibrium {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    measureFreeEnergy (schneiderBoundedRestrict p n)
      (fun y ↦ -t * Real.log (geomPotential p y.1)) (boundedGeomEquilibrium p n t) =
      boundedGeomPressure p n t := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  let g : BoundedSymbol p n → ℝ := fun s ↦ -t * (s.1.1 : ℝ) * Real.log p
  let μ := bernoulliFullMeasure g
  let e := boundedSymMeasurableEquiv p n
  have heq := boundedGeomEquilibrium_eq_map_bernoulli p hn t
  have he_mp : MeasurePreserving e μ (boundedGeomEquilibrium p n t) :=
    ⟨e.measurable, heq.symm⟩
  have hμ_mp := measurePreserving_bernoulliFullMeasure g
  have hν_mp := measurePreserving_boundedGeomEquilibrium p hn t
  have hks := hμ_mp.kolmogorovSinaiEntropy_congr_equiv hν_mp he_mp
    (semiconj_boundedSymMeasurableEquiv p n)
  have hint : (∫ y, -t * Real.log (geomPotential p y.1) ∂boundedGeomEquilibrium p n t) =
      ∫ ω, g (ω.1 0) ∂μ := by
    rw [heq, integral_map e.measurable.aemeasurable
      ((continuous_log_geomPotential_sdiff p n).const_mul (-t)).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [e, g, mul_assoc])
  rw [measureFreeEnergy_def, ← hks, hint, ← measureFreeEnergy_def,
    measureFreeEnergy_coordZero_bernoulliFullMeasure g,
    boundedGeomPressure_eq_sftTopologicalPressure, neg_smul_boundedLogPsi_eq]

/-- Uniqueness of the equilibrium state on `↥(boundedValSet p n \ finiteExpansionSet p)`: for
$1 \le n$, any $T_{p,n}$-invariant Borel probability measure attaining `boundedGeomPressure p n t`
equals `boundedGeomEquilibrium p n t`. -/
theorem eq_boundedGeomEquilibrium_of_equilibrium {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    {ν : Measure ↥(boundedValSet p n \ finiteExpansionSet p)} [IsProbabilityMeasure ν]
    (hν_mp : MeasurePreserving (schneiderBoundedRestrict p n) ν ν)
    (hν_fe : measureFreeEnergy (schneiderBoundedRestrict p n)
      (fun y ↦ -t * Real.log (geomPotential p y.1)) ν = boundedGeomPressure p n t) :
    ν = boundedGeomEquilibrium p n t := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  let g : BoundedSymbol p n → ℝ := fun s ↦ -t * (s.1.1 : ℝ) * Real.log p
  let e := boundedSymMeasurableEquiv p n
  let μ := ν.map e.symm
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_map_of_measurable e.symm.measurable
  have he_mp : MeasurePreserving e μ ν :=
    ⟨e.measurable, by simp [μ, Measure.map_map e.measurable e.symm.measurable]⟩
  have hμ_mp : MeasurePreserving (oneSidedMarkovShift (FullRel (BoundedSymbol p n))) μ μ :=
    (he_mp.symm e).of_semiconj hν_mp (semiconj_boundedSymMeasurableEquiv_symm p n)
      (measurable_oneSidedMarkovShift _)
  have hks := hμ_mp.kolmogorovSinaiEntropy_congr_equiv hν_mp he_mp
    (semiconj_boundedSymMeasurableEquiv p n)
  have hint : (∫ ω, g (ω.1 0) ∂μ) = ∫ y, -t * Real.log (geomPotential p y.1) ∂ν := by
    have hν_eq : ν = μ.map e := he_mp.map_eq.symm
    rw [hν_eq, integral_map e.measurable.aemeasurable
      ((continuous_log_geomPotential_sdiff p n).const_mul (-t)).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [e, g, mul_assoc])
  have hμ_fe : measureFreeEnergy (oneSidedMarkovShift (FullRel (BoundedSymbol p n)))
      (fun ω ↦ g (ω.1 0)) μ =
      sftTopologicalPressure (FullRel (BoundedSymbol p n)) (fun ω ↦ g (ω.1 0)) := by
    rw [measureFreeEnergy_def, hks, hint, ← measureFreeEnergy_def, hν_fe,
      boundedGeomPressure_eq_sftTopologicalPressure, neg_smul_boundedLogPsi_eq]
  have hμ_eq := @eq_bernoulliFullMeasure_of_equilibrium_coordZero _ _ _ _ _ g μ hμ_prob hμ_mp hμ_fe
  rw [boundedGeomEquilibrium_eq_map_bernoulli p hn t, ← hμ_eq, ← he_mp.map_eq]

omit hp in
private lemma sum_fin_word_fst {n : ℕ} (w : List (BoundedSymbol p n)) :
    (∑ i : Fin w.length, ((w.get i).1.1 : ℝ)) = (wordSumA (w.map toSchneiderSymbol) : ℝ) := by
  induction w with
  | nil => simp
  | cons s w ih =>
    have hsum : (∑ i : Fin (s :: w).length, (((s :: w).get i).1.1 : ℝ)) =
        (s.1.1 : ℝ) + ∑ j : Fin w.length, ((w.get j).1.1 : ℝ) :=
      Fin.sum_univ_succ (fun i : Fin (w.length + 1) ↦ (((s :: w).get i).1.1 : ℝ))
    rw [hsum, ih]
    simp

private lemma preimage_codingMap_wordCylinder {n : ℕ} (w : List (BoundedSymbol p n)) :
    (fun ω : ℕ → BoundedSymbol p n ↦ codingMap p (fun k ↦ toSchneiderSymbol (ω k))) ⁻¹'
      wordCylinder (w.map toSchneiderSymbol) =
      (Finset.range w.length : Set ℕ).pi
        (fun k ↦ if hk : k < w.length then {w[k]} else Set.univ) := by
  ext ω
  simp only [Set.mem_preimage, wordCylinder_eq_iInter, Set.mem_iInter, Finset.coe_range,
    Set.mem_pi, Set.mem_Iio]
  constructor
  · intro h k hk
    rw [dite_eq_left hk, Set.mem_singleton_iff]
    have hi := h ⟨k, by simp [hk]⟩
    have hget : (w.map toSchneiderSymbol).get ⟨k, by simp [hk]⟩ = toSchneiderSymbol w[k] := by
      simp
    rw [hget] at hi
    have hω := iterate_codingMap_mem_cylinder1 (fun j ↦ toSchneiderSymbol (ω j)) k
    by_contra hne
    exact Set.disjoint_left.mp
      (disjoint_cylinder1 (toSchneiderSymbol_injective.ne hne)) hω hi
  · intro h ⟨k, hk⟩
    have hkw : k < w.length := by simpa using hk
    have hωk : ω k = w[k] := by
      have hk_mem := h k hkw
      rwa [dite_eq_left hkw, Set.mem_singleton_iff] at hk_mem
    have hget : (w.map toSchneiderSymbol).get ⟨k, hk⟩ = toSchneiderSymbol w[k] := by
      simp
    rw [hget, ← hωk]
    exact iterate_codingMap_mem_cylinder1 (fun j ↦ toSchneiderSymbol (ω j)) k

/-- Exact real-valued Bernoulli product cylinder formula for `boundedGeomAmbientEquilibrium`:
for $1 \le n$ and any word `w : List (BoundedSymbol p n)`,
$\nu_{t,n}(I_w) = p^{-t \sum a_i} \exp(-|w| P_n(-t\log\psi))$. -/
theorem boundedGeomAmbientEquilibrium_real_wordCylinder {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    (w : List (BoundedSymbol p n)) :
    (boundedGeomAmbientEquilibrium p n t).real (wordCylinder (w.map toSchneiderSymbol)) =
      (p : ℝ) ^ (-t * (wordSumA (w.map toSchneiderSymbol) : ℝ)) *
        Real.exp (-(w.length : ℝ) * boundedGeomPressure p n t) := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  let g : BoundedSymbol p n → ℝ := fun s ↦ -t * (s.1.1 : ℝ) * Real.log p
  let φ : (ℕ → BoundedSymbol p n) → ↥(IsLocalRing.maximalIdeal ℤ_[p]) :=
    fun ω ↦ codingMap p (fun k ↦ toSchneiderSymbol (ω k))
  have hφ_meas : Measurable φ :=
    (continuous_codingMap p).measurable.comp <|
      measurable_pi_iff.mpr fun k ↦
        (measurable_of_countable (toSchneiderSymbol (p := p) (n := n))).comp (measurable_pi_apply k)
  have hmap : boundedGeomAmbientEquilibrium p n t =
      (Measure.infinitePi fun _ : ℕ ↦ bernoulliCoordMeasure g).map φ := by
    rw [boundedGeomAmbientEquilibrium_def, boundedAmbientEquilibrium_def,
      ← boundedGeomEquilibrium_def, boundedGeomEquilibrium_eq_map_bernoulli p hn t,
      bernoulliFullMeasure_def,
      Measure.map_map measurable_subtype_coe (boundedSymMeasurableEquiv p n).measurable,
      Measure.map_map (measurable_subtype_coe.comp (boundedSymMeasurableEquiv p n).measurable)
        (fullMarkovMeasurableEquiv (BoundedSymbol p n)).measurable]
    congr 1
    ext ω
    simp [φ]
  set Z : ℝ := ∑ b : BoundedSymbol p n, Real.exp (g b)
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun b _ ↦ Real.exp_pos (g b)) Finset.univ_nonempty
  have hP_eq : Real.exp (boundedGeomPressure p n t) = Z := by
    rw [boundedGeomPressure_eq_sftTopologicalPressure, neg_smul_boundedLogPsi_eq,
      sftTopologicalPressure_coordZero_fullRel g, Real.exp_log hZ_pos]
  rw [Measure.real_def, hmap, Measure.map_apply hφ_meas (measurableSet_wordCylinder _),
    preimage_codingMap_wordCylinder,
    Measure.infinitePi_pi (fun _ : ℕ ↦ bernoulliCoordMeasure g)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hprod :
      (∏ x ∈ Finset.range w.length,
        bernoulliCoordMeasure g (if hk : x < w.length then {w[x]} else Set.univ)) =
      ∏ i : Fin w.length, ENNReal.ofReal (Real.exp (g (w.get i) - boundedGeomPressure p n t)) := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [dite_eq_left i.2, bernoulliCoordMeasure_singleton, Real.exp_sub, hP_eq]
    rfl
  rw [hprod, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le),
    ← Real.exp_sum]
  have hsum : (∑ i : Fin w.length, (g (w.get i) - boundedGeomPressure p n t)) =
      (-t * (wordSumA (w.map toSchneiderSymbol) : ℝ) * Real.log p) +
        (-(w.length : ℝ) * boundedGeomPressure p n t) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hg_sum : (∑ i : Fin w.length, g (w.get i)) =
        -t * (wordSumA (w.map toSchneiderSymbol) : ℝ) * Real.log p := by
      simp only [g, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_fin_word_fst]
    rw [hg_sum]
    ring
  rw [hsum, Real.exp_add, Real.rpow_def_of_pos (Nat.cast_pos.mpr hp.out.pos)]
  congr 2
  ring

/-- Exact `ℝ≥0∞`-valued Bernoulli product cylinder formula for `boundedGeomAmbientEquilibrium`
when $1 \le n$. -/
theorem boundedGeomAmbientEquilibrium_wordCylinder {n : ℕ} (hn : 1 ≤ n) (t : ℝ)
    (w : List (BoundedSymbol p n)) :
    boundedGeomAmbientEquilibrium p n t (wordCylinder (w.map toSchneiderSymbol)) =
      ENNReal.ofReal ((p : ℝ) ^ (-t * (wordSumA (w.map toSchneiderSymbol) : ℝ)) *
        Real.exp (-(w.length : ℝ) * boundedGeomPressure p n t)) := by
  have := isProbabilityMeasure_boundedGeomAmbientEquilibrium p hn t
  rw [← boundedGeomAmbientEquilibrium_real_wordCylinder p hn t w, Measure.real_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Equilibrium expectation of $\log\psi$ under `boundedGeomEquilibrium p n t` for $1 \le n$. -/
theorem integral_log_geomPotential_boundedGeomEquilibrium {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (∫ y, Real.log (geomPotential p y.1) ∂boundedGeomEquilibrium p n t) =
      Real.log p * (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (p : ℝ) ^ (-t * (k : ℝ))) /
        (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ))) := by
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn
  let g : BoundedSymbol p n → ℝ := fun s ↦ -t * (s.1.1 : ℝ) * Real.log p
  let f : BoundedSymbol p n → ℝ := fun s ↦ (s.1.1 : ℝ) * Real.log p
  rw [boundedGeomEquilibrium_eq_map_bernoulli p hn t,
    integral_map (boundedSymMeasurableEquiv p n).measurable.aemeasurable
      (continuous_log_geomPotential_sdiff p n).aestronglyMeasurable]
  have hcongr : (∫ ω, Real.log (geomPotential p (boundedSymMeasurableEquiv p n ω).1)
      ∂bernoulliFullMeasure g) = ∫ ω, f (ω.1 0) ∂bernoulliFullMeasure g :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [f])
  rw [hcongr, integral_coordZero_bernoulliFullMeasure g f]
  have hnum : (∑ a : BoundedSymbol p n, f a * Real.exp (g a)) =
      ((p : ℝ) - 1) * (Real.log p *
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (p : ℝ) ^ (-t * (k : ℝ))) := by
    rw [sum_boundedSymbol_coord_fst p n
      (fun k ↦ (k : ℝ) * Real.log p * Real.exp (-t * (k : ℝ) * Real.log p))]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [exp_neg_mul_log_eq_rpow]
    ring
  have hden := sum_exp_geomCoordWeight p n t
  rw [hnum, hden, mul_div_mul_left _ _ (cast_sub_one_pos p).ne']

/-- Equilibrium expectation of $\log\psi$ under the ambient pushforward
`boundedGeomAmbientEquilibrium p n t` for $1 \le n$. -/
theorem integral_log_geomPotential_boundedGeomAmbientEquilibrium {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (∫ x, Real.log (geomPotential p x) ∂boundedGeomAmbientEquilibrium p n t) =
      Real.log p * (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (p : ℝ) ^ (-t * (k : ℝ))) /
        (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ))) := by
  have hmeas : Measurable (fun x : ↥(IsLocalRing.maximalIdeal ℤ_[p]) ↦
      Real.log (geomPotential p x)) := by
    have hstep : Measurable (fun x : ↥(IsLocalRing.maximalIdeal ℤ_[p]) ↦ digitA x) := by
      intro S _
      have hunion : (digitA ⁻¹' S : Set ↥(IsLocalRing.maximalIdeal ℤ_[p])) =
          (digitA ⁻¹' S ∩ {0}) ∪ ⋃ s : SchneiderSymbol p, digitA ⁻¹' S ∩ cylinder1 s := by
        ext x
        by_cases hx : x = 0
        · simp [hx]
        · have hx_mem : x ∈ ({0} : Set ↥(IsLocalRing.maximalIdeal ℤ_[p]))ᶜ := hx
          rw [← iUnion_cylinder1] at hx_mem
          obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx_mem
          simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff,
            hx, and_false, false_or, Set.mem_iUnion]
          exact ⟨fun hS ↦ ⟨s, hS, hs⟩, fun ⟨_, hS, _⟩ ↦ hS⟩
      rw [hunion]
      refine MeasurableSet.union
        ((Set.subsingleton_singleton.anti Set.inter_subset_right).measurableSet)
        (MeasurableSet.iUnion fun s ↦ ?_)
      by_cases hs : s.1.1 ∈ S
      · have heq : digitA ⁻¹' S ∩ cylinder1 s = cylinder1 s :=
          Set.inter_eq_right.mpr fun x hx ↦ by
            rw [Set.mem_preimage, hx.2.1]
            exact hs
        rw [heq]
        exact measurableSet_cylinder1 s
      · have heq : digitA ⁻¹' S ∩ cylinder1 s = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxS, hxs⟩ ↦ hs (hxs.2.1 ▸ hxS)
        rw [heq]
        exact MeasurableSet.empty
    have hfun : (fun x : ↥(IsLocalRing.maximalIdeal ℤ_[p]) ↦ Real.log (geomPotential p x)) =
        fun x ↦ (digitA x : ℝ) * Real.log p := funext (log_geomPotential p)
    rw [hfun]
    exact (measurable_of_countable (fun k : ℕ ↦ (k : ℝ) * Real.log p)).comp hstep
  rw [boundedGeomAmbientEquilibrium_def, boundedAmbientEquilibrium_def,
    ← boundedGeomEquilibrium_def,
    integral_map measurable_subtype_coe.aemeasurable hmeas.aestronglyMeasurable,
    integral_log_geomPotential_boundedGeomEquilibrium p hn t]

end BernoulliEquilibrium

/-! ### 3. Derivatives, Monotonicity, Strict Convexity, and Legendre Temperature -/

section DerivativeAndLegendre
variable (p : ℕ) [hp : Fact p.Prime]

private lemma hasDerivAt_rpow_neg_mul (k : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (p : ℝ) ^ (-s * k)) (-k * Real.log p * (p : ℝ) ^ (-t * k)) t := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have heq : (fun s : ℝ ↦ (p : ℝ) ^ (-s * k)) =
      fun s : ℝ ↦ Real.exp (s * (-k * Real.log p)) := by
    ext s
    rw [Real.rpow_def_of_pos hp0]
    congr 1
    ring
  rw [heq]
  have hd : HasDerivAt (fun s : ℝ ↦ s * (-k * Real.log p)) (-k * Real.log p) t := by
    simpa using (hasDerivAt_id t).mul_const (-k * Real.log p)
  simpa [Real.rpow_def_of_pos hp0, mul_comm, mul_left_comm, mul_assoc] using hd.exp

/-- Exact `HasDerivAt` formula for `t ↦ boundedGeomPressure p n t` when $1 \le n$. -/
theorem hasDerivAt_boundedGeomPressure {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    HasDerivAt (boundedGeomPressure p n)
      (-Real.log p * (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (p : ℝ) ^ (-t * (k : ℝ))) /
        (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ)))) t := by
  have hfun : boundedGeomPressure p n = fun s : ℝ ↦
      Real.log ((p : ℝ) - 1) + Real.log (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-s * (k : ℝ))) :=
    funext (boundedGeomPressure_eq_log_sum p hn)
  rw [hfun]
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-s * (k : ℝ)))
      (∑ k ∈ Finset.Icc 1 n, -(k : ℝ) * Real.log p * (p : ℝ) ^ (-t * (k : ℝ))) t :=
    HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_rpow_neg_mul p (k : ℝ) t
  have hsum_eq : (∑ k ∈ Finset.Icc 1 n, -(k : ℝ) * Real.log p * (p : ℝ) ^ (-t * (k : ℝ))) =
      -Real.log p * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (p : ℝ) ^ (-t * (k : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_eq] at hsum
  simpa using (hsum.log (sum_Icc_rpow_pos p hn t).ne').const_add (Real.log ((p : ℝ) - 1))

/-- `boundedGeomPressure p n` is everywhere differentiable on `ℝ` for $1 \le n$. -/
theorem differentiable_boundedGeomPressure {n : ℕ} (hn : 1 ≤ n) :
    Differentiable ℝ (boundedGeomPressure p n) :=
  fun t ↦ (hasDerivAt_boundedGeomPressure p hn t).differentiableAt

/-- `boundedGeomPressure p n` is continuous on `ℝ` for $1 \le n$. -/
theorem continuous_boundedGeomPressure {n : ℕ} (hn : 1 ≤ n) :
    Continuous (boundedGeomPressure p n) :=
  (differentiable_boundedGeomPressure p hn).continuous

/-- Finite-sum formula for `deriv (boundedGeomPressure p n) t` when $1 \le n$. -/
theorem deriv_boundedGeomPressure {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    deriv (boundedGeomPressure p n) t =
      -Real.log p * (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (p : ℝ) ^ (-t * (k : ℝ))) /
        (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ))) :=
  (hasDerivAt_boundedGeomPressure p hn t).deriv

/-- Negated derivative `-deriv (boundedGeomPressure p n) t` as a weighted digit average. -/
theorem neg_deriv_boundedGeomPressure {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    -deriv (boundedGeomPressure p n) t =
      Real.log p * (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (p : ℝ) ^ (-t * (k : ℝ))) /
        (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ))) := by
  rw [deriv_boundedGeomPressure p hn t]
  ring

/-- Ruelle equilibrium identity $\int \log\psi \, d\nu_{t,n} = -\frac{d}{dt} P_n(-t\log\psi)$ for
$1 \le n$. -/
theorem integral_log_geomPotential_eq_neg_deriv {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (∫ y, Real.log (geomPotential p y.1) ∂boundedGeomEquilibrium p n t) =
      -deriv (boundedGeomPressure p n) t := by
  rw [integral_log_geomPotential_boundedGeomEquilibrium p hn t,
    neg_deriv_boundedGeomPressure p hn t]

private lemma sum_Icc_mul_rpow_neg_mul_eq_rat (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (p : ℝ) ^ (-t * (k : ℝ))) =
      ((p : ℝ) ^ (t * ((n + 1 : ℕ) : ℝ)) - ((n : ℝ) + 1) * (p : ℝ) ^ t + (n : ℝ)) /
        ((p : ℝ) ^ (t * (n : ℝ)) * ((p : ℝ) ^ t - 1) ^ 2) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hB_pos : 0 < (p : ℝ) ^ t := Real.rpow_pos_of_pos hp0 t
  have hB1 : (p : ℝ) ^ t - 1 ≠ 0 := sub_ne_zero.mpr (rpow_ne_one_of_ne_zero p ht)
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
    set A := (p : ℝ) ^ (t * (m : ℝ))
    have hA_pos : 0 < A := Real.rpow_pos_of_pos hp0 _
    have hA1 : (p : ℝ) ^ (t * ((m + 1 : ℕ) : ℝ)) = A * (p : ℝ) ^ t := by
      push_cast
      rw [mul_add, mul_one, Real.rpow_add hp0]
    have hA2 : (p : ℝ) ^ (t * ((m + 2 : ℕ) : ℝ)) = A * (p : ℝ) ^ t * (p : ℝ) ^ t := by
      push_cast
      rw [show t * ((m : ℝ) + 2) = t * (m : ℝ) + t + t by ring,
        Real.rpow_add hp0, Real.rpow_add hp0]
    have hinv : (p : ℝ) ^ (-t * ((m + 1 : ℕ) : ℝ)) = (A * (p : ℝ) ^ t)⁻¹ := by
      rw [show -t * ((m + 1 : ℕ) : ℝ) = -(t * ((m + 1 : ℕ) : ℝ)) by ring,
        Real.rpow_neg hp0.le, hA1]
    rw [hA1, hA2, hinv]
    push_cast
    field_simp [hA_pos.ne', hB_pos.ne', hB1]
    ring

/-- Closed-form rational derivative formula for $1 \le n$ and $t \ne 0$:
$\frac{d}{dt} P_n(-t\log\psi) =
\log p \cdot \left(\frac{n}{p^{t n} - 1} - \frac{p^t}{p^t - 1}\right)$. -/
theorem deriv_boundedGeomPressure_eq_rat {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ≠ 0) :
    deriv (boundedGeomPressure p n) t =
      Real.log p * ((n : ℝ) / ((p : ℝ) ^ (t * (n : ℝ)) - 1) -
        (p : ℝ) ^ t / ((p : ℝ) ^ t - 1)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA_pos : 0 < (p : ℝ) ^ (t * (n : ℝ)) := Real.rpow_pos_of_pos hp0 _
  have hB1 : (p : ℝ) ^ t - 1 ≠ 0 := sub_ne_zero.mpr (rpow_ne_one_of_ne_zero p ht)
  have hA1 : (p : ℝ) ^ (t * (n : ℝ)) - 1 ≠ 0 :=
    sub_ne_zero.mpr (rpow_ne_one_of_ne_zero p (mul_ne_zero ht hn0))
  have hAB : (p : ℝ) ^ (t * ((n + 1 : ℕ) : ℝ)) = (p : ℝ) ^ (t * (n : ℝ)) * (p : ℝ) ^ t := by
    push_cast
    rw [mul_add, mul_one, Real.rpow_add hp0]
  rw [deriv_boundedGeomPressure p hn t, sum_Icc_mul_rpow_neg_mul_eq_rat p n ht,
    sum_Icc_rpow_neg_mul_eq_rat p n ht, hAB]
  field_simp [hA_pos.ne', hB1, hA1]
  ring

private lemma sum_Icc_cast_id (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
    push_cast
    ring

/-- Midpoint derivative identity at $t = 0$ for $1 \le n$:
$\left.\frac{d}{dt} P_n(-t\log\psi)\right|_{t = 0} = -\frac{n + 1}{2} \log p$. -/
theorem deriv_boundedGeomPressure_zero {n : ℕ} (hn : 1 ≤ n) :
    deriv (boundedGeomPressure p n) 0 = -(((n : ℝ) + 1) / 2) * Real.log p := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [deriv_boundedGeomPressure p hn 0]
  have hnum : (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (p : ℝ) ^ (-(0 : ℝ) * (k : ℝ))) =
      (n : ℝ) * ((n : ℝ) + 1) / 2 := by
    simp [sum_Icc_cast_id]
  have hden : (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-(0 : ℝ) * (k : ℝ))) = (n : ℝ) := by
    simp only [neg_zero, zero_mul, Real.rpow_zero, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      mul_one]
    exact congrArg Nat.cast (by omega)
  rw [hnum, hden]
  field_simp [hn0]

/-- At $n = 1$, `deriv (boundedGeomPressure p 1) t = -Real.log p` is constant for all `t : ℝ`. -/
theorem deriv_boundedGeomPressure_one (t : ℝ) :
    deriv (boundedGeomPressure p 1) t = -Real.log p := by
  rw [deriv_boundedGeomPressure p le_rfl t, Finset.Icc_self, Finset.sum_singleton,
    Finset.sum_singleton, Nat.cast_one, one_mul,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) _).ne']

/-- Monotonicity of `boundedGeomPressure p n t` in $n$ for $1 \le n \le m$. -/
theorem boundedGeomPressure_mono {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (t : ℝ) :
    boundedGeomPressure p n t ≤ boundedGeomPressure p m t := by
  rw [boundedGeomPressure_eq_log_sum p hn t, boundedGeomPressure_eq_log_sum p (hn.trans hnm) t]
  exact add_le_add_right (Real.log_le_log (sum_Icc_rpow_pos p hn t) <|
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hnm)
      fun _ _ _ ↦ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) _).le) _

/-- Strict antitonicity of `deriv (boundedGeomPressure p n) t` in $n$ for $1 \le n < m$. -/
theorem deriv_boundedGeomPressure_lt_of_lt {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) (t : ℝ) :
    deriv (boundedGeomPressure p m) t < deriv (boundedGeomPressure p n) t := by
  have hstep {k : ℕ} (hk : 1 ≤ k) :
      deriv (boundedGeomPressure p (k + 1)) t < deriv (boundedGeomPressure p k) t := by
    set Z := ∑ j ∈ Finset.Icc 1 k, (p : ℝ) ^ (-t * (j : ℝ))
    set N := ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * (p : ℝ) ^ (-t * (j : ℝ))
    set a := (p : ℝ) ^ (-t * ((k + 1 : ℕ) : ℝ))
    have hZ : 0 < Z := sum_Icc_rpow_pos p hk t
    have ha : 0 < a := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) _
    have hZa : 0 < Z + a := add_pos hZ ha
    have hN_lt : N < ((k + 1 : ℕ) : ℝ) * Z := by
      rw [Finset.mul_sum]
      refine Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩ fun j hj ↦ ?_
      have hjk : (j : ℝ) < ((k + 1 : ℕ) : ℝ) :=
        Nat.cast_lt.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
      exact mul_lt_mul_of_pos_right hjk (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) _)
    have hquot : N / Z < (N + ((k + 1 : ℕ) : ℝ) * a) / (Z + a) := by
      rw [div_lt_div_iff₀ hZ hZa]
      nlinarith
    rw [deriv_boundedGeomPressure p (Nat.le_add_left 1 k) t, deriv_boundedGeomPressure p hk t,
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 k),
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]
    change -Real.log p * (N + ((k + 1 : ℕ) : ℝ) * a) / (Z + a) < -Real.log p * N / Z
    rw [neg_mul, neg_div, neg_mul, neg_div, neg_lt_neg_iff, mul_div_assoc, mul_div_assoc]
    exact mul_lt_mul_of_pos_left hquot (log_prime_pos p)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hnm
  clear hnm
  induction d with
  | zero => simpa using hstep hn
  | succ d ih =>
    have h1 : n + (d + 1) + 1 = (n + d + 1) + 1 := by omega
    rw [h1]
    exact (hstep (by omega)).trans ih

/-- Antitonicity of `deriv (boundedGeomPressure p n) t` in $n$ for $1 \le n \le m$. -/
theorem deriv_boundedGeomPressure_anti {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (t : ℝ) :
    deriv (boundedGeomPressure p m) t ≤ deriv (boundedGeomPressure p n) t := by
  rcases eq_or_lt_of_le hnm with rfl | hlt
  · exact le_rfl
  · exact (deriv_boundedGeomPressure_lt_of_lt p hn hlt t).le

/-- Lower range bound $\log p \le -\frac{d}{dt} P_n(-t\log\psi)$ for $1 \le n$. -/
theorem log_le_neg_deriv_boundedGeomPressure {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    Real.log p ≤ -deriv (boundedGeomPressure p n) t := by
  rw [neg_deriv_boundedGeomPressure p hn t]
  have hZ : 0 < ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ)) := sum_Icc_rpow_pos p hn t
  have hle : (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ))) ≤
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (p : ℝ) ^ (-t * (k : ℝ)) :=
    Finset.sum_le_sum fun k hk ↦ by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
      simpa using mul_le_mul_of_nonneg_right hk1
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) _).le
  rw [le_div_iff₀ hZ]
  exact mul_le_mul_of_nonneg_left hle (log_prime_pos p).le

/-- Upper range bound $-\frac{d}{dt} P_n(-t\log\psi) \le n \log p$ for $1 \le n$. -/
theorem neg_deriv_boundedGeomPressure_le_mul_log {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    -deriv (boundedGeomPressure p n) t ≤ (n : ℝ) * Real.log p := by
  rw [neg_deriv_boundedGeomPressure p hn t]
  have hZ : 0 < ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ)) := sum_Icc_rpow_pos p hn t
  have hle : (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (p : ℝ) ^ (-t * (k : ℝ))) ≤
      (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) _).le
  rw [div_le_iff₀ hZ]
  linarith [mul_le_mul_of_nonneg_left hle (log_prime_pos p).le]

/-- Strict lower range bound $\log p < -\frac{d}{dt} P_n(-t\log\psi)$ when $2 \le n$. -/
theorem log_lt_neg_deriv_boundedGeomPressure {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    Real.log p < -deriv (boundedGeomPressure p n) t := by
  calc Real.log p = -deriv (boundedGeomPressure p 1) t := by
        rw [deriv_boundedGeomPressure_one, neg_neg]
    _ < -deriv (boundedGeomPressure p n) t :=
        neg_lt_neg (deriv_boundedGeomPressure_lt_of_lt p le_rfl hn t)

/-- Strict upper range bound $-\frac{d}{dt} P_n(-t\log\psi) < n \log p$ when $2 \le n$. -/
theorem neg_deriv_boundedGeomPressure_lt_mul_log {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    -deriv (boundedGeomPressure p n) t < (n : ℝ) * Real.log p := by
  have hn1 : 1 ≤ n := by omega
  rw [neg_deriv_boundedGeomPressure p hn1 t]
  have hZ : 0 < ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ)) := sum_Icc_rpow_pos p hn1 t
  have hlt : (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (p : ℝ) ^ (-t * (k : ℝ))) <
      (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum (fun k hk ↦ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) _).le)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩, ?_⟩
    have h1n : ((1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
    exact mul_lt_mul_of_pos_right h1n (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) _)
  rw [div_lt_iff₀ hZ]
  nlinarith [log_prime_pos p]

private lemma hasDerivAt_deriv_boundedGeomPressure {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    HasDerivAt (deriv (boundedGeomPressure p n))
      ((Real.log p) ^ 2 *
        ((∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * (p : ℝ) ^ (-t * (k : ℝ))) *
            (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ))) -
          (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (p : ℝ) ^ (-t * (k : ℝ))) ^ 2) /
        (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ))) ^ 2) t := by
  have hfun : deriv (boundedGeomPressure p n) = fun s : ℝ ↦
      (-Real.log p * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (p : ℝ) ^ (-s * (k : ℝ))) /
        (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-s * (k : ℝ))) :=
    funext (deriv_boundedGeomPressure p hn)
  rw [hfun]
  have hdZ : HasDerivAt (fun s : ℝ ↦ ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-s * (k : ℝ)))
      (∑ k ∈ Finset.Icc 1 n, -(k : ℝ) * Real.log p * (p : ℝ) ^ (-t * (k : ℝ))) t :=
    HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_rpow_neg_mul p (k : ℝ) t
  have hdN0 : HasDerivAt (fun s : ℝ ↦ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (p : ℝ) ^ (-s * (k : ℝ)))
      (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (-(k : ℝ) * Real.log p * (p : ℝ) ^ (-t * (k : ℝ)))) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_rpow_neg_mul p (k : ℝ) t).const_mul (k : ℝ)
  have hdN := hdN0.const_mul (-Real.log p)
  convert hdN.div hdZ (sum_Icc_rpow_pos p hn t).ne' using 1
  have hZ1 : (∑ k ∈ Finset.Icc 1 n, -(k : ℝ) * Real.log p * (p : ℝ) ^ (-t * (k : ℝ))) =
      -Real.log p * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (p : ℝ) ^ (-t * (k : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hN1 : (∑ k ∈ Finset.Icc 1 n,
      (k : ℝ) * (-(k : ℝ) * Real.log p * (p : ℝ) ^ (-t * (k : ℝ)))) =
      -Real.log p * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * (p : ℝ) ^ (-t * (k : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hZ1, hN1]
  ring

/-- `deriv (boundedGeomPressure p n)` is differentiable on `ℝ` for $1 \le n$. -/
theorem differentiable_deriv_boundedGeomPressure {n : ℕ} (hn : 1 ≤ n) :
    Differentiable ℝ (deriv (boundedGeomPressure p n)) :=
  fun t ↦ (hasDerivAt_deriv_boundedGeomPressure p hn t).differentiableAt

/-- Strict positivity of the second derivative $\frac{d^2}{dt^2} P_n(-t\log\psi) > 0$ for
$2 \le n$. -/
theorem deriv_deriv_boundedGeomPressure_pos {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    0 < deriv (deriv (boundedGeomPressure p n)) t := by
  have hn1 : 1 ≤ n := by omega
  rw [(hasDerivAt_deriv_boundedGeomPressure p hn1 t).deriv]
  let S := Finset.Icc 1 n
  let a (k : ℕ) : ℝ := (p : ℝ) ^ (-t * (k : ℝ))
  have ha_pos (k : ℕ) : 0 < a k := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.out.pos) _
  have hZ : 0 < ∑ k ∈ S, a k := sum_Icc_rpow_pos p hn1 t
  let term (j k : ℕ) : ℝ := ((j : ℝ) - (k : ℝ)) ^ 2 * a j * a k
  have hterm_nn (j k : ℕ) : 0 ≤ term j k :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (ha_pos j).le) (ha_pos k).le
  have hid : 2 * ((∑ k ∈ S, (k : ℝ) ^ 2 * a k) * (∑ k ∈ S, a k) -
        (∑ k ∈ S, (k : ℝ) * a k) ^ 2) =
      ∑ j ∈ S, ∑ k ∈ S, term j k := by
    have hrow_eq (j : ℕ) : (∑ k ∈ S, term j k) =
        ((j : ℝ) ^ 2 * a j) * (∑ k ∈ S, a k) -
          2 * ((j : ℝ) * a j) * (∑ k ∈ S, (k : ℝ) * a k) +
          a j * (∑ k ∈ S, (k : ℝ) ^ 2 * a k) := by
      have hterm_eq (k : ℕ) : term j k =
          ((j : ℝ) ^ 2 * a j) * a k - 2 * ((j : ℝ) * a j) * ((k : ℝ) * a k) +
            a j * ((k : ℝ) ^ 2 * a k) := by
        dsimp only [term]
        ring
      simp_rw [hterm_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hrow_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    ring
  have h1S : 1 ∈ S := Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩
  have h2S : 2 ∈ S := Finset.mem_Icc.mpr ⟨by omega, hn⟩
  have hpos_inner : 0 < ∑ j ∈ S, ∑ k ∈ S, term j k := by
    have h12 : 0 < term 1 2 := by
      have hsq : (((1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) ^ 2 = 1 := by norm_num
      dsimp only [term]
      rw [hsq, one_mul]
      exact mul_pos (ha_pos 1) (ha_pos 2)
    have hrow : term 1 2 ≤ ∑ k ∈ S, term 1 k := Finset.single_le_sum (fun k _ ↦ hterm_nn 1 k) h2S
    exact h12.trans_le (hrow.trans <| Finset.single_le_sum
      (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hterm_nn j k) h1S)
  have hvar : 0 < (∑ k ∈ S, (k : ℝ) ^ 2 * a k) * (∑ k ∈ S, a k) -
      (∑ k ∈ S, (k : ℝ) * a k) ^ 2 := by linarith
  have hlog2 : 0 < (Real.log p) ^ 2 := sq_pos_of_pos (log_prime_pos p)
  positivity

/-- For $2 \le n$, `deriv (boundedGeomPressure p n)` is strictly increasing on `ℝ`. -/
theorem strictMono_deriv_boundedGeomPressure {n : ℕ} (hn : 2 ≤ n) :
    StrictMono (deriv (boundedGeomPressure p n)) :=
  strictMono_of_deriv_pos (deriv_deriv_boundedGeomPressure_pos p hn)

/-- For $2 \le n$, `t ↦ -deriv (boundedGeomPressure p n) t` is strictly decreasing on `ℝ`. -/
theorem strictAnti_neg_deriv_boundedGeomPressure {n : ℕ} (hn : 2 ≤ n) :
    StrictAnti (fun t : ℝ ↦ -deriv (boundedGeomPressure p n) t) :=
  (strictMono_deriv_boundedGeomPressure p hn).neg

/-- For $2 \le n$, `boundedGeomPressure p n` is strictly convex on `ℝ`. -/
theorem strictConvexOn_boundedGeomPressure {n : ℕ} (hn : 2 ≤ n) :
    StrictConvexOn ℝ Set.univ (boundedGeomPressure p n) :=
  (strictMono_deriv_boundedGeomPressure p hn).strictConvexOn_univ_of_deriv
    (continuous_boundedGeomPressure p (by omega))

/-- Limit $\lim_{t \to +\infty} (-\frac{d}{dt} P_n(-t\log\psi)) = \log p$ for $1 \le n$. -/
theorem tendsto_neg_deriv_boundedGeomPressure_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun t : ℝ ↦ -deriv (boundedGeomPressure p n) t) atTop (𝓝 (Real.log p)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1 : Tendsto (fun t : ℝ ↦ (p : ℝ) ^ (-t)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(t * Real.log p))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp <|
        Filter.Tendsto.atTop_mul_const (log_prime_pos p) tendsto_id
    exact hexp.congr fun t ↦ by rw [Real.rpow_def_of_pos hp0]; congr 1; ring
  have ht2 : Tendsto (fun t : ℝ ↦ (p : ℝ) ^ (-t * (n : ℝ))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ t * (n : ℝ)) atTop atTop :=
      Filter.Tendsto.atTop_mul_const hn_pos tendsto_id
    exact (ht1.comp hmul).congr fun t ↦ by dsimp only [Function.comp_apply]; congr 1; ring
  have hlim : Tendsto (fun t : ℝ ↦
      Real.log p * (1 / (1 - (p : ℝ) ^ (-t)) -
        (n : ℝ) * (p : ℝ) ^ (-t * (n : ℝ)) / (1 - (p : ℝ) ^ (-t * (n : ℝ)))))
      atTop (𝓝 (Real.log p * (1 / (1 - 0) - (n : ℝ) * 0 / (1 - 0)))) :=
    (((tendsto_const_nhds.div (tendsto_const_nhds.sub ht1) (by norm_num)).sub
      ((ht2.const_mul (n : ℝ)).div (tendsto_const_nhds.sub ht2) (by norm_num))).const_mul _)
  simp only [sub_zero, div_one, mul_zero, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [deriv_boundedGeomPressure_eq_rat p hn ht.ne']
  have hB : (p : ℝ) ^ t * (p : ℝ) ^ (-t) = 1 := by
    rw [← Real.rpow_add hp0, add_neg_cancel, Real.rpow_zero]
  have hA : (p : ℝ) ^ (t * (n : ℝ)) * (p : ℝ) ^ (-t * (n : ℝ)) = 1 := by
    rw [← Real.rpow_add hp0, show t * (n : ℝ) + -t * (n : ℝ) = 0 by ring, Real.rpow_zero]
  have hB1 : (p : ℝ) ^ t - 1 ≠ 0 := sub_ne_zero.mpr (rpow_ne_one_of_ne_zero p ht.ne')
  have hA1 : (p : ℝ) ^ (t * (n : ℝ)) - 1 ≠ 0 :=
    sub_ne_zero.mpr (rpow_ne_one_of_ne_zero p (mul_ne_zero ht.ne' hn_pos.ne'))
  have hBn1 : 1 - (p : ℝ) ^ (-t) ≠ 0 :=
    sub_ne_zero.mpr (rpow_ne_one_of_ne_zero p (neg_ne_zero.mpr ht.ne')).symm
  have hAn1 : 1 - (p : ℝ) ^ (-t * (n : ℝ)) ≠ 0 := sub_ne_zero.mpr
    (rpow_ne_one_of_ne_zero p (mul_ne_zero (neg_ne_zero.mpr ht.ne') hn_pos.ne')).symm
  have hq1 : (p : ℝ) ^ t / ((p : ℝ) ^ t - 1) = 1 / (1 - (p : ℝ) ^ (-t)) := by
    rw [div_eq_div_iff hB1 hBn1]; linear_combination -hB
  have hq2 : (n : ℝ) / ((p : ℝ) ^ (t * (n : ℝ)) - 1) =
      (n : ℝ) * (p : ℝ) ^ (-t * (n : ℝ)) / (1 - (p : ℝ) ^ (-t * (n : ℝ))) := by
    rw [div_eq_div_iff hA1 hAn1]; linear_combination -(n : ℝ) * hA
  rw [hq1, hq2]; ring

/-- Limit $\lim_{t \to -\infty} (-\frac{d}{dt} P_n(-t\log\psi)) = n \log p$ for $1 \le n$. -/
theorem tendsto_neg_deriv_boundedGeomPressure_atBot {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun t : ℝ ↦ -deriv (boundedGeomPressure p n) t) atBot (𝓝 ((n : ℝ) * Real.log p)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht1 : Tendsto (fun t : ℝ ↦ (p : ℝ) ^ t) atBot (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (t * Real.log p)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.atBot_mul_const (log_prime_pos p) tendsto_id)
    exact hexp.congr fun t ↦ by rw [Real.rpow_def_of_pos hp0]; congr 1; ring
  have ht2 : Tendsto (fun t : ℝ ↦ (p : ℝ) ^ (t * (n : ℝ))) atBot (𝓝 0) :=
    ht1.comp (Filter.Tendsto.atBot_mul_const hn_pos tendsto_id)
  have hlim : Tendsto (fun t : ℝ ↦
      -Real.log p * ((n : ℝ) / ((p : ℝ) ^ (t * (n : ℝ)) - 1) -
        (p : ℝ) ^ t / ((p : ℝ) ^ t - 1)))
      atBot (𝓝 (-Real.log p * ((n : ℝ) / (0 - 1) - 0 / (0 - 1)))) :=
    ((tendsto_const_nhds.div (ht2.sub tendsto_const_nhds) (by norm_num)).sub
      (ht1.div (ht1.sub tendsto_const_nhds) (by norm_num))).const_mul (-Real.log p)
  have htarget : -Real.log p * ((n : ℝ) / (0 - 1) - 0 / (0 - 1)) = (n : ℝ) * Real.log p := by ring
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
  rw [deriv_boundedGeomPressure_eq_rat p hn ht.ne]
  ring

/-- For $2 \le n$ and $\alpha \in (\log p, n \log p)$, there exists a unique $t \in \mathbb{R}$
satisfying $-\frac{d}{dt} P_n(-t\log\psi) = \alpha$. -/
theorem existsUnique_neg_deriv_boundedGeomPressure_eq {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.log p) ((n : ℝ) * Real.log p)) :
    ∃! t : ℝ, -deriv (boundedGeomPressure p n) t = α := by
  have hn1 : 1 ≤ n := by omega
  let g : ℝ → ℝ := fun t ↦ -deriv (boundedGeomPressure p n) t
  have hg_cont : Continuous g :=
    (differentiable_deriv_boundedGeomPressure p hn1).continuous.neg
  have hg_anti : StrictAnti g := strictAnti_neg_deriv_boundedGeomPressure p hn
  obtain ⟨t₁, ht₁⟩ :=
    ((tendsto_neg_deriv_boundedGeomPressure_atBot p hn1).eventually (Ioi_mem_nhds hα.2)).exists
  obtain ⟨t₂, ht₂⟩ :=
    ((tendsto_neg_deriv_boundedGeomPressure_atTop p hn1).eventually (Iio_mem_nhds hα.1)).exists
  have hmem : α ∈ Set.uIcc (g t₁) (g t₂) := by
    rw [Set.uIcc_comm]
    exact Set.Icc_subset_uIcc ⟨ht₂.le, ht₁.le⟩
  obtain ⟨t₀, _, ht₀⟩ := intermediate_value_uIcc hg_cont.continuousOn hmem
  exact ⟨t₀, ht₀, fun t ht ↦ hg_anti.injective (ht.trans ht₀.symm)⟩

/-- Canonical Legendre inverse temperature $t_{\alpha, n} \in \mathbb{R}$ solving
$-\frac{d}{dt} P_n(-t\log\psi) = \alpha$ when a unique root exists (totalized to `0` otherwise). -/
noncomputable def boundedLegendreTemp (n : ℕ) (α : ℝ) : ℝ := by
  classical
  exact if h : ∃! t : ℝ, -deriv (boundedGeomPressure p n) t = α then h.choose else 0

lemma boundedLegendreTemp_def (n : ℕ) (α : ℝ) :
    boundedLegendreTemp p n α =
      (by classical exact
        if h : ∃! t : ℝ, -deriv (boundedGeomPressure p n) t = α then h.choose else 0) := by
  unfold boundedLegendreTemp; rfl

/-- Specification and uniqueness of `boundedLegendreTemp p n α` for $2 \le n$ and
$\alpha \in (\log p, n \log p)$. -/
theorem boundedLegendreTemp_spec {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.log p) ((n : ℝ) * Real.log p)) :
    -deriv (boundedGeomPressure p n) (boundedLegendreTemp p n α) = α ∧
      ∀ t : ℝ, -deriv (boundedGeomPressure p n) t = α → t = boundedLegendreTemp p n α := by
  classical
  have hex := existsUnique_neg_deriv_boundedGeomPressure_eq p hn hα
  have heq : boundedLegendreTemp p n α = hex.choose := by
    rw [boundedLegendreTemp_def]
    exact dite_eq_left hex
  rw [heq]
  exact hex.choose_spec

/-- Characterization `-deriv (boundedGeomPressure p n) t = α ↔ t = boundedLegendreTemp p n α` for
$2 \le n$ and $\alpha \in (\log p, n \log p)$. -/
theorem neg_deriv_boundedGeomPressure_eq_iff {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.log p) ((n : ℝ) * Real.log p)) {t : ℝ} :
    -deriv (boundedGeomPressure p n) t = α ↔ t = boundedLegendreTemp p n α :=
  ⟨(boundedLegendreTemp_spec p hn hα).2 t,
    fun h ↦ h ▸ (boundedLegendreTemp_spec p hn hα).1⟩

/-- Strict global minimization of $t \mapsto P_n(-t\log\psi) + t \alpha$ at
`boundedLegendreTemp p n α` when $2 \le n$ and $\alpha \in (\log p, n \log p)$. -/
theorem boundedGeomPressure_add_mul_gt_of_ne_legendreTemp {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.log p) ((n : ℝ) * Real.log p)) {t : ℝ}
    (ht : t ≠ boundedLegendreTemp p n α) :
    boundedGeomPressure p n (boundedLegendreTemp p n α) + boundedLegendreTemp p n α * α <
      boundedGeomPressure p n t + t * α := by
  have hn1 : 1 ≤ n := by omega
  set t₀ := boundedLegendreTemp p n α
  let g : ℝ → ℝ := fun s ↦ boundedGeomPressure p n s + s * α
  have hg_deriv (s : ℝ) : HasDerivAt g (deriv (boundedGeomPressure p n) s + α) s := by
    have hd1 := hasDerivAt_boundedGeomPressure p hn1 s
    rw [← deriv_boundedGeomPressure p hn1 s] at hd1
    have hd2 : HasDerivAt (fun x : ℝ ↦ x * α) α s := by
      simpa using (hasDerivAt_id s).mul_const α
    exact hd1.fun_add hd2
  have hd0 : deriv (boundedGeomPressure p n) t₀ + α = 0 := by
    linarith [(boundedLegendreTemp_spec p hn hα).1]
  have hmono := strictMono_deriv_boundedGeomPressure p hn
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun s ↦ deriv (boundedGeomPressure p n) s + α) hlt
      (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt) (fun s _ ↦ hg_deriv s)
    have hneg : deriv (boundedGeomPressure p n) c + α < 0 := by linarith [hmono hc.2]
    have hdiff_pos : 0 < t₀ - t := sub_pos.mpr hlt
    have heq := (eq_div_iff hdiff_pos.ne').mp hslope
    have hprod_neg : (deriv (boundedGeomPressure p n) c + α) * (t₀ - t) < 0 :=
      mul_neg_of_neg_of_pos hneg hdiff_pos
    dsimp only [g] at heq
    linarith
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun s ↦ deriv (boundedGeomPressure p n) s + α) hgt
      (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt) (fun s _ ↦ hg_deriv s)
    have hpos : 0 < deriv (boundedGeomPressure p n) c + α := by linarith [hmono hc.1]
    have hdiff_pos : 0 < t - t₀ := sub_pos.mpr hgt
    have heq := (eq_div_iff hdiff_pos.ne').mp hslope
    have hprod_pos : 0 < (deriv (boundedGeomPressure p n) c + α) * (t - t₀) :=
      mul_pos hpos hdiff_pos
    dsimp only [g] at heq
    linarith

/-- Global minimization inequality
$P_n(-t_\alpha \log\psi) + t_\alpha \alpha \le P_n(-t\log\psi) + t \alpha$ for $2 \le n$ and
$\alpha \in (\log p, n \log p)$. -/
theorem boundedGeomPressure_add_mul_ge_at_legendreTemp {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.log p) ((n : ℝ) * Real.log p)) (t : ℝ) :
    boundedGeomPressure p n (boundedLegendreTemp p n α) + boundedLegendreTemp p n α * α ≤
      boundedGeomPressure p n t + t * α := by
  rcases eq_or_ne t (boundedLegendreTemp p n α) with rfl | hne
  · exact le_rfl
  · exact (boundedGeomPressure_add_mul_gt_of_ne_legendreTemp p hn hα hne).le

end DerivativeAndLegendre

/-! ### 4. Midpoint, Polynomial Characterizations, and Endpoint Derivative Bounds -/

section PolynomialsAndDerivativeBounds
variable (p : ℕ) [hp : Fact p.Prime]

/-- At the midpoint $\alpha = \frac{n + 1}{2}\log p$ ($2 \le n$),
`boundedLegendreTemp p n α = 0`. -/
theorem boundedLegendreTemp_midpoint {n : ℕ} (hn : 2 ≤ n) :
    boundedLegendreTemp p n (((n : ℝ) + 1) / 2 * Real.log p) = 0 := by
  have hlog : 0 < Real.log p := log_prime_pos p
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hα : ((n : ℝ) + 1) / 2 * Real.log p ∈ Set.Ioo (Real.log p) ((n : ℝ) * Real.log p) :=
    ⟨by nlinarith, by nlinarith⟩
  symm
  refine (neg_deriv_boundedGeomPressure_eq_iff p hn hα).mp ?_
  rw [deriv_boundedGeomPressure_zero p (by omega)]
  ring

/-- Degree-$(n - 1)$ polynomial characterization of $-\frac{d}{dt} P_n(-t\log\psi) = \alpha$ in
terms of $X = p^t$ and $K = -\alpha / \log p$ for $1 \le n$. -/
theorem sum_Icc_legendre_poly_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (α t : ℝ) :
    -deriv (boundedGeomPressure p n) t = α ↔
      ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + (-α / Real.log p)) * ((p : ℝ) ^ t) ^ (n - k) = 0 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hlog : 0 < Real.log p := log_prime_pos p
  set K := -α / Real.log p
  set X := (p : ℝ) ^ t
  have hX_pos : 0 < X := Real.rpow_pos_of_pos hp0 t
  have hαK : α = -K * Real.log p := by dsimp only [K]; field_simp [hlog.ne']
  set Z := ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ))
  have hZ_pos : 0 < Z := sum_Icc_rpow_pos p hn t
  have hsum_scale : (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + K) * X ^ (n - k)) =
      X ^ n * ((∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (p : ℝ) ^ (-t * (k : ℝ))) + K * Z) := by
    have hdist : (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (p : ℝ) ^ (-t * (k : ℝ))) + K * Z =
        ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + K) * (p : ℝ) ^ (-t * (k : ℝ)) := by
      dsimp only [Z]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdist, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hpow : X ^ n * (p : ℝ) ^ (-t * (k : ℝ)) = X ^ (n - k) := by
      dsimp only [X]
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le,
        ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0, Nat.cast_sub (Finset.mem_Icc.mp hk).2]
      congr 1; ring
    rw [← hpow]; ring
  rw [neg_deriv_boundedGeomPressure p hn t, div_eq_iff hZ_pos.ne', hsum_scale,
    mul_eq_zero_iff_left (pow_pos hX_pos n).ne', hαK]
  exact ⟨fun h ↦ by nlinarith [hlog], fun h ↦ by nlinarith [hlog]⟩

/-- Telescoping factorization $(X - 1) \sum_{k=1}^n (k + K) X^{n - k} =
(K + 1) X^n + \sum_{j=1}^{n-1} X^j - (K + n)$ for $1 \le n$. -/
theorem legendre_poly_deg_n_factor {n : ℕ} (hn : 1 ≤ n) (K X : ℝ) :
    (X - 1) * (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) + K) * X ^ (n - k)) =
      (K + 1) * X ^ n + (∑ j ∈ Finset.Icc 1 (n - 1), X ^ j) - (K + (n : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => simp; ring
  | succ m ih =>
    have hshift : (∑ k ∈ Finset.Icc 1 (1 + (m + 1)), ((k : ℝ) + K) * X ^ (1 + (m + 1) - k)) =
        X * (∑ k ∈ Finset.Icc 1 (1 + m), ((k : ℝ) + K) * X ^ (1 + m - k)) +
          (((1 + (m + 1) : ℕ) : ℝ) + K) := by
      rw [show 1 + (m + 1) = (1 + m) + 1 by omega,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ 1 + m + 1), Nat.sub_self, pow_zero, mul_one,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have := (Finset.mem_Icc.mp hk).2
      rw [show 1 + m + 1 - k = (1 + m - k) + 1 by omega, pow_succ]; ring
    have hgeom_step : X * (∑ j ∈ Finset.Icc 1 m, X ^ j) + X =
        ∑ j ∈ Finset.Icc 1 (m + 1), X ^ j := by
      clear ih hshift
      induction m with
      | zero => simp
      | succ d ihd =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1),
          Finset.sum_Icc_succ_top (by omega : 1 ≤ d + 1 + 1)]
        have : X * (∑ j ∈ Finset.Icc 1 d, X ^ j + X ^ (d + 1)) + X =
            (X * ∑ j ∈ Finset.Icc 1 d, X ^ j + X) + X ^ (d + 1 + 1) := by rw [pow_succ]; ring
        rw [this, ihd]
    rw [show 1 + m - 1 = m by omega] at ih
    rw [show 1 + (m + 1) - 1 = m + 1 by omega, hshift]
    have hmul : (X - 1) * (X * (∑ k ∈ Finset.Icc 1 (1 + m), ((k : ℝ) + K) * X ^ (1 + m - k)) +
          (((1 + (m + 1) : ℕ) : ℝ) + K)) =
        X * ((X - 1) * ∑ k ∈ Finset.Icc 1 (1 + m), ((k : ℝ) + K) * X ^ (1 + m - k)) +
          (X - 1) * (((1 + (m + 1) : ℕ) : ℝ) + K) := by ring
    rw [hmul, ih, ← hgeom_step, show 1 + (m + 1) = (1 + m) + 1 by omega, pow_succ]
    push_cast; ring

/-- Degree-$n$ polynomial identity $(K + 1) X^n + \sum_{j=1}^{n-1} X^j - (K + n) = 0$ satisfied by
$X = p^{t_{\alpha, n}}$ (with $K = -\alpha / \log p$) for $2 \le n$ and
$\alpha \in (\log p, n\log p)$. -/
theorem legendre_poly_deg_n_eq_zero {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.log p) ((n : ℝ) * Real.log p)) :
    let K := -α / Real.log p
    let X := (p : ℝ) ^ boundedLegendreTemp p n α
    (K + 1) * X ^ n + (∑ j ∈ Finset.Icc 1 (n - 1), X ^ j) - (K + (n : ℝ)) = 0 := by
  dsimp only
  rw [← legendre_poly_deg_n_factor (by omega),
    (sum_Icc_legendre_poly_eq_zero_iff p (by omega) α (boundedLegendreTemp p n α)).mp
      (boundedLegendreTemp_spec p hn hα).1,
    mul_zero]

/-- Equivalence between $-\frac{d}{dt} P_n(-t\log\psi) = \alpha$ and the degree-$n$ polynomial
equation $(K + 1) X^n + \sum_{j=1}^{n-1} X^j - (K + n) = 0$ for $1 \le n$ and $t \ne 0$. -/
theorem legendre_poly_deg_n_eq_zero_iff_of_ne_one {n : ℕ} (hn : 1 ≤ n) (α : ℝ) {t : ℝ}
    (ht : t ≠ 0) :
    -deriv (boundedGeomPressure p n) t = α ↔
      ((-α / Real.log p) + 1) * ((p : ℝ) ^ t) ^ n +
        (∑ j ∈ Finset.Icc 1 (n - 1), ((p : ℝ) ^ t) ^ j) - ((-α / Real.log p) + (n : ℝ)) = 0 := by
  have hX1 : (p : ℝ) ^ t - 1 ≠ 0 := sub_ne_zero.mpr (rpow_ne_one_of_ne_zero p ht)
  rw [← legendre_poly_deg_n_factor hn, mul_eq_zero_iff_left hX1,
    sum_Icc_legendre_poly_eq_zero_iff p hn α t]

/-- Equivalence $P_n(-s\log\psi) = 0 \iff (p^s)^{n+1} - p (p^s)^n + p - 1 = 0$ for $1 \le n$ and
$s \ne 0$. -/
theorem bowen_poly_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs0 : s ≠ 0) :
    boundedGeomPressure p n s = 0 ↔
      ((p : ℝ) ^ s) ^ (n + 1) - (p : ℝ) * ((p : ℝ) ^ s) ^ n + (p : ℝ) - 1 = 0 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  set Y := (p : ℝ) ^ s
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hp0 s
  have hY_ne : Y ≠ 1 := rpow_ne_one_of_ne_zero p hs0
  have hY1 : Y - 1 ≠ 0 := sub_ne_zero.mpr hY_ne
  have hYN : (p : ℝ) ^ (s * (n : ℝ)) = Y ^ n := by
    dsimp only [Y]; rw [Real.rpow_mul hp0.le, Real.rpow_natCast]
  have hq_pos : 0 < (Y ^ n - 1) / (Y ^ n * (Y - 1)) := by
    rcases lt_or_gt_of_ne hY_ne with hlt | hgt
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (pow_lt_one₀ hY_pos.le hlt (by omega)))
        (mul_neg_of_pos_of_neg (pow_pos hY_pos n) (sub_neg.mpr hlt))
    · exact div_pos (sub_pos.mpr (one_lt_pow₀ hgt (by omega)))
        (mul_pos (pow_pos hY_pos n) (sub_pos.mpr hgt))
  have hprod_pos : 0 < ((p : ℝ) - 1) * ((Y ^ n - 1) / (Y ^ n * (Y - 1))) :=
    mul_pos (cast_sub_one_pos p) hq_pos
  have hlog0 : Real.log (((p : ℝ) - 1) * ((Y ^ n - 1) / (Y ^ n * (Y - 1)))) = 0 ↔
      ((p : ℝ) - 1) * ((Y ^ n - 1) / (Y ^ n * (Y - 1))) = 1 :=
    ⟨fun h ↦ by have := congrArg Real.exp h; rwa [Real.exp_log hprod_pos, Real.exp_zero] at this,
     fun h ↦ by rw [h, Real.log_one]⟩
  rw [boundedGeomPressure_eq_log_rat p hn hs0, hYN,
    ← Real.log_mul (cast_sub_one_pos p).ne' hq_pos.ne', hlog0, ← mul_div_assoc,
    div_eq_one_iff_eq (mul_ne_zero (pow_pos hY_pos n).ne' hY1), pow_succ]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Bowen zero-pressure polynomial equation: if $1 \le n$ and $P_n(-s\log\psi) = 0$, then
$Y = p^s$ satisfies $Y^{n + 1} - p Y^n + p - 1 = 0$. -/
theorem bowen_poly_eq_zero_of_boundedGeomPressure_eq_zero {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs : boundedGeomPressure p n s = 0) :
    ((p : ℝ) ^ s) ^ (n + 1) - (p : ℝ) * ((p : ℝ) ^ s) ^ n + (p : ℝ) - 1 = 0 := by
  by_cases hs0 : s = 0
  · subst hs0; rw [Real.rpow_zero, one_pow, one_pow]; ring
  · exact (bowen_poly_eq_zero_iff p hn hs0).mp hs

/-- For $2 \le n$, no real temperature $t$ satisfies $-\frac{d}{dt} P_n(-t\log\psi) = \log p$. -/
theorem not_exists_neg_deriv_boundedGeomPressure_eq_log {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ t : ℝ, -deriv (boundedGeomPressure p n) t = Real.log p :=
  fun ⟨t, ht⟩ ↦ (log_lt_neg_deriv_boundedGeomPressure p hn t).ne' ht

/-- For $2 \le n$, no real temperature $t$ satisfies $-\frac{d}{dt} P_n(-t\log\psi) = n\log p$. -/
theorem not_exists_neg_deriv_boundedGeomPressure_eq_mul_log {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ t : ℝ, -deriv (boundedGeomPressure p n) t = (n : ℝ) * Real.log p :=
  fun ⟨t, ht⟩ ↦ (neg_deriv_boundedGeomPressure_lt_mul_log p hn t).ne ht

/-- At $n = 1$, every $t \in \mathbb{R}$ satisfies $-\frac{d}{dt} P_1(-t\log\psi) = \log p$. -/
theorem neg_deriv_boundedGeomPressure_one_eq_log (t : ℝ) :
    -deriv (boundedGeomPressure p 1) t = Real.log p := by
  rw [deriv_boundedGeomPressure_one p t, neg_neg]

/-- At $n = 1$ and $\alpha = \log p$, the solution $t \in \mathbb{R}$ to
$-\frac{d}{dt} P_1(-t\log\psi) = \log p$ is not unique. -/
theorem not_existsUnique_neg_deriv_boundedGeomPressure_one :
    ¬ ∃! t : ℝ, -deriv (boundedGeomPressure p 1) t = Real.log p := by
  rintro ⟨_, _, huniq⟩
  linarith [huniq 0 (neg_deriv_boundedGeomPressure_one_eq_log p 0),
    huniq 1 (neg_deriv_boundedGeomPressure_one_eq_log p 1)]

/-- At $n = 1$, the rational derivative identity holds identically for every $t \ne 0$. -/
theorem deriv_boundedGeomPressure_one_eq_rat {t : ℝ} (ht : t ≠ 0) :
    -Real.log p =
      Real.log p * ((1 : ℝ) / ((p : ℝ) ^ (t * (1 : ℝ)) - 1) - (p : ℝ) ^ t / ((p : ℝ) ^ t - 1)) := by
  have h := deriv_boundedGeomPressure_eq_rat p (n := 1) le_rfl ht
  rwa [deriv_boundedGeomPressure_one p t, Nat.cast_one] at h

/-- At $n = 2$ and midpoint $K = -3/2$, the unnegated-constant quadratic
$X^2 (K + 1) + X + K - 2$ is strictly negative on all of $\mathbb{R}$ (no real root exists). -/
theorem legendre_poly_plus_const_neg_two_midpoint (X : ℝ) :
    X ^ 2 * ((-3 / 2 : ℝ) + 1) + X + (-3 / 2 : ℝ) - 2 < 0 := by
  nlinarith [sq_nonneg (X - 1)]

/-- For every prime $p$, $n \in \mathbb{N}$, and $X > 0$, the polynomial
$X^{n + 1} + p X^n + p - 1$ is strictly positive (no positive root exists). -/
theorem bowen_poly_plus_pos (n : ℕ) {X : ℝ} (hX : 0 < X) :
    0 < X ^ (n + 1) + (p : ℝ) * X ^ n + (p : ℝ) - 1 := by
  have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp.out.two_le
  have h1 : 0 < X ^ (n + 1) := pow_pos hX (n + 1)
  have h2 : 0 < (p : ℝ) * X ^ n := mul_pos (by linarith) (pow_pos hX n)
  linarith

end PolynomialsAndDerivativeBounds

end Papers.arxiv_2601_05915
