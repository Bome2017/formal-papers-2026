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

public import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
public import PaperLib.MeasureTheory.Geometric.PointwiseFrostman
public import Papers.arxiv_2601_05915.BoundedGeomPressure
public import Papers.arxiv_2601_05915.RationalApproximation

/-!
# Bounded-Valuation Lyapunov and Rational-Approximation Spectra for the Schneider Map

Complete thermodynamic and multifractal determination of the Lyapunov spectrum
$L_{p,n}(\alpha) = \dim_{\mathrm{H}}(J_{p,n}(\alpha))$ and the bounded-valuation $p$-adic rational
approximation spectrum on $(T_{p,n}, p\mathbb{Z}_{p,n} \setminus F)$, together with explicit $n = 2$
and general-$n$ polynomial/midpoint evaluations and boundary/polynomial sharpness counterexamples
under standard Lean axioms:
1. **Bounded-valuation Lyapunov spectrum**: emptiness outside $[\log p, n\log p]$ (and for $n = 0$),
   uniform Legendre upper bound, interior attainment at `boundedLegendreTemp p n α` with unique
   equilibrium state `boundedGeomEquilibrium p n (boundedLegendreTemp p n α)` assigning full measure
   to $J_{p,n}(\alpha)$ for $n \ge 2$ and $\alpha \in (\log p, n\log p)$, constant-digit Cantor
   boundary values at $\alpha = \log p$ and $\alpha = n\log p$, and the unified Legendre infimum
   formula $L_{p,n}(\alpha) = \inf_{t \in \mathbb{R}} (P_n(-t\log\psi) + t\alpha)/\alpha$ for all
   $1 \le n$ and $\alpha \in [\log p, n\log p]$.
2. **Bounded rational-approximation spectrum**: Hausdorff dimension formulas for
   `boundedApproxRateLevelSet p n α` on $[\log p, n\log p]$ and interior Legendre attainment.
3. **Explicit $n = 2$ spectrum and general-$n$ midpoint**: closed formulas for
   `boundedLegendreTemp p 2 α`, `boundedGeomPressure p 2 (boundedLegendreTemp p 2 α)`, and
   `boundedLyapunovSpectrum p 2 α`, midpoint evaluation `boundedLyapunovSpectrum_midpoint` at
   $\frac{n + 1}{2}\log p$, global maximum `boundedTwoMaxDim`, and unique maximizer
   `boundedTwoMaximizer` (alongside the polynomial characterizations re-exported from
   `Papers.arxiv_2601_05915.BoundedGeomPressure`).
4. **Endpoint non-attainment and maximizer counterexamples**: non-attainment of the Legendre
   infimum at $\alpha \in \{\log p, n\log p\}$ for $n \ge 2$ and evaluation of the literal $n = 2$
   maximizer expression at $p = 2$.

## Main declarations
- `Papers.arxiv_2601_05915.boundedLyapunovLevelSet_zero`,
  `Papers.arxiv_2601_05915.boundedLyapunovSpectrum_zero`,
  `Papers.arxiv_2601_05915.boundedLyapunovLevelSet_eq_empty_of_notMem_Icc`,
  `Papers.arxiv_2601_05915.boundedLyapunovSpectrum_eq_zero_of_notMem_Icc`,
  `Papers.arxiv_2601_05915.boundedLyapunovSpectrum_le`,
  `Papers.arxiv_2601_05915.boundedLyapunovSpectrum_le_iInf`,
  `Papers.arxiv_2601_05915.boundedGeomEquilibrium_measure_hasLyapunovExp`,
  `Papers.arxiv_2601_05915.boundedGeomAmbientEquilibrium_boundedLyapunovLevelSet`,
  `Papers.arxiv_2601_05915.boundedLyapunovSpectrum_eq_legendre`,
  `Papers.arxiv_2601_05915.boundedLyapunovSpectrum_interior_equilibrium`,
  `Papers.arxiv_2601_05915.boundedLyapunovSpectrum_log`,
  `Papers.arxiv_2601_05915.boundedLyapunovSpectrum_mul_log`,
  `Papers.arxiv_2601_05915.boundedLyapunovSpectrum_eq_iInf`.
- `Papers.arxiv_2601_05915.toReal_dimH_boundedApproxRateLevelSet_eq_iInf`,
  `Papers.arxiv_2601_05915.toReal_dimH_boundedApproxRateLevelSet_eq_legendre`.
- `Papers.arxiv_2601_05915.boundedLegendreTemp_two`,
  `Papers.arxiv_2601_05915.rpow_boundedLegendreTemp_two`,
  `Papers.arxiv_2601_05915.boundedGeomPressure_two_legendreTemp`,
  `Papers.arxiv_2601_05915.boundedLyapunovSpectrum_two`,
  `Papers.arxiv_2601_05915.boundedLyapunovSpectrum_midpoint`,
  `Papers.arxiv_2601_05915.boundedLyapunovSpectrum_two_midpoint`,
  `Papers.arxiv_2601_05915.boundedTwoMaxDim`,
  `Papers.arxiv_2601_05915.boundedTwoMaximizer`,
  `Papers.arxiv_2601_05915.boundedLyapunovSpectrum_two_le_max`,
  `Papers.arxiv_2601_05915.boundedLyapunovSpectrum_two_at_maximizer`,
  `Papers.arxiv_2601_05915.boundedLyapunovSpectrum_two_eq_max_iff`.
- `Papers.arxiv_2601_05915.not_exists_boundedGeomPressure_attains_at_log`,
  `Papers.arxiv_2601_05915.not_exists_boundedGeomPressure_attains_at_mul_log`,
  `Papers.arxiv_2601_05915.two_mul_log_two_lt_paperTwoMaximizerExpr`,
  `Papers.arxiv_2601_05915.boundedLyapunovSpectrum_two_paperTwoMaximizerExpr_eq_zero`.

## Source correspondence
Sections 3 and 5 (`Lyapunov_scheinder.tex`) of Matias Alvarado and Nicolás Arévalo-Hurtado,
*The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$* (`arXiv:2601.05915`):
- Theorem 3.4 (`\label{LyapunovSpectrumCompactAproximation}`,
  lines 692--712): `boundedLyapunovSpectrum_eq_iInf`, `boundedLyapunovSpectrum_eq_legendre`,
  `boundedLyapunovSpectrum_interior_equilibrium`, `boundedLyapunovSpectrum_log`,
  `boundedLyapunovSpectrum_mul_log`.
- Example 1 (`\label{EcuEjemploP2}`, lines 716--741): `rpow_boundedLegendreTemp_two`,
  `boundedLegendreTemp_two`, `boundedGeomPressure_two_legendreTemp`, `boundedLyapunovSpectrum_two`,
  `boundedLyapunovSpectrum_two_midpoint`, `boundedLyapunovSpectrum_two_log`,
  `boundedLyapunovSpectrum_two_two_mul_log`, `boundedTwoMaxDim`, `boundedTwoMaximizer`,
  `boundedLyapunovSpectrum_two_le_max`, `boundedLyapunovSpectrum_two_at_maximizer`,
  `boundedLyapunovSpectrum_two_eq_max_iff`.
- Remark 3.6 (line 751): `boundedLyapunovSpectrum_midpoint`.
- Theorem 5.3 (lines 955--963): `toReal_dimH_boundedApproxRateLevelSet_eq_iInf`,
  `toReal_dimH_boundedApproxRateLevelSet_eq_legendre`.

## Formalization Notes
In `arXiv:2601.05915`:
1. Theorem 3.4 (lines 692--701) and Theorem 5.3 (lines 955--963) state finite Legendre attainment at
   a unique real solution $t_\alpha$ across $[\log p, n\log p]$: for $n \ge 2$ at the endpoints
   $\alpha \in \{\log p, n\log p\}$, the infimum holds (`boundedLyapunovSpectrum_eq_iInf`) as
   $t \to \pm\infty$ while no real $t$ attains it (`not_exists_boundedGeomPressure_attains_at_log`,
   `not_exists_boundedGeomPressure_attains_at_mul_log`).
2. In Example 1 (line 739), the displayed expression for the maximizer $\alpha$ of $L_{p,2}$ differs
   from `boundedTwoMaximizer p`; at $p = 2$ it exceeds $2\log 2$
   (`two_mul_log_two_lt_paperTwoMaximizerExpr`), where $L_{2,2}$ vanishes.
-/

public section

open Dynamics Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2601_05915

/-! ### 1. Bounded-Valuation Lyapunov Spectrum: Domain, Legendre Bounds, and Attainment -/

section BoundedSpectrumMain
variable (p : ℕ) [hp : Fact p.Prime]

private lemma log_prime_pos' : 0 < Real.log p :=
  Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)

private lemma log_sub_one_nonneg : 0 ≤ Real.log ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp.out.two_le
  exact Real.log_nonneg (by linarith)

/-- At cutoff $n = 0$, `boundedValSet p 0 \ finiteExpansionSet p` is empty. -/
theorem boundedValSet_zero_sdiff_eq_empty :
    boundedValSet p 0 \ finiteExpansionSet p = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have hx0 : x ≠ 0 := ne_zero_of_mem_compl_finiteExpansionSet hx.2
  have h1 : 1 ≤ iterDigitA p 0 x := by
    rw [iterDigitA_zero]
    exact one_le_digitA_of_ne_zero hx0
  have h0 : iterDigitA p 0 x ≤ 0 := hx.1 0 (by simpa using hx0)
  omega

/-- At cutoff $n = 0$, every Lyapunov level set `boundedLyapunovLevelSet p 0 α` is empty. -/
@[simp]
theorem boundedLyapunovLevelSet_zero (α : ℝ) :
    boundedLyapunovLevelSet p 0 α = ∅ := by
  ext x
  simp [boundedValSet_zero_sdiff_eq_empty p]

/-- At cutoff $n = 0$, `boundedLyapunovSpectrum p 0 α = 0` for all `α : ℝ`. -/
@[simp]
theorem boundedLyapunovSpectrum_zero (α : ℝ) :
    boundedLyapunovSpectrum p 0 α = 0 := by
  rw [boundedLyapunovSpectrum_def, boundedLyapunovLevelSet_zero, dimH_empty, ENNReal.toReal_zero]

/-- Outside $[\log p, n\log p]$, `boundedLyapunovLevelSet p n α` is empty. -/
theorem boundedLyapunovLevelSet_eq_empty_of_notMem_Icc {n : ℕ} {α : ℝ}
    (hα : α ∉ Set.Icc (Real.log p) ((n : ℝ) * Real.log p)) :
    boundedLyapunovLevelSet p n α = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦
    hα ⟨hx.2.log_le hx.1.2, hx.2.le_mul_log hx.1⟩

/-- Outside $[\log p, n\log p]$, `boundedLyapunovSpectrum p n α = 0`. -/
theorem boundedLyapunovSpectrum_eq_zero_of_notMem_Icc {n : ℕ} {α : ℝ}
    (hα : α ∉ Set.Icc (Real.log p) ((n : ℝ) * Real.log p)) :
    boundedLyapunovSpectrum p n α = 0 := by
  rw [boundedLyapunovSpectrum_def, boundedLyapunovLevelSet_eq_empty_of_notMem_Icc p hα,
    dimH_empty, ENNReal.toReal_zero]

/-- Uniform lower bound $\log(p - 1) \le P_n(-t\log\psi) + t\alpha$ for $1 \le n$,
$\alpha \in [\log p, n\log p]$, and all $t \in \mathbb{R}$. -/
theorem log_sub_one_le_boundedGeomPressure_add_mul {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (Real.log p) ((n : ℝ) * Real.log p)) (t : ℝ) :
    Real.log ((p : ℝ) - 1) ≤ boundedGeomPressure p n t + t * α := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  rw [boundedGeomPressure_eq_log_sum p hn t]
  rcases le_or_gt 0 t with ht | ht
  · have hle : (p : ℝ) ^ (-t * ((1 : ℕ) : ℝ)) ≤
        ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ)) :=
      Finset.single_le_sum (f := fun k : ℕ ↦ (p : ℝ) ^ (-t * (k : ℝ)))
        (fun _ _ ↦ (Real.rpow_pos_of_pos hp0 _).le) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hp0 _) hle
    rw [Nat.cast_one, mul_one, Real.log_rpow hp0] at hlog
    have hmul : t * Real.log p ≤ t * α := mul_le_mul_of_nonneg_left hα.1 ht
    linarith
  · have hle : (p : ℝ) ^ (-t * (n : ℝ)) ≤
        ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ)) :=
      Finset.single_le_sum (f := fun k : ℕ ↦ (p : ℝ) ^ (-t * (k : ℝ)))
        (fun _ _ ↦ (Real.rpow_pos_of_pos hp0 _).le) (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hp0 _) hle
    rw [Real.log_rpow hp0] at hlog
    have hmul : t * ((n : ℝ) * Real.log p) ≤ t * α := mul_le_mul_of_nonpos_left hα.2 ht.le
    linarith

/-- Nonnegativity $0 \le (P_n(-t\log\psi) + t\alpha) / \alpha$ for $1 \le n$,
$\alpha \in [\log p, n\log p]$, and all $t \in \mathbb{R}$. -/
theorem nonneg_boundedGeomPressure_add_mul_div {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (Real.log p) ((n : ℝ) * Real.log p)) (t : ℝ) :
    0 ≤ (boundedGeomPressure p n t + t * α) / α :=
  div_nonneg ((log_sub_one_nonneg p).trans (log_sub_one_le_boundedGeomPressure_add_mul p hn hα t))
    ((log_prime_pos' p).trans_le hα.1).le

/-- The Legendre quotients $\{ (P_n(-t\log\psi) + t\alpha)/\alpha : t \in \mathbb{R} \}$ are
bounded below on $\mathbb{R}$ when $1 \le n$ and $\alpha \in [\log p, n\log p]$. -/
theorem bddBelow_range_boundedGeomPressure_add_mul_div {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (Real.log p) ((n : ℝ) * Real.log p)) :
    BddBelow (Set.range fun t : ℝ ↦ (boundedGeomPressure p n t + t * α) / α) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact nonneg_boundedGeomPressure_add_mul_div p hn hα t⟩

private noncomputable def boundedPrefixWord {n : ℕ}
    (x : ↥(boundedValSet p n \ finiteExpansionSet p)) (m : ℕ) : List (BoundedSymbol p n) :=
  List.ofFn fun i : Fin m ↦ (boundedCodingHomeomorph p n).symm x i.1

private lemma map_toSchneiderSymbol_boundedPrefixWord {n : ℕ}
    (x : ↥(boundedValSet p n \ finiteExpansionSet p)) (m : ℕ) :
    (boundedPrefixWord p x m).map toSchneiderSymbol =
      List.ofFn fun i : Fin m ↦ (codingHomeomorph p).symm ⟨x.1, x.2.2⟩ i.1 := by
  refine List.ext_getElem (by simp [boundedPrefixWord]) fun j hj1 hj2 ↦ ?_
  exact Prod.ext (Subtype.ext (by simp [boundedPrefixWord]))
    (Subtype.ext (by simp [boundedPrefixWord]))

private lemma wordSumA_boundedPrefixWord {n : ℕ}
    (x : ↥(boundedValSet p n \ finiteExpansionSet p)) (m : ℕ) :
    (wordSumA ((boundedPrefixWord p x m).map toSchneiderSymbol) : ℝ) =
      ∑ k ∈ Finset.range m, (iterDigitA p k x.1 : ℝ) := by
  induction m with
  | zero => simp [boundedPrefixWord]
  | succ m ih =>
    have hfn : boundedPrefixWord p x (m + 1) =
        boundedPrefixWord p x m ++ [(boundedCodingHomeomorph p n).symm x m] := by
      refine List.ext_getElem (by simp [boundedPrefixWord]) fun k hk1 hk2 ↦ ?_
      by_cases hkm : k < m
      · rw [List.getElem_append_left (by simpa [boundedPrefixWord] using hkm)]
        simp only [boundedPrefixWord, List.getElem_ofFn]
      · have hkeq : k = m := by simp [boundedPrefixWord] at hk1; omega
        subst hkeq
        rw [List.getElem_append_right (by simp [boundedPrefixWord])]
        simp only [boundedPrefixWord, List.length_ofFn, Nat.sub_self, List.getElem_singleton,
          List.getElem_ofFn]
    rw [hfn, List.map_append, wordSumA_append, Nat.cast_add, ih, Finset.sum_range_succ]
    simp

/-- Upper bound $L_{p,n}(\alpha) \le (P_n(-t\log\psi) + t\alpha)/\alpha$ for $1 \le n$,
$\alpha \in [\log p, n\log p]$, and every $t \in \mathbb{R}$. -/
theorem boundedLyapunovSpectrum_le {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (Real.log p) ((n : ℝ) * Real.log p)) (t : ℝ) :
    boundedLyapunovSpectrum p n α ≤ (boundedGeomPressure p n t + t * α) / α := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hα_pos : 0 < α := (log_prime_pos' p).trans_le hα.1
  have := isProbabilityMeasure_boundedGeomAmbientEquilibrium p hn t
  set s₀ := (boundedGeomPressure p n t + t * α) / α
  have hs₀ : 0 ≤ s₀ := nonneg_boundedGeomPressure_add_mul_div p hn hα t
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hs_nn : 0 ≤ s₀ + ε := add_nonneg hs₀ hε.le
  have hdim : dimH (boundedLyapunovLevelSet p n α) ≤ ENNReal.ofReal (s₀ + ε) := by
    refine dimH_le_of_prefix_wordCylinder_measure (S := boundedLyapunovLevelSet p n α)
      (fun _ hx ↦ hx.1.2) (boundedGeomAmbientEquilibrium p n t) hs_nn fun x hx M ↦ ?_
    let u (m : ℕ) : ℝ := Real.log p * ((∑ k ∈ Finset.range m, (iterDigitA p k x : ℝ)) / (m : ℝ))
    have hu : Tendsto u atTop (𝓝 α) := hasLyapunovExp_iff_tendsto_sum_iterDigitA.mp hx.2
    have hdiv0 : Tendsto (fun m : ℕ ↦ Real.log p / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hgap : Tendsto (fun m : ℕ ↦
        (s₀ + ε) * (u m + Real.log p / (m : ℝ)) - (t * u m + boundedGeomPressure p n t))
        atTop (𝓝 ((s₀ + ε) * (α + 0) - (t * α + boundedGeomPressure p n t))) :=
      (((hu.add hdiv0).const_mul (s₀ + ε)).sub
        ((hu.const_mul t).add tendsto_const_nhds))
    have hlim_eq : (s₀ + ε) * (α + 0) - (t * α + boundedGeomPressure p n t) = ε * α := by
      have hs₀α : s₀ * α = boundedGeomPressure p n t + t * α := div_mul_cancel₀ _ hα_pos.ne'
      linarith
    rw [hlim_eq] at hgap
    obtain ⟨m, hm_ineq, hm_ge⟩ := ((hgap.eventually (Ioi_mem_nhds (mul_pos hε hα_pos))).and
      (eventually_ge_atTop (max M 1))).exists
    have hmM : M ≤ m := (le_max_left M 1).trans hm_ge
    have hm1 : 1 ≤ m := (le_max_right M 1).trans hm_ge
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    refine ⟨m, hmM, ?_⟩
    set w_b := boundedPrefixWord p ⟨x, hx.1⟩ m
    set w := w_b.map toSchneiderSymbol
    have hw_eq : (List.ofFn fun i : Fin m ↦ (codingHomeomorph p).symm ⟨x, hx.1.2⟩ i.1) = w :=
      (map_toSchneiderSymbol_boundedPrefixWord p ⟨x, hx.1⟩ m).symm
    rw [hw_eq]
    have hS : (wordSumA w : ℝ) * Real.log p = (m : ℝ) * u m := by
      dsimp only [w, u]
      rw [wordSumA_boundedPrefixWord]
      field_simp [hm_pos.ne']
    have hd_eq : Metric.diam (wordCylinder w) ^ (s₀ + ε) =
        Real.exp (-(s₀ + ε) * (((wordSumA w : ℝ) + 1) * Real.log p)) := by
      rw [diam_wordCylinder, ← Real.rpow_intCast, ← Real.rpow_mul hp0.le,
        Real.rpow_def_of_pos hp0]
      congr 1
      push_cast
      ring
    have hμ_eq : (boundedGeomAmbientEquilibrium p n t).real (wordCylinder w) =
        Real.exp (-t * ((wordSumA w : ℝ) * Real.log p) -
          (m : ℝ) * boundedGeomPressure p n t) := by
      rw [boundedGeomAmbientEquilibrium_real_wordCylinder p hn t w_b]
      have hlen : (w_b.length : ℝ) = (m : ℝ) := by simp [w_b, boundedPrefixWord]
      rw [hlen, Real.rpow_def_of_pos hp0, ← Real.exp_add]
      congr 1
      ring
    rw [hd_eq, hμ_eq]
    refine Real.exp_le_exp.mpr ?_
    have hm_mul := mul_le_mul_of_nonneg_left (le_of_lt (sub_pos.mp hm_ineq)) hm_pos.le
    have h1 : (m : ℝ) * ((s₀ + ε) * (u m + Real.log p / (m : ℝ))) =
        (s₀ + ε) * (((wordSumA w : ℝ) + 1) * Real.log p) := by
      have : (m : ℝ) * (Real.log p / (m : ℝ)) = Real.log p := mul_div_cancel₀ _ hm_pos.ne'
      calc (m : ℝ) * ((s₀ + ε) * (u m + Real.log p / (m : ℝ)))
          = (s₀ + ε) * ((m : ℝ) * u m + (m : ℝ) * (Real.log p / (m : ℝ))) := by ring
        _ = (s₀ + ε) * (((wordSumA w : ℝ) + 1) * Real.log p) := by rw [← hS, this]; ring
    have h2 : (m : ℝ) * (t * u m + boundedGeomPressure p n t) =
        t * ((wordSumA w : ℝ) * Real.log p) + (m : ℝ) * boundedGeomPressure p n t := by
      calc (m : ℝ) * (t * u m + boundedGeomPressure p n t)
          = t * ((m : ℝ) * u m) + (m : ℝ) * boundedGeomPressure p n t := by ring
        _ = t * ((wordSumA w : ℝ) * Real.log p) + (m : ℝ) * boundedGeomPressure p n t := by
            rw [← hS]
    linarith
  rw [boundedLyapunovSpectrum_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdim).trans_eq (ENNReal.toReal_ofReal hs_nn)

/-- Legendre infimum upper bound for $1 \le n$ and $\alpha \in [\log p, n\log p]$. -/
theorem boundedLyapunovSpectrum_le_iInf {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (Real.log p) ((n : ℝ) * Real.log p)) :
    boundedLyapunovSpectrum p n α ≤
      ⨅ t : ℝ, (boundedGeomPressure p n t + t * α) / α :=
  le_ciInf (boundedLyapunovSpectrum_le p hn hα)

private lemma measurableSet_hasLyapunovExp_sdiff (n : ℕ) (α : ℝ) :
    MeasurableSet {y : ↥(boundedValSet p n \ finiteExpansionSet p) | HasLyapunovExp p y.1 α} := by
  let f (m : ℕ) (y : ↥(boundedValSet p n \ finiteExpansionSet p)) : ℝ :=
    birkhoffAverage ℝ (schneiderBoundedRestrict p n)
      (fun z ↦ Real.log (geomPotential p z.1)) m y
  have hf_meas (m : ℕ) : Measurable (f m) := by
    simp only [f, birkhoffAverage, birkhoffSum, smul_eq_mul]
    refine measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ ?_)
    have hg : Continuous (fun z : ↥(boundedValSet p n \ finiteExpansionSet p) ↦
        Real.log (geomPotential p z.1)) := by
      let φ : BoundedSymbol p n → ℝ := fun s ↦ (s.1.1 : ℝ) * Real.log p
      have hpull : (fun z : ↥(boundedValSet p n \ finiteExpansionSet p) ↦
          Real.log (geomPotential p z.1)) =
        fun z ↦ φ ((boundedCodingHomeomorph p n).symm z 0) := by
        ext z; simp [φ, iterDigitA_zero]
      rw [hpull]
      exact (continuous_of_discreteTopology (f := φ)).comp
        ((continuous_apply 0).comp (boundedCodingHomeomorph p n).symm.continuous)
    exact (hg.comp ((continuous_schneiderBoundedRestrict p n).iterate k)).measurable
  have hset : {y : ↥(boundedValSet p n \ finiteExpansionSet p) | HasLyapunovExp p y.1 α} =
      {y | Tendsto (fun m ↦ f m y) atTop (𝓝 α)} := by
    ext y
    have heq : (fun m ↦ birkhoffAverage ℝ (schneiderMap p)
        (fun z ↦ Real.log (geomPotential p z)) m y.1) = fun m ↦ f m y := by
      ext m; simp [f, birkhoffAverage, birkhoffSum]
    simp only [Set.mem_ofPred_eq, hasLyapunovExp_def, heq]
  rw [hset]
  exact measurableSet_tendsto (𝓝 α) hf_meas

/-- `boundedLyapunovLevelSet p n α` is Borel measurable in `↥(IsLocalRing.maximalIdeal ℤ_[p])`. -/
theorem measurableSet_boundedLyapunovLevelSet (n : ℕ) (α : ℝ) :
    MeasurableSet (boundedLyapunovLevelSet p n α) := by
  have himg : boundedLyapunovLevelSet p n α =
      Subtype.val ''
        {y : ↥(boundedValSet p n \ finiteExpansionSet p) | HasLyapunovExp p y.1 α} := by
    ext x
    constructor
    · rintro ⟨hx1, hx2⟩; exact ⟨⟨x, hx1⟩, hx2, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
  rw [himg]
  exact (MeasurableEmbedding.subtype_coe
    (isClosed_boundedValSet_sdiff p n).measurableSet).measurableSet_image.mpr
    (measurableSet_hasLyapunovExp_sdiff p n α)

/-- For $2 \le n$ and $\alpha \in (\log p, n\log p)$, `boundedGeomEquilibrium` at
`boundedLegendreTemp p n α` assigns probability `1` to the Lyapunov level set. -/
theorem boundedGeomEquilibrium_measure_hasLyapunovExp {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.log p) ((n : ℝ) * Real.log p)) :
    boundedGeomEquilibrium p n (boundedLegendreTemp p n α)
      {y : ↥(boundedValSet p n \ finiteExpansionSet p) | HasLyapunovExp p y.1 α} = 1 := by
  have hn1 : 1 ≤ n := by omega
  have : Nonempty (BoundedSymbol p n) := nonempty_boundedSymbol p hn1
  set t₀ := boundedLegendreTemp p n α
  let ζ := (-t₀) • boundedLogPsi p n
  let μ := boundedSymEquilibrium p n ζ
  have hhol : IsOneSidedHolder (1 / 2 : ℝ) ζ :=
    (isOneSidedHolder_boundedLogPsi p n (by norm_num)).smul (-t₀)
  obtain ⟨⟨hprob, hmp, hfe⟩, _⟩ :=
    boundedSymEquilibrium_spec p hn1 (by norm_num) (by norm_num) hhol
  have : IsProbabilityMeasure μ := hprob
  have herg : Ergodic (oneSidedMarkovShift (FullRel (BoundedSymbol p n))) μ :=
    @ergodic_of_equilibrium_fullRel _ _ _ _ _ (1 / 2 : ℝ) (by norm_num) (by norm_num) _ hhol μ
      hprob hmp hfe
  have hint_fn : Integrable (boundedLogPsi p n) μ :=
    (isOneSidedHolder_boundedLogPsi p n (θ := (1 / 2 : ℝ)) (by norm_num)).integrable
      (by norm_num) μ
  have heq_ν : boundedGeomEquilibrium p n t₀ = μ.map (boundedSymMeasurableEquiv p n) := by
    rw [boundedGeomEquilibrium_def, boundedEquilibrium_def]
    have hpul : boundedPullback p n (fun x ↦ -t₀ * Real.log (geomPotential p x.1)) = ζ := by
      ext ω; simp [ζ]
    rw [hpul]
  have hint_eq : (∫ ω, boundedLogPsi p n ω ∂μ) = α := by
    have h1 := integral_log_geomPotential_eq_neg_deriv p hn1 t₀
    rw [(boundedLegendreTemp_spec p hn hα).1] at h1
    rw [← h1, heq_ν, integral_map (boundedSymMeasurableEquiv p n).measurable.aemeasurable]
    · exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp)
    · let φ : BoundedSymbol p n → ℝ := fun s ↦ (s.1.1 : ℝ) * Real.log p
      have hpull : (fun z : ↥(boundedValSet p n \ finiteExpansionSet p) ↦
          Real.log (geomPotential p z.1)) =
        fun z ↦ φ ((boundedCodingHomeomorph p n).symm z 0) := by
        ext z; simp [φ, iterDigitA_zero]
      rw [hpull]
      exact ((continuous_of_discreteTopology (f := φ)).comp
        ((continuous_apply 0).comp
          (boundedCodingHomeomorph p n).symm.continuous)).aestronglyMeasurable
  have hae := herg.ae_tendsto_birkhoffAverage_integral hint_fn
  rw [hint_eq] at hae
  have hba (ω : OneSidedMarkovSpace (FullRel (BoundedSymbol p n))) (m : ℕ) :
      birkhoffAverage ℝ (oneSidedMarkovShift (FullRel (BoundedSymbol p n)))
        (boundedLogPsi p n) m ω =
      birkhoffAverage ℝ (schneiderMap p) (fun z ↦ Real.log (geomPotential p z)) m
        (boundedSymMeasurableEquiv p n ω).1 := by
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hiter := (semiconj_boundedSymHomeomorph p n).iterate_right k ω
    have hval : (boundedSymHomeomorph p n
        ((oneSidedMarkovShift (FullRel (BoundedSymbol p n)))^[k] ω)).1 =
        (schneiderMap p)^[k] (boundedSymMeasurableEquiv p n ω).1 := by
      rw [hiter, coe_iterate_schneiderBoundedRestrict, boundedSymHomeomorph_apply,
        boundedSymMeasurableEquiv_apply]
    rw [← hval, boundedLogPsi_def, boundedPullback_apply, ← boundedSymHomeomorph_apply]
    rfl
  have hae' : ∀ᵐ ω ∂μ,
      boundedSymMeasurableEquiv p n ω ∈
        {y : ↥(boundedValSet p n \ finiteExpansionSet p) | HasLyapunovExp p y.1 α} := by
    filter_upwards [hae] with ω hω
    simpa only [Set.mem_ofPred_eq, hasLyapunovExp_def, ← hba ω] using hω
  have hnull : μ ((boundedSymMeasurableEquiv p n) ⁻¹'
      {y : ↥(boundedValSet p n \ finiteExpansionSet p) | HasLyapunovExp p y.1 α})ᶜ = 0 :=
    ae_iff.mp hae'
  have := isProbabilityMeasure_boundedGeomEquilibrium p hn1 t₀
  have hS := measurableSet_hasLyapunovExp_sdiff p n α
  rw [← prob_compl_eq_zero_iff hS, heq_ν,
    Measure.map_apply (boundedSymMeasurableEquiv p n).measurable hS.compl, Set.preimage_compl]
  exact hnull

/-- For $2 \le n$ and $\alpha \in (\log p, n\log p)$, the ambient equilibrium measure
`boundedGeomAmbientEquilibrium p n (boundedLegendreTemp p n α)` assigns mass `1` to
`boundedLyapunovLevelSet p n α`. -/
theorem boundedGeomAmbientEquilibrium_boundedLyapunovLevelSet {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.log p) ((n : ℝ) * Real.log p)) :
    boundedGeomAmbientEquilibrium p n (boundedLegendreTemp p n α)
      (boundedLyapunovLevelSet p n α) = 1 := by
  rw [boundedGeomAmbientEquilibrium_def, boundedAmbientEquilibrium_def,
    ← boundedGeomEquilibrium_def,
    Measure.map_apply measurable_subtype_coe (measurableSet_boundedLyapunovLevelSet p n α)]
  have hpre : Subtype.val ⁻¹' boundedLyapunovLevelSet p n α =
      {y : ↥(boundedValSet p n \ finiteExpansionSet p) | HasLyapunovExp p y.1 α} := by
    ext y
    simp [y.2]
  rw [hpre]
  exact boundedGeomEquilibrium_measure_hasLyapunovExp p hn hα

/-- Pointwise Frostman lower bound
$(P_n(-t_\alpha \log\psi) + t_\alpha \alpha)/\alpha \le L_{p,n}(\alpha)$ for $2 \le n$ and
$\alpha \in (\log p, n\log p)$. -/
theorem boundedGeomPressure_div_add_legendreTemp_le_boundedLyapunovSpectrum {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (Real.log p) ((n : ℝ) * Real.log p)) :
    (boundedGeomPressure p n (boundedLegendreTemp p n α) +
        boundedLegendreTemp p n α * α) / α ≤
      boundedLyapunovSpectrum p n α := by
  have hn1 : 1 ≤ n := by omega
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hα_pos : 0 < α := (log_prime_pos' p).trans hα.1
  set t₀ := boundedLegendreTemp p n α
  set s₀ := (boundedGeomPressure p n t₀ + t₀ * α) / α
  let μ := boundedGeomAmbientEquilibrium p n t₀
  have hμE : μ (boundedLyapunovLevelSet p n α) ≠ 0 := by
    rw [boundedGeomAmbientEquilibrium_boundedLyapunovLevelSet p hn hα]
    exact one_ne_zero
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hs' : s₀ - ε ≤ 0
  · linarith [boundedLyapunovSpectrum_nonneg p n α]
  push Not at hs'
  set s' := s₀ - ε
  have hdim : ENNReal.ofReal s' ≤ dimH (boundedLyapunovLevelSet p n α) := by
    refine ofReal_le_dimH_of_eventually_measure_ball_le hμE fun x hx ↦ ?_
    let S (m : ℕ) : ℕ := ∑ k ∈ Finset.range m, iterDigitA p k x
    have hS_step (m : ℕ) : S (m + 1) = S m + iterDigitA p m x := Finset.sum_range_succ _ m
    have ha_bounds (m : ℕ) : 1 ≤ iterDigitA p m x ∧ iterDigitA p m x ≤ n :=
      ⟨iterDigitA_def p m x ▸
        one_le_digitA_of_ne_zero (mem_compl_finiteExpansionSet_iff.mp hx.1.2 m),
       hx.1.1 m (mem_compl_finiteExpansionSet_iff.mp hx.1.2 m)⟩
    have hS_bounds (m : ℕ) : m ≤ S m ∧ S m ≤ n * m := by
      induction m with
      | zero => simp [S]
      | succ m ih =>
        obtain ⟨h1, h2⟩ := ha_bounds m
        rw [hS_step]
        exact ⟨by omega, by nlinarith⟩
    let u (m : ℕ) : ℝ := Real.log p * ((S m : ℝ) / (m : ℝ))
    have hu : Tendsto u atTop (𝓝 α) := by
      simpa [u, S, Nat.cast_sum] using hasLyapunovExp_iff_tendsto_sum_iterDigitA.mp hx.2
    have hdiv0 : Tendsto (fun m : ℕ ↦ (n : ℝ) * Real.log p / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hgap : Tendsto (fun m : ℕ ↦
        (t₀ * u m + boundedGeomPressure p n t₀) - s' * (u m + (n : ℝ) * Real.log p / (m : ℝ)))
        atTop (𝓝 ((t₀ * α + boundedGeomPressure p n t₀) - s' * (α + 0))) :=
      (((hu.const_mul t₀).add tendsto_const_nhds).sub ((hu.add hdiv0).const_mul s'))
    have hlim_eq : (t₀ * α + boundedGeomPressure p n t₀) - s' * (α + 0) = ε * α := by
      have hs₀α : s₀ * α = boundedGeomPressure p n t₀ + t₀ * α := div_mul_cancel₀ _ hα_pos.ne'
      dsimp only [s']
      linarith
    rw [hlim_eq] at hgap
    obtain ⟨M, hM_ineq⟩ := (eventually_atTop.mp
      (hgap.eventually (Ioi_mem_nhds (mul_pos hε hα_pos))))
    let M₁ := max M 1
    let δ : ℝ := min 1 ((p : ℝ) ^ (-((n * M₁ : ℕ) : ℤ)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (zpow_pos hp0 _)
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r ⟨hr0, hrδ⟩
    have hr1 : r < 1 := hrδ.trans_le (min_le_left _ _)
    have hex : ∃ k : ℕ, (p : ℝ) ^ (-(S k : ℤ)) < r := by
      obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hr0
      refine ⟨k + 1, (zpow_le_zpow_right₀ hp1.le ?_).trans_lt hk⟩
      have := (hS_bounds (k + 1)).1
      omega
    classical
    set m₁ := Nat.find hex with hm₁_def
    have hm₁_ne : m₁ ≠ 0 := by
      intro h0
      have hspec : (p : ℝ) ^ (-(S m₁ : ℤ)) < r := hm₁_def ▸ Nat.find_spec hex
      rw [h0] at hspec
      simp only [S, Finset.range_zero, Finset.sum_empty, CharP.cast_eq_zero, neg_zero,
        zpow_zero] at hspec
      linarith
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm₁_ne
    have hlt_r : (p : ℝ) ^ (-(S (m + 1) : ℤ)) < r := by
      have hspec : (p : ℝ) ^ (-(S m₁ : ℤ)) < r := hm₁_def ▸ Nat.find_spec hex
      rwa [hm_eq] at hspec
    have hr_le : r ≤ (p : ℝ) ^ (-(S m : ℤ)) := by
      refine le_of_not_gt (Nat.find_min hex ?_)
      rw [← hm₁_def, hm_eq]
      exact Nat.lt_succ_self m
    have hm_ge : M₁ ≤ m := by
      by_contra hltM
      have hleM : S (m + 1) ≤ n * M₁ := by
        have := (hS_bounds (m + 1)).2
        have hm1M : m + 1 ≤ M₁ := by omega
        exact this.trans (Nat.mul_le_mul_left n hm1M)
      have hz := zpow_le_zpow_right₀ hp1.le (show -((n * M₁ : ℕ) : ℤ) ≤ -(S (m + 1) : ℤ) by omega)
      linarith [hrδ.trans_le (min_le_right _ _)]
    have hmM : M ≤ m := (le_max_left M 1).trans hm_ge
    have hm1 : 1 ≤ m := (le_max_right M 1).trans hm_ge
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    set w_b := boundedPrefixWord p ⟨x, hx.1⟩ m
    set w := w_b.map toSchneiderSymbol
    have hx_cyl : x ∈ wordCylinder w := by
      rw [show w = List.ofFn fun i : Fin m ↦ (codingHomeomorph p).symm ⟨x, hx.1.2⟩ i.1 from
        map_toSchneiderSymbol_boundedPrefixWord p ⟨x, hx.1⟩ m]
      exact mem_wordCylinder_prefix_symm ⟨x, hx.1.2⟩ m
    have hw_sum : wordSumA w = S m := by
      exact_mod_cast wordSumA_boundedPrefixWord p ⟨x, hx.1⟩ m
    have hball_sub : Metric.ball x r ⊆ wordCylinder w := by
      rw [wordCylinder_eq_ball hx_cyl, hw_sum]
      exact Metric.ball_subset_ball hr_le
    have hμ_cyl : μ (wordCylinder w) =
        ENNReal.ofReal (Real.exp (-t₀ * ((S m : ℝ) * Real.log p) -
          (m : ℝ) * boundedGeomPressure p n t₀)) := by
      dsimp only [μ, w]
      rw [boundedGeomAmbientEquilibrium_wordCylinder p hn1 t₀ w_b, hw_sum]
      have hlen : (w_b.length : ℝ) = (m : ℝ) := by simp [w_b, boundedPrefixWord]
      rw [hlen, Real.rpow_def_of_pos hp0, ← Real.exp_add]
      congr 2
      ring
    have hr_lo : (p : ℝ) ^ (-((S m + n : ℕ) : ℤ)) ≤ r := by
      refine (zpow_le_zpow_right₀ hp1.le ?_).trans hlt_r.le
      have := (ha_bounds m).2
      rw [hS_step]
      omega
    have hrs' : Real.exp (-s' * (((S m : ℝ) + (n : ℝ)) * Real.log p)) ≤ r ^ s' := by
      have heq_l : Real.exp (-s' * (((S m : ℝ) + (n : ℝ)) * Real.log p)) =
          ((p : ℝ) ^ (-((S m + n : ℕ) : ℤ))) ^ s' := by
        rw [← Real.rpow_intCast, ← Real.rpow_mul hp0.le, Real.rpow_def_of_pos hp0]
        congr 1
        push_cast
        ring
      rw [heq_l]
      exact Real.rpow_le_rpow (zpow_nonneg hp0.le _) hr_lo hs'.le
    have hexp_le : Real.exp (-t₀ * ((S m : ℝ) * Real.log p) -
        (m : ℝ) * boundedGeomPressure p n t₀) ≤
        Real.exp (-s' * (((S m : ℝ) + (n : ℝ)) * Real.log p)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmi := mul_le_mul_of_nonneg_left (le_of_lt (sub_pos.mp (hM_ineq m hmM))) hm_pos.le
      have hmu : (m : ℝ) * u m = (S m : ℝ) * Real.log p := by
        dsimp only [u]
        field_simp [hm_pos.ne']
      have hmn : (m : ℝ) * ((n : ℝ) * Real.log p / (m : ℝ)) = (n : ℝ) * Real.log p :=
        mul_div_cancel₀ _ hm_pos.ne'
      have h1 : (m : ℝ) * (t₀ * u m + boundedGeomPressure p n t₀) =
          t₀ * ((S m : ℝ) * Real.log p) + (m : ℝ) * boundedGeomPressure p n t₀ := by
        calc (m : ℝ) * (t₀ * u m + boundedGeomPressure p n t₀)
            = t₀ * ((m : ℝ) * u m) + (m : ℝ) * boundedGeomPressure p n t₀ := by ring
          _ = t₀ * ((S m : ℝ) * Real.log p) + (m : ℝ) * boundedGeomPressure p n t₀ := by rw [hmu]
      have h2 : (m : ℝ) * (s' * (u m + (n : ℝ) * Real.log p / (m : ℝ))) =
          s' * (((S m : ℝ) + (n : ℝ)) * Real.log p) := by
        calc (m : ℝ) * (s' * (u m + (n : ℝ) * Real.log p / (m : ℝ)))
            = s' * ((m : ℝ) * u m + (m : ℝ) * ((n : ℝ) * Real.log p / (m : ℝ))) := by ring
          _ = s' * (((S m : ℝ) + (n : ℝ)) * Real.log p) := by rw [hmu, hmn]; ring
      linarith
    exact (measure_mono hball_sub).trans
      (hμ_cyl.trans_le (ENNReal.ofReal_le_ofReal (hexp_le.trans hrs')))
  have hle : s' ≤ boundedLyapunovSpectrum p n α := by
    rw [boundedLyapunovSpectrum_def, ← ENNReal.toReal_ofReal hs'.le]
    exact ENNReal.toReal_mono (dimH_lt_top _).ne hdim
  dsimp only [s'] at hle
  linarith

/-- Interior Legendre evaluation of the bounded-valuation Lyapunov spectrum for $2 \le n$ and
$\alpha \in (\log p, n\log p)$:
$L_{p,n}(\alpha) = P_n(-t_\alpha \log\psi)/\alpha + t_\alpha$. -/
theorem boundedLyapunovSpectrum_eq_legendre {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.log p) ((n : ℝ) * Real.log p)) :
    boundedLyapunovSpectrum p n α =
      boundedGeomPressure p n (boundedLegendreTemp p n α) / α +
        boundedLegendreTemp p n α := by
  have hα_pos : 0 < α := (log_prime_pos' p).trans hα.1
  have hlo := boundedGeomPressure_div_add_legendreTemp_le_boundedLyapunovSpectrum p hn hα
  have hhi := boundedLyapunovSpectrum_le p (by omega) ⟨hα.1.le, hα.2.le⟩
    (boundedLegendreTemp p n α)
  have heq := le_antisymm hhi hlo
  rw [heq, add_div, mul_div_cancel_right₀ _ hα_pos.ne']

/-- Combined interior Legendre attainment and unique supported equilibrium state for $2 \le n$ and
$\alpha \in (\log p, n\log p)$. -/
theorem boundedLyapunovSpectrum_interior_equilibrium {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.log p) ((n : ℝ) * Real.log p)) :
    boundedLyapunovSpectrum p n α =
      boundedGeomPressure p n (boundedLegendreTemp p n α) / α + boundedLegendreTemp p n α ∧
    -deriv (boundedGeomPressure p n) (boundedLegendreTemp p n α) = α ∧
    (∀ t : ℝ, -deriv (boundedGeomPressure p n) t = α → t = boundedLegendreTemp p n α) ∧
    ∃! ν : Measure ↥(boundedValSet p n \ finiteExpansionSet p),
      IsProbabilityMeasure ν ∧
      MeasurePreserving (schneiderBoundedRestrict p n) ν ν ∧
      measureFreeEnergy (schneiderBoundedRestrict p n)
        (fun y ↦ -boundedLegendreTemp p n α * Real.log (geomPotential p y.1)) ν =
        boundedGeomPressure p n (boundedLegendreTemp p n α) ∧
      ν {y | HasLyapunovExp p y.1 α} = 1 := by
  have hn1 : 1 ≤ n := by omega
  set t₀ := boundedLegendreTemp p n α
  refine ⟨boundedLyapunovSpectrum_eq_legendre p hn hα,
    (boundedLegendreTemp_spec p hn hα).1,
    (boundedLegendreTemp_spec p hn hα).2,
    boundedGeomEquilibrium p n t₀,
    ⟨isProbabilityMeasure_boundedGeomEquilibrium p hn1 t₀,
      measurePreserving_boundedGeomEquilibrium p hn1 t₀,
      measureFreeEnergy_boundedGeomEquilibrium p hn1 t₀,
      boundedGeomEquilibrium_measure_hasLyapunovExp p hn hα⟩,
    fun ν ⟨hprob, hmp, hfe, _⟩ ↦
      @eq_boundedGeomEquilibrium_of_equilibrium p _ n hn1 t₀ ν hprob hmp hfe⟩

private lemma const_digit_dimH_le_boundedLyapunovSpectrum {n k₀ : ℕ}
    (hk₀1 : 1 ≤ k₀) (hk₀n : k₀ ≤ n) :
    Real.log ((p : ℝ) - 1) / ((k₀ : ℝ) * Real.log p) ≤
      boundedLyapunovSpectrum p n ((k₀ : ℝ) * Real.log p) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk₀1
  let B := {b : ℕ // 1 ≤ b ∧ b ≤ p - 1}
  let _ : Fintype B :=
    Fintype.ofFinset (p := {b : ℕ | 1 ≤ b ∧ b ≤ p - 1}) (Finset.Icc 1 (p - 1))
      fun _ ↦ Finset.mem_Icc
  let _ : MeasurableSpace B := ⊤
  have : DiscreteMeasurableSpace B := ⟨fun _ ↦ trivial⟩
  have : Nonempty B := ⟨⟨1, le_rfl, Nat.le_sub_one_of_lt hp.out.one_lt⟩⟩
  let sym : B → SchneiderSymbol p := fun b ↦ (⟨k₀, hk₀1⟩, b)
  let seqOf : (ℕ → B) → (ℕ → SchneiderSymbol p) := fun β j ↦ sym (β j)
  let φ : (ℕ → B) → ↥(IsLocalRing.maximalIdeal ℤ_[p]) := fun β ↦ codingMap p (seqOf β)
  have hsym_meas : Measurable sym := Measurable.of_discrete
  have hφ_meas : Measurable φ := (continuous_codingMap p).measurable.comp <|
    measurable_pi_iff.mpr fun j ↦ hsym_meas.comp (measurable_pi_apply j)
  have hrange_sub : Set.range φ ⊆ boundedLyapunovLevelSet p n ((k₀ : ℝ) * Real.log p) := by
    rintro _ ⟨β, rfl⟩
    refine ⟨⟨fun j _ ↦ ?_, codingMap_mem_compl_finiteExpansionSet (seqOf β)⟩, ?_⟩
    · exact (iterDigitA_codingMap (seqOf β) j).le.trans hk₀n
    · rw [hasLyapunovExp_iff_tendsto_sum_iterDigitA]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hterm : ∀ j : ℕ, (iterDigitA p j (φ β) : ℝ) = (k₀ : ℝ) := fun j ↦
        congrArg Nat.cast (iterDigitA_codingMap (seqOf β) j)
      have hsum : (∑ j ∈ Finset.range m, (iterDigitA p j (φ β) : ℝ)) = (m : ℝ) * (k₀ : ℝ) := by
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
      rw [hsum]
      field_simp [hm0]
  let c₀ := bernoulliCoordMeasure (fun _ : B ↦ (0 : ℝ))
  let μ₀ := Measure.infinitePi (fun _ : ℕ ↦ c₀)
  let ν := μ₀.map φ
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hν_range : ν (Set.range φ) ≠ 0 := by
    intro h0
    have h1 := Measure.le_map_apply hφ_meas.aemeasurable (μ := μ₀) (Set.range φ)
    rw [show φ ⁻¹' Set.range φ = Set.univ from Set.ext fun _ ↦ by simp, measure_univ, h0] at h1
    exact not_le_of_gt zero_lt_one h1
  have hcardB : (∑ _b : B, Real.exp (0 : ℝ)) = (p : ℝ) - 1 := by
    simp only [Real.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hc : Fintype.card B = p - 1 := by
      rw [← Nat.card_eq_fintype_card,
        Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_Icc.symm),
        Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Icc]
      have := hp.out.one_lt; omega
    rw [hc, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
  set s := Real.log ((p : ℝ) - 1) / ((k₀ : ℝ) * Real.log p)
  have hs_nn : 0 ≤ s := div_nonneg (log_sub_one_nonneg p)
    (mul_pos hk₀_pos (log_prime_pos' p)).le
  have hdim : ENNReal.ofReal s ≤ dimH (Set.range φ) := by
    refine ofReal_le_dimH_of_eventually_measure_ball_le_mul hν_range ?_
    rintro _ ⟨β, rfl⟩
    have hp_sub_pos : 0 < (p : ℝ) - 1 := by linarith
    refine ⟨(p : ℝ) - 1, hp_sub_pos, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
    let L := (k₀ : ℝ) * Real.log p
    have hL_pos : 0 < L := mul_pos hk₀_pos (log_prime_pos' p)
    let m : ℕ := ⌊-Real.log r / L⌋₊
    have hq_nn : 0 ≤ -Real.log r / L :=
      div_nonneg (neg_nonneg.mpr (Real.log_neg hr0 hr1).le) hL_pos.le
    have hm_le : (m : ℝ) ≤ -Real.log r / L := Nat.floor_le hq_nn
    have hlt_m1 : -Real.log r / L < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hr_hi : r ≤ (p : ℝ) ^ (-((k₀ * m : ℕ) : ℤ)) := by
      have h1 : Real.log r ≤ -((m : ℝ) * L) := by
        have := (le_div_iff₀ hL_pos).mp hm_le
        linarith
      rw [← Real.exp_log hr0, ← Real.rpow_intCast, Real.rpow_def_of_pos hp0]
      refine Real.exp_le_exp.mpr (h1.trans_eq ?_)
      dsimp only [L]; push_cast; ring
    have hr_lo : Real.exp (-(((m : ℝ) + 1) * L)) ≤ r := by
      have h1 : -(((m : ℝ) + 1) * L) < Real.log r := by
        have := (div_lt_iff₀ hL_pos).mp hlt_m1
        linarith
      rw [← Real.exp_log hr0]
      exact (Real.exp_lt_exp.mpr h1).le
    set w : List (SchneiderSymbol p) := List.ofFn (fun i : Fin m ↦ seqOf β i.1) with hw_def
    have hsum_w : wordSumA w = k₀ * m := by
      have hmap : w.map (fun u : SchneiderSymbol p ↦ u.1.1) = List.replicate m k₀ := by
        refine List.ext_getElem ?_ fun j hj1 _ ↦ ?_
        · rw [hw_def, List.length_map, List.length_ofFn, List.length_replicate]
        · simp only [hw_def, List.getElem_map, List.getElem_ofFn, List.getElem_replicate]
          rfl
      rw [wordSumA_def, hmap, List.sum_replicate, smul_eq_mul, mul_comm]
    have hx_cyl : φ β ∈ wordCylinder w := codingMap_mem_wordCylinder_ofFn (seqOf β) m
    have hball_sub : Metric.ball (φ β) r ⊆ wordCylinder w := by
      rw [wordCylinder_eq_ball hx_cyl, hsum_w]
      exact Metric.ball_subset_ball hr_hi
    have hpre_w : φ ⁻¹' wordCylinder w = (Finset.range m : Set ℕ).pi (fun j ↦ {β j}) := by
      ext γ
      simp only [Set.mem_preimage, wordCylinder_eq_iInter, Set.mem_iInter, Finset.coe_range,
        Set.mem_pi, Set.mem_Iio, Set.mem_singleton_iff]
      constructor
      · intro h j hjm
        have hi := h ⟨j, by rw [hw_def, List.length_ofFn]; exact hjm⟩
        have hget : w.get ⟨j, by rw [hw_def, List.length_ofFn]; exact hjm⟩ = sym (β j) := by
          simp only [hw_def, List.get_eq_getElem, List.getElem_ofFn]
          rfl
        rw [hget] at hi
        have hγ := iterate_codingMap_mem_cylinder1 (seqOf γ) j
        by_contra hne
        have hs_ne : seqOf γ j ≠ sym (β j) := fun heq ↦ hne (congrArg Prod.snd heq)
        exact Set.disjoint_left.mp (disjoint_cylinder1 hs_ne) hγ hi
      · intro h ⟨j, hj⟩
        have hjm : j < m := by rwa [hw_def, List.length_ofFn] at hj
        have hγj : γ j = β j := h j hjm
        have hget : w.get ⟨j, hj⟩ = seqOf γ j := by
          simp only [hw_def, List.get_eq_getElem, List.getElem_ofFn]
          exact congrArg sym hγj.symm
        rw [hget]
        exact iterate_codingMap_mem_cylinder1 (seqOf γ) j
    have hν_w : ν (wordCylinder w) =
        ENNReal.ofReal (Real.exp (-(m : ℝ) * Real.log ((p : ℝ) - 1))) := by
      rw [Measure.map_apply hφ_meas (measurableSet_wordCylinder w), hpre_w,
        Measure.infinitePi_pi (fun _ : ℕ ↦ c₀) (fun _ _ ↦ MeasurableSet.of_discrete)]
      have hprod : (∏ j ∈ Finset.range m, c₀ {β j}) =
          ∏ _j ∈ Finset.range m, ENNReal.ofReal (Real.exp (-Real.log ((p : ℝ) - 1))) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [bernoulliCoordMeasure_singleton, hcardB,
          Real.exp_zero, Real.exp_neg, Real.exp_log hp_sub_pos, one_div]
      rw [hprod, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),
        ← Real.exp_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      congr 2
      ring
    have hrs : Real.exp (-(m : ℝ) * Real.log ((p : ℝ) - 1)) ≤ ((p : ℝ) - 1) * r ^ s := by
      have hsL : s * L = Real.log ((p : ℝ) - 1) := div_mul_cancel₀ _ hL_pos.ne'
      have h1 : Real.exp (-(((m : ℝ) + 1) * L) * s) ≤ r ^ s := by
        rw [Real.exp_mul]
        exact Real.rpow_le_rpow (Real.exp_pos _).le hr_lo hs_nn
      calc Real.exp (-(m : ℝ) * Real.log ((p : ℝ) - 1))
          = Real.exp (Real.log ((p : ℝ) - 1) + -(((m : ℝ) + 1) * L) * s) := by
            congr 1; rw [← hsL]; ring
        _ = ((p : ℝ) - 1) * Real.exp (-(((m : ℝ) + 1) * L) * s) := by
            rw [Real.exp_add, Real.exp_log hp_sub_pos]
        _ ≤ ((p : ℝ) - 1) * r ^ s := mul_le_mul_of_nonneg_left h1 hp_sub_pos.le
    exact (measure_mono hball_sub).trans (hν_w.trans_le (ENNReal.ofReal_le_ofReal hrs))
  have hmono : dimH (Set.range φ) ≤ dimH (boundedLyapunovLevelSet p n ((k₀ : ℝ) * Real.log p)) :=
    dimH_mono hrange_sub
  rw [boundedLyapunovSpectrum_def, ← ENNReal.toReal_ofReal hs_nn]
  exact ENNReal.toReal_mono (dimH_lt_top _).ne (hdim.trans hmono)

private lemma tendsto_sum_finset (s : Finset ℕ) {l : Filter ℝ} {f : ℕ → ℝ → ℝ} {g : ℕ → ℝ}
    (h : ∀ k ∈ s, Tendsto (f k) l (𝓝 (g k))) :
    Tendsto (fun t ↦ ∑ k ∈ s, f k t) l (𝓝 (∑ k ∈ s, g k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

/-- Asymptotic limit $\lim_{t \to +\infty} (P_n(-t\log\psi) + t\log p)/\log p =
\log(p - 1)/\log p$ for $1 \le n$. -/
theorem tendsto_boundedGeomPressure_add_log_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun t : ℝ ↦ (boundedGeomPressure p n t + t * Real.log p) / Real.log p)
      atTop (𝓝 (Real.log ((p : ℝ) - 1) / Real.log p)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hlog : 0 < Real.log p := log_prime_pos' p
  have hsum : Tendsto (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * ((k : ℝ) - 1)))
      atTop (𝓝 (∑ k ∈ Finset.Icc 1 n, if k = 1 then (1 : ℝ) else 0)) := by
    refine tendsto_sum_finset _ fun k hk ↦ ?_
    by_cases hk1 : k = 1
    · subst hk1; simp
    · simp only [hk1, ↓reduceIte]
      have hk_gt : 1 < (k : ℝ) :=
        Nat.one_lt_cast.mpr (lt_of_le_of_ne (Finset.mem_Icc.mp hk).1 (Ne.symm hk1))
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(t * (((k : ℝ) - 1) * Real.log p))))
          atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp <|
          Filter.Tendsto.atTop_mul_const (mul_pos (sub_pos.mpr hk_gt) hlog) tendsto_id
      exact hexp.congr fun t ↦ by rw [Real.rpow_def_of_pos hp0]; congr 1; ring
  have hite : (∑ k ∈ Finset.Icc 1 n, if k = 1 then (1 : ℝ) else 0) = 1 := by
    simp [Finset.mem_Icc, hn]
  rw [hite] at hsum
  have hlog_sum : Tendsto
      (fun t : ℝ ↦ Real.log (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * ((k : ℝ) - 1))))
      atTop (𝓝 0) := by
    simpa using hsum.log one_ne_zero
  have hadd := hlog_sum.const_add (Real.log ((p : ℝ) - 1))
  rw [add_zero] at hadd
  have hnum : Tendsto (fun t : ℝ ↦ boundedGeomPressure p n t + t * Real.log p)
      atTop (𝓝 (Real.log ((p : ℝ) - 1))) := by
    refine hadd.congr fun t ↦ ?_
    rw [boundedGeomPressure_eq_log_sum p hn t]
    set S := ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * ((k : ℝ) - 1))
    have hS_pos : 0 < S := Finset.sum_pos (fun _ _ ↦ Real.rpow_pos_of_pos hp0 _)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
    have hfac : (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ))) = (p : ℝ) ^ (-t) * S := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Real.rpow_add hp0]; congr 1; ring
    rw [hfac, Real.log_mul (Real.rpow_pos_of_pos hp0 _).ne' hS_pos.ne', Real.log_rpow hp0]; ring
  exact hnum.div_const (Real.log p)

/-- Asymptotic limit $\lim_{t \to -\infty} (P_n(-t\log\psi) + t n\log p)/(n\log p) =
\log(p - 1)/(n\log p)$ for $1 \le n$. -/
theorem tendsto_boundedGeomPressure_add_mul_log_atBot {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun t : ℝ ↦
        (boundedGeomPressure p n t + t * ((n : ℝ) * Real.log p)) / ((n : ℝ) * Real.log p))
      atBot (𝓝 (Real.log ((p : ℝ) - 1) / ((n : ℝ) * Real.log p))) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hlog : 0 < Real.log p := log_prime_pos' p
  have hsum : Tendsto (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (t * ((n : ℝ) - (k : ℝ))))
      atBot (𝓝 (∑ k ∈ Finset.Icc 1 n, if k = n then (1 : ℝ) else 0)) := by
    refine tendsto_sum_finset _ fun k hk ↦ ?_
    by_cases hkn : k = n
    · subst hkn; simp
    · simp only [hkn, ↓reduceIte]
      have hk_lt : (k : ℝ) < (n : ℝ) :=
        Nat.cast_lt.mpr (lt_of_le_of_ne (Finset.mem_Icc.mp hk).2 hkn)
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (t * (((n : ℝ) - (k : ℝ)) * Real.log p)))
          atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp <|
          Filter.Tendsto.atBot_mul_const (mul_pos (sub_pos.mpr hk_lt) hlog) tendsto_id
      exact hexp.congr fun t ↦ by rw [Real.rpow_def_of_pos hp0]; congr 1; ring
  have hite : (∑ k ∈ Finset.Icc 1 n, if k = n then (1 : ℝ) else 0) = 1 := by
    simp [Finset.mem_Icc, hn]
  rw [hite] at hsum
  have hlog_sum : Tendsto
      (fun t : ℝ ↦ Real.log (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (t * ((n : ℝ) - (k : ℝ)))))
      atBot (𝓝 0) := by
    simpa using hsum.log one_ne_zero
  have hadd := hlog_sum.const_add (Real.log ((p : ℝ) - 1))
  rw [add_zero] at hadd
  have hnum : Tendsto (fun t : ℝ ↦ boundedGeomPressure p n t + t * ((n : ℝ) * Real.log p))
      atBot (𝓝 (Real.log ((p : ℝ) - 1))) := by
    refine hadd.congr fun t ↦ ?_
    rw [boundedGeomPressure_eq_log_sum p hn t]
    set S := ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (t * ((n : ℝ) - (k : ℝ)))
    have hS_pos : 0 < S := Finset.sum_pos (fun _ _ ↦ Real.rpow_pos_of_pos hp0 _)
      ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
    have hfac : (∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ))) =
        (p : ℝ) ^ (-t * (n : ℝ)) * S := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Real.rpow_add hp0]; congr 1; ring
    rw [hfac, Real.log_mul (Real.rpow_pos_of_pos hp0 _).ne' hS_pos.ne', Real.log_rpow hp0]; ring
  exact hnum.div_const ((n : ℝ) * Real.log p)

/-- Legendre infimum at the left endpoint $\alpha = \log p$ for $1 \le n$. -/
theorem iInf_boundedGeomPressure_at_log {n : ℕ} (hn : 1 ≤ n) :
    (⨅ t : ℝ, (boundedGeomPressure p n t + t * Real.log p) / Real.log p) =
      Real.log ((p : ℝ) - 1) / Real.log p := by
  have h1n : Real.log p ≤ (n : ℝ) * Real.log p :=
    le_mul_of_one_le_left (log_prime_pos' p).le (Nat.one_le_cast.mpr hn)
  have hα : Real.log p ∈ Set.Icc (Real.log p) ((n : ℝ) * Real.log p) := ⟨le_rfl, h1n⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · obtain ⟨t, ht⟩ := ((tendsto_boundedGeomPressure_add_log_atTop p hn).eventually
      (Iio_mem_nhds (lt_add_of_pos_right _ hε))).exists
    exact (ciInf_le (bddBelow_range_boundedGeomPressure_add_mul_div p hn hα) t).trans ht.le
  · refine le_ciInf fun t ↦ div_le_div_of_nonneg_right ?_ (log_prime_pos' p).le
    exact log_sub_one_le_boundedGeomPressure_add_mul p hn hα t

/-- Exact left-endpoint value $L_{p,n}(\log p) = \log(p - 1)/\log p$ for $1 \le n$. -/
theorem boundedLyapunovSpectrum_log {n : ℕ} (hn : 1 ≤ n) :
    boundedLyapunovSpectrum p n (Real.log p) = Real.log ((p : ℝ) - 1) / Real.log p := by
  have h1n : Real.log p ≤ (n : ℝ) * Real.log p :=
    le_mul_of_one_le_left (log_prime_pos' p).le (Nat.one_le_cast.mpr hn)
  have hα : Real.log p ∈ Set.Icc (Real.log p) ((n : ℝ) * Real.log p) := ⟨le_rfl, h1n⟩
  have hlo : Real.log ((p : ℝ) - 1) / Real.log p ≤ boundedLyapunovSpectrum p n (Real.log p) := by
    simpa using const_digit_dimH_le_boundedLyapunovSpectrum p le_rfl hn
  exact le_antisymm ((boundedLyapunovSpectrum_le_iInf p hn hα).trans_eq
    (iInf_boundedGeomPressure_at_log p hn)) hlo

/-- Legendre infimum at the right endpoint $\alpha = n\log p$ for $1 \le n$. -/
theorem iInf_boundedGeomPressure_at_mul_log {n : ℕ} (hn : 1 ≤ n) :
    (⨅ t : ℝ,
        (boundedGeomPressure p n t + t * ((n : ℝ) * Real.log p)) / ((n : ℝ) * Real.log p)) =
      Real.log ((p : ℝ) - 1) / ((n : ℝ) * Real.log p) := by
  have h1n : Real.log p ≤ (n : ℝ) * Real.log p :=
    le_mul_of_one_le_left (log_prime_pos' p).le (Nat.one_le_cast.mpr hn)
  have hα : (n : ℝ) * Real.log p ∈ Set.Icc (Real.log p) ((n : ℝ) * Real.log p) := ⟨h1n, le_rfl⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · obtain ⟨t, ht⟩ := ((tendsto_boundedGeomPressure_add_mul_log_atBot p hn).eventually
      (Iio_mem_nhds (lt_add_of_pos_right _ hε))).exists
    exact (ciInf_le (bddBelow_range_boundedGeomPressure_add_mul_div p hn hα) t).trans ht.le
  · refine le_ciInf fun t ↦ div_le_div_of_nonneg_right ?_
      (mul_pos (Nat.cast_pos.mpr (by omega)) (log_prime_pos' p)).le
    exact log_sub_one_le_boundedGeomPressure_add_mul p hn hα t

/-- Exact right-endpoint value $L_{p,n}(n\log p) = \log(p - 1)/(n\log p)$ for $1 \le n$. -/
theorem boundedLyapunovSpectrum_mul_log {n : ℕ} (hn : 1 ≤ n) :
    boundedLyapunovSpectrum p n ((n : ℝ) * Real.log p) =
      Real.log ((p : ℝ) - 1) / ((n : ℝ) * Real.log p) := by
  have h1n : Real.log p ≤ (n : ℝ) * Real.log p :=
    le_mul_of_one_le_left (log_prime_pos' p).le (Nat.one_le_cast.mpr hn)
  have hα : (n : ℝ) * Real.log p ∈ Set.Icc (Real.log p) ((n : ℝ) * Real.log p) := ⟨h1n, le_rfl⟩
  exact le_antisymm ((boundedLyapunovSpectrum_le_iInf p hn hα).trans_eq
    (iInf_boundedGeomPressure_at_mul_log p hn))
    (const_digit_dimH_le_boundedLyapunovSpectrum p hn le_rfl)

/-- Unified Legendre-transform formula for the bounded-valuation Lyapunov spectrum across the full
compact interval $[\log p, n\log p]$ for $1 \le n$:
$L_{p,n}(\alpha) = \inf_{t \in \mathbb{R}} (P_n(-t\log\psi) + t\alpha)/\alpha$. -/
theorem boundedLyapunovSpectrum_eq_iInf {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (Real.log p) ((n : ℝ) * Real.log p)) :
    boundedLyapunovSpectrum p n α =
      ⨅ t : ℝ, (boundedGeomPressure p n t + t * α) / α := by
  rcases eq_or_lt_of_le hα.1 with rfl | hgt
  · rw [boundedLyapunovSpectrum_log p hn, iInf_boundedGeomPressure_at_log p hn]
  · rcases eq_or_lt_of_le hα.2 with rfl | hlt
    · rw [boundedLyapunovSpectrum_mul_log p hn, iInf_boundedGeomPressure_at_mul_log p hn]
    · have hn2 : 2 ≤ n := by
        have hlt_n : 1 * Real.log p < (n : ℝ) * Real.log p := by linarith [hgt.trans hlt]
        exact_mod_cast lt_of_mul_lt_mul_right hlt_n (log_prime_pos' p).le
      have hα_oo : α ∈ Set.Ioo (Real.log p) ((n : ℝ) * Real.log p) := ⟨hgt, hlt⟩
      have hα_pos : 0 < α := (log_prime_pos' p).trans hgt
      refine le_antisymm (boundedLyapunovSpectrum_le_iInf p hn hα) ?_
      calc (⨅ t : ℝ, (boundedGeomPressure p n t + t * α) / α)
          ≤ (boundedGeomPressure p n (boundedLegendreTemp p n α) +
              boundedLegendreTemp p n α * α) / α :=
            ciInf_le (bddBelow_range_boundedGeomPressure_add_mul_div p hn hα) _
        _ = boundedLyapunovSpectrum p n α := by
            rw [add_div, mul_div_cancel_right₀ _ hα_pos.ne',
              boundedLyapunovSpectrum_eq_legendre p hn2 hα_oo]

end BoundedSpectrumMain

/-! ### 2. Bounded-Valuation Rational-Approximation Spectrum -/

section BoundedApproxSpectrum
variable (p : ℕ) [hp : Fact p.Prime]

/-- Outside $[\log p, n\log p]$, `boundedApproxRateLevelSet p n α` is empty. -/
theorem boundedApproxRateLevelSet_eq_empty_of_notMem_Icc {n : ℕ} {α : ℝ}
    (hα : α ∉ Set.Icc (Real.log p) ((n : ℝ) * Real.log p)) :
    boundedApproxRateLevelSet p n α = ∅ := by
  rw [boundedApproxRateLevelSet_eq_boundedLyapunovLevelSet]
  exact boundedLyapunovLevelSet_eq_empty_of_notMem_Icc p hα

/-- Outside $[\log p, n\log p]$, `(dimH (boundedApproxRateLevelSet p n α)).toReal = 0`. -/
theorem toReal_dimH_boundedApproxRateLevelSet_eq_zero_of_notMem_Icc {n : ℕ} {α : ℝ}
    (hα : α ∉ Set.Icc (Real.log p) ((n : ℝ) * Real.log p)) :
    (dimH (boundedApproxRateLevelSet p n α)).toReal = 0 := by
  rw [toReal_dimH_boundedApproxRateLevelSet]
  exact boundedLyapunovSpectrum_eq_zero_of_notMem_Icc p hα

/-- Legendre infimum Hausdorff dimension formula for `boundedApproxRateLevelSet p n α` across
$[\log p, n\log p]$ when $1 \le n$. -/
theorem toReal_dimH_boundedApproxRateLevelSet_eq_iInf {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (Real.log p) ((n : ℝ) * Real.log p)) :
    (dimH (boundedApproxRateLevelSet p n α)).toReal =
      ⨅ t : ℝ, (boundedGeomPressure p n t + t * α) / α := by
  rw [toReal_dimH_boundedApproxRateLevelSet]
  exact boundedLyapunovSpectrum_eq_iInf p hn hα

/-- Interior Legendre evaluation and rational derivative characterization for the Hausdorff
dimension of `boundedApproxRateLevelSet p n α` when $2 \le n$ and $\alpha \in (\log p, n\log p)$. -/
theorem toReal_dimH_boundedApproxRateLevelSet_eq_legendre {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.log p) ((n : ℝ) * Real.log p)) :
    (dimH (boundedApproxRateLevelSet p n α)).toReal =
      boundedGeomPressure p n (boundedLegendreTemp p n α) / α +
        boundedLegendreTemp p n α ∧
    -deriv (boundedGeomPressure p n) (boundedLegendreTemp p n α) = α ∧
    ∀ t : ℝ, t ≠ 0 →
      (-α = Real.log p * ((n : ℝ) / ((p : ℝ) ^ (t * (n : ℝ)) - 1) -
          (p : ℝ) ^ t / ((p : ℝ) ^ t - 1)) ↔
        t = boundedLegendreTemp p n α) := by
  refine ⟨?_, (boundedLegendreTemp_spec p hn hα).1, fun t ht ↦ ?_⟩
  · rw [toReal_dimH_boundedApproxRateLevelSet]
    exact boundedLyapunovSpectrum_eq_legendre p hn hα
  · rw [← deriv_boundedGeomPressure_eq_rat p (by omega) ht,
      ← neg_deriv_boundedGeomPressure_eq_iff p hn hα]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end BoundedApproxSpectrum

/-! ### 3. Explicit $n = 2$ Spectrum, Midpoint Formula, and Global Maximum -/

section ExplicitTwoSpectrum
variable (p : ℕ) [hp : Fact p.Prime]

private lemma sum_Icc_one_two (f : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 2, f k = f 1 + f 2 := by
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]

private lemma boundedGeomPressure_two_eq (t : ℝ) :
    boundedGeomPressure p 2 t =
      Real.log ((p : ℝ) - 1) + Real.log (((p : ℝ) ^ t + 1) / ((p : ℝ) ^ t) ^ 2) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hX : 0 < (p : ℝ) ^ t := Real.rpow_pos_of_pos hp0 t
  rw [boundedGeomPressure_eq_log_sum p (by omega) t, sum_Icc_one_two]
  congr 2
  have h1 : (p : ℝ) ^ (-t * ((1 : ℕ) : ℝ)) = ((p : ℝ) ^ t)⁻¹ := by
    rw [Nat.cast_one, mul_one, Real.rpow_neg hp0.le]
  have h2 : (p : ℝ) ^ (-t * ((2 : ℕ) : ℝ)) = (((p : ℝ) ^ t) ^ 2)⁻¹ := by
    rw [Nat.cast_ofNat, show -t * (2 : ℝ) = -(t + t) by ring, Real.rpow_neg hp0.le,
      Real.rpow_add hp0, sq]
  rw [h1, h2]
  field_simp [hX.ne']

private lemma neg_deriv_boundedGeomPressure_two (t : ℝ) :
    -deriv (boundedGeomPressure p 2) t =
      Real.log p * (((p : ℝ) ^ t + 2) / ((p : ℝ) ^ t + 1)) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hX : 0 < (p : ℝ) ^ t := Real.rpow_pos_of_pos hp0 t
  rw [neg_deriv_boundedGeomPressure p (by omega) t, sum_Icc_one_two, sum_Icc_one_two]
  have h1 : (p : ℝ) ^ (-t * ((1 : ℕ) : ℝ)) = ((p : ℝ) ^ t)⁻¹ := by
    rw [Nat.cast_one, mul_one, Real.rpow_neg hp0.le]
  have h2 : (p : ℝ) ^ (-t * ((2 : ℕ) : ℝ)) = (((p : ℝ) ^ t) ^ 2)⁻¹ := by
    rw [Nat.cast_ofNat, show -t * (2 : ℝ) = -(t + t) by ring, Real.rpow_neg hp0.le,
      Real.rpow_add hp0, sq]
  rw [h1, h2, Nat.cast_one, Nat.cast_ofNat]
  field_simp [hX.ne', (by linarith : (p : ℝ) ^ t + 1 ≠ 0)]

/-- Closed-form Legendre temperature $t_\alpha = \log_p((2\log p - \alpha)/(\alpha - \log p))$ for
$n = 2$ and $\alpha \in (\log p, 2\log p)$. -/
theorem boundedLegendreTemp_two {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.log p) (2 * Real.log p)) :
    boundedLegendreTemp p 2 α =
      Real.log ((2 * Real.log p - α) / (α - Real.log p)) / Real.log p := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hlog : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  have hα_oo : α ∈ Set.Ioo (Real.log p) (((2 : ℕ) : ℝ) * Real.log p) := by simpa using hα
  set X := (2 * Real.log p - α) / (α - Real.log p)
  have hd1 : 0 < α - Real.log p := sub_pos.mpr hα.1
  have hd2 : 0 < 2 * Real.log p - α := sub_pos.mpr hα.2
  have hX_pos : 0 < X := div_pos hd2 hd1
  set t₁ := Real.log X / Real.log p
  have hrpow : (p : ℝ) ^ t₁ = X := by
    rw [Real.rpow_def_of_pos hp0, mul_div_cancel₀ _ hlog.ne', Real.exp_log hX_pos]
  have hq : (X + 2) / (X + 1) = α / Real.log p := by
    dsimp only [X]
    rw [div_eq_div_iff (by positivity) hlog.ne']
    field_simp [hd1.ne']
    ring
  symm
  refine (neg_deriv_boundedGeomPressure_eq_iff p (by omega) hα_oo).mp ?_
  rw [neg_deriv_boundedGeomPressure_two, hrpow, hq, mul_div_cancel₀ _ hlog.ne']

/-- Exponential Legendre temperature $p^{t_\alpha} = (2\log p - \alpha)/(\alpha - \log p) =
-(k + 2)/(k + 1)$ (with $k = -\alpha/\log p$) for $n = 2$ and $\alpha \in (\log p, 2\log p)$. -/
theorem rpow_boundedLegendreTemp_two {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.log p) (2 * Real.log p)) :
    (p : ℝ) ^ boundedLegendreTemp p 2 α = (2 * Real.log p - α) / (α - Real.log p) ∧
    (p : ℝ) ^ boundedLegendreTemp p 2 α =
      -((-α / Real.log p) + 2) / ((-α / Real.log p) + 1) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hlog : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  have hd1 : 0 < α - Real.log p := sub_pos.mpr hα.1
  have hX_pos : 0 < (2 * Real.log p - α) / (α - Real.log p) :=
    div_pos (sub_pos.mpr hα.2) hd1
  have h1 : (p : ℝ) ^ boundedLegendreTemp p 2 α = (2 * Real.log p - α) / (α - Real.log p) := by
    rw [boundedLegendreTemp_two p hα, Real.rpow_def_of_pos hp0,
      mul_div_cancel₀ _ hlog.ne', Real.exp_log hX_pos]
  refine ⟨h1, h1.trans ?_⟩
  have hden2 : -α / Real.log p + 1 ≠ 0 := by
    intro h0
    have := congrArg (· * Real.log p) h0
    field_simp [hlog.ne'] at this
    linarith [hα.1]
  rw [div_eq_div_iff hd1.ne' hden2]
  field_simp [hlog.ne']
  ring

/-- Closed-form geometric pressure $P_2(-t_\alpha \log\psi)$ at the Legendre temperature for
$\alpha \in (\log p, 2\log p)$. -/
theorem boundedGeomPressure_two_legendreTemp {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.log p) (2 * Real.log p)) :
    boundedGeomPressure p 2 (boundedLegendreTemp p 2 α) =
      Real.log ((p : ℝ) - 1) + Real.log (Real.log p) + Real.log (α - Real.log p) -
        2 * Real.log (2 * Real.log p - α) := by
  have hlog : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  have hd1 : 0 < α - Real.log p := sub_pos.mpr hα.1
  have hd2 : 0 < 2 * Real.log p - α := sub_pos.mpr hα.2
  rw [boundedGeomPressure_two_eq, (rpow_boundedLegendreTemp_two p hα).1]
  have hq : ((2 * Real.log p - α) / (α - Real.log p) + 1) /
      ((2 * Real.log p - α) / (α - Real.log p)) ^ 2 =
      Real.log p * (α - Real.log p) / (2 * Real.log p - α) ^ 2 := by
    field_simp [hd1.ne', hd2.ne']; ring
  rw [hq, Real.log_div (mul_pos hlog hd1).ne' (sq_pos_of_pos hd2).ne',
    Real.log_mul hlog.ne' hd1.ne', Real.log_pow, Nat.cast_ofNat]
  ring

/-- Explicit closed-form Lyapunov spectrum $L_{p,2}(\alpha)$ on $(\log p, 2\log p)$. -/
theorem boundedLyapunovSpectrum_two {α : ℝ}
    (hα : α ∈ Set.Ioo (Real.log p) (2 * Real.log p)) :
    boundedLyapunovSpectrum p 2 α =
      (Real.log ((p : ℝ) - 1) + Real.log (Real.log p)) / α +
        Real.log (α - Real.log p) * (1 / α - 1 / Real.log p) +
        Real.log (2 * Real.log p - α) * (1 / Real.log p - 2 / α) := by
  have hlog : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  have hd1 : 0 < α - Real.log p := sub_pos.mpr hα.1
  have hd2 : 0 < 2 * Real.log p - α := sub_pos.mpr hα.2
  have hα_pos : 0 < α := hlog.trans hα.1
  have hα_oo : α ∈ Set.Ioo (Real.log p) (((2 : ℕ) : ℝ) * Real.log p) := by simpa using hα
  rw [boundedLyapunovSpectrum_eq_legendre p (by omega) hα_oo,
    boundedGeomPressure_two_legendreTemp p hα, boundedLegendreTemp_two p hα,
    Real.log_div hd2.ne' hd1.ne']
  field_simp [hα_pos.ne', hlog.ne']
  ring

/-- Midpoint Lyapunov spectrum $L_{p,n}(\frac{n + 1}{2}\log p) =
\frac{2}{n + 1}\frac{\log(p - 1) + \log n}{\log p}$ for $1 \le n$. -/
theorem boundedLyapunovSpectrum_midpoint {n : ℕ} (hn : 1 ≤ n) :
    boundedLyapunovSpectrum p n (((n : ℝ) + 1) / 2 * Real.log p) =
      2 / ((n : ℝ) + 1) * ((Real.log ((p : ℝ) - 1) + Real.log (n : ℝ)) / Real.log p) := by
  have hlog : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  rcases eq_or_lt_of_le hn with rfl | hgt
  · norm_num; simpa using boundedLyapunovSpectrum_log p le_rfl
  · have hn2 : 2 ≤ n := hgt
    have hn2' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
    have hα : ((n : ℝ) + 1) / 2 * Real.log p ∈ Set.Ioo (Real.log p) ((n : ℝ) * Real.log p) :=
      ⟨by nlinarith, by nlinarith⟩
    rw [boundedLyapunovSpectrum_eq_legendre p hn2 hα, boundedLegendreTemp_midpoint p hn2,
      boundedGeomPressure_zero p hn, add_zero]
    field_simp [hlog.ne', (by linarith : (n : ℝ) + 1 ≠ 0)]

/-- Midpoint evaluation
$L_{p,2}(\frac{3}{2}\log p) = \frac{2}{3}\frac{\log(p - 1) + \log 2}{\log p}$ at $n = 2$. -/
theorem boundedLyapunovSpectrum_two_midpoint :
    boundedLyapunovSpectrum p 2 (3 / 2 * Real.log p) =
      2 / 3 * ((Real.log ((p : ℝ) - 1) + Real.log 2) / Real.log p) := by
  convert boundedLyapunovSpectrum_midpoint p (n := 2) (by omega) using 2 <;> norm_num

/-- Left-endpoint value $L_{p,2}(\log p) = \log(p - 1)/\log p$ at $n = 2$. -/
theorem boundedLyapunovSpectrum_two_log :
    boundedLyapunovSpectrum p 2 (Real.log p) = Real.log ((p : ℝ) - 1) / Real.log p :=
  boundedLyapunovSpectrum_log p (by omega)

/-- Right-endpoint value $L_{p,2}(2\log p) = \log(p - 1)/(2\log p)$ at $n = 2$. -/
theorem boundedLyapunovSpectrum_two_two_mul_log :
    boundedLyapunovSpectrum p 2 (2 * Real.log p) = Real.log ((p : ℝ) - 1) / (2 * Real.log p) := by
  simpa using boundedLyapunovSpectrum_mul_log p (n := 2) (by omega)

/-- Maximum Hausdorff dimension $\log_p((p - 1 + \sqrt{p^2 + 2p - 3})/2)$ of the $n = 2$
bounded-valuation subsystem. -/
noncomputable def boundedTwoMaxDim : ℝ :=
  Real.log (((p : ℝ) - 1 + Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ) - 3)) / 2) / Real.log p

omit hp in
lemma boundedTwoMaxDim_def :
    boundedTwoMaxDim p =
      Real.log (((p : ℝ) - 1 + Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ) - 3)) / 2) / Real.log p := by
  unfold boundedTwoMaxDim; rfl

/-- Unique maximizer $\alpha_{\max} = \log p \cdot (1 + 2 / (p + 1 + \sqrt{p^2 + 2p - 3}))$ of
`boundedLyapunovSpectrum p 2`. -/
noncomputable def boundedTwoMaximizer : ℝ :=
  Real.log p * (1 + 2 / ((p : ℝ) + 1 + Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ) - 3)))

omit hp in
lemma boundedTwoMaximizer_def :
    boundedTwoMaximizer p =
      Real.log p * (1 + 2 / ((p : ℝ) + 1 + Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ) - 3))) := by
  unfold boundedTwoMaximizer; rfl

private lemma rpow_boundedTwoMaxDim :
    (p : ℝ) ^ boundedTwoMaxDim p =
      ((p : ℝ) - 1 + Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ) - 3)) / 2 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp.out.two_le
  have hlog : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  have hY : 0 < ((p : ℝ) - 1 + Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ) - 3)) / 2 := by
    have := Real.sqrt_nonneg ((p : ℝ) ^ 2 + 2 * (p : ℝ) - 3); linarith
  rw [boundedTwoMaxDim_def, Real.rpow_def_of_pos hp0, mul_div_cancel₀ _ hlog.ne', Real.exp_log hY]

/-- Bowen zero-pressure equation $P_2(-\tilde{s}\log\psi) = 0$ at `boundedTwoMaxDim p`. -/
theorem boundedGeomPressure_two_boundedTwoMaxDim :
    boundedGeomPressure p 2 (boundedTwoMaxDim p) = 0 := by
  have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp.out.two_le
  rw [boundedGeomPressure_two_eq, rpow_boundedTwoMaxDim p]
  set D := (p : ℝ) ^ 2 + 2 * (p : ℝ) - 3
  have hD_pos : 0 < D := by dsimp only [D]; nlinarith
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
  set Y := ((p : ℝ) - 1 + Real.sqrt D) / 2
  have hY_pos : 0 < Y := by have := Real.sqrt_nonneg D; dsimp only [Y]; linarith
  have hquad : Y ^ 2 = ((p : ℝ) - 1) * (Y + 1) := by dsimp only [Y, D] at hsq ⊢; nlinarith
  rw [← Real.log_mul (by linarith : (p : ℝ) - 1 ≠ 0)
    (div_pos (by linarith) (sq_pos_of_pos hY_pos)).ne']
  have hone : ((p : ℝ) - 1) * ((Y + 1) / Y ^ 2) = 1 := by
    rw [← mul_div_assoc, ← hquad, div_self (sq_pos_of_pos hY_pos).ne']
  rw [hone, Real.log_one]

private lemma boundedTwoMaximizer_mem_Ioo :
    boundedTwoMaximizer p ∈ Set.Ioo (Real.log p) (2 * Real.log p) := by
  have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp.out.two_le
  have hlog : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  set D := (p : ℝ) ^ 2 + 2 * (p : ℝ) - 3
  have hsd : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
  have hden : 2 < (p : ℝ) + 1 + Real.sqrt D := by linarith
  have hq0 : 0 < 2 / ((p : ℝ) + 1 + Real.sqrt D) := by positivity
  have hq1 : 2 / ((p : ℝ) + 1 + Real.sqrt D) < 1 := (div_lt_one (by linarith)).mpr hden
  rw [boundedTwoMaximizer_def]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma boundedLegendreTemp_two_maximizer :
    boundedLegendreTemp p 2 (boundedTwoMaximizer p) = boundedTwoMaxDim p := by
  have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp.out.two_le
  have hα_oo : boundedTwoMaximizer p ∈ Set.Ioo (Real.log p) (((2 : ℕ) : ℝ) * Real.log p) := by
    simpa using boundedTwoMaximizer_mem_Ioo p
  symm
  refine (neg_deriv_boundedGeomPressure_eq_iff p (by omega) hα_oo).mp ?_
  rw [neg_deriv_boundedGeomPressure_two, rpow_boundedTwoMaxDim p, boundedTwoMaximizer_def]
  set s := Real.sqrt ((p : ℝ) ^ 2 + 2 * (p : ℝ) - 3)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hden : (p : ℝ) + 1 + s ≠ 0 := by linarith
  have hq : (((p : ℝ) - 1 + s) / 2 + 2) / (((p : ℝ) - 1 + s) / 2 + 1) =
      1 + 2 / ((p : ℝ) + 1 + s) := by
    rw [div_eq_iff (by linarith)]
    field_simp [hden]
    ring
  rw [hq]

/-- Global upper bound $L_{p,2}(\alpha) \le \dim_{\mathrm{H}}(p\mathbb{Z}_{p,2})$ for all
$\alpha \in \mathbb{R}$. -/
theorem boundedLyapunovSpectrum_two_le_max (α : ℝ) :
    boundedLyapunovSpectrum p 2 α ≤ boundedTwoMaxDim p := by
  have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp.out.two_le
  have hlog : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  set D := (p : ℝ) ^ 2 + 2 * (p : ℝ) - 3
  have hD5 : 5 ≤ D := by dsimp only [D]; nlinarith
  have hsd2 : 2 < Real.sqrt D := by
    have := Real.sq_sqrt (by linarith : 0 ≤ D); have := Real.sqrt_nonneg D; nlinarith
  have hs_pos : 0 < boundedTwoMaxDim p := by
    rw [boundedTwoMaxDim_def]; exact div_pos (Real.log_pos (by linarith)) hlog
  by_cases hα : α ∈ Set.Icc (Real.log p) (((2 : ℕ) : ℝ) * Real.log p)
  · have hα_pos : 0 < α := hlog.trans_le hα.1
    have hle := boundedLyapunovSpectrum_le p (by omega) hα (boundedTwoMaxDim p)
    rwa [boundedGeomPressure_two_boundedTwoMaxDim p, zero_add,
      mul_div_cancel_right₀ _ hα_pos.ne'] at hle
  · rw [boundedLyapunovSpectrum_eq_zero_of_notMem_Icc p hα]; exact hs_pos.le

/-- Attainment of the global maximum $L_{p,2}(\alpha_{\max}) = \dim_{\mathrm{H}}(p\mathbb{Z}_{p,2})$
at `boundedTwoMaximizer p`. -/
theorem boundedLyapunovSpectrum_two_at_maximizer :
    boundedLyapunovSpectrum p 2 (boundedTwoMaximizer p) = boundedTwoMaxDim p := by
  have hα_oo : boundedTwoMaximizer p ∈ Set.Ioo (Real.log p) (((2 : ℕ) : ℝ) * Real.log p) := by
    simpa using boundedTwoMaximizer_mem_Ioo p
  rw [boundedLyapunovSpectrum_eq_legendre p (by omega) hα_oo,
    boundedLegendreTemp_two_maximizer p, boundedGeomPressure_two_boundedTwoMaxDim p,
    zero_div, zero_add]

/-- Characterization of the unique global maximizer of `boundedLyapunovSpectrum p 2` across all
$\alpha \in \mathbb{R}$. -/
theorem boundedLyapunovSpectrum_two_eq_max_iff {α : ℝ} :
    boundedLyapunovSpectrum p 2 α = boundedTwoMaxDim p ↔ α = boundedTwoMaximizer p := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ boundedLyapunovSpectrum_two_at_maximizer p⟩
  have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp.out.two_le
  have hlog : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  set D := (p : ℝ) ^ 2 + 2 * (p : ℝ) - 3
  have hD_pos : 0 < D := by dsimp only [D]; nlinarith
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
  have hsd0 : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
  have hgt_sub : (p : ℝ) - 1 < ((p : ℝ) - 1 + Real.sqrt D) / 2 := by
    have : (p : ℝ) - 1 < Real.sqrt D := by dsimp only [D] at hsq; nlinarith
    linarith
  have hlt_max : Real.log ((p : ℝ) - 1) / Real.log p < boundedTwoMaxDim p := by
    rw [boundedTwoMaxDim_def]
    exact div_lt_div_of_pos_right (Real.log_lt_log (by linarith) hgt_sub) hlog
  have hs_pos : 0 < boundedTwoMaxDim p := (div_nonneg (log_sub_one_nonneg p) hlog.le).trans_lt
    hlt_max
  have hα_cc : α ∈ Set.Icc (Real.log p) (((2 : ℕ) : ℝ) * Real.log p) := by
    by_contra hnot; rw [boundedLyapunovSpectrum_eq_zero_of_notMem_Icc p hnot] at heq; linarith
  rcases eq_or_lt_of_le hα_cc.1 with rfl | hgt
  · rw [boundedLyapunovSpectrum_two_log p] at heq; linarith
  · rcases eq_or_lt_of_le hα_cc.2 with rfl | hlt
    · rw [Nat.cast_ofNat, boundedLyapunovSpectrum_two_two_mul_log p] at heq
      have hle_half : Real.log ((p : ℝ) - 1) / (2 * Real.log p) ≤
          Real.log ((p : ℝ) - 1) / Real.log p := by
        have := log_sub_one_nonneg p; rw [div_le_div_iff₀ (by positivity) hlog]; nlinarith
      linarith
    · have hα_oo : α ∈ Set.Ioo (Real.log p) (((2 : ℕ) : ℝ) * Real.log p) := ⟨hgt, hlt⟩
      have hα_pos : 0 < α := hlog.trans hgt
      have ht_eq : boundedLegendreTemp p 2 α = boundedTwoMaxDim p := by
        by_contra hne
        have hstrict := boundedGeomPressure_add_mul_gt_of_ne_legendreTemp p (by omega) hα_oo
          (Ne.symm hne)
        rw [boundedGeomPressure_two_boundedTwoMaxDim p, zero_add] at hstrict
        have hdiv := (div_lt_iff₀ hα_pos).mpr hstrict
        rw [add_div, mul_div_cancel_right₀ _ hα_pos.ne',
          ← boundedLyapunovSpectrum_eq_legendre p (by omega) hα_oo] at hdiv
        linarith
      have h1 := (boundedLegendreTemp_spec p (by omega) hα_oo).1
      have h2 := (boundedLegendreTemp_spec p (by omega)
        (show boundedTwoMaximizer p ∈ Set.Ioo (Real.log p) (((2 : ℕ) : ℝ) * Real.log p) by
          simpa using boundedTwoMaximizer_mem_Ioo p)).1
      rw [boundedLegendreTemp_two_maximizer p] at h2
      rw [ht_eq] at h1; linarith

end ExplicitTwoSpectrum

/-! ### 4. Endpoint Infimum Non-Attainment and Maximizer Counterexample -/

section CounterexamplesAndSharpness
variable (p : ℕ) [hp : Fact p.Prime]

/-- For $2 \le n$, no finite $t \in \mathbb{R}$ attains the Legendre infimum at the left endpoint
$\alpha = \log p$. -/
theorem not_exists_boundedGeomPressure_attains_at_log {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ t : ℝ,
      (boundedGeomPressure p n t + t * Real.log p) / Real.log p =
        boundedLyapunovSpectrum p n (Real.log p) := by
  rintro ⟨t, ht⟩
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hlog : 0 < Real.log p := Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt)
  rw [boundedLyapunovSpectrum_log p (by omega), div_eq_div_iff hlog.ne' hlog.ne'] at ht
  have hsum_eq : boundedGeomPressure p n t + t * Real.log p = Real.log ((p : ℝ) - 1) :=
    mul_right_cancel₀ hlog.ne' ht
  rw [boundedGeomPressure_eq_log_sum p (by omega) t] at hsum_eq
  have hsub : {1, 2} ⊆ Finset.Icc 1 n := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hk2
    · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    · rw [Finset.mem_singleton.mp hk2]; exact Finset.mem_Icc.mpr ⟨by omega, hn⟩
  have hgt : (p : ℝ) ^ (-t * ((1 : ℕ) : ℝ)) <
      ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ)) := by
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun k : ℕ ↦ (p : ℝ) ^ (-t * (k : ℝ)))
      (fun _ _ _ ↦ (Real.rpow_pos_of_pos hp0 _).le)
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at this
    linarith [Real.rpow_pos_of_pos hp0 (-t * ((2 : ℕ) : ℝ))]
  have hlog_lt := Real.log_lt_log (Real.rpow_pos_of_pos hp0 _) hgt
  rw [Nat.cast_one, mul_one, Real.log_rpow hp0] at hlog_lt
  linarith

/-- For $2 \le n$, no finite $t \in \mathbb{R}$ attains the Legendre infimum at the right endpoint
$\alpha = n\log p$. -/
theorem not_exists_boundedGeomPressure_attains_at_mul_log {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ t : ℝ,
      (boundedGeomPressure p n t + t * ((n : ℝ) * Real.log p)) / ((n : ℝ) * Real.log p) =
        boundedLyapunovSpectrum p n ((n : ℝ) * Real.log p) := by
  rintro ⟨t, ht⟩
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hnlog : 0 < (n : ℝ) * Real.log p :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (Nat.one_lt_cast.mpr hp.out.one_lt))
  rw [boundedLyapunovSpectrum_mul_log p (by omega), div_eq_div_iff hnlog.ne' hnlog.ne'] at ht
  have hsum_eq : boundedGeomPressure p n t + t * ((n : ℝ) * Real.log p) =
      Real.log ((p : ℝ) - 1) := mul_right_cancel₀ hnlog.ne' ht
  rw [boundedGeomPressure_eq_log_sum p (by omega) t] at hsum_eq
  have hsub : {1, n} ⊆ Finset.Icc 1 n := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hkn
    · exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    · rw [Finset.mem_singleton.mp hkn]; exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hgt : (p : ℝ) ^ (-t * (n : ℝ)) <
      ∑ k ∈ Finset.Icc 1 n, (p : ℝ) ^ (-t * (k : ℝ)) := by
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun k : ℕ ↦ (p : ℝ) ^ (-t * (k : ℝ)))
      (fun _ _ _ ↦ (Real.rpow_pos_of_pos hp0 _).le)
    rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ n)] at this
    linarith [Real.rpow_pos_of_pos hp0 (-t * ((1 : ℕ) : ℝ))]
  have hlog_lt := Real.log_lt_log (Real.rpow_pos_of_pos hp0 _) hgt
  rw [Real.log_rpow hp0] at hlog_lt
  linarith

/-- Literal displayed expression for the $n = 2$ maximizer before algebraic simplification. -/
noncomputable def paperTwoMaximizerExpr (q : ℕ) : ℝ :=
  let D := (q : ℝ) ^ 2 + 2 * (q : ℝ) - 3
  Real.log q * (((q : ℝ) - 1 + Real.sqrt D) / ((q : ℝ) - 3 + Real.sqrt D) -
    2 / (D + ((q : ℝ) - 1) * Real.sqrt D))

lemma paperTwoMaximizerExpr_def (q : ℕ) :
    paperTwoMaximizerExpr q =
      (let D := (q : ℝ) ^ 2 + 2 * (q : ℝ) - 3
       Real.log q * (((q : ℝ) - 1 + Real.sqrt D) / ((q : ℝ) - 3 + Real.sqrt D) -
         2 / (D + ((q : ℝ) - 1) * Real.sqrt D))) := by
  unfold paperTwoMaximizerExpr; rfl

/-- At $p = 2$, `paperTwoMaximizerExpr 2` strictly exceeds the right endpoint $2\log 2$. -/
theorem two_mul_log_two_lt_paperTwoMaximizerExpr :
    2 * Real.log 2 < paperTwoMaximizerExpr 2 := by
  rw [paperTwoMaximizerExpr_def, Nat.cast_ofNat]
  have hd_eq : (2 : ℝ) ^ 2 + 2 * 2 - 3 = 5 := by norm_num
  dsimp only
  rw [hd_eq]
  set s := Real.sqrt 5
  have hs0 : 0 ≤ s := Real.sqrt_nonneg 5
  have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgt2 : 2 < s := by nlinarith
  have hlt3 : s < 3 := by nlinarith
  have hd1 : 0 < (2 : ℝ) - 3 + s := by linarith
  have hd2 : 0 < 5 + ((2 : ℝ) - 1) * s := by linarith
  have hfrac : 2 < ((2 : ℝ) - 1 + s) / ((2 : ℝ) - 3 + s) - 2 / (5 + ((2 : ℝ) - 1) * s) := by
    rw [lt_sub_iff_add_lt, add_div' _ _ _ hd2.ne', div_lt_div_iff₀ hd2 hd1]
    nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-- At $p = 2$, `paperTwoMaximizerExpr 2` differs from the unique maximizer
`boundedTwoMaximizer 2`. -/
theorem paperTwoMaximizerExpr_two_ne_boundedTwoMaximizer :
    paperTwoMaximizerExpr 2 ≠ boundedTwoMaximizer 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlt : boundedTwoMaximizer 2 < 2 * Real.log 2 := by
    simpa using (boundedTwoMaximizer_mem_Ioo 2).2
  exact (hlt.trans two_mul_log_two_lt_paperTwoMaximizerExpr).ne'

/-- At $p = 2$, `boundedLyapunovSpectrum 2 2` vanishes at `paperTwoMaximizerExpr 2`. -/
theorem boundedLyapunovSpectrum_two_paperTwoMaximizerExpr_eq_zero :
    boundedLyapunovSpectrum 2 2 (paperTwoMaximizerExpr 2) = 0 := by
  refine boundedLyapunovSpectrum_eq_zero_of_notMem_Icc 2 fun hmem ↦ ?_
  have hhi : paperTwoMaximizerExpr 2 ≤ 2 * Real.log 2 := by simpa using hmem.2
  linarith [two_mul_log_two_lt_paperTwoMaximizerExpr]

end CounterexamplesAndSharpness

end Papers.arxiv_2601_05915

