module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Thomas Cass, Samuel Crew,
   "Topological Recursion and Quantum Path Signatures", arXiv:2608.02861 (v1),
   https://arxiv.org/abs/2608.02861. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02861.GenusSeries
public import Papers.arxiv_2608_02861.UnitaryDevelopment

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite-$N$ Wilson Lines, Exact $1/N$ Genus Expansion, and Large-$N$ Limits

This module connects the unitary GUE path development (`UnitaryDevelopment`) with the ribbon-graph
genus moment series (`GUEGenusMoments`, `TwoTraceGenus`, `GenusSeries`) under standard Lean
axioms, formalizing Sections 2.2 (`\label{eq:wilson}`), 5.1 (`\label{thm:genus-g}`,
`\label{eq:genus-g}`, `\label{eq:1overN-path-dev}`), 5.2.1 (`\label{eq:W2-def}`), and Appendix A
(`\label{eq:W02-signature-expansion}`) of `arXiv:2608.02861v1`:

- Finite-$N$ Wilson line `finiteNWilsonLine` and connected two-point observable `finiteNTwoPoint`,
  together with measurability and integrability of `ω ↦ (pathDev (gueTuple d N ω) γ.1 s t).trace`
  and its pairwise products.
- Term-by-term expectation of the unitary signature expansion
  (`hasSum_finiteNWilsonLine_signature`, `hasSum_finiteNTwoPoint_signature`), justified via $L^2$
  bounds from the two-trace GUE Wick expansion and factorial decay of the path signature.
- Uniform-in-$N$ bounds on finite-$N$ one-trace and connected two-trace moments
  (`norm_gueMomentFinN_le`, `norm_sum_pathSig_gueMomentFinN_le`, `norm_gueConnMomentFinN_le`).
- Large-$N$ convergence of the finite-$N$ Wilson line to the planar Wilson line
  (`tendsto_finiteNWilsonLine`, `\label{eq:wilson}`).
- Convergent $1/N^2$ genus expansion `finiteNWilsonLine_eq_tsum_genus`
  (`\label{eq:1overN-path-dev}`) and $O(N^{-2(G+1)})$ asymptotic remainder bound
  (`exists_norm_finiteNWilsonLine_sub_range_le`).
- Explicit $2n$-simplex integral representation of `genusWilsonLine`
  (`hasSum_genusWilsonLine_simplex`, `\label{thm:genus-g}`, `\label{eq:genus-g}`).
- Large-$N$ convergence of the finite-$N$ connected two-point observable to `planarTwoPoint`
  (`tendsto_finiteNTwoPoint`, `\label{eq:W2-def}`, `\label{eq:W02-signature-expansion}`).

## Main declarations

- `Papers.«arxiv-2608.02861».finiteNWilsonLine`, `Papers.«arxiv-2608.02861».finiteNWilsonLine_def`
- `Papers.«arxiv-2608.02861».finiteNTwoPoint`, `Papers.«arxiv-2608.02861».finiteNTwoPoint_def`
- `Papers.«arxiv-2608.02861».measurable_pathDev_trace`,
  `Papers.«arxiv-2608.02861».integrable_pathDev_trace`,
  `Papers.«arxiv-2608.02861».integrable_pathDev_trace_mul`
- `Papers.«arxiv-2608.02861».hasSum_finiteNWilsonLine_signature`,
  `Papers.«arxiv-2608.02861».hasSum_finiteNTwoPoint_signature`
- `Papers.«arxiv-2608.02861».norm_gueMomentFinN_le`,
  `Papers.«arxiv-2608.02861».norm_sum_pathSig_gueMomentFinN_le`,
  `Papers.«arxiv-2608.02861».norm_gueConnMomentFinN_le`
- `Papers.«arxiv-2608.02861».tendsto_finiteNWilsonLine`,
  `Papers.«arxiv-2608.02861».finiteNWilsonLine_eq_tsum_genus`,
  `Papers.«arxiv-2608.02861».exists_norm_finiteNWilsonLine_sub_range_le`,
  `Papers.«arxiv-2608.02861».hasSum_genusWilsonLine_simplex`,
  `Papers.«arxiv-2608.02861».tendsto_finiteNTwoPoint`

## Formalization notes

None.
-/

public section

open Complex Equiv Equiv.Perm Filter Finset Function MeasureTheory Matrix ProbabilityTheory
open TauCeti Topology
open scoped BigOperators Matrix Nat NNReal

namespace Papers.arxiv_2608_02861

noncomputable section

/-! ### 1. Finite-$N$ Observables, Measurability, and Integrability -/

section FiniteNObservables

/-- Finite-$N$ normalized Wilson line $\frac{1}{N} \langle \mathrm{tr}\, U(\gamma; s, t) \rangle$
under the independent $d$-tuple GUE measure (`\label{eq:wilson}`,
`\label{eq:1overN-path-dev}`). -/
def finiteNWilsonLine (d N : ℕ) (γ : SmoothPath d) (s t : ℝ) : ℂ :=
  (1 / (N : ℂ)) * ∫ ω, (pathDev (gueTuple d N ω) γ.1 s t).trace ∂gueTupleMeasure d N

theorem finiteNWilsonLine_def (d N : ℕ) (γ : SmoothPath d) (s t : ℝ) :
    finiteNWilsonLine d N γ s t =
      (1 / (N : ℂ)) * ∫ ω, (pathDev (gueTuple d N ω) γ.1 s t).trace ∂gueTupleMeasure d N := by
  unfold finiteNWilsonLine; rfl

@[simp]
theorem finiteNWilsonLine_self (d N : ℕ) [NeZero N] (γ : SmoothPath d) (s : ℝ) :
    finiteNWilsonLine d N γ s s = 1 := by
  rw [finiteNWilsonLine_def]
  simp

/-- Finite-$N$ scaled connected two-point observable
$N^2 \bigl(\langle \frac{1}{N}\mathrm{tr}\,U_{a,b}\,\frac{1}{N}\mathrm{tr}\,U_{c,e} \rangle -
\langle \frac{1}{N}\mathrm{tr}\,U_{a,b} \rangle \langle \frac{1}{N}\mathrm{tr}\,U_{c,e} \rangle
\bigr)$ (`\label{eq:W2-def}`). -/
def finiteNTwoPoint (d N : ℕ) (γ : SmoothPath d) (a b c e : ℝ) : ℂ :=
  (N : ℂ) ^ 2 *
    ((∫ ω, ((1 / (N : ℂ)) * (pathDev (gueTuple d N ω) γ.1 a b).trace) *
        ((1 / (N : ℂ)) * (pathDev (gueTuple d N ω) γ.1 c e).trace) ∂gueTupleMeasure d N) -
      finiteNWilsonLine d N γ a b * finiteNWilsonLine d N γ c e)

theorem finiteNTwoPoint_def (d N : ℕ) (γ : SmoothPath d) (a b c e : ℝ) :
    finiteNTwoPoint d N γ a b c e =
      (N : ℂ) ^ 2 *
        ((∫ ω, ((1 / (N : ℂ)) * (pathDev (gueTuple d N ω) γ.1 a b).trace) *
            ((1 / (N : ℂ)) * (pathDev (gueTuple d N ω) γ.1 c e).trace) ∂gueTupleMeasure d N) -
          finiteNWilsonLine d N γ a b * finiteNWilsonLine d N γ c e) := by
  unfold finiteNTwoPoint; rfl

/-- For $N \ge 1$, the $N^2$ prefactor cancels the $1/N$ normalizations in `finiteNTwoPoint`. -/
theorem finiteNTwoPoint_eq_sub {d N : ℕ} [NeZero N] (γ : SmoothPath d) (a b c e : ℝ) :
    finiteNTwoPoint d N γ a b c e =
      (∫ ω, (pathDev (gueTuple d N ω) γ.1 a b).trace * (pathDev (gueTuple d N ω) γ.1 c e).trace
        ∂gueTupleMeasure d N) -
      (∫ ω, (pathDev (gueTuple d N ω) γ.1 a b).trace ∂gueTupleMeasure d N) *
        (∫ ω, (pathDev (gueTuple d N ω) γ.1 c e).trace ∂gueTupleMeasure d N) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [finiteNTwoPoint_def, finiteNWilsonLine_def, finiteNWilsonLine_def]
  have hpull : (∫ ω, ((1 / (N : ℂ)) * (pathDev (gueTuple d N ω) γ.1 a b).trace) *
        ((1 / (N : ℂ)) * (pathDev (gueTuple d N ω) γ.1 c e).trace) ∂gueTupleMeasure d N) =
      (1 / (N : ℂ)) ^ 2 * ∫ ω, (pathDev (gueTuple d N ω) γ.1 a b).trace *
        (pathDev (gueTuple d N ω) γ.1 c e).trace ∂gueTupleMeasure d N := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    ring
  rw [hpull]
  field_simp [hN]

private lemma continuous_gueTuple_entry (d N : ℕ) (μ : Fin d) (i j : Fin N) :
    Continuous (fun ω : Fin d → Fin N × Fin N → ℝ ↦ gueTuple d N ω μ i j) := by
  have heq : (fun ω : Fin d → Fin N × Fin N → ℝ ↦ gueTuple d N ω μ i j) =
      fun ω ↦ (((Real.sqrt N)⁻¹ : ℝ) : ℂ) *
        if i = j then (ω μ (i, i) : ℂ)
        else if i < j then
          (((ω μ (i, j) : ℂ) + Complex.I * (ω μ (j, i) : ℂ)) / ((Real.sqrt 2 : ℝ) : ℂ))
        else
          (((ω μ (j, i) : ℂ) - Complex.I * (ω μ (i, j) : ℂ)) / ((Real.sqrt 2 : ℝ) : ℂ)) := by
    ext ω
    rw [gueTuple_def, ProbabilityTheory.gaussianEnsemble_two_eq_smul_gueMat, Matrix.smul_apply,
      smul_eq_mul, ProbabilityTheory.gueMat_apply]
    split_ifs <;> simp only [div_eq_mul_inv] <;> push_cast <;> ring
  rw [heq]
  have hcoord : ∀ p : Fin N × Fin N,
      Continuous (fun ω : Fin d → Fin N × Fin N → ℝ ↦ (ω μ p : ℂ)) :=
    fun p ↦ Complex.continuous_ofReal.comp ((continuous_apply p).comp (continuous_apply μ))
  refine continuous_const.mul ?_
  split_ifs
  · exact hcoord (i, i)
  · exact ((hcoord (i, j)).add (continuous_const.mul (hcoord (j, i)))).div_const _
  · exact ((hcoord (j, i)).sub (continuous_const.mul (hcoord (i, j)))).div_const _

private lemma continuous_matWord_entry (d N : ℕ) (I : List (Fin d)) (i j : Fin N) :
    Continuous (fun ω : Fin d → Fin N × Fin N → ℝ ↦ matWord (gueTuple d N ω) I i j) := by
  induction I generalizing i with
  | nil =>
    simpa [matWord_nil] using
      (continuous_const : Continuous fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℂ) i j)
  | cons μ I' ih =>
    have hfun : (fun ω ↦ matWord (gueTuple d N ω) (μ :: I') i j) =
        fun ω ↦ ∑ k : Fin N, gueTuple d N ω μ i k * matWord (gueTuple d N ω) I' k j := by
      ext ω; simp [matWord_cons, Matrix.mul_apply]
    rw [hfun]
    exact continuous_finsetSum Finset.univ fun k _ ↦
      (continuous_gueTuple_entry d N μ i k).mul (ih k)

private lemma continuous_matWord_trace (d N : ℕ) (I : List (Fin d)) :
    Continuous (fun ω : Fin d → Fin N × Fin N → ℝ ↦ (matWord (gueTuple d N ω) I).trace) :=
  continuous_finsetSum Finset.univ fun i _ ↦ continuous_matWord_entry d N I i i

private lemma continuous_skewMatWord_trace (d N : ℕ) (I : List (Fin d)) :
    Continuous (fun ω : Fin d → Fin N × Fin N → ℝ ↦ (skewMatWord (gueTuple d N ω) I).trace) := by
  have hfun : (fun ω ↦ (skewMatWord (gueTuple d N ω) I).trace) =
      fun ω ↦ Complex.I ^ I.length * (matWord (gueTuple d N ω) I).trace := by
    ext ω; rw [skewMatWord_eq_smul, Matrix.trace_smul, smul_eq_mul]
  rw [hfun]
  exact continuous_const.mul (continuous_matWord_trace d N I)

private lemma integrable_matWord_trace (d N : ℕ) (I : List (Fin d)) :
    Integrable (fun ω ↦ (matWord (gueTuple d N ω) I).trace) (gueTupleMeasure d N) := by
  rcases eq_or_ne I.length 0 with h0 | hne
  · obtain rfl : I = [] := List.eq_nil_of_length_eq_zero h0
    simp
  · have hpos : 0 < I.length := Nat.pos_of_ne_zero hne
    refine (integrable_finsetSum Finset.univ fun α : Fin I.length → Fin N => fun _ ↦
        gue_integrable_prod_entries Finset.univ I.get α (fun k ↦ α (finRotate I.length k))).congr
      (Filter.Eventually.of_forall fun ω ↦ (trace_matWord_eq_sum_finRotate _ hpos).symm)

private lemma integrable_skewMatWord_trace (d N : ℕ) (I : List (Fin d)) :
    Integrable (fun ω ↦ (skewMatWord (gueTuple d N ω) I).trace) (gueTupleMeasure d N) :=
  ((integrable_matWord_trace d N I).const_mul (Complex.I ^ I.length)).congr
    (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [skewMatWord_eq_smul, Matrix.trace_smul, smul_eq_mul])

private lemma integrable_matWord_trace_mul (d N : ℕ) (I J : List (Fin d)) :
    Integrable (fun ω ↦ (matWord (gueTuple d N ω) I).trace * (matWord (gueTuple d N ω) J).trace)
      (gueTupleMeasure d N) := by
  rcases eq_or_ne I.length 0 with hI0 | hI
  · obtain rfl : I = [] := List.eq_nil_of_length_eq_zero hI0
    simpa using (integrable_matWord_trace d N J).const_mul (N : ℂ)
  · rcases eq_or_ne J.length 0 with hJ0 | hJ
    · obtain rfl : J = [] := List.eq_nil_of_length_eq_zero hJ0
      simpa using (integrable_matWord_trace d N I).mul_const (N : ℂ)
    · have hIp : 0 < I.length := Nat.pos_of_ne_zero hI
      have hJp : 0 < J.length := Nat.pos_of_ne_zero hJ
      refine (integrable_finsetSum Finset.univ
        fun α : Fin I.length ⊕ Fin J.length → Fin N => fun _ ↦
          gue_integrable_prod_entries Finset.univ (Sum.elim I.get J.get) α
            (fun v ↦ α (bipartiteCycle I.length J.length v))).congr
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      symm
      rw [trace_matWord_eq_sum_finRotate (gueTuple d N ω) hIp,
        trace_matWord_eq_sum_finRotate (gueTuple d N ω) hJp, Finset.sum_mul_sum,
        (Fintype.sum_prod_type (fun p : (Fin I.length → Fin N) × (Fin J.length → Fin N) ↦
          (∏ k : Fin I.length, gueTuple d N ω (I.get k) (p.1 k) (p.1 (finRotate I.length k))) *
            ∏ k : Fin J.length,
              gueTuple d N ω (J.get k) (p.2 k) (p.2 (finRotate J.length k)))).symm,
        ← (Equiv.sumArrowEquivProdArrow (Fin I.length) (Fin J.length) (Fin N)).sum_comp]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Fintype.prod_sum_type]
      rfl

private lemma integrable_skewMatWord_trace_mul (d N : ℕ) (I J : List (Fin d)) :
    Integrable (fun ω ↦ (skewMatWord (gueTuple d N ω) I).trace *
      (skewMatWord (gueTuple d N ω) J).trace) (gueTupleMeasure d N) :=
  ((integrable_matWord_trace_mul d N I J).const_mul (Complex.I ^ (I.length + J.length))).congr
    (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only
      rw [skewMatWord_eq_smul, skewMatWord_eq_smul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, pow_add]
      ring)

/-- Measurability of $\omega \mapsto \mathrm{tr}\, U(\gamma; s, t)$ for the GUE path development
along any smooth path $\gamma$. -/
theorem measurable_pathDev_trace (d N : ℕ) (γ : SmoothPath d) (s t : ℝ) :
    Measurable (fun ω ↦ (pathDev (gueTuple d N ω) γ.1 s t).trace) := by
  let S : ℕ → (Fin d → Fin N × Fin N → ℝ) → ℂ := fun n ω ↦
    ∑ k ∈ Finset.range n, ∑ f : Fin k → Fin d,
      (pathSig γ.1 s t (List.ofFn f) : ℂ) * (skewMatWord (gueTuple d N ω) (List.ofFn f)).trace
  have hS_meas : ∀ n, Measurable (S n) := fun n ↦
    (continuous_finsetSum (Finset.range n) fun k _ ↦
      continuous_finsetSum Finset.univ fun f _ ↦
        continuous_const.mul (continuous_skewMatWord_trace d N (List.ofFn f))).measurable
  have htend : ∀ ω,
      Tendsto (fun n ↦ S n ω) atTop (𝓝 ((pathDev (gueTuple d N ω) γ.1 s t).trace)) :=
    fun ω ↦ by
      have h :=
        (hasSum_pathDev_trace_signature (gueTuple d N ω) γ.contDiff_one s t).tendsto_sum_nat
      simpa only [S, skewMatWord_def] using h
  exact measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr htend)

/-- Integrability of $\omega \mapsto \mathrm{tr}\, U(\gamma; s, t)$
under `gueTupleMeasure d N`. -/
theorem integrable_pathDev_trace (d N : ℕ) (γ : SmoothPath d) (s t : ℝ) :
    Integrable (fun ω ↦ (pathDev (gueTuple d N ω) γ.1 s t).trace) (gueTupleMeasure d N) :=
  Integrable.of_bound (measurable_pathDev_trace d N γ s t).aestronglyMeasurable (N : ℝ)
    (Filter.Eventually.of_forall fun ω ↦
      norm_pathDev_trace_le γ.contDiff_one (isHermitian_gueTuple d N ω) s t)

/-- Integrability of the two-point trace product
$\omega \mapsto \mathrm{tr}\, U(\gamma; a, b) \, \mathrm{tr}\, U(\gamma; c, e)$ under
`gueTupleMeasure d N`. -/
theorem integrable_pathDev_trace_mul (d N : ℕ) (γ : SmoothPath d) (a b c e : ℝ) :
    Integrable (fun ω ↦ (pathDev (gueTuple d N ω) γ.1 a b).trace *
      (pathDev (gueTuple d N ω) γ.1 c e).trace) (gueTupleMeasure d N) := by
  refine Integrable.of_bound
    ((measurable_pathDev_trace d N γ a b).mul
      (measurable_pathDev_trace d N γ c e)).aestronglyMeasurable
    ((N : ℝ) * (N : ℝ)) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul
    (norm_pathDev_trace_le γ.contDiff_one (isHermitian_gueTuple d N ω) a b)
    (norm_pathDev_trace_le γ.contDiff_one (isHermitian_gueTuple d N ω) c e)
    (norm_nonneg _) (by positivity)

end FiniteNObservables

/-! ### 2. Uniform-in-$N$ Moment Bounds and $L^2$ Trace Bounds -/

section UniformBounds

private lemma factorial_mul_factorial_le_factorial_add (a b : ℕ) :
    a.factorial * b.factorial ≤ (a + b).factorial := by
  have hpos : 1 ≤ (a + b).choose b := Nat.choose_pos (Nat.le_add_left b a)
  have hmul := Nat.add_choose_mul_factorial_mul_factorial a b
  calc a.factorial * b.factorial
      = 1 * a.factorial * b.factorial := by ring
    _ ≤ (a + b).choose b * a.factorial * b.factorial :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpos)
    _ = (a + b).factorial := hmul

private lemma factorial_half_sq_le (n : ℕ) :
    (n / 2).factorial * (n / 2).factorial ≤ n.factorial :=
  (factorial_mul_factorial_le_factorial_add (n / 2) (n / 2)).trans
    (Nat.factorial_le (by omega))

private lemma factorial_half_le_sqrt_factorial (n : ℕ) :
    ((n / 2).factorial : ℝ) ≤ Real.sqrt (n.factorial : ℝ) := by
  have hsq : ((n / 2).factorial : ℝ) ^ 2 ≤ (n.factorial : ℝ) := by
    rw [sq]; exact_mod_cast factorial_half_sq_le n
  exact (Real.le_sqrt_of_sq_le hsq)

private lemma summable_pow_div_factorial_half (R : ℝ) :
    Summable (fun n : ℕ ↦ R ^ n / ((n / 2).factorial : ℝ)) := by
  refine Summable.even_add_odd ?_ ?_
  · have h := Real.summable_pow_div_factorial (R ^ 2)
    refine h.congr fun m ↦ ?_
    rw [Nat.mul_div_right m (by omega : 0 < 2), pow_mul]
  · have h := (Real.summable_pow_div_factorial (R ^ 2)).mul_left R
    refine h.congr fun m ↦ ?_
    rw [show (2 * m + 1) / 2 = m by omega, pow_add, pow_one, pow_mul]; ring

private lemma summable_list_pow_div_factorial_half (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun I : List (Fin d) ↦ R ^ I.length / ((I.length / 2).factorial : ℝ)) := by
  rw [← (listSigmaEquiv d).summable_iff]
  refine (summable_sigma_of_nonneg (fun _ ↦ by dsimp only [Function.comp_def]; positivity)).mpr
    ⟨fun _ ↦ Summable.of_finite, ?_⟩
  have hinner : ∀ n : ℕ, (∑' f : Fin n → Fin d,
      R ^ (List.ofFn f).length / (((List.ofFn f).length / 2).factorial : ℝ)) =
      ((d : ℝ) * R) ^ n / ((n / 2).factorial : ℝ) := fun n ↦ by
    simp_rw [List.length_ofFn, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_pow]
    ring
  simp_rw [Function.comp_def, listSigmaEquiv_apply, hinner]
  exact summable_pow_div_factorial_half ((d : ℝ) * R)

private lemma summable_list_pow_div_sqrt_factorial (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun I : List (Fin d) ↦ R ^ I.length / Real.sqrt (I.length.factorial : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun I ↦ ?_)
    (summable_list_pow_div_factorial_half d hR)
  exact div_le_div_of_nonneg_left (pow_nonneg hR _) (by positivity)
    (factorial_half_le_sqrt_factorial I.length)

/-- Uniform-in-$N$ factorial bound on normalized finite-$N$ GUE moments:
$\|M^N_I\| \le 2^{\lfloor |I|/2 \rfloor} \lfloor |I|/2 \rfloor!$ for all $N \ge 1$. -/
theorem norm_gueMomentFinN_le {d N : ℕ} (hN : 1 ≤ N) (I : List (Fin d)) :
    ‖gueMomentFinN d N I‖ ≤ (2 ^ (I.length / 2) * (I.length / 2).factorial : ℝ) := by
  have : NeZero N := ⟨by omega⟩
  rcases Nat.even_or_odd I.length with heven | hodd
  · let n := I.length / 2
    have hI : I.length = 2 * n := by obtain ⟨k, hk⟩ := heven; omega
    have hinv_le : (1 / (N : ℝ)) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) (by positivity)
    have hcalc : gueMomentFinN d N I =
        Complex.I ^ I.length * ((1 / (N : ℂ)) * gueTraceExp d N I) := by
      rw [gueMomentFinN_eq]; ring
    rw [hcalc, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
      gueTraceExp_even_eq_sum_pairGenus I hI]
    calc ‖∑ π : PerfectMatching (Fin (2 * n)),
            if IsColorMatched (fun i ↦ I.get (finCongr hI.symm i)) π then
              (1 / (N : ℂ)) ^ (2 * pairGenus π)
            else 0‖
        ≤ ∑ π : PerfectMatching (Fin (2 * n)),
            ‖if IsColorMatched (fun i ↦ I.get (finCongr hI.symm i)) π then
              (1 / (N : ℂ)) ^ (2 * pairGenus π)
            else 0‖ := norm_sum_le _ _
      _ ≤ ∑ _π : PerfectMatching (Fin (2 * n)), (1 : ℝ) := by
          refine Finset.sum_le_sum fun π _ ↦ ?_
          split_ifs
          · rw [norm_pow, norm_div, norm_one, Complex.norm_natCast]
            exact pow_le_one₀ (by positivity) hinv_le
          · simp
      _ = (Fintype.card (PerfectMatching (Fin (2 * n))) : ℝ) := by simp
      _ ≤ (2 ^ n * n.factorial : ℝ) := by exact_mod_cast card_perfectMatching_fin_two_mul_le n
  · rw [gueMomentFinN_odd_eq_zero hodd, norm_zero]
    positivity

/-- Uniform-in-$N$ bound on the degree-$2m$ homogeneous signature-moment sum:
$\bigl\|\sum_{|I|=2m} S^I_{s,t}(\gamma)\,M^N_I\bigr\| \le
\frac{(2 d^2 V^2)^m}{m!}$ for all $N \ge 1$. -/
theorem norm_sum_pathSig_gueMomentFinN_le {d N : ℕ} (hN : 1 ≤ N)
    (γ : SmoothPath d) (s t : ℝ) (m : ℕ) :
    ‖∑ f : Fin (2 * m) → Fin d,
        (pathSig γ.1 s t (List.ofFn f) : ℂ) * gueMomentFinN d N (List.ofFn f)‖ ≤
      (2 * (d : ℝ) ^ 2 * (∫ u in min s t..max s t, ‖deriv γ.1 u‖) ^ 2) ^ m /
        (m.factorial : ℝ) := by
  let V : ℝ := ∫ u in min s t..max s t, ‖deriv γ.1 u‖
  have hV : 0 ≤ V := intervalIntegral.integral_nonneg min_le_max fun _ _ ↦ norm_nonneg _
  have hfac : ((m.factorial : ℝ) / ((2 * m).factorial : ℝ)) ≤ 1 / (m.factorial : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (factorial_mul_factorial_le_factorial_add m m).trans_eq (by rw [two_mul])
  calc ‖∑ f : Fin (2 * m) → Fin d,
          (pathSig γ.1 s t (List.ofFn f) : ℂ) * gueMomentFinN d N (List.ofFn f)‖
      ≤ ∑ f : Fin (2 * m) → Fin d,
          ‖(pathSig γ.1 s t (List.ofFn f) : ℂ) * gueMomentFinN d N (List.ofFn f)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _f : Fin (2 * m) → Fin d, (2 * V ^ 2) ^ m / (m.factorial : ℝ) := by
        refine Finset.sum_le_sum fun f _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hsig : |pathSig γ.1 s t (List.ofFn f)| ≤ V ^ (2 * m) / ((2 * m).factorial : ℝ) := by
          simpa [List.length_ofFn] using
            abs_pathSig_le_factorial_any γ.contDiff_one s t (List.ofFn f)
        have hmom : ‖gueMomentFinN d N (List.ofFn f)‖ ≤ (2 ^ m * m.factorial : ℝ) := by
          have hdiv : (List.ofFn f).length / 2 = m := by
            rw [List.length_ofFn, Nat.mul_div_right m (by omega : 0 < 2)]
          simpa [hdiv] using norm_gueMomentFinN_le hN (List.ofFn f)
        calc |pathSig γ.1 s t (List.ofFn f)| * ‖gueMomentFinN d N (List.ofFn f)‖
            ≤ (V ^ (2 * m) / ((2 * m).factorial : ℝ)) * (2 ^ m * m.factorial : ℝ) :=
              mul_le_mul hsig hmom (norm_nonneg _) (by positivity)
          _ = (2 * V ^ 2) ^ m * ((m.factorial : ℝ) / ((2 * m).factorial : ℝ)) := by
              rw [mul_pow, pow_mul]; ring
          _ ≤ (2 * V ^ 2) ^ m * (1 / (m.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hfac (by positivity)
          _ = (2 * V ^ 2) ^ m / (m.factorial : ℝ) := by ring
    _ = (2 * (d : ℝ) ^ 2 * V ^ 2) ^ m / (m.factorial : ℝ) := by
        simp [Finset.sum_const, pow_mul, mul_pow]
        ring

/-- Uniform-in-$N$ factorial bound on finite-$N$ connected two-trace GUE correlators:
$\|M^{\mathrm{conn}}_{I; J}\| \le 2^{\lfloor (|I|+|J|)/2 \rfloor}
\lfloor (|I|+|J|)/2 \rfloor!$ for all $N \ge 1$. -/
theorem norm_gueConnMomentFinN_le {d N : ℕ} (hN : 1 ≤ N) (I J : List (Fin d)) :
    ‖gueConnMomentFinN d N I J‖ ≤
      (2 ^ ((I.length + J.length) / 2) * ((I.length + J.length) / 2).factorial : ℝ) := by
  have : NeZero N := ⟨by omega⟩
  rw [gueConnMomentFinN_def, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
    gueTwoTraceConnExp_eq_sum_bipartiteGenus]
  rcases Nat.even_or_odd (I.length + J.length) with heven | hodd
  · let m := (I.length + J.length) / 2
    have hm : I.length + J.length = 2 * m := by obtain ⟨k, hk⟩ := heven; omega
    have hinv_le : (1 / (N : ℝ)) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) (by positivity)
    have hcard : Fintype.card (PerfectMatching (Fin I.length ⊕ Fin J.length)) ≤
        2 ^ m * m.factorial := by
      let e : (Fin I.length ⊕ Fin J.length) ≃ Fin (2 * m) :=
        finSumFinEquiv.trans (finCongr hm)
      rw [Fintype.card_congr (PerfectMatching.congr e)]
      exact card_perfectMatching_fin_two_mul_le m
    calc ‖∑ π : PerfectMatching (Fin I.length ⊕ Fin J.length),
            if IsConnectedBipartite π ∧ IsColorMatched (Sum.elim I.get J.get) π then
              (1 / (N : ℂ)) ^ (2 * bipartiteGenus π)
            else 0‖
        ≤ ∑ π : PerfectMatching (Fin I.length ⊕ Fin J.length),
            ‖if IsConnectedBipartite π ∧ IsColorMatched (Sum.elim I.get J.get) π then
              (1 / (N : ℂ)) ^ (2 * bipartiteGenus π)
            else 0‖ := norm_sum_le _ _
      _ ≤ ∑ _π : PerfectMatching (Fin I.length ⊕ Fin J.length), (1 : ℝ) := by
          refine Finset.sum_le_sum fun π _ ↦ ?_
          split_ifs
          · rw [norm_pow, norm_div, norm_one, Complex.norm_natCast]
            exact pow_le_one₀ (by positivity) hinv_le
          · simp
      _ = (Fintype.card (PerfectMatching (Fin I.length ⊕ Fin J.length)) : ℝ) := by simp
      _ ≤ (2 ^ m * m.factorial : ℝ) := by exact_mod_cast hcard
  · have hemp : IsEmpty (PerfectMatching (Fin I.length ⊕ Fin J.length)) :=
      TauCeti.isEmpty_perfectMatching_of_not_even
        (by simpa [Fintype.card_sum] using Nat.not_even_iff_odd.mpr hodd)
    rw [Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
    positivity

private lemma norm_gueTraceExp_le {d N : ℕ} (hN : 1 ≤ N) (I : List (Fin d)) :
    ‖gueTraceExp d N I‖ ≤ (N : ℝ) * (2 ^ (I.length / 2) * (I.length / 2).factorial : ℝ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := norm_gueMomentFinN_le hN I
  rw [gueMomentFinN_eq, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast,
    norm_pow, Complex.norm_I, one_pow, mul_one] at h1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rwa [one_div, inv_mul_le_iff₀ hNpos] at h1

private lemma matWord_conjTranspose_eq_reverse {d N : ℕ}
    {A : Fin d → Matrix (Fin N) (Fin N) ℂ} (hA : ∀ μ, (A μ).IsHermitian) :
    ∀ I : List (Fin d), (matWord A I)ᴴ = matWord A I.reverse
  | [] => by simp
  | μ :: I' => by
    rw [matWord_cons, Matrix.conjTranspose_mul, (hA μ).eq,
      matWord_conjTranspose_eq_reverse hA I', List.reverse_cons, matWord_append,
      matWord_singleton]

private lemma norm_matWord_trace_sq_eq {d N : ℕ}
    {A : Fin d → Matrix (Fin N) (Fin N) ℂ} (hA : ∀ μ, (A μ).IsHermitian) (I : List (Fin d)) :
    ((‖(matWord A I).trace‖ ^ 2 : ℝ) : ℂ) =
      (matWord A I).trace * (matWord A I.reverse).trace := by
  have hconj : star (matWord A I).trace = (matWord A I.reverse).trace := by
    rw [← Matrix.trace_conjTranspose, matWord_conjTranspose_eq_reverse hA I]
  rw [← hconj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma integral_norm_matWord_trace_sq_le {d N : ℕ} (hN : 1 ≤ N) (I : List (Fin d)) :
    ∫ ω, ‖(matWord (gueTuple d N ω) I).trace‖ ^ 2 ∂gueTupleMeasure d N ≤
      (2 * (N : ℝ) ^ 2) * (2 ^ I.length * (I.length.factorial : ℝ)) := by
  have hcoe : (((∫ ω, ‖(matWord (gueTuple d N ω) I).trace‖ ^ 2 ∂gueTupleMeasure d N : ℝ) : ℂ)) =
      gueTwoTraceExp d N I I.reverse := by
    rw [gueTwoTraceExp_def]
    refine (integral_ofReal (f := fun ω ↦ ‖(matWord (gueTuple d N ω) I).trace‖ ^ 2)).symm.trans ?_
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      norm_matWord_trace_sq_eq (isHermitian_gueTuple d N ω) I)
  have hnonneg : 0 ≤ ∫ ω, ‖(matWord (gueTuple d N ω) I).trace‖ ^ 2 ∂gueTupleMeasure d N :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hnorm_eq : ∫ ω, ‖(matWord (gueTuple d N ω) I).trace‖ ^ 2 ∂gueTupleMeasure d N =
      ‖gueTwoTraceExp d N I I.reverse‖ := by
    rw [← hcoe, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  rw [hnorm_eq]
  have hdecomp : gueTwoTraceExp d N I I.reverse =
      gueTwoTraceConnExp d N I I.reverse + gueTraceExp d N I * gueTraceExp d N I.reverse := by
    rw [gueTwoTraceConnExp_def]; ring
  rw [hdecomp]
  have hconn : ‖gueTwoTraceConnExp d N I I.reverse‖ ≤
      (2 ^ I.length * (I.length.factorial : ℝ)) := by
    have hc := norm_gueConnMomentFinN_le hN I I.reverse
    rw [gueConnMomentFinN_def, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
      List.length_reverse, ← two_mul, Nat.mul_div_right _ (by omega : 0 < 2)] at hc
    exact hc
  have hprod : ‖gueTraceExp d N I * gueTraceExp d N I.reverse‖ ≤
      (N : ℝ) ^ 2 * (2 ^ I.length * (I.length.factorial : ℝ)) := by
    rw [norm_mul]
    have h1 := norm_gueTraceExp_le hN I
    have h2 : ‖gueTraceExp d N I.reverse‖ ≤
        (N : ℝ) * (2 ^ (I.length / 2) * (I.length / 2).factorial : ℝ) := by
      simpa [List.length_reverse] using norm_gueTraceExp_le hN I.reverse
    have hpow2 : (2 : ℝ) ^ (I.length / 2) * (2 : ℝ) ^ (I.length / 2) ≤ (2 : ℝ) ^ I.length := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hfac2 : ((I.length / 2).factorial : ℝ) * ((I.length / 2).factorial : ℝ) ≤
        (I.length.factorial : ℝ) := by
      exact_mod_cast factorial_half_sq_le I.length
    calc ‖gueTraceExp d N I‖ * ‖gueTraceExp d N I.reverse‖
        ≤ ((N : ℝ) * (2 ^ (I.length / 2) * (I.length / 2).factorial : ℝ)) *
            ((N : ℝ) * (2 ^ (I.length / 2) * (I.length / 2).factorial : ℝ)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (N : ℝ) ^ 2 * (((2 : ℝ) ^ (I.length / 2) * (2 : ℝ) ^ (I.length / 2)) *
            (((I.length / 2).factorial : ℝ) * ((I.length / 2).factorial : ℝ))) := by ring
      _ ≤ (N : ℝ) ^ 2 * ((2 : ℝ) ^ I.length * (I.length.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hpow2 hfac2 (by positivity) (by positivity)) (by positivity)
  have h1leN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  calc ‖gueTwoTraceConnExp d N I I.reverse + gueTraceExp d N I * gueTraceExp d N I.reverse‖
      ≤ ‖gueTwoTraceConnExp d N I I.reverse‖ +
          ‖gueTraceExp d N I * gueTraceExp d N I.reverse‖ := norm_add_le _ _
    _ ≤ (2 ^ I.length * (I.length.factorial : ℝ)) +
          (N : ℝ) ^ 2 * (2 ^ I.length * (I.length.factorial : ℝ)) := add_le_add hconn hprod
    _ = (1 + (N : ℝ) ^ 2) * (2 ^ I.length * (I.length.factorial : ℝ)) := by ring
    _ ≤ (2 * (N : ℝ) ^ 2) * (2 ^ I.length * (I.length.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private lemma integrable_norm_matWord_trace_sq (d N : ℕ) (I : List (Fin d)) :
    Integrable (fun ω ↦ ‖(matWord (gueTuple d N ω) I).trace‖ ^ 2) (gueTupleMeasure d N) := by
  have hint := Complex.reCLM.integrable_comp (integrable_matWord_trace_mul d N I I.reverse)
  refine hint.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  have h := congrArg Complex.re (norm_matWord_trace_sq_eq (isHermitian_gueTuple d N ω) I)
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using h.symm

private lemma integral_norm_mul_le_of_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hf : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) (hg : Integrable (fun x ↦ ‖g x‖ ^ 2) μ)
    (hfg : Integrable (fun x ↦ ‖f x * g x‖) μ)
    (hfA : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ A ^ 2) (hgB : ∫ x, ‖g x‖ ^ 2 ∂μ ≤ B ^ 2) :
    ∫ x, ‖f x * g x‖ ∂μ ≤ A * B := by
  have hpt : ∀ x,
      ‖f x * g x‖ ≤ (B / (2 * A)) * ‖f x‖ ^ 2 + (A / (2 * B)) * ‖g x‖ ^ 2 := fun x ↦ by
    rw [norm_mul]
    have hsq : 0 ≤ (B * ‖f x‖ - A * ‖g x‖) ^ 2 := sq_nonneg _
    have h2AB : 0 < 2 * A * B := by positivity
    have hmul : (‖f x‖ * ‖g x‖) * (2 * A * B) ≤ B ^ 2 * ‖f x‖ ^ 2 + A ^ 2 * ‖g x‖ ^ 2 := by
      nlinarith
    have hdiv := (le_div_iff₀ h2AB).mpr hmul
    refine hdiv.trans_eq ?_
    field_simp
  have hrhs_int : Integrable (fun x ↦ (B / (2 * A)) * ‖f x‖ ^ 2 + (A / (2 * B)) * ‖g x‖ ^ 2) μ :=
    (hf.const_mul _).add (hg.const_mul _)
  calc ∫ x, ‖f x * g x‖ ∂μ
      ≤ ∫ x, ((B / (2 * A)) * ‖f x‖ ^ 2 + (A / (2 * B)) * ‖g x‖ ^ 2) ∂μ :=
        integral_mono hfg hrhs_int hpt
    _ = (B / (2 * A)) * (∫ x, ‖f x‖ ^ 2 ∂μ) + (A / (2 * B)) * (∫ x, ‖g x‖ ^ 2 ∂μ) := by
        rw [integral_add (hf.const_mul _) (hg.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (B / (2 * A)) * A ^ 2 + (A / (2 * B)) * B ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hfA (by positivity))
          (mul_le_mul_of_nonneg_left hgB (by positivity))
    _ = A * B := by field_simp; ring

private lemma integral_norm_skewMatWord_trace_le {d N : ℕ} (hN : 1 ≤ N) (I : List (Fin d)) :
    ∫ ω, ‖(skewMatWord (gueTuple d N ω) I).trace‖ ∂gueTupleMeasure d N ≤
      Real.sqrt 2 * (N : ℝ) * (Real.sqrt 2) ^ I.length * Real.sqrt (I.length.factorial : ℝ) := by
  let A : ℝ :=
    Real.sqrt 2 * (N : ℝ) * (Real.sqrt 2) ^ I.length * Real.sqrt (I.length.factorial : ℝ)
  have hA : 0 < A := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hfac : (0 : ℝ) < (I.length.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hAsq : A ^ 2 = (2 * (N : ℝ) ^ 2) * (2 ^ I.length * (I.length.factorial : ℝ)) := by
    dsimp only [A]
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm I.length 2, pow_mul,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have h1 := integral_norm_mul_le_of_sq_le (μ := gueTupleMeasure d N)
    (f := fun ω ↦ (matWord (gueTuple d N ω) I).trace) (g := fun _ ↦ (1 : ℂ))
    hA zero_lt_one (integrable_norm_matWord_trace_sq d N I) (integrable_const _)
    (by simpa using (integrable_matWord_trace d N I).norm)
    (by rw [hAsq]; exact integral_norm_matWord_trace_sq_le hN I)
    (by simp)
  simpa only [mul_one, skewMatWord_eq_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul] using h1

private lemma integral_norm_skewMatWord_trace_mul_le {d N : ℕ} (hN : 1 ≤ N)
    (I J : List (Fin d)) :
    ∫ ω, ‖(skewMatWord (gueTuple d N ω) I).trace * (skewMatWord (gueTuple d N ω) J).trace‖
        ∂gueTupleMeasure d N ≤
      (Real.sqrt 2 * (N : ℝ) * (Real.sqrt 2) ^ I.length * Real.sqrt (I.length.factorial : ℝ)) *
      (Real.sqrt 2 * (N : ℝ) * (Real.sqrt 2) ^ J.length *
        Real.sqrt (J.length.factorial : ℝ)) := by
  let A : ℝ :=
    Real.sqrt 2 * (N : ℝ) * (Real.sqrt 2) ^ I.length * Real.sqrt (I.length.factorial : ℝ)
  let B : ℝ :=
    Real.sqrt 2 * (N : ℝ) * (Real.sqrt 2) ^ J.length * Real.sqrt (J.length.factorial : ℝ)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hA : 0 < A := by
    have : (0 : ℝ) < (I.length.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hB : 0 < B := by
    have : (0 : ℝ) < (J.length.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  have hAsq : A ^ 2 = (2 * (N : ℝ) ^ 2) * (2 ^ I.length * (I.length.factorial : ℝ)) := by
    dsimp only [A]
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm I.length 2, pow_mul,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hBsq : B ^ 2 = (2 * (N : ℝ) ^ 2) * (2 ^ J.length * (J.length.factorial : ℝ)) := by
    dsimp only [B]
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm J.length 2, pow_mul,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have h1 := integral_norm_mul_le_of_sq_le (μ := gueTupleMeasure d N)
    (f := fun ω ↦ (matWord (gueTuple d N ω) I).trace)
    (g := fun ω ↦ (matWord (gueTuple d N ω) J).trace)
    hA hB (integrable_norm_matWord_trace_sq d N I) (integrable_norm_matWord_trace_sq d N J)
    (integrable_matWord_trace_mul d N I J).norm
    (by rw [hAsq]; exact integral_norm_matWord_trace_sq_le hN I)
    (by rw [hBsq]; exact integral_norm_matWord_trace_sq_le hN J)
  refine (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)).trans_le h1
  simp only [skewMatWord_eq_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul]

end UniformBounds

/-! ### 3. Pointwise and Term-by-Term Signature Expansions -/

section SignatureExpectations

private lemma norm_matWord_entry_le {d N : ℕ} (A : Fin d → Matrix (Fin N) (Fin N) ℂ) :
    ∃ M ≥ (1 : ℝ), ∀ (I : List (Fin d)) (i j : Fin N), ‖matWord A I i j‖ ≤ M ^ I.length := by
  let M₀ : ℝ := ∑ μ : Fin d, ∑ i : Fin N, ∑ j : Fin N, ‖A μ i j‖
  have hM₀_le : ∀ μ i j, ‖A μ i j‖ ≤ M₀ := fun μ i j ↦ by
    have h1 : ‖A μ i j‖ ≤ ∑ j' : Fin N, ‖A μ i j'‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin N, ‖A μ i j'‖ ≤ ∑ i' : Fin N, ∑ j' : Fin N, ‖A μ i' j'‖ :=
      Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ i)
    have h3 : ∑ i' : Fin N, ∑ j' : Fin N, ‖A μ i' j'‖ ≤ M₀ :=
      Finset.single_le_sum (fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ μ)
    exact h1.trans (h2.trans h3)
  let M : ℝ := max 1 ((N : ℝ) * M₀)
  refine ⟨M, le_max_left _ _, fun I ↦ ?_⟩
  induction I with
  | nil =>
    intro i j
    rw [matWord_nil, List.length_nil, pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | cons μ I' ih =>
    intro i j
    rw [matWord_cons, Matrix.mul_apply, List.length_cons, pow_succ']
    calc ‖∑ k : Fin N, A μ i k * matWord A I' k j‖
        ≤ ∑ k : Fin N, ‖A μ i k * matWord A I' k j‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin N, M₀ * M ^ I'.length := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul (hM₀_le μ i k) (ih k j) (norm_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      _ = ((N : ℝ) * M₀) * M ^ I'.length := by simp [mul_assoc]
      _ ≤ M * M ^ I'.length :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (by positivity) _)

private lemma summable_norm_pathSig_skewMatWord_trace {d N : ℕ}
    (A : Fin d → Matrix (Fin N) (Fin N) ℂ) (γ : SmoothPath d) (s t : ℝ) :
    Summable (fun I : List (Fin d) ↦
      ‖(pathSig γ.1 s t I : ℂ) * (skewMatWord A I).trace‖) := by
  obtain ⟨M, hM, hMb⟩ := norm_matWord_entry_le A
  let V : ℝ := ∫ u in min s t..max s t, ‖deriv γ.1 u‖
  have hV : 0 ≤ V := intervalIntegral.integral_nonneg min_le_max fun _ _ ↦ norm_nonneg _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun I ↦ ?_)
    (summable_exp_bound d (N : ℝ) (M * V))
  have htr : ‖(skewMatWord A I).trace‖ ≤ (N : ℝ) * M ^ I.length := by
    rw [skewMatWord_eq_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, norm_pow, Complex.norm_I,
      one_pow, one_mul]
    calc ‖(matWord A I).trace‖
        = ‖∑ i : Fin N, matWord A I i i‖ := rfl
      _ ≤ ∑ i : Fin N, ‖matWord A I i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, M ^ I.length := Finset.sum_le_sum fun i _ ↦ hMb I i i
      _ = (N : ℝ) * M ^ I.length := by simp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |pathSig γ.1 s t I| * ‖(skewMatWord A I).trace‖
      ≤ (V ^ I.length / (I.length.factorial : ℝ)) * ((N : ℝ) * M ^ I.length) :=
        mul_le_mul (abs_pathSig_le_factorial_any γ.contDiff_one s t I) htr (norm_nonneg _)
          (by positivity)
    _ = (N : ℝ) * ((M * V) ^ I.length / (I.length.factorial : ℝ)) := by rw [mul_pow]; ring

private lemma hasSum_pathDev_trace_signature_list {d N : ℕ}
    (A : Fin d → Matrix (Fin N) (Fin N) ℂ) (γ : SmoothPath d) (s t : ℝ) :
    HasSum (fun I : List (Fin d) ↦ (pathSig γ.1 s t I : ℂ) * (skewMatWord A I).trace)
      ((pathDev A γ.1 s t).trace) := by
  have hs_list : Summable (fun I : List (Fin d) ↦
      (pathSig γ.1 s t I : ℂ) * (skewMatWord A I).trace) :=
    (summable_norm_pathSig_skewMatWord_trace A γ s t).of_norm
  have hs_sigma : Summable (fun p : Σ n : ℕ, (Fin n → Fin d) ↦
      (pathSig γ.1 s t (List.ofFn p.2) : ℂ) * (skewMatWord A (List.ofFn p.2)).trace) :=
    (listSigmaEquiv d).summable_iff.mpr hs_list
  have htsum_eq : (∑' I : List (Fin d), (pathSig γ.1 s t I : ℂ) * (skewMatWord A I).trace) =
      (pathDev A γ.1 s t).trace := by
    rw [← (listSigmaEquiv d).tsum_eq]
    refine (hs_sigma.tsum_sigma' fun _ ↦ Summable.of_finite).trans ?_
    have hdeg := hasSum_pathDev_trace_signature A γ.contDiff_one s t
    have hdeg' : HasSum (fun n : ℕ ↦ ∑' f : Fin n → Fin d,
        (pathSig γ.1 s t (List.ofFn f) : ℂ) * (skewMatWord A (List.ofFn f)).trace)
        ((pathDev A γ.1 s t).trace) :=
      hdeg.congr_fun fun n ↦ by simp [skewMatWord_def]
    exact hdeg'.tsum_eq
  exact htsum_eq ▸ hs_list.hasSum

private lemma summable_integral_norm_pathSig_skewMatWord {d N : ℕ} (hN : 1 ≤ N)
    (γ : SmoothPath d) (s t : ℝ) :
    Summable (fun I : List (Fin d) ↦
      ∫ ω, ‖(pathSig γ.1 s t I : ℂ) * (skewMatWord (gueTuple d N ω) I).trace‖
        ∂gueTupleMeasure d N) := by
  let V : ℝ := ∫ u in min s t..max s t, ‖deriv γ.1 u‖
  have hV : 0 ≤ V := intervalIntegral.integral_nonneg min_le_max fun _ _ ↦ norm_nonneg _
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun I ↦ ?_)
    ((summable_list_pow_div_sqrt_factorial d (R := Real.sqrt 2 * V) (by positivity)).mul_left
      (Real.sqrt 2 * (N : ℝ)))
  have hpull : (∫ ω, ‖(pathSig γ.1 s t I : ℂ) * (skewMatWord (gueTuple d N ω) I).trace‖
        ∂gueTupleMeasure d N) =
      |pathSig γ.1 s t I| *
        ∫ ω, ‖(skewMatWord (gueTuple d N ω) I).trace‖ ∂gueTupleMeasure d N := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hpull]
  have hfac_pos : (0 : ℝ) < Real.sqrt (I.length.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hdiv_sqrt : (Real.sqrt (I.length.factorial : ℝ) / (I.length.factorial : ℝ)) =
      1 / Real.sqrt (I.length.factorial : ℝ) := by
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hfac_pos.ne', one_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  calc |pathSig γ.1 s t I| * ∫ ω, ‖(skewMatWord (gueTuple d N ω) I).trace‖ ∂gueTupleMeasure d N
      ≤ (V ^ I.length / (I.length.factorial : ℝ)) *
          (Real.sqrt 2 * (N : ℝ) * (Real.sqrt 2) ^ I.length *
            Real.sqrt (I.length.factorial : ℝ)) :=
        mul_le_mul (abs_pathSig_le_factorial_any γ.contDiff_one s t I)
          (integral_norm_skewMatWord_trace_le hN I)
          (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
    _ = Real.sqrt 2 * (N : ℝ) * ((Real.sqrt 2 * V) ^ I.length *
          (Real.sqrt (I.length.factorial : ℝ) / (I.length.factorial : ℝ))) := by
        rw [mul_pow]; ring
    _ = Real.sqrt 2 * (N : ℝ) *
          ((Real.sqrt 2 * V) ^ I.length / Real.sqrt (I.length.factorial : ℝ)) := by
        rw [hdiv_sqrt]; ring

private lemma hasSum_integral_pathDev_trace_list {d N : ℕ} [NeZero N]
    (γ : SmoothPath d) (s t : ℝ) :
    HasSum (fun I : List (Fin d) ↦
        (pathSig γ.1 s t I : ℂ) *
          ∫ ω, (skewMatWord (gueTuple d N ω) I).trace ∂gueTupleMeasure d N)
      (∫ ω, (pathDev (gueTuple d N ω) γ.1 s t).trace ∂gueTupleMeasure d N) := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hint : ∀ I : List (Fin d),
      Integrable (fun ω ↦ (pathSig γ.1 s t I : ℂ) * (skewMatWord (gueTuple d N ω) I).trace)
        (gueTupleMeasure d N) := fun I ↦
    (integrable_skewMatWord_trace d N I).const_mul _
  have hsum := MeasureTheory.hasSum_integral_of_summable_integral_norm hint
    (summable_integral_norm_pathSig_skewMatWord hN γ s t)
  have hrhs : (∫ ω, ∑' I : List (Fin d),
        (pathSig γ.1 s t I : ℂ) * (skewMatWord (gueTuple d N ω) I).trace ∂gueTupleMeasure d N) =
      ∫ ω, (pathDev (gueTuple d N ω) γ.1 s t).trace ∂gueTupleMeasure d N :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
      (hasSum_pathDev_trace_signature_list (gueTuple d N ω) γ s t).tsum_eq)
  rw [hrhs] at hsum
  exact hsum.congr_fun fun I ↦ (integral_const_mul _ _).symm

/-- Word-indexed signature expansion of `finiteNWilsonLine d N γ s t` for $N \ge 1$. -/
theorem hasSum_finiteNWilsonLine_signature_list {d N : ℕ} [NeZero N]
    (γ : SmoothPath d) (s t : ℝ) :
    HasSum (fun I : List (Fin d) ↦ (pathSig γ.1 s t I : ℂ) * gueMomentFinN d N I)
      (finiteNWilsonLine d N γ s t) := by
  rw [finiteNWilsonLine_def]
  have h := (hasSum_integral_pathDev_trace_list (N := N) γ s t).mul_left (1 / (N : ℂ))
  refine h.congr_fun fun I ↦ ?_
  rw [gueMomentFinN_def]
  ring

/-- **Degree-grouped signature expansion of the finite-$N$ Wilson line**: for $N \ge 1$,
$\frac{1}{N}\langle \mathrm{tr}\,U(\gamma; s, t) \rangle =
\sum_{n=0}^\infty \sum_{|I|=n} S^I_{s,t}(\gamma)\,M^N_I$. -/
theorem hasSum_finiteNWilsonLine_signature {d N : ℕ} [NeZero N]
    (γ : SmoothPath d) (s t : ℝ) :
    HasSum (fun n : ℕ ↦ ∑ f : Fin n → Fin d,
        (pathSig γ.1 s t (List.ofFn f) : ℂ) * gueMomentFinN d N (List.ofFn f))
      (finiteNWilsonLine d N γ s t) := by
  have hlist := hasSum_finiteNWilsonLine_signature_list (N := N) γ s t
  have hsigma : HasSum (fun p : Σ n : ℕ, (Fin n → Fin d) ↦
      (pathSig γ.1 s t (List.ofFn p.2) : ℂ) * gueMomentFinN d N (List.ofFn p.2))
      (finiteNWilsonLine d N γ s t) :=
    (listSigmaEquiv d).hasSum_iff.mpr hlist
  have hdeg := hsigma.sigma fun n ↦ (hasSum_fintype (fun f : Fin n → Fin d ↦
    (pathSig γ.1 s t (List.ofFn f) : ℂ) * gueMomentFinN d N (List.ofFn f)))
  exact hdeg

/-- **Signature expansion of the finite-$N$ connected two-point observable**: for $N \ge 1$,
$N^2 \langle \frac{1}{N}\mathrm{tr}\,U_{a,b} ;
\frac{1}{N}\mathrm{tr}\,U_{c,e} \rangle_{\mathrm{c}} =
\sum_{I, J} M^{\mathrm{conn}}_{I; J}\,S^I_{a,b}(\gamma)\,S^J_{c,e}(\gamma)$. -/
theorem hasSum_finiteNTwoPoint_signature {d N : ℕ} [NeZero N]
    (γ : SmoothPath d) (a b c e : ℝ) :
    HasSum (fun p : List (Fin d) × List (Fin d) ↦
        gueConnMomentFinN d N p.1 p.2 * (pathSig γ.1 a b p.1 : ℂ) * (pathSig γ.1 c e p.2 : ℂ))
      (finiteNTwoPoint d N γ a b c e) := by
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  let V₁ : ℝ := ∫ u in min a b..max a b, ‖deriv γ.1 u‖
  let V₂ : ℝ := ∫ u in min c e..max c e, ‖deriv γ.1 u‖
  have hV₁ : 0 ≤ V₁ := intervalIntegral.integral_nonneg min_le_max fun _ _ ↦ norm_nonneg _
  have hV₂ : 0 ≤ V₂ := intervalIntegral.integral_nonneg min_le_max fun _ _ ↦ norm_nonneg _
  let F₁ : List (Fin d) → (Fin d → Fin N × Fin N → ℝ) → ℂ := fun I ω ↦
    (pathSig γ.1 a b I : ℂ) * (skewMatWord (gueTuple d N ω) I).trace
  let F₂ : List (Fin d) → (Fin d → Fin N × Fin N → ℝ) → ℂ := fun J ω ↦
    (pathSig γ.1 c e J : ℂ) * (skewMatWord (gueTuple d N ω) J).trace
  have hint_prod : ∀ p : List (Fin d) × List (Fin d),
      Integrable (fun ω ↦ F₁ p.1 ω * F₂ p.2 ω) (gueTupleMeasure d N) := fun ⟨I, J⟩ ↦
    ((integrable_skewMatWord_trace_mul d N I J).const_mul
      ((pathSig γ.1 a b I : ℂ) * (pathSig γ.1 c e J : ℂ))).congr
      (Filter.Eventually.of_forall fun ω ↦ by dsimp only [F₁, F₂]; ring)
  have hbound_prod : Summable (fun p : List (Fin d) × List (Fin d) ↦
      ∫ ω, ‖F₁ p.1 ω * F₂ p.2 ω‖ ∂gueTupleMeasure d N) := by
    let g₁ : List (Fin d) → ℝ := fun I ↦
      Real.sqrt 2 * (N : ℝ) * ((Real.sqrt 2 * V₁) ^ I.length / Real.sqrt (I.length.factorial : ℝ))
    let g₂ : List (Fin d) → ℝ := fun J ↦
      Real.sqrt 2 * (N : ℝ) * ((Real.sqrt 2 * V₂) ^ J.length / Real.sqrt (J.length.factorial : ℝ))
    have hg₁ : Summable g₁ :=
      (summable_list_pow_div_sqrt_factorial d (R := Real.sqrt 2 * V₁) (by positivity)).mul_left _
    have hg₂ : Summable g₂ :=
      (summable_list_pow_div_sqrt_factorial d (R := Real.sqrt 2 * V₂) (by positivity)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun ⟨I, J⟩ ↦ ?_)
      (hg₁.mul_of_nonneg hg₂ (fun _ ↦ by dsimp only [g₁]; positivity)
        (fun _ ↦ by dsimp only [g₂]; positivity))
    have hpull : (∫ ω, ‖F₁ I ω * F₂ J ω‖ ∂gueTupleMeasure d N) =
        (|pathSig γ.1 a b I| * |pathSig γ.1 c e J|) *
          ∫ ω, ‖(skewMatWord (gueTuple d N ω) I).trace *
            (skewMatWord (gueTuple d N ω) J).trace‖ ∂gueTupleMeasure d N := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [F₁, F₂]
      rw [show (pathSig γ.1 a b I : ℂ) * (skewMatWord (gueTuple d N ω) I).trace *
            ((pathSig γ.1 c e J : ℂ) * (skewMatWord (gueTuple d N ω) J).trace) =
          ((pathSig γ.1 a b I : ℂ) * (pathSig γ.1 c e J : ℂ)) *
            ((skewMatWord (gueTuple d N ω) I).trace * (skewMatWord (gueTuple d N ω) J).trace)
          by ring, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_eq_abs]
    rw [hpull]
    have hsqrtI : Real.sqrt (I.length.factorial : ℝ) / (I.length.factorial : ℝ) =
        1 / Real.sqrt (I.length.factorial : ℝ) := by
      have hp : (0 : ℝ) < Real.sqrt (I.length.factorial : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
      rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hp.ne', one_mul,
        Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have hsqrtJ : Real.sqrt (J.length.factorial : ℝ) / (J.length.factorial : ℝ) =
        1 / Real.sqrt (J.length.factorial : ℝ) := by
      have hp : (0 : ℝ) < Real.sqrt (J.length.factorial : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
      rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hp.ne', one_mul,
        Real.mul_self_sqrt (Nat.cast_nonneg _)]
    calc (|pathSig γ.1 a b I| * |pathSig γ.1 c e J|) *
            ∫ ω, ‖(skewMatWord (gueTuple d N ω) I).trace *
              (skewMatWord (gueTuple d N ω) J).trace‖ ∂gueTupleMeasure d N
        ≤ ((V₁ ^ I.length / (I.length.factorial : ℝ)) *
              (V₂ ^ J.length / (J.length.factorial : ℝ))) *
            ((Real.sqrt 2 * (N : ℝ) * (Real.sqrt 2) ^ I.length *
                Real.sqrt (I.length.factorial : ℝ)) *
              (Real.sqrt 2 * (N : ℝ) * (Real.sqrt 2) ^ J.length *
                Real.sqrt (J.length.factorial : ℝ))) :=
          mul_le_mul
            (mul_le_mul (abs_pathSig_le_factorial_any γ.contDiff_one a b I)
              (abs_pathSig_le_factorial_any γ.contDiff_one c e J) (abs_nonneg _) (by positivity))
            (integral_norm_skewMatWord_trace_mul_le hN I J)
            (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)
      _ = (Real.sqrt 2 * (N : ℝ) * ((Real.sqrt 2 * V₁) ^ I.length *
              (Real.sqrt (I.length.factorial : ℝ) / (I.length.factorial : ℝ)))) *
            (Real.sqrt 2 * (N : ℝ) * ((Real.sqrt 2 * V₂) ^ J.length *
              (Real.sqrt (J.length.factorial : ℝ) / (J.length.factorial : ℝ)))) := by
          rw [mul_pow, mul_pow]; ring
      _ = g₁ I * g₂ J := by rw [hsqrtI, hsqrtJ]; dsimp only [g₁, g₂]; ring
  have h1_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hint_prod hbound_prod
  have hrhs1 :
      (∫ ω, ∑' p : List (Fin d) × List (Fin d), F₁ p.1 ω * F₂ p.2 ω ∂gueTupleMeasure d N) =
      ∫ ω, (pathDev (gueTuple d N ω) γ.1 a b).trace * (pathDev (gueTuple d N ω) γ.1 c e).trace
        ∂gueTupleMeasure d N := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hs1 := hasSum_pathDev_trace_signature_list (gueTuple d N ω) γ a b
    have hs2 := hasSum_pathDev_trace_signature_list (gueTuple d N ω) γ c e
    have hmul_sum : Summable (fun p : List (Fin d) × List (Fin d) ↦ F₁ p.1 ω * F₂ p.2 ω) := by
      have hn1 := summable_norm_pathSig_skewMatWord_trace (gueTuple d N ω) γ a b
      have hn2 := summable_norm_pathSig_skewMatWord_trace (gueTuple d N ω) γ c e
      exact (hn1.mul_of_nonneg hn2
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_norm_bounded
        fun p ↦ by rw [norm_mul]
    exact (hs1.mul hs2 hmul_sum).tsum_eq
  rw [hrhs1] at h1_int
  have h1 := hasSum_integral_pathDev_trace_list (N := N) γ a b
  have h2 := hasSum_integral_pathDev_trace_list (N := N) γ c e
  have hsn1 : Summable (fun I : List (Fin d) ↦
      ‖(pathSig γ.1 a b I : ℂ) *
        ∫ ω, (skewMatWord (gueTuple d N ω) I).trace ∂gueTupleMeasure d N‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun I ↦ by
      rw [← integral_const_mul]; exact norm_integral_le_integral_norm _)
      (summable_integral_norm_pathSig_skewMatWord hN γ a b)
  have hsn2 : Summable (fun J : List (Fin d) ↦
      ‖(pathSig γ.1 c e J : ℂ) *
        ∫ ω, (skewMatWord (gueTuple d N ω) J).trace ∂gueTupleMeasure d N‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun J ↦ by
      rw [← integral_const_mul]; exact norm_integral_le_integral_norm _)
      (summable_integral_norm_pathSig_skewMatWord hN γ c e)
  have h2_prod := h1.mul h2
    ((hsn1.mul_of_nonneg hsn2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_norm_bounded
      fun p ↦ by rw [norm_mul])
  rw [finiteNTwoPoint_eq_sub]
  refine (h1_int.sub h2_prod).congr_fun fun ⟨I, J⟩ ↦ ?_
  have hint_IJ : (∫ ω, F₁ I ω * F₂ J ω ∂gueTupleMeasure d N) =
      Complex.I ^ (I.length + J.length) * gueTwoTraceExp d N I J *
        (pathSig γ.1 a b I : ℂ) * (pathSig γ.1 c e J : ℂ) := by
    rw [gueTwoTraceExp_def, show Complex.I ^ (I.length + J.length) *
        (∫ ω, (matWord (gueTuple d N ω) I).trace * (matWord (gueTuple d N ω) J).trace
          ∂gueTupleMeasure d N) *
        (pathSig γ.1 a b I : ℂ) * (pathSig γ.1 c e J : ℂ) =
        (Complex.I ^ (I.length + J.length) * (pathSig γ.1 a b I : ℂ) * (pathSig γ.1 c e J : ℂ)) *
          (∫ ω, (matWord (gueTuple d N ω) I).trace * (matWord (gueTuple d N ω) J).trace
            ∂gueTupleMeasure d N) by ring, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [F₁, F₂]
    rw [skewMatWord_eq_smul, skewMatWord_eq_smul, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, pow_add]
    ring
  have hskew_int : ∀ K : List (Fin d),
      (∫ ω, (skewMatWord (gueTuple d N ω) K).trace ∂gueTupleMeasure d N) =
        Complex.I ^ K.length * gueTraceExp d N K := fun K ↦ by
    rw [gueTraceExp_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [skewMatWord_eq_smul, Matrix.trace_smul, smul_eq_mul]
  rw [hint_IJ, hskew_int I, hskew_int J, gueConnMomentFinN_def, gueTwoTraceConnExp_def, pow_add]
  ring

end SignatureExpectations

/-! ### 4. Large-$N$ Convergence and Exact $1/N^2$ Genus Expansion -/

section LargeNAndGenusExpansion

/-- **Large-$N$ convergence of the finite-$N$ Wilson line (`\label{eq:wilson}`)**:
$\lim_{N \to \infty} \frac{1}{N} \langle \mathrm{tr}\, U(\gamma; s, t) \rangle =
\mathcal{W}(\gamma; s, t)$ for any smooth path $\gamma$ and all $s, t \in \mathbb{R}$. -/
theorem tendsto_finiteNWilsonLine (d : ℕ) (γ : SmoothPath d) (s t : ℝ) :
    Tendsto (fun N : ℕ ↦ finiteNWilsonLine d N γ s t) atTop (𝓝 (planarWilsonLine d γ s t)) := by
  let V : ℝ := ∫ u in min s t..max s t, ‖deriv γ.1 u‖
  have hV : 0 ≤ V := intervalIntegral.integral_nonneg min_le_max fun _ _ ↦ norm_nonneg _
  let F : ℕ → ℕ → ℂ := fun N n ↦
    ∑ f : Fin n → Fin d, (pathSig γ.1 s t (List.ofFn f) : ℂ) * gueMomentFinN d N (List.ofFn f)
  let G : ℕ → ℂ := fun n ↦
    ∑ f : Fin n → Fin d, (pathSig γ.1 s t (List.ofFn f) : ℂ) * planarMoment d (List.ofFn f)
  let bound : ℕ → ℝ := fun n ↦
    if Even n then (2 * (d : ℝ) ^ 2 * V ^ 2) ^ (n / 2) / ((n / 2).factorial : ℝ) else 0
  have hbound_sum : Summable bound := by
    refine Summable.even_add_odd ?_ ?_
    · have h := Real.summable_pow_div_factorial (2 * (d : ℝ) ^ 2 * V ^ 2)
      refine h.congr fun m ↦ ?_
      have hev : Even (2 * m) := ⟨m, by omega⟩
      simp [bound, hev, Nat.mul_div_right m (by omega : 0 < 2)]
    · have h0 : (fun m : ℕ ↦ bound (2 * m + 1)) = 0 := funext fun m ↦ by
        have hne : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
        simp [bound, hne]
      rw [h0]
      exact summable_zero
  have hpt : ∀ n : ℕ, Tendsto (fun N : ℕ ↦ F N n) atTop (𝓝 (G n)) := fun n ↦ by
    dsimp only [F, G]
    refine tendsto_finsetSum Finset.univ fun f _ ↦ ?_
    exact (tendsto_gueMomentFinN d (List.ofFn f)).const_mul _
  have hdom : ∀ᶠ N in atTop, ∀ n : ℕ, ‖F N n‖ ≤ bound n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN n
    rcases Nat.even_or_odd n with hev | hodd
    · obtain ⟨m, rfl⟩ := hev
      have hm2 : m + m = 2 * m := by omega
      have hev2 : Even (2 * m) := ⟨m, by omega⟩
      rw [hm2]
      simp only [bound, hev2, ↓reduceIte, Nat.mul_div_right m (by omega : 0 < 2)]
      exact norm_sum_pathSig_gueMomentFinN_le hN γ s t m
    · have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
      simp only [bound, hne, ↓reduceIte, F]
      have h0 : (∑ f : Fin n → Fin d,
          (pathSig γ.1 s t (List.ofFn f) : ℂ) * gueMomentFinN d N (List.ofFn f)) = 0 :=
        Finset.sum_eq_zero fun f _ ↦ by
          rw [gueMomentFinN_odd_eq_zero (by simpa [List.length_ofFn] using hodd), mul_zero]
      rw [h0, norm_zero]
  have htend := tendsto_tsum_of_dominated_convergence hbound_sum hpt hdom
  have hlim_eq : (∑' n : ℕ, G n) = planarWilsonLine d γ s t := by
    symm
    rw [planarWilsonLine_def, evSeries_def, ← (listSigmaEquiv d).tsum_eq]
    have hs := (listSigmaEquiv d).summable_iff.mpr
      (summable_evSeries (hasExpGrowth_planarMGF d) γ.contDiff_one s t)
    refine (hs.tsum_sigma' fun _ ↦ Summable.of_finite).trans ?_
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype]
    exact Finset.sum_congr rfl fun f _ ↦ by simp [planarMGF_wordCoeff, mul_comm]
  rw [hlim_eq] at htend
  refine htend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have : NeZero N := ⟨by omega⟩
  exact (hasSum_finiteNWilsonLine_signature (N := N) γ s t).tsum_eq

private lemma sum_norm_genusMoment_le (d : ℕ) (I : List (Fin d)) :
    (∑ g ∈ Finset.range (I.length / 2 + 1), ‖genusMoment d g I‖) ≤
      (2 ^ (I.length / 2) * (I.length / 2).factorial : ℝ) := by
  rcases Nat.even_or_odd I.length with heven | hodd
  · let n := I.length / 2
    have hI : I.length = 2 * n := by obtain ⟨k, hk⟩ := heven; omega
    have hmaps : ∀ π ∈ (Finset.univ : Finset (PerfectMatching (Fin (2 * n)))),
        pairGenus π ∈ Finset.range (n + 1) := by
      intro π _
      rw [Finset.mem_range]
      rcases Nat.eq_zero_or_pos n with hn0 | hn
      · have hzero : ∀ (m : ℕ), m = 0 → ∀ q : PerfectMatching (Fin (2 * m)), pairGenus q = 0 := by
          rintro m rfl q; exact pairGenus_zero_size q
        have := hzero n hn0 π; omega
      · have : NeZero n := ⟨hn.ne'⟩
        have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
        have hpos : 0 < orbitCount (finRotate (2 * n) * π.val) := Equiv.Perm.orbitCount_pos _
        have hgen := two_mul_pairGenus_add π; omega
    have hterm : ∀ g ∈ Finset.range (n + 1),
        ‖genusMoment d g I‖ ≤
          ((Finset.univ.filter
            (fun π : PerfectMatching (Fin (2 * n)) ↦ pairGenus π = g)).card : ℝ) :=
      fun g _ ↦ by
        rw [genusMoment_even I hI, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_natCast]
        have hsub : (Finset.univ.filter fun π : PerfectMatching (Fin (2 * n)) ↦
            pairGenus π = g ∧ IsColorMatched (fun i ↦ I.get (finCongr hI.symm i)) π) ⊆
          Finset.univ.filter (fun π : PerfectMatching (Fin (2 * n)) ↦ pairGenus π = g) :=
          fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ π, (Finset.mem_filter.mp hπ).2.1⟩
        exact_mod_cast Finset.card_le_card hsub
    calc ∑ g ∈ Finset.range (n + 1), ‖genusMoment d g I‖
        ≤ ∑ g ∈ Finset.range (n + 1),
            ((Finset.univ.filter
              (fun π : PerfectMatching (Fin (2 * n)) ↦ pairGenus π = g)).card : ℝ) :=
          Finset.sum_le_sum hterm
      _ = ((∑ g ∈ Finset.range (n + 1),
            (Finset.univ.filter
              (fun π : PerfectMatching (Fin (2 * n)) ↦ pairGenus π = g)).card : ℕ) : ℝ) := by
          push_cast; rfl
      _ = (Fintype.card (PerfectMatching (Fin (2 * n))) : ℝ) := by
          congr 1
          have hfib := Finset.sum_fiberwise_of_maps_to hmaps
            (fun _ : PerfectMatching (Fin (2 * n)) ↦ (1 : ℕ))
          simpa using hfib
      _ ≤ (2 ^ n * n.factorial : ℝ) := by exact_mod_cast card_perfectMatching_fin_two_mul_le n
  · have h0 : (∑ g ∈ Finset.range (I.length / 2 + 1), ‖genusMoment d g I‖) = 0 :=
      Finset.sum_eq_zero fun g _ ↦ by rw [genusMoment_odd hodd, norm_zero]
    rw [h0]; positivity

private lemma summable_norm_genus_double (d : ℕ) (γ : SmoothPath d) (s t : ℝ) :
    Summable (fun p : List (Fin d) × ℕ ↦
      ‖genusMoment d p.2 p.1 * (pathSig γ.1 s t p.1 : ℂ)‖) := by
  let V : ℝ := ∫ u in min s t..max s t, ‖deriv γ.1 u‖
  have hV : 0 ≤ V := intervalIntegral.integral_nonneg min_le_max fun _ _ ↦ norm_nonneg _
  let e : (Σ I : List (Fin d), ℕ) ≃ List (Fin d) × ℕ := Equiv.sigmaEquivProd _ _
  rw [← e.summable_iff]
  refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun I ↦ ?_, ?_⟩
  · refine summable_of_ne_finset_zero (s := Finset.range (I.length / 2 + 1)) fun g hg ↦ ?_
    rw [Finset.mem_range, not_lt] at hg
    simp [e, genusMoment_eq_zero_of_gt d (g := g) I (by omega)]
  · have hinner : ∀ I : List (Fin d),
        (∑' g : ℕ, ‖genusMoment d g I * (pathSig γ.1 s t I : ℂ)‖) ≤
          if Even I.length then (2 * V ^ 2) ^ (I.length / 2) / ((I.length / 2).factorial : ℝ)
          else 0 := fun I ↦ by
      have hts : (∑' g : ℕ, ‖genusMoment d g I * (pathSig γ.1 s t I : ℂ)‖) =
          ∑ g ∈ Finset.range (I.length / 2 + 1), ‖genusMoment d g I * (pathSig γ.1 s t I : ℂ)‖ :=
        tsum_eq_sum fun g hg ↦ by
          rw [Finset.mem_range, not_lt] at hg
          simp [genusMoment_eq_zero_of_gt d (g := g) I (by omega)]
      rw [hts]
      rcases Nat.even_or_odd I.length with hev | hodd
      · let m := I.length / 2
        have hI : I.length = 2 * m := by obtain ⟨k, hk⟩ := hev; omega
        simp only [hev, ↓reduceIte]
        have hfac : ((m.factorial : ℝ) / ((2 * m).factorial : ℝ)) ≤ 1 / (m.factorial : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          exact_mod_cast (factorial_mul_factorial_le_factorial_add m m).trans_eq (by rw [two_mul])
        calc ∑ g ∈ Finset.range (m + 1), ‖genusMoment d g I * (pathSig γ.1 s t I : ℂ)‖
            = (∑ g ∈ Finset.range (m + 1), ‖genusMoment d g I‖) * |pathSig γ.1 s t I| := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun g _ ↦ by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ (2 ^ m * m.factorial : ℝ) * (V ^ (2 * m) / ((2 * m).factorial : ℝ)) :=
              mul_le_mul (sum_norm_genusMoment_le d I)
                (by simpa [hI] using abs_pathSig_le_factorial_any γ.contDiff_one s t I)
                (abs_nonneg _) (by positivity)
          _ = (2 * V ^ 2) ^ m * ((m.factorial : ℝ) / ((2 * m).factorial : ℝ)) := by
              rw [mul_pow, pow_mul]; ring
          _ ≤ (2 * V ^ 2) ^ m * (1 / (m.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left hfac (by positivity)
          _ = (2 * V ^ 2) ^ m / (m.factorial : ℝ) := by ring
      · have hne : ¬ Even I.length := Nat.not_even_iff_odd.mpr hodd
        simp only [hne, ↓reduceIte]
        exact (Finset.sum_eq_zero fun g _ ↦ by simp [genusMoment_odd hodd]).le
    have hmaj : Summable (fun I : List (Fin d) ↦
        if Even I.length then (2 * V ^ 2) ^ (I.length / 2) / ((I.length / 2).factorial : ℝ)
        else 0) := by
      rw [← (listSigmaEquiv d).summable_iff]
      refine (summable_sigma_of_nonneg (fun p ↦ by
        dsimp only [Function.comp_def]; split_ifs <;> positivity)).mpr
        ⟨fun _ ↦ Summable.of_finite, ?_⟩
      refine Summable.even_add_odd ?_ ?_
      · have h := Real.summable_pow_div_factorial (2 * (d : ℝ) ^ 2 * V ^ 2)
        refine h.congr fun m ↦ ?_
        have hev : Even (2 * m) := ⟨m, by omega⟩
        simp [listSigmaEquiv_apply, List.length_ofFn, hev,
          Nat.mul_div_right m (by omega : 0 < 2), Finset.sum_const, pow_mul, mul_pow]
        ring
      · have h0 : (fun m : ℕ ↦ ∑' f : Fin (2 * m + 1) → Fin d,
            ((fun I : List (Fin d) ↦
              if Even I.length then (2 * V ^ 2) ^ (I.length / 2) / ((I.length / 2).factorial : ℝ)
              else 0) ∘ listSigmaEquiv d) ⟨2 * m + 1, f⟩) = 0 := funext fun m ↦ by
          have hne : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
          simp [listSigmaEquiv_apply, List.length_ofFn, hne]
        rw [h0]
        exact summable_zero
    exact Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun I ↦ by simpa [e] using hinner I) hmaj

/-- **Exact $1/N^2$ genus expansion of the finite-$N$ Wilson line (`\label{thm:genus-g}`,
`\label{eq:1overN-path-dev}`)**: for every $N \ge 1$ and smooth path $\gamma$,
$\frac{1}{N}\langle \mathrm{tr}\, U(\gamma; s, t) \rangle =
\sum_{g=0}^\infty N^{-2g}\,\mathcal{W}_g(\gamma; s, t)$. -/
theorem finiteNWilsonLine_eq_tsum_genus {d N : ℕ} (hN : 1 ≤ N)
    (γ : SmoothPath d) (s t : ℝ) :
    finiteNWilsonLine d N γ s t =
      ∑' g : ℕ, (1 / (N : ℂ)) ^ (2 * g) * genusWilsonLine d g γ s t := by
  have : NeZero N := ⟨by omega⟩
  have hinv_le : (1 / (N : ℝ)) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) (by positivity)
  let F : List (Fin d) → ℕ → ℂ := fun I g ↦
    (1 / (N : ℂ)) ^ (2 * g) * (genusMoment d g I * (pathSig γ.1 s t I : ℂ))
  have hF_norm : Summable (fun p : List (Fin d) × ℕ ↦ ‖F p.1 p.2‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨I, g⟩ ↦ ?_)
      (summable_norm_genus_double d γ s t)
    dsimp only [F]
    rw [norm_mul, norm_pow, norm_div, norm_one, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hinv_le)
      (norm_nonneg _)).trans_eq (one_mul _)
  have hF_sum : Summable (Function.uncurry F) := hF_norm.of_norm
  have hlhs : finiteNWilsonLine d N γ s t = ∑' I : List (Fin d), ∑' g : ℕ, F I g := by
    rw [← (hasSum_finiteNWilsonLine_signature_list (N := N) γ s t).tsum_eq]
    refine tsum_congr fun I ↦ ?_
    have hts : (∑' g : ℕ, F I g) =
        ∑ g ∈ Finset.range (I.length / 2 + 1), F I g :=
      tsum_eq_sum fun g hg ↦ by
        rw [Finset.mem_range, not_lt] at hg
        simp [F, genusMoment_eq_zero_of_gt d (g := g) I (by omega)]
    rw [hts, gueMomentFinN_eq_sum_genusMoment, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    dsimp only [F]; ring
  have hrhs : (∑' g : ℕ, (1 / (N : ℂ)) ^ (2 * g) * genusWilsonLine d g γ s t) =
      ∑' g : ℕ, ∑' I : List (Fin d), F I g := by
    refine tsum_congr fun g ↦ ?_
    rw [genusWilsonLine_def, evSeries_def, ← tsum_mul_left]
    refine tsum_congr fun I ↦ ?_
    simp [F, genusMGF_wordCoeff]
  rw [hlhs, hrhs]
  exact hF_sum.tsum_comm.symm

/-- **$O(N^{-2(G+1)})$ asymptotic remainder bound for the genus expansion of
`finiteNWilsonLine`**: for every truncation genus $G \ge 0$, there exists $C \ge 0$ (independent
of $N$) such that for all $N \ge 1$,
$\bigl\|\frac{1}{N}\langle \mathrm{tr}\, U(\gamma; s, t) \rangle -
\sum_{g=0}^G N^{-2g}\,\mathcal{W}_g(\gamma; s, t)\bigr\| \le C\,N^{-2(G+1)}$. -/
theorem exists_norm_finiteNWilsonLine_sub_range_le (d G : ℕ) (γ : SmoothPath d) (s t : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      ‖finiteNWilsonLine d N γ s t -
          ∑ g ∈ Finset.range (G + 1), (1 / (N : ℂ)) ^ (2 * g) * genusWilsonLine d g γ s t‖ ≤
        C / (N : ℝ) ^ (2 * (G + 1)) := by
  have hdbl := summable_norm_genus_double d γ s t
  have hswap : Summable (fun p : ℕ × List (Fin d) ↦
      ‖genusMoment d p.1 p.2 * (pathSig γ.1 s t p.2 : ℂ)‖) :=
    (Equiv.prodComm ℕ (List (Fin d))).summable_iff.mpr hdbl
  have hgenus_norm : Summable (fun g : ℕ ↦ ‖genusWilsonLine d g γ s t‖) := by
    have houter : Summable (fun g : ℕ ↦
        ∑' I : List (Fin d), ‖genusMoment d g I * (pathSig γ.1 s t I : ℂ)‖) :=
      ((Equiv.sigmaEquivProd ℕ (List (Fin d))).summable_iff.mpr hswap |>
        (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mp).2
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun g ↦ ?_) houter
    rw [genusWilsonLine_def, evSeries_def]
    simpa only [genusMGF_wordCoeff] using norm_tsum_le_tsum_norm
      (summable_norm_evSeries (hasExpGrowth_genusMGF d g) γ.contDiff_one s t)
  refine ⟨∑' g : ℕ, ‖genusWilsonLine d g γ s t‖, tsum_nonneg fun _ ↦ norm_nonneg _, fun N hN ↦ ?_⟩
  have hinv_le : (1 / (N : ℝ)) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN) (by positivity)
  have hsum_N : Summable (fun g : ℕ ↦ (1 / (N : ℂ)) ^ (2 * g) * genusWilsonLine d g γ s t) := by
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun g ↦ ?_) hgenus_norm).of_norm
    rw [norm_mul, norm_pow, norm_div, norm_one, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hinv_le)
      (norm_nonneg _)).trans_eq (one_mul _)
  rw [finiteNWilsonLine_eq_tsum_genus hN γ s t,
    ← hsum_N.sum_add_tsum_nat_add (G + 1), add_sub_cancel_left]
  have hfactor : (∑' g : ℕ, (1 / (N : ℂ)) ^ (2 * (g + (G + 1))) *
        genusWilsonLine d (g + (G + 1)) γ s t) =
      (1 / (N : ℂ)) ^ (2 * (G + 1)) *
        ∑' g : ℕ, (1 / (N : ℂ)) ^ (2 * g) * genusWilsonLine d (g + (G + 1)) γ s t := by
    rw [← tsum_mul_left]
    refine tsum_congr fun g ↦ ?_
    rw [show 2 * (g + (G + 1)) = 2 * (G + 1) + 2 * g by omega, pow_add, mul_assoc]
  rw [hfactor, norm_mul, norm_pow, norm_div, norm_one, Complex.norm_natCast, _root_.one_div_pow,
    one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have htail_norm : Summable (fun g : ℕ ↦
      ‖(1 / (N : ℂ)) ^ (2 * g) * genusWilsonLine d (g + (G + 1)) γ s t‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun g ↦ ?_)
      ((summable_nat_add_iff (G + 1)).mpr hgenus_norm)
    rw [norm_mul, norm_pow, norm_div, norm_one, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hinv_le)
      (norm_nonneg _)).trans_eq (one_mul _)
  calc ‖∑' g : ℕ, (1 / (N : ℂ)) ^ (2 * g) * genusWilsonLine d (g + (G + 1)) γ s t‖
      ≤ ∑' g : ℕ, ‖(1 / (N : ℂ)) ^ (2 * g) * genusWilsonLine d (g + (G + 1)) γ s t‖ :=
        norm_tsum_le_tsum_norm htail_norm
    _ ≤ ∑' g : ℕ, ‖genusWilsonLine d (g + (G + 1)) γ s t‖ := by
        refine htail_norm.tsum_le_tsum (fun g ↦ ?_)
          ((summable_nat_add_iff (G + 1)).mpr hgenus_norm)
        rw [norm_mul, norm_pow, norm_div, norm_one, Complex.norm_natCast]
        exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hinv_le)
          (norm_nonneg _)).trans_eq (one_mul _)
    _ ≤ ∑' g : ℕ, ‖genusWilsonLine d g γ s t‖ := by
        rw [← hgenus_norm.sum_add_tsum_nat_add (G + 1)]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

end LargeNAndGenusExpansion

/-! ### 5. Explicit $2n$-Simplex Expansion of `genusWilsonLine` -/

section GenusSimplexExpansion

private lemma genusMoment_ofFn {d g n : ℕ} (f : Fin (2 * n) → Fin d) :
    genusMoment d g (List.ofFn f) = (-1 : ℂ) ^ n *
      ∑ π ∈ Finset.univ.filter (fun π : PerfectMatching (Fin (2 * n)) ↦ pairGenus π = g),
        if (∀ k : Fin (2 * n), f (π.val k) = f k) then (1 : ℂ) else 0 := by
  rw [genusMoment_even (List.ofFn f) (List.length_ofFn (f := f))]
  congr 2
  have hflt : (Finset.univ.filter fun π : PerfectMatching (Fin (2 * n)) ↦
      pairGenus π = g ∧
        IsColorMatched (fun i ↦ (List.ofFn f).get (finCongr List.length_ofFn.symm i)) π) =
      (Finset.univ.filter fun π : PerfectMatching (Fin (2 * n)) ↦ pairGenus π = g).filter
        fun π ↦ ∀ k : Fin (2 * n), f (π.val k) = f k := by
    ext π
    simp [Finset.mem_filter, isColorMatched_iff]
  rw [Finset.card_eq_sum_ones, hflt, Finset.sum_filter]
  simp

private lemma degree_two_mul_genusWilsonLine_eq_simplex {d g n : ℕ} (γ : SmoothPath d)
    {s t : ℝ} (hst : s ≤ t) :
    (∑ f : Fin (2 * n) → Fin d,
      genusMoment d g (List.ofFn f) * (pathSig γ.1 s t (List.ofFn f) : ℂ)) =
      (-1 : ℂ) ^ n * ∑ π ∈ Finset.univ.filter
          (fun π : PerfectMatching (Fin (2 * n)) ↦ pairGenus π = g),
        ((∫ u in simplexSet (2 * n) s t,
          ∏ k ∈ Finset.univ.filter (fun k : Fin (2 * n) ↦ k < π.val k),
            inner ℝ (deriv γ.1 (u k)) (deriv γ.1 (u (π.val k))) : ℝ) : ℂ) := by
  simp_rw [genusMoment_ofFn, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hreal : (∑ f : Fin (2 * n) → Fin d,
      (if ∀ k : Fin (2 * n), f (π.val k) = f k then (1 : ℂ) else 0) *
        (pathSig γ.1 s t (List.ofFn f) : ℂ)) =
      ((∑ f : Fin (2 * n) → Fin d,
        if ∀ k : Fin (2 * n), f (π.val k) = f k then pathSig γ.1 s t (List.ofFn f) else 0 : ℝ) :
        ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hreal]
  congr 1
  have hcast : ∀ (f : Fin (2 * n) → Fin d) (m : ℕ) (hm : m = 2 * n) (h : Fin m → Fin d)
      (hh : ∀ k : Fin m, h k = f ⟨k.1, hm ▸ k.2⟩),
      (∫ u in simplexSet m s t, ∏ k : Fin m, deriv γ.1 (u k) (h k)) =
        ∫ u in simplexSet (2 * n) s t, ∏ k : Fin (2 * n), deriv γ.1 (u k) (f k) := by
    rintro f _ rfl h hh
    exact setIntegral_congr_fun (measurableSet_simplexSet (2 * n) s t) fun u _ ↦
      Finset.prod_congr rfl fun k _ ↦ by rw [hh k]
  have hite : ∀ f : Fin (2 * n) → Fin d,
      (if ∀ k : Fin (2 * n), f (π.val k) = f k then pathSig γ.1 s t (List.ofFn f) else 0) =
        ∫ u in simplexSet (2 * n) s t, if ∀ k : Fin (2 * n), f (π.val k) = f k then
          ∏ k : Fin (2 * n), deriv γ.1 (u k) (f k) else 0 := fun f ↦ by
    rw [pathSig_eq_simplexIntegral γ.contDiff_one hst (List.ofFn f),
      hcast f _ List.length_ofFn (fun k ↦ (List.ofFn f).get k) fun k ↦ by
        simp only [List.get_eq_getElem, List.getElem_ofFn]]
    split_ifs <;> simp
  have hint : ∀ f : Fin (2 * n) → Fin d, IntegrableOn (fun u : Fin (2 * n) → ℝ ↦
      if ∀ k : Fin (2 * n), f (π.val k) = f k then
        ∏ k : Fin (2 * n), deriv γ.1 (u k) (f k) else 0) (simplexSet (2 * n) s t) := fun f ↦ by
    by_cases hinv : ∀ k : Fin (2 * n), f (π.val k) = f k
    · simp only [ite_eq_left_iff.mpr fun h ↦ False.elim (h hinv)]
      exact ((continuous_finsetProd _ fun k _ ↦
          (continuous_coord_deriv γ.contDiff_one (f k)).comp
            (continuous_apply k)).continuousOn.integrableOn_compact
          (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := s) (b := t))).mono_set
        fun u hu k _ ↦ ⟨(hu.1 k).1.le, (hu.1 k).2.le⟩
    · simp [hinv]
  simp_rw [hite]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun f _ ↦ hint f]
  exact setIntegral_congr_fun (measurableSet_simplexSet (2 * n) s t) fun u _ ↦
    sum_colourMatched_prod π (fun k ↦ deriv γ.1 (u k))

/-- **Explicit $2n$-simplex integral expansion of `genusWilsonLine` (`\label{thm:genus-g}`,
`\label{eq:genus-g}`)**: for every genus $g \ge 0$, smooth path $\gamma$, and $s \le t$,
$\mathcal{W}_g(\gamma; s, t) = \sum_{n=0}^\infty (-1)^n \sum_{\pi \in \mathrm{Pair}_g(2n)}
\int_{\Delta_{2n}[s, t]} \prod_{k < \pi(k)}
\langle \dot{\gamma}(u_k), \dot{\gamma}(u_{\pi(k)}) \rangle\,\mathrm{d}u$. -/
theorem hasSum_genusWilsonLine_simplex (d g : ℕ) (γ : SmoothPath d) {s t : ℝ} (hst : s ≤ t) :
    HasSum (fun n : ℕ ↦
      (-1 : ℂ) ^ n * ∑ π ∈ Finset.univ.filter
          (fun π : PerfectMatching (Fin (2 * n)) ↦ pairGenus π = g),
        ((∫ u in simplexSet (2 * n) s t,
          ∏ k ∈ Finset.univ.filter (fun k : Fin (2 * n) ↦ k < π.val k),
            inner ℝ (deriv γ.1 (u k)) (deriv γ.1 (u (π.val k))) : ℝ) : ℂ))
      (genusWilsonLine d g γ s t) := by
  have hs_sigma : Summable (fun p : Σ m : ℕ, (Fin m → Fin d) ↦
      wordCoeff (genusMGF d g) (listSigmaEquiv d p) *
        (pathSig γ.1 s t (listSigmaEquiv d p) : ℂ)) :=
    (listSigmaEquiv d).summable_iff.mpr
      (summable_evSeries (hasExpGrowth_genusMGF d g) γ.contDiff_one s t)
  have hsum_deg : HasSum (fun m : ℕ ↦ ∑ f : Fin m → Fin d,
      genusMoment d g (List.ofFn f) * (pathSig γ.1 s t (List.ofFn f) : ℂ))
      (genusWilsonLine d g γ s t) := by
    rw [show genusWilsonLine d g γ s t = ∑' m : ℕ, ∑' f : Fin m → Fin d,
        wordCoeff (genusMGF d g) (List.ofFn f) * (pathSig γ.1 s t (List.ofFn f) : ℂ) from by
      rw [genusWilsonLine_def, evSeries_def, ← (listSigmaEquiv d).tsum_eq]
      exact hs_sigma.tsum_sigma' fun _ ↦ Summable.of_finite]
    exact hs_sigma.sigma.hasSum.congr_fun fun m ↦ by simp [genusMGF_wordCoeff]
  have heven : HasSum (fun n : ℕ ↦ ∑ f : Fin (2 * n) → Fin d,
      genusMoment d g (List.ofFn f) * (pathSig γ.1 s t (List.ofFn f) : ℂ))
      (genusWilsonLine d g γ s t) := by
    refine (Function.Injective.hasSum_iff (f := fun m : ℕ ↦ ∑ f : Fin m → Fin d,
        genusMoment d g (List.ofFn f) * (pathSig γ.1 s t (List.ofFn f) : ℂ))
        (g := fun n : ℕ ↦ 2 * n) (fun _ _ h ↦ by dsimp at h; omega) ?_).mpr hsum_deg
    intro m hm
    rcases Nat.even_or_odd m with ⟨n, rfl⟩ | hodd
    · exact (hm ⟨n, by ring⟩).elim
    · exact Finset.sum_eq_zero fun f _ ↦ by
        rw [genusMoment_odd (by simpa [List.length_ofFn] using hodd), zero_mul]
  simpa only [← degree_two_mul_genusWilsonLine_eq_simplex γ hst] using heven

end GenusSimplexExpansion

/-! ### 6. Large-$N$ Convergence of the Connected Two-Point Observable -/

section TwoPointLimit

private lemma two_pow_mul_factorial_div_le (n k m : ℕ) (h : n + k = 2 * m) :
    (2 : ℝ) ^ m * (m.factorial : ℝ) / ((n.factorial : ℝ) * (k.factorial : ℝ)) ≤
      ((4 : ℝ) ^ n / ((n / 2).factorial : ℝ)) * ((4 : ℝ) ^ k / ((k / 2).factorial : ℝ)) := by
  have hchoose : (n + k).factorial ≤ 2 ^ (n + k) * (n.factorial * k.factorial) := by
    rw [← Nat.add_choose_mul_factorial_mul_factorial n k, mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow (n + k) k)
  have hhalf_le : (n / 2).factorial * (k / 2).factorial ≤ m.factorial :=
    (factorial_mul_factorial_le_factorial_add (n / 2) (k / 2)).trans
      (Nat.factorial_le (by omega))
  have hprod_nat : m.factorial * ((n / 2).factorial * (k / 2).factorial) ≤
      4 ^ m * (n.factorial * k.factorial) := by
    calc m.factorial * ((n / 2).factorial * (k / 2).factorial)
        ≤ m.factorial * m.factorial := Nat.mul_le_mul_left _ hhalf_le
      _ ≤ (m + m).factorial := factorial_mul_factorial_le_factorial_add m m
      _ = (n + k).factorial := by rw [← two_mul, h]
      _ ≤ 2 ^ (n + k) * (n.factorial * k.factorial) := hchoose
      _ = 4 ^ m * (n.factorial * k.factorial) := by
          rw [h, pow_mul]; norm_num
  have h8le16 : (2 : ℝ) ^ m * (4 : ℝ) ^ m ≤ (4 : ℝ) ^ n * (4 : ℝ) ^ k := by
    rw [← mul_pow, ← pow_add, h, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (2 * 4 : ℝ) ≤ 4 ^ 2) m
  have hprod_real : (m.factorial : ℝ) * (((n / 2).factorial : ℝ) * ((k / 2).factorial : ℝ)) ≤
      (4 : ℝ) ^ m * ((n.factorial : ℝ) * (k.factorial : ℝ)) := by
    exact_mod_cast hprod_nat
  rw [← mul_div_mul_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (2 : ℝ) ^ m * (m.factorial : ℝ) * (((n / 2).factorial : ℝ) * ((k / 2).factorial : ℝ))
      = (2 : ℝ) ^ m *
          ((m.factorial : ℝ) * (((n / 2).factorial : ℝ) * ((k / 2).factorial : ℝ))) := by ring
    _ ≤ (2 : ℝ) ^ m * ((4 : ℝ) ^ m * ((n.factorial : ℝ) * (k.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left hprod_real (by positivity)
    _ = ((2 : ℝ) ^ m * (4 : ℝ) ^ m) * ((n.factorial : ℝ) * (k.factorial : ℝ)) := by ring
    _ ≤ ((4 : ℝ) ^ n * (4 : ℝ) ^ k) * ((n.factorial : ℝ) * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right h8le16 (by positivity)

/-- **Large-$N$ convergence of the finite-$N$ connected two-point observable (`\label{eq:W2-def}`,
`\label{eq:W02-signature-expansion}`)**:
$\lim_{N \to \infty} N^2 \langle \frac{1}{N}\mathrm{tr}\,U_{a,b} ;
\frac{1}{N}\mathrm{tr}\,U_{c,e} \rangle_{\mathrm{c}} =
\mathcal{W}_{0,2}(\gamma; a, b; c, e)$. -/
theorem tendsto_finiteNTwoPoint (d : ℕ) (γ : SmoothPath d) (a b c e : ℝ) :
    Tendsto (fun N : ℕ ↦ finiteNTwoPoint d N γ a b c e) atTop
      (𝓝 (planarTwoPoint d γ a b c e)) := by
  let V₁ : ℝ := ∫ u in min a b..max a b, ‖deriv γ.1 u‖
  let V₂ : ℝ := ∫ u in min c e..max c e, ‖deriv γ.1 u‖
  have hV₁ : 0 ≤ V₁ := intervalIntegral.integral_nonneg min_le_max fun _ _ ↦ norm_nonneg _
  have hV₂ : 0 ≤ V₂ := intervalIntegral.integral_nonneg min_le_max fun _ _ ↦ norm_nonneg _
  let F : ℕ → List (Fin d) × List (Fin d) → ℂ := fun N p ↦
    gueConnMomentFinN d N p.1 p.2 * (pathSig γ.1 a b p.1 : ℂ) * (pathSig γ.1 c e p.2 : ℂ)
  let G : List (Fin d) × List (Fin d) → ℂ := fun p ↦
    planarConnMoment d p.1 p.2 * (pathSig γ.1 a b p.1 : ℂ) * (pathSig γ.1 c e p.2 : ℂ)
  let b₁ : List (Fin d) → ℝ := fun I ↦ (4 * V₁) ^ I.length / ((I.length / 2).factorial : ℝ)
  let b₂ : List (Fin d) → ℝ := fun J ↦ (4 * V₂) ^ J.length / ((J.length / 2).factorial : ℝ)
  have hbound_sum : Summable (fun p : List (Fin d) × List (Fin d) ↦ b₁ p.1 * b₂ p.2) :=
    (summable_list_pow_div_factorial_half d (R := 4 * V₁) (by positivity)).mul_of_nonneg
      (summable_list_pow_div_factorial_half d (R := 4 * V₂) (by positivity))
      (fun _ ↦ by dsimp only [b₁]; positivity) (fun _ ↦ by dsimp only [b₂]; positivity)
  have hpt : ∀ p : List (Fin d) × List (Fin d), Tendsto (fun N : ℕ ↦ F N p) atTop (𝓝 (G p)) :=
    fun ⟨I, J⟩ ↦ by
      dsimp only [F, G]
      rw [planarConnMoment_def]
      exact ((tendsto_gueConnMomentFinN d I J).mul_const _).mul_const _
  have hdom : ∀ᶠ N in atTop, ∀ p : List (Fin d) × List (Fin d), ‖F N p‖ ≤ b₁ p.1 * b₂ p.2 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN ⟨I, J⟩
    have : NeZero N := ⟨by omega⟩
    dsimp only [F]
    rcases Nat.even_or_odd (I.length + J.length) with hev | hodd
    · let m := (I.length + J.length) / 2
      have hm : I.length + J.length = 2 * m := by obtain ⟨k, hk⟩ := hev; omega
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_eq_abs]
      calc ‖gueConnMomentFinN d N I J‖ * |pathSig γ.1 a b I| * |pathSig γ.1 c e J|
          ≤ (2 ^ m * (m.factorial : ℝ)) *
              (V₁ ^ I.length / (I.length.factorial : ℝ)) *
              (V₂ ^ J.length / (J.length.factorial : ℝ)) := by
            have hc := norm_gueConnMomentFinN_le hN I J
            have h1 := abs_pathSig_le_factorial_any γ.contDiff_one a b I
            have h2 := abs_pathSig_le_factorial_any γ.contDiff_one c e J
            gcongr
        _ = ((2 : ℝ) ^ m * (m.factorial : ℝ) /
                ((I.length.factorial : ℝ) * (J.length.factorial : ℝ))) *
              (V₁ ^ I.length * V₂ ^ J.length) := by ring
        _ ≤ (((4 : ℝ) ^ I.length / ((I.length / 2).factorial : ℝ)) *
                ((4 : ℝ) ^ J.length / ((J.length / 2).factorial : ℝ))) *
              (V₁ ^ I.length * V₂ ^ J.length) :=
            mul_le_mul_of_nonneg_right
              (two_pow_mul_factorial_div_le I.length J.length m hm) (by positivity)
        _ = b₁ I * b₂ J := by dsimp only [b₁, b₂]; rw [mul_pow, mul_pow]; ring
    · have hemp : IsEmpty (PerfectMatching (Fin I.length ⊕ Fin J.length)) :=
        TauCeti.isEmpty_perfectMatching_of_not_even
          (by simpa [Fintype.card_sum] using Nat.not_even_iff_odd.mpr hodd)
      have h0 : gueConnMomentFinN d N I J = 0 := by
        rw [gueConnMomentFinN_def, gueTwoTraceConnExp_eq_sum_bipartiteGenus,
          Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      rw [h0, zero_mul, zero_mul, norm_zero]
      dsimp only [b₁, b₂]; positivity
  have htend := tendsto_tsum_of_dominated_convergence hbound_sum hpt hdom
  rw [← planarTwoPoint_def] at htend
  refine htend.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have : NeZero N := ⟨by omega⟩
  exact (hasSum_finiteNTwoPoint_signature (N := N) γ a b c e).tsum_eq

end TwoPointLimit

end

end Papers.arxiv_2608_02861
