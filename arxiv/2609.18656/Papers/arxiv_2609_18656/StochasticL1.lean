module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wei Jiang, Zechao Li, Lijun Zhang,
"Revisiting Distributed Sign-Based Variance Reduction", arXiv:2609.18656 (v1),
https://arxiv.org/abs/2609.18656v1. Original paper copyright (c) 2026 Wei Jiang, Zechao Li, Lijun
Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2609_18656/README.md.
-/

public import Papers.arxiv_2609_18656.ProductMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Genuine Recursive Algorithm 1 (DVR-Sign) and the $\ell_1$ Convergence Guarantee

Constructs Algorithm 1 (DVR-Sign) recursively on the genuine product probability space directly from
`StochasticOracleProblem` and `Optimization.IsUnbiasedCompressor`, and proves Theorem 2
(`\label{thm:master}`, Eqs. (23)–(25)), Corollary 3 (`\label{cor:rate}`, Eqs. (26)–(27)), the
batch-size order (`\label{eq:batch}`, Eq. (B.14)), the accuracy horizon
(`\label{eq:stochastic-accuracy}` Eq. (B.15), `\label{eq:stochastic-horizon}` Eq. (B.16)), and
non-degenerate noisy instantiations from Sections 3.2–3.3, Section 4.1, and Appendices B.1–B.2 of
*Revisiting Distributed Sign-Based Variance Reduction* (`arXiv:2609.18656v1`), under standard Lean
axioms.

## Source correspondence
* `main_algorithm.tex` (Algorithm 1,
  Eqs. (16)–(19)): `DvrSignHist`, `dvrSignMeasure`, `dvrSignState`, `dvrSignX`, `dvrSignZ`.
* `main_stochastic.tex` & `appendix_general.tex` (Theorem 2,
  Corollary 3, Eqs. (23)–(27), Eqs. (B.1)–(B.16)): `dvrSign_tracking_init_le`,
  `dvrSign_tracking_step_le`, `dvrSign_averageError_le`, `dvrSign_descent_master`, `thm_master`,
  `dvrSignU1`, `dvrSignEta`, `dvrSignB0`, `cor_rate`, `cor_rate_bigO_bound`,
  `dvrSignB0_lower_bound`, `dvrSignB0_upper_bound`, `dvrSignAccuracyHorizon`,
  `dvrSignAccuracyHorizon_le`, `dvrSignAccuracyHorizon_le_of_a`,
  `dvrSignAccuracyHorizon_bigO_bound`, `cor_rate_le_eps`.

## Formalization notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2609_18656

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal RealInnerProductSpace

universe u v

/-! ### Private Auxiliary Lemmas -/
private lemma rpow_third_cubed {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hx]; norm_num

private lemma rpow_third_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 2 = x ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hx]; norm_num

private lemma batch_b_sq {c : ℝ} {K : ℕ} (hc : 0 ≤ c) :
    (c ^ (1 / 3 : ℝ) * (K : ℝ) ^ (1 / 6 : ℝ)) ^ 2 = c ^ (2 / 3 : ℝ) * (K : ℝ) ^ (1 / 3 : ℝ) := by
  rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul hc, ← Real.rpow_mul (Nat.cast_nonneg K)]; norm_num

/-! ### Product History Space, Measure, and Projections for Algorithm 1 (DVR-Sign) -/

/-- History sample space for Algorithm 1 (DVR-Sign) through step `t` (`0` = paper $t = 1$). -/
abbrev DvrSignHist (n B₀ : ℕ) (Ξ : Type u) (Ψ : Type v) : ℕ → Type (max u v)
  | 0 => InitSample n B₀ Ξ Ψ
  | t + 1 => DvrSignHist n B₀ Ξ Ψ t × StepSample n Ξ Ψ

section HistorySpace
variable {n B₀ d : ℕ} {Ξ : Type u} {Ψ : Type v}

/-- Prefix projection from `DvrSignHist n B₀ Ξ Ψ K` to `DvrSignHist n B₀ Ξ Ψ t` for `t ≤ K`. -/
def dvrSignProj : ∀ {t K : ℕ}, t ≤ K → DvrSignHist n B₀ Ξ Ψ K → DvrSignHist n B₀ Ξ Ψ t
  | 0, 0, _, ω => ω
  | _ + 1, 0, h, _ => absurd h (Nat.not_succ_le_zero _)
  | t, K + 1, h, ω =>
    if heq : t = K + 1 then heq ▸ ω
    else dvrSignProj (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)) ω.1

/-- `dvrSignProj` at equal horizons is the identity. -/
@[simp, grind =] theorem dvrSignProj_rfl {t : ℕ} (ω : DvrSignHist n B₀ Ξ Ψ t) :
    dvrSignProj (Nat.le_refl t) ω = ω := by
  cases t with | zero => rfl | succ _ => simp [dvrSignProj]

/-- Composition coherence of prefix projections `dvrSignProj`. -/
theorem dvrSignProj_comp {s t K : ℕ} (h1 : s ≤ t) (h2 : t ≤ K) (ω : DvrSignHist n B₀ Ξ Ψ K) :
    dvrSignProj h1 (dvrSignProj h2 ω) = dvrSignProj (h1.trans h2) ω := by
  induction K generalizing s t with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h2; obtain rfl := Nat.eq_zero_of_le_zero h1; rfl
  | succ K ih =>
    by_cases ht : t = K + 1
    · subst ht; simp [dvrSignProj_rfl]
    · have h2' : t ≤ K := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h2 ht)
      have hs : s ≠ K + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le (h1.trans h2'))
      simp only [dvrSignProj, ht, hs, ↓reduceDIte]; exact ih h1 h2' ω.1

variable [MeasurableSpace Ξ] [MeasurableSpace Ψ]

/-- Product measurable space on `DvrSignHist n B₀ Ξ Ψ t`. -/
instance instMeasurableSpaceDvrSignHist : (t : ℕ) → MeasurableSpace (DvrSignHist n B₀ Ξ Ψ t)
  | 0 => inferInstanceAs (MeasurableSpace (InitSample n B₀ Ξ Ψ))
  | t + 1 => @Prod.instMeasurableSpace _ _ (instMeasurableSpaceDvrSignHist t)
      (inferInstanceAs (MeasurableSpace (StepSample n Ξ Ψ)))

/-- Product probability measure on `DvrSignHist n B₀ Ξ Ψ t`. -/
def dvrSignMeasure (P : StochasticOracleProblem n d Ξ) (ν : Measure Ψ) (B₀ : ℕ) :
    (t : ℕ) → Measure (DvrSignHist n B₀ Ξ Ψ t)
  | 0 => initMeasure P ν B₀
  | t + 1 => (dvrSignMeasure P ν B₀ t).prod (stepMeasure P ν)

/-- Step-`0` evaluation of `dvrSignMeasure`. -/
theorem dvrSignMeasure_zero (P : StochasticOracleProblem n d Ξ) (ν : Measure Ψ) (B₀ : ℕ) :
    dvrSignMeasure P ν B₀ 0 = initMeasure P ν B₀ := by rfl
/-- Successor evaluation of `dvrSignMeasure`. -/
theorem dvrSignMeasure_succ (P : StochasticOracleProblem n d Ξ) (ν : Measure Ψ) (B₀ t : ℕ) :
    dvrSignMeasure P ν B₀ (t + 1) = (dvrSignMeasure P ν B₀ t).prod (stepMeasure P ν) := by rfl

/-- `dvrSignMeasure P ν B₀ t` is a probability measure whenever `ν` is a probability measure. -/
instance instIsProbabilityMeasureDvrSignMeasure (P : StochasticOracleProblem n d Ξ) (ν : Measure Ψ)
    [IsProbabilityMeasure ν] (B₀ : ℕ) : (t : ℕ) → IsProbabilityMeasure (dvrSignMeasure P ν B₀ t)
  | 0 => by rw [dvrSignMeasure_zero]; exact instIsProbabilityMeasureInitMeasure P ν B₀
  | t + 1 => by
    have := instIsProbabilityMeasureDvrSignMeasure P ν B₀ t
    rw [dvrSignMeasure_succ]; exact Measure.prod.instIsProbabilityMeasure _ _

/-- Every prefix projection `dvrSignProj` is measure-preserving between `dvrSignMeasure`s. -/
theorem measurePreserving_dvrSignProj (P : StochasticOracleProblem n d Ξ) (ν : Measure Ψ)
    [IsProbabilityMeasure ν] {t K : ℕ} (h : t ≤ K) :
    MeasurePreserving (dvrSignProj (n := n) (B₀ := B₀) (Ξ := Ξ) (Ψ := Ψ) h)
      (dvrSignMeasure P ν B₀ K) (dvrSignMeasure P ν B₀ t) := by
  induction K generalizing t with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; exact MeasurePreserving.id _
  | succ K ih =>
    by_cases ht : t = K + 1
    · subst ht
      rw [show dvrSignProj (n := n) (B₀ := B₀) (Ξ := Ξ) (Ψ := Ψ) h = id from
        funext fun ω ↦ dvrSignProj_rfl ω]
      exact MeasurePreserving.id _
    · have h' : t ≤ K := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h ht)
      rw [dvrSignMeasure_succ, show dvrSignProj (n := n) (B₀ := B₀) (Ξ := Ξ) (Ψ := Ψ) h =
          dvrSignProj h' ∘ Prod.fst from
        funext fun ω ↦ by simp only [dvrSignProj, ht, ↓reduceDIte, Function.comp_apply]]
      exact (ih h').comp MeasureTheory.measurePreserving_fst
end HistorySpace

/-! ### Genuine Recursive Algorithm 1 (DVR-Sign) Iterates and $L^2$ Bounds -/

section AlgorithmDefs
variable {n B₀ d : ℕ} {Ξ : Type u} {Ψ : Type v} [MeasurableSpace Ξ]
  (P : StochasticOracleProblem n d Ξ)
  (Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (x₁ : EuclideanSpace ℝ (Fin d)) (η β : ℝ)

/-- Genuine recursive state $(x_t, z_t)$ of Algorithm 1 (DVR-Sign,
Eqs. (16)–(19)) on the product history space `DvrSignHist n B₀ Ξ Ψ t`. -/
def dvrSignState :
    (t : ℕ) → DvrSignHist n B₀ Ξ Ψ t → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0, ω₀ => (x₁, initTracker P Q x₁ ω₀)
  | t + 1, (ω, ξψ) =>
    let st := dvrSignState t ω
    let xCurr := st.1 - η • signVec st.2
    (xCurr, (1 - β) • st.2 +
      (n : ℝ)⁻¹ • ∑ j : Fin n, Q (ξψ j).2 (workerIncrement P β j xCurr st.1 (ξψ j).1))

/-- Model iterate $x_t$ of Algorithm 1 (DVR-Sign). -/
def dvrSignX (t : ℕ) (ω : DvrSignHist n B₀ Ξ Ψ t) : EuclideanSpace ℝ (Fin d) :=
  (dvrSignState P Q x₁ η β t ω).1
/-- Defining formula for `dvrSignX`. -/
theorem dvrSignX_def (t : ℕ) : dvrSignX (B₀ := B₀) P Q x₁ η β t =
    fun ω : DvrSignHist n B₀ Ξ Ψ t ↦ (dvrSignState P Q x₁ η β t ω).1 := by rfl
/-- Pointwise evaluation of `dvrSignX`. -/
@[simp, grind =] theorem dvrSignX_apply (t : ℕ) (ω : DvrSignHist n B₀ Ξ Ψ t) :
    dvrSignX P Q x₁ η β t ω = (dvrSignState P Q x₁ η β t ω).1 := by rfl

/-- Server gradient tracker $z_t$ of Algorithm 1 (DVR-Sign). -/
def dvrSignZ (t : ℕ) (ω : DvrSignHist n B₀ Ξ Ψ t) : EuclideanSpace ℝ (Fin d) :=
  (dvrSignState P Q x₁ η β t ω).2
/-- Defining formula for `dvrSignZ`. -/
theorem dvrSignZ_def (t : ℕ) : dvrSignZ (B₀ := B₀) P Q x₁ η β t =
    fun ω : DvrSignHist n B₀ Ξ Ψ t ↦ (dvrSignState P Q x₁ η β t ω).2 := by rfl
/-- Pointwise evaluation of `dvrSignZ`. -/
@[simp, grind =] theorem dvrSignZ_apply (t : ℕ) (ω : DvrSignHist n B₀ Ξ Ψ t) :
    dvrSignZ P Q x₁ η β t ω = (dvrSignState P Q x₁ η β t ω).2 := by rfl

/-- Step-`0` model iterate equals `x₁`. -/
theorem dvrSignX_zero (ω₀ : InitSample n B₀ Ξ Ψ) : dvrSignX P Q x₁ η β 0 ω₀ = x₁ := by rfl
/-- Successor model iterate $x_{t+1} = x_t - \eta\,\mathrm{Sign}(z_t)$. -/
theorem dvrSignX_succ (t : ℕ) (p : DvrSignHist n B₀ Ξ Ψ t × StepSample n Ξ Ψ) :
    dvrSignX P Q x₁ η β (t + 1) p =
      dvrSignX P Q x₁ η β t p.1 - η • signVec (dvrSignZ P Q x₁ η β t p.1) := by rfl
/-- Step-`0` server tracker equals `initTracker P Q x₁`. -/
theorem dvrSignZ_zero (ω₀ : InitSample n B₀ Ξ Ψ) :
    dvrSignZ P Q x₁ η β 0 ω₀ = initTracker P Q x₁ ω₀ := by rfl
/-- Successor server tracker recursion (Eq. (17)). -/
theorem dvrSignZ_succ (t : ℕ) (p : DvrSignHist n B₀ Ξ Ψ t × StepSample n Ξ Ψ) :
    dvrSignZ P Q x₁ η β (t + 1) p = (1 - β) • dvrSignZ P Q x₁ η β t p.1 +
      (n : ℝ)⁻¹ • ∑ j : Fin n, Q (p.2 j).2 (workerIncrement P β j
        (dvrSignX P Q x₁ η β t p.1 - η • signVec (dvrSignZ P Q x₁ η β t p.1))
        (dvrSignX P Q x₁ η β t p.1) (p.2 j).1) := by rfl

/-- Server tracking error $e_t = z_t - \nabla f(x_t)$ of Algorithm 1 (DVR-Sign). -/
def dvrSignErr (t : ℕ) (ω : DvrSignHist n B₀ Ξ Ψ t) : EuclideanSpace ℝ (Fin d) :=
  dvrSignZ P Q x₁ η β t ω - distGrad P.gradF (dvrSignX P Q x₁ η β t ω)
/-- Defining formula for `dvrSignErr`. -/
theorem dvrSignErr_def (t : ℕ) : dvrSignErr (B₀ := B₀) P Q x₁ η β t =
    fun ω : DvrSignHist n B₀ Ξ Ψ t ↦
      dvrSignZ P Q x₁ η β t ω - distGrad P.gradF (dvrSignX P Q x₁ η β t ω) := by rfl
/-- Pointwise evaluation of `dvrSignErr`. -/
@[simp, grind =] theorem dvrSignErr_apply (t : ℕ) (ω : DvrSignHist n B₀ Ξ Ψ t) :
    dvrSignErr P Q x₁ η β t ω =
      dvrSignZ P Q x₁ η β t ω - distGrad P.gradF (dvrSignX P Q x₁ η β t ω) := by rfl

/-- Horizon-`K` lifted iterate $x_t$ on `DvrSignHist n B₀ Ξ Ψ K`. -/
def dvrSignXAt (K : ℕ) (t : Fin K) (ω : DvrSignHist n B₀ Ξ Ψ K) : EuclideanSpace ℝ (Fin d) :=
  dvrSignX P Q x₁ η β t.1 (dvrSignProj t.2.le ω)
/-- Defining formula for `dvrSignXAt`. -/
theorem dvrSignXAt_def (K : ℕ) (t : Fin K) : dvrSignXAt (B₀ := B₀) P Q x₁ η β K t =
    fun ω : DvrSignHist n B₀ Ξ Ψ K ↦ dvrSignX P Q x₁ η β t.1 (dvrSignProj t.2.le ω) := by rfl
/-- Pointwise evaluation of `dvrSignXAt`. -/
@[simp, grind =] theorem dvrSignXAt_apply (K : ℕ) (t : Fin K) (ω : DvrSignHist n B₀ Ξ Ψ K) :
    dvrSignXAt P Q x₁ η β K t ω = dvrSignX P Q x₁ η β t.1 (dvrSignProj t.2.le ω) := by rfl

variable [MeasurableSpace Ψ] (ν : Measure Ψ) (B₀ : ℕ)

/-- Mean-squared tracking error $E_t = \mathbb{E}\|z_t - \nabla f(x_t)\|_2^2$ (`0` = $E_1$). -/
def dvrSignE (t : ℕ) : ℝ := ∫ ω, ‖dvrSignErr P Q x₁ η β t ω‖ ^ 2 ∂(dvrSignMeasure P ν B₀ t)
/-- Defining formula for `dvrSignE`. -/
theorem dvrSignE_def (t : ℕ) : dvrSignE P Q x₁ η β ν B₀ t =
    ∫ ω, ‖dvrSignErr P Q x₁ η β t ω‖ ^ 2 ∂(dvrSignMeasure P ν B₀ t) := by rfl
/-- Nonnegativity of `dvrSignE`. -/
theorem dvrSignE_nonneg (t : ℕ) : 0 ≤ dvrSignE P Q x₁ η β ν B₀ t :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Time-averaged mean-squared tracking error $\overline{E}_K = \frac{1}{K}\sum_{t=0}^{K-1} E_t$. -/
def dvrSignAvgE (K : ℕ) : ℝ := (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, dvrSignE P Q x₁ η β ν B₀ t
/-- Defining formula for `dvrSignAvgE`. -/
theorem dvrSignAvgE_def (K : ℕ) : dvrSignAvgE P Q x₁ η β ν B₀ K =
    (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, dvrSignE P Q x₁ η β ν B₀ t := by rfl
/-- Nonnegativity of `dvrSignAvgE`. -/
theorem dvrSignAvgE_nonneg (K : ℕ) : 0 ≤ dvrSignAvgE P Q x₁ η β ν B₀ K :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg K))
    (Finset.sum_nonneg fun t _ ↦ dvrSignE_nonneg P Q x₁ η β ν B₀ t)
end AlgorithmDefs

/-! ### Theorem 2 (`\label{thm:master}`,
  Eqs. (23)–(25)): Tracking Recursion and Master $\ell_1$ Bound -/

section MomentAndMaster
variable {n B₀ d : ℕ} {Ξ : Type u} {Ψ : Type v} [MeasurableSpace Ξ] [MeasurableSpace Ψ]
  {P : StochasticOracleProblem n d Ξ}
  {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ν : Measure Ψ} [IsProbabilityMeasure ν] {ω : ℝ}
  (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
  (hQ_meas : StronglyMeasurable (Function.uncurry Q)) (x₁ : EuclideanSpace ℝ (Fin d))
include hQ hQ_meas

private lemma memLp_dvrSignX_and_Z (η β : ℝ) (t : ℕ) :
    MemLp (dvrSignX P Q x₁ η β t) 2 (dvrSignMeasure P ν B₀ t) ∧
      MemLp (dvrSignZ P Q x₁ η β t) 2 (dvrSignMeasure P ν B₀ t) := by
  induction t with
  | zero =>
    rw [dvrSignMeasure_zero,
      show dvrSignX (B₀ := B₀) P Q x₁ η β 0 = fun _ ↦ x₁ from funext (dvrSignX_zero P Q x₁ η β),
      show dvrSignZ (B₀ := B₀) P Q x₁ η β 0 = initTracker P Q x₁ from
        funext (dvrSignZ_zero P Q x₁ η β)]
    exact ⟨memLp_const x₁, memLp_initTracker (B₀ := B₀) P hQ hQ_meas x₁⟩
  | succ t ih =>
    let xNext : DvrSignHist n B₀ Ξ Ψ t → EuclideanSpace ℝ (Fin d) :=
      fun a ↦ dvrSignX P Q x₁ η β t a - η • signVec (dvrSignZ P Q x₁ η β t a)
    have hxNext : MemLp xNext 2 (dvrSignMeasure P ν B₀ t) :=
      ih.1.sub ((memLp_signVec_comp ih.2).const_smul η)
    rw [dvrSignMeasure_succ,
      show dvrSignX (B₀ := B₀) P Q x₁ η β (t + 1) = fun p ↦ xNext p.1 from
        funext (dvrSignX_succ P Q x₁ η β t),
      show dvrSignZ (B₀ := B₀) P Q x₁ η β (t + 1) = fun p ↦ (1 - β) • dvrSignZ P Q x₁ η β t p.1 +
        (n : ℝ)⁻¹ • ∑ j : Fin n,
          Q (p.2 j).2 (workerIncrement P β j (xNext p.1) (dvrSignX P Q x₁ η β t p.1) (p.2 j).1)
        from funext (dvrSignZ_succ P Q x₁ η β t)]
    exact ⟨hxNext.comp_fst (stepMeasure P ν),
      memLp_prod_stochastic_tracker_step P hQ hQ_meas ih.1 hxNext ih.2⟩

/-- Every Algorithm 1 (DVR-Sign) model iterate `dvrSignX` belongs to $L^2$. -/
theorem memLp_dvrSignX (η β : ℝ) (t : ℕ) :
    MemLp (dvrSignX P Q x₁ η β t) 2 (dvrSignMeasure P ν B₀ t) :=
  (memLp_dvrSignX_and_Z (P := P) (B₀ := B₀) hQ hQ_meas x₁ η β t).1

/-- Every Algorithm 1 (DVR-Sign) gradient tracker `dvrSignZ` belongs to $L^2$. -/
theorem memLp_dvrSignZ (η β : ℝ) (t : ℕ) :
    MemLp (dvrSignZ P Q x₁ η β t) 2 (dvrSignMeasure P ν B₀ t) :=
  (memLp_dvrSignX_and_Z (P := P) (B₀ := B₀) hQ hQ_meas x₁ η β t).2

/-- Initial tracking variance bound (Eq. (23), Theorem 2):
$E_1 \le c H^2 / B_0$ with $c = (1 + \omega) / n$. -/
theorem dvrSign_tracking_init_le [NeZero n] [NeZero d] [NeZero B₀] (η β : ℝ) :
    dvrSignE P Q x₁ η β ν B₀ 0 ≤ ((1 + ω) / (n : ℝ)) * P.H ^ 2 / (B₀ : ℝ) := by
  rw [dvrSignE_def, dvrSignMeasure_zero]; simp_rw [dvrSignErr_apply, dvrSignX_zero, dvrSignZ_zero]
  exact integral_initError_norm_sq_le (B₀ := B₀) P hQ hQ_meas x₁

/-- One-step tracking recursion (Eq. (23), Theorem 2):
$E_{t+1} \le (1 - \beta) E_t + 2 c (\beta^2 H^2 + L^2 \eta^2 d)$. -/
theorem dvrSign_tracking_step_le [NeZero n] [NeZero d] {η β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (t : ℕ) : dvrSignE P Q x₁ η β ν B₀ (t + 1) ≤ (1 - β) * dvrSignE P Q x₁ η β ν B₀ t +
      2 * ((1 + ω) / (n : ℝ)) * (β ^ 2 * P.H ^ 2 + P.L ^ 2 * η ^ 2 * (d : ℝ)) := by
  have hx := memLp_dvrSignX (P := P) (B₀ := B₀) hQ hQ_meas x₁ η β t
  have hz := memLp_dvrSignZ (P := P) (B₀ := B₀) hQ hQ_meas x₁ η β t
  let xNext := fun a : DvrSignHist n B₀ Ξ Ψ t ↦
    dvrSignX P Q x₁ η β t a - η • signVec (dvrSignZ P Q x₁ η β t a)
  have hxNext : MemLp xNext 2 (dvrSignMeasure P ν B₀ t) :=
    hx.sub ((memLp_signVec_comp hz).const_smul η)
  have hstep := integral_prod_stochastic_tracking_step_le P hβ0 hβ1 hQ hQ_meas hx hxNext hz
  have hmove : ∫ a, ‖xNext a - dvrSignX P Q x₁ η β t a‖ ^ 2 ∂(dvrSignMeasure P ν B₀ t) =
      η ^ 2 * (d : ℝ) := by
    simp_rw [show ∀ a, ‖xNext a - dvrSignX P Q x₁ η β t a‖ ^ 2 = η ^ 2 * (d : ℝ) from fun a ↦ by
      dsimp only [xNext]
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        norm_signVec_sq]]
    rw [integral_const, probReal_univ, one_smul]
  rw [hmove] at hstep; rw [dvrSignE_def, dvrSignE_def, dvrSignMeasure_succ]
  simp_rw [dvrSignErr_apply, dvrSignX_succ, dvrSignZ_succ]; linarith

/-- Average tracking error bound (Eq. (24), Theorem 2):
$\overline{E}_K \le \frac{c H^2}{B_0 \beta K} + 2 c (H^2 \beta + L^2 \eta^2 d / \beta)$. -/
theorem dvrSign_averageError_le [NeZero n] [NeZero d] [NeZero B₀] {K : ℕ} [NeZero K]
    {η β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    dvrSignAvgE P Q x₁ η β ν B₀ K ≤
      ((1 + ω) / (n : ℝ)) * P.H ^ 2 / ((B₀ : ℝ) * β * (K : ℝ)) +
        2 * ((1 + ω) / (n : ℝ)) * (P.H ^ 2 * β + P.L ^ 2 * η ^ 2 * (d : ℝ) / β) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin
  have hc : 0 ≤ (1 + ω) / (n : ℝ) := div_nonneg (by linarith [hQ.nonneg]) (Nat.cast_nonneg n)
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (NeZero.ne K)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  have htele := avg_tracking_error_le_of_recursion hK1 hβ0 hβ1
    (C₀ := 2 * ((1 + ω) / (n : ℝ)) * (β ^ 2 * P.H ^ 2 + P.L ^ 2 * η ^ 2 * (d : ℝ)))
    (by positivity) (E := dvrSignE P Q x₁ η β ν B₀) (M := fun _ ↦ (0 : ℝ)) (C₁ := 0)
    (dvrSignE_nonneg P Q x₁ η β ν B₀ (K - 1)) fun t _ ↦ by
      simpa using dvrSign_tracking_step_le (P := P) (B₀ := B₀) hQ hQ_meas x₁ hβ0.le hβ1 t
  have hinit := div_le_div_of_nonneg_right
    (dvrSign_tracking_init_le (P := P) (B₀ := B₀) hQ hQ_meas x₁ η β) (mul_pos hβ0 hKpos).le
  rw [div_div, ← mul_assoc] at hinit
  have hβne := hβ0.ne'; have hKne := hKpos.ne'
  have hr2 : 2 * ((1 + ω) / (n : ℝ)) * (β ^ 2 * P.H ^ 2 + P.L ^ 2 * η ^ 2 * (d : ℝ)) / β =
      2 * ((1 + ω) / (n : ℝ)) * (P.H ^ 2 * β + P.L ^ 2 * η ^ 2 * (d : ℝ) / β) := by field_simp
  rw [dvrSignAvgE_def]; simp only [zero_div, zero_mul, add_zero] at htele; linarith

private lemma dvrSign_step_descent_expect_le [NeZero n] {η β : ℝ} (hη : 0 < η) (t : ℕ) :
    η * (∫ a, Convex.lpNorm 1 (distGrad P.gradF (dvrSignX P Q x₁ η β t a))
        ∂(dvrSignMeasure P ν B₀ t)) ≤
      ((∫ a, distObj P.f (dvrSignX P Q x₁ η β t a) ∂(dvrSignMeasure P ν B₀ t)) -
        (∫ a, distObj P.f (dvrSignX P Q x₁ η β (t + 1) a) ∂(dvrSignMeasure P ν B₀ (t + 1)))) +
        2 * η * Real.sqrt (d : ℝ) * Real.sqrt (dvrSignE P Q x₁ η β ν B₀ t) +
        P.L * η ^ 2 * (d : ℝ) / 2 := by
  let xt := dvrSignX (B₀ := B₀) P Q x₁ η β t; let zt := dvrSignZ (B₀ := B₀) P Q x₁ η β t
  let et := dvrSignErr (B₀ := B₀) P Q x₁ η β t; let μt := dvrSignMeasure P ν B₀ t
  let xNext := fun a ↦ xt a - η • signVec (zt a)
  have hsmooth := P.hasLipschitzGrad_distObj
  have hx : MemLp xt 2 μt := memLp_dvrSignX hQ hQ_meas x₁ η β t
  have hz : MemLp zt 2 μt := memLp_dvrSignZ hQ hQ_meas x₁ η β t
  have hg := memLp_grad_of_hasLipschitzGrad hsmooth hx
  have hobj := integrable_of_hasLipschitzGrad hsmooth hx
  have hl1 := integrable_l1Norm_of_memLp hg; have herr : MemLp et 2 μt := hz.sub hg
  have hxNext : MemLp xNext 2 μt := hx.sub ((memLp_signVec_comp hz).const_smul η)
  have hnext_eq :
      ∫ a, distObj P.f (dvrSignX P Q x₁ η β (t + 1) a) ∂(dvrSignMeasure P ν B₀ (t + 1)) =
        ∫ a, distObj P.f (xNext a) ∂μt := by
    rw [dvrSignMeasure_succ]; simp_rw [dvrSignX_succ]
    exact integral_comp_measurePreserving MeasureTheory.measurePreserving_fst
      (integrable_of_hasLipschitzGrad hsmooth hxNext).aestronglyMeasurable
  have hpt : ∀ a, distObj P.f (xNext a) ≤ ((distObj P.f (xt a) -
      η * Convex.lpNorm 1 (distGrad P.gradF (xt a))) +
      2 * η * Real.sqrt (d : ℝ) * ‖et a‖) + P.L * η ^ 2 * (d : ℝ) / 2 := fun a ↦ by
    have hq := hsmooth.apply_le_add_inner_add_div_norm_sq (xt a) (xNext a)
    have hdiff : xNext a - xt a = -(η • signVec (zt a)) := by dsimp only [xNext]; abel
    have hin : ⟪distGrad P.gradF (xt a), xNext a - xt a⟫ =
        η * (-⟪distGrad P.gradF (xt a), signVec (zt a)⟫) := by
      rw [hdiff, inner_neg_right, real_inner_smul_right]; ring
    have hnsq : ‖xNext a - xt a‖ ^ 2 = η ^ 2 * (d : ℝ) := by
      rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_signVec_sq]
    have halign := neg_inner_signVec_le_sqrt_norm (distGrad P.gradF (xt a)) (zt a)
    rw [hin, hnsq] at hq
    change distObj P.f (xNext a) ≤ _ + _ * ‖zt a - distGrad P.gradF (xt a)‖ + _; nlinarith
  have hi1 : Integrable (fun a ↦ distObj P.f (xt a) -
      η * Convex.lpNorm 1 (distGrad P.gradF (xt a))) μt := hobj.sub (hl1.const_mul η)
  have hi2 : Integrable (fun a ↦ 2 * η * Real.sqrt (d : ℝ) * ‖et a‖) μt :=
    (herr.integrable one_le_two).norm.const_mul _
  have hi12 : Integrable (fun a ↦ (distObj P.f (xt a) -
      η * Convex.lpNorm 1 (distGrad P.gradF (xt a))) +
      2 * η * Real.sqrt (d : ℝ) * ‖et a‖) μt := hi1.add hi2
  have hi_rhs : Integrable (fun a ↦ ((distObj P.f (xt a) -
      η * Convex.lpNorm 1 (distGrad P.gradF (xt a))) +
      2 * η * Real.sqrt (d : ℝ) * ‖et a‖) + P.L * η ^ 2 * (d : ℝ) / 2) μt :=
    hi12.add (integrable_const _)
  have hle := integral_mono (integrable_of_hasLipschitzGrad hsmooth hxNext) hi_rhs hpt
  rw [integral_add hi12 (integrable_const _), integral_add hi1 hi2,
    integral_sub hobj (hl1.const_mul η), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul] at hle
  have hj := mul_le_mul_of_nonneg_left (integral_norm_le_sqrt_integral_norm_sq herr)
    (by positivity : 0 ≤ 2 * η * Real.sqrt (d : ℝ))
  rw [hnext_eq, dvrSignE_def]; linarith

/-- Master $\ell_1$ descent inequality (Eq. (25), Theorem 2):
$\mathbb{E}\|\nabla f(x_\tau)\|_1 \le \frac{\Delta_f}{\eta K} + \frac{L \eta d}{2} +
2 \sqrt{d\,\overline{E}_K}$. -/
theorem dvrSign_descent_master [NeZero n] {K : ℕ} [NeZero K] {η β : ℝ} (hη : 0 < η) :
    uniformOutputExpectation K (dvrSignMeasure P ν B₀ K)
        (fun t ωh ↦ Convex.lpNorm 1
          (distGrad P.gradF (dvrSignXAt P Q x₁ η β K t ωh))) ≤
      P.initGap x₁ / (η * (K : ℝ)) + P.L * η * (d : ℝ) / 2 +
        2 * Real.sqrt ((d : ℝ) * dvrSignAvgE P Q x₁ η β ν B₀ K) := by
  let μ := dvrSignMeasure P ν B₀; let x := dvrSignX (B₀ := B₀) P Q x₁ η β
  let E := dvrSignE P Q x₁ η β ν B₀; let F t := ∫ a, distObj P.f (x t a) ∂(μ t)
  let G t := ∫ a, Convex.lpNorm 1 (distGrad P.gradF (x t a)) ∂(μ t)
  have hsmooth := P.hasLipschitzGrad_distObj
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (NeZero.ne K)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  have hl1 : ∀ t, Integrable (fun a ↦ Convex.lpNorm 1 (distGrad P.gradF (x t a))) (μ t) :=
    fun t ↦ integrable_l1Norm_of_memLp
      (memLp_grad_of_hasLipschitzGrad hsmooth (memLp_dvrSignX hQ hQ_meas x₁ η β t))
  have hint_at : ∀ t : Fin K, Integrable (fun ωh ↦
      Convex.lpNorm 1 (distGrad P.gradF (dvrSignXAt P Q x₁ η β K t ωh))) (μ K) := fun t ↦
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr (hl1 t.1)).comp_measurePreserving
      (measurePreserving_dvrSignProj P ν t.2.le))
  have hunif :
      uniformOutputExpectation K (μ K)
          (fun t ωh ↦ Convex.lpNorm 1 (distGrad P.gradF (dvrSignXAt P Q x₁ η β K t ωh))) =
        (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, G t := by
    rw [uniformOutputExpectation_eq_avg hint_at, ← Fin.sum_univ_eq_sum_range (f := G)]
    exact congrArg _ (Finset.sum_congr rfl fun t _ ↦
      integral_comp_measurePreserving (measurePreserving_dvrSignProj P ν t.2.le)
        (hl1 t.1).aestronglyMeasurable)
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range K) ↦
    dvrSign_step_descent_expect_le (P := P) (B₀ := B₀) (β := β) hQ hQ_meas x₁ hη t
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have htele : ∑ t ∈ Finset.range K, (F t - F (t + 1)) = F 0 - F K := by
    simpa [sub_eq_add_neg] using Finset.sum_range_sub' F K
  have hF0 : F 0 = distObj P.f x₁ := by
    dsimp only [F, μ, x]; rw [dvrSignMeasure_zero]; simp_rw [dvrSignX_zero]
    rw [integral_const, probReal_univ, one_smul]
  have hFK : P.fStar ≤ F K := by
    have h := integral_mono (integrable_const P.fStar)
      (integrable_of_hasLipschitzGrad hsmooth (memLp_dvrSignX (B₀ := B₀) hQ hQ_meas x₁ η β K))
      fun a ↦ P.lower_bound (x K a)
    rwa [integral_const, probReal_univ, one_smul] at h
  have hcs_mul : ∑ t ∈ Finset.range K, Real.sqrt (E t) ≤
      (K : ℝ) * Real.sqrt (dvrSignAvgE P Q x₁ η β ν B₀ K) := by
    have hmul := mul_le_mul_of_nonneg_left
      (avg_sqrt_le_sqrt_avg hK1 (a := E) fun t _ ↦ dvrSignE_nonneg P Q x₁ η β ν B₀ t) hKpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul] at hmul; simpa [dvrSignAvgE_def] using hmul
  have herr_term : 2 * η * Real.sqrt (d : ℝ) * ∑ t ∈ Finset.range K, Real.sqrt (E t) ≤
      2 * η * (K : ℝ) * Real.sqrt ((d : ℝ) * dvrSignAvgE P Q x₁ η β ν B₀ K) := by
    have h1 := mul_le_mul_of_nonneg_left hcs_mul (by positivity : 0 ≤ 2 * η * Real.sqrt (d : ℝ))
    rw [Real.sqrt_mul (Nat.cast_nonneg d)]; linarith
  have htot : η * ∑ t ∈ Finset.range K, G t ≤ P.initGap x₁ + (K : ℝ) * (P.L * η ^ 2 * (d : ℝ) / 2)
      + 2 * η * (K : ℝ) * Real.sqrt ((d : ℝ) * dvrSignAvgE P Q x₁ η β ν B₀ K) := by
    change η * ∑ t ∈ Finset.range K, G t ≤ (∑ t ∈ Finset.range K, (F t - F (t + 1))) +
      2 * η * Real.sqrt (d : ℝ) * ∑ t ∈ Finset.range K, Real.sqrt (E t) +
      (K : ℝ) * (P.L * η ^ 2 * (d : ℝ) / 2) at hsum
    rw [htele, hF0] at hsum; rw [P.initGap_def]; linarith
  have hdiv := div_le_div_of_nonneg_right htot (mul_pos hη hKpos).le
  have := hη.ne'; have := hKpos.ne'
  change uniformOutputExpectation K (μ K) _ ≤ _
  rw [hunif, show (K : ℝ)⁻¹ * ∑ t ∈ Finset.range K, G t =
      (η * ∑ t ∈ Finset.range K, G t) / (η * (K : ℝ)) by field_simp]
  exact hdiv.trans_eq (by field_simp)

/-- Theorem 2 (`\label{thm:master}`, Eqs. (23)–(25)): joint tracking recursion, average tracking
error bound, and $\ell_1$ stationarity guarantee for Algorithm 1 (DVR-Sign). -/
theorem thm_master [NeZero n] [NeZero d] [NeZero B₀] {K : ℕ} [NeZero K]
    {η β : ℝ} (hη : 0 < η) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    dvrSignE P Q x₁ η β ν B₀ 0 ≤ ((1 + ω) / (n : ℝ)) * P.H ^ 2 / (B₀ : ℝ) ∧
      (∀ t : ℕ, dvrSignE P Q x₁ η β ν B₀ (t + 1) ≤ (1 - β) * dvrSignE P Q x₁ η β ν B₀ t +
        2 * ((1 + ω) / (n : ℝ)) * (β ^ 2 * P.H ^ 2 + P.L ^ 2 * η ^ 2 * (d : ℝ))) ∧
      dvrSignAvgE P Q x₁ η β ν B₀ K ≤
        ((1 + ω) / (n : ℝ)) * P.H ^ 2 / ((B₀ : ℝ) * β * (K : ℝ)) +
          2 * ((1 + ω) / (n : ℝ)) * (P.H ^ 2 * β + P.L ^ 2 * η ^ 2 * (d : ℝ) / β) ∧
      uniformOutputExpectation K (dvrSignMeasure P ν B₀ K)
          (fun t ωh ↦ Convex.lpNorm 1 (distGrad P.gradF (dvrSignXAt P Q x₁ η β K t ωh))) ≤
        P.initGap x₁ / (η * (K : ℝ)) + P.L * η * (d : ℝ) / 2 +
          2 * Real.sqrt ((d : ℝ) * dvrSignAvgE P Q x₁ η β ν B₀ K) :=
  ⟨dvrSign_tracking_init_le hQ hQ_meas x₁ η β, dvrSign_tracking_step_le hQ hQ_meas x₁ hβ0.le hβ1,
    dvrSign_averageError_le hQ hQ_meas x₁ hβ0 hβ1, dvrSign_descent_master hQ hQ_meas x₁ hη⟩
end MomentAndMaster

/-! ### Corollary 3, Batch Size Order, and Accuracy Horizon -/

/-- Auxiliary rate factor $u_1 = (\sqrt{K} + c^{1/3} K^{2/3})^{-1}$
(Eq. (26)). -/
def dvrSignU1 (c : ℝ) (K : ℕ) : ℝ :=
  (Real.sqrt (K : ℝ) + c ^ (1 / 3 : ℝ) * (K : ℝ) ^ (2 / 3 : ℝ))⁻¹
/-- Defining formula for `dvrSignU1`. -/
theorem dvrSignU1_def (c : ℝ) (K : ℕ) :
    dvrSignU1 c K = (Real.sqrt (K : ℝ) + c ^ (1 / 3 : ℝ) * (K : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by rfl
/-- Step-size schedule $\eta = H u_1 / (L \sqrt{d})$ (Eq. (26)). -/
def dvrSignEta (L H : ℝ) (d : ℕ) (c : ℝ) (K : ℕ) : ℝ := H * dvrSignU1 c K / (L * Real.sqrt (d : ℝ))
/-- Defining formula for `dvrSignEta`. -/
theorem dvrSignEta_def (L H : ℝ) (d : ℕ) (c : ℝ) (K : ℕ) :
    dvrSignEta L H d c K = H * dvrSignU1 c K / (L * Real.sqrt (d : ℝ)) := by rfl
/-- Initialization batch size $B_0 = \lceil 1 / (u_1^2 K) \rceil$
(Eq. (26)). -/
def dvrSignB0 (c : ℝ) (K : ℕ) : ℕ := Nat.ceil (1 / ((dvrSignU1 c K) ^ 2 * (K : ℝ)))
/-- Defining formula for `dvrSignB0`. -/
theorem dvrSignB0_def (c : ℝ) (K : ℕ) :
    dvrSignB0 c K = Nat.ceil (1 / ((dvrSignU1 c K) ^ 2 * (K : ℝ))) := by rfl

/-- Strict positivity of `dvrSignU1 c K` for $c \ge 0$ and $K \ge 1$. -/
theorem dvrSignU1_pos {c : ℝ} {K : ℕ} (hc : 0 ≤ c) (hK : 1 ≤ K) : 0 < dvrSignU1 c K := by
  rw [dvrSignU1_def]
  exact inv_pos.2 (add_pos_of_pos_of_nonneg
    (Real.sqrt_pos.2 (zero_lt_one.trans_le (Nat.one_le_cast.2 hK)))
    (mul_nonneg (Real.rpow_nonneg hc _) (Real.rpow_nonneg (Nat.cast_nonneg K) _)))

private lemma dvrSignU1_le_inv_sqrt {c : ℝ} {K : ℕ} (hc : 0 ≤ c) (hK : 1 ≤ K) :
    dvrSignU1 c K ≤ (Real.sqrt (K : ℝ))⁻¹ := by
  rw [dvrSignU1_def]
  exact inv_anti₀ (Real.sqrt_pos.2 (zero_lt_one.trans_le (Nat.one_le_cast.2 hK)))
    (le_add_of_nonneg_right
      (mul_nonneg (Real.rpow_nonneg hc _) (Real.rpow_nonneg (Nat.cast_nonneg K) _)))

/-- Admissibility bound $u_1 \le 1$. -/
theorem dvrSignU1_le_one {c : ℝ} {K : ℕ} (hc : 0 ≤ c) (hK : 1 ≤ K) : dvrSignU1 c K ≤ 1 :=
  (dvrSignU1_le_inv_sqrt hc hK).trans (inv_le_one_of_one_le₀
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.2 hK)))

/-- Admissibility of the initialization batch size: $1 \le B_0$. -/
theorem one_le_dvrSignB0 {c : ℝ} {K : ℕ} (hc : 0 ≤ c) (hK : 1 ≤ K) : 1 ≤ dvrSignB0 c K := by
  rw [dvrSignB0_def]; have := dvrSignU1_pos hc hK
  have : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.one_le_iff_ne_zero.1 hK).bot_lt
  exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'

/-- `NeZero (dvrSignB0 c K)` for $c \ge 0$ and $K \ge 1$. -/
theorem neZero_dvrSignB0 {c : ℝ} {K : ℕ} (hc : 0 ≤ c) (hK : 1 ≤ K) : NeZero (dvrSignB0 c K) :=
  ⟨Nat.ne_of_gt (one_le_dvrSignB0 hc hK)⟩

/-- Positivity of the Corollary 3 step size `dvrSignEta`. -/
theorem dvrSignEta_pos {L H c : ℝ} {d K : ℕ} (hL : 0 < L) (hH : 0 < H) (hc : 0 ≤ c)
    (hd : 1 ≤ d) (hK : 1 ≤ K) : 0 < dvrSignEta L H d c K := by
  rw [dvrSignEta_def]; have := dvrSignU1_pos hc hK
  have := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.one_le_iff_ne_zero.1 hd).bot_lt); positivity

private lemma dvrSign_inv_u1_mul_K_eq {c : ℝ} {K : ℕ} (hc : 0 ≤ c) (hK : 1 ≤ K) :
    1 / (dvrSignU1 c K * (K : ℝ)) = (K : ℝ) ^ (-(1 / 2 : ℝ)) + (c / (K : ℝ)) ^ (1 / 3 : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.one_le_iff_ne_zero.1 hK).bot_lt
  rw [dvrSignU1_def, ← one_div, one_div_mul_eq_div, one_div_div, add_div]
  have h1 : Real.sqrt (K : ℝ) / (K : ℝ) = (K : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hsq := Real.sq_sqrt hKpos.le; have hsp := Real.sqrt_pos.2 hKpos
    rw [show Real.sqrt (K : ℝ) / (K : ℝ) = (Real.sqrt (K : ℝ))⁻¹ by
        generalize Real.sqrt (K : ℝ) = sK at hsq hsp; rw [← hsq]; have := hsp.ne'; field_simp,
      Real.sqrt_eq_rpow, ← Real.rpow_neg hKpos.le]
  have h2 : c ^ (1 / 3 : ℝ) * (K : ℝ) ^ (2 / 3 : ℝ) / (K : ℝ) = (c / (K : ℝ)) ^ (1 / 3 : ℝ) := by
    rw [Real.div_rpow hc hKpos.le, ← rpow_third_sq hKpos.le]
    have hBp : 0 < (K : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hKpos _
    have hB3 := rpow_third_cubed hKpos.le
    generalize (K : ℝ) ^ (1 / 3 : ℝ) = B at hBp hB3; rw [← hB3]; have := hBp.ne'; field_simp
  rw [h1, h2]

private lemma dvrSign_sqrt_c_mul_u1_le {c : ℝ} {K : ℕ} (hc : 0 ≤ c) (hK : 1 ≤ K) :
    Real.sqrt (c * dvrSignU1 c K) ≤ (c / (K : ℝ)) ^ (1 / 3 : ℝ) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  · have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.one_le_iff_ne_zero.1 hK).bot_lt
    let A : ℝ := c ^ (1 / 3 : ℝ); let B : ℝ := (K : ℝ) ^ (1 / 3 : ℝ)
    have hAp : 0 < A := Real.rpow_pos_of_pos hcpos _
    have hBp : 0 < B := Real.rpow_pos_of_pos hKpos _
    have hu_le : dvrSignU1 c K ≤ (A * B ^ 2)⁻¹ := by
      rw [dvrSignU1_def, show B ^ 2 = (K : ℝ) ^ (2 / 3 : ℝ) from rpow_third_sq hKpos.le]
      exact inv_anti₀ (mul_pos hAp (Real.rpow_pos_of_pos hKpos _))
        (le_add_of_nonneg_left (Real.sqrt_nonneg _))
    have hmul : c * dvrSignU1 c K ≤ (A / B) ^ 2 :=
      (mul_le_mul_of_nonneg_left hu_le hcpos.le).trans_eq (by
        rw [← rpow_third_cubed hcpos.le]
        have := hAp.ne'; have := hBp.ne'; change A ^ 3 * (A * B ^ 2)⁻¹ = _; field_simp)
    rw [Real.div_rpow hcpos.le hKpos.le (1 / 3 : ℝ)]
    exact (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq (div_nonneg hAp.le hBp.le))

private lemma dvrSign_batch_arg_eq {c : ℝ} {K : ℕ} (hK : 1 ≤ K) :
    1 / ((dvrSignU1 c K) ^ 2 * (K : ℝ)) = (1 + c ^ (1 / 3 : ℝ) * (K : ℝ) ^ (1 / 6 : ℝ)) ^ 2 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.one_le_iff_ne_zero.1 hK).bot_lt
  rw [dvrSignU1_def, ← one_div, one_div_pow, one_div_mul_eq_div, one_div_div]
  have hrpow : (K : ℝ) ^ (2 / 3 : ℝ) = Real.sqrt (K : ℝ) * (K : ℝ) ^ (1 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hKpos]; norm_num
  rw [show Real.sqrt (K : ℝ) + c ^ (1 / 3 : ℝ) * (K : ℝ) ^ (2 / 3 : ℝ) =
      Real.sqrt (K : ℝ) * (1 + c ^ (1 / 3 : ℝ) * (K : ℝ) ^ (1 / 6 : ℝ)) by rw [hrpow]; ring,
    mul_pow, Real.sq_sqrt hKpos.le, mul_div_cancel_left₀ _ hKpos.ne']

/-- Lower bound on the Corollary 3 initialization batch size (Eq. (B.14)):
$1 + c^{2/3} K^{1/3} \le B_0$. -/
theorem dvrSignB0_lower_bound {c : ℝ} {K : ℕ} (hc : 0 ≤ c) (hK : 1 ≤ K) :
    1 + c ^ (2 / 3 : ℝ) * (K : ℝ) ^ (1 / 3 : ℝ) ≤ (dvrSignB0 c K : ℝ) := by
  let b : ℝ := c ^ (1 / 3 : ℝ) * (K : ℝ) ^ (1 / 6 : ℝ)
  have hb_nn : 0 ≤ b := mul_nonneg (Real.rpow_nonneg hc _) (Real.rpow_nonneg (Nat.cast_nonneg K) _)
  have hb_sq : b ^ 2 = c ^ (2 / 3 : ℝ) * (K : ℝ) ^ (1 / 3 : ℝ) := batch_b_sq hc
  have hceil : (1 + b) ^ 2 ≤ (dvrSignB0 c K : ℝ) := by
    rw [dvrSignB0_def, dvrSign_batch_arg_eq hK]; exact Nat.le_ceil _
  nlinarith

/-- Upper bound on the Corollary 3 initialization batch size (Eq. (B.14)):
$B_0 \le 4 (1 + c^{2/3} K^{1/3})$. -/
theorem dvrSignB0_upper_bound {c : ℝ} {K : ℕ} (hc : 0 ≤ c) (hK : 1 ≤ K) :
    (dvrSignB0 c K : ℝ) ≤ 4 * (1 + c ^ (2 / 3 : ℝ) * (K : ℝ) ^ (1 / 3 : ℝ)) := by
  let b : ℝ := c ^ (1 / 3 : ℝ) * (K : ℝ) ^ (1 / 6 : ℝ)
  have hb_nn : 0 ≤ b := mul_nonneg (Real.rpow_nonneg hc _) (Real.rpow_nonneg (Nat.cast_nonneg K) _)
  have hb_sq : b ^ 2 = c ^ (2 / 3 : ℝ) * (K : ℝ) ^ (1 / 3 : ℝ) := batch_b_sq hc
  have hceil_le : (dvrSignB0 c K : ℝ) ≤ (1 + b) ^ 2 + 1 := by
    rw [dvrSignB0_def, dvrSign_batch_arg_eq hK]; exact (Nat.ceil_lt_add_one (by nlinarith)).le
  nlinarith [sq_nonneg (1 - b)]

/-- Explicit target-accuracy iteration horizon (Eq. (B.15)). -/
def dvrSignAccuracyHorizon (L H Δ : ℝ) (d : ℕ) (c ε : ℝ) : ℕ :=
  max 1 (max (Nat.ceil (4 * (d : ℝ) * (L * Δ / H + H / 2) ^ 2 / ε ^ 2))
    (Nat.ceil (8 * c * (d : ℝ) ^ (3 / 2 : ℝ) * (L * Δ / H + 2 * Real.sqrt 5 * H) ^ 3 / ε ^ 3)))
/-- Defining formula for `dvrSignAccuracyHorizon`. -/
theorem dvrSignAccuracyHorizon_def (L H Δ : ℝ) (d : ℕ) (c ε : ℝ) :
    dvrSignAccuracyHorizon L H Δ d c ε =
      max 1 (max (Nat.ceil (4 * (d : ℝ) * (L * Δ / H + H / 2) ^ 2 / ε ^ 2))
        (Nat.ceil (8 * c * (d : ℝ) ^ (3 / 2 : ℝ) *
          (L * Δ / H + 2 * Real.sqrt 5 * H) ^ 3 / ε ^ 3))) := by rfl
/-- `dvrSignAccuracyHorizon` is always at least `1`. -/
theorem one_le_dvrSignAccuracyHorizon (L H Δ : ℝ) (d : ℕ) (c ε : ℝ) :
    1 ≤ dvrSignAccuracyHorizon L H Δ d c ε := le_max_left 1 _
/-- `dvrSignAccuracyHorizon` is always nonzero. -/
instance instNeZeroDvrSignAccuracyHorizon (L H Δ : ℝ) (d : ℕ) (c ε : ℝ) :
    NeZero (dvrSignAccuracyHorizon L H Δ d c ε) :=
  ⟨Nat.ne_of_gt (one_le_dvrSignAccuracyHorizon L H Δ d c ε)⟩

/-- Explicit $O(1 + d / \epsilon^2 + c d^{3/2} / \epsilon^3)$ upper bound on
`dvrSignAccuracyHorizon` (Eq. (B.16), Remark after Corollary 3). -/
theorem dvrSignAccuracyHorizon_le {L H Δ : ℝ} (d : ℕ) {c ε : ℝ}
    (hL : 0 ≤ L) (hH : 0 < H) (hΔ : 0 ≤ Δ) (hc : 0 ≤ c) (hε : 0 < ε) :
    (dvrSignAccuracyHorizon L H Δ d c ε : ℝ) ≤
      2 + 4 * (d : ℝ) * (L * Δ / H + H / 2) ^ 2 / ε ^ 2 +
        8 * c * (d : ℝ) ^ (3 / 2 : ℝ) * (L * Δ / H + 2 * Real.sqrt 5 * H) ^ 3 / ε ^ 3 := by
  let A : ℝ := 4 * (d : ℝ) * (L * Δ / H + H / 2) ^ 2 / ε ^ 2
  let B : ℝ := 8 * c * (d : ℝ) ^ (3 / 2 : ℝ) * (L * Δ / H + 2 * Real.sqrt 5 * H) ^ 3 / ε ^ 3
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hA_ceil : (Nat.ceil A : ℝ) ≤ A + 1 := (Nat.ceil_lt_add_one hA).le
  have hB_ceil : (Nat.ceil B : ℝ) ≤ B + 1 := (Nat.ceil_lt_add_one hB).le
  have h1 : (dvrSignAccuracyHorizon L H Δ d c ε : ℝ) ≤
      max (1 : ℝ) ((Nat.ceil A : ℝ) + (Nat.ceil B : ℝ)) := by
    exact_mod_cast (show dvrSignAccuracyHorizon L H Δ d c ε ≤ max 1 (Nat.ceil A + Nat.ceil B) by
      rw [dvrSignAccuracyHorizon_def]
      exact max_le_max_left 1 (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)))
  exact h1.trans (max_le (by linarith) (by linarith))

/-- Explicit $a$-parameterized upper bound on `dvrSignAccuracyHorizon` with $c = a / n$
(Eq. (B.16), Remark after Corollary 3). -/
theorem dvrSignAccuracyHorizon_le_of_a {L H Δ a ε : ℝ} (d n : ℕ) [NeZero n]
    (hL : 0 ≤ L) (hH : 0 < H) (hΔ : 0 ≤ Δ) (ha : 0 ≤ a) (hε : 0 < ε) :
    (dvrSignAccuracyHorizon L H Δ d (a / (n : ℝ)) ε : ℝ) ≤
      2 + 4 * (d : ℝ) * (L * Δ / H + H / 2) ^ 2 / ε ^ 2 +
        8 * (L * Δ / H + 2 * Real.sqrt 5 * H) ^ 3 *
          (a * (d : ℝ) ^ (3 / 2 : ℝ) / ((n : ℝ) * ε ^ 3)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hbase := dvrSignAccuracyHorizon_le d hL hH hΔ (div_nonneg ha hn_pos.le) hε
  refine hbase.trans_eq ?_
  have := hn_pos.ne'; have := hε.ne'
  field_simp

/-- Uniform Big-O iteration-complexity bound $O(1 + d/\epsilon^2 + a d^{3/2}/(n\epsilon^3))$
(Remark after Corollary 3, Eq. (B.16)), with constant independent
of $d, a, n, \epsilon$. -/
theorem dvrSignAccuracyHorizon_bigO_bound {L H Δ a ε : ℝ} (d n : ℕ) [NeZero n]
    (hL : 0 ≤ L) (hH : 0 < H) (hΔ : 0 ≤ Δ) (ha : 0 ≤ a) (hε : 0 < ε) :
    (dvrSignAccuracyHorizon L H Δ d (a / (n : ℝ)) ε : ℝ) ≤
      max 2 (max (4 * (L * Δ / H + H / 2) ^ 2) (8 * (L * Δ / H + 2 * Real.sqrt 5 * H) ^ 3)) *
        (1 + (d : ℝ) / ε ^ 2 + a * (d : ℝ) ^ (3 / 2 : ℝ) / ((n : ℝ) * ε ^ 3)) := by
  let M : ℝ :=
    max 2 (max (4 * (L * Δ / H + H / 2) ^ 2) (8 * (L * Δ / H + 2 * Real.sqrt 5 * H) ^ 3))
  have hM0 : (2 : ℝ) ≤ M := le_max_left _ _
  have hM1 : 4 * (L * Δ / H + H / 2) ^ 2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM2 : 8 * (L * Δ / H + 2 * Real.sqrt 5 * H) ^ 3 ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hbase := dvrSignAccuracyHorizon_le_of_a d n hL hH hΔ ha hε
  have h1 : (2 : ℝ) ≤ M * 1 := by linarith
  have h2 : 4 * (d : ℝ) * (L * Δ / H + H / 2) ^ 2 / ε ^ 2 ≤ M * ((d : ℝ) / ε ^ 2) := by
    rw [show 4 * (d : ℝ) * (L * Δ / H + H / 2) ^ 2 / ε ^ 2 =
        4 * (L * Δ / H + H / 2) ^ 2 * ((d : ℝ) / ε ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right hM1 (by positivity)
  have h3 : 8 * (L * Δ / H + 2 * Real.sqrt 5 * H) ^ 3 *
        (a * (d : ℝ) ^ (3 / 2 : ℝ) / ((n : ℝ) * ε ^ 3)) ≤
      M * (a * (d : ℝ) ^ (3 / 2 : ℝ) / ((n : ℝ) * ε ^ 3)) :=
    mul_le_mul_of_nonneg_right hM2 (by positivity)
  change (dvrSignAccuracyHorizon L H Δ d (a / (n : ℝ)) ε : ℝ) ≤
    M * (1 + (d : ℝ) / ε ^ 2 + a * (d : ℝ) ^ (3 / 2 : ℝ) / ((n : ℝ) * ε ^ 3))
  linarith

section Corollary3
variable {n d K : ℕ} [NeZero n] [NeZero d] [NeZero K]
  {Ξ : Type u} {Ψ : Type v} [MeasurableSpace Ξ] [MeasurableSpace Ψ]
  {P : StochasticOracleProblem n d Ξ}
  {Q : Ψ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {ν : Measure Ψ} [IsProbabilityMeasure ν] {ω : ℝ}

/-- Under the Corollary 3 schedule (Eq. (B.12)),
$\overline{E}_K \le 5 c H^2 u_1$. -/
theorem dvrSign_avgError_le_five_mul (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (hL : 0 < P.L) :
    let c := (1 + ω) / (n : ℝ)
    dvrSignAvgE P Q x₁ (dvrSignEta P.L P.H d c K) (dvrSignU1 c K) ν (dvrSignB0 c K) K ≤
      5 * c * P.H ^ 2 * dvrSignU1 c K := by
  intro c; let u := dvrSignU1 c K; let η := dvrSignEta P.L P.H d c K; let B₀ := dvrSignB0 c K
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (NeZero.ne K)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  have hc_pos : 0 < c := div_pos (by linarith [hQ.nonneg]) hn_pos
  have hu_pos : 0 < u := dvrSignU1_pos hc_pos.le hK1
  have : NeZero B₀ := neZero_dvrSignB0 hc_pos.le hK1
  have havg := dvrSign_averageError_le (P := P) (B₀ := B₀) (K := K) hQ hQ_meas x₁ (η := η)
    hu_pos (dvrSignU1_le_one hc_pos.le hK1)
  have ht1 : c * P.H ^ 2 / ((B₀ : ℝ) * u * (K : ℝ)) ≤ c * P.H ^ 2 * u := by
    have hden : 1 / u ≤ (B₀ : ℝ) * u * (K : ℝ) := by
      calc 1 / u = 1 / (u ^ 2 * (K : ℝ)) * (u * (K : ℝ)) := by
              have := hu_pos.ne'; have := hKpos.ne'; field_simp
        _ ≤ (B₀ : ℝ) * (u * (K : ℝ)) := mul_le_mul_of_nonneg_right
              (by dsimp [B₀]; rw [dvrSignB0_def]; exact Nat.le_ceil _) (mul_pos hu_pos hKpos).le
        _ = (B₀ : ℝ) * u * (K : ℝ) := by ring
    exact (div_le_div_of_nonneg_left (by positivity) (one_div_pos.2 hu_pos) hden).trans_eq
      (by rw [one_div, div_inv_eq_mul])
  have ht3 : P.L ^ 2 * η ^ 2 * (d : ℝ) / u = P.H ^ 2 * u := by
    dsimp [η]; rw [dvrSignEta_def]
    change P.L ^ 2 * (P.H * u / (P.L * Real.sqrt (d : ℝ))) ^ 2 * (d : ℝ) / u = P.H ^ 2 * u
    have hsq := Real.sq_sqrt hd_pos.le; have hsd := (Real.sqrt_pos.2 hd_pos).ne'
    have := hL.ne'; have := hu_pos.ne'
    generalize Real.sqrt (d : ℝ) = sd at hsq hsd; rw [← hsq]; field_simp
  change dvrSignAvgE P Q x₁ η u ν B₀ K ≤ c * P.H ^ 2 / ((B₀ : ℝ) * u * (K : ℝ)) +
    2 * c * (P.H ^ 2 * u + P.L ^ 2 * η ^ 2 * (d : ℝ) / u) at havg
  rw [ht3] at havg; linarith

/-- Corollary 3 (`\label{cor:rate}`, Eqs. (26)–(27), Eq. (B.13) `\label{eq:rate}`): explicit
$\ell_1$ stationarity convergence rate for Algorithm 1 (DVR-Sign). -/
theorem cor_rate (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (hL : 0 < P.L) (hH : 0 < P.H) :
    let c := (1 + ω) / (n : ℝ)
    uniformOutputExpectation K (dvrSignMeasure P ν (dvrSignB0 c K) K)
        (fun t ωh ↦ Convex.lpNorm 1
          (distGrad P.gradF
            (dvrSignXAt P Q x₁ (dvrSignEta P.L P.H d c K) (dvrSignU1 c K) K t ωh))) ≤
      Real.sqrt (d : ℝ) *
        ((P.L * P.initGap x₁ / P.H + P.H / 2) * (K : ℝ) ^ (-(1 / 2 : ℝ)) +
          (P.L * P.initGap x₁ / P.H + 2 * Real.sqrt 5 * P.H) * (c / (K : ℝ)) ^ (1 / 3 : ℝ)) := by
  intro c; let u := dvrSignU1 c K; let η := dvrSignEta P.L P.H d c K; let B₀ := dvrSignB0 c K
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hsd_pos := Real.sqrt_pos.2 hd_pos; have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (NeZero.ne K)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  have hc_pos : 0 < c := div_pos (by linarith [hQ.nonneg]) hn_pos
  have hu_pos : 0 < u := dvrSignU1_pos hc_pos.le hK1
  have hmaster := dvrSign_descent_master (P := P) (B₀ := B₀) (K := K) hQ hQ_meas x₁ (β := u)
    (dvrSignEta_pos hL hH hc_pos.le hd1 hK1)
  have havg5 := dvrSign_avgError_le_five_mul (P := P) (K := K) hQ hQ_meas x₁ hL
  have ht1 : P.initGap x₁ / (η * (K : ℝ)) = Real.sqrt (d : ℝ) * (P.L * P.initGap x₁ / P.H) *
      ((K : ℝ) ^ (-(1 / 2 : ℝ)) + (c / (K : ℝ)) ^ (1 / 3 : ℝ)) := by
    dsimp [η]; rw [dvrSignEta_def, show P.initGap x₁ / (P.H * u / (P.L * Real.sqrt (d : ℝ)) *
        (K : ℝ)) = Real.sqrt (d : ℝ) * (P.L * P.initGap x₁ / P.H) * (1 / (u * (K : ℝ))) by
      have := hH.ne'; have := hL.ne'; have := hu_pos.ne'; have := hKpos.ne'
      have := hsd_pos.ne'; field_simp, dvrSign_inv_u1_mul_K_eq hc_pos.le hK1]
  have ht2 : P.L * η * (d : ℝ) / 2 ≤ Real.sqrt (d : ℝ) * (P.H / 2) * (K : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [show P.L * η * (d : ℝ) / 2 = Real.sqrt (d : ℝ) * (P.H / 2) * u by
      dsimp [η]; rw [dvrSignEta_def]
      change P.L * (P.H * u / (P.L * Real.sqrt (d : ℝ))) * (d : ℝ) / 2 = _
      have hsq := Real.sq_sqrt hd_pos.le; have := hL.ne'; have hsd := hsd_pos.ne'
      generalize Real.sqrt (d : ℝ) = sd at hsq hsd; rw [← hsq]; field_simp]
    exact mul_le_mul_of_nonneg_left ((dvrSignU1_le_inv_sqrt hc_pos.le hK1).trans_eq
      (by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hKpos.le])) (by positivity)
  have ht3 : 2 * Real.sqrt ((d : ℝ) * dvrSignAvgE P Q x₁ η u ν B₀ K) ≤
      Real.sqrt (d : ℝ) * (2 * Real.sqrt 5 * P.H) * (c / (K : ℝ)) ^ (1 / 3 : ℝ) := by
    have hsqrt_le : Real.sqrt ((d : ℝ) * dvrSignAvgE P Q x₁ η u ν B₀ K) ≤
        Real.sqrt (d : ℝ) * Real.sqrt 5 * P.H * Real.sqrt (c * u) :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left havg5 hd_pos.le)).trans_eq (by
        rw [show (d : ℝ) * (5 * c * P.H ^ 2 * u) = ((d : ℝ) * 5 * P.H ^ 2) * (c * u) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity) (P.H ^ 2),
          Real.sqrt_mul hd_pos.le 5, Real.sqrt_sq hH.le])
    have hcu := mul_le_mul_of_nonneg_left (dvrSign_sqrt_c_mul_u1_le hc_pos.le hK1)
      (by positivity : 0 ≤ Real.sqrt (d : ℝ) * (2 * Real.sqrt 5 * P.H))
    linarith
  linarith

/-- Explicit Big-O rate bound (Corollary 3, Eq. (27)): with
problem-dependent constant
$C = \max(L \Delta_f / H + H / 2,\; L \Delta_f / H + 2\sqrt{5}\,H)$ independent of
$d, \omega, n, K$,
$\mathbb{E}\|\nabla f(x_\tau)\|_1 \le
C \left(\sqrt{\frac{d}{K}} + \sqrt{d}\left(\frac{1 + \omega}{n K}\right)^{1/3}\right)$. -/
theorem cor_rate_bigO_bound (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (hL : 0 < P.L) (hH : 0 < P.H) :
    let c := (1 + ω) / (n : ℝ)
    let C := max (P.L * P.initGap x₁ / P.H + P.H / 2)
      (P.L * P.initGap x₁ / P.H + 2 * Real.sqrt 5 * P.H)
    uniformOutputExpectation K (dvrSignMeasure P ν (dvrSignB0 c K) K)
        (fun t ωh ↦ Convex.lpNorm 1
          (distGrad P.gradF
            (dvrSignXAt P Q x₁ (dvrSignEta P.L P.H d c K) (dvrSignU1 c K) K t ωh))) ≤
      C * (Real.sqrt ((d : ℝ) / (K : ℝ)) +
        Real.sqrt (d : ℝ) * ((1 + ω) / ((n : ℝ) * (K : ℝ))) ^ (1 / 3 : ℝ)) := by
  intro c C
  have hrate := cor_rate (P := P) (K := K) hQ hQ_meas x₁ hL hH
  have hC1 : P.L * P.initGap x₁ / P.H + P.H / 2 ≤ C := le_max_left _ _
  have hC2 : P.L * P.initGap x₁ / P.H + 2 * Real.sqrt 5 * P.H ≤ C := le_max_right _ _
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hc_nn : 0 ≤ c := div_nonneg (by linarith [hQ.nonneg]) (Nat.cast_nonneg n)
  have hsqrt_div : Real.sqrt (d : ℝ) * (K : ℝ) ^ (-(1 / 2 : ℝ)) =
      Real.sqrt ((d : ℝ) / (K : ℝ)) := by
    rw [Real.sqrt_div hd_nn, Real.sqrt_eq_rpow (K : ℝ), Real.rpow_neg hK_nn]; ring
  have hc_div : c / (K : ℝ) = (1 + ω) / ((n : ℝ) * (K : ℝ)) := div_div (1 + ω) (n : ℝ) (K : ℝ)
  have h1 : Real.sqrt (d : ℝ) * ((P.L * P.initGap x₁ / P.H + P.H / 2) *
        (K : ℝ) ^ (-(1 / 2 : ℝ))) ≤ C * Real.sqrt ((d : ℝ) / (K : ℝ)) := by
    rw [← hsqrt_div]
    have hmul := mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hK_nn (-(1 / 2 : ℝ)))
    have hmul' := mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg (d : ℝ))
    linarith
  have h2 : Real.sqrt (d : ℝ) * ((P.L * P.initGap x₁ / P.H + 2 * Real.sqrt 5 * P.H) *
        (c / (K : ℝ)) ^ (1 / 3 : ℝ)) ≤
      C * (Real.sqrt (d : ℝ) * ((1 + ω) / ((n : ℝ) * (K : ℝ))) ^ (1 / 3 : ℝ)) := by
    rw [← hc_div]
    have hmul :=
      mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg (div_nonneg hc_nn hK_nn) (1 / 3 : ℝ))
    have hmul' := mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg (d : ℝ))
    linarith
  change uniformOutputExpectation K (dvrSignMeasure P ν (dvrSignB0 c K) K) _ ≤
    Real.sqrt (d : ℝ) * ((P.L * P.initGap x₁ / P.H + P.H / 2) * (K : ℝ) ^ (-(1 / 2 : ℝ)) +
      (P.L * P.initGap x₁ / P.H + 2 * Real.sqrt 5 * P.H) * (c / (K : ℝ)) ^ (1 / 3 : ℝ)) at hrate
  rw [mul_add] at hrate; rw [mul_add]
  linarith

/-- Target-accuracy guarantee (Eq. (B.15)): for any $\epsilon > 0$
and any horizon $K \ge \mathrm{dvrSignAccuracyHorizon}$, DVR-Sign achieves
$\mathbb{E}\|\nabla f(x_\tau)\|_1 \le \epsilon$. -/
theorem cor_rate_le_eps (hQ : Optimization.IsUnbiasedCompressor Q ν ω)
    (hQ_meas : StronglyMeasurable (Function.uncurry Q))
    (x₁ : EuclideanSpace ℝ (Fin d)) (hL : 0 < P.L) (hH : 0 < P.H) {ε : ℝ} (hε : 0 < ε)
    (hK : dvrSignAccuracyHorizon P.L P.H (P.initGap x₁) d ((1 + ω) / (n : ℝ)) ε ≤ K) :
    let c := (1 + ω) / (n : ℝ)
    uniformOutputExpectation K (dvrSignMeasure P ν (dvrSignB0 c K) K)
        (fun t ωh ↦ Convex.lpNorm 1
          (distGrad P.gradF
            (dvrSignXAt P Q x₁ (dvrSignEta P.L P.H d c K) (dvrSignU1 c K) K t ωh))) ≤ ε := by
  intro c; let C₁ := P.L * P.initGap x₁ / P.H + P.H / 2
  let C₂ := P.L * P.initGap x₁ / P.H + 2 * Real.sqrt 5 * P.H
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin
  have hrate := cor_rate (P := P) (K := K) hQ hQ_meas x₁ hL hH
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hc_pos : 0 < c := div_pos (by linarith [hQ.nonneg]) hn_pos
  have hΔ_nn := P.initGap_nonneg x₁; have hC1_nn : 0 ≤ C₁ := by positivity
  have hC2_nn : 0 ≤ C₂ := by positivity
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne K))
  have hdnn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hK_ge1 : 4 * (d : ℝ) * C₁ ^ 2 / ε ^ 2 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_trans (by
      rw [dvrSignAccuracyHorizon_def]; exact le_trans (le_max_left _ _) (le_max_right 1 _)) hK))
  have ht1 : Real.sqrt (d : ℝ) * C₁ * (K : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε / 2 := by
    let T₁ := Real.sqrt (d : ℝ) * C₁ * (K : ℝ) ^ (-(1 / 2 : ℝ))
    have hT1_sq : T₁ ^ 2 = (d : ℝ) * C₁ ^ 2 / (K : ℝ) := by
      dsimp [T₁]; rw [show (K : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (K : ℝ))⁻¹ by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hKpos.le],
        mul_pow, mul_pow, Real.sq_sqrt hdnn, inv_pow, Real.sq_sqrt hKpos.le, div_eq_mul_inv]
    have hsq_le : T₁ ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [hT1_sq, div_le_iff₀ hKpos]; linarith [(div_le_iff₀ (sq_pos_of_pos hε)).1 hK_ge1]
    exact (Real.sqrt_sq (by positivity : 0 ≤ T₁)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by linarith)))
  have hK_ge2 : 8 * c * (d : ℝ) ^ (3 / 2 : ℝ) * C₂ ^ 3 / ε ^ 3 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_trans (by
      rw [dvrSignAccuracyHorizon_def]; exact le_trans (le_max_right _ _) (le_max_right 1 _)) hK))
  have ht2 : Real.sqrt (d : ℝ) * C₂ * (c / (K : ℝ)) ^ (1 / 3 : ℝ) ≤ ε / 2 := by
    let T₂ := Real.sqrt (d : ℝ) * C₂ * (c / (K : ℝ)) ^ (1 / 3 : ℝ)
    have hT2_cubed : T₂ ^ 3 = c * (d : ℝ) ^ (3 / 2 : ℝ) * C₂ ^ 3 / (K : ℝ) := by
      dsimp [T₂]; rw [mul_pow, mul_pow, show Real.sqrt (d : ℝ) ^ 3 = (d : ℝ) ^ (3 / 2 : ℝ) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hdnn]; norm_num,
        rpow_third_cubed (div_nonneg hc_pos.le hKpos.le)]; ring
    have hcubed_le : T₂ ^ 3 ≤ (ε / 2) ^ 3 := by
      rw [hT2_cubed, div_le_iff₀ hKpos]; linarith [(div_le_iff₀ (pow_pos hε 3)).1 hK_ge2]
    by_contra! hlt; linarith [pow_lt_pow_left₀ hlt (by linarith) (by decide : 3 ≠ 0)]
  change uniformOutputExpectation K (dvrSignMeasure P ν (dvrSignB0 c K) K) _ ≤
    Real.sqrt (d : ℝ) * (C₁ * (K : ℝ) ^ (-(1 / 2 : ℝ)) + C₂ * (c / (K : ℝ)) ^ (1 / 3 : ℝ)) at hrate
  linarith
end Corollary3

/-! ### Genuine Non-Degenerate Noisy Intended-Domain Instantiations -/

/-- Genuine noisy and randomized non-vacuity witness for Corollary 3 (`\label{cor:rate}`,
Eq. (B.15) `\label{eq:stochastic-accuracy}`): Algorithm 1 (DVR-Sign) on
`noisyStochasticOracleProblem` ($\sigma^2 = 1$, $\Delta_f = 1 > 0$) with
`Optimization.rademacherCompressor` on `Optimization.fairCoinMeasure`
($\omega = 1 > 0$, $a = 2$, $c = 1$) achieves $\mathbb{E}\|\nabla f(x_\tau)\|_1 \le \epsilon$. -/
theorem dvrSign_noisy_rademacher_cor_rate_le_eps {ε : ℝ} (hε : 0 < ε) :
    let P := noisyStochasticOracleProblem
    let Q : Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      Optimization.rademacherCompressor
    let c := (1 + (1 : ℝ)) / (2 : ℝ)
    let K := dvrSignAccuracyHorizon P.L P.H (P.initGap initPoint) 2 c ε
    uniformOutputExpectation K (dvrSignMeasure P Optimization.fairCoinMeasure (dvrSignB0 c K) K)
        (fun t ωh ↦ Convex.lpNorm 1
          (distGrad P.gradF
            (dvrSignXAt P Q initPoint (dvrSignEta P.L P.H 2 c K) (dvrSignU1 c K) K t ωh))) ≤
          ε ∧
      0 < P.initGap initPoint ∧
      (∀ j x, ∫ b, ‖P.g j x b - P.gradF j x‖ ^ 2 ∂(P.μ j) = 1) := by
  intro P Q c K
  refine ⟨cor_rate_le_eps (P := P) (Q := Q) (ν := Optimization.fairCoinMeasure) (ω := 1) (K := K)
      Optimization.isUnbiasedCompressor_rademacherCompressor
      Optimization.stronglyMeasurable_uncurry_rademacherCompressor
      initPoint noisyStochasticOracleProblem_L_pos noisyStochasticOracleProblem_H_pos hε le_rfl,
    by rw [noisyStochasticOracleProblem_initGap]; exact zero_lt_one,
    noisyStochasticOracleProblem_variance_eq_one⟩

/-- Genuine noisy and randomized non-vacuity witness for Theorem 2:
Algorithm 1 (DVR-Sign) on `noisyStochasticOracleProblem` paired with the paper's scaled stochastic
sign compressor `scaledSignOp` on `Optimization.unitCubeMeasure (Fin 2)` ($\omega = 1 > 0$, $c =
  1$). -/
theorem dvrSign_noisy_scaledSign_thm_master {K B₀ : ℕ} [NeZero K] [NeZero B₀]
    {η β : ℝ} (hη : 0 < η) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    let P := noisyStochasticOracleProblem
    let Q := scaledSignOp (d := 2); let ν := Optimization.unitCubeMeasure (Fin 2)
    let c := (1 + ((2 : ℝ) - 1)) / (2 : ℝ)
    dvrSignE P Q initPoint η β ν B₀ 0 ≤ c * P.H ^ 2 / (B₀ : ℝ) ∧
      (∀ t : ℕ, dvrSignE P Q initPoint η β ν B₀ (t + 1) ≤
        (1 - β) * dvrSignE P Q initPoint η β ν B₀ t +
          2 * c * (β ^ 2 * P.H ^ 2 + P.L ^ 2 * η ^ 2 * (2 : ℝ))) ∧
      dvrSignAvgE P Q initPoint η β ν B₀ K ≤ c * P.H ^ 2 / ((B₀ : ℝ) * β * (K : ℝ)) +
        2 * c * (P.H ^ 2 * β + P.L ^ 2 * η ^ 2 * (2 : ℝ) / β) ∧
      uniformOutputExpectation K (dvrSignMeasure P ν B₀ K)
          (fun t ωh ↦ Convex.lpNorm 1
            (distGrad P.gradF (dvrSignXAt P Q initPoint η β K t ωh))) ≤
        P.initGap initPoint / (η * (K : ℝ)) + P.L * η * (2 : ℝ) / 2 +
          2 * Real.sqrt ((2 : ℝ) * dvrSignAvgE P Q initPoint η β ν B₀ K) :=
  thm_master (P := noisyStochasticOracleProblem) (Q := scaledSignOp (d := 2))
    (ν := Optimization.unitCubeMeasure (Fin 2)) (ω := (2 : ℝ) - 1) (B₀ := B₀) (K := K)
    isUnbiasedCompressor_scaledSignOp stronglyMeasurable_uncurry_scaledSignOp
    initPoint hη hβ0 hβ1

end Papers.arxiv_2609_18656

end
