module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Griffiths, Shuhei Mano, "A Class of
   Gaussian Fields on $\mathbb{Z}_q^d$", arXiv:2602.19469, https://arxiv.org/abs/2602.19469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Probability.Distributions.Geometric
public import Papers.arxiv_2602_19469.CirculantWalk
public import Papers.arxiv_2602_19469.CountSpaceWalk
public import Papers.arxiv_2602_19469.DeFinettiWalk
public import Papers.arxiv_2602_19469.TorusAndContinuousWalk
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Density

/-!
# Killed Green Functions on $\mathbb{Z}_q^d$, Count Space, and the Torus $\mathbb{T}^d$

Formalizes Section 3 (`grouped:000`, `proposition:expansions`, `PoissonRem`, `PropB`, `Ex:1`) of
Robert Griffiths and Shuhei Mano, *A Class of Gaussian Fields on $\mathbb{Z}_q^d$*,
`arXiv:2602.19469v2` (`GaussianCircle21SPARevision.tex`), under standard Lean axioms.

## Main declarations

- `killedGreenMatrix`, `killedGreenMatrix_eq_integral_geometric`: killed Green matrix
  $G(x, y; \alpha) = \sum_{t=0}^\infty \alpha^t (P^t)_{xy}$ and geometric
  killing expectation (`Proposition \ref{grouped:000}`).
- `killedGreenMatrix_circulant`, `killedGreenCountSpace`, `killedGreenCountSpace_eq`,
  `killedGreenMatrix_fiberAvg_eq`: circulant spectral expansion,
  count-space killed Green expansion, and repaired count-fiber average identity.
- `poissonRem_greencts`, `levyResolventKernel`, `levyResolventKernel_mul_eq_one`,
  `mul_levyResolventKernel_uniformized_eq`: Poisson killing time Laplace transform, uniformized
  resolvent identity, and general rate-matrix resolvent $(\varkappa I - Q) u^\varkappa = I$
  (repairing `Remark \ref{PoissonRem}`).
- `torusKilledGreenMeasure`, `torusKilledGreenMeasure_isProbabilityMeasure`,
  `integral_mFourier_torusKilledGreenMeasure`, `integral_torusKilledGreenMeasure_hasSum`,
  `torusKilledGreenPostStep`, `torusKilledGreenMeasure_eq_dirac_add_postStep`,
  `integral_mFourier_torusKilledGreenPostStep`, `torusKilledGreenPostStep_hasSum_L2`,
  `torusKilledGreenPostStep_hasSum_apply`: killed torus random walk (`Proposition \ref{PropB}`)
  indexed over $\mathbb{Z}^d$ (reusing `torusConvPow` from `TorusAndContinuousWalk`).
- `killedGreenMatrix_uniform`, `torusCharFun_volume`, `torusKilledGreenMeasure_volume`,
  `torusKilledGreenPostStep_volume`: uniform one-step mixing (`Example \ref{Ex:1}`).

## Source correspondence

- `GaussianCircle21SPARevision.tex` lines 425–566.
-/

namespace Papers.arxiv_2602_19469

open scoped BigOperators Matrix ProbabilityTheory ENNReal ComplexConjugate Papers.arxiv_2602_19469
open MeasureTheory

public section

/-! ### 1. Killed Green Function and Geometric Killing (`grouped:000`) -/

/-- Killed Green function $G(x, y; \alpha) = \sum_{t=0}^\infty \alpha^t (P^t)_{xy}$ for a
discrete-time transition matrix $P$ and survival probability $\alpha \in [0, 1)$
(`\label{Green:00}`, `GaussianCircle21SPARevision.tex:430`). -/
noncomputable def killedGreenMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℝ) (α_kill : ℝ) (x y : α) : ℝ :=
  ∑' t : ℕ, α_kill ^ t * (P ^ t) x y

theorem killedGreenMatrix_def {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℝ) (α_kill : ℝ) (x y : α) :
    killedGreenMatrix P α_kill x y = ∑' t : ℕ, α_kill ^ t * (P ^ t) x y := (rfl)

private lemma isStochasticMatrix_pow {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P) (t : ℕ) :
    ProbabilityTheory.IsStochasticMatrix (P ^ t) := by
  induction t with
  | zero => simpa using ProbabilityTheory.isStochasticMatrix_one
  | succ k ih => rw [pow_succ]; exact ih.mul hP

private lemma isStochasticMatrix_entry_le_one {α : Type*} [Fintype α]
    {P : Matrix α α ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P) (x y : α) :
    P x y ≤ 1 :=
  (Finset.single_le_sum (fun z _ ↦ hP.nonneg x z) (Finset.mem_univ y)).trans_eq (hP.row_sum x)

lemma killedGreenMatrix_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    {α_kill : ℝ} (hα0 : 0 ≤ α_kill) (x y : α) :
    0 ≤ killedGreenMatrix P α_kill x y := by
  rw [killedGreenMatrix_def]
  exact tsum_nonneg fun t ↦
    mul_nonneg (pow_nonneg hα0 t) ((isStochasticMatrix_pow hP t).nonneg x y)

lemma summable_killedGreenMatrix_term {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    {α_kill : ℝ} (hα0 : 0 ≤ α_kill) (hα1 : α_kill < 1) (x y : α) :
    Summable fun t : ℕ ↦ α_kill ^ t * (P ^ t) x y :=
  Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg (pow_nonneg hα0 t) ((isStochasticMatrix_pow hP t).nonneg x y))
    (fun t ↦ mul_le_of_le_one_right (pow_nonneg hα0 t)
      (isStochasticMatrix_entry_le_one (isStochasticMatrix_pow hP t) x y))
    (summable_geometric_of_lt_one hα0 hα1)

/-- **Proposition `grouped:000` (`GaussianCircle21SPARevision.tex:434-443`)**:
$(1 - \alpha) G(x, y; \alpha) = \mathbb{E}[\mathbb{P}(X_{T_\alpha} = y \mid X_0 = x)]$
for $T_\alpha \sim \mathrm{Geom}(1 - \alpha)$ via `ProbabilityTheory.geometricMeasure`. -/
theorem killedGreenMatrix_eq_integral_geometric {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    {α_kill : ℝ} (hα0 : 0 ≤ α_kill) (hα1 : α_kill < 1) (x y : α) :
    (1 - α_kill) * killedGreenMatrix P α_kill x y =
      ∫ t : ℕ, (P ^ t) x y ∂(ProbabilityTheory.geometricMeasure
        ⟨1 - α_kill, ⟨by linarith, by linarith⟩⟩) := by
  let p : unitInterval := ⟨1 - α_kill, ⟨by linarith, by linarith⟩⟩
  have hp0 : p ≠ 0 := fun h ↦ by
    have hv := congrArg Subtype.val h; change 1 - α_kill = 0 at hv; linarith
  rw [ProbabilityTheory.integral_geometricMeasure hp0 (fun t : ℕ ↦ (P ^ t) x y),
    killedGreenMatrix_def, ← (summable_killedGreenMatrix_term hP hα0 hα1 x y).tsum_mul_left]
  refine tsum_congr fun t ↦ ?_
  have hp_sub : (1 - (p : ℝ)) = α_kill := by dsimp [p]; ring
  rw [smul_eq_mul, hp_sub]; dsimp [p]; ring

/-! ### 2. Circulant and Count-Space Spectral Expansions (`proposition:expansions`) -/

private lemma norm_circulantKernel_le_one {q d : ℕ} [NeZero q]
    {ρ : (Fin d → ZMod q) → ℂ} (hρ : ∀ r, ‖ρ r‖ ≤ 1) (x y : Fin d → ZMod q) :
    ‖circulantKernel ρ x y‖ ≤ 1 := by
  rw [circulantKernel_def, norm_mul, one_div, norm_inv, norm_pow, Complex.norm_natCast]
  have hsum : ‖∑ r : Fin d → ZMod q, ρ r * rootOfUnityPow q (innerZMod (x - y) r)‖ ≤
      (q : ℝ) ^ d := by
    calc ‖∑ r : Fin d → ZMod q, ρ r * rootOfUnityPow q (innerZMod (x - y) r)‖
        ≤ ∑ r : Fin d → ZMod q, ‖ρ r * rootOfUnityPow q (innerZMod (x - y) r)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _r : Fin d → ZMod q, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ by
          rw [norm_mul, norm_rootOfUnityPow, mul_one]; exact hρ r
      _ = (q : ℝ) ^ d := by simp [ZMod.card]
  exact (inv_mul_le_one₀ (pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) d)).mpr hsum

/-- **Equation (`killed:00`) (general eigenvalue bound)**: if $(P_{xy}) =
\mathrm{circulantKernel}\ \rho$ with $\|\rho_r\| \le 1$, then
$((1 - \alpha) G(x, y; \alpha) : \mathbb{C}) = \mathrm{killedGreenSpectral}\ \alpha\ \rho\ x\ y$. -/
theorem killedGreenMatrix_circulant_of_norm_le_one {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℂ) (hρ : ∀ r, ‖ρ r‖ ≤ 1)
    (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP : ∀ x y, circulantKernel ρ x y = (P x y : ℂ))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (x y : Fin d → ZMod q) :
    ((1 - α) * killedGreenMatrix P α x y : ℂ) = killedGreenSpectral α ρ x y := by
  have hpow_norm : ∀ t : ℕ, ‖(P ^ t) x y‖ ≤ 1 := fun t ↦ by
    rw [← Complex.norm_real, circulantMatrix_pow ρ P hP t x y]
    exact norm_circulantKernel_le_one
      (fun r ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hρ r)) x y
  have hsum_real : Summable fun t : ℕ ↦ α ^ t * (P ^ t) x y := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hα0 hα1) fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hα0 t)]
    exact mul_le_of_le_one_right (pow_nonneg hα0 t)
      (by simpa [Real.norm_eq_abs] using hpow_norm t)
  have hcoe : ((1 - α : ℝ) : ℂ) = 1 - (α : ℂ) := by push_cast; rfl
  rw [killedGreenMatrix_def, Complex.ofReal_tsum, ← hcoe,
    ← (Complex.summable_ofReal.mpr hsum_real).tsum_mul_left]
  have hterm : ∀ t : ℕ, ((1 - α : ℝ) : ℂ) * ((α ^ t * (P ^ t) x y : ℝ) : ℂ) =
      (1 / (q : ℂ) ^ d) * ∑ r : Fin d → ZMod q,
        (((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t * ρ r ^ t) *
          rootOfUnityPow q (innerZMod (x - y) r) := fun t ↦ by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, circulantMatrix_pow ρ P hP t x y,
      circulantKernel_def]
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  simp_rw [hterm]
  rw [tsum_mul_left, killedGreenSpectral_def]
  congr 1
  have hsum_r : ∀ r : Fin d → ZMod q, Summable fun t : ℕ ↦
      (((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t * ρ r ^ t) *
        rootOfUnityPow q (innerZMod (x - y) r) := fun r ↦ by
    have hnorm : ‖(α : ℂ) * ρ r‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0]
      exact (mul_le_mul_of_nonneg_left (hρ r) hα0).trans_lt (by linarith)
    have hs := (summable_geometric_of_norm_lt_one hnorm).mul_left ((1 - α : ℝ) : ℂ)
    have hs' : Summable fun t : ℕ ↦ ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t * ρ r ^ t := by
      simpa [mul_pow, mul_assoc] using hs
    exact hs'.mul_right _
  rw [Summable.tsum_finsetSum (fun r _ ↦ hsum_r r)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [tsum_mul_right, tsum_geomKilling_eq_resolvent hα0 hα1 (hρ r)]

/-- **Equation (`killed:00`) (`GaussianCircle21SPARevision.tex:452-456`)**: for any
row-stochastic circulant
transition matrix $P$ with eigenvalues $\rho$,
$((1 - \alpha) G(x, y; \alpha) : \mathbb{C}) = \mathrm{killedGreenSpectral}\ \alpha\ \rho\ x\ y$. -/
theorem killedGreenMatrix_circulant {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℂ) (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP_stoch : ProbabilityTheory.IsStochasticMatrix P)
    (hP : ∀ x y, circulantKernel ρ x y = (P x y : ℂ))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (x y : Fin d → ZMod q) :
    ((1 - α) * killedGreenMatrix P α x y : ℂ) = killedGreenSpectral α ρ x y := by
  have hρ : ∀ r, ‖ρ r‖ ≤ 1 := fun r ↦ by
    rw [charFuncZMod_of_circulantKernel ρ P hP r, charFuncZMod_def]
    calc ‖∑ v : Fin d → ZMod q, (P 0 v : ℂ) * rootOfUnityPow q (innerZMod v r)‖
        ≤ ∑ v : Fin d → ZMod q, ‖(P 0 v : ℂ) * rootOfUnityPow q (innerZMod v r)‖ :=
          norm_sum_le _ _
      _ = ∑ v : Fin d → ZMod q, P 0 v := Finset.sum_congr rfl fun v _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP_stoch.nonneg 0 v),
            norm_rootOfUnityPow, mul_one]
      _ = 1 := hP_stoch.row_sum 0
  exact killedGreenMatrix_circulant_of_norm_le_one ρ hρ P hP hα0 hα1 x y

/-- Killed Green function of the count-space Markov process on $\mathcal{P}_{d,q}$:
$G_{\mathrm{cnt}}(m, n; \alpha) = \sum_{t=0}^\infty \alpha^t \mathbb{P}_t(n \mid m)$. -/
noncomputable def killedGreenCountSpace {q d : ℕ} [NeZero q]
    (p : (Fin d → ZMod q) → ℝ) (α : ℝ) (m n : ZMod q → ℕ) : ℝ :=
  ∑' t : ℕ, α ^ t * countTransitionProb p t m n

theorem killedGreenCountSpace_def {q d : ℕ} [NeZero q]
    (p : (Fin d → ZMod q) → ℝ) (α : ℝ) (m n : ZMod q → ℕ) :
    killedGreenCountSpace p α m n = ∑' t : ℕ, α ^ t * countTransitionProb p t m n := (rfl)

private lemma countTransitionProb_le_one {q d : ℕ} [NeZero q]
    {p : (Fin d → ZMod q) → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (t : ℕ) (m n : ZMod q → ℕ) :
    countTransitionProb p t m n ≤ 1 := by
  rw [countTransitionProb_def]
  split_ifs with hm
  · let P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ := Matrix.of (fun a b ↦ p (b - a))
    have hP : ProbabilityTheory.IsStochasticMatrix P := by
      rw [ProbabilityTheory.isStochasticMatrix_iff]
      exact ⟨fun a b ↦ hp.nonneg (b - a),
        fun a ↦ (Equiv.sum_comp (Equiv.subRight a) p).trans hp.sum_eq_one⟩
    have hPt := isStochasticMatrix_pow hP t
    have hrow : ∀ x : Fin d → ZMod q,
        ∑ y ∈ Finset.univ.filter (fun y : Fin d → ZMod q ↦ counts y = n), (P ^ t) x y ≤ 1 :=
      fun x ↦ (Finset.sum_le_univ_sum_of_nonneg fun y ↦ hPt.nonneg x y).trans_eq (hPt.row_sum x)
    have hcard : ((Finset.univ.filter fun x : Fin d → ZMod q ↦ counts x = m).card : ℝ) =
        (Nat.multinomial Finset.univ m : ℝ) := by exact_mod_cast card_fiber_counts hm
    have hmult_pos : (0 : ℝ) < (Nat.multinomial Finset.univ m : ℝ) :=
      Nat.cast_pos.mpr (Nat.multinomial_pos _ _)
    calc (Nat.multinomial Finset.univ m : ℝ)⁻¹ *
          ∑ x ∈ Finset.univ.filter (fun x : Fin d → ZMod q ↦ counts x = m),
            ∑ y ∈ Finset.univ.filter (fun y : Fin d → ZMod q ↦ counts y = n), (P ^ t) x y
        ≤ (Nat.multinomial Finset.univ m : ℝ)⁻¹ *
          ∑ _x ∈ Finset.univ.filter (fun x : Fin d → ZMod q ↦ counts x = m), (1 : ℝ) := by
          gcongr with x _; exact hrow x
      _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard, inv_mul_cancel₀ hmult_pos.ne']
  · norm_num

private lemma norm_groupedEigenval_le_one {q d : ℕ} [NeZero q]
    {p : (Fin d → ZMod q) → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (l : {k : ZMod q // k ≠ 0} → ℕ) :
    ‖groupedEigenval p l‖ ≤ 1 := by
  rw [groupedEigenval_def]
  split_ifs with hl
  · rw [charFuncZMod_def]
    calc ‖∑ v : Fin d → ZMod q, (p v : ℂ) * rootOfUnityPow q (innerZMod v _)‖
        ≤ ∑ v : Fin d → ZMod q, ‖(p v : ℂ) * rootOfUnityPow q (innerZMod v _)‖ :=
          norm_sum_le _ _
      _ = ∑ v : Fin d → ZMod q, p v := Finset.sum_congr rfl fun v _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp.nonneg v),
            norm_rootOfUnityPow, mul_one]
      _ = 1 := hp.sum_eq_one
  · simp

/-- **Count-space killed Green expansion (`killed:00a` on count space)**:
for an exchangeable step distribution $p$ and $m, n \in \mathcal{P}_{d,q}$,
$$(1-\alpha) G_{\mathrm{cnt}}(m, n; \alpha) = \mathfrak{p}(n; d) \left\{1 +
\sum_{0 < |l| \le d} \frac{h_l}{1 + \frac{\alpha}{1-\alpha}(1 - \kappa_l)}
Q_l(m) \overline{Q_l(n)}\right\}.$$ -/
theorem killedGreenCountSpace_eq {q d : ℕ} [NeZero q]
    {p : (Fin d → ZMod q) → ℝ} (hp : IsExchangeableProbDist q d p)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {m n : ZMod q → ℕ}
    (hm : m ∈ Finset.piAntidiag Finset.univ d)
    (hn : n ∈ Finset.piAntidiag Finset.univ d) :
    ((1 - α) * killedGreenCountSpace p α m n : ℂ) =
      (uniformMultinomialProb q d n : ℂ) *
        (1 + ∑ l ∈ (nonzeroCountSet q d).filter
            (fun l ↦ 0 < ∑ k : {k : ZMod q // k ≠ 0}, l k),
          (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - groupedEigenval p l))⁻¹ *
            (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n)) := by
  have hsum_real : Summable fun t : ℕ ↦ α ^ t * countTransitionProb p t m n :=
    Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg (pow_nonneg hα0 t) (countTransitionProb_nonneg hp.isProbDist t m n))
      (fun t ↦ mul_le_of_le_one_right (pow_nonneg hα0 t)
        (countTransitionProb_le_one hp.isProbDist t m n))
      (summable_geometric_of_lt_one hα0 hα1)
  have hcoe : ((1 - α : ℝ) : ℂ) = 1 - (α : ℂ) := by push_cast; rfl
  rw [killedGreenCountSpace_def, Complex.ofReal_tsum, ← hcoe,
    ← (Complex.summable_ofReal.mpr hsum_real).tsum_mul_left]
  have hterm : ∀ t : ℕ, ((1 - α : ℝ) : ℂ) * ((α ^ t * countTransitionProb p t m n : ℝ) : ℂ) =
      (uniformMultinomialProb q d n : ℂ) *
        (((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t * (1 : ℂ) ^ t +
          ∑ l ∈ (nonzeroCountSet q d).filter
              (fun l ↦ 0 < ∑ k : {k : ZMod q // k ≠ 0}, l k),
            (((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t * groupedEigenval p l ^ t) *
              ((mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m *
                star (mvKrawtchouk q l n))) := fun t ↦ by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, countTransitionProb_eq_complex hp t hm hn,
      ← mul_assoc ((1 - α : ℝ) : ℂ), mul_left_comm _ (uniformMultinomialProb q d n : ℂ)]
    congr 1; rw [mul_add, one_pow, mul_one, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  congr 1
  have hsum_one : Summable fun t : ℕ ↦ ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t * (1 : ℂ) ^ t := by
    have hnorm : ‖(α : ℂ) * 1‖ < 1 := by simpa [Real.norm_of_nonneg hα0] using hα1
    simpa [mul_pow, mul_assoc] using
      (summable_geometric_of_norm_lt_one hnorm).mul_left ((1 - α : ℝ) : ℂ)
  have hsum_l : ∀ l, Summable fun t : ℕ ↦
      (((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t * groupedEigenval p l ^ t) *
        ((mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m *
          star (mvKrawtchouk q l n)) := fun l ↦ by
    have hnorm : ‖(α : ℂ) * groupedEigenval p l‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα0]
      exact (mul_le_mul_of_nonneg_left (norm_groupedEigenval_le_one hp.isProbDist l)
        hα0).trans_lt (by linarith)
    have hs := (summable_geometric_of_norm_lt_one hnorm).mul_left ((1 - α : ℝ) : ℂ)
    have hs' : Summable fun t : ℕ ↦ ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t * groupedEigenval p l ^ t := by
      simpa [mul_pow, mul_assoc] using hs
    exact hs'.mul_right _
  have hsum_fin : Summable fun t : ℕ ↦ ∑ l ∈ (nonzeroCountSet q d).filter
      (fun l ↦ 0 < ∑ k : {k : ZMod q // k ≠ 0}, l k),
      (((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t * groupedEigenval p l ^ t) *
        ((mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n)) :=
    summable_sum fun l _ ↦ hsum_l l
  rw [hsum_one.tsum_add hsum_fin, tsum_geomKilling_eq_resolvent hα0 hα1 (by simp)]
  simp only [sub_self, mul_zero, add_zero, inv_one]
  congr 1; rw [Summable.tsum_finsetSum (fun l _ ↦ hsum_l l)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [tsum_mul_right,
    tsum_geomKilling_eq_resolvent hα0 hα1 (norm_groupedEigenval_le_one hp.isProbDist l)]
  ring

/-- **Repaired Equation (`killed:00a`) (`GaussianCircle21SPARevision.tex:457-465`)**:
while $(1-\alpha) G(x, y; \alpha)$ need not be constant on count fibers, averaging over the count
fibers $\{x : \mathrm{counts}(x) = m\}$ and $\{y : \mathrm{counts}(y) = n\}$ yields the
multivariate Krawtchouk expansion. -/
theorem killedGreenMatrix_fiberAvg_eq {q d : ℕ} [NeZero q]
    {p : (Fin d → ZMod q) → ℝ} (hp : IsExchangeableProbDist q d p)
    (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ) (hP : ∀ x y, P x y = p (y - x))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {m n : ZMod q → ℕ}
    (hm : m ∈ Finset.piAntidiag Finset.univ d)
    (hn : n ∈ Finset.piAntidiag Finset.univ d) :
    (((Nat.multinomial Finset.univ m : ℂ) * (Nat.multinomial Finset.univ n : ℂ))⁻¹ *
      ∑ x ∈ Finset.univ.filter (fun x : Fin d → ZMod q ↦ counts x = m),
        ∑ y ∈ Finset.univ.filter (fun y : Fin d → ZMod q ↦ counts y = n),
          ((1 - α) * killedGreenMatrix P α x y : ℂ)) =
      (1 / (q : ℂ) ^ d) *
        (1 + ∑ l ∈ (nonzeroCountSet q d).filter
            (fun l ↦ 0 < ∑ k : {k : ZMod q // k ≠ 0}, l k),
          (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - groupedEigenval p l))⁻¹ *
            (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n)) := by
  have hP_eq : P = Matrix.of (fun a b : Fin d → ZMod q ↦ p (b - a)) := by ext a b; exact hP a b
  have hP_stoch : ProbabilityTheory.IsStochasticMatrix P := by
    rw [ProbabilityTheory.isStochasticMatrix_iff]
    refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
    · rw [hP a b]; exact hp.isProbDist.nonneg (b - a)
    · simp_rw [hP]; exact (Equiv.sum_comp (Equiv.subRight a) p).trans hp.isProbDist.sum_eq_one
  have hsum_xy := fun x y ↦ summable_killedGreenMatrix_term hP_stoch hα0 hα1 x y
  have hG_eq : ((1 - α) * killedGreenCountSpace p α m n : ℂ) =
      (Nat.multinomial Finset.univ m : ℂ)⁻¹ *
        ∑ x ∈ Finset.univ.filter (fun x : Fin d → ZMod q ↦ counts x = m),
          ∑ y ∈ Finset.univ.filter (fun y : Fin d → ZMod q ↦ counts y = n),
            ((1 - α) * killedGreenMatrix P α x y : ℂ) := by
    have hm_sum : ∑ j : ZMod q, m j = d := (mem_piAntidiag_univ_iff m d).mp hm
    have hcoe : ((1 - α : ℝ) : ℂ) = 1 - (α : ℂ) := by push_cast; rfl
    rw [killedGreenCountSpace_def]
    simp_rw [countTransitionProb_def, ite_eq_left_iff.mpr fun h ↦ absurd hm_sum h, ← hP_eq]
    have hcnt : ∀ t : ℕ, ((α ^ t * ((Nat.multinomial Finset.univ m : ℝ)⁻¹ *
          ∑ x ∈ Finset.univ.filter (fun x : Fin d → ZMod q ↦ counts x = m),
            ∑ y ∈ Finset.univ.filter (fun y : Fin d → ZMod q ↦ counts y = n),
              (P ^ t) x y) : ℝ) : ℂ) =
        (Nat.multinomial Finset.univ m : ℂ)⁻¹ *
          ∑ x ∈ Finset.univ.filter (fun x : Fin d → ZMod q ↦ counts x = m),
            ∑ y ∈ Finset.univ.filter (fun y : Fin d → ZMod q ↦ counts y = n),
              ((α : ℂ) ^ t * ((P ^ t) x y : ℂ)) := fun t ↦ by
      push_cast; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    rw [Complex.ofReal_tsum]
    simp_rw [hcnt, tsum_mul_left, ← hcoe,
      mul_left_comm ((1 - α : ℝ) : ℂ) (Nat.multinomial Finset.univ m : ℂ)⁻¹]
    congr 1
    have hsum_term : ∀ x y : Fin d → ZMod q,
        Summable fun t : ℕ ↦ (α : ℂ) ^ t * ((P ^ t) x y : ℂ) := fun x y ↦ by
      simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using
        Complex.summable_ofReal.mpr (hsum_xy x y)
    rw [Summable.tsum_finsetSum (fun x _ ↦ summable_sum fun y _ ↦ hsum_term x y), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Summable.tsum_finsetSum (fun y _ ↦ hsum_term x y), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [killedGreenMatrix_def, Complex.ofReal_tsum]
    congr 1; exact tsum_congr fun t ↦ by push_cast; rfl
  have hn_ne : (Nat.multinomial Finset.univ n : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.multinomial_pos _ _))
  rw [mul_inv, mul_comm (Nat.multinomial Finset.univ m : ℂ)⁻¹, mul_assoc, ← hG_eq,
    killedGreenCountSpace_eq hp hα0 hα1 hm hn, ← mul_assoc, uniformMultinomialProb_def]
  congr 1; push_cast; field_simp [hn_ne]

/-! ### 3. Continuous-Time Poisson Embedding and Resolvent (`PoissonRem`) -/

private lemma integrableOn_pow_div_factorial_mul_exp_neg_Ioi {r : ℝ} (hr : 0 < r) (k : ℕ) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-r * τ) * (τ ^ k / (k.factorial : ℝ))) (Set.Ioi 0) := by
  refine ((exp_neg_integrableOn_Ioi 0 (half_pos hr)).const_mul ((2 / r) ^ k)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
  have hmul : (r / 2) ^ k * (τ ^ k / (k.factorial : ℝ)) ≤ Real.exp ((r / 2) * τ) := by
    simpa [mul_pow, mul_div_assoc] using
      Real.pow_div_factorial_le_exp ((r / 2) * τ) (by positivity) k
  have hr2 : 0 < (r / 2) ^ k := pow_pos (half_pos hr) k
  have htau : τ ^ k / (k.factorial : ℝ) ≤ (2 / r) ^ k * Real.exp ((r / 2) * τ) := by
    have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hr2.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hr2.ne', one_mul, ← inv_pow, inv_div] at this
  have hexp : Real.exp (-r * τ) * Real.exp ((r / 2) * τ) = Real.exp (-(r / 2) * τ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc Real.exp (-r * τ) * (τ ^ k / (k.factorial : ℝ))
      ≤ Real.exp (-r * τ) * ((2 / r) ^ k * Real.exp ((r / 2) * τ)) :=
        mul_le_mul_of_nonneg_left htau (Real.exp_pos _).le
    _ = (2 / r) ^ k * Real.exp (-(r / 2) * τ) := by rw [mul_left_comm, hexp]

private lemma integral_exp_neg_mul_pow_div_factorial_Ioi {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-r * τ) * (τ ^ k / (k.factorial : ℝ)) =
      (1 / r) ^ (k + 1) := by
  have hcongr : ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-r * τ) * (τ ^ k / (k.factorial : ℝ)) =
      (k.factorial : ℝ)⁻¹ *
        ∫ τ in Set.Ioi (0 : ℝ), τ ^ (((k : ℝ) + 1) - 1) * Real.exp (-(r * τ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    have hk : ((k : ℝ) + 1) - 1 = (k : ℝ) := by ring
    rw [hk, Real.rpow_natCast]; ring_nf
  rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hr,
    Real.Gamma_nat_eq_factorial k]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpow : (1 / r) ^ ((k : ℝ) + 1) = (1 / r) ^ (k + 1) := by
    rw [← Real.rpow_natCast]; norm_cast
  rw [hpow]; field_simp [hfac]

/-- **Remark `PoissonRem` (`GaussianCircle21SPARevision.tex:500-506`)**:
for killing rate $\varkappa > 0$ and $\alpha = (1 + \varkappa)^{-1}$, the Laplace transform of the
rate-$1$ Poisson-embedded transition kernel equals the discrete killed Green function:
$\varkappa \int_0^\infty e^{-\varkappa \tau} \mathcal{P}_\tau(y \mid x)\,d\tau =
(1 - \alpha) G(x, y; \alpha)$. -/
theorem poissonRem_greencts {α_idx : Type*} [Fintype α_idx] [DecidableEq α_idx]
    {P : Matrix α_idx α_idx ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P)
    {κ : ℝ} (hκ : 0 < κ) (x y : α_idx) :
    κ * ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-κ * τ) * poissonTransition P 1 τ x y =
      (1 - (1 + κ)⁻¹) * killedGreenMatrix P (1 + κ)⁻¹ x y := by
  have hκ1 : 0 < κ + 1 := by linarith
  let F : ℕ → ℝ → ℝ := fun k τ ↦
    Real.exp (-(κ + 1) * τ) * (τ ^ k / (k.factorial : ℝ)) * (P ^ k) x y
  have hrew : ∀ τ ∈ Set.Ioi (0 : ℝ),
      Real.exp (-κ * τ) * poissonTransition P 1 τ x y = ∑' k : ℕ, F k τ := fun τ _ ↦ by
    rw [poissonTransition_def, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_; dsimp [F]; rw [one_mul]
    calc Real.exp (-κ * τ) * (Real.exp (-1 * τ) * (τ ^ k / (k.factorial : ℝ)) * (P ^ k) x y)
        = (Real.exp (-κ * τ) * Real.exp (-1 * τ)) *
            (τ ^ k / (k.factorial : ℝ)) * (P ^ k) x y := by ring
      _ = Real.exp (-(κ + 1) * τ) * (τ ^ k / (k.factorial : ℝ)) * (P ^ k) x y := by
            rw [← Real.exp_add]; congr 3; ring
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Set.Ioi 0) :=
    fun k ↦ (integrableOn_pow_div_factorial_mul_exp_neg_Ioi hκ1 k).mul_const ((P ^ k) x y)
  have hF_norm_sum : Summable fun k : ℕ ↦ ∫ τ in Set.Ioi (0 : ℝ), ‖F k τ‖ := by
    have hlt : 1 / (κ + 1) < 1 := div_lt_one hκ1 |>.mpr (by linarith)
    refine Summable.of_nonneg_of_le
      (fun k ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) hlt).mul_left (1 / (κ + 1)))
    have hcongr : ∫ τ in Set.Ioi (0 : ℝ), ‖F k τ‖ = (P ^ k) x y * ∫ τ in Set.Ioi (0 : ℝ),
        Real.exp (-(κ + 1) * τ) * (τ ^ k / (k.factorial : ℝ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
      have hnn : 0 ≤ F k τ := mul_nonneg (mul_nonneg (Real.exp_pos _).le
        (div_nonneg (pow_nonneg hτ.le k) (Nat.cast_nonneg _)))
        ((isStochasticMatrix_pow hP k).nonneg x y)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]; dsimp [F]; ring
    have hnn_pow : 0 ≤ (1 / (κ + 1)) ^ (k + 1) := pow_nonneg (by positivity) _
    rw [hcongr, integral_exp_neg_mul_pow_div_factorial_Ioi hκ1 k]
    exact (mul_le_of_le_one_left hnn_pow
      (isStochasticMatrix_entry_le_one (isStochasticMatrix_pow hP k) x y)).trans_eq (pow_succ' _ _)
  rw [setIntegral_congr_fun measurableSet_Ioi hrew,
    ← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
  have hterm : ∀ k : ℕ, ∫ τ in Set.Ioi (0 : ℝ), F k τ =
      (1 + κ)⁻¹ * ((1 + κ)⁻¹ ^ k * (P ^ k) x y) := fun k ↦ by
    have hcongr : ∫ τ in Set.Ioi (0 : ℝ), F k τ = (P ^ k) x y * ∫ τ in Set.Ioi (0 : ℝ),
        Real.exp (-(κ + 1) * τ) * (τ ^ k / (k.factorial : ℝ)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp [F]; ring
    rw [hcongr, integral_exp_neg_mul_pow_div_factorial_Ioi hκ1 k, one_div, pow_succ',
      add_comm κ 1]
    ring
  simp_rw [hterm, tsum_mul_left, ← mul_assoc]
  rw [killedGreenMatrix_def]
  have hne : 1 + κ ≠ 0 := by linarith
  have hpref : κ * (1 + κ)⁻¹ = 1 - (1 + κ)⁻¹ := by field_simp [hne]; ring
  rw [hpref]

/-- The continuous-time $\varkappa$-resolvent kernel $R_\varkappa(x, y) = q^{-d}
\sum_{r \in \mathbb{Z}_q^d} (\varkappa - \psi_r)^{-1} \theta_1^{(x-y)\cdot r}$ on
$\mathbb{Z}_q^d$ (`GaussianCircle21SPARevision.tex:509-517`,
  repairing `Remark \ref{PoissonRem}`). -/
noncomputable def levyResolventKernel {q d : ℕ} [NeZero q] (κ : ℝ)
    (ψ : (Fin d → ZMod q) → ℂ) (x y : Fin d → ZMod q) : ℂ :=
  circulantKernel (fun r ↦ ((κ : ℂ) - ψ r)⁻¹) x y

theorem levyResolventKernel_def {q d : ℕ} [NeZero q] (κ : ℝ)
    (ψ : (Fin d → ZMod q) → ℂ) (x y : Fin d → ZMod q) :
    levyResolventKernel κ ψ x y = circulantKernel (fun r ↦ ((κ : ℂ) - ψ r)⁻¹) x y := (rfl)

/-- Product of two circulant matrices corresponds to pointwise multiplication of eigenvalues. -/
theorem circulantMatrix_mul {q d : ℕ} [NeZero q] (ρ₁ ρ₂ : (Fin d → ZMod q) → ℂ) :
    circulantMatrix ρ₁ * circulantMatrix ρ₂ = circulantMatrix (fun r ↦ ρ₁ r * ρ₂ r) := by
  have hq : (q : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne q))
  ext x y
  simp only [Matrix.mul_apply, circulantMatrix_apply, circulantKernel_def]
  have h1 : ∀ z : Fin d → ZMod q,
      ((1 / (q : ℂ) ^ d) * ∑ r, ρ₁ r * rootOfUnityPow q (innerZMod (x - z) r)) *
        ((1 / (q : ℂ) ^ d) * ∑ s, ρ₂ s * rootOfUnityPow q (innerZMod (z - y) s)) =
      (1 / (q : ℂ) ^ d) * (1 / (q : ℂ) ^ d) *
        ∑ r, ∑ s, ρ₁ r * ρ₂ s *
          (rootOfUnityPow q (innerZMod (x - z) r) * rootOfUnityPow q (innerZMod (z - y) s)) :=
    fun z ↦ by
      rw [mul_mul_mul_comm, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  simp_rw [h1, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∑ r : Fin d → ZMod q, ∑ z : Fin d → ZMod q, ∑ s : Fin d → ZMod q,
      ρ₁ r * ρ₂ s *
        (rootOfUnityPow q (innerZMod (x - z) r) * rootOfUnityPow q (innerZMod (z - y) s)) =
      ∑ r : Fin d → ZMod q, ∑ s : Fin d → ZMod q,
        ρ₁ r * ρ₂ s * rootOfUnityPow q (innerZMod x r - innerZMod y s) *
          ∑ z : Fin d → ZMod q, rootOfUnityPow q (innerZMod z (s - r)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hpow : rootOfUnityPow q (innerZMod (x - z) r) * rootOfUnityPow q (innerZMod (z - y) s) =
        rootOfUnityPow q (innerZMod x r - innerZMod y s) *
          rootOfUnityPow q (innerZMod z (s - r)) := by
      rw [← rootOfUnityPow_add, ← rootOfUnityPow_add]; congr 1
      rw [innerZMod_sub_left, innerZMod_sub_left, innerZMod_comm z (s - r),
        innerZMod_sub_left, innerZMod_comm z r, innerZMod_comm z s]; ring
    rw [mul_assoc (ρ₁ r * ρ₂ s), hpow]
  have hite : ∀ s r : Fin d → ZMod q,
      ∑ z : Fin d → ZMod q, rootOfUnityPow q (innerZMod z (s - r)) =
        if s - r = 0 then (q : ℂ) ^ d else 0 := fun s r ↦ by
    simp_rw [innerZMod_comm _ (s - r)]; exact sum_rootOfUnity_inner_eq_ite (s - r)
  rw [h2]; simp_rw [hite]
  have hdiag : ∑ r : Fin d → ZMod q, ∑ s : Fin d → ZMod q,
      ρ₁ r * ρ₂ s * rootOfUnityPow q (innerZMod x r - innerZMod y s) *
        (if s - r = 0 then (q : ℂ) ^ d else 0) =
      ∑ r : Fin d → ZMod q, ρ₁ r * ρ₂ r * rootOfUnityPow q (innerZMod (x - y) r) *
        (q : ℂ) ^ d := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single r]
    · simp [innerZMod_sub_left]
    · intro s _ hs; simp [sub_ne_zero.mpr hs]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hdiag, ← Finset.sum_mul]; field_simp [hq]

private lemma circulantMatrix_one {q d : ℕ} [NeZero q] :
    (circulantMatrix (fun _ : Fin d → ZMod q ↦ (1 : ℂ))) = 1 := by
  have hq : (q : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne q))
  ext x y
  simp only [circulantMatrix_apply, circulantKernel_def, one_mul, Matrix.one_apply,
    sum_rootOfUnity_inner_eq_ite]
  by_cases hxy : x = y
  · subst hxy; simp [hq]
  · simp [hxy, sub_ne_zero.mpr hxy]

/-- **Repaired `Remark \ref{PoissonRem}` (`GaussianCircle21SPARevision.tex:514-517`)**:
for any nonnegative jump rates $\beta$ and killing rate $\varkappa > 0$, `levyResolventKernel`
is the two-sided inverse $(\varkappa I - Q)^{-1}$ of `levyRateMatrix β`. -/
theorem levyResolventKernel_mul_eq_one {q d : ℕ} [NeZero q]
    (β : (Fin d → ZMod q) → ℝ) (hβ : ∀ v ≠ 0, 0 ≤ β v) {κ : ℝ} (hκ : 0 < κ) :
    ((κ : ℂ) • (1 : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℂ) -
        (levyRateMatrix β).map Complex.ofReal) *
      Matrix.of (levyResolventKernel κ fun r ↦ ∑ v ∈ Finset.univ.filter (· ≠ 0),
        (β v : ℂ) * (rootOfUnityPow q (innerZMod v r) - 1)) = 1 ∧
    Matrix.of (levyResolventKernel κ fun r ↦ ∑ v ∈ Finset.univ.filter (· ≠ 0),
        (β v : ℂ) * (rootOfUnityPow q (innerZMod v r) - 1)) *
      ((κ : ℂ) • (1 : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℂ) -
        (levyRateMatrix β).map Complex.ofReal) = 1 := by
  let ψ : (Fin d → ZMod q) → ℂ := fun r ↦
    ∑ v ∈ Finset.univ.filter (· ≠ 0), (β v : ℂ) * (rootOfUnityPow q (innerZMod v r) - 1)
  have hψ_re : ∀ r, (ψ r).re ≤ 0 := fun r ↦ by
    dsimp [ψ]; rw [Complex.re_sum]
    refine Finset.sum_nonpos fun v hv ↦ ?_
    have hre : (rootOfUnityPow q (innerZMod v r) - 1).re ≤ 0 := by
      have hle : (rootOfUnityPow q (innerZMod v r)).re ≤ 1 :=
        (Complex.re_le_norm _).trans_eq (norm_rootOfUnityPow q _)
      rw [Complex.sub_re, Complex.one_re]; linarith
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hβ v (Finset.mem_filter.mp hv).2) hre
  have hne : ∀ r, (κ : ℂ) - ψ r ≠ 0 := fun r h0 ↦ by
    have hre0 := congrArg Complex.re h0
    rw [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre0; linarith [hψ_re r]
  have hQ_eq : (levyRateMatrix β).map Complex.ofReal = circulantMatrix ψ := by
    ext x y; simp only [Matrix.map_apply, circulantMatrix_apply]
    exact (levyRateMatrix_isMarkovGenerator β hβ).2 x y
  have hA_eq : (κ : ℂ) • (1 : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℂ) -
      (levyRateMatrix β).map Complex.ofReal = circulantMatrix (fun r ↦ (κ : ℂ) - ψ r) := by
    rw [hQ_eq, ← circulantMatrix_one]; ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, circulantMatrix_apply,
      circulantKernel_def, one_mul]
    rw [mul_left_comm (κ : ℂ), ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hR_eq : Matrix.of (levyResolventKernel κ ψ) =
      circulantMatrix (fun r ↦ ((κ : ℂ) - ψ r)⁻¹) := by
    ext x y; simp [levyResolventKernel_def, circulantMatrix_apply]
  rw [hA_eq, hR_eq, circulantMatrix_mul, circulantMatrix_mul,
    show (fun r ↦ ((κ : ℂ) - ψ r) * ((κ : ℂ) - ψ r)⁻¹) = fun _ ↦ (1 : ℂ) from
      funext fun r ↦ mul_inv_cancel₀ (hne r),
    show (fun r ↦ ((κ : ℂ) - ψ r)⁻¹ * ((κ : ℂ) - ψ r)) = fun _ ↦ (1 : ℂ) from
      funext fun r ↦ inv_mul_cancel₀ (hne r),
    circulantMatrix_one]
  exact ⟨rfl, rfl⟩

/-- **Remark `PoissonRem` uniformized resolvent (`GaussianCircle21SPARevision.tex:509-513`)**:
for uniformized generator eigenvalues $\psi_r = -(1 - \rho_r)$ and $\alpha = (1 + \varkappa)^{-1}$,
$\varkappa R_\varkappa(x, y) = (1 - \alpha) G(x, y; \alpha)$. -/
theorem mul_levyResolventKernel_uniformized_eq {q d : ℕ} [NeZero q]
    {κ : ℝ} (hκ : 0 < κ) (ρ : (Fin d → ZMod q) → ℂ) (x y : Fin d → ZMod q) :
    (κ : ℂ) * levyResolventKernel κ (fun r ↦ -(1 - ρ r)) x y =
      killedGreenSpectral (1 + κ)⁻¹ ρ x y := by
  have hκ0 : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hα_ratio : ((((1 + κ)⁻¹ / (1 - (1 + κ)⁻¹) : ℝ)) : ℂ) = (κ : ℂ)⁻¹ := by
    have h1κ : 1 + κ ≠ 0 := by linarith
    have hr : (1 + κ)⁻¹ / (1 - (1 + κ)⁻¹) = κ⁻¹ := by field_simp [h1κ, hκ.ne']; ring
    rw [hr, Complex.ofReal_inv]
  rw [levyResolventKernel_def, circulantKernel_def, killedGreenSpectral_def, hα_ratio,
    ← mul_assoc, mul_comm (κ : ℂ), mul_assoc, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfac : 1 + (κ : ℂ)⁻¹ * (1 - ρ r) = (κ : ℂ)⁻¹ * ((κ : ℂ) - -(1 - ρ r)) := by
    field_simp [hκ0]; ring
  rw [← mul_assoc, hfac, mul_inv, inv_inv, mul_comm]

/-- Combined Laplace-resolvent identity (`Remark \ref{PoissonRem}`, L504–513): for a circulant
stochastic matrix $P$ with eigenvalues $\rho$, $\int_0^\infty e^{-\varkappa \tau}
\mathcal{P}_\tau(y \mid x)\,d\tau = R_\varkappa(x, y)$. -/
theorem integral_poissonTransition_eq_levyResolventKernel {q d : ℕ} [NeZero q]
    (ρ : (Fin d → ZMod q) → ℂ) (P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ)
    (hP_stoch : ProbabilityTheory.IsStochasticMatrix P)
    (hP : ∀ x y, circulantKernel ρ x y = (P x y : ℂ))
    {κ : ℝ} (hκ : 0 < κ) (x y : Fin d → ZMod q) :
    ((∫ τ in Set.Ioi (0 : ℝ), Real.exp (-κ * τ) * poissonTransition P 1 τ x y : ℝ) : ℂ) =
      levyResolventKernel κ (fun r ↦ -(1 - ρ r)) x y := by
  have hκ0 : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hα0 : 0 ≤ (1 + κ)⁻¹ := by positivity
  have hα1 : (1 + κ)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
  have hcts := congrArg Complex.ofReal (poissonRem_greencts hP_stoch hκ x y)
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one] at hcts
  rw [killedGreenMatrix_circulant ρ P hP_stoch hP hα0 hα1 x y,
    ← mul_levyResolventKernel_uniformized_eq hκ ρ x y] at hcts
  exact mul_left_cancel₀ hκ0 hcts

/-! ### 4. Killed Torus Random Walk and Spectral Expansion (`PropB`) -/

/-- The killed Green probability measure on `UnitAddTorus (Fin d)` starting at $a$:
$G_\alpha(a, \cdot) = \sum_{t=0}^\infty (1 - \alpha)\alpha^t (\delta_a * \mu^{* t})$
(`Proposition \ref{PropB}`, `GaussianCircle21SPARevision.tex:521-554`). -/
noncomputable def torusKilledGreenMeasure {d : ℕ}
    (μ : Measure (UnitAddTorus (Fin d))) (α : ℝ) (a : UnitAddTorus (Fin d)) :
    Measure (UnitAddTorus (Fin d)) :=
  Measure.sum fun t : ℕ ↦
    ENNReal.ofReal ((1 - α) * α ^ t) • ((torusConvPow μ t).map (a + ·))

theorem torusKilledGreenMeasure_def {d : ℕ}
    (μ : Measure (UnitAddTorus (Fin d))) (α : ℝ) (a : UnitAddTorus (Fin d)) :
    torusKilledGreenMeasure μ α a = Measure.sum fun t : ℕ ↦
      ENNReal.ofReal ((1 - α) * α ^ t) • ((torusConvPow μ t).map (a + ·)) := (rfl)

theorem torusKilledGreenMeasure_isProbabilityMeasure {d : ℕ}
    (μ : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (a : UnitAddTorus (Fin d)) :
    IsProbabilityMeasure (torusKilledGreenMeasure μ α a) := by
  refine ⟨?_⟩
  rw [torusKilledGreenMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ t : ℕ,
      (ENNReal.ofReal ((1 - α) * α ^ t) • ((torusConvPow μ t).map (a + ·))) Set.univ =
        ENNReal.ofReal ((1 - α) * α ^ t) := fun t ↦ by
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_const_add a) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
  simp_rw [hterm]
  have hsum : HasSum (fun t : ℕ ↦ (1 - α) * α ^ t) 1 := by
    convert (hasSum_geometric_of_lt_one hα0 hα1).mul_left (1 - α) using 1
    have h1α : 1 - α ≠ 0 := by linarith
    field_simp [h1α]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg (by linarith) (pow_nonneg hα0 t))
    hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]

lemma norm_torusCharFun_le_one {d : ℕ}
    (μ : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure μ] (r : Fin d → ℤ) :
    ‖torusCharFun μ r‖ ≤ 1 := by
  rw [torusCharFun_def]
  calc ‖∫ v : UnitAddTorus (Fin d), UnitAddTorus.mFourier r v ∂μ‖
      ≤ ∫ v : UnitAddTorus (Fin d), ‖UnitAddTorus.mFourier r v‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ = ∫ _v : UnitAddTorus (Fin d), (1 : ℝ) ∂μ := by simp_rw [UnitAddTorus.norm_mFourier_apply]
    _ = 1 := by simp

/-- **Proposition `PropB` (`GaussianCircle21SPARevision.tex:543-554`)** indexed over $\mathbb{Z}^d$:
for every mode $r \in \mathbb{Z}^d$,
$$\int_{\mathbb{T}^d} e^{2\pi i b \cdot r}\, G_\alpha(a, db) =
\frac{1}{1 + \frac{\alpha}{1-\alpha}(1 - \rho_r)} e^{2\pi i a \cdot r}.$$ -/
theorem integral_mFourier_torusKilledGreenMeasure {d : ℕ}
    (μ : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (r : Fin d → ℤ) (a : UnitAddTorus (Fin d)) :
    ∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier r b
        ∂(torusKilledGreenMeasure μ α a) =
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - torusCharFun μ r))⁻¹ *
        UnitAddTorus.mFourier r a := by
  have : IsProbabilityMeasure (torusKilledGreenMeasure μ α a) :=
    torusKilledGreenMeasure_isProbabilityMeasure μ hα0 hα1 a
  have hint : Integrable (fun b : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier r b)
      (torusKilledGreenMeasure μ α a) :=
    (UnitAddTorus.mFourier r).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [torusKilledGreenMeasure_def] at hint ⊢
  rw [MeasureTheory.integral_sum_measure hint]
  have hterm : ∀ t : ℕ,
      ∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier r b
          ∂(ENNReal.ofReal ((1 - α) * α ^ t) • ((torusConvPow μ t).map (a + ·))) =
        (((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t * (torusCharFun μ r) ^ t) *
          UnitAddTorus.mFourier r a := fun t ↦ by
    have hnn : 0 ≤ (1 - α) * α ^ t := mul_nonneg (by linarith) (pow_nonneg hα0 t)
    rw [integral_smul_measure, ENNReal.toReal_ofReal hnn, Complex.real_smul,
      integral_map (measurable_const_add a).aemeasurable
        (UnitAddTorus.mFourier r).continuous.aestronglyMeasurable]
    simp_rw [UnitAddTorus.mFourier_apply_add, mul_comm (UnitAddTorus.mFourier r a),
      integral_mul_const, integral_mFourier_torusConvPow]
    push_cast; ring
  simp_rw [hterm, tsum_mul_right,
    tsum_geomKilling_eq_resolvent hα0 hα1 (norm_torusCharFun_le_one μ r)]

/-- **Proposition `PropB` (`GaussianCircle21SPARevision.tex:534-538`, test-function spectral
expansion)**: for any probability measure $\mu$ on $\mathbb{T}^d$, $\alpha \in [0, 1)$, and
$f : C(\mathbb{T}^d, \mathbb{C})$ with summable `mFourierCoeff f`,
$\int_{\mathbb{T}^d} f\,dG_\alpha(a, \cdot) = \sum_{r \in \mathbb{Z}^d}
(1 + \frac{\alpha}{1-\alpha}(1 - \rho_r))^{-1} e^{2\pi i a \cdot r} \widehat{f}(r)$ (where
`UnitAddTorus.mFourierCoeff f r = ∫ b, mFourier (-r) b * f b`). -/
theorem integral_torusKilledGreenMeasure_hasSum {d : ℕ}
    (μ : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (a : UnitAddTorus (Fin d))
    (f : C(UnitAddTorus (Fin d), ℂ)) (hf : Summable (UnitAddTorus.mFourierCoeff f)) :
    HasSum (fun r : Fin d → ℤ ↦
        (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - torusCharFun μ r))⁻¹ *
          UnitAddTorus.mFourier r a * UnitAddTorus.mFourierCoeff f r)
      (∫ b : UnitAddTorus (Fin d), f b ∂(torusKilledGreenMeasure μ α a)) := by
  have : IsProbabilityMeasure (torusKilledGreenMeasure μ α a) :=
    torusKilledGreenMeasure_isProbabilityMeasure μ hα0 hα1 a
  have hint_series :
      HasSum (fun r : Fin d → ℤ ↦
          ∫ b : UnitAddTorus (Fin d),
            UnitAddTorus.mFourierCoeff f r • UnitAddTorus.mFourier r b
            ∂(torusKilledGreenMeasure μ α a))
        (∫ b : UnitAddTorus (Fin d), f b ∂(torusKilledGreenMeasure μ α a)) := by
    have hf_cont : (fun b : UnitAddTorus (Fin d) ↦ f b) =
        fun b ↦ ∑' r : Fin d → ℤ, UnitAddTorus.mFourierCoeff f r • UnitAddTorus.mFourier r b :=
      funext fun b ↦ (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hf b).tsum_eq.symm
    have hm_int : ∀ r : Fin d → ℤ,
        Integrable (fun b : UnitAddTorus (Fin d) ↦
          UnitAddTorus.mFourierCoeff f r • UnitAddTorus.mFourier r b)
          (torusKilledGreenMeasure μ α a) := fun r ↦
      ((continuous_const (y := UnitAddTorus.mFourierCoeff f r)).smul
        (UnitAddTorus.mFourier r).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hnorm_sum : Summable fun r : Fin d → ℤ ↦
        ∫ b : UnitAddTorus (Fin d),
          ‖UnitAddTorus.mFourierCoeff f r • UnitAddTorus.mFourier r b‖
          ∂(torusKilledGreenMeasure μ α a) := by
      refine hf.norm.congr fun r ↦ ?_
      have hconst : (fun b : UnitAddTorus (Fin d) ↦
            ‖UnitAddTorus.mFourierCoeff f r • UnitAddTorus.mFourier r b‖) =
          fun _ ↦ ‖UnitAddTorus.mFourierCoeff f r‖ := funext fun b ↦ by
        rw [norm_smul, UnitAddTorus.norm_mFourier_apply, mul_one]
      rw [hconst, integral_const, probReal_univ, one_smul]
    have hsum_int := hasSum_integral_of_summable_integral_norm hm_int hnorm_sum
    simpa only [← hf_cont] using hsum_int
  have hterm_int (r : Fin d → ℤ) :
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - torusCharFun μ r))⁻¹ * UnitAddTorus.mFourier r a *
        UnitAddTorus.mFourierCoeff f r =
      ∫ b : UnitAddTorus (Fin d),
        UnitAddTorus.mFourierCoeff f r • UnitAddTorus.mFourier r b
        ∂(torusKilledGreenMeasure μ α a) := by
    simp_rw [smul_eq_mul, integral_const_mul,
      integral_mFourier_torusKilledGreenMeasure μ hα0 hα1 r a]
    ring
  exact hint_series.congr_fun hterm_int

/-- The post-step ($t \ge 1$) killed Green measure on `UnitAddTorus (Fin d)`:
$G_\alpha^+(a, \cdot) = \sum_{t=0}^\infty (1 - \alpha)\alpha^{t+1} (\delta_a * \mu^{*(t+1)})$. -/
noncomputable def torusKilledGreenPostStep {d : ℕ}
    (μ : Measure (UnitAddTorus (Fin d))) (α : ℝ) (a : UnitAddTorus (Fin d)) :
    Measure (UnitAddTorus (Fin d)) :=
  Measure.sum fun t : ℕ ↦
    ENNReal.ofReal ((1 - α) * α ^ (t + 1)) • ((torusConvPow μ (t + 1)).map (a + ·))

theorem torusKilledGreenPostStep_def {d : ℕ}
    (μ : Measure (UnitAddTorus (Fin d))) (α : ℝ) (a : UnitAddTorus (Fin d)) :
    torusKilledGreenPostStep μ α a = Measure.sum fun t : ℕ ↦
      ENNReal.ofReal ((1 - α) * α ^ (t + 1)) • ((torusConvPow μ (t + 1)).map (a + ·)) := (rfl)

/-- Splitting the $t = 0$ Dirac mass from `torusKilledGreenMeasure`. -/
theorem torusKilledGreenMeasure_eq_dirac_add_postStep {d : ℕ}
    (μ : Measure (UnitAddTorus (Fin d))) (α : ℝ) (a : UnitAddTorus (Fin d)) :
    torusKilledGreenMeasure μ α a =
      ENNReal.ofReal (1 - α) • Measure.dirac a + torusKilledGreenPostStep μ α a := by
  ext s hs
  rw [torusKilledGreenMeasure_def, Measure.sum_apply _ hs,
    tsum_eq_zero_add' CompleteLattice.summable, add_apply, smul_apply, smul_eq_mul,
    torusKilledGreenPostStep_def, Measure.sum_apply _ hs]
  have h0 : ENNReal.ofReal ((1 - α) * α ^ 0) * ((torusConvPow μ 0).map (a + ·)) s =
      (ENNReal.ofReal (1 - α) • Measure.dirac a) s := by
    rw [torusConvPow_zero, Measure.map_dirac' (measurable_const_add a), pow_zero, mul_one,
      add_zero, smul_apply, smul_eq_mul]
  rw [h0]

/-- Total mass of `torusKilledGreenPostStep μ α a` is `ENNReal.ofReal α`, so `IsFiniteMeasure`. -/
theorem torusKilledGreenPostStep_univ {d : ℕ}
    (μ : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (a : UnitAddTorus (Fin d)) :
    torusKilledGreenPostStep μ α a Set.univ = ENNReal.ofReal α := by
  rw [torusKilledGreenPostStep_def, Measure.sum_apply _ MeasurableSet.univ]
  have hterm (t : ℕ) : (ENNReal.ofReal ((1 - α) * α ^ (t + 1)) •
      ((torusConvPow μ (t + 1)).map (a + ·))) Set.univ =
      ENNReal.ofReal ((1 - α) * α ^ (t + 1)) := by
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_const_add a) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
  simp_rw [hterm]
  have hsum : HasSum (fun t : ℕ ↦ (1 - α) * α ^ (t + 1)) α := by
    convert ((hasSum_geometric_of_lt_one hα0 hα1).mul_left α).mul_left (1 - α) using 1
    · ext t; rw [pow_succ']
    · have h1α : 1 - α ≠ 0 := by linarith
      field_simp [h1α]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg (by linarith) (pow_nonneg hα0 (t + 1)))
    hsum.summable, hsum.tsum_eq]

/-- Fourier integral of `torusKilledGreenPostStep μ α a` at mode $r \in \mathbb{Z}^d$. -/
theorem integral_mFourier_torusKilledGreenPostStep {d : ℕ}
    (μ : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (r : Fin d → ℤ) (a : UnitAddTorus (Fin d)) :
    ∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier r b
        ∂(torusKilledGreenPostStep μ α a) =
      ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - torusCharFun μ r))⁻¹ - ((1 - α : ℝ) : ℂ)) *
        UnitAddTorus.mFourier r a := by
  have hfin : IsFiniteMeasure (torusKilledGreenPostStep μ α a) :=
    ⟨by rw [torusKilledGreenPostStep_univ μ hα0 hα1 a]; exact ENNReal.ofReal_lt_top⟩
  have hsplit := torusKilledGreenMeasure_eq_dirac_add_postStep μ α a
  have hint_dir : Integrable (fun b : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier r b)
      (ENNReal.ofReal (1 - α) • Measure.dirac a) := by
    have : IsFiniteMeasure (ENNReal.ofReal (1 - α) • Measure.dirac a) := ⟨by simp⟩
    exact (UnitAddTorus.mFourier r).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_post : Integrable (fun b : UnitAddTorus (Fin d) ↦ UnitAddTorus.mFourier r b)
      (torusKilledGreenPostStep μ α a) :=
    (UnitAddTorus.mFourier r).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hadd := integral_add_measure hint_dir hint_post
  rw [← hsplit, integral_mFourier_torusKilledGreenMeasure μ hα0 hα1 r a,
    integral_smul_measure, ENNReal.toReal_ofReal (by linarith), Complex.real_smul,
    integral_dirac] at hadd
  calc ∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier r b ∂(torusKilledGreenPostStep μ α a)
      = (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - torusCharFun μ r))⁻¹ * UnitAddTorus.mFourier r a -
        ((1 - α : ℝ) : ℂ) * UnitAddTorus.mFourier r a := eq_sub_of_add_eq' hadd.symm
    _ = _ := by ring

private lemma mFourierCoeff_of_killedGreenPostStepDensity {d : ℕ}
    (μ : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (a : UnitAddTorus (Fin d))
    (g : UnitAddTorus (Fin d) → ℝ) (hg_meas : AEMeasurable g volume)
    (hg_nn : ∀ᵐ b ∂volume, 0 ≤ g b)
    (hg_dens : torusKilledGreenPostStep μ α a =
      volume.withDensity (fun b ↦ ENNReal.ofReal (g b))) (r : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun b ↦ (g b : ℂ)) r =
      ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - torusCharFun μ (-r)))⁻¹ - ((1 - α : ℝ) : ℂ)) *
        UnitAddTorus.mFourier (-r) a := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hcongr : (∫ b : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-r) b • (g b : ℂ)) =
      ∫ b : UnitAddTorus (Fin d), g b • UnitAddTorus.mFourier (-r) b :=
    integral_congr_ae (Filter.Eventually.of_forall fun b ↦ by
      dsimp only; rw [smul_eq_mul, Complex.real_smul, mul_comm])
  rw [hcongr, ← TauCeti.Probability.integral_withDensity_ofReal hg_meas hg_nn, ← hg_dens]
  exact integral_mFourier_torusKilledGreenPostStep μ hα0 hα1 (-r) a

private lemma hasSum_mFourier_series_L2_vol {d : ℕ}
    (f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    HasSum (fun r : Fin d → ℤ ↦ UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin d) → ℂ) r •
      ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℂ
        (UnitAddTorus.mFourier r)) f := by
  have hgen : ∀ {μ₁ μ₂ : Measure (UnitAddTorus (Fin d))} [IsProbabilityMeasure μ₁]
      [IsProbabilityMeasure μ₂] (h : μ₁ = μ₂) (g : Lp ℂ 2 μ₁),
      (∀ g' : Lp ℂ 2 μ₂, HasSum (fun r : Fin d → ℤ ↦ UnitAddTorus.mFourierCoeff
        (g' : UnitAddTorus (Fin d) → ℂ) r •
        ContinuousMap.toLp 2 μ₂ ℂ (UnitAddTorus.mFourier r)) g') →
      HasSum (fun r : Fin d → ℤ ↦ UnitAddTorus.mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) r •
        ContinuousMap.toLp 2 μ₁ ℂ (UnitAddTorus.mFourier r)) g := fun h g H ↦ by
    subst h; exact H g
  exact hgen (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d)) f
    UnitAddTorus.hasSum_mFourier_series_L2

/-- **Proposition `PropB` (`GaussianCircle21SPARevision.tex:534-554`)** for
`torusKilledGreenPostStep` in $L^2$. -/
theorem torusKilledGreenPostStep_hasSum_L2 {d : ℕ}
    (μ : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (a : UnitAddTorus (Fin d))
    (g : UnitAddTorus (Fin d) → ℝ) (hg_L2 : MemLp (fun b ↦ (g b : ℂ)) 2 volume)
    (hg_nn : ∀ᵐ b ∂volume, 0 ≤ g b)
    (hg_dens : torusKilledGreenPostStep μ α a =
      volume.withDensity (fun b ↦ ENNReal.ofReal (g b))) :
    HasSum (fun r : Fin d → ℤ ↦
        (((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - torusCharFun μ r))⁻¹ - ((1 - α : ℝ) : ℂ)) *
          UnitAddTorus.mFourier r a) • ContinuousMap.toLp 2
            (volume : Measure (UnitAddTorus (Fin d))) ℂ (UnitAddTorus.mFourier (-r)))
      (hg_L2.toLp (fun b ↦ (g b : ℂ))) := by
  have hg_meas : AEMeasurable g volume := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      Complex.measurable_re.comp_aemeasurable hg_L2.aestronglyMeasurable.aemeasurable
  have hL2 := hasSum_mFourier_series_L2_vol (hg_L2.toLp (fun b ↦ (g b : ℂ)))
  have hcoeff (r : Fin d → ℤ) :
      UnitAddTorus.mFourierCoeff (hg_L2.toLp (fun b ↦ (g b : ℂ)) : UnitAddTorus (Fin d) → ℂ) r =
        ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - torusCharFun μ (-r)))⁻¹ - ((1 - α : ℝ) : ℂ)) *
          UnitAddTorus.mFourier (-r) a := by
    rw [← mFourierCoeff_of_killedGreenPostStepDensity μ hα0 hα1 a g hg_meas hg_nn hg_dens r,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine integral_congr_ae ?_; filter_upwards [hg_L2.coeFn_toLp] with b hb; rw [hb]
  simp_rw [hcoeff] at hL2
  exact (Equiv.neg (Fin d → ℤ)).hasSum_iff.mp (hL2.congr_fun fun r ↦ by simp [neg_neg])

/-- **Proposition `PropB` (`GaussianCircle21SPARevision.tex:534-554`)** pointwise
expansion for `torusKilledGreenPostStep`. -/
theorem torusKilledGreenPostStep_hasSum_apply {d : ℕ}
    (μ : Measure (UnitAddTorus (Fin d))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (a : UnitAddTorus (Fin d))
    (g : C(UnitAddTorus (Fin d), ℝ)) (hg_nn : ∀ b, 0 ≤ g b)
    (hg_dens : torusKilledGreenPostStep μ α a =
      volume.withDensity (fun b ↦ ENNReal.ofReal (g b)))
    (hsum : Summable fun r : Fin d → ℤ ↦
      ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - torusCharFun μ (-r)))⁻¹ - ((1 - α : ℝ) : ℂ)) *
        UnitAddTorus.mFourier (-r) a)
    (b : UnitAddTorus (Fin d)) :
    HasSum (fun r : Fin d → ℤ ↦
        ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - torusCharFun μ r))⁻¹ - ((1 - α : ℝ) : ℂ)) *
          UnitAddTorus.mFourier r (a - b))
      (g b : ℂ) := by
  let gC : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hcoeff : UnitAddTorus.mFourierCoeff gC = fun r : Fin d → ℤ ↦
      ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - torusCharFun μ (-r)))⁻¹ - ((1 - α : ℝ) : ℂ)) *
        UnitAddTorus.mFourier (-r) a := by
    ext r; exact mFourierCoeff_of_killedGreenPostStepDensity μ hα0 hα1 a g
      g.continuous.measurable.aemeasurable (Filter.Eventually.of_forall hg_nn) hg_dens r
  have hpt := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (hcoeff ▸ hsum) b
  rw [hcoeff] at hpt
  have hneg : HasSum (fun r : Fin d → ℤ ↦
      (((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - torusCharFun μ r))⁻¹ - ((1 - α : ℝ) : ℂ)) *
        UnitAddTorus.mFourier r a) • UnitAddTorus.mFourier (-r) b) (g b : ℂ) :=
    (Equiv.neg (Fin d → ℤ)).hasSum_iff.mp (hpt.congr_fun fun r ↦ by simp [neg_neg])
  refine hneg.congr_fun fun r ↦ ?_
  have hsub : UnitAddTorus.mFourier r (a - b) =
      UnitAddTorus.mFourier r a * UnitAddTorus.mFourier (-r) b := by
    rw [sub_eq_add_neg, UnitAddTorus.mFourier_apply_add]
    congr 1; simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply,
      fourier_apply, smul_neg, neg_smul]
  rw [hsub, smul_eq_mul]; ring

/-! ### 5. Uniform One-Step Mixing Examples (`Example \ref{Ex:1}`) -/

/-- **Example `Ex:1` (discrete, `GaussianCircle21SPARevision.tex:556-560`)**: for the uniform step
distribution on
$\mathbb{Z}_q^d$, $\rho_r = \delta_{r, 0}$. -/
theorem charFuncZMod_uniform (q d : ℕ) [NeZero q] (r : Fin d → ZMod q) :
    charFuncZMod (fun _ : Fin d → ZMod q ↦ 1 / (q : ℝ) ^ d) r = if r = 0 then 1 else 0 := by
  have hq : (q : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne q))
  rw [charFuncZMod_def]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_natCast,
    ← Finset.mul_sum]
  simp_rw [innerZMod_comm _ r, sum_rootOfUnity_inner_eq_ite]
  split_ifs with hr
  · field_simp [hq]
  · simp

/-- One-step mixing on $\mathbb{Z}_q^d$: for uniform $P_{xy} = q^{-d}$,
$(P^{t+1})_{xy} = q^{-d}$ for every $t \in \mathbb{N}$. -/
theorem uniformMatrix_pow_succ (q d : ℕ) [NeZero q] (t : ℕ) (x y : Fin d → ZMod q) :
    ((Matrix.of (fun _ _ : Fin d → ZMod q ↦ 1 / (q : ℝ) ^ d)) ^ (t + 1)) x y =
      1 / (q : ℝ) ^ d := by
  have hq : (q : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne q))
  induction t generalizing x y with
  | zero => simp
  | succ t ih => rw [pow_succ, Matrix.mul_apply]; simp_rw [ih]; simp [ZMod.card, hq]

/-- **Example `Ex:1` (discrete, `GaussianCircle21SPARevision.tex:559`)**: for the uniform walk on
$\mathbb{Z}_q^d$, $(1 - \alpha) G(x, y; \alpha) = (1 - \alpha)\delta_{xy} + \alpha q^{-d}$. -/
theorem killedGreenMatrix_uniform (q d : ℕ) [NeZero q]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (x y : Fin d → ZMod q) :
    (1 - α) * killedGreenMatrix
        (Matrix.of (fun _ _ : Fin d → ZMod q ↦ 1 / (q : ℝ) ^ d)) α x y =
      (if x = y then 1 - α else 0) + α / (q : ℝ) ^ d := by
  let P : Matrix (Fin d → ZMod q) (Fin d → ZMod q) ℝ := Matrix.of fun _ _ ↦ 1 / (q : ℝ) ^ d
  have hP : ProbabilityTheory.IsStochasticMatrix P := by
    rw [ProbabilityTheory.isStochasticMatrix_iff]
    have hq : (q : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne q))
    exact ⟨fun _ _ ↦ by dsimp [P]; positivity, fun _ ↦ by simp [P, ZMod.card, hq]⟩
  rw [killedGreenMatrix_def, (summable_killedGreenMatrix_term hP hα0 hα1 x y).tsum_eq_zero_add]
  have hshift : ∑' t : ℕ, α ^ (t + 1) * (P ^ (t + 1)) x y =
      (α / (q : ℝ) ^ d) * ∑' t : ℕ, α ^ t := by
    have hterm : ∀ t : ℕ, α ^ (t + 1) * (P ^ (t + 1)) x y = (α / (q : ℝ) ^ d) * α ^ t :=
      fun t ↦ by rw [uniformMatrix_pow_succ q d t x y, pow_succ']; ring
    simp_rw [hterm, tsum_mul_left]
  rw [pow_zero, one_mul, pow_zero, Matrix.one_apply, hshift, tsum_geometric_of_lt_one hα0 hα1]
  have h1α : 1 - α ≠ 0 := by linarith
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]; field_simp [h1α]
  · simp only [hxy, ↓reduceIte, zero_add]; field_simp [h1α]

/-- **Example `Ex:1` (torus, `GaussianCircle21SPARevision.tex:561-565`)**: for Haar probability
measure `volume` on
`UnitAddTorus (Fin d)`, $\rho_r = \delta_{r, 0}$. -/
theorem torusCharFun_volume (d : ℕ) (r : Fin d → ℤ) :
    torusCharFun (volume : Measure (UnitAddTorus (Fin d))) r = if r = 0 then 1 else 0 := by
  rw [torusCharFun_def, TauCeti.UnitAddTorus.integral_mFourier]

theorem torusWalkKernel_volume (d : ℕ) (a : UnitAddTorus (Fin d)) :
    torusWalkKernel (volume : Measure (UnitAddTorus (Fin d))) a = volume := by
  rw [torusWalkKernel_apply]
  exact (measurePreserving_add_left (volume : Measure (UnitAddTorus (Fin d))) a).map_eq

theorem torusConvPow_volume_succ (d t : ℕ) :
    torusConvPow (volume : Measure (UnitAddTorus (Fin d))) (t + 1) = volume := by
  induction t with
  | zero =>
      rw [torusConvPow_succ, torusConvPow_zero,
        Measure.dirac_bind (torusWalkKernel (volume : Measure (UnitAddTorus (Fin d)))).measurable,
        torusWalkKernel_volume]
  | succ t ih =>
      rw [torusConvPow_succ, ih]
      exact torusWalkKernel_invariant_volume (volume : Measure (UnitAddTorus (Fin d)))

/-- **Example `Ex:1` (torus, `GaussianCircle21SPARevision.tex:563`)**: for the uniform (Haar) step
distribution on $\mathbb{T}^d$, $(1 - \alpha) G(a, db; \alpha) = (1 - \alpha)\delta_a +
\alpha\,\mathrm{volume}$. -/
theorem torusKilledGreenMeasure_volume (d : ℕ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (a : UnitAddTorus (Fin d)) :
    torusKilledGreenMeasure (volume : Measure (UnitAddTorus (Fin d))) α a =
      ENNReal.ofReal (1 - α) • Measure.dirac a + ENNReal.ofReal α • volume := by
  ext s hs
  rw [torusKilledGreenMeasure_def, Measure.sum_apply _ hs,
    tsum_eq_zero_add' CompleteLattice.summable]
  have h0 : (ENNReal.ofReal ((1 - α) * α ^ 0) •
      ((torusConvPow (volume : Measure (UnitAddTorus (Fin d))) 0).map (a + ·))) s =
      ENNReal.ofReal (1 - α) * Measure.dirac a s := by
    rw [torusConvPow_zero, Measure.map_dirac' (measurable_const_add a), pow_zero, mul_one,
      add_zero, smul_apply, smul_eq_mul]
  have hsucc : ∀ t : ℕ,
      (ENNReal.ofReal ((1 - α) * α ^ (t + 1)) •
        ((torusConvPow (volume : Measure (UnitAddTorus (Fin d))) (t + 1)).map (a + ·))) s =
        ENNReal.ofReal ((1 - α) * α ^ (t + 1)) * volume s := fun t ↦ by
    rw [torusConvPow_volume_succ,
      (measurePreserving_add_left (volume : Measure (UnitAddTorus (Fin d))) a).map_eq,
      smul_apply, smul_eq_mul]
  simp_rw [h0, hsucc, ENNReal.tsum_mul_right]
  have hgeom : ∑' t : ℕ, ENNReal.ofReal ((1 - α) * α ^ (t + 1)) = ENNReal.ofReal α := by
    have hnn : ∀ t : ℕ, 0 ≤ (1 - α) * α ^ (t + 1) :=
      fun t ↦ mul_nonneg (by linarith) (pow_nonneg hα0 (t + 1))
    have hsum : HasSum (fun t : ℕ ↦ (1 - α) * α ^ (t + 1)) α := by
      convert ((hasSum_geometric_of_lt_one hα0 hα1).mul_left α).mul_left (1 - α) using 1
      · ext t; rw [pow_succ']
      · have h1α : 1 - α ≠ 0 := by linarith
        field_simp [h1α]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq]
  rw [hgeom, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

/-- For the uniform (Haar) step distribution on $\mathbb{T}^d$, the post-step measure
`torusKilledGreenPostStep volume α a` equals `volume.withDensity (fun _ ↦ ENNReal.ofReal α)`,
witnessing non-vacuity of `torusKilledGreenPostStep_hasSum_L2` and
`torusKilledGreenPostStep_hasSum_apply` for every $d \ge 0$ and $\alpha \in [0, 1)$. -/
theorem torusKilledGreenPostStep_volume (d : ℕ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (a : UnitAddTorus (Fin d)) :
    torusKilledGreenPostStep (volume : Measure (UnitAddTorus (Fin d))) α a =
      volume.withDensity (fun _ ↦ ENNReal.ofReal α) := by
  ext s hs
  rw [torusKilledGreenPostStep_def, Measure.sum_apply _ hs, withDensity_apply _ hs,
    setLIntegral_const]
  have hsucc (t : ℕ) :
      (ENNReal.ofReal ((1 - α) * α ^ (t + 1)) •
        ((torusConvPow (volume : Measure (UnitAddTorus (Fin d))) (t + 1)).map (a + ·))) s =
        ENNReal.ofReal ((1 - α) * α ^ (t + 1)) * volume s := by
    rw [torusConvPow_volume_succ,
      (measurePreserving_add_left (volume : Measure (UnitAddTorus (Fin d))) a).map_eq,
      smul_apply, smul_eq_mul]
  rw [tsum_congr hsucc, ENNReal.tsum_mul_right]
  have hgeom : ∑' t : ℕ, ENNReal.ofReal ((1 - α) * α ^ (t + 1)) = ENNReal.ofReal α := by
    have hnn : ∀ t : ℕ, 0 ≤ (1 - α) * α ^ (t + 1) :=
      fun t ↦ mul_nonneg (by linarith) (pow_nonneg hα0 (t + 1))
    have hsum : HasSum (fun t : ℕ ↦ (1 - α) * α ^ (t + 1)) α := by
      convert ((hasSum_geometric_of_lt_one hα0 hα1).mul_left α).mul_left (1 - α) using 1
      · ext t; rw [pow_succ']
      · have h1α : 1 - α ≠ 0 := by linarith
        field_simp [h1α]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq]
  rw [hgeom, mul_comm]

end

end Papers.arxiv_2602_19469
