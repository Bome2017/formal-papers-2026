module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert J. Kunsch, Marcin Wnuk, "Sharp
   bounds for non-adaptive randomized approximation of high-dimensional vectors",
   arXiv:2608.00148, https://arxiv.org/abs/2608.00148, DOI:
   https://doi.org/10.1016/j.jco.2026.102100. Original paper copyright (c) 2027 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_00148.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Denoised Randomized Linear Sketching Upper Bounds

This module formalizes under standard Lean axioms the non-asymptotic upper error and
$\varepsilon$-complexity bounds for approximating finite-dimensional sequence-space embeddings
$\ell_p^m \hookrightarrow \ell_q^m$ in the noisy-vector regime $2 \le p < q \le \infty$ by
randomized non-adaptive algorithms.

We construct an explicit denoised Rademacher linear sketching algorithm combining $n$ random
$\{\pm 1\}$-linear measurements with coordinatewise soft-thresholding reconstruction, establish
sub-Gaussian coordinate-noise concentration via finite-sum moment generating function bounds, and
combine this randomized estimator with exact coordinate recovery (for $n \ge m$) and the zero
algorithm (for small information budgets) to obtain matching upper bounds on the $n$-th minimal
randomized error and $\varepsilon$-complexity.

## Main declarations

* `Papers.arxiv_2608_00148.softThreshold`: coordinatewise soft-thresholding operator
  $u \mapsto \max(u - \tau, 0) - \max(-u - \tau, 0)$, accompanied by `softThreshold_def`,
  `continuous_softThreshold`, `abs_softThreshold_le`, and `abs_softThreshold_add_sub_le`.
* `Papers.arxiv_2608_00148.rademacherSoftAlg`: explicit randomized non-adaptive soft-thresholding
  Rademacher linear sketching algorithm of worst-case cardinality $n$, with
  `rademacherSoftAlg_worstCard` and `rademacherSoftAlg_errorENNReal_le`.
* `Papers.arxiv_2608_00148.upperBoundAlg`: combined randomized non-adaptive algorithm for all
  budgets $n$ and dimensions $m$, with `upperBoundAlg_def`, `upperBoundAlg_worstCard_le`, and
  `upperBoundAlg_errorENNReal_le`.
* `Papers.arxiv_2608_00148.nthMinimalError_le_upper`: explicit non-asymptotic upper bound on
  $e^{\mathrm{ran},\mathrm{nonada}}(n, \ell_p^m \hookrightarrow \ell_q^m)$ for
  $2 \le p < q \le \infty$.
* `Papers.arxiv_2608_00148.epsComplexity_le_upper`: explicit non-asymptotic upper bound on
  $n^{\mathrm{ran},\mathrm{nonada}}(\varepsilon, \ell_p^m \hookrightarrow \ell_q^m)$ for
  $2 \le p < q \le \infty$ and $\varepsilon \in (0, 1]$.

## Source correspondence

* `paper4.tex`, Section 1 and Section 3: upper error and $\varepsilon$-complexity bounds for
  randomized non-adaptive
  approximation of $\ell_p^m \hookrightarrow \ell_q^m$ ($2 \le p < q \le \infty$) via denoised
  randomized linear sketching.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace Papers.arxiv_2608_00148

/-! ### Coordinatewise soft-thresholding -/

/-- Coordinatewise soft-thresholding operator shrinking $u \in \mathbb{R}$ toward zero by
threshold $\tau$. -/
def softThreshold (τ u : ℝ) : ℝ :=
  max (u - τ) 0 - max (-u - τ) 0

/-- Unfolding lemma for `softThreshold`. -/
theorem softThreshold_def (τ u : ℝ) :
    softThreshold τ u = max (u - τ) 0 - max (-u - τ) 0 := by
  rfl

private lemma softThreshold_of_abs_le {τ u : ℝ} (hu : |u| ≤ τ) :
    softThreshold τ u = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hu
  rw [softThreshold_def, max_eq_right (by linarith), max_eq_right (by linarith), sub_zero]

private lemma softThreshold_of_gt {τ u : ℝ} (hτ : 0 ≤ τ) (hu : τ < u) :
    softThreshold τ u = u - τ := by
  rw [softThreshold_def, max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]

private lemma softThreshold_of_lt_neg {τ u : ℝ} (hτ : 0 ≤ τ) (hu : u < -τ) :
    softThreshold τ u = u + τ := by
  rw [softThreshold_def, max_eq_right (by linarith), max_eq_left (by linarith)]
  ring

/-- Continuity of coordinatewise soft-thresholding $u \mapsto \mathrm{softThreshold}(\tau, u)$. -/
@[fun_prop]
theorem continuous_softThreshold (τ : ℝ) : Continuous (softThreshold τ) := by
  unfold softThreshold
  exact ((continuous_id.sub continuous_const).max continuous_const).sub
    ((continuous_id.neg.sub continuous_const).max continuous_const)

/-- Soft-thresholding with a nonnegative threshold never increases magnitude:
$|\mathrm{softThreshold}(\tau, u)| \le |u|$. -/
theorem abs_softThreshold_le {τ : ℝ} (hτ : 0 ≤ τ) (u : ℝ) :
    |softThreshold τ u| ≤ |u| := by
  rcases le_or_gt |u| τ with hle | hgt
  · rw [softThreshold_of_abs_le hle, abs_zero]
    exact abs_nonneg u
  · rcases lt_abs.mp hgt with hu | hu
    · rw [softThreshold_of_gt hτ hu, abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith
    · have hu' : u < -τ := by linarith
      rw [softThreshold_of_lt_neg hτ hu', abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith

/-- Deterministic denoising bound for coordinatewise soft-thresholding: when the additive noise $z$
satisfies $|z| \le \tau$ with $\tau \ge 0$, the reconstruction error is simultaneously bounded by
$|x|$ and by $2\tau$. -/
theorem abs_softThreshold_add_sub_le {τ x z : ℝ} (hτ : 0 ≤ τ) (hz : |z| ≤ τ) :
    |softThreshold τ (x + z) - x| ≤ min |x| (2 * τ) := by
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  refine le_min ?_ ?_
  · rcases le_or_gt |x + z| τ with hle | hgt
    · rw [softThreshold_of_abs_le hle, zero_sub, abs_neg]
    · rcases lt_abs.mp hgt with hpos | hneg
      · rw [softThreshold_of_gt hτ hpos]
        have hx_pos : 0 < x := by linarith
        rw [abs_of_pos hx_pos, abs_le]
        constructor <;> linarith
      · have hneg' : x + z < -τ := by linarith
        rw [softThreshold_of_lt_neg hτ hneg']
        have hx_neg : x < 0 := by linarith
        rw [abs_of_neg hx_neg, abs_le]
        constructor <;> linarith
  · rcases le_or_gt |x + z| τ with hle | hgt
    · obtain ⟨hxz1, hxz2⟩ := abs_le.mp hle
      rw [softThreshold_of_abs_le hle, zero_sub, abs_neg, abs_le]
      constructor <;> linarith
    · rcases lt_abs.mp hgt with hpos | hneg
      · rw [softThreshold_of_gt hτ hpos, abs_le]
        constructor <;> linarith
      · have hneg' : x + z < -τ := by linarith
        rw [softThreshold_of_lt_neg hτ hneg', abs_le]
        constructor <;> linarith

/-! ### Explicit Rademacher soft-thresholding algorithm -/

private abbrev RademacherSample (n m : ℕ) : Type := Fin n × Fin m → Bool

private def rademacherSign (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma rademacherSign_mul_self (b : Bool) :
    rademacherSign b * rademacherSign b = 1 := by
  cases b <;> norm_num [rademacherSign]

private lemma abs_rademacherSign (b : Bool) :
    |rademacherSign b| = 1 := by
  cases b <;> norm_num [rademacherSign]

private lemma rademacherSign_beq (b₁ b₂ : Bool) :
    rademacherSign (b₁ == b₂) = rademacherSign b₁ * rademacherSign b₂ := by
  cases b₁ <;> cases b₂ <;> norm_num [rademacherSign]

private instance discreteMeasurableSpace_rademacherSample (n m : ℕ) :
    DiscreteMeasurableSpace (RademacherSample n m) := by
  refine ⟨fun s ↦ ?_⟩
  have hs : s = ⋃ ω ∈ s.toFinite.toFinset, ({ω} : Set (RademacherSample n m)) := by
    ext ω
    simp
  rw [hs]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun ω _ ↦ measurableSet_singleton ω

private def rademacherProb (n m : ℕ) : MeasureTheory.Measure (RademacherSample n m) :=
  (Fintype.card (RademacherSample n m) : ℝ≥0∞)⁻¹ •
    ∑ ω : RademacherSample n m, MeasureTheory.Measure.dirac ω

private instance isProbabilityMeasure_rademacherProb (n m : ℕ) :
    MeasureTheory.IsProbabilityMeasure (rademacherProb n m) where
  measure_univ := by
    suffices ((2 : ℝ≥0∞) ^ (n * m))⁻¹ * 2 ^ (n * m) = 1 by
      simpa [rademacherProb]
    exact ENNReal.inv_mul_cancel (pow_ne_zero _ two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)

private lemma lintegral_ofReal_rademacherProb {n m : ℕ} {g : RademacherSample n m → ℝ}
    (hg : ∀ ω, 0 ≤ g ω) :
    (∫⁻ ω, ENNReal.ofReal (g ω) ∂rademacherProb n m) =
      ENNReal.ofReal
        ((∑ ω : RademacherSample n m, g ω) / (Fintype.card (RademacherSample n m) : ℝ)) := by
  have hcard_pos : (0 : ℝ) < Fintype.card (RademacherSample n m) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ ↦ false⟩)
  have hmeas : Measurable fun ω : RademacherSample n m ↦ ENNReal.ofReal (g ω) :=
    Measurable.of_discrete
  rw [rademacherProb, MeasureTheory.lintegral_smul_measure,
    MeasureTheory.lintegral_finsetSum_measure, smul_eq_mul]
  have hdirac :
      (∑ ω : RademacherSample n m,
          ∫⁻ ω', ENNReal.ofReal (g ω') ∂MeasureTheory.Measure.dirac ω) =
        ∑ ω : RademacherSample n m, ENNReal.ofReal (g ω) :=
    Finset.sum_congr rfl fun ω _ ↦ MeasureTheory.lintegral_dirac' ω hmeas
  rw [hdirac, ← ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ hg ω]
  have hinv : (Fintype.card (RademacherSample n m) : ℝ≥0∞)⁻¹ =
      ENNReal.ofReal ((Fintype.card (RademacherSample n m) : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hcard_pos, ENNReal.ofReal_natCast]
  rw [hinv, ← ENNReal.ofReal_mul (inv_nonneg.mpr hcard_pos.le), inv_mul_eq_div]

private def rademacherInfo (p : ℝ≥0∞) (m n : ℕ) (ω : RademacherSample n m) :
    LpSpace p m →ₗ[ℝ] (Fin n → ℝ) where
  toFun x r := ∑ ℓ : Fin m, rademacherSign (ω (r, ℓ)) * x ℓ
  map_add' x y := by
    ext r
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext r
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring

private def rademacherRecon (q : ℝ≥0∞) (m n : ℕ) (τ : ℝ) (ω : RademacherSample n m)
    (y : Fin n → ℝ) : LpSpace q m :=
  WithLp.toLp q fun j : Fin m ↦
    softThreshold τ ((1 / (n : ℝ)) * ∑ r : Fin n, rademacherSign (ω (r, j)) * y r)

private lemma measurable_rademacherRecon (q : ℝ≥0∞) (m n : ℕ) (τ : ℝ)
    (ω : RademacherSample n m) :
    Measurable (rademacherRecon q m n τ ω) := by
  refine (WithLp.measurable_toLp q (Fin m → ℝ)).comp (Continuous.measurable ?_)
  refine continuous_pi fun j ↦ (continuous_softThreshold τ).comp ?_
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun r _ ↦ ?_)
  exact continuous_const.mul (continuous_apply r)

private def rademacherSoftDetAlg (p q : ℝ≥0∞) (m n : ℕ) (τ : ℝ)
    (ω : RademacherSample n m) : DetNonadaAlg p q m n where
  info := rademacherInfo p m n ω
  recon := rademacherRecon q m n τ ω
  measurable_comp :=
    (measurable_rademacherRecon q m n τ ω).comp (measurable_linearMap_lpSpace _)

private lemma measurable_uncurry_of_countable {Ω X Y : Type*} [Countable Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {f : Ω → X → Y} (hf : ∀ ω, Measurable (f ω)) :
    Measurable (fun ωx : Ω × X ↦ f ωx.1 ωx.2) := by
  intro t ht
  have hpre : (fun ωx : Ω × X ↦ f ωx.1 ωx.2) ⁻¹' t =
      ⋃ ω : Ω, ({ω} : Set Ω) ×ˢ (f ω ⁻¹' t) := by
    ext ⟨ω, x⟩
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun ω ↦ MeasurableSet.of_discrete.prod (hf ω ht)

/-- Explicit randomized non-adaptive algorithm combining $n$ uniform $\{\pm 1\}$ Rademacher linear
measurements with coordinatewise soft-thresholding at threshold $\tau$. -/
def rademacherSoftAlg (p q : ℝ≥0∞) (m n : ℕ) (τ : ℝ) : RanNonadaAlg p q m where
  Sample := RademacherSample n m
  instMeasurableSpace := inferInstance
  prob := rademacherProb n m
  instIsProbabilityMeasure := inferInstance
  card := fun _ ↦ n
  measurable_card := measurable_const
  alg := rademacherSoftDetAlg p q m n τ
  measurable_eval :=
    measurable_uncurry_of_countable fun ω ↦ (rademacherSoftDetAlg p q m n τ ω).measurable_eval

/-- Worst-case cardinality of `rademacherSoftAlg` equals $n$. -/
@[simp]
theorem rademacherSoftAlg_worstCard (p q : ℝ≥0∞) (m n : ℕ) (τ : ℝ) :
    (rademacherSoftAlg p q m n τ).worstCard = (n : ℕ∞) := by
  rw [worstCard_def]
  have : Nonempty (rademacherSoftAlg p q m n τ).Sample := ⟨fun _ ↦ false⟩
  exact ciSup_const (a := (n : ℕ∞))

/-! ### Finite-sum Hoeffding concentration for coordinate sketch noise -/

private def sketchEst {p : ℝ≥0∞} {m : ℕ} (n : ℕ) (x : LpSpace p m) (j : Fin m)
    (ω : RademacherSample n m) : ℝ :=
  (1 / (n : ℝ)) *
    ∑ r : Fin n, rademacherSign (ω (r, j)) * ∑ ℓ : Fin m, rademacherSign (ω (r, ℓ)) * x ℓ

private def sketchNoise {p : ℝ≥0∞} {m : ℕ} (n : ℕ) (x : LpSpace p m) (j : Fin m)
    (ω : RademacherSample n m) : ℝ :=
  sketchEst n x j ω - x j

private lemma rademacherSoftAlg_eval_apply {p q : ℝ≥0∞} {m n : ℕ} (τ : ℝ)
    (ω : RademacherSample n m) (x : LpSpace p m) (j : Fin m) :
    (rademacherSoftAlg p q m n τ).eval ω x j =
      softThreshold τ (x j + sketchNoise n x j ω) := by
  have hadd : x j + sketchNoise n x j ω = sketchEst n x j ω := add_sub_cancel _ _
  rw [hadd]
  simp [RanNonadaAlg.eval_apply, DetNonadaAlg.eval_apply, rademacherSoftAlg,
    rademacherSoftDetAlg, rademacherRecon, rademacherInfo, sketchEst]

private lemma sketchNoise_eq_sum {p : ℝ≥0∞} {m n : ℕ} (hn : 1 ≤ n) (x : LpSpace p m)
    (j : Fin m) (ω : RademacherSample n m) :
    sketchNoise n x j ω =
      ∑ r : Fin n, (1 / (n : ℝ)) *
        ∑ ℓ ∈ Finset.univ.erase j,
          x ℓ * (rademacherSign (ω (r, j)) * rademacherSign (ω (r, ℓ))) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold sketchNoise sketchEst
  have hrow : ∀ r : Fin n,
      rademacherSign (ω (r, j)) * (∑ ℓ : Fin m, rademacherSign (ω (r, ℓ)) * x ℓ) =
        x j + ∑ ℓ ∈ Finset.univ.erase j,
          x ℓ * (rademacherSign (ω (r, j)) * rademacherSign (ω (r, ℓ))) := by
    intro r
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    congr 1
    · calc
        rademacherSign (ω (r, j)) * (rademacherSign (ω (r, j)) * x j)
          = (rademacherSign (ω (r, j)) * rademacherSign (ω (r, j))) * x j := by ring
        _ = x j := by rw [rademacherSign_mul_self, one_mul]
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      ring
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_add, ← Finset.mul_sum]
  have hcancel : 1 / (n : ℝ) * ((n : ℝ) * x j) = x j := by field_simp
  linarith

private def flipRow {m : ℕ} (j : Fin m) (v : Fin m → Bool) : Fin m → Bool :=
  fun ℓ ↦ if ℓ = j then v j else (v j == v ℓ)

private lemma flipRow_involutive {m : ℕ} (j : Fin m) :
    Function.Involutive (flipRow j) := by
  intro v
  ext ℓ
  by_cases hℓ : ℓ = j
  · simp [flipRow, hℓ]
  · simp only [flipRow, hℓ, ↓reduceIte]
    cases v j <;> cases v ℓ <;> rfl

private lemma sum_exp_row_le {m : ℕ} (j : Fin m) (x : Fin m → ℝ) (t : ℝ) :
    (∑ v : Fin m → Bool,
        Real.exp (t * ∑ ℓ ∈ Finset.univ.erase j,
          x ℓ * (rademacherSign (v j) * rademacherSign (v ℓ)))) ≤
      (2 : ℝ) ^ m * Real.exp ((t ^ 2 / 2) * ∑ ℓ : Fin m, (x ℓ) ^ 2) := by
  let e : (Fin m → Bool) ≃ (Fin m → Bool) := (flipRow_involutive j).toPerm
  let w : Fin m → ℝ := fun ℓ ↦ if ℓ = j then 0 else t * x ℓ
  have hreindex :
      (∑ v : Fin m → Bool,
          Real.exp (t * ∑ ℓ ∈ Finset.univ.erase j,
            x ℓ * (rademacherSign (v j) * rademacherSign (v ℓ)))) =
        ∏ ℓ : Fin m, ∑ b : Bool, Real.exp (w ℓ * rademacherSign b) := by
    rw [Fintype.prod_sum fun ℓ b ↦ Real.exp (w ℓ * rademacherSign b), ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ
      (fun ℓ ↦ w ℓ * rademacherSign (u ℓ)) (Finset.mem_univ j)]
    have hj0 : w j * rademacherSign (u j) = 0 := by simp [w]
    rw [hj0, zero_add]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hne : ℓ ≠ j := Finset.ne_of_mem_erase hℓ
    have hej : e u j = u j := by simp [e, flipRow]
    have heℓ : e u ℓ = (u j == u ℓ) := by simp [e, flipRow, hne]
    rw [hej, heℓ, rademacherSign_beq]
    simp only [w, hne, ↓reduceIte]
    calc
      t * (x ℓ * (rademacherSign (u j) * (rademacherSign (u j) * rademacherSign (u ℓ))))
        = t * x ℓ * (rademacherSign (u j) * rademacherSign (u j)) *
            rademacherSign (u ℓ) := by ring
      _ = t * x ℓ * rademacherSign (u ℓ) := by rw [rademacherSign_mul_self, mul_one]
  rw [hreindex]
  have hbool : ∀ ℓ : Fin m,
      (∑ b : Bool, Real.exp (w ℓ * rademacherSign b)) = 2 * Real.cosh (w ℓ) := by
    intro ℓ
    rw [Fintype.sum_bool, Real.cosh_eq]
    simp only [rademacherSign, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
    ring
  simp_rw [hbool, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    ∏ ℓ : Fin m, Real.cosh (w ℓ)
      ≤ ∏ ℓ : Fin m, Real.exp ((t * x ℓ) ^ 2 / 2) := by
        refine Finset.prod_le_prod₀ (fun ℓ _ ↦ (Real.cosh_pos (w ℓ)).le) fun ℓ _ ↦ ?_
        refine (Real.cosh_le_exp_half_sq (w ℓ)).trans (Real.exp_le_exp.mpr ?_)
        by_cases hℓ : ℓ = j
        · simp only [w, hℓ, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, zero_div]
          positivity
        · simp [w, hℓ]
    _ = Real.exp ((t ^ 2 / 2) * ∑ ℓ : Fin m, (x ℓ) ^ 2) := by
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        ring

private lemma sum_sq_le_m_rpow {p : ℝ≥0∞} {m : ℕ} (hp : 2 ≤ p) (hp_top : p ≠ ⊤) (hm : 1 ≤ m)
    {x : LpSpace p m} (hx : ‖x‖ ≤ 1) :
    (∑ ℓ : Fin m, (x ℓ) ^ 2) ≤ (m : ℝ) ^ (1 - 2 / p.toReal) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnorm2 := norm_lpEmbed_two_le hp hp_top hm hx
  have htwo_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have hsum_eq : ∑ ℓ : Fin m, (x ℓ) ^ 2 = ‖lpEmbed p 2 m x‖ ^ 2 := by
    rw [PiLp.norm_eq_sum htwo_pos (lpEmbed p 2 m x)]
    simp only [ENNReal.toReal_ofNat, lpEmbed_apply]
    have hsum_nn : 0 ≤ ∑ ℓ : Fin m, ‖x ℓ‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun ℓ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hsum_nn]
    norm_num
  have hnorm2_nn : 0 ≤ ‖lpEmbed p 2 m x‖ := by
    let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
    exact norm_nonneg _
  rw [hsum_eq]
  calc
    ‖lpEmbed p 2 m x‖ ^ 2
      ≤ ((m : ℝ) ^ ((1 : ℝ) / 2 - 1 / p.toReal)) ^ 2 :=
        pow_le_pow_left₀ hnorm2_nn hnorm2 2
    _ = (m : ℝ) ^ (1 - 2 / p.toReal) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm_pos.le]
        congr 1
        ring

private lemma sum_exp_sketchNoise_le {p : ℝ≥0∞} {m n : ℕ} (hp : 2 ≤ p) (hp_top : p ≠ ⊤)
    (hm : 1 ≤ m) (hn : 1 ≤ n) {x : LpSpace p m} (hx : ‖x‖ ≤ 1) (j : Fin m) (μ : ℝ) :
    (∑ ω : RademacherSample n m, Real.exp (μ * sketchNoise n x j ω)) ≤
      (Fintype.card (RademacherSample n m) : ℝ) *
        Real.exp ((μ ^ 2 / (2 * (n : ℝ))) * (m : ℝ) ^ (1 - 2 / p.toReal)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let t : ℝ := μ / (n : ℝ)
  let rowTerm : (Fin m → Bool) → ℝ := fun v ↦
    Real.exp (t * ∑ ℓ ∈ Finset.univ.erase j,
      x ℓ * (rademacherSign (v j) * rademacherSign (v ℓ)))
  have hexpand :
      (∑ ω : RademacherSample n m, Real.exp (μ * sketchNoise n x j ω)) =
        ∏ _ : Fin n, ∑ v : Fin m → Bool, rowTerm v := by
    rw [Fintype.prod_sum fun _ : Fin n ↦ rowTerm,
      ← Equiv.sum_comp (Equiv.curry (Fin n) (Fin m) Bool).symm]
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    rw [sketchNoise_eq_sum hn x j _, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp only [rowTerm]
    congr 1
    simp only [t, Equiv.curry_symm_apply, Function.uncurry_apply_pair]
    ring
  rw [hexpand, Finset.prod_const, Finset.card_fin]
  have hrow_nn : 0 ≤ ∑ v : Fin m → Bool, rowTerm v :=
    Finset.sum_nonneg fun v _ ↦ (Real.exp_pos _).le
  have hrow_le : (∑ v : Fin m → Bool, rowTerm v) ≤
      (2 : ℝ) ^ m * Real.exp ((t ^ 2 / 2) * (m : ℝ) ^ (1 - 2 / p.toReal)) := by
    refine (sum_exp_row_le j (WithLp.ofLp x) t).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (sum_sq_le_m_rpow hp hp_top hm hx) (by positivity)
  calc
    (∑ v : Fin m → Bool, rowTerm v) ^ n
      ≤ ((2 : ℝ) ^ m * Real.exp ((t ^ 2 / 2) * (m : ℝ) ^ (1 - 2 / p.toReal))) ^ n :=
        pow_le_pow_left₀ hrow_nn hrow_le n
    _ = (Fintype.card (RademacherSample n m) : ℝ) *
          Real.exp ((μ ^ 2 / (2 * (n : ℝ))) * (m : ℝ) ^ (1 - 2 / p.toReal)) := by
        rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
        have hcard : (Fintype.card (RademacherSample n m) : ℝ) = (2 : ℝ) ^ (m * n) := by
          simp [RademacherSample, Fintype.card_prod, Nat.mul_comm]
        rw [hcard]
        congr 2
        simp only [t]
        field_simp

private lemma card_bad_sketchNoise_le {p : ℝ≥0∞} {m n : ℕ} (hp : 2 ≤ p) (hp_top : p ≠ ⊤)
    (hm : 2 ≤ m) (hn : 1 ≤ n) {x : LpSpace p m} (hx : ‖x‖ ≤ 1) :
    let σ2 : ℝ := (m : ℝ) ^ (1 - 2 / p.toReal) / (n : ℝ)
    let τ : ℝ := Real.sqrt (8 * σ2 * Real.log (m : ℝ))
    (((Finset.univ.filter fun ω : RademacherSample n m ↦
        ¬ ∀ j : Fin m, |sketchNoise n x j ω| ≤ τ).card : ℝ) /
      (Fintype.card (RademacherSample n m) : ℝ)) ≤
        (m : ℝ) * (2 * ((m : ℝ) ^ 4)⁻¹) := by
  intro σ2 τ
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hσ2_pos : 0 < σ2 := div_pos (Real.rpow_pos_of_pos hm_pos _) hn_pos
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (by positivity)
  have hτ_sq : τ ^ 2 = 8 * σ2 * Real.log (m : ℝ) := Real.sq_sqrt (by positivity)
  have hcard_pos : (0 : ℝ) < Fintype.card (RademacherSample n m) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ ↦ false⟩)
  let lam : ℝ := τ / σ2
  have hlam_pos : 0 < lam := div_pos hτ_pos hσ2_pos
  have hexp_ratio :
      Real.exp ((lam ^ 2 / (2 * (n : ℝ))) * (m : ℝ) ^ (1 - 2 / p.toReal)) /
          Real.exp (lam * τ) =
        ((m : ℝ) ^ 4)⁻¹ := by
    rw [← Real.exp_sub]
    have hsub : (lam ^ 2 / (2 * (n : ℝ))) * (m : ℝ) ^ (1 - 2 / p.toReal) - lam * τ =
        -((4 : ℕ) * Real.log (m : ℝ)) := by
      have h1 : (m : ℝ) ^ (1 - 2 / p.toReal) = σ2 * (n : ℝ) := by
        simp only [σ2]
        field_simp
      rw [h1]
      simp only [lam]
      have h2 : (τ / σ2) ^ 2 / (2 * (n : ℝ)) * (σ2 * (n : ℝ)) - τ / σ2 * τ =
          -(τ ^ 2 / (2 * σ2)) := by
        field_simp
        ring
      rw [h2, hτ_sq]
      push_cast
      field_simp
      ring
    rw [hsub, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hm_pos]
  have htail_one : ∀ (j : Fin m) (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
      (((Finset.univ.filter fun ω : RademacherSample n m ↦
          τ < sgn * sketchNoise n x j ω).card : ℝ) /
        (Fintype.card (RademacherSample n m) : ℝ)) ≤ ((m : ℝ) ^ 4)⁻¹ := by
    intro j sgn hsgn
    let S := Finset.univ.filter fun ω : RademacherSample n m ↦ τ < sgn * sketchNoise n x j ω
    have hmarkov : (S.card : ℝ) * Real.exp (lam * τ) ≤
        ∑ ω : RademacherSample n m, Real.exp ((lam * sgn) * sketchNoise n x j ω) := by
      calc
        (S.card : ℝ) * Real.exp (lam * τ)
          = ∑ _ ∈ S, Real.exp (lam * τ) := by simp
        _ ≤ ∑ ω ∈ S, Real.exp ((lam * sgn) * sketchNoise n x j ω) := by
            refine Finset.sum_le_sum fun ω hω ↦ Real.exp_le_exp.mpr ?_
            have hlt : τ < sgn * sketchNoise n x j ω := (Finset.mem_filter.mp hω).2
            have hmul := mul_lt_mul_of_pos_left hlt hlam_pos
            linarith
        _ ≤ ∑ ω : RademacherSample n m, Real.exp ((lam * sgn) * sketchNoise n x j ω) :=
            Finset.sum_le_univ_sum_of_nonneg fun ω ↦ (Real.exp_pos _).le
    have hmgf := sum_exp_sketchNoise_le hp hp_top hm1 hn hx j (lam * sgn)
    have hsq_sgn : (lam * sgn) ^ 2 = lam ^ 2 := by
      rcases hsgn with rfl | rfl <;> ring
    rw [hsq_sgn] at hmgf
    have hcomb := hmarkov.trans hmgf
    rw [div_le_iff₀ hcard_pos]
    have hexp_pos : 0 < Real.exp (lam * τ) := Real.exp_pos _
    rw [← le_div_iff₀ hexp_pos] at hcomb
    refine hcomb.trans_eq ?_
    rw [mul_div_assoc, hexp_ratio, mul_comm]
  have htail_abs : ∀ j : Fin m,
      (((Finset.univ.filter fun ω : RademacherSample n m ↦
          τ < |sketchNoise n x j ω|).card : ℝ) /
        (Fintype.card (RademacherSample n m) : ℝ)) ≤ 2 * ((m : ℝ) ^ 4)⁻¹ := by
    intro j
    let S := Finset.univ.filter fun ω : RademacherSample n m ↦ τ < |sketchNoise n x j ω|
    let Spos := Finset.univ.filter fun ω : RademacherSample n m ↦ τ < 1 * sketchNoise n x j ω
    let Sneg := Finset.univ.filter fun ω : RademacherSample n m ↦ τ < (-1) * sketchNoise n x j ω
    have hsub : S ⊆ Spos ∪ Sneg := by
      intro ω hω
      simp only [S, Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union] at hω ⊢
      rcases lt_abs.mp hω with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hcard_le : (S.card : ℝ) ≤ (Spos.card : ℝ) + (Sneg.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le Spos Sneg)
    calc
      (S.card : ℝ) / (Fintype.card (RademacherSample n m) : ℝ)
        ≤ ((Spos.card : ℝ) + (Sneg.card : ℝ)) / (Fintype.card (RademacherSample n m) : ℝ) :=
          div_le_div_of_nonneg_right hcard_le hcard_pos.le
      _ = (Spos.card : ℝ) / (Fintype.card (RademacherSample n m) : ℝ) +
            (Sneg.card : ℝ) / (Fintype.card (RademacherSample n m) : ℝ) := add_div _ _ _
      _ ≤ ((m : ℝ) ^ 4)⁻¹ + ((m : ℝ) ^ 4)⁻¹ :=
          add_le_add (htail_one j 1 (Or.inl rfl)) (htail_one j (-1) (Or.inr rfl))
      _ = 2 * ((m : ℝ) ^ 4)⁻¹ := by ring
  let B := Finset.univ.filter fun ω : RademacherSample n m ↦
    ¬ ∀ j : Fin m, |sketchNoise n x j ω| ≤ τ
  have hB_sub : B ⊆ Finset.univ.biUnion fun j : Fin m ↦
      Finset.univ.filter fun ω : RademacherSample n m ↦ τ < |sketchNoise n x j ω| := by
    intro ω hω
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hω ⊢
    push Not at hω
    exact hω
  have hB_card : (B.card : ℝ) ≤ ∑ j : Fin m,
      ((Finset.univ.filter fun ω : RademacherSample n m ↦
        τ < |sketchNoise n x j ω|).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hB_sub).trans Finset.card_biUnion_le
  calc
    (B.card : ℝ) / (Fintype.card (RademacherSample n m) : ℝ)
      ≤ (∑ j : Fin m,
          ((Finset.univ.filter fun ω : RademacherSample n m ↦
            τ < |sketchNoise n x j ω|).card : ℝ)) /
          (Fintype.card (RademacherSample n m) : ℝ) :=
        div_le_div_of_nonneg_right hB_card hcard_pos.le
    _ = ∑ j : Fin m,
          (((Finset.univ.filter fun ω : RademacherSample n m ↦
            τ < |sketchNoise n x j ω|).card : ℝ) /
            (Fintype.card (RademacherSample n m) : ℝ)) := Finset.sum_div _ _ _
    _ ≤ ∑ _ : Fin m, (2 * ((m : ℝ) ^ 4)⁻¹) := Finset.sum_le_sum fun j _ ↦ htail_abs j
    _ = (m : ℝ) * (2 * ((m : ℝ) ^ 4)⁻¹) := by simp

/-! ### Expected $\ell_q^m$-error analysis of `rademacherSoftAlg` -/

private lemma good_event_norm_le {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) {m n : ℕ}
    {x : LpSpace p m} (hx : ‖x‖ ≤ 1) {V : ℝ} (hV : 0 ≤ V)
    {ω : RademacherSample n m}
    (hgood : ∀ j : Fin m, |sketchNoise n x j ω| ≤ Real.sqrt (8 * V)) :
    ‖lpEmbed p q m x - (rademacherSoftAlg p q m n (Real.sqrt (8 * V))).eval ω x‖ ≤
      6 * V ^ ((1 - (p / q).toReal) / 2) := by
  let τ : ℝ := Real.sqrt (8 * V)
  have hτ_nn : 0 ≤ τ := Real.sqrt_nonneg _
  have h2τ_le : 2 * τ ≤ 6 * V ^ ((1 : ℝ) / 2) := by
    have hsqrt8 : 2 * Real.sqrt 8 ≤ 6 := by
      have h8 : Real.sqrt 8 ≤ 3 :=
        (Real.sqrt_le_sqrt (by norm_num : (8 : ℝ) ≤ 3 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
      linarith
    calc
      2 * τ = (2 * Real.sqrt 8) * Real.sqrt V := by
        simp only [τ, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
        ring
      _ = (2 * Real.sqrt 8) * V ^ ((1 : ℝ) / 2) := by rw [Real.sqrt_eq_rpow V]
      _ ≤ 6 * V ^ ((1 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hsqrt8 (Real.rpow_nonneg hV _)
  have hcoord : ∀ j : Fin m,
      ‖(lpEmbed p q m x - (rademacherSoftAlg p q m n τ).eval ω x) j‖ ≤ min |x j| (2 * τ) := by
    intro j
    rw [WithLp.ofLp_sub, Pi.sub_apply, lpEmbed_apply, rademacherSoftAlg_eval_apply,
      Real.norm_eq_abs, abs_sub_comm]
    exact abs_softThreshold_add_sub_le hτ_nn (hgood j)
  have hp_top : p ≠ ⊤ := hpq.ne_top
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · have hθ : (1 - (p / (⊤ : ℝ≥0∞)).toReal) / 2 = (1 : ℝ) / 2 := by simp
    rw [hθ, PiLp.norm_eq_ciSup]
    refine (Real.iSup_le (fun j ↦ (hcoord j).trans (min_le_right _ _)) (by positivity)).trans
      h2τ_le
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_two.trans_le hp).ne' hp_top
    have hq_pos : 0 < q.toReal :=
      ENNReal.toReal_pos ((zero_lt_two.trans_le hp).trans hpq).ne' hq_top
    have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
    have hdiff_pos : 0 < q.toReal - p.toReal := sub_pos.mpr hpq_real
    have hterm : ∀ j : Fin m,
        ‖(lpEmbed p q m x - (rademacherSoftAlg p q m n τ).eval ω x) j‖ ^ q.toReal ≤
          ‖x j‖ ^ p.toReal * (2 * τ) ^ (q.toReal - p.toReal) := by
      intro j
      set ej := ‖(lpEmbed p q m x - (rademacherSoftAlg p q m n τ).eval ω x) j‖
      have hej_nn : 0 ≤ ej := norm_nonneg _
      rcases hej_nn.eq_or_lt with he0 | he_pos
      · rw [← he0, Real.zero_rpow hq_pos.ne']
        positivity
      · have hej_pow : ej ^ q.toReal = ej ^ p.toReal * ej ^ (q.toReal - p.toReal) := by
          rw [← Real.rpow_add he_pos, add_sub_cancel]
        rw [hej_pow]
        have h1 : ej ^ p.toReal ≤ ‖x j‖ ^ p.toReal := by
          rw [Real.norm_eq_abs (x j)]
          exact Real.rpow_le_rpow he_pos.le ((hcoord j).trans (min_le_left _ _)) hp_pos.le
        have h2 : ej ^ (q.toReal - p.toReal) ≤ (2 * τ) ^ (q.toReal - p.toReal) :=
          Real.rpow_le_rpow he_pos.le ((hcoord j).trans (min_le_right _ _)) hdiff_pos.le
        exact mul_le_mul h1 h2 (Real.rpow_nonneg he_pos.le _)
          (Real.rpow_nonneg (norm_nonneg _) _)
    have hsum_x_le_one : ∑ j : Fin m, ‖x j‖ ^ p.toReal ≤ 1 := by
      have hsum_nn : 0 ≤ ∑ j : Fin m, ‖x j‖ ^ p.toReal :=
        Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      have hx_nn : 0 ≤ ‖x‖ := by
        let _ : Fact (1 ≤ p) := ⟨one_le_two.trans hp⟩
        exact norm_nonneg x
      have hsum_eq : ∑ j : Fin m, ‖x j‖ ^ p.toReal = ‖x‖ ^ p.toReal := by
        rw [PiLp.norm_eq_sum hp_pos x, ← Real.rpow_mul hsum_nn,
          one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      rw [hsum_eq]
      exact (Real.rpow_le_rpow hx_nn hx hp_pos.le).trans_eq (Real.one_rpow _)
    have hsum_q :
        ∑ j : Fin m,
          ‖(lpEmbed p q m x - (rademacherSoftAlg p q m n τ).eval ω x) j‖ ^ q.toReal ≤
            (2 * τ) ^ (q.toReal - p.toReal) := by
      calc
        ∑ j : Fin m,
            ‖(lpEmbed p q m x - (rademacherSoftAlg p q m n τ).eval ω x) j‖ ^ q.toReal
          ≤ ∑ j : Fin m, ‖x j‖ ^ p.toReal * (2 * τ) ^ (q.toReal - p.toReal) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (∑ j : Fin m, ‖x j‖ ^ p.toReal) * (2 * τ) ^ (q.toReal - p.toReal) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (2 * τ) ^ (q.toReal - p.toReal) :=
            mul_le_mul_of_nonneg_right hsum_x_le_one (Real.rpow_nonneg (by positivity) _)
        _ = (2 * τ) ^ (q.toReal - p.toReal) := one_mul _
    have hexp_pos : 0 < 1 - p.toReal / q.toReal :=
      sub_pos.mpr ((div_lt_one hq_pos).mpr hpq_real)
    have hexp_le_one : 1 - p.toReal / q.toReal ≤ 1 := by
      have : 0 ≤ p.toReal / q.toReal := by positivity
      linarith
    rw [PiLp.norm_eq_sum hq_pos]
    calc
      (∑ j : Fin m,
          ‖(lpEmbed p q m x - (rademacherSoftAlg p q m n τ).eval ω x) j‖ ^ q.toReal) ^
          (1 / q.toReal)
        ≤ ((2 * τ) ^ (q.toReal - p.toReal)) ^ (1 / q.toReal) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hsum_q (one_div_nonneg.mpr hq_pos.le)
      _ = (2 * τ) ^ (1 - p.toReal / q.toReal) := by
          rw [← Real.rpow_mul (by positivity)]
          congr 1
          field_simp
      _ ≤ (6 * V ^ ((1 : ℝ) / 2)) ^ (1 - p.toReal / q.toReal) :=
          Real.rpow_le_rpow (by positivity) h2τ_le hexp_pos.le
      _ = 6 ^ (1 - p.toReal / q.toReal) * V ^ ((1 - (p / q).toReal) / 2) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hV _), ← Real.rpow_mul hV,
            ENNReal.toReal_div]
          congr 2
          ring
      _ ≤ 6 * V ^ ((1 - (p / q).toReal) / 2) := by
          have h6 : (6 : ℝ) ^ (1 - p.toReal / q.toReal) ≤ 6 := by
            calc
              (6 : ℝ) ^ (1 - p.toReal / q.toReal) ≤ (6 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le_one
              _ = 6 := Real.rpow_one 6
          exact mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hV _)

private lemma worst_realization_norm_le {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) {x : LpSpace p m} (hx : ‖x‖ ≤ 1) {τ : ℝ} (hτ : 0 ≤ τ)
    (ω : RademacherSample n m) :
    ‖lpEmbed p q m x - (rademacherSoftAlg p q m n τ).eval ω x‖ ≤ 2 * (m : ℝ) ^ 2 := by
  have hp_pos : 0 < p := zero_lt_two.trans_le hp
  have h1q : 1 ≤ q := (one_le_two.trans hp).trans hpq.le
  have hm_one : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hx_coord : ∀ ℓ : Fin m, |x ℓ| ≤ 1 := by
    intro ℓ
    have htop : ‖lpEmbed p ⊤ m x‖ ≤ 1 :=
      (norm_lpEmbed_le_of_le hp_pos le_top x).trans hx
    rw [PiLp.norm_eq_ciSup] at htop
    have hle : ‖lpEmbed p ⊤ m x ℓ‖ ≤ ⨆ i : Fin m, ‖lpEmbed p ⊤ m x i‖ :=
      le_ciSup (Finite.bddAbove_range fun i : Fin m ↦ ‖lpEmbed p ⊤ m x i‖) ℓ
    simpa [Real.norm_eq_abs] using hle.trans htop
  have hcoord : ∀ j : Fin m,
      ‖(lpEmbed p q m x - (rademacherSoftAlg p q m n τ).eval ω x) j‖ ≤ 2 * (m : ℝ) := by
    intro j
    have hest : |sketchEst n x j ω| ≤ (m : ℝ) := by
      unfold sketchEst
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
      have hsum_r : |∑ r : Fin n,
          rademacherSign (ω (r, j)) * ∑ ℓ : Fin m, rademacherSign (ω (r, ℓ)) * x ℓ| ≤
            (n : ℝ) * (m : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ r : Fin n,
              |rademacherSign (ω (r, j)) * ∑ ℓ : Fin m, rademacherSign (ω (r, ℓ)) * x ℓ|
            ≤ ∑ _ : Fin n, (m : ℝ) := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              rw [abs_mul, abs_rademacherSign, one_mul]
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              calc
                ∑ ℓ : Fin m, |rademacherSign (ω (r, ℓ)) * x ℓ|
                  ≤ ∑ _ : Fin m, (1 : ℝ) := by
                    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
                    rw [abs_mul, abs_rademacherSign, one_mul]
                    exact hx_coord ℓ
                _ = (m : ℝ) := by simp
          _ = (n : ℝ) * (m : ℝ) := by simp
      calc
        1 / (n : ℝ) * |∑ r : Fin n,
            rademacherSign (ω (r, j)) * ∑ ℓ : Fin m, rademacherSign (ω (r, ℓ)) * x ℓ|
          ≤ 1 / (n : ℝ) * ((n : ℝ) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_r (by positivity)
        _ = (m : ℝ) := by field_simp
    have hsoft : |(rademacherSoftAlg p q m n τ).eval ω x j| ≤ (m : ℝ) := by
      rw [rademacherSoftAlg_eval_apply, sketchNoise, add_sub_cancel]
      exact (abs_softThreshold_le hτ _).trans hest
    rw [WithLp.ofLp_sub, Pi.sub_apply, lpEmbed_apply, Real.norm_eq_abs]
    calc
      |x j - (rademacherSoftAlg p q m n τ).eval ω x j|
        ≤ |x j| + |(rademacherSoftAlg p q m n τ).eval ω x j| := abs_sub _ _
      _ ≤ 1 + (m : ℝ) := add_le_add (hx_coord j) hsoft
      _ ≤ 2 * (m : ℝ) := by linarith
  let d₁ : LpSpace 1 m :=
    WithLp.toLp 1 (WithLp.ofLp (lpEmbed p q m x - (rademacherSoftAlg p q m n τ).eval ω x))
  have hd₁_eq : lpEmbed 1 q m d₁ =
      lpEmbed p q m x - (rademacherSoftAlg p q m n τ).eval ω x := by
    ext j
    simp [d₁]
  rw [← hd₁_eq]
  refine (norm_lpEmbed_le_of_le zero_lt_one h1q d₁).trans ?_
  have hone_pos : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by simp
  rw [PiLp.norm_eq_sum hone_pos d₁]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
  calc
    ∑ j : Fin m, ‖d₁ j‖
      ≤ ∑ _ : Fin m, (2 * (m : ℝ)) := Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = 2 * (m : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring

private lemma theta_pos_and_le_half {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) :
    0 < (1 - (p / q).toReal) / 2 ∧ (1 - (p / q).toReal) / 2 ≤ 1 / 2 := by
  have hp_top : p ≠ ⊤ := hpq.ne_top
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · simp
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_two.trans_le hp).ne' hp_top
    have hq_pos : 0 < q.toReal :=
      ENNReal.toReal_pos ((zero_lt_two.trans_le hp).trans hpq).ne' hq_top
    have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
    rw [ENNReal.toReal_div]
    have hdiv_pos : 0 < p.toReal / q.toReal := div_pos hp_pos hq_pos
    have hdiv_lt : p.toReal / q.toReal < 1 := (div_lt_one hq_pos).mpr hpq_real
    constructor <;> linarith

private lemma tail_bound_le_five_mul {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) {m n : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hnm : n ≤ m) :
    4 / (m : ℝ) ≤
      5 * (((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)) ^
        ((1 - (p / q).toReal) / 2)) := by
  obtain ⟨hθ_pos, hθ_half⟩ := theta_pos_and_le_half hp hpq
  have hm_two : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnm_real : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hp_real : 2 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hpq.ne_top hp
  have hexp_nn : 0 ≤ 1 - 2 / p.toReal := by
    have hle : 2 / p.toReal ≤ 1 := (div_le_one (by linarith)).mpr hp_real
    linarith
  have hm_pow_ge : 1 ≤ (m : ℝ) ^ (1 - 2 / p.toReal) :=
    Real.one_le_rpow (by linarith) hexp_nn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog_ge : Real.log 2 ≤ Real.log (m : ℝ) := Real.log_le_log zero_lt_two hm_two
  let u : ℝ := Real.log 2 / (m : ℝ)
  have hu_pos : 0 < u := div_pos hlog2_pos hm_pos
  have hu_le_one : u ≤ 1 := (div_le_one hm_pos).mpr (hlog2_le_one.trans (by linarith))
  have hu_le_V : u ≤ (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ) := by
    calc
      Real.log 2 / (m : ℝ)
        ≤ Real.log 2 / (n : ℝ) := div_le_div_of_nonneg_left hlog2_pos.le hn_pos hnm_real
      _ ≤ ((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ)) / (n : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hn_pos.le
        calc
          Real.log 2 = 1 * Real.log 2 := (one_mul _).symm
          _ ≤ (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) :=
            mul_le_mul hm_pow_ge hlog_ge hlog2_pos.le (by positivity)
  have hsqrt_log2 : (0.8 : ℝ) ≤ Real.sqrt (Real.log 2) := by
    calc
      (0.8 : ℝ) = Real.sqrt ((0.8 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (Real.log 2) := Real.sqrt_le_sqrt (by linarith [Real.log_two_gt_d9])
  have hsqrt_m_le : Real.sqrt (m : ℝ) ≤ m := by
    have hsq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hm_pos.le)
  calc
    4 / (m : ℝ)
      = (5 * 0.8) / (m : ℝ) := by norm_num
    _ ≤ (5 * Real.sqrt (Real.log 2)) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hm_pos.le
    _ = 5 * (Real.sqrt (Real.log 2) / (m : ℝ)) := by ring
    _ ≤ 5 * (Real.sqrt (Real.log 2) / Real.sqrt (m : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
          (Real.sqrt_pos.mpr hm_pos) hsqrt_m_le
    _ = 5 * u ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_div hlog2_pos.le, Real.sqrt_eq_rpow]
    _ ≤ 5 * u ^ ((1 - (p / q).toReal) / 2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hu_pos hu_le_one hθ_half) (by norm_num)
    _ ≤ 5 * (((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)) ^
          ((1 - (p / q).toReal) / 2)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu_pos.le hu_le_V hθ_pos.le) (by norm_num)

/-- Expected $\ell_q^m$-error bound for `rademacherSoftAlg` with threshold
$\tau = \sqrt{8 m^{1-2/p} (\log m) / n}$ when $2 \le p < q \le \infty$, $m \ge 2$, and
$1 \le n \le m$. -/
theorem rademacherSoftAlg_errorENNReal_le {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) {m n : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hnm : n ≤ m) :
    let V : ℝ := (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)
    (rademacherSoftAlg p q m n (Real.sqrt (8 * V))).errorENNReal ≤
      ENNReal.ofReal (11 * V ^ ((1 - (p / q).toReal) / 2)) := by
  intro V
  let _ : Fact (1 ≤ q) := ⟨(one_le_two.trans hp).trans hpq.le⟩
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hV_pos : 0 < V := by
    simp only [V]
    positivity
  let τ : ℝ := Real.sqrt (8 * V)
  have hτ_eq :
      τ = Real.sqrt (8 * ((m : ℝ) ^ (1 - 2 / p.toReal) / (n : ℝ)) * Real.log (m : ℝ)) := by
    simp only [τ, V]
    congr 1
    ring
  rw [errorENNReal_def]
  refine iSup₂_le fun x hx ↦ ?_
  let g : RademacherSample n m → ℝ := fun ω ↦
    ‖lpEmbed p q m x - (rademacherSoftAlg p q m n τ).eval ω x‖
  change (∫⁻ ω : RademacherSample n m, ENNReal.ofReal (g ω) ∂rademacherProb n m) ≤ _
  rw [lintegral_ofReal_rademacherProb fun ω ↦ norm_nonneg _]
  refine ENNReal.ofReal_le_ofReal ?_
  let pGood : RademacherSample n m → Prop := fun ω ↦ ∀ j : Fin m, |sketchNoise n x j ω| ≤ τ
  classical
  let G := Finset.univ.filter pGood
  let B := Finset.univ.filter fun ω ↦ ¬ pGood ω
  have hcard_pos : (0 : ℝ) < Fintype.card (RademacherSample n m) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ ↦ false⟩)
  have hsplit : (∑ ω : RademacherSample n m, g ω) = (∑ ω ∈ G, g ω) + (∑ ω ∈ B, g ω) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ pGood g).symm
  have hG_le : (∑ ω ∈ G, g ω) / (Fintype.card (RademacherSample n m) : ℝ) ≤
      6 * V ^ ((1 - (p / q).toReal) / 2) := by
    have hsumG : (∑ ω ∈ G, g ω) ≤
        (Fintype.card (RademacherSample n m) : ℝ) * (6 * V ^ ((1 - (p / q).toReal) / 2)) := by
      calc
        ∑ ω ∈ G, g ω
          ≤ ∑ _ ∈ G, (6 * V ^ ((1 - (p / q).toReal) / 2)) :=
            Finset.sum_le_sum fun ω hω ↦
              good_event_norm_le hp hpq hx hV_pos.le (Finset.mem_filter.mp hω).2
        _ = (G.card : ℝ) * (6 * V ^ ((1 - (p / q).toReal) / 2)) := by simp
        _ ≤ (Fintype.card (RademacherSample n m) : ℝ) *
              (6 * V ^ ((1 - (p / q).toReal) / 2)) := by
            have hG_card : (G.card : ℝ) ≤ Fintype.card (RademacherSample n m) := by
              exact_mod_cast Finset.card_le_univ G
            exact mul_le_mul_of_nonneg_right hG_card (by positivity)
    exact (div_le_iff₀ hcard_pos).mpr
      (hsumG.trans_eq (mul_comm _ _))
  have hB_le : (∑ ω ∈ B, g ω) / (Fintype.card (RademacherSample n m) : ℝ) ≤
      5 * V ^ ((1 - (p / q).toReal) / 2) := by
    have hsumB : (∑ ω ∈ B, g ω) ≤ (B.card : ℝ) * (2 * (m : ℝ) ^ 2) := by
      calc
        ∑ ω ∈ B, g ω ≤ ∑ _ ∈ B, (2 * (m : ℝ) ^ 2) :=
          Finset.sum_le_sum fun ω _ ↦
            worst_realization_norm_le hp hpq hm1 hn hx (Real.sqrt_nonneg _) ω
        _ = (B.card : ℝ) * (2 * (m : ℝ) ^ 2) := by simp
    have hB_prob : (B.card : ℝ) / (Fintype.card (RademacherSample n m) : ℝ) ≤
        (m : ℝ) * (2 * ((m : ℝ) ^ 4)⁻¹) := by
      have hprob := card_bad_sketchNoise_le hp hpq.ne_top hm hn hx
      simpa only [B, pGood, hτ_eq] using hprob
    calc
      (∑ ω ∈ B, g ω) / (Fintype.card (RademacherSample n m) : ℝ)
        ≤ ((B.card : ℝ) * (2 * (m : ℝ) ^ 2)) /
            (Fintype.card (RademacherSample n m) : ℝ) :=
          div_le_div_of_nonneg_right hsumB hcard_pos.le
      _ = (2 * (m : ℝ) ^ 2) *
            ((B.card : ℝ) / (Fintype.card (RademacherSample n m) : ℝ)) := by ring
      _ ≤ (2 * (m : ℝ) ^ 2) * ((m : ℝ) * (2 * ((m : ℝ) ^ 4)⁻¹)) :=
          mul_le_mul_of_nonneg_left hB_prob (by positivity)
      _ = 4 / (m : ℝ) := by
          field_simp
          ring
      _ ≤ 5 * V ^ ((1 - (p / q).toReal) / 2) := tail_bound_le_five_mul hp hpq hm hn hnm
  rw [hsplit, add_div]
  linarith

/-! ### Combined algorithm and main upper error and complexity bounds -/

/-- Explicit randomized non-adaptive algorithm for $\ell_p^m \hookrightarrow \ell_q^m$ achieving the
optimal error rate across all ambient dimensions $m$ and information budgets $n$: exact recovery
when $n \ge m$, the zero algorithm when $n = 0$, $m < 2$, or the noise-to-budget ratio is at least
$1$, and `rademacherSoftAlg` otherwise. -/
def upperBoundAlg (p q : ℝ≥0∞) (m n : ℕ) : RanNonadaAlg p q m :=
  if hmn : m ≤ n then
    ((DetNonadaAlg.idAlg p q m).padCard hmn).toRanNonadaAlg
  else if n = 0 ∨ m < 2 ∨
      1 ≤ (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ) then
    (DetNonadaAlg.zeroAlg p q m n).toRanNonadaAlg
  else
    rademacherSoftAlg p q m n
      (Real.sqrt (8 * ((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ))))

/-- Unfolding lemma for `upperBoundAlg`. -/
theorem upperBoundAlg_def (p q : ℝ≥0∞) (m n : ℕ) :
    upperBoundAlg p q m n =
      if hmn : m ≤ n then
        ((DetNonadaAlg.idAlg p q m).padCard hmn).toRanNonadaAlg
      else if n = 0 ∨ m < 2 ∨
          1 ≤ (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ) then
        (DetNonadaAlg.zeroAlg p q m n).toRanNonadaAlg
      else
        rademacherSoftAlg p q m n
          (Real.sqrt (8 * ((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)))) := by
  rfl

/-- Worst-case cardinality of `upperBoundAlg p q m n` never exceeds $n$. -/
theorem upperBoundAlg_worstCard_le (p q : ℝ≥0∞) (m n : ℕ) :
    (upperBoundAlg p q m n).worstCard ≤ (n : ℕ∞) := by
  rw [upperBoundAlg_def]
  split_ifs <;> simp

/-- Non-asymptotic worst-case expected error bound for `upperBoundAlg` on
$\ell_p^m \hookrightarrow \ell_q^m$ in the regime $2 \le p < q \le \infty$, $m \ge 2$, and
$n \ge 1$. -/
theorem upperBoundAlg_errorENNReal_le {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) {m n : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (upperBoundAlg p q m n).errorENNReal ≤
      ENNReal.ofReal
        (11 * min 1
          (((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)) ^
            ((1 - (p / q).toReal) / 2))) := by
  let V : ℝ := (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)
  obtain ⟨hθ_pos, _⟩ := theta_pos_and_le_half hp hpq
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hV_pos : 0 < V := by
    simp only [V]
    positivity
  unfold upperBoundAlg
  split_ifs with hmn hdeg
  · let _ : Fact (1 ≤ q) := ⟨(one_le_two.trans hp).trans hpq.le⟩
    simp [toRanNonadaAlg_errorENNReal]
  · rcases hdeg with rfl | hm2 | hV1
    · omega
    · omega
    · have hmin_eq : min 1 (V ^ ((1 - (p / q).toReal) / 2)) = 1 :=
        min_eq_left (Real.one_le_rpow hV1 hθ_pos.le)
      change (DetNonadaAlg.zeroAlg p q m n).toRanNonadaAlg.errorENNReal ≤
        ENNReal.ofReal (11 * min 1 (V ^ ((1 - (p / q).toReal) / 2)))
      rw [hmin_eq, mul_one]
      refine (zeroAlg_toRanNonadaAlg_errorENNReal_le_one
        (one_le_two.trans hp) hpq.le m n).trans ?_
      exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) ≤ 11)
  · push Not at hmn hdeg
    obtain ⟨_, _, hV1⟩ := hdeg
    have hmin_eq : min 1 (V ^ ((1 - (p / q).toReal) / 2)) = V ^ ((1 - (p / q).toReal) / 2) :=
      min_eq_right (Real.rpow_le_one hV_pos.le hV1.le hθ_pos.le)
    change (rademacherSoftAlg p q m n (Real.sqrt (8 * V))).errorENNReal ≤
      ENNReal.ofReal (11 * min 1 (V ^ ((1 - (p / q).toReal) / 2)))
    rw [hmin_eq]
    exact rademacherSoftAlg_errorENNReal_le hp hpq hm hn hmn.le

/-- Non-asymptotic upper bound on the $n$-th minimal randomized non-adaptive error
$e^{\mathrm{ran},\mathrm{nonada}}(n, \ell_p^m \hookrightarrow \ell_q^m)$ for
$2 \le p < q \le \infty$, $m \ge 2$, and $n \ge 1$. -/
theorem nthMinimalError_le_upper {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) {m n : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) :
    nthMinimalError p q m n ≤
      11 * min 1
        (((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)) ^
          ((1 - (p / q).toReal) / 2)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  refine nthMinimalError_le_of_exists (upperBoundAlg_worstCard_le p q m n)
    (upperBoundAlg_errorENNReal_le hp hpq hm hn) ?_
  positivity

private lemma inv_theta_eq_gamma {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) :
    (2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal) = ((1 - (p / q).toReal) / 2)⁻¹ ∧
      2 ≤ (2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal) := by
  have hp_top : p ≠ ⊤ := hpq.ne_top
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_two.trans_le hp).ne' hp_top
  obtain ⟨hθ_pos, hθ_half⟩ := theta_pos_and_le_half hp hpq
  have hge2 : 2 ≤ ((1 - (p / q).toReal) / 2)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hθ_pos]
    linarith
  have heq : (2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal) =
      ((1 - (p / q).toReal) / 2)⁻¹ := by
    rcases eq_or_ne q ⊤ with rfl | hq_top
    · simp only [ENNReal.toReal_inv, ENNReal.inv_top, ENNReal.toReal_zero, sub_zero,
        ENNReal.div_top]
      field_simp
    · have hq_pos : 0 < q.toReal :=
        ENNReal.toReal_pos ((zero_lt_two.trans_le hp).trans hpq).ne' hq_top
      have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
      have hdiff_ne : q.toReal - p.toReal ≠ 0 := (sub_pos.mpr hpq_real).ne'
      rw [ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_div]
      field_simp
  exact ⟨heq, heq.symm ▸ hge2⟩

/-- Non-asymptotic upper bound on the randomized non-adaptive $\varepsilon$-complexity
$n^{\mathrm{ran},\mathrm{nonada}}(\varepsilon, \ell_p^m \hookrightarrow \ell_q^m)$ for
$2 \le p < q \le \infty$, $m \ge 2$, and $\varepsilon \in (0, 1]$. -/
theorem epsComplexity_le_upper {p q : ℝ≥0∞} (hp : 2 ≤ p) (hpq : p < q) {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    (epsComplexity p q m ε : ℝ) ≤
      ((11 : ℝ) ^ ((2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal)) + 2) *
        ε ^ (-((2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal))) *
        (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) := by
  let θ : ℝ := (1 - (p / q).toReal) / 2
  let γ : ℝ := (2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal)
  obtain ⟨hθ_pos, _⟩ := theta_pos_and_le_half hp hpq
  obtain ⟨hγ_eq, hγ_ge2⟩ := inv_theta_eq_gamma hp hpq
  have hγ_pos : 0 < γ := by linarith
  have hγθ : γ * θ = 1 := by
    change (2 / p.toReal) / ((p⁻¹).toReal - (q⁻¹).toReal) * ((1 - (p / q).toReal) / 2) = 1
    rw [hγ_eq, inv_mul_cancel₀ hθ_pos.ne']
  have hm_two : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hp_real : 2 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hpq.ne_top hp
  have hexp_nn : 0 ≤ 1 - 2 / p.toReal := by
    have hle : 2 / p.toReal ≤ 1 := (div_le_one (by linarith)).mpr hp_real
    linarith
  have hm_pow_ge : 1 ≤ (m : ℝ) ^ (1 - 2 / p.toReal) :=
    Real.one_le_rpow (by linarith) hexp_nn
  have hlog_ge_half : (1 : ℝ) / 2 ≤ Real.log (m : ℝ) := by
    have hlog_m : Real.log 2 ≤ Real.log (m : ℝ) := Real.log_le_log zero_lt_two hm_two
    linarith [Real.log_two_gt_d9]
  have hε_inv_ge : 1 ≤ ε ^ (-γ) := by
    rw [Real.rpow_neg hε_pos.le]
    exact one_le_inv₀ (Real.rpow_pos_of_pos hε_pos γ) |>.mpr
      ((Real.rpow_le_rpow hε_pos.le hε_le hγ_pos.le).trans_eq (Real.one_rpow γ))
  let M : ℝ := ε ^ (-γ) * (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ)
  have hM_ge_half : (1 : ℝ) / 2 ≤ M := by
    have h1 : 1 ≤ ε ^ (-γ) * (m : ℝ) ^ (1 - 2 / p.toReal) := by
      calc
        (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ ε ^ (-γ) * (m : ℝ) ^ (1 - 2 / p.toReal) :=
          mul_le_mul hε_inv_ge hm_pow_ge zero_le_one (by positivity)
    calc
      (1 : ℝ) / 2 = 1 * ((1 : ℝ) / 2) := by norm_num
      _ ≤ (ε ^ (-γ) * (m : ℝ) ^ (1 - 2 / p.toReal)) * Real.log (m : ℝ) :=
        mul_le_mul h1 hlog_ge_half (by positivity) (by positivity)
  have h11_ge : 1 ≤ (11 : ℝ) ^ γ :=
    Real.one_le_rpow (by norm_num) hγ_pos.le
  let X : ℝ := (11 : ℝ) ^ γ * M
  have hX_pos : 0 < X := mul_pos (by positivity) (by linarith)
  let n : ℕ := ⌈X⌉₊
  have hn_pos_nat : 0 < n := Nat.ceil_pos.mpr hX_pos
  have hn1 : 1 ≤ n := hn_pos_nat
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
  have hX_le_n : X ≤ (n : ℝ) := Nat.le_ceil X
  have hn_le_X1 : (n : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one hX_pos.le).le
  let V : ℝ := (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) / (n : ℝ)
  have hV_nn : 0 ≤ V := by
    simp only [V]
    positivity
  have hV_le : V ≤ (ε / 11) ^ γ := by
    rw [div_le_iff₀ hn_pos]
    have hid : (ε / 11) ^ γ * X = (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) := by
      simp only [X, M]
      rw [Real.div_rpow hε_pos.le (by norm_num : (0 : ℝ) ≤ 11) γ]
      have hcancel_11 : (11 : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) γ).ne'
      have hcancel_ε : ε ^ γ * ε ^ (-γ) = 1 := by
        rw [← Real.rpow_add hε_pos, add_neg_cancel, Real.rpow_zero]
      calc
        ε ^ γ / (11 : ℝ) ^ γ *
            ((11 : ℝ) ^ γ * (ε ^ (-γ) * (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ)))
          = (ε ^ γ * ε ^ (-γ)) * ((11 : ℝ) ^ γ / (11 : ℝ) ^ γ) *
              ((m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ)) := by ring
        _ = (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) := by
            rw [hcancel_ε, div_self hcancel_11, mul_one, one_mul]
    rw [← hid]
    exact mul_le_mul_of_nonneg_left hX_le_n (Real.rpow_nonneg (by positivity) _)
  have herr_real : 11 * min 1 (V ^ θ) ≤ ε := by
    calc
      11 * min 1 (V ^ θ)
        ≤ 11 * V ^ θ := mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ ≤ 11 * ((ε / 11) ^ γ) ^ θ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hV_nn hV_le hθ_pos.le) (by norm_num)
      _ = 11 * (ε / 11) := by
        rw [← Real.rpow_mul (by positivity), hγθ, Real.rpow_one]
      _ = ε := by ring
  have herr : (upperBoundAlg p q m n).errorENNReal ≤ ENNReal.ofReal ε :=
    (upperBoundAlg_errorENNReal_le hp hpq hm hn1).trans (ENNReal.ofReal_le_ofReal herr_real)
  have hcomp_nat : epsComplexity p q m ε ≤ n :=
    epsComplexity_le_of_exists (upperBoundAlg_worstCard_le p q m n) herr
  have hcomp_real : (epsComplexity p q m ε : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcomp_nat
  calc
    (epsComplexity p q m ε : ℝ)
      ≤ (n : ℝ) := hcomp_real
    _ ≤ X + 1 := hn_le_X1
    _ ≤ (11 : ℝ) ^ γ * M + 2 * M := by linarith
    _ = ((11 : ℝ) ^ γ + 2) *
          ε ^ (-γ) * (m : ℝ) ^ (1 - 2 / p.toReal) * Real.log (m : ℝ) := by
        simp only [M]
        ring

end Papers.arxiv_2608_00148
