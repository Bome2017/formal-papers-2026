module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Nikov, Leonardo Tolomeo, "Gaussian
   measures under the Navier-Stokes and heat flows are mutually singular", arXiv:2610.23591,
   https://arxiv.org/abs/2610.23591. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23591.GaussianMeasure
public import Papers.arxiv_2610_23591.SobolevAlgebra
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Gaussian Expectations of the Navier–Stokes Nonlinearity

This module formalizes the heat-mode $L^4$ domination and shell $L^2$ expansion setup together
with the remaining expectation bounds of Lemma 3.2: the
upper bound and lower bound for $\mathbb{E}_{u \sim \mu_t}[\mathrm{e}^{\lambda t j}
\|P_j B(u)\|_{\dot{H}^s}^2]$ (`\eqref{eqn:EZj}`) in all dimensions $d \ge 2$ (with
$\beta_d = \mathbf{1}_{d=2}$), and the Cauchy–Schwarz mixed expectation bound for
$\mathbb{E}_{u \sim \mu_t}[|\mathrm{e}^{\lambda t j} \langle P_j u, B(u) \rangle_{\dot{H}^s}|]$
(`\eqref{eqn:Er'j}`), from Section 3 of Niko Nikov and Leonardo Tolomeo,
*"Gaussian measures under the Navier--Stokes and heat flows are mutually singular"*,
`arXiv:2610.23591`, under standard Lean axioms.

## Source correspondence

* `draft_34_submission.tex` (`arXiv:2610.23591`):
  Section 3 (`\label{sec:gaussian}`, Lemma `\label{lem:Gaussian expectations}`,
  `\label{eqn:Er'j}` and `\label{eqn:EZj}`, lines 655--771 and 799--830).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2610_23591

open MeasureTheory Complex Filter
open scoped BigOperators Real InnerProductSpace ComplexConjugate Topology ENNReal

/-! ### 1. Dimension Exponent `betaDim`, Elementary Bounds, and `nseB` Continuity -/

/-- Dimension exponent $\beta_d := \mathbf{1}_{d = 2}$ appearing in `\eqref{eqn:EZj}` and
`\eqref{eqn:varZj}` of Lemma `\label{lem:Gaussian expectations}`. -/
def betaDim (d : ℕ) : ℕ := if d = 2 then 1 else 0

theorem betaDim_def (d : ℕ) : betaDim d = if d = 2 then 1 else 0 := by rw [betaDim]

@[simp] theorem betaDim_two : betaDim 2 = 1 := by simp [betaDim]

@[simp] theorem betaDim_of_ne_two {d : ℕ} (hd : d ≠ 2) : betaDim d = 0 := by simp [betaDim, hd]

theorem betaDim_le_one (d : ℕ) : betaDim d ≤ 1 := by by_cases hd : d = 2 <;> simp [betaDim, hd]

lemma rpow_mul_exp_neg_le (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → x ^ a * Real.exp (-c * x) ≤ C := by
  set k : ℕ := ⌈max a 0⌉₊
  refine ⟨((k : ℝ) / c) ^ k + 1, by positivity, fun x hx ↦ ?_⟩
  have hpow : x ^ a ≤ x ^ k :=
    (Real.rpow_le_rpow_of_exponent_le hx ((le_max_left a 0).trans (Nat.le_ceil _))).trans_eq
      (Real.rpow_natCast x k)
  have hnat : x ^ k * Real.exp (-c * x) ≤ ((k : ℝ) / c) ^ k := by
    rcases eq_or_ne k 0 with hk0 | hk0
    · simp only [hk0, pow_zero, one_mul, Real.exp_le_one_iff]; nlinarith only [hc, hx]
    · have hkp : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hexp : (c * x / (k : ℝ)) ^ k ≤ Real.exp (c * x) :=
        (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (c * x / k)])
          k).trans_eq ((Real.exp_nat_mul _ k).symm.trans
            (congrArg Real.exp (mul_div_cancel₀ _ hkp.ne')))
      have hprod : (c / (k : ℝ)) ^ k * (x ^ k * Real.exp (-c * x)) ≤ 1 := by
        rw [← mul_assoc, ← mul_pow, div_mul_eq_mul_div]
        exact (mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le).trans_eq
          (by rw [← Real.exp_add]; simp)
      refine (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ ((k : ℝ) / c) ^ k)).trans_eq'
        ?_ |>.trans (mul_one _).le
      rw [← mul_assoc, ← mul_pow, show ((k : ℝ) / c) * (c / (k : ℝ)) = 1 by
        field_simp [hkp.ne', hc.ne'], one_pow, one_mul]
  exact ((mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans hnat).trans (by linarith)

lemma projShell_eq_zero_of_card_eq_zero {d : ℕ} {s : ℝ} {j : ℕ}
    (hcard : (freqShell d j).card = 0) (u : Hdot d s) : projShell j u = 0 := by
  rw [Finset.card_eq_zero] at hcard; ext n
  rw [fourierCoeff_projShell, Hdot.fourierCoeff_zero_elem]
  split_ifs with hn; exacts [absurd (mem_freqShell_iff.mpr hn) (by simp [hcard]), rfl]

lemma continuous_nseB_on_sigma {d : ℕ} {σ s : ℝ}
    (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) :
    Continuous (fun u : Hdot d σ ↦
      nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u)) := by
  obtain ⟨C, hC, hbd⟩ := norm_nseB_le hs
  let e0 : Hdot d σ →L[ℝ] Hdot d s := Hdot.embed (by linarith : s ≤ σ)
  let e1 : Hdot d σ →L[ℝ] Hdot d (s + 1) := Hdot.embed hsσ
  rw [Metric.continuous_iff]; intro u₀ ε hε
  set M : ℝ := 2 * C * (‖u₀‖ + 1) + 1
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε (by positivity)), fun u hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have hu_le : ‖u‖ ≤ ‖u₀‖ + 1 := by
    have htri := norm_add_le u₀ (u - u₀); rw [add_sub_cancel] at htri
    linarith only [htri, lt_of_lt_of_le hu (min_le_left _ _)]
  have hle : ‖nseB hs (e0 u) (e1 u) - nseB hs (e0 u₀) (e1 u₀)‖ ≤ M * ‖u - u₀‖ := by
    rw [show nseB hs (e0 u) (e1 u) - nseB hs (e0 u₀) (e1 u₀) =
        nseB hs (e0 (u - u₀)) (e1 u) + nseB hs (e0 u₀) (e1 (u - u₀)) by
      rw [map_sub, map_sub, nseB_sub_left, nseB_sub_right]; abel]
    have hn1 : ‖nseB hs (e0 (u - u₀)) (e1 u)‖ ≤ C * (‖u₀‖ + 1) * ‖u - u₀‖ :=
      (hbd _ _).trans ((mul_le_mul (mul_le_mul_of_nonneg_left (Hdot.norm_embed_le _ _) hC.le)
        ((Hdot.norm_embed_le _ _).trans hu_le) (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hn2 : ‖nseB hs (e0 u₀) (e1 (u - u₀))‖ ≤ C * (‖u₀‖ + 1) * ‖u - u₀‖ :=
      (hbd _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
        ((Hdot.norm_embed_le _ _).trans (by linarith)) hC.le) (Hdot.norm_embed_le _ _)
        (norm_nonneg _) (by positivity))
    linarith only [norm_add_le (nseB hs (e0 (u - u₀)) (e1 u))
      (nseB hs (e0 u₀) (e1 (u - u₀))), hn1, hn2, show 0 ≤ ‖u - u₀‖ by positivity]
  exact hle.trans_lt ((mul_lt_mul_of_pos_left (lt_of_lt_of_le hu (min_le_right _ _))
    (by positivity)).trans_eq (mul_div_cancel₀ ε (by positivity)))

/-- Heat-Sobolev quadratic interaction weight
$\mathrm{e}^{-t(|n_1|^2 + |n_2|^2)} |n_1|^{-\alpha} |n_2|^{-\alpha}$ (zero when $n_1 = 0$ or
$n_2 = 0$). -/
def heatModeWeight {d : ℕ} (α t : ℝ) (n₁ n₂ : Fin d → ℤ) : ℝ :=
  if n₁ = 0 ∨ n₂ = 0 then 0
  else Real.exp (-t * ((freqSq n₁ : ℝ) + (freqSq n₂ : ℝ))) *
    ((freqSq n₁ : ℝ) ^ (-α / 2) * (freqSq n₂ : ℝ) ^ (-α / 2))

theorem heatModeWeight_def {d : ℕ} (α t : ℝ) (n₁ n₂ : Fin d → ℤ) :
    heatModeWeight α t n₁ n₂ =
      if n₁ = 0 ∨ n₂ = 0 then 0
      else Real.exp (-t * ((freqSq n₁ : ℝ) + (freqSq n₂ : ℝ))) *
        ((freqSq n₁ : ℝ) ^ (-α / 2) * (freqSq n₂ : ℝ) ^ (-α / 2)) := by rfl

lemma heatModeWeight_nonneg {d : ℕ} (α t : ℝ) (n₁ n₂ : Fin d → ℤ) :
    0 ≤ heatModeWeight α t n₁ n₂ := by
  dsimp only [heatModeWeight]; split_ifs <;> positivity

lemma heatModeWeight_comm {d : ℕ} (α t : ℝ) (n₁ n₂ : Fin d → ℤ) :
    heatModeWeight α t n₁ n₂ = heatModeWeight α t n₂ n₁ := by
  dsimp only [heatModeWeight]
  by_cases h1 : n₁ = 0 <;> by_cases h2 : n₂ = 0 <;> simp [h1, h2, add_comm, mul_comm]

private lemma cvecDot_real_smul_left {d : ℕ} (r : ℝ) (u v : CVec d) :
    cvecDot (r • u) v = (r : ℂ) * cvecDot u v := by
  simp [cvecDot_def, Complex.real_smul, mul_assoc, Finset.mul_sum]

private lemma modeProjVec_real_smul {d : ℕ} (n : Fin d → ℤ) (r : ℝ) (v : CVec d) :
    modeProjVec n (r • v) = r • modeProjVec n v := by
  have heq (w : CVec d) : (r • w : CVec d) = (r : ℂ) • w := by ext i; simp [Complex.real_smul]
  rw [heq, heq, modeProjVec_smul]

lemma fourierCoeff_nseB_heatGaussianSample_ae {d : ℕ} (α : ℝ) {σ s t : ℝ}
    (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) (ht : 0 < t) {n : Fin d → ℤ} (hn : n ≠ 0) :
    ∀ᵐ ω ∂(vecHermitianGaussianMeasure d),
      Hdot.fourierCoeff (nseB hs
        (Hdot.embed (by linarith : s ≤ σ) (heatGaussianSample d α σ t ht ω))
        (Hdot.embed hsσ (heatGaussianSample d α σ t ht ω))) n =
      -(I / 2 : ℂ) • ∑' n₁ : Fin d → ℤ,
        heatModeWeight α t n₁ (n - n₁) •
          quadModePair (canonVecGaussianModes d) n n₁ (n - n₁) ω := by
  filter_upwards [eventually_forall_fourierCoeff_heatGaussianSample (d := d) α σ ht] with ω hω
  let u := heatGaussianSample d α σ t ht ω; let u1 := Hdot.embed hsσ u
  rw [← (Hdot.ext_fourierCoeff fun m ↦ by simp [u1] :
      Hdot.embed (by linarith : s ≤ s + 1) u1 = Hdot.embed (by linarith : s ≤ σ) u),
    fourierCoeff_nseB_self_of_isDivFree hs
      ((isDivFree_embed_iff hsσ).mpr (isDivFree_heatGaussianSample d α σ t ht ω)) hn]
  congr 1; refine tsum_congr fun n₁ ↦ ?_
  have hcoeff (k : Fin d → ℤ) : Hdot.fourierCoeff u1 k = (if k = 0 then (0 : ℝ) else
      Real.exp (-t * (freqSq k : ℝ)) * (freqSq k : ℝ) ^ (-α / 2)) •
      projGaussianMode (canonVecGaussianModes d) k ω := by
    rw [show Hdot.fourierCoeff u1 k = Hdot.fourierCoeff u k by simp [u1], hω k]
    by_cases hk : k = 0 <;> simp [hk, mul_smul]
  rw [hcoeff n₁, hcoeff (n - n₁)]
  by_cases hn₁ : n₁ = 0; · subst hn₁; simp [heatModeWeight]
  by_cases hn₂ : n - n₁ = 0; · simp [heatModeWeight, hn₂]
  have hw : (Real.exp (-t * (freqSq n₁ : ℝ)) * (freqSq n₁ : ℝ) ^ (-α / 2)) * (Real.exp (-t *
      (freqSq (n - n₁) : ℝ)) * (freqSq (n - n₁) : ℝ) ^ (-α / 2)) =
      heatModeWeight α t n₁ (n - n₁) := by
    simp only [heatModeWeight, hn₁, hn₂, or_self, ↓reduceIte]
    rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
  rw [quadModePair_def, ← modeProjVec_real_smul]; congr 1
  simp only [hn₁, hn₂, ↓reduceIte]; ext i
  simp only [cvecDot_real_smul_left, PiLp.add_apply, PiLp.smul_apply, Complex.real_smul,
    smul_eq_mul, ← hw]; push_cast; ring

/-! ### 2. `L^4` Box Convergence, Second-Moment Pairings, and Moment Bounds -/

lemma measurable_quadModePair {d : ℕ} (n n₁ n₂ : Fin d → ℤ) :
    Measurable (quadModePair (canonVecGaussianModes d) n n₁ n₂) := by
  have hm_dot (k : Fin d → ℤ) : Measurable (fun ω ↦
      cvecDot (projGaussianMode (canonVecGaussianModes d) k ω) (freqCVec n)) := by
    simp_rw [cvecDot_def]; exact Finset.measurable_sum Finset.univ fun i _ ↦
      ((PiLp.continuous_apply 2 _ i).measurable.comp
        (measurable_projGaussianMode (P := vecHermitianGaussianMeasure d) k)).mul_const _
  have hm_proj : Measurable (modeProjVec n) := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ by
      rw [show (fun v : CVec d ↦ modeProjVec n v i) =
        fun v ↦ ∑ j : Fin d, (modeProjMatrix n i j : ℂ) * v j from funext (modeProjVec_apply n · i)]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul (PiLp.continuous_apply 2 _ j).measurable)
  rw [show quadModePair (canonVecGaussianModes d) n n₁ n₂ = _ from
    funext (quadModePair_def (canonVecGaussianModes d) n n₁ n₂)]
  exact hm_proj.comp (((hm_dot n₁).smul (measurable_projGaussianMode
    (P := vecHermitianGaussianMeasure d) n₂)).add
    ((hm_dot n₂).smul (measurable_projGaussianMode (P := vecHermitianGaussianMeasure d) n₁)))

lemma integrable_norm_pow_four_quadModePair {d : ℕ} (n n₁ n₂ : Fin d → ℤ) :
    Integrable (fun ω ↦ ‖quadModePair (canonVecGaussianModes d) n n₁ n₂ ω‖ ^ 4)
      (vecHermitianGaussianMeasure d) := by
  let G := canonVecGaussianModes d; let P := vecHermitianGaussianMeasure d
  have h8 : Integrable (fun ω ↦ ‖G n₁ ω‖ ^ 4 * ‖G n₂ ω‖ ^ 4) P := by
    have hsum : Integrable (fun ω ↦ (∑ p : Fin d × Fin d × Fin d × Fin d,
          (G n₁ ω p.1 * G (-n₁) ω p.1 * G n₁ ω p.2.1 * G (-n₁) ω p.2.1) *
          (G n₂ ω p.2.2.1 * G (-n₂) ω p.2.2.1 * G n₂ ω p.2.2.2 * G (-n₂) ω p.2.2.2)).re) P :=
      Complex.reCLM.integrable_comp <| integrable_finsetSum Finset.univ fun p _ ↦
        integrable_mul_eight_G (G := G) (P := P) n₁ (-n₁) n₁ (-n₁) n₂ (-n₂) n₂ (-n₂)
          p.1 p.1 p.2.1 p.2.1 p.2.2.1 p.2.2.1 p.2.2.2 p.2.2.2
    refine hsum.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [← Complex.ofReal_re (‖G n₁ ω‖ ^ 4 * ‖G n₂ ω‖ ^ 4)]
    refine congrArg Complex.re ?_
    have hsq (k : Fin d → ℤ) : (‖G k ω‖ : ℂ) ^ 2 = ∑ i : Fin d, G k ω i * G (-k) ω i := by
      norm_cast; rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← IsVecHermitianGaussianModes.conj_apply (G := G) P k ω i, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
    have hmul_sq (k : Fin d → ℤ) : (‖G k ω‖ : ℂ) ^ 2 * (‖G k ω‖ : ℂ) ^ 2 =
        ∑ a : Fin d, ∑ b : Fin d, G k ω a * G (-k) ω a * G k ω b * G (-k) ω b := by
      rw [hsq k, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [show ((‖G n₁ ω‖ ^ 4 * ‖G n₂ ω‖ ^ 4 : ℝ) : ℂ) = ((‖G n₁ ω‖ : ℂ) ^ 2 *
        (‖G n₁ ω‖ : ℂ) ^ 2) * ((‖G n₂ ω‖ : ℂ) ^ 2 * (‖G n₂ ω‖ : ℂ) ^ 2) by push_cast; ring,
      hmul_sq n₁, hmul_sq n₂]
    simp_rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  refine (h8.const_mul (16 * (freqSq n : ℝ) ^ 2)).mono'
    ((measurable_quadModePair n n₁ n₂).norm.pow_const 4).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
  have hpt : ‖quadModePair G n n₁ n₂ ω‖ ≤ 2 * ‖freqCVec n‖ * ‖G n₁ ω‖ * ‖G n₂ ω‖ := by
    rw [quadModePair_def]
    have hpm (k) : ‖projGaussianMode G k ω‖ ≤ ‖G k ω‖ := by
      rw [projGaussianMode_def]; exact norm_modeProjVec_le k _
    have hc (k) := (norm_cvecDot_le (projGaussianMode G k ω) (freqCVec n)).trans
      (mul_le_mul_of_nonneg_right (hpm k) (norm_nonneg _))
    refine (norm_modeProjVec_le n _).trans ((norm_add_le _ _).trans ?_)
    simp only [norm_smul]
    linarith only [mul_le_mul (hc n₁) (hpm n₂) (norm_nonneg _) (by positivity),
      mul_le_mul (hc n₂) (hpm n₁) (norm_nonneg _) (by positivity)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hpt 4).trans_eq ?_
  rw [mul_pow, mul_pow, mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num,
    show ‖freqCVec n‖ ^ 4 = (‖freqCVec n‖ ^ 2) ^ 2 by ring, norm_freqCVec_sq]; ring

/-- Real vector embedding $\mathbb{Z}^d \to \mathbb{R}^d$ of an integer frequency. -/
def toRealVec {d : ℕ} (n : Fin d → ℤ) : Vec d := WithLp.toLp 2 fun i ↦ (n i : ℝ)

theorem toRealVec_def {d : ℕ} (n : Fin d → ℤ) :
    toRealVec n = WithLp.toLp 2 fun i ↦ (n i : ℝ) := by rfl

@[simp] theorem toRealVec_apply {d : ℕ} (n : Fin d → ℤ) (i : Fin d) :
    toRealVec n i = (n i : ℝ) := by rfl

/-- Half-difference vector $m = \frac{1}{2}((n - n_1) - n_1) \in \mathbb{R}^d$ for mode pairs
$n_1 + (n - n_1) = n$. -/
def halfDiffVec {d : ℕ} (n n₁ : Fin d → ℤ) : Vec d :=
  WithLp.toLp 2 fun i ↦ (((n - n₁) i : ℝ) - (n₁ i : ℝ)) / 2

theorem halfDiffVec_def {d : ℕ} (n n₁ : Fin d → ℤ) :
    halfDiffVec n n₁ = WithLp.toLp 2 fun i ↦ (((n - n₁) i : ℝ) - (n₁ i : ℝ)) / 2 := by rfl

@[simp] theorem halfDiffVec_apply {d : ℕ} (n n₁ : Fin d → ℤ) (i : Fin d) :
    halfDiffVec n n₁ i = (((n - n₁) i : ℝ) - (n₁ i : ℝ)) / 2 := by rfl

lemma norm_toRealVec_sq {d : ℕ} (n : Fin d → ℤ) :
    ‖toRealVec n‖ ^ 2 = (freqSq n : ℝ) := (cast_freqSq_eq_norm_sq n).symm

private lemma four_mul_norm_halfDiffVec_sq {d : ℕ} (n n₁ : Fin d → ℤ) :
    4 * ‖halfDiffVec n n₁‖ ^ 2 = (freqSq (n - 2 • n₁) : ℝ) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    cast_freqSq_real, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [halfDiffVec, PiLp.toLp_apply, Pi.sub_apply, two_smul, Pi.add_apply, Int.cast_sub,
      Int.cast_add, Real.norm_eq_abs, sq_abs]; ring

private lemma freqSq_add_sub_eq_halfDiff {d : ℕ} (n n₁ : Fin d → ℤ) :
    (freqSq n₁ : ℝ) + (freqSq (n - n₁) : ℝ) = (freqSq n : ℝ) / 2 + 2 * ‖halfDiffVec n n₁‖ ^ 2 := by
  rw [cast_freqSq_real, cast_freqSq_real, cast_freqSq_real, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← Finset.sum_add_distrib,
    Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [halfDiffVec, PiLp.toLp_apply, Pi.sub_apply, Int.cast_sub, Real.norm_eq_abs, sq_abs]
    ring

private lemma toRealVec_eq_sub_halfDiff {d : ℕ} (n n₁ : Fin d → ℤ) :
    toRealVec n₁ = (1 / 2 : ℝ) • toRealVec n - halfDiffVec n n₁ := by
  ext i; simp only [toRealVec, halfDiffVec, PiLp.sub_apply, PiLp.smul_apply, PiLp.toLp_apply,
    Pi.sub_apply, Int.cast_sub, smul_eq_mul]; ring

private lemma toRealVec_sub_eq_add_halfDiff {d : ℕ} (n n₁ : Fin d → ℤ) :
    toRealVec (n - n₁) = (1 / 2 : ℝ) • toRealVec n + halfDiffVec n n₁ := by
  ext i; simp only [toRealVec, halfDiffVec, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply,
    Pi.sub_apply, Int.cast_sub, smul_eq_mul]; ring

lemma summable_halfDiff_rpow_mul_exp {d : ℕ} (n : Fin d → ℤ) (p : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n₁ : Fin d → ℤ ↦
      (1 + ‖halfDiffVec n n₁‖ ^ 2) ^ p * Real.exp (-c * ‖halfDiffVec n n₁‖ ^ 2)) ∧
    ∑' n₁ : Fin d → ℤ,
        (1 + ‖halfDiffVec n n₁‖ ^ 2) ^ p * Real.exp (-c * ‖halfDiffVec n n₁‖ ^ 2) ≤
      ∑' k : Fin d → ℤ,
        (1 + (freqSq k : ℝ) / 4) ^ p * Real.exp (-(c / 4) * (freqSq k : ℝ)) := by
  let g (k : Fin d → ℤ) : ℝ :=
    (1 + (freqSq k : ℝ) / 4) ^ p * Real.exp (-(c / 4) * (freqSq k : ℝ))
  have hg_sum : Summable g := by
    have hfin : Summable fun k : Fin d → ℤ ↦ (2 : ℝ) ^ p * (Real.exp (-2 * (c / 8) *
        (freqSq k : ℝ)) + ((freqSq k : ℝ) / 4) ^ p * Real.exp (-2 * (c / 8) * (freqSq k : ℝ))) :=
      (((summable_freqSq_rpow_mul_exp (d := d) 0 (by positivity : 0 < c / 8)).add
        ((summable_freqSq_rpow_mul_exp (d := d) (p : ℝ) (by positivity : 0 < c / 8)).mul_left
          ((1 / 4 : ℝ) ^ p))).congr fun k ↦ by
        simp only [Real.rpow_zero, one_mul, Real.rpow_natCast, div_eq_mul_inv, mul_pow]
        ring).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hfin
    have hmax : max 1 ((freqSq k : ℝ) / 4) ^ p ≤ 1 + ((freqSq k : ℝ) / 4) ^ p := by
      rcases max_choice (1 : ℝ) ((freqSq k : ℝ) / 4) with h | h <;> rw [h]
      exacts [(one_pow p).le.trans (le_add_of_nonneg_right (by positivity)),
        le_add_of_nonneg_left (by positivity)]
    have hpow := (pow_le_pow_left₀ (by positivity) (by
      linarith only [le_max_left (1 : ℝ) ((freqSq k : ℝ) / 4),
        le_max_right (1 : ℝ) ((freqSq k : ℝ) / 4)] :
      1 + (freqSq k : ℝ) / 4 ≤ 2 * max 1 ((freqSq k : ℝ) / 4)) p).trans
      ((mul_pow 2 _ p).le.trans (mul_le_mul_of_nonneg_left hmax (by positivity)))
    dsimp only [g]; rw [show -(c / 4) * (freqSq k : ℝ) = -2 * (c / 8) * (freqSq k : ℝ) by ring]
    exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans_eq (by ring)
  have hinj : Function.Injective (fun n₁ : Fin d → ℤ ↦ n - 2 • n₁) := fun a b hab ↦ by
    ext i; have hi : n i - 2 * a i = n i - 2 * b i := congrFun hab i; omega
  have heq (n₁ : Fin d → ℤ) :
      (1 + ‖halfDiffVec n n₁‖ ^ 2) ^ p * Real.exp (-c * ‖halfDiffVec n n₁‖ ^ 2) =
        g (n - 2 • n₁) := by
    have h4 := four_mul_norm_halfDiffVec_sq n n₁
    dsimp only [g]; rw [show ‖halfDiffVec n n₁‖ ^ 2 = (freqSq (n - 2 • n₁) : ℝ) / 4 by linarith]
    congr 2; ring
  simp_rw [heq]; have hs : Summable fun n₁ ↦ g (n - 2 • n₁) := hg_sum.comp_injective hinj
  exact ⟨hs, hs.tsum_le_tsum_of_inj _ hinj (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hg_sum⟩

private lemma traceProjPair_nonneg_and_le {d : ℕ} (hd : 2 ≤ d) (n m : Fin d → ℤ) :
    0 ≤ traceProjPair n m ∧ traceProjPair n m ≤ (d : ℝ) := by
  rw [traceProjPair_def]; split_ifs with h0
  · exact ⟨le_rfl, by positivity⟩
  · push Not at h0
    have hcs : (∑ i : Fin d, (n i : ℝ) * (m i : ℝ)) ^ 2 ≤ (freqSq n : ℝ) * (freqSq m : ℝ) := by
      rw [cast_freqSq_real, cast_freqSq_real]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ (n i : ℝ)) (fun i ↦ (m i : ℝ))
    exact ⟨add_nonneg (sub_nonneg.mpr (by exact_mod_cast hd)) (by positivity),
      by linarith only [(div_le_one (mul_pos (Nat.cast_pos.mpr (freqSq_pos_iff.mpr h0.1))
        (Nat.cast_pos.mpr (freqSq_pos_iff.mpr h0.2)))).mpr hcs]⟩

private lemma norm_modeProjVec_freqCVec_le {d : ℕ} (n n₁ : Fin d → ℤ) :
    ‖modeProjVec n₁ (freqCVec n)‖ ≤ 2 * ‖halfDiffVec n n₁‖ ∧
    ‖modeProjVec (n - n₁) (freqCVec n)‖ ≤ 2 * ‖halfDiffVec n n₁‖ := by
  have hbound (a : Fin d → ℤ) (hnorm : ‖freqCVec (n - 2 • a)‖ = 2 * ‖halfDiffVec n n₁‖) :
      ‖modeProjVec a (freqCVec n)‖ ≤ 2 * ‖halfDiffVec n n₁‖ := by
    have hfreq : freqCVec n = freqCVec (n - 2 • a) + (2 : ℂ) • freqCVec a := by
      ext i; simp only [freqCVec_apply, PiLp.add_apply, Pi.sub_apply, two_smul, Pi.add_apply,
        Int.cast_sub, Int.cast_add]; ring
    rw [show modeProjVec a (freqCVec n) = modeProjVec a (freqCVec (n - 2 • a)) by
      rw [hfreq, modeProjVec_add, modeProjVec_smul, modeProjVec_freqCVec_self, smul_zero, add_zero]]
    exact (norm_modeProjVec_le a _).trans_eq hnorm
  have h1 : ‖freqCVec (n - 2 • n₁)‖ = 2 * ‖halfDiffVec n n₁‖ := by
    rw [norm_freqCVec, ← four_mul_norm_halfDiffVec_sq n n₁,
      show 4 * ‖halfDiffVec n n₁‖ ^ 2 = (2 * ‖halfDiffVec n n₁‖) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  exact ⟨hbound n₁ h1, hbound (n - n₁) (by
    rw [show n - 2 • (n - n₁) = -(n - 2 • n₁) by ext i; simp; ring, freqCVec_neg, norm_neg, h1])⟩

private lemma integral_norm_sq_quadModePair_le {d : ℕ} (hd : 2 ≤ d) {n : Fin d → ℤ} (hn : n ≠ 0)
    (n₁ : Fin d → ℤ) :
    ∫ ω, ‖quadModePair (canonVecGaussianModes d) n n₁ (n - n₁) ω‖ ^ 2
        ∂(vecHermitianGaussianMeasure d) ≤
      8 * ((d : ℝ) + 1) * ‖halfDiffVec n n₁‖ ^ 2 := by
  by_cases hn₁ : n₁ = 0
  · subst hn₁; simp only [quadModePair_zero_left, norm_zero, zero_pow two_ne_zero, integral_zero]
    positivity
  by_cases hn₂ : n - n₁ = 0
  · rw [hn₂]; simp only [quadModePair_zero_right, norm_zero, zero_pow two_ne_zero, integral_zero]
    positivity
  by_cases heq : n₁ = n - n₁
  · have hsum : n₁ + n₁ = n := by nth_rw 2 [heq]; rw [add_sub_cancel]
    simp only [← heq, quadModePair_eq_zero_of_eq _ hsum, norm_zero, zero_pow two_ne_zero,
      integral_zero]; positivity
  rw [integral_norm_sq_quadModePair hn (add_sub_cancel n₁ n) heq]
  obtain ⟨hm1, hm2⟩ := norm_modeProjVec_freqCVec_le n n₁
  obtain ⟨ht1_nn, ht1_le⟩ := traceProjPair_nonneg_and_le hd n n₁
  obtain ⟨ht2_nn, ht2_le⟩ := traceProjPair_nonneg_and_le hd n (n - n₁)
  have hre : (⟪modeProjVec n (modeProjVec n₁ (freqCVec n)),
      modeProjVec n (modeProjVec (n - n₁) (freqCVec n))⟫_ℂ).re ≤
      (2 * ‖halfDiffVec n n₁‖) * (2 * ‖halfDiffVec n n₁‖) :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ((mul_le_mul
      (norm_modeProjVec_le _ _) (norm_modeProjVec_le _ _) (norm_nonneg _) (norm_nonneg _)).trans
      (mul_le_mul hm1 hm2 (norm_nonneg _) (by positivity))))
  linarith only [hre, mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hm1 2) ht2_le ht2_nn
    (by positivity), mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hm2 2) ht1_le ht1_nn
    (by positivity)]

private lemma det2_sq_add_dot2_sq (n : Fin 2 → ℤ) (m : Vec 2) :
    (det2 n m) ^ 2 + (dot2 n m) ^ 2 = (freqSq n : ℝ) * ‖m‖ ^ 2 := by
  rw [det2_def, dot2_def, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), cast_freqSq_real,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]; ring

private lemma integral_norm_sq_quadModePair_twoD_le {n : Fin 2 → ℤ} (hn : n ≠ 0)
    (n₁ : Fin 2 → ℤ) (hn₁ : n₁ ≠ 0) (hn₂ : n - n₁ ≠ 0) (hne : n₁ ≠ n - n₁) :
    ∫ ω, ‖quadModePair (canonVecGaussianModes 2) n n₁ (n - n₁) ω‖ ^ 2
        ∂(vecHermitianGaussianMeasure 2) ≤
      4 * (freqSq n : ℝ) * ‖halfDiffVec n n₁‖ ^ 4 /
        ((freqSq n₁ : ℝ) * (freqSq (n - n₁) : ℝ)) := by
  rw [integral_norm_sq_quadModePair_twoD hn hn₁ hn₂ (add_sub_cancel n₁ n) hne]
  have hid := det2_sq_add_dot2_sq n (halfDiffVec n n₁)
  have hdet : (det2 n (halfDiffVec n n₁)) ^ 2 ≤ (freqSq n : ℝ) * ‖halfDiffVec n n₁‖ ^ 2 := by
    linarith only [hid, sq_nonneg (dot2 n (halfDiffVec n n₁))]
  have hdot : (dot2 n (halfDiffVec n n₁)) ^ 2 ≤ (freqSq n : ℝ) * ‖halfDiffVec n n₁‖ ^ 2 := by
    linarith only [hid, sq_nonneg (det2 n (halfDiffVec n n₁))]
  have hnum : 4 * (det2 n (halfDiffVec n n₁)) ^ 2 * (dot2 n (halfDiffVec n n₁)) ^ 2 ≤
      4 * (freqSq n : ℝ) ^ 2 * ‖halfDiffVec n n₁‖ ^ 4 := by
    nlinarith only [mul_le_mul hdet hdot (sq_nonneg _) (by positivity)]
  have hfn : (freqSq n : ℝ) ≠ 0 := by exact_mod_cast (freqSq_pos_iff.mpr hn).ne'
  refine (div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ (freqSq n : ℝ) *
    (freqSq n₁ : ℝ) * (freqSq (n - n₁) : ℝ))).trans_eq (by field_simp [hfn])

private lemma rpow_neg_le_pow_abs {w B : ℝ} (hw1 : 1 ≤ w) (hwB : w ≤ B) (α : ℝ) :
    w ^ (-α) ≤ B ^ |α| := by
  by_cases hα : 0 ≤ α
  · exact (Real.rpow_le_one_of_one_le_of_nonpos hw1 (by linarith only [hα])).trans
      (Real.one_le_rpow (hw1.trans hwB) (abs_nonneg _))
  · rw [abs_of_neg (not_le.mp hα)]
    exact Real.rpow_le_rpow (by linarith only [hw1]) hwB (by linarith only [hα])

private lemma rpow_neg_shell_bounds {j u : ℝ} (hj : 0 < j) (hu1 : (1 / 16 : ℝ) * j ≤ u)
    (hu2 : u ≤ j) (α : ℝ) :
    (16 : ℝ) ^ (-|α|) * j ^ (-α) ≤ u ^ (-α) ∧ u ^ (-α) ≤ (16 : ℝ) ^ |α| * j ^ (-α) := by
  have hup : 0 < u := by nlinarith only [hu1, hj]
  have hlo := rpow_neg_le_pow_abs (B := 16) ((one_le_div hup).mpr hu2)
    ((div_le_iff₀ hup).mpr (by linarith only [hu1])) α
  have hhi : (j / u) ^ α ≤ 16 ^ |α| := by
    simpa only [neg_neg, abs_neg] using rpow_neg_le_pow_abs (B := 16)
      ((one_le_div hup).mpr hu2) ((div_le_iff₀ hup).mpr (by linarith only [hu1])) (-α)
  have heq : u ^ (-α) = (j / u) ^ α * j ^ (-α) := by
    rw [Real.div_rpow hj.le hup.le, Real.rpow_neg hj.le, Real.rpow_neg hup.le]; field_simp
  refine ⟨?_, heq ▸ mul_le_mul_of_nonneg_right hhi (by positivity)⟩
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16), heq]
  exact mul_le_mul_of_nonneg_right ((inv_anti₀ (Real.rpow_pos_of_pos (div_pos hj hup) _)
    hlo).trans_eq (by rw [Real.rpow_neg (div_pos hj hup).le, inv_inv])) (by positivity)

lemma heatModeWeight_sq_eq {d : ℕ} (α t : ℝ) {j : ℕ} {n : Fin d → ℤ}
    (hn : n ∈ freqShell d j) {n₁ : Fin d → ℤ} (hn₁ : n₁ ≠ 0) (hn₂ : n - n₁ ≠ 0) :
    (heatModeWeight α t n₁ (n - n₁)) ^ 2 =
      Real.exp (-t * (j : ℝ) - 4 * t * ‖halfDiffVec n n₁‖ ^ 2) *
        ((freqSq n₁ : ℝ) ^ (-α) * (freqSq (n - n₁) : ℝ) ^ (-α)) := by
  simp only [heatModeWeight, hn₁, hn₂, or_self, ↓reduceIte, mul_pow,
    ← Real.exp_nat_mul (-t * _) 2, ← Real.rpow_natCast ((freqSq _ : ℝ) ^ (-α / 2)) 2,
    ← Real.rpow_mul (Nat.cast_nonneg _)]
  rw [freqSq_add_sub_eq_halfDiff, mem_freqShell_iff.mp hn,
    show -α / 2 * ((2 : ℕ) : ℝ) = -α by push_cast; ring,
    show ((2 : ℕ) : ℝ) * (-t * ((j : ℝ) / 2 + 2 * ‖halfDiffVec n n₁‖ ^ 2)) =
      -t * (j : ℝ) - 4 * t * ‖halfDiffVec n n₁‖ ^ 2 by push_cast; ring]

private lemma norm_toRealVec_pair_bounds {d : ℕ} (n n₁ : Fin d → ℤ) :
    ((1 / 2 : ℝ) * ‖toRealVec n‖ - ‖halfDiffVec n n₁‖ ≤ ‖toRealVec n₁‖ ∧
      ‖toRealVec n₁‖ ≤ (1 / 2 : ℝ) * ‖toRealVec n‖ + ‖halfDiffVec n n₁‖) ∧
    ((1 / 2 : ℝ) * ‖toRealVec n‖ - ‖halfDiffVec n n₁‖ ≤ ‖toRealVec (n - n₁)‖ ∧
      ‖toRealVec (n - n₁)‖ ≤ (1 / 2 : ℝ) * ‖toRealVec n‖ + ‖halfDiffVec n n₁‖) := by
  have hs : ‖(1 / 2 : ℝ) • toRealVec n‖ = (1 / 2 : ℝ) * ‖toRealVec n‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h1a := norm_add_le (toRealVec n₁) (halfDiffVec n n₁)
  nth_rw 1 [toRealVec_eq_sub_halfDiff] at h1a; rw [sub_add_cancel, hs] at h1a
  have h1b : ‖toRealVec n₁‖ ≤ (1 / 2 : ℝ) * ‖toRealVec n‖ + ‖halfDiffVec n n₁‖ := by
    rw [toRealVec_eq_sub_halfDiff]; exact (norm_sub_le _ _).trans_eq (by rw [hs])
  have h2a := norm_sub_le (toRealVec (n - n₁)) (halfDiffVec n n₁)
  nth_rw 1 [toRealVec_sub_eq_add_halfDiff] at h2a; rw [add_sub_cancel_right, hs] at h2a
  have h2b : ‖toRealVec (n - n₁)‖ ≤ (1 / 2 : ℝ) * ‖toRealVec n‖ + ‖halfDiffVec n n₁‖ := by
    rw [toRealVec_sub_eq_add_halfDiff]; exact (norm_add_le _ _).trans_eq (by rw [hs])
  exact ⟨⟨by linarith only [h1a], h1b⟩, ⟨by linarith only [h2a], h2b⟩⟩

lemma heatModeWeight_sq_mul_integral_quadModePair_le {d : ℕ} (hd : 2 ≤ d) (α : ℝ)
    {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ}, 1 ≤ j → ∀ n ∈ freqShell d j, ∀ n₁ : Fin d → ℤ,
      (heatModeWeight α t n₁ (n - n₁)) ^ 2 *
          ∫ ω, ‖quadModePair (canonVecGaussianModes d) n n₁ (n - n₁) ω‖ ^ 2
            ∂(vecHermitianGaussianMeasure d) ≤
        C * Real.exp (-t * (j : ℝ)) * (j : ℝ) ^ (-2 * α - (betaDim d : ℝ)) *
          (1 + ‖halfDiffVec n n₁‖ ^ 2) ^ 2 * Real.exp (-t * ‖halfDiffVec n n₁‖ ^ 2) := by
  obtain ⟨Cj, _, hCj⟩ :=
    rpow_mul_exp_neg_le (2 * α + (betaDim d : ℝ) + 1) (c := t / 8) (by positivity)
  obtain ⟨Cm, _, hCm⟩ := rpow_mul_exp_neg_le (2 * |α|) (c := t) ht
  let C1 : ℝ := max (16 ^ (2 * |α|) * 1024 * ((d : ℝ) + 1))
    (8 * ((d : ℝ) + 1) * 10 ^ (2 * |α|) * Real.exp t * Cj * Cm)
  refine ⟨C1, by positivity, fun {j} hj n hn n₁ ↦ ?_⟩
  have hfsn : freqSq n = j := mem_freqShell_iff.mp hn
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hn0 : n ≠ 0 := one_le_freqSq_iff.mp (hfsn ▸ hj)
  by_cases hzero : n₁ = 0 ∨ n - n₁ = 0
  · simp only [heatModeWeight, hzero, ↓reduceIte, zero_pow two_ne_zero, zero_mul]; positivity
  push Not at hzero; obtain ⟨hn₁, hn₂⟩ := hzero
  have hf1_ge : (1 : ℝ) ≤ freqSq n₁ := Nat.one_le_cast.mpr (one_le_freqSq_iff.mpr hn₁)
  have hf2_ge : (1 : ℝ) ≤ freqSq (n - n₁) := Nat.one_le_cast.mpr (one_le_freqSq_iff.mpr hn₂)
  have hwsq := heatModeWeight_sq_eq α t hn hn₁ hn₂
  have hnr_sq : ‖toRealVec n‖ ^ 2 = (j : ℝ) := by rw [norm_toRealVec_sq, hfsn]
  by_cases hsmall : ‖halfDiffVec n n₁‖ ≤ (1 / 4 : ℝ) * ‖toRealVec n‖
  · obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := norm_toRealVec_pair_bounds n n₁
    have hsq_bd (a : Fin d → ℤ)
        (ha1 : (1 / 2 : ℝ) * ‖toRealVec n‖ - ‖halfDiffVec n n₁‖ ≤ ‖toRealVec a‖)
        (ha2 : ‖toRealVec a‖ ≤ (1 / 2 : ℝ) * ‖toRealVec n‖ + ‖halfDiffVec n n₁‖) :
        (1 / 16 : ℝ) * (j : ℝ) ≤ (freqSq a : ℝ) ∧ (freqSq a : ℝ) ≤ (j : ℝ) := by
      rw [← hnr_sq, ← norm_toRealVec_sq a]
      have hlo : (1 / 4 : ℝ) * ‖toRealVec n‖ ≤ ‖toRealVec a‖ := by linarith only [ha1, hsmall]
      have hhi : ‖toRealVec a‖ ≤ (3 / 4 : ℝ) * ‖toRealVec n‖ := by linarith only [ha2, hsmall]
      exact ⟨by nlinarith only [hlo, norm_nonneg (toRealVec n), norm_nonneg (toRealVec a)],
        by nlinarith only [hhi, norm_nonneg (toRealVec n), norm_nonneg (toRealVec a)]⟩
    obtain ⟨hf1_lo, hf1_hi⟩ := hsq_bd n₁ h1a h1b
    obtain ⟨hf2_lo, hf2_hi⟩ := hsq_bd (n - n₁) h2a h2b
    have hw_bd : (heatModeWeight α t n₁ (n - n₁)) ^ 2 ≤ 16 ^ (2 * |α|) *
        Real.exp (-t * (j : ℝ)) * (j : ℝ) ^ (-2 * α) * Real.exp (-t * ‖halfDiffVec n n₁‖ ^ 2) := by
      have hexp : Real.exp (-t * (j : ℝ) - 4 * t * ‖halfDiffVec n n₁‖ ^ 2) ≤
          Real.exp (-t * (j : ℝ)) * Real.exp (-t * ‖halfDiffVec n n₁‖ ^ 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith only [ht, sq_nonneg ‖halfDiffVec n n₁‖])
      have hrp : (freqSq n₁ : ℝ) ^ (-α) * (freqSq (n - n₁) : ℝ) ^ (-α) ≤
          16 ^ (2 * |α|) * (j : ℝ) ^ (-2 * α) := by
        refine (mul_le_mul (rpow_neg_shell_bounds hjpos hf1_lo hf1_hi α).2
          (rpow_neg_shell_bounds hjpos hf2_lo hf2_hi α).2 (by positivity)
          (by positivity)).trans_eq ?_
        rw [mul_mul_mul_comm, ← Real.rpow_add (by norm_num), ← Real.rpow_add hjpos]
        congr 2 <;> ring
      rw [hwsq]; exact (mul_le_mul hexp hrp (by positivity) (by positivity)).trans_eq (by ring)
    have hV : ∫ ω, ‖quadModePair (canonVecGaussianModes d) n n₁ (n - n₁) ω‖ ^ 2
          ∂(vecHermitianGaussianMeasure d) ≤
        1024 * ((d : ℝ) + 1) * (j : ℝ) ^ (-(betaDim d : ℝ)) *
          (1 + ‖halfDiffVec n n₁‖ ^ 2) ^ 2 := by
      have hm24 : ‖halfDiffVec n n₁‖ ^ 2 ≤ (1 + ‖halfDiffVec n n₁‖ ^ 2) ^ 2 ∧
          ‖halfDiffVec n n₁‖ ^ 4 ≤ (1 + ‖halfDiffVec n n₁‖ ^ 2) ^ 2 :=
        ⟨by nlinarith only [sq_nonneg ‖halfDiffVec n n₁‖],
         by nlinarith only [sq_nonneg ‖halfDiffVec n n₁‖]⟩
      by_cases hd2 : d = 2
      · subst hd2; rw [betaDim_two, Nat.cast_one, Real.rpow_neg_one]
        have hV2 : ∫ ω, ‖quadModePair (canonVecGaussianModes 2) n n₁ (n - n₁) ω‖ ^ 2
              ∂(vecHermitianGaussianMeasure 2) ≤ 1024 * ‖halfDiffVec n n₁‖ ^ 4 * (j : ℝ)⁻¹ := by
          by_cases heq : n₁ = n - n₁
          · have hsum : n₁ + n₁ = n := by nth_rw 2 [heq]; rw [add_sub_cancel]
            simp only [← heq, quadModePair_eq_zero_of_eq _ hsum, norm_zero,
              zero_pow two_ne_zero, integral_zero]; positivity
          refine (integral_norm_sq_quadModePair_twoD_le hn0 n₁ hn₁ hn₂ heq).trans ?_
          rw [hfsn]; exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul hf1_lo hf2_lo (by positivity) (by positivity))).trans_eq
            (by field_simp [hjpos.ne']; ring)
        exact hV2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num : (1024 : ℝ) ≤
          1024 * (((2 : ℕ) : ℝ) + 1)) hm24.2 (by positivity) (by positivity))
          (inv_nonneg.mpr hjpos.le)).trans_eq (by ring))
      · rw [betaDim_of_ne_two hd2, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
        exact (integral_norm_sq_quadModePair_le hd hn0 n₁).trans ((mul_le_mul
          (mul_le_mul_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 1024) (by positivity)) hm24.1
          (by positivity) (by positivity)).trans_eq (by ring))
    refine (mul_le_mul hw_bd hV (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)).trans ?_
    rw [show (16 ^ (2 * |α|) * Real.exp (-t * (j : ℝ)) * (j : ℝ) ^ (-2 * α) *
        Real.exp (-t * ‖halfDiffVec n n₁‖ ^ 2)) * (1024 * ((d : ℝ) + 1) *
        (j : ℝ) ^ (-(betaDim d : ℝ)) * (1 + ‖halfDiffVec n n₁‖ ^ 2) ^ 2) =
        (16 ^ (2 * |α|) * 1024 * ((d : ℝ) + 1)) * Real.exp (-t * (j : ℝ)) *
        ((j : ℝ) ^ (-2 * α) * (j : ℝ) ^ (-(betaDim d : ℝ))) * (1 + ‖halfDiffVec n n₁‖ ^ 2) ^ 2 *
        Real.exp (-t * ‖halfDiffVec n n₁‖ ^ 2) by ring, ← Real.rpow_add hjpos,
      show -2 * α + -(betaDim d : ℝ) = -2 * α - (betaDim d : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) (by positivity))
      (by positivity)) (Real.exp_pos _).le
  · push Not at hsmall
    have hj_lt : (j : ℝ) < 16 * ‖halfDiffVec n n₁‖ ^ 2 := by
      rw [← hnr_sq]
      nlinarith only [hsmall, norm_nonneg (toRealVec n), norm_nonneg (halfDiffVec n n₁)]
    have hsum_le :
        (freqSq n₁ : ℝ) + (freqSq (n - n₁) : ℝ) ≤ 10 * (1 + ‖halfDiffVec n n₁‖ ^ 2) := by
      rw [freqSq_add_sub_eq_halfDiff, hfsn]; linarith only [hj_lt]
    have hrpow_prod : (freqSq n₁ : ℝ) ^ (-α) * (freqSq (n - n₁) : ℝ) ^ (-α) ≤
        10 ^ (2 * |α|) * (1 + ‖halfDiffVec n n₁‖ ^ 2) ^ (2 * |α|) := by
      refine (mul_le_mul (rpow_neg_le_pow_abs (B := 10 * (1 + ‖halfDiffVec n n₁‖ ^ 2))
        hf1_ge (by linarith only [hsum_le, hf2_ge]) α) (rpow_neg_le_pow_abs
        (B := 10 * (1 + ‖halfDiffVec n n₁‖ ^ 2)) hf2_ge (by linarith only [hsum_le, hf1_ge]) α)
        (by positivity) (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (by norm_num) (by positivity), mul_mul_mul_comm,
        ← Real.rpow_add (by norm_num), ← Real.rpow_add (by positivity)]; congr 2 <;> ring
    have hexp_split : Real.exp (-t * (j : ℝ) - 4 * t * ‖halfDiffVec n n₁‖ ^ 2) ≤
        Real.exp (-t * (j : ℝ)) * Real.exp (-(t / 8) * (j : ℝ)) *
          Real.exp (-t * (1 + ‖halfDiffVec n n₁‖ ^ 2)) * Real.exp t *
          Real.exp (-t * ‖halfDiffVec n n₁‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith only [ht, hj_lt])
    have hV_bd : ∫ ω, ‖quadModePair (canonVecGaussianModes d) n n₁ (n - n₁) ω‖ ^ 2
          ∂(vecHermitianGaussianMeasure d) ≤
        8 * ((d : ℝ) + 1) * (j : ℝ) * (1 + ‖halfDiffVec n n₁‖ ^ 2) ^ 2 := by
      have hm1 : ‖halfDiffVec n n₁‖ ^ 2 ≤ (1 + ‖halfDiffVec n n₁‖ ^ 2) ^ 2 := by
        nlinarith only [sq_nonneg ‖halfDiffVec n n₁‖]
      exact (integral_norm_sq_quadModePair_le hd hn0 n₁).trans ((mul_le_mul_of_nonneg_left
        ((le_mul_of_one_le_left (sq_nonneg _) (Nat.one_le_cast.mpr hj)).trans
        (mul_le_mul_of_nonneg_left hm1 hjpos.le)) (by positivity)).trans_eq (by ring))
    have hCj_bd : (j : ℝ) * Real.exp (-(t / 8) * (j : ℝ)) ≤
        Cj * (j : ℝ) ^ (-2 * α - (betaDim d : ℝ)) := by
      nth_rw 1 [← Real.rpow_one (j : ℝ)]
      rw [show (1 : ℝ) = (-2 * α - (betaDim d : ℝ)) + (2 * α + (betaDim d : ℝ) + 1) by ring,
        Real.rpow_add hjpos, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hCj _ (Nat.one_le_cast.mpr hj))
        (by positivity)).trans_eq (mul_comm _ _)
    have hCm_bd :=
      hCm (1 + ‖halfDiffVec n n₁‖ ^ 2) (by linarith only [sq_nonneg ‖halfDiffVec n n₁‖])
    let ej := Real.exp (-t * (j : ℝ)); let em := Real.exp (-t * ‖halfDiffVec n n₁‖ ^ 2)
    let m2 := (1 + ‖halfDiffVec n n₁‖ ^ 2) ^ 2; let p1 := Real.exp (-(t / 8) * (j : ℝ))
    let p2 := Real.exp (-t * (1 + ‖halfDiffVec n n₁‖ ^ 2))
    rw [hwsq]
    have hmul1 := (mul_le_mul (mul_le_mul hexp_split hrpow_prod (by positivity) (by positivity))
      hV_bd (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)).trans_eq (show
        (ej * p1 * p2 * Real.exp t * em * (10 ^ (2 * |α|) * (1 + ‖halfDiffVec n n₁‖ ^ 2) ^
          (2 * |α|))) * (8 * ((d : ℝ) + 1) * (j : ℝ) * m2) =
        (8 * ((d : ℝ) + 1) * 10 ^ (2 * |α|) * Real.exp t * ej * m2 * em) *
          (((j : ℝ) * p1) * ((1 + ‖halfDiffVec n n₁‖ ^ 2) ^ (2 * |α|) * p2)) by ring)
    have hmul2 := mul_le_mul_of_nonneg_left (mul_le_mul hCj_bd hCm_bd (by positivity)
      (by positivity)) (by positivity : 0 ≤ 8 * ((d : ℝ) + 1) * 10 ^ (2 * |α|) *
      Real.exp t * ej * m2 * em)
    exact (hmul1.trans hmul2).trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (Real.exp_pos _).le) (by positivity)) (by positivity)) (by positivity)))

/-- Centered integer coordinate box $[-k, k]^d \subset \mathbb{Z}^d$. -/
def piBox {d : ℕ} (k : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(k : ℤ)) (k : ℤ)

theorem piBox_def {d : ℕ} (k : ℕ) :
    piBox k = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(k : ℤ)) (k : ℤ) := by rfl

/-- Symmetrized exhaustion box $B_k \cup (n - B_k)$ invariant under $n_1 \mapsto n - n_1$. -/
def symBox {d : ℕ} (n : Fin d → ℤ) (k : ℕ) : Finset (Fin d → ℤ) :=
  piBox k ∪ (piBox k).image (fun m ↦ n - m)

theorem symBox_def {d : ℕ} (n : Fin d → ℤ) (k : ℕ) :
    symBox n k = piBox k ∪ (piBox k).image (fun m ↦ n - m) := by rfl

lemma symBox_mono {d : ℕ} (n : Fin d → ℤ) : Monotone (symBox n) := fun k₁ k₂ hk ↦ by
  have hpi : piBox (d := d) k₁ ⊆ piBox k₂ := fun m hm ↦ by
    simp only [piBox, Fintype.mem_piFinset, Finset.mem_Icc] at hm ⊢
    intro i; exact ⟨by linarith [(hm i).1], by linarith [(hm i).2]⟩
  exact Finset.union_subset_union hpi (Finset.image_subset_image hpi)

lemma mem_symBox_sub_iff {d : ℕ} (n : Fin d → ℤ) (k : ℕ) (n₁ : Fin d → ℤ) :
    n - n₁ ∈ symBox n k ↔ n₁ ∈ symBox n k := by
  have h1 (m : Fin d → ℤ) : m ∈ symBox n k → n - m ∈ symBox n k := fun hm ↦ by
    rcases Finset.mem_union.mp hm with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, h, rfl⟩)
    · rcases Finset.mem_image.mp h with ⟨a, ha, rfl⟩
      rw [sub_sub_cancel]; exact Finset.mem_union_left _ ha
  exact ⟨fun h ↦ by simpa [sub_sub_cancel] using h1 (n - n₁) h, h1 n₁⟩

private lemma exists_mem_symBox {d : ℕ} (n m : Fin d → ℤ) : ∃ k : ℕ, m ∈ symBox n k := by
  refine ⟨Finset.univ.sup fun i : Fin d ↦ (m i).natAbs, Finset.mem_union_left _ ?_⟩
  simp only [piBox, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i; have hle := Finset.le_sup (f := fun j : Fin d ↦ (m j).natAbs) (Finset.mem_univ i)
  exact abs_le.mp (by simpa [← Int.abs_eq_natAbs] using Int.ofNat_le.mpr hle)

lemma tendsto_sum_symBox {d : ℕ} {E : Type*} [NormedAddCommGroup E] (n : Fin d → ℤ)
    {f : (Fin d → ℤ) → E} (hf : Summable f) :
    Filter.Tendsto (fun k ↦ ∑ m ∈ symBox n k, f m) Filter.atTop (𝓝 (∑' m, f m)) := by
  refine hf.hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun F ↦ ?_); classical
  refine ⟨F.sup fun m ↦ Classical.choose (exists_mem_symBox n m), fun k hk m hm ↦ ?_⟩
  exact symBox_mono n ((Finset.le_sup hm).trans hk) (Classical.choose_spec (exists_mem_symBox n m))

private lemma ennreal_tsum_eq_iSup_symBox {d : ℕ} (n : Fin d → ℤ) (g : (Fin d → ℤ) → ℝ≥0∞) :
    ∑' m, g m = ⨆ k : ℕ, ∑ m ∈ symBox n k, g m := by
  refine le_antisymm ?_ (iSup_le fun k ↦
    (CompleteLattice.summable (f := g)).sum_le_tsum (symBox n k) fun _ _ ↦ zero_le)
  rw [tsum_eq_iSup_sum]; refine iSup_le fun F ↦ ?_; classical
  set k : ℕ := F.sup fun m ↦ Classical.choose (exists_mem_symBox n m)
  exact (Finset.sum_le_sum_of_subset fun m hm ↦ symBox_mono n (Finset.le_sup hm)
    (Classical.choose_spec (exists_mem_symBox n m))).trans
    (le_iSup (fun k ↦ ∑ m ∈ symBox n k, g m) k)

lemma heatModeSum_dom {d : ℕ} (hd : 2 ≤ d) (α : ℝ) {t : ℝ} (ht : 0 < t)
    {n : Fin d → ℤ} (hn : n ≠ 0) :
    ∃ B : GaussianModeSpace d → ℝ, Measurable B ∧ (∀ ω, 0 ≤ B ω) ∧
      Integrable (fun ω ↦ B ω ^ 4) (vecHermitianGaussianMeasure d) ∧
      Integrable (fun ω ↦ B ω ^ 2) (vecHermitianGaussianMeasure d) ∧
      (∀ᵐ ω ∂(vecHermitianGaussianMeasure d), Summable fun n₁ : Fin d → ℤ ↦
        ‖heatModeWeight α t n₁ (n - n₁) •
          quadModePair (canonVecGaussianModes d) n n₁ (n - n₁) ω‖) ∧
      (∀ᵐ ω ∂(vecHermitianGaussianMeasure d), ∀ k : ℕ,
        ‖∑ n₁ ∈ symBox n k, heatModeWeight α t n₁ (n - n₁) •
          quadModePair (canonVecGaussianModes d) n n₁ (n - n₁) ω‖ ≤ B ω) ∧
      (∀ᵐ ω ∂(vecHermitianGaussianMeasure d),
        ‖∑' n₁ : Fin d → ℤ, heatModeWeight α t n₁ (n - n₁) •
          quadModePair (canonVecGaussianModes d) n n₁ (n - n₁) ω‖ ≤ B ω) := by
  let P := vecHermitianGaussianMeasure d; let G := canonVecGaussianModes d
  let f (n₁ : Fin d → ℤ) (ω : GaussianModeSpace d) : ℝ :=
    heatModeWeight α t n₁ (n - n₁) * ‖quadModePair G n n₁ (n - n₁) ω‖
  have hf_meas (n₁) : Measurable (f n₁) := (measurable_quadModePair n n₁ (n - n₁)).norm.const_mul _
  have hf_nn (n₁ ω) : 0 ≤ f n₁ ω := mul_nonneg (heatModeWeight_nonneg ..) (norm_nonneg _)
  have hnf (n₁ ω) : ‖heatModeWeight α t n₁ (n - n₁) • quadModePair G n n₁ (n - n₁) ω‖ =
      f n₁ ω := by rw [norm_smul, Real.norm_of_nonneg (heatModeWeight_nonneg ..)]
  obtain ⟨C1, _, hC1⟩ := heatModeWeight_sq_mul_integral_quadModePair_le hd α ht
  let j := freqSq n; have hj : 1 ≤ j := one_le_freqSq_iff.mpr hn
  let w2 : ℝ := C1 * Real.exp (-t * (j : ℝ)) * (j : ℝ) ^ (-2 * α - (betaDim d : ℝ))
  let b (n₁ : Fin d → ℤ) : ℝ := Real.sqrt (2 * w2) *
    ((1 + ‖halfDiffVec n n₁‖ ^ 2) * Real.exp (-(t / 2) * ‖halfDiffVec n n₁‖ ^ 2))
  have hb_nn (n₁) : 0 ≤ b n₁ := by positivity
  have hb_sum : Summable b := ((summable_halfDiff_rpow_mul_exp n 1
    (by positivity : 0 < t / 2)).1.congr fun n₁ ↦ by simp only [pow_one]).mul_left _
  have help (n₁ : Fin d → ℤ) : eLpNorm (f n₁) 4 P ≤ ENNReal.ofReal (b n₁) := by
    have h4_int : Integrable (fun ω ↦ f n₁ ω ^ 4) P := by
      simpa only [f, mul_pow] using
        (integrable_norm_pow_four_quadModePair n n₁ (n - n₁)).const_mul _
    have h4_le : ∫ ω, f n₁ ω ^ 4 ∂P ≤ b n₁ ^ 4 := by
      have hsq : Real.sqrt (2 * w2) ^ 4 = 4 * w2 ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]; ring
      rw [show (fun ω ↦ f n₁ ω ^ 4) = fun ω ↦ heatModeWeight α t n₁ (n - n₁) ^ 4 *
          ‖quadModePair G n n₁ (n - n₁) ω‖ ^ 4 from funext fun ω ↦ by simp only [f, mul_pow],
        integral_const_mul]
      calc heatModeWeight α t n₁ (n - n₁) ^ 4 * ∫ ω, ‖quadModePair G n n₁ (n - n₁) ω‖ ^ 4 ∂P
          ≤ 4 * ((heatModeWeight α t n₁ (n - n₁)) ^ 2 *
              ∫ ω, ‖quadModePair G n n₁ (n - n₁) ω‖ ^ 2 ∂P) ^ 2 :=
            (mul_le_mul_of_nonneg_left (integral_norm_pow_four_quadModePair_le hn
              (add_sub_cancel n₁ n)) (pow_nonneg (heatModeWeight_nonneg ..) 4)).trans_eq (by ring)
        _ ≤ 4 * (w2 * (1 + ‖halfDiffVec n n₁‖ ^ 2) ^ 2 *
              Real.exp (-t * ‖halfDiffVec n n₁‖ ^ 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _)
              (integral_nonneg fun _ ↦ sq_nonneg _))
              (hC1 hj n (mem_freqShell_iff.mpr rfl) n₁) 2) (by norm_num)
        _ = b n₁ ^ 4 := by simp only [b, mul_pow, hsq, ← Real.exp_nat_mul]; push_cast; ring_nf
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hf_meas n₁).aestronglyMeasurable, ENNReal.toReal_ofNat]
    simp_rw [fun ω ↦ show ‖f n₁ ω‖ₑ ^ (4 : ℝ) = ENNReal.ofReal (f n₁ ω ^ 4) by
      rw [Real.eNorm_of_nonneg (hf_nn n₁ ω), ENNReal.rpow_ofNat,
        ← ENNReal.ofReal_pow (hf_nn n₁ ω) 4],
      ← ofReal_integral_eq_lintegral_ofReal h4_int
        (Eventually.of_forall fun ω ↦ pow_nonneg (hf_nn n₁ ω) 4)]
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h4_le) (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_pow (hb_nn n₁) 4, ← ENNReal.rpow_ofNat, ← ENNReal.rpow_mul,
      show (4 : ℝ) * (1 / (4 : ℝ)) = 1 by norm_num, ENNReal.rpow_one]
  let E4 (ω : GaussianModeSpace d) : ℝ≥0∞ := ∑' n₁ : Fin d → ℤ, ENNReal.ofReal (f n₁ ω)
  let gk (k : ℕ) (ω : GaussianModeSpace d) : ℝ≥0∞ := ∑ n₁ ∈ symBox n k, ENNReal.ofReal (f n₁ ω)
  have hE4_meas : Measurable E4 := Measurable.tsum fun n₁ ↦ (hf_meas n₁).ennreal_ofReal
  have hgk_int (k : ℕ) : ∫⁻ ω, (gk k ω) ^ (4 : ℕ) ∂P ≤ ENNReal.ofReal (∑' n₁, b n₁) ^ (4 : ℕ) := by
    have hSk_elp := (eLpNorm_sum_le (s := symBox n k) (f := f) (p := 4) (μ := P)
      (by norm_num)).trans (((CompleteLattice.summable (f := fun n₁ ↦
        eLpNorm (f n₁) 4 P)).sum_le_tsum (symBox n k) fun _ _ ↦ zero_le).trans
      ((tsum_le_tsum help).trans_eq (ENNReal.ofReal_tsum_of_nonneg hb_nn hb_sum).symm))
    rw [show (∑ i ∈ symBox n k, f i) = fun ω ↦ ∑ i ∈ symBox n k, f i ω from
        funext fun ω ↦ Finset.sum_apply ω _ f,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (Finset.measurable_sum _ fun n₁ _ ↦ hf_meas n₁).aestronglyMeasurable,
      ENNReal.toReal_ofNat] at hSk_elp
    have hpow4 := ENNReal.rpow_le_rpow hSk_elp (by norm_num : (0 : ℝ) ≤ 4)
    rw [← ENNReal.rpow_mul, show (1 / (4 : ℝ)) * 4 = 1 by norm_num, ENNReal.rpow_one] at hpow4
    refine (le_of_eq (lintegral_congr fun ω ↦ ?_)).trans
      (hpow4.trans_eq (by rw [ENNReal.rpow_ofNat]))
    dsimp only [gk]; rw [← ENNReal.ofReal_sum_of_nonneg fun n₁ _ ↦ hf_nn n₁ ω,
      Real.eNorm_of_nonneg (Finset.sum_nonneg fun n₁ _ ↦ hf_nn n₁ ω), ENNReal.rpow_ofNat]
  have hE4_int : ∫⁻ ω, E4 ω ^ (4 : ℕ) ∂P ≤ ENNReal.ofReal (∑' n₁, b n₁) ^ (4 : ℕ) := by
    simp_rw [show ∀ ω, E4 ω ^ (4 : ℕ) = ⨆ k : ℕ, gk k ω ^ (4 : ℕ) from
      fun ω ↦ by dsimp only [E4, gk]; rw [ennreal_tsum_eq_iSup_symBox n, ENNReal.iSup_pow]]
    rw [lintegral_iSup (fun k ↦ (Finset.measurable_sum _ fun n₁ _ ↦
        (hf_meas n₁).ennreal_ofReal).pow_const 4)
      (fun k₁ k₂ hk ω ↦ pow_le_pow_left' (Finset.sum_le_sum_of_subset (symBox_mono n hk)) 4)]
    exact iSup_le hgk_int
  have hae_top : ∀ᵐ ω ∂P, E4 ω < ⊤ :=
    (ae_lt_top (hE4_meas.pow_const 4) (lt_of_le_of_lt hE4_int
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)).ne).mono fun ω hω ↦ by
      by_contra hge; simp [top_le_iff.mp (not_lt.mp hge)] at hω
  let B (ω : GaussianModeSpace d) : ℝ := (E4 ω).toReal
  have hB4_int : Integrable (fun ω ↦ B ω ^ 4) P :=
    ⟨(hE4_meas.ennreal_toReal.pow_const 4).aestronglyMeasurable, (lintegral_mono fun ω ↦ by
      rw [Real.eNorm_of_nonneg (pow_nonneg ENNReal.toReal_nonneg 4),
        ENNReal.ofReal_pow ENNReal.toReal_nonneg 4]
      exact pow_le_pow_left' ENNReal.ofReal_toReal_le 4).trans_lt
      (lt_of_le_of_lt hE4_int (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))⟩
  have hsumm_ae : ∀ᵐ ω ∂P, Summable fun n₁ : Fin d → ℤ ↦
      ‖heatModeWeight α t n₁ (n - n₁) • quadModePair G n n₁ (n - n₁) ω‖ :=
    hae_top.mono fun ω hω ↦ (ENNReal.summable_toReal hω.ne).congr fun n₁ ↦ by
      rw [hnf, ENNReal.toReal_ofReal (hf_nn n₁ ω)]
  refine ⟨B, hE4_meas.ennreal_toReal, fun _ ↦ ENNReal.toReal_nonneg, hB4_int,
    (hB4_int.add (integrable_const (1 : ℝ))).mono' (hE4_meas.ennreal_toReal.pow_const
      2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
      nlinarith only [sq_nonneg (B ω ^ 2 - 1)]), hsumm_ae,
    hae_top.mono fun ω hω k ↦ (norm_sum_le _ _).trans ((Finset.sum_congr rfl fun n₁ _ ↦
      hnf n₁ ω).le.trans (by
      rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg fun n₁ _ ↦ hf_nn n₁ ω),
        ENNReal.ofReal_sum_of_nonneg fun n₁ _ ↦ hf_nn n₁ ω]
      exact ENNReal.toReal_mono hω.ne ((CompleteLattice.summable (f := fun n₁ ↦
        ENNReal.ofReal (f n₁ ω))).sum_le_tsum (symBox n k) fun _ _ ↦ zero_le))),
    hsumm_ae.mono fun ω hsumm ↦ (norm_tsum_le_tsum_norm hsumm).trans (by
      rw [tsum_congr fun n₁ ↦ hnf n₁ ω, ← ENNReal.toReal_ofReal (tsum_nonneg fun n₁ ↦ hf_nn n₁ ω),
        ENNReal.ofReal_tsum_of_nonneg (fun n₁ ↦ hf_nn n₁ ω)
        (hsumm.congr fun n₁ ↦ hnf n₁ ω)])⟩

private lemma summable_heatModeWeight_sq_mul_integral {d : ℕ} (hd : 2 ≤ d) (α : ℝ) {t : ℝ}
    (ht : 0 < t) {n : Fin d → ℤ} (hn : n ≠ 0) :
    Summable fun n₁ : Fin d → ℤ ↦
      (heatModeWeight α t n₁ (n - n₁)) ^ 2 *
        ∫ ω, ‖quadModePair (canonVecGaussianModes d) n n₁ (n - n₁) ω‖ ^ 2
          ∂(vecHermitianGaussianMeasure d) := by
  obtain ⟨C1, _, hC1⟩ := heatModeWeight_sq_mul_integral_quadModePair_le hd α ht
  exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)) (fun n₁ ↦ (hC1 (one_le_freqSq_iff.mpr hn) n
    (mem_freqShell_iff.mpr rfl) n₁).trans_eq (by ring)) ((summable_halfDiff_rpow_mul_exp n 2
    ht).1.mul_left (C1 * Real.exp (-t * (freqSq n : ℝ)) *
      (freqSq n : ℝ) ^ (-2 * α - (betaDim d : ℝ))))

private lemma integral_norm_sq_heatModeSum_eq {d : ℕ} (hd : 2 ≤ d) (α : ℝ) {t : ℝ} (ht : 0 < t)
    {n : Fin d → ℤ} (hn : n ≠ 0) :
    let P := vecHermitianGaussianMeasure d
    let S : GaussianModeSpace d → CVec d := fun ω ↦ ∑' n₁ : Fin d → ℤ,
      heatModeWeight α t n₁ (n - n₁) • quadModePair (canonVecGaussianModes d) n n₁ (n - n₁) ω
    Integrable (fun ω ↦ ‖S ω‖ ^ 4) P ∧ Integrable (fun ω ↦ ‖S ω‖ ^ 2) P ∧
      ∫ ω, ‖S ω‖ ^ 2 ∂P = 2 * ∑' n₁ : Fin d → ℤ, (heatModeWeight α t n₁ (n - n₁)) ^ 2 *
        ∫ ω, ‖quadModePair (canonVecGaussianModes d) n n₁ (n - n₁) ω‖ ^ 2 ∂P := by
  intro P S; let G := canonVecGaussianModes d
  let Sk (k : ℕ) (ω : GaussianModeSpace d) : CVec d :=
    ∑ n₁ ∈ symBox n k, heatModeWeight α t n₁ (n - n₁) • quadModePair G n n₁ (n - n₁) ω
  have hSk_meas (k : ℕ) : Measurable (Sk k) := Finset.measurable_sum _ fun n₁ _ ↦
    (measurable_quadModePair n n₁ (n - n₁)).const_smul (heatModeWeight α t n₁ (n - n₁))
  obtain ⟨B, _, _, hB4_int, hB2_int, hae_sum, hae_Sk, hae_S⟩ := heatModeSum_dom hd α ht hn
  have hae_lim : ∀ᵐ ω ∂P, Filter.Tendsto (fun k ↦ Sk k ω) Filter.atTop (𝓝 (S ω)) :=
    hae_sum.mono fun ω hω ↦ tendsto_sum_symBox n hω.of_norm
  have hS_meas : AEStronglyMeasurable S P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hSk_meas k).aestronglyMeasurable) hae_lim
  have hS_int (m : ℕ) (hBm : Integrable (fun ω ↦ B ω ^ m) P) : Integrable (fun ω ↦ ‖S ω‖ ^ m) P :=
    hBm.mono' (hS_meas.norm.pow m) (hae_S.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m)]
      exact pow_le_pow_left₀ (norm_nonneg _) hω m)
  have htend_lhs : Filter.Tendsto (fun k ↦ ∫ ω, ‖Sk k ω‖ ^ 2 ∂P) Filter.atTop
      (𝓝 (∫ ω, ‖S ω‖ ^ 2 ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ B ω ^ 2)
      (fun k ↦ ((hSk_meas k).norm.pow_const 2).aestronglyMeasurable) hB2_int
      (fun k ↦ hae_Sk.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hω k) 2)
      (hae_lim.mono fun ω hω ↦ (continuous_norm.pow 2).continuousAt.tendsto.comp hω)
  have hSk_eq (k : ℕ) : ∫ ω, ‖Sk k ω‖ ^ 2 ∂P = 2 * ∑ n₁ ∈ symBox n k,
      (heatModeWeight α t n₁ (n - n₁)) ^ 2 * ∫ ω, ‖quadModePair G n n₁ (n - n₁) ω‖ ^ 2 ∂P := by
    refine Complex.ofReal_injective ?_; rw [← integral_complex_ofReal]
    have hpt (ω : GaussianModeSpace d) : ((‖Sk k ω‖ ^ 2 : ℝ) : ℂ) =
        ∑ n₁ ∈ symBox n k, ∑ n₃ ∈ symBox n k,
          ((heatModeWeight α t n₁ (n - n₁) * heatModeWeight α t n₃ (n - n₃) : ℝ) : ℂ) *
            ⟪quadModePair G n n₁ (n - n₁) ω, quadModePair G n n₃ (n - n₃) ω⟫_ℂ := by
      rw [show ((‖Sk k ω‖ ^ 2 : ℝ) : ℂ) = ⟪Sk k ω, Sk k ω⟫_ℂ by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast]
      have hsmul (r : ℝ) (v : CVec d) : r • v = (r : ℂ) • v := by ext i; simp [Complex.real_smul]
      simp_rw [Sk, hsmul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    rw [funext hpt, integral_finsetSum _ fun n₁ _ ↦ integrable_finsetSum _ fun n₃ _ ↦
      (integrable_quadModePair_inner (G := G) (P := P) n n₁ (n - n₁) n₃ (n - n₃)).const_mul _]
    have hterm (n₁ : Fin d → ℤ) (hn₁ : n₁ ∈ symBox n k) :
        ∫ ω, ∑ n₃ ∈ symBox n k, ((heatModeWeight α t n₁ (n - n₁) *
            heatModeWeight α t n₃ (n - n₃) : ℝ) : ℂ) *
            ⟪quadModePair G n n₁ (n - n₁) ω, quadModePair G n n₃ (n - n₃) ω⟫_ℂ ∂P =
          2 * ((heatModeWeight α t n₁ (n - n₁) ^ 2 : ℝ) : ℂ) *
            ((∫ ω, ‖quadModePair G n n₁ (n - n₁) ω‖ ^ 2 ∂P : ℝ) : ℂ) := by
      rw [integral_finsetSum _ fun n₃ _ ↦ (integrable_quadModePair_inner
        (G := G) (P := P) n n₁ (n - n₁) n₃ (n - n₃)).const_mul _]; simp_rw [integral_const_mul]
      by_cases heq : n₁ = n - n₁
      · have hsum : n₁ + n₁ = n := by nth_rw 2 [heq]; rw [add_sub_cancel]
        simp [fun ω ↦ show quadModePair G n n₁ (n - n₁) ω = 0 from by
          rw [← heq]; exact quadModePair_eq_zero_of_eq G hsum ω]
      · have h_other (n₃ : Fin d → ℤ) (h1 : n₃ ≠ n₁) (h2 : n₃ ≠ n - n₁) :
            ∫ ω, ⟪quadModePair G n n₁ (n - n₁) ω, quadModePair G n n₃ (n - n₃) ω⟫_ℂ ∂P = 0 :=
          integral_quadModePair_inner_eq_zero_of_ne_pair (G := G) (P := P) hn
            (add_sub_cancel n₁ n) fun h ↦ h.elim (fun ⟨ha, _⟩ ↦ h1 ha.symm)
            (fun ⟨_, hb⟩ ↦ h2 hb.symm)
        rw [← Finset.add_sum_erase _ _ hn₁, ← Finset.add_sum_erase _ _
            (Finset.mem_erase.mpr ⟨Ne.symm heq, (mem_symBox_sub_iff n k n₁).mpr hn₁⟩),
          Finset.sum_eq_zero (fun n₃ hn₃ ↦ by
            rw [h_other n₃ (Finset.mem_erase.mp (Finset.mem_erase.mp hn₃).2).1
              (Finset.mem_erase.mp hn₃).1, mul_zero]), add_zero]
        have hcomm : quadModePair G n (n - n₁) (n - (n - n₁)) = quadModePair G n n₁ (n - n₁) := by
          ext ω i; rw [sub_sub_cancel, quadModePair_comm]
        have hnorm : ∫ ω, ⟪quadModePair G n n₁ (n - n₁) ω, quadModePair G n n₁ (n - n₁) ω⟫_ℂ ∂P =
            ((∫ ω, ‖quadModePair G n n₁ (n - n₁) ω‖ ^ 2 ∂P : ℝ) : ℂ) := by
          rw [← integral_complex_ofReal]; exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
            dsimp only; rw [inner_self_eq_norm_sq_to_K]; norm_cast)
        simp_rw [hcomm, sub_sub_cancel, heatModeWeight_comm, hnorm]; push_cast; ring
    rw [Finset.sum_congr rfl hterm]; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n₁ _ ↦ by ring
  have htend_rhs : Filter.Tendsto (fun k ↦ ∫ ω, ‖Sk k ω‖ ^ 2 ∂P) Filter.atTop
      (𝓝 (2 * ∑' n₁ : Fin d → ℤ, (heatModeWeight α t n₁ (n - n₁)) ^ 2 *
        ∫ ω, ‖quadModePair G n n₁ (n - n₁) ω‖ ^ 2 ∂P)) := by
    simp_rw [hSk_eq]
    exact (tendsto_sum_symBox n (summable_heatModeWeight_sq_mul_integral hd α ht hn)).const_mul 2
  exact ⟨hS_int 4 hB4_int, hS_int 2 hB2_int, tendsto_nhds_unique htend_lhs htend_rhs⟩

lemma ae_projShell_nseB_sq_heatGaussianSample {d : ℕ} (α : ℝ) {σ s : ℝ}
    (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) {t : ℝ} (ht : 0 < t) (lam : ℝ) {j : ℕ}
    (hj : 1 ≤ j) :
    (fun ω ↦ Real.exp (lam * t * (j : ℝ)) * ‖projShell j (nseB hs
        (Hdot.embed (by linarith : s ≤ σ) (heatGaussianSample d α σ t ht ω))
        (Hdot.embed hsσ (heatGaussianSample d α σ t ht ω)))‖ ^ 2)
      =ᵐ[vecHermitianGaussianMeasure d]
      fun ω ↦ (Real.exp (lam * t * (j : ℝ)) * (j : ℝ) ^ s / 4) *
        ∑ n ∈ freqShell d j, ‖∑' n₁ : Fin d → ℤ, heatModeWeight α t n₁ (n - n₁) •
          quadModePair (canonVecGaussianModes d) n n₁ (n - n₁) ω‖ ^ 2 := by
  let P := vecHermitianGaussianMeasure d
  have hae_n (n : Fin d → ℤ) (hn : n ∈ freqShell d j) :
      ∀ᵐ ω ∂P, ‖Hdot.fourierCoeff (nseB hs
        (Hdot.embed (by linarith : s ≤ σ) (heatGaussianSample d α σ t ht ω))
        (Hdot.embed hsσ (heatGaussianSample d α σ t ht ω))) n‖ ^ 2 = (1 / 4 : ℝ) *
          ‖∑' n₁ : Fin d → ℤ, heatModeWeight α t n₁ (n - n₁) •
            quadModePair (canonVecGaussianModes d) n n₁ (n - n₁) ω‖ ^ 2 := by
    filter_upwards [fourierCoeff_nseB_heatGaussianSample_ae α hs hsσ ht
      (one_le_freqSq_iff.mp ((mem_freqShell_iff.mp hn) ▸ hj))] with ω hω
    rw [hω, norm_smul, norm_neg, Complex.norm_div, Complex.norm_I, Complex.norm_ofNat, mul_pow]
    norm_num
  filter_upwards [(ae_ball_iff (freqShell d j).countable_toSet).mpr hae_n] with ω hω
  rw [norm_projShell_sq_eq_sum hj, Finset.sum_congr rfl hω, ← Finset.mul_sum]; ring

lemma memLp_and_integral_projShell_nseB_sq {d : ℕ} (hd : 2 ≤ d) (α : ℝ) {σ s : ℝ}
    (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) {t : ℝ} (ht : 0 < t) (lam : ℝ) {j : ℕ}
    (hj : 1 ≤ j) :
    MemLp (fun u : Hdot d σ ↦ Real.exp (lam * t * (j : ℝ)) *
        ‖projShell j (nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u))‖ ^ 2)
      2 (heatGaussianMeasureHdot d α σ t ht) ∧
    Integrable (fun u : Hdot d σ ↦ Real.exp (lam * t * (j : ℝ)) *
        ‖projShell j (nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u))‖ ^ 2)
      (heatGaussianMeasureHdot d α σ t ht) ∧
    ∫ u : Hdot d σ, Real.exp (lam * t * (j : ℝ)) *
        ‖projShell j (nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u))‖ ^ 2
        ∂(heatGaussianMeasureHdot d α σ t ht) =
      (Real.exp (lam * t * (j : ℝ)) * (j : ℝ) ^ s / 2) * ∑ n ∈ freqShell d j, ∑' n₁ : Fin d → ℤ,
        (heatModeWeight α t n₁ (n - n₁)) ^ 2 *
          ∫ ω, ‖quadModePair (canonVecGaussianModes d) n n₁ (n - n₁) ω‖ ^ 2
            ∂(vecHermitianGaussianMeasure d) := by
  let P := vecHermitianGaussianMeasure d
  let F : Hdot d σ → ℝ := fun u ↦ Real.exp (lam * t * (j : ℝ)) *
    ‖projShell j (nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u))‖ ^ 2
  have hF_cont : Continuous F := continuous_const.mul
    ((((projShell j).continuous.comp (continuous_nseB_on_sigma hs hsσ)).norm).pow 2)
  let S (n : Fin d → ℤ) (ω : GaussianModeSpace d) : CVec d := ∑' n₁ : Fin d → ℤ,
    heatModeWeight α t n₁ (n - n₁) • quadModePair (canonVecGaussianModes d) n n₁ (n - n₁) ω
  have hS_prop (n : Fin d → ℤ) (hn : n ∈ freqShell d j) :=
    integral_norm_sq_heatModeSum_eq hd α ht (one_le_freqSq_iff.mp ((mem_freqShell_iff.mp hn) ▸ hj))
  have hmem_sub : ∀ s₀ : Finset (Fin d → ℤ), s₀ ⊆ freqShell d j →
      MemLp (fun ω ↦ ∑ n ∈ s₀, ‖S n ω‖ ^ 2) 2 P := fun s₀ hs₀ ↦ by
    classical induction s₀ using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using (memLp_const (0 : ℝ) : MemLp (fun _ ↦ (0 : ℝ)) 2 P)
    | insert a s₀ ha ih =>
      have ha_m := (memLp_two_iff_integrable_sq (hS_prop a (hs₀
        (Finset.mem_insert_self a s₀))).2.1.aestronglyMeasurable).mpr ((hS_prop a (hs₀
        (Finset.mem_insert_self a s₀))).1.congr (Eventually.of_forall fun _ ↦ by ring))
      exact (memLp_congr_ae (Eventually.of_forall fun ω ↦ by rw [Finset.sum_insert ha]; rfl)).mp
        (ha_m.add (ih fun _ hx ↦ hs₀ (Finset.mem_insert_of_mem hx)))
  have hae_F := ae_projShell_nseB_sq_heatGaussianSample α hs hsσ ht lam hj
  have hmem_F : MemLp F 2 (heatGaussianMeasureHdot d α σ t ht) := by
    rw [heatGaussianMeasureHdot_def, memLp_map_measure_iff hF_cont.aestronglyMeasurable
      (measurable_heatGaussianSample d α σ t ht).aemeasurable]
    exact (memLp_congr_ae hae_F).mpr ((hmem_sub (freqShell d j) Finset.Subset.rfl).const_mul _)
  refine ⟨hmem_F, hmem_F.integrable (by norm_num), ?_⟩
  rw [integral_heatGaussianMeasureHdot ht F hF_cont.measurable, integral_congr_ae hae_F,
    integral_const_mul, integral_finsetSum _ fun n hn ↦ (hS_prop n hn).2.1,
    show ∑ n ∈ freqShell d j, ∫ ω, ‖S n ω‖ ^ 2 ∂P = 2 * ∑ n ∈ freqShell d j, ∑' n₁ : Fin d → ℤ,
      (heatModeWeight α t n₁ (n - n₁)) ^ 2 * ∫ ω, ‖quadModePair (canonVecGaussianModes d) n n₁
        (n - n₁) ω‖ ^ 2 ∂P by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n hn ↦ (hS_prop n hn).2.2]; ring

/-! ### 3. Lemma 3.2 Shell Expectation Bounds (`\eqref{eqn:EZj}` and `\eqref{eqn:Er'j}`) -/

/-- Lemma 3.2 (`\label{lem:Gaussian expectations}`, upper bound in `\eqref{eqn:EZj}`):
for $d \ge 2$ and $j \ge 1$,
$\mathbb{E}_{u \sim \mu_t}[\mathrm{e}^{\lambda t j}\|P_j B(u)\|_{\dot{H}^s}^2] \lesssim
|A_j| \mathrm{e}^{(\lambda - 1) t j} j^{s - 2\alpha - \beta_d}$. -/
theorem integral_exp_mul_norm_projShell_nseB_sq_le {d : ℕ} (hd : 2 ≤ d) (α : ℝ) {σ s : ℝ}
    (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ) {j : ℕ}, 1 ≤ j →
      ∫ u : Hdot d σ, Real.exp (lam * t * (j : ℝ)) *
          ‖projShell j (nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u))‖ ^ 2
          ∂(heatGaussianMeasureHdot d α σ t ht) ≤
        C * (freqShell d j).card * Real.exp ((lam - 1) * t * (j : ℝ)) *
          (j : ℝ) ^ (s - 2 * α - (betaDim d : ℝ)) := by
  obtain ⟨C1, _, hC1⟩ := heatModeWeight_sq_mul_integral_quadModePair_le hd α ht
  set K : ℝ := ∑' k : Fin d → ℤ,
    (1 + (freqSq k : ℝ) / 4) ^ 2 * Real.exp (-(t / 4) * (freqSq k : ℝ))
  have hK_nn : 0 ≤ K := tsum_nonneg fun _ ↦ by positivity
  refine ⟨C1 * K / 2 + 1, by positivity, fun lam {j} hj ↦ ?_⟩
  have hjpos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  rw [(memLp_and_integral_projShell_nseB_sq hd α hs hsσ ht lam hj).2.2]
  let A : ℝ := C1 * Real.exp (-t * (j : ℝ)) * (j : ℝ) ^ (-2 * α - (betaDim d : ℝ))
  have hterm (n : Fin d → ℤ) (hn : n ∈ freqShell d j) : ∑' n₁ : Fin d → ℤ, (heatModeWeight α t n₁
      (n - n₁)) ^ 2 * ∫ ω, ‖quadModePair (canonVecGaussianModes d) n n₁ (n - n₁) ω‖ ^ 2
      ∂(vecHermitianGaussianMeasure d) ≤ A * K := by
    obtain ⟨hs_hd, htsum_hd⟩ := summable_halfDiff_rpow_mul_exp n 2 ht
    have hts := (summable_heatModeWeight_sq_mul_integral hd α ht
      (one_le_freqSq_iff.mp ((mem_freqShell_iff.mp hn) ▸ hj))).tsum_le_tsum
      (fun n₁ ↦ (hC1 hj n hn n₁).trans_eq (by dsimp only [A]; ring)) (hs_hd.mul_left A)
    exact (hts.trans_eq tsum_mul_left).trans (mul_le_mul_of_nonneg_left htsum_hd (by positivity))
  have hsum := ((Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  rw [show (Real.exp (lam * t * (j : ℝ)) * (j : ℝ) ^ s / 2) * (((freqShell d j).card : ℝ) *
      (A * K)) = (C1 * K / 2) * (freqShell d j).card * (Real.exp (lam * t * (j : ℝ)) *
      Real.exp (-t * (j : ℝ))) * ((j : ℝ) ^ s * (j : ℝ) ^ (-2 * α - (betaDim d : ℝ))) by
      dsimp only [A]; ring, ← Real.exp_add, ← Real.rpow_add hjpos,
    show lam * t * (j : ℝ) + -t * (j : ℝ) = (lam - 1) * t * (j : ℝ) by ring,
    show s + (-2 * α - (betaDim d : ℝ)) = s - 2 * α - (betaDim d : ℝ) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith) (Nat.cast_nonneg _)) (Real.exp_pos _).le) (by positivity)

private lemma memLp_exp_half_mul_norm_projShell_embed {d : ℕ} (hd : 2 ≤ d) (α : ℝ)
    {σ s : ℝ} (hsσ_le : s ≤ σ) {t : ℝ} (ht : 0 < t) (lam : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    let F : Hdot d σ → ℝ := fun u ↦
      Real.exp ((lam / 2) * t * (j : ℝ)) * ‖projShell j (Hdot.embed hsσ_le u)‖
    MemLp F 2 (heatGaussianMeasureHdot d α σ t ht) ∧
    ∫ u : Hdot d σ, F u ^ 2 ∂(heatGaussianMeasureHdot d α σ t ht) =
      ((d : ℝ) - 1) * (freqShell d j).card * Real.exp ((lam - 2) * t * (j : ℝ)) *
        (j : ℝ) ^ (s - α) := by
  intro F; let F₀ : Hdot d s → ℝ := fun v ↦ Real.exp (lam * t * (j : ℝ)) * ‖projShell j v‖ ^ 2
  have hF₀_cont : Continuous F₀ := continuous_const.mul (((projShell j).continuous.norm).pow 2)
  have hjpos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  let c : ℝ :=
    Real.exp (lam * t * (j : ℝ)) * (j : ℝ) ^ s * Real.exp (-2 * t * (j : ℝ)) * (j : ℝ) ^ (-α)
  have hae : (fun ω ↦ F₀ (heatGaussianSample d α s t ht ω)) =ᵐ[vecHermitianGaussianMeasure d]
      fun ω ↦ ∑ n ∈ freqShell d j, c * ‖projGaussianMode (canonVecGaussianModes d) n ω‖ ^ 2 := by
    filter_upwards [heatGaussianConvergent_ae α s ht] with ω hω
    dsimp only [F₀]; rw [norm_projShell_sq_eq_sum hj, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hfs : freqSq n = j := mem_freqShell_iff.mp hn
    rw [fourierCoeff_heatGaussianSample_of_mem ht hω n]
    simp only [one_le_freqSq_iff.mp (hfs ▸ hj), ↓reduceIte, hfs, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg hjpos.le _),
      mul_pow, ← Real.exp_nat_mul (-t * (j : ℝ)) 2, ← Real.rpow_natCast ((j : ℝ) ^ (-α / 2)) 2,
      ← Real.rpow_mul hjpos.le, show (-α / 2 * (2 : ℕ) : ℝ) = -α by push_cast; ring,
      show ((2 : ℕ) : ℝ) * (-t * (j : ℝ)) = -2 * t * (j : ℝ) by push_cast; ring]
    dsimp only [c]; ring
  have hF₀_int : Integrable F₀ (heatGaussianMeasureHdot d α s t ht) := by
    rw [heatGaussianMeasureHdot_def, integrable_map_measure hF₀_cont.aestronglyMeasurable
      (measurable_heatGaussianSample d α s t ht).aemeasurable]
    exact (integrable_finsetSum _ fun n _ ↦ (integrable_norm_sq_projGaussianMode
      (P := vecHermitianGaussianMeasure d) n).const_mul c).congr hae.symm
  have hF_sq : (fun u : Hdot d σ ↦ F u ^ 2) = fun u ↦ F₀ (Hdot.embed hsσ_le u) := by
    funext u; dsimp only [F, F₀]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hF_sq_int : Integrable (fun u : Hdot d σ ↦ F u ^ 2) (heatGaussianMeasureHdot d α σ t ht) :=
    hF_sq ▸ (integrable_map_measure hF₀_cont.aestronglyMeasurable
      (Hdot.embed hsσ_le).continuous.measurable.aemeasurable).mp
      (by rwa [map_embed_heatGaussianMeasureHdot hsσ_le ht])
  exact ⟨(memLp_two_iff_integrable_sq (continuous_const.mul
    ((projShell j).continuous.comp (Hdot.embed hsσ_le).continuous).norm).aestronglyMeasurable).mpr
    hF_sq_int, by
    rw [hF_sq, ← integral_map (Hdot.embed hsσ_le).continuous.measurable.aemeasurable
        hF₀_cont.aestronglyMeasurable, map_embed_heatGaussianMeasureHdot hsσ_le ht]
    exact integral_exp_mul_norm_projShell_sq_heatGaussianMeasure (by omega : 1 ≤ d) α s lam t ht
      hj⟩

/-- Lemma 3.2 (`\label{lem:Gaussian expectations}`, `\eqref{eqn:Er'j}`):
for $d \ge 2$ and $j \ge 1$,
$\mathbb{E}_{u \sim \mu_t}[|\mathrm{e}^{\lambda t j}\langle P_j u, B(u)\rangle_{\dot{H}^s}|]
\lesssim |A_j| \mathrm{e}^{(\lambda - 3/2) t j} j^{s - 3\alpha / 2}$. -/
theorem integral_abs_inner_projShell_nseB_le {d : ℕ} (hd : 2 ≤ d) (α : ℝ) {σ s : ℝ}
    (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ) {j : ℕ}, 1 ≤ j →
      Integrable (fun u : Hdot d σ ↦
        |Real.exp (lam * t * (j : ℝ)) *
          ⟪projShell j (Hdot.embed (by linarith : s ≤ σ) u),
            nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u)⟫_ℝ|)
        (heatGaussianMeasureHdot d α σ t ht) ∧
      ∫ u : Hdot d σ, |Real.exp (lam * t * (j : ℝ)) *
          ⟪projShell j (Hdot.embed (by linarith : s ≤ σ) u),
            nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u)⟫_ℝ|
          ∂(heatGaussianMeasureHdot d α σ t ht) ≤
        C * (freqShell d j).card * Real.exp ((lam - 3 / 2 : ℝ) * t * (j : ℝ)) *
          (j : ℝ) ^ (s - 3 / 2 * α) := by
  obtain ⟨CB, hCB, hBbd⟩ := integral_exp_mul_norm_projShell_nseB_sq_le hd α hs hsσ ht
  refine ⟨Real.sqrt (((d : ℝ) - 1) * CB) + 1, by positivity, fun lam {j} hj ↦ ?_⟩
  let μ := heatGaussianMeasureHdot d α σ t ht
  let e0 : Hdot d σ →L[ℝ] Hdot d s := Hdot.embed (by linarith : s ≤ σ)
  let e1 : Hdot d σ →L[ℝ] Hdot d (s + 1) := Hdot.embed hsσ
  let F : Hdot d σ → ℝ := fun u ↦ Real.exp ((lam / 2) * t * (j : ℝ)) * ‖projShell j (e0 u)‖
  let G : Hdot d σ → ℝ := fun u ↦
    Real.exp ((lam / 2) * t * (j : ℝ)) * ‖projShell j (nseB hs (e0 u) (e1 u))‖
  let H : Hdot d σ → ℝ := fun u ↦
    |Real.exp (lam * t * (j : ℝ)) * ⟪projShell j (e0 u), nseB hs (e0 u) (e1 u)⟫_ℝ|
  obtain ⟨hF_mem, hF_int⟩ :=
    memLp_exp_half_mul_norm_projShell_embed hd α (by linarith : s ≤ σ) ht lam hj
  have hG_sq : (fun u : Hdot d σ ↦ G u ^ 2) = fun u ↦
      Real.exp (lam * t * (j : ℝ)) * ‖projShell j (nseB hs (e0 u) (e1 u))‖ ^ 2 := by
    funext u; dsimp only [G]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hG_mem : MemLp G 2 μ := (memLp_two_iff_integrable_sq (continuous_const.mul ((projShell
    j).continuous.comp (continuous_nseB_on_sigma hs hsσ)).norm).aestronglyMeasurable).mpr
    (hG_sq ▸ (memLp_and_integral_projShell_nseB_sq hd α hs hsσ ht lam hj).2.1)
  have hpt (u : Hdot d σ) : H u ≤ F u * G u := by
    dsimp only [H, F, G]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    nth_rw 1 [← projShell_projShell_self (j := j), inner_projShell_left]
    refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
  have hFG_int : Integrable (fun u ↦ F u * G u) μ := hF_mem.integrable_mul hG_mem
  have hH_int : Integrable H μ := hFG_int.mono' (continuous_abs.comp (continuous_const.mul
    (((projShell j).continuous.comp e0.continuous).inner (continuous_nseB_on_sigma hs
      hsσ)))).aestronglyMeasurable (Eventually.of_forall fun u ↦ by
    rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt u)
  refine ⟨hH_int, (integral_mono hH_int hFG_int hpt).trans ?_⟩
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hF_mem hG_mem
  dsimp only [F] at hF_int; rw [hF_int] at hcs
  have hj_rpow : (j : ℝ) ^ (s - α) * (j : ℝ) ^ (s - 2 * α - (betaDim d : ℝ)) ≤
      ((j : ℝ) ^ (s - 3 / 2 * α)) ^ 2 := by
    have hjpos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
    rw [← Real.rpow_add hjpos, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hjpos.le]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hj)
      (by linarith [Nat.cast_nonneg (α := ℝ) (betaDim d)])
  have hexp : Real.exp ((lam - 2) * t * (j : ℝ)) * Real.exp ((lam - 1) * t * (j : ℝ)) =
      Real.exp ((lam - 3 / 2 : ℝ) * t * (j : ℝ)) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ d))
  have hC_sq : ((d : ℝ) - 1) * CB ≤ (Real.sqrt (((d : ℝ) - 1) * CB) + 1) ^ 2 := by
    nlinarith [Real.sq_sqrt (mul_nonneg hd1 hCB.le), Real.sqrt_nonneg (((d : ℝ) - 1) * CB)]
  have h1 : (∫ u, F u * G u ∂μ) ^ 2 ≤ (((d : ℝ) - 1) * CB) * ((freqShell d j).card : ℝ) ^ 2 *
      (Real.exp ((lam - 2) * t * (j : ℝ)) * Real.exp ((lam - 1) * t * (j : ℝ))) *
      ((j : ℝ) ^ (s - α) * (j : ℝ) ^ (s - 2 * α - (betaDim d : ℝ))) :=
    hcs.trans ((mul_le_mul_of_nonneg_left (hG_sq ▸ hBbd lam hj) (by positivity)).trans_eq (by ring))
  have hsq_final : (∫ u, F u * G u ∂μ) ^ 2 ≤ ((Real.sqrt (((d : ℝ) - 1) * CB) + 1) *
      (freqShell d j).card * Real.exp ((lam - 3 / 2 : ℝ) * t * (j : ℝ)) *
      (j : ℝ) ^ (s - 3 / 2 * α)) ^ 2 := h1.trans (by
    rw [hexp]; exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      hC_sq (sq_nonneg _)) (sq_nonneg _)) hj_rpow (by positivity) (by positivity)).trans_eq (by
      ring))
  exact (sq_le_sq₀ (integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (norm_nonneg _)) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))) (by positivity)).mp
    hsq_final

private lemma norm_sq_modeProjVec_freqCVec_sub_eq {d : ℕ} {n n₁ : Fin d → ℤ} (hn₁ : n₁ ≠ 0) :
    ‖modeProjVec n₁ (freqCVec n)‖ ^ 2 =
      4 * (‖halfDiffVec n n₁‖ ^ 2 -
        ⟪halfDiffVec n n₁, toRealVec n₁⟫_ℝ ^ 2 / ‖toRealVec n₁‖ ^ 2) := by
  let w : CVec d := freqCVec (n - 2 • n₁)
  have hfreq : freqCVec n = w + (2 : ℂ) • freqCVec n₁ := by
    ext i; simp only [w, freqCVec_apply, PiLp.add_apply, Pi.sub_apply, two_smul, Pi.add_apply,
      Int.cast_sub, Int.cast_add]; ring
  rw [show modeProjVec n₁ (freqCVec n) = modeProjVec n₁ w by
    rw [hfreq, modeProjVec_add, modeProjVec_smul, modeProjVec_freqCVec_self, smul_zero, add_zero]]
  have hC : ((‖modeProjVec n₁ w‖ ^ 2 : ℝ) : ℂ) =
      ⟪w, w⟫_ℂ - (cvecDot w (freqCVec n₁) / (freqSq n₁ : ℂ)) * ⟪w, freqCVec n₁⟫_ℂ := by
    rw [show ((‖modeProjVec n₁ w‖ ^ 2 : ℝ) : ℂ) = ⟪modeProjVec n₁ w, modeProjVec n₁ w⟫_ℂ by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast, inner_modeProjVec_left, modeProjVec_idem]
    nth_rw 1 [modeProjVec_def]; simp only [hn₁, ↓reduceIte, inner_sub_right, inner_smul_right]
  have hww : ⟪w, w⟫_ℂ = ((4 * ‖halfDiffVec n n₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast; exact congrArg Complex.ofReal
      ((norm_freqCVec_sq _).trans (four_mul_norm_halfDiffVec_sq n n₁).symm)
  have hdot : cvecDot w (freqCVec n₁) = ((2 * ⟪halfDiffVec n n₁, toRealVec n₁⟫_ℝ : ℝ) : ℂ) := by
    rw [cvecDot_def, PiLp.inner_apply, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [w, freqCVec_apply, halfDiffVec_apply, toRealVec_apply, RCLike.inner_apply,
      conj_trivial, two_smul, Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add]; push_cast
    ring
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re, hww, show ⟪w, freqCVec n₁⟫_ℂ = cvecDot w (freqCVec n₁) by
      rw [inner_eq_cvecDot_conj, cvecConj_freqCVec], hdot,
    show (freqSq n₁ : ℂ) = ((‖toRealVec n₁‖ ^ 2 : ℝ) : ℂ) by
      rw [← Complex.ofReal_natCast, norm_toRealVec_sq],
    ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re] at hre
  rw [hre]; ring

private lemma lower_quadModePair_of_good_angle {d : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 < C)
    {j : ℕ} (hj_ge : 10000 * C ^ 2 ≤ (j : ℝ)) {n : Fin d → ℤ} (hn : n ∈ freqShell d j)
    {n₁ n₂ : Fin d → ℤ} (hsum : n₁ + n₂ = n) (hm1 : 1 ≤ ‖halfDiffVec n n₁‖)
    (hmC : ‖halfDiffVec n n₁‖ ≤ C)
    (hlo : (1 / 4 : ℝ) * ‖toRealVec n‖ ^ 2 * ‖halfDiffVec n n₁‖ ^ 2 ≤
      ⟪toRealVec n, halfDiffVec n n₁⟫_ℝ ^ 2)
    (hhi : ⟪toRealVec n, halfDiffVec n n₁⟫_ℝ ^ 2 ≤
      (3 / 4 : ℝ) * ‖toRealVec n‖ ^ 2 * ‖halfDiffVec n n₁‖ ^ 2) :
    n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ n₁ ≠ n₂ ∧
      (1 / 16 : ℝ) * (j : ℝ) ≤ (freqSq n₁ : ℝ) ∧ (freqSq n₁ : ℝ) ≤ (j : ℝ) ∧
      (1 / 16 : ℝ) * (j : ℝ) ≤ (freqSq n₂ : ℝ) ∧ (freqSq n₂ : ℝ) ≤ (j : ℝ) ∧
      (1 / 4 : ℝ) * (j : ℝ) ^ (-(betaDim d : ℝ)) ≤
        ∫ ω, ‖quadModePair (canonVecGaussianModes d) n n₁ (n - n₁) ω‖ ^ 2
          ∂(vecHermitianGaussianMeasure d) := by
  have hn₂_eq : n₂ = n - n₁ := eq_sub_of_add_eq' hsum; subst hn₂_eq
  have hfsn : freqSq n = j := mem_freqShell_iff.mp hn
  have hjpos : 0 < (j : ℝ) := lt_of_lt_of_le (by positivity) hj_ge
  have hn0 : n ≠ 0 := one_le_freqSq_iff.mp (hfsn ▸ (Nat.cast_pos (α := ℝ)).mp hjpos)
  have hn_sq : ‖toRealVec n‖ ^ 2 = (j : ℝ) := by rw [norm_toRealVec_sq, hfsn]
  have hm_le : ‖halfDiffVec n n₁‖ ≤ (1 / 100 : ℝ) * ‖toRealVec n‖ := by
    have : 100 * C ≤ ‖toRealVec n‖ := by
      nlinarith only [hj_ge, hn_sq, norm_nonneg (toRealVec n), hC]
    linarith only [hmC, this]
  obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := norm_toRealVec_pair_bounds n n₁
  have hsq_a (a : Fin d → ℤ)
      (ha1 : (1 / 2 : ℝ) * ‖toRealVec n‖ - ‖halfDiffVec n n₁‖ ≤ ‖toRealVec a‖)
      (ha2 : ‖toRealVec a‖ ≤ (1 / 2 : ℝ) * ‖toRealVec n‖ + ‖halfDiffVec n n₁‖) :
      (0.49 : ℝ) * ‖toRealVec n‖ ≤ ‖toRealVec a‖ ∧ ‖toRealVec a‖ ≤ (0.51 : ℝ) * ‖toRealVec n‖ ∧
        (1 / 16 : ℝ) * (j : ℝ) ≤ (freqSq a : ℝ) ∧ (freqSq a : ℝ) ≤ (j : ℝ) := by
    have hlo_a : (0.49 : ℝ) * ‖toRealVec n‖ ≤ ‖toRealVec a‖ := by linarith only [ha1, hm_le]
    have hhi_a : ‖toRealVec a‖ ≤ (0.51 : ℝ) * ‖toRealVec n‖ := by linarith only [ha2, hm_le]
    refine ⟨hlo_a, hhi_a, ?_, ?_⟩ <;> rw [← hn_sq, ← norm_toRealVec_sq a] <;>
      nlinarith only [hlo_a, hhi_a, norm_nonneg (toRealVec n), norm_nonneg (toRealVec a)]
  obtain ⟨hn1_lo, hn1_hi, hf1_lo, hf1_hi⟩ := hsq_a n₁ h1a h1b
  obtain ⟨-, hn2_hi, hf2_lo, hf2_hi⟩ := hsq_a (n - n₁) h2a h2b
  have hn₁ : n₁ ≠ 0 :=
    one_le_freqSq_iff.mp ((Nat.cast_pos (α := ℝ)).mp (by nlinarith only [hf1_lo, hjpos]))
  have hn₂ : n - n₁ ≠ 0 :=
    one_le_freqSq_iff.mp ((Nat.cast_pos (α := ℝ)).mp (by nlinarith only [hf2_lo, hjpos]))
  have hne : n₁ ≠ n - n₁ := fun heq ↦ by
    have hm0 : halfDiffVec n n₁ = 0 := by
      ext i; simp only [halfDiffVec_apply, PiLp.zero_apply, ← heq, sub_self, zero_div]
    rw [hm0, norm_zero] at hm1; linarith only [hm1]
  refine ⟨hn₁, hn₂, hne, hf1_lo, hf1_hi, hf2_lo, hf2_hi, ?_⟩
  by_cases hd2 : d = 2
  · subst hd2; rw [betaDim_two, Nat.cast_one, Real.rpow_neg_one,
      integral_norm_sq_quadModePair_twoD hn0 hn₁ hn₂ (add_sub_cancel n₁ n) hne]
    have hdot_eq : dot2 n (halfDiffVec n n₁) = ⟪toRealVec n, halfDiffVec n n₁⟫_ℝ := by
      rw [dot2_def, PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, mul_comm]
    have hid := det2_sq_add_dot2_sq n (halfDiffVec n n₁); rw [hfsn, ← hn_sq] at hid
    have hm_sq : 1 ≤ ‖halfDiffVec n n₁‖ ^ 2 := by nlinarith only [hm1]
    have hnum : (1 / 4 : ℝ) * (j : ℝ) ^ 2 ≤
        4 * det2 n (halfDiffVec n n₁) ^ 2 * dot2 n (halfDiffVec n n₁) ^ 2 := by
      have hdot_ge : (1 / 4 : ℝ) * (j : ℝ) ≤ dot2 n (halfDiffVec n n₁) ^ 2 := by
        rw [hdot_eq, ← hn_sq]; nlinarith only [hlo, hm_sq, hn_sq, hjpos]
      have hdet_ge : (1 / 4 : ℝ) * (j : ℝ) ≤ det2 n (halfDiffVec n n₁) ^ 2 := by
        rw [hdot_eq] at hid; nlinarith only [hid, hhi, hm_sq, hn_sq, hjpos]
      nlinarith only [hdet_ge, hdot_ge, hjpos]
    have hden_pos : (0 : ℝ) < (freqSq n : ℝ) * (freqSq n₁ : ℝ) * (freqSq (n - n₁) : ℝ) := by
      rw [hfsn]; exact mul_pos (mul_pos hjpos (by nlinarith only [hf1_lo, hjpos]))
        (by nlinarith only [hf2_lo, hjpos])
    have hden : (freqSq n : ℝ) * (freqSq n₁ : ℝ) * (freqSq (n - n₁) : ℝ) ≤ (j : ℝ) ^ 3 := by
      rw [hfsn]; exact (mul_le_mul (mul_le_mul_of_nonneg_left hf1_hi hjpos.le) hf2_hi
        (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
    refine ((div_le_div_of_nonneg_left (by positivity) hden_pos hden).trans
      (div_le_div_of_nonneg_right hnum hden_pos.le)).trans' (le_of_eq (by field_simp [hjpos.ne']))
  · rw [betaDim_of_ne_two hd2, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one,
      integral_norm_sq_quadModePair hn0 (add_sub_cancel n₁ n) hne]
    have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
    have htr_ge (a : Fin d → ℤ) (ha : a ≠ 0) (hsgn :
        ⟪toRealVec n, toRealVec a⟫_ℝ = (1 / 2 : ℝ) * ‖toRealVec n‖ ^ 2 -
          ⟪toRealVec n, halfDiffVec n n₁⟫_ℝ ∨
        ⟪toRealVec n, toRealVec a⟫_ℝ = (1 / 2 : ℝ) * ‖toRealVec n‖ ^ 2 +
          ⟪toRealVec n, halfDiffVec n n₁⟫_ℝ) (ha_hi : ‖toRealVec a‖ ≤ (0.51 : ℝ) * ‖toRealVec n‖) :
        (3 / 2 : ℝ) ≤ traceProjPair n a := by
      rw [traceProjPair_def]; split_ifs with h0
      · exact absurd h0 (not_or.mpr ⟨hn0, ha⟩)
      have hcs : |⟪toRealVec n, halfDiffVec n n₁⟫_ℝ| ≤ (0.01 : ℝ) * ‖toRealVec n‖ ^ 2 :=
        (abs_real_inner_le_norm _ _).trans (by nlinarith only [hm_le, norm_nonneg (toRealVec n)])
      have hinner_lo : (0.49 : ℝ) * ‖toRealVec n‖ ^ 2 ≤ ⟪toRealVec n, toRealVec a⟫_ℝ := by
        rcases hsgn with h | h <;> linarith only [h, (abs_le.mp hcs).1, (abs_le.mp hcs).2]
      rw [show ∑ i : Fin d, (n i : ℝ) * (a i : ℝ) = ⟪toRealVec n, toRealVec a⟫_ℝ by
          rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm],
        ← norm_toRealVec_sq n, ← norm_toRealVec_sq a]
      have hap : 0 < ‖toRealVec a‖ ^ 2 := by
        rw [norm_toRealVec_sq]; exact_mod_cast freqSq_pos_iff.mpr ha
      have hfrac : (1 / 2 : ℝ) ≤ ⟪toRealVec n, toRealVec a⟫_ℝ ^ 2 /
          (‖toRealVec n‖ ^ 2 * ‖toRealVec a‖ ^ 2) := by
        rw [le_div_iff₀ (mul_pos (hn_sq ▸ hjpos) hap)]
        nlinarith only [hn_sq ▸ hjpos, show (0.49 : ℝ) ^ 2 * ‖toRealVec n‖ ^ 4 ≤
            ⟪toRealVec n, toRealVec a⟫_ℝ ^ 2 by nlinarith only [hinner_lo, hn_sq ▸ hjpos],
          show ‖toRealVec a‖ ^ 2 ≤ (0.51 : ℝ) ^ 2 * ‖toRealVec n‖ ^ 2 by
            nlinarith only [ha_hi, norm_nonneg (toRealVec a), hn_sq ▸ hjpos]]
      linarith only [hd3, hfrac]
    have htr2 := htr_ge (n - n₁) hn₂ (Or.inr (by rw [toRealVec_sub_eq_add_halfDiff n n₁,
      inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq])) hn2_hi
    have htr1 := htr_ge n₁ hn₁ (Or.inl (by rw [toRealVec_eq_sub_halfDiff n n₁,
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq])) hn1_hi
    have hre_ge : -(‖modeProjVec n₁ (freqCVec n)‖ * ‖modeProjVec (n - n₁) (freqCVec n)‖) ≤
        (⟪modeProjVec n (modeProjVec n₁ (freqCVec n)),
          modeProjVec n (modeProjVec (n - n₁) (freqCVec n))⟫_ℂ).re :=
      (abs_le.mp ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul
        (norm_modeProjVec_le n _) (norm_modeProjVec_le n _) (norm_nonneg _) (norm_nonneg _))))).1
    have hsin_m : (1 / 2 : ℝ) ≤ ‖modeProjVec n₁ (freqCVec n)‖ ^ 2 := by
      rw [norm_sq_modeProjVec_freqCVec_sub_eq hn₁]
      have hu_abs : |⟪halfDiffVec n n₁, toRealVec n⟫_ℝ| ≤
          0.87 * ‖toRealVec n‖ * ‖halfDiffVec n n₁‖ :=
        (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by
          rw [sq_abs, real_inner_comm]
          nlinarith only [hhi, sq_nonneg (‖toRealVec n‖ * ‖halfDiffVec n n₁‖)])
      have h1_abs : |⟪halfDiffVec n n₁, toRealVec n₁⟫_ℝ| ≤
          0.445 * ‖toRealVec n‖ * ‖halfDiffVec n n₁‖ := by
        have htri := abs_sub ((1 / 2 : ℝ) * ⟪halfDiffVec n n₁, toRealVec n⟫_ℝ)
          (‖halfDiffVec n n₁‖ ^ 2)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_nonneg (sq_nonneg ‖halfDiffVec n n₁‖),
          ← show ⟪halfDiffVec n n₁, toRealVec n₁⟫_ℝ = (1 / 2 : ℝ) *
            ⟪halfDiffVec n n₁, toRealVec n⟫_ℝ - ‖halfDiffVec n n₁‖ ^ 2 by
            rw [toRealVec_eq_sub_halfDiff n n₁, inner_sub_right, inner_smul_right,
              real_inner_self_eq_norm_sq]] at htri
        nlinarith only [htri, hu_abs, hm_le, norm_nonneg (halfDiffVec n n₁)]
      have hratio : ⟪halfDiffVec n n₁, toRealVec n₁⟫_ℝ ^ 2 / ‖toRealVec n₁‖ ^ 2 ≤
          (7 / 8 : ℝ) * ‖halfDiffVec n n₁‖ ^ 2 := by
        rw [div_le_iff₀ (by rw [norm_toRealVec_sq]; exact_mod_cast freqSq_pos_iff.mpr hn₁),
          ← sq_abs (⟪halfDiffVec n n₁, toRealVec n₁⟫_ℝ)]
        nlinarith only [pow_le_pow_left₀ (abs_nonneg _) h1_abs 2, sq_nonneg ‖halfDiffVec n n₁‖,
          show (0.49 : ℝ) ^ 2 * ‖toRealVec n‖ ^ 2 ≤ ‖toRealVec n₁‖ ^ 2 by
            nlinarith only [hn1_lo, norm_nonneg (toRealVec n), norm_nonneg (toRealVec n₁)]]
      nlinarith only [hratio, hm1]
    nlinarith only [mul_le_mul_of_nonneg_left htr2 (sq_nonneg ‖modeProjVec n₁ (freqCVec n)‖),
      mul_le_mul_of_nonneg_left htr1 (sq_nonneg ‖modeProjVec (n - n₁) (freqCVec n)‖), hre_ge,
      hsin_m, sq_nonneg (‖modeProjVec n₁ (freqCVec n)‖ - ‖modeProjVec (n - n₁) (freqCVec n)‖)]

/-- Lemma 3.2 (`\label{lem:Gaussian expectations}`, lower bound in `\eqref{eqn:EZj}`):
there exists $j_0 = j_0(d) \ge 1$ such that for all $d \ge 2$ and $j \ge j_0$,
$|A_j| \mathrm{e}^{(\lambda - 1) t j} j^{s - 2\alpha - \beta_d} \lesssim
\mathbb{E}_{u \sim \mu_t}[\mathrm{e}^{\lambda t j} \|P_j B(u)\|_{\dot{H}^s}^2]$. -/
theorem exists_le_integral_exp_mul_norm_projShell_nseB_sq {d : ℕ} (hd : 2 ≤ d) :
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧ ∀ (α : ℝ) {σ s : ℝ} (hs : (d : ℝ) / 2 < s) (hsσ : s + 1 ≤ σ)
      {t : ℝ} (ht : 0 < t), ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ) {j : ℕ}, j₀ ≤ j →
        c * (freqShell d j).card * Real.exp ((lam - 1) * t * (j : ℝ)) *
            (j : ℝ) ^ (s - 2 * α - (betaDim d : ℝ)) ≤
          ∫ u : Hdot d σ, Real.exp (lam * t * (j : ℝ)) *
              ‖projShell j (nseB hs (Hdot.embed (by linarith : s ≤ σ) u) (Hdot.embed hsσ u))‖ ^ 2
              ∂(heatGaussianMeasureHdot d α σ t ht) := by
  obtain ⟨C, hC, hgood⟩ := exists_shifted_lattice_good_angle hd
  refine ⟨⌈10000 * C ^ 2⌉₊ + 1, by omega, fun α {σ s} hs hsσ {t} ht ↦
    ⟨(1 / 8 : ℝ) * Real.exp (-4 * t * C ^ 2) * (16 : ℝ) ^ (-2 * |α|),
      by positivity, fun lam {j} hj ↦ ?_⟩⟩
  have hj1 : 1 ≤ j := le_trans (by omega) hj
  have hjpos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj1
  have hj_ge : 10000 * C ^ 2 ≤ (j : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hj)
  rw [(memLp_and_integral_projShell_nseB_sq hd α hs hsσ ht lam hj1).2.2]
  let c0 : ℝ := Real.exp (-4 * t * C ^ 2) * (16 : ℝ) ^ (-2 * |α|) * (1 / 4 : ℝ)
  have hterm (n : Fin d → ℤ) (hn : n ∈ freqShell d j) : c0 * Real.exp (-t * (j : ℝ)) *
      (j : ℝ) ^ (-2 * α - (betaDim d : ℝ)) ≤ ∑' k : Fin d → ℤ, (heatModeWeight α t k (n - k)) ^ 2 *
      ∫ ω, ‖quadModePair (canonVecGaussianModes d) n k (n - k) ω‖ ^ 2
        ∂(vecHermitianGaussianMeasure d) := by
    have hn0 : n ≠ 0 := one_le_freqSq_iff.mp ((mem_freqShell_iff.mp hn) ▸ hj1)
    obtain ⟨n₁, n₂, hsum, hm1, hmC, hlo, hhi⟩ := hgood n hn0
    have hn₂_eq : n₂ = n - n₁ := eq_sub_of_add_eq' hsum
    rw [show (WithLp.toLp 2 fun i ↦ ((n₂ i : ℝ) - (n₁ i : ℝ)) / 2) = halfDiffVec n n₁ by
      ext i; simp [halfDiffVec_apply, hn₂_eq]] at hm1 hmC hlo hhi
    rw [show (WithLp.toLp 2 fun i ↦ (n i : ℝ)) = toRealVec n from rfl] at hlo hhi
    obtain ⟨hn₁, hn₂, -, hf1_lo, hf1_hi, hf2_lo, hf2_hi, hpair_ge⟩ :=
      lower_quadModePair_of_good_angle hd hC hj_ge hn hsum hm1 hmC hlo hhi
    rw [hn₂_eq] at hn₂ hf2_lo hf2_hi
    have hw_lo : Real.exp (-t * (j : ℝ)) * Real.exp (-4 * t * C ^ 2) *
          ((16 : ℝ) ^ (-2 * |α|) * (j : ℝ) ^ (-2 * α)) ≤ (heatModeWeight α t n₁ (n - n₁)) ^ 2 := by
      rw [heatModeWeight_sq_eq α t hn hn₁ hn₂]
      refine mul_le_mul (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by
        nlinarith only [ht, pow_le_pow_left₀ (norm_nonneg _) hmC 2])) ((mul_le_mul
        (rpow_neg_shell_bounds hjpos hf1_lo hf1_hi α).1 (rpow_neg_shell_bounds hjpos hf2_lo
        hf2_hi α).1 (by positivity) (by positivity)).trans' (le_of_eq (by
        rw [mul_mul_mul_comm, ← Real.rpow_add (by norm_num), ← Real.rpow_add hjpos]
        congr 2 <;> ring))) (by positivity) (by positivity)
    exact ((mul_le_mul hw_lo hpair_ge (by positivity) (by positivity)).trans' (le_of_eq (by
      rw [show (j : ℝ) ^ (-2 * α - (betaDim d : ℝ)) = (j : ℝ) ^ (-2 * α) *
        (j : ℝ) ^ (-(betaDim d : ℝ)) by rw [← Real.rpow_add hjpos]; ring_nf]
      dsimp only [c0]; ring))).trans ((summable_heatModeWeight_sq_mul_integral hd α ht
      hn0).le_tsum n₁ fun _ _ ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hsum := ((Finset.sum_const _).trans (nsmul_eq_mul _ _)).symm.trans_le
    (Finset.sum_le_sum hterm)
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans' (le_of_eq ?_)
  rw [show Real.exp ((lam - 1) * t * (j : ℝ)) = Real.exp (lam * t * (j : ℝ)) *
      Real.exp (-t * (j : ℝ)) by rw [← Real.exp_add]; congr 1; ring,
    show (j : ℝ) ^ (s - 2 * α - (betaDim d : ℝ)) = (j : ℝ) ^ s *
      (j : ℝ) ^ (-2 * α - (betaDim d : ℝ)) by rw [← Real.rpow_add hjpos]; congr 1; ring]
  dsimp only [c0]; ring

end Papers.arxiv_2610_23591
