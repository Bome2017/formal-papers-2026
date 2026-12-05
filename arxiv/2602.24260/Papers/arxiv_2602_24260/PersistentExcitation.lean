module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Goodman, Leonardo Colombo, Juan
   Giribet, "Observer-Based Estimation and Hydrostatic Inertia Modeling for Cooperative
   Transport of Variable-Inertia Loads with Quadrotors", arXiv:2602.24260 (v1),
   https://arxiv.org/abs/2602.24260. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.Matrix.MinEigenvalueViscosity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Persistent Excitation and Exponential Input-to-State Stability (Lemma 1)

Formalizes Lemma 1 and its Appendix Grönwall proof from Jacob R. Goodman, Leonardo J. Colombo,
and Juan I. Giribet (`arXiv:2602.24260v1`), together with the Euclidean norm bridge to
`EuclideanSpace ℝ (Fin n)`, the symmetric-matrix spectral specialization, the iterated
$k$-window bound, and the continuous-time global eISS bound for all $t \ge 0$, under standard
Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2602_24260

open Matrix Set Filter intervalIntegral
open MeasureTheory (volume)
open scoped Matrix Topology

/-! ## 1. Euclidean Norm and `EuclideanSpace` Bridge -/

/-- Euclidean vector norm $\|v\| := \sqrt{v^T v}$ on $\mathbb{R}^n$. -/
def euclidNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (v ⬝ᵥ v)

theorem euclidNorm_def {n : ℕ} (v : Fin n → ℝ) :
    euclidNorm v = Real.sqrt (v ⬝ᵥ v) := by
  rw [euclidNorm]

private theorem dotProduct_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

theorem euclidNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ euclidNorm v :=
  Real.sqrt_nonneg (v ⬝ᵥ v)

@[simp]
theorem euclidNorm_sq {n : ℕ} (v : Fin n → ℝ) : (euclidNorm v) ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (dotProduct_self_nonneg v)

/-- Bridge between `euclidNorm v` and the canonical norm on `EuclideanSpace ℝ (Fin n)`. -/
theorem euclidNorm_eq_euclideanSpace_norm {n : ℕ} (v : Fin n → ℝ) :
    euclidNorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ := by
  rw [euclidNorm_def, EuclideanSpace.norm_eq]
  congr 1
  simp [dotProduct, sq]

theorem continuous_dotProduct {n : ℕ} {u v : ℝ → Fin n → ℝ} (hu : Continuous u)
    (hv : Continuous v) : Continuous fun s ↦ u s ⬝ᵥ v s := by
  change Continuous fun s ↦ ∑ i : Fin n, u s i * v s i
  fun_prop

theorem continuous_euclidNorm {n : ℕ} {v : ℝ → Fin n → ℝ} (hv : Continuous v) :
    Continuous fun s ↦ euclidNorm (v s) :=
  Real.continuous_sqrt.comp (continuous_dotProduct hv hv)

theorem dotProduct_le_euclidNorm_mul {n : ℕ} (u v : Fin n → ℝ) :
    u ⬝ᵥ v ≤ euclidNorm u * euclidNorm v := by
  have hcs : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  calc
    u ⬝ᵥ v ≤ |u ⬝ᵥ v| := le_abs_self (u ⬝ᵥ v)
    _ = Real.sqrt ((u ⬝ᵥ v) ^ 2) := (Real.sqrt_sq_eq_abs (u ⬝ᵥ v)).symm
    _ ≤ Real.sqrt ((u ⬝ᵥ u) * (v ⬝ᵥ v)) := Real.sqrt_le_sqrt hcs
    _ = euclidNorm u * euclidNorm v := Real.sqrt_mul (dotProduct_self_nonneg u) (v ⬝ᵥ v)

theorem euclidNorm_add_le {n : ℕ} (u v : Fin n → ℝ) :
    euclidNorm (u + v) ≤ euclidNorm u + euclidNorm v := by
  rw [euclidNorm_def, ← Real.sqrt_sq (add_nonneg (euclidNorm_nonneg u) (euclidNorm_nonneg v))]
  refine Real.sqrt_le_sqrt ?_
  calc
    (u + v) ⬝ᵥ (u + v) = u ⬝ᵥ u + 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := by
      simp only [dotProduct_add, add_dotProduct, dotProduct_comm v u]
      ring
    _ ≤ (euclidNorm u) ^ 2 + 2 * (euclidNorm u * euclidNorm v) + (euclidNorm v) ^ 2 := by
      rw [euclidNorm_sq, euclidNorm_sq]
      linarith [dotProduct_le_euclidNorm_mul u v]
    _ = (euclidNorm u + euclidNorm v) ^ 2 := by ring

@[simp]
theorem euclidNorm_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    euclidNorm (c • v) = |c| * euclidNorm v := by
  have h : (c • v) ⬝ᵥ (c • v) = c ^ 2 * (v ⬝ᵥ v) := by
    simp [smul_dotProduct, dotProduct_smul, smul_eq_mul, sq]
    ring
  rw [euclidNorm_def, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, euclidNorm_def]

@[simp]
theorem euclidNorm_neg {n : ℕ} (v : Fin n → ℝ) : euclidNorm (-v) = euclidNorm v := by
  simpa using euclidNorm_smul (-1 : ℝ) v

/-! ## 2. Appendix Proof of Lemma 1 (Rayleigh Dissipation, Grönwall, and Window Bound) -/

/- Appendix Proof, Step 1 (Rayleigh quotient dissipation, line 760):
$-v^T A v \le -\lambda_{\min}(A) \|v\|^2$. -/
private theorem neg_dotProduct_mulVec_le_neg_minEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    -(v ⬝ᵥ (A *ᵥ v)) ≤ -Matrix.minEigenvalue A * (v ⬝ᵥ v) := by
  linarith [Matrix.minEigenvalue_mul_dotProduct_le A v]

/-- **Appendix Proof, Step 2 (Variation-of-constants inequality on $[t, t+T]$, lines 761–765)**. -/
theorem gronwall_minEigenvalue_window_le {n : ℕ} [NeZero n] {ξ : ℝ → Fin n → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {D : ℝ → Fin n → ℝ}
    (hξ : ∀ τ i, HasDerivAt (fun s ↦ ξ s i) ((-(A τ *ᵥ ξ τ) + D τ) i) τ)
    (hA : Continuous A) (hD : Continuous D) (t : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    euclidNorm (ξ (t + T)) ≤
      Real.exp (-(∫ τ in t..(t + T), Matrix.minEigenvalue (A τ))) * euclidNorm (ξ t) +
      ∫ s in t..(t + T),
        Real.exp (-(∫ τ in s..(t + T), Matrix.minEigenvalue (A τ))) * euclidNorm (D s) := by
  let lam : ℝ → ℝ := fun τ ↦ Matrix.minEigenvalue (A τ)
  have hlam_cont : Continuous lam := Matrix.continuous_minEigenvalue.comp hA
  let E : ℝ → ℝ := fun τ ↦ Real.exp (∫ u in t..τ, lam u)
  have hE_pos : ∀ τ, 0 < E τ := fun _ ↦ Real.exp_pos _
  have hE_t : E t = 1 := by simp [E]
  have hE_deriv : ∀ τ, HasDerivAt E (lam τ * E τ) τ := fun τ ↦ by
    simpa [E, mul_comm] using ((hlam_cont.integral_hasStrictDerivAt t τ).hasDerivAt).exp
  have hE_cont : Continuous E := Differentiable.continuous fun τ ↦ (hE_deriv τ).differentiableAt
  have hDnorm_cont : Continuous fun s ↦ euclidNorm (D s) := continuous_euclidNorm hD
  have hquad_deriv :
      ∀ τ, HasDerivAt (fun s ↦ ξ s ⬝ᵥ ξ s) (2 * (ξ τ ⬝ᵥ (-(A τ *ᵥ ξ τ) + D τ))) τ := fun τ ↦
    (HasDerivAt.fun_sum fun i _ ↦ (hξ τ i).mul (hξ τ i)).congr_deriv (by
      change _ = 2 * ∑ i : Fin n, ξ τ i * (-(A τ *ᵥ ξ τ) + D τ) i
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)
  have hreg : ∀ ε : ℝ, 0 < ε →
      E (t + T) * euclidNorm (ξ (t + T)) - euclidNorm (ξ t) ≤
        (∫ s in t..(t + T), E s * euclidNorm (D s)) +
        ε * (1 + ∫ s in t..(t + T), E s * |lam s|) := by
    intro ε hε
    let f : ℝ → ℝ := fun τ ↦ Real.sqrt (ξ τ ⬝ᵥ ξ τ + ε ^ 2)
    have hf_ge : ∀ τ, ε ≤ f τ := fun τ ↦ by
      rw [← Real.sqrt_sq hε.le]
      exact Real.sqrt_le_sqrt (by linarith [dotProduct_self_nonneg (ξ τ)])
    have hf_pos : ∀ τ, 0 < f τ := fun τ ↦ hε.trans_le (hf_ge τ)
    have hf_deriv : ∀ τ, HasDerivAt f ((ξ τ ⬝ᵥ (-(A τ *ᵥ ξ τ) + D τ)) / f τ) τ := fun τ ↦ by
      have hne : ξ τ ⬝ᵥ ξ τ + ε ^ 2 ≠ 0 := by
        linarith [dotProduct_self_nonneg (ξ τ), sq_pos_of_pos hε]
      exact (((hquad_deriv τ).add_const (ε ^ 2)).sqrt hne).congr_deriv
        (by change (2 * _) / (2 * f τ) = _; ring)
    let g : ℝ → ℝ := fun τ ↦ E τ * f τ
    let g' : ℝ → ℝ := fun τ ↦ lam τ * E τ * f τ + E τ * ((ξ τ ⬝ᵥ (-(A τ *ᵥ ξ τ) + D τ)) / f τ)
    let φ : ℝ → ℝ := fun τ ↦ E τ * euclidNorm (D τ) + ε * (E τ * |lam τ|)
    have hg_deriv : ∀ τ, HasDerivAt g (g' τ) τ := fun τ ↦ (hE_deriv τ).mul (hf_deriv τ)
    have hg_cont : ContinuousOn g (Icc t (t + T)) :=
      (Differentiable.continuous fun τ ↦ (hg_deriv τ).differentiableAt).continuousOn
    have hφ_cont : Continuous φ := by unfold φ; fun_prop
    have hg'_le : ∀ τ, g' τ ≤ φ τ := fun τ ↦ by
      have hft_ne : f τ ≠ 0 := (hf_pos τ).ne'
      have hft_sq : (f τ) ^ 2 = ξ τ ⬝ᵥ ξ τ + ε ^ 2 :=
        Real.sq_sqrt (by linarith [dotProduct_self_nonneg (ξ τ), sq_nonneg ε])
      have hnorm_le_f : euclidNorm (ξ τ) ≤ f τ :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      have hdot_le :
          ξ τ ⬝ᵥ (-(A τ *ᵥ ξ τ) + D τ) ≤ -lam τ * (ξ τ ⬝ᵥ ξ τ) + f τ * euclidNorm (D τ) := by
        rw [dotProduct_add, dotProduct_neg]
        linarith [Matrix.minEigenvalue_mul_dotProduct_le (A τ) (ξ τ),
          dotProduct_le_euclidNorm_mul (ξ τ) (D τ),
          mul_le_mul_of_nonneg_right hnorm_le_f (euclidNorm_nonneg (D τ))]
      have hdiv_le :
          lam τ * f τ + (ξ τ ⬝ᵥ (-(A τ *ᵥ ξ τ) + D τ)) / f τ ≤
            euclidNorm (D τ) + ε * |lam τ| := by
        rw [add_div' _ _ _ hft_ne, div_le_iff₀ (hf_pos τ), mul_assoc, ← sq, hft_sq]
        have h1 := mul_le_mul_of_nonneg_right (le_abs_self (lam τ)) (sq_nonneg ε)
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hf_ge τ) hε.le) (abs_nonneg (lam τ))
        rw [← sq] at h2
        linarith
      calc
        g' τ = E τ * (lam τ * f τ + (ξ τ ⬝ᵥ (-(A τ *ᵥ ξ τ) + D τ)) / f τ) := by
          unfold g'; ring
        _ ≤ E τ * (euclidNorm (D τ) + ε * |lam τ|) :=
          mul_le_mul_of_nonneg_left hdiv_le (hE_pos τ).le
        _ = φ τ := by unfold φ; ring
    have hftc := sub_le_integral_of_hasDeriv_right_of_le (by linarith : t ≤ t + T) hg_cont
      (fun τ _ ↦ (hg_deriv τ).hasDerivWithinAt) hφ_cont.integrableOn_Icc (fun τ _ ↦ hg'_le τ)
    have hint1 : IntervalIntegrable (fun s ↦ E s * euclidNorm (D s)) volume t (t + T) :=
      (hE_cont.mul hDnorm_cont).intervalIntegrable t (t + T)
    have hint2 : IntervalIntegrable (fun s ↦ ε * (E s * |lam s|)) volume t (t + T) := by
      have hc : Continuous fun s ↦ ε * (E s * |lam s|) := by fun_prop
      exact hc.intervalIntegrable t (t + T)
    rw [show (∫ y in t..(t + T), φ y) =
        (∫ s in t..(t + T), E s * euclidNorm (D s)) + ε * ∫ s in t..(t + T), E s * |lam s| by
      unfold φ; rw [integral_add hint1 hint2, integral_const_mul]] at hftc
    have hlow : E (t + T) * euclidNorm (ξ (t + T)) ≤ g (t + T) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])) (hE_pos _).le
    have hhigh : g t ≤ euclidNorm (ξ t) + ε := by
      rw [show g t = f t by simp [g, hE_t],
        ← Real.sqrt_sq (add_nonneg (euclidNorm_nonneg (ξ t)) hε.le)]
      exact Real.sqrt_le_sqrt (by rw [← euclidNorm_sq]; nlinarith [euclidNorm_nonneg (ξ t)])
    linarith
  have hmain :
      E (t + T) * euclidNorm (ξ (t + T)) ≤
        euclidNorm (ξ t) + ∫ s in t..(t + T), E s * euclidNorm (D s) := by
    set C : ℝ := 1 + ∫ s in t..(t + T), E s * |lam s|
    have hC_pos : 0 < C := by
      have hint_nonneg : 0 ≤ ∫ s in t..(t + T), E s * |lam s| :=
        integral_nonneg (by linarith) fun s _ ↦ mul_nonneg (hE_pos s).le (abs_nonneg _)
      linarith
    by_contra! hlt
    set δ : ℝ :=
      E (t + T) * euclidNorm (ξ (t + T)) -
        (euclidNorm (ξ t) + ∫ s in t..(t + T), E s * euclidNorm (D s))
    have hδ_pos : 0 < δ := sub_pos.mpr hlt
    have hε := hreg (δ / (2 * C)) (div_pos hδ_pos (mul_pos zero_lt_two hC_pos))
    have hcancel : δ / (2 * C) * C = δ / 2 := by
      have hC_ne := hC_pos.ne'
      field_simp
    linarith
  have hmul := mul_le_mul_of_nonneg_left hmain (Real.exp_pos (-(∫ τ in t..(t + T), lam τ))).le
  have hleft :
      Real.exp (-(∫ τ in t..(t + T), lam τ)) * (E (t + T) * euclidNorm (ξ (t + T))) =
        euclidNorm (ξ (t + T)) := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hleft, mul_add, ← integral_const_mul] at hmul
  refine hmul.trans_eq ?_
  congr 1
  refine integral_congr fun s _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  have hsplit := integral_add_adjacent_intervals
    (hlam_cont.intervalIntegrable (μ := volume) t s)
    (hlam_cont.intervalIntegrable (μ := volume) s (t + T))
  linarith

/-- **Appendix Proof, Step 3 (Windowed exponent lower bound, lines 766–772)**:
for $s \in [t, t+T]$, $\int_s^{t+T} \lambda_{\min}(A(\tau))\, d\tau \ge \mu - M$. -/
theorem integral_minEigenvalue_tail_ge {n : ℕ} [NeZero n] {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) {t T μ M s : ℝ} (hs : s ∈ Icc t (t + T))
    (hPE : μ ≤ ∫ τ in t..(t + T), Matrix.minEigenvalue (A τ))
    (hSpike : (∫ τ in t..(t + T), max (Matrix.minEigenvalue (A τ)) 0) ≤ M) :
    μ - M ≤ ∫ τ in s..(t + T), Matrix.minEigenvalue (A τ) := by
  let lam : ℝ → ℝ := fun τ ↦ Matrix.minEigenvalue (A τ)
  have hlam_cont : Continuous lam := Matrix.continuous_minEigenvalue.comp hA
  have hpos_cont : Continuous fun τ ↦ max (lam τ) 0 := hlam_cont.max continuous_const
  have hadj := integral_add_adjacent_intervals
    (hlam_cont.intervalIntegrable (μ := volume) t s)
    (hlam_cont.intervalIntegrable (μ := volume) s (t + T))
  have hadj_pos := integral_add_adjacent_intervals
    (hpos_cont.intervalIntegrable (μ := volume) t s)
    (hpos_cont.intervalIntegrable (μ := volume) s (t + T))
  have h1 : (∫ τ in t..s, lam τ) ≤ ∫ τ in t..s, max (lam τ) 0 :=
    integral_mono_on hs.1 (hlam_cont.intervalIntegrable (μ := volume) t s)
      (hpos_cont.intervalIntegrable (μ := volume) t s) fun τ _ ↦ le_max_left _ _
  have h2 : 0 ≤ ∫ τ in s..(t + T), max (lam τ) 0 :=
    integral_nonneg hs.2 fun τ _ ↦ le_max_right _ _
  linarith

private theorem integral_minEigenvalue_subinterval_ge {n : ℕ} [NeZero n]
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) {a b c d μ M : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hPE : μ ≤ ∫ τ in a..d, Matrix.minEigenvalue (A τ))
    (hSpike : (∫ τ in a..d, max (Matrix.minEigenvalue (A τ)) 0) ≤ M) :
    μ - M ≤ ∫ τ in b..c, Matrix.minEigenvalue (A τ) := by
  let lam : ℝ → ℝ := fun τ ↦ Matrix.minEigenvalue (A τ)
  have hlam : Continuous lam := Matrix.continuous_minEigenvalue.comp hA
  have hpos : Continuous fun τ ↦ max (lam τ) 0 := hlam.max continuous_const
  have hsplit1 := integral_add_adjacent_intervals
    (hlam.intervalIntegrable (μ := volume) a b) (hlam.intervalIntegrable (μ := volume) b d)
  have hsplit2 := integral_add_adjacent_intervals
    (hlam.intervalIntegrable (μ := volume) b c) (hlam.intervalIntegrable (μ := volume) c d)
  have hp1 := integral_add_adjacent_intervals
    (hpos.intervalIntegrable (μ := volume) a b) (hpos.intervalIntegrable (μ := volume) b d)
  have hp2 := integral_add_adjacent_intervals
    (hpos.intervalIntegrable (μ := volume) b c) (hpos.intervalIntegrable (μ := volume) c d)
  have hle1 : (∫ τ in a..b, lam τ) ≤ ∫ τ in a..b, max (lam τ) 0 :=
    integral_mono_on hab (hlam.intervalIntegrable (μ := volume) a b)
      (hpos.intervalIntegrable (μ := volume) a b) fun τ _ ↦ le_max_left _ _
  have hle2 : (∫ τ in c..d, lam τ) ≤ ∫ τ in c..d, max (lam τ) 0 :=
    integral_mono_on hcd (hlam.intervalIntegrable (μ := volume) c d)
      (hpos.intervalIntegrable (μ := volume) c d) fun τ _ ↦ le_max_left _ _
  have hnonneg : 0 ≤ ∫ τ in b..c, max (lam τ) 0 :=
    integral_nonneg hbc fun τ _ ↦ le_max_right _ _
  linarith

/-! ## 3. Lemma 1, Symmetric Spectral Form, Iterated $k$-Window, and Global eISS -/

/-- **Lemma 1 (`\label{lemma: persistent_excitation}`, Section III-A, p. 4, lines 438–449 &
Appendix, p. 8, lines 758–775)**: windowed exponential input-to-state stability (eISS) for
$\dot{\xi} = -A(t)\xi + D(t)$. -/
theorem persistent_excitation_eISS {n : ℕ} [NeZero n] {ξ : ℝ → Fin n → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {D : ℝ → Fin n → ℝ}
    (hξ : ∀ τ i, HasDerivAt (fun s ↦ ξ s i) ((-(A τ *ᵥ ξ τ) + D τ) i) τ)
    (hA : Continuous A) (hD : Continuous D) {μ T M : ℝ} (hT : 0 ≤ T)
    (hPE : ∀ t : ℝ, 0 ≤ t → μ ≤ ∫ τ in t..(t + T), Matrix.minEigenvalue (A τ))
    (hSpike : ∀ t : ℝ, 0 ≤ t → (∫ τ in t..(t + T), max (Matrix.minEigenvalue (A τ)) 0) ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    euclidNorm (ξ (t + T)) ≤ Real.exp (-μ) * euclidNorm (ξ t) +
      Real.exp (M - μ) * ∫ τ in t..(t + T), euclidNorm (D τ) := by
  have hstep2 := gronwall_minEigenvalue_window_le hξ hA hD t hT
  have hterm1 :
      Real.exp (-(∫ τ in t..(t + T), Matrix.minEigenvalue (A τ))) * euclidNorm (ξ t) ≤
        Real.exp (-μ) * euclidNorm (ξ t) :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (hPE t ht)))
      (euclidNorm_nonneg (ξ t))
  have hDnorm_cont : Continuous fun s ↦ euclidNorm (D s) := continuous_euclidNorm hD
  have hlam_cont : Continuous fun τ ↦ Matrix.minEigenvalue (A τ) :=
    Matrix.continuous_minEigenvalue.comp hA
  have hint_cont : Continuous fun s ↦
      Real.exp (-(∫ τ in s..(t + T), Matrix.minEigenvalue (A τ))) * euclidNorm (D s) := by
    have hprim : Continuous fun s ↦ ∫ τ in s..(t + T), Matrix.minEigenvalue (A τ) := by
      have hsub :
          (fun s ↦ ∫ τ in s..(t + T), Matrix.minEigenvalue (A τ)) =
            fun s ↦ -(∫ τ in (t + T)..s, Matrix.minEigenvalue (A τ)) := by
        ext s
        exact intervalIntegral.integral_symm (μ := volume) (t + T) s
      rw [hsub]
      exact (differentiable_integral_of_continuous hlam_cont).continuous.neg
    exact (Real.continuous_exp.comp hprim.neg).mul hDnorm_cont
  have hterm2 :
      (∫ s in t..(t + T),
        Real.exp (-(∫ τ in s..(t + T), Matrix.minEigenvalue (A τ))) * euclidNorm (D s)) ≤
      Real.exp (M - μ) * ∫ τ in t..(t + T), euclidNorm (D τ) := by
    rw [← integral_const_mul]
    refine integral_mono_on (by linarith : t ≤ t + T) (hint_cont.intervalIntegrable t (t + T))
      ((hDnorm_cont.const_mul (Real.exp (M - μ))).intervalIntegrable t (t + T)) fun s hs ↦ ?_
    have htail := integral_minEigenvalue_tail_ge hA hs (hPE t ht) (hSpike t ht)
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (euclidNorm_nonneg (D s))
  linarith

/-- Symmetric-matrix spectral specialization of Lemma 1, stated directly in terms of the Hermitian
spectrum `(isHermitian_iff_isSymm.mpr (hSymm τ)).minEigenvalue`. -/
theorem persistent_excitation_eISS_of_isSymm {n : ℕ} [NeZero n] {ξ : ℝ → Fin n → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {D : ℝ → Fin n → ℝ}
    (hSymm : ∀ τ, (A τ).IsSymm)
    (hξ : ∀ τ i, HasDerivAt (fun s ↦ ξ s i) ((-(A τ *ᵥ ξ τ) + D τ) i) τ)
    (hA : Continuous A) (hD : Continuous D) {μ T M : ℝ} (hT : 0 ≤ T)
    (hPE : ∀ t : ℝ, 0 ≤ t →
      μ ≤ ∫ τ in t..(t + T), (isHermitian_iff_isSymm.mpr (hSymm τ)).minEigenvalue)
    (hSpike : ∀ t : ℝ, 0 ≤ t →
      (∫ τ in t..(t + T), max (isHermitian_iff_isSymm.mpr (hSymm τ)).minEigenvalue 0) ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    euclidNorm (ξ (t + T)) ≤ Real.exp (-μ) * euclidNorm (ξ t) +
      Real.exp (M - μ) * ∫ τ in t..(t + T), euclidNorm (D τ) := by
  have heq : ∀ τ, Matrix.minEigenvalue (A τ) =
      (isHermitian_iff_isSymm.mpr (hSymm τ)).minEigenvalue := fun τ ↦
    Matrix.minEigenvalue_eq_isHermitian_minEigenvalue (isHermitian_iff_isSymm.mpr (hSymm τ))
  exact persistent_excitation_eISS hξ hA hD hT
    (fun s hs ↦ by simpa only [heq] using hPE s hs)
    (fun s hs ↦ by simpa only [heq] using hSpike s hs) ht

/-- Iterated $k$-window eISS bound under Lemma 1 with uniformly bounded disturbance $\|D(\tau)\|
\le D_{\max}$ for $\tau \ge 0$. -/
theorem persistent_excitation_eISS_iterate_bounded {n : ℕ} [NeZero n] {ξ : ℝ → Fin n → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {D : ℝ → Fin n → ℝ}
    (hξ : ∀ τ i, HasDerivAt (fun s ↦ ξ s i) ((-(A τ *ᵥ ξ τ) + D τ) i) τ)
    (hA : Continuous A) (hD : Continuous D) {μ T M Dmax : ℝ} (hμ : 0 < μ) (hT : 0 ≤ T)
    (hDmax : 0 ≤ Dmax)
    (hPE : ∀ t : ℝ, 0 ≤ t → μ ≤ ∫ τ in t..(t + T), Matrix.minEigenvalue (A τ))
    (hSpike : ∀ t : ℝ, 0 ≤ t → (∫ τ in t..(t + T), max (Matrix.minEigenvalue (A τ)) 0) ≤ M)
    (hD_bdd : ∀ τ, 0 ≤ τ → euclidNorm (D τ) ≤ Dmax) (k : ℕ) :
    euclidNorm (ξ ((k : ℝ) * T)) ≤
      Real.exp (-(k : ℝ) * μ) * euclidNorm (ξ 0) +
        (Real.exp (M - μ) * T / (1 - Real.exp (-μ))) * Dmax := by
  have hden_pos : 0 < 1 - Real.exp (-μ) := by
    have hlt : Real.exp (-μ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hμ)
    linarith
  have hDnorm_cont : Continuous fun s ↦ euclidNorm (D s) := continuous_euclidNorm hD
  induction k with
  | zero =>
    have hterm_nonneg : 0 ≤ (Real.exp (M - μ) * T / (1 - Real.exp (-μ))) * Dmax :=
      mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le hT) hden_pos.le) hDmax
    simp only [Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, one_mul]
    linarith
  | succ k ih =>
    have hkT_nonneg : 0 ≤ (k : ℝ) * T := mul_nonneg (Nat.cast_nonneg k) hT
    have hstep := persistent_excitation_eISS hξ hA hD hT hPE hSpike hkT_nonneg
    have hD_int : (∫ τ in ((k : ℝ) * T)..((k : ℝ) * T + T), euclidNorm (D τ)) ≤ T * Dmax := by
      have hmono :
          (∫ τ in ((k : ℝ) * T)..((k : ℝ) * T + T), euclidNorm (D τ)) ≤
            ∫ _ in ((k : ℝ) * T)..((k : ℝ) * T + T), Dmax :=
        integral_mono_on (by linarith)
          (hDnorm_cont.intervalIntegrable ((k : ℝ) * T) ((k : ℝ) * T + T))
          (continuous_const.intervalIntegrable ((k : ℝ) * T) ((k : ℝ) * T + T))
          fun τ hτ ↦ hD_bdd τ (hkT_nonneg.trans hτ.1)
      simpa using hmono
    have hcombine :
        euclidNorm (ξ ((k : ℝ) * T + T)) ≤
          Real.exp (-μ) *
              (Real.exp (-(k : ℝ) * μ) * euclidNorm (ξ 0) +
                (Real.exp (M - μ) * T / (1 - Real.exp (-μ))) * Dmax) +
            Real.exp (M - μ) * (T * Dmax) := by
      have h1 := mul_le_mul_of_nonneg_left ih (Real.exp_pos (-μ)).le
      have h2 := mul_le_mul_of_nonneg_left hD_int (Real.exp_pos (M - μ)).le
      linarith
    have hsucc_eq : ((k + 1 : ℕ) : ℝ) * T = (k : ℝ) * T + T := by push_cast; ring
    rw [hsucc_eq]
    refine hcombine.trans_eq ?_
    have hexp : Real.exp (-μ) * Real.exp (-(k : ℝ) * μ) = Real.exp (-((k + 1 : ℕ) : ℝ) * μ) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have hden_ne : 1 - Real.exp (-μ) ≠ 0 := hden_pos.ne'
    have hgeom :
        Real.exp (-μ) * (Real.exp (M - μ) * T / (1 - Real.exp (-μ))) +
            Real.exp (M - μ) * T =
          Real.exp (M - μ) * T / (1 - Real.exp (-μ)) := by
      field_simp
      ring
    calc
      Real.exp (-μ) *
            (Real.exp (-(k : ℝ) * μ) * euclidNorm (ξ 0) +
              (Real.exp (M - μ) * T / (1 - Real.exp (-μ))) * Dmax) +
          Real.exp (M - μ) * (T * Dmax)
          = (Real.exp (-μ) * Real.exp (-(k : ℝ) * μ)) * euclidNorm (ξ 0) +
              (Real.exp (-μ) * (Real.exp (M - μ) * T / (1 - Real.exp (-μ))) +
                Real.exp (M - μ) * T) * Dmax := by ring
      _ = Real.exp (-((k + 1 : ℕ) : ℝ) * μ) * euclidNorm (ξ 0) +
            (Real.exp (M - μ) * T / (1 - Real.exp (-μ))) * Dmax := by
        rw [hexp, hgeom]

/-- **Continuous-time global eISS bound for all $t \ge 0$**: combining Lemma 1's $k$-window
contraction with an intra-window Grönwall estimate on $[kT, t]$ yields exponential decay at rate
$\mu / T$ and an explicit uniform ISS gain for all $t \ge 0$. -/
theorem persistent_excitation_eISS_all_time {n : ℕ} [NeZero n] {ξ : ℝ → Fin n → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {D : ℝ → Fin n → ℝ}
    (hξ : ∀ τ i, HasDerivAt (fun s ↦ ξ s i) ((-(A τ *ᵥ ξ τ) + D τ) i) τ)
    (hA : Continuous A) (hD : Continuous D) {μ T M Dmax : ℝ} (hμ : 0 < μ) (hT : 0 < T)
    (hDmax : 0 ≤ Dmax)
    (hPE : ∀ t : ℝ, 0 ≤ t → μ ≤ ∫ τ in t..(t + T), Matrix.minEigenvalue (A τ))
    (hSpike : ∀ t : ℝ, 0 ≤ t → (∫ τ in t..(t + T), max (Matrix.minEigenvalue (A τ)) 0) ≤ M)
    (hD_bdd : ∀ τ, 0 ≤ τ → euclidNorm (D τ) ≤ Dmax) :
    ∀ t : ℝ, 0 ≤ t →
      euclidNorm (ξ t) ≤
        Real.exp M * Real.exp (-(μ / T) * t) * euclidNorm (ξ 0) +
          Real.exp (M - μ) * T * (1 + Real.exp (M - μ) / (1 - Real.exp (-μ))) * Dmax := by
  intro t ht
  set k : ℕ := ⌊t / T⌋₊
  set r : ℝ := t - (k : ℝ) * T
  have hk_le : (k : ℝ) ≤ t / T := Nat.floor_le (div_nonneg ht hT.le)
  have hlt_k1 : t / T < (k : ℝ) + 1 := Nat.lt_floor_add_one (t / T)
  have hkT_le_t : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).mp hk_le
  have ht_lt_k1T : t < (k : ℝ) * T + T := by
    have h1 : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp hlt_k1
    linarith
  have hr_nonneg : 0 ≤ r := sub_nonneg.mpr hkT_le_t
  have hr_le_T : r ≤ T := by linarith
  have hkT_nonneg : 0 ≤ (k : ℝ) * T := mul_nonneg (Nat.cast_nonneg k) hT.le
  have hkt_eq : (k : ℝ) * T + r = t := by simp [r]
  have hgron := gronwall_minEigenvalue_window_le hξ hA hD ((k : ℝ) * T) hr_nonneg
  rw [hkt_eq] at hgron
  have hsub_ge : ∀ s ∈ Icc ((k : ℝ) * T) t, μ - M ≤ ∫ τ in s..t, Matrix.minEigenvalue (A τ) :=
    fun s hs ↦ integral_minEigenvalue_subinterval_ge hA hs.1 hs.2 ht_lt_k1T.le
      (hPE ((k : ℝ) * T) hkT_nonneg) (hSpike ((k : ℝ) * T) hkT_nonneg)
  have hterm1 :
      Real.exp (-(∫ τ in ((k : ℝ) * T)..t, Matrix.minEigenvalue (A τ))) *
          euclidNorm (ξ ((k : ℝ) * T)) ≤
        Real.exp (M - μ) * euclidNorm (ξ ((k : ℝ) * T)) := by
    have hge := hsub_ge ((k : ℝ) * T) ⟨le_rfl, hkT_le_t⟩
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
      (euclidNorm_nonneg (ξ ((k : ℝ) * T)))
  have hDnorm_cont : Continuous fun s ↦ euclidNorm (D s) := continuous_euclidNorm hD
  have hlam_cont : Continuous fun τ ↦ Matrix.minEigenvalue (A τ) :=
    Matrix.continuous_minEigenvalue.comp hA
  have hint_cont : Continuous fun s ↦
      Real.exp (-(∫ τ in s..t, Matrix.minEigenvalue (A τ))) * euclidNorm (D s) := by
    have hprim : Continuous fun s ↦ ∫ τ in s..t, Matrix.minEigenvalue (A τ) := by
      have hsub :
          (fun s ↦ ∫ τ in s..t, Matrix.minEigenvalue (A τ)) =
            fun s ↦ -(∫ τ in t..s, Matrix.minEigenvalue (A τ)) := by
        ext s
        exact intervalIntegral.integral_symm (μ := volume) t s
      rw [hsub]
      exact (differentiable_integral_of_continuous hlam_cont).continuous.neg
    exact (Real.continuous_exp.comp hprim.neg).mul hDnorm_cont
  have hterm2 :
      (∫ s in ((k : ℝ) * T)..t,
        Real.exp (-(∫ τ in s..t, Matrix.minEigenvalue (A τ))) * euclidNorm (D s)) ≤
      Real.exp (M - μ) * T * Dmax := by
    have hmono :
        (∫ s in ((k : ℝ) * T)..t,
          Real.exp (-(∫ τ in s..t, Matrix.minEigenvalue (A τ))) * euclidNorm (D s)) ≤
        ∫ _ in ((k : ℝ) * T)..t, Real.exp (M - μ) * Dmax := by
      refine integral_mono_on hkT_le_t (hint_cont.intervalIntegrable ((k : ℝ) * T) t)
        (continuous_const.intervalIntegrable ((k : ℝ) * T) t) fun s hs ↦ ?_
      have hexp_le :
          Real.exp (-(∫ τ in s..t, Matrix.minEigenvalue (A τ))) ≤ Real.exp (M - μ) :=
        Real.exp_le_exp.mpr (by linarith [hsub_ge s hs])
      exact mul_le_mul hexp_le (hD_bdd s (hkT_nonneg.trans hs.1)) (euclidNorm_nonneg (D s))
        (Real.exp_pos (M - μ)).le
    have hconst :
        (∫ _ in ((k : ℝ) * T)..t, Real.exp (M - μ) * Dmax) = r * (Real.exp (M - μ) * Dmax) := by
      simp [r]; ring
    rw [hconst] at hmono
    have hr_mul : r * (Real.exp (M - μ) * Dmax) ≤ T * (Real.exp (M - μ) * Dmax) :=
      mul_le_mul_of_nonneg_right hr_le_T (mul_nonneg (Real.exp_pos _).le hDmax)
    linarith
  have hiter := persistent_excitation_eISS_iterate_bounded hξ hA hD hμ hT.le hDmax hPE hSpike
    hD_bdd k
  have hdecay :
      Real.exp (M - μ) * Real.exp (-(k : ℝ) * μ) ≤ Real.exp M * Real.exp (-(μ / T) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hmul : (t / T) * μ < ((k : ℝ) + 1) * μ := mul_lt_mul_of_pos_right hlt_k1 hμ
    have hdiv : (t / T) * μ = (μ / T) * t := by ring
    linarith
  have h1 := mul_le_mul_of_nonneg_left hiter (Real.exp_pos (M - μ)).le
  have h2 := mul_le_mul_of_nonneg_right hdecay (euclidNorm_nonneg (ξ 0))
  have halg :
      Real.exp (M - μ) * ((Real.exp (M - μ) * T / (1 - Real.exp (-μ))) * Dmax) +
          Real.exp (M - μ) * T * Dmax =
        Real.exp (M - μ) * T * (1 + Real.exp (M - μ) / (1 - Real.exp (-μ))) * Dmax := by
    ring
  calc
    euclidNorm (ξ t) ≤ Real.exp (M - μ) * euclidNorm (ξ ((k : ℝ) * T)) +
        Real.exp (M - μ) * T * Dmax := by linarith
    _ ≤ Real.exp (M - μ) *
          (Real.exp (-(k : ℝ) * μ) * euclidNorm (ξ 0) +
            (Real.exp (M - μ) * T / (1 - Real.exp (-μ))) * Dmax) +
        Real.exp (M - μ) * T * Dmax := by linarith
    _ = (Real.exp (M - μ) * Real.exp (-(k : ℝ) * μ)) * euclidNorm (ξ 0) +
        (Real.exp (M - μ) * ((Real.exp (M - μ) * T / (1 - Real.exp (-μ))) * Dmax) +
          Real.exp (M - μ) * T * Dmax) := by ring
    _ ≤ Real.exp M * Real.exp (-(μ / T) * t) * euclidNorm (ξ 0) +
        Real.exp (M - μ) * T * (1 + Real.exp (M - μ) / (1 - Real.exp (-μ))) * Dmax := by
      rw [halg]
      linarith

end Papers.arxiv_2602_24260

end
end
